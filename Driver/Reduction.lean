import Driver.Comparison

/-! Minimize one reproducible observation. Every candidate must survive
checking, generation, assembly and readback before comparing symptoms.
The recorded command line is display data and is never executed. -/
namespace LLVQM.CLI
open Lean System

def freshDirectory (parent : FilePath) (label : String) : IO FilePath := do
  IO.FS.createDirAll parent
  let dir := parent / (label ++ "-" ++ hexString (← IO.getRandomBytes 12))
  IO.FS.createDir dir
  IO.FS.realPath dir

namespace Reduction

def maxTrials := 128

def size (graph : Json) : Array Nat :=
  let blocks := array graph "blocks"
  #[blocks.foldl (fun n b => n + (array b "ops").size) 0,
    (blocks.filter (fun b => (field b "test").getNat?.isOk)).size, blocks.size]

def prune (graph : Json) (index target : Nat) : Json := Id.run do
  let blocks := array graph "blocks"
  let jump := updateFields blocks[index]! [("test",toJson (-2 : Int)),("one",toJson target),("zero",toJson target)]
  let blocks := blocks.set! index jump
  let mut live : Std.HashSet Nat := {blocks.size-1}
  for j in [:blocks.size] do
    let i := blocks.size-1-j
    if live.contains i then
      for dest in successors blocks[i]! do live := live.insert dest
  let mut mapping : Std.HashMap Nat Nat := {}
  let mut result := #[]
  for b in blocks, i in [:blocks.size] do
    if !live.contains i then continue
    mapping := mapping.insert i result.size
    let mut block := b
    if (field b "test").compress != "-1" then
      for key in ["one","zero"] do block := block.setObjVal! key (toJson mapping[number b key]!)
    result := result.push block
  return graph.setObjVal! "blocks" (.arr result)

def filterOps (graph : Json) (keep : Nat → Nat → Json → Bool) : Json :=
  let blocks := (array graph "blocks").mapIdx fun i b =>
    let ops := (array b "ops").mapIdx (fun j op => if keep i j op then some op else none)
    b.setObjVal! "ops" (.arr (ops.filterMap id))
  graph.setObjVal! "blocks" (.arr blocks)

def omitGate (graph : Json) (gate : String) (wire : Nat) : IO Json := do
  require (!gate.isEmpty && !["measure","reset","barrier"].contains gate)
    "supply a gate and nonnegative wire to omit"
  return filterOps graph (fun _ _ op => string op "name" != gate || !(nums op "wires").contains wire)

/-- Visit candidates lazily. The trial budget can expire during the
largest deletion, before considering any of the individual operations. -/
def candidates (graph : Json) (visit : Json → IO Bool) : IO Unit := do
  let blocks := array graph "blocks"
  let mut used : Std.HashSet Nat := {}
  for j in [:blocks.size] do
    let i := blocks.size-1-j
    let b := blocks[i]!
    if let .ok test := (field b "test").getNat? then
      used := used.insert test
      for dest in (successors b).toList.eraseDups do
        if ← visit (prune graph i dest) then return
    for out in array b "output" do
      if let .ok slot := out.getNat? then used := used.insert slot
  let mut positions := #[]
  for b in blocks, i in [:blocks.size] do
    for op in array b "ops", j in [:(array b "ops").size] do
      if opName op != "measure" || !used.contains (number op "slot") then positions := positions.push (i,j)
  let mut width := positions.size
  while width > 0 do
    for k in [:(positions.size+width-1)/width] do
      let start := k * width
      let remove := Std.HashSet.ofArray (positions.extract start (start+width))
      if ← visit (filterOps graph (fun i j _ => !remove.contains (i,j))) then return
    if width == 1 then break
    width := (width+1)/2

private def identity (event result : Json) (fields : Array String) : Json := Id.run do
  let mut point := selectFields event ["kind","draws","slot","wire","sample","bit","bits"]
  if event != .null then
    for key in ["next","p1"] do
      if fields.contains key then point := point.setObjVal! key (field event key)
  return Json.mkObj [("event",point),("output",field result "bits"),("draws",field result "draws")]

def signature (report : Json) : Json := Id.run do
  let issue := field report "first"
  if issue == .null then return .null
  let i := number issue "stageIndex"
  let stages := array report "stages"
  let jit := string issue "comparison" == "Lean vs JIT"
  let fields := strings issue "fields"
  let a := field stages[if jit then i else i-1]! "lean"
  let b := field stages[i]! (if jit then "jit" else "lean")
  return updateFields (selectFields issue ["stage","comparison","fields","possibleRounding"]) [
    ("expected",identity (field issue "expected") (field a "result") fields),
    ("actual",identity (field issue "actual") (field b "result") fields)]

/-- The same serial omission predicate as ci/check_ux.py, on readback IR. -/
def ux (graph : Json) : IO Json := do
  let #[b] := array graph "blocks" | return .null
  let ops := array b "ops"
  if number graph "qubits" != 2 || field b "output" != toJson [0] ||
     ops.back? != some (instruction "measure" #[0]) || !ops.contains (instruction "x" #[0]) then return .null
  let altered := filterOps graph (fun _ _ op => op != instruction "x" #[0])
  for (ir,bit) in [(graph,true),(altered,false)] do
    let p ← IO.ofExcept (LLVQM.readIR ir.compress)
    let shot ← IO.ofExcept (p.simulate (Control.replay #[0.25]))
    unless shot.bits == [bit] && shot.measurements == #[(0,bit)] && shot.state.draws == 1 do return .null
  return Json.mkObj [("predicate",.str "ux-omit-x"),("wire",toJson (0 : Nat)),("slot",toJson (0 : Nat)),
    ("sample",.num ⟨25,2⟩),("expected",.bool true),("actual",.bool false)]

def diagnose (r : Runtime) (d : Diagnostics) (graph opts : Json) (limit : Nat) : IO Json := do
  let mode := string opts "mode"
  if mode == "ux" then return ← ux graph
  require (["jit","omit","passes"].contains mode) "unknown reducer mode"
  let xs ← (← getAs (α := Array Json) opts "samples").mapM fun x => doubleValue x.compress
  require (xs.all (fun x => 0 <= x && x < 1)) "samples must be in [0,1)"
  let path : Debug.Path := {draws := xs, limit}
  let program := fun ir => Json.mkObj [("ir",ir),("locations",.arr #[])]
  let mut extra := #[]
  if mode == "omit" then
    let .ok wire := (field opts "wire").getNat? | fail "supply a gate and nonnegative wire to omit"
    extra := #[("omission",program (← omitGate graph (string opts "gate") wire))]
  let passes ← if mode == "passes" then getAs (α := Array String) opts "passes" else pure #[]
  require (passes.all (allPasses ++ controlPasses).contains) "unknown pass"
  let report ← Debug.comparePath r d path (program graph) {pipeline := some passes} (mode == "jit") extra
  return signature report

structure Candidate where
  text : String
  graph : Json
  symptom : Json

structure Search where
  attempts : Array Json := #[]
  seen : Std.HashSet String := {}
  best : Option Candidate := none
  budget : Bool := false
  counter : ByteArray := .empty

private def smaller (left right : Array Nat) :=
  compare left.toList right.toList == .lt

private def test (r : Runtime) (d : Diagnostics) (graph opts : Json) (limit : Nat) : IO Candidate := do
  let ir ← r.kernel graph
  let text ← QIR.render ir
  QIR.verifyGenerated ir text
  discard (LLVM.assemble text)
  let (raw, _) ← QIR.readIR text
  let parsed ← r.kernel raw
  return {text, graph := parsed, symptom := ← diagnose r d parsed opts limit}

private def visit (r : Runtime) (d : Diagnostics) (opts : Json) (limit budget : Nat)
    (state : IO.Ref Search) (graph : Json) : IO Bool := do
  let search ← state.get
  let hash ← r.irDigest graph
  if search.seen.contains hash then return false
  if search.attempts.size >= budget then
    state.set {search with budget := true}
    return true
  let mut entry := Json.mkObj [("trial",toJson (search.attempts.size+1)),("hash",.str hash),("size",toJson (size graph))]
  let mut next := {search with seen := search.seen.insert hash}
  -- Reserve a trial before checking, so a rejected structure is charged too.
  if string opts "mode" == "ux" then next := {next with counter := next.counter.push 46}
  let mut accepted := false
  try
    let proposed ← test r d graph opts limit
    if proposed.symptom == .null then
      entry := entry.setObjVal! "verdict" (.str "absent")
    else if search.best.any (·.symptom != proposed.symptom) then
      entry := entry.setObjVal! "verdict" (.str "different")
    else
      let actual := size proposed.graph
      entry := updateFields entry [("verdict",.str "reproduced"),("parsedSize",toJson actual)]
      if search.best.all (fun old => smaller actual (size old.graph)) then
        next := {next with best := some proposed}
        accepted := true
  catch e =>
    if search.best.isNone then throw e
    entry := updateFields entry [("verdict",.str "invalid"),("message",.str e.toString)]
  state.set {next with attempts := search.attempts.push entry}
  return accepted

def minimize (r : Runtime) (d : Diagnostics) (graph opts : Json) (limit budget : Nat) : IO (Candidate × Search) := do
  let state ← IO.mkRef ({} : Search)
  let probe := visit r d opts limit budget state
  require (← probe graph) "the supplied circuit does not reproduce the requested difference"
  repeat
    let some best := (← state.get).best | fail "missing initial trial"
    candidates best.graph probe
    let search ← state.get
    let some result := search.best | fail "missing accepted trial"
    if search.budget || result.graph == best.graph then return (result,search)
  fail "missing reduction result"

def reduce (r : Runtime) (d : Diagnostics) (a : Arguments) : IO UInt32 := do
  a.oneInput
  a.only ["--from","--entry","-I","-L","-l","--bind","--mode","--gate","--wire","--passes",
    "--seed","--samples","--max-qubits","--max-trials","-o","--json"]
  let mode := a.value "--mode" "jit"
  checkOption (["jit","passes","omit","ux"].contains mode) "unknown reducer mode"
  let budget := (a.value "--max-trials" (toString maxTrials)).toNat?.getD 0
  checkOption (budget > 0 && budget <= maxTrials) s!"--max-trials must be between 1 and {maxTrials}"
  checkOption (mode != "ux" || !a.has "--samples") "--mode ux supplies its own draws"
  checkOption (mode == "omit" || !a.any ["--gate","--wire"]) "--gate and --wire require --mode omit"
  if mode == "omit" then
    checkOption (!(a.value "--gate").isEmpty && (a.value "--wire").toNat?.isSome) "omit requires --gate and --wire"
  let policy ← a.policy
  let src ← inputRecord r a (← checkedProgram r d a)
  let ir ← r.kernel (field src "ir") "lower" [("bindings",toJson (← a.bindings))]
  let p ← Debug.Path.create a ir
  let draws := if mode == "ux" then #[0.25] else p.draws
  let mut opts := Json.mkObj [("mode",.str mode),("samples",.arr (← draws.mapM floatJson))]
  if mode == "omit" then
    opts := updateFields opts [("gate",.str (a.value "--gate")),("wire",toJson (← a.natural "--wire"))]
  if mode == "passes" then opts := opts.setObjVal! "passes" (toJson (policy.pipeline.getD allPasses.toArray))
  let (best, search) ← minimize r d ir opts p.limit budget
  let trials := search.attempts.size
  let original ← getAs (α := Array Nat) search.attempts[0]! "parsedSize"
  let finalSize := size best.graph
  let reduced := smaller finalSize original
  let sha ← r.sha best.text.toUTF8
  let folder ← freshDirectory (a.value "-o" "llvqm-investigations") "investigation"
  let manifest := folder / "investigation.json"
  let replay := #["llvqm","reproduce",manifest.toString,"--max-qubits",toString p.limit]
  let stop := if search.budget then "budget" else "exhausted"
  let doc := Json.mkObj [("schema",.str "llvqm.investigation/1"),("diagnosticOnly",.bool true),
    ("inputHash",field src "hash"),("options",opts),("signature",best.symptom),("original",toJson original),
    ("final",toJson finalSize),("reduced",toJson reduced),("stop",.str stop),("trials",toJson trials),
    ("limit",toJson budget),("attempts",.arr search.attempts),("sha256",.str sha),("file",.str "reduced.ll"),
    ("directory",toJson folder),("replay",toJson replay)]
  try
    IO.FS.writeFile (folder / "reduced.ll") best.text
    if mode == "ux" then
      require (search.counter.size == trials) "mismatched trial count"
      IO.FS.writeBinFile (folder / "trials.counter") search.counter
    IO.FS.writeFile manifest (prettyJson doc ++ "\n")
  catch e =>
    IO.FS.removeDirAll folder
    throw e
  if a.has "--json" then IO.println doc.compress
  else
    let change := if reduced then "Reduced" else "No smaller reproducer found"
    let reason := if search.budget then "trial limit reached" else "deletion search finished"
    IO.println s!"{change}  {original[0]!} → {finalSize[0]!} instructions  {trials}/{budget} trials  {reason}"
    IO.println s!"Diagnostic QIR only  {folder / "reduced.ll"}"
    let cmd := (r.project / "bin/llvqm").toString :: replay.toList.drop 1
    IO.println ("Replay  " ++ String.intercalate " " (cmd.map shellWord))
  return 0

def reproduce (r : Runtime) (d : Diagnostics) (a : Arguments) : IO UInt32 := do
  a.oneInput
  a.only ["--max-qubits","--json"]
  let doc ← ABI.parseStrict (← IO.FS.readFile a.input)
  require (string doc "schema" == "llvqm.investigation/1" && boolean doc "diagnosticOnly" &&
    string doc "file" == "reduced.ll") "expected a diagnostic reproduction record"
  let file := ((FilePath.mk a.input).parent.getD ".") / "reduced.ll"
  let bytes ← IO.FS.readBinFile file
  require (string doc "sha256" == (← r.sha bytes)) "changed investigation file"
  let text ← utf8 bytes
  discard (LLVM.assemble text)
  let (raw, _) ← QIR.readIR text
  let graph ← r.kernel raw
  require (toJson (size graph) == field doc "final") "inconsistent reproduction size"
  let result ← diagnose r d graph (field doc "options") (← a.natural "--max-qubits" 20)
  require (result != .null && result == field doc "signature") "original difference no longer reproduced"
  let out := Json.mkObj [("reproduced",.bool true),("sha256",field doc "sha256"),("signature",result)]
  IO.println (if a.has "--json" then out.compress else "Reproduced the recorded difference")
  return 0

end Reduction
end LLVQM.CLI
