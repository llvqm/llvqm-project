import Driver.LLVM
import Driver.SourceMap

/-! LLVM ORC only sees fresh local IR regenerated from a checked program.
Never send text or bitcode provided by the caller to the execution engine. -/
namespace LLVQM.CLI.ORC
open Lean System

def driver := "\ndeclare i32 @llvqm_run(ptr)\ndefine i32 @llvqm_batch() {\n" ++
  "  %status = call i32 @llvqm_run(ptr @main)\n  ret i32 %status\n}\n"

private def instrument (qir : String) : String := Id.run do
  let mut lines := #[]
  for line in qir.splitOn "\n" do
    lines := lines.push line
    if line.startsWith "b" && line.endsWith ":" then
      if let some i := ((line.drop 1).dropEnd 1).copy.toNat? then
        lines := lines.push s!"  call void @llvqm_enter(i64 {i})"
  return String.intercalate "\n" lines.toList ++ "\ndeclare void @llvqm_enter(i64)\n"

private def terminal (ir : Json) : Bool := Id.run do
  let blocks := array ir "blocks"
  let mut index := blocks.size-1
  let mut seen := false
  for _ in [:blocks.size] do
    let b := blocks[index]!
    for op in array b "ops" do
      let gate := string op "name"
      if gate == "measure" then seen := true
      else if gate == "reset" || (seen && gate != "barrier") then return false
    if (field b "test").compress == "-1" then return true
    if (field b "test").compress != "-2" || number b "one" >= index then return false
    index := number b "one"
  return false

def fewest (ir : Json) : Nat := Id.run do
  let mut counts : Array Nat := #[]
  for b in array ir "blocks" do
    let mut count := ((array b "ops").filter fun op => ["measure","reset"].contains (string op "name")).size
    if (field b "test").compress != "-1" then count := count + min counts[number b "one"]! counts[number b "zero"]!
    counts := counts.push count
  return counts.back!

def runtime (r : Runtime) (dir : FilePath) (code : String) : IO FilePath := do
  let clang ← LLVM.tool "clang"
  let name ← r.sha (clang ++ "\n" ++ code).toUTF8
  let library := dir / (name ++ ".so")
  if !(← library.pathExists) then
    let src := dir / (name ++ ".c")
    let part := dir / (name ++ ".part")
    IO.FS.writeFile src code
    discard <| LLVM.invoke clang #["-std=c11","-O2","-fPIC","-shared",src.toString,"-lm","-o",part.toString]
    IO.FS.rename part library
  return library

def assemble (dir : FilePath) (lib : FilePath) (text : String) : IO IO.Process.SpawnArgs := do
  let bitcode := dir / "run.bc"
  discard <| LLVM.invoke (← LLVM.tool "llvm-as") #["-","-o",bitcode.toString] (text ++ driver)
  return {
    cmd := ← LLVM.tool "lli", args := #["--jit-kind=orc","--entry-function=llvqm_batch",s!"--dlopen={lib}",bitcode.toString],
    env := ← LLVM.environment}

structure Batch where
  ir : Json
  cmd : IO.Process.SpawnArgs
  need : Nat
  emitting : Json := .null

def prepare (r : Runtime) (dir : FilePath) (ir : Json) (limit : Nat) (observe := false)
    (cache : Option FilePath := none) (emission := false) : IO Batch := do
  QIR.checkCapacity ir limit "qJIT"
  let text ← QIR.render ir
  QIR.verifyGenerated ir text
  let mode := if observe then "#define LLVQM_OBSERVE 1\n" else if terminal ir then "#define LLVQM_TERMINAL 1\n" else ""
  let lib ← runtime r (cache.getD dir) (mode ++ LLVM.runtimeSource #[ir])
  let cmd ← assemble dir lib (if observe then instrument text else text)
  let mut emitting := Json.null
  if emission then
    let bc ← IO.FS.readBinFile (dir / "run.bc")
    emitting := Json.mkObj [("engine",.str "llvm-orc"),("entry",.str "llvqm_batch"),("qir",.str text),
      ("qirSha256",.str (← r.sha text.toUTF8)),("driverSha256",.str (← r.sha driver.toUTF8)),
      ("bitcodeSha256",.str (← r.sha bc))]
  return {ir,cmd,need := fewest ir,emitting}

def Batch.run (batch : Batch) (shots : Array (Array Float)) : IO (Array Json) := do
  let ir := batch.ir
  let mut input := s!"{number ir "qubits"} {slots ir} {shots.size}\n"
  for row in shots do
    require (row.size >= batch.need) s!"qJIT: need at least {batch.need} draws on this path, got {row.size}"
    let draws := String.intercalate " " (row.toList.map fun x => scientific x)
    input := input ++ s!"{row.size} {draws}\n"
  let text ← checkedOutput batch.cmd (some input)
  let lines := (text.trimAscii.copy.splitOn "\n").toArray
  require (lines.size == shots.size) "qJIT shot count mismatch"
  lines.mapM fun line => do
    let result ← parse line
    require ((array result "bits").size == outputWidth ir) "qJIT result width mismatch"
    return result

def observe (r : Runtime) (ir : Json) (draws : Array Float) (limit : Nat) : IO Json :=
  IO.FS.withTempDir fun dir => do
    let batch ← prepare r dir ir limit true
    let shot := (← batch.run #[draws])[0]!
    let mut events : Array Json := #[]
    let mut path : Array Nat := #[]
    let mut indices := []
    let blocks := array ir "blocks"
    for row in array shot "events" do
      let kind := string row "kind"
      if kind == "enter" then
        if let some last := path.back? then
          let b := blocks[last]!
          if (field b "test").compress == "-2" then
            events := events.push <| indexed last (array b "ops").size <| Json.mkObj [
              ("kind",.str "jump"),("draws",field row "draws"),("next",field row "block")]
          else
            require (!events.isEmpty && string events.back! "kind" == "branch" && number events.back! "block" == last)
              "qJIT entered a block without a branch"
            events := events.pop.push (events.back!.setObjVal! "next" (field row "block"))
        let label := number row "block"
        require (label < blocks.size) "qJIT entered an invalid block"
        path := path.push label
        let ops := array blocks[label]! "ops"
        indices := (List.range ops.size).filter fun i => ["measure","reset"].contains (string ops[i]! "name")
      else
        let some label := path.back? | fail "qJIT missing entry block"
        let mut i := (array blocks[label]! "ops").size
        if kind != "branch" then
          let j :: rest := indices | fail "qJIT unexpected observation"
          i := j
          indices := rest
        events := events.push (indexed label i row)
    let some last := path.back? | fail "qJIT missing terminal block"
    let final := blocks[last]!
    require ((field final "test").compress == "-1") "qJIT missing terminal block"
    events := events.push <| indexed last (array final "ops").size <| Json.mkObj [
      ("kind",.str "return"),("draws",field shot "draws"),("bits",field shot "bits")]
    let result := (without shot "events").setObjVal! "path" (toJson path)
    return Json.mkObj [("result",result),("events",.arr events)]

end LLVQM.CLI.ORC
