import Driver.ReportPath
import Driver.Base64

/-! Project a recorded verdict without reranking candidates or treating
individual replay paths as evidence about all possible executions. -/
namespace LLVQM.CLI.Offline.Report
open Lean System

private def bound (row : Json) : IO (Rat × String) := do
  let raw := string row "absoluteErrorUpperBound"
  let invalid := "invalid rounding bound"
  require (raw.length <= 8192) invalid
  let .ok (n,_) := (Number.exactLiteral <* Std.Internal.Parsec.eof).run raw | fail invalid
  let pieces := raw.toLower.splitOn "e"
  let base := pieces[0]!.splitOn "."
  let digits := (String.join base).dropWhile (· == '0')
  let digits := if digits.isEmpty then "0" else digits.copy
  let scale := ((pieces[1]?.getD "0").dropPrefix "+").copy.toInt?.getD 0 - (base[1]?.getD "").length
  let exp := (digits.length : Int) - 1 + scale
  if scale > 0 || exp < -6 then
    let tail := if digits.length > 1 then "." ++ (digits.drop 1).copy else ""
    return (n,(digits.take 1).copy ++ tail ++ "E" ++ (if exp < 0 then "" else "+") ++ toString exp)
  if scale == 0 then return (n,digits)
  if exp < 0 then return (n,"0." ++ zeroDigits (exp.natAbs-1) ++ digits)
  let split := exp.toNat+1
  return (n,(digits.take split).copy ++ "." ++ (digits.drop split).copy)

private def artifact (receipt : Json) : IO Json := do
  let mut maxima : Std.TreeMap String (Rat × String) := {}
  let mut nonzero := 0
  let rows ← getAs (α := Array Json) receipt "rounding"
  for row in rows do
    let unit ← getAs (α := String) row "unit"
    let (value,text) ← bound row
    if value != 0 then nonzero := nonzero + 1
    if maxima[unit]?.all (fun entry => entry.1 < value) then maxima := maxima.insert unit (value,text)
  let summary := Json.mkObj [("count",toJson rows.size),("nonzero",toJson nonzero),
    ("maxAbsoluteErrorUpperBound",Json.mkObj (maxima.toList.map fun (k,_,v) => (k,.str v)))]
  return (without receipt "rounding").setObjVal! "roundingSummary" summary

def data (r : Runtime) (build : Json) (records : Array Json) (extra : Array (Array Float))
    (limit : Nat) : IO Json := do
  let items := field build "devices"
  let src := field build "input"
  require (["llvqm.build/1","llvqm.build/2","llvqm.build/3",schema].contains (string build "schema") &&
    items.getObj?.isOk && (!(build.getObjVal? "input").isOk || src.getObj?.isOk)) "expected a build result"
  let names ← devices (strings build "targets")
  require ((Artifact.entries items).all (fun (k,_) => names.contains k)) "unexpected device in build"
  let diagnostics ← getAs (α := Array Json) build "diagnostics"
  let mut files : Array String := #[]
  let mut states := #[]
  let mut results := Json.mkObj []
  for key in names do
    let item := field items key
    if item == .null then
      require (!diagnostics.isEmpty) "missing device verdict"
      continue
    let status ← getAs (α := Nat) item "status"
    require (string item "device" == key && (status == 0) == (item.getObjVal? "artifact").isOk)
      "inconsistent device or file"
    states := states.push status
    let mut out := without item "transformation"
    if status == 0 then
      let receipt := field item "artifact"
      files := files.push (← getAs receipt "file")
      out := out.setObjVal! "artifact" (← artifact receipt)
    results := results.setObjVal! key out
  for issue in diagnostics do states := states.push (if string issue "severity" == "unverified" then 3 else 1)
  let status ← aggregate states
  require (toJson files == field build "files" && toJson status == field build "status" &&
    string build "verdict" == verdict status) "inconsistent saved build verdict"
  let view := selectFields build ["status","verdict","targets","files","directory","globalPhase",
    "diagnostics","bindings","performance","optimization"]
  let view := updateFields view [("schema",.str "llvqm.report/1"),("devices",results),("paths",.arr #[])]
  if src == .null then
    require (records.isEmpty && extra.isEmpty) "missing report input"
    return view
  let ir := field src "ir"
  require (string src "hash" == (← r.irDigest ir)) "build input mismatch"
  r.checkFamily src
  let info := selectFields src ["name","hash","family"]
  let info := (mergeObject info (selectFields ir ["qubits","blocks","registers"])).setObjVal!
    "locations" (.arr (array src "locations"))
  paths r build (view.setObjVal! "input" info) records extra limit

private def hash (r : Runtime) (text : String) : IO String := do
  return Base64.encode (← unhex (← r.sha text.toUTF8))

def write (r : Runtime) (build : Json) (dest : String) (records : Array Json)
    (extra : Array (Array Float)) (limit : Nat) : IO Unit := do
  require (["html","htm"].contains (extension dest).toLower) "report path must end in .html or .htm"
  let src := string (field build "input") "name"
  if !src.isEmpty then require (!(← aliases dest src)) "cannot replace the input with a report"
  let doc ← data r build records extra limit
  let payload := asciiJson (← Artifact.serialize doc)
  let safe := ((payload.replace "<" "\\u003c").replace ">" "\\u003e").replace "&" "\\u0026"
  let js := include_str "../python/llvqm/web/report.js"
  let css := include_str "../python/llvqm/web/report.css"
  let page := include_str "../python/llvqm/web/report.html"
  let template := (page.replace "{{SCRIPT_HASH}}" (← hash r js)).replace "{{STYLE_HASH}}" (← hash r css)
  let html := ((template.replace "{{CSS}}" css).replace "{{JS}}" js).replace "{{DATA}}" safe
  ensureParent dest
  writeText dest html

def run (r : Runtime) (a : Arguments) : IO UInt32 := do
  a.oneInput
  a.only ["-o","--debug","--path-samples","--max-qubits"]
  checkOption (a.has "-o") "the following arguments are required: -o/--output"
  let extra ← (a.all "--path-samples").mapM samples
  for file in #[a.input] ++ a.all "--debug" do
    checkOption (!(← aliases a.output file)) "cannot overwrite an input record"
  let build ← ABI.parseStrict (← readText a.input)
  let records ← (a.all "--debug").mapM fun file => do ABI.parseStrict (← readText file)
  write r build a.output records extra (← a.natural "--max-qubits" 20)
  IO.println a.output
  return (number build "status").toUInt32

end LLVQM.CLI.Offline.Report
