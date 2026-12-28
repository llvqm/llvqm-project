import Driver.Tool

/-! Keep shared syntax separate from per-command option validation. Resolve
inferred destinations and check typed arguments before opening any input. -/
namespace LLVQM.CLI.Arguments

def formats := ["llq","llqir","ir","json","qasm","qpy","ll","qir"]

def choice (a : Arguments) (k : String) (allowed : List String) : IO Unit := do
  for value in a.all k do
    checkOption (allowed.contains value)
      s!"argument {k}: invalid choice: '{value}' (choose from {String.intercalate ", " allowed})"

def commonOptions (a : Arguments) : IO Unit := do
  let name := a.command
  if !(toolCommands ++ ["build","debug","reduce","report"]).contains name then return
  let extra := if toolCommands.contains name && name != "check-isa" then
      ["llc","llcir","qasm-ir2","qir-ir2","qpy-ir2","oq"]
    else if name == "build" then ["oq"] else []
  a.choice "--from" (formats ++ extra)
  discard <| a.bindings
  for key in ["--max-steps","--seed","--max-qubits","--input-bits","--trace-limit","--shots"] do
    discard <| a.natural key
  for raw in a.all "--samples" do discard <| samples raw

def validateTool (a : Arguments) : IO Unit := do
  let cmd := a.command
  let readOnly := ["verify","check-isa"].contains cmd
  let optimize := ["compile","run","opt","inspect","export"].contains cmd
  let mut allowed := ["--from","--entry","-I","-l","-L"]
  if cmd != "check-isa" then allowed := "--root" :: allowed
  if !readOnly then
    allowed := "-o" :: allowed
    if cmd != "inspect" then allowed := "--bind" :: allowed
  else
    allowed := ["--isa","--target"] ++ allowed
    let n := (["--isa","--target"].filter a.has).length
    checkOption (n < 2) "choose either --isa or --target"
    checkOption (n == 1 || cmd != "check-isa") "one of the arguments --isa --target is required"
    if n == 1 then
      checkOption (!a.options.any (fun op => op.1.startsWith "-W"))
        "circuit warnings require logical verification without --target or --isa"
  if optimize then allowed := ["--passes","-mtune"] ++ allowed
  if ["compile","opt","export"].contains cmd then allowed := ["-g","-g0"] ++ allowed
  if ["opt","replay"].contains cmd then allowed := "--trace" :: allowed
  if cmd == "replay" then checkOption (a.has "--trace") "replay requires --trace"
  if ["compile","export"].contains cmd then allowed := ["--inputs","--input-bits"] ++ allowed
  if cmd == "export" then
    allowed := "--global-phase" :: allowed
    if a.value "--global-phase" == "projective" then
      usage ("reusable exports require exact global phase. " ++
        "Use llvqm build --global-phase projective for a standalone device file")
    a.choice "--global-phase" ["exact"]
  if ["compile","export","opt","replay"].contains cmd then
    allowed := ["--to","--target","--qasm-version","--consumer"] ++ allowed
    let extra := if cmd == "export" then ["cudaq"] else if cmd == "compile" then ["oq"] else []
    let formatsOut := formats ++ ["llcir"] ++ extra
    a.choice "--to" formatsOut
    a.choice "--qasm-version" ["3.0","3.1"]
    a.choice "--consumer" ["standard","ibm-composer-v1"]
    let fmt ← a.destination
    checkOption (fmt != "cudaq" || a.has "--to") "select CUDA-Q explicitly with export --to cudaq"
    checkOption (formatsOut.contains fmt)
      (s!"unknown output format '{fmt}' (from {a.output}), use --to or one of ." ++ String.intercalate ", ." formats)
  a.choice "--target" ["ibm-kingston-composer-v1"]
  if cmd == "run" then
    allowed := ["--samples","--samples-file","--seed","--shots","--jit","--json","--counts",
      "--max-qubits","--inputs","--trace-limit","--save-checkpoint","--restore-checkpoint",
      "--max-steps","--session"] ++ allowed
  for (key, _) in a.options do
    if key.startsWith "-W" && !["replay","check-isa"].contains cmd then continue
    if optimize && (key.startsWith "-O" || key.startsWith "-f") &&
        !["-fsyntax-only","-flto","-fno-lto","-fhost-lto","-fno-host-lto"].contains key then continue
    checkOption (allowed.contains key) s!"unrecognized arguments: {key}"

end LLVQM.CLI.Arguments
