import Driver.Hash

/-! Observe only this invocation. The sampler runs independently so a
blocked foreground process still sees resident memory of child tools.
An unavailable sampler never changes a verdict or causes a second build. -/
namespace LLVQM.CLI.Offline
open Lean System

def measuredBuild {α} (r : Runtime) (action : IO α) : IO (α × Json) := do
  let monitor : Option (IO.Process.Child {stdin := .piped, stdout := .piped, stderr := .null}) ← try
      if let some tool ← r.scanner true then
        some <$> IO.Process.spawn {
          cmd := tool.toString,args := #["memory"],inheritEnv := false,
          stdin := .piped,stdout := .piped,stderr := .null}
      else pure none
    catch _ => pure none
  let start ← IO.monoNanosNow
  let out ← action.toBaseIO
  let peak ← try
      if let some child := monitor then
        -- The observer stops on EOF and emits just the largest sample.
        let (_,reader) ← child.takeStdin
        let text ← reader.stdout.readToEnd
        let code ← reader.wait
        pure (if code == 0 then text.trimAscii.copy.toNat?.filter (· > 0) else none)
      else pure none
    catch _ => pure none
  let elapsed := (← IO.monoNanosNow) - start
  let why := if peak.isSome then Json.null else .str "resident memory for the process tree is unavailable"
  let memory := Json.mkObj [("method",.str "sampled-process-tree-rss"),("intervalSeconds",.num ⟨2,2⟩),
    ("unavailable",why)]
  let info := Json.mkObj [("elapsedNs",toJson elapsed),("peakRssBytes",toJson peak),("memory",memory)]
  return (← IO.ofExcept out,info)

end LLVQM.CLI.Offline
