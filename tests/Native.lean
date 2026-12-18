import LLVQM

open LLVQM

/-- QJIT.invoke writes the lowered circuit to a file. The CLI lowers it again. -/
def main : IO Unit := do
  let circuit : Circuit Bool := do
    let q ← qubit
    applyGate .rx [q] [toString (2^80 : Nat)]
    measure q
  let reference ← IO.ofExcept (runTyped circuit (fun _ => 0.1))
  let prepared ← IO.ofExcept (QJIT.prepare circuit)
  -- Exercise module-relative lookup outside the package directory.
  let native ← IO.FS.withTempDir fun dir => do
    let cwd ← IO.currentDir
    try
      IO.Process.setCurrentDir dir
      prepared.run [0.1]
    finally
      IO.Process.setCurrentDir cwd
  unless reference && native == reference do
    throw (IO.userError s!"large Rx angle changed during typed qJIT execution: {reference} vs {native}")
