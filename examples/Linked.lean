import LLVQM

open LLVQM LLVQM.QJIT

/-- The payload and output both depend on the requested type and width. -/
def signature : Signature.{1,0,0} where
  Args T n := Vector T n × (T → Bool)
  Output _ n _ := Vector Bool n
  width _ n _ := n
  read _ _ _ qs := measureAll qs
  decode _ _ _ v := .ok v

def loadBits : Family signature where
  body _ n payload qs := do
    for i in [:n] do
      if h : i < n then
        if payload.2 payload.1[i] then gate .x qs[i]

def feedback : Family signature where
  body _ n _ qs := do
    if h : 1 < n then
      if ← measure qs[0] then gate .x qs[1]

def main : IO Unit := do
  let request : Request signature := ⟨Nat, 3, (#v[2,1,1], fun k => k % 2 == 0)⟩
  let native ← IO.ofExcept ((loadBits.link feedback).prepare request)
  let out : Vector Bool 3 ← native.run [0.25,0.75,0.25,0.75]
  unless out == #v[true,true,false] do throw (IO.userError "linked output mismatch")
  IO.println (repr out)
