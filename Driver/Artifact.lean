import Driver.Input

/-! Stable artifact identities across the native and historical readers.
An integer and a floating-point number with the same value have different
wire types. Emit decimal values with a round-trip binary64 spelling. -/
namespace LLVQM.CLI.Artifact
open Lean

def keys (doc : Json) (fields : List String) :=
  doc.getObj?.toOption.any fun o => o.size == fields.length && fields.all o.contains

def entries (doc : Json) : List (String × Json) :=
  doc.getObj?.toOption.map (·.toList) |>.getD []

def numeric (n : JsonNumber) : IO Float := do
  require (n.exponent <= 4096) "numeric exponent exceeds reporting range"
  let x := IR.binary64 ((n.mantissa : Rat) / 10^n.exponent)
  require x.isFinite "nonfinite JSON number"
  return x

partial def serialize (v : Json) (pretty := false) (indent := "") : IO String := do
  let next := if pretty then indent ++ "  " else ""
  let br := if pretty then "\n" else ""
  let rows := fun (l r : String) (items : List String) =>
    if items.isEmpty then l ++ r else
      l ++ br ++ next ++ String.intercalate ("," ++ br ++ next) items ++ br ++ indent ++ r
  match v with
  | .obj obj =>
    let items ← obj.toList.mapM fun (k,value) => do
      return (toJson k).compress ++ (if pretty then ": " else ":") ++ (← serialize value pretty next)
    return rows "{" "}" items
  | .arr xs => return rows "[" "]" (← xs.toList.mapM (serialize · pretty next))
  | .num n => if n.exponent == 0 then return v.compress else floatText (← numeric n)
  | _ => return v.compress

def digest (r : Runtime) (doc : Json) := do
  r.sha (asciiJson (← serialize doc)).toUTF8

def sealedDoc (r : Runtime) (doc : Json) : IO Json := do
  return doc.setObjVal! "sha256" (.str (← digest r doc))

def read (file : System.FilePath) : IO Json := do
  try ABI.parseStrict (← IO.FS.readFile file)
  catch e => fail s!"invalid JSON artifact: {e}"

partial def compareAt (x y : Json) (path := "$") : IO Unit := do
  let wrong := s!"readback type mismatch at {path}"
  match x,y with
  | .obj a,.obj b =>
    if a.size != b.size || !a.toList.all (fun (k,_) => b.contains k) then
      let diff := (a.toList.map Prod.fst ++ b.toList.map Prod.fst).filter fun k => a.contains k != b.contains k
      fail s!"readback fields differ at {path}: {diff.mergeSort}"
    for (key,v) in a.toList do compareAt v (field y key) (path ++ "." ++ key)
  | .arr a,.arr b =>
    require (a.size == b.size) s!"readback length mismatch at {path}"
    for left in a, right in b, i in [:a.size] do compareAt left right s!"{path}[{i}]"
  | .num a,.num b =>
    require ((a.exponent == 0) == (b.exponent == 0)) wrong
    if a.exponent == 0 then require (a.mantissa == b.mantissa) s!"readback mismatch at {path}: {x} vs {y}"
    else require ((← numeric a).toBits == (← numeric b).toBits) s!"readback number mismatch at {path}: {x} vs {y}"
  | .null,.null => pure ()
  | .str _,.str _ | .bool _,.bool _ => require (x == y) s!"readback mismatch at {path}: {x} vs {y}"
  | _,_ => fail wrong

end LLVQM.CLI.Artifact
