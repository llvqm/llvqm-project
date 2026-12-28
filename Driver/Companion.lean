import Driver.Zip
import Driver.Manifest

/-! A debug sidecar belongs to a particular byte sequence. Only retire it
if the existing output and the document checksum both still match. -/
namespace LLVQM.CLI
open Lean System

def without (j : Json) (key : String) : Json :=
  match j with
  | .obj obj => .obj (obj.erase key)
  | _ => j

def Runtime.irDigest (r : Runtime) (ir : Json) := r.sha (asciiJson ir.compress).toUTF8

namespace Companion

def schema := "llvqm.debug-info/1"
def sidecar (file : String) := file ++ ".debug.json"

def read (r : Runtime) (file : FilePath) : IO Json := do
  let doc ← ABI.parseStrict (← IO.FS.readFile file)
  require (string doc "schema" == schema) "unknown schema"
  let core := without doc "checksum"
  require (string doc "checksum" == (← r.irDigest core)) "checksum mismatch"
  return core

private def previous (r : Runtime) (file : String) : IO Bool := do
  let info := sidecar file
  try
    for path in [info, file] do
      if (← (FilePath.mk path).symlinkMetadata).type != .file then return false
    let doc ← read r info
    return string doc "artifactSha256" == (← r.sha (← IO.FS.readBinFile file))
  catch _ => return false

def check (r : Runtime) (file : String) : IO Unit := do
  let info := sidecar file
  if (← (FilePath.mk info).symlinkMetadata.toBaseIO).isOk then
    require (← previous r file) s!"unrelated debug file at destination: {info}"

def publish (r : Runtime) (staged : FilePath) (output : String)
    (companion : Option FilePath := none) (verbose := false) : IO Unit := do
  if companion.isSome then check r output
  let retire ← if companion.isNone then previous r output else pure false
  IO.FS.rename staged output
  if verbose then report ["write", output]
  let info := sidecar output
  if let some src := companion then
    IO.FS.rename src info
    if verbose then report ["write", info]
  else if retire then IO.FS.removeFile info

end Companion
end LLVQM.CLI
