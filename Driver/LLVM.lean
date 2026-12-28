import Driver.QIRRead
import Driver.Temps

/-! LLVM is optional. Resolve all tools under LLVM_BIN when it is set.
The source interpreter and the QIR reader never enter this module's
compiler paths. -/
namespace LLVQM.CLI.LLVM
open Lean System

def hostStages := ["llvm","bitcode","asm"]

private def directories : IO (Array FilePath) := do
  if let some path ← IO.getEnv "LLVM_BIN" then
    if !path.isEmpty then return #[path]
  let mut dirs : Array FilePath := #["/opt/homebrew/opt/llvm/bin", "/usr/local/opt/llvm/bin"]
  if !Platform.isOSX then
    let mut linux := #[]
    for entry in ← (FilePath.mk "/usr/lib").readDir do
      if entry.fileName.startsWith "llvm-" then
        if let some v := (entry.fileName.drop 5).copy.toNat? then linux := linux.push (v, entry.path / "bin")
    dirs := dirs ++ (linux.qsort (·.1 > ·.1)).map Prod.snd
  for path in ((← IO.getEnv "PATH").getD "").splitOn ":" do
    if !path.isEmpty then dirs := dirs.push path
  return dirs

def tool (name : String) (preview := false) : IO String := do
  let specified := (← IO.getEnv "LLVM_BIN").getD ""
  if preview then return if specified.isEmpty then name else (FilePath.mk specified / name).toString
  let dirs ← directories
  for dir in dirs do
    let path := dir / name
    if !(← path.metadata.toBaseIO).toOption.any (·.type == .file) then continue
    if name == "clang" && specified.isEmpty then
      let actual := (← IO.FS.realPath path).parent.getD dir
      if (← (actual / "lean").pathExists) && (← (actual / "leanc").pathExists) then continue
    if (← IO.Process.output {cmd := if Platform.isOSX then "/bin/test" else "/usr/bin/test", args := #["-x",path.toString]}).exitCode == 0 then
      return path.toString
  let searched := String.intercalate ", " (dirs.toList.map FilePath.toString).eraseDups
  fail (s!"LLVM tool {name} not found in {searched}. " ++
    "Set LLVM_BIN to the bin directory of a complete LLVM installation.")

def environment : IO Env := do
  let some root ← IO.getEnv "LEAN_SYSROOT" | return #[]
  let mut overrides := #[]
  for key in ["LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH"] do
    if let some value ← IO.getEnv key then
      let paths := (value.splitOn ":").filter (fun p => !p.isEmpty && !p.startsWith (root ++ "/"))
      overrides := overrides.push (key, some (String.intercalate ":" paths))
  return overrides

def invoke (cmd : String) (args : Array String) (text := "") (verbose := false) : IO String := do
  if verbose then report (cmd :: args.toList)
  checkedOutput {cmd, args, env := ← environment} text

def assemble (text : String) : IO ByteArray :=
  IO.FS.withTempDir fun dir => do
    let file := dir / "program.bc"
    discard <| invoke (← tool "llvm-as") #["-o", file.toString, "-"] text
    IO.FS.readBinFile file

def disassemble (data : ByteArray) : IO String := do
  require (data.extract 0 4 == ByteArray.mk #[66,67,192,222]) "expected LLVM bitcode"
  IO.FS.withTempDir fun dir => do
    let file := dir / "program.bc"
    IO.FS.writeBinFile file data
    discard <| invoke (← tool "opt") #["-passes=verify","-disable-output",file.toString]
    invoke (← tool "llvm-dis") #[file.toString, "-o", "-"]

def runtimeSource (circuits : Array Json) : String := Id.run do
  let mut code := include_str "../native/runtime.c"
  let mut arities : Std.TreeSet Nat := {}
  for ir in circuits do
    for b in array ir "blocks" do
      for op in array b "ops" do
        if string op "name" == "barrier" then arities := arities.insert (array op "wires").size
  for n in arities do
    let params := String.intercalate ", " ((List.range n).map fun i => s!"Handle a{i}")
    code := code ++ s!"\nvoid G(barrier_{n})({params}) " ++ "{}\n"
  return code

def driver (circuits : Array Json) : String := Id.run do
  let mut lines := #["#define LLVQM_AOT 1", runtimeSource circuits, include_str "../native/qlink.c"]
  for i in [:circuits.size] do lines := lines.push s!"extern int64_t llvqm_part_{i}(void);"
  lines := lines.push "static int64_t shot(void) {"
  for i in [:circuits.size-1] do lines := lines.push s!"    if (llvqm_part_{i}()) return 1;"
  let ir := circuits.back!
  lines := lines ++ #[s!"    return llvqm_part_{circuits.size-1}();", "}", "int main(int argc, char **argv) {",
    s!"    return run_program(argc, argv, shot, {number ir "qubits"}, {slots ir});", "}"]
  return String.intercalate "\n" lines.toList ++ "\n"

def sources (r : Runtime) (circuits : Array Json) (index : Option Json := none) : IO Files := do
  let mut host := driver circuits
  if let some doc := index then host := host ++ (← Executable.declaration r doc)
  let mut files := (∅ : Files).insert "host.c" host.toUTF8
  for ir in circuits, i in [:circuits.size] do
    files := files.insert s!"part{i}.qir" (← QIR.renderPart ir i circuits.size).toUTF8
  return files

structure Command where
  cmd : String
  args : Array String
  input : Option String := none
  deriving Inhabited

def commands (dir : FilePath) (count : Nat) (stages : Array String) (exe : Bool)
    (flags : Array String := #[]) (preview := false) : IO (Array Command) := do
  let clang ← tool "clang" preview
  let linker ← tool "llvm-link" preview
  let opt ← tool "opt" preview
  let file := fun (s : String) => (dir / s).toString
  let host := file "host.bc"
  let mut commands : Array Command := #[⟨clang, flags ++ #["-std=c11", "-O2", "-emit-llvm", "-c",
    "-x", "c", "-", "-o",host], some "host.c"⟩]
  let mut parts := #[host]
  for i in [:count] do
    let part := file s!"part{i}.bc"
    commands := commands.push ⟨clang, flags ++ #["-x","ir","-emit-llvm","-c","-","-o",part], some s!"part{i}.qir"⟩
    parts := parts.push part
  let linked := file "linked.bc"
  commands := commands.push {cmd := linker, args := parts ++ #["-o",linked]}
  let verify := if stages.contains "llvm" then #["-S","-o",file "linked.ll"] else #["-disable-output"]
  commands := commands.push {cmd := opt, args := #["-passes=verify"] ++ verify ++ #[linked]}
  if stages.contains "asm" then
    commands := commands.push {cmd := clang, args := flags ++ #["-O2","-S",linked,"-o",file "program.s"]}
  if exe then
    commands := commands.push {cmd := clang, args := flags ++ #["-O2",linked,"-lm","-o",file "program"]}
  return commands

def preview (count : Nat) (stages : Array String) (exe : Bool) (flags : Array String := #[]) : IO Unit := do
  for step in ← commands "<tmp>" count stages exe flags true do
    if let some src := step.input then report ["generate",src]
    report (step.cmd :: step.args.toList)

def execute (steps : Array Command) (files : Files) (verbose : Bool) : IO Unit := do
  let mut jobs := #[]
  for step in steps do
    let some src := step.input | continue
    let text ← utf8 (files.get! src)
    if verbose then report (step.cmd :: step.args.toList)
    jobs := jobs.push (← IO.asTask (invoke step.cmd step.args text) Task.Priority.dedicated)
  -- Wait for all writers before the temporary directory can disappear.
  let results := jobs.map (·.get)
  for res in results do discard <| IO.ofExcept res
  for step in steps do
    if step.input.isNone then discard <| invoke step.cmd step.args "" verbose

def collect (dir : FilePath) (stages : Array String) (sources : Files) (keep : Bool) :
    IO (Files × Files) := do
  let mut saved := if keep then sources else {}
  let mut data : Files := {}
  for (stage, name) in [("llvm","linked.ll"), ("bitcode","linked.bc"), ("asm","program.s")] do
    if !stages.contains stage then continue
    let mut bytes ← IO.FS.readBinFile (dir / name)
    if stage == "llvm" then
      let code ← utf8 bytes
      if code.startsWith "; ModuleID = " then bytes := ((code.dropWhile (· != '\n')).drop 1).copy.toUTF8
    data := data.insert stage bytes
    if keep then saved := saved.insert name bytes
  if keep then
    for entry in ← dir.readDir do
      if entry.fileName.endsWith ".bc" then saved := saved.insert entry.fileName (← IO.FS.readBinFile entry.path)
  return (data, saved)

def emit (b : Build) (ir : Json) (stages : Array String) : IO (Files × Files) :=
  IO.FS.withTempDir fun dir => do
    let files ← sources b.runtime #[ir]
    execute (← commands dir 1 stages false) files b.args.verbose
    collect dir stages files (b.args.has "-save-temps")

end LLVQM.CLI.LLVM
