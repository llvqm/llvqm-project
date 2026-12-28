import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.CSimpAttr
import Lean.Compiler.InitAttr
import Lean.Util.FoldConsts

/-! Shared checks on the code behind Lean host calls and family producers. -/
namespace LLVQM.SourceCheck
open Lean

def trusted (module : Name) : Bool :=
  [`Init, `Lean, `Std].contains module.getRoot

/-- Local csimp rules disappear from the attribute map after compilation.
    Include all possible equations, with their proofs, in dependency checks. -/
def replacements (env : Environment) : NameMap (List (Name × Name)) := Id.run do
  let add (found : NameMap (List (Name × Name))) (info : ConstantInfo) :=
    match info.type.eq? with
    | some (_, .const f _, .const g _) => found.insert f ((g, info.name) :: (found.find? f).getD [])
    | _ => found
  let mut found := {}
  for name in env.header.moduleNames, data in env.header.moduleData do
    unless trusted name do found := data.constants.foldl add found
  return env.constants.foldStage2 (fun found _ info => add found info) found

/-- Recognize the unsafe implementation produced by Lean's mkCtorIdxImpl.
    The ordinary projection body still goes through dependency checking. -/
def isTagImplementation (env : Environment) (name : Name) : Bool := Id.run do
  let .str tag "_impl" := name | return false
  let .str parent "ctorIdx" := tag | return false
  let some (.inductInfo ind) := env.find? parent | return false
  if ind.numCtors < 2 || ind.type.getForallBody == mkSort .zero then return false
  let some (.defnInfo proj) := env.find? tag | return false
  let some (.defnInfo impl) := env.find? name | return false
  unless Compiler.implementedByAttr.getParam? env tag == some name &&
      impl.safety == .unsafe && proj.safety == .safe &&
      impl.type == proj.type && impl.levelParams == ind.levelParams &&
      proj.levelParams == ind.levelParams do return false
  let count := ind.numParams + ind.numIndices
  let mut ty := impl.type
  let mut body := impl.value
  for _ in [:count+1] do
    let .forallE _ dom rest _ := ty | return false
    let .lam _ arg value _ := body | return false
    unless dom == arg do return false
    ty := rest
    body := value
  let .app (.app (.const ``getObjTagNat [level]) discr) (.bvar 0) := body | return false
  let .sort outputLevel := ind.type.getForallBody | return false
  let expected := mkAppN (mkConst parent (ind.levelParams.map mkLevelParam))
    (Array.ofFn fun i : Fin count => mkBVar (count - i.val))
  return level == outputLevel && ty.isConstOf ``Nat && discr == expected

def hasOverride (env : Environment) (name : Name) : Bool :=
  (Compiler.implementedByAttr.getParam? env name).any fun impl =>
    impl != .str name "_impl" || !isTagImplementation env impl

end LLVQM.SourceCheck
