import Lean

/-!
# Connectivity: which modules use which, by theorem use

Run from `lean/mathlib` after `lake build Unification`:

    lake env lean --run scripts/Connectivity.lean OUT.tsv

`tools/connectivity.py` runs this and reads the result. Imports do not count as joins here: a
join from module A to module B is a written declaration of A whose statement or proof refers to
a written declaration of B.

Every constant stored in a module of this repository (`Unification.*`, `Whole.*`) is attributed
to the written declaration it belongs to: `foo._proof_1`, `foo.eq_1`, `foo.match_1` and the
like belong to `foo`; constructors, recursors and projections belong to their type. The
constants each written declaration's type and value refer to are attributed the same way. A
generated constant whose owner lives in another module (an equation lemma made on demand for a
foreign definition) is skipped, so a module is credited only with what it states and proves.

Output, one tab-separated row per line:

* `M module` for every module of the repository in the import closure;
* `I module imported` for each direct import between such modules;
* `D module declaration kind` for every written declaration;
* `U sourceModule sourceDecl targetModule targetDecl where`, with `where` = `T` when the target
  appears in the source's statement (or a structure's fields), `P` when only in its proof or body.
  Only pairs with different modules are listed.
-/

open Lean Meta

namespace Connectivity

private def roots : Array Name := #[`Unification, `Whole]

private def inRepo (mod : Name) : Bool := roots.any (·.isPrefixOf mod)

private def hasRange (env : Environment) (n : Name) : Bool :=
  (declRangeExt.find? (level := .exported) env n <|>
    declRangeExt.find? (level := .server) env n).isSome

/-- Re-attach `n`'s private prefix to `m` when that private constant exists. -/
private def samePrivacy (env : Environment) (n m : Name) : Name :=
  match privatePrefix? n with
  | some p => let cand := p ++ m; if env.contains cand then cand else m
  | none => m

/-- The written declaration a constant belongs to: generated suffixes (`_proof_1`, `eq_1`,
`match_1`, `injEq`, `ext_iff`, ...) are climbed off to the nearest constant with a source range;
constructors, recursors and projections go to their type. -/
private def ownerOf (env : Environment) (n : Name) : Name := Id.run do
  let user := (privateToUserName? n).getD n
  let mut m := user
  while !m.isAnonymous && m.isInternalDetail do
    m := m.getPrefix
  let mut stored := if m == user then n else samePrivacy env n m
  -- Climb generated, range-less constants (`Foo.mk.injEq`, `foo.induct`) to their parent.
  while !hasRange env stored && !stored.isAnonymous && env.contains stored.getPrefix &&
      !(env.find? stored |>.any (·.isCtor)) do
    stored := stored.getPrefix
  let some info := env.find? stored | return stored
  match info with
  | .ctorInfo c => return c.induct
  | .recInfo r => return r.getMajorInduct
  | _ =>
    if let some proj := env.getProjectionFnInfo? stored then
      if let some (.ctorInfo c) := env.find? proj.ctorName then return c.induct
    if isAuxRecursor env stored || isNoConfusion env stored then
      return stored.getPrefix
    return stored

private def kindOf (env : Environment) (info : ConstantInfo) : String :=
  if isInstanceCore env info.name then "instance" else
  match info with
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "def"
  | .inductInfo _ => if isStructure env info.name then "structure" else "inductive"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | _ => "other"

private def displayName (n : Name) : String :=
  ((privateToUserName? n).getD n).toString

def run (out : System.FilePath) : MetaM Unit := do
  let env ← getEnv
  let mods := env.header.moduleNames.filter inRepo
  let mut lines : Array String := #[]
  for m in mods do
    lines := lines.push s!"M\t{m}"
    let some idx := env.getModuleIdx? m | continue
    for imp in env.header.moduleData[idx]!.imports do
      if inRepo imp.module then
        lines := lines.push s!"I\t{m}\t{imp.module}"
  -- Written declarations: owners that have a source range and are stored in a repo module.
  let mut written : NameMap Name := {}
  -- source owner ↦ (target owner ↦ in statement?)
  let mut uses : NameMap (NameMap Bool) := {}
  for m in mods do
    let some idx := env.getModuleIdx? m | continue
    for info in env.header.moduleData[idx]!.constants do
      let owner := ownerOf env info.name
      unless env.getModuleIdxFor? owner == some idx do continue
      unless hasRange env owner do continue
      written := written.insert owner m
      -- A constructor's type carries a structure's fields: that is its statement.
      let typeIsStatement := info.name == owner || info.isCtor
      let mut here := (uses.find? owner).getD {}
      let add := fun (acc : NameMap Bool) (inType : Bool) (e : Expr) => Id.run do
        let mut acc := acc
        for c in e.getUsedConstants do
          let t := ownerOf env c
          if t == owner then continue
          let some tIdx := env.getModuleIdxFor? t | continue
          if tIdx == idx then continue
          let tMod := env.header.moduleNames[tIdx.toNat]!
          unless inRepo tMod do continue
          acc := acc.insert t (inType || (acc.find? t).getD false)
        return acc
      here := add here typeIsStatement info.type
      if let some v := info.value? (allowOpaque := true) then
        here := add here false v
      uses := uses.insert owner here
  for (d, m) in written do
    let some info := env.find? d | continue
    lines := lines.push s!"D\t{m}\t{displayName d}\t{kindOf env info}"
  for (src, targets) in uses do
    let some sMod := written.find? src | continue
    for (tgt, inType) in targets do
      let some tIdx := env.getModuleIdxFor? tgt | continue
      let tMod := env.header.moduleNames[tIdx.toNat]!
      lines := lines.push
        s!"U\t{sMod}\t{displayName src}\t{tMod}\t{displayName tgt}\t{if inType then "T" else "P"}"
  IO.FS.writeFile out ("\n".intercalate lines.toList ++ "\n")

def main (args : List String) : IO Unit := do
  let [output] := args
    | throw (IO.userError "usage: lake env lean --run scripts/Connectivity.lean OUT.tsv")
  initSearchPath (← findSysroot)
  unsafe enableInitializersExecution
  -- Private data carries proof bodies and declaration ranges.
  let env ← importModules #[{ module := `Unification }] {} (loadExts := true) (level := .private)
  ({ env := env } : PPContext).runMetaM (run output)

end Connectivity

def main := Connectivity.main
