import Lean

open Lean

namespace ExportGraph

private def moduleRoots : Array Name := #[`Whole, `Unification, `Speculative, `Audit]

private def apexes : Array Name :=
  #[`Unification.Chain.unification, `Unification.Spine.spine]

-- The premise and hinge objects named in turbulence-ninefourths/docs/MAP.md,
-- plus the restoring-machine and inverse-Laplacian hypotheses.
private def premiseNames : List String :=
  ["H1", "H2", "WholeProductScaling", "NineFourthsScaling", "SeparatedProductPolicy",
   "CollapseReadout", "ContinuumTurbulenceBridge", "TurbulentWhole", "WholeLawHypothesis",
   "WholeUpstream", "HasTriangleContent", "CodeLayer", "CodeBoundWhole", "PushResponse",
   "RestoresAfterEachProduct", "InverseModScalars", "BoundedRateChannel", "CosmicBoundedWhole",
   "ReynoldsLadder", "Flow", "IntelligentSystem", "LaterBridges", "RegisteredClock",
   "InertialCascadeRegime", "MemoryRegistrarModel", "Pencils", "Region",
   "UnitaryEvaporationSchedule", "BekensteinBoundedSchedule", "TwoDesignEnsemble",
   "QuantumCodeShadow", "ConservedFLRW", "FLRWHistory", "GreybodyEmissionChannel",
   "AreaLawTransition", "EffectProbability", "RecordFunctional", "ThermodynamicProcess",
   "ThermalBath", "KolmogorovScaling", "ViscousClock", "EinsteinBoostPostulates",
   "HorizonGeometry", "HorizonThermo", "SpacetimeDiffGeom", "UniformDensityPressure",
   "SignSymmetricEnsemble", "ClockedSinglePartLaw", "GlobalCentralClock",
   "SuppliedCentralClock", "LightRoundTrip", "SyncProcess", "CentralClock",
   "ZeitlinFluid", "ViscousZeitlinFluid", "CoupledPair", "CoadvectedPair",
   "SteadyRegistrar", "EncodingProcess", "FlowModel", "DeSitterStaticRegistrar",
   "BLStaticRegistrar", "ZAMORegistrar", "StaticRegistrar", "PhysicalConstants",
   "Registrar", "FiniteQuantumLaws", "KillingCartanInput"]

private def mentionsPremise (doc : String) : Bool :=
  let words := (doc.splitToList fun c => !(c.isAlphanum || c == '_' || c == '\'')).filter (!·.isEmpty)
  words.any premiseNames.contains ||
    (words.zip (words.drop 1)).any fun (a, b) => a.toLower == "premise" && b == "P"

private def hypothesisArguments (env : Environment) (type : Expr) : NameSet := Id.run do
  let mut type := type
  let mut names := {}
  while let .forallE _ domain body _ := type do
    if let some name := domain.getAppFn.constName? then
      if isStructure env name then
        names := names.insert name
    type := body
  return names

private structure LibraryModule where
  name : Name
  idx : ModuleIdx
  layer : Name

private structure GraphDecl where
  info : ConstantInfo
  moduleIndex : Nat
  kind : String
  line : Nat
  deriving Inhabited

private def moduleFile (name : Name) : String :=
  name.toString.replace "." "/" ++ ".lean"

private def moduleIntro (env : Environment) (name : Name) : Option String := do
  let first ← (← getModuleDoc? env name)[0]?
  let lines := first.doc.trimAscii.toString.splitOn "\n"
  let paragraph := "\n".intercalate (lines.takeWhile fun line => !line.trimAscii.isEmpty)
  if paragraph.isEmpty then none else some paragraph

private def declKind (env : Environment) (info : ConstantInfo) : Option String :=
  match info with
  | .thmInfo _ => some "theorem"
  | .defnInfo _ => some "def"
  | .inductInfo _ => some (if isStructure env info.name then "structure" else "inductive")
  | .opaqueInfo _ | .axiomInfo _ => some "other"
  | .ctorInfo _ | .recInfo _ | .quotInfo _ => none

private def moduleDecls (env : Environment) (mod : LibraryModule) (index : Nat) :
    CoreM (Array GraphDecl) := do
  let mut decls := #[]
  for info in env.header.moduleData[mod.idx]!.constants do
    let name := info.name
    if env.getModuleIdxFor? name != some mod.idx ||
        name.isInternalDetail || isAuxRecursor env name || isNoConfusion env name ||
        Meta.isMatcherCore env name || Meta.isMatcherLikeCore env name ||
        env.isProjectionFn name || Meta.isInstanceCore env name then
      continue
    let some kind := declKind env info | continue
    -- Generated helpers without a declaration of their own have no source range.
    let some ranges ← findDeclarationRangesCore? name | continue
    decls := decls.push ⟨info, index, kind, ranges.selectionRange.pos.line⟩
  return decls.qsort fun a b => a.info.name.toString < b.info.name.toString

private def dependencies (env : Environment) (decl : GraphDecl) : NameSet := Id.run do
  let info := decl.info
  let addConstants := fun (names : NameSet) (e : Expr) =>
    e.getUsedConstants.foldl (·.insert ·) names
  let mut names := addConstants {} info.type
  if let some value := info.value? (allowOpaque := true) then
    names := addConstants names value
  if decl.kind == "structure" then
    for field in getStructureFields env info.name do
      if let some proj := (getProjFnForField? env info.name field).bind env.find? then
        names := addConstants names proj.type
    -- Each projection type takes the structure itself as a receiver.
    names := names.erase info.name
  return names

private def declJson (env : Environment) (arguments : NameSet) (decl : GraphDecl) : MetaM Json := do
  let info := decl.info
  let name := info.name
  let doc ← findSimpleDocString? env name (includeBuiltin := false)
  let type := ((← Meta.ppExpr info.type).pretty 100).take 600 |>.toString
  let axioms := (← collectAxioms name).map (·.toString) |>.qsort (· < ·)
  let role : Option String :=
    if apexes.contains name then some "apex"
    else if (decl.kind == "structure" || decl.kind == "def") &&
        (arguments.contains name || premiseNames.contains name.getString! ||
          doc.any mentionsPremise) then some "hypothesis"
    else none
  return Json.mkObj [
    ("id", toJson name.toString), ("m", toJson decl.moduleIndex), ("k", toJson decl.kind),
    ("doc", toJson doc), ("line", toJson decl.line), ("type", toJson type),
    ("ax", toJson axioms), ("role", toJson role)]

private def moduleEdge (source target count : Nat) (kind : String) : Json :=
  .arr #[toJson source, toJson target, toJson count, toJson kind]

def exportGraph (generated commit : String) : MetaM Json := do
  let env ← getEnv
  let modules := env.header.moduleNames.filterMap fun name => do
    let layer ← moduleRoots.find? (·.isPrefixOf name)
    let idx ← env.getModuleIdx? name
    return (⟨name, idx, layer⟩ : LibraryModule)
  let modules := modules.qsort fun a b => a.name.toString < b.name.toString

  let mut moduleRows := #[]
  let mut moduleIndices : Std.HashMap Name Nat := {}
  let mut decls := #[]
  for (mod, i) in modules.zipIdx do
    let here ← moduleDecls env mod i
    decls := decls ++ here
    moduleIndices := moduleIndices.insert mod.name i
    moduleRows := moduleRows.push <| Json.mkObj [
      ("id", toJson mod.name.toString), ("file", toJson (moduleFile mod.name)),
      ("layer", toJson mod.layer.toString), ("doc", toJson (moduleIntro env mod.name)),
      ("decls", toJson here.size)]

  let mut arguments : NameSet := {}
  for apex in apexes do
    let some info := env.find? apex | throwError "missing apex {apex}"
    arguments := arguments ++ hypothesisArguments env info.type

  let indices : Std.HashMap Name Nat :=
    decls.zipIdx.foldl (fun acc (decl, i) => acc.insert decl.info.name i) {}
  let mut edges := #[]
  let mut uses : Std.HashMap (Nat × Nat) Nat := {}
  for (decl, i) in decls.zipIdx do
    let targets := (dependencies env decl).toArray.filterMap (indices[·]?) |>.qsort (· < ·)
    for j in targets do
      edges := edges.push (Json.arr #[toJson i, toJson j])
      let pair := (decl.moduleIndex, decls[j]!.moduleIndex)
      uses := uses.alter pair fun count => some (count.getD 0 + 1)

  let mut moduleEdges := #[]
  for (mod, i) in modules.zipIdx do
    let imports := env.header.moduleData[mod.idx]!.imports
    for j in [:modules.size] do
      if let some count := uses[(i, j)]? then
        moduleEdges := moduleEdges.push (moduleEdge i j count "uses")
    for j in (imports.filterMap fun imp => moduleIndices[imp.module]?).qsort (· < ·) do
      moduleEdges := moduleEdges.push (moduleEdge i j 1 "imports")

  return Json.mkObj [
    ("generated", toJson generated), ("commit", toJson commit), ("modules", .arr moduleRows),
    ("decls", .arr (← decls.mapM (declJson env arguments))), ("edges", .arr edges),
    ("moduleEdges", .arr moduleEdges)]

def main (args : List String) : IO Unit := do
  let [output] := args | throw (IO.userError "usage: lean --run scripts/ExportGraph.lean OUT.json")
  initSearchPath (← findSysroot)
  -- Load private and server data so theorem bodies, ranges and docstrings are available.
  unsafe enableInitializersExecution
  let env ← importModules (moduleRoots.map fun name => { module := name }) {}
    (loadExts := true) (level := .private)
  let generated := (← IO.Process.run { cmd := "date", args := #["-u", "+%Y-%m-%dT%H:%M:%SZ"] })
    |>.trimAscii.toString
  let commit := (← IO.Process.run { cmd := "git", args := #["rev-parse", "--short", "HEAD"] })
    |>.trimAscii.toString
  let graph ← ({ env := env } : PPContext).runMetaM (exportGraph generated commit)
  let path : System.FilePath := output
  if let some dir := path.parent then
    IO.FS.createDirAll dir
  IO.FS.writeFile path (graph.compress ++ "\n")

end ExportGraph

def main := ExportGraph.main
