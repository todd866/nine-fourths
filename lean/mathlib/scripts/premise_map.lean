import Lean

open Lean

/-!
# Mechanical Premise-Dependency Map Extractor (`premise_map.lean`)

Inspects compiled Lean 4 environments (both `lean/mathlib` via `lake env lean --run`
and `lean/core` via `LEAN_PATH=... lean --run`) and emits a JSON record for every
requested headline theorem containing:

1. Exact signature hypotheses: explicit/implicit `Prop` arguments and project-defined
   `structure` arguments, recursively expanding every structure's `Prop` fields, nested
   project-structure fields, and data fields (e.g. `H1`, `H2`, `H2Coherent`, `Whole`,
   `Stepper`, `PhysicalConstants.G`, `LinearContains`, `InverseModScalars`, etc.).
2. Direct and transitive constant dependencies of the proof term (and separately of the type),
   restricted to the configured project module roots, grouped by declaring module and
   declaration kind (`theorem`, `def`, `structure`, `projection`, `inductive`, `ctor`).
3. Conjunction-bundle decomposition: splits top-level `And.intro`, `Prop`-structure `.mk`
   (e.g. `LaterBridges.mk`), and pure conjunction wrappers into atomic proof leaves, recording
   each leaf's own transitive module dependencies so conjunctions can be separated
   mechanically from genuine cross-domain proofs.
4. Standard axioms (`collectAxioms`) and docstrings (for mechanical `CONJECTURE` tag detection).
-/

namespace PremiseMap

private def parseCsvNames (s : String) : Array Name :=
  (s.splitOn ",").toArray.filterMap fun part =>
    let trimmed := part.trimAscii.toString
    if trimmed.isEmpty then none else some trimmed.toName

private def inProject (roots : Array Name) (modName : Name) : Bool :=
  roots.any (·.isPrefixOf modName)

private def isProjectConst (env : Environment) (roots : Array Name) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => inProject roots env.header.moduleNames[idx]!
  | none => false

private def constModule (env : Environment) (n : Name) : Option String :=
  env.getModuleIdxFor? n |>.map fun idx => env.header.moduleNames[idx]!.toString

private def constKind (env : Environment) (n : Name) : String :=
  if env.isProjectionFn n then
    "projection"
  else
    match env.find? n with
    | some (.thmInfo _) => "theorem"
    | some (.defnInfo _) => "def"
    | some (.inductInfo _) => if isStructure env n then "structure" else "inductive"
    | some (.ctorInfo _) => "ctor"
    | some (.recInfo _) => "rec"
    | some (.opaqueInfo _) => "opaque"
    | some (.axiomInfo _) => "axiom"
    | some (.quotInfo _) => "quot"
    | none => "unknown"

private def isPropStruct (env : Environment) (structName : Name) : Bool :=
  if !isStructure env structName then
    false
  else
    match env.find? structName with
    | some (.inductInfo ival) =>
      let rec endsInProp : Expr → Bool
        | .forallE _ _ b _ => endsInProp b
        | .sort .zero => true
        | _ => false
      endsInProp ival.type
    | _ => false

private def compactPP (e : Expr) (maxChars : Nat := 300) : MetaM String := do
  let raw := (← Meta.ppExpr e).pretty 120
  let single := " ".intercalate ((raw.splitOn "\n").map fun l => l.trimAscii.toString)
  if single.length <= maxChars then
    return single
  else
    return (single.take maxChars).toString ++ "..."

private def projectConstsInExpr (env : Environment) (roots : Array Name) (e : Expr) :
    Array String := Id.run do
  let mut seen : NameSet := {}
  let mut out : Array String := #[]
  for c in e.getUsedConstants do
    if !seen.contains c && isProjectConst env roots c then
      seen := seen.insert c
      out := out.push c.toString
  return out.qsort (· < ·)

/-- Transitive closure of project constants reachable from `startExpr`, following both
`value?` and `type` of visited project constants (matching Lean's `CollectAxioms` semantics,
restricted to `roots`). -/
private def collectProjectDeps (env : Environment) (roots : Array Name) (startExpr : Expr) :
    NameSet := Id.run do
  let mut visited : NameSet := {}
  let mut queue : Array Name := #[]
  let enqueue (n : Name) (vis : NameSet) (q : Array Name) : NameSet × Array Name :=
    if vis.contains n then (vis, q)
    else if isProjectConst env roots n then (vis.insert n, q.push n)
    else (vis, q)
  for c in startExpr.getUsedConstants do
    (visited, queue) := enqueue c visited queue
  let mut head := 0
  while head < queue.size do
    let cur := queue[head]!
    head := head + 1
    if let some info := env.find? cur then
      if let some v := info.value? (allowOpaque := true) then
        for c in v.getUsedConstants do
          (visited, queue) := enqueue c visited queue
      for c in info.type.getUsedConstants do
        (visited, queue) := enqueue c visited queue
  return visited

/-- Group a set of project constants by declaring module, separating theorems, defs,
structures, projections, and others. -/
private def groupDepsByModule (env : Environment) (deps : NameSet) : Json := Id.run do
  let mut byMod : Std.HashMap String (Array (String × String)) := {}
  for c in deps.toArray do
    if let some m := constModule env c then
      if c.isInternalDetail || isAuxRecursor env c || isNoConfusion env c then
        continue
      let k := constKind env c
      let cleanName :=
        let s := c.toString
        if s.startsWith "_private." then
          -- keep readable tail while marking private
          s
        else s
      byMod := byMod.alter m fun arr => some ((arr.getD #[]).push (cleanName, k))
  let mods := byMod.toArray.qsort fun a b => a.1 < b.1
  let entries := mods.map fun (m, items) =>
    let sorted := items.qsort fun a b => a.1 < b.1
    let thms := sorted.filter (·.2 == "theorem") |>.map (·.1)
    let defs := sorted.filter (·.2 == "def") |>.map (·.1)
    let structs := sorted.filter (fun p => p.2 == "structure" || p.2 == "inductive") |>.map (·.1)
    let projs := sorted.filter (·.2 == "projection") |>.map (·.1)
    let other := sorted.filter (fun p =>
      p.2 != "theorem" && p.2 != "def" && p.2 != "structure" &&
      p.2 != "inductive" && p.2 != "projection") |>.map (·.1)
    (m, Json.mkObj [
      ("theorems", toJson thms),
      ("defs", toJson defs),
      ("structures", toJson structs),
      ("projections", toJson projs),
      ("other", toJson other)
    ])
  return Json.mkObj entries.toList

/-- Recursively inspect a project-defined structure's own and inherited fields, classifying each
field as `prop_field`, `nested_structure_field`, or `data_field`. -/
private partial def inspectStructure (env : Environment) (roots : Array Name)
    (structName : Name) (depth : Nat := 3) (visited : NameSet := {}) : MetaM Json := do
  if depth == 0 || visited.contains structName then
    return Json.mkObj [("structure", toJson structName.toString), ("truncated", toJson true)]
  let visited' := visited.insert structName
  let numParams := match env.find? structName with
    | some (.inductInfo ival) => ival.numParams
    | _ => 0
  let fields := getStructureFields env structName
  let mut propFields : Array Json := #[]
  let mut nestedFields : Array Json := #[]
  let mut dataFields : Array Json := #[]
  for fname in fields do
    if let some projName := getProjFnForField? env structName fname then
      if let some projInfo := env.find? projName then
        let fieldJson ← Meta.forallBoundedTelescope projInfo.type (some (numParams + 1)) fun _ ftype => do
          let isP ← Meta.isProp ftype
          let headConst := ftype.getAppFn.constName?
          let pp ← compactPP ftype 220
          let pconsts := projectConstsInExpr env roots ftype
          let fq := s!"{structName}.{fname}"
          if isP then
            let nested := match headConst with
              | some hc =>
                if isProjectConst env roots hc && isStructure env hc then some hc else none
              | none => none
            let nestedInfo ← match nested with
              | some hc => some <$> inspectStructure env roots hc (depth - 1) visited'
              | none => pure none
            return ("prop", Json.mkObj [
              ("name", toJson fq),
              ("field", toJson fname.toString),
              ("owner", toJson structName.toString),
              ("head_const", toJson (headConst.map (·.toString))),
              ("type_pp", toJson pp),
              ("project_consts", toJson pconsts),
              ("nested_structure", toJson nestedInfo)
            ])
          else
            match headConst with
            | some hc =>
              if isProjectConst env roots hc && isStructure env hc && !visited'.contains hc then
                let sub ← inspectStructure env roots hc (depth - 1) visited'
                return ("nested", Json.mkObj [
                  ("name", toJson fq),
                  ("field", toJson fname.toString),
                  ("owner", toJson structName.toString),
                  ("target_structure", toJson hc.toString),
                  ("type_pp", toJson pp),
                  ("details", sub)
                ])
              else
                return ("data", Json.mkObj [
                  ("name", toJson fq),
                  ("field", toJson fname.toString),
                  ("owner", toJson structName.toString),
                  ("head_const", toJson hc.toString),
                  ("type_pp", toJson pp),
                  ("project_consts", toJson pconsts)
                ])
            | none =>
              return ("data", Json.mkObj [
                ("name", toJson fq),
                ("field", toJson fname.toString),
                ("owner", toJson structName.toString),
                ("head_const", Json.null),
                ("type_pp", toJson pp),
                ("project_consts", toJson pconsts)
              ])
        match fieldJson with
        | ("prop", j) => propFields := propFields.push j
        | ("nested", j) => nestedFields := nestedFields.push j
        | (_, j) => dataFields := dataFields.push j
  return Json.mkObj [
    ("structure", toJson structName.toString),
    ("module", toJson (constModule env structName)),
    ("is_prop", toJson (isPropStruct env structName)),
    ("prop_fields", .arr propFields),
    ("nested_structure_fields", .arr nestedFields),
    ("data_fields", .arr dataFields)
  ]

/-- Split a proof term along top-level `And.intro`, `Prop`-structure `.mk` (e.g. `LaterBridges.mk`),
`And.casesOn`/`And.rec`, `Exists.elim`/`Exists.casesOn` (preserving the existential witness's
dependencies on every split leaf), and pure conjunction theorem wrappers.
Each returned leaf is `(leafExpr, sharedContextExprs)`. -/
private partial def splitConjunctionLeaves (env : Environment) (roots : Array Name)
    (e : Expr) (unfoldDepth : Nat := 12) (ctx : Array Expr := #[]) :
    Array (Expr × Array Expr) :=
  match e with
  | .mdata _ inner => splitConjunctionLeaves env roots inner unfoldDepth ctx
  | .lam _ _ body _ => splitConjunctionLeaves env roots body unfoldDepth ctx
  | .letE _ _ v body _ =>
    splitConjunctionLeaves env roots (body.instantiate1 v) unfoldDepth ctx
  | _ =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    match fn.constName? with
    | some ``And.intro =>
      if args.size >= 4 then
        splitConjunctionLeaves env roots args[2]! unfoldDepth ctx ++
          splitConjunctionLeaves env roots args[3]! unfoldDepth ctx
      else #[(e, ctx)]
    | some ``Exists.elim | some ``Exists.casesOn =>
      -- Exists.elim {α} {p} {b} (h : ∃ x, p x) (k : ∀ a, p a → b)
      -- Exists.casesOn {α} {p} {motive} (t : ∃ x, p x) (k : ∀ a, p a → motive ...)
      if args.size >= 5 then
        let major := args[3]!
        let minor := args[4]!
        splitConjunctionLeaves env roots minor unfoldDepth (ctx.push major)
      else #[(e, ctx)]
    | some ``And.casesOn | some ``And.rec =>
      -- args: [a, b, motive, major, minor] (possibly extra args)
      if args.size >= 5 && unfoldDepth > 0 then
        let major := args[3]!
        let minor := args[4]!
        let extra := args.extract 5 args.size
        let reducedMajor :=
          match major.getAppFn.constName? with
          | some mn =>
            if isProjectConst env roots mn then
              match env.find? mn with
              | some (.thmInfo tval) =>
                (mkAppN tval.value major.getAppArgs).headBeta
              | _ => major
            else major
          | none => major
        if reducedMajor.getAppFn.constName? == some ``And.intro &&
            reducedMajor.getAppArgs.size >= 4 then
          let aPf := reducedMajor.getAppArgs[2]!
          let bPf := reducedMajor.getAppArgs[3]!
          let body := (mkAppN minor (#[aPf, bPf] ++ extra)).headBeta
          splitConjunctionLeaves env roots body (unfoldDepth - 1) ctx
        else
          -- Even if major does not reduce to And.intro, split minor keeping major in ctx
          -- Note: `minor` is a proper subterm of `e`, so do not consume `unfoldDepth` here
          -- (matching `Exists.elim` above and preventing deep `obtain` chains from stalling).
          splitConjunctionLeaves env roots minor unfoldDepth (ctx.push major)
      else #[(e, ctx)]
    | some cname =>
      match env.find? cname with
      | some (.ctorInfo cval) =>
        if isPropStruct env cval.induct && cval.numFields >= 2 &&
            args.size >= cval.numParams + cval.numFields then
          Id.run do
            let mut out := #[]
            for i in [cval.numParams : cval.numParams + cval.numFields] do
              out := out ++ splitConjunctionLeaves env roots args[i]! unfoldDepth ctx
            return out
        else #[(e, ctx)]
      | some (.thmInfo tval) =>
        if unfoldDepth > 0 && isProjectConst env roots cname then
          let probe := splitConjunctionLeaves env roots tval.value (unfoldDepth - 1) #[]
          if probe.size >= 2 then
            let applied := (mkAppN tval.value args).headBeta
            splitConjunctionLeaves env roots applied (unfoldDepth - 1) ctx
          else #[(e, ctx)]
        else #[(e, ctx)]
      | _ => #[(e, ctx)]
    | none => #[(e, ctx)]

private def analyzeConclusionKind (env : Environment) (e : Expr) : String :=
  let rec strip : Expr → Expr
    | .forallE _ _ b _ => strip b
    | .letE _ _ _ b _ => strip b
    | .mdata _ b => strip b
    | other => other
  let body := strip e
  match body.getAppFn.constName? with
  | some ``And => "conjunction"
  | some ``Iff => "iff"
  | some n =>
    if isPropStruct env n then
      if (getStructureFields env n).size >= 2 then "prop_structure_bundle" else "prop_structure"
    else "atomic"
  | none => "atomic"

private def inspectTheorem (env : Environment) (roots : Array Name) (declName : Name) :
    MetaM Json := do
  let some info := env.find? declName
    | return Json.mkObj [
        ("name", toJson declName.toString),
        ("found", toJson false)
      ]
  let modName := constModule env declName
  let kind := constKind env declName
  let doc ← findSimpleDocString? env declName (includeBuiltin := false)
  let axioms := (← collectAxioms declName).map (·.toString) |>.qsort (· < ·)
  let typePP ← compactPP info.type 500
  let conclKind := analyzeConclusionKind env info.type

  -- Extract signature arguments & structure premises
  let (hypotheses, projectTypeArgs, scalarArgs) ←
    Meta.forallTelescope info.type fun fvars _ => do
      let mut hyps : Array Json := #[]
      let mut ptypeArgs : Array Json := #[]
      let mut scalars : Array Json := #[]
      for fvar in fvars do
        let ldecl ← fvar.fvarId!.getDecl
        let bname := ldecl.userName.toString
        let btype := ldecl.type
        let binfo := ldecl.binderInfo
        if btype.isSort then
          continue
        let headConst := btype.getAppFn.constName?
        let headInProject := match headConst with
          | some hc => isProjectConst env roots hc
          | none => false
        if binfo.isInstImplicit && !headInProject then
          continue
        let isP ← Meta.isProp btype
        let pp ← compactPP btype 260
        let pconsts := projectConstsInExpr env roots btype
        let binderKind :=
          match binfo with
          | .default => "explicit"
          | .implicit => "implicit"
          | .strictImplicit => "strict_implicit"
          | .instImplicit => "instance"
        if isP then
          let structInfo ← match headConst with
            | some hc =>
              if isProjectConst env roots hc && isStructure env hc then
                some <$> inspectStructure env roots hc 3
              else pure none
            | none => pure none
          hyps := hyps.push <| Json.mkObj [
            ("binder", toJson bname),
            ("binder_info", toJson binderKind),
            ("arg_kind", toJson "prop_arg"),
            ("head_const", toJson (headConst.map (·.toString))),
            ("type_pp", toJson pp),
            ("project_consts", toJson pconsts),
            ("structure_details", toJson structInfo)
          ]
        else if headInProject && (headConst.any (isStructure env ·)) then
          let hc := headConst.get!
          let structInfo ← inspectStructure env roots hc 3
          hyps := hyps.push <| Json.mkObj [
            ("binder", toJson bname),
            ("binder_info", toJson binderKind),
            ("arg_kind", toJson "structure_arg"),
            ("head_const", toJson hc.toString),
            ("type_pp", toJson pp),
            ("project_consts", toJson pconsts),
            ("structure_details", structInfo)
          ]
        else if !pconsts.isEmpty then
          ptypeArgs := ptypeArgs.push <| Json.mkObj [
            ("binder", toJson bname),
            ("binder_info", toJson binderKind),
            ("arg_kind", toJson "project_type_arg"),
            ("head_const", toJson (headConst.map (·.toString))),
            ("type_pp", toJson pp),
            ("project_consts", toJson pconsts)
          ]
        else
          scalars := scalars.push <| Json.mkObj [
            ("binder", toJson bname),
            ("type_pp", toJson pp)
          ]
      return (hyps, ptypeArgs, scalars)

  -- Type dependencies
  let typeDeps := collectProjectDeps env roots info.type

  -- Proof term dependencies + conjunction leaf decomposition
  let (directProofDeps, transProofDeps, leafJsons, topSplitCount) :
      NameSet × NameSet × Array Json × Nat :=
    match info.value? (allowOpaque := true) with
    | some val =>
      let direct : NameSet := val.getUsedConstants.foldl (fun (acc : NameSet) c =>
        if isProjectConst env roots c then acc.insert c else acc) {}
      let trans : NameSet := collectProjectDeps env roots val
      -- Immediate top-level split (unfoldDepth = 0) vs unfolded split (unfoldDepth = 12)
      let topLeaves := splitConjunctionLeaves env roots val 0 #[]
      let leaves := splitConjunctionLeaves env roots val 12 #[]
      let ljs : Array Json := leaves.zipIdx.map fun ((leaf, lctx), idx) =>
        let allExprs : Array Expr := #[leaf] ++ lctx
        let lDirect : NameSet := allExprs.foldl (fun (acc : NameSet) ex =>
          ex.getUsedConstants.foldl (fun (a : NameSet) c =>
            if isProjectConst env roots c then a.insert c else a) acc) {}
        let lTrans : NameSet := allExprs.foldl (fun (acc : NameSet) ex =>
          let s := collectProjectDeps env roots ex
          s.toArray.foldl (fun (a : NameSet) c => a.insert c) acc) {}
        let lMods : Array String := (lTrans.toArray.filterMap (constModule env ·)).foldl
          (fun (s : Std.HashSet String) m => s.insert m) {} |>.toArray |>.qsort (· < ·)
        let lDirectNames : Array String := lDirect.toArray.map (·.toString) |>.qsort (· < ·)
        Json.mkObj [
          ("leaf_index", toJson idx),
          ("direct_consts", toJson lDirectNames),
          ("transitive_modules", toJson lMods),
          ("transitive_by_module", groupDepsByModule env lTrans)
        ]
      (direct, trans, ljs, topLeaves.size)
    | none => ({}, {}, #[], 0)

  let directMods : Array String := (directProofDeps.toArray.filterMap (constModule env ·)).foldl
    (fun (s : Std.HashSet String) m => s.insert m) {} |>.toArray |>.qsort (· < ·)
  let transMods : Array String := (transProofDeps.toArray.filterMap (constModule env ·)).foldl
    (fun (s : Std.HashSet String) m => s.insert m) {} |>.toArray |>.qsort (· < ·)
  let typeMods : Array String := (typeDeps.toArray.filterMap (constModule env ·)).foldl
    (fun (s : Std.HashSet String) m => s.insert m) {} |>.toArray |>.qsort (· < ·)

  -- Which structure projections from project structures are actually referenced in the proof?
  let usedProjections : Array String := transProofDeps.toArray.filter (env.isProjectionFn ·)
    |>.map (·.toString) |>.qsort (· < ·)

  return Json.mkObj [
    ("name", toJson declName.toString),
    ("found", toJson true),
    ("module", toJson modName),
    ("kind", toJson kind),
    ("conclusion_kind", toJson conclKind),
    ("top_conjunct_count", toJson topSplitCount),
    ("expanded_leaf_count", toJson leafJsons.size),
    ("axioms", toJson axioms),
    ("doc", toJson doc),
    ("type_pp", toJson typePP),
    ("hypotheses", .arr hypotheses),
    ("project_type_args", .arr projectTypeArgs),
    ("scalar_args", .arr scalarArgs),
    ("type_modules", toJson typeMods),
    ("direct_proof_modules", toJson directMods),
    ("transitive_proof_modules", toJson transMods),
    ("direct_proof_by_module", groupDepsByModule env directProofDeps),
    ("transitive_proof_by_module", groupDepsByModule env transProofDeps),
    ("used_projections", toJson usedProjections),
    ("proof_leaves", .arr leafJsons)
  ]

private structure CliArgs where
  modules : Array Name := #[]
  roots : Array Name := #[]
  targetsFile : Option String := none
  outFile : Option String := none

private def parseArgs : List String → CliArgs → IO CliArgs
  | [], acc => pure acc
  | "--modules" :: val :: rest, acc => parseArgs rest { acc with modules := parseCsvNames val }
  | "--roots" :: val :: rest, acc => parseArgs rest { acc with roots := parseCsvNames val }
  | "--targets" :: val :: rest, acc => parseArgs rest { acc with targetsFile := some val }
  | "--out" :: val :: rest, acc => parseArgs rest { acc with outFile := some val }
  | arg :: _, _ => throw (IO.userError s!"unknown or incomplete argument: {arg}")

def main (args : List String) : IO Unit := do
  let cfg ← parseArgs args {}
  if cfg.modules.isEmpty then
    throw (IO.userError "usage: lean --run scripts/premise_map.lean --modules M1,M2 --roots R1,R2 --targets targets.txt --out out.json")
  let some targetsPath := cfg.targetsFile
    | throw (IO.userError "missing --targets FILE")
  let some outPath := cfg.outFile
    | throw (IO.userError "missing --out FILE")
  let targetsText ← IO.FS.readFile targetsPath
  let targets := (targetsText.splitOn "\n").toArray.filterMap fun line =>
    let t := line.trimAscii.toString
    if t.isEmpty || t.startsWith "#" then none else some t.toName
  let roots := if cfg.roots.isEmpty then cfg.modules else cfg.roots

  initSearchPath (← findSysroot)
  unsafe enableInitializersExecution
  let imports := cfg.modules.map fun m => ({ module := m } : Import)
  let env ← importModules imports {} (loadExts := true) (level := .private)

  let opts : Options := maxHeartbeats.set Options.empty 0
  let results ← ({ env := env, opts := opts } : PPContext).runMetaM do
    targets.mapM (inspectTheorem env roots)

  let out := Json.mkObj [
    ("modules", toJson (cfg.modules.map (·.toString))),
    ("roots", toJson (roots.map (·.toString))),
    ("theorem_count", toJson results.size),
    ("theorems", .arr results)
  ]
  let path : System.FilePath := outPath
  if let some dir := path.parent then
    IO.FS.createDirAll dir
  IO.FS.writeFile path (out.pretty ++ "\n")
  IO.println s!"premise_map.lean: wrote {results.size} theorem records to {outPath}"

end PremiseMap

def main := PremiseMap.main
