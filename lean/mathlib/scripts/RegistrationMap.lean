import Lean

/-!
Extract declaration uses for the registration map, including uses within
a file. Like Connectivity.lean, read proof bodies from the private environment.
The exported graph is scoped to the registration modules reached from the
reset, contact and memory entries, six local spine checks and selected
physical interfaces. It excludes external premises from other modules.
-/

open Lean

namespace RegistrationMap

def location (env : Environment) (n : Name) :=
  declRangeExt.find? (level := .exported) env n <|>
    declRangeExt.find? (level := .server) env n

def selected (m : Name) : Bool :=
  ((`Unification.RegistrationHeat).isPrefixOf m && !m.toString.contains "Prime") ||
    [`SpineOrbit, `SpineCompact, `SpineFlowSignal, `SpineDilation, `SpineCutBudget, `SpineInvariant,
     `Unification.Spine, `Unification.Landauer, `Unification.MeasurementAsErasure,
     `Unification.MeasuredSpacetime, `Unification.Jacobson, `Unification.LedgerFromRecords,
     `Unification.RegistrationClock, `Unification.SpineEmergentTime, `Unification.KerrNewman].contains m

/-- Credit projections, constructors and generated helper proofs to their
written parent. Skip constants without an identifiable source declaration. -/
def owner (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  guard (selected env.header.moduleNames[idx.toNat]!)
  let mut m := n
  if let some proj := env.getProjectionFnInfo? n then m := proj.ctorName
  while !m.isAnonymous && (m.isInternalDetail || (location env m).isNone) do
    m := m.getPrefix
  if let some (.ctorInfo c) := env.find? m then m := c.induct
  if let some (.recInfo r) := env.find? m then m := r.getMajorInduct
  guard (!m.isAnonymous && env.getModuleIdxFor? m == some idx)
  return m

def exportGraph (env : Environment) (out : IO.FS.Handle) : IO Unit := do
  let mut refs : NameMap (NameMap Bool) := {}
  for mod in env.header.moduleNames.filter selected do
    let some idx := env.getModuleIdx? mod | continue
    for info in env.header.moduleData[idx]!.constants do
      let some src := owner env info.name | continue
      let add := fun (targets : NameMap Bool) (statement : Bool) (e : Expr) => Id.run do
        let mut acc := targets
        for c in e.getUsedConstants do
          let some dst := owner env c | continue
          if dst != src then acc := acc.insert dst (statement || (acc.find? dst).getD false)
        return acc
      let mut targets := add ((refs.find? src).getD {}) (info.name == src || info.isCtor) info.type
      if let some body := info.value? (allowOpaque := true) then targets := add targets false body
      refs := refs.insert src targets
  for (src, targets) in refs do
    let some idx := env.getModuleIdxFor? src | continue
    let some loc := location env src | continue
    let some info := env.find? src | continue
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "definition"
      | .inductInfo _ => "type"
      | _ => "other"
    let mut links := #[]
    for (dst, statement) in targets do
      links := links.push (dst.toString, if statement then "statement" else "body")
    out.putStrLn (Json.mkObj [
      ("name", toJson src.toString), ("kind", toJson kind),
      ("module", toJson env.header.moduleNames[idx.toNat]!.toString),
      ("line", toJson loc.selectionRange.pos.line), ("links", toJson links)]).compress

end RegistrationMap

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected output JSONL path")
  initSearchPath (← findSysroot)
  unsafe enableInitializersExecution
  let env ← importModules #[{ module := `SpineInvariant }, { module := `SpineOrbit },
      { module := `Unification.RegistrationHeat.StreamReset },
      { module := `Unification.RegistrationHeat.ContactGeometry },
      { module := `Unification.RegistrationHeat.ContactRecovery },
      { module := `Unification.RegistrationHeat.RecordMemory }] {} (loadExts := true) (level := .private)
  IO.FS.withFile path .write (RegistrationMap.exportGraph env)
