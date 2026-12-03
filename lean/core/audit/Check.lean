import Lean

open Lean

/-- Inspect freshly compiled modules, including private and compiler-generated theorems. -/
unsafe def main (modules : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let imports := modules.toArray.map fun name => { module := name.toName : Import }
  let env ← importModules imports {} (loadExts := true) (level := .private)
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut total := 0
  for imp in imports do
    let some idx := env.getModuleIdx? imp.module
      | throw <| IO.userError s!"missing compiled module {imp.module}"
    let mut count := 0
    for info in env.header.moduleData[idx]!.constants do
      match info with
      | .axiomInfo _ => throw <| IO.userError s!"{imp.module} declares axiom {info.name}"
      | .thmInfo _ =>
        let deps ← (collectAxioms info.name : CoreM _).toIO'
          { fileName := "<core audit>", fileMap := default } { env }
        let bad := deps.filter fun dep => !allowed.contains dep
        unless bad.isEmpty do
          throw <| IO.userError s!"{info.name} uses forbidden axioms: {bad}"
        count := count + 1
      | _ => pure ()
    IO.println s!"{imp.module}: {count} compiled theorem constants checked"
    total := total + count
  if total == 0 then throw <| IO.userError "no compiled core theorems found"
  IO.println s!"axiom audit: {total} compiled theorem constants across {modules.length} core modules"
