import Lean
import Unification.HilbertHydrodynamics.ObserverResonance

open Lean
namespace OscillatorAudit
private def inProject (roots : Array Name) (modName : Name) : Bool :=
  roots.any (·.isPrefixOf modName)

private def isProjectConst (env : Environment) (roots : Array Name) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => inProject roots env.header.moduleNames[idx]!
  | none => false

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

private def checks : Array (Name × Array Name) := #[
    (`HilbertSpine.Harmonic.seed_gap, #[`HilbertSpine.Harmonic.basis_seed, `HilbertSpine.Harmonic.orbit_gap, `HilbertSpine.Harmonic.weak_escape, `HilbertSpine.Harmonic.projection_decay, `Unification.BitFromIt.FiniteLifts.tendsto_finiteTrunc, `HilbertSpine.Harmonic.pair_energy]),
    (`HilbertSpine.Harmonic.present_record, #[`HilbertSpine.Harmonic.registrar_cut_matches, `HilbertSpine.Harmonic.same_memory, `HilbertSpine.Harmonic.orbit_pairs, `Unification.TimeFromReversibleWhole.recordAt, `Unification.AgencyClause.AgencyInterface]),
    (`HilbertSpine.Harmonic.finite_registrar_limit, #[`HilbertSpine.Harmonic.finite_history_cut, `HilbertSpine.Harmonic.no_finite_forecast, `HilbertSpine.Harmonic.swap_arrival, `HilbertSpine.Harmonic.present_record, `HilbertSpine.Harmonic.pair_onto]),
    (`HilbertSpine.Harmonic.calibrated_orbit, #[`HilbertSpine.Harmonic.joint_identification, `HilbertSpine.Harmonic.calibrate, `HilbertSpine.Harmonic.future_agreement, `HilbertSpine.Harmonic.diagonal_estimate, `HilbertSpine.Harmonic.pair_injective]),
    (`HilbertSpine.Harmonic.oscillator_spine, #[`HilbertSpine.Harmonic.orbit_norm, `HilbertSpine.Harmonic.cycle_energy, `HilbertSpine.Harmonic.present_record, `HilbertSpine.Harmonic.weak_escape, `HilbertSpine.Harmonic.recover_energy, `HilbertSpine.Harmonic.population_limit, `HilbertSpine.Harmonic.orbit_gap]),
    (`HilbertSpine.Harmonic.driven_unique, #[`HilbertSpine.Harmonic.incident_eq, `HilbertSpine.Harmonic.calibrated, `HilbertSpine.Harmonic.evolution_unique, `HilbertSpine.Harmonic.bounded_evolution, `HilbertSpine.Harmonic.velocity_tangent, `HilbertSpine.Harmonic.slow_lipschitz]),
    (`HilbertSpine.Harmonic.refinement_limit, #[`HilbertSpine.Harmonic.strong_of_same_norm, `HilbertSpine.Harmonic.refinement_bound, `HilbertSpine.Harmonic.cycle_estimate, `HilbertSpine.Harmonic.bond_error, `HilbertSpine.Harmonic.flow_estimate, `HilbertSpine.Harmonic.scaled_pairs, `HilbertSpine.Harmonic.cycle_pairs]),
    (`HilbertSpine.Harmonic.tick_ne_stream, #[`HilbertSpine.Harmonic.instant_transfer, `HilbertSpine.Harmonic.amplified_deriv, `HilbertSpine.Harmonic.tick_third, `HilbertSpine.Harmonic.cycle_pairs]),
    (`HilbertSpine.Harmonic.pulse_symmetry, #[`HilbertSpine.Harmonic.reverse_stream, `HilbertSpine.Harmonic.reverse_velocity, `HilbertSpine.Harmonic.stream_evolves]),
    (`HilbertSpine.Harmonic.continuous_spine, #[`HilbertSpine.Harmonic.driven_unique, `HilbertSpine.Harmonic.stream_add, `HilbertSpine.Harmonic.stream_norm, `HilbertSpine.Harmonic.refinement_limit, `HilbertSpine.Harmonic.cut_flux, `HilbertSpine.Harmonic.bounded_growth_impossible, `HilbertSpine.Harmonic.no_mode_floor, `HilbertSpine.Harmonic.stream_weak, `HilbertSpine.Harmonic.stream_gap, `HilbertSpine.Harmonic.stream_population, `HilbertSpine.Chain.weighted_escape]),
    (`HilbertSpine.Harmonic.shared_gap, #[`HilbertSpine.Harmonic.orbit_gap, `HilbertSpine.Harmonic.weak_escape, `HilbertSpine.Harmonic.stream_gap, `HilbertSpine.Harmonic.continuous_cut_escape]),
    (`HilbertSpine.Harmonic.trace_forces_path, #[`HilbertSpine.Harmonic.driven_path, `HilbertSpine.Harmonic.driven_iff, `HilbertSpine.Harmonic.trace_injective, `HilbertSpine.Harmonic.trace_coordinates, `HilbertSpine.Harmonic.prepared_pos, `HilbertSpine.Harmonic.instant_transfer, `HilbertSpine.Harmonic.entry_deriv]),
    (`HilbertSpine.Harmonic.common_path, #[`HilbertSpine.Harmonic.driven_unique, `HilbertSpine.Harmonic.calibrated, `HilbertSpine.Harmonic.driven_iff]),
    (`HilbertSpine.Harmonic.trace_resolution, #[`HilbertSpine.Harmonic.distant_invisible, `HilbertSpine.Harmonic.window_locality, `HilbertSpine.Harmonic.allowance_upper, `HilbertSpine.Harmonic.local_rate, `HilbertSpine.Harmonic.compare_product, `HilbertSpine.Harmonic.trace_falls, `HilbertSpine.Harmonic.trace_vanishes, `HilbertSpine.Harmonic.trace_distinguishes]),
    (`HilbertSpine.Harmonic.detector_limit, #[`HilbertSpine.Harmonic.decoder_floor, `HilbertSpine.Harmonic.trace_resolution, `HilbertSpine.Harmonic.distant_separation]),
    (`HilbertSpine.Harmonic.coupled_bonds, #[`HilbertSpine.Harmonic.coupled_rate, `HilbertSpine.Harmonic.incident_eq, `HilbertSpine.Harmonic.calibrated, `HilbertSpine.Harmonic.stream_evolves]),
    (`HilbertSpine.Harmonic.coupled_swap, #[`HilbertSpine.Harmonic.stream_mirror, `HilbertSpine.Harmonic.coupled_mix]),
    (`HilbertSpine.Harmonic.partner_gain, #[`HilbertSpine.Harmonic.stream_gap, `HilbertSpine.Harmonic.stream_weak]),
    (`HilbertSpine.Harmonic.observer_spine, #[`HilbertSpine.Harmonic.carrier_match, `HilbertSpine.Harmonic.rotor_injective, `HilbertSpine.Harmonic.coupled_bonds, `HilbertSpine.Harmonic.coupled_energy, `HilbertSpine.Harmonic.coupled_inverse, `HilbertSpine.Harmonic.coupled_distance, `HilbertSpine.Harmonic.local_agreement, `HilbertSpine.Harmonic.identical_pair_trace, `HilbertSpine.Harmonic.partner_difference, `HilbertSpine.Harmonic.silent_below]),
    (`HilbertSpine.Harmonic.partner_not_from_prefix, #[`HilbertSpine.Harmonic.identical_pair_trace, `HilbertSpine.Harmonic.partner_difference, `HilbertSpine.Harmonic.encounter_start]),
    (`HilbertSpine.Harmonic.relative_identification, #[`HilbertSpine.Harmonic.trace_injective, `HilbertSpine.Harmonic.trace_coordinates, `HilbertSpine.Harmonic.instant_transfer])]

private def excluded : Array Name := #[`Unification.AgencyClause.commit_costs_landauer, `Unification.AgencyClause.infinite_side_never_recurs]

run_cmd do
  let env ← getEnv
  for (root, expected) in checks do
    let some info := env.find? root | throwError "Missing theorem {root}"
    let some proof := info.value? (allowOpaque := true) | throwError "Missing proof {root}"
    let used := collectProjectDeps env #[`Unification, `Whole, `Vendor] proof
    for target in expected do
      unless used.contains target do
        throwError "Missing dependency {root} -> {target}"
    for target in excluded do
      unless (env.find? target).isSome do
        throwError "Missing control {target}"
      if used.contains target then
        throwError "Unexpected dependency {root} -> {target}"
    logInfo m!"CHECKED {root} {expected.size} positive and {excluded.size} negative checks"

run_cmd do
  let env ← getEnv
  let root := `HilbertSpine.Harmonic.coupled
  let some info := env.find? root | throwError "Missing dynamics"
  let some value := info.value? (allowOpaque := true) | throwError "Missing evolution definition"
  let used := collectProjectDeps env #[`Unification, `Whole, `Vendor] value
  unless used.contains `HilbertSpine.Harmonic.stream do
    throwError "Missing continuous evolution"
  for name in #[`HilbertSpine.Harmonic.prefixTrace, `HilbertSpine.Harmonic.readEnergy, `HilbertSpine.Harmonic.firstTrace, `Unification.BitFromIt.FiniteLifts.finiteTrunc, `Unification.TimeFromReversibleWhole.recordAt, `Unification.AgencyClause.AgencyInterface] do
    unless (env.find? name).isSome do
      throwError "Missing measurement control {name}"
    if used.contains name then
      throwError "Unexpected measurement dependency {name}"
  logInfo "CHECKED HilbertSpine.Harmonic.coupled 1 positive and 6 negative checks"

end OscillatorAudit
