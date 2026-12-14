import Unification.RootNineFourths
import Whole.K41RecordSide
import Unification.Foundations
import Unification.SliceVsContainerDelta
import Unification.MovingSurfaceArrow
import Unification.CosmologicalDelta
import Unification.BlackHole
import Unification.Cosmology

/-!
# Cross-domain conjunction bundles, premise countermodels, and standalone cosmology comparisons

**Conjunction-bundle notice:**
The three top-level theorems in Part 1 (`horizon_vs_container_reynolds_one_ninth_gap_bundle`,
`k41_root_fluid_horizon_interlock_bundle`, `universal_reversible_cut_interlock_bundle`) are
**conjunction bundles** (`And.intro`) over separate domain hypotheses. They do **not** satisfy
interlock criteria `I1` (root-only hypotheses) or `I3` (a single emergent conclusion whose proof
composes the contributing domains), and are therefore demoted to `*_bundle` names (retaining
deprecated aliases only for existing downstream callers and scripts).

**Canonical spine entry point:** For the unified seven-item capstone theorem across the whole
repository, see `Unification.Spine.emergent_spacetime` (`Unification/Spine.lean`).

For genuine single-conclusion cross-domain chains satisfying `I1–I3`, see:
- `Unification.Interlock` (`cut_clock_interlock`), and
- `Unification.InterlockChains` (`viscous_arrow_to_geometry`, `kac_viscous_arrow_to_geometry`,
  `viscous_arrow_d3_exceeds_horizon_area`, `ledger_flow_ckn_container_reynolds_ratio_le`,
  `alignment_arrow_raises_horizon_area`, `alignment_arrow_forces_hubble_deceleration`,
  `viscous_arrow_bounds_cosmic_area_per_hubble_time`).

Part 2 gives four countermodels for individual premises. Part 3 compares the equation of
state at different scale factors in a constant-ε model. Its second result pairs a limit
of the defined Reynolds formulas with an independent inequality for the matter deficit.
-/

namespace Unification.CrossDomainInterlock

open Filter Topology

/-! ## Part 1: Demoted Conjunction Bundles (Failing `I1` / `I3`) -/

/-- **Demoted conjunction bundle (`horizon_vs_container_reynolds_one_ninth_gap_bundle`):**
    **Conjunction notice:** This theorem is a 4-way conjunction (`And.intro`) packaging the raw
    exponent identity `N_H^(4/9) / N_H^(1/3) = N_H^(1/9)`, its divergence as `N_H → ∞`, and the
    two algebraic clauses of `Foundations.ckn_container_vs_horizon_reynolds_gap`. No single
    conclusion chains those four clauses together because the first two are pure real-exponent
    identities independent of `pc` and `Foundations.maxContainerRe`.

    For the genuine single-conclusion replacement composing `K41FromLedger` +
    `Whole.SelfUpdateRecorder` (no `H1`) + CKN bulk entropy + horizon capacity into one inequality,
    see `Unification.InterlockChains.ledger_flow_ckn_container_reynolds_cap` and
    `Unification.InterlockChains.ledger_flow_ckn_container_reynolds_ratio_le`. -/
theorem horizon_vs_container_reynolds_one_ninth_gap_bundle (pc : BlackHole.PhysicalConstants) :
    (∀ NH : ℝ, 0 < NH →
      NH ^ ((4 : ℝ) / 9) / NH ^ ((1 : ℝ) / 3) = NH ^ ((1 : ℝ) / 9)) ∧
    Tendsto (fun NH : ℝ => NH ^ ((4 : ℝ) / 9) / NH ^ ((1 : ℝ) / 3)) atTop atTop ∧
    (∀ C L : ℝ, 0 < C → 0 < L →
      Foundations.maxContainerRe C (Foundations.planckLength pc) L /
          Foundations.maxHorizonRe pc L =
        (C * Real.log 2 / Real.pi) ^ ((4 : ℝ) / 9) *
          (L / Foundations.planckLength pc) ^ (-(2 : ℝ) / 9)) ∧
    (∀ C : ℝ, 0 < C →
      Tendsto
        (fun L : ℝ => Foundations.maxContainerRe C (Foundations.planckLength pc) L /
          Foundations.maxHorizonRe pc L)
        atTop (𝓝 0)) := by
  have hpow : ∀ NH : ℝ, 0 < NH →
      NH ^ ((4 : ℝ) / 9) / NH ^ ((1 : ℝ) / 3) = NH ^ ((1 : ℝ) / 9) := by
    intro NH hNH
    rw [← Real.rpow_sub hNH]
    congr 1
    norm_num
  have ht_19 : Tendsto (fun NH : ℝ => NH ^ ((1 : ℝ) / 9)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 9)
  have ht_div : Tendsto (fun NH : ℝ => NH ^ ((4 : ℝ) / 9) / NH ^ ((1 : ℝ) / 3)) atTop atTop := by
    refine ht_19.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with NH hNH
    exact (hpow NH hNH).symm
  obtain ⟨_, hgap_eq, hgap_lim⟩ := Foundations.ckn_container_vs_horizon_reynolds_gap.{0} pc
  exact ⟨hpow, ht_div, hgap_eq, hgap_lim⟩

@[deprecated horizon_vs_container_reynolds_one_ninth_gap_bundle (since := "v0.4")]
alias horizon_vs_container_reynolds_one_ninth_gap :=
  horizon_vs_container_reynolds_one_ninth_gap_bundle

/-- **Demoted conjunction bundle (`k41_root_fluid_horizon_interlock_bundle`):**
    **Conjunction notice:** This theorem is a 5-way conjunction (`And.intro`) over separate
    domain inputs — a Schwarzschild registrar `regBH` on `record_comm`, a separate fluid registrar
    `regV` on `recV`, an asymptotic family `(Kfn, γfn)`, and a postulated
    `MovingSurfaceArrow.StosszahlansatzBridge` — proved by pasting
    `RootNineFourths.commutator_turbulent_record_exceeds_horizon` beside
    `MovingSurfaceArrow.stosszahlansatz_k41_heat_floor`. No single conclusion uses all five
    separate inputs together (`regBH` and `regV` are never linked, and the asymptotic `ω = 9/4`
    iff uses independent `(Kfn, γfn)`).

    For the genuine single-conclusion replacement composing `K41FromLedger` +
    `Whole.SelfUpdateRecorder` + `StosszahlFromErasure` (discharging `StosszahlansatzBridge`) +
    `ErasureIntoGeometry` into one inequality, see
    `Unification.InterlockChains.viscous_arrow_to_geometry`,
    `Unification.InterlockChains.kac_viscous_arrow_to_geometry`, and
    `Unification.InterlockChains.viscous_arrow_d3_exceeds_horizon_area`. -/
theorem k41_root_fluid_horizon_interlock_bundle
    {Cell : Type*} {N n d : ℕ} {Re K γ ω_rank τ : ℝ} {ι : Type} [Fintype ι]
    (hN : 2 * n ≤ N) (hRe : 0 < Re) (hK : 0 < K) (hK2 : 2 ≤ Re ^ ((3 : ℝ) / 4))
    (hrate : γ = Re * K ^ (2 / 3 : ℝ)) (hbal : γ = K ^ 2)
    (Kfn : ℝ → ℝ) (γfn : ℝ → ℝ → ℝ)
    (hbal_ev : ∀ᶠ R in atTop, 0 < Kfn R ∧
      γfn R (Kfn R) = R * (Kfn R) ^ (2 / 3 : ℝ) ∧
      γfn R (Kfn R) = (Kfn R) ^ 2)
    (hexp : Tendsto (fun m : ℕ => Real.log (Whole.recordMatrixRank m) / Real.log m)
      atTop (𝓝 ω_rank))
    (ω_ext : RootNineFourths.ExternalOmegaNineFourths) (hn_ext : ω_ext.n₀ ≤ n)
    (alg : RootNineFourths.BilinearAlg ℝ (fun A B : Whole.Square N ℝ => A * B - B * A) ι)
    {record_comm : Registration.Record Cell} (P_comm : RootNineFourths.PremiseP alg record_comm)
    (dict : RootNineFourths.ModeDictionary n Re)
    (pc : BlackHole.PhysicalConstants) {M : ℝ} (hM : 0 < M)
    (regBH : Registration.Registrar Cell) (hTempBH : regBH.kT = pc.kB * BlackHole.hawkingTemp pc M)
    (hcapBH : BlackHole.bhBits pc M < ω_ext.c * (dict.f Re) ^ ((9 : ℝ) / 4))
    (bridge : MovingSurfaceArrow.StosszahlansatzBridge) (hτ : 0 < τ)
    (hcutV : Whole.RecordRestriction (Whole.resolvedVertex ⌊K⌋₊) (Whole.channelProduct (Fin d)))
    (hcorr : (d : ℝ) ≤ bridge.R_corr * τ)
    (regV : Registration.Registrar Cell) (recV : Registration.Record Cell)
    (hkT_V : regV.kT = bridge.kB * bridge.T) (hPV : (d : ℝ) ≤ (recV.card : ℝ)) :
    K = Re ^ (3 / 4 : ℝ) ∧
    (Tendsto (fun R => Real.log (Whole.maximalRecordSide ⌊Kfn R⌋₊) / Real.log R) atTop (𝓝 1) ↔
      ω_rank = 9 / 4) ∧
    (BlackHole.bhEntropy pc M < (record_comm.card : ℝ) * (pc.kB * Real.log 2) ∧
      BlackHole.massEnergy pc M / 2 < regBH.recordHeat record_comm) ∧
    ((1 : ℝ) / 64) * (bridge.kB * bridge.T * Real.log 2) * Re ^ ((9 : ℝ) / 4) ≤
      regV.recordHeat recV ∧
    ((1 : ℝ) / 64) * (bridge.kB * bridge.T * Real.log 2) * Re ^ ((9 : ℝ) / 4) ≤
      bridge.ε_visc * τ := by
  have hbh := RootNineFourths.commutator_turbulent_record_exceeds_horizon
    hN ω_ext hn_ext alg P_comm dict pc hM regBH hTempBH hcapBH
  obtain ⟨hK_eq, hiff, hheatV, hviscV⟩ := MovingSurfaceArrow.stosszahlansatz_k41_heat_floor
    hRe hK hK2 hrate hbal bridge hτ hcutV hcorr regV recV hkT_V hPV Kfn γfn hbal_ev hexp
  exact ⟨hK_eq, hiff, hbh, hheatV, hviscV⟩

@[deprecated k41_root_fluid_horizon_interlock_bundle (since := "v0.4")]
alias k41_root_fluid_horizon_interlock := k41_root_fluid_horizon_interlock_bundle

/-- **Demoted conjunction bundle (`universal_reversible_cut_interlock_bundle`):**
    **Conjunction notice:** This theorem is a 10-way conjunction (`And.intro`) over ~40 separate
    domain-specific hypotheses (an FLRW history `U`, a Hawking registrar `regBH`, a separate fluid
    registrar `regV`, a commutator algorithm `alg`, a postulated `StosszahlansatzBridge`, a
    sign-invariant `Sym3` probability measure with zero singular mass `μ`, and separate slice-cosmology parameters
    `Ωm₀, ε_slice, a`), proved by evaluating five unrelated module theorems side by side. No
    honest single-conclusion chain composes all ten clauses because their domain inputs (e.g., the
    `Sym3` cosmic-web measure `μ`, the separate Schwarzschild mass `M`, the `N_H^(1/9)` identity,
    and the asymptotic `ω = 9/4` family) do not feed into one another.

    For genuine single-conclusion cross-domain chains satisfying `I1–I3`, see
    `Unification.Interlock.cut_clock_interlock` and `Unification.InterlockChains`. -/
theorem universal_reversible_cut_interlock_bundle
    {Cell A B : Type*} [Fintype A] [Nonempty A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {pc : BlackHole.PhysicalConstants} (U : SliceVsContainerDelta.DiffFLRW pc)
    (regU : ℝ → Registration.Registrar Cell)
    (hTempU : ∀ s : ℝ, (regU s).kT = (Cosmology.apparentBath U.toFLRWHistory s).kT)
    {T_win : ℕ} (encode : ℝ → Coherence.History A T_win → B)
    (run : ∀ s : ℝ,
      Coherence.EncodingProcess (Cosmology.apparentBath U.toFLRWHistory s) (encode s))
    (overflow : Fintype.card B < Fintype.card A ^ T_win)
    {Δt : ℝ} (hΔt : 0 < Δt)
    (hBalanceU : ∀ s : ℝ,
      (regU s).minHeat (deriv (Cosmology.apparentBits U.toFLRWHistory) s) =
        Cosmology.apparentHeatFlux U.toFLRWHistory s +
          (regU s).minHeat (Foundations.overflowBitRate (run s) Δt))
    {N n d : ℕ} {Re K γ ω_rank τ : ℝ} {ι : Type} [Fintype ι]
    (hN : 2 * n ≤ N) (hRe : 0 < Re) (hK : 0 < K) (hK2 : 2 ≤ Re ^ ((3 : ℝ) / 4))
    (hrate : γ = Re * K ^ (2 / 3 : ℝ)) (hbal : γ = K ^ 2)
    (Kfn : ℝ → ℝ) (γfn : ℝ → ℝ → ℝ)
    (hbal_ev : ∀ᶠ R in atTop, 0 < Kfn R ∧
      γfn R (Kfn R) = R * (Kfn R) ^ (2 / 3 : ℝ) ∧
      γfn R (Kfn R) = (Kfn R) ^ 2)
    (hexp : Tendsto (fun m : ℕ => Real.log (Whole.recordMatrixRank m) / Real.log m)
      atTop (𝓝 ω_rank))
    (ω_ext : RootNineFourths.ExternalOmegaNineFourths) (hn_ext : ω_ext.n₀ ≤ n)
    (alg : RootNineFourths.BilinearAlg ℝ (fun X Y : Whole.Square N ℝ => X * Y - Y * X) ι)
    {record_comm : Registration.Record Cell} (P_comm : RootNineFourths.PremiseP alg record_comm)
    (dict : RootNineFourths.ModeDictionary n Re)
    {M : ℝ} (hM : 0 < M)
    (regBH : Registration.Registrar Cell) (hTempBH : regBH.kT = pc.kB * BlackHole.hawkingTemp pc M)
    (hcapBH : BlackHole.bhBits pc M < ω_ext.c * (dict.f Re) ^ ((9 : ℝ) / 4))
    (bridge : MovingSurfaceArrow.StosszahlansatzBridge) (hτ : 0 < τ)
    (hcutV : Whole.RecordRestriction (Whole.resolvedVertex ⌊K⌋₊) (Whole.channelProduct (Fin d)))
    (hcorr : (d : ℝ) ≤ bridge.R_corr * τ)
    (regV : Registration.Registrar Cell) (recV : Registration.Record Cell)
    (hkT_V : regV.kT = bridge.kB * bridge.T) (hPV : (d : ℝ) ≤ (recV.card : ℝ))
    (μ : MeasureTheory.Measure Unification.CosmicWebAlphabet.Sym3)
    [MeasureTheory.IsProbabilityMeasure μ]
    (hneg_web : MeasureTheory.Measure.map (Neg.neg : Unification.CosmicWebAlphabet.Sym3 →
      Unification.CosmicWebAlphabet.Sym3) μ = μ)
    (hsing_web : μ Unification.CosmicWebAlphabet.singularSet = 0)
    {Ωm₀ ε_slice a : ℝ} (hΩm₀ : 0 < Ωm₀) (hε_slice : 0 < ε_slice)
    (hsub_slice : ε_slice < 3 * (1 - Ωm₀)) (ha : 0 < a) :
    -- Domain 1 (Moving surface + K41 + matrix + viscosity)
    (∀ s : ℝ,
      ¬ ∃ dec : B → Coherence.History A T_win,
        ∀ ω : ℤ → A, dec (encode s (MovingSurfaceArrow.surfaceRead A T_win ω)) =
          MovingSurfaceArrow.surfaceRead A T_win ω) ∧
    (K = Re ^ (3 / 4 : ℝ)) ∧
    (Tendsto (fun R => Real.log (Whole.maximalRecordSide ⌊Kfn R⌋₊) / Real.log R) atTop (𝓝 1) ↔
      ω_rank = 9 / 4) ∧
    (((1 : ℝ) / 64) * (bridge.kB * bridge.T * Real.log 2) * Re ^ ((9 : ℝ) / 4) ≤
      bridge.ε_visc * τ) ∧
    -- Domain 2 (Black hole & slice horizon vs container Reynolds gap)
    (BlackHole.bhEntropy pc M < (record_comm.card : ℝ) * (pc.kB * Real.log 2) ∧
      BlackHole.massEnergy pc M / 2 < regBH.recordHeat record_comm) ∧
    (∀ NH : ℝ, 0 < NH → NH ^ ((4 : ℝ) / 9) / NH ^ ((1 : ℝ) / 3) = NH ^ ((1 : ℝ) / 9)) ∧
    -- Domain 3 (Cosmology, filament-plus-node probability and matter deficit)
    (∀ s : ℝ, 0 < Foundations.overflowBitRate (run s) Δt) ∧
    ((∀ s : ℝ, SliceVsContainerDelta.continuityLeak U s = 0) →
      (∀ s : ℝ, 0 < SliceVsContainerDelta.effectiveLambda U s) →
      StrictAnti (SliceVsContainerDelta.effectiveLambda U) ∧
      (∀ s : ℝ, -1 < SliceVsContainerDelta.effectiveDarkEnergyEOS U s) ∧
      StrictMono (fun s : ℝ =>
        Cosmology.maxCosmicRe pc (SliceVsContainerDelta.effectiveLambda U s))) ∧
    ((μ (Unification.CosmicWebAlphabet.classSet .filament)).toReal +
      (μ (Unification.CosmicWebAlphabet.classSet .node)).toReal = 1 / 2) ∧
    (1 - CosmologicalDelta.omegaM_true Ωm₀ ε_slice a /
        CosmologicalDelta.omegaM_geom_eff Ωm₀ ε_slice a = 1 + (-1 + ε_slice / 3) ∧
      1 + (-1 + ε_slice / 3) = (2 / 3 : ℝ) * ((-1 + ε_slice / 2) + 1)) := by
  obtain ⟨hno_back, hpos_rate, _, hloop⟩ :=
    MovingSurfaceArrow.movingSurface_drives_slice_cosmology U regU hTempU encode run overflow
      hΔt hBalanceU
  obtain ⟨hK_eq, hiff, hbh, _, hviscV⟩ :=
    k41_root_fluid_horizon_interlock_bundle hN hRe hK hK2 hrate hbal Kfn γfn hbal_ev hexp
      ω_ext hn_ext alg P_comm dict pc hM regBH hTempBH hcapBH bridge hτ hcutV hcorr
      regV recV hkT_V hPV
  obtain ⟨h19, _, _, _⟩ := horizon_vs_container_reynolds_one_ninth_gap_bundle pc
  have hweb := CosmologicalDelta.filament_add_node_mass_eq_half μ hneg_web hsing_web
  obtain ⟨htri1, htri2, _⟩ :=
    CosmologicalDelta.slice_parameter_free_consistency_triangle hΩm₀ hε_slice hsub_slice ha
  exact ⟨hno_back, hK_eq, hiff, hviscV, hbh, h19, hpos_rate, hloop, hweb, ⟨htri1, htri2⟩⟩

@[deprecated universal_reversible_cut_interlock_bundle (since := "v0.4")]
alias universal_reversible_cut_interlock := universal_reversible_cut_interlock_bundle

/-! ## Part 2. Countermodels for individual premises -/

/-- **I2 Countermodel 1 (Drop Finite Capacity Cap):** When surface memory is unconstrained
    (`B = History A T_win`), exact backward recovery succeeds with `dec = id`, and no capacity
    overflow forces horizon erasure or decays `Λ`. -/
theorem countermodel_drop_capacity_cap (A : Type*) [Fintype A] (T_win : ℕ) :
    let B := Coherence.History A T_win
    let enc : Coherence.History A T_win → B := id
    ¬ (Fintype.card B < Fintype.card A ^ T_win) ∧
    ∃ dec : B → Coherence.History A T_win,
      ∀ ω : ℤ → A, dec (enc (MovingSurfaceArrow.surfaceRead A T_win ω)) =
        MovingSurfaceArrow.surfaceRead A T_win ω :=
  MovingSurfaceArrow.unbounded_surface_zero_erasure A T_win

/-- **I2 Countermodel 2 (Drop `PremiseP` Injectivity):** Without injective registration of distinct
    products, mapping every scalar product to `Unit.unit` keeps `record.card = 1`, which beats
    `c * Re^(9/4)` for all large `Re` and stays strictly under any horizon capacity `1 < S_H`. -/
theorem countermodel_drop_premise_P (n : ℕ) {c : ℝ} (hc : 0 < c) :
    let ι := (Fin (2 * n) × Fin (2 * n) × Fin (2 * n)) ⊕
      (Fin (2 * n) × Fin (2 * n) × Fin (2 * n))
    let _alg := RootNineFourths.commutatorNaiveAlg ℝ (2 * n)
    let record : Registration.Record Unit := {Unit.unit}
    let event : ι → Unit := fun _ => Unit.unit
    (∀ i : ι, event i ∈ record) ∧
    record.card = 1 ∧
    (∀ Re : ℝ, (1 / c) ^ ((4 : ℝ) / 9) < Re → (record.card : ℝ) < c * Re ^ ((9 : ℝ) / 4)) := by
  intro ι alg record event
  refine ⟨fun _ => Finset.mem_singleton_self _, Finset.card_singleton _, fun Re hRe => ?_⟩
  rw [Finset.card_singleton, Nat.cast_one]
  have h1c_pos : 0 < 1 / c := one_div_pos.mpr hc
  have hRe_pos : 0 < Re := (Real.rpow_pos_of_pos h1c_pos _).trans hRe
  have hpow :
      ((1 / c) ^ ((4 : ℝ) / 9)) ^ ((9 : ℝ) / 4) < Re ^ ((9 : ℝ) / 4) :=
    Real.rpow_lt_rpow (Real.rpow_nonneg h1c_pos.le _) hRe (by norm_num)
  have hlhs : ((1 / c) ^ ((4 : ℝ) / 9)) ^ ((9 : ℝ) / 4) = 1 / c := by
    rw [← Real.rpow_mul h1c_pos.le]
    norm_num
  rw [hlhs] at hpow
  calc
    (1 : ℝ) = c * (1 / c) := by field_simp [hc.ne']
    _ < c * Re ^ ((9 : ℝ) / 4) := mul_lt_mul_of_pos_left hpow hc

/-- **I2 Countermodel 3 (Drop K41 Dictionary / Use Subcritical Power `α < 3/4`):**
    Directly re-exports `RootNineFourths.countermodel_under_subcritical_dictionary`: satisfying
    commutator containment, `ω = 9/4`, `PremiseP`, and `ModeDictionary ⌈Re^α⌉₊ Re` with
    `0 < α < 3/4` still leaves `record.card < Re^(9/4)`. -/
theorem countermodel_drop_k41_dictionary
    (ω : RootNineFourths.ExternalOmegaNineFourths) {α : ℝ} (hα_pos : 0 < α)
    (hα_lt : α < (3 : ℝ) / 4) :
    ∃ Re₀ : ℝ, 0 < Re₀ ∧ ∀ Re : ℝ, Re₀ ≤ Re →
      let n := ⌈Re ^ α⌉₊
      let ι := (Fin (2 * n) × Fin (2 * n) × Fin (2 * n)) ⊕
        (Fin (2 * n) × Fin (2 * n) × Fin (2 * n))
      let alg := RootNineFourths.commutatorNaiveAlg ℝ (2 * n)
      let record : Registration.Record ι := Finset.univ
      ω.n₀ ≤ n ∧
      Nonempty (RootNineFourths.LinearContainsMatMul ℝ
        (fun A B : Whole.Square (2 * n) ℝ => A * B - B * A) n) ∧
      Nonempty (RootNineFourths.PremiseP alg record) ∧
      Nonempty (RootNineFourths.ModeDictionary n Re) ∧
      (record.card : ℝ) < Re ^ ((9 : ℝ) / 4) :=
  RootNineFourths.countermodel_under_subcritical_dictionary ω hα_pos hα_lt

/-- **I2 Countermodel 4 (Drop `ω = 9/4`):**
    If the matrix-multiplication rank exponent differs from `9/4` (`ω ≠ 9/4`, e.g. `ω = 2`),
    K41 balance `K = Re^(3/4)` forbids the maximal recoverable matrix side from scaling linearly
    with `Re`. -/
theorem countermodel_drop_omega_nine_fourths
    (Kfn : ℝ → ℝ) (γfn : ℝ → ℝ → ℝ) {ω : ℝ} (hne : ω ≠ 9 / 4)
    (hbal : ∀ᶠ R in atTop, 0 < Kfn R ∧
      γfn R (Kfn R) = R * (Kfn R) ^ (2 / 3 : ℝ) ∧
      γfn R (Kfn R) = (Kfn R) ^ 2)
    (hexp : Tendsto (fun n : ℕ => Real.log (Whole.recordMatrixRank n) / Real.log n)
      atTop (𝓝 ω)) :
    ¬ Tendsto (fun R => Real.log (Whole.maximalRecordSide ⌊Kfn R⌋₊) / Real.log R) atTop (𝓝 1) := by
  rw [Whole.k41_balance_record_side_iff Kfn γfn ω hbal hexp]
  exact hne

/-! ## Part 3. Standalone cosmology comparisons -/

/-- For positive `H₀, Ωm₀` and constant `0 < ε₀ < 3 (1 − Ωm₀)`, the model equation of
state decreases strictly on positive scale factors. -/
theorem matterSliceEOS_strictAntiOn_of_constant_epsilon {H₀ Ωm₀ ε₀ : ℝ}
    (hH₀ : 0 < H₀) (hΩ : 0 < Ωm₀) (hε₀ : 0 < ε₀) (hsub : ε₀ < 3 * (1 - Ωm₀)) :
    StrictAntiOn (SliceVsContainerDelta.matterSliceEOS H₀ Ωm₀ ε₀) (Set.Ioi 0) :=
  CosmologicalDelta.matterSliceEOS_strictAntiOn_of_constant_epsilon hH₀ hΩ hε₀ hsub

/-- For positive `C`, the ratio of the defined container and horizon Reynolds formulas
tends to zero as `L → ∞`. Independently, equal matter fractions with positive denominator
give zero deficit, which differs from a positive `1 + w_inf`. -/
theorem container_horizon_ratio_tendsto_zero_and_deficit_ne (pc : BlackHole.PhysicalConstants)
    {C Ωm_clust Ωm_geom w_inf : ℝ} (hC : 0 < C)
    (hgeom : 0 < Ωm_geom) (huncoupled : Ωm_clust = Ωm_geom) (hthaw : 0 < 1 + w_inf) :
    Tendsto
      (fun L : ℝ => Foundations.maxContainerRe C (Foundations.planckLength pc) L /
        Foundations.maxHorizonRe pc L)
      atTop (𝓝 0) ∧
    (1 - Ωm_clust / Ωm_geom ≠ 1 + w_inf) :=
  ⟨(Foundations.ckn_container_vs_horizon_reynolds_gap.{0} pc).2.2 C hC,
   CosmologicalDelta.equal_matter_fractions_violate_deficit_identity hgeom huncoupled hthaw⟩

@[deprecated matterSliceEOS_strictAntiOn_of_constant_epsilon (since := "2026-12-11")]
alias countermodel_drop_dynamic_web_turnon := matterSliceEOS_strictAntiOn_of_constant_epsilon

@[deprecated container_horizon_ratio_tendsto_zero_and_deficit_ne (since := "2026-12-11")]
alias countermodel_drop_slice_for_4d_container := container_horizon_ratio_tendsto_zero_and_deficit_ne

end Unification.CrossDomainInterlock

#print axioms Unification.CrossDomainInterlock.horizon_vs_container_reynolds_one_ninth_gap_bundle
#print axioms Unification.CrossDomainInterlock.k41_root_fluid_horizon_interlock_bundle
#print axioms Unification.CrossDomainInterlock.universal_reversible_cut_interlock_bundle
#print axioms Unification.CrossDomainInterlock.countermodel_drop_capacity_cap
#print axioms Unification.CrossDomainInterlock.countermodel_drop_premise_P
#print axioms Unification.CrossDomainInterlock.countermodel_drop_k41_dictionary
#print axioms Unification.CrossDomainInterlock.countermodel_drop_omega_nine_fourths
#print axioms Unification.CrossDomainInterlock.matterSliceEOS_strictAntiOn_of_constant_epsilon
#print axioms Unification.CrossDomainInterlock.container_horizon_ratio_tendsto_zero_and_deficit_ne
