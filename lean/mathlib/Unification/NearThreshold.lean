import Unification.RegistrationCount
import Unification.ErasureIntoGeometry
import Unification.AlignmentArrow

/-!
# Near-Threshold Computing, Coarse-Graining Cuts, and Weak-Field Coupling

This module develops the cut-and-register theory of registration thresholds on a single reversible
whole (`TimeFromReversibleWhole.ReversibleWhole`), building directly on
`Unification.RegistrationCount.ThresholdRegister`, `Unification.ErasureIntoGeometry.no_silent_discard`,
`Unification.RecordRequiresErasure`, and `Unification.AlignmentArrow`.

## Main results

1. **Threshold as a coarse-graining knob (`Section 1`):**
   - A threshold-indexed family of registers `regOfThreshold attractor θ` and cuts
     `thresholdCut pulseOf θ u` on one reversible whole `W`.
   - **Monotonicity (`crossingCount_antitone_threshold`, `thresholdCut_histCount_antitone`,
     `thresholdCut_cutTime_antitone`, `thresholdCut_regCount_antitone`,
     `thresholdCut_mergesPerTick_antitone`):** raising `θ₁ ≤ θ₂` factors the cut observation
     through `coarsenObs θ₂`, so realized histories, `cutTime`, `regCount`, saturated
     `mergesPerTick`, and pulse `crossingCount` are all antitone (nonincreasing) in `θ`.
   - **Removed merges become reversible pass-through (`crossingCount_split_removed`,
     `removed_merge_is_reversible_zero_heat`):** every merge removed by raising `θ₁ → θ₂`
     (`θ₁ ≤ p.amp < θ₂`) is strictly subthreshold at `θ₂`, preserves the basin, acts bijectively,
     and admits a zero-heat thermodynamic process (`heat = 0`).
   - **Threshold-raised simulation with a ledger (`threshold_raised_sim_with_ledger`,
     `silent_coarse_graining_contradicts_balanced_ledger`):** a high-`θ` simulation is exact on
     the subthreshold reversible sector, accounts every remaining crossing at `≥ k_B T ln 2`,
     and satisfies `ErasureIntoGeometry.no_silent_discard` on a balanced horizon ledger — in
     direct contrast to a silent coarse-graining that drops `≥ 1` bit with `δQ = 0` or `δA = 0`.
2. **Near-threshold efficiency & Landauer-limit computing (`Section 2`):**
   - Defines `usefulInfoBits joint := FeedbackBound.mutualInfo joint / Real.log 2` (in bits),
     `registrationCost bath r := r * (k_B T ln 2)`, and
     `infoPerHeat bath r joint := usefulInfoBits joint / registrationCost bath r`.
   - Proves `shannonEntropy_eq_log_card_iff_uniform` via `FeedbackBound.klDiv_eq_zero_iff` and
     derives the exact efficiency ceiling **`near_threshold_efficiency_bound`**:
     `infoPerHeat bath r joint ≤ 1 / (k_B T ln 2)` (and `usefulInfoBits joint / Q ≤ 1 / (k_B T ln 2)`
     for any `Q ≥ r k_B T ln 2`), with equality **if and only if** `usefulInfoBits joint = r`
     (every binary registration carries one full unbiased, independent, input-determined bit —
     Landauer-limit computing).
   - **Explicit finite integrate-and-fire model (`iafTrainPulses` on `Fin 4`, `Inner = Fin 8`):**
     - `matched_threshold_attains_landauer_limit`: `θ = 2` integrates pulse 1 reversibly (`0` heat)
       and fires once on pulse 2 (`r = 1`), attaining `infoPerHeat = 1 / (k_B T ln 2)`.
     - `zero_threshold_wastes_heat_strict`: `θ = 0` registers every pulse (`r = 2`, `I = 1` bit),
       giving `infoPerHeat = (1 / 2) / (k_B T ln 2) < 1 / (k_B T ln 2)`.
     - `mismatched_threshold_wastes_heat_strict`: both a too-low threshold (`θ = 1`, `r = 2`) and
       a skewed/biased threshold readout (`3/4` vs `1/4` split, `r = 1`) yield strict inequality
       `infoPerHeat < 1 / (k_B T ln 2)`.
3. **Weak-field coupling and near-threshold alignment (`Section 3`):**
   - `subthreshold_common_field_reversible_zero_heat`: a joint within-basin reversible field on `N`
     units acts bijectively on `Fin N → B × Inner`, preserves all basins, registers `0` crossings,
     and admits a zero-heat thermodynamic process.
   - `common_field_changes_regCount_only_through_crossings`: adding a common field `δ ≥ 0` to `N`
     units changes the array crossing count **only** by `(tippedSet R ps δ).card`; un-tipped
     subthreshold units remain reversible (`heat = 0`), and tipping a single unit adds only
     `1 · k_B T ln 2` of Landauer floor.
   - `near_threshold_alignment_crossing` & `aligned_single_crossing_registers_joint_fact`:
     coupling a threshold register near threshold (`a₀ + g / N < θ ≤ a₀ + g`) to the Kuramoto
     coherence field `g · AlignmentArrow.orderParamSq φ` leaves incoherent states
     (`N r² ≤ 1`, including the splay state) subthreshold, tips at `FullPhaseAlignment` (`r² = 1`),
     certifies `1 < N r²` and `div F < 0` (`AlignmentArrow.contraction_iff_coherent`) whenever a
     crossing occurs, and lets **one** paid crossing (`1 · k_B T ln 2`) register a `1`-bit joint
     fact about all `N` aligned units at exact Landauer efficiency `1 / (k_B T ln 2)` (strictly
     beating `N`-unit individual registration cost `N · k_B T ln 2` for every `N ≥ 2`).
4. **Extreme-threshold countermodels (`Section 4`):**
   - `countermodel_zero_threshold_zero_info_per_heat` & `zero_threshold_efficiency_tendsto_zero`:
     at `θ = 0`, every pulse registers (`crossingCount = T`, positive heat `T k_B T ln 2`), giving
     `infoPerHeat = 0` on an uninformative pulse train (and `→ 0` as `T → ∞` for bounded info).
   - `countermodel_infinite_threshold_gravity_wave`: at `θ = ⊤`, no pulse ever registers
     (`crossingCount = 0`, reversible pass-through, `heat = 0`), giving `usefulInfoBits = 0` and
     `infoPerHeat = 0`.

## Epistemic status and CONJECTURE labels

- **Theorems concern cuts, registers, distributions, and ledgers only:** every proved theorem in
  this file is a mathematical statement about `ReversibleWhole`, `FiniteCut`, `ThresholdRegister`,
  finite `ProbDist`, coupled `Fin N` unit arrays, `AlignmentArrow.orderParamSq`, and balanced
  `MeasuredSpacetime.Measurer` ledgers.
- **CONJECTURE (near-Landauer biological computation):** identifying biological threshold elements
  (neurons, ion channels, cellular signaling switches) with reversible-integrating near-threshold
  registers operating close to the `1 / (k_B T ln 2)` bound is a physical/biological hypothesis,
  not proved here.
- **CONJECTURE (ephaptic fields):** identifying biological extracellular weak electric fields
  (ephaptic coupling) with the subthreshold common field `applyCommonField` / `alignedFieldAmp`
  tipping aligned neural assemblies is a physical/biological hypothesis, not proved here.
- **CONJECTURE (coarse-grained universe simulations & gravity-wave pass-through):** identifying a
  threshold-raised cut with a coarse-grained cosmological simulation exporting erasure heat to a
  balanced horizon ledger (`no_silent_discard`, beyond Jacobson 1995) and identifying `θ = ⊤`
  reversible pass-through with weak gravitational-wave coupling are physical hypotheses.
-/

namespace Unification.NearThreshold

open Finset Filter Topology
open scoped BigOperators
open Unification.Jacobson
open Unification.TimeFromReversibleWhole
open Unification.RecordRequiresErasure
open Unification.RegistrationCount
open Unification.ErasureIntoGeometry
open Unification.MeasuredSpacetime
open Unification.FeedbackBound
open Unification.Landauer
open Unification.AlignmentArrow

noncomputable section

/-! ## Section 1: Threshold as a Coarse-Graining Knob -/

section CoarseGrainingKnob

variable {Omega B Inner M : Type*}
  [Fintype B] [DecidableEq B] [Fintype Inner] [DecidableEq Inner] [Fintype M]

/-- The threshold register at barrier `θ : WithTop ℝ` with fixed per-basin attractor. -/
def regOfThreshold (attractor : B → Inner) (θ : WithTop ℝ) : ThresholdRegister B Inner where
  barrier := θ
  attractor := attractor

/-- Raising the threshold can only remove crossings: `θ₁ ≤ θ₂` implies every crossing at `θ₂`
also crosses at `θ₁`. -/
theorem crosses_antitone_threshold (attractor : B → Inner) {θ₁ θ₂ : WithTop ℝ}
    (hθ : θ₁ ≤ θ₂) (p : Pulse B Inner) :
    (regOfThreshold attractor θ₂).crosses p → (regOfThreshold attractor θ₁).crosses p :=
  fun h2 => hθ.trans h2

/-- Raising the threshold preserves subthreshold pass-through: `θ₁ ≤ θ₂` implies every pulse
subthreshold at `θ₁` remains subthreshold at `θ₂`. -/
theorem subthreshold_mono_threshold (attractor : B → Inner) {θ₁ θ₂ : WithTop ℝ}
    (hθ : θ₁ ≤ θ₂) (p : Pulse B Inner) :
    (regOfThreshold attractor θ₁).subthreshold p → (regOfThreshold attractor θ₂).subthreshold p :=
  fun h1 => lt_of_lt_of_le h1 hθ

/-- The subset of pulse indices in a run `ps : Fin T → Pulse B Inner` whose crossing is removed
when raising the threshold from `θ₁` to `θ₂` (crosses `θ₁`, stays subthreshold at `θ₂`). -/
def removedCrossings (attractor : B → Inner) (θ₁ θ₂ : WithTop ℝ) {T : ℕ}
    (ps : Fin T → Pulse B Inner) : Finset (Fin T) := by
  classical
  exact Finset.univ.filter fun i : Fin T =>
    (regOfThreshold attractor θ₁).crosses (ps i) ∧ ¬ (regOfThreshold attractor θ₂).crosses (ps i)

/-- **Exact crossing decomposition under threshold raising (`θ₁ ≤ θ₂`):**
the crossing count at `θ₁` equals the crossing count at `θ₂` plus the number of removed crossings. -/
theorem crossingCount_split_removed (attractor : B → Inner) {θ₁ θ₂ : WithTop ℝ}
    (hθ : θ₁ ≤ θ₂) {T : ℕ} (ps : Fin T → Pulse B Inner) :
    (regOfThreshold attractor θ₁).crossingCount ps =
      (regOfThreshold attractor θ₂).crossingCount ps +
        (removedCrossings attractor θ₁ θ₂ ps).card := by
  classical
  unfold ThresholdRegister.crossingCount removedCrossings
  let A₁ := Finset.univ.filter (fun i : Fin T => (regOfThreshold attractor θ₁).crosses (ps i))
  let A₂ := Finset.univ.filter (fun i : Fin T => (regOfThreshold attractor θ₂).crosses (ps i))
  let R := Finset.univ.filter (fun i : Fin T =>
    (regOfThreshold attractor θ₁).crosses (ps i) ∧ ¬ (regOfThreshold attractor θ₂).crosses (ps i))
  change A₁.card = A₂.card + R.card
  have hdisj : Disjoint A₂ R := by
    rw [Finset.disjoint_left]
    intro i hi2 hiR
    have h2 : (regOfThreshold attractor θ₂).crosses (ps i) := (Finset.mem_filter.mp hi2).2
    have hn2 : ¬ (regOfThreshold attractor θ₂).crosses (ps i) := (Finset.mem_filter.mp hiR).2.2
    exact hn2 h2
  have hunion : A₂ ∪ R = A₁ := by
    ext i
    simp only [A₁, A₂, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h2 | ⟨h1, _⟩)
      · exact crosses_antitone_threshold attractor hθ (ps i) h2
      · exact h1
    · intro h1
      by_cases h2 : (regOfThreshold attractor θ₂).crosses (ps i)
      · exact Or.inl h2
      · exact Or.inr ⟨h1, h2⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj]

/-- **Pulse-level monotonicity:** raising the threshold `θ₁ ≤ θ₂` can only reduce or preserve the
number of threshold crossings and the registration count `log₂ |crossingOutcomes|` on any pulse
run `ps : Fin T → Pulse B Inner`. -/
theorem crossingCount_antitone_threshold (attractor : B → Inner) [Nonempty B]
    {θ₁ θ₂ : WithTop ℝ} (hθ : θ₁ ≤ θ₂) {T : ℕ}
    (b₀ : Fin T → B) (ps : Fin T → Pulse B Inner) :
    (regOfThreshold attractor θ₂).crossingCount ps ≤
      (regOfThreshold attractor θ₁).crossingCount ps ∧
    Real.logb 2 (((regOfThreshold attractor θ₂).crossingOutcomes b₀ ps).ncard : ℝ) ≤
      Real.logb 2 (((regOfThreshold attractor θ₁).crossingOutcomes b₀ ps).ncard : ℝ) := by
  have hle : (regOfThreshold attractor θ₂).crossingCount ps ≤
      (regOfThreshold attractor θ₁).crossingCount ps := by
    rw [crossingCount_split_removed attractor hθ ps]
    exact Nat.le_add_right _ _
  refine ⟨hle, ?_⟩
  rw [((regOfThreshold attractor θ₂).threshold_run_regCount_eq_crossings b₀ ps).2.1,
    ((regOfThreshold attractor θ₁).threshold_run_regCount_eq_crossings b₀ ps).2.1]
  have hB1 : (1 : ℝ) ≤ (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos (α := B)
  have hlogB : 0 ≤ Real.logb 2 (Fintype.card B : ℝ) := Real.logb_nonneg one_lt_two hB1
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hlogB

/-- **Every merge removed by raising `θ₁ → θ₂` now passes through reversibly with zero heat:**
if a pulse `p` crossed `θ₁` (merging prior states on a nontrivial register) yet stays below `θ₂`,
then at `θ₂` it is strictly subthreshold, leaves the basin invariant, acts as an exact bijection
`Equiv.prodCongr (Equiv.refl B) p.withinKick`, preserves injectivity on histories, and admits a
zero-heat thermodynamic process (`heat = 0`) for every prior distribution `q`. -/
theorem removed_merge_is_reversible_zero_heat (attractor : B → Inner)
    {θ₁ θ₂ : WithTop ℝ} {p : Pulse B Inner}
    (hCross1 : (regOfThreshold attractor θ₁).crosses p)
    (hNoCross2 : ¬ (regOfThreshold attractor θ₂).crosses p)
    (hCard : 2 ≤ Fintype.card (B × Inner))
    (bath : ThermalBath) (q : ProbDist (B × Inner)) :
    ¬ Function.Injective (fun s => (regOfThreshold attractor θ₁).step s p) ∧
    (regOfThreshold attractor θ₂).subthreshold p ∧
    (∀ s : B × Inner, ((regOfThreshold attractor θ₂).step s p).1 = s.1) ∧
    Function.Bijective (fun s => (regOfThreshold attractor θ₂).step s p) ∧
    ∃ proc : ThermodynamicProcess (Ω := B × Inner) bath,
      proc.initial = q ∧
      proc.final = q.mapEquiv
        ((regOfThreshold attractor θ₂).stepEquiv_of_subthreshold
          (((regOfThreshold attractor θ₂).subthreshold_iff_not_crosses p).mpr hNoCross2)) ∧
      proc.heat = 0 := by
  have hNotInj1 : ¬ Function.Injective (fun s => (regOfThreshold attractor θ₁).step s p) :=
    ((regOfThreshold attractor θ₁).step_injective_iff_subthreshold p hCard).2.mpr hCross1
  have hSub2 : (regOfThreshold attractor θ₂).subthreshold p :=
    ((regOfThreshold attractor θ₂).subthreshold_iff_not_crosses p).mpr hNoCross2
  have hPass := (regOfThreshold attractor θ₂).subthreshold_reversible_pass_through hSub2 bath q
  exact ⟨hNotInj1, hSub2, hPass.1, hPass.2.1, hPass.2.2⟩

/-- Threshold-masked observation of a pulse `p` at threshold `θ : WithTop ℝ`: records `(amp, target)`
iff `p` crosses `θ`, and `none` when `p` passes through subthreshold. -/
def thresholdObs (θ : WithTop ℝ) (p : Pulse B Inner) : Option (ℝ × B) := by
  classical
  exact if θ ≤ (p.amp : WithTop ℝ) then some (p.amp, p.target) else none

/-- Coarsening projection raising a threshold-masked observation to a higher threshold `θ₂`. -/
def coarsenObs (θ₂ : WithTop ℝ) : Option (ℝ × B) → Option (ℝ × B)
  | none => none
  | some (a, b) => by
      classical
      exact if θ₂ ≤ (a : WithTop ℝ) then some (a, b) else none

omit [Fintype B] [DecidableEq B] [Fintype Inner] [DecidableEq Inner] in
/-- **Exact coarsening factorization:** whenever `θ₁ ≤ θ₂`, the `θ₂`-observation factors
deterministically through the `θ₁`-observation via `coarsenObs θ₂`. -/
theorem coarsenObs_thresholdObs {θ₁ θ₂ : WithTop ℝ} (hθ : θ₁ ≤ θ₂) (p : Pulse B Inner) :
    coarsenObs θ₂ (thresholdObs θ₁ p) = thresholdObs θ₂ p := by
  classical
  unfold thresholdObs coarsenObs
  by_cases h1 : θ₁ ≤ (p.amp : WithTop ℝ)
  · simp [h1]
  · have h2 : ¬ (θ₂ ≤ (p.amp : WithTop ℝ)) := fun h2 => h1 (hθ.trans h2)
    simp [h1, h2]

/-- The threshold-indexed family of finite cuts `C_θ` on one reversible whole `Omega`, reading
`thresholdObs θ (pulseOf w)` into finite memory `M` with update rule `u`. -/
def thresholdCut (pulseOf : Omega → Pulse B Inner) (θ : WithTop ℝ)
    (u : M → Option (ℝ × B) → M) : FiniteCut Omega (Option (ℝ × B)) M where
  obs w := thresholdObs θ (pulseOf w)
  u := u

omit [Fintype B] [DecidableEq B] [Fintype Inner] [DecidableEq Inner] in
/-- Length-`t` history of `C_θ₂` is the pointwise image of length-`t` history of `C_θ₁` under
`coarsenObs θ₂` whenever `θ₁ ≤ θ₂`. -/
theorem thresholdCut_realizedHistories_image (W : ReversibleWhole Omega)
    (pulseOf : Omega → Pulse B Inner) {θ₁ θ₂ : WithTop ℝ} (hθ : θ₁ ≤ θ₂)
    (u₁ u₂ : M → Option (ℝ × B) → M) (t : ℕ) :
    realizedHistories W (thresholdCut pulseOf θ₂ u₂) t =
      (fun h i => coarsenObs θ₂ (h i)) '' realizedHistories W (thresholdCut pulseOf θ₁ u₁) t := by
  ext h
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨history W (thresholdCut pulseOf θ₁ u₁) t w, ⟨w, rfl⟩, ?_⟩
    funext i
    exact coarsenObs_thresholdObs hθ (pulseOf (W.T^[i.val] w))
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    refine ⟨w, ?_⟩
    funext i
    exact (coarsenObs_thresholdObs hθ (pulseOf (W.T^[i.val] w))).symm

omit [Fintype B] [DecidableEq B] [Fintype Inner] [DecidableEq Inner] in
/-- **Cut-level history monotonicity:** raising `θ₁ ≤ θ₂` on one reversible whole `W` can only
decrease or preserve `histCount` at every step `t`. -/
theorem thresholdCut_histCount_antitone (W : ReversibleWhole Omega)
    (pulseOf : Omega → Pulse B Inner) {θ₁ θ₂ : WithTop ℝ} (hθ : θ₁ ≤ θ₂)
    (u₁ u₂ : M → Option (ℝ × B) → M) (t : ℕ)
    (hFin₁ : (realizedHistories W (thresholdCut pulseOf θ₁ u₁) t).Finite) :
    histCount W (thresholdCut pulseOf θ₂ u₂) t ≤ histCount W (thresholdCut pulseOf θ₁ u₁) t := by
  unfold histCount
  rw [thresholdCut_realizedHistories_image W pulseOf hθ u₁ u₂ t]
  exact Set.ncard_image_le hFin₁

omit [Fintype B] [DecidableEq B] [Fintype Inner] [DecidableEq Inner] in
/-- **Cut-time (merged bits) monotonicity:** raising `θ₁ ≤ θ₂` on one reversible whole `W` can only
decrease or preserve `cutTime` (cumulative merged bits) at every step `t`. -/
theorem thresholdCut_cutTime_antitone [Nonempty M] (W : ReversibleWhole Omega)
    (pulseOf : Omega → Pulse B Inner) {θ₁ θ₂ : WithTop ℝ} (hθ : θ₁ ≤ θ₂)
    (u₁ u₂ : M → Option (ℝ × B) → M) (t : ℕ)
    (hFin₁ : (realizedHistories W (thresholdCut pulseOf θ₁ u₁) t).Finite) :
    cutTime W (thresholdCut pulseOf θ₂ u₂) t ≤ cutTime W (thresholdCut pulseOf θ₁ u₁) t := by
  have hle : histCount W (thresholdCut pulseOf θ₂ u₂) t ≤
      histCount W (thresholdCut pulseOf θ₁ u₁) t :=
    thresholdCut_histCount_antitone W pulseOf hθ u₁ u₂ t hFin₁
  unfold cutTime mergedBitsLower
  by_cases h2 : histCount W (thresholdCut pulseOf θ₂ u₂) t = 0
  · have hM : (1 : ℝ) ≤ (Fintype.card M : ℝ) := by exact_mod_cast Fintype.card_pos (α := M)
    have hlogM : 0 ≤ Real.logb 2 (Fintype.card M : ℝ) := Real.logb_nonneg one_lt_two hM
    rw [h2, Nat.cast_zero, Real.logb_zero, max_eq_left (by linarith)]
    exact le_max_left 0 _
  · have h2pos : (0 : ℝ) < (histCount W (thresholdCut pulseOf θ₂ u₂) t : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero h2)
    have hlog : Real.logb 2 (histCount W (thresholdCut pulseOf θ₂ u₂) t : ℝ) ≤
        Real.logb 2 (histCount W (thresholdCut pulseOf θ₁ u₁) t : ℝ) :=
      Real.logb_le_logb_of_le one_lt_two h2pos (by exact_mod_cast hle)
    exact max_le_max_left 0 (sub_le_sub_right hlog _)

omit [Fintype B] [DecidableEq B] [Fintype Inner] [DecidableEq Inner] in
/-- **Per-tick registration count monotonicity (`regCount`):** raising `θ₁ ≤ θ₂` maps
`tickImage W C_θ₁ t` surjectively onto `tickImage W C_θ₂ t`, so `regCount` is nonincreasing in
`θ`. -/
theorem thresholdCut_regCount_antitone (W : ReversibleWhole Omega)
    (pulseOf : Omega → Pulse B Inner) {θ₁ θ₂ : WithTop ℝ} (hθ : θ₁ ≤ θ₂)
    (u₁ u₂ : M → Option (ℝ × B) → M) (t : ℕ)
    (hFinImg₁ : (tickImage W (thresholdCut pulseOf θ₁ u₁) t).Finite)
    (hNe : Nonempty Omega) :
    regCount W (thresholdCut pulseOf θ₂ u₂) t ≤ regCount W (thresholdCut pulseOf θ₁ u₁) t := by
  have himg : tickImage W (thresholdCut pulseOf θ₂ u₂) t =
      coarsenObs θ₂ '' tickImage W (thresholdCut pulseOf θ₁ u₁) t := by
    rw [tickImage_eq_range, tickImage_eq_range]
    ext o
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨thresholdObs θ₁ (pulseOf (W.T^[t] w)), ⟨w, rfl⟩,
        coarsenObs_thresholdObs hθ (pulseOf (W.T^[t] w))⟩
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨w, (coarsenObs_thresholdObs hθ (pulseOf (W.T^[t] w))).symm⟩
  have hle : (tickImage W (thresholdCut pulseOf θ₂ u₂) t).ncard ≤
      (tickImage W (thresholdCut pulseOf θ₁ u₁) t).ncard := by
    rw [himg]
    exact Set.ncard_image_le hFinImg₁
  have hFinImg₂ : (tickImage W (thresholdCut pulseOf θ₂ u₂) t).Finite := by
    rw [himg]
    exact hFinImg₁.image _
  have hNe₂ : (tickImage W (thresholdCut pulseOf θ₂ u₂) t).Nonempty := by
    obtain ⟨w₀⟩ := hNe
    rw [tickImage_eq_range]
    exact ⟨_, w₀, rfl⟩
  have hpos₂ : (0 : ℝ) < ((tickImage W (thresholdCut pulseOf θ₂ u₂) t).ncard : ℝ) :=
    Nat.cast_pos.mpr ((Set.ncard_pos hFinImg₂).mpr hNe₂)
  unfold regCount
  exact Real.logb_le_logb_of_le one_lt_two hpos₂ (by exact_mod_cast hle)

omit [Fintype B] [DecidableEq B] [Fintype Inner] [DecidableEq Inner] in
/-- **Per-tick merge monotonicity (`mergesPerTick`):** when both cuts are memory-saturated with
independent tick outcomes, raising `θ₁ ≤ θ₂` can only merge fewer (or equal) bits per tick. -/
theorem thresholdCut_mergesPerTick_antitone [Nonempty M] (W : ReversibleWhole Omega)
    (pulseOf : Omega → Pulse B Inner) {θ₁ θ₂ : WithTop ℝ} (hθ : θ₁ ≤ θ₂)
    (u₁ u₂ : M → Option (ℝ × B) → M) (t : ℕ)
    (hFin₁T : (realizedHistories W (thresholdCut pulseOf θ₁ u₁) t).Finite)
    (hFin₁S : (realizedHistories W (thresholdCut pulseOf θ₁ u₁) (t + 1)).Finite)
    (hFin₂T : (realizedHistories W (thresholdCut pulseOf θ₂ u₂) t).Finite)
    (hFin₂S : (realizedHistories W (thresholdCut pulseOf θ₂ u₂) (t + 1)).Finite)
    (hCap₂ : Fintype.card M ≤ histCount W (thresholdCut pulseOf θ₂ u₂) t)
    (hFresh₁ : ∀ h ∈ realizedHistories W (thresholdCut pulseOf θ₁ u₁) t,
      ∀ o ∈ tickImage W (thresholdCut pulseOf θ₁ u₁) t,
        ∃ w : Omega, history W (thresholdCut pulseOf θ₁ u₁) t w = h ∧
          (thresholdCut pulseOf θ₁ u₁).obs (W.T^[t] w) = o)
    (hFresh₂ : ∀ h ∈ realizedHistories W (thresholdCut pulseOf θ₂ u₂) t,
      ∀ o ∈ tickImage W (thresholdCut pulseOf θ₂ u₂) t,
        ∃ w : Omega, history W (thresholdCut pulseOf θ₂ u₂) t w = h ∧
          (thresholdCut pulseOf θ₂ u₂).obs (W.T^[t] w) = o)
    (hNe : Nonempty Omega) :
    mergesPerTick W (thresholdCut pulseOf θ₂ u₂) t ≤
      mergesPerTick W (thresholdCut pulseOf θ₁ u₁) t := by
  have hCap₁ : Fintype.card M ≤ histCount W (thresholdCut pulseOf θ₁ u₁) t :=
    hCap₂.trans (thresholdCut_histCount_antitone W pulseOf hθ u₁ u₂ t hFin₁T)
  have hm₁ := (full_downstream_merges_ge_regCount W (thresholdCut pulseOf θ₁ u₁)
    hFin₁T hFin₁S hCap₁ hFresh₁).2.1
  have hm₂ := (full_downstream_merges_ge_regCount W (thresholdCut pulseOf θ₂ u₂)
    hFin₂T hFin₂S hCap₂ hFresh₂).2.1
  rw [hm₁, hm₂]
  exact thresholdCut_regCount_antitone W pulseOf hθ u₁ u₂ t (hFin₁S.image _) hNe

/-- **A threshold-raised simulation with a ledger:**
a coarse-grained simulation on one reversible whole `W` whose threshold has been raised from
`θ_low` to `θ_high` (`θ_low ≤ θ_high`), together with:
- its finite-memory cut `C_high := thresholdCut pulseOf θ_high u_high`,
- a bounding local Rindler horizon `m : Measurer d` whose ledger balances (`LedgerBalances m`),
- a `RenormalizationMap` exporting all remaining registration erasure heat into `m.deltaQ k`,
- a pulse train `ps : Fin T → Pulse B Inner` and per-pulse thermodynamic processes `procs` on
  `B × Inner` at `m.bath` (accounting every remaining crossing above `θ_high` at Landauer price).

Physical identification (**CONJECTURE** beyond Jacobson 1995): interpreting `m.deltaQ k` as the
horizon ledger absorbing the coarse-grained simulation's remaining erasure heat. -/
structure ThresholdRaisedSimWithLedger
    (Omega B Inner M Cell : Type*) (d T : ℕ)
    [Fintype B] [DecidableEq B] [Fintype Inner] [DecidableEq Inner]
    [Fintype M] [Nonempty M] [DecidableEq Cell] [Fintype Cell] where
  W : ReversibleWhole Omega
  pulseOf : Omega → Pulse B Inner
  attractor : B → Inner
  θ_low : WithTop ℝ
  θ_high : WithTop ℝ
  hθ : θ_low ≤ θ_high
  u_high : M → Option (ℝ × B) → M
  m : Measurer d
  hBal : LedgerBalances m
  k : Fin d → ℝ
  hk : IsNull k
  bridge : CutThermodynamicBridge W (thresholdCut pulseOf θ_high u_high) Cell m.bath
  step : ℕ
  heat_exported : (bridge.run step).totalHeat ≤ m.deltaQ k
  hCard : 2 ≤ Fintype.card (B × Inner)
  ps : Fin T → Pulse B Inner
  procs : Fin T → ThermodynamicProcess (Ω := B × Inner) m.bath
  crossing_resets : ∀ i : Fin T, (regOfThreshold attractor θ_high).crosses (ps i) →
    (procs i).initial = @ProbDist.uniform (B × Inner) _ (Fintype.card_pos_iff.mp (by omega)) ∧
    (procs i).final = ProbDist.pointMass ((ps i).target, attractor (ps i).target)
  subthreshold_nonneg_heat : ∀ i : Fin T, ¬ (regOfThreshold attractor θ_high).crosses (ps i) →
    0 ≤ (procs i).heat

/-- The `ErasureIntoGeometry.RenormalizationMap` carried by a `ThresholdRaisedSimWithLedger`. -/
def ThresholdRaisedSimWithLedger.toRenormalizationMap
    {Omega B Inner M Cell : Type*} {d T : ℕ}
    [Fintype B] [DecidableEq B] [Fintype Inner] [DecidableEq Inner]
    [Fintype M] [Nonempty M] [DecidableEq Cell] [Fintype Cell]
    (sim : ThresholdRaisedSimWithLedger Omega B Inner M Cell d T) :
    RenormalizationMap Omega (Option (ℝ × B)) M Cell d where
  W := sim.W
  C := thresholdCut sim.pulseOf sim.θ_high sim.u_high
  m := sim.m
  k := sim.k
  hk := sim.hk
  bridge := sim.bridge
  step := sim.step
  heat_exported := sim.heat_exported

/-- **Theorem 1 (`threshold_raised_sim_with_ledger`):**
For any `sim : ThresholdRaisedSimWithLedger` with `θ_low ≤ θ_high`:
1. **Exactness on the subthreshold reversible part:** every pulse subthreshold at `θ_high`
   (in particular every pulse in `removedCrossings` whose merge was removed by raising
   `θ_low → θ_high`) evolves by an exact basin-preserving bijection on `B × Inner` and admits a
   zero-heat (`heat = 0`) thermodynamic process; if `crossingCount = 0` at `θ_high`, the entire
   composite run is bijective with zero heat.
2. **Accounted remaining registrations:** the remaining crossings above `θ_high` (at most the
   crossings at `θ_low`) must each be paid at `k_B T ln 2`:
   `(crossingCount θ_high ps) * (k_B T ln 2) ≤ ∑ i, (procs i).heat`.
3. **Satisfies `ErasureIntoGeometry.no_silent_discard`:** on the balanced horizon ledger `sim.m`,
   zero exported heat (`deltaQ k = 0`) or zero horizon area change (`deltaA k = 0`) forces zero
   remaining merges (`cutTime = 0`, `histCount ≤ |M|`, `erasedBits = 0`); merging `≥ 1` remaining
   bit forces `deltaQ k ≠ 0`, `deltaA k ≠ 0`, and `4 ln 2 l_P² ≤ deltaA k`; and global
   reversibility exports every merged distinction into `Omega` (`erased_goes_to_whole`). -/
theorem threshold_raised_sim_with_ledger
    {Omega B Inner M Cell : Type*} {d T : ℕ}
    [Fintype B] [Nonempty B] [DecidableEq B] [Fintype Inner] [DecidableEq Inner]
    [Fintype M] [Nonempty M] [DecidableEq Cell] [Fintype Cell]
    (sim : ThresholdRaisedSimWithLedger Omega B Inner M Cell d T) :
    let R_low := regOfThreshold sim.attractor sim.θ_low
    let R_high := regOfThreshold sim.attractor sim.θ_high
    let Rmap := sim.toRenormalizationMap
    -- (1) Exactness on subthreshold reversible part & removed merges
    (∀ (i : Fin T), i ∈ removedCrossings sim.attractor sim.θ_low sim.θ_high sim.ps →
      R_high.subthreshold (sim.ps i) ∧
      Function.Bijective (fun s => R_high.step s (sim.ps i)) ∧
      ∀ q : ProbDist (B × Inner), ∃ proc : ThermodynamicProcess (Ω := B × Inner) sim.m.bath,
        proc.initial = q ∧ proc.heat = 0) ∧
    (R_high.crossingCount sim.ps = 0 →
      Function.Injective (fun s => R_high.runState s sim.ps)) ∧
    -- (2) Monotonicity & Landauer price of remaining registrations
    R_high.crossingCount sim.ps ≤ R_low.crossingCount sim.ps ∧
    (R_high.crossingCount sim.ps : ℝ) * (sim.m.bath.kT * Real.log 2) ≤
      ∑ i : Fin T, (sim.procs i).heat ∧
    -- (3) Full `no_silent_discard` ledger accounting
    ((Rmap.m.deltaQ Rmap.k = 0 →
        cutTime Rmap.W Rmap.C Rmap.step = 0 ∧
        histCount Rmap.W Rmap.C Rmap.step ≤ Fintype.card M ∧
        (Rmap.bridge.run Rmap.step).erasedBits = 0 ∧
        Rmap.m.deltaA Rmap.k = 0) ∧
      (Rmap.m.deltaA Rmap.k = 0 →
        Rmap.m.deltaQ Rmap.k = 0 ∧
        cutTime Rmap.W Rmap.C Rmap.step = 0 ∧
        histCount Rmap.W Rmap.C Rmap.step ≤ Fintype.card M ∧
        (Rmap.bridge.run Rmap.step).erasedBits = 0) ∧
      (1 ≤ cutTime Rmap.W Rmap.C Rmap.step →
        Rmap.m.deltaQ Rmap.k ≠ 0 ∧
        Rmap.m.deltaA Rmap.k ≠ 0 ∧
        4 * Real.log 2 * measurerPlanckArea Rmap.m ≤ Rmap.m.deltaA Rmap.k) ∧
      (∀ (F : (Omega × M) ≃ (Omega × M)) {w₁ w₂ : Omega} {m₁ m₂ : M},
        m₁ ≠ m₂ → (F (w₁, m₁)).2 = (F (w₂, m₂)).2 →
        (F (w₁, m₁)).1 ≠ (F (w₂, m₂)).1)) := by
  classical
  dsimp only
  let R_low := regOfThreshold sim.attractor sim.θ_low
  let R_high := regOfThreshold sim.attractor sim.θ_high
  let Rmap := sim.toRenormalizationMap
  refine ⟨?_, ?_, ?_, ?_, no_silent_discard Rmap sim.hBal⟩
  · intro i hi
    have hspec := (Finset.mem_filter.mp hi).2
    have hSub : R_high.subthreshold (sim.ps i) :=
      (R_high.subthreshold_iff_not_crosses (sim.ps i)).mpr hspec.2
    refine ⟨hSub, ?_, fun q => ?_⟩
    · exact (R_high.subthreshold_reversible_pass_through hSub sim.m.bath
        (@ProbDist.uniform (B × Inner) _ (Fintype.card_pos_iff.mp (by have := sim.hCard; omega)))).2.1
    · obtain ⟨proc, hinit, _, hheat⟩ :=
        (R_high.subthreshold_reversible_pass_through hSub sim.m.bath q).2.2
      exact ⟨proc, hinit, hheat⟩
  · intro h0
    exact (R_high.runState_injective_iff_no_crossing sim.ps sim.hCard).1.mpr h0
  · rw [crossingCount_split_removed sim.attractor sim.hθ sim.ps]
    exact Nat.le_add_right _ _
  · obtain ⟨b₀⟩ := (inferInstance : Nonempty B)
    exact (R_high.threshold_run_regCount_eq_crossings (fun _ => b₀) sim.ps).2.2.2
      sim.hCard sim.m.bath sim.procs sim.crossing_resets sim.subthreshold_nonneg_heat

/-- **Contrast with silent coarse-graining (dropping sub-cutoff information without export):**
1. Under a balanced horizon ledger (`LedgerBalances R.m`), NO coarse-graining `R` can merge
   `≥ 1` bit (`1 ≤ cutTime`) while exporting zero heat (`deltaQ k = 0`) or leaving horizon area
   unchanged (`deltaA k = 0`).
2. Conversely, dropping the balanced-ledger requirement admits an explicit silent-discard model
   erasing `1` bit with `δQ ≥ k_B T ln 2` yet `δA = 0`
   (`ErasureIntoGeometry.countermodel_unbalanced_ledger_breaks_area_bound`). -/
theorem silent_coarse_graining_contradicts_balanced_ledger
    {Omega O M Cell : Type*} {d : ℕ}
    [Fintype M] [Nonempty M] [DecidableEq Cell] [Fintype Cell]
    (R : RenormalizationMap Omega O M Cell d) (hBal : LedgerBalances R.m)
    (hMerge : 1 ≤ cutTime R.W R.C R.step) :
    ¬ (R.m.deltaQ R.k = 0 ∨ R.m.deltaA R.k = 0) ∧
    (∃ (m : Measurer 3), ¬ LedgerBalances m ∧
      0 < m.bath.kT * Real.log 2 ∧ m.deltaA nullVec3 = 0) := by
  have hnsd := (no_silent_discard R hBal).2.2.1 hMerge
  refine ⟨fun h => ?_, ?_⟩
  · rcases h with hQ0 | hA0
    · exact hnsd.1 hQ0
    · exact hnsd.2.1 hA0
  · obtain ⟨hNotBal, _, _, _, _, _, _, hA0, _⟩ :=
      countermodel_unbalanced_ledger_breaks_area_bound
    exact ⟨nonEinsteinZeroAreaMeasurer, hNotBal,
      mul_pos nonEinsteinZeroAreaMeasurer.bath.kT_pos (Real.log_pos one_lt_two), hA0⟩

end CoarseGrainingKnob

/-! ## Section 2: Near-Threshold Efficiency & Landauer-Limit Computing -/

section NearThresholdEfficiency

variable {X Ω : Type*} [Fintype X] [Fintype Ω]

/-- Useful information per tick (in **bits**): mutual information between the input pulse train
and the register's registered output, divided by `ln 2`. -/
def usefulInfoBits {Y : Type*} [Fintype Y] (joint : ProbDist (X × Y)) : ℝ :=
  mutualInfo joint / Real.log 2

/-- Landauer heat cost of `r` binary registrations at bath temperature `T`:
`registrationCost bath r = r · k_B T ln 2`. -/
def registrationCost (bath : ThermalBath) (r : ℕ) : ℝ :=
  (r : ℝ) * (bath.kT * Real.log 2)

/-- Useful information (in bits) per unit Landauer heat for `r` binary registrations:
`infoPerHeat bath r joint = usefulInfoBits joint / registrationCost bath r`. -/
def infoPerHeat {Y : Type*} [Fintype Y] (bath : ThermalBath) (r : ℕ)
    (joint : ProbDist (X × Y)) : ℝ :=
  usefulInfoBits joint / registrationCost bath r

/-- Exact KL-divergence identity against the uniform distribution on a nonempty finite space `Ω`:
`D_KL(q ‖ uniform) = ln |Ω| - S(q)`. -/
theorem klDiv_uniform_eq_log_card_sub_entropy [Nonempty Ω] (q : ProbDist Ω) :
    klDiv q ProbDist.uniform = Real.log (Fintype.card Ω : ℝ) - shannonEntropy q := by
  have hcardPos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcardNe : (Fintype.card Ω : ℝ) ≠ 0 := hcardPos.ne'
  have hterm : ∀ ω : Ω,
      q.prob ω * Real.log (q.prob ω / (ProbDist.uniform : ProbDist Ω).prob ω) =
        q.prob ω * Real.log (Fintype.card Ω : ℝ) - Real.negMulLog (q.prob ω) := by
    intro ω
    change q.prob ω * Real.log (q.prob ω / (Fintype.card Ω : ℝ)⁻¹) = _
    by_cases hq : q.prob ω = 0
    · simp [hq]
    · rw [div_inv_eq_mul, Real.log_mul hq hcardNe, Real.negMulLog_def]
      ring
  unfold klDiv shannonEntropy
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, q.sum_eq_one, one_mul]

/-- **Exact maximum-entropy characterization:** on a nonempty finite space `Ω`, Shannon entropy
attains `ln |Ω|` **if and only if** `q` is the uniform distribution. -/
theorem shannonEntropy_eq_log_card_iff_uniform [Nonempty Ω] (q : ProbDist Ω) :
    shannonEntropy q = Real.log (Fintype.card Ω : ℝ) ↔ q = ProbDist.uniform := by
  have hcardNe : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have habs : ∀ ω : Ω, (ProbDist.uniform : ProbDist Ω).prob ω = 0 → q.prob ω = 0 := by
    intro ω h0
    exfalso
    exact (inv_ne_zero hcardNe) h0
  have hkl := klDiv_eq_zero_iff (p := q) (q := ProbDist.uniform) habs
  rw [klDiv_uniform_eq_log_card_sub_entropy] at hkl
  constructor
  · intro heq
    exact hkl.mp (by linarith)
  · intro hq
    have h0 := hkl.mpr hq
    linarith

/-- Any non-uniform distribution on `Ω` has strictly submaximal Shannon entropy `S(q) < ln |Ω|`. -/
theorem shannonEntropy_lt_log_card_of_ne_uniform [Nonempty Ω] (q : ProbDist Ω)
    (hne : q ≠ ProbDist.uniform) :
    shannonEntropy q < Real.log (Fintype.card Ω : ℝ) :=
  lt_of_le_of_ne (shannonEntropy_le_log_card q) (fun heq =>
    hne ((shannonEntropy_eq_log_card_iff_uniform q).mp heq))

/-- Extracting the `k`-th bit marginal from a distribution on `Fin r → Bool`. -/
def bitMarginal {r : ℕ} (q : ProbDist (Fin r → Bool)) (k : Fin r) : ProbDist Bool where
  prob b := ∑ y ∈ Finset.univ.filter (fun y : Fin r → Bool => y k = b), q.prob y
  nonneg b := Finset.sum_nonneg fun y _ => q.nonneg y
  sum_eq_one := by
    rw [Fintype.sum_bool]
    have hdisj : Disjoint
        (Finset.univ.filter (fun y : Fin r → Bool => y k = true))
        (Finset.univ.filter (fun y : Fin r → Bool => y k = false)) := by
      rw [Finset.disjoint_left]
      intro y ht hf
      have h1 : y k = true := (Finset.mem_filter.mp ht).2
      have h2 : y k = false := (Finset.mem_filter.mp hf).2
      rw [h1] at h2
      exact Bool.noConfusion h2
    rw [← Finset.sum_union hdisj]
    have hunion :
        Finset.univ.filter (fun y : Fin r → Bool => y k = true) ∪
          Finset.univ.filter (fun y : Fin r → Bool => y k = false) = Finset.univ := by
      ext y
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases y k <;> simp
    rw [hunion]
    exact q.sum_eq_one

/-- For a deterministic `r`-bit register `out : X → (Fin r → Bool)`, the `k`-th bit marginal of
`sndMarginal (codeReadoutJoint pX out)` equals `sndMarginal (codeReadoutJoint pX (fun x => out x k))`. -/
theorem bitMarginal_sndMarginal_codeReadoutJoint {r : ℕ} (pX : ProbDist X)
    (out : X → Fin r → Bool) (k : Fin r) :
    bitMarginal (sndMarginal (codeReadoutJoint pX out)) k =
      sndMarginal (codeReadoutJoint pX (fun x => out x k)) := by
  ext b
  unfold bitMarginal sndMarginal codeReadoutJoint channelJoint ProbDist.pointMass
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : out x k = b
  · have hmem : out x ∈ Finset.univ.filter (fun y : Fin r → Bool => y k = b) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    have hsum :
        ∑ y ∈ Finset.univ.filter (fun y : Fin r → Bool => y k = b),
          (if y = out x then pX.prob x else 0) = pX.prob x := by
      rw [Finset.sum_ite_eq']
      simp [hmem]
    rw [hsum]
    have hsym : b = out x k := h.symm
    simp [hsym]
  · have hnmem : out x ∉ Finset.univ.filter (fun y : Fin r → Bool => y k = b) := by
      simp [h]
    have hsum :
        ∑ y ∈ Finset.univ.filter (fun y : Fin r → Bool => y k = b),
          (if y = out x then pX.prob x else 0) = 0 := by
      rw [Finset.sum_ite_eq']
      simp [hnmem]
    rw [hsum]
    have hne : b ≠ out x k := fun heq => h heq.symm
    simp [hne]

/-- Every single-bit marginal of `ProbDist.uniformBits r` is `ProbDist.uniformBit` (unbiased
`1/2, 1/2`), proved via the coordinate-flipping involution. -/
theorem bitMarginal_uniformBits {r : ℕ} (k : Fin r) :
    bitMarginal (ProbDist.uniformBits r) k = ProbDist.uniformBit := by
  let flip : (Fin r → Bool) ≃ (Fin r → Bool) :=
    { toFun := fun y => Function.update y k (!y k)
      invFun := fun y => Function.update y k (!y k)
      left_inv := fun y => by
        ext j
        by_cases hj : j = k
        · subst hj; simp
        · simp [hj]
      right_inv := fun y => by
        ext j
        by_cases hj : j = k
        · subst hj; simp
        · simp [hj] }
  have hEqProb : (bitMarginal (ProbDist.uniformBits r) k).prob true =
      (bitMarginal (ProbDist.uniformBits r) k).prob false := by
    unfold bitMarginal
    dsimp only
    rw [ProbDist.uniformBits_eq_uniform]
    refine Finset.sum_bij (fun y _ => flip y) ?_ ?_ ?_ ?_
    · intro y hy
      have hyt : y k = true := (Finset.mem_filter.mp hy).2
      simp [flip, hyt]
    · intro y₁ _ y₂ _ heq
      exact flip.injective heq
    · intro y hy
      have hyf : y k = false := (Finset.mem_filter.mp hy).2
      refine ⟨flip y, ?_, flip.right_inv y⟩
      simp [flip, hyf]
    · intro _ _
      simp [ProbDist.uniform]
  have hsum : (bitMarginal (ProbDist.uniformBits r) k).prob true +
      (bitMarginal (ProbDist.uniformBits r) k).prob false = 1 := by
    simpa [Fintype.sum_bool] using (bitMarginal (ProbDist.uniformBits r) k).sum_eq_one
  ext b
  cases b
  · change (bitMarginal (ProbDist.uniformBits r) k).prob false = (Fintype.card Bool : ℝ)⁻¹
    rw [Fintype.card_bool]
    norm_num
    linarith
  · change (bitMarginal (ProbDist.uniformBits r) k).prob true = (Fintype.card Bool : ℝ)⁻¹
    rw [Fintype.card_bool]
    norm_num
    linarith

/-- **Exact bit-budget bound and equality criterion for `r` binary registrations:**
for any joint distribution `joint : ProbDist (X × (Fin r → Bool))`:
1. `usefulInfoBits joint ≤ (r : ℝ)`.
2. `usefulInfoBits joint = (r : ℝ)` **iff** the output marginal is uniform (`sndMarginal joint =
   ProbDist.uniformBits r`) AND the output is deterministic given the input on the input support
   (zero conditional output entropy).
3. For a deterministic register `codeReadoutJoint pX out`, `usefulInfoBits = r` **iff**
   `sndMarginal (codeReadoutJoint pX out) = ProbDist.uniformBits r`, in which case every single
   registration `k : Fin r` carries `1` full bit of input information. -/
theorem usefulInfoBits_le_registrations_iff {r : ℕ}
    (joint : ProbDist (X × (Fin r → Bool))) :
    usefulInfoBits joint ≤ (r : ℝ) ∧
    (usefulInfoBits joint = (r : ℝ) ↔
      sndMarginal joint = ProbDist.uniformBits r ∧
      ∀ x : X, (fstMarginal joint).prob x ≠ 0 →
        ∃ y : Fin r → Bool,
          condDist (joint.mapEquiv (Equiv.prodComm X (Fin r → Bool))) x =
            ProbDist.pointMass y) := by
  have hlogPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogNe : Real.log 2 ≠ 0 := hlogPos.ne'
  have hMI_le : mutualInfo joint ≤ (r : ℝ) * Real.log 2 := mutualInfo_le_codeBits joint
  have hBits_le : usefulInfoBits joint ≤ (r : ℝ) := by
    unfold usefulInfoBits
    exact (div_le_iff₀ hlogPos).mpr hMI_le
  refine ⟨hBits_le, ?_⟩
  let swapped := joint.mapEquiv (Equiv.prodComm X (Fin r → Bool))
  have hMI_eq : mutualInfo joint =
      shannonEntropy (sndMarginal joint) -
        ∑ x : X, (fstMarginal joint).prob x * shannonEntropy (condDist swapped x) := by
    have hs := mutualInfo_eq_sub_condEntropy swapped
    rw [mutualInfo_symm, fstMarginal_swap, sndMarginal_swap] at hs
    exact hs
  have hcard : Real.log (Fintype.card (Fin r → Bool) : ℝ) = (r : ℝ) * Real.log 2 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
      Real.log_pow]
  have hHY_le : shannonEntropy (sndMarginal joint) ≤ (r : ℝ) * Real.log 2 := by
    rw [← hcard]
    exact shannonEntropy_le_log_card (sndMarginal joint)
  have hCondNonneg : 0 ≤ ∑ x : X, (fstMarginal joint).prob x * shannonEntropy (condDist swapped x) :=
    Finset.sum_nonneg fun x _ =>
      mul_nonneg ((fstMarginal joint).nonneg x) (shannonEntropy_nonneg (condDist swapped x))
  constructor
  · intro heq
    have hMI_full : mutualInfo joint = (r : ℝ) * Real.log 2 := by
      unfold usefulInfoBits at heq
      exact (div_eq_iff hlogNe).mp heq
    have hHY_eq : shannonEntropy (sndMarginal joint) = Real.log (Fintype.card (Fin r → Bool) : ℝ) := by
      rw [hcard]
      linarith
    have hCond0 :
        ∑ x : X, (fstMarginal joint).prob x * shannonEntropy (condDist swapped x) = 0 := by
      linarith
    have hUnif : sndMarginal joint = ProbDist.uniformBits r := by
      rw [ProbDist.uniformBits_eq_uniform]
      exact (shannonEntropy_eq_log_card_iff_uniform (sndMarginal joint)).mp hHY_eq
    refine ⟨hUnif, fun x hx => ?_⟩
    have hterm0 :
        (fstMarginal joint).prob x * shannonEntropy (condDist swapped x) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        mul_nonneg ((fstMarginal joint).nonneg a)
          (shannonEntropy_nonneg (condDist swapped a))).mp hCond0 x (Finset.mem_univ x)
    have hEnt0 : shannonEntropy (condDist swapped x) = 0 :=
      (mul_eq_zero.mp hterm0).resolve_left hx
    exact WriteResetCycle.shannonEntropy_eq_zero_iff.mp hEnt0
  · rintro ⟨hUnif, hDet⟩
    have hHY_eq : shannonEntropy (sndMarginal joint) = (r : ℝ) * Real.log 2 := by
      rw [hUnif, shannonEntropy_uniformBits]
    have hCond0 :
        ∑ x : X, (fstMarginal joint).prob x * shannonEntropy (condDist swapped x) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : (fstMarginal joint).prob x = 0
      · simp [hx]
      · obtain ⟨y, hy⟩ := hDet x hx
        rw [hy, shannonEntropy_pointMass, mul_zero]
    unfold usefulInfoBits
    rw [hMI_eq, hHY_eq, hCond0, sub_zero, mul_div_cancel_right₀ _ hlogNe]

/-- **Theorem 2 (`near_threshold_efficiency_bound` — Landauer-limit computing):**
For a register performing `r ≥ 1` binary registrations at bath `bath` (integrating subthreshold
input reversibly with zero heat and registering only on crossings):
1. **Universal Landauer efficiency ceiling:** for any joint distribution
   `joint : ProbDist (X × (Fin r → Bool))` and any actual heat `Q ≥ registrationCost bath r`,
   `usefulInfoBits joint / Q ≤ infoPerHeat bath r joint ≤ 1 / (k_B T ln 2)`.
2. **Exact Landauer-limit equality (`iff`):**
   `infoPerHeat bath r joint = 1 / (k_B T ln 2)` **if and only if** `usefulInfoBits joint = r`
   (average `1` full bit per registration), **if and only if** the output marginal is uniform on
   `Fin r → Bool` and deterministic given the input on its support.
3. **Deterministic register characterization & per-registration optimality:**
   for `joint = codeReadoutJoint pX out`, `infoPerHeat bath r joint = 1 / (k_B T ln 2)` **iff**
   `sndMarginal joint = ProbDist.uniformBits r`, and in that case every individual registration
   `k : Fin r` carries `1` full bit (`usefulInfoBits (codeReadoutJoint pX (fun x => out x k)) = 1`).

Physical/biological identification (**CONJECTURE**): interpreting biological threshold-crossing
cells (neurons, receptors) as near-threshold reversible integrators approaching `1 / (k_B T ln 2)`. -/
theorem near_threshold_efficiency_bound (bath : ThermalBath) {r : ℕ} (hr : 1 ≤ r)
    (joint : ProbDist (X × (Fin r → Bool))) :
    -- (1) Universal ceiling (and monotone in excess heat Q ≥ r k_B T ln 2)
    (∀ Q : ℝ, registrationCost bath r ≤ Q →
      usefulInfoBits joint / Q ≤ infoPerHeat bath r joint) ∧
    infoPerHeat bath r joint ≤ 1 / (bath.kT * Real.log 2) ∧
    -- (2) Equality iff every registration carries one full bit of input information
    (infoPerHeat bath r joint = 1 / (bath.kT * Real.log 2) ↔ usefulInfoBits joint = (r : ℝ)) ∧
    (infoPerHeat bath r joint = 1 / (bath.kT * Real.log 2) ↔
      sndMarginal joint = ProbDist.uniformBits r ∧
      ∀ x : X, (fstMarginal joint).prob x ≠ 0 →
        ∃ y : Fin r → Bool,
          condDist (joint.mapEquiv (Equiv.prodComm X (Fin r → Bool))) x =
            ProbDist.pointMass y) ∧
    -- (3) Deterministic register specialization & per-bit fullness
    (∀ (pX : ProbDist X) (out : X → Fin r → Bool),
      (infoPerHeat bath r (codeReadoutJoint pX out) = 1 / (bath.kT * Real.log 2) ↔
        sndMarginal (codeReadoutJoint pX out) = ProbDist.uniformBits r) ∧
      (infoPerHeat bath r (codeReadoutJoint pX out) = 1 / (bath.kT * Real.log 2) →
        ∀ k : Fin r,
          usefulInfoBits (codeReadoutJoint pX (fun x => out x k)) = 1)) := by
  have hlogPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogNe : Real.log 2 ≠ 0 := hlogPos.ne'
  have hLandPos : 0 < bath.kT * Real.log 2 := mul_pos bath.kT_pos hlogPos
  have hRPos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hCostPos : 0 < registrationCost bath r := mul_pos hRPos hLandPos
  have hBits := usefulInfoBits_le_registrations_iff joint
  have hInfoNonneg : 0 ≤ usefulInfoBits joint := div_nonneg (mutualInfo_nonneg joint) hlogPos.le
  have hEqIff : infoPerHeat bath r joint = 1 / (bath.kT * Real.log 2) ↔
      usefulInfoBits joint = (r : ℝ) := by
    unfold infoPerHeat registrationCost
    constructor
    · intro h
      have hmul : usefulInfoBits joint * (bath.kT * Real.log 2) =
          1 * ((r : ℝ) * (bath.kT * Real.log 2)) := by
        exact (div_eq_div_iff hCostPos.ne' hLandPos.ne').mp h
      exact mul_right_cancel₀ hLandPos.ne' (by linarith)
    · intro h
      rw [h]
      field_simp [hRPos.ne', hLandPos.ne']
  have hCeil : infoPerHeat bath r joint ≤ 1 / (bath.kT * Real.log 2) := by
    unfold infoPerHeat registrationCost
    have hrew : (1 : ℝ) / (bath.kT * Real.log 2) =
        (r : ℝ) / ((r : ℝ) * (bath.kT * Real.log 2)) := by
      field_simp [hRPos.ne', hLandPos.ne']
    rw [hrew]
    exact div_le_div_of_nonneg_right hBits.1 hCostPos.le
  refine ⟨fun Q hQ => ?_, hCeil, hEqIff, hEqIff.trans hBits.2, fun pX out => ?_⟩
  · unfold infoPerHeat
    exact div_le_div_of_nonneg_left hInfoNonneg hCostPos hQ
  · have hDetIff :
        infoPerHeat bath r (codeReadoutJoint pX out) = 1 / (bath.kT * Real.log 2) ↔
          sndMarginal (codeReadoutJoint pX out) = ProbDist.uniformBits r := by
      have hDetEq :
          infoPerHeat bath r (codeReadoutJoint pX out) = 1 / (bath.kT * Real.log 2) ↔
            usefulInfoBits (codeReadoutJoint pX out) = (r : ℝ) := by
        unfold infoPerHeat registrationCost
        constructor
        · intro h
          have hmul : usefulInfoBits (codeReadoutJoint pX out) * (bath.kT * Real.log 2) =
              1 * ((r : ℝ) * (bath.kT * Real.log 2)) :=
            (div_eq_div_iff hCostPos.ne' hLandPos.ne').mp h
          exact mul_right_cancel₀ hLandPos.ne' (by linarith)
        · intro h
          rw [h]
          field_simp [hRPos.ne', hLandPos.ne']
      rw [hDetEq]
      unfold usefulInfoBits
      rw [mutualInfo_codeReadoutJoint, div_eq_iff hlogNe]
      have hcard : Real.log (Fintype.card (Fin r → Bool) : ℝ) = (r : ℝ) * Real.log 2 := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
          Real.log_pow]
      rw [← hcard, shannonEntropy_eq_log_card_iff_uniform, ProbDist.uniformBits_eq_uniform]
    refine ⟨hDetIff, fun hEq k => ?_⟩
    have hUnif : sndMarginal (codeReadoutJoint pX out) = ProbDist.uniformBits r := hDetIff.mp hEq
    unfold usefulInfoBits
    rw [mutualInfo_codeReadoutJoint, ← bitMarginal_sndMarginal_codeReadoutJoint, hUnif,
      bitMarginal_uniformBits, shannonEntropy_uniformBit, div_self hlogNe]

/-! ### Explicit Finite Integrate-and-Fire Model (`IFTrain = Fin 4`, `Inner = Fin 8`) -/

/-- Reversible modular addition on `Fin 8` (exact within-basin subthreshold integrator bijection). -/
def addMod8Equiv (k : ℕ) : Fin 8 ≃ Fin 8 where
  toFun v := ⟨(v.val + k) % 8, Nat.mod_lt _ (by omega)⟩
  invFun v := ⟨(v.val + (8 - k % 8)) % 8, Nat.mod_lt _ (by omega)⟩
  left_inv v := by
    ext
    dsimp only
    omega
  right_inv v := by
    ext
    dsimp only
    omega

/-- State of an integrate-and-fire threshold register: macroscopic basin `b : Bool`, internal
reversible microstate `v : Fin 8`, real subthreshold accumulator `acc : ℝ`, and the list of
registered binary outcomes emitted on crossings. -/
structure IAFState where
  basin : Bool
  inner : Fin 8
  acc : ℝ
  crossings : ℕ
  log : List Bool

/-- One step of the integrate-and-fire register at threshold `θ : WithTop ℝ`:
- If `θ ≤ acc + p.amp`, the register **crosses threshold**: switches basin to `p.target`, relaxes
  `inner` to `0`, resets `acc := 0`, increments `crossings`, and appends `p.target` to `log`.
- Otherwise (`acc + p.amp < θ`), the register **integrates subthreshold input reversibly**: keeps
  `basin` unchanged, updates `inner` via the bijection `p.withinKick`, adds `p.amp` to `acc`, and
  records `0` crossings (zero heat). -/
def iafStep (θ : WithTop ℝ) (st : IAFState) (p : Pulse Bool (Fin 8)) : IAFState := by
  classical
  exact
    if θ ≤ ((st.acc + p.amp : ℝ) : WithTop ℝ) then
      { basin := p.target
        inner := 0
        acc := 0
        crossings := st.crossings + 1
        log := st.log ++ [p.target] }
    else
      { basin := st.basin
        inner := p.withinKick st.inner
        acc := st.acc + p.amp
        crossings := st.crossings
        log := st.log }

/-- Run `iafStep` over a 2-pulse train `(p₀, p₁)` starting from rest `(false, 0, acc = 0)`. -/
def iafRun2 (θ : WithTop ℝ) (ps : Fin 2 → Pulse Bool (Fin 8)) : IAFState :=
  iafStep θ (iafStep θ ⟨false, 0, 0, 0, []⟩ (ps 0)) (ps 1)

/-- Explicit 4-train input alphabet (`Fin 4`, uniform `1/4` each) of 2-pulse trains:
- Pulse `0` is a subthreshold carrier pulse (`amp = 1`, `target = false`, reversible kick `+1`).
- Pulse `1` has `amp ∈ {1, 2}` and carries the binary distinction `target = (2 ≤ x.val)` (`false`
  on `{0, 1}`, `true` on `{2, 3}`). -/
def iafTrainPulses (x : Fin 4) : Fin 2 → Pulse Bool (Fin 8)
  | 0 => ⟨1, false, addMod8Equiv 1⟩
  | 1 =>
    match x with
    | 0 => ⟨1, false, addMod8Equiv 1⟩
    | 1 => ⟨2, false, addMod8Equiv 2⟩
    | 2 => ⟨1, true,  addMod8Equiv 1⟩
    | 3 => ⟨2, true,  addMod8Equiv 2⟩

/-- Uniform prior over the 4 input pulse trains `Fin 4`. -/
def iafPrior : ProbDist (Fin 4) := ProbDist.uniform

/-- Matched-threshold (`θ = 2`) 1-bit registered readout extracted from `iafRun2 (2 : ℝ)`. -/
def iafOutMatched (x : Fin 4) : Fin 1 → Bool :=
  fun _ => (iafRun2 ((2 : ℝ) : WithTop ℝ) (iafTrainPulses x)).basin

/-- Zero-threshold (`θ = 0`) 2-bit registered readout extracted from `iafRun2 (0 : ℝ)` (recording
both crossings). -/
def iafOutZero (x : Fin 4) : Fin 2 → Bool :=
  fun i => (iafRun2 ((0 : ℝ) : WithTop ℝ) (iafTrainPulses x)).log.getD i.val false

/-- Mismatched too-low threshold (`θ = 1`) 2-bit registered readout extracted from `iafRun2 (1 : ℝ)`. -/
def iafOutLow (x : Fin 4) : Fin 2 → Bool :=
  fun i => (iafRun2 ((1 : ℝ) : WithTop ℝ) (iafTrainPulses x)).log.getD i.val false

/-- Biased/mismatched threshold readout on `Fin 4`: reports `true` only on train `3` (`1/4` vs
`3/4`, e.g., classifying only the maximal integrated sum `3` with `target = true`). -/
def iafOutBiased (x : Fin 4) : Fin 1 → Bool :=
  fun _ => decide (x = 3)

private theorem iafRun2_matched_spec (x : Fin 4) :
    let st1 := iafStep ((2 : ℝ) : WithTop ℝ) ⟨false, 0, 0, 0, []⟩ (iafTrainPulses x 0)
    let st2 := iafRun2 ((2 : ℝ) : WithTop ℝ) (iafTrainPulses x)
    st1.crossings = 0 ∧ st1.acc = 1 ∧
    st2.crossings = 1 ∧ st2.basin = decide (2 ≤ x.val) := by
  have h22 : (2 : WithTop ℝ) ≤ 1 + 1 := by
    rw [← WithTop.coe_one, ← WithTop.coe_add, ← WithTop.coe_ofNat, WithTop.coe_le_coe]
    norm_num
  have h23 : (2 : WithTop ℝ) ≤ 1 + 2 := by
    rw [← WithTop.coe_one, ← WithTop.coe_ofNat, ← WithTop.coe_add, WithTop.coe_le_coe]
    norm_num
  fin_cases x <;> simp [iafRun2, iafStep, iafTrainPulses, h22, h23]

private theorem iafRun2_zero_spec (x : Fin 4) :
    let st := iafRun2 ((0 : ℝ) : WithTop ℝ) (iafTrainPulses x)
    st.crossings = 2 ∧ st.log = [false, decide (2 ≤ x.val)] := by
  fin_cases x <;>
    simp [iafRun2, iafStep, iafTrainPulses]

private theorem iafRun2_low_spec (x : Fin 4) :
    let st := iafRun2 ((1 : ℝ) : WithTop ℝ) (iafTrainPulses x)
    st.crossings = 2 ∧ st.log = [false, decide (2 ≤ x.val)] := by
  fin_cases x <;>
    simp [iafRun2, iafStep, iafTrainPulses]

/-- **Matched threshold attains the Landauer limit (`1 / (k_B T ln 2)`):**
on the explicit finite integrate-and-fire model `iafTrainPulses` with `θ = 2`:
1. Pulse 0 is integrated subthreshold reversibly (`0` crossings, `acc = 1`, zero heat admissible).
2. Pulse 1 crosses threshold on every input train (`r = 1` registration, `cost = k_B T ln 2`).
3. The registered output is uniform on `Fin 1 → Bool`, carrying `1` full bit of mutual information.
4. `infoPerHeat bath 1 (codeReadoutJoint iafPrior iafOutMatched) = 1 / (bath.kT * Real.log 2)`. -/
theorem matched_threshold_attains_landauer_limit (bath : ThermalBath) :
    (∀ x : Fin 4,
      (iafStep ((2 : ℝ) : WithTop ℝ) ⟨false, 0, 0, 0, []⟩ (iafTrainPulses x 0)).crossings = 0 ∧
      (iafRun2 ((2 : ℝ) : WithTop ℝ) (iafTrainPulses x)).crossings = 1) ∧
    (∀ q : ProbDist (Bool × Fin 8), ∃ proc : ThermodynamicProcess (Ω := Bool × Fin 8) bath,
      proc.initial = q ∧
      proc.final = q.mapEquiv (Equiv.prodCongr (Equiv.refl Bool) (addMod8Equiv 1)) ∧
      proc.heat = 0) ∧
    usefulInfoBits (codeReadoutJoint iafPrior iafOutMatched) = 1 ∧
    infoPerHeat bath 1 (codeReadoutJoint iafPrior iafOutMatched) = 1 / (bath.kT * Real.log 2) := by
  have hUnif : sndMarginal (codeReadoutJoint iafPrior iafOutMatched) = ProbDist.uniformBits 1 := by
    ext y
    have hy : y = (fun _ => y 0) := by ext i; rw [Subsingleton.elim i 0]
    have hvals : ∀ x : Fin 4, iafOutMatched x = (fun _ => decide (2 ≤ x.val)) := fun x => by
      funext _
      exact (iafRun2_matched_spec x).2.2.2
    rw [hy]
    unfold sndMarginal codeReadoutJoint channelJoint iafPrior ProbDist.uniform ProbDist.pointMass
      ProbDist.uniformBits ProbDist.pi ProbDist.uniformBit
    have hft : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := fun h =>
      Bool.noConfusion (congrFun h 0)
    simp only [hvals, Fin.sum_univ_four, Fin.prod_univ_one]
    cases y 0 <;> simp [hft, hft.symm, ProbDist.uniform] <;> norm_num
  have hlogPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogNe : Real.log 2 ≠ 0 := hlogPos.ne'
  have hBits : usefulInfoBits (codeReadoutJoint iafPrior iafOutMatched) = 1 := by
    unfold usefulInfoBits
    rw [mutualInfo_codeReadoutJoint, hUnif, shannonEntropy_uniformBits]
    norm_num [div_self hlogNe]
  have hEff : infoPerHeat bath 1 (codeReadoutJoint iafPrior iafOutMatched) =
      1 / (bath.kT * Real.log 2) := by
    unfold infoPerHeat registrationCost
    rw [hBits]
    norm_num
  refine ⟨fun x => ⟨(iafRun2_matched_spec x).1, (iafRun2_matched_spec x).2.2.1⟩, fun q => ?_,
    hBits, hEff⟩
  refine ⟨{
    initial := q
    final := q.mapEquiv (Equiv.prodCongr (Equiv.refl Bool) (addMod8Equiv 1))
    heat := 0
    second_law := by
      apply second_law_of_heat_ge_entropy_drop
      rw [shannonEntropy_mapEquiv, sub_self, mul_zero]
  }, rfl, rfl, rfl⟩

/-- **Zero-threshold register wastes heat on low-information registrations (strict inequality):**
at `θ = 0` on the same `iafTrainPulses` model:
1. Every pulse crosses threshold (`r = 2` registrations per train, `cost = 2 · k_B T ln 2`).
2. The first registration carries `0` bits (always `false`), so total useful information stays `1` bit.
3. Efficiency is strictly half the Landauer limit:
   `infoPerHeat bath 2 (codeReadoutJoint iafPrior iafOutZero) = (1 / 2) * (1 / (k_B T ln 2)) < 1 / (k_B T ln 2)`. -/
theorem zero_threshold_wastes_heat_strict (bath : ThermalBath) :
    (∀ x : Fin 4, (iafRun2 ((0 : ℝ) : WithTop ℝ) (iafTrainPulses x)).crossings = 2) ∧
    usefulInfoBits (codeReadoutJoint iafPrior iafOutZero) = 1 ∧
    infoPerHeat bath 2 (codeReadoutJoint iafPrior iafOutZero) =
      (1 / 2) * (1 / (bath.kT * Real.log 2)) ∧
    infoPerHeat bath 2 (codeReadoutJoint iafPrior iafOutZero) < 1 / (bath.kT * Real.log 2) := by
  have hlogPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogNe : Real.log 2 ≠ 0 := hlogPos.ne'
  have hLandPos : 0 < bath.kT * Real.log 2 := mul_pos bath.kT_pos hlogPos
  have hout : ∀ x : Fin 4,
      iafOutZero x = fun i : Fin 2 => if i = 0 then false else decide (2 ≤ x.val) := by
    intro x
    funext i
    have hlog := (iafRun2_zero_spec x).2
    unfold iafOutZero
    rw [hlog]
    fin_cases i <;> rfl
  let y0 : Fin 2 → Bool := fun _ => false
  let y1 : Fin 2 → Bool := fun i => !decide (i = 0)
  have hy_ne : y0 ≠ y1 := by
    intro h
    have h1 := congrFun h 1
    simp [y0, y1] at h1
  have hEnt : shannonEntropy (sndMarginal (codeReadoutJoint iafPrior iafOutZero)) = Real.log 2 := by
    have hprob : ∀ y : Fin 2 → Bool,
        (sndMarginal (codeReadoutJoint iafPrior iafOutZero)).prob y =
          if y = y0 ∨ y = y1 then (2 : ℝ)⁻¹ else 0 := by
      intro y
      unfold sndMarginal codeReadoutJoint channelJoint iafPrior ProbDist.uniform ProbDist.pointMass
      dsimp only
      simp only [hout, Fin.sum_univ_four]
      have h0 : (fun i : Fin 2 => if i = 0 then false else decide (2 ≤ (0 : Fin 4).val)) = y0 := by
        funext i; fin_cases i <;> rfl
      have h1 : (fun i : Fin 2 => if i = 0 then false else decide (2 ≤ (1 : Fin 4).val)) = y0 := by
        funext i; fin_cases i <;> rfl
      have h2 : (fun i : Fin 2 => if i = 0 then false else decide (2 ≤ (2 : Fin 4).val)) = y1 := by
        funext i; fin_cases i <;> rfl
      have h3 : (fun i : Fin 2 => if i = 0 then false else decide (2 ≤ (3 : Fin 4).val)) = y1 := by
        funext i; fin_cases i <;> rfl
      rw [h0, h1, h2, h3]
      have hy_cases : y = y0 ∨ y = y1 ∨ (y ≠ y0 ∧ y ≠ y1) := by tauto
      rcases hy_cases with rfl | rfl | ⟨hne0, hne1⟩
      · simp [hy_ne]
        norm_num
      · simp [hy_ne.symm]
        norm_num
      · simp [hne0, hne1]
    have heqDist : sndMarginal (codeReadoutJoint iafPrior iafOutZero) =
        ProbDist.uniformOn ({y0, y1} : Finset (Fin 2 → Bool)) (by simp) := by
      ext y
      rw [hprob y]
      have hcard : ({y0, y1} : Finset (Fin 2 → Bool)).card = 2 := Finset.card_pair hy_ne
      simp [ProbDist.uniformOn, hcard]
    rw [heqDist, shannonEntropy_uniformOn]
    rw [Finset.card_pair hy_ne]
    norm_num
  have hBits : usefulInfoBits (codeReadoutJoint iafPrior iafOutZero) = 1 := by
    unfold usefulInfoBits
    rw [mutualInfo_codeReadoutJoint, hEnt, div_self hlogNe]
  have hEff : infoPerHeat bath 2 (codeReadoutJoint iafPrior iafOutZero) =
      (1 / 2) * (1 / (bath.kT * Real.log 2)) := by
    unfold infoPerHeat registrationCost
    rw [hBits, Nat.cast_ofNat]
    field_simp [hLandPos.ne']
  have hLt : infoPerHeat bath 2 (codeReadoutJoint iafPrior iafOutZero) <
      1 / (bath.kT * Real.log 2) := by
    rw [hEff]
    have hpos : 0 < 1 / (bath.kT * Real.log 2) := one_div_pos.mpr hLandPos
    linarith
  exact ⟨fun x => (iafRun2_zero_spec x).1, hBits, hEff, hLt⟩

/-- **Mismatched thresholds waste heat on low-information registrations (explicit strict inequality):**
1. **Too-low threshold (`θ = 1` on `iafTrainPulses`):** still triggers `r = 2` registrations per
   train while carrying `1` bit, giving `infoPerHeat = (1 / 2) / (k_B T ln 2) < 1 / (k_B T ln 2)`.
2. **Skewed/biased threshold readout (`iafOutBiased`, `1/4` vs `3/4` split on `Fin 4`):** even with
   a single registration (`r = 1`), the output marginal is non-uniform (`prob true = 1/4 ≠ 1/2`),
   so `usefulInfoBits < 1` and `infoPerHeat < 1 / (k_B T ln 2)` strictly. -/
theorem mismatched_threshold_wastes_heat_strict (bath : ThermalBath) :
    -- (1) Too-low threshold θ = 1
    ((∀ x : Fin 4, (iafRun2 ((1 : ℝ) : WithTop ℝ) (iafTrainPulses x)).crossings = 2) ∧
      infoPerHeat bath 2 (codeReadoutJoint iafPrior iafOutLow) < 1 / (bath.kT * Real.log 2)) ∧
    -- (2) Skewed/biased threshold (1/4 vs 3/4 split)
    (usefulInfoBits (codeReadoutJoint iafPrior iafOutBiased) < 1 ∧
      infoPerHeat bath 1 (codeReadoutJoint iafPrior iafOutBiased) < 1 / (bath.kT * Real.log 2)) := by
  have hLowEq : iafOutLow = iafOutZero := by
    funext x i
    unfold iafOutLow iafOutZero
    rw [(iafRun2_low_spec x).2, (iafRun2_zero_spec x).2]
  have hZero := zero_threshold_wastes_heat_strict bath
  have hNeUnif : sndMarginal (codeReadoutJoint iafPrior iafOutBiased) ≠ ProbDist.uniformBits 1 := by
    intro hEq
    have hprob := congrArg (fun p : ProbDist (Fin 1 → Bool) => p.prob (fun _ => true)) hEq
    have hL : (sndMarginal (codeReadoutJoint iafPrior iafOutBiased)).prob (fun _ => true) = 1 / 4 := by
      unfold sndMarginal codeReadoutJoint channelJoint iafPrior iafOutBiased
        ProbDist.uniform ProbDist.pointMass
      dsimp only
      rw [Fin.sum_univ_four]
      have htf : (fun _ : Fin 1 => true) ≠ (fun _ : Fin 1 => false) := fun h =>
        Bool.noConfusion (congrFun h 0)
      simp [htf]
    have hR : (ProbDist.uniformBits 1).prob (fun _ => true) = 1 / 2 := by
      unfold ProbDist.uniformBits ProbDist.pi ProbDist.uniformBit ProbDist.uniform
      simp
    rw [hL, hR] at hprob
    norm_num at hprob
  have hlogPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hLandPos : 0 < bath.kT * Real.log 2 := mul_pos bath.kT_pos hlogPos
  have hEntLt : shannonEntropy (sndMarginal (codeReadoutJoint iafPrior iafOutBiased)) < Real.log 2 := by
    have h1 : shannonEntropy (sndMarginal (codeReadoutJoint iafPrior iafOutBiased)) <
        Real.log (Fintype.card (Fin 1 → Bool) : ℝ) :=
      shannonEntropy_lt_log_card_of_ne_uniform _ (by rwa [← ProbDist.uniformBits_eq_uniform])
    simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using h1
  have hBitsLt : usefulInfoBits (codeReadoutJoint iafPrior iafOutBiased) < 1 := by
    unfold usefulInfoBits
    rw [mutualInfo_codeReadoutJoint]
    exact (div_lt_one hlogPos).mpr hEntLt
  have hEffLt : infoPerHeat bath 1 (codeReadoutJoint iafPrior iafOutBiased) <
      1 / (bath.kT * Real.log 2) := by
    unfold infoPerHeat registrationCost
    rw [Nat.cast_one, one_mul]
    exact div_lt_div_of_pos_right hBitsLt hLandPos
  refine ⟨⟨fun x => (iafRun2_low_spec x).1, ?_⟩, hBitsLt, hEffLt⟩
  rw [hLowEq]
  exact hZero.2.2.2

end NearThresholdEfficiency

/-! ## Section 3: Weak-Field Coupling (Ephaptic) and Near-Threshold Alignment -/

section WeakFieldCoupling

variable {B Inner : Type*} [Fintype B] [DecidableEq B] [Fintype Inner] [DecidableEq Inner]

/-- Joint state space of `N` threshold units: each unit `i : Fin N` holds a `(basin, inner)` pair. -/
abbrev ArrayState (N : ℕ) (B Inner : Type*) := Fin N → (B × Inner)

/-- Total number of threshold crossings across an array of `N` threshold registers
`R : Fin N → ThresholdRegister B Inner` driven by pulse vector `ps : Fin N → Pulse B Inner`. -/
def arrayCrossingCount {N : ℕ} (R : Fin N → ThresholdRegister B Inner)
    (ps : Fin N → Pulse B Inner) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin N => (R i).crosses (ps i)).card

/-- Apply a common scalar weak field `δ : ℝ` (plus a per-unit reversible within-basin kick
`kicks i`) to an `N`-unit pulse vector `ps`: every unit's amplitude shifts by `δ` and its
within-basin micro-evolution composes with `kicks i`. -/
def applyCommonField {N : ℕ} (ps : Fin N → Pulse B Inner) (δ : ℝ)
    (kicks : Fin N → (Inner ≃ Inner) := fun _ => Equiv.refl Inner) :
    Fin N → Pulse B Inner :=
  fun i =>
    { amp := (ps i).amp + δ
      target := (ps i).target
      withinKick := (ps i).withinKick.trans (kicks i) }

/-- The set of units in an `N`-unit array that were subthreshold without the common field and are
**tipped across threshold** by adding field amplitude `δ`. -/
def tippedSet {N : ℕ} (R : Fin N → ThresholdRegister B Inner)
    (ps : Fin N → Pulse B Inner) (δ : ℝ)
    (kicks : Fin N → (Inner ≃ Inner) := fun _ => Equiv.refl Inner) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun i : Fin N =>
    ¬ (R i).crosses (ps i) ∧ (R i).crosses (applyCommonField ps δ kicks i)

/-- Joint subthreshold within-basin evolution of `N` units under a collective reversible coupling
`jointKick : (Fin N → Inner) ≃ (Fin N → Inner)`: every unit's basin stays fixed while all `N`
within-basin coordinates move jointly and reversibly. -/
def jointSubthresholdFieldEquiv {N : ℕ} (jointKick : (Fin N → Inner) ≃ (Fin N → Inner)) :
    ArrayState N B Inner ≃ ArrayState N B Inner where
  toFun s i := ((s i).1, jointKick (fun j => (s j).2) i)
  invFun s i := ((s i).1, jointKick.symm (fun j => (s j).2) i)
  left_inv s := by
    ext i
    · rfl
    · change jointKick.symm (jointKick (fun j => (s j).2)) i = (s i).2
      rw [jointKick.symm_apply_apply]
  right_inv s := by
    ext i
    · rfl
    · change jointKick (jointKick.symm (fun j => (s j).2)) i = (s i).2
      rw [jointKick.apply_symm_apply]

omit [DecidableEq B] [DecidableEq Inner] in
/-- **Subthreshold collective weak field is reversible and zero-heat:**
a field that couples `N` units jointly within their basins via `jointKick : (Fin N → Inner) ≃
(Fin N → Inner)` (with no unit crossing threshold) acts bijectively on the full `N`-unit state
space `ArrayState N B Inner`, leaves every unit's macroscopic basin invariant, and admits a
zero-heat (`heat = 0`) thermodynamic process for every prior distribution `q`.

Physical/biological identification (**CONJECTURE**): models subthreshold ephaptic field coupling
moving many neural units jointly within their resting basins at zero Landauer cost. -/
theorem subthreshold_common_field_reversible_zero_heat {N : ℕ}
    (jointKick : (Fin N → Inner) ≃ (Fin N → Inner))
    (bath : ThermalBath) (q : ProbDist (ArrayState N B Inner)) :
    let e := jointSubthresholdFieldEquiv (B := B) jointKick
    Function.Bijective e ∧
    (∀ (s : ArrayState N B Inner) (i : Fin N), (e s i).1 = (s i).1) ∧
    ∃ proc : ThermodynamicProcess (Ω := ArrayState N B Inner) bath,
      proc.initial = q ∧ proc.final = q.mapEquiv e ∧ proc.heat = 0 := by
  dsimp only
  let e := jointSubthresholdFieldEquiv (B := B) jointKick
  refine ⟨e.bijective, fun _ _ => rfl, ?_⟩
  refine ⟨{
    initial := q
    final := q.mapEquiv e
    heat := 0
    second_law := by
      apply second_law_of_heat_ge_entropy_drop
      rw [shannonEntropy_mapEquiv, sub_self, mul_zero]
  }, rfl, rfl, rfl⟩

/-- **Theorem 3a (`common_field_changes_regCount_only_through_crossings`):**
Adding a nonnegative common field `δ ≥ 0` (with reversible kicks `kicks`) to an `N`-unit array
`R : Fin N → ThresholdRegister B Inner` changes the registered crossing count **only** through
field-tipped crossings (`tippedSet`):
1. **Exact count decomposition:**
   `arrayCrossingCount R (applyCommonField ps δ kicks) = arrayCrossingCount R ps + (tippedSet R ps δ kicks).card`.
2. **Un-tipped units remain reversible (`heat = 0`):** every unit `i` still subthreshold after
   adding `δ` evolves by an exact basin-preserving bijection with zero-heat thermodynamic process.
3. **Purely subthreshold field leaves registration count unchanged:** if every initially
   subthreshold unit stays below barrier after `+ δ`, then `tippedSet = ∅` and
   `arrayCrossingCount R (applyCommonField ps δ kicks) = arrayCrossingCount R ps`.
4. **Single tipped crossing costs only `1 · k_B T ln 2` extra:** if `tippedSet = {i₀}` (one unit
   tipped across threshold), then the crossing count increases by exactly `1`, and the tipped
   unit's reset pays `≥ 1 · k_B T ln 2` (independent of `N`), while all other subthreshold units
   stay zero-heat reversible. -/
theorem common_field_changes_regCount_only_through_crossings {N : ℕ}
    (R : Fin N → ThresholdRegister B Inner)
    (ps : Fin N → Pulse B Inner) {δ : ℝ} (hδ : 0 ≤ δ)
    (kicks : Fin N → (Inner ≃ Inner) := fun _ => Equiv.refl Inner) :
    let ps' := applyCommonField ps δ kicks
    -- (1) Exact additive decomposition through tipped crossings
    arrayCrossingCount R ps' = arrayCrossingCount R ps + (tippedSet R ps δ kicks).card ∧
    -- (2) Every still-subthreshold unit stays reversible with zero heat
    (∀ (i : Fin N), ¬ (R i).crosses (ps' i) →
      (R i).subthreshold (ps' i) ∧
      Function.Bijective (fun s => (R i).step s (ps' i)) ∧
      ∀ (bath : ThermalBath) (q : ProbDist (B × Inner)),
        ∃ proc : ThermodynamicProcess (Ω := B × Inner) bath,
          proc.initial = q ∧ proc.heat = 0) ∧
    -- (3) Purely subthreshold field causes zero change in registration count
    ((∀ i : Fin N, (R i).subthreshold (ps i) → (R i).subthreshold (ps' i)) →
      tippedSet R ps δ kicks = ∅ ∧ arrayCrossingCount R ps' = arrayCrossingCount R ps) ∧
    -- (4) Single tipped crossing increases count by 1 and adds only 1 Landauer bit
    (∀ (i₀ : Fin N), tippedSet R ps δ kicks = {i₀} →
      arrayCrossingCount R ps' = arrayCrossingCount R ps + 1 ∧
      (R i₀).crosses (ps' i₀) ∧
      (∀ (hCard : 2 ≤ Fintype.card (B × Inner))
        (bath : ThermalBath) (proc : ThermodynamicProcess (Ω := B × Inner) bath),
          proc.initial = @ProbDist.uniform (B × Inner) _ (Fintype.card_pos_iff.mp (by omega)) →
          proc.final = ProbDist.pointMass ((ps' i₀).target, (R i₀).attractor (ps' i₀).target) →
          bath.kT * Real.log 2 ≤ proc.heat)) := by
  classical
  dsimp only
  let ps' := applyCommonField ps δ kicks
  have hMono : ∀ i : Fin N, (R i).crosses (ps i) → (R i).crosses (ps' i) := by
    intro i hi
    unfold ThresholdRegister.crosses ps' applyCommonField at *
    have hle : ((ps i).amp : WithTop ℝ) ≤ (((ps i).amp + δ : ℝ) : WithTop ℝ) :=
      WithTop.coe_le_coe.mpr (by linarith)
    exact hi.trans hle
  have hSplit : arrayCrossingCount R ps' =
      arrayCrossingCount R ps + (tippedSet R ps δ kicks).card := by
    unfold arrayCrossingCount tippedSet
    let A := Finset.univ.filter (fun i : Fin N => (R i).crosses (ps i))
    let A' := Finset.univ.filter (fun i : Fin N => (R i).crosses (ps' i))
    let Tset := Finset.univ.filter (fun i : Fin N => ¬ (R i).crosses (ps i) ∧ (R i).crosses (ps' i))
    change A'.card = A.card + Tset.card
    have hdisj : Disjoint A Tset := by
      rw [Finset.disjoint_left]
      intro i hiA hiT
      exact (Finset.mem_filter.mp hiT).2.1 (Finset.mem_filter.mp hiA).2
    have hunion : A ∪ Tset = A' := by
      ext i
      simp only [A, A', Tset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (hA | ⟨_, hA'⟩)
        · exact hMono i hA
        · exact hA'
      · intro hA'
        by_cases hA : (R i).crosses (ps i)
        · exact Or.inl hA
        · exact Or.inr ⟨hA, hA'⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  refine ⟨hSplit, ?_, ?_, ?_⟩
  · intro i hnc
    have hSub : (R i).subthreshold (ps' i) := ((R i).subthreshold_iff_not_crosses (ps' i)).mpr hnc
    have hPass := fun bath q => (R i).subthreshold_reversible_pass_through hSub bath q
    refine ⟨hSub, ?_, fun bath q => ?_⟩
    · have heq : (fun s => (R i).step s (ps' i)) = (R i).stepEquiv_of_subthreshold hSub := by
        funext s; exact ((R i).stepEquiv_of_subthreshold_apply hSub s).symm
      rw [heq]
      exact ((R i).stepEquiv_of_subthreshold hSub).bijective
    · obtain ⟨proc, hinit, _, hheat⟩ := (hPass bath q).2.2
      exact ⟨proc, hinit, hheat⟩
  · intro hAllSub
    have hEmpty : tippedSet R ps δ kicks = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      obtain ⟨hnc, hc'⟩ := (Finset.mem_filter.mp hi).2
      have hSub : (R i).subthreshold (ps i) := ((R i).subthreshold_iff_not_crosses (ps i)).mpr hnc
      have hSub' : (R i).subthreshold (ps' i) := hAllSub i hSub
      exact ((R i).subthreshold_iff_not_crosses (ps' i)).mp hSub' hc'
    refine ⟨hEmpty, ?_⟩
    rw [hSplit, hEmpty, Finset.card_empty, add_zero]
  · intro i₀ hSingle
    have hmem : i₀ ∈ tippedSet R ps δ kicks := by rw [hSingle]; simp
    have hCross : (R i₀).crosses (ps' i₀) := (Finset.mem_filter.mp hmem).2.2
    refine ⟨by rw [hSplit, hSingle, Finset.card_singleton], hCross, ?_⟩
    intro hCard bath proc hInit hFinal
    exact (((R i₀).superthreshold_merges_and_costs_landauer hCross hCard).2.2.2
      bath proc hInit hFinal).2

/-! ### Alignment Near Threshold (`AlignmentArrow` Link) -/

/-- Collective field amplitude generated by `N` phase oscillators with coupling strength `g`:
`alignedFieldAmp g φ = g · AlignmentArrow.orderParamSq φ = g · r²`. -/
def alignedFieldAmp {N : ℕ} (g : ℝ) (φ : Fin N → ℝ) : ℝ :=
  g * orderParamSq φ

/-- The sentinel pulse driven by base subthreshold amplitude `a₀` plus the `N`-unit collective
alignment field `g · r²`, targeting `true` when coherent. -/
def alignedSentinelPulse {N : ℕ} (a₀ g : ℝ) (φ : Fin N → ℝ) : Pulse Bool Unit where
  amp := a₀ + alignedFieldAmp g φ
  target := true
  withinKick := Equiv.refl Unit

/-- **Theorem 3b (`near_threshold_alignment_crossing`):**
Consider `N ≥ 1` Kuramoto phase oscillators (`AlignmentArrow`, attractive coupling `K > 0`) coupled
with field strength `g > 0` to a threshold register tuned **near threshold** in the coherence window
`a₀ + g / N < θ ≤ a₀ + g`:
1. **Incoherent configurations stay subthreshold (zero crossings, reversible, zero heat):**
   for any `φ` with `N * orderParamSq φ ≤ 1` (the non-contracting regime of `AlignmentArrow`),
   `alignedSentinelPulse a₀ g φ` is strictly subthreshold.
2. **Splay state stays subthreshold (`N ≥ 2`):** the incoherent splay configuration
   `φⱼ = 2π j / N` (`AlignmentArrow.splay_state_no_contraction`) stays strictly subthreshold.
3. **Full phase alignment tips the crossing:** whenever `FullPhaseAlignment φ` holds
   (`orderParamSq φ = 1`, `∀ i j, cos(φ j - φ i) = 1`, `div F = -K (N - 1)`),
   `alignedSentinelPulse a₀ g φ` crosses threshold `θ`.
4. **A field-tipped crossing certifies collective coherence:** if `alignedSentinelPulse a₀ g φ`
   crosses `θ`, then `1 < N * orderParamSq φ` AND the Kuramoto flow strictly contracts phase space
   (`AlignmentArrow.vecDiv (kuramotoField K ω) φ < 0`). -/
theorem near_threshold_alignment_crossing {N : ℕ} (hN : 1 ≤ N)
    {K g a₀ θ : ℝ} (hK : 0 < K) (hg : 0 < g) (ω : Fin N → ℝ)
    (hLo : a₀ + g / (N : ℝ) < θ) (hHi : θ ≤ a₀ + g) :
    let R := regOfThreshold (fun _ : Bool => ()) (θ : WithTop ℝ)
    -- (1) Incoherent configurations stay strictly subthreshold
    (∀ φ : Fin N → ℝ, (N : ℝ) * orderParamSq φ ≤ 1 →
      R.subthreshold (alignedSentinelPulse a₀ g φ)) ∧
    -- (2) Splay state stays strictly subthreshold for N ≥ 2
    (2 ≤ N →
      let φ_splay : Fin N → ℝ := fun j => 2 * Real.pi * (j.val : ℝ) / (N : ℝ)
      R.subthreshold (alignedSentinelPulse a₀ g φ_splay)) ∧
    -- (3) Full phase alignment tips the crossing
    (∀ φ : Fin N → ℝ, FullPhaseAlignment φ →
      R.crosses (alignedSentinelPulse a₀ g φ) ∧
      (∀ i j : Fin N, Real.cos (φ j - φ i) = 1) ∧
      vecDiv (kuramotoField K ω) φ = -K * ((N : ℝ) - 1)) ∧
    -- (4) Crossing certifies collective coherence & Kuramoto contraction
    (∀ φ : Fin N → ℝ, R.crosses (alignedSentinelPulse a₀ g φ) →
      1 < (N : ℝ) * orderParamSq φ ∧
      vecDiv (kuramotoField K ω) φ < 0) := by
  dsimp only
  let R := regOfThreshold (fun _ : Bool => ()) (θ : WithTop ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro φ hIncoh
    unfold ThresholdRegister.subthreshold regOfThreshold alignedSentinelPulse alignedFieldAmp
    apply WithTop.coe_lt_coe.mpr
    have hr_le : orderParamSq φ ≤ 1 / (N : ℝ) := by
      rw [le_div_iff₀ hNpos]
      linarith
    have hg_le : g * orderParamSq φ ≤ g / (N : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hr_le hg.le
      rwa [mul_one_div] at h1
    linarith
  · intro hN2
    let φ_splay : Fin N → ℝ := fun j => 2 * Real.pi * (j.val : ℝ) / (N : ℝ)
    have hr0 : orderParamSq φ_splay = 0 := (splay_state_no_contraction hN2 hK ω).1
    unfold ThresholdRegister.subthreshold regOfThreshold alignedSentinelPulse alignedFieldAmp
    apply WithTop.coe_lt_coe.mpr
    rw [hr0, mul_zero, add_zero]
    have hgN : 0 < g / (N : ℝ) := div_pos hg hNpos
    linarith
  · intro φ hAligned
    have hr1 : orderParamSq φ = 1 := (orderParamSq_eq_one_iff_aligned hN φ).mpr hAligned
    refine ⟨?_, (fullPhaseAlignment_iff_cos_eq_one hN φ).mp hAligned,
      (contraction_iff_coherent hN hK ω φ).2.2.2.1 hAligned⟩
    unfold ThresholdRegister.crosses regOfThreshold alignedSentinelPulse alignedFieldAmp
    apply WithTop.coe_le_coe.mpr
    rw [hr1, mul_one]
    exact hHi
  · intro φ hCross
    unfold ThresholdRegister.crosses regOfThreshold alignedSentinelPulse alignedFieldAmp at hCross
    have hamp : θ ≤ a₀ + g * orderParamSq φ := WithTop.coe_le_coe.mp hCross
    have hgt : g / (N : ℝ) < g * orderParamSq φ := by linarith
    have hr_gt : 1 / (N : ℝ) < orderParamSq φ := by
      have hrew : g / (N : ℝ) = g * (1 / (N : ℝ)) := by rw [mul_one_div]
      rw [hrew] at hgt
      exact lt_of_mul_lt_mul_left hgt hg.le
    have hNr : 1 < (N : ℝ) * orderParamSq φ := by
      have h1 := (div_lt_iff₀ hNpos).mp hr_gt
      linarith
    exact ⟨hNr, (contraction_iff_coherent hN hK ω φ).1.mpr hNr⟩

/-- Binary `N`-unit population ensemble (`Bool`, uniform `1/2` each): `false` is the incoherent
splay configuration (`r² = 0`) and `true` is the fully aligned configuration (`φ = 0`, `r² = 1`). -/
def coherentPopulationState (N : ℕ) (b : Bool) : Fin N → ℝ :=
  if b then (fun _ => 0) else (fun j => 2 * Real.pi * (j.val : ℝ) / (N : ℝ))

/-- **Theorem 3c (`aligned_single_crossing_registers_joint_fact`):**
On an `N`-unit population (`2 ≤ N`) near threshold (`a₀ + g / N < θ ≤ a₀ + g`) drawn uniformly
between the incoherent splay state (`false`) and the fully aligned state (`true`):
1. The `N` units themselves remain subthreshold under the collective field (zero heat on the `N`
   individual units via `subthreshold_common_field_reversible_zero_heat`).
2. A single sentinel threshold register crosses **if and only if** the `N`-unit population is in
   the coherent aligned state (`∀ i j, cos(φ j - φ i) = 1` and `div F = -K (N - 1) < 0`).
3. That **one** paid registration event (`r = 1`, cost `1 · k_B T ln 2`, independent of `N`)
   carries `1` full bit of mutual information about the joint `N`-unit coherent state and attains
   the exact Landauer limit `infoPerHeat = 1 / (k_B T ln 2)`.
4. For every `N ≥ 2`, registering the joint fact via one aligned field-tipped crossing is strictly
   cheaper (and strictly higher information per heat) than registering all `N` units separately:
   `registrationCost bath 1 < registrationCost bath N` and
   `infoPerHeat bath N < infoPerHeat bath 1 = 1 / (k_B T ln 2)`.

Physical/biological identification (**CONJECTURE**): models an ephaptic field tipping one
aligned near-threshold readout event to register a collective neural state at `O(1)` Landauer
cost rather than `O(N)`. -/
theorem aligned_single_crossing_registers_joint_fact {N : ℕ} (hN : 2 ≤ N)
    {K g a₀ θ : ℝ} (hK : 0 < K) (hg : 0 < g) (ω : Fin N → ℝ)
    (hLo : a₀ + g / (N : ℝ) < θ) (hHi : θ ≤ a₀ + g)
    (bath : ThermalBath) :
    let R := regOfThreshold (fun _ : Bool => ()) (θ : WithTop ℝ)
    let sentinelOut : Bool → Fin 1 → Bool :=
      fun b _ => by classical exact decide (R.crosses (alignedSentinelPulse a₀ g (coherentPopulationState N b)))
    let jointSingle := codeReadoutJoint ProbDist.uniformBit sentinelOut
    let jointPerUnit := codeReadoutJoint ProbDist.uniformBit
      (fun b (_ : Fin N) => sentinelOut b 0)
    -- (1) Crossing detects exact N-unit alignment (false -> subthreshold, true -> aligned crossing)
    (R.subthreshold (alignedSentinelPulse a₀ g (coherentPopulationState N false)) ∧
      R.crosses (alignedSentinelPulse a₀ g (coherentPopulationState N true)) ∧
      FullPhaseAlignment (coherentPopulationState N true) ∧
      vecDiv (kuramotoField K ω) (coherentPopulationState N true) = -K * ((N : ℝ) - 1)) ∧
    -- (2) Single paid event carries 1 full bit at exact Landauer limit
    usefulInfoBits jointSingle = 1 ∧
    infoPerHeat bath 1 jointSingle = 1 / (bath.kT * Real.log 2) ∧
    -- (3) Strictly beats paying for all N units separately
    registrationCost bath 1 < registrationCost bath N ∧
    infoPerHeat bath N jointPerUnit < infoPerHeat bath 1 jointSingle := by
  classical
  dsimp only
  let R := regOfThreshold (fun _ : Bool => ()) (θ : WithTop ℝ)
  let sentinelOut : Bool → Fin 1 → Bool :=
    fun b _ => decide (R.crosses (alignedSentinelPulse a₀ g (coherentPopulationState N b)))
  let jointSingle := codeReadoutJoint ProbDist.uniformBit sentinelOut
  let jointPerUnit := codeReadoutJoint ProbDist.uniformBit
    (fun b (_ : Fin N) => sentinelOut b 0)
  have hN1 : 1 ≤ N := by omega
  have hNT := near_threshold_alignment_crossing hN1 hK hg ω hLo hHi
  have hSubFalse : R.subthreshold (alignedSentinelPulse a₀ g (coherentPopulationState N false)) := by
    simpa [coherentPopulationState] using hNT.2.1 hN
  have hAlignedTrue : FullPhaseAlignment (coherentPopulationState N true) := by
    simpa [coherentPopulationState] using fullPhaseAlignment_of_all_eq (N := N) (θ := fun _ => 0)
      (fun _ _ => rfl)
  have hCrossTrue : R.crosses (alignedSentinelPulse a₀ g (coherentPopulationState N true)) :=
    (hNT.2.2.1 _ hAlignedTrue).1
  have hDivTrue : vecDiv (kuramotoField K ω) (coherentPopulationState N true) =
      -K * ((N : ℝ) - 1) :=
    (hNT.2.2.1 _ hAlignedTrue).2.2
  have hNotCrossFalse : ¬ R.crosses (alignedSentinelPulse a₀ g (coherentPopulationState N false)) :=
    (R.subthreshold_iff_not_crosses _).mp hSubFalse
  have houtEq : ∀ b : Bool, sentinelOut b = fun _ => b := by
    intro b
    funext _
    cases b
    · simp [sentinelOut, hNotCrossFalse]
    · simp [sentinelOut, hCrossTrue]
  have hUnif : sndMarginal jointSingle = ProbDist.uniformBits 1 := by
    ext y
    have hy : y = (fun _ => y 0) := by ext i; rw [Subsingleton.elim i 0]
    rw [hy]
    unfold jointSingle sndMarginal codeReadoutJoint channelJoint ProbDist.uniformBit
      ProbDist.uniform ProbDist.pointMass ProbDist.uniformBits ProbDist.pi
    have hft : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := fun h =>
      Bool.noConfusion (congrFun h 0)
    simp only [houtEq, Fintype.sum_bool, Fin.prod_univ_one]
    cases y 0 <;> simp [hft, hft.symm, ProbDist.uniformBit, ProbDist.uniform]
  have hlogPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogNe : Real.log 2 ≠ 0 := hlogPos.ne'
  have hLandPos : 0 < bath.kT * Real.log 2 := mul_pos bath.kT_pos hlogPos
  have hBitsSingle : usefulInfoBits jointSingle = 1 := by
    unfold usefulInfoBits
    rw [mutualInfo_codeReadoutJoint, hUnif, shannonEntropy_uniformBits]
    norm_num [div_self hlogNe]
  have hEffSingle : infoPerHeat bath 1 jointSingle = 1 / (bath.kT * Real.log 2) := by
    unfold infoPerHeat registrationCost
    rw [hBitsSingle]
    norm_num
  have hCostLt : registrationCost bath 1 < registrationCost bath N := by
    unfold registrationCost
    have h1N : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
    exact mul_lt_mul_of_pos_right h1N hLandPos
  have hBitsPerUnitLe : usefulInfoBits jointPerUnit ≤ 1 := by
    unfold usefulInfoBits
    have hle : mutualInfo jointPerUnit ≤ shannonEntropy (fstMarginal jointPerUnit) :=
      mutualInfo_le_shannonEntropy_fst jointPerUnit
    have hfst : fstMarginal jointPerUnit = ProbDist.uniformBit := by
      unfold jointPerUnit codeReadoutJoint
      exact fstMarginal_channelJoint _ _
    rw [hfst, shannonEntropy_uniformBit] at hle
    exact (div_le_one hlogPos).mpr hle
  have hEffPerUnitLt : infoPerHeat bath N jointPerUnit < infoPerHeat bath 1 jointSingle := by
    rw [hEffSingle]
    unfold infoPerHeat
    have hCostNPos : 0 < registrationCost bath N := by
      unfold registrationCost
      have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      exact mul_pos hNposR hLandPos
    calc
      usefulInfoBits jointPerUnit / registrationCost bath N
          ≤ 1 / registrationCost bath N := div_le_div_of_nonneg_right hBitsPerUnitLe hCostNPos.le
      _ < 1 / registrationCost bath 1 := one_div_lt_one_div_of_lt
          (by unfold registrationCost; simpa using hLandPos) hCostLt
      _ = 1 / (bath.kT * Real.log 2) := by unfold registrationCost; simp
  exact ⟨⟨hSubFalse, hCrossTrue, hAlignedTrue, hDivTrue⟩, hBitsSingle, hEffSingle, hCostLt,
    hEffPerUnitLt⟩

end WeakFieldCoupling

/-! ## Section 4: Extreme-Threshold Countermodels (`θ = 0` and `θ = ⊤`) -/

section ExtremeCountermodels

/-- **Countermodel 4a (`θ = 0` registers every pulse, zero useful information per heat):**
With `barrier = 0` (`zeroBarrierRegister`) on any `T ≥ 1` nonnegative pulse train whose target
basins are independent of the input `X` (e.g., constant carrier/noise pulses):
1. Every pulse crosses threshold: `crossingCount = T ≥ 1`, registration count is `T` bits, and
   every individual step merges prior histories (`¬ Injective`).
2. The Landauer cost is strictly positive: `0 < registrationCost bath T = T · k_B T ln 2`.
3. Mutual information between input and registered output is `0` (`usefulInfoBits = 0`), so
   **`infoPerHeat bath T joint = 0`** (all heat is wasted on uninformative registrations). -/
theorem countermodel_zero_threshold_zero_info_per_heat
    {X Inner : Type*} [Fintype X] [Fintype Inner] [DecidableEq Inner] [Nonempty Inner]
    (attractor : Bool → Inner) {T : ℕ} (hT : 1 ≤ T)
    (b₀ : Fin T → Bool) (pX : ProbDist X)
    (ps : X → Fin T → Pulse Bool Inner)
    (hNonneg : ∀ (x : X) (i : Fin T), 0 ≤ (ps x i).amp)
    (constTarget : Fin T → Bool)
    (hConst : ∀ (x : X) (i : Fin T), (ps x i).target = constTarget i)
    (bath : ThermalBath) :
    let R := ThresholdRegister.zeroBarrierRegister attractor
    let out : X → Fin T → Bool := fun x i => (ps x i).target
    let joint := codeReadoutJoint pX out
    (∀ x : X,
      (∀ i : Fin T, R.crosses (ps x i)) ∧
      R.crossingCount (ps x) = T ∧
      Real.logb 2 ((R.crossingOutcomes b₀ (ps x)).ncard : ℝ) = (T : ℝ) ∧
      (∀ i : Fin T, ¬ Function.Injective (fun s => R.step s (ps x i)))) ∧
    0 < registrationCost bath T ∧
    usefulInfoBits joint = 0 ∧
    infoPerHeat bath T joint = 0 := by
  dsimp only
  let R := ThresholdRegister.zeroBarrierRegister attractor
  let out : X → Fin T → Bool := fun x i => (ps x i).target
  let joint := codeReadoutJoint pX out
  have houtConst : out = fun _ => constTarget := by
    funext x i
    exact hConst x i
  have hMI0 : mutualInfo joint = 0 := by
    unfold joint
    rw [houtConst]
    exact (RecordRequiresErasure.constant_initial_record_zero_cost pX constTarget).2.2
  have hBits0 : usefulInfoBits joint = 0 := by
    unfold usefulInfoBits
    rw [hMI0, zero_div]
  have hCostPos : 0 < registrationCost bath T := by
    unfold registrationCost
    have hTPos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
    exact mul_pos hTPos (mul_pos bath.kT_pos (Real.log_pos one_lt_two))
  refine ⟨fun x => ThresholdRegister.zeroBarrier_registers_every_pulse attractor b₀ (ps x) (hNonneg x),
    hCostPos, hBits0, ?_⟩
  unfold infoPerHeat
  rw [hBits0, zero_div]

/-- **Asymptotic `θ = 0` waste corollary:** if a zero-threshold register registers every pulse of a
`T`-pulse train (`r = T`) whose total mutual information with the input is bounded by `B`, then
its useful information per unit heat vanishes as `T → ∞` (`Tendsto ... atTop (𝓝 0)`). -/
theorem zero_threshold_efficiency_tendsto_zero (bath : ThermalBath) (B : ℝ)
    (info : ℕ → ℝ) (hNonneg : ∀ T, 0 ≤ info T) (hBound : ∀ T, info T ≤ B) :
    Tendsto (fun T : ℕ => info T / registrationCost bath T) atTop (𝓝 0) := by
  have hLandPos : 0 < bath.kT * Real.log 2 := mul_pos bath.kT_pos (Real.log_pos one_lt_two)
  have hUpper : Tendsto (fun T : ℕ => (B / (bath.kT * Real.log 2)) * ((T : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa [mul_zero] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
        (B / (bath.kT * Real.log 2))
  refine squeeze_zero (fun T => ?_) (fun T => ?_) hUpper
  · exact div_nonneg (hNonneg T)
      (mul_nonneg (Nat.cast_nonneg T) hLandPos.le)
  · by_cases hT0 : T = 0
    · subst hT0
      simp [registrationCost]
    · have hTPos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT0)
      unfold registrationCost
      have hrew : (B / (bath.kT * Real.log 2)) * (T : ℝ)⁻¹ =
          B / ((T : ℝ) * (bath.kT * Real.log 2)) := by
        field_simp [hTPos.ne', hLandPos.ne']
      rw [hrew]
      exact div_le_div_of_nonneg_right (hBound T) (mul_pos hTPos hLandPos).le

/-- **Countermodel 4b (`θ = ⊤` registers nothing — gravity-wave-like pass-through):**
With `barrier = ⊤` (`infiniteBarrierRegister`) on any finite pulse train `ps : X → Fin T → Pulse
Bool Inner`:
1. No pulse ever crosses threshold (`crossingCount = 0`, registration count `= 0` bits).
2. Every input's composite state map `runState R · (ps x)` is a reversible bijection admitting a
   zero-heat thermodynamic process (`heat = 0`).
3. Because nothing ever registers, the registered output is constant (`usefulInfoBits = 0`),
   `registrationCost = 0`, and **`infoPerHeat = 0`**.

Physical identification (**CONJECTURE**): models arbitrarily weakly coupled degrees of freedom
(such as gravitational waves passing through matter without tripping a detector). -/
theorem countermodel_infinite_threshold_gravity_wave
    {X Inner : Type*} [Fintype X] [Fintype Inner] [DecidableEq Inner] [Nonempty Inner]
    (attractor : Bool → Inner) {T : ℕ}
    (b₀ : Fin T → Bool) (pX : ProbDist X)
    (ps : X → Fin T → Pulse Bool Inner)
    (bath : ThermalBath) (q : ProbDist (Bool × Inner)) :
    let R := ThresholdRegister.infiniteBarrierRegister attractor
    let regOut : X → Fin T → Option Bool :=
      fun x i => by classical exact if R.crosses (ps x i) then some (ps x i).target else none
    let joint := codeReadoutJoint pX regOut
    (∀ x : X,
      (∀ i : Fin T, R.subthreshold (ps x i) ∧ ¬ R.crosses (ps x i)) ∧
      R.crossingCount (ps x) = 0 ∧
      Real.logb 2 ((R.crossingOutcomes b₀ (ps x)).ncard : ℝ) = 0 ∧
      Function.Injective (fun s => R.runState s (ps x)) ∧
      ∃ e : (Bool × Inner) ≃ (Bool × Inner),
        (∀ s, e s = R.runState s (ps x)) ∧
        ∃ proc : ThermodynamicProcess (Ω := Bool × Inner) bath,
          proc.initial = q ∧ proc.final = q.mapEquiv e ∧ proc.heat = 0) ∧
    registrationCost bath 0 = 0 ∧
    usefulInfoBits joint = 0 ∧
    infoPerHeat bath 0 joint = 0 := by
  classical
  dsimp only
  let R := ThresholdRegister.infiniteBarrierRegister attractor
  let regOut : X → Fin T → Option Bool :=
    fun x i => if R.crosses (ps x i) then some (ps x i).target else none
  let joint := codeReadoutJoint pX regOut
  have hAll := fun x => ThresholdRegister.infiniteBarrier_registers_none_gravity_wave attractor b₀ (ps x) bath q
  have houtConst : regOut = fun _ _ => none := by
    funext x i
    have hnc : ¬ R.crosses (ps x i) := ((hAll x).1 i).2
    simp [regOut, hnc]
  have hMI0 : mutualInfo joint = 0 := by
    unfold joint
    rw [houtConst]
    exact (RecordRequiresErasure.constant_initial_record_zero_cost pX (fun _ => none)).2.2
  have hBits0 : usefulInfoBits joint = 0 := by
    unfold usefulInfoBits
    rw [hMI0, zero_div]
  have hCost0 : registrationCost bath 0 = 0 := by
    unfold registrationCost
    simp
  refine ⟨hAll, hCost0, hBits0, ?_⟩
  unfold infoPerHeat
  rw [hBits0, zero_div]

end ExtremeCountermodels

end

end Unification.NearThreshold

-- Axiom audit for every theorem in Unification.NearThreshold
#print axioms Unification.NearThreshold.crosses_antitone_threshold
#print axioms Unification.NearThreshold.subthreshold_mono_threshold
#print axioms Unification.NearThreshold.crossingCount_split_removed
#print axioms Unification.NearThreshold.crossingCount_antitone_threshold
#print axioms Unification.NearThreshold.removed_merge_is_reversible_zero_heat
#print axioms Unification.NearThreshold.coarsenObs_thresholdObs
#print axioms Unification.NearThreshold.thresholdCut_realizedHistories_image
#print axioms Unification.NearThreshold.thresholdCut_histCount_antitone
#print axioms Unification.NearThreshold.thresholdCut_cutTime_antitone
#print axioms Unification.NearThreshold.thresholdCut_regCount_antitone
#print axioms Unification.NearThreshold.thresholdCut_mergesPerTick_antitone
#print axioms Unification.NearThreshold.threshold_raised_sim_with_ledger
#print axioms Unification.NearThreshold.silent_coarse_graining_contradicts_balanced_ledger
#print axioms Unification.NearThreshold.klDiv_uniform_eq_log_card_sub_entropy
#print axioms Unification.NearThreshold.shannonEntropy_eq_log_card_iff_uniform
#print axioms Unification.NearThreshold.shannonEntropy_lt_log_card_of_ne_uniform
#print axioms Unification.NearThreshold.bitMarginal_sndMarginal_codeReadoutJoint
#print axioms Unification.NearThreshold.bitMarginal_uniformBits
#print axioms Unification.NearThreshold.usefulInfoBits_le_registrations_iff
#print axioms Unification.NearThreshold.near_threshold_efficiency_bound
#print axioms Unification.NearThreshold.matched_threshold_attains_landauer_limit
#print axioms Unification.NearThreshold.zero_threshold_wastes_heat_strict
#print axioms Unification.NearThreshold.mismatched_threshold_wastes_heat_strict
#print axioms Unification.NearThreshold.subthreshold_common_field_reversible_zero_heat
#print axioms Unification.NearThreshold.common_field_changes_regCount_only_through_crossings
#print axioms Unification.NearThreshold.near_threshold_alignment_crossing
#print axioms Unification.NearThreshold.aligned_single_crossing_registers_joint_fact
#print axioms Unification.NearThreshold.countermodel_zero_threshold_zero_info_per_heat
#print axioms Unification.NearThreshold.zero_threshold_efficiency_tendsto_zero
#print axioms Unification.NearThreshold.countermodel_infinite_threshold_gravity_wave
