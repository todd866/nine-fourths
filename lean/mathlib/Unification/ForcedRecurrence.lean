import Unification.Spine.Torus
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Forced recurrence

THESIS. The time axis is the unstable, unconcentrated readout of the whole. A pattern that
comes back around in time is therefore extraordinarily hard to get. Spontaneous return in many
dimensions takes a time that grows exponentially with the number of dimensions.

A living system makes a high-dimensional return, not a low-dimensional one. It is not a limit
cycle (a 1-dimensional loop). The return is to a high-dimensional attracting set of dimension
`d'` inside the ambient `d`.

* The state never returns: on the set, the return time to an `ε`-neighbourhood still grows like
  `ε ^ (-d')`.
* The set always returns: never exactly the same twice, always the same pattern.
* The forcing contracts only the `d - d'` transverse directions. The log-volume loss of staying on the
  set scales with the codimension, not with the dimension (a volume count, not an energy law). The `d'` directions on the set stay free.

The theorems show three things: unforced return is negligible in high dimension; forcing a
return requires contraction of phase volume; contraction requires dissipation. They say nothing
about what the upstream pattern is.

## Status

* **PROVED.** The cube of side `ε` in `[0, 1]^d` has Lebesgue volume `ε ^ d`, which tends to `0`
  as `d → ∞` when `0 ≤ ε < 1`. This is the same decay as
  `Unification.BitFromIt.MeasurabilityHorizon.relVolume_tendsto_zero`, where `relVolume ε d` is
  defined to be `ε ^ d`; here the equality with Lebesgue measure is proved.
* **BRIDGE / NAMED PREMISE.** Kac's lemma (Bull. Amer. Math. Soc. 53 (1947), 1002–1010): for an
  ergodic invertible measure-preserving transformation of a probability space, the mean return
  time to a positive-measure set equals the reciprocal of its measure. Mathlib has the
  qualitative return `MeasureTheory.MeasurePreserving.exists_mem_iterate_mem`, not this mean.
  `KacMeanReturn` records the numerical conclusion. Conditional on it, the mean return to the
  `ε`-cube is `ε ^ (-d)`.
* **PROVED, pairing with `ShadowLeak`.** Return is possible in principle.
  `Unification.ShadowLeak.finite_whole_shadow_recurrence` gives no time. The volume bound says
  the mean time, when Kac's lemma applies, grows with dimension. This is a different clock from
  `Unification.BathLeak.return_time_grows_with_depth`, which is a spectral gap `T ≥ 2π / Δω`.
* **PROVED.** A measure-preserving map sends no positive-measure set into a null set for good,
  and none into a family of neighbourhoods whose measures tend to `0`. The set of points that
  eventually remain there is invariant and null. This is the Liouville obstruction: conservative
  dynamics do not pull trajectories onto a null set.
* **PROVED.** A uniform volume factor `0 ≤ c < 1` sends the iterates of any finite-measure set
  to measure `0`. The log-volume loss per step is `log (1 / c)`.
* **BRIDGE / NAMED PREMISE.** The Gibbs entropy rate equals minus the phase-space divergence.
  In one discrete step of volume factor `c`, that export equals `log (1 / c)`. Conditional on
  `GibbsExport`, the cumulative export over `n` steps is `n * log (1 / c)`, strictly positive
  for `n > 0` and growing linearly.
* **PROVED.** On `(Fin d' → ℝ) × (Fin k → ℝ)` with `k = d - d'`, a tangential
  volume-preserving measurable equivalence and a transverse scaling by `0 ≤ c < 1` send the
  transverse component to `0`, multiply the volume of a rectangle by `c ^ k` each step, and
  leave the tangential factor measure-preserving, so the section-1 bound applies with `d'` in
  place of `d`. The log-volume loss `(k : ℝ) * log (1 / c)` depends on the codimension only.
  A limit cycle is the case `d' = 1`.
* **PROVED.** `n` phases on `UnitAddTorus (Fin n)` with `θ(t) = θ₀ + tω`. One integer relation
  `m · ω = 0`, `m ≠ 0`, freezes `m · θ(t)` and holds the orbit in a proper closed level set of
  that character. Every time-`s` map fails to be ergodic for the product of Haar measures.
  `k` such relations confine the orbit to the joint coset. Read as real linear forms, `k`
  linearly independent rows cut the lift in `ℝ^n` down to an affine subspace whose direction
  has codimension `k`.
* **PROVED, one clock.** Mathlib's `AddCircle.ergodic_add_right` says rotation of the circle is
  ergodic if and only if the angle has infinite order. Translation by `0` is not ergodic. That
  is the rigid case `n = 1`: the only integer lock is a zero frequency.
* **BRIDGE.** The converse closure statement (Kronecker–Weyl): the closure of `{tω}` in the
  `n`-torus is a subtorus of dimension `n` minus the rank of
  `{m : Fin n → ℤ | m · ω = 0}`, equivalently the rational rank of the components of `ω`.
  Mathlib has the circle (`AddCircle.denseRange_zsmul_iff`, `AddCircle.ergodic_add_right`) and
  this library has a dense pair (`Unification.Scale.Hierarchy.dense_pair_orbit`). The dimension
  count for general `n` is not proved here.
* **BRIDGE, docstring only.** With `n` independent commuting conserved quantities, every compact
  connected regular level set is an `n`-torus and the motion on it is quasi-periodic
  (Liouville–Arnold). Most of those tori, the ones with strongly non-resonant frequencies,
  persist under a small perturbation; resonant ones break into island chains that contain
  smaller tori (KAM: Kolmogorov 1954, Arnold 1963, Moser 1962). An invariant manifold persists
  when contraction normal to it dominates the motion along it (Fenichel, Indiana Univ. Math. J.
  21 (1971), 193–226). That normal contraction is the codimension cost above: pay for the
  transverse directions, leave the tangential directions free. THESIS, not proved: life is a
  high-dimensional torus formed by a nested hierarchy of clocks, persisting by paid normal
  contraction. None of these three is proved in this file.

THESIS. A cell runs many weakly coupled clocks (`n ≫ 1`), so it is high-dimensional in time. A rigid
object shares one proper time (`n = 1`). Tuning ratios, each lock a codimension, selects the
dimension `d' = n - k` of the pattern the orbit returns to. Each lock is paid for by the
dissipation of section 3.
-/

namespace Unification.ForcedRecurrence

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Pointwise Topology

noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-! ### 1. Unforced return is negligible in high dimension -/

/-- The cube of side `ε` with a corner at the origin, inside `Fin d → ℝ`. -/
def epsCube (d : ℕ) (ε : ℝ) : Set (Fin d → ℝ) :=
  Icc (fun _ : Fin d => (0 : ℝ)) (fun _ => ε)

/-- **PROVED.** The cube of side `ε ≥ 0` has Lebesgue volume `ε ^ d`. -/
theorem epsCube_volume (d : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    volume (epsCube d ε) = ENNReal.ofReal (ε ^ d) := by
  unfold epsCube
  rw [Real.volume_Icc_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [sub_zero]
  exact (ENNReal.ofReal_pow hε d).symm

/-- **PROVED.** For `ε ≤ 1` the cube sits inside the unit cube `[0, 1]^d`. -/
theorem epsCube_subset_unitCube {d : ℕ} {ε : ℝ} (hε : ε ≤ 1) :
    epsCube d ε ⊆ Icc (fun _ : Fin d => (0 : ℝ)) (fun _ => 1) := by
  intro x hx
  rw [epsCube, mem_Icc] at hx
  rw [mem_Icc]
  exact ⟨hx.1, fun i => (hx.2 i).trans hε⟩

/-- **PROVED.** For `0 ≤ ε < 1` the Lebesgue volume of the cube tends to `0` as `d → ∞`. -/
theorem epsCube_volume_tendsto_zero {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) :
    Tendsto (fun d : ℕ => (volume (epsCube d ε)).toReal) atTop (𝓝 0) := by
  refine (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).congr fun d => ?_
  rw [epsCube_volume d h0, ENNReal.toReal_ofReal (pow_nonneg h0 d)]

/-- **BRIDGE / NAMED PREMISE.** Numerical conclusion of Kac's lemma. Supply it only for an
ergodic invertible measure-preserving map of a probability space and a measurable set of
positive measure: the mean return time equals the reciprocal of that measure. -/
structure KacMeanReturn where
  meanReturn : ℝ
  measure : ℝ
  measure_pos : 0 < measure
  meanReturn_eq : meanReturn = 1 / measure

/-- **PROVED from the fields of `KacMeanReturn`.** The recorded mean return is positive. -/
theorem KacMeanReturn.meanReturn_pos (k : KacMeanReturn) : 0 < k.meanReturn := by
  rw [k.meanReturn_eq, one_div]
  exact inv_pos.mpr k.measure_pos

/-- **CONDITIONAL on `KacMeanReturn`.** The mean return to the `ε`-cube equals `ε ^ (-d)`. -/
theorem meanReturn_of_epsCube (k : KacMeanReturn) {ε : ℝ} {d : ℕ} (hε : 0 < ε)
    (hμ : k.measure = (volume (epsCube d ε)).toReal) :
    k.meanReturn = (ε ^ d)⁻¹ := by
  have hvol : (volume (epsCube d ε)).toReal = ε ^ d := by
    rw [epsCube_volume d hε.le, ENNReal.toReal_ofReal (pow_nonneg hε.le d)]
  rw [k.meanReturn_eq, hμ, hvol, one_div]

/-- **CONDITIONAL on `KacMeanReturn`.** For `0 < ε < 1` the mean return to the `ε`-cube tends
to infinity with the dimension. Pairs with `ShadowLeak.finite_whole_shadow_recurrence`: return
is possible in principle, at a time that grows with depth. -/
theorem meanReturn_tendsto_atTop {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (k : ℕ → KacMeanReturn)
    (hμ : ∀ d, (k d).measure = (volume (epsCube d ε)).toReal) :
    Tendsto (fun d : ℕ => (k d).meanReturn) atTop atTop := by
  have hform : ∀ d, (k d).meanReturn = (ε⁻¹) ^ d := by
    intro d
    rw [meanReturn_of_epsCube (k d) h0 (hμ d), inv_pow, inv_eq_one_div]
  simp_rw [hform]
  exact tendsto_pow_atTop_atTop_of_one_lt (one_lt_inv_iff₀.mpr ⟨h0, h1⟩)

/-! ### 2. Volume-preserving maps do not force a return onto a null set -/

/-- Points whose orbit from time `N` on lies in `U`. -/
def tailIn {α : Type*} (f : α → α) (U : Set α) (N : ℕ) : Set α :=
  ⋂ n : ℕ, f^[N + n] ⁻¹' U

/-- Points that eventually remain in `U`. -/
def eventuallyStays {α : Type*} (f : α → α) (U : Set α) : Set α :=
  ⋃ N : ℕ, tailIn f U N

theorem tailIn_mono {α : Type*} (f : α → α) (U : Set α) : Monotone (tailIn f U) := by
  intro N M hNM x hx
  rw [tailIn, mem_iInter] at hx ⊢
  intro n
  have hidx : N + ((M - N) + n) = M + n := by omega
  simpa [hidx] using hx ((M - N) + n)

/-- **PROVED.** Eventual staying is forward-invariant, in both directions. -/
theorem eventuallyStays_preimage {α : Type*} (f : α → α) (U : Set α) :
    f ⁻¹' eventuallyStays f U = eventuallyStays f U := by
  ext x
  simp only [eventuallyStays, mem_preimage, mem_iUnion]
  constructor
  · rintro ⟨N, hx⟩
    refine ⟨N + 1, ?_⟩
    rw [tailIn, mem_iInter] at hx ⊢
    intro n
    rw [mem_preimage]
    have hx' : f^[N + n] (f x) ∈ U := mem_preimage.mp (hx n)
    have hidx : (N + 1) + n = (N + n) + 1 := by omega
    rw [hidx, iterate_succ_apply]
    exact hx'
  · rintro ⟨N, hx⟩
    refine ⟨N, ?_⟩
    rw [tailIn, mem_iInter] at hx ⊢
    intro n
    rw [mem_preimage]
    have hx' : f^[N + (n + 1)] x ∈ U := mem_preimage.mp (hx (n + 1))
    rw [← iterate_succ_apply, Nat.succ_eq_add_one]
    have hidx : (N + n) + 1 = N + (n + 1) := by omega
    rw [hidx]
    exact hx'

theorem tailIn_subset_preimage {α : Type*} (f : α → α) (U : Set α) (N : ℕ) :
    tailIn f U N ⊆ f^[N] ⁻¹' U := by
  intro x hx
  have := mem_iInter.mp hx 0
  simpa using this

/-- **PROVED.** The set of points that eventually remain in a measurable `U` has measure at
most `μ U`. -/
theorem measure_eventuallyStays_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → α}
    (hf : MeasurePreserving f μ μ) {U : Set α} (hU : MeasurableSet U) :
    μ (eventuallyStays f U) ≤ μ U := by
  rw [eventuallyStays, (tailIn_mono f U).measure_iUnion]
  refine iSup_le fun N => ?_
  calc
    μ (tailIn f U N) ≤ μ (f^[N] ⁻¹' U) := measure_mono (tailIn_subset_preimage f U N)
    _ = μ U := (hf.iterate N).measure_preimage hU.nullMeasurableSet

/-- **PROVED.** A null measurable set is not an attractor of positive measure: the invariant
set of points that eventually remain in it is null. -/
theorem null_not_attractor {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → α}
    (hf : MeasurePreserving f μ μ) {A : Set α} (hA : MeasurableSet A) (hμ : μ A = 0) :
    μ (eventuallyStays f A) = 0 :=
  le_antisymm ((measure_eventuallyStays_le hf hA).trans_eq hμ) zero_le

/-- **PROVED.** If measurable neighbourhoods `U k` shrink in measure to `0`, the invariant set
of points that eventually remain in every one of them is null. -/
theorem shrinking_not_attractor {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → α}
    (hf : MeasurePreserving f μ μ) (U : ℕ → Set α) (hU : ∀ k, MeasurableSet (U k))
    (hsmall : Tendsto (fun k => μ (U k)) atTop (𝓝 0)) :
    μ (⋂ k, eventuallyStays f (U k)) = 0 := by
  have hle : ∀ k, μ (⋂ j, eventuallyStays f (U j)) ≤ μ (U k) := by
    intro k
    exact (measure_mono (iInter_subset _ k)).trans (measure_eventuallyStays_le hf (hU k))
  have htop : μ (⋂ k, eventuallyStays f (U k)) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hsmall (Eventually.of_forall hle)
  exact le_antisymm htop zero_le

/-! ### 3. Forcing costs dissipation -/

/-- **PROVED.** Iterating a uniform volume bound `μ (step '' s) ≤ c * μ s`. -/
theorem image_iterate_measure_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (step : α → α) {c : ℝ} (hc : 0 ≤ c)
    (hstep : ∀ s : Set α, μ (step '' s) ≤ ENNReal.ofReal c * μ s) (S : Set α) :
    ∀ n, μ (step^[n] '' S) ≤ ENNReal.ofReal (c ^ n) * μ S := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ', image_comp]
    calc
      μ (step '' (step^[n] '' S)) ≤ ENNReal.ofReal c * μ (step^[n] '' S) := hstep _
      _ ≤ ENNReal.ofReal c * (ENNReal.ofReal (c ^ n) * μ S) :=
        mul_le_mul_right ih (ENNReal.ofReal c)
      _ = ENNReal.ofReal (c ^ (n + 1)) * μ S := by
        rw [pow_succ', ← mul_assoc, ← ENNReal.ofReal_mul hc]

/-- **PROVED.** A strictly contracting volume factor sends every finite-measure set to
measure `0`. -/
theorem image_iterate_measure_tendsto_zero {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (step : α → α) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hstep : ∀ s : Set α, μ (step '' s) ≤ ENNReal.ofReal c * μ s) {S : Set α}
    (hS : μ S ≠ ∞) :
    Tendsto (fun n => μ (step^[n] '' S)) atTop (𝓝 0) := by
  have hle := image_iterate_measure_le μ step hc0 hstep S
  have hpow : Tendsto (fun n : ℕ => ENNReal.ofReal (c ^ n)) atTop (𝓝 0) :=
    (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1)
  have hmul : Tendsto (fun n => ENNReal.ofReal (c ^ n) * μ S) atTop (𝓝 0) := by
    simpa [zero_mul] using ENNReal.Tendsto.mul_const hpow (Or.inr hS)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
    (fun _ => zero_le) hle

/-- **PROVED.** One step of volume factor `0 < c < 1` loses log-volume `log (1 / c)`. -/
theorem log_volume_loss {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    -Real.log c = Real.log (1 / c) ∧ 0 < Real.log (1 / c) := by
  refine ⟨?_, ?_⟩
  · rw [Real.log_div one_ne_zero hc0.ne', Real.log_one, zero_sub]
  · exact Real.log_pos ((one_lt_div hc0).mpr hc1)

/-- **PROVED.** `n` steps lose `n * log (1 / c)`, which tends to infinity. -/
theorem cumulative_log_volume_loss {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n : ℕ) :
    (n : ℝ) * (-Real.log c) = (n : ℝ) * Real.log (1 / c) := by
  rw [(log_volume_loss hc0 hc1).1]

theorem cumulative_log_volume_loss_tendsto {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Tendsto (fun n : ℕ => (n : ℝ) * Real.log (1 / c)) atTop atTop := by
  exact Tendsto.atTop_mul_const (log_volume_loss hc0 hc1).2 tendsto_natCast_atTop_atTop

/-- **BRIDGE / NAMED PREMISE.** One step whose phase volume is multiplied by `c` exports Gibbs
entropy equal to the log-volume loss. The identification is the discrete Gibbs balance: entropy
export equals minus the divergence, and the divergence of a uniform scaling is `log c`. -/
structure GibbsExport where
  logVolumeLoss : ℝ
  entropyExport : ℝ
  export_eq_loss : entropyExport = logVolumeLoss

/-- **CONDITIONAL on `GibbsExport`.** Cumulative entropy export over `n` cycles equals
`n * log (1 / c)`. -/
theorem cumulative_entropy_export (g : GibbsExport) {c : ℝ}
    (h : g.logVolumeLoss = Real.log (1 / c)) (n : ℕ) :
    (n : ℝ) * g.entropyExport = (n : ℝ) * Real.log (1 / c) := by
  rw [g.export_eq_loss, h]

/-- **CONDITIONAL on `GibbsExport`.** For a strict contraction the cumulative export is
positive as soon as one cycle has run, and it grows linearly. -/
theorem cumulative_entropy_export_pos (g : GibbsExport) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (h : g.logVolumeLoss = Real.log (1 / c)) {n : ℕ} (hn : 0 < n) :
    0 < (n : ℝ) * g.entropyExport := by
  rw [cumulative_entropy_export g h]
  exact mul_pos (Nat.cast_pos.mpr hn) (log_volume_loss hc0 hc1).2

theorem cumulative_entropy_export_tendsto (g : GibbsExport) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (h : g.logVolumeLoss = Real.log (1 / c)) :
    Tendsto (fun n : ℕ => (n : ℝ) * g.entropyExport) atTop atTop := by
  simp_rw [cumulative_entropy_export g h]
  exact cumulative_log_volume_loss_tendsto hc0 hc1

/-! ### 4. High-dimensional return: the cost is the codimension -/

/-- Tangential map `g` on the first factor, scaling by `c` on the transverse factor. -/
def productStep {d' k : ℕ} (g : (Fin d' → ℝ) → (Fin d' → ℝ)) (c : ℝ) :
    (Fin d' → ℝ) × (Fin k → ℝ) → (Fin d' → ℝ) × (Fin k → ℝ) :=
  fun p => (g p.1, c • p.2)

theorem productStep_iterate {d' k : ℕ} (g : (Fin d' → ℝ) → (Fin d' → ℝ)) (c : ℝ)
    (n : ℕ) (p : (Fin d' → ℝ) × (Fin k → ℝ)) :
    (productStep g c)^[n] p = (g^[n] p.1, (c ^ n) • p.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih]
    ext
    · simp [productStep, iterate_succ_apply']
    · simp [productStep, pow_succ', smul_smul]

/-- **PROVED (a).** The transverse component is scaled by `c ^ n`. -/
theorem transverse_norm_iterate {d' k : ℕ} (g : (Fin d' → ℝ) → (Fin d' → ℝ)) {c : ℝ}
    (hc : 0 ≤ c) (n : ℕ) (p : (Fin d' → ℝ) × (Fin k → ℝ)) :
    ‖((productStep g c)^[n] p).2‖ = c ^ n * ‖p.2‖ := by
  rw [productStep_iterate, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hc n)]

/-- **PROVED (a).** If `0 ≤ c < 1`, the transverse component tends to `0`, so the state
approaches the slice `(Fin d' → ℝ) × {0}`. -/
theorem transverse_tendsto_zero {d' k : ℕ} (g : (Fin d' → ℝ) → (Fin d' → ℝ)) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) (p : (Fin d' → ℝ) × (Fin k → ℝ)) :
    Tendsto (fun n => ((productStep g c)^[n] p).2) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [transverse_norm_iterate g hc0]
  simpa using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const ‖p.2‖

/-- **PROVED.** Scaling `Fin k → ℝ` by `c ≥ 0` multiplies Lebesgue measure by `c ^ k`. -/
theorem transverse_smul_volume {k : ℕ} {c : ℝ} (hc : 0 ≤ c) (B : Set (Fin k → ℝ)) :
    volume (c • B) = ENNReal.ofReal (c ^ k) * volume B := by
  have h := Measure.addHaar_smul_of_nonneg (volume : Measure (Fin k → ℝ)) hc B
  simpa [Module.finrank_pi, Fintype.card_fin] using h

theorem productStep_image_prod {d' k : ℕ} (g : (Fin d' → ℝ) → (Fin d' → ℝ)) (c : ℝ)
    (A : Set (Fin d' → ℝ)) (B : Set (Fin k → ℝ)) :
    productStep g c '' (A ×ˢ B) = (g '' A) ×ˢ (c • B) := by
  ext ⟨x, y⟩
  constructor
  · intro h
    rcases h with ⟨⟨a, b⟩, hab, hxy⟩
    rcases hab with ⟨ha, hb⟩
    have hxy' : g a = x ∧ c • b = y := by
      simpa [productStep, Prod.ext_iff] using hxy
    exact ⟨⟨a, ha, hxy'.1⟩, ⟨b, hb, hxy'.2⟩⟩
  · intro h
    rcases h with ⟨⟨a, ha, hx⟩, ⟨b, hb, hy⟩⟩
    refine ⟨(a, b), ⟨ha, hb⟩, ?_⟩
    simp [productStep, hx, hy]

/-- **PROVED.** A tangential measurable equivalence that preserves Lebesgue measure preserves
the measure of every set, including under iteration. -/
theorem volume_image_equiv {d' : ℕ} (e : (Fin d' → ℝ) ≃ᵐ (Fin d' → ℝ))
    (he : MeasurePreserving e volume volume) (A : Set (Fin d' → ℝ)) :
    volume (e '' A) = volume A := by
  have himage : e '' A = e.symm ⁻¹' A := by
    ext x
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
  rw [himage]
  exact (he.symm).measure_preimage_equiv A

theorem volume_image_iterate {d' : ℕ} (e : (Fin d' → ℝ) ≃ᵐ (Fin d' → ℝ))
    (he : MeasurePreserving e volume volume) (A : Set (Fin d' → ℝ)) (n : ℕ) :
    volume ((e : (Fin d' → ℝ) → (Fin d' → ℝ))^[n] '' A) = volume A := by
  induction n generalizing A with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ', image_comp, volume_image_equiv e he, ih A]

theorem productStep_equiv_iterate_image {d' k : ℕ} (e : (Fin d' → ℝ) ≃ᵐ (Fin d' → ℝ))
    (c : ℝ) (n : ℕ) (A : Set (Fin d' → ℝ)) (B : Set (Fin k → ℝ)) :
    (productStep (e : (Fin d' → ℝ) → (Fin d' → ℝ)) c)^[n] '' (A ×ˢ B) =
      ((e : (Fin d' → ℝ) → (Fin d' → ℝ))^[n] '' A) ×ˢ ((c ^ n) • B) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ', image_comp, ih, productStep_image_prod, ← image_comp,
      ← Function.iterate_succ', pow_succ', smul_smul]

/-- **PROVED (b).** One step multiplies the volume of a rectangle by `c ^ k`, the transverse
Jacobian. The tangential equivalence contributes factor `1`. -/
theorem rectangle_volume_step {d' k : ℕ} (e : (Fin d' → ℝ) ≃ᵐ (Fin d' → ℝ))
    (he : MeasurePreserving e volume volume) {c : ℝ} (hc : 0 ≤ c)
    (A : Set (Fin d' → ℝ)) (B : Set (Fin k → ℝ)) :
    volume (productStep (e : (Fin d' → ℝ) → (Fin d' → ℝ)) c '' (A ×ˢ B)) =
      ENNReal.ofReal (c ^ k) * volume (A ×ˢ B) := by
  rw [productStep_image_prod, Measure.volume_eq_prod, Measure.prod_prod,
    volume_image_equiv e he, transverse_smul_volume hc, Measure.prod_prod, mul_left_comm]

/-- **PROVED (b).** After `n` steps the volume factor is `c ^ (k * n)`. -/
theorem rectangle_volume_iterate {d' k : ℕ} (e : (Fin d' → ℝ) ≃ᵐ (Fin d' → ℝ))
    (he : MeasurePreserving e volume volume) {c : ℝ} (hc : 0 ≤ c) (n : ℕ)
    (A : Set (Fin d' → ℝ)) (B : Set (Fin k → ℝ)) :
    volume ((productStep (e : (Fin d' → ℝ) → (Fin d' → ℝ)) c)^[n] '' (A ×ˢ B)) =
      ENNReal.ofReal (c ^ (k * n)) * volume (A ×ˢ B) := by
  rw [productStep_equiv_iterate_image, Measure.volume_eq_prod, Measure.prod_prod,
    volume_image_iterate e he, transverse_smul_volume (pow_nonneg hc n)]
  rw [show (c ^ n) ^ k = c ^ (k * n) by rw [← pow_mul, Nat.mul_comm]]
  rw [Measure.prod_prod, mul_left_comm]

/-- **PROVED.** The log-volume loss of one step is `(k : ℝ) * log (1 / c)`. The tangential
dimension does not appear. -/
theorem log_volume_loss_codim {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (k : ℕ) :
    -Real.log (c ^ k) = (k : ℝ) * Real.log (1 / c) := by
  rw [Real.log_pow, neg_mul_eq_mul_neg, (log_volume_loss hc0 hc1).1]

/-- **PROVED.** Codimension `0` costs no log-volume: the tangential directions stay free. -/
theorem log_volume_loss_codim_zero (c : ℝ) :
    -Real.log (c ^ (0 : ℕ)) = 0 := by
  simp

/-- **PROVED (b).** With positive codimension and `0 ≤ c < 1`, the volume of any
finite-measure rectangle tends to `0`. -/
theorem rectangle_volume_tendsto_zero {d' k : ℕ} (e : (Fin d' → ℝ) ≃ᵐ (Fin d' → ℝ))
    (he : MeasurePreserving e volume volume) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hk : 0 < k) (A : Set (Fin d' → ℝ)) (B : Set (Fin k → ℝ))
    (hfin : volume (A ×ˢ B) ≠ ∞) :
    Tendsto (fun n =>
      volume ((productStep (e : (Fin d' → ℝ) → (Fin d' → ℝ)) c)^[n] '' (A ×ˢ B)))
      atTop (𝓝 0) := by
  have hbase : c ^ k < 1 := pow_lt_one₀ hc0 hc1 hk.ne'
  have hle : ∀ n, volume ((productStep (⇑e) c)^[n] '' (A ×ˢ B)) =
      ENNReal.ofReal ((c ^ k) ^ n) * volume (A ×ˢ B) := by
    intro n
    rw [rectangle_volume_iterate e he hc0 n A B, ← pow_mul, mul_comm]
  simp_rw [hle]
  have hpow : Tendsto (fun n : ℕ => ENNReal.ofReal ((c ^ k) ^ n)) atTop (𝓝 0) :=
    (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hc0 k) hbase)
  simpa [zero_mul] using ENNReal.Tendsto.mul_const hpow (Or.inr hfin)

/-- **PROVED (c).** The tangential equivalence remains measure-preserving at every iterate, so
the section-1 bound applies with `d'` in place of `d`. -/
theorem tangential_iterate_measurePreserving {d' : ℕ} (e : (Fin d' → ℝ) ≃ᵐ (Fin d' → ℝ))
    (he : MeasurePreserving e volume volume) (n : ℕ) :
    MeasurePreserving (e : (Fin d' → ℝ) → (Fin d' → ℝ))^[n] volume volume :=
  he.iterate n

theorem fst_productStep_iterate {d' k : ℕ} (g : (Fin d' → ℝ) → (Fin d' → ℝ)) (c : ℝ)
    (n : ℕ) (p : (Fin d' → ℝ) × (Fin k → ℝ)) :
    ((productStep g c)^[n] p).1 = g^[n] p.1 := by
  simp [productStep_iterate]

/-- **CONDITIONAL on `KacMeanReturn`.** The tangential `ε`-cube, of dimension `d'`, has mean
return `ε ^ (-d')`. -/
theorem tangential_meanReturn (kac : KacMeanReturn) {ε : ℝ} {d' : ℕ} (hε : 0 < ε)
    (hμ : kac.measure = (volume (epsCube d' ε)).toReal) :
    kac.meanReturn = (ε ^ d')⁻¹ :=
  meanReturn_of_epsCube kac hε hμ

/-! ### 5. Many clocks -/

/-- Phase `θ₀ + tω` on the unit torus. -/
def phase {n : ℕ} (θ₀ ω : Fin n → ℝ) (t : ℝ) : Fin n → UnitAddCircle :=
  fun i => ↑(θ₀ i + t * ω i)

/-- Integer character `m · θ` on the torus. -/
abbrev intDot {n : ℕ} (m : Fin n → ℤ) (θ : Fin n → UnitAddCircle) : UnitAddCircle :=
  Spine.Torus.χ m θ

/-- On `Fin n`, the integer dot product is the unit-torus character. -/
theorem intDot_eq_χ (n : ℕ) : @intDot n = Spine.Torus.χ (ι := Fin n) := rfl

theorem continuous_intDot {n : ℕ} (m : Fin n → ℤ) : Continuous (intDot m) := by
  unfold intDot Spine.Torus.χ
  fun_prop

theorem intDot_add {n : ℕ} (m : Fin n → ℤ) (θ φ : Fin n → UnitAddCircle) :
    intDot m (θ + φ) = intDot m θ + intDot m φ := by
  simp [intDot, Spine.Torus.χ, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem intDot_sub {n : ℕ} (m : Fin n → ℤ) (θ φ : Fin n → UnitAddCircle) :
    intDot m (θ - φ) = intDot m θ - intDot m φ := by
  simp [intDot, Spine.Torus.χ, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

theorem intDot_zero {n : ℕ} (m : Fin n → ℤ) : intDot m 0 = 0 := by
  simp [intDot, Spine.Torus.χ]

theorem intDot_single {n : ℕ} (m : Fin n → ℤ) (i : Fin n) (a : UnitAddCircle) :
    intDot m (Pi.single i a) = (m i) • a := by
  classical
  unfold intDot Spine.Torus.χ
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

theorem half_ne_zero : (↑(1 / 2 : ℝ) : UnitAddCircle) ≠ 0 := by
  intro h
  rw [AddCircle.coe_eq_zero_iff] at h
  obtain ⟨q, hq⟩ := h
  have hq' : (q : ℝ) = 1 / 2 := by simpa [zsmul_eq_mul] using hq
  have h2 : (2 : ℤ) * q = 1 := by
    have : (2 : ℝ) * (q : ℝ) = 1 := by linarith
    exact_mod_cast this
  omega

/-- **PROVED.** A nonzero integer vector gives a non-constant character. -/
theorem intDot_not_const {n : ℕ} {m : Fin n → ℤ} (hm : m ≠ 0) :
    ¬ ∃ c : UnitAddCircle, intDot m = Function.const _ c := by
  intro ⟨c, hc⟩
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    contrapose! hm
    ext j
    exact hm j
  let bump : Fin n → UnitAddCircle := Pi.single i (↑((m i : ℝ)⁻¹ * (1 / 2 : ℝ)))
  have hb : intDot m bump = ↑(1 / 2 : ℝ) := by
    rw [intDot_single]
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
    have hne : (m i : ℝ) ≠ 0 := by exact_mod_cast hi
    congr 1
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have h0 : intDot m 0 = 0 := intDot_zero m
  have hne : intDot m bump ≠ intDot m 0 := by
    rw [hb, h0]
    exact half_ne_zero
  exact hne ((congrFun hc bump).trans (congrFun hc 0).symm)

theorem intDot_phase {n : ℕ} (m : Fin n → ℤ) (θ₀ ω : Fin n → ℝ) (t : ℝ) :
    intDot m (phase θ₀ ω t) =
      intDot m (fun i => ↑(θ₀ i)) + ↑(t * ∑ i, (m i : ℝ) * ω i) := by
  classical
  have hterm (i : Fin n) :
      (m i) • (↑(θ₀ i + t * ω i) : UnitAddCircle) =
        ↑((m i : ℝ) * θ₀ i) + ↑((m i : ℝ) * t * ω i) := by
    rw [AddCircle.coe_add, smul_add, ← AddCircle.coe_zsmul, ← AddCircle.coe_zsmul,
      zsmul_eq_mul, zsmul_eq_mul, mul_assoc]
  simp_rw [intDot, Spine.Torus.χ, phase, hterm, Finset.sum_add_distrib]
  have hfirst :
      (∑ i, (↑((m i : ℝ) * θ₀ i) : UnitAddCircle)) =
        ∑ i, (m i) • (↑(θ₀ i) : UnitAddCircle) := by
    simp_rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
  have hsum :
      (∑ i, (↑((m i : ℝ) * t * ω i) : UnitAddCircle)) =
        ↑(∑ i, (m i : ℝ) * t * ω i) := by
    simp
  have hscalar : (∑ i, (m i : ℝ) * t * ω i) = t * ∑ i, (m i : ℝ) * ω i := by
    trans ∑ i, t * ((m i : ℝ) * ω i)
    · refine Finset.sum_congr rfl fun i _ => ?_
      ring
    · exact (Finset.mul_sum Finset.univ (fun i => (m i : ℝ) * ω i) t).symm
  rw [hfirst, hsum, hscalar]

/-- **PROVED (a).** A locked ratio `m · ω = 0` freezes `m · θ(t)`. -/
theorem intDot_phase_const {n : ℕ} {m : Fin n → ℤ} {θ₀ ω : Fin n → ℝ}
    (hω : ∑ i, (m i : ℝ) * ω i = 0) (t : ℝ) :
    intDot m (phase θ₀ ω t) = intDot m (fun i => ↑(θ₀ i)) := by
  rw [intDot_phase, hω, mul_zero, AddCircle.coe_zero, add_zero]

/-- The coset on which `m · θ` equals its value at the initial phase. -/
def characterCoset {n : ℕ} (m : Fin n → ℤ) (θ₀ : Fin n → ℝ) : Set (Fin n → UnitAddCircle) :=
  {θ | intDot m θ = intDot m (fun i => ↑(θ₀ i))}

theorem phase_mem_characterCoset {n : ℕ} {m : Fin n → ℤ} {θ₀ ω : Fin n → ℝ}
    (hω : ∑ i, (m i : ℝ) * ω i = 0) (t : ℝ) :
    phase θ₀ ω t ∈ characterCoset m θ₀ := by
  simpa [characterCoset] using intDot_phase_const (m := m) (θ₀ := θ₀) (ω := ω) hω t

/-- **PROVED (a).** The confining level set of the character is closed. -/
theorem characterCoset_closed {n : ℕ} (m : Fin n → ℤ) (θ₀ : Fin n → ℝ) :
    IsClosed (characterCoset m θ₀) :=
  isClosed_eq (continuous_intDot m) continuous_const

theorem characterCoset_proper {n : ℕ} {m : Fin n → ℤ} (hm : m ≠ 0) (θ₀ : Fin n → ℝ) :
    characterCoset m θ₀ ≠ univ := by
  intro h
  obtain ⟨c, hc⟩ : ∃ c, intDot m = Function.const _ c := by
    refine ⟨intDot m (fun i => ↑(θ₀ i)), ?_⟩
    funext θ
    have hθ : θ ∈ characterCoset m θ₀ := by simp [h]
    simpa [characterCoset, Function.const] using hθ
  exact intDot_not_const hm ⟨c, hc⟩

/-- Time-`s` translation of the torus by `sω`. -/
def timeShift {n : ℕ} (ω : Fin n → ℝ) (s : ℝ) (θ : Fin n → UnitAddCircle) :
    Fin n → UnitAddCircle :=
  fun i => ↑(s * ω i) + θ i

/-- Product of probability Haar measures on the unit torus. -/
def torusMeasure (n : ℕ) : Measure (Fin n → UnitAddCircle) :=
  Measure.pi fun _ => AddCircle.haarAddCircle

instance torusMeasure_isOpenPosMeasure (n : ℕ) : Measure.IsOpenPosMeasure (torusMeasure n) := by
  unfold torusMeasure
  infer_instance

theorem timeShift_measurePreserving {n : ℕ} (ω : Fin n → ℝ) (s : ℝ) :
    MeasurePreserving (timeShift ω s) (torusMeasure n) (torusMeasure n) := by
  unfold timeShift torusMeasure UnitAddCircle
  exact measurePreserving_pi (fun _ : Fin n => AddCircle.haarAddCircle)
    (fun _ => AddCircle.haarAddCircle)
    (fun i => measurePreserving_add_left AddCircle.haarAddCircle (↑(s * ω i)))

theorem intDot_timeShift {n : ℕ} (m : Fin n → ℤ) (ω : Fin n → ℝ) (s : ℝ)
    (θ : Fin n → UnitAddCircle) :
    intDot m (timeShift ω s θ) = intDot m θ + ↑(s * ∑ i, (m i : ℝ) * ω i) := by
  classical
  have hterm (i : Fin n) :
      (m i) • (↑(s * ω i) + θ i) =
        ↑((m i : ℝ) * s * ω i) + (m i) • θ i := by
    rw [smul_add, ← AddCircle.coe_zsmul, zsmul_eq_mul]
    congr 1
    congr 1
    ring
  simp_rw [intDot, Spine.Torus.χ, timeShift, hterm, Finset.sum_add_distrib]
  have hsum :
      (∑ i, (↑((m i : ℝ) * s * ω i) : UnitAddCircle)) =
        ↑(∑ i, (m i : ℝ) * s * ω i) := by
    simp
  have hscalar :
      (∑ i, (m i : ℝ) * s * ω i) = s * ∑ i, (m i : ℝ) * ω i := by
    trans ∑ i, s * ((m i : ℝ) * ω i)
    · refine Finset.sum_congr rfl fun i _ => ?_
      ring
    · exact (Finset.mul_sum Finset.univ (fun i => (m i : ℝ) * ω i) s).symm
  rw [← add_comm, hsum, hscalar]

/-- **PROVED (a).** A locked ratio makes every time-`s` map of the flow non-ergodic for Haar
measure. The witnessing character is invariant under the whole flow, and it is not constant. -/
theorem not_ergodic_timeShift {n : ℕ} {m : Fin n → ℤ} {ω : Fin n → ℝ} (hm : m ≠ 0)
    (hω : ∑ i, (m i : ℝ) * ω i = 0) (s : ℝ) :
    ¬ Ergodic (timeShift ω s) (torusMeasure n) := by
  intro hE
  have hinv : intDot m ∘ timeShift ω s = intDot m := by
    funext θ
    rw [Function.comp_apply, intDot_timeShift, hω, mul_zero, AddCircle.coe_zero, add_zero]
  obtain ⟨c, hc⟩ :=
    hE.ae_eq_const_of_ae_eq_comp_ae (continuous_intDot m).aestronglyMeasurable
      (EventuallyEq.of_eq hinv)
  have heq : intDot m = Function.const _ c :=
    Measure.eq_of_ae_eq (μ := torusMeasure n) hc (continuous_intDot m) continuous_const
  exact intDot_not_const hm ⟨c, heq⟩

/-- **PROVED.** On a single clock, translation by zero is not ergodic. This is Mathlib's
criterion `AddCircle.ergodic_add_right`: the identity rotation has finite order. -/
theorem circle_zero_not_ergodic :
    ¬ Ergodic (fun θ : UnitAddCircle => θ + 0) AddCircle.haarAddCircle := by
  intro h
  have hμ : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simp
  rw [← hμ] at h
  have hord : addOrderOf (0 : UnitAddCircle) = 0 := AddCircle.ergodic_add_right.mp h
  simp [addOrderOf_zero] at hord

/-- Joint character of `k` integer rows. -/
def jointChar {k n : ℕ} (v : Fin k → Fin n → ℤ) (θ : Fin n → UnitAddCircle) :
    Fin k → UnitAddCircle :=
  fun i => intDot (v i) θ

/-- **PROVED (b), torus.** `k` locked ratios freeze the joint character, so the orbit lies in
one coset of the joint kernel. -/
theorem jointChar_phase_const {k n : ℕ} {v : Fin k → Fin n → ℤ} {θ₀ ω : Fin n → ℝ}
    (hlock : ∀ i, ∑ j, (v i j : ℝ) * ω j = 0) (t : ℝ) :
    jointChar v (phase θ₀ ω t) = jointChar v (fun j => ↑(θ₀ j)) := by
  ext i
  exact intDot_phase_const (hlock i) t

/-- The common zero set of the characters indexed by the rows of `v`. -/
abbrev jointKernel {k n : ℕ} (v : Fin k → Fin n → ℤ) : Set (Fin n → UnitAddCircle) :=
  Spine.Torus.annihilator (Submodule.span ℤ (Set.range v))

/-- The joint kernel is the annihilator of the integer span of its rows. -/
theorem jointKernel_eq_annihilator_span {k n : ℕ} (v : Fin k → Fin n → ℤ) :
    jointKernel v = Spine.Torus.annihilator (Submodule.span ℤ (Set.range v)) := rfl

/-- A phase belongs to the joint kernel exactly when its joint character is zero. -/
theorem mem_jointKernel_iff {k n : ℕ} (v : Fin k → Fin n → ℤ) (θ : Fin n → UnitAddCircle) :
    θ ∈ jointKernel v ↔ jointChar v θ = 0 := by
  rw [jointKernel_eq_annihilator_span, Spine.Torus.mem_annihilator_span_range_iff, funext_iff]
  rfl

theorem phase_mem_joint_coset {k n : ℕ} {v : Fin k → Fin n → ℤ} {θ₀ ω : Fin n → ℝ}
    (hlock : ∀ i, ∑ j, (v i j : ℝ) * ω j = 0) (t : ℝ) :
    phase θ₀ ω t - (fun j => (θ₀ j : UnitAddCircle)) ∈ jointKernel v := by
  have hsub : jointChar v (phase θ₀ ω t - fun j => (θ₀ j : UnitAddCircle)) = 0 := by
    ext i
    have hi : intDot (v i) (phase θ₀ ω t) =
        intDot (v i) (fun j => (θ₀ j : UnitAddCircle)) :=
      congrFun (jointChar_phase_const hlock t) i
    rw [show jointChar v (phase θ₀ ω t - fun j => (θ₀ j : UnitAddCircle)) i =
        intDot (v i) (phase θ₀ ω t - fun j => (θ₀ j : UnitAddCircle)) by rfl,
      intDot_sub, hi, sub_self]
    simp
  exact (mem_jointKernel_iff v _).2 hsub

/-! The same integer rows, read as real linear forms, cut the lift in `ℝ^n`. -/

/-- Standard identification of `Fin n → ℝ` with its dual, via the coordinate basis. -/
def stdDual (n : ℕ) : (Fin n → ℝ) ≃ₗ[ℝ] Module.Dual ℝ (Fin n → ℝ) :=
  (Pi.basisFun ℝ (Fin n)).toDualEquiv

theorem stdDual_apply (n : ℕ) (x y : Fin n → ℝ) : stdDual n x y = ∑ i, x i * y i := by
  classical
  let b := Pi.basisFun ℝ (Fin n)
  rw [stdDual, Module.Basis.toDualEquiv_apply]
  have hx : x = ∑ i, x i • b i := by
    simpa [b, Pi.basisFun_repr] using (b.sum_repr x).symm
  conv_lhs => rw [hx]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, Module.Basis.toDual_apply_right,
    Pi.basisFun_repr]

/-- The linear map sending coefficients `a` to `∑ i, a i • v i`. -/
def rowEmbed {k n : ℕ} (v : Fin k → Fin n → ℝ) : (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  Fintype.linearCombination ℝ v

/-- The map `x ↦ (i ↦ v i · x)`, realised as the dual of `rowEmbed`. -/
def rowMap {k n : ℕ} (v : Fin k → Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
  (stdDual k).symm.toLinearMap ∘ₗ (rowEmbed v).dualMap ∘ₗ (stdDual n).toLinearMap

theorem rowMap_surjective {k n : ℕ} {v : Fin k → Fin n → ℝ} (hv : LinearIndependent ℝ v) :
    Surjective (rowMap v) := by
  have hinj : Injective (rowEmbed v) := hv.fintypeLinearCombination_injective
  have hdual : Surjective (rowEmbed v).dualMap := LinearMap.dualMap_surjective_of_injective hinj
  simpa [rowMap, LinearMap.coe_comp, LinearEquiv.coe_coe] using
    (stdDual k).symm.surjective.comp (hdual.comp (stdDual n).surjective)

theorem rowMap_apply {k n : ℕ} (v : Fin k → Fin n → ℝ) (x : Fin n → ℝ) :
    rowMap v x = fun i => ∑ j, v i j * x j := by
  classical
  ext i
  have hcoord (z : Fin k → ℝ) : z i = (stdDual k z) (Pi.single i (1 : ℝ)) := by
    rw [stdDual_apply]
    simp [Pi.single_apply]
  rw [hcoord (rowMap v x), hcoord (fun r => ∑ j, v r j * x j)]
  have hL : (stdDual k) (rowMap v x) = (rowEmbed v).dualMap ((stdDual n) x) := by
    simp [rowMap, LinearEquiv.apply_symm_apply]
  rw [hL, LinearMap.dualMap_apply, stdDual_apply]
  have hsingle : rowEmbed v (Pi.single i (1 : ℝ)) = v i := by
    simp [rowEmbed, Fintype.linearCombination_apply_single]
  rw [hsingle, stdDual_apply]
  simp [Pi.single_apply, mul_comm]

/-- Real lift of the phase orbit. -/
def realOrbit {n : ℕ} (x₀ ω : Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  fun i => x₀ i + t * ω i

theorem phase_eq_coe_realOrbit {n : ℕ} (θ₀ ω : Fin n → ℝ) (t : ℝ) :
    phase θ₀ ω t = fun i => ↑(realOrbit θ₀ ω t i) := by
  ext i
  rfl

theorem rowMap_realOrbit {k n : ℕ} {v : Fin k → Fin n → ℝ} {x₀ ω : Fin n → ℝ}
    (hlock : ∀ i, ∑ j, v i j * ω j = 0) (t : ℝ) :
    rowMap v (realOrbit x₀ ω t) = rowMap v x₀ := by
  ext i
  simp_rw [rowMap_apply, realOrbit]
  have hterm (j : Fin n) :
      v i j * (x₀ j + t * ω j) = v i j * x₀ j + t * (v i j * ω j) := by
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hlock i, mul_zero, add_zero]

/-- **PROVED (b), covering space.** The lift stays in one coset of `ker (rowMap v)`. -/
theorem realOrbit_mem_ker_coset {k n : ℕ} {v : Fin k → Fin n → ℝ} {x₀ ω : Fin n → ℝ}
    (hlock : ∀ i, ∑ j, v i j * ω j = 0) (t : ℝ) :
    realOrbit x₀ ω t - x₀ ∈ LinearMap.ker (rowMap v) := by
  rw [LinearMap.mem_ker, map_sub, rowMap_realOrbit hlock t, sub_self]

/-- **PROVED (b), codimension.** If the `k` rows are linearly independent over `ℝ`, the
direction of that coset has codimension `k`: `finrank ker + k = n`. -/
theorem finrank_ker_rowMap {k n : ℕ} {v : Fin k → Fin n → ℝ} (hv : LinearIndependent ℝ v) :
    Module.finrank ℝ (LinearMap.ker (rowMap v)) + k = n := by
  have hrange : LinearMap.range (rowMap v) = ⊤ := LinearMap.range_eq_top.mpr (rowMap_surjective hv)
  have h := LinearMap.finrank_range_add_finrank_ker (rowMap v)
  rw [hrange, finrank_top, Module.finrank_pi, Module.finrank_pi, Fintype.card_fin,
    Fintype.card_fin] at h
  simpa [add_comm] using h

/-- Integer rows, coerced to real coordinates. -/
def realRows {k n : ℕ} (v : Fin k → Fin n → ℤ) : Fin k → Fin n → ℝ :=
  fun i j => (v i j : ℝ)

/-- **PROVED (b).** `k` linearly independent integer locks put the real orbit in an affine
subspace of codimension `k`, and put the torus orbit in the corresponding character coset. -/
theorem independent_locks_codimension {k n : ℕ} (v : Fin k → Fin n → ℤ) (x₀ ω : Fin n → ℝ)
    (hlock : ∀ i, ∑ j, (v i j : ℝ) * ω j = 0)
    (hind : LinearIndependent ℝ (realRows v)) (t : ℝ) :
    realOrbit x₀ ω t - x₀ ∈ LinearMap.ker (rowMap (realRows v)) ∧
      Module.finrank ℝ (LinearMap.ker (rowMap (realRows v))) + k = n ∧
      phase x₀ ω t - (fun j => (x₀ j : UnitAddCircle)) ∈ jointKernel v :=
  ⟨realOrbit_mem_ker_coset (v := realRows v) hlock t, finrank_ker_rowMap hind,
    phase_mem_joint_coset hlock t⟩

end

#print axioms intDot_eq_χ
#print axioms jointKernel_eq_annihilator_span
#print axioms mem_jointKernel_iff
#print axioms Unification.ForcedRecurrence.epsCube_volume
#print axioms Unification.ForcedRecurrence.epsCube_volume_tendsto_zero
#print axioms Unification.ForcedRecurrence.meanReturn_of_epsCube
#print axioms Unification.ForcedRecurrence.meanReturn_tendsto_atTop
#print axioms Unification.ForcedRecurrence.eventuallyStays_preimage
#print axioms Unification.ForcedRecurrence.null_not_attractor
#print axioms Unification.ForcedRecurrence.shrinking_not_attractor
#print axioms Unification.ForcedRecurrence.image_iterate_measure_tendsto_zero
#print axioms Unification.ForcedRecurrence.cumulative_entropy_export_tendsto
#print axioms Unification.ForcedRecurrence.transverse_tendsto_zero
#print axioms Unification.ForcedRecurrence.rectangle_volume_iterate
#print axioms Unification.ForcedRecurrence.log_volume_loss_codim
#print axioms Unification.ForcedRecurrence.tangential_iterate_measurePreserving
#print axioms Unification.ForcedRecurrence.not_ergodic_timeShift
#print axioms Unification.ForcedRecurrence.circle_zero_not_ergodic
#print axioms Unification.ForcedRecurrence.finrank_ker_rowMap
#print axioms Unification.ForcedRecurrence.independent_locks_codimension

end Unification.ForcedRecurrence
