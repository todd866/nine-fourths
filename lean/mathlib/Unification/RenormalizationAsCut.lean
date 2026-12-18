import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Logic.Function.Iterate
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic

/-!
# Renormalisation as a moving cut

## Thesis

A coarse-graining step is the registrar redrawing its cut one level up; irrelevant directions are
deep levels that participate but cannot be recorded; running couplings are the cut-dependent
accounting; universality is what survives every cut. The behaviour of the characteristic function
near `t = 0` picks the universality class, the counterpart of the onset fixing the far tail.

This module records four standard renormalisation-group facts in that vocabulary: contraction of
irrelevant modes, one-dimensional Ising decimation, Gaussian stability under block averaging, and
stable laws as characteristic-function fixed points of two-block coarse-graining.
-/

namespace Unification.RenormalizationAsCut

open Filter Topology ProbabilityTheory MeasureTheory ContinuousLinearMap
open scoped BigOperators

/-!
## 1. Universality near a fixed point: irrelevant directions die out
-/

section IrrelevantDirections

variable {Vrel Virr : Type*}
variable [NormedAddCommGroup Vrel] [NormedAddCommGroup Virr]
variable [NormedSpace ℝ Vrel] [NormedSpace ℝ Virr]

/-- One coarse-graining step on `V_rel × V_irr`: act by `A` on the relevant factor and by `B` on
the irrelevant factor. -/
noncomputable def rgStep (A : Vrel →L[ℝ] Vrel) (B : Virr →L[ℝ] Virr) (p : Vrel × Virr) :
    Vrel × Virr :=
  (A p.1, B p.2)

/-- `n` coarse-graining steps. -/
noncomputable def rgIter (A : Vrel →L[ℝ] Vrel) (B : Virr →L[ℝ] Virr) : ℕ → Vrel × Virr → Vrel × Virr
  | 0 => id
  | n + 1 => fun p => rgStep A B (rgIter A B n p)

lemma rgIter_eq_pair_iterate (A : Vrel →L[ℝ] Vrel) (B : Virr →L[ℝ] Virr) (n : ℕ)
    (p : Vrel × Virr) :
    rgIter A B n p = (A^[n] p.1, B^[n] p.2) := by
  induction n with
  | zero => simp [rgIter]
  | succ n ih =>
    simp only [rgIter, rgStep, ih, Function.iterate_succ_apply']

private lemma norm_iterate_le (B : Virr →L[ℝ] Virr) :
    ∀ n x, ‖B^[n] x‖ ≤ ‖B‖ ^ n * ‖x‖ := by
  intro n x
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    calc
      ‖B (B^[n] x)‖ ≤ ‖B‖ * ‖B^[n] x‖ := B.le_opNorm _
      _ ≤ ‖B‖ * (‖B‖ ^ n * ‖x‖) :=
        mul_le_mul_of_nonneg_left ih (ContinuousLinearMap.opNorm_nonneg B)
      _ = ‖B‖ ^ (n + 1) * ‖x‖ := by ring_nf

private lemma dist_irr_le_pow (B : Virr →L[ℝ] Virr) (u v : Virr) (n : ℕ) :
    dist (B^[n] u) (B^[n] v) ≤ ‖B‖ ^ n * dist u v := by
  simp_rw [dist_eq_norm]
  simpa [map_sub B] using norm_iterate_le B n (u - v)

/-- If two states agree on the relevant component, their separation after `n` coarse-grainings is
carried entirely by the irrelevant factor and is bounded by `‖B‖ⁿ` times their initial irrelevant
separation. -/
theorem irrelevant_distance_le_pow (A : Vrel →L[ℝ] Vrel) (B : Virr →L[ℝ] Virr)
    (p q : Vrel × Virr) (n : ℕ) (hpq : p.1 = q.1) :
    dist (rgIter A B n p) (rgIter A B n q) ≤ ‖B‖ ^ n * dist p.2 q.2 := by
  rw [rgIter_eq_pair_iterate (A := A) (B := B) (n := n) p,
      rgIter_eq_pair_iterate (A := A) (B := B) (n := n) q, dist_eq_norm]
  have hrel :
      (A^[n] p.1, B^[n] p.2) - (A^[n] q.1, B^[n] q.2) =
          (0, B^[n] p.2 - B^[n] q.2) :=
    Prod.ext (by simp [hpq]) rfl
  rw [hrel, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  dsimp only
  simpa [dist_eq_norm] using dist_irr_le_pow B p.2 q.2 n

/-- **Universality:** when the irrelevant block has operator norm strictly below one, any difference
purely in irrelevant directions is erased along the flow: if two initial points share the same
relevant coordinate, their distance after `n` steps tends to zero. -/
theorem irrelevant_differences_vanish (A : Vrel →L[ℝ] Vrel) (B : Virr →L[ℝ] Virr)
    (hB : ‖B‖ < 1) {p q : Vrel × Virr} (hpq : p.1 = q.1) :
    Tendsto (fun n => dist (rgIter A B n p) (rgIter A B n q)) atTop (𝓝 0) := by
  have hbound : ∀ n, dist (rgIter A B n p) (rgIter A B n q) ≤ ‖B‖ ^ n * dist p.2 q.2 :=
    fun n => irrelevant_distance_le_pow A B p q n hpq
  have ht : Tendsto (fun n => ‖B‖ ^ n * dist p.2 q.2) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (ContinuousLinearMap.opNorm_nonneg B) hB).mul_const _
  refine squeeze_zero (fun n => dist_nonneg) hbound ht

/-- Along a strict contraction on the irrelevant factor, every irrelevant component flows to zero. -/
theorem irrelevant_component_tendsto_zero (B : Virr →L[ℝ] Virr) (hB : ‖B‖ < 1) (v : Virr) :
    Tendsto (fun n => ‖B^[n] v‖) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => norm_iterate_le B n v) ?_
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (ContinuousLinearMap.opNorm_nonneg B) hB).mul_const _

end IrrelevantDirections

/-!
## 2. Exact 1D Ising decimation
-/

section IsingDecimation

open Real

/-- Running coupling after tracing short bonds, written as `t = tanh K`. -/
noncomputable def isingCoupling (K : ℝ) : ℝ := tanh K

private lemma tanh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ tanh x := by
  rcases eq_or_lt_of_le hx with rfl | hx'
  · simp [tanh_zero]
  · rw [tanh_eq]
    refine div_nonneg (sub_nonneg.mpr ?_) <| by positivity
    have hlt : -x < x := by linarith
    exact le_of_lt ((exp_lt_exp).mpr hlt)

/-- Decimation on the coupling parameter: `t ↦ t²` (equivalently `tanh K' = (tanh K)²`). -/
noncomputable def isingDecimate : ℝ → ℝ := fun t => t ^ 2

lemma isingDecimate_apply (t : ℝ) : isingDecimate t = t ^ 2 := rfl

lemma real_pow_two_pow (t : ℝ) (n : ℕ) : t ^ (2 ^ n : ℕ) = t ^ ((2 : ℝ) ^ n) := by
  norm_cast

lemma isingDecimate_iterate (t : ℝ) (n : ℕ) :
    isingDecimate^[n] t = t ^ (2 ^ n : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', isingDecimate, ih, ← pow_mul, pow_succ]

/-- For a nonnegative effective coupling in `[0, 1)`, repeated decimation drives the coupling to
the zero-coupling (disordered) fixed point `t = 0`. -/
theorem ising_coupling_tendsto_zero {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    Tendsto (fun n => isingDecimate^[n] t) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le ht₀ with rfl | ht₀'
  · simp [isingDecimate_iterate]
  · have htpos : 0 < t := ht₀'
    have hexp : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
    have htneg : -1 < t := by linarith
    have htend : Tendsto (fun n : ℕ => t ^ ((2 : ℝ) ^ n)) atTop (𝓝 0) :=
      (tendsto_rpow_atTop_of_base_lt_one t htneg ht₁).comp hexp
    have heq : (fun n => isingDecimate^[n] t) = fun n => t ^ ((2 : ℝ) ^ n) :=
      funext fun n => by rw [isingDecimate_iterate, real_pow_two_pow]
    simpa [heq] using htend

/-- Fixed points of decimation on `[0, ∞)` are exactly `0` and `1`. -/
theorem isingDecimate_fixed_points_iff {t : ℝ} (ht : 0 ≤ t) :
    isingDecimate t = t ↔ t = 0 ∨ t = 1 := by
  unfold isingDecimate
  constructor
  · intro h
    have h' : t * (t - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp h' with ht0 | ht1
    · exact Or.inl ht0
    · exact Or.inr (sub_eq_zero.mp ht1)
  · rintro (rfl | rfl) <;> simp

/-- The zero-temperature coupling `t = 1` is a decimation fixed point. -/
theorem ising_zero_temperature_fixed_point : isingDecimate 1 = 1 := by simp [isingDecimate]

/-- On `(0, 1)`, one decimation step strictly lowers the coupling (the `t = 1` fixed point is
unstable towards the disordered point). -/
theorem isingDecimate_contracts_on_unit_interval {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    isingDecimate t < t := by
  unfold isingDecimate
  nlinarith

/-- For a nonnegative coupling at finite temperature (`0 ≤ K`, `K` finite), the effective coupling
is strictly below one and flows to zero under decimation. -/
theorem isingCoupling_tendsto_zero_of_nonneg_coupling {K : ℝ} (hK : 0 ≤ K) :
    Tendsto (fun n => isingDecimate^[n] (isingCoupling K)) atTop (𝓝 0) :=
  ising_coupling_tendsto_zero (tanh_nonneg_of_nonneg hK) (tanh_lt_one K)

end IsingDecimation

/-!
## 3. Gaussian as a fixed point of block-sum rescaling
-/

section GaussianFixedPoint

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable [IsProbabilityMeasure P]

/-- Independent standard Gaussians, block-averaged with `1/√2` rescaling, form another standard
Gaussian: the fixed point of two-block coarse-graining in this normalization. -/
theorem gaussian_block_sum_fixed_point {X Y : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 1) P) (hY : HasLaw Y (gaussianReal 0 1) P)
    (hXY : IndepFun X Y P) :
    HasLaw (fun ω => (X ω + Y ω) / Real.sqrt 2) (gaussianReal 0 1) P := by
  have hsum := gaussianReal_add_gaussianReal_of_indepFun hXY hX hY
  have hadd : HasLaw (X + Y) (gaussianReal 0 2) P := ⟨by fun_prop, by
    simpa [zero_add, one_add_one_eq_two] using hsum⟩
  have hscaled := gaussianReal_div_const hadd (Real.sqrt 2)
  have hvar :
      gaussianReal (0 / Real.sqrt 2) (2 / (.mk (Real.sqrt 2 ^ 2) (sq_nonneg _))) = gaussianReal 0 1 := by
    congr 1
    · exact zero_div _
    · ext
      simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hvar] at hscaled
  exact hscaled

/-- **Central-limit attraction:** every finite-variance, square-integrable law is drawn to the
Gaussian fixed point under coarse-grained summation and `1/√n` rescaling. This is Mathlib's
central limit theorem, restated as RG attraction to `gaussianReal 0 Var[X]`. -/
theorem clt_is_attraction_to_gaussian_fixed_point {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P']
  {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0 Var[X 0; P].toNNReal) P')
    (hX : MemLp (X 0) 2 P) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    TendstoInDistribution
      (fun (n : ℕ) ω => (√n)⁻¹ * (∑ k ∈ Finset.range n, X k ω - n * P[X 0]))
      atTop Y (fun _ => P) P' :=
  tendstoInDistribution_inv_sqrt_mul_sum_sub hY hX hindep hident

end GaussianFixedPoint

/-!
## 4. Stable laws as universality classes in characteristic-function form
-/

section StableCharacteristic

open Real

/-- Characteristic-function profile `φ(t) = exp(−c|t|^α)` for `c > 0`, `0 < α ≤ 2`. -/
noncomputable def stableCharFun (c α : ℝ) (t : ℝ) : ℝ :=
  exp (-c * |t| ^ α)

lemma stableCharFun_two_block_fixed_point {c α : ℝ} (_hc : 0 < c) (hα : 0 < α)
    (t : ℝ) :
    stableCharFun c α t =
      stableCharFun c α (t / 2 ^ (1 / α)) * stableCharFun c α (t / 2 ^ (1 / α)) := by
  have hbase : (0 : ℝ) < 2 ^ (1 / α) := Real.rpow_pos_of_pos zero_lt_two _
  have hpow : ((2 : ℝ) ^ (1 / α)) ^ α = 2 := by
    rw [← Real.rpow_mul zero_le_two, show (1 / α) * α = 1 by field_simp [hα.ne'], Real.rpow_one]
  have hdiv : |t / 2 ^ (1 / α)| ^ α = |t| ^ α / 2 := by
    rw [abs_div, abs_of_nonneg hbase.le, div_rpow (abs_nonneg t) hbase.le, hpow]
  calc
    stableCharFun c α t = exp (-c * |t| ^ α) := rfl
    _ = exp (-c * (|t| ^ α / 2) + -c * (|t| ^ α / 2)) := by congr 1; ring
    _ = exp (-c * |t / 2 ^ (1 / α)| ^ α) * exp (-c * |t / 2 ^ (1 / α)| ^ α) := by
      rw [exp_add, hdiv]
    _ = stableCharFun c α (t / 2 ^ (1 / α)) * stableCharFun c α (t / 2 ^ (1 / α)) := rfl

lemma stableCharFun_gaussian {c t : ℝ} (_hc : 0 < c) :
    stableCharFun c 2 t = exp (-c * t ^ 2) := by
  unfold stableCharFun
  simp [sq_abs]

end StableCharacteristic

end Unification.RenormalizationAsCut