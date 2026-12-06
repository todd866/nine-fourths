import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Unification.Landauer
import Unification.OrderParameter
import Unification.RecordPrice
import Unification.TimeFromReversibleWhole

/-!
# The Arrow of Time from Phase-Attracting Oscillators (Kuramoto Alignment)

This module formalizes how an arrow of time emerges at the oscillator cut when oscillators attract
in phase. (Physical identification of this mathematical mechanism with specific physical or
biological oscillator systems is a CONJECTURE beyond the stated hypotheses.)

## Physical framing and presuppositions

- **The presupposition is `K > 0` (oscillators attract in phase):** for coupled phase oscillators
  `θᵢ' = ωᵢ + (K / N) ∑ⱼ sin(θⱼ - θᵢ)`, attractive coupling `K > 0` makes the coupling term
  the negative gradient of the coherence potential `U(θ) = -(K / (2 N)) ∑ᵢ ∑ⱼ cos(θⱼ - θᵢ)`
  and gives phase-space divergence `-K (N r² - 1)`. Setting `K = 0` (no attraction) makes the
  divergence vanish identically for all `θ` and removes the arrow (`zero_coupling_no_arrow`);
  setting `K < 0` (repulsion) reverses the sign (`repulsive_coupling_expands_alignment`).
- **The arrow is a property of the cut; the whole stays reversible:** on the oscillator cut,
  whenever phase coherence exceeds the incoherent scale `r² > 1 / N` (`N r² > 1`), phase-space
  volume contracts at rate `K (N r² - 1) > 0` (reaching `K (N - 1)` at full alignment `r = 1`),
  and the oscillators' Gibbs entropy falls at rate `K (N r² - 1)` nats per unit time. Because
  the joint `whole × oscillators` is globally reversible (Liouville's theorem in the continuous
  formulation; `TimeFromReversibleWhole.erased_goes_to_whole` in the discrete cut formulation),
  the whole cannot contract: the contracted entropy is exported to the unread whole at rate
  `≥ K (N r² - 1)` nats per unit time, while the whole itself remains reversible. Coupled to a
  thermal bath via `RecordPrice.FiniteRegistrarRun` (or `TimeFromReversibleWhole.cutTime` and
  `landauer_per_merge`), the bath receives heat at rate `≥ k_B T K (N r² - 1)` per unit time.

## Main results

1. **`kuramoto_divergence`:** for `N ≥ 1` oscillators,
   `∑ᵢ ∂Fᵢ/∂θᵢ = -(K / N) ∑_{i ≠ j} cos(θⱼ - θᵢ) = -K (N r² - 1)`,
   proved via Mathlib's `deriv` of `Real.sin` and the complex order-parameter identity
   `∑ᵢ ∑ⱼ cos(θⱼ - θᵢ) = N² r²`.
2. **`contraction_iff_coherent`:** for `K > 0` and `N ≥ 1`, divergence is negative iff `N r² > 1`,
   zero iff `N r² = 1`, positive iff `N r² < 1`, and equals `-K (N - 1)` at full alignment.
3. **Gradient form (`kuramoto_gradient_form`, `kuramotoPotential_min_iff_aligned`):**
   `Fᵢ(θ) - ωᵢ = -∂U/∂θᵢ` with `U(θ) = -(K / (2 N)) ∑ᵢ ∑ⱼ cos(θⱼ - θᵢ) = -(K N / 2) r²`, and
   for `K > 0`, `U` is globally minimised exactly at full phase alignment.
4. **`liouville_export` (and `liouville_export_ensemble`, `cutTime_alignment_heat_rate`,
   `liouville_export_asymptotic_rate`, `discrete_alignment_export_to_whole`):**
   stating the Liouville/Gibbs entropy rate (`dS_osc/dt = mean divergence`, in nats) and global
   reversibility of `whole × oscillators` (`0 ≤ dS_whole + dS_osc`) as explicit hypothesis fields,
   derives that the oscillators' entropy falls at rate `K (N r² - 1)`, the exported entropy to
   the unread whole is at least `K (N r² - 1)`, and with `RecordPrice` the heat rate to the
   thermal bath is at least `k_B T K (N r² - 1)` per unit time.
5. **Countermodels (`zero_coupling_no_arrow`, `splay_state_no_contraction`,
   `repulsive_coupling_expands_alignment`):**
   `K = 0` yields zero divergence for every `θ`, flat potential, and a zero-export / zero-heat
   model (no arrow); for `K > 0`, the splay state (`r = 0`, `N ≥ 2`) has positive divergence `K`
   (no contraction without coherence); for `K < 0`, alignment expands phase-space volume.
-/

namespace Unification.AlignmentArrow

open Finset Filter
open scoped BigOperators Topology

/-! ### Section 1: Kuramoto Vector Field, Complex Order Parameter, and Cosine-Sum Identity -/

section Setup

/-- The Kuramoto vector field for `N` coupled phase oscillators with coupling `K` and natural
frequencies `ω`: `Fᵢ(θ) = ωᵢ + (K / N) ∑ⱼ sin(θⱼ - θᵢ)`.

The coupling presupposition for alignment is `K > 0` (oscillators attract in phase). -/
noncomputable def kuramotoField {N : ℕ} (K : ℝ) (ω : Fin N → ℝ) (θ : Fin N → ℝ) (i : Fin N) : ℝ :=
  ω i + (K / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ j - θ i)

/-- The complex Kuramoto order parameter `Z(θ) = (1 / N) ∑ⱼ exp(i θⱼ)`. -/
noncomputable def complexOrderParam {N : ℕ} (θ : Fin N → ℝ) : ℂ :=
  ((1 : ℂ) / (N : ℂ)) * ∑ j : Fin N, Complex.exp (Complex.I * (θ j : ℂ))

/-- Squared magnitude `r² = |(1 / N) ∑ⱼ exp(i θⱼ)|²` of the Kuramoto order parameter. -/
noncomputable def orderParamSq {N : ℕ} (θ : Fin N → ℝ) : ℝ :=
  ‖complexOrderParam θ‖ ^ 2

/-- Coordinate partial derivative `∂f/∂θᵢ` evaluated at `θ`, defined via Mathlib's 1D `deriv`
along the `i`-th coordinate slice `x ↦ f (Function.update θ i x)`. -/
noncomputable def partialDeriv {N : ℕ} (f : (Fin N → ℝ) → ℝ) (i : Fin N) (θ : Fin N → ℝ) : ℝ :=
  deriv (fun x : ℝ => f (Function.update θ i x)) (θ i)

/-- Phase-space divergence `∑ᵢ ∂Fᵢ/∂θᵢ` of a vector field `F : (Fin N → ℝ) → (Fin N → ℝ)`. -/
noncomputable def vecDiv {N : ℕ} (F : (Fin N → ℝ) → Fin N → ℝ) (θ : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, partialDeriv (fun φ => F φ i) i θ

/-- The coherence potential `U(θ) = -(K / (2 N)) ∑ᵢ ∑ⱼ cos(θⱼ - θᵢ)` whose negative gradient
gives the Kuramoto coupling force `Fᵢ(θ) - ωᵢ`. -/
noncomputable def kuramotoPotential {N : ℕ} (K : ℝ) (θ : Fin N → ℝ) : ℝ :=
  -(K / (2 * (N : ℝ))) * ∑ i : Fin N, ∑ j : Fin N, Real.cos (θ j - θ i)

/-- Full phase alignment on the circle `S¹`: all complex unit phase factors `exp(i θⱼ)` coincide
(equivalently, all phases coincide modulo `2π`). -/
def FullPhaseAlignment {N : ℕ} (θ : Fin N → ℝ) : Prop :=
  ∀ i j : Fin N, Complex.exp (Complex.I * (θ i : ℂ)) = Complex.exp (Complex.I * (θ j : ℂ))

/-- The modulus of `complexOrderParam θ` equals `OrderParameter.orderParameter θ`. -/
theorem norm_complexOrderParam_eq {N : ℕ} (θ : Fin N → ℝ) :
    ‖complexOrderParam θ‖ = OrderParameter.orderParameter θ := by
  unfold complexOrderParam OrderParameter.orderParameter
  rw [one_div, inv_mul_eq_div]

/-- `orderParamSq θ` equals the square of `OrderParameter.orderParameter θ`. -/
theorem orderParamSq_eq_orderParameter_sq {N : ℕ} (θ : Fin N → ℝ) :
    orderParamSq θ = (OrderParameter.orderParameter θ) ^ 2 := by
  rw [orderParamSq, norm_complexOrderParam_eq]

/-- `orderParamSq θ` is always nonnegative. -/
theorem orderParamSq_nonneg {N : ℕ} (θ : Fin N → ℝ) : 0 ≤ orderParamSq θ :=
  sq_nonneg _

/-- For `N ≥ 1`, `orderParamSq θ ≤ 1`. -/
theorem orderParamSq_le_one {N : ℕ} (hN : 1 ≤ N) (θ : Fin N → ℝ) : orderParamSq θ ≤ 1 := by
  rw [orderParamSq_eq_orderParameter_sq]
  have hle : OrderParameter.orderParameter θ ≤ 1 :=
    OrderParameter.order_le_one (Nat.succ_le_iff.mp hN) θ
  have hnonneg : 0 ≤ OrderParameter.orderParameter θ := norm_nonneg _
  nlinarith

/-- Real and imaginary parts of the unnormalized complex phase sum `∑ⱼ exp(i θⱼ)`. -/
theorem sum_exp_re_im {N : ℕ} (θ : Fin N → ℝ) :
    (∑ j : Fin N, Complex.exp (Complex.I * (θ j : ℂ))).re = ∑ j : Fin N, Real.cos (θ j) ∧
    (∑ j : Fin N, Complex.exp (Complex.I * (θ j : ℂ))).im = ∑ j : Fin N, Real.sin (θ j) := by
  have hexp : ∀ j : Fin N,
      Complex.exp (Complex.I * (θ j : ℂ)) =
        (Real.cos (θ j) : ℂ) + (Real.sin (θ j) : ℂ) * Complex.I := by
    intro j
    rw [mul_comm, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
  constructor
  · rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hexp j]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  · rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hexp j]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]

/-- **Complex order-parameter identity (unnormalized):**
`∑ᵢ ∑ⱼ cos(θⱼ - θᵢ) = ‖∑ⱼ exp(i θⱼ)‖²`. -/
theorem sum_cos_sub_eq_norm_sq {N : ℕ} (θ : Fin N → ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, Real.cos (θ j - θ i) =
      ‖∑ j : Fin N, Complex.exp (Complex.I * (θ j : ℂ))‖ ^ 2 := by
  let Z : ℂ := ∑ j : Fin N, Complex.exp (Complex.I * (θ j : ℂ))
  have hre : Z.re = ∑ j : Fin N, Real.cos (θ j) := (sum_exp_re_im θ).1
  have him : Z.im = ∑ j : Fin N, Real.sin (θ j) := (sum_exp_re_im θ).2
  have hnorm : ‖Z‖ ^ 2 = Z.re * Z.re + Z.im * Z.im := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [show ‖∑ j : Fin N, Complex.exp (Complex.I * (θ j : ℂ))‖ ^ 2 = ‖Z‖ ^ 2 from rfl,
    hnorm, hre, him, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.cos_sub]
  ring

/-- **Complex order-parameter identity:** for `N ≥ 1`,
`∑ᵢ ∑ⱼ cos(θⱼ - θᵢ) = N² r²`. -/
theorem sum_cos_sub_eq_N_sq_mul_orderParamSq {N : ℕ} (hN : 1 ≤ N) (θ : Fin N → ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, Real.cos (θ j - θ i) = (N : ℝ) ^ 2 * orderParamSq θ := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sum_cos_sub_eq_norm_sq, orderParamSq, complexOrderParam, norm_mul, norm_div, norm_one,
    Complex.norm_natCast, mul_pow, div_pow, one_pow]
  field_simp [hNne]

/-- Separating the diagonal `j = i` terms (`cos(0) = 1`) from the double cosine sum:
`∑ᵢ ∑_{j ≠ i} cos(θⱼ - θᵢ) = (∑ᵢ ∑ⱼ cos(θⱼ - θᵢ)) - N`. -/
theorem sum_offdiag_cos_sub_eq_sub_N {N : ℕ} (θ : Fin N → ℝ) :
    ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, Real.cos (θ j - θ i) =
      (∑ i : Fin N, ∑ j : Fin N, Real.cos (θ j - θ i)) - (N : ℝ) := by
  have hsplit : ∀ i : Fin N,
      ∑ j : Fin N, Real.cos (θ j - θ i) =
        1 + ∑ j ∈ Finset.univ.erase i, Real.cos (θ j - θ i) := by
    intro i
    rw [← Finset.add_sum_erase Finset.univ (fun j => Real.cos (θ j - θ i)) (Finset.mem_univ i)]
    simp
  have hsum :
      ∑ i : Fin N, ∑ j : Fin N, Real.cos (θ j - θ i) =
        (N : ℝ) + ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, Real.cos (θ j - θ i) := by
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp
  linarith

/-- Off-diagonal cosine sum in terms of `orderParamSq`: for `N ≥ 1`,
`∑ᵢ ∑_{j ≠ i} cos(θⱼ - θᵢ) = N² r² - N`. -/
theorem sum_offdiag_cos_sub_eq {N : ℕ} (hN : 1 ≤ N) (θ : Fin N → ℝ) :
    ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, Real.cos (θ j - θ i) =
      (N : ℝ) ^ 2 * orderParamSq θ - (N : ℝ) := by
  rw [sum_offdiag_cos_sub_eq_sub_N, sum_cos_sub_eq_N_sq_mul_orderParamSq hN]

end Setup

/-! ### Section 2: Partial Derivatives and `kuramoto_divergence` -/

section Divergence

/-- Coordinate slice simplification: varying `θᵢ` to `x` eliminates the self-interaction term
`sin(x - x) = 0` and leaves `ωᵢ + (K / N) ∑_{j ≠ i} sin(θⱼ - x)`. -/
theorem kuramotoField_update_eq {N : ℕ} (K : ℝ) (ω : Fin N → ℝ) (θ : Fin N → ℝ)
    (i : Fin N) (x : ℝ) :
    kuramotoField K ω (Function.update θ i x) i =
      ω i + (K / (N : ℝ)) * ∑ j ∈ Finset.univ.erase i, Real.sin (θ j - x) := by
  unfold kuramotoField
  apply congrArg (fun s => ω i + (K / (N : ℝ)) * s)
  rw [← Finset.add_sum_erase Finset.univ
    (fun j => Real.sin (Function.update θ i x j - Function.update θ i x i)) (Finset.mem_univ i)]
  simp only [Function.update_self, sub_self, Real.sin_zero, zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

/-- Exact derivative of the `i`-th Kuramoto component `Fᵢ` with respect to `θᵢ`, computed using
Mathlib's `Real.hasDerivAt_sin`. -/
theorem hasDerivAt_kuramotoField_coord {N : ℕ} (K : ℝ) (ω : Fin N → ℝ) (θ : Fin N → ℝ)
    (i : Fin N) :
    HasDerivAt (fun x : ℝ => kuramotoField K ω (Function.update θ i x) i)
      (-(K / (N : ℝ)) * ∑ j ∈ Finset.univ.erase i, Real.cos (θ j - θ i)) (θ i) := by
  have hfun : (fun x : ℝ => kuramotoField K ω (Function.update θ i x) i) =
      fun x : ℝ => ω i + (K / (N : ℝ)) * ∑ j ∈ Finset.univ.erase i, Real.sin (θ j - x) :=
    funext fun x => kuramotoField_update_eq K ω θ i x
  rw [hfun]
  have hterm : ∀ j ∈ Finset.univ.erase i,
      HasDerivAt (fun x : ℝ => Real.sin (θ j - x)) (-Real.cos (θ j - θ i)) (θ i) := by
    intro j _
    have hinner : HasDerivAt (fun x : ℝ => θ j - x) (-1) (θ i) :=
      (hasDerivAt_id (θ i)).const_sub (θ j)
    convert hinner.sin using 1
    ring
  have hsum : HasDerivAt (fun x : ℝ => ∑ j ∈ Finset.univ.erase i, Real.sin (θ j - x))
      (∑ j ∈ Finset.univ.erase i, -Real.cos (θ j - θ i)) (θ i) :=
    HasDerivAt.fun_sum hterm
  have hfull := (hasDerivAt_const (θ i) (ω i)).add (hsum.const_mul (K / (N : ℝ)))
  convert hfull using 1
  rw [Finset.sum_neg_distrib]
  ring

/-- Partial derivative formula:
`∂Fᵢ/∂θᵢ = -(K / N) ∑_{j ≠ i} cos(θⱼ - θᵢ)`. -/
theorem partialDeriv_kuramotoField {N : ℕ} (K : ℝ) (ω : Fin N → ℝ) (θ : Fin N → ℝ) (i : Fin N) :
    partialDeriv (fun φ => kuramotoField K ω φ i) i θ =
      -(K / (N : ℝ)) * ∑ j ∈ Finset.univ.erase i, Real.cos (θ j - θ i) :=
  (hasDerivAt_kuramotoField_coord K ω θ i).deriv

/-- Off-diagonal sum form of the Kuramoto phase-space divergence:
`∑ᵢ ∂Fᵢ/∂θᵢ = -(K / N) ∑ᵢ ∑_{j ≠ i} cos(θⱼ - θᵢ)`. -/
theorem kuramoto_divergence_eq_offdiag_sum {N : ℕ} (K : ℝ) (ω : Fin N → ℝ) (θ : Fin N → ℝ) :
    vecDiv (kuramotoField K ω) θ =
      -(K / (N : ℝ)) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, Real.cos (θ j - θ i) := by
  unfold vecDiv
  simp_rw [partialDeriv_kuramotoField, ← Finset.mul_sum]

/-- Order-parameter form of the Kuramoto phase-space divergence for `N ≥ 1`:
`∑ᵢ ∂Fᵢ/∂θᵢ = -K (N r² - 1)`. -/
theorem kuramoto_divergence_eq_orderParam {N : ℕ} (hN : 1 ≤ N) (K : ℝ) (ω : Fin N → ℝ)
    (θ : Fin N → ℝ) :
    vecDiv (kuramotoField K ω) θ = -K * ((N : ℝ) * orderParamSq θ - 1) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [kuramoto_divergence_eq_offdiag_sum, sum_offdiag_cos_sub_eq hN]
  field_simp [hNne]

/-- **Theorem 1 (`kuramoto_divergence`):**
For `N ≥ 1` Kuramoto oscillators with vector field
`Fᵢ(θ) = ωᵢ + (K / N) ∑ⱼ sin(θⱼ - θᵢ)`, the phase-space divergence computed from Mathlib's
coordinate derivatives of `Real.sin` satisfies both identities:
1. `∑ᵢ ∂Fᵢ/∂θᵢ = -(K / N) ∑_{i ≠ j} cos(θⱼ - θᵢ)`,
2. `∑ᵢ ∂Fᵢ/∂θᵢ = -K (N r² - 1)`, where `r² = |(1 / N) ∑ⱼ exp(i θⱼ)|²`.

Notice that the natural frequencies `ω` drop out completely: phase-space contraction depends
solely on the attractive coupling `K` and the phase coherence `r²`. -/
theorem kuramoto_divergence {N : ℕ} (hN : 1 ≤ N) (K : ℝ) (ω : Fin N → ℝ) (θ : Fin N → ℝ) :
    vecDiv (kuramotoField K ω) θ =
      -(K / (N : ℝ)) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, Real.cos (θ j - θ i) ∧
    vecDiv (kuramotoField K ω) θ = -K * ((N : ℝ) * orderParamSq θ - 1) :=
  ⟨kuramoto_divergence_eq_offdiag_sum K ω θ, kuramoto_divergence_eq_orderParam hN K ω θ⟩

end Divergence

/-! ### Section 3: Coherence Threshold and Full Alignment (`contraction_iff_coherent`) -/

section Contraction

/-- Equal real phases imply full phase alignment on the circle `S¹`. -/
theorem fullPhaseAlignment_of_all_eq {N : ℕ} {θ : Fin N → ℝ} (hEq : ∀ i j : Fin N, θ i = θ j) :
    FullPhaseAlignment θ := by
  intro i j
  rw [hEq i j]

/-- For `N ≥ 1`, `r² = 1` iff all phases are aligned on `S¹` (`FullPhaseAlignment θ`). -/
theorem orderParamSq_eq_one_iff_aligned {N : ℕ} (hN : 1 ≤ N) (θ : Fin N → ℝ) :
    orderParamSq θ = 1 ↔ FullPhaseAlignment θ := by
  have hpos : 0 < N := Nat.succ_le_iff.mp hN
  unfold FullPhaseAlignment
  rw [orderParamSq_eq_orderParameter_sq, ← OrderParameter.order_eq_one_iff hpos θ]
  have hnonneg : 0 ≤ OrderParameter.orderParameter θ := norm_nonneg _
  constructor
  · intro hsq
    nlinarith
  · intro h1
    rw [h1, one_pow]

/-- For `N ≥ 1`, full phase alignment is equivalent to `cos(θⱼ - θᵢ) = 1` for every pair `(i, j)`. -/
theorem fullPhaseAlignment_iff_cos_eq_one {N : ℕ} (hN : 1 ≤ N) (θ : Fin N → ℝ) :
    FullPhaseAlignment θ ↔ ∀ i j : Fin N, Real.cos (θ j - θ i) = 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
  constructor
  · intro hAligned
    have hr1 : orderParamSq θ = 1 := (orderParamSq_eq_one_iff_aligned hN θ).mpr hAligned
    have hsum : ∑ i : Fin N, ∑ j : Fin N, Real.cos (θ j - θ i) = (N : ℝ) ^ 2 := by
      rw [sum_cos_sub_eq_N_sq_mul_orderParamSq hN, hr1, mul_one]
    have hdiff : ∑ i : Fin N, ∑ j : Fin N, (1 - Real.cos (θ j - θ i)) = 0 := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      rw [hsum]
      ring
    intro i j
    have houter : ∀ a ∈ (Finset.univ : Finset (Fin N)),
        ∑ b : Fin N, (1 - Real.cos (θ b - θ a)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => sub_nonneg.mpr (Real.cos_le_one _)).mp hdiff
    have hinner : ∀ b ∈ (Finset.univ : Finset (Fin N)), 1 - Real.cos (θ b - θ i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
        sub_nonneg.mpr (Real.cos_le_one _)).mp (houter i (Finset.mem_univ i))
    linarith [hinner j (Finset.mem_univ j)]
  · intro hcos
    rw [← orderParamSq_eq_one_iff_aligned hN]
    have hsum : ∑ i : Fin N, ∑ j : Fin N, Real.cos (θ j - θ i) = (N : ℝ) ^ 2 := by
      simp [hcos, sq]
    have hN2 : (N : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hNpos.ne'
    have hEq := sum_cos_sub_eq_N_sq_mul_orderParamSq hN θ
    rw [hsum] at hEq
    exact mul_left_cancel₀ hN2 (by linarith)

/-- At full alignment (`FullPhaseAlignment θ`), the Kuramoto divergence equals `-K (N - 1)`. -/
theorem divergence_at_full_alignment {N : ℕ} (hN : 1 ≤ N) (K : ℝ) (ω : Fin N → ℝ)
    {θ : Fin N → ℝ} (hAligned : FullPhaseAlignment θ) :
    vecDiv (kuramotoField K ω) θ = -K * ((N : ℝ) - 1) := by
  rw [kuramoto_divergence_eq_orderParam hN, (orderParamSq_eq_one_iff_aligned hN θ).mpr hAligned,
    mul_one]

/-- **Theorem 2 (`contraction_iff_coherent`):**
Under attractive phase coupling `K > 0` (the presupposition) and `N ≥ 1` oscillators:
1. Phase-space volume contracts (`div F < 0`) iff `N r² > 1` (coherence beats the `1/√N` noise floor),
2. Phase-space volume is instantaneously preserved (`div F = 0`) iff `N r² = 1`,
3. Phase-space volume expands (`div F > 0`) iff `N r² < 1`,
4. At full alignment (`FullPhaseAlignment θ`, in particular whenever all `θᵢ` are equal), the
   divergence equals `-K (N - 1)`. -/
theorem contraction_iff_coherent {N : ℕ} (hN : 1 ≤ N) {K : ℝ} (hK : 0 < K) (ω : Fin N → ℝ)
    (θ : Fin N → ℝ) :
    (vecDiv (kuramotoField K ω) θ < 0 ↔ 1 < (N : ℝ) * orderParamSq θ) ∧
    (vecDiv (kuramotoField K ω) θ = 0 ↔ (N : ℝ) * orderParamSq θ = 1) ∧
    (0 < vecDiv (kuramotoField K ω) θ ↔ (N : ℝ) * orderParamSq θ < 1) ∧
    (FullPhaseAlignment θ → vecDiv (kuramotoField K ω) θ = -K * ((N : ℝ) - 1)) ∧
    ((∀ i j : Fin N, θ i = θ j) → vecDiv (kuramotoField K ω) θ = -K * ((N : ℝ) - 1)) := by
  rw [kuramoto_divergence_eq_orderParam hN K ω θ]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      nlinarith
    · intro h
      nlinarith
  · constructor
    · intro h
      have hsub : (N : ℝ) * orderParamSq θ - 1 = 0 := by
        rcases mul_eq_zero.mp h with hK0 | hsub
        · linarith
        · exact hsub
      linarith
    · intro h
      rw [h, sub_self, mul_zero]
  · constructor
    · intro h
      nlinarith
    · intro h
      nlinarith
  · intro hAligned
    rw [(orderParamSq_eq_one_iff_aligned hN θ).mpr hAligned, mul_one]
  · intro hEq
    rw [(orderParamSq_eq_one_iff_aligned hN θ).mpr (fullPhaseAlignment_of_all_eq hEq), mul_one]

end Contraction

/-! ### Section 4: Gradient Form and Global Minimisation at Full Alignment -/

section GradientForm

/-- Exact formula for the coherence potential in terms of `orderParamSq`: for `N ≥ 1`,
`U(θ) = -(K N / 2) r²`. -/
theorem kuramotoPotential_eq_orderParamSq {N : ℕ} (hN : 1 ≤ N) (K : ℝ) (θ : Fin N → ℝ) :
    kuramotoPotential K θ = -(K * (N : ℝ) / 2) * orderParamSq θ := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold kuramotoPotential
  rw [sum_cos_sub_eq_N_sq_mul_orderParamSq hN]
  field_simp [hNne]

/-- Exact derivative of the coherence potential `U(θ)` along coordinate `θᵢ`, computed with
Mathlib's `Real.hasDerivAt_cos`. -/
theorem hasDerivAt_kuramotoPotential_coord {N : ℕ} (K : ℝ) (θ : Fin N → ℝ) (i : Fin N) :
    HasDerivAt (fun x : ℝ => kuramotoPotential K (Function.update θ i x))
      (-(K / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ j - θ i)) (θ i) := by
  let g : Fin N → Fin N → ℝ → ℝ :=
    fun a b x => Real.cos (Function.update θ i x b - Function.update θ i x a)
  let dg : Fin N → Fin N → ℝ :=
    fun a b =>
      if a = i ∧ b ≠ i then Real.sin (θ b - θ i)
      else if a ≠ i ∧ b = i then Real.sin (θ a - θ i)
      else 0
  have hterm : ∀ a b : Fin N, HasDerivAt (g a b) (dg a b) (θ i) := by
    intro a b
    by_cases ha : a = i <;> by_cases hb : b = i
    · have hconst : g a b = fun _ => 1 := by
        funext x; simp [g, ha, hb]
      rw [hconst]
      simpa [dg, ha, hb] using hasDerivAt_const (θ i) (1 : ℝ)
    · have hfun : g a b = fun x => Real.cos (θ b - x) := by
        funext x; simp [g, ha, Function.update_of_ne hb]
      rw [hfun]
      have hinner : HasDerivAt (fun x : ℝ => θ b - x) (-1) (θ i) :=
        (hasDerivAt_id (θ i)).const_sub (θ b)
      convert hinner.cos using 1
      simp [dg, ha, hb]
    · have hfun : g a b = fun x => Real.cos (x - θ a) := by
        funext x; simp [g, hb, Function.update_of_ne ha]
      rw [hfun]
      have hinner : HasDerivAt (fun x : ℝ => x - θ a) 1 (θ i) :=
        (hasDerivAt_id (θ i)).sub_const (θ a)
      convert hinner.cos using 1
      have hsin : -Real.sin (θ i - θ a) = Real.sin (θ a - θ i) := by
        rw [← Real.sin_neg, neg_sub]
      simp [dg, ha, hb, hsin]
    · have hconst : g a b = fun _ => Real.cos (θ b - θ a) := by
        funext x; simp [g, Function.update_of_ne ha, Function.update_of_ne hb]
      rw [hconst]
      simpa [dg, ha, hb] using hasDerivAt_const (θ i) (Real.cos (θ b - θ a))
  have hdouble :
      HasDerivAt (fun x : ℝ => ∑ a : Fin N, ∑ b : Fin N, g a b x)
        (∑ a : Fin N, ∑ b : Fin N, dg a b) (θ i) :=
    HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => hterm a b
  have hsum_dg : ∑ a : Fin N, ∑ b : Fin N, dg a b = 2 * ∑ j : Fin N, Real.sin (θ j - θ i) := by
    rw [← Finset.add_sum_erase Finset.univ (fun a => ∑ b : Fin N, dg a b) (Finset.mem_univ i)]
    have hrow : ∑ b : Fin N, dg i b = ∑ j ∈ Finset.univ.erase i, Real.sin (θ j - θ i) := by
      rw [← Finset.add_sum_erase Finset.univ (fun b => dg i b) (Finset.mem_univ i)]
      have hdiag : dg i i = 0 := by simp [dg]
      rw [hdiag, zero_add]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hbi : b ≠ i := (Finset.mem_erase.mp hb).1
      simp [dg, hbi]
    have hcol : ∑ a ∈ Finset.univ.erase i, ∑ b : Fin N, dg a b =
        ∑ a ∈ Finset.univ.erase i, Real.sin (θ a - θ i) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have hai : a ≠ i := (Finset.mem_erase.mp ha).1
      rw [← Finset.add_sum_erase Finset.univ (fun b => dg a b) (Finset.mem_univ i)]
      have hrest : ∑ b ∈ Finset.univ.erase i, dg a b = 0 := by
        refine Finset.sum_eq_zero fun b hb => ?_
        have hbi : b ≠ i := (Finset.mem_erase.mp hb).1
        simp [dg, hai, hbi]
      rw [hrest, add_zero]
      simp [dg, hai]
    have herase_eq : ∑ j ∈ Finset.univ.erase i, Real.sin (θ j - θ i) =
        ∑ j : Fin N, Real.sin (θ j - θ i) := by
      rw [← Finset.add_sum_erase Finset.univ (fun j => Real.sin (θ j - θ i)) (Finset.mem_univ i)]
      simp
    rw [hrow, hcol, herase_eq]
    ring
  have hpot := hdouble.const_mul (-(K / (2 * (N : ℝ))))
  unfold kuramotoPotential
  convert hpot using 1
  rw [hsum_dg]
  by_cases hN0 : (N : ℝ) = 0
  · simp [hN0]
  · field_simp [hN0]

/-- Partial derivative of the coherence potential:
`∂U/∂θᵢ = -(K / N) ∑ⱼ sin(θⱼ - θᵢ)`. -/
theorem partialDeriv_kuramotoPotential {N : ℕ} (K : ℝ) (θ : Fin N → ℝ) (i : Fin N) :
    partialDeriv (kuramotoPotential K) i θ = -(K / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ j - θ i) :=
  (hasDerivAt_kuramotoPotential_coord K θ i).deriv

/-- **Theorem 3a (`kuramoto_gradient_form`):**
The Kuramoto coupling term is the exact negative gradient of the coherence potential `U`:
`Fᵢ(θ) - ωᵢ = -∂U/∂θᵢ` for every oscillator `i : Fin N`, with
`U(θ) = -(K / (2 N)) ∑ᵢ ∑ⱼ cos(θⱼ - θᵢ)`.

Thus for identical frequencies (or in the co-rotating frame), phase alignment is gradient descent
on `U`. -/
theorem kuramoto_gradient_form {N : ℕ} (K : ℝ) (ω : Fin N → ℝ) (θ : Fin N → ℝ) (i : Fin N) :
    kuramotoField K ω θ i - ω i = -partialDeriv (kuramotoPotential K) i θ := by
  rw [partialDeriv_kuramotoPotential, kuramotoField]
  ring

/-- Global lower bound on the coherence potential for `K ≥ 0` and `N ≥ 1`:
`-(K N / 2) ≤ U(θ)` for all phase configurations `θ`. -/
theorem kuramotoPotential_ge {N : ℕ} (hN : 1 ≤ N) {K : ℝ} (hK : 0 ≤ K) (θ : Fin N → ℝ) :
    -(K * (N : ℝ) / 2) ≤ kuramotoPotential K θ := by
  rw [kuramotoPotential_eq_orderParamSq hN]
  have hle : orderParamSq θ ≤ 1 := orderParamSq_le_one hN θ
  have hKN : 0 ≤ K * (N : ℝ) / 2 := by positivity
  nlinarith

/-- **Theorem 3b (`kuramotoPotential_min_iff_aligned`):**
For attractive coupling `K > 0` and `N ≥ 1` oscillators, the coherence potential `U` has global
minimum value `-(K N / 2)`, achieved **exactly** at full phase alignment (`FullPhaseAlignment θ`):
1. `∀ θ, -(K N / 2) ≤ U(θ)`,
2. `U(θ) = -(K N / 2) ↔ FullPhaseAlignment θ`,
3. `(∀ φ, U(θ) ≤ U(φ)) ↔ FullPhaseAlignment θ`,
4. Any constant phase configuration `θ = fun _ => θ₀` achieves the global minimum `-(K N / 2)`. -/
theorem kuramotoPotential_min_iff_aligned {N : ℕ} (hN : 1 ≤ N) {K : ℝ} (hK : 0 < K)
    (θ : Fin N → ℝ) :
    (∀ φ : Fin N → ℝ, -(K * (N : ℝ) / 2) ≤ kuramotoPotential K φ) ∧
    (kuramotoPotential K θ = -(K * (N : ℝ) / 2) ↔ FullPhaseAlignment θ) ∧
    ((∀ φ : Fin N → ℝ, kuramotoPotential K θ ≤ kuramotoPotential K φ) ↔ FullPhaseAlignment θ) ∧
    (∀ θ₀ : ℝ, kuramotoPotential K (fun _ : Fin N => θ₀) = -(K * (N : ℝ) / 2)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
  have hKNpos : 0 < K * (N : ℝ) / 2 := by positivity
  have hge : ∀ φ : Fin N → ℝ, -(K * (N : ℝ) / 2) ≤ kuramotoPotential K φ :=
    fun φ => kuramotoPotential_ge hN hK.le φ
  have heq_iff : kuramotoPotential K θ = -(K * (N : ℝ) / 2) ↔ FullPhaseAlignment θ := by
    rw [kuramotoPotential_eq_orderParamSq hN, ← orderParamSq_eq_one_iff_aligned hN θ]
    constructor
    · intro h
      have hne : -(K * (N : ℝ) / 2) ≠ 0 := by linarith
      exact mul_left_cancel₀ hne (by linarith)
    · intro h
      rw [h, mul_one]
  have hconst : ∀ θ₀ : ℝ, kuramotoPotential K (fun _ : Fin N => θ₀) = -(K * (N : ℝ) / 2) := by
    intro θ₀
    rw [kuramotoPotential_eq_orderParamSq hN]
    have hAligned : FullPhaseAlignment (fun _ : Fin N => θ₀) :=
      fullPhaseAlignment_of_all_eq fun _ _ => rfl
    rw [(orderParamSq_eq_one_iff_aligned hN _).mpr hAligned, mul_one]
  refine ⟨hge, heq_iff, ?_, hconst⟩
  constructor
  · intro hmin
    have hle : kuramotoPotential K θ ≤ -(K * (N : ℝ) / 2) := by
      simpa [hconst 0] using hmin (fun _ => 0)
    exact heq_iff.mp (le_antisymm hle (hge θ))
  · intro hAligned φ
    rw [heq_iff.mpr hAligned]
    exact hge φ

end GradientForm

/-! ### Section 5: Liouville Entropy Export and `RecordPrice` Heat Rate (`liouville_export`) -/

section LiouvilleExport

/-- Ensemble expectation of the squared order parameter `E_p[r²]` over a finite phase-space
ensemble `p : Landauer.ProbDist ι` indexing configurations `conf : ι → (Fin N → ℝ)`. -/
noncomputable def ensembleMeanOrderParamSq {ι : Type*} [Fintype ι] {N : ℕ}
    (p : Landauer.ProbDist ι) (conf : ι → Fin N → ℝ) : ℝ :=
  ∑ a : ι, p.prob a * orderParamSq (conf a)

/-- Ensemble expectation of the Kuramoto divergence `E_p[div F]` over a finite phase-space
ensemble `p : Landauer.ProbDist ι`. -/
noncomputable def ensembleMeanDivergence {ι : Type*} [Fintype ι] {N : ℕ}
    (K : ℝ) (ω : Fin N → ℝ) (p : Landauer.ProbDist ι) (conf : ι → Fin N → ℝ) : ℝ :=
  ∑ a : ι, p.prob a * vecDiv (kuramotoField K ω) (conf a)

/-- Expectation identity for any finite ensemble `p`:
`E_p[div F] = -K (N E_p[r²] - 1)`. -/
theorem ensembleMeanDivergence_eq {ι : Type*} [Fintype ι] {N : ℕ} (hN : 1 ≤ N)
    (K : ℝ) (ω : Fin N → ℝ) (p : Landauer.ProbDist ι) (conf : ι → Fin N → ℝ) :
    ensembleMeanDivergence K ω p conf = -K * ((N : ℝ) * ensembleMeanOrderParamSq p conf - 1) := by
  unfold ensembleMeanDivergence ensembleMeanOrderParamSq
  simp_rw [kuramoto_divergence_eq_orderParam hN K ω]
  have hrewrite :
      ∑ a : ι, p.prob a * (-K * ((N : ℝ) * orderParamSq (conf a) - 1)) =
        (-K * (N : ℝ)) * (∑ a : ι, p.prob a * orderParamSq (conf a)) +
          K * (∑ a : ι, p.prob a) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [hrewrite, p.sum_eq_one]
  ring

/-- Explicit physical hypotheses for Liouville entropy export of a Kuramoto oscillator ensemble
coupled to an unread reversible whole (sharp-configuration / pointwise version).

- **`liouville_entropy_rate`:** Liouville/Gibbs entropy rate of the oscillators (in nats per unit
  time) equals the phase-space divergence `dS_osc / dt = div F`.
- **`global_reversibility`:** the joint system `whole × oscillators` is globally reversible
  (Liouville's theorem + subadditivity: the joint entropy cannot contract, so
  `0 ≤ dS_whole + dS_osc`).

Neither principle is assumed as a global postulate: every theorem takes `sys` explicitly. -/
structure LiouvilleKuramotoSystem {N : ℕ} (K : ℝ) (ω : Fin N → ℝ) (θ : Fin N → ℝ) where
  /-- Rate of change `dS_osc / dt` of the oscillators' Gibbs entropy (nats per unit time). -/
  dS_osc : ℝ
  /-- Rate of change `dS_whole / dt` of the unread whole's entropy (nats per unit time). -/
  dS_whole : ℝ
  /-- Explicit Liouville/Gibbs entropy-rate hypothesis: `dS_osc / dt = div F(θ)` (in nats). -/
  liouville_entropy_rate : dS_osc = vecDiv (kuramotoField K ω) θ
  /-- Explicit global reversibility of `whole × oscillators`: the reversible whole + oscillators
  cannot lose total entropy, so `0 ≤ dS_whole + dS_osc`. -/
  global_reversibility : 0 ≤ dS_whole + dS_osc

/-- Explicit physical hypotheses for Liouville entropy export of a finite statistical ensemble
`p : Landauer.ProbDist ι` of Kuramoto oscillator configurations `conf : ι → Fin N → ℝ` coupled
to an unread reversible whole. -/
structure LiouvilleEnsembleSystem {ι : Type*} [Fintype ι] {N : ℕ}
    (K : ℝ) (ω : Fin N → ℝ) (p : Landauer.ProbDist ι) (conf : ι → Fin N → ℝ) where
  /-- Rate of change `dS_osc / dt` of the ensemble's Gibbs entropy (nats per unit time). -/
  dS_osc : ℝ
  /-- Rate of change `dS_whole / dt` of the unread whole's entropy (nats per unit time). -/
  dS_whole : ℝ
  /-- Explicit Liouville/Gibbs entropy-rate hypothesis: `dS_osc / dt = E_p[div F]` (in nats). -/
  liouville_entropy_rate : dS_osc = ensembleMeanDivergence K ω p conf
  /-- Explicit global reversibility of `whole × oscillators`: `0 ≤ dS_whole + dS_osc`. -/
  global_reversibility : 0 ≤ dS_whole + dS_osc

/-- Explicit `RecordPrice` bridge connecting the entropy contraction rate `-dS_osc` (in nats per
unit time) over duration `dt > 0` to a `RecordPrice.FiniteRegistrarRun` coupled to `bath`.

Its single bridge field states that the entropy contracted out of the oscillators over duration
`dt` (`(-dS_osc) * dt` nats) is paid as erased Shannon entropy in the finite registrar coupled to
`bath`. -/
structure KuramotoRegistrarExport {N : ℕ} {K : ℝ} {ω : Fin N → ℝ} {θ : Fin N → ℝ}
    (sys : LiouvilleKuramotoSystem K ω θ)
    (Cell : Type*) [DecidableEq Cell] [Fintype Cell]
    (bath : Landauer.ThermalBath) where
  /-- Positive duration `dt > 0` of the observation window. -/
  dt : ℝ
  /-- Positivity of `dt`. -/
  hdt : 0 < dt
  /-- Finite-memory registrar run coupled to `bath` executing the erasure/export over `dt`. -/
  run : RecordPrice.FiniteRegistrarRun Cell bath
  /-- Explicit thermodynamic bridge: the oscillators' Gibbs entropy drop `(-dS_osc) * dt` (nats)
  is at most the registrar's erased Shannon entropy `run.erasedEntropy` (nats). -/
  contraction_le_erasedEntropy : (-sys.dS_osc) * dt ≤ run.erasedEntropy

/-- Ensemble version of `KuramotoRegistrarExport`. -/
structure EnsembleRegistrarExport {ι : Type*} [Fintype ι] {N : ℕ}
    {K : ℝ} {ω : Fin N → ℝ} {p : Landauer.ProbDist ι} {conf : ι → Fin N → ℝ}
    (sys : LiouvilleEnsembleSystem K ω p conf)
    (Cell : Type*) [DecidableEq Cell] [Fintype Cell]
    (bath : Landauer.ThermalBath) where
  /-- Positive duration `dt > 0` of the observation window. -/
  dt : ℝ
  /-- Positivity of `dt`. -/
  hdt : 0 < dt
  /-- Finite-memory registrar run coupled to `bath`. -/
  run : RecordPrice.FiniteRegistrarRun Cell bath
  /-- Explicit thermodynamic bridge: the ensemble's Gibbs entropy drop `(-dS_osc) * dt` (nats)
  is at most the registrar's erased Shannon entropy `run.erasedEntropy` (nats). -/
  contraction_le_erasedEntropy : (-sys.dS_osc) * dt ≤ run.erasedEntropy

/-- **Theorem 4 (`liouville_export`):**
Under the explicit Liouville/Gibbs entropy-rate hypothesis (`dS_osc = div F`, in nats), global
reversibility of `whole × oscillators` (`0 ≤ dS_whole + dS_osc`), and the `RecordPrice`
registrar bridge `reg`:
1. The oscillators' Gibbs entropy falls at rate `K (N r² - 1)` nats per unit time:
   `sys.dS_osc = -K (N r² - 1)` and `-sys.dS_osc = K (N r² - 1)`.
2. The entropy exported to the unread whole is at least `K (N r² - 1)` nats per unit time:
   `K (N r² - 1) ≤ sys.dS_whole`.
3. By `RecordPrice.FiniteRegistrarRun.resetHeat_ge_erasedEntropy` and
   `RecordPrice.FiniteRegistrarRun.totalHeat_ge_erasedBits`, the heat rate to the thermal bath is
   at least `k_B T K (N r² - 1)` per unit time:
   `bath.kT * (K * (N * r² - 1)) ≤ reg.run.resetHeat / reg.dt` and
   `bath.kT * (K * (N * r² - 1)) ≤ reg.run.totalHeat / reg.dt`.

The arrow belongs to the oscillator cut; the whole remains globally reversible. -/
theorem liouville_export {N : ℕ} (hN : 1 ≤ N)
    {K : ℝ} {ω : Fin N → ℝ} {θ : Fin N → ℝ}
    (sys : LiouvilleKuramotoSystem K ω θ)
    {Cell : Type*} [DecidableEq Cell] [Fintype Cell]
    {bath : Landauer.ThermalBath}
    (reg : KuramotoRegistrarExport sys Cell bath) :
    sys.dS_osc = -(K * ((N : ℝ) * orderParamSq θ - 1)) ∧
    -sys.dS_osc = K * ((N : ℝ) * orderParamSq θ - 1) ∧
    K * ((N : ℝ) * orderParamSq θ - 1) ≤ sys.dS_whole ∧
    bath.kT * (K * ((N : ℝ) * orderParamSq θ - 1)) ≤ reg.run.resetHeat / reg.dt ∧
    bath.kT * (K * ((N : ℝ) * orderParamSq θ - 1)) ≤ reg.run.totalHeat / reg.dt := by
  have hdS : sys.dS_osc = -(K * ((N : ℝ) * orderParamSq θ - 1)) := by
    rw [sys.liouville_entropy_rate, kuramoto_divergence_eq_orderParam hN]
    ring
  have hfall : -sys.dS_osc = K * ((N : ℝ) * orderParamSq θ - 1) := by
    linarith
  have hexport : K * ((N : ℝ) * orderParamSq θ - 1) ≤ sys.dS_whole := by
    linarith [sys.global_reversibility, hdS]
  have hdtPos : 0 < reg.dt := reg.hdt
  have herase : K * ((N : ℝ) * orderParamSq θ - 1) * reg.dt ≤ reg.run.erasedEntropy := by
    simpa [hfall] using reg.contraction_le_erasedEntropy
  have hreset_win : bath.kT * (K * ((N : ℝ) * orderParamSq θ - 1) * reg.dt) ≤ reg.run.resetHeat :=
    (mul_le_mul_of_nonneg_left herase bath.kT_pos.le).trans reg.run.resetHeat_ge_erasedEntropy
  have hreset_rate : bath.kT * (K * ((N : ℝ) * orderParamSq θ - 1)) ≤ reg.run.resetHeat / reg.dt := by
    rw [le_div_iff₀ hdtPos]
    linarith
  have htotal_win : bath.kT * (K * ((N : ℝ) * orderParamSq θ - 1) * reg.dt) ≤ reg.run.totalHeat := by
    have hlogNe : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have htot := reg.run.totalHeat_ge_erasedBits
    have hrew : reg.run.erasedBits * (bath.kT * Real.log 2) = bath.kT * reg.run.erasedEntropy := by
      unfold RecordPrice.FiniteRegistrarRun.erasedBits
      field_simp [hlogNe]
    rw [hrew] at htot
    exact (mul_le_mul_of_nonneg_left herase bath.kT_pos.le).trans htot
  have htotal_rate : bath.kT * (K * ((N : ℝ) * orderParamSq θ - 1)) ≤ reg.run.totalHeat / reg.dt := by
    rw [le_div_iff₀ hdtPos]
    linarith
  exact ⟨hdS, hfall, hexport, hreset_rate, htotal_rate⟩

/-- **Ensemble version of `liouville_export`:**
For any finite phase-space ensemble `p : Landauer.ProbDist ι` over configurations
`conf : ι → Fin N → ℝ`, with mean squared order parameter `r̄² = E_p[r²]`, the ensemble's Gibbs
entropy falls at rate `K (N r̄² - 1)`, the unread whole gains at least `K (N r̄² - 1)` nats per
unit time, and the bath receives heat at rate `≥ k_B T K (N r̄² - 1)` per unit time. -/
theorem liouville_export_ensemble {ι : Type*} [Fintype ι] {N : ℕ} (hN : 1 ≤ N)
    {K : ℝ} {ω : Fin N → ℝ} {p : Landauer.ProbDist ι} {conf : ι → Fin N → ℝ}
    (sys : LiouvilleEnsembleSystem K ω p conf)
    {Cell : Type*} [DecidableEq Cell] [Fintype Cell]
    {bath : Landauer.ThermalBath}
    (reg : EnsembleRegistrarExport sys Cell bath) :
    sys.dS_osc = -(K * ((N : ℝ) * ensembleMeanOrderParamSq p conf - 1)) ∧
    -sys.dS_osc = K * ((N : ℝ) * ensembleMeanOrderParamSq p conf - 1) ∧
    K * ((N : ℝ) * ensembleMeanOrderParamSq p conf - 1) ≤ sys.dS_whole ∧
    bath.kT * (K * ((N : ℝ) * ensembleMeanOrderParamSq p conf - 1)) ≤
      reg.run.resetHeat / reg.dt ∧
    bath.kT * (K * ((N : ℝ) * ensembleMeanOrderParamSq p conf - 1)) ≤
      reg.run.totalHeat / reg.dt := by
  have hdS : sys.dS_osc = -(K * ((N : ℝ) * ensembleMeanOrderParamSq p conf - 1)) := by
    rw [sys.liouville_entropy_rate, ensembleMeanDivergence_eq hN]
    ring
  have hfall : -sys.dS_osc = K * ((N : ℝ) * ensembleMeanOrderParamSq p conf - 1) := by
    linarith
  have hexport : K * ((N : ℝ) * ensembleMeanOrderParamSq p conf - 1) ≤ sys.dS_whole := by
    linarith [sys.global_reversibility, hdS]
  have hdtPos : 0 < reg.dt := reg.hdt
  have herase : K * ((N : ℝ) * ensembleMeanOrderParamSq p conf - 1) * reg.dt ≤
      reg.run.erasedEntropy := by
    simpa [hfall] using reg.contraction_le_erasedEntropy
  have hreset_win :
      bath.kT * (K * ((N : ℝ) * ensembleMeanOrderParamSq p conf - 1) * reg.dt) ≤
        reg.run.resetHeat :=
    (mul_le_mul_of_nonneg_left herase bath.kT_pos.le).trans reg.run.resetHeat_ge_erasedEntropy
  have hreset_rate :
      bath.kT * (K * ((N : ℝ) * ensembleMeanOrderParamSq p conf - 1)) ≤
        reg.run.resetHeat / reg.dt := by
    rw [le_div_iff₀ hdtPos]
    linarith
  have htotal_rate :
      bath.kT * (K * ((N : ℝ) * ensembleMeanOrderParamSq p conf - 1)) ≤
        reg.run.totalHeat / reg.dt := by
    rw [le_div_iff₀ hdtPos]
    unfold RecordPrice.FiniteRegistrarRun.totalHeat
    linarith [reg.run.writeHeat_nonneg]
  exact ⟨hdS, hfall, hexport, hreset_rate, htotal_rate⟩

/-- **Long-run `RecordPrice.record_rate_heat` companion:**
If a family of finite-memory registrar runs on capacity `C = Fintype.card Cell` under
`UniformCellReset` writes/resets at bit rate `r_bits = K (N r² - 1) / ln 2` (matching the
Kuramoto contraction rate in bits per unit time), then as `t → +∞`, the realized heat rate
`(runs t).totalHeat / t` eventually exceeds `k_B T K (N r² - 1) - ε` for every `ε > 0`. -/
theorem liouville_export_asymptotic_rate {N : ℕ} (hN : 1 ≤ N)
    {Cell : Type*} [DecidableEq Cell] [Fintype Cell] {C : ℕ} (hC : Fintype.card Cell = C)
    {bath : Landauer.ThermalBath}
    (K : ℝ) (ω : Fin N → ℝ) (θ : Fin N → ℝ)
    (runs : ℝ → RecordPrice.FiniteRegistrarRun Cell bath)
    (hRate : ∀ t : ℝ, 0 < t →
      ((-vecDiv (kuramotoField K ω) θ) / Real.log 2) * t ≤
        (SteadyRegistrar.writes (runs t).ops : ℝ))
    (hUniform : ∀ t : ℝ, 0 < t → (runs t).UniformCellReset) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop,
      bath.kT * (K * ((N : ℝ) * orderParamSq θ - 1)) - ε < (runs t).totalHeat / t := by
  have hlogNe : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hrateEq :
      ((-vecDiv (kuramotoField K ω) θ) / Real.log 2) * (bath.kT * Real.log 2) =
        bath.kT * (K * ((N : ℝ) * orderParamSq θ - 1)) := by
    rw [kuramoto_divergence_eq_orderParam hN]
    field_simp [hlogNe]
  have hrr := RecordPrice.record_rate_heat hC ((-vecDiv (kuramotoField K ω) θ) / Real.log 2)
    runs hRate hUniform
  intro ε hε
  simpa [hrateEq] using hrr.2.2 ε hε

/-- **Discrete cut-export companion (`TimeFromReversibleWhole.erased_goes_to_whole`):**
When the globally reversible joint dynamics `F : (Omega × M) ≃ (Omega × M)` on `whole × cut`
merges two distinct oscillator-cut states `m₁ ≠ m₂`, the erased distinction is exported to the
unread whole (`(F (w₁, m₁)).1 ≠ (F (w₂, m₂)).1`), while every iterate `W.T^[t]` of the
reversible whole `W : ReversibleWhole Omega` remains two-sided invertible. -/
theorem discrete_alignment_export_to_whole {Omega M : Type*}
    (W : TimeFromReversibleWhole.ReversibleWhole Omega)
    (F : (Omega × M) ≃ (Omega × M))
    {w₁ w₂ : Omega} {m₁ m₂ : M}
    (hm : m₁ ≠ m₂)
    (hMerge : (F (w₁, m₁)).2 = (F (w₂, m₂)).2) :
    (F (w₁, m₁)).1 ≠ (F (w₂, m₂)).1 ∧
    (∀ t : ℕ,
      Function.LeftInverse (W.T.symm^[t]) (W.T^[t]) ∧
      Function.RightInverse (W.T.symm^[t]) (W.T^[t])) :=
  ⟨TimeFromReversibleWhole.erased_goes_to_whole F hm hMerge,
    TimeFromReversibleWhole.whole_has_two_sided_inverse W⟩

/-- **Cut-time companion (`TimeFromReversibleWhole.cutTime` + `landauer_per_merge`):**
If a finite cut `C` of a reversible whole `W` with `CutThermodynamicBridge W C Cell bath`
records at least `(-div F) * dt / ln 2` merged bits by step `t` (`dt > 0`) in its emergent
clock `cutTime W C t`, then `TimeFromReversibleWhole.landauer_per_merge` delivers the same
`k_B T K (N r² - 1)` per-unit-time bath heat floor. -/
theorem cutTime_alignment_heat_rate {N : ℕ} (hN : 1 ≤ N)
    {Omega O M Cell : Type*} [Fintype M] [DecidableEq Cell] [Fintype Cell]
    {bath : Landauer.ThermalBath}
    (W : TimeFromReversibleWhole.ReversibleWhole Omega)
    (C : TimeFromReversibleWhole.FiniteCut Omega O M)
    (bridge : TimeFromReversibleWhole.CutThermodynamicBridge W C Cell bath)
    (K : ℝ) (ω : Fin N → ℝ) (θ : Fin N → ℝ)
    {t : ℕ} {dt : ℝ} (hdt : 0 < dt)
    (hCut : (-vecDiv (kuramotoField K ω) θ) * dt / Real.log 2 ≤
      TimeFromReversibleWhole.cutTime W C t) :
    bath.kT * (K * ((N : ℝ) * orderParamSq θ - 1)) ≤ (bridge.run t).resetHeat / dt ∧
    bath.kT * (K * ((N : ℝ) * orderParamSq θ - 1)) ≤ (bridge.run t).totalHeat / dt := by
  have hlogPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogNe : Real.log 2 ≠ 0 := hlogPos.ne'
  have hlandPos : 0 ≤ bath.kT * Real.log 2 := (mul_pos bath.kT_pos hlogPos).le
  have hlm := TimeFromReversibleWhole.landauer_per_merge W C bridge t
  have hEq :
      bath.kT * Real.log 2 * ((-vecDiv (kuramotoField K ω) θ) * dt / Real.log 2) =
        bath.kT * (K * ((N : ℝ) * orderParamSq θ - 1)) * dt := by
    rw [kuramoto_divergence_eq_orderParam hN]
    field_simp [hlogNe]
  have hreset :
      bath.kT * (K * ((N : ℝ) * orderParamSq θ - 1)) * dt ≤ (bridge.run t).resetHeat := by
    rw [← hEq]
    exact (mul_le_mul_of_nonneg_left hCut hlandPos).trans hlm.1
  have htotal :
      bath.kT * (K * ((N : ℝ) * orderParamSq θ - 1)) * dt ≤ (bridge.run t).totalHeat := by
    rw [← hEq]
    exact (mul_le_mul_of_nonneg_left hCut hlandPos).trans hlm.2.1
  exact ⟨(le_div_iff₀ hdt).mpr hreset, (le_div_iff₀ hdt).mpr htotal⟩

end LiouvilleExport

/-! ### Section 6: Countermodels (`K = 0`, Incoherent Splay State, and Repulsive `K < 0`) -/

section Countermodels

/-- **Theorem 5 (`zero_coupling_no_arrow` — countermodel for dropping `K > 0`):**
With zero attraction (`K = 0`), for every `N ≥ 1`, every frequency vector `ω`, and every phase
configuration `θ` (including full alignment):
1. The vector field reduces to uncoupled free rotation `F(θ) = ω`,
2. The phase-space divergence vanishes identically: `div F(θ) = 0`,
3. The coherence potential is identically flat: `U(θ) = 0`,
4. For any thermal bath `bath` and any window `dt > 0`, there exist a valid
   `LiouvilleKuramotoSystem 0 ω θ` and `KuramotoRegistrarExport` on `Bool` realizing zero
   oscillator entropy change (`dS_osc = 0`), zero entropy export (`dS_whole = 0`), and zero
   dissipated heat (`resetHeat = 0`, `totalHeat = 0`): no arrow of time. -/
theorem zero_coupling_no_arrow {N : ℕ} (hN : 1 ≤ N) (ω : Fin N → ℝ) (θ : Fin N → ℝ)
    (bath : Landauer.ThermalBath) {dt : ℝ} (hdt : 0 < dt) :
    kuramotoField 0 ω θ = ω ∧
    vecDiv (kuramotoField 0 ω) θ = 0 ∧
    kuramotoPotential 0 θ = 0 ∧
    ∃ (sys : LiouvilleKuramotoSystem 0 ω θ) (reg : KuramotoRegistrarExport sys Bool bath),
      sys.dS_osc = 0 ∧
      sys.dS_whole = 0 ∧
      reg.dt = dt ∧
      reg.run.resetHeat = 0 ∧
      reg.run.totalHeat = 0 := by
  have hfield : kuramotoField 0 ω θ = ω := by
    funext i
    simp [kuramotoField]
  have hdiv : vecDiv (kuramotoField 0 ω) θ = 0 := by
    rw [kuramoto_divergence_eq_orderParam hN]
    ring
  have hpot : kuramotoPotential 0 θ = 0 := by
    simp [kuramotoPotential]
  let sys : LiouvilleKuramotoSystem 0 ω θ :=
    { dS_osc := 0
      dS_whole := 0
      liouville_entropy_rate := hdiv.symm
      global_reversibility := by norm_num }
  have h0le : (0 : ℕ) ≤ Fintype.card Bool := Nat.zero_le _
  let run0 : RecordPrice.FiniteRegistrarRun Bool bath :=
    RecordPrice.zeroHeatFiniteRun bath h0le
  have hspec := RecordPrice.zeroHeatFiniteRun_spec (Cell := Bool) bath h0le
  have herase0 : run0.erasedEntropy = 0 := by
    have hbits := (run0.erasedBits_eq_resets_of_uniform hspec.2.2.1).1
    rw [hspec.2.1] at hbits
    simpa using hbits
  have hreset0 : run0.resetHeat = 0 := by
    have htot0 : run0.totalHeat = 0 := hspec.2.2.2
    have hwNonneg : 0 ≤ run0.writeHeat := run0.writeHeat_nonneg
    have hrNonneg : 0 ≤ run0.resetHeat := by
      have hge := run0.resetHeat_ge_erasedEntropy
      rw [herase0, mul_zero] at hge
      exact hge
    unfold RecordPrice.FiniteRegistrarRun.totalHeat at htot0
    linarith
  let reg : KuramotoRegistrarExport sys Bool bath :=
    { dt := dt
      hdt := hdt
      run := run0
      contraction_le_erasedEntropy := by
        change (-0) * dt ≤ run0.erasedEntropy
        rw [herase0]
        norm_num }
  exact ⟨hfield, hdiv, hpot, sys, reg, rfl, rfl, rfl, hreset0, hspec.2.2.2⟩

/-- **Boundary countermodel (incoherence):** even with attractive coupling `K > 0`, for `N ≥ 2`
oscillators in the equally spaced splay configuration `θⱼ = 2π j / N`, the order parameter
vanishes (`r² = 0`) and the divergence is strictly positive (`div F = K > 0`): phase-space
volume locally expands rather than contracts. Coherence `N r² > 1` is required for contraction. -/
theorem splay_state_no_contraction {N : ℕ} (hN : 2 ≤ N) {K : ℝ} (hK : 0 < K) (ω : Fin N → ℝ) :
    let θ : Fin N → ℝ := fun j => 2 * Real.pi * (j.val : ℝ) / (N : ℝ)
    orderParamSq θ = 0 ∧
    vecDiv (kuramotoField K ω) θ = K ∧
    0 < vecDiv (kuramotoField K ω) θ := by
  intro θ
  have hr0 : orderParamSq θ = 0 := by
    rw [orderParamSq_eq_orderParameter_sq, OrderParameter.order_zero_splay hN, zero_pow two_ne_zero]
  have hdiv : vecDiv (kuramotoField K ω) θ = K := by
    rw [kuramoto_divergence_eq_orderParam (by omega), hr0]
    ring
  exact ⟨hr0, hdiv, by rw [hdiv]; exact hK⟩

/-- **Boundary countermodel (repulsive coupling `K < 0`):** reversing the presupposition `K > 0`
to repulsive coupling `K < 0` for `N ≥ 2` oscillators reverses the sign at full alignment:
phase-space volume expands (`div F = -K (N - 1) > 0`) and full alignment maximises rather than
minimises the potential `U`. -/
theorem repulsive_coupling_expands_alignment {N : ℕ} (hN : 2 ≤ N) {K : ℝ} (hK : K < 0)
    (ω : Fin N → ℝ) {θ : Fin N → ℝ} (hAligned : FullPhaseAlignment θ) :
    0 < vecDiv (kuramotoField K ω) θ ∧
    ∀ φ : Fin N → ℝ, kuramotoPotential K φ ≤ kuramotoPotential K θ := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hdivPos : 0 < vecDiv (kuramotoField K ω) θ := by
    rw [divergence_at_full_alignment (by omega) K ω hAligned]
    nlinarith
  refine ⟨hdivPos, fun φ => ?_⟩
  rw [kuramotoPotential_eq_orderParamSq (by omega), kuramotoPotential_eq_orderParamSq (by omega),
    (orderParamSq_eq_one_iff_aligned (by omega) θ).mpr hAligned, mul_one]
  have hle : orderParamSq φ ≤ 1 := orderParamSq_le_one (by omega) φ
  have hKNneg : K * (N : ℝ) / 2 < 0 := by nlinarith
  nlinarith

end Countermodels

end Unification.AlignmentArrow

-- Audit coverage for every theorem in Unification.AlignmentArrow
#print axioms Unification.AlignmentArrow.norm_complexOrderParam_eq
#print axioms Unification.AlignmentArrow.orderParamSq_eq_orderParameter_sq
#print axioms Unification.AlignmentArrow.orderParamSq_nonneg
#print axioms Unification.AlignmentArrow.orderParamSq_le_one
#print axioms Unification.AlignmentArrow.sum_exp_re_im
#print axioms Unification.AlignmentArrow.sum_cos_sub_eq_norm_sq
#print axioms Unification.AlignmentArrow.sum_cos_sub_eq_N_sq_mul_orderParamSq
#print axioms Unification.AlignmentArrow.sum_offdiag_cos_sub_eq_sub_N
#print axioms Unification.AlignmentArrow.sum_offdiag_cos_sub_eq
#print axioms Unification.AlignmentArrow.kuramotoField_update_eq
#print axioms Unification.AlignmentArrow.hasDerivAt_kuramotoField_coord
#print axioms Unification.AlignmentArrow.partialDeriv_kuramotoField
#print axioms Unification.AlignmentArrow.kuramoto_divergence_eq_offdiag_sum
#print axioms Unification.AlignmentArrow.kuramoto_divergence_eq_orderParam
#print axioms Unification.AlignmentArrow.kuramoto_divergence
#print axioms Unification.AlignmentArrow.fullPhaseAlignment_of_all_eq
#print axioms Unification.AlignmentArrow.orderParamSq_eq_one_iff_aligned
#print axioms Unification.AlignmentArrow.fullPhaseAlignment_iff_cos_eq_one
#print axioms Unification.AlignmentArrow.divergence_at_full_alignment
#print axioms Unification.AlignmentArrow.contraction_iff_coherent
#print axioms Unification.AlignmentArrow.kuramotoPotential_eq_orderParamSq
#print axioms Unification.AlignmentArrow.hasDerivAt_kuramotoPotential_coord
#print axioms Unification.AlignmentArrow.partialDeriv_kuramotoPotential
#print axioms Unification.AlignmentArrow.kuramoto_gradient_form
#print axioms Unification.AlignmentArrow.kuramotoPotential_ge
#print axioms Unification.AlignmentArrow.kuramotoPotential_min_iff_aligned
#print axioms Unification.AlignmentArrow.ensembleMeanDivergence_eq
#print axioms Unification.AlignmentArrow.liouville_export
#print axioms Unification.AlignmentArrow.liouville_export_ensemble
#print axioms Unification.AlignmentArrow.liouville_export_asymptotic_rate
#print axioms Unification.AlignmentArrow.discrete_alignment_export_to_whole
#print axioms Unification.AlignmentArrow.cutTime_alignment_heat_rate
#print axioms Unification.AlignmentArrow.zero_coupling_no_arrow
#print axioms Unification.AlignmentArrow.splay_state_no_contraction
#print axioms Unification.AlignmentArrow.repulsive_coupling_expands_alignment
