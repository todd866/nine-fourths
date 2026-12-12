import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Z/N area law (N ≥ 2)

For a rectangle of area A along distinct coordinate axes inside an equal-sided
open d-box, the Wilson loop for the fundamental character obeys
`|⟨W⟩| ≤ (16 d β)^A` if `0 ≤ 16 d β < 1`.

The constant is independent of N and the box size. Let t be the largest
normalized nonconstant Fourier coefficient in absolute value. For
`0 ≤ β ≤ 1/2` and `32 d t < 1`, we also have `|⟨W⟩| ≤ (32 d t)^A`.
If β is positive as well, then `τ = -log (32 d t) > 0` and
`|⟨W⟩| ≤ exp (-τ A)`. For positive area and a nonzero loop average,
this gives a lower bound of τ on the finite-loop string tension `-log |⟨W⟩| / A`.

Fourier inversion gives the exact surface sum. A separate test field for each
projected square gives a lower bound of A on the support size of every spanning
chain, even with cancellation modulo N. For counting,
expand only at a link with nonzero boundary. Each step has bounded local branching.
Keeping the untouched plaquettes in the partition function accounts for disconnected
closed surfaces without a volume factor.

This is a finite-lattice strong-coupling result. It gives no continuum limit,
mass gap or weak-coupling estimate.
-/

noncomputable section

namespace Unification.StrongCouplingAreaLaw

open Finset ZMod AddChar

variable {N : ℕ} [NeZero N]

/-- Boltzmann weight of one plaquette, with the fundamental character. -/
def weight (β : ℝ) (x : ZMod N) : ℝ := Real.exp (β * (stdAddChar x).re)

/-- Counting-measure Fourier transform divided by the group order. -/
def coeff (β : ℝ) (r : ZMod N) : ℂ :=
  (N : ℂ)⁻¹ * dft (fun x : ZMod N => (weight β x : ℂ)) r

theorem character_expansion (β : ℝ) (x : ZMod N) :
    (weight β x : ℂ) = ∑ r : ZMod N, coeff β r * stdAddChar (r * x) := by
  have h := congrFun (dft.symm_apply_apply (fun y : ZMod N => (weight β y : ℂ))) x
  rw [invDFT_apply, smul_eq_mul, mul_sum] at h
  rw [← h]
  exact sum_congr rfl fun r _ => by rw [smul_eq_mul, coeff]; ring

lemma char_norm (x : ZMod N) : ‖stdAddChar x‖ = 1 := Circle.norm_coe _

lemma coeff_zero (β : ℝ) :
    coeff β (0 : ZMod N) = ((N : ℂ)⁻¹ * ∑ x : ZMod N, (weight β x : ℂ)) := by
  simp [coeff, dft_apply, map_zero_eq_one]

lemma coeff_zero_ne (β : ℝ) : coeff β (0 : ZMod N) ≠ 0 := by
  rw [coeff_zero, ← Complex.ofReal_sum]
  have hp : 0 < ∑ x : ZMod N, weight β x :=
    sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  exact mul_ne_zero (inv_ne_zero (by exact_mod_cast NeZero.ne N))
    (Complex.ofReal_ne_zero.mpr hp.ne')

/-- Largest absolute nonconstant coefficient relative to the constant term.
The extra value zero makes the definition total for the trivial group. -/
def activity (N : ℕ) [NeZero N] (β : ℝ) : ℝ :=
  univ.sup' univ_nonempty fun r : ZMod N =>
    if r = 0 then 0 else ‖coeff β r‖ / ‖coeff β (0 : ZMod N)‖

theorem activity_nonneg (N : ℕ) [NeZero N] (β : ℝ) : 0 ≤ activity N β := by
  unfold activity
  exact le_sup'_of_le _ (mem_univ (0 : ZMod N)) (by simp)

lemma coeff_le (β : ℝ) {r : ZMod N} (hr : r ≠ 0) :
    ‖coeff β r‖ ≤ activity N β * ‖coeff β (0 : ZMod N)‖ := by
  rw [← div_le_iff₀ (norm_pos_iff.mpr (coeff_zero_ne β))]
  exact le_sup'_of_le _ (mem_univ r) (by simp [hr])

section Modes

open scoped ComplexOrder

/-- Fourier coefficient of the nth power of the real part of the character. -/
def moment (n : ℕ) (r : ZMod N) : ℂ :=
  (N : ℂ)⁻¹ * ∑ x : ZMod N, stdAddChar (-(x*r)) * ((stdAddChar x).re : ℂ)^n

lemma moment_zero (r : ZMod N) : moment 0 r = if r = 0 then 1 else 0 := by
  split_ifs with hr
  · simp [moment, hr, map_zero_eq_one, ZMod.card, NeZero.ne N]
  · have h : ∑ x : ZMod N, stdAddChar (-(x * r)) = 0 := by
      simp_rw [mul_comm _ r, ← neg_mul]
      exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar N (neg_ne_zero.mpr hr))
    simp [moment, h]

/-- Multiplication by the real part averages the two adjacent frequencies. -/
lemma moment_succ (n : ℕ) (r : ZMod N) :
    moment (n+1) r = (moment n (r-1) + moment n (r+1)) * ((1/2 : ℝ) : ℂ) := by
  unfold moment
  rw [← mul_add, mul_assoc, ← sum_add_distrib, sum_mul]
  apply congrArg ((N : ℂ)⁻¹ * ·)
  apply sum_congr rfl
  intro x _
  have h : stdAddChar x + stdAddChar (-x) = 2 * ((stdAddChar x).re : ℂ) := by
    rw [map_neg_eq_inv, stdAddChar_apply, ← Circle.coe_inv, Circle.coe_inv_eq_conj,
      Complex.add_conj]
    push_cast
    rfl
  rw [show -(x*(r-1)) = -(x*r) + x by ring,
    show -(x*(r+1)) = -(x*r) + -x by ring, map_add_eq_mul, map_add_eq_mul]
  push_cast
  linear_combination -(stdAddChar (-(x*r)) * ((stdAddChar x).re : ℂ)^n / 2) * h

lemma moment_nonneg (n : ℕ) (r : ZMod N) : 0 ≤ moment n r := by
  induction n generalizing r with
  | zero => rw [moment_zero]; split <;> simp
  | succ n ih =>
    rw [moment_succ]
    exact mul_nonneg (add_nonneg (ih _) (ih _)) (Complex.zero_le_real.mpr (by norm_num))

lemma coeff_series (β : ℝ) (r : ZMod N) :
    HasSum (fun n : ℕ => ((β^n / n.factorial : ℝ) : ℂ) * moment n r) (coeff β r) := by
  have hx (x : ZMod N) :
      HasSum (fun n : ℕ => stdAddChar (-(x*r)) *
        (((β * (stdAddChar x).re)^n / n.factorial : ℝ) : ℂ))
        (stdAddChar (-(x*r)) * (weight β x : ℂ)) := by
    apply HasSum.mul_left
    rw [Complex.hasSum_ofReal, weight, Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have h := (hasSum_sum (s := univ) (fun x _ => hx x)).mul_left (N : ℂ)⁻¹
  simp only [coeff, dft_apply, smul_eq_mul]
  convert h using 1
  funext n
  unfold moment
  rw [mul_left_comm, mul_sum]
  apply congrArg ((N : ℂ)⁻¹ * ·)
  apply sum_congr rfl
  intro x _
  push_cast
  rw [mul_pow]
  ring

lemma term_le_coeff {β : ℝ} (hb : 0 ≤ β) (r : ZMod N) (n : ℕ) :
    ((β^n / n.factorial : ℝ) : ℂ) * moment n r ≤ coeff β r := by
  have h := coeff_series β r
  exact (h.summable.le_tsum n (fun m _ => mul_nonneg
    (Complex.zero_le_real.mpr (by positivity)) (moment_nonneg m r))).trans_eq h.tsum_eq

theorem coeff_nonneg {β : ℝ} (hb : 0 ≤ β) (r : ZMod N) : 0 ≤ coeff β r := by
  apply le_trans _ (term_le_coeff hb r 0)
  simpa using moment_nonneg 0 r

lemma zero_mode_lower (N : ℕ) [NeZero N] {β : ℝ} (hb : 0 ≤ β) :
    1 ≤ ‖coeff β (0 : ZMod N)‖ := by
  rw [← Complex.re_eq_norm.mpr (coeff_nonneg hb _)]
  simpa [moment_zero] using Complex.re_le_re (term_le_coeff hb (0 : ZMod N) 0)

lemma first_mode_lower (N : ℕ) [NeZero N] {β : ℝ} (hb : 0 ≤ β) :
    β / 2 ≤ ‖coeff β (1 : ZMod N)‖ := by
  rw [← Complex.re_eq_norm.mpr (coeff_nonneg hb _)]
  apply le_trans _ (Complex.re_le_re (term_le_coeff hb (1 : ZMod N) 1))
  rw [moment_succ, moment_zero, moment_zero]
  simp only [sub_self, ite_true, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  split <;> simp <;> linarith

/-- Nonnegative modes sum to the value at the identity, independently of N. -/
theorem total_modes (N : ℕ) [NeZero N] {β : ℝ} (hb : 0 ≤ β) :
    ∑ r : ZMod N, ‖coeff β r‖ = Real.exp β := by
  have h := congrArg Complex.re (character_expansion β (0 : ZMod N))
  simpa [weight, -Complex.ofReal_exp, map_zero_eq_one, Complex.re_sum,
    Complex.re_eq_norm.mpr (coeff_nonneg hb _)] using h.symm

end Modes

/-- Total relative weight of all nonconstant Fourier modes. -/
def cost (N : ℕ) [NeZero N] (β : ℝ) : ℝ :=
  (∑ r ∈ univ.erase (0 : ZMod N), ‖coeff β r‖) / ‖coeff β (0 : ZMod N)‖

lemma cost_nonneg (N : ℕ) [NeZero N] (β : ℝ) : 0 ≤ cost N β := by
  unfold cost
  positivity

lemma activity_le_cost (N : ℕ) [NeZero N] (β : ℝ) : activity N β ≤ cost N β := by
  apply sup'_le
  intro r _
  split_ifs with hr
  · exact cost_nonneg _ _
  · exact div_le_div_of_nonneg_right (single_le_sum (fun _ _ => norm_nonneg _)
      (mem_erase.mpr ⟨hr, mem_univ r⟩)) (norm_nonneg _)

lemma nonzero_modes_le (N : ℕ) [NeZero N] {β : ℝ} (hb : 0 ≤ β) (hs : β ≤ 1/2) :
    ∑ r ∈ univ.erase (0 : ZMod N), ‖coeff β r‖ ≤ 2 * β := by
  rw [sum_erase_eq_sub (mem_univ _), total_modes N hb]
  have he : Real.exp β ≤ 1 + 2 * β := by
    apply (Real.exp_bound_div_one_sub_of_interval hb (by linarith)).trans
    rw [div_le_iff₀ (by linarith : 0 < 1 - β)]
    nlinarith
  linarith [zero_mode_lower N hb]

/-- For `0 ≤ β ≤ 1/2`, the total relative weight of the nonconstant modes is
at most `2β`, uniformly in the group order. -/
theorem cost_le_beta (N : ℕ) [NeZero N] {β : ℝ} (hb : 0 ≤ β) (hs : β ≤ 1/2) :
    cost N β ≤ 2 * β := by
  rw [cost, div_le_iff₀ (norm_pos_iff.mpr (coeff_zero_ne _))]
  exact (nonzero_modes_le N hb hs).trans (le_mul_of_one_le_right (by positivity)
    (zero_mode_lower N hb))

/-- For `N ≥ 2` and `0 ≤ β ≤ 1/2`, the sum of the normalized nonconstant
Fourier coefficient magnitudes is at most four times their maximum. -/
theorem cost_le_activity (N : ℕ) [NeZero N] [Fact (1 < N)] {β : ℝ}
    (hb : 0 ≤ β) (hs : β ≤ 1/2) : cost N β ≤ 4 * activity N β := by
  rw [cost, div_le_iff₀ (norm_pos_iff.mpr (coeff_zero_ne _)), mul_assoc]
  have h := coeff_le β (one_ne_zero : (1 : ZMod N) ≠ 0)
  linarith [first_mode_lower N hb, nonzero_modes_le N hb hs]

/-- A boundary is specified by its pairing with every link field. -/
abbrev Chain (E : Type) (N : ℕ) := (E → ZMod N) →ₗ[ZMod N] ZMod N

section Surfaces

variable {E P : Type} [Fintype E] [DecidableEq E]
variable (β : ℝ) (F : P → Chain E N) (s : Finset P) (b : Chain E N)

/-- Unnormalized loop sum. The same sum at zero boundary is the partition function. -/
def response : ℂ :=
  ∑ x : E → ZMod N, stdAddChar (b x) * ∏ p ∈ s, (weight β (F p x) : ℂ)

/-- Normalize by the partition function on the same set of faces. -/
def expectation : ℂ := response β F s b / response β F s 0

lemma partition (β : ℝ) (F : P → Chain E N) (s : Finset P) :
    response β F s 0 = ((∑ x : E → ZMod N, ∏ p ∈ s, weight β (F p x) : ℝ) : ℂ) := by
  simp [response, map_zero_eq_one]

lemma partition_ne : response β F s 0 ≠ 0 := by
  rw [partition]
  exact Complex.ofReal_ne_zero.mpr (sum_pos
    (fun _ _ => prod_pos (fun _ _ => Real.exp_pos _)) univ_nonempty).ne'

lemma response_le : ‖response β F s b‖ ≤ ‖response β F s 0‖ := by
  rw [partition, Complex.norm_real, Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans (le_trans ?_ (le_abs_self _))
  apply sum_le_sum
  intro x _
  rw [norm_mul, char_norm, one_mul, norm_prod]
  simp only [Complex.norm_real, Real.norm_eq_abs, weight, abs_of_pos (Real.exp_pos _), le_refl]

/-- Translating by one test field kills a nontrivial character when the
remaining plaquettes do not see that translation. -/
theorem orthogonality (u : E → ZMod N) (hb : b u ≠ 0) (hf : ∀ p ∈ s, F p u = 0) :
    response β F s b = 0 := by
  have h : response β F s b * stdAddChar (b u) = response β F s b := by
    unfold response
    rw [sum_mul]
    refine (sum_congr rfl (g := fun x => stdAddChar (b (x + u)) *
      ∏ p ∈ s, (weight β (F p (x + u)) : ℂ)) ?_).trans
        (Equiv.sum_comp (Equiv.addRight u) (fun y => stdAddChar (b y) *
          ∏ p ∈ s, (weight β (F p y) : ℂ)))
    intro x _
    rw [map_add, map_add_eq_mul, mul_right_comm]
    apply congrArg (stdAddChar (b x) * stdAddChar (b u) * ·)
    exact prod_congr rfl fun p hp => by rw [map_add, hf p hp, add_zero]
  have hn : stdAddChar (b u) ≠ 1 := by
    rw [← (stdAddChar (N := N)).map_zero_eq_one]
    exact injective_stdAddChar.ne hb
  exact (mul_eq_zero.mp (show response β F s b * (stdAddChar (b u) - 1) = 0 by
    rw [mul_sub_one, h, sub_self])).resolve_right (sub_ne_zero.mpr hn)

lemma char_sum {I : Type} (t : Finset I) (f : I → ZMod N) :
    stdAddChar (∑ i ∈ t, f i) = ∏ i ∈ t, stdAddChar (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [map_zero_eq_one]
  | @insert a t ha ih => rw [sum_insert ha, map_add_eq_mul, ih, prod_insert ha]

/-- The oriented boundary of a two-chain of plaquette labels. -/
def boundary (σ : s → ZMod N) : Chain E N := ∑ p : s, σ p • F p

variable [DecidableEq P]

open scoped Classical in
/-- Sum of the Fourier weights of all labelled surfaces with boundary b. -/
def surfaceSum : ℂ :=
  ∑ σ : s → ZMod N, if boundary F s σ = b then ∏ p : s, coeff β (σ p) else 0

/-- Exact finite surface expansion. Only chains with the prescribed boundary
survive the sum over independent links (the inserted loop has the opposite sign). -/
theorem surface_expansion :
    response β F s (-b) = surfaceSum β F s b * Fintype.card (E → ZMod N) := by
  classical
  rw [surfaceSum, sum_mul]
  simp only [ite_mul, zero_mul]
  have expand (x : E → ZMod N) :
      (∏ p ∈ s, (weight β (F p x) : ℂ)) =
        ∑ σ : s → ZMod N, (∏ p : s, coeff β (σ p)) * stdAddChar (boundary F s σ x) := by
    rw [← prod_coe_sort]
    simp_rw [character_expansion]
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro σ _
    rw [prod_mul_distrib, boundary, LinearMap.sum_apply, char_sum]
    simp [smul_eq_mul]
  unfold response
  simp_rw [expand, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  have h (x : E → ZMod N) : stdAddChar ((-b) x) *
      ((∏ p : s, coeff β (σ p)) * stdAddChar (boundary F s σ x)) =
      (∏ p : s, coeff β (σ p)) * stdAddChar ((boundary F s σ - b) x) := by
    rw [LinearMap.sub_apply, sub_eq_add_neg, map_add_eq_mul, LinearMap.neg_apply]
    ring
  simp_rw [h, ← mul_sum]
  split_ifs with he
  · simp [he, map_zero_eq_one]
  obtain ⟨u, hu⟩ := Function.ne_iff.mp (show ⇑(boundary F s σ) ≠ ⇑b from
    fun he' => he (LinearMap.ext (congrFun he')))
  have hz := orthogonality β F ∅ (boundary F s σ - b) u (sub_ne_zero.mpr hu) (by simp)
  simp only [response, prod_empty, mul_one] at hz
  rw [hz, mul_zero]

/-- The loop average is the spanning sum divided by the closed-surface sum. -/
theorem expectation_surfaces :
    expectation β F s (-b) = surfaceSum β F s b / surfaceSum β F s 0 := by
  have hz := surface_expansion β F s 0
  rw [neg_zero] at hz
  have hc : (Fintype.card (E → ZMod N) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [expectation, surface_expansion, hz, mul_div_mul_right _ _ hc]

/-- Expand just one face and leave all other weights intact. -/
lemma expand_one {p : P} (hp : p ∈ s) :
    response β F s b = ∑ r : ZMod N, coeff β r *
      response β F (s.erase p) (b + r • F p) := by
  unfold response
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← mul_prod_erase s _ hp, character_expansion, sum_mul, mul_sum]
  apply sum_congr rfl
  intro r _
  rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, map_add_eq_mul]
  ring

lemma remainder_bound {p : P} (hp : p ∈ s) {B : ℝ}
    (h : ∀ r : ZMod N, ‖response β F (s.erase p) (b + r • F p)‖ ≤ B) :
    ‖response β F s b - coeff β (0 : ZMod N) * response β F (s.erase p) b‖ ≤
      cost N β * ‖coeff β (0 : ZMod N)‖ * B := by
  rw [expand_one β F s b hp, ← sum_erase_add _ _ (mem_univ (0 : ZMod N)), zero_smul,
    add_zero, add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ?_
  rw [cost, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (coeff_zero_ne β)), sum_mul]
  apply sum_le_sum
  intro r _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h r) (norm_nonneg _)

lemma partition_step {p : P} (hp : p ∈ s) :
    (1 - cost N β) * (‖coeff β (0 : ZMod N)‖ * ‖response β F (s.erase p) 0‖) ≤
      ‖response β F s 0‖ := by
  have h := remainder_bound β F s 0 hp
    (fun _ => response_le _ _ _ _)
  rw [norm_sub_rev] at h
  have h' := (norm_sub_norm_le _ _).trans h
  rw [norm_mul] at h'
  linarith

end Surfaces

section Counting

variable {E P : Type} [Fintype E] [DecidableEq E] [DecidableEq P]
variable (β : ℝ) (F : P → Chain E N) (s : Finset P) (b : Chain E N)

/-- Faces whose circulation changes under the given translation of link variables. -/
def active (u : E → ZMod N) : Finset P := s.filter fun p => F p u ≠ 0

/-- Count the possible first charged face by deleting incident faces one by one.
The zero mode continues the search. The cost of all other modes is paid once.
The factor two covers the change in normalization at strong coupling. -/
lemma link_bound (u : E → ZMod N) (hu : b u ≠ 0) {B : ℝ} (hB : 0 ≤ B)
    (hsmall : 2 * (active F s u).card * cost N β ≤ 1)
    (hstep : ∀ a ⊆ s, ∀ p ∈ s, ∀ r : ZMod N,
      ‖response β F a (b + r • F p)‖ ≤ B * ‖response β F a 0‖) :
    ‖response β F s b‖ ≤ 2 * (active F s u).card * cost N β * B * ‖response β F s 0‖ := by
  have hc := cost_nonneg N β
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hn : (active F s u).Nonempty
    · obtain ⟨p, hp⟩ := hn
      have hps := (mem_filter.mp hp).1
      have hk : (active F s u).card = (active F (s.erase p) u).card + 1 := by
        rw [active, active, filter_erase]
        exact (card_erase_add_one hp).symm
      rw [hk, Nat.cast_add, Nat.cast_one] at hsmall ⊢
      let k : ℝ := (active F (s.erase p) u).card
      have hk0 : 0 ≤ k := Nat.cast_nonneg _
      have hi := ih _ (erase_ssubset hps)
        (le_trans (show 2 * k * cost N β ≤ 2 * (k + 1) * cost N β by linarith) hsmall)
        (fun a ha q hq => hstep a (ha.trans (erase_subset p s)) q (mem_of_mem_erase hq))
      let c := ‖coeff β (0 : ZMod N)‖
      let z := ‖response β F (s.erase p) 0‖
      have hrem := remainder_bound β F s b hps
        (hstep _ (erase_subset p s) p hps)
      have hfactor : 2 * (k+1) * cost N β - cost N β ≤
          2 * (k+1) * cost N β * (1 - cost N β) := by
        nlinarith [mul_le_mul_of_nonneg_right hsmall hc]
      calc
        _ ≤ cost N β * c * (B * z) + c * (2 * k * cost N β * B * z) := by
          refine (norm_le_norm_sub_add _ _).trans (add_le_add hrem ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left hi (norm_nonneg _)
        _ = (2 * (k+1) * cost N β - cost N β) * B * (c * z) := by ring
        _ ≤ (2 * (k+1) * cost N β * (1 - cost N β)) * B * (c * z) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfactor hB)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = 2 * (k+1) * cost N β * B * ((1 - cost N β) * (c * z)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (partition_step β F s hps) (by positivity)
    · have hz : ∀ p ∈ s, F p u = 0 := fun p hp =>
        Classical.byContradiction fun h => hn ⟨p, mem_filter.mpr ⟨hp, h⟩⟩
      rw [orthogonality β F s b u hu hz, norm_zero]
      positivity

variable {Q : Type} [DecidableEq Q] (project : P → Q) (probe : Q → E → ZMod N)

/-- A probe for a square sees only faces above that square. -/
def LocalProjection : Prop :=
  ∀ p ∈ s, ∀ q, project p ≠ q → F p (probe q) = 0

omit [NeZero N] [Fintype E] [DecidableEq E] [DecidableEq P] [DecidableEq Q] in
/-- Projection forces a distinct supported face over each detected square. -/
theorem minimal_area (hl : LocalProjection F s project probe) (t : Finset Q)
    (ht : ∀ q ∈ t, b (probe q) ≠ 0) (σ : s → ZMod N) (hσ : boundary F s σ = b) :
    t.card ≤ (univ.filter fun p : s => σ p ≠ 0).card := by
  apply card_le_card_of_surjOn (fun p : s => project p)
  intro q hq
  by_contra hn
  apply ht q hq
  rw [← hσ, boundary, LinearMap.sum_apply]
  apply sum_eq_zero
  intro p _
  by_cases hp : σ p = 0
  · rw [hp, zero_smul, LinearMap.zero_apply]
  · have hne : project p ≠ q := fun he => hn ⟨p, mem_filter.mpr ⟨mem_univ _, hp⟩, he⟩
    rw [LinearMap.smul_apply, hl p p.property q hne, smul_zero]

/-- Uniform bound on the number of faces affected by a single link. -/
def DegreeBound (D : ℕ) : Prop :=
  ∀ (e : E) (z : ZMod N), (active F s (Pi.single e z)).card ≤ D

/-- There are at most D choices of face per step. The total cost of
all labels is bounded at once. Charging a face can cancel the boundary
pairing with at most one of the remaining probes. -/
theorem projected_bound {D : ℕ} (hd : DegreeBound F s D)
    (hl : LocalProjection F s project probe) (hs : 2 * (D : ℝ) * cost N β ≤ 1)
    (n : ℕ) (t : Finset Q) (ht : n ≤ t.card) (hb : ∀ q ∈ t, b (probe q) ≠ 0) :
    ‖response β F s b‖ ≤ (2 * (D : ℝ) * cost N β) ^ n * ‖response β F s 0‖ := by
  have hc := cost_nonneg N β
  induction n generalizing s b t with
  | zero => simpa using response_le β F s b
  | succ n ih =>
    obtain ⟨q, hq⟩ := card_pos.mp (show 0 < t.card by omega)
    obtain ⟨e, he⟩ : ∃ e : E, b (Pi.single e (probe q e)) ≠ 0 := by
      by_contra! h
      apply hb q hq
      have h' := congrArg b (univ_sum_single (probe q))
      rw [map_sum, sum_eq_zero (fun i _ => h i)] at h'
      exact h'.symm
    have hm : 2 * ((active F s (Pi.single e (probe q e))).card : ℝ) * cost N β ≤
        2 * (D : ℝ) * cost N β :=
      mul_le_mul_of_nonneg_right (by gcongr; exact hd _ _) hc
    rw [pow_succ']
    refine le_trans (link_bound β F s b _ he (pow_nonneg (by positivity) n)
      (hm.trans hs) ?_) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hm (pow_nonneg (by positivity) _)) (norm_nonneg _))
    intro a ha p hp r
    have hd' : DegreeBound F a D := fun i z =>
      (card_le_card (filter_subset_filter _ ha)).trans (hd i z)
    have hl' : LocalProjection F a project probe := fun i hi => hl i (ha hi)
    have hn : n ≤ (t.erase (project p)).card := by
      rw [card_erase_eq_ite]
      split <;> omega
    apply ih a _ hd' hl' (t.erase (project p)) hn
    intro v hv
    obtain ⟨hne, hv'⟩ := mem_erase.mp hv
    rw [LinearMap.add_apply, LinearMap.smul_apply, hl p hp v (Ne.symm hne), smul_zero, add_zero]
    exact hb v hv'

end Counting

section Box

variable {d L : ℕ}

/-- The vertices of the open d-dimensional box with L links along each side. -/
abbrev Vertex (d L : ℕ) := Fin d → Fin (L + 1)

/-- Positive links are indexed by start and direction. Outgoing links on the
upper wall never occur in a face or loop and sum out of the ratio. -/
abbrev Link (d L : ℕ) := Vertex d L × Fin d

abbrev Face (d L : ℕ) := Vertex d L × Fin d × Fin d

/-- Each elementary square occurs once, with its two directions in order. -/
def box (d L : ℕ) : Finset (Face d L) :=
  univ.filter fun p => p.2.1 < p.2.2 ∧ (p.1 p.2.1).val < L ∧ (p.1 p.2.2).val < L

def shift (v : Vertex d L) (i : Fin d) : Vertex d L :=
  fun k => if k = i then v k + 1 else v k

def back (v : Vertex d L) (i : Fin d) : Vertex d L :=
  fun k => if k = i then v k - 1 else v k

lemma back_shift (v : Vertex d L) (i : Fin d) : back (shift v i) i = v := by
  funext k
  by_cases h : k = i <;> simp [back, shift, h]

/-- Oriented circulation around one elementary square. -/
def curl (p : Face d L) : Chain (Link d L) N where
  toFun x := (x (shift p.1 p.2.1, p.2.2) - x (p.1, p.2.2)) -
    (x (shift p.1 p.2.2, p.2.1) - x (p.1, p.2.1))
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' r x := by simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring

/-- For a fixed link and transverse direction there are at most four
candidates, allowing either order of directions in the count. -/
def neighbors (e : Link d L) (k : Fin d) : Finset (Face d L) :=
  {(e.1, k, e.2), (back e.1 k, k, e.2), (e.1, e.2, k), (back e.1 k, e.2, k)}

omit [NeZero N] in
theorem box_degree : DegreeBound (curl (N := N)) (box d L) (4*d) := by
  intro e z
  have hsub : active curl (box d L) (Pi.single e z) ⊆
      univ.biUnion (neighbors e) := by
    rintro ⟨v,i,j⟩ hp
    have hn := (mem_filter.mp hp).2
    by_cases h₁ : (shift v i, j) = e
    · subst e
      exact mem_biUnion.mpr ⟨i, mem_univ _, by simp [neighbors, back_shift]⟩
    by_cases h₂ : (v, j) = e
    · subst e
      exact mem_biUnion.mpr ⟨i, mem_univ _, by simp [neighbors]⟩
    by_cases h₃ : (shift v j, i) = e
    · subst e
      exact mem_biUnion.mpr ⟨j, mem_univ _, by simp [neighbors, back_shift]⟩
    by_cases h₄ : (v, i) = e
    · subst e
      exact mem_biUnion.mpr ⟨j, mem_univ _, by simp [neighbors]⟩
    exact False.elim (hn (by simp [curl, h₁, h₂, h₃, h₄]))
  apply (card_le_card hsub).trans
  apply card_biUnion_le.trans
  have h (k : Fin d) : (neighbors e k).card ≤ 4 := by
    unfold neighbors
    apply card_insert_le _ _ |>.trans
    apply Nat.succ_le_succ
    apply card_insert_le _ _ |>.trans
    apply Nat.succ_le_succ
    exact (card_insert_le _ _).trans (by simp)
  simpa [mul_comm] using sum_le_sum (s := univ) (fun k _ => h k)

variable (i j : Fin d)

/-- Project the lower corner onto the two selected coordinate axes. -/
def project (p : Face d L) : ℕ × ℕ := ((p.1 i).val, (p.1 j).val)

/-- A ray in the dual plane, pulled back through all transverse layers.
It puts unit field on the j-links to the right of the chosen square. -/
def ray (q : ℕ × ℕ) (e : Link d L) : ZMod N :=
  if e.2 = j ∧ q.1 < (e.1 i).val ∧ q.2 = (e.1 j).val then 1 else 0

omit [NeZero N] in
lemma ray_off (v : Vertex d L) (k l : Fin d) (hkl : k ≠ l) (hk : (v k).val < L)
    (q : ℕ × ℕ) (hne : ((v i).val, (v j).val) ≠ q) :
    ray i j q (shift v k, l) = (ray i j q (v, l) : ZMod N) := by
  by_cases hl : l = j
  · subst l
    have hj : shift v k j = v j := ite_eq_right hkl.symm
    by_cases hi : k = i
    · subst k
      have hv : (shift v i i).val = (v i).val + 1 := by
        simp only [shift, ite_true]
        exact Fin.val_add_one_of_lt hk
      have he : q.2 = (v j).val → q.1 ≠ (v i).val :=
        fun hy hx => hne (Prod.ext hx.symm hy.symm)
      simp only [ray, hj, hv]
      by_cases hy : q.2 = (v j).val
      · have hx := he hy
        have hiff : q.1 < (v i).val + 1 ↔ q.1 < (v i).val := by omega
        simp only [hiff]
      · simp [hy]
    · have hi' : shift v k i = v i := ite_eq_right (Ne.symm hi)
      simp only [ray, hj, hi']
  · simp [ray, hl]

omit [NeZero N] in
/-- Every elementary circulation vanishes on all but possibly one ray.
This includes squares transverse to the plane. -/
theorem ray_projection :
    LocalProjection (curl (N := N)) (box d L) (project i j) (ray i j) := by
  rintro ⟨v,k,l⟩ hp q hne
  obtain ⟨hkl, hk, hl⟩ := (mem_filter.mp hp).2
  change ((v i).val, (v j).val) ≠ q at hne
  simp only [curl, LinearMap.coe_mk, AddHom.coe_mk]
  rw [ray_off i j v k l hkl.ne hk q hne, ray_off i j v l k hkl.ne' hl q hne]
  simp

/-- Coordinates in the loop plane with all other coordinates held fixed. -/
def grid (o : Vertex d L) (x y : ℕ) : Vertex d L :=
  fun k => if k = i then Fin.ofNat (L+1) x else if k = j then Fin.ofNat (L+1) y else o k

def edge (e : Link d L) : Chain (Link d L) N := LinearMap.proj e

variable (o : Vertex d L) (w h : ℕ)

/-- Counterclockwise sum of the four directed sides of a rectangle of
width w and height h based at o. The fit conditions appear in the theorems. -/
def rectangle : Chain (Link d L) N :=
  (∑ x ∈ Ico (o i).val ((o i).val + w),
    (edge (grid i j o x (o j).val, i) -
     edge (grid i j o x ((o j).val + h), i))) +
  ∑ y ∈ Ico (o j).val ((o j).val + h),
    (edge (grid i j o ((o i).val + w) y, j) -
     edge (grid i j o (o i).val y, j))

def interior : Finset (ℕ × ℕ) :=
  Ico (o i).val ((o i).val + w) ×ˢ Ico (o j).val ((o j).val + h)

theorem interior_card : (interior i j o w h).card = w * h := by
  simp [interior, card_product, Nat.card_Ico]

omit [NeZero N] in
lemma ray_rectangle (hij : i ≠ j) (hw : (o i).val + w ≤ L) (hh : (o j).val + h ≤ L)
    (q : ℕ × ℕ) (hq : q ∈ interior i j o w h) :
    rectangle i j o w h (ray i j q) = (1 : ZMod N) := by
  obtain ⟨hx, hy⟩ := mem_product.mp hq
  obtain ⟨hx₁, hx₂⟩ := mem_Ico.mp hx
  have hval (x : ℕ) (hx : x ≤ L) : (Fin.ofNat (L+1) x).val = x := by
    exact Nat.mod_eq_of_lt (by omega)
  have hr (y : ℕ) (hmem : y ∈ Ico (o j).val ((o j).val + h)) :
      (edge (grid i j o ((o i).val + w) y, j) - edge (grid i j o (o i).val y, j) :
        Chain (Link d L) N)
        (ray i j q) = (if q.2 = y then 1 else (0 : ZMod N)) := by
    have hy' : y ≤ L := le_trans (mem_Ico.mp hmem).2.le hh
    simp only [LinearMap.sub_apply, edge, LinearMap.proj_apply, ray, grid,
      ite_true, ite_eq_right hij.symm, hval _ hw, hval _ hy', hval _ (Nat.le_of_lt_succ (o i).isLt)]
    simp [hx₂, not_lt.mpr hx₁]
  rw [rectangle, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply,
    sum_congr rfl hr, sum_ite_eq, ite_eq_left hy]
  simp [edge, ray, hij]

variable [Fact (1 < N)]

omit [NeZero N] in
/-- Every Z/N chain with this rectangular boundary has support at least w h.
The chain can fold and take arbitrary nonzero labels. -/
theorem rectangle_minimal (hij : i ≠ j) (hw : (o i).val + w ≤ L) (hh : (o j).val + h ≤ L)
    (σ : ↥(box d L) → ZMod N) (hσ : boundary curl (box d L) σ = rectangle i j o w h) :
    w * h ≤ (univ.filter fun p => σ p ≠ 0).card := by
  rw [← interior_card i j o w h]
  exact minimal_area _ _ _ _ _ (ray_projection i j) _ (fun q hq => by
    rw [ray_rectangle i j o w h hij hw hh q hq]; exact one_ne_zero) σ hσ

/-- Normalized Wilson loop, oriented with the negative boundary insertion
used in `surface_expansion`. -/
def wilson (N : ℕ) [NeZero N] (β : ℝ) : ℂ :=
  expectation β (curl (N := N)) (box d L) (-rectangle i j o w h)

/-- The local count including the normalization allowance is 8 d. -/
def ratio (d N : ℕ) [NeZero N] (β : ℝ) : ℝ := 8 * d * cost N β

/-- Strong-coupling area law for a rectangle in any pair of distinct coordinate
directions. The prefactor is one and the ratio is independent of L. -/
theorem area_law (hij : i ≠ j) (hw : (o i).val + w ≤ L) (hh : (o j).val + h ≤ L)
    {β : ℝ} (hs : ratio d N β < 1) :
    ‖wilson i j o w h N β‖ ≤ ratio d N β ^ (w*h) := by
  have he : ratio d N β = 2 * ((4*d : ℕ) : ℝ) * cost N β := by
    unfold ratio
    push_cast
    ring
  rw [he] at hs ⊢
  rw [wilson, expectation, norm_div, div_le_iff₀ (norm_pos_iff.mpr (partition_ne _ _ _))]
  refine projected_bound _ _ _ _ _ _ box_degree (ray_projection i j) hs.le _
    (interior i j o w h) (interior_card i j o w h).ge ?_
  intro q hq
  rw [LinearMap.neg_apply, ray_rectangle i j o w h hij hw hh q hq]
  exact neg_ne_zero.mpr one_ne_zero

/-- Let `t = activity N β` be the largest normalized nonconstant Fourier
coefficient in absolute value. If `0 ≤ β ≤ 1/2` and `32 d t < 1`, the loop
norm is at most `(32 d t)^(w * h)`. -/
theorem area_law_activity (hij : i ≠ j) (hw : (o i).val + w ≤ L) (hh : (o j).val + h ≤ L)
    {β : ℝ} (hb : 0 ≤ β) (hs : β ≤ 1/2) (hsmall : 32 * (d : ℝ) * activity N β < 1) :
    ‖wilson i j o w h N β‖ ≤ (32 * (d : ℝ) * activity N β) ^ (w*h) := by
  have hle : ratio d N β ≤ 32 * (d : ℝ) * activity N β := by
    calc
      _ ≤ 8 * (d : ℝ) * (4 * activity N β) :=
        mul_le_mul_of_nonneg_left (cost_le_activity N hb hs) (by positivity)
      _ = _ := by ring
  exact (area_law i j o w h hij hw hh (hle.trans_lt hsmall)).trans
    (pow_le_pow_left₀ (mul_nonneg (by positivity) (cost_nonneg _ _)) hle _)

/-- Explicit area bound uniform in the box size and the group order. -/
theorem area_law_beta (hij : i ≠ j) (hw : (o i).val + w ≤ L) (hh : (o j).val + h ≤ L)
    {β : ℝ} (hb : 0 ≤ β) (hsmall : 16 * (d : ℝ) * β < 1) :
    ‖wilson i j o w h N β‖ ≤ (16 * (d : ℝ) * β) ^ (w*h) := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from Nat.zero_lt_of_lt i.isLt)
  have hs : β ≤ 1/2 := by nlinarith
  have hle : ratio d N β ≤ 16 * (d : ℝ) * β := by
    calc
      _ ≤ 8 * (d : ℝ) * (2 * β) :=
        mul_le_mul_of_nonneg_left (cost_le_beta N hb hs) (by positivity)
      _ = _ := by ring
  exact (area_law i j o w h hij hw hh (hle.trans_lt hsmall)).trans
    (pow_le_pow_left₀ (mul_nonneg (by positivity) (cost_nonneg _ _)) hle _)

/-- For `0 < β ≤ 1/2` and `32 d t < 1` with `t = activity N β`, we have
`τ = -log (32 d t) > 0` and `|⟨W⟩| ≤ exp (-τ A)` for `A = w * h`.
The estimate includes zero area and vanishing loop averages. When `A > 0`
and `|⟨W⟩| > 0`, τ bounds the finite-loop string tension from below. -/
theorem string_tension (hij : i ≠ j) (hw : (o i).val + w ≤ L) (hh : (o j).val + h ≤ L)
    {β : ℝ} (hb : 0 < β) (hs : β ≤ 1/2) (hsmall : 32 * (d : ℝ) * activity N β < 1) :
    let τ := -Real.log (32 * (d : ℝ) * activity N β)
    0 < τ ∧ ‖wilson i j o w h N β‖ ≤ Real.exp (-τ * (↑(w*h : ℕ) : ℝ)) := by
  have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
  have ht : 0 < activity N β := by
    by_contra! he
    have h := (coeff_le β (one_ne_zero : (1 : ZMod N) ≠ 0)).trans
      (mul_nonpos_of_nonpos_of_nonneg he (norm_nonneg _))
    linarith [first_mode_lower N hb.le]
  have hp : 0 < 32 * (d : ℝ) * activity N β := by positivity
  refine ⟨neg_pos.mpr (Real.log_neg hp hsmall), ?_⟩
  rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hp]
  exact area_law_activity i j o w h hij hw hh hb.le hs hsmall

end Box

#print axioms character_expansion
#print axioms char_norm
#print axioms coeff_zero
#print axioms coeff_zero_ne
#print axioms activity_nonneg
#print axioms coeff_le
#print axioms moment_zero
#print axioms moment_succ
#print axioms moment_nonneg
#print axioms coeff_series
#print axioms term_le_coeff
#print axioms coeff_nonneg
#print axioms zero_mode_lower
#print axioms first_mode_lower
#print axioms total_modes
#print axioms cost_nonneg
#print axioms activity_le_cost
#print axioms nonzero_modes_le
#print axioms cost_le_beta
#print axioms cost_le_activity
#print axioms partition
#print axioms partition_ne
#print axioms response_le
#print axioms orthogonality
#print axioms char_sum
#print axioms surface_expansion
#print axioms expectation_surfaces
#print axioms expand_one
#print axioms remainder_bound
#print axioms partition_step
#print axioms link_bound
#print axioms minimal_area
#print axioms projected_bound
#print axioms back_shift
#print axioms box_degree
#print axioms ray_off
#print axioms ray_projection
#print axioms interior_card
#print axioms ray_rectangle
#print axioms rectangle_minimal
#print axioms area_law
#print axioms area_law_activity
#print axioms area_law_beta
#print axioms string_tension

end Unification.StrongCouplingAreaLaw
