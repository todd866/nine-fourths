-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceMeasurements

/-!
# A discounted state

Integer thresholds suffice even for rational valuations. Summing the
filtered envelopes with geometric weights gives a positive additive
functional. After taking a character, powers recover rational shifts.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Valued
open Spectral

variable {E K S : Type} [Field E] [Field K] [Algebra E K] [Infinite E]
    [Fintype S] [Nonempty S]

theorem weighted_state (v : AddValuation K (WithTop ℚ)) (hv : constants E K ≤ integralRing v)
    (f : Tensor E S →+* ℝ) (hf : Monotone f) (b : ℝ) (hb : 0 < b) :
    ∃ M : ITensor (constants E K) S →+ ℝ, Monotone M ∧ 0 < M 1 ∧
      (∀ A B, M (ITensor.fromBase le_rfl A * B) = f A * M B) ∧
      ∀ (c : K) (m : ℤ), (↑(m : ℚ) : WithTop ℚ) ≤ v c →
        ∀ B, M (ITensor.scalar _ _ c * B) ≤ Real.exp (-(m : ℝ) * b) * M B := by
  let T := ITensor (constants E K) S
  let L (A : T) (n : ℤ) := Real.exp (-(n : ℝ) * b) * best f (cutoff v E n) A
  have hp (A : T) (n : ℤ) : 0 ≤ L A n :=
    mul_nonneg (Real.exp_pos _).le (best_nonneg f hf _ _)
  have sum (A : T) : Summable (L A) := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    constructor
    · obtain ⟨C, hC⟩ := sample_bounded f hf A
      have hg := summable_geometric_of_lt_one (Real.exp_pos (-b)).le
        (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hb))
      refine Summable.of_nonneg_of_le (fun n => hp _ _) ?_ (hg.mul_right C)
      intro n
      unfold L
      rw [Int.cast_natCast, neg_mul, ← mul_neg, Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_left (best_le _ _ _ (fun l _ => hC l)) (by positivity)
    · obtain ⟨m, hm⟩ := best_floor v f hf A
      apply (summable_nat_add_iff (m + 1)).mp
      have e : ∀ n : ℕ, L A (-(↑(n + (m + 1)) : ℤ)) = 0 := by
        intro n
        unfold L
        rw [hm _ (by push_cast; linarith), mul_zero]
      simpa only [e] using (summable_zero : Summable (fun _ : ℕ => (0 : ℝ)))
  let M : T →+ ℝ :=
    { toFun := fun A => ∑' n, L A n
      map_zero' := by simp [L, best_zero f hf]
      map_add' := fun A B => by
        rw [← (sum A).tsum_add (sum B)]
        exact tsum_congr fun n => by unfold L; rw [best_add f hf, mul_add] }
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · intro A B h
    exact Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (best_mono f hf _ h)
      (Real.exp_pos _).le) (sum A) (sum B)
  · have h : 0 < L 1 0 := by simpa [L] using best_unit v f hf hv
    exact h.trans_le ((sum _).le_tsum 0 fun n _ => hp _ n)
  · intro A B
    change (∑' n, L _ n) = _ * ∑' n, L _ n
    rw [← tsum_mul_left]
    exact tsum_congr fun n => by unfold L; rw [best_mul f hf, mul_left_comm]
  · intro c m hc B
    let A := ITensor.scalar (constants E K) S c * B
    change (∑' n, L A n) ≤ _ * ∑' n, L B n
    rw [← (Equiv.addRight m).tsum_eq (L A), ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n => ?_)
      ((sum A).comp_injective (Equiv.addRight m).injective) ((sum B).mul_left _)
    change L A (n + m) ≤ _ * L B n
    unfold L
    have h := best_shift v f hf (s := ↑(n + m)) c hc B
    rw [Int.cast_add, add_sub_cancel_right] at h
    rw [Int.cast_add, Int.cast_add, neg_add_rev, add_mul, Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by positivity)

end Unification.OmegaNetworks.Compression.Valued
end

/-! # A multiplicative lift with valuation bounds -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Valued
open Spectral Prices

variable {E K S : Type} [Field E] [Field K] [Algebra E K] [Infinite E]
    [Fintype S] [Nonempty S]

private theorem stable_sum {T I : Type*} [CommSemiring T] (M : T →+ ℝ) (A : I → T) (r : I → ℝ)
    (hr : ∀ i, StableLE M (A i) 1 (r i)) (u : Finset I) :
    StableLE M (∑ i ∈ u, A i) 1 (∑ i ∈ u, r i) := by
  intro x
  rw [Finset.sum_mul, map_sum, Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ => hr i x)

private theorem stable_nat {T : Type*} [CommSemiring T] (M : T →+ ℝ) {A : T} {r : ℝ}
    (h : StableLE M A 1 r) (n : ℕ) : StableLE M (A * n) 1 (n * r) := by
  intro x
  rw [mul_comm A, mul_assoc, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x) (Nat.cast_nonneg n)

theorem weighted_character (v : AddValuation K (WithTop ℚ)) (hv : constants E K ≤ integralRing v)
    (f : Tensor E S →+* ℝ) (hf : Monotone f) (b : ℝ) (hb : 0 < b) :
    ∃ g : ITensor (constants E K) S →+* ℝ, Monotone g ∧
      (∀ A, g (ITensor.fromBase le_rfl A) = f A) ∧
      ∀ (c : K) (m : ℤ), (↑(m : ℚ) : WithTop ℚ) ≤ v c →
        g (ITensor.scalar _ _ c) ≤ Real.exp (-(m : ℝ) * b) := by
  classical
  let O := constants E K
  let T := ITensor O S
  obtain ⟨M, hm, h1, hf', hM⟩ := weighted_state v hv f hf b hb
  have hs (c : K) : ∃ r ≥ 0, StableLE M (ITensor.scalar O S c) 1 r := by
    obtain ⟨n, hn⟩ := exists_floor v c
    have h := hM c (-n) (by simpa using hn)
    exact ⟨_, (Real.exp_pos _).le, fun x => by rw [one_mul]; exact h x⟩
  have mono (x y : T) (h : x ≤ y) (u : T) : M (x * u) ≤ M (y * u) := by
    rw [mul_comm x, mul_comm y]
    exact hm (ITensor.mul_le_mul_left _ _ _ h)
  have lower (A : T) : A ≠ 0 → ∃ c, StableLE M 1 A c := by
    refine Quotient.inductionOn A fun a ha => ?_
    obtain ⟨x, hx⟩ := not_forall.mp fun he => ha ((ITensor.ofRaw_eq_zero a).mpr he)
    obtain ⟨r, hr, h⟩ := hs (a.coeff x)⁻¹
    refine ⟨r, fun u => ?_⟩
    have e := h (ITensor.scalar O S (a.coeff x) * u)
    rw [← mul_assoc, ← ITensor.scalar_mul, inv_mul_cancel₀ hx, ITensor.scalar_one, one_mul, one_mul] at e
    rw [one_mul]
    exact e.trans (mul_le_mul_of_nonneg_left (mono _ _ (ITensor.scalar_coeff a x) _) hr)
  have upper (A : T) : ∃ c ≥ 0, StableLE M A 1 c := by
    refine Quotient.inductionOn A fun a => ?_
    let L (i : ∀ s, a.leg s) := ITensor.scalar O S (a.coeff i)
    let B := ∑ i, L i
    have hb (i : ∀ s, a.leg s) : L i ≤ B := by
      unfold B
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simpa only [zero_add] using ITensor.add_le_add_right _ _ (L i)
        (ITensor.zero_le (∑ j ∈ Finset.univ.erase i, L j))
    obtain ⟨n, hn⟩ := ITensor.table_bound O a.leg a.coeff B hb
    rw [ITensor.table_coeff] at hn
    choose r hr h using fun i => hs (a.coeff i)
    have h' := stable_nat M (stable_sum M L r h Finset.univ) n
    exact ⟨_, mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ => hr i),
      fun u => (mono _ _ hn u).trans (h' u)⟩
  have test : ProductBound (fun _ : Empty => (1 : T)) (fun _ => (1 : ℝ)) M := by
    refine ⟨M 1, fun w => ?_⟩
    cases w with
    | nil => simp
    | cons i _ => exact i.elim
  obtain ⟨g, hg, _, h⟩ := character_of_products ITensor.mul_le_mul_left ITensor.zero_le
    (fun _ => zero_le_one) M hm h1 test lower upper
  refine ⟨g, hg, ?_, ?_⟩
  · intro A
    let X := ITensor.fromBase (show constants E K ≤ O from le_rfl) A
    have e : ∀ y, M (X * y) = f A * M y := hf' A
    apply le_antisymm
    · simpa only [map_one, mul_one] using h X 1 (f A) (fun u => by rw [one_mul, e])
    · rcases le_or_gt (f A) 0 with hn | hn
      · exact hn.trans (by rw [← map_zero g]; exact hg (ITensor.zero_le _))
      · have hl := h 1 X (f A)⁻¹ (fun u => by rw [one_mul, e, inv_mul_cancel_left₀ hn.ne'])
        rwa [map_one, le_inv_mul_iff₀ hn, mul_one] at hl
  · intro c m hc
    simpa only [map_one, mul_one] using h (ITensor.scalar O S c) 1 (Real.exp (-(m : ℝ) * b))
      (fun u => by rw [one_mul]; exact hM c m hc u)

end Unification.OmegaNetworks.Compression.Valued
end

/-!
# Integral restriction by scalar interpolation

In a uniform inequality for tensors polynomial in each of finitely
many scalars, integral scalars may replace constants one at a time.
Apply this to the entries of the local restriction matrices.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Valued.ITensor
open Spectral

variable {E K S : Type} [Field E] [Field K] [Algebra E K] [Infinite E]
    [Fintype S] [Nonempty S] {O V : Subring K}

theorem of_polynomial (X : S → Type) [∀ s, Fintype (X s)]
    (P : (∀ s, X s) → Polynomial K) :
    ∃ d, Family (fun a => table O X (fun x => (P x).eval a)) d := by
  classical
  obtain ⟨d, hd⟩ := (Set.finite_range (fun x => (P x).natDegree)).bddAbove
  exact ⟨d, X, inferInstance, P, fun x => hd ⟨x, rfl⟩, fun _ => rfl⟩

theorem Family.bound_constants {A : K → ITensor O S} {d : ℕ} (h : Family A d)
    (f : ITensor O S →+* ℝ) (hf : Monotone f) (hV : ∀ c ∈ V, f (scalar O S c) ≤ 1)
    (hv : constants E K ≤ V) {r : ℝ} (hr : ∀ a ∈ constants E K, f (A a) ≤ r)
    (c : K) (hc : c ∈ V) : f (A c) ≤ r := by
  let φ := algebraMap E K
  have hi (t : E) : φ t ∈ constants E K := ⟨t, rfl⟩
  refine h.bound_scalar f hf hV φ φ.injective (fun i => hv (hi i)) ?_ (fun i => hr _ (hi i)) c hc
  intro i j
  rw [← map_sub, ← map_inv₀]
  exact hv (hi _)

theorem bound_grid {I : Type} [Fintype I] [DecidableEq I] (A : (I → K) → ITensor O S)
    (ha : ∀ x i, ∃ d, Family (fun c => A (Function.update x i c)) d)
    (f : ITensor O S →+* ℝ) (hf : Monotone f) (hV : ∀ c ∈ V, f (scalar O S c) ≤ 1)
    (hv : constants E K ≤ V) {r : ℝ} (hr : ∀ x, (∀ i, x i ∈ constants E K) → f (A x) ≤ r)
    (x : I → K) (hx : ∀ i, x i ∈ V) : f (A x) ≤ r := by
  have H (t : Finset I) (y : I → K) (hy : ∀ i, y i ∈ V)
      (hg : ∀ i ∉ t, y i ∈ constants E K) : f (A y) ≤ r := by
    induction t using Finset.induction_on generalizing y with
    | empty => exact hr y fun i => hg i (by simp)
    | @insert i t _ ih =>
      obtain ⟨_, hi⟩ := ha y i
      have hb (c : K) (hc : c ∈ constants E K) : f (A (Function.update y i c)) ≤ r := by
        apply ih
        · intro j
          by_cases h : j = i
          · simpa [h] using hv hc
          · simpa [Function.update_of_ne h] using hy j
        · intro j hj
          by_cases h : j = i
          · simpa [h] using hc
          · simpa [Function.update_of_ne h] using hg j (by simp [hj, h])
      simpa using hi.bound_constants f hf hV hv hb (y i) (hy i)
  exact H Finset.univ x hx fun _ h => (h (Finset.mem_univ _)).elim

theorem integral_mono (f : ITensor (constants E K) S →+* ℝ) (hf : Monotone f)
    (hv : constants E K ≤ V) (hs : ∀ c ∈ V, f (scalar _ _ c) ≤ 1)
    {A B : Raw K S} (h : Restricts V A B) : f (ofRaw B) ≤ f (ofRaw A) := by
  classical
  let I := Σ s, B.leg s × A.leg s
  let X (l : I → K) := table (constants E K) B.leg
    (fun x => ∑ i : A.term, ∏ s, ∑ y, l ⟨s, x s, y⟩ * A.factor i s y)
  have hp (l : I → K) (j : I) : ∃ d, Family (fun c => X (Function.update l j c)) d := by
    let L (i : I) := if i = j then Polynomial.X else Polynomial.C (l i)
    have e (i : I) (c : K) : (L i).eval c = Function.update l j c i := by
      by_cases h : i = j <;> simp [L, h]
    let P (x : ∀ s, B.leg s) :=
      ∑ i : A.term, ∏ s, ∑ y, L ⟨s, x s, y⟩ * Polynomial.C (A.factor i s y)
    obtain ⟨d, hd⟩ := of_polynomial (O := constants E K) B.leg P
    refine ⟨d, ?_⟩
    simpa only [P, Polynomial.eval_finsetSum, Polynomial.eval_prod, Polynomial.eval_mul,
      Polynomial.eval_C, e] using hd
  have hr (l : I → K) (hl : ∀ i, l i ∈ constants E K) : f (X l) ≤ f (ofRaw A) := by
    apply hf
    refine ⟨fun s x y => l ⟨s, x, y⟩, fun _ _ _ => hl _, fun x => ?_⟩
    exact Raw.coeff_ofTable _ _ _
  obtain ⟨L, hL, he⟩ := h
  let l (i : I) := L i.1 i.2.1 i.2.2
  have hh := bound_grid X hp f hf hs hv hr l (fun i => hL _ _ _)
  have e : X l = ofRaw B := by
    unfold X l
    rw [← table_coeff (constants E K) B]
    exact congrArg _ (funext he).symm
  rwa [e] at hh

end Unification.OmegaNetworks.Compression.Valued.ITensor
end

/-!
# Existence of a valued lift

From a price over an infinite field, construct a price on every
rationally valued field extension trivial on the base. The discount
fixes scalar values, and power interpolation gives integral monotonicity.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Valued
open Spectral

variable {E K S : Type} [Field E] [Field K] [Algebra E K] [Infinite E]
  [Fintype S] [Nonempty S] {O : Subring K} (v : AddValuation K (WithTop ℚ))

theorem ITensor.scalar_pow (x : K) (n : ℕ) :
    ITensor.scalar O S (x ^ n) = ITensor.scalar O S x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ITensor.scalar_one]
  | succ n ih => rw [pow_succ, ITensor.scalar_mul, ih, pow_succ]

private theorem scalar_values (g : ITensor O S →+* ℝ) (hg : Monotone g) (b : ℝ)
    (h : ∀ (c : K) (m : ℤ), (↑(m : ℚ) : WithTop ℚ) ≤ v c →
      g (ITensor.scalar _ _ c) ≤ Real.exp (-(m : ℝ) * b)) (c : K) (q : ℚ) (hq : v c = ↑q) :
    g (ITensor.scalar _ _ c) = Real.exp (-(q : ℝ) * b) := by
  have integer (x : K) (m : ℤ) (hm : v x = ↑(m : ℚ)) :
      g (ITensor.scalar _ _ x) = Real.exp (-(m : ℝ) * b) := by
    have hx : x ≠ 0 := by rintro rfl; simp at hm
    have hi : v x⁻¹ = ↑((-m : ℤ) : ℚ) := by rw [v.map_inv, hm, Int.cast_neg]; rfl
    apply le_antisymm (h _ _ hm.ge)
    have he := h _ _ hi.ge
    have e : g (ITensor.scalar O S x) * g (ITensor.scalar O S x⁻¹) = 1 := by
      rw [← g.map_mul, ← ITensor.scalar_mul, mul_inv_cancel₀ hx, ITensor.scalar_one, map_one]
    have H := mul_le_mul_of_nonneg_left he (ITensor.positive_scalar g hg x hx).le
    rw [e, Int.cast_neg, neg_neg] at H
    rw [neg_mul, Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    exact H
  have hn : v (c ^ q.den) = ↑(q.num : ℚ) := by
    rw [v.map_pow, hq, ← WithTop.coe_nsmul, nsmul_eq_mul, mul_comm, Rat.mul_den_eq_num]
  have eq := integer _ _ hn
  rw [ITensor.scalar_pow, map_pow] at eq
  have hz : 0 ≤ g (ITensor.scalar O S c) := by simpa using hg (ITensor.zero_le (ITensor.scalar O S c))
  apply (pow_left_inj₀ hz (Real.exp_pos _).le q.den_pos.ne').mp
  rw [eq, ← Real.exp_nat_mul]
  have he : (q : ℝ) * q.den = q.num := by exact_mod_cast q.mul_den_eq_num
  rw [← he]
  congr 1
  ring

/-- A price lifts along a valued field extension with prescribed exponential
values on nonzero scalars, provided that all base scalars are integral. -/
theorem exists_lift (hv : constants E K ≤ integralRing v) (f : Tensor E S →+* ℝ)
    (hf : Monotone f) (b : ℝ) (hb : 0 < b) :
    ∃ g : ITensor (integralRing v) S →+* ℝ, Monotone g ∧
      (∀ A, g (ITensor.fromBase hv A) = f A) ∧
      ∀ (c : K) (q : ℚ), v c = ↑q → g (ITensor.scalar _ _ c) = Real.exp (-(q : ℝ) * b) := by
  obtain ⟨g, hg, he, hb⟩ := weighted_character v hv f hf b hb
  have hp (c : K) (hc : c ∈ integralRing v) : g (ITensor.scalar _ _ c) ≤ 1 := by
    simpa using hb c 0 hc
  let φ (A : Raw K S) := g (ITensor.ofRaw A)
  have hm {A B : Raw K S} (h : Restricts (integralRing v) A B) : φ B ≤ φ A :=
    ITensor.integral_mono g hg hv hp h
  let p : ITensor (integralRing v) S →+* ℝ :=
    { toFun := Quotient.lift φ (fun _ _ h => le_antisymm (hm h.2) (hm h.1))
      map_zero' := map_zero g
      map_one' := map_one g
      map_add' := fun x y => Quotient.inductionOn₂ x y fun a b => g.map_add (ITensor.ofRaw a) (ITensor.ofRaw b)
      map_mul' := fun x y => Quotient.inductionOn₂ x y fun a b => g.map_mul (ITensor.ofRaw a) (ITensor.ofRaw b) }
  refine ⟨p, fun x y => Quotient.inductionOn₂ x y fun _ _ h => hm h, ?_, ?_⟩
  · intro A
    exact Quotient.inductionOn A fun a => he (Tensor.ofRaw a)
  · exact fun c q hq => scalar_values v g hg b hb c q hq

end Unification.OmegaNetworks.Compression.Valued
end
