-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceDots
import Unification.OmegaNetworks.PricePhases
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

/-!
# Exact finite word fibers for the tag inequality

Length-`N` words over `s` letters are grouped by their occurrence counts.
The ambient count-vector space has exactly `(N + 1)^s` elements. Finite
distributivity gives the total weight, so one fiber has at least the average
weight. There are no tensor, asymptotic, or factorial assumptions here.
-/

noncomputable section

open scoped BigOperators

namespace Unification.OmegaNetworks.States.TagWords

abbrev Word (s N : ℕ) := Fin N → Fin s

abbrev CountVector (s N : ℕ) := Fin s → Fin (N + 1)

/-- Number of positions occupied by the specified letter. -/
def occurrences {s N : ℕ} (w : Word s N) (i : Fin s) : ℕ :=
  (Finset.univ.filter (fun j => w j = i)).card

theorem occurrences_le {s N : ℕ} (w : Word s N) (i : Fin s) :
    occurrences w i ≤ N := by
  simpa [occurrences] using
    (Finset.card_le_card (Finset.filter_subset (fun j => w j = i) Finset.univ))

/-- Every occurrence count lies between zero and the word length. -/
def countVector {s N : ℕ} (w : Word s N) : CountVector s N :=
  fun i => ⟨occurrences w i, Nat.lt_succ_of_le (occurrences_le w i)⟩

@[simp] theorem card_countVector (s N : ℕ) :
    Fintype.card (CountVector s N) = (N + 1) ^ s := by
  simp [CountVector]

/-- The finite set of words having exactly this count vector. -/
def fiber {s N : ℕ} (c : CountVector s N) : Finset (Word s N) :=
  Finset.univ.filter (fun w => countVector w = c)

@[simp] theorem mem_fiber {s N : ℕ} (w : Word s N) (c : CountVector s N) :
    w ∈ fiber c ↔ countVector w = c := by
  simp [fiber]

section Weights

variable {R : Type*} [CommMonoid R] {s N : ℕ}

def wordWeight (a : Fin s → R) (w : Word s N) : R :=
  ∏ j, a (w j)

def countWeight (a : Fin s → R) (c : CountVector s N) : R :=
  ∏ i, a i ^ (c i).val

/-- Grouping positions by their letters identifies the common weight of a
count fiber. This is an exact finite product identity. -/
theorem wordWeight_eq_countWeight (a : Fin s → R) (w : Word s N) :
    wordWeight a w = countWeight a (countVector w) := by
  classical
  simpa [wordWeight, countWeight, countVector, occurrences] using
    (Finset.prod_fiberwise' Finset.univ w a).symm

theorem wordWeight_eq_of_mem_fiber (a : Fin s → R)
    {c : CountVector s N} {w : Word s N} (hw : w ∈ fiber c) :
    wordWeight a w = countWeight a c := by
  rw [wordWeight_eq_countWeight, (mem_fiber w c).mp hw]

end Weights

section Mass

variable {R : Type*} [CommSemiring R] {s N : ℕ}

/-- Fiber mass is its actual cardinality times its common word weight. -/
def fiberMass (a : Fin s → R) (c : CountVector s N) : R :=
  (fiber c).card * countWeight a c

theorem sum_fiber_wordWeight (a : Fin s → R) (c : CountVector s N) :
    ∑ w ∈ fiber c, wordWeight a w = fiberMass a c := by
  calc
    ∑ w ∈ fiber c, wordWeight a w = ∑ _w ∈ fiber c, countWeight a c := by
      apply Finset.sum_congr rfl
      intro w hw
      exact wordWeight_eq_of_mem_fiber a hw
    _ = fiberMass a c := by simp [fiberMass]

/-- Finite distributivity over all length-`N` words. -/
theorem sum_wordWeight (a : Fin s → R) :
    ∑ w : Word s N, wordWeight a w = (∑ i, a i) ^ N := by
  exact (Fintype.sum_pow a N).symm

/-- The fibers partition all words, including empty fibers without changing
the total mass. -/
theorem sum_fiberMass (a : Fin s → R) :
    ∑ c : CountVector s N, fiberMass a c = (∑ i, a i) ^ N := by
  calc
    ∑ c : CountVector s N, fiberMass a c =
        ∑ c : CountVector s N, ∑ w ∈ fiber c, wordWeight a w := by
      apply Finset.sum_congr rfl
      intro c hc
      exact (sum_fiber_wordWeight a c).symm
    _ = ∑ w : Word s N, wordWeight a w := by
      exact Finset.sum_fiberwise Finset.univ countVector (wordWeight a)
    _ = (∑ i, a i) ^ N := sum_wordWeight a

end Mass

/-- Exact polynomial-overhead bound, before any limit is taken. -/
theorem exists_fiberMass_ge_average {s N : ℕ} (a : Fin s → ℝ) :
    ∃ c : CountVector s N,
      (∑ i, a i) ^ N / ((N : ℝ) + 1) ^ s ≤ fiberMass a c := by
  classical
  have hd : ((N : ℝ) + 1) ^ s ≠ 0 := by positivity
  have hsum :
      (∑ _c : CountVector s N, (∑ i, a i) ^ N / ((N : ℝ) + 1) ^ s) =
        (∑ i, a i) ^ N := by
    simp only [Finset.sum_const, Finset.card_univ, card_countVector, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    exact mul_div_cancel₀ _ hd
  obtain ⟨c, hc, hbound⟩ := Finset.exists_le_of_sum_le
    (s := Finset.univ) Finset.univ_nonempty
    (f := fun _c : CountVector s N => (∑ i, a i) ^ N / ((N : ℝ) + 1) ^ s)
    (g := fiberMass a) (by rw [hsum, sum_fiberMass])
  exact ⟨c, hbound⟩

/-- A positive total gives a genuinely nonempty selected word fiber. -/
theorem exists_nonempty_fiberMass_ge_average {s N : ℕ} (a : Fin s → ℝ)
    (ha : 0 < ∑ i, a i) :
    ∃ c : CountVector s N, (fiber c).Nonempty ∧
      (∑ i, a i) ^ N / ((N : ℝ) + 1) ^ s ≤ fiberMass a c := by
  obtain ⟨c, hc⟩ := exists_fiberMass_ge_average (N := N) a
  have hmass : 0 < fiberMass a c :=
    lt_of_lt_of_le (div_pos (pow_pos ha N) (by positivity)) hc
  have hcard : (fiber c).card ≠ 0 := by
    intro hzero
    simp [fiberMass, hzero] at hmass
  exact ⟨c, Finset.card_pos.mp (Nat.pos_of_ne_zero hcard), hc⟩

end Unification.OmegaNetworks.States.TagWords

open Unification.OmegaNetworks.Circuit Unification.OmegaNetworks.States

/-!
# Coefficient tensor words and matched-label restrictions

Tensor powers of a shared-first-leg tensor have one branch for each word.
The regrouping below preserves all coefficients, including the zero
coefficients between different words. Selecting words by an injection is an
actual local restriction. Multiplicativity is then applied to the actual
tensor product represented by each word.
-/

noncomputable section

open scoped BigOperators
open Unification.OmegaNetworks.Triples

namespace Unification.OmegaNetworks.Circuit.Upper.TagTensorWords

variable {X Y Z : Type*}

/-- A shared-first-leg tensor with an arbitrary finite label type. -/
def sharedLabels {ι : Type*} [DecidableEq ι] (A : ι → Tensor Coeff X Y Z) :
    Tensor Coeff X (ι × Y) (ι × Z) :=
  fun x y z => if y.1 = z.1 then A y.1 x y.2 z.2 else 0

/-- One actual tensor factor per position, without identifying positions or
discarding any coefficients. -/
def tensorWord {N : ℕ} (B : Fin N → Tensor Coeff X Y Z) :
    Tensor Coeff (Fin N → X) (Fin N → Y) (Fin N → Z) :=
  fun x y z => ∏ j, B j (x j) (y j) (z j)

/-- A word specifies which branch occupies each tensor position. -/
def wordBranch {s N : ℕ} (A : Fin s → Tensor Coeff X Y Z)
    (w : TagWords.Word s N) :
    Tensor Coeff (Fin N → X) (Fin N → Y) (Fin N → Z) :=
  tensorWord (fun j => A (w j))

/-- Put a word of labels and a word of coordinates back into coordinate pairs. -/
def joinCoordinates (N : ℕ) (ι U : Type*) :
    ((Fin N → ι) × (Fin N → U)) ≃ (Fin N → ι × U) where
  toFun p j := (p.1 j, p.2 j)
  invFun f := (fun j => (f j).1, fun j => (f j).2)
  left_inv p := by
    rcases p with ⟨a, b⟩
    rfl
  right_inv f := by
    funext j
    exact Prod.eta (f j)

/-- Regrouping the second and third coordinates of the full tensor power
produces exactly the shared tensor of word branches. -/
theorem power_shared_pullback {s N : ℕ} (A : Fin s → Tensor Coeff X Y Z) :
    Tensor.pullback (Equiv.refl (Fin N → X))
      (joinCoordinates N (Fin s) Y) (joinCoordinates N (Fin s) Z)
      (Tensor.power (Separation.shared A) N) = sharedLabels (wordBranch A) := by
  classical
  funext x y z
  by_cases h : y.1 = z.1
  · simp only [Tensor.pullback, Equiv.refl_apply, Tensor.power,
      sharedLabels, ite_eq_left h, wordBranch, tensorWord]
    apply Finset.prod_congr rfl
    intro j hj
    simp [Separation.shared, joinCoordinates, congrFun h j]
  · have hex : ∃ j, y.1 j ≠ z.1 j := by
      by_contra hnone
      apply h
      funext j
      by_contra hj
      exact hnone ⟨j, hj⟩
    obtain ⟨j, hj⟩ := hex
    simp only [Tensor.pullback, Equiv.refl_apply, Tensor.power,
      sharedLabels, ite_eq_right h]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [Separation.shared, joinCoordinates, hj]

section Restriction

variable [Fintype X] [Fintype Y] [Fintype Z]

/-- The regrouping is implemented by three actual coordinate pullbacks. -/
theorem restricts_power_shared_words {s N : ℕ}
    (A : Fin s → Tensor Coeff X Y Z) :
    CoefficientTensor.Restricts (Tensor.power (Separation.shared A) N)
      (sharedLabels (wordBranch (N := N) A)) := by
  rw [← power_shared_pullback]
  exact CoefficientTensor.Restricts.pullback _ _ _ _

omit [Fintype X] [Fintype Y] [Fintype Z] in
/-- An injection on branch labels preserves the equality test between labels. -/
theorem shared_injective_pullback {ι κ : Type*}
    [DecidableEq ι] [DecidableEq κ]
    (A : ι → Tensor Coeff X Y Z) (e : κ → ι) (he : Function.Injective e) :
    Tensor.pullback id (fun y : κ × Y => (e y.1, y.2))
      (fun z : κ × Z => (e z.1, z.2)) (sharedLabels A) =
      sharedLabels (fun i => A (e i)) := by
  funext x y z
  by_cases h : y.1 = z.1
  · simp [Tensor.pullback, sharedLabels, h]
  · have h' : e y.1 ≠ e z.1 := fun h' => h (he h')
    simp [Tensor.pullback, sharedLabels, h, h']

/-- Selecting any set of matched labels is an actual local restriction. -/
theorem restricts_shared_injective {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (A : ι → Tensor Coeff X Y Z) (e : κ → ι) (he : Function.Injective e) :
    CoefficientTensor.Restricts (sharedLabels A) (sharedLabels (fun i => A (e i))) := by
  rw [← shared_injective_pullback A e he]
  exact CoefficientTensor.Restricts.pullback _ _ _ _

/-- This target uses the precise `Fin M` shared tensor accepted by the charged
separation construction. The label map may enumerate any selected word set. -/
theorem restricts_power_shared_selected {s N M : ℕ}
    (A : Fin s → Tensor Coeff X Y Z) (e : Fin M → TagWords.Word s N)
    (he : Function.Injective e) :
    CoefficientTensor.Restricts (Tensor.power (Separation.shared A) N)
      (Separation.shared (fun i => wordBranch A (e i))) := by
  have h := (restricts_power_shared_words A).trans
    (restricts_shared_injective (wordBranch A) e he)
  have heq : sharedLabels (fun i => wordBranch A (e i)) =
      Separation.shared (fun i => wordBranch A (e i)) := by
    funext x y z
    by_cases hlabel : y.1 = z.1 <;>
      simp [sharedLabels, Separation.shared, hlabel]
  rw [← heq]
  exact h

/-- Every finite enumeration of a count fiber provides the exact input needed
by charged separation, with multiplicity equal to the number of selected words. -/
theorem restricts_power_shared_fiber_enumeration {s N M : ℕ}
    (A : Fin s → Tensor Coeff X Y Z) (c : TagWords.CountVector s N)
    (e : Fin M ≃ {w // w ∈ TagWords.fiber c}) :
    CoefficientTensor.Restricts (Tensor.power (Separation.shared A) N)
      (Separation.shared (fun i => wordBranch A (e i).val)) := by
  exact restricts_power_shared_selected A (fun i => (e i).val)
    (Subtype.val_injective.comp e.injective)

end Restriction

/-- Split off the first tensor position, leaving every remaining coordinate. -/
def headTailCoordinates (N : ℕ) (U : Type*) :
    (Fin (N + 1) → U) ≃ U × (Fin N → U) where
  toFun f := (f 0, fun j => f j.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv f := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> rfl
  right_inv p := by
    rcases p with ⟨u, f⟩
    rfl

section Character

variable [Fintype X] [Fintype Y] [Fintype Z]

/-- The class of a coefficient tensor word is the product of the factor
classes. This is proved by actual invertible coordinate regroupings. -/
theorem ofTensor_tensorWord {N : ℕ} (B : Fin N → Tensor Coeff X Y Z) :
    TensorClass.ofTensor (tensorWord B) = ∏ j, TensorClass.ofTensor (B j) := by
  induction N with
  | zero =>
    rw [show (∏ j : Fin 0, TensorClass.ofTensor (B j)) = 1 by simp]
    change TensorClass.ofTensor (tensorWord B) =
      TensorClass.ofTensor TensorClass.unitTensor
    have heq : Tensor.pullback (Equiv.ofUnique (Fin 0 → X) PUnit)
        (Equiv.ofUnique (Fin 0 → Y) PUnit) (Equiv.ofUnique (Fin 0 → Z) PUnit)
        TensorClass.unitTensor = tensorWord B := by
      funext x y z
      simp [Tensor.pullback, tensorWord, TensorClass.unitTensor]
    rw [← heq]
    exact TensorClass.ofTensor_pullback_equiv _ _ _ _
  | succ N ih =>
    rw [Fin.prod_univ_succ, ← ih (fun j => B j.succ), TensorClass.ofTensor_mul]
    have heq : Tensor.pullback (headTailCoordinates N X)
        (headTailCoordinates N Y) (headTailCoordinates N Z)
        (Tensor.product (B 0) (tensorWord (fun j => B j.succ))) = tensorWord B := by
      funext x y z
      simp [Tensor.pullback, Tensor.product, tensorWord, headTailCoordinates,
        Fin.prod_univ_succ]
    rw [← heq]
    exact TensorClass.ofTensor_pullback_equiv _ _ _ _

/-- A character evaluates a word branch as the finite product of the values
of the chosen branches. There is no separate multiplicativity assumption. -/
theorem map_wordBranch (f : TensorClass.Character) {s N : ℕ}
    (A : Fin s → Tensor Coeff X Y Z) (w : TagWords.Word s N) :
    f (TensorClass.ofTensor (wordBranch A w)) =
      TagWords.wordWeight (fun i => f (TensorClass.ofTensor (A i))) w := by
  unfold wordBranch TagWords.wordWeight
  rw [ofTensor_tensorWord]
  exact map_prod f.toHom _ _

/-- Every word in a fixed count fiber has the same character value. -/
theorem map_wordBranch_of_mem_fiber (f : TensorClass.Character) {s N : ℕ}
    (A : Fin s → Tensor Coeff X Y Z) {c : TagWords.CountVector s N}
    {w : TagWords.Word s N} (hw : w ∈ TagWords.fiber c) :
    f (TensorClass.ofTensor (wordBranch A w)) =
      TagWords.countWeight (fun i => f (TensorClass.ofTensor (A i))) c := by
  rw [map_wordBranch]
  exact TagWords.wordWeight_eq_of_mem_fiber _ hw

end Character

end Unification.OmegaNetworks.Circuit.Upper.TagTensorWords

open Unification.OmegaNetworks.Circuit Unification.OmegaNetworks.States

/-!
# The exact finite-word character inequality

Every count fiber is selected by actual local coordinate maps from a tensor
power of the original shared-input tensor.  Charged separation is then applied
to that finite fiber.  This is the tensor input to the later scalar limit;
neither the separation nor the word restriction is an assumption here.
-/

noncomputable section

open scoped BigOperators NNReal
open Unification.OmegaNetworks.Triples

namespace Unification.OmegaNetworks.Circuit.Upper.TensorClass

theorem Character.one_le_of_tensor_ne_zero (f : Character)
    {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (T : Tensor Coeff X Y Z) (hT : T ≠ 0) : 1 ≤ f (ofTensor T) := by
  have h := f.monotone' (ofTensor_le
    (CoefficientTensor.nonzero_restricts_natTensor_one hT))
  have hunit : ofTensor (CoefficientTensor.natTensor 1) = (1 : TensorClass) := by
    simpa only [Nat.cast_one] using (natCast_eq_ofTensor_natTensor 1).symm
  calc
    1 = f.toHom (ofTensor (CoefficientTensor.natTensor 1)) := by
      rw [hunit]
      exact f.toHom.map_one.symm
    _ ≤ f.toHom (ofTensor T) := h

/-- The original word-fiber cost, including the fixed factor five.  The
polynomial number of possible count vectors has not yet been removed. -/
theorem Character.tag_count_fiber (f : Character)
    {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    {s N : ℕ} (A : Fin s → Tensor Coeff X Y Z)
    (c : TagWords.CountVector s N) (hc : 0 < (TagWords.fiber c).card) :
    ((TagWords.fiber c).card : ℝ) ^ f.pX *
        TagWords.countWeight (fun i => (f (ofTensor (A i)) : ℝ)) c ≤
      5 * (f (ofTensor (Separation.shared A)) : ℝ) ^ N := by
  classical
  let M := (TagWords.fiber c).card
  let e : Fin M ≃ {w // w ∈ TagWords.fiber c} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (TagWords.fiber c))).symm
  let B := fun i : Fin M => TagTensorWords.wordBranch A (e i).val
  let C : ℝ≥0 := TagWords.countWeight (fun i => f (ofTensor (A i))) c
  have hvalue : ∀ i, f (ofTensor (B i)) = C := by
    intro i
    exact TagTensorWords.map_wordBranch_of_mem_fiber f A (e i).property
  have hsep := f.charged_separation_equal hc B C hvalue
  have hselect := TagTensorWords.restricts_power_shared_fiber_enumeration A c e
  have hmono : f (ofTensor (Separation.shared B)) ≤
      (f (ofTensor (Separation.shared A))) ^ N := by
    have h := f.monotone' (ofTensor_le hselect)
    simpa only [Character.map_power_tensor] using h
  have hfinite : C * f (dotX M) ≤
      5 * (f (ofTensor (Separation.shared A))) ^ N :=
    hsep.trans (mul_le_mul_of_nonneg_left hmono (by norm_num))
  have hreal : (C : ℝ) * f.dotXValue M ≤
      5 * (f (ofTensor (Separation.shared A)) : ℝ) ^ N := by
    exact_mod_cast hfinite
  rw [f.dotXValue_eq_rpow M (Nat.succ_le_iff.mpr hc)] at hreal
  have hC : (C : ℝ) =
      TagWords.countWeight (fun i => (f (ofTensor (A i)) : ℝ)) c := by
    simp [C, TagWords.countWeight]
  rw [hC, mul_comm] at hreal
  exact hreal

end Unification.OmegaNetworks.Circuit.Upper.TensorClass

/-!
# Optimizing the finite-fiber tag bound

The hypothesis here is the numeric inequality for each actual nonempty word
fiber. Its tensor-theoretic proof belongs to the restriction construction.
Taking roots of the letter weights makes the largest fiber capture the desired
sum. The remaining count of possible fibers is only polynomial in the power.
-/

noncomputable section

open scoped BigOperators

namespace Unification.OmegaNetworks.States

/-- A real power distributes over a finite product of nonnegative factors. -/
theorem finset_prod_rpow_nonneg {ι : Type*} (t : Finset ι) (a : ι → ℝ)
    (p : ℝ) (ha : ∀ i ∈ t, 0 ≤ a i) :
    (∏ i ∈ t, a i) ^ p = ∏ i ∈ t, (a i) ^ p := by
  classical
  revert ha
  induction t using Finset.induction_on with
  | empty => intro ha; simp
  | @insert i t hi ih =>
      intro ha
      have hai : 0 ≤ a i := ha i (Finset.mem_insert_self i t)
      have hat : ∀ j ∈ t, 0 ≤ a j :=
        fun j hj => ha j (Finset.mem_insert_of_mem hj)
      rw [Finset.prod_insert hi, Finset.prod_insert hi,
        Real.mul_rpow hai (Finset.prod_nonneg hat), ih hat]

/-- Powering a count weight is equivalent to powering its letter weights. -/
theorem countWeight_rpow {s N : ℕ} (a : Fin s → ℝ)
    (ha : ∀ i, 0 ≤ a i) (v : TagWords.CountVector s N) (p : ℝ) :
    (TagWords.countWeight a v) ^ p =
      TagWords.countWeight (fun i => (a i) ^ p) v := by
  classical
  unfold TagWords.countWeight
  rw [finset_prod_rpow_nonneg Finset.univ _ p
    (fun i _ => pow_nonneg (ha i) (v i).val)]
  apply Finset.prod_congr rfl
  intro i _
  exact (Real.rpow_pow_comm (ha i) p (v i).val).symm

/-- Optimized tag inequality from the finite-fiber inequalities. The constant
`5` and the polynomial number of possible count vectors disappear in the
tensor-power limit. The premise uses each fiber's actual finite cardinality. -/
theorem tag_optimized_of_fiber_bounds
    {s : ℕ} (hs : 0 < s) (p : ℝ) (hp : 0 < p)
    (c : Fin s → ℝ) (hc : ∀ i, 0 < c i) (x : ℝ) (hx : 0 ≤ x)
    (hfinite : ∀ N : ℕ, 1 ≤ N → ∀ v : TagWords.CountVector s N,
      0 < (TagWords.fiber v).card →
      ((TagWords.fiber v).card : ℝ) ^ p * TagWords.countWeight c v ≤
        5 * x ^ N) :
    (∑ i, (c i) ^ (1 / p)) ^ p ≤ x := by
  classical
  let a : Fin s → ℝ := fun i => (c i) ^ (1 / p)
  have ha : ∀ i, 0 < a i := fun i => Real.rpow_pos_of_pos (hc i) _
  have haroot : ∀ i, (a i) ^ p = c i := by
    intro i
    simpa only [a, one_div] using Real.rpow_inv_rpow (hc i).le hp.ne'
  have hasum : 0 < ∑ i, a i := by
    let i₀ : Fin s := ⟨0, hs⟩
    exact (ha i₀).trans_le
      (Finset.single_le_sum (fun i _ => (ha i).le) (Finset.mem_univ i₀))
  apply le_of_pow_le_polynomial_mul_pow x ((∑ i, a i) ^ p) 5 ((s : ℝ) * p)
    hx (Real.rpow_nonneg hasum.le _) (by norm_num) (by positivity)
  intro N hN
  obtain ⟨v, hv, havg⟩ :=
    TagWords.exists_nonempty_fiberMass_ge_average (N := N) a hasum
  have hcount : 0 ≤ TagWords.countWeight a v :=
    Finset.prod_nonneg (fun i _ => pow_nonneg (ha i).le (v i).val)
  have hmass : 0 ≤ TagWords.fiberMass a v :=
    mul_nonneg (Nat.cast_nonneg _) hcount
  have hraw : (∑ i, a i) ^ N ≤
      ((N : ℝ) + 1) ^ s * TagWords.fiberMass a v := by
    have hden : 0 < ((N : ℝ) + 1) ^ s := by positivity
    simpa only [mul_comm] using (div_le_iff₀ hden).mp havg
  have hmasspow : (TagWords.fiberMass a v) ^ p =
      ((TagWords.fiber v).card : ℝ) ^ p * TagWords.countWeight c v := by
    unfold TagWords.fiberMass
    rw [Real.mul_rpow (Nat.cast_nonneg _) hcount,
      countWeight_rpow a (fun i => (ha i).le) v p]
    simp_rw [haroot]
  have hbound : (TagWords.fiberMass a v) ^ p ≤ 5 * x ^ N := by
    rw [hmasspow]
    exact hfinite N hN v (Finset.card_pos.mpr hv)
  have hraise := Real.rpow_le_rpow (pow_nonneg hasum.le N) hraw hp.le
  have hdenpow : (((N : ℝ) + 1) ^ s) ^ p =
      ((N : ℝ) + 1) ^ ((s : ℝ) * p) :=
    (Real.rpow_natCast_mul (by positivity) s p).symm
  calc
    ((∑ i, a i) ^ p) ^ N = ((∑ i, a i) ^ N) ^ p :=
      Real.rpow_pow_comm hasum.le p N
    _ ≤ (((N : ℝ) + 1) ^ s * TagWords.fiberMass a v) ^ p := hraise
    _ = ((N : ℝ) + 1) ^ ((s : ℝ) * p) * (TagWords.fiberMass a v) ^ p := by
      rw [Real.mul_rpow (by positivity) hmass, hdenpow]
    _ ≤ ((N : ℝ) + 1) ^ ((s : ℝ) * p) * (5 * x ^ N) :=
      mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg (by positivity) _)
    _ = 5 * ((N : ℝ) + 1) ^ ((s : ℝ) * p) * x ^ N := by ring

end Unification.OmegaNetworks.States

open Unification.OmegaNetworks.Circuit Unification.OmegaNetworks.States

/-!
# Optimized tagging for actual tensor characters

The finite count-fiber premise is discharged by the actual tensor restriction
and charged separation construction.  Only then is the polynomial number of
fibers removed.  No multinomial asymptotics or uncharged auxiliary tensor is
used.
-/

noncomputable section

open scoped BigOperators
open Unification.OmegaNetworks.Triples

namespace Unification.OmegaNetworks.Circuit.Upper.TensorClass

theorem Character.shared_tag_optimized_of_pos (f : Character)
    {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    {s : ℕ} (hs : 0 < s) (A : Fin s → Tensor Coeff X Y Z)
    (hA : ∀ i, 0 < (f (ofTensor (A i)) : ℝ)) (hp : 0 < f.pX) :
    (∑ i, (f (ofTensor (A i)) : ℝ) ^ (1 / f.pX)) ^ f.pX ≤
      (f (ofTensor (Separation.shared A)) : ℝ) := by
  apply States.tag_optimized_of_fiber_bounds hs f.pX hp
    (fun i => (f (ofTensor (A i)) : ℝ)) hA
    (f (ofTensor (Separation.shared A)) : ℝ)
    (f (ofTensor (Separation.shared A))).coe_nonneg
  intro N hN c hc
  exact f.tag_count_fiber A c hc

end Unification.OmegaNetworks.Circuit.Upper.TensorClass
