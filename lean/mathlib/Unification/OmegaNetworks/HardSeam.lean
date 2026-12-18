-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardInterpolation
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

section
/-! # Scaling, restriction and change of coefficients for pairing sums -/

namespace Unification.OmegaNetworks.Sphere

variable {α R S : Type*} [CommRing R] [CommRing S]

private theorem contract_scale_rows (c : R) (f g : α → R) (P : List α → R) (xs : List α) :
    contract (fun x => c * f x * g x) (fun t => (t.map f).prod * P t) xs =
      c * (xs.map f).prod * contract g P xs := by
  induction xs generalizing P with
  | nil => simp
  | cons x xs ih =>
    simp only [contract_cons, List.map_cons, List.prod_cons]
    simp only [mul_assoc (f x)]
    rw [contract_scale, ih (fun t => P (x :: t))]
    ring

/-- Every generator occurs exactly once in each pairing monomial. -/
theorem wick_scale_rows (k : α → α → R) (f : α → R) (xs : List α) :
    wick (fun x y => f x * f y * k x y) xs = (xs.map f).prod * wick k xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      simp only [List.length_cons] at hn
      rw [wick_cons, wick_cons, List.map_cons, List.prod_cons, ← contract_scale_rows]
      apply contract_congr
      intro ys hy
      exact ih ys.length (by omega) ys rfl

private theorem contract_eq_on (f g : α → R) (P : List α → R) (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) : contract f P xs = contract g P xs := by
  induction xs generalizing P with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    rw [contract_cons, contract_cons, h.1, ih _ h.2]

theorem wick_eq_on (k l : α → α → R) (xs : List α)
    (h : ∀ x ∈ xs, ∀ y ∈ xs, k x y = l x y) : wick k xs = wick l xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.length_cons] at hn
      have head (z : α) (hz : z ∈ xs) : k x z = l x z := h x (by simp) z (by simp [hz])
      rw [wick_cons, wick_cons, contract_eq_on _ _ _ _ head]
      apply contract_sublist_congr
      intro ys hy he
      apply ih ys.length (by omega) ys _ rfl
      intro y h₁ z h₂
      exact h y (List.mem_cons_of_mem _ (hy.subset h₁)) z (List.mem_cons_of_mem _ (hy.subset h₂))

private theorem contract_hom (f : R →+* S) (g : α → R) (P : List α → R) (xs : List α) :
    f (contract g P xs) = contract (fun x => f (g x)) (fun t => f (P t)) xs := by
  induction xs generalizing P with
  | nil => simp
  | cons x xs ih => rw [contract_cons, contract_cons, map_sub, map_mul, ih]

theorem wick_hom (f : R →+* S) (k : α → α → R) (xs : List α) :
    f (wick k xs) = wick (fun x y => f (k x y)) xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      simp only [List.length_cons] at hn
      rw [wick_cons, wick_cons, contract_hom]
      apply contract_congr
      intro ys hy
      exact ih ys.length (by omega) ys rfl

end Unification.OmegaNetworks.Sphere
end

section
/-!
# Number of states at bounded energy

Energy is doubled. Distinct modes give a finite subset of a rectangle.
Bounding the generating function of its powerset avoids infinite products.
-/

namespace Unification.OmegaNetworks.Sphere

open Finset Real

abbrev LevelLE (r e : ℕ) := {w : Wedge r // energy w.val ≤ e}

variable {r e : ℕ}

private def modes (r e : ℕ) : Finset (Mode r) := univ ×ˢ range e

private def used (w : LevelLE r e) := w.val.val.toFinset

private theorem used_mem (w : LevelLE r e) : used w ∈ (modes r e).powerset := by
  rw [mem_powerset]
  intro i hi
  have h : 2 * i.2 + 1 ≤ energy w.val.val :=
    List.le_sum_of_mem (List.mem_map_of_mem (List.mem_toFinset.mp hi))
  have := w.property
  simp only [modes, mem_product, mem_univ, true_and, mem_range]
  omega

theorem Wedge.toFinset_injective : Function.Injective (fun w : Wedge r => w.val.toFinset) := by
  intro x y h
  apply Subtype.ext
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => (asymm h₁ h₂).elim) x.property y.property
  apply (List.perm_ext_iff_of_nodup x.nodup y.nodup).mpr
  intro i
  exact List.mem_toFinset.symm.trans ((congrArg (i ∈ ·) h).to_iff.trans List.mem_toFinset)

private theorem used_inj : Function.Injective (used (r := r) (e := e)) :=
  fun _ _ h => Subtype.ext (Wedge.toFinset_injective h)

noncomputable instance (r e : ℕ) : Fintype (LevelLE r e) :=
  Fintype.ofInjective (fun w => (⟨used w, used_mem w⟩ : ↥(modes r e).powerset))
    (fun _ _ h => used_inj (congrArg Subtype.val h))

private noncomputable def weightFromDimension (t : ℝ) (j : ℕ) := exp (-t * (2 * j + 1))

private theorem weight_prod (t : ℝ) (w : LevelLE r e) :
    ∏ i ∈ used w, weightFromDimension t i.2 = exp (-t * energy w.val.val) := by
  unfold weightFromDimension
  rw [← exp_sum, ← mul_sum]
  have he := List.sum_toFinset (fun i : Mode r => 2 * i.2 + 1) w.val.nodup
  change ∑ i ∈ used w, (2 * i.2 + 1) = energy w.val.val at he
  rw [← he]
  push_cast
  rfl

private theorem partition_bound (r e : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Fintype.card (LevelLE r e) * exp (-t * e) ≤
      ∏ i ∈ modes r e, (1 + weightFromDimension t i.2) := by
  classical
  let g (a : Finset (Mode r)) := ∏ i ∈ a, weightFromDimension t i.2
  calc
    _ = ∑ _w : LevelLE r e, exp (-t * e) := by simp
    _ ≤ ∑ w : LevelLE r e, g (used w) := by
      apply sum_le_sum
      intro w _
      rw [show g (used w) = _ from weight_prod t w]
      exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr w.property) (neg_nonpos.mpr ht))
    _ = ∑ a ∈ (univ : Finset (LevelLE r e)).image used, g a :=
      (sum_image used_inj.injOn).symm
    _ ≤ ∑ a ∈ (modes r e).powerset, g a := by
      apply sum_le_sum_of_subset_of_nonneg
      · rintro _ ha
        obtain ⟨w, _, rfl⟩ := mem_image.mp ha
        exact used_mem w
      · intro a _ _
        exact prod_nonneg (fun _ _ => exp_nonneg _)
    _ = _ := (prod_one_add _).symm

/-- The exponential weights for one species are bounded by a telescoping sum. -/
private theorem sum_weight (e : ℕ) {t : ℝ} (ht : 0 < t) :
    ∑ j ∈ range e, weightFromDimension t j ≤ 1 / t := by
  apply (le_div_iff₀ ht).mpr
  rw [sum_mul]
  let f (j : ℕ) := exp (-t * j)
  calc
    _ ≤ ∑ j ∈ range e, (f j - f (j + 1)) := by
      apply sum_le_sum
      intro j _
      have h₁ : weightFromDimension t j ≤ f (j + 1) := by
        apply exp_le_exp.mpr
        apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ht.le)
        push_cast
        linarith
      have h₂ : f (j + 1) * exp t = f j := by
        unfold f
        rw [← exp_add]
        congr 1
        push_cast
        ring
      calc
        _ ≤ f (j + 1) * t := mul_le_mul_of_nonneg_right h₁ ht.le
        _ ≤ f (j + 1) * (exp t - 1) :=
          mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr (add_one_le_exp t)) (exp_nonneg _)
        _ = _ := by rw [mul_sub, h₂, mul_one]
    _ = f 0 - f e := sum_range_sub' _ _
    _ ≤ 1 := by simp [f, exp_nonneg]

private theorem card_bound (r e : ℕ) {t : ℝ} (ht : 0 < t) :
    Fintype.card (LevelLE r e) ≤ exp (r / t + t * e) := by
  rw [exp_add, ← div_le_iff₀ (exp_pos _), div_eq_mul_inv, ← exp_neg, ← neg_mul]
  calc
    _ ≤ ∏ i ∈ modes r e, (1 + weightFromDimension t i.2) := partition_bound r e ht.le
    _ ≤ exp (∑ i ∈ modes r e, weightFromDimension t i.2) := by
      rw [exp_sum]
      apply prod_le_prod₀
      · intro i _; unfold weightFromDimension; positivity
      · intro i _; rw [add_comm]; exact add_one_le_exp _
    _ ≤ _ := by
      apply exp_le_exp.mpr
      rw [modes, sum_product]
      simpa [div_eq_mul_inv] using
        mul_le_mul_of_nonneg_left (sum_weight e ht) (Nat.cast_nonneg (α := ℝ) r)

/-- A uniform dimension bound for the direct sum through doubled energy `e`. -/
theorem card_levelLE (r e : ℕ) :
    Fintype.card (LevelLE r e) ≤ exp (2 * sqrt ((r : ℝ) * e)) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simpa [modes] using partition_bound 0 e (le_refl 0)
  rcases eq_or_ne e 0 with rfl | he
  · simpa [modes] using partition_bound r 0 (le_refl 0)
  let z := sqrt ((r : ℝ) * e)
  have hz : 0 < z := by unfold z; positivity
  have he' : (0 : ℝ) < e := by positivity
  have hsq : z ^ 2 = (r : ℝ) * e := sq_sqrt (by positivity)
  have h : (r : ℝ) / (z / e) = z := by
    rw [div_div_eq_mul_div, ← hsq, pow_two, mul_div_cancel_right₀ _ hz.ne']
  simpa only [h, div_mul_cancel₀ _ he'.ne', ← two_mul] using
    card_bound r e (div_pos hz he')

abbrev Level (r e : ℕ) := {w : Wedge r // energy w.val = e}

def Level.include (r e : ℕ) : Level r e ↪ LevelLE r e :=
  ⟨fun w => ⟨w.val, w.property.le⟩,
    fun _ _ h => Subtype.ext (congrArg (fun x : LevelLE r e => x.val) h)⟩

noncomputable instance (r e : ℕ) : Fintype (Level r e) :=
  Fintype.ofInjective (Level.include r e) (Level.include r e).injective

theorem card_level (r e : ℕ) :
    Fintype.card (Level r e) ≤ exp (2 * sqrt ((r : ℝ) * e)) :=
  (Nat.cast_le.mpr (Fintype.card_le_of_injective _ (Level.include r e).injective)).trans
    (card_levelLE r e)

end Unification.OmegaNetworks.Sphere
end

section
/-!
# Interleaving copies of one level

Put the modes of each copy in their own residue class. Reversing the
class assignment makes the two total energies add to twice the target.
Keeping the lower one and one orientation bit is an injective encoding.
-/

namespace Unification.OmegaNetworks.Sphere
open Finset

private def ordered (s : Finset ℕ) : Wedge 1 :=
  ⟨(s.sort (· ≤ ·)).map (fun k => (0, k)), by
    rw [List.pairwise_map]
    simpa only [Prod.Lex.toLex_lt_toLex, lt_self_iff_false, true_and, false_or] using
      s.sortedLT_sort.pairwise⟩

private theorem ordered_injective : Function.Injective ordered := by
  intro x y h
  simpa [ordered, Function.comp_def] using
    congrArg (fun w : Wedge 1 => (w.val.map Prod.snd).toFinset) h

private theorem energy_ordered (s : Finset ℕ) : energy (ordered s).val = ∑ i ∈ s, (2 * i + 1) := by
  simp only [energy, ordered, List.map_map, Function.comp_def]
  rw [← List.sum_toFinset _ (s.sort_nodup _), sort_toFinset]

variable {m e : ℕ}

private abbrev Index (m : ℕ) := Sigma (fun _ : Fin m => Mode 1)

private def code (π : Equiv.Perm (Fin m)) (i : Index m) := m * i.2.2 + (π i.1).val

private theorem code_injective (π : Equiv.Perm (Fin m)) : Function.Injective (code π) := by
  rintro ⟨i, k⟩ ⟨j, l⟩ h
  change m * k.2 + (π i).val = m * l.2 + (π j).val at h
  have hi := (π i).isLt
  have hj := (π j).isLt
  have hij : i = j := π.injective (Fin.ext (by
    simpa only [Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using
      congrArg (· % m) h))
  have hkl : k = l := Prod.ext (Subsingleton.elim _ _) (by
    simpa only [Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj,
      add_zero] using congrArg (· / m) h)
  rw [hij, hkl]

private def positions (x : Fin m → Level 1 e) : Finset (Index m) :=
  univ.sigma fun i => (x i).val.val.toFinset

private def pack (π : Equiv.Perm (Fin m)) (x : Fin m → Level 1 e) : Wedge 1 :=
  ordered ((positions x).image (code π))

private theorem pack_injective (π : Equiv.Perm (Fin m)) : Function.Injective (pack (e := e) π) := by
  intro x y h
  have hp := image_injective (code_injective π) (ordered_injective h)
  funext i
  apply Subtype.ext
  apply Wedge.toFinset_injective
  ext k
  simpa only [positions, mem_sigma, mem_univ, true_and] using
    (congrArg (fun s : Finset (Index m) => ⟨i, k⟩ ∈ s) hp).to_iff

private theorem energy_pack (x : Fin m → Level 1 e) :
    energy (pack (.refl _) x).val + energy (pack Fin.revPerm x).val = 2 * (m ^ 2 * e) := by
  simp only [pack, energy_ordered, sum_image (code_injective _).injOn, ← sum_add_distrib]
  have he (j : Index m) : 2 * code (.refl _) j + 1 + (2 * code Fin.revPerm j + 1) =
      2 * m * (2 * j.2.2 + 1) := by
    have h : j.1.val + (Fin.revPerm j.1).val + 1 = m := by
      change j.1.val + (m - (j.1.val + 1)) + 1 = m
      have := j.1.isLt
      omega
    unfold code
    simp only [Equiv.refl_apply]
    nlinarith only [h]
  simp_rw [he]
  rw [← mul_sum, positions, sum_sigma]
  have h (i : Fin m) : ∑ k ∈ (x i).val.val.toFinset, (2 * k.2 + 1) = e := by
    rw [List.sum_toFinset _ (x i).val.nodup]
    exact (x i).property
  simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  ring

private def store (x : Fin m → Level 1 e) : Bool × LevelLE 1 (m ^ 2 * e) :=
  if h : energy (pack (.refl _) x).val ≤ m ^ 2 * e then (false, ⟨pack (.refl _) x, h⟩)
  else (true, ⟨pack Fin.revPerm x, by have := energy_pack x; omega⟩)

private theorem store_injective : Function.Injective (store (m := m) (e := e)) := by
  intro x y h
  unfold store at h
  split_ifs at h
  · exact pack_injective _ (congrArg (fun s => s.2.val) h)
  · cases congrArg Prod.fst h
  · cases congrArg Prod.fst h
  · exact pack_injective _ (congrArg (fun s => s.2.val) h)

theorem largest_level (b : ℕ) :
    ∃ g ≤ b, Fintype.card (LevelLE 1 b) ≤ (b + 1) * Fintype.card (Level 1 g) := by
  let f : LevelLE 1 b → (Σ i : Fin (b + 1), Level 1 i) :=
    fun x => ⟨⟨energy x.val.val, Nat.lt_succ_of_le x.property⟩, ⟨x.val, rfl⟩⟩
  have hf : Function.Injective f :=
    fun _ _ h => Subtype.ext (congrArg (fun x : (Σ i : Fin (b + 1), Level 1 i) => x.2.val) h)
  obtain ⟨j, _, hj⟩ := univ.exists_max_image (fun i : Fin (b + 1) => Fintype.card (Level 1 i))
    univ_nonempty
  refine ⟨j.val, by have := j.isLt; omega, (Fintype.card_le_of_injective f hf).trans ?_⟩
  rw [Fintype.card_sigma]
  simpa using sum_le_card_nsmul univ _ _ hj

/-- Amplification with a loss polynomial in the target energy. -/
theorem interleave_level (m e : ℕ) :
    ∃ g ≤ m ^ 2 * e, Fintype.card (Level 1 e) ^ m ≤ 2 * (m ^ 2 * e + 1) * Fintype.card (Level 1 g) := by
  obtain ⟨g, hg, hb⟩ := largest_level (m ^ 2 * e)
  refine ⟨g, hg, ?_⟩
  have hs := Fintype.card_le_of_injective _ (store_injective (m := m) (e := e))
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at hs
  rw [mul_assoc]
  exact hs.trans (Nat.mul_le_mul_left 2 hb)

end Unification.OmegaNetworks.Sphere
end

section
/-!
# Fixed-energy codes for station bits

For each bit use either the inner or outer pair of four consecutive modes.
The two choices have equal energy. This gives a quadratic energy bound at
a single integer level without partition asymptotics.
-/

namespace Unification.OmegaNetworks.Sphere

private theorem lex_one (a b : Mode 1) : toLex a < toLex b ↔ a.2 < b.2 := by
  rw [Prod.Lex.toLex_lt_toLex, Subsingleton.elim a.1 b.1]
  simp

private theorem length_bound (xs : List (Mode 1)) (n : ℕ)
    (h : xs.Pairwise fun a b => toLex a < toLex b) (hn : ∀ a ∈ xs, n ≤ a.2) :
    xs.length ^ 2 + 2 * n * xs.length ≤ energy xs := by
  induction xs generalizing n with
  | nil => simp [energy]
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp h
    have h₀ := hn a (by simp)
    have h₁ := ih (n + 1) hl (fun b hb => Nat.succ_le_of_lt
      (lt_of_le_of_lt h₀ ((lex_one a b).mp (ha b hb))))
    change (l.length + 1) ^ 2 + 2 * n * (l.length + 1) ≤ 2 * a.2 + 1 + energy l
    nlinarith only [h₀, h₁]

theorem Wedge.length_sq_le (w : Wedge 1) : w.val.length ^ 2 ≤ energy w.val := by
  simpa using length_bound w.val 0 w.property (by simp)

private def encode : ℕ → List Bool → List (Mode 1)
  | _, [] => []
  | j, b :: l =>
    (0, 4 * j + b.toNat) :: (0, 4 * j + 2 + (!b).toNat) :: encode (j + 1) l

private theorem encode_order (j : ℕ) (l : List Bool) :
    (∀ a ∈ encode j l, 4 * j ≤ a.2) ∧ (encode j l).Pairwise (fun a b => toLex a < toLex b) := by
  induction l generalizing j with
  | nil => simp [encode]
  | cons b l ih =>
    obtain ⟨hl, hp⟩ := ih (j + 1)
    have h₁ : b.toNat ≤ 1 := by cases b <;> decide
    have h₂ : (!b).toNat ≤ 1 := by cases b <;> decide
    simp only [encode, List.forall_mem_cons, List.pairwise_cons]
    refine ⟨⟨by omega, by omega, fun a ha => ?_⟩,
      ⟨by rw [lex_one]; omega, fun a ha => ?_⟩, fun a ha => ?_, hp⟩
    all_goals have := hl a ha
    · omega
    · rw [lex_one]; omega
    · rw [lex_one]; omega

private theorem encode_energy (j : ℕ) (l : List Bool) :
    energy (encode j l) = 8 * l.length ^ 2 + 16 * j * l.length := by
  induction l generalizing j with
  | nil => simp [encode, energy]
  | cons b l ih =>
    change 2 * (4 * j + b.toNat) + 1 + (2 * (4 * j + 2 + (!b).toNat) + 1 + energy (encode (j + 1) l)) = _
    rw [ih, List.length_cons]
    cases b <;> simp <;> ring

private theorem encode_injective (j : ℕ) : Function.Injective (encode j) := by
  intro l l' he
  induction l generalizing j l' with
  | nil => cases l' <;> simp_all [encode]
  | cons b l ih =>
    cases l' with
    | nil => simp [encode] at he
    | cons c l' =>
      simp only [encode, List.cons.injEq, Prod.mk.injEq, true_and] at he
      have : b = c := by cases b <;> cases c <;> simp_all
      rw [this, ih _ he.2.2]

/-- An explicit injection of `n` bits into a single-species level of
physical energy `4n²` (doubled energy `8n²`). -/
def bitCode (n : ℕ) : (Fin n → Bool) ↪ {w : Wedge 1 // energy w.val = 8 * n ^ 2} where
  toFun x := ⟨⟨encode 0 (List.ofFn x), (encode_order _ _).2⟩, by simp [encode_energy]⟩
  inj' _ _ h := List.ofFn_inj.mp (encode_injective 0 (congrArg (fun x => x.val.val) h))

private theorem encode_length (k : ℕ) (xs : List Bool) : (encode k xs).length = 2 * xs.length := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => simp only [encode, List.length_cons, ih]; omega

theorem bitCode_length {n : ℕ} (x : Fin n → Bool) : (bitCode n x).val.val.length = 2 * n := by
  change (encode 0 (List.ofFn x)).length = _
  rw [encode_length, List.length_ofFn]

private theorem encode_support (k : ℕ) (xs : List Bool) (j : Mode 1) (h : j ∈ encode k xs) :
    j.2 < 4 * (k + xs.length) := by
  induction xs generalizing k with
  | nil => simp [encode] at h
  | cons x xs ih =>
    simp only [encode, List.mem_cons] at h
    rcases h with rfl | rfl | h
    · cases x <;> simp; omega
    · cases x <;> simp <;> omega
    · have := ih _ h
      simp only [List.length_cons]
      omega

theorem bitCode_support {n : ℕ} (x : Fin n → Bool) (j : Mode 1) (h : j ∈ (bitCode n x).val.val) :
    j.2 < 4 * n := by
  simpa using encode_support 0 (List.ofFn x) j h

end Unification.OmegaNetworks.Sphere
end

/-!
# Weighted input and output positions for two-site fusion

At doubled energies `e,g` the positions have total weight
`√e + √g`. A slot of weight `t` can be isolated with a test
of doubled energy at most `(√e + √g) * t + 1`.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Width

abbrev Slot := Bool × Mode 1

/-- Input in wedge order, output in dual order. -/
def slots (a b : Wedge 1) : List Slot :=
  a.val.map (false, ·) ++ b.val.reverse.map (true, ·)

private theorem eq_wedge {a b : Wedge 1} (h : ∀ i, i ∈ a.val ↔ i ∈ b.val) : a = b := by
  apply Subtype.ext
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => (asymm h₁ h₂).elim) a.property b.property
  exact (List.perm_ext_iff_of_nodup a.nodup b.nodup).mpr h

theorem slots_inj {a b a' b' : Wedge 1} (h : (slots a b).Perm (slots a' b')) :
    a = a' ∧ b = b' := by
  constructor
  · apply eq_wedge
    intro i
    simpa [slots] using h.mem_iff (a := (false, i))
  · apply eq_wedge
    intro i
    simpa [slots] using h.mem_iff (a := (true, i))

theorem slots_nodup (a b : Wedge 1) : (slots a b).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨a.nodup.map (fun _ _ h => congrArg Prod.snd h),
    (List.nodup_reverse.mpr b.nodup).map (fun _ _ h => congrArg Prod.snd h), ?_⟩
  simp

variable (w : Bool → ℝ)

def weight (x : Slot) : ℝ := (2 * (x.2.2 : ℝ) + 1) / w x.1

def other (x : Slot) := ⌊(weight w x * w (!x.1) + 1) / 2⌋₊

def start (x : Slot) := if x.1 then x.2.2 else other w x

def order (x : Slot) := if x.1 then other w x else x.2.2

def cost (x : Slot) := 2 * (start w x + order w x) + 1

theorem weight_pos {x : Slot} (h : 0 < w x.1) : 0 < weight w x :=
  div_pos (by positivity) h

private theorem weight_mul {x : Slot} (h : 0 < w x.1) :
    weight w x * w x.1 = 2 * (x.2.2 : ℝ) + 1 := div_mul_cancel₀ _ h.ne'

theorem same {x y : Slot} (hx : 0 < w x.1) (hs : y.1 = x.1) (h : weight w y ≤ weight w x) :
    y.2.2 ≤ x.2.2 := by
  simp only [weight, hs, div_le_div_iff_of_pos_right hx] at h
  exact_mod_cast (show (y.2.2 : ℝ) ≤ x.2.2 by linarith)

theorem different {x y : Slot} (hy : 0 < w y.1) (hs : y.1 = !x.1)
    (h : weight w y ≤ weight w x) : y.2.2 < other w x := by
  have hl := mul_le_mul_of_nonneg_right h hy.le
  rw [weight_mul w hy, hs] at hl
  have hu := Nat.lt_floor_add_one ((weight w x * w (!x.1) + 1) / 2)
  unfold other
  exact_mod_cast (show (y.2.2 : ℝ) < ⌊(weight w x * w (!x.1) + 1) / 2⌋₊ by linarith)

private theorem cost_le (hw : ∀ i, 0 ≤ w i) {x : Slot} (hx : 0 < w x.1) :
    (cost w x : ℝ) ≤ (w false + w true) * weight w x + 1 := by
  have hother : (other w x : ℝ) ≤ (weight w x * w (!x.1) + 1) / 2 :=
    Nat.floor_le (by have := hw (!x.1); have := weight_pos w hx; positivity)
  have h := weight_mul w hx
  obtain ⟨_ | _, x⟩ := x <;> simp [cost, start, order] at * <;> linarith

private theorem cost_sum (hw : ∀ i, 0 ≤ w i) (xs : List Slot) (hx : ∀ x ∈ xs, 0 < w x.1) :
    ((xs.map (cost w)).sum : ℝ) ≤ (w false + w true) * (xs.map (weight w)).sum + xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at hx
    have h := add_le_add (cost_le w hw hx.1) (ih hx.2)
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, List.length_cons, Nat.cast_one, mul_add]
    linarith

private theorem side_sum (i : Bool) (xs : List (Mode 1)) :
    ((xs.map (i, ·)).map (weight w)).sum = energy xs / w i := by
  induction xs with
  | nil => simp [energy]
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, ih]
    simp [weight, energy, add_div]

variable (a b : Wedge 1) (ha : w false = Real.sqrt (energy a.val))
    (hb : w true = Real.sqrt (energy b.val))

include ha hb

theorem slots_valid (x : Slot) (hx : x ∈ slots a b) : 0 < w x.1 := by
  have pos (s : List (Mode 1)) (i : Mode 1) (hi : i ∈ s) : 0 < Real.sqrt (energy s) := by
    have hm : 2 * i.2 + 1 ≤ energy s := List.le_sum_of_mem (List.mem_map_of_mem hi)
    exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  simp only [slots, List.mem_append, List.mem_map, List.mem_reverse] at hx
  rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · rw [ha]; exact pos _ _ hi
  · rw [hb]; exact pos _ _ hi

theorem slots_weight : ((slots a b).map (weight w)).sum = w false + w true := by
  have he (x : ℕ) : (x : ℝ) / Real.sqrt x = Real.sqrt x := by
    by_cases h : x = 0
    · simp [h]
    · rw [div_eq_iff (by positivity)]
      exact (Real.mul_self_sqrt (by positivity)).symm
  simp only [slots, List.map_append, List.sum_append, side_sum, ha, hb,
    show energy b.val.reverse = energy b.val by simp [energy], he]

theorem slots_cost : (((slots a b).map (cost w)).sum : ℝ) ≤
    (w false + w true) ^ 2 + (w false + w true) := by
  have hp (i : Bool) : 0 ≤ w i := by cases i <;> simp [ha, hb]
  have h := cost_sum w hp _ (slots_valid w a b ha hb)
  rw [slots_weight w a b ha hb, ← pow_two] at h
  refine h.trans (add_le_add_right ?_ _)
  have len (z : Wedge 1) : (z.val.length : ℝ) ≤ Real.sqrt (energy z.val) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    exact_mod_cast z.length_sq_le
  simpa [slots, ha, hb] using add_le_add (len a) (len b)

end Unification.OmegaNetworks.Sphere.Width
end

section
/-!
# Sharp common growth rate for one-species levels

The supremum of the normalized log dimensions is finite and positive.
Interleaving a fixed level approaching this supremum works at every
sufficiently large target width, with only logarithmic loss.
-/

namespace Unification.OmegaNetworks.Sphere
open Real Filter

private noncomputable def rate (e : ℕ) : ℝ := log (Fintype.card (Level 1 e)) / sqrt e

noncomputable def entropy : ℝ := sSup (Set.range rate)

private theorem coarse (e : ℕ) : log (Fintype.card (Level 1 e)) ≤ 2 * sqrt e := by
  by_cases h : Fintype.card (Level 1 e) = 0
  · simp [h]
  · apply (log_le_iff_le_exp (by exact_mod_cast Nat.pos_of_ne_zero h)).mpr
    simpa using card_level 1 e

private theorem rate_bdd : BddAbove (Set.range rate) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨e, rfl⟩
  by_cases h : e = 0
  · simp [rate, h]
  · exact (div_le_iff₀ (by positivity)).mpr (coarse e)

theorem entropy_pos : 0 < entropy := by
  have h : 1 < Fintype.card (Level 1 8) := by
    have hb := Fintype.card_le_of_injective (bitCode 1) (bitCode 1).injective
    change 2 ≤ Fintype.card (Level 1 8)
    simpa [Fintype.card_fun] using hb
  have hr : 0 < rate 8 := div_pos (log_pos (by exact_mod_cast h)) (by positivity)
  exact hr.trans_le (le_csSup rate_bdd (Set.mem_range_self 8))

theorem entropy_bound (e : ℕ) : log (Fintype.card (Level 1 e)) ≤ entropy * sqrt e := by
  by_cases h : e = 0
  · simpa [h] using coarse e
  · exact (div_le_iff₀ (by positivity)).mp (le_csSup rate_bdd (Set.mem_range_self e))

theorem card_levelLE_exp (e : ℕ) :
    (Fintype.card (LevelLE 1 e) : ℝ) ≤ (e + 1) * exp (entropy * sqrt e) := by
  obtain ⟨g, hg, hb⟩ := largest_level e
  calc
    _ ≤ ((e : ℝ) + 1) * Fintype.card (Level 1 g) := by exact_mod_cast hb
    _ ≤ ((e : ℝ) + 1) * exp (entropy * sqrt g) := by
      gcongr
      exact le_exp_of_log_le (entropy_bound g)
    _ ≤ _ := by have := entropy_pos; gcongr

private theorem negligible (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, C + log (2 * (t ^ 2 + 1)) ≤ ε * t := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (2 * (C + log 4) / ε),
    isLittleO_log_id_atTop.bound (by positivity : 0 < ε / 4)] with t ht hc hl
  rw [div_le_iff₀ hε] at hc
  have h : log (2 * (t ^ 2 + 1)) ≤ log 4 + 2 * log t := by
    calc
      _ ≤ log (4 * t ^ 2) := log_le_log (by positivity) (by nlinarith)
      _ = _ := by rw [log_mul (by norm_num) (by positivity), log_pow]; norm_num
  simp only [id_eq, norm_eq_abs, abs_of_nonneg (log_nonneg ht), abs_of_nonneg (by linarith : 0 ≤ t)]
    at hl
  linarith

private theorem entropy_reaches {a : ℝ} (ha : 0 < a) (ha' : a < entropy) :
    ∀ᶠ t : ℝ in atTop, ∃ e : ℕ, (e : ℝ) ≤ t ^ 2 ∧ a * t ≤ log (Fintype.card (Level 1 e)) := by
  obtain ⟨_, ⟨e, rfl⟩, he⟩ := exists_lt_of_lt_csSup (Set.range_nonempty rate) ha'
  have hpos : 0 < rate e := ha.trans he
  have he0 : e ≠ 0 := by rintro rfl; simp [rate] at hpos
  have hs : 0 < sqrt (e : ℝ) := by positivity
  have hrate : rate e * sqrt e = log (Fintype.card (Level 1 e)) := div_mul_cancel₀ _ hs.ne'
  have hn : 0 < Fintype.card (Level 1 e) := by
    by_contra! h
    have : Fintype.card (Level 1 e) = 0 := by omega
    simp [rate, this] at hpos
  filter_upwards [eventually_ge_atTop 0,
    negligible (log (Fintype.card (Level 1 e))) (rate e - a) (sub_pos.mpr he)] with t ht hl
  let m := ⌊t / sqrt e⌋₊
  have hu : (m : ℝ) * sqrt e ≤ t := (le_div_iff₀ hs).mp (Nat.floor_le (by positivity))
  have hv : t ≤ ((m : ℝ) + 1) * sqrt e := (div_le_iff₀ hs).mp (Nat.lt_floor_add_one _).le
  have hb : (m : ℝ) ^ 2 * e ≤ t ^ 2 := by
    rw [← sq_sqrt (Nat.cast_nonneg e), ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hu _
  obtain ⟨g, hg, hdim⟩ := interleave_level m e
  refine ⟨g, le_trans (by exact_mod_cast hg) hb, ?_⟩
  have hng : 0 < Fintype.card (Level 1 g) := by
    have := (pow_pos hn m).trans_le hdim
    exact Nat.pos_of_mul_pos_left this
  have hd : (Fintype.card (Level 1 e) : ℝ) ^ m ≤ 2 * (t ^ 2 + 1) * Fintype.card (Level 1 g) := by
    calc
      _ ≤ 2 * ((m : ℝ) ^ 2 * e + 1) * Fintype.card (Level 1 g) := by exact_mod_cast hdim
      _ ≤ _ := by gcongr
  have hlog := log_le_log (by positivity) hd
  rw [log_pow, log_mul (by positivity) (by positivity)] at hlog
  have hlow : rate e * t ≤ ((m : ℝ) + 1) * log (Fintype.card (Level 1 e)) := by
    rw [← hrate, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hv hpos.le
  linarith

/-- One level below any sufficiently large quadratic cutoff nearly attains
the common log-dimension bound at the scale of the cutoff. -/
theorem entropy_attained {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, ∃ e : ℕ, (e : ℝ) ≤ t ^ 2 ∧
      (entropy - δ) * t ≤ log (Fintype.card (Level 1 e)) := by
  let a := max (entropy - δ) (entropy / 2)
  have ha : 0 < a := (half_pos entropy_pos).trans_le (le_max_right _ _)
  have hb : a < entropy := max_lt (sub_lt_self _ hδ) (half_lt_self entropy_pos)
  filter_upwards [eventually_ge_atTop 0, entropy_reaches ha hb] with t ht h
  obtain ⟨e, he, hd⟩ := h
  exact ⟨e, he, (mul_le_mul_of_nonneg_right (le_max_left _ _) ht).trans hd⟩

end Unification.OmegaNetworks.Sphere
end

/-!
# Integral tests for the two-site fusion map

The test with parameters `a,d` represents the polynomial with integer exponents
`X^(-a-1) (1-X⁻¹)^d`. Its leading positions at zero and one have
indices `a` and `d` respectively.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Width

variable (R : Type*) [CommRing R]

def test (a d : ℕ) (y : Mark 1) : R :=
  ∑ f ∈ Finset.range (d + 1), (-1 : R) ^ f * d.choose f * pairing R (.origin, 0, a + f) y

theorem test_origin (a d : ℕ) (y : Mode 1) : test R a d (.origin, y) = 0 := by
  have he (m : ℕ) : pairing R (.origin, 0, m) (.origin, y) = 0 := by
    change (if 0 = y.1 then (0 : R) else 0) = _
    simp
  simp [test, he]

private theorem test_infinity (a d : ℕ) (y : Mode 1) (hy : y.2 ≤ a) :
    test R a d (.infinity, y) = if a = y.2 then 1 else 0 := by
  have he (m : ℕ) : pairing R (.origin, 0, m) (.infinity, y) =
      if m = y.2 then 1 else 0 := by
    change (if 0 = y.1 then (if m = y.2 then (1 : R) else 0) else 0) = _
    rw [ite_eq_left (Subsingleton.elim _ _)]
  unfold test
  rw [Finset.sum_eq_single 0]
  · simp [he]
  · intro b _ hb
    rw [he, ite_eq_right (by omega), mul_zero]
  · simp

private theorem test_middle (a d : ℕ) (y : Mode 1) (hy : y.2 ≤ d) :
    test R a d (.middle, y) = if d = y.2 then 1 else 0 := by
  have he (m : ℕ) : pairing R (.origin, 0, m) (.middle, y) =
      (-1 : R) ^ y.2 * (m + y.2).choose y.2 := by
    change (if 0 = y.1 then (-1 : R) ^ y.2 * (m + y.2).choose y.2 else 0) = _
    rw [ite_eq_left (Subsingleton.elim _ _)]
  have e : test R a d (.middle, y) = (-1 : R) ^ y.2 * ((-1) ^ d * (a + y.2).choose (d + a)) := by
    unfold test
    rw [← binom_difference, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    have h : (a + f + y.2).choose y.2 = (a + y.2 + f).choose (f + a) := by
      rw [← Nat.choose_symm (by omega : y.2 ≤ a + f + y.2)]
      congr 1 <;> omega
    rw [he, h]
    ring
  rw [e]
  by_cases h : d = y.2
  · rw [h, Nat.add_comm y.2 a, Nat.choose_self, Nat.cast_one, mul_one, ← mul_pow]
    simp
  · rw [ite_eq_right h, Nat.choose_eq_zero_of_lt (by omega : a + y.2 < d + a)]
    simp

def mark (x : Slot) : Mark 1 := (if x.1 then .infinity else .middle, x.2)

private theorem mode_eq (x y : Mode 1) : x = y ↔ x.2 = y.2 :=
  ⟨fun h => congrArg _ h, fun h => Prod.ext (Subsingleton.elim _ _) h⟩

/-- At equal or smaller weight only the designated slot survives. -/
theorem test_pivot (w : Bool → ℝ) (x y : Slot) (hx : 0 < w x.1) (hy : 0 < w y.1)
    (h : weight w y ≤ weight w x) :
    test R (start w x) (order w x) (mark y) = if x = y then 1 else 0 := by
  obtain ⟨_ | _, i⟩ := x <;> obtain ⟨_ | _, j⟩ := y
  · have := same w (y := (false, j)) hx rfl h
    simp [start, order, mark, test_middle _ _ _ _ this, mode_eq]
  · have hl := different w hy rfl h
    simp [start, order, mark, test_infinity _ _ _ _ hl.le, ne_of_gt hl]
  · have hl := different w hy rfl h
    simp [start, order, mark, test_middle _ _ _ _ hl.le, ne_of_gt hl]
  · have := same w (y := (true, j)) hx rfl h
    simp [start, order, mark, test_infinity _ _ _ _ this, mode_eq]

end Unification.OmegaNetworks.Sphere.Width
end

/-!
# Transposition at a seam

Evaluate fusion in the ordinary wedge basis by placing the output modes
last, in reverse order. Inversion negates each pairing. Reversing the
entire pairing list then cancels the signs pair by pair. This gives a single
integral lowering operator, with scalar one in every characteristic.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere

variable (R : Type*) [CommRing R] {r : ℕ}

def marks (c : Chart) (x : List (Mode r)) : List (Mark r) := x.map (c, ·)

/-- Matrix entry of the two-site fusion at offsets zero and one.
Contractions to the output block are the two translation coefficients.
Its reversed order gives the ordinary dual wedge pairing. -/
def fusion (a x b : List (Mode r)) : R :=
  wick (pairing R) (marks .origin a ++ marks .middle x ++ marks .infinity b.reverse)

theorem fusion_reflect (a x b : List (Mode r)) :
    fusion R a x b =
      wick (pairing R) (marks .origin b ++ marks .dual x.reverse ++ marks .infinity a.reverse) := by
  let l := marks .origin a ++ marks .middle x ++ marks .infinity b.reverse
  have he : (l.map reflect).reverse =
      marks .origin b ++ marks .dual x.reverse ++ marks .infinity a.reverse := by
    simp [l, marks, List.map_map, Function.comp_def, reflect, Chart.reflect]
  rw [← he, wick_reverse (pairing_skew R), wick_map]
  simp only [pairing_reflect, neg_neg]
  rfl

private theorem transform (x p : List (Mode r)) :
    ∃ g : Wedge r →₀ R,
      (∀ y ∈ g.support, energy y.val ≤ energy p + energy x ∧
        y.val.length = p.length + x.length) ∧
      ∀ a b : List (Mark r),
        wick (pairing R) (a ++ marks .middle p ++ marks .dual x ++ b) =
          Finsupp.linearCombination R
            (fun y : Wedge r => wick (pairing R) (a ++ marks .middle y.val ++ b)) g := by
  refine substitute_modes (pairing_skew R) (pairing_self R)
    (fun i => (.dual, i)) (fun i => (.middle, i)) (fun i => 2 * i.2 + 1) ?_ x p
  intro z
  refine ⟨Finset.range (z.2 + 1), lower R z.2, fun f => (z.1, f), ?_, pairing_lower R z⟩
  simp only [Finset.mem_range]
  omega

/-- Matrix coefficient with a superposition of middle states. -/
def entry (a b : Wedge r) : (Wedge r →₀ R) →ₗ[R] R :=
  Finsupp.linearCombination R (fun x => fusion R a.val x.val b.val)

/-- The same operator transposes every fusion matrix. Each output of a
basis input preserves exterior degree and weakly lowers energy. -/
theorem seam (r : ℕ) :
    ∃ S : (Wedge r →₀ R) →ₗ[R] (Wedge r →₀ R),
      (∀ x y : Wedge r, y ∈ (S (Finsupp.single x 1)).support →
        energy y.val ≤ energy x.val ∧ y.val.length = x.val.length) ∧
      ∀ a b : Wedge r, entry R a b = (entry R b a).comp S := by
  choose g hg he using fun x : Wedge r => transform R x.val.reverse []
  refine ⟨Finsupp.linearCombination R g, ?_, ?_⟩
  · intro x y hy
    simp only [Finsupp.linearCombination_single, one_smul] at hy
    simpa [energy] using hg x y hy
  · intro a b
    apply Finsupp.lhom_ext
    intro x t
    simp only [entry, LinearMap.comp_apply, Finsupp.linearCombination_single, map_smul]
    rw [fusion_reflect]
    simpa only [marks, List.map_nil, List.append_nil, fusion] using
      congrArg (t • ·) (he x (marks .origin b.val) (marks .infinity a.val.reverse))

end Unification.OmegaNetworks.Sphere
end

section
namespace Unification.OmegaNetworks.Sphere

/-- The empty wedge is the only state at zero energy. -/
def vac (r : ℕ) : Level r 0 := ⟨⟨[], by simp⟩, rfl⟩

theorem eq_vac {r : ℕ} (x : Level r 0) : x = vac r := by
  apply Subtype.ext
  apply Subtype.ext
  have h := x.2
  cases e : x.val.val with
  | nil => rfl
  | cons i s => simp [e, energy] at h

instance (r : ℕ) : Unique (Level r 0) where
  default := vac r
  uniq := eq_vac

end Unification.OmegaNetworks.Sphere
end

section
/-!
# Weighted slot selection

A test can pair only with its target or a strictly heavier slot. If the
available weight cannot exceed the target weight, every test in a
nonzero pairing monomial must occupy its target.
-/

namespace Unification.OmegaNetworks.Sphere

variable {α β R : Type*} [CommRing R]

theorem contract_skip (f : α → R) (P : List α → R) (s : β → α) (b : List β)
    (l : List α) (h : ∀ p y q, b = p ++ y :: q → f (s y) * P ((p ++ q).map s ++ l) = 0) :
    contract f P (b.map s ++ l) =
      (-1 : R) ^ b.length * contract f (fun xs => P (b.map s ++ xs)) l := by
  induction b generalizing P with
  | nil => simp
  | cons y b ih =>
    have hz := h [] y b rfl
    simp only [List.nil_append] at hz
    have e := ih (fun xs => P (s y :: xs))
      (fun p z q he => h (y :: p) z q (congrArg (y :: ·) he))
    simp only [List.map_cons, List.cons_append, contract_cons, hz, zero_sub, e,
      List.length_cons, pow_succ, mul_neg_one, neg_mul]

variable [DecidableEq β] (k : α → α → R) (t s : β → α) (w : β → ℝ) (valid : β → Prop)
    (hw : ∀ x, valid x → 0 < w x) (ht : ∀ x y, k (t x) (t y) = 0)
    (hp : ∀ x y, valid x → valid y → w y ≤ w x → k (t x) (s y) = if x = y then 1 else 0)

omit [DecidableEq β] in
include ht in
private theorem wick_test (x : β) (a b : List β) :
    wick k ((x :: a).map t ++ b.map s) =
      (-1 : R) ^ a.length * contract (k (t x)) (fun u => wick k (a.map t ++ u)) (b.map s) := by
  rw [List.map_cons, List.cons_append, wick_cons]
  exact contract_skip _ _ t a _ (fun _ _ _ _ => by rw [ht, zero_mul])

include hw ht hp in
private theorem nonzero_perm (a b : List β) (va : ∀ x ∈ a, valid x) (vb : ∀ x ∈ b, valid x)
    (le : (b.map w).sum ≤ (a.map w).sum) (ne : wick k (a.map t ++ b.map s) ≠ 0) :
    a.Perm b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y b =>
      have hy := hw y (vb y (by simp))
      have h : 0 ≤ (b.map w).sum := List.sum_nonneg (by
        simp only [List.forall_mem_map]
        exact fun z hz => (hw z (vb _ (by simp [hz]))).le)
      simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at le
      linarith
  | cons x a ih =>
    by_contra hn
    apply ne
    rw [wick_test k t s ht]
    have v : ∀ p y q, b = p ++ y :: q →
        k (t x) (s y) * wick k (a.map t ++ (p ++ q).map s) = 0 := by
      intro p y q e
      have perm : b.Perm (y :: (p ++ q)) := by rw [e]; exact List.perm_middle
      have bound : w y + ((p ++ q).map w).sum ≤ w x + (a.map w).sum := by
        rw [(perm.map w).sum_eq] at le
        exact le
      have vx := va x (by simp)
      have vy := vb y (perm.mem_iff.mpr (by simp))
      by_cases h : w y < w x
      · have he : x ≠ y := by rintro rfl; exact h.false
        rw [hp x y vx vy h.le, ite_eq_right he, zero_mul]
      by_cases h' : wick k (a.map t ++ (p ++ q).map s) = 0
      · rw [h', mul_zero]
      have e' : a.Perm (p ++ q) := ih _ (fun z hz => va z (by simp [hz]))
        (fun z hz => vb z (perm.mem_iff.mpr (by simp [hz]))) (by linarith) h'
      have he : x ≠ y := by
        rintro rfl
        exact hn ((e'.cons x).trans perm.symm)
      rw [hp x y vx vy (by linarith [(e'.map w).sum_eq]), ite_eq_right he, zero_mul]
    have h := contract_skip (k (t x)) (fun u => wick k (a.map t ++ u)) s b []
      (by simpa only [List.append_nil] using v)
    simp only [List.append_nil, contract_nil, mul_zero] at h
    rw [h, mul_zero]

include hw ht hp in
private theorem wick_diag (a : List β) (va : ∀ x ∈ a, valid x) (ha : a.Nodup) :
    wick k (a.map t ++ a.reverse.map s) = 1 := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    rw [List.nodup_cons] at ha
    rw [List.forall_mem_cons] at va
    rw [wick_test k t s ht, List.reverse_cons, List.map_append, List.map_singleton]
    have v : ∀ p y q, a.reverse = p ++ y :: q →
        k (t x) (s y) * wick k (a.map t ++ ((p ++ q).map s ++ [s x])) = 0 := by
      intro p y q e
      have perm : a.Perm (y :: (p ++ q)) := by
        apply (List.reverse_perm a).symm.trans
        rw [e]
        exact List.perm_middle
      have hy : y ∈ a := perm.mem_iff.mpr (by simp)
      by_cases h : w y ≤ w x
      · have he : x ≠ y := fun e => ha.1 (e ▸ hy)
        rw [hp x y va.1 (va.2 y hy) h, ite_eq_right he, zero_mul]
      let b := (p ++ q) ++ [x]
      have vb : ∀ z ∈ b, valid z := by
        intro z hz
        rcases List.mem_append.mp hz with h₁ | h₂
        · exact va.2 z (perm.mem_iff.mpr (.tail _ h₁))
        · exact (List.mem_singleton.mp h₂).symm ▸ va.1
      have bound : (b.map w).sum ≤ (a.map w).sum := by
        rw [(perm.map w).sum_eq]
        simp only [b, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
          List.map_nil, List.sum_nil]
        linarith
      have z : wick k (a.map t ++ b.map s) = 0 := by
        by_contra he
        have e' := nonzero_perm k t s w valid hw ht hp a b va.2 vb bound he
        exact ha.1 (e'.mem_iff.mpr (by simp [b]))
      simpa only [b, List.map_append, List.map_singleton, mul_zero] using congrArg (k (t x) (s y) * ·) z
    rw [contract_skip _ _ _ _ _ v, List.length_reverse, contract_cons, contract_nil,
      sub_zero, List.append_nil, hp x x va.1 va.1 le_rfl, ite_eq_left rfl, ih va.2 ha.2]
    simp [← mul_pow]

include hw ht hp in
/-- Under a total weight budget, triangular pairings select precisely
the target slot list. Reversing the tests cancels the pairing signs. -/
theorem wick_pivot (a b : List β) (va : ∀ x ∈ a, valid x) (vb : ∀ x ∈ b, valid x)
    (ha : a.Nodup) (hc : a.Perm b → a = b) (le : (b.map w).sum ≤ (a.map w).sum) :
    wick k (a.reverse.map t ++ b.map s) = if a = b then 1 else 0 := by
  have vr : ∀ x ∈ a.reverse, valid x := by simpa using va
  by_cases he : a = b
  · subst b
    simpa using wick_diag k t s w valid hw ht hp a.reverse vr ((List.reverse_perm a).nodup_iff.mpr ha)
  rw [ite_eq_right he]
  by_contra hn
  have e := nonzero_perm k t s w valid hw ht hp a.reverse b vr vb (by simpa using le) hn
  exact he (hc ((List.reverse_perm a).symm.trans e))

end Unification.OmegaNetworks.Sphere
end

section
/-!
# Wedge duality

Reversing the second list of modes gives the ordinary coordinate pairing
on the ordered wedge basis.
-/

namespace Unification.OmegaNetworks.Sphere

variable {α R : Type*} [CommRing R] {r : ℕ} {k : α → α → R}

private theorem contract_last (f : α → R) (P : List α → R) (p : List α) (y : α)
    (h : ∀ z ∈ p, f z = 0) :
    contract f P (p ++ [y]) = (-1 : R) ^ p.length * (f y * P p) := by
  induction p generalizing P with
  | nil => simp [contract_cons]
  | cons x p ih =>
    simp only [List.forall_mem_cons] at h
    rw [List.cons_append, contract_cons, h.1, zero_mul, zero_sub, ih _ h.2,
      List.length_cons, pow_succ, mul_neg_one, neg_mul]

/-- Only the last position can pair with the first. An odd residual
length contributes zero, so no sign survives. -/
theorem wick_last (x y : α) (p : List α) (h : ∀ z ∈ p, k x z = 0) :
    wick k (x :: (p ++ [y])) = k x y * wick k p := by
  rw [wick_cons, contract_last _ _ _ _ h]
  by_cases he : p.length % 2 = 1
  · rw [wick_odd he, mul_zero, mul_zero]
  · have e : Even p.length := ⟨p.length / 2, by omega⟩
    rw [e.neg_one_pow, one_mul]

theorem wick_unpaired (skew : ∀ x y, k y x = -k x y)
    (p s : List α) (x : α) (h : ∀ y ∈ p ++ s, k x y = 0) :
    wick k (p ++ x :: s) = 0 := by
  have e := wick_swap_blocks skew [] p [x] s
  simp only [List.nil_append, List.append_assoc, List.singleton_append] at e
  rw [e, List.cons_append, wick_cons, contract_vanish _ _ _ h, mul_zero]

theorem wick_dual (skew : ∀ x y, k y x = -k x y) (A B : Mode r → α)
    (hA : ∀ x y, k (A x) (A y) = 0) (hB : ∀ x y, k (B x) (B y) = 0)
    (hAB : ∀ x y, k (A x) (B y) = if x = y then 1 else 0)
    (a b : Wedge r) :
    wick k (a.val.map A ++ b.val.reverse.map B) = if a.val = b.val then 1 else 0 := by
  have left (x : Mode r) (a b : List (Mode r)) (hx : x ∉ b) :
      ∀ z ∈ a.map A ++ b.reverse.map B, k (A x) z = 0 := by
    simp only [List.forall_mem_append, List.forall_mem_map, List.mem_reverse]
    refine ⟨fun z _ => hA _ _, fun z hz => ?_⟩
    rw [hAB, ite_eq_right (show x ≠ z from fun e => hx (e ▸ hz))]
  have right (y : Mode r) (a b : List (Mode r)) (hy : y ∉ a) :
      wick k (a.map A ++ (y :: b).reverse.map B) = 0 := by
    rw [List.reverse_cons, List.map_append, List.map_singleton, ← List.append_assoc]
    apply wick_unpaired skew
    simp only [List.append_nil, List.forall_mem_append, List.forall_mem_map, List.mem_reverse]
    refine ⟨fun z hz => ?_, fun z _ => hB _ _⟩
    rw [skew, hAB, ite_eq_right (show z ≠ y from fun e => hy (e ▸ hz)), neg_zero]
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  change wick k (a.map A ++ b.reverse.map B) = if a = b then 1 else 0
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp
    | cons y b => rw [right _ _ _ (by simp)]; simp
  | cons x a ih =>
    cases b with
    | nil =>
      rw [List.map_cons, List.cons_append, wick_cons, contract_vanish _ _ _ (left _ _ _ (by simp))]
      simp
    | cons y b =>
      rw [List.pairwise_cons] at ha hb
      rcases lt_trichotomy (toLex x) (toLex y) with h | h | h
      · have hx : x ∉ y :: b := by
          simp only [List.mem_cons, not_or]
          exact ⟨fun e => h.ne (congrArg toLex e), fun e => h.asymm (hb.1 _ e)⟩
        rw [List.map_cons, List.cons_append, wick_cons, contract_vanish _ _ _ (left _ _ _ hx)]
        simp [show x ≠ y from fun e => hx (by simp [e])]
      · have h' := toLex.injective h
        subst y
        have hx : x ∉ b := fun e => (hb.1 _ e).false
        rw [List.map_cons, List.cons_append, List.reverse_cons, List.map_append, ← List.append_assoc,
          List.map_singleton, wick_last _ _ _ (left _ _ _ hx), hAB, ite_eq_left rfl, one_mul, ih ha.2 b hb.2]
        simp
      · have hy : y ∉ x :: a := by
          simp only [List.mem_cons, not_or]
          exact ⟨fun e => h.ne (congrArg toLex e), fun e => h.asymm (ha.1 _ e)⟩
        rw [right _ _ _ hy]
        simp [show x ≠ y from fun e => hy (by simp [e])]

theorem fusion_empty (R : Type*) [CommRing R] {r : ℕ} (a b : Wedge r) :
    fusion R a.val [] b.val = if a.val = b.val then 1 else 0 := by
  simp only [fusion, marks, List.map_nil, List.append_nil]
  apply wick_dual (pairing_skew R)
  · intro x y
    change (if x.1 = y.1 then (0 : R) else 0) = 0
    simp
  · intro x y
    change (if x.1 = y.1 then (0 : R) else 0) = 0
    simp
  · intro x y
    change (if x.1 = y.1 then (if x.2 = y.2 then (1 : R) else 0) else 0) = _
    simp only [Prod.ext_iff, ite_and]

end Unification.OmegaNetworks.Sphere
end

section
/-!
# Auxiliary marks of bounded weight

A probe is an even ordered subset of the auxiliary marks, with just the
lowest mode at each selected mark. Removing all probe-probe contractions
uses only shorter probe lists. Linear combinations then implement arbitrary
covectors. Coordinate covectors detect a longest nonzero word.
-/

namespace Unification.OmegaNetworks.Sphere

open Finset

abbrev Probe (n d : ℕ) :=
  {w : Wedge n // (∀ x ∈ w.val, x.2 = 0) ∧ w.val.length ≤ d ∧ w.val.length % 2 = 0}

variable {F A I : Type*} [Field F] {n d : ℕ}

def mark (a : A → F × ℕ) (i : A) : Site F 1 := ((a i).1, 0, (a i).2)

def probeEval (a : A → F × ℕ) (z : Fin n → F) (w : Probe n d) (xs : List A) : F :=
  wick fieldKernel (w.val.val.map (fun j => (z j.1, 0, j.2)) ++ xs.map (mark a))

private theorem ordered_mem (a : A → F × ℕ) (z : Fin n → F) (xs : I → List A)
    (M : Submodule F (I → F)) (heven : ∀ i, (xs i).length % 2 = 0)
    (hM : ∀ w : Probe n d, (fun i => probeEval a z w (xs i)) ∈ M)
    (p : List (Fin n)) (hp : p.length ≤ d) :
    (fun i => wick fieldKernel (p.map (fun j => (z j, 0, 0)) ++ (xs i).map (mark a))) ∈ M := by
  classical
  by_cases ho : p.length % 2 = 0
  · let q := p.map (fun j => (j, 0))
    let g (j : Mode n) : Site F 1 := (z j.1, 0, j.2)
    obtain ⟨v, hv, h⟩ := normalize F q
    have ok (w : Wedge n) (hw : w ∈ v.support) :
        (fun i => wick fieldKernel (w.val.map g ++ (xs i).map (mark a))) ∈ M := by
      have hperm := hv w hw
      have hl : w.val.length = p.length := by rw [← hperm.length_eq]; simp [q]
      have hz (x) (hx : x ∈ w.val) : x.2 = 0 := by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mpr hx)
        rfl
      exact hM ⟨w, hz, hl.trans_le hp, by rw [hl, ho]⟩
    convert M.sum_mem (fun w hw => M.smul_mem (v w) (ok w hw)) using 1
    funext i
    simpa [q, g, Function.comp_def, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
      using h _ (alternates_map fieldKernel_skew fieldKernel_self g ((xs i).map (mark a)))
  · convert M.zero_mem using 1
    funext i
    apply wick_odd
    simp only [List.length_append, List.length_map]
    have := heven i
    omega

private abbrev Entry (A F : Type*) := (A → F) ⊕ A

private def test (a : A → F × ℕ) : Entry A F → Entry A F → F
  | .inl _, .inl _ => 0
  | .inl f, .inr j => -f j
  | .inr j, .inl f => f j
  | .inr i, .inr j => fieldKernel (mark a i) (mark a j)

private theorem test_skew (a : A → F × ℕ) (x y : Entry A F) :
    test a y x = - test a x y := by
  cases x <;> cases y <;> simp [test]
  exact fieldKernel_skew _ _

private def pole (a : A → F × ℕ) (z : F) (i : A) : F :=
  (z - (a i).1)⁻¹ ^ ((a i).2 + 1)

private theorem pole_eq (a : A → F × ℕ) (z : F) (i : A) :
    fieldKernel (mark a i) (z, 0, 0) = pole a z i := by
  simp [fieldKernel, coeff, mark, pole]

private theorem remove_pairs (a : A → F × ℕ) (z : Fin n → F) (xs : I → List A)
    (M : Submodule F (I → F)) (heven : ∀ i, (xs i).length % 2 = 0)
    (hM : ∀ w : Probe n d, (fun i => probeEval a z w (xs i)) ∈ M)
    (p : List (Fin n)) (hp : p.length ≤ d) :
    (fun i => wick (test a)
      (p.map (fun j => .inl (pole a (z j))) ++ (xs i).map .inr)) ∈ M := by
  let f : Fin n ⊕ A → Site F 1 := Sum.elim (fun j => (z j, 0, 0)) (mark a)
  let g : Fin n ⊕ A → Entry A F := Sum.elim (fun j => .inl (pole a (z j))) .inr
  let k x y := fieldKernel (f x) (f y)
  let l x y := test a (g x) (g y) - k x y
  let X (i : I) : List (Fin n ⊕ A) := (xs i).map .inr
  let Y : List (Fin n ⊕ A) := p.map .inl
  have skip (i : I) (x y : Fin n ⊕ A) (hy : y ∈ X i) : l x y = 0 := by
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hy
    cases x with
    | inl j =>
      change -pole a (z j) s - fieldKernel (z j, 0, 0) (mark a s) = 0
      rw [fieldKernel_skew, pole_eq, sub_self]
    | inr j => exact sub_self _
  have hv := partial_mem M l (fun i q => wick k (q ++ X i)) Y (by
    intro q hq
    obtain ⟨q, hqp, rfl⟩ := List.sublist_map_iff.mp hq
    have hw := ordered_mem a z xs M heven hM q (hqp.length_le.trans hp)
    convert hw using 1
    funext i
    unfold k
    rw [← wick_map fieldKernel f]
    simp [X, f, Function.comp_def])
  convert hv using 1
  funext i
  rw [← wick_add_append l k _ _ (skip i)]
  simp only [l, sub_add_cancel]
  rw [← wick_map (test a) g]
  simp [X, Y, g, Function.comp_def]

private theorem covectors_mem (a : A → F × ℕ) (z : Fin n → F) (xs : I → List A)
    (M : Submodule F (I → F)) (heven : ∀ i, (xs i).length % 2 = 0)
    (hM : ∀ w : Probe n d, (fun i => probeEval a z w (xs i)) ∈ M)
    (q : List (A → F)) (hc : ∀ f ∈ q, f ∈ Submodule.span F (Set.range (fun j => pole a (z j))))
    (p : List (Fin n)) (hp : p.length + q.length ≤ d) :
    (fun i => wick (test a) (p.map (fun j => .inl (pole a (z j))) ++ q.map .inl ++
      (xs i).map .inr)) ∈ M := by
  classical
  induction q generalizing p with
  | nil => simpa using remove_pairs a z xs M heven hM p hp
  | cons f q ih =>
    obtain ⟨hf, hq⟩ := List.forall_mem_cons.mp hc
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hf
    have he (s : Entry A F) :
        test a (.inl f) s = ∑ j, c j * test a (.inl (pole a (z j))) s := by
      cases s with
      | inl _ => simp [test]
      | inr i =>
        simpa [test, Finset.sum_apply] using congrArg Neg.neg (congrFun hc.symm i)
    have hj (j : Fin n) : (p ++ [j]).length + q.length ≤ d := by
      simp only [List.length_cons, List.length_append, List.length_nil] at hp ⊢
      omega
    convert M.sum_mem (fun j (_ : j ∈ univ) => M.smul_mem (c j) (ih hq _ (hj j))) using 1
    funext i
    simpa [Finset.sum_apply] using wick_linear (test_skew a) he
      (p.map (fun j => .inl (pole a (z j)))) (q.map .inl ++ (xs i).map .inr)

private def delta [DecidableEq A] (i j : A) : F := if i = j then -1 else 0

private def dualRow [DecidableEq A] (i : A) : Entry A F := .inl (delta i)

private theorem detect_self [DecidableEq A] (a : A → F × ℕ) (s : List A) (hs : s.Nodup) :
    wick (test a) (s.map dualRow ++ s.reverse.map .inr) = 1 := by
  induction s with
  | nil => simp
  | cons x s ih =>
    rw [List.nodup_cons] at hs
    rw [List.map_cons, List.cons_append, List.reverse_cons, List.map_append, ← List.append_assoc,
      List.map_singleton, wick_last, ih hs.2, mul_one]
    · simp [test, dualRow, delta]
    · simp only [List.forall_mem_append, List.forall_mem_map, List.mem_reverse]
      refine ⟨fun _ _ => rfl, fun b hb => ?_⟩
      have h : x ≠ b := fun e => hs.1 (e ▸ hb)
      simp [test, dualRow, delta, h]

private theorem detect_other [DecidableEq A] (a : A → F × ℕ) (s t : List A) (h : ¬s ⊆ t) :
    wick (test a) (s.reverse.map dualRow ++ t.map .inr) = 0 := by
  obtain ⟨x, hx, hy⟩ : ∃ x, x ∈ s ∧ x ∉ t := by simpa [List.subset_def, not_forall] using h
  obtain ⟨p, q, he⟩ := List.append_of_mem (List.mem_reverse.mpr hx)
  rw [he, List.map_append, List.map_cons, List.append_assoc, List.cons_append]
  apply wick_unpaired (test_skew a)
  simp only [List.forall_mem_append, List.forall_mem_map]
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun b hb => ?_⟩
  have hn : x ≠ b := fun e => hy (e ▸ hb)
  simp [test, dualRow, delta, hn]

private theorem probe_span [Fintype I]
    (a : A → F × ℕ) (z : Fin n → F) (xs : I → List A)
    (hc : Submodule.span F (Set.range (fun j => pole a (z j))) = ⊤)
    (heven : ∀ i, (xs i).length % 2 = 0) (hw : ∀ i, (xs i).length ≤ d)
    (hn : ∀ i, (xs i).Nodup) (hinj : ∀ i j, (xs i).Perm (xs j) → i = j) :
    Submodule.span F (Set.range (fun (w : Probe n d) i => probeEval a z w (xs i))) = ⊤ := by
  classical
  apply span_of_separates
  intro c h
  by_contra hne
  let s := univ.filter fun i => c i ≠ 0
  have hs : s.Nonempty := by
    contrapose! hne
    funext i
    have : i ∉ s := by rw [hne]; simp
    simpa [s] using this
  obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun j => (xs j).length) hs
  let L : (I → F) →ₗ[F] F :=
    { toFun := fun x => ∑ j, c j * x j
      map_add' := by intros; simp [mul_add, sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum, mul_left_comm] }
  have hM (w : Probe n d) : (fun j => probeEval a z w (xs j)) ∈ L.ker := h w
  have h' := covectors_mem a z xs L.ker heven hM ((xs i).reverse.map delta)
    (by rw [hc]; simp) []
    (by simpa using hw i)
  simp only [List.map_nil, List.nil_append, List.map_map, Function.comp_def] at h'
  change (∑ j, c j * wick (test a) ((xs i).reverse.map dualRow ++ (xs j).map .inr)) = 0 at h'
  have he : wick (test a) ((xs i).reverse.map dualRow ++ (xs i).map .inr) = 1 := by
    simpa using detect_self a (xs i).reverse (List.nodup_reverse.mpr (hn i))
  rw [Fintype.sum_eq_single i, he, mul_one] at h'
  · exact (mem_filter.mp hi).2 h'
  · intro j hj
    by_cases hz : c j = 0
    · simp [hz]
    · have hnsub : ¬ xs i ⊆ xs j := fun sub =>
        hj (hinj i j (((hn i).subperm sub).perm_of_length_le
          (hmax j (mem_filter.mpr ⟨mem_univ _, hz⟩)))).symm
      rw [detect_other a _ _ hnsub, mul_zero]

/-- One mode at each of the prescribed auxiliary positions suffices to
realize every even form on a family of distinct ordered monomials. -/
theorem auxiliary_marks [Fintype A] [Fintype I] (a : A ↪ F × ℕ) (z : Fin n ↪ F) (q : ℕ)
    (ha : ∀ i, (a i).2 < q) (hz : ∀ j i, z j ≠ (a i).1)
    (hcard : (1 + Fintype.card A) * q < n)
    (xs : I → List A) (hw : ∀ i, (xs i).length ≤ d)
    (hn : ∀ i, (xs i).Nodup) (hinj : ∀ i j, (xs i).Perm (xs j) → i = j)
    (v : I → F) (hv : ∀ i, (xs i).length % 2 = 1 → v i = 0) :
    ∃ c : Probe n d →₀ F, ∀ i, ∑ w ∈ c.support, c w * probeEval a z w (xs i) = v i := by
  classical
  let E := {i : I // (xs i).length % 2 = 0}
  have hc : Submodule.span F (Set.range (fun j => pole a (z j))) = ⊤ :=
    cauchy_span a z q ha hz (by simpa using hcard)
  let T (w : Probe n d) (j : E) := probeEval a z w (xs j.val)
  have h : (fun j : E => v j.val) ∈ (Finsupp.linearCombination F T).range := by
    rw [Finsupp.range_linearCombination, probe_span a z (fun j : E => xs j.val) hc
      (fun j => j.property) (fun j => hw j.val) (fun j => hn j.val)
      (fun i j he => Subtype.ext (hinj i.val j.val he))]
    trivial
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun i => ?_⟩
  by_cases hi : (xs i).length % 2 = 0
  · simpa [T, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply] using
      congrFun hc ⟨i, hi⟩
  · rw [hv i (by omega)]
    apply sum_eq_zero
    intro w _
    have he : probeEval a z w (xs i) = 0 := by
      apply wick_odd
      simp only [List.length_append, List.length_map]
      have := w.property.2.2
      omega
    rw [he, mul_zero]

/-- A triangular family of interpolated covectors detects one monomial
under a total weight budget. Values on heavier slots are unrestricted. -/
theorem weighted_probe [DecidableEq A] (a : A → F × ℕ) (z : Fin n → F) (w : A → ℝ)
    (hw : ∀ i, 0 < w i) (xs : List A) (hn : xs.Nodup) (hl : xs.length ≤ d)
    (he : xs.length % 2 = 0) (row : A → A → F)
    (hr : ∀ i j, w j ≤ w i → -row i j = if i = j then 1 else 0)
    (hc : ∀ i ∈ xs, ∃ c : Fin n → F, ∀ j, ∑ k, c k * (z k - (a j).1)⁻¹ ^ ((a j).2 + 1) = row i j) :
    ∃ c : Probe n d →₀ F, ∀ ys : List A, (xs.Perm ys → xs = ys) →
      (ys.map w).sum ≤ (xs.map w).sum →
      ∑ p ∈ c.support, c p * probeEval a z p ys = if xs = ys then 1 else 0 := by
  classical
  let E := {s : List A // s.length % 2 = 0}
  let T (p : Probe n d) (ys : E) := probeEval a z p ys.val
  let M := (Finsupp.linearCombination F T).range
  have hM (p : Probe n d) : T p ∈ M := by
    refine ⟨Finsupp.single p 1, ?_⟩
    simp
  have mem : ∀ f ∈ xs.reverse.map row, f ∈ Submodule.span F (Set.range (fun j => pole a (z j))) := by
    simp only [List.forall_mem_map, List.mem_reverse]
    intro i hi
    obtain ⟨c, he⟩ := hc i hi
    refine (Submodule.mem_span_range_iff_exists_fun F).mpr ⟨c, funext fun j => ?_⟩
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pole] using he j
  obtain ⟨c, h⟩ := covectors_mem a z (fun y : E => y.val) M (fun y => y.property)
    hM (xs.reverse.map row) mem [] (by simpa using hl)
  refine ⟨c, fun ys hp hs => ?_⟩
  by_cases hy : ys.length % 2 = 0
  · have piv := wick_pivot (test a) (fun i => .inl (row i)) .inr w (fun _ => True)
      (fun i _ => hw i) (fun _ _ => rfl) (fun i j _ _ => hr i j)
      xs ys (by simp) (by simp) hn hp hs
    rw [← piv]
    simpa [T, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Function.comp_def]
      using congrFun h ⟨ys, hy⟩
  · have ne : xs ≠ ys := fun e => hy (e ▸ he)
    rw [ite_eq_right ne]
    refine sum_eq_zero fun p _ => mul_eq_zero_of_right _ ?_
    apply wick_odd
    simp only [List.length_append, List.length_map]
    have := p.property.2.2
    omega

universe u

/-- A finite extension and one set of auxiliary marks work simultaneously
for all even forms and all prescribed length bounds on these modes. -/
theorem probe_extension {F : Type u} [Field F] [Fintype A] (a : A ↪ F × ℕ) (q n : ℕ)
    (ha : ∀ i, (a i).2 < q) (hcard : (1 + Fintype.card A) * q < n) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra F K) (_ : Module.Finite F K)
      (z : Fin n ↪ K),
      (∀ j i, z j ≠ algebraMap F K (a i).1) ∧
      ∀ (I : Type*) (_ : Fintype I) (xs : I → List A) (d : ℕ),
        (∀ i, (xs i).length ≤ d) → (∀ i, (xs i).Nodup) →
        (∀ i j, (xs i).Perm (xs j) → i = j) → ∀ (v : I → K),
        (∀ i, (xs i).length % 2 = 1 → v i = 0) →
        ∃ c : Probe n d →₀ K, ∀ i, ∑ w ∈ c.support,
          c w * probeEval (fun j => (algebraMap F K (a j).1, (a j).2)) z w (xs i) = v i := by
  classical
  let poles : Set (AlgebraicClosure F) := Set.range (fun i => algebraMap F _ (a i).1)
  have h : polesᶜ.Infinite := (Set.finite_range _).infinite_compl
  let y : Fin n ↪ ↥polesᶜ := Fin.valEmbedding.trans (Set.Infinite.natEmbedding _ h)
  let t := Set.range (fun j => (y j).val)
  let K := IntermediateField.adjoin F t
  have : Finite t := Set.finite_coe_iff.mpr (Set.finite_range _)
  have hK : Module.Finite F K := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  let z : Fin n ↪ K :=
    ⟨fun j => ⟨(y j).val, IntermediateField.subset_adjoin F t ⟨j, rfl⟩⟩,
      fun _ _ e => y.injective (Subtype.ext (congrArg (fun x : K => x.val) e))⟩
  have hz (j i) : z j ≠ algebraMap F K (a i).1 :=
    fun e => (y j).property ⟨i, (congrArg (fun x : K => x.val) e).symm⟩
  refine ⟨K, inferInstance, inferInstance, hK, z, hz, ?_⟩
  intro I _ xs d hw hn hinj v hv
  let k : F ↪ K := ⟨algebraMap F K, (algebraMap F K).injective⟩
  exact auxiliary_marks (a.trans (k.prodMap (.refl ℕ))) z q ha hz hcard xs hw hn hinj v hv

end Unification.OmegaNetworks.Sphere
end

section
namespace Unification.OmegaNetworks.Sphere

/-- A pair of independent wires splits as a sum across the two other cuts. -/
def Crossing (K : Type*) [Field K] (a b p q : ℕ) : Prop :=
  ∃ (A B : Fin a → Fin b → Fin p → K) (C D : Fin a → Fin b → Fin q → K),
    ∀ i i' j j', (if i = i' ∧ j = j' then 1 else 0) =
      (∑ z, A i j z * B i' j' z) + (∑ z, C i j' z * D i' j z)

/-- The growth rates can trade off across the two cuts. -/
def ShiftedCrossing (K : Type*) [Field K] : Prop :=
  ∀ t u α β : ℝ, 0 < t → 0 < u → 0 < α → 0 < β → 2 * (t ^ 2 + u ^ 2) < α ^ 2 + β ^ 2 →
    ∀ N : ℝ, ∃ (n : ℝ) (a b p q : ℕ),
      N ≤ n ∧ 0 < p ∧ 0 < q ∧ Real.exp (t * n) ≤ a ∧ Real.exp (u * n) ≤ b ∧
      (p : ℝ) ≤ Real.exp (α * n) ∧ (q : ℝ) ≤ Real.exp (β * n) ∧ Crossing K a b p q

end Unification.OmegaNetworks.Sphere
end

section
/-! Simultaneous motion of marked points about cluster centers. -/

namespace Unification.OmegaNetworks.Sphere

variable {A F R : Type*} [CommRing R] [Field F] [Algebra F R] {r : ℕ}

open Classical in
noncomputable def clusterKernel (u : R) (N : ℕ) (center offset : A → F)
    (x y : A × Mode r) : R :=
  let Δ := center y.1 - center x.1
  let δ := offset y.1 - offset x.1
  coeff x.2 y.2 (if Δ = 0 then algebraMap F R δ⁻¹
    else u ^ 2 * shifted u (algebraMap F R Δ⁻¹) (algebraMap F R (-δ)) N)

end Unification.OmegaNetworks.Sphere
end

/-!
# A colliding cluster and its residual modes

Internal contractions use the site offsets. Every uncontracted generator
is translated to its center. Pairing with a reversed output wedge gives
the coefficient at that wedge.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere

variable {F R : Type*} [Field F] [CommRing R] [Algebra F R] {r : ℕ}

/-- Translation by the offset of a site. -/
def translate (x : Site F r) (y : Mode r) : F :=
  if x.2.1 = y.1 then y.2.choose x.2.2 * x.1 ^ (y.2 - x.2.2) else 0

def blockPair : Site F r ⊕ Mode r → Site F r ⊕ Mode r → F
  | .inl x, .inl y => fieldKernel x y
  | .inl x, .inr y => translate x y
  | .inr x, .inl y => -translate y x
  | .inr _, .inr _ => 0

def blockCoeff (xs : List (Site F r)) (b : Wedge r) : F :=
  wick blockPair (xs.map Sum.inl ++ b.val.reverse.map Sum.inr)

namespace Cluster

/-- A site still in motion, a fused generator, or a dual coordinate test. -/
inductive Leg (F : Type*) (r : ℕ) where
  | moving (c : F) (x : Site F r)
  | fused (x : Site F r)
  | test (center : F) (x : Mode r)

def weight (u : R) (x : Mode r) : R := u ^ (2 * x.2 + 1)

def sep (u : R) (N : ℕ) (c d a b : F) : R :=
  shifted u (algebraMap F R (d - c)⁻¹) (algebraMap F R (a - b)) N

open Classical in
def dualCoeff (x : Site F r) (c : F) (y : Mode r) : R :=
  if x.1 = c then (if x.2 = y then 1 else 0)
  else algebraMap F R (translate (x.1 - c, x.2) y)

open Classical in
def movingDual (u : R) (N : ℕ) (c : F) (x : Site F r) (d : F) (y : Mode r) : R :=
  if c = d then weight u y * algebraMap F R (translate x y)
  else ∑ f ∈ Finset.range N,
    (u ^ (2 * f + 1) * (f.choose x.2.2 : R) * algebraMap F R x.1 ^ (f - x.2.2)) *
      dualCoeff (c, x.2.1, f) d y

open Classical in
def pair (u : R) (N : ℕ) : Leg F r → Leg F r → R
  | .moving c x, .moving d y =>
      if c = d then algebraMap F R (fieldKernel x y) else
      weight u x.2 * weight u y.2 * coeff x.2 y.2 (sep u N c d x.1 y.1)
  | .moving c x, .fused y => weight u x.2 * coeff x.2 y.2 (sep u N c y.1 x.1 0)
  | .fused x, .moving d y => weight u y.2 * coeff x.2 y.2 (sep u N x.1 d 0 y.1)
  | .fused x, .fused y => algebraMap F R (fieldKernel x y)
  | .moving c x, .test d y => movingDual u N c x d y
  | .test d x, .moving c y => -movingDual u N c y d x
  | .fused x, .test d y => dualCoeff x d y
  | .test d x, .fused y => -dualCoeff y d x
  | .test _ _, .test _ _ => 0

variable (u : R) (N : ℕ)

private theorem sep_skew (c d a b : F) : sep u N d c b a = -sep u N c d a b := by
  unfold sep shifted
  rw [← neg_sub d c, ← neg_sub a b, inv_neg, map_neg, map_neg]
  simp only [neg_mul, mul_neg, neg_neg]

theorem pair_skew (x y : Leg F r) : pair u N y x = -pair u N x y := by
  classical
  rcases x with ⟨c, x⟩|x|⟨_, x⟩ <;> rcases y with ⟨d, y⟩|y|⟨_, y⟩ <;> simp only [pair, neg_neg, neg_zero]
  · by_cases h : c = d
    · simp only [ite_eq_left h, ite_eq_left h.symm, fieldKernel_skew x y, map_neg]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), sep_skew u N c d, coeff_skew, mul_neg, mul_comm (weight u y.2)]
  · rw [sep_skew u N c y.1, coeff_skew, mul_neg]
  · rw [sep_skew u N x.1 d, coeff_skew, mul_neg]
  · rw [fieldKernel_skew x y, map_neg]

theorem pair_self (x : Leg F r) : pair u N x x = 0 := by
  cases x <;> simp [pair, fieldKernel_self]

private theorem field_map (x y : Site F r) :
    algebraMap F R (fieldKernel x y) = coeff x.2 y.2 (algebraMap F R (y.1 - x.1)⁻¹) := by
  unfold fieldKernel coeff
  split_ifs <;> simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_zero]

theorem pair_moving (c d : F) (x y : Site F r) :
    pair u N (.moving c x) (.moving d y) =
      clusterKernel u N Prod.fst Prod.snd ((c, x.1), x.2) ((d, y.1), y.2) := by
  classical
  simp only [pair, clusterKernel, sub_eq_zero, neg_sub]
  by_cases h : c = d
  · simp only [ite_eq_left h, ite_eq_left h.symm, field_map]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    unfold weight coeff sep
    split_ifs
    · rw [mul_pow, ← pow_mul, ← pow_add]
      have he : 2 * x.2.2 + 1 + (2 * y.2.2 + 1) = 2 * (x.2.2 + y.2.2 + 1) := by omega
      rw [he]
      ring
    · simp

variable (c : F)

def belongs : Leg F r → Prop
  | .moving d _ => c = d
  | _ => False

open Classical in
private def external (x y : Leg F r) :=
  if belongs c x ∧ belongs c y then 0 else pair u N x y

private theorem external_skew (x y : Leg F r) :
    external u N c y x = -external u N c x y := by
  by_cases h : belongs c x ∧ belongs c y
  · simp [external, h]
  · have ht : ¬ (belongs c y ∧ belongs c x) := fun hy => h hy.symm
    simp only [external, h, ht, ↓reduceIte, pair_skew u N x y]

private theorem external_self (x : Leg F r) : external u N c x x = 0 := by
  simp [external, pair_self]

private theorem translate_row (hu : u ^ N = 0) (x : Site F r) (y : Leg F r) :
    external u N c (.moving c x) y = ∑ f ∈ Finset.range N,
      (u ^ (2 * f + 1) * (f.choose x.2.2 : R) * algebraMap F R x.1 ^ (f - x.2.2)) *
        external u N c (.fused (c, x.2.1, f)) y := by
  classical
  cases y with
  | test d y =>
    by_cases hd : c = d
    swap
    · simp only [external, belongs, and_false, ↓reduceIte, pair, movingDual, ite_eq_right hd]
    subst d
    obtain ⟨i, b⟩ := y
    simp only [external, belongs, and_false, ↓reduceIte, pair, movingDual, dualCoeff, translate, weight, Prod.mk.injEq]
    by_cases hi : x.2.1 = i
    · simp only [hi, ↓reduceIte, true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_range, map_mul, map_pow, map_natCast]
      split_ifs with hb
      · exact (mul_assoc _ _ _).symm
      · rw [pow_eq_zero_of_le (by omega : N ≤ 2 * b + 1) hu, zero_mul]
    · simp [hi]
  | fused y =>
    simp only [external, belongs, and_false, ↓reduceIte, pair, field_map, sep, sub_zero, weight]
    exact coeff_shifted _ _ _ _ hu _ _
  | moving d y =>
    simp only [external, belongs, true_and, false_and, ↓reduceIte, pair]
    by_cases h : c = d
    · subst d
      simp [sep, shifted, coeff]
    · simp only [ite_eq_right h]
      have sep_eq : sep u N c d x.1 y.1 =
          shifted u (sep u N c d 0 y.1) (algebraMap F R x.1) N := by
        unfold sep
        rw [shifted_add _ _ _ _ _ hu, ← map_add, zero_sub, neg_add_eq_sub]
      rw [sep_eq, mul_comm (weight u x.2), mul_assoc, weight, weight,
        coeff_shifted _ _ _ _ hu, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

private theorem weight_prod (xs : List (Mode r)) :
    (xs.map (weight u)).prod = u ^ energy xs := by
  induction xs with
  | nil => simp [energy]
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, ih, weight, ← pow_add]
    rfl

private theorem probe (xs : List (Site F r)) (b : Wedge r) :
    wick (pair u N) (xs.map (Leg.moving c) ++ b.val.reverse.map (Leg.test c)) =
      u ^ energy b.val * algebraMap F R (blockCoeff xs b) := by
  let label : Site F r ⊕ Mode r → Leg F r := Sum.elim (Leg.moving c) (Leg.test c)
  let s : Site F r ⊕ Mode r → R := Sum.elim (fun _ => 1) (weight u)
  have e (x y : Site F r ⊕ Mode r) :
      pair u N (label x) (label y) = s x * s y * algebraMap F R (blockPair x y) := by
    cases x <;> cases y <;> simp [label, pair, movingDual, s, blockPair]
  let z := xs.map Sum.inl ++ b.val.reverse.map Sum.inr
  have he : z.map label = xs.map (Leg.moving c) ++ b.val.reverse.map (Leg.test c) := by
    simp [z, label, Function.comp_def]
  rw [← he, wick_map]
  simp only [e, wick_scale_rows, ← wick_hom]
  congr 1
  simpa [z, s, Function.comp_def] using weight_prod u b.val

private theorem center_probe (a b : Wedge r) :
    wick (pair u N) (a.val.map (fun i => .fused (c, i)) ++ b.val.reverse.map (Leg.test c)) =
      if a.val = b.val then 1 else 0 := by
  apply wick_dual (pair_skew u N)
  · intro x y
    simp [pair, fieldKernel, coeff]
  · intro x y; rfl
  · intro x y; simp only [pair, dualCoeff, ↓reduceIte]

private theorem factor (hu : u ^ N = 0) (xs : List (Site F r)) :
    ∃ v : Wedge r →₀ R,
      ∀ ys : List (Leg F r), (∀ y ∈ ys, ¬ belongs c y) →
      wick (pair u N) (xs.map (Leg.moving c) ++ ys) =
        ∑ b ∈ v.support, v b * wick (pair u N) (b.val.map (fun i => .fused (c, i)) ++ ys) := by
  let internal (x y : Leg F r) := pair u N x y - external u N c x y
  obtain ⟨v, hv⟩ := wick_factor internal (external_skew u N c) (external_self u N c)
    (fun i => .fused (c, i)) (xs.map (Leg.moving c)) (by
      simp only [List.forall_mem_map]
      intro x _
      exact ⟨Finset.range N, _, _, translate_row u N c hu x⟩)
  refine ⟨v, fun ys hy => ?_⟩
  have h := hv ys (fun x y h => by simp [internal, external, hy y h])
  have e (b : Wedge r) :
      wick (external u N c) (b.val.map (fun i => .fused (c, i)) ++ ys) =
        wick (pair u N) (b.val.map (fun i => .fused (c, i)) ++ ys) := by
    apply wick_eq_on
    have hm : ∀ z ∈ b.val.map (fun i => Leg.fused (c, i)) ++ ys, ¬ belongs c z := by
      simp only [List.forall_mem_append, List.forall_mem_map]
      exact ⟨fun _ _ => not_false, hy⟩
    exact fun x hx y _ => by simp [external, hm x hx]
  simpa only [internal, sub_add_cancel, e] using h

private theorem block_front (hu : u ^ N = 0) (xs : List (Site F r))
    (ys : List (Leg F r)) (hy : ∀ y ∈ ys, ¬ belongs c y) :
    wick (pair u N) (xs.map (Leg.moving c) ++ ys) =
      ∑ b : LevelLE r N, u ^ energy b.val.val * algebraMap F R (blockCoeff xs b.val) *
        wick (pair u N) (b.val.val.map (fun i => .fused (c, i)) ++ ys) := by
  classical
  obtain ⟨v, hv⟩ := factor u N c hu xs
  have val (b : Wedge r) : v b = u ^ energy b.val * algebraMap F R (blockCoeff xs b) := by
    have h := hv (b.val.reverse.map (Leg.test c)) (by simp only [List.forall_mem_map, belongs, not_false_eq_true, implies_true])
    simp only [probe, center_probe] at h
    have eq (z : Wedge r) : z.val = b.val ↔ z = b := Subtype.ext_iff.symm
    simp only [eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq'] at h
    by_cases hb : b ∈ v.support <;> simpa [hb, Finsupp.notMem_support_iff.mp] using h.symm
  have sub : v.support ⊆ Finset.univ.image (fun b : LevelLE r N => b.val) := by
    intro b hb
    have he : energy b.val ≤ N := by
      by_contra hn
      rw [Finsupp.mem_support_iff, val, pow_eq_zero_of_le (by omega : N ≤ energy b.val) hu,
        zero_mul] at hb
      exact hb rfl
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (⟨b, he⟩ : LevelLE r N))
  rw [hv ys hy, Finset.sum_subset sub (fun b _ hb => by rw [Finsupp.notMem_support_iff.mp hb, zero_mul]),
    Finset.sum_image Subtype.val_injective.injOn]
  simp only [val]

theorem blockCoeff_parity (xs : List (Site F r)) (b : Wedge r)
    (h : blockCoeff xs b ≠ 0) : xs.length % 2 = b.val.length % 2 := by
  by_contra hn
  apply h
  apply wick_odd
  simp only [List.length_append, List.length_map, List.length_reverse]
  omega

/-- Fuse one cluster in place. Only equal-parity output blocks contribute,
so moving the cluster past the preceding sites creates no net sign. -/
theorem block (hu : u ^ N = 0) (xs : List (Site F r)) (pre post : List (Leg F r))
    (hpre : ∀ y ∈ pre, ¬ belongs c y) (hpost : ∀ y ∈ post, ¬ belongs c y) :
    wick (pair u N) (pre ++ xs.map (Leg.moving c) ++ post) =
      ∑ b : LevelLE r N, u ^ energy b.val.val * algebraMap F R (blockCoeff xs b.val) *
        wick (pair u N) (pre ++ b.val.val.map (fun i => .fused (c, i)) ++ post) := by
  classical
  have move (s : List (Leg F r)) :
      wick (pair u N) (pre ++ s ++ post) =
        (-1 : R) ^ (s.length * pre.length) * wick (pair u N) (s ++ (pre ++ post)) := by
    simpa only [List.nil_append, List.append_assoc, Nat.mul_comm] using
      wick_swap_blocks (pair_skew u N) [] pre s post
  rw [move, block_front u N c hu xs _ (List.forall_mem_append.mpr ⟨hpre, hpost⟩), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : blockCoeff xs b.val = 0
  · simp [hb]
  · have sign : (-1 : R) ^ xs.length = (-1 : R) ^ b.val.val.length := by
      rw [neg_one_pow_eq_pow_mod_two xs.length, blockCoeff_parity xs b.val hb,
        ← neg_one_pow_eq_pow_mod_two]
    rw [move]
    simp only [List.length_map, pow_mul, sign]
    exact mul_left_comm _ _ _

end Cluster
end Unification.OmegaNetworks.Sphere
end
