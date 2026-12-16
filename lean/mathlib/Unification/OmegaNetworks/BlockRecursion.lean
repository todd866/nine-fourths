-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.RationalCircuit
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# From a square rank decomposition to a circuit bound

Recursion on blocks gives a cost recurrence. Padding to the next block
power turns its solution into an admissible exponent for all sides.
-/

namespace Unification.OmegaNetworks.Circuit

variable {K : Type*} [Field K] {S S' T T' U : Set K} {m n : ℕ}

private theorem Build.retains (h : Build S m T) : S ⊆ T := by
  induction h with
  | nil => exact Set.Subset.rfl
  | add _ _ _ ih | sub _ _ _ ih | mul _ _ _ ih | div _ _ _ _ ih =>
    exact ih.trans (Set.subset_insert _ _)

/-- Replay a circuit after any computation making its inputs available. -/
private theorem Build.append (h : Build S m T) (g : Build T' n U) (ht : T' ⊆ T) :
    ∃ V, Build S (m + n) V ∧ U ⊆ V := by
  induction g with
  | nil => exact ⟨T, h, ht⟩
  | add _ hx hy ih =>
    obtain ⟨V, hV, hv⟩ := ih
    exact ⟨_, hV.add (hv hx) (hv hy), Set.insert_subset_insert hv⟩
  | sub _ hx hy ih =>
    obtain ⟨V, hV, hv⟩ := ih
    exact ⟨_, hV.sub (hv hx) (hv hy), Set.insert_subset_insert hv⟩
  | mul _ hx hy ih =>
    obtain ⟨V, hV, hv⟩ := ih
    exact ⟨_, hV.mul (hv hx) (hv hy), Set.insert_subset_insert hv⟩
  | div _ hx hy hn ih =>
    obtain ⟨V, hV, hv⟩ := ih
    exact ⟨_, hV.div (hv hx) (hv hy) hn, Set.insert_subset_insert hv⟩

/-- A cost bound on producing a set of values. The registers may contain
additional intermediate values. -/
def CanMake (S : Set K) (m : ℕ) (T : Set K) : Prop :=
  ∃ c ≤ m, ∃ U, Build S c U ∧ T ⊆ U

namespace CanMake

theorem of_subset (h : T ⊆ S) : CanMake S 0 T :=
  ⟨0, le_rfl, S, .nil, h⟩

theorem mono_cost (h : CanMake S m T) (hc : m ≤ n) : CanMake S n T := by
  obtain ⟨c, hc', V, hv, ht⟩ := h
  exact ⟨c, hc'.trans hc, V, hv, ht⟩

theorem mono_output (h : CanMake S m T) (ht : T' ⊆ T) : CanMake S m T' := by
  obtain ⟨c, hc, V, hv, ht'⟩ := h
  exact ⟨c, hc, V, hv, ht.trans ht'⟩

theorem trans (h : CanMake S m T) (g : CanMake T n U) : CanMake S (m + n) U := by
  obtain ⟨a, ha, A, hA, hT⟩ := h
  obtain ⟨b, hb, B, hB, hU⟩ := g
  obtain ⟨V, hV, hv⟩ := hA.append hB hT
  exact ⟨a + b, Nat.add_le_add ha hb, V, hV, hU.trans hv⟩

theorem mono_input (h : CanMake S m T) (hs : S ⊆ S') : CanMake S' m T := by
  simpa using (of_subset hs).trans h

theorem keep (h : CanMake S m T) : CanMake S m (S ∪ T) := by
  obtain ⟨c, hc, V, hv, ht⟩ := h
  exact ⟨c, hc, V, hv, Set.union_subset hv.retains ht⟩

theorem union (h : CanMake S m T) (g : CanMake S n U) : CanMake S (m + n) (T ∪ U) := by
  have g' : CanMake (S ∪ T) n U := g.mono_input Set.subset_union_left
  exact (h.keep.trans g'.keep).mono_output (Set.union_subset_union_left U Set.subset_union_right)

theorem iUnion {ι : Type*} [Fintype ι] {T : ι → Set K}
    (h : ∀ i, CanMake S m (T i)) : CanMake S (Fintype.card ι * m) (⋃ i, T i) := by
  classical
  have aux (s : Finset ι) : CanMake S (s.card * m) (⋃ i ∈ s, T i) := by
    induction s using Finset.induction_on with
    | empty => simpa using of_subset (Set.empty_subset S)
    | @insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul, add_comm]
      simpa using (h i).union ih
  simpa using aux Finset.univ

theorem range {ι : Type*} [Fintype ι] {f : ι → K}
    (h : ∀ i, CanMake S m {f i}) : CanMake S (Fintype.card ι * m) (Set.range f) := by
  refine (iUnion h).mono_output ?_
  rintro _ ⟨i, rfl⟩
  exact Set.mem_iUnion_of_mem i rfl

theorem mul {x y : K} (hx : x ∈ S) (hy : y ∈ S) : CanMake S 1 {x * y} :=
  ⟨1, le_rfl, _, Build.nil.mul hx hy, Set.singleton_subset_iff.mpr (Set.mem_insert _ _)⟩

theorem add {x y : K} (hx : x ∈ S) (hy : y ∈ S) : CanMake S 1 {x + y} :=
  ⟨1, le_rfl, _, Build.nil.add hx hy, Set.singleton_subset_iff.mpr (Set.mem_insert _ _)⟩

/-- Two operations per term suffice, including the first addition to zero. -/
theorem linear {ι : Type*} [Fintype ι] {a x : ι → K}
    (h0 : 0 ∈ S) (ha : ∀ i, a i ∈ S) (hx : ∀ i, x i ∈ S) :
    CanMake S (Fintype.card ι * 2) {∑ i, a i * x i} := by
  classical
  have aux (s : Finset ι) : CanMake S (s.card * 2) {∑ i ∈ s, a i * x i} := by
    induction s using Finset.induction_on with
    | empty => simpa using of_subset (Set.singleton_subset_iff.mpr h0)
    | @insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul, Finset.sum_insert hi]
      exact (ih.union (mul (ha i) (hx i))).trans (add (Or.inr rfl) (Or.inl rfl))
  exact aux Finset.univ

end CanMake
end Unification.OmegaNetworks.Circuit

/-!
# Applying a scalar rank decomposition to blocks

The coefficients belong to the base ring. The input entries may live in an
algebra, in particular the rational function field of a padded input.
-/

noncomputable section
namespace Unification.OmegaNetworks.Circuit.Rectangle

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {i j k r d e f : ℕ}

def joinPos (z : Pos i j) (p : Pos d e) : Pos (i * d) (j * e) :=
  (finProdFinEquiv (z.1, p.1), finProdFinEquiv (z.2, p.2))

def mm (X : Pos i k → K) (Y : Pos k j → K) (p : Pos i j) : K :=
  ∑ l, X (p.1, l) * Y (l, p.2)

def linBlock (a : Pos i j → F) (X : Pos (i * d) (j * e) → K) (p : Pos d e) : K :=
  ∑ z, algebraMap F K (a z) * X (joinPos z p)

private theorem eval_formula (a : Fin r → Pos i k → F) (b : Fin r → Pos k j → F)
    (c : Fin r → Pos i j → F) (h : ∀ x y z, ∑ l, a l x * b l y * c l z =
      if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then 1 else 0)
    (v : Pos i k → K) (w : Pos k j → K) (z : Pos i j) :
    ∑ l, algebraMap F K (c l z) *
      ((∑ x, algebraMap F K (a l x) * v x) * (∑ y, algebraMap F K (b l y) * w y)) =
      mm v w z := by
  classical
  calc
    _ = ∑ l, ∑ x, ∑ y, algebraMap F K (a l x * b l y * c l z) * v x * w y := by
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum, map_mul, mul_comm, mul_left_comm]
    _ = ∑ x, ∑ y, algebraMap F K (∑ l, a l x * b l y * c l z) * v x * w y := by
      simp only [map_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ = mm v w z := by
      simp [h, apply_ite, ite_mul, ite_and, Fintype.sum_prod_type, Finset.sum_ite_irrel, mm]

theorem block_formula (h : RankLE F i j k r) :
    ∃ (a : Fin r → Pos i k → F) (b : Fin r → Pos k j → F) (c : Fin r → Pos i j → F),
      ∀ (X : Pos (i * d) (k * f) → K) (Y : Pos (k * f) (j * e) → K)
        (z : Pos i j) (p : Pos d e),
      mm X Y (joinPos z p) =
        ∑ l, algebraMap F K (c l z) * mm (linBlock (a l) X) (linBlock (b l) Y) p := by
  obtain ⟨a, b, c, habc⟩ := h
  refine ⟨a, b, c, ?_⟩
  intro X Y z p
  simp only [mm, Finset.mul_sum]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  exact (eval_formula a b c habc (fun x => X (joinPos x (p.1, l)))
    (fun y => Y (joinPos y (l, p.2))) z).symm

end Unification.OmegaNetworks.Circuit.Rectangle
end

/-!
# Recursion on blocks and zero padding

A recursive call may have inputs that are already computed values. Work over
an arbitrary algebra `K` with only the constants of `F` supplied for free,
then instantiate `K` with the rational function field of the padded problem.
-/

noncomputable section
namespace Unification.OmegaNetworks.Circuit.Rectangle

private def Multiplies (F K : Type*) [Field F] [Field K] [Algebra F K]
    (i j k cost : ℕ) : Prop :=
  ∀ (S : Set K) (X : Pos i k → K) (Y : Pos k j → K), (∀ x, algebraMap F K x ∈ S) →
    (∀ p, X p ∈ S) → (∀ p, Y p ∈ S) → CanMake S cost (Set.range (mm X Y))

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

private lemma multiplies_one : Multiplies F K 1 1 1 1 := by
  intro S X Y _ hX hY
  refine (CanMake.mul (hX (0, 0)) (hY (0, 0))).mono_output ?_
  rintro _ ⟨p, rfl⟩
  rw [Subsingleton.elim p (0, 0)]
  simp [mm]

private lemma joinPos_surj {i j d e : ℕ} (u : Pos (i * d) (j * e)) :
    ∃ z p, joinPos z p = u := by
  obtain ⟨⟨x, x'⟩, hx⟩ := finProdFinEquiv.surjective u.1
  obtain ⟨⟨y, y'⟩, hy⟩ := finProdFinEquiv.surjective u.2
  exact ⟨(x, y), (x', y'), Prod.ext hx hy⟩

/-- First form two families of linear combinations, then compute and
recombine the `r` smaller matrix products. -/
private lemma multiplies_step {i j k r d e f cost : ℕ} (h : RankLE F i j k r)
    (ih : Multiplies F K d e f cost) :
    Multiplies F K (i * d) (j * e) (k * f)
      (r * cost + 2 * r * (i * j * (d * e) + i * k * (d * f) + j * k * (e * f))) := by
  intro S X Y hS hX hY
  obtain ⟨a, b, c, hc⟩ := block_formula (K := K) (d := d) (e := e) (f := f) h
  have h0 : (0 : K) ∈ S := by simpa using hS 0
  let A l := linBlock (a l) X
  let B l := linBlock (b l) Y
  have prep {n m u v : ℕ} (g : Fin r → Pos n m → F) (Z : Pos (n * u) (m * v) → K)
      (hZ : ∀ p, Z p ∈ S) :
      CanMake S (r * (u * v * (n * m * 2))) (⋃ l, Set.range (linBlock (g l) Z)) := by
    have entry (l : Fin r) (p : Pos u v) :
        CanMake S (Fintype.card (Pos n m) * 2) {linBlock (g l) Z p} :=
      CanMake.linear h0 (fun z => hS (g l z)) (fun z => hZ (joinPos z p))
    simpa only [Pos, Fintype.card_prod, Fintype.card_fin] using
      CanMake.iUnion (fun l => CanMake.range (entry l))
  let T := S ∪ ((⋃ l, Set.range (A l)) ∪ (⋃ l, Set.range (B l)))
  have prod (l : Fin r) : CanMake T cost (Set.range (mm (A l) (B l))) :=
    ih T (A l) (B l) (fun x => Or.inl (hS x))
      (fun p => Or.inr (Or.inl (Set.mem_iUnion_of_mem l ⟨p, rfl⟩)))
      (fun p => Or.inr (Or.inr (Set.mem_iUnion_of_mem l ⟨p, rfl⟩)))
  let U := T ∪ (⋃ l, Set.range (mm (A l) (B l)))
  have finish (u : Pos (i * d) (j * e)) : CanMake U (Fintype.card (Fin r) * 2) {mm X Y u} := by
    obtain ⟨z, p, rfl⟩ := joinPos_surj u
    rw [hc]
    exact CanMake.linear (Or.inl (Or.inl h0)) (fun l => Or.inl (Or.inl (hS (c l z))))
      (fun l => Or.inr (Set.mem_iUnion_of_mem l ⟨p, rfl⟩))
  have start := ((prep a X hX).union (prep b Y hY)).keep
  have whole := (start.trans (CanMake.iUnion prod).keep).trans (CanMake.range finish)
  refine whole.mono_cost ?_
  simp only [Pos, Fintype.card_prod, Fintype.card_fin]
  exact le_of_eq (by ring)

private def pad {i j : ℕ} (d e : ℕ) (X : Pos i j → K) (p : Pos (i + d) (j + e)) : K :=
  if h : p.1.val < i ∧ p.2.val < j then X (⟨p.1.val, h.1⟩, ⟨p.2.val, h.2⟩) else 0

private lemma multiplies_smaller {i j k u v w cost : ℕ} (hi : i ≤ u) (hj : j ≤ v) (hk : k ≤ w)
    (h : Multiplies F K u v w cost) : Multiplies F K i j k cost := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le hk
  intro S X Y hS hX hY
  have hpad {m n a b : ℕ} (Z : Pos m n → K) (hZ : ∀ p, Z p ∈ S) (p : Pos (m + a) (n + b)) :
      pad a b Z p ∈ S := by
    unfold pad
    split
    · exact hZ _
    · simpa using hS 0
  refine (h S (pad d f X) (pad f e Y) hS (hpad X hX) (hpad Y hY)).mono_output ?_
  rintro _ ⟨⟨x, y⟩, rfl⟩
  refine ⟨(Fin.castAdd d x, Fin.castAdd e y), ?_⟩
  simp [mm, Fin.sum_univ_add, pad]

private def powerCost (i j k r : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => r * powerCost i j k r t + 2 * r * (i * j * (i * j) ^ t + i * k * (i * k) ^ t + j * k * (j * k) ^ t)

private lemma multiplies_power {i j k r : ℕ} (h : RankLE F i j k r) (t : ℕ) :
    Multiplies F K (i ^ t) (j ^ t) (k ^ t) (powerCost i j k r t) := by
  induction t with
  | zero => simpa only [pow_zero, powerCost] using (multiplies_one (F := F) (K := K))
  | succ t ih => simpa only [powerCost, pow_succ', mul_pow] using multiplies_step h ih

/-- A rank witness gives a cost recurrence valid up to each power of the
block dimensions. The overhead grows with the largest of the three areas. -/
theorem power_cost {i j k r : ℕ} (h : RankLE F i j k r) :
    ∃ D : ℕ, ∃ a : ℕ → ℕ, (∀ t, a (t + 1) ≤ r * a t + D * (max (i * j) (max (i * k) (j * k))) ^ t) ∧
      ∀ t I J K : ℕ, I ≤ i ^ t → J ≤ j ^ t → K ≤ k ^ t → ∃ m, Computes F I J K m ∧ m ≤ a t := by
  refine ⟨2 * r * (i * j + i * k + j * k), powerCost i j k r, ?_, ?_⟩
  · intro t
    rw [powerCost, mul_assoc (2 * r), add_mul, add_mul]
    gcongr <;> omega
  · intro t I J K hI hJ hK
    have hmul := multiplies_smaller hI hJ hK (multiplies_power (K := Rat F I J K) h t)
    obtain ⟨m, hm, T, hT, hout⟩ :=
      hmul (initial F I J K) (fun p => input F (.inl p)) (fun p => input F (.inr p))
        (fun x => Or.inl ⟨x, rfl⟩) (fun p => Or.inr ⟨.inl p, rfl⟩)
        (fun p => Or.inr ⟨.inr p, rfl⟩)
    exact ⟨m, ⟨T, hT, fun p => hout ⟨p, rfl⟩⟩, hm⟩

end Unification.OmegaNetworks.Circuit.Rectangle

namespace Unification.OmegaNetworks.Circuit

theorem power_cost {F : Type*} [Field F] {n r : ℕ} (h : RankLE F n r) :
    ∃ D : ℕ, ∃ a : ℕ → ℕ, (∀ j, a (j + 1) ≤ r * a j + D * (n ^ j) ^ 2) ∧
      ∀ j m : ℕ, m ≤ n ^ j → ∃ t, Computes F m t ∧ t ≤ a j := by
  obtain ⟨D, a, hstep, hpad⟩ := Rectangle.power_cost h
  refine ⟨D, a, ?_, fun j m hm => hpad j m m m hm hm hm⟩
  simpa only [max_self, mul_pow, pow_two] using hstep

end Unification.OmegaNetworks.Circuit
end

namespace Unification.OmegaNetworks.Circuit

private theorem bound_powers {r A D : ℕ} {cost : ℕ → ℕ} {t : ℝ}
    (hA : A ≤ r) (hr : (r : ℝ) < t)
    (ha : ∀ j, cost (j + 1) ≤ r * cost j + D * A ^ j) :
    ∃ M : ℝ, 0 < M ∧ ∀ j, (cost j : ℝ) ≤ M * t ^ j := by
  have ht : 0 < t := (Nat.cast_nonneg _).trans_lt hr
  let M := max ((cost 0 : ℝ) + 1) ((D : ℝ) / (t - r))
  have hbase : (cost 0 : ℝ) < M := lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  have hstep : (r : ℝ) * M + D ≤ M * t := by
    have h : (D : ℝ) ≤ M * (t - r) :=
      (div_le_iff₀ (sub_pos.mpr hr)).mp (le_max_right _ _)
    linarith
  refine ⟨M, (Nat.cast_nonneg _).trans_lt hbase, ?_⟩
  intro j
  induction j with
  | zero => simpa using hbase.le
  | succ j ih =>
    have harea : (A : ℝ) ^ j ≤ t ^ j :=
      pow_le_pow_left₀ (by positivity) ((Nat.cast_le.mpr hA).trans hr.le) _
    calc
      (cost (j + 1) : ℝ) ≤ (r : ℝ) * cost j + D * (A : ℝ) ^ j := by exact_mod_cast ha j
      _ ≤ (r : ℝ) * (M * t ^ j) + D * t ^ j := by gcongr
      _ = ((r : ℝ) * M + D) * t ^ j := by ring
      _ ≤ (M * t) * t ^ j := mul_le_mul_of_nonneg_right hstep (by positivity)
      _ = M * t ^ (j + 1) := by rw [pow_succ', mul_assoc]

/-- An exact block decomposition gives circuits at every larger cost exponent. -/
theorem admissible_of_rank {F : Type*} [Field F] {n r : ℕ} {s : ℝ}
    (hn : 2 ≤ n) (hr : RankLE F n r) (hA : n * n ≤ r) (hrs : (r : ℝ) ≤ (n : ℝ) ^ s) :
    Admissible F s := by
  have hn₁ : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hs : 0 ≤ s := by
    apply (Real.rpow_le_rpow_left_iff hn₁).mp
    rw [Real.rpow_zero]
    exact le_trans (by exact_mod_cast (show 1 ≤ r by nlinarith)) hrs
  intro ε hε
  have hr' : (r : ℝ) < (n : ℝ) ^ (s + ε) :=
    hrs.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hn₁ (lt_add_of_pos_right s hε))
  obtain ⟨D, cost, hstep, hpad⟩ := power_cost hr
  have step : ∀ j, cost (j + 1) ≤ r * cost j + D * (n * n) ^ j := by
    simpa only [mul_pow, pow_two] using hstep
  obtain ⟨M, hM, hbound⟩ := bound_powers hA hr' step
  refine ⟨M * (n : ℝ) ^ (s + ε), by positivity, ?_⟩
  intro m hm
  let p := Nat.log n m + 1
  have hlo : m ≤ n ^ p := (Nat.lt_pow_succ_log_self (by omega : 1 < n) m).le
  have hhi : n ^ p ≤ n * m := by
    rw [show p = Nat.log n m + 1 from rfl, pow_succ']
    exact Nat.mul_le_mul_left n (Nat.pow_log_le_self n (by omega))
  obtain ⟨t, ht, hcost⟩ := hpad p m hlo
  refine ⟨t, ht, ?_⟩
  calc
    (t : ℝ) ≤ (cost p : ℝ) := by exact_mod_cast hcost
    _ ≤ M * ((n : ℝ) ^ (s + ε)) ^ p := hbound p
    _ = M * ((n : ℝ) ^ p) ^ (s + ε) := by
      rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast_mul (by positivity),
        mul_comm (s + ε)]
    _ ≤ M * ((n : ℝ) * m) ^ (s + ε) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hhi) (by linarith)) hM.le
    _ = M * (n : ℝ) ^ (s + ε) * (m : ℝ) ^ (s + ε) := by
      rw [Real.mul_rpow (by positivity) (by positivity), mul_assoc]

end Unification.OmegaNetworks.Circuit
