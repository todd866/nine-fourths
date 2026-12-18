-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceAtlas
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
namespace Unification.OmegaNetworks.Circuit.Rectangle

def side (n : ℕ) (a : ℝ) : ℕ := ⌈(n : ℝ) ^ a⌉₊

def Admissible (F : Type*) [Field F] (a b c s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    ∃ m : ℕ, Computes F (side n a) (side n b) (side n c) m ∧
      (m : ℝ) ≤ C * (n : ℝ) ^ (s + ε)

def exponent (F : Type*) [Field F] (a b c : ℝ) : ℝ := sInf {s | Admissible F a b c s}

/-- The benchmark on the cone where the last coordinate is smallest. -/
def benchmark (a b c : ℝ) : ℝ :=
  a + b + (max ((a + b) * c - a * b) 0) ^ 2 / (4 * a * b * c)

/-- Evaluate the benchmark with a smallest side placed last. Division by
zero in the real-valued formula returns zero on a coordinate plane. -/
def U (a b c : ℝ) : ℝ :=
  if c ≤ min a b then benchmark a b c
  else if a ≤ b then benchmark b c a
  else benchmark c a b

end Unification.OmegaNetworks.Circuit.Rectangle

namespace Unification.OmegaNetworks.Circuit.Rectangle
variable {F : Type*} [Field F] {i j k : ℕ}

def WeightedRankLE (w : Fin i → Fin j → Fin k → F) (r : ℕ) : Prop :=
  ∃ (a : Fin r → Pos i k → F) (b : Fin r → Pos k j → F) (c : Fin r → Pos i j → F),
    ∀ x y z, ∑ l : Fin r, a l x * b l y * c l z =
      if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then w x.1 y.2 x.2 else 0

end Unification.OmegaNetworks.Circuit.Rectangle

section
/-! # Decompositions of weighted rectangular products -/

namespace Unification.OmegaNetworks.Circuit.Rectangle

variable {F : Type*} [Field F] {i j k i' j' k' I J K r s : ℕ}

/-- One term for every row, column and inner index. -/
theorem weighted_volume (w : Fin i → Fin j → Fin k → F) : WeightedRankLE w (i * j * k) := by
  rw [mul_right_comm i j k]
  let e : Fin (i * k * j) ≃ Pos i k × Fin j :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _))
  refine ⟨fun l x => if (e l).1 = x then 1 else 0,
    fun l y => if (e l).1.2 = y.1 ∧ (e l).2 = y.2 then 1 else 0,
    fun l z => if (e l).1.1 = z.1 ∧ (e l).2 = z.2 then w (e l).1.1 (e l).2 (e l).1.2 else 0, ?_⟩
  intro x y z
  rw [Fintype.sum_eq_single (e.symm (x, y.2))]
  · by_cases h : x.2 = y.1 <;> simp [h]
  · intro l hl
    by_cases h : (e l).1 = x
    · have h' : (e l).2 ≠ y.2 := fun h' => hl (e.eq_symm_apply.mpr (Prod.ext h h'))
      simp [h']
    · simp [h]

/-- Tensor two decompositions, allowing an arbitrary enumeration of paired
side indices. Summing over the paired terms factors the coefficient identity. -/
theorem WeightedRankLE.tensor {w : Fin i → Fin j → Fin k → F} {v : Fin i' → Fin j' → Fin k' → F}
    (h : WeightedRankLE w r) (h' : WeightedRankLE v s)
    (u : Fin I ≃ Pos i i') (q : Fin J ≃ Pos j j') (p : Fin K ≃ Pos k k') :
    WeightedRankLE (fun x y z => w (u x).1 (q y).1 (p z).1 * v (u x).2 (q y).2 (p z).2) (r * s) := by
  obtain ⟨a, b, c, h⟩ := h
  obtain ⟨a', b', c', h'⟩ := h'
  let coeff {n m g l N M : ℕ} (e : Fin N ≃ Pos n m) (f : Fin M ≃ Pos g l)
      (α : Fin r → Pos n g → F) (β : Fin s → Pos m l → F) (t : Fin (r * s)) (x : Pos N M) :=
    α (finProdFinEquiv.symm t).1 ((e x.1).1, (f x.2).1) *
      β (finProdFinEquiv.symm t).2 ((e x.1).2, (f x.2).2)
  refine ⟨coeff u p a a', coeff p q b b', coeff u q c c', ?_⟩
  intro x y z
  calc
    _ = (∑ l, a l ((u x.1).1, (p x.2).1) * b l ((p y.1).1, (q y.2).1) *
          c l ((u z.1).1, (q z.2).1)) *
        (∑ l, a' l ((u x.1).2, (p x.2).2) * b' l ((p y.1).2, (q y.2).2) *
          c' l ((u z.1).2, (q z.2).2)) := by
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l' _
      simp only [coeff, Equiv.symm_apply_apply]
      rw [mul_mul_mul_comm (a _ _), mul_mul_mul_comm]
    _ = _ := by
      rw [h, h', ite_mul, zero_mul, mul_ite, mul_zero, ← ite_and]
      have he {n m N : ℕ} (e : Fin N ≃ Pos n m) (u v : Fin N) :
          u = v ↔ (e u).1 = (e v).1 ∧ (e u).2 = (e v).2 :=
        e.injective.eq_iff.symm.trans Prod.ext_iff
      simp only [he u x.1 z.1, he p x.2 y.1, he q y.2 z.2, and_assoc, and_left_comm, and_comm]

end Unification.OmegaNetworks.Circuit.Rectangle
end

section
/-! Permutation symmetry and the elementary area and volume bounds. -/

namespace Unification.OmegaNetworks.Circuit.Rectangle

variable {F : Type*} [Field F] {i j k r : ℕ}

theorem RankLE.cycle (h : RankLE F i j k r) : RankLE F j k i r := by
  obtain ⟨a, b, c, h⟩ := h
  refine ⟨fun l x => c l x.swap, a, fun l z => b l z.swap, ?_⟩
  intro x y z
  simpa only [Prod.fst_swap, Prod.snd_swap, mul_assoc, mul_comm, mul_left_comm,
    and_assoc, and_comm, and_left_comm, eq_comm] using h y z.swap x.swap

theorem RankLE.transpose (h : RankLE F i j k r) : RankLE F j i k r := by
  obtain ⟨a, b, c, h⟩ := h
  refine ⟨fun l x => b l x.swap, fun l y => a l y.swap, fun l z => c l z.swap, ?_⟩
  intro x y z
  simpa only [Prod.fst_swap, Prod.snd_swap, mul_comm, and_assoc, and_comm, and_left_comm,
    eq_comm] using h y.swap x.swap z.swap

/-- Fixing the inner index gives an identity submatrix of the output flattening. -/
theorem RankLE.area (h : RankLE F i j k r) (hk : 0 < k) : i * j ≤ r := by
  obtain ⟨a, b, c, h⟩ := h
  let v : Fin k := ⟨0, hk⟩
  let A : Matrix (Pos i j) (Fin r) F := fun x l => a l (x.1, v) * b l (v, x.2)
  let B : Matrix (Fin r) (Pos i j) F := c
  have hAB : A * B = 1 := by
    ext x z
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa only [A, B, Prod.ext_iff, true_and] using h (x.1, v) (v, x.2) z
  have := (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width
  simpa only [hAB, Matrix.rank_one, Pos, Fintype.card_prod, Fintype.card_fin] using this

/-- One product per row, column and inner index. -/
theorem rank_volume (F : Type*) [Field F] (i j k : ℕ) : RankLE F i j k (i * j * k) :=
  weighted_volume (fun (_ : Fin i) (_ : Fin j) (_ : Fin k) => (1 : F))

end Unification.OmegaNetworks.Circuit.Rectangle
end

section
/-! Tensor products, powers and cyclic symmetrization of rectangular decompositions. -/

namespace Unification.OmegaNetworks.Circuit.Rectangle

variable {F K : Type*} [Field F] [Field K] {i j k i' j' k' r s : ℕ}

theorem RankLE.map (h : RankLE F i j k r) (f : F →+* K) : RankLE K i j k r := by
  obtain ⟨a, b, c, h⟩ := h
  refine ⟨fun l x => f (a l x), fun l y => f (b l y), fun l z => f (c l z), ?_⟩
  intro x y z
  simpa only [map_sum, map_mul, apply_ite f, map_one, map_zero] using congrArg f (h x y z)

/-- Split each matrix index into two digits and multiply the corresponding
coefficients. Summing over pairs of terms factors the coefficient identity. -/
theorem RankLE.tensor (h : RankLE F i j k r) (h' : RankLE F i' j' k' s) :
    RankLE F (i * i') (j * j') (k * k') (r * s) := by
  have hw : WeightedRankLE (fun (_ : Fin i) (_ : Fin j) (_ : Fin k) => (1 : F)) r := h
  have hv : WeightedRankLE (fun (_ : Fin i') (_ : Fin j') (_ : Fin k') => (1 : F)) s := h'
  have ht := hw.tensor hv finProdFinEquiv.symm finProdFinEquiv.symm finProdFinEquiv.symm
  simp only [one_mul] at ht
  exact ht

theorem RankLE.pow (h : RankLE F i j k r) (p : ℕ) :
    RankLE F (i ^ p) (j ^ p) (k ^ p) (r ^ p) := by
  induction p with
  | zero => simpa using rank_volume F 1 1 1
  | succ p ih => simpa only [pow_succ] using ih.tensor h

end Unification.OmegaNetworks.Circuit.Rectangle
end

/-! # Universal arithmetic bounds and the coordinate planes -/

namespace Unification.OmegaNetworks.Circuit.Rectangle
open Filter

variable {F : Type*} [Field F] {a b c s : ℝ}

@[simp] theorem side_one (n : ℕ) : side n 1 = n := by simp [side]

theorem square (F : Type*) [Field F] : exponent F 1 1 1 = Circuit.omega F := by
  unfold exponent Circuit.omega Admissible Circuit.Admissible
  simp only [side_one]
  rfl

theorem side_pos {n : ℕ} (hn : 0 < n) (a : ℝ) : 0 < side n a :=
  Nat.ceil_pos.mpr (by positivity)

theorem side_le {n : ℕ} (hn : 0 < n) (ha : 0 ≤ a) :
    (side n a : ℝ) ≤ 2 * (n : ℝ) ^ a := by
  have h : 1 ≤ (n : ℝ) ^ a := Real.one_le_rpow (by exact_mod_cast hn) ha
  exact (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)

private theorem naive (F : Type*) [Field F] (i j k : ℕ) :
    ∃ m : ℕ, Computes F i j k m ∧ m ≤ i * j * (k * 2) := by
  have h (p : Pos i j) :
      CanMake (initial F i j k) (Fintype.card (Fin k) * 2) {output F p} :=
    CanMake.linear (Or.inl ⟨0, map_zero _⟩) (fun _ => Or.inr ⟨_, rfl⟩)
      (fun _ => Or.inr ⟨_, rfl⟩)
  obtain ⟨m, hm, T, hT, ho⟩ := CanMake.range h
  exact ⟨m, ⟨T, hT, fun p => ho ⟨p, rfl⟩⟩, by simpa [Pos] using hm⟩

theorem volume_admissible (F : Type*) [Field F] (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Admissible F a b c (a + b + c) := by
  intro ε hε
  refine ⟨16, by norm_num, ?_⟩
  intro n hn
  have hn₀ : 0 < (n : ℝ) := by positivity
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  obtain ⟨m, hm, hcost⟩ := naive F (side n a) (side n b) (side n c)
  refine ⟨m, hm, ?_⟩
  calc
    (m : ℝ) ≤ (side n a : ℝ) * side n b * (side n c * 2) := by exact_mod_cast hcost
    _ ≤ (2 * (n : ℝ) ^ a) * (2 * (n : ℝ) ^ b) * (2 * (n : ℝ) ^ c * 2) := by
      gcongr <;> apply side_le <;> assumption
    _ = 16 * (n : ℝ) ^ (a + b + c) := by rw [Real.rpow_add hn₀, Real.rpow_add hn₀]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith)) (by norm_num)

/-- Any uniform polynomial lower bound on twice the circuit cost transfers
to every admissible exponent. -/
theorem le_admissible_of_cost (hs : Admissible F a b c s) {t : ℝ}
    (hl : ∀ n m : ℕ, 2 ≤ n → Computes F (side n a) (side n b) (side n c) m →
      (n : ℝ) ^ t ≤ 2 * m) : t ≤ s := by
  by_contra! hlt
  let ε := (t - s) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨C, _, hC⟩ := hs ε hε
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn, hp⟩ := ((eventually_ge_atTop 2).and (ht.eventually_gt_atTop (2 * C))).exists
  obtain ⟨m, hm, hcost⟩ := hC n (by omega)
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply (hl n m hn hm).not_gt
  calc
    2 * (m : ℝ) ≤ (2 * C) * (n : ℝ) ^ (s + ε) := by linarith
    _ < (n : ℝ) ^ ε * (n : ℝ) ^ (s + ε) := mul_lt_mul_of_pos_right hp (by positivity)
    _ = (n : ℝ) ^ t := by rw [← Real.rpow_add hn₀, show ε + (s + ε) = t by dsimp [ε]; ring]

private theorem area_cost {n m : ℕ} (hn : 0 < n)
    (h : side n a * side n b ≤ 2 * m) : (n : ℝ) ^ (a + b) ≤ 2 * m := by
  rw [Real.rpow_add (by positivity)]
  calc
    _ ≤ (side n a : ℝ) * side n b :=
      mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by positivity) (by positivity)
    _ ≤ _ := by exact_mod_cast h

theorem areas_le_admissible (h : Admissible F a b c s) :
    max (a + b) (max (a + c) (b + c)) ≤ s := by
  refine max_le ?_ (max_le ?_ ?_) <;> apply le_admissible_of_cost h <;> intro n m hn hm
  · exact area_cost (by omega) ((bilinearize hm).area (side_pos (by omega) c))
  · rw [add_comm a c]
    exact area_cost (by omega) ((bilinearize hm).cycle.cycle.area (side_pos (by omega) b))
  · exact area_cost (by omega) ((bilinearize hm).cycle.area (side_pos (by omega) a))

end Unification.OmegaNetworks.Circuit.Rectangle

/-!
# From a fixed block to every dimension

Positive exponent slack pays for linear combinations even when the
block rank equals the largest of the input and output areas.
-/

namespace Unification.OmegaNetworks.Circuit.Rectangle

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

theorem side_pow {n i : ℕ} {a : ℝ} (hi : side n a ≤ i) (p : ℕ) :
    side (n ^ p) a ≤ i ^ p := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity),
    mul_comm, Real.rpow_mul_natCast (by positivity)]
  exact pow_le_pow_left₀ (by positivity) (Nat.ceil_le.mp hi) _

/-- A block whose three side lengths dominate the prescribed dimensions
at a single base `n` suffices at all dimensions. -/
theorem admissible_of_area {F : Type*} [Field F] {n i j k r : ℕ} {a b c s : ℝ}
    (hn : 2 ≤ n) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hi : side n a ≤ i) (hj : side n b ≤ j) (hk : side n c ≤ k)
    (hr : RankLE F i j k r) (hA : max (i * j) (max (i * k) (j * k)) ≤ r) (hrs : (r : ℝ) ≤ (n : ℝ) ^ s) :
    Admissible F a b c s := by
  have hn₁ : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hi₀ := (side_pos (by omega) a).trans_le hi
  have hj₀ := (side_pos (by omega) b).trans_le hj
  have hs : 0 ≤ s := by
    apply (Real.rpow_le_rpow_left_iff hn₁).mp
    rw [Real.rpow_zero]
    exact le_trans (by exact_mod_cast (Nat.mul_pos hi₀ hj₀).trans_le ((le_max_left _ _).trans hA)) hrs
  intro ε hε
  have hr' : (r : ℝ) < (n : ℝ) ^ (s + ε) :=
    hrs.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hn₁ (lt_add_of_pos_right s hε))
  obtain ⟨D, cost, hstep, hpad⟩ := power_cost hr
  obtain ⟨M, hM, hbound⟩ := bound_powers hA hr' hstep
  refine ⟨M * (n : ℝ) ^ (s + ε), by positivity, ?_⟩
  intro m hm
  let p := Nat.log n m + 1
  have hlo : m ≤ n ^ p := (Nat.lt_pow_succ_log_self (by omega : 1 < n) m).le
  have hhi : n ^ p ≤ n * m := by
    rw [show p = Nat.log n m + 1 from rfl, pow_succ']
    exact Nat.mul_le_mul_left n (Nat.pow_log_le_self n (by omega))
  have pad {a : ℝ} {i : ℕ} (ha : 0 ≤ a) (hi : side n a ≤ i) : side m a ≤ i ^ p :=
    (Nat.ceil_mono (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hlo) ha)).trans
      (side_pow hi p)
  obtain ⟨t, ht, hcost⟩ := hpad p _ _ _ (pad ha hi) (pad hb hj) (pad hc hk)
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

theorem admissible_of_rank {F : Type*} [Field F] {n i j k r : ℕ} {a b c s : ℝ}
    (hn : 2 ≤ n) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hi : side n a ≤ i) (hj : side n b ≤ j) (hk : side n c ≤ k)
    (hr : RankLE F i j k r) (hrs : (r : ℝ) ≤ (n : ℝ) ^ s) :
    Admissible F a b c s := by
  have hi₀ := (side_pos (by omega) a).trans_le hi
  have hj₀ := (side_pos (by omega) b).trans_le hj
  have hk₀ := (side_pos (by omega) c).trans_le hk
  have hA : max (i * j) (max (i * k) (j * k)) ≤ r :=
    max_le (hr.area hk₀) (max_le (hr.transpose.cycle.area hj₀) (hr.cycle.area hi₀))
  exact admissible_of_area hn ha hb hc hi hj hk hr hA hrs

end Unification.OmegaNetworks.Circuit.Rectangle

universe u v

namespace Unification.OmegaNetworks.Circuit

namespace Rectangle

/-- Rank witnesses over a field can be realized over a field of finite type
over any base ring mapping into the given field. -/
theorem finiteTypeWeighted {R : Type u} {K : Type v} [CommRing R] [Field K]
    (φ : R →+* K) {i j k r : ℕ} (w : Fin i → Fin j → Fin k → R)
    (h : WeightedRankLE (fun a b c => φ (w a b c)) r) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra R L) (_ : Algebra.FiniteType R L),
      WeightedRankLE (fun a b c => algebraMap R L (w a b c)) r := by
  classical
  obtain ⟨a, b, c, habc⟩ := h
  let S := MvPolynomial (Fin r × (Pos i k ⊕ Pos k j ⊕ Pos i j)) R
  let X (l : Fin r) (x : Pos i k) : S := MvPolynomial.X (l, .inl x)
  let Y (l : Fin r) (y : Pos k j) : S := MvPolynomial.X (l, .inr (.inl y))
  let Z (l : Fin r) (z : Pos i j) : S := MvPolynomial.X (l, .inr (.inr z))
  let f : S →+* K := MvPolynomial.eval₂Hom φ
    (fun u ↦ Sum.elim (a u.1) (Sum.elim (b u.1) (c u.1)) u.2)
  obtain ⟨m, hm, hker⟩ := Ideal.exists_le_maximal (RingHom.ker f) (RingHom.ker_ne_top f)
  let : Field (S ⧸ m) := Ideal.Quotient.field m
  let g := Ideal.Quotient.mk m
  refine ⟨S ⧸ m, inferInstance, inferInstance, inferInstance,
    fun l x ↦ g (X l x), fun l y ↦ g (Y l y), fun l z ↦ g (Z l z), ?_⟩
  intro x y z
  let t : S := ∑ l : Fin r, X l x * Y l y * Z l z
  let d : S := if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then MvPolynomial.C (w x.1 y.2 x.2) else 0
  have hf : f t = f d := by
    simpa [t, d, apply_ite f, f, X, Y, Z, S] using habc x y z
  have hg : g t = g d := Ideal.Quotient.eq.mpr (hker (by
    change f (t - d) = 0
    rw [map_sub, hf, sub_self]))
  have hc (a : R) : g (MvPolynomial.C a) = algebraMap R (S ⧸ m) a := rfl
  simpa only [t, d, map_sum, map_mul, apply_ite g, hc, map_zero] using hg

theorem finiteTypeRank {R : Type u} {K : Type v} [CommRing R] [Field K]
    (φ : R →+* K) {i j k r : ℕ} (h : RankLE K i j k r) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra R L) (_ : Algebra.FiniteType R L),
      RankLE L i j k r := by
  obtain ⟨L, _, _, _, hL⟩ := finiteTypeWeighted φ (fun _ _ _ => 1) (by
    simpa only [map_one, WeightedRankLE, RankLE] using h)
  exact ⟨L, inferInstance, inferInstance, inferInstance, by
    simpa only [map_one, WeightedRankLE, RankLE] using hL⟩

/-- A rank bound over an arbitrary extension holds over some finite extension. -/
theorem finiteExtensionRank {F : Type u} {K : Type v} [Field F] [Field K] [Algebra F K]
    {i j k r : ℕ} (h : RankLE K i j k r) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra F L) (_ : Module.Finite F L), RankLE L i j k r := by
  obtain ⟨L, _, _, _, hL⟩ := finiteTypeRank (algebraMap F K) h
  exact ⟨L, inferInstance, inferInstance, finite_of_finite_type_of_isJacobsonRing F L, hL⟩

end Rectangle

end Unification.OmegaNetworks.Circuit

namespace Unification.OmegaNetworks.Circuit.Rectangle

/-- A degree-`d` extension increases the cost of descending a rank witness
by at most a factor of `d²`. Only the two input legs are expanded in a basis.
A linear functional sending one to one recovers the output coefficients,
even in characteristics dividing `d`. -/
theorem descendWeighted {F : Type*} {L : Type*} [Field F] [Field L] [Algebra F L] [Module.Finite F L]
    {i j k r : ℕ} {W : Fin i → Fin j → Fin k → F}
    (h : WeightedRankLE (fun x y z => algebraMap F L (W x y z)) r) :
    WeightedRankLE W (r * Module.finrank F L ^ 2) := by
  classical
  obtain ⟨a, b, c, habc⟩ := h
  obtain ⟨π, hπ⟩ := Module.Projective.exists_dual_eq_one F (one_ne_zero : (1 : L) ≠ 0)
  let d := Module.finrank F L
  let B := Module.finBasis F L
  have expand (u v w : L) :
      ∑ l : Fin d, ∑ m : Fin d, B.repr u l * B.repr v m * π (B l * B m * w) =
        π (u * v * w) := by
    conv_rhs =>
      rw [← B.sum_repr u, Finset.sum_mul, Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl
    intro l _
    conv_rhs =>
      rw [← B.sum_repr v, Finset.mul_sum, Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, mul_assoc]
  rw [pow_two]
  let e : Fin r × Fin d × Fin d ≃ Fin (r * (d * d)) :=
    ((Equiv.refl (Fin r)).prodCongr finProdFinEquiv).trans finProdFinEquiv
  refine ⟨fun l x => B.repr (a (e.symm l).1 x) (e.symm l).2.1,
    fun l y => B.repr (b (e.symm l).1 y) (e.symm l).2.2,
    fun l z => π (B (e.symm l).2.1 * B (e.symm l).2.2 * c (e.symm l).1 z), ?_⟩
  intro x y z
  rw [← e.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, expand, ← map_sum, habc]
  split_ifs <;> simp [Algebra.algebraMap_eq_smul_one, hπ]

theorem descendRank {F : Type*} {L : Type*} [Field F] [Field L] [Algebra F L] [Module.Finite F L]
    {i j k r : ℕ} (h : RankLE L i j k r) : RankLE F i j k (r * Module.finrank F L ^ 2) := by
  have h' : WeightedRankLE (fun (_ : Fin i) (_ : Fin j) (_ : Fin k) => algebraMap F L 1) r := by
    simpa only [map_one, WeightedRankLE, RankLE] using h
  exact descendWeighted (F := F) (W := fun _ _ _ => 1) h'

end Unification.OmegaNetworks.Circuit.Rectangle

/-!
# Invariance under field extension

Specialize the finitely many coefficients to a finite extension, take
tensor powers there, then pay the degree-squared overhead just once.
-/

namespace Unification.OmegaNetworks.Circuit.Rectangle
open Filter

variable {F K : Type*} [Field F] [Field K] {a b c s : ℝ}

theorem RankLE.cut {i j k i' j' k' r : ℕ} (h : RankLE F i j k r)
    (hi : i' ≤ i) (hj : j' ≤ j) (hk : k' ≤ k) : RankLE F i' j' k' r := by
  obtain ⟨A, B, C, h⟩ := h
  let e {i j i' j' : ℕ} (hi : i' ≤ i) (hj : j' ≤ j) (x : Pos i' j') : Pos i j :=
    (Fin.castLE hi x.1, Fin.castLE hj x.2)
  refine ⟨fun l x => A l (e hi hk x), fun l y => B l (e hk hj y),
    fun l z => C l (e hi hj z), ?_⟩
  intro x y z
  simpa [e, Fin.ext_iff] using h (e hi hk x) (e hk hj y) (e hi hj z)

theorem exponent_le_of_rank {n i j k r : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hn : 2 ≤ n) (hi : side n a ≤ i) (hj : side n b ≤ j) (hk : side n c ≤ k)
    (hr : RankLE F i j k r) (hs : (r : ℝ) ≤ (n : ℝ) ^ s) : exponent F a b c ≤ s :=
  csInf_le ⟨_, fun _ h => areas_le_admissible h⟩ (admissible_of_rank hn ha hb hc hi hj hk hr hs)

private theorem rank_pos {n r : ℕ} (hn : 2 ≤ n)
    (hr : RankLE F (side n a) (side n b) (side n c) r) : 0 < (r : ℝ) := by
  have h : 0 < n := by omega
  exact_mod_cast (Nat.mul_pos (side_pos h a) (side_pos h b)).trans_le (hr.area (side_pos h c))

theorem exponent_lt_of_rank {n r : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hn : 2 ≤ n)
    (hr : RankLE F (side n a) (side n b) (side n c) r)
    (hs : (r : ℝ) < (n : ℝ) ^ s) : exponent F a b c < s := by
  have hn1 : 1 < (n : ℝ) := by exact_mod_cast hn
  let t := Real.log (r : ℝ) / Real.log (n : ℝ)
  have ht : (n : ℝ) ^ t = r := by
    rw [Real.rpow_def_of_pos (by linarith), show Real.log (n : ℝ) * t = Real.log (r : ℝ) by
      dsimp [t]; exact mul_div_cancel₀ _ (Real.log_pos hn1).ne', Real.exp_log (rank_pos hn hr)]
  exact (exponent_le_of_rank ha hb hc hn le_rfl le_rfl le_rfl hr ht.ge).trans_lt
    ((Real.rpow_lt_rpow_left_iff hn1).mp (ht.trans_lt hs))

/-- A fixed cost multiplier is absorbed in a single sufficiently high power. -/
theorem absorb_overhead {n r D : ℕ} (hn : 2 ≤ n) (hr : 0 < (r : ℝ))
    (hs : (r : ℝ) < (n : ℝ) ^ s) :
    ∃ k : ℕ, 2 ≤ n ^ k ∧ ((r ^ k * D : ℕ) : ℝ) < ((n ^ k : ℕ) : ℝ) ^ s := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hr).mpr hs)
  obtain ⟨k, hk, hbig⟩ :=
    ((eventually_ge_atTop 1).and (ht.eventually_gt_atTop (D : ℝ))).exists
  refine ⟨k, hn.trans ?_, ?_⟩
  · simpa using pow_le_pow_right₀ (show 1 ≤ n by omega) hk
  · rw [div_pow, lt_div_iff₀ (pow_pos hr k)] at hbig
    rw [Nat.cast_mul, Nat.cast_pow r, Nat.cast_pow n, mul_comm]
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg n), mul_comm (k : ℝ),
      Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    exact hbig

private theorem descend_saving [Algebra F K] {n r : ℕ} (hn : 2 ≤ n)
    (hr : RankLE K (side n a) (side n b) (side n c) r) (hs : (r : ℝ) < (n : ℝ) ^ s) :
    ∃ N R : ℕ, 2 ≤ N ∧ RankLE F (side N a) (side N b) (side N c) R ∧
      (R : ℝ) < (N : ℝ) ^ s := by
  obtain ⟨L, _, _, _, hL⟩ := finiteExtensionRank (F := F) hr
  obtain ⟨k, hk, hbig⟩ := absorb_overhead (D := Module.finrank F L ^ 2) hn (rank_pos hn hr) hs
  have h := descendRank (F := F) (hL.pow k)
  exact ⟨_, _, hk, h.cut (side_pow le_rfl k) (side_pow le_rfl k) (side_pow le_rfl k), hbig⟩

theorem exponent_lt_iff_rank (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    exponent F a b c < s ↔
    ∃ n r : ℕ, 2 ≤ n ∧ RankLE F (side n a) (side n b) (side n c) r ∧
      (r : ℝ) < (n : ℝ) ^ s := by
  constructor
  · intro h
    obtain ⟨t, ht, hts⟩ := exists_lt_of_csInf_lt ⟨_, volume_admissible F ha hb hc⟩ h
    by_contra! hn
    apply hts.not_ge (le_admissible_of_cost ht ?_)
    intro n m hn' hm
    by_contra! hm'
    obtain ⟨N, R, hN, hR, hsave⟩ :=
      descend_saving (F := F) (s := s) hn' (bilinearize hm) (by exact_mod_cast hm')
    exact hsave.not_ge (hn N R hN hR)
  · rintro ⟨n, r, hn, hr, hs⟩
    exact exponent_lt_of_rank ha hb hc hn hr hs

theorem exponent_extension (F K : Type*) [Field F] [Field K] [Algebra F K]
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : exponent K a b c = exponent F a b c := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨n, r, hn, hr, hs⟩ := (exponent_lt_iff_rank ha hb hc).mp h
    exact lt_irrefl _ (exponent_lt_of_rank ha hb hc hn (hr.map (algebraMap F K)) hs)
  · by_contra! h
    obtain ⟨n, r, hn, hr, hs⟩ := (exponent_lt_iff_rank ha hb hc).mp h
    exact lt_irrefl _ ((exponent_lt_iff_rank ha hb hc).mpr (descend_saving (F := F) hn hr hs))

end Unification.OmegaNetworks.Circuit.Rectangle
