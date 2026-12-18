-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardSeam
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Fusion width

At fixed input and output energies, a bounded-energy combination of
states at the first site realizes each matrix unit. The proof works
over the integers and over every field.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere

variable (R : Type*) [CommRing R]

/-- Twice the single-species cutoff at doubled energies `e,g`. -/
def width (e g : ℕ) : ℝ := (Real.sqrt e + Real.sqrt g) ^ 2 + (Real.sqrt e + Real.sqrt g)

namespace Width

variable (w : Bool → ℝ)

private abbrev Label := Slot ⊕ Mark 1

private def K : Label → Label → R
  | .inl _, .inl _ => 0
  | .inl x, .inr y => test R (start w x) (order w x) y
  | .inr x, .inl y => -test R (start w y) (order w y) x
  | .inr x, .inr y => pairing R x y

private theorem skew (x y : Label) : K R w y x = -K R w x y := by
  cases x <;> cases y <;> simp only [K, neg_zero, neg_neg]
  exact pairing_skew R _ _

private theorem diag (x : Label) : K R w x x = 0 := by
  cases x <;> simp [K, pairing_self]

private def source (i : Mode 1) : Label := .inr (.origin, i)

private def dest (i : Slot) : Label := .inr (mark i)

private theorem evaluate (c a b : Wedge 1) :
    wick (K R w) (c.val.map source ++ (slots a b).map dest) =
      fusion R c.val a.val b.val := by
  have he : c.val.map source ++ (slots a b).map dest =
      (marks .origin c.val ++ marks .middle a.val ++ marks .infinity b.val.reverse).map Sum.inr := by
    simp [slots, source, dest, mark, marks, Function.comp_def]
  rw [he, wick_map]
  rfl

private theorem tests (xs : List Slot) :
    ∃ v : Wedge 1 →₀ R, (∀ y ∈ v.support, energy y.val ≤ (xs.map (cost w)).sum ∧
      y.val.length = xs.length) ∧
      ∀ a b : Wedge 1,
        Finsupp.linearCombination R (fun t => fusion R t.val a.val b.val) v =
          wick (K R w) (xs.map Sum.inl ++ (slots a b).map dest) := by
  obtain ⟨v, hv, he⟩ := substitute_modes (skew R w) (diag R w) Sum.inl source (cost w) (by
    intro x
    refine ⟨Finset.range (order w x + 1), fun i => (-1) ^ i * (order w x).choose i,
      fun i => (0, start w x + i), ?_, ?_⟩
    · simp only [Finset.mem_range, cost]
      omega
    · rintro (y | y)
      · simp [K, source, test_origin]
      · rfl) xs []
  refine ⟨v, fun y hy => ?_, fun a b => ?_⟩
  · simpa [energy] using hv y hy
  · simpa only [List.nil_append, List.map_nil, evaluate] using
      (he [] ((slots a b).map dest)).symm

end Width

open Width Classical

/-- Matrix units can be realized keeping the total number of generators. -/
theorem fusion_width_length (a b : Wedge 1) :
    ∃ v : Wedge 1 →₀ R,
      (∀ t ∈ v.support, (energy t.val : ℝ) ≤ width (energy a.val) (energy b.val) ∧
        t.val.length = a.val.length + b.val.length) ∧
      ∀ a' b' : Wedge 1, energy a'.val = energy a.val → energy b'.val = energy b.val →
        Finsupp.linearCombination R (fun t => fusion R t.val a'.val b'.val) v =
          if a = a' ∧ b = b' then 1 else 0 := by
  let w (s : Bool) := if s then Real.sqrt (energy b.val) else Real.sqrt (energy a.val)
  obtain ⟨v, hv, he⟩ := tests R w (slots a b).reverse
  refine ⟨v, ?_, ?_⟩
  · intro t ht
    obtain ⟨h, hlen⟩ := hv t ht
    rw [List.map_reverse, List.sum_reverse] at h
    exact ⟨(Nat.cast_le.mpr h).trans (slots_cost w a b rfl rfl), by simpa [slots, Nat.add_comm] using hlen⟩
  · intro a' b' ha hb
    have wa : w false = Real.sqrt (energy a'.val) := by rw [ha]; rfl
    have wb : w true = Real.sqrt (energy b'.val) := by rw [hb]; rfl
    have hp (h : (slots a b).Perm (slots a' b')) := slots_inj h
    have hc : slots a b = slots a' b' ↔ a = a' ∧ b = b' :=
      ⟨fun h => hp (by rw [h]), fun ⟨h, i⟩ => by rw [h, i]⟩
    rw [he]
    have h := wick_pivot (K R w) Sum.inl dest (Width.weight w) (fun x => 0 < w x.1)
      (fun _ hx => weight_pos w hx) (fun _ _ => rfl) (test_pivot R w)
      (slots a b) (slots a' b') (slots_valid w a b rfl rfl) (slots_valid w a' b' wa wb)
      (slots_nodup a b) (fun h => hc.mpr (hp h))
      (by rw [slots_weight w a b rfl rfl, slots_weight w a' b' wa wb])
    simpa only [hc] using h

/-- The input and output basis indices of the desired matrix unit are
`a,b`. A single state realizes it on the entire pair of levels. -/
theorem fusion_width (a b : Wedge 1) :
    ∃ v : Wedge 1 →₀ R,
      (∀ t ∈ v.support, (energy t.val : ℝ) ≤ width (energy a.val) (energy b.val)) ∧
      ∀ a' b' : Wedge 1, energy a'.val = energy a.val → energy b'.val = energy b.val →
        Finsupp.linearCombination R (fun t => fusion R t.val a'.val b'.val) v =
          if a = a' ∧ b = b' then 1 else 0 := by
  obtain ⟨v, hv, he⟩ := fusion_width_length R a b
  exact ⟨v, fun t ht => (hv t ht).1, he⟩

end Unification.OmegaNetworks.Sphere

/-!
# Selecting fusion terms by a common functional

After clearing poles a family is a polynomial of degree at most `N`.
The order at infinity is then `N - P.natDegree`. A single functional
annihilating the span of cheap tensors keeps the total order of the
first surviving coefficients over all collision charts at most `N`.
Energies are recorded in half-integer units.
-/

noncomputable section

namespace Unification.OmegaNetworks.Routing

open Finset Polynomial
open scoped Classical

variable {F B : Type*} [Field F]

def jetAt (N : ℕ) (d : Option F) (i : ℕ) : F[X] →ₗ[F] F :=
  match d with
  | none => lcoeff F (N - i)
  | some s => (lcoeff F i).comp (taylor (-s))

private def firstOrder (N : ℕ) (P : F[X]) : Option F → ℕ
  | none => N - P.natDegree
  | some s => P.rootMultiplicity (-s)

private theorem jet_first (P : F[X]) {N : ℕ} (hP : P ≠ 0) (hN : P.natDegree ≤ N)
    (d : Option F) : jetAt N d (firstOrder N P d) P ≠ 0 := by
  cases d with
  | none =>
    change P.coeff (N - (N - P.natDegree)) ≠ 0
    rw [Nat.sub_sub_self hN, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hP
  | some s =>
    change ((taylor (-s)) P).coeff (P.rootMultiplicity (-s)) ≠ 0
    rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply, coeff_natTrailingDegree_ne_zero]
    simpa using hP

private theorem sum_first (P : F[X]) {N : ℕ} (hN : P.natDegree ≤ N)
    (D : Finset (Option F)) : ∑ d ∈ D, firstOrder N P d ≤ N := by
  have hs : D ⊆ insertNone (eraseNone D) := by
    intro d hd
    cases d <;> simp [hd]
  let S := (eraseNone D).image Neg.neg
  have h : ∑ z ∈ S, P.roots.count z ≤ P.natDegree := calc
    _ ≤ ∑ z ∈ S ∪ P.roots.toFinset, P.roots.count z := sum_le_sum_of_subset subset_union_left
    _ = P.roots.card := Multiset.sum_count_eq_card (fun _ hz => mem_union_right _ (Multiset.mem_toFinset.mpr hz))
    _ ≤ _ := card_roots' _
  rw [show S = _ from rfl, sum_image neg_injective.injOn] at h
  simp_rw [count_roots] at h
  apply le_trans (sum_le_sum_of_subset hs)
  rw [sum_insertNone]
  change N - P.natDegree + (∑ z ∈ eraseNone D, P.rootMultiplicity (-z)) ≤ N
  omega

variable [Fintype B]

private theorem scalarize (f : (B → F) →ₗ[F] F) (P : B → F[X]) {N : ℕ}
    (hn : ∀ b, (P b).natDegree ≤ N) :
    ∃ Q : F[X], Q.natDegree ≤ N ∧ ∀ g : F[X] →ₗ[F] F, g Q = f (fun b => g (P b)) := by
  let c (b : B) := f (Pi.single b 1)
  refine ⟨∑ b, c b • P b, ?_, fun g => ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
    exact (natDegree_smul_le _ _).trans (hn b)
  rw [map_sum, ← univ_sum_single (fun b => g (P b)), map_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm, ← smul_eq_mul]
  dsimp only [c]
  rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]

/-- Each local jet lies in the span of candidates costing at most twice
its order. If one value survives modulo `W`, select a surviving candidate
in every chart with a *joint* budget of twice the degree bound. -/
theorem select_fusions {T : Option F → Type*} [∀ d, Nonempty (T d)] (D : Finset (Option F)) (P : B → F[X]) (N : ℕ)
    (term : ∀ d, T d → B → F) (cost : ∀ d, T d → ℕ)
    (hn : ∀ b, (P b).natDegree ≤ N)
    (hjet : ∀ d ∈ D, ∀ i ≤ N, (fun b => jetAt N d i (P b)) ∈
      Submodule.span F {v | ∃ t : T d, cost d t ≤ 2 * i ∧ term d t = v})
    (W : Submodule F (B → F)) (s : F) (he : (fun b => (P b).eval s) ∉ W) :
    ∃ t : ∀ d, T d, (∀ d ∈ D, term d (t d) ∉ W) ∧
      ∑ d ∈ D, cost d (t d) ≤ 2 * N := by
  have h := mt (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).mp he
  push Not at h
  obtain ⟨f, hf, hval⟩ := h
  obtain ⟨Q, hN, hQ⟩ := scalarize f P hn
  have hne : Q ≠ 0 := by
    intro hz
    apply hval
    simpa [hz] using (hQ (leval s)).symm
  have hsum := sum_first Q hN D
  have ex (d : Option F) (hd : d ∈ D) :
      ∃ t, cost d t ≤ 2 * firstOrder N Q d ∧ term d t ∉ W := by
    have hm : firstOrder N Q d ≤ N :=
      (single_le_sum (fun _ _ => Nat.zero_le _) hd).trans hsum
    by_contra! hall
    have hw : (fun b => jetAt N d (firstOrder N Q d) (P b)) ∈ W := by
      apply (Submodule.span_le.mpr ?_) (hjet d hd _ hm)
      rintro _ ⟨t, ht, rfl⟩
      exact hall t ht
    apply jet_first Q hne hN d
    rw [hQ]
    exact (Submodule.mem_dualAnnihilator f).mp hf _ hw
  choose! t ht ht' using ex
  refine ⟨t, ht', (sum_le_sum ht).trans ?_⟩
  rw [← mul_sum]
  exact Nat.mul_le_mul_left _ hsum

end Unification.OmegaNetworks.Routing
end

section
/-!
# Secant widths and incidence energy

The unit-mass transport inequality in the proof of the secant bound gives a
width for each line, with a bound on the sum of their squares. Transport along
a short segment, followed by squared distance comparison, lets us use those
widths directly, without introducing angles or first variation.
-/

namespace Unification.OmegaNetworks.Routing

open Finset

variable {Y : Type*} [MetricSpace Y]

/-- The transport bound controls the loss in the law of cosines, summed
over the points incident with a line. -/
theorem secant_comparison {E : Type*} (C : Comparison Y) (S : Finset E)
    (x : E → Y) (o z : Y) (b : ℝ)
    (h : ∀ m : Y, (∑ i ∈ S, dist o (x i) ^ 2) ≤
      b * dist o m + ∑ i ∈ S, dist o (x i) * dist m (x i)) :
    (∑ i ∈ S, dist o (x i) ^ 2) + S.card * dist o z ^ 2 ≤
      (∑ i ∈ S, dist (x i) z ^ 2) + 2 * b * dist o z := by
  let B := (S.card : ℝ) * dist o z ^ 2
  have hB : 0 ≤ B := by positivity
  apply le_of_forall_pos_le_add
  intro ε hε
  let t := min 1 (ε / (1 + B))
  have ht : 0 < t := lt_min zero_lt_one (by positivity)
  have he : t * B ≤ ε := calc
    _ ≤ t * (1 + B) := mul_le_mul_of_nonneg_left (by linarith) ht.le
    _ ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨m, hm, hcmp⟩ := C o z t ht.le (min_le_left _ _)
  have hl := h m
  rw [hm] at hl
  have hu : ∑ i ∈ S, 2 * (dist o (x i) * dist m (x i)) ≤
      ∑ i ∈ S, ((2 - t) * dist o (x i) ^ 2 + t * dist (x i) z ^ 2 -
        t * (1 - t) * dist o z ^ 2) := by
    apply sum_le_sum
    intro i _
    rw [dist_comm (x i) z]
    nlinarith only [hcmp (x i), sq_nonneg (dist o (x i) - dist m (x i))]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hu
  have hh : (∑ i ∈ S, dist o (x i) ^ 2) + B ≤
      (∑ i ∈ S, dist (x i) z ^ 2) + 2 * b * dist o z + t * B := by
    refine le_of_mul_le_mul_left ?_ ht
    dsimp [B]
    linarith only [hu, hl]
  exact hh.trans (add_le_add_right he _)

variable {A L E : Type*} [Fintype L] [Fintype E] [DecidableEq L]

/-- Raw sums over flags. In a biregular graph the normalized left hand
side uses the uniform distribution on each class of vertices. -/
theorem incidence_of_widths (C : Comparison Y) (p : E → A) (l : E → L)
    (x : A → Y) (y : L → Y) (o : Y) (b : L → ℝ) {s : ℕ} (hs : 0 < s)
    (hc : ∀ k, #{i | l i = k} = s)
    (transport : ∀ k m, (∑ i with l i = k, dist o (x (p i)) ^ 2) ≤
      b k * dist o m + ∑ i with l i = k, dist o (x (p i)) * dist m (x (p i)))
    {t : ℝ} (ht : 0 ≤ t)
    (budget : t ^ 2 * ∑ k, b k ^ 2 ≤ (s : ℝ) * ∑ i, dist o (x (p i)) ^ 2) :
    (t - 1) * (∑ i, (dist o (x (p i)) ^ 2 + dist o (y (l i)) ^ 2)) ≤
      t * ∑ i, dist (x (p i)) (y (l i)) ^ 2 := by
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have step (k : L) :
      (s : ℝ) * ((t - 1) *
        ∑ i with l i = k, (dist o (x (p i)) ^ 2 + dist o (y (l i)) ^ 2)) +
        s * (∑ i with l i = k, dist o (x (p i)) ^ 2) ≤
      s * (t * ∑ i with l i = k, dist (x (p i)) (y (l i)) ^ 2) + t ^ 2 * b k ^ 2 := by
    have eqn (f : E → L → ℝ) :
        ∑ i with l i = k, f i (l i) = ∑ i with l i = k, f i k :=
      sum_congr rfl (fun i hi => congrArg (f i) (mem_filter.mp hi).2)
    rw [eqn (fun i v => dist o (x (p i)) ^ 2 + dist o (y v) ^ 2),
      eqn (fun i v => dist (x (p i)) (y v) ^ 2), sum_add_distrib, sum_const, hc, nsmul_eq_mul]
    have h := secant_comparison C {i | l i = k} (fun i => x (p i)) o (y k) (b k) (transport k)
    rw [hc] at h
    linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hs'.le ht),
      sq_nonneg ((s : ℝ) * dist o (y k) - t * b k)]
  have htotal := sum_le_sum (s := univ) (fun k _ => step k)
  simp only [sum_add_distrib, ← mul_sum, sum_fiberwise] at htotal
  refine le_of_mul_le_mul_left ?_ hs'
  rw [sum_add_distrib]
  linarith only [htotal, budget]

variable [Fintype A]

/-- The fused widths on the retained lines, after dropping the nonnegative
contributions of omitted secants. Here `n + 1` counts *all* secants
through each point. This is the input from the spectral spaces argument. -/
def SecantBound (p : E → A) (l : E → L) (x : A → Y) (o : Y) (n : ℕ) : Prop :=
  ∃ b : L → ℝ, (∑ k, b k ^ 2) ≤ n * ∑ a, dist o (x a) ^ 2 ∧
    ∀ k m, (∑ i with l i = k, dist o (x (p i)) ^ 2) ≤
      b k * dist o m + ∑ i with l i = k, dist o (x (p i)) * dist m (x (p i))

variable [DecidableEq A]

theorem uniform_sum (p : E → A) {j : ℕ} (hp : ∀ a, #{i | p i = a} = j) (f : A → ℝ) :
    ∑ i, f (p i) = j * ∑ a, f a := by
  rw [← sum_fiberwise univ p, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  calc
    _ = ∑ i with p i = a, f a :=
      sum_congr rfl (fun i hi => congrArg f (mem_filter.mp hi).2)
    _ = _ := by rw [sum_const, hp, nsmul_eq_mul]

/-- The projective degrees are `s = q+1`, `j = n+1`. For affine points
of order `Q` with `q+1` retained directions they are `s = n = Q`,
`j = q+1`. In both cases `q*n ≤ j*s`. -/
theorem regular_incidence (C : Comparison Y) (p : E → A) (l : E → L)
    (x : A → Y) (y : L → Y) (o : Y) {j s n q : ℕ} (hs : 0 < s)
    (hp : ∀ a, #{i | p i = a} = j) (hl : ∀ k, #{i | l i = k} = s)
    (hd : q * n ≤ j * s) (h : SecantBound p l x o n) :
    (Real.sqrt q - 1) * (∑ i, (dist o (x (p i)) ^ 2 + dist o (y (l i)) ^ 2)) ≤
      Real.sqrt q * ∑ i, dist (x (p i)) (y (l i)) ^ 2 := by
  obtain ⟨b, hb, htrans⟩ := h
  apply incidence_of_widths C p l x y o b hs hl htrans (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (Nat.cast_nonneg _), uniform_sum p hp (fun a => dist o (x a) ^ 2)]
  calc
    _ ≤ q * (n * ∑ a, dist o (x a) ^ 2) := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
    _ ≤ (j : ℝ) * s * (∑ a, dist o (x a) ^ 2) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity)
    _ = _ := by ring

theorem incidence_bound (C : Comparison Y) (p : E → A) (l : E → L)
    (x : A → Y) (y : L → Y) (o : Y) {j s n : ℕ} (hs : 0 < s)
    (hp : ∀ a, #{i | p i = a} = j) (hl : ∀ k, #{i | l i = k} = s)
    (hd : 100 * n ≤ j * s) (h : SecantBound p l x o n) :
    9 * (∑ i, (dist o (x (p i)) ^ 2 + dist o (y (l i)) ^ 2)) ≤
      10 * ∑ i, dist (x (p i)) (y (l i)) ^ 2 := by
  have e := regular_incidence C p l x y o hs hp hl hd h
  have hr : Real.sqrt 100 = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [hr] at e
  exact e

end Unification.OmegaNetworks.Routing
end

section
/-! A slope in the base field, or the vertical direction. -/

namespace Unification.OmegaNetworks.Routing

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def projection (a : Fin 2 → V) : Option K → V
  | none => a 0
  | some t => a 1 - t • a 0

def affineGraph (i : (Fin 2 → V) × Option K) : Option K × V :=
  (i.2, projection i.1 i.2)

end Unification.OmegaNetworks.Routing
end

/-! Finite arrangements of affine points and their secants. -/

noncomputable section

namespace Unification.OmegaNetworks.Routing

open Finset
open scoped Classical

variable {F : Type*} [Field F]

def through (a b : Fin 2 → F) : Option F × F :=
  if a 0 = b 0 then (none, a 0)
  else
    let d := (a 1 - b 1) / (a 0 - b 0)
    (some d, a 1 - d * a 0)

theorem through_left (a b : Fin 2 → F) :
    projection a (through a b).1 = (through a b).2 := by
  unfold through
  split <;> rfl

theorem through_right (a b : Fin 2 → F) :
    projection b (through a b).1 = (through a b).2 := by
  unfold through
  split
  · rename_i h
    exact h.symm
  · rename_i h
    simp only [projection, smul_eq_mul]
    linear_combination div_mul_cancel₀ (a 1 - b 1) (sub_ne_zero.mpr h)

theorem eq_through {a b : Fin 2 → F} {k : Option F × F} (h : a ≠ b)
    (ha : projection a k.1 = k.2) (hb : projection b k.1 = k.2) : k = through a b := by
  obtain ⟨_ | d, z⟩ := k
  · change a 0 = z at ha
    change b 0 = z at hb
    simp [through, ha, hb]
  · change a 1 - d * a 0 = z at ha
    change b 1 - d * b 0 = z at hb
    have h₀ : a 0 ≠ b 0 := by
      intro he
      rw [he] at ha
      have h₁ := sub_left_inj.mp (ha.trans hb.symm)
      apply h
      funext i
      fin_cases i <;> assumption
    have hd : d = (a 1 - b 1) / (a 0 - b 0) := by
      apply (eq_div_iff (sub_ne_zero.mpr h₀)).mpr
      linear_combination hb - ha
    simp [through, h₀, ← hd, ha]

variable {A : Type*} [Fintype A]

def secantLines (a : A → Fin 2 → F) : Finset (Option F × F) :=
  ({i : A × A | i.1 ≠ i.2} : Finset _).image (fun i => through (a i.1) (a i.2))

theorem mem_secantLines {a : A → Fin 2 → F} (ha : Function.Injective a) (k : Option F × F) :
    k ∈ secantLines a ↔ ∃ i j, i ≠ j ∧ projection (a i) k.1 = k.2 ∧
      projection (a j) k.1 = k.2 := by
  constructor
  · intro h
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_image.mp h
    exact ⟨i, j, (mem_filter.mp hij).2, through_left _ _, through_right _ _⟩
  · rintro ⟨i, j, hij, hi, hj⟩
    exact mem_image.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hij⟩,
      (eq_through (ha.ne hij) hi hj).symm⟩

def pointSecants (a : A → Fin 2 → F) (i : A) : Finset (Option F × F) :=
  (secantLines a).filter fun k => projection (a i) k.1 = k.2

/-- Unit-mass conclusion of the secant argument, expressed with the
transport bounds for fused widths. `n+1` bounds the number of secants
through each marked point. -/
def Secants (F Y : Type*) [Field F] [MetricSpace Y] : Prop :=
  ∀ {A : Type} [Fintype A] (a : A → Fin 2 → F), Function.Injective a →
    ∀ n : ℕ, (∀ i, (pointSecants a i).card ≤ n + 1) →
    ∀ (x : A → Y) (o : Y), Bary x o →
    ∃ b : Option F × F → ℝ, (∑ k ∈ secantLines a, b k ^ 2) ≤ n * ∑ i, dist o (x i) ^ 2 ∧
      ∀ k ∈ secantLines a, ∀ m : Y, (∑ i with projection (a i) k.1 = k.2, dist o (x i) ^ 2) ≤
        b k * dist o m + ∑ i with projection (a i) k.1 = k.2, dist o (x i) * dist m (x i)

theorem Secants.widths {A L E : Type} [Fintype A] [Fintype L] [Fintype E] [DecidableEq L]
    {Y : Type*} [MetricSpace Y] (S : Secants F Y)
    (a : A → Fin 2 → F) (k : L → Option F × F)
    (ha : Function.Injective a) (hk : Function.Injective k)
    {n : ℕ} (hn : ∀ i, (pointSecants a i).card ≤ n + 1)
    (hmem : ∀ t, k t ∈ secantLines a) (p : E → A) (l : E → L)
    (he : Function.Injective fun i => (p i, l i))
    (hi : ∀ j t, projection (a j) (k t).1 = (k t).2 ↔ ∃ i, p i = j ∧ l i = t)
    (x : A → Y) (o : Y) (ho : Bary x o) : SecantBound p l x o n := by
  obtain ⟨b, hb, ht⟩ := S a ha n hn x o ho
  refine ⟨fun t => b (k t), ?_, fun t m => ?_⟩
  · refine le_trans ?_ hb
    rw [← sum_image (s := univ) (f := fun q => b q ^ 2) hk.injOn]
    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun t _ => hmem t)
      (fun _ _ _ => sq_nonneg _)
  · have eqn (f : A → ℝ) :
        ∑ i with l i = t, f (p i) = ∑ j with projection (a j) (k t).1 = (k t).2, f j := by
      refine sum_bij (fun i _ => p i) ?_ ?_ ?_ (fun _ _ => rfl)
      · exact fun i h => mem_filter.mpr ⟨mem_univ _, (hi _ _).mpr ⟨i, rfl, (mem_filter.mp h).2⟩⟩
      · exact fun i h j h' e => he (Prod.ext e ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm))
      · intro j h
        obtain ⟨i, hp, hl⟩ := (hi _ _).mp (mem_filter.mp h).2
        exact ⟨i, mem_filter.mpr ⟨mem_univ _, hl⟩, hp⟩
    rw [eqn (fun j => dist o (x j) ^ 2), eqn (fun j => dist o (x j) * dist m (x j))]
    exact ht _ (hmem t) m

end Unification.OmegaNetworks.Routing
end

/-!
# Deleting singleton blocks

The collision parameters are the secant directions and infinity.
For a singleton block testing its own site in the transport inequality
shows that its width pays at least the distance from the center.
-/

noncomputable section

namespace Unification.OmegaNetworks.Routing

open Finset
open scoped Classical

variable {F Y : Type*} [Field F] [MetricSpace Y] {A : Type} [Fintype A]

def directions (a : A → Fin 2 → F) : Finset (Option F) :=
  insert none ((secantLines a).image Prod.fst)

def blocks (a : A → Fin 2 → F) : Finset (Option F × F) :=
  (directions a ×ˢ univ).image (fun i => (i.1, projection (a i.2) i.1))

def pointsOn (a : A → Fin 2 → F) (k : Option F × F) : Finset A :=
  {i | projection (a i) k.1 = k.2}

theorem mem_blocks {a : A → Fin 2 → F} {k : Option F × F} :
    k ∈ blocks a ↔ k.1 ∈ directions a ∧ (pointsOn a k).Nonempty := by
  constructor
  · intro hk
    obtain ⟨⟨d, i⟩, hd, rfl⟩ := mem_image.mp hk
    exact ⟨(mem_product.mp hd).1, i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  · rintro ⟨hd, i, hi⟩
    exact mem_image.mpr ⟨(k.1, i), mem_product.mpr ⟨hd, mem_univ _⟩,
      Prod.ext rfl (mem_filter.mp hi).2⟩

theorem secants_subset_blocks (a : A → Fin 2 → F) (ha : Function.Injective a) :
    secantLines a ⊆ blocks a := by
  intro k hk
  obtain ⟨i, _, _, hi, _⟩ := (mem_secantLines ha k).mp hk
  exact mem_blocks.mpr ⟨mem_insert_of_mem (mem_image_of_mem Prod.fst hk),
    i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩

private theorem blocks_per_point (a : A → Fin 2 → F) (i : A) :
    #((blocks a).filter (fun k => projection (a i) k.1 = k.2)) = (directions a).card := by
  let f (d : Option F) := (d, projection (a i) d)
  have hf : Function.Injective f := fun _ _ e => congrArg Prod.fst e
  rw [← card_image_of_injective _ hf]
  congr 1
  ext k
  simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨hk, hi⟩
    exact ⟨k.1, (mem_blocks.mp hk).1, Prod.ext rfl hi⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨mem_blocks.mpr ⟨hd, i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩, rfl⟩

private theorem total_on_lines (a : A → Fin 2 → F) (r : A → ℝ)
    (s : Finset (Option F × F)) :
    ∑ k ∈ s, ∑ i ∈ pointsOn a k, r i =
      ∑ i, #({k ∈ s | projection (a i) k.1 = k.2}) * r i := by
  unfold pointsOn
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- Input from the rational-function fusion argument for sphere forms.
Finite collision parameters use the negative of the slope. -/
def CollisionBound (F Y : Type*) [Field F] [MetricSpace Y] : Prop :=
  ∀ {A : Type} [Fintype A] (a : A → Fin 2 → F), Function.Injective a → 1 < Fintype.card A →
    ∀ (x : A → Y) (o : Y), Bary x o →
    ∃ b : Option F × F → ℝ,
      (∑ k ∈ blocks a, b k ^ 2) ≤ ((directions a).card - 1 : ℝ) * ∑ i, dist o (x i) ^ 2 ∧
      ∀ k ∈ blocks a, ∀ m : Y, (∑ i ∈ pointsOn a k, dist o (x i) ^ 2) ≤
        b k * dist o m + ∑ i ∈ pointsOn a k, dist o (x i) * dist m (x i)

theorem CollisionBound.secants (H : CollisionBound F Y) : Secants F Y := by
  intro A _ a ha n hn x o ho
  rcases (secantLines a).eq_empty_or_nonempty with hempty | ⟨k, hk⟩
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · rw [hempty, sum_empty]
      positivity
    · simp [hempty]
  obtain ⟨i, j, hij, _⟩ := (mem_secantLines ha k).mp hk
  have hcard : 1 < Fintype.card A := one_lt_card.mpr ⟨i, mem_univ _, j, mem_univ _, hij⟩
  obtain ⟨b, hbudget, ht⟩ := H a ha hcard x o ho
  have hsub := secants_subset_blocks a ha
  refine ⟨b, ?_, fun k hk => ht k (hsub hk)⟩
  let r (i : A) := dist o (x i) ^ 2
  let mass (k : Option F × F) := ∑ i ∈ pointsOn a k, r i
  have hall : ∑ k ∈ blocks a, mass k = (directions a).card * ∑ i, r i := by
    simp [mass, total_on_lines, blocks_per_point, ← mul_sum]
  have hsec : ∑ k ∈ secantLines a, mass k ≤ ((n : ℝ) + 1) * ∑ i, r i := by
    simp only [mass, total_on_lines, mul_sum]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact_mod_cast hn i
  have hsing : ∑ k ∈ blocks a \ secantLines a, mass k ≤
      ∑ k ∈ blocks a \ secantLines a, b k ^ 2 := by
    refine sum_le_sum fun k hk => ?_
    obtain ⟨hb, hs⟩ := mem_sdiff.mp hk
    obtain ⟨i, hi⟩ := (mem_blocks.mp hb).2
    have he : pointsOn a k = {i} := by
      refine eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj => ?_⟩
      by_contra hne
      exact hs ((mem_secantLines ha k).mpr ⟨j, i, hne, (mem_filter.mp hj).2, (mem_filter.mp hi).2⟩)
    have hc := ht k hb (x i)
    simp only [he, sum_singleton, dist_self, mul_zero, add_zero] at hc
    simp only [mass, he, sum_singleton, r]
    nlinarith only [hc, sq_nonneg (b k - dist o (x i))]
  rw [← sum_sdiff hsub] at hall hbudget
  change _ ≤ (n : ℝ) * ∑ i, r i
  change _ ≤ _ * ∑ i, r i at hbudget
  linarith only [hall, hsec, hsing, hbudget]

end Unification.OmegaNetworks.Routing
end

/-!
# Clearing all poles of the moving sphere form

A marked point (a,b) has moving position aX+bY. For each
pair of points remove its vanishing linear factor from the common
denominator. This gives a polynomial contraction kernel and works
over any coefficient algebra, including truncated local rings.
-/

noncomputable section

namespace Unification.OmegaNetworks.Routing

open Finset Polynomial Sphere
open scoped Classical

variable {F R : Type*} [Field F] [CommRing R] [Algebra F R]
variable {A : Type} [Fintype A] {r : ℕ}

def linearFactor (X Y : R) : Option F → R
  | none => Y
  | some s => X + algebraMap F R s * Y

def collisionOffset (a : Fin 2 → F) : Option F → F
  | none => a 1
  | some _ => a 0

def position (a : Fin 2 → F) (X Y : R) : R :=
  algebraMap F R (a 0) * X + algebraMap F R (a 1) * Y

def denominator (D : Finset (Option F)) (X Y : R) : R :=
  ∏ d ∈ D, linearFactor X Y d

def pole (a b : Fin 2 → F) := (through a b).1

def reciprocalPoly (D : Finset (Option F)) (a b : Fin 2 → F) (X Y : R) : R :=
  let d := pole a b
  algebraMap F R (collisionOffset b d - collisionOffset a d)⁻¹ * denominator (D.erase d) X Y

def polynomialKernel (a : A → Fin 2 → F) (X Y : R) (i j : A × Mode r) : R :=
  Sphere.coeff i.2 j.2 (reciprocalPoly (directions a) (a i.1) (a j.1) X Y)

def correlatorPoly (a : A → Fin 2 → F) (X Y : R) (xs : List (A × Mode r)) : R :=
  wick (polynomialKernel a X Y) xs

private theorem pole_comm (a b : Fin 2 → F) : pole b a = pole a b := by
  by_cases h : a = b
  · rw [h]
  exact congrArg Prod.fst (eq_through h (through_right b a) (through_left b a))

theorem polynomial_skew (a : A → Fin 2 → F) (x y : A × Mode r) :
    polynomialKernel a (Polynomial.X : Polynomial F) 1 y x =
      -polynomialKernel a Polynomial.X 1 x y := by
  unfold polynomialKernel reciprocalPoly
  rw [pole_comm (a x.1) (a y.1)]
  dsimp only
  rw [← neg_sub (collisionOffset (a y.1) _) (collisionOffset (a x.1) _), inv_neg, map_neg, neg_mul, coeff_skew]

theorem pole_mem (a : A → Fin 2 → F) (i j : A) : pole (a i) (a j) ∈ directions a := by
  by_cases h : i = j
  · simp [h, pole, through, directions]
  · exact mem_insert_of_mem (mem_image_of_mem Prod.fst
      (mem_image.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩))

private theorem form_factor (d : Option F) :
    BinaryForm 1 (linearFactor (X : F[X]) 1 d) (linearFactor 1 X d) := by
  cases d with
  | none => simp [linearFactor, BinaryForm, reflect_one]
  | some s =>
    simp [linearFactor, BinaryForm, reflect_add, reflect_C]

private theorem form_denominator (D : Finset (Option F)) :
    BinaryForm D.card (denominator D (X : F[X]) 1) (denominator D 1 X) := by
  induction D using Finset.induction_on with
  | empty => simpa [denominator] using BinaryForm.const (1 : F)
  | @insert d D hd ih =>
    simpa [denominator, hd, Nat.add_comm] using (form_factor d).mul ih

theorem correlator_form (a : A → Fin 2 → F) (xs : List (A × Mode r)) :
    BinaryForm (((directions a).card - 1) * (weight xs / 2))
      (correlatorPoly a (X : F[X]) 1 xs) (correlatorPoly a 1 X xs) := by
  apply wick_form
  intro i j
  let D := directions a
  let d := pole (a i.1) (a j.1)
  let c := (collisionOffset (a j.1) d - collisionOffset (a i.1) d)⁻¹
  have hr := (BinaryForm.const c).mul (form_denominator (D.erase d))
  rw [zero_add, card_erase_of_mem (pole_mem a _ _)] at hr
  unfold polynomialKernel Sphere.coeff
  split
  · have ht := (BinaryForm.const
      ((-1 : F) ^ j.2.2 * (i.2.2 + j.2.2).choose j.2.2)).mul (hr.pow (i.2.2 + j.2.2 + 1))
    simpa [reciprocalPoly, c, d, D] using ht
  · exact BinaryForm.zero _

theorem correlator_map {S : Type*} [CommRing S] [Algebra F S] (f : R →ₐ[F] S)
    (a : A → Fin 2 → F) (X Y : R) (xs : List (A × Mode r)) :
    f (correlatorPoly a X Y xs) = correlatorPoly a (f X) (f Y) xs := by
  have hf (d : Option F) : f (linearFactor X Y d) = linearFactor (f X) (f Y) d := by
    cases d <;> simp [linearFactor]
  unfold correlatorPoly
  change f.toRingHom (wick _ _) = _
  rw [wick_hom]
  apply wick_eq_on
  intro i _ j _
  change f (polynomialKernel a X Y i j) = _
  simp only [polynomialKernel, Sphere.coeff]
  split <;> simp [reciprocalPoly, denominator, hf]

private theorem offset_ne (a b : Fin 2 → F) (h : a ≠ b) :
    collisionOffset b (pole a b) - collisionOffset a (pole a b) ≠ 0 := by
  by_cases h₀ : a 0 = b 0
  · have h₁ : a 1 ≠ b 1 := by
      intro he
      apply h
      funext j
      fin_cases j <;> assumption
    simpa [collisionOffset, pole, through, h₀] using sub_ne_zero.mpr h₁.symm
  · simpa [collisionOffset, pole, through, h₀] using sub_ne_zero.mpr (Ne.symm h₀)

private theorem factorization (a b : Fin 2 → F) (X Y : R) :
    let d := pole a b
    position b X Y - position a X Y =
      algebraMap F R (collisionOffset b d - collisionOffset a d) * linearFactor X Y d := by
  have eq : projection b (pole a b) = projection a (pole a b) :=
    (through_right a b).trans (through_left a b).symm
  generalize pole a b = d at *
  cases d with
  | none =>
    change b 0 = a 0 at eq
    simp only [collisionOffset, position, linearFactor, map_sub, eq]
    ring
  | some s =>
    change b 1 - s * b 0 = a 1 - s * a 0 at eq
    have e := congrArg (algebraMap F R) eq
    simp only [map_sub, map_mul] at e
    simp only [collisionOffset, position, linearFactor, map_sub]
    linear_combination Y * e

private theorem reciprocal_mul (D : Finset (Option F)) (a b : Fin 2 → F) (X Y : R)
    (h : a ≠ b) (hd : pole a b ∈ D) :
    reciprocalPoly D a b X Y * (position b X Y - position a X Y) = denominator D X Y := by
  rw [factorization]
  unfold reciprocalPoly
  dsimp only
  rw [mul_mul_mul_comm, ← map_mul, inv_mul_cancel₀ (offset_ne a b h), map_one, one_mul]
  exact prod_erase_mul _ _ hd

private theorem coeff_scale (x y : Mode r) (u v : R) :
    Sphere.coeff x y (u * v) = u ^ (x.2 + y.2 + 1) * Sphere.coeff x y v := by
  unfold Sphere.coeff
  split <;> simp [mul_pow, mul_left_comm, mul_assoc]

theorem correlator_specialize {E : Type*} [Field E] [Algebra F E] (a : A → Fin 2 → F) (X Y : E)
    (hD : denominator (directions a) X Y ≠ 0) (xs : List (A × Mode r)) :
    correlatorPoly a X Y xs = denominator (directions a) X Y ^ (weight xs / 2) *
      wick (fun i j => fieldKernel (position (a i.1) X Y, i.2) (position (a j.1) X Y, j.2)) xs := by
  rw [← wick_scale_energy]
  unfold correlatorPoly
  apply wick_eq_on
  intro i _ j _
  unfold polynomialKernel fieldKernel
  rw [← coeff_scale]
  congr 1
  by_cases h : a i.1 = a j.1
  · simp [h, reciprocalPoly]
  · have hm := reciprocal_mul (directions a) _ _ X Y h (pole_mem a _ _)
    have hn : position (a j.1) X Y - position (a i.1) X Y ≠ 0 := by
      intro hz
      exact hD (by rw [← hm, hz, mul_zero])
    exact (eq_mul_inv_iff_mul_eq₀ hn).mpr hm

def localX (z : R) : Option F → R
  | none => 1
  | some d => z - algebraMap F R d

def localY (z : R) : Option F → R
  | none => z
  | some _ => 1

theorem local_position (a : Fin 2 → F) (d : Option F) (z : R) :
    position a (localX z d) (localY z d) =
      algebraMap F R (projection a d) + z * algebraMap F R (collisionOffset a d) := by
  cases d <;> simp [position, projection, localX, localY, collisionOffset] <;> ring

private theorem shifted_inverse (u : R) (N : ℕ) (hu : u ^ N = 0) (δ Δ : F) (h : Δ ≠ 0) :
    (algebraMap F R Δ + u ^ 2 * algebraMap F R δ) *
      shifted u (algebraMap F R Δ⁻¹) (algebraMap F R (-δ)) N = 1 := by
  have he : algebraMap F R Δ⁻¹ * algebraMap F R Δ = 1 := by
    rw [← map_mul, inv_mul_cancel₀ h, map_one]
  rw [mul_comm, show algebraMap F R Δ + u ^ 2 * algebraMap F R δ =
    (1 - algebraMap F R (-δ) * u ^ 2 * algebraMap F R Δ⁻¹) * algebraMap F R Δ by
      rw [sub_mul, mul_assoc _ (algebraMap F R Δ⁻¹), he, map_neg]
      ring, ← mul_assoc, shifted_mul _ _ _ N hu, he]

private theorem local_reciprocal (D : Finset (Option F)) (a b : Fin 2 → F)
    (d : Option F) (hd : d ∈ D) (hp : pole a b ∈ D) (u : R) (N : ℕ) (hu : u ^ N = 0) :
    let X := localX (u ^ 2) d
    let Y := localY (u ^ 2) d
    let Δ := projection b d - projection a d
    let δ := collisionOffset b d - collisionOffset a d
    reciprocalPoly D a b X Y = denominator (D.erase d) X Y *
      (if Δ = 0 then algebraMap F R δ⁻¹
        else u ^ 2 * shifted u (algebraMap F R Δ⁻¹) (algebraMap F R (-δ)) N) := by
  intro X Y Δ δ
  by_cases he : a = b
  · simp [he, reciprocalPoly, Δ, δ]
  by_cases h : Δ = 0
  · rw [ite_eq_left h]
    have hpole : d = pole a b := congrArg Prod.fst
      (eq_through (k := (d, projection a d)) he rfl (sub_eq_zero.mp h))
    simp [reciprocalPoly, ← hpole, δ, mul_comm]
  · rw [ite_eq_right h]
    have eq : position b X Y - position a X Y =
        algebraMap F R Δ + u ^ 2 * algebraMap F R δ := by
      simp only [X, Y, Δ, δ, local_position, map_sub]
      ring
    have hm := reciprocal_mul D a b X Y he hp
    rw [eq, show denominator D X Y = denominator (D.erase d) X Y * u ^ 2 by
      rw [denominator, ← prod_erase_mul D _ hd]
      congr 1
      cases d <;> simp [linearFactor, X, Y, localX, localY]] at hm
    rw [← mul_assoc, ← hm, mul_assoc, shifted_inverse u N hu _ _ h, mul_one]

/-- After factoring a common scalar, the local polynomial is the
normalized motion kernel at every finite order. -/
theorem local_correlator (a : A → Fin 2 → F) (d : Option F) (hd : d ∈ directions a)
    (u : R) (N : ℕ) (hu : u ^ N = 0) (xs : List (A × Mode r)) :
    let X := localX (u ^ 2) d
    let Y := localY (u ^ 2) d
    correlatorPoly a X Y xs = denominator ((directions a).erase d) X Y ^ (weight xs / 2) *
      wick (clusterKernel u N (fun i => projection (a i) d) (fun i => collisionOffset (a i) d)) xs := by
  intro X Y
  rw [← wick_scale_energy]
  unfold correlatorPoly
  apply wick_eq_on
  intro i _ j _
  unfold polynomialKernel clusterKernel
  rw [local_reciprocal (directions a) _ _ d hd (pole_mem a _ _) u N hu, coeff_scale]

end Unification.OmegaNetworks.Routing
end

/-! Reading polynomial coefficients from truncated local fusion identities. -/

noncomputable section

namespace Unification.OmegaNetworks.Routing

open Polynomial Sphere Finset
open scoped Classical

variable {F : Type*} [Field F] {A : Type} [Fintype A] {r : ℕ}

private theorem jet_local (a : A → Fin 2 → F) (d : Option F) (xs : List (A × Mode r))
    {i N : ℕ} (hi : i ≤ N) (hN : ((directions a).card - 1) * (weight xs / 2) = N) :
    jetAt N d i (correlatorPoly a (X : F[X]) 1 xs) =
      (correlatorPoly a (localX (X ^ 2 : F[X]) d) (localY (X ^ 2) d) xs).coeff (2 * i) := by
  have he := correlator_map (expand F 2) a (localX (X : F[X]) d) (localY X d) xs
  have he' : expand F 2 (correlatorPoly a (localX (X : F[X]) d) (localY X d) xs) =
      correlatorPoly a (localX (X ^ 2 : F[X]) d) (localY (X ^ 2) d) xs := by
    cases d <;> simpa [localX, localY] using he
  rw [← he', coeff_expand_mul' (by decide : 0 < 2)]
  cases d with
  | none =>
    change _ = (correlatorPoly a 1 X xs).coeff i
    rw [← (correlator_form a xs).2, hN, coeff_reflect, revAt_le hi]
    rfl
  | some s =>
    change ((taylor (-s)) (correlatorPoly a X 1 xs)).coeff i = _
    have hc := correlator_map (aeval (X - C s)) a X 1 xs
    simp only [aeval_X, map_one] at hc
    rw [taylor_apply, map_neg, ← sub_eq_add_neg]
    exact congrArg (fun P : F[X] => P.coeff i) hc

abbrev JetRing (F : Type*) [Field F] (M : ℕ) := AdjoinRoot (X ^ M : F[X])
def jetVar (F : Type*) [Field F] (M : ℕ) : JetRing F M := AdjoinRoot.mk (X ^ M) X

theorem jetVar_pow (F : Type*) [Field F] (M : ℕ) : jetVar F M ^ M = 0 := by
  rw [jetVar, ← map_pow, AdjoinRoot.mk_eq_zero]

private theorem jetRing_coeff {M i : ℕ} (hi : i < M) (P Q : F[X])
    (h : AdjoinRoot.mkₐ (X ^ M) P = AdjoinRoot.mkₐ (X ^ M) Q) : P.coeff i = Q.coeff i := by
  have e := X_pow_dvd_iff.mp (AdjoinRoot.mk_eq_mk.mp h) i hi
  rwa [coeff_sub, sub_eq_zero] at e

variable {B T : Type*} [Fintype T]

/-- The same scalar multiplies all coordinates, so after clearing the
denominator the jet still lies in the span of low energy terms. -/
theorem jets_of_fusion (a : A → Fin 2 → F) (xs : B → List (A × Mode r))
    (d : Option F) (hd : d ∈ directions a) (H N M : ℕ)
    (hw : ∀ b, weight (xs b) / 2 = H) (hN : ((directions a).card - 1) * H = N)
    (hM : 2 * N < M) (term : T → B → F) (cost : T → ℕ)
    (hf : ∀ b, wick (clusterKernel (jetVar F M) M
        (fun i => projection (a i) d) (fun i => collisionOffset (a i) d)) (xs b) =
      ∑ t, jetVar F M ^ cost t * algebraMap F (JetRing F M) (term t b))
    (i : ℕ) (hi : i ≤ N) :
    (fun b => jetAt N d i (correlatorPoly a (X : F[X]) 1 (xs b))) ∈
      Submodule.span F {v | ∃ t, cost t ≤ 2 * i ∧ term t = v} := by
  let f := AdjoinRoot.mkₐ (X ^ M : F[X])
  let u := jetVar F M
  let x := localX (X ^ 2 : F[X]) d
  let y := localY (X ^ 2 : F[X]) d
  let Q := denominator ((directions a).erase d) x y ^ H
  have hX : f X = u := rfl
  have hC (z : F) : f (C z) = AdjoinRoot.of (X ^ M) z := rfl
  have hx : f x = localX (u ^ 2) d := by cases d <;> simp [x, localX, hX, hC]
  have hy : f y = localY (u ^ 2) d := by cases d <;> simp [y, localY, hX]
  have hq : f Q = denominator ((directions a).erase d) (localX (u ^ 2) d) (localY (u ^ 2) d) ^ H := by
    have hl (k : Option F) : f (linearFactor x y k) = linearFactor (f x) (f y) k := by
      cases k <;> simp [linearFactor, hC]
    simp only [Q, denominator, map_pow, map_prod, hl, hx, hy]
  have he (b : B) : f (correlatorPoly a x y (xs b)) =
      f (∑ t, Q * X ^ (cost t) * C (term t b)) := by
    rw [correlator_map, hx, hy, local_correlator a d hd u M (jetVar_pow F M), hw, hf b,
      ← hq, mul_sum, map_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [map_mul, map_mul, map_pow f X, hX, mul_assoc]
    rfl
  have eqn : (fun b => jetAt N d i (correlatorPoly a (X : F[X]) 1 (xs b))) =
      ∑ t, (Q * X ^ (cost t)).coeff (2 * i) • term t := by
    funext b
    rw [jet_local a d (xs b) hi (by rw [hw, hN]), jetRing_coeff (by omega : 2 * i < M) _ _ (he b)]
    simp only [finsetSum_coeff, coeff_mul_C, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [eqn]
  refine Submodule.sum_mem _ fun t _ => ?_
  by_cases h : cost t ≤ 2 * i
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, h, rfl⟩)
  · rw [coeff_mul_X_pow', ite_eq_right h, zero_smul]
    exact Submodule.zero_mem _

end Unification.OmegaNetworks.Routing
end

/-!
# series reconstruction for moving insertions

Use a common denominator. At a point with pole bound `d`, remove
`(X-z)^d` from the denominator. Coefficient `i` of the resulting regular
quotient is series coefficient `i-d`. The reconstruction weights do not
depend on the numerator, so they act simultaneously on every tensor entry.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Motion

open Polynomial
variable {K : Type*} [Field K]

/-- Polynomial denominator for the specified bounds at distinct marks. -/
def poles (s : Finset K) (d : K → ℕ) : K[X] := ∏ z ∈ s, (X - C z) ^ d z

theorem degree_poles (s : Finset K) (d : K → ℕ) :
    (poles s d).natDegree = ∑ z ∈ s, d z := by
  unfold poles
  rw [natDegree_prod_of_monic _ _ (fun z _ => (monic_X_sub_C z).pow _)]
  simp

theorem poles_eval {s : Finset K} {z : K} (d : K → ℕ) (h : z ∉ s) :
    (poles s d).eval z ≠ 0 := by
  rw [poles, eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro t ht
  simp only [eval_pow, eval_sub, eval_X, eval_C]
  exact pow_ne_zero _ (sub_ne_zero.mpr (fun he => h (he ▸ ht)))

theorem poles_split [DecidableEq K] {s : Finset K} {z : K} (d : K → ℕ) (h : z ∈ s) :
    poles s d = (X - C z) ^ d z * poles (s.erase z) d :=
  (Finset.mul_prod_erase _ _ h).symm

/-- Coefficient of degree `i` in the regular quotient `p(z + X) / q(z + X)`. -/
def jet (z : K) (q : K[X]) (i : ℕ) : K[X] →ₗ[K] K where
  toFun p := PowerSeries.coeff i ((taylor z p : PowerSeries K) * (taylor z q : PowerSeries K)⁻¹)
  map_add' p p' := by simp only [map_add, Polynomial.coe_add, add_mul]
  map_smul' c p := by simp only [map_smul, Polynomial.coe_smul, smul_mul_assoc, RingHom.id_apply]

theorem jet_zero (z : K) (q p : K[X]) : jet z q 0 p = p.eval z / q.eval z := by
  unfold jet
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, taylor_coeff_zero, div_eq_mul_inv]

/-- Formal expansion of the quotient `p/q` at `z`. -/
def laurent (z : K) (p q : K[X]) : LaurentSeries K :=
  HahnSeries.ofPowerSeries ℤ K (taylor z p) / HahnSeries.ofPowerSeries ℤ K (taylor z q)

private theorem shifted_laurent (z : K) (p q : K[X]) (d : ℕ) (hq : q.eval z ≠ 0) :
    laurent z p ((X - C z) ^ d * q) = HahnSeries.single (-(d : ℤ)) 1 *
      HahnSeries.ofPowerSeries ℤ K ((taylor z p : PowerSeries K) * (taylor z q : PowerSeries K)⁻¹) := by
  let f := HahnSeries.ofPowerSeries ℤ K
  let a : PowerSeries K := taylor z p
  let b : PowerSeries K := taylor z q
  have hb : PowerSeries.constantCoeff b ≠ 0 := by simpa [b, taylor_coeff_zero] using hq
  have inv : f b⁻¹ = (f b)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, PowerSeries.inv_mul_cancel b hb, map_one])
  have den : (taylor z ((X - C z) ^ d * q) : PowerSeries K) = PowerSeries.X ^ d * b := by
    simp [b]
  change laurent z p _ = _ * f (a * b⁻¹)
  unfold laurent
  rw [den, map_mul, HahnSeries.ofPowerSeries_X_pow, div_eq_mul_inv, mul_inv_rev,
    HahnSeries.inv_single, inv_one, map_mul, inv]
  change f a * ((f b)⁻¹ * _) = _
  ac_rfl

theorem coeff_below (z : K) (p q : K[X]) (d : ℕ) (hq : q.eval z ≠ 0) (j : ℤ) (hj : j < -(d : ℤ)) :
    (laurent z p ((X - C z) ^ d * q)).coeff j = 0 := by
  rw [shifted_laurent _ _ _ _ hq, HahnSeries.coeff_single_mul, one_mul,
    PowerSeries.coeff_coe, ite_eq_left (by omega)]

theorem coeff_laurent (z : K) (p q : K[X]) (d : ℕ) (hq : q.eval z ≠ 0) (i : ℕ) :
    (laurent z p ((X - C z) ^ d * q)).coeff ((i : ℤ) - d) = jet z q i p := by
  rw [shifted_laurent _ _ _ _ hq, sub_eq_add_neg, HahnSeries.coeff_single_mul_add, one_mul,
    HahnSeries.ofPowerSeries_apply_coeff]
  rfl

/-- Multiplying by the invertible regular denominator preserves vanishing
of the first `n` coefficients. -/
theorem dvd_of_jet {z : K} {p q : K[X]} (hq : q.eval z ≠ 0) {n : ℕ}
    (hv : ∀ i < n, jet z q i p = 0) : (X - C z) ^ n ∣ p := by
  let a : PowerSeries K := taylor z p
  let b : PowerSeries K := taylor z q
  have hb : PowerSeries.constantCoeff b ≠ 0 := by simpa [b, taylor_coeff_zero] using hq
  have h : PowerSeries.X ^ n ∣ a * b⁻¹ := PowerSeries.X_pow_dvd_iff.mpr hv
  have ha : PowerSeries.X ^ n ∣ a := by
    simpa only [mul_assoc, PowerSeries.inv_mul_cancel b hb, mul_one] using dvd_mul_of_dvd_left h b
  have hp : X ^ n ∣ taylor z p := by
    simpa only [X_pow_dvd_iff, PowerSeries.X_pow_dvd_iff, a, coeff_coe] using ha
  obtain ⟨w, hw⟩ := hp
  refine ⟨taylor (-z) w, ?_⟩
  simpa [taylor_taylor, sub_eq_add_neg] using congrArg (taylor (-z)) hw

theorem zero_of_jets (s : Finset K) (n : K → ℕ) (q : K → K[X]) (hq : ∀ z ∈ s, (q z).eval z ≠ 0)
    {p : K[X]} (hp : p.natDegree < ∑ z ∈ s, n z)
    (hv : ∀ z ∈ s, ∀ i < n z, jet z (q z) i p = 0) : p = 0 := by
  by_contra h
  have hd : poles s n ∣ p := by
    apply Finset.prod_dvd_of_coprime
    · exact fun _ _ _ _ he => (pairwise_coprime_X_sub_C Function.injective_id he).pow
    · exact fun z hz => dvd_of_jet (hq z hz) (hv z hz)
  exact (hp.not_ge (by simpa only [degree_poles] using natDegree_le_of_dvd hd h))

private theorem reconstruct {ι : Type*} [Fintype ι] (f : ι → K[X] →ₗ[K] K) (D : ℕ)
    (h : ∀ p : K[X], p.natDegree ≤ D → (∀ i, f i p = 0) → p = 0) (l : K[X] →ₗ[K] K) :
    ∃ c : ι → K, ∀ p : K[X], p.natDegree ≤ D → l p = ∑ i, c i * f i p := by
  classical
  let V := degreeLE K (D : WithBot ℕ)
  let e := LinearMap.pi (fun i => (f i).comp V.subtype)
  have hi : e.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply Subtype.ext
    exact h x (natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp x.property)) (congrFun hx)
  obtain ⟨g, hg⟩ := e.exists_leftInverse_of_injective hi
  let a := (l.comp V.subtype).comp g
  refine ⟨fun i => a (Pi.single i 1), fun p hp => ?_⟩
  let x : V := ⟨p, mem_degreeLE.mpr (natDegree_le_iff_degree_le.mp hp)⟩
  have hx : g (e x) = x := DFunLike.congr_fun hg x
  calc
    l p = a (e x) := by change l p = l (g (e x)); rw [hx]
    _ = ∑ i, a (Pi.single i (e x i)) := by rw [← map_sum, Finset.univ_sum_single]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have eqn : Pi.single i (e x i) = f i p • (Pi.single i (1 : K) : ι → K) := by
        ext j
        simp [Pi.single_apply, e, x, mul_ite]
      rw [eqn, map_smul, smul_eq_mul, mul_comm]

/-- More regular evaluations than the numerator degree suffice to recover
every linear coefficient, including every series jet. -/
theorem reconstruct_regular (s : Finset K) (q : K[X]) (hq : ∀ z ∈ s, q.eval z ≠ 0)
    (D : ℕ) (hD : D < s.card) (l : K[X] →ₗ[K] K) :
    ∃ c : s → K, ∀ p : K[X], p.natDegree ≤ D →
      l p = ∑ z : s, c z * (p.eval z.val / q.eval z.val) := by
  have h (p : K[X]) (hp : p.natDegree ≤ D) (hv : ∀ z : s, jet z.val q 0 p = 0) : p = 0 := by
    apply zero_of_jets s (fun _ => 1) (fun _ => q) hq (by simpa using hp.trans_lt hD)
    intro z hz i hi
    have : i = 0 := by omega
    subst i
    exact hv ⟨z, hz⟩
  simpa only [jet_zero] using reconstruct (fun z : s => jet z.val q 0) D h l

/-- Regular evaluations recover even a specified coefficient at a pole. -/
theorem recover_coefficient (s : Finset K) (q : K[X]) (hq : ∀ z ∈ s, q.eval z ≠ 0)
    (D : ℕ) (hD : D < s.card) (y : K) (i : ℤ) :
    ∃ c : s → K, ∀ p : K[X], p.natDegree ≤ D →
      (laurent y p q).coeff i = ∑ z : s, c z * (p.eval z.val / q.eval z.val) := by
  let l : K[X] →ₗ[K] K :=
    { toFun := fun p => (laurent y p q).coeff i
      map_add' := by intros; simp [laurent, add_div]
      map_smul' := by
        intro c p
        simp only [laurent, taylor_mul, taylor_C, Polynomial.smul_eq_C_mul, Polynomial.coe_mul,
          Polynomial.coe_C, map_mul, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, mul_div_assoc,
          HahnSeries.coeff_single_mul, sub_zero, smul_eq_mul, RingHom.id_apply] }
  exact reconstruct_regular s q hq D hD l

/-- The initial jets jointly determine any bounded-degree numerator
when their total length exceeds the degree bound. -/
theorem reconstruct_jets (s : Finset K) (n : K → ℕ) (q : K → K[X])
    (hq : ∀ z ∈ s, (q z).eval z ≠ 0) (D : ℕ) (hD : D < ∑ z ∈ s, n z) (l : K[X] →ₗ[K] K) :
    ∃ c : (Σ z : s, Fin (n z.val)) → K, ∀ p : K[X], p.natDegree ≤ D →
      l p = ∑ i, c i * jet i.1.val (q i.1.val) i.2.val p := by
  apply reconstruct
  intro p hp hv
  exact zero_of_jets s n q hq (hp.trans_lt hD) (fun z hz i hi => hv ⟨⟨z, hz⟩, ⟨i, hi⟩⟩)

/-- At seams keep orders through `-L`, at insertion marks through `-1`,
and at the designated collector through `g*L`. -/
def orders [DecidableEq K] (seams : Finset K) (collector : K) (d : K → ℕ) (g L : ℕ)
    (z : K) : ℕ :=
  if z ∈ seams then d z + 1 - L else d z + if z = collector then g * L + 1 else 0

omit [Field K] in
private theorem enough_orders [DecidableEq K] {s seams : Finset K} (hs : seams ⊆ s)
    {collector : K} (hc : collector ∈ s) (hc' : collector ∉ seams) (d : K → ℕ)
    {g : ℕ} (hg : seams.card ≤ g) (L : ℕ) :
    ∑ z ∈ s, d z < ∑ z ∈ s, orders seams collector d g L z := by
  have step (z : K) : d z + (if z = collector then g * L + 1 else 0) ≤
      orders seams collector d g L z + (if z ∈ seams then L else 0) := by
    unfold orders
    by_cases h : z ∈ seams
    · have hz : z ≠ collector := fun e => hc' (e ▸ h)
      simp only [ite_eq_left h, ite_eq_right hz, add_zero]
      omega
    · simp [h]
  have h := Finset.sum_le_sum (s := s) (fun z _ => step z)
  have he : s.filter (· ∈ seams) = seams := by ext z; simp [and_iff_right_of_imp (hs ·)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left hc,
    ← Finset.sum_filter, he, Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at h
  have := Nat.mul_le_mul_right L hg
  omega

/-- The same series reconstruction weights work for all numerators bounded
at infinity after division by the common denominator. -/
theorem reconstruct_motion [DecidableEq K] {s seams : Finset K} (hs : seams ⊆ s)
    {collector : K} (hc : collector ∈ s) (hc' : collector ∉ seams) (d : K → ℕ)
    {g : ℕ} (hg : seams.card ≤ g) (L : ℕ) (x : K) :
    ∃ c : (Σ z : s, Fin (orders seams collector d g L z.val)) → K, ∀ p : K[X],
      p.natDegree ≤ (poles s d).natDegree →
      p.eval x / (poles s d).eval x =
        ∑ i, c i * (laurent i.1.val p (poles s d)).coeff ((i.2.val : ℤ) - d i.1.val) := by
  have hD := enough_orders hs hc hc' d hg L
  rw [← degree_poles] at hD
  obtain ⟨c, he⟩ := reconstruct_jets s _ (fun z => poles (s.erase z) d)
    (fun z _ => poles_eval d (Finset.notMem_erase z s)) _ hD (jet x (poles s d) 0)
  refine ⟨c, fun p hp => ?_⟩
  rw [← jet_zero, he p hp]
  apply Finset.sum_congr rfl
  intro i _
  rw [poles_split d i.1.property, coeff_laurent _ _ _ _ (poles_eval d (Finset.notMem_erase _ _))]

end Unification.OmegaNetworks.Sphere.Motion
end

/-! # Reading series coefficients in the doubled collision coordinate -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Motion

open Polynomial
variable {K : Type*} [Field K]

theorem expand_taylor (P : ℕ) (hP : P ≠ 0) (z : K) (p : K[X]) :
    PowerSeries.expand P hP (taylor z p : PowerSeries K) =
      (p.comp (X ^ P + C z) : PowerSeries K) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, add_comp]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    simp [PowerSeries.expand_C]

theorem jet_of_dvd (z : K) (p q w : K[X]) (hq : q.eval z ≠ 0) (N i : ℕ) (hi : 2 * i < N)
    (he : X ^ N ∣ p.comp (X ^ 2 + C z) - q.comp (X ^ 2 + C z) * w) :
    jet z q i p = w.coeff (2 * i) := by
  let f := PowerSeries.expand (R := K) 2 (by decide)
  let a : PowerSeries K := taylor z p
  let b : PowerSeries K := taylor z q
  have hb : PowerSeries.constantCoeff b ≠ 0 := by simpa [b, taylor_coeff_zero] using hq
  have inv : f b * f b⁻¹ = 1 := by rw [← map_mul, PowerSeries.mul_inv_cancel b hb, map_one]
  have dvd : PowerSeries.X ^ N ∣ f a - f b * (w : PowerSeries K) := by
    obtain ⟨v, hv⟩ := he
    refine ⟨v, ?_⟩
    simpa only [a, b, f, expand_taylor, Polynomial.coe_sub, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_X] using congrArg (fun t : K[X] => (t : PowerSeries K)) hv
  have dvd' : PowerSeries.X ^ N ∣ f (a * b⁻¹) - (w : PowerSeries K) := by
    have e := dvd_mul_of_dvd_left dvd (f b⁻¹)
    rwa [sub_mul, mul_right_comm (f b), inv, one_mul, ← map_mul] at e
  have h := PowerSeries.X_pow_dvd_iff.mp dvd' (2 * i) hi
  change PowerSeries.coeff i (a * b⁻¹) = _
  simpa only [map_sub, sub_eq_zero, f, PowerSeries.coeff_expand_mul, coeff_coe] using h

end Unification.OmegaNetworks.Sphere.Motion
end

/-!
# Coupled motion in two coordinates

The two parameters are `z^P` and `z`, with `P` a characteristic
power. Pole bounds make the convolution at each order a finite sum.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Motion

open Polynomial
variable {K : Type*} [Field K]

def coupled (P : ℕ) (a b : K[X]) : K[X] := a.comp (X ^ P) * b

def pairs (P d e : ℕ) (j : ℤ) : Finset (ℤ × ℤ) :=
  let n := j + P * d + e
  if n < 0 then ∅ else
    ((Finset.range (n.toNat + 1)).filter (P ∣ ·)).image
      (fun i => (((i / P : ℕ) : ℤ) - d, n - i - e))

theorem mem_pairs {P d e : ℕ} {j : ℤ} {x : ℤ × ℤ} (h : x ∈ pairs P d e j) :
    P * x.1 + x.2 = j ∧ -(d : ℤ) ≤ x.1 ∧ -(e : ℤ) ≤ x.2 := by
  unfold pairs at h
  dsimp only at h
  split_ifs at h with he
  · simp at h
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  have he' : (P : ℤ) * ((i / P : ℕ) : ℤ) = i := by
    exact_mod_cast Nat.mul_div_cancel' hi.2
  simp only [mul_sub, he']
  have : 0 ≤ ((i / P : ℕ) : ℤ) := Int.natCast_nonneg _
  omega

def regular (z : K) (a b : K[X]) : PowerSeries K :=
  (taylor z a : PowerSeries K) * (taylor z b : PowerSeries K)⁻¹

theorem regular_mul (z : K) (a b : K[X]) (h : b.eval z ≠ 0) :
    regular z a b * (taylor z b : PowerSeries K) = taylor z a := by
  rw [regular, mul_assoc, PowerSeries.inv_mul_cancel, mul_one]
  simpa [taylor_coeff_zero] using h

variable (p l : ℕ) [ExpChar K p]

private theorem taylor_coupled (z : K) (a b : K[X]) :
    (taylor z (coupled (p ^ l) a b) : PowerSeries K) =
      PowerSeries.expand (p ^ l) (expChar_pow_pos K p l).ne'
        (taylor (z ^ (p ^ l)) a : PowerSeries K) * (taylor z b : PowerSeries K) := by
  rw [expand_taylor, coupled, taylor_mul, Polynomial.coe_mul, taylor_apply, comp_assoc,
    pow_comp, X_comp, add_pow_expChar_pow, map_pow]

private theorem regular_coupled (z : K) (a b c d : K[X])
    (hb : b.eval (z ^ (p ^ l)) ≠ 0) (hd : d.eval z ≠ 0) :
    regular z (coupled (p ^ l) a c) (coupled (p ^ l) b d) =
      PowerSeries.expand (p ^ l) (expChar_pow_pos K p l).ne' (regular (z ^ (p ^ l)) a b) *
        regular z c d := by
  have he : (coupled (p ^ l) b d).eval z ≠ 0 := by simp [coupled, hb, hd]
  have ht : (taylor z (coupled (p ^ l) b d) : PowerSeries K) ≠ 0 := by
    intro hh
    apply he
    simpa only [constantCoeff_coe, taylor_coeff_zero, map_zero] using congrArg PowerSeries.constantCoeff hh
  apply mul_right_cancel₀ ht
  rw [regular_mul _ _ _ he, taylor_coupled p l, taylor_coupled p l,
    mul_mul_mul_comm, ← map_mul, regular_mul _ _ _ hb, regular_mul _ _ _ hd]

theorem coupled_poles (z : K) (q₁ q₂ : K[X]) (d e : ℕ) :
    coupled (p ^ l) ((X - C (z ^ (p ^ l))) ^ d * q₁) ((X - C z) ^ e * q₂) =
      (X - C z) ^ (p ^ l * d + e) * coupled (p ^ l) q₁ q₂ := by
  unfold coupled
  rw [mul_comp, pow_comp, sub_comp, X_comp, C_comp, map_pow, ← sub_pow_expChar_pow,
    ← pow_mul, mul_mul_mul_comm, ← pow_add]

/-- Convolve the two series expansions. The first coordinate moves at
`p^l` times the order of the second. No choice of numerator enters the
summation range. -/
theorem coupled_coeff (z : K) (a b q₁ q₂ : K[X]) (d e : ℕ)
    (h₁ : q₁.eval (z ^ (p ^ l)) ≠ 0) (h₂ : q₂.eval z ≠ 0) (j : ℤ) :
    let P := p ^ l
    let Q₁ := (X - C (z ^ P)) ^ d * q₁
    let Q₂ := (X - C z) ^ e * q₂
    (laurent z (coupled P a b) (coupled P Q₁ Q₂)).coeff j =
      ∑ v ∈ pairs P d e j, (laurent (z ^ P) a Q₁).coeff v.1 * (laurent z b Q₂).coeff v.2 := by
  intro P Q₁ Q₂
  have hq : (coupled P q₁ q₂).eval z ≠ 0 := by simp [coupled, P, h₁, h₂]
  have eqn : coupled P Q₁ Q₂ = (X - C z) ^ (P * d + e) * coupled P q₁ q₂ :=
    coupled_poles p l z q₁ q₂ d e
  rw [eqn]
  let n : ℤ := j + P * d + e
  by_cases low : n < 0
  · rw [coeff_below _ _ _ _ hq _ (by unfold n at low; push_cast; omega)]
    rw [pairs, ite_eq_left low, Finset.sum_empty]
  have hn : ((n.toNat : ℕ) : ℤ) - (P * d + e : ℕ) = j := by dsimp [n] at *; omega
  have hl := coeff_laurent z (coupled P a b) (coupled P q₁ q₂) (P * d + e) hq n.toNat
  rw [hn] at hl
  rw [hl]
  change PowerSeries.coeff n.toNat (regular z (coupled P a b) (coupled P q₁ q₂)) = _
  rw [regular_coupled p l z a q₁ b q₂ h₁ h₂, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_expand, ite_mul, zero_mul, ← Finset.sum_filter]
  have he : Function.Injective (fun i : ℕ => (((i / P : ℕ) : ℤ) - d, n - i - e)) := by
    intro x y h
    have h' := congrArg Prod.snd h
    dsimp only at h'
    omega
  rw [pairs, ite_eq_right low, Finset.sum_image he.injOn]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  change _ = (laurent _ a Q₁).coeff (((i / P : ℕ) : ℤ) - d) * (laurent z b Q₂).coeff (n - i - e)
  have hi' : n - i = ((n.toNat - i : ℕ) : ℤ) := by omega
  rw [hi', coeff_laurent _ _ _ _ h₁, coeff_laurent _ _ _ _ h₂]
  rfl

end Unification.OmegaNetworks.Sphere.Motion
end

/-!
# Two-site fusion

Specialize the cluster expansion to offsets zero and one. Pairing the
translated modes with the reversed output wedge gives the matrix entry
used in transposition at a seam.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere

variable {F R : Type*} [Field F] [CommRing R] [Algebra F R] {r : ℕ}

def offsets (F : Type*) [Field F] (a x : List (Mode r)) : List (Site F r) :=
  a.map (0, ·) ++ x.map (1, ·)

private def place (F : Type*) [Field F] : Mark r → Site F r ⊕ Mode r
  | (.origin, x) => .inl (0, x)
  | (.middle, x) => .inl (1, x)
  | (_, x) => .inr x

theorem translate_zero (x y : Mode r) :
    translate ((0 : F), x) y = if x = y then 1 else 0 := by
  unfold translate
  by_cases hs : x.1 = y.1
  · simp only [Prod.ext_iff, hs, true_and, ↓reduceIte]
    rcases lt_trichotomy x.2 y.2 with h | h | h
    · simp [h.ne, zero_pow (Nat.sub_ne_zero_of_lt h)]
    · simp [h]
    · simp [h.ne', Nat.choose_eq_zero_of_lt h]
  · simp [Prod.ext_iff, hs]

private theorem block_place (x y : Mark r) (hx : x.1 ≠ .dual) (hy : y.1 ≠ .dual) :
    blockPair (place F x) (place F y) = pairing F x y := by
  obtain ⟨s, x⟩ := x
  obtain ⟨t, y⟩ := y
  cases s <;> cases t <;> try contradiction
  all_goals
    simp only [place, blockPair, translate_zero]
  case middle.origin =>
    rw [fieldKernel_skew (0, y) (1, x), pairing_skew F (.origin, y) (.middle, x)]
    simp [fieldKernel, coeff, pairing]
    rfl
  all_goals
    by_cases h : x.1 = y.1 <;>
      simp [fieldKernel, coeff, translate, pairing, Prod.ext_iff, h, eq_comm, pow_succ]
  all_goals rfl

theorem blockCoeff_offsets (a x : List (Mode r)) (b : Wedge r) :
    blockCoeff (offsets F a x) b = fusion F a x b.val := by
  let xs := marks .origin a ++ marks .middle x ++ marks .infinity b.val.reverse
  have h : ∀ z ∈ xs, z.1 ≠ .dual := by
    simp only [xs, marks, List.forall_mem_append, List.forall_mem_map]
    simp
  have e : (offsets F a x).map Sum.inl ++ b.val.reverse.map Sum.inr = xs.map (place F) := by
    simp [xs, marks, offsets, List.map_map, Function.comp_def, place]
  unfold blockCoeff fusion
  rw [e, wick_map]
  exact wick_eq_on _ _ _ (fun z hz t ht => block_place z t (h z hz) (h t ht))

/-- Two sites at `c` and `c + u²`, scaled by `u` to their doubled
energies to remove the pole. Spectators stay at fixed positions. -/
def collision (c : F) (u : R) (N : ℕ) (a x : List (Mode r)) (ys : List (Site F r)) : R :=
  wick (Cluster.pair u N) ((offsets F a x).map (.moving c) ++ ys.map .fused)

/-- Exact through degree `N-1`, with no invertibility assumption on two. -/
theorem fusion_expansion (c : F) (u : R) (N : ℕ) (hu : u ^ N = 0)
    (a x : List (Mode r)) (ys : List (Site F r)) :
    collision c u N a x ys =
      ∑ b : LevelLE r N, u ^ energy b.val.val * algebraMap F R (fusion F a x b.val.val) *
        algebraMap F R (wick fieldKernel (b.val.val.map (c, ·) ++ ys)) := by
  have h := Cluster.block u N c hu (offsets F a x) [] (ys.map .fused)
    (by simp) (by simp only [List.forall_mem_map, Cluster.belongs, not_false_eq_true, implies_true])
  simp only [List.nil_append, blockCoeff_offsets] at h
  rw [collision, h]
  apply Finset.sum_congr rfl
  intro b _
  have e := wick_map (Cluster.pair u N) Cluster.Leg.fused (b.val.val.map (c, ·) ++ ys)
  simpa only [List.map_append, List.map_map, Function.comp_def, Cluster.pair, wick_hom]
    using congrArg (fun t => u ^ energy b.val.val * algebraMap F R (fusion F a x b.val.val) * t) e

end Unification.OmegaNetworks.Sphere
end

/-!
# Moving one insertion on a sphere

The affine trajectories consist of the identity and the constant maps
to the stationary marks. Clearing the finite collisions gives a numerator
whose degree does not exceed the denominator degree.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Motion

open Polynomial Routing
open scoped Classical
variable {F : Type} {R : Type*} [Field F] [CommRing R] [Algebra F R] {r : ℕ}

def trajectories (s : Finset F) : Option s → Fin 2 → F
  | none => ![1, 0]
  | some z => ![0, z.val]

def direction (z : F) := some (-z)

private theorem injective_direction : Function.Injective (direction (F := F)) :=
  fun _ _ h => neg_injective (Option.some.inj h)

theorem directions_eq (s : Finset F) :
    directions (trajectories s) = insert none (s.image direction) := by
  ext d
  constructor
  · intro h
    rcases Finset.mem_insert.mp h with he | h
    · exact Finset.mem_insert.mpr (.inl he)
    obtain ⟨_, hl, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hl
    cases i <;> cases j <;> simp [trajectories, through, direction, div_neg]
  · intro h
    rcases Finset.mem_insert.mp h with he | h
    · simp [he, directions]
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
    simpa [pole, through, trajectories, direction] using
      pole_mem (trajectories s) none (some ⟨z, hz⟩)

private theorem none_not_mem (s : Finset F) : none ∉ s.image direction := by
  simp [direction]

theorem denominator_eq (s : Finset F) (x : R) :
    denominator (directions (trajectories s)) x 1 =
      ∏ z ∈ s, (x - algebraMap F R z) := by
  rw [directions_eq, denominator, Finset.prod_insert (none_not_mem s),
    Finset.prod_image injective_direction.injOn]
  simp [linearFactor, direction, sub_eq_add_neg]

theorem erase_direction (s : Finset F) (x : F) :
    (directions (trajectories s)).erase (some (-x)) = directions (trajectories (s.erase x)) := by
  rw [directions_eq, directions_eq]
  ext y
  simp [direction]
  grind

def numerator (s : Finset F) (xs : List (Option s × Mode r)) : F[X] :=
  correlatorPoly (trajectories s) X 1 xs

def denominatorPoly (s : Finset F) (xs : List (Option s × Mode r)) : F[X] :=
  poles s (fun _ => weight xs / 2)

theorem degree_numerator (s : Finset F) (xs : List (Option s × Mode r)) :
    (numerator s xs).natDegree ≤ (denominatorPoly s xs).natDegree := by
  have h := (correlator_form (trajectories s) xs).1
  rw [directions_eq, Finset.card_insert_of_notMem (none_not_mem s),
    Finset.card_image_of_injective _ injective_direction] at h
  simpa [numerator, denominatorPoly, degree_poles] using h

theorem aeval_poles (s : Finset F) (e : ℕ) (x : R) :
    aeval x (poles s (fun _ => e)) = denominator (directions (trajectories s)) x 1 ^ e := by
  simp only [poles, map_prod, map_pow, map_sub, aeval_X, aeval_C, denominator_eq, Finset.prod_pow]

/-- Place the moving insertion at an arbitrary extension-field point. -/
def atPoint {E : Type*} [Field E] [Algebra F E] {s : Finset F}
    (x : E) (j : Option s × Mode r) : Site E r :=
  (j.1.elim x (fun z => algebraMap F E z.val), j.2)

/-- This specialization is valid even at a transcendental point over a
finite field. -/
theorem eval_sphere_over {E : Type*} [Field E] [Algebra F E] (s : Finset F)
    (xs : List (Option s × Mode r)) (x : E) (hx : ∀ z ∈ s, x ≠ algebraMap F E z) :
    aeval x (numerator s xs) / aeval x (denominatorPoly s xs) =
      wick fieldKernel (xs.map (atPoint x)) := by
  have hd : denominator (directions (trajectories s)) x 1 ≠ 0 := by
    rw [denominator_eq]
    exact Finset.prod_ne_zero_iff.mpr fun z hz => sub_ne_zero.mpr (hx z hz)
  have hp (z : Option s) : position (trajectories s z) x 1 =
      z.elim x (fun t => algebraMap F E t.val) := by
    cases z <;> simp [position, trajectories]
  rw [wick_map, numerator, denominatorPoly, aeval_poles, correlator_map, aeval_X, map_one,
    correlator_specialize _ _ _ hd, mul_div_cancel_left₀ _ (pow_ne_zero _ hd)]
  simp only [hp, atPoint]

theorem eval_sphere (s : Finset F) (xs : List (Option s × Mode r)) (x : F) (hx : x ∉ s) :
    (numerator s xs).eval x / (denominatorPoly s xs).eval x =
      wick fieldKernel (xs.map (atPoint x)) := by
  have hr : ∀ z ∈ s, x ≠ algebraMap F F z := by
    intro z hz h
    exact hx (h ▸ hz)
  simpa only [coe_aeval_eq_eval] using eval_sphere_over s xs x hr

end Unification.OmegaNetworks.Sphere.Motion
end

/-!
# series coefficients of a moving insertion

At a collision with a stationary mark only the two incident blocks are
fused. All other marks are spectators. Remove their weight and the
regular denominator from the truncated polynomial identity.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Motion

open Polynomial Routing
open scoped Classical
variable {F R : Type} [Field F] [CommRing R] [Algebra F R] {r : ℕ} {s : Finset F}

/-- Stationary modes, moving modes, then spectators. -/
def triple (c : s) (a x : List (Mode r)) (ys : List (s × Mode r)) :
    List (Option s × Mode r) :=
  a.map (some c, ·) ++ x.map (none, ·) ++ ys.map (fun y => (some y.1, y.2))

def spectators (ys : List (s × Mode r)) : List (Site F r) := ys.map (fun y => (y.1.val, y.2))

private def leg (c : s) : Option s × Mode r → Cluster.Leg F r
  | (none, i) => .moving c.val (1, i)
  | (some d, i) => if d = c then .moving c.val (0, i) else .fused (d.val, i)

private def scale (u : R) (c : s) : Option s × Mode r → R
  | (none, _) => 1
  | (some d, i) => if d = c then 1 else Cluster.weight u i

private theorem moving_fixed (u : R) (N : ℕ) (c d : F) (x : Site F r) (y : Mode r)
    (h : c ≠ d) :
    Cluster.pair u N (.moving c x) (.moving d (0, y)) =
      Cluster.weight u y * Cluster.pair u N (.moving c x) (.fused (d, y)) := by
  simp only [Cluster.pair, h, ↓reduceIte, mul_assoc, mul_left_comm]

private theorem fixed_moving (u : R) (N : ℕ) (c d : F) (x : Site F r) (y : Mode r)
    (h : c ≠ d) :
    Cluster.pair u N (.moving d (0, y)) (.moving c x) =
      Cluster.weight u y * Cluster.pair u N (.fused (d, y)) (.moving c x) := by
  rw [Cluster.pair_skew u N (.moving c x), moving_fixed _ _ _ _ _ _ h,
    Cluster.pair_skew u N (.moving c x), mul_neg]

private theorem both_fixed (u : R) (N : ℕ) (hu : u ^ N = 0) (c d : F) (x y : Mode r) :
    Cluster.pair u N (.moving c (0, x)) (.moving d (0, y)) =
      Cluster.weight u x * Cluster.weight u y * Cluster.pair u N (.fused (c, x)) (.fused (d, y)) := by
  by_cases h : c = d
  · simp [Cluster.pair, h, fieldKernel, Sphere.coeff]
  · have hs (z : R) : shifted u z 0 N = z := by simpa using shifted_mul u z 0 N hu
    simp only [Cluster.pair, h, ↓reduceIte, Cluster.sep, sub_self, map_zero, hs, fieldKernel]
    unfold Sphere.coeff
    split <;> simp only [map_pow, map_mul, map_natCast, map_zero, map_one, map_neg]

private theorem normalized_kernel (u : R) (N : ℕ) (hu : u ^ N = 0) (c : s)
    (x y : Option s × Mode r) :
    clusterKernel u N (fun i => projection (trajectories s i) (some (-c.val)))
      (fun i => collisionOffset (trajectories s i) (some (-c.val))) x y =
        scale u c x * scale u c y * Cluster.pair u N (leg c x) (leg c y) := by
  have eq (x y : Option s × Mode r) :
      clusterKernel u N (fun i => projection (trajectories s i) (some (-c.val)))
        (fun i => collisionOffset (trajectories s i) (some (-c.val))) x y =
      Cluster.pair u N
        (.moving (projection (trajectories s x.1) (some (-c.val)))
          (collisionOffset (trajectories s x.1) (some (-c.val)), x.2))
        (.moving (projection (trajectories s y.1) (some (-c.val)))
          (collisionOffset (trajectories s y.1) (some (-c.val)), y.2)) :=
    by rw [Cluster.pair_moving]; rfl
  rw [eq]
  rcases x with ⟨_|d, x⟩ <;> rcases y with ⟨_|e, y⟩ <;>
    simp [collisionOffset, projection, trajectories, leg, scale]
  · split_ifs with he
    · simp [he]
    · exact moving_fixed u N _ _ _ _ (Subtype.val_injective.ne (Ne.symm he))
  · split_ifs with hd
    · simp [hd]
    · exact fixed_moving u N _ _ _ _ (Subtype.val_injective.ne (Ne.symm hd))
  · by_cases hd : d = c <;> by_cases he : e = c <;> simp [hd, he]
    · exact moving_fixed u N _ _ _ _ (Subtype.val_injective.ne (Ne.symm he))
    · exact fixed_moving u N _ _ _ _ (Subtype.val_injective.ne (Ne.symm hd))
    · exact both_fixed u N hu _ _ _ _

private theorem normalized_wick (u : R) (N : ℕ) (hu : u ^ N = 0) (c : s)
    (a x : List (Mode r)) (ys : List (s × Mode r)) (hy : ∀ y ∈ ys, y.1 ≠ c) :
    wick (clusterKernel u N (fun i => projection (trajectories s i) (some (-c.val)))
      (fun i => collisionOffset (trajectories s i) (some (-c.val)))) (triple c a x ys) =
      u ^ weight ys * collision c.val u N a x (spectators ys) := by
  have fixed :
      (ys.map (fun y => scale u c (some y.1, y.2))).prod = u ^ weight ys ∧
      ys.map (fun y => leg c (some y.1, y.2)) = (spectators ys).map .fused := by
    induction ys with
    | nil => simp [weight, energy, spectators]
    | cons y ys ih =>
      simp only [List.forall_mem_cons] at hy
      obtain ⟨e, t⟩ := ih hy.2
      simp only [List.map_cons, List.prod_cons, weight_cons, pow_add, e, t]
      simp [leg, scale, hy.1, spectators, Cluster.weight, pow_add]
  rw [wick_eq_on _ _ _ (fun z _ t _ => normalized_kernel u N hu c z t), wick_scale_rows,
    ← wick_map]
  simp only [triple, List.map_append, List.map_map, List.prod_append, Function.comp_def, fixed.1, fixed.2]
  simp [leg, scale, collision, offsets, List.map_map, Function.comp_def]

private theorem local_numerator (u : R) (N : ℕ) (hu : u ^ N = 0) (c : s)
    (a x : List (Mode r)) (ys : List (s × Mode r)) (hy : ∀ y ∈ ys, y.1 ≠ c) :
    let xs := triple c a x ys
    let z := u ^ 2 + algebraMap F R c.val
    aeval z (numerator s xs) =
      aeval z (poles (s.erase c.val) (fun _ => weight xs / 2)) *
        (u ^ weight ys * collision c.val u N a x (spectators ys)) := by
  intro xs z
  have hd : some (-c.val) ∈ directions (trajectories s) := by
    rw [directions_eq]
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ c.property)
  have h := local_correlator (trajectories s) _ hd u N hu (triple c a x ys)
  simp only [localX, localY, map_neg, sub_neg_eq_add, erase_direction,
    normalized_wick u N hu c a x ys hy] at h
  rw [numerator, correlator_map, aeval_X, map_one, aeval_poles]
  exact h

def outcome (c : F) (a x : List (Mode r)) (ys : List (Site F r)) (b : Wedge r) : F :=
  fusion F a x b.val * wick fieldKernel (b.val.map (c, ·) ++ ys)

private def series (c : s) (a x : List (Mode r)) (ys : List (s × Mode r)) (N : ℕ) : F[X] :=
  ∑ b : LevelLE r N, X ^ (weight ys + energy b.val.val) * C (outcome c.val a x (spectators ys) b.val)

private theorem local_dvd (c : s) (a x : List (Mode r)) (ys : List (s × Mode r))
    (hy : ∀ y ∈ ys, y.1 ≠ c) (N : ℕ) :
    let xs := triple c a x ys
    let z := X ^ 2 + C c.val
    X ^ N ∣ (numerator s xs).comp z -
      (poles (s.erase c.val) (fun _ => weight xs / 2)).comp z * series c a x ys N := by
  intro xs z
  let u := jetVar F N
  have hu : u ^ N = 0 := jetVar_pow F N
  have em : AdjoinRoot.mkₐ (X ^ N : F[X]) = aeval u := by ext; simp [u, jetVar]
  apply AdjoinRoot.mk_eq_mk.mp
  change AdjoinRoot.mkₐ (X ^ N) _ = AdjoinRoot.mkₐ (X ^ N) _
  rw [em, map_mul, aeval_comp, aeval_comp]
  simp only [z, map_add, map_pow, aeval_X, aeval_C]
  rw [local_numerator u N hu c a x ys hy, fusion_expansion _ _ _ hu]
  congr 1
  simp only [series, map_sum, map_mul, map_pow, aeval_X, aeval_C, outcome, Finset.mul_sum, pow_add,
    mul_assoc]

/-- series coefficient at order `i - H`, with common pole bound `H`.
The degree `2*i` includes the fixed weight of the spectators. -/
private theorem coeff_fusion_truncated (c : s) (a x : List (Mode r)) (ys : List (s × Mode r))
    (hy : ∀ y ∈ ys, y.1 ≠ c) (i N : ℕ) (hi : 2 * i < N) :
    let xs := triple c a x ys
    (laurent c.val (numerator s xs) (denominatorPoly s xs)).coeff
        ((i : ℤ) - (weight xs / 2 : ℕ)) =
      ∑ b : LevelLE r N, if weight ys + energy b.val.val = 2 * i
        then outcome c.val a x (spectators ys) b.val else 0 := by
  intro xs
  let d : F → ℕ := fun _ => weight xs / 2
  have hq : (poles (s.erase c.val) d).eval c.val ≠ 0 :=
    poles_eval d (Finset.notMem_erase _ _)
  rw [denominatorPoly, poles_split d c.property, coeff_laurent _ _ _ _ hq,
    jet_of_dvd _ _ _ _ hq N i hi (local_dvd c a x ys hy N)]
  simp [series, eq_comm]

omit [Field F] in
theorem weight_triple (c : s) (a x : List (Mode r)) (ys : List (s × Mode r)) :
    weight (triple c a x ys) = energy a + energy x + weight ys := by
  simp [triple, weight, energy, List.map_map, Function.comp_def, add_assoc]

private theorem outcome_odd (c : s) (a x : List (Mode r)) (ys : List (s × Mode r))
    (h : weight (triple c a x ys) % 2 = 1) (b : Wedge r) :
    outcome c.val a x (spectators ys) b = 0 := by
  have e := energy_mod_two ((triple c a x ys).map Prod.snd)
  change weight (triple c a x ys) % 2 = _ at e
  rw [h] at e
  simp only [triple, List.length_append, List.length_map] at e
  unfold outcome
  by_cases hb : (a.length + x.length + b.val.length) % 2 = 1
  · have : fusion F a x b.val = 0 := by
      apply wick_odd
      simpa only [marks, List.length_append, List.length_map, List.length_reverse] using hb
    rw [this, zero_mul]
  · have : wick fieldKernel (b.val.map (c.val, ·) ++ spectators ys) = 0 := by
      apply wick_odd
      simp only [spectators, List.length_append, List.length_map]
      omega
    rw [this, mul_zero]

private theorem sum_level (e N : ℕ) (he : e ≤ N) (f : Wedge r → F) :
    (∑ b : LevelLE r N, if energy b.val.val = e then f b.val else 0) =
      ∑ b : Level r e, f b.val := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun b hb => ⟨b.val, (Finset.mem_filter.mp hb).2⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro b _ d _ h
    exact Subtype.ext (congrArg (fun b : Level r e => b.val) h)
  · intro b _
    exact ⟨⟨b.val, b.property.le.trans he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.property⟩, rfl⟩

/-- At series order `j` the two colliding states fuse through precisely
doubled energy `energy a + energy x + 2*j`, independently of the spectators. -/
theorem coeff_fusion (c : s) (a x : List (Mode r)) (ys : List (s × Mode r))
    (hy : ∀ y ∈ ys, y.1 ≠ c) (j : ℤ) :
    let xs := triple c a x ys
    let e := (energy a : ℤ) + energy x + 2 * j
    (laurent c.val (numerator s xs) (denominatorPoly s xs)).coeff j =
      if e < 0 then 0 else ∑ b : Level r e.toNat, outcome c.val a x (spectators ys) b.val := by
  intro xs e
  have hw : weight xs = energy a + energy x + weight ys := weight_triple c a x ys
  let d := weight xs / 2
  by_cases low : j < -(d : ℤ)
  · have he : e < 0 := by dsimp [e, d] at *; omega
    rw [ite_eq_left he, denominatorPoly, poles_split _ c.property]
    exact coeff_below _ _ _ _ (poles_eval _ (Finset.notMem_erase _ _)) _ low
  let i := (j + d).toNat
  let N := 2 * i + 1
  have hj : j = (i : ℤ) - (weight xs / 2 : ℕ) := by unfold i d at *; omega
  rw [hj, coeff_fusion_truncated c a x ys hy i N (by omega)]
  by_cases odd : weight xs % 2 = 1
  · simp only [outcome_odd c a x ys odd, ite_self, Finset.sum_const_zero]
  have hE : e + weight ys = 2 * i := by unfold e; omega
  by_cases neg : e < 0
  · rw [ite_eq_left neg]
    exact Finset.sum_eq_zero (fun b _ => ite_eq_right (by omega))
  rw [ite_eq_right neg, ← sum_level _ N (by omega)]
  apply Finset.sum_congr rfl
  intro b _
  simp only [show weight ys + energy b.val.val = 2 * i ↔ energy b.val.val = e.toNat by omega]

/-- Reconstruct the fusion coefficient from regular evaluations. The
weights depend only on the marks, pole bound, and coefficient index. -/
theorem recover_fusion (c : s) (T : Finset F) (hT : Disjoint T s) (H : ℕ)
    (hH : s.card * H < T.card) (j : ℤ) :
    ∃ f : T → F, ∀ (a x : List (Mode r)) (ys : List (s × Mode r)),
      (∀ y ∈ ys, y.1 ≠ c) → weight (triple c a x ys) / 2 = H →
      let e := (energy a : ℤ) + energy x + 2 * j
      (if e < 0 then 0 else ∑ b : Level r e.toNat, outcome c.val a x (spectators ys) b.val) =
        ∑ z : T, f z * wick fieldKernel ((triple c a x ys).map (atPoint z.val)) := by
  let q := poles s (fun _ => H)
  have hq (z : F) (hz : z ∈ T) : q.eval z ≠ 0 :=
    poles_eval _ (Finset.disjoint_left.mp hT hz)
  obtain ⟨f, hf⟩ := recover_coefficient T q hq q.natDegree (by simpa [q, degree_poles] using hH)
    c.val j
  refine ⟨f, fun a x ys hy he => ?_⟩
  let xs := triple c a x ys
  have e : denominatorPoly s xs = q := by unfold denominatorPoly; rw [he]
  rw [← e] at hf
  dsimp only
  rw [← coeff_fusion c a x ys hy j, hf _ (degree_numerator s xs)]
  exact Finset.sum_congr rfl fun z _ =>
    congrArg (f z * ·) (eval_sphere s xs z.val (Finset.disjoint_left.mp hT z.property))

end Unification.OmegaNetworks.Sphere.Motion
end
