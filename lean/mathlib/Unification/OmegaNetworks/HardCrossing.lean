-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardJets
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.RingTheory.AdjoinRoot

section
/-! # Splitting a binary form between its two affine charts -/

namespace Unification.OmegaNetworks.Sphere

open Polynomial Finset

variable {R α : Type*} [CommRing R]

namespace BinaryForm

theorem x (R : Type*) [CommRing R] : BinaryForm 1 (X : R[X]) 1 := by
  refine ⟨natDegree_X_le, ?_⟩
  simp

theorem y (R : Type*) [CommRing R] : BinaryForm 1 (1 : R[X]) X := by
  simp [BinaryForm, reflect_one]

theorem sub {d : ℕ} {p q a b : R[X]} (h : BinaryForm d p q) (g : BinaryForm d a b) :
    BinaryForm d (p - a) (q - b) :=
  ⟨(natDegree_sub_le _ _).trans (max_le h.1 g.1), by rw [reflect_sub, h.2, g.2]⟩

theorem neg {d : ℕ} {p q : R[X]} (h : BinaryForm d p q) : BinaryForm d (-p) (-q) := by
  simpa using (BinaryForm.zero d).sub h

theorem nat (R : Type*) [CommRing R] (m : ℕ) : BinaryForm 0 (m : R[X]) (m : R[X]) := by
  simpa using BinaryForm.const (m : R)

theorem sign (R : Type*) [CommRing R] (m : ℕ) : BinaryForm 0 ((-1 : R[X]) ^ m) ((-1 : R[X]) ^ m) := by
  simpa using BinaryForm.const ((-1 : R) ^ m)

/-- Evaluate at the common diagonal by taking complementary initial jets. -/
theorem split {d : ℕ} {p q : R[X]} (h : BinaryForm d p q) (m : ℕ) :
    p.eval 1 = (∑ i ∈ range m, p.coeff i) + ∑ i ∈ range (d + 1 - m), q.coeff i := by
  have hd := h.1
  rw [eval_eq_sum_range' (by omega : p.natDegree < m + (d + 1 - m))]
  simp only [one_pow, mul_one, sum_range_add]
  congr 1
  rw [← sum_range_reflect q.coeff]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [← h.2, coeff_reflect, revAt_le (by omega)]
  congr 1
  omega

end BinaryForm

theorem wick_form_standard (w : α → ℕ) (k l : α → α → R[X])
    (h : ∀ x y, BinaryForm (w x + w y) (k x y) (l x y)) (xs : List α) :
    BinaryForm (xs.map w).sum (wick k xs) (wick l xs) := by
  have aux (x : α) (ys : List α) (d : ℕ) (P Q : List α → R[X])
      (hp : ∀ zs : List α, zs.length + 1 = ys.length → BinaryForm (d + (zs.map w).sum) (P zs) (Q zs)) :
      BinaryForm (d + w x + (ys.map w).sum) (contract (k x) P ys) (contract (l x) Q ys) := by
    induction ys generalizing d P Q with
    | nil => exact BinaryForm.zero _
    | cons y ys ih =>
      rw [contract_cons, contract_cons, List.map_cons, List.sum_cons]
      apply BinaryForm.sub
      · rw [show d + w x + (w y + (ys.map w).sum) = w x + w y + (d + (ys.map w).sum) by omega]
        exact (h x y).mul (hp ys rfl)
      · rw [show d + w x + (w y + (ys.map w).sum) = d + w y + w x + (ys.map w).sum by omega]
        refine ih _ _ _ fun zs hz => ?_
        simpa only [List.map_cons, List.sum_cons, add_assoc] using hp (y :: zs) (by simp [hz])
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => simpa using BinaryForm.const (1 : R)
    | cons x xs =>
      rw [wick_cons, wick_cons, List.map_cons, List.sum_cons, ← zero_add (w x)]
      refine aux x xs 0 _ _ fun ys hy => ?_
      rw [zero_add]
      exact ih ys.length (by simp only [List.length_cons] at hn; omega) ys rfl

end Unification.OmegaNetworks.Sphere
end

section
/-!
# A polynomial four-site sphere

Place the four marks at zero, X², Y² and infinity. Remove the poles
at zero by scaling every incident generator by its doubled energy.
At X² = Y² share the pole between the two middle marks asymmetrically,
charging mode m by m+1 on one side and by m on the other. On blocks
of equal length these two corrections to total degree cancel.
-/

namespace Unification.OmegaNetworks.Sphere.Crossing

inductive Corner where
  | a | b | c | d
  deriving DecidableEq

abbrev Label := Corner × Mode 1

def tag (t : Corner) (xs : List (Mode 1)) : List Label := xs.map (t, ·)

def labels (a b c d : List (Mode 1)) : List Label :=
  tag .a a ++ tag .b b ++ tag .c c ++ tag .d d.reverse

variable {R : Type*} [CommRing R]

def wt (x : Mode 1) := 2 * x.2 + 1

def exponent (flip : Bool) (x : Mode 1) := if flip then x.2 else x.2 + 1

def gap (flip : Bool) (X Y : R) := if flip then X ^ 2 - Y ^ 2 else Y ^ 2 - X ^ 2

def near (R : Type*) [CommRing R] (x y : Mode 1) : R := (-1) ^ y.2 * (x.2 + y.2).choose y.2

def upper (flip : Bool) (X Y : R) : Label → Label → R
  | (.a, x), (.b, y) => Y ^ wt x * gap flip X Y ^ exponent flip y * near R x y
  | (.a, x), (.c, y) => X ^ wt x * gap flip X Y ^ exponent (!flip) y * near R x y
  | (.a, x), (.d, y) => if x = y then (X * Y) ^ wt x else 0
  | (.b, x), (.c, y) => X ^ wt x * Y ^ wt y * (if flip then -near R y x else near R x y)
  | (.b, x), (.d, y) => X ^ wt y * gap flip X Y ^ exponent flip x * y.2.choose x.2
  | (.c, x), (.d, y) => Y ^ wt y * gap flip X Y ^ exponent (!flip) x * y.2.choose x.2
  | _, _ => 0

def kernel (flip : Bool) (X Y : R) (x y : Label) := upper flip X Y x y - upper flip X Y y x

def form (flip : Bool) (X Y : R) (a b c d : List (Mode 1)) :=
  wick (kernel flip X Y) (labels a b c d)

theorem skew (flip : Bool) (X Y : R) (x y : Label) : kernel flip X Y y x = -kernel flip X Y x y :=
  (neg_sub _ _).symm

private def swap : Label → Label
  | (.b, x) => (.c, x)
  | (.c, x) => (.b, x)
  | x => x

private theorem swap_pair (X Y : R) (x y : Label) :
    kernel true Y X (swap x) (swap y) = kernel false X Y x y := by
  obtain ⟨s, x⟩ := x
  obtain ⟨t, y⟩ := y
  cases s <;> cases t <;> simp [kernel, upper, swap, gap, mul_comm]

theorem swap_form (X Y : R) (a b c d : List (Mode 1)) :
    form false X Y a b c d = (-1 : R) ^ (b.length * c.length) * form true Y X a c b d := by
  have he : (labels a b c d).map swap = tag .a a ++ tag .c b ++ tag .b c ++ tag .d d.reverse := by
    simp [labels, tag, swap, Function.comp_def]
  have e := wick_swap_blocks (skew true Y X) (tag .a a) (tag .c b) (tag .b c) (tag .d d.reverse)
  rw [← he, wick_map] at e
  simpa only [swap_pair, form, labels, tag, List.length_map] using e

variable {S : Type*} [CommRing S] (f : R →+* S)

private theorem map_upper (flip : Bool) (X Y : R) (x y : Label) :
    f (upper flip X Y x y) = upper flip (f X) (f Y) x y := by
  obtain ⟨s, x⟩ := x
  obtain ⟨t, y⟩ := y
  cases s <;> cases t <;> simp [upper, near, gap, apply_ite f]

theorem map_form (flip : Bool) (X Y : R) (a b c d : List (Mode 1)) :
    f (form flip X Y a b c d) = form flip (f X) (f Y) a b c d := by
  unfold form
  rw [wick_hom]
  simp only [kernel, map_sub, map_upper]
  rfl

end Unification.OmegaNetworks.Sphere.Crossing
end

section
/-! # Degree of the four-site crossing form -/

namespace Unification.OmegaNetworks.Sphere.Crossing

open Polynomial

variable (R : Type*) [CommRing R]

private def degree : Label → ℕ
  | (.b, x) => 2 * (x.2 + 1)
  | (.c, x) => 2 * x.2
  | (_, x) => wt x

private theorem upper_form (u v : Label) :
    BinaryForm (degree u + degree v) (upper false (X : R[X]) 1 u v) (upper false 1 X u v) := by
  obtain ⟨s, x⟩ := u
  obtain ⟨t, y⟩ := v
  have hx := BinaryForm.x R
  have hy := BinaryForm.y R
  have hg := (hy.pow 2).sub (hx.pow 2)
  have hnear : BinaryForm 0 (near R[X] x y) (near R[X] x y) :=
    (BinaryForm.sign R y.2).mul (BinaryForm.nat R _)
  cases s <;> cases t
  case a.b =>
    simpa [degree, upper, gap, exponent] using ((hy.pow (wt x)).mul (hg.pow (y.2 + 1))).mul hnear
  case a.c =>
    simpa [degree, upper, gap, exponent] using ((hx.pow (wt x)).mul (hg.pow y.2)).mul hnear
  case a.d =>
    by_cases h : x = y
    · simpa [degree, upper, h, two_mul] using (hx.mul hy).pow (wt x)
    · simp only [upper, ite_eq_right h]
      exact BinaryForm.zero _
  case b.c =>
    have h : degree (.b, x) + degree (.c, y) = wt x + wt y := by simp [degree, wt]; omega
    rw [h]
    simpa [upper] using ((hx.pow (wt x)).mul (hy.pow (wt y))).mul hnear
  case b.d =>
    simpa [degree, upper, gap, exponent, add_comm] using
      ((hx.pow (wt y)).mul (hg.pow (x.2 + 1))).mul (BinaryForm.nat R (y.2.choose x.2))
  case c.d =>
    simpa [degree, upper, gap, exponent, add_comm] using
      ((hy.pow (wt y)).mul (hg.pow x.2)).mul (BinaryForm.nat R (y.2.choose x.2))
  all_goals exact BinaryForm.zero _

private theorem tag_degree (s : Corner) (xs : List (Mode 1)) :
    ((tag s xs).map degree).sum + (if s = .c then xs.length else 0) =
      energy xs + (if s = .b then xs.length else 0) := by
  induction xs with
  | nil => simp [tag, energy]
  | cons x xs ih =>
    cases s <;> simp [tag, energy, degree, wt, Function.comp_def] at ih ⊢ <;> omega

theorem form_degree (a b c d : List (Mode 1)) (he : b.length = c.length) :
    BinaryForm (energy a + energy b + energy c + energy d)
      (form false (X : R[X]) 1 a b c d) (form false 1 X a b c d) := by
  have h : ((labels a b c d).map degree).sum = energy a + energy b + energy c + energy d := by
    have ha := tag_degree .a a
    have hb := tag_degree .b b
    have hc := tag_degree .c c
    have hd := tag_degree .d d.reverse
    simp only [labels, List.map_append, List.sum_append]
    have : energy d.reverse = energy d := by simp [energy]
    simp [this] at ha hb hc hd
    omega
  rw [← h]
  apply wick_form_standard
  intro x y
  exact (upper_form R x y).sub (add_comm (degree y) (degree x) ▸ upper_form R y x)

end Unification.OmegaNetworks.Sphere.Crossing
end

section
/-!
# The diagonal specialization

At the collision the second corner can pair only with the third. Equal
lengths force those two corners to pair fully with each other, leaving
the ordinary coordinate pairing of the two remaining wedges.
-/

namespace Unification.OmegaNetworks.Sphere

variable {R α β : Type*} [CommRing R]

private theorem isolate (k : α → α → R) (f : β → α) (h : ∀ i j, k (f i) (f j) = 0)
    (xs : List β) (ys zs : List α) (hl : xs.length = ys.length)
    (hz : ∀ i z, z ∈ zs → k (f i) z = 0) :
    wick k (xs.map f ++ ys ++ zs) = wick k (xs.map f ++ ys) * wick k zs := by
  have front (x : β) (u : List β) (v : List α) :
      wick k ((x :: u).map f ++ v) =
        (-1 : R) ^ u.length * contract (k (f x)) (fun l => wick k (u.map f ++ l)) v := by
    rw [List.map_cons, List.cons_append, wick_cons]
    exact contract_skip _ _ _ _ _ (fun _ _ _ _ => by rw [h, zero_mul])
  induction xs generalizing ys with
  | nil =>
    have : ys = [] := List.length_eq_zero_iff.mp hl.symm
    simp [this]
  | cons x xs ih =>
    rw [List.append_assoc, front, front, contract_append _ _ _ _ (hz x)]
    have eq : contract (k (f x)) (fun l => wick k (xs.map f ++ (l ++ zs))) ys =
        contract (k (f x)) (fun l => wick k zs * wick k (xs.map f ++ l)) ys := by
      apply contract_congr
      intro l he
      rw [← List.append_assoc, ih l (by simp only [List.length_cons] at hl; omega), mul_comm]
    rw [eq, contract_scale]
    ring

namespace Crossing

variable (R)

private def chart : Label → Mark 1
  | (.b, x) => (.origin, x)
  | (_, x) => (.middle, x)

private theorem middle (b c : List (Mode 1)) :
    wick (kernel false (1 : R) 1) (tag .b b ++ tag .c c) = fusion R b c [] := by
  have h : marks .origin b ++ marks .middle c = (tag .b b ++ tag .c c).map chart := by
    simp [marks, tag, chart, Function.comp_def]
  simp only [fusion, List.reverse_nil, show marks .infinity ([] : List (Mode 1)) = [] from rfl,
    List.append_nil, h, wick_map]
  apply wick_eq_on
  simp only [tag, List.forall_mem_append, List.forall_mem_map]
  constructor <;> intro x _ <;> constructor <;> intro y _
  all_goals simp [kernel, upper, chart, pairing, Subsingleton.elim x.1 y.1]
  all_goals rfl

private theorem outside (a d : Wedge 1) :
    wick (kernel false (1 : R) 1) (tag .a a.val ++ tag .d d.val.reverse) =
      if a.val = d.val then 1 else 0 := by
  apply wick_dual (skew false 1 1) <;> intros <;> simp [kernel, upper]

theorem diagonal (a b c d : Wedge 1) (he : b.val.length = c.val.length) :
    form false (1 : R) 1 a.val b.val c.val d.val =
      (if a.val = d.val then 1 else 0) * fusion R b.val c.val [] := by
  let A := tag .a a.val
  let B := tag .b b.val
  let C := tag .c c.val
  let D := tag .d d.val.reverse
  let k := kernel false (1 : R) 1
  have heven : Even (A.length * (B ++ C).length) := by
    simp only [B, C, List.length_append, tag, List.length_map, he]
    exact ⟨A.length * c.val.length, mul_add _ _ _⟩
  have swap := wick_swap_blocks (skew false (1 : R) 1) [] A (B ++ C) D
  have hi : wick k (B ++ C ++ (A ++ D)) = wick k (B ++ C) * wick k (A ++ D) := by
    apply isolate k (fun i => (.b, i)) (by simp [k, kernel, upper]) b.val C (A ++ D)
    · simpa [C, tag] using he
    · intro i
      simp only [A, D, tag, List.forall_mem_append, List.forall_mem_map]
      simp [k, kernel, upper, gap, exponent, pow_succ]
  calc
    _ = wick k (B ++ C ++ (A ++ D)) := by
      change wick k (A ++ B ++ C ++ D) = _
      simpa only [List.nil_append, heven.neg_one_pow, one_mul, List.append_assoc] using swap
    _ = _ := by rw [hi, middle, outside, mul_comm]

end Crossing
end Unification.OmegaNetworks.Sphere
end

section
namespace Unification.OmegaNetworks.Sphere

/-- A four-site pairing split at fixed levels. The middle two ordered
wedges have the same length. -/
def CrossingSlice (K : Type*) [Field K] : Prop :=
  ∀ a b c l M N : ℕ, 2 * a + b + c < M + N →
    ∃ (P Q : Wedge 1 → Wedge 1 → LevelLE 1 M → K)
      (S T : Wedge 1 → Wedge 1 → LevelLE 1 N → K),
      ∀ x y z w : Wedge 1, energy x.val = a → energy y.val = b → energy z.val = c →
        energy w.val = a → y.val.length = l → z.val.length = l →
        (if x.val = w.val then 1 else 0) * fusion K y.val z.val [] =
          (∑ i, P x y i * Q w z i) + (∑ i, S x z i * T w y i)

end Unification.OmegaNetworks.Sphere
end

section
namespace Unification.OmegaNetworks.Sphere

/-- Finite-energy bounds on the two alternative factorizations. -/
def FiniteCrossing (K : Type*) [Field K] : Prop :=
  ∀ a b H M N : ℕ, width b 0 ≤ H → 2 * a + b + H < M + N →
    Crossing K (Fintype.card (Level 1 a)) (Fintype.card (Level 1 b))
      ((H + 1) ^ 2 * Fintype.card (LevelLE 1 M)) ((H + 1) ^ 2 * Fintype.card (LevelLE 1 N))

end Unification.OmegaNetworks.Sphere
end

/-!
# Crossing independent wires

At the second corner use the fusion preimage of each matrix unit with
vacuum output. Record the energy and length of the preimage on each cut.
The length filter makes unequal-length input pairs vanish.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere
open Finset Classical

variable {K : Type*} [Field K]

private theorem crossing_of_fintype {X Y U V : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    (A B : X → Y → U → K) (C D : X → Y → V → K)
    (h : ∀ i i' j j', (if i = i' ∧ j = j' then 1 else 0) =
      (∑ z, A i j z * B i' j' z) + (∑ z, C i j' z * D i' j z)) :
    Crossing K (Fintype.card X) (Fintype.card Y) (Fintype.card U) (Fintype.card V) := by
  let x := (Fintype.equivFin X).symm
  let y := (Fintype.equivFin Y).symm
  let u := (Fintype.equivFin U).symm
  let v := (Fintype.equivFin V).symm
  refine ⟨fun i j k => A (x i) (y j) (u k), fun i j k => B (x i) (y j) (u k),
    fun i j k => C (x i) (y j) (v k), fun i j k => D (x i) (y j) (v k), ?_⟩
  intro i i' j j'
  have e := h (x i) (x i') (y j) (y j')
  rw [← u.sum_comp, ← v.sum_comp] at e
  simpa only [x.injective.eq_iff, y.injective.eq_iff] using e

private abbrev Tag (H : ℕ) := Fin (H + 1) × Fin (H + 1)
private abbrev Cut (H M : ℕ) := Tag H × LevelLE 1 M

private def key (H : ℕ) (t : Wedge 1) : Tag H :=
  (⟨min (energy t.val) H, by omega⟩, ⟨min t.val.length H, by omega⟩)

private theorem key_ok {H : ℕ} (t : Wedge 1) (ht : energy t.val ≤ H) :
    (key H t).1.val = energy t.val ∧ (key H t).2.val = t.val.length := by
  have hn := t.length_sq_le
  have hl : t.val.length ≤ H := by nlinarith
  simp [key, ht, hl]

private abbrev Slice (K : Type*) (H M : ℕ) := Tag H → Wedge 1 → Wedge 1 → LevelLE 1 M → K

private def weighted {H M : ℕ} (P : Slice K H M) (x : Wedge 1)
    (v : Wedge 1 →₀ K) (s : Cut H M) : K :=
  ∑ t ∈ v.support, if key H t = s.1 then v t * P s.1 x t s.2 else 0

private def plain {H M : ℕ} (Q : Slice K H M) (w z : Wedge 1) (s : Cut H M) : K :=
  if z.val.length = s.1.2.val then Q s.1 w z s.2 else 0

private theorem collect {H M : ℕ} (P Q : Slice K H M) (x w z : Wedge 1)
    (v : Wedge 1 →₀ K) :
    ∑ s, weighted P x v s * plain Q w z s =
      ∑ t ∈ v.support, if z.val.length = (key H t).2.val then
        v t * ∑ j, P (key H t) x t j * Q (key H t) w z j else 0 := by
  unfold weighted
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, plain]
  split_ifs <;> simp [mul_sum, mul_assoc]

theorem finite_of_slice (K : Type*) [Field K] (h : CrossingSlice K) : FiniteCrossing K := by
  intro a b H M N hH hMN
  let vac : Wedge 1 := ⟨[], by simp⟩
  choose v hv he using fun y : Level 1 b => fusion_width_length K y.val vac
  have bound (y : Level 1 b) (t : Wedge 1) (ht : t ∈ (v y).support) :
      energy t.val ≤ H ∧ t.val.length = y.val.val.length := by
    obtain ⟨hl, hl'⟩ := hv y t ht
    rw [y.property, show energy vac.val = 0 from rfl] at hl
    exact ⟨Nat.cast_le.mp (hl.trans hH), hl'⟩
  choose P Q S T hp using fun i : Tag H =>
    h a i.1.val b i.2.val M N (by have := i.1.isLt; omega)
  have size (L : ℕ) : Fintype.card (Cut H L) = (H + 1) ^ 2 * Fintype.card (LevelLE 1 L) := by
    simp [Cut, Tag, pow_two]
  rw [← size M, ← size N]
  apply crossing_of_fintype
    (fun x y => weighted P x.val (v y)) (fun w z => plain Q w.val z.val)
    (fun x z => plain S x.val z.val) (fun w y => weighted T w.val (v y))
  intro x w y z
  have eqy : y.val = z.val ↔ y = z := Subtype.ext_iff.symm
  have eqx : x.val.val = w.val.val ↔ x = w := Subtype.ext_iff.symm.trans Subtype.ext_iff.symm
  have ey : (∑ t ∈ (v y).support, v y t * fusion K t.val z.val.val []) =
      if y = z then 1 else 0 := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, eqy] using
      he y z.val vac (z.property.trans y.property.symm) rfl
  simp_rw [mul_comm (plain S _ _ _)]
  rw [collect, collect, ← sum_add_distrib]
  by_cases hl : y.val.val.length = z.val.val.length
  · calc
      _ = (if x = w then 1 else 0) *
          (∑ t ∈ (v y).support, v y t * fusion K t.val z.val.val []) := by
        simp only [ey, ite_and, ite_mul, one_mul, zero_mul]
        split_ifs <;> rfl
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro t ht
        obtain ⟨hb, hy⟩ := bound y t ht
        obtain ⟨h₁, h₂⟩ := key_ok t hb
        have hz := (h₂.trans (hy.trans hl)).symm
        have hi := hp (key H t) x.val t z.val w.val x.property h₁.symm z.property w.property h₂.symm hz
        simp only [eqx] at hi
        rw [ite_eq_left hz, ite_eq_left hz, mul_left_comm, hi, mul_add]
        simp only [mul_comm]
  · have hyz : y ≠ z := by rintro rfl; exact hl rfl
    rw [ite_eq_right (fun h => hyz h.2)]
    symm
    apply sum_eq_zero
    intro t ht
    obtain ⟨hb, hy⟩ := bound y t ht
    have hz : z.val.val.length ≠ (key H t).2.val := by
      rw [(key_ok t hb).2, hy]
      exact Ne.symm hl
    rw [ite_eq_right hz, ite_eq_right hz, zero_add]

end Unification.OmegaNetworks.Sphere
end

section
/-!
# Shifted crossings from finite energies

Take the input levels just under two quadratic energy budgets. Shrinking
the output budgets slightly leaves room for the polynomial factors in the
finite crossing and for the loss in level selection.
-/

namespace Unification.OmegaNetworks.Sphere
open Real Filter

private theorem level_exists {v c : ℝ} (hv : 0 < v) (hc : 0 < c) (hc' : c < entropy) :
    ∀ᶠ x : ℝ in atTop, ∃ e : ℕ, (e : ℝ) ≤ (v * x) ^ 2 ∧ exp (v * (c * x)) ≤ Fintype.card (Level 1 e) := by
  have h := (tendsto_id.const_mul_atTop hv).eventually (entropy_attained (sub_pos.mpr hc'))
  filter_upwards [h, eventually_gt_atTop 0] with x hx hpos
  obtain ⟨e, he, hb⟩ := hx
  rw [sub_sub_cancel, id_eq, mul_left_comm] at hb
  have hcard : 0 < (Fintype.card (Level 1 e) : ℝ) := by
    have hlog := (show 0 < v * (c * x) by positivity).trans_le hb
    by_contra! h
    have : (Fintype.card (Level 1 e) : ℝ) = 0 := le_antisymm h (by positivity)
    simp [this] at hlog
  exact ⟨e, he, (le_log_iff_exp_le hcard).mp hb⟩

private theorem cut_cost {u v A : ℝ} (hu : 0 < u) (hv : 0 < v) (hA : entropy * v < A) :
    ∀ᶠ x : ℝ in atTop, ∀ H M : ℕ, (H : ℝ) ≤ (u * x) ^ 2 + u * x + 1 → (M : ℝ) ≤ (v * x) ^ 2 →
      (((H + 1) ^ 2 * Fintype.card (LevelLE 1 M) : ℕ) : ℝ) ≤ exp (A * x) := by
  let C := (u ^ 2 + u + 2) ^ 2 * (v ^ 2 + 1)
  have hC : 0 ≤ C := by unfold C; positivity
  have h := (isLittleO_pow_exp_pos_mul_atTop 6 (sub_pos.mpr hA)).const_mul_left C
  filter_upwards [eventually_ge_atTop 1, h.bound zero_lt_one] with x hx hl
  intro H M hH hM
  have hxx : x ≤ x ^ 2 := by nlinarith
  have h₁ : (H : ℝ) + 1 ≤ (u ^ 2 + u + 2) * x ^ 2 := by
    nlinarith only [hH, mul_le_mul_of_nonneg_left hxx hu.le, hxx, hx]
  have h₂ : (M : ℝ) + 1 ≤ (v ^ 2 + 1) * x ^ 2 := by nlinarith only [hM, hx, hxx]
  have h₃ : sqrt (M : ℝ) ≤ v * x := sqrt_le_iff.mpr ⟨by positivity, hM⟩
  have h₄ : C * x ^ 6 ≤ exp ((A - entropy * v) * x) := by
    simpa [norm_eq_abs, abs_of_nonneg hC, abs_of_nonneg (by linarith : 0 ≤ x)] using hl
  have := entropy_pos
  push_cast
  calc
    _ ≤ ((H : ℝ) + 1) ^ 2 * (((M : ℝ) + 1) * exp (entropy * sqrt M)) := by
      gcongr; exact card_levelLE_exp M
    _ ≤ ((u ^ 2 + u + 2) * x ^ 2) ^ 2 * (((v ^ 2 + 1) * x ^ 2) * exp (entropy * (v * x))) := by gcongr
    _ = C * x ^ 6 * exp (entropy * (v * x)) := by unfold C; ring
    _ ≤ exp ((A - entropy * v) * x) * exp (entropy * (v * x)) := by gcongr
    _ = _ := by rw [← exp_add]; congr 1; ring

private theorem levelLE_pos (e : ℕ) : 0 < Fintype.card (LevelLE 1 e) :=
  Fintype.card_pos_iff.mpr ⟨⟨⟨[], by simp⟩, by simp [energy]⟩⟩

theorem shifted_of_finite (K : Type*) [Field K] (h : FiniteCrossing K) : ShiftedCrossing K := by
  intro t u α β ht hu hα hβ gap N
  obtain ⟨w, hw, hw'⟩ := exists_between gap
  let s := sqrt (w / (α ^ 2 + β ^ 2))
  have hw₀ : 0 < w := (show 0 < 2 * (t ^ 2 + u ^ 2) by positivity).trans hw
  have hs : 0 < s := by unfold s; positivity
  have hs₂ : s ^ 2 * (α ^ 2 + β ^ 2) = w := by
    rw [show s ^ 2 = w / (α ^ 2 + β ^ 2) from sq_sqrt (by positivity)]
    exact div_mul_cancel₀ _ (by positivity)
  have hs' : s < 1 := by
    have : s ^ 2 < 1 := (mul_lt_mul_iff_left₀ (show 0 < α ^ 2 + β ^ 2 by positivity)).mp
      (by simpa [hs₂] using hw')
    nlinarith
  obtain ⟨c, hc, hc'⟩ := exists_between (mul_lt_of_lt_one_right entropy_pos hs')
  have hc₀ : 0 < c := (mul_pos entropy_pos hs).trans hc
  let Δ := w - 2 * (t ^ 2 + u ^ 2)
  have hΔ : 0 < Δ := sub_pos.mpr hw
  have hcut (v : ℝ) (hv : 0 < v) : entropy * (s * v) < v * c := by
    rw [← mul_assoc, mul_comm v]
    exact mul_lt_mul_of_pos_right hc hv
  obtain ⟨x, hx, hN, hd, ⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩, hM, hL⟩ :=
    ((eventually_ge_atTop 1).and ((eventually_ge_atTop (N / c)).and
      ((eventually_gt_atTop ((u + 3) / Δ)).and ((level_exists ht hc₀ hc').and
        ((level_exists hu hc₀ hc').and ((cut_cost hu (mul_pos hs hα) (hcut α hα)).and
          (cut_cost hu (mul_pos hs hβ) (hcut β hβ)))))))).exists
  let H := ⌈width b 0⌉₊
  let M := ⌊(s * α * x) ^ 2⌋₊
  let L := ⌊(s * β * x) ^ 2⌋₊
  have hH : (H : ℝ) ≤ (u * x) ^ 2 + u * x + 1 := by
    have he : width b 0 = b + sqrt (b : ℝ) := by simp [width]
    have hk : sqrt (b : ℝ) ≤ u * x := sqrt_le_iff.mpr ⟨by positivity, hb⟩
    unfold H
    rw [he]
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ (b : ℝ) + sqrt b by positivity), hk, hb]
  have hin : 2 * a + b + H < M + L := by
    have step := mul_lt_mul_of_pos_right ((div_lt_iff₀ hΔ).mp hd) (by linarith : 0 < x)
    have he : (s * α * x) ^ 2 + (s * β * x) ^ 2 = w * x ^ 2 := by rw [← hs₂]; ring
    have hm : (s * α * x) ^ 2 < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    have hl : (s * β * x) ^ 2 < (L : ℝ) + 1 := Nat.lt_floor_add_one _
    unfold Δ at step
    have : 2 * (a : ℝ) + b + H < M + L := by linarith only [step, hx, he, hm, hl, ha, hb, hH]
    exact_mod_cast this
  have cross := h a b H M L (Nat.le_ceil _) hin
  refine ⟨c * x, _, _, _, _, ?_, Nat.mul_pos (by positivity) (levelLE_pos _),
    Nat.mul_pos (by positivity) (levelLE_pos _), ha', hb', ?_, ?_, cross⟩
  · rw [mul_comm]; exact (div_le_iff₀ hc₀).mp hN
  · rw [← mul_assoc]
    exact hM H M hH (Nat.floor_le (sq_nonneg _))
  · rw [← mul_assoc]
    exact hL H L hH (Nat.floor_le (sq_nonneg _))

end Unification.OmegaNetworks.Sphere
end

/-!
# The two local charts of the crossing

At zero, fuse the first two finite sites. Interchanging the middle
blocks gives the expansion at infinity. In either chart the cleared
pole contributes one common polynomial factor at fixed energies.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Crossing

variable (F : Type*) [Field F] {R : Type*} [CommRing R] [Algebra F R]

private def point : Label → Cluster.Leg F 1
  | (.a, x) => .moving 0 (0, x)
  | (.b, x) => .moving 0 (1, x)
  | (.c, x) => .fused (1, x)
  | (.d, x) => .test 0 x

private def charge (f : Bool) : Label → ℕ
  | (.b, x) => exponent f x
  | (.c, x) => exponent (!f) x
  | _ => 0

private theorem coeff_eq (x y : Mode 1) (z : R) :
    coeff x y z = near R x y * z ^ (x.2 + y.2 + 1) := by
  simp only [coeff, near, ite_eq_left (Subsingleton.elim x.1 y.1)]

private theorem translate_one (x y : Mode 1) : translate ((1 : F), x) y = y.2.choose x.2 := by
  simp [translate, Subsingleton.elim x.1 y.1]

private theorem near_swap (x y : Mode 1) :
    (-1 : R) ^ (x.2 + y.2 + 1) * near R x y = -near R y x := by
  simpa only [coeff_eq, one_pow, mul_one, one_mul, mul_comm] using coeff_skew y x (1 : R)

variable (u : R) (N : ℕ) (f : Bool)

private theorem gap_cancel (hu : u ^ N = 0) (x y : Mode 1) :
    gap f u 1 ^ exponent f x * gap f u 1 ^ exponent (!f) y *
      coeff x y (shifted u 1 1 N) = if f then -near R y x else near R x y := by
  have e : exponent f x + exponent (!f) y = x.2 + y.2 + 1 := by
    cases f <;> simp [exponent] <;> omega
  have h : (1 - u ^ 2) * shifted u 1 1 N = 1 := by
    simpa [mul_comm] using shifted_mul u 1 1 N hu
  rw [coeff_eq, ← pow_add, e, mul_comm (near R x y), ← mul_assoc, ← mul_pow]
  cases f with
  | false => simp [gap, h]
  | true =>
    have ht : gap true u 1 * shifted u 1 1 N = -1 := by
      simp only [gap, ↓reduceIte, one_pow, ← neg_sub (1 : R), neg_mul, h]
    simp only [ht, ↓reduceIte, near_swap]

private theorem local_pair (hu : u ^ N = 0) (x y : Label) :
    kernel f u 1 x y = gap f u 1 ^ charge f x * gap f u 1 ^ charge f y *
      Cluster.pair u N (point F x) (point F y) := by
  let P (i j : Corner) := ∀ x y : Mode 1, kernel f u 1 (i, x) (j, y) =
    gap f u 1 ^ charge f (i, x) * gap f u 1 ^ charge f (j, y) *
      Cluster.pair u N (point F (i, x)) (point F (j, y))
  have symm {i j} (h : P i j) : P j i := by
    intro x y
    rw [skew f u 1 (i, y), h, Cluster.pair_skew u N (point F (i, y)), mul_neg]
    ac_rfl
  have hh (i : Corner) : P i i := by
    intro x y
    cases i <;> simp [kernel, upper, Cluster.pair, point, fieldKernel, coeff]
  have ab : P .a .b := by
    intro x y
    simp [kernel, upper, charge, point, Cluster.pair, fieldKernel, coeff_eq, near]
  have ac : P .a .c := by
    intro x y
    have h : shifted u 1 0 N = 1 := by simpa using shifted_mul u 1 0 N hu
    simp [kernel, upper, charge, point, Cluster.pair, Cluster.sep, Cluster.weight, wt, h, coeff_eq]
    ring
  have ad : P .a .d := by
    intro x y
    simp only [kernel, upper, sub_zero, charge, point, Cluster.pair, Cluster.movingDual,
      ↓reduceIte, pow_zero, one_mul, mul_one, translate_zero]
    by_cases h : x = y <;> simp [h, wt, Cluster.weight]
  have bc : P .b .c := by
    intro x y
    simp only [kernel, upper, sub_zero, charge, point, Cluster.pair, Cluster.sep, Cluster.weight,
      wt, sub_zero, inv_one, map_one, one_pow, mul_one]
    rw [← gap_cancel u N f hu]
    ring
  have bd : P .b .d := by
    intro x y
    simp [kernel, upper, charge, point, Cluster.pair, Cluster.movingDual,
      Cluster.weight, wt, translate_one]
    ring
  have cd : P .c .d := by
    intro x y
    simp [kernel, upper, charge, point, Cluster.pair, Cluster.dualCoeff, translate_one]
  obtain ⟨i, x⟩ := x
  obtain ⟨j, y⟩ := y
  suffices P i j from this x y
  cases i <;> cases j <;> first | exact hh _ | assumption | apply symm; assumption

private theorem charge_sum (a b c d : List (Mode 1)) (he : b.length = c.length) :
    ((labels a b c d).map (charge f)).sum = (energy b + energy c) / 2 := by
  have hi (b : List (Mode 1)) :
      2 * (b.map (exponent true)).sum + b.length = energy b ∧
      2 * (b.map (exponent false)).sum = energy b + b.length := by
    induction b with
    | nil => simp [energy]
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, exponent, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, energy] at *
      omega
  have hb := hi b
  have hc := hi c
  cases f <;> simp [labels, tag, charge, Function.comp_def]
  · change (b.map (exponent false)).sum + (c.map (exponent true)).sum = _
    omega
  · change (b.map (exponent true)).sum + (c.map (exponent false)).sum = _
    omega

private theorem prod_pow (q : R) (xs : List Label) :
    (xs.map (fun x => q ^ charge f x)).prod = q ^ (xs.map (charge f)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.prod_cons, ih, pow_add]

private theorem dualCoeff_eq (x : Site F 1) (y : Mode 1) :
    Cluster.dualCoeff x 0 y = algebraMap F R (translate x y) := by
  obtain ⟨c, i⟩ := x
  by_cases h : c = 0
  · subst c
    rw [translate_zero]
    simp [Cluster.dualCoeff, apply_ite (algebraMap F R)]
  · simp [Cluster.dualCoeff, h]

private theorem after_fusion (b c : List (Mode 1)) (d : Wedge 1) :
    wick (Cluster.pair u N)
      (b.map (fun i => .fused ((0 : F), i)) ++ c.map (fun i => .fused (1, i)) ++
        d.val.reverse.map (Cluster.Leg.test 0)) = algebraMap F R (fusion F b c d.val) := by
  let place : Site F 1 ⊕ Mode 1 → Cluster.Leg F 1 := Sum.elim .fused (.test 0)
  have hp (x y : Site F 1 ⊕ Mode 1) :
      Cluster.pair u N (place x) (place y) = algebraMap F R (blockPair x y) := by
    cases x <;> cases y <;> simp [place, Cluster.pair, dualCoeff_eq, blockPair]
  have h := wick_map (Cluster.pair u N) place
    ((offsets F b c).map Sum.inl ++ d.val.reverse.map Sum.inr)
  simp only [hp, ← wick_hom] at h
  rw [← blockCoeff_offsets]
  simpa [blockCoeff, offsets, Function.comp_def, place] using h

/-- In a nilpotent chart the four-site form factors through one mode
space. The shared pole factor depends only on the incident energies. -/
theorem local_chart (hu : u ^ N = 0) (a b c d : Wedge 1) (he : b.val.length = c.val.length) :
    form f u 1 a.val b.val c.val d.val =
      gap f u 1 ^ ((energy b.val + energy c.val) / 2) *
        ∑ z : LevelLE 1 N, u ^ energy z.val.val *
          algebraMap F R (fusion F a.val b.val z.val.val * fusion F z.val.val c.val d.val) := by
  unfold form
  rw [funext fun x => funext (local_pair F u N f hu x), wick_scale_rows,
    prod_pow, charge_sum f _ _ _ _ he, ← wick_map]
  congr 1
  let ys := c.val.map (fun i => Cluster.Leg.fused ((1 : F), i)) ++
    d.val.reverse.map (Cluster.Leg.test (0 : F))
  have ha : (labels a.val b.val c.val d.val).map (point F) =
      (offsets F a.val b.val).map (Cluster.Leg.moving 0) ++ ys := by
    simp [labels, tag, point, offsets, ys, Function.comp_def]
  rw [ha]
  have h := Cluster.block u N (0 : F) hu (offsets F a.val b.val) [] ys (by simp) (by
    simp only [ys, List.forall_mem_append, List.forall_mem_map, Cluster.belongs,
      not_false_eq_true, implies_true, and_self])
  simp only [List.nil_append, blockCoeff_offsets] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro z _
  rw [map_mul, ← mul_assoc, ← after_fusion F u N z.val.val c.val d]
  simp only [ys, List.append_assoc]

end Unification.OmegaNetworks.Sphere.Crossing
end

/-! # Factoring the low-degree coefficients in either chart -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Crossing

open Polynomial
variable (F : Type*) [Field F]

def cutWeight (f : Bool) (m t e : ℕ) : F :=
  ∑ i ∈ Finset.range m, (gap f (X : F[X]) 1 ^ t * X ^ e).coeff i

private theorem truncated (f : Bool) (a b c d : Wedge 1) (he : b.val.length = c.val.length)
    (N : ℕ) : X ^ N ∣ form f (X : F[X]) 1 a.val b.val c.val d.val -
      gap f X 1 ^ ((energy b.val + energy c.val) / 2) *
        ∑ z : LevelLE 1 N, X ^ energy z.val.val *
          C (fusion F a.val b.val z.val.val * fusion F z.val.val c.val d.val) := by
  let q := AdjoinRoot.mk (X ^ N : F[X])
  have hu : q X ^ N = 0 := by rw [← map_pow, AdjoinRoot.mk_eq_zero]
  apply AdjoinRoot.mk_eq_mk.mp
  change q _ = q _
  have hg : q (gap f X 1) = gap f (q X) 1 := by cases f <;> simp [gap]
  have hc (z : F) : q (C z) = algebraMap F (AdjoinRoot (X ^ N : F[X])) z := rfl
  simp only [map_form, map_one, map_mul, map_sum, map_pow, hg, hc]
  simpa only [map_mul] using local_chart F (q X) N f hu a b c d he

theorem cut (f : Bool) (a b c d : Wedge 1) (he : b.val.length = c.val.length)
    (m N : ℕ) (hm : m ≤ N) :
    (∑ i ∈ Finset.range m, (form f (X : F[X]) 1 a.val b.val c.val d.val).coeff i) =
      ∑ z : LevelLE 1 N, cutWeight F f m ((energy b.val + energy c.val) / 2) (energy z.val.val) *
        (fusion F a.val b.val z.val.val * fusion F z.val.val c.val d.val) := by
  have h := X_pow_dvd_iff.mp (truncated F f a b c d he N)
  unfold cutWeight
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  specialize h i ((Finset.mem_range.mp hi).trans_le hm)
  rw [coeff_sub, sub_eq_zero, Finset.mul_sum, finsetSum_coeff] at h
  simpa only [← mul_assoc, coeff_mul_C] using h

end Unification.OmegaNetworks.Sphere.Crossing
end

/-!
# Shifted crossing by splitting a binary form

At equal coordinates the four-site polynomial is a product of two
pairings. The first coefficients factor across one cut. Read the
remaining coefficients backwards in the other chart for the other
cut. Fusion with vacuum output converts the middle pairing to a wire.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere

open Polynomial

namespace Crossing

variable (F : Type*) [Field F]

private theorem eval_one (x y z w : List (Mode 1)) :
    (form false (X : F[X]) 1 x y z w).eval 1 = form false (1 : F) 1 x y z w := by
  simpa using map_form (evalRingHom (1 : F)) false X 1 x y z w

private theorem other (x y z w : Wedge 1) (he : y.val.length = z.val.length)
    (m N : ℕ) (hm : m ≤ N) :
    (∑ i ∈ Finset.range m, (form false 1 (X : F[X]) x.val y.val z.val w.val).coeff i) =
      (-1 : F) ^ (y.val.length * z.val.length) *
        ∑ b : LevelLE 1 N, cutWeight F true m ((energy z.val + energy y.val) / 2) (energy b.val.val) *
          (fusion F x.val z.val b.val.val * fusion F b.val.val y.val w.val) := by
  rw [← cut F true x z y w he.symm m N hm, swap_form, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (-1 : F[X]) ^ (y.val.length * z.val.length) =
    C ((-1 : F) ^ (y.val.length * z.val.length)) by simp, coeff_C_mul]

theorem slice : CrossingSlice F := by
  intro a b c l M N h
  let m := 2 * a + b + c + 1 - M
  refine ⟨fun x y i => cutWeight F false M ((b + c) / 2) (energy i.val.val) * fusion F x.val y.val i.val.val,
    fun w z i => fusion F i.val.val z.val w.val,
    fun x z i => (-1 : F) ^ (l * l) * cutWeight F true m ((c + b) / 2) (energy i.val.val) *
      fusion F x.val z.val i.val.val,
    fun w y i => fusion F i.val.val y.val w.val, ?_⟩
  intro x y z w hx hy hz hw hyl hzl
  have he := hyl.trans hzl.symm
  have eq := (form_degree F x.val y.val z.val w.val he).split M
  rw [eval_one, diagonal F x y z w he, hx, hy, hz, hw,
    show a + b + c + a + 1 - M = m by unfold m; omega,
    cut F false x y z w he M M le_rfl, other F x y z w he m N (by unfold m; omega)] at eq
  simpa only [hy, hz, hyl, hzl, Finset.mul_sum, mul_assoc] using eq

end Crossing

theorem shifted_crossing (K : Type*) [Field K] : ShiftedCrossing K :=
  shifted_of_finite K (finite_of_slice K (Crossing.slice K))

end Unification.OmegaNetworks.Sphere
end

/-!
# Fusion of simultaneous collisions

Groups are in cluster order. Their offsets determine the independent
fusion coefficients, leaving a signed pairing sum at the cluster centers.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere

variable {F R : Type*} {n r : ℕ}

namespace Cluster

private def active (c : Fin n → F) (xs : Fin n → List (Site F r)) : List (Leg F r) :=
  (List.ofFn (fun i => (xs i).map (Leg.moving (c i)))).flatten

private def ready {N : ℕ} (c : Fin n → F) (b : Fin n → LevelLE r N) : List (Site F r) :=
  (List.ofFn (fun i => (b i).val.val.map (c i, ·))).flatten

private theorem active_succ (c : Fin (n + 1) → F) (xs : Fin (n + 1) → List (Site F r)) :
    active c xs = (xs 0).map (Leg.moving (c 0)) ++ active (Fin.tail c) (Fin.tail xs) := by
  rw [active, List.ofFn_succ, List.flatten_cons]
  rfl

private theorem ready_succ {N : ℕ} (c : Fin (n + 1) → F) (b : Fin (n + 1) → LevelLE r N) :
    ready c b = (b 0).val.val.map (c 0, ·) ++ ready (Fin.tail c) (Fin.tail b) := by
  rw [ready, List.ofFn_succ, List.flatten_cons]
  rfl

variable [Field F] [CommRing R] [Algebra F R]

private theorem all_fused (u : R) (N : ℕ) (ys : List (Site F r)) :
    wick (pair u N) (ys.map Leg.fused) = algebraMap F R (wick fieldKernel ys) := by
  rw [wick_map, wick_hom]
  rfl

private theorem all_blocks (u : R) (N : ℕ) (hu : u ^ N = 0)
    (c : Fin n → F) (hc : Function.Injective c) (xs : Fin n → List (Site F r))
    (pre : List (Site F r)) :
    wick (pair u N) (pre.map Leg.fused ++ active c xs) =
      ∑ b : Fin n → LevelLE r N, u ^ (∑ i, energy (b i).val.val) *
        algebraMap F R ((∏ i, blockCoeff (xs i) (b i).val) *
          wick fieldKernel (pre ++ ready c b)) := by
  classical
  induction n generalizing pre with
  | zero => simp [active, ready, all_fused]
  | succ n ih =>
    have htail : Function.Injective (Fin.tail c) := hc.comp (Fin.succ_injective _)
    have ha : ∀ y ∈ active (Fin.tail c) (Fin.tail xs), ¬ belongs (c 0) y := by
      simp only [active, List.mem_flatten, List.mem_ofFn]
      rintro y ⟨_, ⟨i, rfl⟩, hy⟩
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
      exact fun e => Fin.succ_ne_zero i (hc e).symm
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => LevelLE r N)
    rw [active_succ, ← List.append_assoc, block u N (c 0) hu _ _ _ (by simp only [List.forall_mem_map, belongs, not_false_eq_true, implies_true]) ha,
      ← e.sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro z _
    have he : pre.map Leg.fused ++ z.val.val.map (fun i => Leg.fused (c 0, i)) =
        (pre ++ z.val.val.map (c 0, ·)).map Leg.fused := by
      simp [Function.comp_def]
    rw [he, ih _ htail, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    simp only [show e (z, b) = Fin.cons z b from rfl, Fin.sum_univ_succ, Fin.prod_univ_succ, ready_succ,
      Fin.cons_zero, Fin.cons_succ, Fin.tail_cons, List.append_assoc, pow_add, map_mul]
    dsimp only [Fin.tail]
    ring

end Cluster

open Cluster

/-- The normalized generator pairing sums agree over every nilpotent
extension. Taking the parameter modulo its Nth power recovers any desired
finite precision of the expansion. -/
theorem multifusion [Field F] [CommRing R] [Algebra F R] (c : Fin n → F) (xs : Fin n → List (Site F r))
    (hc : Function.Injective c) (u : R) (N : ℕ) (hu : u ^ N = 0) :
    wick (clusterKernel u N (Prod.fst : F × F → F) Prod.snd)
        (List.ofFn (fun i => (xs i).map (fun z => ((c i, z.1), z.2)))).flatten =
      ∑ b : Fin n → LevelLE r N, u ^ (∑ i, energy (b i).val.val) *
        algebraMap F R ((∏ i, blockCoeff (xs i) (b i).val) *
          wick fieldKernel (List.ofFn (fun i => (b i).val.val.map (c i, ·))).flatten) := by
  let lab (p : (F × F) × Mode r) := Leg.moving p.1.1 (p.1.2, p.2)
  have he : active c xs =
      ((List.ofFn (fun i => (xs i).map (fun z => ((c i, z.1), z.2)))).flatten).map lab := by
    simp [active, List.map_flatten, List.map_ofFn, Function.comp_def, lab]
  have h := all_blocks u N hu c hc xs []
  simp only [List.map_nil, List.nil_append, he, wick_map, lab, pair_moving, ready] at h
  exact h

end Unification.OmegaNetworks.Sphere
end

/-!
# Sphere forms on fixed-energy legs

Permuting the marked sites contributes a sign independent of the
chosen basis words because each word's parity equals its energy parity.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere

open Finset
open scoped Classical

variable {A F R : Type*} [Field F] [CommRing R] [Algebra F R] {r n : ℕ}

abbrev States (r : ℕ) (e : A → ℕ) := ∀ i, Level r (e i)

def marksAt {e : A → ℕ} (x : States r e) (i : A) : List (A × Mode r) :=
  (x i).val.val.map (i, ·)

theorem weight_list {e : A → ℕ} (x : States r e) (l : List A) :
    weight (l.flatMap (marksAt x)) = (l.map e).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have h : weight (marksAt x i) = e i := by
      simpa [weight, marksAt, Function.comp_def] using (x i).2
    simpa [weight, energy] using congrArg₂ (· + ·) h ih

private theorem sign_weight {e : A → ℕ} (x : States r e) (i j : A) :
    (-1 : R) ^ ((marksAt x i).length * (marksAt x j).length) = (-1) ^ (e i * e j) := by
  have he (a : A) : (marksAt x a).length % 2 = e a % 2 := by
    rw [marksAt, List.length_map, ← energy_mod_two, (x a).2]
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (e i * e j), Nat.mul_mod,
    he, he, ← Nat.mul_mod]

theorem wick_perm_sites (e : A → ℕ) {l l' : List A} (h : l.Perm l') :
    ∃ c : ℕ, ∀ (k : A × Mode r → A × Mode r → R), (∀ i j, k j i = -k i j) →
      ∀ (x : States r e) (p : List (A × Mode r)),
        wick k (p ++ l.flatMap (marksAt x)) =
          (-1) ^ c * wick k (p ++ l'.flatMap (marksAt x)) := by
  induction h with
  | nil => exact ⟨0, by simp⟩
  | cons i _ ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨c, fun k hk x p => by simpa [List.append_assoc] using hc k hk x (p ++ marksAt x i)⟩
  | swap i j l =>
    refine ⟨e j * e i, fun k hk x p => ?_⟩
    simpa only [List.flatMap_cons, List.append_assoc, sign_weight]
      using wick_swap_blocks hk p (marksAt x j) (marksAt x i) (l.flatMap (marksAt x))
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨c, hc⟩ := ih₁
    obtain ⟨d, hd⟩ := ih₂
    exact ⟨c + d, fun k hk x p => by rw [hc k hk, hd k hk, pow_add, mul_assoc]⟩

variable [Fintype A]

def inputs {e : A → ℕ} (x : States r e) : List (A × Mode r) :=
  univ.toList.flatMap (marksAt x)

theorem weight_inputs {e : A → ℕ} (x : States r e) : weight (inputs x) = ∑ i, e i := by
  rw [inputs, weight_list, ← List.sum_toFinset e (nodup_toList _)]
  simp

private def fiberList (f : A → Fin n) (j : Fin n) :=
  ({i | f i = j} : Finset _).toList

private theorem group_perm (f : A → Fin n) :
    univ.toList.Perm ((List.finRange n).flatMap (fiberList f)) := by
  have hd : ((List.finRange n).flatMap (fiberList f)).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun _ _ => nodup_toList _, (List.nodup_finRange n).imp ?_⟩
    intro i j h
    apply List.disjoint_left.mpr
    simp only [fiberList, mem_toList, mem_filter, mem_univ, true_and]
    exact fun _ hi hj => h (hi.symm.trans hj)
  apply (List.perm_ext_iff_of_nodup (nodup_toList _) hd).mpr
  simp [fiberList]

def blockInputs {e : A → ℕ} (f : A → Fin n) (o : A → F) (x : States r e) (j : Fin n) :
    List (Site F r) :=
  (fiberList f j).flatMap fun i => (x i).val.val.map (o i, ·)

omit [Field F] in
theorem blockInputs_eq {e : A → ℕ} (f : A → Fin n) (o : A → F) (x y : States r e)
    (j : Fin n) (h : ∀ i, f i = j → x i = y i) :
    blockInputs f o x j = blockInputs f o y j := by
  apply List.flatMap_congr
  intro i hi
  rw [h i (by simpa [fiberList] using hi)]

theorem grouped_fusion {e : A → ℕ} (c : Fin n → F) (hc : Function.Injective c)
    (f : A → Fin n) (o : A → F) (u : R) (N : ℕ) (hu : u ^ N = 0) :
    ∃ s : F, ∀ x : States r e, wick (clusterKernel u N (c ∘ f) o) (inputs x) =
      algebraMap F R s * ∑ b : Fin n → LevelLE r N, u ^ (∑ j, energy (b j).val.val) *
        algebraMap F R ((∏ j, blockCoeff (blockInputs f o x j) (b j).val) *
          wick fieldKernel (List.ofFn (fun j => (b j).val.val.map (c j, ·))).flatten) := by
  let k := clusterKernel (r := r) u N (c ∘ f) o
  have skew (i j : A × Mode r) : k j i = - k i j := by
    have h := Cluster.pair_skew u N (.moving (c (f i.1)) (o i.1, i.2))
      (.moving (c (f j.1)) (o j.1, j.2))
    rw [Cluster.pair_moving, Cluster.pair_moving] at h
    exact h
  obtain ⟨s, hs⟩ := wick_perm_sites (R := R) (r := r) e (group_perm f)
  refine ⟨(-1) ^ s, fun x => ?_⟩
  have h := hs k skew x []
  rw [map_pow, map_neg, map_one]
  simp only [List.nil_append, List.flatMap_assoc] at h
  rw [inputs, h, ← multifusion c (blockInputs f o x) hc u N hu]
  let move (i : A × Mode r) := ((c (f i.1), o i.1), i.2)
  have he : (List.ofFn (fun j =>
      (blockInputs f o x j).map (fun z => ((c j, z.1), z.2)))).flatten =
      ((List.finRange n).flatMap (fun j => (fiberList f j).flatMap (marksAt x))).map move := by
    rw [List.ofFn_eq_map, List.map_flatMap]
    apply List.flatMap_congr
    intro j _
    simp only [blockInputs, List.map_flatMap]
    apply List.flatMap_congr
    intro i hi
    have hij : f i = j := by simpa [fiberList] using hi
    simp [marksAt, move, Function.comp_def, hij]
  rw [he, wick_map]
  rfl

end Unification.OmegaNetworks.Sphere
end

/-!
# Passing an insertion through a seam

After fusing on the near side, sum the old seam state against the far
sphere. The transposed fusion map can be recovered there by regular
evaluations. The interpolation weights are independent of all states.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Motion

open scoped Classical
variable {F : Type} [Field F] {r : ℕ} {s : Finset F}

def stationary (c : s) (a : Wedge r) (ys : List (s × Mode r)) : F :=
  wick fieldKernel (a.val.map (c.val, ·) ++ spectators ys)

def moving (c : s) (a x : Wedge r) (ys : List (s × Mode r)) (z : F) : F :=
  wick fieldKernel ((triple c a.val x.val ys).map (atPoint z))

private theorem fusion_odd (a x b : Wedge r) (h : (energy a.val + energy x.val + energy b.val) % 2 = 1) :
    fusion F a.val x.val b.val = 0 := by
  apply wick_odd
  simp only [marks, List.length_append, List.length_map, List.length_reverse]
  have := energy_mod_two a.val
  have := energy_mod_two x.val
  have := energy_mod_two b.val
  omega

theorem recover_level (c : s) (T : Finset F) (hT : Disjoint T s) (e m e' w : ℕ)
    (bound : s.card * ((e + m + w) / 2) < T.card) :
    ∃ f : T → F, ∀ (a : Level r e) (x : Wedge r) (ys : List (s × Mode r)),
      energy x.val = m → (∀ y ∈ ys, y.1 ≠ c) → weight ys = w →
      (∑ b : Level r e', fusion F a.val.val x.val b.val.val * stationary c b.val ys) =
        ∑ z : T, f z * moving c a.val x ys z := by
  by_cases h : (e + m + e') % 2 = 1
  · refine ⟨0, fun a x ys hx _ _ => ?_⟩
    have hb (b : Level r e') : fusion F a.val.val x.val b.val.val = 0 :=
      fusion_odd _ _ _ (by rw [a.property, hx, b.property]; exact h)
    simp [hb]
  let j : ℤ := ((e' : ℤ) - e - m) / 2
  let H := (e + m + w) / 2
  obtain ⟨f, hf⟩ := recover_fusion (r := r) c T hT H bound j
  refine ⟨f, fun a x ys hx hy hw => ?_⟩
  have eqn := hf a.val.val x.val ys hy (by rw [weight_triple, a.property, hx, hw])
  have he : (energy a.val.val : ℤ) + energy x.val + 2 * j = e' := by
    rw [a.property, hx]
    unfold j
    omega
  dsimp only at eqn
  rw [he, ite_eq_right (by omega), Int.toNat_natCast] at eqn
  exact eqn

/-- A fixed lowering map for the whole construction. -/
def lowering (F : Type) [Field F] (r : ℕ) : (Wedge r →₀ F) →ₗ[F] (Wedge r →₀ F) :=
  (seam F r).choose

/-- Transpose the near-side fusion coefficient through the old seam.
One choice of lowering operator works for every position and energy.
The regular evaluation weights depend only on energies and marks. -/
theorem cross_seam (r : ℕ) :
    let S := lowering F r;
      (∀ x y : Wedge r, y ∈ (S (Finsupp.single x 1)).support →
        energy y.val ≤ energy x.val ∧ y.val.length = x.val.length) ∧
      ∀ (s : Finset F) (c : s) (T : Finset F), Disjoint T s →
      ∀ e m e' w : ℕ, s.card * ((e' + m + w) / 2) < T.card →
      ∃ f : ℕ → T → F, ∀ (b : Level r e') (x : Level r m) (ys : List (s × Mode r)),
        (∀ y ∈ ys, y.1 ≠ c) → weight ys = w →
        (∑ a : Level r e, fusion F a.val.val x.val.val b.val.val * stationary c a.val ys) =
        (S (Finsupp.single x.val 1)).sum (fun y q =>
          q * ∑ z : T, f (energy y.val) z * moving c b.val y ys z) := by
  intro S
  obtain ⟨hs, he⟩ := (seam F r).choose_spec
  refine ⟨hs, ?_⟩
  intro s c T hd e m e' w hw
  have hb (t : ℕ) : s.card * ((e' + min t m + w) / 2) < T.card :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hw
  choose f hf using fun t => recover_level (r := r) c T hd e' (min t m) e w (hb t)
  refine ⟨f, fun b x ys hy hw' => ?_⟩
  let u := S (Finsupp.single x.val 1)
  have e₁ (a : Level r e) : fusion F a.val.val x.val.val b.val.val =
      ∑ y ∈ u.support, u y * fusion F b.val.val y.val a.val.val := by
    have ht := DFunLike.congr_fun (he a.val b.val) (Finsupp.single x.val 1)
    simp only [entry, Finsupp.linearCombination_single, one_smul, LinearMap.comp_apply] at ht
    exact ht
  simp only [e₁, Finset.sum_mul, mul_assoc, Finsupp.sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hym
  have hle := (hs x.val y hym).1.trans_eq x.property
  rw [← Finset.mul_sum, hf (energy y.val) b y ys (min_eq_left hle).symm hy hw']

end Unification.OmegaNetworks.Sphere.Motion
end

/-!
# A single seam crossing

The near sphere has the first coordinate, its private sphere the second.
At a seam the private sphere is regular. Negative series orders therefore
force a drop on the shared seam. Only regular evaluations of the private
sphere and the far sphere are needed to reconstruct the crossing.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Motion

open Polynomial
open scoped Classical
variable {F : Type} [Field F] {r t : ℕ} {A B C : Finset F}

/-- New doubled energy after an order-`i` collision. -/
def fusedEnergy (e m : ℕ) (i : ℤ) : ℤ := (e : ℤ) + m + 2 * i

/-- Multiply the weighted energies by `2P` to use integral units.
The loss covers the insertion and its reserve. -/
theorem seam_drop (P e m n H d : ℕ) (j : ℤ) (v : ℤ × ℤ) (hv : v ∈ pairs P d 0 j)
    (hj : (P * m + n + 2 * P * H : ℕ) ≤ -j) :
    P * fusedEnergy e m v.1 + (P * m + n + 2 * P * H : ℕ) ≤ (P : ℤ) * e := by
  obtain ⟨eq, _, pos⟩ := mem_pairs hv
  unfold fusedEnergy
  push_cast at hj pos ⊢
  have h : (0 : ℤ) ≤ (2 : ℤ) * P * H := by positivity
  linarith only [eq, pos, hj, h, Int.natCast_nonneg n]

def sphereCoeff (z : F) (xs : List (Option A × Mode r)) (i : ℤ) : F :=
  (laurent z (numerator A xs) (denominatorPoly A xs)).coeff i

def pairedCoeff (P : ℕ) (z : F) (xs : List (Option A × Mode r)) (ys : List (Option B × Mode t))
    (j : ℤ) : F :=
  (laurent z (coupled P (numerator A xs) (numerator B ys))
    (coupled P (denominatorPoly A xs) (denominatorPoly B ys))).coeff j

/-- At a seam the second coordinate has no principal part. -/
theorem coeff_at_seam (p l : ℕ) [ExpChar F p] (z : F) (ha : z ^ (p ^ l) ∈ A) (hb : z ∉ B)
    (xs : List (Option A × Mode r)) (ys : List (Option B × Mode t)) (j : ℤ) :
    pairedCoeff (p ^ l) z xs ys j =
      ∑ v ∈ pairs (p ^ l) (weight xs / 2) 0 j,
        sphereCoeff (z ^ (p ^ l)) xs v.1 * sphereCoeff z ys v.2 := by
  let q := poles (A.erase (z ^ (p ^ l))) (fun _ => weight xs / 2)
  have hq : q.eval (z ^ (p ^ l)) ≠ 0 := poles_eval _ (Finset.notMem_erase _ _)
  have hB : (denominatorPoly B ys).eval z ≠ 0 := poles_eval _ hb
  have h := coupled_coeff p l z (numerator A xs) (numerator B ys) q (denominatorPoly B ys)
    (weight xs / 2) 0 hq hB j
  have hA : (X - Polynomial.C (z ^ (p ^ l))) ^ (weight xs / 2) * q = denominatorPoly A xs :=
    (poles_split _ ha).symm
  simpa only [hA, pow_zero, one_mul, pairedCoeff, sphereCoeff] using h

theorem recover_sphere (V : Finset F) (hV : Disjoint V B) (d : ℕ)
    (bound : B.card * d < V.card) (z : F) (i : ℤ) :
    ∃ g : V → F, ∀ ys : List (Option B × Mode t), weight ys / 2 = d →
      sphereCoeff z ys i = ∑ y : V, g y * wick fieldKernel (ys.map (atPoint y.val)) := by
  let q := poles B (fun _ => d)
  obtain ⟨g, hg⟩ := recover_coefficient V q (fun _ hy => poles_eval _ (Finset.disjoint_left.mp hV hy))
    q.natDegree (by simpa [q, degree_poles] using bound) z i
  refine ⟨g, fun ys he => ?_⟩
  have h : denominatorPoly B ys = q := by unfold denominatorPoly; rw [he]
  rw [← h] at hg
  rw [sphereCoeff, hg _ (degree_numerator B ys)]
  exact Finset.sum_congr rfl fun y _ =>
    congrArg (g y * ·) (eval_sphere B ys y.val (Finset.disjoint_left.mp hV y.property))

/-- Contract two spheres by equality on the indicated level. Negative
levels carry no states. -/
def sew (r : ℕ) (e : ℤ) (left right : Wedge r → F) : F :=
  if e < 0 then 0 else ∑ a : Level r e.toNat, left a.val * right a.val

theorem sew_nat (e : ℕ) (left right : Wedge r → F) :
    sew r (e : ℤ) left right = ∑ a : Level r e, left a.val * right a.val := by
  simp [sew]

private theorem sew_fusion {m : ℕ} (c : A) (ys : List (A × Mode r)) (hy : ∀ y ∈ ys, y.1 ≠ c)
    (x : Level r m) (e : ℕ) (i : ℤ) (right moved : Wedge r → F)
    (h : ∀ b : Level r (fusedEnergy e m i).toNat,
      (∑ a : Level r e, fusion F a.val.val x.val.val b.val.val * right a.val) = moved b.val) :
    sew r e (fun a => sphereCoeff c.val (triple c a.val x.val.val ys) i) right =
      sew r (fusedEnergy e m i) (fun b => stationary c b ys) moved := by
  let t := fusedEnergy e m i
  have hc (a : Level r e) :
      sphereCoeff c.val (triple c a.val.val x.val.val ys) i =
        if t < 0 then 0 else ∑ b : Level r t.toNat,
          fusion F a.val.val x.val.val b.val.val * stationary c b.val ys := by
    rw [sphereCoeff, coeff_fusion c _ _ _ hy, a.property, x.property]
    rfl
  rw [sew_nat]
  simp only [hc]
  change _ = sew r t _ _
  by_cases neg : t < 0
  · simp [sew, neg]
  simp only [sew, ite_eq_right neg, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← h b, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Value on the far sphere with the transformed insertion. -/
def transported (c : C) (V : Finset F) (S : (Wedge r →₀ F) →ₗ[F] (Wedge r →₀ F))
    (f : ℕ → V → F) (x : Wedge r) (ys : List (C × Mode r)) (b : Wedge r) : F :=
  (S (Finsupp.single x 1)).sum (fun y q =>
    q * ∑ z : V, f (energy y.val) z * moving c b y ys z)

/-- Reconstruct a seam coefficient by regular evaluations on the far
and private spheres, sewing at the lower level. The near and far spectator
energies are `u,w`. The private sphere has total doubled energy `n+v`,
including `n` from the mover. All weights are uniform in the basis entries. -/
theorem seam_step (p l : ℕ) [ExpChar F p] (z : F) (ha : z ^ (p ^ l) ∈ A) (hb : z ∉ B)
    (c : C) (U V : Finset F) (hU : Disjoint U B) (hV : Disjoint V C)
    (e m n H u v w : ℕ) (hB : B.card * ((n + v) / 2) < U.card)
    (hC : C.card * ((e + m + w) / 2) < V.card) :
    let P := p ^ l
    let d : A := ⟨z ^ P, ha⟩
    let S := lowering F r
    ∃ (f : ℕ → ℕ → V → F) (g : ℤ → U → F),
      (∀ x y : Wedge r, y ∈ (S (Finsupp.single x 1)).support →
        energy y.val ≤ energy x.val ∧ y.val.length = x.val.length) ∧
      ∀ (j : ℤ), (P * m + n + 2 * P * H : ℕ) ≤ -j →
      ∀ (x : Level r m) (ys : List (A × Mode r)) (bs : List (Option B × Mode t))
        (fs : List (C × Mode r)), (∀ y ∈ ys, y.1 ≠ d) → (∀ y ∈ fs, y.1 ≠ c) →
        weight ys = u → weight bs = n + v → weight fs = w →
        sew r e (fun a => pairedCoeff P z (triple d a.val x.val.val ys) bs j)
          (fun a => stationary c a fs) =
          ∑ q ∈ pairs P ((e + m + u) / 2) 0 j,
            let E := fusedEnergy e m q.1
            sew r E (fun b => stationary d b ys) (transported c V S (f E.toNat) x.val fs) *
              ∑ y : U, g q.2 y * wick fieldKernel (bs.map (atPoint y.val)) := by
  intro P d S
  obtain ⟨hs, ht⟩ := cross_seam (F := F) r
  have hx (E : ℕ) (he : E ≤ e) : C.card * ((E + m + w) / 2) < V.card :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hC
  choose! f hf using fun E he => ht C c V hV e m E w (hx E he)
  choose g hg using fun j => recover_sphere (t := t) U hU ((n + v) / 2) hB z j
  refine ⟨f, g, hs, ?_⟩
  intro j hj x ys bs fs hy hfs hu hv hw
  let left (a : Wedge r) := triple d a.val x.val.val ys
  let I := pairs P ((e + m + u) / 2) 0 j
  have h (a : Level r e) : pairedCoeff P z (left a.val) bs j =
      ∑ q ∈ I, sphereCoeff d.val (left a.val) q.1 * sphereCoeff z bs q.2 := by
    rw [coeff_at_seam p l z ha hb, weight_triple, a.property, x.property, hu]
  rw [sew_nat]
  change (∑ a : Level r e, pairedCoeff P z (left a.val) bs j * stationary c a.val fs) = _
  simp only [h, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq => ?_
  have he : (fusedEnergy e m q.1).toNat ≤ e := by
    have drop := seam_drop P e m n H _ j q hq hj
    have hp : (0 : ℤ) < P := by exact_mod_cast expChar_pow_pos F p l
    have le : (P : ℤ) * fusedEnergy e m q.1 ≤ P * e := by omega
    have := le_of_mul_le_mul_left le hp
    omega
  have eqn := sew_fusion d ys hy x e q.1 (fun a => stationary c a fs)
    (transported c V S (f _) x.val fs) (fun b => hf _ he b x fs hfs hw)
  rw [sew_nat] at eqn
  rw [← eqn, ← hg q.2 bs (by rw [hv]), Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

end Unification.OmegaNetworks.Sphere.Motion
end

/-!
# Motion on paired spheres

In the shared coordinate, the powers in the first sphere's denominator
are multiplied by the characteristic power. Reconstruct from the
prescribed series orders and fuse each insertion coefficient.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Motion

open Polynomial Finset
open scoped Classical
variable {F : Type} [Field F] {r t : ℕ} {A B : Finset F}

def powered (P : ℕ) (s : Finset F) : Finset F := s.image (· ^ P)

def poleOrder (P d e : ℕ) (B : Finset F) (z : F) : ℕ :=
  P * d + if z ∈ B then e else 0

variable (p l : ℕ) [ExpChar F p]

theorem power_injective : Function.Injective (fun z : F => z ^ (p ^ l)) := by
  intro x y h
  dsimp only at h
  apply sub_eq_zero.mp
  by_contra ne
  apply pow_ne_zero (p ^ l) ne
  rw [sub_pow_expChar_pow, h, sub_self]

theorem paired_poles (S B : Finset F) (h : B ⊆ S) (d e : ℕ) :
    coupled (p ^ l) (poles (powered (p ^ l) S) (fun _ => d)) (poles B (fun _ => e)) =
      poles S (poleOrder (p ^ l) d e B) := by
  have hA : (poles (powered (p ^ l) S) (fun _ => d)).comp (X ^ (p ^ l)) =
      poles S (fun _ => p ^ l * d) := by
    unfold poles powered
    rw [prod_image (power_injective p l).injOn, Polynomial.prod_comp]
    refine prod_congr rfl fun z _ => ?_
    rw [pow_comp, sub_comp, X_comp, C_comp, map_pow, ← sub_pow_expChar_pow, pow_mul]
  have hB : poles B (fun _ => e) = poles S (fun z => if z ∈ B then e else 0) := by
    unfold poles
    rw [← prod_subset h (fun z _ hz => by simp [hz])]
    exact prod_congr rfl fun z hz => by simp [hz]
  rw [coupled, hA, hB]
  unfold poles poleOrder
  simp only [pow_add, prod_mul_distrib]

private theorem degree_pair (P : ℕ) (hP : P ≠ 0) (xs : List (Option A × Mode r))
    (ys : List (Option B × Mode t)) :
    (coupled P (numerator A xs) (numerator B ys)).natDegree ≤
      (coupled P (denominatorPoly A xs) (denominatorPoly B ys)).natDegree := by
  have monic (S : Finset F) (H : ℕ) : (poles S (fun _ => H)).Monic :=
    monic_prod_of_monic _ _ fun z _ => (monic_X_sub_C z).pow H
  have hA : ((denominatorPoly A xs).comp (X ^ P)).Monic :=
    (monic A _).comp (monic_X.pow P) (by simp [hP])
  have hB : (denominatorPoly B ys).Monic := monic B _
  unfold coupled
  rw [natDegree_mul hA.ne_zero hB.ne_zero]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_comp, natDegree_comp]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (degree_numerator A xs)) (degree_numerator B ys)

/-- The interpolation weights are independent of every basis mode.
The private sphere may omit stationary marks, including the seams. -/
theorem paired_reconstruction {S seams : Finset F} (hB : B ⊆ S) (hs : seams ⊆ S)
    {collector : F} (hc : collector ∈ S) (hc' : collector ∉ seams)
    (g L : ℕ) (hg : seams.card ≤ g) (d e : ℕ) (z : F) (hz : z ∉ S) :
    let P := p ^ l
    let D := poleOrder P d e B
    ∃ c : (Σ y : S, Fin (orders seams collector D g L y.val)) → F,
      ∀ (xs : List (Option (powered P S) × Mode r)) (ys : List (Option B × Mode t)),
        weight xs / 2 = d → weight ys / 2 = e →
        wick fieldKernel (xs.map (atPoint (z ^ P))) * wick fieldKernel (ys.map (atPoint z)) =
          ∑ i, c i * pairedCoeff P i.1.val xs ys ((i.2.val : ℤ) - D i.1.val) := by
  intro P D
  obtain ⟨c, h⟩ := reconstruct_motion hs hc hc' D hg L z
  refine ⟨c, fun xs ys hd he => ?_⟩
  let A := powered P S
  have hA : z ^ P ∉ A := by
    intro h
    obtain ⟨x, hx, he⟩ := mem_image.mp h
    exact hz (power_injective p l he ▸ hx)
  have eqn : coupled P (denominatorPoly A xs) (denominatorPoly B ys) = poles S D := by
    rw [denominatorPoly, denominatorPoly, hd, he]
    exact paired_poles p l S B hB d e
  rw [← eqn] at h
  have key := h _ (degree_pair P (expChar_pow_pos F p l).ne' xs ys)
  rw [← eval_sphere _ _ _ hA, ← eval_sphere _ _ _ (fun h => hz (hB h))]
  simpa only [pairedCoeff, coupled, eval_mul, eval_comp, eval_pow, eval_X,
    div_mul_div_comm] using key

/-- The weighted energy after fusion is the sum of the two incident
energies plus the series order, in units of `2P`. -/
theorem insertion_energy (P a b x y d e : ℕ) (j : ℤ) (v : ℤ × ℤ) (hv : v ∈ pairs P d e j) :
    (P : ℤ) * fusedEnergy a x v.1 + fusedEnergy b y v.2 =
      (P * a + b : ℕ) + (P * x + y : ℕ) + 2 * j := by
  unfold fusedEnergy
  push_cast
  linear_combination 2 * (mem_pairs hv).1

/-- Fusion through one specified level, or zero at a negative level. -/
def fusedAt (c : A) (a x : Wedge r) (ys : List (A × Mode r)) (i : ℤ) : F :=
  sew r (fusedEnergy (energy a.val) (energy x.val) i)
    (fun b => fusion F a.val x.val b.val) (fun b => stationary c b ys)

private theorem sphereCoeff_eq (c : A) (a x : Wedge r) (ys : List (A × Mode r))
    (hy : ∀ y ∈ ys, y.1 ≠ c) (i : ℤ) :
    sphereCoeff c.val (triple c a.val x.val ys) i = fusedAt c a x ys i :=
  coeff_fusion c a.val x.val ys hy i

/-- At an insertion mark each term fuses both incident legs. -/
theorem insertion_step (z : F) (hA : z ^ (p ^ l) ∈ A) (hB : z ∈ B)
    (a x : Wedge r) (b y : Wedge t) (ys : List (A × Mode r)) (ws : List (B × Mode t))
    (hy : ∀ i ∈ ys, i.1 ≠ ⟨z ^ (p ^ l), hA⟩) (hw : ∀ i ∈ ws, i.1 ≠ ⟨z, hB⟩) (j : ℤ) :
    let c : A := ⟨z ^ (p ^ l), hA⟩
    let f : B := ⟨z, hB⟩
    let u := triple c a.val x.val ys
    let v := triple f b.val y.val ws
    pairedCoeff (p ^ l) z u v j =
      ∑ q ∈ pairs (p ^ l) (weight u / 2) (weight v / 2) j,
        fusedAt c a x ys q.1 * fusedAt f b y ws q.2 := by
  intro c f u v
  let d := weight u / 2
  let e := weight v / 2
  let q₁ := poles (A.erase (z ^ (p ^ l))) (fun _ => d)
  let q₂ := poles (B.erase z) (fun _ => e)
  have h₁ : q₁.eval (z ^ (p ^ l)) ≠ 0 := poles_eval _ (notMem_erase _ _)
  have h₂ : q₂.eval z ≠ 0 := poles_eval _ (notMem_erase _ _)
  have h := coupled_coeff p l z (numerator A u) (numerator B v) q₁ q₂ d e h₁ h₂ j
  have ha : (X - C (z ^ (p ^ l))) ^ d * q₁ = denominatorPoly A u := (poles_split _ hA).symm
  have hb : (X - C z) ^ e * q₂ = denominatorPoly B v := (poles_split _ hB).symm
  dsimp only at h
  rw [ha, hb] at h
  unfold pairedCoeff
  rw [h]
  exact sum_congr rfl fun q _ =>
    congrArg₂ (· * ·) (sphereCoeff_eq c a x ys hy q.1) (sphereCoeff_eq f b y ws hw q.2)

end Unification.OmegaNetworks.Sphere.Motion
end

/-!
# Fixed-energy tables in paired motion

The order of the exterior arguments is fixed before interpolating. A
collision can take place at any stationary mark. Bringing that mark
and the moving site to the front contributes a scalar depending only
on the energy labels and the mark.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Motion

open Finset Polynomial
open scoped Classical
variable {F : Type} [Field F] {S T : Finset F} {r t : ℕ}
variable {a : Option S → ℕ} {b : Option T → ℕ}

def rest (z : S) (x : States r a) : List (S × Mode r) :=
  (univ.erase z).toList.flatMap (marksAt (fun j => x (some j)))

def restWeight (z : S) (a : Option S → ℕ) := ∑ j ∈ univ.erase z, a (some j)

omit [Field F] in
theorem weight_rest (z : S) (x : States r a) : weight (rest z x) = restWeight z a := by
  rw [rest, weight_list, ← List.sum_toFinset _ (nodup_toList _), toList_toFinset]
  rfl

omit [Field F] in
theorem rest_avoids (z : S) (x : States r a) : ∀ y ∈ rest z x, y.1 ≠ z := by
  intro y hy
  obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp hy
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
  exact (mem_erase.mp (mem_toList.mp hi)).1

def front (z : S) (x : States r a) : List (Option S × Mode r) :=
  triple z (x (some z)).val.val (x none).val.val (rest z x)

omit [Field F] in
theorem weight_front (z : S) (x : States r a) : weight (front z x) = weight (inputs x) := by
  rw [front, weight_triple, (x (some z)).property, (x none).property, weight_rest,
    weight_inputs, Fintype.sum_option]
  unfold restWeight
  have := sum_erase_add univ (fun i => a (some i)) (mem_univ z)
  omega

omit [Field F] in
theorem front_update (z : S) (x : States r a) (v : Level r (a (some z))) :
    front z (Function.update x (some z) v) = triple z v.val.val (x none).val.val (rest z x) := by
  have he : rest z (Function.update x (some z) v) = rest z x := by
    apply List.flatMap_congr
    intro i hi
    have hn : some i ≠ some z := by simpa using (mem_erase.mp (mem_toList.mp hi)).1
    simp [marksAt, hn]
  rw [front, he, Function.update_self, Function.update_of_ne (by simp : none ≠ some z)]

private theorem ordered (z : S) (a : Option S → ℕ) :
    ∃ c : F, c ≠ 0 ∧ ∀ x : States r a, numerator S (inputs x) = C c * numerator S (front z x) := by
  let l := some z :: none :: (univ.erase z).toList.map some
  have h : univ.toList.Perm l := by
    have hl : l.Nodup := by simp [l, List.nodup_map_iff (Option.some_injective _), nodup_toList]
    apply (List.perm_ext_iff_of_nodup (nodup_toList _) hl).mpr
    rintro (_ | i) <;> simp [l, eq_or_ne]
  obtain ⟨n, hn⟩ := wick_perm_sites (R := F[X]) (r := r) a h
  refine ⟨(-1) ^ n, by simp, fun x => ?_⟩
  have hh := hn _ (Routing.polynomial_skew (trajectories S)) x []
  simpa [l, numerator, Routing.correlatorPoly, front, triple, inputs, marksAt, rest,
    List.flatMap_map, List.map_flatMap, Function.comp_def] using hh

theorem coeff_scale (z c : F) (p q : F[X]) (j : ℤ) :
    (laurent z (C c * p) q).coeff j = c * (laurent z p q).coeff j := by
  simp only [laurent, taylor_mul, taylor_C, Polynomial.coe_mul, Polynomial.coe_C, map_mul,
    HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, mul_div_assoc, HahnSeries.coeff_single_mul,
    sub_zero]

theorem reorder_left (z : S) (a : Option S → ℕ) :
    ∃ c : F, c ≠ 0 ∧ ∀ (x : States r a) (P : ℕ) (u : F) (ys : List (Option T × Mode t)) (j : ℤ),
      pairedCoeff P u (inputs x) ys j = c * pairedCoeff P u (front z x) ys j := by
  obtain ⟨c, hc, he⟩ := ordered (r := r) z a
  refine ⟨c, hc, fun x P u ys j => ?_⟩
  simp only [pairedCoeff, he, denominatorPoly, weight_front, coupled, mul_comp, C_comp, mul_assoc,
    coeff_scale]

theorem reorder_right (z : T) (b : Option T → ℕ) :
    ∃ c : F, c ≠ 0 ∧ ∀ (y : States t b) (P : ℕ) (u : F) (xs : List (Option S × Mode r)) (j : ℤ),
      pairedCoeff P u xs (inputs y) j = c * pairedCoeff P u xs (front z y) j := by
  obtain ⟨c, hc, he⟩ := ordered (r := t) z b
  refine ⟨c, hc, fun y P u xs j => ?_⟩
  simp only [pairedCoeff, he, denominatorPoly, weight_front, coupled]
  rw [mul_left_comm _ (C c), coeff_scale]

/-- Sum an arbitrary joint table on the two movers and all spectators.
Its entries are independent of the internal seam index. -/
theorem table_seam {B : Finset F} (p l : ℕ) [ExpChar F p] (z : F) (hz : z ^ (p ^ l) ∈ S)
    (hz' : z ∉ T) (c : B) (U V : Finset F) (hU : Disjoint U T) (hV : Disjoint V B)
    (a : Option S → ℕ) (b : Option T → ℕ) (H w : ℕ)
    (ht : T.card * ((∑ i, b i) / 2) < U.card)
    (hb : B.card * ((a (some ⟨z ^ (p ^ l), hz⟩) + a none + w) / 2) < V.card) :
    let P := p ^ l
    let d : S := ⟨z ^ P, hz⟩
    let e := a (some d)
    let m := a none
    ∃ (q : F) (L : (Wedge r →₀ F) →ₗ[F] (Wedge r →₀ F)) (f : ℕ → ℕ → V → F) (g : ℤ → U → F),
      q ≠ 0 ∧ (∀ x y : Wedge r, y ∈ (L (Finsupp.single x 1)).support →
        energy y.val ≤ energy x.val ∧ y.val.length = x.val.length) ∧
      ∀ (j : ℤ), (P * m + b none + 2 * P * H : ℕ) ≤ -j →
      ∀ (I : Type) (_ : Fintype I) (W : I → F) (x : I → States r a) (y : I → States t b)
        (fs : I → List (B × Mode r)), (∀ i k, k ∈ fs i → k.1 ≠ c) → (∀ i, weight (fs i) = w) →
        (∑ i, W i * ∑ h : Level r e,
          pairedCoeff P z (inputs (Function.update (x i) (some d) h)) (inputs (y i)) j *
            stationary c h.val (fs i)) =
          q * ∑ v ∈ pairs P ((e + m + restWeight d a) / 2) 0 j,
            let E := fusedEnergy e m v.1
            ∑ i, W i * (sew r E (fun h => stationary d h (rest d (x i)))
              (transported c V L (f E.toNat) (x i none).val (fs i)) *
              ∑ s : U, g v.2 s * wick fieldKernel ((inputs (y i)).map (atPoint s.val))) := by
  intro P d e m
  obtain ⟨q, hq, hr⟩ := reorder_left (r := r) (T := T) (t := t) d a
  rw [Fintype.sum_option] at ht
  let L := lowering F r
  obtain ⟨f, g, hL, h⟩ := seam_step (r := r) (t := t) p l z hz hz' c U V hU hV
    e m (b none) H (restWeight d a) _ w ht hb
  refine ⟨q, L, f, g, hq, hL, ?_⟩
  intro j hj I _ W x y fs hf hw
  have hv (i : I) := h j hj (x i none) (rest d (x i)) (inputs (y i)) (fs i)
    (rest_avoids d (x i)) (hf i) (weight_rest d (x i))
    (by rw [weight_inputs, Fintype.sum_option]) (hw i)
  simp only [hr, front_update, mul_assoc q, ← mul_sum]
  have eval (i : I) := (sew_nat e (fun a => pairedCoeff P z
    (triple d a.val (x i none).val.val (rest d (x i))) (inputs (y i)) j)
    (fun a => stationary c a (fs i))).symm.trans (hv i)
  simp only [eval, mul_left_comm _ q, ← mul_sum]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]

/-- Simultaneous fusion at an insertion for any joint table of inputs. -/
theorem table_insertion (p l : ℕ) [ExpChar F p] (z : F) (hz : z ^ (p ^ l) ∈ S) (hz' : z ∈ T)
    (a : Option S → ℕ) (b : Option T → ℕ) :
    let P := p ^ l
    let c : S := ⟨z ^ P, hz⟩
    let d : T := ⟨z, hz'⟩
    ∃ q : F, q ≠ 0 ∧ ∀ (j : ℤ) (I : Type) (_ : Fintype I) (W : I → F)
      (x : I → States r a) (y : I → States t b),
      (∑ i, W i * pairedCoeff P z (inputs (x i)) (inputs (y i)) j) =
        q * ∑ v ∈ pairs P ((∑ i, a i) / 2) ((∑ i, b i) / 2) j, ∑ i, W i *
          (fusedAt c (x i (some c)).val (x i none).val (rest c (x i)) v.1 *
           fusedAt d (y i (some d)).val (y i none).val (rest d (y i)) v.2) := by
  intro P c d
  obtain ⟨q, hq, hr⟩ := reorder_left (r := r) (T := T) (t := t) c a
  obtain ⟨u, hu, hs⟩ := reorder_right (r := r) (S := S) (t := t) d b
  refine ⟨q * u, mul_ne_zero hq hu, ?_⟩
  intro j I _ W x y
  have H (i : I) : pairedCoeff P z (front c (x i)) (front d (y i)) j =
      ∑ v ∈ pairs P ((∑ i, a i) / 2) ((∑ i, b i) / 2) j,
        fusedAt c (x i (some c)).val (x i none).val (rest c (x i)) v.1 *
        fusedAt d (y i (some d)).val (y i none).val (rest d (y i)) v.2 := by
    rw [← weight_inputs (x i), ← weight_inputs (y i), ← weight_front c, ← weight_front d]
    exact insertion_step p l z hz hz' _ _ _ _ _ _ (rest_avoids c _) (rest_avoids d _) j
  simp only [hr, hs, H, ← mul_assoc q u, mul_left_comm _ (q * u), ← mul_sum]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]

end Unification.OmegaNetworks.Sphere.Motion
end

/-!
# Fusion terms of definite energy

The candidate count depends polynomially on the truncation order.
Each candidate separates across a chosen block through a single
intermediate energy space.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere

open Finset
open scoped Classical

variable {A F R : Type*} [Fintype A] [Field F] [CommRing R] [Algebra F R] {r n : ℕ}

abbrev Pattern (n N : ℕ) := Fin n → Fin (N + 1)

private def regroup (r n N : ℕ) :
    (Σ t : Pattern n N, States r (fun i => (t i).val)) ≃ (Fin n → LevelLE r N) := by
  let f (z : Σ t : Pattern n N, States r (fun i => (t i).val)) (j : Fin n) : LevelLE r N :=
    ⟨(z.2 j).val, (z.2 j).2.le.trans (Nat.le_of_lt_succ (z.1 j).isLt)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨t, x⟩ ⟨s, y⟩ h
    have he (j) : (x j).val = (y j).val := congrArg Subtype.val (congrFun h j)
    have hts : t = s := by
      funext j
      apply Fin.ext
      exact (x j).2.symm.trans ((congrArg (fun w : Wedge r => energy w.val) (he j)).trans (y j).2)
    subst s
    have : x = y := funext fun j => Subtype.ext (he j)
    rw [this]
  · intro y
    let t (j : Fin n) : Fin (N + 1) := ⟨energy (y j).val.val, Nat.lt_succ_of_le (y j).2⟩
    exact ⟨⟨t, fun j => ⟨(y j).val, rfl⟩⟩, rfl⟩

def outerForm (c : Fin n → F) {g : Fin n → ℕ} (b : States r g) : F :=
  wick fieldKernel (List.ofFn (fun j => (b j).val.val.map (c j, ·))).flatten

def fusedTerm {e : A → ℕ} (c : Fin n → F) (f : A → Fin n) (o : A → F) (g : Fin n → ℕ)
    (x : States r e) : F :=
  ∑ b : States r g, (∏ j, blockCoeff (blockInputs f o x j) (b j).val) * outerForm c b

theorem fusion_terms {e : A → ℕ} (c : Fin n → F) (hc : Function.Injective c)
    (f : A → Fin n) (o : A → F) (u : R) (N : ℕ) (hu : u ^ N = 0) :
    ∃ s : F, ∀ x : States r e, wick (clusterKernel u N (c ∘ f) o) (inputs x) =
      ∑ t : Pattern n N, u ^ (∑ j, (t j).val) *
        algebraMap F R (s * fusedTerm c f o (fun j => (t j).val) x) := by
  obtain ⟨s, hs⟩ := grouped_fusion (r := r) (e := e) c hc f o u N hu
  refine ⟨s, fun x => ?_⟩
  rw [hs, ← (regroup r n N).sum_comp, Fintype.sum_sigma, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp only [fusedTerm, mul_sum, map_sum, map_mul]
  refine sum_congr rfl fun b _ => ?_
  have hh (j : Fin n) : ((regroup r n N ⟨t, b⟩) j).val = (b j).val := rfl
  simp only [hh, outerForm, show ∀ j, energy (b j).val.val = (t j).val from fun j => (b j).2]
  ring

theorem fused_separates {e : A → ℕ} (c : Fin n → F)
    (f : A → Fin n) (o : A → F) (g : Fin n → ℕ) (j : Fin n) :
    ∃ L R : Level r (g j) → States r e → F,
      (∀ x, fusedTerm c f o g x = ∑ t, L t x * R t x) ∧
      (∀ t x y, (∀ i, f i = j → x i = y i) → L t x = L t y) ∧
      (∀ t x y, (∀ i, f i ≠ j → x i = y i) → R t x = R t y) := by
  let fac (i : Fin n) (w : Level r (g i)) (x : States r e) := blockCoeff (blockInputs f o x i) w.val
  let rest (b : States r g) (x : States r e) :=
    (∏ i ∈ univ.erase j, fac i (b i) x) * outerForm c b
  refine ⟨fac j, fun t x => ∑ b with b j = t, rest b x, ?_, ?_, ?_⟩
  · intro x
    rw [fusedTerm, ← sum_fiberwise univ (fun b : States r g => b j)]
    refine sum_congr rfl fun t _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b hb => ?_
    rw [← (mem_filter.mp hb).2, ← mul_prod_erase _ _ (mem_univ j), mul_assoc]
  · intro t x y h
    unfold fac
    rw [blockInputs_eq f o x y j h]
  · intro t x y h
    refine sum_congr rfl fun b _ => ?_
    unfold rest
    congr 1
    refine prod_congr rfl fun i hi => ?_
    unfold fac
    rw [blockInputs_eq f o x y i (fun a ha => h a (ha ▸ (mem_erase.mp hi).1))]

end Unification.OmegaNetworks.Sphere
