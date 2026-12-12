module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Exact 2D area law

On a finite rectangular lattice with free boundary and cyclic gauge group ℤ/Nℤ
of order N ≥ 1, a rectangular Wilson loop of charge `r` and area `A` has Gibbs
expectation `c_r(β)^A`.

Here `A` counts the enclosed plaquettes and `c_r(β)` is the mean of the charge-`r`
character under the single-plaquette weight `exp(β Re χ₁(g))`.

A spanning tree consists of every horizontal link and the leftmost vertical links.
Keeping these links and replacing the others by plaquette holonomies gives a
bijection. Two link fields have the same plaquettes exactly when they differ by
a gauge transformation. The tree sum cancels from the Gibbs expectation, leaving
independent plaquettes. The oriented curl telescopes along both axes, including
for rectangles strictly inside the lattice.

For every nonzero charge and every finite real β, the one-plaquette average has
modulus strictly below one. The loop expectation therefore decays in modulus
with area, and the string tension is positive. The Wilson-loop interpretation
of this finite-volume area law is confinement. The proof takes no thermodynamic
limit and does not rule out a phase transition. It establishes no 4D result,
mass gap or continuum limit.

For β > 0 the coefficient is real and positive, so the tension is the ordinary
negative logarithm. For nonzero charge at β = 0 the coefficient vanishes and
the tension is infinite.
-/

@[expose] public section

namespace Unification.LatticeGauge2D

open Finset
open scoped ComplexConjugate

noncomputable section

variable {w h N : ℕ}

/-- A row or column of cells, specified by its two bounding vertices. -/
structure Segment (n : ℕ) where
  lo : Fin (n + 1)
  hi : Fin (n + 1)
  ordered : lo ≤ hi

/-- Cell indices strictly below a vertex. -/
def before {n : ℕ} (i : Fin (n + 1)) : Finset (Fin n) :=
  univ.filter fun j => j.val < i.val

private theorem before_zero {n : ℕ} : before (0 : Fin (n + 1)) = ∅ := by
  ext
  simp [before]

private theorem before_succ {n : ℕ} (i : Fin n) :
    before i.succ = insert i (before i.castSucc) := by
  ext j
  simp only [before, mem_filter, mem_univ, true_and, Fin.val_succ, Fin.val_castSucc,
    mem_insert, Fin.ext_iff]
  omega

private theorem not_before {n : ℕ} (i : Fin n) : i ∉ before i.castSucc := by
  simp [before]

private theorem before_subset {n : ℕ} (s : Segment n) : before s.lo ⊆ before s.hi := by
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hj).2 s.ordered⟩

private theorem card_before {n : ℕ} (i : Fin (n + 1)) : (before i).card = i.val := by
  induction i using Fin.induction with
  | zero => simp [before_zero]
  | succ i ih => rw [before_succ, card_insert_of_notMem (not_before i), ih]; rfl

/-- Indices from the lower endpoint up to, but excluding, the upper one. -/
def Segment.cells {n : ℕ} (s : Segment n) : Finset (Fin n) := before s.hi \ before s.lo

theorem Segment.card_cells {n : ℕ} (s : Segment n) :
    s.cells.card = s.hi.val - s.lo.val := by
  rw [Segment.cells, card_sdiff_of_subset (before_subset s), card_before, card_before]

private theorem telescope_before {n : ℕ} (f : Fin (n + 1) → ZMod N) (i : Fin (n + 1)) :
    ∑ j ∈ before i, (f j.succ - f j.castSucc) = f i - f 0 := by
  induction i using Fin.induction with
  | zero => simp [before_zero]
  | succ i ih => rw [before_succ, sum_insert (not_before i), ih]; abel

private theorem telescope {n : ℕ} (s : Segment n) (f : Fin (n + 1) → ZMod N) :
    ∑ j ∈ s.cells, (f j.succ - f j.castSucc) = f s.hi - f s.lo := by
  rw [Segment.cells, sum_sdiff_eq_sub (before_subset s), telescope_before, telescope_before]
  abel

/-- A face is indexed by its lower left vertex. -/
abbrev Face (w h : ℕ) := Fin w × Fin h

/-- Horizontal and vertical links, oriented right and up, with no periodic identifications. -/
abbrev Links (w h N : ℕ) :=
  (Fin w → Fin (h + 1) → ZMod N) × (Fin (w + 1) → Fin h → ZMod N)

/-- A gauge transformation adds the difference of endpoint potentials to each link. -/
def gauge (u : Fin (w + 1) → Fin (h + 1) → ZMod N) (L : Links w h N) : Links w h N :=
  (fun i y => L.1 i y + (u i.succ y - u i.castSucc y),
   fun x j => L.2 x j + (u x j.succ - u x j.castSucc))

/-- Counterclockwise oriented sum around one face. -/
def plaquette (L : Links w h N) (p : Face w h) : ZMod N :=
  (L.2 p.1.succ p.2 - L.2 p.1.castSucc p.2) -
    (L.1 p.1 p.2.succ - L.1 p.1 p.2.castSucc)

theorem plaquette_gauge (u : Fin (w + 1) → Fin (h + 1) → ZMod N) (L : Links w h N) :
    plaquette (gauge u L) = plaquette L := by
  funext p
  simp only [plaquette, gauge]
  abel

/-- Holonomy from the four boundary sides, with the same orientation as a face. -/
def boundary (x : Segment w) (y : Segment h) (L : Links w h N) : ZMod N :=
  (∑ j ∈ y.cells, (L.2 x.hi j - L.2 x.lo j)) -
    ∑ i ∈ x.cells, (L.1 i y.hi - L.1 i y.lo)

/-- Interior links cancel in the sum of the enclosed plaquettes. -/
theorem boundary_eq_sum (x : Segment w) (y : Segment h) (L : Links w h N) :
    boundary x y L = ∑ p ∈ x.cells ×ˢ y.cells, plaquette L p := by
  unfold plaquette
  rw [sum_sub_distrib, sum_product_right, sum_product]
  unfold boundary
  congr 1
  · exact sum_congr rfl fun j _ => (telescope x fun i => L.2 i j).symm
  · exact sum_congr rfl fun i _ => (telescope y (L.1 i)).symm

/-- Free coordinates on the spanning tree, including the left edge of the lattice. -/
abbrev Tree (w h N : ℕ) := (Fin w → Fin (h + 1) → ZMod N) × (Fin h → ZMod N)

/-- Reconstruct each row of vertical links by integrating its prescribed differences. -/
def reconstruct (t : Tree w h N) (P : Face w h → ZMod N) : Links w h N :=
  (t.1, fun x j => t.2 j + ∑ i ∈ before x,
    (P (i, j) + (t.1 i j.succ - t.1 i j.castSucc)))

/-- Full link coordinates split into arbitrary tree data and arbitrary face holonomies. -/
def axialEquiv (w h N : ℕ) : Links w h N ≃ Tree w h N × (Face w h → ZMod N) where
  toFun L := ((L.1, L.2 0), plaquette L)
  invFun z := reconstruct z.1 z.2
  left_inv L := by
    refine Prod.ext rfl ?_
    funext x j
    simp only [reconstruct, plaquette, sub_add_cancel]
    rw [telescope_before (fun i => L.2 i j) x]
    abel
  right_inv := by
    rintro ⟨t, P⟩
    refine Prod.ext (Prod.ext rfl ?_) ?_
    · funext j
      simp [reconstruct, before_zero]
    · funext p
      rcases p with ⟨i, j⟩
      simp only [plaquette, reconstruct, before_succ, sum_insert (not_before i)]
      abel

/-- Every assignment of plaquettes occurs. The proof chooses zero tree links. -/
theorem plaquette_surjective (w h N : ℕ) :
    Function.Surjective (plaquette (w := w) (h := h) (N := N)) := by
  intro P
  exact ⟨(axialEquiv w h N).symm (0, P),
    congrArg Prod.snd ((axialEquiv w h N).apply_symm_apply (0, P))⟩

/-- Plaquettes classify gauge orbits. Integrate the link differences up the left edge
and then along each row to match the tree links. The axial bijection fixes the rest. -/
theorem plaquette_eq_iff_gauge (L K : Links w h N) :
    plaquette L = plaquette K ↔ ∃ u, gauge u L = K := by
  constructor
  · intro hp
    let u := fun (x : Fin (w + 1)) (y : Fin (h + 1)) =>
      (∑ j ∈ before y, (K.2 0 j - L.2 0 j)) + ∑ i ∈ before x, (K.1 i y - L.1 i y)
    refine ⟨u, (axialEquiv w h N).injective ?_⟩
    change (((gauge u L).1, (gauge u L).2 0), plaquette (gauge u L)) =
      ((K.1, K.2 0), plaquette K)
    refine Prod.ext (Prod.ext ?_ ?_) ((plaquette_gauge u L).trans hp)
    · funext i y
      simp only [gauge, u, before_succ, sum_insert (not_before i)]
      abel
    · funext j
      simp only [gauge, u, before_zero, sum_empty, before_succ, sum_insert (not_before j)]
      abel
  · rintro ⟨u, rfl⟩
    exact (plaquette_gauge u L).symm

variable [NeZero N]

/-- Character of charge `r`, with the standard generator sent to `exp(2πir/N)`. -/
def character (r : ZMod N) : AddChar (ZMod N) ℂ := ZMod.stdAddChar.mulShift r

/-- The charge-`r` Wilson loop as a function of the original links. -/
def wilson (x : Segment w) (y : Segment h) (r : ZMod N) (L : Links w h N) : ℂ :=
  character r (boundary x y L)

theorem wilson_gauge (x : Segment w) (y : Segment h) (r : ZMod N)
    (u : Fin (w + 1) → Fin (h + 1) → ZMod N) (L : Links w h N) :
    wilson x y r (gauge u L) = wilson x y r L := by
  simp only [wilson, boundary_eq_sum, plaquette_gauge]

/-- The single-face factor of the Wilson action at real inverse coupling β. -/
def boltzmann (β : ℝ) (g : ZMod N) : ℝ := Real.exp (β * (character 1 g).re)

/-- The unnormalized weight on all links. -/
def weight (β : ℝ) (L : Links w h N) : ℝ := ∏ p, boltzmann β (plaquette L p)

/-- The real partition sum over links is strictly positive, even for an empty face set. -/
theorem link_partition_pos (w h N : ℕ) [NeZero N] (β : ℝ) :
    0 < ∑ L : Links w h N, weight β L :=
  sum_pos (fun _ _ => prod_pos fun _ _ => Real.exp_pos _) univ_nonempty

/-- Finite-volume Gibbs expectation with free boundary. -/
def gibbs (β : ℝ) (F : Links w h N → ℂ) : ℂ :=
  (∑ L, (weight β L : ℂ) * F L) / (∑ L : Links w h N, (weight β L : ℂ))

/-- One-plaquette partition function. -/
def partition (N : ℕ) [NeZero N] (β : ℝ) : ℝ := ∑ g : ZMod N, boltzmann β g

theorem partition_pos (N : ℕ) [NeZero N] (β : ℝ) : 0 < partition N β :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

/-- Normalized character coefficient of the one-plaquette weight. -/
def coefficient (β : ℝ) (r : ZMod N) : ℂ :=
  (∑ g, (boltzmann β g : ℂ) * character r g) / (partition N β : ℂ)

private theorem link_sum (f : Face w h → ZMod N → ℂ) :
    (∑ L : Links w h N, ∏ p, f p (plaquette L p)) =
      (Fintype.card (Tree w h N) : ℂ) * ∏ p, ∑ g, f p g := by
  calc
    _ = ∑ z : Tree w h N × (Face w h → ZMod N), ∏ p, f p (z.2 p) :=
      Fintype.sum_equiv (axialEquiv w h N) _ _ (fun _ => rfl)
    _ = _ := by
      simp only [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul, Fintype.prod_sum]

/-- Plaquette independence under the full link sum, for arbitrary single-face observables. -/
theorem gibbs_product (β : ℝ) (F : Face w h → ZMod N → ℂ) :
    gibbs β (fun L : Links w h N => ∏ p, F p (plaquette L p)) =
      ∏ p, (∑ g, (boltzmann β g : ℂ) * F p g) / (partition N β : ℂ) := by
  have htree : (Fintype.card (Tree w h N) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold gibbs weight
  simp only [Complex.ofReal_prod, ← prod_mul_distrib]
  rw [link_sum (fun p g => (boltzmann β g : ℂ) * F p g),
    link_sum (fun (_ : Face w h) (g : ZMod N) => (boltzmann β g : ℂ)),
    mul_div_mul_left _ _ htree, ← prod_div_distrib]
  simp only [partition, Complex.ofReal_sum]

private theorem character_sum (r : ZMod N) (s : Finset (Face w h)) (P : Face w h → ZMod N) :
    character r (∑ p ∈ s, P p) = ∏ p ∈ s, character r (P p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [sum_insert hp, prod_insert hp, AddChar.map_add_eq_mul, ih]

/-- Exact finite-volume area law, including degenerate rectangles of zero area. -/
theorem area_law (x : Segment w) (y : Segment h) (β : ℝ) (r : ZMod N) :
    gibbs β (wilson x y r) =
      coefficient β r ^ ((x.hi.val - x.lo.val) * (y.hi.val - y.lo.val)) := by
  let s := x.cells ×ˢ y.cells
  let F := fun (p : Face w h) (g : ZMod N) => if p ∈ s then character r g else 1
  have hw : wilson x y r = fun L => ∏ p, F p (plaquette L p) := by
    funext L
    rw [wilson, boundary_eq_sum, character_sum]
    exact (prod_ite_mem_eq s (fun p => character r (plaquette L p))).symm
  have hc (p : Face w h) :
      (∑ g, (boltzmann β g : ℂ) * F p g) / (partition N β : ℂ) =
        if p ∈ s then coefficient β r else 1 := by
    by_cases hp : p ∈ s
    · simp only [F, hp, ite_true, coefficient]
    · have hz : (partition N β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (partition_pos N β).ne'
      simp only [F, hp, ite_false, mul_one]
      rw [← Complex.ofReal_sum]
      exact div_self hz
  rw [hw, gibbs_product]
  simp only [hc, prod_ite_mem_eq, prod_const, s, card_product, Segment.card_cells]

private theorem character_cancel {r : ZMod N} (hr : r ≠ 0) :
    ∑ g, character r g = 0 :=
  AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N hr)

/-- At β = 0 the uniform plaquette average cancels exactly for nonzero charge. -/
theorem coefficient_zero {r : ZMod N} (hr : r ≠ 0) : coefficient 0 r = 0 := by
  simp [coefficient, boltzmann, character_cancel hr]

/-- For every finite β and nonzero charge, the coefficient is strictly inside the
unit disk. Nonzero charge already rules out the one-element cyclic group. -/
theorem coefficient_bound (β : ℝ) {r : ZMod N} (hr : r ≠ 0) :
    0 ≤ ‖coefficient β r‖ ∧ ‖coefficient β r‖ < 1 := by
  refine ⟨norm_nonneg _, ?_⟩
  obtain ⟨a, _, ha⟩ := exists_min_image univ (boltzmann (N := N) β) univ_nonempty
  have hpos : 0 < boltzmann β a := Real.exp_pos _
  -- Subtracting the smallest weight leaves the numerator unchanged by orthogonality.
  have hsub : (∑ g, (boltzmann β g : ℂ) * character r g) =
      ∑ g, ((boltzmann β g - boltzmann β a : ℝ) : ℂ) * character r g := by
    simp only [Complex.ofReal_sub, sub_mul, sum_sub_distrib, ← mul_sum, character_cancel hr,
      mul_zero, sub_zero]
  rw [coefficient, norm_div, Complex.norm_of_nonneg (partition_pos N β).le,
    div_lt_one (partition_pos N β), hsub]
  refine (norm_sum_le _ _).trans_lt (sum_lt_sum_of_nonempty univ_nonempty ?_)
  intro g hg
  have hunit : ‖character r g‖ = 1 := Circle.norm_coe (ZMod.toCircle (r * g))
  rw [norm_mul, hunit, mul_one, Complex.norm_of_nonneg (sub_nonneg.mpr (ha g hg))]
  exact sub_lt_self _ hpos

/-- Logarithmic decay per unit area, with infinite tension for a vanishing coefficient. -/
def stringTension (β : ℝ) (r : ZMod N) : WithTop ℝ :=
  if coefficient β r = 0 then ⊤ else ↑(-Real.log ‖coefficient β r‖)

/-- Every nonzero charge has a positive decay rate at every finite real β. -/
theorem stringTension_pos (β : ℝ) {r : ZMod N} (hr : r ≠ 0) : 0 < stringTension β r := by
  unfold stringTension
  split
  · exact WithTop.top_pos
  · rename_i hc
    exact WithTop.coe_pos.mpr (neg_pos.mpr
      (Real.log_neg (norm_pos_iff.mpr hc) (coefficient_bound β hr).2))

/-- At β = 0, exact cancellation gives infinite tension for every nonzero charge. -/
theorem stringTension_zero {r : ZMod N} (hr : r ≠ 0) : stringTension 0 r = ⊤ := by
  simp [stringTension, coefficient_zero hr]

private theorem character_neg (r g : ZMod N) : character r (-g) = conj (character r g) := by
  simp only [character, AddChar.mulShift_apply, AddChar.map_neg_eq_inv,
    ZMod.stdAddChar_apply, ← Circle.coe_inv, Circle.coe_inv_eq_conj]

/-- Reflection of a face conjugates its character and preserves the action. -/
theorem coefficient_real (β : ℝ) (r : ZMod N) :
    ((coefficient β r).re : ℂ) = coefficient β r := by
  apply Complex.conj_eq_iff_re.mp
  rw [coefficient, map_div₀, Complex.conj_ofReal, map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun g => ?_
  simp only [Equiv.neg_apply, map_mul, Complex.conj_ofReal, boltzmann, character_neg,
    Complex.conj_re]

-- The Fourier coefficient of the nth power of the fundamental cosine.
private def moment (n : ℕ) (r : ZMod N) : ℝ :=
  ∑ g : ZMod N, (character 1 g).re ^ n * (character r g).re

private theorem moment_zero (r : ZMod N) :
    moment 0 r = if r = 0 then (N : ℝ) else 0 := by
  simp only [moment, pow_zero, one_mul, ← Complex.re_sum]
  by_cases hr : r = 0
  · simp [hr, character, ZMod.card]
  · simp [hr, character_cancel hr]

private theorem moment_succ (n : ℕ) (r : ZMod N) :
    moment (n + 1) r = (moment n (r - 1) + moment n (r + 1)) / 2 := by
  unfold moment
  rw [← sum_add_distrib, sum_div]
  refine sum_congr rfl fun g _ => ?_
  have h₁ : character (r - 1) g = character r g * conj (character 1 g) := by
    rw [← character_neg]
    simp only [character, AddChar.mulShift_apply, sub_eq_add_neg, add_mul, neg_mul, mul_neg,
      AddChar.map_add_eq_mul]
  have h₂ : character (r + 1) g = character r g * character 1 g := by
    simp only [character, AddChar.mulShift_apply, add_mul, AddChar.map_add_eq_mul]
  rw [h₁, h₂, Complex.mul_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, pow_succ]
  ring

private theorem moment_nonneg (n : ℕ) (r : ZMod N) : 0 ≤ moment n r := by
  induction n generalizing r with
  | zero => rw [moment_zero]; split <;> simp
  | succ n ih =>
    rw [moment_succ]
    exact div_nonneg (add_nonneg (ih _) (ih _)) zero_le_two

private theorem moment_diagonal_pos (n : ℕ) : 0 < moment n (n : ZMod N) := by
  induction n with
  | zero =>
    rw [moment_zero, Nat.cast_zero, ite_eq_left rfl]
    exact Nat.cast_pos.mpr (NeZero.pos N)
  | succ n ih =>
    rw [moment_succ, Nat.cast_succ, add_sub_cancel_right]
    exact div_pos (add_pos_of_pos_of_nonneg ih (moment_nonneg _ _)) zero_lt_two

/-- For β > 0 every character coefficient is positive. In the exponential expansion
all cosine moments are nonnegative, and the term of degree `r.val` is positive. -/
theorem coefficient_re_pos {β : ℝ} (hβ : 0 < β) (r : ZMod N) :
    0 < (coefficient β r).re := by
  rw [coefficient, Complex.div_ofReal_re, Complex.re_sum]
  apply div_pos _ (partition_pos N β)
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hseries : HasSum (fun n : ℕ => β ^ n / (n.factorial : ℝ) * moment n r)
      (∑ g, boltzmann β g * (character r g).re) := by
    have hg (g : ZMod N) : HasSum
        (fun n : ℕ => (β * (character 1 g).re) ^ n / (n.factorial : ℝ) * (character r g).re)
        (boltzmann β g * (character r g).re) := by
      rw [boltzmann, Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp (β * (character 1 g).re)).mul_right
        (character r g).re
    have hs := hasSum_sum (s := (univ : Finset (ZMod N))) (fun g _ => hg g)
    refine hs.congr_fun fun n => ?_
    rw [moment, mul_sum]
    refine sum_congr rfl fun g _ => ?_
    rw [mul_pow]
    ring
  have hfactor (n : ℕ) : 0 < β ^ n / (n.factorial : ℝ) :=
    div_pos (pow_pos hβ n) (Nat.cast_pos.mpr (Nat.factorial_pos n))
  refine lt_of_lt_of_le ?_ (le_hasSum hseries r.val fun n _ =>
    mul_nonneg (hfactor n).le (moment_nonneg n r))
  refine mul_pos (hfactor _) ?_
  simpa only [ZMod.natCast_zmod_val] using moment_diagonal_pos (N := N) r.val

/-- At positive β the usual real string tension is finite and strictly positive
for every nontrivial charge. -/
theorem stringTension_of_pos {β : ℝ} (hβ : 0 < β) {r : ZMod N} (hr : r ≠ 0) :
    stringTension β r = ↑(-Real.log (coefficient β r).re) ∧
      0 < -Real.log (coefficient β r).re := by
  have hp := coefficient_re_pos hβ r
  have hn : ‖coefficient β r‖ = (coefficient β r).re :=
    (congrArg norm (coefficient_real β r)).symm.trans (Complex.norm_of_nonneg hp.le)
  have hc : coefficient β r ≠ 0 := norm_pos_iff.mp (hn.symm ▸ hp)
  rw [stringTension, ite_eq_right hc, hn]
  exact ⟨rfl, neg_pos.mpr (Real.log_neg hp (hn ▸ (coefficient_bound β hr).2))⟩

#print axioms Segment.card_cells
#print axioms plaquette_gauge
#print axioms boundary_eq_sum
#print axioms axialEquiv
#print axioms plaquette_surjective
#print axioms plaquette_eq_iff_gauge
#print axioms wilson_gauge
#print axioms link_partition_pos
#print axioms partition_pos
#print axioms gibbs_product
#print axioms area_law
#print axioms coefficient_zero
#print axioms coefficient_bound
#print axioms coefficient_real
#print axioms coefficient_re_pos
#print axioms stringTension_pos
#print axioms stringTension_zero
#print axioms stringTension_of_pos

end

end Unification.LatticeGauge2D
