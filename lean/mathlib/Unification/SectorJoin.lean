import Unification.Signalling.SelfOpaque
import Unification.StationaryWholeClock

/-!
# Dependence visible only in the full family

Conditioning independent sectors on the sum of their uniform r-bit readouts
preserves every proper marginal and reduces the joint entropy by r log 2.
The sectors can have different finite states and laws. For positive r the
proper marginals cannot determine the joint law. At width zero conditioning
leaves the product unchanged. If one sector implements
all readout translations by mass-preserving permutations, any permutation
of the sum lifts reversibly to the full state space.

## THESIS

Read three sectors as the spacetime, quantum and biological descriptions of
one substrate. If their coordination is of this top-order kind, each description
is complete on its own terms. Every pairwise bridge is exactly null and the
coordination appears only in the three taken together. A search for a low-order
bridge finds nothing because every proper marginal is a product. Whether the
physical sectors are joined in this way is not proved here.
-/

noncomputable section
namespace Unification.SectorJoin

open Landauer Signalling.SelfOpaque StationaryWholeClock
open scoped Classical

abbrev Word (r : ℕ) := Fin r → ZMod 2

section Products

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (p : ∀ i, ProbDist (A i))

/-- Independent product on an arbitrary finite index type, including a subset of sectors. -/
def product : ProbDist (∀ i, A i) where
  prob x := ∏ i, (p i).prob (x i)
  nonneg x := Finset.prod_nonneg fun i _ => (p i).nonneg (x i)
  sum_eq_one := by
    rw [← Fintype.prod_sum (fun i y => (p i).prob y)]
    simp [ProbDist.sum_eq_one]

/-- Sum over one coordinate first while holding the others fixed. -/
private theorem split_sum (i : ι) (f : (∀ j, A j) → ℝ) :
    ∑ x, (product p).prob x * f x =
      ∑ z : ∀ j : {j // j ≠ i}, A j,
        (product (fun j : {j // j ≠ i} => p j)).prob z *
          ∑ y, (p i).prob y * f ((Equiv.piSplitAt i A).symm (y, z)) := by
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type_right
    (fun w => (product (fun j : {j // j ≠ i} => p j)).prob w.2 *
      ((p i).prob w.1 * f ((Equiv.piSplitAt i A).symm w)))]
  refine Fintype.sum_equiv (Equiv.piSplitAt i A) _ _ fun x => ?_
  rw [Equiv.symm_apply_apply]
  change (∏ j, (p j).prob (x j)) * f x =
    (∏ j : {j // j ≠ i}, (p j).prob (x j)) * ((p i).prob (x i) * f x)
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
  ring

private theorem coord_sum (i : ι) (g : A i → ℝ) :
    ∑ x, (product p).prob x * g (x i) = ∑ y, (p i).prob y * g y := by
  rw [split_sum p i (fun x => g (x i))]
  simp only [Equiv.piSplitAt_symm_apply, dite_eq_left, ← Finset.sum_mul,
    ProbDist.sum_eq_one, one_mul]

private theorem push_sum {B C : Type*} [Fintype B] [Fintype C] [DecidableEq C]
    (q : ProbDist B) (f : B → C) (g : C → ℝ) :
    ∑ x, q.prob x * g (f x) = ∑ y, (push q f).prob y * g y := by
  simp only [push, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm (f := fun y x => if y = f x then q.prob x * g y else 0)]
  simp

private theorem coord_law (i : ι) :
    push (product p) (fun x => x i) = p i := by
  apply ProbDist.ext
  intro y
  simpa [push, mul_ite] using coord_sum p i (fun z => if y = z then 1 else 0)

/-- Total correlation uses the actual one-coordinate marginals. -/
def totalCorrelation (q : ProbDist (∀ i, A i)) : ℝ :=
  (∑ i, shannonEntropy (push q fun x => x i)) - shannonEntropy q

private theorem entropy_of_density (q : ProbDist (∀ i, A i)) (c : ℝ) (hc : c ≠ 0)
    (hm : ∀ i, push q (fun x => x i) = p i)
    (hd : ∀ x, q.prob x ≠ 0 → q.prob x = c * (product p).prob x) :
    shannonEntropy q = (∑ i, shannonEntropy (p i)) - Real.log c := by
  have term (x : ∀ i, A i) :
      q.prob x * Real.log (q.prob x) =
        q.prob x * Real.log c + ∑ i, q.prob x * Real.log ((p i).prob (x i)) := by
    by_cases h : q.prob x = 0
    · simp [h]
    have hp : (product p).prob x ≠ 0 := right_ne_zero_of_mul ((hd x h) ▸ h :
      c * (product p).prob x ≠ 0)
    have hn (i : ι) (_ : i ∈ Finset.univ) : (p i).prob (x i) ≠ 0 :=
      fun hz => hp (Finset.prod_eq_zero (Finset.mem_univ i) hz)
    rw [← Finset.mul_sum, ← mul_add, ← Real.log_prod hn]
    change _ = q.prob x * (Real.log c + Real.log ((product p).prob x))
    rw [← Real.log_mul hc hp, ← hd x h]
  rw [shannonEntropy_eq_neg_sum]
  simp_rw [term]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, q.sum_eq_one, one_mul, Finset.sum_comm]
  have each (i : ι) : ∑ x, q.prob x * Real.log ((p i).prob (x i)) =
      -shannonEntropy (p i) := by
    rw [push_sum q (fun x => x i) (fun y => Real.log ((p i).prob y)), hm,
      shannonEntropy_eq_neg_sum, neg_neg]
  simp_rw [each, Finset.sum_neg_distrib]
  ring

private theorem product_correlation : totalCorrelation (product p) = 0 := by
  unfold totalCorrelation
  simp_rw [coord_law]
  rw [entropy_of_density p (product p) 1 one_ne_zero (coord_law p) (by simp), Real.log_one]
  ring

end Products

variable {k r : ℕ} {Ω : Fin k → Type*} [∀ i, Fintype (Ω i)]
    (p : ∀ i, ProbDist (Ω i)) (ℓ : ∀ i, Ω i → Word r)

/-- The only constraint on each internal law. -/
def Fair : Prop := ∀ i, push (p i) (ℓ i) = ProbDist.uniform

def word (x : ∀ i, Ω i) : Word r := ∑ i, ℓ i (x i)

variable (hk : 2 ≤ k) (hf : Fair p ℓ)

private theorem fair_mass (h : Fair p ℓ) (i : Fin k) (a : Word r) :
    (∑ y, if a = ℓ i y then (p i).prob y else 0) = ((2 : ℝ) ^ r)⁻¹ := by
  change (push (p i) (ℓ i)).prob a = _
  rw [h i]
  simp [ProbDist.uniform, Word, ZMod.card]

/-- Fixing the sum costs the same fraction of mass for any observation
that ignores at least one coordinate. -/
private theorem slice_sum (h : Fair p ℓ) (a : Word r) (i : Fin k)
    (f : (∀ j, Ω j) → ℝ) (hi : ∀ x y, (∀ j, j ≠ i → x j = y j) → f x = f y) :
    (∑ x, (ProbDist.pi p).prob x * (if a = word ℓ x then f x else 0)) =
      ((2 : ℝ) ^ r)⁻¹ * ∑ x, (ProbDist.pi p).prob x * f x := by
  change (∑ x, (product p).prob x * (if a = word ℓ x then f x else 0)) =
    ((2 : ℝ) ^ r)⁻¹ * ∑ x, (product p).prob x * f x
  rw [split_sum p i, split_sum p i f, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  let X (y : Ω i) := (Equiv.piSplitAt i Ω).symm (y, z)
  let b := ∑ j : {j // j ≠ i}, ℓ j (z j)
  have hw (y : Ω i) : a = word ℓ (X y) ↔ a - b = ℓ i y := by
    unfold word
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i, sub_eq_iff_eq_add]
    have hz (j : {j // j ≠ i}) : X y j = z j := by simp [X, j.property]
    simp only [hz, show X y i = y by simp [X], b]
  obtain ⟨y₀⟩ := Fintype.card_pos_iff.mp (p i).card_pos
  have he (y : Ω i) : f (X y) = f (X y₀) := hi _ _ fun j hj => by simp [X, hj]
  have inner (y : Ω i) :
      (p i).prob y * (if a = word ℓ (X y) then f (X y) else 0) =
        (if a - b = ℓ i y then (p i).prob y else 0) * f (X y₀) := by
    simp only [hw, he, mul_ite, ite_mul, mul_zero, zero_mul]
  change _ * (∑ y, (p i).prob y * (if a = word ℓ (X y) then f (X y) else 0)) =
    _ * (_ * ∑ y, (p i).prob y * f (X y))
  simp_rw [inner, he, ← Finset.sum_mul, fair_mass p ℓ h, ProbDist.sum_eq_one]
  ring

include hk hf in
/-- Each target word has probability 2 to the power −r before conditioning. -/
theorem event_mass (a : Word r) :
    (push (ProbDist.pi p) (word ℓ)).prob a = ((2 : ℝ) ^ r)⁻¹ := by
  simpa [push, mul_ite, ProbDist.sum_eq_one] using
    slice_sum p ℓ hf a ⟨0, by omega⟩ (fun _ => 1) (by intros; rfl)

/-- The product law conditioned on one value of the sum. -/
def J (hk : 2 ≤ k) (hf : Fair p ℓ) (a : Word r) : ProbDist (∀ i, Ω i) where
  prob x := if a = word ℓ x then (2 : ℝ) ^ r * (ProbDist.pi p).prob x else 0
  nonneg x := by
    split
    · exact mul_nonneg (by positivity) ((ProbDist.pi p).nonneg x)
    · exact le_rfl
  sum_eq_one := by
    have h := event_mass p ℓ hk hf a
    change (∑ x, if a = word ℓ x then (ProbDist.pi p).prob x else 0) = _ at h
    rw [← mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ r ≠ 0), ← h, Finset.mul_sum]
    simp only [mul_ite, mul_zero]

/-- The sum under the conditioned law is the selected word with certainty. -/
theorem joint_word (a : Word r) :
    push (J p ℓ hk hf a) (word ℓ) = ProbDist.pointMass a := by
  apply ProbDist.ext
  intro b
  have term (x : ∀ i, Ω i) :
      (if b = word ℓ x then (J p ℓ hk hf a).prob x else 0) =
        if b = a then (J p ℓ hk hf a).prob x else 0 := by
    by_cases h : a = word ℓ x
    · rw [← h]
    · simp [J, h]
  simp only [push, term, ProbDist.pointMass]
  split <;> simp_all [ProbDist.sum_eq_one]

private theorem ignored_sum (a : Word r) (i : Fin k) (f : (∀ j, Ω j) → ℝ)
    (hi : ∀ x y, (∀ j, j ≠ i → x j = y j) → f x = f y) :
    ∑ x, (J p ℓ hk hf a).prob x * f x = ∑ x, (ProbDist.pi p).prob x * f x := by
  calc
    _ = (2 : ℝ) ^ r * ∑ x, (ProbDist.pi p).prob x *
        (if a = word ℓ x then f x else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [J, ite_mul, mul_ite, mul_zero, zero_mul, mul_assoc]
    _ = _ := by
      rw [slice_sum p ℓ hf a i f hi, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- Expectations agree for every real statistic of a proper subfamily. -/
theorem proper_expectation (a : Word r) (S : Finset (Fin k)) (hs : S ≠ Finset.univ)
    (f : (∀ i : S, Ω i) → ℝ) :
    ∑ x, (J p ℓ hk hf a).prob x * f (fun i => x i) =
      ∑ x, (ProbDist.pi p).prob x * f (fun i => x i) := by
  obtain ⟨i, hi⟩ : ∃ i, i ∉ S := by
    by_contra! h
    exact hs (Finset.eq_univ_of_forall h)
  apply ignored_sum p ℓ hk hf a i
  intro x y h
  exact congrArg f (funext fun j => h j (fun e => hi (e ▸ j.property)))

/-- All proper marginals of a law, with states indexed by the observed sectors. -/
def marginals (q : ProbDist (∀ i, Ω i)) (S : {S : Finset (Fin k) // S ≠ Finset.univ}) :
    ProbDist (∀ i : S.val, Ω i) :=
  push q (fun x i => x i)

private theorem product_marginal (S : Finset (Fin k)) :
    push (ProbDist.pi p) (fun x (i : S) => x i) = product (fun i : S => p i) := by
  let q := product (fun i : S => p i)
  let t := product (fun i : {j // j ∉ S} => p i)
  let e := Equiv.piEquivPiSubtypeProd (fun j => j ∈ S) Ω
  apply ProbDist.ext
  intro y
  calc
    _ = ∑ w, if y = w.1 then (q.prod t).prob w else 0 := by
      refine Fintype.sum_equiv e _ _ fun x => ?_
      have hx : (q.prod t).prob (e x) = (ProbDist.pi p).prob x := by
        have h := Fintype.prod_subtype_mul_prod_subtype (fun j => j ∈ S)
          (fun j => (p j).prob (x j))
        unfold q t product ProbDist.prod ProbDist.pi
        dsimp only [e, Equiv.piEquivPiSubtypeProd]
        convert h using 2
        congr 2
        apply Subsingleton.elim
      rw [hx]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type_right]
      simp [ProbDist.prod, ← Finset.mul_sum, t.sum_eq_one, q]

/-- Every proper subfamily has exactly its original product law. -/
theorem proper_marginal (a : Word r) (S : Finset (Fin k)) (hs : S ≠ Finset.univ) :
    marginals (J p ℓ hk hf a) ⟨S, hs⟩ = product (fun i : S => p i) := by
  refine Eq.trans ?_ (product_marginal p S)
  apply ProbDist.ext
  intro y
  simpa [marginals, push, mul_ite] using
    proper_expectation p ℓ hk hf a S hs (fun z => if y = z then 1 else 0)

/-- A single sector retains its prescribed internal law. -/
theorem single_marginal (a : Word r) (i : Fin k) :
    push (J p ℓ hk hf a) (fun x => x i) = p i := by
  let : Nontrivial (Fin k) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_fin]; omega)
  obtain ⟨j, hj⟩ := exists_ne i
  refine Eq.trans ?_ (coord_law p i)
  apply ProbDist.ext
  intro y
  have h := ignored_sum p ℓ hk hf a j (fun x => if y = x i then 1 else 0)
    (fun x z hx => by rw [hx i (Ne.symm hj)])
  simpa [push, mul_ite, ProbDist.pi, product] using h

/-- Any finite-valued internal statistic keeps its full law. -/
theorem internal_law (a : Word r) (i : Fin k) {B : Type*} [Fintype B] [DecidableEq B]
    (f : Ω i → B) :
    push (J p ℓ hk hf a) (fun x => f (x i)) = push (p i) f := by
  rw [← single_marginal p ℓ hk hf a i, ← push_comp]
  rfl

/-- For statistics with arbitrary output type, every output event keeps its probability. -/
theorem internal_event (a : Word r) (i : Fin k) {B : Type*} (f : Ω i → B) (E : Set B) :
    (∑ x, if f (x i) ∈ E then (J p ℓ hk hf a).prob x else 0) =
      ∑ y, if f y ∈ E then (p i).prob y else 0 := by
  have h := push_sum (J p ℓ hk hf a) (fun x => x i) (fun y => if f y ∈ E then 1 else 0)
  rw [single_marginal] at h
  simpa [mul_ite] using h

/-- Distinct sectors have a product law and zero mutual information for k ≥ 3. -/
theorem pair_independent (a : Word r) (h3 : 3 ≤ k) (i j : Fin k) (hij : i ≠ j) :
    let q := push (J p ℓ hk hf a) (fun x => (x i, x j))
    q = (p i).prod (p j) ∧ FeedbackBound.mutualInfo q = 0 := by
  dsimp only
  suffices he : push (J p ℓ hk hf a) (fun x => (x i, x j)) = (p i).prod (p j) by
    rw [he]
    exact ⟨rfl, FeedbackBound.mutualInfo_prod _ _⟩
  let S : Finset (Fin k) := {i, j}
  have hs : S ≠ Finset.univ := by
    intro e
    have hc : S.card ≤ 2 := Finset.card_le_two
    rw [e, Finset.card_univ, Fintype.card_fin] at hc
    omega
  apply ProbDist.ext
  rintro ⟨u, v⟩
  let g (x : ∀ t, Ω t) : ℝ := if (u, v) = (x i, x j) then 1 else 0
  have h := proper_expectation p ℓ hk hf a S hs (fun z =>
    if (u, v) = (z ⟨i, by simp [S]⟩, z ⟨j, by simp [S]⟩) then 1 else 0)
  change (∑ x, (J p ℓ hk hf a).prob x * g x) = ∑ x, (product p).prob x * g x at h
  rw [split_sum p i g] at h
  let t : {t // t ≠ i} := ⟨j, hij.symm⟩
  have inner (z : ∀ t : {t // t ≠ i}, Ω t) :
      ∑ y, (p i).prob y * g ((Equiv.piSplitAt i Ω).symm (y, z)) =
        if v = z t then (p i).prob u else 0 := by
    by_cases hv : v = z t
    · simp [g, Equiv.piSplitAt, hij.symm, show v = z ⟨j, hij.symm⟩ from hv, t, mul_ite]
    · simp [g, Equiv.piSplitAt, hij.symm, show v ≠ z ⟨j, hij.symm⟩ from hv, t]
  simp_rw [inner] at h
  rw [coord_sum (fun j : {j // j ≠ i} => p j) t (fun w => if v = w then (p i).prob u else 0)] at h
  simpa [push, g, mul_ite, t, ProbDist.prod, mul_comm] using h

/-- The entropy deficit relative to independent sectors is exactly r bits. -/
theorem joint_entropy (a : Word r) :
    shannonEntropy (J p ℓ hk hf a) = (∑ i, shannonEntropy (p i)) - r * Real.log 2 := by
  rw [← Real.log_pow]
  apply entropy_of_density p _ _ (by positivity) (single_marginal p ℓ hk hf a)
  intro x hx
  by_cases h : a = word ℓ x
  · simp only [J, h, ite_true]; rfl
  · exact (hx (by simp [J, h])).elim

/-- The full correlation is r log 2 and every proper correlation is zero. -/
theorem correlation (a : Word r) :
    totalCorrelation (J p ℓ hk hf a) = r * Real.log 2 ∧
    ∀ S, totalCorrelation (marginals (J p ℓ hk hf a) S) = 0 := by
  constructor
  · unfold totalCorrelation
    simp_rw [single_marginal, joint_entropy]
    ring
  · rintro ⟨S, hs⟩
    rw [proper_marginal]
    exact product_correlation _

/-- At width zero the only target imposes no constraint. -/
theorem zero_width (l : ∀ i, Ω i → Word 0) (h : Fair p l) (a : Word 0) :
    J p l hk h a = ProbDist.pi p := by
  apply ProbDist.ext
  intro x
  have he : a = word l x := funext fun i => Fin.elim0 i
  simp [J, he]

/-- Positive width forces genuine dependence of the whole family. -/
theorem dependent (hr : 0 < r) (a : Word r) : J p ℓ hk hf a ≠ ProbDist.pi p := by
  intro e
  have h := joint_entropy p ℓ hk hf a
  rw [e, shannonEntropy_pi] at h
  have hpos : 0 < (r : ℝ) * Real.log 2 := mul_pos (by positivity) (Real.log_pos (by norm_num))
  linarith

/-- Different targets give different laws, with identical proper marginals. -/
theorem indistinguishable {a b : Word r} (hab : a ≠ b) :
    J p ℓ hk hf a ≠ J p ℓ hk hf b ∧
    marginals (J p ℓ hk hf a) = marginals (J p ℓ hk hf b) := by
  constructor
  · intro e
    have h := joint_word p ℓ hk hf a
    rw [e, joint_word] at h
    have he := congrArg (fun q => q.prob a) h
    simp [ProbDist.pointMass, hab] at he
  · funext S
    exact (proper_marginal p ℓ hk hf a S.val S.property).trans
      (proper_marginal p ℓ hk hf b S.val S.property).symm

/-- No function of all proper marginals recovers even this family of laws. -/
theorem no_reconstruction (hr : 0 < r) :
    (∃ a b : Word r, a ≠ b ∧ J p ℓ hk hf a ≠ J p ℓ hk hf b ∧
      marginals (J p ℓ hk hf a) = marginals (J p ℓ hk hf b)) ∧
    ¬ ∃ F : (type_of% (marginals (ProbDist.pi p))) → ProbDist (∀ i, Ω i),
      ∀ a : Word r, F (marginals (J p ℓ hk hf a)) = J p ℓ hk hf a := by
  have h : (0 : Word r) ≠ 1 := fun e => zero_ne_one (congrFun e ⟨0, hr⟩ : (0 : ZMod 2) = 1)
  obtain ⟨hne, he⟩ := indistinguishable p ℓ hk hf h
  refine ⟨⟨0, 1, h, hne, he⟩, ?_⟩
  rintro ⟨F, hF⟩
  exact hne ((hF 0).symm.trans ((congrArg F he).trans (hF 1)))

/-- One sector can translate its readout by any word without changing atom masses.
Uniform readout mass alone need not give matching atoms in different fibres. -/
structure Shifts (i : Fin k) where
  move : Word r → Equiv.Perm (Ω i)
  mass : ∀ d y, (p i).prob (move d y) = (p i).prob y
  readout : ∀ d y, ℓ i (move d y) = d + ℓ i y

section Gate

variable {p ℓ} {i : Fin k} (T : Shifts p ℓ i) (P : Equiv.Perm (Word r))

/-- Undo the shift for the old word, then apply the shift for the new one. -/
def step (x : ∀ j, Ω j) : ∀ j, Ω j :=
  Function.update x i (T.move (P (word ℓ x)) ((T.move (word ℓ x)).symm (x i)))

/-- The change in the one selected sector realizes the requested change of the sum. -/
theorem word_step (x : ∀ j, Ω j) : word ℓ (step T P x) = P (word ℓ x) := by
  have h := T.readout (word ℓ x) ((T.move (word ℓ x)).symm (x i))
  rw [Equiv.apply_symm_apply] at h
  have hs : word ℓ (step T P x) = ℓ i (step T P x i) +
      ∑ j : {j // j ≠ i}, ℓ j (x j) := by
    rw [word, Fintype.sum_eq_add_sum_subtype_ne _ i]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by simp [step, j.property]
  have hx : word ℓ x = ℓ i (x i) + ∑ j : {j // j ≠ i}, ℓ j (x j) :=
    Fintype.sum_eq_add_sum_subtype_ne _ i
  rw [hs, step, Function.update_self, T.readout, ← sub_eq_iff_eq_add'.mpr hx,
    ← sub_eq_iff_eq_add'.mpr h]
  abel

private theorem undo_step (x : ∀ j, Ω j) : step T P.symm (step T P x) = x := by
  rw [step, word_step, Equiv.symm_apply_apply]
  simp [step]

/-- A single permutation acts on all target classes simultaneously. -/
def liftGate : Equiv.Perm (∀ j, Ω j) where
  toFun := step T P
  invFun := step T P.symm
  left_inv := undo_step T P
  right_inv := undo_step T P.symm

private theorem step_mass (x : ∀ j, Ω j) :
    (ProbDist.pi p).prob (step T P x) = (ProbDist.pi p).prob x := by
  simp only [ProbDist.pi]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst j
    have he := T.mass (word ℓ x) ((T.move (word ℓ x)).symm (x i))
    rw [Equiv.apply_symm_apply] at he
    simp only [step, Function.update_self, T.mass, ← he]
  · simp [step, h]

/-- The lift transports every conditioned law to the corresponding output law. -/
theorem gate_law (hk : 2 ≤ k) (hf : Fair p ℓ) (a : Word r) :
    permProbDist (liftGate T P) (J p ℓ hk hf a) = J p ℓ hk hf (P a) := by
  apply ProbDist.ext
  intro x
  change (J p ℓ hk hf a).prob (step T P.symm x) = _
  simp only [J, word_step, step_mass, Equiv.eq_symm_apply]

include T in
/-- The same state permutation works for every input, preserving entropy. -/
theorem reversible_gate (hk : 2 ≤ k) (hf : Fair p ℓ) :
    ∃ e : Equiv.Perm (∀ j, Ω j), (∀ x, word ℓ (e x) = P (word ℓ x)) ∧
      ∀ a, permProbDist e (J p ℓ hk hf a) = J p ℓ hk hf (P a) ∧
        shannonEntropy (J p ℓ hk hf (P a)) = shannonEntropy (J p ℓ hk hf a) := by
  refine ⟨liftGate T P, word_step T P, fun a => ⟨gate_law T P hk hf a, ?_⟩⟩
  rw [joint_entropy, joint_entropy]

end Gate

/-- A test on a proper subfamily has the same output law under any two
targets and under the unconditioned product. -/
theorem proper_test (a b : Word r) (S : Finset (Fin k)) (hs : S ≠ Finset.univ)
    {B : Type*} [Fintype B] [DecidableEq B] (f : (∀ i : S, Ω i) → B) :
    let test := fun x : ∀ j, Ω j => f (fun i => x i)
    push (J p ℓ hk hf a) test = push (J p ℓ hk hf b) test ∧
    push (J p ℓ hk hf a) test = push (ProbDist.pi p) test := by
  have he (c : Word r) : push (J p ℓ hk hf c) (fun x => f (fun i => x i)) =
      push (ProbDist.pi p) (fun x => f (fun i => x i)) := by
    apply ProbDist.ext
    intro y
    simpa [push, mul_ite] using
      proper_expectation p ℓ hk hf c S hs (fun z => if y = f z then 1 else 0)
  exact ⟨(he a).trans (he b).symm, he a⟩

/-- Conditioning, invisibility on proper subfamilies, the exact entropy cost,
failure of reconstruction at positive width, and reversible changes whenever
one sector supports mass-preserving readout shifts. -/
theorem sector_join :
    (∀ a, (push (ProbDist.pi p) (word ℓ)).prob a = ((2 : ℝ) ^ r)⁻¹ ∧
      push (J p ℓ hk hf a) (word ℓ) = ProbDist.pointMass a ∧
      (∀ i, push (J p ℓ hk hf a) (fun x => x i) = p i) ∧
      (type_of% (proper_marginal p ℓ hk hf a)) ∧
      (type_of% (proper_expectation p ℓ hk hf a)) ∧
      (type_of% (pair_independent p ℓ hk hf a)) ∧
      (type_of% (joint_entropy p ℓ hk hf a)) ∧
      (type_of% (correlation p ℓ hk hf a)) ∧
      (∀ i (B : Type*) [Fintype B] [DecidableEq B] (f : Ω i → B),
        push (J p ℓ hk hf a) (fun x => f (x i)) = push (p i) f) ∧
      (∀ i (B : Type*) (f : Ω i → B) (E : Set B),
        type_of% (internal_event p ℓ hk hf a i f E)) ∧
      (∀ b (S : Finset (Fin k)) hs (B : Type*) [Fintype B] [DecidableEq B]
          (f : (∀ i : S, Ω i) → B),
        type_of% (proper_test p ℓ hk hf a b S hs f))) ∧
    (∀ hr : 0 < r, (∀ a, J p ℓ hk hf a ≠ ProbDist.pi p) ∧
      (type_of% (no_reconstruction p ℓ hk hf hr))) ∧
    (∀ i (T : Shifts p ℓ i) (P : Equiv.Perm (Word r)),
      type_of% (reversible_gate T P hk hf)) := by
  exact ⟨fun a => ⟨event_mass p ℓ hk hf a, joint_word p ℓ hk hf a,
    single_marginal p ℓ hk hf a, proper_marginal p ℓ hk hf a, proper_expectation p ℓ hk hf a,
    pair_independent p ℓ hk hf a, joint_entropy p ℓ hk hf a, correlation p ℓ hk hf a,
    fun i _ _ _ f => internal_law p ℓ hk hf a i f,
    fun i _ f E => internal_event p ℓ hk hf a i f E,
    fun b S hs _ _ _ f => proper_test p ℓ hk hf a b S hs f⟩,
    fun hr => ⟨dependent p ℓ hk hf hr, no_reconstruction p ℓ hk hf hr⟩,
    fun _ T P => reversible_gate T P hk hf⟩

/-- Three sectors satisfy the whole result, with zero mutual information for each pair. -/
theorem three_sectors {A : Fin 3 → Type*} [∀ i, Fintype (A i)]
    (q : ∀ i, ProbDist (A i)) (l : ∀ i, A i → Word r) (h : Fair q l) :
    (type_of% (sector_join q l (by decide) h)) ∧
    ∀ a i j, i ≠ j → FeedbackBound.mutualInfo
      (push (J q l (by decide) h a) (fun x => (x i, x j))) = 0 :=
  ⟨sector_join q l (by decide) h, fun a i j hij =>
    (pair_independent q l (by decide) h a (by decide) i j hij).2⟩

end Unification.SectorJoin
end
