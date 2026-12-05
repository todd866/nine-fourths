module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier phases and tangent-stretching participation

The scalar moments are normalized grid sums. Integer wave vectors are reduced
coordinatewise to the sampling grid, with a size bound to exclude aliasing of
pair sums. The matrix calculation uses Fourier entries with supplied real weights.
-/

@[expose] public section

namespace Unification.DeffPhase

open scoped BigOperators ComplexConjugate
open Complex

noncomputable section

variable {d : Type*} [Fintype d] {N : ℕ} [NeZero N]

/-- Grid character at frequency `k`, obtained by taking the dot product modulo `N`. -/
def gridChar (k : d → ZMod N) : AddChar (d → ZMod N) ℂ :=
  ZMod.stdAddChar.compAddMonoidHom
    { toFun := fun x => ∑ j, k j * x j
      map_zero' := by simp
      map_add' := by simp [mul_add, Finset.sum_add_distrib] }

private theorem gridChar_add (k l x : d → ZMod N) :
    gridChar (k + l) x = gridChar k x * gridChar l x := by
  simp [gridChar, add_mul, Finset.sum_add_distrib, AddChar.map_add_eq_mul]

private theorem gridChar_star (k x : d → ZMod N) :
    conj (gridChar k x) = gridChar (-k) x := by
  simp only [gridChar, AddChar.compAddMonoidHom_apply, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  rw [AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply, ← Circle.coe_inv, Circle.coe_inv_eq_conj]

section Orthogonality

variable [DecidableEq d]

/-- The mean of a grid character vanishes at every nonzero grid frequency. -/
theorem grid_orthogonality (k : d → ZMod N) :
    (∑ x, gridChar k x) / (Fintype.card (d → ZMod N) : ℂ) =
      if k = 0 then 1 else 0 := by
  classical
  have hcard : (Fintype.card (d → ZMod N) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hzero : gridChar k = 0 ↔ k = 0 := by
    constructor
    · intro h
      funext j
      have hj := congrArg (fun ψ : AddChar (d → ZMod N) ℂ =>
        ψ (Pi.single j (1 : ZMod N))) h
      simp only [gridChar, AddChar.compAddMonoidHom_apply, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk, AddChar.zero_apply] at hj
      rw [Finset.sum_eq_single j] at hj
      · rw [Pi.single_eq_same, mul_one] at hj
        exact ZMod.injective_stdAddChar (hj.trans (AddChar.map_zero_eq_one _).symm)
      · intro l _ hlj
        simp [Pi.single_eq_of_ne hlj]
      · simp
    · rintro rfl
      ext x
      simp [gridChar]
  rw [AddChar.sum_eq_ite, if_congr hzero rfl rfl]
  split_ifs
  · exact div_self hcard
  · exact zero_div _

end Orthogonality

/-- Fourier synthesis with one coefficient per label. -/
def field {ι : Type*} [Fintype ι] (k : ι → d → ZMod N) (a : ι → ℂ)
    (x : d → ZMod N) : ℂ :=
  ∑ i, a i * gridChar (k i) x

/-- A permutation pairing each mode with its negative makes the grid field real. -/
theorem field_conj_eq {ι : Type*} [Fintype ι] (k : ι → d → ZMod N) (a : ι → ℂ)
    (negMode : ι ≃ ι) (hk : ∀ i, k (negMode i) = -k i)
    (ha : ∀ i, a (negMode i) = conj (a i)) (x : d → ZMod N) :
    conj (field k a x) = field k a x := by
  simp only [field, map_sum, map_mul, gridChar_star]
  exact Fintype.sum_equiv negMode _ _ fun i => by rw [hk, ha]

private theorem field_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (k : ι → d → ZMod N) (l : κ → d → ZMod N) (a : ι → ℂ) (b : κ → ℂ)
    (x : d → ZMod N) :
    field k a x * field l b x =
      field (fun p : ι × κ => k p.1 + l p.2) (fun p => a p.1 * b p.2) x := by
  rw [field, field, field, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [gridChar_add]
  ring

variable [DecidableEq d]

private theorem grid_inner {ι κ : Type*} [Fintype ι] [Fintype κ]
    (k : ι → d → ZMod N) (l : κ → d → ZMod N) (a : ι → ℂ) (b : κ → ℂ) :
    (∑ x, field k a x * conj (field l b x)) / (Fintype.card (d → ZMod N) : ℂ) =
      ∑ i, ∑ j, if k i = l j then a i * conj (b j) else 0 := by
  classical
  have hconj (x : d → ZMod N) :
      conj (field l b x) = field (fun j => -l j) (fun j => conj (b j)) x := by
    simp only [field, map_sum, map_mul, gridChar_star]
  simp_rw [hconj, field_mul, field, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, mul_div_assoc, grid_orthogonality]
  simp [← sub_eq_add_neg, sub_eq_zero]

/-- Coordinatewise reduction of integer wave vectors to the sampling grid. -/
def gridMode (k : d → ℤ) : d → ZMod N := fun j => k j

omit [DecidableEq d] in
/-- Integer mode pairing gives a real field after sampling. -/
theorem integer_field_conj_eq {ι : Type*} [Fintype ι] (k : ι → d → ℤ) (a : ι → ℂ)
    (negMode : ι ≃ ι) (hk : ∀ i, k (negMode i) = -k i)
    (ha : ∀ i, a (negMode i) = conj (a i)) (x : d → ZMod N) :
    conj (field (gridMode ∘ k) a x) = field (gridMode ∘ k) a x := by
  refine field_conj_eq _ _ negMode (fun i => funext fun j => ?_) ha x
  simp [hk, gridMode]

omit [Fintype d] [DecidableEq d] in
private theorem gridMode_eq_of_bounds {a b : d → ℤ} {B : ℤ}
    (ha : ∀ j, -B ≤ a j ∧ a j ≤ B) (hb : ∀ j, -B ≤ b j ∧ b j ≤ B)
    (hN : 2 * B < (N : ℤ)) (h : gridMode (N := N) a = gridMode b) : a = b := by
  funext j
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub (a j) (b j) N).mp (congrFun h j)
  rcases hd with ⟨q, hq⟩
  have hpos : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hleft := ha j
  have hright := hb j
  rcases lt_trichotomy q 0 with hneg | rfl | hposq
  · have hq' : q ≤ -1 := by omega
    have hm := mul_le_mul_of_nonneg_left hq' hpos.le
    omega
  · simp at hq
    omega
  · have hq' : 1 ≤ q := by omega
    have hm := mul_le_mul_of_nonneg_left hq' hpos.le
    omega

/-- Parseval on the integer truncation. For a real field this is the mean of its square. -/
theorem scalar_parseval {ι : Type*} [Fintype ι] (k : ι → d → ℤ) (a : ι → ℂ)
    (hk : Function.Injective k) {B : ℤ} (hB : ∀ i j, -B ≤ k i j ∧ k i j ≤ B)
    (hN : 2 * B < (N : ℤ))
    (hreal : ∀ x, conj (field (N := N) (gridMode ∘ k) a x) = field (gridMode ∘ k) a x) :
    (∑ x, field (N := N) (gridMode ∘ k) a x ^ 2) / (Fintype.card (d → ZMod N) : ℂ) =
      ∑ i, (↑(‖a i‖ ^ 2) : ℂ) := by
  classical
  have hinj : Function.Injective (gridMode (N := N) ∘ k) :=
    fun {i j} h => hk (gridMode_eq_of_bounds (hB i) (hB j) hN h)
  have h := grid_inner (gridMode (N := N) ∘ k) (gridMode ∘ k) a a
  simpa only [hreal, ← pow_two, hinj.eq_iff, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Complex.mul_conj, Complex.normSq_eq_norm_sq] using h

/-- The fourth moment of a real field is the sum over exact integer quartets. -/
theorem scalar_quartets {ι : Type*} [Fintype ι] (k : ι → d → ℤ) (a : ι → ℂ)
    {B : ℤ} (hB : ∀ i j, -B ≤ k i j ∧ k i j ≤ B) (hN : 4 * B < (N : ℤ))
    (hreal : ∀ x, conj (field (N := N) (gridMode ∘ k) a x) = field (gridMode ∘ k) a x) :
    (∑ x, field (N := N) (gridMode ∘ k) a x ^ 4) / (Fintype.card (d → ZMod N) : ℂ) =
      ∑ p : ι × ι, ∑ q : ι × ι, if k p.1 + k p.2 = k q.1 + k q.2
        then a p.1 * a p.2 * conj (a q.1) * conj (a q.2) else 0 := by
  classical
  have h := grid_inner
    (fun p : ι × ι => gridMode (N := N) (k p.1) + gridMode (k p.2))
    (fun p : ι × ι => gridMode (N := N) (k p.1) + gridMode (k p.2))
    (fun p => a p.1 * a p.2) (fun p => a p.1 * a p.2)
  have hpow (z : ℂ) : z ^ 4 = (z * z) * (z * z) := by ring
  have hasum (u v : d → ℤ) :
      gridMode (N := N) (u + v) = gridMode u + gridMode v := by
    ext j
    exact Int.cast_add ..
  have heq (p q : ι × ι) :
      gridMode (N := N) (k p.1) + gridMode (k p.2) =
        gridMode (k q.1) + gridMode (k q.2) ↔ k p.1 + k p.2 = k q.1 + k q.2 := by
    rw [← hasum, ← hasum]
    refine ⟨gridMode_eq_of_bounds (B := 2 * B) ?_ ?_ (by omega), congrArg gridMode⟩
    all_goals
      intro j
      simp only [Pi.add_apply]
      first | have := hB p.1 j; have := hB p.2 j; omega
            | have := hB q.1 j; have := hB q.2 j; omega
  have hsq (x : d → ZMod N) :
      field (fun p : ι × ι => gridMode (k p.1) + gridMode (k p.2))
        (fun p => a p.1 * a p.2) x =
        field (gridMode ∘ k) a x * field (gridMode ∘ k) a x :=
    (field_mul (gridMode ∘ k) (gridMode ∘ k) a a x).symm
  simp_rw [hsq, map_mul, hreal, ← hpow, heq] at h
  simpa only [mul_assoc] using h

/-- A quartet product is a signed real prefactor times `exp (α * I)`, where `α`
is the signed angle sum. A positive prefactor gives argument `α` modulo `2 * π`,
a negative one adds `π`, and a zero prefactor gives a vanishing product. -/
theorem quartet_phase (r : Fin 4 → ℝ) (θ : Fin 4 → ℝ) :
    let a (i : Fin 4) := (r i : ℂ) * exp ((θ i : ℂ) * I)
    a 0 * a 1 * conj (a 2) * conj (a 3) =
      ((r 0 : ℂ) * r 1 * r 2 * r 3) *
        exp (((θ 0 : ℂ) + θ 1 - θ 2 - θ 3) * I) := by
  dsimp
  simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
  rw [show (((θ 0 : ℂ) + θ 1 - θ 2 - θ 3) * I) =
    (θ 0 : ℂ) * I + (θ 1 : ℂ) * I + (θ 2 : ℂ) * (-I) + (θ 3 : ℂ) * (-I) by ring]
  simp only [Complex.exp_add]
  ring

section Participation

variable {ι : Type*} [Fintype ι]

/-- The participation ratio of a finite spectrum, indexed for example by `Fin n`. -/
def participation (x : ι → ℝ) : ℝ := (∑ i, x i) ^ 2 / ∑ i, x i ^ 2

private theorem lower_gap [DecidableEq ι] (x : ι → ℝ) :
    (∑ i, x i) ^ 2 - (∑ i, x i ^ 2) =
      ∑ i, ∑ j, if i = j then 0 else x i * x j := by
  have h (i j : ι) : (if i = j then 0 else x i * x j) =
      x i * x j - (if i = j then x i ^ 2 else 0) := by
    split_ifs with hij
    · subst j
      ring
    · ring
  simp_rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, ← Finset.sum_mul, pow_two]

private theorem upper_gap (x : ι → ℝ) :
    2 * ((Fintype.card ι : ℝ) * (∑ i, x i ^ 2) - (∑ i, x i) ^ 2) =
      ∑ i, ∑ j, (x i - x j) ^ 2 := by
  have h (i j : ι) :
      (x i - x j) ^ 2 = x i ^ 2 + x j ^ 2 - (2 * x i) * x j := by ring
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← Finset.mul_sum]
  ring

/-- Bounds and both equality cases for a nonzero finite nonnegative spectrum. -/
theorem participation_bounds (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hnz : ∃ i, x i ≠ 0) :
    1 ≤ participation x ∧ participation x ≤ (Fintype.card ι : ℝ) ∧
      (participation x = (Fintype.card ι : ℝ) ↔ ∀ i j, x i = x j) ∧
      (participation x = 1 ↔ ∃! i, x i ≠ 0) := by
  classical
  have hden : 0 < ∑ i, x i ^ 2 := by
    obtain ⟨i, hi⟩ := hnz
    exact lt_of_lt_of_le (by positivity : 0 < x i ^ 2)
      (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))
  let offDiag (i j : ι) := if i = j then 0 else x i * x j
  have hoff (i j : ι) : 0 ≤ offDiag i j := by
    dsimp [offDiag]
    split_ifs <;> first | exact le_rfl | exact mul_nonneg (hx i) (hx j)
  have lower := lower_gap x
  change _ = ∑ i, ∑ j, offDiag i j at lower
  have upper := upper_gap x
  have hl : 0 ≤ ∑ i, ∑ j, offDiag i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hoff i j
  have hu : 0 ≤ ∑ i, ∑ j, (x i - x j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  refine ⟨(le_div_iff₀ hden).2 ?_, (div_le_iff₀ hden).2 ?_, ?_, ?_⟩
  · linarith
  · linarith
  · rw [participation, div_eq_iff hden.ne']
    constructor
    · intro h i j
      have hsum : ∑ i, ∑ j, (x i - x j) ^ 2 = 0 := by linarith
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (x i - x j))).mp hsum i
        (Finset.mem_univ i)
      have hj := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => sq_nonneg (x i - x j))).mp hi j (Finset.mem_univ j)
      exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hj)
    · intro h
      have hsum : ∑ i, ∑ j, (x i - x j) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        simp [h i j]
      linarith
  · rw [participation, div_eq_iff hden.ne']
    constructor
    · intro h
      have hsum : ∑ i, ∑ j, offDiag i j = 0 := by linarith
      obtain ⟨i, hi⟩ := hnz
      refine ⟨i, hi, fun j hj => ?_⟩
      have hs := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => Finset.sum_nonneg fun j _ => hoff i j)).mp hsum i (Finset.mem_univ i)
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hoff i j)).mp hs j
        (Finset.mem_univ j)
      by_contra hne
      exact (mul_ne_zero hi hj) (by simpa [offDiag, Ne.symm hne] using hterm)
    · rintro ⟨i, _, huniq⟩
      have hsum : ∑ j, ∑ k, offDiag j k = 0 := by
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
        by_cases hjk : j = k
        · simp [offDiag, hjk]
        by_cases hj : x j = 0
        · simp [offDiag, hj]
        by_cases hk : x k = 0
        · simp [offDiag, hk]
        exact (hjk ((huniq j hj).trans (huniq k hk).symm)).elim
      linarith

end Participation

section Example

/-- Integer frequencies of the fundamental and third harmonic. -/
def twoHarmonicMode (i : Fin 4) (_ : Fin 1) : ℤ := ![1, -1, 3, -3] i

private def exampleNeg : Fin 4 ≃ Fin 4 where
  toFun := ![1, 0, 3, 2]
  invFun := ![1, 0, 3, 2]
  left_inv := by decide
  right_inv := by decide

/-- Unit amplitude at the fundamental and a real coefficient `t` at the third harmonic. -/
def twoHarmonicCoeff (t : ℝ) (i : Fin 4) : ℂ :=
  ((if i.val < 2 then 1 else t : ℝ) : ℂ)

/-- The two harmonics sampled on a 13-point grid. -/
abbrev twoHarmonicField (t : ℝ) :=
  field (N := 13) (gridMode ∘ twoHarmonicMode) (twoHarmonicCoeff t)

private theorem example_real (t : ℝ) (x : Fin 1 → ZMod 13) :
    conj (twoHarmonicField t x) = twoHarmonicField t x := by
  apply integer_field_conj_eq _ _ exampleNeg
  · decide
  · intro i
    fin_cases i <;> norm_num [exampleNeg, twoHarmonicCoeff]

private theorem example_bounds (i : Fin 4) (j : Fin 1) :
    -3 ≤ twoHarmonicMode i j ∧ twoHarmonicMode i j ≤ 3 := by
  fin_cases i <;> norm_num [twoHarmonicMode]

private theorem example_second (t : ℝ) (ht : t = 1 ∨ t = -1) :
    (∑ x, twoHarmonicField t x ^ 2) / (Fintype.card (Fin 1 → ZMod 13) : ℂ) = 4 := by
  rw [scalar_parseval twoHarmonicMode _ (B := 3) ?_ example_bounds
    (by norm_num) (example_real t)]
  · rcases ht with rfl | rfl <;>
      norm_num [Fin.sum_univ_four, twoHarmonicCoeff]
  · intro i j h
    have hij := congrFun h (0 : Fin 1)
    fin_cases i <;> fin_cases j <;> simp_all [twoHarmonicMode]

private theorem example_fourth (t : ℝ) :
    (∑ x, twoHarmonicField t x ^ 4) / (Fintype.card (Fin 1 → ZMod 13) : ℂ) =
      6 + 8 * (t : ℂ) + 24 * (t : ℂ) ^ 2 + 6 * (t : ℂ) ^ 4 := by
  rw [scalar_quartets twoHarmonicMode _ (B := 3) example_bounds
    (by norm_num) (example_real t)]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_four]
  norm_num [twoHarmonicMode, twoHarmonicCoeff, Pi.add_def, funext_iff, Fin.forall_fin_one]
  ring

/-- Shifting the third harmonic by π preserves every amplitude and changes the
fourth moment from 44 to 28. Both fields have second moment 4 on the 13-point grid. -/
theorem two_harmonic_phase_change :
    (∀ i, ‖twoHarmonicCoeff 1 i‖ = ‖twoHarmonicCoeff (-1) i‖) ∧
    (∑ x, twoHarmonicField 1 x ^ 2) / (Fintype.card (Fin 1 → ZMod 13) : ℂ) = 4 ∧
    (∑ x, twoHarmonicField (-1) x ^ 2) / (Fintype.card (Fin 1 → ZMod 13) : ℂ) = 4 ∧
    (∑ x, twoHarmonicField 1 x ^ 4) / (Fintype.card (Fin 1 → ZMod 13) : ℂ) = 44 ∧
    (∑ x, twoHarmonicField (-1) x ^ 4) / (Fintype.card (Fin 1 → ZMod 13) : ℂ) = 28 := by
  refine ⟨?_, example_second 1 (Or.inl rfl), example_second (-1) (Or.inr rfl), ?_, ?_⟩
  · intro i
    by_cases hi : i.val < 2 <;> simp [twoHarmonicCoeff, hi]
  · rw [example_fourth]
    norm_num
  · rw [example_fourth]
    norm_num

end Example

section Matrix

variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G]

/-- A Fourier matrix with supplied real weights `c` and coefficients `a`
evaluated at probe wave-vector differences. -/
def strain (k : ι → G) (c : ι → ι → ℝ) (a : G → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => (c i j : ℂ) * a (k i - k j)

/-- The quadratic trace is a weighted sum of squared Fourier amplitudes. -/
theorem strain_trace_sq (k : ι → G) (c : ι → ι → ℝ) (a : G → ℂ)
    (hc : ∀ i j, c i j = c j i) (ha : ∀ p, a (-p) = conj (a p)) :
    Matrix.trace (strain k c a ^ 2) =
      ∑ i, ∑ j, (c i j : ℂ) ^ 2 * (↑(‖a (k i - k j)‖ ^ 2) : ℂ) := by
  rw [pow_two]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, strain, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← hc i j, ← neg_sub (k i) (k j), ha, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  ring

/-- The fourth trace is a sum of weighted quartet monomials along closed probe
loops. The first two forward differences sum to the last two backward differences. -/
theorem strain_trace_fourth (k : ι → G) (c : ι → ι → ℝ) (a : G → ℂ)
    (ha : ∀ p, a (-p) = conj (a p)) :
    Matrix.trace (strain k c a ^ 4) =
      ∑ i, ∑ j, ∑ l, ∑ m,
        ((c i j : ℂ) * c j l * c l m * c m i) *
          (a (k i - k j) * a (k j - k l) * conj (a (k m - k l)) * conj (a (k i - k m))) := by
  have hpow (S : Matrix ι ι ℂ) : S ^ 4 = S * (S * (S * S)) := by noncomm_ring
  simp only [hpow, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum,
    strain, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
  rw [← ha, ← ha, neg_sub, neg_sub]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem strain_quartet_balance (k : ι → G) (i j l m : ι) :
    (k i - k j) + (k j - k l) = (k m - k l) + (k i - k m) := by abel

end Matrix

#print axioms grid_orthogonality
#print axioms integer_field_conj_eq
#print axioms scalar_parseval
#print axioms scalar_quartets
#print axioms quartet_phase
#print axioms participation_bounds
#print axioms two_harmonic_phase_change
#print axioms strain_trace_sq
#print axioms strain_trace_fourth
#print axioms strain_quartet_balance

end

end Unification.DeffPhase
