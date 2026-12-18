import Unification.HilbertHydrodynamics.HarmonicConserve

/-!
# Classifying real quadratic interactions on a fundamental and its harmonic

We require homogeneity under real scaling and vanishing third difference.
The latter is the polarization identity satisfied by a bilinear form
evaluated twice on the same argument. No coefficients are prescribed.
-/

noncomputable section
namespace HilbertSpine.Harmonic
open Complex
open scoped ComplexConjugate

abbrev PairSpace := ℂ × ℂ

def Quadratic (F : PairSpace → PairSpace) : Prop :=
  (∀ (s : ℝ) (a b : ℂ), F (s*a,s*b) = ((s:ℂ)^2 * (F (a,b)).1, (s:ℂ)^2 * (F (a,b)).2)) ∧
  ∀ x y z : PairSpace, F (x+y+z) + F x + F y + F z = F (x+y) + F (x+z) + F (y+z)

def Covariant (F : PairSpace → PairSpace) : Prop :=
  ∀ u : ℂ, ‖u‖ = 1 → ∀ a b : ℂ,
    F (u*a,u^2*b) = (u * (F (a,b)).1, u^2 * (F (a,b)).2)

theorem quadratic_of_bilinear (B : PairSpace →ₗ[ℝ] PairSpace →ₗ[ℝ] PairSpace) :
    Quadratic (fun v => B v v) := by
  constructor
  · intro s a b
    have e : ((s:ℂ)*a, (s:ℂ)*b) = s • ((a,b) : PairSpace) := by
      rw [Prod.smul_mk, Complex.real_smul, Complex.real_smul]
    simp only [e, map_smul, LinearMap.smul_apply]
    apply Prod.ext <;> simp [Complex.real_smul, pow_two, mul_assoc]
  · intro x y z
    simp only [map_add, LinearMap.add_apply]
    abel

theorem law_quadratic (g : ℂ) : Quadratic (law g) := by
  constructor
  · intro s a b
    apply Prod.ext <;> simp only [law, map_mul, Complex.conj_ofReal] <;> ring
  · intro x y z
    apply Prod.ext <;> simp only [law, Prod.fst_add, Prod.snd_add, map_add] <;> ring

variable {F : PairSpace → PairSpace}

theorem parity (h : Covariant F) (a b : ℂ) :
    F (-a,b) = (-(F (a,b)).1, (F (a,b)).2) := by
  simpa using h (-1) (by simp) a b

private theorem cancel_half {z : ℂ} (h : -z = z) : z = 0 := by
  linear_combination -h / 2

theorem vertical (q : Quadratic F) (h : Covariant F) (b : ℂ) : F (0,b) = 0 := by
  have v : F (0,-b) = F (0,b) := by simpa using q.1 (-1) 0 b
  have e := h I norm_I 0 b
  rw [mul_zero, I_sq, neg_one_mul, v] at e
  have s : (F (0,b)).2 = -(F (0,b)).2 := by simpa using congrArg Prod.snd e
  have f : (F (0,b)).1 = -(F (0,b)).1 := by simpa using congrArg Prod.fst (parity h 0 b)
  exact Prod.ext (cancel_half f.symm) (cancel_half s.symm)

theorem horizontal (q : Quadratic F) (h : Covariant F) (a : ℂ) :
    (F (a,0)).1 = 0 ∧ (F (a,0)).2 = (F (1,0)).2 * a^2 := by
  have v : F (-a,0) = F (a,0) := by simpa using q.1 (-1) a 0
  have l := parity h a 0
  rw [v] at l
  have f : (F (a,0)).1 = -(F (a,0)).1 := congrArg Prod.fst l
  refine ⟨cancel_half f.symm, ?_⟩
  by_cases ha : a = 0
  · simp [ha, vertical q h]
  have hn : (‖a‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)
  let u := a / (‖a‖ : ℂ)
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_div, norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr ha)]
  have back : (‖a‖ : ℂ) * u = a := mul_div_cancel₀ _ hn
  have sc := q.1 ‖a‖ u 0
  have rot := h u hu 1 0
  rw [mul_one, mul_zero] at rot
  rw [back, mul_zero, rot] at sc
  rw [sc]
  change (‖a‖ : ℂ)^2 * (u^2 * (F (1,0)).2) = _
  rw [← mul_assoc, ← mul_pow, back, mul_comm]

theorem components (q : Quadratic F) (h : Covariant F) (a b : ℂ) :
    (F (a,b)).2 = (F (1,0)).2 * a^2 ∧
    (F (a + I*a,b)).1 = (1-I) * (F (a,b)).1 := by
  have split (x y z w : ℂ) : ((x,y) : PairSpace) + (z,w) = (x+z,y+w) := rfl
  have p := q.2 (a,0) (-a,0) (0,b)
  have r := q.2 (a,0) (I*a,0) (0,b)
  have odd : F (a,-b) = (-(F (a,b)).1, (F (a,b)).2) := by
    have z : F (a,-b) = F (-a,b) := by simpa using q.1 (-1) (-a) b
    rw [z, parity h]
  have rot := h I norm_I a (-b)
  rw [I_sq, neg_one_mul, neg_neg, odd] at rot
  constructor
  · have e := congrArg Prod.snd p
    simp only [split, add_neg_cancel, add_zero, zero_add,
      vertical q h, Prod.snd_zero, parity h, (horizontal q h a).2] at e
    linear_combination -e / 2
  · have e := congrArg Prod.fst r
    simp only [split, add_zero, zero_add,
      vertical q h, Prod.fst_zero, (horizontal q h _).1, rot] at e
    linear_combination e

/-- Test energy tangency once at a, then at a+i*a to recover the other
quadrature. The sole free complex coefficient is the derivative of the
harmonic at unit fundamental amplitude and zero harmonic. -/
theorem classification (q : Quadratic F) (h : Covariant F) (t : Tangent F) :
    F = law (F (1,0)).2 := by
  funext v
  obtain ⟨a,b⟩ := v
  apply Prod.ext
  · by_cases ha : a = 0
    · simp [ha, vertical q h, law]
    have f := t a b
    have g := t (a + I*a) b
    rw [(components q h _ _).1] at f
    rw [(components q h _ _).1, (components q h a b).2] at g
    let X := conj a * (F (a,b)).1
    let Y := conj b * ((F (1,0)).2 * a^2)
    have e : ((-2*I)*X + (2*I)*Y).re = 0 := by
      convert g using 2
      dsimp [X,Y]
      rw [map_add, map_mul, Complex.conj_I]
      linear_combination (-(conj a * (F (a,b)).1) - conj b * ((F (1,0)).2 * a^2)) * Complex.I_sq
    have pull : X = -(conj Y) := by
      change (X+Y).re = 0 at f
      norm_num [Complex.mul_re, Complex.mul_im] at e
      rw [Complex.add_re] at f
      apply Complex.ext <;> simp only [Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
      · linarith
      · linarith
    apply mul_left_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr ha)
    change X = _
    rw [pull]
    simp only [Y, law, map_mul, map_pow, starRingEnd_self_apply]
    ring
  · exact (components q h a b).1

theorem classify_iff :
    Quadratic F ∧ Covariant F ∧ Tangent F ↔ ∃ g, F = law g := by
  constructor
  · rintro ⟨q,h,t⟩
    exact ⟨_, classification q h t⟩
  · rintro ⟨g,rfl⟩
    exact ⟨law_quadratic g, law_rotation g, law_tangent g⟩

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.quadratic_of_bilinear
#print axioms HilbertSpine.Harmonic.law_quadratic
#print axioms HilbertSpine.Harmonic.parity
#print axioms HilbertSpine.Harmonic.vertical
#print axioms HilbertSpine.Harmonic.horizontal
#print axioms HilbertSpine.Harmonic.components
#print axioms HilbertSpine.Harmonic.classification
#print axioms HilbertSpine.Harmonic.classify_iff
