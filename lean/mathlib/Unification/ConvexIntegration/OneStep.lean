import Unification.ConvexIntegration.Beltrami
import Unification.ConvexIntegration.BeltramiAverage
import Unification.ConvexIntegration.GeometricLemma
import Unification.ConvexIntegration.InverseDivergence

/-!
# CI7: one convex-integration step

Blueprint item **CI7** of `turbulence-ninefourths/docs/CONVEX_INTEGRATION_BLUEPRINT.md`.

**Bridge.** De Lellis, C. and Székelyhidi, L. Jr. (2013), *Dissipative continuous Euler flows*,
Invent. Math. 193, 377–407, doi 10.1007/s00222-012-0429-9. Proposition 3.1 gives the
Beltrami-wave identity `div (W ⊗ W) = ∇ (|W|²/2)` and the formula for `⟨W ⊗ W⟩`.
For each row `f` of the oscillatory remainder, CI5 gives a symmetric matrix field `ℛ f`
with `div (ℛ f) = f + ∇ (Δ⁻¹ div f)` and a coefficient norm of order `1/λ`.
Isett, arXiv:1608.08301; Buckmaster–De Lellis–Székelyhidi–Vicol, arXiv:1701.08678;
Bruè–De Lellis, arXiv:2207.06301.

## What is proved

With the frozen coefficients `γ_j (R)` of CI3 and a nonzero integer frequency `N`, the field
`w = stepField R hN` is the CI1 field of the twelve waves `± N k_j`, `k_j = dir j`, with the unit
Beltrami polarisations `pol j`. On the torus `(ℝ/ℤ)³` (the convention of CI2 and CI5):

* `average_step`, `average_step_matrix`: for symmetric `R ∈ nbhd`, `⟨w_i w_j⟩ = R i j` exactly, by
  `beltrami_average_unit` (CI2) and `geometric_lemma` (CI3);
* `divergence_stepField_eq_zero`: `w` is divergence-free (CI1, through a scaling lemma);
* `remainder_pointwise`: for symmetric `R ∈ nbhd`, `w_i w_j − R i j` is the trigonometric sum
  of the coefficients of `remainder R N` over `freqSet N`. Its support is contained in the
  candidate set `posSet N` of nonzero sums `N (± k_a ± k_b)`;
* `remainder_freq_lower`: every candidate `ξ ∈ posSet N` has `|ξ| ≥ λ`, where
  `λ = |N| √2 = |N k_j|`;
* `inverseDivergence_remainder`: CI5's estimate, row by row: the `ℓ¹`-sum of the Frobenius
  norms of the coefficients of `ℛ` applied to each row of the remainder is at most
  `(2 ∑_j γ_j (R))² / (π |N| √2)`.

The instance `R = Id`: `γ_j (Id) = 1/2`, the constant is `(2 · 3)² = 36` per row and `108` in
total (`CStep_one`, `inverseDivergence_remainder_one_total`).

Non-resonance: the twelve wave vectors `± N k_j` are pairwise distinct (`nu_inj`, CI2's `hinj`)
and no two of the six directions cancel, but sums of two directions do coincide
(`dir_sum_coincidence`, `mixed_sign_coincidence`). Those coincidences are forced by the common
frequency `λ`; they are harmless because the estimate sums over all ordered pairs of waves.

## Conventions

CI1 writes the literal exponent `e^{i k·x}` on `(ℝ/2πℤ)³`; CI2 and CI5 use `e^{2π i n·x}` on
`(ℝ/ℤ)³`. At unit-torus coordinate `x`, the CI1 mode is evaluated at `2πx`
(`mode_eq_wave`, `pderiv_scale`). The average is CI2's integral over `Torus 3` for the
normalised Haar measure. CI5's `ℛ` acts on the three rows of the remainder individually.
-/

noncomputable section

open Matrix Finset MeasureTheory Classical
open scoped BigOperators ComplexConjugate Real

namespace Unification.ConvexIntegration.OneStep

open BeltramiAverage GeometricLemma InverseDivergence

/-! ### Conventions: `(ℝ/2πℤ)³` against `(ℝ/ℤ)³` -/

/-- The quotient map `ℝ³ → 𝕋³ = (ℝ/ℤ)³`, in the convention of CI2. -/
def toT (x : Fin 3 → ℝ) : Torus 3 := fun i => ((x i : ℝ) : AddCircle (1 : ℝ))

lemma ofReal_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ x ∈ s, ((f x : ℝ) : ℂ) = ((∑ x ∈ s, f x : ℝ) : ℂ) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
    push_cast
    ring

/-- Casting through `ℂ` or through `ℝ` is the same. -/
lemma int_cast_c (n : ℤ) : ((n : ℤ) : ℂ) = (((n : ℤ) : ℝ) : ℂ) := (Complex.ofReal_intCast n).symm

/-- CI2's wave on the torus is the exponential of CI1 and CI5, on the unit torus. -/
lemma wave_toT (n : Fin 3 → ℤ) (x : Fin 3 → ℝ) :
    wave n (toT x) = Complex.exp (2 * π * Complex.I * ((∑ i, (n i : ℝ) * x i : ℝ) : ℂ)) := by
  have hterm (i : Fin 3) : (2 * π * Complex.I * ((n i : ℤ) : ℂ) * ((x i : ℝ) : ℂ))
      = (((2 * π) * Complex.I) * (((n i : ℝ) * x i : ℝ) : ℂ)) := by
    push_cast
    ring
  show (∏ i, fourier (n i) (toT x i)) = _
  simp only [toT, fourier_coe_apply, Complex.ofReal_one, div_one]
  rw [← Complex.exp_sum]
  conv_rhs => rw [← ofReal_sum', Finset.mul_sum]
  rw [Finset.sum_congr rfl fun i _ => hterm i]

/-- **Scaling lemma.** CI1's plane wave, read on the unit torus, is CI2's wave. -/
lemma mode_eq_wave (k : Fin 3 → ℤ) (c : ℂ) (x : Fin 3 → ℝ) :
    ConvexIntegration.Beltrami.mode k c (fun i => 2 * π * x i) = c * wave k (toT x) := by
  rw [ConvexIntegration.Beltrami.mode, wave_toT]
  have h : ConvexIntegration.Beltrami.toR k ⬝ᵥ (fun i => 2 * π * x i)
      = 2 * π * ∑ i, (k i : ℝ) * x i := by
    simp only [dotProduct, ConvexIntegration.Beltrami.toR, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h]
  congr 1
  congr 1
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- **Scaling lemma.** Composition with `y ↦ c • y` multiplies CI1's partial derivative by
`c`. -/
lemma pderiv_scale {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin d → ℝ) → E} {f' : (Fin d → ℝ) →L[ℝ] E} {x : Fin d → ℝ} (c : ℝ) (i : Fin d)
    (h : HasFDerivAt f f' (c • x)) :
    ConvexIntegration.Beltrami.pderiv i (fun y => f (c • y)) x
      = c • ConvexIntegration.Beltrami.pderiv i f (c • x) := by
  have H : HasFDerivAt (fun y => f (c • y)) _ x :=
    h.comp x ((c • ContinuousLinearMap.id ℝ (Fin d → ℝ)).hasFDerivAt)
  rw [ConvexIntegration.Beltrami.pderiv_of_hasFDerivAt H i,
    ConvexIntegration.Beltrami.pderiv_of_hasFDerivAt h i]
  simp

/-- **Scaling lemma.** CI1's divergence of a rescaled `C¹` field. -/
lemma divergence_scale {d : ℕ} {F : (Fin d → ℝ) → (Fin d → ℝ)} {x : Fin d → ℝ} (c : ℝ)
    (hF : ContDiff ℝ 1 F) :
    ConvexIntegration.Beltrami.divergence (fun y => F (c • y)) x
      = c * ConvexIntegration.Beltrami.divergence F (c • x) := by
  unfold ConvexIntegration.Beltrami.divergence
  have hd : ∀ j, HasFDerivAt (fun y => F y j) (fderiv ℝ (fun y => F y j) (c • x)) (c • x) :=
    fun j => (differentiableAt_pi.1 (hF.differentiable one_ne_zero (c • x)) j).hasFDerivAt
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => pderiv_scale c i (hd i)

/-! ### Unit Beltrami polarisations for the six directions -/

lemma dot_def (u w : Fin 3 → ℝ) : u ⬝ᵥ w = ∑ i, u i * w i := rfl

lemma dot_defC (u w : Fin 3 → ℂ) : u ⬝ᵥ w = ∑ i, u i * w i := rfl

/-- Casting real vectors to complex ones commutes with the cross product. -/
lemma cross_cast (u w : Fin 3 → ℝ) : toC u ⨯₃ toC w = toC (u ⨯₃ w) := by
  funext l
  fin_cases l <;> simp [cross_apply, toC]

lemma cross_cast_smul (c : ℂ) (u w : Fin 3 → ℝ) : (toC u) ⨯₃ (c • toC w) = c • toC (u ⨯₃ w) := by
  funext l
  fin_cases l <;> simp [cross_apply, toC, Pi.smul_apply, smul_eq_mul]

lemma toC_smul (r : ℝ) (u : Fin 3 → ℝ) : toC (r • u) = (r : ℂ) • toC u := by
  funext l
  simp [toC]

lemma toC_neg (u : Fin 3 → ℝ) : toC (-u) = -toC u := by
  funext l
  simp [toC]

/-- The coordinate axis at the zero entry of the `j`-th direction. -/
def axis : Fin 6 → Fin 3 := ![2, 1, 0, 2, 1, 0]

/-- A unit vector orthogonal to the `j`-th direction. -/
def eVec (j : Fin 6) : Fin 3 → ℝ := Pi.single (axis j) 1

lemma dirR_dot_eVec (j : Fin 6) : dirR j ⬝ᵥ eVec j = 0 := by
  fin_cases j <;> simp [dirR, GeometricLemma.dir, eVec, axis]

lemma dirR_dot_self (j : Fin 6) : dirR j ⬝ᵥ dirR j = 2 := by
  rw [dot_def, show (∑ i, dirR j i * dirR j i) = ∑ i, dirR j i ^ 2 from
    Finset.sum_congr rfl fun i _ => (pow_two _).symm]
  exact GeometricLemma.sum_sq_dirR j

lemma eVec_dot_self (j : Fin 6) : eVec j ⬝ᵥ eVec j = 1 := by
  fin_cases j <;> simp [eVec, axis]

/-- The unit Beltrami polarisation of orthogonal real vectors `v, e` with `|v|² = 2` and `|e|² = 1`:
`B = ½ (v × e) − (i/√2) e`. -/
def belvec (v e : Fin 3 → ℝ) : Fin 3 → ℂ :=
  (1 / 2 : ℂ) • toC (v ⨯₃ e) - (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) / 2) • toC e

lemma cross_cross_self (v e : Fin 3 → ℝ) (hve : v ⬝ᵥ e = 0) (hvv : v ⬝ᵥ v = 2) :
    v ⨯₃ (v ⨯₃ e) = -(2 : ℝ) • e := by
  rw [cross_cross_eq_smul_sub_smul', hve, zero_smul, zero_sub, hvv]
  exact (neg_smul (2 : ℝ) e).symm

lemma belvec_apply (v e : Fin 3 → ℝ) (l : Fin 3) :
    belvec v e l = (((v ⨯₃ e) l / 2 : ℝ) : ℂ)
      - Complex.I * (((Real.sqrt 2 * e l / 2 : ℝ) : ℂ)) := by
  simp only [belvec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, toC]
  push_cast
  ring

/-- `B` is orthogonal to `v`. -/
lemma belvec_dot (v e : Fin 3 → ℝ) (hve : v ⬝ᵥ e = 0) : toC v ⬝ᵥ belvec v e = 0 := by
  have hterm : ∀ l, toC v l * belvec v e l
      = ((v l * ((v ⨯₃ e) l / 2 : ℝ) : ℂ)
        - Complex.I * ((v l * (Real.sqrt 2 * e l / 2) : ℝ) : ℂ)) := by
    intro l
    simp only [toC, belvec_apply v e l]
    push_cast
    ring
  have h1 : (∑ l, v l * ((v ⨯₃ e) l / 2)) = 0 := by
    have h' : (∑ l, v l * ((v ⨯₃ e) l / 2)) = (∑ l, v l * (v ⨯₃ e) l) / 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [h']
    have h : (∑ l, v l * (v ⨯₃ e) l) = v ⬝ᵥ (v ⨯₃ e) := (dot_def _ _).symm
    rw [h, dot_self_cross, zero_div]
  have h2 : (∑ l, v l * (Real.sqrt 2 * e l / 2)) = 0 := by
    rw [Finset.sum_congr rfl fun l _ =>
      show v l * (Real.sqrt 2 * e l / 2) = (Real.sqrt 2 / 2) * (v l * e l) from by ring,
      ← Finset.mul_sum]
    have h : (∑ l, v l * e l) = v ⬝ᵥ e := (dot_def _ _).symm
    rw [h, hve, mul_zero]
  rw [dot_defC, Finset.sum_congr rfl fun l _ => hterm l, Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun l _ => (Complex.ofReal_mul (v l) ((v ⨯₃ e) l / 2)).symm]
  rw [ofReal_sum', ← Finset.mul_sum, ofReal_sum', h1, h2]
  simp

/-- `B` is a Beltrami vector: `i (v × B) = √2 B`. -/
lemma belvec_beltrami (v e : Fin 3 → ℝ) (hve : v ⬝ᵥ e = 0) (hvv : v ⬝ᵥ v = 2) :
    Complex.I • (toC v ⨯₃ belvec v e) = ((Real.sqrt 2 : ℝ) : ℂ) • belvec v e := by
  have hρ : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← pow_two]
    exact_mod_cast Real.sq_sqrt (by norm_num)
  have hX := cross_cross_self v e hve hvv
  have half_neg_two : (1 / 2 : ℂ) • toC ((-(2 : ℝ)) • e) = -toC e := by
    rw [toC_smul, smul_smul]
    have h : ((1 / 2 : ℂ) * (((-(2 : ℝ)) : ℝ) : ℂ)) = -(1 : ℂ) := by
      push_cast
      ring
    rw [h, neg_one_smul]
  have key : toC v ⨯₃ belvec v e
      = -toC e - (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) / 2) • toC (v ⨯₃ e) := by
    unfold belvec
    rw [map_sub (crossProduct _), cross_cast_smul, cross_cast_smul, hX, half_neg_two]
  rw [key]
  rw [smul_sub, smul_neg, smul_smul]
  rw [show Complex.I * (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) / 2)
      = -(((Real.sqrt 2 : ℝ) : ℂ) / 2) from by
    linear_combination (((Real.sqrt 2 : ℝ) : ℂ) / 2) * Complex.I_sq]
  rw [belvec, smul_sub, smul_smul, smul_smul]
  rw [show ((Real.sqrt 2 : ℝ) : ℂ) * (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) / 2)
      = Complex.I * (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) / 2) from by ring, hρ]
  funext l
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
  ring

lemma re_mul_conj_sub (r t : ℝ) :
    (((r : ℝ) : ℂ) - Complex.I * ((t : ℝ) : ℂ))
        * (starRingEnd ℂ (((r : ℝ) : ℂ) - Complex.I * ((t : ℝ) : ℂ)))
      = ((r * r + t * t : ℝ) : ℂ) := by
  rw [map_sub (starRingEnd ℂ), map_mul (starRingEnd ℂ), Complex.conj_I, Complex.conj_ofReal,
    Complex.conj_ofReal]
  push_cast
  linear_combination (-(t ^ 2)) * Complex.I_sq

lemma cross_norm_sq (v e : Fin 3 → ℝ) (hve : v ⬝ᵥ e = 0) (hvv : v ⬝ᵥ v = 2)
    (hee : e ⬝ᵥ e = 1) : (v ⨯₃ e) ⬝ᵥ (v ⨯₃ e) = 2 := by
  have h := cross_dot_cross v e v e
  have hcomm : e ⬝ᵥ v = v ⬝ᵥ e := dotProduct_comm e v
  nlinarith [h]

/-- `B` is a unit vector. -/
lemma belvec_unit (v e : Fin 3 → ℝ) (hve : v ⬝ᵥ e = 0) (hvv : v ⬝ᵥ v = 2)
    (hee : e ⬝ᵥ e = 1) : ∑ l, (belvec v e l * conj (belvec v e l)).re = 1 := by
  have hρ : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : (∑ l, (v ⨯₃ e) l ^ 2) = 2 := by
    rw [Finset.sum_congr rfl fun l _ => pow_two ((v ⨯₃ e) l), ← dot_def]
    exact cross_norm_sq v e hve hvv hee
  have he : (∑ l, e l ^ 2) = 1 := by
    rw [Finset.sum_congr rfl fun l _ => pow_two (e l), ← dot_def]
    exact hee
  have h1 : (∑ l, ((v ⨯₃ e) l / 2) * ((v ⨯₃ e) l / 2)) = 1 / 2 := by
    rw [Finset.sum_congr rfl fun l _ =>
      show ((v ⨯₃ e) l / 2) * ((v ⨯₃ e) l / 2) = ((v ⨯₃ e) l / 2) ^ 2 from (pow_two _).symm]
    simp only [div_pow]
    rw [← Finset.sum_div, hc]
    norm_num
  have h2 : (∑ l, (Real.sqrt 2 * e l / 2) * (Real.sqrt 2 * e l / 2)) = 1 / 2 := by
    rw [Finset.sum_congr rfl fun l _ =>
      show (Real.sqrt 2 * e l / 2) * (Real.sqrt 2 * e l / 2) = (Real.sqrt 2 * e l / 2) ^ 2 from
        (pow_two _).symm]
    simp only [div_pow, mul_pow, hρ]
    rw [← Finset.sum_div, ← Finset.mul_sum, he]
    norm_num
  rw [Finset.sum_congr rfl fun l _ => by
    rw [belvec_apply v e l, re_mul_conj_sub, Complex.ofReal_re], Finset.sum_add_distrib, h1, h2]
  norm_num

/-- The unit Beltrami polarisation of the `j`-th direction. -/
def pol (j : Fin 6) : Fin 3 → ℂ := belvec (dirR j) (eVec j)

lemma pol_orth (j : Fin 6) : toC (dirR j) ⬝ᵥ pol j = 0 := belvec_dot _ _ (dirR_dot_eVec j)

lemma pol_beltrami (j : Fin 6) :
    Complex.I • (toC (dirR j) ⨯₃ pol j) = ((Real.sqrt 2 : ℝ) : ℂ) • pol j :=
  belvec_beltrami _ _ (dirR_dot_eVec j) (dirR_dot_self j)

lemma pol_unit (j : Fin 6) : ∑ l, (pol j l * conj (pol j l)).re = 1 :=
  belvec_unit _ _ (dirR_dot_eVec j) (dirR_dot_self j) (eVec_dot_self j)

/-! ### The direction tables (decided) -/

/-- **Non-resonance (i).** The six directions are pairwise distinct. -/
lemma dir_eq_iff (j j' : Fin 6) : (GeometricLemma.dir j = GeometricLemma.dir j') ↔ j = j' := by
  revert j j'
  decide

lemma dir_add_ne_zero (j j' : Fin 6) : GeometricLemma.dir j + GeometricLemma.dir j' ≠ 0 := by
  revert j j'
  decide

/-- Sums of two directions do coincide across pairs, even with both signs positive:
`k₀ + k₃ = k₁ + k₄ = (2,0,0)` (also `k₁ + k₅ = k₂ + k₄`, `mixed_sign_coincidence` below for
mixed signs). This is harmless: CI2's average needs only that the twelve
wave vectors are pairwise distinct (`nu_inj`), and the estimate of CI7 (3) sums over all
ordered pairs of waves. -/
lemma dir_sum_coincidence :
    GeometricLemma.dir 0 + GeometricLemma.dir 3 = GeometricLemma.dir 1 + GeometricLemma.dir 4 := by
  decide

lemma dir_sum_coincidence' :
    GeometricLemma.dir 1 + GeometricLemma.dir 5 = GeometricLemma.dir 2 + GeometricLemma.dir 4 := by
  decide

/-- A mixed-sign coincidence: `− k₂ − k₅ = k₃ − k₀ = (0,−2,0)`. -/
lemma mixed_sign_coincidence :
    -(GeometricLemma.dir 2) - GeometricLemma.dir 5
      = GeometricLemma.dir 3 - GeometricLemma.dir 0 := by
  decide

lemma dir_norm_sq_add (a b : Fin 6) (h : GeometricLemma.dir a + GeometricLemma.dir b ≠ 0) :
    2 ≤ ∑ i, (GeometricLemma.dir a i + GeometricLemma.dir b i) ^ 2 := by
  revert h a b
  decide

lemma dir_norm_sq_sub (a b : Fin 6) (h : GeometricLemma.dir a - GeometricLemma.dir b ≠ 0) :
    2 ≤ ∑ i, (GeometricLemma.dir a i - GeometricLemma.dir b i) ^ 2 := by
  revert h a b
  decide

/-! ### The step: data -/

/-- Index of the twelve waves: a direction and a sign (`0` for `+`, `1` for `−`). -/
abbrev Idx := Fin 6 × Fin 2

/-- The sign `+1` or `−1`. -/
def sign : Fin 2 → ℤ := ![1, -1]

/-- A sign index is `0` or `1`. -/
lemma fin2 (b : Fin 2) : b = 0 ∨ b = 1 := by omega

/-- `k ↦ −k`: flips the sign. -/
def flip : Idx ≃ Idx :=
  ⟨fun p => (p.1, ![1, 0] p.2), fun p => (p.1, ![1, 0] p.2), by
    intro p
    obtain ⟨j, b⟩ := p
    rcases fin2 b with rfl | rfl <;> simp, by
    intro p
    obtain ⟨j, b⟩ := p
    rcases fin2 b with rfl | rfl <;> simp⟩

/-- The wave vectors `ν (j, b) = ± N k_j`. -/
def nu (N : ℤ) (p : Idx) : Fin 3 → ℤ :=
  fun i => sign p.2 * (N * GeometricLemma.dir p.1 i)

/-- The unit polarisations, conjugate for the negative waves. -/
def polv (p : Idx) : Fin 3 → ℂ :=
  match p.2 with
  | 0 => pol p.1
  | 1 => fun i => starRingEnd ℂ (pol p.1 i)

/-- The frozen amplitudes `γ_j (R)`. -/
def ampv (R : Matrix (Fin 3) (Fin 3) ℝ) (p : Idx) : ℂ := ((gamma p.1 R : ℝ) : ℂ)

lemma nu_pos (N : ℤ) (j : Fin 6) : nu N (j, 0) = N • GeometricLemma.dir j := by
  funext i
  simp [nu, sign]

lemma nu_neg (N : ℤ) (j : Fin 6) : nu N (j, 1) = (-N) • GeometricLemma.dir j := by
  funext i
  simp [nu, sign]

lemma nu_flip (N : ℤ) (p : Idx) : nu N (flip p) = -(nu N p) := by
  obtain ⟨j, b⟩ := p
  rcases fin2 b with rfl | rfl <;> (ext i; simp [flip, nu, sign])

lemma dir_ne_zero (j : Fin 6) : GeometricLemma.dir j ≠ 0 := fun h => by
  refine GeometricLemma.dirR_ne_zero j (funext fun i => ?_)
  show ((GeometricLemma.dir j i : ℝ)) = _
  rw [Pi.zero_apply]
  exact_mod_cast congrFun h i

lemma smul_dir_eq_zero {N : ℤ} {j : Fin 6} (h : N • GeometricLemma.dir j = 0) : N = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, dirR j i ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact GeometricLemma.dirR_ne_zero j (funext hc)
  have hi' : N * GeometricLemma.dir j i = 0 := by
    simpa using congrFun h i
  exact (mul_eq_zero.mp hi').resolve_right fun hz => hi (by
    rw [GeometricLemma.dirR_apply]; exact_mod_cast hz)

lemma nu_tt_tt {N : ℤ} (hN : N ≠ 0) {j j' : Fin 6}
    (h : N • GeometricLemma.dir j = N • GeometricLemma.dir j') : j = j' := by
  have hd : GeometricLemma.dir j = GeometricLemma.dir j' := by
    funext i
    have hi := congrFun h i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    exact mul_left_cancel₀ hN hi
  exact (dir_eq_iff j j').mp hd

lemma nu_tt_ff {N : ℤ} (hN : N ≠ 0) {j j' : Fin 6}
    (h : N • GeometricLemma.dir j = (-N) • GeometricLemma.dir j') : False := by
  have hz : N • (GeometricLemma.dir j + GeometricLemma.dir j') = 0 := by
    rw [smul_add, h, neg_smul, neg_add_cancel]
  have h0 : GeometricLemma.dir j + GeometricLemma.dir j' = 0 := by
    funext i
    have hi := congrFun hz i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left hN
  exact absurd h0 (dir_add_ne_zero j j')

/-- **Non-resonance (i).** For `N ≠ 0` the twelve wave vectors `± N k_j` are pairwise
distinct: this is CI2's `hinj`. -/
lemma nu_inj {N : ℤ} (hN : N ≠ 0) : Function.Injective (nu N) := by
  rintro ⟨j, b⟩ ⟨j', b'⟩ h
  rcases fin2 b with rfl | rfl
  · rcases fin2 b' with rfl | rfl
    · rw [nu_pos, nu_pos] at h
      rw [nu_tt_tt hN h]
    · exact (nu_tt_ff hN (by rw [nu_pos, nu_neg] at h; exact h)).elim
  · rcases fin2 b' with rfl | rfl
    · exact (nu_tt_ff hN (by rw [nu_neg, nu_pos] at h; exact h.symm)).elim
    · rw [nu_neg, nu_neg] at h
      have h' : N • GeometricLemma.dir j = N • GeometricLemma.dir j' :=
        neg_inj.mp (by rw [← neg_smul, ← neg_smul]; exact h)
      rw [nu_tt_tt hN h']

lemma nu_ne_zero {N : ℤ} (hN : N ≠ 0) (p : Idx) : nu N p ≠ 0 := by
  obtain ⟨j, b⟩ := p
  rcases fin2 b with rfl | rfl
  · rw [nu_pos]
    intro h
    exact hN (smul_dir_eq_zero h)
  · rw [nu_neg]
    intro h
    rw [neg_smul] at h
    exact hN (smul_dir_eq_zero (neg_eq_zero.mp h))

/-- The squared length of `c k_j` is `c² |k_j|² = 2 c²`. -/
lemma sum_sq_smul_dir (c : ℤ) (j : Fin 6) :
    (∑ l, (((c • GeometricLemma.dir j) l : ℤ) : ℝ) ^ 2) = ((c : ℝ)) ^ 2 * 2 := by
  calc (∑ l, (((c • GeometricLemma.dir j) l : ℤ) : ℝ) ^ 2)
      = ∑ l, (((c : ℝ)) * ((GeometricLemma.dir j l : ℝ))) ^ 2 :=
        Finset.sum_congr rfl fun l _ => by simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_pow]
    _ = ((c : ℝ)) ^ 2 * (∑ l, ((GeometricLemma.dir j l : ℝ)) ^ 2) := by
        rw [Finset.sum_congr rfl fun l _ => mul_pow _ _ _, ← Finset.mul_sum]
    _ = ((c : ℝ)) ^ 2 * 2 := by
        rw [show (∑ l, ((GeometricLemma.dir j l : ℝ)) ^ 2) = ∑ l, dirR j l ^ 2 from rfl,
          GeometricLemma.sum_sq_dirR j]

/-- The squared length of every wave vector is `N² |k_j|² = 2 N²`: `λ = N √2`. -/
lemma nu_norm_sq (N : ℤ) (p : Idx) : ∑ l, ((nu N p l : ℝ)) ^ 2 = ((N : ℝ)) ^ 2 * 2 := by
  obtain ⟨j, b⟩ := p
  rcases fin2 b with rfl | rfl
  · rw [nu_pos]
    exact sum_sq_smul_dir N j
  · rw [nu_neg, sum_sq_smul_dir (-N) j, Int.cast_neg, neg_sq]

lemma polv_flip_fun (p : Idx) : polv (flip p) = fun i => starRingEnd ℂ (polv p i) := by
  obtain ⟨j, b⟩ := p
  rcases fin2 b with rfl | rfl <;> simp [polv, flip]

/-- The sum over the two signs. -/
lemma sum_fin_two {M : Type*} [AddCommMonoid M] (f : Fin 2 → M) : (∑ b : Fin 2, f b) = f 0 + f 1 := by
  rw [Fin.sum_univ_succ]
  simp

lemma polv_unit (p : Idx) : ∑ l, (polv p l * starRingEnd ℂ (polv p l)).re = 1 := by
  obtain ⟨j, b⟩ := p
  rcases fin2 b with rfl | rfl
  · exact pol_unit j
  · show (∑ l, ((fun i => starRingEnd ℂ (pol j i)) l
        * starRingEnd ℂ ((fun i => starRingEnd ℂ (pol j i)) l)).re) = 1
    rw [Finset.sum_congr rfl fun l _ => by
      simp only []
      rw [Complex.conj_conj, mul_comm]]
    exact pol_unit j

lemma ampv_conj (R : Matrix (Fin 3) (Fin 3) ℝ) (p : Idx) :
    starRingEnd ℂ (ampv R p) = ampv R p := by
  simp [ampv]

lemma ampv_norm (R : Matrix (Fin 3) (Fin 3) ℝ) (p : Idx) : ‖ampv R p‖ = gamma p.1 R := by
  simp [ampv, abs_of_nonneg (gamma_nonneg _ _)]

lemma toC1_eq_toC2 (k : Fin 3 → ℤ) (i : Fin 3) :
    ConvexIntegration.Beltrami.toC k i = toC (fun m => (k m : ℝ)) i := int_cast_c _

lemma toC2_eq_toC1 (k : Fin 3 → ℤ) :
    toC (fun m => (k m : ℝ)) = ConvexIntegration.Beltrami.toC k :=
  funext fun i => (toC1_eq_toC2 k i).symm

/-- The complex wave vector of the positive wave, as in CI2. -/
lemma toC1_smul (N : ℤ) (k : Fin 3 → ℤ) :
    ConvexIntegration.Beltrami.toC (N • k) = (N : ℂ) • ConvexIntegration.Beltrami.toC k := by
  funext i
  simp [ConvexIntegration.Beltrami.toC]

lemma cross_smul_left (α : ℂ) (u w : Fin 3 → ℂ) : (α • u) ⨯₃ w = α • (u ⨯₃ w) := by
  funext l
  fin_cases l <;> simp [cross_apply]

/-- `proj` does not depend on the scaling of the wave vector. -/
lemma proj_smul {k : Fin 3 → ℤ} (c : ℤ) (hc : c ≠ 0) (hk : k ≠ 0) (i a : Fin 3) :
    proj (c • k) i a = proj k i a := by
  have hkR : (∑ l, (k l : ℝ) ^ 2) ≠ 0 := by
    refine GeometricLemma.sq_sum_ne_zero (fun h => hk ?_)
    funext i
    have hi := congrFun h i
    rw [Pi.zero_apply] at hi
    exact_mod_cast hi
  have hc2 : ((c : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hc)
  have hS : (∑ l, ((c • k) l : ℝ) ^ 2) = ((c : ℝ)) ^ 2 * (∑ l, (k l : ℝ) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_pow]
  have hn : ((c • k) i : ℝ) * ((c • k) a : ℝ) = ((c : ℝ)) ^ 2 * ((k i : ℝ) * (k a : ℝ)) := by
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul]
    ring
  have hf : (((c : ℝ)) ^ 2 * ((k i : ℝ) * (k a : ℝ))) / (((c : ℝ)) ^ 2 * (∑ l, (k l : ℝ) ^ 2))
      = (k i : ℝ) * (k a : ℝ) / (∑ l, (k l : ℝ) ^ 2) :=
    (div_eq_div_iff (mul_ne_zero hc2 hkR) hkR).2 (by ring)
  simp only [proj, hn, hS, hf]

lemma proj_eq_pinv (j : Fin 6) (i a : Fin 3) :
    proj (GeometricLemma.dir j) i a = GeometricLemma.pinv (dirR j) i a := by
  simp only [proj, GeometricLemma.pinv_apply, GeometricLemma.sum_sq_dirR,
    show (∑ l, ((GeometricLemma.dir j l : ℝ)) ^ 2) = ∑ l, dirR j l ^ 2 from rfl]
  all_goals rfl

/-! ### The CI1 data of the step -/

/-- The polarisation of the wave of wave vector `k` (`0` off the frequency set). -/
def Bfun (N : ℤ) (k : Fin 3 → ℤ) : Fin 3 → ℂ :=
  ∑ p ∈ Finset.univ, if nu N p = k then polv p else 0

/-- The amplitude of the wave of wave vector `k` (`0` off the frequency set). -/
def afun (R : Matrix (Fin 3) (Fin 3) ℝ) (N : ℤ) (k : Fin 3 → ℤ) : ℂ :=
  ∑ p ∈ Finset.univ, if nu N p = k then ampv R p else 0

lemma Bfun_nu {N : ℤ} (hN : N ≠ 0) (q : Idx) : Bfun N (nu N q) = polv q := by
  unfold Bfun
  refine Eq.trans (Finset.sum_eq_single_of_mem q (Finset.mem_univ q)
    fun b _ hb => if_neg fun h => hb (nu_inj hN h)) ?_
  rw [if_pos rfl]

lemma afun_nu {N : ℤ} (hN : N ≠ 0) (R : Matrix (Fin 3) (Fin 3) ℝ) (q : Idx) :
    afun R N (nu N q) = ampv R q := by
  unfold afun
  refine Eq.trans (Finset.sum_eq_single_of_mem q (Finset.mem_univ q)
    fun b _ hb => if_neg fun h => hb (nu_inj hN h)) ?_
  rw [if_pos rfl]

/-- The common frequency magnitude of CI1's data, `λ₁ = N √2` (signed with `N`: it fixes the
sign in `i (ν × B) = λ₁ B`). The magnitude `lamN N = |N| √2` is used for the estimates. -/
lemma lam_ne_zero {N : ℤ} (hN : N ≠ 0) : ((N : ℝ)) * Real.sqrt 2 ≠ 0 := by positivity

/-- The positive wave of the `j`-th direction is a Beltrami wave: `i (ν × B) = λ B`. -/
lemma bel_tt_vec (N : ℤ) (j : Fin 6) :
    Complex.I • (ConvexIntegration.Beltrami.toC (nu N (j, 0)) ⨯₃ pol j)
      = (((N : ℝ) * Real.sqrt 2 : ℝ) : ℂ) • pol j := by
  have hsc : ((N : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) = (((N : ℝ) * Real.sqrt 2 : ℝ) : ℂ) := by
    rw [int_cast_c N, Complex.ofReal_mul]
  rw [nu_pos, toC1_smul, cross_smul_left, smul_smul,
    show ConvexIntegration.Beltrami.toC (GeometricLemma.dir j) = toC (dirR j) from
      funext fun i => toC1_eq_toC2 _ _,
    show (Complex.I * (N : ℂ)) • (toC (dirR j) ⨯₃ pol j)
      = (N : ℂ) • (Complex.I • (toC (dirR j) ⨯₃ pol j)) from by rw [smul_smul, mul_comm],
    pol_beltrami, smul_smul, hsc]

/-- Each of the twelve waves is a Beltrami wave: `i (ν × B) = λ B` with `λ = N √2`; the
negative wave is the conjugate wave (CI1). -/
lemma bel_all (N : ℤ) (p : Idx) :
    (fun i => Complex.I * (ConvexIntegration.Beltrami.toC (nu N p) ⨯₃ polv p) i)
      = fun i => (((N : ℝ) * Real.sqrt 2 : ℝ) : ℂ) * polv p i := by
  obtain ⟨j, b⟩ := p
  have ht : (fun i => Complex.I * (ConvexIntegration.Beltrami.toC (nu N (j, 0)) ⨯₃ pol j) i)
      = fun i => (((N : ℝ) * Real.sqrt 2 : ℝ) : ℂ) * pol j i := by
    funext i
    exact congrFun (bel_tt_vec N j) i
  rcases fin2 b with rfl | rfl
  · exact ht
  · have hf := ConvexIntegration.Beltrami.beltrami_conj (k := nu N (j, 0)) (B := pol j)
      (lam := (N : ℝ) * Real.sqrt 2) ht
    rw [show (j, 1) = flip (j, 0) from rfl, nu_flip, polv_flip_fun]
    exact hf

/-- **The data of the step (CI1).** The twelve Beltrami waves `γ_j (R) pol j e^{i (±N k_j)·x}`,
a wave and its conjugate for each of the six directions. -/
def stepModes (R : Matrix (Fin 3) (Fin 3) ℝ) {N : ℤ} (hN : N ≠ 0) :
    ConvexIntegration.Beltrami.BeltramiModes where
  K := Finset.univ.image (nu N)
  B := Bfun N
  a := afun R N
  hK_ne_zero := by
    intro k hk
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hk
    exact nu_ne_zero hN p
  hK_symm := by
    intro k hk
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hk
    rw [← nu_flip N p]
    exact Finset.mem_image.mpr ⟨flip p, Finset.mem_univ _, rfl⟩
  hB_div := by
    intro k hk
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hk
    rw [Bfun_nu hN p]
    exact ConvexIntegration.Beltrami.dotProduct_eq_zero_of_beltrami (lam_ne_zero hN) (bel_all N p)
  hB_conj := by
    intro k hk
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hk
    rw [Bfun_nu hN p, ← nu_flip N p, Bfun_nu hN (flip p)]
    exact polv_flip_fun p
  ha_conj := by
    intro k hk
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hk
    have h1 : afun R N (-(nu N p)) = ampv R (flip p) := by
      rw [← nu_flip N p]; exact afun_nu hN R (flip p)
    rw [h1, afun_nu hN R p]
    exact (ampv_conj R (flip p)).symm
  lam := (N : ℝ) * Real.sqrt 2
  hK_norm := by
    intro k hk
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hk
    rw [nu_norm_sq]
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  hB_beltrami := by
    intro k hk
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hk
    rw [Bfun_nu hN p]
    exact bel_all N p

/-- **The perturbation of one step**: a real field on `ℝ³`, periodic with every period in
`ℤ³` (the unit torus, CI2's convention). -/
def stepField (R : Matrix (Fin 3) (Fin 3) ℝ) {N : ℤ} (hN : N ≠ 0) : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
  fun x => ConvexIntegration.Beltrami.field (stepModes R hN).toFourierModes
    (fun i => 2 * π * x i)

/-- **Scaling lemma.** CI1's field read on the unit torus is CI2's trigonometric sum. -/
lemma stepField_cfield (R : Matrix (Fin 3) (Fin 3) ℝ) {N : ℤ} (hN : N ≠ 0) (x : Fin 3 → ℝ)
    (i : Fin 3) :
    ((stepField R hN x i : ℝ) : ℂ) = trigVec Finset.univ (ampv R) polv (nu N) (toT x) i := by
  rw [stepField, ConvexIntegration.Beltrami.ofReal_field]
  have hc : ConvexIntegration.Beltrami.cfield (stepModes R hN).toFourierModes
      (fun i => 2 * π * x i) i
      = ∑ p ∈ Finset.univ, (ampv R p * polv p i) * wave (nu N p) (toT x) := by
    rw [ConvexIntegration.Beltrami.cfield]
    simp only [stepModes]
    rw [Finset.sum_image fun p _ q _ h => nu_inj hN h]
    simp only [afun_nu hN, Bfun_nu hN]
    exact Finset.sum_congr rfl fun p _ => by rw [mode_eq_wave]
  rw [hc]
  simp only [trigVec]

lemma wave_toT_periodic (n : Fin 3 → ℤ) (x : Fin 3 → ℝ) (m : Fin 3 → ℤ) :
    wave n (toT (fun i => x i + (m i : ℝ))) = wave n (toT x) := by
  rw [wave_toT, wave_toT]
  have h : (∑ i, (n i : ℝ) * (fun i => x i + (m i : ℝ)) i)
      = (∑ i, (n i : ℝ) * x i) + (((∑ i, n i * m i : ℤ) : ℝ)) := by
    push_cast
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hexp : 2 * π * Complex.I * (((∑ i, (n i : ℝ) * x i : ℝ) : ℂ)
        + ((((∑ i, n i * m i : ℤ) : ℝ)) : ℂ))
      = (2 * π * Complex.I * ((∑ i, (n i : ℝ) * x i : ℝ) : ℂ))
        + ((((∑ i, n i * m i : ℤ) : ℤ) : ℂ) * (2 * π * Complex.I)) := by
    rw [int_cast_c]
    ring
  rw [h, Complex.ofReal_add, hexp]
  exact InverseDivergence.exp_shift_int _ _

/-- The step is a field on the unit torus: periodic with every period `m ∈ ℤ³`. -/
theorem stepField_periodic (R : Matrix (Fin 3) (Fin 3) ℝ) {N : ℤ} (hN : N ≠ 0) (m : Fin 3 → ℤ)
    (x : Fin 3 → ℝ) :
    stepField R hN (fun i => x i + (m i : ℝ)) = stepField R hN x := by
  have h : trigVec Finset.univ (ampv R) polv (nu N) (toT (fun i => x i + (m i : ℝ)))
      = trigVec Finset.univ (ampv R) polv (nu N) (toT x) := by
    unfold BeltramiAverage.trigVec
    funext i
    exact Finset.sum_congr rfl fun p _ => by rw [wave_toT_periodic (nu N p) x m]
  funext i
  have h1 : ((stepField R hN (fun i => x i + (m i : ℝ)) i : ℝ) : ℂ)
      = ((stepField R hN x i : ℝ) : ℂ) := by
    rw [stepField_cfield R hN (fun i => x i + (m i : ℝ)) i, h, stepField_cfield R hN x i]
  exact_mod_cast h1

/-- **CI7 (2).** The step is divergence-free (CI1, through the scaling lemma). -/
theorem divergence_stepField_eq_zero (R : Matrix (Fin 3) (Fin 3) ℝ) {N : ℤ} (hN : N ≠ 0)
    (x : Fin 3 → ℝ) : ConvexIntegration.Beltrami.divergence (stepField R hN) x = 0 := by
  show ConvexIntegration.Beltrami.divergence
    (fun y => ConvexIntegration.Beltrami.field (stepModes R hN).toFourierModes ((2 * π) • y)) x = 0
  rw [divergence_scale (2 * π)
    (ConvexIntegration.Beltrami.contDiff_field _ (n := 1)),
    ConvexIntegration.Beltrami.divergence_field_eq_zero, mul_zero]

/-! ### CI7 (1): the average cancels `R` -/

/-- **CI7 (1).** The spatial average of `w ⊗ w` is `R` exactly, for symmetric `R ∈ nbhd`:
`⟨w_i w_j⟩ = R i j`, with `w = stepField R hN`. The sum of each wave and its conjugate gives
`(1/2 + 1/2) γ_j (R)²`, and `proj (± N k_j) = Id − k_j ⊗ k_j / |k_j|²` does not see `N`. -/
theorem average_step {R : Matrix (Fin 3) (Fin 3) ℝ} {N : ℤ} (hN : N ≠ 0) (hR : R.IsSymm)
    (hRn : R ∈ nbhd) (i j : Fin 3) :
    ∫ x : Torus 3, trigVec Finset.univ (ampv R) polv (nu N) x i
        * trigVec Finset.univ (ampv R) polv (nu N) x j = ((R i j : ℝ) : ℂ) := by
  have hBel : ∀ p ∈ Finset.univ, ∃ s : ℝ, s ≠ 0 ∧ s ^ 2 = ∑ l, ((nu N p l : ℝ)) ^ 2
      ∧ (toC (fun m => (nu N p m : ℝ)) ⬝ᵥ polv p = 0)
      ∧ Complex.I • (toC (fun m => (nu N p m : ℝ)) ⨯₃ polv p) = (s : ℂ) • polv p := by
    intro p _
    refine ⟨(N : ℝ) * Real.sqrt 2, lam_ne_zero hN, ?_, ?_, ?_⟩
    · rw [nu_norm_sq, mul_pow, Real.sq_sqrt (by norm_num)]
    · have hd := ConvexIntegration.Beltrami.dotProduct_eq_zero_of_beltrami (lam_ne_zero hN)
        (bel_all N p)
      show (∑ l, toC (fun m => (nu N p m : ℝ)) l * polv p l) = 0
      rw [← dot_defC, toC2_eq_toC1]
      exact hd
    · have hb := bel_all N p
      have hb' : Complex.I • (ConvexIntegration.Beltrami.toC (nu N p) ⨯₃ polv p)
          = (((N : ℝ) * Real.sqrt 2 : ℝ) : ℂ) • polv p := by
        funext l
        exact congrFun hb l
      rw [toC2_eq_toC1]
      funext l
      exact congrFun hb' l
  rw [beltrami_average_unit Finset.univ flip (nu N) (ampv R) polv (fun p _ => Finset.mem_univ _)
    (fun p _ => nu_flip N p) (fun p _ => (ampv_conj R p).symm)
    (fun p _ i => congrFun (polv_flip_fun p) i)
    (fun p _ q _ h => nu_inj hN h) hBel (fun p _ => polv_unit p) i j]
  have hp : ∀ (j' : Fin 6) (b : Fin 2), proj (nu N (j', b)) i j = GeometricLemma.pinv (dirR j') i j := by
    intro j' b
    rcases fin2 b with rfl | rfl
    · rw [nu_pos, proj_smul N hN (dir_ne_zero j'), proj_eq_pinv]
    · rw [nu_neg, proj_smul (-N) (neg_ne_zero.2 hN) (dir_ne_zero j'), proj_eq_pinv]
  have hsum : (∑ p ∈ Finset.univ, (‖ampv R p‖ ^ 2 / 2) * proj (nu N p) i j)
      = ∑ j' : Fin 6, gamma j' R ^ 2 * GeometricLemma.pinv (dirR j') i j := by
    rw [Fintype.sum_prod_type (fun p : Idx => (‖ampv R p‖ ^ 2 / 2) * proj (nu N p) i j)]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [sum_fin_two, hp j' 1, hp j' 0, ampv_norm R, ampv_norm R]
    ring
  rw [hsum]
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) (geometric_lemma hR hRn)
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  exact_mod_cast h.symm

/-- **CI7 (1), matrix form.** `⟨w ⊗ w⟩ = R` as `3×3` matrices. -/
theorem average_step_matrix {R : Matrix (Fin 3) (Fin 3) ℝ} {N : ℤ} (hN : N ≠ 0)
    (hR : R.IsSymm) (hRn : R ∈ nbhd) :
    (Matrix.of fun i j : Fin 3 =>
        (((∫ x : Torus 3, trigVec Finset.univ (ampv R) polv (nu N) x i
            * trigVec Finset.univ (ampv R) polv (nu N) x j).re : ℝ))) = R := by
  ext i j
  show ((∫ x : Torus 3, trigVec Finset.univ (ampv R) polv (nu N) x i
      * trigVec Finset.univ (ampv R) polv (nu N) x j).re) = R i j
  rw [average_step hN hR hRn]
  simp

/-! ### CI7 (3): the oscillatory remainder -/

/-- The frequency of the product of the waves `r.1` and `r.2`. -/
def sumNu (N : ℤ) (r : Idx × Idx) : Fin 3 → ℤ := nu N r.1 + nu N r.2

/-- The candidate frequencies of `w ⊗ w`: the sums `ν_p + ν_q`. -/
def freqSet (N : ℤ) : Finset (Fin 3 → ℤ) := Finset.univ.image (sumNu N)

/-- The nonzero candidate frequencies `ν_p + ν_q`, which contain the support of the remainder. -/
def posSet (N : ℤ) : Finset (Fin 3 → ℤ) := (freqSet N).filter fun ξ => ξ ≠ 0

/-- The coefficient of `e^{2πi ξ·x}` in `w_i w_j`. -/
def coef (R : Matrix (Fin 3) (Fin 3) ℝ) (N : ℤ) (ξ : Fin 3 → ℤ) (i j : Fin 3) : ℂ :=
  ∑ r ∈ Finset.univ,
    if sumNu N r = ξ then ampv R r.1 * ampv R r.2 * (polv r.1 i * polv r.2 j) else 0

/-- The frequency zero is in `freqSet`: each wave cancels its conjugate. -/
lemma zero_mem_freqSet (N : ℤ) : (0 : Fin 3 → ℤ) ∈ freqSet N :=
  Finset.mem_image.mpr ⟨((0, 0), (0, 1)), Finset.mem_univ _,
    by simp [sumNu, nu_pos, nu_neg, neg_smul]⟩

/-- A wave cancels only against its own conjugate: `ν_p + ν_q = 0` iff `p = flip q`. -/
lemma sumNu_eq_zero_iff {N : ℤ} (hN : N ≠ 0) (r : Idx × Idx) : sumNu N r = 0 ↔ r.1 = flip r.2 := by
  constructor
  · intro h
    exact nu_inj hN ((eq_neg_iff_add_eq_zero.2 h).trans (nu_flip N r.2).symm)
  · rcases r with ⟨p, q⟩
    intro h
    have hp : p = flip q := h
    rw [hp]
    show nu N (flip q) + nu N q = 0
    rw [nu_flip]
    simp

/-- `w_i w_j` is the trigonometric sum of its coefficients over `freqSet N`. -/
lemma trig_expand (R : Matrix (Fin 3) (Fin 3) ℝ) (N : ℤ) (x : Torus 3) (i j : Fin 3) :
    trigVec Finset.univ (ampv R) polv (nu N) x i * trigVec Finset.univ (ampv R) polv (nu N) x j
      = ∑ ξ ∈ freqSet N, coef R N ξ i j * wave ξ x := by
  have hr : (∑ ξ ∈ Finset.univ.image (sumNu N), coef R N ξ i j * wave ξ x)
      = ∑ r ∈ Finset.univ,
          (ampv R r.1 * ampv R r.2 * (polv r.1 i * polv r.2 j)) * wave (sumNu N r) x := by
    simp only [coef, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Eq.trans (Finset.sum_eq_single_of_mem (sumNu N r)
      (Finset.mem_image_of_mem _ (Finset.mem_univ r))
      fun b _ hb => by rw [if_neg fun h => hb h.symm, zero_mul]) ?_
    rw [if_pos rfl]
  rw [freqSet]
  refine Eq.trans ?_ hr.symm
  simp only [trigVec]
  rw [Finset.sum_mul_sum,
    Fintype.sum_prod_type (fun r : Idx × Idx =>
      ampv R r.1 * ampv R r.2 * (polv r.1 i * polv r.2 j) * wave (sumNu N r) x)]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [sumNu]
  rw [wave_add]
  ring

/-- The average of a trigonometric sum picks its zero-frequency coefficient. -/
lemma integral_eq_coef_zero (R : Matrix (Fin 3) (Fin 3) ℝ) (N : ℤ) (i j : Fin 3) :
    (∫ x : Torus 3, ∑ ξ ∈ freqSet N, coef R N ξ i j * wave ξ x) = coef R N 0 i j := by
  rw [integral_finsetSum (freqSet N) fun ξ _ => integrable_const_mul_wave' _ _]
  rw [Finset.sum_congr rfl fun ξ _ => integral_const_mul_wave _ _]
  refine Eq.trans (Finset.sum_eq_single_of_mem (0 : Fin 3 → ℤ) (zero_mem_freqSet N)
    fun b _ hb => by rw [if_neg hb, mul_zero]) ?_
  simp

/-- **CI7 (1), coefficient form.** The zero-frequency coefficient of `w_i w_j` is `R i j`. -/
theorem coef_zero {R : Matrix (Fin 3) (Fin 3) ℝ} {N : ℤ} (hN : N ≠ 0) (hR : R.IsSymm)
    (hRn : R ∈ nbhd) (i j : Fin 3) : coef R N 0 i j = ((R i j : ℝ) : ℂ) := by
  have h := average_step hN hR hRn i j
  simp only [trig_expand R N] at h
  rw [← integral_eq_coef_zero R N i j]
  exact h

/-- The coefficient of the remainder at the frequency `ξ`: that of `w ⊗ w`, and `0` at `ξ = 0`. -/
def remCoeff (R : Matrix (Fin 3) (Fin 3) ℝ) (N : ℤ) (ξ : Fin 3 → ℤ) : Mat 3 :=
  if ξ = 0 then 0 else Matrix.of fun i j => coef R N ξ i j

/-- **The oscillatory remainder** `w ⊗ w − ⟨w ⊗ w⟩` as a trigonometric polynomial in the sense
of CI5: the coefficients of `w_i w_j` at the nonzero frequencies. -/
def remainder (R : Matrix (Fin 3) (Fin 3) ℝ) (N : ℤ) : Trig 3 (Mat 3) :=
  ⟨fun ξ => remCoeff R N ξ, by
    refine mem_finiteSupportSubmodule.2 (Set.Finite.subset (freqSet N).finite_toSet ?_)
    intro ξ hξ
    by_contra hc
    rw [freqSet, Finset.mem_coe, Finset.mem_image] at hc
    push_neg at hc
    apply hξ
    show (if ξ = 0 then (0 : Mat 3) else Matrix.of fun i j => coef R N ξ i j) = 0
    by_cases h0 : ξ = 0
    · simp [h0]
    · rw [if_neg h0]
      ext i j
      show (∑ r ∈ Finset.univ, if sumNu N r = ξ then
        ampv R r.1 * ampv R r.2 * (polv r.1 i * polv r.2 j) else 0) = (0 : ℂ)
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [if_neg]
      intro hc'
      exact hc r (Finset.mem_univ r) hc'⟩

lemma remainder_apply (R : Matrix (Fin 3) (Fin 3) ℝ) (N : ℤ) (ξ : Fin 3 → ℤ) (i j : Fin 3) :
    (remainder R N : Freq 3 → Mat 3) ξ i j = if ξ = 0 then 0 else coef R N ξ i j := by
  show remCoeff R N ξ i j = _
  unfold remCoeff
  by_cases h0 : ξ = 0 <;> simp [h0]

lemma remainder_zero (R : Matrix (Fin 3) (Fin 3) ℝ) (N : ℤ) :
    (remainder R N : Freq 3 → Mat 3) 0 = 0 := rfl

lemma remainder_eq_zero_of_not_mem (R : Matrix (Fin 3) (Fin 3) ℝ) (N : ℤ) {ξ : Fin 3 → ℤ}
    (h : ξ ∉ freqSet N) : (remainder R N : Freq 3 → Mat 3) ξ = 0 := by
  ext i j
  rw [remainder_apply]
  by_cases h0 : ξ = 0
  · subst h0
    simp
  · rw [if_neg h0]
    show (∑ r ∈ Finset.univ, if sumNu N r = ξ then
      ampv R r.1 * ampv R r.2 * (polv r.1 i * polv r.2 j) else 0) = (0 : ℂ)
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [if_neg]
    exact fun hc => h (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hc⟩)

/-- **CI7 (3).** For symmetric `R ∈ nbhd`, `w_i w_j − R i j` is the trigonometric sum of
the remainder coefficients over `freqSet N`. Only coefficients in `posSet N` can contribute. -/
theorem remainder_pointwise {R : Matrix (Fin 3) (Fin 3) ℝ} {N : ℤ} (hN : N ≠ 0) (hR : R.IsSymm)
    (hRn : R ∈ nbhd) (x : Fin 3 → ℝ) (i j : Fin 3) :
    (((stepField R hN x i * stepField R hN x j - R i j : ℝ) : ℂ))
      = ∑ ξ ∈ freqSet N, (remainder R N : Freq 3 → Mat 3) ξ i j
          * Complex.exp (2 * π * Complex.I * ((∑ l, (ξ l : ℝ) * x l : ℝ) : ℂ)) := by
  rw [Complex.ofReal_sub _ _, Complex.ofReal_mul _ _, stepField_cfield, stepField_cfield,
    trig_expand R N]
  rw [Finset.sum_congr rfl fun ξ _ => by rw [wave_toT]]
  have hterm : ∀ ξ ∈ freqSet N, (remainder R N : Freq 3 → Mat 3) ξ i j
          * Complex.exp (2 * π * Complex.I * ((∑ l, (ξ l : ℝ) * x l : ℝ) : ℂ))
      = coef R N ξ i j * Complex.exp (2 * π * Complex.I * ((∑ l, (ξ l : ℝ) * x l : ℝ) : ℂ))
        - coef R N 0 i j * (if ξ = 0 then (1 : ℂ) else 0) := by
    intro ξ _
    by_cases h0 : ξ = 0
    · subst h0
      rw [remainder_zero]
      simp
    · rw [remainder_apply, if_neg h0, if_neg h0]
      ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have h1 : (∑ ξ ∈ freqSet N, coef R N 0 i j * (if ξ = 0 then (1 : ℂ) else 0))
      = coef R N 0 i j := by
    calc (∑ ξ ∈ freqSet N, coef R N 0 i j * (if ξ = 0 then (1 : ℂ) else 0))
        = ∑ ξ ∈ freqSet N, (if ξ = 0 then coef R N 0 i j else 0) :=
          Finset.sum_congr rfl fun ξ _ => by rw [mul_ite, mul_one, mul_zero]
      _ = coef R N 0 i j := by
          rw [Finset.sum_ite_eq', if_pos (zero_mem_freqSet N)]
  rw [h1, coef_zero hN hR hRn]

/-! ### CI7 (3): the remainder lives at frequencies `|ξ| ≥ λ` -/

/-- The frequency magnitude of the waves, `λ = |N| √2 = |N k_j|`. -/
def lamN (N : ℤ) : ℝ := |((N : ℝ))| * Real.sqrt 2

lemma lamN_sq (N : ℤ) : lamN N ^ 2 = 2 * ((N : ℝ)) ^ 2 := by
  rw [lamN, mul_pow, Real.sq_sqrt (by norm_num), sq_abs ((N : ℝ))]
  ring

/-- The signed sum of two directions. -/
def du (a : Fin 6) (b : Fin 2) (a' : Fin 6) (b' : Fin 2) : Fin 3 → ℤ :=
  sign b • GeometricLemma.dir a + sign b' • GeometricLemma.dir a'

lemma sumNu_eq (N : ℤ) (a : Fin 6) (b : Fin 2) (a' : Fin 6) (b' : Fin 2) :
    sumNu N ((a, b), (a', b')) = N • (du a b a' b') := by
  funext l
  simp only [sumNu, Pi.add_apply, nu, du, Pi.smul_apply, smul_eq_mul]
  ring

lemma du_pos_pos (a a' : Fin 6) :
    du a 0 a' 0 = GeometricLemma.dir a + GeometricLemma.dir a' := by
  funext l
  simp only [du, sign, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
  ring

lemma du_pos_neg (a a' : Fin 6) :
    du a 0 a' 1 = GeometricLemma.dir a - GeometricLemma.dir a' := by
  funext l
  simp only [du, sign, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply]
  ring

lemma du_neg_pos (a a' : Fin 6) :
    du a 1 a' 0 = GeometricLemma.dir a' - GeometricLemma.dir a := by
  funext l
  simp only [du, sign, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply]
  ring

lemma du_neg_neg (a a' : Fin 6) :
    du a 1 a' 1 = -(GeometricLemma.dir a + GeometricLemma.dir a') := by
  funext l
  simp only [du, sign, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul,
    Pi.add_apply, Pi.neg_apply]
  ring

/-- Every nonzero sum of two signed directions has squared length at least `2`. -/
lemma du_norm_sq (a : Fin 6) (b : Fin 2) (a' : Fin 6) (b' : Fin 2) (h : du a b a' b' ≠ 0) :
    2 ≤ ∑ l, ((du a b a' b' l : ℝ)) ^ 2 := by
  rcases fin2 b with rfl | rfl <;> rcases fin2 b' with rfl | rfl
  · rw [du_pos_pos] at h ⊢
    exact_mod_cast dir_norm_sq_add a a' h
  · rw [du_pos_neg] at h ⊢
    exact_mod_cast dir_norm_sq_sub a a' h
  · rw [du_neg_pos] at h ⊢
    exact_mod_cast dir_norm_sq_sub a' a h
  · rw [du_neg_neg]
    simp only [Pi.neg_apply, Int.cast_neg, neg_sq]
    exact_mod_cast dir_norm_sq_add a a' (dir_add_ne_zero a a')

/-- **Non-resonance (ii).** Every nonzero frequency of the remainder has squared length at
least `2 N² = λ²`. -/
lemma sumNu_norm_sq (N : ℤ) (a : Fin 6) (b : Fin 2) (a' : Fin 6) (b' : Fin 2)
    (h : sumNu N ((a, b), (a', b')) ≠ 0) :
    2 * ((N : ℝ)) ^ 2 ≤ ∑ l, ((sumNu N ((a, b), (a', b')) l : ℝ)) ^ 2 := by
  have hu : du a b a' b' ≠ 0 := fun h0 => h (by rw [sumNu_eq, h0, smul_zero])
  rw [sumNu_eq]
  have hs : (∑ l, (((N • (du a b a' b')) l : ℤ) : ℝ) ^ 2)
      = ((N : ℝ)) ^ 2 * (∑ l, ((du a b a' b' l : ℝ)) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_pow]
  rw [hs]
  calc ((N : ℝ)) ^ 2 * (∑ l, ((du a b a' b' l : ℝ)) ^ 2)
      ≥ ((N : ℝ)) ^ 2 * 2 :=
        mul_le_mul_of_nonneg_left (du_norm_sq a b a' b' hu) (sq_nonneg _)
    _ = 2 * ((N : ℝ)) ^ 2 := by ring

/-- **CI7 (3).** Every candidate frequency `ξ ∈ posSet N` satisfies `|ξ| ≥ |N| √2`. -/
theorem remainder_freq_lower {N : ℤ} {ξ : Fin 3 → ℤ} (hξ : ξ ∈ posSet N) :
    lamN N ≤ ‖freqReal ξ‖ := by
  simp only [posSet, freqSet, Finset.mem_filter, Finset.mem_image] at hξ
  obtain ⟨⟨r, -, rfl⟩, hne⟩ := hξ
  obtain ⟨⟨a, b⟩, ⟨a', b'⟩⟩ := r
  have h := sumNu_norm_sq N a b a' b' hne
  have hsq : lamN N ^ 2 ≤ ‖freqReal (sumNu N ((a, b), (a', b')))‖ ^ 2 := by
    rw [lamN_sq, norm_sq_freqReal]
    exact h
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-! ### CI7 (3): the rows of the remainder and CI5's estimate -/

/-- The `i`-th row of the remainder as a vector-valued trigonometric polynomial: the input of
CI5's inverse divergence. -/
def rowPoly (R : Matrix (Fin 3) (Fin 3) ℝ) (N : ℤ) (i : Fin 3) : Trig 3 (Vec 3) :=
  ⟨fun ξ => WithLp.toLp 2 (fun j => (remainder R N : Freq 3 → Mat 3) ξ i j),
    mk_mem_toLp _ (remainder R N) fun ξ hξ j => by rw [hξ]; simp⟩

lemma rowPoly_apply (R : Matrix (Fin 3) (Fin 3) ℝ) (N : ℤ) (i : Fin 3) (ξ : Fin 3 → ℤ) :
    (rowPoly R N i : Freq 3 → Vec 3) ξ
      = WithLp.toLp 2 (fun j => (remainder R N : Freq 3 → Mat 3) ξ i j) := rfl

/-- The remainder has no constant term. -/
lemma rowPoly_zero (R : Matrix (Fin 3) (Fin 3) ℝ) (N : ℤ) (i : Fin 3) :
    (rowPoly R N i : Freq 3 → Vec 3) 0 = 0 := by
  rw [rowPoly_apply, remainder_zero, WithLp.toLp_eq_zero]
  rfl

lemma supportFinset_remainder (R : Matrix (Fin 3) (Fin 3) ℝ) (N : ℤ) :
    supportFinset (remainder R N) ⊆ freqSet N := by
  intro ξ hξ
  by_contra hc
  exact (mem_supportFinset _ _).1 hξ (remainder_eq_zero_of_not_mem R N hc)

/-- The remainder is supported on the nonzero frequencies of `freqSet N`. -/
lemma supportFinset_rowPoly (R : Matrix (Fin 3) (Fin 3) ℝ) (N : ℤ) (i : Fin 3) :
    supportFinset (rowPoly R N i) ⊆ posSet N := by
  intro ξ hξ
  have hsub := supportFinset_mono (f := remainder R N) (g := rowPoly R N i)
    (fun ξ hξ => by rw [rowPoly_apply, hξ]; exact rfl) hξ
  exact Finset.mem_filter.mpr ⟨supportFinset_remainder R N hsub,
    fun h0 => (mem_supportFinset _ _).1 hξ (by rw [h0]; exact rowPoly_zero R N i)⟩

/-- Real part of `z z̄`. -/
lemma re_mul_conj (z : ℂ) : (z * starRingEnd ℂ z).re = ‖z‖ ^ 2 := by
  simp [Complex.sq_norm, Complex.normSq_apply]

lemma polv_norm (p : Idx) : ∑ l, ‖polv p l‖ ^ 2 = 1 := by
  rw [← polv_unit p]
  exact Finset.sum_congr rfl fun l _ => (re_mul_conj _).symm

lemma polv_norm_le_one (p : Idx) (l : Fin 3) : ‖polv p l‖ ≤ 1 := by
  have h := Finset.single_le_sum (fun l _ => sq_nonneg (‖polv p l‖)) (Finset.mem_univ l)
  rw [polv_norm p] at h
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by rwa [one_pow])

lemma toLp_norm_polv (p : Idx) : ‖(WithLp.toLp 2 (polv p) : Vec 3)‖ = 1 := by
  have h := norm_sq_vec (WithLp.toLp 2 (polv p) : Vec 3)
  have h2 : (∑ l, ‖(WithLp.toLp 2 (polv p) : Vec 3) l‖ ^ 2) = 1 := polv_norm p
  rw [h2] at h
  rcases sq_eq_one_iff.1 h with h1 | h1
  · exact h1
  · linarith [norm_nonneg (WithLp.toLp 2 (polv p) : Vec 3)]

/-- Entrywise scaling: the norm of `c • u`, read through `toLp`. -/
lemma norm_toLp_smul_fun (c : ℂ) (u : Fin 3 → ℂ) :
    ‖(WithLp.toLp 2 (fun j => c * u j) : Vec 3)‖ = ‖c‖ * ‖(WithLp.toLp 2 u : Vec 3)‖ := by
  have h1 : (∑ l, ‖(WithLp.toLp 2 (fun j => c * u j) : Vec 3) l‖ ^ 2)
      = ‖c‖ ^ 2 * (∑ l, ‖(WithLp.toLp 2 u : Vec 3) l‖ ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by simp [mul_pow]
  have h4 : ‖(WithLp.toLp 2 (fun j => c * u j) : Vec 3)‖ ^ 2
      = (‖c‖ * ‖(WithLp.toLp 2 u : Vec 3)‖) ^ 2 := by
    rw [norm_sq_vec, h1, mul_pow, norm_sq_vec]
  have hn := norm_nonneg (WithLp.toLp 2 u : Vec 3)
  exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) hn)).mp h4.le)
    ((sq_le_sq₀ (mul_nonneg (norm_nonneg _) hn) (norm_nonneg _)).mp h4.ge)

/-- The `ℓ¹` size of one coefficient of a row. -/
lemma norm_rowPoly_le (R : Matrix (Fin 3) (Fin 3) ℝ) (N : ℤ) (i : Fin 3) (ξ : Fin 3 → ℤ) :
    ‖(rowPoly R N i : Freq 3 → Vec 3) ξ‖ ≤ ∑ p ∈ Finset.univ, ∑ q ∈ Finset.univ,
        (if nu N p + nu N q = ξ then gamma p.1 R * gamma q.1 R else 0) := by
  by_cases h0 : ξ = 0
  · subst h0
    rw [rowPoly_zero]
    refine le_trans (le_of_eq norm_zero) ?_
    refine Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => ?_
    split
    · exact mul_nonneg (gamma_nonneg _ _) (gamma_nonneg _ _)
    · exact le_refl 0
  rw [rowPoly_apply]
  have hval : ∀ j, (remainder R N : Freq 3 → Mat 3) ξ i j
      = ∑ p ∈ Finset.univ, ∑ q ∈ Finset.univ,
          (if nu N p + nu N q = ξ then ampv R p * ampv R q * (polv p i * polv q j) else 0) := by
    intro j
    rw [remainder_apply, if_neg h0, coef]
    rw [Fintype.sum_prod_type (fun r : Idx × Idx =>
      (if sumNu N r = ξ then ampv R r.1 * ampv R r.2 * (polv r.1 i * polv r.2 j) else 0))]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => rfl
  have hfun : WithLp.toLp 2 (fun j => (remainder R N : Freq 3 → Mat 3) ξ i j)
      = ∑ p ∈ Finset.univ, ∑ q ∈ Finset.univ, WithLp.toLp 2 (fun j =>
          (if nu N p + nu N q = ξ then ampv R p * ampv R q * (polv p i * polv q j) else 0)) := by
    simp only [← WithLp.toLp_sum]
    ext j
    show (remainder R N : Freq 3 → Mat 3) ξ i j
      = (∑ p ∈ Finset.univ, ∑ q ∈ Finset.univ, fun j =>
          (if nu N p + nu N q = ξ then ampv R p * ampv R q * (polv p i * polv q j) else 0)) j
    exact hval j
  rw [hfun]
  calc ‖(∑ p ∈ Finset.univ, ∑ q ∈ Finset.univ, WithLp.toLp 2 (fun j =>
          (if nu N p + nu N q = ξ then ampv R p * ampv R q * (polv p i * polv q j) else 0)) : Vec 3)‖
      ≤ ∑ p ∈ Finset.univ, ‖(∑ q ∈ Finset.univ, WithLp.toLp 2 (fun j =>
          (if nu N p + nu N q = ξ then ampv R p * ampv R q * (polv p i * polv q j) else 0)) : Vec 3)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ p ∈ Finset.univ, ∑ q ∈ Finset.univ, ‖(WithLp.toLp 2 (fun j =>
          (if nu N p + nu N q = ξ then ampv R p * ampv R q * (polv p i * polv q j) else 0)) : Vec 3)‖ :=
        Finset.sum_le_sum fun p _ => norm_sum_le _ _
    _ ≤ ∑ p ∈ Finset.univ, ∑ q ∈ Finset.univ,
          (if nu N p + nu N q = ξ then gamma p.1 R * gamma q.1 R else 0) := by
        refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
        by_cases hc : nu N p + nu N q = ξ
        · simp only [if_pos hc]
          rw [show (fun j => ampv R p * ampv R q * (polv p i * polv q j))
              = (fun j => (ampv R p * ampv R q * polv p i) * polv q j) from
              funext fun j => by ring,
            norm_toLp_smul_fun, toLp_norm_polv q]
          simp only [norm_mul, ampv_norm]
          calc gamma p.1 R * gamma q.1 R * ‖polv p i‖ * 1
              = gamma p.1 R * (gamma q.1 R * ‖polv p i‖) := by ring
            _ ≤ gamma p.1 R * (gamma q.1 R * 1) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (polv_norm_le_one p i) (gamma_nonneg _ _))
                  (gamma_nonneg _ _)
            _ = gamma p.1 R * gamma q.1 R := by ring
        · simp [if_neg hc, Pi.zero_def]

/-- The total frozen amplitude of the twelve waves. -/
lemma sum_idx (R : Matrix (Fin 3) (Fin 3) ℝ) :
    (∑ p : Fin 6 × Fin 2, gamma p.1 R) = 2 * ∑ j, gamma j R := by
  rw [Finset.mul_sum, Fintype.sum_prod_type (fun p : Fin 6 × Fin 2 => gamma p.1 R)]
  exact Finset.sum_congr rfl fun j _ => by simp

/-- The `ℓ¹` norm of a row of the remainder is at most `(2 ∑_j γ_j (R))²`. -/
lemma l1_rowPoly_le (R : Matrix (Fin 3) (Fin 3) ℝ) (N : ℤ) (i : Fin 3) :
    l1 (rowPoly R N i) ≤ (2 * ∑ j, gamma j R) ^ 2 := by
  rw [l1_eq_sum _ (posSet N) (supportFinset_rowPoly R N i), ← sum_idx R]
  calc (∑ ξ ∈ posSet N, ‖(rowPoly R N i : Freq 3 → Vec 3) ξ‖)
      ≤ ∑ ξ ∈ posSet N, ∑ p ∈ Finset.univ, ∑ q ∈ Finset.univ,
          (if nu N p + nu N q = ξ then gamma p.1 R * gamma q.1 R else 0) :=
        Finset.sum_le_sum fun ξ _ => norm_rowPoly_le R N i ξ
    _ = ∑ p ∈ Finset.univ, ∑ q ∈ Finset.univ, ∑ ξ ∈ posSet N,
          (if nu N p + nu N q = ξ then gamma p.1 R * gamma q.1 R else 0) := by
        rw [Finset.sum_comm (s := posSet N) (t := Finset.univ)
          (f := fun (ξ : Fin 3 → ℤ) (p : Fin 6 × Fin 2) => ∑ q ∈ Finset.univ,
            (if nu N p + nu N q = ξ then gamma p.1 R * gamma q.1 R else 0))]
        exact Finset.sum_congr rfl fun p _ =>
          Finset.sum_comm (s := posSet N) (t := Finset.univ)
            (f := fun (ξ : Fin 3 → ℤ) (q : Fin 6 × Fin 2) =>
              if nu N p + nu N q = ξ then gamma p.1 R * gamma q.1 R else 0)
    _ ≤ ∑ p : Fin 6 × Fin 2, ∑ q : Fin 6 × Fin 2, gamma p.1 R * gamma q.1 R := by
        refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
        by_cases hc : nu N p + nu N q = (0 : Fin 3 → ℤ)
        · have hzero : (∑ ξ ∈ posSet N,
              (if nu N p + nu N q = ξ then gamma p.1 R * gamma q.1 R else 0)) = 0 :=
            Finset.sum_eq_zero fun ξ hξ => if_neg fun h =>
              (Finset.mem_filter.mp hξ).2 (h.symm.trans hc)
          rw [hzero]
          exact mul_nonneg (gamma_nonneg _ _) (gamma_nonneg _ _)
        · have hmem : (nu N p + nu N q : Fin 3 → ℤ) ∈ posSet N :=
            Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
              ⟨(p, q), Finset.mem_univ _, show sumNu N (p, q) = nu N p + nu N q from rfl⟩, hc⟩
          have hs : (∑ ξ ∈ posSet N,
              (if nu N p + nu N q = ξ then gamma p.1 R * gamma q.1 R else 0))
              = gamma p.1 R * gamma q.1 R :=
            Eq.trans (Finset.sum_eq_single_of_mem (nu N p + nu N q) hmem
              fun b _ hb => by rw [if_neg]; exact fun h => hb h.symm) (if_pos rfl)
          rw [hs]
    _ = (∑ p : Fin 6 × Fin 2, gamma p.1 R) * (∑ q : Fin 6 × Fin 2, gamma q.1 R) := by
        rw [Finset.sum_mul_sum]
    _ = (∑ p : Fin 6 × Fin 2, gamma p.1 R) ^ 2 := (pow_two _).symm

/-- The explicit constant of CI7 (3). -/
def CStep (R : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := (2 * ∑ j, gamma j R) ^ 2

lemma CStep_nonneg (R : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ CStep R := sq_nonneg _

lemma lamN_pos {N : ℤ} (hN : N ≠ 0) : 0 < lamN N := by
  rw [lamN]
  exact mul_pos ((abs_pos).2 (by exact_mod_cast hN)) (Real.sqrt_pos.2 (by norm_num))

/-- **CI7 (3), the stationary-phase gain.** With CI5's `inverseDivergence_l1_estimate` at
`μ = λ = |N| √2`: the `ℓ¹`-sum of the Frobenius norms of the coefficients of `ℛ` applied to a
row of the remainder is at most `C (R) / (π λ)` with `C (R) = (2 ∑_j γ_j (R))²`. -/
theorem inverseDivergence_remainder {R : Matrix (Fin 3) (Fin 3) ℝ} {N : ℤ} (hN : N ≠ 0)
    (i : Fin 3) :
    l1Frob (inverseDivergence (rowPoly R N i)) ≤ (1 / π) * CStep R / lamN N := by
  have hμ := lamN_pos hN
  refine le_trans (inverseDivergence_l1_estimate (rowPoly R N i) hμ
    fun ξ hξ => remainder_freq_lower (supportFinset_rowPoly R N i hξ)) ?_
  show (1 / π) * l1 (rowPoly R N i) / lamN N ≤ (1 / π) * ((2 * ∑ j, gamma j R) ^ 2) / lamN N
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (l1_rowPoly_le R N i) (by positivity)) hμ.le

/-- Summed over the three rows. -/
theorem inverseDivergence_remainder_total {R : Matrix (Fin 3) (Fin 3) ℝ} {N : ℤ} (hN : N ≠ 0) :
    (∑ i, l1Frob (inverseDivergence (rowPoly R N i))) ≤ (1 / π) * (3 * CStep R) / lamN N := by
  have hμ := lamN_pos (N := N) hN
  calc (∑ i, l1Frob (inverseDivergence (rowPoly R N i)))
      ≤ ∑ i, (1 / π) * CStep R / lamN N :=
        Finset.sum_le_sum fun i _ => inverseDivergence_remainder hN i
    _ = (1 / π) * (3 * CStep R) / lamN N := by
        rw [← Finset.sum_div]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        ring

/-- The matrix fields `ℛ (row)` are symmetric (CI5). -/
theorem remainder_inverseDivergence_symm (R : Matrix (Fin 3) (Fin 3) ℝ) (N : ℤ) (i : Fin 3)
    (ξ : Fin 3 → ℤ) :
    Matrix.transpose ((inverseDivergence (rowPoly R N i) : Freq 3 → Mat 3) ξ)
      = (inverseDivergence (rowPoly R N i) : Freq 3 → Mat 3) ξ :=
  inverseDivergence_transpose _ ξ

/-- On the remainder (no constant term) CI5 gives `div ℛ f = f + ∇ (Δ⁻¹ div f)`. -/
theorem div_inverseDivergence_remainder (R : Matrix (Fin 3) (Fin 3) ℝ) (N : ℤ) (i : Fin 3) :
    (divMat (inverseDivergence (rowPoly R N i)) : Freq 3 → Vec 3)
      = ((rowPoly R N i + gradVec (negLaplaceInv (divVec (rowPoly R N i))) : Trig 3 (Vec 3)) :
          Freq 3 → Vec 3) :=
  div_inverseDivergence _ (rowPoly_zero R N i)

/-! ### The instance `R = Id` -/

theorem gamma_one (j : Fin 6) : gamma j (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 / 2 := by
  simp [gamma]
  norm_num

lemma sum_gamma_one : (∑ j : Fin 6, gamma j (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 3 :=
  calc (∑ j : Fin 6, gamma j (1 : Matrix (Fin 3) (Fin 3) ℝ))
      = ∑ _j : Fin 6, (1 / 2 : ℝ) := Finset.sum_congr rfl fun j _ => gamma_one j
    _ = 3 := by
        simp [Finset.sum_const]
        norm_num

/-- **The instance `R = Id`.** `C (Id) = (2 · 3)² = 36`: the six weights are `1/2`. -/
theorem CStep_one : CStep (1 : Matrix (Fin 3) (Fin 3) ℝ) = 36 := by
  show (2 * ∑ j, gamma j (1 : Matrix (Fin 3) (Fin 3) ℝ)) ^ 2 = 36
  rw [sum_gamma_one]
  norm_num

lemma lamN_one : lamN 1 = Real.sqrt 2 := by
  simp [lamN]

/-- **The instance `R = Id`.** All six weights are `1/2` and the average of `w ⊗ w` is the
identity. -/
theorem average_step_one {N : ℤ} (hN : N ≠ 0) (i j : Fin 3) :
    ∫ x : Torus 3, trigVec Finset.univ (ampv 1) polv (nu N) x i
        * trigVec Finset.univ (ampv 1) polv (nu N) x j
      = ((if i = j then (1 : ℝ) else 0) : ℂ) :=
  calc (∫ x : Torus 3, trigVec Finset.univ (ampv 1) polv (nu N) x i
        * trigVec Finset.univ (ampv 1) polv (nu N) x j)
      = (((1 : Matrix (Fin 3) (Fin 3) ℝ) i j : ℝ) : ℂ) :=
        average_step hN (Matrix.IsSymm.ext fun a b => by simp [Matrix.one_apply, eq_comm])
          one_mem_nbhd i j
    _ = ((if i = j then (1 : ℝ) else 0) : ℂ) := by
        by_cases h : i = j <;> simp [h, Matrix.one_apply]

theorem inverseDivergence_remainder_one {N : ℤ} (hN : N ≠ 0) (i : Fin 3) :
    l1Frob (inverseDivergence (rowPoly 1 N i)) ≤ (1 / π) * 36 / lamN N := by
  rw [← CStep_one]
  exact inverseDivergence_remainder hN i

/-- Summed over the three rows, for `R = Id` and any `N ≠ 0`: `108 / (π λ)`. -/
theorem inverseDivergence_remainder_one_total {N : ℤ} (hN : N ≠ 0) :
    (∑ i, l1Frob (inverseDivergence (rowPoly 1 N i))) ≤ (1 / π) * 108 / lamN N := by
  have h := inverseDivergence_remainder_total (R := 1) hN
  rw [CStep_one] at h
  rw [show (108 : ℝ) = 3 * 36 from by norm_num]
  exact h

/-- At the first frequency `N = 1`: the total is at most `108 / (π √2) = 54 √2 / π`. -/
theorem inverseDivergence_remainder_one_total_one :
    (∑ i, l1Frob (inverseDivergence (rowPoly 1 1 i))) ≤ (1 / π) * 108 / Real.sqrt 2 := by
  have h := inverseDivergence_remainder_one_total (N := 1) one_ne_zero
  rw [lamN_one] at h
  exact h

/-- The step is not the zero field: for `R = Id` some component is nonzero at some point. -/
theorem step_one_ne_zero {N : ℤ} (hN : N ≠ 0) :
    ∃ y : Torus 3, trigVec Finset.univ (ampv 1) polv (nu N) y ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have hz : (∫ x : Torus 3, trigVec Finset.univ (ampv 1) polv (nu N) x 0
      * trigVec Finset.univ (ampv 1) polv (nu N) x 0) = (0 : ℂ) := by
    rw [MeasureTheory.integral_congr_ae
      (f := fun x : Torus 3 => trigVec Finset.univ (ampv 1) polv (nu N) x 0
        * trigVec Finset.univ (ampv 1) polv (nu N) x 0) (g := fun _ => (0 : ℂ))
      (Filter.Eventually.of_forall fun y => by
        show trigVec Finset.univ (ampv 1) polv (nu N) y 0
            * trigVec Finset.univ (ampv 1) polv (nu N) y 0 = (0 : ℂ)
        rw [hcon y]
        simp)]
    simp
  rw [average_step_one hN 0 0] at hz
  norm_num at hz

#print axioms nu_inj
#print axioms sumNu_eq_zero_iff
#print axioms dir_sum_coincidence
#print axioms dir_sum_coincidence'
#print axioms mixed_sign_coincidence
#print axioms dir_norm_sq_add
#print axioms dir_norm_sq_sub
#print axioms sumNu_norm_sq
#print axioms nu_norm_sq
#print axioms pol_unit
#print axioms pol_beltrami
#print axioms pol_orth
#print axioms remainder_inverseDivergence_symm
#print axioms gamma_one
#print axioms CStep_one
#print axioms inverseDivergence_remainder_one_total
#print axioms inverseDivergence_remainder_one_total_one
#print axioms sum_gamma_one
#print axioms mode_eq_wave
#print axioms divergence_scale
#print axioms stepModes
#print axioms bel_all
#print axioms stepField_cfield
#print axioms coef_zero
#print axioms trig_expand
#print axioms average_step
#print axioms average_step_matrix
#print axioms divergence_stepField_eq_zero
#print axioms stepField_periodic
#print axioms remainder_pointwise
#print axioms remainder_freq_lower
#print axioms l1_rowPoly_le
#print axioms inverseDivergence_remainder
#print axioms inverseDivergence_remainder_total
#print axioms div_inverseDivergence_remainder
#print axioms average_step_one
#print axioms inverseDivergence_remainder_one
#print axioms step_one_ne_zero

end Unification.ConvexIntegration.OneStep

end
