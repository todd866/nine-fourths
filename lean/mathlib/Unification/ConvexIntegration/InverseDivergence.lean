import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# CI5: the inverse divergence on trigonometric polynomials

Blueprint item CI5 of `turbulence-ninefourths/docs/CONVEX_INTEGRATION_BLUEPRINT.md`.

Bridges: De Lellis–Székelyhidi (2013), Invent. Math. 193, 377–407, doi 10.1007/s00222-012-0429-9
(the scheme followed here; the inverse of the divergence applied to an oscillating
term supported at frequency λ gains a factor 1/λ); Isett, arXiv:1608.08301;
Buckmaster–De Lellis–Székelyhidi–Vicol, arXiv:1701.08678; Bruè–De Lellis, arXiv:2207.06301.

## Content

A trigonometric polynomial on `T^d` with values in `V` is its finitely supported family of
Fourier coefficients on the lattice `ℤ^d` (`Trig`). Derivatives act on coefficients as
multiplication by `2πi ξ` (`deriv`, `divVec`, `divMat`, `gradVec`), as in CI1.

`inverseDivergence` is the Fourier multiplier with matrix symbol
`-i (ξ ⊗ v + v ⊗ ξ) / (2π |ξ|²)`, that is `R = ∇u + (∇u)ᵀ` with `Δu = f`.

Main results, for any dimension `d`:
* `inverseDivergence_transpose`: `ℛ f` is a symmetric matrix field.
* `inverseDivergence_traceless`: `ℛ f` is traceless when `f` is divergence-free.
* `div_inverseDivergence`: for mean-zero `f`, `div (ℛ f) = f + ∇ (Δ⁻¹ (div f))` exactly.
* `div_inverseDivergence_eq`: for mean-zero, divergence-free `f`, `div (ℛ f) = f`.
* `inverseDivergence_l1_estimate`: if every frequency of `f` has `|ξ| ≥ λ > 0`, then the
  `ℓ¹`-sum of the Frobenius norms of the coefficients of `ℛ f` is at most `‖f‖_{ℓ¹}/(πλ)`.
* `eval_periodic`, `hasDerivAt_eval_line`: the coefficient picture is tied to genuine
  functions on `ℝ^d`: evaluation is `ℤ^d`-periodic and the formal derivative is the partial
  derivative of the evaluated polynomial along coordinate lines.

Second pass (any dimension `d`):
* Size of the **evaluated** fields: `norm_eval_le`, `norm_evalVec_le` (`|f(x)| ≤ ‖f‖_{ℓ¹}`),
  `frob_evalMat_le`, and the stationary-phase gain at every point,
  `frob_evalMat_inverseDivergence_le` (`‖(ℛ f)(x)‖_F ≤ ‖f‖_{ℓ¹}/(π μ)`).
* Real-valued fields (`f̂(-ξ) = conj f̂(ξ)`): `inverseDivergence_real`, `divVec_real`,
  `conj_eval`.
* Exact size of the symbol, `frob_symGradCoeff_sq`:
  `|ℛ̂(ξ) v|_F² = (|ξ|² |v|² + |ξ · v|²) / (2π² |ξ|⁴)`. Hence the sharper constant
  `1/(√2 π)` on divergence-free fields (`inverseDivergence_l1_estimate_divfree`) and the
  sharpness of `1/π` in general (`frob_symGradCoeff_parallel`).
* Operator norm: `norm_symGradCoeff_mulVec`, `opNorm_symGradCoeff` (`‖ℛ̂(ξ) v‖ ≤ |v|/(π|ξ|)`).
* `hasDerivAt_evalV_line`, `hasDerivAt_evalVec_line`: the formal derivative is the partial
  derivative of the evaluated field, in any complex normed space.
* `hasDerivAt_div_evalMat`, `evalVec_div_inverseDivergence`: the divergence of the evaluated
  matrix field is the evaluation of `divMat`, so `div ℛ f = f` is an identity of fields.

Change against the blueprint text: `ℛ` takes mean-zero **divergence-free** fields to symmetric
traceless fields with `div ℛ f = f`. For a field that is only mean-zero the output is still
symmetric but its trace at frequency `ξ` is `-i (ξ·f̂(ξ)) / (π |ξ|²)` and
`div ℛ f = f + ∇(Δ⁻¹ div f)` (`div_inverseDivergence`), the Helmholtz decomposition; without
mean-zero the identity fails at `ξ = 0`. Both corrections are stated, not assumed.
-/

namespace Unification.ConvexIntegration.InverseDivergence

open Finset Real

/-! ### Finitely supported coefficient families on the frequency lattice -/

section Trig

variable {d : ℕ}

/-- The frequency lattice `ℤ^d`. -/
abbrev Freq (d : ℕ) := Fin d → ℤ

/-- The complex vector space holding coefficients of vector fields. -/
abbrev Vec (d : ℕ) := EuclideanSpace ℂ (Fin d)

/-- Square matrices with complex entries, the values of a matrix field. -/
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- The real vector in `ℝ^d` under an integer frequency vector. -/
def freqReal (ξ : Freq d) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i => (ξ i : ℝ)

@[simp] lemma freqReal_apply (ξ : Freq d) (i : Fin d) : freqReal ξ i = (ξ i : ℝ) := rfl

lemma freqReal_eq_zero_iff (ξ : Freq d) : freqReal ξ = 0 ↔ ξ = 0 := by
  constructor
  · intro h
    ext i
    have harg : (ξ i : ℝ) = 0 := by
      simpa only [freqReal_apply, PiLp.zero_apply] using
        congrArg (fun v : EuclideanSpace ℝ (Fin d) => v i) h
    exact_mod_cast harg
  · rintro rfl
    ext i
    simp

lemma norm_sq_freqReal (ξ : Freq d) : ‖freqReal ξ‖ ^ 2 = ∑ i, ((ξ i : ℝ) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [freqReal_apply]

lemma norm_sq_freqReal_c (ξ : Freq d) : ((‖freqReal ξ‖ ^ 2 : ℝ) : ℂ) = ∑ i, (ξ i : ℂ) ^ 2 := by
  rw [norm_sq_freqReal]
  simp

lemma norm_sq_vec (v : Vec d) : ‖v‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Trigonometric polynomials with coefficients in `V`: the finitely supported families
`ℤ^d → V`, as a submodule of all families. -/
def finiteSupportSubmodule (d : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Submodule ℂ (Freq d → V) where
  toAddSubmonoid :=
    { carrier := {f | (Function.support f).Finite}
      add_mem' := by
        intro a b ha hb
        have ha' : (Function.support a).Finite := ha
        have hb' : (Function.support b).Finite := hb
        exact Set.Finite.subset (ha'.union hb') (Function.support_add a b)
      zero_mem' := by simp }
  smul_mem' := by
    intro c x hx
    have hx' : (Function.support x).Finite := hx
    refine Set.Finite.subset hx' (fun y hy => ?_)
    have hy' : c • x y ≠ 0 := hy
    refine Classical.byContradiction fun hx => hy' ?_
    exact smul_eq_zero.2 (Or.inr (Classical.byContradiction fun hne => hx hne))

/-- A trigonometric polynomial with values in `V`, given by its Fourier coefficients. -/
abbrev Trig (d : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V] :=
  finiteSupportSubmodule d V

/-- A trigonometric polynomial is applied to a frequency to read off its coefficient. -/
instance instCoeFunTrig (d : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V] :
    CoeFun (Trig d V) (fun _ => Freq d → V) := ⟨fun f => (f : Freq d → V)⟩

lemma mem_finiteSupportSubmodule {f : Freq d → V} :
    f ∈ finiteSupportSubmodule d V ↔ (Function.support f).Finite := Iff.rfl

/-- To show a family is a trigonometric polynomial, it suffices that it vanishes wherever an
already known one does. -/
lemma mk_mem {V' : Type*} [AddCommGroup V'] [Module ℂ V'] (g : Freq d → V') (f : Trig d V)
    (h : ∀ ξ, f ξ = 0 → g ξ = 0) :
    g ∈ finiteSupportSubmodule d V' := by
  refine Set.Finite.subset (mem_finiteSupportSubmodule.mp f.property) (fun ξ hξ => ?_)
  exact fun hmem => hξ (h ξ hmem)

/-- A finite set containing every frequency where the coefficient is nonzero. -/
noncomputable def supportFinset (f : Trig d V) : Finset (Freq d) :=
  Classical.choose (Set.Finite.exists_finset (mem_finiteSupportSubmodule.mp f.property))

@[simp] lemma mem_supportFinset (f : Trig d V) (ξ : Freq d) : ξ ∈ supportFinset f ↔ f ξ ≠ 0 :=
  Classical.choose_spec (Set.Finite.exists_finset (mem_finiteSupportSubmodule.mp f.property)) ξ

lemma coeff_zero (f : Trig d V) {ξ : Freq d} (h : ξ ∉ supportFinset f) : f ξ = 0 := by
  simp only [mem_supportFinset, not_not] at h
  exact h

lemma supportFinset_mono {V' : Type*} [AddCommGroup V'] [Module ℂ V'] (f : Trig d V)
    (g : Trig d V') (h : ∀ ξ, f ξ = 0 → g ξ = 0) :
    supportFinset g ⊆ supportFinset f := by
  intro ξ hξ
  rw [mem_supportFinset]
  exact fun hf => (mem_supportFinset g ξ).1 hξ (h ξ hf)

end Trig

/-! ### The `ℓ¹` norm of the coefficients -/

section L1

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [Module ℂ V]

/-- The `ℓ¹` norm of the coefficient family of a trigonometric polynomial (a finite sum). -/
noncomputable def l1 (f : Trig d V) : ℝ := ∑ ξ ∈ supportFinset f, ‖f ξ‖

lemma l1_eq_sum (f : Trig d V) (s : Finset (Freq d)) (h : supportFinset f ⊆ s) :
    l1 f = ∑ ξ ∈ s, ‖f ξ‖ := by
  unfold l1
  exact Finset.sum_subset h (fun ξ _ hξ => by rw [coeff_zero f hξ, norm_zero])

lemma l1_nonneg (f : Trig d V) : 0 ≤ l1 f := Finset.sum_nonneg fun _ _ => norm_nonneg _

end L1

/-! ### Formal differential operators on coefficients -/

section Operators

variable {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Formal partial derivative `∂_i`: multiplication of the coefficients by `2πi ξ_i`. -/
noncomputable def deriv (i : Fin d) (f : Trig d V) : Trig d V :=
  ⟨fun ξ => (2 * π * Complex.I * (ξ i : ℂ)) • f ξ,
    mk_mem _ f fun ξ hξ => by rw [hξ, smul_zero]⟩

@[simp] lemma deriv_apply (i : Fin d) (f : Trig d V) (ξ : Freq d) :
    deriv i f ξ = (2 * π * Complex.I * (ξ i : ℂ)) • f ξ := rfl

lemma supportFinset_deriv (i : Fin d) (f : Trig d V) :
    supportFinset (deriv i f) ⊆ supportFinset f := by
  refine supportFinset_mono (f := f) (g := deriv i f) fun ξ hξ => ?_
  rw [deriv_apply, hξ, smul_zero]

/-- Formal divergence of a vector field. -/
noncomputable def divVec (f : Trig d (Vec d)) : Trig d ℂ :=
  ⟨fun ξ => 2 * π * Complex.I * ∑ i, (ξ i : ℂ) * f ξ i,
    mk_mem _ f fun ξ hξ => by simp [hξ]⟩

/-- Building a vector-valued trigonometric polynomial from its scalar entries. -/
lemma mk_mem_toLp (g : Freq d → Fin d → ℂ) (f : Trig d V)
    (h : ∀ ξ, f ξ = 0 → ∀ j, g ξ j = 0) :
    (fun ξ => WithLp.toLp 2 (g ξ)) ∈ finiteSupportSubmodule d (Vec d) := by
  refine mk_mem _ f fun ξ hξ => ?_
  rw [WithLp.toLp_eq_zero]
  funext j
  exact h ξ hξ j

/-- Formal divergence of a matrix field (contract the first index). -/
noncomputable def divMat (R : Trig d (Mat d)) : Trig d (Vec d) :=
  ⟨fun ξ => WithLp.toLp 2 fun j => 2 * π * Complex.I * ∑ i, (ξ i : ℂ) * R ξ i j,
    mk_mem_toLp _ R fun ξ hξ j => by simp [hξ]⟩

/-- Formal gradient of a scalar field. -/
noncomputable def gradVec (g : Trig d ℂ) : Trig d (Vec d) :=
  ⟨fun ξ => WithLp.toLp 2 fun j => 2 * π * Complex.I * (ξ j : ℂ) * g ξ,
    mk_mem_toLp _ g fun ξ hξ j => by simp [hξ]⟩

/-- Formal inverse of `-Δ` on scalar coefficients: division by `4π² |ξ|²` (zero at `ξ = 0`). -/
noncomputable def negLaplaceInv (g : Trig d ℂ) : Trig d ℂ :=
  ⟨fun ξ => -(((4 * π ^ 2 * ‖freqReal ξ‖ ^ 2 : ℝ) : ℂ)⁻¹) • g ξ,
    mk_mem _ g fun ξ hξ => by rw [hξ, smul_zero]⟩

lemma divVec_apply (f : Trig d (Vec d)) (ξ : Freq d) :
    divVec f ξ = 2 * π * Complex.I * ∑ i, (ξ i : ℂ) * f ξ i := rfl

lemma divMat_apply (R : Trig d (Mat d)) (ξ : Freq d) (j : Fin d) :
    (divMat R : Freq d → Vec d) ξ j = 2 * π * Complex.I * ∑ i, (ξ i : ℂ) * R ξ i j := rfl

lemma gradVec_apply (g : Trig d ℂ) (ξ : Freq d) (j : Fin d) :
    (gradVec g : Freq d → Vec d) ξ j = 2 * π * Complex.I * (ξ j : ℂ) * g ξ := rfl

lemma negLaplaceInv_apply (g : Trig d ℂ) (ξ : Freq d) :
    negLaplaceInv g ξ = -(((4 * π ^ 2 * ‖freqReal ξ‖ ^ 2 : ℝ) : ℂ)⁻¹) * g ξ := rfl

end Operators

/-! ### The inverse divergence -/

section InverseDivergence

variable {d : ℕ}

/-- The matrix symbol of the inverse divergence:
`-i (ξ ⊗ v + v ⊗ ξ) / (2π |ξ|²)`. -/
noncomputable def symGradCoeff (ξ : Freq d) (v : Vec d) : Mat d :=
  fun i j => (-Complex.I / ((2 * π * ‖freqReal ξ‖ ^ 2 : ℝ) : ℂ)) *
    ((ξ i : ℂ) * v j + v i * (ξ j : ℂ))

@[simp] lemma symGradCoeff_zero (ξ : Freq d) : symGradCoeff ξ 0 = 0 := by
  ext i j
  simp [symGradCoeff]

/-- The symbol vanishes at the zero frequency. -/
@[simp] lemma symGradCoeff_zero_freq (v : Vec d) : symGradCoeff 0 v = 0 := by
  ext i j
  simp [symGradCoeff]

/-- The inverse divergence `ℛ`: `R = ∇u + (∇u)ᵀ` where `u` solves `Δu = f`. -/
noncomputable def inverseDivergence (f : Trig d (Vec d)) : Trig d (Mat d) :=
  ⟨fun ξ => symGradCoeff ξ (f ξ), mk_mem _ f fun ξ hξ => by rw [hξ, symGradCoeff_zero]⟩

lemma inverseDivergence_apply (f : Trig d (Vec d)) (ξ : Freq d) :
    (inverseDivergence f : Freq d → Mat d) ξ = symGradCoeff ξ (f ξ) := rfl

@[simp] lemma inverseDivergence_zero_freq (f : Trig d (Vec d)) :
    (inverseDivergence f : Freq d → Mat d) 0 = 0 := symGradCoeff_zero_freq (f 0)

lemma supportFinset_inverseDivergence (f : Trig d (Vec d)) :
    supportFinset (inverseDivergence f) ⊆ supportFinset f := by
  refine supportFinset_mono (f := f) (g := inverseDivergence f) fun ξ hξ => ?_
  rw [inverseDivergence_apply, hξ, symGradCoeff_zero]

lemma symGradCoeff_transpose (ξ : Freq d) (v : Vec d) :
    Matrix.transpose (symGradCoeff ξ v) = symGradCoeff ξ v := by
  ext i j
  simp only [Matrix.transpose_apply, symGradCoeff]
  ring

/-- The inverse divergence of a vector field is a symmetric matrix field. -/
lemma inverseDivergence_transpose (f : Trig d (Vec d)) (ξ : Freq d) :
    Matrix.transpose ((inverseDivergence f : Freq d → Mat d) ξ) =
      (inverseDivergence f : Freq d → Mat d) ξ := by
  rw [inverseDivergence_apply, symGradCoeff_transpose]

lemma symGradCoeff_trace (ξ : Freq d) (v : Vec d) (h : ∑ i, (ξ i : ℂ) * v i = 0) :
    Matrix.trace (symGradCoeff ξ v) = 0 := by
  have hcomm : (∑ i, v i * (ξ i : ℂ)) = ∑ i, (ξ i : ℂ) * v i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h2 : ∑ i, ((ξ i : ℂ) * v i + v i * (ξ i : ℂ)) = 0 := by
    rw [Finset.sum_add_distrib, hcomm, h, add_zero]
  simp only [Matrix.trace, Matrix.diag_apply, symGradCoeff, ← Finset.mul_sum, h2, mul_zero]

/-- For a divergence-free field the inverse divergence is traceless. -/
lemma inverseDivergence_traceless (f : Trig d (Vec d)) (hdiv : (divVec f : Freq d → ℂ) = 0)
    (ξ : Freq d) : Matrix.trace ((inverseDivergence f : Freq d → Mat d) ξ) = 0 := by
  rw [inverseDivergence_apply]
  refine symGradCoeff_trace ξ (f ξ) ?_
  have h : (2 * π * Complex.I) * ∑ i, (ξ i : ℂ) * f ξ i = (0 : ℂ) := congrFun hdiv ξ
  exact (mul_eq_zero.mp h).resolve_left
    (mul_ne_zero (by exact_mod_cast Real.two_pi_pos.ne') Complex.I_ne_zero)

/-- Algebraic form of `div (ξ ⊗ v + v ⊗ ξ)` at a single frequency. -/
lemma sum_symGrad (K c : ℂ) (z w : Fin d → ℂ) (j : Fin d) :
    K * ∑ i, z i * (c * (z i * w j + w i * z j)) =
      K * c * ((∑ i, z i * z i) * w j + (∑ i, z i * w i) * z j) := by
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, mul_add (K * c) _ _, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The symbol identity: `(2πi) · (-i(ξ v + v ξ)) = v + ∇(Δ⁻¹ (2πi ξ · v))` at a frequency
with `|ξ|² = A ≠ 0`. -/
lemma symGrad_symbol_identity (A S vj xj : ℂ) (hA : A ≠ 0) :
    2 * (π : ℂ) * Complex.I * (-Complex.I / (2 * (π : ℂ) * A)) * (A * vj + S * xj) =
      vj + 2 * (π : ℂ) * Complex.I * xj *
        (-((4 * (π : ℂ) ^ 2 * A)⁻¹) * (2 * (π : ℂ) * Complex.I * S)) := by
  have hpi : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have h1 : (2 * (π : ℂ) * A) ≠ 0 := mul_ne_zero hpi hA
  have hpi' : ((π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2 : (4 * (π : ℂ) ^ 2 * A) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hpi')) hA
  field_simp [h1, h2]
  simp only [Complex.I_sq]
  ring

/-- Entrywise form of the inverse-divergence identity. -/
lemma div_inverseDivergence_apply (f : Trig d (Vec d)) (hf : f 0 = 0) (ξ : Freq d) (j : Fin d) :
    (divMat (inverseDivergence f) : Freq d → Vec d) ξ j =
      (f : Freq d → Vec d) ξ j +
        (gradVec (negLaplaceInv (divVec f)) : Freq d → Vec d) ξ j := by
  rw [divMat_apply, inverseDivergence_apply, gradVec_apply, negLaplaceInv_apply, divVec_apply]
  simp only [symGradCoeff]
  by_cases h0 : ξ = 0
  · subst h0
    simp [hf]
  · have hr : ‖freqReal ξ‖ ≠ 0 :=
      fun h => h0 (freqReal_eq_zero_iff ξ |>.mp (norm_eq_zero.mp h))
    have hA : ((‖freqReal ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast pow_ne_zero 2 hr
    rw [sum_symGrad]
    have hzz : (∑ i, (ξ i : ℂ) * (ξ i)) = ((‖freqReal ξ‖ ^ 2 : ℝ) : ℂ) := by
      rw [norm_sq_freqReal_c]
      exact Finset.sum_congr rfl fun i _ => (pow_two (ξ i : ℂ)).symm
    have e1 : ((2 * π * ‖freqReal ξ‖ ^ 2 : ℝ) : ℂ) =
        2 * (π : ℂ) * ((‖freqReal ξ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    have e2 : ((4 * π ^ 2 * ‖freqReal ξ‖ ^ 2 : ℝ) : ℂ) =
        4 * (π : ℂ) ^ 2 * ((‖freqReal ξ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
    rw [hzz, e1, e2]
    exact symGrad_symbol_identity _ _ _ _ hA

/-- The inverse divergence inverts the divergence up to a gradient: for mean-zero `f`,
`div ℛ f = f + ∇ (Δ⁻¹ div f)`. -/
lemma div_inverseDivergence (f : Trig d (Vec d)) (hf : f 0 = 0) :
    (divMat (inverseDivergence f) : Freq d → Vec d) =
      (f + gradVec (negLaplaceInv (divVec f)) : Freq d → Vec d) := by
  funext ξ
  refine PiLp.ext fun j => ?_
  rw [div_inverseDivergence_apply f hf ξ j]
  simp

/-- The inverse divergence inverts the divergence on mean-zero, divergence-free fields. -/
lemma div_inverseDivergence_eq (f : Trig d (Vec d)) (hf : f 0 = 0)
    (hdiv : (divVec f : Freq d → ℂ) = 0) :
    (divMat (inverseDivergence f) : Freq d → Vec d) = (f : Freq d → Vec d) := by
  funext ξ
  refine PiLp.ext fun j => ?_
  rw [div_inverseDivergence_apply f hf ξ j]
  simp [gradVec_apply, negLaplaceInv_apply, hdiv]

end InverseDivergence

/-! ### The Frobenius norm of a matrix coefficient -/

section Frobenius

variable {d : ℕ}

/-- The entries of a matrix, as a vector of `ℂ^(d×d)`. -/
def toEuclid (A : Mat d) : EuclideanSpace ℂ (Fin d × Fin d) :=
  WithLp.toLp 2 fun p : Fin d × Fin d => A p.1 p.2

/-- The Frobenius (Hilbert–Schmidt) norm of a matrix coefficient. -/
noncomputable def frob (A : Mat d) : ℝ := √(∑ p : Fin d × Fin d, ‖A p.1 p.2‖ ^ 2)

lemma frob_eq_norm (A : Mat d) : frob A = ‖toEuclid A‖ := by
  rw [frob]
  exact (EuclideanSpace.norm_eq (toEuclid A)).symm

lemma toEuclid_add (A B : Mat d) : toEuclid (A + B) = toEuclid A + toEuclid B := rfl

lemma toEuclid_smul (c : ℂ) (A : Mat d) : toEuclid (c • A) = c • toEuclid A := rfl

@[simp] lemma frob_zero : frob (0 : Mat d) = 0 := by
  rw [frob]
  simp

lemma frob_nonneg (A : Mat d) : 0 ≤ frob A := by
  rw [frob_eq_norm]; exact norm_nonneg _

lemma frob_smul (c : ℂ) (A : Mat d) : frob (c • A) = ‖c‖ * frob A := by
  rw [frob_eq_norm, frob_eq_norm, toEuclid_smul, norm_smul]

/-- Triangle inequality for the Frobenius norm. -/
lemma frob_add_le (A B : Mat d) : frob (A + B) ≤ frob A + frob B := by
  rw [frob_eq_norm, frob_eq_norm, frob_eq_norm, toEuclid_add]
  exact norm_add_le _ _

/-- A symmetric rank-two matrix `a ⊗ b + b ⊗ a` has Frobenius norm at most `2 |a| |b|`. -/
lemma frob_bound_sym (a b : Vec d) (M : Mat d) (hM : ∀ i j, M i j = a i * b j + b i * a j) :
    frob M ≤ 2 * ‖a‖ * ‖b‖ := by
  have ha : (∑ i, ‖a i‖ ^ 2) = ‖a‖ ^ 2 := (norm_sq_vec a).symm
  have hb : (∑ i, ‖b i‖ ^ 2) = ‖b‖ ^ 2 := (norm_sq_vec b).symm
  have hentry : ∀ p : Fin d × Fin d, ‖M p.1 p.2‖ ^ 2 ≤
      2 * ((‖a p.1‖ * ‖b p.2‖) ^ 2 + (‖b p.1‖ * ‖a p.2‖) ^ 2) := by
    intro p
    obtain ⟨i, j⟩ := p
    rw [hM]
    show ‖a i * b j + b i * a j‖ ^ 2 ≤ _
    calc ‖a i * b j + b i * a j‖ ^ 2 ≤ (‖a i * b j‖ + ‖b i * a j‖) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (norm_add_le _ _)
      _ ≤ 2 * ((‖a i‖ * ‖b j‖) ^ 2 + (‖b i‖ * ‖a j‖) ^ 2) := by
          rw [norm_mul, norm_mul]
          nlinarith [sq_nonneg (‖a i‖ * ‖b j‖ - ‖b i‖ * ‖a j‖)]
  have hsum : (∑ p : Fin d × Fin d, 2 * ((‖a p.1‖ * ‖b p.2‖) ^ 2 +
        (‖b p.1‖ * ‖a p.2‖) ^ 2)) =
      2 * ((∑ i, ‖a i‖ ^ 2) * (∑ i, ‖b i‖ ^ 2) + (∑ i, ‖b i‖ ^ 2) * (∑ i, ‖a i‖ ^ 2)) := by
    rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_mul_sum, Finset.sum_mul_sum]
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hle : (∑ p : Fin d × Fin d, ‖M p.1 p.2‖ ^ 2) ≤ (2 * ‖a‖ * ‖b‖) ^ 2 :=
    (Finset.sum_le_sum fun p _ => hentry p).trans
      (le_of_eq (hsum.trans (by rw [ha, hb]; ring)))
  show Real.sqrt (∑ p : Fin d × Fin d, ‖M p.1 p.2‖ ^ 2) ≤ 2 * ‖a‖ * ‖b‖
  calc Real.sqrt (∑ p : Fin d × Fin d, ‖M p.1 p.2‖ ^ 2)
      ≤ Real.sqrt ((2 * ‖a‖ * ‖b‖) ^ 2) := Real.sqrt_le_sqrt hle
    _ = 2 * ‖a‖ * ‖b‖ := Real.sqrt_sq (by positivity)

/-- The coefficient bound: `|ℛ̂(ξ) v|_F ≤ |v| / (π |ξ|)`. -/
lemma frob_symGradCoeff (ξ : Freq d) (v : Vec d) (hξ : ξ ≠ 0) :
    frob (symGradCoeff ξ v) ≤ ‖v‖ / (π * ‖freqReal ξ‖) := by
  have hr : 0 < ‖freqReal ξ‖ :=
    norm_pos_iff.mpr (fun h => hξ (freqReal_eq_zero_iff ξ |>.mp h))
  have hr2 : ‖freqReal ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hr)
  have hnorm : ‖(-Complex.I / ((2 * π * ‖freqReal ξ‖ ^ 2 : ℝ) : ℂ))‖ =
      1 / (2 * π * ‖freqReal ξ‖ ^ 2) := by
    rw [Complex.norm_div, norm_neg, Complex.norm_I,
      Complex.norm_of_nonneg (r := 2 * π * ‖freqReal ξ‖ ^ 2) (by positivity)]
  have hna : ‖(WithLp.toLp 2 fun i => (ξ i : ℂ) : Vec d)‖ = ‖freqReal ξ‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [freqReal_apply, Complex.norm_intCast, Real.norm_eq_abs]
  have hsplit : symGradCoeff ξ v =
      (-Complex.I / ((2 * π * ‖freqReal ξ‖ ^ 2 : ℝ) : ℂ)) •
        Matrix.of fun i j => (ξ i : ℂ) * v j + v i * (ξ j : ℂ) := rfl
  have hM := frob_bound_sym (WithLp.toLp 2 fun i => (ξ i : ℂ) : Vec d) v
    (Matrix.of fun i j => (ξ i : ℂ) * v j + v i * (ξ j : ℂ)) (fun i j => rfl)
  rw [hna] at hM
  rw [hsplit, frob_smul]
  calc ‖(-Complex.I / ((2 * π * ‖freqReal ξ‖ ^ 2 : ℝ) : ℂ))‖ *
          frob (Matrix.of fun i j => (ξ i : ℂ) * v j + v i * (ξ j : ℂ))
      ≤ ‖(-Complex.I / ((2 * π * ‖freqReal ξ‖ ^ 2 : ℝ) : ℂ))‖ * (2 * ‖freqReal ξ‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left hM (norm_nonneg _)
    _ = ‖v‖ / (π * ‖freqReal ξ‖) := by
        rw [hnorm]
        field_simp [Real.pi_ne_zero, ne_of_gt hr, hr2]

end Frobenius

/-! ### The stationary-phase estimate -/

section Estimate

variable {d : ℕ}

/-- The `ℓ¹` norm of the coefficients of a matrix field, in the Frobenius norm. -/
noncomputable def l1Frob (R : Trig d (Mat d)) : ℝ := ∑ ξ ∈ supportFinset R, frob (R ξ)

/-- Per-coefficient estimate. -/
lemma inverseDivergence_coeff_estimate (f : Trig d (Vec d)) {μ : ℝ} (hμ : 0 < μ) {ξ : Freq d}
    (hξ : μ ≤ ‖freqReal ξ‖) :
    frob ((inverseDivergence f : Freq d → Mat d) ξ) ≤ (1 / π) * ‖f ξ‖ / μ := by
  have h0 : ξ ≠ 0 := by
    intro h
    subst h
    have hzero : freqReal (0 : Freq d) = 0 := (freqReal_eq_zero_iff (0 : Freq d)).2 rfl
    rw [hzero, norm_zero] at hξ
    exact lt_irrefl 0 (lt_of_lt_of_le hμ hξ)
  have hr : 0 < ‖freqReal ξ‖ := lt_of_lt_of_le hμ hξ
  rw [inverseDivergence_apply]
  refine le_trans (frob_symGradCoeff ξ (f ξ) h0) ?_
  have hdiv : (1 / π) * ‖f ξ‖ / μ = ‖f ξ‖ / (π * μ) := by
    field_simp
  rw [hdiv, div_le_div_iff₀ (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hξ (by positivity)) (norm_nonneg _)

/-- **The stationary-phase gain (blueprint CI5).** If the vector field `f` is supported at
frequencies `|ξ| ≥ μ > 0`, then the `ℓ¹`-sum of the Frobenius norms of the coefficients of
`ℛ f` is at most `‖f‖_{ℓ¹} / (π μ)`. -/
theorem inverseDivergence_l1_estimate (f : Trig d (Vec d)) {μ : ℝ} (hμ : 0 < μ)
    (hf : ∀ ξ ∈ supportFinset f, μ ≤ ‖freqReal ξ‖) :
    l1Frob (inverseDivergence f) ≤ (1 / π) * l1 f / μ := by
  unfold l1Frob l1
  calc (∑ ξ ∈ supportFinset (inverseDivergence f), frob ((inverseDivergence f : Freq d → Mat d) ξ))
      = ∑ ξ ∈ supportFinset f, frob ((inverseDivergence f : Freq d → Mat d) ξ) :=
        Finset.sum_subset (supportFinset_inverseDivergence f)
          (fun ξ _ hξ => by rw [coeff_zero (inverseDivergence f) hξ, frob_zero])
    _ ≤ ∑ ξ ∈ supportFinset f, (1 / π) * ‖f ξ‖ / μ :=
        Finset.sum_le_sum fun ξ hξ => inverseDivergence_coeff_estimate f hμ (hf ξ hξ)
    _ = (1 / π) * (∑ ξ ∈ supportFinset f, ‖f ξ‖) / μ := by
        rw [← Finset.sum_div, ← Finset.mul_sum]

end Estimate

/-! ### Evaluation: genuine functions on `ℝ^d` and their partial derivatives -/

section Evaluation

variable {d : ℕ}

/-- The value of a scalar trigonometric polynomial at a point of `ℝ^d`. -/
noncomputable def eval (f : Trig d ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ ξ ∈ supportFinset f, f ξ * Complex.exp (2 * π * Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ))

lemma eval_eq_sum (g : Trig d ℂ) (y : EuclideanSpace ℝ (Fin d)) (s : Finset (Freq d))
    (h : supportFinset g ⊆ s) :
    eval g y = ∑ ξ ∈ s, g ξ * Complex.exp (2 * π * Complex.I * ((∑ i, ξ i * y i : ℝ) : ℂ)) := by
  unfold eval
  exact Finset.sum_subset h (fun ξ _ hξ => by rw [coeff_zero g hξ, zero_mul])

/-- Shifting the exponent by an integer multiple of `2πi` leaves the exponential unchanged. -/
lemma exp_shift_int (z : ℂ) (n : ℤ) :
    Complex.exp (z + (n : ℂ) * (2 * π * Complex.I)) = Complex.exp z := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Trigonometric polynomials descend to the torus `ℝ^d / ℤ^d`. -/
lemma eval_periodic (f : Trig d ℂ) (x : EuclideanSpace ℝ (Fin d)) (k : Freq d) :
    eval f (x + freqReal k) = eval f x := by
  unfold eval
  refine Finset.sum_congr rfl fun ξ _ => ?_
  have hcoord : (∑ i, ξ i * (x + freqReal k) i : ℝ) =
      (∑ i, ξ i * x i) + ((∑ i, ξ i * k i : ℤ) : ℝ) := by
    simp [freqReal_apply, mul_add, Finset.sum_add_distrib]
  rw [hcoord, Complex.ofReal_add, Complex.ofReal_intCast]
  have hmul : 2 * π * Complex.I * (((∑ i, ξ i * x i : ℝ) : ℂ) + ((∑ i, ξ i * k i : ℤ) : ℂ)) =
      (2 * π * Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ)) +
        ((∑ i, ξ i * k i : ℤ) : ℂ) * (2 * π * Complex.I) := by ring
  rw [hmul, exp_shift_int]

/-- The value of an integer frequency on the line `x + s e_i`. -/
lemma dot_add_single (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (s : ℝ) (ξ : Freq d) :
    (∑ j, ξ j * (x + s • EuclideanSpace.single i (1 : ℝ)) j : ℝ) =
      (∑ j, ξ j * x j) + s * (ξ i : ℝ) := by
  have h1 : ∀ j : Fin d, ξ j * (x + s • EuclideanSpace.single i (1 : ℝ)) j =
      ξ j * x j + if j = i then s * (ξ j : ℝ) else 0 := by
    intro j
    by_cases h : j = i <;>
      simp [h, smul_eq_mul, mul_add, mul_comm]
  have h2 : (∑ j, ξ j * (x + s • EuclideanSpace.single i (1 : ℝ)) j : ℝ) =
      ∑ j, (ξ j * x j + if j = i then s * (ξ j : ℝ) else 0) :=
    Finset.sum_congr rfl fun j _ => h1 j
  rw [h2, Finset.sum_add_distrib]
  simp

/-- The derivative of `s ↦ exp (k s)` along the real line. -/
lemma hasDerivAt_exp_line (k : ℂ) (t : ℝ) :
    HasDerivAt (𝕜 := ℝ) (fun s : ℝ => Complex.exp (k * (s : ℂ)))
      (Complex.exp (k * (t : ℂ)) * k) t := by
  have h1 : HasDerivAt (fun y : ℂ => Complex.exp (k * y))
      (Complex.exp (k * (t : ℂ)) * k) (t : ℂ) := by
    have h2 : HasDerivAt (fun z : ℂ => Complex.exp z) (Complex.exp (k * (t : ℂ)))
        ((fun y : ℂ => k * y) (t : ℂ)) := Complex.hasDerivAt_exp (k * (t : ℂ))
    simpa [Function.comp_def, mul_one] using
      HasDerivAt.comp (t : ℂ) h2 ((hasDerivAt_id (t : ℂ)).const_mul k)
  exact h1.comp_ofReal

/-- **The formal derivative is the partial derivative.** Along the `i`-th coordinate line
through `x`, the evaluated polynomial `eval f` has derivative `eval (∂_i f)`. -/
theorem hasDerivAt_eval_line (f : Trig d ℂ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (t : ℝ) :
    HasDerivAt (𝕜 := ℝ) (fun s : ℝ => eval f (x + s • EuclideanSpace.single i (1 : ℝ)))
      (eval (deriv i f) (x + t • EuclideanSpace.single i (1 : ℝ))) t := by
  have heq : ∀ s : ℝ, eval f (x + s • EuclideanSpace.single i (1 : ℝ)) =
      (∑ ξ ∈ supportFinset f,
        fun (s : ℝ) =>
          f ξ * Complex.exp (2 * π * Complex.I * ((∑ j, ξ j * x j : ℝ) : ℂ)) *
            Complex.exp ((2 * π * Complex.I * (ξ i : ℂ)) * (s : ℂ))) s := by
    intro s
    rw [eval_eq_sum f _ _ (Finset.Subset.refl _), Finset.sum_apply]
    dsimp only
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [dot_add_single x i s ξ]
    have h1 : ((∑ j, ξ j * x j + s * (ξ i : ℝ) : ℝ) : ℂ) =
        ((∑ j, ξ j * x j : ℝ) : ℂ) + (s : ℂ) * (ξ i : ℂ) := by simp
    rw [h1]
    have h2 : 2 * π * Complex.I * (((∑ j, ξ j * x j : ℝ) : ℂ) + (s : ℂ) * (ξ i : ℂ)) =
        2 * π * Complex.I * ((∑ j, ξ j * x j : ℝ) : ℂ) +
          (2 * π * Complex.I * (ξ i : ℂ)) * (s : ℂ) := by ring
    rw [h2, Complex.exp_add]
    ring
  simp only [heq]
  rw [eval_eq_sum (deriv i f) _ (supportFinset f) (supportFinset_deriv i f)]
  have hdot : ∀ ξ : Freq d, (∑ j, ξ j * (x + t • EuclideanSpace.single i (1 : ℝ)) j : ℝ) =
      (∑ j, ξ j * x j) + t * (ξ i : ℝ) := dot_add_single x i t
  simp only [hdot, deriv_apply, smul_eq_mul]
  refine HasDerivAt.sum
    (A := fun (ξ : Freq d) (s : ℝ) =>
      f ξ * Complex.exp (2 * π * Complex.I * ((∑ j, ξ j * x j : ℝ) : ℂ)) *
        Complex.exp ((2 * π * Complex.I * (ξ i : ℂ)) * (s : ℂ)))
    (A' := fun (ξ : Freq d) =>
      2 * π * Complex.I * (ξ i : ℂ) * f ξ *
        Complex.exp (2 * π * Complex.I * ((∑ j, ξ j * x j + t * (ξ i : ℝ) : ℝ) : ℂ)))
    (x := t) (u := supportFinset f) fun ξ _ => ?_
  have h3 := (hasDerivAt_exp_line (2 * π * Complex.I * (ξ i : ℂ)) t).const_mul
    (f ξ * Complex.exp (2 * π * Complex.I * ((∑ j, ξ j * x j : ℝ) : ℂ)))
  have hk : 2 * π * Complex.I * (ξ i : ℂ) * (t : ℂ) +
      2 * π * Complex.I * ((∑ j, ξ j * x j : ℝ) : ℂ) =
      2 * π * Complex.I * ((∑ j, ξ j * x j + t * (ξ i : ℝ) : ℝ) : ℂ) := by
    simp
    ring
  rw [← hk, Complex.exp_add]
  convert h3 using 1 <;> ring

end Evaluation

/-! ### Evaluation in a normed space, and the size of the evaluated field -/

section EvalV

open scoped ComplexConjugate

variable {d : ℕ}

/-- The phase `e^{2πi ξ·x}` of the frequency `ξ` at the point `x`. -/
noncomputable def phase (ξ : Freq d) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (2 * π * Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ))

@[simp] lemma norm_phase (ξ : Freq d) (x : EuclideanSpace ℝ (Fin d)) : ‖phase ξ x‖ = 1 := by
  unfold phase
  rw [Complex.norm_exp]
  simp

/-- Shifting the point by an integer vector leaves the phase unchanged. -/
lemma phase_periodic (ξ : Freq d) (x : EuclideanSpace ℝ (Fin d)) (k : Freq d) :
    phase ξ (x + freqReal k) = phase ξ x := by
  unfold phase
  have hcoord : (∑ i, ξ i * (x + freqReal k) i : ℝ) =
      (∑ i, ξ i * x i) + ((∑ i, ξ i * k i : ℤ) : ℝ) := by
    simp [freqReal_apply, mul_add, Finset.sum_add_distrib]
  rw [hcoord]
  have hmul : 2 * π * Complex.I *
        (((∑ i, ξ i * x i + ((∑ i, ξ i * k i : ℤ) : ℝ) : ℝ) : ℂ)) =
      (2 * π * Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ)) +
        ((∑ i, ξ i * k i : ℤ) : ℂ) * (2 * π * Complex.I) := by
    rw [Complex.ofReal_add, Complex.ofReal_intCast]
    ring
  rw [hmul, exp_shift_int]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The value at `x` of a `V`-valued trigonometric polynomial. -/
noncomputable def evalV (f : Trig d V) (x : EuclideanSpace ℝ (Fin d)) : V :=
  ∑ ξ ∈ supportFinset f, phase ξ x • f ξ

lemma evalV_eq_sum (g : Trig d V) (y : EuclideanSpace ℝ (Fin d)) (s : Finset (Freq d))
    (h : supportFinset g ⊆ s) : evalV g y = ∑ ξ ∈ s, phase ξ y • g ξ := by
  unfold evalV
  exact Finset.sum_subset h (fun ξ _ hξ => by rw [coeff_zero g hξ, smul_zero])

/-- The scalar evaluation of the first part is the special case `V = ℂ`. -/
lemma eval_eq_evalV (g : Trig d ℂ) (y : EuclideanSpace ℝ (Fin d)) : eval g y = evalV g y := by
  unfold eval evalV
  exact Finset.sum_congr rfl fun ξ _ => by rw [smul_eq_mul]; exact mul_comm _ _

/-- `evalV` is `ℤ^d`-periodic. -/
lemma evalV_periodic (f : Trig d V) (x : EuclideanSpace ℝ (Fin d)) (k : Freq d) :
    evalV f (x + freqReal k) = evalV f x := by
  unfold evalV
  exact Finset.sum_congr rfl fun ξ _ => by rw [phase_periodic]

/-- **The evaluated field is bounded by the `ℓ¹` norm of its coefficients.** -/
theorem norm_evalV_le (f : Trig d V) (x : EuclideanSpace ℝ (Fin d)) : ‖evalV f x‖ ≤ l1 f := by
  unfold evalV l1
  calc ‖∑ ξ ∈ supportFinset f, phase ξ x • f ξ‖ ≤ ∑ ξ ∈ supportFinset f, ‖phase ξ x • f ξ‖ :=
        norm_sum_le _ _
    _ ≤ ∑ ξ ∈ supportFinset f, ‖f ξ‖ := by
        refine Finset.sum_le_sum fun ξ _ => ?_
        rw [(norm_smul : ∀ (r : ℂ) (y : V), ‖r • y‖ = ‖r‖ * ‖y‖), norm_phase, one_mul]

/-- **The evaluated scalar field is bounded by the `ℓ¹` norm of its coefficients.** -/
theorem norm_eval_le (f : Trig d ℂ) (x : EuclideanSpace ℝ (Fin d)) : ‖eval f x‖ ≤ l1 f := by
  rw [eval_eq_evalV]
  exact norm_evalV_le f x

/-- The `j`-th component of a vector field, as a scalar trigonometric polynomial. -/
def entryPoly (f : Trig d (Vec d)) (j : Fin d) : Trig d ℂ :=
  ⟨fun ξ => f ξ j, mk_mem _ f fun ξ hξ => by rw [hξ, PiLp.zero_apply]⟩

lemma entryPoly_apply (f : Trig d (Vec d)) (j : Fin d) (ξ : Freq d) : entryPoly f j ξ = f ξ j := rfl

/-- The evaluated vector field. -/
noncomputable def evalVec (f : Trig d (Vec d)) (x : EuclideanSpace ℝ (Fin d)) : Vec d :=
  evalV f x

/-- The components of the evaluated vector field are the evaluations of its component
polynomials. -/
lemma evalVec_apply (f : Trig d (Vec d)) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    evalVec f x j = eval (entryPoly f j) x := by
  have h : WithLp.ofLp (evalVec f x) = fun j => eval (entryPoly f j) x := by
    rw [evalVec, evalV, WithLp.ofLp_sum]
    funext j
    rw [eval_eq_sum (entryPoly f j) x (supportFinset f)
      (supportFinset_mono (f := f) (g := entryPoly f j) fun ξ hξ => by
        change f ξ j = 0
        rw [hξ, PiLp.zero_apply]),
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    show phase ξ x * f ξ j = f ξ j * Complex.exp (2 * π * Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ))
    rw [phase]
    ring
  exact congrFun h j

/-- **The evaluated vector field is bounded by the `ℓ¹` norm of its coefficients.** -/
theorem norm_evalVec_le (f : Trig d (Vec d)) (x : EuclideanSpace ℝ (Fin d)) :
    ‖evalVec f x‖ ≤ l1 f := norm_evalV_le f x

/-- The `(i, j)` entry of a matrix field, as a scalar trigonometric polynomial. -/
def entryPolyMat (R : Trig d (Mat d)) (i j : Fin d) : Trig d ℂ :=
  ⟨fun ξ => R ξ i j, mk_mem _ R fun ξ hξ => by rw [hξ, Matrix.zero_apply]⟩

lemma entryPolyMat_apply (R : Trig d (Mat d)) (i j : Fin d) (ξ : Freq d) :
    entryPolyMat R i j ξ = R ξ i j := rfl

/-- The evaluated matrix field. -/
noncomputable def evalMat (R : Trig d (Mat d)) (x : EuclideanSpace ℝ (Fin d)) : Mat d :=
  Matrix.of fun i j => eval (entryPolyMat R i j) x

lemma entryPolyMat_support_subset (R : Trig d (Mat d)) (i j : Fin d) :
    supportFinset (entryPolyMat R i j) ⊆ supportFinset R :=
  supportFinset_mono (f := R) (g := entryPolyMat R i j) fun ξ hξ => by
    change R ξ i j = 0
    rw [hξ, Matrix.zero_apply]

/-- The evaluated matrix field is the sum of its coefficients, each rotated by its phase. -/
lemma toEuclid_evalMat (R : Trig d (Mat d)) (x : EuclideanSpace ℝ (Fin d)) :
    toEuclid (evalMat R x) = ∑ ξ ∈ supportFinset R, phase ξ x • toEuclid (R ξ) := by
  have h : WithLp.ofLp (toEuclid (evalMat R x)) =
      fun p : Fin d × Fin d => ∑ ξ ∈ supportFinset R, phase ξ x * R ξ p.1 p.2 := by
    funext p
    show eval (entryPolyMat R p.1 p.2) x = _
    rw [eval_eq_sum (entryPolyMat R p.1 p.2) x (supportFinset R)
      (entryPolyMat_support_subset R p.1 p.2)]
    exact Finset.sum_congr rfl fun ξ _ => by rw [entryPolyMat_apply]; exact mul_comm _ _
  have h' : WithLp.ofLp (∑ ξ ∈ supportFinset R, phase ξ x • toEuclid (R ξ)) =
      fun p : Fin d × Fin d => ∑ ξ ∈ supportFinset R, phase ξ x * R ξ p.1 p.2 := by
    rw [WithLp.ofLp_sum]
    funext p
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun ξ _ => rfl
  refine PiLp.ext fun p => ?_
  exact (congrFun h p).trans (congrFun h' p).symm

/-- **The evaluated matrix field is bounded, in the Frobenius norm, by the `ℓ¹`-sum of the
Frobenius norms of its coefficients.** -/
theorem frob_evalMat_le (R : Trig d (Mat d)) (x : EuclideanSpace ℝ (Fin d)) :
    frob (evalMat R x) ≤ l1Frob R := by
  rw [frob_eq_norm, l1Frob, toEuclid_evalMat]
  calc ‖∑ ξ ∈ supportFinset R, phase ξ x • toEuclid (R ξ)‖ ≤
        ∑ ξ ∈ supportFinset R, ‖phase ξ x • toEuclid (R ξ)‖ := norm_sum_le _ _
    _ = ∑ ξ ∈ supportFinset R, frob (R ξ) := by
        exact Finset.sum_congr rfl fun ξ _ => by rw [norm_smul, norm_phase, one_mul, frob_eq_norm]

/-- **Stationary-phase gain for the evaluated field.** If the vector field `f` is supported at
frequencies `|ξ| ≥ μ > 0`, then at every point the evaluated matrix field `ℛ f` has Frobenius
norm at most `‖f‖_{ℓ¹} / (π μ)`. -/
theorem frob_evalMat_inverseDivergence_le (f : Trig d (Vec d)) {μ : ℝ} (hμ : 0 < μ)
    (hf : ∀ ξ ∈ supportFinset f, μ ≤ ‖freqReal ξ‖) (x : EuclideanSpace ℝ (Fin d)) :
    frob (evalMat (inverseDivergence f) x) ≤ (1 / π) * l1 f / μ :=
  (frob_evalMat_le _ x).trans (inverseDivergence_l1_estimate f hμ hf)

end EvalV

/-! ### Real-valued fields -/

section Real

open scoped ComplexConjugate

variable {d : ℕ}

/-- A scalar field is real-valued when `f̂(-ξ) = conj f̂(ξ)` for every `ξ`. -/
def IsReal (f : Trig d ℂ) : Prop := ∀ ξ, f (-ξ) = conj (f ξ)

/-- Entrywise complex conjugation of a vector. -/
def conjVec (v : Vec d) : Vec d := WithLp.toLp 2 fun i => conj (v i)

@[simp] lemma conjVec_apply (v : Vec d) (i : Fin d) : conjVec v i = starRingEnd ℂ (v i) := rfl

@[simp] lemma norm_conjVec (v : Vec d) : ‖conjVec v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [conjVec]

/-- A vector field is real-valued when `f̂(-ξ)` is the conjugate of `f̂(ξ)` for every `ξ`. -/
def IsRealVec (f : Trig d (Vec d)) : Prop := ∀ ξ, f (-ξ) = conjVec (f ξ)

/-- A matrix field is real-valued when its coefficients satisfy `R̂(-ξ) = conj R̂(ξ)`. -/
def IsRealMat (R : Trig d (Mat d)) : Prop := ∀ ξ, R (-ξ) = (R ξ).map conj

lemma freqReal_neg (ξ : Freq d) : freqReal (-ξ) = -freqReal ξ := by
  ext i
  simp

@[simp] lemma norm_freqReal_neg (ξ : Freq d) : ‖freqReal (-ξ)‖ = ‖freqReal ξ‖ := by
  rw [freqReal_neg, norm_neg]

/-- Complex conjugation commutes with the symbol, up to the sign of the frequency. -/
lemma intCast_neg_apply (ξ : Freq d) (i : Fin d) : ((-ξ) i : ℂ) = -((ξ i : ℂ)) := by simp

/-- Complex conjugation commutes with the symbol, up to the sign of the frequency. -/
lemma symGradCoeff_conj (ξ : Freq d) (v : Vec d) :
    symGradCoeff (-ξ) (conjVec v) = (symGradCoeff ξ v).map (starRingEnd ℂ) := by
  have hc : ∀ (r : ℝ), starRingEnd ℂ ((r : ℝ) : ℂ) = ((r : ℝ) : ℂ) :=
    fun r => Complex.conj_ofReal r
  ext i j
  simp only [Matrix.map_apply, symGradCoeff, norm_freqReal_neg, conjVec_apply]
  rw [intCast_neg_apply ξ i, intCast_neg_apply ξ j]
  have hc' : starRingEnd ℂ ((-Complex.I : ℂ) / ((2 * π * ‖freqReal ξ‖ ^ 2 : ℝ) : ℂ)) =
      (Complex.I : ℂ) / ((2 * π * ‖freqReal ξ‖ ^ 2 : ℝ) : ℂ) := by
    simp only [div_eq_mul_inv, map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_inv,
      Complex.conj_ofReal]
  rw [map_mul, hc', map_add, map_mul, map_mul]
  simp only [← Complex.ofReal_intCast, hc]
  ring

/-- **The inverse divergence of a real-valued field is real-valued.** -/
theorem inverseDivergence_real {f : Trig d (Vec d)} (hf : IsRealVec f) :
    IsRealMat (inverseDivergence f) := by
  intro ξ
  rw [inverseDivergence_apply, inverseDivergence_apply, hf ξ, symGradCoeff_conj]

/-- The divergence of a real-valued field is real-valued. -/
lemma divVec_real {f : Trig d (Vec d)} (hf : IsRealVec f) : IsReal (divVec f) := by
  intro ξ
  have hc : ∀ (r : ℝ), starRingEnd ℂ ((r : ℝ) : ℂ) = ((r : ℝ) : ℂ) :=
    fun r => Complex.conj_ofReal r
  have key : ∀ i, ((-ξ) i : ℂ) * conjVec (f ξ) i = -starRingEnd ℂ ((ξ i : ℂ) * f ξ i) := by
    intro i
    rw [conjVec_apply, intCast_neg_apply, map_mul, ← Complex.ofReal_intCast, hc]
    ring
  have hsum : (∑ i, ((-ξ) i : ℂ) * conjVec (f ξ) i) = -∑ i, starRingEnd ℂ ((ξ i : ℂ) * f ξ i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => key i
  rw [divVec_apply, divVec_apply, hf ξ, hsum, map_mul, map_sum]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofNat, hc]
  ring

/-- The components of a real-valued field are real-valued. -/
lemma entryPoly_real {f : Trig d (Vec d)} (hf : IsRealVec f) (j : Fin d) :
    IsReal (entryPoly f j) := by
  intro ξ
  rw [entryPoly_apply, entryPoly_apply, hf ξ]
  rfl

/-- Complex conjugation reverses the frequency. -/
lemma phase_conj (ξ : Freq d) (x : EuclideanSpace ℝ (Fin d)) : conj (phase ξ x) = phase (-ξ) x := by
  unfold phase
  rw [← Complex.exp_conj]
  have hsum : (∑ i, (-ξ) i * x i : ℝ) = -(∑ i, ξ i * x i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp
  rw [hsum]
  simp only [Complex.ofReal_neg, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Complex.conj_ofNat]
  ring

/-- **The evaluation of a real-valued field is real.** -/
theorem conj_eval {f : Trig d ℂ} (hf : IsReal f) (x : EuclideanSpace ℝ (Fin d)) :
    conj (eval f x) = eval f x := by
  have hconj : ∀ z : ℂ, conj (conj z) = z := fun z => by simp
  -- The summand `g η = f η * phase η x` vanishes off the support, and (by reality) off the
  -- image of the support under negation. Both sums can so be taken over their union.
  have key : ∀ (s t : Finset (Freq d)), s ⊆ t →
      (∀ η ∈ t, η ∉ s → f η * phase η x = 0) →
      (∑ η ∈ s, f η * phase η x) = ∑ η ∈ t, f η * phase η x := by
    intro s t hst h
    have hz : (∑ η ∈ t \ s, f η * phase η x) = 0 :=
      Finset.sum_eq_zero fun η hη => h η (Finset.mem_sdiff.1 hη).1 (Finset.mem_sdiff.1 hη).2
    rw [← Finset.sum_sdiff hst, hz, zero_add]
  have ht : supportFinset f ⊆ supportFinset f ∪
      (supportFinset f).map (Equiv.toEmbedding (Equiv.neg (Freq d))) :=
    (Finset.subset_union_left :
      supportFinset f ⊆ supportFinset f ∪
        (supportFinset f).map (Equiv.toEmbedding (Equiv.neg (Freq d))))
  have ht' : (supportFinset f).map (Equiv.toEmbedding (Equiv.neg (Freq d))) ⊆ supportFinset f ∪
      (supportFinset f).map (Equiv.toEmbedding (Equiv.neg (Freq d))) :=
    (Finset.subset_union_right :
      (supportFinset f).map (Equiv.toEmbedding (Equiv.neg (Freq d))) ⊆
        supportFinset f ∪ (supportFinset f).map (Equiv.toEmbedding (Equiv.neg (Freq d))))
  have hz1 : ∀ η ∈ supportFinset f ∪
      (supportFinset f).map (Equiv.toEmbedding (Equiv.neg (Freq d))),
      η ∉ supportFinset f → f η * phase η x = 0 := by
    intro η _ hη
    rw [coeff_zero f hη, zero_mul]
  have hz2 : ∀ η ∈ supportFinset f ∪
      (supportFinset f).map (Equiv.toEmbedding (Equiv.neg (Freq d))),
      η ∉ (supportFinset f).map (Equiv.toEmbedding (Equiv.neg (Freq d))) →
        f η * phase η x = 0 := by
    intro η _ hη
    have hz : f (Equiv.neg (Freq d) η) = 0 :=
      coeff_zero f (fun hmem =>
        hη (Finset.mem_map.2 ⟨Equiv.neg (Freq d) η, hmem, by simp⟩))
    have hz' : conj (f η) = 0 := by rw [← hf η]; exact hz
    have h0 : f η = 0 := by
      have h := congrArg (fun z : ℂ => conj z) hz'
      rw [hconj, map_zero] at h
      exact h
    rw [h0, zero_mul]
  rw [show eval f x = ∑ ξ ∈ supportFinset f, f ξ * phase ξ x from rfl, map_sum]
  simp_rw [map_mul]
  rw [Finset.sum_congr rfl (fun ξ (_ : ξ ∈ supportFinset f) => by
      rw [← hf ξ, phase_conj])]
  have hm : (∑ ξ ∈ supportFinset f, f (-ξ) * phase (-ξ) x) =
      ∑ η ∈ (supportFinset f).map (Equiv.toEmbedding (Equiv.neg (Freq d))),
        f η * phase η x :=
    (Finset.sum_map (supportFinset f) (Equiv.toEmbedding (Equiv.neg (Freq d)))
      (fun η => f η * phase η x)).symm
  rw [hm, key (supportFinset f) _ ht hz1]
  exact key _ _ ht' hz2

/-- The evaluated real-valued vector field is real-valued. -/
theorem conj_evalVec {f : Trig d (Vec d)} (hf : IsRealVec f) (x : EuclideanSpace ℝ (Fin d))
    (j : Fin d) : conj (evalVec f x j) = evalVec f x j := by
  rw [evalVec_apply]
  exact conj_eval (entryPoly_real hf j) x

end Real

/-! ### The exact size of the symbol -/

section Exact

open scoped ComplexConjugate

variable {d : ℕ}

/-- The complex pairing of an integer frequency vector with a complex vector. -/
def dotC (ξ : Freq d) (v : Vec d) : ℂ := ∑ i, (ξ i : ℂ) * v i

/-- `divVec f = 0` at a frequency is the vanishing of the complex pairing. -/
lemma divVec_apply_eq_zero_iff (f : Trig d (Vec d)) (ξ : Freq d) :
    (divVec f : Freq d → ℂ) ξ = 0 ↔ dotC ξ (f ξ) = 0 := by
  rw [divVec_apply, dotC]
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left
      (mul_ne_zero (by exact_mod_cast Real.two_pi_pos.ne') Complex.I_ne_zero)
  · intro h
    rw [h, mul_zero]

/-- Divergence-free in the pairing form is the same as `divVec f = 0`. -/
lemma divVec_eq_zero_iff (f : Trig d (Vec d)) :
    (divVec f : Freq d → ℂ) = 0 ↔ ∀ ξ, dotC ξ (f ξ) = 0 := by
  constructor
  · intro h ξ
    exact (divVec_apply_eq_zero_iff f ξ).1 (congrFun h ξ)
  · intro h
    funext ξ
    exact (divVec_apply_eq_zero_iff f ξ).2 (h ξ)

/-- Exact squared Frobenius norm of `a ⊗ v + v ⊗ a` for a real vector `a` and a complex
vector `v`: `2 |a|² |v|² + 2 |a · v|²`. -/
lemma frob_sq_add_tensor (a : Fin d → ℝ) (v : Vec d) (M : Mat d)
    (hM : ∀ i j, M i j = (a i : ℂ) * v j + v i * (a j : ℂ)) :
    frob M ^ 2 = 2 * (∑ i, a i * a i) * ‖v‖ ^ 2 + 2 * ‖∑ i, (a i : ℂ) * v i‖ ^ 2 := by
  have hnonneg : 0 ≤ ∑ p : Fin d × Fin d, ‖M p.1 p.2‖ ^ 2 :=
    Finset.sum_nonneg fun p _ => sq_nonneg _
  have e1 : ∀ i j : Fin d, ‖M i j‖ ^ 2 = ((a i : ℝ) * a i) * ‖v j‖ ^ 2 +
      ‖v i‖ ^ 2 * (a j * a j) + 2 * ((a i * v j) * starRingEnd ℂ (v i * (a j : ℂ))).re := by
    intro i j
    rw [hM i j, Complex.sq_norm, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_mul,
      Complex.normSq_ofReal, Complex.normSq_ofReal, ← Complex.sq_norm, ← Complex.sq_norm]
  have hc : (∑ p : Fin d × Fin d, (a p.1 * v p.2) * starRingEnd ℂ (v p.1 * (a p.2 : ℂ))) =
      (∑ i, starRingEnd ℂ ((a i : ℂ) * v i)) * (∑ j, (a j : ℂ) * v j) := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    simp only
    rw [Fintype.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
      ring
  have hc' : (∑ i, ∑ j, (a i * v j) * starRingEnd ℂ (v i * (a j : ℂ))) =
      (∑ i, starRingEnd ℂ ((a i : ℂ) * v i)) * (∑ j, (a j : ℂ) * v j) := by
    rw [← Fintype.sum_prod_type
      (fun p : Fin d × Fin d => (a p.1 * v p.2) * starRingEnd ℂ (v p.1 * (a p.2 : ℂ)))]
    exact hc
  have hc2 : (∑ i, starRingEnd ℂ ((a i : ℂ) * v i)) = starRingEnd ℂ (∑ i, (a i : ℂ) * v i) := by
    rw [map_sum]
  rw [frob, Real.sq_sqrt hnonneg]
  simp_rw [e1]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum]
  simp only [Fintype.sum_prod_type]
  rw [← Fintype.sum_mul_sum, ← Fintype.sum_mul_sum, ← norm_sq_vec, hc', hc2,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, ← Complex.sq_norm]
  ring

/-- **The exact Frobenius norm of the symbol.** For `ξ ≠ 0`,
`|ℛ̂(ξ) v|_F² = (|ξ|² |v|² + |ξ · v|²) / (2π² |ξ|⁴)`. -/
theorem frob_symGradCoeff_sq (ξ : Freq d) (v : Vec d) (hξ : ξ ≠ 0) :
    frob (symGradCoeff ξ v) ^ 2 =
      (‖v‖ ^ 2 * ‖freqReal ξ‖ ^ 2 + ‖dotC ξ v‖ ^ 2) / (2 * π ^ 2 * ‖freqReal ξ‖ ^ 4) := by
  have hr : 0 < ‖freqReal ξ‖ :=
    norm_pos_iff.mpr (fun h => hξ (freqReal_eq_zero_iff ξ |>.mp h))
  have hnorm : ‖(-Complex.I / ((2 * π * ‖freqReal ξ‖ ^ 2 : ℝ) : ℂ))‖ =
      1 / (2 * π * ‖freqReal ξ‖ ^ 2) := by
    rw [Complex.norm_div, norm_neg, Complex.norm_I,
      Complex.norm_of_nonneg (r := 2 * π * ‖freqReal ξ‖ ^ 2) (by positivity)]
  have hsplit : symGradCoeff ξ v =
      (-Complex.I / ((2 * π * ‖freqReal ξ‖ ^ 2 : ℝ) : ℂ)) •
        Matrix.of fun i j => (ξ i : ℂ) * v j + v i * (ξ j : ℂ) := rfl
  have hA : (∑ i, ((ξ i : ℝ) * (ξ i : ℝ))) = ‖freqReal ξ‖ ^ 2 := by
    rw [norm_sq_freqReal]
    exact Finset.sum_congr rfl fun i _ => (pow_two _).symm
  have hM : frob (Matrix.of fun i j => (ξ i : ℂ) * v j + v i * (ξ j : ℂ)) ^ 2 =
      2 * ‖freqReal ξ‖ ^ 2 * ‖v‖ ^ 2 + 2 * ‖dotC ξ v‖ ^ 2 := by
    have h : frob (Matrix.of fun i j => (ξ i : ℂ) * v j + v i * (ξ j : ℂ)) ^ 2 =
        2 * (∑ i, ((ξ i : ℝ) * (ξ i : ℝ))) * ‖v‖ ^ 2 + 2 * ‖∑ i, (ξ i : ℂ) * v i‖ ^ 2 :=
      frob_sq_add_tensor (fun i => (ξ i : ℝ)) v
        (Matrix.of fun i j => (ξ i : ℂ) * v j + v i * (ξ j : ℂ)) (fun i j => rfl)
    rw [hA] at h
    exact h
  rw [hsplit, frob_smul, mul_pow, hnorm, hM]
  have hA2 : (2 * π * ‖freqReal ξ‖ ^ 2 : ℝ) ≠ 0 := by positivity
  have hB : (2 * π ^ 2 * ‖freqReal ξ‖ ^ 4 : ℝ) ≠ 0 := by positivity
  field_simp [hA2, hB]

/-- For a coefficient orthogonal to its frequency the constant improves to `1/(√2 π |ξ|)`. -/
lemma frob_symGradCoeff_divfree (ξ : Freq d) (v : Vec d) (hξ : ξ ≠ 0) (hdiv : dotC ξ v = 0) :
    frob (symGradCoeff ξ v) ≤ ‖v‖ / (√2 * π * ‖freqReal ξ‖) := by
  have hr : 0 < ‖freqReal ξ‖ :=
    norm_pos_iff.mpr (fun h => hξ (freqReal_eq_zero_iff ξ |>.mp h))
  have hs2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h4 : ‖freqReal ξ‖ ^ 4 = ‖freqReal ξ‖ ^ 2 * ‖freqReal ξ‖ ^ 2 := by ring
  have h0 : ‖(0 : ℂ)‖ ^ 2 = 0 := by simp
  apply (sq_le_sq₀ (frob_nonneg _) (by positivity)).mp
  rw [frob_symGradCoeff_sq ξ v hξ, hdiv, h0, div_pow, mul_pow, mul_pow, hs2, h4]
  have hA2 : (2 * π ^ 2 * (‖freqReal ξ‖ ^ 2 * ‖freqReal ξ‖ ^ 2) : ℝ) ≠ 0 := by positivity
  have hB : (2 * π ^ 2 * ‖freqReal ξ‖ ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp [hA2, hB]
  all_goals ring_nf
  exact le_rfl

/-- The general constant `1/π` is attained, by a coefficient parallel to the frequency. -/
lemma frob_symGradCoeff_parallel (ξ : Freq d) (hξ : ξ ≠ 0) :
    frob (symGradCoeff ξ (WithLp.toLp 2 fun i => (ξ i : ℂ))) = 1 / π := by
  have hr : 0 < ‖freqReal ξ‖ :=
    norm_pos_iff.mpr (fun h => hξ (freqReal_eq_zero_iff ξ |>.mp h))
  have hdot : dotC ξ (WithLp.toLp 2 fun i => (ξ i : ℂ)) = ((‖freqReal ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [dotC, norm_sq_freqReal_c]
    exact Finset.sum_congr rfl fun i _ => (pow_two (ξ i : ℂ)).symm
  have hdotn : ‖dotC ξ (WithLp.toLp 2 fun i => (ξ i : ℂ))‖ ^ 2 = ‖freqReal ξ‖ ^ 4 := by
    rw [Complex.sq_norm, hdot, Complex.normSq_ofReal]
    ring
  have hna : ‖(WithLp.toLp 2 fun i => (ξ i : ℂ) : Vec d)‖ = ‖freqReal ξ‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [freqReal_apply, Complex.norm_intCast, Real.norm_eq_abs]
  have hsq := frob_symGradCoeff_sq ξ (WithLp.toLp 2 fun i => (ξ i : ℂ)) hξ
  rw [hna, hdotn] at hsq
  have h4 : ‖freqReal ξ‖ ^ 4 = ‖freqReal ξ‖ ^ 2 * ‖freqReal ξ‖ ^ 2 := by ring
  rw [h4] at hsq
  have hval : frob (symGradCoeff ξ (WithLp.toLp 2 fun i => (ξ i : ℂ))) ^ 2 = (1 / π) ^ 2 := by
    rw [hsq]
    have hA2 : (2 * π ^ 2 * (‖freqReal ξ‖ ^ 2 * ‖freqReal ξ‖ ^ 2) : ℝ) ≠ 0 := by positivity
    have hpi : (π : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp [hA2, hpi]
    all_goals ring
  have hpi : (0 : ℝ) ≤ 1 / π := one_div_nonneg.mpr Real.pi_pos.le
  apply le_antisymm
  · exact (sq_le_sq₀ (frob_nonneg _) hpi).1 (le_of_eq hval)
  · exact (sq_le_sq₀ hpi (frob_nonneg _)).1 (le_of_eq hval.symm)

/-- **Stationary-phase gain with the sharper constant on divergence-free fields.** If `f` is
supported at frequencies `|ξ| ≥ μ > 0` and `ξ · f̂(ξ) = 0` for every `ξ`, then the `ℓ¹`-sum of the
Frobenius norms of the coefficients of `ℛ f` is at most `‖f‖_{ℓ¹} / (√2 π μ)`. -/
theorem inverseDivergence_l1_estimate_divfree (f : Trig d (Vec d)) {μ : ℝ} (hμ : 0 < μ)
    (hf : ∀ ξ ∈ supportFinset f, μ ≤ ‖freqReal ξ‖)
    (hdiv : ∀ ξ, dotC ξ (f ξ) = 0) :
    l1Frob (inverseDivergence f) ≤ (1 / (√2 * π)) * l1 f / μ := by
  have hcoeff : ∀ ξ ∈ supportFinset f,
      frob ((inverseDivergence f : Freq d → Mat d) ξ) ≤ (1 / (√2 * π)) * ‖f ξ‖ / μ := by
    intro ξ hξ
    have h0 : ξ ≠ 0 := by
      intro h
      subst h
      have hle : μ ≤ ‖freqReal 0‖ := hf 0 hξ
      have hzero : freqReal (0 : Freq d) = 0 := (freqReal_eq_zero_iff (0 : Freq d)).2 rfl
      rw [hzero, norm_zero] at hle
      exact lt_irrefl 0 (lt_of_lt_of_le hμ hle)
    have hle : μ ≤ ‖freqReal ξ‖ := hf ξ hξ
    rw [inverseDivergence_apply]
    refine le_trans (frob_symGradCoeff_divfree ξ (f ξ) h0 (hdiv ξ)) ?_
    have hp2 : (0 : ℝ) < √2 * π := mul_pos (Real.sqrt_pos.2 (by norm_num)) Real.pi_pos
    have hp : (0 : ℝ) < √2 * π * μ := mul_pos hp2 hμ
    have hdiv' : (1 / (√2 * π)) * ‖f ξ‖ / μ = ‖f ξ‖ / (√2 * π * μ) := by
      rw [div_eq_div_iff (ne_of_gt hμ) (ne_of_gt hp)]
      field_simp
    have hr' : (0 : ℝ) < √2 * π * ‖freqReal ξ‖ := mul_pos hp2 (lt_of_lt_of_le hμ hle)
    rw [hdiv', div_le_div_iff₀ hr' hp]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity)) (norm_nonneg _)
  unfold l1Frob l1
  calc (∑ ξ ∈ supportFinset (inverseDivergence f), frob ((inverseDivergence f : Freq d → Mat d) ξ))
      = ∑ ξ ∈ supportFinset f, frob ((inverseDivergence f : Freq d → Mat d) ξ) :=
        Finset.sum_subset (supportFinset_inverseDivergence f)
          (fun ξ _ hξ => by rw [coeff_zero (inverseDivergence f) hξ, frob_zero])
    _ ≤ ∑ ξ ∈ supportFinset f, (1 / (√2 * π)) * ‖f ξ‖ / μ :=
        Finset.sum_le_sum fun ξ hξ => hcoeff ξ hξ
    _ = (1 / (√2 * π)) * (∑ ξ ∈ supportFinset f, ‖f ξ‖) / μ := by
        rw [← Finset.sum_div, ← Finset.mul_sum]

/-- The evaluated field on a divergence-free `f`: `‖(ℛ f)(x)‖_F ≤ ‖f‖_{ℓ¹} / (√2 π μ)`. -/
theorem frob_evalMat_inverseDivergence_le_divfree (f : Trig d (Vec d)) {μ : ℝ} (hμ : 0 < μ)
    (hf : ∀ ξ ∈ supportFinset f, μ ≤ ‖freqReal ξ‖)
    (hdiv : ∀ ξ, dotC ξ (f ξ) = 0) (x : EuclideanSpace ℝ (Fin d)) :
    frob (evalMat (inverseDivergence f) x) ≤ (1 / (√2 * π)) * l1 f / μ :=
  (frob_evalMat_le _ x).trans (inverseDivergence_l1_estimate_divfree f hμ hf hdiv)

/-- The symbol acting on a vector is a combination of `v` and `ξ`. -/
lemma symGradCoeff_mulVec (ξ : Freq d) (v w : Vec d) :
    WithLp.toLp 2 (Matrix.mulVec (symGradCoeff ξ v) (fun i => w i)) =
      (-Complex.I / ((2 * π * ‖freqReal ξ‖ ^ 2 : ℝ) : ℂ)) •
        ((∑ i, (ξ i : ℂ) * w i) • v +
          (∑ i, v i * w i) • (WithLp.toLp 2 fun i => (ξ i : ℂ))) := by
  refine PiLp.ext fun j => ?_
  simp only [Matrix.mulVec, dotProduct, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [show (∑ i, symGradCoeff ξ v j i * w i) =
      (∑ i, (((-Complex.I / ((2 * π * ‖freqReal ξ‖ ^ 2 : ℝ) : ℂ)) * ((ξ i : ℂ) * w i)) * v j +
        ((-Complex.I / ((2 * π * ‖freqReal ξ‖ ^ 2 : ℝ) : ℂ)) * (v i * w i)) * (ξ j : ℂ))) from
    Finset.sum_congr rfl fun i _ => by
      show symGradCoeff ξ v j i * w i = _
      rw [symGradCoeff]
      ring]
  rw [Finset.sum_add_distrib,
    show (∑ x, ((-Complex.I / ((2 * π * ‖freqReal ξ‖ ^ 2 : ℝ) : ℂ)) * ((ξ x : ℂ) * w x)) * v j) =
      ∑ x, (-Complex.I / ((2 * π * ‖freqReal ξ‖ ^ 2 : ℝ) : ℂ)) * (((ξ x : ℂ) * w x) * v j) from
      Finset.sum_congr rfl fun x _ => mul_assoc _ _ _,
    show (∑ x, ((-Complex.I / ((2 * π * ‖freqReal ξ‖ ^ 2 : ℝ) : ℂ)) * (v x * w x)) * (ξ j : ℂ)) =
      ∑ x, (-Complex.I / ((2 * π * ‖freqReal ξ‖ ^ 2 : ℝ) : ℂ)) * ((v x * w x) * (ξ j : ℂ)) from
      Finset.sum_congr rfl fun x _ => mul_assoc _ _ _,
    ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- **The symbol acting on a vector gains the factor `1/(π |ξ|)`.** -/
lemma norm_symGradCoeff_mulVec (ξ : Freq d) (v w : Vec d) (hξ : ξ ≠ 0) :
    ‖WithLp.toLp 2 (Matrix.mulVec (symGradCoeff ξ v) (fun i => w i))‖ ≤
      ‖v‖ / (π * ‖freqReal ξ‖) * ‖w‖ := by
  have hr : 0 < ‖freqReal ξ‖ :=
    norm_pos_iff.mpr (fun h => hξ (freqReal_eq_zero_iff ξ |>.mp h))
  have hna : ‖(WithLp.toLp 2 fun i => (ξ i : ℂ) : Vec d)‖ = ‖freqReal ξ‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [freqReal_apply, Complex.norm_intCast, Real.norm_eq_abs]
  have hnorm : ‖(-Complex.I / ((2 * π * ‖freqReal ξ‖ ^ 2 : ℝ) : ℂ))‖ =
      1 / (2 * π * ‖freqReal ξ‖ ^ 2) := by
    rw [Complex.norm_div, norm_neg, Complex.norm_I,
      Complex.norm_of_nonneg (r := 2 * π * ‖freqReal ξ‖ ^ 2) (by positivity)]
  have hn1 : ‖(∑ i, (ξ i : ℂ) * w i)‖ ≤ ‖freqReal ξ‖ * ‖w‖ := by
    have h1 : (∑ i, (ξ i : ℂ) * w i) = inner ℂ (WithLp.toLp 2 fun i => (ξ i : ℂ)) w := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, ← Complex.ofReal_intCast, Complex.conj_ofReal]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h1, ← hna]
    exact norm_inner_le_norm _ _
  have hconj : ∀ z : ℂ, starRingEnd ℂ (starRingEnd ℂ z) = z := fun z => by simp
  have hn2 : ‖(∑ i, v i * w i)‖ ≤ ‖v‖ * ‖w‖ := by
    have h2 : (∑ i, v i * w i) = inner ℂ (conjVec v) w := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conjVec_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [hconj]; exact mul_comm _ _
    rw [h2, ← norm_conjVec]
    exact norm_inner_le_norm _ _
  rw [symGradCoeff_mulVec, norm_smul]
  calc ‖(-Complex.I / ((2 * π * ‖freqReal ξ‖ ^ 2 : ℝ) : ℂ))‖ *
          ‖(∑ i, (ξ i : ℂ) * w i) • v + (∑ i, v i * w i) • WithLp.toLp 2 fun i => (ξ i : ℂ)‖ ≤
        ‖(-Complex.I / ((2 * π * ‖freqReal ξ‖ ^ 2 : ℝ) : ℂ))‖ *
          (‖(∑ i, (ξ i : ℂ) * w i) • v‖ + ‖(∑ i, v i * w i) • WithLp.toLp 2 fun i => (ξ i : ℂ)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    _ = ‖(-Complex.I / ((2 * π * ‖freqReal ξ‖ ^ 2 : ℝ) : ℂ))‖ *
          (‖(∑ i, (ξ i : ℂ) * w i)‖ * ‖v‖ + ‖(∑ i, v i * w i)‖ * ‖freqReal ξ‖) := by
      simp only [norm_smul]
      rw [hna]
    _ ≤ ‖(-Complex.I / ((2 * π * ‖freqReal ξ‖ ^ 2 : ℝ) : ℂ))‖ *
          ((‖freqReal ξ‖ * ‖w‖) * ‖v‖ + (‖v‖ * ‖w‖) * ‖freqReal ξ‖) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right hn1 (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hn2 (norm_nonneg _))) (norm_nonneg _)
    _ = ‖v‖ / (π * ‖freqReal ξ‖) * ‖w‖ := by
      rw [hnorm]
      field_simp [Real.pi_ne_zero, ne_of_gt hr, pow_ne_zero 2 (ne_of_gt hr)]
      all_goals ring

/-- **Stationary-phase gain in the operator norm.** The matrix `ℛ̂(ξ) v`, acting on `ℂ^d`, has
operator norm at most `|v| / (π |ξ|)`. -/
theorem opNorm_symGradCoeff (ξ : Freq d) (v : Vec d) (hξ : ξ ≠ 0) :
    ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (symGradCoeff ξ v)‖ ≤
      ‖v‖ / (π * ‖freqReal ξ‖) := by
  have hC : (0 : ℝ) ≤ ‖v‖ / (π * ‖freqReal ξ‖) := by positivity
  refine ContinuousLinearMap.opNorm_le_bound
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (symGradCoeff ξ v)) hC ?_
  intro w
  change ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (symGradCoeff ξ v)
    (WithLp.toLp 2 (fun i => w i))‖ ≤ ‖v‖ / (π * ‖freqReal ξ‖) * ‖w‖
  rw [Matrix.toEuclideanCLM_toLp _ _]
  exact norm_symGradCoeff_mulVec ξ v w hξ

end Exact

/-! ### The evaluated field and its divergence -/

section EvalVecDeriv

variable {d : ℕ}

/-- Two phases can be swapped in a double scalar product. -/
lemma smul_exp_swap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (A B : ℂ) (u : V) :
    Complex.exp A • (Complex.exp B • u) = Complex.exp B • (Complex.exp A • u) := by
  rw [smul_smul, smul_smul]
  exact congrArg (fun c : ℂ => c • u) (mul_comm _ _)

/-- **The formal derivative is the partial derivative** (in any complex normed space `V`). Along
the `i`-th coordinate line through `x`, the evaluated polynomial `evalV f` has derivative
`evalV (∂_i f)`. -/
theorem hasDerivAt_evalV_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (f : Trig d V) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (t : ℝ) :
    HasDerivAt (𝕜 := ℝ) (fun s => evalV f (x + s • EuclideanSpace.single i (1 : ℝ)))
      (evalV (deriv i f) (x + t • EuclideanSpace.single i (1 : ℝ))) t := by
  have heq : ∀ s : ℝ,
      evalV f (x + s • EuclideanSpace.single i (1 : ℝ)) =
        ∑ ξ ∈ supportFinset f,
          (fun (s : ℝ) =>
            Complex.exp ((2 * π * Complex.I * (ξ i : ℂ)) * (s : ℂ)) •
              (Complex.exp (2 * π * Complex.I * ((∑ j, ξ j * x j : ℝ) : ℂ)) • f ξ)) s := by
    intro s
    rw [evalV]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    simp only [phase, dot_add_single x i s ξ]
    have h1 : ((∑ j, ξ j * x j + s * (ξ i : ℝ) : ℝ) : ℂ) =
        ((∑ j, ξ j * x j : ℝ) : ℂ) + (s : ℂ) * (ξ i : ℂ) := by simp
    rw [h1]
    have h2 : 2 * π * Complex.I * (((∑ j, ξ j * x j : ℝ) : ℂ) + (s : ℂ) * (ξ i : ℂ)) =
        2 * π * Complex.I * ((∑ j, ξ j * x j : ℝ) : ℂ) +
          (2 * π * Complex.I * (ξ i : ℂ)) * (s : ℂ) := by ring
    rw [h2, Complex.exp_add, mul_smul, smul_exp_swap]
  have hval : evalV (deriv i f) (x + t • EuclideanSpace.single i (1 : ℝ)) =
      ∑ ξ ∈ supportFinset f,
        (Complex.exp ((2 * π * Complex.I * (ξ i : ℂ)) * (t : ℂ)) * (2 * π * Complex.I * (ξ i : ℂ))) •
          (Complex.exp (2 * π * Complex.I * ((∑ j, ξ j * x j : ℝ) : ℂ)) • f ξ) := by
    rw [evalV_eq_sum (deriv i f) _ (supportFinset f) (supportFinset_deriv i f)]
    simp only [deriv_apply]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    simp only [phase, dot_add_single x i t ξ]
    have h1 : ((∑ j, ξ j * x j + t * (ξ i : ℝ) : ℝ) : ℂ) =
        ((∑ j, ξ j * x j : ℝ) : ℂ) + (t : ℂ) * (ξ i : ℂ) := by simp
    rw [h1]
    have h2 : 2 * π * Complex.I * (((∑ j, ξ j * x j : ℝ) : ℂ) + (t : ℂ) * (ξ i : ℂ)) =
        2 * π * Complex.I * ((∑ j, ξ j * x j : ℝ) : ℂ) +
          (2 * π * Complex.I * (ξ i : ℂ)) * (t : ℂ) := by ring
    rw [h2, ← mul_smul, ← mul_smul]
    have hs : (Complex.exp ((2 * π * Complex.I * (ξ i : ℂ)) * (t : ℂ)) * (2 * π * Complex.I * (ξ i : ℂ))) *
        Complex.exp (2 * π * Complex.I * ((∑ j, ξ j * x j : ℝ) : ℂ)) =
        (Complex.exp ((2 * π * Complex.I * (ξ i : ℂ)) * (t : ℂ)) *
            Complex.exp (2 * π * Complex.I * ((∑ j, ξ j * x j : ℝ) : ℂ))) * (2 * π * Complex.I * (ξ i : ℂ)) := by
      ring
    rw [hs, ← Complex.exp_add]
    apply congrArg (fun z : ℂ => z • f ξ)
    ring
  simp only [heq]
  rw [hval]
  exact HasDerivAt.fun_sum
    (A := fun (ξ : Freq d) (s : ℝ) =>
      Complex.exp ((2 * π * Complex.I * (ξ i : ℂ)) * (s : ℂ)) •
        (Complex.exp (2 * π * Complex.I * ((∑ j, ξ j * x j : ℝ) : ℂ)) • f ξ))
    (A' := fun (ξ : Freq d) =>
      (Complex.exp ((2 * π * Complex.I * (ξ i : ℂ)) * (t : ℂ)) * (2 * π * Complex.I * (ξ i : ℂ))) •
        (Complex.exp (2 * π * Complex.I * ((∑ j, ξ j * x j : ℝ) : ℂ)) • f ξ))
    (x := t) (u := supportFinset f)
    (fun ξ _ => (hasDerivAt_exp_line (2 * π * Complex.I * (ξ i : ℂ)) t).smul_const _)

/-- **The formal derivative of a vector field is the partial derivative of the evaluated
vector field.** -/
theorem hasDerivAt_evalVec_line (f : Trig d (Vec d)) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d)
    (t : ℝ) :
    HasDerivAt (𝕜 := ℝ) (fun s => evalVec f (x + s • EuclideanSpace.single i (1 : ℝ)))
      (evalVec (deriv i f) (x + t • EuclideanSpace.single i (1 : ℝ))) t :=
  hasDerivAt_evalV_line f x i t

/-- The `i`-th column of a matrix field, as a vector field. -/
def colPoly (R : Trig d (Mat d)) (i : Fin d) : Trig d (Vec d) :=
  ⟨fun ξ => WithLp.toLp 2 fun j => R ξ i j,
    mk_mem_toLp _ R fun ξ hξ j => by rw [hξ, Matrix.zero_apply]⟩

lemma colPoly_apply (R : Trig d (Mat d)) (i : Fin d) (ξ : Freq d) (j : Fin d) :
    colPoly R i ξ j = R ξ i j := rfl

lemma deriv_entryPoly_colPoly (R : Trig d (Mat d)) (i j : Fin d) (ξ : Freq d) :
    deriv i (entryPoly (colPoly R i) j) ξ = (2 * π * Complex.I * (ξ i : ℂ)) * R ξ i j := by
  rw [deriv_apply, smul_eq_mul, entryPoly_apply, colPoly_apply]

/-- The `j`-th component of the evaluated divergence is the sum over `i` of the `i`-th partial
derivatives of the `i`-th column of the evaluated matrix field. -/
lemma evalVec_divMat_apply (R : Trig d (Mat d)) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    evalVec (divMat R) x j = ∑ i, eval (deriv i (entryPoly (colPoly R i) j)) x := by
  have hsub : ∀ i : Fin d, supportFinset (entryPoly (colPoly R i) j) ⊆ supportFinset R := by
    intro i
    exact supportFinset_mono (f := R) (g := entryPoly (colPoly R i) j)
      fun ξ hξ => by
        change R ξ i j = 0
        rw [hξ, Matrix.zero_apply]
  have hrhs : ∀ i : Fin d, eval (deriv i (entryPoly (colPoly R i) j)) x =
      ∑ ξ ∈ supportFinset R, (2 * π * Complex.I * (ξ i : ℂ)) * R ξ i j * phase ξ x := by
    intro i
    rw [eval_eq_evalV,
      evalV_eq_sum _ _ (supportFinset R)
        (Finset.Subset.trans (supportFinset_deriv i (entryPoly (colPoly R i) j)) (hsub i))]
    simp only [smul_eq_mul]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [deriv_entryPoly_colPoly]
    exact mul_comm _ _
  have hsub' : supportFinset (entryPoly (divMat R) j) ⊆ supportFinset R :=
    supportFinset_mono (f := R) (g := entryPoly (divMat R) j)
      fun ξ hξ => by
        rw [show (entryPoly (divMat R) j : Freq d → ℂ) ξ = (divMat R : Freq d → Vec d) ξ j from
            rfl, divMat_apply, hξ]
        simp
  rw [evalVec_apply, eval_eq_evalV, evalV_eq_sum _ _ (supportFinset R) hsub']
  simp only [smul_eq_mul, hrhs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [entryPoly_apply, divMat_apply, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The divergence of the evaluated matrix field is the evaluation of `divMat`.** The
divergence at `x`, read componentwise as the sum `∑ i, ∂_i u_i(x)` of the directional derivatives
of the columns `u_i(y) = evalVec (colPoly R i) y`, equals `evalVec (divMat R) x`. -/
theorem hasDerivAt_div_evalMat (R : Trig d (Mat d)) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    HasDerivAt (𝕜 := ℝ)
      (fun s => ∑ i, evalVec (colPoly R i) (x + s • EuclideanSpace.single i (1 : ℝ)) j)
      (evalVec (divMat R) x j) 0 := by
  rw [evalVec_divMat_apply R x j]
  simp only [evalVec_apply]
  exact HasDerivAt.fun_sum
    (A := fun (i : Fin d) (s : ℝ) =>
      eval (entryPoly (colPoly R i) j) (x + s • EuclideanSpace.single i (1 : ℝ)))
    (A' := fun (i : Fin d) => eval (deriv i (entryPoly (colPoly R i) j)) x)
    (x := 0) (u := Finset.univ) fun i _ => by simpa using hasDerivAt_eval_line _ x i 0

/-- **The coefficient identity `div ℛ f = f` is an identity of the evaluated fields.** -/
theorem evalVec_div_inverseDivergence (f : Trig d (Vec d)) (hf : f 0 = 0)
    (hdiv : (divVec f : Freq d → ℂ) = 0) (x : EuclideanSpace ℝ (Fin d)) :
    evalVec (divMat (inverseDivergence f)) x = evalVec f x := by
  have hsub : supportFinset (divMat (inverseDivergence f)) ⊆ supportFinset f :=
    Finset.Subset.trans
      (supportFinset_mono (f := inverseDivergence f) (g := divMat (inverseDivergence f))
        fun ξ hξ => by
          refine PiLp.ext fun j => ?_
          rw [divMat_apply, hξ]
          simp)
      (supportFinset_inverseDivergence f)
  rw [evalVec, evalVec, evalV_eq_sum _ _ (supportFinset f) hsub,
    evalV_eq_sum f _ (supportFinset f) (Finset.Subset.refl _)]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [show (divMat (inverseDivergence f) : Freq d → Vec d) ξ = (f : Freq d → Vec d) ξ from
    congrFun (div_inverseDivergence_eq f hf hdiv) ξ]

end EvalVecDeriv

/-! ### Audit -/

#print axioms Unification.ConvexIntegration.InverseDivergence.inverseDivergence_transpose
#print axioms Unification.ConvexIntegration.InverseDivergence.inverseDivergence_traceless
#print axioms Unification.ConvexIntegration.InverseDivergence.div_inverseDivergence
#print axioms Unification.ConvexIntegration.InverseDivergence.div_inverseDivergence_eq
#print axioms Unification.ConvexIntegration.InverseDivergence.inverseDivergence_l1_estimate
#print axioms Unification.ConvexIntegration.InverseDivergence.eval_periodic
#print axioms Unification.ConvexIntegration.InverseDivergence.hasDerivAt_eval_line
#print axioms Unification.ConvexIntegration.InverseDivergence.norm_eval_le
#print axioms Unification.ConvexIntegration.InverseDivergence.norm_evalVec_le
#print axioms Unification.ConvexIntegration.InverseDivergence.frob_evalMat_le
#print axioms Unification.ConvexIntegration.InverseDivergence.frob_evalMat_inverseDivergence_le
#print axioms Unification.ConvexIntegration.InverseDivergence.inverseDivergence_real
#print axioms Unification.ConvexIntegration.InverseDivergence.divVec_real
#print axioms Unification.ConvexIntegration.InverseDivergence.conj_eval
#print axioms Unification.ConvexIntegration.InverseDivergence.frob_symGradCoeff_sq
#print axioms Unification.ConvexIntegration.InverseDivergence.inverseDivergence_l1_estimate_divfree
#print axioms Unification.ConvexIntegration.InverseDivergence.opNorm_symGradCoeff
#print axioms Unification.ConvexIntegration.InverseDivergence.hasDerivAt_evalV_line
#print axioms Unification.ConvexIntegration.InverseDivergence.hasDerivAt_evalVec_line
#print axioms Unification.ConvexIntegration.InverseDivergence.hasDerivAt_div_evalMat
#print axioms Unification.ConvexIntegration.InverseDivergence.evalVec_div_inverseDivergence
#print axioms Unification.ConvexIntegration.InverseDivergence.frob_symGradCoeff_parallel
#print axioms Unification.ConvexIntegration.InverseDivergence.frob_symGradCoeff_divfree
#print axioms Unification.ConvexIntegration.InverseDivergence.frob_evalMat_inverseDivergence_le_divfree
#print axioms Unification.ConvexIntegration.InverseDivergence.conj_evalVec
#print axioms Unification.ConvexIntegration.InverseDivergence.divVec_eq_zero_iff
#print axioms Unification.ConvexIntegration.InverseDivergence.evalV_periodic

end Unification.ConvexIntegration.InverseDivergence
