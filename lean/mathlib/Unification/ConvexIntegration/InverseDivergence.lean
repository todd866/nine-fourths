import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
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

/-! ### Audit -/

#print axioms Unification.ConvexIntegration.InverseDivergence.inverseDivergence_transpose
#print axioms Unification.ConvexIntegration.InverseDivergence.inverseDivergence_traceless
#print axioms Unification.ConvexIntegration.InverseDivergence.div_inverseDivergence
#print axioms Unification.ConvexIntegration.InverseDivergence.div_inverseDivergence_eq
#print axioms Unification.ConvexIntegration.InverseDivergence.inverseDivergence_l1_estimate
#print axioms Unification.ConvexIntegration.InverseDivergence.eval_periodic
#print axioms Unification.ConvexIntegration.InverseDivergence.hasDerivAt_eval_line

end Unification.ConvexIntegration.InverseDivergence
