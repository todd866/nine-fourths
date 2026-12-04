/-
CI1 — Beltrami fields as finite Fourier sums (blueprint item CI1 of
`turbulence-ninefourths/docs/CONVEX_INTEGRATION_BLUEPRINT.md`).

Bridges:
- De Lellis, C. and Szekelyhidi, L. Jr. (2013), "Dissipative continuous Euler flows",
  Invent. Math. 193, 377–407, doi 10.1007/s00222-012-0429-9. Section 3 of this paper builds the
  perturbation of one convex-integration step from Beltrami plane waves `B e^{i k·x}`; the
  identities proved here (reality, divergence-freeness, `curl W = λ W`, stationary Euler) are
  the elementary properties of those waves that the paper uses.
- Isett, P., arXiv:1608.08301 (the full threshold 1/3).
- Buckmaster, De Lellis, Szekelyhidi and Vicol, arXiv:1701.08678.
- Brue and De Lellis, arXiv:2207.06301 (forced Navier–Stokes).

What is proved. The blueprint asks for finite Fourier sums on `T³` over a `Finset` of nonzero
integer vectors `k` with `|k| = λ`: for complex vectors `B_k` with `k·B_k = 0`, `i k×B_k = λ B_k`
and `B_{-k} = conj B_k`, the field `W(x) = ∑ a_k B_k e^{i k·x}` with `a_{-k} = conj a_k` is real,
divergence-free, Beltrami (`curl W = λ W`) and a stationary Euler solution
`div (W⊗W) = ∇(|W|²/2)`. All of that is proved: the data are `BeltramiModes`, the conclusion is
`beltrami_field_stationary_euler`.

Realisation, which is a change of surface only:
- The torus. With the blueprint's literal exponent `e^{i k·x}` for integer `k`, the plane waves
  are periodic with periods in `2πℤ³`, not `ℤ³`. So `T³` is realised as `(ℝ/2πℤ)³`: the field is
  a field on `ℝ³` that is periodic with every period `x ↦ x + 2π m`, `m ∈ ℤ³` (`periodic_field`),
  and descends to the torus. The differential identities hold on `ℝ³`, hence pointwise on the
  torus. No manifold structure on the quotient is used.
- Derivatives are the coordinate partial derivatives of a finite sum ("multiplication by
  `i k`"), defined as directional derivatives (`pderiv`). The divergence, curl, gradient and
  tensor divergence (`divergence`, `curl`, `grad`, `divTensor`) are defined from them in this
  file; this Mathlib has no such definitions.
- Reality, divergence-freeness, smoothness and periodicity hold in every dimension (`d`); the
  curl and the Euler identity are three-dimensional (`Fin 3`), because the cross product is.
- The general Euler lemma `divTensor_sq_eq_grad` is stated for any `C¹` field with
  `curl W = λ W` and `divergence W = 0`. For the Fourier field both are proved; and the
  hypothesis `k·B_k = 0` on the modes is itself implied by `i k×B_k = λ B_k` when `λ ≠ 0`
  (`dotProduct_eq_zero_of_beltrami`).

Nothing is assumed. `BeltramiModes.ofWave` shows the data are satisfiable (one wave and its
conjugate), and `axial` is a concrete instance whose field does not vanish.
-/
import Mathlib

open Matrix

open scoped ComplexConjugate

namespace ConvexIntegration.Beltrami

/-! ### Partial derivatives of fields on `ℝ^d` -/

section Calculus

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The `i`-th partial derivative of a field on `ℝ^d`: the directional derivative in the
direction of the `i`-th coordinate axis. -/
noncomputable def pderiv (i : Fin d) (f : (Fin d → ℝ) → F) (x : Fin d → ℝ) : F :=
  fderiv ℝ f x (Pi.single i 1)

theorem pderiv_of_hasFDerivAt {f : (Fin d → ℝ) → F} {f' : (Fin d → ℝ) →L[ℝ] F}
    {x : Fin d → ℝ} (h : HasFDerivAt f f' x) (i : Fin d) :
    pderiv i f x = f' (Pi.single i 1) := by
  unfold pderiv
  rw [h.fderiv]

theorem pderiv_congr {f g : (Fin d → ℝ) → F} (h : f = g) (i : Fin d) (x : Fin d → ℝ) :
    pderiv i f x = pderiv i g x := by
  rw [h]

/-- Product rule for partial derivatives of scalar fields. -/
theorem pderiv_mul {f g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin d) :
    pderiv i (fun y => f y * g y) x = f x * pderiv i g x + g x * pderiv i f x := by
  have h : HasFDerivAt (fun y => f y * g y)
      (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x := hf.hasFDerivAt.mul hg.hasFDerivAt
  rw [pderiv_of_hasFDerivAt h i]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, pderiv]

/-- The partial derivatives of the real part of a complex field are the real parts of its
partial derivatives. -/
theorem pderiv_re {f : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ}
    (h : ∀ y, f y = (g y).re) (hg : DifferentiableAt ℝ g x) (i : Fin d) :
    pderiv i f x = (pderiv i g x).re := by
  have h' : pderiv i (fun y => Complex.reCLM (g y)) x = Complex.reCLM (pderiv i g x) :=
    pderiv_of_hasFDerivAt (Complex.reCLM.hasFDerivAt.comp x hg.hasFDerivAt) i
  calc pderiv i f x = Complex.reCLM (pderiv i g x) := by
        rw [← h', pderiv_congr (g := fun y => Complex.reCLM (g y)) (funext h)]
    _ = (pderiv i g x).re := by simp

/-- A finite sum of continuous linear maps is applied summand by summand. -/
theorem clm_sum_apply {ι : Type*} (s : Finset ι) (f : ι → (Fin d → ℝ) →L[ℝ] F)
    (v : Fin d → ℝ) : (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, _root_.add_apply, ih]

/-- Partial derivatives commute with finite sums. -/
theorem pderiv_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin d → ℝ) → F)
    (x : Fin d → ℝ) (i : Fin d) (hd : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) :
    pderiv i (fun y => ∑ k ∈ s, f k y) x = ∑ k ∈ s, pderiv i (f k) x := by
  rw [pderiv_of_hasFDerivAt (HasFDerivAt.fun_sum fun k hk => (hd k hk).hasFDerivAt) i,
    clm_sum_apply]
  exact Finset.sum_congr rfl fun k hk => (pderiv_of_hasFDerivAt (hd k hk).hasFDerivAt i).symm

/-- Partial derivative of half a scalar field. -/
theorem pderiv_halve {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin d) :
    pderiv i (fun y => f y / 2) x = pderiv i f x / 2 := by
  rw [pderiv_congr (g := fun y => (1 / 2 : ℝ) * f y) (funext fun y => by ring),
    pderiv_of_hasFDerivAt (hf.hasFDerivAt.const_mul (1 / 2 : ℝ)) i, pderiv]
  simp only [_root_.smul_apply, smul_eq_mul]
  ring

/-- The real vector with the coordinates of the integer vector `k`. -/
def toR (k : Fin d → ℤ) : Fin d → ℝ := fun i => (k i : ℝ)

/-- The complex vector with the coordinates of the integer vector `k`. -/
def toC (k : Fin d → ℤ) : Fin d → ℂ := fun i => (k i : ℂ)

@[simp] theorem toR_apply (k : Fin d → ℤ) (i : Fin d) : toR k i = (k i : ℝ) := rfl

@[simp] theorem toC_apply (k : Fin d → ℤ) (i : Fin d) : toC k i = (k i : ℂ) := rfl

@[simp] theorem toR_neg (k : Fin d → ℤ) : toR (-k) = -(toR k) := by
  funext i
  simp [toR]

@[simp] theorem toC_neg (k : Fin d → ℤ) : toC (-k) = -(toC k) := by
  funext i
  simp [toC]

/-- The dot product with `k`, as a continuous linear map with values in `ℂ`. -/
noncomputable def dotpCLM (k : Fin d → ℤ) : (Fin d → ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM ∘L ∑ i, (toR k i) • (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ)

@[simp] theorem dotpCLM_apply (k : Fin d → ℤ) (x : Fin d → ℝ) :
    dotpCLM k x = ((toR k ⬝ᵥ x : ℝ) : ℂ) := by
  simp [dotpCLM, dotProduct]

theorem dotpCLM_single (k : Fin d → ℤ) (i : Fin d) : dotpCLM k (Pi.single i 1) = (k i : ℂ) := by
  rw [dotpCLM_apply, dotProduct_single, mul_one]
  exact_mod_cast rfl

theorem hasFDerivAt_dotProduct (k : Fin d → ℤ) (x : Fin d → ℝ) :
    HasFDerivAt (fun y => ((toR k ⬝ᵥ y : ℝ) : ℂ)) (dotpCLM k) x :=
  (dotpCLM k).hasFDerivAt.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => (dotpCLM_apply k y).symm)

theorem contDiff_dotProduct (k : Fin d → ℤ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun (x : Fin d → ℝ) => ((toR k ⬝ᵥ x : ℝ) : ℂ)) := by
  have h1 : ContDiff ℝ n (fun (x : Fin d → ℝ) => ∑ i : Fin d, (k i : ℝ) * x i) :=
    ContDiff.sum (f := fun (i : Fin d) (x : Fin d → ℝ) => (k i : ℝ) * x i)
      (fun i _ => contDiff_const.mul (contDiff_apply ℝ (fun _ => ℝ) i))
  have h2 : ContDiff ℝ n (fun (x : Fin d → ℝ) => toR k ⬝ᵥ x) := h1
  exact Complex.ofRealCLM.contDiff.comp h2

/-- A nonzero integer vector is not equal to its negative. -/
theorem neg_ne_self_vec {k : Fin d → ℤ} (hk : k ≠ 0) : (-k : Fin d → ℤ) ≠ k := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
  intro h
  apply hi
  have h1 : (-k : Fin d → ℤ) i = k i := by rw [h]
  rw [Pi.neg_apply] at h1
  simp only [Pi.zero_apply]
  linarith [h1]

end Calculus

/-! ### Plane waves -/

section Waves

variable {d : ℕ}

/-- The plane wave `x ↦ c e^{i k·x}` for an integer frequency `k` and complex amplitude `c`. -/
noncomputable def mode (k : Fin d → ℤ) (c : ℂ) (x : Fin d → ℝ) : ℂ :=
  c * Complex.exp (Complex.I * ((toR k ⬝ᵥ x : ℝ) : ℂ))

theorem hasFDerivAt_mode (k : Fin d → ℤ) (c : ℂ) (x : Fin d → ℝ) :
    HasFDerivAt (mode k c)
      (c • Complex.exp (Complex.I * ((toR k ⬝ᵥ x : ℝ) : ℂ)) • (Complex.I • dotpCLM k)) x := by
  show HasFDerivAt (fun y => c * Complex.exp (Complex.I * ((toR k ⬝ᵥ y : ℝ) : ℂ))) _ x
  exact ((hasFDerivAt_dotProduct k x).const_smul Complex.I).cexp.const_mul c

theorem contDiff_mode (k : Fin d → ℤ) (c : ℂ) {n : WithTop ℕ∞} : ContDiff ℝ n (mode k c) := by
  have h1 : ContDiff ℝ n (fun x => ((toR k ⬝ᵥ x : ℝ) : ℂ)) := contDiff_dotProduct k
  have h2 : ContDiff ℝ n (fun x => Complex.I * ((toR k ⬝ᵥ x : ℝ) : ℂ)) :=
    ContDiff.const_smul Complex.I h1
  have h3 : ContDiff ℝ n (fun x => Complex.exp (Complex.I * ((toR k ⬝ᵥ x : ℝ) : ℂ))) := h2.cexp
  exact contDiff_const.mul h3

/-- Differentiation acts on a plane wave as multiplication by `i k`:
`∂_j (c e^{i k·x}) = i k_j c e^{i k·x}`. -/
theorem pderiv_mode (k : Fin d → ℤ) (c : ℂ) (j : Fin d) (x : Fin d → ℝ) :
    pderiv j (mode k c) x =
      c * Complex.exp (Complex.I * ((toR k ⬝ᵥ x : ℝ) : ℂ)) * (Complex.I * (k j : ℂ)) := by
  rw [pderiv_of_hasFDerivAt (hasFDerivAt_mode k c x) j]
  simp only [_root_.smul_apply, smul_eq_mul, dotpCLM_single]
  ring

/-- The conjugate of the wave of frequency `k` is the wave of frequency `-k`. -/
theorem conj_mode (k : Fin d → ℤ) (c : ℂ) (x : Fin d → ℝ) :
    conj (mode k c x) = mode (-k) (conj c) x := by
  have hn : -Complex.I * ((toR k ⬝ᵥ x : ℝ) : ℂ) =
      -(Complex.I * ((toR k ⬝ᵥ x : ℝ) : ℂ)) := by ring
  have hn' : Complex.I * (-((toR k ⬝ᵥ x : ℝ) : ℂ)) =
      -(Complex.I * ((toR k ⬝ᵥ x : ℝ) : ℂ)) := by ring
  simp only [mode, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, toR_neg,
    neg_dotProduct, Complex.conj_ofReal, Complex.ofReal_neg, hn, hn']

/-- A plane wave is periodic with every period in `2πℤ^d`. -/
theorem mode_periodic (k : Fin d → ℤ) (c : ℂ) (m : Fin d → ℤ) (x : Fin d → ℝ) :
    mode k c (x + fun i => 2 * Real.pi * (m i : ℝ)) = mode k c x := by
  have h3 : ∀ v : Fin d → ℝ, toR k ⬝ᵥ v = ∑ i, (k i : ℝ) * v i := fun v => by simp [dotProduct]
  have h5 : ((k ⬝ᵥ m : ℤ) : ℝ) = ∑ i, (k i : ℝ) * (m i : ℝ) := by
    simp only [dotProduct]
    norm_cast
  have hP : (toR k ⬝ᵥ (fun i => 2 * Real.pi * (m i : ℝ))) =
      ((2 * Real.pi * ((k ⬝ᵥ m : ℤ) : ℝ)) : ℝ) := by
    rw [h3, h5, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : Complex.exp (Complex.I * ((2 * Real.pi * ((k ⬝ᵥ m : ℤ) : ℝ)) : ℝ)) = 1 := by
    refine (Complex.exp_eq_one_iff).2 ⟨k ⬝ᵥ m, ?_⟩
    push_cast
    ring
  have h7 : Complex.I * ((toR k ⬝ᵥ x + (2 * Real.pi * ((k ⬝ᵥ m : ℤ) : ℝ)) : ℝ) : ℂ) =
      Complex.I * ((toR k ⬝ᵥ x : ℝ) : ℂ) +
        Complex.I * ((2 * Real.pi * ((k ⬝ᵥ m : ℤ) : ℝ)) : ℝ) := by
    rw [Complex.ofReal_add]
    ring
  simp only [mode, dotProduct_add, hP]
  rw [h7, Complex.exp_add, h2, mul_one]

end Waves

/-! ### Finite Fourier sums -/

section Sums

/-- Data of a finite Fourier sum `∑_{k ∈ K} a_k B_k e^{i k·x}` with Hermitian symmetry.

`K` is a finite set of nonzero integer frequencies, closed under `k ↦ -k`; `B_k` is a complex
vector orthogonal to `k`; `B_{-k}` and `a_{-k}` are the conjugates of `B_k` and `a_k`.
Source: De Lellis–Szekelyhidi (2013), section 3 (Beltrami plane waves), as prescribed by
blueprint item CI1. -/
structure FourierModes (d : ℕ) where
  /-- The finite set of frequencies. -/
  K : Finset (Fin d → ℤ)
  /-- The complex amplitude vectors `B_k`. -/
  B : (Fin d → ℤ) → (Fin d → ℂ)
  /-- The complex scalar coefficients `a_k`. -/
  a : (Fin d → ℤ) → ℂ
  hK_ne_zero : ∀ k ∈ K, k ≠ 0
  hK_symm : ∀ k ∈ K, -k ∈ K
  hB_div : ∀ k ∈ K, (toC k ⬝ᵥ B k) = 0
  hB_conj : ∀ k ∈ K, B (-k) = fun i => conj (B k i)
  ha_conj : ∀ k ∈ K, a (-k) = conj (a k)

/-- A finite Fourier sum of Beltrami waves in dimension 3: every frequency has squared
Euclidean norm `lam ^ 2`, and every amplitude vector is a Beltrami eigenvector,
`i k × B_k = lam B_k`. -/
structure BeltramiModes extends FourierModes 3 where
  /-- The common frequency magnitude `λ`. -/
  lam : ℝ
  hK_norm : ∀ k ∈ K, ∑ i, ((k i : ℝ)) ^ 2 = lam ^ 2
  hB_beltrami : ∀ k ∈ K, (fun i => Complex.I * (toC k ⨯₃ B k) i) = fun i => lam * B k i

variable {d : ℕ}

/-- The complex vector field `x ↦ ∑_{k ∈ K} a_k B_k e^{i k·x}`. -/
noncomputable def cfield (S : FourierModes d) (x : Fin d → ℝ) : Fin d → ℂ :=
  fun i => ∑ k ∈ S.K, mode k (S.a k * S.B k i) x

/-- The real vector field `W`: the real part of `cfield`. By Hermitian symmetry the complex
sum is real-valued, so `cfield` is the complexification of `W` (`ofReal_field`). -/
noncomputable def field (S : FourierModes d) : (Fin d → ℝ) → (Fin d → ℝ) :=
  fun x i => (cfield S x i).re

theorem hasFDerivAt_cfield (S : FourierModes d) (i : Fin d) (x : Fin d → ℝ) :
    HasFDerivAt (fun y => cfield S y i)
      (∑ k ∈ S.K, (S.a k * S.B k i) • Complex.exp (Complex.I * ((toR k ⬝ᵥ x : ℝ) : ℂ)) •
        (Complex.I • dotpCLM k)) x := by
  show HasFDerivAt (fun y => ∑ k ∈ S.K, mode k (S.a k * S.B k i) y) _ x
  exact HasFDerivAt.fun_sum fun k _ => hasFDerivAt_mode k _ x

theorem differentiableAt_cfield (S : FourierModes d) (i : Fin d) (x : Fin d → ℝ) :
    DifferentiableAt ℝ (fun y => cfield S y i) x :=
  (hasFDerivAt_cfield S i x).differentiableAt

theorem contDiff_cfield (S : FourierModes d) (i : Fin d) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun y => cfield S y i) := by
  show ContDiff ℝ n (fun y => ∑ k ∈ S.K, mode k (S.a k * S.B k i) y)
  exact ContDiff.sum (f := fun k y => mode k (S.a k * S.B k i) y) (fun k _ => contDiff_mode k _)

/-- The field is smooth in every dimension: `C^n` for every `n`. -/
theorem contDiff_field (S : FourierModes d) {n : WithTop ℕ∞} : ContDiff ℝ n (field S) := by
  rw [contDiff_pi]
  intro i
  show ContDiff ℝ n (fun x => Complex.reCLM (cfield S x i))
  exact Complex.reCLM.contDiff.comp (contDiff_cfield S i)

/-- Differentiation acts on the sum mode by mode: multiplication by `i k`. -/
theorem pderiv_cfield (S : FourierModes d) (i j : Fin d) (x : Fin d → ℝ) :
    pderiv i (fun y => cfield S y j) x =
      ∑ k ∈ S.K, S.a k * S.B k j * (Complex.I * (k i : ℂ)) *
        Complex.exp (Complex.I * ((toR k ⬝ᵥ x : ℝ) : ℂ)) := by
  rw [pderiv_of_hasFDerivAt (hasFDerivAt_cfield S j x) i, clm_sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [_root_.smul_apply, smul_eq_mul, dotpCLM_single]
  ring

/-- The partial derivatives of the real field are the real parts of those of the complex
field. -/
theorem pderiv_field (S : FourierModes d) (i j : Fin d) (x : Fin d → ℝ) :
    pderiv i (fun y => field S y j) x = (pderiv i (fun y => cfield S y j) x).re :=
  pderiv_re (fun _ => rfl) (differentiableAt_cfield S j x) i

/-- The complex sum is Hermitian, hence real-valued. -/
theorem conj_cfield (S : FourierModes d) (x : Fin d → ℝ) (i : Fin d) :
    conj (cfield S x i) = cfield S x i := by
  simp only [cfield, map_sum]
  have ha : ∀ k ∈ S.K, conj (S.a k) = S.a (-k) := fun k hk => (S.ha_conj k hk).symm
  have hb : ∀ k ∈ S.K, conj (S.B k i) = S.B (-k) i := fun k hk => (congrFun (S.hB_conj k hk) i).symm
  rw [Finset.sum_equiv (Equiv.neg (Fin d → ℤ))
    (fun k => ⟨fun h => S.hK_symm k h, fun h => by simpa using S.hK_symm (-k) h⟩)
    (f := fun k => conj (mode k (S.a k * S.B k i) x))
    (g := fun k => mode k (S.a k * S.B k i) x)
    (fun k hk => by rw [conj_mode, map_mul, ha k hk, hb k hk, Equiv.neg_apply])]

/-- The field is real: the complex sum is the complexification of `W`. -/
theorem ofReal_field (S : FourierModes d) (x : Fin d → ℝ) (i : Fin d) :
    ((field S x i : ℝ) : ℂ) = cfield S x i := by
  rw [Complex.ext_iff]
  refine ⟨rfl, ?_⟩
  rw [Complex.ofReal_im]
  exact (Complex.conj_eq_iff_im.1 (conj_cfield S x i)).symm

/-- The field is periodic with every period `2π m`, `m ∈ ℤ^d`: it is a field on the torus
`(ℝ/2πℤ)^d`. -/
theorem periodic_field (S : FourierModes d) (m : Fin d → ℤ) :
    Function.Periodic (field S) (fun i => 2 * Real.pi * (m i : ℝ)) := by
  intro x
  have h : ∀ i, cfield S (x + fun i => 2 * Real.pi * (m i : ℝ)) i = cfield S x i := by
    intro i
    exact Finset.sum_congr rfl fun k _ => mode_periodic k _ m x
  apply funext
  intro i
  show (cfield S (x + fun i => 2 * Real.pi * (m i : ℝ)) i).re = (cfield S x i).re
  rw [h i]

end Sums

/-! ### Divergence, curl, and the stationary Euler identity -/

section Euler

/-- Divergence of a vector field on `ℝ^d`. -/
noncomputable def divergence (F : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) : ℝ :=
  ∑ i, pderiv i (fun y => F y i) x

/-- Curl of a vector field on `ℝ³`. -/
noncomputable def curl (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![pderiv 1 (fun y => F y 2) x - pderiv 2 (fun y => F y 1) x,
    pderiv 2 (fun y => F y 0) x - pderiv 0 (fun y => F y 2) x,
    pderiv 0 (fun y => F y 1) x - pderiv 1 (fun y => F y 0) x]

/-- Gradient of a scalar field on `ℝ^d`. -/
noncomputable def grad (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => pderiv i f x

/-- Divergence of a matrix field, row by row: `∑_j ∂_j A_{ij}`. -/
noncomputable def divTensor (A : (Fin d → ℝ) → (Fin d → Fin d → ℝ)) (x : Fin d → ℝ) :
    Fin d → ℝ :=
  fun i => ∑ j, pderiv j (fun y => A y i j) x

/-- The complex sum is divergence-free, because `k·B_k = 0` for every mode. -/
theorem divergence_cfield_eq_zero (S : FourierModes d) (x : Fin d → ℝ) :
    ∑ i, pderiv i (fun y => cfield S y i) x = 0 := by
  simp only [pderiv_cfield]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hterm : ∀ i : Fin d,
      S.a k * S.B k i * (Complex.I * (k i : ℂ)) *
          Complex.exp (Complex.I * ((toR k ⬝ᵥ x : ℝ) : ℂ)) =
        S.a k * (Complex.I * Complex.exp (Complex.I * ((toR k ⬝ᵥ x : ℝ) : ℂ))) *
          ((k i : ℂ) * S.B k i) := fun i => by ring
  have hd : (∑ i, (k i : ℂ) * S.B k i) = 0 := by
    rw [← S.hB_div k hk]
    simp [dotProduct]
  simp only [hterm, ← Finset.mul_sum, hd, mul_zero]

/-- The field is divergence-free, in every dimension. -/
theorem divergence_field_eq_zero (S : FourierModes d) (x : Fin d → ℝ) :
    divergence (field S) x = 0 := by
  have h : ∑ i, (pderiv i (fun y => cfield S y i) x).re = 0 := by
    rw [← Complex.re_sum, divergence_cfield_eq_zero, Complex.zero_re]
  simpa only [divergence, pderiv_field] using h

/-- A Beltrami amplitude vector is orthogonal to its frequency without being told so,
provided `λ ≠ 0`. -/
theorem dotProduct_eq_zero_of_beltrami {k : Fin 3 → ℤ} {B : Fin 3 → ℂ} {lam : ℝ}
    (hlam : lam ≠ 0) (h : (fun i => Complex.I * (toC k ⨯₃ B) i) = fun i => lam * B i) :
    (toC k ⬝ᵥ B) = 0 := by
  have hz : (∑ i, (k i : ℂ) * (toC k ⨯₃ B) i) = 0 := dot_self_cross _ _
  have h4 : (∑ i, Complex.I * ((k i : ℂ) * (toC k ⨯₃ B) i))
      = ∑ i, (k i : ℂ) * ((lam : ℂ) * B i) := by
    simpa only [mul_left_comm] using congrArg (fun v : Fin 3 → ℂ => ∑ i, (k i : ℂ) * v i) h
  have h4' : (0 : ℂ) = ∑ i, (k i : ℂ) * ((lam : ℂ) * B i) := by
    rw [← h4, ← Finset.mul_sum, hz, mul_zero]
  have h6 : (lam : ℂ) * (toC k ⬝ᵥ B) = 0 := by
    simp only [dotProduct, toC, Finset.mul_sum]
    rw [h4']
    exact Finset.sum_congr rfl fun i _ => by ring
  exact (mul_eq_zero.1 h6).resolve_left (by exact_mod_cast hlam)

/-- `λ ≠ 0` as soon as there is one frequency, since `λ² = |k|²` and `k ≠ 0`. -/
theorem lam_ne_zero (S : BeltramiModes) (hk : S.K.Nonempty) : S.lam ≠ 0 := by
  obtain ⟨k, hkm⟩ := hk
  intro h0
  have h1 := S.hK_norm k hkm
  rw [h0, zero_pow two_ne_zero] at h1
  have hs : ∀ i, ((k i : ℝ)) ^ 2 = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ((k i : ℝ)))).1 h1 i (Finset.mem_univ i)
  refine S.hK_ne_zero k hkm ?_
  funext i
  rw [Pi.zero_apply]
  exact_mod_cast sq_eq_zero_iff.1 (hs i)

/-- The curl of the complex sum, component by component: for a cyclic triple `(r, p, q)`,
`∂_p W_q - ∂_q W_p = λ W_r`, because `i (k × B_k)_r = λ B_{k,r}`. -/
theorem pderiv_sub_cfield (S : BeltramiModes) (r p q : Fin 3) (x : Fin 3 → ℝ)
    (hcomp : ∀ (k : Fin 3 → ℤ) (v : Fin 3 → ℂ),
      (toC k ⨯₃ v) r = (k p : ℂ) * v q - (k q : ℂ) * v p) :
    pderiv p (fun y => cfield S.toFourierModes y q) x
        - pderiv q (fun y => cfield S.toFourierModes y p) x
      = S.lam * cfield S.toFourierModes x r := by
  rw [pderiv_cfield, pderiv_cfield]
  simp only [cfield, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hb : Complex.I * (toC k ⨯₃ S.B k) r = S.lam * S.B k r :=
    congrFun (S.hB_beltrami k hk) r
  rw [hcomp k (S.B k)] at hb
  simp only [mode]
  linear_combination S.a k * Complex.exp (Complex.I * ((toR k ⬝ᵥ x : ℝ) : ℂ)) * hb

/-- **The field is Beltrami:** `curl W = λ W`. -/
theorem curl_field (S : BeltramiModes) (x : Fin 3 → ℝ) :
    curl (field S.toFourierModes) x = fun i => S.lam * field S.toFourierModes x i := by
  have hre : ∀ r p q : Fin 3,
      (∀ (k : Fin 3 → ℤ) (v : Fin 3 → ℂ),
        (toC k ⨯₃ v) r = (k p : ℂ) * v q - (k q : ℂ) * v p) →
      pderiv p (fun y => field S.toFourierModes y q) x
          - pderiv q (fun y => field S.toFourierModes y p) x
        = S.lam * (cfield S.toFourierModes x r).re := by
    intro r p q hcomp
    rw [pderiv_field, pderiv_field, ← Complex.sub_re, pderiv_sub_cfield S r p q x hcomp]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  funext r
  fin_cases r
  · exact hre 0 1 2 (by intro k v; simp [cross_apply])
  · exact hre 1 2 0 (by intro k v; simp [cross_apply])
  · exact hre 2 0 1 (by intro k v; simp [cross_apply])

/-- Any divergence-free Beltrami `C¹` field is a stationary Euler solution with pressure
`|W|²/2`: `div (W ⊗ W) = ∇ (|W|²/2)`. -/
theorem divTensor_sq_eq_grad (W : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (hW : ContDiff ℝ 1 W) (lam : ℝ)
    (hcurl : ∀ x, curl W x = fun i => lam * W x i) (hdiv : ∀ x, divergence W x = 0)
    (x : Fin 3 → ℝ) (i : Fin 3) :
    divTensor (fun y p q => W y p * W y q) x i = grad (fun y => (∑ j, (W y j) ^ 2) / 2) x i := by
  have hd : ∀ j : Fin 3, DifferentiableAt ℝ (fun y => W y j) x :=
    fun j => differentiableAt_pi.1 (hW.differentiable one_ne_zero x) j
  have hc : ∀ r : Fin 3, (curl W x) r = lam * W x r := by
    intro r
    rw [hcurl x]
  have hc0 := hc 0
  have hc1 := hc 1
  have hc2 := hc 2
  have hd0 := hdiv x
  simp only [curl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at hc0 hc1 hc2
  simp only [divergence, Fin.sum_univ_three] at hd0
  have hgrad : ∀ i : Fin 3, pderiv i (fun y => (∑ j, (W y j) ^ 2) / 2) x
      = W x 0 * pderiv i (fun y => W y 0) x + W x 1 * pderiv i (fun y => W y 1) x
        + W x 2 * pderiv i (fun y => W y 2) x := by
    intro i
    have hd2 : ∀ j : Fin 3, DifferentiableAt ℝ (fun y => (W y j) ^ 2) x := fun j => (hd j).pow 2
    have hds : DifferentiableAt ℝ (fun y => ∑ j : Fin 3, (W y j) ^ 2) x :=
      DifferentiableAt.fun_sum fun j _ => hd2 j
    rw [pderiv_halve hds i, pderiv_sum _ _ _ i (fun j _ => hd2 j), Fin.sum_univ_three]
    have hsq : ∀ j : Fin 3, pderiv i (fun y => (W y j) ^ 2) x
        = 2 * W x j * pderiv i (fun y => W y j) x := by
      intro j
      rw [show (fun y => (W y j) ^ 2) = fun y => W y j * W y j from funext fun y => pow_two _]
      rw [pderiv_mul (hd j) (hd j)]
      ring
    rw [hsq 0, hsq 1, hsq 2]
    ring
  have e0 : ∀ h : (0 : ℕ) < 3, ((⟨0, h⟩ : Fin 3)) = 0 := fun _ => rfl
  have e1 : ∀ h : (1 : ℕ) < 3, ((⟨1, h⟩ : Fin 3)) = 1 := fun _ => rfl
  have e2 : ∀ h : (2 : ℕ) < 3, ((⟨2, h⟩ : Fin 3)) = 2 := fun _ => rfl
  show (∑ j, pderiv j (fun y => W y i * W y j) x) = pderiv i (fun y => (∑ j, (W y j) ^ 2) / 2) x
  rw [hgrad i]
  fin_cases i
  · simp only [e0, Fin.sum_univ_three, pderiv_mul (hd _) (hd _)]
    linear_combination W x 0 * hd0 - W x 1 * hc2 + W x 2 * hc1
  · simp only [e1, Fin.sum_univ_three, pderiv_mul (hd _) (hd _)]
    linear_combination W x 1 * hd0 + W x 0 * hc2 - W x 2 * hc0
  · simp only [e2, Fin.sum_univ_three, pderiv_mul (hd _) (hd _)]
    linear_combination W x 2 * hd0 - W x 0 * hc1 + W x 1 * hc0

/-- **CI1.** A finite Fourier sum of Beltrami waves is a stationary Euler solution:
`div (W ⊗ W) = ∇ (|W|²/2)`. -/
theorem beltrami_field_stationary_euler (S : BeltramiModes) (x : Fin 3 → ℝ) (i : Fin 3) :
    divTensor (fun y p q => field S.toFourierModes y p * field S.toFourierModes y q) x i
      = grad (fun y => (∑ j, (field S.toFourierModes y j) ^ 2) / 2) x i :=
  divTensor_sq_eq_grad (field S.toFourierModes) (contDiff_field S.toFourierModes (n := 1)) S.lam
    (curl_field S) (divergence_field_eq_zero S.toFourierModes) x i

end Euler

/-! ### The data are satisfiable: one wave and its conjugate -/

section Example

/-- The conjugate amplitude vector satisfies the Beltrami condition for the frequency `-k`. -/
theorem beltrami_conj {k : Fin 3 → ℤ} {B : Fin 3 → ℂ} {lam : ℝ}
    (h : (fun i => Complex.I * (toC k ⨯₃ B) i) = fun i => lam * B i) :
    (fun i => Complex.I * (toC (-k) ⨯₃ (fun i => conj (B i))) i) = fun i => lam * conj (B i) := by
  have hkc : ∀ i, conj ((k i : ℂ)) = (k i : ℂ) := fun i => Complex.conj_eq_iff_im.2 (by simp)
  have h1 : ∀ i, Complex.I * ((-(toC k) ⨯₃ (fun i => conj (B i))) i)
      = conj (Complex.I * (toC k ⨯₃ B) i) := by
    intro i
    fin_cases i <;> simp [cross_apply, toC, hkc] <;> ring
  have h' : ∀ i, Complex.I * (toC k ⨯₃ B) i = lam * B i := fun i => congrFun h i
  funext i
  show Complex.I * (toC (-k) ⨯₃ (fun i => conj (B i))) i = lam * conj (B i)
  rw [toC_neg, h1 i, h' i, map_mul, Complex.conj_ofReal]

/-- A single Beltrami wave `B e^{i k·x}` together with its conjugate wave, each with
coefficient `1`. -/
noncomputable def BeltramiModes.ofWave (k : Fin 3 → ℤ) (hk : k ≠ 0) (B : Fin 3 → ℂ) (lam : ℝ)
    (hn : lam ^ 2 = ∑ i, ((k i : ℝ)) ^ 2)
    (hB : (fun i => Complex.I * (toC k ⨯₃ B) i) = fun i => lam * B i) : BeltramiModes where
  K := {k, -k}
  B := Function.update (fun _ => fun i => conj (B i)) k B
  a := fun _ => 1
  hK_ne_zero := by
    intro k' hk'
    rcases Finset.mem_insert.1 hk' with h | h
    · rw [h]; exact hk
    · rw [Finset.mem_singleton.1 h]
      exact fun h0 => hk (neg_eq_zero.1 h0)
  hK_symm := by
    intro k' hk'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk' ⊢
    rcases hk' with h | h
    · exact Or.inr (by rw [h])
    · exact Or.inl (by rw [h, neg_neg])
  hB_div := by
    have hlam : lam ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at hn
      have hs : ∀ i, ((k i : ℝ)) ^ 2 = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ((k i : ℝ)))).1 hn.symm i
          (Finset.mem_univ i)
      refine hk ?_
      funext i
      rw [Pi.zero_apply]
      exact_mod_cast sq_eq_zero_iff.1 (hs i)
    intro k' hk'
    rcases Finset.mem_insert.1 hk' with h | h
    · rw [h]
      simp only [Function.update_self]
      exact dotProduct_eq_zero_of_beltrami hlam hB
    · rw [Finset.mem_singleton.1 h]
      simp only [Function.update_of_ne (neg_ne_self_vec hk)]
      have hkc : ∀ i, conj ((k i : ℂ)) = (k i : ℂ) := fun i => Complex.conj_eq_iff_im.2 (by simp)
      have h1 : (toC (-k) ⬝ᵥ (fun i => conj (B i))) = -conj (toC k ⬝ᵥ B) := by
        rw [toC_neg, neg_dotProduct]
        simp only [dotProduct, map_sum, map_mul, hkc, toC]
      rw [h1, dotProduct_eq_zero_of_beltrami hlam hB, map_zero, neg_zero]
  hB_conj := by
    intro k' hk'
    rcases Finset.mem_insert.1 hk' with h | h
    · rw [h]
      simp only [Function.update_of_ne (neg_ne_self_vec hk), Function.update_self]
    · rw [Finset.mem_singleton.1 h, neg_neg]
      simp only [Function.update_self, Function.update_of_ne (neg_ne_self_vec hk),
        Complex.conj_conj]
  ha_conj := by
    intro k' hk'
    simp
  lam := lam
  hK_norm := by
    intro k' hk'
    rcases Finset.mem_insert.1 hk' with h | h
    · rw [h]; exact hn.symm
    · rw [Finset.mem_singleton.1 h]
      simp only [Pi.neg_apply, Int.cast_neg, neg_sq]
      exact hn.symm
  hB_beltrami := by
    intro k' hk'
    rcases Finset.mem_insert.1 hk' with h | h
    · rw [h]
      simp only [Function.update_self]
      exact hB
    · rw [Finset.mem_singleton.1 h]
      simp only [Function.update_of_ne (neg_ne_self_vec hk)]
      exact beltrami_conj hB

/-- At the origin the field of a single wave and its conjugate is twice the real part of `B`. -/
theorem field_ofWave_zero (k : Fin 3 → ℤ) (hk : k ≠ 0) (B : Fin 3 → ℂ) (lam : ℝ)
    (hn : lam ^ 2 = ∑ i, ((k i : ℝ)) ^ 2)
    (hB : (fun i => Complex.I * (toC k ⨯₃ B) i) = fun i => lam * B i) (i : Fin 3) :
    field (BeltramiModes.ofWave k hk B lam hn hB).toFourierModes 0 i = 2 * (B i).re := by
  simp only [field, cfield, BeltramiModes.ofWave]
  rw [Finset.sum_insert (a := k) (s := {-k})
      (by
        intro h
        exact neg_ne_self_vec hk (Finset.mem_singleton.1 h).symm),
      Finset.sum_singleton, Function.update_of_ne (neg_ne_self_vec hk)]
  simp [mode, two_mul]

/-- A concrete Beltrami sum: frequency `k = (0, 0, 1)`, amplitude `B = (1, i, 0)`, `λ = 1`.
Its field is the real part of `(1, i, 0) e^{i x₃} + (1, -i, 0) e^{-i x₃}`. -/
noncomputable def axial : BeltramiModes :=
  BeltramiModes.ofWave ![0, 0, 1] (by decide) ![1, Complex.I, 0] 1 (by simp [Fin.sum_univ_three])
    (by
      funext i
      fin_cases i <;> simp [cross_apply, toC])

theorem field_axial_zero : field axial.toFourierModes 0 = ![2, 0, 0] := by
  have h := field_ofWave_zero ![0, 0, 1] (by decide) ![1, Complex.I, 0] 1
    (by simp [Fin.sum_univ_three])
    (by
      funext i
      fin_cases i <;> simp [cross_apply, toC])
  funext i
  fin_cases i
  · simpa [axial] using h 0
  · simpa [axial] using h 1
  · simpa [axial] using h 2

/-- The main theorems are not vacuous: this Beltrami field is not the zero field. -/
theorem axial_field_ne_zero : field axial.toFourierModes ≠ 0 := by
  intro h
  have h0 := congrFun (congrFun h 0) 0
  simp only [field_axial_zero, Matrix.cons_val_zero, Pi.zero_apply] at h0
  exact (by norm_num : (2 : ℝ) ≠ 0) h0

end Example

#print axioms ofReal_field
#print axioms periodic_field
#print axioms contDiff_field
#print axioms divergence_field_eq_zero
#print axioms curl_field
#print axioms divTensor_sq_eq_grad
#print axioms beltrami_field_stationary_euler
#print axioms BeltramiModes.ofWave
#print axioms axial
#print axioms field_axial_zero
#print axioms axial_field_ne_zero

end ConvexIntegration.Beltrami
