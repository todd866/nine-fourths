import Mathlib.Algebra.DirectSum.Module
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Unification.Clocks
import Unification.Quantum.States

/-!
# Complex structure and unregistered phase

For nonzero complex pair data, individual off-diagonal phases are the part no clock-free
record holds. Magnitudes and loop phases are what it can hold, with diagonal phases included
as loops of length one.

A continuous unregistered phase with no nonzero vector fixed by the whole action forces a
commuting complex structure. `complexStructure_of_unregisteredPhase` proves this for a
single-frequency generator whose square is a negative scalar multiple of the identity, and
`complexStructure_of_unregisteredPhase_general` proves the general finite-dimensional case for a
semisimple generator with purely imaginary nonzero eigenvalues by decomposing the space into
the isotypic summands `ker(A² + ω²)` and scaling `A` by `ω⁻¹` on each summand.

This is consistent with the experimental refutation of real-number quantum theory in
networks with independent sources. Renou et al. established the distinguishing predictions
and proposed the test (Nature 600, 625–629, 2021, doi:10.1038/s41586-021-04160-4).
Li et al. carried out the network test (Phys. Rev. Lett. 128, 040402, 2022,
doi:10.1103/PhysRevLett.128.040402).
-/

namespace Unification.ComplexUnregistered

open Clocks
open scoped InnerProductSpace

/-- A one-parameter group with generator squaring to `-c • 1`, for `c > 0`, has a commuting
complex structure. The derivative hypothesis identifies the generator at the identity.
The square hypothesis already excludes nonzero fixed vectors. -/
theorem complexStructure_of_unregisteredPhase
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (R : ℝ → V →ₗ[ℝ] V) (hadd : ∀ s t, R (s + t) = R s * R t)
    (A : V →ₗ[ℝ] V) (hgen : ∀ v : V, HasDerivAt (fun t => R t v) (A v) 0)
    {c : ℝ} (hc : 0 < c) (hA : A * A = -(c • 1)) :
    ∃ J : V →ₗ[ℝ] V, J * J = -1 ∧ ∀ t, Commute J (R t) := by
  have hcomm (t : ℝ) : Commute A (R t) := by
    apply LinearMap.ext
    intro v
    let T := LinearMap.toContinuousLinearMap (R t)
    have hleft := hgen (R t v)
    have hright := T.hasFDerivAt.comp_hasDerivAt 0 (hgen v)
    have hfun : (fun s => T (R s v)) = fun s => R s (R t v) := by
      funext s
      change (R t * R s) v = (R s * R t) v
      rw [← hadd, ← hadd, add_comm t s]
    change HasDerivAt (fun s => T (R s v)) (T (A v)) 0 at hright
    rw [hfun] at hright
    exact hleft.unique hright
  refine ⟨(√c)⁻¹ • A, ?_, fun t => (hcomm t).smul_left _⟩
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, hA, smul_neg, smul_smul]
  rw [← mul_inv, Real.mul_self_sqrt hc.le, inv_mul_cancel₀ hc.ne', one_smul]

section GeneralComplexStructure

open scoped TensorProduct DirectSum

private theorem sup_ker_aeval_finset_prod {R M ι : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [DecidableEq ι] (f : M →ₗ[R] M) (s : Finset ι) (p : ι → Polynomial R)
    (hcop : (s : Set ι).Pairwise fun i j => IsCoprime (p i) (p j)) :
    (⨆ i ∈ s, LinearMap.ker (Polynomial.aeval f (p i))) =
      LinearMap.ker (Polynomial.aeval f (∏ i ∈ s, p i)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [Module.End.one_eq_id]
  | insert a s ha ih =>
    have hs : (s : Set ι).Pairwise fun i j => IsCoprime (p i) (p j) :=
      hcop.mono (by intro x hx; exact Finset.mem_insert_of_mem hx)
    rw [Finset.iSup_insert, Finset.prod_insert ha, ih hs]
    refine Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime f (IsCoprime.prod_right fun b hb => ?_)
    exact hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb)
      (ne_of_mem_of_not_mem hb ha).symm

private theorem isInternal_ker_aeval_of_pairwise_isCoprime {R M ι : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [DecidableEq ι] (f : M →ₗ[R] M) (s : Finset ι)
    (p : ι → Polynomial R) (hcop : (s : Set ι).Pairwise fun i j => IsCoprime (p i) (p j))
    (hann : Polynomial.aeval f (∏ i ∈ s, p i) = 0) :
    DirectSum.IsInternal (fun i : s => LinearMap.ker (Polynomial.aeval f (p i.1))) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_def]
    intro i
    have hle : (⨆ (j : s) (_ : j ≠ i), LinearMap.ker (Polynomial.aeval f (p j.1))) ≤
        ⨆ k ∈ s.erase i.1, LinearMap.ker (Polynomial.aeval f (p k)) := by
      refine iSup₂_le fun j hj => ?_
      have hmem : j.1 ∈ s.erase i.1 := Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hj, j.2⟩
      exact le_biSup (fun k => LinearMap.ker (Polynomial.aeval f (p k))) hmem
    have herase : ((s.erase i.1 : Finset ι) : Set ι).Pairwise fun a b => IsCoprime (p a) (p b) :=
      hcop.mono fun x hx => Finset.erase_subset i.1 s hx
    rw [sup_ker_aeval_finset_prod f (s.erase i.1) p herase] at hle
    refine (Polynomial.disjoint_ker_aeval_of_isCoprime f ?_).mono_right hle
    refine IsCoprime.prod_right fun k hk => ?_
    obtain ⟨hne, hks⟩ := Finset.mem_erase.mp hk
    exact hcop i.2 hks hne.symm
  · rw [iSup_subtype, sup_ker_aeval_finset_prod f s p hcop, hann, LinearMap.ker_zero]

private theorem isCoprime_X_sq_add_C_sq {ω₁ ω₂ : ℝ} (h₁ : 0 < ω₁) (h₂ : 0 < ω₂) (hne : ω₁ ≠ ω₂) :
    IsCoprime (Polynomial.X ^ 2 + Polynomial.C (ω₁ ^ 2))
      (Polynomial.X ^ 2 + Polynomial.C (ω₂ ^ 2)) := by
  let d : ℝ := ω₁ ^ 2 - ω₂ ^ 2
  have hd : d ≠ 0 := by
    intro h
    exact hne ((sq_eq_sq₀ h₁.le h₂.le).mp (sub_eq_zero.mp h))
  refine ⟨Polynomial.C d⁻¹, -Polynomial.C d⁻¹, ?_⟩
  calc
    Polynomial.C d⁻¹ * (Polynomial.X ^ 2 + Polynomial.C (ω₁ ^ 2)) +
        -Polynomial.C d⁻¹ * (Polynomial.X ^ 2 + Polynomial.C (ω₂ ^ 2))
      = Polynomial.C d⁻¹ * Polynomial.C d := by
          simp only [d, map_sub]
          ring
    _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hd, Polynomial.C_1]

private theorem complexStructure_of_aeval_prod_X_sq_add_C_sq
    {V : Type*} [AddCommGroup V] [Module ℝ V] (A : V →ₗ[ℝ] V)
    (Ω : Finset ℝ) (hpos : ∀ ω ∈ Ω, 0 < ω)
    (hann : Polynomial.aeval A (∏ ω ∈ Ω, (Polynomial.X ^ 2 + Polynomial.C (ω ^ 2))) = 0) :
    ∃ J : V →ₗ[ℝ] V, J * J = -1 ∧ Commute J A := by
  classical
  let p : ℝ → Polynomial ℝ := fun ω => Polynomial.X ^ 2 + Polynomial.C (ω ^ 2)
  let W : Ω → Submodule ℝ V := fun ω => LinearMap.ker (Polynomial.aeval A (p ω.1))
  have hcop : (Ω : Set ℝ).Pairwise fun ω₁ ω₂ => IsCoprime (p ω₁) (p ω₂) :=
    fun _ h₁ _ h₂ hne => isCoprime_X_sq_add_C_sq (hpos _ h₁) (hpos _ h₂) hne
  have hInt : DirectSum.IsInternal W :=
    isInternal_ker_aeval_of_pairwise_isCoprime A Ω p hcop hann
  let e : (⨁ ω : Ω, W ω) ≃ₗ[ℝ] V := LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hInt
  let J : V →ₗ[ℝ] V :=
    (DirectSum.toModule ℝ Ω V fun ω => (ω.1)⁻¹ • (A ∘ₗ (W ω).subtype)) ∘ₗ e.symm.toLinearMap
  have hJ_mem (ω : Ω) {x : V} (hx : x ∈ W ω) : J x = (ω.1)⁻¹ • A x := by
    have he : e.symm x = DirectSum.lof ℝ Ω (fun i => W i) ω ⟨x, hx⟩ := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact (DirectSum.coeLinearMap_lof W ω ⟨x, hx⟩).symm
    simp [J, he]
  have hW_eq (ω : Ω) {x : V} : x ∈ W ω ↔ A (A x) + ω.1 ^ 2 • x = 0 := by
    simp [W, p, sq, Module.algebraMap_end_apply, smul_smul]
  have hA_mem (ω : Ω) {x : V} (hx : x ∈ W ω) : A x ∈ W ω := by
    rw [hW_eq] at hx ⊢
    have h := congrArg A hx
    simpa [map_add, map_smul] using h
  have eq_of_mem_W {L₁ L₂ : V →ₗ[ℝ] V}
      (h : ∀ (ω : Ω) {x : V}, x ∈ W ω → L₁ x = L₂ x) : L₁ = L₂ := by
    rw [← sub_eq_zero, ← LinearMap.ker_eq_top, ← top_le_iff, ← hInt.submodule_iSup_eq_top]
    exact iSup_le fun ω x hx => by simp [h ω hx]
  refine ⟨J, ?_, ?_⟩
  · refine eq_of_mem_W fun ω {x} hx => ?_
    have hAA : A (A x) = -(ω.1 ^ 2 • x) := eq_neg_of_add_eq_zero_left ((hW_eq ω).mp hx)
    have hω : ω.1 ≠ 0 := (hpos ω.1 ω.2).ne'
    calc
      (J * J) x = J (J x) := rfl
      _ = J ((ω.1)⁻¹ • A x) := by rw [hJ_mem ω hx]
      _ = (ω.1)⁻¹ • J (A x) := map_smul J _ _
      _ = (ω.1)⁻¹ • ((ω.1)⁻¹ • A (A x)) := by rw [hJ_mem ω (hA_mem ω hx)]
      _ = -(((ω.1)⁻¹ * ((ω.1)⁻¹ * ω.1 ^ 2)) • x) := by
            rw [hAA, smul_neg, smul_neg, smul_smul, smul_smul, mul_assoc]
      _ = (-1 : V →ₗ[ℝ] V) x := by
            have h1 : (ω.1)⁻¹ * ((ω.1)⁻¹ * ω.1 ^ 2) = 1 := by
              rw [sq, ← mul_assoc _ ω.1 ω.1, inv_mul_cancel₀ hω, one_mul, inv_mul_cancel₀ hω]
            simp [h1]
  · exact eq_of_mem_W fun ω {x} hx => by
      change J (A x) = A (J x)
      rw [hJ_mem ω (hA_mem ω hx), hJ_mem ω hx, map_smul]

/-- Let `V` be a finite-dimensional real vector space and `A : V →ₗ[ℝ] V` a semisimple linear
map whose complex eigenvalues are all purely imaginary and nonzero. Then `V` carries a complex
structure `J` (`J * J = -1`) commuting with `A`. -/
theorem complexStructure_of_unregisteredPhase_general
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (A : V →ₗ[ℝ] V) (hss : Module.End.IsSemisimple A)
    (heig : ∀ μ : ℂ, Module.End.HasEigenvalue (A.baseChange ℂ) μ → μ.re = 0 ∧ μ ≠ 0) :
    ∃ J : V →ₗ[ℝ] V, J * J = -1 ∧ Commute J A := by
  classical
  let A_ℂ : Module.End ℂ (ℂ ⊗[ℝ] V) := A.baseChange ℂ
  let φ : Module.End ℝ V →ₐ[ℝ] Module.End ℂ (ℂ ⊗[ℝ] V) := Module.End.baseChangeHom ℝ ℂ V
  have hφ_aeval (q : Polynomial ℝ) :
      φ (Polynomial.aeval A q) = Polynomial.aeval A_ℂ (q.map (algebraMap ℝ ℂ)) :=
    Polynomial.map_aeval_eq_aeval_map (ψ := φ.toRingHom)
      ((IsScalarTower.algebraMap_eq ℝ ℂ (Module.End ℂ (ℂ ⊗[ℝ] V))).symm.trans
        φ.comp_algebraMap.symm) q A
  have hss_ℂ : A_ℂ.IsSemisimple := by
    have hsep : (minpoly ℝ A).Separable :=
      PerfectField.separable_iff_squarefree.mpr hss.minpoly_squarefree
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (p := (minpoly ℝ A).map (algebraMap ℝ ℂ)) hsep.map.squarefree ?_
    rw [← hφ_aeval, minpoly.aeval, map_zero]
  let S : Finset ℂ := A_ℂ.finite_hasEigenvalue.toFinset
  let Ω : Finset ℝ := S.image fun μ => |μ.im|
  have hpos : ∀ ω ∈ Ω, 0 < ω := by
    intro ω hω
    obtain ⟨μ, hμS, rfl⟩ := Finset.mem_image.mp hω
    have hμ : A_ℂ.HasEigenvalue μ := by simpa [S] using hμS
    obtain ⟨hre, hne⟩ := heig μ hμ
    refine abs_pos.mpr fun him => hne ?_
    exact Complex.ext hre him
  refine complexStructure_of_aeval_prod_X_sq_add_C_sq A Ω hpos ?_
  let P : Polynomial ℝ := ∏ ω ∈ Ω, (Polynomial.X ^ 2 + Polynomial.C (ω ^ 2))
  apply LinearMap.baseChangeHom_injective ℝ V ℂ
  change φ (Polynomial.aeval A P) = φ 0
  rw [map_zero, hφ_aeval]
  rw [← LinearMap.ker_eq_top, ← top_le_iff, ← hss_ℂ.iSup_eigenspace_eq_top]
  refine iSup_le fun μ v hv => ?_
  rw [LinearMap.mem_ker]
  by_cases hv0 : v = 0
  · simp [hv0]
  · have hv_eig : A_ℂ.HasEigenvector μ v := ⟨hv, hv0⟩
    have hμ : A_ℂ.HasEigenvalue μ := Module.End.hasEigenvalue_of_hasEigenvector hv_eig
    have hω_mem : |μ.im| ∈ Ω :=
      Finset.mem_image.mpr ⟨μ, by simpa [S] using hμ, rfl⟩
    have hdvd : Polynomial.X ^ 2 + Polynomial.C (|μ.im| ^ 2) ∣ P :=
      Finset.dvd_prod_of_mem _ hω_mem
    have hdvdC :
        (Polynomial.X ^ 2 + Polynomial.C (|μ.im| ^ 2)).map (algebraMap ℝ ℂ) ∣
          P.map (algebraMap ℝ ℂ) :=
      Polynomial.map_dvd (algebraMap ℝ ℂ) hdvd
    rw [Module.End.aeval_apply_of_hasEigenvector hv_eig]
    suffices h0 : (P.map (algebraMap ℝ ℂ)).eval μ = 0 by simp [h0]
    refine Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvdC ?_
    have hre : μ.re = 0 := (heig μ hμ).1
    have hμ_sq : μ ^ 2 = -((μ.im : ℂ) ^ 2) := by
      have hμ_eq : μ = (μ.im : ℂ) * Complex.I := by
        have := (Complex.re_add_im μ).symm
        simpa [hre] using this
      conv_lhs => rw [hμ_eq]
      rw [mul_pow, Complex.I_sq]
      ring
    simp [sq_abs, hμ_sq]

/-- The single-frequency case (`A * A = -(c • 1)` with `c > 0`, and its one-parameter group
form `complexStructure_of_unregisteredPhase`) follows as a special case of
`complexStructure_of_unregisteredPhase_general`. -/
example
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (R : ℝ → V →ₗ[ℝ] V) (hadd : ∀ s t, R (s + t) = R s * R t)
    (A : V →ₗ[ℝ] V) (hgen : ∀ v : V, HasDerivAt (fun t => R t v) (A v) 0)
    {c : ℝ} (hc : 0 < c) (hA : A * A = -(c • 1)) :
    ∃ J : V →ₗ[ℝ] V, J * J = -1 ∧ ∀ t, Commute J (R t) := by
  have hss : Module.End.IsSemisimple A := by
    let p : Polynomial ℝ := Polynomial.X ^ 2 + Polynomial.C c
    have hsep : p.Separable := by
      refine ⟨Polynomial.C c⁻¹, -Polynomial.C (c⁻¹ / 2) * Polynomial.X, ?_⟩
      simp only [p, Polynomial.derivative_add, Polynomial.derivative_X_pow,
        Polynomial.derivative_C, add_zero]
      calc
        Polynomial.C c⁻¹ * (Polynomial.X ^ 2 + Polynomial.C c) +
            -Polynomial.C (c⁻¹ / 2) * Polynomial.X * (Polynomial.C (2 : ℝ) * Polynomial.X ^ (2 - 1))
          = Polynomial.C c⁻¹ * Polynomial.C c +
              (Polynomial.C c⁻¹ - Polynomial.C (c⁻¹ / 2) * Polynomial.C (2 : ℝ)) *
                Polynomial.X ^ 2 := by ring
        _ = 1 := by
              rw [← Polynomial.C_mul, ← Polynomial.C_mul, inv_mul_cancel₀ hc.ne',
                div_mul_cancel₀ _ two_ne_zero, sub_self, zero_mul, add_zero, Polynomial.C_1]
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree ?_
    ext v
    have hv := congrArg (fun L : V →ₗ[ℝ] V => L v) hA
    simpa [p, sq, Module.algebraMap_end_apply, add_eq_zero_iff_eq_neg] using hv
  have heig : ∀ μ : ℂ, Module.End.HasEigenvalue (A.baseChange ℂ) μ → μ.re = 0 ∧ μ ≠ 0 := by
    intro μ hμ
    obtain ⟨v, hv_mem, hv_ne⟩ := (Submodule.ne_bot_iff _).mp hμ
    rw [Module.End.mem_eigenspace_iff] at hv_mem
    have hAA_ℂ : A.baseChange ℂ * A.baseChange ℂ = -((c : ℂ) • 1) := by
      calc
        A.baseChange ℂ * A.baseChange ℂ = (A * A).baseChange ℂ := (LinearMap.baseChange_mul _ _).symm
        _ = (-(c • (1 : V →ₗ[ℝ] V))).baseChange ℂ := by rw [hA]
        _ = -((c : ℂ) • 1) := by ext x; simp [TensorProduct.smul_tmul', Complex.real_smul]
    have hv2 : (A.baseChange ℂ * A.baseChange ℂ) v = μ ^ 2 • v := by
      change A.baseChange ℂ (A.baseChange ℂ v) = μ ^ 2 • v
      rw [hv_mem, map_smul, hv_mem, smul_smul, sq]
    rw [hAA_ℂ] at hv2
    have hsub : (μ ^ 2 + (c : ℂ)) • v = 0 := by
      rw [add_smul, ← hv2]
      simp
    have hsq : μ ^ 2 = -(c : ℂ) :=
      eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp hsub).resolve_right hv_ne)
    have hne : μ ≠ 0 := by
      rintro rfl
      have : (0 : ℝ) = -c := by exact_mod_cast (by simpa using hsq : (0 : ℂ) = -(c : ℂ))
      linarith
    have hre_sq : μ.re ^ 2 - μ.im ^ 2 = -c := by
      simpa [sq, Complex.mul_re] using congrArg Complex.re hsq
    have him_sq : 2 * μ.re * μ.im = 0 := by
      have := congrArg Complex.im hsq
      simp only [sq, Complex.mul_im, Complex.neg_im, Complex.ofReal_im, neg_zero] at this
      linarith
    rcases mul_eq_zero.mp him_sq with h2re | him0
    · exact ⟨by linarith, hne⟩
    · exfalso
      nlinarith [sq_nonneg μ.re]
  obtain ⟨J, hJJ, hJA⟩ := complexStructure_of_unregisteredPhase_general A hss heig
  have hcommA (t : ℝ) : Commute A (R t) := by
    apply LinearMap.ext
    intro v
    let T := LinearMap.toContinuousLinearMap (R t)
    have hleft := hgen (R t v)
    have hright := T.hasFDerivAt.comp_hasDerivAt 0 (hgen v)
    have hfun : (fun s => T (R s v)) = fun s => R s (R t v) := by
      funext s
      change (R t * R s) v = (R s * R t) v
      rw [← hadd, ← hadd, add_comm t s]
    change HasDerivAt (fun s => T (R s v)) (T (A v)) 0 at hright
    rw [hfun] at hright
    exact hleft.unique hright
  have hR0 : R 0 = 1 := by
    apply LinearMap.ext
    intro v
    have h1 : HasDerivAt (fun s => R s (R 0 v)) (A (R 0 v)) 0 := hgen (R 0 v)
    have hfun : (fun s => R s (R 0 v)) = fun s => R s v := by
      funext s
      change (R s * R 0) v = R s v
      rw [← hadd, add_zero]
    rw [hfun] at h1
    have hAv : A (R 0 v) = A v := h1.unique (hgen v)
    have hAAv : (A * A) (R 0 v) = (A * A) v := congrArg A hAv
    rw [hA] at hAAv
    simpa [hc.ne'] using hAAv
  have hderivR (t : ℝ) (v : V) : HasDerivAt (fun u => R u v) (A (R t v)) t := by
    let T := LinearMap.toContinuousLinearMap (R t)
    let g : ℝ → ℝ := fun u => u - t
    have hgt : g t = 0 := sub_self t
    have h0 : HasDerivAt (fun s => T (R s v)) (T (A v)) (g t) := by
      have hraw := T.hasFDerivAt.comp_hasDerivAt 0 (hgen v)
      change HasDerivAt (fun s => T (R s v)) (T (A v)) 0 at hraw
      rwa [← hgt] at hraw
    have hsub : HasDerivAt g 1 t := (hasDerivAt_id t).sub_const t
    have hcomp := h0.scomp t hsub
    simp only [one_smul] at hcomp
    have hfun : (fun s => T (R s v)) ∘ g = fun u => R u v := by
      funext u
      change (R t * R (u - t)) v = R u v
      rw [← hadd, add_sub_cancel]
    have hTA : T (A v) = A (R t v) := by
      change (R t * A) v = (A * R t) v
      rw [(hcommA t).eq]
    rwa [hfun, hTA] at hcomp
  have hcomm_nonneg {t : ℝ} (ht : 0 ≤ t) : Commute J (R t) := by
    apply LinearMap.ext
    intro v
    let JC := LinearMap.toContinuousLinearMap J
    let AC := LinearMap.toContinuousLinearMap A
    let f : ℝ → V := fun u => J (R u v) - R u (J v)
    have hf_deriv (u : ℝ) : HasDerivAt f (AC (f u)) u := by
      have h1 : HasDerivAt (fun x => JC (R x v)) (JC (A (R u v))) u :=
        JC.hasFDerivAt.comp_hasDerivAt u (hderivR u v)
      have h2 : HasDerivAt (fun x => R x (J v)) (A (R u (J v))) u := hderivR u (J v)
      have hJA_eq : JC (A (R u v)) - A (R u (J v)) = AC (f u) := by
        change (J * A) (R u v) - A (R u (J v)) = A (J (R u v) - R u (J v))
        rw [hJA.eq, Module.End.mul_apply, map_sub]
      have hsub : HasDerivAt f (JC (A (R u v)) - A (R u (J v))) u := h1.sub h2
      rwa [hJA_eq] at hsub
    have hf_cont : Continuous f :=
      Differentiable.continuous fun u => (hf_deriv u).differentiableAt
    have hzero : f t = 0 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (a := 0) (b := t) (K := ‖AC‖) hf_cont.continuousOn
      (fun u _ => (hf_deriv u).hasDerivWithinAt)
      (by simp [f, hR0])
      (fun u _ => AC.le_opNorm (f u))
      t ⟨ht, le_rfl⟩
    change J (R t v) = R t (J v)
    exact sub_eq_zero.mp hzero
  refine ⟨J, hJJ, fun t => ?_⟩
  rcases le_total 0 t with ht | ht
  · exact hcomm_nonneg ht
  · have hpos : Commute J (R (-t)) := hcomm_nonneg (neg_nonneg.mpr ht)
    have hmul1 : R t * R (-t) = 1 := by rw [← hadd, add_neg_cancel, hR0]
    have hmul2 : R (-t) * R t = 1 := by rw [← hadd, neg_add_cancel, hR0]
    change J * R t = R t * J
    calc
      J * R t = 1 * (J * R t) := (one_mul _).symm
      _ = (R t * R (-t)) * (J * R t) := by rw [hmul1]
      _ = R t * (R (-t) * J) * R t := by simp only [mul_assoc]
      _ = R t * (J * R (-t)) * R t := by rw [hpos.symm.eq]
      _ = R t * J * (R (-t) * R t) := by simp only [mul_assoc]
      _ = R t * J := by rw [hmul2, mul_one]

end GeneralComplexStructure

/-- For a nonzero entry, divide out its magnitude to obtain its unit phase. -/
noncomputable def entryPhases {ι : Type*} (X : PairData ι ℂ) : PairData ι ℂ :=
  fun i j => X i j / (‖X i j‖ : ℂ)

/-- Entry magnitudes and all directed loop products of the unit phases. -/
noncomputable def phaseRecord {ι : Type*} (X : NonzeroPairData ι ℂ) :
    (ι → ι → ℝ) × ((m : ℕ) → (Fin (m + 1) → ι) → ℂ) :=
  (fun i j => ‖X.1 i j‖, fun _ c => cycleProd (entryPhases X.1) c)

private theorem entry_polar {ι : Type*} (X : NonzeroPairData ι ℂ) (i j : ι) :
    X.1 i j = (‖X.1 i j‖ : ℂ) * entryPhases X.1 i j ∧ ‖entryPhases X.1 i j‖ = 1 := by
  have hn : ‖X.1 i j‖ ≠ 0 := norm_ne_zero_iff.mpr (X.2 i j)
  have hn' : (‖X.1 i j‖ : ℂ) ≠ 0 := by exact_mod_cast hn
  unfold entryPhases
  constructor
  · rw [mul_div_left_comm, div_self hn', mul_one]
  · rw [norm_div, Complex.norm_of_nonneg (norm_nonneg _), div_self hn]

private theorem entryPhases_shiftAction {ι : Type*} (u : ClockShift ι ℂ)
    (hu : ∀ i, ‖(u i : ℂ)‖ = 1) (X : PairData ι ℂ) :
    entryPhases (shiftAction u X) = shiftAction u (entryPhases X) := by
  funext i j
  rw [entryPhases, norm_shiftAction_of_phase u hu]
  simp only [shiftAction, entryPhases, div_eq_mul_inv]
  ring

private theorem cycleProd_eq_magnitudes_mul_phases {ι : Type*} (X : NonzeroPairData ι ℂ)
    {m : ℕ} (c : Fin (m + 1) → ι) :
    cycleProd X.1 c =
      cycleProd (fun i j => (‖X.1 i j‖ : ℂ)) c * cycleProd (entryPhases X.1) c := by
  unfold cycleProd
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun r _ => (entry_polar X (c r) (c (cycleNext r))).1

/-- Polar decomposition separates magnitudes from the individual phases. Every off-diagonal
phase can move under a clock shift. Equality of the magnitudes and loop phases is equivalent to
lying in the same phase-only orbit, so these data determine every clock-free record. -/
theorem record_split {ι : Type*} :
    (∀ (X : NonzeroPairData ι ℂ) i j,
      X.1 i j = (‖X.1 i j‖ : ℂ) * entryPhases X.1 i j ∧ ‖entryPhases X.1 i j‖ = 1) ∧
    (∀ (X : NonzeroPairData ι ℂ) i j, i ≠ j →
      ∃ u : ClockShift ι ℂ, (∀ k, ‖(u k : ℂ)‖ = 1) ∧
        entryPhases (shiftAction u X.1) i j ≠ entryPhases X.1 i j) ∧
    (∀ X Y : NonzeroPairData ι ℂ, phaseRecord X = phaseRecord Y ↔
      ∃ u : ClockShift ι ℂ, (∀ k, ‖(u k : ℂ)‖ = 1) ∧ shiftAction u X.1 = Y.1) := by
  classical
  refine ⟨entry_polar, ?_, ?_⟩
  · intro X i j hij
    let u : ClockShift ι ℂ := fun k => if k = i then -1 else 1
    have hu (k : ι) : ‖(u k : ℂ)‖ = 1 := by
      by_cases h : k = i <;> simp [u, h]
    refine ⟨u, hu, ?_⟩
    rw [entryPhases_shiftAction u hu]
    have hn : entryPhases X.1 i j ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [(entry_polar X i j).2]; exact one_ne_zero)
    have hneg : (-1 : ℂˣ) ≠ 1 := by
      intro h
      have he := congrArg (Units.val : ℂˣ → ℂ) h
      norm_num at he
    exact shiftAction_localized_ne (-1) hneg hij (entryPhases X.1) hn
  · intro X Y
    constructor
    · intro h
      have hm : ∀ i j, ‖X.1 i j‖ = ‖Y.1 i j‖ :=
        fun i j => congrFun (congrFun (congrArg Prod.fst h) i) j
      have hcycle : ∀ (m : ℕ) (c : Fin (m + 1) → ι), cycleProd X.1 c = cycleProd Y.1 c := by
        intro m c
        have hp := congrFun (congrFun (congrArg Prod.snd h) m) c
        change cycleProd (entryPhases X.1) c = cycleProd (entryPhases Y.1) c at hp
        rw [cycleProd_eq_magnitudes_mul_phases X, cycleProd_eq_magnitudes_mul_phases Y, hp]
        simp only [cycleProd, hm]
      obtain ⟨u, hu⟩ := (sameOrbit_iff_cycles X Y).mpr hcycle
      by_cases hι : Nonempty ι
      · obtain ⟨i₀⟩ := hι
        -- Dividing by a common shift leaves the action unchanged.
        let v : ClockShift ι ℂ := fun i => u i / u i₀
        refine ⟨v, ?_, ?_⟩
        · intro i
          have hnorm := congrArg norm (congrFun (congrFun hu i) i₀)
          simp only [shiftAction, ← div_eq_mul_inv, norm_div, norm_mul, ← hm] at hnorm
          have hn : ‖(u i₀ : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (Units.ne_zero _)
          have heq : ‖(u i : ℂ)‖ * ‖X.1 i i₀‖ = ‖(u i₀ : ℂ)‖ * ‖X.1 i i₀‖ := by
            simpa only [mul_comm ‖X.1 i i₀‖] using (div_eq_iff hn).mp hnorm
          have hv := mul_right_cancel₀ (norm_ne_zero_iff.mpr (X.2 i i₀)) heq
          simp [v, div_eq_mul_inv, hv, hn]
        · rw [← hu]
          funext i j
          have heq : v i / v j = u i / u j := by simp [v, div_div_div_cancel_right]
          simpa only [shiftAction, div_eq_mul_inv, Units.val_mul, Units.val_inv_eq_inv_val,
            mul_right_comm] using congrArg (fun a : ℂˣ => (a : ℂ) * X.1 i j) heq
      · exact ⟨1, fun i => (hι ⟨i⟩).elim, funext fun i => (hι ⟨i⟩).elim⟩
    · rintro ⟨u, hu, heq⟩
      apply Prod.ext
      · funext i j
        change ‖X.1 i j‖ = ‖Y.1 i j‖
        rw [← heq, norm_shiftAction_of_phase u hu]
      · funext m c
        change cycleProd (entryPhases X.1) c = cycleProd (entryPhases Y.1) c
        rw [← heq, entryPhases_shiftAction u hu, cycleProd_shiftAction]

/-- Independent diagonal phases leave each squared overlap with the measured basis
unchanged and hence preserve the pure-state Born probability for that outcome. -/
theorem born_discards_phase {ι : Type*} [Fintype ι]
    (ψ : EuclideanSpace ℂ ι) (u : ι → ℂ) (hu : ∀ i, ‖u i‖ = 1) (i : ι) :
    let ψ' : EuclideanSpace ℂ ι := WithLp.toLp 2 fun j => u j * ψ j
    let e := EuclideanSpace.basisFun ι ℂ i
    ‖⟪e, ψ'⟫_ℂ‖ ^ 2 = ‖⟪e, ψ⟫_ℂ‖ ^ 2 ∧
      (Matrix.vecMulVec ψ'.ofLp (star ψ'.ofLp) * Matrix.vecMulVec e.ofLp (star e.ofLp)).trace =
        (Matrix.vecMulVec ψ.ofLp (star ψ.ofLp) * Matrix.vecMulVec e.ofLp (star e.ofLp)).trace := by
  let ψ' : EuclideanSpace ℂ ι := WithLp.toLp 2 fun j => u j * ψ j
  let e := EuclideanSpace.basisFun ι ℂ i
  have hnorm : ‖u i * ψ i‖ = ‖ψ i‖ := by rw [norm_mul, hu, one_mul]
  have hprob : ‖⟪e, ψ'⟫_ℂ‖ ^ 2 = ‖⟪e, ψ⟫_ℂ‖ ^ 2 := by
    simp only [e, EuclideanSpace.basisFun_inner]
    exact congrArg (fun r : ℝ => r ^ 2) hnorm
  refine ⟨hprob, ?_⟩
  change (Matrix.vecMulVec ψ'.ofLp (star ψ'.ofLp) * Matrix.vecMulVec e.ofLp (star e.ofLp)).trace =
    (Matrix.vecMulVec ψ.ofLp (star ψ.ofLp) * Matrix.vecMulVec e.ofLp (star e.ofLp)).trace
  rw [Quantum.pure_born_probability ψ' e, Quantum.pure_born_probability ψ e]
  simp only [Complex.normSq_eq_norm_sq, norm_inner_symm (𝕜 := ℂ) _ e, hprob]

end Unification.ComplexUnregistered

#print axioms Unification.ComplexUnregistered.complexStructure_of_unregisteredPhase
#print axioms Unification.ComplexUnregistered.sup_ker_aeval_finset_prod
#print axioms Unification.ComplexUnregistered.isInternal_ker_aeval_of_pairwise_isCoprime
#print axioms Unification.ComplexUnregistered.isCoprime_X_sq_add_C_sq
#print axioms Unification.ComplexUnregistered.complexStructure_of_aeval_prod_X_sq_add_C_sq
#print axioms Unification.ComplexUnregistered.complexStructure_of_unregisteredPhase_general
#print axioms Unification.ComplexUnregistered.entry_polar
#print axioms Unification.ComplexUnregistered.entryPhases_shiftAction
#print axioms Unification.ComplexUnregistered.cycleProd_eq_magnitudes_mul_phases
#print axioms Unification.ComplexUnregistered.record_split
#print axioms Unification.ComplexUnregistered.born_discards_phase
