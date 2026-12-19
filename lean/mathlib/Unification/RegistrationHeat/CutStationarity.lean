import Unification.RegistrationHeat.CutEquilibrium

/-!
# Stationarity from reversibility and locality

Section AD of `docs/REGISTRATION_HEAT.md`. Rung: finite cuts (density matrices on finite index
types), as in sections T and Z.
-/

namespace Unification.RegistrationCore.CutStationarity

open MeasurementAsErasure Matrix Filter Topology
open Unification (Quantum.partialTraceRight_posSemidef Quantum.partialTraceLeft_posSemidef)
open Unification.RegistrationCore.ModularFlow
open Unification.RegistrationCore.EntropyFirstLaw
open Unification.RegistrationCore.CutEquilibrium
open scoped Kronecker

set_option linter.unusedSectionVars false

noncomputable section

/-! ## §1. The tangent of a reversible change -/

section Tangent

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The first-order change of a state `ρ` under the reversible change `e^{iεh}`: `i[h, ρ]`. -/
def tangent (h ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ := Complex.I • (h * ρ - ρ * h)

/-- **THEOREM**. A commutator is traceless. -/
theorem trace_tangent (h ρ : Matrix ι ι ℂ) : (tangent h ρ).trace = 0 := by
  rw [tangent, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, smul_zero]

/-- **THEOREM**. Against any `K` that commutes with `ρ`, the tangent `i[h, ρ]` has zero expectation:
`tr(i[h, ρ] K) = i tr(h [ρ, K]) = 0`. -/
theorem trace_tangent_mul_of_commute (h ρ K : Matrix ι ι ℂ) (hc : ρ * K = K * ρ) :
    (tangent h ρ * K).trace = 0 := by
  rw [tangent, Matrix.smul_mul, Matrix.trace_smul, Matrix.sub_mul, Matrix.trace_sub]
  have : (ρ * h * K).trace = (h * ρ * K).trace := by
    calc (ρ * h * K).trace = (ρ * (h * K)).trace := by rw [Matrix.mul_assoc]
      _ = (h * K * ρ).trace := Matrix.trace_mul_comm _ _
      _ = (h * ρ * K).trace := by rw [Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc]
  rw [this, sub_self, smul_zero]

/-- **THEOREM**. A state commutes with its own modular Hamiltonian. -/
theorem modHam_commute (ρ : DensityMatrix ι) : ρ.mat * modHam ρ = modHam ρ * ρ.mat := by
  rw [modHam_eq_spec, mat_eq_spec ρ]
  exact spec_comm ρ _ _

/-- **THEOREM**. The modular energy of a state does not change at first order under any reversible
change of it: `Re tr(i[h, ρ] K_ρ) = 0`. -/
theorem tangent_modEnergy_zero (ρ : DensityMatrix ι) (h : Matrix ι ι ℂ) :
    (tangent h ρ.mat * modHam ρ).trace.re = 0 := by
  rw [trace_tangent_mul_of_commute h ρ.mat _ (modHam_commute ρ), Complex.zero_re]

/-- **THEOREM** (a reversible change is stationary). For a faithful `ρ` and any family equal to
`ρ + ε i[h, ρ]` near `ε = 0`, the entropy has derivative `0` at `0`. -/
theorem tangent_entropy_hasDerivAt {ρ : DensityMatrix ι} (hf : Faithful ρ) (h : Matrix ι ι ℂ)
    (fam : ℝ → DensityMatrix ι)
    (hfam : ∀ᶠ ε in 𝓝 (0 : ℝ), (fam ε).mat = ρ.mat + (ε : ℂ) • tangent h ρ.mat) :
    HasDerivAt (fun ε => vonNeumannEntropy (fam ε)) 0 0 := by
  have := entropy_hasDerivAt hf (tangent h ρ.mat) fam hfam
  rwa [tangent_modEnergy_zero] at this

/-- **THEOREM**. Under `ModularIsBoost ρ`, the boost charge does not change at first order under a
reversible change of `ρ`: `Re tr(i[h, ρ] B) = 0`. -/
theorem tangent_boost_zero {ρ : DensityMatrix ι} (M : ModularIsBoost ρ) (h : Matrix ι ι ℂ) :
    (tangent h ρ.mat * M.boost).trace.re = 0 := by
  have hK := tangent_modEnergy_zero ρ h
  rw [M.modHam_eq, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_tangent, smul_zero, add_zero,
    smul_eq_mul, Complex.re_ofReal_mul] at hK
  have hc : (2 * Real.pi / M.ħ : ℝ) ≠ 0 := by
    have := M.ħ_pos; positivity
  exact (mul_eq_zero.mp hK).resolve_left hc

/-- **THEOREM**. Unitary conjugation does not change the von Neumann entropy. -/
theorem entropy_conj {ρ σ : DensityMatrix ι} {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1)
    (h : σ.mat = U * ρ.mat * Uᴴ) : vonNeumannEntropy σ = vonNeumannEntropy ρ :=
  CutEntropy.specEntropy_conj σ.isHermitian ρ.isHermitian hU h

/-- **THEOREM**. A state proportional to the identity has every eigenvalue equal to the constant. -/
theorem ew_of_scalar (ρ : DensityMatrix ι) (c : ℝ) (h : ρ.mat = (c : ℂ) • (1 : Matrix ι ι ℂ))
    (i : ι) : ew ρ i = c := by
  have hD : diagonal (fun i => ((ew ρ i : ℝ) : ℂ)) = star (eb ρ) * ρ.mat * eb ρ := by
    have e : ρ.mat = eb ρ * diagonal (fun i => ((ew ρ i : ℝ) : ℂ)) * star (eb ρ) := mat_eq_spec ρ
    rw [e]
    calc diagonal (fun i => ((ew ρ i : ℝ) : ℂ))
        = (star (eb ρ) * eb ρ) * diagonal (fun i => ((ew ρ i : ℝ) : ℂ)) *
            (star (eb ρ) * eb ρ) := by rw [eb_star_mul, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, eb_star_mul] at hD
  have := congrFun (congrFun hD i) i
  simp only [diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one] at this
  exact_mod_cast this

/-- **THEOREM**. The modular Hamiltonian of a state proportional to the identity is a multiple of
the identity: `K = −(ln c) · 1`. -/
theorem modHam_of_scalar (ρ : DensityMatrix ι) (c : ℝ)
    (h : ρ.mat = (c : ℂ) • (1 : Matrix ι ι ℂ)) :
    modHam ρ = ((-Real.log c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
  rw [modHam_eq_spec, ← spec_one ρ, spec_smul]
  refine spec_congr ρ fun i => ?_
  rw [ew_of_scalar ρ c h i]
  push_cast; ring

/-- **THEOREM** (a maximally mixed sector is stationary under every variation). If `ρ` is a
faithful multiple of the identity, then along any family equal to `ρ + ε δ` near `0` (reversible or
not, crossing a cut or not) the entropy has derivative `0` at `0`. -/
theorem scalar_entropy_hasDerivAt {ρ : DensityMatrix ι} (hf : Faithful ρ) (c : ℝ)
    (h : ρ.mat = (c : ℂ) • (1 : Matrix ι ι ℂ)) (δ : Matrix ι ι ℂ) (fam : ℝ → DensityMatrix ι)
    (hfam : ∀ᶠ ε in 𝓝 (0 : ℝ), (fam ε).mat = ρ.mat + (ε : ℂ) • δ) :
    HasDerivAt (fun ε => vonNeumannEntropy (fam ε)) 0 0 := by
  have hd := entropy_hasDerivAt hf δ fam hfam
  rwa [modHam_of_scalar ρ c h, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
    trace_eq_zero_of_line δ fam hfam, smul_zero, Complex.zero_re] at hd

end Tangent

/-! ## §2. Two sectors of one region: the link sector and the matter sector -/

section Sectors

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The marginal on the first factor (the link sector): trace out the second. -/
def margL (ρ : DensityMatrix (A × B)) : DensityMatrix A where
  mat := partialTraceRight ρ.mat
  posSemidef := Quantum.partialTraceRight_posSemidef ρ.posSemidef
  trace_eq_one := by
    rw [partialTraceRight_eq_quantum, Quantum.partialTraceRight_trace]; exact ρ.trace_eq_one

/-- The marginal on the second factor (the matter sector): trace out the first. -/
def margM (ρ : DensityMatrix (A × B)) : DensityMatrix B where
  mat := partialTraceLeft ρ.mat
  posSemidef := Quantum.partialTraceLeft_posSemidef ρ.posSemidef
  trace_eq_one := by
    rw [partialTraceLeft_eq_quantum, Quantum.partialTraceLeft_trace]; exact ρ.trace_eq_one

theorem partialTraceLeft_apply (X : Matrix (A × B) (A × B) ℂ) (j j' : B) :
    partialTraceLeft X j j' = ∑ i, X (i, j) (i, j') := rfl

theorem partialTraceRight_apply (X : Matrix (A × B) (A × B) ℂ) (i i' : A) :
    partialTraceRight X i i' = ∑ j, X (i, j) (i', j) := rfl

theorem partialTraceLeft_add_smul (X Y : Matrix (A × B) (A × B) ℂ) (c : ℂ) :
    partialTraceLeft (X + c • Y) = partialTraceLeft X + c • partialTraceLeft Y := by
  ext j j'
  simp only [partialTraceLeft_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, Finset.mul_sum]

theorem partialTraceRight_add_smul (X Y : Matrix (A × B) (A × B) ℂ) (c : ℂ) :
    partialTraceRight (X + c • Y) = partialTraceRight X + c • partialTraceRight Y := by
  ext i i'
  simp only [partialTraceRight_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, Finset.mul_sum]

/-- **THEOREM**. The marginals of a product: `tr_L(ρ_L ⊗ ρ_M) = (tr ρ_L) ρ_M`. -/
theorem partialTraceLeft_kron (X : Matrix A A ℂ) (Y : Matrix B B ℂ) :
    partialTraceLeft (X ⊗ₖ Y) = X.trace • Y := by
  ext j j'
  simp only [partialTraceLeft_apply, kronecker_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag, Finset.sum_mul]

theorem partialTraceRight_kron (X : Matrix A A ℂ) (Y : Matrix B B ℂ) :
    partialTraceRight (X ⊗ₖ Y) = Y.trace • X := by
  ext i i'
  simp only [partialTraceRight_apply, kronecker_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The effective generator a joint generator `H` induces on the matter sector, at a link state
`ρ_L`: `h_M = tr_L((ρ_L ⊗ 1) H)`. -/
def effM (ρL : Matrix A A ℂ) (H : Matrix (A × B) (A × B) ℂ) : Matrix B B ℂ :=
  Matrix.of fun j l => ∑ i, ∑ k, ρL i k * H (k, j) (i, l)

/-- The effective generator on the link sector, at a matter state `ρ_M`:
`h_L = tr_M((1 ⊗ ρ_M) H)`. -/
def effL (ρM : Matrix B B ℂ) (H : Matrix (A × B) (A × B) ℂ) : Matrix A A ℂ :=
  Matrix.of fun i k => ∑ j, ∑ l, ρM j l * H (i, l) (k, j)

theorem partialTraceLeft_mul_kron (ρL : Matrix A A ℂ) (ρM : Matrix B B ℂ)
    (H : Matrix (A × B) (A × B) ℂ) :
    partialTraceLeft (H * (ρL ⊗ₖ ρM)) = effM ρL H * ρM := by
  ext j j'
  simp only [partialTraceLeft, Matrix.mul_apply, kronecker_apply, effM, Matrix.of_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, y]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem partialTraceLeft_kron_mul (ρL : Matrix A A ℂ) (ρM : Matrix B B ℂ)
    (H : Matrix (A × B) (A × B) ℂ) :
    partialTraceLeft ((ρL ⊗ₖ ρM) * H) = ρM * effM ρL H := by
  ext j j'
  simp only [partialTraceLeft, Matrix.mul_apply, kronecker_apply, effM, Matrix.of_apply,
    Fintype.sum_prod_type, Finset.mul_sum]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem partialTraceRight_mul_kron (ρL : Matrix A A ℂ) (ρM : Matrix B B ℂ)
    (H : Matrix (A × B) (A × B) ℂ) :
    partialTraceRight (H * (ρL ⊗ₖ ρM)) = effL ρM H * ρL := by
  ext i i'
  simp only [partialTraceRight, Matrix.mul_apply, kronecker_apply, effL, Matrix.of_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, x]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem partialTraceRight_kron_mul (ρL : Matrix A A ℂ) (ρM : Matrix B B ℂ)
    (H : Matrix (A × B) (A × B) ℂ) :
    partialTraceRight ((ρL ⊗ₖ ρM) * H) = ρL * effL ρM H := by
  ext i i'
  simp only [partialTraceRight, Matrix.mul_apply, kronecker_apply, effL, Matrix.of_apply,
    Fintype.sum_prod_type, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

/-- **THEOREM** (what a reversible change of the region does to the matter sector, at first order).
At a product reference `ρ_L ⊗ ρ_M`, the matter marginal of the tangent `i[H, ρ_L ⊗ ρ_M]` of any
reversible change of the whole region is the tangent `i[h_M, ρ_M]` of a reversible change of the
matter sector alone, `h_M = tr_L((ρ_L ⊗ 1) H)`. -/
theorem partialTraceLeft_tangent (ρL : Matrix A A ℂ) (ρM : Matrix B B ℂ)
    (H : Matrix (A × B) (A × B) ℂ) :
    partialTraceLeft (tangent H (ρL ⊗ₖ ρM)) = tangent (effM ρL H) ρM := by
  have e : tangent H (ρL ⊗ₖ ρM) = H * (ρL ⊗ₖ ρM) + (-1 : ℂ) • ((ρL ⊗ₖ ρM) * H) +
      (Complex.I - 1) • (H * (ρL ⊗ₖ ρM) - (ρL ⊗ₖ ρM) * H) := by
    rw [tangent]; module
  ext j j'
  simp only [tangent, partialTraceLeft_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [← partialTraceLeft_apply (H * (ρL ⊗ₖ ρM)), ← partialTraceLeft_apply ((ρL ⊗ₖ ρM) * H),
    partialTraceLeft_mul_kron, partialTraceLeft_kron_mul]

/-- **THEOREM**. The same for the link sector: `tr_M i[H, ρ_L ⊗ ρ_M] = i[h_L, ρ_L]`. -/
theorem partialTraceRight_tangent (ρL : Matrix A A ℂ) (ρM : Matrix B B ℂ)
    (H : Matrix (A × B) (A × B) ℂ) :
    partialTraceRight (tangent H (ρL ⊗ₖ ρM)) = tangent (effL ρM H) ρL := by
  ext i i'
  simp only [tangent, partialTraceRight_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [← partialTraceRight_apply (H * (ρL ⊗ₖ ρM)), ← partialTraceRight_apply ((ρL ⊗ₖ ρM) * H),
    partialTraceRight_mul_kron, partialTraceRight_kron_mul]

/-- **THEOREM** (step 1: reversible changes inside a region at a product reference). Let the region's
joint state on (link sector) ⊗ (matter sector) be the product `ρ_L ⊗ ρ_M` of faithful states, and
vary it along the tangent `i[H, ρ_L ⊗ ρ_M]` of any reversible change `e^{iεH}` of the region. Then
the link sector's entropy and the matter sector's entropy each have derivative `0`, and so has their
sum. -/
theorem reversible_inside_stationary {ρL : DensityMatrix A} {ρM : DensityMatrix B}
    (hL : Faithful ρL) (hM : Faithful ρM) (H : Matrix (A × B) (A × B) ℂ)
    (fam : ℝ → DensityMatrix (A × B))
    (hfam : ∀ᶠ ε in 𝓝 (0 : ℝ),
      (fam ε).mat = ρL.mat ⊗ₖ ρM.mat + (ε : ℂ) • tangent H (ρL.mat ⊗ₖ ρM.mat)) :
    HasDerivAt (fun ε => vonNeumannEntropy (margL (fam ε))) 0 0 ∧
      HasDerivAt (fun ε => vonNeumannEntropy (margM (fam ε))) 0 0 ∧
      HasDerivAt (fun ε => vonNeumannEntropy (margL (fam ε)) +
        vonNeumannEntropy (margM (fam ε))) 0 0 := by
  have h1 : HasDerivAt (fun ε => vonNeumannEntropy (margL (fam ε))) 0 0 := by
    refine tangent_entropy_hasDerivAt hL (effL ρM.mat H) (fun ε => margL (fam ε)) ?_
    filter_upwards [hfam] with ε hε
    simp only [margL]
    rw [hε, partialTraceRight_add_smul, partialTraceRight_kron, partialTraceRight_tangent,
      ρM.trace_eq_one, one_smul]
  have h2 : HasDerivAt (fun ε => vonNeumannEntropy (margM (fam ε))) 0 0 := by
    refine tangent_entropy_hasDerivAt hM (effM ρL.mat H) (fun ε => margM (fam ε)) ?_
    filter_upwards [hfam] with ε hε
    simp only [margM]
    rw [hε, partialTraceLeft_add_smul, partialTraceLeft_kron, partialTraceLeft_tangent,
      ρL.trace_eq_one, one_smul]
  refine ⟨h1, h2, ?_⟩
  have := h1.add h2
  rw [add_zero] at this
  exact this

/-- **THEOREM** (step 3: which matter variations a reversible change of the region reaches, at first
order). At a product reference, the matter marginals of the tangents `i[H, ρ_L ⊗ ρ_M]` of reversible
changes of the region are exactly the tangents `i[h, ρ_M]` of reversible changes of the matter
sector alone. -/
theorem reachable_matter_iff (ρL : DensityMatrix A) (ρM : Matrix B B ℂ) (δ : Matrix B B ℂ) :
    (∃ H : Matrix (A × B) (A × B) ℂ, partialTraceLeft (tangent H (ρL.mat ⊗ₖ ρM)) = δ) ↔
      ∃ h : Matrix B B ℂ, δ = tangent h ρM := by
  constructor
  · rintro ⟨H, rfl⟩
    exact ⟨effM ρL.mat H, partialTraceLeft_tangent _ _ _⟩
  · rintro ⟨h, rfl⟩
    refine ⟨(1 : Matrix A A ℂ) ⊗ₖ h, ?_⟩
    rw [partialTraceLeft_tangent]
    congr 1
    ext j l
    have htr : ∑ i, ρL.mat i i = 1 := ρL.trace_eq_one
    simp only [effM, Matrix.of_apply, kronecker_apply, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← Finset.sum_mul, htr, one_mul]

end Sectors

/-! ## §3. The region as one side of a cut of a pure whole -/

section Region

open Unification.EntanglementSharedStructure (IsPureState IsUnitary reducedLeft reducedLeft_mat
  localUnitary_isPureState)

variable {Y Z : Type*} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- **THEOREM**. For a pure whole with coefficient matrix `C` across a cut, a reversible change `U`
inside the region and `W` outside it act on the region's state as `ρ ↦ U ρ Uᴴ`: the outside change
does nothing to it. -/
theorem reducedLeft_local {C : Matrix Y Z ℂ} (hC : IsPureState C) {U : Matrix Y Y ℂ}
    {W : Matrix Z Z ℂ} (hU : IsUnitary U) (hW : IsUnitary W) :
    (reducedLeft (U * C * Wᵀ) (localUnitary_isPureState hU hW hC)).mat =
      U * (reducedLeft C hC).mat * Uᴴ := by
  rw [reducedLeft_mat, reducedLeft_mat]
  have hWt : Wᵀ * (Wᵀ)ᴴ = 1 := by
    have h := congrArg Matrix.transpose hW.2
    rw [Matrix.transpose_mul, Matrix.transpose_one] at h
    have hct : (Wᴴ)ᵀ = (Wᵀ)ᴴ := by ext i j; simp
    rwa [hct] at h
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc U * C * Wᵀ * ((Wᵀ)ᴴ * (Cᴴ * Uᴴ)) = U * C * (Wᵀ * (Wᵀ)ᴴ) * (Cᴴ * Uᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = U * (C * Cᴴ) * Uᴴ := by rw [hWt, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- **THEOREM** (the region's entropy, inside a pure whole). Reversible changes inside the region
and outside it leave the region's entropy unchanged, exactly. (`CutEntropy.entropy_blind`.) -/
theorem region_entropy_blind {C : Matrix Y Z ℂ} (hC : IsPureState C) {U : Matrix Y Y ℂ}
    {W : Matrix Z Z ℂ} (hU : IsUnitary U) (hW : IsUnitary W) :
    vonNeumannEntropy (reducedLeft (U * C * Wᵀ) (localUnitary_isPureState hU hW hC)) =
      vonNeumannEntropy (reducedLeft C hC) :=
  entropy_conj hU.2 (reducedLeft_local hC hU hW)

end Region

end

end Unification.RegistrationCore.CutStationarity
