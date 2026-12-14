import Unification.CenteredKernel
import Unification.Quantum.Dynamics
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Two-mode transfer for the centered Euler–Zeitlin field

On the five-point torus the centered row index is the physical frequency plus two.
All computations use the vorticity field and the centered Laplacian of the library.
-/

namespace Unification.TorusShellTransfer

open Matrix Whole CenteredKernel
open scoped BigOperators Matrix.Norms.L2Operator

variable {ζ : ℂ} (hz : IsPrimitiveRoot ζ 5)

/-- A unit coefficient in the centered torus Fourier coordinates. -/
noncomputable def mode (k d : Fin 5) : Square 5 ℂ :=
  (centeredFourier hz).symm (Matrix.single k d 1)

theorem laplacian_mode (k d : Fin 5) :
    centeredLaplacian 5 ζ (mode hz k d) = centeredSymbol k d • mode hz k d := by
  apply (centeredFourier hz).injective
  ext i j
  rw [centeredLaplacian_fourier, map_smul]
  simp only [mode, LinearEquiv.apply_symm_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.single_apply]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; rfl
  · simp

private theorem mode_apply (k d i j : Fin 5) :
    mode hz k d i j = if i - j = d then (ζ ^ i.val) ^ k.val / (ζ ^ i.val) ^ 2 else 0 := by
  change (Matrix.of (fun (i k : Fin 5) => (ζ ^ i.val) ^ k.val / (ζ ^ i.val) ^ 2) *
    Matrix.single k d 1 : Square 5 ℂ) i (i - j) = _
  split_ifs with h
  · rw [h, Matrix.mul_single_apply_same]; simp
  · exact Matrix.mul_single_apply_of_ne _ _ _ _ _ h _

private theorem diagonal_mode : mode hz 3 0 = Matrix.diagonal (fun i : Fin 5 => ζ ^ i.val) := by
  ext i j
  rw [mode_apply]
  by_cases h : i = j
  · subst j
    simp [pow_succ, hz.ne_zero (by decide : 5 ≠ 0)]
  · simp [sub_eq_zero, h]

private theorem two_shell_bracket (d : Fin 5) :
    mode hz 3 0 * mode hz 2 d - mode hz 2 d * mode hz 3 0 =
      (1 - (ζ ^ d.val)⁻¹) • mode hz 3 d := by
  rw [diagonal_mode hz]
  ext i j
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
    mode_apply, smul_eq_mul, show (2 : Fin 5).val = 2 from rfl,
    show (3 : Fin 5).val = 3 from rfl]
  split_ifs with h
  · have hsum : j + d = i := by rw [← h]; abel
    have hpow : ζ ^ i.val = ζ ^ j.val * ζ ^ d.val := by
      rw [← hsum, Fin.val_add, ← pow_add]
      simpa only [← hz.eq_orderOf] using pow_mod_orderOf ζ (j.val + d.val)
    have hn := hz.ne_zero (by decide : 5 ≠ 0)
    rw [hpow]
    field_simp
  · simp

/-- For two Laplacian eigenmodes the difference of inverse eigenvalues multiplies
the commutator. The scalar freedom in the inverse stream function vanishes. -/
theorem field_two_eigenmodes {N : ℕ} {Δ inv : Square N ℂ →ₗ[ℂ] Square N ℂ}
    (hi : InverseModScalars ℂ Δ inv) {A B : Square N ℂ} {a b : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hA : Δ A = a • A) (hB : Δ B = b • B) :
    zeitlinField ℂ Δ inv (A + B) = (a⁻¹ - b⁻¹) • (A * B - B * A) := by
  let S := a⁻¹ • A + b⁻¹ • B
  have hS : Δ S = A + B := by simp [S, map_add, map_smul, hA, hB, smul_smul, ha, hb]
  obtain ⟨c, hc⟩ := hi S
  rw [hS] at hc
  simp only [zeitlinField, hc, S, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, sub_smul, smul_sub, smul_add]
  abel

private theorem shell_10 : centeredSymbol (3 : Fin 5) 0 = 1 := by
  norm_num [centeredSymbol, show (ZMod.finEquiv 5 (0 : Fin 5)).valMinAbs = 0 from by decide]

private theorem shell_01 : centeredSymbol (2 : Fin 5) 1 = 1 := by
  unfold centeredSymbol
  rw [show (ZMod.finEquiv 5 (1 : Fin 5)).valMinAbs = 1 from by decide]
  norm_num

private theorem shell_02 : centeredSymbol (2 : Fin 5) 2 = 4 := by
  norm_num [centeredSymbol, show (ZMod.finEquiv 5 (2 : Fin 5)).valMinAbs = 2 from by decide]

private theorem shell_12 : centeredSymbol (3 : Fin 5) 2 = 5 := by
  norm_num [centeredSymbol, show (ZMod.finEquiv 5 (2 : Fin 5)).valMinAbs = 2 from by decide]

variable {inv : Square 5 ℂ →ₗ[ℂ] Square 5 ℂ}

/-- The complex Fourier input (1,0)+(0,1) has zero nonlinear field. -/
theorem equal_shell_cancellation (hi : InverseModScalars ℂ (centeredLaplacian 5 ζ) inv) :
    zeitlinField ℂ (centeredLaplacian 5 ζ) inv (mode hz 3 0 + mode hz 2 1) = 0 := by
  rw [field_two_eigenmodes hi (a := (1 : ℂ)) (b := (1 : ℂ)) one_ne_zero one_ne_zero
    (by simpa [shell_10] using laplacian_mode hz 3 0)
    (by simpa [shell_01] using laplacian_mode hz 2 1)]
  simp

/-- For the input (1,0)+(0,2), the only output mode is (1,2), on shell five. -/
theorem unequal_shell_transfer (hi : InverseModScalars ℂ (centeredLaplacian 5 ζ) inv) :
    zeitlinField ℂ (centeredLaplacian 5 ζ) inv (mode hz 3 0 + mode hz 2 2) =
      ((3 / 4 : ℂ) * (1 - (ζ ^ 2)⁻¹)) • mode hz 3 2 := by
  rw [field_two_eigenmodes hi (a := (1 : ℂ)) (b := (4 : ℂ)) one_ne_zero (by norm_num)
    (by simpa [shell_10] using laplacian_mode hz 3 0)
    (by simpa [shell_02] using laplacian_mode hz 2 2), two_shell_bracket, smul_smul]
  norm_num

/-- The predicted output is nonzero and has Laplacian eigenvalue five. -/
theorem transfer_nonzero_on_five (hi : InverseModScalars ℂ (centeredLaplacian 5 ζ) inv) :
    let V := zeitlinField ℂ (centeredLaplacian 5 ζ) inv (mode hz 3 0 + mode hz 2 2)
    V ≠ 0 ∧ centeredLaplacian 5 ζ V = (5 : ℂ) • V := by
  dsimp only
  rw [unequal_shell_transfer hz hi]
  have hm : mode hz 3 2 ≠ 0 := by
    intro he
    have h := congrArg (fun M : Square 5 ℂ => centeredFourier hz M 3 2) he
    simp [mode] at h
  have hp : ζ ^ 2 ≠ 1 := hz.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  constructor
  · exact smul_ne_zero (mul_ne_zero (by norm_num)
      (sub_ne_zero.mpr (by simpa [eq_comm] using hp))) hm
  · rw [map_smul, laplacian_mode, shell_12, smul_comm]

/-- The initially absent (1,2) Fourier coefficient has the predicted nonzero
first derivative on any differentiable complexified trajectory through this input. -/
theorem shell_five_onset (hi : InverseModScalars ℂ (centeredLaplacian 5 ζ) inv)
    {W : ℝ → Square 5 ℂ} {t : ℝ} (hW : W t = mode hz 3 0 + mode hz 2 2)
    (hODE : HasDerivAt W (zeitlinField ℂ (centeredLaplacian 5 ζ) inv (W t)) t) :
    centeredFourier hz (W t) 3 2 = 0 ∧
      HasDerivAt (fun s => centeredFourier hz (W s) 3 2)
        ((3 / 4 : ℂ) * (1 - (ζ ^ 2)⁻¹)) t := by
  constructor
  · simp [hW, mode]
  · let readCoeff : Square 5 ℂ →L[ℝ] ℂ :=
      ((Matrix.entryLinearMap ℝ ℂ (3 : Fin 5) (2 : Fin 5)).comp
        ((centeredFourier hz).toLinearMap.restrictScalars ℝ)).toContinuousLinearMap
    have hd := readCoeff.hasFDerivAt.comp_hasDerivAt t hODE
    change HasDerivAt (fun s => centeredFourier hz (W s) 3 2)
      (centeredFourier hz (zeitlinField ℂ (centeredLaplacian 5 ζ) inv (W t)) 3 2) t at hd
    rw [hW, unequal_shell_transfer hz hi, map_smul] at hd
    simpa [mode] using hd

/-- Canonical linear inverse modulo scalars for `centeredLaplacian 5 ζ`, discharged
unconditionally from `CenteredKernel.centeredLaplacian_exists_inverseModScalars`. -/
noncomputable def canonicalInv : Square 5 ℂ →ₗ[ℂ] Square 5 ℂ :=
  (centeredLaplacian_exists_inverseModScalars hz).choose

/-- `canonicalInv hz` satisfies `Whole.InverseModScalars` unconditionally. -/
theorem canonicalInv_spec :
    InverseModScalars ℂ (centeredLaplacian 5 ζ) (canonicalInv hz) :=
  (centeredLaplacian_exists_inverseModScalars hz).choose_spec

/-- Unconditional equal-shell cancellation on the five-point centered torus,
with `InverseModScalars` discharged via `CenteredKernel.centeredLaplacian_exists_inverseModScalars`. -/
theorem equal_shell_cancellation_unconditional :
    zeitlinField ℂ (centeredLaplacian 5 ζ) (canonicalInv hz) (mode hz 3 0 + mode hz 2 1) = 0 :=
  equal_shell_cancellation hz (canonicalInv_spec hz)

/-- Unconditional unequal-shell transfer on the five-point centered torus,
with `InverseModScalars` discharged via `CenteredKernel.centeredLaplacian_exists_inverseModScalars`. -/
theorem unequal_shell_transfer_unconditional :
    zeitlinField ℂ (centeredLaplacian 5 ζ) (canonicalInv hz) (mode hz 3 0 + mode hz 2 2) =
      ((3 / 4 : ℂ) * (1 - (ζ ^ 2)⁻¹)) • mode hz 3 2 :=
  unequal_shell_transfer hz (canonicalInv_spec hz)

/-- Unconditional nonzero shell-five transfer on the five-point centered torus,
with `InverseModScalars` discharged via `CenteredKernel.centeredLaplacian_exists_inverseModScalars`. -/
theorem transfer_nonzero_on_five_unconditional :
    let V := zeitlinField ℂ (centeredLaplacian 5 ζ) (canonicalInv hz) (mode hz 3 0 + mode hz 2 2)
    V ≠ 0 ∧ centeredLaplacian 5 ζ V = (5 : ℂ) • V :=
  transfer_nonzero_on_five hz (canonicalInv_spec hz)

/-- Unconditional shell-five onset along any differentiable trajectory of the canonical
five-point centered Euler–Zeitlin field, with `InverseModScalars` discharged via
`CenteredKernel.centeredLaplacian_exists_inverseModScalars`. -/
theorem shell_five_onset_unconditional
    {W : ℝ → Square 5 ℂ} {t : ℝ} (hW : W t = mode hz 3 0 + mode hz 2 2)
    (hODE : HasDerivAt W (zeitlinField ℂ (centeredLaplacian 5 ζ) (canonicalInv hz) (W t)) t) :
    centeredFourier hz (W t) 3 2 = 0 ∧
      HasDerivAt (fun s => centeredFourier hz (W s) 3 2)
        ((3 / 4 : ℂ) * (1 - (ζ ^ 2)⁻¹)) t :=
  shell_five_onset hz (canonicalInv_spec hz) hW hODE

open Filter
open scoped Topology

/-- Two initially absent vorticity coefficients on shells ten and two with equal
nonzero derivative magnitudes have enstrophy ratio tending to one. Weighting
each squared amplitude by its inverse eigenvalue gives a shell-two to
shell-ten kinetic-energy ratio tending to five. The ratios concern the two
specified coefficients. -/
theorem matched_ratio_onset {high low : ℝ → ℂ} {H L : ℂ} {t₀ : ℝ}
    (hHighZero : high t₀ = 0) (hLowZero : low t₀ = 0)
    (hHigh : HasDerivAt high H t₀) (hLow : HasDerivAt low L t₀)
    (hNorm : ‖H‖ = ‖L‖) (hPos : 0 < ‖H‖) :
    Tendsto (fun t => ‖low t‖ ^ 2 / ‖high t‖ ^ 2) (𝓝[≠] t₀) (𝓝 1) ∧
    Tendsto (fun t => (‖low t‖ ^ 2 / 2) / (‖high t‖ ^ 2 / 10)) (𝓝[≠] t₀) (𝓝 5) := by
  have slopeRatio := (hLow.tendsto_slope.norm.pow 2).div (hHigh.tendsto_slope.norm.pow 2)
    (pow_ne_zero 2 hPos.ne')
  rw [← hNorm, div_self (pow_ne_zero 2 hPos.ne')] at slopeRatio
  have ratio : Tendsto (fun t => ‖low t‖ ^ 2 / ‖high t‖ ^ 2) (𝓝[≠] t₀) (𝓝 1) := by
    apply slopeRatio.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hdiff : t - t₀ ≠ 0 := sub_ne_zero.mpr ht
    simp only [slope_def_module, hHighZero, hLowZero, sub_zero, norm_smul, mul_pow]
    apply mul_div_mul_left
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (inv_ne_zero hdiff))
  refine ⟨ratio, ?_⟩
  convert (tendsto_const_nhds (x := (5 : ℝ))).mul ratio using 1
  · funext t
    ring
  · norm_num

end Unification.TorusShellTransfer

#print axioms Unification.TorusShellTransfer.laplacian_mode
#print axioms Unification.TorusShellTransfer.field_two_eigenmodes
#print axioms Unification.TorusShellTransfer.equal_shell_cancellation
#print axioms Unification.TorusShellTransfer.unequal_shell_transfer
#print axioms Unification.TorusShellTransfer.transfer_nonzero_on_five
#print axioms Unification.TorusShellTransfer.shell_five_onset
#print axioms Unification.TorusShellTransfer.canonicalInv_spec
#print axioms Unification.TorusShellTransfer.equal_shell_cancellation_unconditional
#print axioms Unification.TorusShellTransfer.unequal_shell_transfer_unconditional
#print axioms Unification.TorusShellTransfer.transfer_nonzero_on_five_unconditional
#print axioms Unification.TorusShellTransfer.shell_five_onset_unconditional
#print axioms Unification.TorusShellTransfer.matched_ratio_onset
