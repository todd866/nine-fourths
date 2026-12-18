import Unification.TorusShellTransfer
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Matched transfers on the skew-Hermitian centered torus

The row-phase Fourier convention assigns phase ζ^(ai) to the entry (i,i−d)
of the mode indexed by (a,d). At N=7 the first triad and its reflected partner
are both resolved without aliasing.
-/
namespace Unification.TorusMatchedTransfer

open Whole CenteredKernel Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {ζ : ℂ} (hz : IsPrimitiveRoot ζ 7)

private def phase (ζ : ℂ) (i : Fin 7) : ℂ := ζ ^ i.val

include hz

private theorem phase_add (i j : Fin 7) : phase ζ (i+j) = phase ζ i * phase ζ j := by
  unfold phase
  rw [Fin.val_add, ← pow_add]
  simpa only [← hz.eq_orderOf] using pow_mod_orderOf ζ (i.val+j.val)

private theorem phase_ne (i : Fin 7) : phase ζ i ≠ 0 := pow_ne_zero _ (hz.ne_zero (by decide))

private theorem star_phase (i : Fin 7) : star (phase ζ i) = (phase ζ i)⁻¹ := by
  have hn : ‖phase ζ i‖ = 1 := by simp [phase, norm_pow, hz.norm'_eq_one (by decide)]
  have hs : Complex.normSq (phase ζ i) = 1 := by rw [Complex.normSq_eq_norm_sq, hn, one_pow]
  rw [Complex.inv_def, hs]
  norm_num

/-- A Fourier mode in the row-phase convention of the centered Laplacian. -/
noncomputable def wave (ζ : ℂ) (a : ℤ) (d : Fin 7) : Square 7 ℂ :=
  Matrix.of fun i j => if i = j + d then phase ζ i ^ a else 0

private theorem wave_mul (a b : ℤ) (d e : Fin 7) :
    wave ζ a d * wave ζ b e = (phase ζ d ^ (-b)) • wave ζ (a+b) (d+e) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (j+e)]
  · simp only [wave, of_apply, Matrix.smul_apply, smul_eq_mul, ite_true]
    rw [show j + e + d = j + (d+e) by abel]
    split_ifs with h
    · have hij : i = (j+e)+d := by rw [h]; abel
      rw [zpow_add₀ (phase_ne hz i), hij, phase_add hz, mul_zpow, _root_.zpow_neg]
      field_simp [phase_ne hz]
      rw [mul_zpow]
    · simp
  · intro k _ hk
    simp [wave, hk]
  · simp

private theorem wave_star (a : ℤ) (d : Fin 7) :
    (wave ζ a d)ᴴ = (phase ζ d ^ (-a)) • wave ζ (-a) (-d) := by
  ext i j
  simp only [conjTranspose_apply, wave, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : j = i + d
  · have hi : i = j + -d := by rw [h]; abel
    rw [ite_eq_left h, ite_eq_left hi]
    rw [h, phase_add hz, mul_zpow]
    simp only [star_mul, star_zpow₀, star_phase hz, _root_.inv_zpow, _root_.zpow_neg]
  · have hi : i ≠ j + -d := by intro hh; apply h; rw [hh]; abel
    simp [h,hi]

private theorem wave_construction (a : ℤ) (k d : Fin 7) (hk : (k.val : ℤ) - 3 = a) :
    wave ζ a d = (centeredFourier hz).symm (Matrix.single k d 1) := by
  ext i j
  change (if i = j + d then phase ζ i ^ a else 0) =
    (Matrix.of (fun (i k : Fin 7) => (ζ ^ i.val) ^ k.val / (ζ ^ i.val) ^ 3) *
      Matrix.single k d 1 : Square 7 ℂ) i (i-j)
  by_cases hh : i-j = d
  · have h' : i = j+d := by rw [← hh]; abel
    rw [ite_eq_left h', hh, Matrix.mul_single_apply_same, of_apply, mul_one, ← hk,
      zpow_sub₀ (phase_ne hz i)]
    rfl
  · have h' : i ≠ j+d := by intro h; apply hh; rw [h]; abel
    rw [ite_eq_right h', Matrix.mul_single_apply_of_ne _ _ _ _ _ hh]

private theorem wave_fourier (a : ℤ) (k d : Fin 7) (hk : (k.val : ℤ) - 3 = a) :
    centeredFourier hz (wave ζ a d) = Matrix.single k d 1 := by
  rw [wave_construction hz a k d hk, LinearEquiv.apply_symm_apply]

private theorem wave_eigen (a : ℤ) (k d : Fin 7) (hk : (k.val : ℤ) - 3 = a) :
    centeredLaplacian 7 ζ (wave ζ a d) = centeredSymbol k d • wave ζ a d := by
  apply (centeredFourier hz).injective
  ext i j
  rw [centeredLaplacian_fourier, map_smul, wave_fourier hz a k d hk]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  split_ifs with h
  · rcases h with ⟨rfl,rfl⟩; rfl
  · simp

/-- Include the conjugate Fourier partner so that the result is a real fluid vorticity. -/
noncomputable def skewWave (ζ : ℂ) (a : ℤ) (d : Fin 7) : Square 7 ℂ :=
  wave ζ a d - (wave ζ a d)ᴴ

/-- The (1,0) and (2,1) input waves, each completed by its negative adjoint. -/
noncomputable def input (ζ : ℂ) : Square 7 ℂ := skewWave ζ 1 0 + skewWave ζ 2 1

omit hz in
theorem input_skew : (input ζ)ᴴ = -input ζ := by
  simp only [input, skewWave, conjTranspose_add, conjTranspose_sub, conjTranspose_conjTranspose]
  abel

private theorem skew_eigen (a : ℤ) (k l d : Fin 7) (c : ℂ)
    (hk : (k.val : ℤ) - 3 = a) (hl : (l.val : ℤ) - 3 = -a)
    (hc : centeredSymbol k d = c) (hc' : centeredSymbol l (-d) = c) :
    centeredLaplacian 7 ζ (skewWave ζ a d) = c • skewWave ζ a d := by
  rw [skewWave, wave_star hz, map_sub, map_smul, wave_eigen hz a k d hk,
    wave_eigen hz (-a) l (-d) hl, hc, hc', smul_sub, smul_comm (phase ζ d ^ (-a)) c]

omit hz in
private theorem symbol_value (k d : Fin 7) (j : ℤ)
    (hj : (ZMod.finEquiv 7 d).valMinAbs = j) :
    centeredSymbol k d = ((k.val : ℂ) - 3)^2 + (j : ℂ)^2 := by
  unfold centeredSymbol
  rw [hj]
  norm_num

omit hz in
/-- The prime and composite output shell labels in the centered Fourier ordering. -/
theorem output_shells : centeredSymbol (6 : Fin 7) 1 = 10 ∧ centeredSymbol (2 : Fin 7) 6 = 2 := by
  constructor
  · rw [symbol_value 6 1 1 (by decide)]; norm_num
  · rw [symbol_value 2 6 (-1) (by decide)]; norm_num

private theorem input_field {inv : Square 7 ℂ →ₗ[ℂ] Square 7 ℂ}
    (hi : InverseModScalars ℂ (centeredLaplacian 7 ζ) inv) :
    zeitlinField ℂ (centeredLaplacian 7 ζ) inv (input ζ) =
      (4/5 : ℂ) • (skewWave ζ 1 0 * skewWave ζ 2 1 - skewWave ζ 2 1 * skewWave ζ 1 0) := by
  have hA := skew_eigen hz 1 4 2 0 1 (by decide) (by decide)
    (by rw [symbol_value _ _ 0 (by decide)]; norm_num)
    (by rw [symbol_value _ _ 0 (by decide)]; norm_num)
  have hB := skew_eigen hz 2 5 1 1 5 (by decide) (by decide)
    (by rw [symbol_value _ _ 1 (by decide)]; norm_num)
    (by rw [symbol_value _ _ (-1) (by decide)]; norm_num)
  rw [input, TorusShellTransfer.field_two_eigenmodes hi one_ne_zero (by norm_num : (5:ℂ) ≠ 0) hA hB]
  norm_num

/-- The two projected field values differ by precisely the unit phase ζ⁻¹. -/
theorem matched_coefficients {inv : Square 7 ℂ →ₗ[ℂ] Square 7 ℂ}
    (hi : InverseModScalars ℂ (centeredLaplacian 7 ζ) inv) :
    let V := centeredFourier hz (zeitlinField ℂ (centeredLaplacian 7 ζ) inv (input ζ))
    V 6 1 = (4/5 : ℂ) * (1 - ζ⁻¹) ∧
      V 2 6 = ζ⁻¹ * ((4/5 : ℂ) * (1 - ζ⁻¹)) := by
  dsimp only
  rw [input_field hz hi]
  simp only [skewWave, wave_star hz, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    wave_mul hz, map_smul, map_sub]
  have f3 := wave_fourier hz 3 6 1 (by decide)
  have f1 := wave_fourier hz 1 4 1 (by decide)
  have fm1 := wave_fourier hz (-1) 2 (-1) (by decide)
  have fm3 := wave_fourier hz (-3) 0 (-1) (by decide)
  have h6 : ζ ^ 6 = ζ⁻¹ := by
    rw [← one_div, eq_div_iff (hz.ne_zero (by decide)), ← pow_succ]
    exact hz.pow_eq_one
  norm_num [show (-1 : Fin 7) = 6 from by decide, f3, f1, fm1, fm3, phase, h6, Matrix.single_apply]
  constructor
  · ring
  · simp only [ite_eq_left (show (-1 : Fin 7) = 6 from by decide)]
    field_simp [hz.ne_zero (by decide : 7 ≠ 0)]
    ring

/-- Both measured shells start with zero amplitude in the measured coordinates. -/
theorem input_projection_zero :
    centeredFourier hz (input ζ) 6 1 = 0 ∧ centeredFourier hz (input ζ) 2 6 = 0 := by
  have fA := wave_fourier hz 1 4 0 (by decide)
  have fB := wave_fourier hz 2 5 1 (by decide)
  have fA' := wave_fourier hz (-1) 2 0 (by decide)
  have fB' := wave_fourier hz (-2) 1 (-1) (by decide)
  norm_num [input, skewWave, wave_star hz, fA, fB, fA', fB',
    show (-1 : Fin 7) = 6 from by decide, Matrix.single_apply]

/-- For this real skew-Hermitian initial vorticity the centered Euler–Zeitlin field
produces shell 10 and shell 2 with exactly the same nonzero amplitude rate. -/
theorem matched_transfer {inv : Square 7 ℂ →ₗ[ℂ] Square 7 ℂ}
    (hi : InverseModScalars ℂ (centeredLaplacian 7 ζ) inv) :
    let V := centeredFourier hz (zeitlinField ℂ (centeredLaplacian 7 ζ) inv (input ζ))
    ‖V 6 1‖ = ‖V 2 6‖ ∧ 0 < ‖V 6 1‖ := by
  dsimp only
  obtain ⟨hp,hm⟩ := matched_coefficients hz hi
  rw [hp,hm,norm_mul ζ⁻¹, norm_inv, hz.norm'_eq_one (by decide), inv_one, one_mul]
  refine ⟨rfl, norm_pos_iff.mpr (mul_ne_zero (by norm_num) (sub_ne_zero.mpr ?_))⟩
  have hh : ζ ≠ 1 := hz.ne_one (by decide)
  simpa [eq_comm] using hh

private theorem deriv_coordinate {F : ℝ → Square 7 ℂ} {V : Square 7 ℂ}
    {t : ℝ} (hF : HasDerivAt F V t) (k d : Fin 7) :
    HasDerivAt (fun s => centeredFourier hz (F s) k d) (centeredFourier hz V k d) t :=
  let L : Square 7 ℂ →L[ℝ] ℂ := ((Matrix.entryLinearMap ℝ ℂ k d).comp
    ((centeredFourier hz).toLinearMap.restrictScalars ℝ)).toContinuousLinearMap
  L.hasFDerivAt.comp_hasDerivAt t hF

/-- Initial amplitude derivatives on any trajectory through the matched skew state.
The coordinate pair consists of shell 10 at (3,1) and shell 2 at (−1,−1). -/
theorem matched_onset {inv : Square 7 ℂ →ₗ[ℂ] Square 7 ℂ}
    (hi : InverseModScalars ℂ (centeredLaplacian 7 ζ) inv)
    {W : ℝ → Square 7 ℂ} {t : ℝ} (hW : W t = input ζ)
    (hODE : HasDerivAt W (zeitlinField ℂ (centeredLaplacian 7 ζ) inv (W t)) t) :
    let c := (4/5 : ℂ) * (1 - ζ⁻¹)
    HasDerivAt (fun s => (centeredFourier hz (W s) 6 1, centeredFourier hz (W s) 2 6))
      (c, ζ⁻¹ * c) t := by
  rw [hW] at hODE
  obtain ⟨hp, hm⟩ := matched_coefficients hz hi
  simpa only [hp, hm] using (deriv_coordinate hz hODE 6 1).prodMk (deriv_coordinate hz hODE 2 6)

open Filter
open scoped Topology

/-- Near the matched initial state, the two coordinate enstrophies approach equality.
Weighting each by its inverse Laplacian eigenvalue gives a 5:1 ratio of kinetic
energies for the prime-shell coordinate versus the composite-shell coordinate. -/
theorem matched_energy_ratios {inv : Square 7 ℂ →ₗ[ℂ] Square 7 ℂ}
    (hi : InverseModScalars ℂ (centeredLaplacian 7 ζ) inv)
    {W : ℝ → Square 7 ℂ} {t₀ : ℝ} (hW : W t₀ = input ζ)
    (hODE : HasDerivAt W (zeitlinField ℂ (centeredLaplacian 7 ζ) inv (W t₀)) t₀) :
    let high := fun t => centeredFourier hz (W t) 6 1
    let low := fun t => centeredFourier hz (W t) 2 6
    Tendsto (fun t => ‖low t‖ ^ 2 / ‖high t‖ ^ 2) (𝓝[≠] t₀) (𝓝 1) ∧
    Tendsto (fun t => (‖low t‖ ^ 2 / 2) / (‖high t‖ ^ 2 / 10)) (𝓝[≠] t₀) (𝓝 5) := by
  rw [hW] at hODE
  obtain ⟨hh, hl⟩ := input_projection_zero hz
  obtain ⟨heq, hpos⟩ := matched_transfer hz hi
  exact TorusShellTransfer.matched_ratio_onset (hW ▸ hh) (hW ▸ hl)
    (deriv_coordinate hz hODE 6 1) (deriv_coordinate hz hODE 2 6) heq hpos

/-- Canonical linear inverse modulo scalars for `centeredLaplacian 7 ζ`, discharged
unconditionally from `CenteredKernel.centeredLaplacian_exists_inverseModScalars`. -/
noncomputable def canonicalInv : Square 7 ℂ →ₗ[ℂ] Square 7 ℂ :=
  (centeredLaplacian_exists_inverseModScalars hz).choose

/-- `canonicalInv hz` satisfies `Whole.InverseModScalars` unconditionally. -/
theorem canonicalInv_spec :
    InverseModScalars ℂ (centeredLaplacian 7 ζ) (canonicalInv hz) :=
  (centeredLaplacian_exists_inverseModScalars hz).choose_spec

/-- Unconditional matched Fourier coefficients on the seven-point centered torus,
with `InverseModScalars` discharged via `CenteredKernel.centeredLaplacian_exists_inverseModScalars`. -/
theorem matched_coefficients_unconditional :
    let V := centeredFourier hz (zeitlinField ℂ (centeredLaplacian 7 ζ) (canonicalInv hz) (input ζ))
    V 6 1 = (4/5 : ℂ) * (1 - ζ⁻¹) ∧
      V 2 6 = ζ⁻¹ * ((4/5 : ℂ) * (1 - ζ⁻¹)) :=
  matched_coefficients hz (canonicalInv_spec hz)

/-- Unconditional matched amplitude rates on shell 10 and shell 2 for the skew-Hermitian
initial vorticity, with `InverseModScalars` discharged via
`CenteredKernel.centeredLaplacian_exists_inverseModScalars`. -/
theorem matched_transfer_unconditional :
    let V := centeredFourier hz (zeitlinField ℂ (centeredLaplacian 7 ζ) (canonicalInv hz) (input ζ))
    ‖V 6 1‖ = ‖V 2 6‖ ∧ 0 < ‖V 6 1‖ :=
  matched_transfer hz (canonicalInv_spec hz)

/-- Unconditional initial amplitude derivatives on any trajectory of the canonical seven-point
centered Euler–Zeitlin field through the matched skew state, with `InverseModScalars` discharged
via `CenteredKernel.centeredLaplacian_exists_inverseModScalars`. -/
theorem matched_onset_unconditional
    {W : ℝ → Square 7 ℂ} {t : ℝ} (hW : W t = input ζ)
    (hODE : HasDerivAt W (zeitlinField ℂ (centeredLaplacian 7 ζ) (canonicalInv hz) (W t)) t) :
    let c := (4/5 : ℂ) * (1 - ζ⁻¹)
    HasDerivAt (fun s => (centeredFourier hz (W s) 6 1, centeredFourier hz (W s) 2 6))
      (c, ζ⁻¹ * c) t :=
  matched_onset hz (canonicalInv_spec hz) hW hODE

/-- Unconditional matched enstrophy and 5:1 kinetic-energy ratios near the matched initial
state on the canonical seven-point centered Euler–Zeitlin field, with `InverseModScalars`
discharged via `CenteredKernel.centeredLaplacian_exists_inverseModScalars`. -/
theorem matched_energy_ratios_unconditional
    {W : ℝ → Square 7 ℂ} {t₀ : ℝ} (hW : W t₀ = input ζ)
    (hODE : HasDerivAt W (zeitlinField ℂ (centeredLaplacian 7 ζ) (canonicalInv hz) (W t₀)) t₀) :
    let high := fun t => centeredFourier hz (W t) 6 1
    let low := fun t => centeredFourier hz (W t) 2 6
    Tendsto (fun t => ‖low t‖ ^ 2 / ‖high t‖ ^ 2) (𝓝[≠] t₀) (𝓝 1) ∧
    Tendsto (fun t => (‖low t‖ ^ 2 / 2) / (‖high t‖ ^ 2 / 10)) (𝓝[≠] t₀) (𝓝 5) :=
  matched_energy_ratios hz (canonicalInv_spec hz) hW hODE

end Unification.TorusMatchedTransfer

#print axioms Unification.TorusMatchedTransfer.input_skew
#print axioms Unification.TorusMatchedTransfer.output_shells
#print axioms Unification.TorusMatchedTransfer.input_projection_zero
#print axioms Unification.TorusMatchedTransfer.matched_coefficients
#print axioms Unification.TorusMatchedTransfer.matched_transfer
#print axioms Unification.TorusMatchedTransfer.matched_onset

#print axioms Unification.TorusMatchedTransfer.matched_energy_ratios
#print axioms Unification.TorusMatchedTransfer.canonicalInv_spec
#print axioms Unification.TorusMatchedTransfer.matched_coefficients_unconditional
#print axioms Unification.TorusMatchedTransfer.matched_transfer_unconditional
#print axioms Unification.TorusMatchedTransfer.matched_onset_unconditional
#print axioms Unification.TorusMatchedTransfer.matched_energy_ratios_unconditional
