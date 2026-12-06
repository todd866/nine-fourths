import NeuroImaging.Bio.Susceptibility
import NeuroImaging.KSpace

/-!
# Susceptibility-Weighted Imaging (SWI) and Quantitative Susceptibility Mapping (QSM)

Formalisation of gradient-echo phase imaging, SWI phase-mask weighting, and the QSM k-space
dipole inversion problem on top of `NeuroImaging.Bio.Susceptibility` and `NeuroImaging.KSpace`:
* **Gradient-echo phase:** `φ = -γ ΔB TE` (`grePhase`, computable `grePhaseQ`), matching
  unitary spin-1/2 phase rotation (`Ontology.phaseRotationMat`, `grePhase_is_reversible_whole`).
* **SWI negative-phase mask (Haacke et al. 2004):** piecewise-linear mask
  `f(φ) = 1` (`φ ≥ 0`), `(π + φ) / π` (`-π < φ < 0`), `0` (`φ ≤ -π`), applied as
  `S_SWI = S_mag · f(φ)^m` (`swiPhaseMask`, `swiSignal`), proving `0 ≤ f(φ) ≤ 1`, monotonicity,
  and boundary values.
* **QSM dipole kernel in k-space:**
  `D(k) = 1 / 3 - kz² / (kx² + ky² + kz²)` (`dipoleKernel`, computable `dipoleKernelQ`).
  Proves:
  * Exact range bounds `-2 / 3 ≤ D(k) ≤ 1 / 3` (`dipoleKernel_mem_Icc`).
  * Exact characterisation of the **magic-angle zero cone**:
    `D(k) = 0 ↔ kx² + ky² = 2 kz²` (`dipoleKernel_eq_zero_iff`), i.e. `cos²θ = 1 / 3`
    (`θ ≈ 54.7°`).
  * Exact non-uniqueness / ill-posedness of QSM inversion on any finite 3D discrete k-space grid
    containing the integer magic-angle wavevector `k* = (1, 1, 1)` (`dipoleKernel_one_one_one`,
    `qsm_inversion_nonunique`, `qsm_forward_not_injective`): adding any amplitude along the
    magic-angle cone produces zero magnetic field shift `ΔB`.

## Whole–record ontology reading

* Static susceptibility field shifts `ΔB` accumulate reversible unitary phase `φ = -γ ΔB TE` on
  the upstream spin whole (`grePhase_is_reversible_whole`, reusing
  `NeuroImaging.Ontology.phaseRotationUnitary_reversible`).
* The forward QSM field-map readout is a finite k-space registration
  (`NeuroImaging.Ontology.ImageRegistration`) whose kernel contains the entire magic-angle cone
  (`qsm_forward_not_injective`); thus QSM is fundamentally underdetermined from a single head
  orientation and requires either multi-orientation sampling (COSMOS) or regularisation to select
  a finite susceptibility record.

## Standard references

* E. M. Haacke, Y. Xu, Y.-C. N. Cheng, and J. R. Reichenbach, *Susceptibility weighted imaging
  (SWI)*, Magn. Reson. Med. 52(3), 612–618 (2004), DOI `10.1002/mrm.20198`.
* L. de Rochefort, T. Liu, B. Kressler, J. Liu, P. Spincemaille, V. Lebon, J. Wu, and Y. Wang,
  *Quantitative susceptibility map reconstruction from MR phase data using bayesian
  regularization: validation and application to brain imaging*,
  Magn. Reson. Med. 63(1), 194–206 (2010), DOI `10.1002/mrm.22187`.
* Y. Wang and T. Liu, *Quantitative susceptibility mapping (QSM): Decoding MRI data for a
  tissue magnetic biomarker*, Magn. Reson. Med. 73(1), 82–101 (2015), DOI `10.1002/mrm.25358`.
* R. W. Brown, Y.-C. N. Cheng, E. M. Haacke, M. R. Thompson, and R. Venkatesan,
  *Magnetic Resonance Imaging: Physical Principles and Sequence Design*, 2nd ed.,
  Wiley-Blackwell (2014), ISBN `978-0-471-72085-0`, Ch. 25.
-/

namespace NeuroImaging.Radiology

open NeuroImaging.Ontology
open NeuroImaging.Bio.Susceptibility

/-! ## 1. Gradient-echo phase and SWI phase mask -/

/-- Gradient-echo phase accumulated over echo time `TE` in local field offset `ΔB`:
`φ = -γ ΔB TE` (rad). -/
def grePhase (γ ΔB TE : ℝ) : ℝ := -γ * ΔB * TE

/-- Computable rational gradient-echo phase `-γ ΔB TE`. -/
def grePhaseQ (γ ΔB TE : ℚ) : ℚ := -γ * ΔB * TE

/-- **Ontology (static susceptibility phase is reversible):** the phase `φ = -γ ΔB TE` acts via
`Ontology.phaseRotationUnitary`, preserving purity with a two-sided CPTP inverse. -/
theorem grePhase_is_reversible_whole (γ ΔB TE : ℝ) :
    (∃ Ψ : Unification.Physlib.CPTPMap (Fin 2) (Fin 2),
      (∀ X, Ψ.map ((Unification.Physlib.CPTPMap.ofUnitary
          (phaseRotationUnitary (grePhase γ ΔB TE))).map X) = X) ∧
      (∀ Y, (Unification.Physlib.CPTPMap.ofUnitary
          (phaseRotationUnitary (grePhase γ ΔB TE))).map (Ψ.map Y) = Y)) ∧
    (∀ ρ : Unification.DephasingChannel.QubitMatrix,
      Unification.Correspondence.ViscousZeitlinFluid.purity
        ((Unification.Physlib.CPTPMap.ofUnitary
          (phaseRotationUnitary (grePhase γ ΔB TE))).map ρ) =
      Unification.Correspondence.ViscousZeitlinFluid.purity ρ) :=
  phaseRotationUnitary_reversible (grePhase γ ΔB TE)

/-- Standard SWI negative-phase mask (Haacke et al. 2004):
* `1` for `φ ≥ 0`,
* `(π + φ) / π` for `-π < φ < 0`,
* `0` for `φ ≤ -π`. -/
noncomputable def swiPhaseMask (φ : ℝ) : ℝ :=
  if 0 ≤ φ then 1
  else if -Real.pi < φ then (Real.pi + φ) / Real.pi
  else 0

/-- Computable rational SWI phase mask parametrised by normalised phase `u = φ / π`:
`1` for `u ≥ 0`, `1 + u` for `-1 < u < 0`, `0` for `u ≤ -1`. -/
def swiPhaseMaskNormQ (u : ℚ) : ℚ :=
  if 0 ≤ u then 1
  else if -1 < u then 1 + u
  else 0

/-- SWI magnitude-phase combined signal `S_SWI = S_mag · f(φ)^m` (typically `m = 4`). -/
noncomputable def swiSignal (S_mag φ : ℝ) (m : ℕ) : ℝ :=
  S_mag * swiPhaseMask φ ^ m

/-- The SWI phase mask always lies in `[0, 1]`. -/
theorem swiPhaseMask_mem_Icc (φ : ℝ) :
    0 ≤ swiPhaseMask φ ∧ swiPhaseMask φ ≤ 1 := by
  unfold swiPhaseMask
  have hpi : 0 < Real.pi := Real.pi_pos
  split_ifs with h1 h2
  · exact ⟨by norm_num, le_rfl⟩
  · push Not at h1
    constructor
    · exact div_nonneg (by linarith) hpi.le
    · rw [div_le_one hpi]; linarith
  · exact ⟨le_rfl, by norm_num⟩

/-- The SWI phase mask is monotone nondecreasing in phase `φ`. -/
theorem swiPhaseMask_mono : Monotone swiPhaseMask := by
  intro a b hab
  unfold swiPhaseMask
  have hpi : 0 < Real.pi := Real.pi_pos
  split_ifs with ha1 hb1 hb2 ha2 hb3 hb4
  · exact le_rfl
  · linarith
  · linarith
  · rw [div_le_one hpi]; linarith
  · exact div_le_div_of_nonneg_right (by linarith) hpi.le
  · linarith
  · norm_num
  · exact div_nonneg (by linarith) hpi.le
  · exact le_rfl

/-- For nonnegative magnitude `S_mag ≥ 0`, SWI weighting attenuates signal:
`0 ≤ swiSignal S_mag φ m ≤ S_mag`. -/
theorem swiSignal_le_mag {S_mag : ℝ} (hS : 0 ≤ S_mag) (φ : ℝ) (m : ℕ) :
    0 ≤ swiSignal S_mag φ m ∧ swiSignal S_mag φ m ≤ S_mag := by
  obtain ⟨h0, h1⟩ := swiPhaseMask_mem_Icc φ
  unfold swiSignal
  have hp0 : 0 ≤ swiPhaseMask φ ^ m := pow_nonneg h0 m
  have hp1 : swiPhaseMask φ ^ m ≤ 1 := pow_le_one₀ h0 h1
  exact ⟨mul_nonneg hS hp0, by nlinarith⟩

/-! ## 2. QSM k-space dipole kernel, magic-angle zero cone, and ill-posedness -/

/-- Unit magnetostatic dipole kernel in 3D k-space (de Rochefort et al. 2010; Wang & Liu 2015):
`D(k) = 1 / 3 - kz² / (kx² + ky² + kz²)` (with `D(0) = 0` by Lorentz-sphere convention). -/
noncomputable def dipoleKernel (kx ky kz : ℝ) : ℝ :=
  if kx ^ 2 + ky ^ 2 + kz ^ 2 = 0 then 0
  else (1 / 3 : ℝ) - kz ^ 2 / (kx ^ 2 + ky ^ 2 + kz ^ 2)

/-- Computable rational QSM dipole kernel in k-space. -/
def dipoleKernelQ (kx ky kz : ℚ) : ℚ :=
  if kx ^ 2 + ky ^ 2 + kz ^ 2 = 0 then 0
  else (1 / 3 : ℚ) - kz ^ 2 / (kx ^ 2 + ky ^ 2 + kz ^ 2)

/-- The k-space dipole kernel lies in `[-2 / 3, 1 / 3]` for every wavevector `k ∈ ℝ³`. -/
theorem dipoleKernel_mem_Icc (kx ky kz : ℝ) :
    -(2 / 3 : ℝ) ≤ dipoleKernel kx ky kz ∧ dipoleKernel kx ky kz ≤ 1 / 3 := by
  unfold dipoleKernel
  split_ifs with h0
  · norm_num
  · have hpos : 0 < kx ^ 2 + ky ^ 2 + kz ^ 2 := by
      have hge : 0 ≤ kx ^ 2 + ky ^ 2 + kz ^ 2 := by positivity
      exact lt_of_le_of_ne hge (Ne.symm h0)
    have hfrac_nonneg : 0 ≤ kz ^ 2 / (kx ^ 2 + ky ^ 2 + kz ^ 2) :=
      div_nonneg (sq_nonneg kz) hpos.le
    have hfrac_le : kz ^ 2 / (kx ^ 2 + ky ^ 2 + kz ^ 2) ≤ 1 := by
      rw [div_le_one hpos]
      nlinarith [sq_nonneg kx, sq_nonneg ky]
    constructor <;> linarith

/-- **Magic-angle zero cone theorem:** for any nonzero wavevector `k ≠ 0`
(`kx² + ky² + kz² > 0`), the QSM dipole kernel vanishes if and only if
`kx² + ky² = 2 kz²` (equivalently `cos²θ = kz² / ‖k‖² = 1 / 3`, the magic-angle cone
`θ = arccos(1 / √3) ≈ 54.7°`). -/
theorem dipoleKernel_eq_zero_iff {kx ky kz : ℝ} (hk : 0 < kx ^ 2 + ky ^ 2 + kz ^ 2) :
    dipoleKernel kx ky kz = 0 ↔ kx ^ 2 + ky ^ 2 = 2 * kz ^ 2 := by
  unfold dipoleKernel
  rw [ite_eq_right hk.ne']
  constructor
  · intro h
    have hdiv : kz ^ 2 / (kx ^ 2 + ky ^ 2 + kz ^ 2) = 1 / 3 := by linarith
    have hmul : kz ^ 2 * 3 = kx ^ 2 + ky ^ 2 + kz ^ 2 := by
      have := (div_eq_iff hk.ne').mp hdiv
      linarith
    linarith
  · intro h
    have hden : kx ^ 2 + ky ^ 2 + kz ^ 2 = 3 * kz ^ 2 := by linarith
    have hkz : kz ≠ 0 := by
      intro hz
      have : kz ^ 2 = 0 := by rw [hz]; norm_num
      linarith
    rw [hden]
    field_simp [hkz]
    ring

/-- The integer wavevector `k* = (1, 1, 1)` lies strictly on the QSM magic-angle zero cone:
`D(1, 1, 1) = 0`. -/
theorem dipoleKernel_one_one_one : dipoleKernel 1 1 1 = 0 := by
  rw [dipoleKernel_eq_zero_iff (by norm_num)]
  norm_num

/-- Discrete 3D k-space QSM forward operator on a finite grid `K` of integer wavevectors:
`ΔB̂[k] = B₀ · D(k) · χ̂[k]`. -/
noncomputable def qsmForwardKSpace {K : Type*} (coords : K → ℝ × ℝ × ℝ) (B0 : ℝ)
    (chiHat : K → ℂ) (k : K) : ℂ :=
  ((B0 * dipoleKernel (coords k).1 (coords k).2.1 (coords k).2.2 : ℝ) : ℂ) * chiHat k

/-- **QSM ill-posedness / non-uniqueness on the magic-angle cone:**
on any finite k-space grid containing a nonzero magic-angle wavevector `k₀`
(for example `k₀ = (1, 1, 1)`), adding any complex perturbation `c` supported at `k₀` leaves the
forward magnetic-field spectrum `ΔB̂` completely unchanged. -/
theorem qsm_inversion_nonunique {K : Type*} [DecidableEq K]
    (coords : K → ℝ × ℝ × ℝ) (B0 : ℝ) (chiHat : K → ℂ)
    {k₀ : K} (hcone : dipoleKernel (coords k₀).1 (coords k₀).2.1 (coords k₀).2.2 = 0)
    (c : ℂ) :
    qsmForwardKSpace coords B0 (fun k => chiHat k + if k = k₀ then c else 0) =
      qsmForwardKSpace coords B0 chiHat := by
  funext k
  unfold qsmForwardKSpace
  dsimp only
  split_ifs with hk
  · subst hk
    rw [hcone]
    simp
  · simp

/-- **Ontology (QSM forward field record is non-injective):**
on the 2-mode k-space grid `{(0, 0, 1), (1, 1, 1)}`, the QSM forward operator defines an
`ImageRegistration` that maps distinct susceptibility spectra (`0` vs a mode on the magic-angle
cone `(1, 1, 1)`) to the exact same field-map record. -/
theorem qsm_forward_not_injective (B0 : ℝ) :
    ∃ read : ImageRegistration (Fin 2 → ℂ) (Fin 2 → ℂ),
      ∃ χ₁ χ₂ : Fin 2 → ℂ, χ₁ ≠ χ₂ ∧ read.toRecord χ₁ = read.toRecord χ₂ := by
  let coords : Fin 2 → ℝ × ℝ × ℝ := ![(0, 0, 1), (1, 1, 1)]
  refine ⟨⟨fun χ => {qsmForwardKSpace coords B0 χ}⟩, ![0, 0], ![0, 1], ?_, ?_⟩
  · intro h
    have h1 := congrFun h 1
    simp at h1
  · show ({qsmForwardKSpace coords B0 ![0, 0]} : Finset _) = {qsmForwardKSpace coords B0 ![0, 1]}
    congr 1
    have hcone : dipoleKernel (coords 1).1 (coords 1).2.1 (coords 1).2.2 = 0 := by
      simpa [coords] using dipoleKernel_one_one_one
    have h := qsm_inversion_nonunique coords B0 ![0, 0] hcone 1
    convert h.symm using 2
    ext i
    fin_cases i <;> simp

end NeuroImaging.Radiology

#print axioms NeuroImaging.Radiology.grePhase_is_reversible_whole
#print axioms NeuroImaging.Radiology.swiPhaseMask_mem_Icc
#print axioms NeuroImaging.Radiology.swiPhaseMask_mono
#print axioms NeuroImaging.Radiology.swiSignal_le_mag
#print axioms NeuroImaging.Radiology.dipoleKernel_mem_Icc
#print axioms NeuroImaging.Radiology.dipoleKernel_eq_zero_iff
#print axioms NeuroImaging.Radiology.dipoleKernel_one_one_one
#print axioms NeuroImaging.Radiology.qsm_inversion_nonunique
#print axioms NeuroImaging.Radiology.qsm_forward_not_injective
