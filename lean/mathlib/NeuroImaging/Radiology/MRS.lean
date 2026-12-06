import NeuroImaging.Spin
import NeuroImaging.Sequences
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Magnetic Resonance Spectroscopy (MRS): Chemical Shift, J-Coupling, LCModel Identifiability, and Water Suppression

Formalisation of proton (`¹H`) brain magnetic resonance spectroscopy:
* **Chemical shift in ppm:** `δ = 10⁶ (f - f_ref) / f_ref` (`chemicalShiftPpm`, computable
  `chemicalShiftPpmQ`), proving exact `B₀`-invariance under electronic shielding
  `f(B₀) = γ̄ (1 - σ) B₀` (`chemicalShiftPpm_field_independent`).
* **Major brain `¹H` metabolites:** tabulated chemical shifts (ppm) cited from Govindaraju,
  Young & Maudsley (2000) and de Graaf (2007): NAA (`2.01 ppm`), Cr (`3.03 ppm`), Cho
  (`3.20 ppm`), mI (`3.56 ppm`), lactate doublet (`1.33 ppm`, `J ≈ 6.93 Hz`), and water
  (`4.70 ppm`).
* **J-coupling (weakly coupled AX doublet):** splitting into lines at `f₀ ± J / 2` independent
  of `B₀`, with spin-echo phase modulation `cos(π J TE)` (`jCouplingModulation`), proving
  exact lactate doublet inversion at `TE = 1 / J` (`≈ 144 ms`, `jCoupling_inverts_at_invJ`) and
  exact refocusing at `TE = 2 / J` (`≈ 288 ms`, `jCoupling_refocuses_at_two_invJ`).
* **Linear combination model (LCModel) quantification and identifiability:**
  for a finite spectral grid `Fin N` and `M` metabolite basis spectra `B : Matrix (Fin N) (Fin M) ℝ`,
  proves that concentrations `c : Fin M → ℝ` are uniquely identifiable from the spectrum
  `y = B *ᵥ c` if and only if the basis columns are linearly independent
  (`mrs_identifiable_iff_linearIndependent`), which implies `M ≤ N` (`mrs_identifiable_card_le`)
  and follows whenever the Gram matrix `Bᵀ B` is nonsingular (`mrs_identifiable_of_gram_unit`).
* **Water suppression (CHESS):** models the `~10⁴` water-to-metabolite dynamic range and
  frequency-selective nulling placing the `4.70 ppm` water resonance into the zero-signal kernel
  of the spectral record (`chess_water_in_record_kernel`).

## Whole–record ontology reading

* Chemical shielding and scalar `J`-coupling act through coherent frequency and phase evolution
  of the molecular spin whole (e.g., lactate doublet phase reverses cleanly between `TE = 1/J`
  and `TE = 2/J`).
* A quantified metabolite concentration vector is a finite linear-combination record
  (`NeuroImaging.Ontology.ImageRegistration`) of the `N`-point spectrum; faithful recovery of
  `M` metabolites requires `M` linearly independent basis channels (bounded by spectral grid
  dimension `M ≤ N`, directly paralleling `NeuroImaging.Ontology.finite_voxel_channel_lower`).

## Standard references

* V. Govindaraju, K. Young, and A. A. Maudsley, *Proton NMR chemical shifts and coupling
  constants for brain metabolites*, NMR Biomed. 13(3), 129–153 (2000),
  DOI `10.1002/1099-1492(200005)13:3<129::AID-NBM619>3.0.CO;2-V`.
* R. A. de Graaf, *In Vivo NMR Spectroscopy: Principles and Techniques*, 2nd ed., Wiley (2007),
  ISBN `978-0-470-02670-0`.
* S. W. Provencher, *Estimation of metabolite concentrations from localized in vivo proton NMR
  spectra*, Magn. Reson. Med. 30(6), 672–679 (1993), DOI `10.1002/mrm.1910300604`.
* A. Haase, J. Frahm, W. Hänicke, and D. Matthaei, *¹H NMR chemical shift selective (CHESS)
  imaging*, Phys. Med. Biol. 30(4), 341–344 (1985), DOI `10.1088/0031-9155/30/4/008`.
-/

namespace NeuroImaging.Radiology

open Matrix
open scoped BigOperators
open NeuroImaging.Ontology
open NeuroImaging.Spin

/-! ## 1. Chemical shift in ppm and brain metabolite table -/

/-- Chemical shift in parts per million (ppm): `δ = 10⁶ (f - f_ref) / f_ref`. -/
noncomputable def chemicalShiftPpm (f f_ref : ℝ) : ℝ :=
  1000000 * (f - f_ref) / f_ref

/-- Computable rational chemical shift in ppm. -/
def chemicalShiftPpmQ (f f_ref : ℚ) : ℚ :=
  1000000 * (f - f_ref) / f_ref

/-- Electronic shielding frequency at field `B₀`: `f(B₀) = γ̄ (1 - σ) B₀`. -/
def shieldedFrequency (γBar σ B0 : ℝ) : ℝ :=
  γBar * (1 - σ) * B0

/-- **Field-strength invariance of chemical shift (ppm):**
for any nonzero `γ̄ ≠ 0`, `B₀ ≠ 0`, and `1 - σ_ref ≠ 0`, the chemical shift in ppm depends only
on the electronic shielding constants `(σ, σ_ref)` and is independent of `B₀`. -/
theorem chemicalShiftPpm_field_independent {γBar σ σ_ref B0 : ℝ}
    (hγ : γBar ≠ 0) (hB0 : B0 ≠ 0) (href : 1 - σ_ref ≠ 0) :
    chemicalShiftPpm (shieldedFrequency γBar σ B0) (shieldedFrequency γBar σ_ref B0) =
      1000000 * (σ_ref - σ) / (1 - σ_ref) := by
  unfold chemicalShiftPpm shieldedFrequency
  field_simp [hγ, hB0, href]
  ring

/-- Canonical brain `¹H` MRS metabolites and water reference (Govindaraju et al. 2000). -/
inductive BrainMetabolite : Type
  | lactate
  | naa
  | creatine
  | choline
  | myoInositol
  | water
  deriving DecidableEq, Repr

/-- Tabulated canonical `¹H` chemical shift in ppm (`ℚ`, Govindaraju et al. 2000):
* Lactate methyl doublet: `1.33 ppm` (`J ≈ 6.93 Hz`)
* N-acetylaspartate (NAA) singlet: `2.01 ppm`
* Creatine / phosphocreatine (Cr/PCr) singlet: `3.03 ppm`
* Choline-containing compounds (Cho) singlet: `3.20 ppm`
* myo-Inositol (mI) multiplet: `3.56 ppm`
* Water (`H₂O`, body temperature 37 °C): `4.70 ppm` -/
def metabolitePpmQ : BrainMetabolite → ℚ
  | .lactate => 133 / 100
  | .naa => 201 / 100
  | .creatine => 303 / 100
  | .choline => 320 / 100
  | .myoInositol => 356 / 100
  | .water => 470 / 100

/-- Canonical brain `¹H` chemical shift ordering upfield-to-downfield:
`Lactate < NAA < Cr < Cho < mI < Water`. -/
theorem metabolite_ppm_ordering :
    metabolitePpmQ .lactate < metabolitePpmQ .naa ∧
    metabolitePpmQ .naa < metabolitePpmQ .creatine ∧
    metabolitePpmQ .creatine < metabolitePpmQ .choline ∧
    metabolitePpmQ .choline < metabolitePpmQ .myoInositol ∧
    metabolitePpmQ .myoInositol < metabolitePpmQ .water := by
  norm_num [metabolitePpmQ]

/-! ## 2. J-coupling (scalar spin–spin splitting and spin-echo modulation) -/

/-- Frequencies of a weakly coupled AX spin-1/2 doublet with centre frequency `f₀` and scalar
coupling constant `J` (Hz): `(f₀ - J / 2, f₀ + J / 2)`. -/
noncomputable def axDoubletFrequencies (f0 J : ℝ) : ℝ × ℝ :=
  (f0 - J / 2, f0 + J / 2)

/-- The AX doublet splitting equals `J` (Hz), independent of centre frequency `f₀` and `B₀`. -/
theorem axDoublet_splitting (f0 J : ℝ) :
    (axDoubletFrequencies f0 J).2 - (axDoubletFrequencies f0 J).1 = J := by
  unfold axDoubletFrequencies
  ring

/-- Spin-echo `J`-modulation amplitude factor `cos(π J TE)` for a weakly coupled AX doublet
(e.g. lactate methyl protons with `J ≈ 6.93 Hz`). -/
noncomputable def jCouplingModulation (J TE : ℝ) : ℝ :=
  Real.cos (Real.pi * J * TE)

/-- **Lactate inversion at `TE = 1 / J` (`≈ 144 ms`):** `cos(π J (1 / J)) = -1`. -/
theorem jCoupling_inverts_at_invJ {J : ℝ} (hJ : J ≠ 0) :
    jCouplingModulation J (1 / J) = -1 := by
  unfold jCouplingModulation
  have harg : Real.pi * J * (1 / J) = Real.pi := by field_simp [hJ]
  rw [harg, Real.cos_pi]

/-- **Lactate refocusing at `TE = 2 / J` (`≈ 288 ms`):** `cos(π J (2 / J)) = +1`. -/
theorem jCoupling_refocuses_at_two_invJ {J : ℝ} (hJ : J ≠ 0) :
    jCouplingModulation J (2 / J) = 1 := by
  unfold jCouplingModulation
  have harg : Real.pi * J * (2 / J) = 2 * Real.pi := by
    field_simp [hJ]
  rw [harg, Real.cos_two_pi]

/-! ## 3. Linear combination model (LCModel) quantification and identifiability -/

/-- Finite linear-combination model spectrum `y = B *ᵥ c = ∑_m c_m b_m` on `N` frequency bins
from `M` metabolite basis spectra stored as columns of `B : Matrix (Fin N) (Fin M) ℝ`. -/
def lcModelSpectrum {N M : ℕ} (B : Matrix (Fin N) (Fin M) ℝ) (c : Fin M → ℝ) : Fin N → ℝ :=
  B *ᵥ c

/-- Computable rational linear-combination spectrum `∑_m c_m B_{k, m}`. -/
def lcModelSpectrumQ {N M : ℕ} (B : Matrix (Fin N) (Fin M) ℚ) (c : Fin M → ℚ) : Fin N → ℚ :=
  B *ᵥ c

/-- **Exact identifiability theorem for linear-combination MRS quantification:**
metabolite concentrations `c : Fin M → ℝ` are uniquely identifiable from the noiseless spectrum
`y = B *ᵥ c` (`Function.Injective (lcModelSpectrum B)`) if and only if the `M` basis spectra
(columns of `B`) are linearly independent over `ℝ`. -/
theorem mrs_identifiable_iff_linearIndependent {N M : ℕ} (B : Matrix (Fin N) (Fin M) ℝ) :
    Function.Injective (lcModelSpectrum B) ↔
      LinearIndependent ℝ (fun m : Fin M => fun k : Fin N => B k m) := by
  have hcol : ∀ c : Fin M → ℝ,
      lcModelSpectrum B c = ∑ m : Fin M, c m • (fun k : Fin N => B k m) := by
    intro c
    ext k
    simp only [lcModelSpectrum, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun m _ => mul_comm _ _
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hinj c hc
    have h0 : lcModelSpectrum B c = lcModelSpectrum B 0 := by
      rw [hcol c, hc]
      simp [lcModelSpectrum]
    have hcz := hinj h0
    intro m
    exact congrFun hcz m
  · intro hli c₁ c₂ heq
    have hdiff : ∑ m : Fin M, (c₁ m - c₂ m) • (fun k : Fin N => B k m) = 0 := by
      have h1 : lcModelSpectrum B (c₁ - c₂) = 0 := by
        unfold lcModelSpectrum
        rw [Matrix.mulVec_sub]
        exact sub_eq_zero.mpr heq
      simpa only [Pi.sub_apply] using (hcol (c₁ - c₂)).symm.trans h1
    have hzero := hli (fun m => c₁ m - c₂ m) hdiff
    ext m
    exact sub_eq_zero.mp (hzero m)

/-- **Dimension bound for MRS identifiability:** uniquely identifying `M` metabolites from `N`
spectral bins requires `M ≤ N` (when `M > N`, distinct concentration vectors collide in the
spectral record). -/
theorem mrs_identifiable_card_le {N M : ℕ} {B : Matrix (Fin N) (Fin M) ℝ}
    (h : Function.Injective (lcModelSpectrum B)) :
    M ≤ N := by
  have hli := (mrs_identifiable_iff_linearIndependent B).mp h
  have hcard := hli.fintype_card_le_finrank
  simpa [Module.finrank_pi] using hcard

/-- **Gram-matrix sufficient condition for identifiability:**
whenever `Bᵀ B` is invertible (`IsUnit (Bᵀ * B).det`), metabolite concentrations are uniquely
identifiable and recovered by `(Bᵀ B)⁻¹ Bᵀ y`. -/
theorem mrs_identifiable_of_gram_unit {N M : ℕ} {B : Matrix (Fin N) (Fin M) ℝ}
    (hG : IsUnit (Bᵀ * B).det) :
    Function.Injective (lcModelSpectrum B) ∧
    ∀ c : Fin M → ℝ, (Bᵀ * B)⁻¹ *ᵥ (Bᵀ *ᵥ lcModelSpectrum B c) = c := by
  have hrec : ∀ c : Fin M → ℝ, (Bᵀ * B)⁻¹ *ᵥ (Bᵀ *ᵥ lcModelSpectrum B c) = c := by
    intro c
    unfold lcModelSpectrum
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hG, Matrix.one_mulVec]
  refine ⟨fun c₁ c₂ heq => ?_, hrec⟩
  rw [← hrec c₁, ← hrec c₂, heq]

/-! ## 4. Water suppression (CHESS) and ontology reading -/

/-- Water-to-metabolite dynamic range hypothesis (in vivo brain water `~40 M` vs typical
metabolites `~1–10 mM`, ratio `~10⁴`) and Chemical Shift Selective (CHESS) suppression
(Haase et al. 1985): a frequency-selective `90°` RF pulse at `4.70 ppm` followed by a spoiler
gradient zeroes the longitudinal water magnetisation immediately prior to localisation. -/
structure CHESSWaterSuppression where
  /-- Residual longitudinal water fraction `ε ∈ [0, 1]` after CHESS (`ε = 0` for ideal `90°`). -/
  residualWater : ℝ
  residual_nonneg : 0 ≤ residualWater
  residual_le_one : residualWater ≤ 1
  /-- Unsuppressed metabolite longitudinal fraction (ideally `1`). -/
  metaboliteRetention : ℝ

/-- **Ontology (ideal CHESS places the water resonance in the record kernel):**
setting the selective water flip angle to `90°` (`cos(π / 2) = 0`) zeroes water longitudinal
magnetisation while leaving unexcited metabolite compartments intact in the spectral
`ImageRegistration`. -/
theorem chess_water_in_record_kernel (M0_water M0_met : ℝ) (hmet : M0_met ≠ 0) :
    ∃ read : ImageRegistration BrainMetabolite ℝ,
      read.toRecord .water = {0} ∧ read.toRecord .naa ≠ {0} := by
  let afterCHESS : BrainMetabolite → ℝ := fun m =>
    match m with
    | .water => M0_water * Real.cos (Real.pi / 2)
    | _ => M0_met
  refine ⟨⟨fun m => {afterCHESS m}⟩, ?_, ?_⟩
  · show ({M0_water * Real.cos (Real.pi / 2)} : Finset ℝ) = {0}
    simp [Real.cos_pi_div_two]
  · intro heq
    have hmem : M0_met ∈ ({0} : Finset ℝ) := by
      rw [← heq]; exact Finset.mem_singleton_self _
    exact hmet (Finset.mem_singleton.mp hmem)

end NeuroImaging.Radiology

#print axioms NeuroImaging.Radiology.chemicalShiftPpm_field_independent
#print axioms NeuroImaging.Radiology.metabolite_ppm_ordering
#print axioms NeuroImaging.Radiology.axDoublet_splitting
#print axioms NeuroImaging.Radiology.jCoupling_inverts_at_invJ
#print axioms NeuroImaging.Radiology.jCoupling_refocuses_at_two_invJ
#print axioms NeuroImaging.Radiology.mrs_identifiable_iff_linearIndependent
#print axioms NeuroImaging.Radiology.mrs_identifiable_card_le
#print axioms NeuroImaging.Radiology.mrs_identifiable_of_gram_unit
#print axioms NeuroImaging.Radiology.chess_water_in_record_kernel
