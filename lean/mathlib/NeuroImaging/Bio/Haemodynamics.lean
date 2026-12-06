import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NeuroImaging.Ontology

/-!
# Cerebral Haemodynamics: Hill Dissociation, Fick Principle, Poiseuille Flow, and Grubb's Law

This module formalizes the oxygen-transport and vascular-flow laws upstream of functional MRI:
the Hill haemoglobin oxygen-dissociation curve, oxygen extraction fraction (OEF), Fick's
mass-balance principle `CMRO₂ = OEF · CBF · CₐO₂`, Poiseuille laminar flow and the fourth-power
radius law proved directly by integrating the parabolic velocity profile, and Grubb's CBV–CBF
power law.

## Ontology reading

* **Upstream metabolic and haemodynamic whole:** vascular flow `CBF`, blood volume `CBV`, oxygen
  extraction `OEF`, and oxygen metabolism `CMRO₂` form the continuous physiological supply layer
  that both fuels neural registration and modulates venous deoxyhaemoglobin upstream of the BOLD
  signal.
* **Metabolic floor for neural record formation:** under a metabolic coupling energy `e_O2 > 0`
  per unit `O₂`, sustaining a `Unification.Registration.Registrar` writing a record `S` over
  duration `Δt > 0` bounds `OEF · CBF · CₐO₂` from below by the Landauer rate
  `(|S| · k_B T ln 2) / (e_O2 · Δt)` (`min_oxygen_delivery_for_registration`).
* **CONJECTURE:** identifying macroscopic cerebral oxygen consumption `CMRO₂` with the
  microscopic Landauer erasure cost of neural records is an explicit conjecture
  (`NeuroImaging.Ontology.Conjecture_BiologicalCutsPayLandauer`); the proved theorem is
  conditional on the metabolic coupling hypothesis `MetabolicRegistrarCoupling`.

## Standard sources (verified)

* A. V. Hill (1910), *The possible effects of the aggregation of the molecules of haemoglobin on
  its dissociation curves*, Journal of Physiology 40 (Proc. Physiol. Soc.): iv–vii.
* A. Fick (1870), *Ueber die Messung des Blutquantums in den Herzventrikeln*,
  Sitzungsberichte der Physikalisch-Medizinischen Gesellschaft zu Würzburg: 16.
* J. L. M. Poiseuille (1846), *Recherches expérimentales sur le mouvement des liquides dans les
  tubes de très petits diamètres*, Mémoires présentés par divers savants à l'Académie Royale des
  Sciences de l'Institut de France 9:433–543.
* R. L. Grubb Jr., M. E. Raichle, J. O. Eichling, and M. M. Ter-Pogossian (1974),
  *The effects of changes in PaCO₂ on cerebral blood volume, blood flow, and vascular mean transit
  time*, Stroke 5:630–639, DOI `10.1161/01.STR.5.5.630`.
* R. B. Buxton (2009), *Introduction to Functional Magnetic Resonance Imaging: Principles and
  Techniques*, 2nd ed., Cambridge University Press, ISBN `978-0-521-89995-6`,
  DOI `10.1017/CBO9780511605505`.
-/

namespace NeuroImaging.Bio.Haemodynamics

open Filter MeasureTheory Topology
open NeuroImaging.Ontology
open Unification.Registration

/-! ### 1. Haemoglobin oxygen saturation (Hill equation) -/

/-- Hill haemoglobin oxygen-saturation curve:
`Y(pO₂) = pO₂^n / (pO₂^n + P₅₀^n)` (Hill 1910; physiologically `n ≈ 2.7`, `P₅₀ ≈ 26.8 mmHg`). -/
noncomputable def hillSaturation (pO2 P50 n : ℝ) : ℝ :=
  pO2 ^ n / (pO2 ^ n + P50 ^ n)

/-- Computable rational Hill saturation for natural-number Hill exponent `n`. -/
def hillSaturationQ (pO2 P50 : ℚ) (n : ℕ) : ℚ :=
  pO2 ^ n / (pO2 ^ n + P50 ^ n)

theorem hillSaturationQ_cast (pO2 P50 : ℚ) (n : ℕ) :
    ((hillSaturationQ pO2 P50 n : ℚ) : ℝ) = hillSaturation pO2 P50 n := by
  simp [hillSaturationQ, hillSaturation]

/-- At `pO₂ = P₅₀`, haemoglobin is exactly half-saturated (`Y = 1 / 2`). -/
theorem hillSaturation_half {P50 n : ℝ} (hP : 0 < P50) :
    hillSaturation P50 P50 n = 1 / 2 := by
  have hp : 0 < P50 ^ n := Real.rpow_pos_of_pos hP n
  unfold hillSaturation
  field_simp [hp.ne']
  ring

/-- For `pO₂ ≥ 0` and `P₅₀ > 0`, Hill saturation lies in `[0, 1)`. -/
theorem hillSaturation_bounds {pO2 P50 n : ℝ} (hp : 0 ≤ pO2) (hP : 0 < P50) :
    0 ≤ hillSaturation pO2 P50 n ∧ hillSaturation pO2 P50 n < 1 := by
  have h1 : 0 ≤ pO2 ^ n := Real.rpow_nonneg hp n
  have h2 : 0 < P50 ^ n := Real.rpow_pos_of_pos hP n
  have hden : 0 < pO2 ^ n + P50 ^ n := by linarith
  unfold hillSaturation
  refine ⟨div_nonneg h1 hden.le, (div_lt_one hden).mpr (by linarith)⟩

/-- **Monotonicity of the Hill curve:** for `P₅₀ > 0` and `n > 0`, `hillSaturation` is strictly
increasing on `[0, ∞)`. -/
theorem hillSaturation_strictMono {P50 n : ℝ} (hP : 0 < P50) (hn : 0 < n) :
    StrictMonoOn (fun p => hillSaturation p P50 n) (Set.Ici 0) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  have hPpow : 0 < P50 ^ n := Real.rpow_pos_of_pos hP n
  have hpow_lt : p₁ ^ n < p₂ ^ n := Real.rpow_lt_rpow hp₁ hlt hn
  have hp1_nn : 0 ≤ p₁ ^ n := Real.rpow_nonneg hp₁ n
  have hp2_nn : 0 ≤ p₂ ^ n := Real.rpow_nonneg hp₂ n
  have hd1 : 0 < p₁ ^ n + P50 ^ n := by linarith
  have hd2 : 0 < p₂ ^ n + P50 ^ n := by linarith
  unfold hillSaturation
  rw [div_lt_div_iff₀ hd1 hd2]
  nlinarith

/-! ### 2. Oxygen extraction fraction (OEF) and Fick principle -/

/-- Oxygen extraction fraction `OEF = (CₐO₂ - CᵥO₂) / CₐO₂`. -/
noncomputable def oef (CaO2 CvO2 : ℝ) : ℝ :=
  (CaO2 - CvO2) / CaO2

/-- Computable rational OEF and `CMRO₂`. -/
def oefQ (CaO2 CvO2 : ℚ) : ℚ := (CaO2 - CvO2) / CaO2
def cmro2Q (E cbf CaO2 : ℚ) : ℚ := E * cbf * CaO2

theorem oefQ_cast (CaO2 CvO2 : ℚ) :
    ((oefQ CaO2 CvO2 : ℚ) : ℝ) = oef CaO2 CvO2 := by
  simp [oefQ, oef]

theorem cmro2Q_cast (E cbf CaO2 : ℚ) :
    ((cmro2Q E cbf CaO2 : ℚ) : ℝ) = (E : ℝ) * (cbf : ℝ) * (CaO2 : ℝ) := by
  simp [cmro2Q]

/-- When `0 ≤ CᵥO₂ ≤ CₐO₂` and `0 < CₐO₂`, `OEF ∈ [0, 1]`. -/
theorem oef_bounds {CaO2 CvO2 : ℝ} (hCa : 0 < CaO2) (hCv0 : 0 ≤ CvO2) (hle : CvO2 ≤ CaO2) :
    0 ≤ oef CaO2 CvO2 ∧ oef CaO2 CvO2 ≤ 1 := by
  unfold oef
  refine ⟨div_nonneg (by linarith) hCa.le, (div_le_one hCa).mpr (by linarith)⟩

/-- **Fick principle (mass balance):** if steady-state arterial oxygen delivery `CBF · CₐO₂`
equals venous outflow `CBF · CᵥO₂` plus tissue consumption `CMRO₂`, then
`CMRO₂ = OEF · CBF · CₐO₂` (Fick 1870; Buxton 2009). -/
theorem fick_principle {CBF CaO2 CvO2 CMRO2 : ℝ} (hCa : CaO2 ≠ 0)
    (hbalance : CBF * CaO2 = CBF * CvO2 + CMRO2) :
    CMRO2 = oef CaO2 CvO2 * CBF * CaO2 := by
  unfold oef
  field_simp [hCa]
  linarith

/-- Venous deoxyhaemoglobin fraction `1 - Y_v` in terms of arterial saturation `Y_a` and `OEF`
(for `Y_v = Y_a (1 - OEF)`): `1 - Y_v = (1 - Y_a) + OEF · Y_a`. -/
theorem venous_deoxy_of_oef (Ya E : ℝ) :
    1 - Ya * (1 - E) = (1 - Ya) + E * Ya := by
  ring

/-! ### 3. Poiseuille laminar flow and the fourth-power radius law -/

/-- Parabolic laminar axial velocity profile in a cylindrical vessel of radius `R`, length `L`,
dynamic viscosity `μ`, and pressure drop `ΔP`:
`v(r) = (ΔP / (4 μ L)) (R² - r²)` (Poiseuille 1846). -/
noncomputable def poiseuilleVelocity (ΔP μ L R r : ℝ) : ℝ :=
  (ΔP / (4 * μ * L)) * (R ^ 2 - r ^ 2)

/-- No-slip boundary condition at the vessel wall `r = R`. -/
theorem poiseuilleVelocity_wall (ΔP μ L R : ℝ) :
    poiseuilleVelocity ΔP μ L R R = 0 := by
  simp [poiseuilleVelocity]

/-- Hagen–Poiseuille volumetric flow rate `Q = π ΔP R⁴ / (8 μ L)`. -/
noncomputable def poiseuilleFlow (ΔP μ L R : ℝ) : ℝ :=
  Real.pi * ΔP * R ^ 4 / (8 * μ * L)

/-- Computable rational Poiseuille factor `Q / π = ΔP R⁴ / (8 μ L)`. -/
def poiseuilleFlowDivPiQ (ΔP μ L R : ℚ) : ℚ :=
  ΔP * R ^ 4 / (8 * μ * L)

theorem poiseuilleFlowDivPiQ_cast (ΔP μ L R : ℚ) :
    Real.pi * ((poiseuilleFlowDivPiQ ΔP μ L R : ℚ) : ℝ) =
      poiseuilleFlow ΔP μ L R := by
  unfold poiseuilleFlowDivPiQ poiseuilleFlow
  push_cast
  ring

/-- **Poiseuille flow derived from the parabolic velocity profile:**
integrating `2 π r v(r)` over the circular cross-section `r ∈ [0, R]` yields
`Q = π ΔP R⁴ / (8 μ L)`. -/
theorem poiseuille_flow_from_profile {ΔP μ L R : ℝ} (hμ : μ ≠ 0) (hL : L ≠ 0) :
    ∫ r in (0 : ℝ)..R, 2 * Real.pi * r * poiseuilleVelocity ΔP μ L R r =
      poiseuilleFlow ΔP μ L R := by
  let F : ℝ → ℝ := fun r =>
    (Real.pi * ΔP / (2 * μ * L)) * ((R ^ 2 / 2) * r ^ 2 - r ^ 4 / 4)
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) R,
      HasDerivAt F (2 * Real.pi * r * poiseuilleVelocity ΔP μ L R r) r := by
    intro r _
    have h1 : HasDerivAt (fun x : ℝ => (R ^ 2 / 2) * x ^ 2) ((R ^ 2 / 2) * (2 * r)) r := by
      simpa [pow_one] using (hasDerivAt_pow 2 r).const_mul (R ^ 2 / 2)
    have h2 : HasDerivAt (fun x : ℝ => x ^ 4 / 4) ((4 * r ^ 3) / 4) r := by
      simpa using (hasDerivAt_pow 4 r).div_const 4
    have hsub : HasDerivAt (fun x : ℝ => (R ^ 2 / 2) * x ^ 2 - x ^ 4 / 4)
        ((R ^ 2 / 2) * (2 * r) - (4 * r ^ 3) / 4) r := h1.sub h2
    refine (hsub.const_mul (Real.pi * ΔP / (2 * μ * L))).congr_deriv ?_
    unfold poiseuilleVelocity
    field_simp [hμ, hL]
    ring
  have hint : IntervalIntegrable (fun r => 2 * Real.pi * r * poiseuilleVelocity ΔP μ L R r)
      volume 0 R := by
    refine Continuous.intervalIntegrable ?_ 0 R
    unfold poiseuilleVelocity
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  unfold poiseuilleFlow
  field_simp [hμ, hL]
  ring

/-- **Fourth-power radius law:** rescaling vessel radius `R ↦ α R` scales Poiseuille flow by `α⁴`. -/
theorem poiseuille_fourth_power_scaling (ΔP μ L R α : ℝ) :
    poiseuilleFlow ΔP μ L (α * R) = α ^ 4 * poiseuilleFlow ΔP μ L R := by
  unfold poiseuilleFlow
  ring

/-- Hydraulic vascular resistance `R_hyd = 8 μ L / (π R⁴)`. -/
noncomputable def poiseuilleResistance (μ L R : ℝ) : ℝ :=
  8 * μ * L / (Real.pi * R ^ 4)

/-- Ohm-like flow–pressure–resistance relation `Q = ΔP / R_hyd`. -/
theorem poiseuille_ohm_law {ΔP μ L R : ℝ} (hμ : μ ≠ 0) (hL : L ≠ 0) (hR : R ≠ 0) :
    poiseuilleFlow ΔP μ L R = ΔP / poiseuilleResistance μ L R := by
  unfold poiseuilleFlow poiseuilleResistance
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hμ, hL, hR, hpi]

/-! ### 4. Grubb's CBV–CBF power law (Grubb et al. 1974) -/

/-- Named empirical power-law hypothesis relating normalized cerebral blood volume `v = CBV/CBV₀`
to normalized cerebral blood flow `f = CBF/CBF₀`: `v = f^α` with `α > 0`
(Grubb et al. 1974, *Stroke* 5:630–639, DOI `10.1161/01.STR.5.5.630`, where empirically
`α ≈ 0.38`). -/
structure GrubbLaw where
  /-- Grubb exponent `α > 0` (typically `≈ 0.38`). -/
  alpha : ℝ
  alpha_pos : 0 < alpha
  /-- Normalized CBV as a function of normalized CBF. -/
  cbvOfCbf : ℝ → ℝ
  power_law : ∀ f : ℝ, 0 < f → cbvOfCbf f = f ^ alpha

theorem GrubbLaw.baseline (G : GrubbLaw) : G.cbvOfCbf 1 = 1 := by
  rw [G.power_law 1 zero_lt_one, Real.one_rpow]

theorem GrubbLaw.strictMono (G : GrubbLaw) :
    StrictMonoOn G.cbvOfCbf (Set.Ioi 0) := by
  intro f₁ hf₁ f₂ hf₂ hlt
  rw [G.power_law f₁ hf₁, G.power_law f₂ hf₂]
  exact Real.rpow_lt_rpow (le_of_lt hf₁) hlt G.alpha_pos

/-! ### 5. Ontology reading: haemodynamic supply pays for neural record formation -/

/-- Hypothesis coupling a neural `Unification.Registration.Registrar` over window `Δt > 0` to
metabolic oxygen consumption `CMRO₂` with energy yield `e_O2 > 0` per unit `O₂`. -/
structure MetabolicRegistrarCoupling (Cell : Type*) where
  reg : Registrar Cell
  e_O2 : ℝ
  dt : ℝ
  e_O2_pos : 0 < e_O2
  dt_pos : 0 < dt
  CBF : ℝ
  CaO2 : ℝ
  CvO2 : ℝ
  CMRO2 : ℝ
  CaO2_pos : 0 < CaO2
  fick_balance : CBF * CaO2 = CBF * CvO2 + CMRO2
  /-- Metabolic energy delivered over `Δt` covers the registration heat of recorded cells `S`. -/
  metabolic_covers : ∀ S : ImageRecord Cell, reg.recordHeat S ≤ e_O2 * CMRO2 * dt

/-- **Metabolic floor for neural registration:** sustaining a record `S : ImageRecord Cell` of
`|S|` neural cut cells over window `Δt` requires oxygen extraction `OEF · CBF · CₐO₂` at least
`(|S| · k_B T ln 2) / (e_O2 · Δt)` (via `NeuroImaging.Ontology.imageRecord_landauer_floor`). -/
theorem min_oxygen_delivery_for_registration {Cell : Type*}
    (M : MetabolicRegistrarCoupling Cell) (S : ImageRecord Cell) :
    ((S.card : ℝ) * (M.reg.kT * Real.log 2)) / (M.e_O2 * M.dt) ≤
      oef M.CaO2 M.CvO2 * M.CBF * M.CaO2 := by
  have hfick := fick_principle M.CaO2_pos.ne' M.fick_balance
  rw [← hfick]
  have hden : 0 < M.e_O2 * M.dt := mul_pos M.e_O2_pos M.dt_pos
  rw [div_le_iff₀ hden]
  have hland := imageRecord_landauer_floor M.reg S
  have hcov := M.metabolic_covers S
  linarith

end NeuroImaging.Bio.Haemodynamics

#print axioms NeuroImaging.Bio.Haemodynamics.hillSaturationQ_cast
#print axioms NeuroImaging.Bio.Haemodynamics.hillSaturation_half
#print axioms NeuroImaging.Bio.Haemodynamics.hillSaturation_bounds
#print axioms NeuroImaging.Bio.Haemodynamics.hillSaturation_strictMono
#print axioms NeuroImaging.Bio.Haemodynamics.oefQ_cast
#print axioms NeuroImaging.Bio.Haemodynamics.cmro2Q_cast
#print axioms NeuroImaging.Bio.Haemodynamics.oef_bounds
#print axioms NeuroImaging.Bio.Haemodynamics.fick_principle
#print axioms NeuroImaging.Bio.Haemodynamics.venous_deoxy_of_oef
#print axioms NeuroImaging.Bio.Haemodynamics.poiseuilleVelocity_wall
#print axioms NeuroImaging.Bio.Haemodynamics.poiseuilleFlowDivPiQ_cast
#print axioms NeuroImaging.Bio.Haemodynamics.poiseuille_flow_from_profile
#print axioms NeuroImaging.Bio.Haemodynamics.poiseuille_fourth_power_scaling
#print axioms NeuroImaging.Bio.Haemodynamics.poiseuille_ohm_law
#print axioms NeuroImaging.Bio.Haemodynamics.GrubbLaw.baseline
#print axioms NeuroImaging.Bio.Haemodynamics.GrubbLaw.strictMono
#print axioms NeuroImaging.Bio.Haemodynamics.min_oxygen_delivery_for_registration
