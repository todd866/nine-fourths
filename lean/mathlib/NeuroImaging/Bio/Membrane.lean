import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NeuroImaging.Ontology

/-!
# Excitable Membrane Biophysics: Nernst, Goldman–Hodgkin–Katz, Passive RC Dynamics, and Cut Cost

This module formalizes the equilibrium electrochemistry and passive electrical dynamics of a
biological membrane in the repository's whole-to-record ontology.

## Ontology reading

* **Upstream continuous electrodiffusion (carry-forward):** below threshold, passive RC voltage
  relaxation `V₀ ↦ rcVoltage m V₀ I_ext t` is injective (`rc_subthreshold_carry_forward`):
  distinct initial states remain distinguishable and no restoring cut has been written
  (`Unification.Restoring.IsCarryForward`).
* **Threshold crossing as a restoring cut:** firing an action potential at threshold `θ` applies
  `Unification.ThresholdRecord.threshold θ`, collapsing a continuum of subthreshold potentials
  onto a two-class restoring partition (`membrane_threshold_restores`).
* **Thermodynamic cost of membrane cuts:** writing `N` discrete membrane cut events into a thermal
  bath at `k_B T > 0` forms a `Unification.Registration.Registrar` whose total dissipation satisfies
  the Landauer lower bound `N · k_B T ln 2 ≤ heat` (`membrane_cut_heat_ge_landauer`).
* **CONJECTURE:** identifying the metabolic ATP expenditure of `Na⁺/K⁺`-ATPase restoration after
  an action potential with the microscopic Landauer floor of a single registered bit (rather than
  an engineering overhead orders of magnitude above `k_B T ln 2`) is an explicit physical
  conjecture (`NeuroImaging.Ontology.Conjecture_BiologicalCutsPayLandauer`); only the inequality
  under `MembraneCutCost` is proved here.

## Standard sources (verified)

* D. E. Goldman (1943), *Potential, impedance, and rectification in membranes*,
  Journal of General Physiology 27:37–60, DOI `10.1085/jgp.27.1.37`.
* A. L. Hodgkin and B. Katz (1949), *The effect of sodium ions on the electrical activity of the
  giant axon of the squid*, Journal of Physiology 108:37–77,
  DOI `10.1113/jphysiol.1949.sp004310`.
* B. Hille (2001), *Ion Channels of Excitable Membranes*, 3rd ed., Sinauer Associates,
  ISBN `978-0-87893-321-1`.
* P. Nelson (2004 / 2020), *Biological Physics: Energy, Information, Life*,
  ISBN `978-0-7167-9897-2` / `978-0-578-68702-5`.
-/

namespace NeuroImaging.Bio.Membrane

open Filter Topology
open NeuroImaging.Ontology
open Unification.Registration Unification.Restoring Unification.ThresholdRecord

/-! ### 1. Nernst potential from Boltzmann equilibrium -/

/-- Thermodynamic Boltzmann concentration factor `exp(-z F V / (R T))` across a membrane at
transmembrane potential `V = V_in - V_out` (SI units: `R` in `J/(mol·K)`, `T` in `K`,
`F` in `C/mol`, `z` dimensionless valence, `V` in `V`). -/
noncomputable def boltzmannFactor (R T z F V : ℝ) : ℝ :=
  Real.exp (-(z * F * V) / (R * T))

/-- Nernst equilibrium potential `E = (R T / (z F)) ln(c_out / c_in)` for an ion of valence `z`
with extracellular concentration `c_out` and intracellular concentration `c_in`. -/
noncomputable def nernstPotential (R T z F c_out c_in : ℝ) : ℝ :=
  (R * T / (z * F)) * Real.log (c_out / c_in)

/-- **Nernst equation from Boltzmann equilibrium:** for positive `R, T, F, c_out, c_in` and nonzero
valence `z`, the transmembrane Boltzmann balance `c_in = c_out * exp(-z F V / (R T))` holds if and
only if `V` equals the Nernst potential `(R T / (z F)) ln(c_out / c_in)`. -/
theorem nernst_iff_boltzmann_equilibrium {R T z F c_out c_in V : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hz : z ≠ 0) (hF : 0 < F)
    (ho : 0 < c_out) (hi : 0 < c_in) :
    c_in = c_out * boltzmannFactor R T z F V ↔ V = nernstPotential R T z F c_out c_in := by
  have hRT : 0 < R * T := mul_pos hR hT
  have hzF : z * F ≠ 0 := mul_ne_zero hz hF.ne'
  unfold boltzmannFactor nernstPotential
  constructor
  · intro hbal
    have hratio : Real.exp (-(z * F * V) / (R * T)) = c_in / c_out := by
      rw [eq_div_iff ho.ne']
      linarith
    have hlog := congrArg Real.log hratio
    rw [Real.log_exp, Real.log_div hi.ne' ho.ne'] at hlog
    have hlog_inv : Real.log (c_out / c_in) = -(Real.log c_in - Real.log c_out) := by
      rw [Real.log_div ho.ne' hi.ne']
      ring
    rw [hlog_inv]
    have hmul : -(z * F * V) = (Real.log c_in - Real.log c_out) * (R * T) :=
      (div_eq_iff hRT.ne').mp hlog
    field_simp [hzF]
    linarith
  · intro hV
    subst hV
    have hexp : -(z * F * ((R * T / (z * F)) * Real.log (c_out / c_in))) / (R * T) =
        Real.log (c_in / c_out) := by
      rw [Real.log_div ho.ne' hi.ne', Real.log_div hi.ne' ho.ne']
      field_simp [hRT.ne', hzF]
      ring
    rw [hexp, Real.exp_log (div_pos hi ho)]
    field_simp [ho.ne']

/-- Equal intracellular and extracellular concentrations yield zero Nernst potential. -/
theorem nernstPotential_eq_zero_of_equal (R T z F c : ℝ) (hc : c ≠ 0) :
    nernstPotential R T z F c c = 0 := by
  simp [nernstPotential, div_self hc]

/-- Swapping extracellular and intracellular concentrations negates the Nernst potential. -/
theorem nernstPotential_swap (R T z F c_out c_in : ℝ) (ho : 0 < c_out) (hi : 0 < c_in) :
    nernstPotential R T z F c_in c_out = -nernstPotential R T z F c_out c_in := by
  unfold nernstPotential
  rw [Real.log_div hi.ne' ho.ne', Real.log_div ho.ne' hi.ne']
  ring

/-- For a cation (`z > 0`), the Nernst potential is positive iff `c_out > c_in`. -/
theorem nernstPotential_pos_iff_cation {R T z F c_out c_in : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hz : 0 < z) (hF : 0 < F)
    (ho : 0 < c_out) (hi : 0 < c_in) :
    0 < nernstPotential R T z F c_out c_in ↔ c_in < c_out := by
  have hpre : 0 < R * T / (z * F) := div_pos (mul_pos hR hT) (mul_pos hz hF)
  unfold nernstPotential
  rw [mul_pos_iff_of_pos_left hpre, Real.log_pos_iff (div_pos ho hi).le, one_lt_div hi]

/-! ### 2. Goldman–Hodgkin–Katz (GHK) voltage equation -/

/-- Dimensionless permeability-weighted concentration ratio inside the GHK logarithm for
monovalent cations `K⁺`, `Na⁺` and monovalent anion `Cl⁻` (Goldman 1943; Hodgkin & Katz 1949). -/
noncomputable def ghkRatio (P_K P_Na P_Cl K_o K_i Na_o Na_i Cl_o Cl_i : ℝ) : ℝ :=
  (P_K * K_o + P_Na * Na_o + P_Cl * Cl_i) / (P_K * K_i + P_Na * Na_i + P_Cl * Cl_o)

/-- Computable rational GHK permeability-weighted concentration ratio for golden-vector checks. -/
def ghkRatioQ (P_K P_Na P_Cl K_o K_i Na_o Na_i Cl_o Cl_i : ℚ) : ℚ :=
  (P_K * K_o + P_Na * Na_o + P_Cl * Cl_i) / (P_K * K_i + P_Na * Na_i + P_Cl * Cl_o)

/-- Exact agreement between the rational and real GHK concentration ratios. -/
theorem ghkRatioQ_cast (P_K P_Na P_Cl K_o K_i Na_o Na_i Cl_o Cl_i : ℚ) :
    ((ghkRatioQ P_K P_Na P_Cl K_o K_i Na_o Na_i Cl_o Cl_i : ℚ) : ℝ) =
      ghkRatio P_K P_Na P_Cl K_o K_i Na_o Na_i Cl_o Cl_i := by
  simp [ghkRatioQ, ghkRatio]

/-- Goldman–Hodgkin–Katz resting membrane potential for `K⁺`, `Na⁺`, and `Cl⁻`:
`V_m = (R T / F) ln((P_K [K]_o + P_Na [Na]_o + P_Cl [Cl]_i) / (P_K [K]_i + P_Na [Na]_i + P_Cl [Cl]_o))`. -/
noncomputable def ghkVoltage (R T F P_K P_Na P_Cl K_o K_i Na_o Na_i Cl_o Cl_i : ℝ) : ℝ :=
  (R * T / F) * Real.log (ghkRatio P_K P_Na P_Cl K_o K_i Na_o Na_i Cl_o Cl_i)

/-- **GHK reduces to Nernst for potassium alone (`P_K > 0`, `P_Na = P_Cl = 0`).** -/
theorem ghk_reduces_to_nernst_K {R T F P_K K_o K_i Na_o Na_i Cl_o Cl_i : ℝ}
    (hPK : P_K ≠ 0) :
    ghkVoltage R T F P_K 0 0 K_o K_i Na_o Na_i Cl_o Cl_i =
      nernstPotential R T 1 F K_o K_i := by
  unfold ghkVoltage ghkRatio nernstPotential
  simp [mul_div_mul_left _ _ hPK]

/-- **GHK reduces to Nernst for sodium alone (`P_Na > 0`, `P_K = P_Cl = 0`).** -/
theorem ghk_reduces_to_nernst_Na {R T F P_Na K_o K_i Na_o Na_i Cl_o Cl_i : ℝ}
    (hPNa : P_Na ≠ 0) :
    ghkVoltage R T F 0 P_Na 0 K_o K_i Na_o Na_i Cl_o Cl_i =
      nernstPotential R T 1 F Na_o Na_i := by
  unfold ghkVoltage ghkRatio nernstPotential
  simp [mul_div_mul_left _ _ hPNa]

/-- **GHK reduces to Nernst for chloride alone (`P_Cl > 0`, `P_K = P_Na = 0`, valence `z = -1`).** -/
theorem ghk_reduces_to_nernst_Cl {R T F P_Cl K_o K_i Na_o Na_i Cl_o Cl_i : ℝ}
    (hPCl : P_Cl ≠ 0) (ho : 0 < Cl_o) (hi : 0 < Cl_i) :
    ghkVoltage R T F 0 0 P_Cl K_o K_i Na_o Na_i Cl_o Cl_i =
      nernstPotential R T (-1) F Cl_o Cl_i := by
  unfold ghkVoltage ghkRatio nernstPotential
  simp only [zero_mul, zero_add, mul_div_mul_left _ _ hPCl]
  rw [Real.log_div hi.ne' ho.ne', Real.log_div ho.ne' hi.ne']
  ring

/-! ### 3. Passive membrane as an RC circuit -/

/-- Passive isopotential membrane patch modelled as a parallel resistance `R_m` and
capacitance `C_m` with resting potential `V_rest`. -/
structure MembraneRC where
  /-- Membrane resistance `R_m > 0` (`Ω`). -/
  R_m : ℝ
  /-- Membrane capacitance `C_m > 0` (`F`). -/
  C_m : ℝ
  /-- Resting potential `V_rest` (`V`). -/
  V_rest : ℝ
  R_m_pos : 0 < R_m
  C_m_pos : 0 < C_m

namespace MembraneRC

/-- Membrane time constant `τ = R_m C_m` (`s`). -/
def tau (m : MembraneRC) : ℝ := m.R_m * m.C_m

/-- Computable rational time constant `τ = R_m C_m`. -/
def tauQ (R_m C_m : ℚ) : ℚ := R_m * C_m

theorem tauQ_cast (R_m C_m : ℚ) :
    ((tauQ R_m C_m : ℚ) : ℝ) = (R_m : ℝ) * (C_m : ℝ) := by
  simp [tauQ]

theorem tau_pos (m : MembraneRC) : 0 < m.tau :=
  mul_pos m.R_m_pos m.C_m_pos

/-- Steady-state voltage `V_∞ = V_rest + R_m I_ext` under constant injected current `I_ext`. -/
def steadyVoltage (m : MembraneRC) (I_ext : ℝ) : ℝ :=
  m.V_rest + m.R_m * I_ext

/-- Exact passive RC membrane trajectory starting from `V₀` under constant current `I_ext`:
`V(t) = V_∞ + (V₀ - V_∞) exp(-t / τ)`. -/
noncomputable def rcVoltage (m : MembraneRC) (V₀ I_ext t : ℝ) : ℝ :=
  m.steadyVoltage I_ext + (V₀ - m.steadyVoltage I_ext) * Real.exp (-t / m.tau)

/-- Initial condition: `rcVoltage m V₀ I_ext 0 = V₀`. -/
theorem rcVoltage_zero (m : MembraneRC) (V₀ I_ext : ℝ) :
    m.rcVoltage V₀ I_ext 0 = V₀ := by
  simp [rcVoltage]

/-- **Passive RC ODE verification:** `rcVoltage` satisfies
`C_m dV/dt = -(V - V_rest) / R_m + I_ext`, equivalently
`dV/dt = (V_rest - V) / τ + I_ext / C_m`. -/
theorem rcVoltage_hasDerivAt (m : MembraneRC) (V₀ I_ext t : ℝ) :
    HasDerivAt (m.rcVoltage V₀ I_ext)
      ((m.V_rest - m.rcVoltage V₀ I_ext t) / m.tau + I_ext / m.C_m) t := by
  have hτ : m.tau ≠ 0 := m.tau_pos.ne'
  have hR : m.R_m ≠ 0 := m.R_m_pos.ne'
  have hC : m.C_m ≠ 0 := m.C_m_pos.ne'
  have hlin : HasDerivAt (fun s : ℝ => -s / m.tau) (-1 / m.tau) t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).neg.div_const m.tau
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s / m.tau))
      (Real.exp (-t / m.tau) * (-1 / m.tau)) t := hlin.exp
  have hmul := hexp.const_mul (V₀ - m.steadyVoltage I_ext)
  have hfull := hmul.const_add (m.steadyVoltage I_ext)
  refine hfull.congr_deriv ?_
  unfold rcVoltage steadyVoltage tau
  field_simp [hR, hC]
  ring

/-- Equivalent current-balance form `C_m V'(t) + (V(t) - V_rest) / R_m = I_ext`. -/
theorem rcVoltage_current_balance (m : MembraneRC) (V₀ I_ext t : ℝ) :
    m.C_m * deriv (m.rcVoltage V₀ I_ext) t + (m.rcVoltage V₀ I_ext t - m.V_rest) / m.R_m =
      I_ext := by
  rw [(m.rcVoltage_hasDerivAt V₀ I_ext t).deriv]
  have hR : m.R_m ≠ 0 := m.R_m_pos.ne'
  have hC : m.C_m ≠ 0 := m.C_m_pos.ne'
  unfold tau
  field_simp [hR, hC]
  ring

/-- As `t → +∞`, passive RC voltage relaxes exponentially to `V_rest + R_m I_ext`. -/
theorem rcVoltage_tendsto_steady (m : MembraneRC) (V₀ I_ext : ℝ) :
    Tendsto (m.rcVoltage V₀ I_ext) atTop (𝓝 (m.steadyVoltage I_ext)) := by
  have hdiv : Tendsto (fun t : ℝ => t / m.tau) atTop atTop :=
    Filter.Tendsto.atTop_div_const m.tau_pos tendsto_id
  have hlin : Tendsto (fun t : ℝ => -t / m.tau) atTop atBot := by
    refine (tendsto_neg_atTop_atBot.comp hdiv).congr fun t => ?_
    simp [neg_div]
  have hexp : Tendsto (fun t : ℝ => Real.exp (-t / m.tau)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hadd : Tendsto (fun t : ℝ => m.steadyVoltage I_ext +
      (V₀ - m.steadyVoltage I_ext) * Real.exp (-t / m.tau)) atTop
      (𝓝 (m.steadyVoltage I_ext + (V₀ - m.steadyVoltage I_ext) * 0)) :=
    tendsto_const_nhds.add (hexp.const_mul (V₀ - m.steadyVoltage I_ext))
  unfold rcVoltage
  simpa only [mul_zero, add_zero] using hadd

end MembraneRC

/-- Electrostatic energy `(1/2) C_m ΔV²` stored on a membrane patch for voltage swing `ΔV`. -/
noncomputable def capacitorEnergy (C_m ΔV : ℝ) : ℝ := (1 / 2 : ℝ) * C_m * ΔV ^ 2

/-- Computable rational capacitive energy `(1/2) C_m ΔV²`. -/
def capacitorEnergyQ (C_m ΔV : ℚ) : ℚ := (1 / 2 : ℚ) * C_m * ΔV ^ 2

theorem capacitorEnergyQ_cast (C_m ΔV : ℚ) :
    ((capacitorEnergyQ C_m ΔV : ℚ) : ℝ) = capacitorEnergy C_m ΔV := by
  simp [capacitorEnergyQ, capacitorEnergy]

theorem capacitorEnergy_nonneg {C_m ΔV : ℝ} (hC : 0 ≤ C_m) :
    0 ≤ capacitorEnergy C_m ΔV := by
  unfold capacitorEnergy
  positivity

/-! ### 4. Ontology reading: carry-forward subthreshold whole vs restoring spike cuts -/

/-- **Subthreshold passive RC dynamics is carry-forward:** for any fixed duration `t` and input
current `I_ext`, the map `V₀ ↦ rcVoltage m V₀ I_ext t` is injective (`CarryForward` /
`Unification.Restoring.IsCarryForward`), so it does not collapse distinct subthreshold states into
a restoring record. -/
theorem rc_subthreshold_carry_forward (m : MembraneRC) (I_ext t : ℝ) :
    CarryForward (fun V₀ => m.rcVoltage V₀ I_ext t) := by
  intro V₁ V₂ h
  have hexp : Real.exp (-t / m.tau) ≠ 0 := Real.exp_ne_zero _
  unfold MembraneRC.rcVoltage at h
  have hmul : (V₁ - m.steadyVoltage I_ext) * Real.exp (-t / m.tau) =
      (V₂ - m.steadyVoltage I_ext) * Real.exp (-t / m.tau) := by
    linarith
  have hsub := mul_right_cancel₀ hexp hmul
  linarith

/-- Membrane spike detection at voltage threshold `θ` reuses `NeuroImaging.Ontology.ThresholdCut`
(`Unification.ThresholdRecord.threshold`) directly: a discrete Boolean cut on the continuous
membrane potential. -/
noncomputable def spikeCut (θ V : ℝ) : Bool :=
  ThresholdCut θ V

/-- Applying the membrane spike threshold and restoring to the class representative is a restoring
write in the sense of `NeuroImaging.Ontology.RestoringCut` (`Unification.Restoring.IsRestoring`). -/
theorem membrane_threshold_restores (θ : ℝ) :
    RestoringCut (thresholdPartition θ) ((thresholdPartition θ).representative ∘ spikeCut θ) :=
  thresholdCut_is_restoring θ

/-- Physical hypothesis bundling the thermodynamic dissipation of a finite family of membrane
cut events (such as action-potential threshold crossings) against a thermal bath at `kT > 0`.
Each event dissipates capacitive/metabolic heat at least the Landauer floor `kT ln 2`. -/
structure MembraneCutCost (Event : Type*) where
  /-- Thermal energy scale `k_B T > 0`. -/
  kT : ℝ
  hkT : 0 < kT
  /-- Capacitive or metabolic heat dissipated by registering each membrane cut event. -/
  eventHeat : Event → ℝ
  /-- Each membrane cut event dissipates at least `k_B T ln 2`. -/
  above_landauer : ∀ e : Event, kT * Real.log 2 ≤ eventHeat e

/-- Every `MembraneCutCost` instantiates the repository's `Unification.Registration.Registrar`. -/
def MembraneCutCost.toRegistrar {Event : Type*} (M : MembraneCutCost Event) : Registrar Event where
  kT := M.kT
  hkT := M.hkT
  cellHeat := M.eventHeat
  landauer := M.above_landauer

/-- **Membrane cut Landauer bound:** registering a finite set `S : ImageRecord Event` of membrane
cut events dissipates at least `|S| · k_B T ln 2` of heat (via
`NeuroImaging.Ontology.imageRecord_landauer_floor`). -/
theorem membrane_cut_heat_ge_landauer {Event : Type*} (M : MembraneCutCost Event)
    (S : ImageRecord Event) :
    (S.card : ℝ) * (M.kT * Real.log 2) ≤ M.toRegistrar.recordHeat S :=
  imageRecord_landauer_floor M.toRegistrar S

/-- Any nonempty membrane spike record is thermodynamically irreversible (strictly positive heat,
via `NeuroImaging.Ontology.imageRecord_irreversible_heat`). -/
theorem membrane_cut_irreversible {Event : Type*} (M : MembraneCutCost Event)
    {S : ImageRecord Event} (hS : S.Nonempty) :
    0 < M.toRegistrar.recordHeat S :=
  imageRecord_irreversible_heat M.toRegistrar hS

end NeuroImaging.Bio.Membrane

#print axioms NeuroImaging.Bio.Membrane.nernst_iff_boltzmann_equilibrium
#print axioms NeuroImaging.Bio.Membrane.nernstPotential_eq_zero_of_equal
#print axioms NeuroImaging.Bio.Membrane.nernstPotential_swap
#print axioms NeuroImaging.Bio.Membrane.nernstPotential_pos_iff_cation
#print axioms NeuroImaging.Bio.Membrane.ghkRatioQ_cast
#print axioms NeuroImaging.Bio.Membrane.ghk_reduces_to_nernst_K
#print axioms NeuroImaging.Bio.Membrane.ghk_reduces_to_nernst_Na
#print axioms NeuroImaging.Bio.Membrane.ghk_reduces_to_nernst_Cl
#print axioms NeuroImaging.Bio.Membrane.MembraneRC.tauQ_cast
#print axioms NeuroImaging.Bio.Membrane.MembraneRC.tau_pos
#print axioms NeuroImaging.Bio.Membrane.MembraneRC.rcVoltage_zero
#print axioms NeuroImaging.Bio.Membrane.MembraneRC.rcVoltage_hasDerivAt
#print axioms NeuroImaging.Bio.Membrane.MembraneRC.rcVoltage_current_balance
#print axioms NeuroImaging.Bio.Membrane.MembraneRC.rcVoltage_tendsto_steady
#print axioms NeuroImaging.Bio.Membrane.capacitorEnergyQ_cast
#print axioms NeuroImaging.Bio.Membrane.capacitorEnergy_nonneg
#print axioms NeuroImaging.Bio.Membrane.rc_subthreshold_carry_forward
#print axioms NeuroImaging.Bio.Membrane.membrane_threshold_restores
#print axioms NeuroImaging.Bio.Membrane.membrane_cut_heat_ge_landauer
#print axioms NeuroImaging.Bio.Membrane.membrane_cut_irreversible
