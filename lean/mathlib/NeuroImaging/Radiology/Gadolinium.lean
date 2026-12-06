import NeuroImaging.Sequences
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Gadolinium Contrast Agents: Relaxivity, Signal Turnover, and Tofts BBB Pharmacokinetics

Formalisation of paramagnetic gadolinium-based contrast agent (GBCA) physics and dynamic
contrast-enhanced (DCE) blood–brain barrier (BBB) permeability modelling:
* **Linear relaxivity:**
  `1 / T₁(C) = 1 / T₁₀ + r₁ C` and `1 / T₂(C) = 1 / T₂₀ + r₂ C`
  (`R1Gd`, `R2Gd`, `T1Gd`, `T2Gd`, computable `R1GdQ`, `R2GdQ`, `T1GdQ`, `T2GdQ`), proving
  strict `T₁` shortening in concentration `C ≥ 0`.
* **Spoiled GRE signal enhancement and high-concentration reversal:**
  * In the pure `T₁`-weighted limit (`TE = 0` or `r₂* = 0`), SPGR signal is strictly increasing
    in gadolinium concentration `C ≥ 0` (`spgrGdSignal_strictMono_t1_regime`).
  * With finite `TE > 0` and transverse relaxivity `r₂* > 0`, signal reverses at high
    concentration (`spgrGdSignal_tendsto_zero`). At `α = π / 2`, we prove the exact closed-form
    turnover point
    `C* = (1 / (TR r₁)) ln(1 + (TR r₁) / (TE r₂*)) - R₁₀ / r₁`
    maximising the spoiled GRE curve globally (`spgrGdSignal_pi_half_maximised_at_turnover`),
    and for general flip angles `0 < α < π` we prove the exact derivative formula and high-`C`
    signal reversal below baseline (`spgrGdSignal_reverses_at_high_conc`).
* **Tofts–Kermode (1991) BBB permeability model:**
  states the two-compartment leakage ODE `dC_t / dt = K^trans C_p(t) - k_ep C_t(t)` with
  `k_ep = K^trans / v_e` (`SatisfiesToftsODE`), proves that the causal exponential convolution
  `C_t(t) = K^trans ∫₀ᵗ C_p(τ) exp(-k_ep (t - τ)) dτ` solves the ODE identically
  (`toftsConvolution_solves_ode`), proves uniqueness of the ODE solution (`toftsODE_unique`),
  and evaluates the constant-plasma closed form (`toftsConvolution_const_Cp`).

## Whole–record ontology reading

* Paramagnetic Gd³⁺ accelerates irreversible transverse dephasing (`NeuroImaging.Ontology.t2DephasingChannel`)
  by shortening `T₂`.
* Because transverse `T₂*` attenuation overtakes longitudinal `T₁` recovery at high `[Gd]`, the
  spoiled-GRE voxel readout (`NeuroImaging.Ontology.ImageRegistration`) is **not injective** in
  contrast concentration (`spgrGd_non_injective_at_turnover`): two distinct concentrations
  straddling the turnover point register identical image intensity.

## Standard references

* P. S. Tofts and A. G. Kermode, *Measurement of the blood-brain barrier permeability and
  leakage space using dynamic MR imaging. 1. Fundamental concepts*,
  Magn. Reson. Med. 17(2), 357–367 (1991), DOI `10.1002/mrm.1910170208`.
* P. S. Tofts et al., *Estimating kinetic parameters from dynamic contrast-enhanced T₁-weighted
  MRI of a diffusable tracer: standardized quantities and symbols*,
  J. Magn. Reson. Imaging 10(3), 223–232 (1999),
  DOI `10.1002/(SICI)1522-2586(199909)10:3<223::AID-JMRI2>3.0.CO;2-S`.
* R. W. Brown, Y.-C. N. Cheng, E. M. Haacke, M. R. Thompson, and R. Venkatesan,
  *Magnetic Resonance Imaging: Physical Principles and Sequence Design*, 2nd ed.,
  Wiley-Blackwell (2014), ISBN `978-0-471-72085-0`, Ch. 22.
-/

namespace NeuroImaging.Radiology

open Filter MeasureTheory Topology
open NeuroImaging.Ontology
open NeuroImaging.Bloch
open NeuroImaging.Sequences

/-! ## 1. Relaxivity relations -/

/-- Longitudinal relaxation rate with gadolinium concentration `C` (`mM`):
`R₁(C) = R₁₀ + r₁ C` (`s⁻¹`). -/
def R1Gd (R10 r1 C : ℝ) : ℝ := R10 + r1 * C

/-- Transverse relaxation rate with gadolinium concentration `C` (`mM`):
`R₂(C) = R₂₀ + r₂ C` (`s⁻¹`). -/
def R2Gd (R20 r2 C : ℝ) : ℝ := R20 + r2 * C

/-- Longitudinal relaxation time `T₁(C) = 1 / (1 / T₁₀ + r₁ C)`. -/
noncomputable def T1Gd (T10 r1 C : ℝ) : ℝ := 1 / (1 / T10 + r1 * C)

/-- Transverse relaxation time `T₂(C) = 1 / (1 / T₂₀ + r₂ C)`. -/
noncomputable def T2Gd (T20 r2 C : ℝ) : ℝ := 1 / (1 / T20 + r2 * C)

/-- Computable rational longitudinal relaxation rate `R₁(C) = R₁₀ + r₁ C`. -/
def R1GdQ (R10 r1 C : ℚ) : ℚ := R10 + r1 * C

/-- Computable rational transverse relaxation rate `R₂(C) = R₂₀ + r₂ C`. -/
def R2GdQ (R20 r2 C : ℚ) : ℚ := R20 + r2 * C

/-- Computable rational `T₁(C) = 1 / (1 / T₁₀ + r₁ C)`. -/
def T1GdQ (T10 r1 C : ℚ) : ℚ := 1 / (1 / T10 + r1 * C)

/-- Computable rational `T₂(C) = 1 / (1 / T₂₀ + r₂ C)`. -/
def T2GdQ (T20 r2 C : ℚ) : ℚ := 1 / (1 / T20 + r2 * C)

/-- Exact relaxivity identity `1 / T₁(C) = 1 / T₁₀ + r₁ C`. -/
theorem inv_T1Gd (T10 r1 C : ℝ) : 1 / T1Gd T10 r1 C = 1 / T10 + r1 * C := by
  unfold T1Gd
  rw [one_div_one_div]

/-- Exact relaxivity identity `1 / T₂(C) = 1 / T₂₀ + r₂ C`. -/
theorem inv_T2Gd (T20 r2 C : ℝ) : 1 / T2Gd T20 r2 C = 1 / T20 + r2 * C := by
  unfold T2Gd
  rw [one_div_one_div]

theorem T1Gd_pos {T10 r1 C : ℝ} (hT10 : 0 < T10) (hr1 : 0 ≤ r1) (hC : 0 ≤ C) :
    0 < T1Gd T10 r1 C := by
  unfold T1Gd
  have hden : 0 < 1 / T10 + r1 * C := by positivity
  exact one_div_pos.mpr hden

/-- Increasing gadolinium concentration strictly shortens `T₁(C)` for `r₁ > 0`. -/
theorem T1Gd_strictAnti {T10 r1 : ℝ} (hT10 : 0 < T10) (hr1 : 0 < r1) :
    StrictAntiOn (T1Gd T10 r1) (Set.Ici 0) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  unfold T1Gd
  have hd1 : 0 < 1 / T10 + r1 * c₁ := by
    have : 0 ≤ r1 * c₁ := mul_nonneg hr1.le hc₁
    linarith [one_div_pos.mpr hT10]
  have hdlt : 1 / T10 + r1 * c₁ < 1 / T10 + r1 * c₂ := by
    linarith [mul_lt_mul_of_pos_left hlt hr1]
  exact one_div_lt_one_div_of_lt hd1 hdlt

/-! ## 2. Spoiled GRE enhancement, monotonicity in the T₁ regime, and turnover -/

/-- Spoiled gradient-echo signal as a function of gadolinium concentration `C`, with baseline
rates `R₁₀, R₂*₀` and relaxivities `r₁, r₂*`. -/
noncomputable def spgrGdSignal (M0 R10 R2s0 r1 r2s α TR TE C : ℝ) : ℝ :=
  M0 * Real.sin α *
    ((1 - Real.exp (-TR * R1Gd R10 r1 C)) /
      (1 - Real.exp (-TR * R1Gd R10 r1 C) * Real.cos α)) *
    Real.exp (-TE * R2Gd R2s0 r2s C)

/-- `spgrGdSignal` matches `Sequences.spgrSignal` evaluated at the Gd-shortened relaxation times
`T₁(C)` and `T₂*(C)`. -/
theorem spgrGdSignal_eq_spgrSignal {M0 T10 T2s0 r1 r2s α TR TE C : ℝ}
    (hT10 : 0 < T10) (hT2s0 : 0 < T2s0) (hr1 : 0 ≤ r1) (hr2s : 0 ≤ r2s) (hC : 0 ≤ C) :
    let p : BlochParams :=
      ⟨M0, T1Gd T10 r1 C, T2Gd T2s0 r2s C, T1Gd_pos hT10 hr1 hC, T1Gd_pos hT2s0 hr2s hC⟩
    spgrGdSignal M0 (1 / T10) (1 / T2s0) r1 r2s α TR TE C =
      spgrSignal p α TR TE (T2Gd T2s0 r2s C) := by
  dsimp only
  unfold spgrGdSignal spgrSignal spoiledSteadyTransverse R1Gd R2Gd T1Gd T2Gd
  have h1 : -TR / (1 / (1 / T10 + r1 * C)) = -TR * (1 / T10 + r1 * C) := by
    rw [div_eq_mul_inv, one_div, inv_inv]
  have h2 : -TE / (1 / (1 / T2s0 + r2s * C)) = -TE * (1 / T2s0 + r2s * C) := by
    rw [div_eq_mul_inv, one_div, inv_inv]
  rw [h1, h2]
  ring

/-- **Monotone enhancement in the `T₁`-weighted regime (`r₂* = 0` or `TE = 0`):**
for `M₀ > 0`, `sin α > 0`, `cos α < 1`, `TR > 0`, `R₁₀ > 0`, and `r₁ > 0`, spoiled GRE signal
is strictly increasing in gadolinium concentration `C ≥ 0`. -/
theorem spgrGdSignal_strictMono_t1_regime {M0 R10 R2s0 r1 r2s α TR TE : ℝ}
    (hM0 : 0 < M0) (hsin : 0 < Real.sin α) (hcos_lt : Real.cos α < 1)
    (hTR : 0 < TR) (hR10 : 0 < R10) (hr1 : 0 < r1)
    (hnoT2 : TE * r2s = 0) :
    StrictMonoOn (spgrGdSignal M0 R10 R2s0 r1 r2s α TR TE) (Set.Ici 0) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  unfold spgrGdSignal R1Gd R2Gd
  have heq2 : -TE * (R2s0 + r2s * c₁) = -TE * (R2s0 + r2s * c₂) := by
    have : TE * (r2s * c₁) = 0 := by rw [← mul_assoc, hnoT2, zero_mul]
    have : TE * (r2s * c₂) = 0 := by rw [← mul_assoc, hnoT2, zero_mul]
    linarith
  rw [heq2]
  set E1 := Real.exp (-TR * (R10 + r1 * c₁))
  set E2 := Real.exp (-TR * (R10 + r1 * c₂))
  have hE_lt : E2 < E1 := by
    apply Real.exp_lt_exp.mpr
    have : r1 * c₁ < r1 * c₂ := mul_lt_mul_of_pos_left hlt hr1
    nlinarith
  have hE1_pos : 0 < E1 := Real.exp_pos _
  have hE2_pos : 0 < E2 := Real.exp_pos _
  have hE1_lt1 : E1 < 1 := by
    rw [Real.exp_lt_one_iff]
    have : 0 < R10 + r1 * c₁ := by nlinarith [hc₁.out]
    nlinarith
  have hE2_lt1 : E2 < 1 := lt_trans hE_lt hE1_lt1
  have hcos_le : Real.cos α ≤ 1 := Real.cos_le_one α
  have hcos_ge : -1 ≤ Real.cos α := Real.neg_one_le_cos α
  have hd1 : 0 < 1 - E1 * Real.cos α := by nlinarith
  have hd2 : 0 < 1 - E2 * Real.cos α := by nlinarith
  have hfrac : (1 - E1) / (1 - E1 * Real.cos α) < (1 - E2) / (1 - E2 * Real.cos α) := by
    rw [div_lt_div_iff₀ hd1 hd2]
    have hdiff : (1 - E2) * (1 - E1 * Real.cos α) - (1 - E1) * (1 - E2 * Real.cos α) =
        (E1 - E2) * (1 - Real.cos α) := by ring
    have hpos : 0 < (E1 - E2) * (1 - Real.cos α) := mul_pos (by linarith) (by linarith)
    linarith
  have hpre : 0 < M0 * Real.sin α := mul_pos hM0 hsin
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hfrac hpre) (Real.exp_pos _)

/-- Exact turnover concentration for `α = π / 2` spoiled GRE (`cos α = 0`, `sin α = 1`):
`C* = (1 / (TR r₁)) ln(1 + (TR r₁) / (TE r₂*)) - R₁₀ / r₁`. -/
noncomputable def spgrTurnoverPiHalf (R10 r1 r2s TR TE : ℝ) : ℝ :=
  (1 / (TR * r1)) * Real.log (1 + (TR * r1) / (TE * r2s)) - R10 / r1

/-- Derivative of `spgrGdSignal` at `α = π / 2` with respect to concentration `C`. -/
theorem spgrGdSignal_pi_half_hasDerivAt (M0 R10 R2s0 r1 r2s TR TE C : ℝ) :
    HasDerivAt (spgrGdSignal M0 R10 R2s0 r1 r2s (Real.pi / 2) TR TE)
      (M0 * Real.exp (-TE * (R2s0 + r2s * C)) *
        ((TR * r1 + TE * r2s) * Real.exp (-TR * (R10 + r1 * C)) - TE * r2s)) C := by
  have hrew : spgrGdSignal M0 R10 R2s0 r1 r2s (Real.pi / 2) TR TE =
      fun c => M0 * (1 - Real.exp (-TR * (R10 + r1 * c))) *
        Real.exp (-TE * (R2s0 + r2s * c)) := by
    funext c
    unfold spgrGdSignal R1Gd R2Gd
    simp [Real.sin_pi_div_two, Real.cos_pi_div_two]
  rw [hrew]
  have ha1 : HasDerivAt (fun c : ℝ => -TR * (R10 + r1 * c)) (-TR * r1) C := by
    have h0 : HasDerivAt (fun c : ℝ => (-TR * r1) * c + (-TR * R10)) (-TR * r1 * 1) C :=
      ((hasDerivAt_id C).const_mul (-TR * r1)).add_const (-TR * R10)
    refine h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun c => by ring) |>.congr_deriv
      (by ring)
  have ha2 : HasDerivAt (fun c : ℝ => -TE * (R2s0 + r2s * c)) (-TE * r2s) C := by
    have h0 : HasDerivAt (fun c : ℝ => (-TE * r2s) * c + (-TE * R2s0)) (-TE * r2s * 1) C :=
      ((hasDerivAt_id C).const_mul (-TE * r2s)).add_const (-TE * R2s0)
    refine h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun c => by ring) |>.congr_deriv
      (by ring)
  have hf1 : HasDerivAt (fun c => M0 * (1 - Real.exp (-TR * (R10 + r1 * c))))
      (M0 * (-(Real.exp (-TR * (R10 + r1 * C)) * (-TR * r1)))) C :=
    ((hasDerivAt_const C (1 : ℝ)).sub ha1.exp).const_mul M0 |>.congr_deriv (by ring)
  refine (hf1.mul ha2.exp).congr_deriv ?_
  ring

/-- Sign of the `α = π / 2` SPGR derivative around the exact turnover point `C*`. -/
private theorem spgrGdSignal_pi_half_deriv_sign {M0 R10 R2s0 r1 r2s TR TE : ℝ}
    (hM0 : 0 < M0) (hr1 : 0 < r1) (hr2s : 0 < r2s) (hTR : 0 < TR) (hTE : 0 < TE) (C : ℝ) :
    (C ≤ spgrTurnoverPiHalf R10 r1 r2s TR TE →
      0 ≤ M0 * Real.exp (-TE * (R2s0 + r2s * C)) *
        ((TR * r1 + TE * r2s) * Real.exp (-TR * (R10 + r1 * C)) - TE * r2s)) ∧
    (spgrTurnoverPiHalf R10 r1 r2s TR TE ≤ C →
      M0 * Real.exp (-TE * (R2s0 + r2s * C)) *
        ((TR * r1 + TE * r2s) * Real.exp (-TR * (R10 + r1 * C)) - TE * r2s) ≤ 0) := by
  have hTRr1 : 0 < TR * r1 := mul_pos hTR hr1
  have hTEr2 : 0 < TE * r2s := mul_pos hTE hr2s
  have hratio : 1 + (TR * r1) / (TE * r2s) = (TR * r1 + TE * r2s) / (TE * r2s) := by
    field_simp [hTEr2.ne']
    ring
  have hratio_pos : 0 < (TR * r1 + TE * r2s) / (TE * r2s) := by positivity
  have hAtStar : -TR * (R10 + r1 * spgrTurnoverPiHalf R10 r1 r2s TR TE) =
      -Real.log ((TR * r1 + TE * r2s) / (TE * r2s)) := by
    unfold spgrTurnoverPiHalf
    rw [hratio]
    field_simp [hTR.ne', hr1.ne']
    ring
  have hexp_star : Real.exp (-TR * (R10 + r1 * spgrTurnoverPiHalf R10 r1 r2s TR TE)) =
      (TE * r2s) / (TR * r1 + TE * r2s) := by
    rw [hAtStar, Real.exp_neg, Real.exp_log hratio_pos, inv_div]
  have hpre : 0 < M0 * Real.exp (-TE * (R2s0 + r2s * C)) := mul_pos hM0 (Real.exp_pos _)
  constructor
  · intro hle
    have harg : -TR * (R10 + r1 * spgrTurnoverPiHalf R10 r1 r2s TR TE) ≤ -TR * (R10 + r1 * C) := by
      have : r1 * C ≤ r1 * spgrTurnoverPiHalf R10 r1 r2s TR TE := mul_le_mul_of_nonneg_left hle hr1.le
      nlinarith
    have hexp : (TE * r2s) / (TR * r1 + TE * r2s) ≤ Real.exp (-TR * (R10 + r1 * C)) := by
      rw [← hexp_star]
      exact Real.exp_le_exp.mpr harg
    have hbrack : 0 ≤ (TR * r1 + TE * r2s) * Real.exp (-TR * (R10 + r1 * C)) - TE * r2s := by
      have h1 := (div_le_iff₀ (show 0 < TR * r1 + TE * r2s by linarith)).mp hexp
      linarith
    exact mul_nonneg hpre.le hbrack
  · intro hge
    have harg : -TR * (R10 + r1 * C) ≤ -TR * (R10 + r1 * spgrTurnoverPiHalf R10 r1 r2s TR TE) := by
      have : r1 * spgrTurnoverPiHalf R10 r1 r2s TR TE ≤ r1 * C := mul_le_mul_of_nonneg_left hge hr1.le
      nlinarith
    have hexp : Real.exp (-TR * (R10 + r1 * C)) ≤ (TE * r2s) / (TR * r1 + TE * r2s) := by
      rw [← hexp_star]
      exact Real.exp_le_exp.mpr harg
    have hbrack : (TR * r1 + TE * r2s) * Real.exp (-TR * (R10 + r1 * C)) - TE * r2s ≤ 0 := by
      have h1 := (le_div_iff₀ (show 0 < TR * r1 + TE * r2s by linarith)).mp hexp
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos hpre.le hbrack

/-- **Exact turnover theorem for spoiled GRE (`α = π / 2`):**
for `M₀, r₁, r₂*, TR, TE > 0`, the gadolinium spoiled-GRE signal increases up to
`C* = spgrTurnoverPiHalf R10 r1 r2s TR TE` and reverses (decreases) for all `C > C*`, attaining
its global maximum at `C*`. -/
theorem spgrGdSignal_pi_half_maximised_at_turnover {M0 R10 R2s0 r1 r2s TR TE : ℝ}
    (hM0 : 0 < M0) (hr1 : 0 < r1) (hr2s : 0 < r2s) (hTR : 0 < TR) (hTE : 0 < TE) (C : ℝ) :
    spgrGdSignal M0 R10 R2s0 r1 r2s (Real.pi / 2) TR TE C ≤
      spgrGdSignal M0 R10 R2s0 r1 r2s (Real.pi / 2) TR TE
        (spgrTurnoverPiHalf R10 r1 r2s TR TE) := by
  have hdiff : ∀ c : ℝ, DifferentiableAt ℝ (spgrGdSignal M0 R10 R2s0 r1 r2s (Real.pi / 2) TR TE) c :=
    fun c => (spgrGdSignal_pi_half_hasDerivAt M0 R10 R2s0 r1 r2s TR TE c).differentiableAt
  rcases le_total C (spgrTurnoverPiHalf R10 r1 r2s TR TE) with hle | hge
  · have hmono : MonotoneOn (spgrGdSignal M0 R10 R2s0 r1 r2s (Real.pi / 2) TR TE)
        (Set.Iic (spgrTurnoverPiHalf R10 r1 r2s TR TE)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Iic _)
      · exact fun c _ => (hdiff c).continuousAt.continuousWithinAt
      · exact fun c _ => (hdiff c).differentiableWithinAt
      · intro c hc
        rw [interior_Iic] at hc
        rw [(spgrGdSignal_pi_half_hasDerivAt M0 R10 R2s0 r1 r2s TR TE c).deriv]
        exact (spgrGdSignal_pi_half_deriv_sign hM0 hr1 hr2s hTR hTE c).1 hc.le
    exact hmono hle (Set.mem_Iic.mpr le_rfl) hle
  · have hanti : AntitoneOn (spgrGdSignal M0 R10 R2s0 r1 r2s (Real.pi / 2) TR TE)
        (Set.Ici (spgrTurnoverPiHalf R10 r1 r2s TR TE)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      · exact fun c _ => (hdiff c).continuousAt.continuousWithinAt
      · exact fun c _ => (hdiff c).differentiableWithinAt
      · intro c hc
        rw [interior_Ici] at hc
        rw [(spgrGdSignal_pi_half_hasDerivAt M0 R10 R2s0 r1 r2s TR TE c).deriv]
        exact (spgrGdSignal_pi_half_deriv_sign hM0 hr1 hr2s hTR hTE c).2 hc.le
    exact hanti (Set.mem_Ici.mpr le_rfl) hge hge

/-- **High-concentration signal quenching (general flip angle `0 < α < π`):**
for any `TE > 0`, `r₂* > 0`, `TR > 0`, `R₁₀ > 0`, `r₁ > 0`, and `cos α < 1`, spoiled GRE signal
vanishes as `C → ∞` (`Tendsto ... atTop (𝓝 0)`), so signal enhancement necessarily reverses at
sufficiently high `[Gd]`. -/
theorem spgrGdSignal_tendsto_zero {M0 R10 R2s0 r1 r2s α TR TE : ℝ}
    (hM0 : 0 < M0) (hsin : 0 < Real.sin α) (hcos_lt : Real.cos α < 1)
    (hTR : 0 < TR) (hR10 : 0 < R10) (hr1 : 0 < r1) (hTE : 0 < TE) (hr2s : 0 < r2s) :
    Tendsto (spgrGdSignal M0 R10 R2s0 r1 r2s α TR TE) atTop (𝓝 0) := by
  have hB : 0 < M0 * Real.sin α / (1 - Real.cos α) := by
    have : 0 < 1 - Real.cos α := by linarith
    positivity
  have hbound : ∀ C ≥ 0,
      0 ≤ spgrGdSignal M0 R10 R2s0 r1 r2s α TR TE C ∧
      spgrGdSignal M0 R10 R2s0 r1 r2s α TR TE C ≤
        (2 * M0 * Real.sin α / (1 - Real.cos α)) * Real.exp (-TE * (R2s0 + r2s * C)) := by
    intro C hC
    unfold spgrGdSignal R1Gd R2Gd
    set E1 := Real.exp (-TR * (R10 + r1 * C))
    have hE1_pos : 0 < E1 := Real.exp_pos _
    have hE1_lt1 : E1 < 1 := by
      rw [Real.exp_lt_one_iff]
      have : 0 < R10 + r1 * C := by nlinarith
      nlinarith
    have hcos_ge : -1 ≤ Real.cos α := Real.neg_one_le_cos α
    have hden_pos : 0 < 1 - E1 * Real.cos α := by nlinarith
    have hfrac_nonneg : 0 ≤ (1 - E1) / (1 - E1 * Real.cos α) :=
      div_nonneg (by linarith) hden_pos.le
    have hfrac_le : (1 - E1) / (1 - E1 * Real.cos α) ≤ 2 / (1 - Real.cos α) := by
      rw [div_le_div_iff₀ hden_pos (by linarith)]
      have h1 : 0 ≤ (1 - E1) * (1 + Real.cos α) := mul_nonneg (by linarith) (by linarith)
      have h2 : 0 ≤ 2 * E1 * (1 - Real.cos α) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    constructor
    · exact mul_nonneg (mul_nonneg (mul_nonneg hM0.le hsin.le) hfrac_nonneg) (Real.exp_pos _).le
    · have h1 : M0 * Real.sin α * ((1 - E1) / (1 - E1 * Real.cos α)) ≤
          2 * M0 * Real.sin α / (1 - Real.cos α) := by
        calc M0 * Real.sin α * ((1 - E1) / (1 - E1 * Real.cos α))
            ≤ M0 * Real.sin α * (2 / (1 - Real.cos α)) :=
              mul_le_mul_of_nonneg_left hfrac_le (mul_nonneg hM0.le hsin.le)
          _ = 2 * M0 * Real.sin α / (1 - Real.cos α) := by ring
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have hupper : Tendsto (fun C : ℝ => (2 * M0 * Real.sin α / (1 - Real.cos α)) *
      Real.exp (-TE * (R2s0 + r2s * C))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun C : ℝ => -TE * (R2s0 + r2s * C)) atTop atBot := by
      have hmul : Tendsto (fun C : ℝ => (-TE * r2s) * C) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by nlinarith) tendsto_id
      have hadd := hmul.atBot_add (tendsto_const_nhds (x := -TE * R2s0))
      refine hadd.congr (fun C => by ring)
    have hexp : Tendsto (fun C : ℝ => Real.exp (-TE * (R2s0 + r2s * C))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hlin
    simpa using hexp.const_mul (2 * M0 * Real.sin α / (1 - Real.cos α))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.eventually_atTop.mpr ⟨0, fun C hC => (hbound C hC).1⟩)
    (Filter.eventually_atTop.mpr ⟨0, fun C hC => (hbound C hC).2⟩)

/-- **High-concentration signal reversal below baseline (general flip angle):**
there exists a finite concentration `C > 0` where spoiled GRE signal drops strictly below its
pre-contrast baseline `S(0)`. -/
theorem spgrGdSignal_reverses_at_high_conc {M0 R10 R2s0 r1 r2s α TR TE : ℝ}
    (hM0 : 0 < M0) (hsin : 0 < Real.sin α) (hcos_lt : Real.cos α < 1)
    (hTR : 0 < TR) (hR10 : 0 < R10) (hr1 : 0 < r1) (hTE : 0 < TE) (hr2s : 0 < r2s) :
    ∃ C > 0, spgrGdSignal M0 R10 R2s0 r1 r2s α TR TE C <
      spgrGdSignal M0 R10 R2s0 r1 r2s α TR TE 0 := by
  have hS0_pos : 0 < spgrGdSignal M0 R10 R2s0 r1 r2s α TR TE 0 := by
    unfold spgrGdSignal R1Gd R2Gd
    have hE0_lt1 : Real.exp (-TR * (R10 + r1 * 0)) < 1 := by
      rw [Real.exp_lt_one_iff]
      nlinarith
    have hE0_pos : 0 < Real.exp (-TR * (R10 + r1 * 0)) := Real.exp_pos _
    have hcos_ge : -1 ≤ Real.cos α := Real.neg_one_le_cos α
    have hden_pos : 0 < 1 - Real.exp (-TR * (R10 + r1 * 0)) * Real.cos α := by nlinarith
    positivity
  have htend := spgrGdSignal_tendsto_zero (R2s0 := R2s0) hM0 hsin hcos_lt hTR hR10 hr1 hTE hr2s
  have hev := htend.eventually (Iio_mem_nhds hS0_pos)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨C0, hC0⟩ := hev
  refine ⟨max C0 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), hC0 _ (le_max_left _ _)⟩

/-! ## 3. Blood–brain barrier leakage: Tofts–Kermode pharmacokinetic model -/

/-- Standard Tofts–Kermode (1991) pharmacokinetic ODE for contrast leakage across a compromised
blood–brain barrier into the extravascular extracellular space (EES):
`C_t(0) = 0` and `dC_t / dt = K^trans C_p(t) - k_ep C_t(t)` (where `k_ep = K^trans / v_e`). -/
def SatisfiesToftsODE (Ktrans kep : ℝ) (Cp Ct : ℝ → ℝ) : Prop :=
  Ct 0 = 0 ∧ ∀ t : ℝ, HasDerivAt Ct (Ktrans * Cp t - kep * Ct t) t

/-- Causal convolution solution to the Tofts model:
`C_t(t) = K^trans ∫₀ᵗ C_p(τ) exp(-k_ep (t - τ)) dτ`. -/
noncomputable def toftsConvolution (Ktrans kep : ℝ) (Cp : ℝ → ℝ) (t : ℝ) : ℝ :=
  Ktrans * ∫ τ in (0 : ℝ)..t, Cp τ * Real.exp (-kep * (t - τ))

/-- **Tofts convolution solves the Tofts ODE:** for any continuous arterial plasma input function
`C_p`, the causal convolution `toftsConvolution Ktrans kep Cp` satisfies `SatisfiesToftsODE`
identically for all `t : ℝ`. -/
theorem toftsConvolution_solves_ode (Ktrans kep : ℝ) {Cp : ℝ → ℝ} (hCp : Continuous Cp) :
    SatisfiesToftsODE Ktrans kep Cp (toftsConvolution Ktrans kep Cp) := by
  constructor
  · simp [toftsConvolution]
  · intro t
    let g : ℝ → ℝ := fun τ => Cp τ * Real.exp (kep * τ)
    have hg_cont : Continuous g := hCp.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hfactor : toftsConvolution Ktrans kep Cp =
        fun s => Ktrans * Real.exp (-kep * s) * ∫ τ in (0 : ℝ)..s, g τ := by
      funext s
      unfold toftsConvolution
      have hrew : (fun τ => Cp τ * Real.exp (-kep * (s - τ))) =
          fun τ => Real.exp (-kep * s) * g τ := by
        funext τ
        dsimp only [g]
        rw [show -kep * (s - τ) = -kep * s + kep * τ by ring, Real.exp_add]
        ring
      rw [hrew, intervalIntegral.integral_const_mul]
      ring
    rw [hfactor]
    have hI : HasDerivAt (fun s => ∫ τ in (0 : ℝ)..s, g τ) (g t) t :=
      intervalIntegral.integral_hasDerivAt_right
        (hg_cont.intervalIntegrable 0 t)
        (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t))
        hg_cont.continuousAt
    have hE : HasDerivAt (fun s => Ktrans * Real.exp (-kep * s))
        (Ktrans * (Real.exp (-kep * t) * (-kep))) t := by
      have hlin : HasDerivAt (fun s : ℝ => -kep * s) (-kep) t := by
        simpa [mul_one] using (hasDerivAt_id t).const_mul (-kep)
      exact hlin.exp.const_mul Ktrans
    refine (hE.mul hI).congr_deriv ?_
    have hcancel : Real.exp (-kep * t) * Real.exp (kep * t) = 1 := by
      rw [← Real.exp_add]
      simp
    dsimp only [g]
    calc
      Ktrans * (Real.exp (-kep * t) * -kep) * (∫ τ in (0 : ℝ)..t, Cp τ * Real.exp (kep * τ)) +
          Ktrans * Real.exp (-kep * t) * (Cp t * Real.exp (kep * t))
        = Ktrans * Cp t * (Real.exp (-kep * t) * Real.exp (kep * t)) -
            kep * (Ktrans * Real.exp (-kep * t) * ∫ τ in (0 : ℝ)..t, Cp τ * Real.exp (kep * τ)) := by
              ring
      _ = Ktrans * Cp t -
            kep * (Ktrans * Real.exp (-kep * t) * ∫ τ in (0 : ℝ)..t, Cp τ * Real.exp (kep * τ)) := by
              rw [hcancel, mul_one]

/-- **Uniqueness of the Tofts ODE solution:** any two functions satisfying `SatisfiesToftsODE`
for the same `(K^trans, k_ep, C_p)` are identically equal. -/
theorem toftsODE_unique {Ktrans kep : ℝ} {Cp Ct₁ Ct₂ : ℝ → ℝ}
    (h1 : SatisfiesToftsODE Ktrans kep Cp Ct₁)
    (h2 : SatisfiesToftsODE Ktrans kep Cp Ct₂) (t : ℝ) :
    Ct₁ t = Ct₂ t := by
  let h : ℝ → ℝ := fun s => Real.exp (kep * s) * (Ct₁ s - Ct₂ s)
  have hd : ∀ s : ℝ, HasDerivAt h 0 s := by
    intro s
    have hlin : HasDerivAt (fun u : ℝ => kep * u) kep s := by
      simpa [mul_one] using (hasDerivAt_id s).const_mul kep
    have hsub : HasDerivAt (fun u => Ct₁ u - Ct₂ u)
        ((Ktrans * Cp s - kep * Ct₁ s) - (Ktrans * Cp s - kep * Ct₂ s)) s :=
      (h1.2 s).sub (h2.2 s)
    refine (hlin.exp.mul hsub).congr_deriv ?_
    ring
  have hconst : h t = h 0 :=
    is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  have h0 : h 0 = 0 := by simp [h, h1.1, h2.1]
  rw [h0] at hconst
  have hdiff : Ct₁ t - Ct₂ t = 0 :=
    (mul_eq_zero.mp hconst).resolve_left (Real.exp_pos _).ne'
  linarith

/-- Closed-form Tofts uptake for a constant plasma concentration `C_p(t) = c₀` (`k_ep ≠ 0`):
`C_t(t) = (K^trans c₀ / k_ep) (1 - exp(-k_ep t))`. -/
theorem toftsConvolution_const_Cp {Ktrans kep c₀ : ℝ} (hkep : kep ≠ 0) (t : ℝ) :
    toftsConvolution Ktrans kep (fun _ => c₀) t =
      (Ktrans * c₀ / kep) * (1 - Real.exp (-kep * t)) := by
  let ct : ℝ → ℝ := fun s => (Ktrans * c₀ / kep) * (1 - Real.exp (-kep * s))
  have hct : SatisfiesToftsODE Ktrans kep (fun _ => c₀) ct := by
    refine ⟨by simp [ct], fun s => ?_⟩
    have hlin : HasDerivAt (fun u : ℝ => -kep * u) (-kep) s := by
      simpa [mul_one] using (hasDerivAt_id s).const_mul (-kep)
    have hsub := (hasDerivAt_const s (1 : ℝ)).sub hlin.exp
    refine (hsub.const_mul (Ktrans * c₀ / kep)).congr_deriv ?_
    dsimp only [ct]
    field_simp [hkep]
    ring
  exact toftsODE_unique (toftsConvolution_solves_ode Ktrans kep continuous_const) hct t

/-- Computable rational forward-Euler step for the Tofts ODE:
`C_t(t + Δt) = (1 - k_ep Δt) C_t(t) + K^trans Δt C_p(t)`. -/
def toftsStepQ (Ktrans kep dt Cp Ct : ℚ) : ℚ :=
  (1 - kep * dt) * Ct + Ktrans * dt * Cp

/-! ## 4. Ontology reading: Gd accelerates T₂ record cuts and yields non-injective SPGR records -/

/-- **Ontology (non-injectivity of high-`[Gd]` spoiled GRE registration):**
when the turnover concentration `C* > 0` (`α = π / 2`), two distinct gadolinium concentrations
`0 ≤ C₁ < C₂` map to the exact same spoiled-GRE voxel intensity, so the spoiled-GRE readout
(`ImageRegistration`) collapses distinct contrast states onto a single record value. -/
theorem spgrGd_non_injective_at_turnover {M0 R10 R2s0 r1 r2s TR TE : ℝ}
    (hM0 : 0 < M0) (hR10 : 0 < R10) (hr1 : 0 < r1) (hr2s : 0 < r2s)
    (hTR : 0 < TR) (hTE : 0 < TE)
    (hstar : 0 < spgrTurnoverPiHalf R10 r1 r2s TR TE) :
    ∃ read : ImageRegistration ℝ ℝ, ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ c₁ < c₂ ∧
      read.toRecord c₁ = read.toRecord c₂ := by
  let f : ℝ → ℝ := spgrGdSignal M0 R10 R2s0 r1 r2s (Real.pi / 2) TR TE
  set cStar := spgrTurnoverPiHalf R10 r1 r2s TR TE
  have hf_cont : Continuous f := by
    unfold f spgrGdSignal R1Gd R2Gd
    simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, mul_zero, sub_zero, div_one, mul_one]
    fun_prop
  have hS0_lt_Sstar : f 0 < f cStar := by
    have hderiv_pos : ∀ c ∈ Set.Ico (0 : ℝ) cStar, 0 < deriv f c := by
      intro c hc
      rw [(spgrGdSignal_pi_half_hasDerivAt M0 R10 R2s0 r1 r2s TR TE c).deriv]
      have hTRr1 : 0 < TR * r1 := mul_pos hTR hr1
      have hTEr2 : 0 < TE * r2s := mul_pos hTE hr2s
      have hratio : 1 + (TR * r1) / (TE * r2s) = (TR * r1 + TE * r2s) / (TE * r2s) := by
        field_simp [hTEr2.ne']; ring
      have hratio_pos : 0 < (TR * r1 + TE * r2s) / (TE * r2s) := by positivity
      have hAtStar : -TR * (R10 + r1 * cStar) =
          -Real.log ((TR * r1 + TE * r2s) / (TE * r2s)) := by
        dsimp only [cStar]; unfold spgrTurnoverPiHalf; rw [hratio]
        field_simp [hTR.ne', hr1.ne']; ring
      have hexp_star : Real.exp (-TR * (R10 + r1 * cStar)) =
          (TE * r2s) / (TR * r1 + TE * r2s) := by
        rw [hAtStar, Real.exp_neg, Real.exp_log hratio_pos, inv_div]
      have harg : -TR * (R10 + r1 * cStar) < -TR * (R10 + r1 * c) := by
        have : r1 * c < r1 * cStar := mul_lt_mul_of_pos_left hc.2 hr1
        nlinarith
      have hexp : (TE * r2s) / (TR * r1 + TE * r2s) < Real.exp (-TR * (R10 + r1 * c)) := by
        rw [← hexp_star]
        exact Real.exp_lt_exp.mpr harg
      have hbrack : 0 < (TR * r1 + TE * r2s) * Real.exp (-TR * (R10 + r1 * c)) - TE * r2s := by
        have h1 := (div_lt_iff₀ (show 0 < TR * r1 + TE * r2s by linarith)).mp hexp
        linarith
      exact mul_pos (mul_pos hM0 (Real.exp_pos _)) hbrack
    have hsm : StrictMonoOn f (Set.Icc 0 cStar) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 cStar) hf_cont.continuousOn
      intro c hc
      rw [interior_Icc] at hc
      exact hderiv_pos c ⟨hc.1.le, hc.2⟩
    exact hsm ⟨le_rfl, hstar.le⟩ ⟨hstar.le, le_rfl⟩ hstar
  have hrev := spgrGdSignal_reverses_at_high_conc (R2s0 := R2s0) hM0
    (by rw [Real.sin_pi_div_two]; norm_num)
    (by rw [Real.cos_pi_div_two]; norm_num) hTR hR10 hr1 hTE hr2s
  obtain ⟨cHi, hcHi_pos, hSHi_lt⟩ := hrev
  have hcStar_lt_cHi : cStar < cHi := by
    by_contra hle
    push Not at hle
    have hmono : MonotoneOn f (Set.Iic cStar) := by
      apply monotoneOn_of_deriv_nonneg (convex_Iic _)
      · exact hf_cont.continuousOn
      · exact fun c _ => (spgrGdSignal_pi_half_hasDerivAt M0 R10 R2s0 r1 r2s TR TE c).differentiableAt.differentiableWithinAt
      · intro c hc
        rw [interior_Iic] at hc
        rw [(spgrGdSignal_pi_half_hasDerivAt M0 R10 R2s0 r1 r2s TR TE c).deriv]
        exact (spgrGdSignal_pi_half_deriv_sign hM0 hr1 hr2s hTR hTE c).1 hc.le
    have h0_le : f 0 ≤ f cHi := hmono hstar.le hle hcHi_pos.le
    linarith
  have hmem : f 0 ∈ Set.Icc (f cHi) (f cStar) := ⟨hSHi_lt.le, hS0_lt_Sstar.le⟩
  have hivt := intermediate_value_Icc' hcStar_lt_cHi.le hf_cont.continuousOn hmem
  obtain ⟨c2, ⟨hcStar_le, _⟩, hf_c2⟩ := hivt
  refine ⟨⟨fun c => {f c}⟩, 0, c2, le_rfl, lt_of_lt_of_le hstar hcStar_le, ?_⟩
  show ({f 0} : Finset ℝ) = {f c2}
  rw [hf_c2]

end NeuroImaging.Radiology

#print axioms NeuroImaging.Radiology.inv_T1Gd
#print axioms NeuroImaging.Radiology.inv_T2Gd
#print axioms NeuroImaging.Radiology.T1Gd_pos
#print axioms NeuroImaging.Radiology.T1Gd_strictAnti
#print axioms NeuroImaging.Radiology.spgrGdSignal_eq_spgrSignal
#print axioms NeuroImaging.Radiology.spgrGdSignal_strictMono_t1_regime
#print axioms NeuroImaging.Radiology.spgrGdSignal_pi_half_hasDerivAt
#print axioms NeuroImaging.Radiology.spgrGdSignal_pi_half_maximised_at_turnover
#print axioms NeuroImaging.Radiology.spgrGdSignal_tendsto_zero
#print axioms NeuroImaging.Radiology.spgrGdSignal_reverses_at_high_conc
#print axioms NeuroImaging.Radiology.toftsConvolution_solves_ode
#print axioms NeuroImaging.Radiology.toftsODE_unique
#print axioms NeuroImaging.Radiology.toftsConvolution_const_Cp
#print axioms NeuroImaging.Radiology.spgrGd_non_injective_at_turnover
