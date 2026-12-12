import Unification.BlackHole
import Unification.KerrNewman

/-!
# LIGO black-hole masses against the horizon area and entropy formulas

Published gravitational-wave measurements enter as explicit rational intervals,
as hypotheses. Data are never asserted as theorems.

* B. P. Abbott et al. (LIGO Scientific Collaboration and Virgo Collaboration),
  *Observation of Gravitational Waves from a Binary Black Hole Merger*, Phys.
  Rev. Lett. **116**, 061102 (2016), doi `10.1103/PhysRevLett.116.061102`
  (Crossref: title, first author, volume and article number as quoted). The
  abstract reports source-frame masses `36 +5/−4 M⊙` and `29 ± 4 M⊙`, a final
  mass of `62 ± 4 M⊙`, and `3.0 ± 0.5 M⊙ c²` radiated. They enter here as the
  rational boxes, in solar masses, `m₁ ∈ [32, 41]`, `m₂ ∈ [25, 33]`,
  `M_f ∈ [58, 66]`, radiated energy in `[2.5, 3.5]`.
* B. P. Abbott et al. (LIGO Scientific Collaboration and Virgo Collaboration),
  *Properties of the Binary Black Hole Merger GW150914*, Phys. Rev. Lett.
  **116**, 241102 (2016), doi `10.1103/PhysRevLett.116.241102` (Crossref:
  title, first author, volume and article number as quoted). The abstract
  reports a remnant of `62 ± 4 M⊙` with spin `0.67 +0.05/−0.07`. The spin
  enters here as the rational interval `χ_f ∈ [0.60, 0.72]`. The progenitor
  spins enter only through the physical range `χ ∈ [0, 1]`.
* M. Isi, W. M. Farr, M. Giesler, M. A. Scheel et al., *Testing the Black-Hole
  Area Law with GW150914*, Phys. Rev. Lett. **127**, 011103 (2021), doi
  `10.1103/PhysRevLett.127.011103` (Crossref: title, authors, volume and
  article number as quoted). It reports an inference of the horizon-area
  increase from the GW150914 data. It is cited for context only. No number
  from it enters this file.
* A. G. Abac et al. (LIGO Scientific Collaboration, Virgo Collaboration and
  KAGRA Collaboration), *GW250114: Testing Hawking's Area Law and the Kerr
  Nature of Black Holes*, Phys. Rev. Lett. **135** (2025), doi
  `10.1103/kw5g-d732` (Crossref: title, first author and volume as quoted).
  The abstract reports `m₁ = 33.6 +1.2/−0.8 M⊙`, `m₂ = 32.2 +0.8/−1.3 M⊙` and
  spins `χ₁,₂ ≤ 0.26`. They enter here only as lower mass bounds and a spin
  bound. The abstract does not quote the final mass, so no area comparison
  for GW250114 is made.

The hubs `Unification.BlackHole` and `Unification.KerrNewman` use natural units
`G = c = ħ = k_B = 1` here. The Schwarzschild formulas give `A(M) = 16 π M²`
(`horizonArea_natural`), `S = A/4` (`bhEntropy_natural_eq_area_div_four`) and
bit capacity `S / ln 2` (`bhBits_natural`). At charge zero and spin length
`a = χ M`, the Kerr area is `8 π M² (1 + √(1 − χ²))` for `M > 0` and
`0 ≤ χ ≤ 1` (`kerrArea_closed_form`).

The quoted solar-mass values represent masses rescaled by a common factor.
At fixed dimensionless spins, multiplying all masses by the same positive factor
multiplies each area, entropy and bit capacity by its square, preserving the
comparisons. No conversion from solar to Planck masses is formalised here, so
these comparisons give no absolute physical entropies or bit counts.

**One BRIDGE.** `gw250114_initial_pos`: a mass at or above the measured GW250114
lower bound has positive area and entropy. The hub theorems `horizonArea_pos`
and `bhEntropy_pos` take positivity as their hypothesis, and the measured lower
bound discharges it. The hub uses only the sign of the mass, not the bound.

**CONDITIONAL.** The comparisons below take measurement bounds as
hypotheses, and no hub theorem consumes them. `horizonArea_natural`,
`bhEntropy_natural_eq_area_div_four`, `bhBits_natural` are unconditional
formulas and `KerrNewman.knArea` a definition. The boxes enter only in the
arithmetic after they are applied. In the GW150914 comparisons (1 and 2),
the two progenitor masses range over their full measured boxes. The remnant
mass needs only its measured lower endpoint `58 M⊙`. The upper endpoint
`mfHi` is kept as a datum for the reader.

1. `area_sum_lt_remnant_over_box`, `entropy_sum_lt_remnant_over_box`,
   `bits_sum_lt_remnant_over_box`: the remnant's Schwarzschild area, entropy
   and bit capacity each strictly exceed the sum of the two initial ones.
2. `kerr_area_sum_lt_remnant_over_box`, `kerr_entropy_sum_lt_remnant_over_box`,
   `kerr_bits_sum_lt_remnant_over_box`: the same with spins. The hub's Kerr
   area enters through `kerrArea_closed_form`, which is proved in this file
   from `KerrNewman.knArea`. Progenitor spins range over the physical `[0, 1]`,
   which is not a measured interval. The remnant spin ranges over the measured
   `[0.60, 0.72]`, and only the upper endpoint `0.72` does work in the
   inequality. The lower endpoint `0.60` is used only to know that the spin is
   nonnegative.
3. `gw250114_kerr_areas_near_schwarzschild` uses the GW250114 spin bound.
   For `M > 0` and `0 ≤ χ ≤ 0.26`, the Kerr area lies between 98% and 100%
   of the Schwarzschild area at the same mass. The proof uses
   `kerrArea_spin_floor` and `kerrArea_le_schwarzschild`.

**ILLUSTRATION.** `mass_decreases_at_center` and
`kerr_area_fails_beyond_measured_spin` evaluate constants. The second places
the remnant spin at `0.77`, above the upper endpoint `0.72` of the measured
interval, at the least favourable mass corner, and finds the Kerr area
inequality false there. It shows that the upper spin bound does work in (2).
It says nothing about the lower endpoint, and it is not a statement about the
source.

**What this anchor does not show.** The library proves area formulas and their
consequences. It does not prove Hawking's area theorem, and nothing here
derives the remnant's mass or spin from the dynamics. The statements above say
that the measured values satisfy an inequality through the proved formulas.
They are not a test of any ontology, and they fix no number that standard
physics leaves free.
-/

namespace Unification.Anchors.AreaTheoremGW150914

open Unification.BlackHole

/-- GW150914 primary mass, lower endpoint (solar masses). -/
def m1Lo : ℚ := 32

/-- GW150914 primary mass, upper endpoint. -/
def m1Hi : ℚ := 41

/-- GW150914 secondary mass, lower endpoint. -/
def m2Lo : ℚ := 25

/-- GW150914 secondary mass, upper endpoint. -/
def m2Hi : ℚ := 33

/-- GW150914 final mass, lower endpoint. -/
def mfLo : ℚ := 58

/-- GW150914 final mass, upper endpoint. -/
def mfHi : ℚ := 66

/-- GW150914 radiated energy, lower endpoint (solar masses times `c²`). -/
def radLo : ℚ := 2.5

/-- GW150914 radiated energy, upper endpoint. -/
def radHi : ℚ := 3.5

/-- CONDITIONAL. For progenitor masses in the measured GW150914 boxes and any
remnant mass at or above the measured `58 M⊙`, the remnant's
Schwarzschild horizon area strictly exceeds the sum of the initial areas. Hub
theorem: `horizonArea_natural`, an unconditional formula that consumes no
datum. The boxes enter only in the arithmetic after it. -/
theorem area_sum_lt_remnant_over_box {m1 m2 mf : ℝ}
    (h1lo : (m1Lo : ℝ) ≤ m1) (h1hi : m1 ≤ (m1Hi : ℝ))
    (h2lo : (m2Lo : ℝ) ≤ m2) (h2hi : m2 ≤ (m2Hi : ℝ))
    (hflo : (mfLo : ℝ) ≤ mf) :
    horizonArea naturalUnits m1 + horizonArea naturalUnits m2 <
      horizonArea naturalUnits mf := by
  rw [horizonArea_natural, horizonArea_natural, horizonArea_natural]
  have hpi := Real.pi_pos
  norm_num [m1Lo, m1Hi, m2Lo, m2Hi, mfLo] at h1lo h1hi h2lo h2hi hflo
  -- Worst corner: m1² + m2² ≤ 41² + 33² = 2770 < 3364 = 58² ≤ mf².
  have h1sq : m1 ^ 2 ≤ 1681 := by nlinarith
  have h2sq : m2 ^ 2 ≤ 1089 := by nlinarith
  have hfsq : (3364 : ℝ) ≤ mf ^ 2 := by nlinarith
  have hgap : 0 < mf ^ 2 - (m1 ^ 2 + m2 ^ 2) := by linarith
  nlinarith [mul_pos hpi hgap]

/-- ILLUSTRATION. At the central measured values the total mass strictly
decreases, and the mass gap lies inside the measured radiated-energy interval
`3.0 ± 0.5 M⊙ c²`. No hub theorem is applied. -/
theorem mass_decreases_at_center :
    (62 : ℝ) < 36 + 29 ∧
      (radLo : ℝ) ≤ 36 + 29 - 62 ∧ (36 + 29 - 62 : ℝ) ≤ (radHi : ℝ) := by
  norm_num [radLo, radHi]

/-- CONDITIONAL. For progenitor masses in the measured boxes and any remnant mass at
or above the measured `58 M⊙`, the Bekenstein–Hawking
entropy (`S = A/4`, natural units) of the remnant strictly exceeds the sum of
the initial entropies. Hub theorem: `bhEntropy_natural_eq_area_div_four`, an
unconditional identity that consumes no datum, and the CONDITIONAL theorem
`area_sum_lt_remnant_over_box` of this file. -/
theorem entropy_sum_lt_remnant_over_box {m1 m2 mf : ℝ}
    (h1lo : (m1Lo : ℝ) ≤ m1) (h1hi : m1 ≤ (m1Hi : ℝ))
    (h2lo : (m2Lo : ℝ) ≤ m2) (h2hi : m2 ≤ (m2Hi : ℝ))
    (hflo : (mfLo : ℝ) ≤ mf) :
    bhEntropy naturalUnits m1 + bhEntropy naturalUnits m2 <
      bhEntropy naturalUnits mf := by
  have h := area_sum_lt_remnant_over_box h1lo h1hi h2lo h2hi hflo
  rw [bhEntropy_natural_eq_area_div_four, bhEntropy_natural_eq_area_div_four,
    bhEntropy_natural_eq_area_div_four]
  linarith

/-- CONDITIONAL. For progenitor masses in the measured boxes and any remnant mass at
or above the measured `58 M⊙`, the horizon bit capacity
(`N = S / ln 2`, natural units) of the remnant strictly exceeds the sum of the
initial capacities. Hub theorem: `bhBits_natural`, an unconditional identity
that consumes no datum, and the CONDITIONAL theorem
`area_sum_lt_remnant_over_box` of this file. -/
theorem bits_sum_lt_remnant_over_box {m1 m2 mf : ℝ}
    (h1lo : (m1Lo : ℝ) ≤ m1) (h1hi : m1 ≤ (m1Hi : ℝ))
    (h2lo : (m2Lo : ℝ) ≤ m2) (h2hi : m2 ≤ (m2Hi : ℝ))
    (hflo : (mfLo : ℝ) ≤ mf) :
    bhBits naturalUnits m1 + bhBits naturalUnits m2 < bhBits naturalUnits mf := by
  have h := area_sum_lt_remnant_over_box h1lo h1hi h2lo h2hi hflo
  rw [horizonArea_natural, horizonArea_natural, horizonArea_natural] at h
  rw [bhBits_natural, bhBits_natural, bhBits_natural]
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [← add_div]
  exact div_lt_div_of_pos_right (by linarith) hlog

/-- BRIDGE. Any mass at or above the lower end of the measured GW250114 boxes
has positive horizon area and positive Bekenstein–Hawking entropy. Hub
theorems: `horizonArea_pos`, `bhEntropy_pos`. Each takes positivity as its
hypothesis, and the measured lower bound discharges it. -/
theorem gw250114_initial_pos {m : ℝ} (hlo : (30.9 : ℝ) ≤ m) :
    0 < horizonArea naturalUnits m ∧ 0 < bhEntropy naturalUnits m := by
  constructor
  · exact horizonArea_pos naturalUnits (by linarith)
  · exact bhEntropy_pos naturalUnits (by linarith)

/-! ### Kerr upgrade: the measured spins enter, and the area inequality survives -/

/-- GW150914 final (remnant) spin, lower endpoint: `0.67 − 0.07`. -/
def chiFLo : ℚ := 0.6

/-- GW150914 final (remnant) spin, upper endpoint: `0.67 + 0.05`. -/
def chiFHi : ℚ := 0.72

/-- GW250114 progenitor spin magnitudes, upper endpoint: `χ₁,₂ ≤ 0.26`. -/
def gw250114ChiHi : ℚ := 0.26

/-- Kerr horizon area in natural units, given by `Unification.KerrNewman.knArea`
at charge zero and spin length `a = χ M`. The comparisons use a common mass
scale and keep the dimensionless spin `χ` fixed under rescaling. -/
noncomputable def kerrArea (M χ : ℝ) : ℝ :=
  Unification.KerrNewman.knArea naturalUnits M (χ * M) 0

/-- Closed form `A(M, χ) = 8 π M² (1 + √(1 − χ²))` for `0 < M`, `0 ≤ χ ≤ 1`
(`G = c = 1`; at `χ = 0` this is the Schwarzschild `16 π M²`). -/
theorem kerrArea_closed_form {M χ : ℝ} (hM : 0 < M) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) :
    kerrArea M χ = 8 * Real.pi * M ^ 2 * (1 + Real.sqrt (1 - χ ^ 2)) := by
  have hχsq : 0 ≤ 1 - χ ^ 2 := by nlinarith
  unfold kerrArea Unification.KerrNewman.knArea Unification.KerrNewman.outerHorizon
    Unification.KerrNewman.knDisc Unification.KerrNewman.gravRadius
  simp only [naturalUnits]
  have hgr : (1 : ℝ) * M / 1 ^ 2 = M := by ring
  rw [hgr]
  have hdisc : M ^ 2 - (χ * M) ^ 2 - 0 ^ 2 = M ^ 2 * (1 - χ ^ 2) := by ring
  rw [hdisc, Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM.le]
  have hs := Real.sq_sqrt hχsq
  set s := Real.sqrt (1 - χ ^ 2)
  linear_combination (4 * Real.pi * M ^ 2) * hs

/-- For `M > 0` and `0 ≤ χ ≤ 1`, the Kerr area is at most the Schwarzschild
area of the same mass. -/
theorem kerrArea_le_schwarzschild {M χ : ℝ} (hM : 0 < M) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) :
    kerrArea M χ ≤ horizonArea naturalUnits M := by
  rw [kerrArea_closed_form hM hχ0 hχ1, horizonArea_natural]
  have hs : Real.sqrt (1 - χ ^ 2) ≤ 1 := by
    have h := Real.sqrt_le_sqrt (show 1 - χ ^ 2 ≤ 1 by nlinarith)
    rwa [Real.sqrt_one] at h
  nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg M)) (sub_nonneg.mpr hs)]

/-- For `M > 0` and `0 ≤ χ ≤ c ≤ 1`, the Kerr area is at least
`8 π M² (1 + √(1 − c²))`. -/
theorem kerrArea_spin_floor {M χ c : ℝ} (hM : 0 < M) (hχ0 : 0 ≤ χ) (hχc : χ ≤ c)
    (hc1 : c ≤ 1) :
    8 * Real.pi * M ^ 2 * (1 + Real.sqrt (1 - c ^ 2)) ≤ kerrArea M χ := by
  rw [kerrArea_closed_form hM hχ0 (hχc.trans hc1)]
  have hs : Real.sqrt (1 - c ^ 2) ≤ Real.sqrt (1 - χ ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith)
  nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg M)) (sub_nonneg.mpr hs)]

/-- CONDITIONAL. For progenitor masses in the GW150914 boxes, any remnant mass at
or above the measured `58 M⊙`, every physical
progenitor spin pair in `[0, 1]`, and every remnant spin in the measured
`χ_f ∈ [0.60, 0.72]`, the remnant's Kerr horizon area strictly exceeds the sum
of the progenitors' Kerr areas. Hub definition: `KerrNewman.knArea`, which
consumes no datum. It enters through `kerrArea_closed_form`,
`kerrArea_le_schwarzschild` and `kerrArea_spin_floor`, which are lemmas of this
file. Only the upper endpoint `0.72` of the remnant spin interval does work;
the lower endpoint `0.60` is used only for nonnegativity. -/
theorem kerr_area_sum_lt_remnant_over_box {m1 m2 mf χ1 χ2 χf : ℝ}
    (h1lo : (m1Lo : ℝ) ≤ m1) (h1hi : m1 ≤ (m1Hi : ℝ))
    (h2lo : (m2Lo : ℝ) ≤ m2) (h2hi : m2 ≤ (m2Hi : ℝ))
    (hflo : (mfLo : ℝ) ≤ mf)
    (hχ10 : 0 ≤ χ1) (hχ11 : χ1 ≤ 1) (hχ20 : 0 ≤ χ2) (hχ21 : χ2 ≤ 1)
    (hχflo : (chiFLo : ℝ) ≤ χf) (hχfhi : χf ≤ (chiFHi : ℝ)) :
    kerrArea m1 χ1 + kerrArea m2 χ2 < kerrArea mf χf := by
  have hπ := Real.pi_pos
  norm_num [m1Lo, m1Hi, m2Lo, m2Hi, mfLo] at h1lo h1hi h2lo h2hi hflo
  norm_num [chiFLo, chiFHi] at hχflo hχfhi
  have hm1 : (0 : ℝ) < m1 := by linarith
  have hm2 : (0 : ℝ) < m2 := by linarith
  have hmf : (0 : ℝ) < mf := by linarith
  have hχf0 : (0 : ℝ) ≤ χf := by linarith
  -- The lower endpoint 0.60 of the measured spin interval is used only here,
  -- for nonnegativity. The inequality below turns on the upper endpoint 0.72.
  -- Progenitors: bounded by their Schwarzschild areas at the heavy corner.
  have hA1 : kerrArea m1 χ1 ≤ 16 * Real.pi * m1 ^ 2 := by
    have h := kerrArea_le_schwarzschild hm1 hχ10 hχ11
    rwa [horizonArea_natural] at h
  have hA2 : kerrArea m2 χ2 ≤ 16 * Real.pi * m2 ^ 2 := by
    have h := kerrArea_le_schwarzschild hm2 hχ20 hχ21
    rwa [horizonArea_natural] at h
  have hm1sq : m1 ^ 2 ≤ 1681 := by nlinarith
  have hm2sq : m2 ^ 2 ≤ 1089 := by nlinarith
  have hlhs : kerrArea m1 χ1 + kerrArea m2 χ2 ≤ 16 * Real.pi * 2770 := by
    nlinarith [mul_nonneg hπ.le (sub_nonneg.mpr hm1sq),
      mul_nonneg hπ.le (sub_nonneg.mpr hm2sq)]
  -- Remnant: floored by the lightest mass at the largest measured spin.
  have hfl : 8 * Real.pi * mf ^ 2 * (1 + Real.sqrt (1 - (0.72 : ℝ) ^ 2)) ≤
      kerrArea mf χf :=
    kerrArea_spin_floor hmf hχf0 (show χf ≤ (0.72 : ℝ) by linarith) (by norm_num)
  have hs : (0.6939 : ℝ) ≤ Real.sqrt (1 - (0.72 : ℝ) ^ 2) := by
    rw [show (1 : ℝ) - (0.72 : ℝ) ^ 2 = 0.4816 by norm_num,
      show (0.6939 : ℝ) = Real.sqrt (0.6939 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hmfsq : (3364 : ℝ) ≤ mf ^ 2 := by nlinarith
  -- 8 · 3364 · 1.6939 = 45586.2… > 45584 = 16 · 2849
  have hstep : (45584 : ℝ) ≤ 8 * mf ^ 2 * (1 + Real.sqrt (1 - (0.72 : ℝ) ^ 2)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hmfsq)
      (by positivity : (0 : ℝ) ≤ 1 + Real.sqrt (1 - (0.72 : ℝ) ^ 2)), hs, hmfsq]
  have hrhs : 16 * Real.pi * 2849 ≤ kerrArea mf χf := by
    nlinarith [hfl, mul_le_mul_of_nonneg_left hstep Real.pi_pos.le]
  linarith

/-- ILLUSTRATION. At remnant spin `0.77`, above the upper endpoint `0.72` of
the measured interval `[0.60, 0.72]`, the least favourable mass corner of the
same boxes (lightest remnant, heaviest progenitors at zero spin) does not
satisfy the Kerr area inequality. So the upper spin bound does work in
`kerr_area_sum_lt_remnant_over_box`. The lower endpoint is not tested here: that
theorem uses it only for nonnegativity, which `0.77` also satisfies. No measured
value is a hypothesis here. -/
theorem kerr_area_fails_beyond_measured_spin :
    kerrArea ((mfLo : ℝ)) 0.77 < kerrArea ((m1Hi : ℝ)) 0 + kerrArea ((m2Hi : ℝ)) 0 := by
  have hπ := Real.pi_pos
  rw [kerrArea_closed_form (by norm_num [mfLo]) (by norm_num) (by norm_num),
    kerrArea_closed_form (by norm_num [m1Hi]) le_rfl (by norm_num),
    kerrArea_closed_form (by norm_num [m2Hi]) le_rfl (by norm_num)]
  have h0 : Real.sqrt (1 - (0 : ℝ) ^ 2) = 1 := by
    rw [show (1 : ℝ) - (0 : ℝ) ^ 2 = 1 by norm_num, Real.sqrt_one]
  have hup : Real.sqrt (1 - (0.77 : ℝ) ^ 2) ≤ 0.6381 := by
    rw [show (1 : ℝ) - (0.77 : ℝ) ^ 2 = 0.4071 by norm_num,
      show (0.6381 : ℝ) = Real.sqrt (0.6381 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  rw [h0]
  have e1 : ((mfLo : ℚ) : ℝ) = 58 := by norm_num [mfLo]
  have e2 : ((m1Hi : ℚ) : ℝ) = 41 := by norm_num [m1Hi]
  have e3 : ((m2Hi : ℚ) : ℝ) = 33 := by norm_num [m2Hi]
  rw [e1, e2, e3]
  -- 8 · 58² · (1 + 0.6381) = 44084.5… < 44320 = 16 · (41² + 33²)
  nlinarith [mul_nonneg hπ.le (sub_nonneg.mpr hup),
    Real.sqrt_nonneg (1 - (0.77 : ℝ) ^ 2)]

/-- CONDITIONAL. For `m > 0` and `0 ≤ χ ≤ 0.26`, the Kerr area lies between
98% and 100% of the Schwarzschild area at mass `m`. The GW250114 upper spin
bound enters through `kerrArea_spin_floor`. The upper area bound follows from
`kerrArea_le_schwarzschild`. -/
theorem gw250114_kerr_areas_near_schwarzschild {m χ : ℝ} (hm : 0 < m)
    (hχ0 : 0 ≤ χ) (hχ : χ ≤ (gw250114ChiHi : ℝ)) :
    0.98 * horizonArea naturalUnits m ≤ kerrArea m χ ∧
      kerrArea m χ ≤ horizonArea naturalUnits m := by
  have hχ' : χ ≤ (0.26 : ℝ) := by
    norm_num [gw250114ChiHi] at hχ
    linarith
  constructor
  · have hfloor := kerrArea_spin_floor hm hχ0 hχ' (by norm_num)
    rw [horizonArea_natural]
    have hs : (0.9656 : ℝ) ≤ Real.sqrt (1 - (0.26 : ℝ) ^ 2) := by
      rw [show (1 : ℝ) - (0.26 : ℝ) ^ 2 = 0.9324 by norm_num,
        show (0.9656 : ℝ) = Real.sqrt (0.9656 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith [hfloor, mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg m))
      (sub_nonneg.mpr hs), mul_nonneg Real.pi_pos.le (sq_nonneg m)]
  · exact kerrArea_le_schwarzschild hm hχ0 (by linarith)

/-- CONDITIONAL. Assume the GW150914 progenitor mass boxes, remnant mass
at least `58 M⊙`, both progenitor spins in `[0, 1]` and remnant spin in
`[0.60, 0.72]`. The remnant's Kerr entropy strictly exceeds the sum of the
progenitors' entropies. This follows from `kerr_area_sum_lt_remnant_over_box`
and the definition `knEntropy = η A k_B`. -/
theorem kerr_entropy_sum_lt_remnant_over_box {m1 m2 mf χ1 χ2 χf : ℝ}
    (h1lo : (m1Lo : ℝ) ≤ m1) (h1hi : m1 ≤ (m1Hi : ℝ))
    (h2lo : (m2Lo : ℝ) ≤ m2) (h2hi : m2 ≤ (m2Hi : ℝ))
    (hflo : (mfLo : ℝ) ≤ mf)
    (hχ10 : 0 ≤ χ1) (hχ11 : χ1 ≤ 1) (hχ20 : 0 ≤ χ2) (hχ21 : χ2 ≤ 1)
    (hχflo : (chiFLo : ℝ) ≤ χf) (hχfhi : χf ≤ (chiFHi : ℝ)) :
    Unification.KerrNewman.knEntropy naturalUnits m1 (χ1 * m1) 0 +
        Unification.KerrNewman.knEntropy naturalUnits m2 (χ2 * m2) 0 <
      Unification.KerrNewman.knEntropy naturalUnits mf (χf * mf) 0 := by
  have h := kerr_area_sum_lt_remnant_over_box h1lo h1hi h2lo h2hi hflo
    hχ10 hχ11 hχ20 hχ21 hχflo hχfhi
  unfold kerrArea at h
  unfold Unification.KerrNewman.knEntropy
  have hη := Unification.BlackHole.jacobsonEta_pos naturalUnits
  have hkB : (0 : ℝ) < naturalUnits.kB := naturalUnits.hkB
  nlinarith [mul_pos (mul_pos hη hkB) (sub_pos.mpr h)]

/-- CONDITIONAL. Kerr bit capacity over the measured mass boxes: the remnant can
hold strictly more bits than its parents combined. Progenitor spins range over
all of the physical `[0, 1]`, which is not a measured interval; the remnant
spin ranges over the measured box. Hub definition: `knBits`. The theorem it
builds on is the CONDITIONAL `kerr_entropy_sum_lt_remnant_over_box` of this
file. -/
theorem kerr_bits_sum_lt_remnant_over_box {m1 m2 mf χ1 χ2 χf : ℝ}
    (h1lo : (m1Lo : ℝ) ≤ m1) (h1hi : m1 ≤ (m1Hi : ℝ))
    (h2lo : (m2Lo : ℝ) ≤ m2) (h2hi : m2 ≤ (m2Hi : ℝ))
    (hflo : (mfLo : ℝ) ≤ mf)
    (hχ10 : 0 ≤ χ1) (hχ11 : χ1 ≤ 1) (hχ20 : 0 ≤ χ2) (hχ21 : χ2 ≤ 1)
    (hχflo : (chiFLo : ℝ) ≤ χf) (hχfhi : χf ≤ (chiFHi : ℝ)) :
    Unification.KerrNewman.knBits naturalUnits m1 (χ1 * m1) 0 +
        Unification.KerrNewman.knBits naturalUnits m2 (χ2 * m2) 0 <
      Unification.KerrNewman.knBits naturalUnits mf (χf * mf) 0 := by
  have h := kerr_entropy_sum_lt_remnant_over_box h1lo h1hi h2lo h2hi hflo
    hχ10 hχ11 hχ20 hχ21 hχflo hχfhi
  unfold Unification.KerrNewman.knBits
  have hden : (0 : ℝ) < naturalUnits.kB * Real.log 2 :=
    mul_pos naturalUnits.hkB (Real.log_pos one_lt_two)
  rw [← add_div]
  exact div_lt_div_of_pos_right h hden

end Unification.Anchors.AreaTheoremGW150914

#print axioms Unification.Anchors.AreaTheoremGW150914.area_sum_lt_remnant_over_box
#print axioms Unification.Anchors.AreaTheoremGW150914.mass_decreases_at_center
#print axioms Unification.Anchors.AreaTheoremGW150914.entropy_sum_lt_remnant_over_box
#print axioms Unification.Anchors.AreaTheoremGW150914.bits_sum_lt_remnant_over_box
#print axioms Unification.Anchors.AreaTheoremGW150914.gw250114_initial_pos
#print axioms Unification.Anchors.AreaTheoremGW150914.kerrArea_closed_form
#print axioms Unification.Anchors.AreaTheoremGW150914.kerrArea_le_schwarzschild
#print axioms Unification.Anchors.AreaTheoremGW150914.kerrArea_spin_floor
#print axioms Unification.Anchors.AreaTheoremGW150914.kerr_area_sum_lt_remnant_over_box
#print axioms Unification.Anchors.AreaTheoremGW150914.kerr_area_fails_beyond_measured_spin
#print axioms Unification.Anchors.AreaTheoremGW150914.gw250114_kerr_areas_near_schwarzschild
#print axioms Unification.Anchors.AreaTheoremGW150914.kerr_entropy_sum_lt_remnant_over_box
#print axioms Unification.Anchors.AreaTheoremGW150914.kerr_bits_sum_lt_remnant_over_box
