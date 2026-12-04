import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Unification.BlackHole
import Unification.Jacobson
import Unification.Landauer
import Unification.Registration
import Unification.Metatime
import Unification.Turbulence
import Unification.Hinge

/-!
# Cosmological Horizons, Gibbons–Hawking Landauer Saturation, Emergent Λ, and a Holographic Reynolds Cap

This module formalizes the cosmological dual of `Unification.BlackHole` and the homogeneous
FLRW counterpart of `Unification.Jacobson`:

- **Part C1 (De Sitter static patch as an outward registration boundary and silent exit):**
  For positive cosmological constant `Λ > 0` (units `[length⁻²]`), we define the de Sitter
  horizon radius `r_H = √(3 / Λ)`, Hubble rate `H_dS = c √(Λ / 3) = c / r_H`, horizon area
  `A_dS = 4 π r_H² = 12 π / Λ`, and static-patch gravitational redshift factor
  `f_dS(r) = √(1 - (r / r_H)²)` (de Sitter 1917). Dual to Schwarzschild (`f` strictly
  increasing outward from `r_s`), `f_dS` equals `1` at the central observer `r = 0`, is
  continuous and **strictly decreasing** outward on `[0, r_H]`, and tends to `0` as
  `r → r_H⁻`. Any family of static-patch registrars `DeSitterStaticRegistrar` with uniform
  proper-rate bound `B` accumulates vanishing registration work and eventually zero completed
  writes over `[t₀, t₁]` as `r → r_H⁻` (`deSitter_registration_stops_at_horizon`). Meanwhile,
  the outgoing static tortoise integral `∫₀ʳ (1 - (u / r_H)²)⁻¹ du` diverges to `+∞` as
  `r → r_H⁻`, whereas a flat-slicing comoving trajectory `r(t) = r₀ exp(H t)` crosses `r_H`
  in finite positive proper time `t_exit = ln(r_H / r₀) / H`, yielding
  `deSitter_horizon_is_silent_change` via `Unification.Metatime`.

- **Part C2 (Gibbons–Hawking thermodynamics, Smarr factor 1, and Landauer saturation):**
  With `T_GH = ħ H_dS / (2 π k_B) = ħ c / (2 π k_B r_H)` and `S_dS = η A_dS k_B`
  (Gibbons & Hawking 1977), the enclosed Misner–Sharp horizon energy `E_dS = c⁴ r_H / (2 G)`
  satisfies the de Sitter Smarr formula `E_dS = T_GH S_dS` with exact factor `1` (contrasting
  with Schwarzschild's `M c² = 2 T_H S_BH`). Along pure de Sitter vacua with varying `Λ`,
  Euler's degree-`1/2` scaling `E_dS ∝ √S` gives `dE_dS / dS = T_GH / 2` because vacuum
  pressure variations absorb `-V dP_Λ = T_GH dS / 2`; holding `Λ` fixed via the
  Schwarzschild–de Sitter Killing mass-deficit heat `Q_GH(Λ, r) = (c⁴ / (2 G))((Λ/3) r³ - r)`
  (Gibbons & Hawking 1977, Eq. 2.11) or including Padmanabhan's `-P_Λ dV` work term
  (Padmanabhan 2002) restores the exact First Law `dQ_GH / dS = T_GH` (`deSitter_first_law_hasDerivAt`,
  `padmanabhan_deSitter_first_law`) and exact Landauer saturation `dQ_GH / dN = k_B T_GH ln 2`
  with zero entropy slack (`deSitter_evaporation_at_landauer_bound`), plus the factor-`1`
  record capacity cap `deSitter_capacity_cap`.

- **Part C3 (Two-way equivalence between apparent-horizon registration heat and Friedmann
  dynamics, with emergent `Λ`):**
  For a spatially flat FLRW history `U : FLRWHistory pc` with apparent horizon `r_A = c / H`
  and Cai–Kim temperature `T_A = ħ H / (2 π k_B)` (Cai & Kim 2005; Padmanabhan 2010), the
  Bekenstein–Hawking bit count `N_A(t) = η A_A(t) / ln 2` has exact derivative
  `dN_A / dt = -2 π c⁵ H' / (G ħ H³ ln 2)`, so any `Registration.Registrar` at `k_B T_A` has
  Landauer heat rate `minHeat(dN_A / dt) = -c⁵ H' / (G H²)`. Equating outward Misner–Sharp
  matter-energy flux `apparentHeatFlux` to `minHeat(dN_A / dt)` holds **if and only if** the
  dynamical Friedmann–Raychaudhuri equation `H' = -4 π G (ρ + p / c²)` holds
  (`apparent_registration_iff_friedmann_raychaudhuri`). Adding relativistic fluid continuity
  `ρ' + 3 H (ρ + p / c²) = 0` (Friedmann 1922) makes `H² - (8 π G / 3) ρ` have vanishing
  derivative everywhere, yielding a **unique emergent integration constant `Λ ∈ ℝ`** such
  that `H² = (8 π G / 3) ρ + Λ c² / 3` (`friedmann_first_equation_of_registration_and_continuity`),
  parallel to Jacobson's emergent `Λ` from `∇ᵃ G_{ab} = 0`, and recovering exact de Sitter
  expansion in vacuum (`vacuum_flrw_recovers_deSitter`).

- **Part C4 (Holographic Reynolds bound on turbulent wholes from the K41 cell count):**
  Combining Hinge Hypothesis `Hinge.H1` (Kolmogorov `Re^(9/4)` cell lower bound plus active
  3D Navier–Stokes triad content) with Bousso's de Sitter entropy bound `|R| ≤ N_dS(Λ)`
  (Bousso 1999) caps the Reynolds number of any `CosmicBoundedWhole` by
  `Re ≤ N_dS(Λ)^(4/9) = (3 π c³ / (G ħ Λ ln 2))^(4/9)` (`cosmic_turbulence_reynolds_cap`),
  which is strictly decreasing in `Λ` (`maxCosmicRe_strictAnti_lambda`).

## Epistemic status
Every physical hypothesis enters as an explicit structure field citing its literature source
(de Sitter 1917; Friedmann 1922; Gibbons & Hawking 1977; Bousso 1999; Padmanabhan 2002, 2010;
Cai & Kim 2005). Mathematical theorems about real functions, derivatives, integrals, and
finite records are distinguished from cosmic holographic interpretations.
-/

namespace Unification.Cosmology

open Filter Set Topology MeasureTheory
open scoped Topology

/-! ### Part C1: De Sitter Static Patch, Outward Redshift, and Silent Horizon Exit -/

/-- De Sitter cosmological horizon radius `r_H(Λ) = √(3 / Λ)` for `Λ > 0` in `[length⁻²]`
    units (de Sitter 1917, Mon. Not. R. Astron. Soc. 78:3). -/
noncomputable def deSitterRadius (Λ : ℝ) : ℝ :=
  Real.sqrt (3 / Λ)

/-- De Sitter Hubble expansion rate `H_dS(Λ) = c √(Λ / 3)` (de Sitter 1917). -/
noncomputable def deSitterHubble (pc : BlackHole.PhysicalConstants) (Λ : ℝ) : ℝ :=
  pc.c * Real.sqrt (Λ / 3)

/-- Area `A_dS(Λ) = 4 π r_H(Λ)²` of the de Sitter cosmological horizon. -/
noncomputable def deSitterArea (Λ : ℝ) : ℝ :=
  4 * Real.pi * (deSitterRadius Λ) ^ 2

theorem deSitterRadius_pos {Λ : ℝ} (hΛ : 0 < Λ) :
    0 < deSitterRadius Λ :=
  Real.sqrt_pos.mpr (div_pos (by norm_num) hΛ)

theorem deSitterRadius_sq {Λ : ℝ} (hΛ : 0 < Λ) :
    (deSitterRadius Λ) ^ 2 = 3 / Λ :=
  Real.sq_sqrt (div_nonneg (by norm_num) hΛ.le)

theorem deSitterHubble_pos (pc : BlackHole.PhysicalConstants) {Λ : ℝ} (hΛ : 0 < Λ) :
    0 < deSitterHubble pc Λ :=
  mul_pos pc.hc (Real.sqrt_pos.mpr (div_pos hΛ (by norm_num)))

theorem deSitterHubble_sq (pc : BlackHole.PhysicalConstants) {Λ : ℝ} (hΛ : 0 < Λ) :
    (deSitterHubble pc Λ) ^ 2 = pc.c ^ 2 * Λ / 3 := by
  unfold deSitterHubble
  rw [mul_pow, Real.sq_sqrt (div_nonneg hΛ.le (by norm_num))]
  ring

/-- (C1) Exact reciprocity `r_H(Λ) = c / H_dS(Λ)` between the de Sitter horizon radius and
    the de Sitter Hubble rate. -/
theorem deSitterRadius_eq_c_div_hubble (pc : BlackHole.PhysicalConstants) {Λ : ℝ} (hΛ : 0 < Λ) :
    deSitterRadius Λ = pc.c / deSitterHubble pc Λ := by
  have hH : deSitterHubble pc Λ ≠ 0 := (deSitterHubble_pos pc hΛ).ne'
  rw [eq_div_iff hH]
  unfold deSitterRadius deSitterHubble
  have hmul : Real.sqrt (3 / Λ) * Real.sqrt (Λ / 3) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg (by norm_num) hΛ.le)]
    have h1 : (3 / Λ) * (Λ / 3) = 1 := by
      field_simp [hΛ.ne']
    rw [h1, Real.sqrt_one]
  calc
    Real.sqrt (3 / Λ) * (pc.c * Real.sqrt (Λ / 3))
        = pc.c * (Real.sqrt (3 / Λ) * Real.sqrt (Λ / 3)) := by ring
    _ = pc.c := by rw [hmul, mul_one]

theorem deSitterArea_pos {Λ : ℝ} (hΛ : 0 < Λ) :
    0 < deSitterArea Λ := by
  unfold deSitterArea
  have hr := deSitterRadius_pos hΛ
  have hpi := Real.pi_pos
  positivity

/-- (C1) Explicit area formula `A_dS(Λ) = 12 π / Λ` for `Λ > 0`. -/
theorem deSitterArea_eq {Λ : ℝ} (hΛ : 0 < Λ) :
    deSitterArea Λ = 12 * Real.pi / Λ := by
  unfold deSitterArea
  rw [deSitterRadius_sq hΛ]
  ring

/-- Static-patch gravitational redshift factor `f_dS(r) = √(1 - (r / r_H)²)` for a static
    observer at radial coordinate `r` relative to the central geodesic observer at `r = 0`
    in the de Sitter static chart (de Sitter 1917). -/
noncomputable def deSitterRedshift (rH r : ℝ) : ℝ :=
  Real.sqrt (1 - (r / rH) ^ 2)

theorem one_sub_div_sq_eq {rH r : ℝ} (hrH : rH ≠ 0) :
    1 - (r / rH) ^ 2 = (rH - r) * (rH + r) / rH ^ 2 := by
  field_simp [hrH]
  ring

theorem one_sub_div_sq_pos {rH r : ℝ} (hr_gt : -rH < r) (hr_lt : r < rH) :
    0 < 1 - (r / rH) ^ 2 := by
  have hrH : 0 < rH := by linarith
  have h1 : 0 < rH - r := by linarith
  have h2 : 0 < rH + r := by linarith
  rw [one_sub_div_sq_eq hrH.ne']
  positivity

theorem one_sub_div_sq_nonneg {rH r : ℝ} (hrH : 0 < rH) (hr_ge : -rH ≤ r) (hr_le : r ≤ rH) :
    0 ≤ 1 - (r / rH) ^ 2 := by
  have h1 : 0 ≤ rH - r := by linarith
  have h2 : 0 ≤ rH + r := by linarith
  rw [one_sub_div_sq_eq hrH.ne']
  positivity

/-- (C1) At the origin `r = 0` of the static patch, there is no gravitational redshift:
    `f_dS(0) = 1`. -/
theorem deSitterRedshift_zero {rH : ℝ} (_hrH : 0 < rH) :
    deSitterRedshift rH 0 = 1 := by
  unfold deSitterRedshift
  simp

/-- (C1) At the cosmological horizon `r = r_H`, the static redshift factor vanishes:
    `f_dS(r_H) = 0`. -/
theorem deSitterRedshift_at_horizon {rH : ℝ} (hrH : 0 < rH) :
    deSitterRedshift rH rH = 0 := by
  unfold deSitterRedshift
  rw [div_self hrH.ne', one_pow, sub_self, Real.sqrt_zero]

theorem deSitterRedshift_nonneg (rH r : ℝ) :
    0 ≤ deSitterRedshift rH r :=
  Real.sqrt_nonneg _

/-- (C1) Inside the static patch (`0 ≤ r < r_H`), `f_dS(r) > 0`. -/
theorem deSitterRedshift_pos {rH r : ℝ} (hr0 : 0 ≤ r) (hr : r < rH) :
    0 < deSitterRedshift rH r := by
  have hrH : 0 < rH := hr0.trans_lt hr
  exact Real.sqrt_pos.mpr (one_sub_div_sq_pos (by linarith) hr)

theorem deSitterRedshift_pos_Ioo {rH r : ℝ} (hr : r ∈ Ioo (-rH) rH) :
    0 < deSitterRedshift rH r :=
  Real.sqrt_pos.mpr (one_sub_div_sq_pos hr.1 hr.2)

/-- (C1) The static-patch redshift factor never exceeds `1`. -/
theorem deSitterRedshift_le_one (rH r : ℝ) :
    deSitterRedshift rH r ≤ 1 := by
  unfold deSitterRedshift
  have hle : 1 - (r / rH) ^ 2 ≤ 1 := by
    linarith [sq_nonneg (r / rH)]
  calc
    Real.sqrt (1 - (r / rH) ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hle
    _ = 1 := Real.sqrt_one

theorem deSitterRedshift_sq {rH r : ℝ} (hrH : 0 < rH) (hr : r ∈ Icc (-rH) rH) :
    (deSitterRedshift rH r) ^ 2 = 1 - (r / rH) ^ 2 :=
  Real.sq_sqrt (one_sub_div_sq_nonneg hrH hr.1 hr.2)

/-- (C1) Continuity of `f_dS` on the closed radial interval `[0, r_H]`. -/
theorem deSitterRedshift_continuousOn (rH : ℝ) :
    ContinuousOn (deSitterRedshift rH) (Icc 0 rH) := by
  unfold deSitterRedshift
  exact ((continuous_const.sub ((continuous_id.div_const rH).pow 2)).sqrt).continuousOn

/-- (C1) Outward redshift monotonicity: `f_dS(r) = √(1 - (r / r_H)²)` is **strictly decreasing**
    on `[0, r_H]`, opposite to Schwarzschild's outward-increasing `√(1 - r_s / r)`. -/
theorem deSitterRedshift_strictAntiOn {rH : ℝ} (hrH : 0 < rH) :
    StrictAntiOn (deSitterRedshift rH) (Icc 0 rH) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hdiv_nonneg : 0 ≤ r₁ / rH := div_nonneg hr₁.1 hrH.le
  have hdiv_lt : r₁ / rH < r₂ / rH := div_lt_div_of_pos_right hlt hrH
  have hsq_lt : (r₁ / rH) ^ 2 < (r₂ / rH) ^ 2 := by nlinarith
  have hnonneg₂ : 0 ≤ 1 - (r₂ / rH) ^ 2 :=
    one_sub_div_sq_nonneg hrH (by linarith [hr₂.1]) hr₂.2
  unfold deSitterRedshift
  exact Real.sqrt_lt_sqrt hnonneg₂ (by linarith)

/-- (C1) As `r → r_H⁻` from inside the static patch, `f_dS(r) → 0`. -/
theorem deSitterRedshift_tendsto_horizon {rH : ℝ} (hrH : 0 < rH) :
    Tendsto (deSitterRedshift rH) (𝓝[<] rH) (𝓝 0) := by
  have hcont : Continuous (deSitterRedshift rH) := by
    unfold deSitterRedshift
    exact (continuous_const.sub ((continuous_id.div_const rH).pow 2)).sqrt
  simpa [deSitterRedshift_at_horizon hrH] using
    tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto rH)

/-- A static-patch registrar held at fixed de Sitter radius `0 ≤ r < r_H`, whose local proper
    time `clock.ownTime` advances relative to the central geodesic observer's coordinate/proper
    time `t` at `r = 0` by `Δτ = √(1 - (r / r_H)²) Δt`
    (de Sitter 1917; Gibbons & Hawking 1977, Phys. Rev. D 15:2738). -/
structure DeSitterStaticRegistrar (rH r : ℝ) where
  /-- Underlying finite-bandwidth registrar (`Unification.Metatime.RegisteredClock`)
      parameterized by static-patch coordinate time `t`, with `channel.rate` equal to its
      proper-time service-rate bound `B > 0`. -/
  clock : Metatime.RegisteredClock
  /-- Static-patch gravitational time dilation relative to the central observer at `r = 0`:
      `Δτ = √(1 - (r / r_H)²) Δt` (de Sitter 1917; Gibbons & Hawking 1977). -/
  static_proper_time :
    ∀ s t : ℝ, clock.ownTime t - clock.ownTime s = deSitterRedshift rH r * (t - s)

namespace DeSitterStaticRegistrar

/-- Re-expressing a static-patch registrar at `0 ≤ r < r_H` directly as a
    `Metatime.RegisteredClock` in central coordinate time (`ownTime = id`) with redshifted
    bandwidth `B * f_dS(r)`. -/
noncomputable def asOriginClock {rH r : ℝ} (hr0 : 0 ≤ r) (hr : r < rH)
    (S : DeSitterStaticRegistrar rH r) : Metatime.RegisteredClock where
  work := S.clock.work
  work_nonneg := S.clock.work_nonneg
  work_mono := S.clock.work_mono
  ownTime := id
  time_mono := monotone_id
  channel := ⟨S.clock.channel.rate * deSitterRedshift rH r,
    mul_pos S.clock.channel.rate_pos (deSitterRedshift_pos hr0 hr)⟩
  rate_bound := by
    intro s t hst
    have h := S.clock.rate_bound s t hst
    rw [S.static_proper_time s t] at h
    simpa [mul_assoc] using h

/-- (C1) Over any central coordinate-time interval `[s, t]`, a static registrar at `r`
    accumulates at most `(B * f_dS(r)) * (t - s)` units of registration work. -/
theorem far_rate_bound {rH r : ℝ} (S : DeSitterStaticRegistrar rH r) {s t : ℝ} (hst : s ≤ t) :
    S.clock.work t - S.clock.work s ≤
      (S.clock.channel.rate * deSitterRedshift rH r) * (t - s) := by
  have h := S.clock.rate_bound s t hst
  rw [S.static_proper_time s t] at h
  linarith

/-- (C1) From reset (`work s = 0`), completed writes at radius `r` satisfy
    `count t ≤ (B * f_dS(r)) * (t - s)`. -/
theorem count_from_reset {rH r : ℝ} (S : DeSitterStaticRegistrar rH r) {s t : ℝ}
    (hst : s ≤ t) (hreset : S.clock.work s = 0) :
    (S.clock.count t : ℝ) ≤ (S.clock.channel.rate * deSitterRedshift rH r) * (t - s) := by
  have h := S.clock.count_from_reset hst hreset
  rw [S.static_proper_time s t] at h
  linarith

/-- (C1) Starting from an integer work level (`work s = count s`), the number of writes
    completed on `[s, t]` is bounded by `(B * f_dS(r)) * (t - s)`. -/
theorem writes_card_le_of_int_start {rH r : ℝ} (S : DeSitterStaticRegistrar rH r) {s t : ℝ}
    (hst : s ≤ t) (hint : S.clock.work s = (S.clock.count s : ℝ)) :
    (((S.clock.writes s t).card : ℕ) : ℝ) ≤
      (S.clock.channel.rate * deSitterRedshift rH r) * (t - s) := by
  have hrate := S.far_rate_bound hst
  have hmono : S.clock.count s ≤ S.clock.count t := S.clock.count_mono hst
  have hcard : (S.clock.writes s t).card = S.clock.count t - S.clock.count s := by
    simp [Metatime.RegisteredClock.writes, Nat.card_Ioc]
  rw [hcard, Nat.cast_sub hmono]
  have hle : (S.clock.count t : ℝ) ≤ S.clock.work t := Nat.floor_le (S.clock.work_nonneg t)
  linarith

end DeSitterStaticRegistrar

/-- (C1, main outward boundary theorem) **Static-patch registration stops at the de Sitter
    horizon:** for any family `{S r}_{0 ≤ r < r_H}` of static-patch registrars with uniform
    proper-rate bound `B > 0` over `[t₀, t₁]` (`t₀ ≤ t₁`), the work increment tends to `0`
    as `r → r_H⁻`, and from integer initial accumulators the completed write count is
    eventually `0` near the horizon. -/
theorem deSitter_registration_stops_at_horizon {rH B t₀ t₁ : ℝ}
    (hrH : 0 < rH) (_hB : 0 < B) (ht : t₀ ≤ t₁)
    (S : ∀ r : ℝ, DeSitterStaticRegistrar rH r)
    (hRate : ∀ r : ℝ, 0 ≤ r → r < rH → (S r).clock.channel.rate ≤ B) :
    Tendsto (fun r : ℝ => (S r).clock.work t₁ - (S r).clock.work t₀) (𝓝[<] rH) (𝓝 0) ∧
    ((∀ r : ℝ, 0 ≤ r → r < rH → (S r).clock.work t₀ = ((S r).clock.count t₀ : ℝ)) →
      (∀ᶠ r in 𝓝[<] rH, ((S r).clock.writes t₀ t₁).card = 0) ∧
      Tendsto (fun r : ℝ => (((S r).clock.writes t₀ t₁).card : ℝ)) (𝓝[<] rH) (𝓝 0)) := by
  have hbound_tendsto :
      Tendsto (fun r : ℝ => (B * deSitterRedshift rH r) * (t₁ - t₀)) (𝓝[<] rH) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => (B * deSitterRedshift rH r) * (t₁ - t₀))
        (𝓝[<] rH) (𝓝 ((B * 0) * (t₁ - t₀))) :=
      (tendsto_const_nhds.mul (deSitterRedshift_tendsto_horizon hrH)).mul tendsto_const_nhds
    simpa using h1
  have hev_pos : ∀ᶠ r in 𝓝[<] rH, 0 < r :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually (lt_mem_nhds hrH)
  have hupper : ∀ r : ℝ, 0 ≤ r → r < rH →
      (S r).clock.work t₁ - (S r).clock.work t₀ ≤ (B * deSitterRedshift rH r) * (t₁ - t₀) := by
    intro r hr0 hr
    have h1 := (S r).far_rate_bound ht
    have h2 : (S r).clock.channel.rate * deSitterRedshift rH r ≤ B * deSitterRedshift rH r :=
      mul_le_mul_of_nonneg_right (hRate r hr0 hr) (deSitterRedshift_nonneg rH r)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr ht))
  have hwork_tendsto :
      Tendsto (fun r : ℝ => (S r).clock.work t₁ - (S r).clock.work t₀) (𝓝[<] rH) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tendsto ?_ ?_
    · exact Eventually.of_forall fun r => sub_nonneg.mpr ((S r).clock.work_mono ht)
    · filter_upwards [hev_pos, self_mem_nhdsWithin] with r hrpos hrlt
      exact hupper r hrpos.le hrlt
  refine ⟨hwork_tendsto, fun hint => ?_⟩
  have hev_lt_one : ∀ᶠ r in 𝓝[<] rH, (B * deSitterRedshift rH r) * (t₁ - t₀) < 1 :=
    hbound_tendsto.eventually (gt_mem_nhds zero_lt_one)
  have hev_zero : ∀ᶠ r in 𝓝[<] rH, ((S r).clock.writes t₀ t₁).card = 0 := by
    filter_upwards [hev_pos, self_mem_nhdsWithin, hev_lt_one] with r hrpos hrlt hlt
    have hcard_le :
        (((S r).clock.writes t₀ t₁).card : ℝ) ≤ (B * deSitterRedshift rH r) * (t₁ - t₀) := by
      have h1 := (S r).writes_card_le_of_int_start ht (hint r hrpos.le hrlt)
      have h2 : (S r).clock.channel.rate * deSitterRedshift rH r ≤ B * deSitterRedshift rH r :=
        mul_le_mul_of_nonneg_right (hRate r hrpos.le hrlt) (deSitterRedshift_nonneg rH r)
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr ht))
    have hcard_lt : (((S r).clock.writes t₀ t₁).card : ℝ) < 1 := hcard_le.trans_lt hlt
    have hnat_lt : ((S r).clock.writes t₀ t₁).card < 1 := by exact_mod_cast hcard_lt
    omega
  refine ⟨hev_zero, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev_zero] with r hr
  simp [hr]

/-- De Sitter static tortoise coordinate `r*(r) = (r_H / 2) ln((r_H + r) / (r_H - r))`
    on `(-r_H, r_H)` (Gibbons & Hawking 1977). -/
noncomputable def deSitterTortoise (rH r : ℝ) : ℝ :=
  (rH / 2) * Real.log ((rH + r) / (rH - r))

theorem deSitterTortoise_zero {rH : ℝ} (hrH : 0 < rH) :
    deSitterTortoise rH 0 = 0 := by
  unfold deSitterTortoise
  rw [add_zero, sub_zero, div_self hrH.ne', Real.log_one, mul_zero]

/-- (C1) Derivative of the de Sitter tortoise coordinate on `(-r_H, r_H)`:
    `dr*/dr = (1 - (r / r_H)²)⁻¹`. -/
theorem hasDerivAt_deSitterTortoise {rH r : ℝ} (hrH : 0 < rH) (hr : r ∈ Ioo (-rH) rH) :
    HasDerivAt (deSitterTortoise rH) (1 - (r / rH) ^ 2)⁻¹ r := by
  have hadd_pos : 0 < rH + r := by linarith [hr.1]
  have hsub_pos : 0 < rH - r := by linarith [hr.2]
  have hdiff_sq : rH ^ 2 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
  have h_add : HasDerivAt (fun u : ℝ => rH + u) 1 r := by
    have h := (hasDerivAt_const r rH).add (hasDerivAt_id r)
    rw [zero_add] at h
    exact h
  have h_sub : HasDerivAt (fun u : ℝ => rH - u) (-1) r := by
    have h := (hasDerivAt_const r rH).sub (hasDerivAt_id r)
    rw [zero_sub] at h
    exact h
  have h_quot : HasDerivAt (fun u : ℝ => (rH + u) / (rH - u))
      ((1 * (rH - r) - (rH + r) * (-1)) / (rH - r) ^ 2) r :=
    h_add.div h_sub hsub_pos.ne'
  have h_log : HasDerivAt (fun u : ℝ => Real.log ((rH + u) / (rH - u)))
      (((1 * (rH - r) - (rH + r) * (-1)) / (rH - r) ^ 2) / ((rH + r) / (rH - r))) r :=
    h_quot.log (div_pos hadd_pos hsub_pos).ne'
  have h_mul : HasDerivAt (deSitterTortoise rH)
      ((rH / 2) *
        (((1 * (rH - r) - (rH + r) * (-1)) / (rH - r) ^ 2) / ((rH + r) / (rH - r)))) r :=
    h_log.const_mul (rH / 2)
  have hval :
      (rH / 2) * (((1 * (rH - r) - (rH + r) * (-1)) / (rH - r) ^ 2) / ((rH + r) / (rH - r))) =
        (1 - (r / rH) ^ 2)⁻¹ := by
    have h1_eq : 1 - (r / rH) ^ 2 = (rH ^ 2 - r ^ 2) / rH ^ 2 := by
      field_simp [hrH.ne']
    rw [h1_eq]
    field_simp [hrH.ne', hadd_pos.ne', hsub_pos.ne', hdiff_sq]
    ring
  rw [hval] at h_mul
  exact h_mul

/-- Equivalence `(1 - (r / r_H)²)⁻¹ = f_dS(r) ^ (-2)` on `(-r_H, r_H)`. -/
theorem deSitterTortoise_deriv_eq_redshift_zpow {rH r : ℝ} (hrH : 0 < rH)
    (hr : r ∈ Ioo (-rH) rH) :
    (1 - (r / rH) ^ 2)⁻¹ = (deSitterRedshift rH r) ^ (-2 : ℤ) := by
  have hsq : (deSitterRedshift rH r) ^ 2 = 1 - (r / rH) ^ 2 :=
    deSitterRedshift_sq hrH ⟨hr.1.le, hr.2.le⟩
  rw [zpow_neg, zpow_two, ← sq, hsq]

/-- (C1) Tortoise derivative in redshift-power form `dr*/dr = f_dS(r) ^ (-2)`. -/
theorem hasDerivAt_deSitterTortoise_redshift {rH r : ℝ} (hrH : 0 < rH)
    (hr : r ∈ Ioo (-rH) rH) :
    HasDerivAt (deSitterTortoise rH) ((deSitterRedshift rH r) ^ (-2 : ℤ)) r := by
  rw [← deSitterTortoise_deriv_eq_redshift_zpow hrH hr]
  exact hasDerivAt_deSitterTortoise hrH hr

/-- (C1) Exact outgoing tortoise integral `∫₀ʳ (1 - (u / r_H)²)⁻¹ du = r*(r)` for
    `0 ≤ r < r_H`. -/
theorem deSitter_tortoise_integral_eq {rH r : ℝ} (hr0 : 0 ≤ r) (hr : r < rH) :
    ∫ u in (0 : ℝ)..r, (1 - (u / rH) ^ 2)⁻¹ = deSitterTortoise rH r := by
  have hrH : 0 < rH := hr0.trans_lt hr
  have hmem : ∀ u ∈ Icc (0 : ℝ) r, u ∈ Ioo (-rH) rH := by
    intro u hu
    exact ⟨by linarith [hu.1], hu.2.trans_lt hr⟩
  have hcont : ContinuousOn (fun u : ℝ => (1 - (u / rH) ^ 2)⁻¹) (Icc 0 r) := by
    refine ContinuousOn.inv₀ ?_ ?_
    · exact (continuous_const.sub ((continuous_id.div_const rH).pow 2)).continuousOn
    · intro u hu
      exact (one_sub_div_sq_pos (hmem u hu).1 (hmem u hu).2).ne'
  have hint : IntervalIntegrable (fun u : ℝ => (1 - (u / rH) ^ 2)⁻¹) volume 0 r :=
    hcont.intervalIntegrable_of_Icc hr0
  have hderiv :
      ∀ u ∈ uIcc (0 : ℝ) r, HasDerivAt (deSitterTortoise rH) (1 - (u / rH) ^ 2)⁻¹ u := by
    intro u hu
    rw [uIcc_of_le hr0] at hu
    exact hasDerivAt_deSitterTortoise hrH (hmem u hu)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    deSitterTortoise_zero hrH, sub_zero]

theorem deSitterTortoise_tendsto_atTop {rH : ℝ} (hrH : 0 < rH) :
    Tendsto (deSitterTortoise rH) (𝓝[<] rH) atTop := by
  have hdiff_tendsto : Tendsto (fun r : ℝ => rH - r) (𝓝[<] rH) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h1 : Tendsto (fun r : ℝ => rH - r) (𝓝[<] rH) (𝓝 (rH - rH)) :=
        tendsto_nhdsWithin_of_tendsto_nhds ((continuous_const.sub continuous_id).tendsto rH)
      simpa using h1
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact sub_pos.mpr (mem_Iio.mp hr)
  have hbase_quot : Tendsto (fun r : ℝ => rH / (rH - r)) (𝓝[<] rH) atTop := by
    simpa [div_eq_mul_inv] using
      Tendsto.const_mul_atTop hrH (tendsto_inv_nhdsGT_zero.comp hdiff_tendsto)
  have hev_pos : ∀ᶠ r in 𝓝[<] rH, 0 < r :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually (lt_mem_nhds hrH)
  have hquot : Tendsto (fun r : ℝ => (rH + r) / (rH - r)) (𝓝[<] rH) atTop := by
    refine tendsto_atTop_mono' (𝓝[<] rH) ?_ hbase_quot
    filter_upwards [hev_pos, self_mem_nhdsWithin] with r hrpos hrlt
    have hsub : 0 < rH - r := sub_pos.mpr hrlt
    exact div_le_div_of_nonneg_right (by linarith) hsub.le
  unfold deSitterTortoise
  exact Tendsto.const_mul_atTop (half_pos hrH) (Real.tendsto_log_atTop.comp hquot)

/-- (C1) Divergence of the outgoing static tortoise integral
    `∫₀ʳ (1 - (u / r_H)²)⁻¹ du → +∞` as `r → r_H⁻`. -/
theorem deSitter_tortoise_integral_tendsto_atTop {rH : ℝ} (hrH : 0 < rH) :
    Tendsto (fun r : ℝ => ∫ u in (0 : ℝ)..r, (1 - (u / rH) ^ 2)⁻¹) (𝓝[<] rH) atTop := by
  have hev_pos : ∀ᶠ r in 𝓝[<] rH, 0 < r :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually (lt_mem_nhds hrH)
  refine (deSitterTortoise_tendsto_atTop hrH).congr' ?_
  filter_upwards [hev_pos, self_mem_nhdsWithin] with r hrpos hrlt
  exact (deSitter_tortoise_integral_eq hrpos.le hrlt).symm

/-- Physical areal radius `r(t) = r₀ exp(H t)` of a flat-slicing comoving Hubble-flow
    worldline starting at `r₀ > 0` in cosmic proper time `t` (de Sitter 1917; Lemaître 1925). -/
noncomputable def comovingRadius (r₀ H t : ℝ) : ℝ :=
  r₀ * Real.exp (H * t)

/-- Cosmic proper time `t_exit = ln(r_H / r₀) / H` at which a comoving worldline starting at
    `0 < r₀ < r_H` crosses the de Sitter horizon `r = r_H`. -/
noncomputable def horizonExitTime (r₀ rH H : ℝ) : ℝ :=
  Real.log (rH / r₀) / H

theorem comovingRadius_zero (r₀ H : ℝ) :
    comovingRadius r₀ H 0 = r₀ := by
  simp [comovingRadius]

/-- Hubble's law `dr/dt = H r(t)` along the flat-slicing comoving trajectory. -/
theorem hasDerivAt_comovingRadius (r₀ H t : ℝ) :
    HasDerivAt (comovingRadius r₀ H) (H * comovingRadius r₀ H t) t := by
  have h1 : HasDerivAt (fun s : ℝ => H * s) H t := by
    simpa using (hasDerivAt_id t).const_mul H
  have h2 : HasDerivAt (comovingRadius r₀ H) (r₀ * (Real.exp (H * t) * H)) t :=
    (h1.exp).const_mul r₀
  have hval : r₀ * (Real.exp (H * t) * H) = H * comovingRadius r₀ H t := by
    unfold comovingRadius
    ring
  rw [hval] at h2
  exact h2

/-- (C1) For `0 < r₀ < r_H` and `H > 0`, the comoving horizon-crossing proper time is
    strictly positive and finite. -/
theorem horizonExitTime_pos {r₀ rH H : ℝ} (hr₀ : 0 < r₀) (hr₀H : r₀ < rH) (hH : 0 < H) :
    0 < horizonExitTime r₀ rH H := by
  unfold horizonExitTime
  have hquot : 1 < rH / r₀ := (one_lt_div hr₀).mpr hr₀H
  exact div_pos (Real.log_pos hquot) hH

/-- (C1) At `t = horizonExitTime r₀ rH H`, the comoving physical radius reaches `r_H`
    identically. -/
theorem comovingRadius_at_exit {r₀ rH H : ℝ} (hr₀ : 0 < r₀) (hrH : 0 < rH) (hH : 0 < H) :
    comovingRadius r₀ H (horizonExitTime r₀ rH H) = rH := by
  unfold comovingRadius horizonExitTime
  have hmul : H * (Real.log (rH / r₀) / H) = Real.log (rH / r₀) :=
    mul_div_cancel₀ _ hH.ne'
  rw [hmul, Real.exp_log (div_pos hrH hr₀), mul_div_cancel₀ _ hr₀.ne']

/-- (C1, synthesis with `Unification.Metatime`) **De Sitter horizon exit is silent change:**
    For `Λ > 0` and a comoving system starting at `0 < r₀ < r_H(Λ)` with continuous state
    history `x : ℝ → X` (`x 0 ≠ x t_exit`) carrying triangle content `hW`, monitored by any
    finite-rate `RegisteredClock` `C` and any family of static-patch registrars `S r` with
    uniform proper-rate bound `B > 0` over `[t₀, t₁]`:
    1. Comoving proper time `t_exit` to reach `r_H(Λ)` is strictly positive and finite, with
       `comovingRadius r₀ H_dS t_exit = r_H(Λ)`.
    2. Outgoing static coordinate time `(1 / c) ∫₀ʳ (1 - (u / r_H)²)⁻¹ du` diverges to `+∞`
       as `r → r_H(Λ)⁻`.
    3. `Metatime.MetatimeDescription W x C` holds on `[0, t_exit]`.
    4. Static-patch registration work tends to `0` and completed writes from integer initial
       accumulators are eventually `0` as `r → r_H(Λ)⁻`. -/
theorem deSitter_horizon_is_silent_change {ι X : Type*} [Fintype ι] [DecidableEq ι]
    [MetricSpace X] (pc : BlackHole.PhysicalConstants) {Λ r₀ B t₀ t₁ : ℝ}
    (hΛ : 0 < Λ) (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < deSitterRadius Λ)
    (hB : 0 < B) (ht : t₀ ≤ t₁)
    {W : CodeShadow.SliceTriple ι ℝ} (hW : CodeShadow.HasTriangleContent W)
    (x : ℝ → X) (C : Metatime.RegisteredClock)
    (hx : ContinuousOn x
      (Icc 0 (horizonExitTime r₀ (deSitterRadius Λ) (deSitterHubble pc Λ))))
    (hne : x 0 ≠ x (horizonExitTime r₀ (deSitterRadius Λ) (deSitterHubble pc Λ)))
    (S : ∀ r : ℝ, DeSitterStaticRegistrar (deSitterRadius Λ) r)
    (hRate : ∀ r : ℝ, 0 ≤ r → r < deSitterRadius Λ → (S r).clock.channel.rate ≤ B) :
    let rH := deSitterRadius Λ
    let H := deSitterHubble pc Λ
    let tExit := horizonExitTime r₀ rH H
    (0 < tExit ∧ comovingRadius r₀ H tExit = rH) ∧
    Tendsto (fun r : ℝ => (1 / pc.c) * ∫ u in (0 : ℝ)..r, (1 - (u / rH) ^ 2)⁻¹)
      (𝓝[<] rH) atTop ∧
    Metatime.MetatimeDescription W x C ∧
    (Tendsto (fun r : ℝ => (S r).clock.work t₁ - (S r).clock.work t₀) (𝓝[<] rH) (𝓝 0) ∧
      ((∀ r : ℝ, 0 ≤ r → r < rH → (S r).clock.work t₀ = ((S r).clock.count t₀ : ℝ)) →
        ∀ᶠ r in 𝓝[<] rH, ((S r).clock.writes t₀ t₁).card = 0)) := by
  dsimp only
  have hrH : 0 < deSitterRadius Λ := deSitterRadius_pos hΛ
  have hH : 0 < deSitterHubble pc Λ := deSitterHubble_pos pc hΛ
  have htExit : 0 < horizonExitTime r₀ (deSitterRadius Λ) (deSitterHubble pc Λ) :=
    horizonExitTime_pos hr₀_pos hr₀_lt hH
  have hstop := deSitter_registration_stops_at_horizon hrH hB ht S hRate
  refine ⟨⟨htExit, comovingRadius_at_exit hr₀_pos hrH hH⟩,
    Tendsto.const_mul_atTop (one_div_pos.mpr pc.hc) (deSitter_tortoise_integral_tendsto_atTop hrH),
    Metatime.metatime_necessary hW x C htExit hx hne,
    ⟨hstop.1, fun hint => (hstop.2 hint).1⟩⟩

/-! ### Part C2: Gibbons–Hawking Temperature, Smarr Relation, and Landauer Saturation -/

/-- Gibbons–Hawking horizon temperature `T_GH(Λ) = ħ H_dS(Λ) / (2 π k_B)` of a de Sitter
    static patch (Gibbons & Hawking 1977, Phys. Rev. D 15:2738). -/
noncomputable def gibbonsHawkingTemp (pc : BlackHole.PhysicalConstants) (Λ : ℝ) : ℝ :=
  pc.ħ * deSitterHubble pc Λ / (2 * Real.pi * pc.kB)

/-- De Sitter Bekenstein–Hawking horizon entropy `S_dS(Λ) = η A_dS(Λ) k_B`
    (Gibbons & Hawking 1977). -/
noncomputable def deSitterEntropy (pc : BlackHole.PhysicalConstants) (Λ : ℝ) : ℝ :=
  BlackHole.jacobsonEta pc * deSitterArea Λ * pc.kB

/-- De Sitter horizon bit capacity `N_dS(Λ) = S_dS(Λ) / (k_B ln 2)`
    (Gibbons & Hawking 1977; Bousso 1999). -/
noncomputable def deSitterBits (pc : BlackHole.PhysicalConstants) (Λ : ℝ) : ℝ :=
  deSitterEntropy pc Λ / (pc.kB * Real.log 2)

/-- Misner–Sharp gravitational energy `E_dS(r_H) = c⁴ r_H / (2 G)` enclosed within a static
    de Sitter horizon of radius `r_H`, equal to `(4/3) π r_H³ ρ_Λ c²`
    (Misner & Sharp 1964; Padmanabhan 2002, Class. Quantum Grav. 19:5387). -/
noncomputable def deSitterEnergy (pc : BlackHole.PhysicalConstants) (rH : ℝ) : ℝ :=
  pc.c ^ 4 * rH / (2 * pc.G)

theorem gibbonsHawkingTemp_pos (pc : BlackHole.PhysicalConstants) {Λ : ℝ} (hΛ : 0 < Λ) :
    0 < gibbonsHawkingTemp pc Λ := by
  unfold gibbonsHawkingTemp
  have hH := deSitterHubble_pos pc hΛ
  have hħ := pc.hħ
  have hkB := pc.hkB
  have hpi := Real.pi_pos
  positivity

/-- (C2) Horizon-radius form `T_GH(Λ) = ħ c / (2 π k_B r_H(Λ))`. -/
theorem gibbonsHawkingTemp_eq_radius (pc : BlackHole.PhysicalConstants) {Λ : ℝ} (hΛ : 0 < Λ) :
    gibbonsHawkingTemp pc Λ = pc.ħ * pc.c / (2 * Real.pi * pc.kB * deSitterRadius Λ) := by
  unfold gibbonsHawkingTemp
  rw [deSitterRadius_eq_c_div_hubble pc hΛ]
  have hc := pc.hc.ne'
  have hkB := pc.hkB.ne'
  have hpi := Real.pi_pos.ne'
  have hH := (deSitterHubble_pos pc hΛ).ne'
  field_simp [hc, hkB, hpi, hH]

theorem deSitterEntropy_pos (pc : BlackHole.PhysicalConstants) {Λ : ℝ} (hΛ : 0 < Λ) :
    0 < deSitterEntropy pc Λ := by
  unfold deSitterEntropy
  have hη := BlackHole.jacobsonEta_pos pc
  have hA := deSitterArea_pos hΛ
  have hkB := pc.hkB
  positivity

/-- (C2) Explicit `Λ`-formula `S_dS(Λ) = 3 π c³ k_B / (G ħ Λ)` for `Λ > 0`. -/
theorem deSitterEntropy_eq (pc : BlackHole.PhysicalConstants) {Λ : ℝ} (hΛ : 0 < Λ) :
    deSitterEntropy pc Λ = 3 * Real.pi * pc.c ^ 3 * pc.kB / (pc.G * pc.ħ * Λ) := by
  unfold deSitterEntropy BlackHole.jacobsonEta
  rw [deSitterArea_eq hΛ]
  have hG := pc.hG.ne'
  have hħ := pc.hħ.ne'
  field_simp [hG, hħ, hΛ.ne']
  ring

theorem deSitterEntropy_eq_radius (pc : BlackHole.PhysicalConstants) (Λ : ℝ) :
    deSitterEntropy pc Λ =
      Real.pi * pc.c ^ 3 * pc.kB * (deSitterRadius Λ) ^ 2 / (pc.G * pc.ħ) := by
  unfold deSitterEntropy BlackHole.jacobsonEta deSitterArea
  have hG := pc.hG.ne'
  have hħ := pc.hħ.ne'
  field_simp [hG, hħ]

theorem deSitterBits_pos (pc : BlackHole.PhysicalConstants) {Λ : ℝ} (hΛ : 0 < Λ) :
    0 < deSitterBits pc Λ :=
  div_pos (deSitterEntropy_pos pc hΛ) (mul_pos pc.hkB (Real.log_pos one_lt_two))

/-- (C2) Explicit `Λ`-formula `N_dS(Λ) = 3 π c³ / (G ħ Λ ln 2)` for `Λ > 0`. -/
theorem deSitterBits_eq (pc : BlackHole.PhysicalConstants) {Λ : ℝ} (hΛ : 0 < Λ) :
    deSitterBits pc Λ = 3 * Real.pi * pc.c ^ 3 / (pc.G * pc.ħ * Λ * Real.log 2) := by
  unfold deSitterBits
  rw [deSitterEntropy_eq pc hΛ]
  have hG := pc.hG.ne'
  have hħ := pc.hħ.ne'
  have hkB := pc.hkB.ne'
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hG, hħ, hkB, hΛ.ne', hlog]

/-- (C2) **De Sitter Smarr relation:** `E_dS(r_H) = T_GH S_dS` with exact factor `1`
    (contrasting with Schwarzschild's `M c² = 2 T_H S_BH` in `BlackHole.smarr_schwarzschild`,
    because `T_GH = ħ c / (2 π k_B r_H)` is twice `T_H` at equal horizon radius). -/
theorem deSitter_smarr (pc : BlackHole.PhysicalConstants) {Λ : ℝ} (hΛ : 0 < Λ) :
    deSitterEnergy pc (deSitterRadius Λ) =
      gibbonsHawkingTemp pc Λ * deSitterEntropy pc Λ := by
  rw [gibbonsHawkingTemp_eq_radius pc hΛ, deSitterEntropy_eq_radius pc Λ]
  unfold deSitterEnergy
  have hrH := (deSitterRadius_pos hΛ).ne'
  have hG := pc.hG.ne'
  have hħ := pc.hħ.ne'
  have hkB := pc.hkB.ne'
  have hpi := Real.pi_pos.ne'
  field_simp [hrH, hG, hħ, hkB, hpi]

/-- Horizon radius `r_H(S) = √(G ħ S / (π c³ k_B))` expressed as a function of entropy `S`. -/
noncomputable def radiusOfDeSitterEntropy (pc : BlackHole.PhysicalConstants) (S : ℝ) : ℝ :=
  Real.sqrt (pc.G * pc.ħ * S / (Real.pi * pc.c ^ 3 * pc.kB))

/-- Misner–Sharp horizon energy `E_dS(S)` along pure de Sitter vacua as a function of `S`. -/
noncomputable def deSitterEnergyOfEntropy (pc : BlackHole.PhysicalConstants) (S : ℝ) : ℝ :=
  deSitterEnergy pc (radiusOfDeSitterEntropy pc S)

/-- Misner–Sharp horizon energy `E_dS(N)` as a function of bit capacity `N = S / (k_B ln 2)`. -/
noncomputable def deSitterEnergyOfBits (pc : BlackHole.PhysicalConstants) (N : ℝ) : ℝ :=
  deSitterEnergyOfEntropy pc (N * (pc.kB * Real.log 2))

/-- Gibbons–Hawking fixed-`Λ` horizon heat `Q_GH(Λ, r) = (c⁴ / (2 G)) ((Λ / 3) r³ - r)`:
    in Schwarzschild–de Sitter spacetime `1 - 2 G M / (c² r_c) - (Λ/3) r_c² = 0` at fixed `Λ`,
    placing Killing mass-energy `M c²` at the origin shrinks `r_c` and delivers heat
    `Q_GH = -M c²` to the cosmological horizon (Gibbons & Hawking 1977, Eq. 2.11). -/
noncomputable def gibbonsHawkingHeat (pc : BlackHole.PhysicalConstants) (Λ r : ℝ) : ℝ :=
  (pc.c ^ 4 / (2 * pc.G)) * ((Λ / 3) * r ^ 3 - r)

/-- Gibbons–Hawking fixed-`Λ` horizon heat `Q_GH(Λ, S)` as a function of horizon entropy `S`. -/
noncomputable def gibbonsHawkingHeatOfEntropy (pc : BlackHole.PhysicalConstants) (Λ S : ℝ) : ℝ :=
  gibbonsHawkingHeat pc Λ (radiusOfDeSitterEntropy pc S)

/-- Gibbons–Hawking fixed-`Λ` horizon heat `Q_GH(Λ, N)` as a function of horizon bits `N`. -/
noncomputable def gibbonsHawkingHeatOfBits (pc : BlackHole.PhysicalConstants) (Λ N : ℝ) : ℝ :=
  gibbonsHawkingHeatOfEntropy pc Λ (N * (pc.kB * Real.log 2))

/-- Euclidean 3-ball volume `V(r) = (4 / 3) π r³` enclosed by a static sphere of radius `r`. -/
noncomputable def deSitterVolume (r : ℝ) : ℝ :=
  (4 / 3 : ℝ) * Real.pi * r ^ 3

/-- Cosmological vacuum pressure `P_Λ = -Λ c⁴ / (8 π G)` (Einstein 1917; Padmanabhan 2002). -/
noncomputable def deSitterPressure (pc : BlackHole.PhysicalConstants) (Λ : ℝ) : ℝ :=
  -Λ * pc.c ^ 4 / (8 * Real.pi * pc.G)

/-- (C2) Inverting `deSitterEntropy` recovers `deSitterRadius Λ` for `Λ > 0`. -/
theorem radiusOfDeSitterEntropy_eq (pc : BlackHole.PhysicalConstants) {Λ : ℝ} (hΛ : 0 < Λ) :
    radiusOfDeSitterEntropy pc (deSitterEntropy pc Λ) = deSitterRadius Λ := by
  unfold radiusOfDeSitterEntropy
  rw [deSitterEntropy_eq_radius pc Λ]
  have hG := pc.hG.ne'
  have hc := pc.hc.ne'
  have hħ := pc.hħ.ne'
  have hkB := pc.hkB.ne'
  have hpi := Real.pi_pos.ne'
  have hinner :
      pc.G * pc.ħ *
          (Real.pi * pc.c ^ 3 * pc.kB * (deSitterRadius Λ) ^ 2 / (pc.G * pc.ħ)) /
        (Real.pi * pc.c ^ 3 * pc.kB) = (deSitterRadius Λ) ^ 2 := by
    field_simp [hG, hc, hħ, hkB, hpi]
  rw [hinner, Real.sqrt_sq (deSitterRadius_pos hΛ).le]

theorem hasDerivAt_radiusOfDeSitterEntropy (pc : BlackHole.PhysicalConstants) {Λ : ℝ}
    (hΛ : 0 < Λ) :
    HasDerivAt (radiusOfDeSitterEntropy pc)
      (pc.G * pc.ħ / (2 * Real.pi * pc.c ^ 3 * pc.kB * deSitterRadius Λ))
      (deSitterEntropy pc Λ) := by
  set α : ℝ := pc.G * pc.ħ / (Real.pi * pc.c ^ 3 * pc.kB)
  have hG := pc.hG
  have hc := pc.hc
  have hħ := pc.hħ
  have hkB := pc.hkB
  have hpi := Real.pi_pos
  have hα_pos : 0 < α := by positivity
  have hS_pos : 0 < deSitterEntropy pc Λ := deSitterEntropy_pos pc hΛ
  have hrH_pos : 0 < deSitterRadius Λ := deSitterRadius_pos hΛ
  have hfun : radiusOfDeSitterEntropy pc = fun S : ℝ => Real.sqrt (α * S) := by
    funext S
    unfold radiusOfDeSitterEntropy α
    congr 1
    ring
  have hsqrt_val : Real.sqrt (α * deSitterEntropy pc Λ) = deSitterRadius Λ := by
    rw [← congrFun hfun (deSitterEntropy pc Λ)]
    exact radiusOfDeSitterEntropy_eq pc hΛ
  rw [hfun]
  have hlin : HasDerivAt (fun S : ℝ => α * S) α (deSitterEntropy pc Λ) := by
    simpa using (hasDerivAt_id (deSitterEntropy pc Λ)).const_mul α
  have hd :=
    (Real.hasDerivAt_sqrt (mul_pos hα_pos hS_pos).ne').comp (deSitterEntropy pc Λ) hlin
  have hval :
      1 / (2 * Real.sqrt (α * deSitterEntropy pc Λ)) * α =
        pc.G * pc.ħ / (2 * Real.pi * pc.c ^ 3 * pc.kB * deSitterRadius Λ) := by
    rw [hsqrt_val]
    unfold α
    field_simp [hG.ne', hc.ne', hħ.ne', hkB.ne', hpi.ne', hrH_pos.ne']
  rw [hval] at hd
  exact hd

/-- Along pure de Sitter vacua with varying `Λ`, `E_dS(S) = T_GH S ∝ √S` has derivative
    `dE_dS / dS = T_GH / 2` by Euler's degree-`1/2` theorem; the remaining `T_GH / 2` is the
    vacuum-pressure variation `-V dP_Λ` as `Λ` varies. -/
theorem hasDerivAt_deSitterEnergyOfEntropy (pc : BlackHole.PhysicalConstants) {Λ : ℝ}
    (hΛ : 0 < Λ) :
    HasDerivAt (deSitterEnergyOfEntropy pc)
      (gibbonsHawkingTemp pc Λ / 2) (deSitterEntropy pc Λ) := by
  have hr := hasDerivAt_radiusOfDeSitterEntropy pc hΛ
  have hlin : HasDerivAt (deSitterEnergy pc) (pc.c ^ 4 / (2 * pc.G)) (deSitterRadius Λ) := by
    unfold deSitterEnergy
    have h1 := ((hasDerivAt_id (deSitterRadius Λ)).const_mul (pc.c ^ 4)).div_const (2 * pc.G)
    simpa [mul_one] using h1
  rw [← radiusOfDeSitterEntropy_eq pc hΛ] at hlin
  have hcomp := hlin.comp (deSitterEntropy pc Λ) hr
  have hval :
      (pc.c ^ 4 / (2 * pc.G)) *
          (pc.G * pc.ħ / (2 * Real.pi * pc.c ^ 3 * pc.kB * deSitterRadius Λ)) =
        gibbonsHawkingTemp pc Λ / 2 := by
    rw [gibbonsHawkingTemp_eq_radius pc hΛ]
    have hG := pc.hG.ne'
    have hc := pc.hc.ne'
    have hkB := pc.hkB.ne'
    have hpi := Real.pi_pos.ne'
    have hrH := (deSitterRadius_pos hΛ).ne'
    field_simp [hG, hc, hkB, hpi, hrH]
  rw [hval] at hcomp
  exact hcomp

/-- (C2) **Gibbons–Hawking First Law at fixed `Λ`** (Gibbons & Hawking 1977, Eq. 2.11):
    `dQ_GH / dS = T_GH(Λ)` evaluated at `S = S_dS(Λ)` with exact factor `1`. -/
theorem deSitter_first_law_hasDerivAt (pc : BlackHole.PhysicalConstants) {Λ : ℝ}
    (hΛ : 0 < Λ) :
    HasDerivAt (gibbonsHawkingHeatOfEntropy pc Λ)
      (gibbonsHawkingTemp pc Λ) (deSitterEntropy pc Λ) := by
  have hr₀_pos : 0 < deSitterRadius Λ := deSitterRadius_pos hΛ
  have hr₀_sq : (deSitterRadius Λ) ^ 2 = 3 / Λ := deSitterRadius_sq hΛ
  have hcube : HasDerivAt (fun r : ℝ => r ^ 3) (3 * (deSitterRadius Λ) ^ 2) (deSitterRadius Λ) := by
    convert hasDerivAt_pow 3 (deSitterRadius Λ) using 1
  have hpoly : HasDerivAt (fun r : ℝ => (Λ / 3) * r ^ 3 - r)
      ((Λ / 3) * (3 * (deSitterRadius Λ) ^ 2) - 1) (deSitterRadius Λ) :=
    (hcube.const_mul (Λ / 3)).sub (hasDerivAt_id (deSitterRadius Λ))
  have hQ : HasDerivAt (gibbonsHawkingHeat pc Λ) (pc.c ^ 4 / pc.G) (deSitterRadius Λ) := by
    have hm := hpoly.const_mul (pc.c ^ 4 / (2 * pc.G))
    have hval :
        (pc.c ^ 4 / (2 * pc.G)) * ((Λ / 3) * (3 * (deSitterRadius Λ) ^ 2) - 1) =
          pc.c ^ 4 / pc.G := by
      rw [hr₀_sq]
      field_simp [pc.hG.ne', hΛ.ne']
      ring
    rw [hval] at hm
    exact hm
  have hr := hasDerivAt_radiusOfDeSitterEntropy pc hΛ
  rw [← radiusOfDeSitterEntropy_eq pc hΛ] at hQ
  have hcomp := hQ.comp (deSitterEntropy pc Λ) hr
  have hval :
      (pc.c ^ 4 / pc.G) *
          (pc.G * pc.ħ / (2 * Real.pi * pc.c ^ 3 * pc.kB * deSitterRadius Λ)) =
        gibbonsHawkingTemp pc Λ := by
    rw [gibbonsHawkingTemp_eq_radius pc hΛ]
    field_simp [pc.hG.ne', pc.hc.ne', pc.hkB.ne', Real.pi_pos.ne', hr₀_pos.ne']
  rw [hval] at hcomp
  exact hcomp

/-- (C2) **Padmanabhan's work-compensated de Sitter First Law** (Padmanabhan 2002, Eq. 27):
    including the vacuum pressure-volume work `-P_Λ dV` reconciles the `1/2` Misner–Sharp
    variation with `T_GH dS` via `-dE_dS/dr - P_Λ dV/dr = T_GH dS/dr` at `r = r_H(Λ)`. -/
theorem padmanabhan_deSitter_first_law (pc : BlackHole.PhysicalConstants) {Λ : ℝ}
    (hΛ : 0 < Λ) :
    -deriv (deSitterEnergy pc) (deSitterRadius Λ) -
        deSitterPressure pc Λ * deriv deSitterVolume (deSitterRadius Λ) =
      gibbonsHawkingTemp pc Λ *
        deriv (fun r : ℝ => BlackHole.jacobsonEta pc * (4 * Real.pi * r ^ 2) * pc.kB)
          (deSitterRadius Λ) := by
  have hrH_pos : 0 < deSitterRadius Λ := deSitterRadius_pos hΛ
  have hrH_sq : (deSitterRadius Λ) ^ 2 = 3 / Λ := deSitterRadius_sq hΛ
  have hdE : HasDerivAt (deSitterEnergy pc) (pc.c ^ 4 / (2 * pc.G)) (deSitterRadius Λ) := by
    unfold deSitterEnergy
    simpa [mul_one] using
      ((hasDerivAt_id (deSitterRadius Λ)).const_mul (pc.c ^ 4)).div_const (2 * pc.G)
  have hdV : HasDerivAt deSitterVolume (4 * Real.pi * (deSitterRadius Λ) ^ 2)
      (deSitterRadius Λ) := by
    have hcube : HasDerivAt (fun r : ℝ => r ^ 3) (3 * (deSitterRadius Λ) ^ 2)
        (deSitterRadius Λ) := by
      convert hasDerivAt_pow 3 (deSitterRadius Λ) using 1
    have hm := hcube.const_mul ((4 / 3 : ℝ) * Real.pi)
    unfold deSitterVolume
    convert hm using 1
    ring
  have hdS : HasDerivAt
      (fun r : ℝ => BlackHole.jacobsonEta pc * (4 * Real.pi * r ^ 2) * pc.kB)
      (2 * Real.pi * pc.c ^ 3 * pc.kB * deSitterRadius Λ / (pc.G * pc.ħ))
      (deSitterRadius Λ) := by
    have hsq : HasDerivAt (fun r : ℝ => r ^ 2) (2 * deSitterRadius Λ) (deSitterRadius Λ) := by
      convert hasDerivAt_pow 2 (deSitterRadius Λ) using 1
      ring
    have hm := hsq.const_mul (BlackHole.jacobsonEta pc * (4 * Real.pi) * pc.kB)
    have hf :
        (fun r : ℝ => (BlackHole.jacobsonEta pc * (4 * Real.pi) * pc.kB) * r ^ 2) =
          fun r : ℝ => BlackHole.jacobsonEta pc * (4 * Real.pi * r ^ 2) * pc.kB := by
      funext r
      ring
    have hd :
        (BlackHole.jacobsonEta pc * (4 * Real.pi) * pc.kB) * (2 * deSitterRadius Λ) =
          2 * Real.pi * pc.c ^ 3 * pc.kB * deSitterRadius Λ / (pc.G * pc.ħ) := by
      unfold BlackHole.jacobsonEta
      field_simp [pc.hG.ne', pc.hħ.ne']
    rw [hf, hd] at hm
    exact hm
  rw [hdE.deriv, hdV.deriv, hdS.deriv, gibbonsHawkingTemp_eq_radius pc hΛ]
  unfold deSitterPressure
  have hwork :
      (-Λ * pc.c ^ 4 / (8 * Real.pi * pc.G)) * (4 * Real.pi * (deSitterRadius Λ) ^ 2) =
        -3 * pc.c ^ 4 / (2 * pc.G) := by
    rw [hrH_sq]
    field_simp [pc.hG.ne', Real.pi_pos.ne', hΛ.ne']
    ring
  rw [hwork]
  field_simp [pc.hG.ne', pc.hc.ne', pc.hħ.ne', pc.hkB.ne', Real.pi_pos.ne', hrH_pos.ne']
  ring

/-- Gibbons–Hawking radiation field at `Λ > 0` as a `Unification.Landauer.ThermalBath`. -/
noncomputable def gibbonsHawkingBath (pc : BlackHole.PhysicalConstants) (Λ : ℝ) (hΛ : 0 < Λ) :
    Landauer.ThermalBath where
  k := pc.kB
  T := gibbonsHawkingTemp pc Λ
  hk := pc.hkB
  hT := gibbonsHawkingTemp_pos pc hΛ

theorem gibbonsHawkingBath_kT (pc : BlackHole.PhysicalConstants) {Λ : ℝ} (hΛ : 0 < Λ) :
    (gibbonsHawkingBath pc Λ hΛ).kT = pc.kB * gibbonsHawkingTemp pc Λ :=
  rfl

set_option maxHeartbeats 600000 in
theorem hasDerivAt_gibbonsHawkingHeatOfBits (pc : BlackHole.PhysicalConstants) {Λ : ℝ}
    (hΛ : 0 < Λ) :
    HasDerivAt (gibbonsHawkingHeatOfBits pc Λ)
      (pc.kB * gibbonsHawkingTemp pc Λ * Real.log 2) (deSitterBits pc Λ) := by
  have hlin : HasDerivAt (fun N : ℝ => N * (pc.kB * Real.log 2))
      (pc.kB * Real.log 2) (deSitterBits pc Λ) := by
    simpa only [id_eq, one_mul] using
      (hasDerivAt_id (deSitterBits pc Λ)).mul_const (pc.kB * Real.log 2)
  have hval : deSitterBits pc Λ * (pc.kB * Real.log 2) = deSitterEntropy pc Λ := by
    unfold deSitterBits
    exact div_mul_cancel₀ _ (mul_pos pc.hkB (Real.log_pos one_lt_two)).ne'
  have hcomp : HasDerivAt (gibbonsHawkingHeatOfBits pc Λ)
      ((pc.kB * Real.log 2) • gibbonsHawkingTemp pc Λ) (deSitterBits pc Λ) :=
    (deSitter_first_law_hasDerivAt pc hΛ).scomp_of_eq (deSitterBits pc Λ) hlin hval.symm
  refine hcomp.congr_deriv ?_
  rw [smul_eq_mul]
  ring

set_option maxHeartbeats 600000 in
theorem hasDerivAt_deSitterEnergyOfBits (pc : BlackHole.PhysicalConstants) {Λ : ℝ}
    (hΛ : 0 < Λ) :
    HasDerivAt (deSitterEnergyOfBits pc)
      ((pc.kB * gibbonsHawkingTemp pc Λ * Real.log 2) / 2) (deSitterBits pc Λ) := by
  have hlin : HasDerivAt (fun N : ℝ => N * (pc.kB * Real.log 2))
      (pc.kB * Real.log 2) (deSitterBits pc Λ) := by
    simpa only [id_eq, one_mul] using
      (hasDerivAt_id (deSitterBits pc Λ)).mul_const (pc.kB * Real.log 2)
  have hval : deSitterBits pc Λ * (pc.kB * Real.log 2) = deSitterEntropy pc Λ := by
    unfold deSitterBits
    exact div_mul_cancel₀ _ (mul_pos pc.hkB (Real.log_pos one_lt_two)).ne'
  have hcomp : HasDerivAt (deSitterEnergyOfBits pc)
      ((pc.kB * Real.log 2) • (gibbonsHawkingTemp pc Λ / 2)) (deSitterBits pc Λ) :=
    (hasDerivAt_deSitterEnergyOfEntropy pc hΛ).scomp_of_eq (deSitterBits pc Λ) hlin hval.symm
  refine hcomp.congr_deriv ?_
  rw [smul_eq_mul]
  ring

/-- A single-bit erasure process coupled to `gibbonsHawkingBath` delivering heat equal to the
    exact Gibbons–Hawking per-bit horizon heat `dQ_GH / dN = k_B T_GH ln 2`. -/
noncomputable def deSitterBitErasure (pc : BlackHole.PhysicalConstants) (Λ : ℝ) (hΛ : 0 < Λ)
    (b₀ : Bool) : Landauer.ThermodynamicProcess (Ω := Bool) (gibbonsHawkingBath pc Λ hΛ) where
  initial := Landauer.ProbDist.uniformBit
  final := Landauer.ProbDist.pointMass b₀
  heat := deriv (gibbonsHawkingHeatOfBits pc Λ) (deSitterBits pc Λ)
  second_law := by
    rw [(hasDerivAt_gibbonsHawkingHeatOfBits pc hΛ).deriv]
    rw [Landauer.gibbsEntropy_pointMass, Landauer.gibbsEntropy_uniformBit]
    dsimp only [Landauer.ThermalBath.entropyChange, gibbonsHawkingBath]
    have hT : gibbonsHawkingTemp pc Λ ≠ 0 := (gibbonsHawkingTemp_pos pc hΛ).ne'
    have hzero :
        (0 : ℝ) - pc.kB * Real.log 2 +
          (pc.kB * gibbonsHawkingTemp pc Λ * Real.log 2) / gibbonsHawkingTemp pc Λ = 0 := by
      field_simp [hT]
      ring
    linarith

/-- (C2, main equilibrium bit-heat theorem) **Gibbons–Hawking equilibrium horizon heat per bit
    `dQ_GH/dN_dS|_Λ = k_B T_GH ln 2`:**
    1. At fixed `Λ > 0`, `HasDerivAt (gibbonsHawkingHeatOfBits pc Λ) (k_B T_GH ln 2) N_dS`,
       while along varying-`Λ` vacua `HasDerivAt (deSitterEnergyOfBits pc) (k_B T_GH ln 2 / 2) N_dS`.
    2. For every reference state `b₀ : Bool`, `deSitterBitErasure pc Λ hΛ b₀` realises an ideal
       one-bit erasure at `T_GH` (`Landauer.landauer_bit_erasure` with equality and zero excess
       entropy production). -/
theorem deSitter_evaporation_at_landauer_bound (pc : BlackHole.PhysicalConstants) {Λ : ℝ}
    (hΛ : 0 < Λ) :
    HasDerivAt (gibbonsHawkingHeatOfBits pc Λ)
      (pc.kB * gibbonsHawkingTemp pc Λ * Real.log 2) (deSitterBits pc Λ) ∧
    HasDerivAt (deSitterEnergyOfBits pc)
      ((pc.kB * gibbonsHawkingTemp pc Λ * Real.log 2) / 2) (deSitterBits pc Λ) ∧
    ∀ b₀ : Bool,
      let proc := deSitterBitErasure pc Λ hΛ b₀
      (gibbonsHawkingBath pc Λ hΛ).kT * Real.log 2 ≤ proc.heat ∧
      proc.heat = (gibbonsHawkingBath pc Λ hΛ).kT * Real.log 2 ∧
      Landauer.gibbsEntropy (gibbonsHawkingBath pc Λ hΛ).k proc.final -
        Landauer.gibbsEntropy (gibbonsHawkingBath pc Λ hΛ).k proc.initial +
        (gibbonsHawkingBath pc Λ hΛ).entropyChange proc.heat = 0 := by
  have hdQ := hasDerivAt_gibbonsHawkingHeatOfBits pc hΛ
  have hdE := hasDerivAt_deSitterEnergyOfBits pc hΛ
  refine ⟨hdQ, hdE, fun b₀ => ?_⟩
  have hheat :
      (deSitterBitErasure pc Λ hΛ b₀).heat =
        (gibbonsHawkingBath pc Λ hΛ).kT * Real.log 2 := by
    change deriv (gibbonsHawkingHeatOfBits pc Λ) (deSitterBits pc Λ) =
      (gibbonsHawkingBath pc Λ hΛ).kT * Real.log 2
    rw [hdQ.deriv, gibbonsHawkingBath_kT]
  refine ⟨Landauer.landauer_bit_erasure (deSitterBitErasure pc Λ hΛ b₀) b₀ rfl rfl,
    hheat, ?_⟩
  change Landauer.gibbsEntropy (gibbonsHawkingBath pc Λ hΛ).k (Landauer.ProbDist.pointMass b₀) -
      Landauer.gibbsEntropy (gibbonsHawkingBath pc Λ hΛ).k Landauer.ProbDist.uniformBit +
      (gibbonsHawkingBath pc Λ hΛ).entropyChange
        (deriv (gibbonsHawkingHeatOfBits pc Λ) (deSitterBits pc Λ)) = 0
  rw [hdQ.deriv, Landauer.gibbsEntropy_pointMass, Landauer.gibbsEntropy_uniformBit]
  dsimp only [Landauer.ThermalBath.entropyChange, gibbonsHawkingBath]
  have hT : gibbonsHawkingTemp pc Λ ≠ 0 := (gibbonsHawkingTemp_pos pc hΛ).ne'
  field_simp [hT]
  ring

/-- (C2, Bekenstein–Hawking cosmic capacity cap via `Unification.Registration`)
    For any `Registration.Registrar` operating at `reg.kT = k_B T_GH(Λ)` (`Λ > 0`) and any
    finite record `R : Registration.Record Cell`:
    1. Exceeding `N_dS(Λ)` bits forces both Gibbs bit entropy `> S_dS(Λ)` and dissipated
       registration heat strictly exceeding the **full** Misner–Sharp energy `E_dS(r_H)`
       (factor `1` from `deSitter_smarr`, contrasting with `M c² / 2` in Schwarzschild).
    2. Contrapositively, any record written within `reg.recordHeat R ≤ E_dS(r_H)` obeys
       `R.card ≤ N_dS(Λ)`. -/
theorem deSitter_capacity_cap {Cell : Type*} (pc : BlackHole.PhysicalConstants) {Λ : ℝ}
    (hΛ : 0 < Λ) (reg : Registration.Registrar Cell)
    (hTemp : reg.kT = pc.kB * gibbonsHawkingTemp pc Λ)
    (R : Registration.Record Cell) :
    (deSitterBits pc Λ < (R.card : ℝ) →
      deSitterEntropy pc Λ < (R.card : ℝ) * (pc.kB * Real.log 2) ∧
      deSitterEnergy pc (deSitterRadius Λ) < reg.recordHeat R) ∧
    (reg.recordHeat R ≤ deSitterEnergy pc (deSitterRadius Λ) →
      (R.card : ℝ) ≤ deSitterBits pc Λ) := by
  have hklog : 0 < pc.kB * Real.log 2 := mul_pos pc.hkB (Real.log_pos one_lt_two)
  have hT : 0 < gibbonsHawkingTemp pc Λ := gibbonsHawkingTemp_pos pc hΛ
  have hsmarr := deSitter_smarr pc hΛ
  have hlandauer :
      (R.card : ℝ) * (pc.kB * gibbonsHawkingTemp pc Λ * Real.log 2) ≤ reg.recordHeat R := by
    simpa [hTemp] using reg.recordHeat_ge_card_mul_landauer R
  have hcap_imp :
      deSitterBits pc Λ < (R.card : ℝ) →
        deSitterEntropy pc Λ < (R.card : ℝ) * (pc.kB * Real.log 2) ∧
        deSitterEnergy pc (deSitterRadius Λ) < reg.recordHeat R := by
    intro hgt
    have hent : deSitterEntropy pc Λ < (R.card : ℝ) * (pc.kB * Real.log 2) := by
      unfold deSitterBits at hgt
      exact (div_lt_iff₀ hklog).mp hgt
    have hheat : deSitterEnergy pc (deSitterRadius Λ) < reg.recordHeat R := by
      have hmul : gibbonsHawkingTemp pc Λ * deSitterEntropy pc Λ <
          gibbonsHawkingTemp pc Λ * ((R.card : ℝ) * (pc.kB * Real.log 2)) :=
        mul_lt_mul_of_pos_left hent hT
      have heq : gibbonsHawkingTemp pc Λ * ((R.card : ℝ) * (pc.kB * Real.log 2)) =
          (R.card : ℝ) * (pc.kB * gibbonsHawkingTemp pc Λ * Real.log 2) := by ring
      linarith
    exact ⟨hent, hheat⟩
  refine ⟨hcap_imp, fun hbudget => ?_⟩
  by_contra hnot
  push Not at hnot
  have hlt := (hcap_imp hnot).2
  linarith

/-! ### Part C3: Apparent-Horizon Registration Heat ⇔ Friedmann Dynamics & Emergent Λ -/

/-- Kinematic and matter-content history of an expanding spatially flat FLRW universe
    (Friedmann 1922, Z. Phys. 10:377), prior to imposing Einstein/Friedmann field equations. -/
structure FLRWHistory (pc : BlackHole.PhysicalConstants) where
  /-- Cosmic Hubble parameter `H(t) = a'(t) / a(t)`. -/
  H : ℝ → ℝ
  /-- Strict expansion `H(t) > 0` for all cosmic times `t`. -/
  hH_pos : ∀ t : ℝ, 0 < H t
  /-- Time derivative `H'(t)` of the Hubble parameter. -/
  H' : ℝ → ℝ
  /-- Differentiability of `H` with derivative `H'(t)` at every `t : ℝ`. -/
  hH_deriv : ∀ t : ℝ, HasDerivAt H (H' t) t
  /-- Comoving relativistic matter mass-density `ρ(t)` (energy density `ρ c²`, Friedmann 1922). -/
  ρ : ℝ → ℝ
  /-- Isotropic relativistic fluid pressure `p(t)` (Friedmann 1922). -/
  p : ℝ → ℝ

/-- Apparent-horizon radius `r_A(t) = c / H(t)` of a spatially flat FLRW universe
    (Bak & Rey 2000; Cai & Kim 2005, JHEP 02:050). -/
noncomputable def apparentRadius {pc : BlackHole.PhysicalConstants}
    (U : FLRWHistory pc) (t : ℝ) : ℝ :=
  pc.c / U.H t

/-- Apparent-horizon area `A_A(t) = 4 π r_A(t)²` (Cai & Kim 2005). -/
noncomputable def apparentArea {pc : BlackHole.PhysicalConstants}
    (U : FLRWHistory pc) (t : ℝ) : ℝ :=
  4 * Real.pi * (apparentRadius U t) ^ 2

/-- Cai–Kim apparent-horizon temperature `T_A(t) = ħ H(t) / (2 π k_B)`
    (Cai & Kim 2005, JHEP 02:050; Padmanabhan 2010, Rep. Prog. Phys. 73:046901). -/
noncomputable def apparentTemp {pc : BlackHole.PhysicalConstants}
    (U : FLRWHistory pc) (t : ℝ) : ℝ :=
  pc.ħ * U.H t / (2 * Real.pi * pc.kB)

theorem apparentRadius_pos {pc : BlackHole.PhysicalConstants}
    (U : FLRWHistory pc) (t : ℝ) :
    0 < apparentRadius U t :=
  div_pos pc.hc (U.hH_pos t)

theorem apparentArea_eq {pc : BlackHole.PhysicalConstants}
    (U : FLRWHistory pc) (t : ℝ) :
    apparentArea U t = 4 * Real.pi * pc.c ^ 2 / (U.H t) ^ 2 := by
  unfold apparentArea apparentRadius
  field_simp [(U.hH_pos t).ne']

theorem apparentTemp_pos {pc : BlackHole.PhysicalConstants}
    (U : FLRWHistory pc) (t : ℝ) :
    0 < apparentTemp U t := by
  unfold apparentTemp
  have hH := U.hH_pos t
  have hħ := pc.hħ
  have hkB := pc.hkB
  have hpi := Real.pi_pos
  positivity

theorem apparentTemp_eq_radius {pc : BlackHole.PhysicalConstants}
    (U : FLRWHistory pc) (t : ℝ) :
    apparentTemp U t = pc.ħ * pc.c / (2 * Real.pi * pc.kB * apparentRadius U t) := by
  unfold apparentTemp apparentRadius
  field_simp [pc.hc.ne', pc.hkB.ne', Real.pi_pos.ne', (U.hH_pos t).ne']

/-- Instantaneous apparent-horizon thermal reservoir `apparentBath U t`
    (Cai & Kim 2005). -/
noncomputable def apparentBath {pc : BlackHole.PhysicalConstants}
    (U : FLRWHistory pc) (t : ℝ) : Landauer.ThermalBath where
  k := pc.kB
  T := apparentTemp U t
  hk := pc.hkB
  hT := apparentTemp_pos U t

/-- Apparent-horizon Bekenstein–Hawking bit count `N_A(t) = η A_A(t) / ln 2`
    (Cai & Kim 2005; Padmanabhan 2010). -/
noncomputable def apparentBits {pc : BlackHole.PhysicalConstants}
    (U : FLRWHistory pc) (t : ℝ) : ℝ :=
  BlackHole.jacobsonEta pc * apparentArea U t / Real.log 2

theorem apparentBits_eq {pc : BlackHole.PhysicalConstants}
    (U : FLRWHistory pc) (t : ℝ) :
    apparentBits U t =
      Real.pi * pc.c ^ 5 / (pc.G * pc.ħ * (U.H t) ^ 2 * Real.log 2) := by
  unfold apparentBits BlackHole.jacobsonEta
  rw [apparentArea_eq]
  have hG := pc.hG.ne'
  have hħ := pc.hħ.ne'
  have hH := (U.hH_pos t).ne'
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hG, hħ, hH, hlog]

/-- (C3) Exact time derivative of the apparent-horizon bit count:
    `dN_A / dt = -2 π c⁵ H'(t) / (G ħ H(t)³ ln 2)`. -/
theorem hasDerivAt_apparentBits {pc : BlackHole.PhysicalConstants}
    (U : FLRWHistory pc) (t : ℝ) :
    HasDerivAt (apparentBits U)
      (-2 * Real.pi * pc.c ^ 5 * U.H' t / (pc.G * pc.ħ * (U.H t) ^ 3 * Real.log 2)) t := by
  set C := Real.pi * pc.c ^ 5 / (pc.G * pc.ħ * Real.log 2)
  have hfun : apparentBits U = fun s : ℝ => C * ((U.H s) ^ 2)⁻¹ := by
    funext s
    rw [apparentBits_eq]
    unfold C
    ring
  rw [hfun]
  have hH_ne : U.H t ≠ 0 := (U.hH_pos t).ne'
  have hsq : HasDerivAt (fun s : ℝ => (U.H s) ^ 2) (2 * U.H t * U.H' t) t := by
    convert (U.hH_deriv t).pow 2 using 1
    ring
  have hinv : HasDerivAt (fun s : ℝ => ((U.H s) ^ 2)⁻¹)
      (-(2 * U.H t * U.H' t) / ((U.H t) ^ 2) ^ 2) t :=
    hsq.inv (pow_ne_zero 2 hH_ne)
  have hmul := hinv.const_mul C
  have hval :
      C * (-(2 * U.H t * U.H' t) / ((U.H t) ^ 2) ^ 2) =
        -2 * Real.pi * pc.c ^ 5 * U.H' t / (pc.G * pc.ħ * (U.H t) ^ 3 * Real.log 2) := by
    unfold C
    have hG := pc.hG.ne'
    have hħ := pc.hħ.ne'
    have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    field_simp [hG, hħ, hH_ne, hlog]
  rw [hval] at hmul
  exact hmul

/-- Outward Misner–Sharp matter-energy flux `dQ/dt = A_A(t) (ρ c² + p) c` across the apparent
    horizon of a spatially flat FLRW universe (Cai & Kim 2005, JHEP 02:050, Eq. 2.12). -/
noncomputable def apparentHeatFlux {pc : BlackHole.PhysicalConstants}
    (U : FLRWHistory pc) (t : ℝ) : ℝ :=
  apparentArea U t * (U.ρ t * pc.c ^ 2 + U.p t) * pc.c

theorem apparentHeatFlux_eq {pc : BlackHole.PhysicalConstants}
    (U : FLRWHistory pc) (t : ℝ) :
    apparentHeatFlux U t =
      4 * Real.pi * pc.c ^ 5 * (U.ρ t + U.p t / pc.c ^ 2) / (U.H t) ^ 2 := by
  unfold apparentHeatFlux
  rw [apparentArea_eq]
  field_simp [pc.hc.ne', (U.hH_pos t).ne']

/-- (C3) Instantaneous Landauer registration heat rate at `reg.kT = (apparentBath U t).kT`:
    `ħ` and `ln 2` cancel identically, leaving `-c⁵ H'(t) / (G H(t)²)`. -/
theorem apparent_registration_heat_rate_eq {Cell : Type*} {pc : BlackHole.PhysicalConstants}
    (U : FLRWHistory pc) (t : ℝ) (reg : Registration.Registrar Cell)
    (hTemp : reg.kT = (apparentBath U t).kT) :
    reg.minHeat (deriv (apparentBits U) t) =
      -pc.c ^ 5 * U.H' t / (pc.G * (U.H t) ^ 2) := by
  unfold Registration.Registrar.minHeat
  rw [(hasDerivAt_apparentBits U t).deriv, hTemp]
  dsimp only [apparentBath, Landauer.ThermalBath.kT, apparentTemp]
  have hG := pc.hG.ne'
  have hħ := pc.hħ.ne'
  have hkB := pc.hkB.ne'
  have hpi := Real.pi_pos.ne'
  have hH := (U.hH_pos t).ne'
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hG, hħ, hkB, hpi, hH, hlog]

/-- (C3, main two-way equivalence) **Apparent-horizon Landauer registration balance is
    equivalent to the dynamical Friedmann–Raychaudhuri equation**
    (Cai & Kim 2005; Padmanabhan 2010):
    `apparentHeatFlux U t = reg.minHeat (deriv (apparentBits U) t)` holds **if and only if**
    `U.H' t = -4 π G (U.ρ t + U.p t / c²)`. -/
theorem apparent_registration_iff_friedmann_raychaudhuri {Cell : Type*}
    {pc : BlackHole.PhysicalConstants} (U : FLRWHistory pc) (t : ℝ)
    (reg : Registration.Registrar Cell)
    (hTemp : reg.kT = (apparentBath U t).kT) :
    apparentHeatFlux U t = reg.minHeat (deriv (apparentBits U) t) ↔
      U.H' t = -4 * Real.pi * pc.G * (U.ρ t + U.p t / pc.c ^ 2) := by
  rw [apparentHeatFlux_eq, apparent_registration_heat_rate_eq U t reg hTemp]
  set K : ℝ := pc.c ^ 5 / (pc.G * (U.H t) ^ 2)
  have hK_pos : 0 < K := by
    unfold K
    have hc := pc.hc
    have hG := pc.hG
    have hH := U.hH_pos t
    positivity
  have hlhs :
      4 * Real.pi * pc.c ^ 5 * (U.ρ t + U.p t / pc.c ^ 2) / (U.H t) ^ 2 =
        K * (4 * Real.pi * pc.G * (U.ρ t + U.p t / pc.c ^ 2)) := by
    unfold K
    field_simp [pc.hG.ne', (U.hH_pos t).ne']
  have hrhs :
      -pc.c ^ 5 * U.H' t / (pc.G * (U.H t) ^ 2) = K * (-U.H' t) := by
    unfold K
    ring
  rw [hlhs, hrhs, mul_right_inj' hK_pos.ne']
  constructor <;> (intro h; linarith)

/-- An expanding FLRW history obeying local relativistic energy conservation (fluid continuity)
    `ρ'(t) + 3 H(t) (ρ(t) + p(t) / c²) = 0` (Einstein 1917; Friedmann 1922). -/
structure ConservedFLRW (pc : BlackHole.PhysicalConstants) extends FLRWHistory pc where
  /-- Time derivative `ρ'(t)` of the comoving mass-density `ρ(t)`. -/
  ρ' : ℝ → ℝ
  /-- Differentiability of `ρ` with derivative `ρ'(t)` at every `t : ℝ`. -/
  hρ_deriv : ∀ t : ℝ, HasDerivAt ρ (ρ' t) t
  /-- Relativistic fluid continuity `∇_a T^{a0} = 0` in FLRW coordinates:
      `ρ'(t) + 3 H(t) (ρ(t) + p(t) / c²) = 0` (Friedmann 1922). -/
  continuity : ∀ t : ℝ, ρ' t + 3 * H t * (ρ t + p t / pc.c ^ 2) = 0

/-- Friedmann conserved combination `F(t) = H(t)² - (8 π G / 3) ρ(t)`. -/
noncomputable def friedmannInvariant {pc : BlackHole.PhysicalConstants}
    (U : ConservedFLRW pc) (t : ℝ) : ℝ :=
  (U.H t) ^ 2 - (8 * Real.pi * pc.G / 3) * U.ρ t

/-- (C3) Under apparent-horizon registration balance and fluid continuity,
    `friedmannInvariant U` has zero derivative at every `t : ℝ`. -/
theorem hasDerivAt_friedmannInvariant {Cell : Type*} {pc : BlackHole.PhysicalConstants}
    (U : ConservedFLRW pc)
    (reg : ℝ → Registration.Registrar Cell)
    (hTemp : ∀ t : ℝ, (reg t).kT = (apparentBath U.toFLRWHistory t).kT)
    (hBalance : ∀ t : ℝ,
      apparentHeatFlux U.toFLRWHistory t =
        (reg t).minHeat (deriv (apparentBits U.toFLRWHistory) t))
    (t : ℝ) :
    HasDerivAt (friedmannInvariant U) 0 t := by
  have hRay : U.H' t = -4 * Real.pi * pc.G * (U.ρ t + U.p t / pc.c ^ 2) :=
    (apparent_registration_iff_friedmann_raychaudhuri U.toFLRWHistory t (reg t) (hTemp t)).mp
      (hBalance t)
  have hρ_eq : U.ρ' t = -3 * U.H t * (U.ρ t + U.p t / pc.c ^ 2) := by
    linarith [U.continuity t]
  have hHsq : HasDerivAt (fun s : ℝ => (U.H s) ^ 2) (2 * U.H t * U.H' t) t := by
    convert (U.hH_deriv t).pow 2 using 1
    ring
  have hρ := (U.hρ_deriv t).const_mul (8 * Real.pi * pc.G / 3)
  have hsub : HasDerivAt (friedmannInvariant U)
      (2 * U.H t * U.H' t - (8 * Real.pi * pc.G / 3) * U.ρ' t) t :=
    hHsq.sub hρ
  have hzero : 2 * U.H t * U.H' t - (8 * Real.pi * pc.G / 3) * U.ρ' t = 0 := by
    rw [hRay, hρ_eq]
    ring
  rw [hzero] at hsub
  exact hsub

/-- (C3, main emergent-`Λ` theorem) **First Friedmann equation with unique emergent `Λ`:**
    Given apparent-horizon Landauer registration balance at every cosmic time `t` and fluid
    continuity, there exists a **unique** integration constant `Λ : ℝ` such that
    `H(t)² = (8 π G / 3) ρ(t) + Λ c² / 3` for all `t : ℝ` (Cai & Kim 2005; Padmanabhan 2010,
    parallel to `Jacobson.jacobson_einstein_equation`). -/
theorem friedmann_first_equation_of_registration_and_continuity {Cell : Type*}
    {pc : BlackHole.PhysicalConstants} (U : ConservedFLRW pc)
    (reg : ℝ → Registration.Registrar Cell)
    (hTemp : ∀ t : ℝ, (reg t).kT = (apparentBath U.toFLRWHistory t).kT)
    (hBalance : ∀ t : ℝ,
      apparentHeatFlux U.toFLRWHistory t =
        (reg t).minHeat (deriv (apparentBits U.toFLRWHistory) t)) :
    ∃! Λ : ℝ, ∀ t : ℝ,
      (U.H t) ^ 2 = (8 * Real.pi * pc.G / 3) * U.ρ t + Λ * pc.c ^ 2 / 3 := by
  have hderiv : ∀ t : ℝ, HasDerivAt (friedmannInvariant U) 0 t :=
    hasDerivAt_friedmannInvariant U reg hTemp hBalance
  have hdiff : Differentiable ℝ (friedmannInvariant U) :=
    fun t => (hderiv t).differentiableAt
  have hd0 : ∀ t : ℝ, deriv (friedmannInvariant U) t = 0 :=
    fun t => (hderiv t).deriv
  have hconst : ∀ t : ℝ, friedmannInvariant U t = friedmannInvariant U 0 :=
    fun t => is_const_of_deriv_eq_zero hdiff hd0 t 0
  have hc_ne : pc.c ≠ 0 := pc.hc.ne'
  have hc2 : pc.c ^ 2 ≠ 0 := pow_ne_zero 2 hc_ne
  refine ⟨3 * friedmannInvariant U 0 / pc.c ^ 2, ?_, ?_⟩
  · intro t
    have ht := hconst t
    unfold friedmannInvariant at ht
    have hΛ : (3 * friedmannInvariant U 0 / pc.c ^ 2) * pc.c ^ 2 / 3 =
        friedmannInvariant U 0 := by
      field_simp [hc_ne]
    rw [hΛ]
    unfold friedmannInvariant
    linarith
  · intro Λ' hΛ'
    have h0 := hΛ' 0
    rw [eq_div_iff hc2]
    unfold friedmannInvariant
    linarith

/-- (C3, vacuum closure back to C1–C2) **Vacuum FLRW registration balance recovers exact
    de Sitter space:** when `ρ = 0` and `p = 0`, `H(t) = H(0)` is constant, the emergent
    cosmological constant is `Λ = 3 (H(0) / c)² > 0`, and `deSitterHubble pc Λ = H(0)`,
    `apparentRadius U t = deSitterRadius Λ`, `apparentTemp U t = gibbonsHawkingTemp pc Λ`,
    and `apparentBits U t = deSitterBits pc Λ`. -/
theorem vacuum_flrw_recovers_deSitter {Cell : Type*} {pc : BlackHole.PhysicalConstants}
    (U : ConservedFLRW pc)
    (reg : ℝ → Registration.Registrar Cell)
    (hTemp : ∀ t : ℝ, (reg t).kT = (apparentBath U.toFLRWHistory t).kT)
    (hBalance : ∀ t : ℝ,
      apparentHeatFlux U.toFLRWHistory t =
        (reg t).minHeat (deriv (apparentBits U.toFLRWHistory) t))
    (hρ : ∀ t : ℝ, U.ρ t = 0) (hp : ∀ t : ℝ, U.p t = 0) :
    let Λ := 3 * (U.H 0 / pc.c) ^ 2
    0 < Λ ∧
    deSitterHubble pc Λ = U.H 0 ∧
    (∀ t : ℝ, U.H t = U.H 0) ∧
    (∀ t : ℝ, apparentRadius U.toFLRWHistory t = deSitterRadius Λ) ∧
    (∀ t : ℝ, apparentTemp U.toFLRWHistory t = gibbonsHawkingTemp pc Λ) ∧
    (∀ t : ℝ, apparentBits U.toFLRWHistory t = deSitterBits pc Λ) := by
  dsimp only
  set Λ := 3 * (U.H 0 / pc.c) ^ 2
  have hH0 : 0 < U.H 0 := U.hH_pos 0
  have hc : 0 < pc.c := pc.hc
  have hΛ_pos : 0 < Λ := by
    unfold Λ
    positivity
  have hH_zero_deriv : ∀ t : ℝ, HasDerivAt U.H 0 t := by
    intro t
    have hRay :=
      (apparent_registration_iff_friedmann_raychaudhuri U.toFLRWHistory t (reg t) (hTemp t)).mp
        (hBalance t)
    rw [hρ t, hp t] at hRay
    have h0 : U.H' t = 0 := by
      rw [hRay]
      ring
    simpa [h0] using U.hH_deriv t
  have hH_const : ∀ t : ℝ, U.H t = U.H 0 := fun t =>
    is_const_of_deriv_eq_zero (fun s => (hH_zero_deriv s).differentiableAt)
      (fun s => (hH_zero_deriv s).deriv) t 0
  have hHubble : deSitterHubble pc Λ = U.H 0 := by
    unfold deSitterHubble Λ
    have hdiv : 3 * (U.H 0 / pc.c) ^ 2 / 3 = (U.H 0 / pc.c) ^ 2 := by ring
    rw [hdiv, Real.sqrt_sq (div_pos hH0 hc).le, mul_div_cancel₀ _ hc.ne']
  have hRad : ∀ t : ℝ, apparentRadius U.toFLRWHistory t = deSitterRadius Λ := by
    intro t
    unfold apparentRadius
    rw [hH_const t, deSitterRadius_eq_c_div_hubble pc hΛ_pos, hHubble]
  have hTempEq : ∀ t : ℝ, apparentTemp U.toFLRWHistory t = gibbonsHawkingTemp pc Λ := by
    intro t
    unfold apparentTemp gibbonsHawkingTemp
    rw [hH_const t, hHubble]
  have hBitsEq : ∀ t : ℝ, apparentBits U.toFLRWHistory t = deSitterBits pc Λ := by
    intro t
    unfold apparentBits deSitterBits deSitterEntropy apparentArea deSitterArea
    rw [hRad t]
    have hkB := pc.hkB.ne'
    have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    field_simp [hkB, hlog]
  exact ⟨hΛ_pos, hHubble, hH_const, hRad, hTempEq, hBitsEq⟩

/-! ### Part C4: Holographic Reynolds Bound on Turbulent Wholes (K41 cell count) -/

/-- A 3D turbulent whole satisfying `Hinge.H1` whose finite spacetime record fits within the
    Bekenstein–Hawking bit capacity `deSitterBits pc Λ` of a causal de Sitter static patch
    (Bousso 1999, JHEP 07:004, covariant entropy / D-bound; Hinge Hypothesis `H1`).

    The holographic cap enters explicitly as the field `record_le_cosmic_cap`; downstream
    theorems are pure mathematical consequences of `H1` + `record_le_cosmic_cap`. -/
structure CosmicBoundedWhole (Cell : Type*) (pc : BlackHole.PhysicalConstants) (Λ : ℝ) where
  /-- Positivity of the cosmological constant `Λ > 0`. -/
  hΛ : 0 < Λ
  /-- Underlying truncated 3D Navier–Stokes flow, Kolmogorov scaling, and spacetime record. -/
  flow : Hinge.Flow Cell
  /-- Hinge Hypothesis `H1`: active 3D closed triad sector + Kolmogorov cell resolution. -/
  h1 : Hinge.H1 flow
  /-- Cosmic holographic capacity hypothesis (Bousso 1999; Gibbons & Hawking 1977):
      the number of elementary cells registered in the static patch does not exceed
      `N_dS(Λ) = S_dS(Λ) / (k_B ln 2)`. -/
  record_le_cosmic_cap : (flow.record.card : ℝ) ≤ deSitterBits pc Λ

/-- Construct a `CosmicBoundedWhole` directly from `deSitter_capacity_cap` whenever the
    flow's record is registered at `T_GH(Λ)` within the Misner–Sharp energy budget `E_dS`. -/
def CosmicBoundedWhole.of_heat_budget {Cell : Type*} (pc : BlackHole.PhysicalConstants)
    {Λ : ℝ} (hΛ : 0 < Λ) (flow : Hinge.Flow Cell) (h1 : Hinge.H1 flow)
    (reg : Registration.Registrar Cell) (hTemp : reg.kT = pc.kB * gibbonsHawkingTemp pc Λ)
    (hBudget : reg.recordHeat flow.record ≤ deSitterEnergy pc (deSitterRadius Λ)) :
    CosmicBoundedWhole Cell pc Λ where
  hΛ := hΛ
  flow := flow
  h1 := h1
  record_le_cosmic_cap :=
    (deSitter_capacity_cap pc hΛ reg hTemp flow.record).2 hBudget

/-- Maximum Reynolds number `Re_max(Λ) = N_dS(Λ)^(4/9)` admissible for an `H1` turbulent
    whole registered inside a de Sitter static patch at cosmological constant `Λ > 0`. -/
noncomputable def maxCosmicRe (pc : BlackHole.PhysicalConstants) (Λ : ℝ) : ℝ :=
  (deSitterBits pc Λ) ^ ((4 : ℝ) / 9)

theorem maxCosmicRe_pos (pc : BlackHole.PhysicalConstants) {Λ : ℝ} (hΛ : 0 < Λ) :
    0 < maxCosmicRe pc Λ :=
  Real.rpow_pos_of_pos (deSitterBits_pos pc hΛ) _

theorem maxCosmicRe_eq (pc : BlackHole.PhysicalConstants) {Λ : ℝ} (hΛ : 0 < Λ) :
    maxCosmicRe pc Λ =
      (3 * Real.pi * pc.c ^ 3 / (pc.G * pc.ħ * Λ * Real.log 2)) ^ ((4 : ℝ) / 9) := by
  unfold maxCosmicRe
  rw [deSitterBits_eq pc hΛ]

/-- (C4, main holographic Reynolds bound) **Cosmic holographic Reynolds cap on turbulent wholes:**
    For any `W : CosmicBoundedWhole Cell pc Λ`:
    1. `W.flow.scaling.Re ^ (9/4) ≤ deSitterBits pc Λ`,
    2. `W.flow.scaling.Re ≤ maxCosmicRe pc Λ = (3 π c³ / (G ħ Λ ln 2)) ^ (4/9)`,
    3. `W.flow` retains nonvanishing 3D Navier–Stokes triangle content (`separatingTest ≠ 0`). -/
theorem cosmic_turbulence_reynolds_cap {Cell : Type*} {pc : BlackHole.PhysicalConstants}
    {Λ : ℝ} (W : CosmicBoundedWhole Cell pc Λ) :
    W.flow.scaling.Re ^ ((9 : ℝ) / 4) ≤ deSitterBits pc Λ ∧
    W.flow.scaling.Re ≤ maxCosmicRe pc Λ ∧
    maxCosmicRe pc Λ =
      (3 * Real.pi * pc.c ^ 3 / (pc.G * pc.ħ * Λ * Real.log 2)) ^ ((4 : ℝ) / 9) ∧
    Whole.separatingTest
      (Triads.nsSlicesR W.flow.trunc 0)
      (Triads.nsSlicesR W.flow.trunc 1)
      (Triads.nsSlicesR W.flow.trunc 2) ≠ 0 := by
  have hRe_pos : 0 < W.flow.scaling.Re := W.flow.scaling.hRe
  have hcells : W.flow.scaling.Re ^ ((9 : ℝ) / 4) ≤ (W.flow.record.card : ℝ) :=
    Hinge.record_card_ge_re_nine_fourths W.flow.scaling.toKolmogorovScaling
      W.flow.record W.h1.record_resolves_kolmogorov
  have h94 : W.flow.scaling.Re ^ ((9 : ℝ) / 4) ≤ deSitterBits pc Λ :=
    hcells.trans W.record_le_cosmic_cap
  have hrpow :
      (W.flow.scaling.Re ^ ((9 : ℝ) / 4)) ^ ((4 : ℝ) / 9) ≤
        (deSitterBits pc Λ) ^ ((4 : ℝ) / 9) :=
    Real.rpow_le_rpow (Real.rpow_nonneg hRe_pos.le _) h94 (by norm_num)
  have hlhs : (W.flow.scaling.Re ^ ((9 : ℝ) / 4)) ^ ((4 : ℝ) / 9) = W.flow.scaling.Re := by
    rw [← Real.rpow_mul hRe_pos.le]
    have hexp : ((9 : ℝ) / 4) * ((4 : ℝ) / 9) = 1 := by norm_num
    rw [hexp, Real.rpow_one]
  rw [hlhs] at hrpow
  exact ⟨h94, hrpow, maxCosmicRe_eq pc W.hΛ, W.h1.separatingTest_ne_zero⟩

theorem deSitterBits_strictAnti_lambda (pc : BlackHole.PhysicalConstants) {Λ₁ Λ₂ : ℝ}
    (hΛ₁ : 0 < Λ₁) (hlt : Λ₁ < Λ₂) :
    deSitterBits pc Λ₂ < deSitterBits pc Λ₁ := by
  have hΛ₂ : 0 < Λ₂ := hΛ₁.trans hlt
  rw [deSitterBits_eq pc hΛ₁, deSitterBits_eq pc hΛ₂]
  set C := 3 * Real.pi * pc.c ^ 3 / (pc.G * pc.ħ * Real.log 2)
  have hG := pc.hG
  have hc := pc.hc
  have hħ := pc.hħ
  have hpi := Real.pi_pos
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC_pos : 0 < C := by positivity
  have h1 : 3 * Real.pi * pc.c ^ 3 / (pc.G * pc.ħ * Λ₁ * Real.log 2) = C / Λ₁ := by
    unfold C
    ring
  have h2 : 3 * Real.pi * pc.c ^ 3 / (pc.G * pc.ħ * Λ₂ * Real.log 2) = C / Λ₂ := by
    unfold C
    ring
  rw [h1, h2]
  exact div_lt_div_of_pos_left hC_pos hΛ₁ hlt

/-- (C4) Increasing `Λ` (shrinking the de Sitter horizon) strictly lowers the maximum
    admissible Reynolds number `maxCosmicRe pc Λ`. -/
theorem maxCosmicRe_strictAnti_lambda (pc : BlackHole.PhysicalConstants) {Λ₁ Λ₂ : ℝ}
    (hΛ₁ : 0 < Λ₁) (hlt : Λ₁ < Λ₂) :
    maxCosmicRe pc Λ₂ < maxCosmicRe pc Λ₁ := by
  have hΛ₂ : 0 < Λ₂ := hΛ₁.trans hlt
  unfold maxCosmicRe
  exact Real.rpow_lt_rpow (deSitterBits_pos pc hΛ₂).le
    (deSitterBits_strictAnti_lambda pc hΛ₁ hlt) (by norm_num)

theorem maxCosmicRe_strictAntiOn (pc : BlackHole.PhysicalConstants) :
    StrictAntiOn (maxCosmicRe pc) (Ioi 0) :=
  fun _ hΛ₁ _ _ hlt => maxCosmicRe_strictAnti_lambda pc hΛ₁ hlt

end Unification.Cosmology

-- Proof audit for every theorem declared in Unification.Cosmology
#print axioms Unification.Cosmology.deSitterRadius_pos
#print axioms Unification.Cosmology.deSitterRadius_sq
#print axioms Unification.Cosmology.deSitterHubble_pos
#print axioms Unification.Cosmology.deSitterHubble_sq
#print axioms Unification.Cosmology.deSitterRadius_eq_c_div_hubble
#print axioms Unification.Cosmology.deSitterArea_pos
#print axioms Unification.Cosmology.deSitterArea_eq
#print axioms Unification.Cosmology.one_sub_div_sq_eq
#print axioms Unification.Cosmology.one_sub_div_sq_pos
#print axioms Unification.Cosmology.one_sub_div_sq_nonneg
#print axioms Unification.Cosmology.deSitterRedshift_zero
#print axioms Unification.Cosmology.deSitterRedshift_at_horizon
#print axioms Unification.Cosmology.deSitterRedshift_nonneg
#print axioms Unification.Cosmology.deSitterRedshift_pos
#print axioms Unification.Cosmology.deSitterRedshift_pos_Ioo
#print axioms Unification.Cosmology.deSitterRedshift_le_one
#print axioms Unification.Cosmology.deSitterRedshift_sq
#print axioms Unification.Cosmology.deSitterRedshift_continuousOn
#print axioms Unification.Cosmology.deSitterRedshift_strictAntiOn
#print axioms Unification.Cosmology.deSitterRedshift_tendsto_horizon
#print axioms Unification.Cosmology.DeSitterStaticRegistrar.far_rate_bound
#print axioms Unification.Cosmology.DeSitterStaticRegistrar.count_from_reset
#print axioms Unification.Cosmology.DeSitterStaticRegistrar.writes_card_le_of_int_start
#print axioms Unification.Cosmology.deSitter_registration_stops_at_horizon
#print axioms Unification.Cosmology.deSitterTortoise_zero
#print axioms Unification.Cosmology.hasDerivAt_deSitterTortoise
#print axioms Unification.Cosmology.deSitterTortoise_deriv_eq_redshift_zpow
#print axioms Unification.Cosmology.hasDerivAt_deSitterTortoise_redshift
#print axioms Unification.Cosmology.deSitter_tortoise_integral_eq
#print axioms Unification.Cosmology.deSitterTortoise_tendsto_atTop
#print axioms Unification.Cosmology.deSitter_tortoise_integral_tendsto_atTop
#print axioms Unification.Cosmology.comovingRadius_zero
#print axioms Unification.Cosmology.hasDerivAt_comovingRadius
#print axioms Unification.Cosmology.horizonExitTime_pos
#print axioms Unification.Cosmology.comovingRadius_at_exit
#print axioms Unification.Cosmology.deSitter_horizon_is_silent_change
#print axioms Unification.Cosmology.gibbonsHawkingTemp_pos
#print axioms Unification.Cosmology.gibbonsHawkingTemp_eq_radius
#print axioms Unification.Cosmology.deSitterEntropy_pos
#print axioms Unification.Cosmology.deSitterEntropy_eq
#print axioms Unification.Cosmology.deSitterEntropy_eq_radius
#print axioms Unification.Cosmology.deSitterBits_pos
#print axioms Unification.Cosmology.deSitterBits_eq
#print axioms Unification.Cosmology.deSitter_smarr
#print axioms Unification.Cosmology.radiusOfDeSitterEntropy_eq
#print axioms Unification.Cosmology.hasDerivAt_radiusOfDeSitterEntropy
#print axioms Unification.Cosmology.hasDerivAt_deSitterEnergyOfEntropy
#print axioms Unification.Cosmology.deSitter_first_law_hasDerivAt
#print axioms Unification.Cosmology.padmanabhan_deSitter_first_law
#print axioms Unification.Cosmology.gibbonsHawkingBath_kT
#print axioms Unification.Cosmology.hasDerivAt_gibbonsHawkingHeatOfBits
#print axioms Unification.Cosmology.hasDerivAt_deSitterEnergyOfBits
#print axioms Unification.Cosmology.deSitter_evaporation_at_landauer_bound
#print axioms Unification.Cosmology.deSitter_capacity_cap
#print axioms Unification.Cosmology.apparentRadius_pos
#print axioms Unification.Cosmology.apparentArea_eq
#print axioms Unification.Cosmology.apparentTemp_pos
#print axioms Unification.Cosmology.apparentTemp_eq_radius
#print axioms Unification.Cosmology.apparentBits_eq
#print axioms Unification.Cosmology.hasDerivAt_apparentBits
#print axioms Unification.Cosmology.apparentHeatFlux_eq
#print axioms Unification.Cosmology.apparent_registration_heat_rate_eq
#print axioms Unification.Cosmology.apparent_registration_iff_friedmann_raychaudhuri
#print axioms Unification.Cosmology.hasDerivAt_friedmannInvariant
#print axioms Unification.Cosmology.friedmann_first_equation_of_registration_and_continuity
#print axioms Unification.Cosmology.vacuum_flrw_recovers_deSitter
#print axioms Unification.Cosmology.maxCosmicRe_pos
#print axioms Unification.Cosmology.maxCosmicRe_eq
#print axioms Unification.Cosmology.cosmic_turbulence_reynolds_cap
#print axioms Unification.Cosmology.deSitterBits_strictAnti_lambda
#print axioms Unification.Cosmology.maxCosmicRe_strictAnti_lambda
#print axioms Unification.Cosmology.maxCosmicRe_strictAntiOn
