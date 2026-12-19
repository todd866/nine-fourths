import Unification.KerrNewman
import Unification.RegistrationHeat.TickAction

/-!
# Black-hole mechanics, and the first law as registration at the ceiling

`Unification.BlackHole` already has, for Schwarzschild with `r_s = 2GM/c²`, `A = 4π r_s²`:
the Hawking temperature `T_H = ħc³/(8πGMk_B)`, the entropy `S = k_B c³ A/(4Għ)`
(`bhEntropy_eq_area`), `dE/dS = T_H` (`first_law_hasDerivAt_entropy`) and Smarr in the form
`Mc² = 2 T_H S`. `Unification.KerrNewman` has the Kerr–Newman first law with its work terms.
This module adds the surface-gravity form of the mechanics and ties all of it to the
programme's ledger (`RegistrationHeat`) and to the section-N budget bound
(`TickAction.bits_le_budget`, `TickAction.bits_eq_budget_iff`).

All constants `G, c, ħ, k_B` are positive real fields of `BlackHole.PhysicalConstants`; no
natural units.

**§1. Mechanics (standard).** With `κ = c⁴/(4GM)`:
* `hawkingTemp_eq_surfaceGravity`: `T_H = ħκ/(2π c k_B)` (Hawking 1975).
* `first_law_area`, `first_law_area_curve`: `d(Mc²) = (κc²/8πG) dA`, at a point and along every
  differentiable one-parameter family `M(t)` (Bardeen, Carter, Hawking 1973).
* `smarr_surfaceGravity`: `Mc² = κc²A/(4πG)` (Smarr 1973).
* `first_law_entropy_curve`: `dE = T_H dS` along every differentiable family.

**§2. The area per registered bit.** `bitsPerArea = 1/(4 ln 2 ℓ_P²)`, `ℓ_P² = ħG/c³`.
* `bhBits_eq_bitsPerArea_mul_area`: the Bekenstein–Hawking count in bits is `σ A` with this `σ`.
* `bitsPerArea_unique`: it is the only `σ` for which "one registered bit per `1/σ` of area"
  reproduces `S/(k_B ln 2)` at any one mass.
* `bitsPerArea_mul_floor`: `σ · k_B T_H ln 2 = κc²/(8πG)`: the first law's coefficient is the
  bits per area times the floor price of a bit.
* `jacobsonEta_eq_bitsPerArea`: Jacobson's `η` is `σ ln 2`, the conversion of
  `HorizonPencil.balance_iff_area_law`; `newtonG_of_bitsPerArea`: Jacobson's `G_N = 1/(4ħη)`
  at this `σ` is `G/c³` (`G` at `c = 1`).

**§3. The first law is saturation of the budget bound, to first order.** Absorbing energy `δE`
at temperature `T` registers at most `δE/(k_B T ln 2)` bits (`TickAction.bits_le_budget`).
* `bits_rate_at_floor`: `d(S/k_B ln 2)/dE = 1/(k_B T_H ln 2)`: per unit of energy absorbed the
  horizon gains exactly the ceiling's number of bits.
* `area_gain_exact`: for a finite step `M → M + δ`, with `δE = c²δ`,
  `σ ΔA = ΔN = δE/(k_B T_H(M) ln 2) + 4πG δ²/(ħ c ln 2)`. The second-order term is positive.
* `bits_gain_trapezoid`: `ΔN = (δE/k_B ln 2) · ½(1/T_H(M) + 1/T_H(M+δ))` exactly, since `1/T_H` is
  linear in `M`; `bits_gain_bracket`: for `δ ≥ 0` the gain lies between the ceilings at the two
  end temperatures.
* `windowLedger`: on a mass window `[M₀, M₁]`, the horizon with count `S/(k_B ln 2)` and heat
  `Mc²` (the energy taken in) IS a `RegistrationHeat` at the coldest temperature `T_H(M₁)`.
  `window_bits_le_budget` is `bits_le_budget` for it; `window_saturates_iff`: over a stretch
  it saturates the bound only when the stretch is empty.
* `initial_temperature_ledger_lt`: any ledger at the initial temperature `T_H(M)` fed by
  `δE = c²δ` registers strictly fewer bits than the area gains in units of `4 ln 2 ℓ_P²`. The
  deficit is the second-order term: a horizon's temperature is set by its own count, so a
  finite absorption is saturation at each temperature it passes through, not at one.

**§4. Any family `S(E)` with `T = (dS/dE)⁻¹`.**
* `family_bits_rate`: the count `S/(k_B ln 2)` grows at `1/(k_B T ln 2)` per unit energy.
* `familyLedger`: on any energy window where `T ≥ T_min > 0`, the family is a `RegistrationHeat`
  at `T_min`; `family_bits_le_budget`.
* `schwarzschild_isThermalFamily`: the Schwarzschild horizon is such a family, with `T = T_H`.

**§5. Kerr–Newman: the work terms carry no bits.**
* `kn_bits_rate`: along any differentiable family `(N, J, Q)` with energy rate `dE`,
  `dN = (dE − Ω_H dJ − Φ_H dQ)/(k_B T_H ln 2)` (strictly subextremal).
* `kn_work_carries_no_bits`: if the energy taken in is all work, `dE = Ω_H dJ + Φ_H dQ`, the
  count does not move.
-/

namespace Unification.RegistrationCore.SchwarzschildMechanics

open Unification.BlackHole Real

variable (pc : PhysicalConstants)

/-! ## §1. Surface gravity, first law, Smarr -/

/-- Surface gravity of the Schwarzschild horizon, `κ = c⁴/(4GM)` (an acceleration). -/
noncomputable def surfaceGravity (M : ℝ) : ℝ := pc.c ^ 4 / (4 * pc.G * M)

theorem surfaceGravity_pos {M : ℝ} (hM : 0 < M) : 0 < surfaceGravity pc M := by
  unfold surfaceGravity; have := pc.hG; have := pc.hc; positivity

/-- **THEOREM** (Hawking 1975). `T_H = ħκ/(2π c k_B)`. -/
theorem hawkingTemp_eq_surfaceGravity {M : ℝ} (hM : 0 < M) :
    hawkingTemp pc M = pc.ħ * surfaceGravity pc M / (2 * π * pc.c * pc.kB) := by
  unfold hawkingTemp surfaceGravity
  have := pc.hG.ne'; have := pc.hc.ne'; have := pc.hkB.ne'; have := Real.pi_pos.ne'
  field_simp; ring

/-- `dA/dM = 32π G² M / c⁴`. -/
theorem hasDerivAt_horizonArea (M : ℝ) :
    HasDerivAt (horizonArea pc) (32 * π * pc.G ^ 2 * M / pc.c ^ 4) M := by
  have hfun : horizonArea pc = fun x => (16 * π * pc.G ^ 2 / pc.c ^ 4) * x ^ 2 := by
    funext x; rw [horizonArea_eq]; ring
  rw [hfun]
  convert (hasDerivAt_pow 2 M).const_mul (16 * π * pc.G ^ 2 / pc.c ^ 4) using 1
  ring

/-- **THEOREM** (first law, area form; Bardeen, Carter, Hawking 1973). At every mass `M > 0`,
`d(Mc²)/dM = (κc²/8πG) · dA/dM`. -/
theorem first_law_area {M : ℝ} (hM : 0 < M) :
    HasDerivAt (massEnergy pc) (pc.c ^ 2) M ∧ HasDerivAt (horizonArea pc) (32 * π * pc.G ^ 2 * M / pc.c ^ 4) M ∧
      pc.c ^ 2 = surfaceGravity pc M * pc.c ^ 2 / (8 * π * pc.G) * (32 * π * pc.G ^ 2 * M / pc.c ^ 4) := by
  refine ⟨hasDerivAt_massEnergy pc M, hasDerivAt_horizonArea pc M, ?_⟩
  unfold surfaceGravity
  have := pc.hG.ne'; have := pc.hc.ne'; have := Real.pi_pos.ne'
  field_simp; ring

/-- **THEOREM** (first law along a family). For every differentiable family of masses `m(t)`
with `m(t₀) > 0`: `d(mc²)/dt = (κc²/8πG) · dA/dt` at `t₀`, with `dA/dt` the derivative of the
area along the family. -/
theorem first_law_area_curve {m : ℝ → ℝ} {dm t₀ : ℝ} (hm : HasDerivAt m dm t₀) (hM : 0 < m t₀) :
    HasDerivAt (fun t => horizonArea pc (m t)) (32 * π * pc.G ^ 2 * m t₀ / pc.c ^ 4 * dm) t₀ ∧
      HasDerivAt (fun t => massEnergy pc (m t))
        (surfaceGravity pc (m t₀) * pc.c ^ 2 / (8 * π * pc.G) *
          (32 * π * pc.G ^ 2 * m t₀ / pc.c ^ 4 * dm)) t₀ := by
  obtain ⟨hE, hA, hEq⟩ := first_law_area pc hM
  refine ⟨hA.comp t₀ hm, (hE.comp t₀ hm).congr_deriv ?_⟩
  rw [← mul_assoc, ← hEq]

/-- **THEOREM** (Smarr 1973). `Mc² = κc²A/(4πG)`. -/
theorem smarr_surfaceGravity {M : ℝ} (hM : 0 < M) :
    massEnergy pc M = surfaceGravity pc M * pc.c ^ 2 * horizonArea pc M / (4 * π * pc.G) := by
  rw [horizonArea_eq]; unfold massEnergy surfaceGravity
  have := pc.hG.ne'; have := pc.hc.ne'; have := Real.pi_pos.ne'
  field_simp; ring

/-- **THEOREM** (first law, `dE = T_H dS`, along a family). -/
theorem first_law_entropy_curve {m : ℝ → ℝ} {dm t₀ : ℝ} (hm : HasDerivAt m dm t₀) (hM : 0 < m t₀) :
    HasDerivAt (fun t => bhEntropy pc (m t))
        (8 * π * pc.G * m t₀ * pc.kB / (pc.ħ * pc.c) * dm) t₀ ∧
      HasDerivAt (fun t => massEnergy pc (m t))
        (hawkingTemp pc (m t₀) * (8 * π * pc.G * m t₀ * pc.kB / (pc.ħ * pc.c) * dm)) t₀ := by
  refine ⟨(hasDerivAt_bhEntropy pc (m t₀)).comp t₀ hm,
    ((hasDerivAt_massEnergy pc (m t₀)).comp t₀ hm).congr_deriv ?_⟩
  unfold hawkingTemp
  have := pc.hG.ne'; have := pc.hc.ne'; have := pc.hkB.ne'; have := pc.hħ.ne'
  have := Real.pi_pos.ne'; have := hM.ne'
  field_simp

/-! ## §2. The area per registered bit -/

/-- The programme's `σ` for this horizon: bits per unit area, `1/(4 ln 2 ℓ_P²)`. -/
noncomputable def bitsPerArea : ℝ := 1 / (4 * Real.log 2 * planckArea pc)

theorem bitsPerArea_pos : 0 < bitsPerArea pc := by
  unfold bitsPerArea; have := planckArea_pos pc; have := Real.log_pos one_lt_two; positivity

/-- **THEOREM** (Bekenstein–Hawking in bits). `S/(k_B ln 2) = A/(4 ln 2 ℓ_P²)`. -/
theorem bhBits_eq_bitsPerArea_mul_area (M : ℝ) :
    bhBits pc M = bitsPerArea pc * horizonArea pc M := by
  rw [bhBits_eq_area]; unfold bitsPerArea planckArea
  have := pc.hG.ne'; have := pc.hc.ne'; have := pc.hħ.ne'
  have := (Real.log_pos one_lt_two).ne'
  field_simp

/-- **THEOREM** (σ is fixed). If "one registered bit per `1/σ` of area" reproduces the
Bekenstein–Hawking count at any one mass, `σ = 1/(4 ln 2 ℓ_P²)`. -/
theorem bitsPerArea_unique {σ M : ℝ} (hM : 0 < M) (h : bhBits pc M = σ * horizonArea pc M) :
    σ = bitsPerArea pc := by
  rw [bhBits_eq_bitsPerArea_mul_area] at h
  exact (mul_right_cancel₀ (horizonArea_pos pc hM).ne' h).symm

/-- **THEOREM**. Jacobson's entropy per area `η = c³/(4Għ)` is `σ ln 2` at this `σ`. -/
theorem jacobsonEta_eq_bitsPerArea : jacobsonEta pc = bitsPerArea pc * Real.log 2 := by
  unfold jacobsonEta bitsPerArea planckArea
  have := pc.hG.ne'; have := pc.hc.ne'; have := pc.hħ.ne'
  have := (Real.log_pos one_lt_two).ne'
  field_simp

/-- **THEOREM**. Jacobson's `G_N = 1/(4ħη)` with `η = σ ln 2` at this `σ` is `G/c³`
(Newton's constant at `c = 1`). -/
theorem newtonG_of_bitsPerArea :
    Jacobson.newtonG pc.ħ (bitsPerArea pc * Real.log 2) = pc.G / pc.c ^ 3 := by
  rw [← jacobsonEta_eq_bitsPerArea]; unfold Jacobson.newtonG jacobsonEta
  have := pc.hG.ne'; have := pc.hc.ne'; have := pc.hħ.ne'
  field_simp

/-- **THEOREM** (the first law's coefficient). The bits per area times the floor price of a bit
at `T_H` is the first law's coefficient: `σ · k_B T_H ln 2 = κc²/(8πG)`. So `σ dA` bits, each
paid at the floor, is the energy `(κc²/8πG) dA`. -/
theorem bitsPerArea_mul_floor {M : ℝ} (hM : 0 < M) :
    bitsPerArea pc * (pc.kB * hawkingTemp pc M * Real.log 2) =
      surfaceGravity pc M * pc.c ^ 2 / (8 * π * pc.G) := by
  unfold bitsPerArea planckArea hawkingTemp surfaceGravity
  have := pc.hG.ne'; have := pc.hc.ne'; have := pc.hħ.ne'; have := pc.hkB.ne'
  have := Real.pi_pos.ne'; have := hM.ne'; have := (Real.log_pos one_lt_two).ne'
  field_simp

/-! ## §3. The first law as saturation of the budget bound -/

/-- **THEOREM** (the rate is the ceiling). As a function of the energy `E = Mc²`, the horizon's
count `S/(k_B ln 2)` has derivative `1/(k_B T_H ln 2)`: each unit of energy absorbed at `T_H`
adds exactly the ceiling's number of bits. -/
theorem bits_rate_at_floor {M : ℝ} (hM : 0 < M) :
    HasDerivAt (fun E => bhBits pc (E / pc.c ^ 2))
      (1 / (pc.kB * hawkingTemp pc M * Real.log 2)) (massEnergy pc M) := by
  have hc : pc.c ≠ 0 := pc.hc.ne'
  have hlin : HasDerivAt (fun E : ℝ => E / pc.c ^ 2) (1 / pc.c ^ 2) (massEnergy pc M) := by
    simpa using (hasDerivAt_id (massEnergy pc M)).div_const (pc.c ^ 2)
  have hpt : M = massEnergy pc M / pc.c ^ 2 := by unfold massEnergy; field_simp
  have h := HasDerivAt.comp_of_eq (massEnergy pc M) (hasDerivAt_bhBits pc M) hlin hpt
  have hval : 8 * π * pc.G * M / (pc.ħ * pc.c * Real.log 2) * (1 / pc.c ^ 2) =
      1 / (pc.kB * hawkingTemp pc M * Real.log 2) := by
    unfold hawkingTemp
    have := pc.hG.ne'; have := pc.hkB.ne'; have := pc.hħ.ne'
    have := Real.pi_pos.ne'; have := hM.ne'; have := (Real.log_pos one_lt_two).ne'
    field_simp
  rw [hval] at h
  exact h

/-- The ceiling: bits that energy `δE` can register at temperature `T_H(M)`. -/
noncomputable def ceilingBits (M δE : ℝ) : ℝ := δE / (pc.kB * hawkingTemp pc M * Real.log 2)

theorem ceilingBits_eq {M : ℝ} (hM : 0 < M) (δ : ℝ) :
    ceilingBits pc M (pc.c ^ 2 * δ) = 8 * π * pc.G * M * δ / (pc.ħ * pc.c * Real.log 2) := by
  unfold ceilingBits hawkingTemp
  have := pc.hG.ne'; have := pc.hc.ne'; have := pc.hkB.ne'; have := pc.hħ.ne'
  have := Real.pi_pos.ne'; have := hM.ne'; have := (Real.log_pos one_lt_two).ne'
  field_simp

/-- **THEOREM** (area gain, exact). For `M > 0` and any step `δ`, with `δE = c²δ`:
`σ ΔA = ΔN = δE/(k_B T_H(M) ln 2) + 4πG δ²/(ħ c ln 2)`. -/
theorem area_gain_exact {M : ℝ} (hM : 0 < M) (δ : ℝ) :
    bitsPerArea pc * (horizonArea pc (M + δ) - horizonArea pc M) = bhBits pc (M + δ) - bhBits pc M ∧
      bhBits pc (M + δ) - bhBits pc M =
        ceilingBits pc M (pc.c ^ 2 * δ) + 4 * π * pc.G * δ ^ 2 / (pc.ħ * pc.c * Real.log 2) := by
  refine ⟨by rw [bhBits_eq_bitsPerArea_mul_area, bhBits_eq_bitsPerArea_mul_area]; ring, ?_⟩
  rw [ceilingBits_eq pc hM, bhBits_eq_area, bhBits_eq_area, horizonArea_eq, horizonArea_eq]
  have := pc.hG.ne'; have := pc.hc.ne'; have := pc.hħ.ne'
  have := (Real.log_pos one_lt_two).ne'
  field_simp; ring

/-- **THEOREM** (exact trapezoid). `ΔN = (δE/k_B ln 2) · ½(1/T_H(M) + 1/T_H(M+δ))`. -/
theorem bits_gain_trapezoid {M δ : ℝ} (hM : 0 < M) (hMδ : 0 < M + δ) :
    bhBits pc (M + δ) - bhBits pc M =
      pc.c ^ 2 * δ / (pc.kB * Real.log 2) *
        ((1 / hawkingTemp pc M + 1 / hawkingTemp pc (M + δ)) / 2) := by
  rw [bhBits_eq_area, bhBits_eq_area, horizonArea_eq, horizonArea_eq]
  unfold hawkingTemp
  have := pc.hG.ne'; have := pc.hc.ne'; have := pc.hħ.ne'; have := pc.hkB.ne'
  have := Real.pi_pos.ne'; have := hM.ne'; have := hMδ.ne'
  have := (Real.log_pos one_lt_two).ne'
  field_simp; ring

/-- **THEOREM** (bracket). For `δ ≥ 0` the bits gained lie between the ceilings at the initial
and at the final temperature. -/
theorem bits_gain_bracket {M δ : ℝ} (hM : 0 < M) (hδ : 0 ≤ δ) :
    ceilingBits pc M (pc.c ^ 2 * δ) ≤ bhBits pc (M + δ) - bhBits pc M ∧
      bhBits pc (M + δ) - bhBits pc M ≤ ceilingBits pc (M + δ) (pc.c ^ 2 * δ) := by
  have hMδ : 0 < M + δ := by linarith
  obtain ⟨-, h⟩ := area_gain_exact pc hM δ
  rw [h, ceilingBits_eq pc hM, ceilingBits_eq pc hMδ]
  have := pc.hG; have := pc.hc; have := pc.hħ
  have hl := Real.log_pos one_lt_two
  constructor
  · have : 0 ≤ 4 * π * pc.G * δ ^ 2 / (pc.ħ * pc.c * Real.log 2) := by positivity
    linarith
  · rw [← add_div, div_le_div_iff_of_pos_right (by positivity)]
    have := mul_nonneg (mul_nonneg Real.pi_pos.le pc.hG.le) (sq_nonneg δ)
    nlinarith

theorem bhBits_mono {M₁ M₂ : ℝ} (h0 : 0 ≤ M₁) (h : M₁ ≤ M₂) : bhBits pc M₁ ≤ bhBits pc M₂ := by
  rw [bhBits_eq_bitsPerArea_mul_area, bhBits_eq_bitsPerArea_mul_area, horizonArea_eq, horizonArea_eq]
  have := bitsPerArea_pos pc; have := pc.hG; have := pc.hc
  have hsq : M₁ ^ 2 ≤ M₂ ^ 2 := pow_le_pow_left₀ h0 h 2
  gcongr

/-- **CONSTRUCTION** (the horizon on a mass window is a ledger). On `[M₀, M₁]` with `M₀ > 0`,
count `S/(k_B ln 2)`, heat `Mc²` (the energy taken in), temperature `T_H(M₁)`, the coldest
on the window. Both fields of the registration heat law hold. -/
noncomputable def windowLedger {M₀ M₁ : ℝ} (h0 : 0 < M₀) (h01 : M₀ ≤ M₁) :
    RegistrationHeat (Set.Icc M₀ M₁) where
  count := ⟨fun p => bhBits pc p, fun p q hpq => bhBits_mono pc (h0.le.trans p.2.1) hpq⟩
  kB := pc.kB
  kB_pos := pc.hkB
  T := hawkingTemp pc M₁
  T_pos := hawkingTemp_pos pc (h0.trans_le h01)
  ħ := pc.ħ
  ħ_pos := pc.hħ
  heat p := massEnergy pc p
  clausius p q hpq := by
    simp only [TickCount.elapsed]
    have hp : 0 < (p : ℝ) := h0.trans_le p.2.1
    have hq1 : (q : ℝ) ≤ M₁ := q.2.2
    have hp1 : (p : ℝ) ≤ M₁ := p.2.2
    have hpq' : (p : ℝ) ≤ q := hpq
    have hM1 : 0 < M₁ := h0.trans_le h01
    rw [bhBits_eq_area, bhBits_eq_area, horizonArea_eq, horizonArea_eq]
    unfold hawkingTemp massEnergy
    have := pc.hG; have := pc.hc; have := pc.hħ; have := pc.hkB
    have hl := Real.log_pos one_lt_two
    have key : pc.ħ * pc.c ^ 3 / (8 * π * pc.G * M₁ * pc.kB) *
        (pc.kB * Real.log 2 *
          (16 * π * pc.G ^ 2 * (q : ℝ) ^ 2 / pc.c ^ 4 * pc.c ^ 3 / (4 * pc.G * pc.ħ * Real.log 2) -
            16 * π * pc.G ^ 2 * (p : ℝ) ^ 2 / pc.c ^ 4 * pc.c ^ 3 / (4 * pc.G * pc.ħ * Real.log 2))) =
        pc.c ^ 2 * (((q : ℝ) - p) * ((q : ℝ) + p) / (2 * M₁)) := by
      field_simp; ring
    rw [key, show (q : ℝ) * pc.c ^ 2 - p * pc.c ^ 2 = pc.c ^ 2 * ((q : ℝ) - p) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  paid_only_registered p q hpq h := by
    simp only [TickCount.elapsed] at h
    have hp : 0 < (p : ℝ) := h0.trans_le p.2.1
    have hpq' : (p : ℝ) ≤ q := hpq
    rw [bhBits_eq_bitsPerArea_mul_area, bhBits_eq_bitsPerArea_mul_area, horizonArea_eq,
      horizonArea_eq] at h
    have hσ := bitsPerArea_pos pc; have := pc.hG; have := pc.hc
    have hsq : (q : ℝ) ^ 2 = (p : ℝ) ^ 2 := by
      have hk : 0 < bitsPerArea pc * (16 * π * pc.G ^ 2 / pc.c ^ 4) := by positivity
      have : bitsPerArea pc * (16 * π * pc.G ^ 2 / pc.c ^ 4) * ((q : ℝ) ^ 2 - (p : ℝ) ^ 2) = 0 := by
        rw [← h]; field_simp
      have := (mul_eq_zero.1 this).resolve_left hk.ne'
      linarith
    have : (q : ℝ) = p := by
      have hq : 0 ≤ (q : ℝ) := by linarith
      nlinarith [sq_nonneg ((q : ℝ) - p)]
    unfold massEnergy; rw [this]; ring

/-- **THEOREM** (`bits_le_budget` for the horizon). Over any stretch of the window, the bits
gained are at most the energy taken in over `k_B T_H(M₁) ln 2`. -/
theorem window_bits_le_budget {M₀ M₁ : ℝ} (h0 : 0 < M₀) (h01 : M₀ ≤ M₁)
    {p q : Set.Icc M₀ M₁} (hpq : p ≤ q) :
    bhBits pc q - bhBits pc p ≤
      (massEnergy pc q - massEnergy pc p) / (pc.kB * hawkingTemp pc M₁ * Real.log 2) :=
  TickAction.bits_le_budget (windowLedger pc h0 h01) hpq le_rfl

/-- **THEOREM** (saturation on a window happens only on an empty stretch). On the window ledger,
the bits over a stretch equal the budget `δE/(k_B T_H(M₁) ln 2)` exactly when the stretch is
empty. Finite absorption is never saturation at one temperature. -/
theorem window_saturates_iff {M₀ M₁ : ℝ} (h0 : 0 < M₀) (h01 : M₀ ≤ M₁)
    {p q : Set.Icc M₀ M₁} (hpq : p ≤ q) :
    (windowLedger pc h0 h01).count.elapsed p q =
        ((windowLedger pc h0 h01).heat q - (windowLedger pc h0 h01).heat p) /
          (windowLedger pc h0 h01).bitCost ↔ (p : ℝ) = q := by
  rw [TickAction.bits_eq_budget_iff _ hpq le_rfl]
  simp only [true_and]
  have hp : 0 < (p : ℝ) := h0.trans_le p.2.1
  have hq1 : (q : ℝ) ≤ M₁ := q.2.2
  have hpq' : (p : ℝ) ≤ q := hpq
  have hM1 : 0 < M₁ := h0.trans_le h01
  simp only [windowLedger, RegistrationHeat.bitCost, TickCount.elapsed]
  rw [bhBits_eq_area, bhBits_eq_area, horizonArea_eq, horizonArea_eq]
  unfold hawkingTemp massEnergy
  have := pc.hG; have := pc.hc; have := pc.hħ; have := pc.hkB
  have hl := Real.log_pos one_lt_two
  have key : pc.kB * (pc.ħ * pc.c ^ 3 / (8 * π * pc.G * M₁ * pc.kB)) * Real.log 2 *
      (16 * π * pc.G ^ 2 * (q : ℝ) ^ 2 / pc.c ^ 4 * pc.c ^ 3 / (4 * pc.G * pc.ħ * Real.log 2) -
        16 * π * pc.G ^ 2 * (p : ℝ) ^ 2 / pc.c ^ 4 * pc.c ^ 3 / (4 * pc.G * pc.ħ * Real.log 2)) =
      pc.c ^ 2 * (((q : ℝ) - p) * ((q : ℝ) + p) / (2 * M₁)) := by
    field_simp; ring
  rw [key]
  have hc2 : 0 < pc.c ^ 2 := by positivity
  constructor
  · intro h
    have h2 : ((q : ℝ) - p) * (2 * M₁ - ((q : ℝ) + p)) = 0 := by
      have : (q : ℝ) * pc.c ^ 2 - p * pc.c ^ 2 = pc.c ^ 2 * ((q : ℝ) - p) := by ring
      rw [this] at h
      have h' := mul_left_cancel₀ hc2.ne' h
      field_simp at h'
      linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · linarith
    · have : (p : ℝ) = M₁ := by linarith
      linarith
  · intro h; rw [h]; ring

/-- **THEOREM** (a ledger at the initial temperature undercounts the area). Let any registration
ledger at temperature `T_H(M)` take in at most `δE = c²δ`, `δ > 0`, over a stretch. It
registers strictly fewer bits over that stretch than the horizon gains in units of
`4 ln 2 ℓ_P²` from `M` to `M + δ`. The difference is at least `4πG δ²/(ħ c ln 2)`. -/
theorem initial_temperature_ledger_lt {P : Type*} [Preorder P] (R : RegistrationHeat P)
    {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ) (hT : R.T = hawkingTemp pc M) (hk : R.kB = pc.kB)
    {p q : P} (hpq : p ≤ q) (hE : R.heat q - R.heat p ≤ pc.c ^ 2 * δ) :
    R.count.elapsed p q + 4 * π * pc.G * δ ^ 2 / (pc.ħ * pc.c * Real.log 2) ≤
        bitsPerArea pc * (horizonArea pc (M + δ) - horizonArea pc M) ∧
      R.count.elapsed p q < bitsPerArea pc * (horizonArea pc (M + δ) - horizonArea pc M) := by
  have hb := TickAction.bits_le_budget R hpq hE
  rw [RegistrationHeat.bitCost, hT, hk] at hb
  obtain ⟨h1, h2⟩ := area_gain_exact pc hM δ
  rw [h1, h2]
  have hce : R.count.elapsed p q ≤ ceilingBits pc M (pc.c ^ 2 * δ) := hb
  have := pc.hG; have := pc.hc; have := pc.hħ
  have hl := Real.log_pos one_lt_two
  have hpos : 0 < 4 * π * pc.G * δ ^ 2 / (pc.ħ * pc.c * Real.log 2) := by positivity
  constructor <;> linarith

/-! ## §4. Any family `S(E)` with `T = (dS/dE)⁻¹` -/

/-- **THEOREM**. If `dS/dE = 1/T` at `E`, the count `S/(k_B ln 2)` grows at `1/(k_B T ln 2)`:
the ceiling rate. -/
theorem family_bits_rate {S : ℝ → ℝ} {T kB E : ℝ} (hS : HasDerivAt S (1 / T) E) :
    HasDerivAt (fun x => S x / (kB * Real.log 2)) (1 / (kB * T * Real.log 2)) E := by
  convert hS.div_const (kB * Real.log 2) using 1
  rw [div_div]; ring_nf

/-- **CONSTRUCTION** (a thermal family on an energy window is a ledger). `S` has derivative
`1/T(E)` at every `E` of `[E₀, E₁]` and `T ≥ T_min > 0` there. Count `S/(k_B ln 2)`, heat the
energy taken in, temperature `T_min`. -/
noncomputable def familyLedger (S T : ℝ → ℝ) {kB ħ E₀ E₁ Tmin : ℝ} (hkB : 0 < kB) (hħ : 0 < ħ)
    (hTmin : 0 < Tmin) (hT : ∀ E ∈ Set.Icc E₀ E₁, Tmin ≤ T E)
    (hS : ∀ E ∈ Set.Icc E₀ E₁, HasDerivAt S (1 / T E) E) : RegistrationHeat (Set.Icc E₀ E₁) :=
  have hcont : ContinuousOn S (Set.Icc E₀ E₁) := fun x hx => (hS x hx).continuousAt.continuousWithinAt
  have hsm : StrictMonoOn S (Set.Icc E₀ E₁) := strictMonoOn_of_deriv_pos (convex_Icc E₀ E₁) hcont
    fun x hx => by
      have hx' := interior_subset hx
      rw [(hS x hx').deriv]; exact one_div_pos.2 (hTmin.trans_le (hT x hx'))
  have hl : 0 < kB * Real.log 2 := mul_pos hkB (Real.log_pos one_lt_two)
  { count := ⟨fun p => S p / (kB * Real.log 2), fun p q hpq =>
      div_le_div_of_nonneg_right (hsm.monotoneOn p.2 q.2 hpq) hl.le⟩
    kB := kB
    kB_pos := hkB
    T := Tmin
    T_pos := hTmin
    ħ := ħ
    ħ_pos := hħ
    heat := fun p => p
    clausius := fun p q hpq => by
      simp only [TickCount.elapsed]
      have hg : MonotoneOn (fun E => E - Tmin * S E) (Set.Icc E₀ E₁) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc E₀ E₁)
        · exact continuousOn_id.sub (continuousOn_const.mul hcont)
        · intro x hx
          exact ((hasDerivAt_id' x).sub ((hS x (interior_subset hx)).const_mul Tmin)).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' := interior_subset hx
          have hd : HasDerivAt (fun E => E - Tmin * S E) (1 - Tmin * (1 / T x)) x :=
            (hasDerivAt_id' x).sub ((hS x hx').const_mul Tmin)
          rw [hd.deriv]
          have hTx := hT x hx'
          have hTp : 0 < T x := hTmin.trans_le hTx
          rw [sub_nonneg, mul_one_div, div_le_one hTp]; exact hTx
      have := hg p.2 q.2 hpq
      simp only at this
      have e : Tmin * (kB * Real.log 2 * (S q / (kB * Real.log 2) - S p / (kB * Real.log 2))) =
          Tmin * (S q - S p) := by field_simp
      rw [e]; linarith
    paid_only_registered := fun p q hpq h => by
      simp only [TickCount.elapsed] at h
      have hSq : S q = S p := by
        exact (div_left_inj₀ hl.ne').1 (sub_eq_zero.1 h)
      have : (q : ℝ) = p := hsm.injOn q.2 p.2 hSq
      rw [this, sub_self] }

/-- **THEOREM** (`bits_le_budget` for any thermal family). Over a stretch of the window the
count gains at most `ΔE/(k_B T_min ln 2)`. -/
theorem family_bits_le_budget (S T : ℝ → ℝ) {kB ħ E₀ E₁ Tmin : ℝ} (hkB : 0 < kB) (hħ : 0 < ħ)
    (hTmin : 0 < Tmin) (hT : ∀ E ∈ Set.Icc E₀ E₁, Tmin ≤ T E)
    (hS : ∀ E ∈ Set.Icc E₀ E₁, HasDerivAt S (1 / T E) E) {p q : Set.Icc E₀ E₁} (hpq : p ≤ q) :
    S q / (kB * Real.log 2) - S p / (kB * Real.log 2) ≤ ((q : ℝ) - p) / (kB * Tmin * Real.log 2) :=
  TickAction.bits_le_budget (familyLedger S T hkB hħ hTmin hT hS) hpq le_rfl

/-- **THEOREM** (Schwarzschild is a thermal family). As a function of `E = Mc² > 0`, the
Bekenstein–Hawking entropy has `dS/dE = 1/T_H`. -/
theorem schwarzschild_isThermalFamily {E : ℝ} (hE : 0 < E) :
    HasDerivAt (fun x => bhEntropy pc (x / pc.c ^ 2)) (1 / hawkingTemp pc (E / pc.c ^ 2)) E := by
  have hc2 : 0 < pc.c ^ 2 := by have := pc.hc; positivity
  have hM : 0 < E / pc.c ^ 2 := div_pos hE hc2
  have hlin : HasDerivAt (fun x : ℝ => x / pc.c ^ 2) (1 / pc.c ^ 2) E := by
    simpa using (hasDerivAt_id E).div_const (pc.c ^ 2)
  have h := (hasDerivAt_bhEntropy pc (E / pc.c ^ 2)).comp E hlin
  refine h.congr_deriv ?_
  unfold hawkingTemp
  have := pc.hG.ne'; have := pc.hc.ne'; have := pc.hkB.ne'; have := pc.hħ.ne'
  have := Real.pi_pos.ne'; have := hM.ne'
  field_simp

/-! ## §5. Kerr–Newman: the work terms carry no bits -/

open Unification.KerrNewman in
/-- **THEOREM** (bits from heat only). For a strictly subextremal Kerr–Newman hole and any
differentiable family `(N(t), J(t), Q(t))` through it, if the energy has rate `dE` then the
count has rate `(dE − Ω_H dJ − Φ_H dQ)/(k_B T_H ln 2)`. -/
theorem kn_bits_rate {M a Q : ℝ} (hM : 0 < M)
    (hsub : a ^ 2 + (chargeLength pc Q) ^ 2 < (gravRadius pc M) ^ 2)
    {N J Qf : ℝ → ℝ} {dN dJ dQ dE t₀ : ℝ}
    (hN₀ : N t₀ = knBits pc M a (chargeLength pc Q)) (hJ₀ : J t₀ = angMom pc M a) (hQ₀ : Qf t₀ = Q)
    (hN : HasDerivAt N dN t₀) (hJ : HasDerivAt J dJ t₀) (hQf : HasDerivAt Qf dQ t₀)
    (hE : HasDerivAt (fun t => knEnergyOfBits pc (J t) (Qf t) (N t)) dE t₀) :
    dN = (dE - horizonOmega pc M a (chargeLength pc Q) * dJ -
        horizonPhi pc M a (chargeLength pc Q) Q * dQ) /
      (pc.kB * knTemp pc M a (chargeLength pc Q) * Real.log 2) := by
  have h := kn_work_adjusted_landauer_deriv pc hM hsub.le hN₀ hJ₀ hQ₀ hN hJ hQf
  have hu := hE.unique h
  have hT := knTemp_pos pc hM hsub
  have hpos : 0 < pc.kB * knTemp pc M a (chargeLength pc Q) * Real.log 2 :=
    mul_pos (mul_pos pc.hkB hT) (Real.log_pos one_lt_two)
  rw [eq_div_iff hpos.ne', hu]; ring

open Unification.KerrNewman in
/-- **THEOREM** (work carries no bits). If the energy taken in is all rotational and
electrostatic work, `dE = Ω_H dJ + Φ_H dQ`, the count does not move: `dN = 0`. -/
theorem kn_work_carries_no_bits {M a Q : ℝ} (hM : 0 < M)
    (hsub : a ^ 2 + (chargeLength pc Q) ^ 2 < (gravRadius pc M) ^ 2)
    {N J Qf : ℝ → ℝ} {dN dJ dQ t₀ : ℝ}
    (hN₀ : N t₀ = knBits pc M a (chargeLength pc Q)) (hJ₀ : J t₀ = angMom pc M a) (hQ₀ : Qf t₀ = Q)
    (hN : HasDerivAt N dN t₀) (hJ : HasDerivAt J dJ t₀) (hQf : HasDerivAt Qf dQ t₀)
    (hE : HasDerivAt (fun t => knEnergyOfBits pc (J t) (Qf t) (N t))
      (horizonOmega pc M a (chargeLength pc Q) * dJ +
        horizonPhi pc M a (chargeLength pc Q) Q * dQ) t₀) :
    dN = 0 := by
  rw [kn_bits_rate pc hM hsub hN₀ hJ₀ hQ₀ hN hJ hQf hE]; ring

end Unification.RegistrationCore.SchwarzschildMechanics

#print axioms Unification.RegistrationCore.SchwarzschildMechanics.hawkingTemp_eq_surfaceGravity
#print axioms Unification.RegistrationCore.SchwarzschildMechanics.hasDerivAt_horizonArea
#print axioms Unification.RegistrationCore.SchwarzschildMechanics.first_law_area
#print axioms Unification.RegistrationCore.SchwarzschildMechanics.first_law_area_curve
#print axioms Unification.RegistrationCore.SchwarzschildMechanics.smarr_surfaceGravity
#print axioms Unification.RegistrationCore.SchwarzschildMechanics.first_law_entropy_curve
#print axioms Unification.RegistrationCore.SchwarzschildMechanics.bhBits_eq_bitsPerArea_mul_area
#print axioms Unification.RegistrationCore.SchwarzschildMechanics.bitsPerArea_unique
#print axioms Unification.RegistrationCore.SchwarzschildMechanics.jacobsonEta_eq_bitsPerArea
#print axioms Unification.RegistrationCore.SchwarzschildMechanics.newtonG_of_bitsPerArea
#print axioms Unification.RegistrationCore.SchwarzschildMechanics.bitsPerArea_mul_floor
#print axioms Unification.RegistrationCore.SchwarzschildMechanics.bits_rate_at_floor
#print axioms Unification.RegistrationCore.SchwarzschildMechanics.area_gain_exact
#print axioms Unification.RegistrationCore.SchwarzschildMechanics.bits_gain_trapezoid
#print axioms Unification.RegistrationCore.SchwarzschildMechanics.bits_gain_bracket
#print axioms Unification.RegistrationCore.SchwarzschildMechanics.windowLedger
#print axioms Unification.RegistrationCore.SchwarzschildMechanics.window_bits_le_budget
#print axioms Unification.RegistrationCore.SchwarzschildMechanics.window_saturates_iff
#print axioms Unification.RegistrationCore.SchwarzschildMechanics.initial_temperature_ledger_lt
#print axioms Unification.RegistrationCore.SchwarzschildMechanics.family_bits_rate
#print axioms Unification.RegistrationCore.SchwarzschildMechanics.familyLedger
#print axioms Unification.RegistrationCore.SchwarzschildMechanics.family_bits_le_budget
#print axioms Unification.RegistrationCore.SchwarzschildMechanics.schwarzschild_isThermalFamily
#print axioms Unification.RegistrationCore.SchwarzschildMechanics.kn_bits_rate
#print axioms Unification.RegistrationCore.SchwarzschildMechanics.kn_work_carries_no_bits
