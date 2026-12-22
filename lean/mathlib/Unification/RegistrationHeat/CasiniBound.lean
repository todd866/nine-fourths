import Unification.RegistrationHeat.TickAction
import Unification.BlackHole

/-!
# Bekenstein's bound in Casini's form

Casini (2008) showed that Bekenstein's bound `S ≤ 2π k_B E R/(ħc)` is, in its precise form, the
positivity of relative entropy. For states `ρ` (the vacuum restricted to a region) and `ρ′` (an
excitation of it) with modular Hamiltonian `K = −ln ρ`, the entropy first law holds exactly:

  `S(ρ′) − S(ρ) = Δ⟨K⟩ − S(ρ′‖ρ)`,   `Δ⟨K⟩ = Tr((ρ′ − ρ) K)`,

and `S(ρ′‖ρ) ≥ 0` (Klein's inequality) gives `ΔS ≤ Δ⟨K⟩`. For the Rindler wedge,
Bisognano–Wichmann (1975, 1976) identify `K = (2π/ħc) K_b` with `K_b = ∫ x T₀₀ d³x` the boost
energy (energy × distance from the edge). For an excitation of energy `E` that sits within
distance `R` of the edge with nonnegative energy density, `K_b ≤ E R`, so `ΔS ≤ 2π E R/(ħc)`.

**DEPENDENCY.** The exact first law is being formalised by the `modular-time` branch
(`ModularTime`: modular flow, KMS, the exact identity). It is not on `main` when this module is
written, so it enters here as the **NAMED HYPOTHESIS** `ModularFirstLaw.first_law`, together with
`ModularFirstLaw.relEnt_nonneg` (Klein). Once that branch lands, `ModularFirstLaw` should be
constructed from it, and every theorem below holds unconditionally for finite states.

**THEOREMS.**
* `casini_bound`: `ΔS ≤ Δ⟨K⟩`; `casini_eq_iff`: equality exactly when `S(ρ′‖ρ) = 0`.
* `boost_energy_le`: a finite set of nonnegative energies `eᵢ` at distances `xᵢ ∈ [0, R]` from
  the edge has boost energy `Σ xᵢ eᵢ ≤ R Σ eᵢ`.
* `bekenstein_bound`: under the wedge identification `WedgeModular`, `ΔS ≤ 2π E R/(ħc)` in nats,
  `k_B ΔS ≤ 2π k_B E R/(ħc)` in thermodynamic units.
* `bekenstein_bits_eq_unruh_floor`: in bits the right-hand side is `(2π/ln 2)(ER/c)/ħ`, which is
  `TickAction.unruh_floor_bits`: the floor price, at the Unruh temperature of any `κ`, of boost
  energy `κ · (ER/c)`. Bekenstein's bound in bits is the section-N budget bound
  (`TickAction.bits_le_boostCharge`) for boost charge `ER/c`.
* `schwarzschild_saturates_bekenstein`: the Bekenstein–Hawking entropy is exactly
  `2π k_B (Mc²) r_s/(ħc)`: the hole saturates the bound with `E = Mc²`, `R = r_s`.
-/

namespace Unification.RegistrationCore.CasiniBound

open Real

/-- The exact entropy first law for a pair of states, with relative-entropy positivity.
`ΔS = S(ρ′) − S(ρ)` (nats), `ΔK = Tr((ρ′ − ρ) K)` with `K = −ln ρ`, `D = S(ρ′‖ρ)`. -/
structure ModularFirstLaw where
  ΔS : ℝ
  ΔK : ℝ
  D : ℝ
  /-- **NAMED HYPOTHESIS** (exact first law; to be supplied by `ModularTime`):
  `S(ρ′) − S(ρ) = Δ⟨K⟩ − S(ρ′‖ρ)`. -/
  first_law : ΔS = ΔK - D
  /-- **NAMED HYPOTHESIS** (Klein's inequality): `S(ρ′‖ρ) ≥ 0`. -/
  relEnt_nonneg : 0 ≤ D

/-- **THEOREM** (Casini 2008). `S(ρ′) − S(ρ) ≤ Δ⟨K⟩`. -/
theorem casini_bound (h : ModularFirstLaw) : h.ΔS ≤ h.ΔK := by
  rw [h.first_law]; linarith [h.relEnt_nonneg]

/-- **THEOREM**. The bound is attained exactly when the relative entropy vanishes. -/
theorem casini_eq_iff (h : ModularFirstLaw) : h.ΔS = h.ΔK ↔ h.D = 0 := by
  rw [h.first_law]; constructor <;> intro h' <;> linarith

/-- **THEOREM** (boost energy of a localised excitation). Nonnegative energies `eᵢ` at distances
`xᵢ ∈ [0, R]` from the wedge's edge have boost energy at most `R` times their total. -/
theorem boost_energy_le {ι : Type*} (s : Finset ι) (e x : ι → ℝ) {R : ℝ}
    (he : ∀ i ∈ s, 0 ≤ e i) (hx : ∀ i ∈ s, x i ≤ R) :
    ∑ i ∈ s, x i * e i ≤ R * ∑ i ∈ s, e i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hx i hi) (he i hi)

/-- The Rindler-wedge configuration: the change of modular energy is `2π/(ħc)` times the change
of boost energy `ΔK_b` (energy × length), and the excitation has boost energy at most `E R`. -/
structure WedgeModular (h : ModularFirstLaw) (ħ c E R : ℝ) where
  ΔKb : ℝ
  ħ_pos : 0 < ħ
  c_pos : 0 < c
  /-- **NAMED HYPOTHESIS** (Bisognano–Wichmann 1975, 1976: the wedge's modular Hamiltonian is
  `2π/(ħc)` times its boost generator). -/
  modular_is_boost : h.ΔK = 2 * π / (ħ * c) * ΔKb
  /-- The excitation's boost energy is at most `E R` (from `boost_energy_le` for a localised,
  nonnegative energy density). -/
  boost_le : ΔKb ≤ E * R

/-- **THEOREM** (Bekenstein's bound, Casini's form). `ΔS ≤ 2π E R/(ħc)` (nats). -/
theorem bekenstein_bound {h : ModularFirstLaw} {ħ c E R : ℝ} (w : WedgeModular h ħ c E R) :
    h.ΔS ≤ 2 * π * E * R / (ħ * c) := by
  have h1 := casini_bound h
  rw [w.modular_is_boost] at h1
  have hk : 0 ≤ 2 * π / (ħ * c) := by have := w.ħ_pos; have := w.c_pos; positivity
  have h2 := mul_le_mul_of_nonneg_left w.boost_le hk
  calc h.ΔS ≤ 2 * π / (ħ * c) * w.ΔKb := h1
    _ ≤ 2 * π / (ħ * c) * (E * R) := h2
    _ = 2 * π * E * R / (ħ * c) := by ring

/-- **THEOREM** (thermodynamic units). `k_B ΔS ≤ 2π k_B E R/(ħc)`. -/
theorem bekenstein_bound_kB {h : ModularFirstLaw} {ħ c E R kB : ℝ} (hkB : 0 < kB)
    (w : WedgeModular h ħ c E R) : kB * h.ΔS ≤ 2 * π * kB * E * R / (ħ * c) := by
  have := mul_le_mul_of_nonneg_left (bekenstein_bound w) hkB.le
  calc kB * h.ΔS ≤ kB * (2 * π * E * R / (ħ * c)) := this
    _ = 2 * π * kB * E * R / (ħ * c) := by ring

/-- **THEOREM** (Bekenstein in bits is the floor price of boost charge). For every `κ > 0`,
`(2π E R/(ħc))/ln 2` is the number of floor bits that boost energy `κ (ER/c)` buys at the Unruh
temperature `ħκ/2π` (`TickAction.unruh_floor_bits`, `k_B = 1`). -/
theorem bekenstein_bits_eq_unruh_floor {ħ c E R κ : ℝ} (hħ : 0 < ħ) (hc : 0 < c) (hκ : 0 < κ) :
    2 * π * E * R / (ħ * c) / Real.log 2 =
      κ * (E * R / c) / (ħ * κ / (2 * π) * Real.log 2) := by
  rw [TickAction.unruh_floor_bits hħ hκ rfl]
  have := hc.ne'; have := hħ.ne'; have := (Real.log_pos one_lt_two).ne'
  field_simp

/-- **THEOREM** (the Bekenstein bound as the budget bound). A registration ledger at the Unruh
temperature `ħκ/2π` with `k_B = 1`, whose heat over a stretch is at most the boost energy
`κ (ER/c)`, registers at most `(2π E R/(ħc))/ln 2` bits there: the same number as Bekenstein's
bound in bits. -/
theorem budget_bits_le_bekenstein {P : Type*} [Preorder P] (Rg : RegistrationHeat P)
    (hkB : Rg.kB = 1) {κ c E R : ℝ} (hκ : 0 < κ) (hc : 0 < c)
    (hT : Rg.T = Rg.ħ * κ / (2 * π)) {p q : P} (hpq : p ≤ q)
    (hE : Rg.heat q - Rg.heat p ≤ κ * (E * R / c)) :
    Rg.count.elapsed p q ≤ 2 * π * E * R / (Rg.ħ * c) / Real.log 2 := by
  have h := TickAction.bits_le_boostCharge Rg hkB hκ hT hpq hE
  have e : 2 * π / Real.log 2 * (E * R / c / Rg.ħ) = 2 * π * E * R / (Rg.ħ * c) / Real.log 2 := by
    have := hc.ne'; have := Rg.ħ_pos.ne'; have := (Real.log_pos one_lt_two).ne'
    field_simp
  linarith

open Unification.BlackHole in
/-- **THEOREM** (the Schwarzschild hole saturates the bound). `S_BH = 2π k_B (Mc²) r_s/(ħc)`. -/
theorem schwarzschild_saturates_bekenstein (pc : PhysicalConstants) (M : ℝ) :
    bhEntropy pc M =
      2 * π * pc.kB * massEnergy pc M * schwarzschildRadius pc M / (pc.ħ * pc.c) := by
  unfold bhEntropy massEnergy schwarzschildRadius
  have := pc.hc.ne'; have := pc.hħ.ne'
  field_simp; ring

end Unification.RegistrationCore.CasiniBound

#print axioms Unification.RegistrationCore.CasiniBound.casini_bound
#print axioms Unification.RegistrationCore.CasiniBound.casini_eq_iff
#print axioms Unification.RegistrationCore.CasiniBound.boost_energy_le
#print axioms Unification.RegistrationCore.CasiniBound.bekenstein_bound
#print axioms Unification.RegistrationCore.CasiniBound.bekenstein_bound_kB
#print axioms Unification.RegistrationCore.CasiniBound.bekenstein_bits_eq_unruh_floor
#print axioms Unification.RegistrationCore.CasiniBound.budget_bits_le_bekenstein
#print axioms Unification.RegistrationCore.CasiniBound.schwarzschild_saturates_bekenstein
