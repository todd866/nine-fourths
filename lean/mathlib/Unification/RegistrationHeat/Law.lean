import Unification.RegistrationCore

/-!
# The registration heat law

One structure, `RegistrationHeat`, for any system whose time is a `RegistrationCore.TickCount`
measured in bits and which exports heat at a temperature `T`. Its two fields are the law:

* `clausius`: between any two moments, the heat exported is at least `T · k_B ln 2 · (ticks)`.
  Per tick this is Landauer's floor `k_B T ln 2`; summed over the count it is the Clausius
  inequality `δQ ≥ T dS` with `dS = k_B ln 2 × (registrations)`.
* `paid_only_registered`: where the count does not advance, no heat is exported. This is
  premise 13 of `docs/ONTOLOGY.md`: only what is registered is paid for.

**THEOREMS.**
* `heat_eq_zero_iff`: between two moments, the heat exported is zero exactly when the count does
  not advance. No registration, no heat, no time; and conversely.
* `heat_pos_iff`: heat is exported exactly where a tick is made.
* `landauer_sum_eq_clausius`: Landauer's floor `k_B T ln 2` per tick, times the ticks, is `T` times
  the entropy `k_B ln 2 × (ticks)`. The two forms of the law are one identity.
* `thermalTick`, `tickRate`: the thermal tick `ħ / (k_B T)` and its rate `k_B T / ħ`;
  `landauer_action`: the Landauer floor times the thermal tick is `ħ ln 2` at every temperature.
* `Reversible`: the equality case `δQ = T dS`; `Reversible.heat_eq`.
* `SpeedLimit` (**NAMED HYPOTHESIS**, Margolus–Levitin): a registration that uses energy `E > 0`
  takes at least `π ħ / (2 E)`. `speedLimit_energy_ge`: then a registrar making `ν` registrations
  per unit time pays at least `max (k_B T ln 2) (π ħ ν / 2)` per registration, and
  `landauer_dominates_iff`: the Landauer floor is the larger exactly when
  `ν ≤ (2 ln 2 / π) · k_B T / ħ`. The thermal rate `k_B T / ħ` is the crossover of the two floors
  up to the constant `2 ln 2 / π`; it is not forced to equal `k_B T / ħ` exactly.

**READING.** The parameter of the history is a label (premise 0). The law says nothing about it:
both fields are stated between moments, through the count alone.
-/

namespace Unification.RegistrationCore

open Real

/-- A registering system with a heat ledger. `count` is its time, in bits registered; `heat p` is
the cumulative heat it has exported up to the moment `p`, into surroundings at temperature `T`.
The two last fields are the registration heat law. -/
structure RegistrationHeat (P : Type*) [Preorder P] where
  /-- The system's own count of registrations, in bits. -/
  count : TickCount P
  /-- Boltzmann's constant. -/
  kB : ℝ
  kB_pos : 0 < kB
  /-- The temperature at which heat is exported. -/
  T : ℝ
  T_pos : 0 < T
  /-- Reduced Planck constant. -/
  ħ : ℝ
  ħ_pos : 0 < ħ
  /-- Cumulative heat exported up to each moment. -/
  heat : P → ℝ
  /-- **Landauer summed over the count = Clausius**: `δQ ≥ T · k_B ln 2 · ΔN`. -/
  clausius : ∀ p q, p ≤ q → T * (kB * Real.log 2 * count.elapsed p q) ≤ heat q - heat p
  /-- **Only registrations are paid** (premise 13): no tick, no heat. -/
  paid_only_registered : ∀ p q, p ≤ q → count.elapsed p q = 0 → heat q - heat p = 0

namespace RegistrationHeat

variable {P : Type*} [Preorder P] (R : RegistrationHeat P)

/-- Entropy exported between two moments: `k_B ln 2` per bit registered. -/
noncomputable def entropy (p q : P) : ℝ := R.kB * Real.log 2 * R.count.elapsed p q

/-- Landauer's floor per bit, `k_B T ln 2`. -/
noncomputable def bitCost : ℝ := R.kB * R.T * Real.log 2

/-- The thermal tick `ħ / (k_B T)`. -/
noncomputable def thermalTick : ℝ := R.ħ / (R.kB * R.T)

/-- Ticks per unit time at the thermal rate, `k_B T / ħ`. -/
noncomputable def tickRate : ℝ := R.kB * R.T / R.ħ

theorem bitCost_pos : 0 < R.bitCost :=
  mul_pos (mul_pos R.kB_pos R.T_pos) (Real.log_pos one_lt_two)

theorem entropy_nonneg {p q : P} (h : p ≤ q) : 0 ≤ R.entropy p q :=
  mul_nonneg (mul_nonneg R.kB_pos.le (Real.log_pos one_lt_two).le) (R.count.elapsed_nonneg h)

/-- **THEOREM** (one identity). Landauer's floor per tick times the ticks is `T` times the entropy
`k_B ln 2 × (ticks)`. -/
theorem landauer_sum_eq_clausius (p q : P) :
    R.bitCost * R.count.elapsed p q = R.T * R.entropy p q := by
  unfold bitCost entropy; ring

/-- **THEOREM**. The heat exported is at least Landauer's floor per tick times the ticks. -/
theorem heat_ge_bitCost {p q : P} (h : p ≤ q) :
    R.bitCost * R.count.elapsed p q ≤ R.heat q - R.heat p := by
  rw [landauer_sum_eq_clausius]; exact R.clausius p q h

theorem heat_mono {p q : P} (h : p ≤ q) : R.heat p ≤ R.heat q := by
  have h1 := R.heat_ge_bitCost h
  have h2 := mul_nonneg R.bitCost_pos.le (R.count.elapsed_nonneg h)
  linarith

/-- **THEOREM** (no registration ⇔ no heat). Between two moments, the heat exported is zero
exactly when the count does not advance. -/
theorem heat_eq_zero_iff {p q : P} (h : p ≤ q) :
    R.heat q - R.heat p = 0 ↔ R.count.elapsed p q = 0 := by
  refine ⟨fun h0 => ?_, R.paid_only_registered p q h⟩
  have h1 := R.heat_ge_bitCost h
  rw [h0] at h1
  have h2 := R.count.elapsed_nonneg h
  have h3 : R.count.elapsed p q ≤ 0 := by
    by_contra hn
    push Not at hn
    have := mul_pos R.bitCost_pos hn
    linarith
  linarith

/-- **THEOREM**. Heat is exported exactly where a tick is made. -/
theorem heat_pos_iff {p q : P} (h : p ≤ q) :
    0 < R.heat q - R.heat p ↔ 0 < R.count.elapsed p q := by
  have hh := sub_nonneg.2 (R.heat_mono h)
  have hc := R.count.elapsed_nonneg h
  rw [hh.lt_iff_ne', hc.lt_iff_ne', Ne, Ne, R.heat_eq_zero_iff h]

theorem tickRate_mul_thermalTick : R.tickRate * R.thermalTick = 1 := by
  have := R.ħ_pos.ne'; have := R.kB_pos.ne'; have := R.T_pos.ne'
  unfold tickRate thermalTick; field_simp

/-- **THEOREM**. Landauer's floor times the thermal tick is `ħ ln 2`, whatever the temperature. -/
theorem landauer_action : R.bitCost * R.thermalTick = R.ħ * Real.log 2 := by
  have := R.kB_pos.ne'; have := R.T_pos.ne'
  unfold bitCost thermalTick; field_simp

/-- The reversible (equilibrium) case: the Clausius relation holds with equality. -/
def Reversible : Prop := ∀ p q, p ≤ q → R.heat q - R.heat p = R.T * R.entropy p q

theorem Reversible.heat_eq {R : RegistrationHeat P} (hR : R.Reversible) {p q : P} (h : p ≤ q) :
    R.heat q - R.heat p = R.bitCost * R.count.elapsed p q := by
  rw [hR p q h, landauer_sum_eq_clausius]

/-- Build a reversible ledger: heat is `T · k_B ln 2 ×` the count. -/
noncomputable def ofCount (A : TickCount P) {kB T ħ : ℝ} (hk : 0 < kB) (hT : 0 < T) (hħ : 0 < ħ) :
    RegistrationHeat P where
  count := A
  kB := kB
  kB_pos := hk
  T := T
  T_pos := hT
  ħ := ħ
  ħ_pos := hħ
  heat p := T * (kB * Real.log 2 * A.count p)
  clausius p q _ := by simp only [TickCount.elapsed]; ring_nf; exact le_rfl
  paid_only_registered p q _ h := by
    simp only [TickCount.elapsed] at h
    have : A.count q = A.count p := by linarith
    rw [this]; ring

theorem ofCount_reversible (A : TickCount P) {kB T ħ : ℝ} (hk : 0 < kB) (hT : 0 < T)
    (hħ : 0 < ħ) : (ofCount A hk hT hħ).Reversible := by
  intro p q _
  simp only [ofCount, entropy, TickCount.elapsed]; ring

end RegistrationHeat

/-! ## The speed limit (named hypothesis) -/

/-- **NAMED HYPOTHESIS** (Margolus–Levitin 1998). A registration that uses energy `E > 0` above
the ground state takes at least the time `π ħ / (2 E)` to complete. Not proved here. -/
def SpeedLimit (ħ : ℝ) (E duration : ℝ) : Prop := Real.pi * ħ / (2 * E) ≤ duration

/-- **THEOREM** (two floors). Let each registration at temperature `T` use energy `E ≥ k_B T ln 2`
(Landauer) and take time `1 / ν`, and let the speed limit hold. Then
`E ≥ max (k_B T ln 2) (π ħ ν / 2)`. -/
theorem speedLimit_energy_ge {ħ kB T E ν : ℝ} (hE : 0 < E) (hν : 0 < ν)
    (hL : kB * T * Real.log 2 ≤ E) (hS : SpeedLimit ħ E (1 / ν)) :
    max (kB * T * Real.log 2) (Real.pi * ħ * ν / 2) ≤ E := by
  refine max_le hL ?_
  unfold SpeedLimit at hS
  rw [div_le_div_iff₀ (by positivity) hν, one_mul] at hS
  linarith

/-- **THEOREM** (the thermal rate is the crossover). The Landauer floor `k_B T ln 2` is the larger
of the two floors exactly when the rate is at most `(2 ln 2 / π) · k_B T / ħ`. -/
theorem landauer_dominates_iff {ħ kB T ν : ℝ} (hħ : 0 < ħ) :
    Real.pi * ħ * ν / 2 ≤ kB * T * Real.log 2 ↔
      ν ≤ 2 * Real.log 2 / Real.pi * (kB * T / ħ) := by
  have hπ := Real.pi_pos
  constructor
  · intro h
    rw [show 2 * Real.log 2 / Real.pi * (kB * T / ħ) = (kB * T * Real.log 2) / (Real.pi * ħ / 2)
      by field_simp]
    rw [le_div_iff₀ (by positivity)]
    linarith
  · intro h
    rw [show 2 * Real.log 2 / Real.pi * (kB * T / ħ) = (kB * T * Real.log 2) / (Real.pi * ħ / 2)
      by field_simp] at h
    rw [le_div_iff₀ (by positivity)] at h
    linarith

end Unification.RegistrationCore

#print axioms Unification.RegistrationCore.RegistrationHeat.landauer_sum_eq_clausius
#print axioms Unification.RegistrationCore.RegistrationHeat.heat_eq_zero_iff
#print axioms Unification.RegistrationCore.RegistrationHeat.heat_pos_iff
#print axioms Unification.RegistrationCore.RegistrationHeat.landauer_action
#print axioms Unification.RegistrationCore.RegistrationHeat.Reversible.heat_eq
#print axioms Unification.RegistrationCore.RegistrationHeat.ofCount_reversible
#print axioms Unification.RegistrationCore.speedLimit_energy_ge
#print axioms Unification.RegistrationCore.landauer_dominates_iff
