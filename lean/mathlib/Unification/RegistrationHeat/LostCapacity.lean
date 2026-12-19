import Unification.RegistrationHeat.EntropyFirstLaw
import Unification.RegistrationHeat.RadiationHorizon
import Unification.RegistrationHeat.LinkArea

/-!
# The horizon's entropy is the outside's lost capacity to register

Premise 6: "the inside count runs on while the outside count stops." At a horizon the outside
registers nothing more of what crosses. The horizon need register nothing: its count is the
registrations the outside can no longer make. Read here (READING, the lead's) as a capacity: the
supremum, over every record the outside could have kept at the horizon's temperature, of the bits
it could have registered from the energy that crossed. Not the tally of any one record.

**§1. The capacity of a heat-law record.** `abstractBits kB T E`: the bits registered over a
stretch by any `RegistrationHeat` at `(k_B, T)` whose heat over the stretch is drawn from at most
`E`. `lostCapacity kB T E` is their supremum.
* `lostCapacity_eq`: for `E ≥ 0` it is `E / (k_B T ln 2)`. Upper bound `bits_le_budget`; the
  supremum is attained by the record that pays exactly the floor (`floorRecord`,
  `lostCapacity_isGreatest`): in the abstract ledger the ceiling is an instance.
* `lostCapacity_of_neg`: for `E < 0` no record qualifies and the capacity is `0`.
* `wholeCapacity_eq`: counted in whole bits, the capacity is `⌊E / (k_B T ln 2)⌋`, attained.
* `lostCapacity_add`, `lostCapacity_sum`, `lostCapacity_mono`: additive over crossings and
  monotone in the energy; `capacityCount`: along any history of nonnegative, nondecreasing crossed
  energy the capacity is a `TickCount` (it never falls), and `capacityLedger` is a reversible
  `RegistrationHeat` saturating `bits_eq_budget_iff` exactly.

**§2. The capacity of the quantum record.** A finite cut with faithful reference state `ρ` (the
equilibrium state, folds 1–2). A crossing takes it to `σ`; the heat drawn is
`k_B T (⟨K_ρ⟩_σ − ⟨K_ρ⟩_ρ)` and the bits registered are `(S(σ) − S(ρ))/ln 2`, the ledger of
section T. A history is any finite family of crossings, each drawing nonnegative heat, the total at
most `E`.
* `qBits_eq`: bits `= heat / (k_B T ln 2) − D(σ ‖ ρ) / ln 2` (section T's first law).
* `quantumCapacity_eq`: if some state takes heat from `ρ` (`CanTakeHeat ρ`), the supremum is
  `E / (k_B T ln 2)`. The lower bound is the quasi-static family: `E` taken in `n` equal crossings
  along the mixture `(1 − ε) ρ + ε τ`, total deficit at most `K / n` (`quasiStatic_bits_ge`).
* `quantum_not_attained`: for `E > 0` no history reaches it: every crossing that draws heat changes
  the state, and every change costs a strictly positive relative entropy.
* `quantumCapacity_of_not_canTakeHeat`: if no state takes heat from `ρ` (the maximally mixed
  reference, for example) the capacity is `0`.
* `capacity_sub_qBits`: the capacity of a crossing's heat less the bits the cut's own state gains
  is exactly `D(σ ‖ ρ)/ln 2`.

**§3. The capacity ledger at a horizon.** `capacityBits H k`: the lost capacity of `δQ(k)` at
`T_U` (`k_B = 1`).
* `capacity_heat_law_iff`: `δQ = T_U ln 2 · bits` holds exactly where `δQ ≥ 0` (`NullEnergy`). With
  it: `capacity_heat_law`, `toPencilRegistration`, `einstein_of_capacity_area`.
* `capacity_tick_cost`, `energyIsTickCost_capacity`, `capacity_lostHeat_eq_boostFlux`: section N's
  `EnergyIsTickCost` is a theorem of the ledger (the capacity per unit label of a crossing of
  energy `e` is `κ e / (T ln 2)`).
* Light: `capacity_of_stream` (the count of a stream is `(2π/(ħ ln 2)) c N e (ℓ·k)²`, with no
  absorber anywhere), `capacity_eq_absorbers_iff` (it agrees with section N's absorbers' ledger
  exactly when `f = 1`), `capacity_area_law_iff` (the area law reads section N's
  `area_law_iff_fraction` at `f = 1`), `capacity_unabsorbed_pos` (light the old ledger left at
  zero is charged).

**§4. Einstein's equation on the capacity ledger.**
* `einstein_iff_capacity_area`: with `NullEnergy` at every point, Einstein's equation with
  coupling `2π/(ħ σ ln 2)` holds exactly when `capacity = σ δA` on every null generator.
* `CapacityBoundary`, `capacity_area_of_links`, `einstein_of_capacity_links`: with the boundary
  record (`NoInterior`) holding one entry per whole bit of lost capacity, the area statement
  `LinksAreCapacity` (`|δA − a · links gained| < a`) gives the exact `capacity = δA / a`, hence
  Einstein's equation.

**§5. The speed limit.** `rateBits`: records that pay at least `π ħ ν / 2` per registration (the
summed form of `speedLimit_energy_ge` at rate `ν`). `rateCapacity_eq`: their supremum is
`E / max (k_B T ln 2) (π ħ ν / 2)`; `rateCapacity_eq_iff`: it is the capacity exactly when
`ν ≤ (2 ln 2 / π) k_B T / ħ`; `thermal_rate_capacity`: at the thermal rate `k_B T / ħ` it is
`(2 ln 2 / π)` of the capacity, strictly less.

**§6. Units.** `capacity_nats`: the capacity in nats, `E / (k_B T)`, has no base;
`baseCapacity_mul_log`: in any base `b > 1` the capacity times `ln b` is the same number. Only a
count of whole units sees the base: `whole_base_matters`.
-/

namespace Unification.RegistrationCore.LostCapacity

open Unification.RegistrationCore Unification.RegistrationCore.TickAction
open MeasurementAsErasure Matrix Filter Unification.RegistrationCore.ModularFlow
open Unification.RegistrationCore.EntropyFirstLaw
open scoped ComplexOrder

noncomputable section

/-! ## §1. The capacity of a heat-law record -/

/-- The bits a heat-law record at `(k_B, T)` registers over a stretch whose heat is drawn from at
most `E`: the record, its history and the stretch range over everything. -/
def abstractBits (kB T E : ℝ) : Set ℝ :=
  {N | ∃ (P : Type) (_ : Preorder P) (R : RegistrationHeat P) (p q : P),
    R.kB = kB ∧ R.T = T ∧ p ≤ q ∧ R.heat q - R.heat p ≤ E ∧ N = R.count.elapsed p q}

/-- **The lost capacity**: the supremum of `abstractBits`. -/
def lostCapacity (kB T E : ℝ) : ℝ := sSup (abstractBits kB T E)

/-- The floor price of a bit, `k_B T ln 2`. -/
def floorPrice (kB T : ℝ) : ℝ := kB * T * Real.log 2

theorem floorPrice_pos {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T) : 0 < floorPrice kB T :=
  mul_pos (mul_pos hk hT) (Real.log_pos one_lt_two)

/-- **THEOREM** (the ceiling). Every element of `abstractBits` is at most `E / (k_B T ln 2)`. -/
theorem abstractBits_le {kB T E N : ℝ} (hN : N ∈ abstractBits kB T E) :
    N ≤ E / floorPrice kB T := by
  obtain ⟨P, _, R, p, q, hk, hT, hpq, hE, rfl⟩ := hN
  have h := bits_le_budget R hpq hE
  rwa [RegistrationHeat.bitCost, hk, hT] at h

/-- The two-moment count `false ↦ 0`, `true ↦ n`. -/
def stepCount {n : ℝ} (hn : 0 ≤ n) : TickCount Bool where
  count b := if b then n else 0
  mono := by
    intro a b h
    cases a <;> cases b
    · exact le_rfl
    · simpa using hn
    · exact absurd h (by decide)
    · exact le_rfl

/-- **CONSTRUCTION** (the record that pays exactly the floor). Two moments; `n` bits; heat
`k_B T ln 2` per bit. -/
def floorRecord {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T) {n : ℝ} (hn : 0 ≤ n) : RegistrationHeat Bool :=
  RegistrationHeat.ofCount (stepCount hn) hk hT one_pos

theorem floorRecord_elapsed {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T) {n : ℝ} (hn : 0 ≤ n) :
    (floorRecord hk hT hn).count.elapsed false true = n := by
  simp [floorRecord, RegistrationHeat.ofCount, TickCount.elapsed, stepCount]

theorem floorRecord_heat {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T) {n : ℝ} (hn : 0 ≤ n) :
    (floorRecord hk hT hn).heat true - (floorRecord hk hT hn).heat false = floorPrice kB T * n := by
  simp [floorRecord, RegistrationHeat.ofCount, stepCount, floorPrice]; ring

theorem floorRecord_reversible {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T) {n : ℝ} (hn : 0 ≤ n) :
    (floorRecord hk hT hn).Reversible :=
  RegistrationHeat.ofCount_reversible _ hk hT one_pos

/-- **THEOREM** (the ceiling is a record). For `E ≥ 0`, `E / (k_B T ln 2)` is an element of
`abstractBits`: the floor record with that many bits draws exactly `E`. -/
theorem ceiling_mem {kB T E : ℝ} (hk : 0 < kB) (hT : 0 < T) (hE : 0 ≤ E) :
    E / floorPrice kB T ∈ abstractBits kB T E := by
  have hf := floorPrice_pos hk hT
  have hn : 0 ≤ E / floorPrice kB T := div_nonneg hE hf.le
  refine ⟨Bool, inferInstance, floorRecord hk hT hn, false, true, rfl, rfl, by decide, ?_,
    (floorRecord_elapsed hk hT hn).symm⟩
  rw [floorRecord_heat, mul_div_cancel₀ _ hf.ne']

/-- **THEOREM**. For `E ≥ 0` the ceiling is the greatest element. -/
theorem lostCapacity_isGreatest {kB T E : ℝ} (hk : 0 < kB) (hT : 0 < T) (hE : 0 ≤ E) :
    IsGreatest (abstractBits kB T E) (E / floorPrice kB T) :=
  ⟨ceiling_mem hk hT hE, fun _ h => abstractBits_le h⟩

/-- **THEOREM** (the lost capacity). For `E ≥ 0`, `lostCapacity k_B T E = E / (k_B T ln 2)`. -/
theorem lostCapacity_eq {kB T E : ℝ} (hk : 0 < kB) (hT : 0 < T) (hE : 0 ≤ E) :
    lostCapacity kB T E = E / floorPrice kB T :=
  (lostCapacity_isGreatest hk hT hE).csSup_eq

/-- **THEOREM**. No record draws a negative budget (its heat never falls), so for `E < 0` the set
is empty and the capacity is `0`. -/
theorem abstractBits_of_neg {kB T E : ℝ} (hE : E < 0) : abstractBits kB T E = ∅ := by
  ext N
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨P, _, R, p, q, -, -, hpq, hle, -⟩
  have := R.heat_mono hpq
  linarith

theorem lostCapacity_of_neg {kB T E : ℝ} (hE : E < 0) : lostCapacity kB T E = 0 := by
  rw [lostCapacity, abstractBits_of_neg hE, Real.sSup_empty]

/-- **THEOREM**. In general `lostCapacity k_B T E = max E 0 / (k_B T ln 2)`. -/
theorem lostCapacity_eq_max {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T) (E : ℝ) :
    lostCapacity kB T E = max E 0 / floorPrice kB T := by
  rcases le_or_gt 0 E with hE | hE
  · rw [lostCapacity_eq hk hT hE, max_eq_left hE]
  · rw [lostCapacity_of_neg hE, max_eq_right hE.le, zero_div]

theorem lostCapacity_nonneg {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T) (E : ℝ) :
    0 ≤ lostCapacity kB T E := by
  rw [lostCapacity_eq_max hk hT]
  exact div_nonneg (le_max_right _ _) (floorPrice_pos hk hT).le

/-- **THEOREM** (additive over crossings). -/
theorem lostCapacity_add {kB T E₁ E₂ : ℝ} (hk : 0 < kB) (hT : 0 < T) (h₁ : 0 ≤ E₁) (h₂ : 0 ≤ E₂) :
    lostCapacity kB T (E₁ + E₂) = lostCapacity kB T E₁ + lostCapacity kB T E₂ := by
  rw [lostCapacity_eq hk hT (add_nonneg h₁ h₂), lostCapacity_eq hk hT h₁, lostCapacity_eq hk hT h₂,
    add_div]

/-- **THEOREM** (additive over any finite family of crossings). -/
theorem lostCapacity_sum {ι : Type*} (s : Finset ι) {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T)
    (E : ι → ℝ) (hE : ∀ i ∈ s, 0 ≤ E i) :
    lostCapacity kB T (∑ i ∈ s, E i) = ∑ i ∈ s, lostCapacity kB T (E i) := by
  rw [lostCapacity_eq hk hT (Finset.sum_nonneg hE), Finset.sum_div]
  exact Finset.sum_congr rfl fun i hi => (lostCapacity_eq hk hT (hE i hi)).symm

/-- **THEOREM** (monotone in the energy). -/
theorem lostCapacity_mono {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T) : Monotone (lostCapacity kB T) := by
  intro a b h
  rw [lostCapacity_eq_max hk hT, lostCapacity_eq_max hk hT]
  exact div_le_div_of_nonneg_right (max_le_max h le_rfl) (floorPrice_pos hk hT).le

/-- **CONSTRUCTION** (the count never falls). Along any history whose crossed energy is
nondecreasing, the lost capacity is a `TickCount`. -/
def capacityCount {P : Type*} [Preorder P] {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T) (E : P → ℝ)
    (hE : Monotone E) : TickCount P where
  count p := lostCapacity kB T (E p)
  mono := (lostCapacity_mono hk hT).comp hE

/-- **CONSTRUCTION** (the capacity ledger is a heat-law record). Along a history of nonnegative,
nondecreasing crossed energy `E`, count = lost capacity, heat = energy crossed. -/
def capacityLedger {P : Type*} [Preorder P] {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T) (E : P → ℝ)
    (hE : Monotone E) (h0 : ∀ p, 0 ≤ E p) : RegistrationHeat P where
  count := capacityCount hk hT E hE
  kB := kB
  kB_pos := hk
  T := T
  T_pos := hT
  ħ := 1
  ħ_pos := one_pos
  heat := E
  clausius p q _ := by
    simp only [TickCount.elapsed, capacityCount]
    rw [lostCapacity_eq hk hT (h0 q), lostCapacity_eq hk hT (h0 p)]
    have hf := floorPrice_pos hk hT
    rw [← sub_div, show T * (kB * Real.log 2 * ((E q - E p) / floorPrice kB T)) = E q - E p by
      unfold floorPrice; field_simp]
  paid_only_registered p q _ h := by
    simp only [TickCount.elapsed, capacityCount] at h
    rw [lostCapacity_eq hk hT (h0 q), lostCapacity_eq hk hT (h0 p), ← sub_div,
      div_eq_zero_iff] at h
    rcases h with h | h
    · exact h
    · exact absurd h (floorPrice_pos hk hT).ne'

/-- **THEOREM**. The capacity ledger is reversible: every bit at the floor. -/
theorem capacityLedger_reversible {P : Type*} [Preorder P] {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T)
    (E : P → ℝ) (hE : Monotone E) (h0 : ∀ p, 0 ≤ E p) :
    (capacityLedger hk hT E hE h0).Reversible := by
  intro p q _
  simp only [capacityLedger, RegistrationHeat.entropy, TickCount.elapsed, capacityCount]
  rw [lostCapacity_eq hk hT (h0 q), lostCapacity_eq hk hT (h0 p), ← sub_div]
  have hf := floorPrice_pos hk hT
  unfold floorPrice at hf ⊢; field_simp

/-- **THEOREM** (saturation, exactly). Over every stretch the capacity ledger registers exactly the
budget bound for the energy that crossed: `bits_eq_budget_iff` holds with `E = ΔE`. -/
theorem capacityLedger_saturates {P : Type*} [Preorder P] {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T)
    (E : P → ℝ) (hE : Monotone E) (h0 : ∀ p, 0 ≤ E p) {p q : P} (hpq : p ≤ q) :
    (capacityLedger hk hT E hE h0).count.elapsed p q =
      (E q - E p) / (capacityLedger hk hT E hE h0).bitCost := by
  have h := (capacityLedger_reversible hk hT E hE h0).heat_eq hpq
  have hb := (capacityLedger hk hT E hE h0).bitCost_pos
  change E q - E p = _ at h
  rw [h, mul_div_cancel_left₀ _ hb.ne']

/-! ### Whole bits -/

/-- The whole bits a heat-law record at `(k_B, T)` registers from at most `E`. -/
def wholeBits (kB T E : ℝ) : Set ℕ := {n | (n : ℝ) ∈ abstractBits kB T E}

/-- The capacity in whole bits. -/
def wholeCapacity (kB T E : ℝ) : ℕ := sSup (wholeBits kB T E)

/-- **THEOREM** (whole bits: the floor). For `E ≥ 0` the whole-bit capacity is
`⌊E / (k_B T ln 2)⌋`, attained. -/
theorem wholeCapacity_isGreatest {kB T E : ℝ} (hk : 0 < kB) (hT : 0 < T) (hE : 0 ≤ E) :
    IsGreatest (wholeBits kB T E) ⌊E / floorPrice kB T⌋₊ := by
  have hf := floorPrice_pos hk hT
  refine ⟨?_, fun n hn => Nat.le_floor (abstractBits_le hn)⟩
  have hn : (0 : ℝ) ≤ (⌊E / floorPrice kB T⌋₊ : ℝ) := Nat.cast_nonneg _
  refine ⟨Bool, inferInstance, floorRecord hk hT hn, false, true, rfl, rfl, by decide, ?_,
    (floorRecord_elapsed hk hT hn).symm⟩
  rw [floorRecord_heat]
  have := Nat.floor_le (div_nonneg hE hf.le)
  calc floorPrice kB T * ⌊E / floorPrice kB T⌋₊ ≤ floorPrice kB T * (E / floorPrice kB T) :=
        mul_le_mul_of_nonneg_left this hf.le
    _ = E := mul_div_cancel₀ _ hf.ne'

theorem wholeCapacity_eq {kB T E : ℝ} (hk : 0 < kB) (hT : 0 < T) (hE : 0 ≤ E) :
    wholeCapacity kB T E = ⌊E / floorPrice kB T⌋₊ :=
  (wholeCapacity_isGreatest hk hT hE).csSup_eq

/-- **THEOREM**. Whole bits lie within one bit below the capacity. -/
theorem wholeCapacity_gap {kB T E : ℝ} (hk : 0 < kB) (hT : 0 < T) (hE : 0 ≤ E) :
    (wholeCapacity kB T E : ℝ) ≤ lostCapacity kB T E ∧
      lostCapacity kB T E - wholeCapacity kB T E < 1 := by
  rw [wholeCapacity_eq hk hT hE, lostCapacity_eq hk hT hE]
  have h0 := div_nonneg hE (floorPrice_pos hk hT).le
  exact ⟨Nat.floor_le h0, by linarith [Nat.lt_floor_add_one (E / floorPrice kB T)]⟩

/-! ## §2. The capacity of the quantum record -/

section Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The heat a crossing draws when it takes the cut from its reference state `ρ` to `σ`: the
modular energy gained, times `k_B T`. `ρ` is the equilibrium state at `T` of the Hamiltonian
`k_B T K_ρ`. -/
def qHeat (kB T : ℝ) (ρ σ : DensityMatrix ι) : ℝ := kB * T * (modEnergy ρ σ - modEnergy ρ ρ)

/-- The bits the cut's state gains: `(S(σ) − S(ρ)) / ln 2`. -/
def qBits (ρ σ : DensityMatrix ι) : ℝ :=
  (vonNeumannEntropy σ - vonNeumannEntropy ρ) / Real.log 2

/-- **THEOREM** (section T's first law, in this ledger). `bits = heat/(k_B T ln 2) − D(σ‖ρ)/ln 2`. -/
theorem qBits_eq {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T) (ρ σ : DensityMatrix ι) :
    qBits ρ σ = qHeat kB T ρ σ / floorPrice kB T - quantumRelEnt σ ρ / Real.log 2 := by
  have hl := (Real.log_pos one_lt_two).ne'
  unfold qBits qHeat floorPrice
  rw [first_law]
  field_simp

/-- **THEOREM**. Each crossing registers at most the floor count of its heat. -/
theorem qBits_le {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T) {ρ : DensityMatrix ι} (hf : Faithful ρ)
    (σ : DensityMatrix ι) : qBits ρ σ ≤ qHeat kB T ρ σ / floorPrice kB T := by
  rw [qBits_eq hk hT]
  have := relEnt_nonneg hf σ
  have hl := Real.log_pos one_lt_two
  linarith [div_nonneg this hl.le]

/-- **THEOREM**. With equality exactly when the crossing leaves the state unchanged. -/
theorem qBits_lt {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T) {ρ : DensityMatrix ι} (hf : Faithful ρ)
    {σ : DensityMatrix ι} (hσ : σ ≠ ρ) : qBits ρ σ < qHeat kB T ρ σ / floorPrice kB T := by
  rw [qBits_eq hk hT]
  have h0 := (quantumRelEnt_nonneg_and_eq_zero_iff (ker_of_faithful hf σ))
  have hpos : 0 < quantumRelEnt σ ρ := lt_of_le_of_ne h0.1 (fun h => hσ (h0.2.1 h.symm))
  have hl := Real.log_pos one_lt_two
  linarith [div_pos hpos hl]

theorem qHeat_self (kB T : ℝ) (ρ : DensityMatrix ι) : qHeat kB T ρ ρ = 0 := by
  simp [qHeat]

/-- The bits of all histories of crossings from `ρ` at `(k_B, T)`: finitely many crossings, each
drawing nonnegative heat, the total at most `E`. -/
def quantumBits (kB T : ℝ) (ρ : DensityMatrix ι) (E : ℝ) : Set ℝ :=
  {N | ∃ (n : ℕ) (σ : Fin n → DensityMatrix ι), (∀ i, 0 ≤ qHeat kB T ρ (σ i)) ∧
    ∑ i, qHeat kB T ρ (σ i) ≤ E ∧ N = ∑ i, qBits ρ (σ i)}

/-- **The quantum lost capacity**: the supremum of `quantumBits`. -/
def quantumCapacity (kB T : ℝ) (ρ : DensityMatrix ι) (E : ℝ) : ℝ := sSup (quantumBits kB T ρ E)

/-- **THEOREM** (the ceiling). -/
theorem quantumBits_le {kB T E N : ℝ} (hk : 0 < kB) (hT : 0 < T) {ρ : DensityMatrix ι}
    (hf : Faithful ρ) (hN : N ∈ quantumBits kB T ρ E) : N ≤ E / floorPrice kB T := by
  obtain ⟨n, σ, -, hE, rfl⟩ := hN
  calc ∑ i, qBits ρ (σ i) ≤ ∑ i, qHeat kB T ρ (σ i) / floorPrice kB T :=
        Finset.sum_le_sum fun i _ => qBits_le hk hT hf (σ i)
    _ = (∑ i, qHeat kB T ρ (σ i)) / floorPrice kB T := by rw [Finset.sum_div]
    _ ≤ E / floorPrice kB T := div_le_div_of_nonneg_right hE (floorPrice_pos hk hT).le

/-- **THEOREM** (never attained for `E > 0`). Every history registers strictly fewer bits than the
ceiling: either it draws less than `E`, or some crossing draws heat, changes the state, and pays a
positive relative entropy. -/
theorem quantum_not_attained {kB T E N : ℝ} (hk : 0 < kB) (hT : 0 < T) {ρ : DensityMatrix ι}
    (hf : Faithful ρ) (hE : 0 < E) (hN : N ∈ quantumBits kB T ρ E) : N < E / floorPrice kB T := by
  obtain ⟨n, σ, h0, hle, rfl⟩ := hN
  have hfp := floorPrice_pos hk hT
  have hsum : ∑ i, qBits ρ (σ i) ≤ (∑ i, qHeat kB T ρ (σ i)) / floorPrice kB T := by
    rw [Finset.sum_div]; exact Finset.sum_le_sum fun i _ => qBits_le hk hT hf (σ i)
  rcases hle.lt_or_eq with hlt | heq
  · exact lt_of_le_of_lt hsum (div_lt_div_of_pos_right hlt hfp)
  · obtain ⟨j, hj⟩ : ∃ j, 0 < qHeat kB T ρ (σ j) := by
      by_contra hno
      push Not at hno
      have : ∑ i, qHeat kB T ρ (σ i) = 0 :=
        Finset.sum_eq_zero fun i _ => le_antisymm (hno i) (h0 i)
      linarith
    have hne : σ j ≠ ρ := by
      rintro h; rw [h, qHeat_self] at hj; exact lt_irrefl _ hj
    rw [← heq, Finset.sum_div]
    exact Finset.sum_lt_sum (fun i _ => qBits_le hk hT hf (σ i))
      ⟨j, Finset.mem_univ _, qBits_lt hk hT hf hne⟩

/-- Some state takes heat from `ρ`: `⟨K_ρ⟩_τ > ⟨K_ρ⟩_ρ` for some `τ`. -/
def CanTakeHeat (ρ : DensityMatrix ι) : Prop := ∃ τ : DensityMatrix ι, modEnergy ρ ρ < modEnergy ρ τ

/-- The mixture `(1 − ε) ρ + ε τ`, `0 ≤ ε ≤ 1`. -/
def mix (ρ τ : DensityMatrix ι) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : DensityMatrix ι where
  mat := ((1 - ε : ℝ) : ℂ) • ρ.mat + ((ε : ℝ) : ℂ) • τ.mat
  posSemidef := by
    refine Matrix.PosSemidef.add (ρ.posSemidef.smul ?_) (τ.posSemidef.smul ?_)
    · exact_mod_cast (sub_nonneg.2 h1)
    · exact_mod_cast h0
  trace_eq_one := by
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ρ.trace_eq_one, τ.trace_eq_one]
    simp

theorem mix_mat_line (ρ τ : DensityMatrix ι) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    (mix ρ τ h0 h1).mat = ρ.mat + (ε : ℂ) • (τ.mat - ρ.mat) := by
  simp only [mix, smul_sub, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  abel

theorem modEnergy_mix (ρ τ : DensityMatrix ι) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    modEnergy ρ (mix ρ τ h0 h1) - modEnergy ρ ρ = ε * (modEnergy ρ τ - modEnergy ρ ρ) := by
  simp only [modEnergy, mix, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
  ring

/-- **THEOREM** (the quasi-static family). Take `E ≥ 0` in `n ≥ 1` equal crossings along the
mixture toward `τ`, with `Δ = ⟨K_ρ⟩_τ − ⟨K_ρ⟩_ρ > 0` and `n ≥ E/(k_B T Δ)`. The history draws
exactly `E` and registers at least `E/(k_B T ln 2) − K/n` bits, with
`K = (E/(k_B T Δ))² · Re tr(δ ρ⁻¹ δ) / ln 2`, `δ = τ − ρ`. -/
theorem quasiStatic_bits_ge {kB T E : ℝ} (hk : 0 < kB) (hT : 0 < T) (hE : 0 ≤ E)
    {ρ τ : DensityMatrix ι} (hf : Faithful ρ) (hτ : modEnergy ρ ρ < modEnergy ρ τ) {n : ℕ}
    (hn : 0 < n) (hlarge : E / (kB * T * (modEnergy ρ τ - modEnergy ρ ρ)) ≤ n) :
    ∃ N ∈ quantumBits kB T ρ E, E / floorPrice kB T -
      (E / (kB * T * (modEnergy ρ τ - modEnergy ρ ρ))) ^ 2 *
        chiDir ρ (τ.mat - ρ.mat) / Real.log 2 / n ≤ N := by
  set Δ := modEnergy ρ τ - modEnergy ρ ρ with hΔ
  have hΔpos : 0 < Δ := sub_pos.2 hτ
  have hkT : 0 < kB * T := mul_pos hk hT
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set ε : ℝ := E / (kB * T * Δ) / n with hε
  have hε0 : 0 ≤ ε := div_nonneg (div_nonneg hE (mul_pos hkT hΔpos).le) hnR.le
  have hε1 : ε ≤ 1 := by rw [hε, div_le_one hnR]; exact hlarge
  set σ := mix ρ τ hε0 hε1
  have hheat : qHeat kB T ρ σ = E / n := by
    rw [qHeat, modEnergy_mix, ← hΔ, hε]; field_simp
  have hl := Real.log_pos one_lt_two
  refine ⟨∑ _i : Fin n, qBits ρ σ, ⟨n, fun _ => σ, fun _ => by rw [hheat]; positivity,
    by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hheat];
       rw [mul_div_cancel₀ _ hnR.ne'], rfl⟩, ?_⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, qBits_eq hk hT, hheat]
  have hD := (relEnt_le_line hf (mix_mat_line ρ τ hε0 hε1)).2
  have key : (n : ℝ) * (quantumRelEnt σ ρ / Real.log 2) ≤
      (E / (kB * T * Δ)) ^ 2 * chiDir ρ (τ.mat - ρ.mat) / Real.log 2 / n := by
    have h1 : (n : ℝ) * (ε ^ 2 * chiDir ρ (τ.mat - ρ.mat) / Real.log 2) =
        (E / (kB * T * Δ)) ^ 2 * chiDir ρ (τ.mat - ρ.mat) / Real.log 2 / n := by
      rw [hε]; field_simp
    rw [← h1]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hD hl.le) hnR.le
  have e : (n : ℝ) * (E / n / floorPrice kB T - quantumRelEnt σ ρ / Real.log 2) =
      E / floorPrice kB T - n * (quantumRelEnt σ ρ / Real.log 2) := by
    field_simp
  rw [e]; linarith

/-- **THEOREM** (the quantum lost capacity). For a faithful reference state that can take heat and
`E ≥ 0`, the supremum over histories is `E / (k_B T ln 2)`. -/
theorem quantumCapacity_eq {kB T E : ℝ} (hk : 0 < kB) (hT : 0 < T) (hE : 0 ≤ E)
    {ρ : DensityMatrix ι} (hf : Faithful ρ) (hρ : CanTakeHeat ρ) :
    quantumCapacity kB T ρ E = E / floorPrice kB T := by
  obtain ⟨τ, hτ⟩ := hρ
  have hbdd : BddAbove (quantumBits kB T ρ E) :=
    ⟨E / floorPrice kB T, fun _ h => quantumBits_le hk hT hf h⟩
  refine le_antisymm (csSup_le ?_ fun _ h => quantumBits_le hk hT hf h) ?_
  · -- nonempty: the empty history
    exact ⟨0, 0, Fin.elim0, fun i => i.elim0, by simpa using hE, by simp⟩
  · set K := (E / (kB * T * (modEnergy ρ τ - modEnergy ρ ρ))) ^ 2 *
      chiDir ρ (τ.mat - ρ.mat) / Real.log 2
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (max (max 1 (E / (kB * T * (modEnergy ρ τ - modEnergy ρ ρ))))
      (|K| / δ))
    have hn1 : (1 : ℝ) < n := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hnpos : 0 < n := by exact_mod_cast (lt_trans zero_lt_one hn1)
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    obtain ⟨N, hN, hge⟩ := quasiStatic_bits_ge hk hT hE hf hτ hnpos
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn.le))
    have hKn : K / n ≤ δ := by
      have h2 : |K| / δ < n := lt_of_le_of_lt (le_max_right _ _) hn
      rw [div_le_iff₀ hnR]
      rw [div_lt_iff₀ hδ] at h2
      linarith [le_abs_self K]
    have := le_csSup hbdd hN
    change E / floorPrice kB T - K / n ≤ N at hge
    unfold quantumCapacity
    linarith

/-- **THEOREM** (no heat, no capacity). If no state takes heat from `ρ`, the capacity is `0` for
every `E ≥ 0`. -/
theorem quantumCapacity_of_not_canTakeHeat {kB T E : ℝ} (hk : 0 < kB) (hT : 0 < T) (hE : 0 ≤ E)
    {ρ : DensityMatrix ι} (hf : Faithful ρ) (hρ : ¬ CanTakeHeat ρ) :
    quantumCapacity kB T ρ E = 0 := by
  simp only [CanTakeHeat, not_exists, not_lt] at hρ
  refine IsGreatest.csSup_eq ⟨⟨0, Fin.elim0, fun i => i.elim0, by simpa using hE, by simp⟩, ?_⟩
  rintro _ ⟨n, σ, h0, -, rfl⟩
  refine Finset.sum_nonpos fun i _ => ?_
  have hle : qHeat kB T ρ (σ i) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_pos hk hT).le (sub_nonpos.2 (hρ (σ i)))
  have h := qBits_le hk hT hf (σ i)
  rw [le_antisymm hle (h0 i), zero_div] at h
  exact h

/-- **THEOREM** (the two ledgers agree). The quantum capacity equals the abstract one. -/
theorem quantumCapacity_eq_lostCapacity {kB T E : ℝ} (hk : 0 < kB) (hT : 0 < T) (hE : 0 ≤ E)
    {ρ : DensityMatrix ι} (hf : Faithful ρ) (hρ : CanTakeHeat ρ) :
    quantumCapacity kB T ρ E = lostCapacity kB T E := by
  rw [quantumCapacity_eq hk hT hE hf hρ, lostCapacity_eq hk hT hE]

/-- **THEOREM** (capacity against the cut's own entropy). For a crossing that draws heat, the lost
capacity of that heat less the bits the cut's state gains is exactly `D(σ ‖ ρ)/ln 2`. -/
theorem capacity_sub_qBits {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T) (ρ σ : DensityMatrix ι)
    (h0 : 0 ≤ qHeat kB T ρ σ) :
    lostCapacity kB T (qHeat kB T ρ σ) - qBits ρ σ = quantumRelEnt σ ρ / Real.log 2 := by
  rw [lostCapacity_eq hk hT h0, qBits_eq hk hT]; ring

/-- **THEOREM** (section T's horizon ledger in these terms). Under `ModularIsBoost` at
`T = ħκ/2π`, `k_B = 1`, the heat of a crossing is `κ` times the boost charge gained. -/
theorem qHeat_boost {ρ : DensityMatrix ι} (M : ModularIsBoost ρ) {T : ℝ}
    (hT : T = M.ħ * M.κ / (2 * Real.pi)) (σ : DensityMatrix ι) :
    qHeat 1 T ρ σ = M.κ * (boostCharge M σ - boostCharge M ρ) := by
  rw [qHeat, modEnergy_change M σ, hT]
  have := M.ħ_pos.ne'; have := Real.pi_pos.ne'
  field_simp

end Quantum

end

end Unification.RegistrationCore.LostCapacity
