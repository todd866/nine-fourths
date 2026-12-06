import Unification.Unruh
import Unification.Chain
import Unification.EntanglementEquilibrium
import Unification.Landauer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.Order.Field

/-!
# Thermodynamics of measurement

Jacobson (1995) calls the local-Rindler argument the thermodynamics of spacetime.
This module is a **resolution-parameterized thin wrapper** over `Unification.Jacobson`,
`Unification.Geometry.Pencils`, and `Unification.EntanglementEquilibrium`, reading that argument
in resolution/record notation (**CONJECTURE** where it identifies physical horizons with records;
whole-to-record framing).

## Honest architectural scope

1. **Resolution parameterization & `Unruh.lean` wiring:**
   A `Measurer` at a point resolves a patch of size `ℓ > 0`, fixing proper acceleration
   `κ = c²/ℓ` and boost `c/ℓ` (`Unification.Unruh` fixes `c = 1`, `k_B = 1`). Its temperature
   `m.temperature = unruhTemperature m.ħ m.boost = ħ c / (2π ℓ)` is wired directly to
   `Unification.Unruh`'s Gibbs/Bogoliubov/entanglement theorems:
   - `measurer_gibbs_iff_temperature` (`Unruh.gibbs_iff_unruhTemperature`),
   - `measurer_temperature_unique` (`Unruh.temperature_unique`),
   - `measurer_mode_entanglementEntropy` (`Unruh.entanglementEntropy_eq_bose`, `entanglementEntropy_pos`),
   - `measurer_toHorizonThermo_gibbs` (`Jacobson.HorizonThermo.ofUnruh_temperature`).
2. **`η` is an input field (NOT derived from `Unruh.lean`):**
   The per-area entropy density `η > 0` (`G_N = 1/(4 ħ η)`) is supplied as a field of `Measurer` /
   `MeasurerField`. `Unification.Unruh` derives the single-mode Rindler Gibbs spectrum and
   single-mode Bose entanglement entropy, NOT an integrated UV-cutoff area density `η`.
3. **`registrationLedger` vs. genuine `Landauer.lean` inequalities:**
   - Algebraically, `registrationLedger m reg` (`δQ = reg.minHeat (recordBits)`) is equivalent to
     signed Clausius balance `δQ = T η δA` (`registrationLedger_iff_ledger`) by cancelling `ln 2 / ln 2`,
     because `reg.minHeat` is linear on signed real bit counts.
   - Genuine one-sided **Landauer lower bounds** are proved separately via `Unification.Landauer`:
     `bit_cost_ge` (`landauer_bit_erasure`), `registrationLedger_le_landauer_process_heat`
     (`heat_ge_k_mul_T_mul_entropy_drop`), `registrationLedger_le_memoryRegistrar_recordHeat`
     (`MemoryRegistrarModel.toRegistrar_recordHeat_ge`), and
     `einstein_iff_canonical_landauer_ledgers_balance` (instantiating `einstein_iff_all_ledgers_balance`
     with the Second-Law Landauer registrar `Chain.horizonRegistrar`).
4. **Spacetime dimension `d ≥ 3`:**
   `einstein_iff_all_ledgers_balance` requires spacetime dimension `d ≥ 3` (inherited from
   `Jacobson.jacobson_einstein_equation`, as the Einstein tensor vanishes identically in `d = 2`).
-/

namespace Unification.MeasuredSpacetime

open Matrix
open Unification.Jacobson
open Unification.Unruh
open Finset Filter
open scoped Topology

noncomputable section

/-! ### A measurer -/

/-- A local measurer. It resolves patches of size `ℓ > 0` and therefore
accelerates at `c²/ℓ`. The horizon is the edge of its record.

`c` is the speed of light. The past-horizon pencil weight is `pencil`
(Jacobson's `c` in `HorizonGeometry`). There is no temperature field and no
ledger field: temperature is `Measurer.temperature`, and balance is the
proposition `LedgerBalances`. -/
structure Measurer (d : ℕ) where
  /-- Resolution length `ℓ > 0`. -/
  ℓ : ℝ
  ℓ_pos : 0 < ℓ
  /-- Speed of light `c > 0`. -/
  c : ℝ
  c_pos : 0 < c
  /-- Reduced Planck constant `ħ > 0`. -/
  ħ : ℝ
  ħ_pos : 0 < ħ
  /-- Record density per horizon area. Record entropy is `η · δA`. -/
  η : ℝ
  η_pos : 0 < η
  /-- Local stress-energy in a local Lorentz frame. -/
  T : Matrix (Fin d) (Fin d) ℝ
  /-- Local Ricci curvature in the same frame. -/
  R : Matrix (Fin d) (Fin d) ℝ
  T_symm : T.IsSymm
  R_symm : R.IsSymm
  /-- Shared positive past-horizon pencil weight. -/
  pencil : ℝ
  pencil_pos : 0 < pencil
  /-- Heat crossing the horizon along a generator. -/
  deltaQ : (Fin d → ℝ) → ℝ
  /-- Area change of the horizon along a generator. This is the record. -/
  deltaA : (Fin d → ℝ) → ℝ
  /-- Heat flux at boost `c/ℓ`, the argument of `unruhTemperature`.
  Jacobson's `δQ = κ · pencil · kᵀ T k` uses that same boost, so `κ` still
  cancels in `jacobson_pointwise`. -/
  heat_flux : ∀ k, IsNull k →
    deltaQ k = ((c / ℓ) * pencil) * (k ⬝ᵥ (T *ᵥ k))
  /-- Raychaudhuri area at the same pencil weight: `δA = pencil · kᵀ R k`. -/
  raychaudhuri_area : ∀ k, IsNull k →
    deltaA k = pencil * (k ⬝ᵥ (R *ᵥ k))

namespace Measurer

variable {d : ℕ}

/-- Proper acceleration `κ = c²/ℓ` required to put the Rindler horizon at
distance `ℓ`. -/
def acceleration (m : Measurer d) : ℝ :=
  m.c ^ 2 / m.ℓ

/-- Boost passed to `unruhTemperature`. That definition is `ħ κ / (2π)` at
`c = 1`. With `c` restored the boost is the proper acceleration divided by
`c`, so `κ_Unruh = c/ℓ` and `T = ħ c / (2π ℓ)`. -/
def boost (m : Measurer d) : ℝ :=
  m.acceleration / m.c

/-- Temperature of the measurer: the Unruh temperature of `boost`. -/
def temperature (m : Measurer d) : ℝ :=
  unruhTemperature m.ħ m.boost

/-- Signed entropy variation along generator `k`, expressed in bits as
`η δA / ln 2`, using the conversion in `Chain.horizonBitDensity`. -/
def recordBits (m : Measurer d) (k : Fin d → ℝ) : ℝ :=
  (m.η / Real.log 2) * m.deltaA k

end Measurer

/-- The Unruh boost is `c/ℓ`. -/
theorem boost_eq_c_div_ell {d : ℕ} (m : Measurer d) :
    m.boost = m.c / m.ℓ := by
  unfold Measurer.boost Measurer.acceleration
  field_simp [m.c_pos.ne', m.ℓ_pos.ne']

theorem boost_pos {d : ℕ} (m : Measurer d) : 0 < m.boost := by
  rw [boost_eq_c_div_ell]
  exact div_pos m.c_pos m.ℓ_pos

/-- Expanding the temperature and boost definitions gives `T = ħ c / (2π ℓ)`. -/
theorem measurer_temperature {d : ℕ} (m : Measurer d) :
    m.temperature = m.ħ * m.c / (2 * Real.pi * m.ℓ) := by
  unfold Measurer.temperature unruhTemperature Measurer.boost Measurer.acceleration
  field_simp [m.c_pos.ne', m.ℓ_pos.ne', Real.pi_ne_zero]

theorem temperature_pos {d : ℕ} (m : Measurer d) : 0 < m.temperature := by
  rw [measurer_temperature]
  exact div_pos (mul_pos m.ħ_pos m.c_pos)
    (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos) m.ℓ_pos)

/-- Thermal bath at the derived temperature, with `k_B = 1` as in
`Unification.Landauer` and `Unification.Chain`. -/
def Measurer.bath {d : ℕ} (m : Measurer d) : Landauer.ThermalBath where
  k := 1
  T := m.temperature
  hk := zero_lt_one
  hT := temperature_pos m

theorem bath_kT {d : ℕ} (m : Measurer d) : m.bath.kT = m.temperature := by
  simp [Measurer.bath, Landauer.ThermalBath.kT]

/-- Temperature is fixed by the resolution `ℓ`, the speed of light and `ħ`.
Stress, curvature, heat and the pencil weight do not appear. -/
theorem temperature_eq_of_resolution {d : ℕ} (m₁ m₂ : Measurer d)
    (hℓ : m₁.ℓ = m₂.ℓ) (hc : m₁.c = m₂.c) (hħ : m₁.ħ = m₂.ħ) :
    m₁.temperature = m₂.temperature := by
  rw [measurer_temperature, measurer_temperature, hℓ, hc, hħ]

/-! ### Wiring `Measurer.temperature` to `Unification.Unruh` (Gibbs, Bogoliubov, mode entropy) -/

/-- **Gibbs characterization of `m.temperature` via `Unification.Unruh`:**
For any Rindler mode reading `R : RindlerModeReading ω m.boost` (principal-branch analytic
continuation + positive Bogoliubov squeeze), the squared mode amplitudes equal the Gibbs weights
at inverse temperature `β` (`k_B = 1`) **if and only if** `1 / β = m.temperature`. -/
theorem measurer_gibbs_iff_temperature {d : ℕ} (m : Measurer d) {ω : ℝ} (β : ℝ)
    (R : RindlerModeReading ω m.boost) :
    (∀ n : ℕ, R.reducedAmplitude n ^ 2 = gibbsWeight β m.ħ ω n) ↔
      1 / β = m.temperature :=
  gibbs_iff_unruhTemperature ω m.boost m.ħ β m.ħ_pos R

/-- **Uniqueness of `m.temperature` across all frequencies via `Unification.Unruh.temperature_unique`:**
The inverse temperature `β = 1 / m.temperature` is the unique inverse temperature matching the
Bogoliubov/Gibbs weights of every Rindler mode reading at boost `m.boost`. -/
theorem measurer_temperature_unique {d : ℕ} (m : Measurer d) (β : ℝ) :
    (∀ ω : ℝ, 0 < ω → ∀ R : RindlerModeReading ω m.boost, ∀ n : ℕ,
        R.reducedAmplitude n ^ 2 = gibbsWeight β m.ħ ω n) ↔
      β = 1 / m.temperature :=
  temperature_unique m.boost m.ħ β (boost_pos m) m.ħ_pos

/-- **Single-mode Rindler entanglement entropy via `Unification.Unruh`:**
For every frequency `ω > 0`, the reduced Rindler state of a single mode at boost `m.boost` has
strictly positive entanglement entropy equal to `boseEntropy (meanOccupation (rindlerBase ω m.boost))`.
(Honest caveat: this is single-mode entanglement entropy, NOT the integrated UV-cutoff area density
`m.η`, which remains an independent input field of `Measurer`.) -/
theorem measurer_mode_entanglementEntropy {d : ℕ} (m : Measurer d) {ω : ℝ} (hω : 0 < ω) :
    entanglementEntropy (rindlerBase ω m.boost) =
      boseEntropy (meanOccupation (rindlerBase ω m.boost)) ∧
    0 < entanglementEntropy (rindlerBase ω m.boost) := by
  have hmem := rindlerBase_mem_Ioo ω m.boost hω (boost_pos m)
  exact ⟨entanglementEntropy_eq_bose _ hmem.1 hmem.2, entanglementEntropy_pos _ hmem.1 hmem.2⟩

/-! ### Landauer cost of one bit at resolution `ℓ` -/

theorem bit_cost_eq_landauer {d : ℕ} (m : Measurer d) :
    m.ħ * m.c * Real.log 2 / (2 * Real.pi * m.ℓ) = m.bath.kT * Real.log 2 := by
  rw [bath_kT, measurer_temperature]
  ring

/-- Erasing one uniform bit into the
measurer's bath costs at least `ħ c ln 2 / (2π ℓ)`, by `landauer_bit_erasure`
at the derived temperature (`k_B = 1`). -/
theorem bit_cost_ge {d : ℕ} (m : Measurer d)
    (proc : Landauer.ThermodynamicProcess (Ω := Bool) m.bath) (b₀ : Bool)
    (hinit : proc.initial = Landauer.ProbDist.uniformBit)
    (hfinal : proc.final = Landauer.ProbDist.pointMass b₀) :
    m.ħ * m.c * Real.log 2 / (2 * Real.pi * m.ℓ) ≤ proc.heat := by
  have h := Landauer.landauer_bit_erasure proc b₀ hinit hfinal
  rw [← bit_cost_eq_landauer] at h
  exact h

/-- The uniform-bit erasure heat bound tends to `+∞` as `ℓ → 0⁺` at fixed
positive `ħ` and `c`. -/
theorem bit_cost_tendsto_atTop {c ħ : ℝ} (hc : 0 < c) (hħ : 0 < ħ) :
    Filter.Tendsto (fun ℓ : ℝ => ħ * c * Real.log 2 / (2 * Real.pi * ℓ))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) Filter.atTop := by
  set K : ℝ := ħ * c * Real.log 2 / (2 * Real.pi) with hKdef
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hK : 0 < K := by
    rw [hKdef]
    positivity
  have htend : Filter.Tendsto (fun ℓ : ℝ => K * ℓ⁻¹)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop hK
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ℓ hℓ
  have hℓ0 : ℓ ≠ 0 := ne_of_gt hℓ
  rw [hKdef]
  field_simp [hℓ0, Real.pi_ne_zero]

/-! ### Ledgers -/

/-- Clausius ledger at the derived temperature: heat crossing the horizon
equals temperature times the signed entropy variation, `δQ = T η δA`. -/
def LedgerBalances {d : ℕ} (m : Measurer d) : Prop :=
  ∀ k, IsNull k → m.deltaQ k = m.temperature * m.η * m.deltaA k

/-- Clausius balance in registration notation. Here `reg.minHeat` is the
linear function `b ↦ b * (reg.kT * ln 2)`, evaluated on the signed entropy
variation in bits. The separate erasure bound is `bit_cost_ge`. -/
def registrationLedger {d : ℕ} {Cell : Type*} (m : Measurer d)
    (reg : Registration.Registrar Cell) : Prop :=
  ∀ k, IsNull k → m.deltaQ k = reg.minHeat (m.recordBits k)

theorem registrationLedger_iff_ledger {d : ℕ} {Cell : Type*} (m : Measurer d)
    (reg : Registration.Registrar Cell) (hkT : reg.kT = m.temperature) :
    registrationLedger m reg ↔ LedgerBalances m := by
  constructor
  · intro h k hk
    rw [h k hk]
    unfold Registration.Registrar.minHeat Measurer.recordBits
    rw [hkT]
    have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    field_simp [hlog]
  · intro h k hk
    rw [h k hk]
    unfold Registration.Registrar.minHeat Measurer.recordBits
    rw [hkT]
    have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    field_simp [hlog]

/-- **Genuine Landauer lower bound connecting `registrationLedger` to `Landauer.ThermodynamicProcess`:**
When `registrationLedger m reg` holds at `reg.kT = m.temperature` and a thermodynamic process `proc`
into `m.bath` reduces Shannon entropy by at least `m.η * m.deltaA k`, the Clausius horizon heat
`m.deltaQ k` is bounded above by the actual Landauer dissipation `proc.heat`
(proved via `Landauer.heat_ge_k_mul_T_mul_entropy_drop`, not merely `ln 2 / ln 2` cancellation). -/
theorem registrationLedger_le_landauer_process_heat {d : ℕ} {Cell Ω : Type*} [Fintype Ω]
    (m : Measurer d) (reg : Registration.Registrar Cell) (hkT : reg.kT = m.temperature)
    (hLed : registrationLedger m reg) {k : Fin d → ℝ} (hk : IsNull k)
    (proc : Landauer.ThermodynamicProcess (Ω := Ω) m.bath)
    (hEnt : m.η * m.deltaA k ≤ Landauer.shannonEntropy proc.initial - Landauer.shannonEntropy proc.final) :
    m.deltaQ k ≤ proc.heat := by
  have hbal : m.deltaQ k = m.temperature * m.η * m.deltaA k :=
    (registrationLedger_iff_ledger m reg hkT).mp hLed k hk
  have hland := Landauer.heat_ge_k_mul_T_mul_entropy_drop proc
  have hTpos : 0 < m.temperature := temperature_pos m
  have hkT_eq : m.bath.k * m.bath.T = m.temperature := bath_kT m
  rw [hkT_eq] at hland
  calc
    m.deltaQ k = m.temperature * (m.η * m.deltaA k) := by rw [hbal]; ring
    _ ≤ m.temperature * (Landauer.shannonEntropy proc.initial - Landauer.shannonEntropy proc.final) :=
        mul_le_mul_of_nonneg_left hEnt hTpos.le
    _ ≤ proc.heat := hland

/-- **Genuine Second-Law `MemoryRegistrarModel` connection for `registrationLedger`:**
For any Second-Law `Landauer.MemoryRegistrarModel Cell` coupled to `m.bath` (`M.bath = m.bath`),
if `registrationLedger m M.toRegistrar` holds and a finite record `R : Finset Cell` contains at
least `m.recordBits k` cells, then the horizon heat flux `m.deltaQ k` is bounded above by the
actual Second-Law record dissipation `M.toRegistrar.recordHeat R`
(proved via `Landauer.toRegistrar_recordHeat_ge`). -/
theorem registrationLedger_le_memoryRegistrar_recordHeat {d : ℕ} {Cell : Type*}
    (m : Measurer d) (M : Landauer.MemoryRegistrarModel Cell) (hBath : M.bath = m.bath)
    (hLed : registrationLedger m M.toRegistrar) {k : Fin d → ℝ} (hk : IsNull k)
    (R : Finset Cell) (hCard : m.recordBits k ≤ (R.card : ℝ)) :
    m.deltaQ k ≤ M.toRegistrar.recordHeat R := by
  have hreg_kT : M.toRegistrar.kT = m.temperature := by
    change M.bath.kT = m.temperature
    rw [hBath, bath_kT]
  rw [hLed k hk]
  unfold Registration.Registrar.minHeat
  have hbit_pos : 0 < M.toRegistrar.kT * Real.log 2 :=
    mul_pos M.toRegistrar.hkT (Real.log_pos one_lt_two)
  have h1 : m.recordBits k * (M.toRegistrar.kT * Real.log 2) ≤
      (R.card : ℝ) * (M.toRegistrar.kT * Real.log 2) :=
    mul_le_mul_of_nonneg_right hCard hbit_pos.le
  have h2 : (R.card : ℝ) * (M.bath.kT * Real.log 2) ≤ M.toRegistrar.recordHeat R :=
    M.toRegistrar_recordHeat_ge R
  exact h1.trans h2

namespace Measurer

variable {d : ℕ}

/-- Build a `HorizonThermo` from a measurer whose ledger balances.
`TU` is `unruhTemperature ħ boost`, not an extra datum. The balance hypothesis
is an argument, not a field. -/
def toHorizonThermo (m : Measurer d) (hLedger : LedgerBalances m) : HorizonThermo d :=
  HorizonThermo.ofUnruh m.T m.R m.T_symm m.R_symm m.η m.η_pos m.ħ m.ħ_pos
    m.boost (boost_pos m) m.pencil m.pencil_pos m.deltaQ m.deltaA
    (fun k hk => by
      rw [m.heat_flux k hk, ← boost_eq_c_div_ell m])
    m.raychaudhuri_area
    (fun k hk => by
      rw [hLedger k hk, temperature])

theorem toHorizonThermo_TU (m : Measurer d) (hLedger : LedgerBalances m) :
    (m.toHorizonThermo hLedger).TU = m.temperature :=
  rfl

/-- Wires `m.toHorizonThermo` directly to `Jacobson.HorizonThermo.ofUnruh_temperature`,
witnessing that its temperature equals the Gibbs temperature of any Rindler mode reading. -/
theorem toHorizonThermo_gibbs (m : Measurer d) (hLedger : LedgerBalances m)
    {ω : ℝ} (reading : RindlerModeReading ω m.boost) :
    (m.toHorizonThermo hLedger).TU = m.temperature ∧
      ∀ n : ℕ, reading.reducedAmplitude n ^ 2 =
        gibbsWeight (1 / m.temperature) m.ħ ω n :=
  HorizonThermo.ofUnruh_temperature m.T m.R m.T_symm m.R_symm m.η m.η_pos m.ħ m.ħ_pos
    m.boost (boost_pos m) m.pencil m.pencil_pos m.deltaQ m.deltaA
    (fun k hk => by rw [m.heat_flux k hk, ← boost_eq_c_div_ell m])
    m.raychaudhuri_area
    (fun k hk => by rw [hLedger k hk, temperature])
    reading

end Measurer

/-! ### Balance is a condition -/

/-- A null vector has positive Euclidean square. Used to separate a balanced
ledger from an unbalanced one at the same resolution. -/
lemma dotProduct_pos_of_isNull {d : ℕ} [NeZero d] {k : Fin d → ℝ} (hk : IsNull k) :
    0 < k ⬝ᵥ k := by
  have hmk := hk.1
  rw [minkowskiForm_eq k k] at hmk
  have hsplit : ∑ i : Fin d, k i * k i =
      k 0 * k 0 + ∑ i ∈ Finset.univ.erase (0 : Fin d), k i * k i := by
    rw [← Finset.add_sum_erase Finset.univ (fun i => k i * k i)
      (Finset.mem_univ (0 : Fin d))]
  have hbalance : k 0 * k 0 =
      ∑ i ∈ Finset.univ.erase (0 : Fin d), k i * k i := by
    linarith
  have hnn : ∀ i ∈ Finset.univ.erase (0 : Fin d), 0 ≤ k i * k i :=
    fun _ _ => mul_self_nonneg _
  unfold dotProduct
  rw [hsplit, hbalance]
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.univ.erase (0 : Fin d), k i * k i :=
    Finset.sum_nonneg hnn
  have hsum_pos : 0 < ∑ i ∈ Finset.univ.erase (0 : Fin d), k i * k i := by
    by_contra hle
    have hsum0 : ∑ i ∈ Finset.univ.erase (0 : Fin d), k i * k i = 0 := by
      linarith
    have hterms := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0
    have hall : ∀ i : Fin d, k i = 0 := by
      intro i
      by_cases hi : i = 0
      · subst hi
        exact mul_self_eq_zero.mp (hbalance.trans hsum0)
      · exact mul_self_eq_zero.mp
          (hterms i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩))
    exact hk.2 (funext hall)
  linarith

/-- Measurer with prescribed stress and Ricci, heat and area the quadratic
forms fixed by `heat_flux` and `raychaudhuri_area`. -/
def quadraticMeasurer (d : ℕ) (ℓ c ħ η pencil : ℝ)
    (hℓ : 0 < ℓ) (hc : 0 < c) (hħ : 0 < ħ) (hη : 0 < η) (hp : 0 < pencil)
    (T R : Matrix (Fin d) (Fin d) ℝ) (hT : T.IsSymm) (hR : R.IsSymm) : Measurer d where
  ℓ := ℓ
  ℓ_pos := hℓ
  c := c
  c_pos := hc
  ħ := ħ
  ħ_pos := hħ
  η := η
  η_pos := hη
  T := T
  R := R
  T_symm := hT
  R_symm := hR
  pencil := pencil
  pencil_pos := hp
  deltaQ k := ((c / ℓ) * pencil) * (k ⬝ᵥ (T *ᵥ k))
  deltaA k := pencil * (k ⬝ᵥ (R *ᵥ k))
  heat_flux _ _ := rfl
  raychaudhuri_area _ _ := rfl

private lemma symm_zero : (0 : Matrix (Fin 3) (Fin 3) ℝ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_zero]

private lemma symm_one : (1 : Matrix (Fin 3) (Fin 3) ℝ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_one]

/-- Vacuum measurer at `ℓ = c = ħ = η = pencil = 1`. Both sides of the ledger
are zero, so the ledger balances. -/
def vacuumMeasurer : Measurer 3 :=
  quadraticMeasurer 3 1 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    0 0 symm_zero symm_zero

/-- The same resolution and the same derived temperature, with `R = 1` and
`T = 0`. Heat vanishes and the area record does not, so the ledger fails. -/
def unbalancedMeasurer : Measurer 3 :=
  quadraticMeasurer 3 1 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    0 1 symm_zero symm_one

theorem vacuumMeasurer_ledger : LedgerBalances vacuumMeasurer := by
  intro k hk
  rw [vacuumMeasurer.heat_flux k hk, vacuumMeasurer.raychaudhuri_area k hk]
  simp [show vacuumMeasurer.T = 0 from rfl, show vacuumMeasurer.R = 0 from rfl,
    Matrix.zero_mulVec, dotProduct_zero]

theorem unbalancedMeasurer_ledger_fails : ¬ LedgerBalances unbalancedMeasurer := by
  intro hbal
  have hd : 3 ≤ 3 := by decide
  let i1 : Fin 3 := ⟨1, by decide⟩
  have hi1 : i1.val ≠ 0 := by decide
  have hnull : IsNull ((1 : ℝ) • basisVec (⟨0, by omega⟩ : Fin 3) + (1 : ℝ) • basisVec i1) :=
    isNull_time_add_space hd i1 hi1 1 (by norm_num)
  have h := hbal _ hnull
  rw [unbalancedMeasurer.heat_flux _ hnull, unbalancedMeasurer.raychaudhuri_area _ hnull] at h
  have hT : unbalancedMeasurer.T = 0 := rfl
  have hR : unbalancedMeasurer.R = 1 := rfl
  rw [hT, hR, Matrix.zero_mulVec, Matrix.one_mulVec, dotProduct_zero] at h
  have hconst : unbalancedMeasurer.c = 1 ∧ unbalancedMeasurer.ℓ = 1 ∧
      unbalancedMeasurer.η = 1 ∧ unbalancedMeasurer.pencil = 1 :=
    ⟨rfl, rfl, rfl, rfl⟩
  simp only [hconst.1, hconst.2.1, hconst.2.2.1, hconst.2.2.2, div_one, one_mul, mul_one,
    mul_zero] at h
  have ht : 0 < unbalancedMeasurer.temperature := temperature_pos _
  have hk := dotProduct_pos_of_isNull hnull
  nlinarith

theorem exists_measurer_ledger_holds : ∃ m : Measurer 3, LedgerBalances m :=
  ⟨vacuumMeasurer, vacuumMeasurer_ledger⟩

/-- The measurer structure is inhabited by a ledger that does not balance.
Balance is a condition on the fields, not a consequence of having a measurer. -/
theorem exists_measurer_ledger_fails : ∃ m : Measurer 3, ¬ LedgerBalances m :=
  ⟨unbalancedMeasurer, unbalancedMeasurer_ledger_fails⟩

/-- Vacuum and the unbalanced measurer share `ℓ`, `c` and `ħ`, hence share a
temperature, and their ledgers disagree. Temperature is not a stored outcome. -/
theorem same_temperature_different_ledgers :
    vacuumMeasurer.temperature = unbalancedMeasurer.temperature ∧
      LedgerBalances vacuumMeasurer ∧ ¬ LedgerBalances unbalancedMeasurer :=
  ⟨temperature_eq_of_resolution vacuumMeasurer unbalancedMeasurer rfl rfl rfl,
    vacuumMeasurer_ledger, unbalancedMeasurer_ledger_fails⟩

/-! ### A field of measurers, and Einstein's equation -/

/-- One measurer at each point of a coordinate region. Null directions are the
quantifier in the ledger, as in `jacobson_einstein_equation`: one horizon
geometry at `x`, every null generator `k`.

The boost at `x` is `c / ℓ x`, and the temperature is the Unruh temperature of
that boost. `Geometry.Pencils` is built from those data; its `TU` field is the
derived temperature. -/
structure MeasurerField {M : Type*} {d : ℕ} (s : Geometry.Region M d) where
  ℓ : M → ℝ
  ℓ_pos : ∀ x, 0 < ℓ x
  c : ℝ
  c_pos : 0 < c
  η : ℝ
  η_pos : 0 < η
  ħ : ℝ
  ħ_pos : 0 < ħ
  pencil : ℝ
  pencil_pos : 0 < pencil
  deltaQ : M → Geometry.Vec d → ℝ
  T_symm : ∀ x, (s.T x).IsSymm
  generators : ∀ x u, IsNull u →
    Geometry.Equilibrium (s.metric x) (s.origin x) u
  heat_flux : ∀ x u, IsNull u →
    deltaQ x u = ((c / ℓ x) * pencil) * (u ⬝ᵥ (s.T x *ᵥ u))

namespace MeasurerField

variable {M : Type*} {d : ℕ} {s : Geometry.Region M d}

def measurer (ms : MeasurerField s) (x : M) : Measurer d where
  ℓ := ms.ℓ x
  ℓ_pos := ms.ℓ_pos x
  c := ms.c
  c_pos := ms.c_pos
  ħ := ms.ħ
  ħ_pos := ms.ħ_pos
  η := ms.η
  η_pos := ms.η_pos
  T := s.T x
  R := s.R x
  T_symm := ms.T_symm x
  R_symm := Geometry.ricci_at_symmetric (s.metric x) (s.origin x)
  pencil := ms.pencil
  pencil_pos := ms.pencil_pos
  deltaQ := ms.deltaQ x
  deltaA := Geometry.areaCoefficient (s.metric x) (s.origin x) ms.pencil (ms.generators x)
  heat_flux := fun k hk => ms.heat_flux x k hk
  raychaudhuri_area := fun k hk =>
    Geometry.raychaudhuri_area (s.normal x) ms.pencil (ms.generators x) k hk

def toPencils (ms : MeasurerField s) : Geometry.Pencils s where
  η := ms.η
  η_pos := ms.η_pos
  ħ := ms.ħ
  ħ_pos := ms.ħ_pos
  c := ms.pencil
  c_pos := ms.pencil_pos
  κ x := ms.c / ms.ℓ x
  κ_pos x := div_pos ms.c_pos (ms.ℓ_pos x)
  TU x := unruhTemperature ms.ħ (ms.c / ms.ℓ x)
  deltaQ := ms.deltaQ
  T_symm := ms.T_symm
  generators := ms.generators
  heat_flux := fun x u hu => ms.heat_flux x u hu
  unruh_temp := fun _ => by
    unfold unruhTemperature
    rfl

theorem measurer_temperature_eq_TU (ms : MeasurerField s) (x : M) :
    (ms.measurer x).temperature = (ms.toPencils).TU x := by
  rw [measurer_temperature]
  simp only [measurer, toPencils, unruhTemperature]
  field_simp [(ms.ℓ_pos x).ne', Real.pi_ne_zero]

theorem recordBits_eq_horizonBits (ms : MeasurerField s) (x : M) (u : Geometry.Vec d) :
    (ms.measurer x).recordBits u = Chain.horizonBits ms.toPencils x u := by
  unfold Measurer.recordBits Chain.horizonBits Chain.horizonBitDensity measurer toPencils
  rfl

end MeasurerField

/-- **Einstein equivalence for a supplied field of measurers.**

Over a coordinate region of dimension `d ≥ 3`, with one measurer at each point
and a registrar at that measurer's derived temperature, the signed Clausius
ledger in registration notation balances at every point and null direction
if and only if there exists a constant `Λ` for which
`R - ½ (tr_G R) G + Λ G = 8π G_N T` with `G_N = 1/(4 ħ η)`.

The forward direction is `clausius_iff_registration_heat` followed by
`jacobson_einstein_equation`. The converse is `clausius_iff_einstein` followed
by `clausius_iff_registration_heat`. The temperature in the registrar hypothesis
is `Measurer.temperature`, proved equal to the pencil's Unruh temperature. -/
theorem einstein_iff_all_ledgers_balance {M Cell : Type*} {d : ℕ} (hd : 3 ≤ d)
    (s : Geometry.Region M d) (ms : MeasurerField s)
    (reg : M → Registration.Registrar Cell)
    (hkT : ∀ x, (reg x).kT = (ms.measurer x).temperature) :
    (∀ x, registrationLedger (ms.measurer x) (reg x)) ↔
      ∃ Λ : ℝ, ∀ x : M,
        s.R x - ((1 / 2 : ℝ) * minkowskiTrace (s.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d =
          (8 * Real.pi * newtonG ms.ħ ms.η) • s.T x := by
  let l : Geometry.Pencils s := ms.toPencils
  have hKT : ∀ x, (reg x).kT = (Chain.horizonBath l x).kT := by
    intro x
    calc
      (reg x).kT = (ms.measurer x).temperature := hkT x
      _ = l.TU x := ms.measurer_temperature_eq_TU x
      _ = (Chain.horizonBath l x).kT := (Chain.horizonBath_kT l x).symm
  have hPred : (∀ x, registrationLedger (ms.measurer x) (reg x)) ↔
      (∀ x u, IsNull u → l.deltaQ x u = (reg x).minHeat (Chain.horizonBits l x u)) := by
    constructor
    · intro h x u hu
      have hδ : (ms.measurer x).deltaQ u = l.deltaQ x u := rfl
      rw [← hδ, ← ms.recordBits_eq_horizonBits x u]
      exact h x u hu
    · intro h x u hu
      have hδ : (ms.measurer x).deltaQ u = l.deltaQ x u := rfl
      rw [hδ, ms.recordBits_eq_horizonBits x u]
      exact h x u hu
  have hR : l.toHorizonField.R = s.R := by
    simp [l, MeasurerField.toPencils, Geometry.Pencils.toHorizonField, Geometry.Region.toDiffGeom]
  have hT : l.toHorizonField.T = s.T := by
    simp [l, MeasurerField.toPencils, Geometry.Pencils.toHorizonField, Geometry.Region.toDiffGeom]
  have hħ : l.toHorizonField.ħ = ms.ħ := by
    simp [l, MeasurerField.toPencils, Geometry.Pencils.toHorizonField]
  have hη : l.toHorizonField.η = ms.η := by
    simp [l, MeasurerField.toPencils, Geometry.Pencils.toHorizonField]
  constructor
  · intro hLed
    have hC : Geometry.Clausius l :=
      (Chain.clausius_iff_registration_heat l reg hKT).mp (hPred.mp hLed)
    have hEin := jacobson_einstein_equation hd l.toHorizonField hC.balance
    refine hEin.imp fun Λ hΛ => ?_
    intro x
    simpa [hR, hT, hħ, hη, couplingConstant_eq_eight_pi_newtonG] using hΛ x
  · intro hEin
    have hEin' : ∃ Λ : ℝ, ∀ x : M,
        l.toHorizonField.R x -
            ((1 / 2 : ℝ) * minkowskiTrace (l.toHorizonField.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d =
          couplingConstant l.toHorizonField.ħ l.toHorizonField.η • l.toHorizonField.T x := by
      refine hEin.imp fun Λ hΛ => ?_
      intro x
      simpa [hR, hT, hħ, hη, ← couplingConstant_eq_eight_pi_newtonG] using hΛ x
    have hField := (clausius_iff_einstein hd l.toHorizonField).mpr hEin'
    have hC : Geometry.Clausius l := ⟨hField⟩
    exact hPred.mpr ((Chain.clausius_iff_registration_heat l reg hKT).mpr hC)

/-- **Canonical Second-Law Landauer registrar instantiation of `einstein_iff_all_ledgers_balance`:**
Eliminates the abstract `reg` parameter by constructing the registrar at each spacetime point
directly from `Landauer.MemoryRegistrarModel` via `Chain.horizonRegistrar ms.toPencils`. -/
theorem einstein_iff_canonical_landauer_ledgers_balance {M : Type*} {d : ℕ} (hd : 3 ≤ d)
    (s : Geometry.Region M d) (ms : MeasurerField s) :
    (∀ x, registrationLedger (ms.measurer x) (Chain.horizonRegistrar ms.toPencils x)) ↔
      ∃ Λ : ℝ, ∀ x : M,
        s.R x - ((1 / 2 : ℝ) * minkowskiTrace (s.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d =
          (8 * Real.pi * newtonG ms.ħ ms.η) • s.T x :=
  einstein_iff_all_ledgers_balance hd s ms (Chain.horizonRegistrar ms.toPencils)
    (fun x => by
      rw [Chain.horizonRegistrar_kT, Chain.horizonBath_kT, ms.measurer_temperature_eq_TU x])

/-! ### The 2016 ball, at fixed finite radius -/

/-- A ball measurer of geodesic radius `ℓ`. The underlying data are a
`BallVariation`: area deficit and modular Hamiltonian at that fixed `ℓ`.
`c` is the speed of light, used only to derive the temperature. The ledger
does not send `ℓ` to `0`. -/
structure BallMeasurer (d : ℕ) extends EntanglementEquilibrium.BallVariation d where
  c : ℝ
  c_pos : 0 < c

namespace BallMeasurer

variable {d : ℕ}

/-- Proper acceleration `c²/ℓ` of a measurer whose horizon scale is the ball
radius. The radius stays this `ℓ`. -/
def acceleration (B : BallMeasurer d) : ℝ :=
  B.c ^ 2 / B.ℓ

/-- Unruh temperature at that acceleration, via `unruhTemperature` at boost
`acceleration / c`. -/
def temperature (B : BallMeasurer d) : ℝ :=
  unruhTemperature B.ħ (B.acceleration / B.c)

/-- Stationarity `δS_area + δS_matter = 0` in every ball rest frame. This is
the ball measurer's ledger. -/
def ledgerBalances (B : BallMeasurer d) : Prop :=
  ∀ u, EntanglementEquilibrium.IsRestFrame u →
    B.deltaS_area u + B.deltaS_matter u = 0

end BallMeasurer

theorem ballMeasurer_temperature {d : ℕ} (B : BallMeasurer d) :
    B.temperature = B.ħ * B.c / (2 * Real.pi * B.ℓ) := by
  unfold BallMeasurer.temperature BallMeasurer.acceleration unruhTemperature
  field_simp [B.c_pos.ne', B.ℓ_pos.ne', Real.pi_ne_zero]

/-- At the ball's fixed radius, the ledger is first-order stationarity, so
`entanglement_equilibrium_iff_einstein` gives the tensor equivalence. The
area formula is the supplied `area_deficit` field. Its coefficient is positive
at `ℓ > 0` and zero at radius zero. The coupling uses `G_N = 1/(4 ħ η)`. -/
theorem ballMeasurer_stationarity_iff_ledger {d : ℕ} (hd : 2 ≤ d) (B : BallMeasurer d) :
    (B.ledgerBalances ↔
      B.einstein + (B.referenceCurvature +
          8 * Real.pi * EntanglementEquilibrium.newtonG B.ħ B.η * B.X) •
          minkowskiMatrix d =
        (8 * Real.pi * EntanglementEquilibrium.newtonG B.ħ B.η) • B.stress) ∧
    (∀ u, EntanglementEquilibrium.IsRestFrame u →
      B.deltaA u = -EntanglementEquilibrium.areaDeficitCoefficient d B.ℓ *
        (u ⬝ᵥ ((B.einstein + B.referenceCurvature • minkowskiMatrix d) *ᵥ u))) ∧
    EntanglementEquilibrium.areaDeficitCoefficient d B.ℓ ≠
      EntanglementEquilibrium.areaDeficitCoefficient d 0 ∧
    EntanglementEquilibrium.newtonG B.ħ B.η = newtonG B.ħ B.η := by
  refine ⟨?_, ?_, ?_, EntanglementEquilibrium.newtonG_eq_jacobson B.ħ B.η⟩
  · simpa [BallMeasurer.ledgerBalances] using
      EntanglementEquilibrium.entanglement_equilibrium_iff_einstein hd B.toBallVariation
  · intro u hu
    exact B.area_deficit u hu
  · have hpos := EntanglementEquilibrium.areaDeficitCoefficient_pos hd B.ℓ_pos
    have h0 : EntanglementEquilibrium.areaDeficitCoefficient d 0 = 0 := by
      unfold EntanglementEquilibrium.areaDeficitCoefficient
      simp [zero_pow (by omega : d ≠ 0)]
    rw [h0]
    exact hpos.ne'

end

end Unification.MeasuredSpacetime

#print axioms Unification.MeasuredSpacetime.measurer_temperature
#print axioms Unification.MeasuredSpacetime.measurer_gibbs_iff_temperature
#print axioms Unification.MeasuredSpacetime.measurer_temperature_unique
#print axioms Unification.MeasuredSpacetime.measurer_mode_entanglementEntropy
#print axioms Unification.MeasuredSpacetime.bit_cost_ge
#print axioms Unification.MeasuredSpacetime.bit_cost_tendsto_atTop
#print axioms Unification.MeasuredSpacetime.registrationLedger_iff_ledger
#print axioms Unification.MeasuredSpacetime.registrationLedger_le_landauer_process_heat
#print axioms Unification.MeasuredSpacetime.registrationLedger_le_memoryRegistrar_recordHeat
#print axioms Unification.MeasuredSpacetime.Measurer.toHorizonThermo_TU
#print axioms Unification.MeasuredSpacetime.Measurer.toHorizonThermo_gibbs
#print axioms Unification.MeasuredSpacetime.exists_measurer_ledger_fails
#print axioms Unification.MeasuredSpacetime.same_temperature_different_ledgers
#print axioms Unification.MeasuredSpacetime.einstein_iff_all_ledgers_balance
#print axioms Unification.MeasuredSpacetime.einstein_iff_canonical_landauer_ledgers_balance
#print axioms Unification.MeasuredSpacetime.ballMeasurer_temperature
#print axioms Unification.MeasuredSpacetime.ballMeasurer_stationarity_iff_ledger
