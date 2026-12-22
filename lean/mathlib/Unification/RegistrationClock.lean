import Unification.ModularTime
import Unification.Landauer
import Unification.EmergentNavierStokes
import Unification.RegistrationCore

/-!
# A field of registration clocks, four limits

A **registration clock** here is a field of local registering systems: one clock per place, with
no clock given in advance over all of them. Each place's count is a
`RegistrationCore.TickCount` (`placeCount`); any two places share a clock (`places_share`), and at
Tolman–Ehrenfest equilibrium they agree tick for tick (`static_places_share`). At each place `x` there is a
local temperature `T x > 0` (inverse temperature `β x = 1 / (k_B T x)`), and the clock advances by
**ticks**. A tick is one registration event: one bit written into a memory cell and the cell reset
(`Landauer.BitRegistrationCycle`).

**PREMISES** (interpretations, entered as definitions, not derived):
* *A tick is a registration event.* The tick count at `x` is the number of write-and-reset cycles
  completed there.
* *A tick lasts one thermal time.* Its duration in local proper time is `ħ β x = ħ / (k_B T x)`
  (`tickDuration`), Kim's evolution time `ħβθ` at `θ = 1` and the Connes–Rovelli thermal time of
  one unit of modular parameter. Counting ticks over proper time `τ` gives `τ / (ħ β x)`, which is
  `ThermalTime.modularTime` by definition.
* *Thermal time is physical time.* The QM limit uses only the finite-dimensional identity of
  `ModularTime`; reading the modular parameter as elapsed time is the Connes–Rovelli hypothesis.

The second law enters only through `Landauer.ThermodynamicProcess.second_law`, inside each cycle.

**THEOREMS.**
1. *QM limit* (`qm_limit`, `qm_limit_ticks`). For a Gibbs state `e^{-β E}` of a Hamiltonian `E`
   in energy units, the modular flow at parameter `−s` is Heisenberg evolution
   `A ↦ e^{i t E/ħ} A e^{-i t E/ħ}` over proper time `t = ħ β s`: `s` ticks of the registration
   clock. Conversely, evolution over proper time `τ` is the modular flow at minus the tick count
   `τ / (ħβ)`. `ħ` is explicit here; `ModularTime` sets it to one, and `modularFlow_rescale`
   shows the two normalisations give the same flow. The sign is the usual modular sign;
   Connes and Rovelli reverse it.
2. *Thermodynamic limit.* Every tick dissipates at least `k_B T ln 2` (`tickHeat_ge`), so heat is
   strictly increasing in registered time (`heat_strictMono`): the tick count is an arrow.
   Along any sequence of ticks at places `p i`, heat is at least `k_B ln 2 · Σ T(p i)`
   (`heatAlong_ge`). The Landauer minimum times the tick duration is exactly `ħ ln 2` at every
   place (`landauer_action_per_tick`): one bit per thermal tick costs the action `ħ ln 2`,
   wherever the clock sits. Summed, `Σ Q_i δτ_i ≥ n ħ ln 2` over `n` ticks (`actionAlong_ge`).
   The bound is attained (`saturatingCycle`).
3. *GR limit, static field.* In a static spacetime with lapse `N` and Tolman–Ehrenfest equilibrium
   `T x · N x = T∞` (`StaticRegistrationClock`), ticks per Killing time are `k_B T∞ / ħ` at every
   place (`ticks_properTime`, `ticks_uniform`). Proper time at `x` is the local tick duration times
   the global tick count (`properTime_eq_local_reading`). Uniformity holds exactly when `T · N` is
   constant (`uniform_iff_tolman`): gravitational time dilation `dτ = N dt` is the statement that
   the tick rate per proper time, `k_B T / ħ`, varies as `1/N` (`tickRate_eq_div_lapse`,
   `tickRate_eq_localTemperature`). Deeper in the field the local registration rate is higher
   (`tickRate_deeper`); outside a Schwarzschild mass it rises toward the horizon
   (`schwarzschild_tickRate_strictAnti`).
4. *NS limit* (`ThermalRegistrar`, `registration_emergent_global`). A registrar that follows the
   state `u` at temperature `T(u)` ticks at the thermal rate `k_B T(u)/ħ` per coordinate time. That
   is an `EmergentNavierStokes.Clock`, so `emergent_global` applies. Every such clock arises this
   way (`toClock_ofClock`). A registrar at temperature `T` whose ticks last at least `ħβ` ticks at
   most `k_B T / ħ` (`tickRate_ceiling`), the thermal bandwidth.
5. *Capstone* `registration_clock_bridge`.

**RESTRICTIONS.** Equilibrium: each place carries one Gibbs temperature, and the QM statement is
about a Gibbs state. Static field: the GR statements assume a lapse and Tolman–Ehrenfest. Nothing
here derives the Einstein equations; the dynamical step (a Jacobson-type derivation from
registration) is the CONJECTURE of `Unification.MeasuredSpacetime`.
-/

noncomputable section

namespace Unification

open Finset

/-! ## 0. The clock -/

/-- A registration clock on a set of places `M`: constants `ħ, k_B > 0`, a local temperature
`T x > 0`, and at each place a sequence of one-bit write-and-reset cycles in the bath at `T x`:
the ticks. -/
structure RegistrationClock (M : Type*) where
  ħ : ℝ
  kB : ℝ
  ħ_pos : 0 < ħ
  kB_pos : 0 < kB
  /-- Local temperature. -/
  T : M → ℝ
  T_pos : ∀ x, 0 < T x
  /-- The `i`-th tick at `x`: one bit registered and reset in the bath at `T x`. -/
  cycle : (x : M) → ℕ → Landauer.BitRegistrationCycle ⟨kB, T x, kB_pos, T_pos x⟩

namespace RegistrationClock

variable {M : Type*} (C : RegistrationClock M)

/-- The local bath. -/
def bath (x : M) : Landauer.ThermalBath := ⟨C.kB, C.T x, C.kB_pos, C.T_pos x⟩

/-- Local inverse temperature `β = 1 / (k_B T)`. -/
def β (x : M) : ℝ := 1 / (C.kB * C.T x)

/-- **Premise.** The proper-time duration of one tick: the thermal time `ħ β`. -/
def tickDuration (x : M) : ℝ := C.ħ * C.β x

/-- Ticks per unit proper time: `k_B T / ħ`. -/
def tickRate (x : M) : ℝ := C.kB * C.T x / C.ħ

/-- Proper time elapsed at `x` during `s` ticks. -/
def properTimeOfTicks (x : M) (s : ℝ) : ℝ := s * C.tickDuration x

/-- Registered time: ticks counted at `x` over proper time `τ`. By definition this is the
modular time `τ / (ħ β)` of `ThermalTime`. -/
def ticks (x : M) (τ : ℝ) : ℝ := ThermalTime.modularTime C.ħ (C.β x) τ

/-- Heat delivered by the `i`-th tick at `x`. -/
def tickHeat (x : M) (i : ℕ) : ℝ := (C.cycle x i).totalHeat

/-- Heat delivered by the first `n` ticks at `x`. -/
def heat (x : M) (n : ℕ) : ℝ := ∑ i ∈ range n, C.tickHeat x i

/-- The ticks at `x` form a `Registration.Registrar` on the cells `ℕ`. -/
def registrar (x : M) : Registration.Registrar ℕ :=
  (Landauer.MemoryRegistrarModel.mk (C.bath x) (C.cycle x)).toRegistrar

theorem β_pos (x : M) : 0 < C.β x := one_div_pos.mpr (mul_pos C.kB_pos (C.T_pos x))

theorem kT_pos (x : M) : 0 < C.kB * C.T x := mul_pos C.kB_pos (C.T_pos x)

theorem tickDuration_pos (x : M) : 0 < C.tickDuration x := mul_pos C.ħ_pos (C.β_pos x)

theorem tickRate_pos (x : M) : 0 < C.tickRate x := div_pos (C.kT_pos x) C.ħ_pos

theorem tickDuration_eq (x : M) : C.tickDuration x = C.ħ / (C.kB * C.T x) := by
  unfold tickDuration β; ring

/-- `k_B T · ħβ = ħ`. -/
theorem kT_mul_tickDuration (x : M) : C.kB * C.T x * C.tickDuration x = C.ħ := by
  have := C.kB_pos.ne'
  have := (C.T_pos x).ne'
  rw [tickDuration_eq]; field_simp

theorem tickRate_mul_tickDuration (x : M) : C.tickRate x * C.tickDuration x = 1 := by
  have := C.kB_pos.ne'
  have := (C.T_pos x).ne'
  have := C.ħ_pos.ne'
  rw [tickDuration_eq, tickRate]; field_simp

theorem tickRate_eq_inv (x : M) : C.tickRate x = (C.tickDuration x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (C.tickRate_mul_tickDuration x)

/-- Ticks over proper time `τ` are the tick rate times `τ`. -/
theorem ticks_eq (x : M) (τ : ℝ) : C.ticks x τ = C.tickRate x * τ := by
  unfold ticks ThermalTime.modularTime tickRate β
  field_simp [(C.kT_pos x).ne', C.ħ_pos.ne']

theorem ticks_properTimeOfTicks (x : M) (s : ℝ) : C.ticks x (C.properTimeOfTicks x s) = s := by
  rw [ticks_eq, properTimeOfTicks, mul_comm s, ← mul_assoc, tickRate_mul_tickDuration, one_mul]

theorem properTimeOfTicks_ticks (x : M) (τ : ℝ) : C.properTimeOfTicks x (C.ticks x τ) = τ := by
  rw [ticks_eq, properTimeOfTicks]
  calc C.tickRate x * τ * C.tickDuration x = (C.tickRate x * C.tickDuration x) * τ := by ring
    _ = τ := by rw [tickRate_mul_tickDuration, one_mul]

/-! ## 1. QM limit -/

/-- Heisenberg evolution with `ħ` explicit, for a Hamiltonian `E` in energy units:
`A ↦ e^{i t E/ħ} A e^{-i t E/ħ}`. -/
def physicalEvolution {n : ℕ} (ħ : ℝ) (E : Matrix (Fin n) (Fin n) ℂ) (t : ℝ)
    (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ModularTime.heisenbergEvolution (((ħ : ℂ))⁻¹ • E) t A

/-- The frequency `E/ħ` at inverse time scale `ħβ` has the same Gibbs weight as `E` at `β`. -/
private theorem rescale_smul {n : ℕ} {ħ : ℝ} (hħ : ħ ≠ 0) (E : Matrix (Fin n) (Fin n) ℂ)
    (β : ℝ) : (-(((ħ * β : ℝ)) : ℂ)) • (((ħ : ℂ))⁻¹ • E) = (-(β : ℂ)) • E := by
  rw [smul_smul]
  congr 1
  have : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  push_cast
  field_simp

/-- **`ħ` made explicit.** The modular flow of `e^{-βE}` computed in the normalisation of
`ModularTime` (`ħ = 1`, Hamiltonian `E/ħ`, inverse temperature `ħβ`) is the modular flow of
the same density matrix: the two normalisations agree. -/
theorem modularFlow_rescale {n : ℕ} {ħ : ℝ} (hħ : ħ ≠ 0) (E : Matrix (Fin n) (Fin n) ℂ)
    (β : ℝ) :
    ModularTime.modularFlow ((((ħ : ℂ))⁻¹) • E) (ħ * β) = ModularTime.modularFlow E β := by
  have hU : ModularTime.gibbsUnnormalized ((((ħ : ℂ))⁻¹) • E) (ħ * β) =
      ModularTime.gibbsUnnormalized E β := by
    unfold ModularTime.gibbsUnnormalized
    rw [rescale_smul hħ]
  have hZ : ModularTime.partitionFunction ((((ħ : ℂ))⁻¹) • E) (ħ * β) =
      ModularTime.partitionFunction E β := by
    unfold ModularTime.partitionFunction; rw [hU]
  have hK : ModularTime.modularHamiltonian ((((ħ : ℂ))⁻¹) • E) (ħ * β) =
      ModularTime.modularHamiltonian E β := by
    unfold ModularTime.modularHamiltonian
    rw [hZ, smul_smul]
    congr 2
    have : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
    push_cast
    field_simp
  funext s A
  unfold ModularTime.modularFlow ModularTime.modularPower
  rw [hK]

/-- **QM limit.** For the Gibbs state `e^{-β E} / Z` at place `x`, the modular flow at parameter
`−s` is Heisenberg evolution (with `ħ`) over the proper time of `s` ticks, `ħ β s`.
Equilibrium (a Gibbs state) is the hypothesis. -/
theorem qm_limit {n : ℕ} (x : M) (E : Matrix (Fin n) (Fin n) ℂ) (s : ℝ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    ModularTime.modularFlow E (C.β x) (-s) A =
      physicalEvolution C.ħ E (C.properTimeOfTicks x s) A := by
  rw [← modularFlow_rescale C.ħ_pos.ne' E (C.β x), ModularTime.modular_flow_is_time_evolution]
  unfold physicalEvolution properTimeOfTicks tickDuration
  congr 2
  ring

/-- **QM limit, read from the clock.** Heisenberg evolution over proper time `τ` at `x` is the
modular flow at minus the registered time `τ / (ħβ)`: in the usual sign the modular parameter is
minus the tick count; in the Connes–Rovelli sign they are equal. -/
theorem qm_limit_ticks {n : ℕ} (x : M) (E : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    physicalEvolution C.ħ E τ A = ModularTime.modularFlow E (C.β x) (-(C.ticks x τ)) A := by
  rw [qm_limit, properTimeOfTicks_ticks]

/-- The Gibbs state at `x` is stationary under the registration clock. -/
theorem gibbs_stationary {n : ℕ} (x : M) (E : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (ModularTime.gibbsState E (C.β x) * physicalEvolution C.ħ E τ A).trace =
      (ModularTime.gibbsState E (C.β x) * A).trace := by
  rw [qm_limit_ticks]
  exact ModularTime.gibbs_expectation_modularFlow_invariant E (C.β x) _ A

/-! ## 2. Thermodynamic limit -/

/-- **Landauer per tick.** Every tick at `x` delivers at least `k_B T ln 2` to the local bath. -/
theorem tickHeat_ge (x : M) (i : ℕ) : C.kB * C.T x * Real.log 2 ≤ C.tickHeat x i :=
  Landauer.BitRegistrationCycle.totalHeat_ge_landauer (C.cycle x i)

theorem tickHeat_pos (x : M) (i : ℕ) : 0 < C.tickHeat x i :=
  lt_of_lt_of_le (mul_pos (C.kT_pos x) (Real.log_pos one_lt_two)) (C.tickHeat_ge x i)

/-- `n` ticks at `x` deliver at least `n k_B T ln 2`. -/
theorem heat_ge (x : M) (n : ℕ) : (n : ℝ) * (C.kB * C.T x * Real.log 2) ≤ C.heat x n := by
  have h := Finset.card_nsmul_le_sum (range n) (C.tickHeat x) (C.kB * C.T x * Real.log 2)
    (fun i _ => C.tickHeat_ge x i)
  rw [nsmul_eq_mul, card_range] at h
  exact h

/-- **The arrow.** Heat delivered is strictly increasing in the tick count. -/
theorem heat_strictMono (x : M) : StrictMono (C.heat x) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  unfold heat
  rw [Finset.sum_range_succ]
  linarith [C.tickHeat_pos x n]

/-- Proper time is strictly increasing in the tick count. -/
theorem properTimeOfTicks_strictMono (x : M) : StrictMono (C.properTimeOfTicks x) :=
  fun _ _ h => mul_lt_mul_of_pos_right h (C.tickDuration_pos x)

/-- **One bit per thermal tick costs the action `ħ ln 2`, wherever the clock sits.** The Landauer
minimum `k_B T ln 2` times the tick duration `ħβ` is exactly `ħ ln 2`, independent of `x`. -/
theorem landauer_action_per_tick (x : M) :
    C.kB * C.T x * Real.log 2 * C.tickDuration x = C.ħ * Real.log 2 := by
  rw [mul_right_comm, kT_mul_tickDuration]

/-- The heat of every tick, times its duration, is at least `ħ ln 2`. -/
theorem tickAction_ge (x : M) (i : ℕ) :
    C.ħ * Real.log 2 ≤ C.tickHeat x i * C.tickDuration x := by
  rw [← C.landauer_action_per_tick x]
  exact mul_le_mul_of_nonneg_right (C.tickHeat_ge x i) (C.tickDuration_pos x).le

/-- Over a stretch of `n` ticks at `x`, heat times tick duration is at least `n ħ ln 2`;
equivalently the mean dissipated power is at least `ħ ln 2 · (k_BT/ħ)²`. -/
theorem heat_mul_tickDuration_ge (x : M) (n : ℕ) :
    (n : ℝ) * (C.ħ * Real.log 2) ≤ C.heat x n * C.tickDuration x := by
  rw [← C.landauer_action_per_tick x, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (C.heat_ge x n) (C.tickDuration_pos x).le

/-- Heat along a sequence of ticks, the `i`-th at place `p i`. -/
def heatAlong (p : ℕ → M) (n : ℕ) : ℝ := ∑ i ∈ range n, C.tickHeat (p i) i

/-- Proper time along a sequence of ticks: the sum of the local thermal times. -/
def properTimeAlong (p : ℕ → M) (n : ℕ) : ℝ := ∑ i ∈ range n, C.tickDuration (p i)

/-- **Heat over a stretch of registered time.** Along ticks at places `p i`, heat is at least
`k_B ln 2 · Σ T(p i)`. -/
theorem heatAlong_ge (p : ℕ → M) (n : ℕ) :
    C.kB * Real.log 2 * ∑ i ∈ range n, C.T (p i) ≤ C.heatAlong p n := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have := C.tickHeat_ge (p i) i
  linarith [show C.kB * Real.log 2 * C.T (p i) = C.kB * C.T (p i) * Real.log 2 by ring]

/-- The minimum heat along any `n` ticks, each weighted by its own thermal duration, is exactly
`n ħ ln 2`: `Σ (k_B T(p i) ln 2) (ħ β(p i)) = n ħ ln 2`. -/
theorem minAction_along (p : ℕ → M) (n : ℕ) :
    ∑ i ∈ range n, C.kB * C.T (p i) * Real.log 2 * C.tickDuration (p i) =
      (n : ℝ) * (C.ħ * Real.log 2) := by
  simp [C.landauer_action_per_tick]

/-- Along any `n` ticks, wherever they sit, `Σ Q_i δτ_i ≥ n ħ ln 2`. -/
theorem actionAlong_ge (p : ℕ → M) (n : ℕ) :
    (n : ℝ) * (C.ħ * Real.log 2) ≤
      ∑ i ∈ range n, C.tickHeat (p i) i * C.tickDuration (p i) := by
  rw [← C.minAction_along p n]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (C.tickHeat_ge (p i) i) (C.tickDuration_pos _).le

/-- The heat along a sequence of ticks is strictly increasing: the arrow along any worldline. -/
theorem heatAlong_strictMono (p : ℕ → M) : StrictMono (C.heatAlong p) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  unfold heatAlong
  rw [Finset.sum_range_succ]
  linarith [C.tickHeat_pos (p n) n]

theorem registrar_kT (x : M) : (C.registrar x).kT = C.kB * C.T x := rfl

theorem registrar_cellHeat (x : M) (i : ℕ) : (C.registrar x).cellHeat i = C.tickHeat x i := rfl

/-! ### The bound is attained -/

/-- A one-bit cycle that saturates Landauer: the copy costs nothing and the reset costs exactly
`k_B T ln 2`. -/
def saturatingCycle (bath : Landauer.ThermalBath) : Landauer.BitRegistrationCycle bath where
  blank := false
  write :=
    { initial := Landauer.ProbDist.uniformBit.prod (Landauer.ProbDist.pointMass false)
      final := Landauer.ProbDist.copyDist Landauer.ProbDist.uniformBit
      heat := 0
      second_law := Landauer.second_law_of_heat_ge_entropy_drop _ _ (by
        rw [Landauer.shannonEntropy_prod_pointMass, Landauer.shannonEntropy_copyDist,
          sub_self, mul_zero]) }
  write_init := rfl
  write_final := rfl
  reset :=
    { initial := Landauer.ProbDist.uniformBit
      final := Landauer.ProbDist.pointMass false
      heat := bath.kT * Real.log 2
      second_law := Landauer.second_law_of_heat_ge_entropy_drop _ _ (by
        rw [Landauer.shannonEntropy_uniformBit, Landauer.shannonEntropy_pointMass, sub_zero]) }
  reset_init := rfl
  reset_final := rfl

theorem saturatingCycle_totalHeat (bath : Landauer.ThermalBath) :
    (saturatingCycle bath).totalHeat = bath.kT * Real.log 2 := by
  simp [saturatingCycle, Landauer.RegistrationCycle.totalHeat]

/-- The registration clock of a temperature field whose every tick saturates Landauer. -/
def saturating {M : Type*} {ħ kB : ℝ} (hħ : 0 < ħ) (hk : 0 < kB) (T : M → ℝ)
    (hT : ∀ x, 0 < T x) : RegistrationClock M where
  ħ := ħ
  kB := kB
  ħ_pos := hħ
  kB_pos := hk
  T := T
  T_pos := hT
  cycle x _ := saturatingCycle ⟨kB, T x, hk, hT x⟩

/-- In the saturating clock, `n` ticks deliver exactly `n k_B T ln 2`. -/
theorem saturating_heat {M : Type*} {ħ kB : ℝ} (hħ : 0 < ħ) (hk : 0 < kB)
    (T : M → ℝ) (hT : ∀ x, 0 < T x) (x : M) (n : ℕ) :
    (saturating hħ hk T hT).heat x n = (n : ℝ) * (kB * T x * Real.log 2) := by
  simp [heat, tickHeat, saturating, saturatingCycle_totalHeat, Landauer.ThermalBath.kT]

end RegistrationClock

/-! ## 3. GR limit: a static field -/

/-- A registration clock in a static gravitational field with lapse `N > 0`, in Tolman–Ehrenfest
equilibrium `T x · N x = T∞`. Static field and equilibrium are these hypotheses. -/
structure StaticRegistrationClock (M : Type*) extends RegistrationClock M where
  /-- Lapse: proper time per Killing time. -/
  N : M → ℝ
  N_pos : ∀ x, 0 < N x
  /-- Temperature at unit lapse. -/
  Tinf : ℝ
  Tinf_pos : 0 < Tinf
  /-- Tolman–Ehrenfest. -/
  tolman : ∀ x, T x * N x = Tinf

namespace StaticRegistrationClock

open RegistrationClock

variable {M : Type*} (S : StaticRegistrationClock M)

/-- The global registered time: ticks per Killing time `t`, `k_B T∞ t / ħ`. -/
def killingTicks (t : ℝ) : ℝ := S.kB * S.Tinf * t / S.ħ

/-- **Ticks per Killing time are uniform.** At every place, the ticks counted over the proper
time `N x · t` of Killing time `t` are `k_B T∞ t / ħ`. -/
theorem ticks_properTime (x : M) (t : ℝ) :
    S.ticks x (ThermalTime.properTime S.N x t) = S.killingTicks t := by
  rw [RegistrationClock.ticks_eq, ThermalTime.properTime, killingTicks, RegistrationClock.tickRate,
    ← S.tolman x]
  ring

theorem ticks_uniform (x y : M) (t : ℝ) :
    S.ticks x (ThermalTime.properTime S.N x t) = S.ticks y (ThermalTime.properTime S.N y t) := by
  rw [ticks_properTime, ticks_properTime]

/-- **Proper time is the local reading of the global clock.** Proper time at `x` over Killing
time `t` is the local tick duration `ħβ(x)` times the global tick count. -/
theorem properTime_eq_local_reading (x : M) (t : ℝ) :
    ThermalTime.properTime S.N x t = S.properTimeOfTicks x (S.killingTicks t) := by
  rw [← ticks_properTime, properTimeOfTicks_ticks]

/-- **Dilation is the tick rate.** The tick rate per proper time is `k_B T∞ / (ħ N)`: it varies as
`1/N`. -/
theorem tickRate_eq_div_lapse (x : M) : S.tickRate x = S.kB * S.Tinf / S.ħ / S.N x := by
  rw [RegistrationClock.tickRate, ← S.tolman x]
  field_simp [(S.N_pos x).ne', S.ħ_pos.ne']

/-- Tick rate times lapse is the global tick rate. -/
theorem tickRate_mul_lapse (x : M) : S.tickRate x * S.N x = S.kB * S.Tinf / S.ħ := by
  rw [tickRate_eq_div_lapse, div_mul_cancel₀ _ (S.N_pos x).ne']

/-- The tick rate is `ThermalTime.localTemperature` (in units `k_B = 1`, for the Killing inverse
temperature `1 / (k_B T∞)`) divided by `ħ`. -/
theorem tickRate_eq_localTemperature (x : M) :
    S.tickRate x = ThermalTime.localTemperature S.N S.ħ (1 / (S.kB * S.Tinf)) x / S.ħ := by
  rw [ThermalTime.localTemperature_one_div, tickRate_eq_div_lapse]
  ring

/-- The ratio of proper times at two places over one Killing interval is the inverse ratio of
their tick rates. -/
theorem properTime_ratio (x y : M) (t : ℝ) :
    ThermalTime.properTime S.N x t * S.tickRate x =
      ThermalTime.properTime S.N y t * S.tickRate y := by
  have hx := S.tickRate_mul_lapse x
  have hy := S.tickRate_mul_lapse y
  rw [ThermalTime.properTime, ThermalTime.properTime]
  calc S.N x * t * S.tickRate x = (S.tickRate x * S.N x) * t := by ring
    _ = (S.tickRate y * S.N y) * t := by rw [hx, hy]
    _ = S.N y * t * S.tickRate y := by ring

/-- **Clock rate depends on mass and energy.** Where the field is deeper (smaller lapse), the local
registration rate per proper time `k_B T / ħ` is higher. -/
theorem tickRate_deeper {x y : M} (hxy : S.N y < S.N x) : S.tickRate x < S.tickRate y := by
  rw [tickRate_eq_div_lapse, tickRate_eq_div_lapse]
  exact div_lt_div_of_pos_left (div_pos (mul_pos S.kB_pos S.Tinf_pos) S.ħ_pos) (S.N_pos y) hxy

/-- Deeper is hotter. -/
theorem temperature_deeper {x y : M} (hxy : S.N y < S.N x) : S.T x < S.T y := by
  have h := S.tickRate_deeper hxy
  unfold RegistrationClock.tickRate at h
  have := (div_lt_div_iff_of_pos_right S.ħ_pos).mp h
  exact lt_of_mul_lt_mul_left this S.kB_pos.le

end StaticRegistrationClock

namespace RegistrationClock

/-- **Uniform ticks iff Tolman–Ehrenfest.** For any registration clock and any lapse, the ticks
counted over one Killing interval agree at all places exactly when `T · N` is constant. -/
theorem uniform_iff_tolman {M : Type*} (C : RegistrationClock M) (N : M → ℝ) :
    (∀ x y t, C.ticks x (ThermalTime.properTime N x t) =
      C.ticks y (ThermalTime.properTime N y t)) ↔ ∃ T₀ : ℝ, ∀ x, C.T x * N x = T₀ := by
  simp_rw [RegistrationClock.ticks_eq]
  rw [ThermalTime.same_reading_iff_constant]
  constructor
  · rintro ⟨T₀, h⟩
    refine ⟨T₀ * C.ħ / C.kB, fun x => ?_⟩
    rw [← h x, RegistrationClock.tickRate]
    field_simp [C.ħ_pos.ne', C.kB_pos.ne']
  · rintro ⟨T₀, h⟩
    refine ⟨C.kB * T₀ / C.ħ, fun x => ?_⟩
    rw [← h x, RegistrationClock.tickRate]
    ring

/-! ### The places as a family of counts

Each place keeps its own count (`RegistrationCore.TickCount`). The history is labelled by Killing
time `t`; the count at `x` is the ticks registered there over its own proper time `N x · t`. -/

/-- The count kept at place `x` in a field with lapse `N`: ticks over proper time `N x · t`. -/
noncomputable def placeCount {M : Type*} (C : RegistrationClock M) (N : M → ℝ)
    (hN : ∀ x, 0 < N x) (x : M) : RegistrationCore.TickCount ℝ where
  count t := C.ticks x (ThermalTime.properTime N x t)
  mono := by
    intro a b hab
    simp only [RegistrationClock.ticks_eq, ThermalTime.properTime]
    have hr : 0 ≤ C.tickRate x := by
      unfold RegistrationClock.tickRate
      exact div_nonneg (mul_nonneg C.kB_pos.le (C.T_pos x).le) C.ħ_pos.le
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hab (hN x).le) hr

theorem placeCount_elapsed {M : Type*} (C : RegistrationClock M) (N : M → ℝ)
    (hN : ∀ x, 0 < N x) (x : M) (p q : ℝ) :
    (C.placeCount N hN x).elapsed p q = C.kB * (C.T x * N x) / C.ħ * (q - p) := by
  simp only [RegistrationCore.TickCount.elapsed, placeCount, RegistrationClock.ticks_eq,
    ThermalTime.properTime, RegistrationClock.tickRate]
  ring

/-- **THEOREM** (every pair of places shares a clock). In any static field, with or without
equilibrium, the counts at two places share a clock, at the ratio of their redshifted
temperatures `T y N y / (T x N x)`. -/
theorem places_share {M : Type*} (C : RegistrationClock M) (N : M → ℝ) (hN : ∀ x, 0 < N x)
    (x y : M) :
    (C.placeCount N hN x).Shares (C.placeCount N hN y)
      (C.T y * N y / (C.T x * N x)) (C.T y * N y / (C.T x * N x)) := by
  have hx : 0 < C.T x * N x := mul_pos (C.T_pos x) (hN x)
  have hy : 0 < C.T y * N y := mul_pos (C.T_pos y) (hN y)
  refine ⟨div_pos hy hx, div_pos hy hx, fun p q _ => ?_⟩
  have h : C.T y * N y / (C.T x * N x) * (C.placeCount N hN x).elapsed p q =
      (C.placeCount N hN y).elapsed p q := by
    rw [placeCount_elapsed, placeCount_elapsed]
    have hħ := C.ħ_pos.ne'
    have hT := (C.T_pos x).ne'
    have hNx := (hN x).ne'
    field_simp
  exact ⟨h.le, h.ge⟩

/-- **THEOREM** (Tolman–Ehrenfest is tick-for-tick agreement). At equilibrium the counts at all
places share a clock at ratio one: the whole static field is one class of
`RegistrationCore.sharedClock_equivalence`. -/
theorem static_places_share {M : Type*} (S : StaticRegistrationClock M) (x y : M) :
    (S.toRegistrationClock.placeCount S.N S.N_pos x).Shares
      (S.toRegistrationClock.placeCount S.N S.N_pos y) 1 1 := by
  have h := places_share S.toRegistrationClock S.N S.N_pos x y
  rwa [S.tolman x, S.tolman y, div_self S.Tinf_pos.ne'] at h

/-- **Schwarzschild.** Outside a mass with Schwarzschild radius `r_s > 0`, at Tolman equilibrium
with temperature `T∞` far away, the saturating registration clock on `r > r_s`. -/
def schwarzschildClock {ħ kB rs Tinf : ℝ} (hħ : 0 < ħ) (hk : 0 < kB) (hrs : 0 < rs)
    (hT : 0 < Tinf) : StaticRegistrationClock {r : ℝ // rs < r} where
  toRegistrationClock := saturating hħ hk
    (fun r => Tinf / BlackHole.redshift rs r.1)
    (fun r => div_pos hT (BlackHole.redshift_pos hrs r.2))
  N r := BlackHole.redshift rs r.1
  N_pos r := BlackHole.redshift_pos hrs r.2
  Tinf := Tinf
  Tinf_pos := hT
  tolman r := div_mul_cancel₀ _ (BlackHole.redshift_pos hrs r.2).ne'

/-- **The registration rate rises toward the mass.** Outside a Schwarzschild mass, a clock closer
to the horizon ticks faster per unit of its own proper time. -/
theorem schwarzschild_tickRate_strictAnti {ħ kB rs Tinf : ℝ} (hħ : 0 < ħ) (hk : 0 < kB)
    (hrs : 0 < rs) (hT : 0 < Tinf) {r₁ r₂ : {r : ℝ // rs < r}} (h : r₁.1 < r₂.1) :
    (schwarzschildClock hħ hk hrs hT).tickRate r₂ <
      (schwarzschildClock hħ hk hrs hT).tickRate r₁ :=
  (schwarzschildClock hħ hk hrs hT).tickRate_deeper
    (BlackHole.redshift_strictMonoOn_Ioi hrs (Set.mem_Ioi.mpr r₁.2)
      (Set.mem_Ioi.mpr r₂.2) h)

/-! ## 4. NS limit -/

section NavierStokes

variable {E : Type*} [NormedAddCommGroup E]

/-- The thermal tick rate `k_B T / ħ` at temperature `T`: the inverse of Kim's Markov time `ħβ`. -/
def thermalTickRate (kB T ħ : ℝ) : ℝ := kB * T / ħ

/-- **Bandwidth ceiling.** A registrar at temperature `T` whose ticks each last at least the thermal
time `ħβ` ticks at most `k_B T / ħ` times per unit time. -/
theorem tickRate_ceiling {kB T ħ d : ℝ} (hk : 0 < kB) (hT : 0 < T) (hħ : 0 < ħ)
    (hd : ħ * (1 / (kB * T)) ≤ d) : 1 / d ≤ thermalTickRate kB T ħ := by
  have h0 : 0 < ħ * (1 / (kB * T)) := by positivity
  calc 1 / d ≤ 1 / (ħ * (1 / (kB * T))) := one_div_le_one_div_of_le h0 hd
    _ = thermalTickRate kB T ħ := by
      unfold thermalTickRate; field_simp [hk.ne', hT.ne', hħ.ne']

/-- A registrar that follows the state `u` of a flow at temperature `T(u)`, ticking at the thermal
rate. Equilibrium at each state is the hypothesis. -/
structure ThermalRegistrar (E : Type*) [NormedAddCommGroup E] where
  ħ : ℝ
  kB : ℝ
  ħ_pos : 0 < ħ
  kB_pos : 0 < kB
  T : E → ℝ
  T_cont : Continuous T
  T_pos : ∀ u, 0 < T u

namespace ThermalRegistrar

/-- Ticks per coordinate time: an `EmergentNavierStokes.Clock`. -/
def toClock (R : ThermalRegistrar E) : EmergentNavierStokes.Clock E where
  w u := thermalTickRate R.kB (R.T u) R.ħ
  w_cont := (continuous_const.mul R.T_cont).div_const _
  w_pos u := div_pos (mul_pos R.kB_pos (R.T_pos u)) R.ħ_pos

/-- The registrar temperature that a clock demands: `T(u) = ħ w(u) / k_B`. -/
def ofClock (c : EmergentNavierStokes.Clock E) {ħ kB : ℝ} (hħ : 0 < ħ) (hk : 0 < kB) :
    ThermalRegistrar E where
  ħ := ħ
  kB := kB
  ħ_pos := hħ
  kB_pos := hk
  T u := ħ * c.w u / kB
  T_cont := (continuous_const.mul c.w_cont).div_const _
  T_pos u := div_pos (mul_pos hħ (c.w_pos u)) hk

/-- Every Navier–Stokes registration clock is a thermal registration clock. -/
theorem toClock_ofClock (c : EmergentNavierStokes.Clock E) {ħ kB : ℝ} (hħ : 0 < ħ)
    (hk : 0 < kB) : (ofClock c hħ hk).toClock = c := by
  obtain ⟨w, _, _⟩ := c
  simp only [toClock, ofClock, thermalTickRate, EmergentNavierStokes.Clock.mk.injEq]
  funext u
  field_simp

/-- **NS limit.** If the thermal registrar's ticks diverge as `t → T★⁻`, the clocked solution is a
global solution of the emergent-time equation `dv/dτ = F(v) / (k_B T(v)/ħ)`. -/
theorem registration_emergent_global [NormedSpace ℝ E] (R : ThermalRegistrar E) {F : E → E}
    (S : EmergentNavierStokes.ClockedSolution F)
    (hdiv : Filter.Tendsto (EmergentNavierStokes.regTime S R.toClock) (nhdsWithin S.T (Set.Iio S.T))
      Filter.atTop) :
    EmergentNavierStokes.sigma S R.toClock 0 = 0 ∧
    StrictMonoOn (EmergentNavierStokes.sigma S R.toClock) (Set.Ici 0) ∧
    Set.MapsTo (EmergentNavierStokes.sigma S R.toClock) (Set.Ici 0) (Set.Ico 0 S.T) ∧
    Set.SurjOn (EmergentNavierStokes.sigma S R.toClock) (Set.Ici 0) (Set.Ico 0 S.T) ∧
    ∀ τ > 0, HasDerivAt (S.u ∘ EmergentNavierStokes.sigma S R.toClock)
      ((thermalTickRate R.kB (R.T ((S.u ∘ EmergentNavierStokes.sigma S R.toClock) τ)) R.ħ)⁻¹ •
        F ((S.u ∘ EmergentNavierStokes.sigma S R.toClock) τ)) τ :=
  EmergentNavierStokes.emergent_global hdiv

end ThermalRegistrar

end NavierStokes

/-! ## 5. Capstone -/

/-- **One registration clock, three limits (and Navier–Stokes).** In a static field at
Tolman–Ehrenfest equilibrium, with a Gibbs state `e^{-β(x)E}` at each place:
* (QM) at every place, minus the global tick count `k_B T∞ t / ħ` is the modular parameter (usual
  sign; Connes–Rovelli's reversed sign makes them equal) whose flow is Heisenberg evolution over
  the local proper time `N x · t`;
* (thermo) every tick costs at least `k_B T ln 2`, heat is strictly increasing in the count, and
  the Landauer minimum times the tick duration is `ħ ln 2` at every place;
* (GR) the count over a Killing interval is the same at every place, and proper time is the local
  tick duration times that count;
* (NS) any thermal registrar whose ticks diverge at `T★` makes a clocked solution global in
  registered time. -/
theorem registration_clock_bridge {M : Type*} (S : StaticRegistrationClock M) {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℂ) :
    (∀ x t A, ModularTime.modularFlow H (S.β x) (-(S.killingTicks t)) A =
        RegistrationClock.physicalEvolution S.ħ H (ThermalTime.properTime S.N x t) A) ∧
    (∀ x i, S.kB * S.T x * Real.log 2 ≤ S.tickHeat x i) ∧
    (∀ x, StrictMono (S.heat x)) ∧
    (∀ x, S.kB * S.T x * Real.log 2 * S.tickDuration x = S.ħ * Real.log 2) ∧
    (∀ x y t, S.ticks x (ThermalTime.properTime S.N x t) =
        S.ticks y (ThermalTime.properTime S.N y t)) ∧
    (∀ x t, ThermalTime.properTime S.N x t = S.properTimeOfTicks x (S.killingTicks t)) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (R : ThermalRegistrar E)
        {F : E → E} (sol : EmergentNavierStokes.ClockedSolution F),
        Filter.Tendsto (EmergentNavierStokes.regTime sol R.toClock)
          (nhdsWithin sol.T (Set.Iio sol.T)) Filter.atTop →
        Set.SurjOn (EmergentNavierStokes.sigma sol R.toClock) (Set.Ici 0) (Set.Ico 0 sol.T) ∧
        ∀ τ > 0, HasDerivAt (sol.u ∘ EmergentNavierStokes.sigma sol R.toClock)
          ((R.toClock.w ((sol.u ∘ EmergentNavierStokes.sigma sol R.toClock) τ))⁻¹ •
            F ((sol.u ∘ EmergentNavierStokes.sigma sol R.toClock) τ)) τ) := by
  refine ⟨fun x t A => ?_, S.tickHeat_ge, S.heat_strictMono, S.landauer_action_per_tick,
    S.ticks_uniform, S.properTime_eq_local_reading, fun R _ sol hdiv => ?_⟩
  · rw [S.qm_limit, ← S.properTime_eq_local_reading]
  · obtain ⟨_, _, _, hs, hd⟩ := EmergentNavierStokes.emergent_global hdiv
    exact ⟨hs, hd⟩

end RegistrationClock

end Unification

#print axioms Unification.RegistrationClock.β_pos
#print axioms Unification.RegistrationClock.kT_pos
#print axioms Unification.RegistrationClock.tickDuration_pos
#print axioms Unification.RegistrationClock.tickRate_pos
#print axioms Unification.RegistrationClock.tickDuration_eq
#print axioms Unification.RegistrationClock.kT_mul_tickDuration
#print axioms Unification.RegistrationClock.tickRate_mul_tickDuration
#print axioms Unification.RegistrationClock.tickRate_eq_inv
#print axioms Unification.RegistrationClock.ticks_eq
#print axioms Unification.RegistrationClock.ticks_properTimeOfTicks
#print axioms Unification.RegistrationClock.properTimeOfTicks_ticks
#print axioms Unification.RegistrationClock.rescale_smul
#print axioms Unification.RegistrationClock.modularFlow_rescale
#print axioms Unification.RegistrationClock.qm_limit
#print axioms Unification.RegistrationClock.qm_limit_ticks
#print axioms Unification.RegistrationClock.gibbs_stationary
#print axioms Unification.RegistrationClock.tickHeat_ge
#print axioms Unification.RegistrationClock.tickHeat_pos
#print axioms Unification.RegistrationClock.heat_ge
#print axioms Unification.RegistrationClock.heat_strictMono
#print axioms Unification.RegistrationClock.properTimeOfTicks_strictMono
#print axioms Unification.RegistrationClock.landauer_action_per_tick
#print axioms Unification.RegistrationClock.tickAction_ge
#print axioms Unification.RegistrationClock.heat_mul_tickDuration_ge
#print axioms Unification.RegistrationClock.heatAlong_ge
#print axioms Unification.RegistrationClock.minAction_along
#print axioms Unification.RegistrationClock.actionAlong_ge
#print axioms Unification.RegistrationClock.heatAlong_strictMono
#print axioms Unification.RegistrationClock.registrar_kT
#print axioms Unification.RegistrationClock.registrar_cellHeat
#print axioms Unification.RegistrationClock.saturatingCycle_totalHeat
#print axioms Unification.RegistrationClock.saturating_heat
#print axioms Unification.StaticRegistrationClock.ticks_properTime
#print axioms Unification.StaticRegistrationClock.ticks_uniform
#print axioms Unification.StaticRegistrationClock.properTime_eq_local_reading
#print axioms Unification.StaticRegistrationClock.tickRate_eq_div_lapse
#print axioms Unification.StaticRegistrationClock.tickRate_mul_lapse
#print axioms Unification.StaticRegistrationClock.tickRate_eq_localTemperature
#print axioms Unification.StaticRegistrationClock.properTime_ratio
#print axioms Unification.StaticRegistrationClock.tickRate_deeper
#print axioms Unification.StaticRegistrationClock.temperature_deeper
#print axioms Unification.RegistrationClock.uniform_iff_tolman
#print axioms Unification.RegistrationClock.schwarzschild_tickRate_strictAnti
#print axioms Unification.RegistrationClock.tickRate_ceiling
#print axioms Unification.RegistrationClock.ThermalRegistrar.toClock_ofClock
#print axioms Unification.RegistrationClock.ThermalRegistrar.registration_emergent_global
#print axioms Unification.RegistrationClock.registration_clock_bridge
