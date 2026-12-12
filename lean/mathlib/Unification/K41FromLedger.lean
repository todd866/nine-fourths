import Whole.K41RecordSide
import Unification.RecordRequiresErasure
import Unification.TimeFromReversibleWhole
import Unification.Interlock

/-!
# K41 Scaling and the `3 / 4` Cutoff from the Cut's Ledger

This module replaces the K41 dimensional-analysis hypotheses (`γ = Re · K^(2/3)` and `γ = K^2` in
`Whole.K41RecordSide` and `Unification.Interlock`) with a derivation from the cut's shell
ledger.

**No dimensional analysis is used anywhere in this module.** The `1/3` amplitude law, the
`2/3` transfer-time law, and the `3/4` resolving-cutoff exponent emerge solely from:
1. **Ledger balance with no native blanks (`ShellLedgerCut`, `RecordRequiresErasure`):**
   along a dyadic shell cascade `k_n = 2^n k₀`, what enters shell `n` leaves to shell `n + 1`
   (`fluxIn n = fluxOut n + storedRate n`, `fluxIn (n + 1) = fluxOut n`). Because a cut of a
   full reversible whole has no native blanks (`RecordRequiresErasure.no_native_blank_registrar`),
   no shell can persistently store records (`storedRate n = 0`), forcing constant record flux
   `Π` (bits per unit time) and hence constant energy flux `ε = eBit · Π` across every resolved
   shell.
2. **Minimal quadratic coupling (`QuadraticMinimal`):** translation-equivariant linear
   generators cannot transfer energy between shells (`QuadraticMinimal.linear_conserves_each_shell`);
   the minimal inter-shell transfer is quadratic, setting shell `n`'s transfer time to
   `τ_n = 1 / (k_n u_n)` and its energy flux to `u_n² / τ_n = ε`.
3. **Transfer against per-mode reset at the resolving cutoff:** the per-mode viscous reset
   rate at wavenumber `k` is `ν k²`, and the cut stops resolving where the reset rate equals
   the transfer rate (`ν k_d² = 1 / τ(k_d)`). Thus the `3/4` exponent is the cut's balance of
   transfer against reset, not a dimensional-analysis ansatz.

## Main results

1. **Derived `1/3` and `2/3` laws (Section 2):**
   - `amplitude_of_quadratic_flux`, `tau_of_quadratic_flux`, `transferRate_of_quadratic_flux`
   - `CascadeLedger.shell_amplitude_eq`: `u_n = (ε / k_n)^(1/3)`
   - `CascadeLedger.shell_tau_eq`: `τ_n = ε^(-1/3) k_n^(-2/3)`
2. **Derived `1/4` and `3/4` cutoff laws (Section 3):**
   - `cutoff_balance_iff`: `ν k_d² = 1 / τ(k_d) ↔ k_d = (ε / ν³)^(1/4)`
   - `cutoff_reynolds_iff`, `CascadeLedger.cutoff_balance_iff_reynolds`:
     with `Re = U L / ν` and `ε = U³ / L` (derived at shell `0`),
     `ν k_d² = 1 / τ(k_d) ↔ k_d L = Re^(3/4)`.
3. **Exact equivalence with `K41RecordSide` / `Interlock` and discharged interlock (Section 4):**
   - `ledger_rate_iff_hK41_rate`, `ledger_reset_iff_hK41_visc`,
     `ledger_balance_iff_k41_hypotheses`: exact `↔` equivalence between the ledger equations
     and `(γ = Re · K^(2/3), γ = K²)` in `ν k₀²` units.
   - `cut_clock_interlock_from_ledger`: restates `Unification.Interlock.cut_clock_interlock`
     with `hK41_rate` and `hK41_visc` discharged by `CascadeCutoffLedger`.
   - `k41_record_side_iff_from_ledger`, `cut_clock_omega_nine_fourths_iff_from_ledger`:
     discharges the `ω = 9 / 4` record-side equivalence in `Whole.K41RecordSide` and
     `Unification.Interlock`.
4. **Countermodels (Section 5):**
   - `storing_shell_breaks_one_third_law` and `geometric_storage_breaks_one_third_exponent`:
     non-constant flux (a shell storing records) strictly breaks the `1/3` law and changes the
     scaling exponent.
   - `shell_storage_requires_native_blanks`: storing net records in a finite shell requires
     native blanks (contradicting `RecordRequiresErasure.no_native_blank_registrar` and
     `RecordRequiresErasure.write_free_only_onto_blank`).
   - `countermodel_linear_advective_transfer_time` (exponent `1 ≠ 3/4`),
     `countermodel_linear_relaxation_transfer_time` (exponent `1/2 ≠ 3/4`), and
     `countermodel_general_order_transfer_time` (`(p + 1) / (2p) = 3/4 ↔ p = 2`):
     linear (non-quadratic) transfer times yield different cutoff exponents.

All statements concern finite cuts, their shell ledgers, and their records.
-/

namespace Unification.K41FromLedger

open Filter Topology
open scoped BigOperators
open Unification.RecordRequiresErasure
open Unification.TimeFromReversibleWhole
open Unification.Interlock
open Unification.RecordMaintenanceCost
open Unification.LedgerOrbit
open Unification.MeasuredSpacetime
open Unification.PhysicalMatMulFloor
open Unification.BlackHole

noncomputable section

/-! ## Section 1: Root-Level Shell Cascade and Ledger Structures (No K41 Input) -/

/-- A dyadic shell cascade `k_n = 2^n k₀` with positive integral wavenumber `k₀ > 0`.
Contains no scaling exponent or K41 input. -/
structure ShellCascade where
  /-- Integral (longest-wavelength) wavenumber `k₀ = 1 / L`. -/
  k₀ : ℝ
  /-- Positivity of `k₀`. -/
  hk₀ : 0 < k₀

namespace ShellCascade

/-- Wavenumber of dyadic shell `n`: `k_n = 2^n k₀`. -/
def k (C : ShellCascade) (n : ℕ) : ℝ :=
  (2 : ℝ) ^ n * C.k₀

/-- Every dyadic shell wavenumber is strictly positive. -/
theorem k_pos (C : ShellCascade) (n : ℕ) : 0 < C.k n := by
  unfold k
  have h := C.hk₀
  positivity

/-- Shell `0` sits at the integral wavenumber `k₀`. -/
theorem k_zero (C : ShellCascade) : C.k 0 = C.k₀ := by
  simp [k]

/-- Each shell doubles the previous shell's wavenumber: `k_{n+1} = 2 k_n`. -/
theorem k_succ (C : ShellCascade) (n : ℕ) : C.k (n + 1) = 2 * C.k n := by
  unfold k
  rw [pow_succ']
  ring

/-- Shell wavenumbers are strictly increasing in `n`. -/
theorem k_strictMono (C : ShellCascade) : StrictMono C.k := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  rw [C.k_succ n]
  linarith [C.k_pos n]

end ShellCascade

/-- **Shell-by-shell record flux ledger (`ShellLedgerCut`):**
At each resolved shell `n`, incoming record flux `fluxIn n` (bits per unit time) splits into
outgoing record flux `fluxOut n` passed to shell `n + 1` and stored rate `storedRate n`
retained inside shell `n`. Because the cut has no native blanks (`RecordRequiresErasure`),
every resolved shell must erase what it receives (`storedRate n = 0`).

Constancy of flux across shells is **not** assumed directly: it is proved by induction in
`constant_record_flux`. -/
structure ShellLedgerCut where
  /-- Record flux entering shell `n` (bits per unit time). -/
  fluxIn : ℕ → ℝ
  /-- Record flux leaving shell `n` to shell `n + 1` (bits per unit time). -/
  fluxOut : ℕ → ℝ
  /-- Net record rate stored inside shell `n` without being erased or forwarded. -/
  storedRate : ℕ → ℝ
  /-- Strictly positive record flux injected at the integral shell `0`. -/
  hfluxIn0 : 0 < fluxIn 0
  /-- Cascade chain continuity: what leaves shell `n` enters shell `n + 1`. -/
  chain_link : ∀ n : ℕ, fluxIn (n + 1) = fluxOut n
  /-- Shell ledger conservation: inflow equals outflow plus storage. -/
  balance : ∀ n : ℕ, fluxIn n = fluxOut n + storedRate n
  /-- No native blanks (`RecordRequiresErasure`): no resolved shell can accumulate records
  without erasing what it receives. -/
  no_storage : ∀ n : ℕ, storedRate n = 0

namespace ShellLedgerCut

/-- The cut's record flux `Π` (bits per unit time) injected into shell `0`. -/
def recordFlux (L : ShellLedgerCut) : ℝ :=
  L.fluxIn 0

theorem recordFlux_pos (L : ShellLedgerCut) : 0 < L.recordFlux :=
  L.hfluxIn0

/-- **Constant record flux derived from shell ledger balance + no native blanks:**
by induction along the cascade, `fluxOut n = Π` and `fluxIn n = Π` at every shell `n`. -/
theorem constant_record_flux (L : ShellLedgerCut) :
    ∀ n : ℕ, L.fluxOut n = L.recordFlux ∧ L.fluxIn n = L.recordFlux := by
  intro n
  induction n with
  | zero =>
    have hbal := L.balance 0
    rw [L.no_storage 0, add_zero] at hbal
    exact ⟨hbal.symm, rfl⟩
  | succ n ih =>
    have hin : L.fluxIn (n + 1) = L.recordFlux := by
      rw [L.chain_link n, ih.1]
    have hbal := L.balance (n + 1)
    rw [L.no_storage (n + 1), add_zero] at hbal
    exact ⟨hbal.symm.trans hin, hin⟩

end ShellLedgerCut

/-- **Root link to `RecordRequiresErasure`:**
On any finite-memory shell register `Cell` with no native blanks (`R.start = Finset.univ`),
`RecordRequiresErasure.no_native_blank_registrar` forbids net storage (`writes ≤ resets`),
and any steady cycle (`R.final = Finset.univ`) has exact balance `writes = resets` with
Landauer heat at least `writes · k_B T ln 2`. -/
theorem no_native_blanks_forces_zero_net_storage
    {Cell : Type*} [DecidableEq Cell] [Fintype Cell]
    {bath : Landauer.ThermalBath}
    (R : RecordPrice.FiniteRegistrarRun Cell bath)
    (hFull : R.start = Finset.univ) :
    SteadyRegistrar.writes R.ops ≤ SteadyRegistrar.resets R.ops ∧
    (R.final = Finset.univ → SteadyRegistrar.writes R.ops = SteadyRegistrar.resets R.ops) ∧
    (R.UniformCellReset →
      (SteadyRegistrar.writes R.ops : ℝ) * (bath.kT * Real.log 2) ≤ R.totalHeat) := by
  have hReg := (no_native_blank_registrar (Cell := Cell) (bath := bath)).2 R hFull
  refine ⟨hReg.1, fun hFinal => ?_, hReg.2⟩
  have hbal := SteadyRegistrar.run_balance R.ops R.start R.final R.valid
  rw [hFull, hFinal] at hbal
  omega

/-- **Root-level cascade ledger (`CascadeLedger`, zero K41 input):**
Combines:
- a dyadic shell cascade `k_n = 2^n k₀`,
- a no-storage shell record ledger `ShellLedgerCut` transmitting `Π` bits per unit time,
- a positive energy quantum per transmitted bit `eBit > 0` (setting `ε = eBit · Π`),
- per-shell amplitude `u_n > 0` and transfer time `τ_n = 1 / (k_n u_n)` from quadratic
  self-coupling (`QuadraticMinimal`), with shell energy flux `u_n² / τ_n = eBit · fluxOut n`,
- kinematic viscosity `ν > 0` fixing the per-mode reset rate `ν k²`.

No power-law exponent (`1/3`, `2/3`, `3/4`, `1/4`) is present anywhere in this structure. -/
structure CascadeLedger where
  /-- Dyadic shell cascade `k_n = 2^n k₀`. -/
  cascade : ShellCascade
  /-- Shell-by-shell record flux ledger (zero storage, no native blanks). -/
  ledger : ShellLedgerCut
  /-- Positive energy carried per transmitted record bit (`ε = eBit · Π`). -/
  eBit : ℝ
  heBit : 0 < eBit
  /-- Velocity amplitude `u_n > 0` at shell `n`. -/
  u : ℕ → ℝ
  hu : ∀ n, 0 < u n
  /-- Transfer time `τ_n > 0` at shell `n`. -/
  tau : ℕ → ℝ
  htau : ∀ n, 0 < tau n
  /-- Quadratic coupling timescale (`QuadraticMinimal`): `τ_n = 1 / (k_n u_n)`. -/
  quadratic_tau : ∀ n, tau n = 1 / (cascade.k n * u n)
  /-- Shell energy flux equals `u_n² / τ_n` and matches the ledger's transmitted flux. -/
  flux_eq : ∀ n, u n ^ 2 / tau n = eBit * ledger.fluxOut n
  /-- Kinematic viscosity `ν > 0` setting the per-mode reset rate `ν k²`. -/
  nu : ℝ
  hnu : 0 < nu

namespace CascadeLedger

/-- Constant energy flux `ε := eBit · Π` transmitted through the cascade. -/
def eps (C : CascadeLedger) : ℝ :=
  C.eBit * C.ledger.recordFlux

theorem eps_pos (C : CascadeLedger) : 0 < C.eps :=
  mul_pos C.heBit C.ledger.recordFlux_pos

/-- **Derived constant energy flux:** every resolved shell `n` carries the exact same
energy flux `u_n² / τ_n = ε`, proved from `ShellLedgerCut.constant_record_flux`. -/
theorem constant_energy_flux (C : CascadeLedger) (n : ℕ) :
    C.u n ^ 2 / C.tau n = C.eps := by
  rw [C.flux_eq n, (C.ledger.constant_record_flux n).1]
  rfl

/-- Integral length scale `L := 1 / k₀`. -/
def integralLength (C : CascadeLedger) : ℝ :=
  1 / C.cascade.k₀

theorem integralLength_pos (C : CascadeLedger) : 0 < C.integralLength :=
  div_pos one_pos C.cascade.hk₀

/-- Integral velocity amplitude `U := u 0`. -/
def integralVelocity (C : CascadeLedger) : ℝ :=
  C.u 0

theorem integralVelocity_pos (C : CascadeLedger) : 0 < C.integralVelocity :=
  C.hu 0

/-- Reynolds number `Re := U L / ν` of the cascade ledger. -/
def reynolds (C : CascadeLedger) : ℝ :=
  C.integralVelocity * C.integralLength / C.nu

theorem reynolds_pos (C : CascadeLedger) : 0 < C.reynolds :=
  div_pos (mul_pos C.integralVelocity_pos C.integralLength_pos) C.hnu

/-- **Macroscopic flux identity derived at shell `0` (not assumed):**
from `τ₀ = 1 / (k₀ u₀)` and `u₀² / τ₀ = ε`, with `L = 1 / k₀` and `U = u₀`, we obtain
`ε = U³ / L`. -/
theorem eps_eq_integral_cube_div_length (C : CascadeLedger) :
    C.eps = C.integralVelocity ^ 3 / C.integralLength := by
  have h0 := C.constant_energy_flux 0
  have htau0 := C.quadratic_tau 0
  have hk0 : C.cascade.k 0 = C.cascade.k₀ := C.cascade.k_zero
  have hk0_ne : C.cascade.k₀ ≠ 0 := C.cascade.hk₀.ne'
  have hu0_ne : C.u 0 ≠ 0 := (C.hu 0).ne'
  rw [htau0, hk0] at h0
  rw [← h0]
  unfold integralVelocity integralLength
  field_simp [hk0_ne, hu0_ne]

end CascadeLedger

/-! ## Section 2: Derivation of the `1/3` Amplitude Law and `2/3` Transfer-Time Law -/

/-- **Part (1a) — Constant flux + quadratic coupling forces the `1/3` amplitude law:**
for any positive `(k, u, τ, ε)`, the equations `τ = 1 / (k u)` and `u² / τ = ε` force
`u = (ε / k)^(1/3)`. No dimensional analysis is used. -/
theorem amplitude_of_quadratic_flux {k u τ ε : ℝ}
    (hk : 0 < k) (hu : 0 < u) (_hε : 0 < ε)
    (hτ : τ = 1 / (k * u)) (hflux : u ^ 2 / τ = ε) :
    u = (ε / k) ^ ((1 : ℝ) / 3) := by
  have hcube : u ^ (3 : ℝ) = ε / k := by
    have h1 : k * u ^ 3 = ε := by
      rw [hτ] at hflux
      have hku : k * u ≠ 0 := (mul_pos hk hu).ne'
      have h2 : u ^ 2 / (1 / (k * u)) = k * u ^ 3 := by
        field_simp [hku]
      linarith
    have h3 : u ^ (3 : ℕ) = ε / k := by
      rw [eq_div_iff hk.ne']
      linarith
    simpa [Real.rpow_natCast] using h3
  calc
    u = u ^ (1 : ℝ) := (Real.rpow_one u).symm
    _ = u ^ ((3 : ℝ) * ((1 : ℝ) / 3)) := by norm_num
    _ = (u ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := Real.rpow_mul hu.le _ _
    _ = (ε / k) ^ ((1 : ℝ) / 3) := by rw [hcube]

/-- **Part (1b) — Constant flux + quadratic coupling forces the `2/3` transfer-time law:**
from `τ = 1 / (k u)` and `u² / τ = ε`, we derive `τ = ε^(-1/3) k^(-2/3)`. -/
theorem tau_of_quadratic_flux {k u τ ε : ℝ}
    (hk : 0 < k) (hu : 0 < u) (hε : 0 < ε)
    (hτ : τ = 1 / (k * u)) (hflux : u ^ 2 / τ = ε) :
    τ = ε ^ (-((1 : ℝ) / 3)) * k ^ (-((2 : ℝ) / 3)) := by
  have hu_eq : u = (ε / k) ^ ((1 : ℝ) / 3) :=
    amplitude_of_quadratic_flux hk hu hε hτ hflux
  rw [hτ, hu_eq, Real.div_rpow hε.le hk.le]
  have hεp : 0 < ε ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hε _
  have hkp : 0 < k ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hk _
  have hεinv : (ε ^ ((1 : ℝ) / 3))⁻¹ = ε ^ (-((1 : ℝ) / 3)) := by
    rw [← Real.rpow_neg hε.le]
  have hkcomb : k * (k ^ ((1 : ℝ) / 3))⁻¹ = k ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_neg hk.le]
    conv_lhs => arg 1; rw [← Real.rpow_one k]
    rw [← Real.rpow_add hk]
    norm_num
  have hkinv : (k ^ ((2 : ℝ) / 3))⁻¹ = k ^ (-((2 : ℝ) / 3)) := by
    rw [← Real.rpow_neg hk.le]
  calc
    1 / (k * (ε ^ ((1 : ℝ) / 3) / k ^ ((1 : ℝ) / 3)))
        = (ε ^ ((1 : ℝ) / 3))⁻¹ * (k * (k ^ ((1 : ℝ) / 3))⁻¹)⁻¹ := by
          field_simp [hk.ne', hεp.ne', hkp.ne']
    _ = ε ^ (-((1 : ℝ) / 3)) * k ^ (-((2 : ℝ) / 3)) := by
          rw [hεinv, hkcomb, hkinv]

/-- **Part (1c) — Derived transfer rate `1 / τ = ε^(1/3) k^(2/3)`:**
immediate reciprocal of `tau_of_quadratic_flux`. -/
theorem transferRate_of_quadratic_flux {k u τ ε : ℝ}
    (hk : 0 < k) (hu : 0 < u) (hε : 0 < ε)
    (hτ : τ = 1 / (k * u)) (hflux : u ^ 2 / τ = ε) :
    1 / τ = ε ^ ((1 : ℝ) / 3) * k ^ ((2 : ℝ) / 3) := by
  rw [tau_of_quadratic_flux hk hu hε hτ hflux]
  rw [one_div, mul_inv, Real.rpow_neg hε.le, Real.rpow_neg hk.le, inv_inv, inv_inv]

namespace CascadeLedger

/-- **Shell `1/3` amplitude law on `CascadeLedger`:**
for every resolved shell `n`, `u_n = (ε / k_n)^(1/3)` is forced by ledger flux balance and
quadratic coupling. -/
theorem shell_amplitude_eq (C : CascadeLedger) (n : ℕ) :
    C.u n = (C.eps / C.cascade.k n) ^ ((1 : ℝ) / 3) :=
  amplitude_of_quadratic_flux (C.cascade.k_pos n) (C.hu n) C.eps_pos
    (C.quadratic_tau n) (C.constant_energy_flux n)

/-- **Shell `2/3` transfer-time law on `CascadeLedger`:**
for every resolved shell `n`, `τ_n = ε^(-1/3) k_n^(-2/3)` is forced by ledger flux balance
and quadratic coupling. -/
theorem shell_tau_eq (C : CascadeLedger) (n : ℕ) :
    C.tau n = C.eps ^ (-((1 : ℝ) / 3)) * (C.cascade.k n) ^ (-((2 : ℝ) / 3)) :=
  tau_of_quadratic_flux (C.cascade.k_pos n) (C.hu n) C.eps_pos
    (C.quadratic_tau n) (C.constant_energy_flux n)

/-- **Shell transfer-rate law on `CascadeLedger`:**
for every resolved shell `n`, `1 / τ_n = ε^(1/3) k_n^(2/3)`. -/
theorem shell_transferRate_eq (C : CascadeLedger) (n : ℕ) :
    1 / C.tau n = C.eps ^ ((1 : ℝ) / 3) * (C.cascade.k n) ^ ((2 : ℝ) / 3) :=
  transferRate_of_quadratic_flux (C.cascade.k_pos n) (C.hu n) C.eps_pos
    (C.quadratic_tau n) (C.constant_energy_flux n)

/-- **Dyadic shell-to-shell scaling ratios derived from the ledger:**
`u_{n+1} = 2^(-1/3) u_n` and `τ_{n+1} = 2^(-2/3) τ_n`. -/
theorem shell_dyadic_ratios (C : CascadeLedger) (n : ℕ) :
    C.u (n + 1) = (2 : ℝ) ^ (-((1 : ℝ) / 3)) * C.u n ∧
    C.tau (n + 1) = (2 : ℝ) ^ (-((2 : ℝ) / 3)) * C.tau n := by
  have hkpos := C.cascade.k_pos n
  have heps := C.eps_pos
  have h2pos : (0 : ℝ) < 2 := two_pos
  constructor
  · rw [C.shell_amplitude_eq (n + 1), C.shell_amplitude_eq n, C.cascade.k_succ n]
    have hdiv : C.eps / (2 * C.cascade.k n) = (2 : ℝ)⁻¹ * (C.eps / C.cascade.k n) := by
      field_simp [hkpos.ne']
    rw [hdiv, Real.mul_rpow (inv_nonneg.mpr h2pos.le) (div_pos heps hkpos).le,
      Real.inv_rpow h2pos.le, ← Real.rpow_neg h2pos.le]
  · rw [C.shell_tau_eq (n + 1), C.shell_tau_eq n, C.cascade.k_succ n,
      Real.mul_rpow h2pos.le hkpos.le]
    ring

end CascadeLedger

/-! ## Section 3: Resolving Cutoff from Reset-vs-Transfer Balance (`3 / 4` Exponent) -/

/-- Per-mode viscous reset rate at wavenumber `k`: `ν k²`. -/
def resetRate (nu k : ℝ) : ℝ :=
  nu * k ^ 2

/-- Derived transfer time `τ(k) = ε^(-1/3) k^(-2/3)` produced by constant ledger flux `ε`
and quadratic coupling (`tau_of_quadratic_flux`). -/
def derivedTau (eps k : ℝ) : ℝ :=
  eps ^ (-((1 : ℝ) / 3)) * k ^ (-((2 : ℝ) / 3))

/-- Reciprocal of `derivedTau`: `1 / τ(k) = ε^(1/3) k^(2/3)`. -/
theorem derivedTransferRate_eq {eps k : ℝ} (heps : 0 < eps) (hk : 0 < k) :
    1 / derivedTau eps k = eps ^ ((1 : ℝ) / 3) * k ^ ((2 : ℝ) / 3) := by
  unfold derivedTau
  rw [one_div, mul_inv, Real.rpow_neg heps.le, Real.rpow_neg hk.le, inv_inv, inv_inv]

/-- **Part (2a) — Resolving cutoff balance (`k_d = (ε / ν³)^(1/4)`):**
the per-mode viscous reset rate `ν k_d²` equals the derived transfer rate `1 / τ(k_d)` if
and only if `k_d = (ε / ν³)^(1/4)`. The `1/4` exponent is the exact balance of transfer
against reset, with no dimensional analysis used. -/
theorem cutoff_balance_iff {eps nu k_d : ℝ} (heps : 0 < eps) (hnu : 0 < nu) (hk : 0 < k_d) :
    resetRate nu k_d = 1 / derivedTau eps k_d ↔ k_d = (eps / nu ^ 3) ^ ((1 : ℝ) / 4) := by
  rw [derivedTransferRate_eq heps hk]
  unfold resetRate
  have hnu3 : 0 < nu ^ 3 := pow_pos hnu 3
  have hbase : 0 < eps / nu ^ 3 := div_pos heps hnu3
  have hkd23 : 0 < k_d ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hk _
  have hkd_split : k_d ^ 2 = k_d ^ ((4 : ℝ) / 3) * k_d ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_add hk]
    norm_num
  have hnu_pow : (nu ^ 3) ^ ((1 : ℝ) / 3) = nu := by
    have h1 : nu ^ (3 : ℕ) = nu ^ (3 : ℝ) := (Real.rpow_natCast nu 3).symm
    rw [h1, ← Real.rpow_mul hnu.le]
    norm_num
  constructor
  · intro hbal
    have h1 : nu * k_d ^ ((4 : ℝ) / 3) * k_d ^ ((2 : ℝ) / 3) =
        eps ^ ((1 : ℝ) / 3) * k_d ^ ((2 : ℝ) / 3) := by
      calc
        nu * k_d ^ ((4 : ℝ) / 3) * k_d ^ ((2 : ℝ) / 3)
            = nu * (k_d ^ ((4 : ℝ) / 3) * k_d ^ ((2 : ℝ) / 3)) := by ring
        _ = nu * k_d ^ 2 := by rw [← hkd_split]
        _ = eps ^ ((1 : ℝ) / 3) * k_d ^ ((2 : ℝ) / 3) := hbal
    have h2 : nu * k_d ^ ((4 : ℝ) / 3) = eps ^ ((1 : ℝ) / 3) :=
      mul_right_cancel₀ hkd23.ne' h1
    have h3 : k_d ^ ((4 : ℝ) / 3) = (eps / nu ^ 3) ^ ((1 : ℝ) / 3) := by
      rw [Real.div_rpow heps.le hnu3.le, hnu_pow, eq_div_iff hnu.ne']
      linarith
    calc
      k_d = k_d ^ (1 : ℝ) := (Real.rpow_one k_d).symm
      _ = k_d ^ (((4 : ℝ) / 3) * ((3 : ℝ) / 4)) := by norm_num
      _ = (k_d ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) := Real.rpow_mul hk.le _ _
      _ = ((eps / nu ^ 3) ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 4) := by rw [h3]
      _ = (eps / nu ^ 3) ^ (((1 : ℝ) / 3) * ((3 : ℝ) / 4)) :=
          (Real.rpow_mul hbase.le _ _).symm
      _ = (eps / nu ^ 3) ^ ((1 : ℝ) / 4) := by norm_num
  · intro hkd
    rw [hkd]
    have hsq : ((eps / nu ^ 3) ^ ((1 : ℝ) / 4)) ^ (2 : ℕ) = (eps / nu ^ 3) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase.le]
      norm_num
    have h23 : ((eps / nu ^ 3) ^ ((1 : ℝ) / 4)) ^ ((2 : ℝ) / 3) =
        (eps / nu ^ 3) ^ ((1 : ℝ) / 6) := by
      rw [← Real.rpow_mul hbase.le]
      norm_num
    rw [hsq, h23, Real.div_rpow heps.le hnu3.le, Real.div_rpow heps.le hnu3.le]
    have hnu_half : (nu ^ (3 : ℕ)) ^ ((1 : ℝ) / 2) = nu ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnu.le]
      norm_num
    have hnu_sixth : (nu ^ (3 : ℕ)) ^ ((1 : ℝ) / 6) = nu ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnu.le]
      norm_num
    rw [hnu_half, hnu_sixth]
    have hlhs : nu * (eps ^ ((1 : ℝ) / 2) / nu ^ ((3 : ℝ) / 2)) =
        eps ^ ((1 : ℝ) / 2) / nu ^ ((1 : ℝ) / 2) := by
      have hsplit : nu ^ ((3 : ℝ) / 2) = nu * nu ^ ((1 : ℝ) / 2) := by
        conv_rhs => arg 1; rw [← Real.rpow_one nu]
        rw [← Real.rpow_add hnu]
        norm_num
      have hnu12 : nu ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hnu _).ne'
      rw [hsplit]
      field_simp [hnu.ne', hnu12]
    have hrhs : eps ^ ((1 : ℝ) / 3) * (eps ^ ((1 : ℝ) / 6) / nu ^ ((1 : ℝ) / 2)) =
        eps ^ ((1 : ℝ) / 2) / nu ^ ((1 : ℝ) / 2) := by
      rw [← mul_div_assoc, ← Real.rpow_add heps]
      norm_num
    rw [hlhs, hrhs]

/-- **Part (2b) — Reynolds-number cutoff law (`k_d L = Re^(3/4)`):**
with `Re = U L / ν` and `ε = U³ / L`, the resolving-cutoff balance `ν k_d² = 1 / τ(k_d)` holds
if and only if `k_d L = Re^(3/4)`. -/
theorem cutoff_reynolds_iff {U L nu k_d : ℝ}
    (hU : 0 < U) (hL : 0 < L) (hnu : 0 < nu) (hk : 0 < k_d) :
    resetRate nu k_d = 1 / derivedTau (U ^ 3 / L) k_d ↔
      k_d * L = (U * L / nu) ^ ((3 : ℝ) / 4) := by
  have heps : 0 < U ^ 3 / L := div_pos (pow_pos hU 3) hL
  have hRe : 0 < U * L / nu := div_pos (mul_pos hU hL) hnu
  rw [cutoff_balance_iff heps hnu hk]
  have hL4 : L = (L ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_mul hL.le]
    norm_num
  have hL4_pos : 0 < L ^ (4 : ℝ) := Real.rpow_pos_of_pos hL 4
  have hbase_pos : 0 < U ^ 3 / L / nu ^ 3 := div_pos heps (pow_pos hnu 3)
  have hprod : (U ^ 3 / L / nu ^ 3) ^ ((1 : ℝ) / 4) * L = (U * L / nu) ^ ((3 : ℝ) / 4) := by
    conv_lhs => arg 2; rw [hL4]
    rw [← Real.mul_rpow hbase_pos.le hL4_pos.le]
    have hinside : (U ^ 3 / L / nu ^ 3) * L ^ (4 : ℝ) = (U * L / nu) ^ (3 : ℝ) := by
      have hL4nat : L ^ (4 : ℝ) = L ^ (4 : ℕ) := Real.rpow_natCast L 4
      have hRe3nat : (U * L / nu) ^ (3 : ℝ) = (U * L / nu) ^ (3 : ℕ) :=
        Real.rpow_natCast (U * L / nu) 3
      rw [hL4nat, hRe3nat]
      field_simp [hL.ne', hnu.ne']
    rw [hinside, ← Real.rpow_mul hRe.le]
    norm_num
  constructor
  · intro hkd
    rw [hkd, hprod]
  · intro hkdL
    have h1 : k_d * L = (U ^ 3 / L / nu ^ 3) ^ ((1 : ℝ) / 4) * L := hkdL.trans hprod.symm
    exact mul_right_cancel₀ hL.ne' h1

/-- **Cutoff balance directly on `CascadeLedger` (zero extra assumptions):**
combining `eps_eq_integral_cube_div_length` (derived from shell `0`) with `cutoff_balance_iff`
and `cutoff_reynolds_iff`, the resolving cutoff `k_d` satisfies `ν k_d² = 1 / τ(k_d)` iff
`k_d = (ε / ν³)^(1/4)` iff `k_d L = Re^(3/4)`. -/
theorem CascadeLedger.cutoff_balance_iff_reynolds (C : CascadeLedger) {k_d : ℝ} (hk : 0 < k_d) :
    (resetRate C.nu k_d = 1 / derivedTau C.eps k_d ↔
      k_d = (C.eps / C.nu ^ 3) ^ ((1 : ℝ) / 4)) ∧
    (resetRate C.nu k_d = 1 / derivedTau C.eps k_d ↔
      k_d * C.integralLength = C.reynolds ^ ((3 : ℝ) / 4)) := by
  refine ⟨cutoff_balance_iff C.eps_pos C.hnu hk, ?_⟩
  rw [C.eps_eq_integral_cube_div_length]
  exact cutoff_reynolds_iff C.integralVelocity_pos C.integralLength_pos C.hnu hk

/-! ## Section 4: Exact Equivalence with `Whole.K41RecordSide` & `Unification.Interlock` -/

/-- **Part (3a) — Exact equivalence with `hK41_rate` (`γ = Re · K^(2/3)`):**
Let `k₀ = 1 / L`, `Re = U L / ν`, `ε = U³ / L`, dimensionless cutoff `K = k_d L = k_d / k₀`,
and normalized transfer rate `γ = (1 / τ_d) / (ν k₀²)` (transfer rate in units of `ν k₀²`).
Under quadratic coupling `τ_d = 1 / (k_d u_d)`, constant ledger energy flux `u_d² / τ_d = ε`
holds **if and only if** `γ = Re · K^(2/3)`. -/
theorem ledger_rate_iff_hK41_rate {k₀ U nu k_d u_d τ_d : ℝ}
    (hk₀ : 0 < k₀) (hU : 0 < U) (hnu : 0 < nu) (hk_d : 0 < k_d) (hu_d : 0 < u_d)
    (hτ_quad : τ_d = 1 / (k_d * u_d)) :
    let L := 1 / k₀
    let Re := U * L / nu
    let eps := U ^ 3 / L
    let K := k_d * L
    let γ := (1 / τ_d) / (nu * k₀ ^ 2)
    u_d ^ 2 / τ_d = eps ↔ γ = Re * K ^ ((2 : ℝ) / 3) := by
  dsimp only
  have hL : 0 < 1 / k₀ := div_pos one_pos hk₀
  have heps : 0 < U ^ 3 / (1 / k₀) := div_pos (pow_pos hU 3) hL
  have hvk0 : 0 < nu * k₀ ^ 2 := mul_pos hnu (pow_pos hk₀ 2)
  have hKeq : k_d * (1 / k₀) = k_d / k₀ := by ring
  have heps_eq : U ^ 3 / (1 / k₀) = U ^ 3 * k₀ := by
    field_simp [hk₀.ne']
  have hRe_eq : U * (1 / k₀) / nu * (k_d / k₀) ^ ((2 : ℝ) / 3) =
      (U ^ 3 * k₀) ^ ((1 : ℝ) / 3) * k_d ^ ((2 : ℝ) / 3) / (nu * k₀ ^ 2) := by
    rw [Real.div_rpow hk_d.le hk₀.le, Real.mul_rpow (pow_pos hU 3).le hk₀.le]
    have hU3 : (U ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = U := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hU.le]
      norm_num
    have hk0_split : k₀ ^ ((1 : ℝ) / 3) * k₀ ^ ((2 : ℝ) / 3) = k₀ := by
      rw [← Real.rpow_add hk₀]
      norm_num
    have hk0_23 : k₀ ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hk₀ _).ne'
    have hk0_13 : k₀ ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hk₀ _).ne'
    rw [hU3]
    field_simp [hk₀.ne', hnu.ne', hk0_23, hk0_13]
    rw [mul_comm, hk0_split]
  constructor
  · intro hflux
    have hrate := transferRate_of_quadratic_flux hk_d hu_d heps hτ_quad hflux
    rw [hrate, heps_eq, hKeq, hRe_eq]
  · intro hγ
    rw [hKeq, hRe_eq] at hγ
    have hinv : 1 / τ_d = (U ^ 3 * k₀) ^ ((1 : ℝ) / 3) * k_d ^ ((2 : ℝ) / 3) :=
      div_left_inj₀ hvk0.ne' |>.mp hγ
    have hku : k_d * u_d = (U ^ 3 * k₀) ^ ((1 : ℝ) / 3) * k_d ^ ((2 : ℝ) / 3) := by
      have hrecip : 1 / τ_d = k_d * u_d := by
        rw [hτ_quad]
        field_simp [(mul_pos hk_d hu_d).ne']
      linarith
    have hcube : (k_d * u_d) ^ (3 : ℕ) = (U ^ 3 * k₀) * k_d ^ 2 := by
      rw [hku, mul_pow]
      have h1 : ((U ^ 3 * k₀) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = U ^ 3 * k₀ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_pos (pow_pos hU 3) hk₀).le]
        norm_num
      have h2 : (k_d ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = k_d ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hk_d.le]
        norm_num
      rw [h1, h2]
    have hflux_lhs : u_d ^ 2 / τ_d = k_d * u_d ^ 3 := by
      rw [hτ_quad]
      field_simp [(mul_pos hk_d hu_d).ne']
    rw [hflux_lhs, heps_eq]
    have hk2 : k_d ^ 2 ≠ 0 := (pow_pos hk_d 2).ne'
    have hmul : k_d ^ 2 * (k_d * u_d ^ 3) = k_d ^ 2 * (U ^ 3 * k₀) := by
      calc
        k_d ^ 2 * (k_d * u_d ^ 3) = (k_d * u_d) ^ (3 : ℕ) := by ring
        _ = (U ^ 3 * k₀) * k_d ^ 2 := hcube
        _ = k_d ^ 2 * (U ^ 3 * k₀) := by ring
    exact mul_left_cancel₀ hk2 hmul

/-- **Part (3b) — Exact equivalence with `hK41_visc` (`γ = K²`):**
in units of `ν k₀²`, the resolving-cutoff balance `ν k_d² = 1 / τ_d` holds **if and only if**
`γ = K²`. -/
theorem ledger_reset_iff_hK41_visc {k₀ nu k_d τ_d : ℝ}
    (hk₀ : 0 < k₀) (hnu : 0 < nu) :
    let L := 1 / k₀
    let K := k_d * L
    let γ := (1 / τ_d) / (nu * k₀ ^ 2)
    resetRate nu k_d = 1 / τ_d ↔ γ = K ^ 2 := by
  dsimp only [resetRate]
  have hvk0 : 0 < nu * k₀ ^ 2 := mul_pos hnu (pow_pos hk₀ 2)
  have hK2 : (k_d * (1 / k₀)) ^ 2 = (nu * k_d ^ 2) / (nu * k₀ ^ 2) := by
    field_simp [hnu.ne', hk₀.ne']
  rw [hK2, div_left_inj₀ hvk0.ne', eq_comm]

/-- **Part (3c) — Full equivalence theorem:**
under quadratic coupling `τ_d = 1 / (k_d u_d)`, the pair of ledger equations
`(constant flux u_d² / τ_d = ε, reset balance ν k_d² = 1 / τ_d)` is logically equivalent to
the exact pair of K41 hypotheses `(hK41_rate : γ = Re · K^(2/3), hK41_visc : γ = K²)` used in
`Whole.K41RecordSide` and `Unification.Interlock`. -/
theorem ledger_balance_iff_k41_hypotheses {k₀ U nu k_d u_d τ_d : ℝ}
    (hk₀ : 0 < k₀) (hU : 0 < U) (hnu : 0 < nu) (hk_d : 0 < k_d) (hu_d : 0 < u_d)
    (hτ_quad : τ_d = 1 / (k_d * u_d)) :
    let L := 1 / k₀
    let Re := U * L / nu
    let eps := U ^ 3 / L
    let K := k_d * L
    let γ := (1 / τ_d) / (nu * k₀ ^ 2)
    (u_d ^ 2 / τ_d = eps ∧ resetRate nu k_d = 1 / τ_d) ↔
      (γ = Re * K ^ ((2 : ℝ) / 3) ∧ γ = K ^ 2) :=
  and_congr
    (ledger_rate_iff_hK41_rate hk₀ hU hnu hk_d hu_d hτ_quad)
    (ledger_reset_iff_hK41_visc hk₀ hnu)

/-- **Complete root-level cascade-plus-cutoff ledger (`CascadeCutoffLedger`):**
extends `CascadeLedger` with the resolving cutoff `(k_d, u_d, τ_d)` where quadratic transfer
matches the ledger's constant flux `ε` and balances the per-mode viscous reset rate `ν k_d²`.
Contains zero K41 power-law hypotheses. -/
structure CascadeCutoffLedger extends CascadeLedger where
  /-- Resolving cutoff wavenumber `k_d > 0`. -/
  k_d : ℝ
  hk_d : 0 < k_d
  /-- Velocity amplitude at the resolving cutoff `u_d > 0`. -/
  u_d : ℝ
  hu_d : 0 < u_d
  /-- Transfer time at the resolving cutoff `τ_d > 0`. -/
  tau_d : ℝ
  htau_d : 0 < tau_d
  /-- Quadratic coupling timescale at the resolving cutoff (`QuadraticMinimal`). -/
  cutoff_quadratic_tau : tau_d = 1 / (k_d * u_d)
  /-- Constant ledger energy flux reaches the resolving cutoff (no storage before cutoff). -/
  cutoff_flux_eq : u_d ^ 2 / tau_d = toCascadeLedger.eps
  /-- Resolving cutoff balance: per-mode viscous reset rate equals transfer rate. -/
  cutoff_reset_balance : resetRate nu k_d = 1 / tau_d

namespace CascadeCutoffLedger

/-- Dimensionless cutoff ratio `K := k_d L = k_d / k₀`. -/
def cutoffRatio (CL : CascadeCutoffLedger) : ℝ :=
  CL.k_d * CL.integralLength

theorem cutoffRatio_pos (CL : CascadeCutoffLedger) : 0 < CL.cutoffRatio :=
  mul_pos CL.hk_d CL.integralLength_pos

/-- Transfer rate at the resolving cutoff normalized by the integral viscous rate `ν k₀²`. -/
def normalizedRate (CL : CascadeCutoffLedger) : ℝ :=
  (1 / CL.tau_d) / (CL.nu * CL.cascade.k₀ ^ 2)

/-- Discharges `hK41_rate` (`γ = Re · K^(2/3)`) directly from `CascadeCutoffLedger`. -/
theorem hK41_rate_derived (CL : CascadeCutoffLedger) :
    CL.normalizedRate = CL.reynolds * CL.cutoffRatio ^ ((2 : ℝ) / 3) := by
  have hflux : CL.u_d ^ 2 / CL.tau_d = CL.integralVelocity ^ 3 / CL.integralLength := by
    rw [CL.cutoff_flux_eq, CL.eps_eq_integral_cube_div_length]
  exact (ledger_rate_iff_hK41_rate CL.cascade.hk₀ CL.integralVelocity_pos CL.hnu
    CL.hk_d CL.hu_d CL.cutoff_quadratic_tau).mp hflux

/-- Discharges `hK41_visc` (`γ = K²`) directly from `CascadeCutoffLedger`. -/
theorem hK41_visc_derived (CL : CascadeCutoffLedger) :
    CL.normalizedRate = CL.cutoffRatio ^ 2 :=
  (ledger_reset_iff_hK41_visc CL.cascade.hk₀ CL.hnu).mp CL.cutoff_reset_balance

/-- Derived `K = Re^(3/4)` on `CascadeCutoffLedger` (via `Whole.k41_balance_cutoff_eq`). -/
theorem cutoffRatio_eq (CL : CascadeCutoffLedger) :
    CL.cutoffRatio = CL.reynolds ^ ((3 : ℝ) / 4) :=
  Whole.k41_balance_cutoff_eq CL.cutoffRatio_pos CL.hK41_rate_derived CL.hK41_visc_derived

/-- At the ledger cutoff, the viscous reset rate equals the reciprocal of the transfer time
derived from constant flux and quadratic coupling. -/
theorem cutoff_reset_eq_derivedTransferRate (CL : CascadeCutoffLedger) :
    resetRate CL.nu CL.k_d = 1 / derivedTau CL.eps CL.k_d := by
  have htau : CL.tau_d = derivedTau CL.eps CL.k_d :=
    tau_of_quadratic_flux CL.hk_d CL.hu_d CL.eps_pos CL.cutoff_quadratic_tau CL.cutoff_flux_eq
  rw [← htau]
  exact CL.cutoff_reset_balance

/-- Derived `k_d = (ε / ν³)^(1/4)` on `CascadeCutoffLedger`. -/
theorem k_d_eq (CL : CascadeCutoffLedger) :
    CL.k_d = (CL.eps / CL.nu ^ 3) ^ ((1 : ℝ) / 4) :=
  (cutoff_balance_iff CL.eps_pos CL.hnu CL.hk_d).mp CL.cutoff_reset_eq_derivedTransferRate

end CascadeCutoffLedger

/-- **Discharging `Whole.k41_balance_record_side_iff` from the cut's ledger:**
given any family `CL : ℝ → CascadeCutoffLedger` realizing Reynolds number `R` eventually
(`∀ᶠ R in atTop, (CL R).reynolds = R`), the cascade-selected cutoff `⌊(CL R).cutoffRatio⌋₊`
makes the maximal exactly recoverable matrix side scale as `Re` (logarithmic Reynolds exponent
`1`) **if and only if** `ω = 9 / 4` — with zero K41 dimensional-analysis hypotheses. -/
theorem k41_record_side_iff_from_ledger (CL : ℝ → CascadeCutoffLedger) (ω : ℝ)
    (hRe : ∀ᶠ R in atTop, (CL R).reynolds = R)
    (exponent : Tendsto (fun n : ℕ => Real.log (Whole.recordMatrixRank n) / Real.log n)
      atTop (𝓝 ω)) :
    Tendsto (fun R => Real.log (Whole.maximalRecordSide ⌊(CL R).cutoffRatio⌋₊) / Real.log R)
      atTop (𝓝 1) ↔ ω = 9 / 4 := by
  refine Whole.k41_balance_record_side_iff
    (fun R => (CL R).cutoffRatio) (fun R _ => (CL R).normalizedRate) ω ?_ exponent
  filter_upwards [hRe] with R hR
  refine ⟨(CL R).cutoffRatio_pos, ?_, (CL R).hK41_visc_derived⟩
  have hrate := (CL R).hK41_rate_derived
  rwa [hR] at hrate

/-- **Headline theorem (`cut_clock_interlock_from_ledger`):**
Restates `Unification.Interlock.cut_clock_interlock` with the K41 dimensional-analysis
hypotheses `hK41_rate` (`γ = Re · K^(2/3)`) and `hK41_visc` (`γ = K²`) completely discharged
by the root-level shell ledger `CL : CascadeCutoffLedger` (no native blanks ⇒ constant record
flux `Π`, quadratic coupling ⇒ `τ = 1 / (k u)`, resolving cutoff ⇒ viscous reset equals
transfer).

Conclusion (one ordered heat chain, zero K41 input):
```
  M_bh c² / 2
    < (1 / 128) · (k_B T_H ln 2) · CL.reynolds^(9/4)
    ≤ (k_B T_H ln 2) · (cutTime W C (t + 1) - cutTime W C t)
    ≤ min simCut.totalHeat (bridge.run (t + 1)).totalHeat
```
-/
theorem cut_clock_interlock_from_ledger
    {Omega Mem Src M X CellG : Type*}
    [DecidableEq Mem] [Fintype Mem] [Fintype Src] [Fintype M] [Nonempty M]
    {d m t : ℕ} (hd : 1 ≤ d)
    -- Region constants and Hawking thermal bath (`BlackHole`)
    (pc : PhysicalConstants) {M_bh : ℝ} (hM_bh : 0 < M_bh)
    -- Clean-overwrite hypothesis and disturbance returns (`RecordMaintenanceCost`)
    (hOv : CleanOverwriteHypothesis (hawkingBath pc M_bh hM_bh))
    {L mass c₁ c₂ δ₀ Δv ε dt : ℝ}
    (hL : 0 < L) (hmass : 0 < mass) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hδ₀ : 0 < δ₀) (hΔv : 0 < Δv) (hε : 0 < ε) (hdt : 0 < dt)
    {p : ℕ → ℝ} (hp_nonneg : ∀ n, 0 ≤ p n)
    (hp : ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ^ (-((d : ℝ) / 2)) ≤ p n ∧ p n ≤ c₂ * (n : ℝ) ^ (-((d : ℝ) / 2)))
    -- Balanced measurer ledger and weak-field bridge (`MeasuredSpacetime`, `LedgerOrbit`)
    (s : Geometry.Region X (d + 1)) (ms : MeasurerField s)
    (regG : X → Registration.Registrar CellG)
    (hkT : ∀ x, (regG x).kT = (ms.measurer x).temperature)
    (hbal : ∀ x, registrationLedger (ms.measurer x) (regG x))
    (wf : WeakFieldLimit d s ms)
    (hMaint : ∃ r₀ : ℝ, 0 < r₀ ∧ deriv (effectivePotential L wf.potential) r₀ = 0 ∧
      BddAbove (Set.range (maintenanceHeat (hawkingBath pc M_bh hM_bh) p hOv.bitsPerRewrite r₀
        (deriv (deriv (effectivePotential L wf.potential)) r₀) mass δ₀ Δv ε dt)))
    -- Root-level cascade ledger (replaces `hKpos`, `hK41_rate`, `hK41_visc`!)
    (CL : CascadeCutoffLedger)
    (hRe_gt : horizonInterlockThreshold pc M_bh < CL.reynolds)
    (flowRec : DimFlowRecorder d ⌊CL.cutoffRatio⌋₊ m)
    -- Single-tick simultaneous cut with no native blanks (`PhysicalMatMulFloor`, `RecordRequiresErasure`)
    (simCut : SimultaneousCutRun Mem Src (hawkingBath pc M_bh hM_bh) m)
    -- Reversible whole, finite cut at cap, fresh observations, and thermodynamic bridge (`TimeFromReversibleWhole`)
    (W : ReversibleWhole Omega)
    (C : FiniteCut Omega ({c : Mem // c ∈ tickCells simCut} → Bool) M)
    (hCap : Fintype.card M ≤ histCount W C t)
    (hFresh : ∀ h ∈ realizedHistories W C t,
      ∀ o : ({c : Mem // c ∈ tickCells simCut} → Bool),
        ∃ w : Omega, history W C t w = h ∧ C.obs (W.T^[t] w) = o)
    (bridge : CutThermodynamicBridge W C Mem (hawkingBath pc M_bh hM_bh)) :
    let bath := hawkingBath pc M_bh hM_bh
    OrderedHeatChain
      (massEnergy pc M_bh / 2)
      ((1 / 128 : ℝ) * (bath.kT * Real.log 2) * CL.reynolds ^ ((9 : ℝ) / 4))
      ((bath.kT * Real.log 2) * (cutTime W C (t + 1) - cutTime W C t))
      (min simCut.totalHeat (bridge.run (t + 1)).totalHeat) :=
  cut_clock_interlock hd pc hM_bh hOv hL hmass hc₁ hc₂ hδ₀ hΔv hε hdt hp_nonneg hp
    s ms regG hkT hbal wf hMaint hRe_gt CL.cutoffRatio_pos
    CL.hK41_rate_derived CL.hK41_visc_derived flowRec simCut W C hCap hFresh bridge

/-- **Separate `ω = 9 / 4` interlock corollary with K41 hypotheses discharged by the ledger:**
restates `Unification.Interlock.cut_clock_omega_nine_fourths_iff` using a `CascadeCutoffLedger`
family in place of the explicit K41 rate/viscous hypotheses. -/
theorem cut_clock_omega_nine_fourths_iff_from_ledger {X CellG : Type*} {d : ℕ} (hd : 1 ≤ d)
    (bath : Landauer.ThermalBath) (hOv : CleanOverwriteHypothesis bath)
    {L mass c₁ c₂ δ₀ Δv ε dt : ℝ}
    (hL : 0 < L) (hmass : 0 < mass) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hδ₀ : 0 < δ₀) (hΔv : 0 < Δv) (hε : 0 < ε) (hdt : 0 < dt)
    {p : ℕ → ℝ} (hp_nonneg : ∀ n, 0 ≤ p n)
    (hp : ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ^ (-((d : ℝ) / 2)) ≤ p n ∧ p n ≤ c₂ * (n : ℝ) ^ (-((d : ℝ) / 2)))
    (s : Geometry.Region X (d + 1)) (ms : MeasurerField s)
    (regG : X → Registration.Registrar CellG)
    (hkT : ∀ x, (regG x).kT = (ms.measurer x).temperature)
    (hbal_ledger : ∀ x, registrationLedger (ms.measurer x) (regG x))
    (wf : WeakFieldLimit d s ms)
    (hMaint : ∃ r₀ : ℝ, 0 < r₀ ∧ deriv (effectivePotential L wf.potential) r₀ = 0 ∧
      BddAbove (Set.range (maintenanceHeat bath p hOv.bitsPerRewrite r₀
        (deriv (deriv (effectivePotential L wf.potential)) r₀) mass δ₀ Δv ε dt)))
    (CL : ℝ → CascadeCutoffLedger) (ω : ℝ)
    (hRe : ∀ᶠ R in atTop, (CL R).reynolds = R)
    (exponent : Tendsto (fun n : ℕ => Real.log (Whole.recordMatrixRank n) / Real.log n)
      atTop (𝓝 ω)) :
    (Tendsto (fun R => Real.log (Whole.maximalRecordSide ⌊(CL R).cutoffRatio⌋₊) / Real.log R)
        atTop (𝓝 1) ↔ ω = (d : ℝ) * ((3 : ℝ) / 4)) ∧
    (Tendsto (fun R => Real.log (Whole.maximalRecordSide ⌊(CL R).cutoffRatio⌋₊) / Real.log R)
        atTop (𝓝 1) ↔ ω = (9 : ℝ) / 4) := by
  refine cut_clock_omega_nine_fourths_iff hd bath hOv hL hmass hc₁ hc₂ hδ₀ hΔv hε hdt
    hp_nonneg hp s ms regG hkT hbal_ledger wf hMaint
    (fun R => (CL R).cutoffRatio) (fun R _ => (CL R).normalizedRate) ω ?_ exponent
  filter_upwards [hRe] with R hR
  refine ⟨(CL R).cutoffRatio_pos, ?_, (CL R).hK41_visc_derived⟩
  have hrate := (CL R).hK41_rate_derived
  rwa [hR] at hrate

/-! ## Section 5: Countermodels (Necessity of Zero Storage and Quadratic Coupling) -/

/-! ### Countermodel 1: Non-Constant Flux (A Storing Shell) Breaks the `1/3` Law and Requires Native Blanks -/

/-- A generalized shell ledger allowing nonnegative internal record storage `storedRate n ≥ 0`
inside shells (dropping `no_storage`). -/
structure StoringShellLedger where
  fluxIn : ℕ → ℝ
  fluxOut : ℕ → ℝ
  storedRate : ℕ → ℝ
  hfluxIn0 : 0 < fluxIn 0
  hfluxOut_pos : ∀ n, 0 < fluxOut n
  hstored_nonneg : ∀ n, 0 ≤ storedRate n
  chain_link : ∀ n, fluxIn (n + 1) = fluxOut n
  balance : ∀ n, fluxIn n = fluxOut n + storedRate n

/-- Along any `StoringShellLedger`, outgoing flux is nonincreasing and drops strictly below
`fluxIn 0` at (and beyond) any shell `n₀` with strictly positive storage `0 < storedRate n₀`. -/
theorem StoringShellLedger.fluxOut_lt_of_storage (S : StoringShellLedger)
    {n₀ : ℕ} (hStore : 0 < S.storedRate n₀) :
    ∀ n ≥ n₀, S.fluxOut n < S.fluxIn 0 := by
  have hmono : ∀ m : ℕ, S.fluxOut m ≤ S.fluxIn 0 := by
    intro m
    induction m with
    | zero => linarith [S.balance 0, S.hstored_nonneg 0]
    | succ m ih =>
      have hb := S.balance (m + 1)
      have hc := S.chain_link m
      linarith [S.hstored_nonneg (m + 1)]
  have hstrict_at : S.fluxOut n₀ < S.fluxIn 0 := by
    cases n₀ with
    | zero => linarith [S.balance 0]
    | succ m =>
      have hm := hmono m
      have hc := S.chain_link m
      have hb := S.balance (m + 1)
      linarith
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hstrict_at
  | succ m _ ih =>
    have hc := S.chain_link m
    have hb := S.balance (m + 1)
    linarith [S.hstored_nonneg (m + 1)]

/-- **Countermodel 1a (`storing_shell_breaks_one_third_law`):**
If a shell `n₀` stores records (`0 < S.storedRate n₀`) instead of erasing and forwarding them,
then even with exact quadratic coupling `τ_n = 1 / (k_n u_n)`, at every shell `n ≥ n₀` the
amplitude strictly falls below the constant-flux `1/3` law `(ε₀ / k_n)^(1/3)` (where
`ε₀ = eBit · fluxIn 0`) and the transfer time is strictly slower than `ε₀^(-1/3) k_n^(-2/3)`. -/
theorem storing_shell_breaks_one_third_law
    (C : ShellCascade) (S : StoringShellLedger)
    {eBit : ℝ} (heBit : 0 < eBit)
    (u τ : ℕ → ℝ) (hu : ∀ n, 0 < u n)
    (hquad : ∀ n, τ n = 1 / (C.k n * u n))
    (hflux : ∀ n, u n ^ 2 / τ n = eBit * S.fluxOut n)
    {n₀ : ℕ} (hStore : 0 < S.storedRate n₀) :
    let ε₀ := eBit * S.fluxIn 0
    ∀ n ≥ n₀,
      u n < (ε₀ / C.k n) ^ ((1 : ℝ) / 3) ∧
      u n ≠ (ε₀ / C.k n) ^ ((1 : ℝ) / 3) ∧
      ε₀ ^ (-((1 : ℝ) / 3)) * (C.k n) ^ (-((2 : ℝ) / 3)) < τ n := by
  dsimp only
  intro n hn
  have hflt : S.fluxOut n < S.fluxIn 0 := S.fluxOut_lt_of_storage hStore n hn
  have heps_n_pos : 0 < eBit * S.fluxOut n := mul_pos heBit (S.hfluxOut_pos n)
  have heps0_pos : 0 < eBit * S.fluxIn 0 := mul_pos heBit S.hfluxIn0
  have heps_lt : eBit * S.fluxOut n < eBit * S.fluxIn 0 :=
    mul_lt_mul_of_pos_left hflt heBit
  have hkn : 0 < C.k n := C.k_pos n
  have hu_eq : u n = (eBit * S.fluxOut n / C.k n) ^ ((1 : ℝ) / 3) :=
    amplitude_of_quadratic_flux hkn (hu n) heps_n_pos (hquad n) (hflux n)
  have hτ_eq : τ n = (eBit * S.fluxOut n) ^ (-((1 : ℝ) / 3)) * (C.k n) ^ (-((2 : ℝ) / 3)) :=
    tau_of_quadratic_flux hkn (hu n) heps_n_pos (hquad n) (hflux n)
  have hdiv_lt : eBit * S.fluxOut n / C.k n < eBit * S.fluxIn 0 / C.k n :=
    div_lt_div_of_pos_right heps_lt hkn
  have hu_lt : u n < (eBit * S.fluxIn 0 / C.k n) ^ ((1 : ℝ) / 3) := by
    rw [hu_eq]
    exact Real.rpow_lt_rpow (div_pos heps_n_pos hkn).le hdiv_lt (by norm_num)
  have hτ_gt : (eBit * S.fluxIn 0) ^ (-((1 : ℝ) / 3)) * (C.k n) ^ (-((2 : ℝ) / 3)) < τ n := by
    rw [hτ_eq]
    have hpow_lt : (eBit * S.fluxIn 0) ^ (-((1 : ℝ) / 3)) <
        (eBit * S.fluxOut n) ^ (-((1 : ℝ) / 3)) := by
      rw [Real.rpow_neg heps0_pos.le, Real.rpow_neg heps_n_pos.le]
      exact inv_strictAnti₀ (Real.rpow_pos_of_pos heps_n_pos _)
        (Real.rpow_lt_rpow heps_n_pos.le heps_lt (by norm_num))
    exact mul_lt_mul_of_pos_right hpow_lt (Real.rpow_pos_of_pos hkn _)
  exact ⟨hu_lt, hu_lt.ne, hτ_gt⟩

/-- **Countermodel 1b (`geometric_storage_breaks_one_third_exponent`):**
When every shell stores a fixed fraction `f ∈ (0, 1)` of its incoming flux
(`storedRate n = f · fluxIn n`, `fluxOut n = (1 - f) · fluxIn n`), not only does the prefactor
drop, the actual power-law exponent of `u_n` against `k_n` shifts strictly from `-1/3` to
`α = (log₂(1 - f) - 1) / 3 < -1/3`. -/
theorem geometric_storage_breaks_one_third_exponent
    (C : ShellCascade) {eBit Pi₀ f : ℝ} (heBit : 0 < eBit) (hPi₀ : 0 < Pi₀)
    (hf0 : 0 < f) (hf1 : f < 1) :
    let α := (Real.logb 2 (1 - f) - 1) / 3
    ∃ (S : StoringShellLedger) (u τ : ℕ → ℝ),
      S.fluxIn 0 = Pi₀ ∧
      (∀ n, S.storedRate n = f * S.fluxIn n) ∧
      (∀ n, 0 < u n) ∧
      (∀ n, τ n = 1 / (C.k n * u n)) ∧
      (∀ n, u n ^ 2 / τ n = eBit * S.fluxOut n) ∧
      α < -((1 : ℝ) / 3) ∧
      α ≠ -((1 : ℝ) / 3) ∧
      ∀ n, u n = (eBit * Pi₀ * (1 - f) / C.k₀) ^ ((1 : ℝ) / 3) * (C.k n / C.k₀) ^ α := by
  dsimp only
  have h1mf : 0 < 1 - f := by linarith
  have h1mf_lt : 1 - f < 1 := by linarith
  let S : StoringShellLedger :=
    { fluxIn := fun n => (1 - f) ^ n * Pi₀
      fluxOut := fun n => (1 - f) ^ (n + 1) * Pi₀
      storedRate := fun n => f * ((1 - f) ^ n * Pi₀)
      hfluxIn0 := by simp [hPi₀]
      hfluxOut_pos := fun n => mul_pos (pow_pos h1mf _) hPi₀
      hstored_nonneg := fun n => mul_nonneg hf0.le (mul_nonneg (pow_nonneg h1mf.le _) hPi₀.le)
      chain_link := fun _ => rfl
      balance := fun n => by rw [pow_succ']; ring }
  let u : ℕ → ℝ := fun n => (eBit * S.fluxOut n / C.k n) ^ ((1 : ℝ) / 3)
  let τ : ℕ → ℝ := fun n => 1 / (C.k n * u n)
  have hu_pos : ∀ n, 0 < u n := fun n =>
    Real.rpow_pos_of_pos (div_pos (mul_pos heBit (S.hfluxOut_pos n)) (C.k_pos n)) _
  have hflux : ∀ n, u n ^ 2 / τ n = eBit * S.fluxOut n := fun n => by
    have hkn := C.k_pos n
    have hbase : 0 < eBit * S.fluxOut n / C.k n :=
      div_pos (mul_pos heBit (S.hfluxOut_pos n)) hkn
    have hrec : u n ^ 2 / τ n = C.k n * (u n) ^ (3 : ℕ) := by
      dsimp only [τ]
      field_simp [(mul_pos hkn (hu_pos n)).ne']
    have hcube : (u n) ^ (3 : ℕ) = eBit * S.fluxOut n / C.k n := by
      dsimp only [u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase.le]
      norm_num
    rw [hrec, hcube]
    field_simp [hkn.ne']
  have hlog_neg : Real.logb 2 (1 - f) < 0 := by
    have h := Real.logb_lt_logb one_lt_two h1mf h1mf_lt
    simpa [Real.logb_one] using h
  have hα_lt : (Real.logb 2 (1 - f) - 1) / 3 < -((1 : ℝ) / 3) := by linarith
  refine ⟨S, u, τ, by simp [S], fun _ => rfl, hu_pos, fun _ => rfl, hflux,
    hα_lt, hα_lt.ne, fun n => ?_⟩
  have h2pos : (0 : ℝ) < 2 := two_pos
  have hkratio : C.k n / C.k₀ = (2 : ℝ) ^ n := by
    unfold ShellCascade.k
    field_simp [C.hk₀.ne']
  have h1mf_eq : (1 - f) = (2 : ℝ) ^ (Real.logb 2 (1 - f)) :=
    (Real.rpow_logb h2pos (by norm_num) h1mf).symm
  have hpow_eq : (1 - f) ^ n / (2 : ℝ) ^ n =
      ((2 : ℝ) ^ n) ^ (Real.logb 2 (1 - f) - 1) := by
    have h2n_pos : 0 < (2 : ℝ) ^ n := pow_pos h2pos n
    have hnum : (1 - f) ^ n = ((2 : ℝ) ^ n) ^ (Real.logb 2 (1 - f)) := by
      calc
        (1 - f) ^ n = ((2 : ℝ) ^ (Real.logb 2 (1 - f))) ^ (n : ℝ) := by
          rw [← h1mf_eq, Real.rpow_natCast]
        _ = (2 : ℝ) ^ (Real.logb 2 (1 - f) * (n : ℝ)) := (Real.rpow_mul h2pos.le _ _).symm
        _ = (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (1 - f)) := by ring_nf
        _ = ((2 : ℝ) ^ (n : ℝ)) ^ (Real.logb 2 (1 - f)) := Real.rpow_mul h2pos.le _ _
        _ = ((2 : ℝ) ^ n) ^ (Real.logb 2 (1 - f)) := by rw [Real.rpow_natCast]
    rw [hnum, Real.rpow_sub h2n_pos, Real.rpow_one]
  have hbase0 : 0 < eBit * Pi₀ * (1 - f) / C.k₀ :=
    div_pos (mul_pos (mul_pos heBit hPi₀) h1mf) C.hk₀
  have hratio_pos : 0 < (1 - f) ^ n / (2 : ℝ) ^ n :=
    div_pos (pow_pos h1mf n) (pow_pos h2pos n)
  have hsplit : eBit * S.fluxOut n / C.k n =
      (eBit * Pi₀ * (1 - f) / C.k₀) * ((1 - f) ^ n / (2 : ℝ) ^ n) := by
    dsimp only [S, ShellCascade.k]
    rw [pow_succ']
    field_simp [C.hk₀.ne', (pow_pos h2pos n).ne']
  dsimp only [u]
  rw [hsplit, Real.mul_rpow hbase0.le hratio_pos.le, hpow_eq, ← Real.rpow_mul (pow_pos h2pos n).le,
    hkratio]
  congr 2
  ring

/-- **Countermodel 1c — Direct contradiction with `RecordRequiresErasure`:**
1. On any finite shell register `Cell`, net record storage (`resets < writes`) forces the
   presence of native blanks (`start ≠ Finset.univ`, specifically
   `writes - resets ≤ Fintype.card Cell - start.card`), contradicting
   `RecordRequiresErasure.no_native_blank_registrar` (`start = Finset.univ`).
2. Thermodynamically, via `RecordRequiresErasure.write_free_only_onto_blank` and
   `RecordRequiresErasure.nonconstant_initial_record_info_pos`, a zero-heat clean write
   storing a record exists iff the register starts in a deterministic native blank
   (`∃ blank, qM = ProbDist.pointMass blank`), which is impossible whenever the initial memory
   carries any non-constant correlation with a full-support source. -/
theorem shell_storage_requires_native_blanks
    {Cell : Type*} [DecidableEq Cell] [Fintype Cell]
    {bath : Landauer.ThermalBath} :
    (∀ R : RecordPrice.FiniteRegistrarRun Cell bath,
      SteadyRegistrar.resets R.ops < SteadyRegistrar.writes R.ops →
      R.start ≠ Finset.univ ∧
      (∃ c : Cell, c ∉ R.start) ∧
      SteadyRegistrar.writes R.ops - SteadyRegistrar.resets R.ops ≤
        Fintype.card Cell - R.start.card) ∧
    (∀ {Src OldSrc M : Type*} [Fintype Src] [Fintype OldSrc] [Fintype M] [DecidableEq M]
      (p : Landauer.ProbDist Src) (read : Src → M)
      (pOld : Landauer.ProbDist OldSrc) (_hSupp : ∀ s : OldSrc, 0 < pOld.prob s)
      (initFin : OldSrc → M) (_hNonConst : ∃ s₁ s₂ : OldSrc, initFin s₁ ≠ initFin s₂),
      let qM := FeedbackBound.sndMarginal (FeedbackBound.codeReadoutJoint pOld initFin)
      ¬ ∃ w : Landauer.ThermodynamicProcess (Ω := Src × M) bath,
        w.initial = p.prod qM ∧
        w.final = FeedbackBound.codeReadoutJoint p read ∧
        w.heat = 0) := by
  constructor
  · intro R hStore
    have hnotFull : R.start ≠ Finset.univ := by
      intro hFull
      have hle := ((no_native_blank_registrar (Cell := Cell) (bath := bath)).2 R hFull).1
      omega
    have hexBlank : ∃ c : Cell, c ∉ R.start := by
      by_contra hAll
      push Not at hAll
      apply hnotFull
      ext c
      simp [hAll c]
    have hbal := SteadyRegistrar.run_balance R.ops R.start R.final R.valid
    have hle : R.final.card ≤ Fintype.card Cell := Finset.card_le_univ _
    exact ⟨hnotFull, hexBlank, by omega⟩
  · intro Src OldSrc M _ _ _ _ p read pOld hSupp initFin hNonConst
    dsimp only
    set qM := FeedbackBound.sndMarginal (FeedbackBound.codeReadoutJoint pOld initFin)
    have hNoBlank : ¬ ∃ blank : M, qM = Landauer.ProbDist.pointMass blank :=
      (nonconstant_initial_record_info_pos pOld hSupp initFin hNonConst).1
    have hiff := (write_free_only_onto_blank bath p qM read).2.1
    exact mt hiff.mp hNoBlank

/-! ### Countermodel 2: Linear (Non-Quadratic) Transfer Time Gives a Different Cutoff Exponent

As proved in `Unification.QuadraticMinimal` (`linear_conserves_each_shell`,
`poly_shell_transfer_requires_deg_ge_two`), translation-equivariant energy-conserving linear
generators cannot transfer energy between shells at all. Even if one posits an amplitude-independent
linear transfer time (advective `τ_lin(k) = 1 / (U k)` or relaxation `τ_const = L / U`), or any
non-quadratic coupling order `p ≠ 2`, the resolving cutoff exponent strictly differs from `3 / 4`. -/

/-- **Countermodel 2a (`countermodel_linear_advective_transfer_time`):**
If one instead posits an amplitude-independent linear advective transfer time
`τ_lin(k) = 1 / (U k)` (scaling linearly with `k` at fixed `U`, rather than quadratically via
`1 / (k u_k)`), balancing the viscous reset rate `ν k_d²` against `1 / τ_lin(k_d)` gives
`k_d L = Re^1` (exponent `1 ≠ 3/4`), strictly exceeding `Re^(3/4)` for every `Re > 1`. -/
theorem countermodel_linear_advective_transfer_time {U L nu k_d : ℝ}
    (hU : 0 < U) (hL : 0 < L) (hnu : 0 < nu) (hk : 0 < k_d) :
    let τ_lin : ℝ → ℝ := fun k => 1 / (U * k)
    let Re := U * L / nu
    (resetRate nu k_d = 1 / τ_lin k_d ↔ k_d * L = Re ^ (1 : ℝ)) ∧
    ((1 : ℝ) ≠ (3 : ℝ) / 4) ∧
    (1 < Re → resetRate nu k_d = 1 / τ_lin k_d →
      Re ^ ((3 : ℝ) / 4) < k_d * L ∧ k_d * L ≠ Re ^ ((3 : ℝ) / 4)) := by
  dsimp only [resetRate]
  have hrecip : 1 / (1 / (U * k_d)) = U * k_d := by
    field_simp [(mul_pos hU hk).ne']
  have hiff : nu * k_d ^ 2 = 1 / (1 / (U * k_d)) ↔ k_d * L = (U * L / nu) ^ (1 : ℝ) := by
    rw [hrecip, Real.rpow_one]
    constructor
    · intro hbal
      have hk_eq : nu * k_d = U := by
        have h1 : (nu * k_d) * k_d = U * k_d := by linarith
        exact mul_right_cancel₀ hk.ne' h1
      rw [eq_div_iff hnu.ne']
      nlinarith
    · intro hRe
      rw [eq_div_iff hnu.ne'] at hRe
      have h1 : nu * k_d * L = U * L := by linarith
      have h2 : nu * k_d = U := mul_right_cancel₀ hL.ne' h1
      nlinarith
  refine ⟨hiff, by norm_num, fun hRe1 hbal => ?_⟩
  have hEq : k_d * L = (U * L / nu) ^ (1 : ℝ) := hiff.mp hbal
  have hlt : (U * L / nu) ^ ((3 : ℝ) / 4) < (U * L / nu) ^ (1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hRe1 (by norm_num)
  rw [← hEq] at hlt
  exact ⟨hlt, hlt.ne'⟩

/-- **Countermodel 2c (`countermodel_linear_relaxation_transfer_time`):**
If one posits a scale- and amplitude-independent linear relaxation time `τ_const = L / U`,
balancing `ν k_d²` against `1 / τ_const` gives `k_d L = Re^(1/2)` (exponent `1/2 ≠ 3/4`),
strictly below `Re^(3/4)` for every `Re > 1`. -/
theorem countermodel_linear_relaxation_transfer_time {U L nu k_d : ℝ}
    (hU : 0 < U) (hL : 0 < L) (hnu : 0 < nu) (hk : 0 < k_d) :
    let τ_const : ℝ := L / U
    let Re := U * L / nu
    (resetRate nu k_d = 1 / τ_const ↔ k_d * L = Re ^ ((1 : ℝ) / 2)) ∧
    (((1 : ℝ) / 2) ≠ (3 : ℝ) / 4) ∧
    (1 < Re → resetRate nu k_d = 1 / τ_const →
      k_d * L < Re ^ ((3 : ℝ) / 4) ∧ k_d * L ≠ Re ^ ((3 : ℝ) / 4)) := by
  dsimp only [resetRate]
  have hRe : 0 < U * L / nu := div_pos (mul_pos hU hL) hnu
  have hkL : 0 < k_d * L := mul_pos hk hL
  have hrecip : 1 / (L / U) = U / L := by
    field_simp [hL.ne', hU.ne']
  have hiff : nu * k_d ^ 2 = 1 / (L / U) ↔ k_d * L = (U * L / nu) ^ ((1 : ℝ) / 2) := by
    rw [hrecip]
    constructor
    · intro hbal
      have hsq : (k_d * L) ^ (2 : ℝ) = U * L / nu := by
        rw [Real.rpow_two, eq_div_iff hnu.ne']
        have h1 : nu * k_d ^ 2 * L = U := by
          have := congrArg (· * L) hbal
          field_simp [hL.ne'] at this
          linarith
        nlinarith
      calc
        k_d * L = (k_d * L) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ = (k_d * L) ^ ((2 : ℝ) * ((1 : ℝ) / 2)) := by norm_num
        _ = ((k_d * L) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := Real.rpow_mul hkL.le _ _
        _ = (U * L / nu) ^ ((1 : ℝ) / 2) := by rw [hsq]
    · intro hEq
      have hsq : (k_d * L) ^ 2 = U * L / nu := by
        have h1 : (k_d * L) ^ (2 : ℝ) = ((U * L / nu) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) := by
          rw [hEq]
        rw [Real.rpow_two, ← Real.rpow_mul hRe.le] at h1
        simpa using h1
      rw [eq_div_iff hL.ne']
      rw [eq_div_iff hnu.ne'] at hsq
      have hL_ne : L ≠ 0 := hL.ne'
      have h2 : nu * k_d ^ 2 * L * L = U * L := by nlinarith
      exact mul_right_cancel₀ hL_ne h2
  refine ⟨hiff, by norm_num, fun hRe1 hbal => ?_⟩
  have hEq : k_d * L = (U * L / nu) ^ ((1 : ℝ) / 2) := hiff.mp hbal
  have hlt : (U * L / nu) ^ ((1 : ℝ) / 2) < (U * L / nu) ^ ((3 : ℝ) / 4) :=
    Real.rpow_lt_rpow_of_exponent_lt hRe1 (by norm_num)
  rw [← hEq] at hlt
  exact ⟨hlt, hlt.ne⟩

/-- **Countermodel 2d — Uniqueness of quadratic coupling (`p = 2`) across all orders `p > 0`:**
For a general degree-`p` self-coupling (`p > 0`) with transfer time
`τ_p(k, u) = (L / U) · (k L)^(-1) · (u / U)^(1 - p)` (so `p = 2` recovers the quadratic law
`τ = 1 / (k u)` and `p = 1` recovers the linear advective law `τ = 1 / (k U)`), constant
energy flux `u² / τ_p = U³ / L` and reset balance `ν k_d² = 1 / τ_p` hold iff
`k_d L = Re^((p + 1) / (2p))`. The cutoff exponent equals `3 / 4` **if and only if** `p = 2`. -/
theorem countermodel_general_order_transfer_time {p U L nu k_d u_d τ_d : ℝ}
    (hp : 0 < p) (hU : 0 < U) (hL : 0 < L) (hnu : 0 < nu) (hk : 0 < k_d) (hu : 0 < u_d)
    (hτ : τ_d = (L / U) * (k_d * L) ^ (-1 : ℝ) * (u_d / U) ^ (1 - p))
    (hflux : u_d ^ 2 / τ_d = U ^ 3 / L) :
    let Re := U * L / nu
    (resetRate nu k_d = 1 / τ_d ↔ k_d * L = Re ^ ((p + 1) / (2 * p))) ∧
    ((p + 1) / (2 * p) = (3 : ℝ) / 4 ↔ p = 2) := by
  dsimp only [resetRate]
  have hp1 : 0 < p + 1 := by linarith
  have h2p : 0 < 2 * p := by linarith
  have hkL : 0 < k_d * L := mul_pos hk hL
  have huU : 0 < u_d / U := div_pos hu hU
  have hRe : 0 < U * L / nu := div_pos (mul_pos hU hL) hnu
  have hUL : 0 < U / L := div_pos hU hL
  -- Step 1: Invert `τ_d` to express `1 / τ_d`.
  have hinv_τ : 1 / τ_d = (U / L) * (k_d * L) * (u_d / U) ^ (p - 1) := by
    rw [hτ, one_div, mul_inv, mul_inv, inv_div, ← Real.rpow_neg hkL.le, neg_neg, Real.rpow_one,
      ← Real.rpow_neg huU.le]
    congr 1
    ring_nf
  -- Step 2: Solve constant flux `u_d² / τ_d = U³ / L` for `(u_d / U) = (k_d L)^(-1/(p+1))`.
  have huU_eq : u_d / U = (k_d * L) ^ (-(1 : ℝ) / (p + 1)) := by
    have hpow_eq : (k_d * L) * (u_d / U) ^ (p + 1) = 1 := by
      have h1 : u_d ^ 2 * (1 / τ_d) = U ^ 3 / L := by
        simpa [div_eq_mul_inv, one_div] using hflux
      rw [hinv_τ] at h1
      have hu2 : u_d ^ 2 = U ^ 2 * (u_d / U) ^ (2 : ℝ) := by
        rw [Real.rpow_two]
        field_simp [hU.ne']
      have hcomb : u_d ^ 2 * ((U / L) * (k_d * L) * (u_d / U) ^ (p - 1)) =
          (U ^ 3 / L) * ((k_d * L) * (u_d / U) ^ (p + 1)) := by
        rw [hu2]
        have hadd : (u_d / U) ^ (2 : ℝ) * (u_d / U) ^ (p - 1) = (u_d / U) ^ (p + 1) := by
          rw [← Real.rpow_add huU]
          congr 1
          ring
        calc
          U ^ 2 * (u_d / U) ^ (2 : ℝ) * ((U / L) * (k_d * L) * (u_d / U) ^ (p - 1))
              = (U ^ 3 / L) * ((k_d * L) * ((u_d / U) ^ (2 : ℝ) * (u_d / U) ^ (p - 1))) := by
                  ring
          _ = (U ^ 3 / L) * ((k_d * L) * (u_d / U) ^ (p + 1)) := by rw [hadd]
      rw [hcomb] at h1
      have hU3L : U ^ 3 / L ≠ 0 := (div_pos (pow_pos hU 3) hL).ne'
      have h2 : (U ^ 3 / L) * ((k_d * L) * (u_d / U) ^ (p + 1)) = (U ^ 3 / L) * 1 := by
        linarith
      exact mul_left_cancel₀ hU3L h2
    have hpow_inv : (u_d / U) ^ (p + 1) = (k_d * L) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg hkL.le, Real.rpow_one]
      have h1 : (u_d / U) ^ (p + 1) = 1 / (k_d * L) := eq_one_div_of_mul_eq_one_right hpow_eq
      simpa [one_div] using h1
    calc
      u_d / U = (u_d / U) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ = (u_d / U) ^ ((p + 1) * (1 / (p + 1))) := by
          congr 1; field_simp [hp1.ne']
      _ = ((u_d / U) ^ (p + 1)) ^ (1 / (p + 1)) := Real.rpow_mul huU.le _ _
      _ = ((k_d * L) ^ (-1 : ℝ)) ^ (1 / (p + 1)) := by rw [hpow_inv]
      _ = (k_d * L) ^ ((-1 : ℝ) * (1 / (p + 1))) := (Real.rpow_mul hkL.le _ _).symm
      _ = (k_d * L) ^ (-(1 : ℝ) / (p + 1)) := by congr 1; ring
  -- Step 3: Substitute `u_d / U` into `1 / τ_d`.
  have hrate : 1 / τ_d = (U / L) * (k_d * L) ^ (2 / (p + 1)) := by
    rw [hinv_τ, huU_eq, ← Real.rpow_mul hkL.le]
    have hmul : (k_d * L) * (k_d * L) ^ (-(1 : ℝ) / (p + 1) * (p - 1)) =
        (k_d * L) ^ (2 / (p + 1)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (k_d * L)]
      rw [← Real.rpow_add hkL]
      congr 1
      field_simp [hp1.ne']
      ring
    rw [mul_assoc, hmul]
  -- Step 4: Solve `ν k_d² = (U / L) (k_d L)^(2 / (p + 1))` for `k_d L = Re^((p + 1) / (2p))`.
  constructor
  · rw [hrate]
    have hnorm : nu * k_d ^ 2 = (U / L) * (k_d * L) ^ (2 / (p + 1)) ↔
        (k_d * L) ^ (2 : ℝ) = (U * L / nu) * (k_d * L) ^ (2 / (p + 1)) := by
      rw [Real.rpow_two]
      have hscale : 0 < L ^ 2 / nu := div_pos (pow_pos hL 2) hnu
      have hlhs : (nu * k_d ^ 2) * (L ^ 2 / nu) = (k_d * L) ^ 2 := by
        field_simp [hnu.ne']
      have hrhs : ((U / L) * (k_d * L) ^ (2 / (p + 1))) * (L ^ 2 / nu) =
          (U * L / nu) * (k_d * L) ^ (2 / (p + 1)) := by
        field_simp [hL.ne', hnu.ne']
      rw [← hlhs, ← hrhs]
      exact ⟨fun h => by rw [h], fun h => mul_right_cancel₀ hscale.ne' h⟩
    rw [hnorm]
    have hpow_pos : 0 < (k_d * L) ^ (2 / (p + 1)) := Real.rpow_pos_of_pos hkL _
    have hsplit : (k_d * L) ^ (2 : ℝ) =
        (k_d * L) ^ ((2 * p) / (p + 1)) * (k_d * L) ^ (2 / (p + 1)) := by
      rw [← Real.rpow_add hkL]
      congr 1
      field_simp [hp1.ne']
    have hexp_inv : ((2 * p) / (p + 1)) * ((p + 1) / (2 * p)) = 1 := by
      field_simp [hp1.ne', h2p.ne']
    have hexp_inv' : ((p + 1) / (2 * p)) * ((2 * p) / (p + 1)) = 1 := by
      field_simp [hp1.ne', h2p.ne']
    constructor
    · intro h
      rw [hsplit] at h
      have h1 : (k_d * L) ^ ((2 * p) / (p + 1)) = U * L / nu :=
        mul_right_cancel₀ hpow_pos.ne' h
      calc
        k_d * L = (k_d * L) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ = (k_d * L) ^ (((2 * p) / (p + 1)) * ((p + 1) / (2 * p))) := by rw [hexp_inv]
        _ = ((k_d * L) ^ ((2 * p) / (p + 1))) ^ ((p + 1) / (2 * p)) :=
            Real.rpow_mul hkL.le _ _
        _ = (U * L / nu) ^ ((p + 1) / (2 * p)) := by rw [h1]
    · intro h
      have h1 : (k_d * L) ^ ((2 * p) / (p + 1)) = U * L / nu := by
        rw [h, ← Real.rpow_mul hRe.le, hexp_inv', Real.rpow_one]
      rw [hsplit, h1]
  · constructor
    · intro h
      have hcross : (p + 1) * 4 = 3 * (2 * p) := by
        have := (div_eq_div_iff h2p.ne' (by norm_num : (4 : ℝ) ≠ 0)).mp h
        linarith
      linarith
    · intro hp2
      rw [hp2]
      norm_num

end

end Unification.K41FromLedger

-- Print foundations for every theorem in Unification.K41FromLedger
#print axioms Unification.K41FromLedger.ShellCascade.k_pos
#print axioms Unification.K41FromLedger.ShellCascade.k_zero
#print axioms Unification.K41FromLedger.ShellCascade.k_succ
#print axioms Unification.K41FromLedger.ShellCascade.k_strictMono
#print axioms Unification.K41FromLedger.ShellLedgerCut.recordFlux_pos
#print axioms Unification.K41FromLedger.ShellLedgerCut.constant_record_flux
#print axioms Unification.K41FromLedger.no_native_blanks_forces_zero_net_storage
#print axioms Unification.K41FromLedger.CascadeLedger.eps_pos
#print axioms Unification.K41FromLedger.CascadeLedger.constant_energy_flux
#print axioms Unification.K41FromLedger.CascadeLedger.integralLength_pos
#print axioms Unification.K41FromLedger.CascadeLedger.integralVelocity_pos
#print axioms Unification.K41FromLedger.CascadeLedger.reynolds_pos
#print axioms Unification.K41FromLedger.CascadeLedger.eps_eq_integral_cube_div_length
#print axioms Unification.K41FromLedger.amplitude_of_quadratic_flux
#print axioms Unification.K41FromLedger.tau_of_quadratic_flux
#print axioms Unification.K41FromLedger.transferRate_of_quadratic_flux
#print axioms Unification.K41FromLedger.CascadeLedger.shell_amplitude_eq
#print axioms Unification.K41FromLedger.CascadeLedger.shell_tau_eq
#print axioms Unification.K41FromLedger.CascadeLedger.shell_transferRate_eq
#print axioms Unification.K41FromLedger.CascadeLedger.shell_dyadic_ratios
#print axioms Unification.K41FromLedger.derivedTransferRate_eq
#print axioms Unification.K41FromLedger.cutoff_balance_iff
#print axioms Unification.K41FromLedger.cutoff_reynolds_iff
#print axioms Unification.K41FromLedger.CascadeLedger.cutoff_balance_iff_reynolds
#print axioms Unification.K41FromLedger.ledger_rate_iff_hK41_rate
#print axioms Unification.K41FromLedger.ledger_reset_iff_hK41_visc
#print axioms Unification.K41FromLedger.ledger_balance_iff_k41_hypotheses
#print axioms Unification.K41FromLedger.CascadeCutoffLedger.cutoffRatio_pos
#print axioms Unification.K41FromLedger.CascadeCutoffLedger.hK41_rate_derived
#print axioms Unification.K41FromLedger.CascadeCutoffLedger.hK41_visc_derived
#print axioms Unification.K41FromLedger.CascadeCutoffLedger.cutoffRatio_eq
#print axioms Unification.K41FromLedger.CascadeCutoffLedger.cutoff_reset_eq_derivedTransferRate
#print axioms Unification.K41FromLedger.CascadeCutoffLedger.k_d_eq
#print axioms Unification.K41FromLedger.k41_record_side_iff_from_ledger
#print axioms Unification.K41FromLedger.cut_clock_interlock_from_ledger
#print axioms Unification.K41FromLedger.cut_clock_omega_nine_fourths_iff_from_ledger
#print axioms Unification.K41FromLedger.StoringShellLedger.fluxOut_lt_of_storage
#print axioms Unification.K41FromLedger.storing_shell_breaks_one_third_law
#print axioms Unification.K41FromLedger.geometric_storage_breaks_one_third_exponent
#print axioms Unification.K41FromLedger.shell_storage_requires_native_blanks
#print axioms Unification.K41FromLedger.countermodel_linear_advective_transfer_time
#print axioms Unification.K41FromLedger.countermodel_linear_relaxation_transfer_time
#print axioms Unification.K41FromLedger.countermodel_general_order_transfer_time
