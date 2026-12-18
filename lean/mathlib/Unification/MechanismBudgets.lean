import Unification.CellBio.Motors.KineticCycle
import Unification.CellBio.Motors.Energetics
import Unification.RecordPrice
import Unification.RegistrationAssistedTransport
import Unification.PhysicalMatMulFloor
import Unification.OmegaUpper
import Unification.Coherence
import Unification.JitterCapacity
import Unification.SlowCombinations

/-!
# What a measured cycle can pay for

Bounds on what a kinetic cycle's measured current and affinity can pay for.
This module joins the dissipation and flux quantities of the kinetic cycles in
`Unification.CellBio.Motors` to the library's thermodynamic bounds on records, codes and
matrix computation. Every statement is an inequality or an identity between quantities the
other modules already define. No new physical premise is introduced here.

THESIS: a measured cycle's current and affinity set how many records per second it can
write, how many dimensions of coordinated activity it can sustain, and how large a matrix
computation it can pay for.

## Results

1. **Ring dissipation** (`ring_dissipation`). On a unicyclic ring with positive weights `π`
   carrying the same current `J` on every edge, the entropy production
   `∑ i, J * log (π i * k⁺ i / (π (i + 1) * k⁻ i))` equals `J` times the cycle affinity. It
   is nonnegative, it vanishes exactly when `J = 0`, and `J = 0` exactly when the affinity
   is zero.
2. **Record rate** (`record_rate_le_of_cycle_budget`). A registrar that writes fresh records
   at rate `r` and whose heat over every window of length `t` is at most `kT * J * A * t`
   has `r ≤ J * A / log 2`. The price of a record is not assumed: it is the long-run
   conclusion of `RecordPrice.record_rate_heat`.
3. **Proofreading drive** (`proofreading_drive_per_bit`,
   `proofreading_drive_of_stage_floors`). For `m` stages with pass ratios
   `g i ≥ exp (-Δμ i / kT)` and total error `F = f_eq * ∏ i, g i`, the summed drive is at
   least `kT * log (f_eq / F) = kT * log 2 * logb 2 (f_eq / F)`. The second theorem takes
   the pass ratios from the exact one-stage driven error floor in
   `RegistrationAssistedTransport`, so the per-stage bound is supplied by that module.
4. **Matrix side** (`matrix_side_le_of_heat_budget`, `matrix_side_le_of_atp_budget`,
   `matrix_side_le_of_motor_revolutions`, `matrix_side_le_sqrt_of_heat_budget`). Under the
   hypotheses of `PhysicalMatMulFloor.recorded_smooth_matmul_heat_floor`, with its rank
   hypothesis `rankLower` kept explicit, a heat budget `Q` gives
   `n ≤ (2 * Q / (kT * log 2)) ^ (4 / 9)`. Without any rank hypothesis the library's proved
   bound `2 ≤ separatedOmega` gives the floor `½ * kT * log 2 * n ^ 2`
   (`recorded_smooth_matmul_square_heat_floor`) and so `n ≤ (2 * Q / (kT * log 2)) ^ (1 / 2)`.
5. **Sustained dimension** (`linearFlow_sustainableDimension`,
   `cycle_sustainableDimension_mono_affinity`, `cycle_sustainableDimension_mono_current`).
   For a flow model that needs `c * d` to hold `d` dimensions, the sustainable dimension at
   supply `kT * J * A` is `⌊kT * J * A / c⌋₊`. It is monotone in `A` at fixed `J ≥ 0` and in
   `J` at fixed `A ≥ 0`.
6. **Bits per slow cycle** (`slow_combination_within_window`, `marks_per_slow_cycle`,
   `bits_per_slow_cycle`, `bits_per_slow_cycle_weak`). `N` oscillators with frequencies in
   `[0, F]` have a nonzero combination with coefficients in `{-1, 0, 1}` that completes at
   most one turn in the window `T = (2 ^ N - 1) / (N * F)`. On that window, at jitter `σ`
   and guard `ε`, there is a jitter code with `⌊(2 ^ N - 1) / (N * F * (2 * σ + ε))⌋₊`
   marks. Writing `D = N * F * (2 * σ + ε)`, the bits satisfy
   `N - logb 2 D - 1 ≤ logb 2 ⌊(2 ^ N - 1) / D⌋₊` when `D + 1 ≤ 2 ^ N / 2`, and with `- 2`
   in place of `- 1` when only `D ≤ 2 ^ N - 1` holds. The `- 1` form is false without the
   stronger side condition (`N = 2`, `D = 1.6` gives one mark and zero bits).
7. **Closing theorem** (`mechanism_supports`). For one ring with current `J` and affinity
   `A` at bath temperature `kT`: the record rate is at most `J * A / log 2`, the sustainable
   dimension of a linear flow model is `⌊kT * J * A / c⌋₊`, and a matrix product recorded
   out of the heat `kT * J * A * t` has side at most `(2 * J * A * t / log 2) ^ (4 / 9)`
   under `rankLower`, and at most `(2 * J * A * t / log 2) ^ (1 / 2)` with no rank
   hypothesis. The temperature cancels from the matrix bounds.

## What is not shown

* No claim is made that a given cell performs a matrix computation, writes records at the
  stated rate or uses a timing code. The theorems bound what the measured dissipation could
  pay for if such a process were present.
* The bounds are ceilings, not estimates of what is achieved.
* The ring sum in item 1 is defined here from the ring's own rates. It is not identified
  with `MotorStateDiagram.entropyProduction` of an associated state diagram; that
  identification would need the ring to be packaged as a state diagram, which the imported
  module does not do.
* The weights and common current in item 1 are hypotheses (`HasRingCurrent`), as in the
  imported sign theorem. They are not constructed from the rates.
* In item 2 the statement that the registrar's heat is paid out of the cycle's dissipation
  (`hBudget`) is a hypothesis. In item 4 the corresponding hypothesis is `hQ` or `hpay`.
* In item 3 the product form `F = f_eq * ∏ i, g i` (stages act independently) is a
  modelling hypothesis.
* The `9/4` matrix bounds depend on the explicit hypothesis `rankLower`; the square-root
  bounds do not.
-/

namespace Unification.MechanismBudgets

open Filter
open scoped BigOperators Topology
open Unification.CellBio.Motors.KineticCycle
open Unification.CellBio.Motors.Energetics

noncomputable section

/-! ### 1. Ring dissipation -/

/-- Entropy production of a ring carrying current `J` on every edge, in units of `k_B` per
unit time: `∑ i, J * log (π i * k⁺ i / (π (i + 1) * k⁻ i))`. -/
def ringEntropyProduction {m : ℕ} (U : UnicyclicStator m) (π : ZMod m → ℝ) (J : ℝ) : ℝ :=
  letI : NeZero m := ⟨by have := U.hm; omega⟩
  ∑ i : ZMod m, J * Real.log ((π i * U.kFwd i) / (π (i + 1) * U.kRev i))

/-- The occupancy terms telescope around the ring, leaving `J` times the cycle affinity. -/
theorem ringEntropyProduction_eq_current_mul_affinity {m : ℕ} (U : UnicyclicStator m)
    {π : ZMod m → ℝ} (hπ : ∀ i, 0 < π i) (J : ℝ) :
    ringEntropyProduction U π J = J * U.affinity := by
  have : NeZero m := ⟨by have := U.hm; omega⟩
  have hdef : ringEntropyProduction U π J =
      ∑ i : ZMod m, J * Real.log ((π i * U.kFwd i) / (π (i + 1) * U.kRev i)) := rfl
  have hA : U.affinity = ∑ i : ZMod m, Real.log (U.kFwd i / U.kRev i) := rfl
  have hterm : ∀ i : ZMod m,
      Real.log ((π i * U.kFwd i) / (π (i + 1) * U.kRev i)) =
        Real.log (π i) - Real.log (π (i + 1)) + Real.log (U.kFwd i / U.kRev i) := by
    intro i
    have h1 := (hπ i).ne'
    have h2 := (hπ (i + 1)).ne'
    have h3 := (U.hkFwd i).ne'
    have h4 := (U.hkRev i).ne'
    rw [Real.log_div (mul_ne_zero h1 h3) (mul_ne_zero h2 h4), Real.log_mul h1 h3,
      Real.log_mul h2 h4, Real.log_div h3 h4]
    ring
  have hshift : ∑ i : ZMod m, Real.log (π (i + 1)) = ∑ i : ZMod m, Real.log (π i) :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod m)) (fun i => Real.log (π i))
  have hsum : ∑ i : ZMod m, Real.log ((π i * U.kFwd i) / (π (i + 1) * U.kRev i)) =
      ∑ i : ZMod m, Real.log (U.kFwd i / U.kRev i) := by
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib,
      Finset.sum_sub_distrib, hshift, sub_self, zero_add]
  rw [hdef, hA, ← Finset.mul_sum, hsum]

/-- **Ring dissipation.** With a common ring current `J`: the entropy production equals
`J` times the affinity, is nonnegative, vanishes exactly when `J = 0`, and `J = 0` exactly
when the affinity vanishes. -/
theorem ring_dissipation {m : ℕ} (U : UnicyclicStator m) {π : ZMod m → ℝ} {J : ℝ}
    (hJ : U.HasRingCurrent π J) :
    ringEntropyProduction U π J = J * U.affinity ∧
    0 ≤ ringEntropyProduction U π J ∧
    (ringEntropyProduction U π J = 0 ↔ J = 0) ∧
    (J = 0 ↔ U.affinity = 0) := by
  have heq := ringEntropyProduction_eq_current_mul_affinity U hJ.1 J
  obtain ⟨h0, hpos, hneg⟩ := U.ringCurrent_sign hJ
  have hJA : J = 0 ↔ U.affinity = 0 := by
    constructor
    · intro hJ0
      rcases lt_trichotomy U.affinity 0 with h | h | h
      · have := hneg h
        linarith
      · exact h
      · have := hpos h
        linarith
    · exact h0
  refine ⟨heq, ?_, ?_, hJA⟩
  · rw [heq]
    rcases lt_trichotomy U.affinity 0 with h | h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (hneg h).le h.le
    · rw [h, mul_zero]
    · exact mul_nonneg (hpos h).le h.le
  · rw [heq]
    constructor
    · intro hz
      rcases mul_eq_zero.mp hz with h | h
      · exact h
      · exact h0 h
    · intro h
      rw [h, zero_mul]

/-- The free-energy dissipation `J * A` of a ring with a common current is nonnegative. -/
theorem current_mul_affinity_nonneg {m : ℕ} (U : UnicyclicStator m) {π : ZMod m → ℝ} {J : ℝ}
    (hJ : U.HasRingCurrent π J) : 0 ≤ J * U.affinity := by
  have h := ring_dissipation U hJ
  rw [← h.1]
  exact h.2.1

/-! ### 2. Record rate a cycle can pay for -/

/-- **Record rate.** A finite-memory registrar writes fresh records at rate `r`
(`hRate`) with uniform cell resets, and over every window of length `t` its heat is at most
the cycle's dissipation `kT * J * A * t` (`hBudget`). Then `r ≤ J * A / log 2`. The cost of
`kT * log 2` per fresh record is the long-run conclusion of `RecordPrice.record_rate_heat`,
not a hypothesis. -/
theorem record_rate_le_of_cycle_budget {Cell : Type*} [DecidableEq Cell] [Fintype Cell]
    {bath : Landauer.ThermalBath} (r : ℝ)
    (runs : ℝ → RecordPrice.FiniteRegistrarRun Cell bath)
    (hRate : ∀ t : ℝ, 0 < t → r * t ≤ (SteadyRegistrar.writes (runs t).ops : ℝ))
    (hUniform : ∀ t : ℝ, 0 < t → (runs t).UniformCellReset)
    {J A : ℝ}
    (hBudget : ∀ t : ℝ, 0 < t → (runs t).totalHeat ≤ bath.kT * J * A * t) :
    r ≤ J * A / Real.log 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hkT := bath.kT_pos
  have hmain :=
    (RecordPrice.record_rate_heat (C := Fintype.card Cell) rfl r runs hRate hUniform).2.2
  have hle : r * (bath.kT * Real.log 2) ≤ bath.kT * J * A := by
    apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨t, hlt, ht⟩ := ((hmain ε hε).and (eventually_gt_atTop (0 : ℝ))).exists
    have hdiv : (runs t).totalHeat / t ≤ bath.kT * J * A := by
      rw [div_le_iff₀ ht]
      exact hBudget t ht
    linarith
  rw [le_div_iff₀ hlog]
  have hcancel : bath.kT * (r * Real.log 2) ≤ bath.kT * (J * A) := by
    have e1 : bath.kT * (r * Real.log 2) = r * (bath.kT * Real.log 2) := by ring
    have e2 : bath.kT * (J * A) = bath.kT * J * A := by ring
    rw [e1, e2]
    exact hle
  exact le_of_mul_le_mul_left hcancel hkT

/-! ### 3. Proofreading drive per bit of fidelity -/

/-- **Proofreading drive.** For `m` stages with drives `dmu i`, pass ratios
`g i ≥ exp (-dmu i / kT)` and total error `F = f_eq * ∏ i, g i`, the summed drive is at least
`kT * log (f_eq / F)`, which is `kT * log 2` per bit of `logb 2 (f_eq / F)`. -/
theorem proofreading_drive_per_bit {m : ℕ} {kT f_eq F : ℝ} (dmu g : Fin m → ℝ)
    (hkT : 0 < kT) (hf : 0 < f_eq)
    (hg : ∀ i, Real.exp (-(dmu i) / kT) ≤ g i)
    (hF : F = f_eq * ∏ i, g i) :
    kT * Real.log (f_eq / F) ≤ ∑ i, dmu i ∧
    kT * Real.log (f_eq / F) = kT * Real.log 2 * Real.logb 2 (f_eq / F) := by
  have hgpos : ∀ i, 0 < g i := fun i => (Real.exp_pos _).trans_le (hg i)
  have hratio : f_eq / F = (∏ i, g i)⁻¹ := by
    rw [hF, div_mul_eq_div_div, div_self hf.ne', one_div]
  have hlog : Real.log (f_eq / F) = ∑ i, -Real.log (g i) := by
    rw [hratio, Real.log_inv, Real.log_prod, Finset.sum_neg_distrib]
    intro i _
    exact (hgpos i).ne'
  have hstage : ∀ i, -Real.log (g i) ≤ dmu i / kT := by
    intro i
    have h := Real.log_le_log (Real.exp_pos _) (hg i)
    rw [Real.log_exp, neg_div] at h
    linarith
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  refine ⟨?_, ?_⟩
  · rw [hlog]
    calc kT * ∑ i, -Real.log (g i)
        ≤ kT * ∑ i, dmu i / kT :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hstage i) hkT.le
      _ = ∑ i, dmu i := by
          rw [← Finset.sum_div, mul_div_cancel₀ _ hkT.ne']
  · rw [← Real.log_div_log, mul_assoc, mul_div_cancel₀ _ hlog2]

/-- The same bound with each stage's pass ratio taken from the exact one-stage driven error
floor: stage `i` reaches error `f i ≥ drivenErrorFloor f_eq kT (dmu i)`, and its pass ratio
is `f i / f_eq`. The per-stage exponential bound is then supplied by
`RegistrationAssistedTransport.drivenErrorFloor_bounds`. -/
theorem proofreading_drive_of_stage_floors {m : ℕ} {kT f_eq F : ℝ} (dmu f : Fin m → ℝ)
    (hf0 : 0 < f_eq) (hf1 : f_eq < 1) (hkT : 0 < kT) (hdmu : ∀ i, 0 ≤ dmu i)
    (hach : ∀ i, RegistrationAssistedTransport.drivenErrorFloor f_eq kT (dmu i) ≤ f i)
    (hF : F = f_eq * ∏ i, f i / f_eq) :
    kT * Real.log (f_eq / F) ≤ ∑ i, dmu i ∧
    kT * Real.log (f_eq / F) = kT * Real.log 2 * Real.logb 2 (f_eq / F) := by
  refine proofreading_drive_per_bit dmu (fun i => f i / f_eq) hkT hf0 ?_ hF
  intro i
  show Real.exp (-(dmu i) / kT) ≤ f i / f_eq
  have h := (RegistrationAssistedTransport.drivenErrorFloor_bounds hf0 hf1 hkT (hdmu i)).2.2.2
  rw [le_div_iff₀ hf0]
  calc Real.exp (-(dmu i) / kT) * f_eq = f_eq * Real.exp (-(dmu i) / kT) := mul_comm _ _
    _ ≤ f i := h.trans (hach i)

/-! ### 4. Matrix size a dissipation budget supports -/

/-- Inverting a heat floor of the form `½ * kT * log 2 * x ^ p ≤ Q` for the side `x`. -/
theorem side_le_of_rpow_floor {kT Q x p : ℝ} (hkT : 0 < kT) (hx : 0 ≤ x) (hp : 0 < p)
    (h : (1 / 2 : ℝ) * (kT * Real.log 2) * x ^ p ≤ Q) :
    x ≤ (2 * Q / (kT * Real.log 2)) ^ (1 / p) := by
  have hL : 0 < kT * Real.log 2 := mul_pos hkT (Real.log_pos one_lt_two)
  have hpow : x ^ p ≤ 2 * Q / (kT * Real.log 2) := by
    rw [le_div_iff₀ hL]
    have e : x ^ p * (kT * Real.log 2) = 2 * ((1 / 2 : ℝ) * (kT * Real.log 2) * x ^ p) := by
      ring
    rw [e]
    linarith
  calc x = (x ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul hx, mul_one_div_cancel hp.ne', Real.rpow_one]
    _ ≤ (2 * Q / (kT * Real.log 2)) ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hx p) hpow (one_div_pos.mpr hp).le

/-- **Matrix side under the `9/4` floor.** Under the hypotheses of
`PhysicalMatMulFloor.recorded_smooth_matmul_heat_floor`, including the explicit rank
hypothesis `rankLower`, a recorded smooth `n × n` matrix product whose heat is at most `Q`
has `n ≤ (2 * Q / (kT * log 2)) ^ (4 / 9)`. -/
theorem matrix_side_le_of_heat_budget {Mem : Type*} [DecidableEq Mem] [Fintype Mem]
    {bath : Landauer.ThermalBath} {n R : ℕ} (hn : 2 ≤ n)
    (rankLower : ∀ m : ℕ, 2 ≤ m → ((m : ℝ)) ^ (9 / 4 : ℝ) ≤ ((Whole.separatedRank ℝ m : ℕ) : ℝ))
    (C : PhysicalMatMulFloor.JetCircuit ℝ (Whole.Square n ℝ × Whole.Square n ℝ) R)
    (out : Fin R → Whole.Square n ℝ)
    (hcomp : ∀ A B, C.bilinearJet out A B = A * B)
    (rec : RecordPrice.PhysicalRecordSet Mem bath (Finset.univ : Finset (Fin R)))
    (hUniform : rec.run.UniformCellReset)
    {Q : ℝ} (hQ : rec.run.totalHeat ≤ Q) :
    (n : ℝ) ≤ (2 * Q / (bath.kT * Real.log 2)) ^ (4 / 9 : ℝ) := by
  have hfloor := (PhysicalMatMulFloor.recorded_smooth_matmul_heat_floor hn rankLower C out
    hcomp rec hUniform).2
  have h := side_le_of_rpow_floor (p := (9 / 4 : ℝ)) bath.kT_pos (Nat.cast_nonneg n)
    (by norm_num) (hfloor.trans hQ)
  have he : (1 / (9 / 4 : ℝ)) = (4 / 9 : ℝ) := by norm_num
  rwa [he] at h

/-- The same bound with the budget written as `N * nAtp * dG`: `N` cycles, each hydrolysing
`nAtp` molecules at free energy `dG` apiece. -/
theorem matrix_side_le_of_atp_budget {Mem : Type*} [DecidableEq Mem] [Fintype Mem]
    {bath : Landauer.ThermalBath} {n R : ℕ} (hn : 2 ≤ n)
    (rankLower : ∀ m : ℕ, 2 ≤ m → ((m : ℝ)) ^ (9 / 4 : ℝ) ≤ ((Whole.separatedRank ℝ m : ℕ) : ℝ))
    (C : PhysicalMatMulFloor.JetCircuit ℝ (Whole.Square n ℝ × Whole.Square n ℝ) R)
    (out : Fin R → Whole.Square n ℝ)
    (hcomp : ∀ A B, C.bilinearJet out A B = A * B)
    (rec : RecordPrice.PhysicalRecordSet Mem bath (Finset.univ : Finset (Fin R)))
    (hUniform : rec.run.UniformCellReset)
    {N nAtp dG : ℝ} (hQ : rec.run.totalHeat ≤ N * nAtp * dG) :
    (n : ℝ) ≤ (2 * (N * nAtp * dG) / (bath.kT * Real.log 2)) ^ (4 / 9 : ℝ) :=
  matrix_side_le_of_heat_budget hn rankLower C out hcomp rec hUniform hQ

/-- The budget supplied by a measured ATP-driven rotary motor: if the recorded computation's
heat is at most the heat the motor delivers to the bath over `N` revolutions (`hpay`) and the
motor works against a nonnegative torque, the first law in `RotaryMotorCycle` bounds that
heat by `N * nAtp * ΔG` and the matrix side bound follows. -/
theorem matrix_side_le_of_motor_revolutions {Mem : Type*} [DecidableEq Mem] [Fintype Mem]
    {Ω : Type*} [Fintype Ω]
    {bath : Landauer.ThermalBath} {n R : ℕ} (hn : 2 ≤ n)
    (rankLower : ∀ m : ℕ, 2 ≤ m → ((m : ℝ)) ^ (9 / 4 : ℝ) ≤ ((Whole.separatedRank ℝ m : ℕ) : ℝ))
    (C : PhysicalMatMulFloor.JetCircuit ℝ (Whole.Square n ℝ × Whole.Square n ℝ) R)
    (out : Fin R → Whole.Square n ℝ)
    (hcomp : ∀ A B, C.bilinearJet out A B = A * B)
    (rec : RecordPrice.PhysicalRecordSet Mem bath (Finset.univ : Finset (Fin R)))
    (hUniform : rec.run.UniformCellReset)
    (M : AtpMotorCycle Ω bath) (hτ : 0 ≤ M.cycle.torque)
    {N : ℝ} (hN : 0 ≤ N) (hpay : rec.run.totalHeat ≤ N * M.cycle.proc.heat) :
    (n : ℝ) ≤ (2 * (N * M.nAtp * M.deltaGAtp) / (bath.kT * Real.log 2)) ^ (4 / 9 : ℝ) := by
  have hwork : 0 ≤ M.cycle.torque * (2 * Real.pi) :=
    mul_nonneg hτ (mul_nonneg (by norm_num) Real.pi_pos.le)
  have hheat : M.cycle.proc.heat ≤ M.nAtp * M.deltaGAtp := by
    rw [M.cycle.first_law, M.energy_eq]
    linarith
  have hQ : rec.run.totalHeat ≤ N * M.nAtp * M.deltaGAtp := by
    rw [mul_assoc]
    exact hpay.trans (mul_le_mul_of_nonneg_left hheat hN)
  exact matrix_side_le_of_atp_budget hn rankLower C out hcomp rec hUniform hQ

/-- **Square heat floor with no rank hypothesis.** The library's proved bound
`2 ≤ separatedOmega ℝ` gives `n ^ 2 ≤ separatedRank ℝ n`, so a recorded smooth `n × n`
matrix product has `n ^ 2 ≤ 2 * R` and dissipates at least `½ * kT * log 2 * n ^ 2`. -/
theorem recorded_smooth_matmul_square_heat_floor {Mem : Type*} [DecidableEq Mem] [Fintype Mem]
    {bath : Landauer.ThermalBath} {n R : ℕ} (hn : 1 ≤ n)
    (C : PhysicalMatMulFloor.JetCircuit ℝ (Whole.Square n ℝ × Whole.Square n ℝ) R)
    (out : Fin R → Whole.Square n ℝ)
    (hcomp : ∀ A B, C.bilinearJet out A B = A * B)
    (rec : RecordPrice.PhysicalRecordSet Mem bath (Finset.univ : Finset (Fin R)))
    (hUniform : rec.run.UniformCellReset) :
    ((n : ℝ)) ^ (2 : ℝ) ≤ 2 * (R : ℝ) ∧
    (1 / 2 : ℝ) * (bath.kT * Real.log 2) * ((n : ℝ)) ^ (2 : ℝ) ≤ rec.run.totalHeat := by
  have hrank : Whole.separatedRank ℝ n ≤ 2 * R :=
    PhysicalMatMulFloor.jetCircuit_separatedRank_le C out hcomp
  have hrankR : ((Whole.separatedRank ℝ n : ℕ) : ℝ) ≤ 2 * (R : ℝ) := by
    exact_mod_cast hrank
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq : ((n : ℝ)) ^ (2 : ℝ) ≤ ((Whole.separatedRank ℝ n : ℕ) : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hn1 (OmegaUpper.two_le_separatedOmega ℝ)).trans
      (OmegaUpper.rpow_separatedOmega_le_separatedRank ℝ hn)
  have hgate : ((n : ℝ)) ^ (2 : ℝ) ≤ 2 * (R : ℝ) := hsq.trans hrankR
  have hrec := (rec.heat_ge_card_mul_landauer hUniform).2
  simp only [Finset.card_univ, Fintype.card_fin] at hrec
  have hpricePos : 0 ≤ bath.kT * Real.log 2 :=
    (mul_pos bath.kT_pos (Real.log_pos one_lt_two)).le
  refine ⟨hgate, ?_⟩
  have hhalf : (1 / 2 : ℝ) * ((n : ℝ)) ^ (2 : ℝ) ≤ (R : ℝ) := by linarith
  calc
    (1 / 2 : ℝ) * (bath.kT * Real.log 2) * ((n : ℝ)) ^ (2 : ℝ)
      = ((1 / 2 : ℝ) * ((n : ℝ)) ^ (2 : ℝ)) * (bath.kT * Real.log 2) := by ring
    _ ≤ (R : ℝ) * (bath.kT * Real.log 2) :=
        mul_le_mul_of_nonneg_right hhalf hpricePos
    _ ≤ rec.run.totalHeat := hrec

/-- **Matrix side with no rank hypothesis.** A recorded smooth `n × n` matrix product whose
heat is at most `Q` has `n ≤ (2 * Q / (kT * log 2)) ^ (1 / 2)`. -/
theorem matrix_side_le_sqrt_of_heat_budget {Mem : Type*} [DecidableEq Mem] [Fintype Mem]
    {bath : Landauer.ThermalBath} {n R : ℕ} (hn : 1 ≤ n)
    (C : PhysicalMatMulFloor.JetCircuit ℝ (Whole.Square n ℝ × Whole.Square n ℝ) R)
    (out : Fin R → Whole.Square n ℝ)
    (hcomp : ∀ A B, C.bilinearJet out A B = A * B)
    (rec : RecordPrice.PhysicalRecordSet Mem bath (Finset.univ : Finset (Fin R)))
    (hUniform : rec.run.UniformCellReset)
    {Q : ℝ} (hQ : rec.run.totalHeat ≤ Q) :
    (n : ℝ) ≤ (2 * Q / (bath.kT * Real.log 2)) ^ (1 / 2 : ℝ) := by
  have hfloor := (recorded_smooth_matmul_square_heat_floor hn C out hcomp rec hUniform).2
  exact side_le_of_rpow_floor (p := (2 : ℝ)) bath.kT_pos (Nat.cast_nonneg n)
    (by norm_num) (hfloor.trans hQ)

/-! ### 5. Sustained dimension from a cycle's flux -/

/-- A flow model in which holding `d` dimensions needs flow `c * d`. -/
def linearFlow (c : ℝ) (hc : 0 ≤ c) : Coherence.FlowModel where
  flowNeeded := fun d => c * (d : ℝ)
  flowNeeded_mono := fun _ _ hab => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hab) hc

/-- At nonnegative supply `F` and positive unit cost `c`, the sustainable dimension of the
linear flow model is `⌊F / c⌋₊`. -/
theorem linearFlow_sustainableDimension {c : ℝ} (hc : 0 < c) {F : ℝ} (hF : 0 ≤ F) :
    (linearFlow c hc.le).sustainableDimension F = ⌊F / c⌋₊ := by
  have hset : {d : ℕ | (linearFlow c hc.le).flowNeeded d ≤ F} = Set.Iic ⌊F / c⌋₊ := by
    ext d
    show c * (d : ℝ) ≤ F ↔ d ≤ ⌊F / c⌋₊
    rw [Nat.le_floor_iff (div_nonneg hF hc.le), le_div_iff₀ hc, mul_comm]
  unfold Coherence.FlowModel.sustainableDimension
  rw [hset, csSup_Iic]

/-- **Sustained dimension of a cycle.** At supply `kT * J * A` with `J * A ≥ 0` the
sustainable dimension is `⌊kT * J * A / c⌋₊`. -/
theorem cycle_sustainableDimension {c kT J A : ℝ} (hc : 0 < c) (hkT : 0 < kT)
    (hJA : 0 ≤ J * A) :
    (linearFlow c hc.le).sustainableDimension (kT * J * A) = ⌊kT * J * A / c⌋₊ := by
  apply linearFlow_sustainableDimension hc
  rw [mul_assoc]
  exact mul_nonneg hkT.le hJA

/-- At fixed current `J ≥ 0` the sustainable dimension is monotone in the affinity. -/
theorem cycle_sustainableDimension_mono_affinity {c kT J A₁ A₂ : ℝ} (hc : 0 < c)
    (hkT : 0 < kT) (hJ : 0 ≤ J) (hA : 0 ≤ A₁) (hle : A₁ ≤ A₂) :
    (linearFlow c hc.le).sustainableDimension (kT * J * A₁) ≤
      (linearFlow c hc.le).sustainableDimension (kT * J * A₂) := by
  have h1 : 0 ≤ kT * J * A₁ := mul_nonneg (mul_nonneg hkT.le hJ) hA
  have h12 : kT * J * A₁ ≤ kT * J * A₂ :=
    mul_le_mul_of_nonneg_left hle (mul_nonneg hkT.le hJ)
  rw [linearFlow_sustainableDimension hc h1, linearFlow_sustainableDimension hc (h1.trans h12)]
  exact Nat.floor_mono (div_le_div_of_nonneg_right h12 hc.le)

/-- At fixed affinity `A ≥ 0` the sustainable dimension is monotone in the current. -/
theorem cycle_sustainableDimension_mono_current {c kT J₁ J₂ A : ℝ} (hc : 0 < c)
    (hkT : 0 < kT) (hA : 0 ≤ A) (hJ : 0 ≤ J₁) (hle : J₁ ≤ J₂) :
    (linearFlow c hc.le).sustainableDimension (kT * J₁ * A) ≤
      (linearFlow c hc.le).sustainableDimension (kT * J₂ * A) := by
  have h1 : 0 ≤ kT * J₁ * A := mul_nonneg (mul_nonneg hkT.le hJ) hA
  have h12 : kT * J₁ * A ≤ kT * J₂ * A :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hkT.le) hA
  rw [linearFlow_sustainableDimension hc h1, linearFlow_sustainableDimension hc (h1.trans h12)]
  exact Nat.floor_mono (div_le_div_of_nonneg_right h12 hc.le)

/-! ### 6. Bits per slow cycle -/

/-- The slow-combination window for `N` oscillators with frequencies up to `F`:
`T = (2 ^ N - 1) / (N * F)`. -/
def slowWindow (N : ℕ) (F : ℝ) : ℝ := ((2 : ℝ) ^ N - 1) / ((N : ℝ) * F)

private theorem two_pow_sub_one_pos {N : ℕ} (hN : 0 < N) : 0 < (2 : ℝ) ^ N - 1 := by
  have h : (1 : ℝ) < (2 : ℝ) ^ N := one_lt_pow₀ one_lt_two hN.ne'
  linarith

theorem slowWindow_pos {N : ℕ} (hN : 0 < N) {F : ℝ} (hF : 0 < F) : 0 < slowWindow N F :=
  div_pos (two_pow_sub_one_pos hN) (mul_pos (Nat.cast_pos.mpr hN) hF)

/-- `N` oscillators with frequencies in `[0, F]` have a nonzero combination with coefficients
in `{-1, 0, 1}` that completes at most one turn within the window `slowWindow N F`. -/
theorem slow_combination_within_window {N : ℕ} (hN : 0 < N) {F : ℝ} (hF : 0 < F)
    (f : Fin N → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ F) :
    ∃ k : Fin N → ℤ, k ≠ 0 ∧ (∀ i, k i = -1 ∨ k i = 0 ∨ k i = 1) ∧
      |∑ i, (k i : ℝ) * f i| * slowWindow N F ≤ 1 := by
  obtain ⟨k, hk, hcoef, hslow⟩ := SlowCombinations.exists_slow_combination hN f hf
  refine ⟨k, hk, hcoef, ?_⟩
  have hNF : 0 < (N : ℝ) * F := mul_pos (Nat.cast_pos.mpr hN) hF
  have hP := two_pow_sub_one_pos hN
  have hone : (N : ℝ) * F / ((2 : ℝ) ^ N - 1) * slowWindow N F = 1 := by
    unfold slowWindow
    rw [div_mul_div_comm, mul_comm ((N : ℝ) * F) ((2 : ℝ) ^ N - 1)]
    exact div_self (mul_pos hP hNF).ne'
  calc |∑ i, (k i : ℝ) * f i| * slowWindow N F
      ≤ (N : ℝ) * F / ((2 : ℝ) ^ N - 1) * slowWindow N F :=
        mul_le_mul_of_nonneg_right hslow (slowWindow_pos hN hF).le
    _ = 1 := hone

/-- **Marks per slow cycle.** On the slow-combination window, at jitter `σ` and guard `ε`,
there is a jitter code with `⌊(2 ^ N - 1) / (N * F * (2 * σ + ε))⌋₊` marks. -/
theorem marks_per_slow_cycle {N : ℕ} (hN : 0 < N) {F σ ε : ℝ} (hF : 0 < F) (hσ : 0 < σ)
    (hε : 0 < ε) :
    ∃ (m : ℕ) (marks : Fin m → ℝ), JitterCapacity.IsJitterCode (slowWindow N F) σ marks ∧
      m = ⌊((2 : ℝ) ^ N - 1) / ((N : ℝ) * F * (2 * σ + ε))⌋₊ := by
  refine ⟨⌊slowWindow N F / (2 * σ + ε)⌋₊, fun i => (i : ℝ) * (2 * σ + ε),
    JitterCapacity.achievable (slowWindow_pos hN hF) hσ hε, ?_⟩
  unfold slowWindow
  rw [div_div]

private theorem logb_two_pow (N : ℕ) : Real.logb 2 ((2 : ℝ) ^ N) = (N : ℝ) := by
  rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]

/-- **Bits per slow cycle.** With `D` standing for `N * F * (2 * σ + ε)`: if
`D + 1 ≤ 2 ^ N / 2` then the mark count `⌊(2 ^ N - 1) / D⌋₊` carries at least
`N - logb 2 D - 1` bits. -/
theorem bits_per_slow_cycle {N : ℕ} {D : ℝ} (hD : 0 < D) (hroom : D + 1 ≤ (2 : ℝ) ^ N / 2) :
    (N : ℝ) - Real.logb 2 D - 1 ≤ Real.logb 2 ((⌊((2 : ℝ) ^ N - 1) / D⌋₊ : ℕ) : ℝ) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hpow : (0 : ℝ) < (2 : ℝ) ^ N := pow_pos h2 N
  have hxD : (2 : ℝ) ^ N - 1 = ((2 : ℝ) ^ N - 1) / D * D := (div_eq_iff hD.ne').mp rfl
  have hlt : ((2 : ℝ) ^ N - 1) / D < ((⌊((2 : ℝ) ^ N - 1) / D⌋₊ : ℕ) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hmul : ((2 : ℝ) ^ N - 1) / D * D <
      (((⌊((2 : ℝ) ^ N - 1) / D⌋₊ : ℕ) : ℝ) + 1) * D := mul_lt_mul_of_pos_right hlt hD
  have hle : (2 : ℝ) ^ N / (2 * D) ≤ ((⌊((2 : ℝ) ^ N - 1) / D⌋₊ : ℕ) : ℝ) := by
    rw [div_le_iff₀ (mul_pos h2 hD)]
    have e : (((⌊((2 : ℝ) ^ N - 1) / D⌋₊ : ℕ) : ℝ) + 1) * D =
        ((⌊((2 : ℝ) ^ N - 1) / D⌋₊ : ℕ) : ℝ) * D + D := by ring
    have e' : ((⌊((2 : ℝ) ^ N - 1) / D⌋₊ : ℕ) : ℝ) * (2 * D) =
        2 * (((⌊((2 : ℝ) ^ N - 1) / D⌋₊ : ℕ) : ℝ) * D) := by ring
    rw [e']
    rw [e, ← hxD] at hmul
    linarith
  have hval : Real.logb 2 ((2 : ℝ) ^ N / (2 * D)) = (N : ℝ) - Real.logb 2 D - 1 := by
    rw [Real.logb_div hpow.ne' (mul_pos h2 hD).ne', Real.logb_mul h2.ne' hD.ne',
      Real.logb_self_eq_one one_lt_two, logb_two_pow]
    ring
  rw [← hval]
  exact Real.logb_le_logb_of_le one_lt_two (div_pos hpow (mul_pos h2 hD)) hle

/-- The unconditional form: if the window holds at least one mark spacing (`D ≤ 2 ^ N - 1`,
with `N > 0`), the mark count carries at least `N - logb 2 D - 2` bits. -/
theorem bits_per_slow_cycle_weak {N : ℕ} (hN : 0 < N) {D : ℝ} (hD : 0 < D)
    (hfit : D ≤ (2 : ℝ) ^ N - 1) :
    (N : ℝ) - Real.logb 2 D - 2 ≤ Real.logb 2 ((⌊((2 : ℝ) ^ N - 1) / D⌋₊ : ℕ) : ℝ) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hpow : (0 : ℝ) < (2 : ℝ) ^ N := pow_pos h2 N
  have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ N := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ one_le_two hN
  have hxD : (2 : ℝ) ^ N - 1 = ((2 : ℝ) ^ N - 1) / D * D := (div_eq_iff hD.ne').mp rfl
  have hx1 : (1 : ℝ) ≤ ((2 : ℝ) ^ N - 1) / D := (one_le_div hD).mpr hfit
  have hfl1 : (1 : ℝ) ≤ ((⌊((2 : ℝ) ^ N - 1) / D⌋₊ : ℕ) : ℝ) := by
    exact_mod_cast Nat.floor_pos.mpr hx1
  have hlt : ((2 : ℝ) ^ N - 1) / D < ((⌊((2 : ℝ) ^ N - 1) / D⌋₊ : ℕ) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hlt2 : ((2 : ℝ) ^ N - 1) / D < 2 * ((⌊((2 : ℝ) ^ N - 1) / D⌋₊ : ℕ) : ℝ) := by
    linarith
  have hmul : ((2 : ℝ) ^ N - 1) / D * D <
      2 * ((⌊((2 : ℝ) ^ N - 1) / D⌋₊ : ℕ) : ℝ) * D := mul_lt_mul_of_pos_right hlt2 hD
  have hle : (2 : ℝ) ^ N / (2 * (2 * D)) ≤ ((⌊((2 : ℝ) ^ N - 1) / D⌋₊ : ℕ) : ℝ) := by
    rw [div_le_iff₀ (mul_pos h2 (mul_pos h2 hD))]
    have e' : ((⌊((2 : ℝ) ^ N - 1) / D⌋₊ : ℕ) : ℝ) * (2 * (2 * D)) =
        2 * (2 * ((⌊((2 : ℝ) ^ N - 1) / D⌋₊ : ℕ) : ℝ) * D) := by ring
    rw [e']
    rw [← hxD] at hmul
    linarith
  have hval : Real.logb 2 ((2 : ℝ) ^ N / (2 * (2 * D))) = (N : ℝ) - Real.logb 2 D - 2 := by
    rw [Real.logb_div hpow.ne' (mul_pos h2 (mul_pos h2 hD)).ne',
      Real.logb_mul h2.ne' (mul_pos h2 hD).ne', Real.logb_mul h2.ne' hD.ne',
      Real.logb_self_eq_one one_lt_two, logb_two_pow]
    ring
  rw [← hval]
  exact Real.logb_le_logb_of_le one_lt_two (div_pos hpow (mul_pos h2 (mul_pos h2 hD))) hle

/-- **Bits on the slow window.** The jitter code of `marks_per_slow_cycle` on the window
`slowWindow N F` has `m` marks with `N - logb 2 (N * F * (2 * σ + ε)) - 1 ≤ logb 2 m`,
provided `N * F * (2 * σ + ε) + 1 ≤ 2 ^ N / 2`. -/
theorem slow_cycle_code_bits {N : ℕ} (hN : 0 < N) {F σ ε : ℝ} (hF : 0 < F) (hσ : 0 < σ)
    (hε : 0 < ε) (hroom : (N : ℝ) * F * (2 * σ + ε) + 1 ≤ (2 : ℝ) ^ N / 2) :
    ∃ (m : ℕ) (marks : Fin m → ℝ), JitterCapacity.IsJitterCode (slowWindow N F) σ marks ∧
      (N : ℝ) - Real.logb 2 ((N : ℝ) * F * (2 * σ + ε)) - 1 ≤ Real.logb 2 (m : ℝ) := by
  obtain ⟨m, marks, hcode, hm⟩ := marks_per_slow_cycle hN hF hσ hε
  refine ⟨m, marks, hcode, ?_⟩
  have hD : 0 < (N : ℝ) * F * (2 * σ + ε) :=
    mul_pos (mul_pos (Nat.cast_pos.mpr hN) hF) (by linarith)
  rw [hm]
  exact bits_per_slow_cycle hD hroom

/-! ### 7. Closing theorem -/

/-- **What one measured cycle supports.** A unicyclic ring carries a common current `J`
with affinity `A = U.affinity`, in a bath at temperature `kT`. Then jointly:

1. a registrar whose heat is paid out of the cycle's dissipation (`hBudget`) writes fresh
   records at rate `r ≤ J * A / log 2`;
2. a linear flow model with unit cost `c` sustains exactly `⌊kT * J * A / c⌋₊` dimensions;
3. a smooth recorded `n × n` matrix product paid for out of the heat `kT * J * A * t`
   (`hQ`) has `n ≤ (2 * J * A * t / log 2) ^ (4 / 9)` under the rank hypothesis `rankLower`;
4. the same product has `n ≤ (2 * J * A * t / log 2) ^ (1 / 2)` with no rank hypothesis.

The supply in (2) is nonnegative by `ring_dissipation`, not by assumption. -/
theorem mechanism_supports {m : ℕ} (U : UnicyclicStator m) {π : ZMod m → ℝ} {J : ℝ}
    (hJ : U.HasRingCurrent π J) {bath : Landauer.ThermalBath}
    {Cell : Type*} [DecidableEq Cell] [Fintype Cell] (r : ℝ)
    (runs : ℝ → RecordPrice.FiniteRegistrarRun Cell bath)
    (hRate : ∀ t : ℝ, 0 < t → r * t ≤ (SteadyRegistrar.writes (runs t).ops : ℝ))
    (hUniformRuns : ∀ t : ℝ, 0 < t → (runs t).UniformCellReset)
    (hBudget : ∀ t : ℝ, 0 < t → (runs t).totalHeat ≤ bath.kT * J * U.affinity * t)
    {c : ℝ} (hc : 0 < c)
    {Mem : Type*} [DecidableEq Mem] [Fintype Mem] {n R : ℕ} (hn : 2 ≤ n)
    (rankLower : ∀ m : ℕ, 2 ≤ m → ((m : ℝ)) ^ (9 / 4 : ℝ) ≤ ((Whole.separatedRank ℝ m : ℕ) : ℝ))
    (C : PhysicalMatMulFloor.JetCircuit ℝ (Whole.Square n ℝ × Whole.Square n ℝ) R)
    (out : Fin R → Whole.Square n ℝ)
    (hcomp : ∀ A B, C.bilinearJet out A B = A * B)
    (rec : RecordPrice.PhysicalRecordSet Mem bath (Finset.univ : Finset (Fin R)))
    (hUniform : rec.run.UniformCellReset)
    {t : ℝ} (hQ : rec.run.totalHeat ≤ bath.kT * J * U.affinity * t) :
    r ≤ J * U.affinity / Real.log 2 ∧
    (linearFlow c hc.le).sustainableDimension (bath.kT * J * U.affinity) =
      ⌊bath.kT * J * U.affinity / c⌋₊ ∧
    (n : ℝ) ≤ (2 * J * U.affinity * t / Real.log 2) ^ (4 / 9 : ℝ) ∧
    (n : ℝ) ≤ (2 * J * U.affinity * t / Real.log 2) ^ (1 / 2 : ℝ) := by
  have hcancel : 2 * (bath.kT * J * U.affinity * t) / (bath.kT * Real.log 2) =
      2 * J * U.affinity * t / Real.log 2 := by
    have e : 2 * (bath.kT * J * U.affinity * t) = bath.kT * (2 * J * U.affinity * t) := by
      ring
    rw [e, mul_div_mul_left _ _ bath.kT_pos.ne']
  have h4 := matrix_side_le_of_heat_budget hn rankLower C out hcomp rec hUniform hQ
  have h4' := matrix_side_le_sqrt_of_heat_budget (le_trans (by norm_num) hn) C out hcomp rec
    hUniform hQ
  rw [hcancel] at h4 h4'
  exact ⟨record_rate_le_of_cycle_budget r runs hRate hUniformRuns hBudget,
    cycle_sustainableDimension hc bath.kT_pos (current_mul_affinity_nonneg U hJ), h4, h4'⟩

end

end Unification.MechanismBudgets
