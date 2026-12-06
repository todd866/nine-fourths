import Mathlib.Analysis.Convex.Basic
import Unification.TimeFromReversibleWhole
import Unification.RecordRequiresErasure
import Unification.RootNineFourths
import Unification.PhysicalMatMulFloor
import Unification.Interlock
import Unification.K41FromLedger

/-!
# Registration Count, Threshold Crossing, and the Active-Set Turbulence Floor

Upstream sits an infinitely dimensional reversible whole; downstream sits 4-dimensional spacetime;
the thermodynamics of the transition are regulated by the Landauer limit. An "event" is anything
that becomes a distinct fact in spacetime — not an assumed injection from algorithm channels into
memory cells (`PremiseP` / `cellOf_injective`).

Registration is **threshold crossing**: sometimes a detector gets tripped, other times a
subthreshold pulse goes straight through it (gravity waves pass through everything and only rarely
register). Subthreshold passage is reversible pass-through (injective on histories, no merge, zero
Landauer cost); a threshold crossing switches basin, merges prior histories, and pays at least
`k_B T ln 2` per merged bit.

## Contents

- **Section 0 (`ThresholdRegister`):** Finite register with basins separated by a barrier
  `barrier : WithTop ℝ`. Proves both directions (`step_injective_iff_subthreshold`,
  `runState_injective_iff_no_crossing`): subthreshold pulses stay within basin, keep history maps
  injective, and allow zero-heat reversible processes; superthreshold pulses switch basin, merge
  histories, export distinctions into `Omega`, and pay `≥ k_B T ln 2` per merged bit. Proves the
  registration count of a run equals the number of threshold crossings in bits
  (`threshold_run_regCount_eq_crossings`), with both extreme-barrier countermodels:
  `zeroBarrier_registers_every_pulse` (`barrier = 0`) and
  `infiniteBarrier_registers_none_gravity_wave` (`barrier = ⊤`).
- **Section 1 (`regCount` and Full Downstream State Space):** Defines the per-tick registration
  count `regCount W C t := log₂ |tickImage W C t|` (image of the tick's observation map on realized
  histories), proves `heat per tick ≥ k_B T ln 2 * mergesPerTick W C t` using
  `Unification.TimeFromReversibleWhole`, and proves that when the downstream state space is full
  (no native blanks), `mergesPerTick W C t ≥ regCount W C t` (both via `cutTime` saturation and
  via direct pigeonhole displacement on `M × D → M`).
- **Section 2 (Replacing `PremiseP` & Active-Set Turbulence Count `ActiveRegistrations`):**
  Proves `PremiseP` and `SimultaneousCutRun.cellOf_injective` are special cases of a lower bound
  on `regCount`, and replaces them with `ActiveRegistrations W C t Re D`: the cut's own active
  (threshold-crossing) cells `(k_d L)^D` per tick, where `k_d L = Re^(3 / (1 + D))` is **derived**
  from the self-consistent reset = active-transfer balance (`active_cutoff_balance_iff`), giving
  `c * Re^(3D / (1 + D))` and recovering `c * Re^(9/4)` at `D = 3` (via `K41FromLedger`).
  Advection/sweeping outside the active set is subthreshold pass-through. This count uses **no**
  attractor-dimension theory (the mainstream continuum-PDE attractor bound gives the same `9/4`
  number at `D = 3`, but it assumes molecular chaos, is conditional on 3D regularity, and is only
  an upper bound, so it is not independent evidence). Includes the 4D space-time corollary for one
  large-eddy turnover (`Re^(11/4)` at `D = 3`, and `Re^((2D+5)/(1+D)) > Re^(11/4)` for `D < 3`)
  and the exact multifractal Legendre criterion `α* < 9/4 ↔ ζ(9/4) > 3/4` from `α* + ζ(α*) = 3`.
- **Section 3 (`cut_clock_interlock_from_registration`):** Restates `cut_clock_interlock_from_ledger`
  with `PremiseP`, `SimultaneousCutRun.cellOf_injective`, and `Whole.resolvedVertex` removed, using
  `ActiveRegistrations` (both for general `D ∈ (0, 3]` and at `D = 3` from `CascadeCutoffLedger`).
- **Section 4 (Consistency Checks):**
  1. **Burgers check (`burgers_shock_registration_check`):** a 1D flow determined by `O(1)` shock
     parameters per tick has `Reg = O(1)` bits and pays `≥ k_B T ln 2 * O(1)` — the same rule,
     a different count.
  2. **Reversible (no-merge) cut check (`reversible_cut_no_merge_zero_heat`):** a reversible cut
     registers nothing new / merges nothing and contributes zero Landauer heat.
- **Section 5 (`ω` / Map-Territory Corollary):** Any process reproducing the flow's distinguishable
  downstream states has `Reg ≥ c * Re^(3D/(1+D))` (`c * Re^(9/4)` at `D = 3`) and pays the same
  Landauer floor; plus the honest general-`D` `ω` dichotomy (never assuming `ω = 9/4` to define
  the matrix side).
-/

namespace Unification.RegistrationCount

open Finset Filter Topology
open scoped BigOperators
open Unification.TimeFromReversibleWhole
open Unification.RecordRequiresErasure
open Unification.RootNineFourths
open Unification.PhysicalMatMulFloor
open Unification.Interlock
open Unification.K41FromLedger
open Unification.RecordMaintenanceCost
open Unification.LedgerOrbit
open Unification.MeasuredSpacetime
open Unification.BlackHole

noncomputable section

/-! ## Section 0: Threshold Register (Registration as Threshold Crossing) -/

section ThresholdRegisterSection

/-- An incoming pulse hitting a threshold register: amplitude `amp : ℝ`, target basin `target : B`
if the barrier is crossed, and a reversible within-basin perturbation `withinKick : Inner ≃ Inner`
applied when the pulse is subthreshold. -/
structure Pulse (B Inner : Type*) where
  /-- Coupling amplitude of the incoming pulse. -/
  amp : ℝ
  /-- Macroscopic basin selected if the pulse crosses the barrier. -/
  target : B
  /-- Reversible within-basin motion induced when the pulse stays below threshold. -/
  withinKick : Inner ≃ Inner

/-- A finite physical register whose macroscopic basins `B` are separated by a barrier
`barrier : WithTop ℝ`, with within-basin microstates `Inner` and per-basin attractor microstate
`attractor : B → Inner`.

- `barrier = 0`: zero barrier (every nonnegative pulse trips the register).
- `0 < barrier < ⊤`: physical threshold detector.
- `barrier = ⊤`: infinite barrier / arbitrarily weak coupling (e.g. gravity waves passing through
  matter without registering). -/
structure ThresholdRegister (B Inner : Type*)
    [Fintype B] [DecidableEq B] [Fintype Inner] [DecidableEq Inner] where
  /-- Energy/amplitude barrier separating distinct macroscopic basins (`⊤` = uncrossable). -/
  barrier : WithTop ℝ
  /-- Resting microstate to which the register relaxes upon crossing into a basin. -/
  attractor : B → Inner

namespace ThresholdRegister

variable {B Inner : Type*} [Fintype B] [DecidableEq B] [Fintype Inner] [DecidableEq Inner]

/-- A pulse crosses the register's threshold iff its amplitude meets or exceeds the barrier. -/
def crosses (R : ThresholdRegister B Inner) (p : Pulse B Inner) : Prop :=
  R.barrier ≤ (p.amp : WithTop ℝ)

/-- A pulse is subthreshold iff its amplitude lies strictly below the barrier. -/
def subthreshold (R : ThresholdRegister B Inner) (p : Pulse B Inner) : Prop :=
  (p.amp : WithTop ℝ) < R.barrier

theorem subthreshold_iff_not_crosses (R : ThresholdRegister B Inner) (p : Pulse B Inner) :
    R.subthreshold p ↔ ¬ R.crosses p :=
  lt_iff_not_ge

theorem crosses_iff_not_subthreshold (R : ThresholdRegister B Inner) (p : Pulse B Inner) :
    R.crosses p ↔ ¬ R.subthreshold p :=
  not_lt.symm

/-- One-step state update of a threshold register on `B × Inner`:
- If `R.crosses p`, the register switches into basin `p.target` and relaxes to `R.attractor p.target`
  (merging all prior states).
- Otherwise (subthreshold), the pulse passes through reversibly within the current basin via
  `p.withinKick`, leaving the basin unchanged. -/
def step (R : ThresholdRegister B Inner) (s : B × Inner) (p : Pulse B Inner) : B × Inner :=
  by
    classical
    exact if R.crosses p then (p.target, R.attractor p.target) else (s.1, p.withinKick s.2)

theorem step_of_crosses (R : ThresholdRegister B Inner) (s : B × Inner) {p : Pulse B Inner}
    (hp : R.crosses p) :
    R.step s p = (p.target, R.attractor p.target) := by
  classical
  simp [step, hp]

theorem step_of_subthreshold (R : ThresholdRegister B Inner) (s : B × Inner) {p : Pulse B Inner}
    (hp : R.subthreshold p) :
    R.step s p = (s.1, p.withinKick s.2) := by
  classical
  have hnc : ¬ R.crosses p := (R.subthreshold_iff_not_crosses p).mp hp
  simp [step, hnc]

/-- For a subthreshold pulse, the register's update is literally the within-basin bijection
`Equiv.prodCongr (Equiv.refl B) p.withinKick`. -/
def stepEquiv_of_subthreshold (R : ThresholdRegister B Inner) {p : Pulse B Inner}
    (_hp : R.subthreshold p) : (B × Inner) ≃ (B × Inner) :=
  Equiv.prodCongr (Equiv.refl B) p.withinKick

theorem stepEquiv_of_subthreshold_apply (R : ThresholdRegister B Inner) {p : Pulse B Inner}
    (hp : R.subthreshold p) (s : B × Inner) :
    R.stepEquiv_of_subthreshold hp s = R.step s p := by
  rw [R.step_of_subthreshold s hp]
  rfl

/-- Iterate `R.step` over a finite sequence of `T` pulses `ps : Fin T → Pulse B Inner`. -/
def runState (R : ThresholdRegister B Inner) :
    ∀ {T : ℕ}, (B × Inner) → (Fin T → Pulse B Inner) → (B × Inner)
  | 0, s, _ => s
  | _ + 1, s, ps => R.step (R.runState s (fun i => ps i.castSucc)) (ps (Fin.last _))

/-- Number of threshold crossings in a finite pulse run `ps : Fin T → Pulse B Inner`. -/
def crossingCount (R : ThresholdRegister B Inner) {T : ℕ} (ps : Fin T → Pulse B Inner) : ℕ :=
  by
    classical
    exact (Finset.univ.filter (fun i : Fin T => R.crosses (ps i))).card

theorem crossingCount_zero_iff (R : ThresholdRegister B Inner) {T : ℕ}
    (ps : Fin T → Pulse B Inner) :
    R.crossingCount ps = 0 ↔ ∀ i : Fin T, R.subthreshold (ps i) := by
  classical
  unfold crossingCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact ⟨fun h i => (R.subthreshold_iff_not_crosses (ps i)).mpr (h (Finset.mem_univ i)),
    fun h i _ => (R.subthreshold_iff_not_crosses (ps i)).mp (h i)⟩

theorem crossingCount_pos_iff (R : ThresholdRegister B Inner) {T : ℕ}
    (ps : Fin T → Pulse B Inner) :
    0 < R.crossingCount ps ↔ ∃ i : Fin T, R.crosses (ps i) := by
  classical
  unfold crossingCount
  rw [Finset.card_pos, Finset.filter_nonempty_iff]
  simp

/-- **Subthreshold reversible pass-through (forward direction):**
A pulse strictly below barrier leaves the basin invariant, acts bijectively (hence injectively) on
the register state, merges zero bits, and admits a zero-heat thermodynamic process (`heat = 0`)
for every prior distribution. -/
theorem subthreshold_reversible_pass_through
    (R : ThresholdRegister B Inner) {p : Pulse B Inner} (hp : R.subthreshold p)
    (bath : Landauer.ThermalBath) (q : Landauer.ProbDist (B × Inner)) :
    (∀ s : B × Inner, (R.step s p).1 = s.1) ∧
    Function.Bijective (fun s => R.step s p) ∧
    ∃ proc : Landauer.ThermodynamicProcess (Ω := B × Inner) bath,
      proc.initial = q ∧
      proc.final = q.mapEquiv (R.stepEquiv_of_subthreshold hp) ∧
      proc.heat = 0 := by
  have heq : (fun s => R.step s p) = (R.stepEquiv_of_subthreshold hp) := by
    funext s
    exact (R.stepEquiv_of_subthreshold_apply hp s).symm
  have hbij : Function.Bijective (fun s => R.step s p) := by
    rw [heq]
    exact (R.stepEquiv_of_subthreshold hp).bijective
  refine ⟨fun s => by rw [R.step_of_subthreshold s hp], hbij, ?_⟩
  refine ⟨{
    initial := q
    final := q.mapEquiv (R.stepEquiv_of_subthreshold hp)
    heat := 0
    second_law := by
      apply Landauer.second_law_of_heat_ge_entropy_drop
      rw [Landauer.shannonEntropy_mapEquiv, sub_self, mul_zero]
  }, rfl, rfl, rfl⟩

/-- Composing any injective history map `h : H → B × Inner` with a subthreshold pulse stays
injective (no history merge). -/
theorem subthreshold_preserves_history_injectivity
    (R : ThresholdRegister B Inner) {p : Pulse B Inner} (hp : R.subthreshold p)
    {H : Type*} (h : H → B × Inner) (hh : Function.Injective h) :
    Function.Injective (fun x => R.step (h x) p) := by
  have heq : (fun s => R.step s p) = (R.stepEquiv_of_subthreshold hp) := by
    funext s
    exact (R.stepEquiv_of_subthreshold_apply hp s).symm
  have hinj : Function.Injective (fun s => R.step s p) := by
    rw [heq]
    exact (R.stepEquiv_of_subthreshold hp).injective
  exact hinj.comp hh

/-- **Superthreshold crossing exports erased prior states to the unread whole:**
Under any globally reversible joint evolution `F : (Omega × (B × Inner)) ≃ (Omega × (B × Inner))`
realizing a superthreshold crossing on the register, all prior register states inject into `Omega`
(`TimeFromReversibleWhole.erased_goes_to_whole`). -/
theorem superthreshold_exports_to_whole
    (R : ThresholdRegister B Inner) {p : Pulse B Inner} (hp : R.crosses p)
    {Omega : Type*} (F : (Omega × (B × Inner)) ≃ (Omega × (B × Inner))) (w : Omega)
    (hFw : ∀ s : B × Inner, (F (w, s)).2 = R.step s p) :
    Function.Injective (fun s : B × Inner => (F (w, s)).1) := by
  have hconst : ∀ s : B × Inner, R.step s p = (p.target, R.attractor p.target) :=
    fun s => R.step_of_crosses s hp
  intro s a hEq
  by_contra hsne
  exact erased_goes_to_whole F hsne
    ((hFw s).trans ((hconst s).trans ((hconst a).symm.trans (hFw a).symm))) hEq

/-- **Superthreshold crossing merges histories and pays Landauer heat:**
When a pulse crosses the barrier on a nontrivial register (`2 ≤ |B × Inner|`):
1. The register switches into basin `p.target` and relaxes to `(p.target, R.attractor p.target)`;
2. The update is non-injective and admits no left inverse (merging all `|B × Inner|` prior states,
   at least `1` bit);
3. Every thermodynamic process taking the uniform prior on `B × Inner` to the post-crossing point
   mass dissipates heat at least `k_B T ln 2 * log₂ |B × Inner| ≥ k_B T ln 2`. -/
theorem superthreshold_merges_and_costs_landauer
    (R : ThresholdRegister B Inner) {p : Pulse B Inner} (hp : R.crosses p)
    (hCard : 2 ≤ Fintype.card (B × Inner)) :
    (∀ s : B × Inner, R.step s p = (p.target, R.attractor p.target) ∧ (R.step s p).1 = p.target) ∧
    (¬ Function.Injective (fun s => R.step s p) ∧
      ¬ ∃ inv : B × Inner → B × Inner, Function.LeftInverse inv (fun s => R.step s p)) ∧
    1 ≤ Real.logb 2 (Fintype.card (B × Inner) : ℝ) ∧
    (∀ (bath : Landauer.ThermalBath)
      (proc : Landauer.ThermodynamicProcess (Ω := B × Inner) bath),
      proc.initial = @Landauer.ProbDist.uniform (B × Inner) _ (Fintype.card_pos_iff.mp (by omega)) →
      proc.final = Landauer.ProbDist.pointMass (p.target, R.attractor p.target) →
      bath.kT * Real.log 2 * Real.logb 2 (Fintype.card (B × Inner) : ℝ) ≤ proc.heat ∧
      bath.kT * Real.log 2 ≤ proc.heat) := by
  have hconst : ∀ s : B × Inner, R.step s p = (p.target, R.attractor p.target) :=
    fun s => R.step_of_crosses s hp
  obtain ⟨s₁, s₂, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card (B × Inner))
  have hNotInj : ¬ Function.Injective (fun s => R.step s p) := by
    intro hInj
    exact hne (hInj ((hconst s₁).trans (hconst s₂).symm))
  have hlog1 : 1 ≤ Real.logb 2 (Fintype.card (B × Inner) : ℝ) :=
    RecordRequiresErasure.logb_card_ge_one hCard
  refine ⟨fun s => ⟨hconst s, by rw [hconst s]⟩,
    ⟨hNotInj, no_leftInverse_of_not_injective hNotInj⟩,
    hlog1, ?_⟩
  intro bath proc hInit hFinal
  let _ : Nonempty (B × Inner) := Fintype.card_pos_iff.mp (by omega)
  have hSecond := Landauer.heat_ge_of_second_law proc
  rw [hInit, hFinal, Landauer.shannonEntropy_uniform, Landauer.shannonEntropy_pointMass,
    sub_zero] at hSecond
  have hbits : bath.kT * Real.log 2 * Real.logb 2 (Fintype.card (B × Inner) : ℝ) ≤ proc.heat := by
    rw [RecordRequiresErasure.landauer_mul_logb_card_eq]
    exact hSecond
  have hlandPos : 0 ≤ bath.kT * Real.log 2 :=
    (mul_pos bath.kT_pos (Real.log_pos one_lt_two)).le
  have hge1 : bath.kT * Real.log 2 ≤
      bath.kT * Real.log 2 * Real.logb 2 (Fintype.card (B × Inner) : ℝ) := by
    simpa [mul_one] using mul_le_mul_of_nonneg_left hlog1 hlandPos
  exact ⟨hbits, hge1.trans hbits⟩

/-- **Exact two-way threshold dichotomy:**
On any nontrivial register (`2 ≤ |B × Inner|`), a pulse preserves injectivity on histories
**if and only if** it is subthreshold, and forces a history merge **if and only if** it crosses
the barrier. -/
theorem step_injective_iff_subthreshold
    (R : ThresholdRegister B Inner) (p : Pulse B Inner)
    (hCard : 2 ≤ Fintype.card (B × Inner)) :
    (Function.Injective (fun s => R.step s p) ↔ R.subthreshold p) ∧
    (¬ Function.Injective (fun s => R.step s p) ↔ R.crosses p) := by
  have h1 : Function.Injective (fun s => R.step s p) ↔ R.subthreshold p := by
    constructor
    · intro hInj
      rw [R.subthreshold_iff_not_crosses]
      intro hCross
      exact (R.superthreshold_merges_and_costs_landauer hCross hCard).2.1.1 hInj
    · intro hSub
      have heq : (fun s => R.step s p) = R.stepEquiv_of_subthreshold hSub := by
        funext s
        exact (R.stepEquiv_of_subthreshold_apply hSub s).symm
      rw [heq]
      exact (R.stepEquiv_of_subthreshold hSub).injective
  refine ⟨h1, ?_⟩
  rw [h1, R.subthreshold_iff_not_crosses, not_not]

/-- Helper: when every pulse in a run is subthreshold, `runState` is a basin-preserving bijection. -/
def runEquiv_of_all_subthreshold (R : ThresholdRegister B Inner) :
    ∀ {T : ℕ} (ps : Fin T → Pulse B Inner),
      (∀ i : Fin T, R.subthreshold (ps i)) → (B × Inner) ≃ (B × Inner)
  | 0, _, _ => Equiv.refl _
  | _ + 1, ps, hSub =>
      (R.runEquiv_of_all_subthreshold (fun i => ps i.castSucc) (fun i => hSub i.castSucc)).trans
        (R.stepEquiv_of_subthreshold (hSub (Fin.last _)))

theorem runEquiv_of_all_subthreshold_apply (R : ThresholdRegister B Inner) :
    ∀ {T : ℕ} (ps : Fin T → Pulse B Inner) (hSub : ∀ i : Fin T, R.subthreshold (ps i))
      (s : B × Inner),
      R.runEquiv_of_all_subthreshold ps hSub s = R.runState s ps
  | 0, _, _, _ => rfl
  | _ + 1, ps, hSub, s => by
      simp only [runEquiv_of_all_subthreshold, Equiv.trans_apply, runState]
      rw [R.runEquiv_of_all_subthreshold_apply (fun i => ps i.castSucc)
        (fun i => hSub i.castSucc) s,
        R.stepEquiv_of_subthreshold_apply (hSub (Fin.last _))]

/-- Helper: if at least one pulse in a run crosses the barrier, `runState` is constant (independent
of the initial state `s`). -/
theorem runState_const_of_exists_crosses (R : ThresholdRegister B Inner) :
    ∀ {T : ℕ} (ps : Fin T → Pulse B Inner),
      (∃ i : Fin T, R.crosses (ps i)) →
      ∃ s_out : B × Inner, ∀ s : B × Inner, R.runState s ps = s_out
  | 0, _, ⟨i, _⟩ => Fin.elim0 i
  | _ + 1, ps, ⟨i, hi⟩ => by
      by_cases hLast : R.crosses (ps (Fin.last _))
      · refine ⟨((ps (Fin.last _)).target, R.attractor (ps (Fin.last _)).target), fun s => ?_⟩
        simp only [runState]
        exact R.step_of_crosses _ hLast
      · have hiNe : i ≠ Fin.last _ := fun h => hLast (h ▸ hi)
        obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hiNe
        obtain ⟨s_prev, hprev⟩ :=
          R.runState_const_of_exists_crosses (fun k => ps k.castSucc) ⟨j, hi⟩
        refine ⟨R.step s_prev (ps (Fin.last _)), fun s => ?_⟩
        simp only [runState, hprev s]

/-- **Multi-pulse run dichotomy (both directions):**
Across a run `ps : Fin T → Pulse B Inner` on a nontrivial register (`2 ≤ |B × Inner|`):
1. The composite state map `s ↦ R.runState s ps` stays injective on histories **if and only if**
   `R.crossingCount ps = 0` (no threshold crossings);
2. When `R.crossingCount ps = 0`, the composite map is bijective, preserves the basin, and admits a
   zero-heat reversible thermodynamic process (`heat = 0`);
3. When `0 < R.crossingCount ps`, the composite map collapses all prior histories to a single state
   (non-injective, no left inverse) and forces Landauer heat `≥ k_B T ln 2`. -/
theorem runState_injective_iff_no_crossing
    (R : ThresholdRegister B Inner) {T : ℕ} (ps : Fin T → Pulse B Inner)
    (hCard : 2 ≤ Fintype.card (B × Inner)) :
    (Function.Injective (fun s => R.runState s ps) ↔ R.crossingCount ps = 0) ∧
    (R.crossingCount ps = 0 →
      ∀ (bath : Landauer.ThermalBath) (q : Landauer.ProbDist (B × Inner)),
        ∃ e : (B × Inner) ≃ (B × Inner),
          (∀ s, e s = R.runState s ps) ∧
          ∃ proc : Landauer.ThermodynamicProcess (Ω := B × Inner) bath,
            proc.initial = q ∧ proc.final = q.mapEquiv e ∧ proc.heat = 0) ∧
    (0 < R.crossingCount ps →
      ¬ Function.Injective (fun s => R.runState s ps) ∧
      ∃ s_out : B × Inner, (∀ s, R.runState s ps = s_out) ∧
        ∀ (bath : Landauer.ThermalBath)
          (proc : Landauer.ThermodynamicProcess (Ω := B × Inner) bath),
          proc.initial = @Landauer.ProbDist.uniform (B × Inner) _ (Fintype.card_pos_iff.mp (by omega)) →
          proc.final = Landauer.ProbDist.pointMass s_out →
          bath.kT * Real.log 2 ≤ proc.heat) := by
  have hConstOfPos : 0 < R.crossingCount ps →
      ∃ s_out : B × Inner, ∀ s, R.runState s ps = s_out := fun hpos =>
    R.runState_const_of_exists_crosses ps ((R.crossingCount_pos_iff ps).mp hpos)
  have hNotInjOfPos : 0 < R.crossingCount ps → ¬ Function.Injective (fun s => R.runState s ps) := by
    intro hpos hInj
    obtain ⟨s_out, hs⟩ := hConstOfPos hpos
    obtain ⟨s₁, s₂, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card (B × Inner))
    exact hne (hInj ((hs s₁).trans (hs s₂).symm))
  have hIff : Function.Injective (fun s => R.runState s ps) ↔ R.crossingCount ps = 0 := by
    constructor
    · intro hInj
      by_contra hne0
      exact hNotInjOfPos (Nat.pos_of_ne_zero hne0) hInj
    · intro h0
      have hSub := (R.crossingCount_zero_iff ps).mp h0
      have heq : (fun s => R.runState s ps) = R.runEquiv_of_all_subthreshold ps hSub := by
        funext s
        exact (R.runEquiv_of_all_subthreshold_apply ps hSub s).symm
      rw [heq]
      exact (R.runEquiv_of_all_subthreshold ps hSub).injective
  refine ⟨hIff, ?_, ?_⟩
  · intro h0 bath q
    have hSub := (R.crossingCount_zero_iff ps).mp h0
    let e := R.runEquiv_of_all_subthreshold ps hSub
    refine ⟨e, fun s => R.runEquiv_of_all_subthreshold_apply ps hSub s, {
      initial := q
      final := q.mapEquiv e
      heat := 0
      second_law := by
        apply Landauer.second_law_of_heat_ge_entropy_drop
        rw [Landauer.shannonEntropy_mapEquiv, sub_self, mul_zero]
    }, rfl, rfl, rfl⟩
  · intro hpos
    obtain ⟨s_out, hs⟩ := hConstOfPos hpos
    refine ⟨hNotInjOfPos hpos, s_out, hs, fun bath proc hInit hFinal => ?_⟩
    let _ : Nonempty (B × Inner) := Fintype.card_pos_iff.mp (by omega)
    have hSecond := Landauer.heat_ge_of_second_law proc
    rw [hInit, hFinal, Landauer.shannonEntropy_uniform, Landauer.shannonEntropy_pointMass,
      sub_zero] at hSecond
    have hlog1 : 1 ≤ Real.logb 2 (Fintype.card (B × Inner) : ℝ) :=
      RecordRequiresErasure.logb_card_ge_one hCard
    have hbits : bath.kT * Real.log 2 * Real.logb 2 (Fintype.card (B × Inner) : ℝ) ≤ proc.heat := by
      rw [RecordRequiresErasure.landauer_mul_logb_card_eq]
      exact hSecond
    have hlandPos : 0 ≤ bath.kT * Real.log 2 :=
      (mul_pos bath.kT_pos (Real.log_pos one_lt_two)).le
    have hge1 : bath.kT * Real.log 2 ≤
        bath.kT * Real.log 2 * Real.logb 2 (Fintype.card (B × Inner) : ℝ) := by
      simpa [mul_one] using mul_le_mul_of_nonneg_left hlog1 hlandPos
    exact hge1.trans hbits

/-- Downstream basin outcomes realizable by a run `ps : Fin T → Pulse B Inner` relative to baseline
basins `b₀ : Fin T → B`: subthreshold pulses leave the basin fixed at `b₀ i` (reversible
pass-through), while each threshold crossing can register any basin `b : B`. -/
def crossingOutcomes (R : ThresholdRegister B Inner) {T : ℕ}
    (b₀ : Fin T → B) (ps : Fin T → Pulse B Inner) : Set (Fin T → B) :=
  {f : Fin T → B | ∀ i : Fin T, ¬ R.crosses (ps i) → f i = b₀ i}

/-- **Registration count of a run = number of threshold crossings (in bits):**
For any run `ps : Fin T → Pulse B Inner`:
1. `|(crossingOutcomes R b₀ ps)| = |B| ^ (R.crossingCount ps)`;
2. `log₂ |(crossingOutcomes R b₀ ps)| = (R.crossingCount ps) * log₂ |B|` (when `0 < |B|`),
   and for binary basins (`|B| = 2`, e.g. `B = Bool`),
   **`log₂ |(crossingOutcomes R b₀ ps)| = (R.crossingCount ps : ℝ)`** bits;
3. If every threshold crossing resets a nontrivial register (`2 ≤ |B × Inner|`) from a uniform
   prior to its attractor, the summed Landauer heat across the run is at least
   `k_B T ln 2 * (R.crossingCount ps : ℝ) * log₂ |B × Inner| ≥ k_B T ln 2 * (R.crossingCount ps : ℝ)`. -/
theorem threshold_run_regCount_eq_crossings
    (R : ThresholdRegister B Inner) [Nonempty B] {T : ℕ}
    (b₀ : Fin T → B) (ps : Fin T → Pulse B Inner) :
    (R.crossingOutcomes b₀ ps).ncard = (Fintype.card B) ^ (R.crossingCount ps) ∧
    Real.logb 2 ((R.crossingOutcomes b₀ ps).ncard : ℝ) =
      (R.crossingCount ps : ℝ) * Real.logb 2 (Fintype.card B : ℝ) ∧
    (Fintype.card B = 2 →
      Real.logb 2 ((R.crossingOutcomes b₀ ps).ncard : ℝ) = (R.crossingCount ps : ℝ)) ∧
    (∀ (hCard : 2 ≤ Fintype.card (B × Inner)) (bath : Landauer.ThermalBath)
      (procs : Fin T → Landauer.ThermodynamicProcess (Ω := B × Inner) bath),
      (∀ i : Fin T, R.crosses (ps i) →
        (procs i).initial = @Landauer.ProbDist.uniform (B × Inner) _ (Fintype.card_pos_iff.mp (by omega)) ∧
        (procs i).final = Landauer.ProbDist.pointMass ((ps i).target, R.attractor (ps i).target)) →
      (∀ i : Fin T, ¬ R.crosses (ps i) → 0 ≤ (procs i).heat) →
      (R.crossingCount ps : ℝ) * (bath.kT * Real.log 2) ≤ ∑ i : Fin T, (procs i).heat) := by
  classical
  let A : Finset (Fin T) := Finset.univ.filter (fun i : Fin T => R.crosses (ps i))
  have hAcard : A.card = R.crossingCount ps := by
    unfold crossingCount
    congr 1
  -- Explicit bijection between `crossingOutcomes R b₀ ps` and `(i : A) → B`.
  let e : R.crossingOutcomes b₀ ps ≃ ((i : A) → B) :=
    { toFun := fun f i => f.1 i.1
      invFun := fun g =>
        ⟨fun i => if h : i ∈ A then g ⟨i, h⟩ else b₀ i, fun i hnc => by
          have hna : i ∉ A := by simp [A, hnc]
          simp [hna]⟩
      left_inv := fun f => by
        apply Subtype.ext
        funext i
        by_cases h : i ∈ A
        · simp [h]
        · have hnc : ¬ R.crosses (ps i) := by simpa [A] using h
          simp [h, f.2 i hnc]
      right_inv := fun g => by
        funext ⟨i, hi⟩
        simp [hi] }
  have hncard : (R.crossingOutcomes b₀ ps).ncard = (Fintype.card B) ^ (R.crossingCount ps) := by
    have hFin : (R.crossingOutcomes b₀ ps).Finite := Set.toFinite _
    rw [Set.ncard_eq_toFinset_card _ hFin, ← Fintype.card_coe]
    have h1 : Fintype.card (hFin.toFinset) = Fintype.card (R.crossingOutcomes b₀ ps) :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun x => by simp)
    rw [h1, Fintype.card_congr e]
    simp [hAcard]
  have hlog : Real.logb 2 ((R.crossingOutcomes b₀ ps).ncard : ℝ) =
      (R.crossingCount ps : ℝ) * Real.logb 2 (Fintype.card B : ℝ) := by
    rw [hncard, Nat.cast_pow, Real.logb_pow]
  refine ⟨hncard, hlog, fun hB2 => ?_, fun hCard bath procs hCrossProc hSubNonneg => ?_⟩
  · rw [hlog, hB2]
    norm_num [Real.logb_self_eq_one one_lt_two]
  · have hsum_ge : ∑ i ∈ A, (procs i).heat ≤ ∑ i : Fin T, (procs i).heat := by
      refine Finset.sum_le_univ_sum_of_nonneg fun i => ?_
      by_cases hc : R.crosses (ps i)
      · obtain ⟨hInit, hFinal⟩ := hCrossProc i hc
        have hL := (R.superthreshold_merges_and_costs_landauer hc hCard).2.2.2
          bath (procs i) hInit hFinal
        have hpos : 0 ≤ bath.kT * Real.log 2 :=
          (mul_pos bath.kT_pos (Real.log_pos one_lt_two)).le
        exact hpos.trans hL.2
      · exact hSubNonneg i hc
    have hAheat : (A.card : ℝ) * (bath.kT * Real.log 2) ≤ ∑ i ∈ A, (procs i).heat := by
      calc
        (A.card : ℝ) * (bath.kT * Real.log 2)
            = ∑ _i ∈ A, bath.kT * Real.log 2 := by simp
        _ ≤ ∑ i ∈ A, (procs i).heat := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hc : R.crosses (ps i) := (Finset.mem_filter.mp hi).2
            obtain ⟨hInit, hFinal⟩ := hCrossProc i hc
            exact ((R.superthreshold_merges_and_costs_landauer hc hCard).2.2.2
              bath (procs i) hInit hFinal).2
    rw [← hAcard]
    exact hAheat.trans hsum_ge

/-- Zero-barrier register (`barrier = 0`): every nonnegative pulse crosses the threshold. -/
def zeroBarrierRegister (attractor : B → Inner) : ThresholdRegister B Inner where
  barrier := (0 : ℝ)
  attractor := attractor

/-- Infinite-barrier register (`barrier = ⊤`): no finite-amplitude pulse ever crosses the
threshold (gravity-wave-like weak coupling: every pulse passes through reversibly). -/
def infiniteBarrierRegister (attractor : B → Inner) : ThresholdRegister B Inner where
  barrier := ⊤
  attractor := attractor

/-- **Countermodel 0a (Zero barrier registers every pulse):**
With `barrier = 0` on binary basins (`B = Bool`), every nonnegative pulse (`0 ≤ (ps i).amp`)
crosses the threshold: `crossingCount = T`, registration count is `(T : ℝ)` bits, every individual
pulse merges histories, and any resetting thermodynamic run pays at least `T * (k_B T ln 2)`. -/
theorem zeroBarrier_registers_every_pulse {Inner : Type*} [Fintype Inner] [DecidableEq Inner]
    [Nonempty Inner] (attractor : Bool → Inner) {T : ℕ}
    (b₀ : Fin T → Bool) (ps : Fin T → Pulse Bool Inner)
    (hNonneg : ∀ i : Fin T, 0 ≤ (ps i).amp) :
    let R := zeroBarrierRegister attractor
    (∀ i : Fin T, R.crosses (ps i)) ∧
    R.crossingCount ps = T ∧
    Real.logb 2 ((R.crossingOutcomes b₀ ps).ncard : ℝ) = (T : ℝ) ∧
    (∀ i : Fin T, ¬ Function.Injective (fun s => R.step s (ps i))) := by
  classical
  dsimp only
  let R := zeroBarrierRegister attractor
  have hAll : ∀ i : Fin T, R.crosses (ps i) := fun i => by
    unfold crosses R zeroBarrierRegister
    exact WithTop.coe_le_coe.mpr (hNonneg i)
  have hCount : R.crossingCount ps = T := by
    unfold crossingCount
    have hfilt : Finset.univ.filter (fun i : Fin T => R.crosses (ps i)) = Finset.univ := by
      ext i
      simp [hAll i]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  have hCard : 2 ≤ Fintype.card (Bool × Inner) := by
    rw [Fintype.card_prod, Fintype.card_bool]
    have hI : 1 ≤ Fintype.card Inner := Fintype.card_pos
    omega
  have hReg := (R.threshold_run_regCount_eq_crossings b₀ ps).2.2.1 Fintype.card_bool
  rw [hCount] at hReg
  refine ⟨hAll, hCount, hReg, fun i => ?_⟩
  exact (R.superthreshold_merges_and_costs_landauer (hAll i) hCard).2.1.1

/-- **Countermodel 0b (Infinite barrier registers none — gravity-wave pass-through):**
With `barrier = ⊤` on binary basins (`B = Bool`), NO real-amplitude pulse ever crosses the barrier:
`crossingCount = 0`, registration count is `0` bits, the composite state map `runState R · ps`
remains bijective/injective on all histories, and the entire run admits a zero-heat reversible
thermodynamic process (`heat = 0`). -/
theorem infiniteBarrier_registers_none_gravity_wave {Inner : Type*} [Fintype Inner]
    [DecidableEq Inner] [Nonempty Inner] (attractor : Bool → Inner) {T : ℕ}
    (b₀ : Fin T → Bool) (ps : Fin T → Pulse Bool Inner)
    (bath : Landauer.ThermalBath) (q : Landauer.ProbDist (Bool × Inner)) :
    let R := infiniteBarrierRegister attractor
    (∀ i : Fin T, R.subthreshold (ps i) ∧ ¬ R.crosses (ps i)) ∧
    R.crossingCount ps = 0 ∧
    Real.logb 2 ((R.crossingOutcomes b₀ ps).ncard : ℝ) = 0 ∧
    Function.Injective (fun s => R.runState s ps) ∧
    ∃ e : (Bool × Inner) ≃ (Bool × Inner),
      (∀ s, e s = R.runState s ps) ∧
      ∃ proc : Landauer.ThermodynamicProcess (Ω := Bool × Inner) bath,
        proc.initial = q ∧ proc.final = q.mapEquiv e ∧ proc.heat = 0 := by
  dsimp only
  let R := infiniteBarrierRegister attractor
  have hAllSub : ∀ i : Fin T, R.subthreshold (ps i) := fun i => by
    unfold subthreshold R infiniteBarrierRegister
    exact WithTop.coe_lt_top (ps i).amp
  have hAllNotCross : ∀ i : Fin T, ¬ R.crosses (ps i) := fun i =>
    (R.subthreshold_iff_not_crosses (ps i)).mp (hAllSub i)
  have hCount : R.crossingCount ps = 0 := (R.crossingCount_zero_iff ps).mpr hAllSub
  have hCard : 2 ≤ Fintype.card (Bool × Inner) := by
    rw [Fintype.card_prod, Fintype.card_bool]
    have hI : 1 ≤ Fintype.card Inner := Fintype.card_pos
    omega
  have hReg := (R.threshold_run_regCount_eq_crossings b₀ ps).2.2.1 Fintype.card_bool
  rw [hCount, Nat.cast_zero] at hReg
  have hDich := R.runState_injective_iff_no_crossing ps hCard
  refine ⟨fun i => ⟨hAllSub i, hAllNotCross i⟩, hCount, hReg, hDich.1.mpr hCount,
    hDich.2.1 hCount bath q⟩

end ThresholdRegister

end ThresholdRegisterSection

/-! ## Section 1: Registration Count per Tick (`regCount`) & Full Downstream Space -/

section RegistrationCountSection

variable {Omega O M : Type*} [Fintype M]

/-- The tick-`t` observation map acting on realized length-`(t + 1)` histories: reads out the new
downstream fact registered at tick `t`. -/
def tickObsMap {t : ℕ} (h : Fin (t + 1) → O) : O :=
  h (Fin.last t)

/-- The set of distinguishable downstream (spacetime) states produced by tick `t`:
the image of `tickObsMap` on `realizedHistories W C (t + 1)`. -/
def tickImage (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) (t : ℕ) : Set O :=
  tickObsMap '' realizedHistories W C (t + 1)

/-- `tickImage W C t` is literally the range of the tick-`t` observation map `w ↦ C.obs (W.T^[t] w)`
on the reversible whole `Omega`. -/
theorem tickImage_eq_range (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) (t : ℕ) :
    tickImage W C t = Set.range (fun w : Omega => C.obs (W.T^[t] w)) := by
  ext o
  constructor
  · rintro ⟨h, ⟨w, rfl⟩, rfl⟩
    exact ⟨w, rfl⟩
  · rintro ⟨w, rfl⟩
    exact ⟨history W C (t + 1) w, ⟨w, rfl⟩, rfl⟩

/-- **Registration count per tick `Reg(t)`:**
`log₂` of the number of distinguishable downstream (spacetime) states produced at tick `t`, i.e.,
`log₂ |image of the tick's observation map on realized histories|`. -/
def regCount (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) (t : ℕ) : ℝ :=
  Real.logb 2 ((tickImage W C t).ncard : ℝ)

/-- Forced merged bits during tick `t → t + 1`: the single-tick increment of `cutTime`. -/
def mergesPerTick (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) (t : ℕ) : ℝ :=
  cutTime W C (t + 1) - cutTime W C t

theorem regCount_nonneg (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) (t : ℕ)
    (hFin : (tickImage W C t).Finite) (hNe : (tickImage W C t).Nonempty) :
    0 ≤ regCount W C t := by
  unfold regCount
  have h1 : 1 ≤ (tickImage W C t).ncard :=
    Nat.succ_le_of_lt ((Set.ncard_pos hFin).mpr hNe)
  exact Real.logb_nonneg one_lt_two (by exact_mod_cast h1)

theorem mergesPerTick_nonneg [Nonempty M] (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (hFin : FiniteStepHistories W C) (t : ℕ) :
    0 ≤ mergesPerTick W C t := by
  unfold mergesPerTick
  exact sub_nonneg.mpr (cutTime_mono W C hFin (Nat.le_succ t))

/-- Explicit per-tick thermodynamic bridge connecting the forced merges `mergesPerTick W C t` in
tick `t → t + 1` to bit erasure in a single-tick `RecordPrice.FiniteRegistrarRun`. -/
structure TickThermodynamicBridge
    (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) (t : ℕ)
    (Cell : Type*) [DecidableEq Cell] [Fintype Cell]
    (bath : Landauer.ThermalBath) where
  /-- Registrar run implementing the cut's update during tick `t → t + 1`. -/
  tickRun : RecordPrice.FiniteRegistrarRun Cell bath
  /-- Physical bridge: forced merges in tick `t` erase at least `mergesPerTick W C t` bits. -/
  merges_le_erasedBits : mergesPerTick W C t ≤ tickRun.erasedBits

/-- **Landauer heat per tick from forced merges (using `TimeFromReversibleWhole`):**
1. For a per-tick registrar bridge `tickBridge`, both `tickRun.resetHeat` and `tickRun.totalHeat`
   are at least `k_B T ln 2 * mergesPerTick W C t`;
2. For a cumulative `CutThermodynamicBridge` `bridge`, `(bridge.run (t + 1)).totalHeat` is at
   least `k_B T ln 2 * mergesPerTick W C t` (directly via `landauer_per_merge`). -/
theorem heat_per_tick_ge_landauer_merges
    {Cell : Type*} [DecidableEq Cell] [Fintype Cell]
    {bath : Landauer.ThermalBath}
    (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) (t : ℕ) :
    (∀ tickBridge : TickThermodynamicBridge W C t Cell bath,
      bath.kT * Real.log 2 * mergesPerTick W C t ≤ tickBridge.tickRun.resetHeat ∧
      bath.kT * Real.log 2 * mergesPerTick W C t ≤ tickBridge.tickRun.totalHeat) ∧
    (∀ bridge : CutThermodynamicBridge W C Cell bath,
      bath.kT * Real.log 2 * mergesPerTick W C t ≤ (bridge.run (t + 1)).resetHeat ∧
      bath.kT * Real.log 2 * mergesPerTick W C t ≤ (bridge.run (t + 1)).totalHeat) := by
  have hlandPos : 0 ≤ bath.kT * Real.log 2 :=
    (mul_pos bath.kT_pos (Real.log_pos one_lt_two)).le
  refine ⟨fun tb => landauer_of_merged_bits tb.tickRun tb.merges_le_erasedBits, fun bridge => ?_⟩
  have hnonneg : 0 ≤ cutTime W C t := cutTime_nonneg W C t
  have hsub : mergesPerTick W C t ≤ cutTime W C (t + 1) := by
    unfold mergesPerTick
    linarith
  have hL := landauer_per_merge W C bridge (t + 1)
  exact ⟨(mul_le_mul_of_nonneg_left hsub hlandPos).trans hL.1,
    (mul_le_mul_of_nonneg_left hsub hlandPos).trans hL.2.1⟩

/-- Upper bound on one-step history branching in terms of `tickImage W C t` (without requiring
`[Fintype O]`, needing only `FiniteStepHistories W C`). -/
theorem histCount_succ_le_mul_tickImage (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (t : ℕ) (hFinT : (realizedHistories W C t).Finite)
    (hFinImg : (tickImage W C t).Finite) :
    histCount W C (t + 1) ≤ histCount W C t * (tickImage W C t).ncard := by
  let splitLast : (Fin (t + 1) → O) → (Fin t → O) × O :=
    fun h => (prefixHistory h, tickObsMap h)
  have hSplitInj : Function.Injective splitLast := by
    intro h₁ h₂ heq
    have hpre : prefixHistory h₁ = prefixHistory h₂ := congrArg Prod.fst heq
    have hlast : h₁ (Fin.last t) = h₂ (Fin.last t) := congrArg Prod.snd heq
    ext i
    refine Fin.lastCases hlast (fun j => congrFun hpre j) i
  have hSub : splitLast '' realizedHistories W C (t + 1) ⊆
      realizedHistories W C t ×ˢ tickImage W C t := by
    rintro _ ⟨h, ⟨w, rfl⟩, rfl⟩
    exact ⟨⟨w, rfl⟩, ⟨history W C (t + 1) w, ⟨w, rfl⟩, rfl⟩⟩
  unfold histCount
  calc
    (realizedHistories W C (t + 1)).ncard
        = (splitLast '' realizedHistories W C (t + 1)).ncard :=
          (Set.ncard_image_of_injective _ hSplitInj).symm
    _ ≤ (realizedHistories W C t ×ˢ tickImage W C t).ncard :=
          Set.ncard_le_ncard hSub (hFinT.prod hFinImg)
    _ = (realizedHistories W C t).ncard * (tickImage W C t).ncard :=
          Set.ncard_prod

/-- **Full downstream state space (no native blanks) forces `mergesPerTick ≥ regCount`:**
When the cut's finite memory `M` is saturated (`Fintype.card M ≤ histCount W C t`, no spare blank
slots) and every realized prior history extends by every distinguishable tick outcome in
`tickImage W C t`:
1. `histCount W C (t + 1) = histCount W C t * (tickImage W C t).ncard`,
2. `mergesPerTick W C t = regCount W C t` (in particular `regCount W C t ≤ mergesPerTick W C t`),
3. Every thermodynamic bridge pays at least `k_B T ln 2 * regCount W C t` per tick. -/
theorem full_downstream_merges_ge_regCount [Nonempty M]
    (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) {t : ℕ}
    (hFinT : (realizedHistories W C t).Finite)
    (hFinS : (realizedHistories W C (t + 1)).Finite)
    (hCap : Fintype.card M ≤ histCount W C t)
    (hFreshImage : ∀ h ∈ realizedHistories W C t, ∀ o ∈ tickImage W C t,
      ∃ w : Omega, history W C t w = h ∧ C.obs (W.T^[t] w) = o) :
    histCount W C (t + 1) = histCount W C t * (tickImage W C t).ncard ∧
    mergesPerTick W C t = regCount W C t ∧
    regCount W C t ≤ mergesPerTick W C t := by
  classical
  have hFinImg : (tickImage W C t).Finite := hFinS.image tickObsMap
  have hUpper : histCount W C (t + 1) ≤ histCount W C t * (tickImage W C t).ncard :=
    histCount_succ_le_mul_tickImage W C t hFinT hFinImg
  let ext : realizedHistories W C t × tickImage W C t → (Fin (t + 1) → O) :=
    fun p => history W C (t + 1) (hFreshImage p.1.1 p.1.2 p.2.1 p.2.2).choose
  have hExtPre : ∀ p, prefixHistory (ext p) = p.1.1 := fun p => by
    dsimp [ext]
    rw [prefixHistory_history]
    exact (hFreshImage p.1.1 p.1.2 p.2.1 p.2.2).choose_spec.1
  have hExtLast : ∀ p, ext p (Fin.last t) = p.2.1 := fun p => by
    dsimp [ext, history]
    simpa [Fin.val_last] using (hFreshImage p.1.1 p.1.2 p.2.1 p.2.2).choose_spec.2
  have hExtInj : Function.Injective ext := by
    intro p₁ p₂ heq
    have h1 : p₁.1.1 = p₂.1.1 := by rw [← hExtPre p₁, ← hExtPre p₂, heq]
    have h2 : p₁.2.1 = p₂.2.1 := by rw [← hExtLast p₁, ← hExtLast p₂, heq]
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  have hSub : Set.range ext ⊆ realizedHistories W C (t + 1) := by
    rintro _ ⟨p, rfl⟩
    exact ⟨(hFreshImage p.1.1 p.1.2 p.2.1 p.2.2).choose, rfl⟩
  have hLower : histCount W C t * (tickImage W C t).ncard ≤ histCount W C (t + 1) := by
    let _ : Fintype (realizedHistories W C t) := hFinT.fintype
    let _ : Fintype (tickImage W C t) := hFinImg.fintype
    have hcard_dom :
        (Set.univ : Set (realizedHistories W C t × tickImage W C t)).ncard =
          histCount W C t * (tickImage W C t).ncard := by
      rw [Set.ncard_univ, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      have hc1 : Fintype.card (realizedHistories W C t) = histCount W C t := by
        unfold histCount
        rw [Set.ncard_eq_toFinset_card _ hFinT, ← Fintype.card_coe]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => by simp)
      have hc2 : Fintype.card (tickImage W C t) = (tickImage W C t).ncard := by
        rw [Set.ncard_eq_toFinset_card _ hFinImg, ← Fintype.card_coe]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => by simp)
      rw [hc1, hc2]
    have hrange :
        (Set.range ext).ncard =
          (Set.univ : Set (realizedHistories W C t × tickImage W C t)).ncard := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hExtInj]
    calc
      histCount W C t * (tickImage W C t).ncard
          = (Set.range ext).ncard := by rw [hrange, hcard_dom]
      _ ≤ (realizedHistories W C (t + 1)).ncard := Set.ncard_le_ncard hSub hFinS
      _ = histCount W C (t + 1) := rfl
  have hCountEq : histCount W C (t + 1) = histCount W C t * (tickImage W C t).ncard :=
    le_antisymm hUpper hLower
  have hMpos : 0 < Fintype.card M := Fintype.card_pos
  have hTpos : 0 < histCount W C t := lt_of_lt_of_le hMpos hCap
  have hNeT : (realizedHistories W C t).Nonempty := (Set.ncard_pos hFinT).mp hTpos
  obtain ⟨_, ⟨w₀, rfl⟩⟩ := hNeT
  have hNeImg : (tickImage W C t).Nonempty := ⟨C.obs (W.T^[t] w₀), ⟨history W C (t + 1) w₀, ⟨w₀, rfl⟩, rfl⟩⟩
  have hImgPos : 0 < (tickImage W C t).ncard := (Set.ncard_pos hFinImg).mpr hNeImg
  have hM_le_T : (Fintype.card M : ℝ) ≤ (histCount W C t : ℝ) := by exact_mod_cast hCap
  have hM_posR : (0 : ℝ) < (Fintype.card M : ℝ) := by exact_mod_cast hMpos
  have hT_posR : (0 : ℝ) < (histCount W C t : ℝ) := by exact_mod_cast hTpos
  have hImg_posR : (0 : ℝ) < ((tickImage W C t).ncard : ℝ) := by exact_mod_cast hImgPos
  have hlog_ge_t : 0 ≤ mergedBitsLower W C t := by
    unfold mergedBitsLower
    have hle := Real.logb_le_logb_of_le one_lt_two hM_posR hM_le_T
    linarith
  have hCapS : Fintype.card M ≤ histCount W C (t + 1) := by
    rw [hCountEq]
    exact hCap.trans (Nat.le_mul_of_pos_right _ hImgPos)
  have hM_le_S : (Fintype.card M : ℝ) ≤ (histCount W C (t + 1) : ℝ) := by exact_mod_cast hCapS
  have hlog_ge_s : 0 ≤ mergedBitsLower W C (t + 1) := by
    unfold mergedBitsLower
    have hle := Real.logb_le_logb_of_le one_lt_two hM_posR hM_le_S
    linarith
  have hEq : mergesPerTick W C t = regCount W C t := by
    unfold mergesPerTick cutTime regCount
    rw [max_eq_right hlog_ge_s, max_eq_right hlog_ge_t]
    unfold mergedBitsLower
    rw [hCountEq, Nat.cast_mul, Real.logb_mul hT_posR.ne' hImg_posR.ne']
    ring
  exact ⟨hCountEq, hEq, hEq.ge⟩

/-- **Direct single-tick displacement theorem (no native blanks in `M`):**
When the finite downstream state space `M` is full (every state in `M` is already occupied, no
native blanks) and a tick produces a nonempty finite set `D : Finset O` of distinguishable
downstream facts (`Reg = log₂ |D|`):
1. For **any** update map `u : M × O → M`, pigeonhole (`exists_merged_fiber_logb_ge`) forces some
   post-tick state `m' : M` to merge a fiber of `(prior, fact)` pairs of size `k > 0` with
   `log₂ |D| ≤ log₂ k` (each new distinguishable fact displaces an alternative);
2. For **any** `Landauer.ThermodynamicProcess` compressing the uniform distribution on `M × D` to
   entropy `≤ log |M|` (`landauer_per_merge_process`), heat is at least `k_B T ln 2 * log₂ |D|`. -/
theorem full_downstream_displacement_pigeonhole [DecidableEq M] [Nonempty M]
    [Fintype O] [DecidableEq O] (D : Finset O) (hD : D.Nonempty) :
    (∀ u : M × O → M,
      let S := (Finset.univ : Finset M) ×ˢ D
      ∃ m' : M,
        0 < (S.filter (fun p => u p = m')).card ∧
        Real.logb 2 (D.card : ℝ) ≤ Real.logb 2 ((S.filter (fun p => u p = m')).card : ℝ)) ∧
    (∀ (bath : Landauer.ThermalBath)
      (proc : Landauer.ThermodynamicProcess (Ω := M × O) bath),
      let S := (Finset.univ : Finset M) ×ˢ D
      proc.initial = Landauer.ProbDist.uniformOn S (Finset.univ_nonempty.product hD) →
      Landauer.shannonEntropy proc.final ≤ Real.log (Fintype.card M : ℝ) →
      bath.kT * Real.log 2 * Real.logb 2 (D.card : ℝ) ≤ proc.heat) := by
  let S : Finset (M × O) := (Finset.univ : Finset M) ×ˢ D
  have hScard : S.card = Fintype.card M * D.card := by
    simp [S, Finset.card_product]
  have hMpos : (0 : ℝ) < (Fintype.card M : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hDpos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hD.card_pos
  have hSpos : 0 < S.card := by
    rw [hScard]
    exact Nat.mul_pos Fintype.card_pos hD.card_pos
  have hlogSub : Real.logb 2 (S.card : ℝ) - Real.logb 2 (Fintype.card M : ℝ) =
      Real.logb 2 (D.card : ℝ) := by
    rw [hScard, Nat.cast_mul, Real.logb_mul hMpos.ne' hDpos.ne']
    ring
  refine ⟨fun u => ?_, fun bath proc hInit hFinal => ?_⟩
  · obtain ⟨m', hfibPos, hlog⟩ := exists_merged_fiber_logb_ge S hSpos u
    rw [hlogSub] at hlog
    exact ⟨m', hfibPos, hlog⟩
  · have hL := landauer_per_merge_process (M := M) proc S (Finset.univ_nonempty.product hD)
      hInit hFinal
    rwa [hlogSub] at hL

end RegistrationCountSection

/-! ## Section 2: Replacing `PremiseP` & Active-Set Turbulence Count (`ActiveRegistrations Re D`) -/

section ReplacePremisePAndActiveCount

/-- **`PremiseP` is a special case of `regCount`:**
If a faithful bilinear algorithm `alg` with `m = |ι|` scalar product channels satisfies
`RootNineFourths.PremiseP alg record` (injective event map into `record`), and binary patterns on
`record` inject into `tickImage W C t`, then `|ι| ≤ |record| ≤ regCount W C t`. Thus the theorem
chain needs only a lower bound on `regCount`, never the channel-to-cell injection itself. -/
theorem premiseP_implies_regCount_ge
    {K : Type*} [CommRing K]
    {A B C_out : Type*}
    [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B]
    [AddCommGroup C_out] [Module K C_out]
    {law : A → B → C_out} {ι : Type} [Fintype ι]
    {alg : BilinearAlg K law ι} {Cell : Type*} {record : Registration.Record Cell}
    (P : PremiseP alg record)
    {Omega O M : Type*} [Fintype M]
    (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) (t : ℕ)
    (hFin : (tickImage W C t).Finite)
    (emb : ({c : Cell // c ∈ record} → Bool) → O)
    (hEmbInj : Function.Injective emb)
    (hEmbMem : ∀ x, emb x ∈ tickImage W C t) :
    (Fintype.card ι : ℝ) ≤ (record.card : ℝ) ∧
    (record.card : ℝ) ≤ regCount W C t ∧
    (Fintype.card ι : ℝ) ≤ regCount W C t := by
  classical
  have hPcard : (Fintype.card ι : ℝ) ≤ (record.card : ℝ) := Nat.cast_le.mpr P.card_le
  have hSub : Set.range emb ⊆ tickImage W C t := by
    rintro _ ⟨x, rfl⟩
    exact hEmbMem x
  have hCardPow : 2 ^ record.card ≤ (tickImage W C t).ncard := by
    have hdom : (Set.range emb).ncard = 2 ^ record.card := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hEmbInj, Set.ncard_univ,
        Nat.card_eq_fintype_card]
      simp [Fintype.card_bool]
    rw [← hdom]
    exact Set.ncard_le_ncard hSub hFin
  have hPowPos : (0 : ℝ) < (2 : ℝ) ^ record.card := by positivity
  have hPowLe : (2 : ℝ) ^ record.card ≤ ((tickImage W C t).ncard : ℝ) := by exact_mod_cast hCardPow
  have hLog : (record.card : ℝ) ≤ regCount W C t := by
    unfold regCount
    have h := Real.logb_le_logb_of_le one_lt_two hPowPos hPowLe
    rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h
  exact ⟨hPcard, hLog, hPcard.trans hLog⟩

/-- **`SimultaneousCutRun.cellOf_injective` is also a special case of `regCount`:**
When `m` channels occupy distinct cells (`simCut.cellOf_injective`) and all `2^m` binary states on
`tickCells simCut` are realized in `tickImage W C t`, we get `(m : ℝ) ≤ regCount W C t`. -/
theorem simultaneousCutRun_implies_regCount_ge
    {Mem Src : Type*} [DecidableEq Mem] [Fintype Mem] [Fintype Src]
    {bath : Landauer.ThermalBath} {m : ℕ}
    (simCut : SimultaneousCutRun Mem Src bath m)
    {Omega O M : Type*} [Fintype M]
    (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) (t : ℕ)
    (hFin : (tickImage W C t).Finite)
    (emb : ({c : Mem // c ∈ tickCells simCut} → Bool) → O)
    (hEmbInj : Function.Injective emb)
    (hEmbMem : ∀ x, emb x ∈ tickImage W C t) :
    (m : ℝ) ≤ regCount W C t := by
  have hSub : Set.range emb ⊆ tickImage W C t := by
    rintro _ ⟨x, rfl⟩
    exact hEmbMem x
  have hCardPow : 2 ^ m ≤ (tickImage W C t).ncard := by
    have hdom : (Set.range emb).ncard = 2 ^ m := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hEmbInj, Set.ncard_univ,
        Nat.card_eq_fintype_card]
      simp [Fintype.card_bool, tickCells_card simCut]
    rw [← hdom]
    exact Set.ncard_le_ncard hSub hFin
  have hPowPos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hPowLe : (2 : ℝ) ^ m ≤ ((tickImage W C t).ncard : ℝ) := by exact_mod_cast hCardPow
  unfold regCount
  have h := Real.logb_le_logb_of_le one_lt_two hPowPos hPowLe
  rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h

/-- **Strict generality over `PremiseP` / `cellOf_injective`:**
For any `N : ℕ`, a reversible shift observing an abstract downstream state space `Fin (2 ^ N)` has
`regCount W C t = (N : ℝ)` without assuming any bilinear algorithm, `PremiseP`, or cell injection. -/
theorem regCount_eq_without_injection (N t : ℕ) :
    let O := Fin (2 ^ N)
    let W : ReversibleWhole (ℤ → O) := movingSurfaceWhole O
    let C : FiniteCut (ℤ → O) O Unit := { obs := fun ω => ω 0, u := fun _ _ => () }
    regCount W C t = (N : ℝ) := by
  intro O W C
  have hImg : tickImage W C t = Set.univ := by
    rw [tickImage_eq_range]
    ext o
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    refine ⟨W.T.symm^[t] (fun _ => o), ?_⟩
    rw [(whole_has_two_sided_inverse W t).2]
  unfold regCount
  rw [hImg, Set.ncard_univ, Nat.card_eq_fintype_card]
  simp [O, Real.logb_pow]

/-! ### Section 2b: Self-Consistent Active-Set Cascade (`D ∈ (0, 3]`, Recovering `9/4` at `D = 3`) -/

/-- **Self-consistent active-eddy amplitude and transfer rate (β-model on active support `D`):**
In 3D ambient space, when active threshold-crossing cells at wavenumber `k` occupy active volume
fraction `f = (k L)^(D - 3)` (`0 < D ≤ 3`), local quadratic turnover time is `τ = 1 / (k u)`, and
constant ledger energy flux (no shell storage) satisfies `f * u² / τ = U³ / L`:
1. `u = U * (k L)^((2 - D) / 3)` (recovering `u = U (k L)^(-1/3)` at `D = 3`),
2. `1 / τ = (U / L) * (k L)^((5 - D) / 3)` (recovering `(U / L) (k L)^(2/3)` at `D = 3`). -/
theorem active_eddy_laws {U L k u τ D : ℝ}
    (hU : 0 < U) (hL : 0 < L) (hk : 0 < k) (hu : 0 < u) (_hτ_pos : 0 < τ)
    (hτ : τ = 1 / (k * u))
    (hflux : (k * L) ^ (D - 3) * u ^ 2 / τ = U ^ 3 / L) :
    u = U * (k * L) ^ ((2 - D) / 3) ∧
    1 / τ = (U / L) * (k * L) ^ ((5 - D) / 3) := by
  have hkL : 0 < k * L := mul_pos hk hL
  have huU : 0 < u / U := div_pos hu hU
  have hrecip : 1 / τ = k * u := by
    rw [hτ]
    field_simp [(mul_pos hk hu).ne']
  have hcube : (u / U) ^ (3 : ℝ) = (k * L) ^ (2 - D) := by
    have h1 : (k * L) ^ (D - 3) * (k * u ^ 3) = U ^ 3 / L := by
      have hrewrite : (k * L) ^ (D - 3) * u ^ 2 / τ = (k * L) ^ (D - 3) * (k * u ^ 3) := by
        rw [hτ]
        field_simp [(mul_pos hk hu).ne']
      linarith
    have h2 : (k * L) ^ (D - 2) * (u / U) ^ (3 : ℝ) = 1 := by
      have hsplit : (k * L) ^ (D - 2) = (k * L) ^ (D - 3) * (k * L) := by
        conv_rhs => arg 2; rw [← Real.rpow_one (k * L)]
        rw [← Real.rpow_add hkL]
        congr 1
        ring
      rw [hsplit, show (u / U) ^ (3 : ℝ) = u ^ 3 / U ^ 3 by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow]]
      have hmul : (k * L) ^ (D - 3) * (k * L) * (u ^ 3 / U ^ 3) =
          ((k * L) ^ (D - 3) * (k * u ^ 3)) * (L / U ^ 3) := by ring
      rw [hmul, h1]
      field_simp [hL.ne', hU.ne']
    have hpowPos : 0 < (k * L) ^ (D - 2) := Real.rpow_pos_of_pos hkL _
    have hinv : (k * L) ^ (D - 2) * (k * L) ^ (2 - D) = 1 := by
      rw [← Real.rpow_add hkL]
      have : D - 2 + (2 - D) = 0 := by ring
      rw [this, Real.rpow_zero]
    exact mul_left_cancel₀ hpowPos.ne' (h2.trans hinv.symm)
  have hu_eq : u = U * (k * L) ^ ((2 - D) / 3) := by
    have hdiv : u / U = (k * L) ^ ((2 - D) / 3) := by
      calc
        u / U = (u / U) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ = (u / U) ^ ((3 : ℝ) * ((1 : ℝ) / 3)) := by norm_num
        _ = ((u / U) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := Real.rpow_mul huU.le _ _
        _ = ((k * L) ^ (2 - D)) ^ ((1 : ℝ) / 3) := by rw [hcube]
        _ = (k * L) ^ ((2 - D) * ((1 : ℝ) / 3)) := (Real.rpow_mul hkL.le _ _).symm
        _ = (k * L) ^ ((2 - D) / 3) := by congr 1; ring
    rw [mul_comm, ← div_eq_iff hU.ne']
    exact hdiv
  have hrate : 1 / τ = (U / L) * (k * L) ^ ((5 - D) / 3) := by
    rw [hrecip, hu_eq]
    have hk_eq : k * (U * (k * L) ^ ((2 - D) / 3)) =
        (U / L) * ((k * L) * (k * L) ^ ((2 - D) / 3)) := by
      field_simp [hL.ne']
    rw [hk_eq]
    congr 1
    conv_lhs => arg 1; rw [← Real.rpow_one (k * L)]
    rw [← Real.rpow_add hkL]
    congr 1
    ring
  exact ⟨hu_eq, hrate⟩

/-- **Self-consistent active-set cutoff balance (`k_d L = Re^(3 / (1 + D))`):**
Balancing per-mode viscous reset `resetRate nu k_d = ν k_d²` against the active-eddy transfer rate
`1 / τ_d` holds **if and only if** `k_d L = Re^(3 / (1 + D))` (where `Re = U L / ν`).
At `D = 3`, `3 / (1 + 3) = 3 / 4`, recovering `K41FromLedger.cutoff_reynolds_iff`. -/
theorem active_cutoff_balance_iff {U L nu k_d u_d τ_d D : ℝ}
    (hU : 0 < U) (hL : 0 < L) (hnu : 0 < nu) (hk : 0 < k_d) (hu : 0 < u_d) (hτ_pos : 0 < τ_d)
    (hD : 0 < D)
    (hτ : τ_d = 1 / (k_d * u_d))
    (hflux : (k_d * L) ^ (D - 3) * u_d ^ 2 / τ_d = U ^ 3 / L) :
    resetRate nu k_d = 1 / τ_d ↔
      k_d * L = (U * L / nu) ^ ((3 : ℝ) / (1 + D)) := by
  have hkL : 0 < k_d * L := mul_pos hk hL
  have hRe : 0 < U * L / nu := div_pos (mul_pos hU hL) hnu
  have h1D : 0 < 1 + D := by linarith
  have hrate := (active_eddy_laws hU hL hk hu hτ_pos hτ hflux).2
  rw [hrate]
  unfold resetRate
  have hnorm : nu * k_d ^ 2 = (U / L) * (k_d * L) ^ ((5 - D) / 3) ↔
      (k_d * L) ^ (2 : ℝ) = (U * L / nu) * (k_d * L) ^ ((5 - D) / 3) := by
    rw [Real.rpow_two]
    have hscale : 0 < L ^ 2 / nu := div_pos (pow_pos hL 2) hnu
    have hlhs : (nu * k_d ^ 2) * (L ^ 2 / nu) = (k_d * L) ^ 2 := by field_simp [hnu.ne']
    have hrhs : ((U / L) * (k_d * L) ^ ((5 - D) / 3)) * (L ^ 2 / nu) =
        (U * L / nu) * (k_d * L) ^ ((5 - D) / 3) := by field_simp [hL.ne', hnu.ne']
    rw [← hlhs, ← hrhs]
    exact ⟨fun h => by rw [h], fun h => mul_right_cancel₀ hscale.ne' h⟩
  rw [hnorm]
  have hpowPos : 0 < (k_d * L) ^ ((5 - D) / 3) := Real.rpow_pos_of_pos hkL _
  have hsplit : (k_d * L) ^ (2 : ℝ) =
      (k_d * L) ^ ((1 + D) / 3) * (k_d * L) ^ ((5 - D) / 3) := by
    rw [← Real.rpow_add hkL]
    congr 1
    ring
  have hinv1 : ((1 + D) / 3) * (3 / (1 + D)) = 1 := by field_simp [h1D.ne']
  have hinv2 : (3 / (1 + D)) * ((1 + D) / 3) = 1 := by field_simp [h1D.ne']
  constructor
  · intro h
    rw [hsplit] at h
    have h1 : (k_d * L) ^ ((1 + D) / 3) = U * L / nu := mul_right_cancel₀ hpowPos.ne' h
    calc
      k_d * L = (k_d * L) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ = (k_d * L) ^ (((1 + D) / 3) * (3 / (1 + D))) := by rw [hinv1]
      _ = ((k_d * L) ^ ((1 + D) / 3)) ^ (3 / (1 + D)) := Real.rpow_mul hkL.le _ _
      _ = (U * L / nu) ^ ((3 : ℝ) / (1 + D)) := by rw [h1]
  · intro h
    have h1 : (k_d * L) ^ ((1 + D) / 3) = U * L / nu := by
      rw [h, ← Real.rpow_mul hRe.le, hinv2, Real.rpow_one]
    rw [hsplit, h1]

/-- **Active spatial cell count derived from the cutoff:**
`(k_d L)^D = Re^(3 D / (1 + D))`, recovering `Re^(9/4)` at `D = 3`. -/
theorem active_cell_count_eq {Re K_d D : ℝ} (hRe : 0 < Re) (_hD : 0 < D)
    (hK : K_d = Re ^ ((3 : ℝ) / (1 + D))) :
    K_d ^ D = Re ^ ((3 * D) / (1 + D)) := by
  rw [hK, ← Real.rpow_mul hRe.le]
  congr 1
  ring

/-- **Exact comparison of the active-cell exponent `3D / (1 + D)` against `9/4`:**
For every `D > 0`:
1. `9/4 - 3D / (1 + D) = 3 (3 - D) / (4 (1 + D))`;
2. `3D / (1 + D) < 9/4 ↔ D < 3`;
3. `3D / (1 + D) = 9/4 ↔ D = 3`. -/
theorem active_exponent_vs_nine_fourths {D : ℝ} (hD : 0 < D) :
    (9 : ℝ) / 4 - (3 * D) / (1 + D) = 3 * (3 - D) / (4 * (1 + D)) ∧
    ((3 * D) / (1 + D) < (9 : ℝ) / 4 ↔ D < 3) ∧
    ((3 * D) / (1 + D) = (9 : ℝ) / 4 ↔ D = 3) := by
  have h1D : 0 < 1 + D := by linarith
  have h4 : 0 < 4 * (1 + D) := by linarith
  have hdiff : (9 : ℝ) / 4 - (3 * D) / (1 + D) = 3 * (3 - D) / (4 * (1 + D)) := by
    field_simp [h1D.ne']
    ring
  refine ⟨hdiff, ?_, ?_⟩
  · constructor
    · intro hlt
      have hpos : 0 < 3 * (3 - D) / (4 * (1 + D)) := by linarith
      have hnum : 0 < 3 * (3 - D) := (div_pos_iff_of_pos_right h4).mp hpos
      linarith
    · intro hlt
      have hpos : 0 < 3 * (3 - D) / (4 * (1 + D)) := div_pos (by linarith) h4
      linarith
  · constructor
    · intro heq
      have hz : 3 * (3 - D) / (4 * (1 + D)) = 0 := by linarith
      have hnum : 3 * (3 - D) = 0 := (div_eq_zero_iff.mp hz).resolve_right h4.ne'
      linarith
    · rintro rfl
      norm_num

/-- **Self-consistent active-set cascade cutoff (`ActiveCascadeCutoff`):**
Generalizes `K41FromLedger.CascadeCutoffLedger` to an active threshold-crossing support of
dimension `D ∈ (0, 3]` (volume fraction `(k_d L)^(D - 3)`). Advection/sweeping on the inactive
complement is subthreshold pass-through and does not enter the registration count. -/
structure ActiveCascadeCutoff where
  /-- Integral velocity `U > 0`. -/
  U : ℝ
  hU : 0 < U
  /-- Integral length `L > 0`. -/
  L : ℝ
  hL : 0 < L
  /-- Kinematic viscosity `ν > 0` setting the per-mode reset rate `ν k²`. -/
  nu : ℝ
  hnu : 0 < nu
  /-- Active-set dimension `D ∈ (0, 3]` (`D = 3` is space-filling K41). -/
  D : ℝ
  hD : 0 < D
  hD_le : D ≤ 3
  /-- Resolving cutoff wavenumber `k_d > 0`. -/
  k_d : ℝ
  hk_d : 0 < k_d
  /-- Active-eddy velocity amplitude at cutoff `u_d > 0`. -/
  u_d : ℝ
  hu_d : 0 < u_d
  /-- Cutoff transfer time (one tick duration) `τ_d > 0`. -/
  tau_d : ℝ
  htau_d : 0 < tau_d
  /-- Quadratic coupling timescale inside active eddies: `τ_d = 1 / (k_d u_d)`. -/
  cutoff_quadratic_tau : tau_d = 1 / (k_d * u_d)
  /-- Constant ledger energy flux through the active fraction `(k_d L)^(D - 3)`. -/
  cutoff_active_flux : (k_d * L) ^ (D - 3) * u_d ^ 2 / tau_d = U ^ 3 / L
  /-- Resolving cutoff balance: per-mode reset equals active-eddy transfer rate. -/
  cutoff_reset_balance : resetRate nu k_d = 1 / tau_d

namespace ActiveCascadeCutoff

def reynolds (AC : ActiveCascadeCutoff) : ℝ := AC.U * AC.L / AC.nu

theorem reynolds_pos (AC : ActiveCascadeCutoff) : 0 < AC.reynolds :=
  div_pos (mul_pos AC.hU AC.hL) AC.hnu

def cutoffRatio (AC : ActiveCascadeCutoff) : ℝ := AC.k_d * AC.L

theorem cutoffRatio_pos (AC : ActiveCascadeCutoff) : 0 < AC.cutoffRatio :=
  mul_pos AC.hk_d AC.hL

/-- Large-eddy turnover time `T_L := L / U`. -/
def largeEddyTime (AC : ActiveCascadeCutoff) : ℝ := AC.L / AC.U

theorem largeEddyTime_pos (AC : ActiveCascadeCutoff) : 0 < AC.largeEddyTime :=
  div_pos AC.hL AC.hU

/-- Derived self-consistent cutoff `k_d L = Re^(3 / (1 + D))`. -/
theorem cutoffRatio_eq (AC : ActiveCascadeCutoff) :
    AC.cutoffRatio = AC.reynolds ^ ((3 : ℝ) / (1 + AC.D)) :=
  (active_cutoff_balance_iff AC.hU AC.hL AC.hnu AC.hk_d AC.hu_d AC.htau_d AC.hD
    AC.cutoff_quadratic_tau AC.cutoff_active_flux).mp AC.cutoff_reset_balance

/-- Derived active spatial cell count per tick: `(k_d L)^D = Re^(3D / (1 + D))`. -/
theorem activeCells_eq (AC : ActiveCascadeCutoff) :
    AC.cutoffRatio ^ AC.D = AC.reynolds ^ ((3 * AC.D) / (1 + AC.D)) :=
  active_cell_count_eq AC.reynolds_pos AC.hD AC.cutoffRatio_eq

/-- **4D Space-Time Corollary (general `D`):**
With one tick = one cutoff time `τ_d` and large-eddy turnover time `T_L = L / U`:
1. Number of cutoff ticks per large-eddy turnover: `T_L / τ_d = Re^((5 - D) / (1 + D))`
   (and `τ_d / T_L = Re^(-(5 - D) / (1 + D))`);
2. Total active 4D registrations per large-eddy turnover:
   `c * (k_d L)^D * (T_L / τ_d) = c * Re^((2 D + 5) / (1 + D))`;
3. For every `0 < D < 3`, `(11 : ℝ) / 4 < (2 * D + 5) / (1 + D)`: 4D space-time registrations per
   large-eddy turnover are **strictly floor-robust** under intermittency (`D < 3`), and recover
   `Re^(9/4) * Re^(1/2) = Re^(11/4)` at `D = 3`. -/
theorem spacetime_registrations_per_turnover (AC : ActiveCascadeCutoff) (c : ℝ) :
    AC.largeEddyTime / AC.tau_d = AC.reynolds ^ ((5 - AC.D) / (1 + AC.D)) ∧
    AC.tau_d / AC.largeEddyTime = AC.reynolds ^ (-((5 - AC.D) / (1 + AC.D))) ∧
    (c * AC.cutoffRatio ^ AC.D) * (AC.largeEddyTime / AC.tau_d) =
      c * AC.reynolds ^ ((2 * AC.D + 5) / (1 + AC.D)) ∧
    (AC.D < 3 → (11 : ℝ) / 4 < (2 * AC.D + 5) / (1 + AC.D)) := by
  have hRe := AC.reynolds_pos
  have h1D : 0 < 1 + AC.D := by linarith [AC.hD]
  have hBal : AC.nu * AC.k_d ^ 2 = 1 / AC.tau_d := AC.cutoff_reset_balance
  have hRatio : AC.largeEddyTime / AC.tau_d = AC.cutoffRatio ^ (2 : ℝ) / AC.reynolds := by
    unfold largeEddyTime cutoffRatio reynolds
    rw [Real.rpow_two]
    have h1 : AC.L / AC.U / AC.tau_d = (AC.L / AC.U) * (1 / AC.tau_d) := by ring
    rw [h1, ← hBal]
    field_simp [AC.hU.ne', AC.hL.ne', AC.hnu.ne']
  have hTicks : AC.largeEddyTime / AC.tau_d = AC.reynolds ^ ((5 - AC.D) / (1 + AC.D)) := by
    rw [hRatio, AC.cutoffRatio_eq, ← Real.rpow_mul hRe.le]
    conv_lhs => arg 2; rw [← Real.rpow_one AC.reynolds]
    rw [← Real.rpow_sub hRe]
    congr 1
    field_simp [h1D.ne']
    ring
  have hInv : AC.tau_d / AC.largeEddyTime = AC.reynolds ^ (-((5 - AC.D) / (1 + AC.D))) := by
    rw [Real.rpow_neg hRe.le, ← hTicks, inv_div]
  have h4D : (c * AC.cutoffRatio ^ AC.D) * (AC.largeEddyTime / AC.tau_d) =
      c * AC.reynolds ^ ((2 * AC.D + 5) / (1 + AC.D)) := by
    rw [AC.activeCells_eq, hTicks, mul_assoc, ← Real.rpow_add hRe]
    congr 2
    field_simp [h1D.ne']
    ring
  refine ⟨hTicks, hInv, h4D, fun hDlt3 => ?_⟩
  rw [lt_div_iff₀ h1D]
  linarith

end ActiveCascadeCutoff

/-- **4D Space-Time Corollary directly from `K41FromLedger.CascadeCutoffLedger` (`D = 3`):**
With one tick = one Kolmogorov time `CL.tau_d` and large-eddy turnover time
`T_L = CL.integralLength / CL.integralVelocity`, `K41FromLedger` derives:
1. `τ_d / T_L = Re^(-1/2)` and `T_L / τ_d = Re^(1/2)`,
2. Registrations per Kolmogorov tick = `c * (k_d L)³ = c * Re^(9/4)`,
3. Registrations per large-eddy turnover = `c * Re^(9/4) * Re^(1/2) = c * Re^(11/4)`. -/
theorem k41_ledger_spacetime_eleven_fourths (CL : CascadeCutoffLedger) (c : ℝ) :
    let T_L := CL.integralLength / CL.integralVelocity
    CL.tau_d / T_L = CL.reynolds ^ (-((1 : ℝ) / 2)) ∧
    T_L / CL.tau_d = CL.reynolds ^ ((1 : ℝ) / 2) ∧
    c * CL.cutoffRatio ^ (3 : ℕ) = c * CL.reynolds ^ ((9 : ℝ) / 4) ∧
    (c * CL.cutoffRatio ^ (3 : ℕ)) * (T_L / CL.tau_d) = c * CL.reynolds ^ ((11 : ℝ) / 4) := by
  dsimp only
  have hRe := CL.reynolds_pos
  have hU := CL.integralVelocity_pos
  have hL := CL.integralLength_pos
  have hBal : CL.nu * CL.k_d ^ 2 = 1 / CL.tau_d := CL.cutoff_reset_balance
  have hRatio : CL.integralLength / CL.integralVelocity / CL.tau_d =
      CL.cutoffRatio ^ (2 : ℝ) / CL.reynolds := by
    unfold CascadeCutoffLedger.cutoffRatio CascadeLedger.reynolds
    rw [Real.rpow_two]
    have h1 : CL.integralLength / CL.integralVelocity / CL.tau_d =
        (CL.integralLength / CL.integralVelocity) * (1 / CL.tau_d) := by ring
    rw [h1, ← hBal]
    field_simp [hU.ne', hL.ne', CL.hnu.ne']
  have hTicks : CL.integralLength / CL.integralVelocity / CL.tau_d =
      CL.reynolds ^ ((1 : ℝ) / 2) := by
    rw [hRatio, CL.cutoffRatio_eq, ← Real.rpow_mul hRe.le]
    conv_lhs => arg 2; rw [← Real.rpow_one CL.reynolds]
    rw [← Real.rpow_sub hRe]
    norm_num
  have hInv : CL.tau_d / (CL.integralLength / CL.integralVelocity) =
      CL.reynolds ^ (-((1 : ℝ) / 2)) := by
    rw [Real.rpow_neg hRe.le, ← hTicks, inv_div]
  have hSpatial : c * CL.cutoffRatio ^ (3 : ℕ) = c * CL.reynolds ^ ((9 : ℝ) / 4) := by
    rw [← Real.rpow_natCast, CL.cutoffRatio_eq, ← Real.rpow_mul hRe.le]
    norm_num
  have h4D : (c * CL.cutoffRatio ^ (3 : ℕ)) * (CL.integralLength / CL.integralVelocity / CL.tau_d) =
      c * CL.reynolds ^ ((11 : ℝ) / 4) := by
    rw [hSpatial, hTicks, mul_assoc, ← Real.rpow_add hRe]
    norm_num
  exact ⟨hInv, hTicks, hSpatial, h4D⟩

/-! ### Section 2c: The Turbulence Input Structure `ActiveRegistrations` -/

/-- **Active-set turbulence registration input (`ActiveRegistrations W C t Re D`):**
Replaces `PremiseP` and `SimultaneousCutRun.cellOf_injective` with a single registration-side
statement about the cut's own active cells:

- The count is the cut's own active (threshold-crossing) cells per tick, `(k_d L)^D` with
  `k_d L = Re^(3 / (1 + D))` derived from the self-consistent reset = active-transfer balance
  (`active_cutoff_balance_iff`, recovering `(k_d L)^3 = Re^(9/4)` at `D = 3` from `K41FromLedger`).
- Advection/sweeping on the inactive complement is subthreshold pass-through (zero Landauer cost).
- **No attractor-dimension theory is used.** (The mainstream continuum-PDE attractor bound gives
  the same `Re^(9/4)` number at `D = 3`, but it already assumes molecular chaos, is conditional on
  3D regularity, and is an upper bound rather than independent evidence.)
- The exponent `3 D / (1 + D)` (and `9/4` at `D = 3`) is **derived** from `cutoff_eq` and
  `activeCoords_eq` in `activeCoords_eq_reynolds` and `regCount_ge`, never assumed directly. -/
structure ActiveRegistrations {Omega O M : Type*} [Fintype M]
    (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) (t : ℕ)
    (Re D : ℝ) where
  /-- Positive Reynolds number `Re = U L / ν`. -/
  hRe : 0 < Re
  /-- Positive active-set dimension `D`. -/
  hD : 0 < D
  /-- Active-set dimension lies within 3D space (`D ≤ 3`; `D = 3` is space-filling). -/
  hD_le : D ≤ 3
  /-- Positive binary-resolvable coordinates per active cell (`c > 0`). -/
  c : ℝ
  hc : 0 < c
  /-- Dimensionless resolving cutoff `K_d = k_d L > 0`. -/
  K_d : ℝ
  hK_d : 0 < K_d
  /-- Self-consistent cutoff balance `K_d = Re^(3 / (1 + D))` (discharged by `K41FromLedger` at
  `D = 3` or `ActiveCascadeCutoff.cutoffRatio_eq` for general `D`). -/
  cutoff_eq : K_d = Re ^ ((3 : ℝ) / (1 + D))
  /-- Number of independent binary-resolvable active coordinates per tick (`c * K_d ^ D`). -/
  activeCoords : ℝ
  activeCoords_eq : activeCoords = c * K_d ^ D
  /-- Finiteness of the tick's downstream image. -/
  fin_tickImage : (tickImage W C t).Finite
  /-- The tick's downstream spacetime image resolves at least `2 ^ activeCoords` distinguishable
  states (equivalently `activeCoords ≤ regCount W C t`). -/
  coords_le_card : (2 : ℝ) ^ activeCoords ≤ ((tickImage W C t).ncard : ℝ)

namespace ActiveRegistrations

variable {Omega O M : Type*} [Fintype M] {W : ReversibleWhole Omega} {C : FiniteCut Omega O M}
  {t : ℕ} {Re D : ℝ}

/-- **Derived Reynolds-number count:** `activeCoords = c * Re^(3 D / (1 + D))`, derived from the
cutoff balance `K_d = Re^(3 / (1 + D))` rather than assumed. -/
theorem activeCoords_eq_reynolds (A : ActiveRegistrations W C t Re D) :
    A.activeCoords = A.c * Re ^ ((3 * D) / (1 + D)) := by
  rw [A.activeCoords_eq, active_cell_count_eq A.hRe A.hD A.cutoff_eq]

/-- **Derived per-tick registration count floor:** `c * Re^(3 D / (1 + D)) ≤ regCount W C t`. -/
theorem regCount_ge (A : ActiveRegistrations W C t Re D) :
    A.c * Re ^ ((3 * D) / (1 + D)) ≤ regCount W C t := by
  rw [← A.activeCoords_eq_reynolds]
  unfold regCount
  have hpowPos : (0 : ℝ) < (2 : ℝ) ^ A.activeCoords := Real.rpow_pos_of_pos two_pos _
  have hlog := Real.logb_le_logb_of_le one_lt_two hpowPos A.coords_le_card
  rwa [Real.logb_rpow two_pos (by norm_num : (2 : ℝ) ≠ 1)] at hlog

/-- **Space-filling `D = 3` specialization:** recovers `c * Re^(9/4) ≤ regCount W C t`. -/
theorem regCount_ge_nine_fourths (A : ActiveRegistrations W C t Re 3) :
    A.c * Re ^ ((9 : ℝ) / 4) ≤ regCount W C t := by
  have h := A.regCount_ge
  norm_num at h
  exact h

/-- Construct `ActiveRegistrations` from `N : ℕ` independent binary-resolvable coordinates
`Fin N → Bool` injecting into `tickImage W C t` with `c * K_d ^ D ≤ N`. -/
def ofBinaryCoords
    (hRe : 0 < Re) (hD : 0 < D) (hD_le : D ≤ 3)
    {c K_d : ℝ} (hc : 0 < c) (hK_d : 0 < K_d)
    (cutoff_eq : K_d = Re ^ ((3 : ℝ) / (1 + D)))
    (hFin : (tickImage W C t).Finite)
    {N : ℕ} (hN : c * K_d ^ D ≤ (N : ℝ))
    (emb : (Fin N → Bool) → O) (hEmbInj : Function.Injective emb)
    (hEmbMem : ∀ x, emb x ∈ tickImage W C t) :
    ActiveRegistrations W C t Re D where
  hRe := hRe
  hD := hD
  hD_le := hD_le
  c := c
  hc := hc
  K_d := K_d
  hK_d := hK_d
  cutoff_eq := cutoff_eq
  activeCoords := c * K_d ^ D
  activeCoords_eq := rfl
  fin_tickImage := hFin
  coords_le_card := by
    have hSub : Set.range emb ⊆ tickImage W C t := by
      rintro _ ⟨x, rfl⟩
      exact hEmbMem x
    have hCard : 2 ^ N ≤ (tickImage W C t).ncard := by
      have hdom : (Set.range emb).ncard = 2 ^ N := by
        rw [← Set.image_univ, Set.ncard_image_of_injective _ hEmbInj, Set.ncard_univ,
          Nat.card_eq_fintype_card]
        simp [Fintype.card_bool]
      rw [← hdom]
      exact Set.ncard_le_ncard hSub hFin
    have hPowLe : (2 : ℝ) ^ (c * K_d ^ D) ≤ (2 : ℝ) ^ (N : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hN
    have hNatLe : (2 : ℝ) ^ (N : ℝ) ≤ ((tickImage W C t).ncard : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hCard
    exact hPowLe.trans hNatLe

/-- Construct `ActiveRegistrations` at `D = 3` directly from `K41FromLedger.CascadeCutoffLedger`,
discharging `cutoff_eq` via `CL.cutoffRatio_eq`. -/
def ofCascadeCutoffLedger (CL : CascadeCutoffLedger)
    {c : ℝ} (hc : 0 < c) (hFin : (tickImage W C t).Finite)
    (hCard : (2 : ℝ) ^ (c * CL.cutoffRatio ^ (3 : ℝ)) ≤ ((tickImage W C t).ncard : ℝ)) :
    ActiveRegistrations W C t CL.reynolds 3 where
  hRe := CL.reynolds_pos
  hD := by norm_num
  hD_le := le_rfl
  c := c
  hc := hc
  K_d := CL.cutoffRatio
  hK_d := CL.cutoffRatio_pos
  cutoff_eq := by
    have h := CL.cutoffRatio_eq
    norm_num at h ⊢
    exact h
  activeCoords := c * CL.cutoffRatio ^ (3 : ℝ)
  activeCoords_eq := rfl
  fin_tickImage := hFin
  coords_le_card := hCard

/-- Construct `ActiveRegistrations` for general `D ∈ (0, 3]` directly from `ActiveCascadeCutoff`,
discharging `cutoff_eq` via `AC.cutoffRatio_eq`. -/
def ofActiveCascade (AC : ActiveCascadeCutoff)
    {c : ℝ} (hc : 0 < c) (hFin : (tickImage W C t).Finite)
    (hCard : (2 : ℝ) ^ (c * AC.cutoffRatio ^ AC.D) ≤ ((tickImage W C t).ncard : ℝ)) :
    ActiveRegistrations W C t AC.reynolds AC.D where
  hRe := AC.reynolds_pos
  hD := AC.hD
  hD_le := AC.hD_le
  c := c
  hc := hc
  K_d := AC.cutoffRatio
  hK_d := AC.cutoffRatio_pos
  cutoff_eq := AC.cutoffRatio_eq
  activeCoords := c * AC.cutoffRatio ^ AC.D
  activeCoords_eq := rfl
  fin_tickImage := hFin
  coords_le_card := hCard

end ActiveRegistrations

/-! ### Section 2d: Exact Multifractal Legendre Criterion (`α* < 9/4 ↔ ζ(9/4) > 3/4`) -/

/-- **Exact multifractal Paladin–Vulpiani criterion:**
Given an input structure-function exponent curve `ζ : ℝ → ℝ` for which `p ↦ p + ζ p` is strictly
increasing on `[0, ∞)`, if `α_star ≥ 0` solves the Legendre relation `α_star + ζ α_star = 3`, then
because `(9 / 4) + (3 / 4) = 3`:
1. `α_star < 9/4 ↔ ζ (9/4) > 3/4`,
2. `α_star = 9/4 ↔ ζ (9/4) = 3/4`,
3. `α_star > 9/4 ↔ ζ (9/4) < 3/4`. -/
theorem multifractal_legendre_nine_fourths_criterion
    (ζ : ℝ → ℝ) (hMono : StrictMonoOn (fun p => p + ζ p) (Set.Ici 0))
    {α_star : ℝ} (hα_nn : 0 ≤ α_star) (hLeg : α_star + ζ α_star = 3) :
    (α_star < (9 : ℝ) / 4 ↔ (3 : ℝ) / 4 < ζ ((9 : ℝ) / 4)) ∧
    (α_star = (9 : ℝ) / 4 ↔ ζ ((9 : ℝ) / 4) = (3 : ℝ) / 4) ∧
    ((9 : ℝ) / 4 < α_star ↔ ζ ((9 : ℝ) / 4) < (3 : ℝ) / 4) := by
  have h94_mem : ((9 : ℝ) / 4) ∈ Set.Ici (0 : ℝ) := by norm_num
  have hα_mem : α_star ∈ Set.Ici (0 : ℝ) := hα_nn
  have hlt : α_star < (9 : ℝ) / 4 ↔ (3 : ℝ) / 4 < ζ ((9 : ℝ) / 4) := by
    rw [← hMono.lt_iff_lt hα_mem h94_mem, hLeg]
    constructor <;> intro h <;> linarith
  have hgt : (9 : ℝ) / 4 < α_star ↔ ζ ((9 : ℝ) / 4) < (3 : ℝ) / 4 := by
    rw [← hMono.lt_iff_lt h94_mem hα_mem, hLeg]
    constructor <;> intro h <;> linarith
  have heq : α_star = (9 : ℝ) / 4 ↔ ζ ((9 : ℝ) / 4) = (3 : ℝ) / 4 := by
    constructor
    · rintro rfl
      linarith
    · intro h
      have hsum : α_star + ζ α_star = (9 : ℝ) / 4 + ζ ((9 : ℝ) / 4) := by linarith
      exact hMono.injOn hα_mem h94_mem hsum
  exact ⟨hlt, heq, hgt⟩

/-- **Hölder concavity consequence:**
Any strictly concave structure-function curve `ζ` on `[0, 3]` with `ζ 0 = 0` and Kolmogorov's exact
`ζ 3 = 1` satisfies `ζ (9/4) > 3/4`, and hence its Legendre active exponent `α_star` solving
`α_star + ζ α_star = 3` obeys `α_star < 9/4` strictly. -/
theorem multifractal_strictConcave_implies_lt_nine_fourths
    (ζ : ℝ → ℝ) (hConc : StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 3) ζ)
    (h0 : ζ 0 = 0) (h3 : ζ 3 = 1)
    (hMono : StrictMonoOn (fun p => p + ζ p) (Set.Ici 0))
    {α_star : ℝ} (hα_nn : 0 ≤ α_star) (hLeg : α_star + ζ α_star = 3) :
    (3 : ℝ) / 4 < ζ ((9 : ℝ) / 4) ∧ α_star < (9 : ℝ) / 4 := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 3 := by norm_num
  have h3_mem : (3 : ℝ) ∈ Set.Icc (0 : ℝ) 3 := by norm_num
  have hne : (0 : ℝ) ≠ 3 := by norm_num
  have hgt := hConc.2 h0_mem h3_mem hne (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (1 : ℝ) / 4 + 3 / 4 = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, h0, h3, mul_one] at hgt
  have h94 : (3 : ℝ) / 4 * 3 = (9 : ℝ) / 4 := by norm_num
  rw [h94] at hgt
  exact ⟨hgt, (multifractal_legendre_nine_fourths_criterion ζ hMono hα_nn hLeg).1.mpr hgt⟩

end ReplacePremisePAndActiveCount

/-! ## Section 3: `cut_clock_interlock_from_registration` (No `PremiseP`, No `cellOf_injective`) -/

section RegistrationInterlock

/-- Explicit Reynolds threshold `Re_*(M_bh, c, D)` computed purely from fundamental constants
`(G, c, ħ, k_B)`, region mass `M_bh`, active-cell prefactor `c`, and active-set dimension `D`:
above `Re_*`, `bhBits pc M_bh + 1 < c * Re^(3D / (1 + D))`. -/
def registrationHorizonThreshold (pc : PhysicalConstants) (M_bh c D : ℝ) : ℝ :=
  ((bhBits pc M_bh + 1) / c) ^ ((1 + D) / (3 * D))

theorem registrationHorizonThreshold_pos (pc : PhysicalConstants) {M_bh c D : ℝ}
    (hM_bh : 0 < M_bh) (hc : 0 < c) :
    0 < registrationHorizonThreshold pc M_bh c D := by
  unfold registrationHorizonThreshold
  have hbits := bhBits_pos pc hM_bh
  exact Real.rpow_pos_of_pos (div_pos (by linarith) hc) _

theorem gt_registrationHorizonThreshold_implies (pc : PhysicalConstants) {M_bh c D Re : ℝ}
    (hM_bh : 0 < M_bh) (hc : 0 < c) (hD : 0 < D)
    (hRe_gt : registrationHorizonThreshold pc M_bh c D < Re) :
    0 < Re ∧ bhBits pc M_bh + 1 < c * Re ^ ((3 * D) / (1 + D)) := by
  have hRe_pos : 0 < Re := (registrationHorizonThreshold_pos pc hM_bh hc).trans hRe_gt
  have hbits := bhBits_pos pc hM_bh
  have hbase : 0 < (bhBits pc M_bh + 1) / c := div_pos (by linarith) hc
  have h1D : 0 < 1 + D := by linarith
  have hexpPos : 0 < (3 * D) / (1 + D) := div_pos (by linarith) h1D
  have hpow := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hbase _).le hRe_gt hexpPos
  have hcancel : ((1 + D) / (3 * D)) * ((3 * D) / (1 + D)) = 1 := by
    field_simp [h1D.ne', hD.ne']
  rw [← Real.rpow_mul hbase.le, hcancel, Real.rpow_one] at hpow
  have hmul := mul_lt_mul_of_pos_left hpow hc
  have hlhs : c * ((bhBits pc M_bh + 1) / c) = bhBits pc M_bh + 1 := by field_simp [hc.ne']
  rw [hlhs] at hmul
  exact ⟨hRe_pos, hmul⟩

/-- **Headline Interlock Theorem from Registration Count (`cut_clock_interlock_from_registration`):**
Restates `Unification.K41FromLedger.cut_clock_interlock_from_ledger` with `PremiseP`,
`SimultaneousCutRun.cellOf_injective`, and `Whole.resolvedVertex` completely removed, using
`ActiveRegistrations W C t Re D` and full downstream state space (`hCap`, `hFreshImage`) instead.

1. Bounded record maintenance under a balanced measurer ledger selects ambient spatial dimension
   `d = 3` (`Interlock.ledger_maintenance_bounded_iff_d3`), so `D ≤ (d : ℝ)`;
2. Active threshold-crossing cells `A : ActiveRegistrations W C t Re D` derive
   `A.c * Re^(3D / (1 + D)) ≤ regCount W C t = cutTime W C (t + 1) - cutTime W C t`
   from the self-consistent cutoff `K_d = Re^(3 / (1 + D))`;
3. For every `Re > registrationHorizonThreshold pc M_bh A.c D`, the single ordered heat chain
   holds:
```
  M_bh c² / 2
    < A.c · (k_B T_H ln 2) · Re^(3D / (1 + D))
    ≤ (k_B T_H ln 2) · (cutTime W C (t + 1) - cutTime W C t)
    ≤ (bridge.run (t + 1)).totalHeat
```
(recovering the exact `9/4` exponent at `D = 3`). -/
theorem cut_clock_interlock_from_registration
    {Omega O M Cell X CellG : Type*}
    [DecidableEq Cell] [Fintype Cell] [Fintype M] [Nonempty M]
    {d t : ℕ} (hd : 1 ≤ d)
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
    -- Reversible whole, finite cut at full downstream capacity, active registrations (NO PremiseP!)
    (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (hFinT : (realizedHistories W C t).Finite)
    (hFinS : (realizedHistories W C (t + 1)).Finite)
    (hCap : Fintype.card M ≤ histCount W C t)
    (hFreshImage : ∀ h ∈ realizedHistories W C t, ∀ o ∈ tickImage W C t,
      ∃ w : Omega, history W C t w = h ∧ C.obs (W.T^[t] w) = o)
    {Re D : ℝ} (A : ActiveRegistrations W C t Re D)
    (hRe_gt : registrationHorizonThreshold pc M_bh A.c D < Re)
    (bridge : CutThermodynamicBridge W C Cell (hawkingBath pc M_bh hM_bh)) :
    let bath := hawkingBath pc M_bh hM_bh
    d = 3 ∧
    D ≤ (d : ℝ) ∧
    OrderedHeatChain
      (massEnergy pc M_bh / 2)
      (A.c * (bath.kT * Real.log 2) * Re ^ ((3 * D) / (1 + D)))
      ((bath.kT * Real.log 2) * (cutTime W C (t + 1) - cutTime W C t))
      (bridge.run (t + 1)).totalHeat := by
  dsimp only [OrderedHeatChain]
  let bath := hawkingBath pc M_bh hM_bh
  have hlandPos : 0 < bath.kT * Real.log 2 := mul_pos bath.kT_pos (Real.log_pos one_lt_two)
  -- Step 1: Obtain `d = 3` from bounded maintenance heat + balanced ledger.
  have hd3 : d = 3 :=
    (ledger_maintenance_bounded_iff_d3 hd bath hOv hL hmass hc₁ hc₂ hδ₀ hΔv hε hdt
      hp_nonneg hp s ms regG hkT hbal wf).mp hMaint
  have hD_le_d : D ≤ (d : ℝ) := by
    rw [hd3]
    exact_mod_cast A.hD_le
  -- Step 2: Threshold implies `bhBits + 1 < A.c * Re^(3D / (1 + D))`.
  obtain ⟨_, hCapFloor⟩ := gt_registrationHorizonThreshold_implies pc hM_bh A.hc A.hD hRe_gt
  -- Step 3: Full downstream state space gives `mergesPerTick = regCount ≥ A.c * Re^(3D/(1+D))`.
  have hFull := full_downstream_merges_ge_regCount W C hFinT hFinS hCap hFreshImage
  have hRegGe : A.c * Re ^ ((3 * D) / (1 + D)) ≤ cutTime W C (t + 1) - cutTime W C t := by
    have h := A.regCount_ge
    change A.c * Re ^ ((3 * D) / (1 + D)) ≤ mergesPerTick W C t
    exact h.trans hFull.2.2
  -- Link (b ≤ c):
  have hbc :
      A.c * (bath.kT * Real.log 2) * Re ^ ((3 * D) / (1 + D)) ≤
        (bath.kT * Real.log 2) * (cutTime W C (t + 1) - cutTime W C t) := by
    have hmul := mul_le_mul_of_nonneg_left hRegGe hlandPos.le
    linarith
  -- Link (c ≤ d): via `heat_per_tick_ge_landauer_merges` (`landauer_per_merge`).
  have hcd :
      (bath.kT * Real.log 2) * (cutTime W C (t + 1) - cutTime W C t) ≤
        (bridge.run (t + 1)).totalHeat :=
    ((heat_per_tick_ge_landauer_merges W C t).2 bridge).2
  -- Link (a < b): exceed the Bekenstein–Hawking / Smarr capacity via `horizon_capacity_cap`.
  let N_floor : ℕ := ⌊A.c * Re ^ ((3 * D) / (1 + D))⌋₊
  have hfloor_nn : 0 ≤ A.c * Re ^ ((3 * D) / (1 + D)) :=
    mul_nonneg A.hc.le (Real.rpow_nonneg A.hRe.le _)
  have hN_le : (N_floor : ℝ) ≤ A.c * Re ^ ((3 * D) / (1 + D)) := Nat.floor_le hfloor_nn
  have hN_gt : bhBits pc M_bh < (N_floor : ℝ) := by
    have hlt := Nat.lt_floor_add_one (A.c * Re ^ ((3 * D) / (1 + D)))
    linarith
  have hcap_rec :
      bhBits pc M_bh < ((Finset.univ : Registration.Record (Fin N_floor)).card : ℝ) := by
    simpa [Finset.card_univ, Fintype.card_fin] using hN_gt
  have hBH :=
    (horizon_capacity_cap pc hM_bh (hawkingRegistrar (Fin N_floor) pc M_bh hM_bh) rfl
      (Finset.univ : Registration.Record (Fin N_floor))).1 hcap_rec
  have hregHeat :
      (hawkingRegistrar (Fin N_floor) pc M_bh hM_bh).recordHeat Finset.univ =
        (N_floor : ℝ) * (bath.kT * Real.log 2) := by
    simp [Registration.Registrar.recordHeat, hawkingRegistrar, bath, hawkingBath_kT, mul_assoc]
  have hab :
      massEnergy pc M_bh / 2 <
        A.c * (bath.kT * Real.log 2) * Re ^ ((3 * D) / (1 + D)) := by
    have hBH2 := hBH.2
    have h1 : massEnergy pc M_bh / 2 < (N_floor : ℝ) * (bath.kT * Real.log 2) := by
      rwa [hregHeat] at hBH2
    have h2 : (N_floor : ℝ) * (bath.kT * Real.log 2) ≤
        (A.c * Re ^ ((3 * D) / (1 + D))) * (bath.kT * Real.log 2) :=
      mul_le_mul_of_nonneg_right hN_le hlandPos.le
    linarith
  exact ⟨hd3, hD_le_d, hab, hbc, hcd⟩

/-- **Space-filling `D = 3` interlock from `CascadeCutoffLedger` + `ActiveRegistrations`:**
Recovers the exact `9/4` exponent `A.c * (k_B T_H ln 2) * CL.reynolds^(9/4)` directly from
`K41FromLedger.CascadeCutoffLedger`, with `PremiseP` and `cellOf_injective` removed. -/
theorem cut_clock_interlock_from_ledger_registration
    {Omega O M Cell X CellG : Type*}
    [DecidableEq Cell] [Fintype Cell] [Fintype M] [Nonempty M]
    {d t : ℕ} (hd : 1 ≤ d)
    (pc : PhysicalConstants) {M_bh : ℝ} (hM_bh : 0 < M_bh)
    (hOv : CleanOverwriteHypothesis (hawkingBath pc M_bh hM_bh))
    {L mass c₁ c₂ δ₀ Δv ε dt : ℝ}
    (hL : 0 < L) (hmass : 0 < mass) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hδ₀ : 0 < δ₀) (hΔv : 0 < Δv) (hε : 0 < ε) (hdt : 0 < dt)
    {p : ℕ → ℝ} (hp_nonneg : ∀ n, 0 ≤ p n)
    (hp : ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ^ (-((d : ℝ) / 2)) ≤ p n ∧ p n ≤ c₂ * (n : ℝ) ^ (-((d : ℝ) / 2)))
    (s : Geometry.Region X (d + 1)) (ms : MeasurerField s)
    (regG : X → Registration.Registrar CellG)
    (hkT : ∀ x, (regG x).kT = (ms.measurer x).temperature)
    (hbal : ∀ x, registrationLedger (ms.measurer x) (regG x))
    (wf : WeakFieldLimit d s ms)
    (hMaint : ∃ r₀ : ℝ, 0 < r₀ ∧ deriv (effectivePotential L wf.potential) r₀ = 0 ∧
      BddAbove (Set.range (maintenanceHeat (hawkingBath pc M_bh hM_bh) p hOv.bitsPerRewrite r₀
        (deriv (deriv (effectivePotential L wf.potential)) r₀) mass δ₀ Δv ε dt)))
    (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (hFinT : (realizedHistories W C t).Finite)
    (hFinS : (realizedHistories W C (t + 1)).Finite)
    (hCap : Fintype.card M ≤ histCount W C t)
    (hFreshImage : ∀ h ∈ realizedHistories W C t, ∀ o ∈ tickImage W C t,
      ∃ w : Omega, history W C t w = h ∧ C.obs (W.T^[t] w) = o)
    (CL : CascadeCutoffLedger)
    {c : ℝ} (hc : 0 < c)
    (hCard : (2 : ℝ) ^ (c * CL.cutoffRatio ^ (3 : ℝ)) ≤ ((tickImage W C t).ncard : ℝ))
    (hRe_gt : registrationHorizonThreshold pc M_bh c 3 < CL.reynolds)
    (bridge : CutThermodynamicBridge W C Cell (hawkingBath pc M_bh hM_bh)) :
    let bath := hawkingBath pc M_bh hM_bh
    d = 3 ∧
    OrderedHeatChain
      (massEnergy pc M_bh / 2)
      (c * (bath.kT * Real.log 2) * CL.reynolds ^ ((9 : ℝ) / 4))
      ((bath.kT * Real.log 2) * (cutTime W C (t + 1) - cutTime W C t))
      (bridge.run (t + 1)).totalHeat := by
  let A := ActiveRegistrations.ofCascadeCutoffLedger CL hc (hFinS.image tickObsMap) hCard
  have h := cut_clock_interlock_from_registration hd pc hM_bh hOv hL hmass hc₁ hc₂ hδ₀ hΔv hε hdt
    hp_nonneg hp s ms regG hkT hbal wf hMaint W C hFinT hFinS hCap hFreshImage A hRe_gt bridge
  refine ⟨h.1, ?_⟩
  have h94 : ((3 : ℝ) * 3) / (1 + 3) = (9 : ℝ) / 4 := by norm_num
  simpa [A, ActiveRegistrations.ofCascadeCutoffLedger, h94] using h.2.2

end RegistrationInterlock

/-! ## Section 4: Consistency Checks (Burgers `O(1)` Count & Reversible No-Merge Cut) -/

section ConsistencyChecks

/-- **Consistency Check 1 — Burgers 1D shock count (not a countermodel to the rule, a different
count):**
If a 1D flow's downstream state per tick is determined by `k` binary shock parameters (`O(1)`,
independent of `Re`):
1. `regCount W C t ≤ (k : ℝ)`;
2. When all `2^k` shock parameter states are realized on a full downstream state space (`hCap`,
   `hFreshImage`), `regCount W C t = (k : ℝ)`, `mergesPerTick W C t = (k : ℝ)`, and the **exact
   same Landauer rule** yields `bath.kT * Real.log 2 * (k : ℝ) ≤ (bridge.run (t + 1)).totalHeat`
   (and `≤ tickBridge.tickRun.totalHeat`);
3. Yet for any `c > 0`, `D > 0`, and all sufficiently large `Re`, `regCount W C t < c * Re^(3D/(1+D))`.
The thermodynamic rule (`heat ≥ k_B T ln 2 * Reg(t)`) is identical; only the physical registration
count `Reg(t)` differs. -/
theorem burgers_shock_registration_check
    {Omega O M Cell : Type*} [DecidableEq Cell] [Fintype Cell] [Fintype M] [Nonempty M]
    {bath : Landauer.ThermalBath}
    (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) (t k : ℕ)
    (hFinT : (realizedHistories W C t).Finite)
    (hFinS : (realizedHistories W C (t + 1)).Finite)
    (param : (Fin k → Bool) → O)
    (hParam : tickImage W C t ⊆ Set.range param) :
    regCount W C t ≤ (k : ℝ) ∧
    ((tickImage W C t).ncard = 2 ^ k →
      Fintype.card M ≤ histCount W C t →
      (∀ h ∈ realizedHistories W C t, ∀ o ∈ tickImage W C t,
        ∃ w : Omega, history W C t w = h ∧ C.obs (W.T^[t] w) = o) →
      regCount W C t = (k : ℝ) ∧
      mergesPerTick W C t = (k : ℝ) ∧
      (∀ bridge : CutThermodynamicBridge W C Cell bath,
        bath.kT * Real.log 2 * (k : ℝ) ≤ (bridge.run (t + 1)).totalHeat) ∧
      (∀ tickBridge : TickThermodynamicBridge W C t Cell bath,
        bath.kT * Real.log 2 * (k : ℝ) ≤ tickBridge.tickRun.totalHeat)) ∧
    (∀ {c D : ℝ}, 0 < c → 0 < D →
      ∀ᶠ Re : ℝ in atTop, regCount W C t < c * Re ^ ((3 * D) / (1 + D))) := by
  have hFinImg : (tickImage W C t).Finite := hFinS.image tickObsMap
  have hCardLe : (tickImage W C t).ncard ≤ 2 ^ k := by
    have hRangeFin : (Set.range param).Finite := Set.finite_range param
    have h1 : (tickImage W C t).ncard ≤ (Set.range param).ncard :=
      Set.ncard_le_ncard hParam hRangeFin
    have h2 : (Set.range param).ncard ≤ 2 ^ k := by
      rw [← Set.image_univ]
      calc
        (param '' Set.univ).ncard ≤ (Set.univ : Set (Fin k → Bool)).ncard :=
          Set.ncard_image_le (Set.toFinite _)
        _ = 2 ^ k := by simp [Nat.card_eq_fintype_card, Fintype.card_bool]
    exact h1.trans h2
  have hRegLe : regCount W C t ≤ (k : ℝ) := by
    unfold regCount
    by_cases h0 : (tickImage W C t).ncard = 0
    · rw [h0, Nat.cast_zero, Real.logb_zero]
      exact Nat.cast_nonneg k
    · have hPos : (0 : ℝ) < ((tickImage W C t).ncard : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      have hLeR : ((tickImage W C t).ncard : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hCardLe
      have hlog := Real.logb_le_logb_of_le one_lt_two hPos hLeR
      rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hlog
  refine ⟨hRegLe, ?_, ?_⟩
  · intro hEqCard hCap hFreshImage
    have hRegEq : regCount W C t = (k : ℝ) := by
      unfold regCount
      rw [hEqCard, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two, mul_one]
    have hFull := full_downstream_merges_ge_regCount W C hFinT hFinS hCap hFreshImage
    have hMergeEq : mergesPerTick W C t = (k : ℝ) := hFull.2.1.trans hRegEq
    refine ⟨hRegEq, hMergeEq, fun bridge => ?_, fun tb => ?_⟩
    · have hL := ((heat_per_tick_ge_landauer_merges W C t).2 bridge).2
      rwa [hMergeEq] at hL
    · have hL := ((heat_per_tick_ge_landauer_merges W C t).1 tb).2
      rwa [hMergeEq] at hL
  · intro c D hc hD
    have h1D : 0 < 1 + D := by linarith
    have hexp : 0 < (3 * D) / (1 + D) := div_pos (by linarith) h1D
    have htend : Tendsto (fun Re : ℝ => c * Re ^ ((3 * D) / (1 + D))) atTop atTop :=
      Tendsto.const_mul_atTop hc (tendsto_rpow_atTop hexp)
    filter_upwards [htend.eventually_gt_atTop (k : ℝ)] with Re hgt
    exact lt_of_le_of_lt hRegLe hgt

/-- **Consistency Check 2 — Reversible (no-merge) cut contributes zero Landauer heat:**
1. If a tick registers nothing new (`(tickImage W C t).ncard ≤ 1`), then `regCount W C t = 0`,
   `mergesPerTick W C t = 0`, and the Landauer heat floor from `Reg(t)` is `0`;
2. If the cut's one-step update `Function.uncurry C.u : M × O → M` is injective (no merges
   anywhere), then `histCount W C t ≤ Fintype.card M`, `cutTime W C t = 0`, and
   `mergesPerTick W C t = 0` at every step `t`;
3. Every reversible bijection `e : M ≃ M` on memory admits a valid `Landauer.ThermodynamicProcess`
   with `heat = 0`. -/
theorem reversible_cut_no_merge_zero_heat
    {Omega O M : Type*} [Fintype M] [Nonempty M]
    (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (bath : Landauer.ThermalBath) :
    (∀ t : ℕ, FiniteStepHistories W C → (tickImage W C t).ncard ≤ 1 →
      regCount W C t = 0 ∧
      mergesPerTick W C t = 0 ∧
      bath.kT * Real.log 2 * regCount W C t = 0) ∧
    (Function.Injective (Function.uncurry C.u) → FiniteStepHistories W C →
      ∀ t : ℕ, histCount W C t ≤ Fintype.card M ∧
        cutTime W C t = 0 ∧ mergesPerTick W C t = 0) ∧
    (∀ (e : M ≃ M) (q : Landauer.ProbDist M),
      ∃ proc : Landauer.ThermodynamicProcess (Ω := M) bath,
        proc.initial = q ∧ proc.final = q.mapEquiv e ∧ proc.heat = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t hFin hle1
    have hReg0 : regCount W C t = 0 := by
      unfold regCount
      interval_cases h : (tickImage W C t).ncard <;> simp
    have hFinImg : (tickImage W C t).Finite := (hFin (t + 1)).image tickObsMap
    have hUp : histCount W C (t + 1) ≤ histCount W C t := by
      have h := histCount_succ_le_mul_tickImage W C t (hFin t) hFinImg
      have h1 : histCount W C t * (tickImage W C t).ncard ≤ histCount W C t * 1 :=
        Nat.mul_le_mul_left _ hle1
      omega
    have hLo : histCount W C t ≤ histCount W C (t + 1) := histCount_mono W C hFin (Nat.le_succ t)
    have hEq : histCount W C (t + 1) = histCount W C t := le_antisymm hUp hLo
    have hMerge0 : mergesPerTick W C t = 0 := by
      unfold mergesPerTick cutTime mergedBitsLower
      rw [hEq, sub_self]
    exact ⟨hReg0, hMerge0, by rw [hReg0, mul_zero]⟩
  · intro hInj hFin
    obtain ⟨m₀⟩ := ‹Nonempty M›
    have hBound : ∀ s : ℕ, histCount W C s ≤ Fintype.card M := fun s => by
      by_contra hGt
      push Not at hGt
      have hNotInj := foldHistory_not_injOn_of_card_lt W C m₀ (hFin s) hGt
      exact hNotInj ((foldHistory_injective_of_uncurry_injective C m₀ hInj s).injOn)
    have hCut0 : ∀ s : ℕ, cutTime W C s = 0 := fun s => by
      unfold cutTime mergedBitsLower
      have hMpos : (0 : ℝ) < (Fintype.card M : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hM1 : (1 : ℝ) ≤ (Fintype.card M : ℝ) := by exact_mod_cast Fintype.card_pos (α := M)
      have hlogM : 0 ≤ Real.logb 2 (Fintype.card M : ℝ) := Real.logb_nonneg one_lt_two hM1
      by_cases hs0 : histCount W C s = 0
      · rw [hs0, Nat.cast_zero, Real.logb_zero]
        exact max_eq_left (by linarith)
      · have hsPos : (0 : ℝ) < (histCount W C s : ℝ) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs0)
        have hle : (histCount W C s : ℝ) ≤ (Fintype.card M : ℝ) := by exact_mod_cast hBound s
        have hlog := Real.logb_le_logb_of_le one_lt_two hsPos hle
        exact max_eq_left (by linarith)
    intro t
    exact ⟨hBound t, hCut0 t, by unfold mergesPerTick; rw [hCut0 (t + 1), hCut0 t, sub_self]⟩
  · intro e q
    exact ⟨{
      initial := q
      final := q.mapEquiv e
      heat := 0
      second_law := by
        apply Landauer.second_law_of_heat_ge_entropy_drop
        rw [Landauer.shannonEntropy_mapEquiv, sub_self, mul_zero]
    }, rfl, rfl, rfl⟩

end ConsistencyChecks

/-! ## Section 5: `ω` / Map-Territory Corollary (Honest for General `D`) -/

section MapTerritoryAndOmega

/-- **Map-Territory Monotonicity of `regCount`:**
Any process `(W_sim, C_sim)` at tick `t_sim` whose downstream output determines the flow's
distinguishable downstream states via a decoder `decode : O_sim → O_flow`
(`tickImage W_flow C_flow t ⊆ decode '' tickImage W_sim C_sim t_sim`) has at least as large a
registration count: `regCount W_flow C_flow t ≤ regCount W_sim C_sim t_sim`. -/
theorem reproducing_process_regCount_ge
    {Omega₁ O₁ M₁ Omega₂ O₂ M₂ : Type*} [Fintype M₁] [Fintype M₂]
    (W_flow : ReversibleWhole Omega₁) (C_flow : FiniteCut Omega₁ O₁ M₁) (t : ℕ)
    (W_sim : ReversibleWhole Omega₂) (C_sim : FiniteCut Omega₂ O₂ M₂) (t_sim : ℕ)
    (hFinSim : (tickImage W_sim C_sim t_sim).Finite)
    (decode : O₂ → O₁)
    (hRepro : tickImage W_flow C_flow t ⊆ decode '' tickImage W_sim C_sim t_sim) :
    regCount W_flow C_flow t ≤ regCount W_sim C_sim t_sim := by
  have hCardLe : (tickImage W_flow C_flow t).ncard ≤ (tickImage W_sim C_sim t_sim).ncard := by
    calc
      (tickImage W_flow C_flow t).ncard
          ≤ (decode '' tickImage W_sim C_sim t_sim).ncard :=
            Set.ncard_le_ncard hRepro (hFinSim.image decode)
      _ ≤ (tickImage W_sim C_sim t_sim).ncard :=
            Set.ncard_image_le hFinSim
  unfold regCount
  by_cases h0 : (tickImage W_flow C_flow t).ncard = 0
  · rw [h0, Nat.cast_zero, Real.logb_zero]
    by_cases hS0 : (tickImage W_sim C_sim t_sim).ncard = 0
    · rw [hS0, Nat.cast_zero, Real.logb_zero]
    · have h1 : (1 : ℝ) ≤ ((tickImage W_sim C_sim t_sim).ncard : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hS0
      exact Real.logb_nonneg one_lt_two h1
  · have hPos : (0 : ℝ) < ((tickImage W_flow C_flow t).ncard : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    have hLeR : ((tickImage W_flow C_flow t).ncard : ℝ) ≤
        ((tickImage W_sim C_sim t_sim).ncard : ℝ) := by exact_mod_cast hCardLe
    exact Real.logb_le_logb_of_le one_lt_two hPos hLeR

/-- **Map-Territory Landauer Floor (general active-set dimension `D`):**
Any simulation/process `(W_sim, C_sim)` whose downstream output determines the flow's
distinguishable downstream facts (`tickImage W_flow C_flow t ⊆ decode '' tickImage W_sim C_sim t_sim`)
inherits the flow's active-set registration floor `c * Re^(3D / (1 + D))` and, on a full downstream
state space, pays the **exact same Landauer heat floor**
`c * (k_B T ln 2) * Re^(3D / (1 + D)) ≤ totalHeat`. -/
theorem reproducing_process_active_heat_floor
    {Omega₁ O₁ M₁ Omega₂ O₂ M₂ Cell : Type*}
    [Fintype M₁] [Fintype M₂] [Nonempty M₂] [DecidableEq Cell] [Fintype Cell]
    {bath : Landauer.ThermalBath}
    (W_flow : ReversibleWhole Omega₁) (C_flow : FiniteCut Omega₁ O₁ M₁) (t : ℕ)
    {Re D : ℝ} (A : ActiveRegistrations W_flow C_flow t Re D)
    (W_sim : ReversibleWhole Omega₂) (C_sim : FiniteCut Omega₂ O₂ M₂) (t_sim : ℕ)
    (hFinT_sim : (realizedHistories W_sim C_sim t_sim).Finite)
    (hFinS_sim : (realizedHistories W_sim C_sim (t_sim + 1)).Finite)
    (hCap_sim : Fintype.card M₂ ≤ histCount W_sim C_sim t_sim)
    (hFresh_sim : ∀ h ∈ realizedHistories W_sim C_sim t_sim, ∀ o ∈ tickImage W_sim C_sim t_sim,
      ∃ w : Omega₂, history W_sim C_sim t_sim w = h ∧ C_sim.obs (W_sim.T^[t_sim] w) = o)
    (decode : O₂ → O₁)
    (hRepro : tickImage W_flow C_flow t ⊆ decode '' tickImage W_sim C_sim t_sim)
    (bridge_sim : CutThermodynamicBridge W_sim C_sim Cell bath) :
    A.c * Re ^ ((3 * D) / (1 + D)) ≤ regCount W_sim C_sim t_sim ∧
    A.c * (bath.kT * Real.log 2) * Re ^ ((3 * D) / (1 + D)) ≤
      (bath.kT * Real.log 2) * mergesPerTick W_sim C_sim t_sim ∧
    A.c * (bath.kT * Real.log 2) * Re ^ ((3 * D) / (1 + D)) ≤
      (bridge_sim.run (t_sim + 1)).totalHeat := by
  have hFinSim : (tickImage W_sim C_sim t_sim).Finite := hFinS_sim.image tickObsMap
  have hRegSim : A.c * Re ^ ((3 * D) / (1 + D)) ≤ regCount W_sim C_sim t_sim :=
    A.regCount_ge.trans
      (reproducing_process_regCount_ge W_flow C_flow t W_sim C_sim t_sim hFinSim decode hRepro)
  have hFull := full_downstream_merges_ge_regCount W_sim C_sim hFinT_sim hFinS_sim hCap_sim hFresh_sim
  have hMergeSim : A.c * Re ^ ((3 * D) / (1 + D)) ≤ mergesPerTick W_sim C_sim t_sim :=
    hRegSim.trans hFull.2.2
  have hlandPos : 0 ≤ bath.kT * Real.log 2 :=
    (mul_pos bath.kT_pos (Real.log_pos one_lt_two)).le
  have hHeat1 : A.c * (bath.kT * Real.log 2) * Re ^ ((3 * D) / (1 + D)) ≤
      (bath.kT * Real.log 2) * mergesPerTick W_sim C_sim t_sim := by
    have hmul := mul_le_mul_of_nonneg_left hMergeSim hlandPos
    linarith
  have hHeat2 : (bath.kT * Real.log 2) * mergesPerTick W_sim C_sim t_sim ≤
      (bridge_sim.run (t_sim + 1)).totalHeat :=
    ((heat_per_tick_ge_landauer_merges W_sim C_sim t_sim).2 bridge_sim).2
  exact ⟨hRegSim, hHeat1, hHeat1.trans hHeat2⟩

/-- **Space-filling `D = 3` map-territory corollary (`c * Re^(9/4)` floor):**
At `D = 3`, any process reproducing the flow's downstream facts has `Reg ≥ c * Re^(9/4)` and pays
`≥ c * (k_B T ln 2) * Re^(9/4)` per tick. -/
theorem reproducing_process_nine_fourths_floor
    {Omega₁ O₁ M₁ Omega₂ O₂ M₂ Cell : Type*}
    [Fintype M₁] [Fintype M₂] [Nonempty M₂] [DecidableEq Cell] [Fintype Cell]
    {bath : Landauer.ThermalBath}
    (W_flow : ReversibleWhole Omega₁) (C_flow : FiniteCut Omega₁ O₁ M₁) (t : ℕ)
    {Re : ℝ} (A : ActiveRegistrations W_flow C_flow t Re 3)
    (W_sim : ReversibleWhole Omega₂) (C_sim : FiniteCut Omega₂ O₂ M₂) (t_sim : ℕ)
    (hFinT_sim : (realizedHistories W_sim C_sim t_sim).Finite)
    (hFinS_sim : (realizedHistories W_sim C_sim (t_sim + 1)).Finite)
    (hCap_sim : Fintype.card M₂ ≤ histCount W_sim C_sim t_sim)
    (hFresh_sim : ∀ h ∈ realizedHistories W_sim C_sim t_sim, ∀ o ∈ tickImage W_sim C_sim t_sim,
      ∃ w : Omega₂, history W_sim C_sim t_sim w = h ∧ C_sim.obs (W_sim.T^[t_sim] w) = o)
    (decode : O₂ → O₁)
    (hRepro : tickImage W_flow C_flow t ⊆ decode '' tickImage W_sim C_sim t_sim)
    (bridge_sim : CutThermodynamicBridge W_sim C_sim Cell bath) :
    A.c * Re ^ ((9 : ℝ) / 4) ≤ regCount W_sim C_sim t_sim ∧
    A.c * (bath.kT * Real.log 2) * Re ^ ((9 : ℝ) / 4) ≤
      (bridge_sim.run (t_sim + 1)).totalHeat := by
  have h := reproducing_process_active_heat_floor W_flow C_flow t A W_sim C_sim t_sim
    hFinT_sim hFinS_sim hCap_sim hFresh_sim decode hRepro bridge_sim
  have h94 : ((3 : ℝ) * 3) / (1 + 3) = (9 : ℝ) / 4 := by norm_num
  rw [h94] at h
  exact ⟨h.1, h.2.2⟩

/-- **Honest general-`D` `ω` dichotomy (never assuming `ω = 9/4` to define the matrix side):**
Suppose a process embeds an `n × n` matrix product with matrix-side Reynolds exponent `α`
(`n ~ Re^α`) and unknown matrix-multiplication exponent `ω > 0` inside the flow's active
registration budget `Re^(3D / (1 + D))` (`ω * α ≤ 3D / (1 + D)`). Then without assuming `ω = 9/4`:
1. Either `α < 1` (the matrix side realized per tick scales strictly below `Re`), **or**
   `ω ≤ 3D / (1 + D)`;
2. Whenever `0 < D < 3` (intermittent active support):
   - realizing `1 ≤ α` forces `ω < 9/4` strictly, and
   - if `9/4 ≤ ω`, then necessarily `α < 1`;
3. At space-filling `D = 3` and `α = 1`, exact saturation `ω * α = 3D / (1 + D)` holds iff
   `ω = 9/4`. -/
theorem honest_omega_active_dichotomy {D ω α : ℝ} (hD : 0 < D) (hω : 0 < ω)
    (hBudget : ω * α ≤ (3 * D) / (1 + D)) :
    (α < 1 ∨ ω ≤ (3 * D) / (1 + D)) ∧
    (D < 3 → 1 ≤ α → ω < (9 : ℝ) / 4) ∧
    (D < 3 → (9 : ℝ) / 4 ≤ ω → α < 1) ∧
    (D = 3 → α = 1 → (ω * α = (3 * D) / (1 + D) ↔ ω = (9 : ℝ) / 4)) := by
  have hDich : α < 1 ∨ ω ≤ (3 * D) / (1 + D) := by
    by_cases hα : α < 1
    · exact Or.inl hα
    · right
      have h1 : 1 ≤ α := not_lt.mp hα
      have hle : ω ≤ ω * α := by nlinarith
      exact hle.trans hBudget
  refine ⟨hDich, ?_, ?_, ?_⟩
  · intro hDlt hα1
    have hlt94 : (3 * D) / (1 + D) < (9 : ℝ) / 4 :=
      (active_exponent_vs_nine_fourths hD).2.1.mpr hDlt
    have hle : ω ≤ ω * α := by nlinarith
    linarith
  · intro hDlt hω94
    have hlt94 : (3 * D) / (1 + D) < (9 : ℝ) / 4 :=
      (active_exponent_vs_nine_fourths hD).2.1.mpr hDlt
    by_contra hα
    have h1 : 1 ≤ α := not_lt.mp hα
    have hle : ω ≤ ω * α := by nlinarith
    linarith
  · rintro rfl rfl
    norm_num

end MapTerritoryAndOmega

end

end Unification.RegistrationCount

-- Axiom audit for every theorem in Unification.RegistrationCount
#print axioms Unification.RegistrationCount.ThresholdRegister.subthreshold_iff_not_crosses
#print axioms Unification.RegistrationCount.ThresholdRegister.crosses_iff_not_subthreshold
#print axioms Unification.RegistrationCount.ThresholdRegister.step_of_crosses
#print axioms Unification.RegistrationCount.ThresholdRegister.step_of_subthreshold
#print axioms Unification.RegistrationCount.ThresholdRegister.stepEquiv_of_subthreshold_apply
#print axioms Unification.RegistrationCount.ThresholdRegister.crossingCount_zero_iff
#print axioms Unification.RegistrationCount.ThresholdRegister.crossingCount_pos_iff
#print axioms Unification.RegistrationCount.ThresholdRegister.subthreshold_reversible_pass_through
#print axioms Unification.RegistrationCount.ThresholdRegister.subthreshold_preserves_history_injectivity
#print axioms Unification.RegistrationCount.ThresholdRegister.superthreshold_exports_to_whole
#print axioms Unification.RegistrationCount.ThresholdRegister.superthreshold_merges_and_costs_landauer
#print axioms Unification.RegistrationCount.ThresholdRegister.step_injective_iff_subthreshold
#print axioms Unification.RegistrationCount.ThresholdRegister.runEquiv_of_all_subthreshold_apply
#print axioms Unification.RegistrationCount.ThresholdRegister.runState_const_of_exists_crosses
#print axioms Unification.RegistrationCount.ThresholdRegister.runState_injective_iff_no_crossing
#print axioms Unification.RegistrationCount.ThresholdRegister.threshold_run_regCount_eq_crossings
#print axioms Unification.RegistrationCount.ThresholdRegister.zeroBarrier_registers_every_pulse
#print axioms Unification.RegistrationCount.ThresholdRegister.infiniteBarrier_registers_none_gravity_wave
#print axioms Unification.RegistrationCount.tickImage_eq_range
#print axioms Unification.RegistrationCount.regCount_nonneg
#print axioms Unification.RegistrationCount.mergesPerTick_nonneg
#print axioms Unification.RegistrationCount.heat_per_tick_ge_landauer_merges
#print axioms Unification.RegistrationCount.histCount_succ_le_mul_tickImage
#print axioms Unification.RegistrationCount.full_downstream_merges_ge_regCount
#print axioms Unification.RegistrationCount.full_downstream_displacement_pigeonhole
#print axioms Unification.RegistrationCount.premiseP_implies_regCount_ge
#print axioms Unification.RegistrationCount.simultaneousCutRun_implies_regCount_ge
#print axioms Unification.RegistrationCount.regCount_eq_without_injection
#print axioms Unification.RegistrationCount.active_eddy_laws
#print axioms Unification.RegistrationCount.active_cutoff_balance_iff
#print axioms Unification.RegistrationCount.active_cell_count_eq
#print axioms Unification.RegistrationCount.active_exponent_vs_nine_fourths
#print axioms Unification.RegistrationCount.ActiveCascadeCutoff.reynolds_pos
#print axioms Unification.RegistrationCount.ActiveCascadeCutoff.cutoffRatio_pos
#print axioms Unification.RegistrationCount.ActiveCascadeCutoff.largeEddyTime_pos
#print axioms Unification.RegistrationCount.ActiveCascadeCutoff.cutoffRatio_eq
#print axioms Unification.RegistrationCount.ActiveCascadeCutoff.activeCells_eq
#print axioms Unification.RegistrationCount.ActiveCascadeCutoff.spacetime_registrations_per_turnover
#print axioms Unification.RegistrationCount.k41_ledger_spacetime_eleven_fourths
#print axioms Unification.RegistrationCount.ActiveRegistrations.activeCoords_eq_reynolds
#print axioms Unification.RegistrationCount.ActiveRegistrations.regCount_ge
#print axioms Unification.RegistrationCount.ActiveRegistrations.regCount_ge_nine_fourths
#print axioms Unification.RegistrationCount.multifractal_legendre_nine_fourths_criterion
#print axioms Unification.RegistrationCount.multifractal_strictConcave_implies_lt_nine_fourths
#print axioms Unification.RegistrationCount.registrationHorizonThreshold_pos
#print axioms Unification.RegistrationCount.gt_registrationHorizonThreshold_implies
#print axioms Unification.RegistrationCount.cut_clock_interlock_from_registration
#print axioms Unification.RegistrationCount.cut_clock_interlock_from_ledger_registration
#print axioms Unification.RegistrationCount.burgers_shock_registration_check
#print axioms Unification.RegistrationCount.reversible_cut_no_merge_zero_heat
#print axioms Unification.RegistrationCount.reproducing_process_regCount_ge
#print axioms Unification.RegistrationCount.reproducing_process_active_heat_floor
#print axioms Unification.RegistrationCount.reproducing_process_nine_fourths_floor
#print axioms Unification.RegistrationCount.honest_omega_active_dichotomy
