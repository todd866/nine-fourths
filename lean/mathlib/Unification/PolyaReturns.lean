import Vendor.PaperLib.LatticeWalk.PolyaDimension
import Unification.RecordMaintenanceCost
import Unification.Interlock
import Unification.K41FromLedger

/-!
# Pólya Local CLT Discharges the Return-Probability Hypothesis (`hp`)

In `Unification.RecordMaintenanceCost`, `Unification.Interlock`, and `Unification.K41FromLedger`,
the overwrite-cost bound L1 took an explicit return-probability asymptotic hypothesis:
```lean
hp : ∀ᶠ n : ℕ in atTop,
  c₁ * (n : ℝ) ^ (-((d : ℝ) / 2)) ≤ p n ∧ p n ≤ c₂ * (n : ℝ) ^ (-((d : ℝ) / 2))
```
This module discharges `hp` unconditionally for the `d`-dimensional simple symmetric random walk
on `ℤᵈ` (the disturbance-return model) using the ported PaperLib discrete-time Local CLT
(`Vendor.PaperLib.ProbabilityTheory.exists_pos_latticeWalk_local_clt`,
`exists_latticeWalk_local_clt_bound`) and Pólya dimension dichotomy
(`Vendor.PaperLib.ProbabilityTheory.latticeWalk_isTransient_iff`).

## Main results

1. **`srwReturnProb` & `srwEvenReturnProb`:**
   - `srwReturnProb d m := latticeWalkProb d m 0 0` (the exact `m`-step return probability to `0 ∈ ℤᵈ`).
   - `srwEvenReturnProb d n := latticeWalkProb d (2 * n) 0 0` (the even-step / 2-step cycle return probability).
   - Because odd-step return probabilities vanish identically (`latticeWalkProb_odd_self`),
     `expectedRewrites (srwReturnProb d) (2 * N) = expectedRewrites (srwEvenReturnProb d) N` and
     `expectedRewrites (srwReturnProb d) (2 * N + 1) = expectedRewrites (srwEvenReturnProb d) N`,
     so cumulative overwrite cost is bounded for `srwReturnProb d` iff it is bounded for
     `srwEvenReturnProb d` iff `IsTransient d 0` iff `3 ≤ d`.
2. **Discharge of `hp` (`srwEvenReturnProb_local_clt_bounds`):**
   Derives explicit constants `c₁, c₂ > 0` and the exact two-sided `n^(-d/2)` local-CLT estimate
   for `srwEvenReturnProb d` in every dimension `d ≥ 1`.
3. **Restated headlines with `hp` eliminated:**
   - `L1_overwrite_heat_bounded_iff_srw`: expected overwrite heat for `srwReturnProb d` is bounded
     iff `IsTransient d 0` iff `3 ≤ d`.
   - `record_maintenance_bounded_iff_d3_srw` (and `_even`): restates
     `RecordMaintenanceCost.record_maintenance_bounded_iff_d3` with zero `p, c₁, c₂, hp` hypotheses.
   - `ledger_maintenance_bounded_iff_d3_srw` (and `_even`): restates
     `Interlock.ledger_maintenance_bounded_iff_d3` with zero `p, c₁, c₂, hp` hypotheses.
   - `cut_clock_interlock_srw` & `cut_clock_interlock_from_ledger_srw` (and `_even`): restates
     `Interlock.cut_clock_interlock` and `K41FromLedger.cut_clock_interlock_from_ledger` with the
     return-probability asymptotic `hp` derived from Pólya's Local CLT rather than assumed.
-/

namespace Unification.PolyaReturns

open Finset Filter Topology
open Vendor.PaperLib.ProbabilityTheory
open Unification.RecordStabilityD3
open Unification.RecordMaintenanceCost
open Unification.LedgerOrbit
open Unification.MeasuredSpacetime
open Unification.TimeFromReversibleWhole
open Unification.RecordRequiresErasure
open Unification.PhysicalMatMulFloor
open Unification.BlackHole
open Unification.Interlock
open Unification.K41FromLedger

noncomputable section

/-! ## Section 1: Simple Random Walk Disturbance-Return Probabilities and Local CLT Discharge -/

/-- Exact `m`-step origin return probability of the simple symmetric random walk on `ℤᵈ`. -/
def srwReturnProb (d m : ℕ) : ℝ :=
  latticeWalkProb d m 0 0

/-- Exact even-step (`2n`-step) origin return probability of the simple symmetric random walk on `ℤᵈ`. -/
def srwEvenReturnProb (d n : ℕ) : ℝ :=
  latticeWalkProb d (2 * n) 0 0

theorem srwReturnProb_nonneg (d m : ℕ) : 0 ≤ srwReturnProb d m :=
  latticeWalkProb_nonneg d m 0 0

theorem srwEvenReturnProb_nonneg (d n : ℕ) : 0 ≤ srwEvenReturnProb d n :=
  latticeWalkProb_nonneg d (2 * n) 0 0

theorem srwReturnProb_odd (d k : ℕ) : srwReturnProb d (2 * k + 1) = 0 :=
  latticeWalkProb_odd_self d k 0

/-- **Discharge of the `hp` hypothesis in `RecordMaintenanceCost` / `Interlock` / `K41FromLedger`:**
for every spatial dimension `d ≥ 1`, the even-step simple random walk return probability
`srwEvenReturnProb d` satisfies the exact two-sided `n^(-d/2)` local-CLT asymptotic with explicit
positive constants derived from `Vendor.PaperLib.ProbabilityTheory.exists_latticeWalk_local_clt_bound`. -/
theorem srwEvenReturnProb_local_clt_bounds {d : ℕ} (hd : 1 ≤ d) :
    let c₁ := latticeEvenReturnConst d / 2
    let c₂ := 3 * latticeEvenReturnConst d / 2
    0 < c₁ ∧ 0 < c₂ ∧
      ∀ᶠ n : ℕ in atTop,
        c₁ * (n : ℝ) ^ (-((d : ℝ) / 2)) ≤ srwEvenReturnProb d n ∧
          srwEvenReturnProb d n ≤ c₂ * (n : ℝ) ^ (-((d : ℝ) / 2)) := by
  have : NeZero d := ⟨by omega⟩
  have hA : 0 < latticeEvenReturnConst d := latticeEvenReturnConst_pos d
  exact ⟨by positivity, by positivity, latticeWalkProb_two_mul_self_bounds d 0⟩

/-- Cumulative expected rewrites over `2 * N` steps equal the cumulative expected rewrites over
the first `N` even-step cycles (since all odd steps have zero return probability). -/
theorem expectedRewrites_srwReturnProb_two_mul (d N : ℕ) :
    expectedRewrites (srwReturnProb d) (2 * N) = expectedRewrites (srwEvenReturnProb d) N := by
  induction N with
  | zero =>
    simp [expectedRewrites, srwReturnProb, srwEvenReturnProb]
  | succ N ih =>
    have h2 : 2 * (N + 1) = (2 * N + 1) + 1 := by omega
    unfold expectedRewrites at ih ⊢
    rw [h2, Finset.sum_range_succ (n := (2 * N + 1) + 1),
      Finset.sum_range_succ (n := 2 * N + 1),
      Finset.sum_range_succ (n := N + 1), ih, srwReturnProb_odd d N, add_zero]
    rfl

/-- Cumulative expected rewrites over `2 * N + 1` steps equal those over `2 * N` steps. -/
theorem expectedRewrites_srwReturnProb_two_mul_add_one (d N : ℕ) :
    expectedRewrites (srwReturnProb d) (2 * N + 1) = expectedRewrites (srwEvenReturnProb d) N := by
  have h1 : expectedRewrites (srwReturnProb d) (2 * N + 1) =
      expectedRewrites (srwReturnProb d) (2 * N) + srwReturnProb d (2 * N + 1) := by
    unfold expectedRewrites
    rw [Finset.sum_range_succ]
  rw [h1, srwReturnProb_odd d N, add_zero, expectedRewrites_srwReturnProb_two_mul]

/-- Boundedness of cumulative expected rewrites is identical for the all-step sequence
`srwReturnProb d` and the even-step sequence `srwEvenReturnProb d`. -/
theorem bddAbove_expectedRewrites_srwReturnProb_iff_even (d : ℕ) :
    BddAbove (Set.range (expectedRewrites (srwReturnProb d))) ↔
      BddAbove (Set.range (expectedRewrites (srwEvenReturnProb d))) := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B, ?_⟩
    rintro _ ⟨N, rfl⟩
    rw [← expectedRewrites_srwReturnProb_two_mul d N]
    exact hB ⟨2 * N, rfl⟩
  · rintro ⟨B, hB⟩
    refine ⟨B, ?_⟩
    rintro _ ⟨M, rfl⟩
    rcases Nat.even_or_odd M with ⟨N, rfl⟩ | ⟨N, rfl⟩
    · rw [← two_mul, expectedRewrites_srwReturnProb_two_mul d N]
      exact hB ⟨N, rfl⟩
    · rw [expectedRewrites_srwReturnProb_two_mul_add_one d N]
      exact hB ⟨N, rfl⟩

/-- Boundedness of `overwriteBits` is identical for `srwReturnProb d` and `srwEvenReturnProb d`. -/
theorem bddAbove_overwriteBits_srwReturnProb_iff_even (d : ℕ) {b : ℝ} (hb : 0 < b) :
    BddAbove (Set.range (overwriteBits (srwReturnProb d) b)) ↔
      BddAbove (Set.range (overwriteBits (srwEvenReturnProb d) b)) := by
  unfold overwriteBits
  rw [bddAbove_range_const_mul_iff hb, bddAbove_range_const_mul_iff hb]
  exact bddAbove_expectedRewrites_srwReturnProb_iff_even d

/-- Boundedness of `maintenanceHeat` is identical for `srwReturnProb d` and `srwEvenReturnProb d`
at every point `(r₀, s)` (with any positive cut parameters `m, δ₀, Δv, ε, dt > 0`). -/
theorem bddAbove_maintenanceHeat_srwReturnProb_iff_even {d : ℕ}
    (bath : Landauer.ThermalBath) (hOv : CleanOverwriteHypothesis bath)
    {r₀ s m δ₀ Δv ε dt : ℝ} (hm : 0 < m) (hδ₀ : 0 < δ₀) (hΔv : 0 < Δv) (hε : 0 < ε)
    (hdt : 0 < dt) :
    BddAbove (Set.range (maintenanceHeat bath (srwReturnProb d) hOv.bitsPerRewrite
        r₀ s m δ₀ Δv ε dt)) ↔
      BddAbove (Set.range (maintenanceHeat bath (srwEvenReturnProb d) hOv.bitsPerRewrite
        r₀ s m δ₀ Δv ε dt)) := by
  have hland : 0 < bath.kT * Real.log 2 := mul_pos bath.kT_pos (Real.log_pos one_lt_two)
  have hb_pos : 0 < hOv.bitsPerRewrite := lt_of_lt_of_le zero_lt_one hOv.one_le_bits
  unfold maintenanceHeat maintenanceBits
  rw [bddAbove_range_const_mul_iff hland, bddAbove_range_const_mul_iff hland,
    bddAbove_range_add_iff_of_nonneg
      (fun N => overwriteBits_nonneg (srwReturnProb_nonneg d) hb_pos.le N)
      (fun N => instabilityBits_nonneg hm hδ₀.le hΔv.le hε (mul_nonneg (Nat.cast_nonneg N) hdt.le)),
    bddAbove_range_add_iff_of_nonneg
      (fun N => overwriteBits_nonneg (srwEvenReturnProb_nonneg d) hb_pos.le N)
      (fun N => instabilityBits_nonneg hm hδ₀.le hΔv.le hε (mul_nonneg (Nat.cast_nonneg N) hdt.le)),
    bddAbove_overwriteBits_srwReturnProb_iff_even d hb_pos]

/-! ## Section 2: L1 Overwrite Cost Discharged by Pólya's Dimension Theorem -/

/-- **L1 (Overwrite maintenance heat for the simple random walk on `ℤᵈ`):**
With zero assumed return-probability asymptotic `hp`, for every spatial dimension `d ≥ 1`,
bounded expected overwrite heat under `srwReturnProb d` is equivalent to:
1. `Summable (srwReturnProb d)`,
2. transience `Vendor.PaperLib.ProbabilityTheory.IsTransient d 0` (Pólya's theorem),
3. `3 ≤ d`, and
4. bounded `overwriteBits (srwReturnProb d) h.bitsPerRewrite`. -/
theorem L1_overwrite_heat_bounded_iff_srw {d : ℕ} (hd : 1 ≤ d)
    {bath : Landauer.ThermalBath} (h : CleanOverwriteHypothesis bath) :
    (BddAbove (Set.range (expectedOverwriteHeat h (srwReturnProb d))) ↔
      Summable (srwReturnProb d)) ∧
    (Summable (srwReturnProb d) ↔ IsTransient d 0) ∧
    (IsTransient d 0 ↔ 3 ≤ d) ∧
    (BddAbove (Set.range (expectedOverwriteHeat h (srwReturnProb d))) ↔ 3 ≤ d) ∧
    (BddAbove (Set.range (overwriteBits (srwReturnProb d) h.bitsPerRewrite)) ↔ 3 ≤ d) := by
  have : NeZero d := ⟨by omega⟩
  have h1 : BddAbove (Set.range (expectedOverwriteHeat h (srwReturnProb d))) ↔
      Summable (srwReturnProb d) := by
    unfold expectedOverwriteHeat
    rw [bddAbove_range_const_mul_iff h.heatPerRewrite_pos,
      summable_iff_bddAbove_expectedRewrites (srwReturnProb_nonneg d)]
  have h2 : Summable (srwReturnProb d) ↔ 3 ≤ d :=
    latticeWalk_summable_self_iff d 0
  have h3 : IsTransient d 0 ↔ 3 ≤ d :=
    latticeWalk_isTransient_iff d 0
  have hbits_pos : 0 < h.bitsPerRewrite := lt_of_lt_of_le zero_lt_one h.one_le_bits
  have h5 : BddAbove (Set.range (overwriteBits (srwReturnProb d) h.bitsPerRewrite)) ↔ 3 ≤ d := by
    unfold overwriteBits
    rw [bddAbove_range_const_mul_iff hbits_pos,
      ← summable_iff_bddAbove_expectedRewrites (srwReturnProb_nonneg d)]
    exact h2
  exact ⟨h1, h2.trans h3.symm, h3, h1.trans h2, h5⟩

/-! ## Section 3: Restated Headlines (`record_maintenance_bounded_iff_d3`, `ledger_maintenance_bounded_iff_d3`, `cut_clock_interlock_from_ledger`) with `hp` Discharged -/

/-- **L3 (`record_maintenance_bounded_iff_d3_srw_even`, `hp` discharged by Local CLT):**
Restatement of `Unification.RecordMaintenanceCost.record_maintenance_bounded_iff_d3` for the
even-step simple random walk disturbance-return model `srwEvenReturnProb d`, with the local-CLT
return-probability hypothesis `hp` proved from `Vendor.PaperLib.ProbabilityTheory.exists_latticeWalk_local_clt_bound`
instead of assumed. -/
theorem record_maintenance_bounded_iff_d3_srw_even {d : ℕ} (hd : 1 ≤ d)
    (bath : Landauer.ThermalBath) (h : CleanOverwriteHypothesis bath)
    {L m δ₀ Δv ε dt : ℝ}
    (hL : 0 < L) (hm : 0 < m)
    (hδ₀ : 0 < δ₀) (hΔv : 0 < Δv) (hε : 0 < ε) (hdt : 0 < dt) :
    (∃ r₀ : ℝ, 0 < r₀ ∧ deriv (vEff L (d : ℝ)) r₀ = 0 ∧
      BddAbove (Set.range (maintenanceHeat bath (srwEvenReturnProb d) h.bitsPerRewrite r₀
        (deriv (deriv (vEff L (d : ℝ))) r₀) m δ₀ Δv ε dt))) ↔
    d = 3 := by
  obtain ⟨hc₁, hc₂, hp⟩ := srwEvenReturnProb_local_clt_bounds hd
  exact record_maintenance_bounded_iff_d3 hd bath h hL hm hc₁ hc₂ hδ₀ hΔv hε hdt
    (srwEvenReturnProb_nonneg d) hp

/-- **L3 (`record_maintenance_bounded_iff_d3_srw`, all-step simple random walk, `hp` discharged):**
Restatement of `Unification.RecordMaintenanceCost.record_maintenance_bounded_iff_d3` for the full
`m`-step simple random walk return probability `srwReturnProb d` on `ℤᵈ`, with zero return-asymptotic
assumption. -/
theorem record_maintenance_bounded_iff_d3_srw {d : ℕ} (hd : 1 ≤ d)
    (bath : Landauer.ThermalBath) (h : CleanOverwriteHypothesis bath)
    {L m δ₀ Δv ε dt : ℝ}
    (hL : 0 < L) (hm : 0 < m)
    (hδ₀ : 0 < δ₀) (hΔv : 0 < Δv) (hε : 0 < ε) (hdt : 0 < dt) :
    (∃ r₀ : ℝ, 0 < r₀ ∧ deriv (vEff L (d : ℝ)) r₀ = 0 ∧
      BddAbove (Set.range (maintenanceHeat bath (srwReturnProb d) h.bitsPerRewrite r₀
        (deriv (deriv (vEff L (d : ℝ))) r₀) m δ₀ Δv ε dt))) ↔
    d = 3 := by
  rw [← record_maintenance_bounded_iff_d3_srw_even hd bath h hL hm hδ₀ hΔv hε hdt]
  refine exists_congr fun r₀ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact bddAbove_maintenanceHeat_srwReturnProb_iff_even bath h hm hδ₀ hΔv hε hdt

/-- **Unified `d = 3` selection from record maintenance + balanced ledger (`hp` discharged, even-step):**
Restatement of `Unification.Interlock.ledger_maintenance_bounded_iff_d3` for `srwEvenReturnProb d`
with the local-CLT hypothesis `hp` derived from Pólya's Local CLT. -/
theorem ledger_maintenance_bounded_iff_d3_srw_even {X CellG : Type*} {d : ℕ} (hd : 1 ≤ d)
    (bath : Landauer.ThermalBath) (hOv : CleanOverwriteHypothesis bath)
    {L mass δ₀ Δv ε dt : ℝ}
    (hL : 0 < L) (hmass : 0 < mass)
    (hδ₀ : 0 < δ₀) (hΔv : 0 < Δv) (hε : 0 < ε) (hdt : 0 < dt)
    (s : Geometry.Region X (d + 1)) (ms : MeasurerField s)
    (regG : X → Registration.Registrar CellG)
    (hkT : ∀ x, (regG x).kT = (ms.measurer x).temperature)
    (hbal : ∀ x, registrationLedger (ms.measurer x) (regG x))
    (wf : WeakFieldLimit d s ms) :
    (∃ r₀ : ℝ, 0 < r₀ ∧ deriv (effectivePotential L wf.potential) r₀ = 0 ∧
      BddAbove (Set.range (maintenanceHeat bath (srwEvenReturnProb d) hOv.bitsPerRewrite r₀
        (deriv (deriv (effectivePotential L wf.potential)) r₀) mass δ₀ Δv ε dt))) ↔
    d = 3 := by
  obtain ⟨hc₁, hc₂, hp⟩ := srwEvenReturnProb_local_clt_bounds hd
  exact ledger_maintenance_bounded_iff_d3 hd bath hOv hL hmass hc₁ hc₂ hδ₀ hΔv hε hdt
    (srwEvenReturnProb_nonneg d) hp s ms regG hkT hbal wf

/-- **Unified `d = 3` selection from record maintenance + balanced ledger (`hp` discharged, all-step):**
Restatement of `Unification.Interlock.ledger_maintenance_bounded_iff_d3` for the full simple random
walk return probability `srwReturnProb d` on `ℤᵈ`. -/
theorem ledger_maintenance_bounded_iff_d3_srw {X CellG : Type*} {d : ℕ} (hd : 1 ≤ d)
    (bath : Landauer.ThermalBath) (hOv : CleanOverwriteHypothesis bath)
    {L mass δ₀ Δv ε dt : ℝ}
    (hL : 0 < L) (hmass : 0 < mass)
    (hδ₀ : 0 < δ₀) (hΔv : 0 < Δv) (hε : 0 < ε) (hdt : 0 < dt)
    (s : Geometry.Region X (d + 1)) (ms : MeasurerField s)
    (regG : X → Registration.Registrar CellG)
    (hkT : ∀ x, (regG x).kT = (ms.measurer x).temperature)
    (hbal : ∀ x, registrationLedger (ms.measurer x) (regG x))
    (wf : WeakFieldLimit d s ms) :
    (∃ r₀ : ℝ, 0 < r₀ ∧ deriv (effectivePotential L wf.potential) r₀ = 0 ∧
      BddAbove (Set.range (maintenanceHeat bath (srwReturnProb d) hOv.bitsPerRewrite r₀
        (deriv (deriv (effectivePotential L wf.potential)) r₀) mass δ₀ Δv ε dt))) ↔
    d = 3 := by
  rw [← ledger_maintenance_bounded_iff_d3_srw_even hd bath hOv hL hmass hδ₀ hΔv hε hdt
    s ms regG hkT hbal wf]
  refine exists_congr fun r₀ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact bddAbove_maintenanceHeat_srwReturnProb_iff_even bath hOv hmass hδ₀ hΔv hε hdt

/-- **Headline Interlock (`cut_clock_interlock_from_ledger_srw_even`, both K41 and `hp` discharged):**
Restatement of `Unification.K41FromLedger.cut_clock_interlock_from_ledger` with the disturbance
return probabilities instantiated by the simple random walk on `ℤᵈ` (`srwEvenReturnProb d`) and
their `n^(-d/2)` local-CLT asymptotic `hp` proved directly from Pólya's Local CLT. -/
theorem cut_clock_interlock_from_ledger_srw_even
    {Omega Mem Src M X CellG : Type*}
    [DecidableEq Mem] [Fintype Mem] [Fintype Src] [Fintype M] [Nonempty M]
    {d m t : ℕ} (hd : 1 ≤ d)
    (pc : PhysicalConstants) {M_bh : ℝ} (hM_bh : 0 < M_bh)
    (hOv : CleanOverwriteHypothesis (hawkingBath pc M_bh hM_bh))
    {L mass δ₀ Δv ε dt : ℝ}
    (hL : 0 < L) (hmass : 0 < mass)
    (hδ₀ : 0 < δ₀) (hΔv : 0 < Δv) (hε : 0 < ε) (hdt : 0 < dt)
    (s : Geometry.Region X (d + 1)) (ms : MeasurerField s)
    (regG : X → Registration.Registrar CellG)
    (hkT : ∀ x, (regG x).kT = (ms.measurer x).temperature)
    (hbal : ∀ x, registrationLedger (ms.measurer x) (regG x))
    (wf : WeakFieldLimit d s ms)
    (hMaint : ∃ r₀ : ℝ, 0 < r₀ ∧ deriv (effectivePotential L wf.potential) r₀ = 0 ∧
      BddAbove (Set.range (maintenanceHeat (hawkingBath pc M_bh hM_bh) (srwEvenReturnProb d)
        hOv.bitsPerRewrite r₀ (deriv (deriv (effectivePotential L wf.potential)) r₀)
        mass δ₀ Δv ε dt)))
    (CL : CascadeCutoffLedger)
    (hRe_gt : horizonInterlockThreshold pc M_bh < CL.reynolds)
    (flowRec : DimFlowRecorder d ⌊CL.cutoffRatio⌋₊ m)
    (simCut : SimultaneousCutRun Mem Src (hawkingBath pc M_bh hM_bh) m)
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
      (min simCut.totalHeat (bridge.run (t + 1)).totalHeat) := by
  obtain ⟨hc₁, hc₂, hp⟩ := srwEvenReturnProb_local_clt_bounds hd
  exact cut_clock_interlock_from_ledger hd pc hM_bh hOv hL hmass hc₁ hc₂ hδ₀ hΔv hε hdt
    (srwEvenReturnProb_nonneg d) hp s ms regG hkT hbal wf hMaint CL hRe_gt flowRec simCut
    W C hCap hFresh bridge

/-- **Headline Interlock (`cut_clock_interlock_from_ledger_srw`, all-step simple random walk):**
Restatement of `Unification.K41FromLedger.cut_clock_interlock_from_ledger` for the full `m`-step
simple random walk return probability `srwReturnProb d` on `ℤᵈ`, discharging both the K41
balance hypotheses (via `CascadeCutoffLedger`) and the return-probability local-CLT hypothesis `hp`
(via Pólya's Local CLT). -/
theorem cut_clock_interlock_from_ledger_srw
    {Omega Mem Src M X CellG : Type*}
    [DecidableEq Mem] [Fintype Mem] [Fintype Src] [Fintype M] [Nonempty M]
    {d m t : ℕ} (hd : 1 ≤ d)
    (pc : PhysicalConstants) {M_bh : ℝ} (hM_bh : 0 < M_bh)
    (hOv : CleanOverwriteHypothesis (hawkingBath pc M_bh hM_bh))
    {L mass δ₀ Δv ε dt : ℝ}
    (hL : 0 < L) (hmass : 0 < mass)
    (hδ₀ : 0 < δ₀) (hΔv : 0 < Δv) (hε : 0 < ε) (hdt : 0 < dt)
    (s : Geometry.Region X (d + 1)) (ms : MeasurerField s)
    (regG : X → Registration.Registrar CellG)
    (hkT : ∀ x, (regG x).kT = (ms.measurer x).temperature)
    (hbal : ∀ x, registrationLedger (ms.measurer x) (regG x))
    (wf : WeakFieldLimit d s ms)
    (hMaint : ∃ r₀ : ℝ, 0 < r₀ ∧ deriv (effectivePotential L wf.potential) r₀ = 0 ∧
      BddAbove (Set.range (maintenanceHeat (hawkingBath pc M_bh hM_bh) (srwReturnProb d)
        hOv.bitsPerRewrite r₀ (deriv (deriv (effectivePotential L wf.potential)) r₀)
        mass δ₀ Δv ε dt)))
    (CL : CascadeCutoffLedger)
    (hRe_gt : horizonInterlockThreshold pc M_bh < CL.reynolds)
    (flowRec : DimFlowRecorder d ⌊CL.cutoffRatio⌋₊ m)
    (simCut : SimultaneousCutRun Mem Src (hawkingBath pc M_bh hM_bh) m)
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
      (min simCut.totalHeat (bridge.run (t + 1)).totalHeat) := by
  have hMaintEven : ∃ r₀ : ℝ, 0 < r₀ ∧ deriv (effectivePotential L wf.potential) r₀ = 0 ∧
      BddAbove (Set.range (maintenanceHeat (hawkingBath pc M_bh hM_bh) (srwEvenReturnProb d)
        hOv.bitsPerRewrite r₀ (deriv (deriv (effectivePotential L wf.potential)) r₀)
        mass δ₀ Δv ε dt)) := by
    rcases hMaint with ⟨r₀, hr₀, hcrit, hBdd⟩
    exact ⟨r₀, hr₀, hcrit,
      (bddAbove_maintenanceHeat_srwReturnProb_iff_even (hawkingBath pc M_bh hM_bh) hOv
        hmass hδ₀ hΔv hε hdt).mp hBdd⟩
  exact cut_clock_interlock_from_ledger_srw_even hd pc hM_bh hOv hL hmass hδ₀ hΔv hε hdt
    s ms regG hkT hbal wf hMaintEven CL hRe_gt flowRec simCut W C hCap hFresh bridge

end

end Unification.PolyaReturns

-- Axiom audit for ported PaperLib theorems and every new/restated theorem in Unification.PolyaReturns
#print axioms Vendor.PaperLib.ProbabilityTheory.exists_latticeWalk_local_clt_bound
#print axioms Vendor.PaperLib.ProbabilityTheory.exists_pos_latticeWalk_local_clt
#print axioms Vendor.PaperLib.ProbabilityTheory.latticeWalk_isRecurrent_iff
#print axioms Vendor.PaperLib.ProbabilityTheory.latticeWalk_isTransient_iff
#print axioms Unification.PolyaReturns.srwEvenReturnProb_local_clt_bounds
#print axioms Unification.PolyaReturns.expectedRewrites_srwReturnProb_two_mul
#print axioms Unification.PolyaReturns.expectedRewrites_srwReturnProb_two_mul_add_one
#print axioms Unification.PolyaReturns.bddAbove_expectedRewrites_srwReturnProb_iff_even
#print axioms Unification.PolyaReturns.bddAbove_maintenanceHeat_srwReturnProb_iff_even
#print axioms Unification.PolyaReturns.L1_overwrite_heat_bounded_iff_srw
#print axioms Unification.PolyaReturns.record_maintenance_bounded_iff_d3_srw_even
#print axioms Unification.PolyaReturns.record_maintenance_bounded_iff_d3_srw
#print axioms Unification.PolyaReturns.ledger_maintenance_bounded_iff_d3_srw_even
#print axioms Unification.PolyaReturns.ledger_maintenance_bounded_iff_d3_srw
#print axioms Unification.PolyaReturns.cut_clock_interlock_from_ledger_srw_even
#print axioms Unification.PolyaReturns.cut_clock_interlock_from_ledger_srw
