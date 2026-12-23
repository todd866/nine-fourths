import Unification.NineFourthsTime
import Unification.RegistrationCoreCuts
import Unification.Landauer
import Unification.OmegaUpper

/-!
# Time from cancellation: the two nine-fourths built from the ontology

The whole is reversible; its amplitudes carry sign and cancel. Its cost for the bilinear job of
`n × n` matrix multiplication is the number of terms of a decomposition over a ring: `n ^ ω` for
the best one. A registration is a positive count and cannot be undone, so the record's carrier is
`ZeroSumFree`, and writing the same job into the record costs at least `n ^ 3` terms
(`NineFourthsTime.card_triples_le_rank`). Time is not an input here. The ticks per cell are
defined as the record's cost divided by the whole's cost; each cell's count is a
`RegistrationCore.TickCount`. Time is the cost of not cancelling.

## Status of each statement

* **THEOREM** (Lean, standard axioms only): every `theorem` below.
* **Named hypothesis**: `MatMulExponent ω`, the statement that the real bilinear-rank exponent
  with subtraction (`OmegaUpper.separatedOmega ℝ`) is `ω`. It is a `def` taken as an explicit
  argument. This library proves only `2 ≤ separatedOmega ℝ ≤ 9/4`
  (`OmegaUpper.separatedOmega_real_bounds`). The value `9/4`, `MatMulExponent (9 / 4)`, is an input
  here: it is proved in the private workshop repository at `OmegaNetworks/Closed.lean`
  (`separatedOmega_real`), and was in this repository up to the tag `before-slimming-2026-12-23`.
  Its external status is described in `docs/EXTERNAL_RESULTS.md`.
* **READING**: the module `docs/TIME_FROM_CANCELLATION.md`. Readings are not theorems.

## Contents

1. *The job and its two costs* (`CancellationJob`, `ticksPerCell`, `meanCount`). The mean of the
   cells' counts is a `TickCount`; once every triple is registered its value is
   `n ^ 3 / (whole cost)`, which is `ticksPerCell` for a least record
   (`meanCount_final_of_once`, `ticksPerCell_least`).
2. *No cancellation, no time.* A carrier that cancels cannot be a record
   (`zeroSumFree_ring_iff_subsingleton`). A whole that cannot cancel gives every cell at most one
   registration (`cellCount_le_one_of_noCancel`) and at most one tick per cell
   (`ticksPerCell_le_one_of_noCancel`). The size family `n ^ g` is unending iff `g > 0`
   (`sizeCount_unending_iff`). An adding register over a finite ring keeps the count zero
   (`ring_register_no_time`, from `change_without_time`); over a finite zero-sum-free carrier
   every nonzero write merges two memory states, the collapse that `tick_iff_collapse` counts
   (`zeroSumFree_write_merges`).
3. *Free ω.* Ticks `n ^ (3 - ω)`, cells `n ^ ω`, light cone iff `d = ω / (3 - ω)`, and
   `d = 3 ↔ ω = 9/4` (`lightCone_free_omega`, `dim_three_iff`). For the actual best whole over any
   field the ticks `n ^ 3 / R(n)` satisfy `n ^ (3 - ω - ε) / C ≤ ticks ≤ n ^ (3 - ω)`
   (`bestTicks_le`, `bestTicks_ge`). The sources of the two numbers that `CancellationMeet`
   writes as `3` and `9/4`: the least number of terms over a carrier that cannot cancel is
   `n ^ 3` (`record_least_cost`), and the
   record's volume exponent at `d = 3` is `separatedOmega ℝ`, with matching dimension `3`
   (`record_volume_eq_field_exponent`, given `MatMulExponent (9 / 4)`).
4. *The independent count.* The cascade ledger's crossing ticks equal `Re ^ (3 - ω)` iff
   `ω = 9/4` (`ledger_ticks_iff`), and equal `Re ^ (3 - separatedOmega ℝ)` given
   `MatMulExponent (9 / 4)` (`ledger_ticks_eq_rank_exponent`).
5. *The 27/16 route* (`fast_packing_undercounts`): packing `n ^ (9/4)` as work in a 3+1 light cone
   registers `n ^ (9/4)` events, fewer than any record of the job holds.
6. *The quarter.* `ticks · excess = n` exactly for the actual rank (`bestTicks_mul_excess`), with
   `1 ≤ ticks ≤ n` (`one_le_bestTicks`, `bestTicks_le_n`); at `ω = 9/4`, `3 - ω = 1 - (ω - 2)`.
7. *Thermodynamics* (`ClockedLayout`, `clocked_heat_ge`, `record_heat_ge`,
   `whole_registers_nothing`, `heatPerCell_eq`).
-/

namespace Unification.TimeFromCancellation

open Unification.NineFourthsTime Unification.RegistrationCore Unification.MeshBridge
open Unification.CancellationMeet Unification.Dequantization
open Filter
open scoped BigOperators

/-! ## §1 The job and its two costs -/

section Job

/-- **The bilinear job with two carriers.** `whole` is a decomposition of the `n × n`
matrix-multiplication tensor over a ring `R` (amplitudes that cancel), with `r = card ι` terms;
`record` is a decomposition over a zero-sum-free semiring `S` (positive counts), with
`card κ` terms. -/
structure CancellationJob (R S : Type*) [Ring R] [Semiring S] (n : ℕ) (ι κ : Type*) [Fintype ι]
    [Fintype κ] where
  /-- The whole's decomposition: terms that may cancel. -/
  whole : Decomp R n ι
  /-- The record's decomposition: terms that cannot cancel. -/
  record : Decomp S n κ
  /-- The record's carrier is zero-sum-free: a sum of registrations is zero only if each is. -/
  record_zeroSumFree : ZeroSumFree S

namespace CancellationJob

variable {R S : Type*} [Ring R] [Semiring S] {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
variable (J : CancellationJob R S n ι κ)

/-- The whole's cost: the number of its terms. Each term is one cell of the record. -/
def wholeCost (_J : CancellationJob R S n ι κ) : ℕ := Fintype.card ι

/-- The record's cost: the number of its terms. Each term is one registration. -/
def recordCost (_J : CancellationJob R S n ι κ) : ℕ := Fintype.card κ

/-- **Ticks per cell**: the registrations each cell must make because the record cannot cancel,
`recordCost / wholeCost`. Defined from the two costs; no time enters. -/
noncomputable def ticksPerCell : ℝ := (J.recordCost : ℝ) / J.wholeCost

/-- The record cannot cancel, so it costs at least `n ^ 3`. -/
theorem recordCost_ge [Nontrivial S] [NoZeroDivisors S] : n ^ 3 ≤ J.recordCost :=
  card_triples_le_rank J.record_zeroSumFree J.record

/-- `n ^ 3 / wholeCost ≤ ticksPerCell`. -/
theorem ticksPerCell_ge [Nontrivial S] [NoZeroDivisors S] :
    ((n ^ 3 : ℕ) : ℝ) / J.wholeCost ≤ J.ticksPerCell := by
  unfold ticksPerCell
  gcongr
  exact_mod_cast J.recordCost_ge

/-- The least record is the schoolbook one, with `n ^ 3` terms: the bound is attained. -/
theorem schoolbook_record_cost : Fintype.card (Triple n) = n ^ 3 := card_triple n

/-- For a least record (`recordCost = n ^ 3`) the ticks per cell are `n ^ 3 / wholeCost`. -/
theorem ticksPerCell_least (h : J.recordCost = n ^ 3) :
    J.ticksPerCell = ((n ^ 3 : ℕ) : ℝ) / J.wholeCost := by
  unfold ticksPerCell; rw [h]

/-- The mean count of the cells: the average over the whole's terms of the per-cell counts
`NineFourthsTime.cellCount`, for an order of registration `order`. It is a `TickCount`: the
average of monotone counts is monotone. -/
noncomputable def meanCount [Nontrivial R] (order : Triple n → ℕ) : TickCount ℕ where
  count k := (∑ t, (cellCount J.whole order t).count k) / (J.wholeCost : ℝ)
  mono a b hab := by
    simp only
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Finset.sum_le_sum fun t _ => (cellCount J.whole order t).mono hab

end CancellationJob

variable {S : Type*} [Semiring S] {n : ℕ} {ι : Type*} [Fintype ι]

/-- If each triple is covered by exactly one term, the covered sets partition the triples:
`∑ t, |covSet t| = n ^ 3`. Strassen's decomposition has this property
(`NineFourthsTime.strassen_cover_once`). -/
theorem sum_covSet_card_of_once (D : Decomp S n ι) (once : ∀ x, ∃! t, Covers D t x) :
    ∑ t, (covSet D t).card = n ^ 3 := by
  classical
  choose f hf huniq using once
  have hfib : ∀ t, Finset.univ.filter (fun x => f x = t) = covSet D t := by
    intro t
    ext x
    simp only [covSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx => hx ▸ hf x, fun hx => (huniq x t hx).symm⟩
  have key : (Finset.univ : Finset (Triple n)).card = ∑ t, (covSet D t).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    simp_rw [hfib]
  rw [← key, Finset.card_univ, card_triple]

namespace CancellationJob

variable {R S : Type*} [Ring R] [Semiring S] {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
variable (J : CancellationJob R S n ι κ)

/-- **The mean count ends at `n ^ 3 / wholeCost`.** Once every triple has been registered, and
if each triple lies in exactly one cell, the mean of the cells' counts is `n ^ 3 / wholeCost`. -/
theorem meanCount_final_of_once [Nontrivial R] (order : Triple n → ℕ) {k : ℕ}
    (hk : ∀ x, order x < k) (once : ∀ x, ∃! t, Covers J.whole t x) :
    (J.meanCount order).count k = ((n ^ 3 : ℕ) : ℝ) / J.wholeCost := by
  simp only [meanCount]
  simp_rw [cellCount_final J.whole order _ hk]
  rw [← sum_covSet_card_of_once J.whole once]
  push_cast
  rfl

/-- With a least record, the mean count ends at `ticksPerCell`: the count of the record is the
ratio of the two costs. -/
theorem meanCount_final_eq_ticksPerCell [Nontrivial R] (order : Triple n → ℕ) {k : ℕ}
    (hk : ∀ x, order x < k) (once : ∀ x, ∃! t, Covers J.whole t x)
    (hleast : J.recordCost = n ^ 3) :
    (J.meanCount order).count k = J.ticksPerCell := by
  rw [J.meanCount_final_of_once order hk once, J.ticksPerCell_least hleast]

/-- In general (without `once`), the mean final count is at least `n ^ 3 / wholeCost`. -/
theorem meanCount_final_ge [Nontrivial R] (order : Triple n → ℕ) {k : ℕ}
    (hk : ∀ x, order x < k) :
    ((n ^ 3 : ℕ) : ℝ) / J.wholeCost ≤ (J.meanCount order).count k := by
  simp only [meanCount]
  exact div_le_div_of_nonneg_right (sum_cellCount_final_ge J.whole order hk) (Nat.cast_nonneg _)

/-- Under `UniformCover` with `T` ticks, every cell's own count ends at `T`, and `T` is the
ratio `n ^ 3 / wholeCost`. -/
theorem cellCount_final_of_uniform [Nontrivial R] {T : ℕ} (hU : UniformCover J.whole T)
    (order : Triple n → ℕ) {k : ℕ} (hk : ∀ x, order x < k) (t : ι) (hr : 0 < J.wholeCost) :
    (cellCount J.whole order t).count k = T ∧
      (T : ℝ) = ((n ^ 3 : ℕ) : ℝ) / J.wholeCost := by
  refine ⟨by rw [cellCount_final J.whole order t hk, hU.fibre t], ?_⟩
  have h := hU.ticks_mul_rank
  have hr' : (J.wholeCost : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [eq_div_iff hr', ← h]
  push_cast
  rfl

end CancellationJob

end Job

/-! ## §2 No cancellation, no time -/

section NoCancel

/-- **A carrier that cancels cannot be a record.** A ring is zero-sum-free exactly when it is
trivial: `a + (-a) = 0` forces `a = 0`. -/
theorem zeroSumFree_ring_iff_subsingleton (R : Type*) [Ring R] :
    ZeroSumFree R ↔ Subsingleton R := by
  constructor
  · intro h
    refine ⟨fun a b => ?_⟩
    have ha := (h a (-a) (add_neg_cancel a)).1
    have hb := (h b (-b) (add_neg_cancel b)).1
    rw [ha, hb]
  · intro h a b _
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- If the record were allowed to cancel as well as the whole (its cost equal to the whole's),
the ticks per cell would be exactly one: the single write. -/
theorem ticks_one_of_equal_costs {c : ℕ} (hc : 0 < c) : ((c : ℝ) / c) = 1 :=
  div_self (by exact_mod_cast hc.ne')

variable {S : Type*} [Semiring S] {n : ℕ} {ι : Type*} [Fintype ι]

/-- **No cancellation in the whole: every cell registers at most once.** If the whole's carrier
is itself zero-sum-free (without zero divisors), each cell's count never exceeds one. -/
theorem cellCount_le_one_of_noCancel [NoZeroDivisors S] (hS : ZeroSumFree S) (D : Decomp S n ι)
    (order : Triple n → ℕ) (t : ι) (k : ℕ) : (cellCount D order t).count k ≤ 1 := by
  have h1 := cellCount_le D order t k
  have h2 : ((covSet D t).card : ℝ) ≤ 1 := by exact_mod_cast covSet_card_le_one hS D t
  linarith

/-- No cancellation in the whole: it costs at least `n ^ 3`, so the least record gives at most one
tick per cell. -/
theorem ticksPerCell_le_one_of_noCancel [Nontrivial S] [NoZeroDivisors S] (hS : ZeroSumFree S)
    (D : Decomp S n ι) : ((n ^ 3 : ℕ) : ℝ) / Fintype.card ι ≤ 1 := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast card_triples_le_rank hS D

/-- The per-size count: registrations per cell as a function of the size `n`, `n ^ g` with
cancellation gap `g = 3 - ω ≥ 0`. The label is the size of the job, not a time. -/
noncomputable def sizeCount (g : ℝ) (hg : 0 ≤ g) : TickCount ℕ where
  count n := (n : ℝ) ^ g
  mono a b hab := Real.rpow_le_rpow (Nat.cast_nonneg a) (by exact_mod_cast hab) hg

/-- **Gap and unending ticks.** The size count is unending exactly when the cancellation gap is
positive; with no gap it is the constant single write. -/
theorem sizeCount_unending_iff {g : ℝ} (hg : 0 ≤ g) : (sizeCount g hg).Unending ↔ 0 < g := by
  constructor
  · intro h
    by_contra hpos
    have hg0 : g = 0 := le_antisymm (not_lt.mp hpos) hg
    obtain ⟨p, hp⟩ := h 1
    simp [sizeCount, hg0] at hp
  · intro hpos K
    have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ g) atTop atTop :=
      (tendsto_rpow_atTop hpos).comp tendsto_natCast_atTop_atTop
    obtain ⟨p, hp⟩ := (ht.eventually_gt_atTop K).exists
    exact ⟨p, hp⟩

theorem sizeCount_zero : ∀ n, (sizeCount 0 le_rfl).count n = 1 := by
  intro n; simp [sizeCount]

open TimeFromReversibleWhole in
/-- An adding register: memory `M`, the whole's state observed as a value `obs`, and the update
`m ↦ m + o`. -/
def addRegister {Omega M : Type*} [Fintype M] [Add M] (obs : Omega → M) : FiniteCut Omega M M where
  obs := obs
  u m o := m + o

open TimeFromReversibleWhole in
/-- **A register that adds in a ring makes no time.** Over a finite additive group, every write
`m ↦ m + o` is a bijection, so on a reversible whole that changes at every step the register's
count stays zero (`RegistrationCore.change_without_time`). -/
theorem ring_register_no_time {Omega M : Type*} [Fintype M] [AddGroup M]
    (W : ReversibleWhole Omega) (hmove : ∀ x, W.T x ≠ x) (obs : Omega → M) (m₀ : M) :
    (∀ (x : Omega) (k : ℕ), W.T^[k + 1] x ≠ W.T^[k] x) ∧
      ∀ t, (cutCount ⟨W.T⟩ (addRegister obs) m₀).count t = 0 :=
  change_without_time W hmove (addRegister obs) (fun o => add_left_injective o) m₀

/-- **A register that cannot cancel merges.** Over a finite zero-sum-free carrier, every nonzero
write `m ↦ m + o` identifies two memory states: it is not injective. By
`RegistrationCore.tick_iff_collapse`, a realised merge of this kind is exactly a tick. -/
theorem zeroSumFree_write_merges {M : Type*} [Finite M] [AddCommMonoid M] (hM : ZeroSumFree M)
    {o : M} (ho : o ≠ 0) : ¬ Function.Injective (fun m : M => m + o) := by
  intro hinj
  obtain ⟨y, hy⟩ := (Finite.injective_iff_surjective.mp hinj) 0
  exact ho (hM y o hy).2

end NoCancel

/-! ## §3 Free ω -/

section FreeOmega

/-- **Named hypothesis.** `MatMulExponent ω`: the real bilinear-rank exponent with subtraction,
`OmegaUpper.separatedOmega ℝ` (the infimum of admissible exponents of `Whole.separatedRank ℝ`),
equals `ω`. `MatMulExponent (9 / 4)` is an input in this library. It is proved in the workshop
repository at `OmegaNetworks/Closed.lean` (`separatedOmega_real`). -/
def MatMulExponent (ω : ℝ) : Prop := OmegaUpper.separatedOmega ℝ = ω

/-- Given the input `MatMulExponent (9 / 4)`, no other exponent satisfies the hypothesis. -/
theorem matMulExponent_iff (h94 : MatMulExponent (9 / 4)) {ω : ℝ} :
    MatMulExponent ω ↔ ω = 9 / 4 := by
  unfold MatMulExponent at *
  rw [h94]
  exact eq_comm

/-- **The record's `3`** (THEOREM). Over a nontrivial `ZeroSumFree` semiring without zero
divisors, the least number of terms of a decomposition of `n × n` matrix multiplication is
`n ^ 3`, for every `n`: no decomposition has fewer (`NineFourthsTime.card_triples_le_rank`), and
the schoolbook one has exactly `n ^ 3` (`NineFourthsTime.schoolbook`). This is the `m = 3` that
`CancellationMeet` writes as a number. It is the record's cost only under the premise that the
record cannot cancel (`CancellationMeet.RecordCarrierIsZeroSumFree`, CONJECTURE). -/
theorem record_least_cost {S : Type*} [Semiring S] [Nontrivial S] [NoZeroDivisors S]
    (hS : ZeroSumFree S) (n : ℕ) :
    IsLeast {r : ℕ | Nonempty (Decomp S n (Fin r))} (n ^ 3) := by
  refine ⟨?_, fun r ⟨D⟩ => by simpa using card_triples_le_rank hS D⟩
  show Nonempty (Decomp S n (Fin (n ^ 3)))
  let e : Triple n ≃ Fin (n ^ 3) := Fintype.equivFinOfCardEq (card_triple n)
  let B := schoolbook S n
  refine ⟨⟨fun t => B.u (e.symm t), fun t => B.v (e.symm t), fun t => B.w (e.symm t),
    fun a b c => ?_⟩⟩
  rw [← B.spec a b c]
  exact e.symm.sum_comp (fun x => B.u x a * B.v x b * B.w x c)

/-- **The whole's `9/4` and the matching dimension** (THEOREM given the input
`MatMulExponent (9 / 4)`). At `d = 3` the volume exponent of a record whose work is `n ^ 3` equals
the field exponent `separatedOmega ℝ`, and the matching dimension of `3` and
`separatedOmega ℝ` is `3`. The `9/4` here is `separatedOmega ℝ` itself. The first `3`, the
work exponent, is still written as a number. Its source is `record_least_cost` (from
`NineFourthsTime.card_triples_le_rank`), which this theorem does not use, and applying it to the
record needs `CancellationMeet.RecordCarrierIsZeroSumFree`. The second `3` is `d`, and `d = 3`
still rests on reading the record's ticks as one light-cone crossing of its cells
(`MeshBridge.SaturatesPacking`); that reading is put in. -/
theorem record_volume_eq_field_exponent (h94 : MatMulExponent (9 / 4)) :
    recordVolumeExp 3 3 = OmegaUpper.separatedOmega ℝ ∧
    matchingDim 3 (OmegaUpper.separatedOmega ℝ) = 3 := by
  rw [show OmegaUpper.separatedOmega ℝ = 9 / 4 from h94]
  exact ⟨recordVolumeExp_cubic_d3.1, by unfold matchingDim; norm_num⟩

/-- **Free ω: ticks, cells, light cone.** With the whole's exponent `ω` as a free parameter,
ticks are `n ^ (3 - ω)`, cells times ticks are `n ^ 3`, and for `n > 1`, `d > 0`, `ω > 0` the
ticks are one unit-speed crossing of the cells in `d` dimensions iff `ω < 3` and
`d = ω / (3 - ω)`. -/
theorem lightCone_free_omega {n ω d : ℝ} (hn : 1 < n) (hd : 0 < d) (hω : 0 < ω) :
    ticks n 3 ω = n ^ (3 - ω) ∧ cells n ω * ticks n 3 ω = n ^ (3 : ℝ) ∧
      (ticks n 3 ω = cells n ω ^ (1 / d) ↔ ω < 3 ∧ d = ω / (3 - ω)) := by
  have hn0 : 0 < n := by linarith
  refine ⟨ticks_eq hn0, cells_mul_ticks hn0, ?_⟩
  rw [lightCone_iff_dim hn hd hω, matchingDim]

/-- **`d = 3` iff `ω = 9/4`.** -/
theorem dim_three_iff {ω : ℝ} (hω : ω < 3) : ω / (3 - ω) = 3 ↔ ω = 9 / 4 := by
  have h : (3 - ω) ≠ 0 := by linarith
  rw [div_eq_iff h]
  constructor <;> intro h' <;> linarith

/-- Given the input `MatMulExponent (9 / 4)`, the light cone at the real exponent `ω` holds iff
`d = 3`. -/
theorem record_dim_of_matMulExponent (h94 : MatMulExponent (9 / 4)) {ω n d : ℝ}
    (h : MatMulExponent ω) (hn : 1 < n) (hd : 0 < d) :
    ticks n 3 ω = cells n ω ^ (1 / d) ↔ d = 3 := by
  rw [(matMulExponent_iff h94).mp h]
  exact lightCone_nine_fourths_iff hn hd

/-- The ticks of the best whole over a field `F`: `n ^ 3 / R(n)`, with `R(n)` the least number of
separated products (subtraction allowed) computing `n × n` matrix multiplication. -/
noncomputable def bestTicks (F : Type*) [Field F] (n : ℕ) : ℝ :=
  (n : ℝ) ^ (3 : ℕ) / (Whole.separatedRank F n : ℝ)

theorem separatedRank_pos (F : Type*) [Field F] {n : ℕ} (hn : 1 ≤ n) :
    (0 : ℝ) < (Whole.separatedRank F n : ℝ) := by
  have h := Vendor.PaperLib.PiTensorProduct.sq_le_triRank_matMulTensor F n
  rw [OmegaUpper.triRank_matMulTensor_eq_separatedRank] at h
  have : 0 < n ^ 2 := pow_pos hn 2
  exact_mod_cast lt_of_lt_of_le this h

/-- **Upper bound on the best ticks**, for every `n ≥ 1`: `n ^ 3 / R(n) ≤ n ^ (3 - ω_F)`. -/
theorem bestTicks_le (F : Type*) [Field F] {n : ℕ} (hn : 1 ≤ n) :
    bestTicks F n ≤ (n : ℝ) ^ (3 - OmegaUpper.separatedOmega F) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlo := OmegaUpper.rpow_separatedOmega_le_separatedRank F hn
  have hpow : (0 : ℝ) < (n : ℝ) ^ OmegaUpper.separatedOmega F := Real.rpow_pos_of_pos hn0 _
  have h3 : (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ (3 : ℕ) := by norm_cast
  unfold bestTicks
  rw [Real.rpow_sub hn0, h3]
  exact div_le_div_of_nonneg_left (by positivity) hpow hlo

/-- **Lower bound on the best ticks**: for every `ε > 0` there is `C > 0` with
`n ^ (3 - ω_F - ε) / C ≤ n ^ 3 / R(n)` for all `n ≥ 1`. -/
theorem bestTicks_ge (F : Type*) [Field F] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (3 - OmegaUpper.separatedOmega F - ε) / C ≤ bestTicks F n := by
  have hadm : OmegaUpper.AdmissibleRankExponent F (OmegaUpper.separatedOmega F) :=
    (OmegaUpper.admissibleRankExponent_iff_matMulExp_le F _).mpr
      (OmegaUpper.matMulExp_eq_separatedOmega F).le
  obtain ⟨C, hC, hb⟩ := hadm ε hε
  refine ⟨C, hC, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hR := separatedRank_pos F hn
  have hup := hb n hn
  set ω := OmegaUpper.separatedOmega F
  have hsplit : (n : ℝ) ^ (3 - ω - ε) = (n : ℝ) ^ (3 : ℕ) / (n : ℝ) ^ (ω + ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub hn0]
    congr 1; push_cast; ring
  rw [hsplit, div_div, bestTicks]
  have hpow : (0 : ℝ) < (n : ℝ) ^ (ω + ε) := Real.rpow_pos_of_pos hn0 _
  apply div_le_div_of_nonneg_left (by positivity) hR
  linarith [mul_comm C ((n : ℝ) ^ (ω + ε))]

/-- Over the reals both bounds are at exponent `3 - 9/4 = 3/4`, given `MatMulExponent (9 / 4)`. -/
theorem bestTicks_real_bounds (h94 : MatMulExponent (9 / 4)) :
    (∀ n : ℕ, 1 ≤ n → bestTicks ℝ n ≤ (n : ℝ) ^ ((3 : ℝ) / 4)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
        (n : ℝ) ^ ((3 : ℝ) / 4 - ε) / C ≤ bestTicks ℝ n := by
  have hω : OmegaUpper.separatedOmega ℝ = 9 / 4 := h94
  have h34 : (3 : ℝ) - 9 / 4 = 3 / 4 := by norm_num
  refine ⟨fun n hn => ?_, fun ε hε => ?_⟩
  · have := bestTicks_le ℝ hn
    rwa [hω, h34] at this
  · obtain ⟨C, hC, hb⟩ := bestTicks_ge ℝ hε
    refine ⟨C, hC, fun n hn => ?_⟩
    have := hb n hn
    rwa [hω, h34] at this

end FreeOmega

/-! ## §4 The independent count: the cascade ledger -/

section Ledger

/-- **Kolmogorov's 3/4 is three minus the matrix exponent.** For `Re > 1`, the cascade ledger's
crossing ticks, derived from shell balance and quadratic coupling with no spatial dimension, equal
`Re ^ (3 - ω)` exactly when `ω = 9/4`. -/
theorem ledger_ticks_iff (CL : K41FromLedger.CascadeCutoffLedger) (hRe : 1 < CL.reynolds)
    (ω : ℝ) : kolmogorovCrossingTicks CL = CL.reynolds ^ (3 - ω) ↔ ω = 9 / 4 := by
  rw [(turbulence_is_optimal_3space_cubic_layout CL).2.2.2.1]
  constructor
  · intro h
    have h' : (3 : ℝ) / 4 = 3 - ω :=
      le_antisymm ((Real.rpow_le_rpow_left_iff hRe).1 h.le)
        ((Real.rpow_le_rpow_left_iff hRe).1 h.ge)
    linarith
  · rintro rfl
    norm_num

/-- Given `MatMulExponent (9 / 4)`, the ledger's ticks are `Re ^ (3 - separatedOmega ℝ)`. -/
theorem ledger_ticks_eq_rank_exponent (h94 : MatMulExponent (9 / 4))
    (CL : K41FromLedger.CascadeCutoffLedger) :
    kolmogorovCrossingTicks CL = CL.reynolds ^ (3 - OmegaUpper.separatedOmega ℝ) := by
  rw [show OmegaUpper.separatedOmega ℝ = 9 / 4 from h94,
    (turbulence_is_optimal_3space_cubic_layout CL).2.2.2.1]
  norm_num

/-- The two counts agree as numbers: the ledger's ticks at `Re` equal the ticks of not
cancelling, `ticks Re 3 ω`, at the real exponent `ω`, given `MatMulExponent (9 / 4)`. -/
theorem ledger_ticks_eq_noncancel_of_matMulExponent (h94 : MatMulExponent (9 / 4))
    (CL : K41FromLedger.CascadeCutoffLedger) {ω : ℝ} (h : MatMulExponent ω) :
    kolmogorovCrossingTicks CL = ticks CL.reynolds 3 ω := by
  rw [(matMulExponent_iff h94).mp h]
  exact cascade_ticks_eq_noncancel CL

end Ledger

/-! ## §5 The 27/16 route -/

section FastPacking

/-- **The 27/16 route undercounts the record.** Packing `n ^ (9/4)` as work into a `3 + 1` light
cone (`MeshBridge`'s cancelling-ring analysis: `V = n ^ (27/16)`, `T = n ^ (9/16)`) registers
`V · T = n ^ (9/4)` events. For `n > 1` that is fewer than `n ^ 3`, and so fewer than any record of
the job over a zero-sum-free carrier holds. -/
theorem fast_packing_undercounts {S : Type*} [Semiring S] [Nontrivial S] [NoZeroDivisors S]
    (hS : ZeroSumFree S) {m : ℕ} {κ : Type*} [Fintype κ] (D : Decomp S m κ) (hm : 1 < m)
    {V T : ℝ} (hsat : SaturatesPacking 3 ((m : ℝ) ^ ((9 : ℝ) / 4)) V T) :
    V * T < (m : ℝ) ^ (3 : ℝ) ∧ V * T < Fintype.card κ := by
  have hm1 : (1 : ℝ) < m := by exact_mod_cast hm
  have hlt : (m : ℝ) ^ ((9 : ℝ) / 4) < (m : ℝ) ^ (3 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hm1 (by norm_num)
  rw [hsat.1]
  refine ⟨hlt, lt_of_lt_of_le hlt ?_⟩
  have h := card_triples_le_rank hS D
  have h3 : (m : ℝ) ^ (3 : ℝ) = (m : ℝ) ^ (3 : ℕ) := by norm_cast
  rw [h3]
  exact_mod_cast h

end FastPacking

/-! ## §6 The quarter -/

section Quarter

/-- The whole's excess over the cut: `R(n) / n ^ 2`, the best rank over the flattening rank. -/
noncomputable def excess (F : Type*) [Field F] (n : ℕ) : ℝ :=
  (Whole.separatedRank F n : ℝ) / (n : ℝ) ^ (2 : ℕ)

/-- **Ticks times excess is one full index.** For `n ≥ 1`, `(n ^ 3 / R(n)) · (R(n) / n ^ 2) = n`. -/
theorem bestTicks_mul_excess (F : Type*) [Field F] {n : ℕ} (hn : 1 ≤ n) :
    bestTicks F n * excess F n = n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hR := (separatedRank_pos F hn).ne'
  unfold bestTicks excess
  field_simp

/-- The cut bounds the ticks: `R(n) ≥ n ^ 2` (flattening rank), so at most one full index of
ticks per cell. -/
theorem bestTicks_le_n (F : Type*) [Field F] {n : ℕ} (hn : 1 ≤ n) : bestTicks F n ≤ n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq := Vendor.PaperLib.PiTensorProduct.sq_le_triRank_matMulTensor F n
  rw [OmegaUpper.triRank_matMulTensor_eq_separatedRank] at hsq
  have hsq' : (n : ℝ) ^ (2 : ℕ) ≤ (Whole.separatedRank F n : ℝ) := by exact_mod_cast hsq
  unfold bestTicks
  rw [div_le_iff₀ (separatedRank_pos F hn)]
  calc (n : ℝ) ^ (3 : ℕ) = n * (n : ℝ) ^ (2 : ℕ) := by ring
    _ ≤ n * (Whole.separatedRank F n : ℝ) := by gcongr

/-- The schoolbook bounds the ticks below: `R(n) ≤ n ^ 3`, so at least one tick per cell. -/
theorem one_le_bestTicks (F : Type*) [Field F] {n : ℕ} (hn : 1 ≤ n) : 1 ≤ bestTicks F n := by
  have hle := Vendor.PaperLib.PiTensorProduct.triRank_matMulTensor_le F n n n
  rw [OmegaUpper.triRank_matMulTensor_eq_separatedRank] at hle
  have hle' : (Whole.separatedRank F n : ℝ) ≤ (n : ℝ) ^ (3 : ℕ) := by
    have : n * n * n = n ^ 3 := by ring
    rw [this] at hle
    exact_mod_cast hle
  unfold bestTicks
  rw [one_le_div (separatedRank_pos F hn)]
  exact hle'

/-- **The exponent identity.** `n ^ (3 - ω) = n · n ^ 2 / n ^ ω = n ^ (1 - (ω - 2))`, and at
`ω = 9/4`, `n ^ (3/4) = n ^ (1 - 1/4)`. -/
theorem ticks_one_index_minus_excess {n ω : ℝ} (hn : 0 < n) :
    n ^ (3 - ω) = n * (n ^ (2 : ℝ) / n ^ ω) ∧ n ^ (3 - ω) = n ^ (1 - (ω - 2)) ∧
      ((9 : ℝ) / 4 - 2 = 1 / 4 ∧ (3 : ℝ) - 9 / 4 = 1 - 1 / 4) := by
  refine ⟨?_, by congr 1; ring, by norm_num, by norm_num⟩
  rw [← Real.rpow_sub hn, show (3 : ℝ) - ω = 1 + (2 - ω) by ring, Real.rpow_add hn,
    Real.rpow_one]

end Quarter

/-! ## §7 Thermodynamics: the clocked computer and the record -/

section Thermo

open Landauer

/-- **A clocked layout of the record.** `V` cells and `T` ticks of a global clock; each triple is
written in one slot (cell, tick), and a slot holds at most one registration. -/
structure ClockedLayout (n V T : ℕ) where
  /-- Where and when each triple is written. -/
  slot : Triple n → Fin V × Fin T
  /-- One registration per slot. -/
  slot_injective : Function.Injective slot

/-- A clocked layout has at least `n ^ 3` slots. -/
theorem ClockedLayout.work_le {n V T : ℕ} (L : ClockedLayout n V T) : n ^ 3 ≤ V * T := by
  have := Fintype.card_le_of_injective _ L.slot_injective
  rw [card_triple, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
  exact this

/-- The registrations of a clocked computer that writes every triple in its own slot
(`ClockedLayout`): its `n ^ 3` writes, plus each cell's registration of each global tick. A clock
is shared only to the extent that each cell registers it (premise 6), so a clock over `V` cells
and `T` ticks costs `V · T` registrations. -/
abbrev ClockedEvents (n V T : ℕ) := Triple n ⊕ (Fin V × Fin T)

/-- **(a) A clocked computer that writes every triple in its own slot (`ClockedLayout`)
dissipates at least `2 n ^ 3 k_B T ln 2`**: `n ^ 3` for the writes and at least `n ^ 3` more
for the clock, every registration through a Second-Law write-and-reset cycle
(`Landauer.MemoryRegistrarModel`). -/
theorem clocked_heat_ge {n V T : ℕ} (L : ClockedLayout n V T)
    (M : MemoryRegistrarModel (ClockedEvents n V T)) :
    2 * ((n ^ 3 : ℕ) : ℝ) * (M.bath.kT * Real.log 2) ≤ M.toRegistrar.recordHeat Finset.univ ∧
      ((n ^ 3 + V * T : ℕ) : ℝ) * (M.bath.kT * Real.log 2) ≤
        M.toRegistrar.recordHeat Finset.univ := by
  have h := M.toRegistrar_recordHeat_ge Finset.univ
  rw [Finset.card_univ, Fintype.card_sum, card_triple, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at h
  have hb : 0 ≤ M.bath.kT * Real.log 2 :=
    mul_nonneg M.bath.kT_pos.le (Real.log_pos one_lt_two).le
  refine ⟨le_trans ?_ h, h⟩
  have hw : ((n ^ 3 : ℕ) : ℝ) ≤ ((V * T : ℕ) : ℝ) := by exact_mod_cast L.work_le
  have : 2 * ((n ^ 3 : ℕ) : ℝ) ≤ ((n ^ 3 + V * T : ℕ) : ℝ) := by push_cast at hw ⊢; linarith
  exact mul_le_mul_of_nonneg_right this hb

/-- **(a′) Any record of the job dissipates at least `n ^ 3 k_B T ln 2`.** Over a zero-sum-free
carrier the record has at least `n ^ 3` terms, each one registration. -/
theorem record_heat_ge {S : Type*} [Semiring S] [Nontrivial S] [NoZeroDivisors S]
    (hS : ZeroSumFree S) {n : ℕ} {κ : Type*} [Fintype κ] (D : Decomp S n κ)
    (M : MemoryRegistrarModel κ) :
    ((n ^ 3 : ℕ) : ℝ) * (M.bath.kT * Real.log 2) ≤ M.toRegistrar.recordHeat Finset.univ := by
  have h := M.toRegistrar_recordHeat_ge Finset.univ
  rw [Finset.card_univ] at h
  have hb : 0 ≤ M.bath.kT * Real.log 2 :=
    mul_nonneg M.bath.kT_pos.le (Real.log_pos one_lt_two).le
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hb) h
  exact_mod_cast card_triples_le_rank hS D

open TimeFromReversibleWhole in
/-- **(b) The whole registers nothing.** On a reversible whole that changes at every step, a cut
whose update is injective in the memory makes no registration, so the Landauer floor on what it
dissipates, registrations times `k_B T ln 2`, is zero at every label. -/
theorem whole_registers_nothing {Omega O M : Type*} [Fintype M] (W : ReversibleWhole Omega)
    (hmove : ∀ x, W.T x ≠ x) (C : FiniteCut Omega O M)
    (hSlice : ∀ o : O, Function.Injective (fun m => C.u m o)) (m₀ : M) (bath : ThermalBath) :
    ∀ t, (cutCount ⟨W.T⟩ C m₀).count t * (bath.kT * Real.log 2) = 0 := by
  intro t
  rw [(change_without_time W hmove C hSlice m₀).2 t, zero_mul]

/-- **(c) The fully separated record and its clock.** With `once`, the class sizes of the cells
sum to `n ^ 3`: that sum counts histories, not writes. A record that writes every triple
separately makes `n ^ 3` registrations, and a clocked computer of that record makes at least
`n ^ 3` clock registrations more; the heat floors are `record_heat_ge` (`n ^ 3 k_B T ln 2`) and
`clocked_heat_ge` (at least twice that). This is the classical limit with nothing left in the
whole. A merging record makes fewer registrations (`MergingRecord.full_registration_iff`,
`MergingRecord.meanCount_is_mean_class_size`). -/
theorem saving_is_the_clock {R : Type*} [Ring R] [Nontrivial R] {n : ℕ} {ι : Type*} [Fintype ι]
    (D : Decomp R n ι) (once : ∀ x, ∃! t, Covers D t x) (order : Triple n → ℕ) {k : ℕ}
    (hk : ∀ x, order x < k) {V T : ℕ} (L : ClockedLayout n V T) :
    ∑ t, (cellCount D order t).count k = ((n ^ 3 : ℕ) : ℝ) ∧
      ((n ^ 3 : ℕ) : ℝ) + ((n ^ 3 : ℕ) : ℝ) ≤ ((n ^ 3 : ℕ) : ℝ) + ((V * T : ℕ) : ℝ) := by
  refine ⟨?_, by have := L.work_le; push_cast; exact_mod_cast Nat.add_le_add_left this _⟩
  simp_rw [cellCount_final D order _ hk]
  rw [← sum_covSet_card_of_once D once]
  push_cast
  rfl

/-- **Heat per cell is time.** The record's Landauer floor divided among the whole's cells is
`ticksPerCell · k_B T ln 2`: the floor per cell is its ticks times the bit cost. -/
theorem heatPerCell_eq {R S : Type*} [Ring R] [Semiring S] {n : ℕ} {ι κ : Type*} [Fintype ι]
    [Fintype κ] (J : CancellationJob R S n ι κ) (bath : ThermalBath) :
    (J.recordCost : ℝ) * (bath.kT * Real.log 2) / J.wholeCost =
      J.ticksPerCell * (bath.kT * Real.log 2) := by
  unfold CancellationJob.ticksPerCell
  ring

end Thermo

end Unification.TimeFromCancellation

#print axioms Unification.TimeFromCancellation.CancellationJob.recordCost_ge
#print axioms Unification.TimeFromCancellation.CancellationJob.ticksPerCell_ge
#print axioms Unification.TimeFromCancellation.CancellationJob.ticksPerCell_least
#print axioms Unification.TimeFromCancellation.sum_covSet_card_of_once
#print axioms Unification.TimeFromCancellation.CancellationJob.meanCount_final_of_once
#print axioms Unification.TimeFromCancellation.CancellationJob.meanCount_final_eq_ticksPerCell
#print axioms Unification.TimeFromCancellation.CancellationJob.meanCount_final_ge
#print axioms Unification.TimeFromCancellation.CancellationJob.cellCount_final_of_uniform
#print axioms Unification.TimeFromCancellation.zeroSumFree_ring_iff_subsingleton
#print axioms Unification.TimeFromCancellation.cellCount_le_one_of_noCancel
#print axioms Unification.TimeFromCancellation.ticksPerCell_le_one_of_noCancel
#print axioms Unification.TimeFromCancellation.sizeCount_unending_iff
#print axioms Unification.TimeFromCancellation.ring_register_no_time
#print axioms Unification.TimeFromCancellation.zeroSumFree_write_merges
#print axioms Unification.TimeFromCancellation.matMulExponent_iff
#print axioms Unification.TimeFromCancellation.record_least_cost
#print axioms Unification.TimeFromCancellation.record_volume_eq_field_exponent
#print axioms Unification.TimeFromCancellation.lightCone_free_omega
#print axioms Unification.TimeFromCancellation.dim_three_iff
#print axioms Unification.TimeFromCancellation.record_dim_of_matMulExponent
#print axioms Unification.TimeFromCancellation.bestTicks_le
#print axioms Unification.TimeFromCancellation.bestTicks_ge
#print axioms Unification.TimeFromCancellation.bestTicks_real_bounds
#print axioms Unification.TimeFromCancellation.ledger_ticks_iff
#print axioms Unification.TimeFromCancellation.ledger_ticks_eq_rank_exponent
#print axioms Unification.TimeFromCancellation.ledger_ticks_eq_noncancel_of_matMulExponent
#print axioms Unification.TimeFromCancellation.fast_packing_undercounts
#print axioms Unification.TimeFromCancellation.bestTicks_mul_excess
#print axioms Unification.TimeFromCancellation.bestTicks_le_n
#print axioms Unification.TimeFromCancellation.one_le_bestTicks
#print axioms Unification.TimeFromCancellation.ticks_one_index_minus_excess
#print axioms Unification.TimeFromCancellation.ClockedLayout.work_le
#print axioms Unification.TimeFromCancellation.clocked_heat_ge
#print axioms Unification.TimeFromCancellation.record_heat_ge
#print axioms Unification.TimeFromCancellation.whole_registers_nothing
#print axioms Unification.TimeFromCancellation.saving_is_the_clock
#print axioms Unification.TimeFromCancellation.heatPerCell_eq
