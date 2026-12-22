import Unification.RegistrationHeat.LeastCost
import Unification.RegistrationHeat.ClockCost

/-!
# Does a merge-free horizon record need a clock, and what does the clock cost?

`LeastCost` found a tension. Per readout, with the clock charged one slot (`clockSlots`), the
separated record with its clock costs `1` and the `R(n)` record `log₂ (n³/R(n))`, so for large `n`
the separated record is cheaper (`rankReadout_cost_gt_separated`); this seemed to contradict the
reason for `R(n)` (a separated record needs a clock, and the universe pays for none). And at the
horizon, least forced heat selects the merge-free record (`least_mergeFree`), which seemed to need
the clock the job's record avoids. This module settles both from the existing definitions.

**§1 The clock's count.** The library's clock is `ClockedLayout n V T`: `V` cells, `T` global
ticks, each cell registering each tick, so `V · T` clock registrations (`ClockedEvents`,
`clockedEvents_card`). This is premise 13's "at every step for every part": `V` parts, `T`
steps. It equals `ClockCost.clockedBits` for one-bit registers (`clockedBits_bool`), which grows
linearly with the running time at a fixed number of parts (`clockedBits_bool_strictMono`).
Separating the `n³` histories of a job needs `V · T ≥ n³` (`ClockedLayout.work_le`), and `n³` is
attained (`clock_least`). So per write the least clock charge is exactly one registration
(`clock_per_write`): `LeastCost.clockSlots` is the library's least clock, not an undercount.

**§2 The per-job comparison.** A record of a job makes `registrations f` writes. Per job, the
merging record merges each class once (`fibreBits`, MergingRecord's accounting (A)), and
`fibreBits f ≤ |H| − registrations f` for every readout (`fibreBits_le_card_sub`, from
`log₂ s ≤ s − 1` on whole numbers). So every merging record of the `n³` histories costs less than
the separated record's clock alone, for every clocked layout and every `n`
(`job_merging_lt_separated`); with the writes counted too, `≤ n³` against `≥ 2n³`. The `R(n)`
record is such a record wherever `R(n) < n³`, which holds for all large `n`
(`rank_lt_cube_eventually`, `rank_job_lt_separated`). There is no crossover per job.
`rankReadout_cost_gt_separated` compares costs **per write**: per write the crossover is exactly
`n³/R(n) = 2` (`rank_perWrite_crossover`), but the `R(n)` record makes `R(n)` writes and the
separated record `n³`. Writes times cost per write reverses the order (`perWrite_le_perJob_gt`).

**§3 The horizon record: an injective first-blank update.** A horizon record receives arrivals one
after another. `arrivalCut N` is a finite cut of the reversible shift on streams of arrivals whose
update writes the arrival into the first blank of `N` cells (`firstBlank`). Its update takes no
step index: the cell it writes is read off its own content (`filled`). THEOREMS: after `k ≤ N`
arrivals its memory holds them in order, cell `i` the `i`-th (`arrival_record_eq`,
`arrival_cell_eq`), so it keeps any two runs of arrivals apart that differ before `k`
(`arrival_record_inj`); its own count is zero at every label (`arrival_count_zero`), so by
`tick_iff_collapse` it never ticks (`arrival_no_tick`) and it shares a clock with no unending count
(`arrival_no_shared_clock`); after `N` it drops every further arrival (`arrival_drops`). On the
record ledger (`HorizonRecord`), the same update merges nothing while the record has a blank cell
(`firstBlank_merged_eq_zero`) and merges a label of two values once it is full
(`firstBlank_merged_pos`): the core count does not see that loss, the ledger does. The same cut
keeps the `n³` histories of a job apart with zero count when the whole presents them one per step
(`sequential_job_no_clock`).

**§4 The outcome** (`horizon_clock_outcome`). Outcome (a): at the horizon, arrivals are presented
in sequence, the merge-free record keeps them apart with no count of its own and no clock, and
least forced heat selects `θ = 1` in every family that contains a merge-free member; for a job presented at one readout step, every merging record,
`R(n)` included for all large `n`, costs less than the separated record's clock. The hinge is the
presentation: the same separated record needs no clock when the histories come in sequence
(`sequential_job_no_clock`).
-/

namespace Unification.HorizonClock

open Unification.RegistrationCore Unification.MergingRecord Unification.TimeFromCancellation
  Unification.NineFourthsTime Unification.TimeFromReversibleWhole Filter

noncomputable section

/-! ## §1 The clock's count -/

section Clock

/-- **THEOREM**. A clocked computer that writes every triple in its own slot (`ClockedLayout`)
registers `n³ + V · T` events: `n³` writes and one clock registration per cell per tick. -/
theorem clockedEvents_card (n V T : ℕ) :
    Fintype.card (ClockedEvents n V T) = n ^ 3 + V * T := by
  simp [ClockedEvents, Fintype.card_sum, Fintype.card_prod]
  ring

/-- The layout that writes every triple at one tick: `n³` cells, one tick. -/
def oneTickLayout (n : ℕ) : ClockedLayout n (n ^ 3) 1 where
  slot x := (Fintype.equivFinOfCardEq (card_triple n) x, 0)
  slot_injective _ _ h :=
    (Fintype.equivFinOfCardEq (card_triple n)).injective (Prod.ext_iff.1 h).1

/-- The layout that writes every triple into one cell: one cell, `n³` ticks. -/
def oneCellLayout (n : ℕ) : ClockedLayout n 1 (n ^ 3) where
  slot x := (0, Fintype.equivFinOfCardEq (card_triple n) x)
  slot_injective _ _ h :=
    (Fintype.equivFinOfCardEq (card_triple n)).injective (Prod.ext_iff.1 h).2

/-- **THEOREM** (the least clock). Every clocked layout of the job has at least `n³` clock
registrations, and `n³` is attained, both by `n³` cells at one tick and by one cell over `n³`
ticks. -/
theorem clock_least (n : ℕ) :
    (∀ {V T : ℕ}, ClockedLayout n V T → n ^ 3 ≤ V * T) ∧
      Nonempty (ClockedLayout n (n ^ 3) 1) ∧ Nonempty (ClockedLayout n 1 (n ^ 3)) ∧
      n ^ 3 * 1 = n ^ 3 ∧ 1 * n ^ 3 = n ^ 3 :=
  ⟨fun L => L.work_le, ⟨oneTickLayout n⟩, ⟨oneCellLayout n⟩, mul_one _, one_mul _⟩

/-- **THEOREM** (the clock per write). For `n ≥ 1`, a clocked layout spends at least one clock
registration per write, and exactly one exactly when `V · T = n³`. -/
theorem clock_per_write {n V T : ℕ} (hn : 1 ≤ n) (L : ClockedLayout n V T) :
    1 ≤ ((V * T : ℕ) : ℝ) / ((n ^ 3 : ℕ) : ℝ) ∧
      (((V * T : ℕ) : ℝ) / ((n ^ 3 : ℕ) : ℝ) = 1 ↔ V * T = n ^ 3) := by
  have hpos : (0 : ℝ) < ((n ^ 3 : ℕ) : ℝ) := by exact_mod_cast pow_pos hn 3
  have hw : ((n ^ 3 : ℕ) : ℝ) ≤ ((V * T : ℕ) : ℝ) := by exact_mod_cast L.work_le
  refine ⟨by rw [le_div_iff₀ hpos]; linarith, ?_⟩
  rw [div_eq_one_iff_eq hpos.ne']
  exact_mod_cast Iff.rfl

/-- **THEOREM** (premise 13's sentence). `ClockCost.clockedBits` of `V` one-bit parts over `T`
steps is `V · T`: one registration for every part at every step, the clock count of
`ClockedLayout`. -/
theorem clockedBits_bool (V T : ℕ) : clockedBits (Fin V) Bool T = ((V * T : ℕ) : ℝ) := by
  rw [clockedBits_eq, Fintype.card_fin, Fintype.card_bool]
  push_cast
  rw [Real.logb_self_eq_one one_lt_two, mul_one]

/-- **THEOREM** (the clock grows with the running time). At a fixed number `V ≥ 1` of parts, the
clocked computer's registrations are strictly increasing in the number of steps. -/
theorem clockedBits_bool_strictMono {V : ℕ} (hV : 1 ≤ V) :
    StrictMono (fun T : ℕ => clockedBits (Fin V) Bool T) := by
  intro a b hab
  simp only [clockedBits_bool]
  have : V * a < V * b := Nat.mul_lt_mul_of_pos_left hab hV
  exact_mod_cast this

end Clock

/-! ## §2 The per-job comparison -/

section Job

variable {H κ κ' : Type*} [Fintype H] [DecidableEq H] [Fintype κ] [DecidableEq κ]
  [Fintype κ'] [DecidableEq κ']

/-- `log₂ s ≤ s − 1` for every whole number `s ≥ 1` (equality at `s = 1, 2`). -/
theorem logb_two_le_sub_one {s : ℕ} (hs : 1 ≤ s) : Real.logb 2 (s : ℝ) ≤ (s : ℝ) - 1 := by
  have hpow : (s : ℝ) ≤ (2 : ℝ) ^ (s - 1) := by
    have h := Nat.lt_two_pow_self (n := s - 1)
    have : s ≤ 2 ^ (s - 1) := by omega
    exact_mod_cast this
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  calc Real.logb 2 (s : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (s - 1)) :=
        Real.logb_le_logb_of_le one_lt_two hs0 hpow
    _ = ((s - 1 : ℕ) : ℝ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    _ = (s : ℝ) - 1 := by rw [Nat.cast_sub hs, Nat.cast_one]

/-- **THEOREM** (the merges of a whole record are at most the histories it does not write
separately). For every readout, `fibreBits f ≤ |H| − registrations f`. -/
theorem fibreBits_le_card_sub (f : H → κ) :
    fibreBits f ≤ (Fintype.card H : ℝ) - (registrations f : ℝ) := by
  rw [fibreBits_eq_sum_written]
  have hsum : (Fintype.card H : ℝ) = ∑ c ∈ written f, ((fibre f c).card : ℝ) := by
    rw [← sum_written_fibre_card f]; push_cast; rfl
  have hr : (registrations f : ℝ) = ∑ _c ∈ written f, (1 : ℝ) := by
    simp [registrations]
  rw [hsum, hr, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun c hc => logb_two_le_sub_one (mem_written_iff.1 hc).card_pos

/-- **THEOREM** (the separated record of a job). An injective readout of the `n³` histories
merges nothing, writes `n³` cells, and every clocked layout ordering those writes spends at least
`n³` clock registrations. -/
theorem job_separated_cost {n : ℕ} (hn : 1 ≤ n) {f : Triple n → κ} (hf : Function.Injective f)
    {V T : ℕ} (L : ClockedLayout n V T) :
    fibreBits f = 0 ∧ registrations f = n ^ 3 ∧ n ^ 3 ≤ V * T :=
  ⟨(fibreBits_eq_zero_iff f).2 hf, (separated_record_needs_clock hn hf).1, L.work_le⟩

/-- **THEOREM** (per job, every merging record is cheaper than the separated record's clock).
Let `f` be a readout of the `n³` histories that merges (not injective), and `L` any clocked layout
of the job. Then the record's merges and writes together are at most `n³`, its merges alone are
below the clock of `L`, and merges plus writes are below the clocked computer's writes plus
clock. -/
theorem job_merging_lt_separated {n : ℕ} (hn : 1 ≤ n) {f : Triple n → κ}
    (hf : ¬ Function.Injective f) {V T : ℕ} (L : ClockedLayout n V T) :
    fibreBits f + registrations f ≤ ((n ^ 3 : ℕ) : ℝ) ∧ registrations f < n ^ 3 ∧
      fibreBits f < ((V * T : ℕ) : ℝ) ∧
      fibreBits f + registrations f < ((n ^ 3 + V * T : ℕ) : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hcard := card_triple n
  have hle := registrations_le_card f
  have hne : registrations f ≠ Fintype.card (Triple n) :=
    fun h => hf ((registrations_eq_card_iff f).1 h)
  have hr : registrations f < n ^ 3 := by omega
  have hr0 : (0 : ℝ) < registrations f := by exact_mod_cast registrations_pos f
  have hfb := fibreBits_le_card_sub f
  rw [hcard] at hfb
  have hw : ((n ^ 3 : ℕ) : ℝ) ≤ ((V * T : ℕ) : ℝ) := by exact_mod_cast L.work_le
  have hn3 : (1 : ℝ) ≤ ((n ^ 3 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ hn
  push_cast at hfb hw hn3 ⊢
  refine ⟨by linarith, hr, by linarith, by linarith⟩

/-- **THEOREM** (the best whole has fewer terms than the job's histories, for all large `n`). -/
theorem rank_lt_cube_eventually :
    ∀ᶠ n : ℕ in atTop, Whole.separatedRank ℝ n < n ^ 3 := by
  filter_upwards [logb_bestTicks_eventually_gt_one, eventually_ge_atTop 1] with n hn hn1
  have hR := separatedRank_pos ℝ hn1
  have hb : 0 < bestTicks ℝ n :=
    div_pos (pow_pos (by exact_mod_cast hn1) 3) hR
  have h2 : 2 < bestTicks ℝ n := by
    rwa [Real.lt_logb_iff_rpow_lt one_lt_two hb, Real.rpow_one] at hn
  unfold bestTicks at h2
  rw [lt_div_iff₀ hR] at h2
  have : (Whole.separatedRank ℝ n : ℝ) < (n : ℝ) ^ 3 := by nlinarith
  exact_mod_cast this

/-- **THEOREM** (the `R(n)` record per job). A readout of the `n³` histories into `R(n) < n³`
cells merges, and its merges are at most `n³ − R(n)`: below the clock of every clocked layout of
the separated record. -/
theorem rank_job_lt_separated {n : ℕ} (hn : 1 ≤ n) {f : Triple n → κ}
    (hf : registrations f = Whole.separatedRank ℝ n) (hR : Whole.separatedRank ℝ n < n ^ 3)
    {V T : ℕ} (L : ClockedLayout n V T) :
    ¬ Function.Injective f ∧
      fibreBits f ≤ ((n ^ 3 : ℕ) : ℝ) - (Whole.separatedRank ℝ n : ℝ) ∧
      fibreBits f < ((V * T : ℕ) : ℝ) := by
  have hninj : ¬ Function.Injective f := fun hi => by
    have := (registrations_eq_card_iff f).2 hi
    rw [card_triple, hf] at this; omega
  have hfb := fibreBits_le_card_sub f
  rw [card_triple, hf] at hfb
  exact ⟨hninj, hfb, (job_merging_lt_separated hn hninj L).2.2.1⟩

/-- **THEOREM** (per write against per job). Take a separated readout `f₁` and a readout `f₂` of
the same histories with uniform classes of size `T ≥ 2`. Per write (`readoutCost`, LeastCost's
form R) the separated readout with its clock costs no more. Writes times cost per write is the
merges for `f₂` and `|H|` clock slots for `f₁`, and per job `f₂` costs strictly less. -/
theorem perWrite_le_perJob_gt [Nonempty H] {f₁ : H → κ} (hf₁ : Function.Injective f₁)
    {f₂ : H → κ'} {T : ℕ} (hT : ∀ c ∈ written f₂, (fibre f₂ c).card = T) (h2 : 2 ≤ T) :
    readoutCost f₁ ≤ readoutCost f₂ ∧
      (registrations f₂ : ℝ) * readoutCost f₂ = fibreBits f₂ ∧
      (registrations f₁ : ℝ) * readoutCost f₁ = Fintype.card H ∧
      (registrations f₂ : ℝ) * readoutCost f₂ < (registrations f₁ : ℝ) * readoutCost f₁ := by
  have h1 : readoutCost f₁ = 1 := readoutCost_of_injective hf₁
  have hc2 : readoutCost f₂ = Real.logb 2 T := readoutCost_uniform hT h2
  have hreg1 : registrations f₁ = Fintype.card H := (registrations_eq_card_iff f₁).2 hf₁
  have hjob2 : (registrations f₂ : ℝ) * readoutCost f₂ = fibreBits f₂ := by
    rw [hc2, fibreBits_uniform hT]
  refine ⟨(separated_le_uniform hf₁ hT h2).1, hjob2, by rw [h1, hreg1, mul_one], ?_⟩
  rw [hjob2, h1, hreg1, mul_one]
  have hr0 : (0 : ℝ) < registrations f₂ := by exact_mod_cast registrations_pos f₂
  linarith [fibreBits_le_card_sub f₂]

/-- **THEOREM** (the per-write crossover, exactly). For a readout of the `n³` histories into
`R(n) < n³` cells, the separated readout with its clock is cheaper per write exactly when
`n³/R(n) > 2`, and the two are equal exactly when `n³/R(n) = 2`. -/
theorem rank_perWrite_crossover {n : ℕ} (hn : 1 ≤ n) {f : Triple n → κ}
    (hf : registrations f = Whole.separatedRank ℝ n) (hR : Whole.separatedRank ℝ n < n ^ 3) :
    (readoutCost (id : Triple n → Triple n) < readoutCost f ↔ 2 < bestTicks ℝ n) ∧
      (readoutCost (id : Triple n → Triple n) = readoutCost f ↔ bestTicks ℝ n = 2) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hRp := separatedRank_pos ℝ hn
  have hn0 : (0 : ℝ) < (n : ℝ) ^ (3 : ℕ) := pow_pos (by exact_mod_cast hn) 3
  have hb : 0 < bestTicks ℝ n := div_pos hn0 hRp
  have hninj := (rank_job_lt_separated hn hf hR (oneTickLayout n)).1
  have hu : readoutCost f = Real.logb 2 (bestTicks ℝ n) := by
    rw [readoutCost_of_not_injective hninj]
    unfold unregisteredBits bestTicks
    rw [hf, card_triple, Real.logb_div hn0.ne' hRp.ne']
    push_cast; ring
  rw [readoutCost_of_injective Function.injective_id, hu]
  refine ⟨?_, ?_⟩
  · rw [Real.lt_logb_iff_rpow_lt one_lt_two hb, Real.rpow_one]
  · constructor
    · intro h
      have h' := (Real.logb_eq_iff_rpow_eq two_pos (by norm_num) hb).1 h.symm
      rw [Real.rpow_one] at h'
      exact h'.symm
    · intro h; rw [h, Real.logb_self_eq_one one_lt_two]

end Job

/-! ## §3 The horizon record: write at the first blank cell -/

section Arrivals

variable {α : Type*} [Fintype α] [DecidableEq α] (N : ℕ)

/-- The number of written cells of a record of `N` cells (`none` is blank). -/
def filled (m : Fin N → Option α) : ℕ := (Finset.univ.filter fun i => (m i).isSome).card

/-- **Write at the first blank cell.** The arrival `o` is written into cell `filled m`, read off
the record's own content; a full record is left as it is. No step index enters. -/
def firstBlank (m : Fin N → Option α) (o : α) : Fin N → Option α :=
  if h : filled N m < N then Function.update m ⟨filled N m, h⟩ (some o) else m

/-- The shift on a stream of arrivals: a reversible whole that presents arrival `k` at step `k`. -/
def shift (α : Type*) : (ℤ → α) ≃ (ℤ → α) where
  toFun w i := w (i + 1)
  invFun w i := w (i - 1)
  left_inv w := by funext i; simp
  right_inv w := by funext i; simp

/-- The reversible whole of arrivals. -/
def arrivalWhole (α : Type*) : ReversibleWhole (ℤ → α) := ⟨shift α⟩

/-- The whole of arrivals as a `ForwardWhole`. -/
abbrev arrivalF (α : Type*) : Metatime.ForwardWhole (ℤ → α) := ⟨shift α⟩

/-- **The horizon's arrival cut.** It observes the arrival of the current step and writes it at
the first blank of `N` cells. -/
def arrivalCut : FiniteCut (ℤ → α) α (Fin N → Option α) := ⟨fun w => w 0, firstBlank N⟩

/-- The blank record. -/
def blank : Fin N → Option α := fun _ => none

/-- The record holding the first `k` arrivals of `w`, in order. -/
def prefixMem (w : ℤ → α) (k : ℕ) : Fin N → Option α :=
  fun i => if (i : ℕ) < k then some (w i) else none

variable {N}

omit [Fintype α] [DecidableEq α] in
theorem shift_iterate (k : ℕ) (w : ℤ → α) (i : ℤ) : ((shift α)^[k] w) i = w (i + k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change ((shift α)^[k] w) (i + 1) = _
    rw [ih]; push_cast; ring_nf

theorem filled_prefixMem (w : ℤ → α) {k : ℕ} (hk : k ≤ N) : filled N (prefixMem N w k) = k := by
  unfold filled
  have : (Finset.univ.filter fun i : Fin N => (prefixMem N w k i).isSome) =
      Finset.univ.filter fun i : Fin N => (i : ℕ) < k := by
    refine Finset.filter_congr fun i _ => ?_
    by_cases h : (i : ℕ) < k <;> simp [prefixMem, h]
  rw [this, Fin.card_filter_val_lt]
  exact min_eq_right hk

omit [Fintype α] [DecidableEq α] in
theorem prefixMem_zero (w : ℤ → α) : prefixMem N w 0 = blank N := by
  funext i; simp [prefixMem, blank]

theorem firstBlank_prefixMem_lt (w : ℤ → α) {k : ℕ} (hk : k < N) (o : α) :
    firstBlank N (prefixMem N w k) o = Function.update (prefixMem N w k) ⟨k, hk⟩ (some o) := by
  unfold firstBlank
  rw [dif_pos (by rw [filled_prefixMem w hk.le]; exact hk)]
  congr 2
  exact filled_prefixMem w hk.le

theorem firstBlank_prefixMem_full (w : ℤ → α) (o : α) :
    firstBlank N (prefixMem N w N) o = prefixMem N w N := by
  unfold firstBlank
  rw [dif_neg (by rw [filled_prefixMem w le_rfl]; exact lt_irrefl N)]

/-- **THEOREM** (the arrivals in order). After `k` steps from blank the record holds the first
`min k N` arrivals, cell `i` the `i`-th. -/
theorem arrival_record_eq (w : ℤ → α) (k : ℕ) :
    recordAtF (arrivalF α) (arrivalCut N) (blank N) k w = prefixMem N w (min k N) := by
  induction k with
  | zero =>
    rw [Nat.zero_min, prefixMem_zero]; rfl
  | succ k ih =>
    rw [RegistrationCore.recordAtF_succ, ih]
    change firstBlank N (prefixMem N w (min k N)) (((shift α)^[k] w) 0) = _
    rw [shift_iterate, zero_add]
    by_cases hk : k < N
    · rw [min_eq_left hk.le, min_eq_left (by omega : k + 1 ≤ N), firstBlank_prefixMem_lt w hk]
      funext i
      by_cases hi : (i : ℕ) = k
      · have : i = ⟨k, hk⟩ := Fin.ext hi
        subst this
        simp [prefixMem]
      · rw [Function.update_of_ne (fun h => hi (by rw [h]))]
        simp only [prefixMem]
        by_cases hlt : (i : ℕ) < k
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]
    · rw [min_eq_right (by omega : N ≤ k), min_eq_right (by omega : N ≤ k + 1),
        firstBlank_prefixMem_full]

/-- **THEOREM** (cell `i` holds the `i`-th arrival). -/
theorem arrival_cell_eq (w : ℤ → α) {k : ℕ} (hk : k ≤ N) {i : ℕ} (hi : i < k) :
    recordAtF (arrivalF α) (arrivalCut N) (blank N) k w ⟨i, by omega⟩ = some (w i) := by
  rw [arrival_record_eq, min_eq_left hk]
  simp [prefixMem, hi]

/-- **THEOREM** (the record keeps the arrivals apart). Up to `N` steps, two runs of arrivals leave
the same record exactly when they agree on every arrival so far. -/
theorem arrival_record_inj (w w' : ℤ → α) {k : ℕ} (hk : k ≤ N) :
    recordAtF (arrivalF α) (arrivalCut N) (blank N) k w =
        recordAtF (arrivalF α) (arrivalCut N) (blank N) k w' ↔
      ∀ i : ℕ, i < k → w i = w' i := by
  constructor
  · intro h i hi
    have := congrFun h ⟨i, by omega⟩
    rw [arrival_cell_eq w hk hi, arrival_cell_eq w' hk hi] at this
    exact Option.some_injective _ this
  · intro h
    rw [arrival_record_eq, arrival_record_eq]
    funext i
    simp only [prefixMem]
    split_ifs with hi
    · rw [h i (lt_of_lt_of_le hi (min_le_left _ _))]
    · rfl

/-- **THEOREM** (a full record drops what arrives). The record at every step depends only on the
first `N` arrivals: arrival `N` and every later one is lost. -/
theorem arrival_drops (w w' : ℤ → α) (h : ∀ i : ℕ, i < N → w i = w' i) (k : ℕ) :
    recordAtF (arrivalF α) (arrivalCut N) (blank N) k w =
      recordAtF (arrivalF α) (arrivalCut N) (blank N) k w' := by
  rw [arrival_record_eq, arrival_record_eq]
  funext i
  simp only [prefixMem]
  split_ifs with hi
  · rw [h i i.isLt]
  · rfl

/-- At each step the update slice is injective on the memories it can meet. -/
theorem arrival_injOn (k : ℕ) (o : α) :
    Set.InjOn (fun m => (arrivalCut N).u m o)
      (compatibleMem (arrivalF α) (arrivalCut N) (blank N) k o : Set (Fin N → Option α)) := by
  intro m₁ h₁ m₂ h₂ heq
  obtain ⟨w₁, hw₁, -⟩ := (mem_compatibleMem _ _ _ _ _ _).1 (Finset.mem_coe.1 h₁)
  obtain ⟨w₂, hw₂, -⟩ := (mem_compatibleMem _ _ _ _ _ _).1 (Finset.mem_coe.1 h₂)
  rw [arrival_record_eq] at hw₁ hw₂
  subst hw₁ hw₂
  change firstBlank N _ o = firstBlank N _ o at heq
  by_cases hk : min k N < N
  · rw [firstBlank_prefixMem_lt w₁ hk, firstBlank_prefixMem_lt w₂ hk] at heq
    funext i
    by_cases hi : i = ⟨min k N, hk⟩
    · subst hi; simp [prefixMem]
    · have := congrFun heq i
      rwa [Function.update_of_ne hi, Function.update_of_ne hi] at this
  · have hm : min k N = N := by omega
    rw [hm] at heq ⊢
    rw [firstBlank_prefixMem_full, firstBlank_prefixMem_full] at heq
    exact heq

/-- **THEOREM** (no count of its own). The arrival cut's count is zero at every label: the record
fills and stays full with no registration of its own. -/
theorem arrival_count_zero (t : ℕ) :
    (cutCount (arrivalF α) (arrivalCut N) (blank N)).count t = 0 := by
  change updateCutTime _ _ _ t = 0
  unfold updateCutTime
  refine Finset.sum_eq_zero fun k _ => ?_
  exact (stepMergedBits_eq_zero_iff _ _ _ k).2 fun o _ => arrival_injOn k o

/-- **THEOREM** (no tick). By `tick_iff_collapse`, the arrival cut never ticks: at no step does
its update merge memory states it could meet. -/
theorem arrival_no_tick (k : ℕ) :
    ¬ 0 < (cutCount (arrivalF α) (arrivalCut N) (blank N)).elapsed k (k + 1) ∧
      ∀ o ∈ realizedObs (arrivalF α) (arrivalCut N) k,
        Set.InjOn (fun m => (arrivalCut N).u m o)
          (compatibleMem (arrivalF α) (arrivalCut N) (blank N) k o : Set (Fin N → Option α)) := by
  refine ⟨?_, fun o _ => arrival_injOn k o⟩
  simp [TickCount.elapsed, arrival_count_zero]

/-- **THEOREM** (the record is not a clock). The arrival cut's count shares a clock with no count
that is unending, in particular with no emitter whose own count runs on. -/
theorem arrival_no_shared_clock {P : TickCount ℕ} (hP : P.Unending) :
    ¬ P.SharedClock (cutCount (arrivalF α) (arrivalCut N) (blank N)) := by
  refine no_shared_clock hP ⟨0, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (arrival_count_zero t).le

/-! ### The same update on the record ledger -/

/-- Before it is full, the first-blank update is injective on any set of (record, arrival) pairs
whose records all have `j < N` cells written and cell `j` blank. -/
theorem firstBlank_injOn_level {S : Set ((Fin N → Option α) × α)} {j : ℕ} (hj : j < N)
    (hS : ∀ p ∈ S, filled N p.1 = j ∧ p.1 ⟨j, hj⟩ = none) :
    Set.InjOn (fun p : (Fin N → Option α) × α => firstBlank N p.1 p.2) S := by
  rintro ⟨m₁, o₁⟩ h₁ ⟨m₂, o₂⟩ h₂ heq
  obtain ⟨hf₁, hb₁⟩ := hS _ h₁
  obtain ⟨hf₂, hb₂⟩ := hS _ h₂
  have e₁ : firstBlank N m₁ o₁ = Function.update m₁ ⟨j, hj⟩ (some o₁) := by
    unfold firstBlank; rw [dif_pos (by rw [hf₁]; exact hj)]; congr 2
  have e₂ : firstBlank N m₂ o₂ = Function.update m₂ ⟨j, hj⟩ (some o₂) := by
    unfold firstBlank; rw [dif_pos (by rw [hf₂]; exact hj)]; congr 2
  simp only at heq
  rw [e₁, e₂] at heq
  have ho : o₁ = o₂ := by
    have := congrFun heq ⟨j, hj⟩
    simp only [Function.update_self] at this
    exact Option.some_injective _ this
  refine Prod.ext ?_ ho
  funext i
  by_cases hi : i = ⟨j, hj⟩
  · subst hi; rw [hb₁, hb₂]
  · have := congrFun heq i
    rwa [Function.update_of_ne hi, Function.update_of_ne hi] at this

/-- **THEOREM** (merge-free while a cell is blank). A horizon record whose step-`k` update is the
first-blank write, and whose records of positive weight at step `k` all have `j < N` cells
written and cell `j` blank, merges nothing at step `k`. -/
theorem firstBlank_merged_eq_zero {bath : Landauer.ThermalBath}
    (Hr : HorizonRecord bath (Fin N → Option α) α) {k j : ℕ} (hj : j < N)
    (habs : Hr.absorb k = fun p => firstBlank N p.1 p.2)
    (hS : ∀ p, 0 < (Hr.joint k).prob p → filled N p.1 = j ∧ p.1 ⟨j, hj⟩ = none) :
    Hr.merged k = 0 := by
  rw [Hr.merged_eq_zero_iff_injOn, habs]
  exact firstBlank_injOn_level hj fun p hp => hS p hp

/-- **THEOREM** (a full record merges what arrives). A horizon record whose step-`k` update is the
first-blank write, with a full record `m` arriving with each of two labels `o₁ ≠ o₂` at positive
weight, merges at step `k`. The arrival cut's own count does not advance there
(`arrival_count_zero`): the record ledger sees a loss of the label that the core count of memory
collapses does not. -/
theorem firstBlank_merged_pos {bath : Landauer.ThermalBath}
    (Hr : HorizonRecord bath (Fin N → Option α) α) {k : ℕ}
    (habs : Hr.absorb k = fun p => firstBlank N p.1 p.2) {m : Fin N → Option α}
    (hm : filled N m = N) {o₁ o₂ : α} (ho : o₁ ≠ o₂) (h₁ : 0 < (Hr.joint k).prob (m, o₁))
    (h₂ : 0 < (Hr.joint k).prob (m, o₂)) : 0 < Hr.merged k := by
  refine lt_of_le_of_ne (Hr.merged_nonneg k) (fun h => ?_)
  have hinj := (Hr.merged_eq_zero_iff_injOn k).1 h.symm
  rw [habs] at hinj
  have hfull : ∀ o, firstBlank N m o = m := fun o => by
    unfold firstBlank; rw [dif_neg (by rw [hm]; exact lt_irrefl N)]
  have := hinj (show (m, o₁) ∈ {x | 0 < (Hr.joint k).prob x} from h₁)
    (show (m, o₂) ∈ {x | 0 < (Hr.joint k).prob x} from h₂) (by simp only [hfull])
  exact ho (Prod.ext_iff.1 this).2

/-! ### A job presented in sequence -/

/-- **THEOREM** (a separated record of a job presented in sequence needs no clock). Let the whole
present the `n³` histories of the job one per step, in any order `e`. The arrival cut with `n³`
cells then holds every history in exactly one cell after `n³` steps, and its count is zero at every
label. -/
theorem sequential_job_no_clock {n : ℕ} (e : Fin (n ^ 3) ≃ Triple n) (w : ℤ → Triple n)
    (hw : ∀ i : Fin (n ^ 3), w (i : ℕ) = e i) :
    (∀ x : Triple n, ∃! i : Fin (n ^ 3),
        recordAtF (arrivalF (Triple n)) (arrivalCut (n ^ 3)) (blank (n ^ 3)) (n ^ 3) w i =
          some x) ∧
      ∀ t, (cutCount (arrivalF (Triple n)) (arrivalCut (n ^ 3)) (blank (n ^ 3))).count t = 0 := by
  refine ⟨fun x => ?_, arrival_count_zero⟩
  have hcell : ∀ i : Fin (n ^ 3),
      recordAtF (arrivalF (Triple n)) (arrivalCut (n ^ 3)) (blank (n ^ 3)) (n ^ 3) w i =
        some (e i) := fun i => by
    rw [← hw i]; exact arrival_cell_eq w le_rfl i.isLt
  refine ⟨e.symm x, ?_, fun i hi => ?_⟩
  · dsimp only; rw [hcell, e.apply_symm_apply]
  dsimp only at hi
  rw [hcell] at hi
  rw [← Option.some_injective _ hi, e.symm_apply_apply]

end Arrivals

/-! ## §4 The outcome -/

open HorizonPencil Jacobson in
/-- **THEOREM** (outcome (a)). Three facts together.
1. **The job** (histories written at one readout step). For all large `n`, every readout of the
   `n³` histories into `R(n)` cells merges at most `n³ − R(n)` bits, strictly fewer than the clock
   registrations of every clocked layout of the separated record.
2. **The horizon** (arrivals one per step). For every `N`, the first-blank cut keeps the first
   `N` arrivals apart, in order, with its own count zero at every label.
3. **Least forced heat** at the horizon. In a family containing a member that keeps everything,
   every selected member keeps everything wherever bits cross (`θ = 1`). -/
theorem horizon_clock_outcome :
    (∀ᶠ n : ℕ in atTop, ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (f : Triple n → κ),
        registrations f = Whole.separatedRank ℝ n →
        ∀ {V T : ℕ}, ClockedLayout n V T →
          ¬ Function.Injective f ∧ fibreBits f < ((V * T : ℕ) : ℝ)) ∧
      (∀ (N : ℕ) {α : Type} [Fintype α] [DecidableEq α] (w w' : ℤ → α),
        (recordAtF (arrivalF α) (arrivalCut N) (blank N) N w =
            recordAtF (arrivalF α) (arrivalCut N) (blank N) N w' ↔ ∀ i : ℕ, i < N → w i = w' i) ∧
          ∀ t, (cutCount (arrivalF α) (arrivalCut N) (blank N)).count t = 0) ∧
      (∀ {d : ℕ} {Hg : HorizonGeometry d} {ι : Type*} {L : LostRegistrars Hg ι}
        {S : Set (Member L)} {m m₀ : Member L}, LeastForcedHeat S m → m₀ ∈ S →
          (∀ k, IsNull k → m₀.θ k = 1) → ∀ k, IsNull k → L.bits k ≠ 0 → m.θ k = 1) := by
  refine ⟨?_, fun N α _ _ w w' => ⟨arrival_record_inj w w' le_rfl, arrival_count_zero⟩,
    fun hm h₀ h₀1 => (least_mergeFree hm h₀ h₀1).2⟩
  filter_upwards [rank_lt_cube_eventually, eventually_ge_atTop 1] with n hR hn
  intro κ _ _ f hf V T L
  obtain ⟨h1, -, h3⟩ := rank_job_lt_separated hn hf hR L
  exact ⟨h1, h3⟩

end

end Unification.HorizonClock

#print axioms Unification.HorizonClock.clockedEvents_card
#print axioms Unification.HorizonClock.clock_least
#print axioms Unification.HorizonClock.clock_per_write
#print axioms Unification.HorizonClock.clockedBits_bool
#print axioms Unification.HorizonClock.clockedBits_bool_strictMono
#print axioms Unification.HorizonClock.logb_two_le_sub_one
#print axioms Unification.HorizonClock.fibreBits_le_card_sub
#print axioms Unification.HorizonClock.job_separated_cost
#print axioms Unification.HorizonClock.job_merging_lt_separated
#print axioms Unification.HorizonClock.rank_lt_cube_eventually
#print axioms Unification.HorizonClock.rank_job_lt_separated
#print axioms Unification.HorizonClock.perWrite_le_perJob_gt
#print axioms Unification.HorizonClock.rank_perWrite_crossover
#print axioms Unification.HorizonClock.shift_iterate
#print axioms Unification.HorizonClock.filled_prefixMem
#print axioms Unification.HorizonClock.arrival_record_eq
#print axioms Unification.HorizonClock.arrival_cell_eq
#print axioms Unification.HorizonClock.arrival_record_inj
#print axioms Unification.HorizonClock.arrival_drops
#print axioms Unification.HorizonClock.arrival_injOn
#print axioms Unification.HorizonClock.arrival_count_zero
#print axioms Unification.HorizonClock.arrival_no_tick
#print axioms Unification.HorizonClock.arrival_no_shared_clock
#print axioms Unification.HorizonClock.firstBlank_injOn_level
#print axioms Unification.HorizonClock.firstBlank_merged_eq_zero
#print axioms Unification.HorizonClock.firstBlank_merged_pos
#print axioms Unification.HorizonClock.sequential_job_no_clock
#print axioms Unification.HorizonClock.horizon_clock_outcome
