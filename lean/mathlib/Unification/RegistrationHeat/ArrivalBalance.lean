import Unification.RegistrationHeat.HorizonClock
import Unification.RegistrationHeat.Weighted
import Unification.RegistrationHeat.WitnessCongruence

/-!
# The balance from the first-blank horizon record

`HorizonClock.arrivalCut N` writes each arrival at the first blank of `N` cells: a finite cut of
the reversible shift with count zero at every label. Here its update is put on the record ledger,
its arrivals are tied to the emitters' lost registrations, its cells to the cross-section's
registrars, and the consequences for the balance and Einstein's equation are proved.

**§1 The first-blank record on the ledger.** `arrivalRecord` is a `HorizonRecord` whose update is
`fbAbsorb N` (the first-blank write; no step index) at every step, arrivals independent with law
`lab`. On everything it meets the update writes cell `k` at step `k` (`fbAbsorb_eq_cellAbsorb`), so
its laws are those of D⁷'s cell record (`arrival_eq_cell_ledger`). THEOREMS: it absorbs
`J H(lab)` (`arrival_condInfo`), holds `H(μ₀) + min(k, N) H(lab)` (`arrival_record_entropy`),
merges `(J − min(J, N)) H(lab)` (`arrival_mergedInfo`), nothing with room (`arrival_mergeFree`),
pays exactly its merge (`arrival_heat_eq`); every record of positive weight has `min(k, N)` cells
filled (`arrival_filled`) and holds the core cut's memory for some stream (`arrival_support_core`).

**§2 Whole ticks.** `wholeTicks A p q`, the whole numbers passed by the count `A` over `[p, q]`,
is within one of `A.elapsed p q` (`wholeTicks_sub_lt`), exact iff the fractional parts agree
(`wholeTicks_eq_iff`), additive along the label (`wholeTicks_add`).

**§3 The pencil.** The arrivals of the pencil of `k` are the whole ticks of its lost count
(`LostRegistrars.arrivals`, and the weighted form). The tick record (`tickRecord`: fair ticks, own
capacity `H(μ₀) + ln 2` per filled cell) absorbs `J ln 2`; `labels_are_lost` holds on one pencil
iff the lost count is the whole number of arrivals (`arrival_labels_are_lost_iff`), and always to
within less than one bit (`arrival_labels_within_one_bit`). It is saturated against its own
capacity at every step (`tick_saturated`), which is `ln` of a whole number (`ownCap_eq_log`), and
short by `N ln (3/2)` of the capacity of its `3^N` cell states (`tick_blank_gap`).

**§4 The cone.** Exact whole counts on every null pencil are excluded where anything crosses
(`quadratic_int_vanish`, `tick_labels_vanish`, `cellsExact_vanish`). A count that is quadratic and
bounded along every null ray is zero (`quadratic_bounded_vanish`). With **NAMED HYPOTHESIS**
`CellsAreRegistrars C c` (the cross-section gains the `c k` cells the record fills, to within one
registrar): the balance holds exactly iff `J − c` is bounded along every null ray
(`balance_iff_bounded_mismatch`); with `c = J` it holds exactly and `ℓ = 1` (`balance_of_cells`,
`ell_eq_one_of_cells`), and conversely (`cells_iff_balance`). A full record that drops arrivals
balances iff its drops, equivalently its heat, are bounded along every ray
(`balance_iff_drops_bounded`, `balance_iff_heat_bounded`); spare blank cells counted as gained
likewise (`balance_iff_spare_bounded`); one-pencil forms `spare_cells` (`ℓ < 1`) and
`dropped_arrivals` (`ℓ > 1`, heat `(J − N)/J` of the flux). Against the cross-section's capacity
the record is saturated at the end iff the gain is exactly its filled cells
(`tick_real_saturated_iff`), so not on the cone (`tick_real_saturation_vanish`); to within one bit
under the floor reading (`tick_real_deficit_lt`).

**Capstones.** `einstein_of_arrival_cells`, `weighted_einstein_of_arrival_cells`,
`einstein_iff_bounded_mismatch`, `arrival_capstone`; inhabited by the existing witnesses
(`arrival_inhabited`, `arrival_inhabited_metric`).
-/

namespace Unification.RegistrationCore

open Landauer Finset TimeFromReversibleWhole

noncomputable section

/-! ## §1 The first-blank record on the ledger -/

section Ledger

/-- **THEOREM**. Two maps that agree on the support of `p` push `p` to the same law. -/
theorem pushDist_congr_support {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] [DecidableEq Ω']
    {f g : Ω → Ω'} (p : ProbDist Ω) (h : ∀ x, 0 < p.prob x → f x = g x) :
    pushDist f p = pushDist g p := by
  ext y
  rw [pushDist_prob, pushDist_prob, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases (p.nonneg x).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · rw [h x h0]

variable {M₀ α : Type} [Fintype M₀] [DecidableEq M₀] [Fintype α] [DecidableEq α]

/-- The write map of a cell that is filled with the arrival itself. -/
def fillWrite : ℕ → α → Option α := fun _ => some

/-- **The first-blank update on the ledger.** The prior part `M₀` is kept; the arrival is written
at the first blank cell (`HorizonClock.firstBlank`, the update of `HorizonClock.arrivalCut`). No
step index enters. -/
def fbAbsorb (N : ℕ) : (M₀ × (Fin N → Option α)) × α → M₀ × (Fin N → Option α) :=
  fun x => (x.1.1, HorizonClock.firstBlank N x.1.2 x.2)

variable (N : ℕ) (μ₀ : ProbDist M₀) (lab : ProbDist α)

/-- The law of the record before step `k`. It is the law of `cellLaw` with cells filled by the
arrival itself and blank `none`; that this is the law of the first-blank record is the theorem
`arrivalHistory`'s `rec_succ`, from `fbAbsorb_eq_cellAbsorb`. -/
abbrev arrLaw (k : ℕ) : ProbDist (M₀ × (Fin N → Option α)) :=
  cellLaw N (fillWrite (α := α)) μ₀ none lab k

/-- **THEOREM** (written cells). Before step `k`, every cell `j < k` holds an arrival. -/
theorem arrLaw_written (k : ℕ) {x : M₀ × (Fin N → Option α)}
    (hx : 0 < (arrLaw N μ₀ lab k).prob x) : ∀ j : Fin N, (j : ℕ) < k → (x.2 j).isSome := by
  induction k generalizing x with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero _)
  | succ k ih =>
    intro j hj
    obtain ⟨y, hy, hpos⟩ := exists_of_pushDist_pos _ _ hx
    have hy1 := ih (prod_pos_fst _ _ hpos)
    subst hy
    unfold cellAbsorb
    split_ifs with hk
    · simp only
      by_cases hjk : j = ⟨k, hk⟩
      · subst hjk; simp [fillWrite]
      · rw [Function.update_of_ne hjk]
        have : (j : ℕ) ≠ k := fun h => hjk (Fin.ext h)
        exact hy1 j (by omega)
    · exact hy1 j (by have := j.isLt; omega)

/-- **THEOREM** (the fill count). Every record of positive weight before step `k` has exactly
`min k N` cells written. -/
theorem arrLaw_filled (k : ℕ) {x : M₀ × (Fin N → Option α)}
    (hx : 0 < (arrLaw N μ₀ lab k).prob x) : HorizonClock.filled N x.2 = min k N := by
  have hb := cellLaw_blank N fillWrite μ₀ none lab k hx
  have hw := arrLaw_written N μ₀ lab k hx
  unfold HorizonClock.filled
  have : (univ.filter fun i : Fin N => (x.2 i).isSome) = univ.filter fun i : Fin N => (i : ℕ) < k := by
    refine Finset.filter_congr fun i _ => ?_
    constructor
    · intro h
      by_contra hlt
      push Not at hlt
      rw [hb i hlt] at h
      simp at h
    · intro h; exact hw i h
  rw [this, Fin.card_filter_val_lt, min_comm]

/-- **THEOREM** (the first-blank update is the cell update, on what it meets). On every
(record, arrival) of positive weight at step `k`, writing at the first blank cell is writing at
cell `k` (while `k < N`) and keeping the record (once full). -/
theorem fbAbsorb_eq_cellAbsorb (k : ℕ) {x : (M₀ × (Fin N → Option α)) × α}
    (hx : 0 < ((arrLaw N μ₀ lab k).prod lab).prob x) :
    fbAbsorb N x = cellAbsorb N fillWrite k x := by
  have hf := arrLaw_filled N μ₀ lab k (prod_pos_fst _ _ hx)
  unfold fbAbsorb cellAbsorb HorizonClock.firstBlank
  by_cases hk : k < N
  · have hlt : HorizonClock.filled N x.1.2 < N := by rw [hf, min_eq_left hk.le]; exact hk
    rw [dif_pos hlt, dif_pos hk]
    have he : (⟨HorizonClock.filled N x.1.2, hlt⟩ : Fin N) = ⟨k, hk⟩ :=
      Fin.ext (show HorizonClock.filled N x.1.2 = k by rw [hf, min_eq_left hk.le])
    rw [he]; rfl
  · have hge : ¬ HorizonClock.filled N x.1.2 < N := by
      rw [hf, min_eq_right (by omega)]; exact lt_irrefl N
    rw [dif_neg hge, dif_neg hk]

/-- **The first-blank record history.** Joint law of (record, arrival) at step `k`: the record's
law times `lab` (arrivals independent of what the record holds); the update is `fbAbsorb N` at
every step, the same map at every step; every step a tight second-law process. -/
def arrivalHistory (bath : ThermalBath) (b₀ : α) :
    CorrRecordHistory bath (M₀ × (Fin N → Option α)) α where
  joint k := (arrLaw N μ₀ lab k).prod lab
  absorb _ := fbAbsorb N
  slot := b₀
  proc k := tightProcess bath ((arrLaw N μ₀ lab k).prod lab)
    ((fstDist ((arrLaw N μ₀ lab (k + 1)).prod lab)).prod (ProbDist.pointMass b₀))
  initial_eq _ := rfl
  final_eq _ := rfl
  rec_succ k := by
    rw [fstDist_prod]
    show pushDist (cellAbsorb N fillWrite k) _ = _
    exact pushDist_congr_support _ fun x hx => (fbAbsorb_eq_cellAbsorb N μ₀ lab k hx).symm

/-- **The first-blank horizon record**, with a capacity bounding its entropy. -/
def arrivalRecord (bath : ThermalBath) (b₀ : α) (cap : ℕ → ℝ)
    (hcap : ∀ k, shannonEntropy (arrLaw N μ₀ lab k) ≤ cap k) :
    HorizonRecord bath (M₀ × (Fin N → Option α)) α where
  toCorrRecordHistory := arrivalHistory N μ₀ lab bath b₀
  cap := cap
  entropy_le k := by
    change shannonEntropy (fstDist ((arrLaw N μ₀ lab k).prod lab)) ≤ _
    rw [fstDist_prod]; exact hcap k

variable (bath : ThermalBath) (b₀ : α) (cap : ℕ → ℝ)
  (hcap : ∀ k, shannonEntropy (arrLaw N μ₀ lab k) ≤ cap k)

/-- **THEOREM** (the first-blank record is D⁷'s cell record on the ledger). Its absorbed
information, merged information, heat and record laws are those of `cellRecord` with cells
filled by the arrival: only the update differs, and it agrees on everything it meets. -/
theorem arrival_eq_cell_ledger :
    (arrivalRecord N μ₀ lab bath b₀ cap hcap).joint =
        (cellRecord N fillWrite μ₀ none lab bath b₀ cap hcap).joint ∧
      (∀ p q, (arrivalRecord N μ₀ lab bath b₀ cap hcap).condInfo p q =
        (cellRecord N fillWrite μ₀ none lab bath b₀ cap hcap).condInfo p q) ∧
      (∀ p q, (arrivalRecord N μ₀ lab bath b₀ cap hcap).mergedInfo p q =
        (cellRecord N fillWrite μ₀ none lab bath b₀ cap hcap).mergedInfo p q) ∧
      (∀ p q, (arrivalRecord N μ₀ lab bath b₀ cap hcap).heat p q =
        (cellRecord N fillWrite μ₀ none lab bath b₀ cap hcap).heat p q) :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- **THEOREM** (what is absorbed). Over `[p, q)` the record absorbs `(q − p) H(lab)`. -/
theorem arrival_condInfo (p q : ℕ) :
    (arrivalRecord N μ₀ lab bath b₀ cap hcap).condInfo p q = (q - p : ℕ) * shannonEntropy lab :=
  cell_condInfo N fillWrite μ₀ none lab bath b₀ cap hcap p q

/-- **THEOREM** (what is held). After `k` steps the record holds `H(μ₀) + min(k, N) H(lab)`. -/
theorem arrival_record_entropy (k : ℕ) :
    shannonEntropy (arrLaw N μ₀ lab k) = shannonEntropy μ₀ + (min k N : ℕ) * shannonEntropy lab := by
  rw [cellLaw_entropy]
  have hs : ∀ j, shannonEntropy (pushDist (fillWrite j) lab) = shannonEntropy lab := fun j =>
    (shannonEntropy_push_eq_iff_injOn _ lab).2 (Option.some_injective α).injOn
  simp only [hs, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem arrival_record_entropy' (k : ℕ) :
    shannonEntropy ((arrivalRecord N μ₀ lab bath b₀ cap hcap).record k) =
      shannonEntropy μ₀ + (min k N : ℕ) * shannonEntropy lab := by
  change shannonEntropy (fstDist ((arrLaw N μ₀ lab k).prod lab)) = _
  rw [fstDist_prod, arrival_record_entropy]

/-- **THEOREM** (what is merged). Over its first `J` steps the record merges exactly
`(J − min(J, N)) H(lab)`: nothing while a cell is blank, every arrival once it is full. -/
theorem arrival_mergedInfo (J : ℕ) :
    (arrivalRecord N μ₀ lab bath b₀ cap hcap).mergedInfo 0 J =
      (J - min J N : ℕ) * shannonEntropy lab := by
  have h := (arrivalRecord N μ₀ lab bath b₀ cap hcap).entropy_gain_eq (Nat.zero_le J)
  rw [arrival_record_entropy', arrival_record_entropy', arrival_condInfo] at h
  rw [Nat.cast_sub (min_le_left J N)]
  simp only [Nat.zero_min, Nat.cast_zero, zero_mul, add_zero, Nat.sub_zero] at h
  linarith

/-- **THEOREM** (merge-free while there is room). With `J ≤ N` the record merges nothing over its
first `J` steps. -/
theorem arrival_mergeFree {J : ℕ} (hJ : J ≤ N) :
    (arrivalRecord N μ₀ lab bath b₀ cap hcap).MergeFree 0 J := by
  rw [HorizonRecord.mergeFree_iff, arrival_mergedInfo, min_eq_left hJ, Nat.sub_self,
    Nat.cast_zero, zero_mul]

/-- **THEOREM** (tight). The record exports exactly `k_B T ×` what it merges. -/
theorem arrival_heat_eq (p q : ℕ) :
    (arrivalRecord N μ₀ lab bath b₀ cap hcap).heat p q =
      bath.kT * (arrivalRecord N μ₀ lab bath b₀ cap hcap).mergedInfo p q :=
  cell_heat_eq N fillWrite μ₀ none lab bath b₀ cap hcap p q

/-- **THEOREM** (cells filled). Every record of positive weight after `k` steps has `min(k, N)`
cells filled. -/
theorem arrival_filled (k : ℕ) {x : M₀ × (Fin N → Option α)}
    (hx : 0 < ((arrivalRecord N μ₀ lab bath b₀ cap hcap).record k).prob x) :
    HorizonClock.filled N x.2 = min k N := by
  change 0 < (fstDist ((arrLaw N μ₀ lab k).prod lab)).prob x at hx
  rw [fstDist_prod] at hx
  exact arrLaw_filled N μ₀ lab k hx

/-- **THEOREM** (every record on the ledger is a memory of the core cut). Every record of positive weight
after `k` steps is the prior part together with the memory that `HorizonClock.arrivalCut N`, a
finite cut of the reversible shift, holds after `k` steps from blank for some stream of
arrivals. -/
theorem arrival_support_core [Inhabited α] (k : ℕ) {x : M₀ × (Fin N → Option α)}
    (hx : 0 < ((arrivalRecord N μ₀ lab bath b₀ cap hcap).record k).prob x) :
    ∃ w : ℤ → α, x.2 = recordAtF (HorizonClock.arrivalF α) (HorizonClock.arrivalCut N)
      (HorizonClock.blank N) k w := by
  change 0 < (fstDist ((arrLaw N μ₀ lab k).prod lab)).prob x at hx
  rw [fstDist_prod] at hx
  have hb := cellLaw_blank N fillWrite μ₀ none lab k hx
  have hw := arrLaw_written N μ₀ lab k hx
  let w : ℤ → α := fun i => if h : 0 ≤ i ∧ i < N then
    (x.2 ⟨i.toNat, by omega⟩).getD default else default
  refine ⟨w, ?_⟩
  rw [HorizonClock.arrival_record_eq]
  funext i
  simp only [HorizonClock.prefixMem]
  have hwi : w (i : ℕ) = (x.2 i).getD default := by
    simp only [w]
    rw [dif_pos ⟨by omega, by exact_mod_cast i.isLt⟩]
    congr 2
  split_ifs with hi
  · rw [hwi]
    have hs := hw i (lt_of_lt_of_le hi (min_le_left _ _))
    cases h : x.2 i with
    | none => rw [h] at hs; simp at hs
    | some a => rfl
  · exact hb i (by have := i.isLt; omega)

end Ledger

/-! ## §2 The whole ticks of a count -/

section WholeTicks

/-- **The whole ticks a count makes over `[p, q]`**: the whole numbers `n` with
`count p < n ≤ count q`, one for each registration the count completes in the interval. -/
def wholeTicks (A : TickCount ℝ) (p q : ℝ) : ℕ := (⌊A.count q⌋ - ⌊A.count p⌋).toNat

theorem wholeTicks_cast (A : TickCount ℝ) {p q : ℝ} (hpq : p ≤ q) :
    (wholeTicks A p q : ℝ) = (⌊A.count q⌋ : ℝ) - ⌊A.count p⌋ := by
  have h : 0 ≤ ⌊A.count q⌋ - ⌊A.count p⌋ := sub_nonneg.2 (Int.floor_mono (A.mono hpq))
  have h2 : ((wholeTicks A p q : ℕ) : ℤ) = ⌊A.count q⌋ - ⌊A.count p⌋ := Int.toNat_of_nonneg h
  have := congrArg (fun z : ℤ => (z : ℝ)) h2
  simpa using this

/-- **THEOREM** (less than one tick apart). The whole ticks over `[p, q]` differ from the real
count `elapsed p q` by less than one. -/
theorem wholeTicks_sub_lt (A : TickCount ℝ) {p q : ℝ} (hpq : p ≤ q) :
    |A.elapsed p q - wholeTicks A p q| < 1 := by
  rw [wholeTicks_cast A hpq, TickCount.elapsed]
  have h1 := Int.floor_le (A.count q)
  have h2 := Int.lt_floor_add_one (A.count q)
  have h3 := Int.floor_le (A.count p)
  have h4 := Int.lt_floor_add_one (A.count p)
  rw [abs_lt]; constructor <;> linarith

/-- **THEOREM** (exact exactly when the fractional parts agree). The whole ticks equal the real
count exactly when the count stands at the same fraction of a tick at both ends. -/
theorem wholeTicks_eq_iff (A : TickCount ℝ) {p q : ℝ} (hpq : p ≤ q) :
    (wholeTicks A p q : ℝ) = A.elapsed p q ↔ Int.fract (A.count q) = Int.fract (A.count p) := by
  rw [wholeTicks_cast A hpq, TickCount.elapsed, Int.fract, Int.fract]
  constructor <;> intro h <;> linarith

/-- **THEOREM** (presented in sequence). The whole ticks over `[p, r]` are those over `[p, q]`
followed by those over `[q, r]`. -/
theorem wholeTicks_add (A : TickCount ℝ) {p q r : ℝ} (hpq : p ≤ q) (hqr : q ≤ r) :
    wholeTicks A p r = wholeTicks A p q + wholeTicks A q r := by
  have h1 := Int.floor_mono (A.mono hpq)
  have h2 := Int.floor_mono (A.mono hqr)
  unfold wholeTicks
  omega

end WholeTicks

end

end Unification.RegistrationCore

/-! ## §3 On a horizon pencil -/

namespace Unification.RegistrationCore.HorizonPencil

open Landauer Jacobson Matrix TimeFromReversibleWhole

noncomputable section

variable {d : ℕ} {H : HorizonGeometry d} {ι : Type*}

/-! ### The arrivals are the pencil's lost ticks -/

/-- **The arrivals along the pencil of `k`**: the whole ticks of the pencil's lost count
(`EmitterFamily.pencilCount`, the emitters' own counts after their crossings, read along the
label) over the pencil's interval. Presented in the order of the label (`wholeTicks_add`). -/
def LostRegistrars.arrivals (L : LostRegistrars H ι) (k : Fin d → ℝ) : ℕ :=
  wholeTicks (L.family k).pencilCount (L.start k) (L.stop k)

/-- **THEOREM**. The arrivals differ from the pencil's lost count by less than one tick. -/
theorem LostRegistrars.arrivals_sub_lt (L : LostRegistrars H ι) (k : Fin d → ℝ) :
    |L.bits k - L.arrivals k| < 1 :=
  wholeTicks_sub_lt _ (L.start_le k)

/-- The same for a weighted count: the whole ticks of the weighted pencil count. -/
def WeightedLostRegistrars.arrivals (L : WeightedLostRegistrars H ι) (k : Fin d → ℝ) : ℕ :=
  wholeTicks (L.family k).pencilCount (L.start k) (L.stop k)

theorem WeightedLostRegistrars.arrivals_sub_lt (L : WeightedLostRegistrars H ι) (k : Fin d → ℝ) :
    |L.bits k - L.arrivals k| < 1 :=
  wholeTicks_sub_lt _ (L.start_le k)

/-- **THEOREM** (the weighted count is quadratic along null rays). As
`LostRegistrars.bits_smul`, from the weighted heat law. -/
theorem WeightedLostRegistrars.bits_smul (L : WeightedLostRegistrars H ι) (hR : L.Reversible)
    {k : Fin d → ℝ} (hk : IsNull k) {t : ℝ} (ht : t ≠ 0) :
    L.bits (t • k) = t ^ 2 * L.bits k := by
  have htk := (deltaA_smul H hk ht).1
  have h1 := L.heat_law hR (t • k) htk
  have h2 := L.heat_law hR k hk
  rw [H.heat_flux _ htk] at h1
  rw [H.heat_flux _ hk] at h2
  have scale : (t • k) ⬝ᵥ (H.T *ᵥ (t • k)) = t ^ 2 * (k ⬝ᵥ (H.T *ᵥ k)) := by
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [scale] at h1
  have hT := horizon_TU_pos H
  have hl := Real.log_pos one_lt_two
  have : H.TU * Real.log 2 * L.bits (t • k) = H.TU * Real.log 2 * (t ^ 2 * L.bits k) := by
    nlinarith
  exact mul_left_cancel₀ (mul_pos hT hl).ne' this

/-! ### The record of fair ticks -/

/-- The fair tick: a two-way label of one bit (`bool_entropy_eq_log_two_iff`). -/
abbrev fairTick : ProbDist Bool := uniformHist Bool

theorem fairTick_entropy : shannonEntropy fairTick = Real.log 2 := by
  rw [uniformHist_entropy, Fintype.card_bool]; norm_num

variable {M₀ : Type} [Fintype M₀] [DecidableEq M₀]

/-- The record's own capacity: what it held before, plus `ln 2` per filled cell. -/
def ownCap (N : ℕ) (μ₀ : ProbDist M₀) : ℕ → ℝ :=
  fun j => shannonEntropy μ₀ + (min j N : ℕ) * Real.log 2

theorem tick_entropy_eq (N : ℕ) (μ₀ : ProbDist M₀) (j : ℕ) :
    shannonEntropy (arrLaw N μ₀ fairTick j) = ownCap N μ₀ j := by
  rw [arrival_record_entropy, fairTick_entropy]; rfl

/-- **The first-blank record of a pencil's ticks**: `N` cells, fair-tick arrivals, capacity its
own (`ownCap`). Its update is `HorizonClock.arrivalCut N`'s. -/
def tickRecord (N : ℕ) (μ₀ : ProbDist M₀) (bath : ThermalBath) :
    HorizonRecord bath (M₀ × (Fin N → Option Bool)) Bool :=
  arrivalRecord N μ₀ fairTick bath false (ownCap N μ₀) fun j => (tick_entropy_eq N μ₀ j).le

variable (N : ℕ) (μ₀ : ProbDist M₀) (bath : ThermalBath)

/-- **THEOREM**. Over its first `J` steps the tick record absorbs `J ln 2`. -/
theorem tick_condInfo (J : ℕ) : (tickRecord N μ₀ bath).condInfo 0 J = J * Real.log 2 := by
  unfold tickRecord; rw [arrival_condInfo, fairTick_entropy, Nat.sub_zero]

/-- **THEOREM**. It merges `(J − min(J, N)) ln 2`: one bit per dropped arrival. -/
theorem tick_mergedInfo (J : ℕ) :
    (tickRecord N μ₀ bath).mergedInfo 0 J = (J - min J N : ℕ) * Real.log 2 := by
  unfold tickRecord; rw [arrival_mergedInfo, fairTick_entropy]

/-- **THEOREM**. It exports exactly `k_B T ln 2` per dropped arrival and nothing else. -/
theorem tick_heat (J : ℕ) :
    (tickRecord N μ₀ bath).heat 0 J = bath.kT * ((J - min J N : ℕ) * Real.log 2) := by
  rw [← tick_mergedInfo N μ₀ bath J]; unfold tickRecord
  exact arrival_heat_eq N μ₀ fairTick bath false (ownCap N μ₀) _ 0 J

/-- **THEOREM**. With room (`J ≤ N`) it merges nothing and exports no heat. -/
theorem tick_mergeFree {J : ℕ} (hJ : J ≤ N) :
    (tickRecord N μ₀ bath).MergeFree 0 J ∧ (tickRecord N μ₀ bath).heat 0 J = 0 := by
  refine ⟨by unfold tickRecord; exact arrival_mergeFree _ _ _ _ _ _ _ hJ, ?_⟩
  rw [tick_heat, min_eq_left hJ, Nat.sub_self]; simp

/-- **THEOREM** (saturated against its own capacity). At every step the tick record holds exactly
its own capacity: the prior part plus `ln 2` per filled cell. -/
theorem tick_saturated (j : ℕ) : (tickRecord N μ₀ bath).Saturated j := by
  unfold HorizonRecord.Saturated
  change shannonEntropy (fstDist ((arrLaw N μ₀ fairTick j).prod fairTick)) = ownCap N μ₀ j
  rw [fstDist_prod, tick_entropy_eq]

/-- **THEOREM** (the own capacity is the logarithm of a whole number). With the prior part uniform
on `M₀`, the own capacity at step `j` is `ln (|M₀| · 2^{min(j, N)})`. -/
theorem ownCap_eq_log [Nonempty M₀] (j : ℕ) :
    ownCap N (uniformHist M₀) j = Real.log ((Fintype.card M₀ * 2 ^ (min j N) : ℕ) : ℝ) := by
  unfold ownCap
  rw [uniformHist_entropy]
  have hc : (0 : ℝ) < Fintype.card M₀ := by exact_mod_cast Fintype.card_pos
  push_cast
  rw [Real.log_mul hc.ne' (by positivity), Real.log_pow, Nat.cast_min]

/-- **THEOREM** (the blank is a third symbol). A cell takes three values, two arrivals and blank,
so the cell part has `3^N` states. Against the capacity `H(μ₀) + ln 3^N` the tick record falls short
at every step by at least `N ln (3/2)`: it is never saturated there once it has a cell. -/
theorem tick_blank_gap (j : ℕ) :
    shannonEntropy ((tickRecord N μ₀ bath).record j) + N * (Real.log 3 - Real.log 2) ≤
      shannonEntropy μ₀ + Real.log (Fintype.card (Fin N → Option Bool) : ℝ) := by
  change shannonEntropy (fstDist ((arrLaw N μ₀ fairTick j).prod fairTick)) + _ ≤ _
  rw [fstDist_prod, tick_entropy_eq]
  unfold ownCap
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_bool, Fintype.card_fin]
  push_cast
  rw [Real.log_pow]
  have hm : min (j : ℝ) N ≤ N := min_le_right _ _
  have hl := Real.log_pos one_lt_two
  have := mul_le_mul_of_nonneg_right hm hl.le
  linarith

/-- **THEOREM** (cells filled). Every record of positive weight after `J` steps has `min(J, N)`
cells filled. -/
theorem tick_filled (J : ℕ) {x : M₀ × (Fin N → Option Bool)}
    (hx : 0 < ((tickRecord N μ₀ bath).record J).prob x) :
    HorizonClock.filled N x.2 = min J N := by
  unfold tickRecord at hx; exact arrival_filled _ _ _ _ _ _ _ J hx

/-- **THEOREM** (the record is the core cut's memory). Every record of positive weight after `J`
steps holds, in its cells, the memory of `HorizonClock.arrivalCut N` after `J` steps from blank
for some stream of arrivals; that cut's own count is zero at every label. -/
theorem tick_core (J : ℕ) {x : M₀ × (Fin N → Option Bool)}
    (hx : 0 < ((tickRecord N μ₀ bath).record J).prob x) :
    (∃ w : ℤ → Bool, x.2 = recordAtF (HorizonClock.arrivalF Bool) (HorizonClock.arrivalCut N)
      (HorizonClock.blank N) J w) ∧
      ∀ t, (cutCount (HorizonClock.arrivalF Bool) (HorizonClock.arrivalCut N)
        (HorizonClock.blank N)).count t = 0 := by
  unfold tickRecord at hx
  exact ⟨arrival_support_core _ _ _ _ _ _ _ J hx, HorizonClock.arrival_count_zero⟩

/-- **THEOREM** (least heat). Over its first `J ≤ N` steps the tick record exports no heat, so no
record pays less: every horizon record exports at least zero over every stretch. -/
theorem tick_least {J : ℕ} (hJ : J ≤ N) {R β : Type*} [Fintype R] [DecidableEq R] [Fintype β]
    [DecidableEq β] {bath' : ThermalBath} (Hr : HorizonRecord bath' R β) (p q : ℕ) :
    (tickRecord N μ₀ bath).heat 0 J ≤ Hr.heat p q := by
  rw [(tick_mergeFree N μ₀ bath hJ).2]
  exact le_trans (mul_nonneg bath'.kT_pos.le (Hr.mergedInfo_nonneg p q)) (Hr.heat_ge_merged p q)

/-! ### `labels_are_lost` for the tick record -/

/-- **THEOREM** (`labels_are_lost` on one pencil, exactly). The tick record run for `J` arrivals
absorbs `ln 2 ×` the pencil's lost bits exactly when the pencil loses `J` whole ticks. -/
theorem arrival_labels_are_lost_iff (L : LostRegistrars H ι) (k : Fin d → ℝ) (J : ℕ) :
    (tickRecord N μ₀ bath).condInfo 0 J = Real.log 2 * L.bits k ↔ L.bits k = J := by
  rw [tick_condInfo]
  have hl := (Real.log_pos one_lt_two).ne'
  constructor
  · intro h; apply mul_left_cancel₀ hl; linarith
  · intro h; rw [h]; ring

/-- **THEOREM** (the nearest true statement for a real count). Run for the pencil's arrivals, the
tick record absorbs `ln 2 ×` the pencil's lost bits to within less than one bit. -/
theorem arrival_labels_within_one_bit (L : LostRegistrars H ι) (k : Fin d → ℝ) :
    |(tickRecord N μ₀ bath).condInfo 0 (L.arrivals k) - Real.log 2 * L.bits k| < Real.log 2 := by
  rw [tick_condInfo]
  have h := L.arrivals_sub_lt k
  have hl := Real.log_pos one_lt_two
  rw [show (L.arrivals k : ℝ) * Real.log 2 - Real.log 2 * L.bits k =
      Real.log 2 * -(L.bits k - L.arrivals k) by ring, abs_mul, abs_neg, abs_of_pos hl]
  exact mul_lt_of_lt_one_right hl h

/-! ### Quadratic along null rays -/

/-- **THEOREM**. A function that is quadratic along every null ray and bounded along every null
ray vanishes on the null cone. -/
theorem quadratic_bounded_vanish (f : (Fin d → ℝ) → ℝ)
    (hf : ∀ k, IsNull k → ∀ t : ℝ, t ≠ 0 → f (t • k) = t ^ 2 * f k)
    (hB : ∀ k, IsNull k → ∃ B : ℝ, ∀ t : ℝ, t ≠ 0 → |f (t • k)| ≤ B) :
    ∀ k, IsNull k → f k = 0 := by
  intro k hk
  obtain ⟨B, hB⟩ := hB k hk
  by_contra h
  have hpos : 0 < |f k| := abs_pos.2 h
  set t : ℝ := (|B| + 1) / |f k| + 1 with ht_def
  have hq : 0 ≤ (|B| + 1) / |f k| := by positivity
  have ht1 : 1 ≤ t := by linarith
  have ht0 : t ≠ 0 := by linarith
  have hb := hB t ht0
  rw [hf k hk t ht0, abs_mul, abs_of_nonneg (sq_nonneg t)] at hb
  have h2 : |B| + 1 ≤ t * |f k| := by
    have : (|B| + 1) / |f k| * |f k| = |B| + 1 := div_mul_cancel₀ _ hpos.ne'
    nlinarith
  have htt : t ≤ t ^ 2 := by nlinarith
  have h3 : t * |f k| ≤ t ^ 2 * |f k| := mul_le_mul_of_nonneg_right htt hpos.le
  linarith [le_abs_self B]

/-- **THEOREM**. A function that is quadratic along every null ray and takes whole values on the
null cone vanishes there. -/
theorem quadratic_int_vanish (H : HorizonGeometry d) (f : (Fin d → ℝ) → ℝ)
    (hf : ∀ k, IsNull k → ∀ t : ℝ, t ≠ 0 → f (t • k) = t ^ 2 * f k)
    (hint : ∀ k, IsNull k → ∃ n : ℤ, f k = n) : ∀ k, IsNull k → f k = 0 := by
  intro k hk
  by_contra h
  have hpos : 0 < |f k| := abs_pos.2 h
  have hs : 0 < 1 / (2 * |f k|) := by positivity
  set t : ℝ := Real.sqrt (1 / (2 * |f k|))
  have ht0 : t ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  have ht2 : t ^ 2 = 1 / (2 * |f k|) := Real.sq_sqrt hs.le
  obtain ⟨n, hn⟩ := hint (t • k) (deltaA_smul H hk ht0).1
  rw [hf k hk t ht0, ht2] at hn
  have hsign : f k / |f k| = 1 ∨ f k / |f k| = -1 := by
    rcases lt_or_gt_of_ne h with hneg | hp
    · right; rw [abs_of_neg hneg, div_neg, div_self hneg.ne]
    · left; rw [abs_of_pos hp, div_self hp.ne']
  have h2n : (2 * n : ℝ) = f k / |f k| := by
    rw [← hn]; field_simp
  rcases hsign with h1 | h1
  · have : (2 * n : ℤ) = 1 := by exact_mod_cast h2n.trans h1
    omega
  · have : (2 * n : ℤ) = -1 := by exact_mod_cast h2n.trans h1
    omega

/-- **THEOREM**. The cross-section's gain is quadratic along null rays. -/
theorem CrossSection.gained_smul (C : CrossSection H) {k : Fin d → ℝ} (hk : IsNull k) {t : ℝ}
    (ht : t ≠ 0) : C.gained (t • k) = t ^ 2 * C.gained k := by
  obtain ⟨htk, hδ⟩ := deltaA_smul H hk ht
  rw [C.gained_eq htk, C.gained_eq hk, hδ]; ring

/-! ### Cells are registrars -/

/-- **NAMED HYPOTHESIS** (cells are registrars). On every null generator the registrars the
cross-section gains, `C.gained k = σ δA(k)`, are the `cells k` cells the pencil's record fills, to
within less than one registrar. Physically: the cross-section gains a registrar exactly when a
blank cell of the horizon's record is filled, and `σ δA` is that whole count to within one. -/
def CellsAreRegistrars (C : CrossSection H) (cells : (Fin d → ℝ) → ℕ) : Prop :=
  ∀ k, IsNull k → |C.gained k - cells k| < 1

/-- **NAMED HYPOTHESIS** (cells are registrars, exactly): the gain is the whole number of filled
cells on every null generator. Excluded on the cone where the area changes (`cellsExact_vanish`). -/
def CellsAreRegistrarsExact (C : CrossSection H) (cells : (Fin d → ℝ) → ℕ) : Prop :=
  ∀ k, IsNull k → C.gained k = cells k

/-- **THEOREM** (obstruction: exact whole cells on the cone). If the cross-section gains a whole
number of registrars on every null generator, its area change is zero on every null generator. -/
theorem cellsExact_vanish (C : CrossSection H) {cells : (Fin d → ℝ) → ℕ}
    (hc : CellsAreRegistrarsExact C cells) : ∀ k, IsNull k → H.deltaA k = 0 ∧ C.gained k = 0 := by
  have h0 := quadratic_int_vanish H C.gained (fun k hk t ht => C.gained_smul hk ht)
    (fun k hk => ⟨cells k, by rw [hc k hk]; simp⟩)
  intro k hk
  have h := h0 k hk
  rw [C.gained_eq hk] at h
  exact ⟨(mul_eq_zero.1 h).resolve_left C.σ_pos.ne', h0 k hk⟩

/-- **THEOREM** (obstruction: exact `labels_are_lost` for tick records on the cone). With reversible
emitters and the flux identification, if on every null pencil the tick record absorbs exactly
`ln 2 ×` the lost bits (so the bits are whole, `arrival_labels_are_lost_iff`), no null pencil loses
a bit. -/
theorem tick_labels_vanish (L : LostRegistrars H ι) (hR : L.Reversible) (Nc J : (Fin d → ℝ) → ℕ)
    (hlab : ∀ k, IsNull k → (tickRecord (Nc k) μ₀ bath).condInfo 0 (J k) = Real.log 2 * L.bits k) :
    ∀ k, IsNull k → L.bits k = 0 :=
  quadratic_int_vanish H L.bits (fun k hk t ht => L.bits_smul hR hk ht)
    (fun k hk => by
      have h := (arrival_labels_are_lost_iff (Nc k) μ₀ bath L k (J k)).1 (hlab k hk)
      exact ⟨J k, by rw [h]; simp⟩)

/-- **THEOREM** (the count balance, generic). Let `b` and `g` be quadratic along null rays and
within less than one of whole counts `J` and `c` on the null cone. Then `b = g` on the null cone
exactly when the mismatch `J − c` is bounded along every null ray. -/
theorem count_balance_iff (H : HorizonGeometry d) (b g : (Fin d → ℝ) → ℝ) (J c : (Fin d → ℝ) → ℕ)
    (hb : ∀ k, IsNull k → ∀ t : ℝ, t ≠ 0 → b (t • k) = t ^ 2 * b k)
    (hg : ∀ k, IsNull k → ∀ t : ℝ, t ≠ 0 → g (t • k) = t ^ 2 * g k)
    (hJ : ∀ k, IsNull k → |b k - J k| < 1) (hc : ∀ k, IsNull k → |g k - c k| < 1) :
    (∀ k, IsNull k → b k = g k) ↔
      ∀ k, IsNull k → ∃ B : ℝ, ∀ t : ℝ, t ≠ 0 → |(J (t • k) : ℝ) - c (t • k)| ≤ B := by
  have near : ∀ k, IsNull k → |(b k - g k) - ((J k : ℝ) - c k)| < 2 := by
    intro k hk
    have h1 := hJ k hk
    have h2 := hc k hk
    rw [abs_lt] at h1 h2 ⊢; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  constructor
  · intro hB k hk
    refine ⟨2, fun t ht => ?_⟩
    have htk := (deltaA_smul H hk ht).1
    have h := near _ htk
    rw [hB _ htk, sub_self, zero_sub, abs_neg] at h
    exact h.le
  · intro hm k hk
    have h0 := quadratic_bounded_vanish (fun k => b k - g k)
      (fun k hk t ht => by
        show b (t • k) - g (t • k) = t ^ 2 * (b k - g k)
        rw [hb k hk t ht, hg k hk t ht]; ring)
      (fun k hk => by
        obtain ⟨B, hB⟩ := hm k hk
        refine ⟨B + 2, fun t ht => ?_⟩
        have h := near _ (deltaA_smul H hk ht).1
        have h' := hB t ht
        have h'' := abs_sub_abs_le_abs_sub (b (t • k) - g (t • k)) ((J (t • k) : ℝ) - c (t • k))
        show |b (t • k) - g (t • k)| ≤ B + 2
        linarith) k hk
    exact sub_eq_zero.1 h0

/-- **THEOREM** (the balance from cells and arrivals). With reversible emitters, the flux
identification and `CellsAreRegistrars C c`: the balance holds exactly when, along every null ray,
the arrivals and the counted cells differ by a bounded number. -/
theorem balance_iff_bounded_mismatch (L : LostRegistrars H ι) (hR : L.Reversible)
    (C : CrossSection H) (c : (Fin d → ℝ) → ℕ) (hc : CellsAreRegistrars C c) :
    RegistrationBalance L C ↔
      ∀ k, IsNull k → ∃ B : ℝ, ∀ t : ℝ, t ≠ 0 → |(L.arrivals (t • k) : ℝ) - c (t • k)| ≤ B :=
  count_balance_iff H L.bits C.gained L.arrivals c (fun _k hk _t ht => L.bits_smul hR hk ht)
    (fun _k hk _t ht => C.gained_smul hk ht) (fun k _ => L.arrivals_sub_lt k) hc

/-- **THEOREM** (ℓ = 1 from cells = registrars). With reversible emitters and the flux
identification, if the cross-section gains, to within one registrar, one registrar per arrival
(`CellsAreRegistrars C L.arrivals`), the balance holds exactly on every null generator. -/
theorem balance_of_cells (L : LostRegistrars H ι) (hR : L.Reversible) (C : CrossSection H)
    (hc : CellsAreRegistrars C L.arrivals) : RegistrationBalance L C :=
  (balance_iff_bounded_mismatch L hR C L.arrivals hc).2 fun _ _ => ⟨0, fun _ _ => by simp⟩

/-- **THEOREM** (ℓ = 1). Under the hypotheses of `balance_of_cells`, on every null pencil whose
cross-section gains `W > 0` registrars while `W ℓ` bits are lost, `ℓ = 1`. -/
theorem ell_eq_one_of_cells (L : LostRegistrars H ι) (hR : L.Reversible) (C : CrossSection H)
    (hc : CellsAreRegistrars C L.arrivals) {k : Fin d → ℝ} (hk : IsNull k) {W ℓ : ℝ}
    (hW : 0 < W) (hg : C.gained k = W) (hb : L.bits k = W * ℓ) : ℓ = 1 :=
  (HorizonCut.balance_iff_one_tick hW hg hb).1 (balance_of_cells L hR C hc k hk)

/-- **THEOREM** (where the balance fails, the mismatch grows as `t²`). Under
`CellsAreRegistrars C c`, on a null `k` the mismatch on `t k` exceeds `t² |bits − gained|(k) − 2`. -/
theorem mismatch_grows (L : LostRegistrars H ι) (hR : L.Reversible) (C : CrossSection H)
    (c : (Fin d → ℝ) → ℕ) (hc : CellsAreRegistrars C c) {k : Fin d → ℝ} (hk : IsNull k) {t : ℝ}
    (ht : t ≠ 0) :
    t ^ 2 * |L.bits k - C.gained k| - 2 < |(L.arrivals (t • k) : ℝ) - c (t • k)| := by
  have htk := (deltaA_smul H hk ht).1
  have h1 := L.arrivals_sub_lt (t • k)
  have h2 := hc _ htk
  have hd : L.bits (t • k) - C.gained (t • k) = t ^ 2 * (L.bits k - C.gained k) := by
    rw [L.bits_smul hR hk ht, C.gained_smul hk ht]; ring
  have habs : |L.bits (t • k) - C.gained (t • k)| = t ^ 2 * |L.bits k - C.gained k| := by
    rw [hd, abs_mul, abs_of_nonneg (sq_nonneg t)]
  have h3 := abs_sub_abs_le_abs_sub (L.bits (t • k) - C.gained (t • k))
    ((L.arrivals (t • k) : ℝ) - c (t • k))
  have h4 : |(L.bits (t • k) - C.gained (t • k)) - ((L.arrivals (t • k) : ℝ) - c (t • k))| < 2 := by
    rw [abs_lt] at h1 h2 ⊢; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  linarith

/-! ### What fails without the identification: drops and spare cells -/

/-- **THEOREM** (a full record drops arrivals). Let the pencil's record have `N k` cells, so it
fills `min(J, N)` (`tick_filled`), and let the cross-section gain those filled cells
(`CellsAreRegistrars C (min J N)`). The balance holds exactly when the number of dropped arrivals
`J − min(J, N)` is bounded along every null ray. -/
theorem balance_iff_drops_bounded (L : LostRegistrars H ι) (hR : L.Reversible) (C : CrossSection H)
    (Nc : (Fin d → ℝ) → ℕ) (hc : CellsAreRegistrars C fun k => min (L.arrivals k) (Nc k)) :
    RegistrationBalance L C ↔ ∀ k, IsNull k → ∃ B : ℝ, ∀ t : ℝ, t ≠ 0 →
      ((L.arrivals (t • k) - min (L.arrivals (t • k)) (Nc (t • k)) : ℕ) : ℝ) ≤ B := by
  rw [balance_iff_bounded_mismatch L hR C _ hc]
  have key : ∀ k', |(L.arrivals k' : ℝ) - ((min (L.arrivals k') (Nc k') : ℕ) : ℝ)| =
      ((L.arrivals k' - min (L.arrivals k') (Nc k') : ℕ) : ℝ) := by
    intro k'
    rw [Nat.cast_sub (min_le_left _ _), abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast min_le_left _ _))]
  simp only [key]

/-- **THEOREM** (dropping is paid). Under the hypotheses of `balance_iff_drops_bounded`, with every
pencil's record the tick record at one bath: the balance holds exactly when the heat the records
export is bounded along every null ray. Where it fails, the drops (and with them the heat,
`k_B T ln 2` per drop) exceed `t² |bits − gained| − 2` on `t k` (`mismatch_grows`). -/
theorem balance_iff_heat_bounded (L : LostRegistrars H ι) (hR : L.Reversible) (C : CrossSection H)
    (Nc : (Fin d → ℝ) → ℕ) (hc : CellsAreRegistrars C fun k => min (L.arrivals k) (Nc k)) :
    RegistrationBalance L C ↔ ∀ k, IsNull k → ∃ B : ℝ, ∀ t : ℝ, t ≠ 0 →
      (tickRecord (Nc (t • k)) μ₀ bath).heat 0 (L.arrivals (t • k)) ≤ B := by
  rw [balance_iff_drops_bounded L hR C Nc hc]
  have hK : 0 < bath.kT * Real.log 2 := mul_pos bath.kT_pos (Real.log_pos one_lt_two)
  have hh : ∀ k', (tickRecord (Nc k') μ₀ bath).heat 0 (L.arrivals k') =
      bath.kT * Real.log 2 * ((L.arrivals k' - min (L.arrivals k') (Nc k') : ℕ) : ℝ) := by
    intro k'; rw [tick_heat]; ring
  simp only [hh]
  constructor
  · intro h k hk
    obtain ⟨B, hB⟩ := h k hk
    exact ⟨bath.kT * Real.log 2 * B, fun t ht => mul_le_mul_of_nonneg_left (hB t ht) hK.le⟩
  · intro h k hk
    obtain ⟨B, hB⟩ := h k hk
    refine ⟨B / (bath.kT * Real.log 2), fun t ht => ?_⟩
    rw [le_div_iff₀ hK]
    linarith [hB t ht]

/-- **THEOREM** (spare cells counted as registrars). Let the pencil's record have `N k ≥ J` cells and
let the cross-section gain all of them, filled or blank (`CellsAreRegistrars C N`). The balance
holds exactly when the number of spare blank cells `N − J` is bounded along every null ray. -/
theorem balance_iff_spare_bounded (L : LostRegistrars H ι) (hR : L.Reversible) (C : CrossSection H)
    (Nc : (Fin d → ℝ) → ℕ) (hroom : ∀ k, L.arrivals k ≤ Nc k) (hc : CellsAreRegistrars C Nc) :
    RegistrationBalance L C ↔ ∀ k, IsNull k → ∃ B : ℝ, ∀ t : ℝ, t ≠ 0 →
      ((Nc (t • k) - L.arrivals (t • k) : ℕ) : ℝ) ≤ B := by
  rw [balance_iff_bounded_mismatch L hR C _ hc]
  have key : ∀ k', |(L.arrivals k' : ℝ) - (Nc k' : ℝ)| = ((Nc k' - L.arrivals k' : ℕ) : ℝ) := by
    intro k'
    rw [Nat.cast_sub (hroom k'), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hroom k'))]
  simp only [key]

/-- **THEOREM** (one pencil, cells = registrars exactly). On a null pencil whose lost count is the
whole number `J` of its arrivals, with a record of `N ≥ J` cells whose filled cells the
cross-section gains exactly: the record absorbs exactly `ln 2 ×` the lost bits
(`labels_are_lost`), merges nothing, exports no heat, and the balance holds with `ℓ = 1`. -/
theorem one_pencil_balance (L : LostRegistrars H ι) (C : CrossSection H) {k : Fin d → ℝ}
    (hwhole : L.bits k = L.arrivals k) (hroom : L.arrivals k ≤ N)
    (hcells : C.gained k = (min (L.arrivals k) N : ℕ)) :
    (tickRecord N μ₀ bath).condInfo 0 (L.arrivals k) = Real.log 2 * L.bits k ∧
      (tickRecord N μ₀ bath).MergeFree 0 (L.arrivals k) ∧
      (tickRecord N μ₀ bath).heat 0 (L.arrivals k) = 0 ∧
      L.bits k = C.gained k ∧
      ∀ W ℓ : ℝ, 0 < W → C.gained k = W → L.bits k = W * ℓ → ℓ = 1 := by
  have hb : L.bits k = C.gained k := by rw [hcells, min_eq_left hroom, hwhole]
  exact ⟨(arrival_labels_are_lost_iff N μ₀ bath L k _).2 hwhole,
    (tick_mergeFree N μ₀ bath hroom).1, (tick_mergeFree N μ₀ bath hroom).2, hb,
    fun W ℓ hW hg hbW => (HorizonCut.balance_iff_one_tick hW hg hbW).1 hb⟩

/-- **THEOREM** (one pencil, spare cells counted as gained: `ℓ < 1`). A pencil losing the whole
number `J` of its arrivals, a record of `N > J` cells, and a cross-section gaining all `N` cells,
filled or not, with the record full against the cross-section at the start: the balance fails,
the bits are `ℓ ×` the gain with `ℓ = J/N < 1`, the record exports no heat, and against the
cross-section's capacity `ln 2 ×` the registrars held it ends `(N − J) ln 2` short. -/
theorem spare_cells (L : LostRegistrars H ι) (C : CrossSection H) {k : Fin d → ℝ}
    (hwhole : L.bits k = L.arrivals k) (hlt : L.arrivals k < N) (hgain : C.gained k = N)
    (hstart : shannonEntropy μ₀ = Real.log 2 * C.held k (C.start k)) :
    L.bits k ≠ C.gained k ∧ L.bits k = C.gained k * ((L.arrivals k : ℝ) / N) ∧
      (L.arrivals k : ℝ) / N < 1 ∧ (tickRecord N μ₀ bath).heat 0 (L.arrivals k) = 0 ∧
      Real.log 2 * C.held k (C.stop k) -
          shannonEntropy ((tickRecord N μ₀ bath).record (L.arrivals k)) =
        ((N : ℝ) - L.arrivals k) * Real.log 2 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hlt)
  have hlt' : (L.arrivals k : ℝ) < N := by exact_mod_cast hlt
  refine ⟨?_, ?_, ?_, (tick_mergeFree N μ₀ bath hlt.le).2, ?_⟩
  · rw [hwhole, hgain]; exact hlt'.ne
  · rw [hwhole, hgain]; field_simp
  · rw [div_lt_one hN]; exact hlt'
  · have hs := tick_saturated N μ₀ bath (L.arrivals k)
    unfold HorizonRecord.Saturated at hs
    rw [hs]
    change Real.log 2 * C.held k (C.stop k) - ownCap N μ₀ (L.arrivals k) = _
    unfold ownCap
    rw [min_eq_left hlt.le, hstart]
    have : C.held k (C.stop k) - C.held k (C.start k) = N := hgain
    linear_combination Real.log 2 * this

/-- **THEOREM** (one pencil, a full record drops arrivals: `ℓ > 1`). A pencil losing the whole
number `J` of its arrivals, a record of `N < J` cells, all filled, gained by the cross-section:
the balance fails; the record merges `(J − N) ln 2`, one bit per dropped arrival; with reversible
emitters, the flux identification and the record's bath at `T_U`, its heat is exactly the
fraction `(J − N)/J` of the flux, `heat · J = (J − N) δQ`; it is full against its own capacity
at the end. -/
theorem dropped_arrivals (L : LostRegistrars H ι) (hR : L.Reversible) (C : CrossSection H)
    {k : Fin d → ℝ} (hk : IsNull k) (hwhole : L.bits k = L.arrivals k) (hlt : N < L.arrivals k)
    (hgain : C.gained k = N) (hT : bath.kT = H.TU) :
    L.bits k ≠ C.gained k ∧
      (tickRecord N μ₀ bath).mergedInfo 0 (L.arrivals k) = ((L.arrivals k : ℝ) - N) * Real.log 2 ∧
      0 < (tickRecord N μ₀ bath).mergedInfo 0 (L.arrivals k) ∧
      (tickRecord N μ₀ bath).heat 0 (L.arrivals k) * L.arrivals k =
        ((L.arrivals k : ℝ) - N) * H.deltaQ k ∧
      (tickRecord N μ₀ bath).Saturated (L.arrivals k) := by
  have hlt' : (N : ℝ) < L.arrivals k := by exact_mod_cast hlt
  have hm : (tickRecord N μ₀ bath).mergedInfo 0 (L.arrivals k) =
      ((L.arrivals k : ℝ) - N) * Real.log 2 := by
    rw [tick_mergedInfo, min_eq_right hlt.le, Nat.cast_sub hlt.le]
  have hl := Real.log_pos one_lt_two
  refine ⟨?_, hm, ?_, ?_, tick_saturated N μ₀ bath _⟩
  · rw [hwhole, hgain]; exact hlt'.ne'
  · rw [hm]; exact mul_pos (by linarith) hl
  · rw [tick_heat, min_eq_right hlt.le, Nat.cast_sub hlt.le, hT, L.heat_law hR k hk, hwhole]
    ring

/-! ### Capacity and saturation against the cross-section -/

/-- **THEOREM** (the deficit against the cross-section's capacity). With the record full at the
start against the cross-section (`H(μ₀) = ln 2 × registrars held`), after `J` arrivals it is short
of `ln 2 ×` the registrars held at the end by `ln 2 (gained − min(J, N))`. -/
theorem tick_real_deficit (C : CrossSection H) (k : Fin d → ℝ) (J : ℕ)
    (hstart : shannonEntropy μ₀ = Real.log 2 * C.held k (C.start k)) :
    Real.log 2 * C.held k (C.stop k) - shannonEntropy ((tickRecord N μ₀ bath).record J) =
      Real.log 2 * (C.gained k - (min J N : ℕ)) := by
  have hs := tick_saturated N μ₀ bath J
  unfold HorizonRecord.Saturated at hs
  rw [hs]
  change Real.log 2 * C.held k (C.stop k) - ownCap N μ₀ J = _
  unfold ownCap CrossSection.gained
  rw [hstart]; ring

/-- **THEOREM** (saturation against the cross-section is whole cells). Under the hypothesis of
`tick_real_deficit`, the record is full against the cross-section's capacity at the end exactly when
the cross-section gains exactly its filled cells. -/
theorem tick_real_saturated_iff (C : CrossSection H) (k : Fin d → ℝ) (J : ℕ)
    (hstart : shannonEntropy μ₀ = Real.log 2 * C.held k (C.start k)) :
    shannonEntropy ((tickRecord N μ₀ bath).record J) = Real.log 2 * C.held k (C.stop k) ↔
      C.gained k = (min J N : ℕ) := by
  have h := tick_real_deficit N μ₀ bath C k J hstart
  have hl := (Real.log_pos one_lt_two).ne'
  constructor
  · intro he
    rw [he, sub_self] at h
    have := (mul_eq_zero.1 h.symm).resolve_left hl
    linarith
  · intro he
    rw [he, sub_self, mul_zero] at h
    linarith

/-- **THEOREM** (obstruction: saturation against the cross-section on the cone). If on every null
pencil the tick record (full against the cross-section at the start) is full against it at the
end, the area change is zero on every null generator. This is `deltaA_eq_zero_of_finite` for the
first-blank record: its own capacity is `ln` of a state count (`ownCap_eq_log`). -/
theorem tick_real_saturation_vanish (C : CrossSection H) (Nc J : (Fin d → ℝ) → ℕ)
    (hstart : ∀ k, IsNull k → shannonEntropy μ₀ = Real.log 2 * C.held k (C.start k))
    (hsat : ∀ k, IsNull k → shannonEntropy ((tickRecord (Nc k) μ₀ bath).record (J k)) =
      Real.log 2 * C.held k (C.stop k)) :
    ∀ k, IsNull k → H.deltaA k = 0 :=
  fun k hk => (cellsExact_vanish C (cells := fun k => min (J k) (Nc k)) fun k hk =>
    (tick_real_saturated_iff (Nc k) μ₀ bath C k (J k) (hstart k hk)).1 (hsat k hk)) k hk |>.1

/-- **THEOREM** (the nearest statement: saturated to within one bit). If the cross-section gains its
filled cells to within one registrar, from above (`min(J, N) ≤ gained < min(J, N) + 1`), the
record full against it at the start ends short of it by at least zero and less than one bit. -/
theorem tick_real_deficit_lt (C : CrossSection H) (k : Fin d → ℝ) (J : ℕ)
    (hstart : shannonEntropy μ₀ = Real.log 2 * C.held k (C.start k))
    (hlo : ((min J N : ℕ) : ℝ) ≤ C.gained k) (hhi : C.gained k < (min J N : ℕ) + 1) :
    0 ≤ Real.log 2 * C.held k (C.stop k) - shannonEntropy ((tickRecord N μ₀ bath).record J) ∧
      Real.log 2 * C.held k (C.stop k) - shannonEntropy ((tickRecord N μ₀ bath).record J) <
        Real.log 2 := by
  rw [tick_real_deficit N μ₀ bath C k J hstart]
  have hl := Real.log_pos one_lt_two
  constructor
  · exact mul_nonneg hl.le (by linarith)
  · nlinarith

/-- **THEOREM** (the converse: the balance gives cells = registrars). With the balance, the
cross-section gains its pencil's arrivals to within one registrar on every null generator. -/
theorem cells_of_balance (L : LostRegistrars H ι) (C : CrossSection H)
    (hB : RegistrationBalance L C) : CellsAreRegistrars C L.arrivals := fun k hk => by
  rw [← hB k hk]; exact L.arrivals_sub_lt k

/-- **THEOREM** (cells = registrars is the balance). With reversible emitters and the flux
identification, `CellsAreRegistrars C L.arrivals` holds exactly when the balance does. The named
identification carries the content of the balance; what the theorem adds is that whole cells, to
within one per pencil, already carry all of it. -/
theorem cells_iff_balance (L : LostRegistrars H ι) (hR : L.Reversible) (C : CrossSection H) :
    CellsAreRegistrars C L.arrivals ↔ RegistrationBalance L C :=
  ⟨balance_of_cells L hR C, cells_of_balance L C⟩

/-- **THEOREM** (the record fills cells). With reversible emitters and the flux identification, on
every null ray that loses bits the arrivals are eventually positive: some rescaling of the
generator has a pencil with at least one whole tick. -/
theorem arrivals_pos_along_ray (L : LostRegistrars H ι) (hR : L.Reversible) {k : Fin d → ℝ}
    (hk : IsNull k) (hb : 0 < L.bits k) : ∃ t : ℝ, t ≠ 0 ∧ 0 < L.arrivals (t • k) := by
  set t : ℝ := 2 / L.bits k + 1
  have hq : 0 < 2 / L.bits k := by positivity
  have ht1 : 1 ≤ t := by linarith
  have ht0 : t ≠ 0 := by linarith
  refine ⟨t, ht0, ?_⟩
  have h := L.arrivals_sub_lt (t • k)
  rw [L.bits_smul hR hk ht0] at h
  have h2 : 2 ≤ t * L.bits k := by
    have : 2 / L.bits k * L.bits k = 2 := div_mul_cancel₀ _ hb.ne'
    nlinarith
  have htt : t ≤ t ^ 2 := by nlinarith
  have h3 : t * L.bits k ≤ t ^ 2 * L.bits k := mul_le_mul_of_nonneg_right htt hb.le
  rw [abs_lt] at h
  have : (0 : ℝ) < L.arrivals (t • k) := by linarith [h.1, h.2]
  exact_mod_cast this

/-! ### The weighted count -/

/-- **THEOREM** (the weighted balance from cells and arrivals). As `balance_iff_bounded_mismatch`
for a weighted matter count: arrivals are the whole ticks of the weighted pencil count. -/
theorem weighted_balance_iff_bounded_mismatch (L : WeightedLostRegistrars H ι)
    (hR : L.Reversible) (C : CrossSection H) (c : (Fin d → ℝ) → ℕ) (hc : CellsAreRegistrars C c) :
    WeightedBalance L C ↔
      ∀ k, IsNull k → ∃ B : ℝ, ∀ t : ℝ, t ≠ 0 → |(L.arrivals (t • k) : ℝ) - c (t • k)| ≤ B :=
  count_balance_iff H L.bits C.gained L.arrivals c (fun _k hk _t ht => L.bits_smul hR hk ht)
    (fun _k hk _t ht => C.gained_smul hk ht) (fun k _ => L.arrivals_sub_lt k) hc

/-- **THEOREM** (the weighted balance, exactly). -/
theorem weighted_balance_of_cells (L : WeightedLostRegistrars H ι) (hR : L.Reversible)
    (C : CrossSection H) (hc : CellsAreRegistrars C L.arrivals) : WeightedBalance L C :=
  (weighted_balance_iff_bounded_mismatch L hR C L.arrivals hc).2 fun _ _ => ⟨0, fun _ _ => by simp⟩

/-! ### Einstein's equation -/

section Capstone

/-- **THEOREM** (Einstein's equation from the first-blank record). `d ≥ 3`; a region with
`SpacetimeHorizonField`; at every point reversible `LostRegistrars` (named `flux_is_lost_heat`) and
a `CrossSection` (named `density`, `area_change`) at one density `σ`; and at every point
`CellsAreRegistrars`: the cross-section gains, to within one registrar, one registrar per arrival.
Then Einstein's equation holds with coupling `2π/(ħ σ ln 2)`, `G_N = 1/(4ħσ ln 2)`. -/
theorem einstein_of_arrival_cells {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (L : ∀ x, LostRegistrars (F.horizon x) ι) (C : ∀ x, CrossSection (F.horizon x)) {σ : ℝ}
    (hσ : 0 < σ) (hCσ : ∀ x, (C x).σ = σ) (hR : ∀ x, (L x).Reversible)
    (hc : ∀ x, CellsAreRegistrars (C x) (L x).arrivals) :
    ∃ Λ : ℝ, ∀ x : M,
      F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x :=
  (balance_iff_einstein hd F L C hσ hCσ hR).1 fun x => balance_of_cells (L x) (hR x) (C x) (hc x)

/-- **THEOREM** (Einstein's equation exactly when the mismatch is bounded). Same hypotheses with
any whole count `c x` of cells gained at each point: Einstein's equation with coupling
`2π/(ħ σ ln 2)` holds exactly when at every point, along every null ray, the arrivals and the
cells gained differ by a bounded number. -/
theorem einstein_iff_bounded_mismatch {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (L : ∀ x, LostRegistrars (F.horizon x) ι) (C : ∀ x, CrossSection (F.horizon x)) {σ : ℝ}
    (hσ : 0 < σ) (hCσ : ∀ x, (C x).σ = σ) (hR : ∀ x, (L x).Reversible)
    (c : M → (Fin d → ℝ) → ℕ) (hc : ∀ x, CellsAreRegistrars (C x) (c x)) :
    (∃ Λ : ℝ, ∀ x : M,
      F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x) ↔
      ∀ x k, IsNull k → ∃ B : ℝ, ∀ t : ℝ, t ≠ 0 →
        |((L x).arrivals (t • k) : ℝ) - c x (t • k)| ≤ B :=
  (balance_iff_einstein hd F L C hσ hCσ hR).symm.trans
    (forall_congr' fun x => balance_iff_bounded_mismatch (L x) (hR x) (C x) (c x) (hc x))

/-- **THEOREM** (the weighted form). As `einstein_of_arrival_cells` with weighted matter counts. -/
theorem weighted_einstein_of_arrival_cells {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (L : ∀ x, WeightedLostRegistrars (F.horizon x) ι) (C : ∀ x, CrossSection (F.horizon x))
    {σ : ℝ} (hσ : 0 < σ) (hCσ : ∀ x, (C x).σ = σ) (hR : ∀ x, (L x).Reversible)
    (hc : ∀ x, CellsAreRegistrars (C x) (L x).arrivals) :
    ∃ Λ : ℝ, ∀ x : M,
      F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x :=
  (weighted_balance_iff_einstein hd F L C hσ hCσ hR).1 fun x =>
    weighted_balance_of_cells (L x) (hR x) (C x) (hc x)

/-- **THEOREM** (the end-to-end statement). Hypotheses: `d ≥ 3`; `SpacetimeHorizonField` on a
region; at every point reversible `LostRegistrars` (named `flux_is_lost_heat`, emitters at `T_U`)
and a `CrossSection` at one `σ` (named `density`, `area_change`); on every pencil a first-blank
record of fair ticks with room for its arrivals (`N ≥ J`); and the named `CellsAreRegistrars`, the
cross-section gaining the record's filled cells (`min(J, N)`, `tick_filled`) to within one
registrar. Conclusions: Einstein's equation with coupling `2π/(ħ σ ln 2)`; on every null pencil the
balance, `ℓ = 1`, and a record that merges nothing, exports no heat (no record pays less,
`tick_least`), is full against its own capacity, and absorbs `ln 2 ×` the lost bits to within one
bit. -/
theorem arrival_capstone {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (L : ∀ x, LostRegistrars (F.horizon x) ι) (C : ∀ x, CrossSection (F.horizon x)) {σ : ℝ}
    (hσ : 0 < σ) (hCσ : ∀ x, (C x).σ = σ) (hR : ∀ x, (L x).Reversible)
    (Nc : M → (Fin d → ℝ) → ℕ) (hroom : ∀ x k, (L x).arrivals k ≤ Nc x k)
    (hc : ∀ x, CellsAreRegistrars (C x) fun k => min ((L x).arrivals k) (Nc x k)) :
    (∃ Λ : ℝ, ∀ x : M,
      F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x) ∧
      ∀ x k, IsNull k →
        (L x).bits k = (C x).gained k ∧
        (∀ W ℓ : ℝ, 0 < W → (C x).gained k = W → (L x).bits k = W * ℓ → ℓ = 1) ∧
        (tickRecord (Nc x k) μ₀ bath).MergeFree 0 ((L x).arrivals k) ∧
        (tickRecord (Nc x k) μ₀ bath).heat 0 ((L x).arrivals k) = 0 ∧
        (tickRecord (Nc x k) μ₀ bath).Saturated ((L x).arrivals k) ∧
        |(tickRecord (Nc x k) μ₀ bath).condInfo 0 ((L x).arrivals k) -
          Real.log 2 * (L x).bits k| < Real.log 2 := by
  have hc' : ∀ x, CellsAreRegistrars (C x) (L x).arrivals := fun x k hk => by
    have h := hc x k hk
    simp only [min_eq_left (hroom x k)] at h
    exact h
  refine ⟨einstein_of_arrival_cells hd F L C hσ hCσ hR hc', fun x k hk => ?_⟩
  have hB := balance_of_cells (L x) (hR x) (C x) (hc' x) k hk
  exact ⟨hB, fun W ℓ hW hg hb => (HorizonCut.balance_iff_one_tick hW hg hb).1 hB,
    (tick_mergeFree (Nc x k) μ₀ bath (hroom x k)).1, (tick_mergeFree (Nc x k) μ₀ bath (hroom x k)).2,
    tick_saturated (Nc x k) μ₀ bath _, arrival_labels_within_one_bit (Nc x k) μ₀ bath (L x) k⟩

/-- **THEOREM** (the hypotheses hold together). The one-point witness of D⁗
(`capstone_inhabited`) satisfies every hypothesis of `einstein_of_arrival_cells` and of
`arrival_capstone` (with `N = J` cells), with positive bits on every null generator. -/
theorem arrival_inhabited {d : ℕ} (hd : 3 ≤ d) :
    ∃ (F : SpacetimeHorizonField Unit d) (L : ∀ x, LostRegistrars (F.horizon x) Unit)
      (C : ∀ x, CrossSection (F.horizon x)) (σ : ℝ),
      0 < σ ∧ (∀ x, (C x).σ = σ) ∧ (∀ x, (L x).Reversible) ∧
      (∀ x, CellsAreRegistrars (C x) (L x).arrivals) ∧
      (∀ x, CellsAreRegistrars (C x) fun k => min ((L x).arrivals k) ((L x).arrivals k)) ∧
      (∀ x k, IsNull k → 0 < (L x).bits k) := by
  obtain ⟨F, L, C, -, σ, hσ, hCσ, hR, -, -, hB, hpos, -⟩ := capstone_inhabited hd
  refine ⟨F, L, C, σ, hσ, hCσ, hR, fun x => cells_of_balance (L x) (C x) (hB x), fun x => ?_, hpos⟩
  simp only [min_self]
  exact cells_of_balance (L x) (C x) (hB x)

/-- **THEOREM** (on a continuum region with a metric). In the region of
`capstone_inhabited_metric_congruence` (`R` the frame Ricci tensor of `e^{2x⁰} η`, `δA` from the
metric's light rays, non-constant fields), `CellsAreRegistrars` holds at every point with the
pencils' arrivals, and every null generator loses a positive number of bits. -/
theorem arrival_inhabited_metric {d : ℕ} (hd : 3 ≤ d) :
    ∃ (_ : NeZero d) (F : FieldHorizonField (Unification.Geometry.Vec d) d)
      (L : ∀ x, LostRegistrars (F.horizon x) Unit) (C : ∀ x, CrossSection (F.horizon x)) (σ : ℝ),
      0 < σ ∧ (∀ x, (C x).σ = σ) ∧ (∀ x, (L x).Reversible) ∧
      (∀ x, CellsAreRegistrars (C x) (L x).arrivals) ∧ (∀ x k, IsNull k → 0 < (L x).bits k) ∧
      F.T 0 ≠ F.T (Pi.single 0 1) := by
  obtain ⟨hN, F, -, L, C, -, σ, -, -, -, -, -, hσ, hCσ, hR, -, -, hB, hpos, hT, -⟩ :=
    capstone_inhabited_metric_congruence hd
  exact ⟨hN, F, L, C, σ, hσ, hCσ, hR, fun x => cells_of_balance (L x) (C x) (hB x), hpos, hT⟩

end Capstone

end

end Unification.RegistrationCore.HorizonPencil

#print axioms Unification.RegistrationCore.pushDist_congr_support
#print axioms Unification.RegistrationCore.arrLaw_written
#print axioms Unification.RegistrationCore.arrLaw_filled
#print axioms Unification.RegistrationCore.fbAbsorb_eq_cellAbsorb
#print axioms Unification.RegistrationCore.arrival_eq_cell_ledger
#print axioms Unification.RegistrationCore.arrival_condInfo
#print axioms Unification.RegistrationCore.arrival_record_entropy
#print axioms Unification.RegistrationCore.arrival_record_entropy'
#print axioms Unification.RegistrationCore.arrival_mergedInfo
#print axioms Unification.RegistrationCore.arrival_mergeFree
#print axioms Unification.RegistrationCore.arrival_heat_eq
#print axioms Unification.RegistrationCore.arrival_filled
#print axioms Unification.RegistrationCore.arrival_support_core
#print axioms Unification.RegistrationCore.wholeTicks_cast
#print axioms Unification.RegistrationCore.wholeTicks_sub_lt
#print axioms Unification.RegistrationCore.wholeTicks_eq_iff
#print axioms Unification.RegistrationCore.wholeTicks_add
#print axioms Unification.RegistrationCore.HorizonPencil.LostRegistrars.arrivals_sub_lt
#print axioms Unification.RegistrationCore.HorizonPencil.WeightedLostRegistrars.arrivals_sub_lt
#print axioms Unification.RegistrationCore.HorizonPencil.WeightedLostRegistrars.bits_smul
#print axioms Unification.RegistrationCore.HorizonPencil.fairTick_entropy
#print axioms Unification.RegistrationCore.HorizonPencil.tick_entropy_eq
#print axioms Unification.RegistrationCore.HorizonPencil.tick_condInfo
#print axioms Unification.RegistrationCore.HorizonPencil.tick_mergedInfo
#print axioms Unification.RegistrationCore.HorizonPencil.tick_heat
#print axioms Unification.RegistrationCore.HorizonPencil.tick_mergeFree
#print axioms Unification.RegistrationCore.HorizonPencil.tick_saturated
#print axioms Unification.RegistrationCore.HorizonPencil.ownCap_eq_log
#print axioms Unification.RegistrationCore.HorizonPencil.tick_blank_gap
#print axioms Unification.RegistrationCore.HorizonPencil.tick_filled
#print axioms Unification.RegistrationCore.HorizonPencil.tick_core
#print axioms Unification.RegistrationCore.HorizonPencil.tick_least
#print axioms Unification.RegistrationCore.HorizonPencil.arrival_labels_are_lost_iff
#print axioms Unification.RegistrationCore.HorizonPencil.arrival_labels_within_one_bit
#print axioms Unification.RegistrationCore.HorizonPencil.quadratic_bounded_vanish
#print axioms Unification.RegistrationCore.HorizonPencil.quadratic_int_vanish
#print axioms Unification.RegistrationCore.HorizonPencil.CrossSection.gained_smul
#print axioms Unification.RegistrationCore.HorizonPencil.cellsExact_vanish
#print axioms Unification.RegistrationCore.HorizonPencil.tick_labels_vanish
#print axioms Unification.RegistrationCore.HorizonPencil.count_balance_iff
#print axioms Unification.RegistrationCore.HorizonPencil.balance_iff_bounded_mismatch
#print axioms Unification.RegistrationCore.HorizonPencil.balance_of_cells
#print axioms Unification.RegistrationCore.HorizonPencil.ell_eq_one_of_cells
#print axioms Unification.RegistrationCore.HorizonPencil.mismatch_grows
#print axioms Unification.RegistrationCore.HorizonPencil.balance_iff_drops_bounded
#print axioms Unification.RegistrationCore.HorizonPencil.balance_iff_heat_bounded
#print axioms Unification.RegistrationCore.HorizonPencil.balance_iff_spare_bounded
#print axioms Unification.RegistrationCore.HorizonPencil.one_pencil_balance
#print axioms Unification.RegistrationCore.HorizonPencil.spare_cells
#print axioms Unification.RegistrationCore.HorizonPencil.dropped_arrivals
#print axioms Unification.RegistrationCore.HorizonPencil.tick_real_deficit
#print axioms Unification.RegistrationCore.HorizonPencil.tick_real_saturated_iff
#print axioms Unification.RegistrationCore.HorizonPencil.tick_real_saturation_vanish
#print axioms Unification.RegistrationCore.HorizonPencil.tick_real_deficit_lt
#print axioms Unification.RegistrationCore.HorizonPencil.cells_of_balance
#print axioms Unification.RegistrationCore.HorizonPencil.cells_iff_balance
#print axioms Unification.RegistrationCore.HorizonPencil.arrivals_pos_along_ray
#print axioms Unification.RegistrationCore.HorizonPencil.weighted_balance_iff_bounded_mismatch
#print axioms Unification.RegistrationCore.HorizonPencil.weighted_balance_of_cells
#print axioms Unification.RegistrationCore.HorizonPencil.einstein_of_arrival_cells
#print axioms Unification.RegistrationCore.HorizonPencil.einstein_iff_bounded_mismatch
#print axioms Unification.RegistrationCore.HorizonPencil.weighted_einstein_of_arrival_cells
#print axioms Unification.RegistrationCore.HorizonPencil.arrival_capstone
#print axioms Unification.RegistrationCore.HorizonPencil.arrival_inhabited
#print axioms Unification.RegistrationCore.HorizonPencil.arrival_inhabited_metric
