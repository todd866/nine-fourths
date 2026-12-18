import Unification.RegistrationHeat.HorizonClock
import Unification.RegistrationHeat.Weighted

/-!
# The balance from the first-blank horizon record

(Docstring written below, after the proofs are in.)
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

/-- **THEOREM** (the ledger is the law of the core cut's record). Every record of positive weight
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

/-- **THEOREM** (the own capacity is the logarithm of a state count). With the prior part uniform
on `M₀`, the own capacity at step `j` is `ln (|M₀| · 2^{min(j, N)})`: the number of records of
positive weight. -/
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

end

end Unification.RegistrationCore.HorizonPencil
