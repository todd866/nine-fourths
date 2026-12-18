import Unification.SlowCombinations
import Unification.PrimeClockGap
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Ring

/-!
# Registration by accumulated relative phase

The free evolution is a bijection at every real time. A reader requires a
specified relative displacement between each pair of subset tones that it
keeps. For `N > 0` frequencies in `[0, F]`, a full reader requiring `r` relative
turns satisfies `r * (2 ^ N - 1) ≤ t * (N * F)` (waiting at least
`(2 ^ N - 1) / (N * F)` for one turn when `N * F > 0`). A reader keeping only
`m ≥ 2` tones pays the corresponding `m - 1` bound. Distinct log primes
guarantee an actual finite crossing. A single channel can still tick fast.
This is a condition on a reader, not a universal time law.

Frequencies are in cycles per unit parameter. Phases are unwrapped turns.
The accumulated relative displacement is not final circular distance.
-/

namespace Unification.CollectiveRegistration

open Unification.SlowCombinations
open Unification.PrimeClockGap

variable {N : ℕ}

/-- Simultaneous translation of all phases. The inverse runs for negative time. -/
noncomputable def flow (f : Fin N → ℝ) (t : ℝ) : (Fin N → ℝ) ≃ (Fin N → ℝ) where
  toFun x i := x i + t * f i
  invFun x i := x i + (-t) * f i
  left_inv x := by funext i; dsimp; ring
  right_inv x := by funext i; dsimp; ring

theorem flow_add (f x : Fin N → ℝ) (t u : ℝ) :
    flow f (t + u) x = flow f u (flow f t x) := by
  funext i
  change x i + (t + u) * f i = x i + t * f i + u * f i
  ring

/-- For nonnegative time `t`, accumulated relative displacement since the write
equals `t` times the frequency gap, independent of the initial phases. -/
theorem relative_travel (f x : Fin N → ℝ) (s u : Finset (Fin N)) {t : ℝ} (ht : 0 ≤ t) :
    |(subsetSum (flow f t x) s - subsetSum (flow f t x) u) -
      (subsetSum x s - subsetSum x u)| = t * |subsetSum f s - subsetSum f u| := by
  have h (a : Finset (Fin N)) :
      subsetSum (flow f t x) a = subsetSum x a + t * subsetSum f a := by
    change (∑ i ∈ a, (x i + t * f i)) = _
    simp only [subsetSum, Finset.sum_add_distrib, Finset.mul_sum]
  rw [h, h, ← abs_of_nonneg ht, ← abs_mul]
  congr 1
  simp only [abs_of_nonneg ht]
  ring

/-- Every pair of distinct labels has accumulated at least `r` relative turns. -/
def Ready (f : Fin N → ℝ) (t r : ℝ) : Prop :=
  ∀ s u : Finset (Fin N), s ≠ u → r ≤ t * |subsetSum f s - subsetSum f u|

/-- Any selected family of `m ≥ 2` readable labels, even one chosen after seeing `f`,
satisfies `r * (m - 1) ≤ t * (N * F)` when `t ≥ 0` and all frequencies lie in `[0, F]`. -/
theorem resolution_budget {m : ℕ} (hm : 2 ≤ m) {F t r : ℝ} (ht : 0 ≤ t)
    (f : Fin N → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ F)
    (labels : Fin m → Finset (Fin N))
    (readable : ∀ i j, i ≠ j →
      r ≤ t * |subsetSum f (labels i) - subsetSum f (labels j)|) :
    r * ((m : ℝ) - 1) ≤ t * (N * F) := by
  let x : Fin m → ℝ := fun i => subsetSum f (labels i)
  let B : ℝ := (N : ℝ) * F
  have hx : ∀ i, 0 ≤ x i ∧ x i ≤ B := fun i => subsetSum_bounds f hf (labels i)
  have hpos : 0 < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
  have hclose : ∃ i j, i ≠ j ∧ |x i - x j| ≤ B / ((m - 1 : ℕ) : ℝ) := by
    let σ := Tuple.sort x
    let y (i : ℕ) : ℝ := if h : i < m then x (σ ⟨i, h⟩) else 0
    let d := B / ((m - 1 : ℕ) : ℝ)
    have htotal : (∑ i ∈ Finset.range (m - 1), (y (i + 1) - y i)) ≤ B := by
      rw [Finset.sum_range_sub]
      have hlast : m - 1 < m := by omega
      have hzero : 0 < m := by omega
      simp only [y, dite_eq_left hlast, dite_eq_left hzero]
      exact (sub_le_self _ (hx _).1).trans (hx _).2
    have hgap : ∃ i ∈ Finset.range (m - 1), y (i + 1) - y i ≤ d := by
      by_contra! h
      have hlt : (∑ _i ∈ Finset.range (m - 1), d) <
          ∑ i ∈ Finset.range (m - 1), (y (i + 1) - y i) :=
        Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩ h
      have hconst : (∑ _i ∈ Finset.range (m - 1), d) = B := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, d]
        exact mul_div_cancel₀ B hpos.ne'
      rw [hconst] at hlt
      exact (not_lt_of_ge htotal) hlt
    obtain ⟨i, hi, hgap⟩ := hgap
    have hi' := Finset.mem_range.mp hi
    have h₀ : i < m := by omega
    have h₁ : i + 1 < m := by omega
    simp only [y, dite_eq_left h₀, dite_eq_left h₁] at hgap
    have hle : x (σ ⟨i, h₀⟩) ≤ x (σ ⟨i + 1, h₁⟩) :=
      Tuple.monotone_sort x (show (⟨i, h₀⟩ : Fin m) ≤ ⟨i + 1, h₁⟩ from Nat.le_succ i)
    refine ⟨σ ⟨i + 1, h₁⟩, σ ⟨i, h₀⟩, ?_, ?_⟩
    · intro he
      have h := congrArg Fin.val (σ.injective he)
      change i + 1 = i at h
      omega
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hgap
  obtain ⟨i, j, ne, h⟩ := hclose
  have bound := (readable i j ne).trans (mul_le_mul_of_nonneg_left h ht)
  rw [← mul_div_assoc, le_div_iff₀ hpos, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at bound
  exact bound

/-- In particular, for `N > 0`, a full write requiring `r` relative turns cannot occur earlier.
The product form remains valid if there is an exact resonance or `N * F = 0`. -/
theorem full_delay (hN : 0 < N) {F t r : ℝ} (ht : 0 ≤ t)
    (f : Fin N → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ F) (ready : Ready f t r) :
    r * ((2 : ℝ) ^ N - 1) ≤ t * (N * F) := by
  obtain ⟨s, u, ne, h⟩ := exists_close_subset_sums hN f hf
  have hpos : 0 < (2 : ℝ) ^ N - 1 :=
    sub_pos.mpr (one_lt_pow₀ (by norm_num) hN.ne')
  have bound := (ready s u ne).trans (mul_le_mul_of_nonneg_left h ht)
  rwa [← mul_div_assoc, le_div_iff₀ hpos] at bound

/-- Extending a bank without retuning any old frequency can only preserve or postpone
a full write. A new coordinate may introduce additional close pairs. -/
theorem ready_tail (f : Fin (N + 1) → ℝ) {t r : ℝ} (h : Ready f t r) :
    Ready (fun i : Fin N => f i.succ) t r := by
  intro s u ne
  let e : Fin N ↪ Fin (N + 1) := ⟨Fin.succ, Fin.succ_injective N⟩
  have hne : s.map e ≠ u.map e := fun he => ne (Finset.map_injective e he)
  simpa only [subsetSum, Finset.sum_map, e, Function.Embedding.coeFn_mk] using
    h (s.map e) (u.map e) hne

/-- The minimum is over a nonempty finite set of actual distinct subset labels. -/
theorem first_write (hN : 0 < N) (f : Fin N → ℝ)
    (sep : Function.Injective (subsetSum f)) :
    ∃ T : ℝ, 0 < T ∧ ∀ t r : ℝ, 0 ≤ t → (Ready f t r ↔ r * T ≤ t) := by
  classical
  let pairs := (Finset.univ : Finset (Finset (Fin N) × Finset (Fin N))).filter
    (fun p => p.1 ≠ p.2)
  let gap (p : Finset (Fin N) × Finset (Fin N)) := |subsetSum f p.1 - subsetSum f p.2|
  have mem (s u : Finset (Fin N)) : (s, u) ∈ pairs ↔ s ≠ u := by simp [pairs]
  have nonempty : pairs.Nonempty := ⟨(∅, {⟨0, hN⟩}), (mem _ _).mpr (by simp)⟩
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image pairs gap nonempty
  have ne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
  have pos : 0 < gap p := abs_pos.mpr (sub_ne_zero.mpr (sep.ne ne))
  refine ⟨(gap p)⁻¹, inv_pos.mpr pos, fun t r ht => ?_⟩
  rw [← div_eq_mul_inv, div_le_iff₀ pos]
  exact ⟨fun h => h p.1 p.2 ne, fun h s u hsu =>
    h.trans (mul_le_mul_of_nonneg_left (hmin (s, u) ((mem s u).mpr hsu)) ht)⟩

/-- Arbitrary common positive scaling of distinct prime logarithms has injective subset sums
(taking `c = 1 / (2 * π)` converts angular rates `log p` to cycles per unit). -/
theorem prime_labels (p : Fin N → ℕ) (hp : ∀ i, (p i).Prime)
    (inj : Function.Injective p) {c : ℝ} (hc : 0 < c) :
    Function.Injective (subsetSum (fun i => c * Real.log (p i))) := by
  classical
  let v (s : Finset (Fin N)) (i : Fin N) : ℤ := if i ∈ s then 1 else 0
  have height (s : Finset (Fin N)) (i : Fin N) : (v s i).natAbs ≤ 1 := by
    by_cases hi : i ∈ s <;> simp [v, hi]
  have rep (s : Finset (Fin N)) :
      subsetSum (fun i => c * Real.log (p i)) s = c * combinationFrequency p (v s) := by
    have he : (Finset.univ.filter fun i => i ∈ s) = s := by ext; simp
    unfold subsetSum combinationFrequency
    conv_lhs => rw [← he, Finset.sum_filter]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ s <;> simp [v, hi]
  intro s u heq
  rw [rep, rep] at heq
  have eq := mul_left_cancel₀ hc.ne' heq
  have hv : v s = v u := by
    by_contra h
    have gap := frequency_gap_of_height p hp inj (v s) (v u) h 1 (height s) (height u)
    rw [eq, sub_self, abs_zero] at gap
    have pos : 0 < ∏ i, (p i : ℝ) ^ (2 * 1 : ℕ) :=
      Finset.prod_pos fun i _ => pow_pos (by exact_mod_cast (hp i).pos) _
    exact (inv_pos.mpr pos).not_ge gap
  ext i
  have hi := congrFun hv i
  by_cases hs : i ∈ s <;> by_cases hu : i ∈ u <;> simp [v, hs, hu] at hi ⊢

/-- Exact event times and a lower bound for the first write in a scaled distinct log-prime bank. -/
theorem prime_clock (hN : 0 < N) (p : Fin N → ℕ) (hp : ∀ i, (p i).Prime)
    (inj : Function.Injective p) {c F : ℝ} (hc : 0 < c)
    (cap : ∀ i, c * Real.log (p i) ≤ F) :
    ∃ T : ℝ, 0 < T ∧ (2 : ℝ) ^ N - 1 ≤ T * (N * F) ∧
      ∀ t r : ℝ, 0 ≤ t → (Ready (fun i => c * Real.log (p i)) t r ↔ r * T ≤ t) := by
  let f : Fin N → ℝ := fun i => c * Real.log (p i)
  have hf (i : Fin N) : 0 ≤ f i ∧ f i ≤ F :=
    ⟨mul_nonneg hc.le (Real.log_nonneg (by exact_mod_cast (hp i).one_lt.le)), cap i⟩
  obtain ⟨T, pos, rule⟩ := first_write hN f (prime_labels p hp inj hc)
  have ready : Ready f T 1 := (rule T 1 pos.le).mpr (by simp)
  exact ⟨T, pos, by simpa using full_delay hN pos.le f hf ready, rule⟩

/-- One local channel of frequency one completes a unit displacement at `t = 1`.
Additional clocks, regardless of their rates, do not delay this reader. -/
theorem local_tick (f : Fin N → ℝ) (i : Fin N) (hi : f i = 1) (x : Fin N → ℝ) :
    |(flow f 1 x) i - x i| = 1 := by
  change |x i + 1 * f i - x i| = 1
  simp [hi]

/-- Discrete record time derived from accumulated turns. Each complete
threshold interval contributes one event. -/
noncomputable def ticks (T t : ℝ) : ℕ := ⌊t / T⌋₊

/-- A nonempty scaled log-prime bank has a positive finite tick interval. Its `q`-th tick
occurs at or before `t ≥ 0` exactly when every distinct pair has accumulated `q` turns. -/
theorem prime_record (hN : 0 < N) (p : Fin N → ℕ) (hp : ∀ i, (p i).Prime)
    (inj : Function.Injective p) {c F : ℝ} (hc : 0 < c)
    (cap : ∀ i, c * Real.log (p i) ≤ F) :
    ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, 0 ≤ t →
      (∀ q : ℕ, q ≤ ticks T t ↔ Ready (fun i => c * Real.log (p i)) t q) ∧
      (ticks T t : ℝ) * ((2 : ℝ) ^ N - 1) ≤ t * (N * F) := by
  obtain ⟨T, pos, bound, rule⟩ := prime_clock hN p hp inj hc cap
  refine ⟨T, pos, fun t ht => ⟨fun q => ?_, ?_⟩⟩
  · rw [ticks, Nat.le_floor_iff (div_nonneg ht pos.le), le_div_iff₀ pos, rule t q ht]
  · have upper : (ticks T t : ℝ) * T ≤ t :=
      (le_div_iff₀ pos).mp (Nat.floor_le (div_nonneg ht pos.le))
    have hF : 0 ≤ F :=
      (mul_nonneg hc.le (Real.log_nonneg (by exact_mod_cast (hp ⟨0, hN⟩).one_lt.le))).trans
        (cap ⟨0, hN⟩)
    calc
      _ ≤ (ticks T t : ℝ) * (T * (N * F)) :=
        mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _)
      _ = ((ticks T t : ℝ) * T) * (N * F) := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right upper (mul_nonneg (Nat.cast_nonneg _) hF)

/-- In any nonempty bank with a unit channel and `N * F < 2 ^ N - 1`, that channel
finishes a turn at `t = 1` before the full reader can register its first event. -/
theorem local_before_full (hN : 0 < N) (f x : Fin N → ℝ) (i : Fin N) (hi : f i = 1)
    {F : ℝ} (hf : ∀ j, 0 ≤ f j ∧ f j ≤ F) (crowded : (N : ℝ) * F < 2 ^ N - 1) :
    |(flow f 1 x) i - x i| = 1 ∧ ¬ Ready f 1 1 := by
  refine ⟨local_tick f i hi x, fun h => crowded.not_ge ?_⟩
  simpa using full_delay hN zero_le_one f hf h

/-- A record driven solely by a counter obeying the budget stays at its initial value
while `t * (N * F) < 2 ^ N - 1`. The payload type is arbitrary; no restriction is put
on what is written once the gate opens. -/
theorem record_silence {R : Type*} (write : ℕ → R) {T F t : ℝ}
    (budget : (ticks T t : ℝ) * ((2 : ℝ) ^ N - 1) ≤ t * (N * F))
    (early : t * (N * F) < (2 : ℝ) ^ N - 1) :
    write (ticks T t) = write 0 := by
  by_cases hz : ticks T t = 0
  · rw [hz]
  have hone : (1 : ℝ) ≤ ticks T t := by
    exact_mod_cast (show 1 ≤ ticks T t from Nat.one_le_iff_ne_zero.mpr hz)
  have hden : 0 ≤ (2 : ℝ) ^ N - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  exact (early.not_ge ((le_mul_of_one_le_left hden hone).trans budget)).elim

/-- The earliest complete write cannot move earlier on adding a channel.
Both banks use the same time and frequency units. -/
theorem extension_wait (f : Fin (N + 1) → ℝ) {old new : ℝ} (hn : 0 ≤ new)
    (earliest : ∀ t : ℝ, 0 ≤ t → Ready (fun i : Fin N => f i.succ) t 1 → old ≤ t)
    (event : Ready f new 1) : old ≤ new :=
  earliest new hn (ready_tail f event)

#print axioms flow_add
#print axioms relative_travel
#print axioms resolution_budget
#print axioms full_delay
#print axioms ready_tail
#print axioms first_write
#print axioms prime_labels
#print axioms prime_clock
#print axioms local_tick
#print axioms prime_record
#print axioms local_before_full
#print axioms record_silence
#print axioms extension_wait

end Unification.CollectiveRegistration
