import Unification.TimeInfiniteD
import Unification.ShearClockGenerator

/-!
# Folds: once for the whole, again and again for every finite cut

The whole is the flow of all prime oscillators, `TimeInfiniteD.primeFlow`: phase `t · log p` on
the circle of each prime `p`. The real `t` is a label along the history, not a time. At label `0`
every oscillator is in phase. Call that state the **fold**.

**THEOREMS.**
* `primeFlow_eq_zero_iff`: the whole is folded at exactly one label. Total alignment of all the
  primes occurs once and never again.
* `primeFlow_injective`: the history never repeats any state. The states are therefore ordered
  along the history with no clock: an order without a count.
* `finite_fold_recurs`: seen through any finite set of primes, to any tolerance, the fold occurs
  again after every label.
* `finite_fold_flickers`: through any finite set of primes the history also leaves the fold after
  every label: it enters and leaves any two open regions for ever.
* `once_and_again`: the two together. The fold of the whole is a single event; the fold of every
  finite cut has no last occurrence.

**READING** (not proved here). A finite cut cannot tell its own recurrences of the fold from the
single fold of the whole: its projection of the two can be made to agree to any tolerance. Each
recurrence is a registration-sized event for that cut; counting them is that cut's clock
(`RegistrationCore.TickCount`), and `TimeInfiniteD.exists_exponential_firstOpposite` bounds how the
wait grows with the number of primes read.

**RESTRICTION.** Only two primes are needed for the first two theorems; they hold for any family
containing two oscillators with irrational frequency ratio. The recurrence theorems use the
density of the prime flow on finite projections (`TimeInfiniteD.dense_primeFlow_projection`).
-/

namespace Unification.Folds

open TimeInfiniteD Set
open scoped Topology

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

theorem primeFlow_zero : primeFlow 0 = 0 := by
  ext p
  simp [primeFlow]

theorem primeFlow_sub (a b : ℝ) : primeFlow (a - b) = primeFlow a - primeFlow b := by
  ext p
  simp [primeFlow, sub_mul, AddCircle.coe_sub]

private def two : Nat.Primes := ⟨2, Nat.prime_two⟩
private def three : Nat.Primes := ⟨3, Nat.prime_three⟩

/-- **THEOREM** (the fold of the whole happens once). All prime oscillators are in phase at
label `t` exactly when `t = 0`. -/
theorem primeFlow_eq_zero_iff (t : ℝ) : primeFlow t = 0 ↔ t = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ primeFlow_zero⟩
  by_contra ht
  have h2 : (↑(t * Real.log 2) : Phase) = 0 := by
    have := congrFun h two
    simpa [primeFlow, two] using this
  have h3 : (↑(t * Real.log 3) : Phase) = 0 := by
    have := congrFun h three
    simpa [primeFlow, three] using this
  obtain ⟨a, ha⟩ := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mp h2
  obtain ⟨b, hb⟩ := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mp h3
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have ha0 : (a : ℝ) ≠ 0 := by
    intro h0
    have : t * Real.log 2 = 0 := by rw [← ha, zsmul_eq_mul, h0, zero_mul]
    exact ht ((mul_eq_zero.mp this).resolve_right hlog2.ne')
  have hratio : Real.log 3 / Real.log 2 = (b : ℝ) / (a : ℝ) := by
    rw [zsmul_eq_mul] at ha hb
    rw [div_eq_div_iff hlog2.ne' ha0]
    have e1 : Real.log 3 * (a * (2 * Real.pi)) = Real.log 3 * (t * Real.log 2) := by rw [ha]
    have e2 : (b * (2 * Real.pi)) * Real.log 2 = (t * Real.log 3) * Real.log 2 := by rw [hb]
    have : Real.log 3 * a * (2 * Real.pi) = b * Real.log 2 * (2 * Real.pi) := by linarith
    exact mul_right_cancel₀ hpi.ne' this
  exact ShearClockGenerator.three_two_ratio_irrational
    ⟨(b : ℚ) / (a : ℚ), by rw [hratio]; push_cast; rfl⟩

/-- **THEOREM** (the history never repeats). Distinct labels give distinct states of the whole. -/
theorem primeFlow_injective : Function.Injective primeFlow := by
  intro a b h
  have : primeFlow (a - b) = 0 := by rw [primeFlow_sub, h, sub_self]
  linarith [(primeFlow_eq_zero_iff _).mp this]

/-- What a finite set `s` of primes reads of the whole at label `t`. -/
noncomputable def cutReading (s : Finset Nat.Primes) (t : ℝ) : s → Phase := fun p => primeFlow t p

/-- **THEOREM** (every finite cut revisits every region). For a finite set of primes, any nonempty
open region of their joint phases is entered after every label. -/
theorem finite_cut_recurs (s : Finset Nat.Primes) {U : Set (s → Phase)} (hU : IsOpen U)
    (hne : U.Nonempty) (a : ℝ) : ∃ t, a ≤ t ∧ cutReading s t ∈ U := by
  obtain ⟨x, hx, hxU⟩ := (dense_primeFlow_projection s a).exists_mem_open hU hne
  obtain ⟨t, ht, rfl⟩ := hx
  exact ⟨t, ht, hxU⟩

/-- **THEOREM** (the fold recurs for every finite cut). To any tolerance `U` around total alignment
of the primes in `s`, the cut is folded again after every label. -/
theorem finite_fold_recurs (s : Finset Nat.Primes) {U : Set (s → Phase)} (hU : U ∈ 𝓝 0) (a : ℝ) :
    ∃ t, a ≤ t ∧ cutReading s t ∈ U := by
  obtain ⟨t, ht, h⟩ := finite_cut_recurs s isOpen_interior ⟨0, mem_interior_iff_mem_nhds.mpr hU⟩ a
  exact ⟨t, ht, interior_subset h⟩

/-- **THEOREM** (a finite cut flickers). For any two nonempty open regions `U` and `V` (the fold
and its complement, say), the cut is in `U` after every label and in `V` after every label. -/
theorem finite_fold_flickers (s : Finset Nat.Primes) {U V : Set (s → Phase)} (hU : IsOpen U)
    (hUne : U.Nonempty) (hV : IsOpen V) (hVne : V.Nonempty) (a : ℝ) :
    (∃ t, a ≤ t ∧ cutReading s t ∈ U) ∧ ∃ t, a ≤ t ∧ cutReading s t ∈ V :=
  ⟨finite_cut_recurs s hU hUne a, finite_cut_recurs s hV hVne a⟩

/-- **THEOREM** (once, and again and again). The whole is folded at exactly one label and never
repeats a state; every finite cut, to every tolerance, is folded again after every label. -/
theorem once_and_again :
    (∀ t, primeFlow t = 0 ↔ t = 0) ∧ Function.Injective primeFlow ∧
      ∀ (s : Finset Nat.Primes) (U : Set (s → Phase)), U ∈ 𝓝 0 →
        ∀ a : ℝ, ∃ t, a ≤ t ∧ cutReading s t ∈ U :=
  ⟨primeFlow_eq_zero_iff, primeFlow_injective, fun s _ hU a => finite_fold_recurs s hU a⟩

end Unification.Folds

#print axioms Unification.Folds.primeFlow_eq_zero_iff
#print axioms Unification.Folds.primeFlow_injective
#print axioms Unification.Folds.finite_fold_flickers
#print axioms Unification.Folds.once_and_again
