import Unification.StatAudit.Basic
import Unification.CellBio.Networks.AggregateRecord
import Mathlib.Tactic

/-!
# Population mean versus individual sign (group-mean blind spot)

For any population of size `N ≥ 2`, two real outcome vectors can share the exact same
population mean while every individual is strictly positive in one population and at least
one individual is strictly negative (with responses in opposite directions) in the other.
Built on `Unification.CellBio.Networks.agg` and `Unification.CellBio.Networks.same_mean`.
-/

noncomputable section
namespace Unification.StatAudit

open Finset

/-- Population mean of a real outcome vector on `N` individuals, via
`Unification.CellBio.Networks.agg`. -/
def popMean {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  Unification.CellBio.Networks.agg (fun i (_ : Unit) => x i) ()

theorem popMean_eq_avg {N : ℕ} (x : Fin N → ℝ) :
    popMean x = (N : ℝ)⁻¹ * ∑ i : Fin N, x i := by
  simp [popMean, Unification.CellBio.Networks.agg, Finset.sum_apply]

theorem popMean_eq_iff {N : ℕ} (hN : 0 < N) (x y : Fin N → ℝ) :
    popMean x = popMean y ↔ ∑ i : Fin N, x i = ∑ i : Fin N, y i := by
  have hsm := Unification.CellBio.Networks.same_mean hN
    (fun i (_ : Unit) => x i) (fun i (_ : Unit) => y i)
  have hleft :
      Unification.CellBio.Networks.agg (fun i (_ : Unit) => x i) =
        Unification.CellBio.Networks.agg (fun i (_ : Unit) => y i) ↔
      popMean x = popMean y := by
    constructor
    · intro h
      exact congrFun h ()
    · intro h
      funext u
      cases u
      exact h
  have hright :
      (∑ i : Fin N, fun (_ : Unit) => x i) = (∑ i : Fin N, fun (_ : Unit) => y i) ↔
      ∑ i : Fin N, x i = ∑ i : Fin N, y i := by
    constructor
    · intro h
      have h' := congrFun h ()
      simpa [Finset.sum_apply] using h'
    · intro h
      funext u
      cases u
      simpa [Finset.sum_apply] using h
  exact hleft.symm.trans (hsm.trans hright)

/-- Property: every individual's outcome is strictly positive. -/
def AllPositive {N : ℕ} (x : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, 0 < x i

/-- Property: every individual responds in the same strict direction (all positive or all negative). -/
def SameDirection {N : ℕ} (x : Fin N → ℝ) : Prop :=
  (∀ i : Fin N, 0 < x i) ∨ (∀ i : Fin N, x i < 0)

/-- Witness A: every individual has outcome `+1`. -/
def uniformPositive (N : ℕ) : Fin N → ℝ :=
  fun _ => 1

/-- Witness B: individual `0` has outcome `-1`, individual `1` has outcome `+3`, and every
remaining individual has outcome `+1`. -/
def mixedOutcome (N : ℕ) (hN : 2 ≤ N) : Fin N → ℝ :=
  fun i =>
    if i = ⟨0, by omega⟩ then -(1 : ℝ)
    else if i = ⟨1, by omega⟩ then 3
    else 1

theorem uniformPositive_mean {N : ℕ} (hN : 0 < N) :
    popMean (uniformPositive N) = 1 := by
  rw [popMean_eq_avg]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [uniformPositive, Finset.sum_const, nsmul_eq_mul, hN0]

theorem mixedOutcome_same_mean {N : ℕ} (hN : 2 ≤ N) :
    popMean (uniformPositive N) = popMean (mixedOutcome N hN) := by
  rw [popMean_eq_iff (by omega)]
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h
    exact absurd (congrArg Fin.val h) (by norm_num)
  have hi1_mem : i1 ∈ (Finset.univ : Finset (Fin N)).erase i0 :=
    Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ _ hi1_mem,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ _ hi1_mem]
  have hrest :
      ∑ i ∈ (Finset.univ.erase i0).erase i1, uniformPositive N i =
      ∑ i ∈ (Finset.univ.erase i0).erase i1, mixedOutcome N hN i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
    have hne0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [uniformPositive, mixedOutcome, i0, i1, hne0, hne1]
  rw [hrest]
  have hu0 : uniformPositive N i0 = 1 := rfl
  have hu1 : uniformPositive N i1 = 1 := rfl
  have hm0 : mixedOutcome N hN i0 = -1 := by simp [mixedOutcome, i0]
  have hm1 : mixedOutcome N hN i1 = 3 := by simp [mixedOutcome, i0, i1, h01.symm]
  rw [hu0, hu1, hm0, hm1]
  ring

theorem uniformPositive_allPositive (N : ℕ) : AllPositive (uniformPositive N) :=
  fun _ => by norm_num [uniformPositive]

theorem mixedOutcome_not_allPositive {N : ℕ} (hN : 2 ≤ N) :
    ¬ AllPositive (mixedOutcome N hN) := by
  intro hall
  have h0 := hall ⟨0, by omega⟩
  simp [mixedOutcome] at h0
  linarith

theorem uniformPositive_sameDirection (N : ℕ) : SameDirection (uniformPositive N) :=
  Or.inl (uniformPositive_allPositive N)

theorem mixedOutcome_not_sameDirection {N : ℕ} (hN : 2 ≤ N) :
    ¬ SameDirection (mixedOutcome N hN) := by
  rintro (hpos | hneg)
  · exact mixedOutcome_not_allPositive hN hpos
  · have h1 := hneg ⟨1, by omega⟩
    have h10 : (⟨1, by omega⟩ : Fin N) ≠ ⟨0, by omega⟩ := by
      intro h
      exact absurd (congrArg Fin.val h) (by norm_num)
    simp [mixedOutcome, h10] at h1
    linarith

/-- Blind spot: for any population of size `N ≥ 2`, the population mean cannot decide
whether every individual's outcome is positive. -/
theorem groupMean_blindSpot {N : ℕ} (hN : 2 ≤ N) :
    BlindSpot (popMean (N := N)) AllPositive :=
  BlindSpot.ofPair
    (uniformPositive N)
    (mixedOutcome N hN)
    (mixedOutcome_same_mean hN)
    (uniformPositive_allPositive N)
    (mixedOutcome_not_allPositive hN)

/-- Corollary: no predicate on the population mean decides whether all individuals are positive. -/
theorem groupMean_not_decidable {N : ℕ} (hN : 2 ≤ N) :
    ¬ ∃ g : ℝ → Prop, ∀ x : Fin N → ℝ, g (popMean x) ↔ AllPositive x :=
  (groupMean_blindSpot hN).not_decidable_by_stat

/-- Blind spot: for any population of size `N ≥ 2`, the population mean cannot decide
whether all individuals respond in the same direction. -/
theorem groupMean_sameDirection_blindSpot {N : ℕ} (hN : 2 ≤ N) :
    BlindSpot (popMean (N := N)) SameDirection :=
  BlindSpot.ofPair
    (uniformPositive N)
    (mixedOutcome N hN)
    (mixedOutcome_same_mean hN)
    (uniformPositive_sameDirection N)
    (mixedOutcome_not_sameDirection hN)

/-- Corollary: no predicate on the population mean decides whether all individuals respond
in the same direction. -/
theorem groupMean_sameDirection_not_decidable {N : ℕ} (hN : 2 ≤ N) :
    ¬ ∃ g : ℝ → Prop, ∀ x : Fin N → ℝ, g (popMean x) ↔ SameDirection x :=
  (groupMean_sameDirection_blindSpot hN).not_decidable_by_stat

end Unification.StatAudit
end
