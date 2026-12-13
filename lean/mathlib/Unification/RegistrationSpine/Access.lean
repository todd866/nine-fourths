import Unification.RegistrationSpine.Intervals
import Unification.RegistrationSpine.Beats

/-!
# Accessibility of records under a bounded clock

Directedness allows any two accessible records to be jointly retained.
Only the last section uses a motion parameter. The observer is a family of
records, with no location and no preferred sequence of observations.
-/

namespace Unification.RegistrationSpine.Access
open Set Real MeasureTheory

variable {I : Type*}

/-- Some accessible record contains all the requested answers. -/
def visible (O : Set (Finset I)) (A : Finset I) : Prop :=
  ∃ B ∈ O, (information I).causal A B

theorem hidden_persists {O : Set (Finset I)} {A B : Finset I}
    (h : ¬ visible O A) (e : (information I).causal A B) : ¬ visible O B := by
  rintro ⟨C,hC,hBC⟩
  exact h ⟨C,hC,(reach_iff_subset A C).mpr
    (((reach_iff_subset A B).mp e).trans ((reach_iff_subset B C).mp hBC))⟩

/-- A strict refinement must spend at least ε. A near-supremal record is
therefore maximal. Joint retention upgrades it to a greatest record. -/
theorem terminal {O : Set (Finset I)} (ne : O.Nonempty) (join : DirectedOn (· ≤ ·) O)
    (stamp : Finset I → ℝ) {M ε : ℝ} (cap : ∀ A ∈ O, stamp A ≤ M) (pos : 0 < ε)
    (gap : ∀ A ∈ O, ∀ B ∈ O, A < B → stamp A + ε ≤ stamp B) :
    ∃ Z ∈ O, ∀ A, visible O A ↔ A ⊆ Z := by
  have bd : BddAbove (stamp '' O) := ⟨M, by rintro _ ⟨A,hA,rfl⟩; exact cap A hA⟩
  obtain ⟨_,⟨Z,hZ,rfl⟩,hz⟩ := exists_lt_of_lt_csSup (ne.image stamp)
    (sub_lt_self (sSup (stamp '' O)) pos)
  refine ⟨Z,hZ,fun A => ⟨?_, fun h => ⟨Z,hZ,(reach_iff_subset A Z).mpr h⟩⟩⟩
  rintro ⟨B,hB,ab⟩
  obtain ⟨C,hC,zc,bc⟩ := join Z hZ B hB
  have eq : Z = C := by
    by_contra hn
    have up := le_csSup bd (mem_image_of_mem stamp hC)
    linarith [gap Z hZ C hC (lt_of_le_of_ne zc hn)]
  subst C
  exact ((reach_iff_subset A B).mp ab).trans bc

/-- The same strictly increasing bounded stamp works on every finite
downset and on the whole infinite query order. -/
noncomputable def compressed (A : Finset I) : ℝ := 1 - exp (-(A.card : ℝ))

theorem compressed_bound (A : Finset I) : compressed A < 1 :=
  sub_lt_self _ (exp_pos _)

theorem compressed_strict : StrictMono (compressed (I := I)) := by
  intro A B h
  have lt : (A.card : ℝ) < B.card := by exact_mod_cast Finset.card_lt_card h
  exact sub_lt_sub_left (exp_lt_exp.mpr (neg_lt_neg lt)) _

/-- No finite record of observations settles global accessibility. Both
observers include every subrecord of the given sample, with identical stamps. -/
theorem finite_ambiguity [Infinite I] (sample : Finset I) :
    ∃ O P : Set (Finset I), DirectedOn (· ≤ ·) O ∧ DirectedOn (· ≤ ·) P ∧
      (∀ A ⊆ sample, A ∈ O ∧ A ∈ P) ∧ (∀ A, visible O A) ∧
      ∃ i : I, ¬ visible P {i} := by
  classical
  obtain ⟨i,hi⟩ := sample.exists_notMem
  refine ⟨univ, {A | A ⊆ sample}, ?_, ?_, fun _ h => ⟨mem_univ _,h⟩,
    fun A => ⟨A,mem_univ _,(reach_iff_subset A A).mpr (Finset.Subset.refl _)⟩,i,?_⟩
  · exact fun A _ B _ => ⟨A ∪ B,mem_univ _,Finset.subset_union_left,Finset.subset_union_right⟩
  · exact fun _ hA _ hB => ⟨sample,Finset.Subset.refl _,hA,hB⟩
  · rintro ⟨B,hB,h⟩
    exact hi ((show B ⊆ sample from hB) (((reach_iff_subset {i} B).mp h) (by simp)))

section Beats
open BeatClock
variable {ω x : State}

/-- Upper bound on all remaining registration after a, uniform in the
future endpoint. No positive lower bound on the rate is assumed. -/
theorem remaining (h : Band ω x) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    area ω x b - area ω x a ≤ exp (3-a) - exp (3-b) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (32*b)
  unfold area
  rw [finite_agreement h (ha.trans hab) hN.le, finite_agreement h ha (by linarith : 32*a ≤ N)]
  have hi := (continuous_read ω x N).intervalIntegrable (μ := volume)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a b), add_sub_cancel_left]
  have hg : IntervalIntegrable (fun t : ℝ => exp (3-t)) volume a b :=
    (by fun_prop : Continuous (fun t : ℝ => exp (3-t))).intervalIntegrable a b
  refine (intervalIntegral.integral_mono_on hab (hi a b) hg ?_).trans ?_
  · intro t ht
    rw [← rate_eq h (ha.trans ht.1) (by linarith [ht.2] : 32*t ≤ N)]
    exact envelope h t
  · have der : ∀ t ∈ uIcc a b, HasDerivAt (fun s : ℝ => -exp (3-s)) (exp (3-t)) t := by
      intro t _
      have d := ((hasDerivAt_id' t).const_sub (3:ℝ)).exp.neg
      simp only [mul_neg, mul_one, neg_neg] at d
      exact d
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der hg]
    linarith

/-- A fresh threshold-sized write starting at a cannot finish at any finite
later endpoint, provided a is beyond the resolution-dependent cutoff. -/
theorem cutoff (h : Band ω x) {a ε : ℝ} (ha : 0 ≤ a) (pos : 0 < ε)
    (late : 3 - log ε ≤ a) (b : ℝ) (hab : a ≤ b) :
    area ω x b - area ω x a < ε := by
  have e : exp (3-a) ≤ ε := (exp_le_exp.mpr (show 3-a ≤ log ε by linarith)).trans
    (exp_log pos).le
  linarith [remaining h ha hab, exp_pos (3-b)]

/-- Legacy all-interval version. Its assumptions already force a constant record
by continuous_freeze in Completions. Use completed_cap for writes with partial credit. -/
theorem stabilized (h : Band ω x) (record : ℝ → Finset I)
    (keep : MonotoneOn record (Ici 0)) {ε : ℝ} (pos : 0 < ε)
    (pay : ∀ a b, 0 ≤ a → a ≤ b → record a < record b →
      ε ≤ area ω x b - area ω x a)
    {a : ℝ} (ha : 0 ≤ a) (late : 3 - log ε ≤ a) :
    ∀ A, visible (record '' Ici 0) A ↔ A ⊆ record a := by
  intro A
  refine ⟨?_,fun hA => ⟨record a,⟨a,ha,rfl⟩,(reach_iff_subset _ _).mpr hA⟩⟩
  rintro ⟨_,⟨b,hb,rfl⟩,e⟩
  refine ((reach_iff_subset _ _).mp e).trans ?_
  rcases le_total b a with le|le
  · exact keep hb ha le
  · have eq : record a = record b := by
      by_contra hn
      exact (cutoff h ha pos late b le).not_ge
        (pay a b ha le (lt_of_le_of_ne (keep ha hb le) hn))
    exact Finset.subset_of_eq eq.symm

end Beats
end Unification.RegistrationSpine.Access
#print axioms Unification.RegistrationSpine.Access.hidden_persists
#print axioms Unification.RegistrationSpine.Access.terminal
#print axioms Unification.RegistrationSpine.Access.compressed_bound
#print axioms Unification.RegistrationSpine.Access.compressed_strict
#print axioms Unification.RegistrationSpine.Access.finite_ambiguity
#print axioms Unification.RegistrationSpine.Access.remaining
#print axioms Unification.RegistrationSpine.Access.cutoff
#print axioms Unification.RegistrationSpine.Access.stabilized
