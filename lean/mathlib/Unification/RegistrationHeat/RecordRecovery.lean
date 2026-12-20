import Unification.RegistrationHeat.Saturation
import Unification.RegistrationHeat.ExchangeSpace

/-!
# Recovering an earlier record from a later one

A finite source supplies two records, possibly of different types.
Clearing the first while keeping the second costs their conditional
entropy times kT in the second-law model. Zero heat is feasible exactly
when the second determines the first on the support of the source law.

For a fixed description before and after an onto update, a full-support
law identifies this criterion with the existing description clock.
Only the zero criterion is shared. The clock counts distinguishability
and the thermodynamic cost depends on the source probabilities.
-/

namespace Unification.RegistrationCore.RecordRecovery

open Unification.Landauer Unification.TimeFromReversibleWhole ExchangeSpace

noncomputable section

variable {X A B : Type} [Fintype X] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- The later record is kept. The earlier label is reset to a fixed value. -/
def ClearGiven (bath : ThermalBath) (p : ProbDist X) (first : X → A) (later : X → B)
    (blank : A) (Q : ℝ) :=
  ∃ proc : ThermodynamicProcess (Ω := A × B) bath,
    proc.initial = pushDist (fun x => (first x,later x)) p ∧
    proc.final = pushDist (fun x => (blank,later x)) p ∧ proc.heat ≤ Q

theorem clear_given_iff (bath : ThermalBath) (p : ProbDist X)
    (first : X → A) (later : X → B) (blank : A) (Q : ℝ) :
    ClearGiven bath p first later blank Q ↔
      bath.kT * (shannonEntropy (pushDist (fun x => (first x,later x)) p) -
        shannonEntropy (pushDist later p)) ≤ Q := by
  let f := fun y : B => (blank,y)
  have inj : Function.Injective f := fun _ _ h => congrArg Prod.snd h
  have eq : shannonEntropy (pushDist (fun x => (blank,later x)) p) =
      shannonEntropy (pushDist later p) := by
    rw [← (shannonEntropy_push_eq_iff_injOn f (pushDist later p)).mpr inj.injOn,pushDist_pushDist]
    rfl
  rw [← eq]
  constructor
  · rintro ⟨proc,h,k,paid⟩
    rw [← h,← k]
    exact (heat_ge_of_second_law proc).trans paid
  · intro h
    exact ⟨⟨_,_,_,second_law_of_heat_ge_entropy_drop _ _ h⟩,rfl,rfl,le_rfl⟩

variable (p : ProbDist X) (first : X → A) (later : X → B)

/-- A later record determines the earlier one on all possible histories. -/
def Predicts := ∀ x y, 0 < p.prob x → 0 < p.prob y → later x = later y → first x = first y

theorem entropy_iff :
    shannonEntropy (pushDist (fun x => (first x,later x)) p) ≤
      shannonEntropy (pushDist later p) ↔ Predicts p first later := by
  let pair := fun x => (first x,later x)
  let law := pushDist pair p
  have proj : pushDist Prod.snd law = pushDist later p := by
    unfold law
    rw [pushDist_pushDist]
    rfl
  rw [← proj]
  change shannonEntropy law ≤ shannonEntropy (pushDist Prod.snd law) ↔ _
  rw [(shannonEntropy_push_le Prod.snd law).ge_iff_eq,shannonEntropy_push_eq_iff_injOn]
  constructor
  · intro inj x y hx hy eq
    have pos (z) (hz : 0 < p.prob z) : 0 < law.prob (pair z) :=
      hz.trans_le (le_pushDist_prob pair p z)
    exact congrArg Prod.fst (inj (pos x hx) (pos y hy) eq)
  · have witness (z) (hz : 0 < law.prob z) : ∃ x, 0 < p.prob x ∧ pair x = z := by
      unfold law at hz
      rw [pushDist_prob] at hz
      obtain ⟨x,hx,ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz.ne'
      exact ⟨x,lt_of_le_of_ne (p.nonneg x) (Ne.symm ne),(Finset.mem_filter.mp hx).2⟩
    intro dep u hu v hv eq
    obtain ⟨x,hx,rfl⟩ := witness u hu
    obtain ⟨y,hy,rfl⟩ := witness v hv
    exact Prod.ext (dep x y hx hy eq) eq


theorem predict_iff (bath : ThermalBath) (blank : A) :
    ClearGiven bath p first later blank 0 ↔ Predicts p first later := by
  rw [clear_given_iff,← le_div_iff₀' bath.kT_pos,zero_div,sub_nonpos,entropy_iff]

omit [Fintype A] [DecidableEq A] in
theorem predicts_recoverable (full : ∀ x, 0 < p.prob x) [Nonempty A] (T : X → X) :
    Predicts p first (first ∘ T) ↔ Recoverable T first := by
  rw [recoverable_iff_not_oneWay]
  constructor
  · rintro dep ⟨x,y,ne,eq⟩
    exact ne (dep x y (full x) (full y) eq)
  · intro no x y _ _ eq
    exact by_contra fun ne => no ⟨x,y,ne,eq⟩

theorem recoverable_iff (bath : ThermalBath) (blank : A) (full : ∀ x, 0 < p.prob x)
    (T : X → X) :
    ClearGiven bath p first (first ∘ T) blank 0 ↔ Recoverable T first := by
  let : Nonempty A := ⟨blank⟩
  rw [predict_iff,predicts_recoverable p first full]

theorem clock_zero_iff (bath : ThermalBath) (blank : A) (full : ∀ x, 0 < p.prob x)
    (W : ForwardWhole X) (onto : Function.Surjective W.T) :
    ClearGiven bath p first (first ∘ W.T) blank 0 ↔
      ∀ t, (cutCount W (descRecord first) blank).count t = 0 := by
  let : Nonempty A := ⟨blank⟩
  rw [recoverable_iff p first bath blank full,recoverable_iff_not_oneWay,
    desc_count_zero_iff W onto]

/-- After initialisation, each description-clock step is positive
exactly when retaining the new description leaves positive conditional
entropy in the old one. -/
theorem tick_iff_loss (full : ∀ x, 0 < p.prob x) (W : ForwardWhole X)
    (onto : Function.Surjective W.T) (blank : A) (k : ℕ) :
    0 < (cutCount W (descRecord first) blank).elapsed (k+1) (k+1+1) ↔
      shannonEntropy (pushDist (first ∘ W.T) p) <
        shannonEntropy (pushDist (fun x => (first x,first (W.T x))) p) := by
  let : Nonempty A := ⟨blank⟩
  rw [desc_tick_iff_oneWay W onto,← not_le]
  change OneWay W.T first ↔ ¬ (shannonEntropy (pushDist
    (fun x => (first x,(first ∘ W.T) x)) p) ≤ shannonEntropy (pushDist (first ∘ W.T) p))
  rw [entropy_iff,predicts_recoverable p first full,recoverable_iff_not_oneWay,not_not]

#print axioms entropy_iff
#print axioms predicts_recoverable
#print axioms tick_iff_loss
#print axioms clear_given_iff
#print axioms predict_iff
#print axioms recoverable_iff
#print axioms clock_zero_iff

end
end Unification.RegistrationCore.RecordRecovery
