import Mathlib.Logic.Function.Iterate
import Unification.PulseCycle

/-!
# Pulse dynamics beyond collision shape

`Pulse.SameShape` compares the fibres of a single record map. It says nothing
about the evolution within those fibres. This module adds an isomorphism of the
entire lift/evolve/collapse diagram, proves invariance of every later observation
and of periodicity, and gives a strict counterexample to the converse.

A pulse does not supply a feedback map from records to input states. Consequently
the quotient-dynamics results below take an explicit state step. A collision
partition admits such a step exactly when the partition is forward invariant.
Equality of all future observations is the largest forward-invariant refinement
of the instantaneous observation partition.

All results are about discrete maps and sets. No topology, continuity, physical
realisation, or H1 hypothesis is used or asserted.
-/

namespace Unification.PulseDynamics

variable {S T R : Type*}

/-- Iteration with the initial state at time zero. -/
def orbit (step : S → S) (x : S) : ℕ → S
  | 0 => x
  | n + 1 => step (orbit step x n)

@[simp] theorem orbit_zero (step : S → S) (x : S) : orbit step x 0 = x := rfl

@[simp] theorem orbit_succ (step : S → S) (x : S) (n : ℕ) :
    orbit step x (n + 1) = step (orbit step x n) := rfl

theorem orbit_eq_iterate (step : S → S) (x : S) (n : ℕ) :
    orbit step x n = step^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [orbit_succ, Function.iterate_succ_apply', ih]

theorem orbit_step (step : S → S) (x : S) (n : ℕ) :
    orbit step (step x) n = orbit step x (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg step ih

/-- An intertwining map transports the entire forward orbit. -/
theorem orbit_map (f : S → S) (g : T → T) (e : S → T)
    (h : ∀ x, e (f x) = g (e x)) (x : S) (n : ℕ) :
    e (orbit f x n) = orbit g (e x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change e (f (orbit f x n)) = g (orbit g (e x) n)
    rw [h, ih]

/-- A partition is forward invariant when indistinguishable states remain so
after one step. -/
def ForwardInvariant (c : Setoid S) (step : S → S) : Prop :=
  ∀ ⦃x y⦄, c x y → c (step x) (step y)

/-- A well-defined deterministic step on collision classes. -/
def quotientStep (c : Setoid S) (step : S → S) (h : ForwardInvariant c step) :
    Quotient c → Quotient c :=
  Quotient.map step (fun _ _ hxy => h hxy)

@[simp] theorem quotientStep_mk (c : Setoid S) (step : S → S)
    (h : ForwardInvariant c step) (x : S) :
    quotientStep c step h (Quotient.mk c x) = Quotient.mk c (step x) := rfl

/-- The missing hypothesis for a collision code to carry autonomous dynamics is
exactly forward invariance. No surjectivity or finiteness is required. -/
theorem exists_quotientStep_iff (c : Setoid S) (step : S → S) :
    (∃ next : Quotient c → Quotient c,
      ∀ x, next (Quotient.mk c x) = Quotient.mk c (step x)) ↔
      ForwardInvariant c step := by
  constructor
  · rintro ⟨next, hnext⟩ x y hxy
    apply Quotient.exact
    rw [← hnext x, ← hnext y]
    exact congrArg next (Quotient.sound hxy)
  · intro h
    exact ⟨quotientStep c step h, fun _ => rfl⟩

theorem quotientStep_unique (c : Setoid S) (step : S → S)
    (h : ForwardInvariant c step) (next : Quotient c → Quotient c)
    (hnext : ∀ x, next (Quotient.mk c x) = Quotient.mk c (step x)) :
    next = quotientStep c step h := by
  funext q
  refine Quotient.inductionOn q ?_
  intro x
  exact hnext x

/-- The complete forward observation sequence, including time zero. -/
def history (step : S → S) (observe : S → R) (x : S) : ℕ → R :=
  fun n => observe (orbit step x n)

theorem history_step (step : S → S) (observe : S → R) (x : S) :
    history step observe (step x) = fun n => history step observe x (n + 1) := by
  funext n
  exact congrArg observe (orbit_step step x n)

/-- Two states are equivalent when every future observation agrees. -/
def historyCode (step : S → S) (observe : S → R) : Setoid S :=
  Setoid.ker (history step observe)

theorem historyCode_iff (step : S → S) (observe : S → R) (x y : S) :
    historyCode step observe x y ↔
      ∀ n, observe (orbit step x n) = observe (orbit step y n) := by
  constructor
  · intro h n
    exact congrFun h n
  · intro h
    exact funext h

theorem historyCode_le (step : S → S) (observe : S → R) :
    historyCode step observe ≤ Setoid.ker observe := by
  intro x y h
  exact (historyCode_iff step observe x y).mp h 0

theorem historyCode_forwardInvariant (step : S → S) (observe : S → R) :
    ForwardInvariant (historyCode step observe) step := by
  intro x y h
  apply (historyCode_iff step observe (step x) (step y)).mpr
  intro n
  rw [orbit_step, orbit_step]
  exact (historyCode_iff step observe x y).mp h (n + 1)

/-- Every forward-invariant partition that respects the current observation also
respects the entire future history. Thus `historyCode` is the largest such relation. -/
theorem historyCode_greatest (step : S → S) (observe : S → R) (c : Setoid S)
    (hobs : c ≤ Setoid.ker observe) (hstep : ForwardInvariant c step) :
    c ≤ historyCode step observe := by
  intro x y hxy
  apply (historyCode_iff step observe x y).mpr
  intro n
  apply hobs
  induction n with
  | zero => exact hxy
  | succ n ih => exact hstep ih

/-- The predictive quotient is exactly the set of histories that occur. -/
noncomputable def historyCodeEquivRange (step : S → S) (observe : S → R) :
    Quotient (historyCode step observe) ≃ Set.range (history step observe) :=
  Setoid.quotientKerEquivRange (history step observe)

/-- Shifting an attained history produces another attained history. -/
def realizedHistoryStep (step : S → S) (observe : S → R)
    (s : Set.range (history step observe)) : Set.range (history step observe) :=
  ⟨fun n => s.val (n + 1), by
    obtain ⟨x, hx⟩ := s.property
    refine ⟨step x, ?_⟩
    rw [history_step, hx]⟩

/-- The quotient equivalence respects dynamics: its induced state step is
conjugate to the left shift on attained observation sequences. -/
theorem historyCodeEquivRange_step (step : S → S) (observe : S → R)
    (q : Quotient (historyCode step observe)) :
    historyCodeEquivRange step observe
        (quotientStep _ step (historyCode_forwardInvariant step observe) q) =
      realizedHistoryStep step observe (historyCodeEquivRange step observe q) := by
  refine Quotient.inductionOn q ?_
  intro x
  apply Subtype.ext
  change history step observe (step x) = fun n => history step observe x (n + 1)
  exact history_step step observe x

/-- Exact agreement of full histories does recover the step when the target
system is observable: distinct target states have distinct full histories. -/
theorem conjugates_of_history_eq (f : S → S) (g : T → T)
    (observeS : S → R) (observeT : T → R) (e : S ≃ T)
    (hobs : Function.Injective (history g observeT))
    (hmatch : ∀ x, history g observeT (e x) = history f observeS x) :
    ∀ x, e (f x) = g (e x) := by
  intro x
  apply hobs
  calc
    history g observeT (e (f x)) = history f observeS (f x) := hmatch (f x)
    _ = (fun n => history f observeS x (n + 1)) := history_step f observeS x
    _ = (fun n => history g observeT (e x) (n + 1)) := by rw [hmatch x]
    _ = history g observeT (g (e x)) := (history_step g observeT (e x)).symm

/-- Even a simple two-bit observation need not define a deterministic quotient:
the unseen second bit becomes the observed first bit after swapping. -/
theorem instantaneous_code_not_forwardInvariant :
    ¬ ForwardInvariant (Setoid.ker (Prod.fst : Bool × Bool → Bool)) Prod.swap := by
  intro h
  have hbad := h (x := (false, false)) (y := (false, true)) rfl
  change (false : Bool) = true at hbad
  cases hbad

end Unification.PulseDynamics

namespace Unification.DimensionalPulse.Pulse

open Unification.PulseDynamics

variable {X Y R X' Y' R' : Type*}

/-- An isomorphism of the complete discrete pulse diagram. Its ambient map is a
conjugacy of the evolution, and its other two maps intertwine lift and readout. -/
structure DynamicalEquiv (p : Pulse X Y R) (q : Pulse X' Y' R') where
  stateEquiv : X ≃ X'
  ambientEquiv : Y ≃ Y'
  recordEquiv : R ≃ R'
  map_lift : ∀ x, ambientEquiv (p.lift x) = q.lift (stateEquiv x)
  map_evolve : ∀ y, ambientEquiv (p.evolve y) = q.evolve (ambientEquiv y)
  map_collapse : ∀ y, recordEquiv (p.collapse y) = q.collapse (ambientEquiv y)

/-- Ordinary coordinate transport satisfies the stronger diagram equivalence. -/
def reindexDynamicalEquiv (p : Pulse X Y R) (eX : X ≃ X') (eY : Y ≃ Y')
    (eR : R ≃ R') : DynamicalEquiv p (p.reindex eX eY eR) where
  stateEquiv := eX
  ambientEquiv := eY
  recordEquiv := eR
  map_lift x := by simp [reindex]
  map_evolve y := by simp [reindex]
  map_collapse y := by simp [reindex]

/-- Read the lifted state after `n` ambient evolution steps. `recordAt 1` is
the existing pulse record. This does not add any feedback from `R` to `X`. -/
def recordAt (p : Pulse X Y R) (n : ℕ) (x : X) : R :=
  p.collapse (orbit p.evolve (p.lift x) n)

@[simp] theorem recordAt_one (p : Pulse X Y R) (x : X) :
    p.recordAt 1 x = p.record x := rfl

namespace DynamicalEquiv

variable {p : Pulse X Y R} {q : Pulse X' Y' R'}

def refl (p : Pulse X Y R) : DynamicalEquiv p p where
  stateEquiv := Equiv.refl _
  ambientEquiv := Equiv.refl _
  recordEquiv := Equiv.refl _
  map_lift _ := rfl
  map_evolve _ := rfl
  map_collapse _ := rfl

def symm (e : DynamicalEquiv p q) : DynamicalEquiv q p where
  stateEquiv := e.stateEquiv.symm
  ambientEquiv := e.ambientEquiv.symm
  recordEquiv := e.recordEquiv.symm
  map_lift x := by
    apply e.ambientEquiv.injective
    simpa using (e.map_lift (e.stateEquiv.symm x)).symm
  map_evolve y := by
    apply e.ambientEquiv.injective
    simpa using (e.map_evolve (e.ambientEquiv.symm y)).symm
  map_collapse y := by
    apply e.recordEquiv.injective
    simpa using (e.map_collapse (e.ambientEquiv.symm y)).symm

def trans {X'' Y'' R'' : Type*} {r : Pulse X'' Y'' R''}
    (e : DynamicalEquiv p q) (d : DynamicalEquiv q r) : DynamicalEquiv p r where
  stateEquiv := e.stateEquiv.trans d.stateEquiv
  ambientEquiv := e.ambientEquiv.trans d.ambientEquiv
  recordEquiv := e.recordEquiv.trans d.recordEquiv
  map_lift x := by
    change d.ambientEquiv (e.ambientEquiv (p.lift x)) =
      r.lift (d.stateEquiv (e.stateEquiv x))
    rw [e.map_lift, d.map_lift]
  map_evolve y := by
    change d.ambientEquiv (e.ambientEquiv (p.evolve y)) =
      r.evolve (d.ambientEquiv (e.ambientEquiv y))
    rw [e.map_evolve, d.map_evolve]
  map_collapse y := by
    change d.recordEquiv (e.recordEquiv (p.collapse y)) =
      r.collapse (d.ambientEquiv (e.ambientEquiv y))
    rw [e.map_collapse, d.map_collapse]

theorem map_orbit (e : DynamicalEquiv p q) (y : Y) (n : ℕ) :
    e.ambientEquiv (orbit p.evolve y n) = orbit q.evolve (e.ambientEquiv y) n :=
  orbit_map p.evolve q.evolve e.ambientEquiv e.map_evolve y n

theorem map_recordAt (e : DynamicalEquiv p q) (n : ℕ) (x : X) :
    e.recordEquiv (p.recordAt n x) = q.recordAt n (e.stateEquiv x) := by
  unfold recordAt
  rw [e.map_collapse, e.map_orbit, e.map_lift]

theorem map_record (e : DynamicalEquiv p q) (x : X) :
    e.recordEquiv (p.record x) = q.record (e.stateEquiv x) :=
  e.map_recordAt 1 x

/-- Full dynamical equivalence implies the existing collision-shape relation. -/
theorem sameShape (e : DynamicalEquiv p q) : p.SameShape q := by
  refine ⟨e.stateEquiv, fun x y => ?_⟩
  change p.record x = p.record y ↔ q.record (e.stateEquiv x) = q.record (e.stateEquiv y)
  rw [← e.map_record x, ← e.map_record y]
  exact e.recordEquiv.injective.eq_iff.symm

/-- All return-time equations are preserved and reflected, hence so are fixed
points and (when defined) least periods. -/
theorem periodic_iff (e : DynamicalEquiv p q) (y : Y) (n : ℕ) :
    orbit p.evolve y n = y ↔ orbit q.evolve (e.ambientEquiv y) n = e.ambientEquiv y := by
  constructor
  · intro h
    rw [← e.map_orbit, h]
  · intro h
    apply e.ambientEquiv.injective
    rw [e.map_orbit, h]

theorem fixed_iff (e : DynamicalEquiv p q) (y : Y) :
    p.evolve y = y ↔ q.evolve (e.ambientEquiv y) = e.ambientEquiv y :=
  e.periodic_iff y 1

end DynamicalEquiv

/-- A stationary hidden bit with a constant observation. -/
def stationaryHidden : Pulse Bool Bool Unit where
  lift := id
  lift_injective := Function.injective_id
  evolve := id
  collapse := fun _ => ()

/-- A bit that flips at every step with the same constant observation. -/
def flippingHidden : Pulse Bool Bool Unit where
  lift := id
  lift_injective := Function.injective_id
  evolve := Bool.not
  collapse := fun _ => ()

theorem hidden_sameShape : stationaryHidden.SameShape flippingHidden :=
  ⟨Equiv.refl _, fun _ _ => Iff.rfl⟩

/-- Even every observation at every future time agrees in this example. -/
theorem hidden_all_records_eq (n : ℕ) (x y : Bool) :
    stationaryHidden.recordAt n x = flippingHidden.recordAt n y := rfl

/-- The stationary map has fixed points, while the flip has none. -/
theorem hidden_not_dynamicalEquiv :
    ¬ Nonempty (DynamicalEquiv stationaryHidden flippingHidden) := by
  rintro ⟨e⟩
  have h := e.map_evolve false
  change e.ambientEquiv false = !(e.ambientEquiv false) at h
  cases hb : e.ambientEquiv false <;> simp [hb] at h

theorem sameShape_does_not_imply_dynamicalEquiv :
    ∃ p q : Pulse Bool Bool Unit, p.SameShape q ∧ ¬ Nonempty (DynamicalEquiv p q) :=
  ⟨stationaryHidden, flippingHidden, hidden_sameShape, hidden_not_dynamicalEquiv⟩

end Unification.DimensionalPulse.Pulse

#print axioms Unification.PulseDynamics.exists_quotientStep_iff
#print axioms Unification.PulseDynamics.quotientStep_unique
#print axioms Unification.PulseDynamics.historyCode_forwardInvariant
#print axioms Unification.PulseDynamics.historyCode_greatest
#print axioms Unification.PulseDynamics.historyCodeEquivRange
#print axioms Unification.PulseDynamics.historyCodeEquivRange_step
#print axioms Unification.PulseDynamics.conjugates_of_history_eq
#print axioms Unification.PulseDynamics.instantaneous_code_not_forwardInvariant
#print axioms Unification.DimensionalPulse.Pulse.reindexDynamicalEquiv
#print axioms Unification.DimensionalPulse.Pulse.DynamicalEquiv.map_recordAt
#print axioms Unification.DimensionalPulse.Pulse.DynamicalEquiv.sameShape
#print axioms Unification.DimensionalPulse.Pulse.DynamicalEquiv.periodic_iff
#print axioms Unification.DimensionalPulse.Pulse.hidden_all_records_eq
#print axioms Unification.DimensionalPulse.Pulse.sameShape_does_not_imply_dynamicalEquiv
