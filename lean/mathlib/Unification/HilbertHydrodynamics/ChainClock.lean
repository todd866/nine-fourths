import Unification.HilbertHydrodynamics.ChainDecay
import Unification.HilbertHydrodynamics.ChainOccupation
import Unification.HilbertHydrodynamics.ResonantBath

/-!
# A single reversible evolution for the prime clock and the chain

A forward tick reads the current clock. A backward tick first recovers
that same clock and only then inverts the scattering. The clock itself
is autonomous.
-/

noncomputable section
namespace HilbertSpine.Chain
open Scattering Observation Unification.Primes Unification.TimeFromReversibleWhole
open scoped ComplexConjugate

def dynamics (D : Medium) : ReversibleWhole State where
  T := {
    toFun := fun s => (turn two s.1, tick D (read two s.1 0) s.2)
    invFun := fun s =>
      let c := (turn two).symm s.1
      (c, (tick D (read two c 0)).symm s.2)
    left_inv := by intro s; simp
    right_inv := by intro s; simp }

def ahead (D : Medium) (s : State) (n : ℕ) := (dynamics D).T^[n] s
def behind (D : Medium) (s : State) (n : ℕ) := (dynamics D).T.symm^[n] s

theorem ahead_step (D : Medium) (s : State) (n : ℕ) :
    (ahead D s (n+1)).2 = tick D (read two s.1 n) (ahead D s n).2 := by
  have obs (k : ℕ) (a : State) : read two (ahead D a k).1 0 = read two a.1 k := by
    induction k generalizing a with
    | zero => rfl
    | succ k ih =>
      change read two (ahead D ((dynamics D).T a) k).1 0 = _
      rw [ih]
      exact read_turn two a.1 k
  rw [← obs n s]
  unfold ahead
  rw [Function.iterate_succ_apply']
  rfl

def previous (s : State) (n : ℕ) := read two ((turn two).symm (past two s n).1) 0

theorem behind_clock (D : Medium) (s : State) (n : ℕ) :
    (behind D s n).1 = (past two s n).1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold behind past
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact congrArg (turn two).symm ih

theorem behind_step (D : Medium) (s : State) (n : ℕ) :
    (behind D s n).2 = tick D (previous s n) (behind D s (n+1)).2 := by
  rw [previous, ← behind_clock D]
  have e : (dynamics D).T (behind D s (n+1)) = behind D s n := by
    unfold behind
    rw [Function.iterate_succ_apply', Equiv.apply_symm_apply]
  exact (congrArg Prod.snd e).symm.trans (by
    change tick D (read two (behind D s (n+1)).1 0) _ = _
    have h : (behind D s (n+1)).1 = (turn two).symm (behind D s n).1 := by
      unfold behind
      rw [Function.iterate_succ_apply']
      rfl
    rw [h])

theorem previous_driven {s : State} (hc : HasSum (fun p => ‖s.1 p‖ ^ 2) 2) :
    Driven (previous s) := by
  have hr : HasSum (fun p => ‖reflected two s.1 p‖ ^ 2) 2 := by
    simpa [reflected, turn, norm_mul, node_norm] using hc
  obtain ⟨b, hb, often⟩ := excitation two hr
  refine ⟨b, hb, fun N => ?_⟩
  obtain ⟨n, hn, hz⟩ := often N
  rw [← reverse_read two s n, Complex.norm_conj] at hz
  exact ⟨n, hn, hz⟩

def Cost (c : Clock) (E : ℝ) := HasSum (fun p => modeEnergy p * ‖c p‖ ^ 2) E

theorem clock_cost (D : Medium) {s : State} {E : ℝ} (he : Cost s.1 E) (n : ℕ) :
    Cost (ahead D s n).1 E ∧ Cost (behind D s n).1 E := by
  induction n with
  | zero => exact ⟨he, he⟩
  | succ n ih =>
    unfold ahead behind
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change Cost (turn two (ahead D s n).1) E ∧ Cost ((turn two).symm (behind D s n).1) E
    simpa [Cost, turn, norm_mul, node_norm] using ih

theorem weak : WeakReflection medium := fun j => (reflection_size j).le

def single : Clock := fun p => if p = two then (Real.sqrt 2 : ℂ) else 0

theorem single_fixed : turn two single = single := by
  funext p
  change single p * node two p = single p
  by_cases h : p = two
  · rw [h, reference, mul_one]
  · simp [single, h]

theorem single_norm : HasSum (fun p => ‖single p‖ ^ 2) 2 := by
  have h : (fun p => ‖single p‖ ^ 2) = (fun p => if p = two then (2:ℝ) else 0) := by
    funext p
    by_cases hp : p = two
    · simp [hp, single, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt]
    · simp [single, hp]
  rw [h]
  exact hasSum_ite_eq _ _

theorem single_cost : Cost single (modeEnergy two * 2) := by
  have h : (fun p => modeEnergy p * ‖single p‖ ^ 2) =
      (fun p => if p = two then modeEnergy two * 2 else 0) := by
    funext p
    by_cases hp : p = two
    · simp [hp, single, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt]
    · simp [single, hp]
  rw [Cost, h]
  exact hasSum_ite_eq _ _

theorem single_nonzero : read two single 0 ≠ 0 := by
  have h (n : ℕ) : read two single n = read two single 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [← read_turn, single_fixed, ih]
  obtain ⟨b, hb, often⟩ := excitation two single_norm
  obtain ⟨n, _, hn⟩ := often 0
  rw [h] at hn
  exact norm_pos_iff.mp (hb.trans hn)

theorem first_echo :
    ‖(ahead flat (single, loaded) 3).2.cavity‖ ^ 2 <
    ‖(ahead medium (single, loaded) 3).2.cavity‖ ^ 2 := by
  have step (D : Medium) (P : Ports) :
      (dynamics D).T (single, P) = (single, tick D (read two single 0) P) :=
    Prod.ext single_fixed rfl
  simp only [ahead, show (3:ℕ) = 0+1+1+1 from rfl, Function.iterate_succ_apply',
    Function.iterate_zero_apply, step]
  exact first_echo_strict single_nonzero

end HilbertSpine.Chain

#print axioms HilbertSpine.Chain.ahead_step
#print axioms HilbertSpine.Chain.behind_clock
#print axioms HilbertSpine.Chain.behind_step
#print axioms HilbertSpine.Chain.previous_driven
#print axioms HilbertSpine.Chain.clock_cost
#print axioms HilbertSpine.Chain.weak
#print axioms HilbertSpine.Chain.single_fixed
#print axioms HilbertSpine.Chain.single_norm
#print axioms HilbertSpine.Chain.single_cost
#print axioms HilbertSpine.Chain.single_nonzero
#print axioms HilbertSpine.Chain.first_echo
