import Unification.HilbertHydrodynamics.PrimeExcitation
import Unification.HilbertHydrodynamics.ResonantPorts
import Unification.TimeFromReversibleWhole

/-!
# Recurrent prime control and a locally decaying reversible whole

Sampling at a full period of r leaves each resonant port's free phase
equal to one. A doubly infinite channel carries information past the cut.
The prime clock modulates each collision and evolves without backreaction.
-/

noncomputable section
namespace HilbertSpine.Scattering
open Filter Topology Observation Unification.Primes Unification.TimeFromReversibleWhole
open scoped ComplexConjugate

abbrev Clock := Nat.Primes → ℂ
abbrev State := Clock × Ports

def turn (r : Nat.Primes) : Clock ≃ Clock where
  toFun c p := c p * node r p
  invFun c p := c p * conj (node r p)
  left_inv c := by
    funext p
    simp only [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, node_norm,
      one_pow, Complex.ofReal_one, mul_one]
  right_inv c := by
    funext p
    dsimp only
    rw [mul_assoc, mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
      node_norm, one_pow, Complex.ofReal_one, mul_one]

theorem read_turn (r : Nat.Primes) (c : Clock) (k : ℕ) :
    read r (turn r c) k = read r c (k+1) := by
  rw [read_eq, read_eq]
  apply tsum_congr
  intro p
  simp only [term, turn, Equiv.coe_fn_mk, pow_succ]
  ring

/-- Inversion first recovers the old clock. Its value determines
which inverse collision to apply to the returning signal. -/
def whole (r : Nat.Primes) : ReversibleWhole State where
  T := {
    toFun := fun s => (turn r s.1, channel (read r s.1 0) s.2)
    invFun := fun s =>
      let c := (turn r).symm s.1
      (c, (channel (read r c 0)).symm s.2)
    left_inv := by intro s; simp
    right_inv := by intro s; simp }

def energy (r : Nat.Primes) (s : State) :=
  (∑' p, modeEnergy p * ‖s.1 p‖ ^ 2) + modeEnergy r * mass s.2

/-- The same weighted energy is defined after the step, with the
clock modes carrying log p and every transport cell carrying log r. -/
theorem conserved_energy (r : Nat.Primes) {s : State} {E : ℝ}
    (hc : HasSum (fun p => modeEnergy p * ‖s.1 p‖ ^ 2) E) (hp : Admissible s.2) :
    HasSum (fun p => modeEnergy p * ‖((whole r).T s).1 p‖ ^ 2) E ∧
    Admissible ((whole r).T s).2 ∧ energy r ((whole r).T s) = energy r s := by
  have hc' : HasSum (fun p => modeEnergy p * ‖turn r s.1 p‖ ^ 2) E := by
    simpa only [turn, Equiv.coe_fn_mk, norm_mul, node_norm, mul_one] using hc
  obtain ⟨ht, hm⟩ := conserved_ports (read r s.1 0) hp
  refine ⟨hc', ht, ?_⟩
  change (∑' p, modeEnergy p * ‖turn r s.1 p‖ ^ 2) +
    modeEnergy r * mass (advance (read r s.1 0) s.2) = _
  rw [hc'.tsum_eq, hm, energy, hc.tsum_eq]

def future (r : Nat.Primes) (s : State) (n : ℕ) := (whole r).T^[n] s
def past (r : Nat.Primes) (s : State) (n : ℕ) := (whole r).T.symm^[n] s

theorem future_step (r : Nat.Primes) (s : State) (n : ℕ) :
    (future r s (n+1)).2 = advance (read r s.1 n) (future r s n).2 := by
  have obs (k : ℕ) (a : State) : read r (future r a k).1 0 = read r a.1 k := by
    induction k generalizing a with
    | zero => rfl
    | succ k ih =>
      change read r (future r ((whole r).T a) k).1 0 = _
      rw [ih]
      exact read_turn r a.1 k
  rw [← obs n s]
  unfold future
  rw [Function.iterate_succ_apply']
  rfl

def reflected (r : Nat.Primes) (c : Clock) : Clock :=
  fun p => conj ((turn r).symm c p)

theorem reverse_read (r : Nat.Primes) (s : State) (n : ℕ) :
    conj (read r ((turn r).symm (past r s n).1) 0) = read r (reflected r s.1) n := by
  induction n generalizing s with
  | zero =>
    change conj (read r ((turn r).symm s.1) 0) = _
    rw [read_eq, read_eq, Complex.conj_tsum]
    simp only [term, pow_zero, mul_one, map_mul, Complex.conj_ofReal, reflected]
  | succ n ih =>
    change conj (read r ((turn r).symm (past r ((whole r).T.symm s) n).1) 0) = _
    rw [ih, ← read_turn]
    have eq : reflected r ((turn r).symm s.1) = turn r (reflected r s.1) := by
      funext p
      simp [reflected, turn]
    exact congrArg (fun c => read r c n) eq

theorem forward_escape (r : Nat.Primes) {s : State}
    (hc : HasSum (fun p => ‖s.1 p‖ ^ 2) 2) (hi : FiniteStream s.2.incoming) :
    Tendsto (fun n => ‖(future r s n).2.cavity‖ ^ 2) atTop (𝓝 0) ∧
    HasSum (fun n => ‖(future r s (n+1)).2.outgoing 0‖ ^ 2)
      (‖s.2.cavity‖ ^ 2 + ∑' n, ‖s.2.incoming n‖ ^ 2) :=
  stream_escape (P := fun n => (future r s n).2) (future_step r s) hi (excitation r hc)

/-- The inverse dynamics also exports all local energy to infinity.
Only the initial outgoing stream is needed to control that direction. -/
theorem backward_escape (r : Nat.Primes) {s : State}
    (hc : HasSum (fun p => ‖s.1 p‖ ^ 2) 2) (ho : FiniteStream s.2.outgoing) :
    Tendsto (fun n => ‖(past r s n).2.cavity‖ ^ 2) atTop (𝓝 0) ∧
    HasSum (fun n => ‖(past r s (n+1)).2.incoming 0‖ ^ 2)
      (‖s.2.cavity‖ ^ 2 + ∑' n, ‖s.2.outgoing n‖ ^ 2) := by
  let z := fun n => -read r ((turn r).symm (past r s n).1) 0
  have step (n : ℕ) : swap (past r s (n+1)).2 = advance (z n) (swap (past r s n).2) := by
    unfold past
    rw [Function.iterate_succ_apply']
    rfl
  have hr : HasSum (fun p => ‖reflected r s.1 p‖ ^ 2) 2 := by
    simpa [reflected, turn, norm_mul, node_norm] using hc
  apply stream_escape (P := fun n => swap (past r s n).2) step ho
  obtain ⟨b, hb, often⟩ := excitation r hr
  refine ⟨b, hb, fun N => ?_⟩
  obtain ⟨n, hn, hz⟩ := often N
  rw [← reverse_read r s n, Complex.norm_conj] at hz
  exact ⟨n, hn, by simpa only [z, norm_neg] using hz⟩

theorem blank_input (r : Nat.Primes) {s : State} (h : ∀ n, s.2.incoming n = 0) :
    Antitone (fun n => ‖(future r s n).2.cavity‖ ^ 2) :=
  no_inflow (stream_trace (P := fun n => (future r s n).2) (future_step r s)) h

/-- Joint statement for one preparation. At every finite forward time
the total energy is unchanged and the streams remain square-summable.
The cavity tends to zero in both time directions. -/
theorem local_decay (r : Nat.Primes) {s : State} {E : ℝ}
    (hc : HasSum (fun p => ‖s.1 p‖ ^ 2) 2)
    (he : HasSum (fun p => modeEnergy p * ‖s.1 p‖ ^ 2) E) (hp : Admissible s.2) :
    (∀ n, HasSum (fun p => modeEnergy p * ‖(future r s n).1 p‖ ^ 2) E ∧
      Admissible (future r s n).2 ∧ energy r (future r s n) = energy r s) ∧
    Tendsto (fun n => ‖(future r s n).2.cavity‖ ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun n => ‖(past r s n).2.cavity‖ ^ 2) atTop (𝓝 0) := by
  refine ⟨?_, (forward_escape r hc hp.1).1, (backward_escape r hc hp.2).1⟩
  intro n
  induction n with
  | zero => exact ⟨he, hp, rfl⟩
  | succ n ih =>
    obtain ⟨hc', hp', eq⟩ := conserved_energy r (s := future r s n) ih.1 ih.2.1
    have step : future r s (n+1) = (whole r).T (future r s n) :=
      Function.iterate_succ_apply' _ _ _
    rw [step]
    exact ⟨hc', hp', eq.trans ih.2.2⟩

end HilbertSpine.Scattering

#print axioms HilbertSpine.Scattering.read_turn
#print axioms HilbertSpine.Scattering.conserved_energy
#print axioms HilbertSpine.Scattering.future_step
#print axioms HilbertSpine.Scattering.reverse_read
#print axioms HilbertSpine.Scattering.forward_escape
#print axioms HilbertSpine.Scattering.backward_escape
#print axioms HilbertSpine.Scattering.blank_input
#print axioms HilbertSpine.Scattering.local_decay
