import Unification.PulseDynamics

/-!
# When can a finite record predict all future readings?

A finite lift here means finitely many record classes. The underlying state space
can be arbitrary. No relationship to the dimension of an algebraic variety,
the regularity of a PDE or a physical measurement law is assumed.
-/

namespace Unification.PulseDynamics

variable {S R : Type*}

/-- A refinement distinguishes at least the current reading. Forward invariance
lets its classes evolve autonomously. Only attained classes are counted. -/
def HasFinitePredictiveLift (step : S → S) (observe : S → R) : Prop :=
  ∃ c : Setoid S, c ≤ Setoid.ker observe ∧ ForwardInvariant c step ∧ Finite (Quotient c)

/-- Every predictive refinement maps onto the quotient by complete histories.
If that quotient is finite it supplies a predictive refinement itself. -/
theorem finiteLift_iff_finite_history (step : S → S) (observe : S → R) :
    HasFinitePredictiveLift step observe ↔ Finite (Quotient (historyCode step observe)) := by
  constructor
  · rintro ⟨c, hobs, hstep, hc⟩
    have hle := historyCode_greatest step observe c hobs hstep
    let f : Quotient c → Quotient (historyCode step observe) :=
      Quotient.map id (fun _ _ h => hle h)
    apply Finite.of_surjective f
    intro q
    exact Quotient.inductionOn q (fun x => ⟨Quotient.mk c x, rfl⟩)
  · exact fun h =>
      ⟨_, historyCode_le step observe, historyCode_forwardInvariant step observe, h⟩

namespace ShiftDetector

/-- A reversible shift on the integers, with a single light at the origin. -/
def shift : ℤ ≃ ℤ where
  toFun z := z + 1
  invFun z := z - 1
  left_inv z := by change z + 1 - 1 = z; omega
  right_inv z := by change z - 1 + 1 = z; omega

def light (z : ℤ) : Bool := decide (z = 0)

theorem orbit_shift (z : ℤ) (n : ℕ) : orbit shift z n = z + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [orbit_succ, ih]
    change z + (n : ℤ) + 1 = z + ((n + 1 : ℕ) : ℤ)
    omega

/-- The initial state -n gives a flash at exactly time n, so equality of
future readings forces equality of the initial delays. -/
theorem distinct_delays :
    Function.Injective (fun n : ℕ => Quotient.mk (historyCode shift light) (-(n : ℤ))) := by
  intro n m h
  have he := (historyCode_iff shift light _ _).mp (Quotient.exact h) n
  simp only [orbit_shift, light, neg_add_cancel, decide_true, true_eq_decide_iff] at he
  omega

/-- A two-valued detector of a reversible system can require infinitely
many states for exact prediction at every future time. -/
theorem no_finite_lift : ¬ HasFinitePredictiveLift shift light := by
  intro h
  have hf := (finiteLift_iff_finite_history shift light).mp h
  have : Finite ℕ := Finite.of_injective _ distinct_delays
  exact not_finite ℕ

/-- Every fixed horizon misses two starts whose first split is at its next tick. -/
theorem delayed_split (k : ℕ) :
    ∃ x y, (∀ n ≤ k, history shift light x n = history shift light y n) ∧
      history shift light x (k + 1) ≠ history shift light y (k + 1) := by
  refine ⟨-(k : ℤ) - 1, -(k : ℤ) - 2, ?_, ?_⟩
  · intro n hn
    simp only [history, orbit_shift, light, decide_eq_decide]
    omega
  · have h₁ : -(k : ℤ) - 1 + ((k + 1 : ℕ) : ℤ) = 0 := by omega
    have h₂ : -(k : ℤ) - 2 + ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
    simp only [history, orbit_shift, light, h₁, decide_true, h₂, decide_false, ne_eq,
      Bool.true_eq_false, not_false_eq_true]

/-- On ticks zero through k a record needs k + 2 possible values. Delays
zero through k give different single flashes. The last value stays dark. -/
theorem horizon_lower_bound (k : ℕ) {A : Type*} (encode : ℤ → A)
    (predict : A → ℕ → Bool)
    (correct : ∀ z n, n ≤ k → predict (encode z) n = history shift light z n) :
    Function.Injective (fun i : Fin (k + 2) => encode (-(i.val : ℤ))) := by
  intro i j he
  change encode (-(i.val : ℤ)) = encode (-(j.val : ℤ)) at he
  have agree : ∀ n ≤ k, history shift light (-(i.val : ℤ)) n =
      history shift light (-(j.val : ℤ)) n := by
    intro n hn
    rw [← correct _ _ hn, ← correct _ _ hn, he]
  apply Fin.ext
  by_cases hi : i.val ≤ k
  · have h := agree i.val hi
    simp only [history, orbit_shift, light, neg_add_cancel, decide_true,
      true_eq_decide_iff] at h
    omega
  by_cases hj : j.val ≤ k
  · have h := (agree j.val hj).symm
    simp only [history, orbit_shift, light, neg_add_cancel, decide_true,
      true_eq_decide_iff] at h
    omega
  omega

/-- Record the time of the flash or a sentinel for no flash within the
horizon. This encodes the whole initial state only up to its readings. -/
def delayCode (k : ℕ) (z : ℤ) : Fin (k + 2) :=
  ⟨if z ≤ 0 then min (-z).toNat (k + 1) else k + 1, by split <;> omega⟩

theorem horizon_attained (k : ℕ) (z : ℤ) (n : ℕ) (hn : n ≤ k) :
    decide ((delayCode k z).val = n) = history shift light z n := by
  simp only [history, orbit_shift, light]
  by_cases h : z + (n : ℤ) = 0
  · rw [decide_eq_true h, decide_eq_true_iff]
    change (if z ≤ 0 then min (-z).toNat (k + 1) else k + 1) = n
    split <;> omega
  · rw [decide_eq_false h, decide_eq_false_iff_not]
    change (if z ≤ 0 then min (-z).toNat (k + 1) else k + 1) ≠ n
    split <;> omega

end ShiftDetector
end Unification.PulseDynamics

#print axioms Unification.PulseDynamics.finiteLift_iff_finite_history
#print axioms Unification.PulseDynamics.ShiftDetector.orbit_shift
#print axioms Unification.PulseDynamics.ShiftDetector.distinct_delays
#print axioms Unification.PulseDynamics.ShiftDetector.no_finite_lift
#print axioms Unification.PulseDynamics.ShiftDetector.delayed_split
#print axioms Unification.PulseDynamics.ShiftDetector.horizon_lower_bound
#print axioms Unification.PulseDynamics.ShiftDetector.horizon_attained
