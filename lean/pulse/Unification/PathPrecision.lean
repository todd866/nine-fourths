import Unification.PathProductDynamics
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Exact observability and finite observation precision

Two actual path tensors can be a unit apart while all their observations over
any prescribed finite horizon are arbitrarily close. The example has one scalar
record, two rank-at-most-one slices, and distinct known rates in `[0, 1]`.
Its rates are `1` and `1 - δ`, and its records are `1` and `(1 - δ)^t`.

The bound `1 - (1 - δ)^t ≤ t * δ` proves a limitation uniform over clustered
rates. For each fixed positive `δ`, the first two exact records distinguish the
states. A common midpoint observation window is compatible with both states
under bounded additive noise, and every decoder of that window makes an error
of at least one half on one state's first hidden coordinate. No claim about
exponential growth with width, physical scaling, or H1 is used. A finite window
of exact real records is not a finite-bit memory.
-/

namespace Unification.PathPrecision

open PulseCycle PathProductGeometry PathProductDynamics

/-- All mass lies in the first hidden slice. -/
def leftTensor : PathTensor ℝ 1 2 1 :=
  fun _ j _ => if j = 0 then 1 else 0

/-- All mass lies in the second hidden slice. -/
def rightTensor : PathTensor ℝ 1 2 1 :=
  fun _ j _ => if j = 1 then 1 else 0

theorem leftTensor_isRealizable : IsRealizable leftTensor := by
  refine ⟨(fun _ j => if j = 0 then 1 else 0), (fun _ _ => 1), ?_⟩
  funext i j k
  simp [pathProducts, leftTensor]

theorem rightTensor_isRealizable : IsRealizable rightTensor := by
  refine ⟨(fun _ j => if j = 1 then 1 else 0), (fun _ _ => 1), ?_⟩
  funext i j k
  simp [pathProducts, rightTensor]

def leftState : RealizableTensor ℝ 1 2 1 :=
  ⟨leftTensor, leftTensor_isRealizable⟩

def rightState : RealizableTensor ℝ 1 2 1 :=
  ⟨rightTensor, rightTensor_isRealizable⟩

/-- Maximum coordinate distance on these two-slice scalar-record states. -/
def hiddenDistance (T U : RealizableTensor ℝ 1 2 1) : ℝ :=
  max |T.val 0 0 0 - U.val 0 0 0| |T.val 0 1 0 - U.val 0 1 0|

theorem hiddenDistance_left_right : hiddenDistance leftState rightState = 1 := by
  norm_num [hiddenDistance, leftState, rightState, leftTensor, rightTensor]

theorem leftState_ne_rightState : leftState ≠ rightState := by
  intro h
  have he := congrArg (fun T : RealizableTensor ℝ 1 2 1 => T.val 0 0 0) h
  norm_num [leftState, rightState, leftTensor, rightTensor] at he

/-- Distinct rates become arbitrarily close as positive `δ` tends to zero. -/
def rates (δ : ℝ) : Fin 2 → ℝ := ![1, 1 - δ]

theorem rates_injective {δ : ℝ} (hδ : 0 < δ) : Function.Injective (rates δ) := by
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · simp [rates] at h
    linarith
  · simp [rates] at h
    linarith
  · rfl

theorem rates_bounds {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∀ j, 0 ≤ rates δ j ∧ rates δ j ≤ 1 := by
  intro j
  fin_cases j
  · norm_num [rates]
  · constructor <;> dsimp [rates] <;> linarith

@[simp] theorem momentRecord_left (δ : ℝ) (t : ℕ) :
    momentRecord (rates δ) t leftTensor = Matrix.of (fun _ _ => (1 : ℝ)) := by
  ext i k
  simp [momentRecord, rates, leftTensor]

@[simp] theorem momentRecord_right (δ : ℝ) (t : ℕ) :
    momentRecord (rates δ) t rightTensor = Matrix.of (fun _ _ => (1 - δ) ^ t) := by
  ext i k
  simp [momentRecord, rates, rightTensor]

/-- The observation error grows at most linearly with elapsed time and rate gap. -/
theorem one_sub_pow_bounds {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (t : ℕ) :
    0 ≤ 1 - (1 - δ) ^ t ∧ 1 - (1 - δ) ^ t ≤ (t : ℝ) * δ := by
  have hpow : (1 - δ) ^ t ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hBernoulli : 1 - (t : ℝ) * δ ≤ (1 - δ) ^ t := by
    simpa only [sub_eq_add_neg, mul_neg] using
      (one_add_mul_le_pow (a := -δ) (by linarith : -2 ≤ -δ) t)
  constructor
  · linarith
  · linarith

theorem record_difference_bounds {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (t : ℕ) :
    0 ≤ momentRecord (rates δ) t leftTensor 0 0 -
      momentRecord (rates δ) t rightTensor 0 0 ∧
    |momentRecord (rates δ) t leftTensor 0 0 -
      momentRecord (rates δ) t rightTensor 0 0| ≤ (t : ℝ) * δ := by
  have h := one_sub_pow_bounds hδ0 hδ1 t
  simp only [momentRecord_left, momentRecord_right, Matrix.of_apply]
  exact ⟨h.1, by rw [abs_of_nonneg h.1]; exact h.2⟩

/-- The formula above is the actual readout along the constrained dynamics. -/
theorem history_difference_bounds {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (t : ℕ) :
    |PulseDynamics.history (realizedStep (rates δ)) realizedContract leftState t 0 0 -
      PulseDynamics.history (realizedStep (rates δ)) realizedContract rightState t 0 0|
      ≤ (t : ℝ) * δ := by
  rw [realized_history_eq_momentRecord, realized_history_eq_momentRecord]
  exact (record_difference_bounds hδ0 hδ1 t).2

theorem exact_records_differ_at_one {δ : ℝ} (hδ : 0 < δ) :
    PulseDynamics.history (realizedStep (rates δ)) realizedContract leftState 1 ≠
      PulseDynamics.history (realizedStep (rates δ)) realizedContract rightState 1 := by
  rw [realized_history_eq_momentRecord, realized_history_eq_momentRecord]
  change momentRecord (rates δ) 1 leftTensor ≠ momentRecord (rates δ) 1 rightTensor
  intro he
  have h := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ => M 0 0) he
  simp only [momentRecord_left, momentRecord_right, Matrix.of_apply, pow_one] at h
  linarith

/-- Every finite observation horizon permits arbitrarily close records of fixed
unit-separated actual states, even with distinct known nonnegative rates at most
one. Their exact next records nevertheless differ. -/
theorem finite_horizon_indistinguishability (H : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ Function.Injective (rates δ) ∧
      (∀ j, 0 ≤ rates δ j ∧ rates δ j ≤ 1) ∧
      hiddenDistance leftState rightState = 1 ∧
      (∀ t : ℕ, t ≤ H →
        |PulseDynamics.history (realizedStep (rates δ)) realizedContract leftState t 0 0 -
          PulseDynamics.history (realizedStep (rates δ)) realizedContract rightState t 0 0| < ε) ∧
      PulseDynamics.history (realizedStep (rates δ)) realizedContract leftState 1 ≠
        PulseDynamics.history (realizedStep (rates δ)) realizedContract rightState 1 := by
  let δ : ℝ := min (1 / 2) (ε / ((H : ℝ) + 1))
  have hden : 0 < (H : ℝ) + 1 := by positivity
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε hden)
  have hδhalf : δ ≤ 1 / 2 := min_le_left _ _
  have hδ1 : δ ≤ 1 := by linarith
  have hδdiv : δ ≤ ε / ((H : ℝ) + 1) := min_le_right _ _
  have hmul : δ * ((H : ℝ) + 1) ≤ ε := (le_div_iff₀ hden).mp hδdiv
  have hH : (H : ℝ) * δ < ε := by nlinarith
  refine ⟨δ, hδ, hδ1, rates_injective hδ, rates_bounds hδ.le hδ1,
    hiddenDistance_left_right, ?_, exact_records_differ_at_one hδ⟩
  intro t ht
  have htH : (t : ℝ) ≤ (H : ℝ) := by exact_mod_cast ht
  exact lt_of_le_of_lt (history_difference_bounds hδ.le hδ1 t)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right htH hδ.le) hH)

/-- No positive observation-separation bound is uniform over all distinct known
rates in `[0,1]`, even after fixing a finite horizon and unit hidden separation.
This does not rule out bounds that depend on a fixed nonzero rate gap. -/
theorem no_uniform_observation_separation (H : ℕ) :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ w : Fin 2 → ℝ, Function.Injective w → (∀ j, 0 ≤ w j ∧ w j ≤ 1) →
        ∀ T U : RealizableTensor ℝ 1 2 1, hiddenDistance T U = 1 →
          ∃ t : ℕ, t ≤ H ∧
            c ≤ |PulseDynamics.history (realizedStep w) realizedContract T t 0 0 -
              PulseDynamics.history (realizedStep w) realizedContract U t 0 0| := by
  rintro ⟨c, hc, hsep⟩
  obtain ⟨δ, _, _, hinj, hbounds, hdist, hclose, _⟩ :=
    finite_horizon_indistinguishability H c hc
  obtain ⟨t, ht, hct⟩ := hsep (rates δ) hinj hbounds leftState rightState hdist
  exact (not_le_of_gt (hclose t ht)) hct

/-- One scalar estimate cannot approximate both zero and one with error strictly
less than one half. -/
theorem scalar_decoder_unit_error (a : ℝ) :
    (1 / 2 : ℝ) ≤ |a - 1| ∨ (1 / 2 : ℝ) ≤ |a| := by
  by_cases h : (1 / 2 : ℝ) ≤ |a - 1|
  · exact Or.inl h
  · right
    have ha : (1 / 2 : ℝ) < a := by
      have hlow := (abs_lt.mp (not_le.mp h)).1
      linarith
    exact ha.le.trans (le_abs_self a)

/-- Operational bounded-noise ambiguity: a single observed window is within the
allowed error of both unit-separated actual states. Every decoder of this same
window has first-coordinate error at least one half for one of them. The rates
and window are chosen before the universal decoder quantifier, so the decoder
may be selected with complete knowledge of these fixed rates. The assertion
concerns bounded additive observation errors, without a quantizer assumption. -/
theorem finite_horizon_bounded_noise_ambiguity (H : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ (δ : ℝ) (z : Fin (H + 1) → ℝ),
      0 < δ ∧ δ ≤ 1 ∧ Function.Injective (rates δ) ∧
      (∀ j, 0 ≤ rates δ j ∧ rates δ j ≤ 1) ∧
      hiddenDistance leftState rightState = 1 ∧
      (∀ t : Fin (H + 1),
        |z t - PulseDynamics.history (realizedStep (rates δ))
          realizedContract leftState t.val 0 0| ≤ η ∧
        |z t - PulseDynamics.history (realizedStep (rates δ))
          realizedContract rightState t.val 0 0| ≤ η) ∧
      (∀ decode : (Fin (H + 1) → ℝ) → ℝ,
        (1 / 2 : ℝ) ≤ |decode z - leftState.val 0 0 0| ∨
        (1 / 2 : ℝ) ≤ |decode z - rightState.val 0 0 0|) ∧
      PulseDynamics.history (realizedStep (rates δ)) realizedContract leftState 1 ≠
        PulseDynamics.history (realizedStep (rates δ)) realizedContract rightState 1 := by
  obtain ⟨δ, hδ0, hδ1, hinj, hbounds, hdist, hclose, hne⟩ :=
    finite_horizon_indistinguishability H (2 * η) (by positivity)
  let l : Fin (H + 1) → ℝ := fun t =>
    PulseDynamics.history (realizedStep (rates δ)) realizedContract leftState t.val 0 0
  let r : Fin (H + 1) → ℝ := fun t =>
    PulseDynamics.history (realizedStep (rates δ)) realizedContract rightState t.val 0 0
  let z : Fin (H + 1) → ℝ := fun t => (l t + r t) / 2
  refine ⟨δ, z, hδ0, hδ1, hinj, hbounds, hdist, ?_, ?_, hne⟩
  · intro t
    have hc : |l t - r t| < 2 * η := hclose t.val (Nat.le_of_lt_succ t.isLt)
    change |(l t + r t) / 2 - l t| ≤ η ∧ |(l t + r t) / 2 - r t| ≤ η
    constructor <;> apply abs_le.mpr <;> constructor <;>
      linarith [(abs_lt.mp hc).1, (abs_lt.mp hc).2]
  · intro decode
    simpa [leftState, rightState, leftTensor, rightTensor] using
      scalar_decoder_unit_error (decode z)

#print axioms leftTensor_isRealizable
#print axioms rightTensor_isRealizable
#print axioms hiddenDistance_left_right
#print axioms rates_injective
#print axioms one_sub_pow_bounds
#print axioms history_difference_bounds
#print axioms exact_records_differ_at_one
#print axioms finite_horizon_indistinguishability
#print axioms no_uniform_observation_separation
#print axioms scalar_decoder_unit_error
#print axioms finite_horizon_bounded_noise_ambiguity

end Unification.PathPrecision
