import Unification.FinitePrediction
import Unification.PathRecurrence
import Unification.PathObservationHorizon
import Unification.PathPrecision
import Unification.PredictionBoundary

/-!
# Predictive closure, sharp observation horizons, and precision

This import root connects the generic finite-window criterion to the actual
weighted path pulse. Every fixed set of weights has a finite predictive window,
whose length is bounded by the number of distinct weights. With distinct
weights and nonempty outer dimensions, the exact worst-case prediction window
is the hidden width. The imported oscillator boundary has no finite closure,
and the precision example distinguishes exact identifiability from a recovery
bound uniform over clustered rates. None of these statements uses H1.
-/

namespace Unification.PredictivePulse

open PulseCycle PathProductGeometry PathProductDynamics FinitePrediction PathRecurrence

variable {K : Type*} [Field K] {m n p : ℕ}

/-- The distinct-weight window gives exactly the existing predictive quotient
on actual tensors, including repeated and zero weights. -/
theorem weighted_prefixCode_eq_historyCode (w : Fin n → K) :
    prefixCode (realizedStep w)
      (realizedContract (K := K) (m := m) (n := n) (p := p)) (distinctWeightCount w) =
    PulseDynamics.historyCode (realizedStep w) realizedContract := by
  apply le_antisymm
  · intro T U h
    have hfuture := (first_distinct_records_eq_iff_histories_eq w T.val U.val).mp
      (fun t => by
        have ht := congrFun h t
        simpa only [prefixHistory, realized_history_eq_momentRecord] using ht)
    funext t
    simpa only [realized_history_eq_momentRecord] using hfuture t
  · exact historyCode_le_prefixCode _ _ _

theorem weighted_nextDetermined (w : Fin n → K) :
    NextDetermined (realizedStep w)
      (realizedContract (K := K) (m := m) (n := n) (p := p)) (distinctWeightCount w) :=
  (nextDetermined_iff_historyCode _ _ _).mpr (weighted_prefixCode_eq_historyCode w)

/-- With distinct known weights, `n` records are necessary and sufficient for
a uniformly correct next-record predictor on the entire actual carrier.
The lower bound includes rank-deficient initial records. -/
theorem weighted_nextDetermined_iff (hm : 0 < m) (hp : 0 < p)
    (w : Fin n → K) (hw : Function.Injective w) (k : ℕ) :
    NextDetermined (realizedStep w)
      (realizedContract (K := K) (m := m) (n := n) (p := p)) k ↔ n ≤ k := by
  constructor
  · intro h
    by_contra hnk
    obtain ⟨T, U, hT, hU, hbefore, hat⟩ :=
      PathObservationHorizon.exists_realizable_first_difference hm hp w hw k
        (Nat.lt_of_not_ge hnk)
    have he := h ⟨T, hT⟩ ⟨U, hU⟩ (by
      funext t
      simpa only [prefixHistory, realized_history_eq_momentRecord] using hbefore t.val t.isLt)
    exact hat (by simpa only [realized_history_eq_momentRecord] using he)
  · intro hnk T U h
    have he : T = U :=
      (PathObservationHorizon.first_k_records_injective_iff hm hp w hw k).mpr hnk
        (funext fun t => by
          simpa only [prefixHistory, realized_history_eq_momentRecord] using congrFun h t)
    rw [he]

/-- The sharp bound applies to arbitrary predictors on attained windows,
not only to linear recurrence rules. -/
theorem weighted_exists_predictor_iff (hm : 0 < m) (hp : 0 < p)
    (w : Fin n → K) (hw : Function.Injective w) (k : ℕ) :
    (∃ predict : AttainedWindow (realizedStep w)
        (realizedContract (K := K) (m := m) (n := n) (p := p)) k →
        Matrix (Fin m) (Fin p) K,
      ∀ T, predict ⟨prefixHistory (realizedStep w) realizedContract k T, T, rfl⟩ =
        PulseDynamics.history (realizedStep w) realizedContract T k) ↔ n ≤ k :=
  (exists_predictor_iff _ _ _).trans (weighted_nextDetermined_iff hm hp w hw k)

#print axioms weighted_prefixCode_eq_historyCode
#print axioms weighted_nextDetermined
#print axioms weighted_nextDetermined_iff
#print axioms weighted_exists_predictor_iff

end Unification.PredictivePulse
