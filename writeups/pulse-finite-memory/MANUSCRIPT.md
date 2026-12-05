# Proposed addition: when the record becomes predictive

This text is for a revision or follow-up to the paper submitted on 5 December 2026. It reports the new post-submission Lean results. The formal declarations and their checked hypotheses are mapped in [README.md](README.md).

## Main-text passage

A small record can fail to show a difference that is already present in the whole. The next question is how much history the record needs before it can predict its own next state. This is different from recovering the whole. Two hidden states may remain indistinguishable forever and still have exactly the same predictable future record.

There is an exact criterion. Group states that have produced the same finite window of observations. If one further observation never separates any of these groups, the window already determines the complete future record. It has become a predictive state. If the groups continue to split, the record still needs distinctions supplied by the bulk. The criterion is uniform over the allowed states; it cannot be established from a single trajectory alone.

For the matrix path pulse, the amount of history can be determined exactly in a simple evolution model. Each hidden rank-one slice is multiplied by its own fixed scalar rate. Slices with the same rate stay together in the record: their sum can be recovered, while their individual contributions can remain hidden. One observation per distinct rate is enough to predict the complete future, through an explicit linear recurrence. When all rates are distinct, the hidden width is also the exact worst-case number of observations required. For every shorter window, actual rank-one-slice tensors can have identical records throughout that window and different records at the next step. The construction still works when the hidden width is much larger than either dimension of the record matrix.

Precision supplies a separate boundary. Two hidden scalar-slice states a unit apart can evolve at distinct rates so close together that their records remain within any prescribed tolerance for any prescribed finite observation horizon. Their exact records already differ at the next step. Thus exact recoverability and reliable recovery at a specified precision require different statements and different hypotheses.

The irrational oscillator gives the complementary case. Its finite observation groups split at every length: no fixed finite window becomes a globally sufficient predictive state for the nontrivial arc readout. The pulse spine therefore contains both finite predictive closure and a concrete dynamics with no finite closure. Neither a finite window of exact real numbers nor an infinite exact history is a finite-bit memory assumption.

## Mathematical appendix

### Proposition 1: finite predictive closure

Let `f : S → S` be a deterministic step and `h : S → R` an observation. Define

\[
\Gamma_k(x)=(h(f^t x))_{0\le t<k},\qquad
E_k=\ker\Gamma_k,\qquad
E_\infty=\ker(x\mapsto(h(f^t x))_{t\ge0}).
\]

For every `k ≥ 0`, the following are equivalent: there exists a next-observation predictor on `range Gamma_k`; equal length-`k` windows have equal next observations; `E_k=E_{k+1}`; and `E_k=E_infinity`. For `k>0`, these are also equivalent to forward invariance of `E_k` under `f`.

**Proof.** A predictor exists precisely when the next observation is constant on the fibres of `Gamma_k`. This is exactly `E_k=E_{k+1}`. The condition makes `E_k` forward invariant: the first `k−1` entries of a shifted window are entries of the old window, and the last is the predicted next observation. For positive `k`, `E_k` also respects the current observation, so it is contained in the complete-history relation. The opposite containment always holds. At `k=0`, the next-observation condition says that `h` is constant, which again gives complete-history equality. The other implications follow by restriction. ∎

Lean: `FinitePrediction.exists_predictor_iff`, `nextDetermined_iff_partition_stops`, `nextDetermined_iff_historyCode`, `nextDetermined_iff_forwardInvariant`.

### Proposition 2: observable groups and their recurrence

Work over a field. Let the actual path slices be `T_j=a_j b_j^T`, and let their fixed known scalar evolution factors be `w_j`. Write

\[
M_t(T)=\sum_jw_j^tT_j,
\quad G_\lambda(T)=\sum_{j:w_j=\lambda}T_j,
\quad d=|\operatorname{range}(w)|.
\]

Equality of the first `d` records, equality of all future records, and equality of every `G_lambda` are equivalent. The record satisfies

\[
M_{t+d}=-\sum_{r<d}p_rM_{t+r},
\qquad
\prod_{\lambda\in\operatorname{range}(w)}(z-\lambda)
=z^d+\sum_{r<d}p_rz^r.
\]

For positive outer dimensions, `d` is the minimal order among scalar linear recurrences valid for every entry of every actual tensor history. Under the same dimension condition, complete histories identify every actual tensor exactly when the weights are distinct.

**Proof.** Group the moment sum by equal weight. The resulting `d` distinct weights form an invertible Vandermonde system, so its first `d` moments determine each block sum. Each geometric sequence `lambda^t` satisfies the characteristic recurrence, and finite sums preserve it. Conversely, test a proposed universal recurrence on a realizable tensor with just one nonzero rank-one slice. Every attained weight must be a root of its characteristic polynomial, forcing its degree to be at least `d`. Distinct weights separate every slice. Equal weights permit a nonzero two-slice cancellation that remains invisible at all times. ∎

The block sums can have rank above one; the proof makes no contrary geometric assumption. Zero and repeated weights are included.

Lean: `PathRecurrence.realized_history_eq_iff_aggregateByWeight_eq`, `momentRecord_recurrence`, `distinctWeightCount_le_universal_recurrence_order`, `realized_history_injective_iff`.

### Proposition 3: the sharp uniform observation horizon

Assume `m,p>0` and `n` distinct known weights. On the entire realizable carrier, the first `k` records are injective if and only if `k≥n`. An arbitrary next-record predictor on attained length-`k` windows exists if and only if `k≥n`.

**Proof.** The upper bound is Vandermonde inversion. For `k<n`, choose coefficients `c_j` whose first `n` scalar moments are the coordinate vector supported at `k`. Take the actual slices `T_j=c_j 1_m 1_p^T`, and compare with the zero tensor. The records agree at every time before `k` and disagree at `k`. The same witness defeats both reconstruction and next-record prediction from the shorter window. ∎

This is a worst-case statement over all realizable states. The separate two-record recovery theorem assumes `rank M_0=n`; the delayed-record examples with `k>0` have `M_0=0` and do not satisfy that condition.

Lean: `PathObservationHorizon.first_k_records_injective_iff`, `PredictivePulse.weighted_exists_predictor_iff`.

### Proposition 4: a precision obstruction

For the two actual scalar-slice states `T=(1,0)` and `U=(0,1)`, with rates `(1,1−delta)` and `0<delta≤1`, the hidden maximum-coordinate distance is one, and

\[
0\le M_t(T)-M_t(U)=1-(1-\delta)^t\le t\delta.
\]

For every finite `H` and every `epsilon>0`, distinct rates can therefore be chosen so that the two actual histories differ by less than `epsilon` at every time `0≤t≤H`.

**Proof.** The upper bound is Bernoulli's inequality. Choose
`delta=min(1/2, epsilon/(H+1))`. Then `t delta < epsilon` throughout the horizon. The exact records at time one differ because `delta>0`. ∎

The quantifier is over the allowed rate choices: this rules out a positive observation-separation bound uniform over arbitrarily small rate gaps. It leaves stability bounds depending on a fixed positive gap available. It does not establish a universal exponential dependence on width or identical outputs for every possible quantizer.

For a bounded additive-noise allowance `eta>0`, apply the result with tolerance `2 eta` and take the pointwise midpoint of the two record windows. This single window is within `eta` of both actual histories. Whatever first-coordinate estimate a decoder assigns to it, at least one of its distances from `0` and `1` is at least `1/2`. Thus every decoder has at least that error for one compatible state. The rates and common observation window are fixed before quantifying over the decoder, allowing the rule to depend on those known rates.

Lean: `PathPrecision.history_difference_bounds`, `finite_horizon_indistinguishability`, `no_uniform_observation_separation`, `finite_horizon_bounded_noise_ambiguity`.

### Corollary: the oscillator partitions never close

For an irrational rotation and a nontrivial arc readout, `E_{k+1}` is strictly finer than `E_k` at every finite length. No `E_k` equals the complete-history relation, and no uniformly correct next-record predictor exists on fixed-length attained windows. This follows by applying Proposition 1 to the same-orbit witness pairs already proved by `MetatimeArrow.record_step_not_autonomous`.

Lean: `PredictionBoundary.irrational_prefixCode_strict`, `irrational_prefix_ne_historyCode`, `irrational_no_window_predictor`.

These are statements about the specified dynamics and observations. H1, a physical computational exponent, and a thermodynamic memory-reset premise are not used.
