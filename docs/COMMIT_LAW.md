# The commit law

`Unification/CommitLaw.lean` derives the commit law of *Coherence Time* (BioSystems 263, 105755) from the prime-oscillator model, as an instance of the registration core ([REGISTRATION_CORE.md](REGISTRATION_CORE.md)). Premises are in [ONTOLOGY.md](ONTOLOGY.md).

Three labels are used throughout. **THEOREM**: proved in Lean, with no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. **COMPUTED**: a number from `checks/commit_law_table1.py` (quadrature and Monte Carlo; standard errors quoted). **READING**: an interpretation. No named hypothesis is needed: every statement in the Lean file is unconditional within its model.

## 1. The paper's law, in its own terms

- **Modules and phases.** `M` semi-independent modules with aggregate phases `ψ_1, …, ψ_M`. The paper calls `M` the *coordination depth*.
- **Commit** (Definition 1). At `t*` every module is internally coherent (`r_intra,m ≥ r_thr`), every phase is within `ε/2` of the circular mean (`max_m |ψ_m − ψ̄| ≤ ε/2`), and the alignment persists for a dwell `T_dwell`. The paper's simulations use `T_dwell = 30 ms`.
- **Alignment probability.** `P(A_ε) ≈ p_1(ε, κ)^{M−1}`, with `p_1` the mass of a von Mises(`κ`) window of width `ε` and `κ` fixed by the inter-module coherence `r = I_1(κ)/I_0(κ)`.
- **Proposition 1** (first passage under mixing). For an ergodic Markov process with worst-case total-variation mixing time `τ_mix` and a rare target `A`, `E[T_A] ≈ τ_mix / π(A)`. The paper sets `λ_attempt = 1/τ_mix`.
- **The coherence-time law** (Eq. 4). `τ_coh ≈ λ_attempt^{-1} p_1^{−α(M−1)}`, `α ∈ (0, 1]`, with the effective constraint dimension `d_eff = α(M − 1)` estimated by a participation ratio.
- **Subjective time** (Eq. 13, an ansatz). `τ_subjective ∝ D_eff / Γ_commit`, with `Γ_commit ≈ 1/τ_coh` and `D_eff` the participation-ratio dimension of the dynamics between commits.
- **Table 1.** `τ_coh` for `M = 8, r = 0.75, ε = π/2, λ = 126 s⁻¹, α = 0.7` (base case 39 ms) and six one-parameter variations.

**What the 5 September audit says is wrong.** (1) Proposition 1 does not follow from mixing: a full-process mixing time does not fix the rate of entry to a target (counterexample: a slow independent bit slows mixing by a factor of 69 without changing the entry rate). (2) The participation ratio is not the small-ball exponent of a Gaussian. (3) A mean waiting time is not a minimum interval. (4) The dwell can change the slope in `M`, not only a prefactor. (5) The `k_B T ln 2` reading needs its own model. Numerically, the "narrower ε" row of Table 1 should read about 163 ms, not 105 ms.

## 2. The model

The whole is the prime flow: oscillator `p` at phase `t log p`, where `t` is a label along the history, not a time (`TimeInfiniteD.primeFlow`). An assembly reads a finite cut `s` of `M` oscillators. `reading s x t` is what it reads at label `t` when the whole was in state `x` at label `0`. The model has no coupling: it is the free, reversible whole seen through a cut.

- A **commit** is alignment of the cut held for a dwell `d`. Two acceptance sets: `tube s η p₀` (every oscillator within `η` of oscillator `p₀`, the paper's anchored variant) and `aligned s η` (every oscillator within `η` of some common phase; the paper's circular-mean set lies inside it).
- The **commit count** `commitCount` is the label length in `(0, t]` spent in the acceptance set. It is what a downstream reader registers of the assembly.
- The **inside count** `insideCount` is the number of turns made by the assembly's own `M` oscillators, `t · L / 2π` with `L = Σ_{p∈s} log p`.

Both are `RegistrationCore.TickCount`s on labels `t ≥ 0`.

## 3. What is proved

| Statement | Lean | Status |
| --- | --- | --- |
| The whole's Haar measure, read through the cut, is the product of the uniform circle measures | `map_proj_primeHaar` | THEOREM |
| `μ(tube η) = min(1, η/π)^{M−1}` exactly | `cutHaar_tube` | THEOREM |
| `min(1, η/π)^{M−1} ≤ μ(aligned η) ≤ min(1, 2η/π)^{M−1}` | `cutHaar_aligned` | THEOREM |
| From every state of the whole, the long-run fraction of label spent in a closed set is at most its Haar measure; in an open set, at least its Haar measure | `occupation_upper`, `occupation_lower` | THEOREM |
| **Rate law.** For `η > 0` the fraction of label spent aligned with `p₀` converges to `min(1, η/π)^{M−1}` | `tube_rate` | THEOREM |
| The same for alignment to a common phase, between the two bounds | `aligned_rate` | THEOREM |
| A record of commits held for `d` on disjoint stretches in `(0, T]` has at most `occupation/d` entries | `commits_le_occupation` | THEOREM |
| **Wait law.** Long-run commits per unit label `≤ min(1, 2η/π)^{M−1} / d`, so the mean label between commits is at least `d / min(1, 2η/π)^{M−1}` | `aligned_commit_rate`, `commit_rate_upper` | THEOREM |
| Inside and commit counts are both unending; they share no clock; on a commit-free stretch the commit count stops while the inside count advances by `(b − a) L / 2π`; inside count / commit count → `(L/2π) / (η/π)^{M−1}` | `commit_two_clocks`, `between_commits`, `exists_commit_free`, `inside_per_commit` | THEOREM |
| **Threshold commits** (`SharedEvent`). For `θ` in the window `(M−1)²/M < θ ≤ M`, where the port registers the full aligned population and no proper subset, every reading with `‖Σ e^{iψ}‖²/M ≥ θ` is aligned within `arccos(√(θM) − (M−1))` of the phase of the sum, so threshold commits obey the wait law. Conversely, alignment within `η ≤ π/2` passes the threshold `M cos²η` | `threshold_commit_law`, `threshold_subset_aligned`, `aligned_subset_threshold`, `portN_eq` | THEOREM |
| From a definite state the law of the reading is a point mass at every label, singular to Haar measure: no total-variation mixing time exists | `reading_law_singular` | THEOREM |
| A cut of at least `8q` oscillators has a signed unit combination of at least `q` of them with frequency at most `L/2^q`. Its phase moves at most `|t| L/2^q` over label length `t`, and first reaches the antipode only at `π/|freq| ≥ π 2^q / L` | `slow_combination` | THEOREM |
| `μ(aligned η) = M (η/π)^{M−1}` for `η ≤ π/2` (all phases in some arc of length `2η`) | — | Classical; COMPUTED check agrees to 0.4%; not in Lean |

**What the first-visit bound is, and is not.** `TimeInfiniteD.exists_exponential_firstOpposite` bounds the label a slow signed combination needs to reach the antipodal arc from phase zero. That is not the wait for a commit: a commit is a return to alignment, and a slow combination near zero keeps the cut *near* its starting configuration. The bound measures how slowly the cut can decorrelate in some direction (`slow_combination`). For the commit, the right statement is the rate law with the dwell bound. Because the flow is deterministic, it gives a bound on the long-run *mean* interval, not a minimum interval (audit point 3). Sufficiently short stretches between commits are not excluded.

**Why no mixing is needed.** The rate law uses only unique ergodicity of the prime flow (`TimeInfiniteD.primeFlow_uniform_haar`). The flow never mixes in total variation (`reading_law_singular`), and its slowest directions decorrelate only after label `π 2^q / L` with `q = ⌊M/8⌋` (`slow_combination`). The rate of entry into the alignment set is nonetheless fixed by its Haar measure. This is audit point 1 in the model itself: Proposition 1's `τ_mix` is infinite here, and even a decorrelation time taken over all observables grows exponentially in `M`, while the commit statistics need neither.

## 4. Comparison with the paper

**THEOREM-level differences.**

1. *Exponent `M − 1`.* Confirmed for alignment with one oscillator: `μ(tube) = (η/π)^{M−1}` exactly, which is the paper's `p_1^{M−1}` at `κ = 0` (`p_1 = ε/2π = η/π`). For alignment to a common phase, the measure lies between `(η/π)^{M−1}` and `(2η/π)^{M−1}`. The classical exact value for "all in some arc" is `M (η/π)^{M−1}`, which is **`M` times** the anchored value. The paper says that the anchored and mean-phase definitions differ only by `O(1)` constants and that its definition removes the factor `M`. But the mean-phase set is not anchored, and its ratio to the anchored value grows with `M`. COMPUTED (uniform phases, `ε = π/2`): 2.6 at `M = 4`, 3.2 at `M = 6`, 3.7 at `M = 8`, 4.2 at `M = 10`. The exponent is right; the constant is not `O(1)`.
2. *Attempt rate.* The derived law is a statement about the fraction of label committed, `μ(A)`, which is the quantity the paper itself calls, in its words, "the fraction of time spent in committed states" (§2.3). Commits per unit label equal `μ(A) / d̄`, where `d̄` is the mean sojourn in the acceptance set. With a dwell requirement `d`, the rate is at most `μ(A)/d`. So `λ_attempt` must be the inverse mean dwell in the target, not an inverse mixing time. This is the target-specific renewal rate the audit asks for. Under the dwell requirement, the mean interval satisfies `τ ≥ T_dwell / μ(A)`.
3. *α.* With independent oscillators there is no `α`: correlations enter through the stationary measure of the acceptance set, not as an exponent.
4. *Subjective time.* `inside_per_commit` gives inside turns per unit of committed label `= (Σ_p f_p) / μ(A)`, with `f_p = log p / 2π` the oscillator rates. With dwell `d`, commits per label are at most `μ(A)/d`, so inside turns per commit are eventually at least `(Σ_p f_p) d / μ(A)`. This is the paper's `D_eff / Γ_commit` with `D_eff = Σ_p f_p / f̄ = M` (the number of oscillators read, weighted by frequency), times the mean rate `f̄`. The ansatz is reproduced in form. It is corrected in two ways: `D_eff` is a count of modes weighted by frequency, not a participation ratio; and `D_eff` and `Γ_commit` are not independent, because `Γ_commit` falls exponentially in the same `M`.

**COMPUTED: Table 1 recomputed.** Inputs as printed (`α = 0.7` unless stated). "Exact `P`" is the Monte Carlo probability of the paper's own mean-phase set under its own closure (i.i.d. von Mises(`κ`) modules, 4·10⁶ samples, standard error ≤ 2.4·10⁻⁴). The last column is the derived lower bound `T_dwell / P` with the paper's `T_dwell = 30 ms` and its `P = p_1^{0.7(M−1)}`.

| Row | `κ` | `p_1` | printed | paper formula | `α = 1` | exact `P` | `P / p_1^{M−1}` | `1/(λ P)` exact | `30 ms / P` |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Base | 2.369 | 0.7231 | 39 | 38.87 | 76.80 | 0.1186 | 1.15 | 66.95 | 146.9 |
| `M = 6` | 2.369 | 0.7231 | 25 | 24.69 | 40.15 | 0.2260 | 1.14 | 35.12 | 93.3 |
| `M = 10` | 2.369 | 0.7231 | 61 | 61.20 | 146.88 | 0.0621 | 1.15 | 127.74 | 231.3 |
| `r = 0.65` | 1.739 | 0.6331 | 75 | 74.53 | 194.64 | 0.0467 | 1.15 | 169.79 | 281.7 |
| `r = 0.85` | 3.680 | 0.8393 | 19 | 18.72 | 27.05 | 0.3306 | 1.13 | 24.01 | 70.8 |
| `ε = π/3` | 2.369 | 0.5398 | **105** | **162.88** | 594.66 | 0.0162 | 1.21 | 489.85 | 615.7 |
| `λ = 189` | 2.369 | 0.7231 | 26 | 25.91 | 51.20 | 0.1184 | 1.15 | 44.67 | 146.9 |

All times are in milliseconds of the laboratory's clock.

- The audit's figure is confirmed: the `ε = π/3` row is 162.88 ms under the stated formula (`κ = 2.3693`, `p_1 = 0.53975`), and the other six rows agree with the formula to rounding.
- Under the paper's own closure with independent modules, the exact alignment probability is 13–21% above `p_1^{M−1}`. The paper's approximation is good to that accuracy; the larger change is `α`. Set `α = 1` and use the exact `P`: the base case becomes 67 ms, and the `r = 0.85` row 24 ms.
- The dwell test is the sharpest. Every printed value satisfies `τ · P = 1/λ` (7.9 ms at `λ = 126 s⁻¹`). By the wait law, the table is consistent only if the readout's dwell is at most 7.9 ms. With the 30 ms dwell the paper uses in its simulations, the base case cannot be below 147 ms.
- The free prime model itself has `κ = 0`. Its stationary coherence for `M = 8` averages 0.32, and the probability that it reaches `r ≥ 0.75` is 6.6·10⁻³. The paper's `r = 0.75` therefore describes a coupled assembly, not the free whole. With `κ = 0`, the anchored base-case probability is `(1/4)^7 = 6.1·10⁻⁵`. The 30–50 ms window then needs a mean sojourn in the anchored set of about 2–3 µs, so the free model cannot produce it with a millisecond dwell. Within this model, the binding window comes from the coupling that raises `κ`, which the paper fixes by its choice of `r`.

**READING.** In the free flow each relative phase moves at a fixed rate, so a straight passage through a tube of half-width `η` lasts at most `2η / |log p − log p₀|`. The mean sojourn therefore scales like `ε`, and `τ` scales like `ε^{−(M−2)}` rather than the paper's `ε^{−(M−1)}`, because the paper holds `λ_attempt` fixed as `ε` varies. This is a derivation outside Lean. For a coupled assembly the sojourn law has to be measured. It is the cleanest test the paper's own pipeline can run: measure the mean sojourn in the acceptance set directly and check `τ = d̄ / P(A)`.

**READING.** The commit count is what the assembly's readers register of it; the inside count is its oscillators' own turns. Between commits the first stops and the second runs on (`between_commits`), and the two share no clock (`no_shared_clock_commit`). This is premise 6's "a mind between commits", the same structure as `fluid_two_clocks` and `horizon_two_clocks`. The pair is one comparison among many: every reader of the assembly with its own acceptance set keeps its own commit count.

## 5. What a short correction or follow-up note would say

1. **Table 1** (erratum): the `ε = π/3` row is 163 ms, not 105 ms. The sentence claiming that all rows stay within 20–80 ms should be removed. COMPUTED.
2. **Proposition 1** should be replaced. The rate of commits is the stationary measure of the acceptance set divided by the mean sojourn in it (renewal identity); with a dwell `T_dwell`, the mean interval is at least `T_dwell / P(A)`. For a free oscillator assembly this holds from every initial state without mixing: the prime-oscillator model never mixes, and its slowest combinations decorrelate only after a label exponential in `M`. THEOREM (`tube_rate`, `aligned_commit_rate`, `reading_law_singular`, `slow_combination`).
3. **`λ_attempt`** should be defined as the inverse mean sojourn in the acceptance set and measured directly, not taken from the decorrelation of `|z_inter|`. It depends on `ε`. READING, from the free-flow sojourn bound.
4. **Dwell consistency.** Printed values imply a mean dwell of `1/λ = 7.9 ms`. A 30 ms dwell gives at least 147 ms in the base case. The note should state which dwell the binding-window estimate assumes. THEOREM (the bound) plus COMPUTED (the numbers).
5. **The `M − 1` exponent** is exact for anchored alignment. For alignment to a common phase the count gains a prefactor between 1 and `2^{M−1}`; the exact "some arc" value is `M (η/π)^{M−1}` for uniform phases. The remark that the mean-phase definition removes the factor `M` should be withdrawn. THEOREM (bounds) plus classical (exact value).
6. **α and the participation ratio.** Remove the Gaussian small-ball justification (audit point 2). With independent modules `α = 1`, and the exact alignment probability under the von Mises closure is within 13–21% of `p_1^{M−1}`. COMPUTED.
7. **Minimum versus mean.** "Minimum interval" should read "mean interval" or "characteristic interval"; the proved bound concerns the long-run mean (audit point 3). THEOREM.
8. **Subjective time.** `τ_subj ∝ D_eff / Γ_commit` follows from the model when subjective time is read as the assembly's own oscillator turns per commit. `D_eff` is then the frequency-weighted count of modes read, and `Γ_commit` decreases exponentially in the same count. READING on a THEOREM (`inside_per_commit`).
9. **Machine-checked core.** The rate law, the wait law and the inside/outside counts are proved in Lean 4 with Mathlib (this repository, `Unification/CommitLaw.lean`).

## 6. Not done

- The exact value `M (η/π)^{M−1}` for `aligned` and the sojourn bound `2η / |log p − log p₀|` are not formalized.
- Coupling (`κ > 0`) is outside the model. A coupled version needs the stationary measure of a coupled oscillator flow, which is not available in the library.
