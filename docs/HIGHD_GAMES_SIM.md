# High-Dimensional Games Simulation — Learning Dynamics, Resolution Ladder, and Silent Metatime

Companion simulation report for [`rust/highd-games/`](../rust/highd-games/), testing stability, self-opacity, observer resolution ladders, coupled Rock–Paper–Scissors readouts, and reversible internal wholes evolving silently along metatime between registered cuts.

At $(\Gamma, \alpha, \beta) = (-0.7, 0.002, 0.07)$, fixed points fell from 24/24 runs at $N = 2$ to 0/24 at $N = 50$, with intermediate fractions at intervening sizes. At $N = 200$, a longer burn-in recovered fixed points in 2/4 unit-variance runs, while the matched-scale ensemble showed sustained expansion in 24/24 runs in the main window (where a two-action predictor still beat the base rate by 8.0 percentage points).

---

## 1. Classical Bridge (Galla & Farmer 2013)

Tobias Galla & J. Doyne Farmer, *Complex dynamics in learning complicated games*, *PNAS* **110**(4), 1232–1236 (2013), DOI `10.1073/pnas.1109672110` (arXiv:`1109.4250`).

Random payoffs define an ensemble over game structure: for each action pair $(i, j)$, draw independent standard normals $g, h$ and set $A_{ij} = s g$ and $B_{ji} = s[\Gamma g + \sqrt{1 - \Gamma^2}\, h]$, held fixed throughout learning ($\Gamma = -1$: zero-sum; $\Gamma = 1$: common payoff). Deterministic batch experience-weighted attraction updates

$$p^a = \operatorname{softmax}(\beta Q^a), \qquad Q^a_{t+1} = (1 - \alpha) Q^a_t + A p^b_t$$

(and symmetrically for $B$), implemented in centered choice logits $z = \beta Q$ of dimension $2N - 2$. Classical runs use $s = 1$; matched-scale dimension sweeps hold $s / \sqrt{N}$ constant via $s = \sqrt{N / 50}$ (matching $s = 1$ at $N = 50$). All random draws use deterministic SplitMix64 streams.

### Diagnostics

- **Fixed point:** maximum coordinate distance of the last 257 centered logit states from the endpoint $\le 10^{-7}$ and late Lyapunov estimate $\le 5 \times 10^{-4}$ per update.
- **Limit cycle:** nonconstant integer lag $p \ge 2$ whose last three $p$-step blocks agree to $10^{-7}$ with amplitude $\ge 10^{-5}$ and the same late exponent bound.
- **Chaos:** both halves of the post-burn measurement have largest Lyapunov exponent $> 5 \times 10^{-4}$ per update via exact tangent propagation $D\operatorname{softmax}(z)v = p \odot (v - p^\top v)$.
- **Unresolved:** all remaining runs retained in the denominator (slow contraction, mixed-sign exponents, or non-integer-period oscillations).

### Phase boundary at $N = 50$

Fixed-point counts out of 12 seeds per cell ($\beta = 0.07$, 12,000 burn-in, 8,192 measured updates; full 810-run factorial grid in [`rust/highd-games/PHASE_GRID.tsv`](../rust/highd-games/PHASE_GRID.tsv)):

| $\Gamma$ | $\alpha = .0005$ | .002 | .0045 | .006 | .01 | .015 | .03 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| −1 | 0 | 12 | 12 | 12 | 12 | 12 | 12 |
| −.85 | 0 | 0 | 12 | 12 | 12 | 12 | 12 |
| −.7 | 0 | 0 | 9 | 12 | 12 | 12 | 12 |
| −.5 | 0 | 1 | 0 | 7 | 12 | 12 | 12 |
| −.3 | 0 | 1 | 6 | 5 | 11 | 12 | 12 |
| 0 | 0 | 7 | 7 | 6 | 6 | 11 | 12 |
| .5 | 0 | 11 | 11 | 11 | 12 | 10 | 12 |
| 1 | 0 | 11 | 12 | 12 | 12 | 12 | 12 |

---

## 2. Dimension Sweep at Fixed Learning Parameters

24 independent seeds per scaling convention at $(\Gamma, \alpha, \beta) = (-0.7, 0.002, 0.07)$ with pointwise 95% Wilson intervals:

| $N$ | Unit variance fixed (95% CI) | Unit chaos | Matched scale fixed (95% CI) | Matched chaos |
|---:|---:|---:|---:|---:|
| 2 | 24/24 (86–100%) | 0/24 | 24/24 (86–100%) | 0/24 |
| 4 | 18/24 (55–88%) | 1/24 | 23/24 (80–99%) | 0/24 |
| 8 | 9/24 (21–57%) | 4/24 | 19/24 (60–91%) | 0/24 |
| 16 | 6/24 (12–45%) | 13/24 | 9/24 (21–57%) | 1/24 |
| 24 | 3/24 (4–31%) | 18/24 | 3/24 (4–31%) | 4/24 |
| 32 | 0/24 (0–14%) | 20/24 | 1/24 (1–20%) | 17/24 |
| 50 | 0/24 (0–14%) | 24/24 | 0/24 (0–14%) | 24/24 |
| 75 | 0/24 (0–14%) | 20/24 | 0/24 (0–14%) | 24/24 |
| 100 | 0/24 (0–14%) | 17/24 | 0/24 (0–14%) | 24/24 |
| 150 | 0/24 (0–14%) | 0/24 | 0/24 (0–14%) | 24/24 |
| 200 | 0/24 (0–14%) | 0/24 | 0/24 (0–14%) | 24/24 |

With 60,000 burn-in updates on unit-variance runs, the first four seeds gave 0/4 fixed at $N = 150$ and 2/4 fixed at $N = 200$, indicating slow settling at large $N$ under unit variance whereas matched-scale median Lyapunov exponent rises from $0.0028$ at $N = 50$ to $0.0076$ at $N = 150$.

---

## 3. Resolution Ladder

Observers share 4,096 training and 4,096 test draws per player: `r0` (training action mode), `r1` (own last $k = 1..4$ actions), `r2` (joint last $k$ actions), `r3` (top-$m$ attractions or random orthonormal projection $U_m z_t$ of width $m$), and `r4` (full current policy mode). Full table in [`rust/highd-games/RESOLUTION_LADDER.tsv`](../rust/highd-games/RESOLUTION_LADDER.tsv).

Selected percentage-point gains above `r0` (95% percentile bootstrap intervals, 4,000 resamples):

| Regime | $N$ | Runs | `r0` accuracy | `r1` $k=1$ | `r1` $k=2$ | `r2` $k=1$ | Random `r3` $m$, gain | `r4` gain |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|
| fixed point | 2 | 16 | 72.6% | 0.0 [0.0, 0.0] | 0.0 [0.0, 0.0] | 0.0 [0.0, 0.0] | 1 → 0.0 [0.0, 0.0] | 0.0 [0.0, 0.0] |
| fixed point | 50 | 16 | 3.9% | −1.1 [−1.2, −1.0] | −1.4 [−1.5, −1.3] | −1.4 [−1.5, −1.3] | 32 → −0.6 [−0.9, −0.4] | 0.0 [0.0, 0.1] |
| fixed point | 200 | 16 | 1.0% | −0.4 [−0.5, −0.4] | −0.1 [−0.1, 0.0] | −0.1 [−0.1, 0.0] | 128 → 0.0 [−0.1, 0.1] | 0.1 [0.1, 0.1] |
| limit cycle | 50 | 12 | 31.6% | 23.8 [12.5, 36.2] | 50.0 [42.0, 57.3] | 50.1 [42.1, 57.4] | 32 → 3.7 [−5.2, 12.1] | 50.8 [42.8, 58.2] |
| limit cycle | 200 | 12 | 11.5% | 30.6 [25.5, 34.9] | 65.3 [62.4, 68.2] | 65.4 [62.4, 68.3] | 128 → 18.4 [11.1, 24.9] | 68.4 [65.5, 71.1] |
| chaos | 16 | 9 | 26.1% | 21.0 [14.5, 27.7] | 21.9 [16.1, 28.1] | 19.2 [14.1, 24.4] | 8 → −4.2 [−10.6, 1.3] | 33.7 [26.8, 41.0] |
| chaos | 50 | 15 | 13.2% | 7.1 [3.9, 10.5] | 4.7 [1.8, 7.7] | 2.1 [0.0, 4.2] | 32 → −2.7 [−4.8, −0.5] | 20.6 [15.5, 25.6] |
| chaos | 200 | 16 | 2.4% | 15.3 [13.5, 17.2] | 7.1 [5.7, 8.4] | 1.1 [0.9, 1.4] | 128 → 5.9 [5.2, 6.6] | 39.3 [36.3, 42.3] |

---

## 4. Rock–Paper–Scissors Through One Coordinate

Integrating the zero-sum coupled replicator system of Sato, Akiyama & Farmer (2002, *PNAS* **99**, 4748–4751, DOI `10.1073/pnas.032086299`) across 25 initial conditions via a fourth-order symmetric symplectic logit integrator ($t = 1..4000$, step $0.05$):

| Information available to Bob | Mean payoff above Nash (−1/6) |
|:---|---:|
| One best response to the pooled time average | 0.000080 |
| One best response per orbit to its time average | 0.000174 |
| Time slice, with the orbit hidden | 0.061915 |
| Time slice, with the orbit's full policy visible | 0.336349 |
| Current rock probability, 20 bins | 0.215441 |
| Current rock probability, threshold at $1/3$ | 0.203004 |
| Cumulative rock probability, 20 bins | 0.001376 |
| Cumulative rock probability, threshold at $1/3$ | 0.132269 |

The unconditional long-run mixture is near Nash in payoff terms, yet conditioning on a single current-rock bit yields substantial exploitability ($0.203004$), separating long-run marginal fidelity from stepwise variation.

---

## 5. High-Dimensional Reversible Whole and Silent Metatime

Separating internal state from external records (`Unification.Metatime`, `Unification.TimeFromReversibleWhole`, `Whole.CutsVsWhole`): each player holds a unit-sphere state $\psi^p(s) \in \mathbb{C}^D$ evolving reversibly along continuous metatime $s$ under sparse real-symmetric $H^p$ (fourth-order Yoshida unitary splitting; sensitivity check adds Gross–Pitaevskii nonlinearity $\kappa = 0.5$) between discrete registered action cuts $t = 0, 1, \dots$. Five inter-cut metatime schedules (`lock_short`, `lock_long`, `wide_med`, `wide_heavy`, `threshold`) are swept across $D/N = 1..128$ at $N = 3, 8, 32$ (12 seeds per cell; full 120-cell table in [`rust/highd-games/METATIME_LADDER.tsv`](../rust/highd-games/METATIME_LADDER.tsv)).

Selected endpoint rows ($D/N = 1$ vs. $D/N = 128$):

| $N$ | $D/N$ | $D$ | Schedule | $D_{\mathrm{eff}}^{\mathrm{cut}}$ | $H_{\mathrm{marg}}$ (95% CI) | $H_{\mathrm{pc}}$ | `r0` | `r1` gain (pp, 95% CI) | `r3` $m=N$ gain (pp) | `r4` gain (pp) | `sc_reg` |
|---:|---:|---:|:---|---:|:---|---:|---:|:---|:---|:---|---:|
| 3 | 1 | 3 | `lock_short` | 2.2 | 98.3% [97.8, 98.8] | 97.4% | 60.9% | +12.2 [+8.7, +15.8] | +21.0 | +21.0 | +0.83 |
| 3 | 128 | 384 | `wide_heavy` | 202.6 | 98.3% [97.8, 98.8] | 98.5% | 62.3% | −0.2 [−0.4, −0.0] | +0.2 | +19.1 | −0.01 |
| 8 | 1 | 8 | `lock_short` | 4.8 | 97.0% [96.7, 97.3] | 96.8% | 27.9% | +16.7 [+14.5, +18.7] | +34.3 | +34.3 | +0.84 |
| 8 | 128 | 1024 | `lock_short` | 232.3 | 96.1% [95.6, 96.6] | 96.0% | 27.1% | +16.1 [+13.8, +18.6] | +2.2 | +34.2 | +0.59 |
| 8 | 128 | 1024 | `threshold` | 695.5 | 96.3% [95.6, 96.9] | 95.1% | 24.0% | −0.4 [−0.7, −0.0] | +1.8 | +45.4 | +0.02 |
| 32 | 1 | 32 | `lock_short` | 18.8 | 92.2% [91.6, 92.8] | 93.8% | 7.3% | +11.5 [+10.8, +12.1] | +33.0 | +33.0 | +0.68 |
| 32 | 128 | 4096 | `lock_short` | 288.6 | 91.1% [90.6, 91.5] | 92.1% | 6.8% | +11.4 [+10.8, +12.0] | +1.6 | +33.3 | +0.67 |
| 32 | 128 | 4096 | `wide_heavy` | 3041.8 | 92.1% [91.6, 92.5] | 93.4% | 6.5% | −0.0 [−0.0, −0.0] | +1.6 | +33.7 | +0.01 |
| 32 | 128 | 4096 | `threshold` | 3266.1 | 92.1% [91.5, 92.8] | 92.5% | 5.9% | +0.0 [+0.0, +0.1] | +1.2 | +53.8 | −0.03 |

### Key findings and epistemic boundary

- **Model result:** In a deterministic reversible whole on $\mathbb{C}^D$ observed through low-dimensional softmax cuts with unregistered metatime intervals, stationary knowledge of the whole (`H`) and next-cut predictability (`L`) separate in both directions. Large $D/N$ with variable (`wide_heavy`) or state-dependent (`threshold`) silent change yields high marginal fidelity and large explored $D_{\mathrm{eff}}^{\mathrm{cut}}$ alongside vanishing cut-history gain (`r1 ≈ 0`) despite large full-state variation (`r4` up to +53.8 pp). Conversely, short-step lockstep sampling (`lock_short`) keeps `r1` high while contracting $D_{\mathrm{eff}}^{\mathrm{cut}}$ (from 3,266 to 289 at $N = 32, D/N = 128$). Halving the Yoshida step $h = 0.10 \to 0.05 \to 0.025$ reduces energy drift by $\sim 16\times$ per halving ($O(h^4)$) while leaving all `H` and `L` observables invariant.
- **CONJECTURE (biological and cognitive agents):** The simulation does not prove that biological nervous systems evolve unitarily or register actions via linear softmax readouts. Extrapolating this trade-off—between knowing one's long-run character and predicting one's next moment-to-moment action without primitive randomness—to living organisms remains **CONJECTURE** requiring empirical neural and behavioural tests.

---

## 6. Reproduce

```sh
cargo fmt --manifest-path rust/Cargo.toml -p highd-games -- --check
cargo test --manifest-path rust/Cargo.toml -p highd-games --offline --locked --release
cargo clippy --manifest-path rust/Cargo.toml -p highd-games --all-targets --offline --locked -- -D warnings
cargo build --manifest-path rust/Cargo.toml -p highd-games --release --offline --locked

OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 \
  python3 -B rust/highd-games/cross_check.py rust/target/release/highd-games
```

Full NumPy cross-check results and sweep reproduction commands are in [`rust/highd-games/CROSS_CHECK_REPORT.md`](../rust/highd-games/CROSS_CHECK_REPORT.md).
