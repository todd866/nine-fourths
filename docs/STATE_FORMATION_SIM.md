# State Formation Simulation — Tightness, Complexity, and Monuments

Companion numerical study to [`docs/STATE_FORMATION.md`](STATE_FORMATION.md) and [`Unification/StateFormation/`](../lean/mathlib/Unification/StateFormation/), implemented in [`rust/state-formation/`](../rust/state-formation/).

In this simulation, tightening the legible layer initially raises monument stock and accelerates reservoir depletion. The largest sampled peak occurs at $\tau = 2.0$, and the largest long-run mean occurs at $\tau = 1.5$. A stable boom–bust cycle emerges just above $\tau^* = 5/3$. In records of 512 samples spaced one model time unit apart, joint early-warning detection first reaches 80% at $\tau = 1.56$, a distance of $0.10667$ below the Hopf point.

---

## 1. Model

$C$ is a reservoir representing the activity of individuals. $E$ counts individuals in extracting roles. Tightness $\tau$ scales their per-capita draw through the legible layer (census, tax, money, finance). Total draw is $D = q(C)E$, where $q(C) = \tau a C / (1 + a h C)$.

| Stock | Rate of change |
| --- | --- |
| Complexity $C$ | $r C (1 - C/K) - D$ |
| Individuals in extracting roles $E$ | $e D - m E$ |
| Monument stock $M$ | $f D - \delta M$ |

Parameter values: $r = a = h = 1$, $K = 4$, $e = m = 0.5$, and $f = \delta = 0.25$. Time and stocks are in model units; each deterministic trajectory starts from $(C, E, M) = (4, 0.5, 0)$ with no feedback from $M$ into $C$ or $E$ and no historical calibration. Cf. Rosenzweig (1971, *Science* **171**, 385–387, DOI `10.1126/science.171.3969.385`) and Brander & Taylor (1998, *Am. Econ. Rev.* **88**, 119–138).

---

## 2. Equilibrium and Supercritical Hopf Point

For $\tau \le \tau_{\mathrm{in}} = (m/e)(h + 1/(aK)) = 1.25$, the equilibrium is $(K, 0, 0)$. Above $\tau_{\mathrm{in}}$, coexistence satisfies:

$$C^* = \frac{m}{a(e\tau - mh)}, \qquad D^* = r C^*\left(1 - \frac{C^*}{K}\right), \qquad E^* = \frac{e}{m} D^*, \qquad M^* = \frac{f}{\delta} D^*.$$

The monument eigenvalue is $-\delta$. At coexistence, writing $b = ah$, the $(C, E)$ trace changes sign at $C_H = (K - 1/(ah))/2 = 1.5$, giving

$$\tau^* = \frac{mh}{e}\frac{ahK + 1}{ahK - 1} = \frac{5}{3} \approx 1.6666666666666665.$$

At $\tau^*$, the planar eigenvalues are $\pm i/\sqrt{8}$, with real-part crossing slope $27/80$. The planar cubic first Lyapunov coefficient is $l_1 = -1/40 < 0$ (supercritical Hopf), giving leading-order small-cycle period $2\pi/\omega \approx 17.7715$ and peak-to-trough complexity amplitude $2\sqrt{13.5(\tau - \tau^*)}$ (at $\tau = 1.668$: numerical period $17.778$ and amplitude $0.2680$, vs. leading-order $0.2683$).

---

## 3. Deterministic Sweep

Peak $M$ is measured over $0 \le t \le 256$ using classical RK4 with step $0.02$. Depletion time is the first downward crossing of $C = 2$ in that window. On any stationary or periodic attractor, $\mathrm{mean}(M) = (f/\delta)\,\mathrm{mean}(D)$.

| $\tau$ | $C^*$ | $E^*$ | Planar eigenvalues | Stability | $M(2)$ | Peak $M$ | Mean $M$ & $D$ | Depletion time |
| ---: | ---: | ---: | --- | --- | ---: | ---: | ---: | ---: |
| 0 | 4.0000 | 0.0000 | −0.5000, −1.0000 | Stable | 0.0000 | 0.0000 | 0.0000 | — |
| 1 | 4.0000 | 0.0000 | −0.1000, −1.0000 | Stable | 0.1393 | 0.2100 | 0.0000 | — |
| 1.25 | 4.0000 | 0.0000 | 0, −1.0000 | Critical | 0.1922 | 0.4144 | 0.0000 | — |
| 1.3 | 3.3333 | 0.5556 | −0.0284, −0.6767 | Stable | 0.2040 | 0.5555 | 0.5556 | — |
| 1.4 | 2.5000 | 0.9375 | −0.1786 ± 0.1473i | Stable | 0.2286 | 0.9380 | 0.9375 | — |
| 1.5 | 2.0000 | 1.0000 | −0.0833 ± 0.2764i | Stable | 0.2549 | 1.0322 | 1.0000 | 15.929 |
| 1.6 | 1.6667 | 0.9722 | −0.0260 ± 0.3297i | Stable | 0.2829 | 1.0609 | 0.9722 | 9.078 |
| 1.66 | 1.5152 | 0.9412 | −0.0023 ± 0.3514i | Stable | 0.3006 | 1.0743 | 0.9412 | 7.338 |
| 5/3 | 1.5000 | 0.9375 | ±0.3536i | Critical | 0.3026 | 1.0773 | 0.9375 | 7.188 |
| 1.668 | 1.4970 | 0.9367 | +0.0004 ± 0.3540i | Unstable | 0.3030 | 1.0779 | 0.9354 | 7.159 |
| 1.7 | 1.4286 | 0.9184 | +0.0105 ± 0.3637i | Unstable | 0.3128 | 1.0907 | 0.8878 | 6.525 |
| 2 | 1.0000 | 0.7500 | +0.0625 ± 0.4285i | Unstable | 0.4139 | 1.1263 | 0.6213 | 3.652 |
| 3 | 0.5000 | 0.4375 | +0.0833 ± 0.5336i | Unstable | 0.8503 | 1.0980 | 0.3605 | 1.559 |
| 4 | 0.3333 | 0.3056 | +0.0729 ± 0.5818i | Unstable | 0.9907 | 1.0699 | 0.2628 | 1.006 |

Mature limit-cycle amplitudes and periods above $\tau^*$:

| $\tau$ | $C$ amplitude | $E$ amplitude | $M$ amplitude | Period | Mature cycle peak $M$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1.668 | 0.2680 | 0.0948 | 0.0670 | 17.778 | 0.9692 |
| 1.67 | 0.4228 | 0.1496 | 0.1058 | 17.788 | 0.9860 |
| 1.7 | 1.2962 | 0.4626 | 0.3277 | 17.926 | 1.0602 |
| 1.75 | 1.9423 | 0.7031 | 0.4992 | 18.106 | 1.0957 |
| 1.8 | 2.3271 | 0.8546 | 0.6073 | 18.231 | 1.1104 |
| 2 | 3.0164 | 1.1681 | 0.8258 | 18.436 | 1.1263 |
| 2.5 | 3.4073 | 1.4403 | 0.9869 | 18.887 | 1.1161 |
| 3 | 3.5022 | 1.5501 | 1.0298 | 19.900 | 1.0968 |
| 4 | 3.5762 | 1.6514 | 1.0433 | 22.812 | 1.0641 |

---

## 4. Critical Slowing and Detectability

Linearized around coexistence with $\Delta t = 1$ and independent equiprobable $\pm 10^{-4}$ perturbations to $C$, 512-sample records (burn-in 20 linear return times, 1,024 held-out records per row, empirical 95th-percentile baseline at $\tau = 1.50$: lag-1 cutoff $0.84241$, variance cutoff $4.3569 \times 10^{-8}$) yield:

| $\tau$ | $\tau^* - \tau$ | Linear return | Measured return | Lag-1 | $C$ variance | Lag-1 detected | Variance detected | Both |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1.450 | 0.21667 | 8.03 | 8.03 | 0.75243 | 2.549e−8 | 0.0% | 0.0% | 0.0% |
| 1.500 | 0.16667 | 12.00 | 12.00 | 0.81122 | 3.528e−8 | 5.5% | 5.8% | 4.5% |
| 1.520 | 0.14667 | 14.37 | 14.37 | 0.83155 | 4.116e−8 | 28.1% | 33.9% | 27.3% |
| 1.540 | 0.12667 | 17.51 | 17.51 | 0.85025 | 4.896e−8 | 63.8% | 73.4% | 63.7% |
| 1.560 | 0.10667 | 21.84 | 21.84 | 0.86744 | 5.975e−8 | 89.5% | 95.1% | 89.5% |
| 1.580 | 0.08667 | 28.20 | 28.20 | 0.88325 | 7.561e−8 | 97.9% | 99.5% | 97.9% |
| 1.600 | 0.06667 | 38.40 | 38.40 | 0.89777 | 1.011e−7 | 99.9% | 100.0% | 99.9% |
| 1.640 | 0.02667 | 104.96 | 104.96 | 0.92337 | 2.674e−7 | 100.0% | 100.0% | 100.0% |
| 1.665 | 0.00167 | 1771.56 | 1771.51 | 0.93727 | 4.434e−6 | 100.0% | 100.0% | 100.0% |

---

## 5. Reproduce

```sh
cargo run --manifest-path rust/Cargo.toml --offline --locked --release -p state-formation -- sweep
cargo run --manifest-path rust/Cargo.toml --offline --locked --release -p state-formation -- warnings 20261207
cargo run --manifest-path rust/Cargo.toml --offline --locked --release -p state-formation -- trace 1.7 0.02 2000
```

Independent NumPy verification results are recorded in [`rust/state-formation/CROSS_CHECK_REPORT.md`](../rust/state-formation/CROSS_CHECK_REPORT.md).
