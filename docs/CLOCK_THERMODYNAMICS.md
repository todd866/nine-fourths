# Work and heat in finite clock records

Two preparations on the same clock Hamiltonian can predict opposite signs for the work of a specified operation. A second example gives a phase record whose entire observed motion is compatible with different rates of heat dissipation. Both conclusions require specifying the accessible operations and the preparation law.

## A work test for the prime-clock gas

Write the energy of label $n$ as $E_0\log n$, with natural logarithms and $E_0>0$. Let $b=E_0/(k_BT)$. The ordinary gas has one state per integer. Two auxiliary systems have respectively two and eight excited states at energy $E_0\log16$, each with a single ground state. The product has 27 auxiliary labels. The full gas therefore has

$$
d(n)=1+10\mathbf1_{16\mid n}+16\mathbf1_{256\mid n}.
$$

The bare-level rule assigns total mass proportional to $n^{-b}$ at each energy. The Gibbs rule on the full apparatus assigns it proportional to $d(n)n^{-b}$. The energy frequencies coincide. Treating the bare-level rule as a physical preparation on the full apparatus makes a work prediction. Computing a trace on a smaller space would be a different operation. [Julia's prime gas](https://doi.org/10.1016/0378-4371(94)90008-6) · Lean derives the 27-label counts in `Unification.TimeRecordWeights`.

Consider levels 16 and 24. The lower has eleven states and the upper has one. On fresh copies, swap each lower state in turn with the upper state, under a drive that begins and ends with the same Hamiltonian. Let $P_L,P_H$ be the level populations and $p_i$ the individual lower populations. The energy drop for swap $i$ is $\Delta E(P_H-p_i)$, with $\Delta E=E_0\log(3/2)$. Averaging equally over the eleven controls gives

$$
\overline W=\Delta E\,(P_H-P_L/11).
$$

Positive work denotes energy delivered by the prepared system to the ideal drive. Preparing fresh copies and running the controls have their own energy balance. The mean requires no knowledge of how the lower population is distributed. It does require controls that distinguish the eleven labels. Aggregate level populations suffice to predict the outcome. Passive states and work extraction by cyclic operations have a standard thermodynamic treatment. [Allahverdyan, Balian and Nieuwenhuizen (2004)](https://doi.org/10.1209/epl/i2004-10101-2)

The following values are **per preparation in the two-sector ensemble** at $b=2$. A 12-state apparatus can implement that ensemble directly. In the full gas the same swaps leave all other levels untouched, so the mean per unselected preparation is multiplied by the probability of occupying either sector.

| Preparation | Upper-level probability within these sectors | Mean work divided by the energy gap |
|---|---:|---:|
| Bare level masses | $4/13$ | $+35/143$ |
| Full microscopic Gibbs law | $4/103$ | $-5/103$ |

The zero-work threshold is $P_H/(P_L+P_H)=1/12$. The bare rule gives positive work for this pair when $(3/2)^b<11$. For **every finite $b>1$** there is a witness in the full gas. Choose a sufficiently large multiple $n$ of 256. The multiplicities at $n,n+1$ are 27 and 1, and $(1+1/n)^b<27$ eventually. This gives the same positive mean. The fixed-pair signs at $b=2$ are in Lean. The all-temperature extension uses the stated limit.

The genuine Gibbs preparation of the dressed gas is itself passive. Its partition function for $\Re s>1$ is $\zeta(s)(1+2\,16^{-s})(1+8\,16^{-s})$. The finite factors give additional zeros at real parts $1/4$ and $3/4$ in its continuation. Passivity constrains which level masses can be prepared in equilibrium on a **specified** Hamiltonian. Both the ordinary and the dressed Hamiltonians admit equilibrium. To select the zeta trace dynamically requires a principle that selects the accessible states or observable algebra.

## What finite-temperature returns can resolve

Replace the scale 16 by $m^4$ and the two excited multiplicities by $m,m^3$, for integer $m\ge2$. The finite multiplier is $P_m(s)=(1+m(m^4)^{-s})(1+m^3(m^4)^{-s})$. Taking absolute values at a zero of each factor fixes the same two real parts, $1/4$ and $3/4$, for every $m$.

For $b>1$, the normalized thermal return is $Z(b+it)/Z(b)$, whose modulus is at most one by the triangle inequality. Here $t=E_0\tau/\hbar$ is the dimensionless form of elapsed physical time $\tau$. Attaching the two auxiliary systems multiplies the ordinary return by $P_m(b+it)/P_m(b)$. The chance that either auxiliary system is excited is at most the sum of its two excitation probabilities, bounded by $m^{-3}+m^{-1}$. Its phase change has magnitude at most two. Hence the absolute change in the full return is at most $2(m^{-3}+m^{-1})$, **uniformly in time and over all $b>1$**. This exhibits two models whose thermal signals can approach one another arbitrarily closely while the additional zero lines persist. Exact analytic data retain more information than a measurement with a fixed absolute error.

## Heat in the degree-15 mixer

On the $30\times30$ preparation grid the two measured phases are $A(x,y)=(2x+3y,-x+6y)\pmod {30}$. The invisible shift $g=(6,16)$ has order 15 and generates the whole kernel. Each of the 60 visible records has exactly 15 preparations. Given a retained record $R$, clearing a hidden label $K$ to a fixed blank decreases joint Shannon entropy by $H(K\mid R)$. The project's single-bath Clausius premise gives $Q_{\rm bath}\ge k_BT H(K\mid R)$ in nats. It gives $k_BT\ln15$ for conditionally uniform hidden labels, and $k_BT\ln5$ when the residue modulo 3 is also retained and the remaining five possibilities are conditionally uniform. These are bounds for an erasure operation. An observer can record the phase with the preparation still present. [Erasure with side information, del Rio et al. (2011)](https://arxiv.org/abs/1009.1630)

To give the same apparatus a kinetic test, let its preparation make translation-invariant continuous-time jumps in the two grid coordinates. Give the hidden jumps $+g,-g$ rates $u,v>0$. Uniform occupation is stationary. The coordinate jumps have distinct visible increments. The hidden jumps leave the record unchanged. Their rates can therefore be changed at fixed visible generator. Starting with the same visible law gives the same law for every visible path, including its waiting times.

At stationarity the extra entropy production rate is $k_B(u-v)\log(u/v)$. For the hidden transitions on a 15-state fiber, the stationary current on one oriented edge conditional on occupying that fiber is $(u-v)/15$. Summing all fifteen edges gives the stated rate. With degenerate jump energies, an isothermal drive, and local detailed balance, $T$ times that rate is power dissipated into the bath. Taking $(u,v)=(5/2,5/2)$ and $(4,1)$ in the same inverse-time units gives the same total hidden event rate, identical visible path laws, and additional dissipated powers of zero and $3\ln4\,k_BT$ per unit time. A bias requires a drive. These rates specify a model for the preparation dynamics. Measuring the electronic mixer's heat would require its actual drive, loss and bath parameters. [Esposito (2012)](https://doi.org/10.1103/PhysRevE.85.041125)

## What makes a tick directional

Add a second counter to the same apparatus. It resolves each hidden forward or backward step. Starting at zero, it emits one tick when the running total first reaches $+15$ or $-15$ and records the sign. Each outcome completes a full hidden circuit. Visible coordinate jumps can occur during the interval. The measured phase then equals the phase produced by those visible jumps alone. One hidden forward step followed by one backward step leaves the counter at zero.

Write $p=u/(u+v)$ and $q=v/(u+v)$. Flip the sign of every step in any forward exit path. This gives a backward exit path of the same length, and flipping again recovers the original path. The forward path took exactly fifteen more forward steps than backward steps, so its probability divided by its partner's probability is $(p/q)^{15}$. The same ratio holds after summing the paths at each length. The walk exits almost surely for positive rates: in any block of thirty steps, thirty forward steps alone guarantee an exit from anywhere in the interior, with probability $p^{30}>0$.

Let $\epsilon$ be the probability of a backward tick when $u>v$. Under local detailed balance, each net forward step exports heat $k_BT\log(u/v)$ to the bath. The measured direction and the hidden-current heat then satisfy

$$
\frac{1-\epsilon}{\epsilon}=(u/v)^{15},\qquad
Q_+=k_BT\log\frac{1-\epsilon}{\epsilon},\qquad
\mathbb E Q=(1-2\epsilon)Q_+ .
$$

At 95% forward ticks the model delivers $k_BT\log19$ on a forward tick, absorbs that amount on a backward tick, and delivers $0.9\,k_BT\log19\simeq2.65\,k_BT$ on average. These are the heat flows from the hidden drive. A physical second counter can incur its own operating and reset costs. Scaling both rates by a common factor changes the clock speed while preserving the direction odds and heat per tick. Thus directional reliability and elapsed-time precision are distinct quantities. The direction relation is the homogeneous-ring case of the generalized Haldane relation. The mixer supplies two specified sensors of the same dynamics, only one of which detects the completed turn. [Qian and Xie (2006)](https://arxiv.org/abs/cond-mat/0507659)

The signed completion record also recovers the entire entropy production rate of this hidden ring. If $\tau$ is the time to the first completion, its mean obeys $(u-v)\mathbb E\tau=15(1-2\epsilon)$. To see this, the expected net count at the stopping step equals $(p-q)$ times the expected number of steps by the iid increment identity at a finite-mean stopping time. The independent exponential holding times have mean $1/(u+v)$. The thirty-step exit bound above guarantees finite mean. Dividing the mean heat per completion by $\mathbb E\tau$ therefore gives $k_BT(u-v)\log(u/v)$, exactly the hidden dissipated power. Backtracking cancels from the signed heat accounting. At a finite observation time the unfinished circuit contributes at most $14 k_BT|\log(u/v)|$ of unreported heat, since its signed displacement lies between −14 and +14. A sparse record of completed turns, with their signs and elapsed time, is sufficient for that observable in this model.

The same distinction between dynamics and the measured operation applies to the fluid reduction. An exact computation $f(x)$ can be embedded in the reversible update $(x,z)\mapsto(x,z+f(x))$ on an additive register. Subtraction at fixed $x$ inverts it. A lower bound on arithmetic operations therefore needs a further physical premise about memory reuse, driving or accuracy to yield a heat bound.

## Reproduction

From the repository root run the two Python programs below. Both use the standard library and explicit checks that remain active with optimization.

```sh
python3 -O checks/clock_swap_work.py
python3 -O checks/clock_thermodynamics.py
```

In the public export, run the same programs from `checks/`. The table names the modules in `lean/mathlib/Unification/` in the authoring repository and `lean/mathlib/Unification/` in the public export.

The Lean modules are in the top-level Unification import. From within the formal-mathlib project, run `lake build Unification` with the pinned toolchain. The heat and work figures above are model predictions.

| Module | Scope of the Lean proof |
|---|---|
| `ClockPassivity` | Work computed from before-and-after energies, its exact mean, the multiplicities from the 27-label model, and the signs for two explicit pairs of levels. |
| `ClockThermalResolution` | Twice the excitation probability bounds the change for any unit phase. The family estimate gives $4/m$ uniformly for $b\ge1$. Multiplication by a baseline return of modulus at most one preserves the bound. The zero lines for general $m$ follow by the elementary calculation above. |
| `ClockFiberReset` | The conditional Clausius bound, its specialization to uniformly occupied sectors, and the effect of retaining a residue. |
| `ClockMixerReset` | An explicit bijection identifies the 60 records and 15 sectors of the original winding matrix. Resetting the sector preserves both measured phases and gives the stated bound on the raw uniform grid. |
| `ClockHiddenCurrent` | The invisible walk exhausts each fiber. The uniform distribution is stationary, the summed current times affinity gives the entropy-production rate, and any positive target rate is possible at fixed nonzero affinity. The kinetic checker independently aggregates every transition on all 900 preparations and compares the full projected generators. |
| `ClockTickDirection` | Sign reflection for finite first-exit paths and the forward/backward path-weight ratio. The almost-sure exit argument and conversion to physical heat use the probability and bath assumptions above. |
