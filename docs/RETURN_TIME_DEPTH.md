# Return time and the depth of the hidden part

Status: text derivation, not refereed, no Lean.

Revised 4 Dec 2026 after referee review (REVIEW_RETURN_TIME_DEPTH.md).

`Unification.ShadowLeak.finite_whole_shadow_recurrence` shows that a linear isometry of a finite-dimensional space has, for every continuous linear readout, arbitrarily late discrete times at which the squared norm of the readout lies within $\varepsilon$ of its initial value. The argument is compactness of the orbit: it produces no estimate of the time. The readout is returnable in principle, at a time that grows with depth, on the arithmetic bath of §2: $\omega_k = kB/N$ with $B > 0$ fixed as $N$ grows. On the equal-frequency bath of Proposition 3.5 the joint phase returns at $(2\pi-\varepsilon)/|\omega|$ and the shadow energy by $\pi/\omega$, with no $N$ in either time. This note derives those bounds. The derivations are self-contained. Lamb (1900) and Ford, Kac and Mazur (1965) are cited only as the library’s references for an infinite hidden part.

Depth is the number $N$ of oscillators. The formulas of §1 set $L = N^{-1/2}\sum_{k=1}^N q_k$ and $q_k(0) = N^{-1/2}\rho$ for every $k$, and depth in Theorems 2.1, 2.4 and 2.5 is this $N$. The vector field is an orthogonal sum of free plane rotations, so the energy in each plane is constant. $S(t) = L(U(t)x)^2$ is a legitimate `ShadowLeak` readout, a coherent sum of free quadratures. It is a different observable from the coupled shadow $|a_0|^2$ in `BathLeak`. The shared scale is $2\pi/\Delta\omega$, once the participating frequencies differ by $\Delta\omega$.

## 1. The bath

Let $N \ge 1$ and let $\omega_1,\ldots,\omega_N$ be real frequencies. The phase space is $\mathbb{R}^{2N}$ with coordinates $(q_k,p_k)$. The flow $U(t)$ rotates the $k$-th plane by the angle $\omega_k t$:

$$
q_k(t) = q_k\cos(\omega_k t) + p_k\sin(\omega_k t),
\qquad
p_k(t) = -q_k\sin(\omega_k t) + p_k\cos(\omega_k t).
$$

Each plane rotation is orthogonal, so $U(t)$ is an orthogonal linear map and $\|U(t)z\| = \|z\|$. In particular $U(t)$ is a linear isometry in the sense of `ShadowLeak`. The time-$\tau$ map $U(\tau)$ is the discrete isometry to which that file applies.

Write $\|\varphi\|$ for the distance from a real number $\varphi$ to $2\pi\mathbb{Z}$, taken in $[0,\pi]$. The joint phase at time $t$ is within $\varepsilon$ when $\|\omega_k t\| \le \varepsilon$ for every $k$.

The tagged readout is the unit-weight sum of the scaled positions,

$$
L(z) = N^{-1/2}\sum_{k=1}^N q_k.
$$

For the initial state $x$ with $q_k(0) = N^{-1/2}\rho$, $p_k(0) = 0$ and $\rho \ne 0$,

$$
L(U(t)x) = \rho\, f(t),
\qquad
f(t) = \frac1N\sum_{k=1}^N \cos(\omega_k t).
$$

The shadow energy in the sense of `ShadowLeak` is $S(t) = L(U(t)x)^2$, so $S(0) = \rho^2$ and the normalised shadow energy is $E(t) = S(t)/S(0) = f(t)^2$. An $\eta$-return of this shadow is a time at which $|E(t) - 1| \le \eta$. Since $E(t) \le 1$, that is the same as $E(t) \ge 1-\eta$.

A full-state return controls every readout at once. The linear form $L$ has operator norm $1$, and

$$
\bigl|S(t) - S(0)\bigr|
  = \bigl|L(U(t)x) - L(x)\bigr|\,\bigl|L(U(t)x) + L(x)\bigr|
  \le \delta\,(\delta + 2|\rho|)
$$

whenever $\|U(t)x - x\| \le \delta$. Thus a sufficiently close return of the whole state is an $\eta$-return of the shadow. The converse is a separate theorem and needs hypotheses; a single scalar can move a long way while the hidden phases have not jointly returned.

Throughout, an arithmetic bath of bandwidth $B > 0$ means

$$
\omega_k = k\,\Delta\omega,
\qquad
\Delta\omega = B/N,
\qquad
k = 1,\ldots,N.
$$

The frequencies run from $B/N$ to $B$. The fastest frequency is $\|\omega\|_\infty = B$. Equal spacing is a hypothesis on the spectrum. The header of `BathLeak.lean` says that for uniform coupling the eigenvalues of `starBath` are not exactly equally spaced. The header of `ShadowLeak.lean` only names the scale $2\pi/\Delta\omega$. It is not a claim about the dispersion relation in Ford, Kac and Mazur.

`Unification.Scale.Hierarchy` measures frequency in cycles per unit time. In those units the frequencies here are $\omega_k/(2\pi)$. `Hierarchy.common_period_iff_rational_ratios` says a finite family has a common period if and only if every frequency ratio is rational, and `Hierarchy.no_return_of_irrational_ratio` says one irrational ratio rules out a common period. The arithmetic bath has rational ratios. Sections 2 and 3 give the times.

## 2. Arithmetic spectrum

The common period is read off the fundamental step $\Delta\omega$.

**Theorem 2.1 (exact return).** Let $t > 0$. Then $U(t) = \mathrm{Id}$ if and only if $t$ is an integer multiple of $2\pi/\Delta\omega = 2\pi N/B$. Every such $t$ satisfies

$$
t \ge \frac{2\pi}{B}\, N.
$$

**Proof.** The rotation by $\omega_k t$ is the identity if and only if $\omega_k t \in 2\pi\mathbb{Z}$. For $k = 1$ this says $\Delta\omega\, t = 2\pi m$ for some positive integer $m$, so $t = 2\pi m/\Delta\omega$. For $k \ge 2$, $\omega_k t = k\Delta\omega\, t = 2\pi k m \in 2\pi\mathbb{Z}$. The least positive value is $m = 1$. $\square$

The same period is a return of the shadow energy, and for $N \ge 2$ no earlier time returns $E$ exactly to $1$.

**Lemma 2.2 (cosine sum).** If $\sin(\theta/2) \ne 0$, then

$$
\sum_{k=1}^N \cos(k\theta)
  = \frac{\sin((N+\tfrac12)\theta) - \sin(\theta/2)}{2\sin(\theta/2)},
$$

and the absolute value of the sum is at most $1/|\sin(\theta/2)|$.

**Proof.** The product identity $2\sin(\theta/2)\cos(k\theta) = \sin((k+\tfrac12)\theta) - \sin((k-\tfrac12)\theta)$ telescopes:

$$
2\sin(\theta/2)\sum_{k=1}^N \cos(k\theta)
  = \sin((N+\tfrac12)\theta) - \sin(\theta/2).
$$

The numerator has absolute value at most $2$. $\square$

**Proposition 2.3 (exact shadow return).** On the arithmetic bath with $N \ge 2$, $E(t) = 1$ if and only if $t \in (2\pi N/B)\mathbb{Z}$. Every positive time with $E(t) = 1$ satisfies $t \ge (2\pi/B)\, N$.

**Proof.** $E(t) = 1$ means $|f(t)| = 1$. An average of $N$ numbers in $[-1,1]$ has absolute value $1$ only if every term equals $1$, or every term equals $-1$.

If $\cos(k\theta) = 1$ for all $k$, with $\theta = \Delta\omega\, t$, then $\theta \in 2\pi\mathbb{Z}$, so $t \in (2\pi/\Delta\omega)\mathbb{Z}$.

If $\cos(k\theta) = -1$ for all $k$, then $\theta = (2a+1)\pi$ for some integer $a$, so $2\theta \in 2\pi\mathbb{Z}$ and $\cos(2\theta) = 1$. For $N \ge 2$ the $k = 2$ term is $1$, not $-1$.

Theorem 2.1 gives the bound. $\square$

For $N = 1$, $E(t) = \cos^2(Bt)$ equals $1$ at every integer multiple of $\pi/B$, including the half-period. The hypothesis $N \ge 2$ in Proposition 2.3 is the statement that the second harmonic blocks that channel.

Joint phase returns obey a linear bound for every tolerance up to a right angle. The constant is sharp.

**Theorem 2.4 (phase $\varepsilon$-return).** Let $0 < \varepsilon \le \pi/2$ and let $\theta = \Delta\omega\, t$ with $t \ge 0$. If $\|k\theta\| \le \varepsilon$ for every $k = 1,\ldots,N$, then there exist an integer $m \ge 0$ and a real $\delta$ with $|\delta| \le \varepsilon/N$ such that $\theta = 2\pi m + \delta$. Hence either

$$
t \le \frac{\varepsilon}{B}
\qquad\text{or}\qquad
t \ge \frac{2\pi N - \varepsilon}{B}.
$$

In particular, every such $t$ with $t > \varepsilon/B$ satisfies

$$
t \ge \frac{2\pi N - \varepsilon}{B} \ge \frac{3\pi}{2B}\, N.
$$

The second inequality is equality at $N = 1$, $\varepsilon = \pi/2$: the single phase returns at angle $3\pi/2$. For every $N$, the time $(2\pi N - \varepsilon)/B$ itself satisfies $\|k\theta\| \le \varepsilon$, because $\theta = 2\pi - \varepsilon/N$ and $\|k\theta\| = k\varepsilon/N \le \varepsilon$. The bound is attained.

**Proof.** The case $k = 1$ gives $\|\theta\| \le \varepsilon$. Since $\varepsilon \le \pi/2 < \pi$, there is a unique integer $m$ and a unique $\delta$ with $|\delta| \le \varepsilon$ and $\theta = 2\pi m + \delta$. Non-negativity of $\theta$ forces $m \ge 0$. Then $\|k\delta\| = \|k\theta\| \le \varepsilon$.

The claim $|\delta| \le \varepsilon/N$ is unchanged by replacing $\delta$ with $-\delta$, so take $\delta > \varepsilon/N$ and derive a contradiction. Let $k$ be the smallest integer with $k\delta > \varepsilon$. Then $k \ge 2$, $(k-1)\delta \le \varepsilon$, and $k \le N$ because $N\delta > \varepsilon$. Therefore

$$
k\delta \le (k-1)\delta + \delta \le 2\varepsilon \le \pi.
$$

So $\varepsilon < k\delta \le \pi$, which means $\|k\delta\| = k\delta > \varepsilon$, against the hypothesis. Thus $|\delta| \le \varepsilon/N$.

If $m = 0$, then $0 \le \theta \le \varepsilon/N$, so $0 \le t \le (\varepsilon/N)/\Delta\omega = \varepsilon/B$.

If $m \ge 1$, then $\theta \ge 2\pi - \varepsilon/N$, so

$$
t \ge \frac{2\pi - \varepsilon/N}{\Delta\omega} = \frac{2\pi N - \varepsilon}{B}.
$$

For the comparison with $(3\pi/(2B))N$, the inequality $2\pi N - \varepsilon \ge 2\pi N - \pi/2$ and

$$
2\pi N - \frac\pi2 - \frac{3\pi}{2} N = \frac\pi2(N-1) \ge 0
$$

for $N \ge 1$ give $t \ge (3\pi/(2B))N$ whenever $t$ is in the second branch. $\square$

The shadow energy of the arithmetic bath inherits the same linear constant, for a fixed relative tolerance, once $N \ge 2$.

**Theorem 2.5 (shadow $\eta$-return on the arithmetic bath).** Let $N \ge 2$ and $0 < \eta \le 1/2$, and set $\beta = \sqrt{1-\eta}$. If $|E(t) - 1| \le \eta$, then either

$$
t \le \frac{2N}{B}\arcsin\Bigl(\frac{1}{N\beta}\Bigr)
\qquad\text{or}\qquad
t \ge \frac{2N}{B}\Bigl(\pi - \arcsin\Bigl(\frac{1}{N\beta}\Bigr)\Bigr).
$$

On $[0,1]$, $\arcsin v \le (\pi/2)\,v$, so the first branch is at most $\pi/(B\beta) \le \pi\sqrt{2}/B$. Since $N\beta \ge \sqrt{2}$, one has $\arcsin\bigl(1/(N\beta)\bigr) \le \pi/4$, and the second branch is at least $(3\pi/(2B))\,N$. Every shadow $\eta$-return with $t > \pi/(B\beta)$ therefore satisfies $t \ge (3\pi/(2B))\, N$.

**Proof.** $|E-1| \le \eta \le 1/2$ means $|f(t)| \ge \beta$. Since $\eta \le 1/2$, one has $\beta \ge \sqrt{1/2}$ and, with $N \ge 2$,

$$
N\beta \ge \sqrt2, \qquad u := \frac1{N\beta} \le \frac1{\sqrt2}.
$$

In particular $\beta > 1/2 \ge 1/N$. At $\theta = \pi$ the sum $\sum_{k=1}^N (-1)^k$ has absolute value $0$ or $1$, so $|f| \le 1/N < \beta$. The half-period is outside this tolerance.

If $\sin(\theta/2) = 0$, then $\theta \in 2\pi\mathbb{Z}$ and $t$ is a multiple of $2\pi N/B$, which lies in the second branch when it is positive and in the first branch otherwise. Otherwise Lemma 2.2 gives $|f(t)| \le 1/(N|\sin(\theta/2)|)$. Combined with $|f| \ge \beta$,

$$
\bigl|\sin(\theta/2)\bigr| \le u.
$$

Let $\psi = \theta/2$ and let $d = \mathrm{dist}(\psi, \pi\mathbb{Z}) \in [0,\pi/2]$. Then $|\sin\psi| = \sin d$. The sine function is increasing on $[0,\pi/2]$, so $d \le \arcsin u$. Writing $\psi = \ell\pi + \delta_0$ with $|\delta_0| = d$ gives $\theta = 2\ell\pi + 2\delta_0$. Since $|2\delta_0| \le 2\arcsin u \le \pi/2 < \pi$, one has $\|\theta\| = |2\delta_0| \le 2\arcsin u$.

Thus there is an integer $m$ and a real $\delta$ with $|\delta| \le 2\arcsin u$ and $\theta = 2\pi m + \delta$. If $m \le 0$, then $\theta \le \delta \le 2\arcsin u$, so

$$
t \le \frac{2N}{B}\arcsin\Bigl(\frac{1}{N\beta}\Bigr).
$$

If $m \ge 1$, then $\theta \ge 2\pi - 2\arcsin u$, so

$$
t \ge \frac{2N}{B}\Bigl(\pi - \arcsin\Bigl(\frac{1}{N\beta}\Bigr)\Bigr).
$$

On $[0,1]$, $\arcsin v \le (\pi/2)\,v$, because $\arcsin$ is convex, vanishes at $0$, and equals $\pi/2$ at $1$. The first branch is therefore at most

$$
\frac{2N}{B}\cdot\frac{\pi}{2}\cdot\frac{1}{N\beta} = \frac{\pi}{B\beta}.
$$

Since $\beta \ge 1/\sqrt{2}$, this is at most $\pi\sqrt{2}/B$. Since $u \le 1/\sqrt{2}$ and $\arcsin(1/\sqrt{2}) = \pi/4$, the second branch is at least $(2N/B)(\pi-\pi/4) = (3\pi/(2B))\,N$. $\qed$

The threshold $\eta = 1/2$ is part of the hypothesis. On $N = 2$, the quarter-period $\theta = \pi/2$ has $f = -1/2$ and $E = 1/4$, so $|E-1| = 3/4 > 1/2$. A tolerance as loose as $\eta = 3/4$ counts that quarter-period, and the constant $3\pi/(2B)$ fails there. For $N = 1$ the half-period is an exact return of $E$, and Theorem 2.5 does not apply.

## 3. Incommensurate frequencies

Section 2 used rational ratios. If some ratio is irrational, `Hierarchy.no_return_of_irrational_ratio` says there is no exact common period. An $\varepsilon$-return of the joint phase can still occur. How late it is depends on the approximation properties of the frequency vector. The box count on the $N$-torus is $\lceil 2\pi/\varepsilon\rceil^N$. That count is an upper bound on a discrete return step for every frequency vector. A matching lower bound holds only under a Diophantine hypothesis. Equal frequencies are the counterexample: the joint return time stays the one-oscillator time, however large $N$ is.

### 3.1. Discrete isometry

Fix a step $\tau > 0$ and set $\beta_k = \omega_k \tau/(2\pi)$, the number of turns the $k$-th plane advances in one application of $U(\tau)$. For an integer $q \ge 1$ the phase after $q$ steps satisfies $\|\omega_k q\tau\| = 2\pi\,\mathrm{dist}(q\beta_k, \mathbb{Z})$.

**Theorem 3.1 (box upper bound).** Let $0 < \varepsilon \le \pi$ and $n = \lceil 2\pi/\varepsilon\rceil$. For every $\beta \in \mathbb{R}^N$ there is an integer $q$ with $1 \le q \le n^N$ such that

$$
\max_k \mathrm{dist}(q\beta_k, \mathbb{Z}) < \frac1n.
$$

The corresponding physical time $q\tau$ has every phase strictly inside $\varepsilon$, and $q\tau \le \lceil 2\pi/\varepsilon\rceil^N \,\tau$.

**Proof.** Since $\varepsilon \le \pi$, one has $n \ge 2$. Consider the $n^N+1$ points $x_j \in [0,1)^N$, $j = 0,\ldots,n^N$, whose $k$-th coordinate is the fractional part of $j\beta_k$. Partition $[0,1)^N$ into $n^N$ half-open cubes of side $1/n$. Two indices $0 \le i < j \le n^N$ fall in one cube. Their difference $q = j-i$ lies in $\{1,\ldots,n^N\}$. On each coordinate the two fractional parts differ by less than $1/n$. Because $1/n \le 1/2$, that difference equals the toroidal distance, so $\mathrm{dist}(q\beta_k,\mathbb{Z}) < 1/n$. Therefore

$$
\|\omega_k q\tau\| = 2\pi\,\mathrm{dist}(q\beta_k,\mathbb{Z}) < 2\pi/n \le \varepsilon. \qed
$$

This is an existence result. It says a discrete return step occurs at or before the box count. It does not say the return is late.

The lower bound uses a Diophantine hypothesis on the same vector. It can hold only for $\gamma \le 1/2$, because the distance to $\mathbb{Z}$ is at most $1/2$ and the case $q = 1$ requires $\max_k\mathrm{dist}(\beta_k,\mathbb{Z}) \ge \gamma$.

**Hypothesis (H$_\mathrm{disc}$).** There exists $\gamma > 0$ such that for every integer $q \ge 1$,

$$
\max_{1 \le k \le N} \mathrm{dist}(q\beta_k, \mathbb{Z}) \ge \gamma\, q^{-1/N}.
$$

**Theorem 3.2 (discrete lower bound).** Assume (H$_\mathrm{disc}$) and $0 < \varepsilon \le \pi$. If an integer $q \ge 1$ satisfies $\|\omega_k q\tau\| \le \varepsilon$ for every $k$, then

$$
q \ge \Bigl(\frac{2\pi\gamma}{\varepsilon}\Bigr)^N
\qquad\text{and}\qquad
q\tau \ge \tau\Bigl(\frac{2\pi\gamma}{\varepsilon}\Bigr)^N.
$$

**Proof.** The phase hypothesis is $\mathrm{dist}(q\beta_k,\mathbb{Z}) \le \varepsilon/(2\pi)$. Hypothesis (H$_\mathrm{disc}$) gives $\gamma q^{-1/N} \le \varepsilon/(2\pi)$, so $q^{1/N} \ge 2\pi\gamma/\varepsilon$. $\square$

The physical time is the box scale $(2\pi/\varepsilon)^N$ multiplied by the step $\tau$ and by $\gamma^N$. The step $\tau$ is the frequency scale of the discrete skeleton: it is the time of one application of the isometry in `ShadowLeak`.

### 3.2. Continuous flow

The continuous orbit may enter an $\varepsilon$-cell between the sample times of any fixed step. The sharp power is then $N-1$, not $N$. For $N = 1$ this is elementary and rules out any positive power of $1/\varepsilon$: if $\omega \ne 0$ and $0 < \varepsilon \le \pi$, the first $t > \varepsilon/|\omega|$ with $\|\omega t\| \le \varepsilon$ is $t = (2\pi-\varepsilon)/|\omega|$, which stays bounded as $\varepsilon \to 0$.

**Theorem 3.3 (continuous box upper bound).** Let $\|\omega\|_\infty > 0$ and $0 < \varepsilon \le \pi$. Set $n = \lceil 2\pi/\varepsilon\rceil$. There exists $t$ with

$$
\frac{2\pi}{n\,\|\omega\|_\infty} < t \le n^{N-1}\,\frac{2\pi}{\|\omega\|_\infty}
$$

such that $\|\omega_k t\| < 2\pi/n \le \varepsilon$ for every $k$. The first entry into that neighbourhood after leaving it is at most $n^{N-1}\cdot 2\pi/\|\omega\|_\infty$.

The comparison with $(2\pi/\varepsilon)^N$ is this arithmetic. There are $n^N$ cells. The orbit leaves one cell in time $(2\pi/n)/\|\omega\|_\infty$. The product is $n^{N-1}$ times the period scale $2\pi/\|\omega\|_\infty$. The power $N-1$ counts cells transverse to the flow. The remaining factor of $n$ is how many cells the fastest phase crosses in one full turn.

**Proof.** Apply Theorem 3.1 to the step $\sigma = (2\pi/n)/\|\omega\|_\infty$ and the turn vector $\beta_k = \omega_k\sigma/(2\pi)$. Some $q \in \{1,\ldots,n^N\}$ has $\|\omega_k q\sigma\| < 2\pi/n$ for every $k$. The choice $q = 1$ does not qualify: for $0 \le s \le \sigma \le \pi/\|\omega\|_\infty$ one has $\|\omega_k s\| = |s\omega_k|$, so $\|\omega\sigma\|_\infty = 2\pi/n$, which is not strictly smaller. Thus $q \ge 2$ and the time $t = q\sigma$ lies in $( \sigma,\, n^N\sigma ]$. And $n^N\sigma = n^{N-1}\cdot 2\pi/\|\omega\|_\infty$. $\square$

The continuous lower bound is a statement about ratios relative to a fastest frequency. Let $j$ satisfy $|\omega_j| = \|\omega\|_\infty > 0$, and set $\alpha_k = \omega_k/\omega_j$ for $k \ne j$. Then $|\alpha_k| \le 1$.

**Hypothesis (H$_\mathrm{cont}$).** $N \ge 2$, and there exists $\gamma > 0$ such that for every integer $q \ne 0$,

$$
\max_{k \ne j} \mathrm{dist}(q\alpha_k, \mathbb{Z}) \ge \gamma\, |q|^{-1/(N-1)}.
$$

**Theorem 3.4 (continuous lower bound).** Assume (H$_\mathrm{cont}$) and $0 < \varepsilon \le \pi/2$. If $t > \varepsilon/\|\omega\|_\infty$ and $\|\omega_k t\| \le \varepsilon$ for every $k$, then

$$
t \ge \frac{2\pi - \varepsilon}{\|\omega\|_\infty}
  \max\Bigl(1,\ \Bigl(\frac{\gamma\pi}{\varepsilon}\Bigr)^{N-1}\Bigr).
$$

**Proof.** Choose integers $m_k$ with $|\omega_k t - 2\pi m_k| \le \varepsilon$. The index $j$ has $m_j \ne 0$: otherwise $|\omega_j|t \le \varepsilon$ and $t \le \varepsilon/\|\omega\|_\infty$. Set $\delta_j = \omega_j t - 2\pi m_j$, so $|\delta_j| \le \varepsilon$ and

$$
t = \frac{2\pi m_j + \delta_j}{\omega_j},
\qquad
|m_j| \ge 1,
\qquad
t \ge \frac{2\pi|m_j| - \varepsilon}{\|\omega\|_\infty}.
$$

Since $t > 0$ and $|\omega_j|t > \varepsilon$, the integer $m_j$ has the same sign as $\omega_j$. For each $k \ne j$ set $\delta_k = \omega_k t - 2\pi m_k$, so $|\delta_k| \le \varepsilon$ and $2\pi m_k = \omega_k t - \delta_k$. Then

$$
\bigl|m_j\omega_k - m_k\omega_j\bigr|
  = \frac1{2\pi}\bigl|\omega_k(\omega_j t - \delta_j) - \omega_j(\omega_k t - \delta_k)\bigr|
  = \frac1{2\pi}\bigl|\omega_j\delta_k - \omega_k\delta_j\bigr|
  \le \frac{\varepsilon}{2\pi}\bigl(|\omega_j| + |\omega_k|\bigr).
$$

Dividing by $|\omega_j|$ and using $|\alpha_k| \le 1$,

$$
\mathrm{dist}(m_j\alpha_k, \mathbb{Z})
  \le |\alpha_k m_j - m_k|
  \le \frac{\varepsilon}{2\pi}(1+|\alpha_k|)
  \le \frac{\varepsilon}{\pi}.
$$

Hypothesis (H$_\mathrm{cont}$) yields $\gamma |m_j|^{-1/(N-1)} \le \varepsilon/\pi$, hence $|m_j| \ge (\gamma\pi/\varepsilon)^{N-1}$. Combined with $|m_j| \ge 1$,

$$
|m_j| \ge \max\Bigl(1,\ \bigl(\gamma\pi/\varepsilon\bigr)^{N-1}\Bigr).
$$

Finally $2\pi|m_j| - \varepsilon \ge |m_j|(2\pi - \varepsilon)$, because $\varepsilon(|m_j|-1) \ge 0$. Therefore

$$
t \ge \frac{2\pi-\varepsilon}{\|\omega\|_\infty}\,|m_j|
  \ge \frac{2\pi-\varepsilon}{\|\omega\|_\infty}
    \max\Bigl(1,\ \bigl(\gamma\pi/\varepsilon\bigr)^{N-1}\Bigr). \qed
$$

Under (H$_\mathrm{cont}$) the continuous return time is of order $(1/\varepsilon)^{N-1}/\|\omega\|_\infty$. Theorem 3.3 supplies a matching upper bound of that order for every frequency vector. The discrete count keeps the exponent $N$ because the step $\tau$ stays fixed. The continuous argument may take the step as small as one cell, and that shortens the exponent by one.

### 3.3. The hypothesis is necessary

**Proposition 3.5 (complete resonance).** If $\omega_k = \omega > 0$ for every $k$, then $\|\omega_k t\| = \|\omega t\|$, and the first $t > \varepsilon/|\omega|$ with all phases within $\varepsilon \in (0,\pi]$ is $t = (2\pi-\varepsilon)/|\omega|$. The normalised shadow energy is $E(t) = \cos^2(\omega t)$. For $0 < \eta < 1$ the first $t > 0$ at which $E$ has left the interval $[1-\eta, 1]$ and entered it again is

$$
t = \frac{\pi - \arccos\sqrt{1-\eta}}{\omega} \le \frac\pi\omega.
$$

Both times are independent of $N$.

The ratios are $\alpha_k = 1$, so $\mathrm{dist}(q\alpha_k,\mathbb{Z}) = 0$ and (H$_\mathrm{cont}$) holds for no $\gamma > 0$. Any lower bound that tends to infinity with $N$, or any lower bound of order $(1/\varepsilon)^{N-1}$ with $N > 1$, is false for this frequency vector. Partial resonances do the same on a subtorus: a rational relation among the frequencies confines the orbit to a proper closed subgroup, and the return time is the return time of the remaining independent frequencies.

Hypothesis (H$_\mathrm{cont}$) is a condition on one fixed $N$-tuple. If a family of baths, one for each $N$, is to have a return time that grows with $N$, the constants have to stay under control: $\|\omega\|_\infty \le B$ and $\gamma \ge \gamma_0 > 0$ with $\gamma_0$ independent of $N$. Then Theorem 3.4 gives

$$
t \ge \frac{2\pi-\varepsilon}{B}\Bigl(\frac{\gamma_0\pi}{\varepsilon}\Bigr)^{N-1}
$$

once $\varepsilon < \gamma_0\pi$. That lower bound grows exponentially with the depth. The arithmetic bath of Section 2 has rational ratios, so (H$_\mathrm{cont}$) fails for it. Theorem 2.4 gives linear growth in $N$, with a constant independent of any Diophantine $\gamma$.

### 3.4. Two frequencies, golden ratio

For $N = 2$ the hypothesis is elementary. Let $\alpha = (\sqrt5-1)/2$, the positive root of $x^2 + x - 1 = 0$, and set $\gamma_\star = (3-\sqrt5)/2$. Then $\gamma_\star = 1-\alpha = \alpha^2$.

**Lemma 3.6.** For every integer $q \ne 0$ and every integer $p$,

$$
|q\alpha - p| \ge \frac{\gamma_\star}{|q|}.
$$

In particular $\alpha$ satisfies (H$_\mathrm{cont}$) with this $\gamma_\star$ and with $N = 2$. The constant is sharp at $q = 1$: $\mathrm{dist}(\alpha,\mathbb{Z}) = \gamma_\star$.

**Proof.** The conjugate is $\beta = (-1-\sqrt5)/2$. Then $\alpha+\beta = -1$, $\alpha\beta = -1$ and $|\alpha-\beta| = \sqrt5$. For any integers $q \ne 0$ and $p$,

$$
(q\alpha-p)(q\beta-p) = p^2 + pq - q^2.
$$

The right-hand side is an integer. It is not zero: a vanishing value would make $p/q$ equal to $(-1\pm\sqrt5)/2$, which is irrational. So its absolute value is at least $1$. Let $\delta = |q\alpha-p|$. Then

$$
|q\beta-p| \le |q|\,|\beta-\alpha| + \delta = \sqrt5\,|q| + \delta,
$$

and therefore $\delta(\sqrt5\,|q| + \delta) \ge \delta\,|q\beta-p| \ge 1$. The positive root of $\delta^2 + \delta\sqrt5\,|q| - 1 = 0$ is

$$
\delta \ge \frac{-\sqrt5\,|q| + \sqrt{5q^2+4}}{2}
   = \frac{2}{\sqrt{5q^2+4} + \sqrt5\,|q|}.
$$

For $|q| \ge 1$, $5q^2+4 \le 9q^2$, so the denominator is at most $(3+\sqrt5)|q|$ and

$$
\delta \ge \frac{2}{(3+\sqrt5)|q|} = \frac{3-\sqrt5}{2|q|} = \frac{\gamma_\star}{|q|}. \qed
$$

Take $\omega_1 = \omega > 0$ and $\omega_2 = \alpha\omega$. For $N = 2$ and any $\omega > 0$, the vector $(\omega, \alpha\omega)$ satisfies (H$_\mathrm{cont}$) with $\gamma = \gamma_\star$ and $\|\omega\|_\infty = \omega$. Theorem 3.4 applies with those constants. For $0 < \varepsilon \le \pi/2$ and $t > \varepsilon/\omega$, a joint $\varepsilon$-return satisfies

$$
t \ge \frac{2\pi-\varepsilon}{\omega}
  \max\Bigl(1,\ \frac{\gamma_\star\pi}{\varepsilon}\Bigr).
$$

For $N = 1$ and any step $\tau > 0$, the turn number $\alpha$ satisfies (H$_\mathrm{disc}$) with the same $\gamma_\star$. The constant is sharp at $|q| = 1$, where $\mathrm{dist}(\alpha, \mathbb{Z}) = \gamma_\star$.

Both hypotheses are satisfiable, and both fail for Lebesgue-almost every frequency vector. For a positive decreasing $\psi$, the Khintchine–Groshev theorem says that for almost every $\xi \in \mathbb{R}^d$, $\max_i \mathrm{dist}(q\xi_i, \mathbb{Z}) < \psi(q)$ for infinitely many $q$ precisely when $\sum_q \psi(q)^d$ diverges. Take $d = N$ and $\psi(q) = \gamma q^{-1/N}$. The sum is a constant times the harmonic series. So for every $\gamma > 0$, almost every vector $\xi\in\mathbb{R}^N$ has $\max_k \mathrm{dist}(q\xi_k, \mathbb{Z}) < \gamma\, q^{-1/N}$ infinitely often, and (H$_\mathrm{disc}$) fails. The same divergence, in dimension $N-1$, kills (H$_\mathrm{cont}$) almost everywhere. Khintchine–Groshev is the citation for this measure-zero statement. It is the wrong citation for the claim that almost every vector obeys the hypothesis.

Existence in every dimension is Schmidt's theorem on badly approximable systems of linear forms (J. Number Theory 1, 1969): that set has full Hausdorff dimension, hence is nonempty, and the measure statement above says it has Lebesgue measure zero. This note gives no coordinates for $N > 2$. A single $\gamma_0 > 0$ that works for every $N$ at once is a further hypothesis. Schmidt's theorem, applied once per dimension, does not provide it. The exponential display in §3.3 stays under the hypothesis already stated there. The growth with $N$ that is proved is the arithmetic one, Theorem 2.4.

### 3.5. From the joint phase to the tagged energy

On an arithmetic spectrum the phases are locked, and Theorem 2.5 turns a fixed energy tolerance into a time of order $N$. For independent frequencies a fixed tolerance does not force every phase into a small arc once $N$ is large: one cosine can sit away from $1$ and change the average by only $O(1/N)$. The transfer needs the energy tolerance to shrink with $N$.

**Lemma 3.7 (alignment).** Let $0 < \varepsilon \le \pi/2$ and $0 < \eta < 1$, and suppose

$$
1 - \sqrt{1-\eta} \le \frac{1-\cos\varepsilon}{N}.
$$

If $|E(t)-1| \le \eta$, then one of the following holds:

1. $\|\omega_k t\| \le \varepsilon$ for every $k$;
2. $\mathrm{dist}(\omega_k t,\ \pi + 2\pi\mathbb{Z}) \le \varepsilon$ for every $k$.

**Proof.** $|f(t)| \ge \sqrt{1-\eta}$, so $1-|f(t)| \le 1-\sqrt{1-\eta}$. Set $\delta = 1-|f(t)|$. Then either the average of the cosines is at least $1-\delta$, or it is at most $-(1-\delta)$.

In the first case, $(1/N)\sum_k(1-\cos(\omega_k t)) \le \delta$, so each term satisfies $1-\cos(\omega_k t) \le N\delta \le 1-\cos\varepsilon$. On $[0,\pi]$ the function $1-\cos$ is increasing, and $\|\omega_k t\| \le \pi$, so $\|\omega_k t\| \le \varepsilon$.

In the second case, $(1/N)\sum_k(1+\cos(\omega_k t)) \le \delta$, so each cosine satisfies $\cos(\omega_k t) \le -1 + N\delta \le -\cos\varepsilon$. For $\varepsilon \in (0,\pi/2]$ one has $-\cos\varepsilon = \cos(\pi-\varepsilon)$, and $\cos$ decreases on $[0,\pi]$. The inequality $\cos\psi \le \cos(\pi-\varepsilon)$ holds precisely when $\mathrm{dist}(\psi, \pi+2\pi\mathbb{Z}) \le \varepsilon$. $\square$

The inequality of the lemma can be met for any fixed $N$ and any $\varepsilon \in (0,\pi/2]$. On $[0,\pi/2]$, $\sin'' = -\sin \le 0$, so $\sin$ lies above the chord from $(0,0)$ to $(\pi/2, 1)$, and $\sin u \ge 2u/\pi$. Hence

$$
1-\cos\varepsilon = 2\sin^2(\varepsilon/2) \ge 2\Bigl(\frac{\varepsilon}{\pi}\Bigr)^2 = \frac{2\varepsilon^2}{\pi^2}.
$$

Also $\sqrt{1-\eta} \ge 1-\eta$ for $\eta \in [0,1]$, because $(1-\eta)^2 \le 1-\eta$, so $1-\sqrt{1-\eta} \le \eta$. Any $\eta \le (1-\cos\varepsilon)/N$ satisfies the hypothesis. A tolerance $\eta$ held fixed while $N$ grows leaves the hypothesis once $N > (1-\cos\varepsilon)/(1-\sqrt{1-\eta})$.

Branch 1 of the lemma is the event in Theorem 3.4. Branch 2 is the same problem shifted by half a turn. Its lower bound is the one that limits the shadow, because a half-turn alignment can precede a full-turn alignment.

**Theorem 3.8 (shadow lower bound under alignment).** Assume (H$_\mathrm{cont}$), $N \ge 2$, $0 < \varepsilon \le \pi/2$, and the inequality of Lemma 3.7. If $|E(t)-1| \le \eta$ and $t > \varepsilon/\|\omega\|_\infty$, then

$$
t \ge \frac{\pi-\varepsilon}{\|\omega\|_\infty}
  \max\Bigl(1,\ \Bigl(\frac{\gamma\pi}{2\varepsilon}\Bigr)^{N-1}\Bigr).
$$

If in addition the phases fall under branch 1 of Lemma 3.7, the stronger bound of Theorem 3.4 applies.

**Proof.** On branch 1, Theorem 3.4 gives a lower bound at least as large as the display: $2\pi-\varepsilon > \pi-\varepsilon$, and $(\gamma\pi/\varepsilon)^{N-1} = 2^{N-1}(\gamma\pi/(2\varepsilon))^{N-1}$. It remains to treat branch 2.

There exist odd integers $q_k$ with $|\omega_k t - q_k \pi| \le \varepsilon$. Set $\delta_k = \omega_k t - q_k\pi$, so $|\delta_k| \le \varepsilon$. The fastest index has $|q_j| \ge 1$ and the same sign as $\omega_j$, and $t \ge (|q_j|\pi - \varepsilon)/\|\omega\|_\infty$. For $k \ne j$,

$$
|\alpha_k q_j - q_k|
  = \frac{|\omega_k(\omega_j t - \delta_j) - \omega_j(\omega_k t - \delta_k)|}{\pi\,|\omega_j|}
  = \frac{|\omega_j\delta_k - \omega_k\delta_j|}{\pi\,|\omega_j|}
  \le \frac{\varepsilon(1+|\alpha_k|)}{\pi}
  \le \frac{2\varepsilon}{\pi}.
$$

Thus $\mathrm{dist}(q_j\alpha_k,\mathbb{Z}) \le 2\varepsilon/\pi$. Hypothesis (H$_\mathrm{cont}$) applies to the nonzero integer $q_j$ and yields $|q_j| \ge (\gamma\pi/(2\varepsilon))^{N-1}$. Therefore

$$
|q_j| \ge \max\Bigl(1,\ \bigl(\gamma\pi/(2\varepsilon)\bigr)^{N-1}\Bigr).
$$

And $\pi|q_j| - \varepsilon \ge |q_j|(\pi-\varepsilon)$. $\square$

On the resonant vector of Proposition 3.5 the alignment lemma still holds, (H$_\mathrm{cont}$) does not, and the time stays $\le \pi/\omega$.

## 4. The finite-dimensional target

`return_time_grows_with_depth` is declared in `BathLeak.lean`. The header of `ShadowLeak.lean` only names it as the target of the time bound. The proved Lean theorem is: if $|a_0(T)|^2 = |a_0(0)|^2$, the bath starts empty, and two eigenmodes of a Hermitian generator that carry weight differ by $\Delta\omega > 0$, then $T \ge 2\pi/\Delta\omega$. It has no factor $N$, no $\varepsilon$-return, and no arithmetic spectrum. The header of `BathLeak` says that for uniform coupling the eigenvalues of `starBath` are not exactly equally spaced, so equal spacing is a hypothesis on the spectrum. The statement below is a free-bath target under that hypothesis: an identity return, a phase $\varepsilon$-return, and an $\eta$-return of the coherent sum. The exact and phase clauses use the ordering of angles on the circle. The shadow clause uses Lemma 2.2. None of the three uses Diophantine approximation.

**Target.** Fix $B > 0$ and an integer $N \ge 1$. Let $\omega_k = k B/N$ and let $U(t)$ be the flow of Section 1. Set

$$
c = \frac{3\pi}{2B}.
$$

- **Exact return.** If $t > 0$ and $U(t) = \mathrm{Id}$, then $t \ge (2\pi/B)\, N$, hence $t \ge c N$.
- **Phase $\varepsilon$-return.** If $0 < \varepsilon \le \pi/2$, $t > \varepsilon/B$, and $\|\omega_k t\| \le \varepsilon$ for every $k$, then $t \ge c N$. Equality holds for $N = 1$, $\varepsilon = \pi/2$.
- **Shadow $\eta$-return.** If $N \ge 2$, $0 < \eta \le 1/2$, $\beta = \sqrt{1-\eta}$, $t > \pi/(B\beta)$, and $|E(t)-1| \le \eta$ for the equal-weight readout of Section 1, then $t \ge c N$. The cutoff is the same as in Theorem 2.5: an initial window of length $O(1/B)$.

The hypotheses, named so a formalisation can take them as fields:

| | |
| --- | --- |
| (H$_\mathrm{arith}$) | $\omega_k = k B/N$ for $k = 1,\ldots,N$, with $B > 0$ fixed as $N$ grows. The bandwidth does not widen when the hidden part is refined. |
| (H$_\mathrm{flow}$) | $U(t)$ is the orthogonal sum of plane rotations by $\omega_k t$, on the frequency-scaled coordinates $(q_k,p_k)$. |
| (H$_\mathrm{exact}$) | An exact return is $U(t) = \mathrm{Id}$, equivalently $\omega_k t \in 2\pi\mathbb{Z}$ for every $k$. A state that leaves some mode at rest can return sooner; the identity is the return of every state. |
| (H$_\varepsilon$) | $0 < \varepsilon \le \pi/2$, and the time is past the initial sojourn $t > \varepsilon/B$. |
| (H$_\eta$) | $N \ge 2$, $0 < \eta \le 1/2$, $\beta = \sqrt{1-\eta}$, the readout is $L = N^{-1/2}\sum_k q_k$, the initial state is $q_k(0) = N^{-1/2}\rho$, $p_k(0) = 0$, $\rho \ne 0$, and $t > \pi/(B\beta)$. |

The constant $c$ is proved under (H$_\mathrm{arith}$). It lower-bounds every shadow $\eta$-return after an initial window of length $O(1/B)$. Equal frequencies return on the scale $\pi/B$, independent of $N$ (Proposition 3.5). A family satisfying (H$_\mathrm{cont}$) with $\gamma \ge \gamma_0 > 0$ and $\|\omega\|_\infty \le B$ returns on the scale of Theorem 3.4 once $\varepsilon < \gamma_0\pi$, and that scale is longer than every linear function of $N$.

Under (H$_\mathrm{disc}$) and branch 1 of Lemma 3.7, every discrete step $q$ at which the shadow energy is within $\eta$ satisfies $q \ge (2\pi\gamma/\varepsilon)^N$. Branch 2, the half-turn alignment, is estimated in continuous time by Theorem 3.8: the same quotient appears with $\varepsilon$ replaced by $2\varepsilon$. In both branches $\varepsilon$ is a phase tolerance. It remains available for a fixed energy tolerance $\eta$ while $N \le (1-\cos\varepsilon)/(1-\sqrt{1-\eta})$.

## 5. Sources

The recurrence with no time bound is `Unification.ShadowLeak.finite_whole_shadow_recurrence` and `Unification.ShadowLeak.finite_whole_no_permanent_leak`, in `lean/mathlib/Unification/ShadowLeak.lean`. The rational-ratio criterion is `Unification.Scale.Hierarchy.common_period_iff_rational_ratios` and `Hierarchy.no_return_of_irrational_ratio`.

The library’s references for an infinite hidden part, in which a permanent leak is not ruled out by finite-dimensional compactness, are Lamb, H. (1900), Proc. London Math. Soc. 32, 208, doi 10.1112/plms/s1-32.1.208, and Ford, G. W., Kac, M. and Mazur, P. (1965), J. Math. Phys. 6, 504, doi 10.1063/1.1704304. They are recorded in `ShadowLeak.lean` and in `turbulence-ninefourths/docs/BRIDGES.md`. This file does not rely on a theorem number from either paper.

The box arguments, the telescoping sum, the golden-ratio estimate, and the arithmetic-bath bounds are proved above.
