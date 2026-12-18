# When does Pagliantini integrate the original Zeitlin flow?

[Pagliantini, arXiv:2412.08182v3, 22 August 2025](https://arxiv.org/pdf/2412.08182v3) uses two independent approximations. Keeping fewer eigenpairs changes the initial state. Keeping fewer diagonals in the stream solve changes the vector field. This distinction answers [OPEN-RESULTS §3](https://github.com/todd866/nine-fourths/blob/a9038d66472479e91289e36aee736018413c3e34/docs/OPEN-RESULTS.md#L32-L38) and expands the [prior-art entry](https://github.com/todd866/nine-fourths/blob/a9038d66472479e91289e36aee736018413c3e34/docs/ZEITLIN_PRIOR_ART.md#L141-L143). Section and equation numbers below refer to v3 unless otherwise indicated.

## 1. Agreement at a state and along a trajectory

**Conventions.** Write $L$ for the positive sphere double commutator in [the repository note](https://github.com/todd866/nine-fourths/blob/a9038d66472479e91289e36aee736018413c3e34/note/note.tex#L94-L111). On the same spin basis its degree-$\ell$ eigenvalue is $\ell(\ell+1)$. Pagliantini uses $\Delta_N=-L$, $P=\Delta_N^{-1}$ and $[A,B]_N=[A,B]/\hbar_N$ with $\hbar_N=2/\sqrt{N^2-1}$ (§2.2, (2.4)–(2.5)). Thus on traceless inputs

$$
X_H(W)=-[P(W),W]_N=\hbar_N^{-1}Q_N(W).
$$

The signs cancel. Repository time is paper time divided by $\hbar_N$. The inverse on nonconstant harmonics has Frobenius-induced norm $1/2$ by (2.4), as in Lemma 3.1. The scaling belongs to the bracket. Only the sphere is under comparison.

**A domain qualification.** Section 3 permits a nonzero trace after truncation, whereas §2.2 gives the Laplacian range as traceless matrices. For this comparison extend $P$ by zero on the scalar mode, equivalently solve for the traceless part and keep the central part of vorticity fixed. This is an explicit interpretation of the extension to $\mathfrak u(N)$. An ordinary inverse on all of $\mathfrak u(N)$ would be undefined. Adding a scalar to the stream leaves every commutator unchanged.

**Rank cutoff.** Let $Y_0=\Pi_r W_0$ retain the eigenvalues of largest modulus and their eigenvectors. In (4.1)–(4.2), $Y=US_0U^*$ with fixed $S_0$ and $\dot U=-P(Y)U/\hbar_N$. Differentiation gives exactly $\dot Y=X_H(Y)$ at every represented state. Since the flow preserves the spectrum, the full trajectory coincides with $Y$ precisely when $\operatorname{rank}W_0\le r$. Section 3 states sufficiency. Necessity follows from equality at the initial time or from ranks. Equality of velocities alone would be weaker, for example when both states are stationary.

For $A(t)=\Pi_r W(t)$ take a gap at the cutoff as in §3.1, or transport a fixed eigenbasis choice through ties. Equation (3.3) gives

$$
\dot A-X_H(A)=[A,P(W-A)]_N .
$$

This commutator measures the action of discarded modes on the retained subspace. Vanishing along the trajectory gives $A=Y$ by uniqueness. With a nonzero tail even that equality leaves $W\ne Y$.

**Stream cutoff.** For bandwidth $b$, $T_b$ keeps diagonals $|m|\le b$ and $\widehat P=PT_b$ in (5.1)–(5.2). At any given $Z$ the modified field agrees exactly iff $[P((I-T_b)Z),Z]=0$ by subtraction. Banded input suffices at that instant. Full bandwidth $b=N-1$ works for every input. Rank alone gives no such guarantee. Lemma 5.1 and (5.3) give an isospectral Lie–Poisson flow with modified energy $\widehat H$. The constant energy discrepancy compares $H(W)$ with $\widehat H(Z)$, and includes the initial change of energy functional even if $Z_0=W_0$. Casimirs still depend only on the starting spectrum.

## 2. What the rank controls

Order $\lambda_i=\lambda_i(W_0)$ by decreasing modulus. Set $\sigma_i=|\lambda_i|$ and $\epsilon_r=(\sum_{i>r}\sigma_i^2)^{1/2}$. Use ordinary Frobenius norms below. The invariant pairing in (2.6) carries the additional factor $4\pi/N$ (§2.2).

* **Continuous invariants.** Equations (2.6)–(2.7), (3.2) and the following identity give $|C_k(W(t))-C_k(Y(t))|=(4\pi/N)|\sum_{j>r}\lambda_j^k|$ for $1\le k\le N$, and $|H(W(t))-H(Y(t))|=|H(W_0)-H(Y_0)|$. The modulus encloses the sum. For $k=2$ the gap is $(4\pi/N)\epsilon_r^2$. Energy also depends on eigenvectors through $P$.
* **Best approximation.** Isospectrality and Eckart–Young–Mirsky give $\|W(t)-A(t)\|_F=\epsilon_r$ (§3.1). Proposition 3.1, (3.4), bounds a different distance,

$$
\|Y(t)-A(t)\|_F\le
\frac{\|Y_0\|_F}{\hbar_N K}(e^{Kt}-1)\epsilon_r
\le \tfrac12(e^{Kt}-1)\epsilon_r ,
\qquad K=2\hbar_N^{-1}\sqrt N\,\rho(W_0).
$$

The last choice uses Lemma 3.1 and the simplification on p. 9. Zero data give zero error directly. Hence by optimality and the triangle inequality,

$$
\epsilon_r\le\|W(t)-Y(t)\|_F
\le \tfrac12(1+e^{Kt})\epsilon_r .
$$

At time zero the full error is already $\epsilon_r$. The estimate deteriorates with time and gives no uniform convergence in $N$ (p. 9). A useful rank requires a small spectral tail for the data in question.

* **Extra stream error.** Proposition 5.1, (5.4), compares $Z$ with $A$. It adds an exponentially weighted integral of $\|P(W)-\widehat P(W)\|_F$ to a multiple of $\epsilon_r$. The integrand before weighting is at most $\|(I-T_b)W\|_F/2$ (p. 14) and vanishes at full bandwidth. Add $\epsilon_r$ to compare with $W$.
* **Check on the coefficient in (5.4).** Under the conventions in §2.2, the estimate after (5.5) misses a factor from the scaled commutator. The following small-time counterexample is independent of the paper. Take $N=3$, $r=2$, $b=1$, $J=i\operatorname{diag}(1,0,-1)$, $B=E_{13}-E_{31}$ and $W_0=J+B$. This traceless skew-Hermitian matrix has rank two, so $W(t)=A(t)$ and the first term of (5.4) vanishes. The diagonal spin generator has degree one and the outermost diagonals have degree two. By (2.4) and (5.1), $D(0)=P(W_0)-\widehat P(W_0)=-B/6$. Since $\hbar_3=1/\sqrt2$, the right derivative of the error norm at zero from (2.5) and (5.2) is

$$
\|\dot W(0)-\dot Z(0)\|_F=\hbar_3^{-1}\|[J,-B/6]\|_F=2/3.
$$

The integral term printed in (5.4) has right derivative $\|W_0\|_F\|D(0)\|_F=\sqrt2/3$ for every fixed finite $\widehat K$. Both sides start at zero, so the printed inequality fails for sufficiently small positive times. This issue concerns the coefficient and leaves the qualitative bandwidth dependence intact.

**An alternative estimate.** A conservative independent estimate follows by comparing $Z$ directly with $A$ using (3.3). With $D=P(W)-\widehat P(W)$ and $\widehat K$ Lipschitz on their common orbit, the usual $\|[B,C]\|_F\le2\|B\|_F\|C\|_F$ gives

$$
\|Z(t)-A(t)\|_F\le
\frac{\|Y_0\|_F}{\hbar_N}
\int_0^t e^{\widehat K(t-s)}
\left(\epsilon_r+2\|D(s)\|_F\right)\,ds .
$$

Indeed $P(W)-\widehat P(A)=D+\widehat P(W-A)$, the second term has norm at most $\epsilon_r/2$, and $Z_0=A(0)$. This bound retains the time normalization of (2.5).

* **Discretization.** Lemma 4.1 adds at most $c\,\Delta t^p\|Y_0\|_F$ for the order-$p$ explicit reconstruction scheme. Section 4.1.1 gives discrete Casimir preservation. Figure 8 and §7.2 caution against assuming exact numerical conservation of energy. Section 6 explores a separate evolving-factor splitting. The vortex experiment in §7.2 starts at actual rank four, so it illustrates a favorable case.

## 3. The computational question

[Cifani, Viviani and Modin, §1, p. 3](https://arxiv.org/pdf/2206.05466#page=3) ask for subcubic Lie–Poisson integration and identify quadratic work as optimal in the number of spatial degrees of freedom. Pagliantini cites them as [7] in §§1 and 2.3 for the quadratic tridiagonal stream solve and the remaining dense products. She does not claim to settle their unrestricted question. Proposition 2.1 counts $O(N^3q)$ per step for the conventional method with $q$ nonlinear iterations.

| Method | Per step | What is preserved |
|---|---|---|
| Explicit Cayley RK–MK, $s$ stages, Prop. 4.1 (4.5) | $O(Nr^2s^2+r^3s^4+N^2rs)$ | Spectrum, generally without the Lie–Poisson property (§4.2) |
| Implicit midpoint, Prop. 4.2 and (4.8)–(4.9) | $O(N^2rq)$ | The solved midpoint equations descend to the isospectral Lie–Poisson step on $Y_0$. Finite iterations can differ from §2.3. |
| Banded stream, Props. 5.2–5.4 | $O(N^2bq)$ full state, $O(Nr^2s^2+r^3s^4+Nbrs)$ explicit factors, $O(Nbrq)$ midpoint factors | The methods target (5.2) with modified Hamiltonian. |

For fixed rank and bounded stage or iteration counts, the unbanded factor schemes cost quadratic work per step. Fixed bandwidth lowers the factored cost to linear. These counts exclude initial eigendecomposition and the number of steps needed for prescribed accuracy. With $r=N$ the unbanded counts return to cubic scaling for fixed solver counts.

[Theorem A](https://github.com/todd866/nine-fourths/blob/a9038d66472479e91289e36aee736018413c3e34/note/note.tex#L139-L153) concerns one exact evaluation on arbitrary inputs over $\mathbb C$. It encodes matrix multiplication of side $\lfloor N/2\rfloor$ for the sphere and both torus operators. Quadratic arithmetic for that task would force $\omega=2$. A step on supplied low-rank factors, or a step with a modified stream, provides no such all-input evaluator.
