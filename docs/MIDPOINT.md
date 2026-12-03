# Fixed-iteration Lie–Poisson integrators inherit the matrix-multiplication lower bound

**Result (one sentence):** Any straight-line program over $\mathbb{C}(h)$ that computes a one-step map $\Phi_h$ whose quadratic $h$-linear term is $h \cdot c \cdot Q_N$ ($c \neq 0$) uses at least $\tfrac{1}{2}\lfloor N/2\rfloor^\omega$ non-scalar multiplications, and any fixed number $k \ge 0$ of fixed-point iterations of Modin and Viviani's implicit isospectral midpoint method has this form ($c = 1$ for $k \ge 1$, $c = \tfrac{1}{2}$ for $k = 0$).

---

## What this changes in `note.tex`

The polished repository note (`note-polish`, commit `e085cee`) proves the lower bound for one evaluation of $Q_N$ and for explicit polynomial one-step maps evaluated symbolically in $h$, while leaving Cifani, Viviani, and Modin's implicit isospectral midpoint method open.

This note narrows that open item:
- **Answered here:** any implementation of the Modin–Viviani isospectral midpoint method with a *fixed* finite iteration count $k$ (the standard unrolled fixed-point loop in a compiled solver) pays at least $\tfrac{1}{2}\lfloor N/2\rfloor^\omega$ non-scalar multiplications and divisions in the algebraic straight-line model over $\mathbb{C}(h)$. In particular, beating $O(N^{\omega-\delta})$ per step requires $\omega$ to drop or leaving this model, and $O(N^2)$ requires $\omega = 2$.
- **Still open:** iteration to a data-dependent stopping tolerance, an exact algebraic solve of the implicit step, programs specialised to a single fixed numerical step size $h_0$, floating-point/low-rank/approximate schemes, and numerical stability.

Suggested placement in `note.tex`: fold Proposition~\ref{prop:integrator} and Corollary~\ref{cor:midpoint} into the "Time steps" remark (promoting it to a proposition), cite `checks/verify_midpoint_h1.py`, and narrow the abstract sentence *"The results leave the cost of a full step of their implicit method and numerical stability unresolved"* to *"iteration to a data-dependent tolerance, exact implicit solves, and numerical stability remain open."*

---

## Mathematical proof (plain English + LaTeX)

**Proposition (integrators).** Let $\mathbb{F} = \mathbb{C}(h)$. Let $\Phi_h$ be computed from the entries of $W$ by a straight-line program over $\mathbb{F}$ using $L$ multiplications and divisions in which both operands (or the divisor) depend non-trivially on $W$, defined at $W = 0$ with $\Phi_h(0) = 0$. Suppose the homogeneous quadratic part $\Phi_h^{(2)}$ of $\Phi_h$ at $W = 0$ has entries in the local ring $\mathbb{C}[h]_{(h)}$ (rational functions with no pole at $h = 0$) and satisfies
$$\Phi_h^{(2)}(W) = h \cdot c \cdot Q_N(W) + h^2 \cdot G_h(W),$$
where $c \in \mathbb{C} \setminus \{0\}$ is constant and $G_h$ has entries regular at $h = 0$. Then $\underline{R}(\mathrm{MM}_m) \le 2L$ with $m = \lfloor N/2 \rfloor$ (and likewise $m = \lfloor N/3 \rfloor$), and hence $L \ge \tfrac{1}{2} m^\omega$.

**Proof.**
1. *(Quadratic part and polarisation.)* Because $\Phi_h$ is defined at $W = 0$ with $\Phi_h(0) = 0$, Strassen's homogeneous degree-2 division-elimination theorem (Bürgisser–Clausen–Shokrollahi, *Algebraic Complexity Theory*, Ch. 7 & Ch. 14) gives a bilinear algorithm over $\mathbb{F} = \mathbb{C}(h)$ computing $\Phi_h^{(2)}$ from at most $L$ products of pairs of $\mathbb{F}$-linear forms in the entries of $W$. Polarising each product $\ell(W)\ell'(W)$ to $\ell(X)\ell'(Y) + \ell(Y)\ell'(X)$ gives an $\mathbb{F}$-bilinear decomposition of the polar tensor $B_{\Phi_h^{(2)}}$ of length at most $2L$, so
   $$R_{\mathbb{F}}\!\left(h \cdot c \cdot B_{Q_N} + h^2 \cdot B_{G_h}\right) \le 2L.$$
   Dividing out the nonzero scalar $c\,h \in \mathbb{F}^\times$ leaves the tensor rank unchanged:
   $$R_{\mathbb{F}}\!\left(B_{Q_N} + \frac{h}{c}\, B_{G_h}\right) \le 2L.$$
2. *(Border rank and specialisation at $h = 0$.)* By definition of border rank over $\mathbb{C}$, the locus of three-tensors of border rank at most $r = 2L$ is Zariski-closed, cut out by a set of multivariate polynomials $P_\alpha \in \mathbb{C}[\mathbf{x}]$ that vanish identically on every tensor of exact rank at most $2L$ over $\mathbb{C}$ — and therefore vanish identically on every tensor of exact rank at most $2L$ over every field extension of $\mathbb{C}$, in particular over $\mathbb{F} = \mathbb{C}(h)$. Applying each $P_\alpha$ entrywise to $T(h) := B_{Q_N} + (h/c)\, B_{G_h}$ therefore yields $P_\alpha(T(h)) = 0$ identically in $\mathbb{C}(h)$. Because the entries of $G_h$ belong to $\mathbb{C}[h]_{(h)}$, every entry of $T(h)$ lies in $\mathbb{C}[h]_{(h)}$ and specialises cleanly at $h = 0$ to the corresponding entry of $B_{Q_N}$. Evaluating $P_\alpha(T(h)) = 0$ at $h = 0$ gives $P_\alpha(B_{Q_N}) = 0$ for all $\alpha$, so $\underline{R}(B_{Q_N}) \le 2L$.
3. *(Restriction and exponent.)* By Theorem A / Proposition half, $\mathrm{MM}_m$ ($m = \lfloor N/2 \rfloor$, for the Hoppe–Yau sphere Laplacian and both torus Laplacians) is a linear restriction of $B_{Q_N}$ over $\mathbb{C}$. Since border rank does not increase under linear restriction, $\underline{R}(\mathrm{MM}_m) \le \underline{R}(B_{Q_N}) \le 2L$. By Bini's theorem (approximate/border rank and exact rank define the same asymptotic exponent $\omega$, and $\omega \le \log_m \underline{R}(\mathrm{MM}_m)$ by submultiplicativity), $\underline{R}(\mathrm{MM}_m) \ge m^\omega$, so $L \ge \tfrac{1}{2} m^\omega$. $\square$

**Corollary (fixed-iteration Modin–Viviani isospectral midpoint method).** Modin and Viviani's implicit isospectral midpoint method advances $W_n \mapsto W_{n+1}$ via the coupled system
$$W_n = \Bigl(I - \tfrac{h}{2}\widetilde{P}\Bigr)\widetilde{W}\Bigl(I + \tfrac{h}{2}\widetilde{P}\Bigr), \qquad W_{n+1} = \Bigl(I + \tfrac{h}{2}\widetilde{P}\Bigr)\widetilde{W}\Bigl(I - \tfrac{h}{2}\widetilde{P}\Bigr), \qquad \widetilde{P} = \Delta^{-1}\widetilde{W},$$
on trace-free matrices. Expanding the first relation as $W_n = \widetilde{W} - \tfrac{h}{2}[\widetilde{P},\widetilde{W}] - \tfrac{h^2}{4}\widetilde{P}\widetilde{W}\widetilde{P}$ gives the fixed-point iteration
$$\widetilde{W}^{(0)} = W_n, \qquad \widetilde{W}^{(j+1)} = W_n + \tfrac{h}{2}[\widetilde{P}^{(j)},\widetilde{W}^{(j)}] + \tfrac{h^2}{4}\widetilde{P}^{(j)}\widetilde{W}^{(j)}\widetilde{P}^{(j)}, \qquad \widetilde{P}^{(j)} = \Delta^{-1}\widetilde{W}^{(j)},$$
followed after $k \ge 0$ iterations by $W_{n+1}^{(k)} = (I + \tfrac{h}{2}\widetilde{P}^{(k)})\widetilde{W}^{(k)}(I - \tfrac{h}{2}\widetilde{P}^{(k)})$. For every fixed $k \ge 0$, the resulting map $\Phi_h^{(k)}(W_n) = W_{n+1}^{(k)}$ is a polynomial map in $(W_n, h)$ with $\Phi_h^{(k)}(0) = 0$ whose quadratic $h$-linear term satisfies
$$\bigl(\Phi_h^{(0)}\bigr)^{(2)}(W_n) = \tfrac{1}{2} h\, Q_N(W_n) + O(h^2), \qquad \bigl(\Phi_h^{(k)}\bigr)^{(2)}(W_n) = h\, Q_N(W_n) + O(h^2) \quad (k \ge 1).$$
Hence every fixed-$k$ implementation satisfies the Proposition ($c = \tfrac{1}{2}$ for $k = 0$; $c = 1$ for $k \ge 1$), and requires $L \ge \tfrac{1}{2}\lfloor N/2\rfloor^\omega$ non-scalar operations per time step. Exact symbolic verification for $N \in \{3, 4, 5\}$ and $k \in \{0, 1, 2\}$ on both the double-commutator torus and Hoppe–Yau sphere is in `checks/verify_midpoint_h1.py`. (The same Proposition applies to any scheme—such as explicit Runge–Kutta or a fixed-iteration stage solver—whose $h$-linear quadratic term is a nonzero scalar multiple of $Q_N$; higher-order IsoSyRK stages are not checked explicitly here.)

---

## Paste-ready LaTeX snippet for `note.tex`

```latex
\begin{proposition}[Fixed-iteration one-step integrators]\label{prop:integrator}
Let $\mathbb F=\mathbb C(h)$ and let $\Phi_h$ be computed from the entries of a trace-free matrix $W$ by a straight-line program over $\mathbb F$ using $L$ non-scalar multiplications and divisions (those in which both operands, or the divisor, depend on $W$), defined at $W=0$ with $\Phi_h(0)=0$. Suppose the homogeneous quadratic part $\Phi_h^{(2)}$ of $\Phi_h$ at $W=0$ has entries in the local ring $\mathbb C[h]_{(h)}$ and satisfies
\[
\Phi_h^{(2)}(W) = h\,c\,Q_N(W) + h^2\,G_h(W)
\]
for a non-zero constant $c\in\mathbb C^\times$ and a quadratic map $G_h$ with entries regular at $h=0$. Then $\underline R(\MM m)\le 2L$ for $m=\lfloor N/2\rfloor$ (with $\Lap$ either the Hoppe--Yau sphere Laplacian or either torus Laplacian), and hence $L\ge\tfrac12 m^\omega$.
\end{proposition}

\begin{proof}
Since $\Phi_h$ is defined at $W=0$ with $\Phi_h(0)=0$, Strassen's theorem on the homogeneous quadratic component of a rational straight-line program \cite[Ch.~7, Ch.~14]{bcs} shows that $\Phi_h^{(2)}$ is computed by at most $L$ products of pairs of $\mathbb F$-linear forms. Polarising each product gives an $\mathbb F$-rank decomposition of $B_{\Phi_h^{(2)}}=h(c\,B_{Q_N}+h\,B_{G_h})$ of length at most $2L$, and dividing by the non-zero scalar $c\,h\in\mathbb F^\times$ yields $R_{\mathbb F}(B_{Q_N}+(h/c)B_{G_h})\le 2L$. The set of tensors over $\mathbb C$ of border rank at most $2L$ is Zariski-closed, cut out by polynomials $P_\alpha\in\mathbb C[\mathbf x]$ vanishing on all rank-$\le 2L$ tensors over every field extension of $\mathbb C$, hence $P_\alpha\bigl(B_{Q_N}+(h/c)B_{G_h}\bigr)=0$ in $\mathbb C(h)$. Because the entries of $G_h$ lie in $\mathbb C[h]_{(h)}$, setting $h=0$ is valid in each entry and gives $P_\alpha(B_{Q_N})=0$ for every $\alpha$, so $\underline R(B_{Q_N})\le 2L$. By Theorem~\ref{thm:A} and Proposition~\ref{prop:half}, $\MM m$ restricts from $B_{Q_N}$, whence $\underline R(\MM m)\le\underline R(B_{Q_N})\le 2L$. Finally, approximate and exact rank share the same asymptotic exponent $\omega$ \cite{bini}, so $\underline R(\MM m)\ge m^\omega$ and $L\ge\tfrac12 m^\omega$.
\end{proof}

\begin{corollary}[Fixed-iteration isospectral midpoint method]\label{cor:midpoint}
Write $\widetilde P^{(j)}=\Lap^{-1}\widetilde W^{(j)}$. The Modin--Viviani isospectral midpoint step $W_n=(I-\tfrac h2\widetilde P)\widetilde W(I+\tfrac h2\widetilde P)$, $W_{n+1}=(I+\tfrac h2\widetilde P)\widetilde W(I-\tfrac h2\widetilde P)$ \cite{mv20,cvm} unrolled for any fixed number $k\ge0$ of fixed-point iterations
\[
\widetilde W^{(0)}=W_n,\qquad
\widetilde W^{(j+1)}=W_n+\tfrac h2[\widetilde P^{(j)},\widetilde W^{(j)}]+\tfrac{h^2}{4}\widetilde P^{(j)}\widetilde W^{(j)}\widetilde P^{(j)},
\qquad
W_{n+1}^{(k)}=\bigl(I+\tfrac h2\widetilde P^{(k)}\bigr)\widetilde W^{(k)}\bigl(I-\tfrac h2\widetilde P^{(k)}\bigr)
\]
is a polynomial map $\Phi_h^{(k)}(W_n)$ over $\mathbb C[h]$ satisfying Proposition~\ref{prop:integrator} with $c=\tfrac12$ at $k=0$ and $c=1$ for every fixed $k\ge 1$. Hence every such fixed-iteration step costs at least $\tfrac12\lfloor N/2\rfloor^\omega$ non-scalar operations (checked symbolically for $N=3,4,5$ and $k=0,1,2$ in \texttt{check/verify\_midpoint\_h1.py}). The argument applies equally to any one-step scheme whose $h$-linear quadratic part is a non-zero scalar multiple of $Q_N$; iteration to a data-dependent tolerance, exact algebraic solves of the implicit step, circuits built for a single fixed numerical step size $h_0$, approximate or low-rank schemes, and numerical stability are outside this model.
\end{corollary}
```
