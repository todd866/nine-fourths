# Open results, stated so they can be worked on

Written 4 December 2026. Three statements near the proved results of `note.tex`, each in a form a referee could read on one line. For each: what is proved, what is not, and the next concrete step. Nothing here is a claim.

## 1. The side of the product inside the bracket (Question `q:half` of the note)

**Statement.** Say the bracket on $N\times N$ matrices *contains side $m$* when there are linear maps $P,Q:\mathrm{Mat}_m\to\mathrm{Mat}_N$ and a linear $\psi:\mathrm{Mat}_N\to\mathrm{Mat}_m$ with
$$\psi(PX\,QY-QY\,PX)=XY\quad\text{for all }X,Y\in\mathrm{Mat}_m .$$
Let $m(N)$ be the largest such $m$. What is $m(N)$?

**Proved** (note, Proposition "The bracket with independent arguments"):
- $m(N)\ge\lceil N/2\rceil$ for all $N\ge2$;
- $m(2k+p)\ge k+p$ when $p\ge1$ and $k\ge p^3$, so $m(N)>\lceil N/2\rceil$ from $N=18$ on and the gain is of order $N^{1/3}$;
- $m^2\le N^2-N$ and $2m^2-m\lfloor m/2\rfloor\le N^2-1$; so $m(N)$ is exactly $2$ at $N=3$ and at most $N-2$ for $N\ge6$.

**Built now.** `lean/mathlib/Whole/BracketProduct.lean`, `Whole.product_not_through_bracket`: if $P$ is surjective then no such $\psi$ exists. That is the endpoint $m=N$, which the dimension bound already excludes; the value is that the proof is the one to generalise. It fails the moment the first factor can reach the identity matrix. Compiles against the local Mathlib; `verify.sh` not run.

**Not proved.** Any upper bound between $\lceil N/2\rceil+O(N^{1/3})$ and $N-2$. The value of $m(N)$ for $N=4,5,6$ exactly.

**Next step.** For a restriction with side $m$, let $U=\mathrm{im}\,P$ and $V=\mathrm{im}\,Q$. The lemma's argument generalises if some non-zero $X\in U$ commutes with all of $V$. So the question is a statement about pairs of subspaces of $\mathrm{Mat}_N$ of dimension $m^2$: for how large an $m$ can $U\cap V'$ be zero, where $V'$ is the centraliser of $V$? Start by computing, for $N\le8$, the largest $m$ for which the tensor restriction exists. That is a finite computation over $\mathbb Q$, and it is the first thing to run when a worker is free.

## 2. Inverting the field

**Statement.** Given $Y\in\mathfrak{su}(N)$, find $W$ with $[\Delta^{-1}W,W]=Y$. Is a solution always there? How many? What does finding one cost?

**Proved.** Nothing here. The case $Y=0$ (matrices commuting with their stream function) is the classical equilibrium set of the model and is not ours to restate. For general $Y$ we have not searched the literature.

**Known about the cost.** Checking a proposed $W$ costs $O(N^2)$ per probe (note, Remark "Checking an evaluation"). The forward direction is polynomial either way, so this is not a one-way function.

**Next step.** A literature search before any mathematics: "realisability" or "surjectivity" for quadratic maps of this shape. Then the degree-two map $W\mapsto[\Delta^{-1}W,W]$ from a space of dimension $N^2-N$ to one of dimension $N^2$: is it dominant? That is a Jacobian-rank question at one generic point, computable exactly for small $N$.

## 3. The exact field against its approximations

**Statement.** One exact evaluation costs $N^{\omega-o(1)}$ (note, Theorem A). Pagliantini (arXiv:2412.08182) reports quadratic cost for a low-rank approximate flow that stays isospectral and Lie–Poisson. What does the cheaper field keep, and what does it lose?

**Proved.** The two are consistent: exact evaluation in $O(N^2)$ for all $W$ would force $\omega=2$ (note, Remark "Low-rank approximations").

**Not done.** Her paper was read as an abstract only. Three things must be read in it: on which $W$ her field agrees with $Q_N$; the error as a function of rank; how she states the relation to the open problem of Cifani, Viviani and Modin.

## Order of work

1. Read the Pagliantini paper in full (an hour; no budget needed beyond reading).
2. Run the finite computation for $m(N)$, $N\le8$, when a worker is free.
3. The Jacobian-rank computation for the inverse problem, same worker session.

The fourth build on the list, the Strassen step from circuits to products of linear forms in Lean, is unchanged: `Whole/BoolGates.lean` has the gate lemma only.
