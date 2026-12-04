# CI8 formalisation plan

Source: De Lellis, C. and Székelyhidi, L. Jr., *Dissipative continuous Euler flows*, arXiv:1202.1751v1 (the only arXiv version; submitted 8 Feb 2012). The abs page title, authors and id match, and the related DOI is 10.1007/s00222-012-0429-9. Equation and statement numbers below are those of this source under `amsart`: one counter per section for theorems, lemmas, propositions, corollaries and definitions, and a separate per-section equation counter. Each row of `eqnarray` and of `align` takes a number; starred displays do not. No TeX engine was available to compile the source, so a displayed number is this count and the `\label` is the stable name. The journal text at the DOI was not compared line by line; the abs page records a single arXiv version.

The iteration lives on the record domain \(\mathbb{T}^3 = (\mathbb{R}/2\pi\mathbb{Z})^3\), realised as in CI1: smooth maps on \(\mathbb{R}^3\) invariant under \(x \mapsto x + 2\pi m\), \(m \in \mathbb{Z}^3\). Time is \([0,1]\). The matrix norm is the operator norm \(|R| = \max_{|v|=1} |Rv|\), and for symmetric \(R\) this equals \(\max_{|v|=1} |Rv \cdot v|\) (first paragraph of Section 3). Vector norms are Euclidean. Hölder norms are spatial and uniform in \(t\): \(\|f\|_0 = \sup |f|\), \(\|f\|_m = \sum_{j=0}^m [f]_j\), \(\|f\|_{m+\alpha} = \|f\|_m + [f]_{m+\alpha}\), with \([f]_{m+\alpha}\) the Hölder seminorm of the \(m\)-th derivatives. In `(5.3)` the same norm is written \(\|f\|_{m,\alpha}\).

CI1’s operators `divergence`, `curl`, `grad` and `divTensor` are the ones this file should use. `divTensor` contracts the second index, \((\operatorname{div} A)_i = \sum_j \partial_j A_{ij}\). CI5’s `divMat` contracts the first index. On symmetric matrices the two contractions agree, and every tensor to which the paper applies \(\operatorname{div}\) in the Euler–Reynolds system is symmetric.

## 1. Proposition 2.2, the sequence, the parameters

Proposition 2.2 (`p:iterate`) is one step. It takes a smooth Euler–Reynolds triple and one amplitude \(\delta \le 1\), and returns another smooth triple. It does not mention a sequence, and it does not mention a frequency \(\lambda_q\).

The sequence \((v_n, p_n, \mathring{R}_n)\) is built in the proof of Theorem 1.1 by applying the proposition at \(\delta_n = 2^{-n}\). The blueprint’s index \(q\) is this \(n\). The frequencies \(\lambda\) and \(\mu\) are chosen inside the step, in Section 8, after the triple is known. There is no formula for a sequence \(\lambda_n\).

### 1.1 The equations

Theorem 1.1 (`t:main`). Let \(e \colon [0,1] \to \mathbb{R}\) be smooth and positive. Then there exist continuous \(v \colon \mathbb{T}^3 \times [0,1] \to \mathbb{R}^3\) and \(p \colon \mathbb{T}^3 \times [0,1] \to \mathbb{R}\) such that
\[
\partial_t v + \operatorname{div}(v \otimes v) + \nabla p = 0, \qquad \operatorname{div} v = 0
\tag{1.1}
\]
in the sense of distributions, and
\[
\int_{\mathbb{T}^3} |v(x,t)|^2 \, dx = e(t) \qquad \text{for every } t \in [0,1].
\tag{1.2}
\]
The integral is Lebesgue measure on a fundamental domain, of volume \((2\pi)^3\). It is not the probability Haar measure used in CI2.

The distributional form, for every \(\varphi \in C_c^\infty(\mathbb{T}^3 \times (0,1); \mathbb{R}^3)\), is
\[
\int_0^1 \int_{\mathbb{T}^3} \bigl( \partial_t \varphi \cdot v + \nabla\varphi : v\otimes v + p \, \operatorname{div} \varphi \bigr) \, dx \, dt = 0,
\tag{1.4}
\]
together with \(\int_0^1 \int v \cdot \nabla \psi \, dx \, dt = 0\) for every scalar \(\psi \in C_c^\infty(\mathbb{T}^3 \times (0,1))\). The colon is the pairing dual to `divTensor`: \(\nabla\varphi : A = \sum_{i,j} \partial_j \varphi_i \, A_{ij}\), with \((v \otimes v)_{ij} = v_i v_j\). Test fields are not required to be divergence-free, so \(p\) stays in the equation. Support of the test functions is away from \(t \in \{0,1\}\): the note does not treat the initial-value problem (comment 6 of the introduction).

Definition 2.1 (`d:euler_reynolds`). Smooth \(v\), \(p\), \(\mathring{R}\) on \(\mathbb{T}^3 \times [0,1]\), with values in \(\mathbb{R}^3\), \(\mathbb{R}\) and the trace-free symmetric matrices \(\mathcal{S}^{3\times 3}_0\), solve the Euler–Reynolds system when
\[
\partial_t v + \operatorname{div}(v \otimes v) + \nabla p = \operatorname{div} \mathring{R}, \qquad \operatorname{div} v = 0.
\tag{2.1}
\]

### 1.2 Proposition 2.2

Proposition 2.2. Let \(e\) be as in Theorem 1.1. There exist constants \(\eta > 0\) and \(M > 0\) with the following property. Let \(0 < \delta \le 1\), and let \((v, p, \mathring{R})\) be a smooth solution of `(2.1)` such that
\begin{align}
\tfrac{3\delta}{4}\, e(t) \le e(t) - \int_{\mathbb{T}^3} |v|^2 \, dx \le \tfrac{5\delta}{4}\, e(t)
&& \text{for all } t \in [0,1], \tag{2.2} \\
\sup_{x,t} |\mathring{R}(x,t)| \le \eta \delta. \tag{2.3}
\end{align}
Then there is a smooth solution \((v_1, p_1, \mathring{R}_1)\) of `(2.1)` with
\begin{align}
\tfrac{3\delta}{8}\, e(t) \le e(t) - \int |v_1|^2 \, dx \le \tfrac{5\delta}{8}\, e(t)
&& \text{for all } t \in [0,1], \tag{2.4} \\
\sup_{x,t} |\mathring{R}_1| \le \tfrac12 \eta \delta, \tag{2.5} \\
\sup_{x,t} |v_1 - v| \le M \sqrt{\delta}, \tag{2.6} \\
\sup_{x,t} |p_1 - p| \le M \delta. \tag{2.7}
\end{align}
The source of `(2.7)` (`e:pressure_est`) has a stray opening bar, `\sup` wrapped in an unmatched absolute value. The inequality intended, and the one repeated for the sequence, is the supremum of \(|p_1 - p|\).

The constants depend on \(e\) and on the geometric data of Lemma 3.2, and on neither \(\delta\) nor the previous velocity. Their values are fixed in §1.4: \(\eta\) by `(4.6)`, and \(M > 1\) by `(4.7)`. Positivity of \(\eta\) uses \(\min e > 0\), which holds because \(e\) is smooth and positive on a compact interval, and \(r_0 > 0\) from Lemma 3.2. Sections 6 and 7 then choose the frequencies depending on the \(C^{m,\alpha}\) norms of the current triple; those norms do not appear in `(2.2)`–`(2.7)`.

### 1.3 The sequence \((v_n, p_n, \mathring{R}_n)\) and the parameters \(\delta_n\), \(\lambda_n\)

Start with \(v_0 = 0\), \(p_0 = 0\), \(\mathring{R}_0 = 0\) and \(\delta_0 = 1\). This triple solves `(2.1)`. The gap equals \(e(t)\), so `(2.2)` holds at \(\delta = 1\), and `(2.3)` holds because the stress is zero.

Apply Proposition 2.2 at \(\delta_n = 2^{-n}\). The output satisfies `(2.2)` and `(2.3)` at \(\delta_{n+1} = \delta_n / 2\). Unrolling the step gives, for every \(n\) and every \(t \in [0,1]\),
\begin{align}
\tfrac34 \, e(t) \, 2^{-n}
  \le e(t) - \int |v_n|^2 \, dx
  \le \tfrac54 \, e(t) \, 2^{-n},
  \tag{2.8} \\
\sup_{x,t} |\mathring{R}_n| \le \eta \, 2^{-n},
  \tag{2.9} \\
\sup_{x,t} |v_{n+1} - v_n| \le M \, 2^{-n/2},
  \tag{2.10} \\
\sup_{x,t} |p_{n+1} - p_n| \le M \, 2^{-n}.
  \tag{2.11}
\end{align}
`(2.8)` is `\label{e:energy_final}`. The next three lines of that `eqnarray` are unlabelled; their numbers are the count above. `(2.9)` is the bound on \(\|\mathring{R}_n\|_0\). `(2.10)` is the bound on \(\|v_{n+1} - v_n\|_0\). The energy gap is `(2.8)`.

At stage \(n\) the construction of Section 4 is run with two frequencies \(\lambda_n\) and \(\mu_n\) obeying
\[
\lambda_n,\; \mu_n,\; \lambda_n / \mu_n \in \mathbb{N}.
\tag{2.13}
\]
Section 8 sets \(\mu = \lambda^\beta\) up to this integrality, so only \(\mu_n \sim \lambda_n^\beta\), and takes \(\lambda_n\) large enough depending on \(e\), on \(\delta_n\), and on finitely many Hölder norms of \((v_n, \mathring{R}_n)\). The geometric frequency \(\lambda_0 > 1\) of Lemma 3.2 is chosen once, from \(N = 8\), and is not \(\lambda_n\). The spatial oscillation of the perturbation is \(e^{i \lambda_n k \cdot x}\) with \(|k| = \lambda_0\).

No estimate in the note produces a closed form such as a double-exponential ladder for \(\lambda_n\). The \(C^0\) bounds `(2.8)`–`(2.11)` close without one, because \(M\) and \(\eta\) are independent of \(n\). Derivative norms of \(v_n\) may grow with \(n\). The limit is continuous, and the note does not claim a Hölder exponent for it. The restriction \(\alpha < 1/3\) in Section 8 is a condition on an auxiliary Schauder exponent, not a regularity statement about \(v\).

### 1.4 The objects inside one step

The step adds a principal oscillation and a corrector,
\[
v_1 = v + w_o + w_c =: v + w.
\tag{2.12}
\]
The eight cosets of \((2\mathbb{Z})^3\) in \(\mathbb{Z}^3\) are \(\mathcal{C}_j\), \(j = 1,\ldots,8\). Fix \(\sqrt{3}/2 < c_1 < c_2 < 1\) and a cutoff \(\varphi \in C_c^\infty(B_{c_2}(0))\) with values in \([0,1]\), equal to \(1\) on \(B_{c_1}(0)\). Set \(\alpha_l(v) = \varphi(v - l) / \sqrt{\sum_k \varphi(v - k)^2}\) and
\[
\phi^{(j)}_k(v,\tau) = \sum_{l \in \mathcal{C}_j} \alpha_l(\mu v) \, e^{-i (k \cdot l / \mu) \tau}.
\]
Define
\[
\rho(t) = \frac{1}{3(2\pi)^3} \Bigl( e(t)\bigl(1 - \tfrac{\delta}{2}\bigr) - \int_{\mathbb{T}^3} |v|^2 \, dx \Bigr),
\qquad
R = \rho \, \mathrm{Id} - \mathring{R},
\]
and, with \(\gamma^{(j)}_k\) and \(B_k\) from Lemma 3.2 and Proposition 3.1,
\[
w_o(x,t) = \sqrt{\rho(t)} \sum_{j=1}^8 \sum_{k \in \Lambda_j}
  \gamma^{(j)}_k\Bigl(\frac{R(x,t)}{\rho(t)}\Bigr)
  \phi^{(j)}_k\bigl(v(x,t), \lambda t\bigr)
  B_k e^{i \lambda k \cdot x}.
\tag{4.5}
\]
From `(2.2)` the numerator of \(\rho\) is at least \(\delta e(t)/4\), so \(\rho(t) \ge \delta e(t) / (12 (2\pi)^3)\). The paper’s arithmetic then gives
\[
\eta = \frac{r_0}{24 (2\pi)^3} \min_{t \in [0,1]} e(t),
\tag{4.6}
\]
which puts \(R/\rho\) inside the ball where the \(\gamma^{(j)}_k\) are defined. The Leray projector of Definition 4.1 is \(\mathcal{Q} v = \nabla \phi + \fint v\), where \(\Delta \phi = \operatorname{div} v\) and \(\fint \phi = 0\), and \(\mathcal{P} = I - \mathcal{Q}\). Then \(w = \mathcal{P} w_o\), \(w_c = -\mathcal{Q} w_o\) and \(v_1 = v + w\). The pressure is
\[
p_1 = p - \tfrac12 |w_o|^2.
\tag{4.8}
\]
The Reynolds operator of Definition 4.2 is
\[
\mathcal{R} v = \tfrac14 \bigl( \nabla \mathcal{P} u + (\nabla \mathcal{P} u)^\top \bigr)
  + \tfrac34 \bigl( \nabla u + (\nabla u)^\top \bigr)
  - \tfrac12 (\operatorname{div} u) \, \mathrm{Id},
\]
where \(\Delta u = v - \fint v\) and \(\fint u = 0\). Lemma 4.3: \(\mathcal{R} v(x)\) is symmetric and trace-free, and \(\operatorname{div} \mathcal{R} v = v - \fint v\). Set
\[
\mathring{R}_1 = \mathcal{R}\bigl( \partial_t v_1 + \operatorname{div}(v_1 \otimes v_1) + \nabla p_1 \bigr).
\]
The argument of \(\mathcal{R}\) has mean zero, by the divergence theorem and by \(\fint \mathcal{P} w_o = 0\), so Lemma 4.3 puts \((v_1, p_1, \mathring{R}_1)\) into `(2.1)`.

## 2. Analytic estimates the step uses

Tags on a row record a gap between the proved Lean statement and the use in this step.

| Tag | Gap |
| --- | --- |
| P | Period. The paper and CI1 use \(e^{ik\cdot x}\) on \((\mathbb{R}/2\pi\mathbb{Z})^3\). CI2 and CI5 use \(e^{2\pi i \xi \cdot x}\) on \((\mathbb{R}/\mathbb{Z})^d\), and CI5 differentiates by the multiplier \(2\pi i \xi\). |
| L | Norm. CI5 bounds the \(\ell^1\) sum of Frobenius norms of Fourier coefficients. The paper bounds \(\|\,\cdot\,\|_0\) or \(\|\,\cdot\,\|_\alpha\) of the evaluated field. Lemma 3.2 uses the operator norm. |
| C | Scalars. CI5’s coefficients are complex, with no reality condition. The paper’s \(v\), \(p\) and \(\mathring{R}\) are real. |
| D | Kernel. CI5 gives \(\operatorname{div} \mathcal{R} f = f\) and a traceless output only when \(f\) is mean-zero and divergence-free. Mean zero alone leaves a gradient, and the trace need not vanish. The paper’s \(\mathcal{R}\) is traceless for every smooth vector field and inverts \(\operatorname{div}\) on every mean-zero field. |
| E | Domain of the mollifier. CI4 is on Euclidean \(\mathbb{R}^d\). This step never mollifies. |

Status `PROVED` means the cited theorem is the estimate, up to instantiating its hypotheses. `PARTIAL` means the cited theorem is the estimate on a different torus, or for frozen coefficients, and the step’s use still needs a lemma that is not in the files. `MISSING` means no theorem in CI1–CI5 is this estimate. A nearby theorem that does not imply the row is named in the status cell and does not raise the status to `PARTIAL`.

| # | Estimate | Where it is used | Source | Lean status |
| --- | --- | --- | --- | --- |
| 1 | For the Beltrami field `(3.1)`, \(\operatorname{div}(W \otimes W) = \nabla(\|W\|^2/2)\). The proof also gives \(\operatorname{curl} W = \lambda_0 W\) and \(\operatorname{div} W = 0\). Amplitudes are constant in the fast variable. | Fiberwise in the fast variable \(\xi\), with \((y,s,\tau)\) frozen, to obtain `(6.4)`: the fast divergence of \(W\otimes W - \tfrac12 \|W\|^2 \mathrm{Id}\) vanishes, so \(U_k k = \tfrac12 (\operatorname{tr} U_k) k\). | Proposition 3.1, `(3.2)` `e:Bequation`; the curl computation is in the proof of that proposition. `(6.4)` is `e:Uk`. | `PROVED` for frozen amplitudes on the \(2\pi\)-torus: `ConvexIntegration.Beltrami.beltrami_field_stationary_euler`, through `divTensor_sq_eq_grad`, `curl_field` and `divergence_field_eq_zero`. Reality and \(2\pi\)-periodicity are `ofReal_field` and `periodic_field`. The coefficient form `(6.4)` is `MISSING`. The paper’s normalisation \(\|A_k\| = 1/\sqrt{2}\) is not a hypothesis of the stationary identity. |
| 2 | \(\fint W \otimes W = \tfrac12 \sum_{\|k\|=\lambda_0} \|a_k\|^2 \bigl(\mathrm{Id} - \hat k \otimes \hat k\bigr)\), for \(\|B_k\| = 1\) and \(a_{-k} = \overline{a_k}\). | The \(\xi\)-average in the proof of Proposition 6.1, which produces the slow term \(R\) in `(6.3)`. The weights \(\|\phi^{(j)}_k\|^2\) are independent of \(k\) and are summed afterwards by row 4 and row 3. | Proposition 3.1, `(3.3)` `e:av_of_Bel`. | `PARTIAL`. `Unification.ConvexIntegration.BeltramiAverage.beltrami_average_unit` and `beltrami_average_matrix` are this identity for unit Beltrami vectors. Tag P: the integral is normalised Haar measure on \((\mathbb{R}/\mathbb{Z})^3\). The step needs the normalised average on \((\mathbb{R}/2\pi\mathbb{Z})^3\). `hinj` holds if each \(k\) is used once, which is the disjointness in row 3. `beltrami_average` keeps a factor \(\|B\|^2\) and is not the form in `(3.3)` until `hunit`. |
| 3 | For every \(N\), some \(r_0 > 0\) and \(\lambda_0 > 1\), \(N\) pairwise disjoint symmetric families \(\Lambda_j \subset \{\|k\| = \lambda_0\}\), and smooth positive \(\gamma^{(j)}_k\) on the operator-norm ball \(B_{r_0}(\mathrm{Id})\), with \(\gamma^{(j)}_k = \gamma^{(j)}_{-k}\), such that for every \(j\) and every \(R\) in that ball, \(R = \tfrac12 \sum_{k \in \Lambda_j} (\gamma^{(j)}_k(R))^2 (\mathrm{Id} - \hat k \otimes \hat k)\). The step takes \(N = 8\). Each family represents the whole matrix, not a share of it. | Defines \(w_o\) in `(4.5)`. The proof of Proposition 6.1 multiplies the \(j\)-th copy by \(\sum_{l \in \mathcal{C}_j} \alpha_l^2\) and sums \(j\), using \(\sum_l \alpha_l^2 = 1\), to replace the fast average by \(R\). | Lemma 3.2 (`l:split`), `(3.4)` `e:split`. Density of \(\mathbb{Q}^3 \cap \mathbb{S}^2\) is Proposition 3.3, used only inside the proof of the lemma. | `MISSING`. No `GeometricLemma.lean`. The blueprint’s CI3 paragraph is a smaller statement: one family, six directions spanning the symmetric matrices, coefficients linear in \(R\). One family does not supply the eight temporal phases. Tag L: the ball is in the operator norm, not the Frobenius norm of CI5. |
| 4 | \(\|\phi^{(j)}_k(v,\tau)\|^2 = \sum_{l \in \mathcal{C}_j} \alpha_l(\mu v)^2\), and \(\sum_{j=1}^8 \|\phi^{(j)}_k\|^2 = 1\). For each \(m \in \mathbb{N}\), \(\sup \|D^m_v \phi^{(j)}_k\| \le C(m) \mu^m\). | The weights in the average computation of Proposition 6.1. The derivative bound is the source of \(\|a_k\|_r \le C \mu^r\) in that proposition. | `(4.1)` `e:phisum`, `(4.2)` `e:phiestimate1`. | `MISSING`. Calculus of a fixed compactly supported partition of unity. Not a named input. |
| 5 | On the support of the active cutoff, \(\partial_\tau \phi^{(j)}_k + i(k \cdot v)\phi^{(j)}_k = ik \cdot (v - l/\mu) \phi^{(j)}_k\), and therefore \(\sup \|D^m_v(\partial_\tau \phi + i(k\cdot v)\phi)\| \le C(m,\|k\|) \mu^{m-1}\). The source is missing a closing parenthesis before the outer absolute value; the intended bound is the supremum of the absolute value of that derivative. | The transport cancellation. Proposition 6.1 records \(\|\partial_\tau a_k + i(k\cdot v)a_k\|_r \le C\mu^{r-1}\). Row 16 multiplies by \(\lambda\) and applies \(\mathcal{R}\). | `(4.3)` `e:nearest_l`, `(4.4)` `e:phiestimate2`. | `MISSING`. The active index \(l\) satisfies \(\|\mu v - l\| < 1\), so \(v - l/\mu\) is \(O(\mu^{-1})\). Not a named input. |
| 6 | \(\|w_o\|_0 \le \sqrt{M\delta}/2\) for some \(M > 1\) depending on \(e\) and on the geometric data, and not on \(\delta\), \(v\), \(\lambda\) or \(\mu\). | Gives `(2.6)` once row 14 is smaller than \(\sqrt{\delta}/2\), and gives `(2.7)` from `(4.8)` because \(\|w_o\|_0^2 / 2 \le M\delta/8\). Recalled as `(8.1)`. | `(4.7)` `e:est_wo`, from \(\rho \le \delta e\) (which follows from `(2.2)`) and the \(C^0\) bounds on \(\gamma^{(j)}_k\), \(\phi\) and \(B_k\) on the ball fixed by `(4.6)`. | `MISSING`. Elementary once rows 3 and 4 are known. The paper’s phrase “depending only on \(e\)” treats the geometric data as already chosen. |
| 7 | Proposition 6.1(i): the slow–fast coefficients of \(w_o = W(x,t,\lambda t,\lambda x)\) satisfy, for every \(r \ge 0\), \(\|a_k\|_r \le C\mu^r\), \(\|\partial_s a_k\|_r \le C\mu^{r+1}\), \(\|\partial_\tau a_k\|_r \le C\mu^r\), and \(\|\partial_\tau a_k + i(k\cdot v)a_k\|_r \le C\mu^{r-1}\). The constant depends on \(r,e,v,\mathring{R}\) and not on \((s,\tau)\) or \(\mu\). | Every Hölder bound on \(w_c\) and on \(\mathring{R}_1\) in Sections 6 and 7. | Proposition 6.1 (`p:W`); the decomposition is `(6.1)` `e:bigW` (the second line of that `align` is `(6.2)` and unlabelled). | `MISSING`. Chain rule from rows 4 and 5. CI1 and CI2 have constant coefficients only. |
| 8 | Proposition 6.1(ii): \(W \otimes W = R + \sum_{1 \le \|k\| \le 2\lambda_0} U_k e^{ik\cdot\xi}\), with the same derivative bounds on \(U_k\) as on \(a_k\), and with `(6.4)`. The source writes both \(U_k\) and \(U_k^\mu\) for these coefficients; there is one family. | The oscillation identity `(7.1)`: after `(6.4)` kills the fast divergence, \(\operatorname{div}(w_o \otimes w_o - \tfrac12 \|w_o\|^2\mathrm{Id} + \mathring{R})\) is a sum of slow derivatives of \(U_k\) times \(e^{i\lambda k\cdot x}\). | `(6.3)` `e:WoW`, `(6.4)` `e:Uk`. The average step cites `(3.3)`, `(4.1)` and `(3.4)`. | `MISSING` as a package. The frozen average is row 2; the frozen divergence form is row 1. The slow dependence and the sum over \(k\) up to \(2\lambda_0\) are not proved. |
| 9 | Lemma 4.3: \(\mathcal{R} v\) is symmetric and trace-free, and \(\operatorname{div} \mathcal{R} v = v - \fint v\). The trace computation is `(4.9)`. | Defines \(\mathring{R}_1\) and puts the new triple into `(2.1)`. The argument of \(\mathcal{R}\) is mean-zero and is not divergence-free. | Lemma 4.3 (`l:reyn`), Definition 4.2, `(4.9)` `e:div_of_Rv`. | `MISSING`. Tag D, and tag P. `inverseDivergence_transpose` gives symmetry for a different symbol. `inverseDivergence_traceless` and `div_inverseDivergence_eq` add the hypothesis that the input is divergence-free. `div_inverseDivergence` is the mean-zero identity with a gradient remainder, for that other symbol, on coefficient families. None of these is Lemma 4.3. |
| 10 | Hölder interpolation: for \(r \ge s \ge 0\), \([f]_s \le C\bigl(\varepsilon^{r-s}[f]_r + \varepsilon^{-s}\|f\|_0\bigr)\). Product: for \(1 \ge r \ge 0\), \([fg]_r \le C\bigl([f]_r\|g\|_0 + \|f\|_0[g]_r\bigr)\). | The proof of `(5.11)`, and the bound \(\|w_o\|_\alpha \le C\lambda^\alpha\) inside the proof of row 20. | `(5.1)` `e:Holderinterpolation`, `(5.2)` `e:Holderproduct`. | `MISSING` from CI1–CI5. CI4 uses Mathlib’s `nnHolderNorm` as the seminorm \([f]_\alpha\); it does not prove these two inequalities. |
| 11 | Periodic Schauder estimate for the Laplacian. For \(\alpha \in (0,1)\) and \(m \in \mathbb{N}\) there is \(C(\alpha,m)\) such that the mean-zero solutions of \(\Delta \phi = f\) and \(\Delta \psi = \operatorname{div} F\) satisfy \(\|\phi\|_{m+2+\alpha} \le C\|f\|_{m+\alpha}\) and \(\|\psi\|_{m+1+\alpha} \le C\|F\|_{m+\alpha}\). | Proves rows 12 and `(5.11)`. | Proposition 5.1 (`p:GT`), `(5.3)` `e:GT_laplace`. Cited to Gilbarg–Trudinger, Chapter 4, by a cutoff from \(\mathbb{T}^3\) to a potential-theoretic solution on \(\mathbb{R}^3\), plus an \(L^2\) bound from Parseval and interior harmonic estimates. The reduction is a sketch. | `MISSING`. |
| 12 | \(\|\mathcal{Q} v\|_{m+\alpha} \le C\|v\|_{m+\alpha}\), \(\|\mathcal{P} v\|_{m+\alpha} \le C\|v\|_{m+\alpha}\), \(\|\mathcal{R}(\operatorname{div} A)\|_{m+\alpha} \le C\|A\|_{m+\alpha}\), \(\|\mathcal{R}\mathcal{Q}(\operatorname{div} A)\|_{m+\alpha} \le C\|A\|_{m+\alpha}\). Also \(\|\mathcal{R} v\|_{m+1+\alpha} \le C\|v\|_{m+\alpha}\). | \(\mathcal{Q}\) in row 14; \(\mathcal{P}\) in the proof of Corollary 5.3; \(\mathcal{R}\operatorname{div}\) in row 20; \(\mathcal{R}\mathcal{Q}\operatorname{div}\) in row 19. The full-derivative bound on \(\mathcal{R}\) is `(5.6)` and is not cited again in Sections 6–8; the high-frequency gain actually used is row 13. | `(5.4)` `e:Schauder_Q`, `(5.5)` `e:Schauder_P`, `(5.6)` `e:Schauder_R`, `(5.7)` `e:Schauder_Rdiv`, `(5.8)` `e:Schauder_RQdiv`, the five rows of one `eqnarray`. | `MISSING`. `(5.4)`–`(5.7)` are consequences of row 11 and the definitions of \(\mathcal{P}\), \(\mathcal{Q}\), \(\mathcal{R}\). `(5.8)` needs row 15. |
| 13 | Let \(k \in \mathbb{Z}^3 \setminus \{0\}\) and \(\lambda \ge 1\). Then \(\bigl\|\int a(x) e^{i\lambda k\cdot x}\, dx\bigr\| \le [a]_m \lambda^{-m}\). The proof integrates by parts \(m\) times. The constant in the source is \(1\); the integral of the remainder is bounded by the volume \((2\pi)^3\) times a constant depending on \(m\) and on \(\|k\| \ge 1\). The formal statement has to carry a constant \(C(m,\|k\|)\). For the solution of \(\Delta \phi_\lambda = a e^{i\lambda k\cdot x} - \fint a e^{i\lambda k\cdot x}\), \(\|\nabla \phi_\lambda\|_\alpha \le C\lambda^{\alpha-1}\|a\|_0 + C\lambda^{\alpha-m}[a]_m + C\lambda^{-m}[a]_{m+\alpha}\). The same bound holds for \(\|\mathcal{R}(a e^{i\lambda k\cdot x})\|_\alpha\). | `(5.10)` with \(m = 1\) in row 17. Corollary 5.3 in row 16 (\(m = 2\) and \(m = 1\)), row 18 (\(m = 1\)) and row 21 (\(m = 1\)). | Proposition 5.2 (`p:schauder`), `(5.10)` `e:average`, `(5.11)` `e:schauder`. Corollary 5.3 (`c:schauder`) is the display after that proposition; the source leaves it unnumbered. | `MISSING`. Tags L, C, D, P against the nearest proved gain: `Unification.ConvexIntegration.InverseDivergence.inverseDivergence_l1_estimate` says that if every frequency of a complex coefficient family satisfies \(\|\xi\| \ge \mu > 0\), then the \(\ell^1\) sum of the Frobenius norms of the coefficients of `inverseDivergence` is at most \(\|f\|_{\ell^1}/(\pi\mu)\). The field \(a(x)e^{i\lambda k\cdot x}\) is not a single mode unless \(a\) is constant, so the hypothesis \(\|\xi\| \ge \lambda\) fails, and an \(\ell^1\) bound on coefficients does not give \(\|\,\cdot\,\|_\alpha\). The symbol is not \(\mathcal{R}\). |
| 14 | \(\|w_c\|_\alpha \le C \mu \lambda^{\alpha-1}\). The representation \(w_c = \lambda^{-1} \mathcal{Q} u_c\) uses \(k \cdot B_k = 0\). | Absorbs the corrector into `(2.6)`, into the energy error (row 17), and into rows 19 and 20. | Lemma 6.2, `(6.5)` `e:w_c_est`, via `(6.6)` `e:w_cu_c` and `(5.4)`. | `MISSING`. The pointwise identity \(k \cdot B_k = 0\) is part of `ConvexIntegration.Beltrami`’s data (`dotProduct_eq_zero_of_beltrami` when \(\lambda \ne 0\)). The Hölder bound is not. |
| 15 | If \(\Delta\Delta u_i = \partial_i \sum_{j,n} \partial_{jn}^2 A_{jn}\) and \(\fint u = 0\), then \(\|u\|_{m+1+\alpha} \le C\|A\|_{m+\alpha}\). | Used only to prove `(5.8)`. | `(5.9)` `e:Schauder_biLaplace`, in the proof of Proposition 5.1. Cited to Simon, Calc. Var. PDE 5 (1997), Theorem 1, or to the potential theory of Gilbarg–Trudinger with the fundamental solution of \(\Delta^2\). | `MISSING`. |
| 16 | Transport: \(\|\mathcal{R}(\partial_t w_o + v\cdot\nabla w_o)\|_\alpha \le C\bigl(\lambda^\alpha/\mu + \mu^2\lambda^{\alpha-1}\bigr)\). | One of the three pieces of `(7.1)`. Contributes \(\lambda^{\alpha-\beta}\) and \(\lambda^{\alpha+2\beta-1}\) after \(\mu = \lambda^\beta\). | Lemma 7.1, `(7.2)` `e:transport`. The splitting is `(7.1)` `e:reynolds-parts`. | `MISSING`. Follows from row 7, row 5 and Corollary 5.3 with \(m = 2\) on the fast time derivative and \(m = 1\) on the slow derivative. |
| 17 | Energy: \(\bigl\|e(t)(1 - \delta/2) - \int \|v_1\|^2 \, dx\bigr\| \le C\mu\lambda^{\alpha-1}\). The trace identity used here is \(\operatorname{tr} R = 3\rho = (2\pi)^{-3}\bigl(e(t)(1-\delta/2) - \int \|v\|^2\bigr)\). | Upgrades to `(2.4)` once \(C\lambda^{\alpha+\beta-1} \le \tfrac18 \delta \min e\). The room of \(\delta e/8\) is \(\tfrac12\delta e - \tfrac38\delta e\). | Lemma 6.3, `(6.7)` `e:energy`, from `(6.3)`, `(5.10)` and row 14. | `MISSING`. The factor \((2\pi)^3\) is the volume. Replacing the integral by CI2’s probability Haar measure drops this factor and breaks \(\rho\). Tag P. |
| 18 | Oscillation: \(\|\mathcal{R}(\operatorname{div}(w_o\otimes w_o - \tfrac12 \|w_o\|^2 \mathrm{Id} + \mathring{R}))\|_\alpha \le C\mu^2\lambda^{\alpha-1}\). The source is missing a closing parenthesis before \(\|_\alpha\). | The second piece of `(7.1)`. | Lemma 7.2, `(7.3)` `e:oscillation`, from row 8 and Corollary 5.3 with \(m = 1\). | `MISSING`. |
| 19 | Error I: \(\|\mathcal{R}(\partial_t w_c)\|_\alpha \le C\mu^2\lambda^{\alpha-1}\). | Third piece of `(7.1)`. | Lemma 7.3, `(7.4)` `e:error1`, from `(6.6)` and `(5.8)`. | `MISSING`. |
| 20 | Error II: \(\|\mathcal{R}(\operatorname{div}(v_1\otimes w_c + w_c\otimes v_1 - w_c\otimes w_c))\|_\alpha \le C\mu\lambda^{2\alpha-1}\). The proof uses \(\|w_o\|_\alpha \le C\lambda^\alpha\). | Third piece of `(7.1)`. Contributes \(\lambda^{2\alpha+\beta-1}\). | Lemma 7.4, `(7.5)` `e:error2`, from row 14, row 10 and `(5.7)`. | `MISSING`. |
| 21 | Error III: \(\|\mathcal{R}(\operatorname{div}(v \otimes w_o))\|_\alpha \le C\mu^2\lambda^{\alpha-1}\). Here \(k \cdot B_k = 0\) removes the fast divergence of \(v \otimes w_o\). | Third piece of `(7.1)`. | Lemma 7.5, `(7.6)` `e:error3`, from Corollary 5.3 with \(m = 1\). | `MISSING`. The algebraic cancellation \(k \cdot B_k = 0\) is the CI1 hypothesis; the Hölder bound is not. |
| 22 | With \(\mu = \lambda^\beta\) and \(1 \le \mu \le \lambda\), \(\|\mathring{R}_1\|_\alpha \le C\bigl(\lambda^{\alpha-\beta} + \lambda^{\alpha+2\beta-1} + \lambda^{2\alpha+\beta-1}\bigr)\). Any \(\alpha,\beta\) with \(\alpha < \beta\) and \(\alpha + 2\beta < 1\) make the right-hand side smaller than \(\tfrac12\eta\delta\) for large \(\lambda\), and make rows 14 and 17 smaller than the thresholds in Section 8. Such exponents exist only for \(\alpha < 1/3\). | End of the proof of Proposition 2.2. Chooses \(\lambda_n\) at each stage. | Section 8, the display before `(8.2)`, and `(8.2)` `e:alphabeta`. The smallness thresholds are \(C\lambda^{\alpha+\beta-1} \le \sqrt{\delta}/2\) for the velocity and \(C\lambda^{\alpha+\beta-1} \le \tfrac18\delta\min e\) for the energy. | `MISSING`. Arithmetic from rows 16–21 once \(\lambda,\mu\) satisfy `(2.13)`. |

### What CI4 and CI5 proved, and why it does not fill a row

CI4, `Unification.ConvexIntegration.Mollify`, on `EuclideanSpace ℝ (Fin d)` with Lebesgue measure:

- `mollify_holder_sup_le`: \(\|f - f * \varphi_\ell\|_\infty \le \bigl(\int \varphi(y)\|y\|^\alpha\, dy\bigr) \ell^\alpha [f]_\alpha\) for \(0 < \alpha\) and \(0 < \ell\).
- `mollify_commutator_sup_le`: the Constantin–E–Titi commutator is at most \(\bigl(\int \varphi\|y\|^{2\alpha} + \bigl(\int \varphi\|y\|^\alpha\bigr)^2\bigr) \ell^{2\alpha} [f]_\alpha [g]_\alpha\).

The step starts from a smooth triple and returns a smooth triple. No mollification occurs in Sections 2–8. The commutator is cited in the introduction for the energy-conservation half of Onsager’s statement, which is `(1.3)` and is not an input. Tag E. Using either theorem as a substitute for a row above would be a false citation.

CI5, `Unification.ConvexIntegration.InverseDivergence`, any dimension, on finitely supported complex coefficient families, derivative multiplier \(2\pi i\xi\):

- `inverseDivergence_transpose`: the output is symmetric.
- `inverseDivergence_traceless`: the output is traceless when the input is divergence-free.
- `div_inverseDivergence`: if \(f\) is mean-zero, \(\operatorname{div} \mathcal{R} f = f + \nabla(\Delta^{-1} \operatorname{div} f)\).
- `div_inverseDivergence_eq`: if \(f\) is mean-zero and divergence-free, \(\operatorname{div} \mathcal{R} f = f\).
- `inverseDivergence_l1_estimate`: if \(\|\xi\| \ge \mu > 0\) on the support, the \(\ell^1\) Frobenius norm of the output is at most \(\|f\|_{\ell^1}/(\pi\mu)\).
- `eval_periodic`, `hasDerivAt_eval_line`: evaluation is \(\mathbb{Z}^d\)-periodic and the formal derivative is the partial derivative along coordinate lines.

The operator is \(R = \nabla u + (\nabla u)^\top\) with \(\Delta u = f\), symbol \(-i(\xi \otimes v + v \otimes \xi)/(2\pi \|\xi\|^2)\). Definition 4.2 is a different combination of \(\nabla u\) and \(\nabla \mathcal{P} u\), built so that the output is traceless for fields that are not divergence-free. The residual \(\partial_t v_1 + \operatorname{div}(v_1\otimes v_1) + \nabla p_1\) is mean-zero and is not divergence-free, so `div_inverseDivergence_eq` and `inverseDivergence_traceless` do not apply to it. Moving the gradient remainder into the pressure is a different arrangement from the one in Section 4; it is not a reading of Lemma 4.3. Tags P, L, C, D. `inverseDivergence_l1_estimate` is the constant-coefficient \(\ell^1\) gain for this other operator. It does not imply row 13.

CI7, as described in the blueprint, is the frozen-coefficient case of the average in row 8. It is not an input. The variable-coefficient identity is row 8 itself.

## 3. Named inputs

CI8’s theorem is Theorem 1.1, proved by proving Proposition 2.2 and then running Section 4 of this note. A hypothesis may enter only if the file still contains the construction of \(w_o\), the splitting `(7.1)`, the passage from rows 6, 14 and 16–22 to `(2.4)`–`(2.7)`, and the convergence. Three hypotheses meet that condition. Each is stated at the strength the step uses.

**N1. Geometric lemma, \(N\) families.** Source: Lemma 3.2, `(3.4)`. For every natural number \(N\) there exist \(r_0 > 0\), \(\lambda_0 > 1\), pairwise disjoint \(\Lambda_j \subset \{k \in \mathbb{Z}^3 : \|k\| = \lambda_0\}\) for \(j = 1,\ldots,N\), and functions \(\gamma^{(j)}_k \in C^\infty(B_{r_0}(\mathrm{Id}))\) with positive values, such that \(k \in \Lambda_j\) implies \(-k \in \Lambda_j\) and \(\gamma^{(j)}_k = \gamma^{(j)}_{-k}\), and such that for every \(j\) and every symmetric \(R\) with \(\|R - \mathrm{Id}\| < r_0\),
\[
R = \frac12 \sum_{k \in \Lambda_j} \bigl(\gamma^{(j)}_k(R)\bigr)^2 \Bigl(\mathrm{Id} - \frac{k}{\|k\|}\otimes\frac{k}{\|k\|}\Bigr).
\]
The norm is the operator norm. CI8 applies this at \(N = 8\). Proposition 3.1’s vectors \(A_k\), \(B_k\) for this fixed \(\lambda_0\) are part of the same input: \(A_k \in \mathbb{R}^3\), \(A_k \cdot k = 0\), \(\|A_k\| = 1/\sqrt{2}\), \(A_{-k} = A_k\), and \(B_k = A_k + i \hat k \times A_k\). Then \(\|B_k\| = 1\) and \(B_{-k} = \overline{B_k}\), which is the normalisation row 2 requires. Discharging N1 is the job of CI3. The blueprint’s one-family linear decomposition does not discharge it.

**N2. Laplacian Schauder estimate on \(\mathbb{T}^3\).** Source: Proposition 5.1, `(5.3)`; Gilbarg–Trudinger, *Elliptic partial differential equations of second order*, Classics in Mathematics, Springer, 2001, Chapter 4. For every \(\alpha \in (0,1)\) and every \(m \in \mathbb{N}\) there is a constant \(C(\alpha,m)\) such that if \(\phi, \psi \colon \mathbb{T}^3 \to \mathbb{R}\) are the unique solutions of \(\Delta\phi = f\) and \(\Delta\psi = \operatorname{div} F\) with mean zero, then \(\|\phi\|_{m+2+\alpha} \le C\|f\|_{m+\alpha}\) and \(\|\psi\|_{m+1+\alpha} \le C\|F\|_{m+\alpha}\). The torus is the \(2\pi\)-torus. The cutoff argument in the proof of Proposition 5.1 is not this statement; the statement is the periodic estimate.

**N3. Bi-Laplace estimate on \(\mathbb{T}^3\).** Source: `(5.9)`, same proof, cited there to Simon, L., *Schauder estimates by scaling*, Calc. Var. Partial Differential Equations 5 (1997), 391–407, Theorem 1. For every \(\alpha \in (0,1)\) and \(m \in \mathbb{N}\) there is \(C(\alpha,m)\) such that if \(u \colon \mathbb{T}^3 \to \mathbb{R}^3\) has mean zero and \(\Delta\Delta u_i = \partial_i \sum_{j,n} \partial_{jn}^2 A_{jn}\), then \(\|u\|_{m+1+\alpha} \le C\|A\|_{m+\alpha}\).

From N2 and N3 the file proves `(5.4)`–`(5.8)`, Proposition 5.2, Corollary 5.3 and Lemma 4.3. Rows 4–10, 12–14 and 16–22 are proved in the file, not assumed. Row 11 is N2 and row 15 is N3. The period translation that turns `beltrami_average_unit` into the normalised average on \((\mathbb{R}/2\pi\mathbb{Z})^3\) is a lemma of the file: if \(y = x/(2\pi)\), normalised Haar integrals of the corresponding characters agree, and derivatives pick up the constant factor from the chain rule. Until that lemma is written, row 2 stays `PARTIAL`.

An admissible larger input, still compatible with the file having to prove `(7.1)` and rows 16–22, is to assume Corollary 5.3, `(5.10)` with an explicit constant, and `(5.4)`, `(5.7)`, `(5.8)`, instead of N2 and N3. That package is Proposition 5.1 and Proposition 5.2. It is not smaller than N2 and N3 in mathematical content. It is the package to use only if the bi-Laplace estimate is refused and the oscillatory bound is taken in its place. N1 remains in either case.

The following hypotheses would make the theorem hollow. They are the theorem, or they delete the only part of the argument that uses the Beltrami building blocks.

- Proposition 2.2 as a hypothesis. The file would then prove the Cauchy argument of Section 4. That argument uses none of the oscillation, and it is the content of CI6 together with the elementary limit of the energy gap.
- Theorem 1.1 as a hypothesis.
- Existence of some triple \((v_1, p_1, \mathring{R}_1)\) satisfying `(2.4)`–`(2.7)`, with no construction.
- Rows 14, 17, 16, 18, 19, 20 and 21 as a block of hypotheses. What remains is the choice of \(\alpha\), \(\beta\) and \(\lambda\) in Section 8. The identity `(6.3)` is then never called.
- Treating `inverseDivergence_l1_estimate` as a proof of row 13 or of row 18.

Rows 4, 5 and 10 are calculus. Assuming them does not hollow the theorem; they should still be proved rather than named, because they have no external source beyond this construction.

## 4. From the proposition to a continuous solution with energy \(e(t)\)

The convergence is the proof of Theorem 1.1 in the source, with the integral identified explicitly. It calls CI6 for the passage in `(2.1)` and does not call CI6 for the energy.

### 4.1 The Cauchy argument

Let \(\eta\) and \(M\) be the constants of Proposition 2.2 for the given \(e\). They do not depend on \(n\). Construct \((v_n, p_n, \mathring{R}_n)\) as in §1.3, each triple smooth and solving `(2.1)`, with `(2.8)`–`(2.11)`.

The numerical series \(\sum_n M 2^{-n/2}\) and \(\sum_n M 2^{-n}\) converge. Therefore \((v_n)\) and \((p_n)\) are uniformly Cauchy in \(C(\mathbb{T}^3 \times [0,1])\) and converge uniformly to continuous limits \(v\) and \(p\). From `(2.9)`, \(\mathring{R}_n\) converges uniformly to \(0\).

### 4.2 The energy profile

`(2.8)` gives \(\bigl\|e(t) - \int |v_n(x,t)|^2 \, dx\bigr\| \le \tfrac54 e(t) \, 2^{-n}\). The right-hand side tends to \(0\), so \(\int |v_n|^2 \, dx \to e(t)\) at every \(t\).

Uniform convergence on a domain of finite measure \((2\pi)^3\) gives \(\int |v_n|^2 \, dx \to \int |v|^2 \, dx\). Hence `(1.2)`. This identification is not part of CI6. The measure is the measure in `(1.2)`, the same one that appears in \(\rho\).

If \(e(t_1) \ne e(t_2)\), then \(t \mapsto \int |v|^2 \, dx\) is not constant, so the solution does not obey the \(C^1\) conservation law
\[
\frac{d}{dt} \int_{\mathbb{T}^3} \tfrac12 |v|^2 \, dx = 0.
\tag{1.3}
\]
If \(e\) is strictly decreasing, \(\tfrac12 \int |v|^2\) is strictly decreasing. That is the sense in which the note calls the solution dissipative. No rate is claimed. The factor \(\tfrac12\) is the kinetic energy of the introduction; the prescribed profile in `(1.2)` is the integral without it.

### 4.3 The CI6 interface

CI6 is invoked only for the following statement. The carrier is CI1’s: maps on \(\mathbb{R}^3\), periodic of period \(2\pi\) in each coordinate, time interval \([0,1]\). It is not `Unification.ConvexIntegration.BeltramiAverage.Torus`, whose period is \(1\).

A triple \((v, p, \mathring{R})\) of the regularity below is a distributional Euler–Reynolds solution when, for every \(\varphi \in C_c^\infty(\mathbb{T}^3 \times (0,1); \mathbb{R}^3)\) and every \(\psi \in C_c^\infty(\mathbb{T}^3 \times (0,1))\),
\begin{align*}
\int_0^1\int_{\mathbb{T}^3}
  \bigl(\partial_t\varphi\cdot v + \nabla\varphi : (v\otimes v) + p\,\operatorname{div}\varphi\bigr)\,dx\,dt
  &= \int_0^1\int_{\mathbb{T}^3} \nabla\varphi : \mathring{R}\, dx\, dt, \\
\int_0^1\int_{\mathbb{T}^3} v\cdot\nabla\psi\, dx\, dt &= 0,
\end{align*}
with the colon dual to `divTensor` as in §1.1, and with \(\mathring{R}(x,t)\) symmetric.

CI6 provides two facts.

1. A smooth solution of the classical system `(2.1)` satisfies the distributional identities, with this sign. The integration by parts that moves \(\partial_t\) and \(\operatorname{div}\) onto the test function is part of CI6.
2. Passage to the limit. If each \((v_n, p_n, \mathring{R}_n)\) is a smooth solution of `(2.1)`, if \(v_n \to v\) uniformly, if \(p_n \to p\) in \(L^1(\mathbb{T}^3 \times [0,1])\), and if \(\mathring{R}_n \to 0\) uniformly, then \((v, p)\) satisfies `(1.4)` and the distributional condition \(\operatorname{div} v = 0\).

The iteration supplies uniform convergence of \(p_n\), which is stronger than \(L^1\). The \(L^1\) hypothesis is the one in the blueprint; weakening the hypothesis on \(v_n\) from uniform to \(L^1\) is not admissible, because the quadratic term \(v\otimes v\) uses the uniform limit. CI6 must keep \(p\) in the weak form. Recovering \(p\) from \(-\Delta p = \operatorname{div}\operatorname{div}(v\otimes v)\), equation `(1.5)`, from a merely continuous \(v\), does not give a continuous pressure. The pressure passed to the limit is the sequence \(p_n\) built by `(4.8)`, not a pressure rebuilt from \(v\).

Applying fact 2 to the sequence of §4.1 yields a continuous weak solution of `(1.1)`. Combined with §4.2 this is Theorem 1.1.

CI6’s blueprint statement on \(\mathbb{T}^d \times [0,T]\) may be proved for general \(d\) and \(T\). The call from CI8 is \(d = 3\), period \(2\pi\), \(T = 1\). The extension to \([0,\infty)\) mentioned in comment 5 of the introduction, which needs \(e\) and its derivatives bounded and \(e \ge c_0 > 0\), is not proved in the note and is not part of this interface.
