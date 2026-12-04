# The S³ Closure No-Go Without Compact Type: Full Text Proof

Status: independent second-model text proof, no Lean, not refereed; revised after a hostile
second-model review (verdict **CORRECT-WITH-FIXES**; every fix applied — see the Review record at
the end). Derived against the target in the task brief; the compact-type proof `S3_NOGO_PROOF.md`
(worktree `s3-nogo-lean`, same repository) is cited for two inputs (§1) and was NOT used as a
template for the new steps (§3–§7 differ from it in mechanism). Headline: **the compact-type
(ad-invariant metric) hypothesis is replaced by SO(4)-invariant norms (hypothesis 0 below), and
under that replacement the full no-go survives.** The theorem is not metric-free: for norms
uncoupled from the SO(4)-symmetry the question is open (§0.1, §11.1). Neither an invariant Levi
factor (Taft/Mostow) nor a bound on the derived length of the radical is needed — see §8 for why
the route suggested in the brief stalls and what replaces it.

**Words.** "2D"/"3D" name the record domain as in `SIM_DELTA.md`, never the system. The record
domain here is S³.

## 0. Class and theorem

Let `X = SVect(S³)` be the real Lie algebra of smooth divergence-free vector fields on the round
unit S³ with the vector-field bracket and the L² norm, `X_fin ⊂ X` the SO(4)-finite fields (finite
sums of vectors in finite-dimensional SO(4)-invariant subspaces). SO(4) acts on `X` by Lie-algebra
automorphisms preserving the L² norm.

A **closure family** (no compact-type assumption) is a sequence of finite-dimensional real Lie
algebras `g_N` with linear maps `p_N : X → g_N` such that:

0. **Invariantly normed.** Each `g_N` carries an inner product `⟨·,·⟩_N` whose norm is used in
   hypotheses 3–4, and SO(4) acts continuously on `g_N` by Lie-algebra automorphisms that are
   isometries of `⟨·,·⟩_N`. *No ad-invariance of `⟨·,·⟩_N` is assumed.* (Remark 0.1: isometry can
   be weakened to `sup_{N,k} ‖ρ_N(k)‖_op < ∞`.)
1. **Equivariant.** `p_N(k·f) = k·p_N(f)` for all `k ∈ SO(4)`.
2. **Surjective.** `p_N` restricted to `X_fin` is onto `g_N`.
3. **Word-consistent.** For every fixed Lie word `w(x₁,…,x_k)` and fixed `f₁,…,f_k ∈ X`,
   `‖p_N(w(f₁,…,f_k)) − w(p_N f₁,…,p_N f_k)‖ → 0`.
4. **L²-convergent.** `‖p_N f‖ → ‖f‖_{L²}` for every `f ∈ X`.

**Theorem (S³ closure no-go, SO(4)-invariant norms).** No closure family exists on S³. In full,
as the surviving statement: no sequence of finite-dimensional real Lie algebras `g_N` with
SO(4)-invariant inner products (ad-invariance not assumed) and linear maps
`p_N : SVect(S³) → g_N` exists such that SO(4) acts by isometric Lie-algebra automorphisms,
`p_N` is equivariant and surjective from the SO(4)-finite fields,
`‖p_N[f,g] − [p_N f, p_N g]‖ → 0` for all fixed `f, g`, and `‖p_N f‖ → ‖f‖_{L²}` for all fixed
`f`. ("SO(4)-invariant" may be weakened to the uniform bound `sup_{N,k} ‖ρ_N(k)‖_op < ∞` of
Remark 0.1; the hypothesis belongs in the theorem's name and is kept there.)

Notes on the statement.
- No positive ad-invariant inner product is assumed anywhere: `g_N` may have any Levi–Malcev
  structure — non-compact simple factors, nilpotent or solvable radicals of any derived length.
- `dim g_N → ∞` is **not** assumed; the theorem forbids the family outright (as in the
  compact-type case, hypothesis 4 forces dimensions to grow, and the contradiction appears at one
  sufficiently large `N`).
- Only the length-2 word `w = [x₁,x₂]` of hypothesis 3 is used.
- Spin(4) version: every type that can occur below has `a + b ∈ ℤ` (step 1), so a Spin(4) action
  with the same hypotheses factors through SO(4) on all of `g_N`; the statement is unchanged.

### 0.1 Why hypothesis 0 is stated, and what it costs

Hypotheses 3–4 are convergence statements in some norm on `g_N`; with no metric given by the
algebra (the compact-type class used its ad-invariant one), the norm must be named. If the norms
were completely arbitrary — uncoupled from the SO(4)-action — the isotypic decomposition of `g_N`
could be arbitrarily ill-conditioned, and "‖v_N‖ → 0" would say nothing about the components of
`v_N`; we found no way to extract any contradiction in that generality, and we do not claim one
(§11, weakest step 1). Two mitigations:

- **The hypothesis is inherited, and uniformity in `N` is its entire content.** Upstairs the L²
  norm on `SVect(S³)` is SO(4)-invariant and `p_N` is equivariant, so coupled norms are the
  natural class. For each **fixed** `N`, averaging any inner product `⟨·,·⟩_N` over the compact
  SO(4) (Haar measure) gives an SO(4)-invariant inner product equivalent to it — that much is
  free: `C_N⁻¹ ‖v‖ ≤ ‖v‖_avg ≤ C_N ‖v‖` with `C_N := sup_k ‖ρ_N(k)‖_op < ∞` by compactness
  (computed; two lines — the upper bound is the definition of `C_N` under the integral, the lower
  bound is `‖v‖ = ‖ρ_N(k)⁻¹ ρ_N(k) v‖ ≤ C_N ‖ρ_N(k) v‖`, since `ρ_N(k)⁻¹ = ρ_N(k⁻¹)` is also in
  the supremum). What is **not** free is uniformity: nothing in hypotheses 1–4, stated
  for arbitrary norms, bounds `C_N` as `N → ∞`, and without a uniform constant the convergences
  of hypotheses 3–4 do **not** survive the change to the averaged norms. If
  `C := sup_{N,k} ‖ρ_N(k)‖_op < ∞`, they do survive in the form the proof needs: hypothesis 3
  survives verbatim (a sequence tending to 0 tends to 0 in uniformly equivalent norms), and
  hypothesis 4 survives as the two-sided bound
  `C⁻¹ ‖f‖_{L²} ≤ liminf ‖p_N f‖_avg ≤ limsup ‖p_N f‖_avg ≤ C ‖f‖_{L²}` — and inspection of
  §6–§7 shows each use of hypothesis 4 needs only the appropriate one-sided bound, never the
  exact limit in the invariant norm (in §6, `liminf ‖p_N h₀‖_avg ≥ C⁻¹‖h₀‖_{L²} > 0` against an
  upper bound `→ 0`; in §7, an upper bound on `‖p_N h‖_avg` against
  `liminf ‖[p_N h, p_N h′]‖_avg ≥ C⁻¹‖[h,h′]‖_{L²} > 0`). So the uniform bound of Remark 0.1 suffices; it does not hold
  automatically, which is why hypothesis 0 (or that bound) is stated in the theorem's name. The
  isometric case is kept in the statement for readability.
- **Orbit-uniform convergence suffices.** If hypotheses 3–4 hold uniformly over SO(4)-orbits of
  the fixed inputs (for fixed `N` this is automatic by continuity; the content is uniformity in
  `N`), the same averaging works with no boundedness assumption: for `f ∈ X_fin` the orbit `{k·f}`
  lies in a fixed finite-dimensional invariant subspace `W`, and `sup_N sup_{w ∈ W, ‖w‖≤1} ‖p_N w‖
  < ∞` follows from pointwise boundedness on a basis of `W`, so dominated convergence applies to
  the averaged norms. Any construction with a drop of regularity in `N` satisfies this.

## 1. Imported inputs (cited; everything else is proved here)

**(I1) Record content and multiplicity one** (`S3_NOGO_PROOF.md` §1, Proposition 1 and its
Consequence; USES CITED THEOREM, sure — the proof there is Peter–Weyl + Clebsch–Gordan + Hodge
orthogonality, cross-checked against the curl spectrum of Ikeda–Taniguchi 1978 / Bär 2019).
As a complex SO(4)-module, `X_fin ⊗ ℂ ≅ ⊕_{(a,b) ∈ A} V_{a,b}` with
`A = {(a,b) ∈ (½ℕ)² : |a−b| = 1}`, each type exactly once; `V_{a,b}` has dimension
`(2a+1)(2b+1)`, every `(a,b) ∈ A` has a real form `U_{a,b}` (real irreducible of real type), and
`X_fin = ⊕_A U_{a,b}`. Consequently (Schur + complete reducibility of continuous finite-dimensional
representations of the compact SO(4); this consequence uses hypotheses 1–2 only, no metric):

> every SO(4)-type of `g_N` lies in `A` and occurs at most once, and `g_N` has no nonzero
> SO(4)-fixed vector. The same holds for every quotient of `g_N` by an invariant ideal.

**(I2) The §5.3 casework computation** (`S3_NOGO_PROOF.md` §5, cited for the 248 bound; worktree
`s3-nogo-lean`, path `turbulence-ninefourths/docs/S3_NOGO_PROOF.md`). This is **not** "uses cited
theorem": Theorem 5 of that file is stated for a **compact** real `s` and is not imported — the
transfer to arbitrary real forms is the argument of §3.2–3.3 below. What is imported is the
underlying computation, in the generality actually proved there. Structure of the cited §5, made
explicit: §5.1 proves "at most two simple ideals" without any classification; §5.2 records that no
classification-free bound on the top type closed; §5.3 carries the bound through the list. The
named input inherited with it, explicitly: **the Killing–Cartan classification of simple complex
Lie algebras** (Humphreys §11.4 with §14 and §18) — the same single external input as in the
compact proof, entering here with the same unrefereed status. Everything else in the §5.3
casework is a computation on **complex** `sl₂ ⊕ sl₂`-modules (`sl(V)`, `Λ²V`, `S²V`, via the
parity rule of the cited §4) and therefore applies to every real form of a complex-simple
algebra; compactness of the real form enters the cited §5.3 only through "compact simple ⇒ `s_ℂ`
simple", which we do not import — see step 3.3. The statement imported:

> Let `m` be a **simple complex** Lie algebra with a subalgebra homomorphism
> `φ : sl₂ ⊕ sl₂ → m` such that the types of the `sl₂ ⊕ sl₂`-module `(m, ad ∘ φ)` lie in `A` and
> occur at most once. Then `dim_ℂ m ≤ 248`, and the classical possibilities are
> `sl₂`, `sp(6)` on `V_{½,1}` or `V_{1,½}`, `so(9)` on `V_{1,1}` (together with `so(4)`-content
> `(1,0) ⊕ (0,1)` from `so(V_{½,½})`).

Convention (matching the cited Proposition 1): identify S³ = SU(2), SO(4) acting by
`(g,h)·x = g x h⁻¹`; `V_{a,b} = V_a ⊠ V_b` with the left label first. The left-invariant
orthonormal frame `E₁, E₂, E₃` (so `[E_i, E_j] = c ε_{ijk} E_k`, `c ≠ 0`) consists of Killing
fields spanning the type `(0,1)`; the right-invariant frame spans `(1,0)`. Both are
divergence-free: `U_{0,1} ⊕ U_{1,0} ⊂ X` is the Killing algebra `so(4)`.

## 2. Step 1: the radical is invariant and the Levi quotient inherits the record content — PROVED

Let `r_N = rad(g_N)` be the solvable radical (the maximal solvable ideal) and
`s̄_N := g_N / r_N`, `q_N : g_N → s̄_N` the quotient map.

(i) `r_N` is **characteristic**: for any automorphism `α`, `α(r_N)` is a solvable ideal, hence
`α(r_N) ⊆ r_N` by maximality, hence `=` by dimension. So SO(4) preserves `r_N` and acts on `s̄_N`
by automorphisms, continuously and (with the quotient inner product from hypothesis 0) with the
induced isometric structure irrelevant below — only the module structure of `s̄_N` is used.

(ii) `s̄_N` is **semisimple**: if `j ⊆ s̄_N` were a nonzero solvable ideal, `q_N⁻¹(j)` would be a
solvable-by-solvable, hence solvable, ideal strictly containing `r_N`. Zero radical plus Cartan's
criterion gives a direct sum of simple ideals (standard structure theory over ℝ; Knapp,
*Lie Groups Beyond an Introduction*, 2nd ed., Ch. I).

(iii) `σ_N := q_N ∘ p_N : X_fin → s̄_N` is a surjective equivariant linear map, so by (I1) the
types of `s̄_N` lie in `A`, occur at most once, and `s̄_N` has no fixed vector.

**No Levi decomposition is invoked anywhere in this proof** — only the radical and its quotient.
Checked step by step against every later use: §4 ("the `(8,7)` type lands in `r_N`") needs only
the equivariant composite `σ_N : X_fin → g_N / r_N` together with `dim g_N/r_N ≤ 248 < 255`; §6
(the `(0,1)` analysis) needs only that `r_N` is an SO(4)-invariant ideal and that `g_N` splits
into isotypic components — complete reducibility of the compact SO(4), already in (I1); §7 works
entirely inside the single isotypic component `k_N`. The bound that transfers from the compact
case is therefore a bound on the **quotient**, `dim_ℝ(g_N / rad g_N) ≤ 248`, obtained by complete
reducibility of the compact group acting on the quotient — not a bound on an invariant Levi
*subalgebra*, which no step requires.
The brief's step 1 suggested an SO(4)-invariant Levi subalgebra via Taft or Mostow (E. J. Taft,
*Orthogonal conjugacies in associative and Lie algebras*, Trans. AMS 113 (1964); G. D. Mostow,
*Fully reducible subgroups of algebraic groups*, Amer. J. Math. 78 (1956) — such invariant-Levi
statements exist for fully reducible/compact automorphism groups, but we have not verified their
exact hypotheses: **unsure, and unused**). Working with the quotient `s̄_N` avoids the need
entirely.

## 3. Step 2: the Levi quotient is uniformly bounded, `dim s̄_N ≤ 248` — PROVED, using (I2)

This is the compact-type bound with compactness removed. Fix `N` and write `s = s̄_N`.

### 3.1 The action on `s` is inner

`Aut(s)` is closed in `GL(s)`, so the continuous `ρ : SO(4) → Aut(s)` is smooth and
`dρ : so(4) → Der(s)`. Every derivation of a semisimple Lie algebra over a field of characteristic
0 is inner: Humphreys §5.3 states it over an algebraically closed field; over ℝ it follows by base
change (`Der(s) ⊗ ℂ = Der(s_ℂ) = ad(s_ℂ)` and `ad(s) ⊆ Der(s)` have equal dimension). Since `s`
is centreless, `φ := ad⁻¹ ∘ dρ : so(4) → s` is a Lie homomorphism and the infinitesimal action is
`ad ∘ φ`. PROVED (same argument as the cited §3, which never used the metric).

### 3.2 At most two simple ideals of `s_ℂ`; the two-ideal case is `sl₂ ⊕ sl₂`

`s_ℂ = ⊕_α i_α` with `i_α` simple complex ideals. Connected SO(4) permutes the `i_α` continuously,
hence fixes each. Each `i_α` is an `so(4)_ℂ = sl₂ ⊕ sl₂`-submodule with no trivial type ((0,0) ∉ A
by (I1)+(iii)), so the action on `i_α` is nontrivial and the projection `φ_α` of `φ_ℂ` to `i_α` is
nonzero. The image `φ_α(sl₂ ⊕ sl₂)` is a quotient of `sl₂ ⊕ sl₂` — i.e. `sl₂ ⊕ sl₂`, left `sl₂`,
or right `sl₂` — and as a submodule of `(i_α, ad ∘ φ_α)` it contains the type `(1,0)` or `(0,1)`.
These occur at most once in `s_ℂ`, so there are at most two simple ideals. If there are two, one of
them, say `i₁`, has no `(0,1)`: then the right `sl₂` acts trivially on it, every type of `i₁` is
`(a,0)`, membership in `A` forces `a = 1`, and multiplicity one makes `i₁ ≅ V_{1,0}`,
three-dimensional simple, so `i₁ ≅ sl₂`; likewise `i₂ ≅ sl₂` with type `(0,1)`. Then
`dim_ℝ s = dim_ℂ s_ℂ = 6`. PROVED (mirrors the cited §5.1, run on `s_ℂ` instead of `s`).

### 3.3 Real forms, including non-compact ones

Either `s_ℂ` is simple, or it is not.

- If `s_ℂ` is **not simple**, §3.2 forces `s_ℂ ≅ sl₂ ⊕ sl₂`, `dim_ℝ s = 6 ≤ 248`. This case
  absorbs every real `s` that is a complex simple algebra regarded as real (there
  `s_ℂ ≅ s ⊕ s̄`), which is exactly the case the compact proof never met: a compact simple real
  algebra has simple complexification, an arbitrary real semisimple one need not. In particular
  no real form of complex dimension 2×248 can sneak in: it would have two ideals of dimension
  248, not `sl₂`'s.
- If `s_ℂ` is **simple**, apply (I2) to `m = s_ℂ` with `φ_ℂ`: `dim_ℝ s = dim_ℂ s_ℂ ≤ 248`. The
  casework is insensitive to the real form: it constrains the `sl₂ ⊕ sl₂`-content of the adjoint
  of the complex algebra, and non-compact real forms (e.g. `sl(2,ℝ)` factors, `so(p,q)`,
  `sp(6,ℝ)`) have the same complexified content as their compact siblings.

**Theorem 3 (uniform Levi bound).** For every `N`, `dim s̄_N ≤ 248`. PROVED (given (I2)).

**Answer to the brief's question in its step 2** — what did the compact-type argument use the
metric for? Exactly two things: (i) the splitting `g = z ⊕ s` with `s` compact semisimple
(reductivity), replaced here by `r_N` characteristic plus the quotient; (ii) "compact simple ⇒
simple complexification", replaced by §3.2–3.3. The §5.3 casework itself never used the metric.
The bound 248 and the admissible classical list are **unchanged**.

## 4. Step 3: every type of dimension > 248 maps into the radical, for every N — PROVED

Fix `(a,b) ∈ A` with `(2a+1)(2b+1) > 248`; below `(a,b) = (8,7)`, dimension `17·15 = 255`.
`σ_N = q_N ∘ p_N` restricted to `U_{8,7}` is equivariant with `U_{8,7}` real-irreducible, so its
kernel is `0` or everything. If `0`, then `s̄_N` contains a 255-dimensional submodule,
contradicting Theorem 3. Hence `p_N(U_{8,7}) ⊆ r_N` — for **every** `N`, with no asymptotics. ∎

## 5. Step 4: brackets of high types feed the Killing types — computed

This is the continuum input the rest of the proof leans on: the L²-orthogonal projection
`π_{(0,1)} : X_fin → U_{0,1}` (onto the span of the left-invariant frame) does not kill
`[U_{8,7}, U_{8,7}]`.

### 5.1 The Killing component of a bracket is an exact cross-pairing

Write `f = Σ_j u_j E_j`, `g = Σ_k v_k E_k` with `u_j, v_k ∈ C^∞(S³)`. Expanding the bracket,

`[f,g] = Σ_{j,k} ( c u_j v_k ε_{jkl} E_l ) + (f v_l) E_l − (g u_l) E_l`.

For divergence-free `f` and any smooth `φ`, `∫ f(φ) dV = −∫ φ div f dV = 0`; the frame is
orthonormal; hence

`⟨[f,g], E_i⟩_{L²} = c ε_{ijk} ∫_{S³} u_j v_k dV`   (computed; the derivative terms integrate away).

### 5.2 Nonvanishing via the projection theorem

Let `O_i := E_i(·)` act componentwise (orbital part) and define `Σ_i := (ad(E_i) − O_i)/c`, which
by the bracket expansion above acts only on the frame index ((Σ_i u)_k = −ε_{ikm} u_m, the spin-1
generators). Set `J_i := ad(E_i)/c = O_i/c + Σ_i`. All three are real skew (w.r.t. L²) ε-triples:
`[T_i, T_j] = ε_{ijk} T_k`. A sign-free bookkeeping of §5.1 gives

`⟨[f,g], E_i⟩ = −c ⟨f, Σ_i g⟩_{L²}`.

On the type `U_{8,7}`: the left label 8 is the Peter–Weyl function degree, so on the right factor
the orbital content is spin `ℓ = 8`, the frame contributes spin `1`, and the total right spin is
`b = 7`. Let `P` be the L²-projection onto the type. `P Σ_i P` is a vector operator on an
irreducible right-spin-`b` multiplet, and `Hom(V_b, V_b ⊗ V_1)` is one-dimensional for `b > 0`
(Clebsch–Gordan), so `P Σ_i P = κ · P J_i P` with a scalar fixed by contracting with `J_i` and
evaluating Casimirs (`C(T) := −Σ_i T_i²`, `C = s(s+1)` on spin `s`):

`κ = [b(b+1) + s(s+1) − ℓ(ℓ+1)] / [2 b(b+1)] = (56 + 2 − 72)/112 = −1/8 ≠ 0`.

(The Landé/projection-theorem identity; computed, and cross-checked numerically against explicit
spin matrices for `ℓ = 8, s = 1, b ∈ {7,8,9}` to machine precision, throwaway script, not
committed. The mirror computation with the right-invariant frame feeds `(1,0)`; either suffices.
For a general high type `(a, a∓1)`, `κ = 2(1−a)` resp. `2a+4` over `2b(b+1)`: nonzero for every
`a ≥ 2`, so nothing hangs on the choice (8,7).)

Take any `g ∈ U_{8,7}` with `J_i g ≠ 0` (exists: `b = 7 > 0`) and `f := J_i g ∈ U_{8,7}`. Then

`⟨[f,g], E_i⟩ = −c κ ‖J_i g‖²_{L²} ≠ 0`,

so `h₀ := π_{(0,1)}[f,g] ≠ 0`. Both `f, g` are real fields in a single high type. ∎

## 6. Step 5: the Killing type is trapped in the radical — PROVED (uses hypothesis 0)

Fix `f, g, h₀` from §5 and write `[f,g] = h₀ + w` with `w` in the L²-orthocomplement of `U_{0,1}`
(a sum of other types). Let `P_N` be the `⟨·,·⟩_N`-orthogonal projection of `g_N` onto its
`(0,1)`-isotypic component `k_N` (which is `0` or a single copy of `U_{0,1}`, by (I1)); since
`⟨·,·⟩_N` is SO(4)-invariant, distinct isotypics are orthogonal and `‖P_N‖ = 1` — the only place
hypothesis 0 is used, together with §7's constant.

Equivariance puts `p_N h₀` in `k_N` and `p_N w` in the other isotypics, so
`P_N p_N [f,g] = p_N h₀`. By Step 3 (§4), `p_N f, p_N g ∈ r_N`, and `r_N` is a subalgebra, so
`[p_N f, p_N g] ∈ r_N`. `r_N` is an invariant submodule, hence the direct sum of its isotypic
parts, and by multiplicity one `r_N ∩ k_N ∈ {0, k_N}`.

Suppose `k_N ⊄ r_N` (including the case `k_N = 0`). Then the `(0,1)`-part of `r_N` is zero, so
`P_N [p_N f, p_N g] = 0` and

`‖p_N h₀‖ = ‖P_N ( p_N[f,g] − [p_N f, p_N g] )‖ ≤ ‖p_N[f,g] − [p_N f, p_N g]‖ → 0`

by word consistency (the word `[x₁,x₂]` only). But L² convergence gives
`‖p_N h₀‖ → ‖h₀‖_{L²} > 0`. So for all large `N`:

> `k_N` is a nonzero copy of `U_{0,1}` **contained in the solvable radical `r_N`**. ∎

## 7. Step 6: the trapped type is an su(2) — PROVED; contradiction

The bracket of `g_N` restricted to `k_N` is an equivariant skew map `Λ²k_N → g_N`. As a module
`Λ²U_{0,1} ⊗ ℂ = V_0 ⊠ Λ²V_1 = V_0 ⊠ V_1`, i.e. the type `(0,1)` again, so the image lies in the
`(0,1)`-isotypic, which is `k_N` itself: **`k_N` is a 3-dimensional subalgebra.** The space of
equivariant skew brackets on `U_{0,1}` is one-dimensional (Schur, real type), spanned by the cross
product under any equivariant isometric identification `ψ_N : k_N → ℝ³` (hypothesis 0 again:
the invariant inner product on the irreducible `k_N` is unique up to scale, letting `ψ_N` be
chosen isometric). So `[x,y] = c_N ψ_N⁻¹(ψ_N x × ψ_N y)` for a scalar `c_N`, and
`‖[x,y]‖ ≤ |c_N| ‖x‖ ‖y‖` on `k_N`.

Take Killing fields `h = E₁, h′ = E₂ ∈ U_{0,1} ⊂ X` with `[h,h′] = c E₃ ≠ 0`. Then
`p_N h, p_N h′ ∈ k_N`, `‖p_N h‖ → ‖h‖`, `‖p_N h′‖ → ‖h′‖`, and by word consistency plus L²
convergence `‖[p_N h, p_N h′]‖ → ‖[h,h′]‖_{L²} > 0`. If `c_N → 0` along a subsequence the bound
above forces `‖[p_N h, p_N h′]‖ → 0`: impossible. So `c_N ≠ 0` for all large `N`, and `k_N` with
its bracket is isomorphic to the cross-product algebra: `k_N ≅ so(3) ≅ su(2)`, a simple, hence
non-solvable, Lie algebra.

By §6, for all large `N` this `su(2)` is a subalgebra of the solvable `r_N`. Subalgebras of
solvable Lie algebras are solvable. Contradiction. **No closure family exists.** ∎

## 8. The derived-length question (the brief's step 3), answered

The suggested route — iterate brackets of high types and collide bounded-depth words with the
derived series — proves strictly less, and it is worth recording why. If all high types map into
`r_N` and one builds, for each depth `ℓ`, a fixed balanced word `δ_ℓ` (with
`δ_{ℓ+1} = [δ_ℓ, δ_ℓ']`) in high-type fields with `δ_ℓ(f₁,…,f_{2^ℓ}) ≠ 0` in the continuum (such
fields exist: by §5 and SO(4)-invariance the subalgebra generated by the high types contains
`U_{0,1} ≅ su(2)`, on which every `δ_ℓ` is realisably nonzero), then word consistency forces
`δ_ℓ(p_N f) ∈ r_N^{(ℓ)}` to have norm bounded below, so `r_N^{(ℓ)} ≠ 0` for large `N`. That
yields only: **the derived length `ℓ_N → ∞`** — a no-go for nilpotent radicals of bounded class,
abelian radicals, or any a-priori bound on `ℓ_N`, but not a contradiction, because word
consistency is finitary and `ℓ_N` is not: no fixed word reaches depth `ℓ_N`.

So yes, that route needs `ℓ_N` bounded, and no hypothesis of the class supplies the bound (the
derived series is a chain of invariant ideals, so `ℓ_N` is at most the number of types of `r_N` —
unbounded). The proof above sidesteps the issue: solvability is violated not by deep words but by
a **three-dimensional simple subalgebra trapped inside the radical** — a depth-independent, hence
finitary, obstruction. Only the length-2 word is ever used.

## 9. Modin–Preston is a genuine boundary case

Modin–Preston (Nonlinearity **38** (2025) 025008, arXiv:2408.11204) quantise axisymmetric 3D Euler
on S³ on `su(N) ⋉ u(N)_ab` — non-compact type, abelian radical `u(N)_ab`, Levi factor `su(N)`
(construction details taken from the cited paper and `CLOSURE_RIGIDITY.md` §6; not re-derived
here). Which hypothesis fails?

- **Equivariance (hypothesis 1), structurally.** The model is built on the axisymmetric
  subalgebra `SVect(S³)^{S¹}` (fields commuting with a fixed circle of isometries). SO(4) does not
  preserve that subalgebra — conjugation moves the axis — so no SO(4)-action with equivariant
  `p_N` is on offer; the model's symmetry is the proper subgroup commuting with the chosen circle.
  Surjectivity from the full `X_fin` (hypothesis 2) fails for the same reason: the domain of their
  truncation is the axisymmetric fields only.
- **And not merely by inspection.** The exclusion is theorem-backed and per-`N`: by §2–§3, *any*
  hypothetical SO(4)-action by automorphisms on `su(N) ⋉ u(N)_ab` admitting an equivariant
  surjection from `X_fin` would force its Levi quotient `su(N)` to obey `N² − 1 ≤ 248`, i.e.
  `N ≤ 15`. For `N ≥ 16` no such structure exists on that algebra at all. (This uses Theorem 3,
  already proved, under a *hypothetical* SO(4)-action plus surjection from `X_fin`; it concludes
  no such structure exists, so it is not circular.) Modin–Preston does not slip through a gap: it
  fails the hypotheses outright, and would contradict the theorem if it did not.
- **What is NOT claimed about Modin–Preston: no anomaly statement, in either direction.** Whether
  this closure has a dissipative anomaly is **not shown**. Its ad-invariant quadratic form — the
  cross Casimir `Re tr(W†B)`, the matrix counterpart of helicity — is strictly indefinite for
  every `N ≥ 2`, and its positive-definite form (the Frobenius norm) is not ad-invariant
  (`CASIMIR_ANOMALY.md` §3); neither bounds enstrophy along the flow, so the compact-type
  no-anomaly theorem does not apply to this algebra, and no anomaly for this closure is proved
  either (`CASIMIR_ANOMALY.md` §4). The exclusion in this section is from the closure-family
  class only — it fails full SO(4) equivariance — and Modin–Preston is neither ruled out nor
  ruled in by anything about dissipation.

So the honest reading stands, sharpened and stated plainly: **Modin–Preston is excluded because it
fails full SO(4) equivariance** — what it escapes by is **smaller symmetry**, not
non-compactness. Dropping compact type does not reopen the door on S³.

## 10. S² sanity check: Zeitlin survives

The argument must not — and does not — exclude Zeitlin's `su(N)` on S². Two independent checks:

- **Where the proof is S³-specific.** Theorem 3 (the uniform Levi bound) rests on (I2), which
  encodes the `|a−b| = 1` record content of S³. On S², the analogous admissible list is unbounded:
  `su(V_j)` has adjoint content `V_1 ⊕ ⋯ ⊕ V_{2j}`, admissible for every `j`
  (`CLOSURE_RIGIDITY.md` §4(d)). With no Levi bound, Step 3 (§4) never fires, no type is forced
  into the radical, and §6–§7 have no premise.
- **Direct check on the family.** Zeitlin's `g_N = su(N)` is semisimple: `r_N = 0`, `s̄_N = g_N`,
  and the trapped-su(2) mechanism is empty — the SO(3)-Killing type sits in the Levi quotient,
  which is exactly where the S² rigidity proof wants it. The class of §0 (invariant inner
  products, not ad-invariant) is satisfied by Zeitlin with the scaled Hilbert–Schmidt norm, so
  the hypotheses are non-vacuous and the S²/S³ contrast is genuinely a contrast of record
  dimension, not of class bookkeeping.

## 11. Where this could fail (the three weakest steps)

1. **The norm–symmetry coupling (hypothesis 0).** The theorem as proved needs the norms on `g_N`
   invariant under the SO(4)-action, or the action uniformly bounded, or convergence uniform on
   orbits (§0.1). The brief's target statement named no norm, and for completely arbitrary,
   symmetry-uncoupled norms the question is **open**: §6 genuinely uses `‖P_N‖ = 1`. We believe
   the uncoupled class is degenerate (the hypotheses lose contact with the symmetry they quantify
   over), but that is a judgement, not a proof.
2. **The imported casework (I2) and its real-form extension (§3.3).** The bound 248 is inherited
   from `S3_NOGO_PROOF.md` §5 (casework in §5.3), machine-assisted but not refereed, plus its
   named input, the Killing–Cartan list.
   The architecture is robust to the constant — any uniform bound plus any single `A`-type
   exceeding it runs §4–§7 — so failure here would require the admissible semisimple family on S³
   to be *unbounded*, which would equally destroy the compact-type no-go. §3.2–3.3 (non-simple
   complexifications) is new in this file; it is short and was checked step by step, but it has
   had one pair of eyes.
3. **The κ computation (§5).** A conventions slip (frame normalisation, spin-operator sign, left
   vs right labels) would break the specific nonvanishing `⟨[f,g], E_i⟩ ≠ 0`. Mitigations: the
   identity was verified numerically to machine precision for the relevant `(ℓ, s, b)`; the
   coefficient is nonzero for **every** high type on **both** Killing types, so the argument does
   not hinge on one channel; and the integration-by-parts step (§5.1) uses only `div f = 0`. A
   residual risk is the identification "left label = Peter–Weyl degree = right orbital spin",
   taken from the cited Proposition 1's trivialisation; an error there would move which `κ`
   applies but not its nonvanishing (`κ ≠ 0` for all `a ≥ 2` in both parities).

## Verdict

**NO-GO, FOR SO(4)-INVARIANT NORMS.** On S³, no finite-dimensional closure family — SO(4) acting
by isometric automorphisms of SO(4)-invariant inner products (ad-invariance not assumed), `p_N`
equivariant and surjective from the SO(4)-finite divergence-free fields, word-consistent,
L²-convergent — exists, with no ad-invariant-metric assumption, no bound on the radical, and no
growth assumption. The compact-type hypothesis of `S3_NOGO_PROOF.md` is not dropped for nothing:
it is **replaced** by hypothesis 0 (SO(4)-invariant, or uniformly bounded, norms), and for norms
uncoupled from the symmetry the question remains open (§11.1). What is not removable is the
symmetry: Modin–Preston is excluded because it fails full SO(4) equivariance (§9), and S² keeps
Zeitlin because its record content puts no bound on the Levi quotient (§10).

What the theorem says, in one paragraph: it is a statement about **representability of a record,
not about the size of a phase space**. The 3D field on S³ is the record of a high-dimensional
whole, not the whole; the theorem says that no finite-dimensional Lie algebra can be a faithful
model of that record — SO(4)-equivariant, bracket-consistent, L²-faithful — once the norms are
coupled to the symmetry, compact type or not. This is not the commonplace remark that
Navier–Stokes has an infinite-dimensional phase space: Galerkin truncations *are*
finite-dimensional phase spaces, and they are not such Lie models, so their existence neither
contradicts nor trivialises the theorem. The compact-type anomaly result stands unchanged —
compact type cannot carry a dissipative anomaly (`CASIMIR_ANOMALY.md`); the dissipative anomaly on a 3D record domain is proved to occur for forced flows (Bruè–De Lellis, arXiv:2207.06301; Onsager threshold: Isett, arXiv:1608.08301) and is open for generic unforced flows; and Modin–Preston is neither
a counterexample (it fails full SO(4) equivariance, §9) nor ruled out by an absence of anomaly —
no anomaly statement about it is proved in either direction (§9).

## References

- `S3_NOGO_PROOF.md`, worktree `s3-nogo-lean`, this repository, at
  `turbulence-ninefourths/docs/S3_NOGO_PROOF.md` (compact-type S³ no-go; cited for Proposition
  1/multiplicity one and for the §5 casework — §5.1 two-ideal argument, §5.2 classification-free
  attempts, §5.3 bound 248 — whose named input, the Killing–Cartan classification, is inherited
  here; not refereed).
- `CLOSURE_RIGIDITY.md`, this repository (the S² class and Zeitlin rigidity).
- `SIM_DELTA.md`, this repository (statement context and caveats for the S³ no-go).
- J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, Springer 1972:
  §5.3 (derivations of semisimple algebras are inner), §6.3 (Weyl), §11.4, §14, §18
  (Killing–Cartan classification).
- A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Birkhäuser 2002, Ch. I (radical,
  Cartan criterion, real structure theory).
- K. Modin and S. C. Preston, *Nonlinearity* **38** (2025) 025008, arXiv:2408.11204 (axisymmetric
  3D Euler on S³, `su(N) ⋉ u(N)_ab`).
- V. Zeitlin, *Physica D* **49** (1991) 353–362 (the S² truncation).
- E. J. Taft, *Orthogonal conjugacies in associative and Lie algebras*, Trans. AMS **113** (1964);
  G. D. Mostow, *Fully reducible subgroups of algebraic groups*, Amer. J. Math. **78** (1956) —
  invariant-Levi statements, **cited as context only, not used, exact hypotheses unverified**.
- A. Ikeda and Y. Taniguchi, Osaka J. Math. **15** (1978) 515–546; C. Bär, J. Math. Phys. **60**
  (2019) 031501 — via the cited Proposition 1's curl-spectrum cross-check only.

## Review record

Hostile second-model review (cursor-opinion, Dec 2026), verdict **CORRECT-WITH-FIXES**, followed
by a revision pass after the Grok review. Every point, and how it was resolved:

1. **Review point 1 — HOLDS, label fix.** The compactness used in the imported casework is only
   "compact simple ⇒ simple complexification"; the classical exclusions are complex-module
   computations valid for every real form, non-simple complexifications collapse to `sl₂ ⊕ sl₂`
   (§3.2), and the bound that transfers is `dim_ℝ(g_N/rad) ≤ 248` on the quotient by complete
   reducibility, not an invariant Levi subalgebra. **Fix applied:** (I2) in §1 no longer says
   "USES CITED THEOREM" — it now states that Theorem 5 of the cited file assumes a compact real
   `s` and is not imported, and that the transfer is the argument of §3.2–3.3 here; §2 records the
   quotient-not-Levi point explicitly.
2. **Review point 2 — HOLDS, no change.** `κ = (56+2−72)/112 = −1/8` (computed), nonzero for every
   high type `(a, a∓1)` with `a ≥ 2`; the pairing identity uses only `div f = div g = 0`; word
   consistency is used only as a limit, and the `(8,7)` inclusion in the radical is exact for
   every `N`. Kept as written (§4–§6).
3. **Review point 3 — HOLDS, no change.** `p_N` on Killing fields need not be a Lie homomorphism:
   equivariance plus the one-dimensionality of `Hom_{SO(4)}(Λ²U_{0,1}, U_{0,1})` pins the bracket
   on `k_N` to `c_N ×` the cross product, the only solvable point is `c_N = 0`, and `c_N → 0`
   along a subsequence contradicts word consistency plus L² convergence. Contractions to
   nonabelian solvable algebras break equivariance. Kept as written (§7).
4. **Review point 4 — NEEDS-FIX (label only), fixed.** "Metric-free" deleted from the theorem
   name; the headline no longer says compact type is dropped with no replacement. The theorem is
   now named by its hypothesis — **SO(4)-invariant norms** (equivalently the uniform bound
   `sup_{N,k} ‖ρ_N(k)‖_op < ∞`, stated in the theorem paragraph of §0). Hypothesis 0 is natural
   (hypotheses 3–4 are norm limits, and §6 genuinely uses `‖P_N‖ = 1`), the class is neither
   empty nor trivial (non-ad-invariant norms and large radicals allowed; Zeitlin on S² satisfies
   the analogues, §10), and the symmetry-uncoupled case is stated as open (§0.1, §11.1).
5. **Review point 5 — (a) holds, kept; (b) not added.** The structural exclusion of Modin–Preston
   (axis moved by conjugation, so no full-SO(4) equivariance or surjectivity from `X_fin`) and the
   per-`N` exclusion for `N ≥ 16` via Theorem 3 are kept, with the reviewer's non-circularity
   remark recorded (§9). **No claim that Modin–Preston lacks (or has) a dissipative anomaly was
   added:** its ad-invariant cross Casimir is indefinite, its positive Frobenius norm is not
   ad-invariant, those Casimirs do not bound enstrophy, the compact-type no-anomaly theorem does
   not apply, and §9 now says all of this in both directions.
6. **Revision note 1 — done.** (I2) cites `S3_NOGO_PROOF.md` §5 (worktree `s3-nogo-lean`) for the
   248 bound and inherits its named input explicitly: the Killing–Cartan classification of simple
   types, with §5.1 (at most two simple ideals, classification-free) and §5.2 (the
   classification-free route did not close) cited by name (§1).
7. **Revision note 2 — checked, none needed.** No step needs an SO(4)-stable Levi factor: §4 uses
   only the equivariant composite `X_fin → g_N/r_N` with `dim ≤ 248 < 255`; §6 uses only the
   invariant ideal `r_N` and isotypic decomposition; §7 stays inside `k_N`. The step-by-step
   check is recorded in §2; Taft/Mostow remain cited as context only, unused, exact hypotheses
   unverified.
8. **Revision note 3 — argued in §0.1.** The L² norm upstairs is SO(4)-invariant and `p_N` is
   equivariant, so the hypothesis is inherited in kind; averaging any norm on `g_N` over the
   compact SO(4) gives an equivalent invariant norm for each fixed `N` (computed), but
   L²-convergence survives the change only with equivalence constants uniform in `N` — which
   holds iff `sup_{N,k} ‖ρ_N(k)‖_op < ∞` and is **not** automatic. Under that bound, hypothesis 3
   survives verbatim and hypothesis 4 survives as the one-sided bounds §6–§7 actually use. Hence
   hypothesis 0 (or the uniform bound) stays in the theorem's name.
9. **Naming and framing — done.** The surviving theorem is stated in the reviewer's form in §0
   (SO(4)-invariant inner products, isometric automorphisms, ad-invariance not assumed); §9 says
   plainly that Modin–Preston is excluded by failing full SO(4) equivariance and that its
   dissipative anomaly is not shown; the record-vs-thing paragraph (representability, not the
   infinite-dimensional-phase-space remark; Galerkin truncations are not such Lie models; the 3D
   anomaly remains empirical) is in the Verdict.
