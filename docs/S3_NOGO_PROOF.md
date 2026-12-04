# The S³ Closure No-Go: Full Text Proof

Status: complete text proof, checked step by step against the Lean formalisation
(`lean/mathlib/Unification/S3Closure/`, map in §9). Not refereed. Step (d) uses the
Killing–Cartan list of compact simple Lie algebras (and nothing about their subalgebras); no
classification-free route was found (§5.2 says what was tried and where it stops). The adjoint
casework of step (d) is machine-checked for every module; the list itself enters Lean as one
named input.

**Words.** "2D" and "3D" name the **record domain** (the domain in which the flow is resolved and
registered), never the system. The record domain here is S³ (a 3D record); the contrast case is S²
(a 2D record).

## 0. Class and theorem

Let `X = SVect(S³)` be the real Lie algebra of smooth divergence-free vector fields on the round unit
sphere S³, with the vector-field bracket and the L² norm. SO(4) acts on S³ by isometries and hence on
`X` by Lie-algebra automorphisms preserving the L² norm.

A **compact-type closure family** is a sequence of finite-dimensional real Lie algebras `g_N`, each
with a positive-definite ad-invariant inner product (`⟨[x,y],z⟩ = ⟨x,[y,z]⟩`), and linear maps
`p_N : X → g_N`, such that:

1. **Equivariant.** SO(4) acts continuously on `g_N` by Lie-algebra automorphisms and
   `p_N(k·f) = k·p_N(f)` for all `k ∈ SO(4)`.
2. **Surjective.** `p_N` restricted to the SO(4)-finite fields `X_fin` (finite sums of vectors lying in
   finite-dimensional SO(4)-invariant subspaces; these are the polynomial fields) is onto. This holds
   whenever `p_N` is onto and continuous for the C^∞ topology, because `X_fin` is dense and the image
   of a dense subspace in a finite-dimensional space is closed and dense.
3. **Word-consistent.** For every fixed Lie word `w(x₁,…,x_k)` and fixed `f₁,…,f_k ∈ X`,
   `‖p_N(w(f₁,…,f_k)) − w(p_N f₁,…,p_N f_k)‖ → 0`.
4. **L²-convergent.** `‖p_N f‖ → ‖f‖_{L²}` for every `f ∈ X`.

**Theorem (S³ closure no-go).** No compact-type closure family exists on S³.

Only the length-2 word `w = [x₁, x₂]` of hypothesis 3 is used. Equivariance is under the full
connected SO(4), and "by automorphisms" is part of hypothesis 1.

Proof outline: (a) the record content of `X`; (b) the action on the semisimple part is inner;
(c) the parity rule; (d) every admissible semisimple part has dimension ≤ 248; (e) convergence plus
word consistency force arbitrarily large types into the semisimple part.

## 1. Step (a): the Spin(4) content of divergence-free fields on S³

Notation. `V_j` (`j ∈ ½ℕ`) is the irreducible complex SU(2)-module of dimension `2j+1`.
`V_{a,b} = V_a ⊠ V_b` is the irreducible module of `Spin(4) = SU(2)_L × SU(2)_R`; it factors
through `SO(4) = Spin(4)/⟨(−1,−1)⟩` iff `a + b ∈ ℤ`. Its dimension is `(2a+1)(2b+1)`.

**Proposition 1.** As a complex SO(4)-module,
`X_fin ⊗ ℂ ≅ ⊕_{(a,b) ∈ A} V_{a,b}`, where `A = {(a,b) ∈ (½ℕ)² : |a − b| = 1}`,
each type occurring exactly once.

*Proof.* Identify S³ with SU(2), SO(4) acting by `(g,h)·x = g x h⁻¹`.
- Peter–Weyl: the SO(4)-finite functions are `⊕_{j ∈ ½ℕ} V_j ⊠ V_j`, each once
  (`V_j* ≅ V_j`).
- Trivialise the tangent bundle by left-invariant fields `E₁, E₂, E₃`. Left translations fix the
  `E_i`; right translations act on their span by the adjoint representation `V_1`. Hence the
  SO(4)-finite vector fields are `⊕_j V_j ⊠ (V_j ⊗ V_1) = ⊕_j V_j ⊠ (V_{j+1} ⊕ V_j ⊕ V_{j−1})`
  (Clebsch–Gordan; `V_{−1}`, and `V_0` when `j = 0`, are absent).
- `grad` is SO(4)-equivariant with kernel the constants, so it maps each `V_j ⊠ V_j` (`j > 0`)
  injectively into the vector fields. That type occurs in the vector fields exactly once
  (`V_j ⊂ V_j ⊗ V_1` once for `j > 0`), so the gradient fields are exactly the `V_j ⊠ V_j`
  components.
- `div = −grad*` in L², so the divergence-free fields are the L²-orthogonal complement of the
  gradients. Distinct isotypic components are L²-orthogonal (the L² product is SO(4)-invariant),
  so the divergence-free SO(4)-finite fields are `⊕_j V_j ⊠ V_{j+1} ⊕ ⊕_{j ≥ 1/2} V_j ⊠ V_{j−1}`,
  i.e. the types `(a,b)` with `|a − b| = 1`, each once. ∎

Every `(a,b) ∈ A` has `a + b ∈ ℤ` and Frobenius–Schur indicator `(−1)^{2a+2b} = +1`, so it has a
real form `U_{a,b}` (real irreducible, `U_{a,b} ⊗ ℂ = V_{a,b}`), and `X_fin = ⊕_A U_{a,b}`.

Cross-check with the curl spectrum. With `k = a + b ≥ 1` the two types `((k±1)/2, (k∓1)/2)` have
dimension `k(k+2)` each. These are the eigenspaces of curl on the unit S³: eigenvalues `±(k+1)`,
multiplicity `k(k+2)` each (Ikeda–Taniguchi 1978, coclosed 1-forms on Sⁿ; Bär 2019, curl on S³).
The search script checked this count for `L ≤ 10` (`check/closure_sd_results.txt`, self-test 1).

**Consequence for `g_N`.** `p_N ⊗ ℂ` maps `X_fin ⊗ ℂ` equivariantly onto `g_N ⊗ ℂ`. By complete
reducibility and Schur's lemma, `g_N ⊗ ℂ ≅ ⊕_{τ ∈ S_N} V_τ` for a finite set `S_N ⊆ A`: every type
of `g_N` lies in `A` and occurs at most once. In particular `g_N` has no nonzero SO(4)-fixed vector.

## 2. Compact type

Let `z_N` be the centre of `g_N` and `s_N = [g_N, g_N]`. With an ad-invariant inner product,
`s_N^⊥ = z_N`: if `w ⊥ [x,y]` for all `x, y`, then `⟨[w,x], y⟩ = ⟨w,[x,y]⟩ = 0` for all `y`, so
`w` is central; conversely `⟨z,[x,y]⟩ = ⟨[z,x],y⟩ = 0` for central `z`. So `g_N = z_N ⊕ s_N`,
orthogonally. `s_N` is semisimple of compact type: its Killing form is negative definite, because
`ad x` is skew for the inner product, so `tr(ad x)² = −‖ad x‖²_{HS}`, which vanishes only for `x` in
the centre (Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Cor. 4.25). Lie automorphisms
preserve `z_N` and `s_N`, so both are SO(4)-submodules, and the orthogonal projection
`π_N : g_N → s_N` is SO(4)-equivariant.

## 3. Step (b): the action on `s_N` is inner

Restricting the action gives a continuous homomorphism `ρ : SO(4) → Aut(s_N)`. `Aut(s_N)` is a
closed subgroup of `GL(s_N)`, so `ρ` is smooth, and its derivative is a Lie-algebra homomorphism
`dρ : so(4) → Der(s_N)`. Every derivation of a semisimple Lie algebra over a field of characteristic
0 is inner (Humphreys, *Introduction to Lie Algebras and Representation Theory*, §5.3, Theorem), and
`ad : s_N → Der(s_N)` is injective because `s_N` is centreless. So `φ := ad⁻¹ ∘ dρ` is a Lie-algebra
homomorphism `so(4) → s_N`, and the infinitesimal action is `ad ∘ φ`. Since SO(4) is connected,
the SO(4)-types of `s_N ⊗ ℂ` are the `so(4)_ℂ`-types of the module `(s_N ⊗ ℂ, ad ∘ φ)`.

There is no centre to handle: the centre `z_N` carries an arbitrary representation, which is why
the bound in step (d) is on `s_N` only, and why step (e) needs word consistency.

The Lean file proves the algebraic half: a centreless real Lie algebra with a positive-definite
invariant form has nondegenerate Killing form, so every Lie homomorphism into its derivations
factors through `ad` (`Unification.S3Closure.compactType_lift_through_ad`).

## 4. Step (c): the parity rule

**Lemma 4.1 (SU(2)).** `V_a ⊗ V_a = ⊕_{j=0}^{2a} V_j` (Clebsch–Gordan), with
`S²V_a = ⊕_{2a − j even} V_j` and `Λ²V_a = ⊕_{2a − j odd} V_j`.

*Proof.* Characters: `χ_{S²V} + χ_{Λ²V} = χ_V²` and `χ_{S²V} − χ_{Λ²V} = ψ²χ_V`, where
`(ψ²χ)(t) = χ(t²)`. The weights of `ψ²χ_{V_a}` are `2m` for `m = a, a−1, …, −a`, each once. In
`Σ_j (−1)^{2a−j} χ_{V_j}` a weight `2m` (`|2m| ≤ 2a`, `2m ≡ 2a mod 2`) has coefficient
`Σ_{j=|2m|}^{2a} (−1)^{2a−j} = 1`, and every other weight has coefficient 0. So
`χ_{S²} − χ_{Λ²} = Σ_j (−1)^{2a−j}χ_j`, and with `χ_{S²} + χ_{Λ²} = Σ_j χ_j` the lemma follows. ∎

**Lemma 4.2.** For any modules `A, B`: `Λ²(A ⊗ B) = Λ²A ⊗ S²B ⊕ S²A ⊗ Λ²B` and
`S²(A ⊗ B) = S²A ⊗ S²B ⊕ Λ²A ⊗ Λ²B`.

*Proof.* With `x = χ_A`, `y = χ_B`: `χ_{Λ²(A⊗B)} = ½((xy)² − ψ²x ψ²y)` and
`χ_{Λ²A}χ_{S²B} + χ_{S²A}χ_{Λ²B} = ¼[(x² − ψ²x)(y² + ψ²y) + (x² + ψ²x)(y² − ψ²y)]`, which is the
same. Characters determine finite-dimensional modules. ∎

**Proposition 4.3 (parity rule).** For every `(a,b) ∈ (½ℕ)²`, `V_{a,b} ⊗ V_{a,b}` is
multiplicity-free with types `(j₁, j₂)`, `0 ≤ j₁ ≤ 2a`, `0 ≤ j₂ ≤ 2b`, and
`(j₁, j₂) ⊂ S²V_{a,b} ⟺ j₁ + j₂ ≡ 2a + 2b (mod 2)`; `Λ²V_{a,b}` is the complement.

*Proof.* By 4.2, `S²V_{a,b} = S²V_a ⊠ S²V_b ⊕ Λ²V_a ⊠ Λ²V_b`. By 4.1, `(j₁,j₂)` lies in the first
summand iff `2a − j₁` and `2b − j₂` are both even, and in the second iff both are odd, i.e. iff
`(2a − j₁) + (2b − j₂)` is even. ∎

Two consequences used in §5:
- `Λ²V_{p,q}` contains `(2p−1, 2q)` if `p ≥ ½`, `(2p, 2q−1)` if `q ≥ ½`, `(2p−3, 2q)` if `p ≥ 3/2`,
  and `(2p−1, 0)` if `p ≥ ½` and `q ∈ ℤ`.
- `S²V_{p,q}` contains `(2p, 2q)`, `(2p−2, 2q)` if `p ≥ 1`, `(2p, 2q−2)` if `q ≥ 1`, and `(0,0)` iff
  `p + q ∈ ℤ`. `Λ²V_{p,q}` contains `(0,0)` iff `p + q ∉ ℤ`.

## 5. Step (d): boundedness

Call a compact semisimple `s` with an SO(4)-action by automorphisms **admissible** if the types of
`s ⊗ ℂ` lie in `A` and occur at most once. By §1–§2, every `s_N` is admissible.

**Theorem 5.** Every admissible `s` has `dim s ≤ 248`.

### 5.1 At most two simple ideals (classification-free)

Write `s = ⊕_i s_i` (simple ideals). The connected group SO(4) permutes the finitely many simple
ideals continuously, hence fixes each. Each `s_i` is an SO(4)-submodule with no fixed vector
(`(0,0) ∉ A`), so the projection `φ_i : so(4) → s_i` of `φ` is nonzero. Its image is an
`so(4)`-submodule of `s_i` isomorphic to `so(4)/ker φ_i`, which contains the type `(1,0)` or
`(0,1)`. These types occur at most once in `s`, so there are at most two simple ideals. If there
are two, one of them, say `s_1`, does not contain `(0,1)`. Then `ker φ_1 ⊇ su(2)_R`, so `su(2)_R`
acts trivially on `s_1`, every type of `s_1` has the form `(a, 0)` with `|a − 0| = 1`, and `s_1`
is `su(2)` of type `(1,0)`; likewise `s_2` is `su(2)` of type `(0,1)`. So `s` is simple, or `s ≅ so(4)`
with content `(1,0) ⊕ (0,1)`, which is the content of `Λ²V_{½,½}` and is covered by §5.3.

### 5.2 Classification-free attempts (none closes)

We looked for a bound on the top type without the list of simple algebras. What holds, with
`(a,b)` a top type (maximal `a + b = k`, with `a = b + 1`):
- The `t`-weight `(a,b)` (for the Cartan `t` of `φ(so(4))`) has multiplicity 1, and no type has
  first component `> a`. So for an ordering refining `μ₁ + μ₂`, the root restricting to `(a,b)` is
  the highest root `θ` of `s`.
- The `ad(H_L)`-eigenspaces with eigenvalue `±a` are `≅ V_b` under `su(2)_R`, and
  `s_{−a} ⊕ s_0 ⊕ s_a` is a full-rank compact subalgebra with a 3-grading (a Hermitian symmetric
  pair).
- `su(2)_L` and `su(2)_R` are each other's full centralisers in `s` (the `(0,1)` type occurs once).
- The top component of `[V_{a,b}, V_{a,b}]` is `(2a−1, 2b)` or `(2a, 2b−1)`, of degree `2k − 1 > k`, so
  it vanishes. That says nothing about `k`: the bracket still lands in lower types.

None of these bounds `k` by itself. Each reduces to a structure (a highest-root grading, a
Hermitian symmetric pair, a reductive centraliser of a nilpotent) whose possible sizes are
themselves known only through classification. In the 2D-record case the analogous constraints
allow the unbounded family `su(N)`; what excludes growth on S³ is that every module `V` of
`sl₂ ⊕ sl₂` puts a type like `(2p, 0)` or `(2p−3, 2q)` into the adjoint (§5.3), and we found no way
to see that without first knowing the adjoint as a function of a defining module. **Step (d) is
therefore stated with the classification below. This is the route the task prescribes as fallback.**

### 5.3 Classification route

Input (Killing–Cartan; Humphreys §11.4 Theorem with §14 (isomorphism theorem) and §18 (existence);
compact real forms: Knapp Thm 6.11 and its uniqueness corollary). Every compact simple real Lie
algebra `s` has simple complexification `s_ℂ` (a compact simple algebra carries no complex
structure, its Killing form being definite), and `s_ℂ` is one of `sl(V)`, `so(V, β)`, `sp(V, ω)`
(`V` the defining module), or exceptional with `dim ∈ {14, 52, 78, 133, 248}`.

Only the list is used, not Dynkin's classification of subalgebras. Through
`φ : so(4) → s ⊆ gl(V)` the defining module `V` becomes an `so(4)_ℂ = sl₂ ⊕ sl₂`-module
`V = ⊕ V_{p_i,q_i}` (any `p_i, q_i ∈ ½ℕ`; Weyl's complete reducibility, Humphreys §6.3), and as
`so(4)`-modules
- `sl(V) ≅ V ⊗ V* ⊖ ℂ = V ⊗ V ⊖ ℂ` (all `sl₂ ⊕ sl₂`-modules are self-dual),
- `so(V, β) ≅ Λ²V` (via `x ↦ β(x·, ·)`),
- `sp(V, ω) ≅ S²V` (via `x ↦ ω(x·, ·)`).

Below "excluded" means the adjoint content would contain a type outside `A` or a repeated type.

**Unitary.** `V ⊗ V` contains `(0,0)` once for each irreducible summand of `V`, so after removing one
copy `(0,0)` remains unless `V` is irreducible. For `V = V_{p,q}`, `V ⊗ V ⊇ (2p, 0), (0, 2q), (2p, 2q)`;
being in `A` or equal to `(0,0)` forces `p, q ∈ {0, ½}`, not both `½`. So `s = su(2)` (dim 3) or
`s = 0`.

**Orthogonal.** `Λ²(V′ ⊕ V″) = Λ²V′ ⊕ V′ ⊗ V″ ⊕ Λ²V″`. For each summand `V_{p,q}`: if
`p, q ≥ ½`, the types `(2p−1, 2q)` and `(2p, 2q−1)` force `p = q`, and `(2p−3, 2q)` excludes `p ≥ 3/2`.
If `q = 0 < p`, `(2p−1, 0)` forces `p = 1`; likewise for `p = 0 < q`. So every summand is one of
`(0,0), (1,0), (0,1), (½,½), (1,1)`. For two summands (positions) `τ, σ` from this list, `τ ⊗ σ`
contains `(|p−p′|, |q−q′|)` and `(p+p′, q+q′)`. This excludes every pair except `{(1,0),(0,0)}` and
`{(0,1),(0,0)}`, and there the cross term `(1,0)` repeats the `(1,0)` of `Λ²V_{1,0}`. So `V` is one of
`0, V_{0,0}, V_{1,0}, V_{0,1}, V_{½,½}, V_{1,1}`, and `s` is `0`, `so(3)`, `so(4)` or `so(9)` (dim ≤ 36).

**Symplectic.** `S²(V′ ⊕ V″) = S²V′ ⊕ V′ ⊗ V″ ⊕ S²V″`. For each summand: `(2p, 2q)` forces
`|p − q| = ½`; `(2p−2, 2q)` (if `p ≥ 1`) and `(2p, 2q−2)` (if `q ≥ 1`) cannot both hold. So the
summand is one of `(½,0), (0,½), (½,1), (1,½)`, and every pair of these is excluded by
`(|p−p′|,|q−q′|)` or `(p+p′,q+q′)`. So `V` is one of these four or `0`, and `s` is `0`, `sp(2) = su(2)`
or `sp(6)` (dim ≤ 21).

**Exceptional.** `dim s ≤ 248`.

With §5.1, every admissible `s` has `dim s ≤ 248`. ∎

The classical admissible algebras are exactly `su(2)`, `so(4)`, `sp(6)` on `V_{½,1}` or `V_{1,½}`,
and `so(9)` on `V_{1,1}`, matching the computational search (`check/closure_sd_results.txt`, S³
block). The search did not cover exceptional algebras. One of them is admissible:
`g₂ = (1,0) ⊕ (0,1) ⊕ (½, 3/2)` under its maximal-rank `so(4)`. The bound 248 does not depend on
which exceptional algebras are admissible.

## 6. Step (e): no family

Pick `(a,b) ∈ A` with `(2a+1)(2b+1) > 248` (for example `(a,b) = (8,7)`, dimension 255), and a
nonzero `f ∈ U_{a,b}`. `U_{a,b}` is a nontrivial irreducible SO(4)-module, so its fixed subspace,
which is the common kernel of `so(4)` acting by Lie derivative, is zero. Hence some Killing field
`h ∈ U_{1,0} ⊕ U_{0,1} ⊂ X` has `[h, f] = L_h f ≠ 0`.

By hypothesis 4, `‖p_N[h,f]‖ → ‖[h,f]‖_{L²} > 0`. By hypothesis 3 for `w = [x₁,x₂]`,
`‖p_N[h,f] − [p_N h, p_N f]‖ → 0`. So for all large `N`, `[p_N h, p_N f] ≠ 0`, `p_N f ∉ z_N`, and
`π_N p_N f ≠ 0`. `π_N ∘ p_N` is equivariant, so its kernel meets `U_{a,b}` in an invariant subspace,
which is zero by irreducibility. So `π_N p_N` embeds `U_{a,b}` into `s_N`, and
`dim s_N ≥ 255 > 248`, contradicting Theorem 5. ∎

## 7. Adversarial check: what each step needs, and the gaps

| Step | Status | What it rests on |
|---|---|---|
| (a) content `A`, each once | proved here | Peter–Weyl, Clebsch–Gordan, Hodge orthogonality; cross-checked with the curl spectrum |
| surjectivity ⇒ `S_N ⊆ A`, multiplicity ≤ 1 | proved here | complete reducibility, Schur; needs `p_N` onto from `X_fin` (hypothesis 2) |
| compact type ⇒ `g = z ⊕ s`, `π` equivariant | proved (Lean) | ad-invariance only |
| (b) inner action | proved | Der = ad (Lean for the algebraic half); smoothness of continuous homomorphisms (Cartan) |
| (c) parity rule, all `a, b` | proved (Lean) | characters |
| (d) bound 248 | proved modulo the list | Killing–Cartan list; casework machine-checked |
| (e) | proved (Lean) | only the word `[x₁,x₂]` and convergence |

Gaps and assumptions, stated plainly:
1. **Continuity.** Without continuity of `p_N` or surjectivity from `X_fin`, an equivariant
   linear map need not be determined by its values on SO(4)-finite fields. Hypothesis 2 is
   therefore stated on `X_fin`.
2. **Action by automorphisms.** If SO(4) acted on `g_N` linearly but not by Lie automorphisms, step
   (b) would fail. This is part of the class, as in the 2D-record case.
3. **Compact type is an assumption**, as `SIM_DELTA.md` says; non-compact closures (Modin–Preston)
   are not covered.
4. **No classification-free proof** of step (d). The original sketch cited Dynkin 1952; that is not
   needed, only the Killing–Cartan list is.
5. **Correction to the sketch.** The sketch says "at most two simple ideals, of dimension at most
   248". The proof gives more: either one simple ideal (dim ≤ 248), or exactly two, both `su(2)`
   (total `so(4)`). The sketch's list "(so(9), sp(6), g₂ and a few others)" is consistent with
   this; the classical part of that list is complete.

## 8. The 2D-record contrast (S²)

On S², `C^∞(S²)₀ ≅ ⊕_{ℓ ≥ 1} V_ℓ` under SO(3), each once. The same machinery gives:
- Parity: `S²V_j = ⊕_{2j−ℓ even} V_ℓ`, `Λ²V_j = ⊕_{2j−ℓ odd} V_ℓ` (Lemma 4.1).
- `su(V_j)` has adjoint content `V_1 ⊕ ⋯ ⊕ V_{2j}`: integer spins `≥ 1`, each once. It is admissible
  for every `j`, with `dim = (2j+1)² − 1 → ∞`.

So with a 2D record the admissible algebras are unbounded (Zeitlin's `su(N)`), and the argument of
§6 gives no contradiction. The unitary casework is what separates the record dimensions: for a
single SU(2), `V ⊗ V` contains only `V_0, …, V_{2j}`, all admissible except `V_0`. For `sl₂ ⊕ sl₂`,
`V_{p,q} ⊗ V_{p,q}` always contains `(2p, 0)` and `(0, 2q)`, off the two diagonals `|a − b| = 1`.

## 9. Lean map

Modules `lean/mathlib/Unification/S3Closure/` (aggregated in
`Unification/S3Closure.lean`). All names below are in the namespace `Unification.S3Closure`.

| Text | Lean | Status |
|---|---|---|
| Lemma 4.1 (CG, `Λ²`/`S²` of `V_a`) | `Unification.S3Closure.clebsch_gordan`, `Unification.S3Closure.alt2_wts`, `Unification.S3Closure.sym2_wts`, `Unification.S3Closure.su2_parity` | checked, all spins |
| Lemma 4.2 | `Unification.S3Closure.alt2_box`, `Unification.S3Closure.sym2_box`, `Unification.S3Closure.tensor_self`, `Unification.S3Closure.alt2_add`, `Unification.S3Closure.sym2_add` | checked, all weight multisets |
| Prop 4.3 (parity rule) | `Unification.S3Closure.parity_rule`, `Unification.S3Closure.parity_rule_unique`, `Unification.S3Closure.tensor_wts4_self` | checked, all `(a,b)` |
| characters determine types | `Unification.S3Closure.chT_injective`, `Unification.S3Closure.chT4_injective` | checked |
| adjoint contents are the genuine `Λ²`, `S²`, `V⊗V` | `Unification.S3Closure.chT4_alt2V`, `Unification.S3Closure.chT4_sym2V`, `Unification.S3Closure.suT_spec` | checked |
| §5.3 casework | `Unification.S3Closure.su_shape`, `Unification.S3Closure.so_shape`, `Unification.S3Closure.sp_shape`, `Unification.S3Closure.so_table`, `Unification.S3Closure.sp_table`, `Unification.S3Closure.su_table` | checked, every module `V` |
| Theorem 5 (given the list) | `Unification.S3Closure.admissible_bound` | checked |
| §2 compact type | `Unification.S3Closure.derivedAlg_orthogonal`, `Unification.S3Closure.projD_comm_aut` | checked |
| §3 step (b), algebraic half | `Unification.S3Closure.isKilling_of_posDef_invariant`, `Unification.S3Closure.compactType_lift_through_ad` | checked |
| §6 step (e) | `Unification.S3Closure.eventually_projD_ne_zero`, `Unification.S3Closure.schur_injective`, `Unification.S3Closure.finrank_type_le_derived`, `Unification.S3Closure.no_closure_of_bounded` | checked |
| surjectivity bound | `Unification.S3Closure.finrank_derived_le_dimSum` | checked |
| main theorem | `Unification.S3Closure.s3_no_compact_closure` | checked, given the named input |
| §8 contrast | `Unification.S3Closure.zeitlin_admissible`, `Unification.S3Closure.s2_unbounded`, `Unification.S3Closure.s3_su_irreducible`, `Unification.S3Closure.record_dimension_contrast` | checked |

What is not machine-checked:
- **Named input** `KillingCartanInput` (one structure): for each `N`, the content of `[g_N, g_N]` is
  the adjoint content of `su(V)`, `so(V)` or `sp(V)` for some module `V`, or has the dimension of an
  exceptional algebra. It stands for §1–§2 (content = record types not sent into the centre), §3
  and §5.1, and the Killing–Cartan list.
- **Text only**: Proposition 1 (that the SO(4)-finite divergence-free fields on S³ form an
  `S3RecordModel`), and the analytic half of step (b).

## References

- C. Bär, *The curl operator on odd-dimensional manifolds*, J. Math. Phys. **60** (2019) 031501,
  arXiv:1702.02044.
- J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, Springer 1972:
  §5.3 (derivations of semisimple algebras are inner), §6.3 (Weyl's theorem), §11.4 (classification
  of irreducible root systems), §14 (isomorphism theorem), §18 (existence).
- A. Ikeda and Y. Taniguchi, *Spectra and eigenforms of the Laplacian on Sⁿ and Pⁿ(ℂ)*, Osaka J.
  Math. **15** (1978) 515–546.
- A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Birkhäuser 2002: Cor. 4.25 (compact Lie
  algebras are reductive), Thm 6.11 (compact real forms).
- E. B. Dynkin, *Semisimple subalgebras of semisimple Lie algebras*, Mat. Sb. **30** (1952) — **not
  used**; cited by the earlier sketch.
