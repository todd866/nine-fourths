# The link from κ to `KillingPairing.cross`

**Verdict: LINK HOLDS.**

`.cross` is strictly weaker than the κ identity, and it is the existential corollary that identity produces on the round unit S³. The arithmetic statement κ(8, 1, 7) = −1/8 ≠ 0 implies `.cross` for the actual divergence-free fields, once the identifications in §2 are in place. Each of those identifications holds. Grok's "weaker" is the comparison in §3. The implication from the identity to `.cross` holds.

Sources, read from `origin/main` at `07b0fd03f9122b5a6d315b51bc7f8abc598a7d6f` (this worktree is `e2ee54f` and does not contain them):

- `turbulence-ninefourths/docs/S3_NONCOMPACT_PROOF.md` §5 and §7
- `lean/mathlib/Unification/S3ClosureGeneral.lean`, structure `KillingPairing`
- `checks/s3_nogo_numbers.py`, the value κ(8, 1, 7) = −1/8
- `turbulence-ninefourths/docs/S3_NOGO_PROOF.md` §1, Proposition 1, for the type decomposition the text cites

The record domain is S³. "3D" below means that record, not the whole system.

## 1. What `.cross` says

In the Lean file, with doubled spins `killingType = (0, 2)` and `highType = (16, 14)`:

```lean
cross : ∃ f ∈ M.type highType, ∃ f' ∈ M.type highType,
    M.brX f f' ∉ others M.toRecordModel killingType
```

`others K` is the sum of every type submodule other than `K`. Doubled labels are twice the spin: `(0, 2)` is the Killing type `(0, 1)`, and `(16, 14)` is the high type `(8, 7)`.

In the text's notation, for the actual record `X_fin = ⊕_A U_{a,b}` of Proposition 1:

> There exist real fields `f, f' ∈ U_{8,7}` such that `[f, f']` does not lie in `⊕_{(a,b) ≠ (0,1)} U_{a,b}`.

Because that sum is direct, this is the same sentence as: the L²-orthogonal projection `π_{(0,1)}[f, f']` is a nonzero field. The companion field `.killing` (the bracket of two fields inside `U_{0,1}` stays inside `U_{0,1}` and is nonzero) is not part of `.cross`.

Text §5 ends at exactly this existence statement: for `g ∈ U_{8,7}` with `J_i g ≠ 0` and `f := J_i g`,

`⟨[f, g], E_i⟩_{L²} = −c κ ‖J_i g‖²_{L²} ≠ 0`,

hence `h₀ := π_{(0,1)}[f, g] ≠ 0`. The Lean docstring calls that the record-side conclusion of §5, and says the step from `kappa_eight_one_seven` to `.cross` is text only. That step is the subject of this note.

## 2. Does κ ≠ 0 imply `.cross`?

Yes. The arithmetic line does not mention a vector field. The implication is the chain below. Every step was checked; the checks are in §5.

**Normalisation.** On the unit quaternions, the left-invariant orthonormal frame `E_i(q) = q e_i` (`e_1 = i`, `e_2 = j`, `e_3 = k`) satisfies

`[E_i, E_j] = 2 ε_{ijk} E_k`

at every point. The text's `c ≠ 0` is this constant: `c = 2`. Generators divided by `c` obey `[T_i, T_j] = ε_{ijk} T_k`, and on an irreducible spin-`t` summand their Casimir is `−∑_a T_a² = t(t+1)`. Nonvanishing of the pairing uses `c ≠ 0` and `κ ≠ 0`. The round metric fixes the value `c = 2`.

**Which copy of `su(2)`.** `SO(4)` acts by `(g, h) · x = g x h⁻¹`. The flow of a left-invariant field is right multiplication, so `{E_i}` is the infinitesimal right-hand `su(2)`. In Proposition 1 that copy is the type `(0, 1)`: constant coefficients in the left-invariant frame, right spin 1, left spin 0. The right-invariant frame is the other ideal, type `(1, 0)`. `.cross` asks for a component in `(0, 1)`. The pairing below is the inner product with `E_i`.

**Real versus complex.** Both spins 8 and 7 are integers, so `V_8 ⊠ V_7` is of real type and `U_{8,7}` is a real form of dimension `17 · 15 = 255`. The coefficient `κ` is rational. The operators `J_i` and `Σ_i` are real (Lie bracket and pointwise cross product). An identity of real operators on the complexification restricts to the real form. The same chain was run exactly, over `ℚ`, on the real 8-dimensional space of divergence-free fields with linear coefficients, which is the real type `(1/2, 3/2)`.

**Seventeen right-hand copies, one scalar.** `U_{8,7}` is one irreducible `SO(4)`-type. Under the right-hand `su(2)` alone it is seventeen copies of spin 7, one for each state of the left spin. Wigner–Eckart, in the form `Hom(V_b, V_b ⊗ V_1)` one-dimensional, fixes the scalar on each copy. The left factor is a spectator: `Σ` and the orbital part are pure tensors `id ⊗ (frame or orbital generator)`, so every copy carries the same `κ` and the copies do not mix. That is Lemma E. The text's phrase "an irreducible right-spin-`b` multiplet" describes one copy.

**Both fields are divergence-free.** Section 5.1 names `div f = 0` and then drops both derivative terms. The integral `∫ g(u_i)` vanishes because `div g = 0`. Both fields lie in `X = SVect(S³)`, so both divergences are zero. On a closed manifold, `∫ X(φ) = −∫ φ div X`. Left-invariant fields are themselves divergence-free, so `div(∑_i u_i E_i) = ∑_i E_i(u_i)`.

With the ideals as in Proposition 1, the coefficient of `‖J_i g‖²` is `−c κ = 1/4 ≠ 0`.

## 3. Weaker, equal, or stronger?

Write `S` for the identity the text actually computes, and `E` for `.cross`.

- `S`. For every `i ∈ {1, 2, 3}` and every `g ∈ U_{8,7}`,
  `⟨[J_i g, g], E_i⟩_{L²} = −c κ ‖J_i g‖²_{L²}` with `κ = −1/8` and `c = 2`, hence `= (1/4) ‖J_i g‖²_{L²}`.
- `E`. Some pair of fields in `U_{8,7}` has bracket outside `⊕_{(a,b) ≠ (0,1)} U_{a,b}`.

`S` implies `E`: spin 7 is nontrivial, so some `J_i g ≠ 0`, the right-hand side is then nonzero, and a nonzero inner product with `E_i ∈ U_{0,1}` is a nonzero `(0, 1)`-component. `E` does not imply `S`. One nonzero component does not fix the coefficient `−1/8`, and it does not give the identity for every `g`.

So `.cross` is strictly weaker than the κ identity. It is the right strength for the no-go: `s3_no_closure_general'` uses only the existence of `h₀ ≠ 0`.

Under the operator identity of Lemma E, the two nonvanishing statements coincide. If the same identity held with `κ = 0`, then `⟨[f, g], E_i⟩ = 0` for every pair in the type and every `i`, the frame spans `U_{0,1}`, and `.cross` would fail. For this type, `κ ≠ 0` and `.cross` are equivalent. The value `−1/8` is stronger than either.

## 4. Proof

The goal, in a form a later Lean development can cut into lemmas:

**Theorem.** Let `E_1, E_2, E_3` be the left-invariant orthonormal frame on the round unit S³, with `[E_i, E_j] = c ε_{ijk} E_k` and `c = 2`. Let `U_{8,7}` be the real `SO(4)`-type of spin `(8, 7)` inside the divergence-free fields. Then there exist `f, g ∈ U_{8,7}` with `π_{(0,1)}[f, g] ≠ 0`. Equivalently, `[f, g] ∉ ⊕_{(a,b) ≠ (0,1)} U_{a,b}`.

### Lemma A — bracket coefficient

For smooth coefficient functions, `f = ∑_j u_j E_j` and `g = ∑_k v_k E_k`,

`[f, g] = ∑_{j,k,l} c u_j v_k ε_{jkl} E_l + ∑_l (f(v_l) − g(u_l)) E_l`.

If `f` and `g` are divergence-free, the frame is orthonormal, and `S³` is closed, the derivative terms integrate to zero against the constant function and

`⟨[f, g], E_i⟩_{L²} = c ∑_{j,k} ε_{ijk} ∫ u_j v_k dV`.

### Lemma B — frame spin

Define `(O_i u)_k = E_i(u_k)` and `Σ_i = (ad(E_i) − O_i) / c`. Then `Σ_i` has no derivatives,

`(Σ_i u)_k = −ε_{ikm} u_m`,

and Lemmas A and B together give

`⟨[f, g], E_i⟩_{L²} = −c ⟨f, Σ_i g⟩_{L²}`

for divergence-free `f, g`. The three operators `Σ_i` are a real-skew ε-triple for the pointwise cross product: `[Σ_i, Σ_j] = ε_{ijk} Σ_k`, and `−∑_a Σ_a² = 2 Id` on the frame `ℝ³`.

### Lemma C — total spin

Set `L_i = O_i / c` and `J_i = ad(E_i) / c = L_i + Σ_i`. Then `L` and `Σ` commute, each is a real-skew ε-triple, and so is `J`. On coefficient functions of Peter–Weyl spin `ℓ`, `−∑_a L_a² = ℓ(ℓ+1)`. On a coupled subspace of total right spin `b`, `−∑_a J_a² = b(b+1)`.

### Lemma D — which subspace the type is

By Proposition 1: trivialise `TS³` by the left-invariant frame. Left translations fix the frame and act on coefficients; right translations act on coefficients and by the adjoint representation `V_1` on the frame. Coefficient functions of left spin `ℓ` are the functions of type `(ℓ, ℓ)`. Coupling the frame on the right,

`V_ℓ ⊗ V_1 = V_{ℓ+1} ⊕ V_ℓ ⊕ V_{ℓ−1}`

(with the absent summands omitted when the spin would be negative). The summand of total right spin `ℓ` is the gradients. The summands of right spin `ℓ ± 1` are divergence-free, because `div`, as a map of right modules `V_ℓ ⊗ V_1 → V_ℓ`, can land only on the unique `V_ℓ` summand. The construction produces a divergence-free subspace of type `(8, 7)` and dimension `17 · 15 = 255`. Proposition 1 says that type occurs once, at that dimension, so the subspace is `U_{8,7}`: the total-right-spin-`7` summand of (functions of spin `8`) `⊗ ℝ³`. As a right module this is `V_7^{⊕17}`. `Σ` and `L` act as the identity on the left factor. Both preserve `U_{8,7}`, and so does `J`.

### Lemma E — the scalar

On one copy of spin `ℓ` tensor spin `1`, let `P` be the projection onto total spin `b > 0`. A vector operator on that irreducible summand is a scalar multiple of `J` (Wigner–Eckart: `Hom_{su(2)}(V_b, V_b ⊗ V_1)` is one-dimensional for `b > 0`). The scalar is fixed by the Casimirs of the skew generators. With `C(T) = −∑_a T_a²` and `J = L + Σ`,

`C(J) = C(L) + C(Σ) − 2 ∑_a L_a Σ_a`,

so `∑_a L_a Σ_a = (C(L) + C(Σ) − C(J)) / 2`. The contraction on the coupled subspace is

`∑_a Σ_a J_a = ∑_a L_a Σ_a − C(Σ) = (C(L) − C(Σ) − C(J)) / 2`.

Dividing by `∑_a J_a² = −C(J)` gives `κ = (C(J) + C(Σ) − C(L)) / (2 C(J))`, which is

`κ(ℓ, 1, b) = [b(b+1) + 2 − ℓ(ℓ+1)] / [2 b(b+1)]`,

and `P Σ_i P = κ P J_i P`. The same algebra with Hermitian generators `K_a = −i Σ_a` produces the same rational: both sides of the identity are multiplied by `−i`.

For `(ℓ, b) = (8, 7)`,

`κ = (7·8 + 2 − 8·9) / (2·7·8) = (56 + 2 − 72) / 112 = −14/112 = −1/8`.

The left factor is a spectator, so on the whole of `U_{8,7}`

`⟨f, Σ_i g⟩_{L²} = κ ⟨f, J_i g⟩_{L²}` for all `f, g ∈ U_{8,7}`,

with the same `κ = −1/8`. In particular `κ ≠ 0`.

(The closed forms used for the other parities, recorded so a formalisation can share one lemma: for `a ≥ 2`, `κ(a, 1, a−1) = −1/a`, and for `a ≥ 0`, `κ(a, 1, a+1) = 1/(a+1)`. Both are nonzero. The Lean file already proves these rational identities. They are not required for `.cross`, which asks only for the type `(8, 7)`.)

### Lemma F — a real vector with `J_i g ≠ 0`

On the complexification, `J` acts as `id_{17} ⊗ J^{(7)}`. The operator `J^{(7)}_3` has eigenvalue `7` on a highest-weight vector, so it is not the zero operator. It is real, so its restriction to `U_{8,7}` is not zero. Choose `g ∈ U_{8,7}` with `J_i g ≠ 0`, and set `f = J_i g`. Then `f ∈ U_{8,7}`.

### Conclusion

Lemmas A–E give, for this pair,

`⟨[f, g], E_i⟩_{L²} = −c κ ‖J_i g‖²_{L²} = −2 · (−1/8) ‖J_i g‖²_{L²} = (1/4) ‖J_i g‖²_{L²} ≠ 0`.

The fields `E_1, E_2, E_3` are an L²-orthogonal basis of `U_{0,1}` (pointwise orthonormal, constant length). A nonzero inner product with `E_i` means the `(0, 1)`-component of `[f, g]` is nonzero. Proposition 1 gives the direct sum `X_fin = ⊕_A U_{a,b}`, so

`[f, g] ∉ ⊕_{(a,b) ≠ (0,1)} U_{a,b}`.

That is `.cross` for the actual record. ∎

### What a formalisation would assume

Three inputs are geometry or representation theory, and everything else is algebra already shaped like the lemmas above.

1. Lemma A on `SVect(S³)`, including `c = 2` for this frame, and `∫ X(φ) = 0` for divergence-free `X`.
2. Proposition 1: the `(8, 7)` summand is the coupled subspace of Lemma D, and the type sum is direct. The left-invariant frame spans `U_{0,1}`.
3. Lemma E on one `su(2)` copy: `P Σ P = κ P J P` with the displayed `κ`. The spectator step is then the identity `id ⊗ Σ` on `ℝ^{17} ⊗ V_7`.

Given those three, `kappa_eight_one_seven_ne_zero` (already proved in `S3ClosureGeneral.lean`) yields `.cross` by Lemmas B, C, and F. No property of a closure family `g_N` enters.

## 5. Checks

Independent of `s3_nogo_numbers.py` (that script needs sympy, which is not installed here; it was not executed).

Exact, over `ℚ`, on the unit quaternions:

- `[E_1, E_2] = 2 E_3` and cyclic, as an identity of linear vector fields on `ℝ⁴`. So `c = 2`.
- `Σ_i = (ad(E_i) − O_i)/c` agrees with `(Σ_i u)_k = −ε_{ikm} u_m` on every linear basis field.
- The divergence-free linear-coefficient fields form an 8-dimensional space. That is `dim U_{1/2, 3/2} = 2 · 4`.
- On all `8 · 8 · 3 = 192` pairs of a basis of that space, `⟨[f, g], E_i⟩ = −c ⟨f, Σ_i g⟩`, and `⟨f, Σ_i g⟩ = (2/3) ⟨f, J_i g⟩`. The value `2/3` is `κ(1/2, 1, 3/2)`.
- For every basis vector with `J_i g ≠ 0`, `⟨[J_i g, g], E_i⟩ / ‖J_i g‖² = −4/3 = −c · (2/3)`. There are 24 such witnesses.
- The algebraic bracket and the coordinate Lie bracket `[F, G] = DG·F − DF·G` agree to `9 · 10⁻¹⁶` on 192 sample points of S³.
- `κ(8, 1, 7) = −14/112 = −1/8` exactly. For every integer `a` from 2 to 39, `κ(a, 1, a−1) = −1/a` and `κ(a, 1, a+1) = 1/(a+1)`.
- The skew Casimir contraction of Lemma E evaluates to `−1/8` at `(8, 1, 7)` and to `2/3` at `(1/2, 1, 3/2)`.

Float64 check of `P Σ_i P − κ P J_i P` on the `J²`-eigenspace, Frobenius norm of the three blocks:

| `(ℓ, s, b)` | `κ` | dimension | largest residual |
| --- | --- | --- | --- |
| `(8, 1, 7)` | `−1/8` | 15 | `< 2 · 10⁻¹⁵` |
| `(8, 1, 8)` | `1/72` | 17 | `< 4 · 10⁻¹⁵` |
| `(8, 1, 9)` | `1/9` | 19 | `< 3 · 10⁻¹⁵` |
| `(4, 1, 3)` | `−1/4` | 7 | `< 7 · 10⁻¹⁶` |
| `(4, 1, 5)` | `1/5` | 11 | `< 2 · 10⁻¹⁵` |
| `(2, 1, 1)` | `−1/2` | 3 | `< 6 · 10⁻¹⁶` |
| `(2, 1, 3)` | `1/3` | 7 | `< 5 · 10⁻¹⁶` |
| `(1, 1, 1)` | `1/2` | 3 | `< 5 · 10⁻¹⁶` |

The `(8, 7)` block is one right-hand copy. The all-pairs identity on the real type `(1/2, 3/2)` is the same statement with left multiplicity 2, checked exactly rather than in floating point.

## 6. What this does not settle

The no-go's other steps are untouched: the bound 248, the radical, hypothesis 0 on the norms, and the trapping argument in §6–§7. Those consume `.cross` as an existence statement and do not need the value `−1/8`.

Proposition 1 at spin 8 is an input, checked here by the same trivialisation and by an exact run of the whole chain at spin `1/2`, not by a fresh Peter–Weyl argument. The spin-8 matrix identity was corroborated in float64; the scalar itself is the exact Casimir quotient. An exact rational matrix proof of that one block is what `s3_nogo_numbers.py` is for, and it was not re-run in this pass.
