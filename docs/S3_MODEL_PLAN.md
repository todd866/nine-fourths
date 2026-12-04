# A model of `S3RecordModel`: formalisation plan

Status: plan only. No Lean is built here, and nothing in `lean/mathlib/Unification/S3Closure/` changes. The pin is `lean-toolchain` `leanprover/lean4:v4.34.1` and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` (`lean/mathlib/lakefile.toml`). The Mathlib tree is not checked out in this worktree; names below that this repository already imports are marked as such, and the rest are to be confirmed with one search of `.lake/packages/mathlib` at the start of stage 0.

Text: `turbulence-ninefourths/docs/S3_NOGO_PROOF.md` §1 Proposition 1 and §6. The row this plan turns from **(b)** into **(a)** is the shape of the S³ record in `turbulence-ninefourths/docs/BRIDGES.md`: `Unification.S3Closure.S3RecordModel`, together with `Unification.S3ClosureGeneral.MultiplicityOne`. `KillingCartanInput`, `ExcludesType`, `LeviExcludes` and `KillingPairing.cross` stay **(b)**.

Conventions, already fixed in Lean. A spin `j ∈ ½ℕ` is stored doubled. A type index `τ : ℕ × ℕ` means spin `(τ.1 / 2, τ.2 / 2)`. `IsA τ` is `τ.1 = τ.2 + 2 ∨ τ.2 = τ.1 + 2` (`Unification.S3Closure.IsA`), i.e. `|a − b| = 1`. `dimT τ = (τ.1 + 1) * (τ.2 + 1)`. `killingType = (0, 2)` is the left-invariant frame, text `V_1` on the right factor. `highType = (16, 14)` is spin `(8, 7)`, dimension `255`. The text's `V_1` (adjoint, dimension 3) is doubled spin `2`, not doubled spin `1`. `clebsch_gordan n 2` is the triple `n+2`, `n`, `n−2`.

## 0. Fields the instance has to fill

`S3RecordModel G X` extends `RecordModel G X (ℕ × ℕ)` (`Unification/S3Closure/Skeleton.lean`). An inhabitant is one tuple of proofs, not a new copy of the no-go.

| Field | Obligation |
| --- | --- |
| `brX : X →ₗ[ℝ] X →ₗ[ℝ] X` | Lie bracket of vector fields, as a bilinear map on the model. Skew and Jacobi are proved so the map is the real bracket; the structure does not ask for a `LieAlgebra` instance. |
| `act : G →* (X →ₗ[ℝ] X)` | `G` is `SO(4)`, acting by the differential of its action on `S³`. |
| `type : ℕ × ℕ → Submodule ℝ X` | The real isotypic piece of doubled type `τ`, or `⊥`. |
| `type_invariant` | `act σ` preserves `type τ`. |
| `type_irreducible` | A real `act`-invariant submodule of `type τ` is `⊥` or all of `type τ`. |
| `spans` | `⨆ τ, type τ = ⊤`. |
| `acts_nontrivially` | Every nonzero vector of every type is moved by the bracket with some element of `X`. The witness is a Killing field. |
| `finite_type` | Each `type τ` is finite-dimensional. |
| `finrank_type` | `IsA τ → finrank ℝ (type τ) = dimT τ`. Quantified over every `τ : ℕ × ℕ`. |
| `type_eq_bot` | `¬ IsA τ → type τ = ⊥`. |

`MultiplicityOne` (`Unification/S3ClosureGeneral.lean`) is a separate proposition on `M.toRecordModel`:

| Field | Obligation |
| --- | --- |
| `independent : iSupIndep M.type` | The sum of the types is direct. |
| `invariant_le` | Every `Invariant M.act` submodule is the sum of its intersections with the types. `Invariant` is the abbreviation at `S3ClosureGeneral.lean` line 323. |

`finrank_type` and `spans` together force `X` to contain a subspace of dimension `dimT τ` for every record type. Those dimensions are unbounded, so `X` is infinite-dimensional. Each proof below is uniform in the degree, so the infinity is one argument, not an infinite family of files.

The narrow theorem `s3_no_compact_closure'` only *reads* `type (16, 14)`, its dimension, its irreducibility and `acts_nontrivially`. The corollary `s3_no_compact_closure` reads `finrank_type` again inside `finrank_derived_le_dimSum`, for every index that lands in `content`. A content can name any `IsA` index of dimension at most `248`. Discharging the **(b)** row means proving the fields as they are written, for every `τ`.

## 1. Representation

**Choice: the left-invariant quaternionic frame on `S³ ≅ SU(2)`, with harmonic polynomial coefficients.** A vector field is three functions on the sphere, written `∑ f i * E i`. The group is the double cover, not an unstructured subgroup of `GL(4)`.

`Quaternion ℝ` supplies the sphere, the three fields and both factors of `Spin(4)`.

- Unit quaternions `{q // normSq q = 1}` are `S³`, and they are `SU(2)`.
- Left-invariant fields are right multiplications: `(E ξ) q = q * ξ` for `ξ ∈ {i, j, k}`. Each is linear, tangent to every sphere (`⟪q * ξ, q⟫ = 0`), and trace-free, so divergence-free.
- `(g, h) • q = g * q * star h`. Left multiplication fixes each `E ξ`. Right multiplication rotates the frame by the adjoint representation, text `V_1`, doubled spin `2`. The kernel of the action on `ℍ ≅ ℝ⁴` is `{(1,1), (−1,−1)}`. The image lands in `SO(4)` because the domain is connected and the identity has determinant `1`.

Divergence in this frame is a derivation on the three coefficients. For an orthonormal divergence-free frame, `div (∑ f i * E i) = ∑ E i (f i)`. There is no Hodge star and no second fundamental form. The spherical Laplacian on coefficient degree `n` is `∑ i, E i (E i ·)`, and the gradient `(E i f)_i` is an explicit section of that map.

Ambient polynomial maps `ℝ⁴ → ℝ⁴` make the two scalar conditions `⟪P(x), x⟫ = 0` and `∑ ∂i P i = 0` equally algebraic, and section 2 uses them as the curl-degree count. They do not name the factors of `Spin(4)`. Those factors are the two `su(2)` triples inside this frame (left-invariant and right-invariant). Starting from `SO(4) ⊂ M₄(ℝ)` postpones that choice until the middle of the proof. Starting from quaternions makes it the definition of the action.

Peter–Weyl is not used. `X` is the space of fields whose three coefficients are finite sums of harmonic homogeneous polynomials and whose divergence vanishes. The text's identification of the `SO(4)`-finite smooth fields with the polynomial fields is the density sentence in §0 of the text (hypothesis 2); it is not a field of `S3RecordModel`. The no-go's step (e) evaluates the bracket and the norm on one type and one Killing field, both polynomial.

## 2. Types, without Peter–Weyl

Two gradings of the same fields. They differ by a shift of one, and the plan keeps both names.

**Coefficient degree.** `H n` is the real vector space of homogeneous harmonic polynomials of degree `n` in four variables, `finrank (H n) = (n + 1)^2`. A field of coefficient degree `n` is a triple `(f 0, f 1, f 2)` with each `f i ∈ H n`. For `n ≥ 1` the divergence `∑ E i (f i) : (H n)³ → H n` is surjective, because `div (grad f) = λ n • f` with `λ n = ∑ E i (E i f)` and `λ n ≠ 0`. Rank-nullity gives

```text
finrank (divFree n) = 2 * (n + 1) ^ 2     (n ≥ 1)
finrank (divFree 0) = 3
```

`divFree 0` is the span of `E i` themselves. The eigenvalue is `−n(n+2)`: the radial decomposition `Δ_ℝ = ∂rr + (3/r) ∂r + r⁻² Δ_S` on a homogeneous harmonic, with `Δ_ℝ h = 0` and Euler `∑ x i * ∂i h = n * h`, gives `Δ_S h = −n(n+2) h`. Mathlib's Euler identity is already imported by this repository. The section only needs the scalar to be nonzero, which holds for `n ≥ 1`.

**Curl / ambient degree.** Separately, let `W k` be the space of polynomial maps `P : ℝ⁴ → ℝ⁴` whose components lie in `H k`, with `div P = 0` and `⟪x, P(x)⟫ = 0` as polynomials. Two explicit sections give the dimension for every `k ≥ 1`:

- Divergence, from `H (k − 1)` into `(H k)⁴`. For `f` harmonic of degree `m = k − 1`,
  `P i = x i * f − (r² * ∂i f) / (2 * k)`.
  Each component is harmonic, and `div P = (k + 1) ^ 2 / k • f`.
- Tangency, from `H (k + 1)` into the kernel of `div`. For `h` harmonic of degree `k + 1`,
  `P i = ∂i h / (k + 1)`.
  Then `div P = 0` and `⟪x, P⟫ = h`.

Rank-nullity:

```text
finrank (W k) = 4 * (k + 1) ^ 2 − k ^ 2 − (k + 2) ^ 2 = 2 * k * (k + 2)
```

Checked for `1 ≤ k ≤ 20`, including the two ends `k = 1` (dimension `6`) and `k = 15` (dimension `510`).

**How the gradings meet.** `H n` will be proved isomorphic to the external tensor of doubled spin `n` with itself, by a highest-weight vector of weight `(n, n)` whose lowering orbit has dimension `(n + 1)^2` and therefore fills `H n`. Tensor the right factor with the frame (doubled spin `2`) and apply the existing `Unification.S3Closure.clebsch_gordan`. For `n ≥ 2`, `cgT n 2` is the three doubled spins `n+2`, `n`, `n−2`, so the fields of coefficient degree `n` split into doubled types `(n, n+2)`, `(n, n)`, `(n, n−2)`, of dimensions `(n+1)(n+3)`, `(n+1)^2`, `(n+1)(n−1)`. They add to `3 (n+1)^2`, which is the whole coefficient space, so each occurs once. For `n = 1`, `cgT 1 2` is only `3` and `1`: types `(1, 3)` and `(1, 1)`, dimensions `8` and `4`. The formal down-dimension `(n+1)(n−1)` is `0` at `n = 1`, and there is no type `(1, −1)`.

The middle summand is the gradients: `grad` is equivariant, injective on `H n` for `n ≥ 1` (the Laplacian scalar), and `(n, n)` occurs once, so the image of `grad` is that summand. The kernel of `div` is the complementary sum of the outer types. Its dimension is `(n+1)(n+3) + (n+1)(n−1) = 2 (n+1)^2`, which is `finrank (divFree n)`. At `n = 1` that kernel is the single type `(1, 3)`.

Those two are record types. Their curl degrees are `n+1` and `n−1`:

| Coefficient piece | Doubled type | Curl degree `k = a + b` | Dimension |
| --- | --- | --- | --- |
| up, from degree `n` | `(n, n+2)` | `n + 1` | `(n+1)(n+3)` |
| down, from degree `n` | `(n, n−2)` | `n − 1` | `(n+1)(n−1)` |

Reassembled, `W k` is the up-piece of coefficient degree `k − 1` plus the down-piece of coefficient degree `k + 1`. Each has dimension `k (k + 2)`, and the sum is `2 k (k + 2)`, matching `finrank (W k)`. For `k = 1` this is `(0, 2) ⊕ (2, 0)`, the two Killing copies, dimension `3 + 3`. For `k = 15` it is `(14, 16) ⊕ (16, 14)`, dimension `255 + 255`.

**Highest-weight vectors.** Work over `ℂ` on the complexification, then descend. The monomial module `Mon n` has basis `z1^{n−s} z2^s` for `s = 0,…,n`, dimension `n+1` by `card_wts`. The `sl₂` triple acts by the usual matrices; the lowering operator sends basis vector `s` to a nonzero multiple of basis vector `s+1`. Any nonzero complex subspace invariant under the triple contains a lowest-weight line and therefore the whole basis. That is `monomial_irreducible`. The external product `Mon n1 ⊗ Mon n2` is irreducible of dimension `(n1+1)(n2+1)` by the same argument on a pair of indices (a nonzero element has a bi-weight, and the two lowerings generate the rectangle). Its weights are `wts n1 ×ˢ wts n2`, i.e. `wts4 (n1, n2)`, so `chT4_injective` applies to anything with the same character.

The real group acts by quaternion multiplication, which is polynomial on the monomials. A real subspace invariant under the group is invariant under the derivatives at the identity along `t ↦ cos t + ξ sin t`, and those derivatives are the `sl₂` triple. Group irreducibility follows from Lie-algebra irreducibility. No Haar integral.

The embedding into the fields: `φ n = (q0 + I q1) ^ n` is the highest-weight function of doubled weight `(n, n)` in `H n`. Let `E₊` be the complex frame vector of right weight `+1` (a complex linear combination of `E i`; the real and imaginary parts stay in the real span). The algebraic projection off gradients

```text
π (f • X) = f • X − λ n ⁻¹ • grad (X f)
```

kills the middle Clebsch–Gordan channel and keeps the outer ones. The right weight of `φ n • E₊` is `n/2 + 1`, and every gradient of an `H n` function has right spin `n/2`, so the highest-weight line is not a gradient and `π (φ n • E₊) ≠ 0`. Its `U(su(2) ⊕ su(2))` orbit is an irreducible submodule of `divFree n` of doubled type `(n, n+2)` and dimension `(n+1)(n+3)`. The symmetric construction with the left-handed frame, or with `E₋` on a higher coefficient degree, fills `(n+2, n)`. Comparing dimensions with `finrank (divFree n)` and with `finrank (W k)`, each image is the whole isotypic piece and the two pieces intersect at `0`.

**Multiplicity one.** Distinct doubled pairs have distinct bi-weights, so there is no equivariant isomorphism between them, including the twins `(k+1, k−1)` and `(k−1, k+1)` (their Casimirs `n(n+2)/4` differ). `X` is the internal sum of these images. A group-invariant submodule of a multiplicity-free algebraic direct sum of irreps is the sum of the pieces it contains: project along the direct sum (the projections are the coordinate maps of the sum, equivariant because each summand is invariant) and apply irreducibility on each coordinate. That is `independent` and `invariant_le`.

**Nonzero bracket.** On each record type the highest weight is not `(0, 0)`, because `|a − b| = 1`. The corresponding Cartan generator, realised as a Killing field, acts on the highest-weight vector by a nonzero scalar. Hence for that vector `brX h f ≠ 0`. The set of vectors fixed by all of `so(4)` is a proper invariant subspace, so it is `0`, and every nonzero vector of the type is moved by some Killing field. This is `acts_nontrivially` for every `τ` at once, including `(16, 14)`.

**Real form.** Record types have `a + b ∈ ℤ`, so `(−1, −1)` acts as `(+1)`. The real fields are the conjugation-fixed points of the complex isotypic piece. A real invariant subspace complexifies to a complex invariant subspace, so real irreducibility follows from complex irreducibility. `type_irreducible` quantifies over real submodules; the descent is part of stage 4, not an afterthought.

**Bracket.** `VectorField.lieBracket` from `Mathlib.Analysis.Calculus.VectorField` (imported by `Whole/Bracket.lean`) is the ambient bracket. It preserves polynomial, tangent, divergence-free fields: `div [V, W] = V(div W) − W(div V)` in `ℝ⁴`, and a field tangent to every sphere stays tangent after bracketing with another such field. The harmonic representative is unique (stage 1), and two polynomials that agree on the sphere have the same harmonic representative, because a harmonic polynomial vanishing on `S³` is identically zero (leading homogeneous piece would be `r²` times something and still harmonic, while `Δ(r² u) = 4 (deg u + 2) u`). Define `brX` as that representative. On the sphere it is the vector-field bracket. Compute the structure constants of `E i` with this operator and record whatever sign `lieBracket` produces; `[E 1, E 2] ≠ 0` is the fact used later, and the span is `killingType`.

**Inner product.** The Fischer product `fischer f g`, the constant term of `f(∂) g`, is positive definite on all polynomials (`α!` on the monomial basis) and therefore on `H n` and on `W k`. Orthogonal changes of variables preserve it, because `⟪exp⟪a, x⟫, exp⟪b, x⟫⟫ = exp⟪a, b⟫`. Sum it over the three frame coefficients, or over the four ambient components. Stages 0–6 inhabit `S3RecordModel` with this inner product. Stage 7 identifies it with the round `L²` product up to the explicit degree-wise factor below. The docstring on `RecordModel` says the inner product is the `L²` norm; until stage 7 the instance is the real fields with the unique invariant product up to those factors, and `s3_no_compact_closure'` applies to that normed space.

## 3. Inventory

### Already in this repository, at this pin

Used as themselves, not rebuilt.

| Name | Where | Role here |
| --- | --- | --- |
| `IsA`, `dimT`, `dimSum` | `S3Closure/Casework.lean` | The predicates and the dimension the model must match. |
| `killingType`, `highType`, `dimT_highType` | `S3ClosureGeneral.lean` | `(0, 2)`, `(16, 14)`, `255`. |
| `wts`, `wts4`, `clebsch_gordan`, `clebsch_gordan4`, `chT4_injective` | `S3Closure/Characters.lean` | Characters of the monomial modules. The geometric modules are shown to have these weights; Clebsch–Gordan is not reproved. |
| `RecordModel`, `S3RecordModel`, `s3_no_compact_closure'` | `S3Closure/Skeleton.lean` | The structure that is inhabited. No edit. |
| `MultiplicityOne`, `Invariant` | `S3ClosureGeneral.lean` | The second inhabitant. No edit. |
| `lieBracket`, `pullback_lieBracket` | `Mathlib.Analysis.Calculus.VectorField`, via `Whole/Bracket.lean` | The bracket on polynomial maps. |
| Euler identity | `Mathlib.RingTheory.MvPolynomial.EulerIdentity`, via `Whole/HigherOrder.lean` | `∑ x i * ∂i` on homogeneous polynomials. |
| `MvPolynomial` funext | `Mathlib.Algebra.MvPolynomial.Funext` | Polynomials agreeing as functions agree as polynomials. |
| Rank-nullity, `finrank`, `FiniteDimensional` | `Mathlib.LinearAlgebra.Dimension.RankNullity` and `FiniteDimensional`, imported in several files | The dimension arithmetic. |
| `InnerProductSpace`, `Submodule.orthogonal`, `starProjection` | used throughout `Skeleton.lean` | The norm on `X`. The closure proofs already use them on `g_N`. |
| `LieAlgebra.IsKilling`, `LieDerivation.IsKilling.exists_eq_ad`, `LieAlgebra.radical` | `S3Closure/Inner.lean`, `S3ClosureGeneral.lean` | Closure side. The model does not go through `LieModule`. |

`LieModule`, `LieAlgebra.radical` and the project's `schur_injective` are the wrong layer for `X`. `X` is infinite-dimensional, `brX` is a bare bilinear map, and irreducibility is the group-submodule field `type_irreducible`. Schur for the closure maps is already proved.

### In Mathlib, to be confirmed by name at the pin, then used

Not imported in this repository. Present in Mathlib well before 4.34; stage 0 starts by opening the declaration rather than redefining it.

| Construction | Expected module | Use |
| --- | --- | --- |
| `Quaternion ℝ`, `normSq`, `star` | `Mathlib.Analysis.Quaternion` | The sphere and the multiplication. |
| `MvPolynomial.pderiv`, `IsHomogeneous` | `Mathlib.Algebra.MvPolynomial.PDeriv`, `MvPolynomial.Basic` or the homogeneous file beside them | Laplacian, divergence, Euler. |
| `Matrix.specialOrthogonalGroup (Fin 4) ℝ` | `Mathlib.LinearAlgebra.Matrix.Orthogonal` or the special-linear neighbours (this repo imports `Matrix.SpecialLinearGroup` and `LinearAlgebra.UnitaryGroup`) | The group `G`. |
| `Complexification` / `TensorProduct ℝ ℂ` | `Mathlib.LinearAlgebra.Complexification` or `TensorProduct` (tensor is imported) | Real form of a complex irrep. |
| Eigenspace of a single operator | `Mathlib.LinearAlgebra.Eigenspace.Triangularizable` is already imported by `Whole/ZeitlinWeyl.lean` | Casimir eigenspaces, if the highest-weight orbit is compared to a kernel. |

### Absent, and left absent

| Gap | Why it stays out |
| --- | --- |
| Peter–Weyl, matrix-coefficient density in `C^∞` | The model is the polynomial fields. Density is the text's hypothesis 2, not a field of the structure. |
| Hodge theory, Riemannian `div` on `S³`, de Rham cohomology | Replaced by `∑ E i (f i)` and by `Δ(r² u) = 4 (deg u + 2) u`. |
| A named spherical-harmonic module | `H n` is built from `MvPolynomial (Fin 4) ℝ` in a few hundred lines. |
| Weyl's complete reducibility for a compact group on an infinite-dimensional space | Each finite-degree piece is split by an explicit orbit, then dimensions match. |
| Haar measure on `SO(4)` | The torus action used for weights is the explicit circle `cos t + ξ sin t`. Invariant inner products are the Fischer product, checked on the exponential generating function. |
| Root-system classification, `FDRep` of a general semisimple algebra | Heavier than `Mon n`, and it would not produce the vector fields. |
| Mathlib `Schur` for compact groups | Pairwise vanishing of `Hom` is the bi-weight comparison plus `monomial_irreducible`. |

### Built here

The eight files in section 4. Rough total **5 000–7 000 lines** of Lean in the style of `Characters.lean` (explicit rewrites, `omega` on the arithmetic, no `sorry`). The ranges are estimates, not measurements. `decide` is appropriate for closed arithmetic such as `dimT (16, 14) = 255`, which is already `rfl`. It is the wrong tool for a matrix of size `510`.

## 4. Files and stages

Planned namespace `S3Model`, under `Unification` (not yet written). Directory `lean/mathlib/Unification/S3Model/`. Each file imports the previous ones and, from stage 4 on, `Unification.S3Closure.Characters`. No file imports the no-go skeleton except the last two, which only inhabit the existing structures.

```text
S1 Harmonic.lean          (no group)
S0 Quaternions.lean       (no polynomials)
        \                 /
         S2 Frame.lean
              |
         S3 Action.lean
              |
         S4 Highest.lean
              |
         S5 Record.lean          inhabitant of S3RecordModel
              |
         S6 Multiplicity.lean    inhabitant of MultiplicityOne
              |
         S7 L2.lean              Fischer = c_k * L²
```

S0 and S1 are independent.

### Stage 0 — `Quaternions.lean` (450–700 lines)

`UnitQuat`, the basis `1, i, j, k`, the linear isometry `ℍ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4)`.

- `E i : Quaternion ℝ → Quaternion ℝ`, right multiplication by the imaginary units.
- `tangent_E`, `orthonormal_E` (right multiplication by a unit preserves `normSq`).
- `spinAct : UnitQuat × UnitQuat →* (ℍ ≃ₗ[ℝ] ℍ)`, `(g, h) • q = g * q * star h`.
- `spinAct_ker`: the kernel on the sphere is `{(1,1), (−1,−1)}`.
- `spinAct_mem_SO4 : G`, with `abbrev G := Matrix.specialOrthogonalGroup (Fin 4) ℝ`, after the name is confirmed.
- `left_fixes_frame`, `right_acts_by_adjoint`: the derivative of the right factor on `span {E i}` is the doubled-spin-`2` representation. This is the check that `killingType = (0, 2)` really is this span.

### Stage 1 — `Harmonic.lean` (450–700 lines)

`R k`, the homogeneous component of `MvPolynomial (Fin 4) ℝ` of degree `k`, with the monomial basis and `finrank = Nat.choose (k + 3) 3`.

- `laplacian : R k →ₗ[ℝ] R (k − 2)`.
- `laplacian_r2`: for `u` harmonic of degree `d`, `Δ (r² * u) = 4 * (d + 2) * u`.
- `harmonicDecomp`: every homogeneous polynomial is uniquely `h + r² * q` with `h` harmonic. Induction on degree, using the scalar `4 * (d + 2) ≠ 0`.
- `finrank_harmonic`: `finrank (H k) = (k + 1) ^ 2`.
- `harmonic_vanish_sphere`: a sum of harmonic homogeneous polynomials that vanishes on `S³` is the zero polynomial. Leading piece divisible by `r²` cannot be harmonic.

### Stage 2 — `Frame.lean` (500–800 lines)

Depends on S0 and S1. The derivations `E i` on polynomials, by directional derivative along the linear field.

- `E_preserves_harmonic : H n →ₗ[ℝ] H n`. Linear skew fields commute with `Δ` and with Euler.
- `sphereLaplacian_eigen`: `∑ i, E i (E i f) = −(n * (n + 2)) • f` on `H n`. The radial decomposition `Δ_ℝ = ∂rr + (3/r) ∂r + r⁻² Δ_S` on a homogeneous harmonic gives `Δ_S = −n(n+2)`, and `sphereDiv_eq_ambientDiv` identifies `∑ E i (E i f)` with that operator. Nonzero for `n ≥ 1`.
- `sphereDiv_eq_ambientDiv`: a polynomial vector field tangent to every sphere has spherical divergence equal to the ambient divergence. Proof from the product rule and `trace` on the tangent space; the radial derivative of `⟪V, x⟫` vanishes identically when `⟪V, x⟫` vanishes identically. Consequence: `div (E i) = 0`, and `div (∑ f i * E i) = ∑ E i (f i)`.
- `divFree n : Submodule ℝ ((H n)³)`.
- `gradSection`: `div (grad f) = c n • f`.
- `finrank_divFree`: `2 * (n + 1) ^ 2` for `n ≥ 1`, and `3` for `n = 0`.
- `ambientW k` and `finrank_ambientW`: the two sections of section 2, conclusion `2 * k * (k + 2)`.
- `degree_reassemble` (stated here, proved in stage 4 once the types exist): `W k` is the up-piece of coefficient degree `k − 1` plus the down-piece of coefficient degree `k + 1`.

`finrank_divFree` and `finrank_ambientW` are the first theorems that are about the real fields. They are uniform in the degree. `k = 15` is the specialisation `finrank_ambientW 15 = 510`, by `omega`, not by a matrix.

### Stage 3 — `Action.lean` (600–900 lines)

- `actPoly`: `(k • P) x = k (P (k⁻¹ x))` on polynomial maps, and the same formula on coefficient triples through the frame.
- `actPoly_preserves`: tangency, divergence, harmonic degree, `divFree n`, `W k`.
- `act_factors`: `(−1, −1)` acts as the identity on every record piece (proved in general in stage 4; for functions of type `(n, n)` it is immediate, `(−1)^{n} * (−1)^{n} = 1`).
- `so4Act : G →* (fields →ₗ[ℝ] fields)`, the descended action. This is `RecordModel.act`.
- `killingBracket`: `lieBracket (E i) (E j)` is a constant multiple of `E k`, nonzero. The six-dimensional space `W 1` splits into the two triples.

### Stage 4 — `Highest.lean` (1 000–1 400 lines)

- `Mon n`, the monomial basis, the `sl₂` triple, `monomial_irreducible`, `finrank (Mon n) = n + 1`.
- `weights_monomial`: the weights are `wts n`. One `simp` per basis vector, then `clebsch_gordan`.
- `box_irreducible`: `Mon n1 ⊗ Mon n2`, weights `wts4`.
- `H_eq_box`: the highest-weight function `φ n` generates a copy of `Mon n ⊗ Mon n` inside `H n`; dimensions agree, so `H n` is that copy.
- `hwField`: `π (φ n • E₊) ≠ 0`, orbit of doubled type `(n, n+2)`.
- `divFree_split`: for `n ≥ 2`, `divFree n` is the internal sum of the images of types `(n, n+2)` and `(n, n−2)`, dimensions `(n+1)(n+3)` and `(n+1)(n−1)`. At `n = 1` the second dimension is `0` and `divFree 1` is the single type `(1, 3)`, dimension `8`. At `n = 0`, `divFree 0` is the single type `(0, 2)`, dimension `3`.
- `real_irreducible`: complexification argument, so the real image satisfies the quantifiers in `type_irreducible`.
- `degree_reassemble` proved: the two images inside `W k` have dimensions adding to `finrank_ambientW k`, so they are all of `W k`.

### Stage 5 — `Record.lean` (800–1 100 lines)

- `X` is the algebraic direct sum over `n` of `divFree n`, equivalently over `k ≥ 1` of `W k`, transported along `degree_reassemble`. The equivalence is an equality of subspaces of maps `S³ → ℝ⁴`, not an abstract dimension count.
- `type τ` is the image built in stage 4 when `IsA τ`, and `⊥` otherwise.
- `brX` is the harmonic representative of `VectorField.lieBracket`.
- `fischer` on `X`, positive definite, `G`-invariant. `InnerProductSpace ℝ X` on the finitely supported sum (each vector meets finitely many degrees; the square of the norm is a finite sum).
- `finite_type`, `finrank_type` (rewrite to `dimT`), `type_eq_bot`, `spans`, `type_invariant`, `type_irreducible`, `acts_nontrivially`.
- `def s3PolynomialModel : S3RecordModel G X`.

`acts_nontrivially` is the Cartan argument of section 2. One extra lemma, `killing_bracket_ne_zero`, records `[E 1, E 2] ≠ 0` inside `type killingType`. That is the `.killing` half of `KillingPairing`. The `.cross` half is not this plan.

### Stage 6 — `Multiplicity.lean` (350–550 lines)

- `direct_sum_internal : iSupIndep type`, from the direct sum in stage 5 and `divFree_split`.
- `no_cross_hom`: `Hom_G (type τ, type σ) = 0` when `τ ≠ σ`, by bi-weights.
- `invariant_split`: an invariant submodule is the sum of its intersections with the types.
- `theorem s3PolynomialModel_multiplicity : MultiplicityOne s3PolynomialModel.toRecordModel`.

### Stage 7 — `L2.lean` (400–800 lines if a radial disintegration is already in the pin; 800–1 200 if it has to be built for `ℝ⁴`)

For `f, g` homogeneous of degree `k`,

```text
∫_{ℝ⁴} f(x) g(x) exp(−‖x‖²) dx
  = (∫₀^∞ r ^ (2k + 3) exp(−r²) dr) * ∫_{S³} f g dσ
```

The left side is a product of one-dimensional Gaussian moments (`integral_gaussian` is the expected Mathlib name; confirm). The radial integral is a Gamma value. Solving for the spherical integral gives `∫_{S³} f g dσ = c k * fischer f g` on `H k`, with `c k > 0`. On coordinate functions, `c` is fixed by `∫_{S³} ω₁² dσ = π² / 2` and `σ(S³) = 2 π²`, which is the same Gaussian with `k = 1` and `fischer x₁ x₁ = 1`. Scale the Fischer product by `c k` on each degree so the inner product on `X` is the round `L²` product. Until this file, say so in the module docstring of `s3PolynomialModel`.

Stage 7 starts with a search of the pin for Hausdorff measure on `Metric.sphere` or a polar-coordinate integration formula. If either is present, use it. If neither is, the stage is the radial disintegration for polynomials on `ℝ⁴ \ {0}` only.

### Line totals

| Stage | Lines |
| --- | --- |
| 0 Quaternions | 450–700 |
| 1 Harmonic | 450–700 |
| 2 Frame and dimensions | 500–800 |
| 3 Action | 600–900 |
| 4 Highest weight | 1 000–1 400 |
| 5 `S3RecordModel` | 800–1 100 |
| 6 `MultiplicityOne` | 350–550 |
| 7 `L²` scale | 400–1 200 |
| **Total** | **about 5 000–7 000** |

A cutoff at a fixed degree does not shrink this. The proofs are inductions and sections written with a variable `k`. Specialising to `k ≤ 15` replaces `omega` with a copy of the same argument, or with a matrix no one should `decide`.

### Smallest first stage

Compile S0, S1 and S2. The review theorem is the planned `S3Model.finrank_ambientW`:

```text
∀ k ≥ 1, finrank ℝ (W k) = 2 * k * (k + 2)
```

with `W k` a submodule of polynomial maps `ℝ⁴ → ℝ⁴`, together with `finrank_divFree`. Specialisations: `finrank (W 1) = 6`, `finrank (W 15) = 510`. This is about a third of the estimate, roughly **1 500–2 200 lines**, and it is the dimension half of Proposition 1.

It does not inhabit `S3RecordModel`. Nothing smaller does, for the reason in the next section. The first inhabitant is the end of stage 5.

## 5. A finite-type model

`a + b ≤ 8` does not contain the collision. For a record type, `k = a + b` is an integer and one of the two types at that `k` has dimension `k (k + 2)`. The maximum for `k ≤ 8` is `8 * 10 = 80`, at doubled indices `(9, 7)` and `(7, 9)`, spin `(4.5, 3.5)` and `(3.5, 4.5)`. `80 < 248`, so `no_closure_of_bounded` does not apply to any of these types. The first record types of dimension greater than `248` are doubled `(16, 14)` and `(14, 16)`, spin `(8, 7)` and `(7, 8)`, with `a + b = 15` and dimension `255`. The largest record type of dimension at most `248` is doubled `(15, 13)` (and its swap), spin `(7.5, 6.5)`, dimension `224`.

The structure as written does not admit a truncated model. `finrank_type` says `finrank (type τ) = dimT τ` for every `IsA τ`, and `dimT (2n, 2n − 2) = (2n + 1) (2n − 1)` is unbounded. `type_eq_bot` only kills indices that fail `IsA`. Setting a record type to `⊥` contradicts `finrank_type`.

A degree cutoff is also not a Lie subalgebra of the real fields. The bracket of two fields of curl degree `k` has a component of degree `2k − 1` (text §5.2: the top piece of `[V_{a,b}, V_{a,b}]` is `(2a−1, 2b)` or `(2a, 2b−1)`). For `(8, 7)`, `k = 15` and the top degree is `29`. Any subspace that contains `U_{8,7}` and is closed under the real bracket contains types of arbitrarily large degree. Projecting the bracket back onto a finite sum would be a different bilinear map, and `word_consistent` would then be about that map.

`s3_no_compact_closure'` does not mention the other types, but it quantifies over an `S3RecordModel`, and an inhabitant has to fill every field. Changing the structure is what would make a finite object typecheck. The change that looks smallest is

```lean
finrank_type : ∀ τ, IsA τ → type τ ≠ ⊥ → finrank ℝ (type τ) = dimT τ
```

with `type (16, 14) ≠ ⊥` recorded separately. That change weakens the theorem. `spans` would describe the sum of whichever types were actually built. `s3_no_compact_closure` on that smaller `X` says the smaller space has no compact closure. If the omitted types include anything the real bracket of `U_{8,7}` produces, the smaller space is not closed under `brX`, so the instance is not a model of the divergence-free fields. Keeping the real bracket forces the types back in.

No edit to `Skeleton.lean`. The uniform argument of stages 2 and 4 is the finite piece of work that covers every `τ`, including those the narrow proof never reads and those `content` can name.

## 6. Hollowness

`X` is a space of maps on the sphere, not `⨁ τ, Fin (dimT τ) → ℝ` with a bracket chosen to fit the fields. The following are theorems of the plan, and an inhabitant that skips one of them is not this model.

1. **Carrier.** `X` is the set of restrictions to `S³` of `⨁ k, W k`, equivalently the triples in `⨁ n, divFree n`. `harmonic_vanish_sphere` says the restriction is injective.
2. **Types.** `type τ` is the image of the highest-weight orbit inside that space. Its dimension equals `dimT τ` because the orbit and `W k` have been counted separately and agree.
3. **Group.** `act` is the restriction of `(k • P) x = k (P (k⁻¹ x))`, descended along `spinAct_ker`.
4. **Bracket.** `brX V W` agrees on `S³` with `VectorField.lieBracket V W`.
5. **Norm.** The Fischer product is positive definite and `G`-invariant. Stage 7 scales it to the spherical integral. The module docstring states which of the two the current instance uses.
6. **Exhaustion.** `degree_reassemble` says every polynomial divergence-free tangent field is the sum of the record types. That is `spans` and `type_eq_bot`.

An abstract multiplicity-free module with dimensions `dimT` and a nonzero `so(4)` action would inhabit the same structure fields and would not be this plan. The test is that `brX` and `act` are definitionally, or by a proved `simp` lemma, the operations on polynomial maps.

## 7. What stays a named input

| Input | After this plan |
| --- | --- |
| Shape of the record, `S3RecordModel` | **(a)**, by `s3PolynomialModel`. |
| `MultiplicityOne` | **(a)**, by `s3PolynomialModel_multiplicity`. |
| `KillingPairing.killing` | A lemma of stage 5 (`[E 1, E 2] ≠ 0` in `type killingType`). |
| `KillingPairing.cross` | Still **(b)**. The scalar `kappa_eight_one_seven = −1/8` is already proved; the passage from that scalar to a nonzero Killing component of a bracket of two `(16, 14)` fields is the integral argument in the text, and it is not one of these stages. |
| `ExcludesType`, `KillingCartanInput`, `LeviExcludes` | Still **(b)**. They constrain `g_N`, not the record. |
| Analytic half of step (b) in the text | Still text. Continuous homomorphisms of Lie groups are smooth. `Inner.lean` keeps the algebraic half. |

## 8. Review of a stage

Each stage is done when its main theorem prints with the standard axioms only (`#print axioms`), the file contains no `sorry`, and the arithmetic specialisations evaluate by `rfl` or `omega`:

- `finrank (H n) = (n + 1) ^ 2`
- `finrank (divFree 0) = 3`
- `finrank (W 1) = 6`
- `finrank (W 15) = 510`
- `dimT (16, 14) = 255`

Stage 5 is done when `s3PolynomialModel` elaborates. Stage 6 is done when `s3PolynomialModel_multiplicity` elaborates. Stage 7 is done when the inner product in the instance is the scaled one and the docstring says `L²`.
