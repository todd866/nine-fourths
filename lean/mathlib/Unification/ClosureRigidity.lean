import Unification.BracketClassification
import Unification.InfiniteWhole
import Whole.ZeitlinHardness

/-!
# Closure Rigidity on the Sphere: Every Structure-Preserving Closure Is Zeitlin's and Pays `ω`

This module formalizes the complexity chain and delimiting counterexamples answering the objection
that the `N^ω` cost belongs to Zeitlin's method rather than to the incompressible spherical flow
itself. All bounds are stated in terms of the matrix-multiplication exponent `ω` (using the
library's logarithmic-growth exponent notion from `Whole.ZeitlinHardness`).

## Summary of Machine-Checked Results

### Part 1 — The Cheap Chain (Lean)
1. **`su_bracket_side`** (and `sl_bracket_side`): wrapping the three-block staircase theorem
   `Unification.BracketClassification.specialUnitary_restricts_real_matmul` (and
   `sl_restricts_matmul`), the Lie bracket of `su(s)` restricts real `⌊s / 3⌋ × ⌊s / 3⌋` matrix
   multiplication for every `s : ℕ`.
2. **`side_of_derivedDim`**: whenever a real Lie algebra `(g, br)` contains a Lie ideal / direct
   summand isomorphic to `su(s)` (`HasSuSummand br s`) with derived-algebra dimension
   `a = s² - 1`, we have `√a ≤ s`, `⌊√a / 3⌋ ≤ ⌊s / 3⌋`, `br` restricts real matrix
   multiplication of side `⌊s / 3⌋` (and hence of side `⌊√a / 3⌋`), and by
   `Unification.InfiniteWhole.borderRank_mono_of_restriction` the border rank of `br`'s trilinear
   law is at least `borderRank (matMulLaw ⌊√a / 3⌋)` (and its separated bilinear rank is at least
   `Whole.separatedRank ℝ ⌊√a / 3⌋`).
3. **`closure_cost_exponent`** and **`closure_borderRank_exponent`**: for any family `(g_N, br_N)`
   with `HasSuSummand (br_N) (s_N)`, `s_N → ∞`, and zero centre (`dim g_N = s_N² - 1 = a_N`), the
   bracket's separated-rank and border-rank cost exponents in `D_N = dim g_N` are at least `ω / 2`
   up to `o(1)`.
   **`zeitlin_su_attains_bound`** (remark theorem comparing with Zeitlin): `su(N)` itself has
   `dim su(N) = N² - 1`, bracket cost sandwiched between `R(MM ⌊N / 3⌋)` and `4 R(MM N)` (and
   border rank sandwiched between `borderRank (MM ⌊N / 3⌋)` and `4 borderRank (MM N)`), hence cost
   exponent `ω` in `N` and `ω / 2` in `D = N² - 1` — attaining the lower bound. For the tied
   Euler–Zeitlin vector field `W ↦ [Δ⁻¹ W, W]`, see `Whole.odd_sphere_hardness`,
   `Whole.even_sphere_hardness`, and `Whole.zeitlin_exponent`.

### Part 2 — Delimiting Counterexamples (Lean)
4. **`padded`**: central padding `g = su(n) ⊕ ℝ^k` with abelian centre `ℝ^k` achieves any
   dimension `D ≥ n² - 1` while keeping both exact separated rank and border rank identically equal
   to those of `su(n)` (`≤ 4 R(MM n)`). Without the zero-centre hypothesis, no positive exponent
   bound in `D = dim g` can hold.
5. **`firstJetBank`**: on `M` nodes (`dim = 3M`), the per-node first-jet Heisenberg bracket
   `(a, b, c), (a', b', c') ↦ (0, 0, a b' - b a')` costs at most `2` scalar products (so the
   `M`-node bank costs `≤ 2M`), and the per-node cross-product bracket costs at most `6` scalar
   products (reusing `BracketClassification.so3BankBracket_rank_le` / `casimirs_do_not_force_cost`,
   so the `M`-node bank costs `≤ 6M`). Both banks are linear-cost `O(M)` Lie algebras whose third
   component recovers the exact Poisson bracket `{f, g}` at every node (single-bracket convergence
   remains in the accompanying text). Dropping Lie-algebra closure altogether also escapes the
   floor, as recorded by `BracketClassification.euler2D_no_excess` (`galerkin_escapes_closure_floor`).

## Part 3 — Rigidity on the Round Sphere (Text Lemma; Mathlib Lacks `SU(2)` Rep Theory)

The algebraic chain in Part 1 takes the simple ideal `su(s)` as input. On the round two-sphere `S²`,
a natural structure-preserving closure class forces that ideal uniquely (up to a centre):

**Class.** Let `C^∞(S²)₀` be the Poisson algebra of smooth real mean-zero functions on the round
sphere `S²` equipped with the area-form Poisson bracket `{·, ·}` and `L²` norm. Consider a sequence
of finite-dimensional real Lie algebras `g_N` with linear maps `p_N : C^∞(S²)₀ → g_N` such that:
- *(Surjectivity)* each `p_N` is surjective (no redundant ambient copies);
- *(Exact `SO(3)` equivariance)* `SO(3)` acts continuously on `g_N` by Lie algebra automorphisms
  with `p_N` equivariant;
- *(Positive ad-invariant inner product and `L²` convergence)* each `g_N` carries a positive-definite
  `ad`-invariant inner product with `‖p_N f‖ → ‖f‖_{L²}` for every `f ∈ C^∞(S²)₀`;
- *(Word consistency)* for every fixed Lie word `w` in `k` variables and fixed `f₁, ..., f_k`,
  `‖p_N (w(f₁, ..., f_k)) - w(p_N f₁, ..., p_N f_k)‖ → 0`.

**Rigidity Lemma (prose proof).** Since `g_N` carries a positive-definite `ad`-invariant inner
product, `g_N` is of compact type: it decomposes as `g_N = Z_N ⊕ ⨁_i s_{N,i}` into its centre
`Z_N` and compact simple ideals `s_{N,i}`.
- *(a) No rotation-trivial simple ideal.* As an `SO(3)`-representation, `C^∞(S²)₀` decomposes into
  spherical harmonics `⨁_{ℓ ≥ 1} V_ℓ` with each integer spin `ℓ ≥ 1` occurring with multiplicity
  one and spin `0` absent. Because `p_N` is an `SO(3)`-equivariant surjection, `g_N` contains no
  nonzero `SO(3)`-fixed (spin-`0`) vector. In particular, any simple ideal on which `SO(3)` acts
  trivially would lie in the spin-`0` subspace and hence be zero.
- *(b) At most one simple ideal.* The connected group `SO(3)` preserves each compact simple ideal
  `s_{N,i}` and acts on it by Lie automorphisms. Since every derivation of a semisimple Lie algebra
  is inner, the derivative of a nontrivial `SO(3)` action on `s_{N,i}` injects `so(3)` into
  `s_{N,i}` as a spin-`1` `SO(3)`-subrepresentation. By *(a)*, `SO(3)` acts nontrivially on every
  simple ideal, so each simple ideal contributes at least one copy of `V₁` to `g_N`. Since `g_N` is
  an equivariant quotient of `⨁_{ℓ ≥ 1} V_ℓ`, the multiplicity of `V₁` in `g_N` is at most `1`.
  Therefore `g_N` has at most one simple ideal `s_N`.
- *(c) Every fixed degree `ℓ ≥ 1` eventually survives in `s_N`, and `dim s_N → ∞`.* For any
  spherical harmonic `f ∈ V_ℓ` (`ℓ ≥ 1`), choose a degree-`1` rotation Hamiltonian `h ∈ V₁` with
  `{h, f} ≠ 0`. If `p_N(V_ℓ)` landed in the centre `Z_N` (or vanished) along a subsequence, then
  `[p_N h, p_N f] = 0`, contradicting `‖p_N {h, f} - [p_N h, p_N f]‖ → 0` and
  `‖p_N {h, f}‖ → ‖{h, f}‖_{L²} > 0`. Thus for every fixed `ℓ ≥ 1`, `V_ℓ` eventually embeds in the
  unique simple ideal `s_N` for all large `N`. In particular `dim s_N → ∞`, excluding all five
  exceptional compact simple types for large `N`.
- *(d) Classical type classification.* For large `N`, `s_N` is a classical compact simple Lie algebra
  (`su(V)`, `so(V)`, or `sp(V)`) whose `SO(3)` action lifts to an `SU(2)`-representation on its
  defining module `V`.
  - If `V` contained two nontrivial irreducible `SU(2)`-summands `V_{j₁}, V_{j₂}` (`j₁, j₂ > 0`),
    each would supply a spin-`1` summand inside `End(V)` preserving the relevant bilinear/Hermitian
    form, giving spin-`1` multiplicity `≥ 2` in `s_N`: excluded.
  - In orthogonal type `so(V_j)` with `j` an integer, the adjoint is `Λ² V_j = ⨁_{k odd} V_k`,
    which contains only odd spins and misses `V₂`: excluded once `V₂` survives.
  - In orthogonal type `so(V_j ⊕ V_0)` (one nontrivial summand plus one trivial singlet), the
    adjoint is `Λ² V_j ⊕ V_j`, which contains at most one positive even spin (namely `V_j` if `j`
    is even); once both `V₂` and `V₄` survive, this is excluded. Additional trivial summands
    contribute `Λ²(V_0^{⊕ r})`, producing spin `0`: excluded by *(a)*.
  - In symplectic type `sp(V_j)` with `j` a half-integer, the adjoint is `S² V_j = ⨁_{k odd} V_k`,
    which again has only odd spins and misses `V₂`: excluded.
  - In unitary type `su(V)`, if `V` were reducible then the diagonal traceless centralizer of the
    summands would be a nonzero spin-`0` subspace of `su(V)`: excluded by *(a)*. Hence `V = V_j` is
    irreducible of dimension `s = 2j + 1`, and the adjoint representation of `su(s)` decomposes as
    `V₁ ⊕ V₂ ⊕ ⋯ ⊕ V_{s - 1}`, each spin `1 ≤ ℓ ≤ s - 1` occurring with multiplicity one —
    precisely Hoppe's matrix harmonics up to degree `s - 1`.
- *Conclusion.* In this class, for all large `N`, `g_N ≅ su(s_N) ⊕ Z_N` with `su(s_N)` realized by
  Zeitlin's irreducible `SU(2)` representation. If the centre is zero (for instance, when the
  discrete angular momenta generate rotations by Lie brackets, which kills any central summand),
  then `g_N ≅ su(s_N)` with `D_N = s_N² - 1`, and Part 1 forces the bracket cost exponent in `D_N`
  to be at least `ω / 2`, which Zeitlin's method attains (`D = N² - 1`, cost `N^ω`).

### Scope Remarks (Text)
- *Torus (`𝕋²`).* Exact continuous translation equivariance together with surjectivity rules out
  compact nonabelian approximants altogether: a connected torus acting by automorphisms on a
  compact simple ideal acts through a maximal torus and therefore fixes a Cartan subalgebra
  pointwise, whereas mean-zero functions on `𝕋²` have no nonzero translation-fixed vectors.
  Zeitlin's torus model retains only the discrete `ℤ_N²` symmetry, so the torus rigidity problem
  under discrete symmetry remains open.
- *Single-bracket convergence.* Dropping higher Lie-word consistency admits linear-cost `O(M)`
  surjective closures (Part 2, `firstJetBank`).
- *Axisymmetric 3D (Modin–Preston).* In the Modin–Preston axisymmetric 3D Euler–Zeitlin model on
  `S³`, the zero-swirl slice `B = 0` is invariant and restricts exactly to spherical Euler–Zeitlin,
  so the `ω`-exponent floor transfers directly to that model.
- *General 3D.* Open: no structure-preserving finite-dimensional Lie-algebra closure of `SVect(M³)`
  is known.
-/

namespace Unification.ClosureRigidity

open Matrix Whole Finset Filter Topology
open scoped BigOperators Matrix ComplexConjugate

/-! ### Section 1: `su(s)`, Bilinear/Trilinear Laws, Dimension, and Rank Bridges -/

section Setup

/-- Trace-free skew-Hermitian `s × s` complex matrices
`su(s) = { X : Square s ℂ | Xᴴ = -X ∧ Matrix.trace X = 0 }` as a real vector space. -/
def SpecialUnitary (s : ℕ) : Submodule ℝ (Square s ℂ) where
  carrier := { X | Xᴴ = -X ∧ Matrix.trace X = 0 }
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' := by
    rintro X Y ⟨hX, htrX⟩ ⟨hY, htrY⟩
    refine ⟨?_, ?_⟩
    · change (X + Y)ᴴ = -(X + Y)
      rw [Matrix.conjTranspose_add, hX, hY, neg_add]
    · change Matrix.trace (X + Y) = 0
      rw [Matrix.trace_add, htrX, htrY, add_zero]
  smul_mem' := by
    rintro r X ⟨hX, htrX⟩
    refine ⟨?_, ?_⟩
    · change (r • X)ᴴ = -(r • X)
      ext i j
      have hji := congrFun (congrFun hX i) j
      simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at hji
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.neg_apply, Complex.real_smul]
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hji]
      ring
    · change Matrix.trace (r • X) = 0
      rw [Matrix.trace_smul, htrX, smul_zero]

/-- Commutator bracket `[X, Y] = X Y - Y X` on `SpecialUnitary s`. -/
def suBracket (s : ℕ) (X Y : SpecialUnitary s) : SpecialUnitary s :=
  ⟨X.1 * Y.1 - Y.1 * X.1, by
    refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        X.2.1, Y.2.1]
      simp
    · rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]⟩

/-- `ℝ`-bilinear form of the Lie bracket on `SpecialUnitary s`. -/
def suBracketBil (s : ℕ) : SpecialUnitary s →ₗ[ℝ] SpecialUnitary s →ₗ[ℝ] SpecialUnitary s where
  toFun X :=
    { toFun := fun Y => suBracket s X Y
      map_add' := fun Y₁ Y₂ => by
        apply Subtype.ext
        change X.1 * (Y₁.1 + Y₂.1) - (Y₁.1 + Y₂.1) * X.1 =
          (X.1 * Y₁.1 - Y₁.1 * X.1) + (X.1 * Y₂.1 - Y₂.1 * X.1)
        simp only [Matrix.mul_add, Matrix.add_mul]
        abel
      map_smul' := fun r Y => by
        apply Subtype.ext
        change X.1 * (r • Y.1) - (r • Y.1) * X.1 = r • (X.1 * Y.1 - Y.1 * X.1)
        have hsmul (M : Square s ℂ) : (r • M : Square s ℂ) = (r : ℂ) • M := by
          ext i j; simp [Complex.real_smul]
        rw [hsmul, hsmul, Matrix.mul_smul, Matrix.smul_mul, smul_sub] }
  map_add' X₁ X₂ := by
    apply LinearMap.ext; intro Y; apply Subtype.ext
    change (X₁.1 + X₂.1) * Y.1 - Y.1 * (X₁.1 + X₂.1) =
      (X₁.1 * Y.1 - Y.1 * X₁.1) + (X₂.1 * Y.1 - Y.1 * X₂.1)
    simp only [Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' r X := by
    apply LinearMap.ext; intro Y; apply Subtype.ext
    change (r • X.1) * Y.1 - Y.1 * (r • X.1) = r • (X.1 * Y.1 - Y.1 * X.1)
    have hsmul (M : Square s ℂ) : (r • M : Square s ℂ) = (r : ℂ) • M := by
      ext i j; simp [Complex.real_smul]
    rw [hsmul, hsmul, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

/-- Skew-symmetry of `suBracket`. -/
theorem suBracket_skew (s : ℕ) (X Y : SpecialUnitary s) :
    suBracket s X Y = -suBracket s Y X := by
  apply Subtype.ext
  change X.1 * Y.1 - Y.1 * X.1 = -(Y.1 * X.1 - X.1 * Y.1)
  abel

/-- Jacobi identity for `suBracket`. -/
theorem suBracket_jacobi (s : ℕ) (X Y Z : SpecialUnitary s) :
    suBracket s X (suBracket s Y Z) + suBracket s Y (suBracket s Z X) +
      suBracket s Z (suBracket s X Y) = 0 := by
  apply Subtype.ext
  change (X.1 * (Y.1 * Z.1 - Z.1 * Y.1) - (Y.1 * Z.1 - Z.1 * Y.1) * X.1) +
      (Y.1 * (Z.1 * X.1 - X.1 * Z.1) - (Z.1 * X.1 - X.1 * Z.1) * Y.1) +
      (Z.1 * (X.1 * Y.1 - Y.1 * X.1) - (X.1 * Y.1 - Y.1 * X.1) * Z.1) = 0
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

/-- Real vector-space equivalence `Square s ℂ ≃ₗ[ℝ] SkewHermMat s × SkewHermMat s` via
`M ↦ (½ (M - Mᴴ), (-i / 2) (M + Mᴴ))`. -/
private noncomputable def squareComplexEquivSkewHermProd (s : ℕ) :
    Square s ℂ ≃ₗ[ℝ] InfiniteWhole.SkewHermMat s × InfiniteWhole.SkewHermMat s where
  toFun M :=
    (⟨((2 : ℂ)⁻¹) • (M - Mᴴ), by
        change (((2 : ℂ)⁻¹) • (M - Mᴴ))ᴴ = -(((2 : ℂ)⁻¹) • (M - Mᴴ))
        ext i j
        simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply,
          Matrix.neg_apply, smul_eq_mul, star_mul', star_sub, star_star, star_inv₀, star_ofNat]
        ring⟩,
     ⟨(-Complex.I / 2 : ℂ) • (M + Mᴴ), by
        change ((-Complex.I / 2 : ℂ) • (M + Mᴴ))ᴴ = -((-Complex.I / 2 : ℂ) • (M + Mᴴ))
        ext i j
        simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
          Matrix.neg_apply, smul_eq_mul, star_mul', star_add, star_star]
        have hihalf : star (-Complex.I / 2 : ℂ) = Complex.I / 2 := by
          simp
        rw [hihalf]; ring⟩)
  invFun P := P.1.1 + Complex.I • P.2.1
  left_inv M := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring_nf
    simp only [Complex.I_sq]
    ring
  right_inv P := by
    rcases P with ⟨⟨A, hA⟩, ⟨B, hB⟩⟩
    apply Prod.ext <;> apply Subtype.ext <;> ext i j
    · have hAji := congrFun (congrFun hA i) j
      have hBji := congrFun (congrFun hB i) j
      simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at hAji hBji
      change ((2 : ℂ)⁻¹) * ((A i j + Complex.I * B i j) -
        star (A j i + Complex.I * B j i)) = A i j
      rw [star_add, star_mul', Complex.star_def, Complex.conj_I, ← Complex.star_def, hAji, hBji]
      ring
    · have hAji := congrFun (congrFun hA i) j
      have hBji := congrFun (congrFun hB i) j
      simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at hAji hBji
      change (-Complex.I / 2 : ℂ) * ((A i j + Complex.I * B i j) +
        star (A j i + Complex.I * B j i)) = B i j
      rw [star_add, star_mul', Complex.star_def, Complex.conj_I, ← Complex.star_def, hAji, hBji]
      ring_nf
      simp only [Complex.I_sq]
      ring
  map_add' M₁ M₂ := by
    apply Prod.ext <;> apply Subtype.ext <;> ext i j
    · change ((2 : ℂ)⁻¹) * ((M₁ i j + M₂ i j) - (M₁ + M₂)ᴴ i j) =
        ((2 : ℂ)⁻¹) * (M₁ i j - M₁ᴴ i j) + ((2 : ℂ)⁻¹) * (M₂ i j - M₂ᴴ i j)
      rw [Matrix.conjTranspose_add, Matrix.add_apply]
      ring
    · change (-Complex.I / 2 : ℂ) * ((M₁ i j + M₂ i j) + (M₁ + M₂)ᴴ i j) =
        (-Complex.I / 2 : ℂ) * (M₁ i j + M₁ᴴ i j) + (-Complex.I / 2 : ℂ) * (M₂ i j + M₂ᴴ i j)
      rw [Matrix.conjTranspose_add, Matrix.add_apply]
      ring
  map_smul' r M := by
    apply Prod.ext <;> apply Subtype.ext <;> ext i j
    · change ((2 : ℂ)⁻¹) * ((r : ℂ) * M i j - star ((r : ℂ) * M j i)) =
        (r : ℂ) * (((2 : ℂ)⁻¹) * (M i j - star (M j i)))
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
      ring
    · change (-Complex.I / 2 : ℂ) * ((r : ℂ) * M i j + star ((r : ℂ) * M j i)) =
        (r : ℂ) * ((-Complex.I / 2 : ℂ) * (M i j + star (M j i)))
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
      ring

/-- Real dimension of `u(s) = SkewHermMat s` is `s²`. -/
theorem finrank_skewHermMat (s : ℕ) :
    Module.finrank ℝ (InfiniteWhole.SkewHermMat s) = s ^ 2 := by
  have heq := (squareComplexEquivSkewHermProd s).finrank_eq
  rw [Module.finrank_prod, Module.finrank_matrix, Complex.finrank_real_complex,
    Fintype.card_fin] at heq
  have hsq : s * s * 2 = 2 * s ^ 2 := by ring
  omega

/-- Real dimension of `su(s) = SpecialUnitary s` is `s² - 1` (in `ℕ`, valid for all `s`, including
`s = 0` where `0² - 1 = 0`). -/
theorem finrank_specialUnitary (s : ℕ) :
    Module.finrank ℝ (SpecialUnitary s) = s ^ 2 - 1 := by
  by_cases hs : s = 0
  · subst hs
    have : Subsingleton (SpecialUnitary 0) :=
      ⟨fun X Y => Subtype.ext (by ext i j; exact Fin.elim0 i)⟩
    simp [Module.finrank_zero_of_subsingleton]
  · have hpos : 0 < s := Nat.pos_of_ne_zero hs
    let imTrace : InfiniteWhole.SkewHermMat s →ₗ[ℝ] ℝ :=
      { toFun := fun X => (Matrix.trace X.1).im
        map_add' := fun X Y => by
          change (Matrix.trace (X.1 + Y.1)).im = (Matrix.trace X.1).im + (Matrix.trace Y.1).im
          rw [Matrix.trace_add, Complex.add_im]
        map_smul' := fun r X => by
          change (Matrix.trace (r • X.1)).im = r * (Matrix.trace X.1).im
          have hsmul : (r • X.1 : Square s ℂ) = (r : ℂ) • X.1 := by
            ext i j; simp [Complex.real_smul]
          rw [hsmul, Matrix.trace_smul, smul_eq_mul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im]
          ring }
    have hre_zero (X : InfiniteWhole.SkewHermMat s) : (Matrix.trace X.1).re = 0 := by
      unfold Matrix.trace Matrix.diag
      rw [Complex.re_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hdiag := congrFun (congrFun X.2 i) i
      simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def] at hdiag
      have hre := congrArg Complex.re hdiag
      simp only [Complex.conj_re, Complex.neg_re] at hre
      linarith
    have hkerEquiv : SpecialUnitary s ≃ₗ[ℝ] LinearMap.ker imTrace :=
      { toFun := fun X => ⟨⟨X.1, X.2.1⟩, by
          change (Matrix.trace X.1).im = 0
          rw [X.2.2, Complex.zero_im]⟩
        invFun := fun Y => ⟨Y.1.1, Y.1.2, by
          apply Complex.ext
          · exact hre_zero Y.1
          · exact Y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hsurj : Function.Surjective imTrace := by
      intro c
      let i₀ : Fin s := ⟨0, hpos⟩
      let M : Square s ℂ := Matrix.single i₀ i₀ ((c : ℂ) * Complex.I)
      have hskew : Mᴴ = -M := by
        ext i j
        by_cases h : i = i₀ ∧ j = i₀
        · rcases h with ⟨rfl, rfl⟩
          simp [M, Matrix.conjTranspose_apply, Matrix.single]
        · have h1 : ¬ (i₀ = j ∧ i₀ = i) := fun ⟨hj, hi⟩ => h ⟨hi.symm, hj.symm⟩
          have h2 : ¬ (i₀ = i ∧ i₀ = j) := fun ⟨hi, hj⟩ => h ⟨hi.symm, hj.symm⟩
          simp [M, Matrix.conjTranspose_apply, Matrix.single, h1, h2]
      refine ⟨⟨M, hskew⟩, ?_⟩
      change (Matrix.trace M).im = c
      have htr : Matrix.trace M = (c : ℂ) * Complex.I := by
        unfold Matrix.trace Matrix.diag
        rw [Finset.sum_eq_single i₀]
        · simp [M, Matrix.single]
        · intro i _ hi
          simp [M, Matrix.single, hi.symm]
        · simp
      rw [htr]
      simp
    have hrk := LinearMap.finrank_range_add_finrank_ker imTrace
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      finrank_skewHermMat, ← hkerEquiv.finrank_eq] at hrk
    omega

/-- Dual trilinear law of a real bilinear map `B : U →ₗ[ℝ] V →ₗ[ℝ] W`:
`bilinearTrilinearLaw B u v φ = φ (B u v)` for `φ : W →ₗ[ℝ] ℝ`. -/
def bilinearTrilinearLaw {U V W : Type*}
    [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (B : U →ₗ[ℝ] V →ₗ[ℝ] W) :
    InfiniteWhole.TrilinearLaw U V (W →ₗ[ℝ] ℝ) where
  toFun u :=
    { toFun := fun v =>
        { toFun := fun φ => φ (B u v)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_add' := fun v₁ v₂ => by ext φ; simp [map_add]
      map_smul' := fun r v => by ext φ; simp [map_smul] }
  map_add' u₁ u₂ := by ext v φ; simp [map_add]
  map_smul' r u := by ext v φ; simp [map_smul]

@[simp]
lemma bilinearTrilinearLaw_apply {U V W : Type*}
    [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (B : U →ₗ[ℝ] V →ₗ[ℝ] W) (u : U) (v : V) (φ : W →ₗ[ℝ] ℝ) :
    bilinearTrilinearLaw B u v φ = φ (B u v) := rfl

/-- Exact separated bilinear rank of a real bilinear map `B : U →ₗ[ℝ] V →ₗ[ℝ] W`, mirroring
`Whole.separatedRank`. -/
noncomputable def bracketRank {U V W : Type*}
    [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (B : U →ₗ[ℝ] V →ₗ[ℝ] W) : ℕ :=
  sInf {d | ∃ (ι : Type) (_ : Fintype ι),
    Fintype.card ι = d ∧ Whole.Separated ℝ (fun u v => B u v) ι}

/-- Natural-number border rank of `n × n` real matrix multiplication `InfiniteWhole.matMulLaw n`. -/
noncomputable def matMulBorderRank (n : ℕ) : ℕ :=
  (InfiniteWhole.borderRank (InfiniteWhole.matMulLaw n)).toNat

/-- Every separated bilinear decomposition of `B` yields an exact separated-product rank bound on
`bilinearTrilinearLaw B`. -/
theorem hasRankLe_bilinearTrilinearLaw_of_separated {U V W : Type*}
    [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    {B : U →ₗ[ℝ] V →ₗ[ℝ] W} {ι : Type*} [Fintype ι]
    (hsep : Whole.Separated ℝ (fun u v => B u v) ι) :
    InfiniteWhole.HasRankLe (Fintype.card ι) (bilinearTrilinearLaw B) := by
  classical
  obtain ⟨u, v, w, law⟩ := hsep
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨fun s => u (e.symm s), fun s => v (e.symm s),
    fun s =>
      { toFun := fun φ => φ (w (e.symm s))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl },
    fun a b φ => ?_⟩
  simp only [bilinearTrilinearLaw_apply, law a b, map_sum, map_smul, smul_eq_mul,
    LinearMap.coe_mk, AddHom.coe_mk]
  exact (e.symm.sum_comp (fun i => u i a * v i b * φ (w i))).symm

/-- Every separated bilinear decomposition of `B` bounds the `ENat` border rank of
`bilinearTrilinearLaw B` by `Fintype.card ι`. -/
theorem borderRank_bilinearTrilinearLaw_le_of_separated {U V W : Type*}
    [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    {B : U →ₗ[ℝ] V →ₗ[ℝ] W} {ι : Type*} [Fintype ι]
    (hsep : Whole.Separated ℝ (fun u v => B u v) ι) :
    InfiniteWhole.borderRank (bilinearTrilinearLaw B) ≤ (Fintype.card ι : ℕ∞) :=
  InfiniteWhole.borderRank_le_of_hasBorderRankLe
    (InfiniteWhole.HasBorderRankLe.of_rankLe (hasRankLe_bilinearTrilinearLaw_of_separated hsep))

/-- Every bilinear restriction of `m × m` real matrix multiplication into `B` induces a trilinear
restriction of `InfiniteWhole.matMulLaw m` into `bilinearTrilinearLaw B`, and bounds every
separated decomposition of `B` below by `Whole.separatedRank ℝ m`. -/
theorem isRestriction_matMulLaw_of_bilinear {U V W : Type*}
    [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    {B : U →ₗ[ℝ] V →ₗ[ℝ] W} {m : ℕ}
    (L : Square m ℝ →ₗ[ℝ] U) (R : Square m ℝ →ₗ[ℝ] V) (D : W →ₗ[ℝ] Square m ℝ)
    (hmul : ∀ X Y, D (B (L X) (R Y)) = X * Y) :
    InfiniteWhole.IsRestriction (InfiniteWhole.matMulLaw m) (bilinearTrilinearLaw B) ∧
    (∀ (ι : Type) [Fintype ι], Whole.Separated ℝ (fun u v => B u v) ι →
      Whole.separatedRank ℝ m ≤ Fintype.card ι) := by
  constructor
  · let h : Square m ℝ →ₗ[ℝ] (W →ₗ[ℝ] ℝ) :=
      { toFun := fun C =>
          { toFun := fun w => Matrix.trace (D w * C)
            map_add' := fun w₁ w₂ => by simp [map_add, Matrix.add_mul, Matrix.trace_add]
            map_smul' := fun r w => by simp [map_smul, Matrix.trace_smul] }
        map_add' := fun C₁ C₂ => by ext w; simp [Matrix.mul_add, Matrix.trace_add]
        map_smul' := fun r C => by ext w; simp [Matrix.trace_smul] }
    refine ⟨L, R, h, fun X Y C => ?_⟩
    change Matrix.trace (X * Y * C) = Matrix.trace (D (B (L X) (R Y)) * C)
    rw [hmul]
  · intro ι _ hsep
    obtain ⟨u, v, w, law⟩ := hsep
    refine Nat.sInf_le ⟨ι, inferInstance, rfl,
      fun i => (u i).comp L, fun i => (v i).comp R, fun i => D (w i), fun X Y => ?_⟩
    change X * Y = _
    have hlaw : B (L X) (R Y) = ∑ i, (u i (L X) * v i (R Y)) • w i := law (L X) (R Y)
    rw [← hmul X Y, hlaw, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [map_smul]

/-- Monotonicity of `matMulLaw` under `m₁ ≤ m₂` by top-left block embedding. -/
theorem matMulLaw_isRestriction_of_le {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    InfiniteWhole.IsRestriction (InfiniteWhole.matMulLaw m₁) (InfiniteWhole.matMulLaw m₂) := by
  let emb : Square m₁ ℝ →ₗ[ℝ] Square m₂ ℝ :=
    { toFun := fun A => Matrix.of fun i j =>
        if hi : i.val < m₁ then
          if hj : j.val < m₁ then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
        else 0
      map_add' := fun A B => by
        ext i j; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
      map_smul' := fun r A => by
        ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp }
  have hemb_mul (A B : Square m₁ ℝ) : emb (A * B) = emb A * emb B := by
    ext i j
    simp only [emb, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.mul_apply]
    by_cases hi : i.val < m₁
    · by_cases hj : j.val < m₁
      · simp only [hi, hj, ↓reduceDIte]
        have hsum : (∑ k : Fin m₂,
            (if hk : k.val < m₁ then A ⟨i.val, hi⟩ ⟨k.val, hk⟩ else 0) *
            (if hk : k.val < m₁ then B ⟨k.val, hk⟩ ⟨j.val, hj⟩ else 0)) =
            ∑ k : Fin m₂, if hk : k.val < m₁ then
              A ⟨i.val, hi⟩ ⟨k.val, hk⟩ * B ⟨k.val, hk⟩ ⟨j.val, hj⟩ else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> simp
        rw [hsum]
        symm
        let f : Fin m₁ → ℝ := fun k => A ⟨i.val, hi⟩ k * B k ⟨j.val, hj⟩
        have himg : (∑ k : Fin m₁, f k) =
            ∑ k ∈ Finset.univ.image (Fin.castLE h),
              (if hk : k.val < m₁ then f ⟨k.val, hk⟩ else 0) := by
          rw [Finset.sum_image (fun x _ y _ hxy => Fin.castLE_injective h hxy)]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [k.isLt]
        rw [himg]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
        have hnot : ¬ k.val < m₁ := fun hlt =>
          hk (Finset.mem_image.mpr ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [hnot]
      · simp only [hi, hj, ↓reduceDIte]
        symm
        exact Finset.sum_eq_zero fun k _ => by split_ifs <;> simp
    · simp only [hi, ↓reduceDIte]
      symm
      exact Finset.sum_eq_zero fun k _ => by simp
  have hemb_trace (A : Square m₁ ℝ) : Matrix.trace (emb A) = Matrix.trace A := by
    unfold Matrix.trace Matrix.diag
    simp only [emb, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    symm
    have himg : (∑ k : Fin m₁, A k k) =
        ∑ k ∈ Finset.univ.image (Fin.castLE h),
          (if hk : k.val < m₁ then if hk' : k.val < m₁ then A ⟨k.val, hk⟩ ⟨k.val, hk'⟩ else 0
            else 0) := by
      rw [Finset.sum_image (fun x _ y _ hxy => Fin.castLE_injective h hxy)]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [k.isLt]
    rw [himg]
    exact Finset.sum_subset (Finset.subset_univ _) fun k _ hk => by
      have hnot : ¬ k.val < m₁ := fun hlt =>
        hk (Finset.mem_image.mpr ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [hnot]
  refine ⟨emb, emb, emb, fun A B C => ?_⟩
  change Matrix.trace (A * B * C) = Matrix.trace (emb A * emb B * emb C)
  rw [← hemb_mul, ← hemb_mul, hemb_trace]

/-- Monotonicity of `Whole.separatedRank` in matrix side `m₁ ≤ m₂`. -/
theorem separatedRank_mono {K : Type*} [CommRing K] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    Whole.separatedRank K m₁ ≤ Whole.separatedRank K m₂ := by
  obtain ⟨ι, hι, hcard, u, v, w, law⟩ :=
    Nat.sInf_mem ⟨_, Whole.separatedRank_nonempty K m₂⟩
  let _ : Fintype ι := hι
  change Fintype.card ι = Whole.separatedRank K m₂ at hcard
  let emb : Square m₁ K →ₗ[K] Square m₂ K :=
    { toFun := fun A => Matrix.of fun i j =>
        if hi : i.val < m₁ then
          if hj : j.val < m₁ then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
        else 0
      map_add' := fun A B => by
        ext i j; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
      map_smul' := fun r A => by
        ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp }
  let proj : Square m₂ K →ₗ[K] Square m₁ K :=
    { toFun := fun M => Matrix.of fun i j => M (Fin.castLE h i) (Fin.castLE h j)
      map_add' := fun _ _ => by ext i j; rfl
      map_smul' := fun _ _ => by ext i j; rfl }
  have hmul (A B : Square m₁ K) : proj (emb A * emb B) = A * B := by
    ext i j
    simp only [proj, emb, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.mul_apply,
      Fin.val_castLE, i.isLt, j.isLt, ↓reduceDIte]
    have hsum : (∑ k : Fin m₂,
        (if hk : k.val < m₁ then A i ⟨k.val, hk⟩ else 0) *
        (if hk : k.val < m₁ then B ⟨k.val, hk⟩ j else 0)) =
        ∑ k : Fin m₂, if hk : k.val < m₁ then A i ⟨k.val, hk⟩ * B ⟨k.val, hk⟩ j else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp
    rw [hsum]
    symm
    have himg : (∑ k : Fin m₁, A i k * B k j) =
        ∑ k ∈ Finset.univ.image (Fin.castLE h),
          (if hk : k.val < m₁ then A i ⟨k.val, hk⟩ * B ⟨k.val, hk⟩ j else 0) := by
      rw [Finset.sum_image (fun x _ y _ hxy => Fin.castLE_injective h hxy)]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [k.isLt]
    rw [himg]
    exact Finset.sum_subset (Finset.subset_univ _) fun k _ hk => by
      have hnot : ¬ k.val < m₁ := fun hlt =>
        hk (Finset.mem_image.mpr ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [hnot]
  rw [← hcard]
  refine Nat.sInf_le ⟨ι, inferInstance, rfl,
    fun i => (u i).comp emb, fun i => (v i).comp emb, fun i => proj (w i), fun A B => ?_⟩
  change A * B = _
  have hlaw : emb A * emb B = ∑ i, (u i (emb A) * v i (emb B)) • w i := law (emb A) (emb B)
  rw [← hmul A B, hlaw, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [map_smul]

/-- `matMulLaw n` has finite border rank (at most `Whole.separatedRank ℝ n`, hence `< ⊤`). -/
theorem matMulLaw_borderRank_le_separatedRank (n : ℕ) :
    InfiniteWhole.borderRank (InfiniteWhole.matMulLaw n) ≤ (Whole.separatedRank ℝ n : ℕ∞) := by
  obtain ⟨ι, hι, hcard, hsep⟩ := Nat.sInf_mem ⟨_, Whole.separatedRank_nonempty ℝ n⟩
  let _ : Fintype ι := hι
  change Fintype.card ι = Whole.separatedRank ℝ n at hcard
  let B : Square n ℝ →ₗ[ℝ] Square n ℝ →ₗ[ℝ] Square n ℝ := LinearMap.mul ℝ (Square n ℝ)
  have hres : InfiniteWhole.IsRestriction (InfiniteWhole.matMulLaw n) (bilinearTrilinearLaw B) :=
    (isRestriction_matMulLaw_of_bilinear LinearMap.id LinearMap.id LinearMap.id
      (fun _ _ => rfl)).1
  have hle := (InfiniteWhole.borderRank_mono_of_restriction hres).trans
    (borderRank_bilinearTrilinearLaw_le_of_separated (B := B) hsep)
  simpa [hcard] using hle

theorem matMulLaw_borderRank_lt_top (n : ℕ) :
    InfiniteWhole.borderRank (InfiniteWhole.matMulLaw n) < ⊤ :=
  lt_of_le_of_lt (matMulLaw_borderRank_le_separatedRank n) (ENat.natCast_lt_top _)

theorem matMulBorderRank_cast (n : ℕ) :
    (matMulBorderRank n : ℕ∞) = InfiniteWhole.borderRank (InfiniteWhole.matMulLaw n) :=
  ENat.natCast_toNat (ne_top_of_lt (matMulLaw_borderRank_lt_top n))

theorem matMulBorderRank_ge_sq_succ {n : ℕ} (hn : 2 ≤ n) :
    n ^ 2 + 1 ≤ matMulBorderRank n := by
  have h := (InfiniteWhole.matMulLaw_borderRank_ge hn).2
  rw [← matMulBorderRank_cast] at h
  exact Nat.cast_le.mp h

theorem matMulBorderRank_le_separatedRank (n : ℕ) :
    matMulBorderRank n ≤ Whole.separatedRank ℝ n := by
  have h := matMulLaw_borderRank_le_separatedRank n
  rw [← matMulBorderRank_cast] at h
  exact Nat.cast_le.mp h

/-- Real-part projection `Square s ℂ →ₗ[ℝ] Square s ℝ`. -/
private def matRe (s : ℕ) : Square s ℂ →ₗ[ℝ] Square s ℝ where
  toFun M := M.map Complex.re
  map_add' _ _ := by ext i j; simp
  map_smul' _ _ := by ext i j; simp [Complex.real_smul]

/-- Imaginary-part projection `Square s ℂ →ₗ[ℝ] Square s ℝ`. -/
private def matIm (s : ℕ) : Square s ℂ →ₗ[ℝ] Square s ℝ where
  toFun M := M.map Complex.im
  map_add' _ _ := by ext i j; simp
  map_smul' _ _ := by ext i j; simp [Complex.real_smul]

/-- Embedding of real matrices into complex matrices. -/
private def matOfReal (s : ℕ) : Square s ℝ →ₗ[ℝ] Square s ℂ where
  toFun M := M.map Complex.ofRealHom
  map_add' _ _ := by ext i j; simp
  map_smul' _ _ := by ext i j; simp [Complex.real_smul]

/-- Embedding `i • M` of real matrices into purely imaginary complex matrices. -/
private def matOfImag (s : ℕ) : Square s ℝ →ₗ[ℝ] Square s ℂ where
  toFun M := Complex.I • M.map Complex.ofRealHom
  map_add' _ _ := by ext i j; simp [mul_add]
  map_smul' r M := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.real_smul,
      smul_eq_mul, RingHom.id_apply, Complex.ofReal_mul]
    ring

/-- Complex matrix product split into four real matrix products. -/
private lemma complex_mul_split {s : ℕ} (X Y : Square s ℂ) :
    X * Y =
      matOfReal s (matRe s X * matRe s Y) - matOfReal s (matIm s X * matIm s Y) +
        matOfImag s (matRe s X * matIm s Y) + matOfImag s (matIm s X * matRe s Y) := by
  ext i j
  apply Complex.ext
  · simp only [matOfReal, matOfImag, matRe, matIm, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.mul_apply, Complex.ofRealHom_eq_coe, Complex.add_re, Complex.sub_re,
      Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, smul_eq_mul, zero_mul]
    rw [Finset.sum_sub_distrib]
    ring
  · simp only [matOfReal, matOfImag, matRe, matIm, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.mul_apply, Complex.ofRealHom_eq_coe, Complex.add_im, Complex.sub_im,
      Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, smul_eq_mul, zero_mul, one_mul, zero_add]
    rw [Finset.sum_add_distrib]
    ring

/-- For `s ≥ 1`, `suProj s` is an `ℝ`-linear retraction `Square s ℂ →ₗ[ℝ] SpecialUnitary s`. -/
private noncomputable def suProj (s : ℕ) : Square s ℂ →ₗ[ℝ] SpecialUnitary s :=
  if hs : s = 0 then 0
  else
    { toFun := fun M =>
        let S : Square s ℂ := ((2 : ℂ)⁻¹) • (M - Mᴴ)
        let c : ℂ := Matrix.trace S / (s : ℂ)
        ⟨S - c • (1 : Square s ℂ), by
          have hS : Sᴴ = -S := by
            ext i j
            simp only [S, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply,
              Matrix.neg_apply, smul_eq_mul, star_mul', star_sub, star_star, star_inv₀, star_ofNat]
            ring
          have htrS_star : star (Matrix.trace S) = -Matrix.trace S := by
            unfold Matrix.trace Matrix.diag
            rw [star_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            have h := congrFun (congrFun hS i) i
            simpa [Matrix.conjTranspose_apply] using h
          have hc_star : star c = -c := by
            change star (Matrix.trace S / (s : ℂ)) = -(Matrix.trace S / (s : ℂ))
            rw [star_div₀, htrS_star, star_natCast, neg_div]
          refine ⟨?_, ?_⟩
          · rw [Matrix.conjTranspose_sub, hS, Matrix.conjTranspose_smul,
              Matrix.conjTranspose_one, hc_star, neg_smul, sub_neg_eq_add, neg_sub, sub_eq_add_neg,
              add_comm]
          · rw [Matrix.trace_sub, Matrix.trace_smul c (1 : Square s ℂ), Matrix.trace_one,
              Fintype.card_fin, smul_eq_mul]
            have hsC : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hs
            dsimp [c]
            rw [div_mul_cancel₀ _ hsC, sub_self]⟩
      map_add' := fun M₁ M₂ => by
        apply Subtype.ext
        change (((2 : ℂ)⁻¹) • ((M₁ + M₂) - (M₁ + M₂)ᴴ) -
          (Matrix.trace (((2 : ℂ)⁻¹) • ((M₁ + M₂) - (M₁ + M₂)ᴴ)) / (s : ℂ)) • (1 : Square s ℂ)) =
          (((2 : ℂ)⁻¹) • (M₁ - M₁ᴴ) -
            (Matrix.trace (((2 : ℂ)⁻¹) • (M₁ - M₁ᴴ)) / (s : ℂ)) • (1 : Square s ℂ)) +
          (((2 : ℂ)⁻¹) • (M₂ - M₂ᴴ) -
            (Matrix.trace (((2 : ℂ)⁻¹) • (M₂ - M₂ᴴ)) / (s : ℂ)) • (1 : Square s ℂ))
        have hSadd : ((2 : ℂ)⁻¹) • ((M₁ + M₂) - (M₁ + M₂)ᴴ) =
            ((2 : ℂ)⁻¹) • (M₁ - M₁ᴴ) + ((2 : ℂ)⁻¹) • (M₂ - M₂ᴴ) := by
          rw [Matrix.conjTranspose_add, ← smul_add]; congr 1; abel
        rw [hSadd, Matrix.trace_add, add_div, add_smul]
        abel
      map_smul' := fun r M => by
        apply Subtype.ext
        have hsmul (A : Square s ℂ) : (r • A : Square s ℂ) = (r : ℂ) • A := by
          ext i j; simp [Complex.real_smul]
        have hSsmul : ((2 : ℂ)⁻¹) • ((r • M) - (r • M)ᴴ) =
            (r : ℂ) • (((2 : ℂ)⁻¹) • (M - Mᴴ)) := by
          ext i j
          change ((2 : ℂ)⁻¹) * ((r : ℂ) * M i j - star ((r : ℂ) * M j i)) =
            (r : ℂ) * (((2 : ℂ)⁻¹) * (M i j - star (M j i)))
          rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
          ring
        change ((2 : ℂ)⁻¹) • ((r • M) - (r • M)ᴴ) -
            (Matrix.trace (((2 : ℂ)⁻¹) • ((r • M) - (r • M)ᴴ)) / (s : ℂ)) • (1 : Square s ℂ) =
          r • (((2 : ℂ)⁻¹) • (M - Mᴴ) -
            (Matrix.trace (((2 : ℂ)⁻¹) • (M - Mᴴ)) / (s : ℂ)) • (1 : Square s ℂ))
        rw [hSsmul, Matrix.trace_smul, smul_eq_mul, mul_div_assoc, hsmul, mul_smul, ← smul_sub] }

private lemma suProj_apply_mem {s : ℕ} (X : SpecialUnitary s) :
    suProj s X.1 = X := by
  unfold suProj
  split_ifs with hs
  · subst hs; apply Subtype.ext; ext i j; exact Fin.elim0 i
  · apply Subtype.ext
    have h1 : ((2 : ℂ)⁻¹) • (X.1 - X.1ᴴ) = X.1 := by
      rw [X.2.1, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
      norm_num
    change ((2 : ℂ)⁻¹) • (X.1 - X.1ᴴ) -
      (Matrix.trace (((2 : ℂ)⁻¹) • (X.1 - X.1ᴴ)) / (s : ℂ)) • (1 : Square s ℂ) = X.1
    rw [h1, X.2.2, zero_div, zero_smul, sub_zero]

/-- Skew-Hermitianization linear map `M ↦ M - Mᴴ` on `Square s ℂ`, composed with `suProj s`. -/
private noncomputable def suCommOut (s : ℕ) : Square s ℂ →ₗ[ℝ] SpecialUnitary s :=
  (suProj s).comp
    ({ toFun := fun M => M - Mᴴ
       map_add' := fun M₁ M₂ => by rw [Matrix.conjTranspose_add]; abel
       map_smul' := fun r M => by
         ext i j
         change (r : ℂ) * M i j - star ((r : ℂ) * M j i) = (r : ℂ) * (M i j - star (M j i))
         rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
         ring } : Square s ℂ →ₗ[ℝ] Square s ℂ)

private lemma suBracket_eq_suCommOut_mul {s : ℕ} (X Y : SpecialUnitary s) :
    suBracket s X Y = suCommOut s (X.1 * Y.1) := by
  have hYX : (X.1 * Y.1)ᴴ = Y.1 * X.1 := by
    rw [Matrix.conjTranspose_mul, X.2.1, Y.2.1, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  unfold suCommOut
  simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hYX]
  exact (suProj_apply_mem (suBracket s X Y)).symm

/-- Upper bound for `su(s)` bracket separated rank: `[X, Y] = X Y - (X Y)ᴴ` uses at most
`4 * Whole.separatedRank ℝ s` real separated products (four real `s × s` matrix products). -/
theorem su_bracket_separated_upper (s : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι),
      Fintype.card ι = 4 * Whole.separatedRank ℝ s ∧
      Whole.Separated ℝ (fun X Y => suBracket s X Y) ι := by
  obtain ⟨κ, hκ, hcard, u, v, w, law⟩ :=
    Nat.sInf_mem ⟨_, Whole.separatedRank_nonempty ℝ s⟩
  let _ : Fintype κ := hκ
  change Fintype.card κ = Whole.separatedRank ℝ s at hcard
  let reSub : SpecialUnitary s →ₗ[ℝ] Square s ℝ := (matRe s).comp (SpecialUnitary s).subtype
  let imSub : SpecialUnitary s →ₗ[ℝ] Square s ℝ := (matIm s).comp (SpecialUnitary s).subtype
  let outRe : Square s ℝ →ₗ[ℝ] SpecialUnitary s := (suCommOut s).comp (matOfReal s)
  let outIm : Square s ℝ →ₗ[ℝ] SpecialUnitary s := (suCommOut s).comp (matOfImag s)
  refine ⟨Fin 4 × κ, inferInstance, by simp [Fintype.card_prod, hcard],
    fun p => match p.1 with
      | ⟨0, _⟩ => (u p.2).comp reSub
      | ⟨1, _⟩ => (u p.2).comp imSub
      | ⟨2, _⟩ => (u p.2).comp reSub
      | ⟨3, _⟩ => (u p.2).comp imSub,
    fun p => match p.1 with
      | ⟨0, _⟩ => (v p.2).comp reSub
      | ⟨1, _⟩ => (v p.2).comp imSub
      | ⟨2, _⟩ => (v p.2).comp imSub
      | ⟨3, _⟩ => (v p.2).comp reSub,
    fun p => match p.1 with
      | ⟨0, _⟩ => outRe (w p.2)
      | ⟨1, _⟩ => -outRe (w p.2)
      | ⟨2, _⟩ => outIm (w p.2)
      | ⟨3, _⟩ => outIm (w p.2),
    fun X Y => ?_⟩
  dsimp only
  rw [suBracket_eq_suCommOut_mul, complex_mul_split X.1 Y.1]
  simp only [map_add, map_sub]
  have hmul (A B : Square s ℝ) (out : Square s ℝ →ₗ[ℝ] SpecialUnitary s) :
      out (A * B) = ∑ i : κ, (u i A * v i B) • out (w i) := by
    have hlaw : A * B = ∑ i : κ, (u i A * v i B) • w i := law A B
    rw [hlaw, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
  rw [Fintype.sum_prod_type, Fin.sum_univ_four]
  have h0 := hmul (matRe s X.1) (matRe s Y.1) outRe
  have h1 := hmul (matIm s X.1) (matIm s Y.1) outRe
  have h2 := hmul (matRe s X.1) (matIm s Y.1) outIm
  have h3 := hmul (matIm s X.1) (matRe s Y.1) outIm
  change outRe (matRe s X.1 * matRe s Y.1) - outRe (matIm s X.1 * matIm s Y.1) +
      outIm (matRe s X.1 * matIm s Y.1) + outIm (matIm s X.1 * matRe s Y.1) = _
  rw [h0, h1, h2, h3]
  simp only [LinearMap.comp_apply, reSub, imSub, Submodule.coe_subtype, smul_neg,
    Finset.sum_neg_distrib, sub_eq_add_neg]

/-- Upper bound `bracketRank (suBracketBil s) ≤ 4 * Whole.separatedRank ℝ s`. -/
theorem su_bracket_rank_le (s : ℕ) :
    bracketRank (suBracketBil s) ≤ 4 * Whole.separatedRank ℝ s := by
  obtain ⟨ι, hι, hcard, hsep⟩ := su_bracket_separated_upper s
  exact Nat.sInf_le ⟨ι, hι, hcard, hsep⟩

/-- Riesz trace dual: every `ℝ`-linear functional `ψ : Square s ℝ →ₗ[ℝ] ℝ` is represented by
`M ↦ Matrix.trace (M * traceDual s ψ)`. -/
private def traceDual (s : ℕ) : (Square s ℝ →ₗ[ℝ] ℝ) →ₗ[ℝ] Square s ℝ where
  toFun ψ := Matrix.of fun i j => ψ (Matrix.single j i 1)
  map_add' _ _ := by ext i j; rfl
  map_smul' _ _ := by ext i j; rfl

private lemma trace_mul_traceDual {s : ℕ} (ψ : Square s ℝ →ₗ[ℝ] ℝ) (M : Square s ℝ) :
    Matrix.trace (M * traceDual s ψ) = ψ M := by
  have hM : M = ∑ i : Fin s, ∑ j : Fin s, M i j • Matrix.single i j (1 : ℝ) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ => by simp [hi]
    · simp
  conv_rhs => rw [hM]
  simp only [map_sum, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    traceDual, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]

/-- Addition of two trilinear laws preserves exact rank by summing the two ranks. -/
private theorem hasRankLe_add {U V W : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {r₁ r₂ : ℕ} {L₁ L₂ : InfiniteWhole.TrilinearLaw U V W}
    (h₁ : InfiniteWhole.HasRankLe r₁ L₁) (h₂ : InfiniteWhole.HasRankLe r₂ L₂) :
    InfiniteWhole.HasRankLe (r₁ + r₂) (L₁ + L₂) := by
  rcases h₁ with ⟨α₁, β₁, γ₁, hEq₁⟩
  rcases h₂ with ⟨α₂, β₂, γ₂, hEq₂⟩
  let e : Fin r₁ ⊕ Fin r₂ ≃ Fin (r₁ + r₂) := finSumFinEquiv
  refine ⟨fun s => Sum.elim α₁ α₂ (e.symm s),
    fun s => Sum.elim β₁ β₂ (e.symm s),
    fun s => Sum.elim γ₁ γ₂ (e.symm s), fun u v w => ?_⟩
  change L₁ u v w + L₂ u v w = _
  rw [hEq₁ u v w, hEq₂ u v w, ← Equiv.sum_comp e, Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]

/-- Addition of two trilinear laws preserves border rank by summing the two border ranks. -/
private theorem hasBorderRankLe_add {U V W : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {r₁ r₂ : ℕ} {L₁ L₂ : InfiniteWhole.TrilinearLaw U V W}
    (h₁ : InfiniteWhole.HasBorderRankLe r₁ L₁) (h₂ : InfiniteWhole.HasBorderRankLe r₂ L₂) :
    InfiniteWhole.HasBorderRankLe (r₁ + r₂) (L₁ + L₂) := by
  rcases h₁ with ⟨seq₁, hr₁, hlim₁⟩
  rcases h₂ with ⟨seq₂, hr₂, hlim₂⟩
  exact ⟨fun k => seq₁ k + seq₂ k, fun k => hasRankLe_add (hr₁ k) (hr₂ k),
    fun u v w => (hlim₁ u v w).add (hlim₂ u v w)⟩

/-- Border-rank upper bound for `su(s)`: if `matMulLaw s` has border rank `≤ r`, then
`bilinearTrilinearLaw (suBracketBil s)` has border rank `≤ 4 * r`. -/
theorem su_bracket_hasBorderRankLe_four_mul {s r : ℕ}
    (hr : InfiniteWhole.HasBorderRankLe r (InfiniteWhole.matMulLaw s)) :
    InfiniteWhole.HasBorderRankLe (4 * r) (bilinearTrilinearLaw (suBracketBil s)) := by
  let reSub : SpecialUnitary s →ₗ[ℝ] Square s ℝ := (matRe s).comp (SpecialUnitary s).subtype
  let imSub : SpecialUnitary s →ₗ[ℝ] Square s ℝ := (matIm s).comp (SpecialUnitary s).subtype
  let outRe : Square s ℝ →ₗ[ℝ] SpecialUnitary s := (suCommOut s).comp (matOfReal s)
  let outIm : Square s ℝ →ₗ[ℝ] SpecialUnitary s := (suCommOut s).comp (matOfImag s)
  let dualMap (out : Square s ℝ →ₗ[ℝ] SpecialUnitary s) :
      (SpecialUnitary s →ₗ[ℝ] ℝ) →ₗ[ℝ] Square s ℝ :=
    { toFun := fun φ => traceDual s (φ.comp out)
      map_add' := fun φ₁ φ₂ => by
        change traceDual s ((φ₁ + φ₂).comp out) = traceDual s (φ₁.comp out) + traceDual s (φ₂.comp out)
        rw [LinearMap.add_comp, map_add]
      map_smul' := fun c φ => by
        change traceDual s ((c • φ).comp out) = c • traceDual s (φ.comp out)
        rw [LinearMap.smul_comp, map_smul] }
  let L₀ := InfiniteWhole.pullbackLaw reSub reSub (dualMap outRe) (InfiniteWhole.matMulLaw s)
  let L₁ := InfiniteWhole.pullbackLaw imSub imSub (dualMap (-outRe)) (InfiniteWhole.matMulLaw s)
  let L₂ := InfiniteWhole.pullbackLaw reSub imSub (dualMap outIm) (InfiniteWhole.matMulLaw s)
  let L₃ := InfiniteWhole.pullbackLaw imSub reSub (dualMap outIm) (InfiniteWhole.matMulLaw s)
  have h0 : InfiniteWhole.HasBorderRankLe r L₀ :=
    hr.of_restriction ⟨reSub, reSub, dualMap outRe, fun _ _ _ => rfl⟩
  have h1 : InfiniteWhole.HasBorderRankLe r L₁ :=
    hr.of_restriction ⟨imSub, imSub, dualMap (-outRe), fun _ _ _ => rfl⟩
  have h2 : InfiniteWhole.HasBorderRankLe r L₂ :=
    hr.of_restriction ⟨reSub, imSub, dualMap outIm, fun _ _ _ => rfl⟩
  have h3 : InfiniteWhole.HasBorderRankLe r L₃ :=
    hr.of_restriction ⟨imSub, reSub, dualMap outIm, fun _ _ _ => rfl⟩
  have hsum : InfiniteWhole.HasBorderRankLe (r + r + r + r) (L₀ + L₁ + L₂ + L₃) :=
    hasBorderRankLe_add (hasBorderRankLe_add (hasBorderRankLe_add h0 h1) h2) h3
  have hEq : L₀ + L₁ + L₂ + L₃ = bilinearTrilinearLaw (suBracketBil s) := by
    ext X Y φ
    change InfiniteWhole.matMulLaw s (reSub X) (reSub Y) (dualMap outRe φ) +
      InfiniteWhole.matMulLaw s (imSub X) (imSub Y) (dualMap (-outRe) φ) +
      InfiniteWhole.matMulLaw s (reSub X) (imSub Y) (dualMap outIm φ) +
      InfiniteWhole.matMulLaw s (imSub X) (reSub Y) (dualMap outIm φ) =
      φ (suBracket s X Y)
    have htr (A B : Square s ℝ) (out : Square s ℝ →ₗ[ℝ] SpecialUnitary s) :
        InfiniteWhole.matMulLaw s A B (dualMap out φ) = φ (out (A * B)) :=
      trace_mul_traceDual (φ.comp out) (A * B)
    rw [htr, htr, htr, htr, suBracket_eq_suCommOut_mul, complex_mul_split X.1 Y.1]
    simp only [map_add, map_sub, LinearMap.neg_apply, map_neg]
    change φ (outRe (matRe s X.1 * matRe s Y.1)) + -φ (outRe (matIm s X.1 * matIm s Y.1)) +
        φ (outIm (matRe s X.1 * matIm s Y.1)) + φ (outIm (matIm s X.1 * matRe s Y.1)) =
      φ (outRe (matRe s X.1 * matRe s Y.1)) - φ (outRe (matIm s X.1 * matIm s Y.1)) +
        φ (outIm (matRe s X.1 * matIm s Y.1)) + φ (outIm (matIm s X.1 * matRe s Y.1))
    ring
  rw [hEq] at hsum
  have h4 : r + r + r + r = 4 * r := by omega
  rwa [h4] at hsum

/-- `ENat` border rank of `su(s)` bracket is at most `4 * matMulBorderRank s`. -/
theorem su_bracket_borderRank_le_four_mul (s : ℕ) :
    InfiniteWhole.borderRank (bilinearTrilinearLaw (suBracketBil s)) ≤
      ((4 * matMulBorderRank s : ℕ) : ℕ∞) := by
  have hr : InfiniteWhole.HasBorderRankLe (matMulBorderRank s) (InfiniteWhole.matMulLaw s) := by
    rw [← InfiniteWhole.borderRank_le_iff, matMulBorderRank_cast]
  exact InfiniteWhole.borderRank_le_of_hasBorderRankLe (su_bracket_hasBorderRankLe_four_mul hr)

end Setup

/-! ### Section 2: Part 1 — The Cheap Chain (`su_bracket_side`, `side_of_derivedDim`, `closure_cost_exponent`) -/

section CheapChain

/-- **Part 1.1 (`su_bracket_side`)**: For every `s : ℕ`, the Lie bracket of `su(s)` restricts
real `⌊s / 3⌋ × ⌊s / 3⌋` matrix multiplication (wrapping the three-block staircase theorem
`Unification.BracketClassification.specialUnitary_restricts_real_matmul`). -/
theorem su_bracket_side (s : ℕ) :
    ∃ (L R : Square (s / 3) ℝ →ₗ[ℝ] SpecialUnitary s)
      (D : SpecialUnitary s →ₗ[ℝ] Square (s / 3) ℝ),
      ∀ A B, D (suBracket s (L A) (R B)) = A * B := by
  let m := s / 3
  let q := s - 2 * m
  have hmq : m ≤ q := by omega
  have hs : m + m + q = s := by omega
  obtain ⟨L₀, R₀, D₀, hL₀, hR₀, hmul₀⟩ :=
    BracketClassification.specialUnitary_restricts_real_matmul (p := m) (m := m) (q := q) (N := s) hs
  let padCols : Square m ℝ →ₗ[ℝ] Matrix (Fin m) (Fin q) ℝ :=
    { toFun := fun B => Matrix.of fun j k =>
        if hk : k.val < m then B j ⟨k.val, hk⟩ else 0
      map_add' := fun B₁ B₂ => by
        ext j k; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
      map_smul' := fun r B => by
        ext j k; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp }
  let takeCols : Matrix (Fin m) (Fin q) ℝ →ₗ[ℝ] Square m ℝ :=
    { toFun := fun C => Matrix.of fun i k => C i (Fin.castLE hmq k)
      map_add' := fun _ _ => by ext i k; rfl
      map_smul' := fun _ _ => by ext i k; rfl }
  let L : Square m ℝ →ₗ[ℝ] SpecialUnitary s :=
    { toFun := fun A => ⟨L₀ A, hL₀ A⟩
      map_add' := fun A₁ A₂ => Subtype.ext (map_add L₀ A₁ A₂)
      map_smul' := fun r A => Subtype.ext (map_smul L₀ r A) }
  let R : Square m ℝ →ₗ[ℝ] SpecialUnitary s :=
    { toFun := fun B => ⟨R₀ (padCols B), hR₀ (padCols B)⟩
      map_add' := fun B₁ B₂ => Subtype.ext (by simp [map_add])
      map_smul' := fun r B => Subtype.ext (by simp [map_smul]) }
  let D : SpecialUnitary s →ₗ[ℝ] Square m ℝ :=
    takeCols.comp (D₀.comp (SpecialUnitary s).subtype)
  refine ⟨L, R, D, fun A B => ?_⟩
  change takeCols (D₀ (L₀ A * R₀ (padCols B) - R₀ (padCols B) * L₀ A)) = A * B
  rw [hmul₀ A (padCols B)]
  ext i k
  simp [takeCols, padCols, Matrix.mul_apply]

/-- Corollary of `su_bracket_side` for `sl(s, K)` (wrapping
`Unification.BracketClassification.sl_restricts_matmul`): trace-free `s × s` matrices over any
commutative ring `K` restrict `⌊s / 3⌋ × ⌊s / 3⌋` matrix multiplication. -/
theorem sl_bracket_side {K : Type*} [CommRing K] (s : ℕ) :
    ∃ (L R : Square (s / 3) K →ₗ[K] Square s K)
      (D : Square s K →ₗ[K] Square (s / 3) K),
      (∀ A, Matrix.trace (L A) = 0) ∧
      (∀ B, Matrix.trace (R B) = 0) ∧
      (∀ A B, D (L A * R B - R B * L A) = A * B) := by
  let m := s / 3
  let q := s - 2 * m
  have hmq : m ≤ q := by omega
  have hs : m + m + q = s := by omega
  obtain ⟨L₀, R₀, D₀, hL₀, hR₀, hmul₀⟩ :=
    BracketClassification.sl_restricts_matmul (K := K) (p := m) (m := m) (q := q) (N := s) hs
  let padCols : Square m K →ₗ[K] Matrix (Fin m) (Fin q) K :=
    { toFun := fun B => Matrix.of fun j k =>
        if hk : k.val < m then B j ⟨k.val, hk⟩ else 0
      map_add' := fun B₁ B₂ => by
        ext j k; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
      map_smul' := fun r B => by
        ext j k; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp }
  let takeCols : Matrix (Fin m) (Fin q) K →ₗ[K] Square m K :=
    { toFun := fun C => Matrix.of fun i k => C i (Fin.castLE hmq k)
      map_add' := fun _ _ => by ext i k; rfl
      map_smul' := fun _ _ => by ext i k; rfl }
  refine ⟨L₀, R₀.comp padCols, takeCols.comp D₀, hL₀, fun B => hR₀ (padCols B), fun A B => ?_⟩
  simp only [LinearMap.comp_apply]
  rw [hmul₀ A (padCols B)]
  ext i k
  simp [takeCols, padCols, Matrix.mul_apply]

/-- A real Lie algebra `(g, br)` has a Lie ideal / direct summand isomorphic to `su(s)`: an
`ℝ`-linear Lie-bracket embedding `emb : SpecialUnitary s →ₗ[ℝ] g` together with an `ℝ`-linear
retraction `proj : g →ₗ[ℝ] SpecialUnitary s` (`proj ∘ emb = id`). -/
structure HasSuSummand {g : Type*} [AddCommGroup g] [Module ℝ g]
    (br : g →ₗ[ℝ] g →ₗ[ℝ] g) (s : ℕ) where
  emb : SpecialUnitary s →ₗ[ℝ] g
  proj : g →ₗ[ℝ] SpecialUnitary s
  proj_emb : ∀ X, proj (emb X) = X
  map_bracket : ∀ X Y, emb (suBracket s X Y) = br (emb X) (emb Y)

/-- Any injective Lie-bracket homomorphism `emb : SpecialUnitary s →ₗ[ℝ] g` (for instance, the
inclusion of a Lie ideal isomorphic to `su(s)`) admits a linear retraction and hence witnesses
`HasSuSummand br s`. -/
noncomputable def HasSuSummand.of_injective_hom {g : Type*} [AddCommGroup g] [Module ℝ g]
    {br : g →ₗ[ℝ] g →ₗ[ℝ] g} {s : ℕ}
    (emb : SpecialUnitary s →ₗ[ℝ] g) (hinj : Function.Injective emb)
    (hbr : ∀ X Y, emb (suBracket s X Y) = br (emb X) (emb Y)) :
    HasSuSummand br s :=
  let h := emb.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  ⟨emb, Classical.choose h, fun X => LinearMap.congr_fun (Classical.choose_spec h) X, hbr⟩

/-- Canonical `HasSuSummand` for `su(s)` itself. -/
noncomputable def HasSuSummand.self (s : ℕ) : HasSuSummand (suBracketBil s) s where
  emb := LinearMap.id
  proj := LinearMap.id
  proj_emb := fun _ => rfl
  map_bracket := fun _ _ => rfl

/-- **Part 1.2 (`side_of_derivedDim`)**: If `(g, br)` contains a Lie ideal / direct summand
isomorphic to `su(s)` (`HasSuSummand br s`) and `a = s² - 1` is the derived-algebra dimension, then:
1. `√a ≤ s` and `⌊√a / 3⌋ ≤ ⌊s / 3⌋`;
2. `br` restricts real matrix multiplication of side `⌊s / 3⌋` (hence also of side `⌊√a / 3⌋`);
3. `InfiniteWhole.borderRank (InfiniteWhole.matMulLaw ⌊√a / 3⌋)`
   `≤ InfiniteWhole.borderRank (InfiniteWhole.matMulLaw ⌊s / 3⌋)`
   `≤ InfiniteWhole.borderRank (bilinearTrilinearLaw br)`;
4. Every separated bilinear decomposition of `br` uses at least `Whole.separatedRank ℝ (s / 3)`
   (and hence at least `Whole.separatedRank ℝ ⌊√a / 3⌋`) scalar products. -/
theorem side_of_derivedDim {g : Type*} [AddCommGroup g] [Module ℝ g]
    {br : g →ₗ[ℝ] g →ₗ[ℝ] g} {s a : ℕ}
    (hsu : HasSuSummand br s) (ha : a = s ^ 2 - 1) :
    Real.sqrt (a : ℝ) ≤ (s : ℝ) ∧
    ⌊Real.sqrt (a : ℝ) / 3⌋₊ ≤ s / 3 ∧
    (∃ (L R : Square (s / 3) ℝ →ₗ[ℝ] g) (D : g →ₗ[ℝ] Square (s / 3) ℝ),
      ∀ A B, D (br (L A) (R B)) = A * B) ∧
    InfiniteWhole.borderRank (InfiniteWhole.matMulLaw ⌊Real.sqrt (a : ℝ) / 3⌋₊) ≤
      InfiniteWhole.borderRank (InfiniteWhole.matMulLaw (s / 3)) ∧
    InfiniteWhole.borderRank (InfiniteWhole.matMulLaw (s / 3)) ≤
      InfiniteWhole.borderRank (bilinearTrilinearLaw br) ∧
    InfiniteWhole.borderRank (InfiniteWhole.matMulLaw ⌊Real.sqrt (a : ℝ) / 3⌋₊) ≤
      InfiniteWhole.borderRank (bilinearTrilinearLaw br) ∧
    (∀ (ι : Type) [Fintype ι], Whole.Separated ℝ (fun x y => br x y) ι →
      Whole.separatedRank ℝ ⌊Real.sqrt (a : ℝ) / 3⌋₊ ≤ Whole.separatedRank ℝ (s / 3) ∧
      Whole.separatedRank ℝ (s / 3) ≤ Fintype.card ι) := by
  have hsqrt : Real.sqrt (a : ℝ) ≤ (s : ℝ) := by
    have hale : (a : ℝ) ≤ (s : ℝ) ^ 2 := by
      have hnat : a ≤ s ^ 2 := by omega
      exact_mod_cast hnat
    exact (Real.sqrt_le_sqrt hale).trans_eq (Real.sqrt_sq (Nat.cast_nonneg s))
  have hfloor : ⌊Real.sqrt (a : ℝ) / 3⌋₊ ≤ s / 3 := by
    have hdiv : Real.sqrt (a : ℝ) / 3 ≤ (s : ℝ) / 3 := by linarith
    have hlt : (s : ℝ) / 3 < ((s / 3 + 1 : ℕ) : ℝ) := by
      have hnat : s < 3 * (s / 3 + 1) := by omega
      have hreal : (s : ℝ) < 3 * ((s / 3 + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hlt' : Real.sqrt (a : ℝ) / 3 < ((s / 3 + 1 : ℕ) : ℝ) := lt_of_le_of_lt hdiv hlt
    exact Nat.lt_succ_iff.mp ((Nat.floor_lt (by positivity)).mpr hlt')
  obtain ⟨L₀, R₀, D₀, hmul₀⟩ := su_bracket_side s
  let L : Square (s / 3) ℝ →ₗ[ℝ] g := hsu.emb.comp L₀
  let R : Square (s / 3) ℝ →ₗ[ℝ] g := hsu.emb.comp R₀
  let D : g →ₗ[ℝ] Square (s / 3) ℝ := D₀.comp hsu.proj
  have hmul : ∀ A B, D (br (L A) (R B)) = A * B := fun A B => by
    change D₀ (hsu.proj (br (hsu.emb (L₀ A)) (hsu.emb (R₀ B)))) = A * B
    rw [← hsu.map_bracket, hsu.proj_emb, hmul₀]
  obtain ⟨hres_br, hsep_br⟩ := isRestriction_matMulLaw_of_bilinear L R D hmul
  have hbr_le_mid :
      InfiniteWhole.borderRank (InfiniteWhole.matMulLaw ⌊Real.sqrt (a : ℝ) / 3⌋₊) ≤
        InfiniteWhole.borderRank (InfiniteWhole.matMulLaw (s / 3)) :=
    InfiniteWhole.borderRank_mono_of_restriction (matMulLaw_isRestriction_of_le hfloor)
  have hmid_le_br :
      InfiniteWhole.borderRank (InfiniteWhole.matMulLaw (s / 3)) ≤
        InfiniteWhole.borderRank (bilinearTrilinearLaw br) :=
    InfiniteWhole.borderRank_mono_of_restriction hres_br
  exact ⟨hsqrt, hfloor, ⟨L, R, D, hmul⟩, hbr_le_mid, hmid_le_br,
    hbr_le_mid.trans hmid_le_br,
    fun ι _ hsep => ⟨separatedRank_mono hfloor, hsep_br ι hsep⟩⟩

/-- Ratio limit `log ⌊s / 3⌋ / log (s² - 1) → 1 / 2` as `s → ∞`. -/
private theorem tendsto_log_div_three_div_log_sq_sub_one :
    Tendsto (fun s : ℕ => Real.log ((s / 3 : ℕ) : ℝ) / Real.log ((s ^ 2 - 1 : ℕ) : ℝ))
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have logInf : Tendsto (fun s : ℕ => Real.log (s : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have small (c : ℝ) : Tendsto (fun s : ℕ => c / Real.log (s : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop logInf
  have hnum : Tendsto (fun s : ℕ => Real.log ((s / 3 : ℕ) : ℝ) / Real.log (s : ℝ))
      atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun s : ℕ => 1 - Real.log 4 / Real.log (s : ℝ)) (h := fun _ : ℕ => (1 : ℝ))
      (by simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub (small (Real.log 4)))
      tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop 6] with s hs
      have spos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
      have e : 0 < Real.log (s : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < s))
      have hquarter : (s : ℝ) / 4 ≤ ((s / 3 : ℕ) : ℝ) := by
        apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
        exact_mod_cast (by omega : s ≤ (s / 3) * 4)
      have hlog : Real.log (s : ℝ) - Real.log 4 ≤ Real.log ((s / 3 : ℕ) : ℝ) := by
        rw [← Real.log_div spos.ne' (by norm_num : (4 : ℝ) ≠ 0)]
        exact Real.log_le_log (div_pos spos (by norm_num)) hquarter
      calc
        1 - Real.log 4 / Real.log (s : ℝ) =
            (Real.log (s : ℝ) - Real.log 4) / Real.log (s : ℝ) := by
          rw [sub_div, div_self e.ne']
        _ ≤ Real.log ((s / 3 : ℕ) : ℝ) / Real.log (s : ℝ) :=
          div_le_div_of_nonneg_right hlog e.le
    · filter_upwards [eventually_ge_atTop 6] with s hs
      have e : 0 < Real.log (s : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < s))
      calc
        Real.log ((s / 3 : ℕ) : ℝ) / Real.log (s : ℝ) ≤ Real.log (s : ℝ) / Real.log (s : ℝ) :=
          div_le_div_of_nonneg_right
            (Real.log_le_log (by exact_mod_cast (by omega : 0 < s / 3))
              (by exact_mod_cast Nat.div_le_self s 3)) e.le
        _ = 1 := div_self e.ne'
  have hden : Tendsto (fun s : ℕ => Real.log ((s ^ 2 - 1 : ℕ) : ℝ) / Real.log (s : ℝ))
      atTop (𝓝 2) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun s : ℕ => 2 - Real.log 2 / Real.log (s : ℝ)) (h := fun _ : ℕ => (2 : ℝ))
      (by simpa only [sub_zero] using (tendsto_const_nhds (x := (2 : ℝ))).sub (small (Real.log 2)))
      tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop 2] with s hs
      have spos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
      have e : 0 < Real.log (s : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < s))
      have hhalf : (s : ℝ) ^ 2 / 2 ≤ ((s ^ 2 - 1 : ℕ) : ℝ) := by
        apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
        have hnat : s ^ 2 ≤ (s ^ 2 - 1) * 2 := by
          have hsq : 4 ≤ s ^ 2 := by nlinarith
          omega
        exact_mod_cast hnat
      have hlog : 2 * Real.log (s : ℝ) - Real.log 2 ≤ Real.log ((s ^ 2 - 1 : ℕ) : ℝ) := by
        have hsqlog : Real.log ((s : ℝ) ^ 2) = 2 * Real.log (s : ℝ) := by
          rw [Real.log_pow]; norm_num
        rw [← hsqlog, ← Real.log_div (pow_pos spos 2).ne' (by norm_num : (2 : ℝ) ≠ 0)]
        exact Real.log_le_log (div_pos (pow_pos spos 2) (by norm_num)) hhalf
      calc
        2 - Real.log 2 / Real.log (s : ℝ) =
            (2 * Real.log (s : ℝ) - Real.log 2) / Real.log (s : ℝ) := by
          rw [sub_div, mul_div_cancel_right₀ _ e.ne']
        _ ≤ Real.log ((s ^ 2 - 1 : ℕ) : ℝ) / Real.log (s : ℝ) :=
          div_le_div_of_nonneg_right hlog e.le
    · filter_upwards [eventually_ge_atTop 2] with s hs
      have spos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
      have e : 0 < Real.log (s : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < s))
      have hpos : (0 : ℝ) < ((s ^ 2 - 1 : ℕ) : ℝ) := by
        have hsq : 2 ≤ s ^ 2 := by nlinarith
        exact_mod_cast (by omega : 0 < s ^ 2 - 1)
      have hle : ((s ^ 2 - 1 : ℕ) : ℝ) ≤ (s : ℝ) ^ 2 := by
        exact_mod_cast (Nat.sub_le (s ^ 2) 1)
      have hlog : Real.log ((s ^ 2 - 1 : ℕ) : ℝ) ≤ 2 * Real.log (s : ℝ) := by
        calc
          Real.log ((s ^ 2 - 1 : ℕ) : ℝ) ≤ Real.log ((s : ℝ) ^ 2) := Real.log_le_log hpos hle
          _ = 2 * Real.log (s : ℝ) := by rw [Real.log_pow]; norm_num
      calc
        Real.log ((s ^ 2 - 1 : ℕ) : ℝ) / Real.log (s : ℝ) ≤
            (2 * Real.log (s : ℝ)) / Real.log (s : ℝ) :=
          div_le_div_of_nonneg_right hlog e.le
        _ = 2 := mul_div_cancel_right₀ _ e.ne'
  have hquot := hnum.div hden (by norm_num : (2 : ℝ) ≠ 0)
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with s hs
  have e : Real.log (s : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < s))).ne'
  dsimp only [Pi.div_apply]
  exact div_div_div_cancel_right₀ e _ _

/-- Ratio limit `log s / log (s² - 1) → 1 / 2` as `s → ∞`. -/
private theorem tendsto_log_self_div_log_sq_sub_one :
    Tendsto (fun s : ℕ => Real.log (s : ℝ) / Real.log ((s ^ 2 - 1 : ℕ) : ℝ))
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have logInf : Tendsto (fun s : ℕ => Real.log (s : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have small (c : ℝ) : Tendsto (fun s : ℕ => c / Real.log (s : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop logInf
  have hden : Tendsto (fun s : ℕ => Real.log ((s ^ 2 - 1 : ℕ) : ℝ) / Real.log (s : ℝ))
      atTop (𝓝 2) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun s : ℕ => 2 - Real.log 2 / Real.log (s : ℝ)) (h := fun _ : ℕ => (2 : ℝ))
      (by simpa only [sub_zero] using (tendsto_const_nhds (x := (2 : ℝ))).sub (small (Real.log 2)))
      tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop 2] with s hs
      have spos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
      have e : 0 < Real.log (s : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < s))
      have hhalf : (s : ℝ) ^ 2 / 2 ≤ ((s ^ 2 - 1 : ℕ) : ℝ) := by
        apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
        have hnat : s ^ 2 ≤ (s ^ 2 - 1) * 2 := by
          have hsq : 4 ≤ s ^ 2 := by nlinarith
          omega
        exact_mod_cast hnat
      have hlog : 2 * Real.log (s : ℝ) - Real.log 2 ≤ Real.log ((s ^ 2 - 1 : ℕ) : ℝ) := by
        have hsqlog : Real.log ((s : ℝ) ^ 2) = 2 * Real.log (s : ℝ) := by
          rw [Real.log_pow]; norm_num
        rw [← hsqlog, ← Real.log_div (pow_pos spos 2).ne' (by norm_num : (2 : ℝ) ≠ 0)]
        exact Real.log_le_log (div_pos (pow_pos spos 2) (by norm_num)) hhalf
      calc
        2 - Real.log 2 / Real.log (s : ℝ) =
            (2 * Real.log (s : ℝ) - Real.log 2) / Real.log (s : ℝ) := by
          rw [sub_div, mul_div_cancel_right₀ _ e.ne']
        _ ≤ Real.log ((s ^ 2 - 1 : ℕ) : ℝ) / Real.log (s : ℝ) :=
          div_le_div_of_nonneg_right hlog e.le
    · filter_upwards [eventually_ge_atTop 2] with s hs
      have e : 0 < Real.log (s : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < s))
      have hpos : (0 : ℝ) < ((s ^ 2 - 1 : ℕ) : ℝ) := by
        have hsq : 2 ≤ s ^ 2 := by nlinarith
        exact_mod_cast (by omega : 0 < s ^ 2 - 1)
      have hle : ((s ^ 2 - 1 : ℕ) : ℝ) ≤ (s : ℝ) ^ 2 := by
        exact_mod_cast (Nat.sub_le (s ^ 2) 1)
      have hlog : Real.log ((s ^ 2 - 1 : ℕ) : ℝ) ≤ 2 * Real.log (s : ℝ) := by
        calc
          Real.log ((s ^ 2 - 1 : ℕ) : ℝ) ≤ Real.log ((s : ℝ) ^ 2) := Real.log_le_log hpos hle
          _ = 2 * Real.log (s : ℝ) := by rw [Real.log_pow]; norm_num
      calc
        Real.log ((s ^ 2 - 1 : ℕ) : ℝ) / Real.log (s : ℝ) ≤
            (2 * Real.log (s : ℝ)) / Real.log (s : ℝ) :=
          div_le_div_of_nonneg_right hlog e.le
        _ = 2 := mul_div_cancel_right₀ _ e.ne'
  have hinv := (tendsto_const_nhds (x := (1 : ℝ))).div hden (by norm_num : (2 : ℝ) ≠ 0)
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with s hs
  dsimp only [Pi.div_apply]
  rw [one_div_div]

/-- **Part 1.3 (`closure_cost_exponent`, exact separated rank)**: For any family `(g_N, br_N)` of
real Lie algebras whose derived algebra eventually contains `su(s_N)` (`HasSuSummand (br_N) (s_N)`,
`s_N → ∞`) and which has zero centre (`dim g_N = s_N² - 1`), the bracket's separated-rank cost
exponent in `D_N = dim g_N` is at least `ω / 2` up to `o(1)`: for every `ε > 0`, eventually every
separated bilinear decomposition `ι` of `br_N` satisfies
`ω / 2 - ε ≤ log |ι| / log D_N`. -/
theorem closure_cost_exponent
    (g : ℕ → Type*) [∀ N, AddCommGroup (g N)] [∀ N, Module ℝ (g N)]
    (br : ∀ N, g N →ₗ[ℝ] g N →ₗ[ℝ] g N)
    (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (hsu : ∀ᶠ N in atTop, Nonempty (HasSuSummand (br N) (s N)))
    (hzeroCenter : ∀ᶠ N in atTop, Module.finrank ℝ (g N) = (s N) ^ 2 - 1)
    (ω : ℝ)
    (exponent : Tendsto (fun n : ℕ =>
      Real.log ((Whole.separatedRank ℝ n : ℕ) : ℝ) / Real.log (n : ℝ)) atTop (𝓝 ω)) :
    ∀ ε > 0, ∀ᶠ N in atTop, ∀ (ι : Type) [Fintype ι],
      Whole.Separated ℝ (fun x y => br N x y) ι →
        ω / 2 - ε ≤
          Real.log ((Fintype.card ι : ℕ) : ℝ) / Real.log ((Module.finrank ℝ (g N) : ℕ) : ℝ) := by
  intro ε hε
  have hdiv3 : Tendsto (fun N : ℕ => s N / 3) atTop atTop := by
    rw [tendsto_atTop_atTop] at hs ⊢
    intro b
    obtain ⟨N₀, hN₀⟩ := hs (3 * b)
    exact ⟨N₀, fun N hN => by have := hN₀ N hN; omega⟩
  have hprod : Tendsto (fun N : ℕ =>
      (Real.log ((Whole.separatedRank ℝ (s N / 3) : ℕ) : ℝ) / Real.log ((s N / 3 : ℕ) : ℝ)) *
      (Real.log ((s N / 3 : ℕ) : ℝ) / Real.log (((s N) ^ 2 - 1 : ℕ) : ℝ)))
      atTop (𝓝 (ω / 2)) := by
    simpa [div_eq_mul_inv] using
      (exponent.comp hdiv3).mul (tendsto_log_div_three_div_log_sq_sub_one.comp hs)
  have hlow : ∀ᶠ N in atTop,
      ω / 2 - ε ≤
        (Real.log ((Whole.separatedRank ℝ (s N / 3) : ℕ) : ℝ) / Real.log ((s N / 3 : ℕ) : ℝ)) *
        (Real.log ((s N / 3 : ℕ) : ℝ) / Real.log (((s N) ^ 2 - 1 : ℕ) : ℝ)) := by
    filter_upwards [hprod.eventually (Ici_mem_nhds (by linarith : ω / 2 - ε < ω / 2))] with N hN
    exact hN
  filter_upwards [hsu, hzeroCenter, hlow, hs.eventually_ge_atTop 6] with N hsuN hdimN hlowN hs6
  intro ι _ hsep
  rcases hsuN with ⟨summand⟩
  have hrank : Whole.separatedRank ℝ (s N / 3) ≤ Fintype.card ι :=
    ((side_of_derivedDim summand rfl).2.2.2.2.2.2 ι hsep).2
  have hside := Whole.separated_side_le_rank ℝ (s N / 3)
  have hrpos : (0 : ℝ) < ((Whole.separatedRank ℝ (s N / 3) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < Whole.separatedRank ℝ (s N / 3))
  have hDpos : (1 : ℝ) < (((s N) ^ 2 - 1 : ℕ) : ℝ) := by
    have hsq : 36 ≤ (s N) ^ 2 := by nlinarith
    exact_mod_cast (by omega : 1 < (s N) ^ 2 - 1)
  have hlogD : 0 < Real.log (((s N) ^ 2 - 1 : ℕ) : ℝ) := Real.log_pos hDpos
  have hlogs3 : Real.log ((s N / 3 : ℕ) : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < s N / 3))).ne'
  have hcancel :
      (Real.log ((Whole.separatedRank ℝ (s N / 3) : ℕ) : ℝ) / Real.log ((s N / 3 : ℕ) : ℝ)) *
        (Real.log ((s N / 3 : ℕ) : ℝ) / Real.log (((s N) ^ 2 - 1 : ℕ) : ℝ)) =
      Real.log ((Whole.separatedRank ℝ (s N / 3) : ℕ) : ℝ) /
        Real.log (((s N) ^ 2 - 1 : ℕ) : ℝ) := by
    field_simp [hlogs3, hlogD.ne']
  rw [hcancel] at hlowN
  rw [hdimN]
  exact hlowN.trans
    (div_le_div_of_nonneg_right (Real.log_le_log hrpos (by exact_mod_cast hrank)) hlogD.le)

/-- **Part 1.3 (`closure_borderRank_exponent`, border rank)**: Under the border-rank exponent
`log (matMulBorderRank n) / log n → ω`, every family `(g_N, br_N)` with `HasSuSummand (br_N) (s_N)`,
`s_N → ∞`, and zero centre (`dim g_N = s_N² - 1`) satisfies `ω / 2 - ε ≤ log r / log D_N`
eventually for every border-rank bound `HasBorderRankLe r (bilinearTrilinearLaw (br_N))`. -/
theorem closure_borderRank_exponent
    (g : ℕ → Type*) [∀ N, AddCommGroup (g N)] [∀ N, Module ℝ (g N)]
    (br : ∀ N, g N →ₗ[ℝ] g N →ₗ[ℝ] g N)
    (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (hsu : ∀ᶠ N in atTop, Nonempty (HasSuSummand (br N) (s N)))
    (hzeroCenter : ∀ᶠ N in atTop, Module.finrank ℝ (g N) = (s N) ^ 2 - 1)
    (ω : ℝ)
    (exponent : Tendsto (fun n : ℕ =>
      Real.log ((matMulBorderRank n : ℕ) : ℝ) / Real.log (n : ℝ)) atTop (𝓝 ω)) :
    ∀ ε > 0, ∀ᶠ N in atTop, ∀ r : ℕ,
      InfiniteWhole.HasBorderRankLe r (bilinearTrilinearLaw (br N)) →
        ω / 2 - ε ≤
          Real.log (r : ℝ) / Real.log ((Module.finrank ℝ (g N) : ℕ) : ℝ) := by
  intro ε hε
  have hdiv3 : Tendsto (fun N : ℕ => s N / 3) atTop atTop := by
    rw [tendsto_atTop_atTop] at hs ⊢
    intro b
    obtain ⟨N₀, hN₀⟩ := hs (3 * b)
    exact ⟨N₀, fun N hN => by have := hN₀ N hN; omega⟩
  have hprod : Tendsto (fun N : ℕ =>
      (Real.log ((matMulBorderRank (s N / 3) : ℕ) : ℝ) / Real.log ((s N / 3 : ℕ) : ℝ)) *
      (Real.log ((s N / 3 : ℕ) : ℝ) / Real.log (((s N) ^ 2 - 1 : ℕ) : ℝ)))
      atTop (𝓝 (ω / 2)) := by
    simpa [div_eq_mul_inv] using
      (exponent.comp hdiv3).mul (tendsto_log_div_three_div_log_sq_sub_one.comp hs)
  have hlow : ∀ᶠ N in atTop,
      ω / 2 - ε ≤
        (Real.log ((matMulBorderRank (s N / 3) : ℕ) : ℝ) / Real.log ((s N / 3 : ℕ) : ℝ)) *
        (Real.log ((s N / 3 : ℕ) : ℝ) / Real.log (((s N) ^ 2 - 1 : ℕ) : ℝ)) := by
    filter_upwards [hprod.eventually (Ici_mem_nhds (by linarith : ω / 2 - ε < ω / 2))] with N hN
    exact hN
  filter_upwards [hsu, hzeroCenter, hlow, hs.eventually_ge_atTop 6] with N hsuN hdimN hlowN hs6
  intro r hr
  rcases hsuN with ⟨summand⟩
  have hbr_mono := (side_of_derivedDim summand rfl).2.2.2.2.1
  have hbr_le : InfiniteWhole.borderRank (InfiniteWhole.matMulLaw (s N / 3)) ≤ (r : ℕ∞) :=
    hbr_mono.trans (InfiniteWhole.borderRank_le_of_hasBorderRankLe hr)
  rw [← matMulBorderRank_cast] at hbr_le
  have hnat : matMulBorderRank (s N / 3) ≤ r := Nat.cast_le.mp hbr_le
  have hge := matMulBorderRank_ge_sq_succ (n := s N / 3) (by omega)
  have hrpos : (0 : ℝ) < ((matMulBorderRank (s N / 3) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < matMulBorderRank (s N / 3))
  have hDpos : (1 : ℝ) < (((s N) ^ 2 - 1 : ℕ) : ℝ) := by
    have hsq : 36 ≤ (s N) ^ 2 := by nlinarith
    exact_mod_cast (by omega : 1 < (s N) ^ 2 - 1)
  have hlogD : 0 < Real.log (((s N) ^ 2 - 1 : ℕ) : ℝ) := Real.log_pos hDpos
  have hlogs3 : Real.log ((s N / 3 : ℕ) : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < s N / 3))).ne'
  have hcancel :
      (Real.log ((matMulBorderRank (s N / 3) : ℕ) : ℝ) / Real.log ((s N / 3 : ℕ) : ℝ)) *
        (Real.log ((s N / 3 : ℕ) : ℝ) / Real.log (((s N) ^ 2 - 1 : ℕ) : ℝ)) =
      Real.log ((matMulBorderRank (s N / 3) : ℕ) : ℝ) /
        Real.log (((s N) ^ 2 - 1 : ℕ) : ℝ) := by
    field_simp [hlogs3, hlogD.ne']
  rw [hcancel] at hlowN
  rw [hdimN]
  exact hlowN.trans
    (div_le_div_of_nonneg_right (Real.log_le_log hrpos (by exact_mod_cast hnat)) hlogD.le)

/-- **Remark theorem (`zeitlin_su_attains_bound`)**: Comparing with Zeitlin's spherical algebra
`su(N)`:
1. `dim su(N) = N² - 1` for every `N`;
2. `Whole.separatedRank ℝ (N / 3) ≤ bracketRank (suBracketBil N) ≤ 4 * Whole.separatedRank ℝ N`;
3. Under `log R(MM n) / log n → ω`, the bracket of `su(N)` has cost exponent `ω` in `N` and
   `ω / 2` in `D = N² - 1` — attaining the lower bound of `closure_cost_exponent`;
4. Likewise, under `log (matMulBorderRank n) / log n → ω`, the border rank of `su(N)` has exponent
   `ω` in `N` and `ω / 2` in `D = N² - 1` — attaining `closure_borderRank_exponent`.
(For the tied Euler–Zeitlin vector field `W ↦ [Δ⁻¹ W, W]`, see `Whole.odd_sphere_hardness`,
`Whole.even_sphere_hardness`, and `Whole.zeitlin_exponent`.) -/
theorem zeitlin_su_attains_bound (ω : ℝ) :
    (∀ N : ℕ, Module.finrank ℝ (SpecialUnitary N) = N ^ 2 - 1) ∧
    (∀ N : ℕ, Whole.separatedRank ℝ (N / 3) ≤ bracketRank (suBracketBil N) ∧
      bracketRank (suBracketBil N) ≤ 4 * Whole.separatedRank ℝ N) ∧
    (Tendsto (fun n : ℕ =>
      Real.log ((Whole.separatedRank ℝ n : ℕ) : ℝ) / Real.log (n : ℝ)) atTop (𝓝 ω) →
      Tendsto (fun N : ℕ =>
        Real.log ((bracketRank (suBracketBil N) : ℕ) : ℝ) / Real.log (N : ℝ)) atTop (𝓝 ω) ∧
      Tendsto (fun N : ℕ =>
        Real.log ((bracketRank (suBracketBil N) : ℕ) : ℝ) /
          Real.log ((Module.finrank ℝ (SpecialUnitary N) : ℕ) : ℝ)) atTop (𝓝 (ω / 2))) ∧
    (Tendsto (fun n : ℕ =>
      Real.log ((matMulBorderRank n : ℕ) : ℝ) / Real.log (n : ℝ)) atTop (𝓝 ω) →
      let suBR := fun N : ℕ =>
        (InfiniteWhole.borderRank (bilinearTrilinearLaw (suBracketBil N))).toNat
      Tendsto (fun N : ℕ =>
        Real.log ((suBR N : ℕ) : ℝ) / Real.log (N : ℝ)) atTop (𝓝 ω) ∧
      Tendsto (fun N : ℕ =>
        Real.log ((suBR N : ℕ) : ℝ) /
          Real.log ((Module.finrank ℝ (SpecialUnitary N) : ℕ) : ℝ)) atTop (𝓝 (ω / 2))) := by
  have hbounds (N : ℕ) :
      Whole.separatedRank ℝ (N / 3) ≤ bracketRank (suBracketBil N) ∧
      bracketRank (suBracketBil N) ≤ 4 * Whole.separatedRank ℝ N := by
    constructor
    · obtain ⟨ι₀, hι₀, _, hsep₀⟩ := su_bracket_separated_upper N
      obtain ⟨ι, hι, hcard, hsep⟩ :=
        Nat.sInf_mem (s := {d | ∃ (ι : Type) (_ : Fintype ι),
          Fintype.card ι = d ∧ Whole.Separated ℝ (fun X Y => suBracket N X Y) ι})
          ⟨Fintype.card ι₀, ι₀, hι₀, rfl, hsep₀⟩
      let _ : Fintype ι := hι
      change Fintype.card ι = bracketRank (suBracketBil N) at hcard
      rw [← hcard]
      exact ((side_of_derivedDim (HasSuSummand.self N) rfl).2.2.2.2.2.2 ι hsep).2
    · exact su_bracket_rank_le N
  have hdiv3 : Tendsto (fun N : ℕ => N / 3) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨3 * b, fun N hN => by omega⟩
  have logInf : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have small (c : ℝ) : Tendsto (fun N : ℕ => c / Real.log (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop logInf
  have hratio3 : Tendsto (fun N : ℕ => Real.log ((N / 3 : ℕ) : ℝ) / Real.log (N : ℝ))
      atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun N : ℕ => 1 - Real.log 4 / Real.log (N : ℝ)) (h := fun _ : ℕ => (1 : ℝ))
      (by simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub (small (Real.log 4)))
      tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop 6] with N hN
      have npos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have e : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have hq : (N : ℝ) / 4 ≤ ((N / 3 : ℕ) : ℝ) := by
        apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
        exact_mod_cast (by omega : N ≤ (N / 3) * 4)
      have hlog : Real.log (N : ℝ) - Real.log 4 ≤ Real.log ((N / 3 : ℕ) : ℝ) := by
        rw [← Real.log_div npos.ne' (by norm_num : (4 : ℝ) ≠ 0)]
        exact Real.log_le_log (div_pos npos (by norm_num)) hq
      calc
        1 - Real.log 4 / Real.log (N : ℝ) =
            (Real.log (N : ℝ) - Real.log 4) / Real.log (N : ℝ) := by
          rw [sub_div, div_self e.ne']
        _ ≤ Real.log ((N / 3 : ℕ) : ℝ) / Real.log (N : ℝ) :=
          div_le_div_of_nonneg_right hlog e.le
    · filter_upwards [eventually_ge_atTop 6] with N hN
      have e : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      calc
        Real.log ((N / 3 : ℕ) : ℝ) / Real.log (N : ℝ) ≤ Real.log (N : ℝ) / Real.log (N : ℝ) :=
          div_le_div_of_nonneg_right
            (Real.log_le_log (by exact_mod_cast (by omega : 0 < N / 3))
              (by exact_mod_cast Nat.div_le_self N 3)) e.le
        _ = 1 := div_self e.ne'
  have squeeze_pair (f g : ℕ → ℕ)
      (hg_pos : ∀ N, 6 ≤ N → 0 < g (N / 3))
      (hg_posN : ∀ N, 6 ≤ N → 0 < g N)
      (hfg_low : ∀ N, 6 ≤ N → g (N / 3) ≤ f N)
      (hfg_up : ∀ N, 6 ≤ N → f N ≤ 4 * g N)
      (hexp : Tendsto (fun n : ℕ => Real.log ((g n : ℕ) : ℝ) / Real.log (n : ℝ)) atTop (𝓝 ω)) :
      Tendsto (fun N : ℕ => Real.log ((f N : ℕ) : ℝ) / Real.log (N : ℝ)) atTop (𝓝 ω) ∧
      Tendsto (fun N : ℕ =>
        Real.log ((f N : ℕ) : ℝ) /
          Real.log ((Module.finrank ℝ (SpecialUnitary N) : ℕ) : ℝ)) atTop (𝓝 (ω / 2)) := by
    have hN : Tendsto (fun N : ℕ => Real.log ((f N : ℕ) : ℝ) / Real.log (N : ℝ)) atTop (𝓝 ω) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun N : ℕ =>
          (Real.log ((g (N / 3) : ℕ) : ℝ) / Real.log ((N / 3 : ℕ) : ℝ)) *
          (Real.log ((N / 3 : ℕ) : ℝ) / Real.log (N : ℝ)))
        (h := fun N : ℕ =>
          Real.log ((g N : ℕ) : ℝ) / Real.log (N : ℝ) + Real.log 4 / Real.log (N : ℝ))
        (by simpa only [mul_one, Function.comp_def] using (hexp.comp hdiv3).mul hratio3)
        (by simpa only [add_zero] using hexp.add (small (Real.log 4)))
      · filter_upwards [eventually_ge_atTop 6] with N hN
        have e : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
        have hlogs3 : Real.log ((N / 3 : ℕ) : ℝ) ≠ 0 :=
          (Real.log_pos (by exact_mod_cast (by omega : 1 < N / 3))).ne'
        have hgpos : (0 : ℝ) < (g (N / 3) : ℝ) := by exact_mod_cast hg_pos N hN
        have hcancel :
            (Real.log ((g (N / 3) : ℕ) : ℝ) / Real.log ((N / 3 : ℕ) : ℝ)) *
              (Real.log ((N / 3 : ℕ) : ℝ) / Real.log (N : ℝ)) =
            Real.log ((g (N / 3) : ℕ) : ℝ) / Real.log (N : ℝ) := by
          field_simp [hlogs3, e.ne']
        rw [hcancel]
        exact div_le_div_of_nonneg_right
          (Real.log_le_log hgpos (by exact_mod_cast hfg_low N hN)) e.le
      · filter_upwards [eventually_ge_atTop 6] with N hN
        have e : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
        have hgpos3 : (0 : ℝ) < (g (N / 3) : ℝ) := by exact_mod_cast hg_pos N hN
        have hfpos : (0 : ℝ) < (f N : ℝ) :=
          lt_of_lt_of_le hgpos3 (by exact_mod_cast hfg_low N hN)
        have hgpos : (0 : ℝ) < (g N : ℝ) := by exact_mod_cast hg_posN N hN
        have hlog : Real.log ((f N : ℕ) : ℝ) ≤ Real.log ((g N : ℕ) : ℝ) + Real.log 4 := by
          have h1 := Real.log_le_log hfpos (by exact_mod_cast hfg_up N hN : (f N : ℝ) ≤ 4 * (g N : ℝ))
          rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hgpos.ne'] at h1
          linarith
        rw [← add_div]
        exact div_le_div_of_nonneg_right hlog e.le
    refine ⟨hN, ?_⟩
    have hD : Tendsto (fun N : ℕ =>
        (Real.log ((f N : ℕ) : ℝ) / Real.log (N : ℝ)) *
        (Real.log (N : ℝ) / Real.log ((N ^ 2 - 1 : ℕ) : ℝ))) atTop (𝓝 (ω / 2)) := by
      simpa [div_eq_mul_inv] using hN.mul tendsto_log_self_div_log_sq_sub_one
    refine hD.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    rw [finrank_specialUnitary N]
    have e : Real.log (N : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
    have hlogD : Real.log ((N ^ 2 - 1 : ℕ) : ℝ) ≠ 0 := by
      have hsq : 4 ≤ N ^ 2 := by nlinarith
      exact (Real.log_pos (by exact_mod_cast (by omega : 1 < N ^ 2 - 1))).ne'
    field_simp [e, hlogD]
  refine ⟨finrank_specialUnitary, hbounds, ?_, ?_⟩
  · intro hexp
    exact squeeze_pair
      (fun N => bracketRank (suBracketBil N))
      (fun n => Whole.separatedRank ℝ n)
      (fun N hN => by have := Whole.separated_side_le_rank ℝ (N / 3); omega)
      (fun N hN => by have := Whole.separated_side_le_rank ℝ N; omega)
      (fun N _ => (hbounds N).1)
      (fun N _ => (hbounds N).2)
      hexp
  · intro hexp
    let suBR := fun N : ℕ =>
      (InfiniteWhole.borderRank (bilinearTrilinearLaw (suBracketBil N))).toNat
    have hsuBR_cast (N : ℕ) :
        (suBR N : ℕ∞) = InfiniteWhole.borderRank (bilinearTrilinearLaw (suBracketBil N)) :=
      ENat.natCast_toNat (ne_top_of_lt
        (lt_of_le_of_lt (su_bracket_borderRank_le_four_mul N) (ENat.natCast_lt_top _)))
    have hsuBR_low (N : ℕ) : matMulBorderRank (N / 3) ≤ suBR N := by
      have h := (side_of_derivedDim (HasSuSummand.self N) rfl).2.2.2.2.1
      rw [← matMulBorderRank_cast, ← hsuBR_cast] at h
      exact Nat.cast_le.mp h
    have hsuBR_up (N : ℕ) : suBR N ≤ 4 * matMulBorderRank N := by
      have h := su_bracket_borderRank_le_four_mul N
      rw [← hsuBR_cast] at h
      exact Nat.cast_le.mp h
    exact squeeze_pair suBR matMulBorderRank
      (fun N hN => by have := matMulBorderRank_ge_sq_succ (n := N / 3) (by omega); omega)
      (fun N hN => by have := matMulBorderRank_ge_sq_succ (n := N) (by omega); omega)
      (fun N _ => hsuBR_low N)
      (fun N _ => hsuBR_up N)
      hexp

end CheapChain

/-! ### Section 3: Part 2 — Delimiting Counterexamples (`padded`, `firstJetBank`) -/

section Counterexamples

/-- Centrally padded real Lie algebra `su(n) ⊕ ℝ^k` with abelian centre `ℝ^k`. -/
abbrev Padded (n k : ℕ) := SpecialUnitary n × (Fin k → ℝ)

/-- Lie bracket on `Padded n k = su(n) ⊕ ℝ^k`: `[(X, z), (Y, w)] = ([X, Y], 0)`. -/
def paddedBracket (n k : ℕ) : Padded n k →ₗ[ℝ] Padded n k →ₗ[ℝ] Padded n k where
  toFun x :=
    { toFun := fun y => (suBracket n x.1 y.1, 0)
      map_add' := fun y₁ y₂ => by
        apply Prod.ext
        · exact map_add (suBracketBil n x.1) y₁.1 y₂.1
        · simp
      map_smul' := fun r y => by
        apply Prod.ext
        · exact map_smul (suBracketBil n x.1) r y.1
        · simp }
  map_add' x₁ x₂ := by
    apply LinearMap.ext; intro y; apply Prod.ext
    · exact LinearMap.congr_fun (map_add (suBracketBil n) x₁.1 x₂.1) y.1
    · simp
  map_smul' r x := by
    apply LinearMap.ext; intro y; apply Prod.ext
    · exact LinearMap.congr_fun (map_smul (suBracketBil n) r x.1) y.1
    · simp

theorem paddedBracket_skew (n k : ℕ) (x y : Padded n k) :
    paddedBracket n k x y = -paddedBracket n k y x := by
  apply Prod.ext
  · exact suBracket_skew n x.1 y.1
  · simp [paddedBracket]

theorem paddedBracket_jacobi (n k : ℕ) (x y z : Padded n k) :
    paddedBracket n k x (paddedBracket n k y z) +
      paddedBracket n k y (paddedBracket n k z x) +
      paddedBracket n k z (paddedBracket n k x y) = 0 := by
  apply Prod.ext
  · exact suBracket_jacobi n x.1 y.1 z.1
  · simp [paddedBracket]

theorem paddedBracket_center_zero (n k : ℕ) (z : Fin k → ℝ) (y : Padded n k) :
    paddedBracket n k (0, z) y = 0 ∧ paddedBracket n k y (0, z) = 0 := by
  constructor <;> apply Prod.ext <;> simp [paddedBracket, suBracket]

/-- Real dimension of `Padded n k = su(n) ⊕ ℝ^k` is `(n² - 1) + k`. -/
theorem finrank_padded (n k : ℕ) :
    Module.finrank ℝ (Padded n k) = (n ^ 2 - 1) + k := by
  rw [Module.finrank_prod, finrank_specialUnitary, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin]

/-- Separated decompositions of `paddedBracket n k` correspond bijectively in size to those of
`suBracket n`. -/
theorem padded_separated_iff (n k : ℕ) {ι : Type*} [Fintype ι] :
    Whole.Separated ℝ (fun x y => paddedBracket n k x y) ι ↔
    Whole.Separated ℝ (fun X Y => suBracket n X Y) ι := by
  constructor
  · rintro ⟨u, v, w, law⟩
    refine ⟨fun i => (u i).comp (LinearMap.inl ℝ (SpecialUnitary n) (Fin k → ℝ)),
      fun i => (v i).comp (LinearMap.inl ℝ (SpecialUnitary n) (Fin k → ℝ)),
      fun i => (w i).1, fun X Y => ?_⟩
    have h := congrArg Prod.fst (law (X, 0) (Y, 0))
    simpa [paddedBracket, Prod.fst_sum] using h
  · rintro ⟨u, v, w, law⟩
    refine ⟨fun i => (u i).comp (LinearMap.fst ℝ (SpecialUnitary n) (Fin k → ℝ)),
      fun i => (v i).comp (LinearMap.fst ℝ (SpecialUnitary n) (Fin k → ℝ)),
      fun i => (w i, 0), fun x y => ?_⟩
    apply Prod.ext
    · simpa [paddedBracket, Prod.fst_sum] using law x.1 y.1
    · simp [paddedBracket, Prod.snd_sum]

/-- Exact separated rank of `paddedBracket n k` equals that of `su(n)`, independent of `k`. -/
theorem padded_bracketRank_eq (n k : ℕ) :
    bracketRank (paddedBracket n k) = bracketRank (suBracketBil n) := by
  unfold bracketRank
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq]
  constructor <;> rintro ⟨ι, hι, hcard, hsep⟩
  · let _ : Fintype ι := hι
    exact ⟨ι, hι, hcard, (padded_separated_iff n k).mp hsep⟩
  · let _ : Fintype ι := hι
    exact ⟨ι, hι, hcard, (padded_separated_iff n k).mpr hsep⟩

/-- Border rank of `paddedBracket n k` equals that of `su(n)`, independent of `k`. -/
theorem padded_borderRank_eq (n k : ℕ) :
    InfiniteWhole.borderRank (bilinearTrilinearLaw (paddedBracket n k)) =
      InfiniteWhole.borderRank (bilinearTrilinearLaw (suBracketBil n)) := by
  apply le_antisymm
  · refine InfiniteWhole.borderRank_mono_of_restriction ?_
    refine ⟨LinearMap.fst ℝ (SpecialUnitary n) (Fin k → ℝ),
      LinearMap.fst ℝ (SpecialUnitary n) (Fin k → ℝ),
      { toFun := fun φ => φ.comp (LinearMap.inl ℝ (SpecialUnitary n) (Fin k → ℝ))
        map_add' := fun _ _ => LinearMap.ext fun _ => rfl
        map_smul' := fun _ _ => LinearMap.ext fun _ => rfl },
      fun x y φ => rfl⟩
  · refine InfiniteWhole.borderRank_mono_of_restriction ?_
    refine ⟨LinearMap.inl ℝ (SpecialUnitary n) (Fin k → ℝ),
      LinearMap.inl ℝ (SpecialUnitary n) (Fin k → ℝ),
      { toFun := fun ψ => ψ.comp (LinearMap.fst ℝ (SpecialUnitary n) (Fin k → ℝ))
        map_add' := fun _ _ => LinearMap.ext fun _ => rfl
        map_smul' := fun _ _ => LinearMap.ext fun _ => rfl },
      fun X Y ψ => rfl⟩

/-- **Part 2.4 (`padded`)**: Central padding `g = su(n) ⊕ ℝ^k` achieves any dimension
`D ≥ n² - 1` while its Lie bracket has the exact same separated rank and border rank as `su(n)`
(bounded above by `4 * Whole.separatedRank ℝ n`, independent of `D`). Thus no positive exponent
bound in `D = dim g` holds without the zero-centre hypothesis. -/
theorem padded (n D : ℕ) (hD : n ^ 2 - 1 ≤ D) :
    ∃ k : ℕ,
      Module.finrank ℝ (Padded n k) = D ∧
      bracketRank (paddedBracket n k) = bracketRank (suBracketBil n) ∧
      InfiniteWhole.borderRank (bilinearTrilinearLaw (paddedBracket n k)) =
        InfiniteWhole.borderRank (bilinearTrilinearLaw (suBracketBil n)) ∧
      bracketRank (paddedBracket n k) ≤ 4 * Whole.separatedRank ℝ n := by
  refine ⟨D - (n ^ 2 - 1), ?_, padded_bracketRank_eq n _, padded_borderRank_eq n _, ?_⟩
  · rw [finrank_padded]; omega
  · rw [padded_bracketRank_eq]; exact su_bracket_rank_le n

/-- Per-node 3D Heisenberg bracket `(a, b, c), (a', b', c') ↦ (0, 0, a b' - b a')` on `Fin 3 → K`. -/
def heisenberg3 {K : Type*} [CommRing K] (u v : Fin 3 → K) : Fin 3 → K :=
  ![0, 0, u 0 * v 1 - u 1 * v 0]

/-- Direct-sum Heisenberg bank on `M` nodes `(h_3)^M`. -/
def heisenbergBankBracket (M : ℕ) (K : Type*) [CommRing K]
    (u v : BracketClassification.RigidBodyBank M K) :
    BracketClassification.RigidBodyBank M K :=
  fun s => heisenberg3 (u s) (v s)

/-- `ℝ`-bilinear form of `heisenbergBankBracket M ℝ`. -/
def heisenbergBankBil (M : ℕ) :
    BracketClassification.RigidBodyBank M ℝ →ₗ[ℝ]
      BracketClassification.RigidBodyBank M ℝ →ₗ[ℝ]
      BracketClassification.RigidBodyBank M ℝ where
  toFun u :=
    { toFun := fun v => heisenbergBankBracket M ℝ u v
      map_add' := fun v₁ v₂ => by
        funext s a; fin_cases a <;> (simp [heisenbergBankBracket, heisenberg3]; try ring)
      map_smul' := fun r v => by
        funext s a; fin_cases a <;> (simp [heisenbergBankBracket, heisenberg3]; try ring) }
  map_add' u₁ u₂ := by
    apply LinearMap.ext; intro v; funext s a
    fin_cases a <;> (simp [heisenbergBankBracket, heisenberg3]; try ring)
  map_smul' r u := by
    apply LinearMap.ext; intro v; funext s a
    fin_cases a <;> (simp [heisenbergBankBracket, heisenberg3]; try ring)

/-- `ℝ`-bilinear form of `BracketClassification.so3BankBracket M ℝ`. -/
def so3BankBil (M : ℕ) :
    BracketClassification.RigidBodyBank M ℝ →ₗ[ℝ]
      BracketClassification.RigidBodyBank M ℝ →ₗ[ℝ]
      BracketClassification.RigidBodyBank M ℝ where
  toFun u :=
    { toFun := fun v => BracketClassification.so3BankBracket M ℝ u v
      map_add' := fun v₁ v₂ => by
        funext s a
        fin_cases a <;> simp [BracketClassification.so3BankBracket, BracketClassification.cross3] <;>
          ring
      map_smul' := fun r v => by
        funext s a
        fin_cases a <;> simp [BracketClassification.so3BankBracket, BracketClassification.cross3] <;>
          ring }
  map_add' u₁ u₂ := by
    apply LinearMap.ext; intro v; funext s a
    fin_cases a <;> simp [BracketClassification.so3BankBracket, BracketClassification.cross3] <;>
      ring
  map_smul' r u := by
    apply LinearMap.ext; intro v; funext s a
    fin_cases a <;> simp [BracketClassification.so3BankBracket, BracketClassification.cross3] <;>
      ring

theorem heisenbergBankBracket_skew {M : ℕ} {K : Type*} [CommRing K]
    (u v : BracketClassification.RigidBodyBank M K) :
    heisenbergBankBracket M K u v = -heisenbergBankBracket M K v u := by
  funext s a
  fin_cases a <;> (simp [heisenbergBankBracket, heisenberg3]; try ring)

/-- Every double bracket vanishes in the Heisenberg bank (2-step nilpotency). -/
theorem heisenbergBankBracket_twoStepNilpotent {M : ℕ} {K : Type*} [CommRing K]
    (u v w : BracketClassification.RigidBodyBank M K) :
    heisenbergBankBracket M K u (heisenbergBankBracket M K v w) = 0 := by
  funext s a
  fin_cases a <;> simp [heisenbergBankBracket, heisenberg3]

theorem heisenbergBankBracket_jacobi {M : ℕ} {K : Type*} [CommRing K]
    (u v w : BracketClassification.RigidBodyBank M K) :
    heisenbergBankBracket M K u (heisenbergBankBracket M K v w) +
      heisenbergBankBracket M K v (heisenbergBankBracket M K w u) +
      heisenbergBankBracket M K w (heisenbergBankBracket M K u v) = 0 := by
  simp [heisenbergBankBracket_twoStepNilpotent]

/-- Per-node Heisenberg bracket costs at most `2` scalar products. -/
theorem heisenberg3_rank_le (K : Type*) [CommRing K] :
    Whole.Separated K (heisenberg3 (K := K)) (Fin 2) := by
  refine ⟨![LinearMap.proj (0 : Fin 3), LinearMap.proj (1 : Fin 3)],
    ![LinearMap.proj (1 : Fin 3), LinearMap.proj (0 : Fin 3)],
    ![![(0 : K), 0, 1], ![(0 : K), 0, -1]], fun u v => ?_⟩
  funext a
  fin_cases a <;> (simp [heisenberg3, Fin.sum_univ_two]; try ring)

/-- Per-node cross-product bracket costs at most `6` scalar products (reusing
`Unification.BracketClassification.so3BankBracket_rank_le 1 K`). -/
theorem cross3_rank_le (K : Type*) [CommRing K] :
    Whole.Separated K (BracketClassification.cross3 (K := K)) (Fin 6) := by
  obtain ⟨u, v, w, law⟩ := BracketClassification.so3BankBracket_rank_le 1 K
  let put : (Fin 3 → K) →ₗ[K] BracketClassification.RigidBodyBank 1 K :=
    { toFun := fun x _ => x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h6 : 6 * 1 = 6 := by omega
  refine Whole.separated_reindex K (finCongr h6)
    ⟨fun i => (u i).comp put, fun i => (v i).comp put, fun i => w i 0, fun x y => ?_⟩
  have h := congrFun (law (put x) (put y)) 0
  simpa [BracketClassification.so3BankBracket, put, Finset.sum_apply] using h

private def jetCoordProj (M : ℕ) (K : Type*) [CommRing K]
    (s : Fin M) (a : Fin 3) : BracketClassification.RigidBodyBank M K →ₗ[K] K :=
  (LinearMap.proj a : (Fin 3 → K) →ₗ[K] K).comp
    (LinearMap.proj s : BracketClassification.RigidBodyBank M K →ₗ[K] (Fin 3 → K))

/-- The `M`-node Heisenberg first-jet bank costs at most `2M` separated scalar products. -/
theorem heisenbergBankBracket_rank_le (M : ℕ) (K : Type*) [CommRing K] :
    Whole.Separated K (heisenbergBankBracket M K) (Fin (2 * M)) := by
  classical
  have hcard : Fintype.card (Fin M × Fin 2) = 2 * M := by
    simp [Fintype.card_prod, Nat.mul_comm]
  refine Whole.separated_reindex K ((Fintype.equivFin _).trans (finCongr hcard)) ?_
  refine ⟨fun t => jetCoordProj M K t.1 (if t.2 = 0 then 0 else 1),
    fun t => jetCoordProj M K t.1 (if t.2 = 0 then 1 else 0),
    fun t => Pi.single t.1 (if t.2 = 0 then ![(0 : K), 0, 1] else ![(0 : K), 0, -1]),
    fun u v => ?_⟩
  funext s a
  simp only [Fintype.sum_prod_type, Finset.sum_apply, Pi.smul_apply, jetCoordProj,
    LinearMap.comp_apply, LinearMap.proj_apply]
  rw [Finset.sum_eq_single s]
  · simp only [Pi.single_eq_same, Fin.sum_univ_two, heisenbergBankBracket, heisenberg3]
    fin_cases a <;> (simp; try ring)
  · intro t _ hts
    simp [Pi.single_eq_of_ne hts.symm]
  · simp

/-- **Part 2.5 (`firstJetBank`)**: On `M` nodes (state-space dimension `3M`):
1. The per-node Heisenberg bracket costs `≤ 2` scalar products, and the per-node cross product
   costs `≤ 6` scalar products;
2. The `M`-node Heisenberg first-jet bank is skew-symmetric and 2-step nilpotent (hence satisfies
   Jacobi), matches `u s 0 * v s 1 - u s 1 * v s 0` in the third component at every node, and has
   separated rank and border rank at most `2M`;
3. The `M`-node cross-product bank (reusing `BracketClassification.casimirs_do_not_force_cost`) is
   skew-symmetric and satisfies Jacobi, matches `u s 0 * v s 1 - u s 1 * v s 0` in the third
   component at every node, and has separated rank and border rank at most `6M`.
Hence single-bracket convergence admits linear-cost `O(M)` Lie-algebra closures. -/
theorem firstJetBank (M : ℕ) :
    Module.finrank ℝ (BracketClassification.RigidBodyBank M ℝ) = 3 * M ∧
    Whole.Separated ℝ (heisenberg3 (K := ℝ)) (Fin 2) ∧
    Whole.Separated ℝ (BracketClassification.cross3 (K := ℝ)) (Fin 6) ∧
    (∀ u v, heisenbergBankBracket M ℝ u v = -heisenbergBankBracket M ℝ v u) ∧
    (∀ u v w, heisenbergBankBracket M ℝ u (heisenbergBankBracket M ℝ v w) = 0) ∧
    (∀ u v (s : Fin M), heisenbergBankBracket M ℝ u v s 2 = u s 0 * v s 1 - u s 1 * v s 0) ∧
    Whole.Separated ℝ (heisenbergBankBracket M ℝ) (Fin (2 * M)) ∧
    bracketRank (heisenbergBankBil M) ≤ 2 * M ∧
    InfiniteWhole.borderRank (bilinearTrilinearLaw (heisenbergBankBil M)) ≤ ((2 * M : ℕ) : ℕ∞) ∧
    (∀ u v (s : Fin M),
      BracketClassification.so3BankBracket M ℝ u v s 2 = u s 0 * v s 1 - u s 1 * v s 0) ∧
    Whole.Separated ℝ (BracketClassification.so3BankBracket M ℝ) (Fin (6 * M)) ∧
    bracketRank (so3BankBil M) ≤ 6 * M ∧
    InfiniteWhole.borderRank (bilinearTrilinearLaw (so3BankBil M)) ≤ ((6 * M : ℕ) : ℕ∞) := by
  have hdim : Module.finrank ℝ (BracketClassification.RigidBodyBank M ℝ) = 3 * M := by
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Nat.mul_comm]
  have hheis_sep : Whole.Separated ℝ (heisenbergBankBracket M ℝ) (Fin (2 * M)) :=
    heisenbergBankBracket_rank_le M ℝ
  have hso3_sep : Whole.Separated ℝ (BracketClassification.so3BankBracket M ℝ) (Fin (6 * M)) :=
    (BracketClassification.casimirs_do_not_force_cost M).2.2.2.1
  have hheis_rk : bracketRank (heisenbergBankBil M) ≤ 2 * M :=
    Nat.sInf_le ⟨Fin (2 * M), inferInstance, Fintype.card_fin _, hheis_sep⟩
  have hso3_rk : bracketRank (so3BankBil M) ≤ 6 * M :=
    Nat.sInf_le ⟨Fin (6 * M), inferInstance, Fintype.card_fin _, hso3_sep⟩
  have hheis_br :
      InfiniteWhole.borderRank (bilinearTrilinearLaw (heisenbergBankBil M)) ≤ ((2 * M : ℕ) : ℕ∞) := by
    simpa [Fintype.card_fin] using
      borderRank_bilinearTrilinearLaw_le_of_separated (B := heisenbergBankBil M) hheis_sep
  have hso3_br :
      InfiniteWhole.borderRank (bilinearTrilinearLaw (so3BankBil M)) ≤ ((6 * M : ℕ) : ℕ∞) := by
    simpa [Fintype.card_fin] using
      borderRank_bilinearTrilinearLaw_le_of_separated (B := so3BankBil M) hso3_sep
  exact ⟨hdim, heisenberg3_rank_le ℝ, cross3_rank_le ℝ,
    heisenbergBankBracket_skew, heisenbergBankBracket_twoStepNilpotent,
    fun u v s => rfl, hheis_sep, hheis_rk, hheis_br,
    fun u v s => rfl, hso3_sep, hso3_rk, hso3_br⟩

/-- Dropping Lie-algebra closure altogether also escapes the `ω / 2` floor: dealiased 2D
Fourier–Galerkin Euler advection has separated rank at most `5` times its output cut
(reusing `Unification.BracketClassification.euler2D_no_excess`). -/
theorem galerkin_escapes_closure_floor (L : ℕ) :
    ∃ n ≤ 5 * Module.finrank ℂ (BracketClassification.euler2DOutputImage L),
      Whole.Separated ℂ (BracketClassification.euler2DAdvect L) (Fin n) :=
  BracketClassification.euler2D_no_excess L

end Counterexamples

end Unification.ClosureRigidity

#print axioms Unification.ClosureRigidity.suBracket_skew
#print axioms Unification.ClosureRigidity.suBracket_jacobi
#print axioms Unification.ClosureRigidity.finrank_skewHermMat
#print axioms Unification.ClosureRigidity.finrank_specialUnitary
#print axioms Unification.ClosureRigidity.bilinearTrilinearLaw_apply
#print axioms Unification.ClosureRigidity.hasRankLe_bilinearTrilinearLaw_of_separated
#print axioms Unification.ClosureRigidity.borderRank_bilinearTrilinearLaw_le_of_separated
#print axioms Unification.ClosureRigidity.isRestriction_matMulLaw_of_bilinear
#print axioms Unification.ClosureRigidity.matMulLaw_isRestriction_of_le
#print axioms Unification.ClosureRigidity.separatedRank_mono
#print axioms Unification.ClosureRigidity.matMulLaw_borderRank_le_separatedRank
#print axioms Unification.ClosureRigidity.matMulLaw_borderRank_lt_top
#print axioms Unification.ClosureRigidity.matMulBorderRank_cast
#print axioms Unification.ClosureRigidity.matMulBorderRank_ge_sq_succ
#print axioms Unification.ClosureRigidity.matMulBorderRank_le_separatedRank
#print axioms Unification.ClosureRigidity.complex_mul_split
#print axioms Unification.ClosureRigidity.suProj_apply_mem
#print axioms Unification.ClosureRigidity.suBracket_eq_suCommOut_mul
#print axioms Unification.ClosureRigidity.su_bracket_separated_upper
#print axioms Unification.ClosureRigidity.su_bracket_rank_le
#print axioms Unification.ClosureRigidity.trace_mul_traceDual
#print axioms Unification.ClosureRigidity.hasRankLe_add
#print axioms Unification.ClosureRigidity.hasBorderRankLe_add
#print axioms Unification.ClosureRigidity.su_bracket_hasBorderRankLe_four_mul
#print axioms Unification.ClosureRigidity.su_bracket_borderRank_le_four_mul
#print axioms Unification.ClosureRigidity.su_bracket_side
#print axioms Unification.ClosureRigidity.sl_bracket_side
#print axioms Unification.ClosureRigidity.side_of_derivedDim
#print axioms Unification.ClosureRigidity.tendsto_log_div_three_div_log_sq_sub_one
#print axioms Unification.ClosureRigidity.tendsto_log_self_div_log_sq_sub_one
#print axioms Unification.ClosureRigidity.closure_cost_exponent
#print axioms Unification.ClosureRigidity.closure_borderRank_exponent
#print axioms Unification.ClosureRigidity.zeitlin_su_attains_bound
#print axioms Unification.ClosureRigidity.paddedBracket_skew
#print axioms Unification.ClosureRigidity.paddedBracket_jacobi
#print axioms Unification.ClosureRigidity.paddedBracket_center_zero
#print axioms Unification.ClosureRigidity.finrank_padded
#print axioms Unification.ClosureRigidity.padded_separated_iff
#print axioms Unification.ClosureRigidity.padded_bracketRank_eq
#print axioms Unification.ClosureRigidity.padded_borderRank_eq
#print axioms Unification.ClosureRigidity.padded
#print axioms Unification.ClosureRigidity.heisenbergBankBracket_skew
#print axioms Unification.ClosureRigidity.heisenbergBankBracket_twoStepNilpotent
#print axioms Unification.ClosureRigidity.heisenbergBankBracket_jacobi
#print axioms Unification.ClosureRigidity.heisenberg3_rank_le
#print axioms Unification.ClosureRigidity.cross3_rank_le
#print axioms Unification.ClosureRigidity.heisenbergBankBracket_rank_le
#print axioms Unification.ClosureRigidity.firstJetBank
#print axioms Unification.ClosureRigidity.galerkin_escapes_closure_floor
