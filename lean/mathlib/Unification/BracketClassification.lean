import Unification.OmegaMoves
import Unification.GalerkinRank

/-!
# Bracket Classification: Density and Irreducibility vs Conservation

This module separates conservation laws and isospectrality from the matrix-multiplication
cost floor of a Lie–Poisson or matrix-commutator vector field:

1. **Casimirs do not force matrix-multiplication cost** (`casimirs_do_not_force_cost`):
   The direct-sum Lie–Poisson system of `N` rigid bodies `(so(3)*)^N` possesses `N`
   functionally independent quadratic Casimirs `C_s(m) = ∑_a m_{s,a}²` (linearly independent
   differentials and surjective onto `(ℝ≥0)^N`), conserved under `[m, J m]` for every
   linear inertia operator `J` (even one coupling all `N` bodies), yet its bracket has
   separated bilinear rank at most `6N` and its quadratic vector field has multiplicative
   complexity at most `6N`.

2. **Three-block staircase restrictions (`p + m + q = N`)**:
   Rectangular `p × m × q` matrix multiplication restricts linearly into the size-`N`
   commutator bracket of:
   - `sl_restricts_matmul`: trace-free matrices `sl(N, K)`;
   - `skew_restricts_matmul`: skew-symmetric matrices `so(N, K)` (covering `ℝ` and `ℂ`);
   - `specialUnitary_restricts_matmul` and `specialUnitary_restricts_real_matmul`:
     skew-Hermitian trace-free matrices `su(N) ⊆ u(N)`;
   - `symplectic_restricts_matmul`: Hamiltonian matrices `sp(2N, K)` via the `gl(N)` Levi
     block `diag(X, -Xᵀ)`.

3. **Double-commutator force (`BFSS` / Yang–Mills matrix mechanics)**
   (`double_commutator_restricts_matmul`, `double_commutator_hermitian_restricts_matmul`,
   `double_commutator_linearized_rank_ge`):
   With fixed background `D = diag(I_p, I_m, 0)`, `X(A) = D + A₁₂`, and `Y(B) = B₂₃`
   (as well as their Hermitian completions `Xᴴ = X`, `Yᴴ = Y`), the `(1, 3)` block of
   `[X, [X, Y]]` is identically `2 • (A * B)`. Because `(X, Y) ↦ [X, [X, Y]]` is cubic
   (degree `(2, 1)`), this gives:
   - a single-evaluation affine restriction of `2 • (A * B)` (supporting an arithmetic-circuit
     non-scalar multiplication lower bound where affine shifts and constants are free); and
   - a homogeneous bilinear restriction of `A * B` (when `2` is invertible) into the
     background-linearized force `B_D(δX, δY) = [D, [δX, δY]] + [δX, [D, δY]]`, bounding
     `Whole.separatedRank` below any separated bilinear decomposition of `B_D`.

4. **Isospectrality alone gives no floor (`toda_rhs_linear_cost`)**:
   The open `N`-site Flaschka–Toda tridiagonal Lax pair `[B(a), L(a, b)] = L(todaRHS(a, b))`
   infinitesimally preserves all power traces `tr(L^k)`, yet both `todaRHS` and the matrix
   commutator `(a, b) ↦ [B(a), L(a, b)]` have `ProductForm` of size `2N` (`quadraticCount ≤ 2N`).

5. **Two-dimensional Fourier–Galerkin Euler (`euler2D_no_excess`, `euler2D_log_rank_div_log_cut`)**:
   Porting `GalerkinRank` from 3D velocity–Leray advection to 2D vorticity–streamfunction
   advection on `[-L, L]²`, dealiased point values on `(3L + 1)²` grid nodes give separated
   rank at most `2(3L + 1)²`, while coordinate-axis shear modes place all `(2L + 1)² - 1`
   nonzero Fourier modes in the output flattening image, yielding `rank ≤ 5 · cut` at every
   cutoff `L` and asymptotic log-ratio `1`.

6. **Nahm vector field (`nahm_gl_restricts_matmul`, `nahm_sl_staircase_restricts_matmul`,
   `nahm_sl_restricts_square_matmul`, `nahm_sl_two_mul_restricts_matmul`,
   `nahm_quadraticCount_bounds`)**:
   The Nahm right-hand side `T_a' = ½ ∑_{b,c} ε_{abc} [T_b, T_c]` on `gl_M / sl_M` triples
   restricts `p × M × q` matrix multiplication on `gl_M`, `p × m × q` multiplication on `sl_M`
   (`p + m + q = M`), and `N × N × N` square multiplication on `sl_M` whenever `2 * N ≤ M`
   (fixing `T_3` to a constant block matrix and reading a block of `T_3' = [T_1, T_2]`),
   giving both one-evaluation and polar restrictions and bounding `Whole.quadraticCount`
   between `½ R(MM ⌊M/2⌋)` and `6 R(MM M)` (forcing multiplicative cost exponent `ω`).
-/

namespace Unification.BracketClassification

open Matrix Whole Finset Filter Topology
open scoped BigOperators Matrix ComplexConjugate

/-! ### Section 1: `(so(3)*)^N` — `N` Independent Casimirs with `O(N)` Bracket Cost -/

section RigidBodyBank

/-- State or covector array for `N` three-dimensional rigid bodies `(so(3)*)^N`. -/
abbrev RigidBodyBank (N : ℕ) (K : Type*) := Fin N → Fin 3 → K

/-- Three-dimensional cross product on `K³`. -/
def cross3 {K : Type*} [CommRing K] (u v : Fin 3 → K) : Fin 3 → K :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

lemma cross3_apply_zero {K : Type*} [CommRing K] (u v : Fin 3 → K) :
    cross3 u v 0 = u 1 * v 2 - u 2 * v 1 := rfl

lemma cross3_apply_one {K : Type*} [CommRing K] (u v : Fin 3 → K) :
    cross3 u v 1 = u 2 * v 0 - u 0 * v 2 := rfl

lemma cross3_apply_two {K : Type*} [CommRing K] (u v : Fin 3 → K) :
    cross3 u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

lemma cross3_antisymm {K : Type*} [CommRing K] (u v : Fin 3 → K) :
    cross3 u v = -cross3 v u := by
  funext j
  fin_cases j <;> simp [cross3] <;> ring

lemma cross3_self {K : Type*} [CommRing K] (u : Fin 3 → K) :
    cross3 u u = 0 := by
  funext j
  fin_cases j <;> simp [cross3] <;> ring

lemma cross3_zero_right {K : Type*} [CommRing K] (u : Fin 3 → K) :
    cross3 u 0 = 0 := by
  funext j
  fin_cases j <;> simp [cross3]

lemma cross3_add_left {K : Type*} [CommRing K] (u u' v : Fin 3 → K) :
    cross3 (u + u') v = cross3 u v + cross3 u' v := by
  funext j
  fin_cases j <;> simp [cross3] <;> ring

lemma cross3_add_right {K : Type*} [CommRing K] (u v v' : Fin 3 → K) :
    cross3 u (v + v') = cross3 u v + cross3 u v' := by
  funext j
  fin_cases j <;> simp [cross3] <;> ring

lemma cross3_neg_left {K : Type*} [CommRing K] (u v : Fin 3 → K) :
    cross3 (-u) v = -cross3 u v := by
  funext j
  fin_cases j <;> simp [cross3] <;> ring

lemma cross3_neg_right {K : Type*} [CommRing K] (u v : Fin 3 → K) :
    cross3 u (-v) = -cross3 u v := by
  funext j
  fin_cases j <;> simp [cross3] <;> ring

lemma cross3_smul_left {K : Type*} [CommRing K] (c : K) (u v : Fin 3 → K) :
    cross3 (c • u) v = c • cross3 u v := by
  funext j
  fin_cases j <;> simp [cross3, Pi.smul_apply, smul_eq_mul] <;> ring

lemma cross3_smul_right {K : Type*} [CommRing K] (c : K) (u v : Fin 3 → K) :
    cross3 u (c • v) = c • cross3 u v := by
  funext j
  fin_cases j <;> simp [cross3, Pi.smul_apply, smul_eq_mul] <;> ring

lemma cross3_sum_right {K : Type*} [CommRing K] {ι : Type*} (s : Finset ι)
    (u : Fin 3 → K) (f : ι → Fin 3 → K) :
    cross3 u (∑ i ∈ s, f i) = ∑ i ∈ s, cross3 u (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty, cross3_zero_right]
  | cons a s ha ih => simp only [Finset.sum_cons, cross3_add_right, ih]

/-- Direct-sum `(so(3))^N` Lie bracket on `RigidBodyBank N K`. -/
def so3BankBracket (N : ℕ) (K : Type*) [CommRing K]
    (u v : RigidBodyBank N K) : RigidBodyBank N K :=
  fun s => cross3 (u s) (v s)

/-- Skew-symmetry of the `(so(3))^N` bracket. -/
theorem so3BankBracket_skew {N : ℕ} {K : Type*} [CommRing K]
    (u v : RigidBodyBank N K) :
    so3BankBracket N K u v = -so3BankBracket N K v u := by
  funext s a
  fin_cases a <;> simp [so3BankBracket, cross3] <;> ring

/-- Jacobi identity for the `(so(3))^N` bracket. -/
theorem so3BankBracket_jacobi {N : ℕ} {K : Type*} [CommRing K]
    (u v w : RigidBodyBank N K) :
    so3BankBracket N K u (so3BankBracket N K v w) +
      so3BankBracket N K v (so3BankBracket N K w u) +
      so3BankBracket N K w (so3BankBracket N K u v) = 0 := by
  funext s a
  fin_cases a <;> simp [so3BankBracket, cross3] <;> ring

/-- The `s`-th quadratic Casimir `|m_s|² = m_{s,0}² + m_{s,1}² + m_{s,2}²`. -/
def rigidBodyCasimir {N : ℕ} {K : Type*} [CommRing K]
    (s : Fin N) (m : RigidBodyBank N K) : K :=
  m s 0 ^ 2 + m s 1 ^ 2 + m s 2 ^ 2

/-- Vector of all `N` quadratic Casimirs. -/
def rigidBodyCasimirVec (N : ℕ) (K : Type*) [CommRing K]
    (m : RigidBodyBank N K) : Fin N → K :=
  fun s => rigidBodyCasimir s m

/-- Linearized differential `dC_s|_m(δm) = 2 ∑_a m_{s,a} δm_{s,a}` of the `s`-th Casimir. -/
def rigidBodyCasimirDiff {N : ℕ} {K : Type*} [CommRing K]
    (s : Fin N) (m : RigidBodyBank N K) : RigidBodyBank N K →ₗ[K] K where
  toFun dm := 2 * (m s 0 * dm s 0 + m s 1 * dm s 1 + m s 2 * dm s 2)
  map_add' x y := by simp; ring
  map_smul' c x := by simp; ring

/-- Exact polynomial Taylor expansion confirming `rigidBodyCasimirDiff` is the Fréchet
differential of `rigidBodyCasimir`. -/
theorem rigidBodyCasimir_taylor {N : ℕ} {K : Type*} [CommRing K]
    (s : Fin N) (m dm : RigidBodyBank N K) :
    rigidBodyCasimir s (m + dm) =
      rigidBodyCasimir s m + rigidBodyCasimirDiff s m dm + rigidBodyCasimir s dm := by
  simp [rigidBodyCasimir, rigidBodyCasimirDiff]
  ring

/-- Every `rigidBodyCasimir s` has zero Lie–Poisson directional derivative along
`[m, g]_{(so(3)*)^N}` for every covector `g` (in particular for `g = J m` for any
linear inertia operator `J`, even one coupling different bodies). -/
theorem rigidBodyCasimir_poisson_zero {N : ℕ} {K : Type*} [CommRing K]
    (s : Fin N) (m g : RigidBodyBank N K) :
    rigidBodyCasimirDiff s m (so3BankBracket N K m g) = 0 := by
  simp [rigidBodyCasimirDiff, so3BankBracket, cross3]
  ring

/-- Regular basepoint `m₀` with `(1, 0, 0)` on each body. -/
def rigidBodyBasepoint (N : ℕ) (K : Type*) [CommRing K] : RigidBodyBank N K :=
  fun _ => ![1, 0, 0]

/-- Over any characteristic-zero field, the `N` Casimir differentials at `rigidBodyBasepoint`
are linearly independent. -/
theorem rigidBodyCasimirDiff_linearIndependent (N : ℕ) {K : Type*} [Field K] [CharZero K] :
    LinearIndependent K (fun s : Fin N => rigidBodyCasimirDiff s (rigidBodyBasepoint N K)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc s
  have eval := congrArg (fun f : RigidBodyBank N K →ₗ[K] K =>
    f (Pi.single s (![1, 0, 0] : Fin 3 → K))) hc
  have v0 : (![1, 0, 0] : Fin 3 → K) 0 = 1 := rfl
  have v1 : (![1, 0, 0] : Fin 3 → K) 1 = 0 := rfl
  have v2 : (![1, 0, 0] : Fin 3 → K) 2 = 0 := rfl
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply,
    rigidBodyCasimirDiff, rigidBodyBasepoint, LinearMap.coe_mk, AddHom.coe_mk,
    v0, v1, v2, smul_eq_mul] at eval
  rw [Finset.sum_eq_single s] at eval
  · simp only [Pi.single_eq_same, v0, v1, v2] at eval
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    have hc0 : c s * 2 = 0 := by linear_combination eval
    exact (mul_eq_zero.mp hc0).resolve_right h2
  · intro t _ hts
    simp [Pi.single_eq_of_ne hts]
  · simp

/-- Over `ℝ`, the `N` Casimirs map surjectively onto the full nonnegative orthant `(ℝ≥0)^N`,
so all `N` Casimir values can be prescribed independently. -/
theorem rigidBodyCasimirVec_surjective_nonneg (N : ℕ) (c : Fin N → ℝ)
    (hc : ∀ s, 0 ≤ c s) :
    ∃ m : RigidBodyBank N ℝ, rigidBodyCasimirVec N ℝ m = c := by
  refine ⟨fun s => ![Real.sqrt (c s), 0, 0], ?_⟩
  funext s
  simp [rigidBodyCasimirVec, rigidBodyCasimir, Real.sq_sqrt (hc s)]

private def bodyCoordProj (N : ℕ) (K : Type*) [CommRing K]
    (s : Fin N) (a : Fin 3) : RigidBodyBank N K →ₗ[K] K :=
  (LinearMap.proj a : (Fin 3 → K) →ₗ[K] K).comp
    (LinearMap.proj s : RigidBodyBank N K →ₗ[K] (Fin 3 → K))

private def crossLeftIdx : Fin 6 → Fin 3 := ![1, 2, 2, 0, 0, 1]
private def crossRightIdx : Fin 6 → Fin 3 := ![2, 1, 0, 2, 1, 0]
private def crossOutVec {K : Type*} [CommRing K] : Fin 6 → Fin 3 → K
  | ⟨0, _⟩ => ![1, 0, 0]
  | ⟨1, _⟩ => ![-1, 0, 0]
  | ⟨2, _⟩ => ![0, 1, 0]
  | ⟨3, _⟩ => ![0, -1, 0]
  | ⟨4, _⟩ => ![0, 0, 1]
  | ⟨5, _⟩ => ![0, 0, -1]

/-- The `(so(3))^N` bracket is computed by `6N` separated scalar multiplications. -/
theorem so3BankBracket_rank_le (N : ℕ) (K : Type*) [CommRing K] :
    Whole.Separated K (so3BankBracket N K) (Fin (6 * N)) := by
  classical
  have hcard : Fintype.card (Fin N × Fin 6) = 6 * N := by
    simp [Fintype.card_prod, Nat.mul_comm]
  refine Whole.separated_reindex K ((Fintype.equivFin _).trans (finCongr hcard)) ?_
  refine ⟨fun t => bodyCoordProj N K t.1 (crossLeftIdx t.2),
    fun t => bodyCoordProj N K t.1 (crossRightIdx t.2),
    fun t => Pi.single t.1 (crossOutVec t.2), ?_⟩
  intro u v
  funext s a
  simp only [Fintype.sum_prod_type, Finset.sum_apply, Pi.smul_apply, bodyCoordProj,
    LinearMap.comp_apply, LinearMap.proj_apply]
  rw [Finset.sum_eq_single s]
  · simp only [Pi.single_eq_same, Fin.sum_univ_six, crossLeftIdx, crossRightIdx,
      crossOutVec, smul_eq_mul, so3BankBracket, cross3]
    fin_cases a <;> simp <;> ring
  · intro t _ hts
    simp [Pi.single_eq_of_ne hts.symm]
  · simp

/-- Any quadratic Lie–Poisson vector field `m ↦ [m, J m]_{(so(3)*)^N}` (even for a dense
coupled inertia operator `J`) is computed by at most `6N` products of linear forms. -/
theorem so3BankField_productForm (N : ℕ) (K : Type*) [CommRing K]
    (J : RigidBodyBank N K →ₗ[K] RigidBodyBank N K) :
    Whole.ProductForm K (fun m => so3BankBracket N K m (J m)) (Fin (6 * N)) := by
  obtain ⟨u, v, w, h⟩ := so3BankBracket_rank_le N K
  exact ⟨u, fun i => (v i).comp J, w, fun m => h m (J m)⟩

/-- **Casimirs do not force matrix-multiplication cost.**
On `(so(3)*)^N` over `ℝ`:
1. All `N` quadratic Casimirs `|m_s|²` have vanishing Lie–Poisson bracket with every state/covector;
2. Their differentials at `rigidBodyBasepoint` are linearly independent and the Casimir map
   surjects onto `(ℝ≥0)^N`;
3. Yet the bracket has separated bilinear rank `≤ 6N`, and for every linear inertia operator `J`
   the Lie–Poisson vector field `m ↦ [m, J m]` has `quadraticCount ≤ 6N`. -/
theorem casimirs_do_not_force_cost (N : ℕ) :
    (∀ (s : Fin N) (m g : RigidBodyBank N ℝ),
      rigidBodyCasimirDiff s m (so3BankBracket N ℝ m g) = 0) ∧
    LinearIndependent ℝ (fun s : Fin N => rigidBodyCasimirDiff s (rigidBodyBasepoint N ℝ)) ∧
    (∀ c : Fin N → ℝ, (∀ s, 0 ≤ c s) →
      ∃ m : RigidBodyBank N ℝ, rigidBodyCasimirVec N ℝ m = c) ∧
    Whole.Separated ℝ (so3BankBracket N ℝ) (Fin (6 * N)) ∧
    (∀ J : RigidBodyBank N ℝ →ₗ[ℝ] RigidBodyBank N ℝ,
      Whole.quadraticCount ℝ (fun m => so3BankBracket N ℝ m (J m)) ≤ 6 * N) := by
  refine ⟨fun s m g => rigidBodyCasimir_poisson_zero s m g,
    rigidBodyCasimirDiff_linearIndependent N,
    rigidBodyCasimirVec_surjective_nonneg N,
    so3BankBracket_rank_le N ℝ, fun J => ?_⟩
  apply Nat.sInf_le
  exact ⟨Fin (6 * N), inferInstance, Fintype.card_fin _, so3BankField_productForm N ℝ J⟩

end RigidBodyBank

/-! ### Section 2: Three-Block Staircase Restrictions (`sl`, `so`, `u`/`su`, `sp`) -/

section Staircase

/-- First block indices `0 .. p-1` inside `Fin N` when `p + m + q = N`. -/
def staircaseI₁ {p m q N : ℕ} (hN : p + m + q = N) : Fin p ↪ Fin N :=
  ⟨fun i => ⟨i.val, by omega⟩, fun i j h => by
    have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext hv⟩

/-- Second block indices `p .. p+m-1` inside `Fin N` when `p + m + q = N`. -/
def staircaseI₂ {p m q N : ℕ} (hN : p + m + q = N) : Fin m ↪ Fin N :=
  ⟨fun j => ⟨p + j.val, by omega⟩, fun i j h => by
    have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)⟩

/-- Third block indices `p+m .. p+m+q-1` inside `Fin N` when `p + m + q = N`. -/
def staircaseI₃ {p m q N : ℕ} (hN : p + m + q = N) : Fin q ↪ Fin N :=
  ⟨fun k => ⟨p + m + k.val, by omega⟩, fun i j h => by
    have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)⟩

private lemma staircase_apart₁₂ {p m q N : ℕ} (hN : p + m + q = N)
    (i : Fin p) (j : Fin m) : staircaseI₁ hN i ≠ staircaseI₂ hN j := by
  intro h
  have hv := congrArg Fin.val h
  change i.val = p + j.val at hv
  have := i.isLt
  omega

private lemma staircase_apart₂₃ {p m q N : ℕ} (hN : p + m + q = N)
    (j : Fin m) (k : Fin q) : staircaseI₂ hN j ≠ staircaseI₃ hN k := by
  intro h
  have hv := congrArg Fin.val h
  change p + j.val = p + m + k.val at hv
  have := j.isLt
  omega

private lemma staircase_apart₁₃ {p m q N : ℕ} (hN : p + m + q = N)
    (i : Fin p) (k : Fin q) : staircaseI₁ hN i ≠ staircaseI₃ hN k := by
  intro h
  have hv := congrArg Fin.val h
  change i.val = p + m + k.val at hv
  have := i.isLt
  omega

private lemma selector_self {K : Type*} [CommRing K] {N r : ℕ} (I : Fin r ↪ Fin N) :
    rowSelector (R := K) I * (rowSelector (R := K) I)ᵀ = 1 := by
  ext i j
  rw [selected_rows]
  simp [rowSelector, I.injective.eq_iff, Matrix.one_apply, eq_comm]

private lemma selector_orth {K : Type*} [CommRing K] {N r s : ℕ}
    (I : Fin r → Fin N) (J : Fin s → Fin N) (apart : ∀ i j, I i ≠ J j) :
    rowSelector (R := K) I * (rowSelector (R := K) J)ᵀ = 0 := by
  ext i j
  rw [selected_rows]
  simp [rowSelector, (apart i j).symm]

private lemma offDiagBlock_diag_zero {K : Type*} [CommRing K] {N r s : ℕ}
    (I : Fin r → Fin N) (J : Fin s → Fin N) (apart : ∀ i j, I i ≠ J j)
    (A : Matrix (Fin r) (Fin s) K) (k : Fin N) :
    ((rowSelector (R := K) I)ᵀ * A * rowSelector (R := K) J) k k = 0 := by
  simp only [Matrix.mul_apply, transpose_apply, rowSelector, of_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : J j = k
  · subst hj
    simp [apart _ j]
  · simp [hj]

private lemma offDiagBlock_trace_zero {K : Type*} [CommRing K] {N r s : ℕ}
    (I : Fin r → Fin N) (J : Fin s → Fin N) (apart : ∀ i j, I i ≠ J j)
    (A : Matrix (Fin r) (Fin s) K) :
    Matrix.trace ((rowSelector (R := K) I)ᵀ * A * rowSelector (R := K) J) = 0 := by
  simp [Matrix.trace, Matrix.diag, offDiagBlock_diag_zero I J apart A]

/-- Three-block staircase restriction of `p × m × q` matrix multiplication into the
trace-free Lie algebra `sl(N, K)` (`p + m + q = N`). -/
theorem sl_restricts_matmul {K : Type*} [CommRing K] {p m q N : ℕ}
    (hN : p + m + q = N) :
    ∃ (L : Matrix (Fin p) (Fin m) K →ₗ[K] Square N K)
      (R : Matrix (Fin m) (Fin q) K →ₗ[K] Square N K)
      (D : Square N K →ₗ[K] Matrix (Fin p) (Fin q) K),
      (∀ A, Matrix.trace (L A) = 0) ∧
      (∀ B, Matrix.trace (R B) = 0) ∧
      (∀ A B, D (L A * R B - R B * L A) = A * B) := by
  let U₁ := rowSelector (R := K) (staircaseI₁ hN)
  let U₂ := rowSelector (R := K) (staircaseI₂ hN)
  let U₃ := rowSelector (R := K) (staircaseI₃ hN)
  have h11 : U₁ * U₁ᵀ = 1 := selector_self (staircaseI₁ hN)
  have h22 : U₂ * U₂ᵀ = 1 := selector_self (staircaseI₂ hN)
  have h33 : U₃ * U₃ᵀ = 1 := selector_self (staircaseI₃ hN)
  have h12 : U₁ * U₂ᵀ = 0 := selector_orth _ _ (staircase_apart₁₂ hN)
  refine ⟨
    { toFun := fun A => U₁ᵀ * A * U₂
      map_add' := by intros; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := by intros; simp },
    { toFun := fun B => U₂ᵀ * B * U₃
      map_add' := by intros; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := by intros; simp },
    { toFun := fun C => U₁ * C * U₃ᵀ
      map_add' := by intros; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := by intros; simp },
    fun A => offDiagBlock_trace_zero _ _ (staircase_apart₁₂ hN) A,
    fun B => offDiagBlock_trace_zero _ _ (staircase_apart₂₃ hN) B,
    fun A B => ?_⟩
  change U₁ * ((U₁ᵀ * A * U₂) * (U₂ᵀ * B * U₃) - (U₂ᵀ * B * U₃) * (U₁ᵀ * A * U₂)) * U₃ᵀ = A * B
  have hfwd : U₁ * ((U₁ᵀ * A * U₂) * (U₂ᵀ * B * U₃)) * U₃ᵀ = A * B := by
    calc
      _ = (U₁ * U₁ᵀ) * A * (U₂ * U₂ᵀ) * B * (U₃ * U₃ᵀ) := by simp only [Matrix.mul_assoc]
      _ = A * B := by simp [h11, h22, h33]
  have hrev : U₁ * ((U₂ᵀ * B * U₃) * (U₁ᵀ * A * U₂)) * U₃ᵀ = 0 := by
    calc
      _ = (U₁ * U₂ᵀ) * B * U₃ * U₁ᵀ * A * U₂ * U₃ᵀ := by simp only [Matrix.mul_assoc]
      _ = 0 := by simp [h12]
  rw [Matrix.mul_sub, Matrix.sub_mul, hfwd, hrev, sub_zero]

/-- **Three-block staircase restriction for `so(N, K)`** (covering both `so(N, ℝ)` and
`so(N, ℂ)`): placing `A` in block `(1, 2)`, `-Aᵀ` in `(2, 1)`, `B` in `(2, 3)`, and
`-Bᵀ` in `(3, 2)` yields skew-symmetric `N × N` matrices whose commutator has `(1, 3)`
block equal to `A * B`. -/
theorem skew_restricts_matmul {K : Type*} [CommRing K] {p m q N : ℕ}
    (hN : p + m + q = N) :
    ∃ (L : Matrix (Fin p) (Fin m) K →ₗ[K] Square N K)
      (R : Matrix (Fin m) (Fin q) K →ₗ[K] Square N K)
      (D : Square N K →ₗ[K] Matrix (Fin p) (Fin q) K),
      (∀ A, (L A)ᵀ = -L A) ∧
      (∀ B, (R B)ᵀ = -R B) ∧
      (∀ A B, D (L A * R B - R B * L A) = A * B) := by
  let U₁ := rowSelector (R := K) (staircaseI₁ hN)
  let U₂ := rowSelector (R := K) (staircaseI₂ hN)
  let U₃ := rowSelector (R := K) (staircaseI₃ hN)
  have h11 : U₁ * U₁ᵀ = 1 := selector_self (staircaseI₁ hN)
  have h22 : U₂ * U₂ᵀ = 1 := selector_self (staircaseI₂ hN)
  have h33 : U₃ * U₃ᵀ = 1 := selector_self (staircaseI₃ hN)
  have h12 : U₁ * U₂ᵀ = 0 := selector_orth _ _ (staircase_apart₁₂ hN)
  have h13 : U₁ * U₃ᵀ = 0 := selector_orth _ _ (staircase_apart₁₃ hN)
  have h23 : U₂ * U₃ᵀ = 0 := selector_orth _ _ (staircase_apart₂₃ hN)
  refine ⟨
    { toFun := fun A => U₁ᵀ * A * U₂ - U₂ᵀ * Aᵀ * U₁
      map_add' := by intros; simp [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := by intros; simp [smul_sub] },
    { toFun := fun B => U₂ᵀ * B * U₃ - U₃ᵀ * Bᵀ * U₂
      map_add' := by intros; simp [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := by intros; simp [smul_sub] },
    { toFun := fun C => U₁ * C * U₃ᵀ
      map_add' := by intros; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := by intros; simp },
    fun A => by simp [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.mul_assoc],
    fun B => by simp [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.mul_assoc],
    fun A B => ?_⟩
  let X := U₁ᵀ * A * U₂ - U₂ᵀ * Aᵀ * U₁
  let Y := U₂ᵀ * B * U₃ - U₃ᵀ * Bᵀ * U₂
  change U₁ * (X * Y - Y * X) * U₃ᵀ = A * B
  have hU₁X : U₁ * X = A * U₂ := by
    calc
      U₁ * X = (U₁ * U₁ᵀ) * A * U₂ - (U₁ * U₂ᵀ) * Aᵀ * U₁ := by
        dsimp [X]; rw [Matrix.mul_sub]; simp only [Matrix.mul_assoc]
      _ = A * U₂ := by simp [h11, h12]
  have hYU₃ : Y * U₃ᵀ = U₂ᵀ * B := by
    calc
      Y * U₃ᵀ = U₂ᵀ * B * (U₃ * U₃ᵀ) - U₃ᵀ * Bᵀ * (U₂ * U₃ᵀ) := by
        dsimp [Y]; rw [Matrix.sub_mul]; simp only [Matrix.mul_assoc]
      _ = U₂ᵀ * B := by simp [h33, h23]
  have hU₁Y : U₁ * Y = 0 := by
    calc
      U₁ * Y = (U₁ * U₂ᵀ) * B * U₃ - (U₁ * U₃ᵀ) * Bᵀ * U₂ := by
        dsimp [Y]; rw [Matrix.mul_sub]; simp only [Matrix.mul_assoc]
      _ = 0 := by simp [h12, h13]
  calc
    U₁ * (X * Y - Y * X) * U₃ᵀ
        = (U₁ * X) * (Y * U₃ᵀ) - (U₁ * Y) * X * U₃ᵀ := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
          simp only [Matrix.mul_assoc]
    _ = A * (U₂ * U₂ᵀ) * B := by
          rw [hU₁X, hYU₃, hU₁Y]
          simp [Matrix.mul_assoc]
    _ = A * B := by simp [h22]

private lemma selector_conjTranspose {N r : ℕ} (I : Fin r → Fin N) :
    (rowSelector (R := ℂ) I)ᴴ = (rowSelector (R := ℂ) I)ᵀ := by
  ext k i
  simp [rowSelector, conjTranspose_apply]

private lemma selector_transpose_conjTranspose {N r : ℕ} (I : Fin r → Fin N) :
    ((rowSelector (R := ℂ) I)ᵀ)ᴴ = rowSelector (R := ℂ) I := by
  ext i k
  simp [rowSelector, conjTranspose_apply]

/-- **Three-block staircase restriction for `su(N)` and `u(N)`** (as real Lie algebras,
hence using `ℝ`-linear maps): placing a complex matrix `A` in block `(1, 2)` with `-Aᴴ`
in `(2, 1)`, and `B` in `(2, 3)` with `-Bᴴ` in `(3, 2)`, produces skew-Hermitian
trace-free matrices (`Xᴴ = -X` and `tr X = 0`, so `X ∈ su(N) ⊆ u(N)`) whose commutator
has `(1, 3)` block equal to `A * B`. -/
theorem specialUnitary_restricts_matmul {p m q N : ℕ} (hN : p + m + q = N) :
    ∃ (L : Matrix (Fin p) (Fin m) ℂ →ₗ[ℝ] Square N ℂ)
      (R : Matrix (Fin m) (Fin q) ℂ →ₗ[ℝ] Square N ℂ)
      (D : Square N ℂ →ₗ[ℝ] Matrix (Fin p) (Fin q) ℂ),
      (∀ A, (L A)ᴴ = -L A ∧ Matrix.trace (L A) = 0) ∧
      (∀ B, (R B)ᴴ = -R B ∧ Matrix.trace (R B) = 0) ∧
      (∀ A B, D (L A * R B - R B * L A) = A * B) := by
  let U₁ := rowSelector (R := ℂ) (staircaseI₁ hN)
  let U₂ := rowSelector (R := ℂ) (staircaseI₂ hN)
  let U₃ := rowSelector (R := ℂ) (staircaseI₃ hN)
  have h11 : U₁ * U₁ᵀ = 1 := selector_self (staircaseI₁ hN)
  have h22 : U₂ * U₂ᵀ = 1 := selector_self (staircaseI₂ hN)
  have h33 : U₃ * U₃ᵀ = 1 := selector_self (staircaseI₃ hN)
  have h12 : U₁ * U₂ᵀ = 0 := selector_orth _ _ (staircase_apart₁₂ hN)
  have h13 : U₁ * U₃ᵀ = 0 := selector_orth _ _ (staircase_apart₁₃ hN)
  have h23 : U₂ * U₃ᵀ = 0 := selector_orth _ _ (staircase_apart₂₃ hN)
  refine ⟨
    { toFun := fun A => U₁ᵀ * A * U₂ - U₂ᵀ * Aᴴ * U₁
      map_add' := by intros; simp [Matrix.mul_add, Matrix.add_mul, conjTranspose_add]; abel
      map_smul' := fun c A => by simp [Matrix.mul_smul, Matrix.smul_mul, smul_sub] },
    { toFun := fun B => U₂ᵀ * B * U₃ - U₃ᵀ * Bᴴ * U₂
      map_add' := by intros; simp [Matrix.mul_add, Matrix.add_mul, conjTranspose_add]; abel
      map_smul' := fun c B => by simp [Matrix.mul_smul, Matrix.smul_mul, smul_sub] },
    { toFun := fun C => U₁ * C * U₃ᵀ
      map_add' := by intros; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c C => by simp [Matrix.mul_smul, Matrix.smul_mul] },
    fun A => ⟨?_, ?_⟩,
    fun B => ⟨?_, ?_⟩,
    fun A B => ?_⟩
  · dsimp [U₁, U₂]
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      selector_conjTranspose (staircaseI₂ hN), selector_transpose_conjTranspose (staircaseI₁ hN),
      selector_conjTranspose (staircaseI₁ hN), selector_transpose_conjTranspose (staircaseI₂ hN)]
    simp [Matrix.mul_assoc]
  · dsimp [U₁, U₂]
    rw [Matrix.trace_sub,
      offDiagBlock_trace_zero _ _ (staircase_apart₁₂ hN) A,
      offDiagBlock_trace_zero _ _ (fun j i h => staircase_apart₁₂ hN i j h.symm) Aᴴ, sub_zero]
  · dsimp [U₂, U₃]
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      selector_conjTranspose (staircaseI₃ hN), selector_transpose_conjTranspose (staircaseI₂ hN),
      selector_conjTranspose (staircaseI₂ hN), selector_transpose_conjTranspose (staircaseI₃ hN)]
    simp [Matrix.mul_assoc]
  · dsimp [U₂, U₃]
    rw [Matrix.trace_sub,
      offDiagBlock_trace_zero _ _ (staircase_apart₂₃ hN) B,
      offDiagBlock_trace_zero _ _ (fun k j h => staircase_apart₂₃ hN j k h.symm) Bᴴ, sub_zero]
  · let X := U₁ᵀ * A * U₂ - U₂ᵀ * Aᴴ * U₁
    let Y := U₂ᵀ * B * U₃ - U₃ᵀ * Bᴴ * U₂
    change U₁ * (X * Y - Y * X) * U₃ᵀ = A * B
    have hU₁X : U₁ * X = A * U₂ := by
      calc
        U₁ * X = (U₁ * U₁ᵀ) * A * U₂ - (U₁ * U₂ᵀ) * Aᴴ * U₁ := by
          dsimp [X]; rw [Matrix.mul_sub]; simp only [Matrix.mul_assoc]
        _ = A * U₂ := by simp [h11, h12]
    have hYU₃ : Y * U₃ᵀ = U₂ᵀ * B := by
      calc
        Y * U₃ᵀ = U₂ᵀ * B * (U₃ * U₃ᵀ) - U₃ᵀ * Bᴴ * (U₂ * U₃ᵀ) := by
          dsimp [Y]; rw [Matrix.sub_mul]; simp only [Matrix.mul_assoc]
        _ = U₂ᵀ * B := by simp [h33, h23]
    have hU₁Y : U₁ * Y = 0 := by
      calc
        U₁ * Y = (U₁ * U₂ᵀ) * B * U₃ - (U₁ * U₃ᵀ) * Bᴴ * U₂ := by
          dsimp [Y]; rw [Matrix.mul_sub]; simp only [Matrix.mul_assoc]
        _ = 0 := by simp [h12, h13]
    calc
      U₁ * (X * Y - Y * X) * U₃ᵀ
          = (U₁ * X) * (Y * U₃ᵀ) - (U₁ * Y) * X * U₃ᵀ := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
            simp only [Matrix.mul_assoc]
      _ = A * (U₂ * U₂ᵀ) * B := by
            rw [hU₁X, hYU₃, hU₁Y]
            simp [Matrix.mul_assoc]
      _ = A * B := by simp [h22]

/-- Real-matrix specialization of `specialUnitary_restricts_matmul`: real `p × m × q`
matrix multiplication is an `ℝ`-linear restriction of the commutator on `su(N) ⊆ u(N)`. -/
theorem specialUnitary_restricts_real_matmul {p m q N : ℕ} (hN : p + m + q = N) :
    ∃ (L : Matrix (Fin p) (Fin m) ℝ →ₗ[ℝ] Square N ℂ)
      (R : Matrix (Fin m) (Fin q) ℝ →ₗ[ℝ] Square N ℂ)
      (D : Square N ℂ →ₗ[ℝ] Matrix (Fin p) (Fin q) ℝ),
      (∀ A, (L A)ᴴ = -L A ∧ Matrix.trace (L A) = 0) ∧
      (∀ B, (R B)ᴴ = -R B ∧ Matrix.trace (R B) = 0) ∧
      (∀ A B, D (L A * R B - R B * L A) = A * B) := by
  obtain ⟨Lc, Rc, Dc, hL, hR, hmul⟩ := specialUnitary_restricts_matmul hN
  let ofRealMat (r s : ℕ) : Matrix (Fin r) (Fin s) ℝ →ₗ[ℝ] Matrix (Fin r) (Fin s) ℂ :=
    { toFun := fun M => M.map Complex.ofRealHom
      map_add' := fun M P => by ext; simp
      map_smul' := fun c M => by ext; simp [Complex.real_smul] }
  let reMat : Matrix (Fin p) (Fin q) ℂ →ₗ[ℝ] Matrix (Fin p) (Fin q) ℝ :=
    { toFun := fun M => M.map Complex.re
      map_add' := fun M P => by ext; simp
      map_smul' := fun c M => by ext; simp [Complex.real_smul] }
  refine ⟨Lc.comp (ofRealMat p m), Rc.comp (ofRealMat m q), reMat.comp Dc,
    fun A => hL _, fun B => hR _, fun A B => ?_⟩
  simp only [LinearMap.comp_apply]
  rw [hmul]
  ext i k
  simp [reMat, ofRealMat, Matrix.mul_apply, Complex.re_sum]

/-- Canonical `2N × 2N` Darboux symplectic form `J = [0, I; -I, 0]` transported to `Fin (2 * N)`. -/
def symplecticJ (N : ℕ) (K : Type*) [CommRing K] : Square (2 * N) K :=
  let e : Fin N ⊕ Fin N ≃ Fin (2 * N) := finSumFinEquiv.trans (finCongr (two_mul N).symm)
  (fromBlocks (0 : Square N K) 1 (-1) 0).submatrix e.symm e.symm

/-- **Three-block staircase restriction for `sp(2N, K)`**: embedding the `N × N` staircase
into the `gl(N)` Levi subalgebra `diag(X, -Xᵀ) ⊆ sp(2N, K)` gives Hamiltonian `2N × 2N`
matrices (`Mᵀ J + J M = 0`) whose commutator restricts linearly to `p × m × q` matrix
multiplication (`p + m + q = N`). -/
theorem symplectic_restricts_matmul {K : Type*} [CommRing K] {p m q N : ℕ}
    (hN : p + m + q = N) :
    ∃ (L : Matrix (Fin p) (Fin m) K →ₗ[K] Square (2 * N) K)
      (R : Matrix (Fin m) (Fin q) K →ₗ[K] Square (2 * N) K)
      (D : Square (2 * N) K →ₗ[K] Matrix (Fin p) (Fin q) K),
      (∀ A, (L A)ᵀ * symplecticJ N K + symplecticJ N K * L A = 0) ∧
      (∀ B, (R B)ᵀ * symplecticJ N K + symplecticJ N K * R B = 0) ∧
      (∀ A B, D (L A * R B - R B * L A) = A * B) := by
  obtain ⟨L₀, R₀, D₀, _, _, hmul₀⟩ := sl_restricts_matmul (K := K) hN
  let e : Fin N ⊕ Fin N ≃ Fin (2 * N) := finSumFinEquiv.trans (finCongr (two_mul N).symm)
  let levi : Square N K →ₗ[K] Square (2 * N) K :=
    { toFun := fun X => (fromBlocks X 0 0 (-Xᵀ)).submatrix e.symm e.symm
      map_add' := fun X Y => by
        ext i j; simp only [submatrix_apply, Matrix.add_apply]
        cases e.symm i <;> cases e.symm j <;> simp [add_comm]
      map_smul' := fun c X => by
        ext i j; simp only [submatrix_apply, Matrix.smul_apply]
        cases e.symm i <;> cases e.symm j <;> simp }
  let topLeft : Square (2 * N) K →ₗ[K] Square N K :=
    { toFun := fun M => (M.submatrix e e).toBlocks₁₁
      map_add' := fun M P => by ext i j; rfl
      map_smul' := fun c M => by ext i j; rfl }
  have hlevi_sp (X : Square N K) :
      (levi X)ᵀ * symplecticJ N K + symplecticJ N K * levi X = 0 := by
    have hblk : (fromBlocks X (0 : Square N K) 0 (-Xᵀ))ᵀ * fromBlocks 0 1 (-1) 0 +
        fromBlocks (0 : Square N K) 1 (-1) 0 * fromBlocks X 0 0 (-Xᵀ) = 0 := by
      simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add]
    change ((fromBlocks X (0 : Square N K) 0 (-Xᵀ))ᵀ).submatrix e.symm e.symm *
        (fromBlocks (0 : Square N K) 1 (-1) 0).submatrix e.symm e.symm +
      (fromBlocks (0 : Square N K) 1 (-1) 0).submatrix e.symm e.symm *
        (fromBlocks X (0 : Square N K) 0 (-Xᵀ)).submatrix e.symm e.symm = 0
    rw [Matrix.submatrix_mul_equiv _ _ e.symm e.symm e.symm,
      Matrix.submatrix_mul_equiv _ _ e.symm e.symm e.symm]
    ext i j
    exact congrFun (congrFun hblk (e.symm i)) (e.symm j)
  have hlevi_comm (X Y : Square N K) :
      topLeft (levi X * levi Y - levi Y * levi X) = X * Y - Y * X := by
    change (((fromBlocks X (0 : Square N K) 0 (-Xᵀ)).submatrix e.symm e.symm *
        (fromBlocks Y (0 : Square N K) 0 (-Yᵀ)).submatrix e.symm e.symm -
      (fromBlocks Y (0 : Square N K) 0 (-Yᵀ)).submatrix e.symm e.symm *
        (fromBlocks X (0 : Square N K) 0 (-Xᵀ)).submatrix e.symm e.symm).submatrix e e).toBlocks₁₁ =
      X * Y - Y * X
    rw [Matrix.submatrix_mul_equiv _ _ e.symm e.symm e.symm,
      Matrix.submatrix_mul_equiv _ _ e.symm e.symm e.symm]
    ext i j
    simp [fromBlocks_multiply, toBlocks₁₁]
  refine ⟨levi.comp L₀, levi.comp R₀, D₀.comp topLeft,
    fun A => hlevi_sp (L₀ A), fun B => hlevi_sp (R₀ B), fun A B => ?_⟩
  simp only [LinearMap.comp_apply]
  rw [hlevi_comm, hmul₀]

end Staircase

/-! ### Section 3: Double-Commutator Force (`BFSS` / Yang–Mills Matrix Mechanics) -/

section DoubleCommutator

/-- Double commutator `[X, [X, Y]] = X(XY - YX) - (XY - YX)X`, the single-channel
Yang–Mills / BFSS bosonic interaction force. -/
def doubleCommutator {N : ℕ} {K : Type*} [CommRing K] (X Y : Square N K) : Square N K :=
  X * (X * Y - Y * X) - (X * Y - Y * X) * X

/-- Background brane diagonal `D = diag(I_p, I_m, 0)` in `Square N K` (`p + m + q = N`). -/
def bfssBackground {p m q N : ℕ} (K : Type*) [CommRing K] (hN : p + m + q = N) : Square N K :=
  let U₁ := rowSelector (R := K) (staircaseI₁ hN)
  let U₂ := rowSelector (R := K) (staircaseI₂ hN)
  U₁ᵀ * U₁ + U₂ᵀ * U₂

/-- Background-linearized BFSS bilinear interaction
`B_D(δX, δY) = [D, [δX, δY]] + [δX, [D, δY]]` around a fixed background `D`. -/
def bfssLinearizedForce {N : ℕ} {K : Type*} [CommRing K]
    (D δX δY : Square N K) : Square N K :=
  D * (δX * δY - δY * δX) - (δX * δY - δY * δX) * D +
    (δX * (D * δY - δY * D) - (D * δY - δY * D) * δX)

/-- Exact expansion of `[D + δX, [D + δX, δY]]` into its degree-`(0,1)` background term,
its degree-`(1,1)` bilinear term `bfssLinearizedForce D δX δY`, and its degree-`(2,1)` term. -/
theorem doubleCommutator_shift_decomp {N : ℕ} {K : Type*} [CommRing K]
    (D δX δY : Square N K) :
    doubleCommutator (D + δX) δY =
      doubleCommutator D δY + bfssLinearizedForce D δX δY + doubleCommutator δX δY := by
  simp only [doubleCommutator, bfssLinearizedForce, Matrix.add_mul, Matrix.mul_add,
    Matrix.sub_mul, Matrix.mul_sub]
  abel

/-- **BFSS double-commutator restriction (`[X, [X, Y]]`).**
With fixed `D = bfssBackground K hN = diag(I_p, I_m, 0)`, linear perturbation leg
`L₁(A) = A₁₂`, linear leg `R₁(B) = B₂₃`, and `(1, 3)` block readout `D_out`:
1. The single cubic evaluation `D_out [D + L₁(A), [D + L₁(A), R₁(B)]]` equals `(2 : K) • (A * B)`;
2. Both the degree-`(0,1)` term `D_out [D, [D, R₁(B)]]` and the degree-`(2,1)` term
   `D_out [L₁(A), [L₁(A), R₁(B)]]` vanish, so the homogeneous bilinear linearized force
   `bfssLinearizedForce D` also satisfies `D_out (bfssLinearizedForce D (L₁ A) (R₁ B)) = (2 : K) • (A * B)`. -/
theorem double_commutator_restricts_matmul {K : Type*} [CommRing K] {p m q N : ℕ}
    (hN : p + m + q = N) :
    let D₀ := bfssBackground K hN
    ∃ (L₁ : Matrix (Fin p) (Fin m) K →ₗ[K] Square N K)
      (R₁ : Matrix (Fin m) (Fin q) K →ₗ[K] Square N K)
      (D_out : Square N K →ₗ[K] Matrix (Fin p) (Fin q) K),
      (∀ A B, D_out (doubleCommutator (D₀ + L₁ A) (R₁ B)) = (2 : K) • (A * B)) ∧
      (∀ A B, D_out (bfssLinearizedForce D₀ (L₁ A) (R₁ B)) = (2 : K) • (A * B)) := by
  intro D₀
  let U₁ := rowSelector (R := K) (staircaseI₁ hN)
  let U₂ := rowSelector (R := K) (staircaseI₂ hN)
  let U₃ := rowSelector (R := K) (staircaseI₃ hN)
  have h11 : U₁ * U₁ᵀ = 1 := selector_self (staircaseI₁ hN)
  have h22 : U₂ * U₂ᵀ = 1 := selector_self (staircaseI₂ hN)
  have h33 : U₃ * U₃ᵀ = 1 := selector_self (staircaseI₃ hN)
  have h12 : U₁ * U₂ᵀ = 0 := selector_orth _ _ (staircase_apart₁₂ hN)
  have h21 : U₂ * U₁ᵀ = 0 := selector_orth _ _ (fun j i h => staircase_apart₁₂ hN i j h.symm)
  have h13 : U₁ * U₃ᵀ = 0 := selector_orth _ _ (staircase_apart₁₃ hN)
  have h23 : U₂ * U₃ᵀ = 0 := selector_orth _ _ (staircase_apart₂₃ hN)
  have hU₁D : U₁ * D₀ = U₁ := by
    calc
      U₁ * D₀ = (U₁ * U₁ᵀ) * U₁ + (U₁ * U₂ᵀ) * U₂ := by
        change U₁ * (U₁ᵀ * U₁ + U₂ᵀ * U₂) = _
        rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]
      _ = U₁ := by simp [h11, h12]
  have hDU₂ : D₀ * U₂ᵀ = U₂ᵀ := by
    calc
      D₀ * U₂ᵀ = U₁ᵀ * (U₁ * U₂ᵀ) + U₂ᵀ * (U₂ * U₂ᵀ) := by
        change (U₁ᵀ * U₁ + U₂ᵀ * U₂) * U₂ᵀ = _
        rw [Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ = U₂ᵀ := by simp [h12, h22]
  have hDU₃ : D₀ * U₃ᵀ = 0 := by
    calc
      D₀ * U₃ᵀ = U₁ᵀ * (U₁ * U₃ᵀ) + U₂ᵀ * (U₂ * U₃ᵀ) := by
        change (U₁ᵀ * U₁ + U₂ᵀ * U₂) * U₃ᵀ = _
        rw [Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ = 0 := by simp [h13, h23]
  let L₁ : Matrix (Fin p) (Fin m) K →ₗ[K] Square N K :=
    { toFun := fun A => U₁ᵀ * A * U₂
      map_add' := by intros; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := by intros; simp }
  let R₁ : Matrix (Fin m) (Fin q) K →ₗ[K] Square N K :=
    { toFun := fun B => U₂ᵀ * B * U₃
      map_add' := by intros; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := by intros; simp }
  let D_out : Square N K →ₗ[K] Matrix (Fin p) (Fin q) K :=
    { toFun := fun C => U₁ * C * U₃ᵀ
      map_add' := by intros; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := by intros; simp }
  have eval_full (A : Matrix (Fin p) (Fin m) K) (B : Matrix (Fin m) (Fin q) K) :
      D_out (doubleCommutator (D₀ + L₁ A) (R₁ B)) = (2 : K) • (A * B) := by
    let X := D₀ + U₁ᵀ * A * U₂
    let Y := U₂ᵀ * B * U₃
    change U₁ * (X * (X * Y - Y * X) - (X * Y - Y * X) * X) * U₃ᵀ = (2 : K) • (A * B)
    have hXU₃ : X * U₃ᵀ = 0 := by
      calc
        X * U₃ᵀ = D₀ * U₃ᵀ + U₁ᵀ * A * (U₂ * U₃ᵀ) := by
          dsimp [X]; rw [Matrix.add_mul]; simp only [Matrix.mul_assoc]
        _ = 0 := by simp [hDU₃, h23]
    have hU₁X : U₁ * X = U₁ + A * U₂ := by
      calc
        U₁ * X = U₁ * D₀ + (U₁ * U₁ᵀ) * A * U₂ := by
          dsimp [X]; rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]
        _ = U₁ + A * U₂ := by simp [hU₁D, h11]
    have hXU₂ : X * U₂ᵀ = U₂ᵀ + U₁ᵀ * A := by
      calc
        X * U₂ᵀ = D₀ * U₂ᵀ + U₁ᵀ * A * (U₂ * U₂ᵀ) := by
          dsimp [X]; rw [Matrix.add_mul]; simp only [Matrix.mul_assoc]
        _ = U₂ᵀ + U₁ᵀ * A := by simp [hDU₂, h22]
    have hYU₃ : Y * U₃ᵀ = U₂ᵀ * B := by
      calc
        Y * U₃ᵀ = U₂ᵀ * B * (U₃ * U₃ᵀ) := by dsimp [Y]; simp only [Matrix.mul_assoc]
        _ = U₂ᵀ * B := by simp [h33]
    have hkill1 : U₁ * (X * (Y * X)) * U₃ᵀ = 0 := by
      calc
        _ = U₁ * X * Y * (X * U₃ᵀ) := by simp only [Matrix.mul_assoc]
        _ = 0 := by simp [hXU₃]
    have hkill2 : U₁ * ((X * Y - Y * X) * X) * U₃ᵀ = 0 := by
      calc
        _ = U₁ * (X * Y - Y * X) * (X * U₃ᵀ) := by simp only [Matrix.mul_assoc]
        _ = 0 := by simp [hXU₃]
    have hmain : U₁ * (X * (X * Y)) * U₃ᵀ = (2 : K) • (A * B) := by
      calc
        U₁ * (X * (X * Y)) * U₃ᵀ
            = (U₁ * X) * X * (Y * U₃ᵀ) := by simp only [Matrix.mul_assoc]
        _ = (U₁ + A * U₂) * (X * U₂ᵀ) * B := by
            rw [hU₁X, hYU₃]
            simp only [Matrix.mul_assoc]
        _ = (U₁ + A * U₂) * (U₂ᵀ + U₁ᵀ * A) * B := by rw [hXU₂]
        _ = (U₁ * U₂ᵀ) * B + (U₁ * U₁ᵀ) * A * B +
              A * (U₂ * U₂ᵀ) * B + A * (U₂ * U₁ᵀ) * A * B := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
            abel
        _ = A * B + A * B := by simp [h12, h11, h22, h21]
        _ = (2 : K) • (A * B) := (two_smul K (A * B)).symm
    rw [Matrix.mul_sub, Matrix.sub_mul, hkill2, sub_zero,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, hkill1, sub_zero, hmain]
  refine ⟨L₁, R₁, D_out, eval_full, fun A B => ?_⟩
  have h0 : D_out (doubleCommutator D₀ (R₁ B)) = 0 := by
    simpa [L₁, two_smul] using eval_full 0 B
  have h2 : D_out (doubleCommutator (L₁ A) (R₁ B)) = 0 := by
    let A₁₂ := U₁ᵀ * A * U₂
    let B₂₃ := U₂ᵀ * B * U₃
    change U₁ * (A₁₂ * (A₁₂ * B₂₃ - B₂₃ * A₁₂) - (A₁₂ * B₂₃ - B₂₃ * A₁₂) * A₁₂) * U₃ᵀ = 0
    have hA₁₂U₃ : A₁₂ * U₃ᵀ = 0 := by
      calc
        A₁₂ * U₃ᵀ = U₁ᵀ * A * (U₂ * U₃ᵀ) := by dsimp [A₁₂]; simp only [Matrix.mul_assoc]
        _ = 0 := by simp [h23]
    have hA₁₂_sq : A₁₂ * A₁₂ = 0 := by
      dsimp [A₁₂]
      calc
        (U₁ᵀ * A * U₂) * (U₁ᵀ * A * U₂)
            = U₁ᵀ * A * (U₂ * U₁ᵀ) * A * U₂ := by simp only [Matrix.mul_assoc]
        _ = 0 := by simp [h21]
    have hB₂₃A₁₂ : B₂₃ * A₁₂ = 0 := by
      dsimp [B₂₃, A₁₂]
      calc
        (U₂ᵀ * B * U₃) * (U₁ᵀ * A * U₂)
            = U₂ᵀ * B * (U₃ * U₁ᵀ) * A * U₂ := by simp only [Matrix.mul_assoc]
        _ = 0 := by
            have h31 : U₃ * U₁ᵀ = 0 :=
              selector_orth _ _ (fun k i h => staircase_apart₁₃ hN i k h.symm)
            simp [h31]
    rw [hB₂₃A₁₂, sub_zero, ← Matrix.mul_assoc A₁₂ A₁₂ B₂₃, hA₁₂_sq, Matrix.zero_mul, zero_sub,
      Matrix.mul_neg, Matrix.neg_mul, neg_eq_zero]
    calc
      U₁ * (A₁₂ * B₂₃ * A₁₂) * U₃ᵀ = U₁ * (A₁₂ * B₂₃) * (A₁₂ * U₃ᵀ) := by
        simp only [Matrix.mul_assoc]
      _ = 0 := by simp [hA₁₂U₃]
  have hdec := congrArg D_out (doubleCommutator_shift_decomp D₀ (L₁ A) (R₁ B))
  rw [map_add, map_add, eval_full, h0, h2, zero_add, add_zero] at hdec
  exact hdec.symm

/-- Hermitian BFSS double-commutator restriction: on physical Hermitian coordinate
matrices (`Xᴴ = X`, `Yᴴ = Y` over `ℂ`), `X(A) = D + A₁₂ + A₁₂ᴴ` and `Y(B) = B₂₃ + B₂₃ᴴ`
still yield `(1, 3)` block `2 • (A * B)` in `[X, [X, Y]]`. -/
theorem double_commutator_hermitian_restricts_matmul {p m q N : ℕ}
    (hN : p + m + q = N) :
    let D₀ := bfssBackground ℂ hN
    D₀ᴴ = D₀ ∧
    ∃ (L₁ : Matrix (Fin p) (Fin m) ℂ →ₗ[ℝ] Square N ℂ)
      (R₁ : Matrix (Fin m) (Fin q) ℂ →ₗ[ℝ] Square N ℂ)
      (D_out : Square N ℂ →ₗ[ℝ] Matrix (Fin p) (Fin q) ℂ),
      (∀ A, (D₀ + L₁ A)ᴴ = D₀ + L₁ A) ∧
      (∀ B, (R₁ B)ᴴ = R₁ B) ∧
      (∀ A B, D_out (doubleCommutator (D₀ + L₁ A) (R₁ B)) = (2 : ℂ) • (A * B)) := by
  intro D₀
  let U₁ := rowSelector (R := ℂ) (staircaseI₁ hN)
  let U₂ := rowSelector (R := ℂ) (staircaseI₂ hN)
  let U₃ := rowSelector (R := ℂ) (staircaseI₃ hN)
  have h11 : U₁ * U₁ᵀ = 1 := selector_self (staircaseI₁ hN)
  have h22 : U₂ * U₂ᵀ = 1 := selector_self (staircaseI₂ hN)
  have h33 : U₃ * U₃ᵀ = 1 := selector_self (staircaseI₃ hN)
  have h12 : U₁ * U₂ᵀ = 0 := selector_orth _ _ (staircase_apart₁₂ hN)
  have h21 : U₂ * U₁ᵀ = 0 := selector_orth _ _ (fun j i h => staircase_apart₁₂ hN i j h.symm)
  have h13 : U₁ * U₃ᵀ = 0 := selector_orth _ _ (staircase_apart₁₃ hN)
  have h23 : U₂ * U₃ᵀ = 0 := selector_orth _ _ (staircase_apart₂₃ hN)
  have hD₀_herm : D₀ᴴ = D₀ := by
    change (U₁ᵀ * U₁ + U₂ᵀ * U₂)ᴴ = U₁ᵀ * U₁ + U₂ᵀ * U₂
    rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul,
      selector_conjTranspose (staircaseI₁ hN), selector_transpose_conjTranspose (staircaseI₁ hN),
      selector_conjTranspose (staircaseI₂ hN), selector_transpose_conjTranspose (staircaseI₂ hN)]
  refine ⟨hD₀_herm, ?_⟩
  refine ⟨
    { toFun := fun A => U₁ᵀ * A * U₂ + U₂ᵀ * Aᴴ * U₁
      map_add' := by intros; simp [Matrix.mul_add, Matrix.add_mul, conjTranspose_add]; abel
      map_smul' := fun c A => by simp [Matrix.mul_smul, Matrix.smul_mul, smul_add] },
    { toFun := fun B => U₂ᵀ * B * U₃ + U₃ᵀ * Bᴴ * U₂
      map_add' := by intros; simp [Matrix.mul_add, Matrix.add_mul, conjTranspose_add]; abel
      map_smul' := fun c B => by simp [Matrix.mul_smul, Matrix.smul_mul, smul_add] },
    { toFun := fun C => U₁ * C * U₃ᵀ
      map_add' := by intros; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c C => by simp [Matrix.mul_smul, Matrix.smul_mul] },
    fun A => ?_, fun B => ?_, fun A B => ?_⟩
  · dsimp [U₁, U₂]
    rw [conjTranspose_add, hD₀_herm, conjTranspose_add, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      selector_conjTranspose (staircaseI₂ hN), selector_transpose_conjTranspose (staircaseI₁ hN),
      selector_conjTranspose (staircaseI₁ hN), selector_transpose_conjTranspose (staircaseI₂ hN)]
    simp [Matrix.mul_assoc, add_comm]
  · dsimp [U₂, U₃]
    rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      selector_conjTranspose (staircaseI₃ hN), selector_transpose_conjTranspose (staircaseI₂ hN),
      selector_conjTranspose (staircaseI₂ hN), selector_transpose_conjTranspose (staircaseI₃ hN)]
    simp [Matrix.mul_assoc, add_comm]
  · let X := D₀ + (U₁ᵀ * A * U₂ + U₂ᵀ * Aᴴ * U₁)
    let Y := U₂ᵀ * B * U₃ + U₃ᵀ * Bᴴ * U₂
    change U₁ * (X * (X * Y - Y * X) - (X * Y - Y * X) * X) * U₃ᵀ = (2 : ℂ) • (A * B)
    have hDU₃ : D₀ * U₃ᵀ = 0 := by
      calc
        D₀ * U₃ᵀ = U₁ᵀ * (U₁ * U₃ᵀ) + U₂ᵀ * (U₂ * U₃ᵀ) := by
          change (U₁ᵀ * U₁ + U₂ᵀ * U₂) * U₃ᵀ = _
          rw [Matrix.add_mul]; simp only [Matrix.mul_assoc]
        _ = 0 := by simp [h13, h23]
    have hU₁D : U₁ * D₀ = U₁ := by
      calc
        U₁ * D₀ = (U₁ * U₁ᵀ) * U₁ + (U₁ * U₂ᵀ) * U₂ := by
          change U₁ * (U₁ᵀ * U₁ + U₂ᵀ * U₂) = _
          rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]
        _ = U₁ := by simp [h11, h12]
    have hDU₂ : D₀ * U₂ᵀ = U₂ᵀ := by
      calc
        D₀ * U₂ᵀ = U₁ᵀ * (U₁ * U₂ᵀ) + U₂ᵀ * (U₂ * U₂ᵀ) := by
          change (U₁ᵀ * U₁ + U₂ᵀ * U₂) * U₂ᵀ = _
          rw [Matrix.add_mul]; simp only [Matrix.mul_assoc]
        _ = U₂ᵀ := by simp [h12, h22]
    have hXU₃ : X * U₃ᵀ = 0 := by
      calc
        X * U₃ᵀ = D₀ * U₃ᵀ + (U₁ᵀ * A * (U₂ * U₃ᵀ) + U₂ᵀ * Aᴴ * (U₁ * U₃ᵀ)) := by
          dsimp [X]; rw [Matrix.add_mul, Matrix.add_mul]; simp only [Matrix.mul_assoc]
        _ = 0 := by simp [hDU₃, h23, h13]
    have hU₁X : U₁ * X = U₁ + A * U₂ := by
      calc
        U₁ * X = U₁ * D₀ + ((U₁ * U₁ᵀ) * A * U₂ + (U₁ * U₂ᵀ) * Aᴴ * U₁) := by
          dsimp [X]; rw [Matrix.mul_add, Matrix.mul_add]; simp only [Matrix.mul_assoc]
        _ = U₁ + A * U₂ := by simp [hU₁D, h11, h12]
    have hXU₂ : X * U₂ᵀ = U₂ᵀ + U₁ᵀ * A := by
      calc
        X * U₂ᵀ = D₀ * U₂ᵀ + (U₁ᵀ * A * (U₂ * U₂ᵀ) + U₂ᵀ * Aᴴ * (U₁ * U₂ᵀ)) := by
          dsimp [X]; rw [Matrix.add_mul, Matrix.add_mul]; simp only [Matrix.mul_assoc]
        _ = U₂ᵀ + U₁ᵀ * A := by simp [hDU₂, h22, h12]
    have hYU₃ : Y * U₃ᵀ = U₂ᵀ * B := by
      calc
        Y * U₃ᵀ = U₂ᵀ * B * (U₃ * U₃ᵀ) + U₃ᵀ * Bᴴ * (U₂ * U₃ᵀ) := by
          dsimp [Y]; rw [Matrix.add_mul]; simp only [Matrix.mul_assoc]
        _ = U₂ᵀ * B := by simp [h33, h23]
    have hkill1 : U₁ * (X * (Y * X)) * U₃ᵀ = 0 := by
      calc
        _ = U₁ * X * Y * (X * U₃ᵀ) := by simp only [Matrix.mul_assoc]
        _ = 0 := by simp [hXU₃]
    have hkill2 : U₁ * ((X * Y - Y * X) * X) * U₃ᵀ = 0 := by
      calc
        _ = U₁ * (X * Y - Y * X) * (X * U₃ᵀ) := by simp only [Matrix.mul_assoc]
        _ = 0 := by simp [hXU₃]
    have hmain : U₁ * (X * (X * Y)) * U₃ᵀ = (2 : ℂ) • (A * B) := by
      calc
        U₁ * (X * (X * Y)) * U₃ᵀ
            = (U₁ * X) * X * (Y * U₃ᵀ) := by simp only [Matrix.mul_assoc]
        _ = (U₁ + A * U₂) * (X * U₂ᵀ) * B := by
            rw [hU₁X, hYU₃]
            simp only [Matrix.mul_assoc]
        _ = (U₁ + A * U₂) * (U₂ᵀ + U₁ᵀ * A) * B := by rw [hXU₂]
        _ = (U₁ * U₂ᵀ) * B + (U₁ * U₁ᵀ) * A * B +
              A * (U₂ * U₂ᵀ) * B + A * (U₂ * U₁ᵀ) * A * B := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
            abel
        _ = A * B + A * B := by simp [h12, h11, h22, h21]
        _ = (2 : ℂ) • (A * B) := (two_smul ℂ (A * B)).symm
    rw [Matrix.mul_sub, Matrix.sub_mul, hkill2, sub_zero,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, hkill1, sub_zero, hmain]

/-- Complexity transfer supported directly in the separated bilinear model: at `3 * m = N`
over any characteristic-zero field, every separated bilinear decomposition of the
background-linearized BFSS force `bfssLinearizedForce (bfssBackground K hN)` has at least
`Whole.separatedRank K m` products. -/
theorem double_commutator_linearized_rank_ge {K : Type*} [Field K] [CharZero K]
    {m N : ℕ} (hN : m + m + m = N) {ι : Type} [Fintype ι]
    (hsep : Whole.Separated K (bfssLinearizedForce (bfssBackground K hN)) ι) :
    Whole.separatedRank K m ≤ Fintype.card ι := by
  obtain ⟨L₁, R₁, D_out, _, hlin⟩ := double_commutator_restricts_matmul (K := K) hN
  obtain ⟨u, v, w, hw⟩ := hsep
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hmm : Whole.Separated K (Whole.matMul m K) ι := by
    refine ⟨fun i => (u i).comp L₁, fun i => (v i).comp R₁,
      fun i => (2 : K)⁻¹ • D_out (w i), fun A B => ?_⟩
    have eval := congrArg (fun C => (2 : K)⁻¹ • D_out C) (hw (L₁ A) (R₁ B))
    rw [hlin A B, inv_smul_smul₀ h2] at eval
    simpa only [Whole.matMul, map_sum, map_smul, Finset.smul_sum, LinearMap.comp_apply,
      smul_comm (2 : K)⁻¹] using eval
  exact Nat.sInf_le ⟨ι, inferInstance, rfl, hmm⟩

end DoubleCommutator

/-! ### Section 4: Flaschka–Toda Tridiagonal Lax Pair — Isospectrality with `O(N)` Cost -/

section Toda

/-- State `(a, b)` of the open `N`-site Flaschka–Toda chain (entries `a_i` for `i + 1 < N`
sit on the first off-diagonals; `b_i` sit on the main diagonal). -/
abbrev TodaState (N : ℕ) (K : Type*) := (Fin N → K) × (Fin N → K)

/-- Symmetric tridiagonal `N × N` Flaschka–Toda Lax matrix `L(a, b)` as a `K`-linear map. -/
def todaLax (N : ℕ) (K : Type*) [CommRing K] : TodaState N K →ₗ[K] Square N K where
  toFun ab := of fun i j =>
    (if i = j then ab.2 i else 0) +
      (if i.val + 1 = j.val then ab.1 i else 0) +
      (if j.val + 1 = i.val then ab.1 j else 0)
  map_add' x y := by
    ext i j
    simp only [of_apply, Matrix.add_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    ext i j
    simp only [of_apply, Matrix.smul_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring

/-- Skew-symmetric tridiagonal `N × N` Lax generator `B(a)`. -/
def todaGen {N : ℕ} {K : Type*} [CommRing K] (a : Fin N → K) : Square N K :=
  of fun i j =>
    (if i.val + 1 = j.val then a i else 0) - (if j.val + 1 = i.val then a j else 0)

/-- Local nearest-neighbour Flaschka–Toda right-hand side:
`ȧ_i = a_i (b_{i+1} - b_i)` (for `i + 1 < N`) and `ḃ_i = 2 (a_i² - a_{i-1}²)`. -/
def todaRHS {N : ℕ} {K : Type*} [CommRing K] (ab : TodaState N K) : TodaState N K :=
  (fun i => if h : i.val + 1 < N then ab.1 i * (ab.2 ⟨i.val + 1, h⟩ - ab.2 i) else 0,
   fun i => (if i.val + 1 < N then 2 * (ab.1 i * ab.1 i) else 0) -
     (if h : 0 < i.val then 2 * (ab.1 ⟨i.val - 1, by omega⟩ * ab.1 ⟨i.val - 1, by omega⟩) else 0))

private lemma sum_succ_left {N : ℕ} {K : Type*} [CommRing K]
    (i : Fin N) (c : K) (f : Fin N → K) :
    (∑ k : Fin N, (if i.val + 1 = k.val then c else 0) * f k) =
      if h : i.val + 1 < N then c * f ⟨i.val + 1, h⟩ else 0 := by
  by_cases h : i.val + 1 < N
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨i.val + 1, h⟩]
    · simp
    · intro k _ hk
      have hne : i.val + 1 ≠ k.val := fun heq => hk (Fin.ext heq.symm)
      simp [hne]
    · simp
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : i.val + 1 ≠ k.val := by omega
    simp [hne]

private lemma sum_pred_left {N : ℕ} {K : Type*} [CommRing K]
    (i : Fin N) (g f : Fin N → K) :
    (∑ k : Fin N, (if k.val + 1 = i.val then g k else 0) * f k) =
      if h : 0 < i.val then g ⟨i.val - 1, by omega⟩ * f ⟨i.val - 1, by omega⟩ else 0 := by
  by_cases h : 0 < i.val
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
    · have hv : i.val - 1 + 1 = i.val := by omega
      simp [hv]
    · intro k _ hk
      have hne : k.val + 1 ≠ i.val := fun heq => hk (Fin.ext (by dsimp; omega))
      simp [hne]
    · simp
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : k.val + 1 ≠ i.val := by omega
    simp [hne]

private lemma sum_succ_right {N : ℕ} {K : Type*} [CommRing K]
    (j : Fin N) (f g : Fin N → K) :
    (∑ k : Fin N, f k * (if k.val + 1 = j.val then g k else 0)) =
      if h : 0 < j.val then f ⟨j.val - 1, by omega⟩ * g ⟨j.val - 1, by omega⟩ else 0 := by
  simp_rw [mul_comm (f _), sum_pred_left]

private lemma sum_pred_right {N : ℕ} {K : Type*} [CommRing K]
    (j : Fin N) (c : K) (f : Fin N → K) :
    (∑ k : Fin N, f k * (if j.val + 1 = k.val then c else 0)) =
      if h : j.val + 1 < N then f ⟨j.val + 1, h⟩ * c else 0 := by
  simp_rw [mul_comm (f _), sum_succ_left]

private lemma todaLax_at_succ_self {N : ℕ} {K : Type*} [CommRing K]
    (ab : TodaState N K) (i : Fin N) (h : i.val + 1 < N) :
    todaLax N K ab ⟨i.val + 1, h⟩ i = ab.1 i := by
  have hne : (⟨i.val + 1, h⟩ : Fin N) ≠ i := fun e => by have := congrArg Fin.val e; dsimp at this; omega
  have h12 : ¬ (i.val + 1 + 1 = i.val) := by omega
  simp [todaLax, hne, h12]

private lemma todaLax_at_self_succ {N : ℕ} {K : Type*} [CommRing K]
    (ab : TodaState N K) (i : Fin N) (h : i.val + 1 < N) :
    todaLax N K ab i ⟨i.val + 1, h⟩ = ab.1 i := by
  have hne : i ≠ (⟨i.val + 1, h⟩ : Fin N) := fun e => by have := congrArg Fin.val e; dsimp at this; omega
  have h21 : ¬ (i.val + 1 + 1 = i.val) := by omega
  simp [todaLax, hne, h21]

private lemma todaLax_at_pred_self {N : ℕ} {K : Type*} [CommRing K]
    (ab : TodaState N K) (i : Fin N) (h : 0 < i.val) :
    todaLax N K ab ⟨i.val - 1, by omega⟩ i = ab.1 ⟨i.val - 1, by omega⟩ := by
  have hne : (⟨i.val - 1, by omega⟩ : Fin N) ≠ i := fun e => by have := congrArg Fin.val e; dsimp at this; omega
  have h12 : i.val - 1 + 1 = i.val := by omega
  have h21 : ¬ (i.val + 1 = i.val - 1) := by omega
  simp [todaLax, hne, h12, h21]

private lemma todaLax_at_self_pred {N : ℕ} {K : Type*} [CommRing K]
    (ab : TodaState N K) (i : Fin N) (h : 0 < i.val) :
    todaLax N K ab i ⟨i.val - 1, by omega⟩ = ab.1 ⟨i.val - 1, by omega⟩ := by
  have hne : i ≠ (⟨i.val - 1, by omega⟩ : Fin N) := fun e => by have := congrArg Fin.val e; dsimp at this; omega
  have h12 : ¬ (i.val + 1 = i.val - 1) := by omega
  have h21 : i.val - 1 + 1 = i.val := by omega
  simp [todaLax, hne, h12, h21]

private lemma todaLax_far {N : ℕ} {K : Type*} [CommRing K]
    (ab : TodaState N K) (u v : Fin N)
    (h0 : u.val ≠ v.val) (h1 : u.val + 1 ≠ v.val) (h2 : v.val + 1 ≠ u.val) :
    todaLax N K ab u v = 0 := by
  have huv : u ≠ v := fun e => h0 (congrArg Fin.val e)
  simp [todaLax, huv, h1, h2]

/-- **Flaschka–Toda Lax commutator identity**: `[B(a), L(a, b)] = L(todaRHS(a, b))`
for every matrix size `N` and commutative ring `K` (second off-diagonals cancel identically). -/
theorem toda_lax_commutator {N : ℕ} {K : Type*} [CommRing K] (ab : TodaState N K) :
    todaGen ab.1 * todaLax N K ab - todaLax N K ab * todaGen ab.1 =
      todaLax N K (todaRHS ab) := by
  ext i j
  have expand_lhs :
      (todaGen ab.1 * todaLax N K ab - todaLax N K ab * todaGen ab.1) i j =
        ((if h : i.val + 1 < N then ab.1 i * todaLax N K ab ⟨i.val + 1, h⟩ j else 0) -
          (if h : 0 < i.val then
            ab.1 ⟨i.val - 1, by omega⟩ * todaLax N K ab ⟨i.val - 1, by omega⟩ j else 0)) -
        ((if h : 0 < j.val then
            todaLax N K ab i ⟨j.val - 1, by omega⟩ * ab.1 ⟨j.val - 1, by omega⟩ else 0) -
          (if h : j.val + 1 < N then todaLax N K ab i ⟨j.val + 1, h⟩ * ab.1 j else 0)) := by
    simp only [Matrix.sub_apply, Matrix.mul_apply, todaGen, of_apply, sub_mul, mul_sub,
      Finset.sum_sub_distrib]
    rw [sum_succ_left, sum_pred_left, sum_succ_right, sum_pred_right]
  rw [expand_lhs]
  by_cases hij : i = j
  · subst hij
    have hrhs : todaLax N K (todaRHS ab) i i = (todaRHS ab).2 i := by
      simp [todaLax]
    rw [hrhs]
    dsimp only [todaRHS]
    by_cases hs : i.val + 1 < N <;> by_cases hp : 0 < i.val <;>
      simp only [hs, hp, ↓reduceDIte, ite_true, ite_false, todaLax_at_succ_self,
        todaLax_at_self_succ, todaLax_at_pred_self, todaLax_at_self_pred] <;> ring
  · have hval : i.val ≠ j.val := fun e => hij (Fin.ext e)
    by_cases h12 : i.val + 1 = j.val
    · have h21 : ¬ (j.val + 1 = i.val) := by omega
      have hs : i.val + 1 < N := by have := j.isLt; omega
      have hpj : 0 < j.val := by omega
      have hrhs : todaLax N K (todaRHS ab) i j = ab.1 i * (ab.2 j - ab.2 i) := by
        simp only [todaLax, LinearMap.coe_mk, AddHom.coe_mk, of_apply, hij, h12, h21,
          ite_false, ite_true, zero_add, add_zero]
        dsimp only [todaRHS]
        simp only [hs, ↓reduceDIte]
        have heq : (⟨i.val + 1, hs⟩ : Fin N) = j := Fin.ext h12
        rw [heq]
      rw [hrhs]
      simp only [hs, hpj, ↓reduceDIte]
      have heq1 : (⟨i.val + 1, hs⟩ : Fin N) = j := Fin.ext h12
      have heq2 : (⟨j.val - 1, by omega⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
      rw [heq1, heq2]
      have hdiag_j : todaLax N K ab j j = ab.2 j := by simp [todaLax]
      have hdiag_i : todaLax N K ab i i = ab.2 i := by simp [todaLax]
      have hfar1 : ∀ hpi : 0 < i.val, todaLax N K ab ⟨i.val - 1, by omega⟩ j = 0 := fun hpi =>
        todaLax_far ab _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
      have hfar2 : ∀ hsj : j.val + 1 < N, todaLax N K ab i ⟨j.val + 1, hsj⟩ = 0 := fun hsj =>
        todaLax_far ab _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
      rw [hdiag_j, hdiag_i]
      by_cases hpi : 0 < i.val <;> by_cases hsj : j.val + 1 < N <;>
        simp only [hpi, hsj, ↓reduceDIte, hfar1, hfar2, mul_zero, zero_mul] <;> ring
    · by_cases h21 : j.val + 1 = i.val
      · have hsj : j.val + 1 < N := by have := i.isLt; omega
        have hpi : 0 < i.val := by omega
        have hrhs : todaLax N K (todaRHS ab) i j = ab.1 j * (ab.2 i - ab.2 j) := by
          simp only [todaLax, LinearMap.coe_mk, AddHom.coe_mk, of_apply, hij, h12, h21,
            ite_false, ite_true, zero_add]
          dsimp only [todaRHS]
          simp only [hsj, ↓reduceDIte]
          have heq : (⟨j.val + 1, hsj⟩ : Fin N) = i := Fin.ext h21
          rw [heq]
        rw [hrhs]
        simp only [hpi, hsj, ↓reduceDIte]
        have heq1 : (⟨i.val - 1, by omega⟩ : Fin N) = j := Fin.ext (by dsimp; omega)
        have heq2 : (⟨j.val + 1, hsj⟩ : Fin N) = i := Fin.ext h21
        rw [heq1, heq2]
        have hdiag_j : todaLax N K ab j j = ab.2 j := by simp [todaLax]
        have hdiag_i : todaLax N K ab i i = ab.2 i := by simp [todaLax]
        have hfar1 : ∀ hsi : i.val + 1 < N, todaLax N K ab ⟨i.val + 1, hsi⟩ j = 0 := fun hsi =>
          todaLax_far ab _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
        have hfar2 : ∀ hpj : 0 < j.val, todaLax N K ab i ⟨j.val - 1, by omega⟩ = 0 := fun hpj =>
          todaLax_far ab _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
        rw [hdiag_j, hdiag_i]
        by_cases hsi : i.val + 1 < N <;> by_cases hpj : 0 < j.val <;>
          simp only [hsi, hpj, ↓reduceDIte, hfar1, hfar2, mul_zero, zero_mul] <;> ring
      · have hrhs : todaLax N K (todaRHS ab) i j = 0 :=
          todaLax_far (todaRHS ab) i j hval h12 h21
        rw [hrhs]
        by_cases h12_two : i.val + 2 = j.val
        · have hsi : i.val + 1 < N := by have := j.isLt; omega
          have hpj : 0 < j.val := by omega
          have hmid : (⟨i.val + 1, hsi⟩ : Fin N) = ⟨j.val - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hL1 : todaLax N K ab ⟨i.val + 1, hsi⟩ j = ab.1 ⟨i.val + 1, hsi⟩ := by
            have hj_eq : j = ⟨(i.val + 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            conv_lhs => rw [hj_eq]
            exact todaLax_at_self_succ ab ⟨i.val + 1, hsi⟩ (by dsimp; omega)
          have hL2 : todaLax N K ab i ⟨j.val - 1, by omega⟩ = ab.1 i := by
            rw [← hmid]
            exact todaLax_at_self_succ ab i hsi
          have hfar1 : ∀ hpi : 0 < i.val, todaLax N K ab ⟨i.val - 1, by omega⟩ j = 0 :=
            fun hpi => todaLax_far ab _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
          have hfar2 : ∀ hsj : j.val + 1 < N, todaLax N K ab i ⟨j.val + 1, hsj⟩ = 0 :=
            fun hsj => todaLax_far ab _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
          simp only [hsi, hpj, ↓reduceDIte, hL1, hL2]
          rw [← hmid]
          by_cases hpi : 0 < i.val <;> by_cases hsj : j.val + 1 < N <;>
            simp only [hpi, hsj, ↓reduceDIte, hfar1, hfar2, mul_zero, zero_mul] <;> ring
        · by_cases h21_two : j.val + 2 = i.val
          · have hpi : 0 < i.val := by omega
            have hsj : j.val + 1 < N := by have := i.isLt; omega
            have hmid : (⟨i.val - 1, by omega⟩ : Fin N) = ⟨j.val + 1, hsj⟩ :=
              Fin.ext (by dsimp; omega)
            have hL1 : todaLax N K ab ⟨i.val - 1, by omega⟩ j = ab.1 j := by
              rw [hmid]
              exact todaLax_at_succ_self ab j hsj
            have hL2 : todaLax N K ab i ⟨j.val + 1, hsj⟩ = ab.1 ⟨j.val + 1, hsj⟩ := by
              have hi_eq : i = ⟨(j.val + 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
              conv_lhs => rw [hi_eq]
              exact todaLax_at_succ_self ab ⟨j.val + 1, hsj⟩ (by dsimp; omega)
            have hfar1 : ∀ hsi : i.val + 1 < N, todaLax N K ab ⟨i.val + 1, hsi⟩ j = 0 :=
              fun hsi => todaLax_far ab _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
            have hfar2 : ∀ hpj : 0 < j.val, todaLax N K ab i ⟨j.val - 1, by omega⟩ = 0 :=
              fun hpj => todaLax_far ab _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
            simp only [hpi, hsj, ↓reduceDIte, hL1, hL2]
            rw [hmid]
            by_cases hsi : i.val + 1 < N <;> by_cases hpj : 0 < j.val <;>
              simp only [hsi, hpj, ↓reduceDIte, hfar1, hfar2, mul_zero, zero_mul] <;> ring
          · have hfar1 : ∀ hsi : i.val + 1 < N, todaLax N K ab ⟨i.val + 1, hsi⟩ j = 0 :=
              fun hsi => todaLax_far ab _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
            have hfar2 : ∀ hpi : 0 < i.val, todaLax N K ab ⟨i.val - 1, by omega⟩ j = 0 :=
              fun hpi => todaLax_far ab _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
            have hfar3 : ∀ hpj : 0 < j.val, todaLax N K ab i ⟨j.val - 1, by omega⟩ = 0 :=
              fun hpj => todaLax_far ab _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
            have hfar4 : ∀ hsj : j.val + 1 < N, todaLax N K ab i ⟨j.val + 1, hsj⟩ = 0 :=
              fun hsj => todaLax_far ab _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
            by_cases hsi : i.val + 1 < N <;> by_cases hpi : 0 < i.val <;>
              by_cases hpj : 0 < j.val <;> by_cases hsj : j.val + 1 < N <;>
              simp [hsi, hpi, hpj, hsj, hfar1, hfar2, hfar3, hfar4]

/-- Isospectrality at the trace level: for every power `k`, `tr([B(a), L(a, b)^k]) = 0`. -/
theorem toda_trace_powers_conserved {N : ℕ} {K : Type*} [CommRing K]
    (ab : TodaState N K) (k : ℕ) :
    Matrix.trace (todaGen ab.1 * (todaLax N K ab ^ k) -
      (todaLax N K ab ^ k) * todaGen ab.1) = 0 := by
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- `todaRHS` on `N` sites uses at most `2N` products of pairs of linear forms:
`a_i (b_{i+1} - b_i)` for `ȧ_i` and `a_i²` routed to `+2 e_i - 2 e_{i+1}` for `ḃ`. -/
theorem todaRHS_productForm (N : ℕ) (K : Type*) [CommRing K] :
    Whole.ProductForm K (todaRHS (N := N) (K := K)) (Fin (2 * N)) := by
  classical
  let pL (i : Fin N) : TodaState N K →ₗ[K] K :=
    (LinearMap.proj i).comp (LinearMap.fst K (Fin N → K) (Fin N → K))
  let qDiff (i : Fin N) : TodaState N K →ₗ[K] K :=
    if h : i.val + 1 < N then
      ((LinearMap.proj (⟨i.val + 1, h⟩ : Fin N) : (Fin N → K) →ₗ[K] K) -
        LinearMap.proj i).comp (LinearMap.snd K (Fin N → K) (Fin N → K))
    else 0
  let wA (i : Fin N) : TodaState N K :=
    (if i.val + 1 < N then Pi.single i 1 else 0, 0)
  let wBVec (i : Fin N) : Fin N → K :=
    if h : i.val + 1 < N then
      (2 : K) • Pi.single i (1 : K) - (2 : K) • Pi.single (⟨i.val + 1, h⟩ : Fin N) (1 : K)
    else 0
  let wB (i : Fin N) : TodaState N K := (0, wBVec i)
  have hsum : Whole.ProductForm K (todaRHS (N := N) (K := K)) (Fin N ⊕ Fin N) := by
    refine ⟨Sum.elim pL pL, Sum.elim qDiff pL, Sum.elim wA wB, fun ab => ?_⟩
    apply Prod.ext
    · funext j
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Prod.fst_add,
        Prod.fst_sum, Prod.smul_fst, wA, wB, smul_zero, Finset.sum_const_zero, add_zero,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pL, qDiff, LinearMap.comp_apply,
        LinearMap.fst_apply]
      rw [Finset.sum_eq_single j]
      · by_cases hj : j.val + 1 < N <;> simp [hj, todaRHS]
      · intro i _ hij
        by_cases hi : i.val + 1 < N <;> simp [hi, Pi.single_eq_of_ne hij.symm]
      · simp
    · funext j
      have hrhs_eq :
          (∑ x : Fin N ⊕ Fin N,
            (Sum.elim pL pL x ab * Sum.elim qDiff pL x ab) • Sum.elim wA wB x).2 j =
            ∑ i : Fin N, ab.1 i * ab.1 i * wBVec i j := by
        simp [Fintype.sum_sum_type, Prod.snd_sum, wA, wB, pL]
      rw [hrhs_eq]
      have hsplit (i : Fin N) :
          ab.1 i * ab.1 i * wBVec i j =
          (if i.val + 1 < N ∧ i = j then 2 * (ab.1 i * ab.1 i) else 0) -
            (if h : i.val + 1 < N then
              if (⟨i.val + 1, h⟩ : Fin N) = j then 2 * (ab.1 i * ab.1 i) else 0
            else 0) := by
        dsimp [wBVec]
        by_cases hi : i.val + 1 < N
        · simp only [hi, ↓reduceDIte, true_and, Pi.sub_apply, Pi.smul_apply, Pi.single_apply,
            smul_eq_mul, eq_comm (a := j)]
          split_ifs <;> ring
        · simp only [hi, ↓reduceDIte, false_and, ite_false, Pi.zero_apply, mul_zero, sub_self]
      rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_sub_distrib]
      have hs1 :
          (∑ i : Fin N, if i.val + 1 < N ∧ i = j then 2 * (ab.1 i * ab.1 i) else 0) =
            if j.val + 1 < N then 2 * (ab.1 j * ab.1 j) else 0 := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [hij]
        · simp
      have hs2 :
          (∑ i : Fin N, if h : i.val + 1 < N then
              if (⟨i.val + 1, h⟩ : Fin N) = j then 2 * (ab.1 i * ab.1 i) else 0
            else 0) =
            if h : 0 < j.val then
              2 * (ab.1 ⟨j.val - 1, by omega⟩ * ab.1 ⟨j.val - 1, by omega⟩)
            else 0 := by
        by_cases hj0 : 0 < j.val
        · simp only [hj0, ↓reduceDIte]
          rw [Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
          · have hlt : j.val - 1 + 1 < N := by omega
            have heq : (⟨j.val - 1 + 1, hlt⟩ : Fin N) = j := Fin.ext (by dsimp; omega)
            simp [hlt, heq]
          · intro i _ hij
            by_cases hi : i.val + 1 < N
            · have hne : (⟨i.val + 1, hi⟩ : Fin N) ≠ j := fun he =>
                hij (Fin.ext (by have hv := congrArg Fin.val he; dsimp at hv ⊢; omega))
              simp [hi, hne]
            · simp [hi]
          · simp
        · simp only [hj0, ↓reduceDIte]
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hi : i.val + 1 < N
          · have hne : (⟨i.val + 1, hi⟩ : Fin N) ≠ j := by
              intro he; have hv := congrArg Fin.val he; dsimp at hv; omega
            simp [hi, hne]
          · simp [hi]
      rw [hs1, hs2]
      rfl
  exact Whole.product_reindex K (finSumFinEquiv.trans (finCongr (two_mul N).symm)) hsum

/-- **Isospectrality alone gives no matrix-multiplication floor (`toda_rhs_linear_cost`)**:
1. `[B(a), L(a, b)] = L(todaRHS(a, b))` and all power traces `tr([B, L^k]) = 0`;
2. `todaRHS` has `ProductForm` of size `2N` (`quadraticCount ≤ 2N`);
3. Even as an `N × N` matrix commutator `(a, b) ↦ [B(a), L(a, b)]`, the Lax vector field
   has `ProductForm` of size `2N` and `quadraticCount ≤ 2N`. -/
theorem toda_rhs_linear_cost (N : ℕ) (K : Type*) [CommRing K] :
    (∀ ab : TodaState N K,
      todaGen ab.1 * todaLax N K ab - todaLax N K ab * todaGen ab.1 =
        todaLax N K (todaRHS ab)) ∧
    (∀ (ab : TodaState N K) (k : ℕ),
      Matrix.trace (todaGen ab.1 * (todaLax N K ab ^ k) -
        (todaLax N K ab ^ k) * todaGen ab.1) = 0) ∧
    Whole.ProductForm K (todaRHS (N := N) (K := K)) (Fin (2 * N)) ∧
    Whole.quadraticCount K (todaRHS (N := N) (K := K)) ≤ 2 * N ∧
    Whole.quadraticCount K
      (fun ab : TodaState N K => todaGen ab.1 * todaLax N K ab - todaLax N K ab * todaGen ab.1) ≤
      2 * N := by
  have hp := todaRHS_productForm N K
  refine ⟨fun ab => toda_lax_commutator ab,
    fun ab k => toda_trace_powers_conserved ab k, hp, ?_, ?_⟩
  · apply Nat.sInf_le
    exact ⟨Fin (2 * N), inferInstance, Fintype.card_fin _, hp⟩
  · obtain ⟨p, q, w, hw⟩ := hp
    apply Nat.sInf_le
    refine ⟨Fin (2 * N), inferInstance, Fintype.card_fin _, p, q,
      fun i => todaLax N K (w i), fun ab => ?_⟩
    dsimp only
    rw [toda_lax_commutator, hw ab, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul (todaLax N K) _ _

end Toda

/-! ### Section 5: 2D Euler Fourier–Galerkin Rank vs Output Cut (`GalerkinRank` Port) -/

section Euler2D

/-- Two-dimensional integer wavevector `k ∈ ℤ²`. -/
abbrev WaveVec2D := Fin 2 → ℤ

/-- Centred 2D Fourier box `[-L, L]² ⊆ ℤ²`. -/
def squareBox2D (L : ℕ) : Finset WaveVec2D :=
  Fintype.piFinset fun _ : Fin 2 => Icc (-(L : ℤ)) (L : ℤ)

/-- Scalar complex Fourier vorticity amplitude field on `[-L, L]²`. -/
abbrev VorticityField2D (L : ℕ) := squareBox2D L → ℂ

/-- Two-dimensional integer cross product `p₀ q₁ - p₁ q₀`. -/
def cross2D (p q : WaveVec2D) : ℤ :=
  p 0 * q 1 - p 1 * q 0

/-- Squared Euclidean wavenumber `|k|² = k₀² + k₁²` in `ℤ`. -/
def normSq2D (k : WaveVec2D) : ℤ :=
  k 0 * k 0 + k 1 * k 1

/-- Ordered 2D Fourier–Galerkin vorticity advection `{Δ⁻¹ u, v}` on `[-L, L]²`:
`euler2DAdvect L u v r = ∑_{p + q = r} ((p × q) / |p|²) u_p v_q`
(at `p = 0`, division by `(0 : ℂ)` yields `0`, matching zero mean streamfunction). -/
noncomputable def euler2DAdvect (L : ℕ) (u v : VorticityField2D L)
    (r : squareBox2D L) : ℂ :=
  ∑ p : squareBox2D L, ∑ q : squareBox2D L,
    if p.1 + q.1 = r.1 then ((cross2D p.1 q.1 : ℂ) / (normSq2D p.1 : ℂ)) * u p * v q else 0

/-- Output flattening image of `euler2DAdvect L`. -/
noncomputable def euler2DOutputImage (L : ℕ) : Submodule ℂ (VorticityField2D L) :=
  Submodule.span ℂ
    (Set.range fun uv : VorticityField2D L × VorticityField2D L => euler2DAdvect L uv.1 uv.2)

theorem squareBox2D_card (L : ℕ) : (squareBox2D L).card = (2 * L + 1) ^ 2 := by
  have h : (2 * (L : ℤ) + 1).toNat = 2 * L + 1 := by omega
  simp [squareBox2D, Fintype.card_piFinset, Int.card_Icc,
    show (L : ℤ) + 1 - -(L : ℤ) = 2 * (L : ℤ) + 1 by ring, h]

private theorem squareBox2D_bounds {L : ℕ} (k : squareBox2D L) (j : Fin 2) :
    -(L : ℤ) ≤ k.1 j ∧ k.1 j ≤ (L : ℤ) := by
  simpa only [squareBox2D, Fintype.mem_piFinset, mem_Icc] using
    (Fintype.mem_piFinset.mp k.2 j)

/-- With padding `m > 3L`, modular equality of retained 2D triads is exact equality. -/
theorem euler2D_dealias {L m : ℕ} (hm : 3 * L < m) (p q r : squareBox2D L) :
    (∀ j : Fin 2, (m : ℤ) ∣ p.1 j + q.1 j - r.1 j) ↔ p.1 + q.1 = r.1 := by
  constructor
  · intro h
    funext j
    have hp := squareBox2D_bounds p j
    have hq := squareBox2D_bounds q j
    have hr := squareBox2D_bounds r j
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h j) (by simp; omega)
    change p.1 j + q.1 j = r.1 j
    omega
  · intro h j
    have hj : p.1 j + q.1 j = r.1 j := congrFun h j
    rw [hj, sub_self]
    exact dvd_zero _

private abbrev Grid2D (m : ℕ) := Fin 2 → Fin m

private noncomputable def char2D {m : ℕ} (ζ : ℂ) (x : Grid2D m) (k : WaveVec2D) : ℂ :=
  ∏ j : Fin 2, (ζ ^ k j) ^ (x j).val

private theorem char2D_add {m : ℕ} {ζ : ℂ} (hζ : ζ ≠ 0)
    (x : Grid2D m) (p q : WaveVec2D) :
    char2D ζ x (p + q) = char2D ζ x p * char2D ζ x q := by
  simp [char2D, zpow_add₀ hζ, mul_pow, Finset.prod_mul_distrib]

private theorem sum_char2D_axis {m : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (d : ℤ) :
    (∑ t : Fin m, (ζ ^ d) ^ t.val) = if (m : ℤ) ∣ d then (m : ℂ) else 0 := by
  by_cases hd : (m : ℤ) ∣ d
  · simp [hd, (hζ.zpow_eq_one_iff_dvd d).mpr hd]
  · have hne : ζ ^ d ≠ 1 := fun h => hd ((hζ.zpow_eq_one_iff_dvd d).mp h)
    have hp : (ζ ^ d) ^ m = 1 := by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast,
        hζ.pow_eq_one, _root_.one_zpow]
    rw [ite_eq_right hd, Fin.sum_univ_eq_sum_range]
    exact (mul_eq_zero.mp (by rw [geom_sum_mul, hp, sub_self])).resolve_right (sub_ne_zero.mpr hne)

private theorem sum_char2D {m : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (k : WaveVec2D) :
    (∑ x : Grid2D m, char2D ζ x k) =
      if ∀ j : Fin 2, (m : ℤ) ∣ k j then (m : ℂ) ^ 2 else 0 := by
  classical
  unfold char2D
  rw [← Fintype.prod_sum (fun (j : Fin 2) (t : Fin m) => (ζ ^ k j) ^ t.val)]
  simp_rw [sum_char2D_axis hζ]
  split_ifs with h
  · simp [h]
  · push Not at h
    obtain ⟨j, hj⟩ := h
    exact Finset.prod_eq_zero (mem_univ j) (ite_eq_right hj)

private noncomputable def readout2D {m : ℕ} (ζ : ℂ) (x : Grid2D m) (r : WaveVec2D) : ℂ :=
  ((m : ℂ) ^ 2)⁻¹ * char2D ζ x (-r)

private theorem padded_kernel2D {L m : ℕ} (hm : 3 * L < m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) (hζ₀ : ζ ≠ 0) (p q r : squareBox2D L) :
    (∑ x : Grid2D m, char2D ζ x p.1 * char2D ζ x q.1 * readout2D ζ x r.1) =
      if p.1 + q.1 = r.1 then 1 else 0 := by
  have hm₀ : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm (x : Grid2D m) :
      char2D ζ x p.1 * char2D ζ x q.1 * readout2D ζ x r.1 =
        ((m : ℂ) ^ 2)⁻¹ * char2D ζ x (p.1 + q.1 + -r.1) := by
    simp only [readout2D, char2D_add hζ₀]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, sum_char2D hζ]
  change ((m : ℂ) ^ 2)⁻¹ * (if ∀ j : Fin 2, (m : ℤ) ∣ p.1 j + q.1 j - r.1 j
    then (m : ℂ) ^ 2 else 0) = _
  by_cases h : p.1 + q.1 = r.1
  · simp [h, (euler2D_dealias hm p q r).mpr h, hm₀]
  · simp [h, mt (euler2D_dealias hm p q r).mp h]

private noncomputable def weightedEval2D (L : ℕ) (c : squareBox2D L → ℂ) :
    VorticityField2D L →ₗ[ℂ] ℂ :=
  ∑ k : squareBox2D L, c k • (LinearMap.proj k : VorticityField2D L →ₗ[ℂ] ℂ)

private theorem weightedEval2D_apply (L : ℕ) (c : squareBox2D L → ℂ) (u : VorticityField2D L) :
    weightedEval2D L c u = ∑ k : squareBox2D L, c k * u k := by
  simp [weightedEval2D, LinearMap.sum_apply]

/-- **2D Euler dealiased Galerkin upper bound**: at any padding size `m > 3L`, the
2D Fourier–Galerkin vorticity advection has separated rank at most `2 m²` (two scalar
products `ψ_x ω_y` and `-ψ_y ω_x` per physical grid point). -/
theorem euler2D_rank_le {L m : ℕ} (hm : 3 * L < m) :
    Whole.Separated ℂ (euler2DAdvect L) (Fin (2 * m ^ 2)) := by
  classical
  have hcard : Fintype.card (Grid2D m × Fin 2) = 2 * m ^ 2 := by
    simp [Fintype.card_prod]
    ring
  refine Whole.separated_reindex ℂ ((Fintype.equivFin _).trans (finCongr hcard)) ?_
  let ζ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m (by omega)
  have hζ₀ : ζ ≠ 0 := Complex.exp_ne_zero _
  let uCoeff (t : Grid2D m × Fin 2) (p : squareBox2D L) : ℂ :=
    char2D ζ t.1 p.1 * ((p.1 t.2 : ℂ) / (normSq2D p.1 : ℂ))
  let vCoeff (t : Grid2D m × Fin 2) (q : squareBox2D L) : ℂ :=
    char2D ζ t.1 q.1 * (if t.2 = 0 then (q.1 1 : ℂ) else -(q.1 0 : ℂ))
  refine ⟨fun t => weightedEval2D L (uCoeff t),
    fun t => weightedEval2D L (vCoeff t),
    fun t r => readout2D ζ t.1 r.1, ?_⟩
  intro u v
  funext r
  symm
  simp only [Fintype.sum_prod_type, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    weightedEval2D_apply]
  have hpoint (x : Grid2D m) :
      (∑ s : Fin 2, (∑ p, uCoeff (x, s) p * u p) * (∑ q, vCoeff (x, s) q * v q)) *
        readout2D ζ x r.1 =
      ∑ p : squareBox2D L, ∑ q : squareBox2D L,
        (((cross2D p.1 q.1 : ℂ) / (normSq2D p.1 : ℂ)) * u p * v q) *
          (char2D ζ x p.1 * char2D ζ x q.1 * readout2D ζ x r.1) := by
    rw [Fin.sum_univ_two, add_mul]
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp [uCoeff, vCoeff, cross2D]
    push_cast
    ring
  simp_rw [← Finset.sum_mul, hpoint]
  rw [Finset.sum_comm]
  unfold euler2DAdvect
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.mul_sum, padded_kernel2D hm hζ hζ₀]
  simp only [mul_ite, mul_one, mul_zero]

private theorem euler2DAdvect_single_pair {L : ℕ} (p q r : squareBox2D L)
    (hpq : p.1 + q.1 = r.1) (c : ℂ) :
    euler2DAdvect L (Pi.single p 1) (Pi.single q c) =
      Pi.single r (((cross2D p.1 q.1 : ℂ) / (normSq2D p.1 : ℂ)) * c) := by
  classical
  funext k
  unfold euler2DAdvect
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · rw [Pi.single_eq_same, Pi.single_eq_same, hpq]
      by_cases hkr : k = r
      · subst hkr; simp
      · have hne : r.1 ≠ k.1 := fun h => hkr (Subtype.ext h.symm)
        simp [hne, Pi.single_eq_of_ne hkr]
    · intro q' _ hq'
      rw [Pi.single_eq_of_ne hq']
      split_ifs <;> simp
    · simp
  · intro p' _ hp'
    refine Finset.sum_eq_zero fun q' _ => ?_
    rw [Pi.single_eq_of_ne hp']
    split_ifs <;> simp
  · simp

private theorem single_mem_euler2DOutputImage {L : ℕ} (hL : 0 < L)
    (r : squareBox2D L) (hr : r.1 ≠ 0) :
    Pi.single r (1 : ℂ) ∈ euler2DOutputImage L := by
  have hb0 := squareBox2D_bounds r 0
  have hb1 := squareBox2D_bounds r 1
  have mkMem (a b : ℤ) (ha : -(L : ℤ) ≤ a ∧ a ≤ L) (hb : -(L : ℤ) ≤ b ∧ b ≤ L) :
      (![a, b] : WaveVec2D) ∈ squareBox2D L := by
    simp only [squareBox2D, Fintype.mem_piFinset, mem_Icc]
    intro j; fin_cases j <;> simpa
  suffices hex : ∃ p q : squareBox2D L,
      p.1 + q.1 = r.1 ∧ normSq2D p.1 = 1 ∧ cross2D p.1 q.1 ≠ 0 by
    obtain ⟨p, q, hpq, hnorm, hcr⟩ := hex
    have hcrC : (cross2D p.1 q.1 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hcr
    apply Submodule.subset_span
    refine ⟨(Pi.single p 1, Pi.single q (cross2D p.1 q.1 : ℂ)⁻¹), ?_⟩
    dsimp only
    rw [euler2DAdvect_single_pair p q r hpq, hnorm, Int.cast_one, div_one, mul_inv_cancel₀ hcrC]
  by_cases hr1 : r.1 1 ≠ 0
  · by_cases hr0 : -(L : ℤ) < r.1 0
    · refine ⟨⟨![1, 0], mkMem 1 0 (by omega) (by omega)⟩,
        ⟨![r.1 0 - 1, r.1 1], mkMem _ _ (by omega) hb1⟩, ?_, ?_, ?_⟩
      · funext j; fin_cases j <;> simp
      · simp [normSq2D]
      · simpa [cross2D] using hr1
    · have hr0_eq : r.1 0 = -(L : ℤ) := by omega
      refine ⟨⟨![-1, 0], mkMem (-1) 0 (by omega) (by omega)⟩,
        ⟨![-(L : ℤ) + 1, r.1 1], mkMem _ _ (by omega) hb1⟩, ?_, ?_, ?_⟩
      · funext j; fin_cases j <;> simp [hr0_eq]
      · simp [normSq2D]
      · simp [cross2D, hr1]
  · push Not at hr1
    have hr0 : r.1 0 ≠ 0 := by
      intro h0
      apply hr
      funext j; fin_cases j <;> simp [h0, hr1]
    refine ⟨⟨![0, 1], mkMem 0 1 (by omega) (by omega)⟩,
      ⟨![r.1 0, -1], mkMem _ _ hb0 (by omega)⟩, ?_, ?_, ?_⟩
    · funext j; fin_cases j <;> simp [hr1]
    · simp [normSq2D]
    · simp [cross2D, hr0]

/-- Every nonzero Fourier mode in `[-L, L]²` lies in `euler2DOutputImage L`, so the
output cut has dimension at least `(2L + 1)² - 1`. -/
theorem euler2D_cut_ge (L : ℕ) :
    (squareBox2D L).card - 1 ≤ Module.finrank ℂ (euler2DOutputImage L) := by
  classical
  by_cases hL : 0 < L
  · let z : squareBox2D L := ⟨0, by simp [squareBox2D, Fintype.mem_piFinset]⟩
    let S : Finset (squareBox2D L) := (univ : Finset (squareBox2D L)).erase z
    let f : (S → ℂ) →ₗ[ℂ] VorticityField2D L :=
      { toFun := fun x k => if hk : k ∈ S then x ⟨k, hk⟩ else 0
        map_add' := fun x y => by ext k; by_cases hk : k ∈ S <;> simp [hk]
        map_smul' := fun c x => by ext k; by_cases hk : k ∈ S <;> simp [hk] }
    have hmem (x : S → ℂ) : f x ∈ euler2DOutputImage L := by
      rw [← Finset.univ_sum_single (f x)]
      apply Submodule.sum_mem
      intro k _
      by_cases hk : k ∈ S
      · have hkz : k ≠ z := (mem_erase.mp hk).1
        have hk0 : k.1 ≠ 0 := fun h => hkz (Subtype.ext h)
        have hfx : Pi.single k (f x k) = f x k • Pi.single k (1 : ℂ) := by
          ext r; simp [Pi.single_apply]
        rw [hfx]
        exact Submodule.smul_mem _ _ (single_mem_euler2DOutputImage hL k hk0)
      · have hfx0 : f x k = 0 := by simp [f, hk]
        simp [hfx0]
    have hinj : Function.Injective (f.codRestrict _ hmem) := by
      intro x y h
      funext s
      have hs := congrFun (congrArg Subtype.val h) s.1
      simpa [f, s.2] using hs
    have hfin := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hfin
    have hcardS : S.card = (squareBox2D L).card - 1 := by
      dsimp [S]
      rw [Finset.card_erase_of_mem (Finset.mem_attach _ z), Finset.card_attach]
    omega
  · have hL0 : L = 0 := by omega
    subst hL0
    rw [squareBox2D_card]
    simp

/-- Every separated decomposition of `euler2DAdvect L` uses at least as many products as
the output cut dimension. -/
theorem euler2D_outputCut_le_of_separated {L n : ℕ}
    (h : Whole.Separated ℂ (euler2DAdvect L) (Fin n)) :
    Module.finrank ℂ (euler2DOutputImage L) ≤ n := by
  obtain ⟨u, v, w, hw⟩ := h
  have hspan : euler2DOutputImage L ≤ Submodule.span ℂ (Set.range w) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a, b⟩, rfl⟩
    change euler2DAdvect L a b ∈ Submodule.span ℂ (Set.range w)
    rw [hw]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact (Submodule.finrank_mono hspan).trans
    (by simpa [Set.finrank] using finrank_range_le_card (R := ℂ) w)

private theorem square_padding_bound {L : ℕ} (hL : 0 < L) :
    2 * (3 * L + 1) ^ 2 ≤ 5 * ((squareBox2D L).card - 1) := by
  rw [squareBox2D_card]
  have h1 : 1 ≤ (2 * L + 1) ^ 2 := by nlinarith
  have h2 : 2 * (3 * L + 1) ^ 2 + 5 ≤ 5 * (2 * L + 1) ^ 2 := by nlinarith
  omega

/-- **2D Euler Galerkin has no exponent excess over its output cut**: at every cutoff `L`,
the exact separated rank of `euler2DAdvect L` is at most `5` times the output cut. -/
theorem euler2D_no_excess (L : ℕ) :
    ∃ n ≤ 5 * Module.finrank ℂ (euler2DOutputImage L),
      Whole.Separated ℂ (euler2DAdvect L) (Fin n) := by
  by_cases hL : 0 < L
  · exact ⟨2 * (3 * L + 1) ^ 2,
      (square_padding_bound hL).trans (Nat.mul_le_mul_left _ (euler2D_cut_ge L)),
      euler2D_rank_le (by omega)⟩
  · have hL0 : L = 0 := by omega
    subst hL0
    refine ⟨0, Nat.zero_le _, isEmptyElim, isEmptyElim, isEmptyElim, fun a b => ?_⟩
    have hzero (k : squareBox2D 0) : k.1 = 0 := by
      funext j
      have hb := squareBox2D_bounds k j
      change k.1 j = 0
      omega
    funext r
    simp [euler2DAdvect, hzero, cross2D]

/-- Exact separated rank of 2D Fourier–Galerkin Euler advection has log-ratio exponent `1`
against the output cut (and any intermediate cut bounded above by exact rank). -/
theorem euler2D_log_rank_div_log_cut (rank cut : ℕ → ℕ)
    (hrank : ∀ L, IsLeast {n | Whole.Separated ℂ (euler2DAdvect L) (Fin n)} (rank L))
    (hcut : ∀ L, Module.finrank ℂ (euler2DOutputImage L) ≤ cut L)
    (hcut' : ∀ L, cut L ≤ rank L) :
    Tendsto (fun L => Real.log (rank L : ℝ) / Real.log (cut L : ℝ)) atTop (𝓝 1) := by
  have hbound (L : ℕ) : rank L ≤ 5 * cut L := by
    obtain ⟨n, hn, hs⟩ := euler2D_no_excess L
    exact ((hrank L).2 hs).trans (hn.trans (Nat.mul_le_mul_left _ (hcut L)))
  have hsize (L : ℕ) : L ≤ cut L := by
    have h := (euler2D_cut_ge L).trans (hcut L)
    rw [squareBox2D_card] at h
    have hp : L + 1 ≤ (2 * L + 1) ^ 2 := by nlinarith
    omega
  have hlog : Tendsto (fun L => Real.log (cut L : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp <|
      tendsto_atTop_mono (fun L => by exact_mod_cast hsize L) tendsto_natCast_atTop_atTop
  have hupper : Tendsto (fun L => 1 + Real.log 5 / Real.log (cut L : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := Real.log 5)).div_atTop hlog)
  have hpos : ∀ᶠ L in atTop, 0 < Real.log (cut L : ℝ) := hlog.eventually_gt_atTop 0
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · filter_upwards [hpos] with L hL
    have hc := (Real.log_pos_iff (by positivity)).mp hL
    have hcr : (cut L : ℝ) ≤ rank L := by exact_mod_cast hcut' L
    exact (le_div_iff₀ hL).mpr (by simpa using Real.log_le_log (zero_lt_one.trans hc) hcr)
  · filter_upwards [hpos] with L hL
    have hc := (Real.log_pos_iff (by positivity)).mp hL
    have hcr : (0 : ℝ) < rank L := (zero_lt_one.trans hc).trans_le (by exact_mod_cast hcut' L)
    have hr : (rank L : ℝ) ≤ 5 * cut L := by exact_mod_cast hbound L
    have hh := Real.log_le_log hcr hr
    rw [Real.log_mul (by norm_num) (ne_of_gt (zero_lt_one.trans hc))] at hh
    apply (div_le_iff₀ hL).mpr
    rw [add_mul, one_mul, div_mul_cancel₀ _ hL.ne']
    linarith only [hh]

end Euler2D

/-! ### Section 6: Nahm Vector Field (`T_a' = ½ ε_{abc} [T_b, T_c]`) -/

section Nahm

/-- Matrix triple `(T_1, T_2, T_3)` indexed by `Fin 3` for the Nahm ODE. -/
abbrev NahmTriple (M : ℕ) (K : Type*) := Fin 3 → Square M K

/-- Three-dimensional Levi-Civita alternating symbol `ε_{abc}` on `Fin 3`. -/
def leviCivita3 (a b c : Fin 3) : ℤ :=
  match a.val, b.val, c.val with
  | 0, 1, 2 => 1
  | 1, 2, 0 => 1
  | 2, 0, 1 => 1
  | 0, 2, 1 => -1
  | 2, 1, 0 => -1
  | 1, 0, 2 => -1
  | _, _, _ => 0

/-- Nahm vector field `T_a' = ½ ∑_{b,c} ε_{abc} [T_b, T_c]` on `NahmTriple M K`. -/
noncomputable def nahmField {K : Type*} [Field K] (M : ℕ) (T : NahmTriple M K) :
    NahmTriple M K :=
  fun a => (2 : K)⁻¹ • ∑ b : Fin 3, ∑ c : Fin 3,
    (leviCivita3 a b c : K) • (T b * T c - T c * T b)

/-- Explicit cyclic commutator components of `nahmField`:
`T_0' = [T_1, T_2]`, `T_1' = [T_2, T_0]`, and `T_2' = [T_0, T_1]` whenever `2 ≠ 0`. -/
theorem nahmField_components {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (M : ℕ) (T : NahmTriple M K) :
    nahmField M T 0 = T 1 * T 2 - T 2 * T 1 ∧
    nahmField M T 1 = T 2 * T 0 - T 0 * T 2 ∧
    nahmField M T 2 = T 0 * T 1 - T 1 * T 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext i j
    simp only [nahmField, Fin.sum_univ_three, Matrix.smul_apply,
      Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    dsimp [leviCivita3]
    push_cast
    field_simp [h2]
    ring

/-- Every component of `nahmField M T` is trace-free (`∈ sl_M`). -/
theorem nahmField_trace_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (M : ℕ) (T : NahmTriple M K) (a : Fin 3) :
    Matrix.trace (nahmField M T a) = 0 := by
  obtain ⟨h0, h1, h2c⟩ := nahmField_components h2 M T
  fin_cases a
  · change Matrix.trace (nahmField M T 0) = 0
    rw [h0, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  · change Matrix.trace (nahmField M T 1) = 0
    rw [h1, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  · change Matrix.trace (nahmField M T 2) = 0
    rw [h2c, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

private def nahmPutSlot {K : Type*} [CommRing K] {M : ℕ} (a : Fin 3) :
    Square M K →ₗ[K] NahmTriple M K where
  toFun X b := if b = a then X else 0
  map_add' X Y := by
    funext b
    by_cases h : b = a <;> simp [h]
  map_smul' c X := by
    funext b
    by_cases h : b = a <;> simp [h]

private def nahmReadSlot {K : Type*} [CommRing K] {M : ℕ} (a : Fin 3) :
    NahmTriple M K →ₗ[K] Square M K where
  toFun T := T a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem nahm_restricts_of_commutator {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {M : ℕ} {U V W : Type*} [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (L : U →ₗ[K] Square M K) (R : V →ₗ[K] Square M K) (D₀ : Square M K →ₗ[K] W)
    (B : U → V → W) (hmul : ∀ x y, D₀ (L x * R y - R y * L x) = B x y) :
    let E₁ := (nahmPutSlot (K := K) 0).comp L
    let E₂ := (nahmPutSlot (K := K) 1).comp R
    let D := D₀.comp (nahmReadSlot (K := K) 2)
    (∀ x y (C₃ : Square M K), D (nahmField M (E₁ x + E₂ y + nahmPutSlot 2 C₃)) = B x y) ∧
    (∀ x y, D (nahmField M (E₁ x + E₂ y)) = B x y) ∧
    (∀ x y, D (nahmField M (E₁ x + E₂ y) - nahmField M (E₁ x) - nahmField M (E₂ y)) = B x y) := by
  intro E₁ E₂ D
  have heval_shift (x : U) (y : V) (C₃ : Square M K) :
      D (nahmField M (E₁ x + E₂ y + nahmPutSlot 2 C₃)) = B x y := by
    let T := E₁ x + E₂ y + nahmPutSlot 2 C₃
    have hT0 : T 0 = L x := by simp [T, E₁, E₂, nahmPutSlot]
    have hT1 : T 1 = R y := by simp [T, E₁, E₂, nahmPutSlot]
    have hcomp := (nahmField_components h2 M T).2.2
    change D₀ (nahmField M T 2) = B x y
    rw [hcomp, hT0, hT1, hmul]
  have heval (x : U) (y : V) : D (nahmField M (E₁ x + E₂ y)) = B x y := by
    have h0 : nahmPutSlot (K := K) (M := M) 2 0 = 0 := map_zero _
    simpa [h0] using heval_shift x y 0
  refine ⟨heval_shift, heval, fun x y => ?_⟩
  have hx : D (nahmField M (E₁ x)) = 0 := by
    have h0 : E₂ (0 : V) = 0 := map_zero _
    have hb0 : B x 0 = 0 := by
      rw [← hmul x 0, map_zero, mul_zero, zero_mul, sub_self, map_zero]
    simpa [h0, hb0] using heval x 0
  have hy : D (nahmField M (E₂ y)) = 0 := by
    have h0 : E₁ (0 : U) = 0 := map_zero _
    have hb0 : B 0 y = 0 := by
      rw [← hmul 0 y, map_zero, mul_zero, zero_mul, sub_self, map_zero]
    simpa [h0, hb0] using heval 0 y
  rw [map_sub, map_sub, heval, hx, hy, sub_zero, sub_zero]

/-- **Nahm restriction on `gl_M` triples (`p × M × q` multiplication)**:
fixing `T_3` (`T 2`) to any constant matrix `C₃` (in particular `0`), placing `A` in `T_1`
(`T 0`) and `B` in `T_2` (`T 1`) on disjoint outer index sets `I : Fin p ↪ Fin M` and
`J : Fin q ↪ Fin M`, and reading the `(I, J)` block of `T_3' = [T_1, T_2]` recovers `A * B`
both in one evaluation and in the polarized Nahm tensor. -/
theorem nahm_gl_restricts_matmul {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {M p q : ℕ} (I : Fin p ↪ Fin M) (J : Fin q ↪ Fin M) (apart : ∀ i j, I i ≠ J j) :
    ∃ (E₁ : Matrix (Fin p) (Fin M) K →ₗ[K] NahmTriple M K)
      (E₂ : Matrix (Fin M) (Fin q) K →ₗ[K] NahmTriple M K)
      (D : NahmTriple M K →ₗ[K] Matrix (Fin p) (Fin q) K),
      (∀ A B (C₃ : Square M K),
        D (nahmField M (E₁ A + E₂ B + Pi.single 2 C₃)) = A * B) ∧
      (∀ A B, D (nahmField M (E₁ A + E₂ B)) = A * B) ∧
      (∀ A B, D (nahmField M (E₁ A + E₂ B) - nahmField M (E₁ A) - nahmField M (E₂ B)) =
        A * B) := by
  obtain ⟨L, R, D₀, hLRD⟩ := OmegaMoves.matrixMul_restricts_commutator (K := K) I J apart
  obtain ⟨hshift, heval, hpol⟩ :=
    nahm_restricts_of_commutator h2 L R D₀ (fun A B => A * B) hLRD
  refine ⟨(nahmPutSlot 0).comp L, (nahmPutSlot 1).comp R, D₀.comp (nahmReadSlot 2),
    fun A B C₃ => ?_, heval, hpol⟩
  have hsingle : (Pi.single (2 : Fin 3) C₃ : NahmTriple M K) = nahmPutSlot 2 C₃ := by
    funext b
    by_cases hb : b = 2
    · subst hb; simp [nahmPutSlot]
    · simp [nahmPutSlot, hb]
  rw [hsingle]
  exact hshift A B C₃

/-- **Nahm staircase restriction on `sl_M` triples (`p × m × q`, `p + m + q = M`)**:
all components of `E₁ A` and `E₂ B` are trace-free (`∈ sl_M`), and reading the `(1, 3)` block
of `T_3' = [T_1, T_2]` recovers `A * B` for any constant `C₃` (in particular any `C₃ ∈ sl_M`),
as well as from one evaluation at `C₃ = 0` and from the polarized Nahm tensor. -/
theorem nahm_sl_staircase_restricts_matmul {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {p m q M : ℕ} (hM : p + m + q = M) :
    ∃ (E₁ : Matrix (Fin p) (Fin m) K →ₗ[K] NahmTriple M K)
      (E₂ : Matrix (Fin m) (Fin q) K →ₗ[K] NahmTriple M K)
      (D : NahmTriple M K →ₗ[K] Matrix (Fin p) (Fin q) K),
      (∀ A a, Matrix.trace (E₁ A a) = 0) ∧
      (∀ B a, Matrix.trace (E₂ B a) = 0) ∧
      (∀ A B (C₃ : Square M K),
        D (nahmField M (E₁ A + E₂ B + Pi.single 2 C₃)) = A * B) ∧
      (∀ A B, D (nahmField M (E₁ A + E₂ B)) = A * B) ∧
      (∀ A B, D (nahmField M (E₁ A + E₂ B) - nahmField M (E₁ A) - nahmField M (E₂ B)) =
        A * B) := by
  obtain ⟨L, R, D₀, htrL, htrR, hLRD⟩ := sl_restricts_matmul (K := K) hM
  obtain ⟨hshift, heval, hpol⟩ :=
    nahm_restricts_of_commutator h2 L R D₀ (fun A B => A * B) hLRD
  refine ⟨(nahmPutSlot 0).comp L, (nahmPutSlot 1).comp R, D₀.comp (nahmReadSlot 2),
    fun A a => ?_, fun B a => ?_, fun A B C₃ => ?_, heval, hpol⟩
  · simp only [LinearMap.comp_apply, nahmPutSlot, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs
    · exact htrL A
    · simp
  · simp only [LinearMap.comp_apply, nahmPutSlot, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs
    · exact htrR B
    · simp
  · have hsingle : (Pi.single (2 : Fin 3) C₃ : NahmTriple M K) = nahmPutSlot 2 C₃ := by
      funext b
      by_cases hb : b = 2
      · subst hb; simp [nahmPutSlot]
      · simp [nahmPutSlot, hb]
    rw [hsingle]
    exact hshift A B C₃

/-- **Nahm two-block square restriction on `sl_M` triples (`N × N × N` whenever `2 * N ≤ M`)**:
placing `A` in off-diagonal block `(1, 2)` of `T_1`, `B` in off-diagonal block `(2, 1)` of
`T_2`, fixing `T_3 = C₃` (e.g. `0` or `diag(I_N, -I_N, 0) ∈ sl_M`), and reading block `(1, 1)`
of `T_3' = [T_1, T_2]` recovers `N × N × N` matrix multiplication `A * B` on trace-free
`sl_M` triples. -/
theorem nahm_sl_restricts_square_matmul {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {N M : ℕ} (hNM : 2 * N ≤ M) :
    ∃ (E₁ E₂ : Square N K →ₗ[K] NahmTriple M K)
      (D : NahmTriple M K →ₗ[K] Square N K),
      (∀ A a, Matrix.trace (E₁ A a) = 0) ∧
      (∀ B a, Matrix.trace (E₂ B a) = 0) ∧
      (∀ A B (C₃ : Square M K),
        D (nahmField M (E₁ A + E₂ B + Pi.single 2 C₃)) = A * B) ∧
      (∀ A B, D (nahmField M (E₁ A + E₂ B)) = A * B) ∧
      (∀ A B, D (nahmField M (E₁ A + E₂ B) - nahmField M (E₁ A) - nahmField M (E₂ B)) =
        A * B) := by
  let I : Fin N ↪ Fin M :=
    ⟨fun i => ⟨i.val, by omega⟩, fun i₁ i₂ h => Fin.ext (Fin.mk.inj h)⟩
  let J : Fin N ↪ Fin M :=
    ⟨fun j => ⟨N + j.val, by omega⟩, fun j₁ j₂ h => by
      have hv := Fin.mk.inj h
      exact Fin.ext (by omega)⟩
  have apart : ∀ i j, I i ≠ J j := by
    intro i j h
    have hv := congrArg Fin.val h
    change i.val = N + j.val at hv
    omega
  let U₁ := rowSelector (R := K) I
  let U₂ := rowSelector (R := K) J
  have h11 : U₁ * U₁ᵀ = 1 := selector_self I
  have h22 : U₂ * U₂ᵀ = 1 := selector_self J
  have h12 : U₁ * U₂ᵀ = 0 := selector_orth _ _ apart
  let L : Square N K →ₗ[K] Square M K :=
    { toFun := fun A => U₁ᵀ * A * U₂
      map_add' := by intros; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := by intros; simp }
  let R : Square N K →ₗ[K] Square M K :=
    { toFun := fun B => U₂ᵀ * B * U₁
      map_add' := by intros; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := by intros; simp }
  let D₀ : Square M K →ₗ[K] Square N K :=
    { toFun := fun C => U₁ * C * U₁ᵀ
      map_add' := by intros; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := by intros; simp }
  have hLRD (A B : Square N K) : D₀ (L A * R B - R B * L A) = A * B := by
    change U₁ * ((U₁ᵀ * A * U₂) * (U₂ᵀ * B * U₁) - (U₂ᵀ * B * U₁) * (U₁ᵀ * A * U₂)) * U₁ᵀ = A * B
    have hfwd : U₁ * ((U₁ᵀ * A * U₂) * (U₂ᵀ * B * U₁)) * U₁ᵀ = A * B := by
      calc _ = (U₁ * U₁ᵀ) * A * (U₂ * U₂ᵀ) * B * (U₁ * U₁ᵀ) := by simp only [Matrix.mul_assoc]
        _ = A * B := by simp [h11, h22]
    have hrev : U₁ * ((U₂ᵀ * B * U₁) * (U₁ᵀ * A * U₂)) * U₁ᵀ = 0 := by
      calc _ = (U₁ * U₂ᵀ) * B * U₁ * U₁ᵀ * A * U₂ * U₁ᵀ := by simp only [Matrix.mul_assoc]
        _ = 0 := by simp [h12]
    rw [Matrix.mul_sub, Matrix.sub_mul, hfwd, hrev, sub_zero]
  obtain ⟨hshift, heval, hpol⟩ :=
    nahm_restricts_of_commutator h2 L R D₀ (fun A B => A * B) hLRD
  refine ⟨(nahmPutSlot 0).comp L, (nahmPutSlot 1).comp R, D₀.comp (nahmReadSlot 2),
    fun A a => ?_, fun B a => ?_, fun A B C₃ => ?_, heval, hpol⟩
  · simp only [LinearMap.comp_apply, nahmPutSlot, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs
    · exact offDiagBlock_trace_zero _ _ apart A
    · simp
  · simp only [LinearMap.comp_apply, nahmPutSlot, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs
    · exact offDiagBlock_trace_zero _ _ (fun j i h => apart i j h.symm) B
    · simp
  · have hsingle : (Pi.single (2 : Fin 3) C₃ : NahmTriple M K) = nahmPutSlot 2 C₃ := by
      funext b
      by_cases hb : b = 2
      · subst hb; simp [nahmPutSlot]
      · simp [nahmPutSlot, hb]
    rw [hsingle]
    exact hshift A B C₃

/-- Direct `N × N × N` specialization on `sl_{2N}` triples (`M = 2 * N`). -/
theorem nahm_sl_two_mul_restricts_matmul {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (N : ℕ) :
    ∃ (E₁ E₂ : Square N K →ₗ[K] NahmTriple (2 * N) K)
      (D : NahmTriple (2 * N) K →ₗ[K] Square N K),
      (∀ A a, Matrix.trace (E₁ A a) = 0) ∧
      (∀ B a, Matrix.trace (E₂ B a) = 0) ∧
      (∀ A B (C₃ : Square (2 * N) K),
        D (nahmField (2 * N) (E₁ A + E₂ B + Pi.single 2 C₃)) = A * B) ∧
      (∀ A B, D (nahmField (2 * N) (E₁ A + E₂ B)) = A * B) ∧
      (∀ A B,
        D (nahmField (2 * N) (E₁ A + E₂ B) - nahmField (2 * N) (E₁ A) -
          nahmField (2 * N) (E₂ B)) = A * B) :=
  nahm_sl_restricts_square_matmul h2 le_rfl

private def nahmCycFirst : Fin 3 → Fin 3 := ![1, 2, 0]
private def nahmCycSecond : Fin 3 → Fin 3 := ![2, 0, 1]

private theorem nahmField_upper {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {M : ℕ} {ι : Type} [Fintype ι]
    (scheme : Whole.Separated K (Whole.matMul M K) ι) :
    Whole.ProductForm K (nahmField (K := K) M) (Fin 3 × (ι ⊕ ι)) := by
  obtain ⟨u, v, w, law⟩ := scheme
  refine ⟨fun t => Sum.elim
      (fun i => (u i).comp (nahmReadSlot (K := K) (nahmCycFirst t.1)))
      (fun i => (u i).comp (nahmReadSlot (K := K) (nahmCycSecond t.1))) t.2,
    fun t => Sum.elim
      (fun i => (v i).comp (nahmReadSlot (K := K) (nahmCycSecond t.1)))
      (fun i => (v i).comp (nahmReadSlot (K := K) (nahmCycFirst t.1))) t.2,
    fun t => Sum.elim
      (fun i => nahmPutSlot (K := K) t.1 (w i))
      (fun i => -nahmPutSlot (K := K) t.1 (w i)) t.2,
    fun T => ?_⟩
  obtain ⟨h0, h1, h2c⟩ := nahmField_components h2 M T
  funext a
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    LinearMap.comp_apply, nahmReadSlot, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.sum_apply, Pi.smul_apply, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib,
    Finset.sum_add_distrib]
  rw [Finset.sum_eq_single a]
  · have hfirst (b c : Fin 3) :
        T b * T c - T c * T b =
          (∑ i : ι, (u i (T b) * v i (T c)) • w i) +
            -(∑ i : ι, (u i (T c) * v i (T b)) • w i) := by
      have hm1 : T b * T c = ∑ i : ι, (u i (T b) * v i (T c)) • w i := law (T b) (T c)
      have hm2 : T c * T b = ∑ i : ι, (u i (T c) * v i (T b)) • w i := law (T c) (T b)
      rw [hm1, hm2, sub_eq_add_neg]
    fin_cases a
    · change nahmField M T 0 = _
      rw [h0]
      simp [nahmCycFirst, nahmCycSecond, nahmPutSlot, hfirst 1 2]
    · change nahmField M T 1 = _
      rw [h1]
      simp [nahmCycFirst, nahmCycSecond, nahmPutSlot, hfirst 2 0]
    · change nahmField M T 2 = _
      rw [h2c]
      simp [nahmCycFirst, nahmCycSecond, nahmPutSlot, hfirst 0 1]
  · intro s _ hsa
    have hput0 (X : Square M K) : nahmPutSlot s X a = 0 := by
      simp [nahmPutSlot, hsa.symm]
    simp [hput0]
  · simp

/-- **Multiplicative complexity sandwich for the Nahm vector field (`nahmField M`)**:
`R(MM ⌊M/2⌋) ≤ 2 L(nahmField M)` and `L(nahmField M) ≤ 6 R(MM M)`, forcing exponent `ω`. -/
theorem nahm_quadraticCount_bounds {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (M : ℕ) :
    Whole.separatedRank K (M / 2) ≤ 2 * Whole.quadraticCount K (nahmField (K := K) M) ∧
    Whole.quadraticCount K (nahmField (K := K) M) ≤ 6 * Whole.separatedRank K M := by
  have hne : ∃ d, d ∈ {d | ∃ (ι : Type) (_ : Fintype ι),
      Fintype.card ι = d ∧ Whole.ProductForm K (nahmField (K := K) M) ι} :=
    ⟨_, _, inferInstance, rfl, nahmField_upper h2 (Whole.separated_naive K M)⟩
  constructor
  · obtain ⟨E₁, E₂, D, _, _, _, _, hpol⟩ :=
      nahm_sl_restricts_square_matmul (K := K) h2 (Nat.mul_div_le M 2)
    obtain ⟨ι, hι, hcard, scheme⟩ := Nat.sInf_mem hne
    let _ : Fintype ι := hι
    change Fintype.card ι = Whole.quadraticCount K (nahmField (K := K) M) at hcard
    obtain ⟨p, q, w, form⟩ := Whole.product_reindex K (Fintype.equivFin ι) scheme
    obtain ⟨u, v, out, sep⟩ := Whole.side_polar_product_count p q w (nahmField (K := K) M)
      form E₁ E₂ D (Whole.matMul (M / 2) K) (fun X Y => (hpol X Y).symm)
    have hle : Whole.separatedRank K (M / 2) ≤ Fintype.card ι + Fintype.card ι := by
      apply Nat.sInf_le
      exact ⟨Fin (Fintype.card ι) ⊕ Fin (Fintype.card ι), inferInstance, by simp, ⟨u, v, out, sep⟩⟩
    omega
  · obtain ⟨ι, hι, hcard, scheme⟩ := Nat.sInf_mem ⟨_, Whole.separatedRank_nonempty K M⟩
    let _ : Fintype ι := hι
    change Fintype.card ι = Whole.separatedRank K M at hcard
    have hle : Whole.quadraticCount K (nahmField (K := K) M) ≤
        3 * (Fintype.card ι + Fintype.card ι) := by
      apply Nat.sInf_le
      exact ⟨Fin 3 × (ι ⊕ ι), inferInstance, by simp, nahmField_upper h2 scheme⟩
    omega

end Nahm

end Unification.BracketClassification

#print axioms Unification.BracketClassification.cross3_apply_zero
#print axioms Unification.BracketClassification.cross3_apply_one
#print axioms Unification.BracketClassification.cross3_apply_two
#print axioms Unification.BracketClassification.cross3_antisymm
#print axioms Unification.BracketClassification.cross3_self
#print axioms Unification.BracketClassification.cross3_zero_right
#print axioms Unification.BracketClassification.cross3_add_left
#print axioms Unification.BracketClassification.cross3_add_right
#print axioms Unification.BracketClassification.cross3_neg_left
#print axioms Unification.BracketClassification.cross3_neg_right
#print axioms Unification.BracketClassification.cross3_smul_left
#print axioms Unification.BracketClassification.cross3_smul_right
#print axioms Unification.BracketClassification.cross3_sum_right
#print axioms Unification.BracketClassification.so3BankBracket_skew
#print axioms Unification.BracketClassification.so3BankBracket_jacobi
#print axioms Unification.BracketClassification.rigidBodyCasimir_taylor
#print axioms Unification.BracketClassification.rigidBodyCasimir_poisson_zero
#print axioms Unification.BracketClassification.rigidBodyCasimirDiff_linearIndependent
#print axioms Unification.BracketClassification.rigidBodyCasimirVec_surjective_nonneg
#print axioms Unification.BracketClassification.so3BankBracket_rank_le
#print axioms Unification.BracketClassification.so3BankField_productForm
#print axioms Unification.BracketClassification.casimirs_do_not_force_cost
#print axioms Unification.BracketClassification.staircase_apart₁₂
#print axioms Unification.BracketClassification.staircase_apart₂₃
#print axioms Unification.BracketClassification.staircase_apart₁₃
#print axioms Unification.BracketClassification.selector_self
#print axioms Unification.BracketClassification.selector_orth
#print axioms Unification.BracketClassification.offDiagBlock_diag_zero
#print axioms Unification.BracketClassification.offDiagBlock_trace_zero
#print axioms Unification.BracketClassification.sl_restricts_matmul
#print axioms Unification.BracketClassification.skew_restricts_matmul
#print axioms Unification.BracketClassification.selector_conjTranspose
#print axioms Unification.BracketClassification.selector_transpose_conjTranspose
#print axioms Unification.BracketClassification.specialUnitary_restricts_matmul
#print axioms Unification.BracketClassification.specialUnitary_restricts_real_matmul
#print axioms Unification.BracketClassification.symplectic_restricts_matmul
#print axioms Unification.BracketClassification.doubleCommutator_shift_decomp
#print axioms Unification.BracketClassification.double_commutator_restricts_matmul
#print axioms Unification.BracketClassification.double_commutator_hermitian_restricts_matmul
#print axioms Unification.BracketClassification.double_commutator_linearized_rank_ge
#print axioms Unification.BracketClassification.sum_succ_left
#print axioms Unification.BracketClassification.sum_pred_left
#print axioms Unification.BracketClassification.sum_succ_right
#print axioms Unification.BracketClassification.sum_pred_right
#print axioms Unification.BracketClassification.todaLax_at_succ_self
#print axioms Unification.BracketClassification.todaLax_at_self_succ
#print axioms Unification.BracketClassification.todaLax_at_pred_self
#print axioms Unification.BracketClassification.todaLax_at_self_pred
#print axioms Unification.BracketClassification.todaLax_far
#print axioms Unification.BracketClassification.toda_lax_commutator
#print axioms Unification.BracketClassification.toda_trace_powers_conserved
#print axioms Unification.BracketClassification.todaRHS_productForm
#print axioms Unification.BracketClassification.toda_rhs_linear_cost
#print axioms Unification.BracketClassification.squareBox2D_card
#print axioms Unification.BracketClassification.squareBox2D_bounds
#print axioms Unification.BracketClassification.euler2D_dealias
#print axioms Unification.BracketClassification.char2D_add
#print axioms Unification.BracketClassification.sum_char2D_axis
#print axioms Unification.BracketClassification.sum_char2D
#print axioms Unification.BracketClassification.padded_kernel2D
#print axioms Unification.BracketClassification.weightedEval2D_apply
#print axioms Unification.BracketClassification.euler2D_rank_le
#print axioms Unification.BracketClassification.euler2DAdvect_single_pair
#print axioms Unification.BracketClassification.single_mem_euler2DOutputImage
#print axioms Unification.BracketClassification.euler2D_cut_ge
#print axioms Unification.BracketClassification.euler2D_outputCut_le_of_separated
#print axioms Unification.BracketClassification.square_padding_bound
#print axioms Unification.BracketClassification.euler2D_no_excess
#print axioms Unification.BracketClassification.euler2D_log_rank_div_log_cut
#print axioms Unification.BracketClassification.nahmField_components
#print axioms Unification.BracketClassification.nahmField_trace_zero
#print axioms Unification.BracketClassification.nahm_restricts_of_commutator
#print axioms Unification.BracketClassification.nahm_gl_restricts_matmul
#print axioms Unification.BracketClassification.nahm_sl_staircase_restricts_matmul
#print axioms Unification.BracketClassification.nahm_sl_restricts_square_matmul
#print axioms Unification.BracketClassification.nahm_sl_two_mul_restricts_matmul
#print axioms Unification.BracketClassification.nahmField_upper
#print axioms Unification.BracketClassification.nahm_quadraticCount_bounds
