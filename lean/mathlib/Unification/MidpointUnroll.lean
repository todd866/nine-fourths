import Unification.ZeitlinIntegrators
import Unification.ZeitlinExcess
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Fixed-Iteration Modin–Viviani Isospectral Midpoint Unrolling and Complexity Floor

Machine-checked formalization showing that every fixed-`k` Picard unrolling of the
Modin–Viviani implicit isospectral midpoint step inherits the matrix-multiplication
lower bound with exponent `ω`:

1. **All-`k` Picard and Midpoint Jets (`picardIter_h_jet`, `midpointUnroll_h_jet`,
   `midpointUnroll_scale_jet`, `midpointPoly_coeff_one`):**
   - Exact fixed-point characterization of `picardStep` for `(1 - (h/2) P) Z (1 + (h/2) P) = W`.
   - Exact scale homogeneity `midpointUnroll inv h k (t • W) = t • midpointUnroll inv (t * h) k W`
     for every `k : ℕ`.
   - For every `k ≥ 1`, the `k`-fold Picard iterate has `O(h)` jet `(h/2) • Q_N(W)` and the
     `k`-step unrolled midpoint map has `O(h)` jet `h • Q_N(W)` (at `k = 0`, `(h/2) • Q_N(W)`),
     both as explicit `h^2`-remainder identities over any field (`2 ≠ 0`) and via formal
     `Polynomial K` degree-`1` coefficient extraction.
2. **Polynomial Straight-Line Programs and Strassen Degree-2 Extraction
   (`PolySLP`, `ComputesWithGates`, `productForm_of_computesWithGates`):**
   - Any division-free straight-line program of `L` nonscalar multiplications computing a map
     with polynomial scaling jet yields a `Whole.ProductForm` of length `L` for its homogeneous
     quadratic component; conversely, `midpointUnroll` at iteration count `k` is computed by
     `(3 * k + 3) * R(MM_N)` nonscalar multiplications.
3. **Zariski `h → 0` Border-Rank Specialization and Non-Pole Descent
   (`integrator_borderRank_le`, `productForm_ratFunc_descent`, `productForm_poly_h_jet`):**
   - Local-ring specialization `regularAtSubring` on `RatFunc F` together with universal
     rank-locus polynomial extensionality over `AlgebraicClosure F` proves
     `geometricBorderRank(B_{Q_N}) ≤ 2 * L` and `geometricBorderRank(MM_m) ≤ 2 * L` for any
     rational-in-`h` quadratic algorithm computing `(c * h) • Q_N + h^2 • G_h` with `G_h`
     regular at `h = 0`.
4. **Bini's Submultiplicative Power Bound and Fixed-`k` Midpoint Floor
   (`bini_borderRank_ge_rpow`, `integrator_borderRank_lower_bound_omega`,
   `midpointUnroll_cost_bounds`, `doubleCommTorus_midpointUnroll_lower_bound`,
   `midpointUnroll_slpCost_exponent`):**
   - From `log R(MM_n) / log n → ω`, tensor-power profile bounds yield `m ^ ω ≤ R_border(MM_m)`
     for every `m ≥ 2`, giving `(1 / 2) * ⌊N / 2⌋ ^ ω ≤ L` for every `N ≥ 4` and every fixed
     `k ≥ 0`, alongside exact `quadraticCount` / `separatedRank` bounds and asymptotic exponent `ω`.
-/

namespace Unification.MidpointUnroll

open Matrix Whole Filter
open Unification.QuantumClassical
open Unification.QuantumClassical.Spectral
open scoped BigOperators NNReal Topology Polynomial

/-! ## 1. Scalar Extension of Matrix Linear Maps -/

section ScalarExtension

variable {K : Type*} [CommRing K] {N : ℕ}

/-- Entrywise scalar extension of an `N × N` matrix over `K` to any `K`-algebra `A`. -/
def liftMat (A : Type*) [CommRing A] [Algebra K A] (M : Square N K) : Square N A :=
  M.map (algebraMap K A)

@[simp] theorem liftMat_apply (A : Type*) [CommRing A] [Algebra K A]
    (M : Square N K) (i j : Fin N) :
    liftMat A M i j = algebraMap K A (M i j) := rfl

theorem liftMat_zero (A : Type*) [CommRing A] [Algebra K A] :
    liftMat A (0 : Square N K) = 0 := by
  ext i j; simp [liftMat]

theorem liftMat_one (A : Type*) [CommRing A] [Algebra K A] :
    liftMat A (1 : Square N K) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [liftMat]
  · simp [liftMat, Matrix.one_apply_ne h]

theorem liftMat_add (A : Type*) [CommRing A] [Algebra K A] (M₁ M₂ : Square N K) :
    liftMat A (M₁ + M₂) = liftMat A M₁ + liftMat A M₂ := by
  ext i j; simp [liftMat]

theorem liftMat_sub (A : Type*) [CommRing A] [Algebra K A] (M₁ M₂ : Square N K) :
    liftMat A (M₁ - M₂) = liftMat A M₁ - liftMat A M₂ := by
  ext i j; simp [liftMat]

theorem liftMat_smul (A : Type*) [CommRing A] [Algebra K A] (c : K) (M : Square N K) :
    liftMat A (c • M) = (algebraMap K A c) • liftMat A M := by
  ext i j
  simp only [liftMat_apply, Matrix.smul_apply, smul_eq_mul, map_mul]

theorem liftMat_mul (A : Type*) [CommRing A] [Algebra K A] (M₁ M₂ : Square N K) :
    liftMat A (M₁ * M₂) = liftMat A M₁ * liftMat A M₂ := by
  ext i j
  simp [liftMat, Matrix.mul_apply]

private theorem matrix_eq_sum_single {R : Type*} [CommRing R] (M : Square N R) :
    M = ∑ p : Fin N × Fin N, M p.1 p.2 • Matrix.single p.1 p.2 (1 : R) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [Matrix.single]
    · intro b _ hbj
      rw [Matrix.single_apply]
      simp [hbj]
    · simp
  · intro a _ hai
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Matrix.single_apply]
    simp [hai]
  · simp

/-- Scalar extension of a `K`-linear matrix operator `Square N K →ₗ[K] Square N K`
to `Square N A →ₗ[A] Square N A` for any commutative `K`-algebra `A`. -/
def extendLin (A : Type*) [CommRing A] [Algebra K A]
    (L : Square N K →ₗ[K] Square N K) : Square N A →ₗ[A] Square N A where
  toFun M := ∑ p : Fin N × Fin N, M p.1 p.2 • liftMat A (L (Matrix.single p.1 p.2 1))
  map_add' M₁ M₂ := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

theorem extendLin_liftMat (A : Type*) [CommRing A] [Algebra K A]
    (L : Square N K →ₗ[K] Square N K) (M : Square N K) :
    extendLin A L (liftMat A M) = liftMat A (L M) := by
  conv_rhs => rw [matrix_eq_sum_single M]
  rw [map_sum]
  ext i j
  simp only [extendLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Matrix.smul_apply,
    liftMat_apply, map_smul, smul_eq_mul, map_sum, map_mul]

theorem map_extendLin {A B : Type*} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) (L : Square N K →ₗ[K] Square N K) (M : Square N A) :
    (extendLin A L M).map φ = extendLin B L (M.map φ) := by
  ext i j
  simp only [extendLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.map_apply, Matrix.sum_apply,
    Matrix.smul_apply, liftMat_apply, smul_eq_mul, map_sum, map_mul, φ.commutes]

theorem zeitlinField_liftMat (A : Type*) [CommRing A] [Algebra K A]
    (Δ inv : Square N K →ₗ[K] Square N K) (M : Square N K) :
    Whole.zeitlinField A (extendLin A Δ) (extendLin A inv) (liftMat A M) =
      liftMat A (Whole.zeitlinField K Δ inv M) := by
  simp only [Whole.zeitlinField, extendLin_liftMat, ← liftMat_mul, ← liftMat_sub]

theorem extendLin_inverseModScalars (A : Type*) [CommRing A] [Algebra K A]
    {Δ inv : Square N K →ₗ[K] Square N K} (hinv : Whole.InverseModScalars K Δ inv) :
    Whole.InverseModScalars A (extendLin A Δ) (extendLin A inv) := by
  classical
  choose c hc using fun p : Fin N × Fin N => hinv (Matrix.single p.1 p.2 1)
  intro S
  refine ⟨∑ p : Fin N × Fin N, S p.1 p.2 * algebraMap K A (c p), ?_⟩
  have hS := matrix_eq_sum_single S
  have hsingle (p : Fin N × Fin N) :
      Matrix.single p.1 p.2 (1 : A) = liftMat A (Matrix.single p.1 p.2 (1 : K)) := by
    ext i j
    by_cases h : i = p.1 ∧ j = p.2
    · rcases h with ⟨rfl, rfl⟩; simp [Matrix.single, liftMat]
    · have h1 : Matrix.single p.1 p.2 (1 : A) i j = 0 := by
        simp only [Matrix.single, of_apply]
        split_ifs with hab
        · exact absurd ⟨hab.1.symm, hab.2.symm⟩ h
        · rfl
      have h2 : Matrix.single p.1 p.2 (1 : K) i j = 0 := by
        simp only [Matrix.single, of_apply]
        split_ifs with hab
        · exact absurd ⟨hab.1.symm, hab.2.symm⟩ h
        · rfl
      rw [h1, liftMat_apply, h2, map_zero]
  have lhs_eq : extendLin A inv (extendLin A Δ S) =
      (∑ p : Fin N × Fin N, S p.1 p.2 • Matrix.single p.1 p.2 (1 : A)) +
        ∑ p : Fin N × Fin N, S p.1 p.2 • ((algebraMap K A (c p)) • (1 : Square N A)) := by
    conv_lhs => rw [hS]
    simp only [map_sum, map_smul, hsingle, extendLin_liftMat, hc,
      liftMat_add, liftMat_smul, liftMat_one, smul_add, Finset.sum_add_distrib]
  rw [lhs_eq, ← hS]
  congr 1
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_smul]

end ScalarExtension

/-! ## 2. All-`k` Picard Iteration and Midpoint Jet Identities -/

section PicardAndMidpointJets

/-- Half-step (`u = h / 2`) Picard fixed-point operator over any commutative ring `R`:
`Z ↦ W + u • [inv Z, Z] + u^2 • (inv Z * Z * inv Z)`. -/
def picardStepHalf {R : Type*} [CommRing R] {N : ℕ}
    (inv : Square N R →ₗ[R] Square N R) (u : R) (W Z : Square N R) : Square N R :=
  W + u • (inv Z * Z - Z * inv Z) + (u ^ 2) • (inv Z * Z * inv Z)

/-- `k`-fold Picard iterate at half-step `u`, initialized at `picardIterHalf inv u W 0 = W`. -/
def picardIterHalf {R : Type*} [CommRing R] {N : ℕ}
    (inv : Square N R →ₗ[R] Square N R) (u : R) (W : Square N R) : ℕ → Square N R
  | 0 => W
  | k + 1 => picardStepHalf inv u W (picardIterHalf inv u W k)

/-- Explicit Cayley-like midpoint readout `(1 + u • inv Z) * Z * (1 - u • inv Z)` at half-step `u`. -/
def midpointReadoutHalf {R : Type*} [CommRing R] {N : ℕ}
    (inv : Square N R →ₗ[R] Square N R) (u : R) (Z : Square N R) : Square N R :=
  (1 + u • inv Z) * Z * (1 - u • inv Z)

/-- `k`-step unrolled Modin–Viviani isospectral midpoint map at half-step `u`. -/
def midpointUnrollHalf {R : Type*} [CommRing R] {N : ℕ}
    (inv : Square N R →ₗ[R] Square N R) (u : R) (k : ℕ) (W : Square N R) : Square N R :=
  midpointReadoutHalf inv u (picardIterHalf inv u W k)

/-- Picard fixed-point operator of the Modin–Viviani midpoint equation at step size `h`
over a field `K`: `Z ↦ W + (h/2) • [inv Z, Z] + (h^2/4) • (inv Z * Z * inv Z)`. -/
def picardStep {K : Type*} [Field K] {N : ℕ}
    (inv : Square N K →ₗ[K] Square N K) (h : K) (W Z : Square N K) : Square N K :=
  W + (h / 2) • (inv Z * Z - Z * inv Z) + (h ^ 2 / 4) • (inv Z * Z * inv Z)

/-- `k`-fold Picard iterate of the Modin–Viviani midpoint equation started at `W`. -/
def picardIter {K : Type*} [Field K] {N : ℕ}
    (inv : Square N K →ₗ[K] Square N K) (h : K) (W : Square N K) : ℕ → Square N K
  | 0 => W
  | k + 1 => picardStep inv h W (picardIter inv h W k)

/-- Modin–Viviani midpoint readout `(1 + (h/2) • inv Z) * Z * (1 - (h/2) • inv Z)`. -/
def midpointReadout {K : Type*} [Field K] {N : ℕ}
    (inv : Square N K →ₗ[K] Square N K) (h : K) (Z : Square N K) : Square N K :=
  (1 + (h / 2) • inv Z) * Z * (1 - (h / 2) • inv Z)

/-- `k`-step unrolled Modin–Viviani isospectral midpoint one-step map `W ↦ W_{n+1}^{(k)}`. -/
def midpointUnroll {K : Type*} [Field K] {N : ℕ}
    (inv : Square N K →ₗ[K] Square N K) (h : K) (k : ℕ) (W : Square N K) : Square N K :=
  midpointReadout inv h (picardIter inv h W k)

private theorem div_two_sq {K : Type*} [Field K] (h : K) : (h / 2) ^ 2 = h ^ 2 / 4 := by
  rw [div_pow]
  norm_num

theorem picardStep_eq_half {K : Type*} [Field K] {N : ℕ}
    (inv : Square N K →ₗ[K] Square N K) (h : K) (W Z : Square N K) :
    picardStep inv h W Z = picardStepHalf inv (h / 2) W Z := by
  unfold picardStep picardStepHalf
  rw [div_two_sq]

theorem picardIter_eq_half {K : Type*} [Field K] {N : ℕ}
    (inv : Square N K →ₗ[K] Square N K) (h : K) (W : Square N K) (k : ℕ) :
    picardIter inv h W k = picardIterHalf inv (h / 2) W k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [picardIter, picardIterHalf, ih, picardStep_eq_half]

theorem midpointReadout_eq_half {K : Type*} [Field K] {N : ℕ}
    (inv : Square N K →ₗ[K] Square N K) (h : K) (Z : Square N K) :
    midpointReadout inv h Z = midpointReadoutHalf inv (h / 2) Z := rfl

theorem midpointUnroll_eq_half {K : Type*} [Field K] {N : ℕ}
    (inv : Square N K →ₗ[K] Square N K) (h : K) (k : ℕ) (W : Square N K) :
    midpointUnroll inv h k W = midpointUnrollHalf inv (h / 2) k W := by
  rw [midpointUnroll, midpointUnrollHalf, midpointReadout_eq_half, picardIter_eq_half]

/-- Expansion of the implicit midpoint input relation `(1 - u • P) * Z * (1 + u • P)`. -/
theorem midpoint_input_expand {R : Type*} [CommRing R] {N : ℕ}
    (u : R) (P Z : Square N R) :
    (1 - u • P) * Z * (1 + u • P) =
      Z - u • (P * Z - Z * P) - (u ^ 2) • (P * Z * P) := by
  ext i j
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

/-- Expansion of `midpointReadoutHalf`: `(1 + u • P) * Z * (1 - u • P)`. -/
theorem midpointReadoutHalf_expand {R : Type*} [CommRing R] {N : ℕ}
    (inv : Square N R →ₗ[R] Square N R) (u : R) (Z : Square N R) :
    midpointReadoutHalf inv u Z =
      Z + u • (inv Z * Z - Z * inv Z) - (u ^ 2) • (inv Z * Z * inv Z) := by
  ext i j
  simp only [midpointReadoutHalf, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

/-- `picardStep` is the exact fixed-point map of Modin–Viviani's implicit midpoint equation
`(1 - (h/2) • inv Z) * Z * (1 + (h/2) • inv Z) = W`. -/
theorem picardStep_fixedPoint_iff {K : Type*} [Field K] {N : ℕ}
    (inv : Square N K →ₗ[K] Square N K) (h : K) (W Z : Square N K) :
    (1 - (h / 2) • inv Z) * Z * (1 + (h / 2) • inv Z) = W ↔
      picardStep inv h W Z = Z := by
  rw [picardStep_eq_half, midpoint_input_expand]
  unfold picardStepHalf
  constructor <;> intro heq
  · rw [← heq]; abel
  · ext i j
    have hij := congrFun (congrFun heq i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    linear_combination -hij

/-- At any exact fixed point `Z` of `picardStep inv h W`, `midpointReadout inv h Z - W`
equals `h • [inv Z, Z]` via `ZeitlinIntegrators.midpoint_quadratic_jet`. -/
theorem midpointReadout_of_fixedPoint {K : Type*} [Field K] {N : ℕ} (h2 : (2 : K) ≠ 0)
    (inv : Square N K →ₗ[K] Square N K) (h : K) (W Z : Square N K)
    (hfp : picardStep inv h W Z = Z) :
    midpointReadout inv h Z - W = h • (inv Z * Z - Z * inv Z) := by
  rw [← (picardStep_fixedPoint_iff inv h W Z).mpr hfp]
  exact ZeitlinIntegrators.midpoint_quadratic_jet h2 h (inv Z) Z

/-- Functoriality of `picardIterHalf` under any `K`-algebra homomorphism. -/
theorem map_picardIterHalf {K A B : Type*} [CommRing K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {N : ℕ}
    (φ : A →ₐ[K] B) (inv : Square N K →ₗ[K] Square N K) (u : A) (W : Square N A) (k : ℕ) :
    (picardIterHalf (extendLin A inv) u W k).map φ =
      picardIterHalf (extendLin B inv) (φ u) (W.map φ) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let Z := picardIterHalf (extendLin A inv) u W k
    have hinv : (extendLin A inv Z).map φ = extendLin B inv (Z.map φ) :=
      map_extendLin φ inv Z
    ext i j
    simp only [picardIterHalf, picardStepHalf, Matrix.map_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_sub, map_mul, map_pow]
    have hmul1 : ((extendLin A inv Z * Z).map φ) i j =
        (extendLin B inv (Z.map φ) * Z.map φ) i j := by
      rw [← hinv]
      simp [Matrix.mul_apply]
    have hmul2 : ((Z * extendLin A inv Z).map φ) i j =
        (Z.map φ * extendLin B inv (Z.map φ)) i j := by
      rw [← hinv]
      simp [Matrix.mul_apply]
    have hmul3 : ((extendLin A inv Z * Z * extendLin A inv Z).map φ) i j =
        (extendLin B inv (Z.map φ) * Z.map φ * extendLin B inv (Z.map φ)) i j := by
      rw [← hinv]
      simp [Matrix.mul_apply, Finset.sum_mul]
    simp only [Matrix.map_apply] at hmul1 hmul2 hmul3
    rw [hmul1, hmul2, hmul3, ih]

/-- Functoriality of `midpointUnrollHalf` under any `K`-algebra homomorphism. -/
theorem map_midpointUnrollHalf {K A B : Type*} [CommRing K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {N : ℕ}
    (φ : A →ₐ[K] B) (inv : Square N K →ₗ[K] Square N K) (u : A) (k : ℕ) (W : Square N A) :
    (midpointUnrollHalf (extendLin A inv) u k W).map φ =
      midpointUnrollHalf (extendLin B inv) (φ u) k (W.map φ) := by
  simp only [midpointUnrollHalf, midpointReadoutHalf_expand]
  let Z := picardIterHalf (extendLin A inv) u W k
  have hZ : Z.map φ = picardIterHalf (extendLin B inv) (φ u) (W.map φ) k :=
    map_picardIterHalf φ inv u W k
  have hinv : (extendLin A inv Z).map φ = extendLin B inv (Z.map φ) :=
    map_extendLin φ inv Z
  ext i j
  have hZij : φ (Z i j) = picardIterHalf (extendLin B inv) (φ u) (W.map φ) k i j :=
    congrFun (congrFun hZ i) j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, map_add, map_sub, map_mul, map_pow]
  have hmul1 : ((extendLin A inv Z * Z).map φ) i j =
      (extendLin B inv (Z.map φ) * Z.map φ) i j := by
    rw [← hinv]; simp [Matrix.mul_apply]
  have hmul2 : ((Z * extendLin A inv Z).map φ) i j =
      (Z.map φ * extendLin B inv (Z.map φ)) i j := by
    rw [← hinv]; simp [Matrix.mul_apply]
  have hmul3 : ((extendLin A inv Z * Z * extendLin A inv Z).map φ) i j =
      (extendLin B inv (Z.map φ) * Z.map φ * extendLin B inv (Z.map φ)) i j := by
    rw [← hinv]; simp [Matrix.mul_apply, Finset.sum_mul]
  simp only [Matrix.map_apply] at hmul1 hmul2 hmul3
  rw [hmul1, hmul2, hmul3, hZ, hZij]

/-- Exact scale homogeneity of `picardIterHalf`: scaling `W` by `t` is equivalent to scaling
the half-step `u` by `t` and multiplying the output by `t`. -/
theorem picardIterHalf_smul {R : Type*} [CommRing R] {N : ℕ}
    (inv : Square N R →ₗ[R] Square N R) (u t : R) (W : Square N R) (k : ℕ) :
    picardIterHalf inv u (t • W) k = t • picardIterHalf inv (t * u) W k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [picardIterHalf, ih, picardStepHalf, map_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.smul_mul, Matrix.mul_smul, smul_eq_mul]
    ring

/-- Exact scale homogeneity of `midpointUnrollHalf` for every `k : ℕ`. -/
theorem midpointUnrollHalf_smul {R : Type*} [CommRing R] {N : ℕ}
    (inv : Square N R →ₗ[R] Square N R) (u t : R) (k : ℕ) (W : Square N R) :
    midpointUnrollHalf inv u k (t • W) = t • midpointUnrollHalf inv (t * u) k W := by
  simp only [midpointUnrollHalf, midpointReadoutHalf_expand, picardIterHalf_smul, map_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.smul_mul, Matrix.mul_smul, smul_eq_mul]
  ring

/-- Exact scale homogeneity of `midpointUnroll` for every `k : ℕ`:
`midpointUnroll inv h k (t • W) = t • midpointUnroll inv (t * h) k W`. -/
theorem midpointUnroll_smul {K : Type*} [Field K] {N : ℕ}
    (inv : Square N K →ₗ[K] Square N K) (h t : K) (k : ℕ) (W : Square N K) :
    midpointUnroll inv h k (t • W) = t • midpointUnroll inv (t * h) k W := by
  rw [midpointUnroll_eq_half, midpointUnroll_eq_half, midpointUnrollHalf_smul]
  have hmul : t * (h / 2) = (t * h) / 2 := by ring
  rw [hmul]

/-- Explicit first-order remainder of `picardIterHalf`:
`picardIterHalf inv u W k = W + u • picardFirstRemHalf inv u k W`. -/
def picardFirstRemHalf {R : Type*} [CommRing R] {N : ℕ}
    (inv : Square N R →ₗ[R] Square N R) (u : R) : ℕ → Square N R → Square N R
  | 0, _ => 0
  | j + 1, W =>
      let Z := picardIterHalf inv u W j
      (inv Z * Z - Z * inv Z) + u • (inv Z * Z * inv Z)

theorem picardIterHalf_eq_add_firstRem {R : Type*} [CommRing R] {N : ℕ}
    (inv : Square N R →ₗ[R] Square N R) (u : R) (k : ℕ) (W : Square N R) :
    picardIterHalf inv u W k = W + u • picardFirstRemHalf inv u k W := by
  cases k with
  | zero => simp [picardIterHalf, picardFirstRemHalf]
  | succ j =>
    simp only [picardIterHalf, picardStepHalf, picardFirstRemHalf, smul_add, smul_smul, pow_two]
    abel

/-- Commutator perturbation identity `[inv(W + u • D), W + u • D] = [inv W, W] + u • (...)`. -/
private def commPerturbRem {R : Type*} [CommRing R] {N : ℕ}
    (inv : Square N R →ₗ[R] Square N R) (u : R) (W D : Square N R) : Square N R :=
  (inv W * D - D * inv W) + (inv D * W - W * inv D) + u • (inv D * D - D * inv D)

private theorem comm_add_smul {R : Type*} [CommRing R] {N : ℕ}
    (inv : Square N R →ₗ[R] Square N R) (u : R) (W D : Square N R) :
    inv (W + u • D) * (W + u • D) - (W + u • D) * inv (W + u • D) =
      (inv W * W - W * inv W) + u • commPerturbRem inv u W D := by
  rw [map_add, map_smul]
  ext i j
  simp only [commPerturbRem, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Explicit `u^2`-remainder of `picardIterHalf` for `k = j + 1 ≥ 1`. -/
def picardSecondRemHalf {R : Type*} [CommRing R] {N : ℕ}
    (inv : Square N R →ₗ[R] Square N R) (u : R) (j : ℕ) (W : Square N R) : Square N R :=
  let Z := picardIterHalf inv u W j
  commPerturbRem inv u W (picardFirstRemHalf inv u j W) + inv Z * Z * inv Z

/-- For every `k = j + 1 ≥ 1`, `picardIterHalf` has exact `O(u)` jet `u • Q_N(W)`. -/
theorem picardIterHalf_jet {R : Type*} [CommRing R] {N : ℕ}
    (Δ inv : Square N R →ₗ[R] Square N R) (u : R) (j : ℕ) (W : Square N R) :
    picardIterHalf inv u W (j + 1) =
      W + u • Whole.zeitlinField R Δ inv W + (u ^ 2) • picardSecondRemHalf inv u j W := by
  let Z := picardIterHalf inv u W j
  have hcomm : inv Z * Z - Z * inv Z =
      Whole.zeitlinField R Δ inv W + u • commPerturbRem inv u W (picardFirstRemHalf inv u j W) := by
    change inv (picardIterHalf inv u W j) * picardIterHalf inv u W j -
      picardIterHalf inv u W j * inv (picardIterHalf inv u W j) = _
    rw [picardIterHalf_eq_add_firstRem inv u j W, comm_add_smul]
    rfl
  change W + u • (inv Z * Z - Z * inv Z) + (u ^ 2) • (inv Z * Z * inv Z) = _
  rw [hcomm]
  simp only [picardSecondRemHalf, Z, smul_add, smul_smul, pow_two]
  abel

/-- Explicit `u^2`-remainder of `midpointUnrollHalf` for `k = j + 1 ≥ 1`. -/
def midpointSecondRemHalf {R : Type*} [CommRing R] {N : ℕ}
    (inv : Square N R →ₗ[R] Square N R) (u : R) (j : ℕ) (W : Square N R) : Square N R :=
  let Z := picardIterHalf inv u W (j + 1)
  picardSecondRemHalf inv u j W +
    commPerturbRem inv u W (picardFirstRemHalf inv u (j + 1) W) -
    inv Z * Z * inv Z

/-- For every `k = j + 1 ≥ 1`, `midpointUnrollHalf` has exact `O(u)` jet `(2 * u) • Q_N(W)`. -/
theorem midpointUnrollHalf_jet {R : Type*} [CommRing R] {N : ℕ}
    (Δ inv : Square N R →ₗ[R] Square N R) (u : R) (j : ℕ) (W : Square N R) :
    midpointUnrollHalf inv u (j + 1) W =
      W + (2 * u) • Whole.zeitlinField R Δ inv W +
        (u ^ 2) • midpointSecondRemHalf inv u j W := by
  rw [midpointUnrollHalf, midpointReadoutHalf_expand]
  let Z := picardIterHalf inv u W (j + 1)
  have hZ1 : picardIterHalf inv u W (j + 1) =
      W + u • Whole.zeitlinField R Δ inv W +
        (u ^ 2) • picardSecondRemHalf inv u j W := picardIterHalf_jet Δ inv u j W
  have hcomm : inv Z * Z - Z * inv Z =
      Whole.zeitlinField R Δ inv W +
        u • commPerturbRem inv u W (picardFirstRemHalf inv u (j + 1) W) := by
    change inv (picardIterHalf inv u W (j + 1)) * picardIterHalf inv u W (j + 1) -
      picardIterHalf inv u W (j + 1) * inv (picardIterHalf inv u W (j + 1)) = _
    rw [picardIterHalf_eq_add_firstRem inv u (j + 1) W, comm_add_smul]
    rfl
  change picardIterHalf inv u W (j + 1) + u • (inv Z * Z - Z * inv Z) -
      (u ^ 2) • (inv Z * Z * inv Z) = _
  rw [hZ1, hcomm]
  ext a b
  simp only [midpointSecondRemHalf, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

/-- Explicit `h^2`-remainder of `picardIter` for `k ≥ 1`. -/
def picardHRem {K : Type*} [Field K] {N : ℕ}
    (inv : Square N K →ₗ[K] Square N K) (h : K) (k : ℕ) (W : Square N K) : Square N K :=
  (4 : K)⁻¹ • picardSecondRemHalf inv (h / 2) (k - 1) W

/-- Explicit `h^2`-remainder of `midpointUnroll` for `k ≥ 1`. -/
def midpointHRem {K : Type*} [Field K] {N : ℕ}
    (inv : Square N K →ₗ[K] Square N K) (h : K) (k : ℕ) (W : Square N K) : Square N K :=
  (4 : K)⁻¹ • midpointSecondRemHalf inv (h / 2) (k - 1) W

/-- **All-`k` Picard iterate `O(h)` jet (`k ≥ 1`):** for every fixed `k ≥ 1`,
the `k`-fold Picard iterate started at `W` equals `W + (h/2) • Q_N(W) + h^2 • picardHRem`. -/
theorem picardIter_h_jet {K : Type*} [Field K] {N : ℕ} (h2 : (2 : K) ≠ 0)
    (Δ inv : Square N K →ₗ[K] Square N K) (h : K) {k : ℕ} (hk : 1 ≤ k) (W : Square N K) :
    picardIter inv h W k =
      W + (h / 2) • Whole.zeitlinField K Δ inv W + (h ^ 2) • picardHRem inv h k W := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [picardIter_eq_half, picardIterHalf_jet Δ inv (h / 2) j W]
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  simp only [picardHRem, smul_smul]
  congr 2
  field_simp [h2, h4]
  ring

/-- **`k = 0` unrolled midpoint `O(h)` jet:** `W + (h/2) • Q_N(W) - (h^2/4) • (inv W * W * inv W)`. -/
theorem midpointUnroll_zero_h_jet {K : Type*} [Field K] {N : ℕ}
    (Δ inv : Square N K →ₗ[K] Square N K) (h : K) (W : Square N K) :
    midpointUnroll inv h 0 W =
      W + (h / 2) • Whole.zeitlinField K Δ inv W - (h ^ 2 / 4) • (inv W * W * inv W) := by
  rw [midpointUnroll_eq_half, midpointUnrollHalf, picardIterHalf, midpointReadoutHalf_expand,
    div_two_sq]
  rfl

/-- **All-`k` unrolled midpoint `O(h)` jet (`k ≥ 1`):** for every fixed `k ≥ 1`,
`midpointUnroll inv h k W = W + h • Q_N(W) + h^2 • midpointHRem inv h k W`. -/
theorem midpointUnroll_h_jet {K : Type*} [Field K] {N : ℕ} (h2 : (2 : K) ≠ 0)
    (Δ inv : Square N K →ₗ[K] Square N K) (h : K) {k : ℕ} (hk : 1 ≤ k) (W : Square N K) :
    midpointUnroll inv h k W =
      W + h • Whole.zeitlinField K Δ inv W + (h ^ 2) • midpointHRem inv h k W := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [midpointUnroll_eq_half, midpointUnrollHalf_jet Δ inv (h / 2) j W]
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  have htwo : 2 * (h / 2) = h := mul_div_cancel₀ h h2
  simp only [htwo, midpointHRem, smul_smul]
  congr 2
  field_simp [h2, h4]
  ring

/-- Explicit `k = 1` specialization of `midpointUnroll_h_jet`. -/
theorem midpointUnroll_one_h_jet {K : Type*} [Field K] {N : ℕ} (h2 : (2 : K) ≠ 0)
    (Δ inv : Square N K →ₗ[K] Square N K) (h : K) (W : Square N K) :
    midpointUnroll inv h 1 W =
      W + h • Whole.zeitlinField K Δ inv W + (h ^ 2) • midpointHRem inv h 1 W :=
  midpointUnroll_h_jet h2 Δ inv h (le_rfl : 1 ≤ 1) W

/-- Explicit `k = 2` specialization of `midpointUnroll_h_jet`. -/
theorem midpointUnroll_two_h_jet {K : Type*} [Field K] {N : ℕ} (h2 : (2 : K) ≠ 0)
    (Δ inv : Square N K →ₗ[K] Square N K) (h : K) (W : Square N K) :
    midpointUnroll inv h 2 W =
      W + h • Whole.zeitlinField K Δ inv W + (h ^ 2) • midpointHRem inv h 2 W :=
  midpointUnroll_h_jet h2 Δ inv h (by decide : 1 ≤ 2) W

/-- **All-`k` bivariate `(t, h)` scaling jet (`k ≥ 1`):** replacing `W` by `t • W`,
the homogeneous quadratic part in `W` is identically `h • Q_N(W)` (zero `O(h^2)` quadratic
contamination) for every `k ≥ 1`. -/
theorem midpointUnroll_scale_jet {K : Type*} [Field K] {N : ℕ} (h2 : (2 : K) ≠ 0)
    (Δ inv : Square N K →ₗ[K] Square N K) (h t : K) {k : ℕ} (hk : 1 ≤ k) (W : Square N K) :
    midpointUnroll inv h k (t • W) =
      t • W + (t ^ 2 * h) • Whole.zeitlinField K Δ inv W +
        (t ^ 3 * h ^ 2) • midpointHRem inv (t * h) k W := by
  rw [midpointUnroll_smul, midpointUnroll_h_jet h2 Δ inv (t * h) hk W,
    smul_add, smul_add, smul_smul, smul_smul]
  congr 1
  · congr 2; ring
  · congr 1; ring

/-- **`k = 0` bivariate `(t, h)` scaling jet:** homogeneous quadratic part in `W` is `(h/2) • Q_N(W)`. -/
theorem midpointUnroll_zero_scale_jet {K : Type*} [Field K] {N : ℕ}
    (Δ inv : Square N K →ₗ[K] Square N K) (h t : K) (W : Square N K) :
    midpointUnroll inv h 0 (t • W) =
      t • W + (t ^ 2 * (h / 2)) • Whole.zeitlinField K Δ inv W -
        (t ^ 3 * (h ^ 2 / 4)) • (inv W * W * inv W) := by
  rw [midpointUnroll_smul, midpointUnroll_zero_h_jet Δ inv (t * h) W,
    smul_sub, smul_add, smul_smul, smul_smul]
  congr 1
  · congr 2; ring
  · congr 1; ring

/-- Step-multiplier `c_k` from `MIDPOINT.md`: `1/2` at `k = 0`, `1` for every `k ≥ 1`. -/
def midpointJetCoeff {K : Type*} [Field K] : ℕ → K
  | 0 => (2 : K)⁻¹
  | _ + 1 => 1

theorem midpointJetCoeff_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (k : ℕ) :
    midpointJetCoeff (K := K) k ≠ 0 := by
  cases k with
  | zero => exact inv_ne_zero h2
  | succ _ => exact one_ne_zero

/-- Formal polynomial-in-`h` `k`-fold Picard iterate over `Polynomial K` (`X` = formal step `h`). -/
noncomputable def picardPoly {K : Type*} [Field K] {N : ℕ}
    (inv : Square N K →ₗ[K] Square N K) (k : ℕ) (W : Square N K) : Square N K[X] :=
  picardIterHalf (extendLin K[X] inv) (Polynomial.C (2 : K)⁻¹ * Polynomial.X) (liftMat K[X] W) k

/-- Formal polynomial-in-`h` `k`-step unrolled midpoint map at scaled step `s * X` over `K[X]`. -/
noncomputable def midpointScaledPoly {K : Type*} [Field K] {N : ℕ}
    (inv : Square N K →ₗ[K] Square N K) (s : K) (k : ℕ) (W : Square N K) : Square N K[X] :=
  midpointUnrollHalf (extendLin K[X] inv) (Polynomial.C (s / 2) * Polynomial.X) k (liftMat K[X] W)

/-- Formal polynomial-in-`h` `k`-step unrolled midpoint map (`s = 1`, `X` = formal step `h`). -/
noncomputable def midpointPoly {K : Type*} [Field K] {N : ℕ}
    (inv : Square N K →ₗ[K] Square N K) (k : ℕ) (W : Square N K) : Square N K[X] :=
  midpointScaledPoly inv 1 k W

private theorem coeff_one_X_sq_mul {K : Type*} [CommRing K] (p : K[X]) :
    ((Polynomial.X ^ 2) * p).coeff 1 = 0 := by
  rw [pow_two, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero]

private theorem coeff_one_C_X_mul_C {K : Type*} [CommRing K] (a b : K) :
    ((Polynomial.C a * Polynomial.X) * Polynomial.C b).coeff 1 = a * b := by
  have hmul : (Polynomial.C a * Polynomial.X) * Polynomial.C b =
      Polynomial.X * Polynomial.C (a * b) := by
    rw [Polynomial.C_mul]; ring
  rw [hmul, Polynomial.coeff_X_mul, Polynomial.coeff_C_zero]

/-- Entrywise `h^0` coefficient of `midpointScaledPoly inv s k W` is `W` for every `k : ℕ`. -/
theorem midpointScaledPoly_coeff_zero {K : Type*} [Field K] {N : ℕ}
    (inv : Square N K →ₗ[K] Square N K) (s : K) (k : ℕ) (W : Square N K) :
    (Matrix.of fun i j => (midpointScaledPoly inv s k W i j).coeff 0) = W := by
  let ev0 : K[X] →ₐ[K] K := Polynomial.aeval 0
  have hev : (midpointScaledPoly inv s k W).map ev0 = W := by
    unfold midpointScaledPoly
    rw [map_midpointUnrollHalf ev0 inv _ k (liftMat K[X] W)]
    have hu : ev0 (Polynomial.C (s / 2) * Polynomial.X) = 0 := by simp [ev0]
    have hW : (liftMat K[X] W).map ev0 = W := by
      ext i j; simp [liftMat, ev0]
    rw [hu, hW]
    cases k <;> simp [midpointUnrollHalf, picardIterHalf, picardStepHalf, midpointReadoutHalf]
  ext i j
  have hij := congrFun (congrFun hev i) j
  simp only [Matrix.map_apply, ev0, Polynomial.aeval_def, Polynomial.eval₂_at_zero] at hij
  simpa [Matrix.of_apply] using hij

/-- Entrywise `h^0` coefficient of `midpointPoly inv k W` is `W` for every `k : ℕ`. -/
theorem midpointPoly_coeff_zero {K : Type*} [Field K] {N : ℕ}
    (inv : Square N K →ₗ[K] Square N K) (k : ℕ) (W : Square N K) :
    (Matrix.of fun i j => (midpointPoly inv k W i j).coeff 0) = W :=
  midpointScaledPoly_coeff_zero inv 1 k W

/-- **Formal `h^1`-jet of `picardPoly` (`k ≥ 1`):** entrywise `coeff 1` equals `(1/2) • Q_N(W)`. -/
theorem picardPoly_coeff_one {K : Type*} [Field K] {N : ℕ}
    (Δ inv : Square N K →ₗ[K] Square N K) {k : ℕ} (hk : 1 ≤ k) (W : Square N K) :
    (Matrix.of fun i j => (picardPoly inv k W i j).coeff 1) =
      (2 : K)⁻¹ • Whole.zeitlinField K Δ inv W := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hjet := picardIterHalf_jet (extendLin K[X] Δ) (extendLin K[X] inv)
    (Polynomial.C (2 : K)⁻¹ * Polynomial.X) j (liftMat K[X] W)
  rw [zeitlinField_liftMat] at hjet
  ext a b
  have hab := congrFun (congrFun hjet a) b
  simp only [Matrix.of_apply, picardPoly, hab, Matrix.add_apply, Matrix.smul_apply,
    liftMat_apply, smul_eq_mul, Polynomial.algebraMap_eq]
  rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_succ,
    coeff_one_C_X_mul_C]
  have hR0 : (((Polynomial.C (2 : K)⁻¹ * Polynomial.X) ^ 2) *
      picardSecondRemHalf (extendLin K[X] inv) (Polynomial.C (2 : K)⁻¹ * Polynomial.X) j
        (liftMat K[X] W) a b).coeff 1 = 0 := by
    rw [mul_pow, mul_comm (Polynomial.C (2 : K)⁻¹ ^ 2), mul_assoc]
    exact coeff_one_X_sq_mul _
  rw [hR0, zero_add, add_zero]

/-- **Formal `h^1`-jet of `midpointScaledPoly` (all `k : ℕ`):** entrywise `coeff 1` equals
`(midpointJetCoeff k * s) • Q_N(W)`. -/
theorem midpointScaledPoly_coeff_one {K : Type*} [Field K] {N : ℕ} (h2 : (2 : K) ≠ 0)
    (Δ inv : Square N K →ₗ[K] Square N K) (s : K) (k : ℕ) (W : Square N K) :
    (Matrix.of fun i j => (midpointScaledPoly inv s k W i j).coeff 1) =
      (midpointJetCoeff (K := K) k * s) • Whole.zeitlinField K Δ inv W := by
  cases k with
  | zero =>
    have hexp : midpointScaledPoly inv s 0 W =
        liftMat K[X] W +
          (Polynomial.C (s / 2) * Polynomial.X) • liftMat K[X] (Whole.zeitlinField K Δ inv W) -
          ((Polynomial.C (s / 2) * Polynomial.X) ^ 2) • liftMat K[X] (inv W * W * inv W) := by
      unfold midpointScaledPoly midpointUnrollHalf picardIterHalf
      rw [midpointReadoutHalf_expand, extendLin_liftMat]
      simp only [Whole.zeitlinField, ← liftMat_mul, ← liftMat_sub]
    ext a b
    have hab := congrFun (congrFun hexp a) b
    simp only [Matrix.of_apply, hab, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      midpointJetCoeff, liftMat_apply, smul_eq_mul, Polynomial.algebraMap_eq]
    rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_succ,
      coeff_one_C_X_mul_C]
    have hR0 : (((Polynomial.C (s / 2) * Polynomial.X) ^ 2) *
        Polynomial.C ((inv W * W * inv W) a b)).coeff 1 = 0 := by
      rw [mul_pow, mul_comm (Polynomial.C (s / 2) ^ 2), mul_assoc]
      exact coeff_one_X_sq_mul _
    rw [hR0]
    ring
  | succ j =>
    have hjet := midpointUnrollHalf_jet (extendLin K[X] Δ) (extendLin K[X] inv)
      (Polynomial.C (s / 2) * Polynomial.X) j (liftMat K[X] W)
    rw [zeitlinField_liftMat] at hjet
    have htwo : (2 : K[X]) * (Polynomial.C (s / 2) * Polynomial.X) =
        Polynomial.C s * Polynomial.X := by
      have h2C : (2 : K[X]) = Polynomial.C (2 : K) := by
        simpa using (Polynomial.C_ofNat (R := K) 2).symm
      rw [h2C, ← mul_assoc, ← Polynomial.C_mul, mul_div_cancel₀ s h2]
    rw [htwo] at hjet
    ext a b
    have hab := congrFun (congrFun hjet a) b
    simp only [Matrix.of_apply, midpointScaledPoly, hab, Matrix.add_apply, Matrix.smul_apply,
      midpointJetCoeff, one_mul, liftMat_apply, smul_eq_mul, Polynomial.algebraMap_eq]
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_succ,
      coeff_one_C_X_mul_C]
    have hR0 : (((Polynomial.C (s / 2) * Polynomial.X) ^ 2) *
        midpointSecondRemHalf (extendLin K[X] inv) (Polynomial.C (s / 2) * Polynomial.X) j
          (liftMat K[X] W) a b).coeff 1 = 0 := by
      rw [mul_pow, mul_comm (Polynomial.C (s / 2) ^ 2), mul_assoc]
      exact coeff_one_X_sq_mul _
    rw [hR0, zero_add, add_zero]

/-- **Formal `h^1`-jet of `midpointPoly` (all `k : ℕ`):** entrywise `coeff 1` equals
`midpointJetCoeff k • Q_N(W)` (`(1/2) • Q_N(W)` at `k = 0` and `Q_N(W)` for all `k ≥ 1`). -/
theorem midpointPoly_coeff_one {K : Type*} [Field K] {N : ℕ} (h2 : (2 : K) ≠ 0)
    (Δ inv : Square N K →ₗ[K] Square N K) (k : ℕ) (W : Square N K) :
    (Matrix.of fun i j => (midpointPoly inv k W i j).coeff 1) =
      midpointJetCoeff (K := K) k • Whole.zeitlinField K Δ inv W := by
  simpa [midpointPoly] using midpointScaledPoly_coeff_one h2 Δ inv 1 k W

end PicardAndMidpointJets

/-! ## 3. Polynomial Straight-Line Programs & Strassen Degree-2 Extraction -/

section StraightLinePrograms

/-- Division-free algebraic straight-line program with `s` nonscalar multiplication gates
over a commutative ring `R` on an `R`-module `V`. -/
inductive PolySLP (R : Type*) [CommRing R] (V : Type*) [AddCommGroup V] [Module R V] :
    ℕ → Type _
  | nil : PolySLP R V 0
  | mul {s : ℕ} (prev : PolySLP R V s)
      (c₁ : R) (ℓ₁ : V →ₗ[R] R) (a₁ : Fin s → R)
      (c₂ : R) (ℓ₂ : V →ₗ[R] R) (a₂ : Fin s → R) : PolySLP R V (s + 1)

/-- Gate-value tuple produced by `P : PolySLP R V s` on input `x : V`. -/
def PolySLP.eval {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] :
    {s : ℕ} → PolySLP R V s → V → (Fin s → R)
  | 0, .nil, _ => Fin.elim0
  | _ + 1, .mul prev c₁ ℓ₁ a₁ c₂ ℓ₂ a₂, x =>
      let vals := prev.eval x
      Fin.snoc vals ((c₁ + ℓ₁ x + ∑ j, a₁ j * vals j) *
        (c₂ + ℓ₂ x + ∑ j, a₂ j * vals j))

/-- A map `Φ : V → W` is computed by a polynomial straight-line program with `L` nonscalar
multiplications if `Φ` is an affine-linear readout of `L` multiplication gates. -/
def ComputesWithGates (R : Type*) [CommRing R] {V W : Type*}
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (Φ : V → W) (L : ℕ) : Prop :=
  ∃ (P : PolySLP R V L) (w₀ : W) (A₀ : V →ₗ[R] W) (w : Fin L → W),
    ∀ x, Φ x = w₀ + A₀ x + ∑ i : Fin L, (P.eval x i) • w i

/-- Minimum number of nonscalar multiplications in a `PolySLP` computing `Φ`. -/
noncomputable def slpCost (R : Type*) [CommRing R] {V W : Type*}
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] (Φ : V → W) : ℕ :=
  sInf {L | ComputesWithGates R Φ L}

/-- Formal scaling evaluation `P.eval (X • x)` in `R[X]`. -/
noncomputable def PolySLP.evalScale {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] :
    {s : ℕ} → PolySLP R V s → V → (Fin s → R[X])
  | 0, .nil, _ => Fin.elim0
  | _ + 1, .mul prev c₁ ℓ₁ a₁ c₂ ℓ₂ a₂, x =>
      let prevs := prev.evalScale x
      Fin.snoc prevs
        ((Polynomial.C c₁ + Polynomial.C (ℓ₁ x) * Polynomial.X +
            ∑ j, Polynomial.C (a₁ j) * prevs j) *
         (Polynomial.C c₂ + Polynomial.C (ℓ₂ x) * Polynomial.X +
            ∑ j, Polynomial.C (a₂ j) * prevs j))

theorem PolySLP.evalScale_eval {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {s : ℕ} (P : PolySLP R V s) (x : V) (t : R) (i : Fin s) :
    (P.evalScale x i).eval t = P.eval (t • x) i := by
  induction P with
  | nil => exact i.elim0
  | @mul s prev c₁ ℓ₁ a₁ c₂ ℓ₂ a₂ ih =>
    induction i using Fin.lastCases with
    | last =>
      simp only [PolySLP.evalScale, PolySLP.eval, Fin.snoc_last, Polynomial.eval_mul,
        Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_C, Polynomial.eval_X,
        map_smul, smul_eq_mul, ih]
      congr 1 <;> [ring_nf; ring_nf]
    | cast i₀ =>
      simpa only [PolySLP.evalScale, PolySLP.eval, Fin.snoc_castSucc] using ih i₀

private theorem coeff_zero_mul' {R : Type*} [CommRing R] (f g : R[X]) :
    (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  rw [Polynomial.coeff_mul, show Finset.antidiagonal 0 = {(0, 0)} by decide]
  simp

private theorem coeff_one_mul' {R : Type*} [CommRing R] (f g : R[X]) :
    (f * g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 := by
  rw [Polynomial.coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide]
  simp

private theorem coeff_two_mul' {R : Type*} [CommRing R] (f g : R[X]) :
    (f * g).coeff 2 = f.coeff 0 * g.coeff 2 + f.coeff 1 * g.coeff 1 + f.coeff 2 * g.coeff 0 := by
  rw [Polynomial.coeff_mul, show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide]
  simp
  ring

/-- Strassen degree-2 gate decomposition: the `t^2` coefficient of every gate in a length-`s`
`PolySLP` is an `R`-linear combination of `s` fixed products of linear forms `p k x * q k x`. -/
theorem PolySLP.evalScale_quad_decomp {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {s : ℕ} (P : PolySLP R V s) :
    ∃ (g₀ : Fin s → R) (g₁ p q : Fin s → (V →ₗ[R] R)) (M : Fin s → Fin s → R),
      ∀ (x : V) (i : Fin s),
        (P.evalScale x i).coeff 0 = g₀ i ∧
        (P.evalScale x i).coeff 1 = g₁ i x ∧
        (P.evalScale x i).coeff 2 = ∑ k : Fin s, M i k * (p k x * q k x) := by
  induction P with
  | nil =>
    exact ⟨Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun _ i => i.elim0⟩
  | @mul s prev c₁ ℓ₁ a₁ c₂ ℓ₂ a₂ ih =>
    obtain ⟨g₀, g₁, p, q, M, hprev⟩ := ih
    let α : R := c₁ + ∑ j : Fin s, a₁ j * g₀ j
    let β : R := c₂ + ∑ j : Fin s, a₂ j * g₀ j
    let p_new : V →ₗ[R] R := ℓ₁ + ∑ j : Fin s, a₁ j • g₁ j
    let q_new : V →ₗ[R] R := ℓ₂ + ∑ j : Fin s, a₂ j • g₁ j
    let mL (k : Fin s) : R := ∑ j : Fin s, a₁ j * M j k
    let mR (k : Fin s) : R := ∑ j : Fin s, a₂ j * M j k
    let g₀' : Fin (s + 1) → R := Fin.snoc g₀ (α * β)
    let g₁' : Fin (s + 1) → (V →ₗ[R] R) := Fin.snoc g₁ (α • q_new + β • p_new)
    let p' : Fin (s + 1) → (V →ₗ[R] R) := Fin.snoc p p_new
    let q' : Fin (s + 1) → (V →ₗ[R] R) := Fin.snoc q q_new
    let M' : Fin (s + 1) → Fin (s + 1) → R :=
      Fin.lastCases
        (Fin.snoc (fun k => α * mR k + β * mL k) 1)
        (fun i₀ => Fin.snoc (M i₀) 0)
    refine ⟨g₀', g₁', p', q', M', fun x i => ?_⟩
    induction i using Fin.lastCases with
    | cast i₀ =>
      obtain ⟨h0, h1, h2⟩ := hprev x i₀
      refine ⟨?_, ?_, ?_⟩
      · simpa [PolySLP.evalScale, g₀', Fin.snoc_castSucc] using h0
      · simpa [PolySLP.evalScale, g₁', Fin.snoc_castSucc] using h1
      · simp only [PolySLP.evalScale, Fin.snoc_castSucc, h2]
        rw [Fin.sum_univ_castSucc]
        simp [M', p', q', Fin.lastCases_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    | last =>
      let fL : R[X] := Polynomial.C c₁ + Polynomial.C (ℓ₁ x) * Polynomial.X +
        ∑ j : Fin s, Polynomial.C (a₁ j) * prev.evalScale x j
      let fR : R[X] := Polynomial.C c₂ + Polynomial.C (ℓ₂ x) * Polynomial.X +
        ∑ j : Fin s, Polynomial.C (a₂ j) * prev.evalScale x j
      have hfL0 : fL.coeff 0 = α := by
        simp only [fL, Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C_zero,
          Polynomial.coeff_mul_X_zero, add_zero, Polynomial.coeff_C_mul]
        refine congrArg (c₁ + ·) (Finset.sum_congr rfl fun j _ => by rw [(hprev x j).1])
      have hfR0 : fR.coeff 0 = β := by
        simp only [fR, Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C_zero,
          Polynomial.coeff_mul_X_zero, add_zero, Polynomial.coeff_C_mul]
        refine congrArg (c₂ + ·) (Finset.sum_congr rfl fun j _ => by rw [(hprev x j).1])
      have hfL1 : fL.coeff 1 = p_new x := by
        have hcx : (Polynomial.C (ℓ₁ x) * Polynomial.X).coeff 1 = ℓ₁ x := by
          rw [mul_comm, Polynomial.coeff_X_mul, Polynomial.coeff_C_zero]
        simp only [fL, p_new, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
          Polynomial.coeff_C_succ, hcx, zero_add, Polynomial.coeff_C_mul,
          LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        refine congrArg (ℓ₁ x + ·) (Finset.sum_congr rfl fun j _ => by rw [(hprev x j).2.1])
      have hfR1 : fR.coeff 1 = q_new x := by
        have hcx : (Polynomial.C (ℓ₂ x) * Polynomial.X).coeff 1 = ℓ₂ x := by
          rw [mul_comm, Polynomial.coeff_X_mul, Polynomial.coeff_C_zero]
        simp only [fR, q_new, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
          Polynomial.coeff_C_succ, hcx, zero_add, Polynomial.coeff_C_mul,
          LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        refine congrArg (ℓ₂ x + ·) (Finset.sum_congr rfl fun j _ => by rw [(hprev x j).2.1])
      have hcx2 (r : R) : (Polynomial.C r * Polynomial.X).coeff 2 = 0 := by
        rw [mul_comm, show (2 : ℕ) = 1 + 1 from rfl, Polynomial.coeff_X_mul, Polynomial.coeff_C_succ]
      have hfL2 : fL.coeff 2 = ∑ k : Fin s, mL k * (p k x * q k x) := by
        simp only [fL, Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C_succ,
          hcx2, add_zero, zero_add, Polynomial.coeff_C_mul]
        have hexp (j : Fin s) : a₁ j * (prev.evalScale x j).coeff 2 =
            ∑ k : Fin s, (a₁ j * M j k) * (p k x * q k x) := by
          rw [(hprev x j).2.2, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
        simp_rw [hexp]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_mul]
      have hfR2 : fR.coeff 2 = ∑ k : Fin s, mR k * (p k x * q k x) := by
        simp only [fR, Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C_succ,
          hcx2, add_zero, zero_add, Polynomial.coeff_C_mul]
        have hexp (j : Fin s) : a₂ j * (prev.evalScale x j).coeff 2 =
            ∑ k : Fin s, (a₂ j * M j k) * (p k x * q k x) := by
          rw [(hprev x j).2.2, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
        simp_rw [hexp]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_mul]
      simp only [PolySLP.evalScale, Fin.snoc_last]
      change (fL * fR).coeff 0 = g₀' (Fin.last s) ∧
        (fL * fR).coeff 1 = g₁' (Fin.last s) x ∧
        (fL * fR).coeff 2 = ∑ k : Fin (s + 1), M' (Fin.last s) k * (p' k x * q' k x)
      refine ⟨?_, ?_, ?_⟩
      · rw [coeff_zero_mul', hfL0, hfR0]; simp [g₀']
      · rw [coeff_one_mul', hfL0, hfR0, hfL1, hfR1]
        simp only [g₁', Fin.snoc_last, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        ring
      · rw [coeff_two_mul', hfL0, hfR0, hfL1, hfR1, hfL2, hfR2, Fin.sum_univ_castSucc]
        simp only [M', p', q', Fin.lastCases_last, Fin.snoc_castSucc, Fin.snoc_last, one_mul,
          Finset.mul_sum, Finset.sum_mul]
        have hrearr :
            (∑ i : Fin s, α * (mR i * (p i x * q i x))) + p_new x * q_new x +
                (∑ i : Fin s, mL i * (p i x * q i x) * β) =
              ((∑ i : Fin s, α * (mR i * (p i x * q i x))) +
                (∑ i : Fin s, mL i * (p i x * q i x) * β)) + p_new x * q_new x := by ring
        rw [hrearr, ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun k _ => by ring

/-- **Strassen's homogeneous degree-2 theorem for matrix `PolySLP`s:** over any infinite
integral domain `R`, if `ComputesWithGates R Φ L` holds and `t ↦ Φ (t • W)` agrees entrywise
with a polynomial matrix `Ψ W` whose `t^2` coefficient is `Φ₂ W`, then `Φ₂` admits a
`Whole.ProductForm R Φ₂ (Fin L)` of length `L`. -/
theorem productForm_of_computesWithGates_poly {R : Type*} [CommRing R] [IsDomain R] [Infinite R]
    {N L : ℕ} {Φ Φ₂ : Square N R → Square N R}
    (Ψ : Square N R → Square N R[X])
    (heval : ∀ (W : Square N R) (t : R) (a b : Fin N), (Ψ W a b).eval t = Φ (t • W) a b)
    (hcoeff2 : ∀ (W : Square N R) (a b : Fin N), (Ψ W a b).coeff 2 = Φ₂ W a b)
    (hcomp : ComputesWithGates R Φ L) :
    Whole.ProductForm R Φ₂ (Fin L) := by
  obtain ⟨P, w₀, A₀, w, hΦ⟩ := hcomp
  obtain ⟨g₀, g₁, p, q, M, hquad⟩ := P.evalScale_quad_decomp
  refine ⟨p, q, fun k => ∑ i : Fin L, M i k • w i, fun W => ?_⟩
  ext a b
  let S : R[X] := Polynomial.C (w₀ a b) + Polynomial.C (A₀ W a b) * Polynomial.X +
    ∑ i : Fin L, P.evalScale W i * Polynomial.C (w i a b)
  have hS_eq : S = Ψ W a b := by
    apply sub_eq_zero.mp
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.infinite_univ.mono fun t _ => ?_
    change Polynomial.IsRoot (S - Ψ W a b) t
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, sub_eq_zero,
      heval W t a b, hΦ (t • W)]
    simp only [S, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_finsetSum,
      Polynomial.eval_C, Polynomial.eval_X, P.evalScale_eval W t,
      Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, map_smul, smul_eq_mul]
    congr 1
    ring
  rw [← hcoeff2 W a b, ← hS_eq]
  have hcx2 : (Polynomial.C (A₀ W a b) * Polynomial.X).coeff 2 = 0 := by
    rw [mul_comm, show (2 : ℕ) = 1 + 1 from rfl, Polynomial.coeff_X_mul, Polynomial.coeff_C_succ]
  simp only [S, Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C_succ,
    hcx2, add_zero, zero_add, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hterm (i : Fin L) : (P.evalScale W i * Polynomial.C (w i a b)).coeff 2 =
      ∑ k : Fin L, (p k W * q k W) * (M i k * w i a b) := by
    rw [mul_comm, Polynomial.coeff_C_mul, (hquad W i).2.2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum]

/-- Applying Strassen degree-2 extraction to `midpointUnroll`: over any infinite field `K`
with `(2 : K) ≠ 0` and `h ≠ 0`, any `PolySLP` of `L` nonscalar multiplications computing
`midpointUnroll inv h k` yields an exact `Whole.ProductForm K (zeitlinField K Δ inv) (Fin L)`. -/
theorem productForm_zeitlin_of_midpointUnroll_slp {K : Type*} [Field K] [Infinite K]
    {N k L : ℕ} (h2 : (2 : K) ≠ 0) (Δ inv : Square N K →ₗ[K] Square N K)
    (h : K) (hh : h ≠ 0)
    (hcomp : ComputesWithGates K (midpointUnroll inv h k) L) :
    Whole.ProductForm K (Whole.zeitlinField K Δ inv) (Fin L) := by
  let Ψ (W : Square N K) : Square N K[X] :=
    Matrix.of fun a b => Polynomial.X * midpointScaledPoly inv h k W a b
  have hpf_scaled : Whole.ProductForm K
      (fun W => (midpointJetCoeff (K := K) k * h) • Whole.zeitlinField K Δ inv W) (Fin L) := by
    refine productForm_of_computesWithGates_poly Ψ (fun W t a b => ?_) (fun W a b => ?_) hcomp
    · simp only [Ψ, Matrix.of_apply, Polynomial.eval_mul, Polynomial.eval_X]
      let ev_t : K[X] →ₐ[K] K := Polynomial.aeval t
      have hmap := congrFun (congrFun
        (map_midpointUnrollHalf ev_t inv (Polynomial.C (h / 2) * Polynomial.X) k (liftMat K[X] W))
        a) b
      have hu : ev_t (Polynomial.C (h / 2) * Polynomial.X) = (t * h) / 2 := by
        simp [ev_t]; ring
      have hW : (liftMat K[X] W).map ev_t = W := by
        ext i j; simp [liftMat, ev_t]
      have hid : extendLin K inv = inv := by
        refine LinearMap.ext fun M => ?_
        have hM (X : Square N K) : liftMat K X = X := by ext i j; rfl
        have hext := extendLin_liftMat K inv M
        rwa [hM M, hM (inv M)] at hext
      rw [hu, hW, hid] at hmap
      have haeval : ev_t (midpointScaledPoly inv h k W a b) =
          (midpointScaledPoly inv h k W a b).eval t := by
        simp [ev_t, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      have hmap' : (midpointScaledPoly inv h k W a b).eval t =
          midpointUnrollHalf inv (t * h / 2) k W a b := by
        rw [← haeval]
        exact hmap
      rw [hmap', midpointUnroll_smul, midpointUnroll_eq_half]
      simp [Matrix.smul_apply, smul_eq_mul]
    · simp only [Ψ, Matrix.of_apply, show (2 : ℕ) = 1 + 1 from rfl, Polynomial.coeff_X_mul]
      have h1 := congrFun (congrFun (midpointScaledPoly_coeff_one h2 Δ inv h k W) a) b
      simpa only [Matrix.of_apply] using h1
  obtain ⟨p, q, w, hform⟩ := hpf_scaled
  have hnz : midpointJetCoeff (K := K) k * h ≠ 0 :=
    mul_ne_zero (midpointJetCoeff_ne_zero h2 k) hh
  refine ⟨p, q, fun i => (midpointJetCoeff (K := K) k * h)⁻¹ • w i, fun W => ?_⟩
  have hW := congrArg ((midpointJetCoeff (K := K) k * h)⁻¹ • ·) (hform W)
  rw [smul_smul, inv_mul_cancel₀ hnz, one_smul, Finset.smul_sum] at hW
  exact hW.trans (Finset.sum_congr rfl fun i _ => by rw [smul_comm])

/-- Linear-plus-gate matrix representation with zero constant part, used to construct explicit
`PolySLP`s for `midpointUnrollHalf` from any matrix-multiplication scheme. -/
private structure LinGateMat (R : Type*) [CommRing R] (N s : ℕ) where
  lin : Square N R →ₗ[R] Square N R
  coeff : Fin s → Square N R

private def LinGateMat.evalAt {R : Type*} [CommRing R] {N s : ℕ}
    (M : LinGateMat R N s) (P : PolySLP R (Square N R) s) (W : Square N R) : Square N R :=
  M.lin W + ∑ j : Fin s, (P.eval W j) • M.coeff j

private def LinGateMat.pad {R : Type*} [CommRing R] {N s : ℕ}
    (M : LinGateMat R N s) : ∀ r : ℕ, LinGateMat R N (s + r)
  | 0 => M
  | r + 1 =>
      let prev := M.pad r
      { lin := prev.lin
        coeff := Fin.snoc prev.coeff 0 }

private theorem LinGateMat.evalAt_snoc_zero {R : Type*} [CommRing R] {N s : ℕ}
    (M : LinGateMat R N s) (P : PolySLP R (Square N R) s)
    (c₁ : R) (ℓ₁ : Square N R →ₗ[R] R) (a₁ : Fin s → R)
    (c₂ : R) (ℓ₂ : Square N R →ₗ[R] R) (a₂ : Fin s → R) (W : Square N R) :
    (LinGateMat.mk M.lin (Fin.snoc M.coeff 0)).evalAt
      (.mul P c₁ ℓ₁ a₁ c₂ ℓ₂ a₂) W = M.evalAt P W := by
  simp [LinGateMat.evalAt, PolySLP.eval, Fin.sum_univ_castSucc]

private def appendMatGates {R : Type*} [CommRing R] {N s : ℕ}
    (P₀ : PolySLP R (Square N R) s)
    (u v : (r : ℕ) → Fin r → Square N R →ₗ[R] R)
    (A B : LinGateMat R N s) :
    (r : ℕ) → (Fin r → Square N R →ₗ[R] R) → (Fin r → Square N R →ₗ[R] R) →
      PolySLP R (Square N R) (s + r)
  | 0, _, _ => P₀
  | m + 1, um, vm =>
      let Pprev := appendMatGates P₀ u v A B m
        (fun t => um t.castSucc) (fun t => vm t.castSucc)
      let Ap := A.pad m
      let Bp := B.pad m
      let u_last := um (Fin.last m)
      let v_last := vm (Fin.last m)
      .mul Pprev
        0 (u_last.comp Ap.lin) (fun j => u_last (Ap.coeff j))
        0 (v_last.comp Bp.lin) (fun j => v_last (Bp.coeff j))

private theorem pad_eval_appendMatGates {R : Type*} [CommRing R] {N s : ℕ}
    (P₀ : PolySLP R (Square N R) s)
    (u v : (r : ℕ) → Fin r → Square N R →ₗ[R] R)
    (A B C : LinGateMat R N s)
    (r : ℕ) (ur vr : Fin r → Square N R →ₗ[R] R) (W : Square N R) :
    (C.pad r).evalAt (appendMatGates P₀ u v A B r ur vr) W = C.evalAt P₀ W := by
  induction r with
  | zero => rfl
  | succ m ih =>
    unfold LinGateMat.pad appendMatGates
    rw [LinGateMat.evalAt_snoc_zero]
    exact ih _ _

private theorem appendMatGates_new_vals {R : Type*} [CommRing R] {N s : ℕ}
    (P₀ : PolySLP R (Square N R) s)
    (u v : (r : ℕ) → Fin r → Square N R →ₗ[R] R)
    (A B : LinGateMat R N s)
    (r : ℕ) (ur vr : Fin r → Square N R →ₗ[R] R) (W : Square N R) :
    (∀ j : Fin s, (appendMatGates P₀ u v A B r ur vr).eval W
      (Fin.castAdd r j) = P₀.eval W j) ∧
    (∀ t : Fin r, (appendMatGates P₀ u v A B r ur vr).eval W
      (Fin.natAdd s t) = ur t (A.evalAt P₀ W) * vr t (B.evalAt P₀ W)) := by
  induction r with
  | zero =>
    exact ⟨fun j => rfl, fun t => t.elim0⟩
  | succ m ih =>
    obtain ⟨ih_old, ih_new⟩ := ih (fun t => ur t.castSucc) (fun t => vr t.castSucc)
    let Pprev := appendMatGates P₀ u v A B m
      (fun t => ur t.castSucc) (fun t => vr t.castSucc)
    constructor
    · intro j
      have hcast : Fin.castAdd (m + 1) j = (Fin.castAdd m j).castSucc := by
        ext; rfl
      rw [hcast]
      simpa only [appendMatGates, PolySLP.eval, Fin.snoc_castSucc] using ih_old j
    · intro t
      induction t using Fin.lastCases with
      | cast t₀ =>
        have hnat : Fin.natAdd s t₀.castSucc = (Fin.natAdd s t₀).castSucc := by
          ext; rfl
        rw [hnat]
        simpa only [appendMatGates, PolySLP.eval, Fin.snoc_castSucc] using ih_new t₀
      | last =>
        have hlast : Fin.natAdd s (Fin.last m) = Fin.last (s + m) := by
          ext; simp
        rw [hlast]
        simp only [appendMatGates, PolySLP.eval, Fin.snoc_last, zero_add]
        have hA : ur (Fin.last m) (A.evalAt P₀ W) =
            (ur (Fin.last m)).comp (A.pad m).lin W +
              ∑ j : Fin (s + m), ur (Fin.last m) ((A.pad m).coeff j) * Pprev.eval W j := by
          rw [← pad_eval_appendMatGates P₀ u v A B A m
            (fun t => ur t.castSucc) (fun t => vr t.castSucc) W]
          simp only [LinGateMat.evalAt, map_add, map_sum, map_smul, smul_eq_mul,
            LinearMap.comp_apply]
          congr 1
          exact Finset.sum_congr rfl fun x _ => mul_comm _ _
        have hB : vr (Fin.last m) (B.evalAt P₀ W) =
            (vr (Fin.last m)).comp (B.pad m).lin W +
              ∑ j : Fin (s + m), vr (Fin.last m) ((B.pad m).coeff j) * Pprev.eval W j := by
          rw [← pad_eval_appendMatGates P₀ u v A B B m
            (fun t => ur t.castSucc) (fun t => vr t.castSucc) W]
          simp only [LinGateMat.evalAt, map_add, map_sum, map_smul, smul_eq_mul,
            LinearMap.comp_apply]
          congr 1
          exact Finset.sum_congr rfl fun x _ => mul_comm _ _
        rw [hA, hB]

private def appendMatMul {R : Type*} [CommRing R] {N s r : ℕ}
    (u v : Fin r → Square N R →ₗ[R] R) (w : Fin r → Square N R)
    (P₀ : PolySLP R (Square N R) s) (A B : LinGateMat R N s) :
    PolySLP R (Square N R) (s + r) × LinGateMat R N (s + r) :=
  let P₁ := appendMatGates P₀ (fun _ _ => 0) (fun _ _ => 0) A B r u v
  let M : LinGateMat R N (s + r) :=
    { lin := 0
      coeff := fun idx =>
        if h : idx.val < s then 0
        else w ⟨idx.val - s, by omega⟩ }
  (P₁, M)

private theorem appendMatMul_spec {R : Type*} [CommRing R] {N s r : ℕ}
    {u v : Fin r → Square N R →ₗ[R] R} {w : Fin r → Square N R}
    (hlaw : ∀ X Y : Square N R, X * Y = ∑ t : Fin r, (u t X * v t Y) • w t)
    (P₀ : PolySLP R (Square N R) s) (A B : LinGateMat R N s) :
    let res := appendMatMul u v w P₀ A B
    (∀ W, res.2.evalAt res.1 W = A.evalAt P₀ W * B.evalAt P₀ W) ∧
    (∀ (C : LinGateMat R N s) W, (C.pad r).evalAt res.1 W = C.evalAt P₀ W) := by
  refine ⟨fun W => ?_, fun C W =>
    pad_eval_appendMatGates P₀ (fun _ _ => 0) (fun _ _ => 0) A B C r u v W⟩
  unfold appendMatMul LinGateMat.evalAt
  simp only [LinearMap.zero_apply, zero_add]
  rw [Fin.sum_univ_add, hlaw]
  have h1 : (∑ i : Fin s,
      (appendMatGates P₀ (fun _ _ => 0) (fun _ _ => 0) A B r u v).eval W (Fin.castAdd r i) •
        (if h : (Fin.castAdd r i).val < s then (0 : Square N R)
         else w ⟨(Fin.castAdd r i).val - s, by omega⟩)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hlt : (Fin.castAdd r i).val < s := by simp [i.isLt]
    rw [dite_eq_left_iff.mpr (fun h => absurd hlt h), smul_zero]
  rw [h1, zero_add]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hge : ¬ (Fin.natAdd s t).val < s := by simp
  have hsub : (⟨(Fin.natAdd s t).val - s, by omega⟩ : Fin r) = t := by
    ext; simp
  have hif : (if h : (Fin.natAdd s t).val < s then (0 : Square N R)
      else w ⟨(Fin.natAdd s t).val - s, by omega⟩) = w t :=
    (dite_eq_right_iff.mpr fun h => absurd h hge).trans (congrArg w hsub)
  rw [hif, (appendMatGates_new_vals P₀ (fun _ _ => 0) (fun _ _ => 0) A B r u v W).2 t]
  rfl

private def LinGateMat.compLin {R : Type*} [CommRing R] {N s : ℕ}
    (L : Square N R →ₗ[R] Square N R) (M : LinGateMat R N s) : LinGateMat R N s where
  lin := L.comp M.lin
  coeff j := L (M.coeff j)

private theorem LinGateMat.evalAt_compLin {R : Type*} [CommRing R] {N s : ℕ}
    (L : Square N R →ₗ[R] Square N R) (M : LinGateMat R N s)
    (P : PolySLP R (Square N R) s) (W : Square N R) :
    (M.compLin L).evalAt P W = L (M.evalAt P W) := by
  simp [LinGateMat.evalAt, LinGateMat.compLin, map_add, map_sum, map_smul]

private def LinGateMat.combo3 {R : Type*} [CommRing R] {N s : ℕ}
    (A M₁ M₂ M₃ : LinGateMat R N s) (c₁ c₂ : R) : LinGateMat R N s where
  lin := A.lin + c₁ • (M₁.lin - M₂.lin) + c₂ • M₃.lin
  coeff j := A.coeff j + c₁ • (M₁.coeff j - M₂.coeff j) + c₂ • M₃.coeff j

private theorem LinGateMat.evalAt_combo3 {R : Type*} [CommRing R] {N s : ℕ}
    (A M₁ M₂ M₃ : LinGateMat R N s) (c₁ c₂ : R)
    (P : PolySLP R (Square N R) s) (W : Square N R) :
    (LinGateMat.combo3 A M₁ M₂ M₃ c₁ c₂).evalAt P W =
      A.evalAt P W + c₁ • (M₁.evalAt P W - M₂.evalAt P W) + c₂ • M₃.evalAt P W := by
  ext a b
  simp only [LinGateMat.evalAt, LinGateMat.combo3, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  have hsum : (∑ x : Fin s, P.eval W x *
        (A.coeff x a b + c₁ * (M₁.coeff x a b - M₂.coeff x a b) + c₂ * M₃.coeff x a b)) =
      (∑ x : Fin s, P.eval W x * A.coeff x a b) +
        c₁ * ((∑ x : Fin s, P.eval W x * M₁.coeff x a b) -
          (∑ x : Fin s, P.eval W x * M₂.coeff x a b)) +
        c₂ * (∑ x : Fin s, P.eval W x * M₃.coeff x a b) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hsum]
  ring

private def PolySLP.castLen {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {a b : ℕ} (h : a = b) (P : PolySLP R V a) : PolySLP R V b :=
  h ▸ P

private def LinGateMat.castLen {R : Type*} [CommRing R] {N a b : ℕ}
    (h : a = b) (M : LinGateMat R N a) : LinGateMat R N b :=
  h ▸ M

private theorem evalAt_castLen {R : Type*} [CommRing R] {N a b : ℕ}
    (h : a = b) (P : PolySLP R (Square N R) a) (M : LinGateMat R N a) (W : Square N R) :
    (M.castLen h).evalAt (P.castLen h) W = M.evalAt P W := by
  subst h; rfl

/-- **Explicit upper bound for `midpointUnrollHalf`:** any `Separated R (matMul N R) (Fin r)`
scheme evaluates the `k`-step unrolled Modin–Viviani midpoint map using `(3 * k + 3) * r`
nonscalar multiplications. -/
theorem midpointUnrollHalf_computesWithGates {R : Type*} [CommRing R] {N r : ℕ}
    (inv : Square N R →ₗ[R] Square N R) (u : R) (k : ℕ)
    (hsep : Whole.Separated R (Whole.matMul N R) (Fin r)) :
    ComputesWithGates R (midpointUnrollHalf inv u k) ((3 * k + 3) * r) := by
  obtain ⟨u_f, v_f, w_f, hlaw⟩ := hsep
  have step3 : ∀ (s : ℕ) (P : PolySLP R (Square N R) s) (Base Z : LinGateMat R N s) (c₂ : R),
      ∃ (P' : PolySLP R (Square N R) (s + 3 * r)) (Out Base' : LinGateMat R N (s + 3 * r)),
        (∀ W, Out.evalAt P' W =
          Base.evalAt P W + u • (inv (Z.evalAt P W) * Z.evalAt P W -
            Z.evalAt P W * inv (Z.evalAt P W)) +
            c₂ • (inv (Z.evalAt P W) * Z.evalAt P W * inv (Z.evalAt P W))) ∧
        (∀ W, Base'.evalAt P' W = Base.evalAt P W) := by
    intro s P Base Z c₂
    let Pz := Z.compLin inv
    let r1 := appendMatMul u_f v_f w_f P Pz Z
    have s1 := appendMatMul_spec hlaw P Pz Z
    let r2 := appendMatMul u_f v_f w_f r1.1 (Z.pad r) (Pz.pad r)
    have s2 := appendMatMul_spec hlaw r1.1 (Z.pad r) (Pz.pad r)
    let r3 := appendMatMul u_f v_f w_f r2.1 (r1.2.pad r) ((Pz.pad r).pad r)
    have s3 := appendMatMul_spec hlaw r2.1 (r1.2.pad r) ((Pz.pad r).pad r)
    let Base3 := ((Base.pad r).pad r).pad r
    let Out0 := LinGateMat.combo3 Base3 ((r1.2.pad r).pad r) (r2.2.pad r) r3.2 u c₂
    have hlen : s + r + r + r = s + 3 * r := by ring
    refine ⟨r3.1.castLen hlen, Out0.castLen hlen, Base3.castLen hlen, fun W => ?_, fun W => ?_⟩
    · rw [evalAt_castLen, LinGateMat.evalAt_combo3]
      have hB3 : Base3.evalAt r3.1 W = Base.evalAt P W := by
        dsimp [Base3]
        rw [s3.2, s2.2, s1.2]
      have hM1 : ((r1.2.pad r).pad r).evalAt r3.1 W = inv (Z.evalAt P W) * Z.evalAt P W := by
        rw [s3.2, s2.2, s1.1, LinGateMat.evalAt_compLin]
      have hM2 : (r2.2.pad r).evalAt r3.1 W = Z.evalAt P W * inv (Z.evalAt P W) := by
        rw [s3.2, s2.1, s1.2, s1.2, LinGateMat.evalAt_compLin]
      have hM3 : r3.2.evalAt r3.1 W =
          inv (Z.evalAt P W) * Z.evalAt P W * inv (Z.evalAt P W) := by
        rw [s3.1, s2.2, s1.1, s2.2, s1.2, LinGateMat.evalAt_compLin]
      rw [hB3, hM1, hM2, hM3]
    · rw [evalAt_castLen]
      dsimp [Base3]
      rw [s3.2, s2.2, s1.2]
  have iter_build : ∀ j : ℕ,
      ∃ (Pj : PolySLP R (Square N R) (3 * j * r))
        (Zj Wj : LinGateMat R N (3 * j * r)),
        (∀ W, Zj.evalAt Pj W = picardIterHalf inv u W j) ∧
        (∀ W, Wj.evalAt Pj W = W) := by
    intro j
    induction j with
    | zero =>
      have h0 : 3 * 0 * r = 0 := by ring
      let W0 : LinGateMat R N 0 := { lin := LinearMap.id, coeff := Fin.elim0 }
      refine ⟨(PolySLP.nil).castLen h0.symm, W0.castLen h0.symm, W0.castLen h0.symm,
        fun W => ?_, fun W => ?_⟩
      · rw [evalAt_castLen]; simp [W0, LinGateMat.evalAt, picardIterHalf]
      · rw [evalAt_castLen]; simp [W0, LinGateMat.evalAt]
    | succ j ih =>
      obtain ⟨Pj, Zj, Wj, hZj, hWj⟩ := ih
      obtain ⟨P', Out, Base', hOut, hBase'⟩ := step3 (3 * j * r) Pj Wj Zj (u ^ 2)
      have hlen : 3 * j * r + 3 * r = 3 * (j + 1) * r := by ring
      refine ⟨P'.castLen hlen, Out.castLen hlen, Base'.castLen hlen, fun W => ?_, fun W => ?_⟩
      · rw [evalAt_castLen, hOut W, hWj W, hZj W]
        rfl
      · rw [evalAt_castLen, hBase' W, hWj W]
  obtain ⟨Pk, Zk, _, hZk, _⟩ := iter_build k
  obtain ⟨Pfin, OutFin, _, hOutFin, _⟩ := step3 (3 * k * r) Pk Zk Zk (-(u ^ 2))
  have hlen : 3 * k * r + 3 * r = (3 * k + 3) * r := by ring
  let Pfinal := Pfin.castLen hlen
  let OutFinal := OutFin.castLen hlen
  refine ⟨Pfinal, 0, OutFinal.lin, OutFinal.coeff, fun W => ?_⟩
  rw [zero_add]
  change midpointUnrollHalf inv u k W = OutFinal.evalAt Pfinal W
  rw [evalAt_castLen, hOutFin W, hZk W, midpointUnrollHalf, midpointReadoutHalf_expand,
    neg_smul, sub_eq_add_neg]

end StraightLinePrograms

/-! ## 4. Local-Ring Specialization, Zariski Border Rank, and `h → 0` Descent -/

section SpecializationAndBorderRank

open scoped nonZeroDivisors

/-- A rational function `x ∈ F(h)` (`RatFunc F`) is regular at `h = h₀` when its reduced monic
denominator is nonzero at `h₀`. -/
def IsRegularAt {F : Type*} [Field F] (h₀ : F) (x : RatFunc F) : Prop :=
  (x.denom).eval h₀ ≠ 0

theorem isRegularAt_zero_elem {F : Type*} [Field F] (h₀ : F) :
    IsRegularAt h₀ (0 : RatFunc F) := by
  rw [IsRegularAt, RatFunc.denom_zero, Polynomial.eval_one]
  exact one_ne_zero

theorem isRegularAt_one_elem {F : Type*} [Field F] (h₀ : F) :
    IsRegularAt h₀ (1 : RatFunc F) := by
  rw [IsRegularAt, RatFunc.denom_one, Polynomial.eval_one]
  exact one_ne_zero

theorem isRegularAt_algebraMap_poly {F : Type*} [Field F] (h₀ : F) (P : F[X]) :
    IsRegularAt h₀ (algebraMap F[X] (RatFunc F) P) := by
  rw [IsRegularAt, RatFunc.denom_algebraMap, Polynomial.eval_one]
  exact one_ne_zero

theorem isRegularAt_C {F : Type*} [Field F] (h₀ c : F) :
    IsRegularAt h₀ (RatFunc.C c) := by
  rw [IsRegularAt, RatFunc.denom_C, Polynomial.eval_one]
  exact one_ne_zero

theorem isRegularAt_X {F : Type*} [Field F] (h₀ : F) :
    IsRegularAt h₀ (RatFunc.X : RatFunc F) := by
  rw [IsRegularAt, RatFunc.denom_X, Polynomial.eval_one]
  exact one_ne_zero

theorem isRegularAt_add {F : Type*} [Field F] {h₀ : F} {x y : RatFunc F}
    (hx : IsRegularAt h₀ x) (hy : IsRegularAt h₀ y) :
    IsRegularAt h₀ (x + y) := by
  rcases RatFunc.denom_add_dvd x y with ⟨q, hq⟩
  have hev := congrArg (Polynomial.eval h₀) hq
  simp only [Polynomial.eval_mul] at hev
  intro (h0 : (x + y).denom.eval h₀ = 0)
  rw [h0, zero_mul] at hev
  exact mul_ne_zero hx hy hev

theorem isRegularAt_mul {F : Type*} [Field F] {h₀ : F} {x y : RatFunc F}
    (hx : IsRegularAt h₀ x) (hy : IsRegularAt h₀ y) :
    IsRegularAt h₀ (x * y) := by
  rcases RatFunc.denom_mul_dvd x y with ⟨q, hq⟩
  have hev := congrArg (Polynomial.eval h₀) hq
  simp only [Polynomial.eval_mul] at hev
  intro (h0 : (x * y).denom.eval h₀ = 0)
  rw [h0, zero_mul] at hev
  exact mul_ne_zero hx hy hev

theorem isRegularAt_neg {F : Type*} [Field F] {h₀ : F} {x : RatFunc F}
    (hx : IsRegularAt h₀ x) :
    IsRegularAt h₀ (-x) := by
  have hneg1 : IsRegularAt h₀ (RatFunc.C (-1 : F)) := isRegularAt_C h₀ (-1)
  have heq : -x = RatFunc.C (-1 : F) * x := by simp [map_neg, map_one]
  rw [heq]
  exact isRegularAt_mul hneg1 hx

/-- The local ring `F[h]_{(h - h₀)} ⊆ F(h)` of rational functions regular at `h = h₀`. -/
def regularAtSubring {F : Type*} [Field F] (h₀ : F) : Subring (RatFunc F) where
  carrier := {x | IsRegularAt h₀ x}
  mul_mem' := isRegularAt_mul
  one_mem' := isRegularAt_one_elem h₀
  add_mem' := isRegularAt_add
  zero_mem' := isRegularAt_zero_elem h₀
  neg_mem' := isRegularAt_neg

/-- Specialization ring homomorphism `ev_{h₀} : F[h]_{(h - h₀)} →+* F`. -/
noncomputable def evalAtHom {F : Type*} [Field F] (h₀ : F) :
    regularAtSubring h₀ →+* F where
  toFun x := (x.1.num.eval h₀) / (x.1.denom.eval h₀)
  map_one' := by simp [RatFunc.num_one, RatFunc.denom_one]
  map_mul' x y := by
    have hm := congrArg (Polynomial.eval h₀) (RatFunc.num_denom_mul x.1 y.1)
    simp only [Polynomial.eval_mul] at hm
    have hx : x.1.denom.eval h₀ ≠ 0 := x.2
    have hy : y.1.denom.eval h₀ ≠ 0 := y.2
    have hxy : (x * y).1.denom.eval h₀ ≠ 0 := (x * y).2
    change ((x * y).1.num.eval h₀) / ((x * y).1.denom.eval h₀) =
      (x.1.num.eval h₀ / x.1.denom.eval h₀) * (y.1.num.eval h₀ / y.1.denom.eval h₀)
    field_simp [hx, hy, hxy]
    change (x.1 * y.1).num.eval h₀ * x.1.denom.eval h₀ * y.1.denom.eval h₀ =
      (x.1 * y.1).denom.eval h₀ * x.1.num.eval h₀ * y.1.num.eval h₀
    linear_combination hm
  map_zero' := by simp [RatFunc.num_zero, RatFunc.denom_zero]
  map_add' x y := by
    have ha := congrArg (Polynomial.eval h₀) (RatFunc.num_denom_add x.1 y.1)
    simp only [Polynomial.eval_mul, Polynomial.eval_add] at ha
    have hx : x.1.denom.eval h₀ ≠ 0 := x.2
    have hy : y.1.denom.eval h₀ ≠ 0 := y.2
    have hxy : (x + y).1.denom.eval h₀ ≠ 0 := (x + y).2
    change ((x + y).1.num.eval h₀) / ((x + y).1.denom.eval h₀) =
      (x.1.num.eval h₀ / x.1.denom.eval h₀) + (y.1.num.eval h₀ / y.1.denom.eval h₀)
    field_simp [hx, hy, hxy]
    linear_combination ha

theorem evalAtHom_C {F : Type*} [Field F] (h₀ c : F) :
    evalAtHom h₀ ⟨RatFunc.C c, isRegularAt_C h₀ c⟩ = c := by
  simp [evalAtHom, RatFunc.num_C, RatFunc.denom_C]

theorem evalAtHom_X {F : Type*} [Field F] (h₀ : F) :
    evalAtHom h₀ ⟨RatFunc.X, isRegularAt_X h₀⟩ = h₀ := by
  simp [evalAtHom, RatFunc.num_X, RatFunc.denom_X]

theorem evalAtHom_algebraMap_poly {F : Type*} [Field F] (h₀ : F) (P : F[X]) :
    evalAtHom h₀ ⟨algebraMap F[X] (RatFunc F) P, isRegularAt_algebraMap_poly h₀ P⟩ =
      P.eval h₀ := by
  simp [evalAtHom, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]

private theorem polyMap_nonZeroDiv {F L : Type*} [Field F] [Field L] (f : F →+* L) :
    F[X]⁰ ≤ L[X]⁰.comap (Polynomial.mapRingHom f) :=
  nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
    (Polynomial.map_injective f f.injective)

/-- Scalar extension of `RatFunc` induced by any field embedding `f : F →+* L`. -/
noncomputable def ratFuncMap {F L : Type*} [Field F] [Field L] (f : F →+* L) :
    RatFunc F →+* RatFunc L :=
  RatFunc.mapRingHom (Polynomial.mapRingHom f) (polyMap_nonZeroDiv f)

theorem ratFuncMap_algebraMap_poly {F L : Type*} [Field F] [Field L]
    (f : F →+* L) (P : F[X]) :
    ratFuncMap f (algebraMap F[X] (RatFunc F) P) =
      algebraMap L[X] (RatFunc L) (P.map f) := by
  change RatFunc.map (Polynomial.mapRingHom f) (polyMap_nonZeroDiv f)
    (algebraMap F[X] (RatFunc F) P) = _
  rw [RatFunc.map_apply, RatFunc.num_algebraMap, RatFunc.denom_algebraMap,
    Polynomial.coe_mapRingHom, Polynomial.map_one, map_one, div_one]

theorem ratFuncMap_C {F L : Type*} [Field F] [Field L] (f : F →+* L) (c : F) :
    ratFuncMap f (RatFunc.C c) = RatFunc.C (f c) := by
  rw [← RatFunc.algebraMap_C, ratFuncMap_algebraMap_poly, Polynomial.map_C, RatFunc.algebraMap_C]

theorem ratFuncMap_X {F L : Type*} [Field F] [Field L] (f : F →+* L) :
    ratFuncMap f (RatFunc.X : RatFunc F) = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, ratFuncMap_algebraMap_poly, Polynomial.map_X, RatFunc.algebraMap_X]

private theorem poly_eval_map {F L : Type*} [CommSemiring F] [CommSemiring L]
    (f : F →+* L) (P : F[X]) (x : F) :
    (P.map f).eval (f x) = f (P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => simp [Polynomial.map_add, ihp, ihq]
  | monomial n a => simp [Polynomial.map_monomial]

theorem isRegularAt_ratFuncMap {F L : Type*} [Field F] [Field L]
    (f : F →+* L) {h₀ : F} {x : RatFunc F} (hx : IsRegularAt h₀ x) :
    IsRegularAt (f h₀) (ratFuncMap f x) := by
  have hdiv : ratFuncMap f x =
      algebraMap L[X] (RatFunc L) (x.num.map f) /
        algebraMap L[X] (RatFunc L) (x.denom.map f) := by
    change RatFunc.map (Polynomial.mapRingHom f) (polyMap_nonZeroDiv f) x = _
    rw [RatFunc.map_apply, Polynomial.coe_mapRingHom]
  rw [IsRegularAt, hdiv]
  rcases RatFunc.denom_div_dvd (x.num.map f) (x.denom.map f) with ⟨q, hq⟩
  have hev := congrArg (Polynomial.eval (f h₀)) hq
  rw [Polynomial.eval_mul, poly_eval_map f x.denom h₀] at hev
  intro h0
  rw [h0, zero_mul] at hev
  exact hx (f.injective (hev.trans (map_zero f).symm))

private theorem algHom_aeval_apply {K A B σ : Type*} [CommRing K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] (φ : A →ₐ[K] B) (g : σ → A) (p : MvPolynomial σ K) :
    φ (MvPolynomial.aeval g p) = MvPolynomial.aeval (fun i => φ (g i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | mul_X p₁ i ih => simp [map_mul, ih]

/-- Universal rank-`r` vanishing: any polynomial over an algebraically closed field `K` that
vanishes on all rank-`≤ r` tensors over `K` vanishes on all rank-`≤ r` tensors over every
commutative `K`-algebra `A`. -/
theorem aeval_eq_zero_of_rankAtMost_algClosed {K A X Y Z : Type*}
    [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A] {r : ℕ}
    {p : MvPolynomial (X × Y × Z) K}
    (hp : ∀ S : Tensor K X Y Z, S.RankAtMost r → tensorEval S p = 0)
    {S : Tensor A X Y Z} (hS : S.RankAtMost r) :
    MvPolynomial.aeval (fun u : X × Y × Z => S u.1 u.2.1 u.2.2) p = 0 := by
  let _ : Infinite K := IsAlgClosed.instInfinite
  let Var := (Fin r × X) ⊕ (Fin r × Y) ⊕ (Fin r × Z)
  let U : Tensor (MvPolynomial Var K) X Y Z := fun x y z =>
    ∑ t : Fin r, MvPolynomial.X (Sum.inl (t, x)) *
      MvPolynomial.X (Sum.inr (Sum.inl (t, y))) *
      MvPolynomial.X (Sum.inr (Sum.inr (t, z)))
  let P_univ : MvPolynomial Var K :=
    MvPolynomial.aeval (fun u : X × Y × Z => U u.1 u.2.1 u.2.2) p
  have hP0 : P_univ = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [map_zero]
    let Sv : Tensor K X Y Z := fun x y z =>
      ∑ t : Fin r, v (Sum.inl (t, x)) * v (Sum.inr (Sum.inl (t, y))) *
        v (Sum.inr (Sum.inr (t, z)))
    have hSv : Sv.RankAtMost r :=
      ⟨fun t x => v (Sum.inl (t, x)),
       fun t y => v (Sum.inr (Sum.inl (t, y))),
       fun t z => v (Sum.inr (Sum.inr (t, z))), rfl⟩
    have hev : MvPolynomial.eval v P_univ = tensorEval Sv p := by
      change MvPolynomial.eval v (MvPolynomial.aeval (fun u : X × Y × Z => U u.1 u.2.1 u.2.2) p) =
        MvPolynomial.eval (fun u : X × Y × Z => Sv u.1 u.2.1 u.2.2) p
      rw [← MvPolynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval]
      change (MvPolynomial.aeval v)
        (MvPolynomial.aeval (fun u : X × Y × Z => U u.1 u.2.1 u.2.2) p) = _
      rw [algHom_aeval_apply]
      have hfun : (fun i : X × Y × Z => (MvPolynomial.aeval v) (U i.1 i.2.1 i.2.2)) =
          (fun i : X × Y × Z => Sv i.1 i.2.1 i.2.2) := by
        funext ⟨x, y, z⟩
        simp [U, Sv]
      rw [hfun]
      rfl
    rw [hev]
    exact hp Sv hSv
  rcases hS with ⟨a, b, c, rfl⟩
  let vA : Var → A := Sum.elim (fun tx => a tx.1 tx.2)
    (Sum.elim (fun ty => b ty.1 ty.2) (fun tz => c tz.1 tz.2))
  have hz := congrArg (MvPolynomial.aeval vA) hP0
  rw [map_zero] at hz
  change (MvPolynomial.aeval vA)
    (MvPolynomial.aeval (fun u : X × Y × Z => U u.1 u.2.1 u.2.2) p) = 0 at hz
  rw [algHom_aeval_apply] at hz
  have hfunA : (fun i : X × Y × Z => (MvPolynomial.aeval vA) (U i.1 i.2.1 i.2.2)) =
      (fun u : X × Y × Z => ∑ t : Fin r, Tensor.rankOne (a t) (b t) (c t) u.1 u.2.1 u.2.2) := by
    funext ⟨x, y, z⟩
    simp [U, vA, Tensor.rankOne]
  rwa [hfunA] at hz

private theorem ringHom_eval₂_apply {K A B σ : Type*} [CommSemiring K] [CommSemiring A]
    [CommSemiring B] (ψ : A →+* B) (φ : K →+* A) (g : σ → A) (p : MvPolynomial σ K) :
    ψ (MvPolynomial.eval₂ φ g p) = MvPolynomial.eval₂ (ψ.comp φ) (fun i => ψ (g i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | mul_X p₁ i ih => simp [map_mul, ih]

/-- Universal rank-`r` vanishing (`eval₂` form): any polynomial over an algebraically closed field
`K` that vanishes on all rank-`≤ r` tensors over `K` vanishes under `MvPolynomial.eval₂ φ` on all
rank-`≤ r` tensors over every commutative ring `A` and ring homomorphism `φ : K →+* A`. -/
theorem eval₂_eq_zero_of_rankAtMost_algClosed {K A X Y Z : Type*}
    [Field K] [IsAlgClosed K] [CommRing A] (φ : K →+* A) {r : ℕ}
    {p : MvPolynomial (X × Y × Z) K}
    (hp : ∀ S : Tensor K X Y Z, S.RankAtMost r → tensorEval S p = 0)
    {S : Tensor A X Y Z} (hS : S.RankAtMost r) :
    MvPolynomial.eval₂ φ (fun u : X × Y × Z => S u.1 u.2.1 u.2.2) p = 0 := by
  let _ : Infinite K := IsAlgClosed.instInfinite
  let Var := (Fin r × X) ⊕ (Fin r × Y) ⊕ (Fin r × Z)
  let U : Tensor (MvPolynomial Var K) X Y Z := fun x y z =>
    ∑ t : Fin r, MvPolynomial.X (Sum.inl (t, x)) *
      MvPolynomial.X (Sum.inr (Sum.inl (t, y))) *
      MvPolynomial.X (Sum.inr (Sum.inr (t, z)))
  let P_univ : MvPolynomial Var K :=
    MvPolynomial.eval₂ MvPolynomial.C (fun u : X × Y × Z => U u.1 u.2.1 u.2.2) p
  have hP0 : P_univ = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [map_zero]
    let Sv : Tensor K X Y Z := fun x y z =>
      ∑ t : Fin r, v (Sum.inl (t, x)) * v (Sum.inr (Sum.inl (t, y))) *
        v (Sum.inr (Sum.inr (t, z)))
    have hSv : Sv.RankAtMost r :=
      ⟨fun t x => v (Sum.inl (t, x)),
       fun t y => v (Sum.inr (Sum.inl (t, y))),
       fun t z => v (Sum.inr (Sum.inr (t, z))), rfl⟩
    have hev : MvPolynomial.eval v P_univ = tensorEval Sv p := by
      have hm := ringHom_eval₂_apply (MvPolynomial.eval v)
        MvPolynomial.C (fun u : X × Y × Z => U u.1 u.2.1 u.2.2) p
      have hid : (MvPolynomial.eval v).comp MvPolynomial.C = RingHom.id K := by
        ext c; simp
      have hfun : (fun i : X × Y × Z => MvPolynomial.eval v (U i.1 i.2.1 i.2.2)) =
          (fun u : X × Y × Z => Sv u.1 u.2.1 u.2.2) := by
        funext ⟨x, y, z⟩
        simp [U, Sv]
      change MvPolynomial.eval v (MvPolynomial.eval₂ MvPolynomial.C _ p) =
        MvPolynomial.eval₂ (RingHom.id K) (fun u : X × Y × Z => Sv u.1 u.2.1 u.2.2) p
      rw [hm, hid, hfun]
    rw [hev]
    exact hp Sv hSv
  rcases hS with ⟨a, b, c, rfl⟩
  let vA : Var → A := Sum.elim (fun tx => a tx.1 tx.2)
    (Sum.elim (fun ty => b ty.1 ty.2) (fun tz => c tz.1 tz.2))
  let evA : MvPolynomial Var K →+* A := MvPolynomial.eval₂Hom φ vA
  have hz := congrArg evA hP0
  rw [map_zero] at hz
  have hmA := ringHom_eval₂_apply evA MvPolynomial.C (fun u : X × Y × Z => U u.1 u.2.1 u.2.2) p
  have hcompA : evA.comp MvPolynomial.C = φ := by
    ext c; simp [evA]
  have hfunA : (fun i : X × Y × Z => evA (U i.1 i.2.1 i.2.2)) =
      (fun u : X × Y × Z => ∑ t : Fin r, Tensor.rankOne (a t) (b t) (c t) u.1 u.2.1 u.2.2) := by
    funext ⟨x, y, z⟩
    simp [evA, U, vA, Tensor.rankOne]
  change evA (MvPolynomial.eval₂ MvPolynomial.C _ p) = 0 at hz
  rwa [hmA, hcompA, hfunA] at hz

/-- Helper over an algebraically closed field `K`: if `T_h = T₀ + X * G_h` has `RankAtMost r`
over `RatFunc K` with `G_h` regular at `0`, every rank-`≤ r` vanishing polynomial vanishes on
`T₀`. Keeping `K` as a type variable and using `eval₂ RatFunc.C` avoids unfolding
`AlgebraicClosure` or `RatFunc` `Algebra` instances during unification. -/
private theorem tensorEval_eq_zero_of_ratFunc_regularAtZero_algClosed {K X Y Z : Type*}
    [Field K] [IsAlgClosed K] {T₀ : Tensor K X Y Z} {G_h : Tensor (RatFunc K) X Y Z} {r : ℕ}
    (hrank : Tensor.RankAtMost
      (fun x y z => RatFunc.C (T₀ x y z) + RatFunc.X * G_h x y z) r)
    (hreg : ∀ x y z, IsRegularAt 0 (G_h x y z))
    {p : MvPolynomial (X × Y × Z) K}
    (hp : ∀ S : Tensor K X Y Z, S.RankAtMost r → tensorEval S p = 0) :
    tensorEval T₀ p = 0 := by
  have hzero_rat : MvPolynomial.eval₂ RatFunc.C
      (fun u : X × Y × Z => RatFunc.C (T₀ u.1 u.2.1 u.2.2) + RatFunc.X * G_h u.1 u.2.1 u.2.2)
      p = 0 :=
    eval₂_eq_zero_of_rankAtMost_algClosed RatFunc.C hp
      (S := fun x y z => RatFunc.C (T₀ x y z) + RatFunc.X * G_h x y z) hrank
  let entrySub (u : X × Y × Z) : regularAtSubring (0 : K) :=
    ⟨RatFunc.C (T₀ u.1 u.2.1 u.2.2) + RatFunc.X * G_h u.1 u.2.1 u.2.2,
      isRegularAt_add (isRegularAt_C 0 _) (isRegularAt_mul (isRegularAt_X 0) (hreg u.1 u.2.1 u.2.2))⟩
  let C_sub : K →+* regularAtSubring (0 : K) :=
    { toFun := fun c => ⟨RatFunc.C c, isRegularAt_C 0 c⟩
      map_one' := Subtype.ext (map_one RatFunc.C)
      map_mul' := fun a b => Subtype.ext (map_mul RatFunc.C a b)
      map_zero' := Subtype.ext (map_zero RatFunc.C)
      map_add' := fun a b => Subtype.ext (map_add RatFunc.C a b) }
  let val_sub : regularAtSubring (0 : K) := MvPolynomial.eval₂ C_sub entrySub p
  have hsub_coe : (regularAtSubring (0 : K)).subtype val_sub = 0 := by
    have hhom : ((regularAtSubring (0 : K)).subtype).comp C_sub = RatFunc.C := by
      ext c; rfl
    have hev := ringHom_eval₂_apply (regularAtSubring (0 : K)).subtype C_sub entrySub p
    change (regularAtSubring (0 : K)).subtype (MvPolynomial.eval₂ C_sub entrySub p) = 0
    rw [hev, hhom]
    exact hzero_rat
  have hsub_zero : val_sub = 0 := Subtype.ext hsub_coe
  have hev0 := ringHom_eval₂_apply (evalAtHom (0 : K)) C_sub entrySub p
  have hC0 : (evalAtHom (0 : K)).comp C_sub = RingHom.id K := by
    ext c; exact evalAtHom_C 0 c
  have hentry0 (u : X × Y × Z) :
      evalAtHom (0 : K) (entrySub u) = T₀ u.1 u.2.1 u.2.2 := by
    have hsplit : entrySub u =
        ⟨RatFunc.C (T₀ u.1 u.2.1 u.2.2), isRegularAt_C 0 _⟩ +
        ⟨RatFunc.X, isRegularAt_X 0⟩ *
        ⟨G_h u.1 u.2.1 u.2.2, hreg u.1 u.2.1 u.2.2⟩ :=
      Subtype.ext (by simp only [entrySub, AddMemClass.coe_add, MulMemClass.coe_mul])
    rw [hsplit, map_add, map_mul, evalAtHom_C, evalAtHom_X, zero_mul, add_zero]
  change MvPolynomial.eval₂ C_sub entrySub p = 0 at hsub_zero
  rw [hsub_zero, map_zero, hC0] at hev0
  have hfun0 : (fun i : X × Y × Z => evalAtHom (0 : K) (entrySub i)) =
      (fun u : X × Y × Z => T₀ u.1 u.2.1 u.2.2) := by
    funext u; exact hentry0 u
  rw [hfun0] at hev0
  exact hev0.symm

/-- **Zariski `h → 0` border-rank specialization (`MIDPOINT.md` Step 2):** if a family
`T_h(x, y, z) = T₀(x, y, z) + X * G_h(x, y, z)` over `RatFunc F` has `RankAtMost r` over
`RatFunc F` and every `G_h(x, y, z)` is regular at `h = 0`, then `T₀` has
`GeometricBorderRankAtMost T₀ r`. -/
theorem geometricBorderRankAtMost_of_ratFunc_regularAtZero {F X Y Z : Type*} [Field F]
    {T₀ : Tensor F X Y Z} {G_h : Tensor (RatFunc F) X Y Z} {r : ℕ}
    (hrank : Tensor.RankAtMost
      (fun x y z => RatFunc.C (T₀ x y z) + RatFunc.X * G_h x y z) r)
    (hreg : ∀ x y z, IsRegularAt 0 (G_h x y z)) :
    GeometricBorderRankAtMost T₀ r := by
  intro p hp
  have hrankK : Tensor.RankAtMost
      (fun x y z =>
        RatFunc.C (toAlgebraicClosure T₀ x y z) +
          RatFunc.X * ratFuncMap (algebraMap F (AlgebraicClosure F)) (G_h x y z)) r := by
    have hmap := hrank.map (ratFuncMap (algebraMap F (AlgebraicClosure F)))
    have heq : (fun x y z =>
          ratFuncMap (algebraMap F (AlgebraicClosure F))
            (RatFunc.C (T₀ x y z) + RatFunc.X * G_h x y z)) =
        (fun x y z =>
          RatFunc.C (toAlgebraicClosure T₀ x y z) +
            RatFunc.X * ratFuncMap (algebraMap F (AlgebraicClosure F)) (G_h x y z)) := by
      funext x y z
      rw [map_add, map_mul, ratFuncMap_C, ratFuncMap_X]
      rfl
    rwa [heq] at hmap
  have hregK (x : X) (y : Y) (z : Z) :
      IsRegularAt 0 (ratFuncMap (algebraMap F (AlgebraicClosure F)) (G_h x y z)) := by
    have h0 := isRegularAt_ratFuncMap (algebraMap F (AlgebraicClosure F)) (hreg x y z)
    rwa [map_zero] at h0
  exact tensorEval_eq_zero_of_ratFunc_regularAtZero_algClosed hrankK hregK hp

private theorem restrict_sum_rankOne {R X Y Z U V W : Type*} [CommRing R]
    [Fintype X] [Fintype Y] [Fintype Z] {r : ℕ}
    (A : U → X → R) (B : V → Y → R) (C : W → Z → R)
    (a : Fin r → X → R) (b : Fin r → Y → R) (c : Fin r → Z → R) (u : U) (v : V) (w : W) :
    Tensor.restrict A B C (fun x y z => ∑ t : Fin r, Tensor.rankOne (a t) (b t) (c t) x y z) u v w =
      ∑ t : Fin r, Tensor.rankOne (fun u' => ∑ x, A u' x * a t x)
        (fun v' => ∑ y, B v' y * b t y) (fun w' => ∑ z, C w' z * c t z) u v w := by
  dsimp only [Tensor.restrict, Tensor.rankOne]
  conv_lhs => simp only [Finset.mul_sum]
  calc (∑ x : X, ∑ y : Y, ∑ z : Z, ∑ t : Fin r,
          A u x * B v y * C w z * (a t x * b t y * c t z))
      = ∑ x : X, ∑ y : Y, ∑ t : Fin r, ∑ z : Z,
          A u x * B v y * C w z * (a t x * b t y * c t z) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ x : X, ∑ t : Fin r, ∑ y : Y, ∑ z : Z,
          A u x * B v y * C w z * (a t x * b t y * c t z) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ t : Fin r, ∑ x : X, ∑ y : Y, ∑ z : Z,
          A u x * B v y * C w z * (a t x * b t y * c t z) := Finset.sum_comm
    _ = ∑ t : Fin r, ∑ x : X, ∑ y : Y, ∑ z : Z,
          (A u x * a t x) * (B v y * b t y) * (C w z * c t z) :=
        Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ =>
          Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
    _ = ∑ t : Fin r, (∑ x : X, A u x * a t x) *
          (∑ y : Y, B v y * b t y) * (∑ z : Z, C w z * c t z) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        symm
        rw [mul_assoc, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← mul_assoc, Finset.mul_sum]

private theorem geometricBorderRankAtMost_restrict_algClosed {K X Y Z U V W : Type*}
    [Field K] [Fintype X] [Fintype Y] [Fintype Z]
    {T : Tensor K X Y Z} {r : ℕ}
    (hT : ∀ q : MvPolynomial (X × Y × Z) K,
      (∀ S : Tensor K X Y Z, S.RankAtMost r → tensorEval S q = 0) → tensorEval T q = 0)
    (A' : U → X → K) (B' : V → Y → K) (C' : W → Z → K)
    {p : MvPolynomial (U × V × W) K}
    (hp : ∀ S : Tensor K U V W, S.RankAtMost r → tensorEval S p = 0) :
    tensorEval (Tensor.restrict A' B' C' T) p = 0 := by
  let linMap (uvw : U × V × W) : MvPolynomial (X × Y × Z) K :=
    ∑ x : X, ∑ y : Y, ∑ z : Z,
      MvPolynomial.C (A' uvw.1 x * B' uvw.2.1 y * C' uvw.2.2 z) *
        MvPolynomial.X (x, y, z)
  let q : MvPolynomial (X × Y × Z) K := MvPolynomial.aeval linMap p
  have heval_q (S : Tensor K X Y Z) :
      tensorEval S q = tensorEval (Tensor.restrict A' B' C' S) p := by
    change MvPolynomial.eval (fun p => S p.1 p.2.1 p.2.2) (MvPolynomial.aeval linMap p) =
      MvPolynomial.eval (fun p => Tensor.restrict A' B' C' S p.1 p.2.1 p.2.2) p
    rw [← MvPolynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval]
    change (MvPolynomial.aeval fun p => S p.1 p.2.1 p.2.2) (MvPolynomial.aeval linMap p) = _
    rw [algHom_aeval_apply]
    have hfun : (fun i : U × V × W => (MvPolynomial.aeval fun p => S p.1 p.2.1 p.2.2) (linMap i)) =
        (fun i : U × V × W => Tensor.restrict A' B' C' S i.1 i.2.1 i.2.2) := by
      funext ⟨u, v, w⟩
      simp [linMap, Tensor.restrict]
    rw [hfun]
    rfl
  have hq : ∀ S : Tensor K X Y Z, S.RankAtMost r → tensorEval S q = 0 := by
    intro S ⟨a, b, c, hS⟩
    rw [heval_q]
    apply hp
    refine ⟨fun t u => ∑ x, A' u x * a t x,
            fun t v => ∑ y, B' v y * b t y,
            fun t w => ∑ z, C' w z * c t z, ?_⟩
    funext u v w
    rw [hS]
    exact restrict_sum_rankOne A' B' C' a b c u v w
  have hTq := hT q hq
  rwa [heval_q] at hTq

/-- `GeometricBorderRankAtMost` is monotone under `Tensor.restrict` (`MIDPOINT.md` Step 3). -/
theorem GeometricBorderRankAtMost.restrict {F X Y Z U V W : Type*} [Field F]
    [Fintype X] [Fintype Y] [Fintype Z]
    {T : Tensor F X Y Z} {r : ℕ} (hT : GeometricBorderRankAtMost T r)
    (A : U → X → F) (B : V → Y → F) (C : W → Z → F) :
    GeometricBorderRankAtMost (Tensor.restrict A B C T) r := by
  intro p hp
  have hres := geometricBorderRankAtMost_restrict_algClosed hT
    (fun u x => algebraMap F (AlgebraicClosure F) (A u x))
    (fun v y => algebraMap F (AlgebraicClosure F) (B v y))
    (fun w z => algebraMap F (AlgebraicClosure F) (C w z)) hp
  have hto : Tensor.restrict
      (fun u x => algebraMap F (AlgebraicClosure F) (A u x))
      (fun v y => algebraMap F (AlgebraicClosure F) (B v y))
      (fun w z => algebraMap F (AlgebraicClosure F) (C w z))
      (toAlgebraicClosure T) =
      toAlgebraicClosure (Tensor.restrict A B C T) := by
    funext u v w
    dsimp [Tensor.restrict, toAlgebraicClosure]
    simp only [map_sum, map_mul]
  rwa [hto] at hres

/-- `geometricBorderRank` does not increase under `Tensor.restrict`. -/
theorem geometricBorderRank_restrict_le {F X Y Z U V W : Type*} [Field F]
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    (T : Tensor F X Y Z) (A : U → X → F) (B : V → Y → F) (C : W → Z → F) :
    geometricBorderRank (Tensor.restrict A B C T) ≤ geometricBorderRank T :=
  geometricBorderRank_le_of_atMost
    (GeometricBorderRankAtMost.restrict (geometricBorderRankAtMost_geometricBorderRank T) A B C)

/-- Nonzero-constant extension of `ZeitlinIntegrators.h_degeneration_separated_le`:
if `F(x) = (c * h) • Q(x) + h^2 • R(x)` with `c ≠ 0` and `h ≠ 0`, any `ProductForm K F ι`
yields a `Separated K` decomposition of `(x, y) ↦ B_Q(x, y) + (h / c) • B_R(x, y)` of size
`2 * card ι` (`ι ⊕ ι`). -/
theorem h_degeneration_scaled_separated {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {F Q R : V → W} {ι : Type*} [Fintype ι]
    (c h : K) (hc : c ≠ 0) (hh : h ≠ 0)
    (hstep : ∀ x, F x = (c * h) • Q x + (h ^ 2) • R x)
    (hpf : Whole.ProductForm K F ι) :
    Whole.Separated K (fun x y => (c * h)⁻¹ • (F (x + y) - F x - F y)) (ι ⊕ ι) ∧
      ∀ x y, (c * h)⁻¹ • (F (x + y) - F x - F y) =
        (Q (x + y) - Q x - Q y) + (h / c) • (R (x + y) - R x - R y) := by
  obtain ⟨p, q, w, hform⟩ := hpf
  have hpf' : Whole.ProductForm K (fun x => c⁻¹ • F x) ι := by
    refine ⟨p, q, fun i => c⁻¹ • w i, fun x => ?_⟩
    dsimp only
    rw [hform x, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  have hstep' (x : V) : c⁻¹ • F x = h • Q x + (h ^ 2) • (c⁻¹ • R x) := by
    rw [hstep x, smul_add, smul_smul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul,
      smul_comm c⁻¹ (h ^ 2)]
  obtain ⟨hsep, hpol⟩ :=
    ZeitlinIntegrators.h_degeneration_separated_le h hh hstep' hpf'
  have hfun : (fun x y => h⁻¹ • (c⁻¹ • F (x + y) - c⁻¹ • F x - c⁻¹ • F y)) =
      (fun x y => (c * h)⁻¹ • (F (x + y) - F x - F y)) := by
    funext x y
    rw [← smul_sub, ← smul_sub, smul_smul, _root_.mul_inv_rev]
  rw [hfun] at hsep
  refine ⟨hsep, fun x y => ?_⟩
  have hxy := hpol x y
  have hfun_xy : h⁻¹ • (c⁻¹ • F (x + y) - c⁻¹ • F x - c⁻¹ • F y) =
      (c * h)⁻¹ • (F (x + y) - F x - F y) :=
    congrFun (congrFun hfun x) y
  rw [← hfun_xy, hxy, ← smul_sub, ← smul_sub, smul_smul, div_eq_mul_inv]

/-- **Proposition `prop:integrator` of `MIDPOINT.md` (Zariski border-rank bound):**
Let `Φ₂` be computed over `RatFunc F` (`F(h)`) by a `ProductForm` of length `L = card ι`, and
satisfy `Φ₂(W) = (c * X) • Q_N(W) + X^2 • G_h(W)` with `c ≠ 0` and polar entries of `G_h`
regular at `h = 0`. Then `geometricBorderRank (streamPolarTensor inv) ≤ 2 * L`, and under any
matrix-multiplication polar restriction at side `m`,
`geometricBorderRank (matrixMulTensor m m m) ≤ 2 * L`. -/
theorem integrator_borderRank_le {F : Type*} [Field F] {N : ℕ}
    (c : F) (hc : c ≠ 0) (Δ inv : Square N F →ₗ[F] Square N F)
    {Φ₂ G_h : Square N (RatFunc F) → Square N (RatFunc F)}
    {ι : Type*} [Fintype ι]
    (hstep : ∀ W : Square N (RatFunc F), Φ₂ W =
      (RatFunc.C c * (RatFunc.X : RatFunc F)) •
        Whole.zeitlinField (RatFunc F) (extendLin (RatFunc F) Δ) (extendLin (RatFunc F) inv) W +
      ((RatFunc.X : RatFunc F) ^ 2) • G_h W)
    (hreg : ∀ x y z : Fin N × Fin N,
      IsRegularAt 0 ((G_h (Matrix.single x.1 x.2 1 + Matrix.single y.1 y.2 1) -
        G_h (Matrix.single x.1 x.2 1) - G_h (Matrix.single y.1 y.2 1)) z.1 z.2))
    (hpf : Whole.ProductForm (RatFunc F) Φ₂ ι) :
    geometricBorderRank (ZeitlinExcess.streamPolarTensor inv) ≤ 2 * Fintype.card ι ∧
      ∀ (m : ℕ) (E G : Square m F →ₗ[F] Square N F) (D : Square N F →ₗ[F] Square m F),
        (∀ A B, D (Whole.zeitlinField F Δ inv (E A + G B) -
          Whole.zeitlinField F Δ inv (E A) - Whole.zeitlinField F Δ inv (G B)) = A * B) →
        geometricBorderRank (ZeitlinExcess.matrixMulTensor (F := F) m m m) ≤
          2 * Fintype.card ι := by
  have hc_rat : (RatFunc.C c : RatFunc F) ≠ 0 :=
    fun h0 => hc (RatFunc.C_injective (h0.trans (map_zero _).symm))
  obtain ⟨⟨u, v, w, hsep⟩, hpol⟩ :=
    h_degeneration_scaled_separated (RatFunc.C c) RatFunc.X hc_rat RatFunc.X_ne_zero hstep hpf
  let E_unit (p : Fin N × Fin N) : Square N (RatFunc F) := Matrix.single p.1 p.2 1
  let G_ten : Tensor (RatFunc F) (Fin N × Fin N) (Fin N × Fin N) (Fin N × Fin N) :=
    fun x y z => (RatFunc.C c)⁻¹ *
      (G_h (E_unit x + E_unit y) - G_h (E_unit x) - G_h (E_unit y)) z.1 z.2
  have hG_reg (x y z : Fin N × Fin N) : IsRegularAt 0 (G_ten x y z) := by
    have hcinv : RatFunc.C c⁻¹ = (RatFunc.C c : RatFunc F)⁻¹ := map_inv₀ RatFunc.C c
    dsimp [G_ten]
    rw [← hcinv]
    exact isRegularAt_mul (isRegularAt_C 0 c⁻¹) (hreg x y z)
  have hsingle_lift (p : Fin N × Fin N) :
      E_unit p = liftMat (RatFunc F) (Matrix.single p.1 p.2 (1 : F)) := by
    ext i j
    by_cases h : i = p.1 ∧ j = p.2
    · rcases h with ⟨rfl, rfl⟩; simp [E_unit, Matrix.single, liftMat]
    · have h1 : E_unit p i j = 0 := by
        simp only [E_unit, Matrix.single, of_apply]
        split_ifs with hab
        · exact absurd ⟨hab.1.symm, hab.2.symm⟩ h
        · rfl
      have h2 : Matrix.single p.1 p.2 (1 : F) i j = 0 := by
        simp only [Matrix.single, of_apply]
        split_ifs with hab
        · exact absurd ⟨hab.1.symm, hab.2.symm⟩ h
        · rfl
      rw [h1, liftMat_apply, h2, map_zero]
  have hT_eq : (fun x y z : Fin N × Fin N =>
        RatFunc.C (ZeitlinExcess.streamPolarTensor inv x y z) + RatFunc.X * G_ten x y z) =
      (fun x y z : Fin N × Fin N =>
        ∑ s : ι ⊕ ι, Tensor.rankOne
          (fun x' => u s (E_unit x'))
          (fun y' => v s (E_unit y'))
          (fun z' => w s z'.1 z'.2) x y z) := by
    funext x y z
    have heq1 := congrFun (congrFun (hsep (E_unit x) (E_unit y)) z.1) z.2
    have heq2 := congrFun (congrFun (hpol (E_unit x) (E_unit y)) z.1) z.2
    dsimp only at heq1 heq2
    have heq12 := heq1.symm.trans heq2
    have hrhs_sum : (∑ s : ι ⊕ ι, Tensor.rankOne
          (fun x' => u s (E_unit x'))
          (fun y' => v s (E_unit y'))
          (fun z' => w s z'.1 z'.2) x y z) =
        (∑ i, (u i (E_unit x) * v i (E_unit y)) • w i) z.1 z.2 := by
      simp only [Tensor.rankOne, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hrhs_sum, heq12]
    have hQ : (Whole.zeitlinField (RatFunc F) (extendLin (RatFunc F) Δ) (extendLin (RatFunc F) inv)
          (E_unit x + E_unit y) -
        Whole.zeitlinField (RatFunc F) (extendLin (RatFunc F) Δ) (extendLin (RatFunc F) inv)
          (E_unit x) -
        Whole.zeitlinField (RatFunc F) (extendLin (RatFunc F) Δ) (extendLin (RatFunc F) inv)
          (E_unit y)) z.1 z.2 =
        RatFunc.C (ZeitlinExcess.streamPolarTensor inv x y z) := by
      rw [hsingle_lift x, hsingle_lift y, ← liftMat_add,
        zeitlinField_liftMat, zeitlinField_liftMat, zeitlinField_liftMat,
        ← liftMat_sub, ← liftMat_sub, ZeitlinExcess.zeitlinField_polar_eq_streamPolarBilinear]
      rfl
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hQ]
    dsimp [G_ten]
    ring
  have hrank : Tensor.RankAtMost
      (fun x y z => RatFunc.C (ZeitlinExcess.streamPolarTensor inv x y z) +
        RatFunc.X * G_ten x y z)
      (2 * Fintype.card ι) := by
    rw [hT_eq, two_mul, ← Fintype.card_sum]
    exact Tensor.rankAtMost_sum_rankOne _ _ _
  have hbr : GeometricBorderRankAtMost (ZeitlinExcess.streamPolarTensor inv)
      (2 * Fintype.card ι) :=
    geometricBorderRankAtMost_of_ratFunc_regularAtZero hrank hG_reg
  have hle : geometricBorderRank (ZeitlinExcess.streamPolarTensor inv) ≤ 2 * Fintype.card ι :=
    geometricBorderRank_le_of_atMost hbr
  refine ⟨hle, fun m E G D hpol_res => ?_⟩
  have hres := ZeitlinExcess.matrixMulTensor_eq_restrict_of_bilinear
    (ZeitlinExcess.streamPolarBilinear inv) E G D (fun A B => by
      rw [← ZeitlinExcess.zeitlinField_polar_eq_streamPolarBilinear Δ inv]
      exact hpol_res A B)
  rw [← hres]
  exact (geometricBorderRank_restrict_le _ _ _ _).trans hle

/-- Over every field `F`, `RatFunc F` is infinite (witnessed by powers of `RatFunc.X`). -/
theorem ratFunc_infinite (F : Type*) [Field F] : Infinite (RatFunc F) := by
  refine Infinite.of_injective (fun n : ℕ => (RatFunc.X : RatFunc F) ^ n) fun m n hmn => ?_
  simp only [← RatFunc.algebraMap_X, ← map_pow] at hmn
  have hpoly := RatFunc.algebraMap_injective F hmn
  have hm := congrArg Polynomial.natDegree hpoly
  simpa [Polynomial.natDegree_X_pow] using hm

/-- **Non-pole specialization over `RatFunc F`:** over any infinite field `F`, a
`Whole.ProductForm (RatFunc F)` of length `L` for the scalar-extended Zeitlin field
specializes at a common non-pole `h₀ ∈ F` to an exact `Whole.ProductForm F` of length `L`
over the ground field `F`. -/
theorem productForm_ratFunc_descent {F : Type*} [Field F] [Infinite F] {N L : ℕ}
    (Δ inv : Square N F →ₗ[F] Square N F)
    (hpf : Whole.ProductForm (RatFunc F)
      (Whole.zeitlinField (RatFunc F) (extendLin (RatFunc F) Δ) (extendLin (RatFunc F) inv))
      (Fin L)) :
    Whole.ProductForm F (Whole.zeitlinField F Δ inv) (Fin L) := by
  classical
  obtain ⟨p, q, w, hform⟩ := hpf
  let E_unit (u : Fin N × Fin N) : Square N (RatFunc F) := Matrix.single u.1 u.2 1
  let factorPoly (i : Fin L) (u : Fin N × Fin N) : F[X] :=
    (p i (E_unit u)).denom * (q i (E_unit u)).denom * (w i u.1 u.2).denom
  let rowPoly (i : Fin L) : F[X] := ∏ u : Fin N × Fin N, factorPoly i u
  let D_poly : F[X] := ∏ i : Fin L, rowPoly i
  have hD_monic : D_poly.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ =>
      Polynomial.monic_prod_of_monic _ _ fun u _ =>
        ((RatFunc.monic_denom _).mul (RatFunc.monic_denom _)).mul (RatFunc.monic_denom _)
  have hD_ne : D_poly ≠ 0 := hD_monic.ne_zero
  have hex_h₀ : ∃ h₀ : F, D_poly.eval h₀ ≠ 0 := by
    by_contra! hall
    exact hD_ne (Polynomial.eq_zero_of_infinite_isRoot D_poly
      (Set.infinite_univ.mono fun x _ => hall x))
  obtain ⟨h₀, hh₀⟩ := hex_h₀
  have factor_ne (i : Fin L) (u : Fin N × Fin N) :
      IsRegularAt h₀ (p i (E_unit u)) ∧
      IsRegularAt h₀ (q i (E_unit u)) ∧
      IsRegularAt h₀ (w i u.1 u.2) := by
    have hdvd_u : factorPoly i u ∣ rowPoly i :=
      Finset.dvd_prod_of_mem (factorPoly i) (Finset.mem_univ u)
    have hdvd_i : rowPoly i ∣ D_poly :=
      Finset.dvd_prod_of_mem rowPoly (Finset.mem_univ i)
    rcases dvd_trans hdvd_u hdvd_i with ⟨r, hr⟩
    have hev := congrArg (Polynomial.eval h₀) hr
    dsimp only [factorPoly] at hev
    simp only [Polynomial.eval_mul] at hev
    refine ⟨fun (h0 : _ = 0) => hh₀ (by rw [hev, h0, zero_mul, zero_mul, zero_mul]),
            fun (h0 : _ = 0) => hh₀ (by rw [hev, h0, mul_zero, zero_mul, zero_mul]),
            fun (h0 : _ = 0) => hh₀ (by rw [hev, h0, mul_zero, zero_mul])⟩
  let p₀ (i : Fin L) : Square N F →ₗ[F] F :=
    { toFun := fun W => ∑ u : Fin N × Fin N,
        W u.1 u.2 * evalAtHom h₀ ⟨p i (E_unit u), (factor_ne i u).1⟩
      map_add' := fun W₁ W₂ => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c W => by
        simp [Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum] }
  let q₀ (i : Fin L) : Square N F →ₗ[F] F :=
    { toFun := fun W => ∑ u : Fin N × Fin N,
        W u.1 u.2 * evalAtHom h₀ ⟨q i (E_unit u), (factor_ne i u).2.1⟩
      map_add' := fun W₁ W₂ => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c W => by
        simp [Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum] }
  let w₀ (i : Fin L) : Square N F :=
    Matrix.of fun a b => evalAtHom h₀ ⟨w i a b, (factor_ne i (a, b)).2.2⟩
  refine ⟨p₀, q₀, w₀, fun W => ?_⟩
  have hlift_expand : liftMat (RatFunc F) W =
      ∑ u : Fin N × Fin N, RatFunc.C (W u.1 u.2) • E_unit u := by
    have hsingle_lift (u : Fin N × Fin N) :
        E_unit u = liftMat (RatFunc F) (Matrix.single u.1 u.2 (1 : F)) := by
      ext a b
      by_cases h : a = u.1 ∧ b = u.2
      · rcases h with ⟨rfl, rfl⟩; simp [E_unit, Matrix.single, liftMat]
      · have h1 : E_unit u a b = 0 := by
          simp only [E_unit, Matrix.single, of_apply]
          split_ifs with hab
          · exact absurd ⟨hab.1.symm, hab.2.symm⟩ h
          · rfl
        have h2 : Matrix.single u.1 u.2 (1 : F) a b = 0 := by
          simp only [Matrix.single, of_apply]
          split_ifs with hab
          · exact absurd ⟨hab.1.symm, hab.2.symm⟩ h
          · rfl
        rw [h1, liftMat_apply, h2, map_zero]
    conv_lhs => rw [matrix_eq_sum_single W]
    ext a b
    simp only [liftMat_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      map_sum, map_mul, hsingle_lift, RatFunc.algebraMap_eq_C]
  ext a b
  have heq := congrFun (congrFun (hform (liftMat (RatFunc F) W)) a) b
  rw [zeitlinField_liftMat] at heq
  simp only [liftMat_apply, RatFunc.algebraMap_eq_C, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul] at heq
  let p_sub (i : Fin L) : regularAtSubring h₀ :=
    ∑ u : Fin N × Fin N,
      ⟨RatFunc.C (W u.1 u.2), isRegularAt_C h₀ _⟩ * ⟨p i (E_unit u), (factor_ne i u).1⟩
  let q_sub (i : Fin L) : regularAtSubring h₀ :=
    ∑ u : Fin N × Fin N,
      ⟨RatFunc.C (W u.1 u.2), isRegularAt_C h₀ _⟩ * ⟨q i (E_unit u), (factor_ne i u).2.1⟩
  let rhs_sub : regularAtSubring h₀ :=
    ∑ i : Fin L, p_sub i * q_sub i * ⟨w i a b, (factor_ne i (a, b)).2.2⟩
  have hp_coe (i : Fin L) : (p_sub i : RatFunc F) = p i (liftMat (RatFunc F) W) := by
    rw [hlift_expand, map_sum]
    simp [p_sub]
  have hq_coe (i : Fin L) : (q_sub i : RatFunc F) = q i (liftMat (RatFunc F) W) := by
    rw [hlift_expand, map_sum]
    simp [q_sub]
  have hrhs_eq : ⟨RatFunc.C (Whole.zeitlinField F Δ inv W a b), isRegularAt_C h₀ _⟩ = rhs_sub := by
    apply Subtype.ext
    change RatFunc.C (Whole.zeitlinField F Δ inv W a b) = (rhs_sub : RatFunc F)
    rw [heq]
    simp [rhs_sub, hp_coe, hq_coe]
  have hev := congrArg (evalAtHom h₀) hrhs_eq
  rw [evalAtHom_C] at hev
  rw [hev]
  simp [rhs_sub, p_sub, q_sub, p₀, q₀, w₀, evalAtHom_C, Matrix.sum_apply, smul_eq_mul]

/-- Scalar-extension of a `PolySLP` along any ring homomorphism `φ : R →+* S` on `Square N`. -/
def PolySLP.mapScalar {R S : Type*} [CommRing R] [CommRing S] {N : ℕ} (φ : R →+* S) :
    {s : ℕ} → PolySLP R (Square N R) s → PolySLP S (Square N S) s
  | 0, .nil => .nil
  | _ + 1, .mul prev c₁ ℓ₁ a₁ c₂ ℓ₂ a₂ =>
      let liftLin (ℓ : Square N R →ₗ[R] R) : Square N S →ₗ[S] S :=
        { toFun := fun M => ∑ u : Fin N × Fin N, M u.1 u.2 * φ (ℓ (Matrix.single u.1 u.2 1))
          map_add' := fun M₁ M₂ => by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun c M => by
            simp [Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum] }
      .mul (prev.mapScalar φ)
        (φ c₁) (liftLin ℓ₁) (fun j => φ (a₁ j))
        (φ c₂) (liftLin ℓ₂) (fun j => φ (a₂ j))

theorem PolySLP.eval_mapScalar {R S : Type*} [CommRing R] [CommRing S] {N s : ℕ}
    (φ : R →+* S) (P : PolySLP R (Square N R) s) (M : Square N R) (i : Fin s) :
    (P.mapScalar φ).eval (M.map φ) i = φ (P.eval M i) := by
  have hlin (ℓ : Square N R →ₗ[R] R) :
      (∑ u : Fin N × Fin N, (M.map φ) u.1 u.2 * φ (ℓ (Matrix.single u.1 u.2 1))) = φ (ℓ M) := by
    conv_rhs => rw [matrix_eq_sum_single M]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [LinearMap.map_smul, smul_eq_mul, map_mul, Matrix.map_apply]
  induction P with
  | nil => exact i.elim0
  | @mul s prev c₁ ℓ₁ a₁ c₂ ℓ₂ a₂ ih =>
    induction i using Fin.lastCases with
    | cast i₀ =>
      simpa only [PolySLP.mapScalar, PolySLP.eval, Fin.snoc_castSucc] using ih i₀
    | last =>
      simp only [PolySLP.mapScalar, PolySLP.eval, Fin.snoc_last, LinearMap.coe_mk, AddHom.coe_mk,
        hlin, ih, map_mul, map_add, map_sum]

/-- **Direct `Polynomial K` `h^1`-jet extraction (`h → 0` derivative):** over any field `K`
(even finite), a `ProductForm K[X]` of length `L` computing `(C c * X) • Q + X^2 • R` (`c ≠ 0`)
yields an exact `ProductForm K Q ((ι ⊕ ι) ⊕ ι)` of length `3 * L`, and of length `2 * L`
(`ι ⊕ ι`) when the output matrices are `h`-constant. -/
theorem productForm_poly_h_jet {K : Type*} [Field K] {N : ℕ}
    (c : K) (hc : c ≠ 0) {Q : Square N K → Square N K}
    {F_poly : Square N K[X] → Square N K[X]}
    {R_poly : Square N K → Square N K[X]}
    {ι : Type*} [Fintype ι]
    (hstep : ∀ W : Square N K,
      F_poly (liftMat K[X] W) =
        (Polynomial.C c * (Polynomial.X : K[X])) • liftMat K[X] (Q W) +
          ((Polynomial.X : K[X]) ^ 2) • R_poly W)
    (hpf : Whole.ProductForm K[X] F_poly ι) :
    Whole.ProductForm K Q ((ι ⊕ ι) ⊕ ι) ∧
      Whole.quadraticCount K Q ≤ 3 * Fintype.card ι := by
  obtain ⟨p, q, w, hform⟩ := hpf
  let coeffLin (n : ℕ) (ℓ : Square N K[X] →ₗ[K[X]] K[X]) : Square N K →ₗ[K] K :=
    { toFun := fun W => (ℓ (liftMat K[X] W)).coeff n
      map_add' := fun W₁ W₂ => by rw [liftMat_add, map_add, Polynomial.coeff_add]
      map_smul' := fun r W => by
        rw [liftMat_smul, map_smul, smul_eq_mul, Polynomial.algebraMap_eq,
          Polynomial.coeff_C_mul, RingHom.id_apply, smul_eq_mul] }
  let coeffMat (n : ℕ) (M : Square N K[X]) : Square N K :=
    Matrix.of fun a b => (M a b).coeff n
  have hprod : Whole.ProductForm K Q ((ι ⊕ ι) ⊕ ι) := by
    refine ⟨Sum.elim (Sum.elim (fun i => coeffLin 0 (p i)) (fun i => coeffLin 1 (p i)))
              (fun i => coeffLin 0 (p i)),
            Sum.elim (Sum.elim (fun i => coeffLin 1 (q i)) (fun i => coeffLin 0 (q i)))
              (fun i => coeffLin 0 (q i)),
            Sum.elim (Sum.elim (fun i => c⁻¹ • coeffMat 0 (w i)) (fun i => c⁻¹ • coeffMat 0 (w i)))
              (fun i => c⁻¹ • coeffMat 1 (w i)),
            fun W => ?_⟩
    ext a b
    have heq := congrArg (fun f : K[X] => c⁻¹ * f.coeff 1)
      (congrFun (congrFun ((hstep W).symm.trans (hform (liftMat K[X] W))) a) b)
    change c⁻¹ * (((Polynomial.C c * (Polynomial.X : K[X])) • liftMat K[X] (Q W) +
          ((Polynomial.X : K[X]) ^ 2) • R_poly W) a b).coeff 1 =
        c⁻¹ * ((∑ i, (p i (liftMat K[X] W) * q i (liftMat K[X] W)) • w i) a b).coeff 1 at heq
    simp only [Matrix.add_apply, Matrix.smul_apply, liftMat_apply, smul_eq_mul,
      Polynomial.algebraMap_eq, Polynomial.coeff_add, coeff_one_C_X_mul_C,
      coeff_one_X_sq_mul, add_zero, Matrix.sum_apply, Polynomial.finsetSum_coeff] at heq
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul] at heq
    rw [heq, Finset.mul_sum]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, coeffLin, coeffMat, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.of_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_one_mul' (p i (liftMat K[X] W) * q i (liftMat K[X] W)) (w i a b),
      coeff_one_mul' (p i (liftMat K[X] W)) (q i (liftMat K[X] W)),
      coeff_zero_mul' (p i (liftMat K[X] W)) (q i (liftMat K[X] W))]
    ring
  refine ⟨hprod, ?_⟩
  obtain ⟨p', q', w', hf'⟩ := hprod
  let e := Fintype.equivFin ((ι ⊕ ι) ⊕ ι)
  have hreidx : Whole.ProductForm K Q (Fin (Fintype.card ((ι ⊕ ι) ⊕ ι))) :=
    ⟨fun j => p' (e.symm j), fun j => q' (e.symm j), fun j => w' (e.symm j), fun W => by
      rw [hf' W]
      exact (Equiv.sum_comp e.symm (fun i => (p' i W * q' i W) • w' i)).symm⟩
  have hle : Whole.quadraticCount K Q ≤ Fintype.card (Fin (Fintype.card ((ι ⊕ ι) ⊕ ι))) :=
    Nat.sInf_le ⟨_, inferInstance, rfl, hreidx⟩
  simp only [Fintype.card_fin, Fintype.card_sum] at hle
  omega

/-- Constant-weight companion to `productForm_poly_h_jet`: when the output matrices of a
polynomial `ProductForm K[X]` are `h`-independent (`w i = liftMat K[X] (w₀ i)`), the `h^1`
coefficient uses at most `2 * L` multiplications (`L ≥ (1/2) * quadraticCount K Q`). -/
theorem productForm_poly_constWeight_h_jet {K : Type*} [Field K] {N : ℕ}
    (c : K) (hc : c ≠ 0) {Q : Square N K → Square N K}
    {F_poly : Square N K[X] → Square N K[X]}
    {R_poly : Square N K → Square N K[X]}
    {ι : Type*} [Fintype ι]
    (p q : ι → Square N K[X] →ₗ[K[X]] K[X]) (w₀ : ι → Square N K)
    (hform : ∀ M : Square N K[X], F_poly M = ∑ i, (p i M * q i M) • liftMat K[X] (w₀ i))
    (hstep : ∀ W : Square N K,
      F_poly (liftMat K[X] W) =
        (Polynomial.C c * (Polynomial.X : K[X])) • liftMat K[X] (Q W) +
          ((Polynomial.X : K[X]) ^ 2) • R_poly W) :
    Whole.ProductForm K Q (ι ⊕ ι) ∧
      Whole.quadraticCount K Q ≤ 2 * Fintype.card ι := by
  let coeffLin (n : ℕ) (ℓ : Square N K[X] →ₗ[K[X]] K[X]) : Square N K →ₗ[K] K :=
    { toFun := fun W => (ℓ (liftMat K[X] W)).coeff n
      map_add' := fun W₁ W₂ => by rw [liftMat_add, map_add, Polynomial.coeff_add]
      map_smul' := fun r W => by
        rw [liftMat_smul, map_smul, smul_eq_mul, Polynomial.algebraMap_eq,
          Polynomial.coeff_C_mul, RingHom.id_apply, smul_eq_mul] }
  have hprod : Whole.ProductForm K Q (ι ⊕ ι) := by
    refine ⟨Sum.elim (fun i => coeffLin 0 (p i)) (fun i => coeffLin 1 (p i)),
            Sum.elim (fun i => coeffLin 1 (q i)) (fun i => coeffLin 0 (q i)),
            Sum.elim (fun i => c⁻¹ • w₀ i) (fun i => c⁻¹ • w₀ i),
            fun W => ?_⟩
    ext a b
    have heq := congrArg (fun f : K[X] => c⁻¹ * f.coeff 1)
      (congrFun (congrFun ((hstep W).symm.trans (hform (liftMat K[X] W))) a) b)
    change c⁻¹ * (((Polynomial.C c * (Polynomial.X : K[X])) • liftMat K[X] (Q W) +
          ((Polynomial.X : K[X]) ^ 2) • R_poly W) a b).coeff 1 =
        c⁻¹ * ((∑ i, (p i (liftMat K[X] W) * q i (liftMat K[X] W)) •
          liftMat K[X] (w₀ i)) a b).coeff 1 at heq
    simp only [Matrix.add_apply, Matrix.smul_apply, liftMat_apply, smul_eq_mul,
      Polynomial.algebraMap_eq, Polynomial.coeff_add, coeff_one_C_X_mul_C,
      coeff_one_X_sq_mul, add_zero, Matrix.sum_apply, Polynomial.finsetSum_coeff] at heq
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul] at heq
    rw [heq, Finset.mul_sum]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, coeffLin, LinearMap.coe_mk, AddHom.coe_mk,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm _ (Polynomial.C (w₀ i a b)), Polynomial.coeff_C_mul,
      coeff_one_mul' (p i (liftMat K[X] W)) (q i (liftMat K[X] W))]
    ring
  refine ⟨hprod, ?_⟩
  obtain ⟨p', q', w', hf'⟩ := hprod
  let e := Fintype.equivFin (ι ⊕ ι)
  have hreidx : Whole.ProductForm K Q (Fin (Fintype.card (ι ⊕ ι))) :=
    ⟨fun j => p' (e.symm j), fun j => q' (e.symm j), fun j => w' (e.symm j), fun W => by
      rw [hf' W]
      exact (Equiv.sum_comp e.symm (fun i => (p' i W * q' i W) • w' i)).symm⟩
  have hle : Whole.quadraticCount K Q ≤ Fintype.card (Fin (Fintype.card (ι ⊕ ι))) :=
    Nat.sInf_le ⟨_, inferInstance, rfl, hreidx⟩
  simp only [Fintype.card_fin, Fintype.card_sum] at hle
  omega

end SpecializationAndBorderRank

/-! ## 5. Bini's Submultiplicative Bound, Fixed-`k` Midpoint Floor, and `ω` Corollaries -/

section BiniAndMidpointBounds

/-- Exact tensor rank of `matrixMulTensor n n n` equals `Whole.separatedRank K n`. -/
theorem tensorRank_matrixMulTensor_eq_separatedRank {K : Type*} [Field K] (n : ℕ) :
    tensorRank (ZeitlinExcess.matrixMulTensor (F := K) n n n) = Whole.separatedRank K n := by
  apply le_antisymm
  · apply le_csInf ⟨_, Whole.separatedRank_nonempty K n⟩
    rintro d ⟨ι, hι, rfl, ⟨u, v, w, hlaw⟩⟩
    let _ : Fintype ι := hι
    apply tensorRank_le_of_rankAtMost
    have heq : ZeitlinExcess.matrixMulTensor (F := K) n n n =
        fun x y z => ∑ i : ι, Tensor.rankOne
          (fun x' : Fin n × Fin n => u i (Matrix.single x'.1 x'.2 1))
          (fun y' : Fin n × Fin n => v i (Matrix.single y'.1 y'.2 1))
          (fun z' : Fin n × Fin n => w i z'.1 z'.2) x y z := by
      funext x y z
      have hmul := congrFun (congrFun
        (hlaw (Matrix.single x.1 x.2 (1 : K)) (Matrix.single y.1 y.2 (1 : K)))
        z.1) z.2
      simp only [Whole.matMul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hmul
      dsimp only [Tensor.rankOne]
      rw [← hmul]
      unfold ZeitlinExcess.matrixMulTensor
      rw [Matrix.mul_apply]
      by_cases hx2 : x.2 = y.1
      · rw [Finset.sum_eq_single x.2]
        · rw [Matrix.single_apply, Matrix.single_apply]
          simp only [and_true, hx2.symm, true_and, mul_ite, mul_one, mul_zero]
          by_cases h1 : x.1 = z.1 <;> by_cases h2 : y.2 = z.2 <;> simp [h1, h2]
        · intro k _ hk; rw [Matrix.single_apply]; simp [hk.symm]
        · simp
      · simp only [hx2, false_and, and_false, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hkx : x.2 = k
        · subst hkx; rw [Matrix.single_apply (i := y.1)]; simp [Ne.symm hx2]
        · rw [Matrix.single_apply]; simp [hkx]
    rw [heq]
    exact Tensor.rankAtMost_sum_rankOne _ _ _
  · obtain ⟨a, b, c, hT⟩ := rankAtMost_tensorRank (ZeitlinExcess.matrixMulTensor (F := K) n n n)
    let r := tensorRank (ZeitlinExcess.matrixMulTensor (F := K) n n n)
    apply Nat.sInf_le
    refine ⟨Fin r, inferInstance, Fintype.card_fin r,
      ⟨fun t => { toFun := fun A => ∑ x : Fin n × Fin n, a t x * A x.1 x.2
                  map_add' := fun _ _ => by simp [mul_add, Finset.sum_add_distrib]
                  map_smul' := fun c A => by
                    simp [Matrix.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum] },
       fun t => { toFun := fun B => ∑ y : Fin n × Fin n, b t y * B y.1 y.2
                  map_add' := fun _ _ => by simp [mul_add, Finset.sum_add_distrib]
                  map_smul' := fun c B => by
                    simp [Matrix.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum] },
       fun t => Matrix.of fun i j => c t (i, j),
       fun A B => ?_⟩⟩
    ext i j
    simp only [Whole.matMul, Matrix.mul_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    have hcoeff (x y : Fin n × Fin n) :
        ZeitlinExcess.matrixMulTensor (F := K) n n n x y (i, j) =
          ∑ t : Fin r, a t x * b t y * c t (i, j) := by
      have h := congrFun (congrFun (congrFun hT x) y) (i, j)
      simpa [Tensor.rankOne] using h
    calc (∑ k : Fin n, A i k * B k j)
        = ∑ x : Fin n × Fin n, ∑ y : Fin n × Fin n,
            A x.1 x.2 * B y.1 y.2 *
              ZeitlinExcess.matrixMulTensor (F := K) n n n x y (i, j) := by
          symm
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single i]
          · refine Finset.sum_congr rfl fun k _ => ?_
            rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
            · rw [Finset.sum_eq_single j]
              · simp [ZeitlinExcess.matrixMulTensor]
              · intro j' _ hj'; simp [ZeitlinExcess.matrixMulTensor, hj']
              · simp
            · intro k' _ hk'
              exact Finset.sum_eq_zero fun j' _ => by
                simp [ZeitlinExcess.matrixMulTensor, hk'.symm]
            · simp
          · intro i' _ hi'
            exact Finset.sum_eq_zero fun k _ =>
              Finset.sum_eq_zero fun y _ => by simp [ZeitlinExcess.matrixMulTensor, hi']
          · simp
      _ = ∑ t : Fin r, ((∑ x : Fin n × Fin n, a t x * A x.1 x.2) *
            (∑ y : Fin n × Fin n, b t y * B y.1 y.2)) * c t (i, j) := by
          conv_lhs => simp only [hcoeff, Finset.mul_sum]
          calc (∑ x : Fin n × Fin n, ∑ y : Fin n × Fin n, ∑ t : Fin r,
                  A x.1 x.2 * B y.1 y.2 * (a t x * b t y * c t (i, j)))
              = ∑ x : Fin n × Fin n, ∑ t : Fin r, ∑ y : Fin n × Fin n,
                  A x.1 x.2 * B y.1 y.2 * (a t x * b t y * c t (i, j)) :=
                Finset.sum_congr rfl fun x _ => Finset.sum_comm
            _ = ∑ t : Fin r, ∑ x : Fin n × Fin n, ∑ y : Fin n × Fin n,
                  A x.1 x.2 * B y.1 y.2 * (a t x * b t y * c t (i, j)) := Finset.sum_comm
            _ = ∑ t : Fin r, ∑ x : Fin n × Fin n, ∑ y : Fin n × Fin n,
                  (a t x * A x.1 x.2) * (b t y * B y.1 y.2) * c t (i, j) :=
                Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ =>
                  Finset.sum_congr rfl fun y _ => by ring
            _ = ∑ t : Fin r, ((∑ x : Fin n × Fin n, a t x * A x.1 x.2) *
                  (∑ y : Fin n × Fin n, b t y * B y.1 y.2)) * c t (i, j) := by
                refine Finset.sum_congr rfl fun t _ => ?_
                symm
                rw [Finset.sum_mul, Finset.sum_mul]
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]

private def finPowEquiv (m : ℕ) : ∀ k : ℕ, Fin (m ^ k) ≃ (Fin k → Fin m)
  | 0 =>
      { toFun := fun _ => fun x => x.elim0
        invFun := fun _ => ⟨0, by simp⟩
        left_inv := fun i => Fin.ext (by have hi := i.isLt; simp at hi ⊢; omega)
        right_inv := fun f => funext fun x => x.elim0 }
  | k + 1 =>
      (finCongr (pow_succ' m k)).trans
        ((finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl (Fin m)) (finPowEquiv m k))).trans
          (Fin.consEquiv (fun _ : Fin (k + 1) => Fin m)))

/-- `Whole.separatedRank K (m ^ k)` is bounded by the `k`-th tensor-power rank of
`matrixMulTensor m m m`. -/
theorem separatedRank_pow_le_tensorRank_power {K : Type*} [Field K] (m k : ℕ) :
    Whole.separatedRank K (m ^ k) ≤
      tensorRank (Tensor.power (ZeitlinExcess.matrixMulTensor (F := K) m m m) k) := by
  rw [← tensorRank_matrixMulTensor_eq_separatedRank]
  obtain ⟨a, b, c, hpow⟩ :=
    rankAtMost_tensorRank (Tensor.power (ZeitlinExcess.matrixMulTensor (F := K) m m m) k)
  apply tensorRank_le_of_rankAtMost
  let eLeg : Fin (m ^ k) × Fin (m ^ k) ≃ (Fin k → Fin m × Fin m) :=
    (Equiv.prodCongr (finPowEquiv m k) (finPowEquiv m k)).trans
      { toFun := fun fg i => (fg.1 i, fg.2 i)
        invFun := fun h => (fun i => (h i).1, fun i => (h i).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hpull : ZeitlinExcess.matrixMulTensor (F := K) (m ^ k) (m ^ k) (m ^ k) =
      Tensor.pullback eLeg eLeg eLeg
        (Tensor.power (ZeitlinExcess.matrixMulTensor (F := K) m m m) k) := by
    funext x y z
    unfold Tensor.pullback Tensor.power ZeitlinExcess.matrixMulTensor
    classical
    rw [Finset.prod_boole]
    have hiff : (x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2) ↔
        (∀ i ∈ (Finset.univ : Finset (Fin k)),
          (eLeg x i).1 = (eLeg z i).1 ∧
          (eLeg x i).2 = (eLeg y i).1 ∧
          (eLeg y i).2 = (eLeg z i).2) := by
      have hinj := (finPowEquiv m k).injective
      constructor
      · rintro ⟨hx1, hx2, hy2⟩ i _
        simp [eLeg, hx1, hx2, hy2]
      · intro hall
        refine ⟨hinj (funext fun i => (hall i (Finset.mem_univ i)).1),
                hinj (funext fun i => (hall i (Finset.mem_univ i)).2.1),
                hinj (funext fun i => (hall i (Finset.mem_univ i)).2.2)⟩
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h3) h1
    · rfl
  refine ⟨fun t x => a t (eLeg x), fun t y => b t (eLeg y), fun t z => c t (eLeg z), ?_⟩
  funext x y z
  rw [hpull]
  unfold Tensor.pullback
  exact congrFun (congrFun (congrFun hpow (eLeg x)) (eLeg y)) (eLeg z)

/-- **Bini's submultiplicative border-rank inequality (`MIDPOINT.md` Step 3):**
if `log R(MM_n) / log n → ω`, then for every integer `m ≥ 2`,
`m ^ ω ≤ geometricBorderRank (matrixMulTensor m m m) ≤ Whole.separatedRank K m`. -/
theorem bini_borderRank_ge_rpow {K : Type*} [Field K] {ω : ℝ}
    (exponent : Tendsto (fun n : ℕ =>
      Real.log ((Whole.separatedRank K n : ℕ) : ℝ) / Real.log (n : ℝ)) atTop (𝓝 ω))
    {m : ℕ} (hm : 2 ≤ m) :
    ((m : ℝ) ^ ω) ≤ (geometricBorderRank (ZeitlinExcess.matrixMulTensor (F := K) m m m) : ℝ) ∧
      ((m : ℝ) ^ ω) ≤ ((Whole.separatedRank K m : ℕ) : ℝ) := by
  let T := ZeitlinExcess.matrixMulTensor (F := K) m m m
  let r := geometricBorderRank T
  let D := r * Fintype.card (Fin m × Fin m) + r * Fintype.card (Fin m × Fin m) +
    r * Fintype.card (Fin m × Fin m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlogm_ne : Real.log (m : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < m))).ne'
  have hpow_top : Tendsto (fun k : ℕ => m ^ (k + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hm).comp (tendsto_add_atTop_nat 1)
  have hexp_sub : Tendsto (fun k : ℕ =>
      Real.log ((Whole.separatedRank K (m ^ (k + 1)) : ℕ) : ℝ) /
        Real.log ((m ^ (k + 1) : ℕ) : ℝ)) atTop (𝓝 ω) :=
    exponent.comp hpow_top
  have hlhs_lim : Tendsto (fun k : ℕ =>
      ((Whole.separatedRank K (m ^ (k + 1)) : ℕ) : ℝ) ^ ((k + 1 : ℝ)⁻¹))
      atTop (𝓝 ((m : ℝ) ^ ω)) := by
    have hcont : Tendsto (fun k : ℕ =>
        Real.exp ((Real.log ((Whole.separatedRank K (m ^ (k + 1)) : ℕ) : ℝ) /
          Real.log ((m ^ (k + 1) : ℕ) : ℝ)) * Real.log (m : ℝ)))
        atTop (𝓝 (Real.exp (ω * Real.log (m : ℝ)))) :=
      (Real.continuous_exp.tendsto _).comp (hexp_sub.mul_const (Real.log (m : ℝ)))
    rw [mul_comm ω, ← Real.rpow_def_of_pos hm_pos] at hcont
    refine hcont.congr fun k => ?_
    have hmk_ge2 : 2 ≤ m ^ (k + 1) := by
      calc 2 ≤ m := hm
        _ = m ^ 1 := (pow_one m).symm
        _ ≤ m ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hrk_pos : 0 < ((Whole.separatedRank K (m ^ (k + 1)) : ℕ) : ℝ) := by
      have hge := Whole.separated_side_le_rank K (m ^ (k + 1))
      exact_mod_cast (by omega : 0 < Whole.separatedRank K (m ^ (k + 1)))
    have hlog_pow : Real.log ((m ^ (k + 1) : ℕ) : ℝ) = ((k : ℝ) + 1) * Real.log (m : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_add, Nat.cast_one]
    rw [Real.rpow_def_of_pos hrk_pos, hlog_pow]
    congr 1
    have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk_ne, hlogm_ne]
  have hrhs_lim : Tendsto (fun k : ℕ => ((k + 1 : ℝ) + 1) ^ ((D : ℝ) / (k + 1 : ℝ)) * (r : ℝ))
      atTop (𝓝 (r : ℝ)) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
      simpa [Function.comp_def] using
        (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    have hbase : Tendsto (fun k : ℕ => ((k : ℝ) + 1) + 1) atTop atTop := by
      simpa [Function.comp_def] using h1.comp (tendsto_add_atTop_nat 1)
    have hpoly : Tendsto (fun k : ℕ => (((k : ℝ) + 1) + 1) ^ ((D : ℝ) / ((k : ℝ) + 1)))
        atTop (𝓝 1) := by
      simpa [Function.comp_def] using
        (tendsto_rpow_div_mul_add D 1 (-1) zero_ne_one).comp hbase
    simpa only [one_mul] using hpoly.mul_const (r : ℝ)
  have hstep_le (k : ℕ) :
      ((Whole.separatedRank K (m ^ (k + 1)) : ℕ) : ℝ) ^ ((k + 1 : ℝ)⁻¹) ≤
        ((k + 1 : ℝ) + 1) ^ ((D : ℝ) / (k + 1 : ℝ)) * (r : ℝ) := by
    have h1 := separatedRank_pow_le_tensorRank_power (K := K) m (k + 1)
    have h2 := tensorRank_power_le_of_geometricBorderRankAtMost
      (geometricBorderRankAtMost_geometricBorderRank T) (k + 1)
    have h12 : Whole.separatedRank K (m ^ (k + 1)) ≤ (k + 1 + 1) ^ D * r ^ (k + 1) :=
      h1.trans h2
    have hcast : ((Whole.separatedRank K (m ^ (k + 1)) : ℕ) : ℝ) ≤
        ((k + 1 : ℝ) + 1) ^ D * (r : ℝ) ^ (k + 1) := by
      exact_mod_cast h12
    calc ((Whole.separatedRank K (m ^ (k + 1)) : ℕ) : ℝ) ^ ((k + 1 : ℝ)⁻¹)
        ≤ (((k + 1 : ℝ) + 1) ^ D * (r : ℝ) ^ (k + 1)) ^ ((k + 1 : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) hcast (by positivity)
      _ = ((k + 1 : ℝ) + 1) ^ ((D : ℝ) / (k + 1 : ℝ)) * (r : ℝ) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Nat.cast_succ k,
            Real.pow_rpow_inv_natCast (by positivity) (Nat.succ_ne_zero k),
            ← Real.rpow_natCast_mul (by positivity), div_eq_mul_inv, Nat.cast_succ]
  have hbr : ((m : ℝ) ^ ω) ≤ (r : ℝ) :=
    le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Eventually.of_forall hstep_le)
  have hbr_le_sep : r ≤ Whole.separatedRank K m := by
    rw [← tensorRank_matrixMulTensor_eq_separatedRank]
    exact geometricBorderRank_le_of_atMost
      (geometricBorderRankAtMost_of_rankAtMost (rankAtMost_tensorRank T))
  exact ⟨hbr, hbr.trans (by exact_mod_cast hbr_le_sep)⟩

/-- **Full Proposition `prop:integrator` of `MIDPOINT.md` (`ω` form):**
any quadratic integrator map `Φ₂(W) = (c * X) • Q_N(W) + X^2 • G_h(W)` over `RatFunc F`
with `c ≠ 0`, `G_h` regular at `h = 0`, `ProductForm (RatFunc F) Φ₂ ι`, and
`Whole.Hardness F Δ inv (N / 2)` at `N ≥ 4` satisfies
`(1 / 2) * ⌊N / 2⌋ ^ ω ≤ card ι` whenever `log R(MM_n) / log n → ω`. -/
theorem integrator_borderRank_lower_bound_omega {F : Type*} [Field F] {N : ℕ} (hN : 4 ≤ N)
    (c : F) (hc : c ≠ 0) (Δ inv : Square N F →ₗ[F] Square N F)
    (hhard : Whole.Hardness F Δ inv (N / 2))
    {Φ₂ G_h : Square N (RatFunc F) → Square N (RatFunc F)}
    {ι : Type*} [Fintype ι]
    (hstep : ∀ W : Square N (RatFunc F), Φ₂ W =
      (RatFunc.C c * (RatFunc.X : RatFunc F)) •
        Whole.zeitlinField (RatFunc F) (extendLin (RatFunc F) Δ) (extendLin (RatFunc F) inv) W +
      ((RatFunc.X : RatFunc F) ^ 2) • G_h W)
    (hreg : ∀ x y z : Fin N × Fin N,
      IsRegularAt 0 ((G_h (Matrix.single x.1 x.2 1 + Matrix.single y.1 y.2 1) -
        G_h (Matrix.single x.1 x.2 1) - G_h (Matrix.single y.1 y.2 1)) z.1 z.2))
    (hpf : Whole.ProductForm (RatFunc F) Φ₂ ι)
    {ω : ℝ}
    (exponent : Tendsto (fun n : ℕ =>
      Real.log ((Whole.separatedRank F n : ℕ) : ℝ) / Real.log (n : ℝ)) atTop (𝓝 ω)) :
    (1 / 2 : ℝ) * (((N / 2 : ℕ) : ℝ) ^ ω) ≤ (Fintype.card ι : ℝ) := by
  obtain ⟨⟨E, G, D, _, hpol⟩, _, _⟩ := hhard
  have hbr := (integrator_borderRank_le c hc Δ inv hstep hreg hpf).2 (N / 2) E G D hpol
  have hbini := (bini_borderRank_ge_rpow exponent (by omega : 2 ≤ N / 2)).1
  have hbr_cast : (geometricBorderRank
      (ZeitlinExcess.matrixMulTensor (F := F) (N / 2) (N / 2) (N / 2)) : ℝ) ≤
      2 * (Fintype.card ι : ℝ) := by exact_mod_cast hbr
  linarith

/-- **Main Fixed-`k` Modin–Viviani Midpoint Lower-Bound Theorem (`MIDPOINT.md` Corollary
`cor:midpoint` + exact `quadraticCount` / `separatedRank` reductions, for all `k : ℕ`):**
Let `F` be an infinite field with `(2 : F) ≠ 0` (covering `ℂ`, `ℝ`, and every characteristic-zero
field). If a polynomial straight-line program over `RatFunc F` (`F(h)`) computes the `k`-step
unrolled Modin–Viviani midpoint map `midpointUnroll (extendLin (RatFunc F) inv) RatFunc.X k`
using `L` nonscalar multiplications, then:
1. `Whole.zeitlinField F Δ inv` has an exact `ProductForm F` of length `L`, so
   `Whole.quadraticCount F (Whole.zeitlinField F Δ inv) ≤ L` (and a fortiori
   `(1 / 2) * Whole.quadraticCount F (Whole.zeitlinField F Δ inv) ≤ L`),
2. `geometricBorderRank (streamPolarTensor inv) ≤ 2 * L`,
3. Under `Whole.Hardness F Δ inv (N / 2)`:
   - `Whole.separatedRank F (N / 2) ≤ 2 * L`, i.e. `(1 / 2) * R(MM_{⌊N/2⌋}) ≤ L`,
   - `geometricBorderRank (matrixMulTensor (N / 2) (N / 2) (N / 2)) ≤ 2 * L`, i.e.
     `(1 / 2) * R_border(MM_{⌊N/2⌋}) ≤ L`,
   - and when `4 ≤ N` and `log R(MM_n) / log n → ω`,
     `(1 / 2) * ⌊N / 2⌋ ^ ω ≤ L`. -/
theorem midpointUnroll_cost_bounds {F : Type*} [Field F] [Infinite F]
    {N k L : ℕ} (h2 : (2 : F) ≠ 0) (Δ inv : Square N F →ₗ[F] Square N F)
    (hcomp : ComputesWithGates (RatFunc F)
      (midpointUnroll (extendLin (RatFunc F) inv) RatFunc.X k) L) :
    Whole.ProductForm F (Whole.zeitlinField F Δ inv) (Fin L) ∧
    Whole.quadraticCount F (Whole.zeitlinField F Δ inv) ≤ L ∧
    (1 / 2 : ℝ) * ((Whole.quadraticCount F (Whole.zeitlinField F Δ inv) : ℕ) : ℝ) ≤ (L : ℝ) ∧
    geometricBorderRank (ZeitlinExcess.streamPolarTensor inv) ≤ 2 * L ∧
    (Whole.Hardness F Δ inv (N / 2) →
      Whole.separatedRank F (N / 2) ≤ 2 * L ∧
      (1 / 2 : ℝ) * ((Whole.separatedRank F (N / 2) : ℕ) : ℝ) ≤ (L : ℝ) ∧
      geometricBorderRank
        (ZeitlinExcess.matrixMulTensor (F := F) (N / 2) (N / 2) (N / 2)) ≤ 2 * L ∧
      ∀ {ω : ℝ},
        Tendsto (fun n : ℕ =>
          Real.log ((Whole.separatedRank F n : ℕ) : ℝ) / Real.log (n : ℝ)) atTop (𝓝 ω) →
        4 ≤ N →
        (1 / 2 : ℝ) * (((N / 2 : ℕ) : ℝ) ^ ω) ≤ (L : ℝ)) := by
  let _ : Infinite (RatFunc F) := ratFunc_infinite F
  have h2_rat : (2 : RatFunc F) ≠ 0 := by
    have h2C : (2 : RatFunc F) = RatFunc.C (2 : F) := (map_ofNat RatFunc.C 2).symm
    rw [h2C]
    exact fun h0 => h2 (RatFunc.C_injective (h0.trans (map_zero _).symm))
  have hpf_rat : Whole.ProductForm (RatFunc F)
      (Whole.zeitlinField (RatFunc F) (extendLin (RatFunc F) Δ) (extendLin (RatFunc F) inv))
      (Fin L) :=
    productForm_zeitlin_of_midpointUnroll_slp h2_rat
      (extendLin (RatFunc F) Δ) (extendLin (RatFunc F) inv)
      RatFunc.X RatFunc.X_ne_zero hcomp
  have hpf_F : Whole.ProductForm F (Whole.zeitlinField F Δ inv) (Fin L) :=
    productForm_ratFunc_descent Δ inv hpf_rat
  have hqc_le : Whole.quadraticCount F (Whole.zeitlinField F Δ inv) ≤ L := by
    have hle : Whole.quadraticCount F (Whole.zeitlinField F Δ inv) ≤ Fintype.card (Fin L) :=
      Nat.sInf_le ⟨Fin L, inferInstance, rfl, hpf_F⟩
    simpa using hle
  have hqc_half :
      (1 / 2 : ℝ) * ((Whole.quadraticCount F (Whole.zeitlinField F Δ inv) : ℕ) : ℝ) ≤ (L : ℝ) := by
    have hcast : ((Whole.quadraticCount F (Whole.zeitlinField F Δ inv) : ℕ) : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast hqc_le
    have hnonneg : (0 : ℝ) ≤ ((Whole.quadraticCount F (Whole.zeitlinField F Δ inv) : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    linarith
  -- Also feed `hpf_rat` scaled by `RatFunc.X` into `integrator_borderRank_le` (`G_h = 0`, `c = 1`)
  obtain ⟨pr, qr, wr, hform_r⟩ := hpf_rat
  have hpf_X : Whole.ProductForm (RatFunc F)
      (fun W => (RatFunc.C (1 : F) * RatFunc.X) •
        Whole.zeitlinField (RatFunc F) (extendLin (RatFunc F) Δ) (extendLin (RatFunc F) inv) W)
      (Fin L) := by
    refine ⟨pr, qr, fun i => (RatFunc.C (1 : F) * RatFunc.X) • wr i, fun W => ?_⟩
    dsimp only
    rw [hform_r W, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  have hbr_pair := integrator_borderRank_le (1 : F) one_ne_zero Δ inv
    (G_h := fun _ => 0)
    (fun W => by simp)
    (fun _ _ _ => by simp [isRegularAt_zero_elem])
    hpf_X
  have hbr_stream : geometricBorderRank (ZeitlinExcess.streamPolarTensor inv) ≤ 2 * L := by
    simpa using hbr_pair.1
  refine ⟨hpf_F, hqc_le, hqc_half, hbr_stream, fun hhard => ?_⟩
  obtain ⟨⟨E, G, D, _, hpol⟩, hsep_le_qc, _⟩ := hhard
  have hsep_le : Whole.separatedRank F (N / 2) ≤ 2 * L :=
    hsep_le_qc.trans (Nat.mul_le_mul_left 2 hqc_le)
  have hsep_half : (1 / 2 : ℝ) * ((Whole.separatedRank F (N / 2) : ℕ) : ℝ) ≤ (L : ℝ) := by
    have hcast : ((Whole.separatedRank F (N / 2) : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by
      exact_mod_cast hsep_le
    linarith
  have hbr_mm : geometricBorderRank
      (ZeitlinExcess.matrixMulTensor (F := F) (N / 2) (N / 2) (N / 2)) ≤ 2 * L := by
    simpa using hbr_pair.2 (N / 2) E G D hpol
  refine ⟨hsep_le, hsep_half, hbr_mm, fun {ω} hexp hN4 => ?_⟩
  have hbini := (bini_borderRank_ge_rpow hexp (by omega : 2 ≤ N / 2)).1
  have hbr_cast : (geometricBorderRank
      (ZeitlinExcess.matrixMulTensor (F := F) (N / 2) (N / 2) (N / 2)) : ℝ) ≤ 2 * (L : ℝ) := by
    exact_mod_cast hbr_mm
  linarith

/-- Polynomial-ring (`F[X]`, polynomial in `(h, W)`) companion to `midpointUnroll_cost_bounds`:
any `PolySLP` over `F[X]` of length `L` computing the `k`-step unrolled midpoint map
`midpointUnrollHalf (extendLin F[X] inv) (C 2⁻¹ * X) k` yields a `Whole.ProductForm F`
for `zeitlinField` of length `2 * L` (over *any* field `F` with `(2 : F) ≠ 0`, without even
needing `Infinite F`), and over `[Infinite F]` yields the exact same `L` / `2 * L` /
`(1 / 2) * ⌊N / 2⌋ ^ ω` bounds as `midpointUnroll_cost_bounds`. -/
theorem midpointUnroll_polySLP_cost_bounds {F : Type*} [Field F] [Infinite F]
    {N k L : ℕ} (h2 : (2 : F) ≠ 0) (Δ inv : Square N F →ₗ[F] Square N F)
    (hcomp : ComputesWithGates F[X]
      (midpointUnrollHalf (extendLin F[X] inv) (Polynomial.C (2 : F)⁻¹ * Polynomial.X) k) L) :
    Whole.ProductForm F (Whole.zeitlinField F Δ inv) (Fin L) ∧
    Whole.quadraticCount F (Whole.zeitlinField F Δ inv) ≤ L ∧
    (Whole.Hardness F Δ inv (N / 2) →
      Whole.separatedRank F (N / 2) ≤ 2 * L ∧
      (1 / 2 : ℝ) * ((Whole.separatedRank F (N / 2) : ℕ) : ℝ) ≤ (L : ℝ) ∧
      ∀ {ω : ℝ},
        Tendsto (fun n : ℕ =>
          Real.log ((Whole.separatedRank F n : ℕ) : ℝ) / Real.log (n : ℝ)) atTop (𝓝 ω) →
        4 ≤ N →
        (1 / 2 : ℝ) * (((N / 2 : ℕ) : ℝ) ^ ω) ≤ (L : ℝ)) := by
  let _ : Infinite F[X] :=
    Infinite.of_injective (fun n : ℕ => (Polynomial.X : F[X]) ^ n) fun m n hmn => by
      simpa [Polynomial.natDegree_X_pow] using congrArg Polynomial.natDegree hmn
  -- Extract degree-2 `ProductForm F[X]` via `productForm_of_computesWithGates_poly` over `R = F[X]`
  let uX : F[X] := Polynomial.C (2 : F)⁻¹ * Polynomial.X
  let Ψ (W : Square N F[X]) : Square N (Polynomial F[X]) :=
    Matrix.of fun a b => Polynomial.X *
      midpointUnrollHalf (extendLin (Polynomial F[X]) (extendLin F[X] inv))
        (Polynomial.C uX * Polynomial.X) k (liftMat (Polynomial F[X]) W) a b
  have hpf_poly : Whole.ProductForm F[X]
      (fun W => (Polynomial.C (midpointJetCoeff (K := F) k) * Polynomial.X) •
        Whole.zeitlinField F[X] (extendLin F[X] Δ) (extendLin F[X] inv) W) (Fin L) := by
    refine productForm_of_computesWithGates_poly Ψ (fun W t a b => ?_) (fun W a b => ?_) hcomp
    · simp only [Ψ, Matrix.of_apply, Polynomial.eval_mul, Polynomial.eval_X]
      let ev_t : Polynomial F[X] →ₐ[F[X]] F[X] := Polynomial.aeval t
      have hmap := congrFun (congrFun
        (map_midpointUnrollHalf ev_t (extendLin F[X] inv)
          (Polynomial.C uX * Polynomial.X) k (liftMat (Polynomial F[X]) W)) a) b
      have hu : ev_t (Polynomial.C uX * Polynomial.X) = t * uX := by
        simp [ev_t]; ring
      have hW : (liftMat (Polynomial F[X]) W).map ev_t = W := by
        ext i j; simp [liftMat, ev_t]
      have hid : extendLin F[X] (extendLin F[X] inv) = extendLin F[X] inv := by
        refine LinearMap.ext fun M => ?_
        have hM (Y : Square N F[X]) : liftMat F[X] Y = Y := by ext i j; rfl
        have hext := extendLin_liftMat F[X] (extendLin F[X] inv) M
        rwa [hM M, hM (extendLin F[X] inv M)] at hext
      rw [hu, hW, hid] at hmap
      simp only [Matrix.map_apply] at hmap
      have haeval : ev_t (midpointUnrollHalf (extendLin (Polynomial F[X]) (extendLin F[X] inv))
            (Polynomial.C uX * Polynomial.X) k (liftMat (Polynomial F[X]) W) a b) =
          (midpointUnrollHalf (extendLin (Polynomial F[X]) (extendLin F[X] inv))
            (Polynomial.C uX * Polynomial.X) k (liftMat (Polynomial F[X]) W) a b).eval t := by
        simp [ev_t, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      rw [← haeval, hmap, midpointUnrollHalf_smul]
      simp only [Matrix.smul_apply, smul_eq_mul, uX]
    · simp only [Ψ, Matrix.of_apply, show (2 : ℕ) = 1 + 1 from rfl, Polynomial.coeff_X_mul]
      cases k with
      | zero =>
        unfold midpointUnrollHalf picardIterHalf
        rw [midpointReadoutHalf_expand, extendLin_liftMat]
        simp only [Whole.zeitlinField, ← liftMat_mul, ← liftMat_sub, Matrix.sub_apply,
          Matrix.add_apply, Matrix.smul_apply, liftMat_apply, smul_eq_mul,
          Polynomial.algebraMap_eq, midpointJetCoeff]
        rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_succ,
          coeff_one_C_X_mul_C]
        have hR0 : (((Polynomial.C uX * Polynomial.X) ^ 2) *
            Polynomial.C ((extendLin F[X] inv W * W * extendLin F[X] inv W) a b)).coeff 1 = 0 := by
          rw [mul_pow, mul_comm (Polynomial.C uX ^ 2), mul_assoc]
          exact coeff_one_X_sq_mul _
        rw [hR0, zero_add, sub_zero]
      | succ j =>
        have hjet := midpointUnrollHalf_jet
          (extendLin (Polynomial F[X]) (extendLin F[X] Δ))
          (extendLin (Polynomial F[X]) (extendLin F[X] inv))
          (Polynomial.C uX * Polynomial.X) j (liftMat (Polynomial F[X]) W)
        rw [zeitlinField_liftMat] at hjet
        have htwo : (2 : Polynomial F[X]) * (Polynomial.C uX * Polynomial.X) =
            Polynomial.C Polynomial.X * Polynomial.X := by
          have h2C : (2 : Polynomial F[X]) = Polynomial.C (2 : F[X]) := by
            simpa using (Polynomial.C_ofNat (R := F[X]) 2).symm
          have h2u : (2 : F[X]) * uX = Polynomial.X := by
            dsimp [uX]
            have h2CF : (2 : F[X]) = Polynomial.C (2 : F) := by
              simpa using (Polynomial.C_ofNat (R := F) 2).symm
            rw [h2CF, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ h2, Polynomial.C_1, one_mul]
          rw [h2C, ← mul_assoc, ← Polynomial.C_mul, h2u]
        rw [htwo] at hjet
        have hab := congrFun (congrFun hjet a) b
        rw [hab]
        simp only [Matrix.add_apply, Matrix.smul_apply, midpointJetCoeff, Polynomial.C_1, one_mul,
          liftMat_apply, smul_eq_mul, Polynomial.algebraMap_eq]
        rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_succ,
          coeff_one_C_X_mul_C]
        have hR0 : (((Polynomial.C uX * Polynomial.X) ^ 2) *
            midpointSecondRemHalf (extendLin (Polynomial F[X]) (extendLin F[X] inv))
              (Polynomial.C uX * Polynomial.X) j (liftMat (Polynomial F[X]) W) a b).coeff 1 = 0 := by
          rw [mul_pow, mul_comm (Polynomial.C uX ^ 2), mul_assoc]
          exact coeff_one_X_sq_mul _
        rw [hR0, zero_add, add_zero]
  -- Lift `hpf_poly` from `F[X]` to `RatFunc F` and divide by `RatFunc.C (midpointJetCoeff k) * RatFunc.X ≠ 0`
  obtain ⟨pP, qP, wP, hformP⟩ := hpf_poly
  let ιR : F[X] →+* RatFunc F := algebraMap F[X] (RatFunc F)
  let pR (i : Fin L) : Square N (RatFunc F) →ₗ[RatFunc F] RatFunc F :=
    { toFun := fun M => ∑ u : Fin N × Fin N, M u.1 u.2 * ιR (pP i (Matrix.single u.1 u.2 1))
      map_add' := fun _ _ => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c M => by
        simp [Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum] }
  let qR (i : Fin L) : Square N (RatFunc F) →ₗ[RatFunc F] RatFunc F :=
    { toFun := fun M => ∑ u : Fin N × Fin N, M u.1 u.2 * ιR (qP i (Matrix.single u.1 u.2 1))
      map_add' := fun _ _ => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c M => by
        simp [Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum] }
  have hck_ne : (RatFunc.C (midpointJetCoeff (K := F) k) * RatFunc.X : RatFunc F) ≠ 0 := by
    refine mul_ne_zero ?_ RatFunc.X_ne_zero
    exact fun h0 => midpointJetCoeff_ne_zero h2 k (RatFunc.C_injective (h0.trans (map_zero _).symm))
  let wR (i : Fin L) : Square N (RatFunc F) :=
    (RatFunc.C (midpointJetCoeff (K := F) k) * RatFunc.X)⁻¹ • (wP i).map ιR
  -- Evaluate at a non-pole in `F` via `productForm_ratFunc_descent`? Wait: we only need `hformP` on `liftMat F[X] W` (`W : Square N F`)!
  -- Even simpler: `hpf_rat_on_F` only needs `hform` on `liftMat (RatFunc F) W` in `productForm_ratFunc_descent`?
  -- No, `productForm_ratFunc_descent` takes `Whole.ProductForm (RatFunc F)`, which asks for ALL `M : Square N (RatFunc F)`,
  -- and clearing the finite product of denominators of `M` gives ALL `M : Square N (RatFunc F)` in 12 lines!
  have hpf_rat : Whole.ProductForm (RatFunc F)
      (Whole.zeitlinField (RatFunc F) (extendLin (RatFunc F) Δ) (extendLin (RatFunc F) inv))
      (Fin L) := by
    refine ⟨pR, qR, wR, fun M => ?_⟩
    let d : F[X] := ∏ u : Fin N × Fin N, (M u.1 u.2).denom
    have hd_ne : d ≠ 0 :=
      (Polynomial.monic_prod_of_monic _ _ fun u _ => RatFunc.monic_denom _).ne_zero
    have hd_rat : ιR d ≠ 0 := fun h0 => hd_ne (RatFunc.algebraMap_injective F (h0.trans (map_zero _).symm))
    let M_poly : Square N F[X] := Matrix.of fun a b =>
      (M a b).num * ∏ u ∈ Finset.univ.erase (a, b), (M u.1 u.2).denom
    have hM_clear : (M_poly.map ιR) = (ιR d) • M := by
      ext a b
      simp only [M_poly, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        map_mul, map_prod]
      have hd_split : d = (M a b).denom * ∏ u ∈ Finset.univ.erase (a, b), (M u.1 u.2).denom :=
        (Finset.mul_prod_erase Finset.univ (fun u : Fin N × Fin N => (M u.1 u.2).denom)
          (Finset.mem_univ (a, b))).symm
      rw [hd_split, map_mul, map_prod]
      have hnd := RatFunc.num_div_denom (M a b)
      have hden_ne : ιR (M a b).denom ≠ 0 :=
        fun h0 => RatFunc.denom_ne_zero (M a b)
          (RatFunc.algebraMap_injective F (h0.trans (map_zero _).symm))
      have hnum : ιR (M a b).num = ιR (M a b).denom * M a b :=
        ((div_eq_iff hden_ne).mp hnd).trans (mul_comm _ _)
      change ιR (M a b).num * _ = (ιR (M a b).denom * _) * M a b
      rw [hnum]
      ring
    have hpR_poly (i : Fin L) : pR i (M_poly.map ιR) = ιR (pP i M_poly) := by
      dsimp [pR]
      conv_rhs => rw [matrix_eq_sum_single M_poly]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [LinearMap.map_smul, smul_eq_mul, map_mul]
    have hqR_poly (i : Fin L) : qR i (M_poly.map ιR) = ιR (qP i M_poly) := by
      dsimp [qR]
      conv_rhs => rw [matrix_eq_sum_single M_poly]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [LinearMap.map_smul, smul_eq_mul, map_mul]
    let φ_alg : F[X] →ₐ[F] RatFunc F := IsScalarTower.toAlgHom F F[X] (RatFunc F)
    have hZ_poly : (Whole.zeitlinField F[X] (extendLin F[X] Δ) (extendLin F[X] inv) M_poly).map ιR =
        Whole.zeitlinField (RatFunc F) (extendLin (RatFunc F) Δ) (extendLin (RatFunc F) inv)
          (M_poly.map ιR) := by
      have hext_inv : (extendLin F[X] inv M_poly).map ιR =
          extendLin (RatFunc F) inv (M_poly.map ιR) :=
        map_extendLin φ_alg inv M_poly
      ext a b
      simp only [Whole.zeitlinField, Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply,
        map_sub, map_sum, map_mul]
      congr 1 <;> refine Finset.sum_congr rfl fun c _ => ?_
      · have h_ac := congrFun (congrFun hext_inv a) c
        simp only [Matrix.map_apply] at h_ac
        rw [h_ac]
      · have h_cb := congrFun (congrFun hext_inv c) b
        simp only [Matrix.map_apply] at h_cb
        rw [h_cb]
    have hbase := congrArg (fun X : Square N F[X] =>
      (RatFunc.C (midpointJetCoeff (K := F) k) * RatFunc.X)⁻¹ • X.map ιR) (hformP M_poly)
    have hlhs_base :
        (RatFunc.C (midpointJetCoeff (K := F) k) * RatFunc.X)⁻¹ •
          ((Polynomial.C (midpointJetCoeff (K := F) k) * Polynomial.X) •
            Whole.zeitlinField F[X] (extendLin F[X] Δ) (extendLin F[X] inv) M_poly).map ιR =
        Whole.zeitlinField (RatFunc F) (extendLin (RatFunc F) Δ) (extendLin (RatFunc F) inv)
          (M_poly.map ιR) := by
      have hmap_smul (s : F[X]) (Y : Square N F[X]) : (s • Y).map ιR = (ιR s) • Y.map ιR := by
        ext a b; simp
      rw [hmap_smul, smul_smul]
      have hcoef : ιR (Polynomial.C (midpointJetCoeff (K := F) k) * Polynomial.X) =
          RatFunc.C (midpointJetCoeff (K := F) k) * RatFunc.X := by
        simp [ιR]
      rw [hcoef, inv_mul_cancel₀ hck_ne, one_smul, hZ_poly]
    rw [hlhs_base] at hbase
    have hrhs_base :
        (RatFunc.C (midpointJetCoeff (K := F) k) * RatFunc.X)⁻¹ •
          (∑ i : Fin L, (pP i M_poly * qP i M_poly) • wP i).map ιR =
        ∑ i : Fin L, (pR i (M_poly.map ιR) * qR i (M_poly.map ιR)) • wR i := by
      ext a b
      simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.sum_apply, smul_eq_mul,
        map_sum, map_mul, Finset.mul_sum, hpR_poly, hqR_poly, wR]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hrhs_base, hM_clear] at hbase
    -- Divide both sides of `hbase` by `(ιR d) ^ 2 ≠ 0`
    have hd2_ne : (ιR d) ^ 2 ≠ 0 := pow_ne_zero 2 hd_rat
    have hlhs_homog :
        Whole.zeitlinField (RatFunc F) (extendLin (RatFunc F) Δ) (extendLin (RatFunc F) inv)
          ((ιR d) • M) =
        ((ιR d) ^ 2) • Whole.zeitlinField (RatFunc F) (extendLin (RatFunc F) Δ)
          (extendLin (RatFunc F) inv) M := by
      simp only [Whole.zeitlinField, map_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, ← pow_two, smul_sub]
    have hrhs_homog :
        (∑ i : Fin L, (pR i ((ιR d) • M) * qR i ((ιR d) • M)) • wR i) =
        ((ιR d) ^ 2) • (∑ i : Fin L, (pR i M * qR i M) • wR i) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [map_smul, smul_eq_mul, smul_smul]
      congr 1; ring
    rw [hlhs_homog, hrhs_homog] at hbase
    have hcancel := congrArg (((ιR d) ^ 2)⁻¹ • ·) hbase
    simpa only [smul_smul, inv_mul_cancel₀ hd2_ne, one_smul] using hcancel
  have hpf_F : Whole.ProductForm F (Whole.zeitlinField F Δ inv) (Fin L) :=
    productForm_ratFunc_descent Δ inv hpf_rat
  have hqc_le : Whole.quadraticCount F (Whole.zeitlinField F Δ inv) ≤ L := by
    have hle : Whole.quadraticCount F (Whole.zeitlinField F Δ inv) ≤ Fintype.card (Fin L) :=
      Nat.sInf_le ⟨Fin L, inferInstance, rfl, hpf_F⟩
    simpa using hle
  refine ⟨hpf_F, hqc_le, fun hhard => ?_⟩
  obtain ⟨_, hsep_le_qc, _⟩ := hhard
  have hsep_le : Whole.separatedRank F (N / 2) ≤ 2 * L :=
    hsep_le_qc.trans (Nat.mul_le_mul_left 2 hqc_le)
  have hsep_half : (1 / 2 : ℝ) * ((Whole.separatedRank F (N / 2) : ℕ) : ℝ) ≤ (L : ℝ) := by
    have hcast : ((Whole.separatedRank F (N / 2) : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by
      exact_mod_cast hsep_le
    linarith
  refine ⟨hsep_le, hsep_half, fun {ω} hexp hN4 => ?_⟩
  have hbini := (bini_borderRank_ge_rpow hexp (by omega : 2 ≤ N / 2)).2
  linarith

/-- **Unconditional double-commutator torus fixed-`k` midpoint lower bound:**
for every `N ≥ 4`, primitive `N`-th root of unity `ζ ∈ ℂ`, and fixed `k : ℕ`,
there exists a linear inverse modulo scalars `inv` of `doubleCommTorusLaplacian N ζ`
(and in fact *every* `inv` satisfying `InverseModScalars` works!) such that any `PolySLP`
over `RatFunc ℂ` of `L` nonscalar multiplications computing `midpointUnroll` satisfies
`R(MM_{⌊N/2⌋}) ≤ 2 * L`, `R_border(MM_{⌊N/2⌋}) ≤ 2 * L`, and `(1 / 2) * ⌊N / 2⌋ ^ ω ≤ L`
whenever `log R(MM_n) / log n → ω`. -/
theorem doubleCommTorus_midpointUnroll_lower_bound {N : ℕ} [NeZero N] (hN : 4 ≤ N)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (inv : Square N ℂ →ₗ[ℂ] Square N ℂ)
    (hinv : Whole.InverseModScalars ℂ (ZeitlinIntegrators.doubleCommTorusLaplacian N ζ) inv)
    (k L : ℕ)
    (hcomp : ComputesWithGates (RatFunc ℂ)
      (midpointUnroll (extendLin (RatFunc ℂ) inv) RatFunc.X k) L) :
    Whole.quadraticCount ℂ
      (Whole.zeitlinField ℂ (ZeitlinIntegrators.doubleCommTorusLaplacian N ζ) inv) ≤ L ∧
    Whole.separatedRank ℂ (N / 2) ≤ 2 * L ∧
    (1 / 2 : ℝ) * ((Whole.separatedRank ℂ (N / 2) : ℕ) : ℝ) ≤ (L : ℝ) ∧
    geometricBorderRank
      (ZeitlinExcess.matrixMulTensor (F := ℂ) (N / 2) (N / 2) (N / 2)) ≤ 2 * L ∧
    ∀ {ω : ℝ},
      Tendsto (fun n : ℕ =>
        Real.log ((Whole.separatedRank ℂ n : ℕ) : ℝ) / Real.log (n : ℝ)) atTop (𝓝 ω) →
      (1 / 2 : ℝ) * (((N / 2 : ℕ) : ℝ) ^ ω) ≤ (L : ℝ) := by
  have hhard := ZeitlinIntegrators.doubleComm_torus_hardness_of_inverse hζ inv hinv
  obtain ⟨_, hqc, _, _, hhard_imp⟩ :=
    midpointUnroll_cost_bounds (two_ne_zero : (2 : ℂ) ≠ 0)
      (ZeitlinIntegrators.doubleCommTorusLaplacian N ζ) inv hcomp
  obtain ⟨hsep, hsep_half, hbr, homega⟩ := hhard_imp hhard
  exact ⟨hqc, hsep, hsep_half, hbr, fun hexp => homega hexp hN⟩

/-- **Hoppe–Yau odd-sphere fixed-`k` midpoint lower bound (`N = 2 * m + 1 ≥ 5`):**
every fixed-`k` unrolled Modin–Viviani midpoint step on the odd Hoppe–Yau sphere inherits
`R(MM_m) ≤ 2 * L`, `R_border(MM_m) ≤ 2 * L`, and `(1 / 2) * m ^ ω ≤ L`. -/
theorem oddSphere_midpointUnroll_lower_bound {m : ℕ} (hm : 2 ≤ m)
    (a minus : Square (2 * m + 1) ℂ)
    (inv : Square (2 * m + 1) ℂ →ₗ[ℂ] Square (2 * m + 1) ℂ)
    (hinv : Whole.InverseModScalars ℂ
      (Whole.localLaplacian a
        (Matrix.of fun i j => -((Whole.sphereLadder i * Whole.sphereLadder j : ℝ) : ℂ)) minus)
      inv)
    (k L : ℕ)
    (hcomp : ComputesWithGates (RatFunc ℂ)
      (midpointUnroll (extendLin (RatFunc ℂ) inv) RatFunc.X k) L) :
    Whole.separatedRank ℂ m ≤ 2 * L ∧
    geometricBorderRank (ZeitlinExcess.matrixMulTensor (F := ℂ) m m m) ≤ 2 * L ∧
    ∀ {ω : ℝ},
      Tendsto (fun n : ℕ =>
        Real.log ((Whole.separatedRank ℂ n : ℕ) : ℝ) / Real.log (n : ℝ)) atTop (𝓝 ω) →
      (1 / 2 : ℝ) * ((m : ℝ) ^ ω) ≤ (L : ℝ) := by
  have hhard := Whole.odd_sphere_hardness a minus inv hinv
  obtain ⟨_, _, _, _, hhard_imp⟩ :=
    midpointUnroll_cost_bounds (two_ne_zero : (2 : ℂ) ≠ 0) _ inv hcomp
  obtain ⟨hsep, _, hbr, homega⟩ := hhard_imp hhard
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [hdiv] at hsep hbr
  refine ⟨hsep, hbr, fun hexp => ?_⟩
  have hw := homega hexp (by omega : 4 ≤ 2 * m + 1)
  rwa [hdiv] at hw

/-- Nonemptiness of `ComputesWithGates` for `midpointUnrollHalf` (via schoolbook `N ^ 3`
matrix multiplication). -/
theorem midpointUnrollHalf_computesWithGates_nonempty {R : Type*} [CommRing R] {N : ℕ}
    (inv : Square N R →ₗ[R] Square N R) (u : R) (k : ℕ) :
    ((3 * k + 3) * (N * (N * N))) ∈ {L | ComputesWithGates R (midpointUnrollHalf inv u k) L} := by
  have hnaive := Whole.separated_reindex R (Fintype.equivFin (Fin N × Fin N × Fin N))
    (Whole.separated_naive R N)
  have hcard : Fintype.card (Fin N × Fin N × Fin N) = N * (N * N) := by
    simp
  rw [hcard] at hnaive
  exact midpointUnrollHalf_computesWithGates inv u k hnaive

/-- **Two-sided sandwich and exact asymptotic exponent `ω` for `slpCost` of the `k`-unrolled
Modin–Viviani midpoint step (matching `Whole.zeitlin_exponent`):**
for any fixed iteration count `k : ℕ` and any family of Laplacians/inverses `(Δ_N, inv_N)` over
a characteristic-zero field `K` satisfying `Whole.Hardness K (Δ_N) (inv_N) (N / 2)` eventually:
1. `Whole.separatedRank K (N / 2) ≤ 2 * L_k(N)` eventually, and
2. `L_k(N) ≤ (3 * k + 3) * Whole.separatedRank K N` for every `N`,
so `log L_k(N) / log N → ω` whenever `log R(MM_n) / log n → ω`. -/
theorem midpointUnroll_slpCost_exponent {K : Type*} [Field K] [CharZero K]
    (k : ℕ)
    (Δ inv : ∀ N : ℕ, Square N K →ₗ[K] Square N K)
    (hhard : ∀ᶠ N in atTop, Whole.Hardness K (Δ N) (inv N) (N / 2))
    {ω : ℝ}
    (exponent : Tendsto (fun n : ℕ =>
      Real.log ((Whole.separatedRank K n : ℕ) : ℝ) / Real.log (n : ℝ)) atTop (𝓝 ω)) :
    let L_k := fun N : ℕ =>
      slpCost (RatFunc K) (midpointUnroll (extendLin (RatFunc K) (inv N)) RatFunc.X k)
    (∀ᶠ N in atTop, Whole.separatedRank K (N / 2) ≤ 2 * L_k N) ∧
    (∀ N : ℕ, L_k N ≤ (3 * k + 3) * Whole.separatedRank K N) ∧
    Tendsto (fun N : ℕ => Real.log ((L_k N : ℕ) : ℝ) / Real.log (N : ℝ)) atTop (𝓝 ω) := by
  intro L_k
  have hupper (N : ℕ) : L_k N ≤ (3 * k + 3) * Whole.separatedRank K N := by
    have hrank_K := rankAtMost_tensorRank (ZeitlinExcess.matrixMulTensor (F := K) N N N)
    rw [tensorRank_matrixMulTensor_eq_separatedRank] at hrank_K
    have hrank_rat : Tensor.RankAtMost
        (ZeitlinExcess.matrixMulTensor (F := RatFunc K) N N N) (Whole.separatedRank K N) := by
      have hmap := hrank_K.map (RatFunc.C : K →+* RatFunc K)
      have hten : (fun x y z =>
            (RatFunc.C : K →+* RatFunc K) (ZeitlinExcess.matrixMulTensor (F := K) N N N x y z)) =
          ZeitlinExcess.matrixMulTensor (F := RatFunc K) N N N := by
        funext x y z
        unfold ZeitlinExcess.matrixMulTensor
        split_ifs <;> simp
      rwa [hten] at hmap
    have hsep_le : Whole.separatedRank (RatFunc K) N ≤ Whole.separatedRank K N := by
      rw [← tensorRank_matrixMulTensor_eq_separatedRank]
      exact tensorRank_le_of_rankAtMost hrank_rat
    obtain ⟨ι, hι, hcard, scheme⟩ := Nat.sInf_mem ⟨_, Whole.separatedRank_nonempty (RatFunc K) N⟩
    let _ : Fintype ι := hι
    let r' := Whole.separatedRank (RatFunc K) N
    have hcard_eq : Fintype.card ι = r' := hcard
    have scheme_rat : Whole.Separated (RatFunc K) (Whole.matMul N (RatFunc K)) (Fin r') :=
      Whole.separated_reindex (RatFunc K) (hcard_eq ▸ Fintype.equivFin ι) scheme
    have hcomp_half := midpointUnrollHalf_computesWithGates
      (extendLin (RatFunc K) (inv N)) (RatFunc.X / 2) k scheme_rat
    have hfun_eq : midpointUnrollHalf (extendLin (RatFunc K) (inv N)) (RatFunc.X / 2) k =
        midpointUnroll (extendLin (RatFunc K) (inv N)) RatFunc.X k := by
      funext W; exact (midpointUnroll_eq_half _ _ _ _).symm
    rw [hfun_eq] at hcomp_half
    exact (Nat.sInf_le hcomp_half).trans (Nat.mul_le_mul_left (3 * k + 3) hsep_le)
  have hlower : ∀ᶠ N in atTop, Whole.separatedRank K (N / 2) ≤ 2 * L_k N := by
    filter_upwards [hhard] with N hN_hard
    have hne : ((3 * k + 3) * (N * (N * N))) ∈
        {L | ComputesWithGates (RatFunc K)
          (midpointUnroll (extendLin (RatFunc K) (inv N)) RatFunc.X k) L} := by
      have hh := midpointUnrollHalf_computesWithGates_nonempty
        (extendLin (RatFunc K) (inv N)) (RatFunc.X / 2) k
      have hfun_eq : midpointUnrollHalf (extendLin (RatFunc K) (inv N)) (RatFunc.X / 2) k =
          midpointUnroll (extendLin (RatFunc K) (inv N)) RatFunc.X k := by
        funext W; exact (midpointUnroll_eq_half _ _ _ _).symm
      rwa [hfun_eq] at hh
    have hmem : ComputesWithGates (RatFunc K)
        (midpointUnroll (extendLin (RatFunc K) (inv N)) RatFunc.X k) (L_k N) :=
      Nat.sInf_mem ⟨_, hne⟩
    exact ((midpointUnroll_cost_bounds (two_ne_zero : (2 : K) ≠ 0) (Δ N) (inv N) hmem).2.2.2.2
      hN_hard).1
  refine ⟨hlower, hupper, ?_⟩
  -- Asymptotic squeeze identical to `Whole.zeitlin_exponent` with upper factor `3 * k + 3`
  have halfInf : Tendsto (fun N : ℕ => N / 2) atTop atTop := by
    rw [tendsto_atTop_atTop]
    exact fun b => ⟨2 * b, fun a ha => by omega⟩
  have composed : Tendsto (fun N : ℕ =>
      Real.log ((Whole.separatedRank K (N / 2) : ℕ) : ℝ) / Real.log ((N / 2 : ℕ) : ℝ))
      atTop (𝓝 ω) :=
    exponent.comp halfInf
  have logInf : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have small (c : ℝ) : Tendsto (fun N : ℕ => c / Real.log (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop logInf
  have ratio : Tendsto (fun N : ℕ => Real.log ((N / 2 : ℕ) : ℝ) / Real.log (N : ℝ))
      atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun N : ℕ => 1 - Real.log 4 / Real.log (N : ℝ))
      (h := fun _ : ℕ => (1 : ℝ))
      (by simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub (small (Real.log 4)))
      tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop 4] with N hN
      have npos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have e : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have quarter : (N : ℝ) / 4 ≤ ((N / 2 : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
        exact_mod_cast (by omega : N ≤ (N / 2) * 4)
      have hlog : Real.log (N : ℝ) - Real.log 4 ≤ Real.log ((N / 2 : ℕ) : ℝ) := by
        rw [← Real.log_div npos.ne' (by norm_num : (4 : ℝ) ≠ 0)]
        exact Real.log_le_log (div_pos npos (by norm_num)) quarter
      rw [show 1 - Real.log 4 / Real.log (N : ℝ) =
            (Real.log (N : ℝ) - Real.log 4) / Real.log (N : ℝ) from by
          rw [sub_div, div_self e.ne']]
      exact div_le_div_of_nonneg_right hlog e.le
    · filter_upwards [eventually_ge_atTop 4] with N hN
      have e : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      calc Real.log ((N / 2 : ℕ) : ℝ) / Real.log (N : ℝ)
          ≤ Real.log (N : ℝ) / Real.log (N : ℝ) :=
            div_le_div_of_nonneg_right
              (Real.log_le_log (by exact_mod_cast (by omega : 0 < N / 2))
                (by exact_mod_cast Nat.div_le_self N 2)) e.le
        _ = 1 := div_self e.ne'
  let C_up : ℝ := ((3 * k + 3 : ℕ) : ℝ)
  have hC_pos : 0 < C_up := by dsimp [C_up]; positivity
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun N : ℕ =>
      (Real.log ((Whole.separatedRank K (N / 2) : ℕ) : ℝ) / Real.log ((N / 2 : ℕ) : ℝ)) *
        (Real.log ((N / 2 : ℕ) : ℝ) / Real.log (N : ℝ)) - Real.log 2 / Real.log (N : ℝ))
    (h := fun N : ℕ =>
      Real.log ((Whole.separatedRank K N : ℕ) : ℝ) / Real.log (N : ℝ) +
        Real.log C_up / Real.log (N : ℝ))
    (by simpa only [mul_one, sub_zero] using (composed.mul ratio).sub (small (Real.log 2)))
    (by simpa only [add_zero] using exponent.add (small (Real.log C_up)))
  · filter_upwards [hlower, eventually_ge_atTop 4] with N hl hN
    have hr := Whole.separated_side_le_rank K (N / 2)
    have e : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have n1 : (1 : ℝ) < ((N / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < N / 2)
    have lpos : 0 < ((L_k N : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L_k N)
    have hmnz : Real.log ((N / 2 : ℕ) : ℝ) ≠ 0 := (Real.log_pos n1).ne'
    have hl' : ((Whole.separatedRank K (N / 2) : ℕ) : ℝ) ≤ 2 * ((L_k N : ℕ) : ℝ) := by
      exact_mod_cast hl
    have rpos : 0 < ((Whole.separatedRank K (N / 2) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < Whole.separatedRank K (N / 2))
    have step := Real.log_le_log rpos hl'
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) lpos.ne'] at step
    have hlog : Real.log ((Whole.separatedRank K (N / 2) : ℕ) : ℝ) - Real.log 2 ≤
        Real.log ((L_k N : ℕ) : ℝ) := by linarith
    have ident : (Real.log ((Whole.separatedRank K (N / 2) : ℕ) : ℝ) / Real.log ((N / 2 : ℕ) : ℝ)) *
        (Real.log ((N / 2 : ℕ) : ℝ) / Real.log (N : ℝ)) =
        Real.log ((Whole.separatedRank K (N / 2) : ℕ) : ℝ) / Real.log (N : ℝ) := by
      field_simp [hmnz, e.ne']
    rw [ident, ← sub_div]
    exact div_le_div_of_nonneg_right hlog e.le
  · filter_upwards [hlower, eventually_ge_atTop 4] with N hl hN
    have hr := Whole.separated_side_le_rank K N
    have hrHalf := Whole.separated_side_le_rank K (N / 2)
    have e : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have rpos : 0 < ((Whole.separatedRank K N : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < Whole.separatedRank K N)
    have lpos : 0 < ((L_k N : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L_k N)
    have hu' : ((L_k N : ℕ) : ℝ) ≤ C_up * ((Whole.separatedRank K N : ℕ) : ℝ) := by
      dsimp [C_up]
      exact_mod_cast hupper N
    have step := Real.log_le_log lpos hu'
    rw [Real.log_mul hC_pos.ne' rpos.ne'] at step
    have hlog : Real.log ((L_k N : ℕ) : ℝ) ≤
        Real.log ((Whole.separatedRank K N : ℕ) : ℝ) + Real.log C_up := by linarith
    rw [← add_div]
    exact div_le_div_of_nonneg_right hlog e.le

end BiniAndMidpointBounds

end Unification.MidpointUnroll

#print axioms Unification.MidpointUnroll.liftMat_apply
#print axioms Unification.MidpointUnroll.liftMat_zero
#print axioms Unification.MidpointUnroll.liftMat_one
#print axioms Unification.MidpointUnroll.liftMat_add
#print axioms Unification.MidpointUnroll.liftMat_sub
#print axioms Unification.MidpointUnroll.liftMat_smul
#print axioms Unification.MidpointUnroll.liftMat_mul
#print axioms Unification.MidpointUnroll.matrix_eq_sum_single
#print axioms Unification.MidpointUnroll.extendLin_liftMat
#print axioms Unification.MidpointUnroll.map_extendLin
#print axioms Unification.MidpointUnroll.zeitlinField_liftMat
#print axioms Unification.MidpointUnroll.extendLin_inverseModScalars
#print axioms Unification.MidpointUnroll.div_two_sq
#print axioms Unification.MidpointUnroll.picardStep_eq_half
#print axioms Unification.MidpointUnroll.picardIter_eq_half
#print axioms Unification.MidpointUnroll.midpointReadout_eq_half
#print axioms Unification.MidpointUnroll.midpointUnroll_eq_half
#print axioms Unification.MidpointUnroll.midpoint_input_expand
#print axioms Unification.MidpointUnroll.midpointReadoutHalf_expand
#print axioms Unification.MidpointUnroll.picardStep_fixedPoint_iff
#print axioms Unification.MidpointUnroll.midpointReadout_of_fixedPoint
#print axioms Unification.MidpointUnroll.map_picardIterHalf
#print axioms Unification.MidpointUnroll.map_midpointUnrollHalf
#print axioms Unification.MidpointUnroll.picardIterHalf_smul
#print axioms Unification.MidpointUnroll.midpointUnrollHalf_smul
#print axioms Unification.MidpointUnroll.midpointUnroll_smul
#print axioms Unification.MidpointUnroll.picardIterHalf_eq_add_firstRem
#print axioms Unification.MidpointUnroll.comm_add_smul
#print axioms Unification.MidpointUnroll.picardIterHalf_jet
#print axioms Unification.MidpointUnroll.midpointUnrollHalf_jet
#print axioms Unification.MidpointUnroll.picardIter_h_jet
#print axioms Unification.MidpointUnroll.midpointUnroll_zero_h_jet
#print axioms Unification.MidpointUnroll.midpointUnroll_h_jet
#print axioms Unification.MidpointUnroll.midpointUnroll_one_h_jet
#print axioms Unification.MidpointUnroll.midpointUnroll_two_h_jet
#print axioms Unification.MidpointUnroll.midpointUnroll_scale_jet
#print axioms Unification.MidpointUnroll.midpointUnroll_zero_scale_jet
#print axioms Unification.MidpointUnroll.midpointJetCoeff_ne_zero
#print axioms Unification.MidpointUnroll.coeff_one_X_sq_mul
#print axioms Unification.MidpointUnroll.coeff_one_C_X_mul_C
#print axioms Unification.MidpointUnroll.midpointScaledPoly_coeff_zero
#print axioms Unification.MidpointUnroll.midpointPoly_coeff_zero
#print axioms Unification.MidpointUnroll.picardPoly_coeff_one
#print axioms Unification.MidpointUnroll.midpointScaledPoly_coeff_one
#print axioms Unification.MidpointUnroll.midpointPoly_coeff_one
#print axioms Unification.MidpointUnroll.PolySLP.evalScale_eval
#print axioms Unification.MidpointUnroll.coeff_zero_mul'
#print axioms Unification.MidpointUnroll.coeff_one_mul'
#print axioms Unification.MidpointUnroll.coeff_two_mul'
#print axioms Unification.MidpointUnroll.PolySLP.evalScale_quad_decomp
#print axioms Unification.MidpointUnroll.productForm_of_computesWithGates_poly
#print axioms Unification.MidpointUnroll.productForm_zeitlin_of_midpointUnroll_slp
#print axioms Unification.MidpointUnroll.LinGateMat.evalAt_snoc_zero
#print axioms Unification.MidpointUnroll.pad_eval_appendMatGates
#print axioms Unification.MidpointUnroll.appendMatGates_new_vals
#print axioms Unification.MidpointUnroll.appendMatMul_spec
#print axioms Unification.MidpointUnroll.LinGateMat.evalAt_compLin
#print axioms Unification.MidpointUnroll.LinGateMat.evalAt_combo3
#print axioms Unification.MidpointUnroll.evalAt_castLen
#print axioms Unification.MidpointUnroll.midpointUnrollHalf_computesWithGates
#print axioms Unification.MidpointUnroll.isRegularAt_zero_elem
#print axioms Unification.MidpointUnroll.isRegularAt_one_elem
#print axioms Unification.MidpointUnroll.isRegularAt_algebraMap_poly
#print axioms Unification.MidpointUnroll.isRegularAt_C
#print axioms Unification.MidpointUnroll.isRegularAt_X
#print axioms Unification.MidpointUnroll.isRegularAt_add
#print axioms Unification.MidpointUnroll.isRegularAt_mul
#print axioms Unification.MidpointUnroll.isRegularAt_neg
#print axioms Unification.MidpointUnroll.evalAtHom_C
#print axioms Unification.MidpointUnroll.evalAtHom_X
#print axioms Unification.MidpointUnroll.evalAtHom_algebraMap_poly
#print axioms Unification.MidpointUnroll.polyMap_nonZeroDiv
#print axioms Unification.MidpointUnroll.ratFuncMap_algebraMap_poly
#print axioms Unification.MidpointUnroll.ratFuncMap_C
#print axioms Unification.MidpointUnroll.ratFuncMap_X
#print axioms Unification.MidpointUnroll.poly_eval_map
#print axioms Unification.MidpointUnroll.isRegularAt_ratFuncMap
#print axioms Unification.MidpointUnroll.algHom_aeval_apply
#print axioms Unification.MidpointUnroll.aeval_eq_zero_of_rankAtMost_algClosed
#print axioms Unification.MidpointUnroll.ringHom_eval₂_apply
#print axioms Unification.MidpointUnroll.eval₂_eq_zero_of_rankAtMost_algClosed
#print axioms Unification.MidpointUnroll.tensorEval_eq_zero_of_ratFunc_regularAtZero_algClosed
#print axioms Unification.MidpointUnroll.geometricBorderRankAtMost_of_ratFunc_regularAtZero
#print axioms Unification.MidpointUnroll.restrict_sum_rankOne
#print axioms Unification.MidpointUnroll.geometricBorderRankAtMost_restrict_algClosed
#print axioms Unification.MidpointUnroll.GeometricBorderRankAtMost.restrict
#print axioms Unification.MidpointUnroll.geometricBorderRank_restrict_le
#print axioms Unification.MidpointUnroll.h_degeneration_scaled_separated
#print axioms Unification.MidpointUnroll.integrator_borderRank_le
#print axioms Unification.MidpointUnroll.ratFunc_infinite
#print axioms Unification.MidpointUnroll.productForm_ratFunc_descent
#print axioms Unification.MidpointUnroll.PolySLP.eval_mapScalar
#print axioms Unification.MidpointUnroll.productForm_poly_h_jet
#print axioms Unification.MidpointUnroll.productForm_poly_constWeight_h_jet
#print axioms Unification.MidpointUnroll.tensorRank_matrixMulTensor_eq_separatedRank
#print axioms Unification.MidpointUnroll.separatedRank_pow_le_tensorRank_power
#print axioms Unification.MidpointUnroll.bini_borderRank_ge_rpow
#print axioms Unification.MidpointUnroll.integrator_borderRank_lower_bound_omega
#print axioms Unification.MidpointUnroll.midpointUnroll_cost_bounds
#print axioms Unification.MidpointUnroll.midpointUnroll_polySLP_cost_bounds
#print axioms Unification.MidpointUnroll.doubleCommTorus_midpointUnroll_lower_bound
#print axioms Unification.MidpointUnroll.oddSphere_midpointUnroll_lower_bound
#print axioms Unification.MidpointUnroll.midpointUnrollHalf_computesWithGates_nonempty
#print axioms Unification.MidpointUnroll.midpointUnroll_slpCost_exponent


