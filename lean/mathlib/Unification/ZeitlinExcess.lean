import Unification.CenteredKernel
import Unification.OmegaMoves
import Unification.ZeitlinIntegrators
import Unification.QuantumClassical.SpectralRank
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Spectral Border-Rank Excess for Commutator and Polarized Euler–Zeitlin Laws

Machine-checked corollaries connecting `Unification.OmegaMoves` and
`Unification.QuantumClassical.SpectralRank` to `Unification.QuantumClassical.CarriesWhole`:

1. **Flattening / cut-rank upper bounds (`≤ N ^ 2 - 1`):**
   - Real and general-field matrix commutator laws (`commutatorLaw`, `commutatorBilinear`)
     and streamfunction-polarized Euler–Zeitlin bracket laws (`streamPolarLaw`,
     `streamPolarBilinear`: `(X, Y) ↦ [Δ X, Y] + [Δ Y, X]`).
   - For `N ≥ 1`, scalar multiples of `1` lie in both input kernels (when `Δ 1 = 0` for the
     polarized law) and every output has vanishing matrix trace (a hyperplane of dimension
     `N ^ 2 - 1`), giving `cutSize ≤ N ^ 2 - 1`.
   - For the centered torus Laplacian `Whole.centeredLaplacian N ζ` at a primitive `N`-th
     root `ζ`, `centeredLaplacian N ζ 1 = 0` holds unconditionally.
2. **Restriction monotonicity for `RankFunctional` and `9/4` transfer:**
   - Honest spectral premises `SquareNineFourths` and `RectangularNineFourths` (with
     `RectangularNineFourths φ → SquareNineFourths φ` proved by diagonal specialization).
   - Cyclic symmetrization `cyclicMean φ : RankFunctional F` and the 3-fold cyclic
     tensor-product identity `T_{p,n,q} ⊗ T_{n,q,p} ⊗ T_{q,p,n} ≃ T_{p*n*q}`, proving
     `(p * n * q) ^ (3 / 4) ≤ (cyclicMean φ).value (matrixMulTensor p n q)` directly from
     `SquareNineFourths φ`.
   - Transfer along `OmegaMoves.matrixMul_restricts_commutator` (`p = N / 2`, `q = N - N / 2`)
     and `OmegaMoves.matrixMul_restricts_streamPolar` (`m = N / 2` for any `Whole.SideLift`).
3. **Exact finite-threshold inequalities and `CarriesWhole` theorems:**
   - Raw commutator (`N ≥ 64` from `SquareNineFourths`): `(N ^ 2 - 1) ^ 4 < (p * N * q) ^ 3`
     and `commutatorLaw_carriesWhole_of_ge_64`.
   - Sharpened rectangular benchmark (`57 ≤ N ≤ 63`): rational Taylor enclosures of `Real.log`
     proving `Real.log (N ^ 2 - 1) + 9 / 10000 < rectBenchmark (Real.log N) (Real.log (N - N / 2)) (Real.log (N / 2))`,
     yielding `commutatorLaw_carriesWhole_of_ge_57` under `RectangularNineFourths`.
   - Streamfunction-polarized and vorticity-polarized Euler–Zeitlin (`N ≥ 512` even,
     `N ≥ 521` odd): `(N ^ 2 - 1 : ℝ) < ((N / 2 : ℕ) : ℝ) ^ (9 / 4)`, `streamPolarLaw_carriesWhole`,
     real double-commutator torus `CarriesWhole` (`doubleCommRealTorus_streamPolarLaw_carriesWhole`
     across all parities including `4 ∣ N`), and complex centered-torus and double-commutator-torus
     spectral / asymptotic / geometric border-rank excess.
   - Small-`N` exact controls (`N = 1`): `commutatorLaw 1 = 0`, `streamPolarLaw Δ = 0` at
     `N = 1`, and `¬ CarriesWhole (commutatorLaw 1)`.
-/

namespace Unification.ZeitlinExcess

open Matrix Module LinearMap Whole
open Unification.QuantumClassical
open Unification.QuantumClassical.Spectral
open scoped BigOperators NNReal

noncomputable section

/-! ## Comparison of the two torus Laplacian symbols -/

section SymbolComparison

open Real

/-- For a frequency of magnitude at most half the period, the squared sine symbol,
scaled by the mesh spacing, lies between `4 / π² * x²` and `x²`. -/
private theorem sineSymbol_bounds {n x : ℝ} (hn : 0 < n) (hx : |x| ≤ n / 2) :
    4 / π ^ 2 * x ^ 2 ≤ (n / (2 * π)) ^ 2 * (4 * sin (π * x / n) ^ 2) ∧
    (n / (2 * π)) ^ 2 * (4 * sin (π * x / n) ^ 2) ≤ x ^ 2 := by
  let t := π * x / n
  have ht : |t| ≤ π / 2 := by
    rw [abs_div, abs_mul, abs_of_pos pi_pos, abs_of_pos hn, div_le_iff₀ hn]
    linarith [mul_le_mul_of_nonneg_left hx pi_pos.le]
  have hsin : sin |t| ^ 2 = sin t ^ 2 := by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]
    · simp [abs_of_nonpos h]
  have hlo := pow_le_pow_left₀ (by positivity : 0 ≤ 2 / π * |t|)
    (mul_le_sin (abs_nonneg t) ht) 2
  rw [mul_pow, sq_abs, hsin] at hlo
  have hhi := (sin_sq_le_sq (x := t))
  have hscale : 0 ≤ (n / π) ^ 2 := sq_nonneg _
  constructor
  · convert mul_le_mul_of_nonneg_left hlo hscale using 1 <;> dsimp [t] <;>
      field_simp <;> ring
  · convert mul_le_mul_of_nonneg_left hhi hscale using 1 <;> dsimp [t] <;>
      field_simp; ring

/-- The real part of a phase's symmetric second difference is four times the squared
sine of its half-angle. -/
private theorem phaseDifference_re (t : ℝ) :
    let z := Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I)
    (2 - z - z⁻¹).re = 4 * sin t ^ 2 := by
  dsimp only
  rw [← Complex.exp_neg, ← neg_mul, ← Complex.ofReal_neg]
  simp only [Complex.sub_re, Complex.re_ofNat, Complex.exp_ofReal_mul_I_re, cos_neg,
    sin_sq_eq_half_sub]
  ring

/-- At the standard root, each rescaled double-commutator eigenvalue lies between
`4 / π²` times the centered eigenvalue and the centered eigenvalue. -/
theorem doubleCommSymbol_centered_bounds {N : ℕ} [NeZero N] (k d : Fin N) :
    let ζ := Complex.exp (2 * π * Complex.I / N)
    let C := (CenteredKernel.centeredSymbol k d).re
    let D := ((N : ℝ) / (2 * π)) ^ 2 * (ZeitlinIntegrators.doubleCommSymbol N ζ k d).re
    4 / π ^ 2 * C ≤ D ∧ D ≤ C := by
  let a : ℝ := k.val - ((N / 2 : ℕ) : ℝ)
  let b : ℝ := (ZMod.finEquiv N d).valMinAbs
  let angle (x : ℝ) := π * x / N
  let ζ := Complex.exp (2 * π * Complex.I / N)
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have phase (j : ℕ) : ζ ^ j = Complex.exp (((2 * angle j : ℝ) : ℂ) * Complex.I) := by
    dsimp [ζ, angle]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have row : ζ ^ k.val / ζ ^ (N / 2) =
      Complex.exp (((2 * angle a : ℝ) : ℂ) * Complex.I) := by
    rw [phase, phase, ← Complex.exp_sub]
    congr 1
    dsimp [a, angle]
    push_cast
    ring
  have hd : (ZMod.finEquiv N d).val = d.val := by
    cases N with
    | zero => exact Fin.elim0 d
    | succ n => rfl
  have diag : sin (angle (d.val : ℝ)) ^ 2 = sin (angle b) ^ 2 := by
    dsimp only [b]
    rw [ZMod.valMinAbs_def_pos, hd]
    split_ifs
    · simp
    · push_cast
      have he : angle ((d.val : ℝ) - N) = angle d.val - π := by
        dsimp [angle]
        field_simp
      rw [he, sin_sub_pi, neg_sq]
  have symbol : (ZeitlinIntegrators.doubleCommSymbol N ζ k d).re =
      4 * sin (angle a) ^ 2 + 4 * sin (angle b) ^ 2 := by
    simp only [ZeitlinIntegrators.doubleCommSymbol, row, phase d.val, Complex.add_re,
      phaseDifference_re, diag]
  have centered : (CenteredKernel.centeredSymbol k d).re = a ^ 2 + b ^ 2 := by
    dsimp [CenteredKernel.centeredSymbol, a, b]
    norm_cast
  have ha : |a| ≤ (N : ℝ) / 2 := by
    apply abs_le.mpr
    have h₁ : 2 * (N / 2) ≤ N := by omega
    have h₂ : 2 * k.val ≤ N + 2 * (N / 2) := by have := k.isLt; omega
    dsimp [a]
    constructor <;> linarith [show (2 : ℝ) * ↑(N / 2) ≤ N by exact_mod_cast h₁,
      show (2 : ℝ) * k.val ≤ N + 2 * ↑(N / 2) by exact_mod_cast h₂,
      Nat.cast_nonneg (α := ℝ) k.val]
  have hb : |b| ≤ (N : ℝ) / 2 := by
    have hh := (ZMod.finEquiv N d).valMinAbs_mem_Ioc
    obtain ⟨hl, hu⟩ := hh
    dsimp [b]
    apply abs_le.mpr
    have hl' : -(N : ℝ) < ((ZMod.finEquiv N d).valMinAbs : ℝ) * 2 := by exact_mod_cast hl
    have hu' : ((ZMod.finEquiv N d).valMinAbs : ℝ) * 2 ≤ N := by exact_mod_cast hu
    constructor <;> linarith
  obtain ⟨la, ua⟩ := sineSymbol_bounds hn ha
  obtain ⟨lb, ub⟩ := sineSymbol_bounds hn hb
  dsimp only
  rw [centered, symbol]
  dsimp only [angle]
  constructor <;> linarith

/-- At any primitive root the double-commutator and centered symbols vanish at exactly
the same modes. -/
theorem doubleCommSymbol_eq_zero_iff_centeredSymbol_eq_zero {N : ℕ} [NeZero N] {ζ : ℂ}
    (hz : IsPrimitiveRoot ζ N) (k d : Fin N) :
    ZeitlinIntegrators.doubleCommSymbol N ζ k d = 0 ↔ CenteredKernel.centeredSymbol k d = 0 :=
  (ZeitlinIntegrators.doubleCommSymbol_eq_zero hz k d).trans
    (CenteredKernel.centeredSymbol_eq_zero k d).symm

end SymbolComparison

/-! ## 1. Commutator and Streamfunction-Polarized Laws & Cut-Rank Bounds -/

section LawsAndCuts

/-- Linear equivalence between flattened coordinate vectors `Fin N × Fin N → ℝ` and
`N × N` real matrices `Square N ℝ`. -/
def vecToMatEquiv (N : ℕ) : (Fin N × Fin N → ℝ) ≃ₗ[ℝ] Square N ℝ where
  toFun := vecToMat
  invFun := matToVec
  left_inv := matToVec_vecToMat
  right_inv := vecToMat_matToVec
  map_add' _ _ := by ext i j; rfl
  map_smul' _ _ := by ext i j; rfl

/-- Standard coordinate basis vectors on `Fin N × Fin N → ℝ` correspond to matrix units
`Matrix.single` under `vecToMat`. -/
theorem vecToMat_single {N : ℕ} (i j : Fin N) (c : ℝ) :
    vecToMat (Pi.single (i, j) c) = Matrix.single i j c := by
  ext a b
  by_cases h : a = i ∧ b = j
  · rcases h with ⟨rfl, rfl⟩
    simp [vecToMat, Matrix.single]
  · have hne : (a, b) ≠ (i, j) := fun hab => h ⟨congrArg Prod.fst hab, congrArg Prod.snd hab⟩
    have hsingle : Matrix.single i j c a b = 0 := by
      simp only [Matrix.single, of_apply]
      split_ifs with hab
      · exact absurd ⟨hab.1.symm, hab.2.symm⟩ h
      · rfl
    rw [vecToMat_apply, Pi.single_eq_of_ne hne, hsingle]

/-- Matrix units `Matrix.single` flatten to standard basis vectors `Pi.single`. -/
theorem matToVec_single {N : ℕ} (i j : Fin N) (c : ℝ) :
    matToVec (Matrix.single i j c) = Pi.single (i, j) c := by
  rw [← vecToMat_single, matToVec_vecToMat]

/-- Matrix commutator `(A, B) ↦ A * B - B * A` over any commutative ring `K`. -/
def commutatorBilinear (K : Type*) [CommRing K] (N : ℕ) :
    Square N K →ₗ[K] Square N K →ₗ[K] Square N K :=
  LinearMap.mul K (Square N K) - (LinearMap.mul K (Square N K)).flip

@[simp] theorem commutatorBilinear_apply {K : Type*} [CommRing K] (N : ℕ) (A B : Square N K) :
    commutatorBilinear K N A B = A * B - B * A := rfl

/-- Streamfunction-polarized Euler–Zeitlin bilinear bracket
`(X, Y) ↦ [Δ X, Y] + [Δ Y, X]` over any commutative ring `K`. -/
def streamPolarBilinear {K : Type*} [CommRing K] {N : ℕ}
    (Δ : Square N K →ₗ[K] Square N K) :
    Square N K →ₗ[K] Square N K →ₗ[K] Square N K :=
  (commutatorBilinear K N).comp Δ + ((commutatorBilinear K N).comp Δ).flip

@[simp] theorem streamPolarBilinear_apply {K : Type*} [CommRing K] {N : ℕ}
    (Δ : Square N K →ₗ[K] Square N K) (X Y : Square N K) :
    streamPolarBilinear Δ X Y = (Δ X * Y - Y * Δ X) + (Δ Y * X - X * Δ Y) := rfl

/-- Transport a real matrix bilinear map `Square N ℝ →ₗ[ℝ] Square N ℝ →ₗ[ℝ] Square N ℝ`
to a `QuantumClassical.BilinearLaw (Fin N × Fin N)`. -/
def matrixToBilinearLaw {N : ℕ}
    (B : Square N ℝ →ₗ[ℝ] Square N ℝ →ₗ[ℝ] Square N ℝ) :
    BilinearLaw (Fin N × Fin N) :=
  LinearMap.compr₂
    ((B.comp (vecToMatEquiv N).toLinearMap).compl₂ (vecToMatEquiv N).toLinearMap)
    (vecToMatEquiv N).symm.toLinearMap

/-- Real matrix commutator as a `QuantumClassical.BilinearLaw` on `Fin N × Fin N`. -/
def commutatorLaw (N : ℕ) : BilinearLaw (Fin N × Fin N) :=
  matrixToBilinearLaw (commutatorBilinear ℝ N)

/-- Real streamfunction-polarized Euler–Zeitlin bracket `(X, Y) ↦ [Δ X, Y] + [Δ Y, X]`
as a `QuantumClassical.BilinearLaw` on `Fin N × Fin N`. -/
def streamPolarLaw {N : ℕ} (Δ : Square N ℝ →ₗ[ℝ] Square N ℝ) :
    BilinearLaw (Fin N × Fin N) :=
  matrixToBilinearLaw (streamPolarBilinear Δ)

@[simp] theorem commutatorLaw_matToVec (N : ℕ) (A B : Square N ℝ) :
    commutatorLaw N (matToVec A) (matToVec B) = matToVec (A * B - B * A) := rfl

@[simp] theorem streamPolarLaw_matToVec {N : ℕ} (Δ : Square N ℝ →ₗ[ℝ] Square N ℝ)
    (X Y : Square N ℝ) :
    streamPolarLaw Δ (matToVec X) (matToVec Y) =
      matToVec ((Δ X * Y - Y * Δ X) + (Δ Y * X - X * Δ Y)) := rfl

/-- Scalar multiples of the identity vanish in the first input of `[A, B]`. -/
theorem commutatorBilinear_scalar_left {K : Type*} [CommRing K] (N : ℕ) (c : K) (B : Square N K) :
    commutatorBilinear K N (c • (1 : Square N K)) B = 0 := by
  simp [commutatorBilinear]

/-- Scalar multiples of the identity vanish in the second input of `[A, B]`. -/
theorem commutatorBilinear_scalar_right {K : Type*} [CommRing K] (N : ℕ) (A : Square N K) (c : K) :
    commutatorBilinear K N A (c • (1 : Square N K)) = 0 := by
  simp [commutatorBilinear]

/-- When `Δ 1 = 0`, scalar multiples of `1` vanish in the first input of `[Δ X, Y] + [Δ Y, X]`. -/
theorem streamPolarBilinear_scalar_left {K : Type*} [CommRing K] {N : ℕ}
    (Δ : Square N K →ₗ[K] Square N K) (hΔ : Δ 1 = 0) (c : K) (Y : Square N K) :
    streamPolarBilinear Δ (c • (1 : Square N K)) Y = 0 := by
  simp [streamPolarBilinear, hΔ]

/-- When `Δ 1 = 0`, scalar multiples of `1` vanish in the second input of `[Δ X, Y] + [Δ Y, X]`. -/
theorem streamPolarBilinear_scalar_right {K : Type*} [CommRing K] {N : ℕ}
    (Δ : Square N K →ₗ[K] Square N K) (hΔ : Δ 1 = 0) (X : Square N K) (c : K) :
    streamPolarBilinear Δ X (c • (1 : Square N K)) = 0 := by
  simp [streamPolarBilinear, hΔ]

/-- Every matrix commutator has trace zero. -/
theorem trace_commutatorBilinear {K : Type*} [CommRing K] {N : ℕ} (A B : Square N K) :
    Matrix.trace (commutatorBilinear K N A B) = 0 := by
  change Matrix.trace (A * B - B * A) = 0
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- Every output of the streamfunction-polarized bracket has trace zero. -/
theorem trace_streamPolarBilinear {K : Type*} [CommRing K] {N : ℕ}
    (Δ : Square N K →ₗ[K] Square N K) (X Y : Square N K) :
    Matrix.trace (streamPolarBilinear Δ X Y) = 0 := by
  change Matrix.trace ((Δ X * Y - Y * Δ X) + (Δ Y * X - X * Δ Y)) = 0
  rw [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_mul_comm (Δ X) Y, Matrix.trace_mul_comm (Δ Y) X, sub_self, sub_self, add_zero]

/-- For `N ≥ 1`, the traceless hyperplane `ker (Matrix.traceLinearMap (Fin N) K K)` has
dimension `N ^ 2 - 1`. -/
theorem finrank_ker_traceLinearMap {K : Type*} [Field K] {N : ℕ} (hN : 1 ≤ N) :
    Module.finrank K (LinearMap.ker (Matrix.traceLinearMap (Fin N) K K)) = N ^ 2 - 1 := by
  let i₀ : Fin N := ⟨0, by omega⟩
  have hsurj : Function.Surjective (Matrix.traceLinearMap (Fin N) K K) := by
    intro c
    refine ⟨Matrix.single i₀ i₀ c, ?_⟩
    simp [Matrix.traceLinearMap_apply, Matrix.trace, Matrix.diag, Matrix.single]
  have hrk := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin N) K K)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    Module.finrank_matrix, Module.finrank_self, Fintype.card_fin] at hrk
  have hsq : N * N * 1 = N ^ 2 := by ring
  omega

/-- General flattening-rank bound over any field `K`: if `1 ∈ ker μ`, `1 ∈ ker μ.flip`, and
every output of `μ : Square N K →ₗ[K] Square N K →ₗ[K] Square N K` has trace zero, then all
three flattening ranks (`flattening₁`, `flattening₂`, `flattening₃`) are at most `N ^ 2 - 1`
for `N ≥ 1`. -/
theorem flattening_ranks_le_sq_sub_one {K : Type*} [Field K] {N : ℕ} (hN : 1 ≤ N)
    (μ : Square N K →ₗ[K] Square N K →ₗ[K] Square N K)
    (h1L : μ 1 = 0) (h1R : ∀ A, μ A 1 = 0)
    (htr : ∀ A B, Matrix.trace (μ A B) = 0) :
    Module.finrank K (LinearMap.range (Whole.flattening₁ μ)) ≤ N ^ 2 - 1 ∧
    Module.finrank K (LinearMap.range (Whole.flattening₂ μ)) ≤ N ^ 2 - 1 ∧
    Module.finrank K (LinearMap.range (Whole.flattening₃ μ)) ≤ N ^ 2 - 1 := by
  let i₀ : Fin N := ⟨0, by omega⟩
  have hdim : Module.finrank K (Square N K) = N ^ 2 := by
    rw [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin]
    ring
  have hone_ne : (1 : Square N K) ≠ 0 := by
    intro h0
    have := congrFun (congrFun h0 i₀) i₀
    simp at this
  have hker1 : 1 ≤ Module.finrank K (LinearMap.ker (Whole.flattening₁ μ)) := by
    have hle : (K ∙ (1 : Square N K)) ≤ LinearMap.ker (Whole.flattening₁ μ) := by
      rw [_root_.Submodule.span_singleton_le_iff_mem]
      exact h1L
    simpa [finrank_span_singleton hone_ne] using Submodule.finrank_mono hle
  have hker2 : 1 ≤ Module.finrank K (LinearMap.ker (Whole.flattening₂ μ)) := by
    have hle : (K ∙ (1 : Square N K)) ≤ LinearMap.ker (Whole.flattening₂ μ) := by
      rw [_root_.Submodule.span_singleton_le_iff_mem]
      refine LinearMap.ext fun A => ?_
      exact h1R A
    simpa [finrank_span_singleton hone_ne] using Submodule.finrank_mono hle
  -- Third flattening factors through Dual K of the (N^2 - 1)-dimensional traceless hyperplane H
  let H := LinearMap.ker (Matrix.traceLinearMap (Fin N) K K)
  let res : Module.Dual K (Square N K) →ₗ[K] Module.Dual K H :=
    { toFun := fun φ => φ.domRestrict H
      map_add' := fun _ _ => LinearMap.ext fun _ => rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
  let lift₃ : Module.Dual K H →ₗ[K] (Square N K →ₗ[K] Module.Dual K (Square N K)) :=
    { toFun := fun ψ =>
        { toFun := fun A =>
            { toFun := fun B => ψ ⟨μ A B, htr A B⟩
              map_add' := fun B₁ B₂ => by
                have heq : (⟨μ A (B₁ + B₂), htr A (B₁ + B₂)⟩ : H) =
                    ⟨μ A B₁, htr A B₁⟩ + ⟨μ A B₂, htr A B₂⟩ := by
                  ext i j
                  simp [map_add]
                rw [heq, map_add]
              map_smul' := fun c B => by
                have heq : (⟨μ A (c • B), htr A (c • B)⟩ : H) = c • ⟨μ A B, htr A B⟩ := by
                  ext i j
                  simp [map_smul]
                rw [heq, map_smul]
                rfl }
          map_add' := fun A₁ A₂ => LinearMap.ext fun B => by
            change ψ ⟨μ (A₁ + A₂) B, _⟩ = ψ ⟨μ A₁ B, _⟩ + ψ ⟨μ A₂ B, _⟩
            have heq : (⟨μ (A₁ + A₂) B, htr (A₁ + A₂) B⟩ : H) =
                ⟨μ A₁ B, htr A₁ B⟩ + ⟨μ A₂ B, htr A₂ B⟩ := by
              ext i j
              simp [map_add]
            rw [heq, map_add]
          map_smul' := fun c A => LinearMap.ext fun B => by
            change ψ ⟨μ (c • A) B, _⟩ = c • ψ ⟨μ A B, _⟩
            have heq : (⟨μ (c • A) B, htr (c • A) B⟩ : H) = c • ⟨μ A B, htr A B⟩ := by
              ext i j
              simp [map_smul]
            rw [heq, map_smul] }
      map_add' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => rfl }
  have hfac : Whole.flattening₃ μ = lift₃.comp res :=
    LinearMap.ext fun _ => LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
  have hrk3 : Module.finrank K (LinearMap.range (Whole.flattening₃ μ)) ≤ N ^ 2 - 1 := by
    rw [hfac]
    calc
      Module.finrank K (LinearMap.range (lift₃.comp res))
        ≤ Module.finrank K (LinearMap.range lift₃) :=
          Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
      _ ≤ Module.finrank K (Module.Dual K H) := LinearMap.finrank_range_le _
      _ = Module.finrank K H := Subspace.dual_finrank_eq
      _ = N ^ 2 - 1 := finrank_ker_traceLinearMap hN
  have hr1 := LinearMap.finrank_range_add_finrank_ker (Whole.flattening₁ μ)
  have hr2 := LinearMap.finrank_range_add_finrank_ker (Whole.flattening₂ μ)
  rw [hdim] at hr1 hr2
  exact ⟨by omega, by omega, hrk3⟩

/-- General `cutSize` upper bound `≤ N ^ 2 - 1` for a real bilinear law on `Fin N × Fin N`
whose input kernels both contain `matToVec 1` and whose outputs have trace zero. -/
theorem cutSize_le_sq_sub_one {N : ℕ} (hN : 1 ≤ N) (μ : BilinearLaw (Fin N × Fin N))
    (h1L : μ (matToVec 1) = 0) (h1R : ∀ x, μ x (matToVec 1) = 0)
    (htr : ∀ x y, Matrix.trace (vecToMat (μ x y)) = 0) :
    cutSize μ ≤ N ^ 2 - 1 := by
  let i₀ : Fin N := ⟨0, by omega⟩
  have hdim : Module.finrank ℝ (Fin N × Fin N → ℝ) = N ^ 2 := by
    rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin]
    ring
  have hone_ne : (matToVec (1 : Square N ℝ)) ≠ 0 := by
    intro h0
    have := congrFun h0 (i₀, i₀)
    simp [matToVec] at this
  have hker1 : 1 ≤ Module.finrank ℝ (LinearMap.ker (Whole.flattening₁ μ)) := by
    have hle : (ℝ ∙ matToVec (1 : Square N ℝ)) ≤ LinearMap.ker (Whole.flattening₁ μ) := by
      rw [_root_.Submodule.span_singleton_le_iff_mem]
      exact h1L
    simpa [finrank_span_singleton hone_ne] using Submodule.finrank_mono hle
  have hker2 : 1 ≤ Module.finrank ℝ (LinearMap.ker (Whole.flattening₂ μ)) := by
    have hle : (ℝ ∙ matToVec (1 : Square N ℝ)) ≤ LinearMap.ker (Whole.flattening₂ μ) := by
      rw [_root_.Submodule.span_singleton_le_iff_mem]
      refine LinearMap.ext fun x => ?_
      exact h1R x
    simpa [finrank_span_singleton hone_ne] using Submodule.finrank_mono hle
  let H := LinearMap.ker (Matrix.traceLinearMap (Fin N) ℝ ℝ)
  let res : Module.Dual ℝ (Fin N × Fin N → ℝ) →ₗ[ℝ] Module.Dual ℝ H :=
    { toFun := fun φ => (φ.comp (vecToMatEquiv N).symm.toLinearMap).domRestrict H
      map_add' := fun _ _ => LinearMap.ext fun _ => rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
  let lift₃ : Module.Dual ℝ H →ₗ[ℝ]
      ((Fin N × Fin N → ℝ) →ₗ[ℝ] Module.Dual ℝ (Fin N × Fin N → ℝ)) :=
    { toFun := fun ψ =>
        { toFun := fun x =>
            { toFun := fun y => ψ ⟨vecToMat (μ x y), htr x y⟩
              map_add' := fun y₁ y₂ => by
                have heq : (⟨vecToMat (μ x (y₁ + y₂)), htr x (y₁ + y₂)⟩ : H) =
                    ⟨vecToMat (μ x y₁), htr x y₁⟩ + ⟨vecToMat (μ x y₂), htr x y₂⟩ := by
                  ext i j
                  simp [map_add]
                rw [heq, map_add]
              map_smul' := fun c y => by
                have heq : (⟨vecToMat (μ x (c • y)), htr x (c • y)⟩ : H) =
                    c • ⟨vecToMat (μ x y), htr x y⟩ := by
                  ext i j
                  simp [map_smul]
                rw [heq, map_smul]
                rfl }
          map_add' := fun x₁ x₂ => LinearMap.ext fun y => by
            change ψ ⟨vecToMat (μ (x₁ + x₂) y), _⟩ =
              ψ ⟨vecToMat (μ x₁ y), _⟩ + ψ ⟨vecToMat (μ x₂ y), _⟩
            have heq : (⟨vecToMat (μ (x₁ + x₂) y), htr (x₁ + x₂) y⟩ : H) =
                ⟨vecToMat (μ x₁ y), htr x₁ y⟩ + ⟨vecToMat (μ x₂ y), htr x₂ y⟩ := by
              ext i j
              simp [map_add]
            rw [heq, map_add]
          map_smul' := fun c x => LinearMap.ext fun y => by
            change ψ ⟨vecToMat (μ (c • x) y), _⟩ = c • ψ ⟨vecToMat (μ x y), _⟩
            have heq : (⟨vecToMat (μ (c • x) y), htr (c • x) y⟩ : H) =
                c • ⟨vecToMat (μ x y), htr x y⟩ := by
              ext i j
              simp [map_smul]
            rw [heq, map_smul] }
      map_add' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => rfl }
  have hfac : Whole.flattening₃ μ = lift₃.comp res := by
    refine LinearMap.ext fun φ => LinearMap.ext fun x => LinearMap.ext fun y => ?_
    change φ (μ x y) = φ (matToVec (vecToMat (μ x y)))
    rw [matToVec_vecToMat]
  have hc3 : cutSize₃ μ ≤ N ^ 2 - 1 := by
    unfold cutSize₃
    rw [hfac]
    calc
      Module.finrank ℝ (LinearMap.range (lift₃.comp res))
        ≤ Module.finrank ℝ (LinearMap.range lift₃) :=
          Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
      _ ≤ Module.finrank ℝ (Module.Dual ℝ H) := LinearMap.finrank_range_le _
      _ = Module.finrank ℝ H := Subspace.dual_finrank_eq
      _ = N ^ 2 - 1 := finrank_ker_traceLinearMap hN
  have hr1 := LinearMap.finrank_range_add_finrank_ker (Whole.flattening₁ μ)
  have hr2 := LinearMap.finrank_range_add_finrank_ker (Whole.flattening₂ μ)
  rw [hdim] at hr1 hr2
  have hc1 : cutSize₁ μ ≤ N ^ 2 - 1 := by unfold cutSize₁; omega
  have hc2 : cutSize₂ μ ≤ N ^ 2 - 1 := by unfold cutSize₂; omega
  exact max_le hc1 (max_le hc2 hc3)

/-- Both input kernels of `commutatorLaw N` contain scalar multiples of `1`, and every
output is traceless. -/
theorem commutatorLaw_scalar_and_trace (N : ℕ) :
    (ℝ ∙ matToVec (1 : Square N ℝ)) ≤ LinearMap.ker (Whole.flattening₁ (commutatorLaw N)) ∧
    (ℝ ∙ matToVec (1 : Square N ℝ)) ≤ LinearMap.ker (Whole.flattening₂ (commutatorLaw N)) ∧
    ∀ x y, Matrix.trace (vecToMat (commutatorLaw N x y)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [_root_.Submodule.span_singleton_le_iff_mem]
    refine LinearMap.ext fun y => funext fun p => ?_
    change matToVec (commutatorBilinear ℝ N 1 (vecToMat y)) p = 0
    have h0 : commutatorBilinear ℝ N 1 (vecToMat y) = 0 := by
      simp
    rw [h0]
    rfl
  · rw [_root_.Submodule.span_singleton_le_iff_mem]
    refine LinearMap.ext fun x => funext fun p => ?_
    change matToVec (commutatorBilinear ℝ N (vecToMat x) 1) p = 0
    have h0 : commutatorBilinear ℝ N (vecToMat x) 1 = 0 := by
      simp
    rw [h0]
    rfl
  · intro x y
    change Matrix.trace (vecToMat (matToVec (commutatorBilinear ℝ N (vecToMat x) (vecToMat y)))) = 0
    rw [vecToMat_matToVec]
    exact trace_commutatorBilinear (vecToMat x) (vecToMat y)

/-- When `Δ 1 = 0`, both input kernels of `streamPolarLaw Δ` contain scalar multiples of `1`,
and every output is traceless. -/
theorem streamPolarLaw_scalar_and_trace {N : ℕ} (Δ : Square N ℝ →ₗ[ℝ] Square N ℝ)
    (hΔ : Δ 1 = 0) :
    (ℝ ∙ matToVec (1 : Square N ℝ)) ≤ LinearMap.ker (Whole.flattening₁ (streamPolarLaw Δ)) ∧
    (ℝ ∙ matToVec (1 : Square N ℝ)) ≤ LinearMap.ker (Whole.flattening₂ (streamPolarLaw Δ)) ∧
    ∀ x y, Matrix.trace (vecToMat (streamPolarLaw Δ x y)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [_root_.Submodule.span_singleton_le_iff_mem]
    refine LinearMap.ext fun y => funext fun p => ?_
    change matToVec (streamPolarBilinear Δ 1 (vecToMat y)) p = 0
    have h0 : streamPolarBilinear Δ 1 (vecToMat y) = 0 := by
      simpa using streamPolarBilinear_scalar_left Δ hΔ (1 : ℝ) (vecToMat y)
    rw [h0]
    rfl
  · rw [_root_.Submodule.span_singleton_le_iff_mem]
    refine LinearMap.ext fun x => funext fun p => ?_
    change matToVec (streamPolarBilinear Δ (vecToMat x) 1) p = 0
    have h0 : streamPolarBilinear Δ (vecToMat x) 1 = 0 := by
      simpa using streamPolarBilinear_scalar_right Δ hΔ (vecToMat x) (1 : ℝ)
    rw [h0]
    rfl
  · intro x y
    change Matrix.trace (vecToMat (matToVec (streamPolarBilinear Δ (vecToMat x) (vecToMat y)))) = 0
    rw [vecToMat_matToVec]
    exact trace_streamPolarBilinear Δ (vecToMat x) (vecToMat y)

/-- For `N ≥ 1`, `cutSize (commutatorLaw N) ≤ N ^ 2 - 1`. -/
theorem commutatorLaw_cutSize_le {N : ℕ} (hN : 1 ≤ N) :
    cutSize (commutatorLaw N) ≤ N ^ 2 - 1 := by
  obtain ⟨h1, h2, htr⟩ := commutatorLaw_scalar_and_trace N
  apply cutSize_le_sq_sub_one hN _ (h1 (Submodule.mem_span_singleton_self _)) _ htr
  intro x
  exact LinearMap.congr_fun (h2 (Submodule.mem_span_singleton_self _)) x

/-- For `N ≥ 1` and `Δ 1 = 0`, `cutSize (streamPolarLaw Δ) ≤ N ^ 2 - 1`. -/
theorem streamPolarLaw_cutSize_le {N : ℕ} (hN : 1 ≤ N)
    (Δ : Square N ℝ →ₗ[ℝ] Square N ℝ) (hΔ : Δ 1 = 0) :
    cutSize (streamPolarLaw Δ) ≤ N ^ 2 - 1 := by
  obtain ⟨h1, h2, htr⟩ := streamPolarLaw_scalar_and_trace Δ hΔ
  apply cutSize_le_sq_sub_one hN _ (h1 (Submodule.mem_span_singleton_self _)) _ htr
  intro x
  exact LinearMap.congr_fun (h2 (Submodule.mem_span_singleton_self _)) x

/-- Over any field `K` and `N ≥ 1`, all three flattening ranks of `commutatorBilinear K N`
are at most `N ^ 2 - 1`. -/
theorem commutatorBilinear_flattening_ranks_le {K : Type*} [Field K] {N : ℕ} (hN : 1 ≤ N) :
    Module.finrank K (LinearMap.range (Whole.flattening₁ (commutatorBilinear K N))) ≤ N ^ 2 - 1 ∧
    Module.finrank K (LinearMap.range (Whole.flattening₂ (commutatorBilinear K N))) ≤ N ^ 2 - 1 ∧
    Module.finrank K (LinearMap.range (Whole.flattening₃ (commutatorBilinear K N))) ≤ N ^ 2 - 1 := by
  refine flattening_ranks_le_sq_sub_one hN (commutatorBilinear K N) ?_ ?_
    (fun A B => trace_commutatorBilinear A B)
  · refine LinearMap.ext fun B => ?_
    simp
  · intro A
    simp

/-- Over any field `K`, `N ≥ 1`, and `Δ 1 = 0`, all three flattening ranks of
`streamPolarBilinear Δ` are at most `N ^ 2 - 1`. -/
theorem streamPolarBilinear_flattening_ranks_le {K : Type*} [Field K] {N : ℕ} (hN : 1 ≤ N)
    (Δ : Square N K →ₗ[K] Square N K) (hΔ : Δ 1 = 0) :
    Module.finrank K (LinearMap.range (Whole.flattening₁ (streamPolarBilinear Δ))) ≤ N ^ 2 - 1 ∧
    Module.finrank K (LinearMap.range (Whole.flattening₂ (streamPolarBilinear Δ))) ≤ N ^ 2 - 1 ∧
    Module.finrank K (LinearMap.range (Whole.flattening₃ (streamPolarBilinear Δ))) ≤ N ^ 2 - 1 := by
  refine flattening_ranks_le_sq_sub_one hN (streamPolarBilinear Δ) ?_ ?_
    (fun X Y => trace_streamPolarBilinear Δ X Y)
  · refine LinearMap.ext fun Y => ?_
    simpa using streamPolarBilinear_scalar_left Δ hΔ (1 : K) Y
  · intro X
    simpa using streamPolarBilinear_scalar_right Δ hΔ X (1 : K)

private theorem sum_zpow_fin_eq_zero_of_not_dvd {N : ℕ} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ N) {d : ℤ} (hd : ¬ (N : ℤ) ∣ d) :
    (∑ l : Fin N, (ζ ^ d) ^ l.val) = 0 := by
  have hne : ζ ^ d ≠ 1 := fun h => hd ((hζ.zpow_eq_one_iff_dvd d).mp h)
  have hp : (ζ ^ d) ^ N = 1 := by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast,
      hζ.pow_eq_one, _root_.one_zpow]
  rw [Fin.sum_univ_eq_sum_range]
  exact (mul_eq_zero.mp (by rw [geom_sum_mul, hp, sub_self])).resolve_right (sub_ne_zero.mpr hne)

/-- Zeitlin's centered torus Laplacian `Whole.centeredLaplacian N ζ` annihilates the identity
matrix `1` at any primitive `N`-th root of unity `ζ`. -/
theorem centeredLaplacian_one_eq_zero {N : ℕ} [NeZero N] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ N) :
    Whole.centeredLaplacian N ζ 1 = 0 := by
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hζ₀ : ζ ≠ 0 := hζ.ne_zero (NeZero.ne N)
  ext i j
  simp only [Whole.centeredLaplacian, LinearMap.coe_mk, AddHom.coe_mk, of_apply, Matrix.zero_apply]
  by_cases hij : i = j
  · subst hij
    have h1 (l : Fin N) : (1 : Square N ℂ) l (l - (i - i)) = 1 := by
      rw [sub_self, sub_zero, Matrix.one_apply_eq]
    have hb : ((ZMod.finEquiv N (i - i)).valMinAbs : ℂ) = 0 := by simp
    simp_rw [h1, mul_one, hb]
    unfold Whole.centeredKernel
    simp_rw [zero_pow (by decide : 2 ≠ 0), add_zero]
    have hterm (l : Fin N) :
        ((ζ ^ i.val / ζ ^ l.val) ^ (N / 2))⁻¹ / (N : ℂ) *
            ∑ k ∈ Finset.range N, ((k : ℂ) - (N / 2 : ℕ)) ^ 2 * (ζ ^ i.val / ζ ^ l.val) ^ k =
          ∑ k ∈ Finset.range N,
            (((N : ℂ)⁻¹ * ((k : ℂ) - (N / 2 : ℕ)) ^ 2 *
              ζ ^ (((k : ℤ) - (N / 2 : ℕ)) * (i.val : ℤ))) *
              (ζ ^ (((N / 2 : ℕ) : ℤ) - (k : ℤ))) ^ l.val) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hx : ζ ^ i.val / ζ ^ l.val = ζ ^ ((i.val : ℤ) - (l.val : ℤ)) := by
        rw [div_eq_mul_inv, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_neg, ← zpow_add₀ hζ₀,
          sub_eq_add_neg]
      have hp1 : ((ζ ^ i.val / ζ ^ l.val) ^ (N / 2))⁻¹ =
          ζ ^ (-(((i.val : ℤ) - (l.val : ℤ)) * ((N / 2 : ℕ) : ℤ))) := by
        rw [hx, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_neg]
      have hp2 : (ζ ^ i.val / ζ ^ l.val) ^ k =
          ζ ^ (((i.val : ℤ) - (l.val : ℤ)) * (k : ℤ)) := by
        rw [hx, ← zpow_natCast, ← _root_.zpow_mul]
      have hp3 : (ζ ^ (((N / 2 : ℕ) : ℤ) - (k : ℤ))) ^ l.val =
          ζ ^ ((((N / 2 : ℕ) : ℤ) - (k : ℤ)) * (l.val : ℤ)) := by
        rw [← zpow_natCast, ← _root_.zpow_mul]
      have hexp :
          -(((i.val : ℤ) - (l.val : ℤ)) * ((N / 2 : ℕ) : ℤ)) +
              ((i.val : ℤ) - (l.val : ℤ)) * (k : ℤ) =
            ((k : ℤ) - (N / 2 : ℕ)) * (i.val : ℤ) +
              (((N / 2 : ℕ) : ℤ) - (k : ℤ)) * (l.val : ℤ) := by ring
      have hmulz :
          ζ ^ (-(((i.val : ℤ) - (l.val : ℤ)) * ((N / 2 : ℕ) : ℤ))) *
              ζ ^ (((i.val : ℤ) - (l.val : ℤ)) * (k : ℤ)) =
            ζ ^ (((k : ℤ) - (N / 2 : ℕ)) * (i.val : ℤ)) *
              ζ ^ ((((N / 2 : ℕ) : ℤ) - (k : ℤ)) * (l.val : ℤ)) := by
        rw [← zpow_add₀ hζ₀, hexp, zpow_add₀ hζ₀]
      rw [hp1, hp2, hp3, div_eq_mul_inv]
      linear_combination ((N : ℂ)⁻¹ * ((k : ℂ) - (N / 2 : ℕ)) ^ 2) * hmulz
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [← Finset.mul_sum]
    by_cases hkm : k = N / 2
    · subst hkm
      simp
    · have hklt : k < N := Finset.mem_range.mp hk
      have hmlt : N / 2 < N := Nat.div_lt_self hNpos (by decide)
      have hdvd : ¬ (N : ℤ) ∣ (((N / 2 : ℕ) : ℤ) - (k : ℤ)) := by
        intro hd
        have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
        omega
      rw [sum_zpow_fin_eq_zero_of_not_dvd hζ hdvd, mul_zero]
  · refine Finset.sum_eq_zero fun l _ => ?_
    have hne : l ≠ l - (i - j) := by
      intro heq
      have hsub : i - j = 0 := sub_eq_self.mp heq.symm
      exact hij (sub_eq_zero.mp hsub)
    rw [Matrix.one_apply_ne hne, mul_zero]

end LawsAndCuts

/-! ## 2. Restriction Monotonicity for `RankFunctional` and `9/4` Transfer -/

section RestrictionAndTransfer

/-- Rectangular `p × n × q` matrix-multiplication tensor `(A, B) ↦ A * B`, indexed on the
third leg by `(i, k) : Fin p × Fin q` so that `matrixMulTensor m m m` matches
`coefficientTensor (matMulLaw m)`. -/
def matrixMulTensor {F : Type*} [CommSemiring F] (p n q : ℕ) :
    Tensor F (Fin p × Fin n) (Fin n × Fin q) (Fin p × Fin q) :=
  fun x y z => if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then 1 else 0

/-- Trace-form rectangular `p × n × q` matrix-multiplication tensor `trace(A * B * C)`,
with third leg `Fin q × Fin p` so cyclic leg rotation sends `(p, n, q) ↦ (n, q, p)`. -/
def traceMulTensor {F : Type*} [CommSemiring F] (p n q : ℕ) :
    Tensor F (Fin p × Fin n) (Fin n × Fin q) (Fin q × Fin p) :=
  fun x y z => if x.1 = z.2 ∧ x.2 = y.1 ∧ y.2 = z.1 then 1 else 0

/-- Coefficient tensor on `Fin N × Fin N` associated to a matrix bilinear map
`B : Square N F →ₗ[F] Square N F →ₗ[F] Square N F`. -/
def matrixBilinearTensor {F : Type*} [CommRing F] {N : ℕ}
    (B : Square N F →ₗ[F] Square N F →ₗ[F] Square N F) :
    Tensor F (Fin N × Fin N) (Fin N × Fin N) (Fin N × Fin N) :=
  fun x y z => B (Matrix.single x.1 x.2 1) (Matrix.single y.1 y.2 1) z.1 z.2

/-- Commutator three-tensor over `F`. -/
def commutatorTensor {F : Type*} [CommRing F] (N : ℕ) :
    Tensor F (Fin N × Fin N) (Fin N × Fin N) (Fin N × Fin N) :=
  matrixBilinearTensor (commutatorBilinear F N)

/-- Streamfunction-polarized Euler–Zeitlin three-tensor over `F`. -/
def streamPolarTensor {F : Type*} [CommRing F] {N : ℕ}
    (Δ : Square N F →ₗ[F] Square N F) :
    Tensor F (Fin N × Fin N) (Fin N × Fin N) (Fin N × Fin N) :=
  matrixBilinearTensor (streamPolarBilinear Δ)

/-- `coefficientTensor (matMulLaw m)` is `matrixMulTensor m m m`. -/
theorem coefficientTensor_matMulLaw (m : ℕ) :
    coefficientTensor (matMulLaw m) = matrixMulTensor m m m := by
  funext ⟨a, b⟩ ⟨c, d⟩ ⟨i, j⟩
  let u : Fin m × Fin m → ℝ := Pi.single (a, b) 1
  let v : Fin m × Fin m → ℝ := Pi.single (c, d) 1
  change (∑ k : Fin m, u (i, k) * v (k, j)) = if a = i ∧ b = c ∧ d = j then 1 else 0
  by_cases h : a = i ∧ b = c ∧ d = j
  · rcases h with ⟨rfl, rfl, rfl⟩
    rw [Finset.sum_eq_single b]
    · simp [u, v]
    · intro k _ hkb
      have hne : (a, k) ≠ (a, b) := fun heq => hkb (congrArg Prod.snd heq)
      simp [u, Pi.single_eq_of_ne hne]
    · simp
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : (i, k) = (a, b)
    · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      have h2 : (k, j) ≠ (c, d) := by
        intro h2
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact h ⟨rfl, rfl, rfl⟩
      simp [v, Pi.single_eq_of_ne h2]
    · simp [u, Pi.single_eq_of_ne h1]

/-- `coefficientTensor (commutatorLaw N)` agrees with `commutatorTensor N` over `ℝ`. -/
theorem coefficientTensor_commutatorLaw (N : ℕ) :
    coefficientTensor (commutatorLaw N) = commutatorTensor (F := ℝ) N := by
  funext x y z
  change matToVec (commutatorBilinear ℝ N (vecToMat (Pi.single x 1))
    (vecToMat (Pi.single y 1))) z = _
  rw [vecToMat_single, vecToMat_single]
  rfl

/-- `coefficientTensor (streamPolarLaw Δ)` agrees with `streamPolarTensor Δ` over `ℝ`. -/
theorem coefficientTensor_streamPolarLaw {N : ℕ} (Δ : Square N ℝ →ₗ[ℝ] Square N ℝ) :
    coefficientTensor (streamPolarLaw Δ) = streamPolarTensor Δ := by
  funext x y z
  change matToVec (streamPolarBilinear Δ (vecToMat (Pi.single x 1))
    (vecToMat (Pi.single y 1))) z = _
  rw [vecToMat_single, vecToMat_single]
  rfl

/-- `traceMulTensor p n q` is obtained from `matrixMulTensor p n q` by swapping the pair on
the third leg, so every `RankFunctional` assigns them the same value. -/
theorem spectralValue_traceMulTensor {F : Type*} [Field F] (φ : RankFunctional F)
    (p n q : ℕ) :
    φ.value (traceMulTensor p n q) = φ.value (matrixMulTensor p n q) := by
  have heq : traceMulTensor (F := F) p n q =
      Tensor.pullback (Equiv.refl _) (Equiv.refl _) (Equiv.prodComm (Fin q) (Fin p))
        (matrixMulTensor p n q) := by
    funext x y z
    rfl
  rw [heq]
  exact φ.pullback_equiv _ _ _ _

/-- Cyclic leg rotation `(x, y, z) ↦ (y, z, x)` of a three-tensor. -/
def tensorRot {K X Y Z : Type*} (T : Tensor K X Y Z) : Tensor K Y Z X :=
  fun y z x => T x y z

theorem tensorRot_traceMulTensor {F : Type*} [CommSemiring F] (p n q : ℕ) :
    tensorRot (traceMulTensor (F := F) p n q) = traceMulTensor n q p := by
  funext y z x
  unfold tensorRot traceMulTensor
  have hiff : (x.1 = z.2 ∧ x.2 = y.1 ∧ y.2 = z.1) ↔ (y.1 = x.2 ∧ y.2 = z.1 ∧ z.2 = x.1) := by
    tauto
  simp [hiff]

/-- Rotating the three legs of a `RankFunctional` produces another `RankFunctional`. -/
def rotRankFunctional {F : Type*} [Field F] (φ : RankFunctional F) : RankFunctional F where
  value T := φ.value (tensorRot T)
  diagonal r := by
    have hd : tensorRot (Tensor.diagonal (K := F) (Fin r)) = Tensor.diagonal (Fin r) := by
      funext i j k
      unfold tensorRot Tensor.diagonal
      have hiff : (k = i ∧ k = j) ↔ (i = j ∧ i = k) := by omega
      simp [hiff]
    rw [hd, φ.diagonal]
  product T S := φ.product (tensorRot T) (tensorRot S)
  restrict_le {X Y Z U V W} _ _ _ _ _ _ T A B C := by
    have hr : tensorRot (Tensor.restrict A B C T) = Tensor.restrict B C A (tensorRot T) := by
      funext v w u
      unfold tensorRot Tensor.restrict
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      refine Finset.sum_congr rfl fun z _ => ?_
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    rw [hr]
    exact φ.restrict_le (tensorRot T) B C A

/-- Geometric-mean cyclic symmetrization of any `RankFunctional`:
`(cyclicMean φ).value T = (φ(T) * φ(rot T) * φ(rot² T)) ^ (1 / 3)`. -/
def cyclicMean {F : Type*} [Field F] (φ : RankFunctional F) : RankFunctional F where
  value T :=
    (φ.value T * (rotRankFunctional φ).value T *
      (rotRankFunctional (rotRankFunctional φ)).value T) ^ ((1 : ℝ) / 3)
  diagonal r := by
    rw [φ.diagonal, (rotRankFunctional φ).diagonal,
      (rotRankFunctional (rotRankFunctional φ)).diagonal]
    rw [← NNReal.coe_inj, NNReal.coe_rpow]
    push_cast
    have hpow : (r : ℝ) * (r : ℝ) * (r : ℝ) = (r : ℝ) ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    rw [hpow, ← Real.rpow_mul (by positivity)]
    norm_num
  product T S := by
    rw [φ.product, (rotRankFunctional φ).product,
      (rotRankFunctional (rotRankFunctional φ)).product]
    have hmul :
        (φ.value T * φ.value S) *
          ((rotRankFunctional φ).value T * (rotRankFunctional φ).value S) *
          ((rotRankFunctional (rotRankFunctional φ)).value T *
            (rotRankFunctional (rotRankFunctional φ)).value S) =
        (φ.value T * (rotRankFunctional φ).value T *
          (rotRankFunctional (rotRankFunctional φ)).value T) *
        (φ.value S * (rotRankFunctional φ).value S *
          (rotRankFunctional (rotRankFunctional φ)).value S) := by ring
    rw [hmul, NNReal.mul_rpow]
  restrict_le T A B C := by
    apply NNReal.rpow_le_rpow _ (by positivity)
    exact mul_le_mul'
      (mul_le_mul' (φ.restrict_le T A B C) ((rotRankFunctional φ).restrict_le T A B C))
      ((rotRankFunctional (rotRankFunctional φ)).restrict_le T A B C)

/-- `cyclicMean φ` is invariant under cyclic leg rotation `tensorRot`. -/
theorem cyclicMean_tensorRot {F : Type*} [Field F] (φ : RankFunctional F)
    {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] (T : Tensor F X Y Z) :
    (cyclicMean φ).value (tensorRot T) = (cyclicMean φ).value T := by
  have h3 : tensorRot (tensorRot (tensorRot T)) = T := rfl
  change (φ.value (tensorRot T) * φ.value (tensorRot (tensorRot T)) *
      φ.value (tensorRot (tensorRot (tensorRot T)))) ^ ((1 : ℝ) / 3) =
    (φ.value T * φ.value (tensorRot T) * φ.value (tensorRot (tensorRot T))) ^ ((1 : ℝ) / 3)
  rw [h3]
  congr 1
  ring

/-- On square matrix multiplication `matrixMulTensor m m m`, `cyclicMean φ` has the exact same
value as `φ`. -/
theorem cyclicMean_matrixMulTensor_square {F : Type*} [Field F] (φ : RankFunctional F) (m : ℕ) :
    (cyclicMean φ).value (matrixMulTensor m m m) = φ.value (matrixMulTensor m m m) := by
  rw [← spectralValue_traceMulTensor (cyclicMean φ), ← spectralValue_traceMulTensor φ]
  have h1 : (rotRankFunctional φ).value (traceMulTensor m m m) =
      φ.value (traceMulTensor m m m) := by
    change φ.value (tensorRot (traceMulTensor m m m)) = _
    rw [tensorRot_traceMulTensor]
  have h2 : (rotRankFunctional (rotRankFunctional φ)).value (traceMulTensor m m m) =
      φ.value (traceMulTensor m m m) := by
    change φ.value (tensorRot (tensorRot (traceMulTensor m m m))) = _
    rw [tensorRot_traceMulTensor, tensorRot_traceMulTensor]
  change (φ.value (traceMulTensor m m m) *
      (rotRankFunctional φ).value (traceMulTensor m m m) *
      (rotRankFunctional (rotRankFunctional φ)).value (traceMulTensor m m m)) ^ ((1 : ℝ) / 3) = _
  rw [h1, h2, ← NNReal.coe_inj, NNReal.coe_rpow]
  push_cast
  set v : ℝ := (φ.value (traceMulTensor m m m) : ℝ)
  have hv : 0 ≤ v := NNReal.coe_nonneg _
  have hpow : v * v * v = v ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  rw [hpow, ← Real.rpow_mul hv]
  norm_num

/-- Three-fold cyclic tensor product identity:
`traceMulTensor p n q ⊗ traceMulTensor n q p ⊗ traceMulTensor q p n` is equivalent via leg
bijections to square matrix multiplication `matrixMulTensor (p * n * q) (p * n * q) (p * n * q)`. -/
theorem cyclic_product_matrixMulTensor {F : Type*} [Field F] (φ : RankFunctional F)
    (p n q : ℕ) :
    φ.value (matrixMulTensor p n q) * φ.value (matrixMulTensor n q p) *
        φ.value (matrixMulTensor q p n) =
      φ.value (matrixMulTensor (p * n * q) (p * n * q) (p * n * q)) := by
  rw [← spectralValue_traceMulTensor φ p n q, ← spectralValue_traceMulTensor φ n q p,
    ← spectralValue_traceMulTensor φ q p n, mul_assoc, ← φ.product, ← φ.product]
  let eTriple : Fin (p * n * q) ≃ Fin p × Fin n × Fin q :=
    (finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl (Fin q)))).trans
      (Equiv.prodAssoc (Fin p) (Fin n) (Fin q))
  let ePair : Fin (p * n * q) × Fin (p * n * q) ≃
      (Fin p × Fin n × Fin q) × (Fin p × Fin n × Fin q) :=
    Equiv.prodCongr eTriple eTriple
  let s1 : ((Fin p × Fin n × Fin q) × (Fin p × Fin n × Fin q)) ≃
      (Fin p × Fin n) × (Fin n × Fin q) × (Fin q × Fin p) :=
    { toFun := fun ⟨⟨i1, j2, k3⟩, ⟨i3, j1, k2⟩⟩ => ((i1, j1), (j2, k2), (k3, i3))
      invFun := fun ⟨⟨i1, j1⟩, ⟨j2, k2⟩, ⟨k3, i3⟩⟩ => ((i1, j2, k3), (i3, j1, k2))
      left_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  let s2 : ((Fin p × Fin n × Fin q) × (Fin p × Fin n × Fin q)) ≃
      (Fin n × Fin q) × (Fin q × Fin p) × (Fin p × Fin n) :=
    { toFun := fun ⟨⟨i3, j1, k2⟩, ⟨i2, j3, k1⟩⟩ => ((j1, k1), (k2, i2), (i3, j3))
      invFun := fun ⟨⟨j1, k1⟩, ⟨k2, i2⟩, ⟨i3, j3⟩⟩ => ((i3, j1, k2), (i2, j3, k1))
      left_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  let s3 : ((Fin p × Fin n × Fin q) × (Fin p × Fin n × Fin q)) ≃
      (Fin q × Fin p) × (Fin p × Fin n) × (Fin n × Fin q) :=
    { toFun := fun ⟨⟨i1, j2, k3⟩, ⟨i2, j3, k1⟩⟩ => ((k1, i1), (i2, j2), (j3, k3))
      invFun := fun ⟨⟨k1, i1⟩, ⟨i2, j2⟩, ⟨j3, k3⟩⟩ => ((i1, j2, k3), (i2, j3, k1))
      left_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  have hpull :
      Tensor.pullback (ePair.trans s1) (ePair.trans s2) (ePair.trans s3)
        (Tensor.product (traceMulTensor (F := F) p n q)
          (Tensor.product (traceMulTensor n q p) (traceMulTensor q p n))) =
        matrixMulTensor (p * n * q) (p * n * q) (p * n * q) := by
    funext x y z
    unfold Tensor.pullback Tensor.product traceMulTensor matrixMulTensor
    have h1 : x.1 = z.1 ↔ eTriple x.1 = eTriple z.1 := eTriple.injective.eq_iff.symm
    have h2 : x.2 = y.1 ↔ eTriple x.2 = eTriple y.1 := eTriple.injective.eq_iff.symm
    have h3 : y.2 = z.2 ↔ eTriple y.2 = eTriple z.2 := eTriple.injective.eq_iff.symm
    simp only [h1, h2, h3]
    change (if (s1 (eTriple x.1, eTriple x.2)).1.1 = (s3 (eTriple z.1, eTriple z.2)).1.2 ∧
            (s1 (eTriple x.1, eTriple x.2)).1.2 = (s2 (eTriple y.1, eTriple y.2)).1.1 ∧
            (s2 (eTriple y.1, eTriple y.2)).1.2 = (s3 (eTriple z.1, eTriple z.2)).1.1 then
          (1 : F) else 0) *
        ((if (s1 (eTriple x.1, eTriple x.2)).2.1.1 = (s3 (eTriple z.1, eTriple z.2)).2.1.2 ∧
            (s1 (eTriple x.1, eTriple x.2)).2.1.2 = (s2 (eTriple y.1, eTriple y.2)).2.1.1 ∧
            (s2 (eTriple y.1, eTriple y.2)).2.1.2 = (s3 (eTriple z.1, eTriple z.2)).2.1.1 then
          (1 : F) else 0) *
        (if (s1 (eTriple x.1, eTriple x.2)).2.2.1 = (s3 (eTriple z.1, eTriple z.2)).2.2.2 ∧
            (s1 (eTriple x.1, eTriple x.2)).2.2.2 = (s2 (eTriple y.1, eTriple y.2)).2.2.1 ∧
            (s2 (eTriple y.1, eTriple y.2)).2.2.2 = (s3 (eTriple z.1, eTriple z.2)).2.2.1 then
          (1 : F) else 0)) =
      if eTriple x.1 = eTriple z.1 ∧ eTriple x.2 = eTriple y.1 ∧ eTriple y.2 = eTriple z.2 then
        1 else 0
    rcases eTriple x.1 with ⟨i1, j2, k3⟩
    rcases eTriple x.2 with ⟨i3, j1, k2⟩
    rcases eTriple y.1 with ⟨i3', j1', k2'⟩
    rcases eTriple y.2 with ⟨i2', j3', k1'⟩
    rcases eTriple z.1 with ⟨i1'', j2'', k3''⟩
    rcases eTriple z.2 with ⟨i2'', j3'', k1''⟩
    simp only [s1, s2, s3, Equiv.coe_fn_mk, Prod.mk.injEq, mul_ite, mul_one, mul_zero, ← ite_and]
    exact if_congr (by tauto) rfl rfl
  rw [← φ.pullback_equiv _ (ePair.trans s1) (ePair.trans s2) (ePair.trans s3), hpull]

/-- External spectral premise for square matrix multiplication (`ω = 9/4`):
`φ(T_m) ≥ m ^ (9 / 4)` for every `m ≥ 2`. -/
def SquareNineFourths {F : Type*} [Field F] (φ : RankFunctional F) : Prop :=
  ∀ m : ℕ, 2 ≤ m → ((m : ℝ≥0) ^ ((9 : ℝ) / 4)) ≤ φ.value (matrixMulTensor m m m)

/-- Cyclic invariance of a `RankFunctional` under `tensorRot`. -/
def CyclicInvariant {F : Type*} [Field F] (φ : RankFunctional F) : Prop :=
  ∀ {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] (T : Tensor F X Y Z),
    φ.value (tensorRot T) = φ.value T

theorem cyclicMean_cyclicInvariant {F : Type*} [Field F] (φ : RankFunctional F) :
    CyclicInvariant (cyclicMean φ) :=
  fun T => cyclicMean_tensorRot φ T

theorem cyclicMean_squareNineFourths {F : Type*} [Field F] {φ : RankFunctional F}
    (hφ : SquareNineFourths φ) : SquareNineFourths (cyclicMean φ) := by
  intro m hm
  rw [cyclicMean_matrixMulTensor_square]
  exact hφ m hm

/-- Rectangular log-exponent benchmark from `Rectangle.Consequences.minimum`:
`rectBenchmark a b c = a + b + max((a + b) * c - a * b, 0) ^ 2 / (4 * a * b * c)`. -/
def rectBenchmark (a b c : ℝ) : ℝ :=
  a + b + (max ((a + b) * c - a * b) 0) ^ 2 / (4 * a * b * c)

/-- External spectral premise for fixed-format rectangular matrix multiplication:
`exp (rectBenchmark (log n) (log q) (log p)) ≤ φ(T_{p,n,q})` for `p, n, q ≥ 2`. -/
def RectangularNineFourths {F : Type*} [Field F] (φ : RankFunctional F) : Prop :=
  ∀ p n q : ℕ, 2 ≤ p → 2 ≤ n → 2 ≤ q →
    Real.exp (rectBenchmark (Real.log n) (Real.log q) (Real.log p)) ≤
      (φ.value (matrixMulTensor p n q) : ℝ)

/-- Diagonal specialization (`p = n = q = m`): `rectBenchmark (a, a, a) = (9 / 4) * a` for
`a > 0`, so `RectangularNineFourths φ` implies `SquareNineFourths φ`. -/
theorem SquareNineFourths.of_rectangular {F : Type*} [Field F] {φ : RankFunctional F}
    (hφ : RectangularNineFourths φ) : SquareNineFourths φ := by
  intro m hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hdiag : rectBenchmark (Real.log m) (Real.log m) (Real.log m) =
      ((9 : ℝ) / 4) * Real.log m := by
    unfold rectBenchmark
    have hnn : 0 ≤ (Real.log m + Real.log m) * Real.log m - Real.log m * Real.log m := by
      nlinarith
    rw [max_eq_left hnn]
    field_simp [hlog_pos.ne']
    ring
  rw [← NNReal.coe_le_coe, NNReal.coe_rpow, NNReal.coe_natCast,
    Real.rpow_def_of_pos hm_pos, mul_comm (Real.log (m : ℝ)), ← hdiag]
  exact hφ m m m hm hm hm

/-- From `SquareNineFourths φ` and `CyclicInvariant φ`, the 3-fold cyclic product identity
proves `((p * n * q : ℝ≥0) ^ (3 / 4)) ≤ φ.value (matrixMulTensor p n q)` whenever
`2 ≤ p * n * q`. -/
theorem rectangular_cyclic_lower_bound {F : Type*} [Field F] (φ : RankFunctional F)
    (hφ : SquareNineFourths φ) (hcyc : CyclicInvariant φ)
    {p n q : ℕ} (hprod : 2 ≤ p * n * q) :
    ((p * n * q : ℕ) : ℝ≥0) ^ ((3 : ℝ) / 4) ≤ φ.value (matrixMulTensor p n q) := by
  have heq1 : φ.value (matrixMulTensor n q p) = φ.value (matrixMulTensor p n q) := by
    calc
      φ.value (matrixMulTensor n q p) = φ.value (traceMulTensor n q p) :=
        (spectralValue_traceMulTensor φ n q p).symm
      _ = φ.value (tensorRot (traceMulTensor p n q)) := by rw [tensorRot_traceMulTensor]
      _ = φ.value (traceMulTensor p n q) := hcyc _
      _ = φ.value (matrixMulTensor p n q) := spectralValue_traceMulTensor φ p n q
  have heq2 : φ.value (matrixMulTensor q p n) = φ.value (matrixMulTensor p n q) := by
    calc
      φ.value (matrixMulTensor q p n) = φ.value (traceMulTensor q p n) :=
        (spectralValue_traceMulTensor φ q p n).symm
      _ = φ.value (tensorRot (traceMulTensor n q p)) := by rw [tensorRot_traceMulTensor]
      _ = φ.value (traceMulTensor n q p) := hcyc _
      _ = φ.value (matrixMulTensor n q p) := spectralValue_traceMulTensor φ n q p
      _ = φ.value (matrixMulTensor p n q) := heq1
  have hcube : φ.value (matrixMulTensor p n q) * φ.value (matrixMulTensor p n q) *
      φ.value (matrixMulTensor p n q) =
      φ.value (matrixMulTensor (p * n * q) (p * n * q) (p * n * q)) := by
    simpa only [heq1, heq2] using cyclic_product_matrixMulTensor φ p n q
  have hsq := hφ (p * n * q) hprod
  rw [← hcube] at hsq
  have hroot := NNReal.rpow_le_rpow hsq (by positivity : (0 : ℝ) ≤ 1 / 3)
  rw [← NNReal.rpow_mul, show ((9 : ℝ) / 4) * (1 / 3) = (3 : ℝ) / 4 by ring] at hroot
  refine hroot.trans_eq ?_
  rw [← NNReal.coe_inj, NNReal.coe_rpow]
  push_cast
  set v : ℝ := (φ.value (matrixMulTensor p n q) : ℝ)
  have hv : 0 ≤ v := NNReal.coe_nonneg _
  have hv3 : v * v * v = v ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  rw [hv3, ← Real.rpow_mul hv]
  norm_num

/-- Any linear restriction `D (B (L M₁) (R M₂)) = M₁ * M₂` of rectangular matrix
multiplication into a matrix bilinear map `B` expresses `matrixMulTensor p n q` as a
`Tensor.restrict` of `matrixBilinearTensor B`. -/
theorem matrixMulTensor_eq_restrict_of_bilinear {F : Type*} [CommRing F] {N p n q : ℕ}
    (B : Square N F →ₗ[F] Square N F →ₗ[F] Square N F)
    (L : Matrix (Fin p) (Fin n) F →ₗ[F] Square N F)
    (R : Matrix (Fin n) (Fin q) F →ₗ[F] Square N F)
    (D : Square N F →ₗ[F] Matrix (Fin p) (Fin q) F)
    (h : ∀ M₁ M₂, D (B (L M₁) (R M₂)) = M₁ * M₂) :
    Tensor.restrict
      (fun x' x => L (Matrix.single x'.1 x'.2 1) x.1 x.2)
      (fun y' y => R (Matrix.single y'.1 y'.2 1) y.1 y.2)
      (fun z' z => D (Matrix.single z.1 z.2 1) z'.1 z'.2)
      (matrixBilinearTensor B) = matrixMulTensor p n q := by
  have basis_expand {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (M : Matrix α β F) :
      M = ∑ u : α × β, M u.1 u.2 • Matrix.single u.1 u.2 (1 : F) := by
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
  funext x' y' z'
  have heval := congrFun (congrFun (h (Matrix.single x'.1 x'.2 1) (Matrix.single y'.1 y'.2 1))
    z'.1) z'.2
  have hrhs : (Matrix.single x'.1 x'.2 (1 : F) * Matrix.single y'.1 y'.2 (1 : F)) z'.1 z'.2 =
      matrixMulTensor p n q x' y' z' := by
    unfold matrixMulTensor
    rw [Matrix.mul_apply]
    by_cases hx2 : x'.2 = y'.1
    · rw [Finset.sum_eq_single x'.2]
      · rw [Matrix.single_apply, Matrix.single_apply]
        simp only [and_true, hx2.symm, true_and, mul_ite, mul_one, mul_zero]
        by_cases h1 : x'.1 = z'.1 <;> by_cases h2 : y'.2 = z'.2 <;> simp [h1, h2]
      · intro k _ hk
        rw [Matrix.single_apply]
        simp [hk.symm]
      · simp
    · simp only [hx2, false_and, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hkx : x'.2 = k
      · subst hkx
        rw [Matrix.single_apply (i := y'.1)]
        simp [Ne.symm hx2]
      · rw [Matrix.single_apply]
        simp [hkx]
  rw [← hrhs, ← heval]
  conv_rhs =>
    rw [basis_expand (L (Matrix.single x'.1 x'.2 1)),
      basis_expand (R (Matrix.single y'.1 y'.2 1))]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  have hinner (x y : Fin N × Fin N) :
      D (B (Matrix.single x.1 x.2 1) (Matrix.single y.1 y.2 1)) z'.1 z'.2 =
        ∑ z : Fin N × Fin N,
          D (Matrix.single z.1 z.2 1) z'.1 z'.2 * matrixBilinearTensor B x y z := by
    conv_lhs => rw [basis_expand (B (Matrix.single x.1 x.2 1) (Matrix.single y.1 y.2 1))]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      matrixBilinearTensor, mul_comm]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hinner, Tensor.restrict,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

/-- Spectral monotonicity for any matrix bilinear restriction of rectangular multiplication. -/
theorem spectralValue_matrixMul_le_of_restrict {F : Type*} [Field F] (φ : RankFunctional F)
    {N p n q : ℕ} (B : Square N F →ₗ[F] Square N F →ₗ[F] Square N F)
    (L : Matrix (Fin p) (Fin n) F →ₗ[F] Square N F)
    (R : Matrix (Fin n) (Fin q) F →ₗ[F] Square N F)
    (D : Square N F →ₗ[F] Matrix (Fin p) (Fin q) F)
    (h : ∀ M₁ M₂, D (B (L M₁) (R M₂)) = M₁ * M₂) :
    φ.value (matrixMulTensor p n q) ≤ φ.value (matrixBilinearTensor B) := by
  rw [← matrixMulTensor_eq_restrict_of_bilinear B L R D h]
  exact φ.restrict_le _ _ _ _

/-- Disjoint row/column split `p = N / 2`, `q = N - N / 2` embeds `(N / 2) × N × (N - N / 2)`
matrix multiplication into `commutatorTensor N`, giving
`φ(T_{N/2, N, N - N/2}) ≤ φ(commutatorTensor N)`. -/
theorem spectralValue_matrixMul_le_commutatorTensor {F : Type*} [Field F]
    (φ : RankFunctional F) (N : ℕ) :
    φ.value (matrixMulTensor (N / 2) N (N - N / 2)) ≤ φ.value (commutatorTensor N) := by
  let I : Fin (N / 2) ↪ Fin N :=
    ⟨fun i => ⟨i.val, by omega⟩, fun i₁ i₂ h => Fin.ext (Fin.mk.inj h)⟩
  let J : Fin (N - N / 2) ↪ Fin N :=
    ⟨fun j => ⟨N / 2 + j.val, by omega⟩, fun j₁ j₂ h => by
      have hv := Fin.mk.inj h
      exact Fin.ext (by omega)⟩
  have apart : ∀ i j, I i ≠ J j := by
    intro i j h
    have hv := congrArg Fin.val h
    change i.val = N / 2 + j.val at hv
    omega
  obtain ⟨L, R, D, hLRD⟩ := OmegaMoves.matrixMul_restricts_commutator (K := F) I J apart
  exact spectralValue_matrixMul_le_of_restrict φ (commutatorBilinear F N) L R D hLRD

/-- Combining `OmegaMoves.matrixMul_restricts_commutator` (`p = N / 2`, `q = N - N / 2`) with
restriction monotonicity and the cyclic square bound gives
`((p * N * q : ℝ≥0) ^ (3 / 4)) ≤ φ.value (coefficientTensor (commutatorLaw N))` for any
cyclically invariant `φ` satisfying `SquareNineFourths φ` (and unconditionally for
`cyclicMean φ`). -/
theorem commutatorLaw_spectralValue_ge_cyclic (φ : RankFunctional ℝ)
    (hφ : SquareNineFourths φ) (hcyc : CyclicInvariant φ) {N : ℕ} (hN : 2 ≤ N) :
    (((N / 2) * N * (N - N / 2) : ℕ) : ℝ≥0) ^ ((3 : ℝ) / 4) ≤
      φ.value (coefficientTensor (commutatorLaw N)) := by
  have hp : 1 ≤ N / 2 := by omega
  have hq : 1 ≤ N - N / 2 := by omega
  have hprod : 2 ≤ (N / 2) * N * (N - N / 2) :=
    calc
      2 = 1 * 2 * 1 := by norm_num
      _ ≤ (N / 2) * N * (N - N / 2) := Nat.mul_le_mul (Nat.mul_le_mul hp hN) hq
  rw [coefficientTensor_commutatorLaw]
  exact (rectangular_cyclic_lower_bound φ hφ hcyc hprod).trans
    (spectralValue_matrixMul_le_commutatorTensor φ N)

/-- Unconditional form of `commutatorLaw_spectralValue_ge_cyclic` via `cyclicMean φ` (requiring
only `SquareNineFourths φ`). -/
theorem commutatorLaw_cyclicMean_spectralValue_ge (φ : RankFunctional ℝ)
    (hφ : SquareNineFourths φ) {N : ℕ} (hN : 2 ≤ N) :
    (((N / 2) * N * (N - N / 2) : ℕ) : ℝ≥0) ^ ((3 : ℝ) / 4) ≤
      (cyclicMean φ).value (coefficientTensor (commutatorLaw N)) :=
  commutatorLaw_spectralValue_ge_cyclic (cyclicMean φ)
    (cyclicMean_squareNineFourths hφ) (cyclicMean_cyclicInvariant φ) hN

/-- Combining `OmegaMoves.matrixMul_restricts_streamPolar` with restriction monotonicity over
any field `F`: for any `SideLift Δ I J` of side `m`, `φ(T_m) ≤ φ(streamPolarTensor Δ)`. -/
theorem spectralValue_matrixMul_le_streamPolarTensor {F : Type*} [Field F]
    (φ : RankFunctional F) {N m : ℕ} (Δ : Square N F →ₗ[F] Square N F)
    (I J : Fin m → Fin N) (apart : ∀ i j, I i ≠ J j) (hj : Function.Injective J)
    (H : Whole.SideLift Δ I J) :
    φ.value (matrixMulTensor m m m) ≤ φ.value (streamPolarTensor Δ) := by
  obtain ⟨E, G, D, hEGD⟩ := OmegaMoves.matrixMul_restricts_streamPolar Δ I J apart hj H
  exact spectralValue_matrixMul_le_of_restrict φ (streamPolarBilinear Δ) E G D hEGD

/-- Combining `OmegaMoves.matrixMul_restricts_streamPolar` (at half-side `m = N / 2`, `N ≥ 4`)
with `SquareNineFourths φ` gives
`((N / 2 : ℝ≥0) ^ (9 / 4)) ≤ φ.value (coefficientTensor (streamPolarLaw Δ))`. -/
theorem streamPolarLaw_spectralValue_ge (φ : RankFunctional ℝ) (hφ : SquareNineFourths φ)
    {N : ℕ} (hN : 4 ≤ N) (Δ : Square N ℝ →ₗ[ℝ] Square N ℝ)
    (I J : Fin (N / 2) → Fin N) (apart : ∀ i j, I i ≠ J j) (hj : Function.Injective J)
    (H : Whole.SideLift Δ I J) :
    (((N / 2 : ℕ) : ℝ≥0) ^ ((9 : ℝ) / 4)) ≤ φ.value (coefficientTensor (streamPolarLaw Δ)) := by
  have hm : 2 ≤ N / 2 := by omega
  rw [coefficientTensor_streamPolarLaw]
  exact (hφ (N / 2) hm).trans (spectralValue_matrixMul_le_streamPolarTensor φ Δ I J apart hj H)

/-- General-field companion to `streamPolarLaw_spectralValue_ge` (covering `ℂ` and
`Whole.centeredLaplacian`). -/
theorem streamPolarTensor_spectralValue_ge {F : Type*} [Field F]
    (φ : RankFunctional F) (hφ : SquareNineFourths φ)
    {N : ℕ} (hN : 4 ≤ N) (Δ : Square N F →ₗ[F] Square N F)
    (I J : Fin (N / 2) → Fin N) (apart : ∀ i j, I i ≠ J j) (hj : Function.Injective J)
    (H : Whole.SideLift Δ I J) :
    (((N / 2 : ℕ) : ℝ≥0) ^ ((9 : ℝ) / 4)) ≤ φ.value (streamPolarTensor Δ) :=
  (hφ (N / 2) (by omega)).trans (spectralValue_matrixMul_le_streamPolarTensor φ Δ I J apart hj H)

/-- Polarization of `Whole.zeitlinField K Δ inv` coincides identically with
`streamPolarBilinear inv`. -/
theorem zeitlinField_polar_eq_streamPolarBilinear {K : Type*} [CommRing K] {N : ℕ}
    (Δ inv : Square N K →ₗ[K] Square N K) (X Y : Square N K) :
    Whole.zeitlinField K Δ inv (X + Y) - Whole.zeitlinField K Δ inv X -
        Whole.zeitlinField K Δ inv Y =
      streamPolarBilinear inv X Y := by
  simp only [Whole.zeitlinField, streamPolarBilinear_apply, map_add,
    Matrix.add_mul, Matrix.mul_add]
  abel

/-- Spectral restriction monotonicity (for any exponent) on `doubleCommTorusLaplacian N ζ`:
at every positive `N` and primitive `N`-th root `ζ`,
`φ(T_{N/2}) ≤ φ(streamPolarTensor (doubleCommTorusLaplacian N ζ))`. -/
theorem spectralValue_matrixMul_le_doubleCommTorus_streamPolar
    (φ : RankFunctional ℂ) {N : ℕ} [NeZero N] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) :
    φ.value (matrixMulTensor (N / 2) (N / 2) (N / 2)) ≤
      φ.value (streamPolarTensor (ZeitlinIntegrators.doubleCommTorusLaplacian N ζ)) := by
  obtain ⟨E, F, D, hpol⟩ := ZeitlinIntegrators.doubleComm_torus_streamPolar_restriction hζ
  exact spectralValue_matrixMul_le_of_restrict φ
    (streamPolarBilinear (ZeitlinIntegrators.doubleCommTorusLaplacian N ζ)) E F D hpol

/-- Spectral restriction monotonicity (for any exponent) on the vorticity-polarized
double-commutator torus field: for any `inv` satisfying `InverseModScalars`,
`φ(T_{N/2}) ≤ φ(streamPolarTensor inv)`. -/
theorem spectralValue_matrixMul_le_doubleCommTorus_vorticityPolar
    (φ : RankFunctional ℂ) {N : ℕ} [NeZero N] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (inv : Square N ℂ →ₗ[ℂ] Square N ℂ)
    (hinv : Whole.InverseModScalars ℂ (ZeitlinIntegrators.doubleCommTorusLaplacian N ζ) inv) :
    φ.value (matrixMulTensor (N / 2) (N / 2) (N / 2)) ≤
      φ.value (streamPolarTensor inv) := by
  obtain ⟨⟨E, F, D, _, hpol⟩, _, _⟩ :=
    ZeitlinIntegrators.doubleComm_torus_hardness_of_inverse hζ inv hinv
  refine spectralValue_matrixMul_le_of_restrict φ (streamPolarBilinear inv) E F D (fun A B => ?_)
  rw [← zeitlinField_polar_eq_streamPolarBilinear
    (ZeitlinIntegrators.doubleCommTorusLaplacian N ζ) inv]
  exact hpol A B

/-- Under `SquareNineFourths φ`, `streamPolarTensor (doubleCommTorusLaplacian N ζ)` has
spectral value at least `(N / 2) ^ (9 / 4)` for every `N ≥ 4` and primitive `N`-th root `ζ`. -/
theorem doubleCommTorus_streamPolar_spectralValue_ge
    (φ : RankFunctional ℂ) (hφ : SquareNineFourths φ) {N : ℕ} [NeZero N] (hN : 4 ≤ N)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) :
    (((N / 2 : ℕ) : ℝ≥0) ^ ((9 : ℝ) / 4)) ≤
      φ.value (streamPolarTensor (ZeitlinIntegrators.doubleCommTorusLaplacian N ζ)) :=
  (hφ (N / 2) (by omega)).trans (spectralValue_matrixMul_le_doubleCommTorus_streamPolar φ hζ)

end RestrictionAndTransfer

/-! ## 3. Exact Finite-Threshold Inequalities & `CarriesWhole` Theorems -/

section ThresholdsAndCarriesWhole

private theorem lt_rpow_div_of_pow_lt {a b : ℝ} {p q : ℕ}
    (hb : 0 ≤ b) (hq : 0 < q) (h : a ^ q < b ^ p) :
    a < b ^ ((p : ℝ) / (q : ℝ)) := by
  have hpow : (b ^ ((p : ℝ) / (q : ℝ))) ^ q = b ^ p := by
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb, div_mul_cancel₀ _ hq_ne, Real.rpow_natCast]
  rw [← hpow] at h
  by_contra hge
  push Not at hge
  exact h.not_ge (pow_le_pow_left₀ (Real.rpow_nonneg hb _) hge q)

/-- Exact fourth-power polynomial inequality for the raw commutator at `N ≥ 64`:
`(N ^ 2 - 1) ^ 4 < ((N / 2) * N * (N - N / 2)) ^ 3`. -/
theorem commutator_threshold_pow_lt {N : ℕ} (hN : 64 ≤ N) :
    (N ^ 2 - 1) ^ 4 < ((N / 2) * N * (N - N / 2)) ^ 3 := by
  let m := N / 2
  have hm : 32 ≤ m := by omega
  rcases (by omega : N = 2 * m ∨ N = 2 * m + 1) with hpar | hpar
  · have hp : N / 2 = m := by omega
    have hq : N - N / 2 = m := by omega
    rw [hp, hq, hpar]
    have hlt1 : ((2 * m) ^ 2 - 1) ^ 4 < ((2 * m) ^ 2) ^ 4 := by
      apply Nat.pow_lt_pow_left
      · have : 1 ≤ (2 * m) ^ 2 := by nlinarith
        omega
      · decide
    have hle2 : ((2 * m) ^ 2) ^ 4 ≤ (m * (2 * m) * m) ^ 3 := by
      have h1 : ((2 * m) ^ 2) ^ 4 = 32 * (8 * m ^ 8) := by ring
      have h2 : (m * (2 * m) * m) ^ 3 = m * (8 * m ^ 8) := by ring
      rw [h1, h2]
      exact Nat.mul_le_mul_right _ hm
    exact hlt1.trans_le hle2
  · have hp : N / 2 = m := by omega
    have hq : N - N / 2 = m + 1 := by omega
    rw [hp, hq, hpar]
    have hsub : (2 * m + 1) ^ 2 - 1 = 4 * m * (m + 1) := Nat.sub_eq_of_eq_add (by ring)
    rw [hsub]
    let d := m - 32
    have hmd : m = d + 32 := by omega
    rw [hmd]
    zify
    have hpoly :
        (((d : ℤ) + 32) * (2 * ((d : ℤ) + 32) + 1) * (((d : ℤ) + 32) + 1)) ^ 3 -
          (4 * ((d : ℤ) + 32) * (((d : ℤ) + 32) + 1)) ^ 4 =
        ((d : ℤ) + 32) ^ 3 * ((d : ℤ) + 33) ^ 3 *
          (8 * (d : ℤ) ^ 3 + 524 * (d : ℤ) ^ 2 + 8710 * (d : ℤ) + 4289) := by ring
    have hd0 : (0 : ℤ) ≤ d := Nat.cast_nonneg d
    have hf1 : (0 : ℤ) < ((d : ℤ) + 32) ^ 3 := pow_pos (by linarith) 3
    have hf2 : (0 : ℤ) < ((d : ℤ) + 33) ^ 3 := pow_pos (by linarith) 3
    have hf3 : (0 : ℤ) < 8 * (d : ℤ) ^ 3 + 524 * (d : ℤ) ^ 2 + 8710 * (d : ℤ) + 4289 := by
      have hp3 : (0 : ℤ) ≤ (d : ℤ) ^ 3 := pow_nonneg hd0 3
      have hp2 : (0 : ℤ) ≤ (d : ℤ) ^ 2 := sq_nonneg (d : ℤ)
      linarith
    have hpos : (0 : ℤ) < ((d : ℤ) + 32) ^ 3 * ((d : ℤ) + 33) ^ 3 *
        (8 * (d : ℤ) ^ 3 + 524 * (d : ℤ) ^ 2 + 8710 * (d : ℤ) + 4289) :=
      mul_pos (mul_pos hf1 hf2) hf3
    linarith

/-- For every `N ≥ 64` with `p = N / 2` and `q = N - N / 2`,
`(N ^ 2 - 1 : ℝ) < ((p * N * q : ℝ) ^ (3 / 4))`. -/
theorem commutator_threshold_rpow_lt {N : ℕ} (hN : 64 ≤ N) :
    ((N : ℝ) ^ 2 - 1) < (((N / 2 : ℕ) : ℝ) * (N : ℝ) * ((N - N / 2 : ℕ) : ℝ)) ^ ((3 : ℝ) / 4) := by
  apply lt_rpow_div_of_pow_lt (by positivity) (by decide : 0 < 4)
  have hnat := commutator_threshold_pow_lt hN
  have hcast : (((N ^ 2 - 1) ^ 4 : ℕ) : ℝ) < ((((N / 2) * N * (N - N / 2)) ^ 3 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have h1 : 1 ≤ N ^ 2 := by nlinarith
  have hsub : ((N ^ 2 - 1 : ℕ) : ℝ) = (N : ℝ) ^ 2 - 1 := by
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
  rw [Nat.cast_pow, hsub, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul] at hcast
  exact hcast

/-- For every `N ≥ 64`, `commutatorLaw N` satisfies `CarriesWhole` under `SquareNineFourths`. -/
theorem commutatorLaw_carriesWhole_of_ge_64 (φ : RankFunctional ℝ)
    (hφ : SquareNineFourths φ) {N : ℕ} (hN : 64 ≤ N) :
    CarriesWhole (commutatorLaw N) := by
  apply carriesWhole_of_spectralValue (cyclicMean φ)
  have hcut : (cutSize (commutatorLaw N) : ℝ≥0) ≤ ((N ^ 2 - 1 : ℕ) : ℝ≥0) := by
    exact_mod_cast commutatorLaw_cutSize_le (by omega : 1 ≤ N)
  have hlt : ((N ^ 2 - 1 : ℕ) : ℝ≥0) <
      (((N / 2) * N * (N - N / 2) : ℕ) : ℝ≥0) ^ ((3 : ℝ) / 4) := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_rpow, NNReal.coe_natCast, NNReal.coe_natCast]
    have h1 : 1 ≤ N ^ 2 := by nlinarith
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one, Nat.cast_mul, Nat.cast_mul]
    exact commutator_threshold_rpow_lt hN
  exact (hcut.trans_lt hlt).trans_le (commutatorLaw_cyclicMean_spectralValue_ge φ hφ (by omega))

/-- Two-term Padé/atanh lower and upper enclosure for `Real.log (M / m)` when `0 < m ≤ M`:
setting `z = (M - m) / (M + m) ∈ [0, 1)`,
`2 * (z + z ^ 3 / 3) ≤ Real.log M - Real.log m ≤ 2 * (z + z ^ 3 / 3 + z ^ 5 / (1 - z ^ 2))`. -/
private theorem log_ratio_bounds {m M : ℝ} (hm : 0 < m) (hle : m ≤ M) :
    let z := (M - m) / (M + m)
    2 * (z + z ^ 3 / 3) ≤ Real.log M - Real.log m ∧
      Real.log M - Real.log m ≤ 2 * (z + z ^ 3 / 3 + z ^ 5 / (1 - z ^ 2)) := by
  intro z
  have hM : 0 < M := hm.trans_le hle
  have hsum_pos : 0 < M + m := by linarith
  have hz0 : 0 ≤ z := div_nonneg (by linarith) hsum_pos.le
  have hz1 : z < 1 := by
    rw [div_lt_one hsum_pos]
    linarith
  have h1sub : 1 - z = 2 * m / (M + m) := by
    dsimp [z]
    field_simp [hsum_pos.ne']
    ring
  have h1add : 1 + z = 2 * M / (M + m) := by
    dsimp [z]
    field_simp [hsum_pos.ne']
    ring
  have hfrac : (1 + z) / (1 - z) = M / m := by
    rw [h1add, h1sub]
    field_simp [hsum_pos.ne', hm.ne']
  have hlog : Real.log ((1 + z) / (1 - z)) = Real.log M - Real.log m := by
    rw [hfrac, Real.log_div hM.ne' hm.ne']
  have hlo := Real.sum_range_le_log_div hz0 hz1 2
  have hhi := Real.log_div_le_sum_range_add hz0 hz1 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hlo hhi
  norm_num at hlo hhi
  rw [hlog] at hlo hhi
  exact ⟨by linarith, by linarith⟩

/-- Rational interval enclosure `[logLo m k, logHi m k]` for `Real.log m` near `2 ^ k`
(`0 < m ≤ 2 ^ k`), built from `log_ratio_bounds` and Mathlib's `log_two_gt_d9` / `log_two_lt_d9`. -/
private def logLo (m k : ℕ) : ℝ :=
  let z : ℝ := ((2 ^ k : ℝ) - m) / ((2 ^ k : ℝ) + m)
  (k : ℝ) * (6931471803 / 10000000000) - 2 * (z + z ^ 3 / 3 + z ^ 5 / (1 - z ^ 2))

private def logHi (m k : ℕ) : ℝ :=
  let z : ℝ := ((2 ^ k : ℝ) - m) / ((2 ^ k : ℝ) + m)
  (k : ℝ) * (6931471808 / 10000000000) - 2 * (z + z ^ 3 / 3)

private theorem logLo_le_and_le_logHi {m k : ℕ} (hm : 0 < m) (hle : m ≤ 2 ^ k) :
    logLo m k ≤ Real.log (m : ℝ) ∧ Real.log (m : ℝ) ≤ logHi m k := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hleR : (m : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hle
  obtain ⟨hlo, hhi⟩ := log_ratio_bounds hmR hleR
  have hlog2k : Real.log ((2 : ℝ) ^ k) = (k : ℝ) * Real.log 2 := Real.log_pow 2 k
  rw [hlog2k] at hlo hhi
  have hl2_gt : (6931471803 : ℝ) / 10000000000 ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hl2_lt : Real.log 2 ≤ (6931471808 : ℝ) / 10000000000 := by
    linarith [Real.log_two_lt_d9]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk_lo : (k : ℝ) * (6931471803 / 10000000000) ≤ (k : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hl2_gt hk0
  have hk_hi : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * (6931471808 / 10000000000) :=
    mul_le_mul_of_nonneg_left hl2_lt hk0
  unfold logLo logHi
  exact ⟨by linarith, by linarith⟩

/-- Upper bound `Real.log (N ^ 2 - 1) ≤ 2 * Real.log N - 1 / N ^ 2` for `N ≥ 2`. -/
private theorem log_sq_sub_one_le {N : ℕ} (hN : 2 ≤ N) :
    Real.log ((N : ℝ) ^ 2 - 1) ≤ 2 * Real.log (N : ℝ) - 1 / (N : ℝ) ^ 2 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNsq : (1 : ℝ) < (N : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hfac : (N : ℝ) ^ 2 - 1 = (N : ℝ) ^ 2 * (1 - 1 / (N : ℝ) ^ 2) := by
    field_simp [hNpos.ne']
  have hpos1 : 0 < 1 - 1 / (N : ℝ) ^ 2 := by
    rw [sub_pos, div_lt_one (by positivity)]
    exact hNsq
  rw [hfac, Real.log_mul (by positivity) hpos1.ne', Real.log_pow]
  have hle := Real.log_le_sub_one_of_pos hpos1
  push_cast
  linarith

/-- Interval-monotonicity lower bound for `rectBenchmark a b c`. -/
private theorem rectBenchmark_ge_of_bounds {a b c al au bl bu cl cu : ℝ}
    (hal : 0 < al) (hbl : 0 < bl) (hcl : 0 < cl)
    (ha1 : al ≤ a) (ha2 : a ≤ au)
    (hb1 : bl ≤ b) (hb2 : b ≤ bu)
    (hc1 : cl ≤ c) (hc2 : c ≤ cu)
    (hnum : 0 ≤ (al + bl) * cl - au * bu) :
    al + bl + ((al + bl) * cl - au * bu) ^ 2 / (4 * au * bu * cu) ≤ rectBenchmark a b c := by
  have ha : 0 < a := hal.trans_le ha1
  have hb : 0 < b := hbl.trans_le hb1
  have hc : 0 < c := hcl.trans_le hc1
  have hau : 0 < au := ha.trans_le ha2
  have hbu : 0 < bu := hb.trans_le hb2
  have hcu : 0 < cu := hc.trans_le hc2
  have habc_le : (al + bl) * cl ≤ (a + b) * c :=
    mul_le_mul (by linarith) hc1 hcl.le (by linarith)
  have hab_le : a * b ≤ au * bu :=
    mul_le_mul ha2 hb2 hb.le hau.le
  have hdiff_le : (al + bl) * cl - au * bu ≤ (a + b) * c - a * b := by linarith
  have hmax : (al + bl) * cl - au * bu ≤ max ((a + b) * c - a * b) 0 :=
    hdiff_le.trans (le_max_left _ _)
  have hsq : ((al + bl) * cl - au * bu) ^ 2 ≤ (max ((a + b) * c - a * b) 0) ^ 2 :=
    pow_le_pow_left₀ hnum hmax 2
  have hden : 4 * a * b * c ≤ 4 * au * bu * cu := by
    have h1 : 4 * a ≤ 4 * au := by linarith
    have h2 : 4 * a * b ≤ 4 * au * bu := mul_le_mul h1 hb2 hb.le (by positivity)
    exact mul_le_mul h2 hc2 hc.le (by positivity)
  have hdiv : ((al + bl) * cl - au * bu) ^ 2 / (4 * au * bu * cu) ≤
      (max ((a + b) * c - a * b) 0) ^ 2 / (4 * a * b * c) :=
    div_le_div₀ (sq_nonneg _) hsq (by positivity) hden
  unfold rectBenchmark
  linarith

/-- For every `N ∈ [57, 63]`, the rectangular log-exponent benchmark exceeds
`Real.log (N ^ 2 - 1)` by more than `9 / 10000` (matching the rational enclosure in
`MOVES.md` §2). -/
theorem rectBenchmark_gt_log_cut_add_margin {N : ℕ} (hlo : 57 ≤ N) (hhi : N ≤ 63) :
    Real.log ((N : ℝ) ^ 2 - 1) + 9 / 10000 <
      rectBenchmark (Real.log (N : ℝ)) (Real.log ((N - N / 2 : ℕ) : ℝ))
        (Real.log ((N / 2 : ℕ) : ℝ)) := by
  have step (mN mq mp : ℕ) (hmN : N = mN) (hmq : N - N / 2 = mq) (hmp : N / 2 = mp)
      (hNpos : 0 < mN) (hNle : mN ≤ 2 ^ 6)
      (hqpos : 0 < mq) (hqle : mq ≤ 2 ^ 5)
      (hppos : 0 < mp) (hple : mp ≤ 2 ^ 5)
      (hal : 0 < logLo mN 6) (hbl : 0 < logLo mq 5) (hcl : 0 < logLo mp 5)
      (hnum : 0 ≤ (logLo mN 6 + logLo mq 5) * logLo mp 5 - logHi mN 6 * logHi mq 5)
      (hgap : 2 * logHi mN 6 - 1 / (mN : ℝ) ^ 2 + 9 / 10000 <
        logLo mN 6 + logLo mq 5 +
          ((logLo mN 6 + logLo mq 5) * logLo mp 5 - logHi mN 6 * logHi mq 5) ^ 2 /
            (4 * logHi mN 6 * logHi mq 5 * logHi mp 5)) :
      Real.log ((N : ℝ) ^ 2 - 1) + 9 / 10000 <
        rectBenchmark (Real.log (N : ℝ)) (Real.log ((N - N / 2 : ℕ) : ℝ))
          (Real.log ((N / 2 : ℕ) : ℝ)) := by
    have hcut := log_sq_sub_one_le (by omega : 2 ≤ N)
    rw [hmN, hmq, hmp] at *
    obtain ⟨ha1, ha2⟩ := logLo_le_and_le_logHi hNpos hNle
    obtain ⟨hb1, hb2⟩ := logLo_le_and_le_logHi hqpos hqle
    obtain ⟨hc1, hc2⟩ := logLo_le_and_le_logHi hppos hple
    have hrect := rectBenchmark_ge_of_bounds hal hbl hcl ha1 ha2 hb1 hb2 hc1 hc2 hnum
    linarith
  interval_cases N <;>
    exact step _ _ _ rfl rfl rfl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by unfold logLo; norm_num) (by unfold logLo; norm_num) (by unfold logLo; norm_num)
      (by unfold logLo logHi; norm_num)
      (by unfold logLo logHi; norm_num)

/-- Direct strict inequality `Real.log (N ^ 2 - 1) < rectBenchmark ...` for `57 ≤ N ≤ 63`. -/
theorem rectBenchmark_gt_log_cut {N : ℕ} (hlo : 57 ≤ N) (hhi : N ≤ 63) :
    Real.log ((N : ℝ) ^ 2 - 1) <
      rectBenchmark (Real.log (N : ℝ)) (Real.log ((N - N / 2 : ℕ) : ℝ))
        (Real.log ((N / 2 : ℕ) : ℝ)) := by
  linarith [rectBenchmark_gt_log_cut_add_margin hlo hhi]

/-- Under `RectangularNineFourths φ`, `commutatorLaw N` satisfies `CarriesWhole` for every
`N ≥ 57` (combining the `57 ≤ N ≤ 63` rectangular benchmark enclosure with `N ≥ 64` from
`SquareNineFourths.of_rectangular`). -/
theorem commutatorLaw_carriesWhole_of_ge_57 (φ : RankFunctional ℝ)
    (hφ : RectangularNineFourths φ) {N : ℕ} (hN : 57 ≤ N) :
    CarriesWhole (commutatorLaw N) := by
  by_cases h64 : 64 ≤ N
  · exact commutatorLaw_carriesWhole_of_ge_64 φ (SquareNineFourths.of_rectangular hφ) h64
  · have h63 : N ≤ 63 := by omega
    apply carriesWhole_of_spectralValue φ
    have h1 : 1 ≤ N ^ 2 := by nlinarith
    have hcut : (cutSize (commutatorLaw N) : ℝ) ≤ (N : ℝ) ^ 2 - 1 := by
      have hc := commutatorLaw_cutSize_le (by omega : 1 ≤ N)
      have hcast : (cutSize (commutatorLaw N) : ℝ) ≤ ((N ^ 2 - 1 : ℕ) : ℝ) := by
        exact_mod_cast hc
      rwa [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one] at hcast
    have hpos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by
      have : (57 : ℝ) ≤ N := by exact_mod_cast hN
      nlinarith
    have hlog := rectBenchmark_gt_log_cut hN h63
    have hexp : (N : ℝ) ^ 2 - 1 <
        Real.exp (rectBenchmark (Real.log (N : ℝ)) (Real.log ((N - N / 2 : ℕ) : ℝ))
          (Real.log ((N / 2 : ℕ) : ℝ))) := by
      simpa only [Real.exp_log hpos] using Real.exp_lt_exp.mpr hlog
    have hrect := hφ (N / 2) N (N - N / 2) (by omega) (by omega) (by omega)
    have hmon : (φ.value (matrixMulTensor (N / 2) N (N - N / 2)) : ℝ) ≤
        (φ.value (coefficientTensor (commutatorLaw N)) : ℝ) := by
      rw [coefficientTensor_commutatorLaw]
      exact_mod_cast spectralValue_matrixMul_le_commutatorTensor φ N
    rw [← NNReal.coe_lt_coe, NNReal.coe_natCast]
    linarith

/-- Fourth-power polynomial inequality for streamfunction-polarized Euler–Zeitlin at even
`N ≥ 512` (`m = N / 2 ≥ 256`): `(N ^ 2 - 1) ^ 4 < (N / 2) ^ 9`. -/
theorem streamPolar_even_pow_lt {N : ℕ} (heven : Even N) (hN : 512 ≤ N) :
    (N ^ 2 - 1) ^ 4 < (N / 2) ^ 9 := by
  rcases heven with ⟨m, rfl⟩
  have h2m : m + m = 2 * m := by ring
  rw [h2m] at hN ⊢
  have hm : 256 ≤ m := by omega
  have hdiv : (2 * m) / 2 = m := by omega
  rw [hdiv]
  have hlt1 : ((2 * m) ^ 2 - 1) ^ 4 < ((2 * m) ^ 2) ^ 4 := by
    apply Nat.pow_lt_pow_left
    · have : 1 ≤ (2 * m) ^ 2 := by nlinarith
      omega
    · decide
  have hle2 : ((2 * m) ^ 2) ^ 4 ≤ m ^ 9 := by
    have h1 : ((2 * m) ^ 2) ^ 4 = 256 * m ^ 8 := by ring
    have h2 : m ^ 9 = m * m ^ 8 := by ring
    rw [h1, h2]
    exact Nat.mul_le_mul_right _ hm
  exact hlt1.trans_le hle2

/-- Fourth-power polynomial inequality for streamfunction-polarized Euler–Zeitlin at odd
`N ≥ 521` (`m = N / 2 ≥ 260`): `(N ^ 2 - 1) ^ 4 < (N / 2) ^ 9`. -/
theorem streamPolar_odd_pow_lt {N : ℕ} (hodd : Odd N) (hN : 521 ≤ N) :
    (N ^ 2 - 1) ^ 4 < (N / 2) ^ 9 := by
  rcases hodd with ⟨m, rfl⟩
  have hm : 260 ≤ m := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  have hsub : (2 * m + 1) ^ 2 - 1 = 4 * m * (m + 1) := Nat.sub_eq_of_eq_add (by ring)
  rw [hdiv, hsub]
  let d := m - 260
  have hmd : m = d + 260 := by omega
  rw [hmd]
  zify
  have hpoly :
      ((d : ℤ) + 260) ^ 9 - (4 * ((d : ℤ) + 260) * (((d : ℤ) + 260) + 1)) ^ 4 =
      ((d : ℤ) + 260) ^ 4 *
        ((d : ℤ) ^ 5 + 1044 * (d : ℤ) ^ 4 + 408736 * (d : ℤ) ^ 3 +
          71126144 * (d : ℤ) ^ 2 + 4642509056 * (d : ℤ) + 177115904) := by ring
  have hd0 : (0 : ℤ) ≤ d := Nat.cast_nonneg d
  have hf1 : (0 : ℤ) < ((d : ℤ) + 260) ^ 4 := pow_pos (by linarith) 4
  have hf2 : (0 : ℤ) <
      (d : ℤ) ^ 5 + 1044 * (d : ℤ) ^ 4 + 408736 * (d : ℤ) ^ 3 +
        71126144 * (d : ℤ) ^ 2 + 4642509056 * (d : ℤ) + 177115904 := by
    have hp5 : (0 : ℤ) ≤ (d : ℤ) ^ 5 := pow_nonneg hd0 5
    have hp4 : (0 : ℤ) ≤ (d : ℤ) ^ 4 := pow_nonneg hd0 4
    have hp3 : (0 : ℤ) ≤ (d : ℤ) ^ 3 := pow_nonneg hd0 3
    have hp2 : (0 : ℤ) ≤ (d : ℤ) ^ 2 := sq_nonneg (d : ℤ)
    linarith
  have hpos : (0 : ℤ) < ((d : ℤ) + 260) ^ 4 *
      ((d : ℤ) ^ 5 + 1044 * (d : ℤ) ^ 4 + 408736 * (d : ℤ) ^ 3 +
        71126144 * (d : ℤ) ^ 2 + 4642509056 * (d : ℤ) + 177115904) := mul_pos hf1 hf2
  linarith

/-- Sharpness witnesses for the polarized Euler–Zeitlin thresholds: `m = 255` (`N = 510`)
fails for even `N`, and `m = 259` (`N = 519`) fails for odd `N`. -/
theorem streamPolar_threshold_sharp :
    (510 / 2) ^ 9 < (510 ^ 2 - 1) ^ 4 ∧ (519 / 2) ^ 9 < (519 ^ 2 - 1) ^ 4 := by
  norm_num

/-- Real power inequality `(N ^ 2 - 1 : ℝ) < ((N / 2 : ℕ) : ℝ) ^ (9 / 4)` for every even
`N ≥ 512` and every odd `N ≥ 521`. -/
theorem streamPolar_threshold_rpow_lt {N : ℕ}
    (hN : (Even N ∧ 512 ≤ N) ∨ (Odd N ∧ 521 ≤ N)) :
    ((N : ℝ) ^ 2 - 1) < (((N / 2 : ℕ) : ℝ) ^ ((9 : ℝ) / 4)) := by
  have hNge : 512 ≤ N := by rcases hN with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  apply lt_rpow_div_of_pow_lt (by positivity) (by decide : 0 < 4)
  have hpow : (N ^ 2 - 1) ^ 4 < (N / 2) ^ 9 := by
    rcases hN with ⟨he, h⟩ | ⟨ho, h⟩
    · exact streamPolar_even_pow_lt he h
    · exact streamPolar_odd_pow_lt ho h
  have hcast : (((N ^ 2 - 1) ^ 4 : ℕ) : ℝ) < (((N / 2) ^ 9 : ℕ) : ℝ) := by
    exact_mod_cast hpow
  have h1 : 1 ≤ N ^ 2 := by nlinarith
  have hsub : ((N ^ 2 - 1 : ℕ) : ℝ) = (N : ℝ) ^ 2 - 1 := by
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
  rw [Nat.cast_pow, hsub, Nat.cast_pow] at hcast
  exact hcast

/-- Note that `((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2`, so the continuum-division inequality
`(N ^ 2 - 1 : ℝ) < ((N : ℝ) / 2) ^ (9 / 4)` also holds at all even `N ≥ 512` and odd `N ≥ 521`. -/
theorem streamPolar_threshold_real_div_rpow_lt {N : ℕ}
    (hN : (Even N ∧ 512 ≤ N) ∨ (Odd N ∧ 521 ≤ N)) :
    ((N : ℝ) ^ 2 - 1) < ((N : ℝ) / 2) ^ ((9 : ℝ) / 4) := by
  refine (streamPolar_threshold_rpow_lt hN).trans_le ?_
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  exact_mod_cast Nat.div_mul_le_self N 2

/-- For every even `N ≥ 512` and every odd `N ≥ 521`, any real Laplacian `Δ` with `Δ 1 = 0`
and a half-side `Whole.SideLift Δ I J` has `CarriesWhole (streamPolarLaw Δ)` under
`SquareNineFourths`. -/
theorem streamPolarLaw_carriesWhole (φ : RankFunctional ℝ) (hφ : SquareNineFourths φ)
    {N : ℕ} (hN : (Even N ∧ 512 ≤ N) ∨ (Odd N ∧ 521 ≤ N))
    (Δ : Square N ℝ →ₗ[ℝ] Square N ℝ) (hΔ : Δ 1 = 0)
    (I J : Fin (N / 2) → Fin N) (apart : ∀ i j, I i ≠ J j) (hj : Function.Injective J)
    (H : Whole.SideLift Δ I J) :
    CarriesWhole (streamPolarLaw Δ) := by
  have hNge : 512 ≤ N := by rcases hN with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  apply carriesWhole_of_spectralValue φ
  have hcut : (cutSize (streamPolarLaw Δ) : ℝ≥0) ≤ ((N ^ 2 - 1 : ℕ) : ℝ≥0) := by
    exact_mod_cast streamPolarLaw_cutSize_le (by omega : 1 ≤ N) Δ hΔ
  have hlt : ((N ^ 2 - 1 : ℕ) : ℝ≥0) < (((N / 2 : ℕ) : ℝ≥0) ^ ((9 : ℝ) / 4)) := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_rpow, NNReal.coe_natCast, NNReal.coe_natCast]
    have h1 : 1 ≤ N ^ 2 := by nlinarith
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
    exact streamPolar_threshold_rpow_lt hN
  exact (hcut.trans_lt hlt).trans_le
    (streamPolarLaw_spectralValue_ge φ hφ (by omega : 4 ≤ N) Δ I J apart hj H)

/-- Concrete unconditional instantiation of `streamPolarLaw_carriesWhole` for the real odd
torus Laplacian `localLaplacian 2 (-1) (-1)` at every `N = 2 * m + 1 ≥ 521` (`m ≥ 260`). -/
theorem odd_torus_streamPolarLaw_carriesWhole (φ : RankFunctional ℝ)
    (hφ : SquareNineFourths φ) {m : ℕ} (hm : 260 ≤ m) :
    CarriesWhole (streamPolarLaw
      (Whole.localLaplacian (Matrix.of fun _ _ : Fin (2 * m + 1) => (2 : ℝ))
        (Matrix.of fun _ _ => -1) (Matrix.of fun _ _ => -1))) := by
  let Δ := Whole.localLaplacian (Matrix.of fun _ _ : Fin (2 * m + 1) => (2 : ℝ))
    (Matrix.of fun _ _ => -1) (Matrix.of fun _ _ => -1)
  have hΔ : Δ 1 = 0 := by
    ext i j
    simp only [Δ, Whole.localLaplacian, LinearMap.coe_mk, AddHom.coe_mk, of_apply,
      Matrix.zero_apply, Matrix.one_apply, add_left_inj]
    by_cases hij : i = j
    · simp [hij]; norm_num
    · simp [hij]
  have hdiv : (2 * m + 1) / 2 = m := by omega
  let e : Fin ((2 * m + 1) / 2) ≃ Fin m := finCongr hdiv
  let reidx : Square ((2 * m + 1) / 2) ℝ →ₗ[ℝ] Square m ℝ :=
    { toFun := fun X => X.submatrix e.symm e.symm
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }
  obtain ⟨H₀⟩ := Whole.odd_torus_half_side (Matrix.of fun _ _ : Fin (2 * m + 1) => (2 : ℝ))
  let H : Whole.SideLift Δ (fun i => Whole.evenRow (e i)) (fun j => Whole.oddRow (e j)) :=
    { lift := H₀.lift.comp reidx
      rows := fun X i k => H₀.rows _ (e i) k
      cols := fun X k j => H₀.cols _ k (e j)
      block := fun X i j => by
        simpa [reidx, Matrix.submatrix_apply] using H₀.block (reidx X) (e i) (e j) }
  refine streamPolarLaw_carriesWhole φ hφ (Or.inr ⟨⟨m, rfl⟩, by omega⟩) Δ hΔ
    (fun i => Whole.evenRow (e i)) (fun j => Whole.oddRow (e j))
    (fun i j h => by
      have hv := congrArg Fin.val h
      simp [Whole.evenRow, Whole.oddRow] at hv
      omega)
    (fun x y h => e.injective (by
      have hv := congrArg Fin.val h
      simp [Whole.oddRow] at hv
      exact Fin.ext (by omega)))
    H

/-- Complex centered-torus spectral, asymptotic, and geometric border-rank excess at even size
`N = 2 * m ≥ 512` (`m ≥ 256`), combining `Whole.even_centered_half_side`,
`centeredLaplacian_one_eq_zero`, and `streamPolarBilinear_flattening_ranks_le`. -/
theorem even_centeredLaplacian_streamPolar_excess (φ : RankFunctional ℂ)
    (hφ : SquareNineFourths φ) {m : ℕ} (hm : 256 ≤ m) :
    have : NeZero m := ⟨by omega⟩
    have : NeZero (2 * m) := ⟨by omega⟩
    let ζ := Complex.exp (2 * Real.pi * Complex.I / (2 * m : ℕ))
    let Δ := Whole.centeredLaplacian (2 * m) ζ
    (Module.finrank ℂ (LinearMap.range (Whole.flattening₁ (streamPolarBilinear Δ))) ≤
        (2 * m) ^ 2 - 1 ∧
      Module.finrank ℂ (LinearMap.range (Whole.flattening₂ (streamPolarBilinear Δ))) ≤
        (2 * m) ^ 2 - 1 ∧
      Module.finrank ℂ (LinearMap.range (Whole.flattening₃ (streamPolarBilinear Δ))) ≤
        (2 * m) ^ 2 - 1) ∧
    (((2 * m) ^ 2 - 1 : ℕ) : ℝ≥0) < φ.value (streamPolarTensor Δ) ∧
    (((2 * m) ^ 2 - 1 : ℕ) : ℝ) < asymptoticRank (streamPolarTensor Δ) ∧
    (2 * m) ^ 2 - 1 < geometricBorderRank (streamPolarTensor Δ) := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero (2 * m) := ⟨by omega⟩
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (2 * m : ℕ))
  let Δ := Whole.centeredLaplacian (2 * m) ζ
  have hζ : IsPrimitiveRoot ζ (2 * m) := Complex.isPrimitiveRoot_exp (2 * m) (by omega)
  have hΔ : Δ 1 = 0 := centeredLaplacian_one_eq_zero hζ
  have hcuts := streamPolarBilinear_flattening_ranks_le (by omega : 1 ≤ 2 * m) Δ hΔ
  obtain ⟨H₀⟩ := Whole.even_centered_half_side m
  have hspec_ge : ((m : ℝ≥0) ^ ((9 : ℝ) / 4)) ≤ φ.value (streamPolarTensor Δ) :=
    (hφ m (by omega)).trans
      (spectralValue_matrixMul_le_streamPolarTensor φ Δ
        (fun i => Whole.firstHalf m i) (fun j => Whole.secondHalf m j)
        (fun i j h => by
          have hv := congrArg Fin.val h
          change i.val = m + j.val at hv
          have hi := i.isLt
          omega)
        (Whole.secondHalf m).injective H₀)
  have hlt_nn : (((2 * m) ^ 2 - 1 : ℕ) : ℝ≥0) < ((m : ℝ≥0) ^ ((9 : ℝ) / 4)) := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_rpow, NNReal.coe_natCast, NNReal.coe_natCast]
    have hsub : (((2 * m) ^ 2 - 1 : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) ^ 2 - 1 := by
      rw [Nat.cast_sub (by nlinarith : 1 ≤ (2 * m) ^ 2)]
      push_cast
      rfl
    rw [hsub]
    have hdiv : (2 * m) / 2 = m := by omega
    simpa [hdiv] using
      streamPolar_threshold_rpow_lt (N := 2 * m) (Or.inl ⟨⟨m, by ring⟩, by omega⟩)
  have hspec : (((2 * m) ^ 2 - 1 : ℕ) : ℝ≥0) < φ.value (streamPolarTensor Δ) :=
    hlt_nn.trans_le hspec_ge
  have hasymp : (((2 * m) ^ 2 - 1 : ℕ) : ℝ) < asymptoticRank (streamPolarTensor Δ) :=
    (NNReal.coe_lt_coe.mpr hspec).trans_le (φ.le_asymptoticRank _)
  have hgeom_real : (((2 * m) ^ 2 - 1 : ℕ) : ℝ) <
      (geometricBorderRank (streamPolarTensor Δ) : ℝ) :=
    hasymp.trans_le (asymptoticRank_le_geometricBorderRank _)
  exact ⟨hcuts, hspec, hasymp, Nat.cast_lt.mp hgeom_real⟩

/-- Complex centered-torus spectral, asymptotic, and geometric border-rank excess at odd size
`N = 2 * m + 1 ≥ 521` (`m ≥ 260`) for any primitive `(2 * m + 1)`-th root of unity `ζ`,
combining `Whole.odd_centered_half_side`, `centeredLaplacian_one_eq_zero`, and
`streamPolarBilinear_flattening_ranks_le`. -/
theorem odd_centeredLaplacian_streamPolar_excess (φ : RankFunctional ℂ)
    (hφ : SquareNineFourths φ) {m : ℕ} (hm : 260 ≤ m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (2 * m + 1)) :
    let Δ := Whole.centeredLaplacian (2 * m + 1) ζ
    (Module.finrank ℂ (LinearMap.range (Whole.flattening₁ (streamPolarBilinear Δ))) ≤
        (2 * m + 1) ^ 2 - 1 ∧
      Module.finrank ℂ (LinearMap.range (Whole.flattening₂ (streamPolarBilinear Δ))) ≤
        (2 * m + 1) ^ 2 - 1 ∧
      Module.finrank ℂ (LinearMap.range (Whole.flattening₃ (streamPolarBilinear Δ))) ≤
        (2 * m + 1) ^ 2 - 1) ∧
    (((2 * m + 1) ^ 2 - 1 : ℕ) : ℝ≥0) < φ.value (streamPolarTensor Δ) ∧
    (((2 * m + 1) ^ 2 - 1 : ℕ) : ℝ) < asymptoticRank (streamPolarTensor Δ) ∧
    (2 * m + 1) ^ 2 - 1 < geometricBorderRank (streamPolarTensor Δ) := by
  let Δ := Whole.centeredLaplacian (2 * m + 1) ζ
  have hΔ : Δ 1 = 0 := centeredLaplacian_one_eq_zero hζ
  have hcuts := streamPolarBilinear_flattening_ranks_le (by omega : 1 ≤ 2 * m + 1) Δ hΔ
  let I : Fin m ↪ Fin (2 * m + 1) :=
    ⟨Whole.evenRow, fun i₁ i₂ h => by
      have hv := congrArg Fin.val h
      simp [Whole.evenRow] at hv
      exact Fin.ext hv⟩
  let J : Fin m ↪ Fin (2 * m + 1) :=
    ⟨Whole.oddRow, fun j₁ j₂ h => by
      have hv := congrArg Fin.val h
      simp [Whole.oddRow] at hv
      exact Fin.ext hv⟩
  obtain ⟨H₀⟩ := Whole.odd_centered_half_side m ζ hζ I J
  have hspec_ge : ((m : ℝ≥0) ^ ((9 : ℝ) / 4)) ≤ φ.value (streamPolarTensor Δ) :=
    (hφ m (by omega)).trans
      (spectralValue_matrixMul_le_streamPolarTensor φ Δ
        (fun i => I i) (fun j => J j)
        (fun i j h => by
          have hv := congrArg Fin.val h
          change 2 * i.val = 2 * j.val + 1 at hv
          omega)
        J.injective H₀)
  have hlt_nn : (((2 * m + 1) ^ 2 - 1 : ℕ) : ℝ≥0) < ((m : ℝ≥0) ^ ((9 : ℝ) / 4)) := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_rpow, NNReal.coe_natCast, NNReal.coe_natCast]
    have hsub : (((2 * m + 1) ^ 2 - 1 : ℕ) : ℝ) = ((2 * m + 1 : ℕ) : ℝ) ^ 2 - 1 := by
      rw [Nat.cast_sub (by nlinarith : 1 ≤ (2 * m + 1) ^ 2)]
      push_cast
      rfl
    rw [hsub]
    have hdiv : (2 * m + 1) / 2 = m := by omega
    simpa [hdiv] using
      streamPolar_threshold_rpow_lt (N := 2 * m + 1) (Or.inr ⟨⟨m, rfl⟩, by omega⟩)
  have hspec : (((2 * m + 1) ^ 2 - 1 : ℕ) : ℝ≥0) < φ.value (streamPolarTensor Δ) :=
    hlt_nn.trans_le hspec_ge
  have hasymp : (((2 * m + 1) ^ 2 - 1 : ℕ) : ℝ) < asymptoticRank (streamPolarTensor Δ) :=
    (NNReal.coe_lt_coe.mpr hspec).trans_le (φ.le_asymptoticRank _)
  have hgeom_real : (((2 * m + 1) ^ 2 - 1 : ℕ) : ℝ) <
      (geometricBorderRank (streamPolarTensor Δ) : ℝ) :=
    hasymp.trans_le (asymptoticRank_le_geometricBorderRank _)
  exact ⟨hcuts, hspec, hasymp, Nat.cast_lt.mp hgeom_real⟩

/-- Complex double-commutator-torus spectral, asymptotic, and geometric border-rank excess
for every even `N ≥ 512` (both `N ≡ 2 mod 4` and `4 ∣ N`) and every odd `N ≥ 521`, at any
primitive `N`-th root of unity `ζ`. -/
theorem doubleCommTorus_streamPolar_excess (φ : RankFunctional ℂ)
    (hφ : SquareNineFourths φ) {N : ℕ}
    (hN : (Even N ∧ 512 ≤ N) ∨ (Odd N ∧ 521 ≤ N))
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) :
    have : NeZero N := ⟨by rcases hN with ⟨_, h⟩ | ⟨_, h⟩ <;> omega⟩
    let Δ := ZeitlinIntegrators.doubleCommTorusLaplacian N ζ
    (Module.finrank ℂ (LinearMap.range (Whole.flattening₁ (streamPolarBilinear Δ))) ≤
        N ^ 2 - 1 ∧
      Module.finrank ℂ (LinearMap.range (Whole.flattening₂ (streamPolarBilinear Δ))) ≤
        N ^ 2 - 1 ∧
      Module.finrank ℂ (LinearMap.range (Whole.flattening₃ (streamPolarBilinear Δ))) ≤
        N ^ 2 - 1) ∧
    ((N ^ 2 - 1 : ℕ) : ℝ≥0) < φ.value (streamPolarTensor Δ) ∧
    ((N ^ 2 - 1 : ℕ) : ℝ) < asymptoticRank (streamPolarTensor Δ) ∧
    N ^ 2 - 1 < geometricBorderRank (streamPolarTensor Δ) := by
  have hNge : 512 ≤ N := by rcases hN with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have : NeZero N := ⟨by omega⟩
  let Δ := ZeitlinIntegrators.doubleCommTorusLaplacian N ζ
  have hΔ : Δ 1 = 0 := ZeitlinIntegrators.doubleCommTorusLaplacian_one_eq_zero ζ
  have hcuts := streamPolarBilinear_flattening_ranks_le (by omega : 1 ≤ N) Δ hΔ
  have hspec_ge : (((N / 2 : ℕ) : ℝ≥0) ^ ((9 : ℝ) / 4)) ≤ φ.value (streamPolarTensor Δ) :=
    doubleCommTorus_streamPolar_spectralValue_ge φ hφ (by omega : 4 ≤ N) hζ
  have hlt_nn : ((N ^ 2 - 1 : ℕ) : ℝ≥0) < (((N / 2 : ℕ) : ℝ≥0) ^ ((9 : ℝ) / 4)) := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_rpow, NNReal.coe_natCast, NNReal.coe_natCast]
    have hsub : ((N ^ 2 - 1 : ℕ) : ℝ) = (N : ℝ) ^ 2 - 1 := by
      rw [Nat.cast_sub (by nlinarith : 1 ≤ N ^ 2), Nat.cast_pow, Nat.cast_one]
    rw [hsub]
    exact streamPolar_threshold_rpow_lt hN
  have hspec : ((N ^ 2 - 1 : ℕ) : ℝ≥0) < φ.value (streamPolarTensor Δ) :=
    hlt_nn.trans_le hspec_ge
  have hasymp : ((N ^ 2 - 1 : ℕ) : ℝ) < asymptoticRank (streamPolarTensor Δ) :=
    (NNReal.coe_lt_coe.mpr hspec).trans_le (φ.le_asymptoticRank _)
  have hgeom_real : ((N ^ 2 - 1 : ℕ) : ℝ) <
      (geometricBorderRank (streamPolarTensor Δ) : ℝ) :=
    hasymp.trans_le (asymptoticRank_le_geometricBorderRank _)
  exact ⟨hcuts, hspec, hasymp, Nat.cast_lt.mp hgeom_real⟩

/-- Vorticity-polarized double-commutator-torus spectral, asymptotic, and geometric border-rank
excess at every even `N ≥ 512` and odd `N ≥ 521`: there is a linear `inv` with
`InverseModScalars ℂ Δ inv` and `inv 1 = 0` whose polarized vorticity bracket
`streamPolarBilinear inv` (`= B_{Q_N}`) has all three flattening ranks at most `N ^ 2 - 1`
and geometric border rank strictly exceeding `N ^ 2 - 1` under `SquareNineFourths φ`. -/
theorem doubleCommTorus_vorticityPolar_excess (φ : RankFunctional ℂ)
    (hφ : SquareNineFourths φ) {N : ℕ}
    (hN : (Even N ∧ 512 ≤ N) ∨ (Odd N ∧ 521 ≤ N))
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) :
    have : NeZero N := ⟨by rcases hN with ⟨_, h⟩ | ⟨_, h⟩ <;> omega⟩
    let Δ := ZeitlinIntegrators.doubleCommTorusLaplacian N ζ
    ∃ inv : Square N ℂ →ₗ[ℂ] Square N ℂ,
      Whole.InverseModScalars ℂ Δ inv ∧ inv 1 = 0 ∧
      (Module.finrank ℂ (LinearMap.range (Whole.flattening₁ (streamPolarBilinear inv))) ≤
          N ^ 2 - 1 ∧
        Module.finrank ℂ (LinearMap.range (Whole.flattening₂ (streamPolarBilinear inv))) ≤
          N ^ 2 - 1 ∧
        Module.finrank ℂ (LinearMap.range (Whole.flattening₃ (streamPolarBilinear inv))) ≤
          N ^ 2 - 1) ∧
      ((N ^ 2 - 1 : ℕ) : ℝ≥0) < φ.value (streamPolarTensor inv) ∧
      ((N ^ 2 - 1 : ℕ) : ℝ) < asymptoticRank (streamPolarTensor inv) ∧
      N ^ 2 - 1 < geometricBorderRank (streamPolarTensor inv) := by
  have hNge : 512 ≤ N := by rcases hN with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have : NeZero N := ⟨by omega⟩
  have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  let Δ := ZeitlinIntegrators.doubleCommTorusLaplacian N ζ
  obtain ⟨inv₀, hinv₀⟩ := ZeitlinIntegrators.doubleCommTorus_exists_inverseModScalars hζ
  let proj : Square N ℂ →ₗ[ℂ] Square N ℂ :=
    { toFun := fun W => W - ((N : ℂ)⁻¹ * Matrix.trace W) • 1
      map_add' := fun W V => by
        rw [Matrix.trace_add, mul_add, add_smul]
        abel
      map_smul' := fun c W => by
        simp only [Matrix.trace_smul, RingHom.id_apply, smul_eq_mul, smul_sub, smul_smul]
        congr 2
        ring }
  let inv := inv₀.comp proj
  have hinv1 : inv 1 = 0 := by
    have htr1 : Matrix.trace (1 : Square N ℂ) = (N : ℂ) := by
      simp [Matrix.trace, Matrix.diag]
    have hp1 : proj 1 = 0 := by
      change (1 : Square N ℂ) - ((N : ℂ)⁻¹ * Matrix.trace (1 : Square N ℂ)) • 1 = 0
      rw [htr1, inv_mul_cancel₀ hN_ne, one_smul, sub_self]
    simp [inv, hp1]
  have hinv_ims : Whole.InverseModScalars ℂ Δ inv := by
    intro S
    have htr0 : Matrix.trace (Δ S) = 0 :=
      ZeitlinIntegrators.doubleCommTorusLaplacian_trace_eq_zero ζ S
    have hpS : proj (Δ S) = Δ S := by
      change Δ S - ((N : ℂ)⁻¹ * Matrix.trace (Δ S)) • 1 = Δ S
      rw [htr0, mul_zero, zero_smul, sub_zero]
    simpa only [inv, LinearMap.comp_apply, hpS] using hinv₀ S
  have hcuts := streamPolarBilinear_flattening_ranks_le (by omega : 1 ≤ N) inv hinv1
  have hspec_ge : (((N / 2 : ℕ) : ℝ≥0) ^ ((9 : ℝ) / 4)) ≤ φ.value (streamPolarTensor inv) :=
    (hφ (N / 2) (by omega)).trans
      (spectralValue_matrixMul_le_doubleCommTorus_vorticityPolar φ hζ inv hinv_ims)
  have hlt_nn : ((N ^ 2 - 1 : ℕ) : ℝ≥0) < (((N / 2 : ℕ) : ℝ≥0) ^ ((9 : ℝ) / 4)) := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_rpow, NNReal.coe_natCast, NNReal.coe_natCast]
    have hsub : ((N ^ 2 - 1 : ℕ) : ℝ) = (N : ℝ) ^ 2 - 1 := by
      rw [Nat.cast_sub (by nlinarith : 1 ≤ N ^ 2), Nat.cast_pow, Nat.cast_one]
    rw [hsub]
    exact streamPolar_threshold_rpow_lt hN
  have hspec : ((N ^ 2 - 1 : ℕ) : ℝ≥0) < φ.value (streamPolarTensor inv) :=
    hlt_nn.trans_le hspec_ge
  have hasymp : ((N ^ 2 - 1 : ℕ) : ℝ) < asymptoticRank (streamPolarTensor inv) :=
    (NNReal.coe_lt_coe.mpr hspec).trans_le (φ.le_asymptoticRank _)
  have hgeom_real : ((N ^ 2 - 1 : ℕ) : ℝ) <
      (geometricBorderRank (streamPolarTensor inv) : ℝ) :=
    hasymp.trans_le (asymptoticRank_le_geometricBorderRank _)
  exact ⟨inv, hinv_ims, hinv1, hcuts, hspec, hasymp, Nat.cast_lt.mp hgeom_real⟩

private theorem map_tensorEval_hom {F K X Y Z : Type*} [Field F] [Field K] (f : F →+* K)
    (T : Tensor F X Y Z) (p : MvPolynomial (X × Y × Z) F) :
    f (tensorEval T p) =
      tensorEval (fun i j k => f (T i j k)) (MvPolynomial.map f p) := by
  change f (MvPolynomial.eval _ p) = MvPolynomial.eval _ (MvPolynomial.map f p)
  rw [MvPolynomial.eval_map]
  exact MvPolynomial.eval₂_comp f _ _

/-- Scalar extension from `ℝ` to `ℂ` preserves `GeometricBorderRankAtMost`. -/
theorem geometricBorderRankAtMost_complexify_of_real {X Y Z : Type}
    (T : Tensor ℝ X Y Z) {r : ℕ} (h : GeometricBorderRankAtMost T r) :
    GeometricBorderRankAtMost (fun x y z => (T x y z : ℂ)) r := by
  let _ : IsAlgClosure ℝ ℂ := ⟨inferInstance, inferInstance⟩
  let eℝ : AlgebraicClosure ℝ ≃ₐ[ℝ] ℂ := IsAlgClosure.equiv ℝ _ _
  let eℂ : AlgebraicClosure ℂ ≃ₐ[ℂ] ℂ := IsAlgClosure.equiv ℂ _ _
  let f : AlgebraicClosure ℂ →+* AlgebraicClosure ℝ := eℝ.symm.toRingHom.comp eℂ.toRingHom
  let g : AlgebraicClosure ℝ →+* AlgebraicClosure ℂ := eℂ.symm.toRingHom.comp eℝ.toRingHom
  have hfg (a : AlgebraicClosure ℝ) : f (g a) = a := by simp [f, g]
  have hgf (c : AlgebraicClosure ℂ) : g (f c) = c := by simp [f, g]
  intro p hp
  let q := MvPolynomial.map f p
  have hq : ∀ U : Tensor (AlgebraicClosure ℝ) X Y Z, U.RankAtMost r → tensorEval U q = 0 := by
    intro U hU
    let U' : Tensor (AlgebraicClosure ℂ) X Y Z := fun x y z => g (U x y z)
    have h0 := hp U' (hU.map g)
    have hm := map_tensorEval_hom f U' p
    rw [h0, map_zero] at hm
    have hU' : (fun x y z => f (U' x y z)) = U := by
      funext x y z
      exact hfg _
    rwa [hU', eq_comm] at hm
  have hTq := h q hq
  have hmT := map_tensorEval_hom g (toAlgebraicClosure T) q
  rw [hTq, map_zero] at hmT
  have hmap_pq : MvPolynomial.map g q = p := by
    dsimp [q]
    rw [MvPolynomial.map_map, show g.comp f = RingHom.id _ from RingHom.ext hgf,
      MvPolynomial.map_id]
  have hT_ext : (fun x y z => g (toAlgebraicClosure T x y z)) =
      toAlgebraicClosure (fun x y z => (T x y z : ℂ)) := by
    funext x y z
    dsimp [g, toAlgebraicClosure]
    rw [eℝ.commutes (T x y z)]
    exact eℂ.symm.commutes ((T x y z : ℂ))
  rw [hmap_pq, hT_ext] at hmT
  exact hmT.symm

/-- Real `HasBorderRankLe μ r` bounds the complex `geometricBorderRank` of the complexified
coefficient tensor by `r`. -/
theorem geometricBorderRank_complexify_le_of_hasBorderRankLe {ι : Type} [Fintype ι] [DecidableEq ι]
    {μ : BilinearLaw ι} {r : ℕ} (h : HasBorderRankLe μ r) :
    geometricBorderRank (fun i j k => (coefficientTensor μ i j k : ℂ)) ≤ r :=
  geometricBorderRank_le_of_atMost
    (geometricBorderRankAtMost_complexify_of_real _ (geometricBorderRankAtMost_of_hasBorderRankLe h))

/-- Complex `RankFunctional ℂ` test for `CarriesWhole` on a real `BilinearLaw`: if a complex
rank functional on the complexified coefficient tensor strictly exceeds `cutSize μ`, then
`CarriesWhole μ` holds over `ℝ`. -/
theorem carriesWhole_of_complexSpectralValue (φ : RankFunctional ℂ)
    {ι : Type} [Fintype ι] [DecidableEq ι] {μ : BilinearLaw ι}
    (h : (cutSize μ : ℝ≥0) < φ.value (fun i j k => (coefficientTensor μ i j k : ℂ))) :
    CarriesWhole μ := by
  intro hpart
  have hgeom := geometricBorderRank_complexify_le_of_hasBorderRankLe hpart
  have hle : φ.value (fun i j k => (coefficientTensor μ i j k : ℂ)) ≤ (cutSize μ : ℝ≥0) := by
    exact_mod_cast (φ.le_asymptoticRank _).trans
      ((asymptoticRank_le_geometricBorderRank _).trans (Nat.cast_le.mpr hgeom))
  exact h.not_ge hle

/-- Real diagonal multiplier `4 - 2 cos(2π(j - i)/N)` of the double-commutator torus
Laplacian (eq. `(3)` of the note). -/
def doubleCommRealDiag (N : ℕ) [NeZero N] : Square N ℝ :=
  Matrix.of fun i j => 4 - 2 * Real.cos (2 * Real.pi * ((j - i).val : ℝ) / N)

/-- Real double-commutator torus Laplacian `Square N ℝ →ₗ[ℝ] Square N ℝ`. -/
def doubleCommRealTorusLaplacian (N : ℕ) [NeZero N] : Square N ℝ →ₗ[ℝ] Square N ℝ :=
  Whole.localLaplacian (doubleCommRealDiag N)
    (Matrix.of fun _ _ => -1) (Matrix.of fun _ _ => -1)

/-- `doubleCommRealTorusLaplacian N` annihilates the identity matrix `1`. -/
theorem doubleCommRealTorusLaplacian_one_eq_zero (N : ℕ) [NeZero N] :
    doubleCommRealTorusLaplacian N 1 = 0 := by
  ext i j
  simp only [doubleCommRealTorusLaplacian, Whole.localLaplacian, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.of_apply, Matrix.zero_apply, Matrix.one_apply, add_left_inj]
  by_cases hij : i = j
  · subst j
    simp [doubleCommRealDiag]
    norm_num
  · simp [hij]

private theorem doubleCommDiag_exp_eq_ofReal (N : ℕ) [NeZero N] (i j : Fin N) :
    ZeitlinIntegrators.doubleCommDiag N (Complex.exp (2 * Real.pi * Complex.I / N)) i j =
      (doubleCommRealDiag N i j : ℂ) := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hz : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  let d : Fin N := j - i
  have hneg : i - j = -d := by simp [d]
  have hinv_d : ζ ^ ((-d : Fin N).val) = (ζ ^ d.val)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← pow_add]
    by_cases hd0 : d.val = 0
    · have hdeq : d = 0 := Fin.ext hd0
      rw [hdeq]; simp
    · have hdne : d ≠ 0 := fun h => hd0 (congrArg Fin.val h)
      have hdneg : (-d : Fin N).val = N - d.val := by
        rw [Fin.val_neg]
        exact ite_eq_right_iff.mpr fun h => absurd h hdne
      have hsum : d.val + (-d : Fin N).val = N := by
        rw [hdneg]; exact Nat.add_sub_cancel' d.isLt.le
      rw [hsum, hz.pow_eq_one]
  let θ : ℝ := 2 * Real.pi * (d.val : ℝ) / N
  have hexp : ζ ^ d.val = Complex.exp ((θ : ℂ) * Complex.I) := by
    dsimp [ζ, θ]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hnorm : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I θ
  have hinv_star : (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ =
      star (Complex.exp ((θ : ℂ) * Complex.I)) := by
    have hsq : Complex.normSq (Complex.exp ((θ : ℂ) * Complex.I)) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
    rw [Complex.inv_def, hsq]
    norm_num
  have hsum_cos : Complex.exp ((θ : ℂ) * Complex.I) +
      (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ = ((2 * Real.cos θ : ℝ) : ℂ) := by
    let z := Complex.exp ((θ : ℂ) * Complex.I)
    change z + z⁻¹ = _
    rw [show z⁻¹ = star z from hinv_star]
    have hre : (star z : ℂ).re = z.re := Complex.conj_re z
    have him : (star z : ℂ).im = -z.im := Complex.conj_im z
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, hre]
      rw [show z.re = Real.cos θ from Complex.exp_ofReal_mul_I_re θ]
      ring
    · simp only [Complex.add_im, Complex.ofReal_im, him]
      ring
  change 4 - ζ ^ d.val - ζ ^ (i - j).val = _
  rw [hneg, hinv_d, hexp, sub_sub, hsum_cos]
  simp [doubleCommRealDiag, d, θ]

private theorem complexify_doubleCommReal_streamPolarTensor (N : ℕ) [NeZero N] :
    (fun x y z => (coefficientTensor (streamPolarLaw (doubleCommRealTorusLaplacian N)) x y z : ℂ)) =
      streamPolarTensor
        (ZeitlinIntegrators.doubleCommTorusLaplacian N
          (Complex.exp (2 * Real.pi * Complex.I / N))) := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / N)
  let ofR : Square N ℝ →+* Square N ℂ := Complex.ofRealHom.mapMatrix
  have hmapΔ (A : Square N ℝ) :
      ofR (doubleCommRealTorusLaplacian N A) =
        ZeitlinIntegrators.doubleCommTorusLaplacian N ζ (ofR A) := by
    ext i j
    change ((doubleCommRealTorusLaplacian N A i j : ℝ) : ℂ) =
      ZeitlinIntegrators.doubleCommTorusLaplacian N ζ (A.map Complex.ofRealHom) i j
    simp only [doubleCommRealTorusLaplacian, ZeitlinIntegrators.doubleCommTorusLaplacian,
      Whole.localLaplacian, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.map_apply,
      Complex.ofRealHom_eq_coe]
    rw [show ZeitlinIntegrators.doubleCommDiag N ζ i j = (doubleCommRealDiag N i j : ℂ) from
      doubleCommDiag_exp_eq_ofReal N i j]
    push_cast
    ring
  have hsingle (p : Fin N × Fin N) :
      ofR (Matrix.single p.1 p.2 (1 : ℝ)) = Matrix.single p.1 p.2 (1 : ℂ) := by
    ext i j
    change ((Matrix.single p.1 p.2 (1 : ℝ) i j : ℝ) : ℂ) = Matrix.single p.1 p.2 (1 : ℂ) i j
    by_cases h : i = p.1 ∧ j = p.2
    · rcases h with ⟨rfl, rfl⟩; simp [Matrix.single]
    · have h1 : Matrix.single p.1 p.2 (1 : ℝ) i j = 0 := by
        simp only [Matrix.single, of_apply]; split_ifs with hab
        · exact absurd ⟨hab.1.symm, hab.2.symm⟩ h
        · rfl
      have h2 : Matrix.single p.1 p.2 (1 : ℂ) i j = 0 := by
        simp only [Matrix.single, of_apply]; split_ifs with hab
        · exact absurd ⟨hab.1.symm, hab.2.symm⟩ h
        · rfl
      rw [h1, h2]
      simp
  funext x y z
  rw [coefficientTensor_streamPolarLaw]
  have heq : ((streamPolarTensor (doubleCommRealTorusLaplacian N) x y z : ℝ) : ℂ) =
      (ofR (streamPolarBilinear (doubleCommRealTorusLaplacian N)
        (Matrix.single x.1 x.2 1) (Matrix.single y.1 y.2 1))) z.1 z.2 := rfl
  rw [heq]
  simp only [streamPolarBilinear_apply, map_add, map_sub, map_mul, hmapΔ, hsingle]
  rfl

/-- Concrete real `CarriesWhole` corollary for `doubleCommRealTorusLaplacian N` at every odd
`N ≥ 521` and every `N ≡ 2 (mod 4)` with `N ≥ 514`, directly under a real `RankFunctional ℝ`
satisfying `SquareNineFourths φ`. -/
theorem doubleCommRealTorus_streamPolarLaw_carriesWhole_real (φ : RankFunctional ℝ)
    (hφ : SquareNineFourths φ) {N : ℕ} [NeZero N]
    (hN : (Even N ∧ Odd (N / 2) ∧ 512 ≤ N) ∨ (Odd N ∧ 521 ≤ N)) :
    CarriesWhole (streamPolarLaw (doubleCommRealTorusLaplacian N)) := by
  rcases hN with ⟨heven, hodd_m, h512⟩ | ⟨hodd, h521⟩
  · obtain ⟨m, rfl⟩ : ∃ m, N = 2 * m := ⟨N / 2, by rcases heven with ⟨k, rfl⟩; omega⟩
    have hdiv : (2 * m) / 2 = m := by omega
    rw [hdiv] at hodd_m
    have : NeZero m := ⟨by omega⟩
    let Δ := doubleCommRealTorusLaplacian (2 * m)
    have hΔ : Δ 1 = 0 := doubleCommRealTorusLaplacian_one_eq_zero (2 * m)
    let e : Fin ((2 * m) / 2) ≃ Fin m := finCongr hdiv
    let reidx : Square ((2 * m) / 2) ℝ →ₗ[ℝ] Square m ℝ :=
      { toFun := fun X => X.submatrix e.symm e.symm
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    obtain ⟨H₀⟩ := Whole.even_standard_torus_half_side hodd_m (doubleCommRealDiag (2 * m))
    let I := fun i : Fin ((2 * m) / 2) => Whole.parityIndex false (ZMod.finEquiv m (e i))
    let J := fun j : Fin ((2 * m) / 2) => Whole.parityIndex true (ZMod.finEquiv m (e j))
    let H : Whole.SideLift Δ I J :=
      { lift := H₀.lift.comp reidx
        rows := fun X i k => H₀.rows _ (e i) k
        cols := fun X k j => H₀.cols _ k (e j)
        block := fun X i j =>
          (H₀.block (reidx X) (e i) (e j)).trans (by
            change X (e.symm (e i)) (e.symm (e j)) = X i j
            simp) }
    exact streamPolarLaw_carriesWhole φ hφ (Or.inl ⟨⟨m, by ring⟩, h512⟩) Δ hΔ I J
      (fun i j h => by
        have hv := congrArg Fin.val h
        simp [I, J, Whole.parityIndex] at hv
        omega)
      (((Whole.parity_odd_injective (K := ℝ) (m := m)).comp
        (ZMod.finEquiv m).injective).comp e.injective)
      H
  · rcases hodd with ⟨m, rfl⟩
    let Δ := doubleCommRealTorusLaplacian (2 * m + 1)
    have hΔ : Δ 1 = 0 := doubleCommRealTorusLaplacian_one_eq_zero (2 * m + 1)
    have hdiv : (2 * m + 1) / 2 = m := by omega
    let e : Fin ((2 * m + 1) / 2) ≃ Fin m := finCongr hdiv
    let reidx : Square ((2 * m + 1) / 2) ℝ →ₗ[ℝ] Square m ℝ :=
      { toFun := fun X => X.submatrix e.symm e.symm
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    obtain ⟨H₀⟩ := Whole.odd_torus_half_side (doubleCommRealDiag (2 * m + 1))
    let H : Whole.SideLift Δ (fun i => Whole.evenRow (e i)) (fun j => Whole.oddRow (e j)) :=
      { lift := H₀.lift.comp reidx
        rows := fun X i k => H₀.rows _ (e i) k
        cols := fun X k j => H₀.cols _ k (e j)
        block := fun X i j =>
          (H₀.block (reidx X) (e i) (e j)).trans (by
            change X (e.symm (e i)) (e.symm (e j)) = X i j
            simp) }
    exact streamPolarLaw_carriesWhole φ hφ (Or.inr ⟨⟨m, rfl⟩, h521⟩) Δ hΔ
      (fun i => Whole.evenRow (e i)) (fun j => Whole.oddRow (e j))
      (fun i j h => by
        have hv := congrArg Fin.val h
        simp [Whole.evenRow, Whole.oddRow] at hv
        omega)
      (fun x y h => e.injective (by
        have hv := congrArg Fin.val h
        simp [Whole.oddRow] at hv
        exact Fin.ext (by omega)))
      H

/-- Full-parity `CarriesWhole` theorem for the real double-commutator torus law
`streamPolarLaw (doubleCommRealTorusLaplacian N)` across every even `N ≥ 512`
(including `4 ∣ N`) and every odd `N ≥ 521`, under `SquareNineFourths φ` for `φ : RankFunctional ℂ`. -/
theorem doubleCommRealTorus_streamPolarLaw_carriesWhole (φ : RankFunctional ℂ)
    (hφ : SquareNineFourths φ) {N : ℕ} [NeZero N]
    (hN : (Even N ∧ 512 ≤ N) ∨ (Odd N ∧ 521 ≤ N)) :
    CarriesWhole (streamPolarLaw (doubleCommRealTorusLaplacian N)) := by
  have hNge : 512 ≤ N := by rcases hN with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  apply carriesWhole_of_complexSpectralValue φ
  rw [complexify_doubleCommReal_streamPolarTensor N]
  have hcut : (cutSize (streamPolarLaw (doubleCommRealTorusLaplacian N)) : ℝ≥0) ≤
      ((N ^ 2 - 1 : ℕ) : ℝ≥0) := by
    exact_mod_cast streamPolarLaw_cutSize_le (by omega : 1 ≤ N)
      (doubleCommRealTorusLaplacian N) (doubleCommRealTorusLaplacian_one_eq_zero N)
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / N)) N :=
    Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  obtain ⟨_, hspec, _, _⟩ := doubleCommTorus_streamPolar_excess φ hφ hN hζ
  exact hcut.trans_lt hspec

/-! ## 4. Small-`N` Exact Controls (`N = 1`) -/

/-- Every two `1 × 1` matrices over a commutative ring commute. -/
private theorem square_one_mul_comm {K : Type*} [CommRing K] (A B : Square 1 K) :
    A * B = B * A := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_one, Fin.sum_univ_one, mul_comm]

/-- At `N = 1`, the commutator law is identically zero. -/
theorem commutatorLaw_one : commutatorLaw 1 = 0 := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => funext fun p => ?_
  change matToVec (vecToMat x * vecToMat y - vecToMat y * vecToMat x) p = 0
  rw [square_one_mul_comm (vecToMat x) (vecToMat y), sub_self]
  rfl

/-- At `N = 1`, the streamfunction-polarized bracket law is identically zero for every `Δ`. -/
theorem streamPolarLaw_one (Δ : Square 1 ℝ →ₗ[ℝ] Square 1 ℝ) : streamPolarLaw Δ = 0 := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => funext fun p => ?_
  change matToVec ((Δ (vecToMat x) * vecToMat y - vecToMat y * Δ (vecToMat x)) +
    (Δ (vecToMat y) * vecToMat x - vecToMat x * Δ (vecToMat y))) p = 0
  rw [square_one_mul_comm (Δ (vecToMat x)) (vecToMat y),
    square_one_mul_comm (Δ (vecToMat y)) (vecToMat x), sub_self, sub_self, add_zero]
  rfl

/-- The zero bilinear law on any finite index set has exact rank `0` and is `PartByPart`. -/
theorem zero_partByPart {ι : Type*} [Fintype ι] [DecidableEq ι] :
    PartByPart (0 : BilinearLaw ι) := by
  apply partByPart_of_exactRank_le_cutSize (r := 0) _ (Nat.zero_le _)
  refine ⟨0, 0, 0, fun x => ?_⟩
  ext a b
  simp [sliceMat]

/-- At `N = 1`, `commutatorLaw 1` has cut size `0`. -/
theorem commutatorLaw_one_cutSize : cutSize (commutatorLaw 1) = 0 := by
  have h := commutatorLaw_cutSize_le (le_rfl : 1 ≤ 1)
  omega

/-- At `N = 1`, `commutatorLaw 1` does NOT carry a whole (`¬ CarriesWhole (commutatorLaw 1)`). -/
theorem commutatorLaw_one_not_carriesWhole : ¬ CarriesWhole (commutatorLaw 1) := by
  rw [commutatorLaw_one]
  exact fun h => h zero_partByPart

/-- At `N = 1`, `streamPolarLaw Δ` does NOT carry a whole (`¬ CarriesWhole (streamPolarLaw Δ)`). -/
theorem streamPolarLaw_one_not_carriesWhole (Δ : Square 1 ℝ →ₗ[ℝ] Square 1 ℝ) :
    ¬ CarriesWhole (streamPolarLaw Δ) := by
  rw [streamPolarLaw_one Δ]
  exact fun h => h zero_partByPart

end ThresholdsAndCarriesWhole

end

end Unification.ZeitlinExcess

#print axioms Unification.ZeitlinExcess.doubleCommSymbol_centered_bounds
#print axioms Unification.ZeitlinExcess.doubleCommSymbol_eq_zero_iff_centeredSymbol_eq_zero
#print axioms Unification.ZeitlinExcess.vecToMat_single
#print axioms Unification.ZeitlinExcess.matToVec_single
#print axioms Unification.ZeitlinExcess.commutatorBilinear_apply
#print axioms Unification.ZeitlinExcess.streamPolarBilinear_apply
#print axioms Unification.ZeitlinExcess.commutatorLaw_matToVec
#print axioms Unification.ZeitlinExcess.streamPolarLaw_matToVec
#print axioms Unification.ZeitlinExcess.commutatorBilinear_scalar_left
#print axioms Unification.ZeitlinExcess.commutatorBilinear_scalar_right
#print axioms Unification.ZeitlinExcess.streamPolarBilinear_scalar_left
#print axioms Unification.ZeitlinExcess.streamPolarBilinear_scalar_right
#print axioms Unification.ZeitlinExcess.trace_commutatorBilinear
#print axioms Unification.ZeitlinExcess.trace_streamPolarBilinear
#print axioms Unification.ZeitlinExcess.finrank_ker_traceLinearMap
#print axioms Unification.ZeitlinExcess.flattening_ranks_le_sq_sub_one
#print axioms Unification.ZeitlinExcess.cutSize_le_sq_sub_one
#print axioms Unification.ZeitlinExcess.commutatorLaw_scalar_and_trace
#print axioms Unification.ZeitlinExcess.streamPolarLaw_scalar_and_trace
#print axioms Unification.ZeitlinExcess.commutatorLaw_cutSize_le
#print axioms Unification.ZeitlinExcess.streamPolarLaw_cutSize_le
#print axioms Unification.ZeitlinExcess.commutatorBilinear_flattening_ranks_le
#print axioms Unification.ZeitlinExcess.streamPolarBilinear_flattening_ranks_le
#print axioms Unification.ZeitlinExcess.sum_zpow_fin_eq_zero_of_not_dvd
#print axioms Unification.ZeitlinExcess.centeredLaplacian_one_eq_zero
#print axioms Unification.ZeitlinExcess.coefficientTensor_matMulLaw
#print axioms Unification.ZeitlinExcess.coefficientTensor_commutatorLaw
#print axioms Unification.ZeitlinExcess.coefficientTensor_streamPolarLaw
#print axioms Unification.ZeitlinExcess.spectralValue_traceMulTensor
#print axioms Unification.ZeitlinExcess.tensorRot_traceMulTensor
#print axioms Unification.ZeitlinExcess.cyclicMean_tensorRot
#print axioms Unification.ZeitlinExcess.cyclicMean_matrixMulTensor_square
#print axioms Unification.ZeitlinExcess.cyclic_product_matrixMulTensor
#print axioms Unification.ZeitlinExcess.cyclicMean_cyclicInvariant
#print axioms Unification.ZeitlinExcess.cyclicMean_squareNineFourths
#print axioms Unification.ZeitlinExcess.SquareNineFourths.of_rectangular
#print axioms Unification.ZeitlinExcess.rectangular_cyclic_lower_bound
#print axioms Unification.ZeitlinExcess.matrixMulTensor_eq_restrict_of_bilinear
#print axioms Unification.ZeitlinExcess.spectralValue_matrixMul_le_of_restrict
#print axioms Unification.ZeitlinExcess.spectralValue_matrixMul_le_commutatorTensor
#print axioms Unification.ZeitlinExcess.commutatorLaw_spectralValue_ge_cyclic
#print axioms Unification.ZeitlinExcess.commutatorLaw_cyclicMean_spectralValue_ge
#print axioms Unification.ZeitlinExcess.spectralValue_matrixMul_le_streamPolarTensor
#print axioms Unification.ZeitlinExcess.streamPolarLaw_spectralValue_ge
#print axioms Unification.ZeitlinExcess.streamPolarTensor_spectralValue_ge
#print axioms Unification.ZeitlinExcess.zeitlinField_polar_eq_streamPolarBilinear
#print axioms Unification.ZeitlinExcess.spectralValue_matrixMul_le_doubleCommTorus_streamPolar
#print axioms Unification.ZeitlinExcess.spectralValue_matrixMul_le_doubleCommTorus_vorticityPolar
#print axioms Unification.ZeitlinExcess.doubleCommTorus_streamPolar_spectralValue_ge
#print axioms Unification.ZeitlinExcess.lt_rpow_div_of_pow_lt
#print axioms Unification.ZeitlinExcess.commutator_threshold_pow_lt
#print axioms Unification.ZeitlinExcess.commutator_threshold_rpow_lt
#print axioms Unification.ZeitlinExcess.commutatorLaw_carriesWhole_of_ge_64
#print axioms Unification.ZeitlinExcess.log_ratio_bounds
#print axioms Unification.ZeitlinExcess.logLo_le_and_le_logHi
#print axioms Unification.ZeitlinExcess.log_sq_sub_one_le
#print axioms Unification.ZeitlinExcess.rectBenchmark_ge_of_bounds
#print axioms Unification.ZeitlinExcess.rectBenchmark_gt_log_cut_add_margin
#print axioms Unification.ZeitlinExcess.rectBenchmark_gt_log_cut
#print axioms Unification.ZeitlinExcess.commutatorLaw_carriesWhole_of_ge_57
#print axioms Unification.ZeitlinExcess.streamPolar_even_pow_lt
#print axioms Unification.ZeitlinExcess.streamPolar_odd_pow_lt
#print axioms Unification.ZeitlinExcess.streamPolar_threshold_sharp
#print axioms Unification.ZeitlinExcess.streamPolar_threshold_rpow_lt
#print axioms Unification.ZeitlinExcess.streamPolar_threshold_real_div_rpow_lt
#print axioms Unification.ZeitlinExcess.streamPolarLaw_carriesWhole
#print axioms Unification.ZeitlinExcess.odd_torus_streamPolarLaw_carriesWhole
#print axioms Unification.ZeitlinExcess.even_centeredLaplacian_streamPolar_excess
#print axioms Unification.ZeitlinExcess.odd_centeredLaplacian_streamPolar_excess
#print axioms Unification.ZeitlinExcess.doubleCommTorus_streamPolar_excess
#print axioms Unification.ZeitlinExcess.doubleCommTorus_vorticityPolar_excess
#print axioms Unification.ZeitlinExcess.map_tensorEval_hom
#print axioms Unification.ZeitlinExcess.geometricBorderRankAtMost_complexify_of_real
#print axioms Unification.ZeitlinExcess.geometricBorderRank_complexify_le_of_hasBorderRankLe
#print axioms Unification.ZeitlinExcess.carriesWhole_of_complexSpectralValue
#print axioms Unification.ZeitlinExcess.doubleCommRealTorusLaplacian_one_eq_zero
#print axioms Unification.ZeitlinExcess.doubleCommDiag_exp_eq_ofReal
#print axioms Unification.ZeitlinExcess.complexify_doubleCommReal_streamPolarTensor
#print axioms Unification.ZeitlinExcess.doubleCommRealTorus_streamPolarLaw_carriesWhole_real
#print axioms Unification.ZeitlinExcess.doubleCommRealTorus_streamPolarLaw_carriesWhole
#print axioms Unification.ZeitlinExcess.square_one_mul_comm
#print axioms Unification.ZeitlinExcess.commutatorLaw_one
#print axioms Unification.ZeitlinExcess.streamPolarLaw_one
#print axioms Unification.ZeitlinExcess.zero_partByPart
#print axioms Unification.ZeitlinExcess.commutatorLaw_one_cutSize
#print axioms Unification.ZeitlinExcess.commutatorLaw_one_not_carriesWhole
#print axioms Unification.ZeitlinExcess.streamPolarLaw_one_not_carriesWhole
