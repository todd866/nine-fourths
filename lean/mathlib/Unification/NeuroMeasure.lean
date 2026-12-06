import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Unification.DimensionEstimateLimit
import Unification.Landauer

/-!
# Measurement Layer for Multiscale Neural and Imaging Dimensionality Tests

This module formalizes the mathematical properties of the measurement operators and statistical
controls for human 3T fast multiband fMRI, simultaneous EEG–fMRI, and
cellular two-photon / super-resolution imaging of neuron–astrocyte populations.

Every core estimator and operator is provided in **both**:
- a **computable rational (`ℚ`) version** (suitable for `#eval` golden-vector export checked by
  Rust implementations), and
- an **analytic real/complex (`ℝ`, `ℂ`) version** with full proofs over Mathlib, connected by
  exact cast-agreement lemmas.

## Epistemic status (proved mathematics vs. CONJECTURE)

- **Proved mathematics (this file):** algebraic, spectral, linear-algebraic, finite-probability,
  and finite-DFT identities and countermodels for participation ratio (`PR`), residual PR (`M2`),
  top-mode share (`M3`), linear time-invariant (LTI) temporal filtering, temporal subsampling,
  split-half cross-validated covariance / cvPCA, phase-randomised DFT surrogates, and joint
  finite-record dimension ceilings bridging to `Unification.DimensionEstimateLimit`.
- **Physics / biology identifications (`CONJECTURE`):** interpreting slow waking neural/astrocytic
  activity as a high-dimensional functional state space, fast gamma bursts as low-dimensional
  record contractions, astrocytes / gap-junction syncytia as controlling the slow high-dimensional
  layer, or BOLD covariance as a direct readout of biological effective dimension are empirical
  hypotheses (`CONJECTURE`), not consequences of the measurement theorems alone.
- **Terminology:** biological variability is never called "noise"; split-half
  decomposition separates the **shared component** reproduced across halves from **variation
  independent across halves** (non-shared variation, including instrumentation thermal variance).

## Main results

0. **Computable rational layer (`prListQ`, `prVecQ`, `prMatrixQ`, `residualPrListQ`,
   `topShareListQ`, `centerColsQ`, `sampleCovQ`, `circConvMatrixQ`, `causalConvMatrixQ`,
   `subsampleMatrixQ`, `crossCovQ`, `cvVarQ`, `QComplex`, `dft4Q`, `correlationSumQ`):**
   computable definitions over `ℚ` with exact casting theorems to `ℝ` and `ℂ`.
1. **Participation ratio (`one_le_prVec`, `prVec_le_supportCard`, `prMatrix_bounds`,
   `prVec_eq_r_of_equal_nonzero`, `prVec_smul`, `prMatrix_smul`, `prVec_snoc_gt_iff`,
   `prVec_snoc_mean_active_gt`, `prVec_snoc_equal_of_uniform`, `continuousAt_prVec`,
   `continuousAt_prMatrix`, `residualPrVec_invariant_under_leading_mode`):**
   `1 ≤ PR ≤ rank ≤ N`; `PR = r` for `r` equal nonzero eigenvalues; scale invariance; exact
   criterion and monotonicity under adding an independent equal-variance direction; continuity on
   nonzero spectra and matrices; invariance of M2 residual PR to an arbitrarily large leading mode.
2. **Haemodynamic LTI filtering and temporal subsampling (`rank_ltiFilter_le`,
   `temporalGram_ltiFilter`, `spatialGram_ltiFilter`, `prMatrix_gram_eq_temporalGram`,
   `dft_circConv`, `crossSpectrum_circConv`, `spatialGram_circConv_dft`,
   `ltiFilter_pr_can_decrease_and_increase`, `rank_subsample_le`,
   `subsample_pr_can_decrease_and_increase`):**
   filtering per channel with a shared kernel `K` never increases rank, conjugates temporal Gram
   as `K G Kᵀ` (preserving PR equality with spatial covariance `Xᵀ Kᵀ K X`) and scales each DFT
   cross-spectral bin by `|ĥ(f)|²`; explicit rational countermodels prove PR can either decrease
   or increase under the exact same positive unit-sum low-pass kernel and under regular `2×`
   temporal subsampling (confounds to control, not one-sided biases).
3. **Split-half cross-validated PCA (`SplitHalfModel`, `SplitHalfModel.ofProductSpace`,
   `expect_crossCov_eq_sharedCov`, `expect_empiricalCrossCov_eq_sharedCov`,
   `expect_cvVar_eq_sharedQuadForm`, `expect_cvSpectrum_eq_sharedEigenvalue`,
   `expect_cvVar_eq_zero_of_no_shared`, `expect_withinVar_ge_sharedQuadForm`):**
   over any finite probability space (`Unification.Landauer.ProbDist`) where non-shared parts are
   mean zero and independent across halves, the expected cross-covariance equals the shared
   covariance and the cvPCA spectrum is unbiased for the shared spectrum, while within-half
   covariance is inflated by non-shared variance.
4. **Phase-randomised DFT surrogates (`idft_dft`, `dft_idft`, `dft_phaseSurrogate`,
   `powerSpectrum_phaseSurrogate`, `wiener_khinchin`, `circAutocorr_phaseSurrogate`,
   `crossSpectrum_shared_phaseSurrogate`, `circCrossCorr_shared_phaseSurrogate`,
   `expect_crossSpectrum_indep_phases_eq_zero`,
   `expect_crossSpectrum_indep_conjSymm_eq_zero`):**
   conjugate-symmetric unit phase randomisation preserves each channel's power spectrum and
   circular autocorrelation exactly; applying the same phases across channels preserves all
   cross-spectra and lagged cross-correlations; independent uniform phases per channel drive the
   expected cross-spectrum to zero at every bin.
5. **Bridge to `Unification.DimensionEstimateLimit` (`rank_centerCols_le`,
   `prMatrix_sampleCov_le_min`, `finite_record_dimension_ceilings`,
   `subsampled_record_ceilings_le`, `correlationSumQ_cast_eq`):**
   a finite `T × P` recording faces simultaneous linear (`PR ≤ min (T - 1) P`) and nonlinear
   Eckmann–Ruelle (`logLogSlope ≤ log(T² / 2) / log ρ`, `≤ 2 log₁₀ T` per decade) ceilings, both
   tightening monotonically under temporal subsampling.
-/

namespace Unification.NeuroMeasure

open Finset Matrix
open scoped BigOperators

/-! ### Section 0: Modular Index Helpers and Computable Rational Primitives -/

section ComputableQ

/-- Modular addition `(a + b) mod T` on `Fin T` for `0 < T`. -/
def modAdd {T : ℕ} (hT : 0 < T) (a b : Fin T) : Fin T :=
  ⟨(a.val + b.val) % T, Nat.mod_lt _ hT⟩

/-- Modular subtraction `(a - b) mod T` on `Fin T` for `0 < T`. -/
def modSub {T : ℕ} (hT : 0 < T) (a b : Fin T) : Fin T :=
  ⟨(a.val + T - b.val) % T, Nat.mod_lt _ hT⟩

/-- Modular negation `(-a) mod T` on `Fin T` for `0 < T`. -/
def modNeg {T : ℕ} (hT : 0 < T) (a : Fin T) : Fin T :=
  ⟨(T - a.val) % T, Nat.mod_lt _ hT⟩

theorem modNeg_modNeg {T : ℕ} (hT : 0 < T) (a : Fin T) :
    modNeg hT (modNeg hT a) = a := by
  ext
  simp only [modNeg]
  by_cases ha : a.val = 0
  · simp [ha]
  · have hlt : T - a.val < T := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hsub : T - (T - a.val) = a.val := by omega
    rw [hsub, Nat.mod_eq_of_lt a.isLt]

theorem modAdd_modSub_cancel {T : ℕ} (hT : 0 < T) (a b : Fin T) :
    modAdd hT (modSub hT a b) b = a := by
  ext
  simp only [modAdd, modSub]
  have hle : b.val ≤ a.val + T := by omega
  calc
    ((a.val + T - b.val) % T + b.val) % T
        = (a.val + T - b.val + b.val) % T := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    _ = (a.val + T) % T := by rw [Nat.sub_add_cancel hle]
    _ = a.val % T := Nat.add_mod_right a.val T
    _ = a.val := Nat.mod_eq_of_lt a.isLt

theorem modSub_modAdd_cancel {T : ℕ} (hT : 0 < T) (a b : Fin T) :
    modSub hT (modAdd hT a b) b = a := by
  ext
  simp only [modAdd, modSub]
  have h1 : (a.val + b.val) % T + T - b.val = (a.val + b.val) % T + (T - b.val) := by omega
  rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : a.val + b.val + (T - b.val) = a.val + T := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]

/-- Computable rational participation ratio on an eigenvalue list:
`PR(λ) = (∑ λ_i)² / ∑ λ_i²` (returns `0` when the denominator vanishes). -/
def prListQ (lam : List ℚ) : ℚ :=
  let s1 := lam.sum
  let s2 := (lam.map (fun x => x ^ 2)).sum
  (s1 ^ 2) / s2

/-- Computable rational residual participation ratio (metric `M2`):
participation ratio of the spectrum after removing the leading mode `λ₁`. -/
def residualPrListQ (lam : List ℚ) : ℚ :=
  match lam with
  | [] => 0
  | _ :: tail => prListQ tail

/-- Computable rational top-mode variance share (metric `M3` top share):
`λ₁ / ∑ λ_i`. -/
def topShareListQ (lam : List ℚ) : ℚ :=
  match lam with
  | [] => 0
  | head :: _ => head / lam.sum

/-- Computable rational participation ratio on a finite vector `Fin N → ℚ`. -/
def prVecQ {N : ℕ} (lam : Fin N → ℚ) : ℚ :=
  (∑ i : Fin N, lam i) ^ 2 / ∑ i : Fin N, (lam i) ^ 2

/-- Computable rational number of nonzero entries of a vector `Fin N → ℚ`. -/
def supportCardQ {N : ℕ} (lam : Fin N → ℚ) : ℕ :=
  (Finset.univ.filter (fun i : Fin N => lam i ≠ 0)).card

/-- Computable rational squared Frobenius norm `∑ i, ∑ j, (A i j)²`. -/
def frobNormSqQ {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℚ) : ℚ :=
  ∑ i : Fin M, ∑ j : Fin N, (A i j) ^ 2

/-- Computable rational participation ratio of a square matrix `C : Matrix (Fin N) (Fin N) ℚ`:
`PR(C) = (tr C)² / tr(C²)`. -/
def prMatrixQ {N : ℕ} (C : Matrix (Fin N) (Fin N) ℚ) : ℚ :=
  (C.trace) ^ 2 / (C * C).trace

/-- For a symmetric rational matrix (`Cᵀ = C`), `tr(C²)` equals the squared Frobenius norm. -/
theorem trace_mul_self_eq_frobNormSqQ {N : ℕ} (C : Matrix (Fin N) (Fin N) ℚ) (hSym : Cᵀ = C) :
    (C * C).trace = frobNormSqQ C := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, frobNormSqQ]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hji : C j i = C i j := by
    have := congrFun (congrFun hSym i) j
    simpa [Matrix.transpose_apply] using this
  rw [hji, sq]

/-- Symmetric rational matrix PR matches the trace² / Frobenius² formula used in `dimension.py`. -/
theorem prMatrixQ_eq_frob {N : ℕ} (C : Matrix (Fin N) (Fin N) ℚ) (hSym : Cᵀ = C) :
    prMatrixQ C = (C.trace) ^ 2 / frobNormSqQ C := by
  rw [prMatrixQ, trace_mul_self_eq_frobNormSqQ C hSym]

/-- Column-centering of a rational data matrix `X : Matrix (Fin T) (Fin P) ℚ`
(rows = time points `T`, columns = channels/parcels `P`). -/
def centerColsQ {T P : ℕ} (X : Matrix (Fin T) (Fin P) ℚ) : Matrix (Fin T) (Fin P) ℚ :=
  fun t p => X t p - (1 / (T : ℚ)) * ∑ s : Fin T, X s p

/-- Unnormalized spatial Gram matrix `Xᵀ * X` over `ℚ`. -/
def spatialGramQ {T P : ℕ} (X : Matrix (Fin T) (Fin P) ℚ) : Matrix (Fin P) (Fin P) ℚ :=
  Xᵀ * X

/-- Unnormalized temporal Gram matrix `X * Xᵀ` over `ℚ`. -/
def temporalGramQ {T P : ℕ} (X : Matrix (Fin T) (Fin P) ℚ) : Matrix (Fin T) (Fin T) ℚ :=
  X * Xᵀ

/-- Centered rational sample covariance `(1 / T) • (Xcᵀ * Xc)` over `ℚ`. -/
def sampleCovQ {T P : ℕ} (X : Matrix (Fin T) (Fin P) ℚ) : Matrix (Fin P) (Fin P) ℚ :=
  let Xc := centerColsQ X
  (1 / (T : ℚ)) • (Xcᵀ * Xc)

/-- Computable circular LTI convolution matrix `K` for kernel `h : Fin T → ℚ` (`0 < T`):
`(K * X) t p = ∑ s, h ((t - s) mod T) * X s p`. -/
def circConvMatrixQ {T : ℕ} (hT : 0 < T) (h : Fin T → ℚ) : Matrix (Fin T) (Fin T) ℚ :=
  fun t s => h (modSub hT t s)

/-- Computable causal finite-horizon LTI convolution matrix `K` for kernel `h : Fin T → ℚ`:
`(K * X) t p = ∑_{s ≤ t} h (t - s) * X s p`. -/
def causalConvMatrixQ {T : ℕ} (h : Fin T → ℚ) : Matrix (Fin T) (Fin T) ℚ :=
  fun t s => if hs : s.val ≤ t.val then h ⟨t.val - s.val, by omega⟩ else 0

/-- Computable temporal subsampling matrix selecting time indices `idx : Fin T' → Fin T`:
`(subsampleMatrixQ idx * X) t' p = X (idx t') p`. -/
def subsampleMatrixQ {T' T : ℕ} (idx : Fin T' → Fin T) : Matrix (Fin T') (Fin T) ℚ :=
  fun t' t => if t = idx t' then 1 else 0

theorem subsampleMatrixQ_mul_apply {T' T P : ℕ} (idx : Fin T' → Fin T)
    (X : Matrix (Fin T) (Fin P) ℚ) (t' : Fin T') (p : Fin P) :
    (subsampleMatrixQ idx * X) t' p = X (idx t') p := by
  simp [Matrix.mul_apply, subsampleMatrixQ]

/-- Computable rational finite probability distribution on a finite type `Ω`. -/
structure ProbDistQ (Ω : Type*) [Fintype Ω] where
  /-- Rational probability mass of each state. -/
  prob : Ω → ℚ
  /-- Nonnegativity of probability weights. -/
  nonneg : ∀ ω : Ω, 0 ≤ prob ω
  /-- Total probability sums to `1`. -/
  sum_eq_one : ∑ ω : Ω, prob ω = 1

/-- Computable rational expectation under `p : ProbDistQ Ω`. -/
def expectQ {Ω : Type*} [Fintype Ω] (p : ProbDistQ Ω) (f : Ω → ℚ) : ℚ :=
  ∑ ω : Ω, p.prob ω * f ω

/-- Computable rational cross-covariance `(1 / T) • (X₁ᵀ * X₂)` between two halves. -/
def crossCovQ {T P : ℕ} (X₁ X₂ : Matrix (Fin T) (Fin P) ℚ) : Matrix (Fin P) (Fin P) ℚ :=
  (1 / (T : ℚ)) • (X₁ᵀ * X₂)

/-- Computable rational cross-validated variance along projection vector `u : Fin P → ℚ`. -/
def cvVarQ {T P : ℕ} (X₁ X₂ : Matrix (Fin T) (Fin P) ℚ) (u : Fin P → ℚ) : ℚ :=
  (1 / (T : ℚ)) * ∑ t : Fin T, (∑ p : Fin P, X₁ t p * u p) * (∑ p : Fin P, X₂ t p * u p)

theorem cvVarQ_eq_quadForm {T P : ℕ} (X₁ X₂ : Matrix (Fin T) (Fin P) ℚ) (u : Fin P → ℚ) :
    cvVarQ X₁ X₂ u = dotProduct u ((crossCovQ X₁ X₂).mulVec u) := by
  simp only [cvVarQ, crossCovQ, dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, smul_eq_mul]
  have h1 :
      ∑ i : Fin P, u i * ∑ j : Fin P, ((1 / (T : ℚ)) * ∑ t : Fin T, X₁ t i * X₂ t j) * u j =
        (1 / (T : ℚ)) * ∑ t : Fin T, (∑ i : Fin P, X₁ t i * u i) * (∑ j : Fin P, X₂ t j * u j) := by
    calc
      ∑ i : Fin P, u i * ∑ j : Fin P, ((1 / (T : ℚ)) * ∑ t : Fin T, X₁ t i * X₂ t j) * u j
          = ∑ i : Fin P, ∑ j : Fin P, ∑ t : Fin T,
              (1 / (T : ℚ)) * ((X₁ t i * u i) * (X₂ t j * u j)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hstep :
                u i * (((1 / (T : ℚ)) * ∑ t : Fin T, X₁ t i * X₂ t j) * u j) =
                  (u i * (1 / (T : ℚ)) * u j) * ∑ t : Fin T, X₁ t i * X₂ t j := by ring
            rw [hstep, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => by ring
      _ = ∑ i : Fin P, ∑ t : Fin T, ∑ j : Fin P,
              (1 / (T : ℚ)) * ((X₁ t i * u i) * (X₂ t j * u j)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ t : Fin T, ∑ i : Fin P, ∑ j : Fin P,
              (1 / (T : ℚ)) * ((X₁ t i * u i) * (X₂ t j * u j)) :=
            Finset.sum_comm
      _ = (1 / (T : ℚ)) * ∑ t : Fin T, (∑ i : Fin P, X₁ t i * u i) * (∑ j : Fin P, X₂ t j * u j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
  exact h1.symm

/-- Computable Gaussian rationals `ℚ[i]` for exact DFT / surrogate evaluation with `#eval`
(exact at 4-point DFT roots `{1, -i, -1, i}` and unit rational phases on the Pythagorean circle). -/
structure QComplex where
  /-- Real part in `ℚ`. -/
  re : ℚ
  /-- Imaginary part in `ℚ`. -/
  im : ℚ
  deriving DecidableEq, Repr

namespace QComplex

/-- Embed a rational number into `QComplex`. -/
def ofRat (q : ℚ) : QComplex := ⟨q, 0⟩

/-- Addition of Gaussian rationals. -/
def add (a b : QComplex) : QComplex := ⟨a.re + b.re, a.im + b.im⟩

/-- Multiplication of Gaussian rationals. -/
def mul (a b : QComplex) : QComplex :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

/-- Complex conjugation on `QComplex`. -/
def conj (a : QComplex) : QComplex := ⟨a.re, -a.im⟩

/-- Squared modulus `re² + im²` in `ℚ`. -/
def normSq (a : QComplex) : ℚ := a.re ^ 2 + a.im ^ 2

/-- Scalar multiplication by `ℚ`. -/
def smul (c : ℚ) (a : QComplex) : QComplex := ⟨c * a.re, c * a.im⟩

/-- Sum of a finite family of Gaussian rationals. -/
def sum {ι : Type*} [Fintype ι] (f : ι → QComplex) : QComplex :=
  ⟨∑ i : ι, (f i).re, ∑ i : ι, (f i).im⟩

/-- Cast a Gaussian rational to `ℂ`. -/
noncomputable def toComplex (a : QComplex) : ℂ :=
  (a.re : ℂ) + (a.im : ℂ) * Complex.I

theorem toComplex_ofRat (q : ℚ) : (ofRat q).toComplex = (q : ℂ) := by
  simp [ofRat, toComplex]

theorem toComplex_add (a b : QComplex) : (add a b).toComplex = a.toComplex + b.toComplex := by
  simp only [add, toComplex, Rat.cast_add]
  ring

theorem toComplex_mul (a b : QComplex) : (mul a b).toComplex = a.toComplex * b.toComplex := by
  simp only [mul, toComplex, Rat.cast_sub, Rat.cast_add, Rat.cast_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem toComplex_conj (a : QComplex) : (conj a).toComplex = starRingEnd ℂ a.toComplex := by
  simp only [conj, toComplex, map_add, map_mul, Complex.conj_I, Rat.cast_neg]
  have hre : starRingEnd ℂ (a.re : ℂ) = (a.re : ℂ) := by
    rw [← Complex.ofReal_ratCast, Complex.conj_ofReal]
  have him : starRingEnd ℂ (a.im : ℂ) = (a.im : ℂ) := by
    rw [← Complex.ofReal_ratCast, Complex.conj_ofReal]
  rw [hre, him]
  ring

theorem toComplex_normSq (a : QComplex) :
    (a.normSq : ℝ) = ‖a.toComplex‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : a.toComplex.re = (a.re : ℝ) := by
    simp [toComplex]
  have him : a.toComplex.im = (a.im : ℝ) := by
    simp [toComplex]
  rw [hre, him, normSq]
  push_cast
  ring

end QComplex

/-- Exact 4th root of unity `(-i)^m` in `QComplex`, matching `exp(-2πi m / 4)`. -/
def dft4RootQ (m : ℕ) : QComplex :=
  match m % 4 with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, -1⟩
  | 2 => ⟨-1, 0⟩
  | _ => ⟨0, 1⟩

/-- Computable 4-point DFT over `ℚ` / `QComplex`. -/
def dft4Q (x : Fin 4 → ℚ) (f : Fin 4) : QComplex :=
  QComplex.sum (fun t : Fin 4 => QComplex.smul (x t) (dft4RootQ (t.val * f.val)))

/-- Computable 4-point inverse DFT over `QComplex`. -/
def idft4Q (X : Fin 4 → QComplex) (t : Fin 4) : QComplex :=
  QComplex.smul (1 / 4)
    (QComplex.sum (fun f : Fin 4 => QComplex.mul (X f) (QComplex.conj (dft4RootQ (t.val * f.val)))))

/-- Computable 4-point phase-randomised surrogate (taking the real part after applying `φ`). -/
def phaseSurrogate4Q (φ : Fin 4 → QComplex) (x : Fin 4 → ℚ) : Fin 4 → ℚ :=
  fun t => (idft4Q (fun f => QComplex.mul (φ f) (dft4Q x f)) t).re

/-- Computable circular autocorrelation `∑ t, x ((t + τ) mod T) * x t` over `ℚ`. -/
def circAutocorrQ {T : ℕ} (hT : 0 < T) (x : Fin T → ℚ) (τ : Fin T) : ℚ :=
  ∑ t : Fin T, x (modAdd hT t τ) * x t

/-- Computable rational correlation sum `C(√rSq)` for a finite table of `N` points in `ℚ^D`:
the fraction of ordered pairs `(i, j)` with `pts i ≠ pts j` and squared Euclidean distance
`∑ d, (pts i d - pts j d)² ≤ rSq`. -/
def correlationSumQ {N D : ℕ} (pts : Fin N → Fin D → ℚ) (rSq : ℚ) : ℚ :=
  let close :=
    (Finset.univ ×ˢ (Finset.univ : Finset (Fin N))).filter
      (fun p : Fin N × Fin N =>
        pts p.1 ≠ pts p.2 ∧ ∑ d : Fin D, (pts p.1 d - pts p.2 d) ^ 2 ≤ rSq)
  (close.card : ℚ) / (N : ℚ) ^ 2

end ComputableQ

/-! ### Section 1: Participation Ratio (`PR`) on Eigenvalue Vectors and PSD Matrices -/

section ParticipationRatio

/-- Participation ratio of a finite real vector `lam : Fin N → ℝ`:
`PR(λ) = (∑ λ_i)² / ∑ λ_i²`. -/
noncomputable def prVec {N : ℕ} (lam : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, lam i) ^ 2 / ∑ i : Fin N, (lam i) ^ 2

/-- Number of nonzero coordinates of `lam : Fin N → ℝ`. -/
noncomputable def supportCard {N : ℕ} (lam : Fin N → ℝ) : ℕ :=
  open Classical in
  (Finset.univ.filter (fun i : Fin N => lam i ≠ 0)).card

/-- Participation ratio of a real square matrix `C : Matrix (Fin N) (Fin N) ℝ`:
`PR(C) = (tr C)² / tr(C²)`. -/
noncomputable def prMatrix {N : ℕ} (C : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  (C.trace) ^ 2 / (C * C).trace

/-- Residual participation ratio (metric `M2`) for a spectrum `lam : Fin (N + 1) → ℝ`:
participation ratio after dropping coordinate `0` (the leading shared mode). -/
noncomputable def residualPrVec {N : ℕ} (lam : Fin (N + 1) → ℝ) : ℝ :=
  prVec (fun i : Fin N => lam i.succ)

/-- Exact cast agreement between rational `prVecQ` and real `prVec`. -/
theorem prVecQ_cast_eq {N : ℕ} (lam : Fin N → ℚ) :
    (prVecQ lam : ℝ) = prVec (fun i => (lam i : ℝ)) := by
  simp [prVecQ, prVec]

/-- Exact cast agreement between rational `prMatrixQ` and real `prMatrix`. -/
theorem prMatrixQ_cast_eq {N : ℕ} (C : Matrix (Fin N) (Fin N) ℚ) :
    (prMatrixQ C : ℝ) = prMatrix (C.map (Rat.cast : ℚ → ℝ)) := by
  simp only [prMatrixQ, prMatrix, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply]
  push_cast
  rfl

/-- For a real symmetric matrix (`Cᵀ = C`), `tr(C²) = ∑ i, ∑ j, (C i j)²`. -/
theorem trace_mul_self_eq_frob {N : ℕ} (C : Matrix (Fin N) (Fin N) ℝ) (hSym : Cᵀ = C) :
    (C * C).trace = ∑ i : Fin N, ∑ j : Fin N, (C i j) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hji : C j i = C i j := by
    have := congrFun (congrFun hSym i) j
    simpa [Matrix.transpose_apply] using this
  rw [hji, sq]

/-- Symmetric matrix PR equals `(tr C)² / ‖C‖_F²`. -/
theorem prMatrix_eq_frob {N : ℕ} (C : Matrix (Fin N) (Fin N) ℝ) (hSym : Cᵀ = C) :
    prMatrix C = (C.trace) ^ 2 / ∑ i : Fin N, ∑ j : Fin N, (C i j) ^ 2 := by
  rw [prMatrix, trace_mul_self_eq_frob C hSym]

/-- For a nonnegative vector `lam` with at least one positive entry, `∑ (lam i)² > 0`. -/
theorem sum_sq_pos_of_exists_pos {N : ℕ} {lam : Fin N → ℝ}
    (hpos : ∃ i : Fin N, 0 < lam i) :
    0 < ∑ i : Fin N, (lam i) ^ 2 := by
  rcases hpos with ⟨i₀, hi₀⟩
  exact Finset.sum_pos' (fun i _ => sq_nonneg (lam i)) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos hi₀⟩

/-- For a nonnegative vector `lam`, `∑ (lam i)² ≤ (∑ lam i)²`. -/
theorem sum_sq_le_sq_sum {N : ℕ} {lam : Fin N → ℝ} (hnn : ∀ i : Fin N, 0 ≤ lam i) :
    ∑ i : Fin N, (lam i) ^ 2 ≤ (∑ i : Fin N, lam i) ^ 2 := by
  have hsq : (∑ i : Fin N, lam i) ^ 2 = ∑ i : Fin N, ∑ j : Fin N, lam i * lam j := by
    rw [sq, Finset.sum_mul_sum]
  rw [hsq]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun j => lam i * lam j)
    (fun j _ => mul_nonneg (hnn i) (hnn j)) (Finset.mem_univ i)

/-- **PR lower bound (`1 ≤ PR`):** for any nonnegative spectrum with at least one positive
eigenvalue, `1 ≤ prVec lam`. -/
theorem one_le_prVec {N : ℕ} {lam : Fin N → ℝ}
    (hnn : ∀ i : Fin N, 0 ≤ lam i) (hpos : ∃ i : Fin N, 0 < lam i) :
    1 ≤ prVec lam := by
  rw [prVec, one_le_div (sum_sq_pos_of_exists_pos hpos)]
  exact sum_sq_le_sq_sum hnn

/-- **PR upper bound by support size (`PR ≤ rank`):** for any real spectrum `lam`,
`prVec lam ≤ supportCard lam`. -/
theorem prVec_le_supportCard {N : ℕ} (lam : Fin N → ℝ) :
    prVec lam ≤ (supportCard lam : ℝ) := by
  classical
  let S : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => lam i ≠ 0)
  have hcard : supportCard lam = S.card := by
    unfold supportCard
    congr 1
  rw [hcard, prVec]
  have hsum1 : ∑ i : Fin N, lam i = ∑ i ∈ S, (1 : ℝ) * lam i := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun i : Fin N => lam i ≠ 0) Finset.univ)]
    · refine Finset.sum_congr rfl fun i _ => by ring
    · intro i _ hi
      have h0 : lam i = 0 := by
        by_contra hne
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      simp [h0]
  have hsum2 : ∑ i : Fin N, (lam i) ^ 2 = ∑ i ∈ S, (lam i) ^ 2 := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun i : Fin N => lam i ≠ 0) Finset.univ)]
    intro i _ hi
    have h0 : lam i = 0 := by
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    simp [h0]
  have hcs : (∑ i ∈ S, (1 : ℝ) * lam i) ^ 2 ≤
      (∑ _i ∈ S, (1 : ℝ) ^ 2) * ∑ i ∈ S, (lam i) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) lam
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (lam i)) with
    h0 | hpos
  · rw [← h0, div_zero]
    exact Nat.cast_nonneg _
  · rw [div_le_iff₀ hpos, hsum1, hsum2]
    exact hcs

/-- Support size never exceeds the ambient dimension `N`. -/
theorem supportCard_le_card {N : ℕ} (lam : Fin N → ℝ) : supportCard lam ≤ N := by
  classical
  unfold supportCard
  calc
    (Finset.univ.filter (fun i : Fin N => lam i ≠ 0)).card
        ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le _ _
    _ = N := by simp

/-- **PR ambient upper bound (`PR ≤ N`).** -/
theorem prVec_le_card {N : ℕ} (lam : Fin N → ℝ) : prVec lam ≤ (N : ℝ) :=
  (prVec_le_supportCard lam).trans (Nat.cast_le.mpr (supportCard_le_card lam))

/-- **Exact PR for `r` equal nonzero eigenvalues:** if every entry of `lam` is either `0` or
`c > 0`, and `supportCard lam = r ≥ 1`, then `prVec lam = r`. -/
theorem prVec_eq_r_of_equal_nonzero {N : ℕ} {lam : Fin N → ℝ} {c : ℝ}
    (hc : 0 < c) (heq : ∀ i : Fin N, lam i = 0 ∨ lam i = c)
    (hr : 1 ≤ supportCard lam) :
    prVec lam = (supportCard lam : ℝ) := by
  classical
  let S : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => lam i ≠ 0)
  have hcard : supportCard lam = S.card := by
    unfold supportCard
    congr 1
  have honS : ∀ i ∈ S, lam i = c := by
    intro i hi
    have hne : lam i ≠ 0 := (Finset.mem_filter.mp hi).2
    rcases heq i with h0 | h1
    · exact (hne h0).elim
    · exact h1
  have hsum1 : ∑ i : Fin N, lam i = (S.card : ℝ) * c := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun i : Fin N => lam i ≠ 0) Finset.univ)]
    · rw [Finset.sum_congr rfl honS, Finset.sum_const, nsmul_eq_mul]
    · intro i _ hi
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
  have hsum2 : ∑ i : Fin N, (lam i) ^ 2 = (S.card : ℝ) * c ^ 2 := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun i : Fin N => lam i ≠ 0) Finset.univ)]
    · rw [Finset.sum_congr rfl (fun i hi => by rw [honS i hi]), Finset.sum_const, nsmul_eq_mul]
    · intro i _ hi
      have h0 : lam i = 0 := by
        by_contra hne
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      simp [h0]
  have hSne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by rw [← hcard]; omega)
  rw [prVec, hsum1, hsum2, hcard]
  have hcne : c ≠ 0 := hc.ne'
  field_simp [hSne, hcne]

/-- **Scale invariance of vector PR:** multiplying all eigenvalues by `c ≠ 0` leaves PR unchanged. -/
theorem prVec_smul {N : ℕ} {c : ℝ} (hc : c ≠ 0) (lam : Fin N → ℝ) :
    prVec (fun i => c * lam i) = prVec lam := by
  unfold prVec
  have h1 : ∑ i : Fin N, c * lam i = c * ∑ i : Fin N, lam i := by rw [Finset.mul_sum]
  have h2 : ∑ i : Fin N, (c * lam i) ^ 2 = c ^ 2 * ∑ i : Fin N, (lam i) ^ 2 := by
    simp_rw [mul_pow, ← Finset.mul_sum]
  rw [h1, h2, mul_pow]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  exact mul_div_mul_left _ _ hc2

/-- **Scale invariance of matrix PR:** scaling a covariance matrix by `c ≠ 0` leaves PR unchanged. -/
theorem prMatrix_smul {N : ℕ} {c : ℝ} (hc : c ≠ 0) (C : Matrix (Fin N) (Fin N) ℝ) :
    prMatrix (c • C) = prMatrix C := by
  unfold prMatrix
  have h1 : (c • C).trace = c * C.trace := by
    simp [Matrix.trace, Matrix.diag, Finset.mul_sum]
  have h2 : ((c • C) * (c • C)).trace = c ^ 2 * (C * C).trace := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
    simp [Matrix.trace, Matrix.diag, Finset.mul_sum]
  rw [h1, h2, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hc)

/-- **Exact criterion for appending an independent direction of variance `v > 0`:**
appending `v > 0` to a spectrum with at least one positive entry strictly increases PR iff
`v * ((∑ λ_i)² - ∑ λ_i²) < 2 * (∑ λ_i) * (∑ λ_i²)`. -/
theorem prVec_snoc_gt_iff {N : ℕ} {lam : Fin N → ℝ}
    (hpos : ∃ i : Fin N, 0 < lam i)
    {v : ℝ} (hv : 0 < v) :
    prVec lam < prVec (Fin.snoc lam v) ↔
      v * ((∑ i : Fin N, lam i) ^ 2 - ∑ i : Fin N, (lam i) ^ 2) <
        2 * (∑ i : Fin N, lam i) * (∑ i : Fin N, (lam i) ^ 2) := by
  set S1 : ℝ := ∑ i : Fin N, lam i
  set S2 : ℝ := ∑ i : Fin N, (lam i) ^ 2
  have hS2 : 0 < S2 := sum_sq_pos_of_exists_pos hpos
  have hS2v : 0 < S2 + v ^ 2 := add_pos hS2 (sq_pos_of_pos hv)
  have hsum1 : ∑ i : Fin (N + 1), Fin.snoc lam v i = S1 + v := by
    rw [Fin.sum_univ_castSucc]
    simp [Fin.snoc, S1]
  have hsum2 : ∑ i : Fin (N + 1), (Fin.snoc lam v i) ^ 2 = S2 + v ^ 2 := by
    rw [Fin.sum_univ_castSucc]
    simp [Fin.snoc, S2]
  rw [prVec, prVec, hsum1, hsum2, div_lt_div_iff₀ hS2 hS2v]
  have hid : (S1 + v) ^ 2 * S2 - S1 ^ 2 * (S2 + v ^ 2) =
      v * (2 * S1 * S2 - v * (S1 ^ 2 - S2)) := by ring
  constructor
  · intro hlt
    have hdiff : 0 < v * (2 * S1 * S2 - v * (S1 ^ 2 - S2)) := by linarith
    have hpos2 : 0 < 2 * S1 * S2 - v * (S1 ^ 2 - S2) :=
      pos_of_mul_pos_right hdiff hv.le
    linarith
  · intro hcond
    have hdiff : 0 < v * (2 * S1 * S2 - v * (S1 ^ 2 - S2)) :=
      mul_pos hv (by linarith)
    linarith

/-- **Monotonicity under adding an independent equal-variance direction (general mean form):**
appending an independent direction whose variance equals the average active variance
`v = (∑ λ_i) / supportCard λ` (or any `0 < v ≤ (∑ λ_i²) / (∑ λ_i)`) strictly increases PR. -/
theorem prVec_snoc_gt_of_le_ratio {N : ℕ} {lam : Fin N → ℝ}
    (hnn : ∀ i : Fin N, 0 ≤ lam i) (hpos : ∃ i : Fin N, 0 < lam i)
    {v : ℝ} (hv : 0 < v)
    (hvle : v * (∑ i : Fin N, lam i) ≤ ∑ i : Fin N, (lam i) ^ 2) :
    prVec lam < prVec (Fin.snoc lam v) := by
  rw [prVec_snoc_gt_iff hpos hv]
  rcases hpos with ⟨i₀, hi₀⟩
  have hS1 : 0 < ∑ i : Fin N, lam i :=
    Finset.sum_pos' (fun i _ => hnn i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
  have hS2 : 0 < ∑ i : Fin N, (lam i) ^ 2 := sum_sq_pos_of_exists_pos ⟨i₀, hi₀⟩
  have h1 : v * (∑ i : Fin N, lam i) ^ 2 ≤ (∑ i : Fin N, lam i) * (∑ i : Fin N, (lam i) ^ 2) := by
    calc
      v * (∑ i : Fin N, lam i) ^ 2 = (v * ∑ i : Fin N, lam i) * (∑ i : Fin N, lam i) := by ring
      _ ≤ (∑ i : Fin N, (lam i) ^ 2) * (∑ i : Fin N, lam i) :=
          mul_le_mul_of_nonneg_right hvle hS1.le
      _ = (∑ i : Fin N, lam i) * (∑ i : Fin N, (lam i) ^ 2) := mul_comm _ _
  have h2 : 0 < v * (∑ i : Fin N, (lam i) ^ 2) := mul_pos hv hS2
  have h3 : 0 < (∑ i : Fin N, lam i) * (∑ i : Fin N, (lam i) ^ 2) := mul_pos hS1 hS2
  linarith

/-- Adding an independent direction with variance equal to the average active variance
`v = (∑ λ_i) / supportCard λ` strictly increases PR. -/
theorem prVec_snoc_mean_active_gt {N : ℕ} {lam : Fin N → ℝ}
    (hnn : ∀ i : Fin N, 0 ≤ lam i) (hpos : ∃ i : Fin N, 0 < lam i) :
    prVec lam < prVec (Fin.snoc lam ((∑ i : Fin N, lam i) / (supportCard lam : ℝ))) := by
  rcases hpos with ⟨i₀, hi₀⟩
  have hS1 : 0 < ∑ i : Fin N, lam i :=
    Finset.sum_pos' (fun i _ => hnn i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
  have hS2 : 0 < ∑ i : Fin N, (lam i) ^ 2 := sum_sq_pos_of_exists_pos ⟨i₀, hi₀⟩
  have hcard_pos : 0 < supportCard lam := by
    classical
    unfold supportCard
    exact Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀.ne'⟩⟩
  have hcard_r : (0 : ℝ) < (supportCard lam : ℝ) := Nat.cast_pos.mpr hcard_pos
  have hv : 0 < (∑ i : Fin N, lam i) / (supportCard lam : ℝ) := div_pos hS1 hcard_r
  have hpr_le : (∑ i : Fin N, lam i) ^ 2 / (∑ i : Fin N, (lam i) ^ 2) ≤ (supportCard lam : ℝ) :=
    prVec_le_supportCard lam
  have hmul : (∑ i : Fin N, lam i) ^ 2 ≤ (supportCard lam : ℝ) * ∑ i : Fin N, (lam i) ^ 2 :=
    (div_le_iff₀ hS2).mp hpr_le
  have hvle :
      ((∑ i : Fin N, lam i) / (supportCard lam : ℝ)) * (∑ i : Fin N, lam i) ≤
        ∑ i : Fin N, (lam i) ^ 2 := by
    rw [div_mul_eq_mul_div, ← sq, div_le_iff₀ hcard_r]
    linarith
  exact prVec_snoc_gt_of_le_ratio hnn ⟨i₀, hi₀⟩ hv hvle

/-- **Monotonicity for isotropic / equal-variance spectra:** adding one independent direction of
the same variance `c > 0` increases PR from `r` to `r + 1`. -/
theorem prVec_snoc_equal_of_uniform {N : ℕ} {lam : Fin N → ℝ} {c : ℝ}
    (hc : 0 < c) (heq : ∀ i : Fin N, lam i = 0 ∨ lam i = c)
    (hr : 1 ≤ supportCard lam) :
    prVec (Fin.snoc lam c) = prVec lam + 1 ∧ prVec lam < prVec (Fin.snoc lam c) := by
  let lam' : Fin (N + 1) → ℝ := Fin.snoc lam c
  have hheq' : ∀ i : Fin (N + 1), lam' i = 0 ∨ lam' i = c := by
    intro i
    refine Fin.lastCases ?_ ?_ i
    · right; simp [lam']
    · intro j; simpa [lam'] using heq j
  have hcard_snoc : supportCard lam' = supportCard lam + 1 := by
    classical
    unfold supportCard
    have hsplit :
        Finset.univ.filter (fun i : Fin (N + 1) => lam' i ≠ 0) =
          insert (Fin.last N)
            ((Finset.univ.filter (fun j : Fin N => lam j ≠ 0)).map Fin.castSuccEmb) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_map, Fin.castSuccEmb_apply]
      refine Fin.lastCases ?_ ?_ i
      · simp [lam', hc.ne']
      · intro j
        constructor
        · intro hne
          right
          refine ⟨j, ?_, rfl⟩
          simpa [lam'] using hne
        · rintro (hlast | ⟨k, hk, hkj⟩)
          · exact (Fin.castSucc_ne_last j hlast).elim
          · have hjk : k = j := Fin.castSucc_injective N hkj
            subst hjk
            simpa [lam'] using hk
    rw [hsplit, Finset.card_insert_of_notMem, Finset.card_map]
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.castSuccEmb_apply, not_exists, not_and]
    intro j _ hEq
    exact Fin.castSucc_ne_last j hEq
  have h1 := prVec_eq_r_of_equal_nonzero hc heq hr
  have h2 := prVec_eq_r_of_equal_nonzero hc hheq' (by omega)
  rw [hcard_snoc, Nat.cast_add, Nat.cast_one] at h2
  change prVec lam' = prVec lam + 1 ∧ prVec lam < prVec lam'
  refine ⟨by linarith, by linarith⟩

/-- Helper: continuity of a finite sum of continuous real-valued functions. -/
theorem continuous_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuous_const : Continuous (fun _ : α => (0 : ℝ)))
  | insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Continuous (fun x => ∑ i ∈ s, f i x) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x
      exact Finset.sum_insert ha
    rw [heq]
    exact hfa.add hfs

/-- **Continuity of vector PR:** `prVec` is continuous at every spectrum `lam` with
`∑ (lam i)² ≠ 0` (in particular, every nonzero PSD spectrum). -/
theorem continuousAt_prVec {N : ℕ} {lam : Fin N → ℝ} (hne : ∑ i : Fin N, (lam i) ^ 2 ≠ 0) :
    ContinuousAt (prVec (N := N)) lam := by
  unfold prVec
  have hnum : Continuous (fun v : Fin N → ℝ => (∑ i : Fin N, v i) ^ 2) :=
    (continuous_sum_real Finset.univ (fun i (v : Fin N → ℝ) => v i)
      fun i _ => continuous_apply i).pow 2
  have hden : Continuous (fun v : Fin N → ℝ => ∑ i : Fin N, (v i) ^ 2) :=
    continuous_sum_real Finset.univ (fun i (v : Fin N → ℝ) => (v i) ^ 2)
      fun i _ => (continuous_apply i).pow 2
  exact hnum.continuousAt.div hden.continuousAt hne

/-- **Continuity of matrix PR:** `prMatrix` is continuous at every matrix `C` with `tr(C²) ≠ 0`
(in particular, every nonzero symmetric/PSD covariance matrix). -/
theorem continuousAt_prMatrix {N : ℕ} {C : Matrix (Fin N) (Fin N) ℝ} (hne : (C * C).trace ≠ 0) :
    ContinuousAt (prMatrix (N := N)) C := by
  unfold prMatrix
  have htrace : Continuous (fun M : Matrix (Fin N) (Fin N) ℝ => M.trace) :=
    continuous_sum_real Finset.univ (fun i (M : Matrix (Fin N) (Fin N) ℝ) => M i i) fun i _ =>
      (continuous_apply i).comp (continuous_apply i)
  have hmul : Continuous (fun M : Matrix (Fin N) (Fin N) ℝ => M * M) :=
    continuous_pi fun i => continuous_pi fun j =>
      continuous_sum_real Finset.univ (fun k (M : Matrix (Fin N) (Fin N) ℝ) => M i k * M k j)
        fun k _ => by
          have h1 : Continuous (fun M : Matrix (Fin N) (Fin N) ℝ => M i k) :=
            (continuous_apply k).comp (continuous_apply i)
          have h2 : Continuous (fun M : Matrix (Fin N) (Fin N) ℝ => M k j) :=
            (continuous_apply j).comp (continuous_apply k)
          exact h1.mul h2
  exact (htrace.pow 2).continuousAt.div (htrace.comp hmul).continuousAt hne

/-- **Spectral identity for real Hermitian matrices:** `tr(C²) = ∑ i, (eigenvalues i)²`. -/
theorem isHermitian_trace_mul_self_eq_sum_sq {N : ℕ} {C : Matrix (Fin N) (Fin N) ℝ}
    (hC : C.IsHermitian) :
    (C * C).trace = ∑ i : Fin N, (hC.eigenvalues i) ^ 2 := by
  let U : Matrix (Fin N) (Fin N) ℝ := (hC.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  let D : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal hC.eigenvalues
  have hspec : C = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hC.spectral_theorem
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hC.eigenvectorUnitary
  have hsq : C * C = U * (D * D) * star U := by
    rw [hspec]
    calc
      U * D * star U * (U * D * star U)
          = U * D * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
      _ = U * D * 1 * D * star U := by rw [hUU]
      _ = U * (D * D) * star U := by simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hsq, Matrix.trace_mul_comm (U * (D * D)) (star U), ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hDD : D * D = Matrix.diagonal (fun i => (hC.eigenvalues i) ^ 2) := by
    simp only [D, Matrix.diagonal_mul_diagonal, sq]
  rw [hDD, Matrix.trace_diagonal]

/-- **Matrix-to-eigenvalue PR identity:** for any real Hermitian (in particular, PSD covariance)
matrix `C`, `prMatrix C = prVec hC.eigenvalues`. -/
theorem prMatrix_eq_prVec_eigenvalues {N : ℕ} {C : Matrix (Fin N) (Fin N) ℝ}
    (hC : C.IsHermitian) :
    prMatrix C = prVec hC.eigenvalues := by
  unfold prMatrix prVec
  rw [hC.trace_eq_sum_eigenvalues, isHermitian_trace_mul_self_eq_sum_sq hC]
  rfl

/-- **Main PSD covariance PR bounds (`1 ≤ PR(C) ≤ rank(C) ≤ N`):**
for any nonzero real PSD covariance matrix `C : Matrix (Fin N) (Fin N) ℝ`,
`1 ≤ prMatrix C`, `prMatrix C ≤ C.rank`, and `C.rank ≤ N`. -/
theorem prMatrix_bounds {N : ℕ} {C : Matrix (Fin N) (Fin N) ℝ}
    (hC : C.PosSemidef) (hpos : 0 < C.trace) :
    1 ≤ prMatrix C ∧ prMatrix C ≤ (C.rank : ℝ) ∧ C.rank ≤ N := by
  have hH : C.IsHermitian := hC.isHermitian
  have hnn : ∀ i : Fin N, 0 ≤ hH.eigenvalues i := fun i => hC.eigenvalues_nonneg i
  have hex : ∃ i : Fin N, 0 < hH.eigenvalues i := by
    by_contra hno
    push Not at hno
    have hzero : ∀ i : Fin N, hH.eigenvalues i = 0 := fun i => le_antisymm (hno i) (hnn i)
    have htr : C.trace = 0 := by
      rw [hH.trace_eq_sum_eigenvalues]
      simp [hzero]
    linarith
  have hrank_eq : C.rank = supportCard hH.eigenvalues := by
    classical
    rw [hH.rank_eq_card_non_zero_eigs]
    unfold supportCard
    rw [Fintype.card_subtype]
  rw [prMatrix_eq_prVec_eigenvalues hH, hrank_eq]
  exact ⟨one_le_prVec hnn hex, prVec_le_supportCard hH.eigenvalues,
    supportCard_le_card hH.eigenvalues⟩

/-- **Residual participation ratio (`M2`) invariance theorem:** adding any extra variance `δ ≥ 0` exclusively to the
leading shared mode `lam 0` leaves `residualPrVec` strictly unchanged, while driving raw `prVec`
arbitrarily close to `1`. -/
theorem residualPrVec_invariant_under_leading_mode {N : ℕ} (lam : Fin (N + 1) → ℝ) (δ : ℝ) :
    residualPrVec (Function.update lam 0 (lam 0 + δ)) = residualPrVec lam := by
  unfold residualPrVec prVec
  have hsucc : ∀ i : Fin N, Function.update lam 0 (lam 0 + δ) i.succ = lam i.succ := fun i =>
    Function.update_of_ne (Fin.succ_ne_zero i) _ _
  simp_rw [hsucc]

/-- **Concentration effect on raw PR:** if the tail spectrum has nonnegative entries with sum
`T₁ > 0`, making the leading shared mode `l0` large drives raw PR below `1 + ε` even when the
residual spectrum has arbitrarily high dimension. -/
theorem rawPrVec_approaches_one_with_dominant_mode {N : ℕ} (tail : Fin N → ℝ)
    (htail_nn : ∀ i : Fin N, 0 ≤ tail i) {ε : ℝ} (hε : 0 < ε) :
    ∃ l0 : ℝ, 0 < l0 ∧ prVec (Fin.cons l0 tail) < 1 + ε := by
  set T1 : ℝ := ∑ i : Fin N, tail i
  set T2 : ℝ := ∑ i : Fin N, (tail i) ^ 2
  have hT1_nn : 0 ≤ T1 := Finset.sum_nonneg fun i _ => htail_nn i
  have hT2_nn : 0 ≤ T2 := Finset.sum_nonneg fun i _ => sq_nonneg (tail i)
  let l0 : ℝ := (2 * T1 + T1 ^ 2 + 1) / ε + 1
  have hl0 : 0 < l0 := by
    have hnum : 0 < 2 * T1 + T1 ^ 2 + 1 := by positivity
    have hdiv : 0 < (2 * T1 + T1 ^ 2 + 1) / ε := div_pos hnum hε
    linarith
  refine ⟨l0, hl0, ?_⟩
  have hsum1 : ∑ i : Fin (N + 1), Fin.cons l0 tail i = l0 + T1 := by
    rw [Fin.sum_univ_succ]
    simp [Fin.cons, T1]
  have hsum2 : ∑ i : Fin (N + 1), (Fin.cons l0 tail i) ^ 2 = l0 ^ 2 + T2 := by
    rw [Fin.sum_univ_succ]
    simp [Fin.cons, T2]
  have hden : 0 < l0 ^ 2 + T2 := by positivity
  rw [prVec, hsum1, hsum2, div_lt_iff₀ hden]
  have hε_mul : 2 * T1 + T1 ^ 2 + 1 < ε * l0 := by
    have h1 : (2 * T1 + T1 ^ 2 + 1) / ε < l0 := by dsimp [l0]; linarith
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith
  have hl_ge_1 : 1 ≤ l0 := by
    have hnum : 0 < 2 * T1 + T1 ^ 2 + 1 := by positivity
    have hdiv : 0 < (2 * T1 + T1 ^ 2 + 1) / ε := div_pos hnum hε
    dsimp [l0]
    linarith
  have hε_sq : ε * l0 ≤ ε * l0 ^ 2 := by nlinarith
  nlinarith

end ParticipationRatio

/-! ### Section 2: Finite DFT Core (Shared by Haemodynamic Filtering and Surrogates) -/

section FiniteDFT

/-- Standard primitive `T`-th DFT root of unity `ζ_T = exp(-2πi / T)`. -/
noncomputable def dftRoot (T : ℕ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I / (T : ℂ))

/-- Forward discrete Fourier transform of `x : Fin T → ℂ`:
`(dft x) f = ∑ t, x t * ζ_T^(t * f)`. -/
noncomputable def dft {T : ℕ} (x : Fin T → ℂ) (f : Fin T) : ℂ :=
  ∑ t : Fin T, x t * (dftRoot T) ^ (t.val * f.val)

/-- Inverse discrete Fourier transform of `X : Fin T → ℂ`:
`(idft X) t = (1 / T) * ∑ f, X f * conj(ζ_T)^(t * f)`. -/
noncomputable def idft {T : ℕ} (X : Fin T → ℂ) (t : Fin T) : ℂ :=
  (1 / (T : ℂ)) * ∑ f : Fin T, X f * (starRingEnd ℂ (dftRoot T)) ^ (t.val * f.val)

theorem dftRoot_ne_zero (T : ℕ) : dftRoot T ≠ 0 :=
  Complex.exp_ne_zero _

theorem dftRoot_conj (T : ℕ) :
    starRingEnd ℂ (dftRoot T) = Complex.exp (2 * Real.pi * Complex.I / (T : ℂ)) := by
  unfold dftRoot
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast]
  ring

theorem dftRoot_mul_conj (T : ℕ) : dftRoot T * starRingEnd ℂ (dftRoot T) = 1 := by
  rw [dftRoot_conj, dftRoot, ← Complex.exp_add]
  have harg : -2 * (Real.pi : ℂ) * Complex.I / (T : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I / (T : ℂ) = 0 := by ring
  rw [harg, Complex.exp_zero]

theorem norm_dftRoot (T : ℕ) : ‖dftRoot T‖ = 1 := by
  unfold dftRoot
  have harg : -2 * (Real.pi : ℂ) * Complex.I / (T : ℂ) =
      (((-2 * Real.pi / (T : ℝ) : ℝ) : ℂ)) * Complex.I := by
    push_cast
    ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

theorem dftRoot_pow_T {T : ℕ} (hT : 0 < T) : (dftRoot T) ^ T = 1 := by
  have hTne : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  unfold dftRoot
  rw [← Complex.exp_nat_mul]
  have harg : (T : ℂ) * (-2 * (Real.pi : ℂ) * Complex.I / (T : ℂ)) =
      -(2 * (Real.pi : ℂ) * Complex.I) := by
    field_simp [hTne]
  rw [harg, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]

theorem dftRoot_pow_mod {T : ℕ} (hT : 0 < T) (m : ℕ) :
    (dftRoot T) ^ (m % T) = (dftRoot T) ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m T]
  rw [pow_add, pow_mul, dftRoot_pow_T hT, one_pow, one_mul]

theorem dftRoot_pow_eq_of_mod_eq {T : ℕ} (hT : 0 < T) {m n : ℕ} (h : m % T = n % T) :
    (dftRoot T) ^ m = (dftRoot T) ^ n := by
  rw [← dftRoot_pow_mod hT m, ← dftRoot_pow_mod hT n, h]

theorem dftRoot_conj_pow_eq_of_mod_eq {T : ℕ} (hT : 0 < T) {m n : ℕ} (h : m % T = n % T) :
    (starRingEnd ℂ (dftRoot T)) ^ m = (starRingEnd ℂ (dftRoot T)) ^ n := by
  rw [← map_pow, ← map_pow, dftRoot_pow_eq_of_mod_eq hT h]

theorem dftRoot_pow_conj_eq_pow_modNeg {T : ℕ} (hT : 0 < T) (a : Fin T) :
    starRingEnd ℂ ((dftRoot T) ^ a.val) = (dftRoot T) ^ (modNeg hT a).val := by
  have hne : (dftRoot T) ^ a.val ≠ 0 := pow_ne_zero a.val (dftRoot_ne_zero T)
  apply mul_right_cancel₀ hne
  have hleft : starRingEnd ℂ ((dftRoot T) ^ a.val) * (dftRoot T) ^ a.val = 1 := by
    rw [map_pow, ← mul_pow, mul_comm, dftRoot_mul_conj, one_pow]
  have hright : (dftRoot T) ^ (modNeg hT a).val * (dftRoot T) ^ a.val = 1 := by
    simp only [modNeg]
    rw [dftRoot_pow_mod hT, ← pow_add, Nat.sub_add_cancel a.isLt.le, dftRoot_pow_T hT]
  rw [hleft, hright]

/-- Root-of-unity orthogonality: `∑ t : Fin T, (ζ_T)^(t * k) = T` if `k = 0`, else `0`. -/
theorem sum_dftRoot_pow_eq {T : ℕ} (hT : 0 < T) (k : Fin T) :
    ∑ t : Fin T, (dftRoot T) ^ (t.val * k.val) = if k.val = 0 then (T : ℂ) else 0 := by
  by_cases hk : k.val = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    set r : ℂ := (dftRoot T) ^ k.val
    have hr_ne_one : r ≠ 1 := by
      intro hr1
      have hexp : Complex.exp ((k.val : ℂ) * (-2 * (Real.pi : ℂ) * Complex.I / (T : ℂ))) = 1 := by
        simpa [r, dftRoot, ← Complex.exp_nat_mul] using hr1
      rcases Complex.exp_eq_one_iff.mp hexp with ⟨n, hn⟩
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
        exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hTne : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
      have hdiv : -(k.val : ℂ) / (T : ℂ) = (n : ℂ) := by
        apply mul_right_cancel₀ h2piI
        calc
          (-(k.val : ℂ) / (T : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I)
              = (k.val : ℂ) * (-2 * (Real.pi : ℂ) * Complex.I / (T : ℂ)) := by ring
          _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
      have hmul : -(k.val : ℂ) = (n : ℂ) * (T : ℂ) := (div_eq_iff hTne).mp hdiv
      have hre := congrArg Complex.re hmul
      simp only [Complex.neg_re, Complex.natCast_re, Complex.mul_re, Complex.intCast_re,
        Complex.intCast_im, Complex.natCast_im, mul_zero, sub_zero] at hre
      have hint : -(k.val : ℤ) = n * (T : ℤ) := by exact_mod_cast hre
      have hbounds_lo : -(T : ℤ) < -(k.val : ℤ) := by omega
      have hbounds_hi : -(k.val : ℤ) < 0 := by omega
      rw [hint] at hbounds_lo hbounds_hi
      have hn_lt0 : n < 0 := by nlinarith
      have hn_gt : -1 < n := by nlinarith
      omega
    have hrT : r ^ T = 1 := by
      dsimp [r]
      rw [← pow_mul, mul_comm, pow_mul, dftRoot_pow_T hT, one_pow]
    have hsum_eq : ∑ t : Fin T, (dftRoot T) ^ (t.val * k.val) = ∑ t ∈ Finset.range T, r ^ t := by
      rw [Fin.sum_univ_eq_sum_range (fun t => (dftRoot T) ^ (t * k.val))]
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp [r]
      rw [← pow_mul, mul_comm]
    rw [hsum_eq]
    have hgeom : (∑ t ∈ Finset.range T, r ^ t) * (r - 1) = r ^ T - 1 := geom_sum_mul r T
    rw [hrT, sub_self] at hgeom
    exact mul_right_cancel₀ (sub_ne_zero.mpr hr_ne_one) (by simpa using hgeom)

/-- Orthogonality of two DFT basis vectors indexed by `a, b : Fin T`. -/
theorem sum_dftRoot_orthog {T : ℕ} (hT : 0 < T) (a b : Fin T) :
    ∑ k : Fin T, (dftRoot T) ^ (a.val * k.val) * (starRingEnd ℂ (dftRoot T)) ^ (b.val * k.val) =
      if a = b then (T : ℂ) else 0 := by
  have hterm : ∀ k : Fin T,
      (dftRoot T) ^ (a.val * k.val) * (starRingEnd ℂ (dftRoot T)) ^ (b.val * k.val) =
        (dftRoot T) ^ (k.val * (modSub hT a b).val) := by
    intro k
    have hconj : (starRingEnd ℂ (dftRoot T)) ^ (b.val * k.val) =
        (dftRoot T) ^ ((modNeg hT b).val * k.val) := by
      rw [pow_mul, ← map_pow, dftRoot_pow_conj_eq_pow_modNeg hT b, ← pow_mul]
    rw [hconj, ← pow_add]
    apply dftRoot_pow_eq_of_mod_eq hT
    simp only [modSub, modNeg]
    rw [← Nat.add_mul, Nat.mul_comm k.val]
    have hmod : (a.val + (T - b.val) % T) % T = (a.val + T - b.val) % T := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : a.val + (T - b.val) = a.val + T - b.val := by omega
      rw [h1]
    rw [Nat.mul_mod, hmod, Nat.mod_eq_of_lt k.isLt]
  simp_rw [hterm]
  rw [sum_dftRoot_pow_eq hT (modSub hT a b)]
  have hzero_iff : (modSub hT a b).val = 0 ↔ a = b := by
    simp only [modSub]
    constructor
    · intro h0
      have hdvd : T ∣ (a.val + T - b.val) := Nat.dvd_of_mod_eq_zero h0
      rcases hdvd with ⟨q, hq⟩
      have hpos : 0 < a.val + T - b.val := by omega
      have hlt : a.val + T - b.val < 2 * T := by omega
      have hq1 : q = 1 := by nlinarith
      subst hq1
      exact Fin.ext (by omega)
    · intro hab
      subst hab
      have h1 : a.val + T - a.val = T := by omega
      rw [h1, Nat.mod_self]
  by_cases hab : a = b
  · subst hab
    have h0 : (modSub hT a a).val = 0 := hzero_iff.mpr rfl
    simp only [h0, ↓reduceIte]
  · have hne : (modSub hT a b).val ≠ 0 := fun h => hab (hzero_iff.mp h)
    simp only [hne, hab, ↓reduceIte]

/-- **DFT inversion (`idft (dft x) = x`).** -/
theorem idft_dft {T : ℕ} (hT : 0 < T) (x : Fin T → ℂ) : idft (dft x) = x := by
  funext t
  unfold idft dft
  have hTne : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ s : Fin T,
      ∑ f : Fin T, x s * (dftRoot T) ^ (s.val * f.val) *
          (starRingEnd ℂ (dftRoot T)) ^ (t.val * f.val) =
        x s * (if s = t then (T : ℂ) else 0) := by
    intro s
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [sum_dftRoot_orthog hT s t]
  simp only [hinner, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  field_simp [hTne]

/-- **Inverse-then-forward DFT identity (`dft (idft X) = X`).** -/
theorem dft_idft {T : ℕ} (hT : 0 < T) (X : Fin T → ℂ) : dft (idft X) = X := by
  funext f
  unfold dft idft
  have hTne : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ g : Fin T,
      ∑ t : Fin T, X g * (starRingEnd ℂ (dftRoot T)) ^ (t.val * g.val) *
          (dftRoot T) ^ (t.val * f.val) =
        X g * (if f = g then (T : ℂ) else 0) := by
    intro g
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    have hcomm : ∀ t : Fin T,
        (starRingEnd ℂ (dftRoot T)) ^ (t.val * g.val) * (dftRoot T) ^ (t.val * f.val) =
          (dftRoot T) ^ (f.val * t.val) * (starRingEnd ℂ (dftRoot T)) ^ (g.val * t.val) := by
      intro t
      rw [mul_comm, Nat.mul_comm t.val f.val, Nat.mul_comm t.val g.val]
    simp_rw [hcomm]
    exact sum_dftRoot_orthog hT f g
  simp only [hinner, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  field_simp [hTne]

/-- **Discrete cross-Wiener–Khinchin theorem:** for any `x, y : Fin T → ℂ` and circular lag `τ`,
`∑ t, x (t + τ) * conj(y t) = (1 / T) ∑ f, (dft x f * conj(dft y f)) * conj(ζ_T)^(τ * f)`. -/
theorem cross_wiener_khinchin {T : ℕ} (hT : 0 < T) (x y : Fin T → ℂ) (τ : Fin T) :
    ∑ t : Fin T, x (modAdd hT t τ) * starRingEnd ℂ (y t) =
      (1 / (T : ℂ)) * ∑ f : Fin T,
        (dft x f * starRingEnd ℂ (dft y f)) * (starRingEnd ℂ (dftRoot T)) ^ (τ.val * f.val) := by
  have hTne : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hstep :
      ∑ f : Fin T, (dft x f * starRingEnd ℂ (dft y f)) *
          (starRingEnd ℂ (dftRoot T)) ^ (τ.val * f.val) =
        ∑ s : Fin T, ∑ t : Fin T, x s * starRingEnd ℂ (y t) *
          (if s = modAdd hT t τ then (T : ℂ) else 0) := by
    have hexp : ∀ f : Fin T,
        (dft x f * starRingEnd ℂ (dft y f)) * (starRingEnd ℂ (dftRoot T)) ^ (τ.val * f.val) =
          ∑ s : Fin T, ∑ t : Fin T, x s * starRingEnd ℂ (y t) *
            ((dftRoot T) ^ (s.val * f.val) *
              (starRingEnd ℂ (dftRoot T)) ^ ((modAdd hT t τ).val * f.val)) := by
      intro f
      unfold dft
      rw [map_sum, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [map_mul, map_pow]
      have hadd_pow :
          (starRingEnd ℂ (dftRoot T)) ^ (t.val * f.val) *
              (starRingEnd ℂ (dftRoot T)) ^ (τ.val * f.val) =
            (starRingEnd ℂ (dftRoot T)) ^ ((modAdd hT t τ).val * f.val) := by
        rw [← pow_add, ← Nat.add_mul]
        apply dftRoot_conj_pow_eq_of_mod_eq hT
        simp only [modAdd]
        rw [Nat.mul_mod, Nat.mod_eq_of_lt f.isLt]
      calc
        x s * (dftRoot T) ^ (s.val * f.val) *
            (starRingEnd ℂ (y t) * (starRingEnd ℂ (dftRoot T)) ^ (t.val * f.val)) *
            (starRingEnd ℂ (dftRoot T)) ^ (τ.val * f.val)
            = x s * starRingEnd ℂ (y t) *
                ((dftRoot T) ^ (s.val * f.val) *
                  ((starRingEnd ℂ (dftRoot T)) ^ (t.val * f.val) *
                    (starRingEnd ℂ (dftRoot T)) ^ (τ.val * f.val))) := by ring
        _ = x s * starRingEnd ℂ (y t) *
              ((dftRoot T) ^ (s.val * f.val) *
                (starRingEnd ℂ (dftRoot T)) ^ ((modAdd hT t τ).val * f.val)) := by rw [hadd_pow]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_sum, sum_dftRoot_orthog hT s (modAdd hT t τ)]
  rw [hstep, Finset.sum_comm]
  have hcollapse :
      ∑ t : Fin T, ∑ s : Fin T, x s * starRingEnd ℂ (y t) *
          (if s = modAdd hT t τ then (T : ℂ) else 0) =
        (T : ℂ) * ∑ t : Fin T, x (modAdd hT t τ) * starRingEnd ℂ (y t) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [mul_comm]
  rw [hcollapse]
  field_simp [hTne]

/-- **Parseval's inner-product identity** (zero-lag specialization of cross-Wiener–Khinchin). -/
theorem parseval_inner {T : ℕ} (hT : 0 < T) (x y : Fin T → ℂ) :
    ∑ t : Fin T, x t * starRingEnd ℂ (y t) =
      (1 / (T : ℂ)) * ∑ f : Fin T, dft x f * starRingEnd ℂ (dft y f) := by
  let z : Fin T := ⟨0, hT⟩
  have h := cross_wiener_khinchin hT x y z
  have hmod : ∀ t : Fin T, modAdd hT t z = t := fun t => by
    ext
    simp [modAdd, z, Nat.mod_eq_of_lt t.isLt]
  simpa [z, hmod] using h

end FiniteDFT

/-! ### Section 2: Haemodynamic Filtering (LTI Convolution) and Temporal Subsampling -/

section FilteringAndSubsampling

/-- Real circular LTI convolution matrix `K` for kernel `h : Fin T → ℝ` (`0 < T`). -/
def circConvMatrix {T : ℕ} (hT : 0 < T) (h : Fin T → ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  fun t s => h (modSub hT t s)

/-- Real causal finite-horizon LTI convolution matrix `K` for kernel `h : Fin T → ℝ`. -/
def causalConvMatrix {T : ℕ} (h : Fin T → ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  fun t s => if hs : s.val ≤ t.val then h ⟨t.val - s.val, by omega⟩ else 0

/-- Real temporal subsampling matrix selecting time indices `idx : Fin T' → Fin T`. -/
def subsampleMatrix {T' T : ℕ} (idx : Fin T' → Fin T) : Matrix (Fin T') (Fin T) ℝ :=
  fun t' t => if t = idx t' then 1 else 0

/-- Column-centering of a real data matrix `X : Matrix (Fin T) (Fin P) ℝ`. -/
noncomputable def centerCols {T P : ℕ} (X : Matrix (Fin T) (Fin P) ℝ) : Matrix (Fin T) (Fin P) ℝ :=
  fun t p => X t p - (1 / (T : ℝ)) * ∑ s : Fin T, X s p

/-- Unnormalized spatial Gram matrix `Xᵀ * X` over `ℝ`. -/
def spatialGram {T P : ℕ} (X : Matrix (Fin T) (Fin P) ℝ) : Matrix (Fin P) (Fin P) ℝ :=
  Xᵀ * X

/-- Unnormalized temporal Gram matrix `X * Xᵀ` over `ℝ`. -/
def temporalGram {T P : ℕ} (X : Matrix (Fin T) (Fin P) ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  X * Xᵀ

/-- Centered real sample covariance `(1 / T) • (Xcᵀ * Xc)` over `ℝ`. -/
noncomputable def sampleCov {T P : ℕ} (X : Matrix (Fin T) (Fin P) ℝ) : Matrix (Fin P) (Fin P) ℝ :=
  let Xc := centerCols X
  (1 / (T : ℝ)) • (Xcᵀ * Xc)

theorem spatialGram_posSemidef {T P : ℕ} (X : Matrix (Fin T) (Fin P) ℝ) :
    (spatialGram X).PosSemidef := by
  have h : spatialGram X = Xᴴ * X := by
    unfold spatialGram
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self X

theorem sampleCov_posSemidef {T P : ℕ} (X : Matrix (Fin T) (Fin P) ℝ) :
    (sampleCov X).PosSemidef := by
  unfold sampleCov
  have hnn : (0 : ℝ) ≤ 1 / (T : ℝ) := by positivity
  exact (spatialGram_posSemidef (centerCols X)).smul hnn

/-- **Channel vs. temporal Gram PR equivalence:** for every data matrix `X : Matrix (Fin T) (Fin P) ℝ`,
the spatial Gram `Xᵀ * X` and the temporal Gram `X * Xᵀ` have identical trace, identical squared
Frobenius trace, and identical participation ratio. -/
theorem prMatrix_spatialGram_eq_temporalGram {T P : ℕ} (X : Matrix (Fin T) (Fin P) ℝ) :
    (spatialGram X).trace = (temporalGram X).trace ∧
    ((spatialGram X) * (spatialGram X)).trace = ((temporalGram X) * (temporalGram X)).trace ∧
    prMatrix (spatialGram X) = prMatrix (temporalGram X) := by
  have h1 : (Xᵀ * X).trace = (X * Xᵀ).trace := Matrix.trace_mul_comm Xᵀ X
  have h2 : ((Xᵀ * X) * (Xᵀ * X)).trace = ((X * Xᵀ) * (X * Xᵀ)).trace := by
    calc
      ((Xᵀ * X) * (Xᵀ * X)).trace = (Xᵀ * (X * Xᵀ * X)).trace := by simp only [Matrix.mul_assoc]
      _ = ((X * Xᵀ * X) * Xᵀ).trace := Matrix.trace_mul_comm _ _
      _ = ((X * Xᵀ) * (X * Xᵀ)).trace := by simp only [Matrix.mul_assoc]
  refine ⟨h1, h2, ?_⟩
  unfold prMatrix spatialGram temporalGram
  rw [h1, h2]

/-- **Rank non-increase under any shared-kernel LTI filter `K`:**
filtering every channel by the same linear operator `K` yields `rank(K X) ≤ rank(X)`,
`rank(K X) ≤ rank(K)`, and `rank((K X)ᵀ (K X)) ≤ rank(Xᵀ X)`. -/
theorem rank_ltiFilter_le {T' T P : ℕ} (K : Matrix (Fin T') (Fin T) ℝ)
    (X : Matrix (Fin T) (Fin P) ℝ) :
    (K * X).rank ≤ X.rank ∧
    (K * X).rank ≤ K.rank ∧
    (spatialGram (K * X)).rank ≤ (spatialGram X).rank := by
  have h1 : (K * X).rank ≤ X.rank := Matrix.rank_mul_le_right K X
  have h2 : (K * X).rank ≤ K.rank := Matrix.rank_mul_le_left K X
  have h3 : (spatialGram (K * X)).rank ≤ (spatialGram X).rank := by
    unfold spatialGram
    rw [Matrix.rank_transpose_mul_self, Matrix.rank_transpose_mul_self]
    exact h1
  exact ⟨h1, h2, h3⟩

/-- **Time-domain covariance laws for shared-kernel filtering `Y = K * X`:**
1. Temporal Gram transforms by congruence: `G(K X) = K G(X) Kᵀ`.
2. Spatial Gram transforms by temporal weighting: `(K X)ᵀ (K X) = Xᵀ (Kᵀ K) X`.
3. Spatial PR equals temporal-congruence PR: `PR((K X)ᵀ (K X)) = PR(K G(X) Kᵀ)`. -/
theorem ltiFilter_covariance_laws {T' T P : ℕ} (K : Matrix (Fin T') (Fin T) ℝ)
    (X : Matrix (Fin T) (Fin P) ℝ) :
    temporalGram (K * X) = K * temporalGram X * Kᵀ ∧
    spatialGram (K * X) = Xᵀ * (Kᵀ * K) * X ∧
    prMatrix (spatialGram (K * X)) = prMatrix (K * temporalGram X * Kᵀ) := by
  have htemp : temporalGram (K * X) = K * temporalGram X * Kᵀ := by
    unfold temporalGram
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hspat : spatialGram (K * X) = Xᵀ * (Kᵀ * K) * X := by
    unfold spatialGram
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hpr : prMatrix (spatialGram (K * X)) = prMatrix (K * temporalGram X * Kᵀ) := by
    rw [(prMatrix_spatialGram_eq_temporalGram (K * X)).2.2, htemp]
  exact ⟨htemp, hspat, hpr⟩

/-- **DFT convolution theorem (per-frequency gain of circular LTI filtering):**
for any kernel `h : Fin T → ℝ` and channel timeseries `x : Fin T → ℝ`,
`dft (K_h * x) f = dft h f * dft x f`. -/
theorem dft_circConv {T : ℕ} (hT : 0 < T) (h x : Fin T → ℝ) (f : Fin T) :
    dft (fun t => (((circConvMatrix hT h).mulVec x t : ℝ) : ℂ)) f =
      dft (fun t => (h t : ℂ)) f * dft (fun t => (x t : ℂ)) f := by
  unfold dft
  have hmulVec : ∀ t : Fin T,
      (((circConvMatrix hT h).mulVec x t : ℝ) : ℂ) =
        ∑ s : Fin T, (h (modSub hT t s) : ℂ) * (x s : ℂ) := by
    intro t
    simp [Matrix.mulVec, dotProduct, circConvMatrix]
  simp_rw [hmulVec, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ s : Fin T,
      ∑ t : Fin T, (h (modSub hT t s) : ℂ) * (x s : ℂ) * (dftRoot T) ^ (t.val * f.val) =
        (∑ u : Fin T, (h u : ℂ) * (dftRoot T) ^ (u.val * f.val)) *
          ((x s : ℂ) * (dftRoot T) ^ (s.val * f.val)) := by
    intro s
    rw [Finset.sum_mul]
    refine Finset.sum_bij (fun t _ => modSub hT t s) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro t₁ _ t₂ _ heq
      have h1 := congrArg (fun u => modAdd hT u s) heq
      simpa [modAdd_modSub_cancel] using h1
    · intro u _
      exact ⟨modAdd hT u s, Finset.mem_univ _, modSub_modAdd_cancel hT u s⟩
    · intro t _
      have hpow : (dftRoot T) ^ (t.val * f.val) =
          (dftRoot T) ^ ((modSub hT t s).val * f.val) * (dftRoot T) ^ (s.val * f.val) := by
        rw [← pow_add, ← Nat.add_mul]
        apply dftRoot_pow_eq_of_mod_eq hT
        have hadd : (modAdd hT (modSub hT t s) s).val = t.val :=
          congrArg Fin.val (modAdd_modSub_cancel hT t s)
        simp only [modAdd] at hadd
        rw [Nat.mul_mod, Nat.mul_mod ((modSub hT t s).val + s.val), hadd, Nat.mod_eq_of_lt t.isLt]
      rw [hpow]
      ring
  simp_rw [hinner]
  rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- **Per-frequency spatial covariance gain under circular LTI haemodynamic filtering:**
entry `(p, q)` of the filtered spatial Gram `(K_h X)ᵀ (K_h X)` equals
`(1 / T) ∑ f, |ĥ(f)|² · (X̂_p(f) · conj(X̂_q(f)))`. -/
theorem spatialGram_circConv_dft {T P : ℕ} (hT : 0 < T) (h : Fin T → ℝ)
    (X : Matrix (Fin T) (Fin P) ℝ) (p q : Fin P) :
    ((spatialGram (circConvMatrix hT h * X) p q : ℝ) : ℂ) =
      (1 / (T : ℂ)) * ∑ f : Fin T,
        ((‖dft (fun t => (h t : ℂ)) f‖ ^ 2 : ℝ) : ℂ) *
          (dft (fun t => (X t p : ℂ)) f * starRingEnd ℂ (dft (fun t => (X t q : ℂ)) f)) := by
  let Y := circConvMatrix hT h * X
  have hcol : ∀ (r : Fin P) (t : Fin T),
      (Y t r : ℂ) = (((circConvMatrix hT h).mulVec (fun s => X s r) t : ℝ) : ℂ) := by
    intro r t
    simp [Y, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hgram : ((spatialGram Y p q : ℝ) : ℂ) =
      ∑ t : Fin T, (Y t p : ℂ) * starRingEnd ℂ (Y t q : ℂ) := by
    simp only [spatialGram, Matrix.mul_apply, Matrix.transpose_apply, Complex.conj_ofReal]
    push_cast
    rfl
  rw [hgram, parseval_inner hT]
  congr 1
  refine Finset.sum_congr rfl fun f _ => ?_
  have hp : dft (fun t => (Y t p : ℂ)) f =
      dft (fun t => (h t : ℂ)) f * dft (fun t => (X t p : ℂ)) f := by
    simp_rw [hcol p]
    exact dft_circConv hT h (fun s => X s p) f
  have hq : dft (fun t => (Y t q : ℂ)) f =
      dft (fun t => (h t : ℂ)) f * dft (fun t => (X t q : ℂ)) f := by
    simp_rw [hcol q]
    exact dft_circConv hT h (fun s => X s q) f
  rw [hp, hq, map_mul]
  have hnorm : dft (fun t => (h t : ℂ)) f * starRingEnd ℂ (dft (fun t => (h t : ℂ)) f) =
      ((‖dft (fun t => (h t : ℂ)) f‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc
    dft (fun t => (h t : ℂ)) f * dft (fun t => (X t p : ℂ)) f *
        (starRingEnd ℂ (dft (fun t => (h t : ℂ)) f) *
          starRingEnd ℂ (dft (fun t => (X t q : ℂ)) f))
        = (dft (fun t => (h t : ℂ)) f * starRingEnd ℂ (dft (fun t => (h t : ℂ)) f)) *
            (dft (fun t => (X t p : ℂ)) f * starRingEnd ℂ (dft (fun t => (X t q : ℂ)) f)) := by
          ring
    _ = ((‖dft (fun t => (h t : ℂ)) f‖ ^ 2 : ℝ) : ℂ) *
          (dft (fun t => (X t p : ℂ)) f * starRingEnd ℂ (dft (fun t => (X t q : ℂ)) f)) := by
          rw [hnorm]

/-- Fixed strictly-nonnegative unit-sum low-pass HRF-like kernel `h = (3/4, 1/4, 0, 0)` on `T = 4`. -/
def hrfKernel4Q : Fin 4 → ℚ := ![3 / 4, 1 / 4, 0, 0]

/-- Zero-mean `4 × 2` data matrix whose PR **decreases** under `hrfKernel4Q` (`2 → 49/29`). -/
def hrfDecreaseDataQ : Matrix (Fin 4) (Fin 2) ℚ :=
  !![1, 1; -1, 1; 1, -1; -1, -1]

/-- Zero-mean `4 × 2` data matrix whose PR **increases** under `hrfKernel4Q` (`25/17 → 169/89`). -/
def hrfIncreaseDataQ : Matrix (Fin 4) (Fin 2) ℚ :=
  !![2, 1; -2, 1; 2, -1; -2, -1]

/-- **Countermodel (computable `ℚ`):** the exact same positive, unit-sum low-pass kernel
`h = (3/4, 1/4, 0, 0)` decreases PR (`2 → 49/29`) on `hrfDecreaseDataQ` and increases PR
(`25/17 → 169/89`) on `hrfIncreaseDataQ`, both with zero column means. -/
theorem ltiFilter_pr_can_decrease_and_increase_Q :
    (∀ t : Fin 4, 0 ≤ hrfKernel4Q t) ∧
    (∑ t : Fin 4, hrfKernel4Q t = 1) ∧
    (prMatrixQ (sampleCovQ hrfDecreaseDataQ) = 2) ∧
    (prMatrixQ (sampleCovQ (circConvMatrixQ (by decide : 0 < 4) hrfKernel4Q * hrfDecreaseDataQ)) =
      49 / 29) ∧
    (prMatrixQ (sampleCovQ (circConvMatrixQ (by decide : 0 < 4) hrfKernel4Q * hrfDecreaseDataQ)) <
      prMatrixQ (sampleCovQ hrfDecreaseDataQ)) ∧
    (prMatrixQ (sampleCovQ hrfIncreaseDataQ) = 25 / 17) ∧
    (prMatrixQ (sampleCovQ (circConvMatrixQ (by decide : 0 < 4) hrfKernel4Q * hrfIncreaseDataQ)) =
      169 / 89) ∧
    (prMatrixQ (sampleCovQ hrfIncreaseDataQ) <
      prMatrixQ (sampleCovQ (circConvMatrixQ (by decide : 0 < 4) hrfKernel4Q * hrfIncreaseDataQ))) := by
  have hYdec : circConvMatrixQ (by decide : 0 < 4) hrfKernel4Q * hrfDecreaseDataQ =
      !![1 / 2, 1 / 2; -1 / 2, 1; 1 / 2, -1 / 2; -1 / 2, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [circConvMatrixQ, modSub, hrfKernel4Q, hrfDecreaseDataQ, Matrix.mul_apply,
        Fin.sum_univ_four] <;> norm_num
  have hYinc : circConvMatrixQ (by decide : 0 < 4) hrfKernel4Q * hrfIncreaseDataQ =
      !![1, 1 / 2; -1, 1; 1, -1 / 2; -1, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [circConvMatrixQ, modSub, hrfKernel4Q, hrfIncreaseDataQ, Matrix.mul_apply,
        Fin.sum_univ_four] <;> norm_num
  have hCdec : sampleCovQ hrfDecreaseDataQ = !![1, 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sampleCovQ, centerColsQ, hrfDecreaseDataQ, Matrix.mul_apply, Fin.sum_univ_four] <;>
      norm_num
  have hCFdec : sampleCovQ (circConvMatrixQ (by decide : 0 < 4) hrfKernel4Q * hrfDecreaseDataQ) =
      !![1 / 4, 0; 0, 5 / 8] := by
    rw [hYdec]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sampleCovQ, centerColsQ, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hCinc : sampleCovQ hrfIncreaseDataQ = !![4, 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sampleCovQ, centerColsQ, hrfIncreaseDataQ, Matrix.mul_apply, Fin.sum_univ_four] <;>
      norm_num
  have hCFinc : sampleCovQ (circConvMatrixQ (by decide : 0 < 4) hrfKernel4Q * hrfIncreaseDataQ) =
      !![1, 0; 0, 5 / 8] := by
    rw [hYinc]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sampleCovQ, centerColsQ, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hpr1 : prMatrixQ (sampleCovQ hrfDecreaseDataQ) = 2 := by
    rw [hCdec]
    norm_num [prMatrixQ, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  have hpr2 : prMatrixQ (sampleCovQ (circConvMatrixQ (by decide : 0 < 4) hrfKernel4Q *
      hrfDecreaseDataQ)) = 49 / 29 := by
    rw [hCFdec]
    norm_num [prMatrixQ, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  have hpr3 : prMatrixQ (sampleCovQ hrfIncreaseDataQ) = 25 / 17 := by
    rw [hCinc]
    norm_num [prMatrixQ, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  have hpr4 : prMatrixQ (sampleCovQ (circConvMatrixQ (by decide : 0 < 4) hrfKernel4Q *
      hrfIncreaseDataQ)) = 169 / 89 := by
    rw [hCFinc]
    norm_num [prMatrixQ, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_, hpr1, hpr2, by rw [hpr1, hpr2]; norm_num, hpr3, hpr4,
    by rw [hpr3, hpr4]; norm_num⟩
  · intro t; fin_cases t <;> norm_num [hrfKernel4Q]
  · simp [Fin.sum_univ_four, hrfKernel4Q]; norm_num

/-- **Countermodel (real `ℝ`):** there exists a fixed nonnegative, unit-sum LTI kernel `h` on
`T = 4` and two zero-mean `4 × 2` data matrices `X_dec`, `X_inc` such that circular haemodynamic
filtering strictly decreases sample-covariance PR on `X_dec` and strictly increases it on `X_inc`. -/
theorem ltiFilter_pr_can_decrease_and_increase :
    ∃ (h : Fin 4 → ℝ) (X_dec X_inc : Matrix (Fin 4) (Fin 2) ℝ),
      (∀ t, 0 ≤ h t) ∧ (∑ t, h t = 1) ∧
      prMatrix (sampleCov (circConvMatrix (by decide : 0 < 4) h * X_dec)) <
        prMatrix (sampleCov X_dec) ∧
      prMatrix (sampleCov X_inc) <
        prMatrix (sampleCov (circConvMatrix (by decide : 0 < 4) h * X_inc)) := by
  let h : Fin 4 → ℝ := fun t => (hrfKernel4Q t : ℝ)
  let X_dec : Matrix (Fin 4) (Fin 2) ℝ := hrfDecreaseDataQ.map Rat.cast
  let X_inc : Matrix (Fin 4) (Fin 2) ℝ := hrfIncreaseDataQ.map Rat.cast
  have hcast_cov : ∀ (M : Matrix (Fin 4) (Fin 2) ℚ),
      sampleCov (M.map (Rat.cast : ℚ → ℝ)) = (sampleCovQ M).map Rat.cast := by
    intro M
    ext i j
    simp [sampleCov, sampleCovQ, centerCols, centerColsQ, Matrix.mul_apply, Matrix.transpose_apply]
  have hcast_filt : ∀ (M : Matrix (Fin 4) (Fin 2) ℚ),
      circConvMatrix (by decide : 0 < 4) h * M.map (Rat.cast : ℚ → ℝ) =
        (circConvMatrixQ (by decide : 0 < 4) hrfKernel4Q * M).map Rat.cast := by
    intro M
    ext i j
    simp [circConvMatrix, circConvMatrixQ, h, Matrix.mul_apply]
  have hQ := ltiFilter_pr_can_decrease_and_increase_Q
  refine ⟨h, X_dec, X_inc, ?_, ?_, ?_, ?_⟩
  · intro t
    exact Rat.cast_nonneg.mpr (hQ.1 t)
  · have hsum := congrArg (Rat.cast : ℚ → ℝ) hQ.2.1
    simpa [h] using hsum
  · rw [hcast_filt, hcast_cov, hcast_cov, ← prMatrixQ_cast_eq, ← prMatrixQ_cast_eq]
    exact_mod_cast hQ.2.2.2.2.1
  · rw [hcast_filt, hcast_cov, hcast_cov, ← prMatrixQ_cast_eq, ← prMatrixQ_cast_eq]
    exact_mod_cast hQ.2.2.2.2.2.2.2

/-- **Rank and covariance laws for temporal subsampling `S * X`:**
subsampling `T` time points to `T'` time points never increases rank, caps rank by `T'`, and
transforms temporal Gram by `S G Sᵀ` while restricting spatial Gram to the selected rows. -/
theorem subsample_rank_and_covariance {T' T P : ℕ} (idx : Fin T' → Fin T)
    (X : Matrix (Fin T) (Fin P) ℝ) :
    (subsampleMatrix idx * X).rank ≤ X.rank ∧
    (subsampleMatrix idx * X).rank ≤ T' ∧
    temporalGram (subsampleMatrix idx * X) =
      subsampleMatrix idx * temporalGram X * (subsampleMatrix idx)ᵀ ∧
    (∀ p q : Fin P, spatialGram (subsampleMatrix idx * X) p q =
      ∑ t' : Fin T', X (idx t') p * X (idx t') q) := by
  have h1 : (subsampleMatrix idx * X).rank ≤ X.rank := Matrix.rank_mul_le_right _ _
  have h2 : (subsampleMatrix idx * X).rank ≤ T' := by
    simpa using Matrix.rank_le_height (subsampleMatrix idx * X)
  have h3 := (ltiFilter_covariance_laws (subsampleMatrix idx) X).1
  have h4 : ∀ p q : Fin P, spatialGram (subsampleMatrix idx * X) p q =
      ∑ t' : Fin T', X (idx t') p * X (idx t') q := by
    intro p q
    simp [spatialGram, Matrix.mul_apply, Matrix.transpose_apply, subsampleMatrix]
  exact ⟨h1, h2, h3, h4⟩

/-- Regular `2×` temporal subsampling map `t' ↦ 2 * t'` from `Fin 4` into `Fin 8`. -/
def evenSubsampleIdx : Fin 4 → Fin 8 :=
  fun i => ⟨2 * i.val, by omega⟩

/-- Zero-mean `8 × 2` data matrix whose PR **decreases** under `2×` subsampling (`2 → 1`). -/
def subDecreaseDataQ : Matrix (Fin 8) (Fin 2) ℚ :=
  !![1, 0; 0, 1; -1, 0; 0, -1; 1, 0; 0, 1; -1, 0; 0, -1]

/-- Zero-mean `8 × 2` data matrix whose PR **increases** under `2×` subsampling (`50/41 → 2`). -/
def subIncreaseDataQ : Matrix (Fin 8) (Fin 2) ℚ :=
  !![1, 0; 2, 0; -1, 0; -2, 0; 0, 1; 2, 0; 0, -1; -2, 0]

/-- **Countermodel (computable `ℚ`):** regular `2×` temporal subsampling strictly decreases PR
(`2 → 1`) on `subDecreaseDataQ` and strictly increases PR (`50/41 → 2`) on `subIncreaseDataQ`. -/
theorem subsample_pr_can_decrease_and_increase_Q :
    (prMatrixQ (sampleCovQ subDecreaseDataQ) = 2) ∧
    (prMatrixQ (sampleCovQ (subsampleMatrixQ evenSubsampleIdx * subDecreaseDataQ)) = 1) ∧
    (prMatrixQ (sampleCovQ (subsampleMatrixQ evenSubsampleIdx * subDecreaseDataQ)) <
      prMatrixQ (sampleCovQ subDecreaseDataQ)) ∧
    (prMatrixQ (sampleCovQ subIncreaseDataQ) = 50 / 41) ∧
    (prMatrixQ (sampleCovQ (subsampleMatrixQ evenSubsampleIdx * subIncreaseDataQ)) = 2) ∧
    (prMatrixQ (sampleCovQ subIncreaseDataQ) <
      prMatrixQ (sampleCovQ (subsampleMatrixQ evenSubsampleIdx * subIncreaseDataQ))) := by
  have hSdec : subsampleMatrixQ evenSubsampleIdx * subDecreaseDataQ =
      !![1, 0; -1, 0; 1, 0; -1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [subsampleMatrixQ_mul_apply, evenSubsampleIdx, subDecreaseDataQ]
  have hSinc : subsampleMatrixQ evenSubsampleIdx * subIncreaseDataQ =
      !![1, 0; -1, 0; 0, 1; 0, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [subsampleMatrixQ_mul_apply, evenSubsampleIdx, subIncreaseDataQ]
  have hCdec : sampleCovQ subDecreaseDataQ = !![1 / 2, 0; 0, 1 / 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sampleCovQ, centerColsQ, subDecreaseDataQ, Matrix.mul_apply, Fin.sum_univ_eight] <;>
      norm_num
  have hCSdec : sampleCovQ (subsampleMatrixQ evenSubsampleIdx * subDecreaseDataQ) =
      !![1, 0; 0, 0] := by
    rw [hSdec]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sampleCovQ, centerColsQ, Matrix.mul_apply, Fin.sum_univ_four]
    norm_num
  have hCinc : sampleCovQ subIncreaseDataQ = !![9 / 4, 0; 0, 1 / 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sampleCovQ, centerColsQ, subIncreaseDataQ, Matrix.mul_apply, Fin.sum_univ_eight] <;>
      norm_num
  have hCSinc : sampleCovQ (subsampleMatrixQ evenSubsampleIdx * subIncreaseDataQ) =
      !![1 / 2, 0; 0, 1 / 2] := by
    rw [hSinc]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sampleCovQ, centerColsQ, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hpr1 : prMatrixQ (sampleCovQ subDecreaseDataQ) = 2 := by
    rw [hCdec]
    norm_num [prMatrixQ, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  have hpr2 : prMatrixQ (sampleCovQ (subsampleMatrixQ evenSubsampleIdx * subDecreaseDataQ)) = 1 := by
    rw [hCSdec]
    norm_num [prMatrixQ, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  have hpr3 : prMatrixQ (sampleCovQ subIncreaseDataQ) = 50 / 41 := by
    rw [hCinc]
    norm_num [prMatrixQ, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  have hpr4 : prMatrixQ (sampleCovQ (subsampleMatrixQ evenSubsampleIdx * subIncreaseDataQ)) = 2 := by
    rw [hCSinc]
    norm_num [prMatrixQ, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨hpr1, hpr2, by rw [hpr1, hpr2]; norm_num, hpr3, hpr4, by rw [hpr3, hpr4]; norm_num⟩

/-- **Countermodel (real `ℝ`):** regular `2×` temporal subsampling can either decrease or increase
sample-covariance PR. -/
theorem subsample_pr_can_decrease_and_increase :
    ∃ (X_dec X_inc : Matrix (Fin 8) (Fin 2) ℝ),
      prMatrix (sampleCov (subsampleMatrix evenSubsampleIdx * X_dec)) <
        prMatrix (sampleCov X_dec) ∧
      prMatrix (sampleCov X_inc) <
        prMatrix (sampleCov (subsampleMatrix evenSubsampleIdx * X_inc)) := by
  let X_dec : Matrix (Fin 8) (Fin 2) ℝ := subDecreaseDataQ.map Rat.cast
  let X_inc : Matrix (Fin 8) (Fin 2) ℝ := subIncreaseDataQ.map Rat.cast
  have hcast_cov : ∀ {T : ℕ} (M : Matrix (Fin T) (Fin 2) ℚ),
      sampleCov (M.map (Rat.cast : ℚ → ℝ)) = (sampleCovQ M).map Rat.cast := by
    intro T M
    ext i j
    simp [sampleCov, sampleCovQ, centerCols, centerColsQ, Matrix.mul_apply, Matrix.transpose_apply]
  have hcast_sub : ∀ (M : Matrix (Fin 8) (Fin 2) ℚ),
      subsampleMatrix evenSubsampleIdx * M.map (Rat.cast : ℚ → ℝ) =
        (subsampleMatrixQ evenSubsampleIdx * M).map Rat.cast := by
    intro M
    ext i j
    simp [subsampleMatrix, subsampleMatrixQ, Matrix.mul_apply]
  have hQ := subsample_pr_can_decrease_and_increase_Q
  refine ⟨X_dec, X_inc, ?_, ?_⟩
  · rw [hcast_sub, hcast_cov, hcast_cov, ← prMatrixQ_cast_eq, ← prMatrixQ_cast_eq]
    exact_mod_cast hQ.2.2.1
  · rw [hcast_sub, hcast_cov, hcast_cov, ← prMatrixQ_cast_eq, ← prMatrixQ_cast_eq]
    exact_mod_cast hQ.2.2.2.2.2

end FilteringAndSubsampling

/-! ### Section 3: Split-Half Cross-Validated PCA (`cvPCA`) over a Finite Probability Space -/

section SplitHalfCvPCA

/-- Expectation of a real random variable over a finite probability distribution
`p : Landauer.ProbDist Ω`. -/
noncomputable def expect {Ω : Type*} [Fintype Ω] (p : Landauer.ProbDist Ω) (f : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, p.prob ω * f ω

/-- Entrywise expectation of a matrix-valued random variable over `p : Landauer.ProbDist Ω`. -/
noncomputable def expectMatrix {Ω : Type*} [Fintype Ω] {M N : ℕ}
    (p : Landauer.ProbDist Ω) (A : Ω → Matrix (Fin M) (Fin N) ℝ) : Matrix (Fin M) (Fin N) ℝ :=
  fun i j => expect p (fun ω => A ω i j)

/-- Outer product `(u vᵀ) i j = u i * v j`. -/
def outerProd {P : ℕ} (u v : Fin P → ℝ) : Matrix (Fin P) (Fin P) ℝ :=
  fun i j => u i * v j

theorem expect_add {Ω : Type*} [Fintype Ω] (p : Landauer.ProbDist Ω) (f g : Ω → ℝ) :
    expect p (fun ω => f ω + g ω) = expect p f + expect p g := by
  unfold expect
  simp_rw [mul_add, Finset.sum_add_distrib]

theorem expect_const_mul {Ω : Type*} [Fintype Ω] (p : Landauer.ProbDist Ω) (c : ℝ) (f : Ω → ℝ) :
    expect p (fun ω => c * f ω) = c * expect p f := by
  unfold expect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => by ring

theorem expect_nonneg {Ω : Type*} [Fintype Ω] (p : Landauer.ProbDist Ω) {f : Ω → ℝ}
    (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ expect p f :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (p.nonneg ω) (hf ω)

/-- Product of two finite probability distributions on `Ω₁ × Ω₂`. -/
noncomputable def prodDist {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (p₁ : Landauer.ProbDist Ω₁) (p₂ : Landauer.ProbDist Ω₂) :
    Landauer.ProbDist (Ω₁ × Ω₂) where
  prob ω := p₁.prob ω.1 * p₂.prob ω.2
  nonneg ω := mul_nonneg (p₁.nonneg ω.1) (p₂.nonneg ω.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, p₂.sum_eq_one, mul_one]
    exact p₁.sum_eq_one

theorem expect_prodDist_factor {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (p₁ : Landauer.ProbDist Ω₁) (p₂ : Landauer.ProbDist Ω₂)
    (f : Ω₁ → ℝ) (g : Ω₂ → ℝ) :
    expect (prodDist p₁ p₂) (fun ω => f ω.1 * g ω.2) = expect p₁ f * expect p₂ g := by
  unfold expect prodDist
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- **Split-half observation model (`SplitHalfModel Ω P`):**
two observed halves `X₁ = S + E₁` and `X₂ = S + E₂` in `ℝ^P` over a finite probability space
`(Ω, p)`, where `S` is the shared component and `E₁`, `E₂` are the non-shared variations
(variation independent across halves, mean zero and uncorrelated with `S` and each other). -/
structure SplitHalfModel (Ω : Type*) [Fintype Ω] (P : ℕ) where
  /-- Underlying finite probability distribution. -/
  dist : Landauer.ProbDist Ω
  /-- Shared component reproduced across both halves. -/
  shared : Ω → Fin P → ℝ
  /-- Half-1 non-shared variation (independent across halves). -/
  nonShared₁ : Ω → Fin P → ℝ
  /-- Half-2 non-shared variation (independent across halves). -/
  nonShared₂ : Ω → Fin P → ℝ
  /-- Mean zero of half-1 non-shared variation. -/
  mean_nonShared₁ : ∀ i : Fin P, expect dist (fun ω => nonShared₁ ω i) = 0
  /-- Mean zero of half-2 non-shared variation. -/
  mean_nonShared₂ : ∀ i : Fin P, expect dist (fun ω => nonShared₂ ω i) = 0
  /-- Shared component is uncorrelated with half-2 non-shared variation. -/
  cross_shared_nonShared₂ :
    ∀ i j : Fin P, expect dist (fun ω => shared ω i * nonShared₂ ω j) = 0
  /-- Half-1 non-shared variation is uncorrelated with shared component. -/
  cross_nonShared₁_shared :
    ∀ i j : Fin P, expect dist (fun ω => nonShared₁ ω i * shared ω j) = 0
  /-- Non-shared variations in halves 1 and 2 are uncorrelated across halves. -/
  cross_nonShared₁_nonShared₂ :
    ∀ i j : Fin P, expect dist (fun ω => nonShared₁ ω i * nonShared₂ ω j) = 0

namespace SplitHalfModel

variable {Ω : Type*} [Fintype Ω] {P : ℕ}

/-- Observed half-1 population vector `X₁(ω) = S(ω) + E₁(ω)`. -/
def half₁ (m : SplitHalfModel Ω P) (ω : Ω) : Fin P → ℝ :=
  fun i => m.shared ω i + m.nonShared₁ ω i

/-- Observed half-2 population vector `X₂(ω) = S(ω) + E₂(ω)`. -/
def half₂ (m : SplitHalfModel Ω P) (ω : Ω) : Fin P → ℝ :=
  fun i => m.shared ω i + m.nonShared₂ ω i

/-- True shared second-moment / covariance matrix `𝔼[S Sᵀ]`. -/
noncomputable def sharedCov (m : SplitHalfModel Ω P) : Matrix (Fin P) (Fin P) ℝ :=
  expectMatrix m.dist (fun ω => outerProd (m.shared ω) (m.shared ω))

/-- Expected cross-covariance matrix `𝔼[X₁ X₂ᵀ]` between the two halves. -/
noncomputable def expectedCrossCov (m : SplitHalfModel Ω P) : Matrix (Fin P) (Fin P) ℝ :=
  expectMatrix m.dist (fun ω => outerProd (m.half₁ ω) (m.half₂ ω))

/-- Symmetrized expected cross-covariance `(1/2)(𝔼[X₁ X₂ᵀ] + 𝔼[X₁ X₂ᵀ]ᵀ)`. -/
noncomputable def expectedSymCrossCov (m : SplitHalfModel Ω P) : Matrix (Fin P) (Fin P) ℝ :=
  (1 / 2 : ℝ) • (m.expectedCrossCov + m.expectedCrossCovᵀ)

/-- Expected within-half-1 covariance `𝔼[X₁ X₁ᵀ]`. -/
noncomputable def expectedWithinCov₁ (m : SplitHalfModel Ω P) : Matrix (Fin P) (Fin P) ℝ :=
  expectMatrix m.dist (fun ω => outerProd (m.half₁ ω) (m.half₁ ω))

/-- Non-shared variation covariance in half 1: `𝔼[E₁ E₁ᵀ]`. -/
noncomputable def nonSharedCov₁ (m : SplitHalfModel Ω P) : Matrix (Fin P) (Fin P) ℝ :=
  expectMatrix m.dist (fun ω => outerProd (m.nonShared₁ ω) (m.nonShared₁ ω))

/-- Single-draw cross-validated variance along projection vector `u : Fin P → ℝ`:
`(X₁ · u) * (X₂ · u)`. -/
def cvVar (m : SplitHalfModel Ω P) (ω : Ω) (u : Fin P → ℝ) : ℝ :=
  dotProduct (m.half₁ ω) u * dotProduct (m.half₂ ω) u

/-- Construct a `SplitHalfModel` from genuine product-space independence of `(S, E₁, E₂)` with
mean-zero non-shared parts `E₁` and `E₂`. -/
noncomputable def ofProductSpace {ΩS Ω₁ Ω₂ : Type*} [Fintype ΩS] [Fintype Ω₁] [Fintype Ω₂]
    (pS : Landauer.ProbDist ΩS) (p₁ : Landauer.ProbDist Ω₁) (p₂ : Landauer.ProbDist Ω₂)
    (S : ΩS → Fin P → ℝ) (E₁ : Ω₁ → Fin P → ℝ) (E₂ : Ω₂ → Fin P → ℝ)
    (hE₁ : ∀ i : Fin P, expect p₁ (fun ω => E₁ ω i) = 0)
    (hE₂ : ∀ i : Fin P, expect p₂ (fun ω => E₂ ω i) = 0) :
    SplitHalfModel (ΩS × (Ω₁ × Ω₂)) P where
  dist := prodDist pS (prodDist p₁ p₂)
  shared ω := S ω.1
  nonShared₁ ω := E₁ ω.2.1
  nonShared₂ ω := E₂ ω.2.2
  mean_nonShared₁ i := by
    have h4 : expect p₂ (fun _ => (1 : ℝ)) = 1 := by simp [expect, p₂.sum_eq_one]
    have h2 : expect (prodDist p₁ p₂) (fun ab => E₁ ab.1 i) = 0 := by
      simpa [h4, hE₁ i] using expect_prodDist_factor p₁ p₂ (fun a => E₁ a i) (fun _ => (1 : ℝ))
    have h3 : expect pS (fun _ => (1 : ℝ)) = 1 := by simp [expect, pS.sum_eq_one]
    simpa [h2, h3] using
      expect_prodDist_factor pS (prodDist p₁ p₂) (fun _ => (1 : ℝ)) (fun ab => E₁ ab.1 i)
  mean_nonShared₂ i := by
    have h4 : expect p₁ (fun _ => (1 : ℝ)) = 1 := by simp [expect, p₁.sum_eq_one]
    have h2 : expect (prodDist p₁ p₂) (fun ab => E₂ ab.2 i) = 0 := by
      simpa [h4, hE₂ i] using expect_prodDist_factor p₁ p₂ (fun _ => (1 : ℝ)) (fun b => E₂ b i)
    have h3 : expect pS (fun _ => (1 : ℝ)) = 1 := by simp [expect, pS.sum_eq_one]
    simpa [h2, h3] using
      expect_prodDist_factor pS (prodDist p₁ p₂) (fun _ => (1 : ℝ)) (fun ab => E₂ ab.2 i)
  cross_shared_nonShared₂ i j := by
    have h4 : expect p₁ (fun _ => (1 : ℝ)) = 1 := by simp [expect, p₁.sum_eq_one]
    have h2 : expect (prodDist p₁ p₂) (fun ab => E₂ ab.2 j) = 0 := by
      simpa [h4, hE₂ j] using expect_prodDist_factor p₁ p₂ (fun _ => (1 : ℝ)) (fun b => E₂ b j)
    simpa [h2] using
      expect_prodDist_factor pS (prodDist p₁ p₂) (fun s => S s i) (fun ab => E₂ ab.2 j)
  cross_nonShared₁_shared i j := by
    have h4 : expect p₂ (fun _ => (1 : ℝ)) = 1 := by simp [expect, p₂.sum_eq_one]
    have h2 : expect (prodDist p₁ p₂) (fun ab => E₁ ab.1 i) = 0 := by
      simpa [h4, hE₁ i] using expect_prodDist_factor p₁ p₂ (fun a => E₁ a i) (fun _ => (1 : ℝ))
    have hcomm : (fun ω : ΩS × (Ω₁ × Ω₂) => E₁ ω.2.1 i * S ω.1 j) =
        fun ω => S ω.1 j * E₁ ω.2.1 i := by funext ω; ring
    rw [hcomm]
    simpa [h2] using
      expect_prodDist_factor pS (prodDist p₁ p₂) (fun s => S s j) (fun ab => E₁ ab.1 i)
  cross_nonShared₁_nonShared₂ i j := by
    have h2 : expect (prodDist p₁ p₂) (fun ab => E₁ ab.1 i * E₂ ab.2 j) = 0 := by
      simpa [hE₁ i, hE₂ j] using expect_prodDist_factor p₁ p₂ (fun a => E₁ a i) (fun b => E₂ b j)
    have h3 : expect pS (fun _ => (1 : ℝ)) = 1 := by simp [expect, pS.sum_eq_one]
    simpa [h2, h3] using
      expect_prodDist_factor pS (prodDist p₁ p₂) (fun _ => (1 : ℝ))
        (fun ab => E₁ ab.1 i * E₂ ab.2 j)

/-- **Cross-covariance unbiasedness (`𝔼[X₁ X₂ᵀ] = 𝔼[S Sᵀ]`):**
non-shared variations independent across halves vanish identically from the cross-covariance. -/
theorem expect_crossCov_eq_sharedCov (m : SplitHalfModel Ω P) :
    m.expectedCrossCov = m.sharedCov ∧ m.expectedSymCrossCov = m.sharedCov := by
  have hmain : m.expectedCrossCov = m.sharedCov := by
    ext i j
    simp only [expectedCrossCov, sharedCov, expectMatrix, outerProd, half₁, half₂]
    have hexp :
        (fun ω => (m.shared ω i + m.nonShared₁ ω i) * (m.shared ω j + m.nonShared₂ ω j)) =
          fun ω => (m.shared ω i * m.shared ω j + m.shared ω i * m.nonShared₂ ω j) +
            (m.nonShared₁ ω i * m.shared ω j + m.nonShared₁ ω i * m.nonShared₂ ω j) := by
      funext ω; ring
    rw [hexp, expect_add, expect_add, expect_add,
      m.cross_shared_nonShared₂ i j, m.cross_nonShared₁_shared i j,
      m.cross_nonShared₁_nonShared₂ i j]
    ring
  have hsym : m.sharedCovᵀ = m.sharedCov := by
    ext i j
    simp only [Matrix.transpose_apply, sharedCov, expectMatrix, outerProd, expect]
    refine Finset.sum_congr rfl fun ω _ => by ring
  refine ⟨hmain, ?_⟩
  unfold expectedSymCrossCov
  rw [hmain, hsym]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- **Multi-sample empirical cross-covariance unbiasedness (even under temporal autocorrelation):**
for `T ≥ 1` identically distributed marginal samples `m_t` sharing the same shared covariance `S_cov`,
the empirical cross-covariance `(1 / T) ∑_t X₁(t) X₂(t)ᵀ` has expectation `S_cov`. -/
theorem expect_empiricalCrossCov_eq_sharedCov {T : ℕ} (hT : 0 < T)
    (ms : Fin T → SplitHalfModel Ω P) (S_cov : Matrix (Fin P) (Fin P) ℝ)
    (hdist : ∀ t : Fin T, (ms t).dist = (ms ⟨0, hT⟩).dist)
    (hsame : ∀ t : Fin T, (ms t).sharedCov = S_cov) :
    expectMatrix (ms ⟨0, hT⟩).dist
      (fun ω => (1 / (T : ℝ)) • ∑ t : Fin T, outerProd ((ms t).half₁ ω) ((ms t).half₂ ω)) = S_cov := by
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  ext i j
  simp only [expectMatrix, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [expect_const_mul]
  have hsum : expect (ms ⟨0, hT⟩).dist
      (fun ω => ∑ t : Fin T, outerProd ((ms t).half₁ ω) ((ms t).half₂ ω) i j) =
      ∑ t : Fin T, expect (ms t).dist
        (fun ω => outerProd ((ms t).half₁ ω) ((ms t).half₂ ω) i j) := by
    unfold expect
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hdist t]
  rw [hsum]
  have hterm : ∀ t : Fin T,
      expect (ms t).dist (fun ω => outerProd ((ms t).half₁ ω) ((ms t).half₂ ω) i j) = S_cov i j := by
    intro t
    have h1 := (ms t).expect_crossCov_eq_sharedCov.1
    have h2 := congrFun (congrFun (h1.trans (hsame t)) i) j
    simpa [expectedCrossCov, expectMatrix] using h2
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hTne]

/-- **cvPCA quadratic-form unbiasedness:** for any fixed projection vector `u : Fin P → ℝ`,
`𝔼[(X₁ · u)(X₂ · u)] = uᵀ Σ_S u`. -/
theorem expect_cvVar_eq_sharedQuadForm (m : SplitHalfModel Ω P) (u : Fin P → ℝ) :
    expect m.dist (fun ω => m.cvVar ω u) = dotProduct u (m.sharedCov.mulVec u) := by
  have hcross : ∀ i j : Fin P,
      expect m.dist (fun ω => m.half₁ ω i * m.half₂ ω j) = m.sharedCov i j := by
    intro i j
    have h1 := congrFun (congrFun m.expect_crossCov_eq_sharedCov.1 i) j
    simpa [expectedCrossCov, expectMatrix, outerProd] using h1
  unfold cvVar dotProduct Matrix.mulVec
  simp only [dotProduct]
  calc
    expect m.dist (fun ω => (∑ i : Fin P, m.half₁ ω i * u i) * ∑ j : Fin P, m.half₂ ω j * u j)
        = ∑ ω : Ω, ∑ i : Fin P, ∑ j : Fin P,
            m.dist.prob ω * (m.half₁ ω i * m.half₂ ω j) * (u i * u j) := by
          unfold expect
          refine Finset.sum_congr rfl fun ω _ => ?_
          dsimp only
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i : Fin P, ∑ j : Fin P,
          (∑ ω : Ω, m.dist.prob ω * (m.half₁ ω i * m.half₂ ω j)) * (u i * u j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
    _ = ∑ i : Fin P, ∑ j : Fin P, m.sharedCov i j * (u i * u j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [← hcross i j]
          rfl
    _ = ∑ i : Fin P, u i * ∑ j : Fin P, m.sharedCov i j * u j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring

/-- **cvPCA spectrum unbiasedness:** along any unit eigenvector `u` of the shared covariance
`Σ_S` with eigenvalue `λ`, the expected cross-validated variance equals `λ` exactly. -/
theorem expect_cvSpectrum_eq_sharedEigenvalue (m : SplitHalfModel Ω P)
    (u : Fin P → ℝ) (lam : ℝ)
    (heig : m.sharedCov.mulVec u = lam • u) (hunit : dotProduct u u = 1) :
    expect m.dist (fun ω => m.cvVar ω u) = lam := by
  rw [m.expect_cvVar_eq_sharedQuadForm u, heig, dotProduct_smul, hunit, smul_eq_mul, mul_one]

/-- **Null control for pure non-shared variation (e.g., scanner thermal variance):**
when the shared component vanishes (`S = 0`), the expected cvPCA variance is identically `0` along
every direction `u`. -/
theorem expect_cvVar_eq_zero_of_no_shared (m : SplitHalfModel Ω P)
    (hS0 : ∀ ω i, m.shared ω i = 0) (u : Fin P → ℝ) :
    expect m.dist (fun ω => m.cvVar ω u) = 0 := by
  rw [m.expect_cvVar_eq_sharedQuadForm u]
  have hcov0 : m.sharedCov = 0 := by
    ext i j
    simp [sharedCov, expectMatrix, outerProd, expect, hS0]
  simp [hcov0]

/-- **Within-half covariance inflation contrast:**
unlike cross-covariance, within-half variance `𝔼[(X₁ · u)²]` adds the non-shared variance
`𝔼[(E₁ · u)²] ≥ 0` on top of the shared variance `uᵀ Σ_S u`. -/
theorem expect_withinVar_eq_shared_add_nonShared (m : SplitHalfModel Ω P) (u : Fin P → ℝ) :
    expect m.dist (fun ω => (dotProduct (m.half₁ ω) u) ^ 2) =
      dotProduct u (m.sharedCov.mulVec u) +
        expect m.dist (fun ω => (dotProduct (m.nonShared₁ ω) u) ^ 2) ∧
    dotProduct u (m.sharedCov.mulVec u) ≤
      expect m.dist (fun ω => (dotProduct (m.half₁ ω) u) ^ 2) := by
  have hcross_u :
      expect m.dist (fun ω => dotProduct (m.shared ω) u * dotProduct (m.nonShared₁ ω) u) = 0 := by
    unfold dotProduct expect
    calc
      ∑ ω : Ω, m.dist.prob ω * ((∑ i : Fin P, m.shared ω i * u i) *
          ∑ j : Fin P, m.nonShared₁ ω j * u j)
          = ∑ i : Fin P, ∑ j : Fin P,
              (∑ ω : Ω, m.dist.prob ω * (m.nonShared₁ ω j * m.shared ω i)) * (u i * u j) := by
            trans (∑ ω : Ω, ∑ i : Fin P, ∑ j : Fin P,
              m.dist.prob ω * (m.nonShared₁ ω j * m.shared ω i) * (u i * u j))
            · refine Finset.sum_congr rfl fun ω _ => ?_
              rw [Finset.sum_mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
      _ = ∑ i : Fin P, ∑ j : Fin P, 0 * (u i * u j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            have hc := m.cross_nonShared₁_shared j i
            unfold expect at hc
            rw [hc]
      _ = 0 := by simp
  have hshared_u :
      expect m.dist (fun ω => (dotProduct (m.shared ω) u) ^ 2) =
        dotProduct u (m.sharedCov.mulVec u) := by
    unfold dotProduct Matrix.mulVec sharedCov expectMatrix outerProd expect
    calc
      ∑ ω : Ω, m.dist.prob ω * (∑ i : Fin P, m.shared ω i * u i) ^ 2
          = ∑ ω : Ω, ∑ i : Fin P, ∑ j : Fin P,
              m.dist.prob ω * (m.shared ω i * m.shared ω j) * (u i * u j) := by
            refine Finset.sum_congr rfl fun ω _ => ?_
            rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : Fin P, ∑ j : Fin P,
            (∑ ω : Ω, m.dist.prob ω * (m.shared ω i * m.shared ω j)) * (u i * u j) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
      _ = ∑ i : Fin P, u i *
            ∑ j : Fin P, (∑ ω : Ω, m.dist.prob ω * (m.shared ω i * m.shared ω j)) * u j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
  have hexpand :
      (fun ω => (dotProduct (m.half₁ ω) u) ^ 2) =
        fun ω => ((dotProduct (m.shared ω) u) ^ 2 +
          2 * (dotProduct (m.shared ω) u * dotProduct (m.nonShared₁ ω) u)) +
          (dotProduct (m.nonShared₁ ω) u) ^ 2 := by
    funext ω
    have hlin : dotProduct (m.half₁ ω) u =
        dotProduct (m.shared ω) u + dotProduct (m.nonShared₁ ω) u := by
      unfold half₁ dotProduct
      simp_rw [add_mul, Finset.sum_add_distrib]
    rw [hlin]
    ring
  have heq :
      expect m.dist (fun ω => (dotProduct (m.half₁ ω) u) ^ 2) =
        dotProduct u (m.sharedCov.mulVec u) +
          expect m.dist (fun ω => (dotProduct (m.nonShared₁ ω) u) ^ 2) := by
    rw [hexpand, expect_add, expect_add, expect_const_mul, hshared_u, hcross_u]
    ring
  have hnn : 0 ≤ expect m.dist (fun ω => (dotProduct (m.nonShared₁ ω) u) ^ 2) :=
    expect_nonneg m.dist fun ω => sq_nonneg _
  exact ⟨heq, by linarith⟩

end SplitHalfModel

end SplitHalfCvPCA

/-! ### Section 4: Phase-Randomised Surrogates on a Finite DFT -/

section PhaseSurrogates

/-- Conjugate symmetry of a complex spectrum on `Fin T`: `X(-f mod T) = conj(X(f))`. -/
def IsConjSymm {T : ℕ} (hT : 0 < T) (X : Fin T → ℂ) : Prop :=
  ∀ f : Fin T, X (modNeg hT f) = starRingEnd ℂ (X f)

/-- Unit-modulus frequency-bin phase factors `‖φ f‖ = 1`. -/
def IsUnitPhase {T : ℕ} (φ : Fin T → ℂ) : Prop :=
  ∀ f : Fin T, ‖φ f‖ = 1

/-- Power spectrum `|X̂(f)|²` of a real signal `x : Fin T → ℝ`. -/
noncomputable def powerSpectrum {T : ℕ} (x : Fin T → ℝ) (f : Fin T) : ℝ :=
  ‖dft (fun t => (x t : ℂ)) f‖ ^ 2

/-- Cross-spectrum `X̂(f) · conj(Ŷ(f))` of two real channels `x, y : Fin T → ℝ`. -/
noncomputable def crossSpectrum {T : ℕ} (x y : Fin T → ℝ) (f : Fin T) : ℂ :=
  dft (fun t => (x t : ℂ)) f * starRingEnd ℂ (dft (fun t => (y t : ℂ)) f)

/-- Circular autocorrelation `∑ t, x (t + τ) * x t` of a real channel `x : Fin T → ℝ`. -/
def circAutocorr {T : ℕ} (hT : 0 < T) (x : Fin T → ℝ) (τ : Fin T) : ℝ :=
  ∑ t : Fin T, x (modAdd hT t τ) * x t

/-- Circular cross-correlation `∑ t, x (t + τ) * y t` of two real channels `x, y : Fin T → ℝ`. -/
def circCrossCorr {T : ℕ} (hT : 0 < T) (x y : Fin T → ℝ) (τ : Fin T) : ℝ :=
  ∑ t : Fin T, x (modAdd hT t τ) * y t

/-- Phase-randomised surrogate of a real signal `x : Fin T → ℝ` with frequency-bin multipliers
`φ : Fin T → ℂ`: `x'(t) = Re(idft (f ↦ φ f * dft x f) t)`. -/
noncomputable def phaseSurrogate {T : ℕ} (φ : Fin T → ℂ) (x : Fin T → ℝ) : Fin T → ℝ :=
  fun t => (idft (fun f => φ f * dft (fun s => (x s : ℂ)) f) t).re

/-- The DFT of any real signal is conjugate-symmetric. -/
theorem dft_real_isConjSymm {T : ℕ} (hT : 0 < T) (x : Fin T → ℝ) :
    IsConjSymm hT (dft (fun t => (x t : ℂ))) := by
  intro f
  unfold dft
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_mul, Complex.conj_ofReal]
  congr 1
  have h1 : starRingEnd ℂ ((dftRoot T) ^ (t.val * f.val)) =
      ((dftRoot T) ^ (modNeg hT f).val) ^ t.val := by
    rw [Nat.mul_comm, pow_mul, map_pow, dftRoot_pow_conj_eq_pow_modNeg hT f]
  rw [h1, ← pow_mul, Nat.mul_comm]

/-- Product of two conjugate-symmetric spectra is conjugate-symmetric. -/
theorem isConjSymm_mul {T : ℕ} (hT : 0 < T) {A B : Fin T → ℂ}
    (hA : IsConjSymm hT A) (hB : IsConjSymm hT B) :
    IsConjSymm hT (fun f => A f * B f) := by
  intro f
  dsimp only
  rw [hA f, hB f, map_mul]

/-- The inverse DFT of any conjugate-symmetric spectrum is purely real (`conj(idft X t) = idft X t`). -/
theorem idft_isConjSymm_real {T : ℕ} (hT : 0 < T) {X : Fin T → ℂ}
    (hX : IsConjSymm hT X) (t : Fin T) :
    starRingEnd ℂ (idft X t) = idft X t := by
  unfold idft
  rw [map_mul, map_div₀, map_one, Complex.conj_natCast, map_sum]
  congr 1
  refine Finset.sum_bij (fun f _ => modNeg hT f) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro f₁ _ f₂ _ heq
    have h1 := congrArg (modNeg hT) heq
    simpa [modNeg_modNeg] using h1
  · intro g _
    exact ⟨modNeg hT g, Finset.mem_univ _, modNeg_modNeg hT g⟩
  · intro f _
    rw [map_mul, ← hX f]
    congr 1
    rw [map_pow, starRingEnd_self_apply]
    have h1 : (starRingEnd ℂ (dftRoot T)) ^ (t.val * (modNeg hT f).val) =
        (dftRoot T) ^ (t.val * f.val) := by
      rw [Nat.mul_comm t.val (modNeg hT f).val, pow_mul, ← map_pow,
        ← dftRoot_pow_conj_eq_pow_modNeg hT f, starRingEnd_self_apply, ← pow_mul, Nat.mul_comm]
    exact h1.symm

/-- For conjugate-symmetric `φ`, the real-part projection in `phaseSurrogate` loses nothing and
its DFT equals `φ f * dft x f` exactly. -/
theorem dft_phaseSurrogate {T : ℕ} (hT : 0 < T) {φ : Fin T → ℂ}
    (hSym : IsConjSymm hT φ) (x : Fin T → ℝ) (f : Fin T) :
    dft (fun t => (phaseSurrogate φ x t : ℂ)) f =
      φ f * dft (fun t => (x t : ℂ)) f := by
  let Y : Fin T → ℂ := fun g => φ g * dft (fun s => (x s : ℂ)) g
  have hY : IsConjSymm hT Y := isConjSymm_mul hT hSym (dft_real_isConjSymm hT x)
  have hreal : ∀ t : Fin T, (phaseSurrogate φ x t : ℂ) = idft Y t := by
    intro t
    unfold phaseSurrogate
    have hconj := idft_isConjSymm_real hT hY t
    have him : (idft Y t).im = 0 := by
      have h := congrArg Complex.im hconj
      simp only [Complex.conj_im] at h
      linarith
    exact Complex.ext (by simp [Y]) (by simp [Y, him])
  have hfun : (fun t => (phaseSurrogate φ x t : ℂ)) = idft Y := funext hreal
  rw [hfun, dft_idft hT Y]

/-- **Theorem 4a (Power spectrum preservation):**
multiplying every DFT bin by a conjugate-symmetric unit phase preserves each channel's power
spectrum identically. -/
theorem powerSpectrum_phaseSurrogate {T : ℕ} (hT : 0 < T) {φ : Fin T → ℂ}
    (hUnit : IsUnitPhase φ) (hSym : IsConjSymm hT φ) (x : Fin T → ℝ) (f : Fin T) :
    powerSpectrum (phaseSurrogate φ x) f = powerSpectrum x f := by
  unfold powerSpectrum
  rw [dft_phaseSurrogate hT hSym x f, norm_mul, hUnit f, one_mul]

/-- **Discrete Wiener–Khinchin identity for real channels:**
circular autocorrelation is the inverse DFT of the power spectrum. -/
theorem wiener_khinchin {T : ℕ} (hT : 0 < T) (x : Fin T → ℝ) (τ : Fin T) :
    (circAutocorr hT x τ : ℂ) =
      (1 / (T : ℂ)) * ∑ f : Fin T,
        (powerSpectrum x f : ℂ) * (starRingEnd ℂ (dftRoot T)) ^ (τ.val * f.val) := by
  have h := cross_wiener_khinchin hT (fun t => (x t : ℂ)) (fun t => (x t : ℂ)) τ
  have hlhs : ∑ t : Fin T, (x (modAdd hT t τ) : ℂ) * starRingEnd ℂ (x t : ℂ) =
      (circAutocorr hT x τ : ℂ) := by
    unfold circAutocorr
    simp only [Complex.conj_ofReal]
    push_cast
    rfl
  rw [hlhs] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, powerSpectrum]

/-- **Theorem 4b (Exact autocorrelation preservation):**
a conjugate-symmetric unit-phase surrogate preserves every circular autocorrelation lag exactly. -/
theorem circAutocorr_phaseSurrogate {T : ℕ} (hT : 0 < T) {φ : Fin T → ℂ}
    (hUnit : IsUnitPhase φ) (hSym : IsConjSymm hT φ) (x : Fin T → ℝ) (τ : Fin T) :
    circAutocorr hT (phaseSurrogate φ x) τ = circAutocorr hT x τ := by
  apply Complex.ofReal_injective
  rw [wiener_khinchin hT, wiener_khinchin hT]
  congr 1
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [powerSpectrum_phaseSurrogate hT hUnit hSym x f]

/-- **Theorem 4c (Shared phases preserve cross-spectra and all lagged cross-correlations):**
applying the SAME conjugate-symmetric unit phases `φ` to channels `x` and `y` (Prichard–Theiler
multivariate phase randomisation) preserves `crossSpectrum` at every bin and `circCrossCorr` at
every lag (hence also zero-lag spatial covariance and PR). -/
theorem shared_phaseSurrogate_preserves_cross {T : ℕ} (hT : 0 < T) {φ : Fin T → ℂ}
    (hUnit : IsUnitPhase φ) (hSym : IsConjSymm hT φ) (x y : Fin T → ℝ) :
    (∀ f : Fin T,
      crossSpectrum (phaseSurrogate φ x) (phaseSurrogate φ y) f = crossSpectrum x y f) ∧
    (∀ τ : Fin T,
      circCrossCorr hT (phaseSurrogate φ x) (phaseSurrogate φ y) τ = circCrossCorr hT x y τ) := by
  have hcs : ∀ f : Fin T,
      crossSpectrum (phaseSurrogate φ x) (phaseSurrogate φ y) f = crossSpectrum x y f := by
    intro f
    unfold crossSpectrum
    rw [dft_phaseSurrogate hT hSym x f, dft_phaseSurrogate hT hSym y f, map_mul]
    have hnorm : φ f * starRingEnd ℂ (φ f) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hUnit f]
      simp
    calc
      φ f * dft (fun t => (x t : ℂ)) f *
          (starRingEnd ℂ (φ f) * starRingEnd ℂ (dft (fun t => (y t : ℂ)) f))
          = (φ f * starRingEnd ℂ (φ f)) *
              (dft (fun t => (x t : ℂ)) f * starRingEnd ℂ (dft (fun t => (y t : ℂ)) f)) := by
            ring
      _ = dft (fun t => (x t : ℂ)) f * starRingEnd ℂ (dft (fun t => (y t : ℂ)) f) := by
            rw [hnorm, one_mul]
  refine ⟨hcs, ?_⟩
  intro τ
  apply Complex.ofReal_injective
  have h1 := cross_wiener_khinchin hT
    (fun t => (phaseSurrogate φ x t : ℂ)) (fun t => (phaseSurrogate φ y t : ℂ)) τ
  have h2 := cross_wiener_khinchin hT (fun t => (x t : ℂ)) (fun t => (y t : ℂ)) τ
  have hl1 : (circCrossCorr hT (phaseSurrogate φ x) (phaseSurrogate φ y) τ : ℂ) =
      ∑ t : Fin T, (phaseSurrogate φ x (modAdd hT t τ) : ℂ) *
        starRingEnd ℂ (phaseSurrogate φ y t : ℂ) := by
    unfold circCrossCorr
    simp only [Complex.conj_ofReal]
    push_cast
    rfl
  have hl2 : (circCrossCorr hT x y τ : ℂ) =
      ∑ t : Fin T, (x (modAdd hT t τ) : ℂ) * starRingEnd ℂ (y t : ℂ) := by
    unfold circCrossCorr
    simp only [Complex.conj_ofReal]
    push_cast
    rfl
  calc
    (circCrossCorr hT (phaseSurrogate φ x) (phaseSurrogate φ y) τ : ℂ)
        = (1 / (T : ℂ)) * ∑ f : Fin T,
            crossSpectrum (phaseSurrogate φ x) (phaseSurrogate φ y) f *
              (starRingEnd ℂ (dftRoot T)) ^ (τ.val * f.val) := by
          rw [hl1, h1]; rfl
    _ = (1 / (T : ℂ)) * ∑ f : Fin T,
            crossSpectrum x y f * (starRingEnd ℂ (dftRoot T)) ^ (τ.val * f.val) :=
          congrArg ((1 / (T : ℂ)) * ·)
            (Finset.sum_congr rfl fun f _ => congrArg (· * _) (hcs f))
    _ = (circCrossCorr hT x y τ : ℂ) := (hl2.trans h2).symm

/-- Complex-valued expectation over a finite probability space `p : Landauer.ProbDist Ω`. -/
noncomputable def expectC {Ω : Type*} [Fintype Ω] (p : Landauer.ProbDist Ω) (f : Ω → ℂ) : ℂ :=
  ∑ ω : Ω, (p.prob ω : ℂ) * f ω

theorem expectC_prodDist_factor {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (p₁ : Landauer.ProbDist Ω₁) (p₂ : Landauer.ProbDist Ω₂)
    (f : Ω₁ → ℂ) (g : Ω₂ → ℂ) :
    expectC (prodDist p₁ p₂) (fun ω => f ω.1 * g ω.2) = expectC p₁ f * expectC p₂ g := by
  unfold expectC prodDist
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  push_cast
  ring

/-- Uniform finite probability distribution on `Fin M` (`0 < M`). -/
noncomputable def uniformFinDist {M : ℕ} (hM : 0 < M) : Landauer.ProbDist (Fin M) where
  prob _ := (M : ℝ)⁻¹
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg M)
  sum_eq_one := by
    have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    simp [hMne]

/-- The `M` uniformly spaced unit phases `exp(2πi m / M)` on the unit circle. -/
noncomputable def uniformUnitPhase (M : ℕ) (m : Fin M) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) / (M : ℂ))

theorem norm_uniformUnitPhase (M : ℕ) (m : Fin M) : ‖uniformUnitPhase M m‖ = 1 := by
  unfold uniformUnitPhase
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (m.val : ℂ) / (M : ℂ) =
      (((2 * Real.pi * (m.val : ℝ) / (M : ℝ) : ℝ) : ℂ)) * Complex.I := by
    push_cast
    ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

/-- For `M ≥ 2`, the uniform expectation of the `M`-th roots of unity is zero. -/
theorem expectC_uniformUnitPhase_eq_zero {M : ℕ} (hM : 2 ≤ M) :
    expectC (uniformFinDist (by omega : 0 < M)) (uniformUnitPhase M) = 0 := by
  have hMpos : 0 < M := by omega
  unfold expectC uniformFinDist
  simp only [← Finset.mul_sum]
  have hsum : ∑ m : Fin M, uniformUnitPhase M m = 0 := by
    have hconj : ∀ m : Fin M, uniformUnitPhase M m = starRingEnd ℂ ((dftRoot M) ^ m.val) := by
      intro m
      rw [map_pow, dftRoot_conj, ← Complex.exp_nat_mul]
      unfold uniformUnitPhase
      congr 1
      ring
    simp_rw [hconj, ← map_sum]
    have h1 := sum_dftRoot_pow_eq hMpos ⟨1, by omega⟩
    simp only [mul_one, one_ne_zero, ↓reduceIte] at h1
    rw [h1, map_zero]
  rw [hsum, mul_zero]

/-- **Theorem 4d (Independent uniform phases destroy cross-spectra — single-bin form):**
if channel 1 and channel 2 are multiplied by independent uniform `M`-point phases (`M ≥ 2`),
the expected cross-spectrum at frequency bin `f` is identically `0`. -/
theorem expect_crossSpectrum_indep_uniform_phases_eq_zero {M : ℕ} (hM : 2 ≤ M)
    (Xf Yf : ℂ) :
    let p := uniformFinDist (by omega : 0 < M)
    expectC (prodDist p p)
      (fun ω => (uniformUnitPhase M ω.1 * Xf) * starRingEnd ℂ (uniformUnitPhase M ω.2 * Yf)) = 0 := by
  intro p
  have hfactor :
      (fun ω : Fin M × Fin M =>
        (uniformUnitPhase M ω.1 * Xf) * starRingEnd ℂ (uniformUnitPhase M ω.2 * Yf)) =
        fun ω => (uniformUnitPhase M ω.1 * Xf) *
          (starRingEnd ℂ (uniformUnitPhase M ω.2) * starRingEnd ℂ Yf) := by
    funext ω
    rw [map_mul]
  rw [hfactor, expectC_prodDist_factor p p (fun m => uniformUnitPhase M m * Xf)
    (fun m => starRingEnd ℂ (uniformUnitPhase M m) * starRingEnd ℂ Yf)]
  have hleft : expectC p (fun m => uniformUnitPhase M m * Xf) = 0 := by
    unfold expectC
    calc
      ∑ m : Fin M, (p.prob m : ℂ) * (uniformUnitPhase M m * Xf)
          = (∑ m : Fin M, (p.prob m : ℂ) * uniformUnitPhase M m) * Xf := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ => by ring
      _ = expectC p (uniformUnitPhase M) * Xf := rfl
      _ = 0 * Xf := by rw [expectC_uniformUnitPhase_eq_zero hM]
      _ = 0 := zero_mul _
  rw [hleft, zero_mul]

/-- **Theorem 4d' (Independent conjugate-symmetric phase surrogates across channels):**
for any finite ensemble `(Ω_φ, p_φ)` of conjugate-symmetric unit phase vectors `Φ : Ω_φ → Fin T → ℂ`
whose marginal phase at bin `f` has zero expectation (`expectC p_φ (fun ω => Φ ω f) = 0` — for
example, independent uniform `M`-th roots of unity on paired conjugate bins and uniform `{±1}` on
self-conjugate bins `0` and `T/2`), applying independent draws `Φ(ω₁)` to channel `x` and `Φ(ω₂)`
to channel `y` yields zero expected cross-spectrum at bin `f` (and zero expected circular
cross-correlation at every lag when all bins are mean zero). -/
theorem expect_crossSpectrum_indep_conjSymm_eq_zero {T : ℕ} (hT : 0 < T)
    {Ωφ : Type*} [Fintype Ωφ] (pφ : Landauer.ProbDist Ωφ)
    (Φ : Ωφ → Fin T → ℂ) (hSym : ∀ ω, IsConjSymm hT (Φ ω))
    (x y : Fin T → ℝ) (f : Fin T)
    (hmean0 : expectC pφ (fun ω => Φ ω f) = 0) :
    expectC (prodDist pφ pφ)
      (fun ω => crossSpectrum (phaseSurrogate (Φ ω.1) x) (phaseSurrogate (Φ ω.2) y) f) = 0 := by
  have hrewrite :
      (fun ω : Ωφ × Ωφ => crossSpectrum (phaseSurrogate (Φ ω.1) x) (phaseSurrogate (Φ ω.2) y) f) =
        fun ω => (Φ ω.1 f * dft (fun t => (x t : ℂ)) f) *
          (starRingEnd ℂ (Φ ω.2 f) * starRingEnd ℂ (dft (fun t => (y t : ℂ)) f)) := by
    funext ω
    unfold crossSpectrum
    rw [dft_phaseSurrogate hT (hSym ω.1) x f, dft_phaseSurrogate hT (hSym ω.2) y f, map_mul]
  rw [hrewrite, expectC_prodDist_factor pφ pφ
    (fun ω => Φ ω f * dft (fun t => (x t : ℂ)) f)
    (fun ω => starRingEnd ℂ (Φ ω f) * starRingEnd ℂ (dft (fun t => (y t : ℂ)) f))]
  have hleft : expectC pφ (fun ω => Φ ω f * dft (fun t => (x t : ℂ)) f) = 0 := by
    unfold expectC
    calc
      ∑ ω : Ωφ, (pφ.prob ω : ℂ) * (Φ ω f * dft (fun t => (x t : ℂ)) f)
          = (∑ ω : Ωφ, (pφ.prob ω : ℂ) * Φ ω f) * dft (fun t => (x t : ℂ)) f := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun ω _ => by ring
      _ = expectC pφ (fun ω => Φ ω f) * dft (fun t => (x t : ℂ)) f := rfl
      _ = 0 := by rw [hmean0, zero_mul]
  rw [hleft, zero_mul]

/-- If every frequency bin has mean-zero independent phase under `pφ`, then the expected circular
cross-correlation between independently phase-randomised channels vanishes at every lag `τ`. -/
theorem expect_circCrossCorr_indep_conjSymm_eq_zero {T : ℕ} (hT : 0 < T)
    {Ωφ : Type*} [Fintype Ωφ] (pφ : Landauer.ProbDist Ωφ)
    (Φ : Ωφ → Fin T → ℂ) (hSym : ∀ ω, IsConjSymm hT (Φ ω))
    (x y : Fin T → ℝ) (hmean0 : ∀ f : Fin T, expectC pφ (fun ω => Φ ω f) = 0) (τ : Fin T) :
    expect (prodDist pφ pφ)
      (fun ω => circCrossCorr hT (phaseSurrogate (Φ ω.1) x) (phaseSurrogate (Φ ω.2) y) τ) = 0 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero]
  have hcast :
      (expect (prodDist pφ pφ)
          (fun ω => circCrossCorr hT (phaseSurrogate (Φ ω.1) x) (phaseSurrogate (Φ ω.2) y) τ) : ℂ) =
        expectC (prodDist pφ pφ)
          (fun ω => (circCrossCorr hT (phaseSurrogate (Φ ω.1) x) (phaseSurrogate (Φ ω.2) y) τ : ℂ)) := by
    unfold expect expectC
    push_cast
    rfl
  rw [hcast]
  have hwk : ∀ ω : Ωφ × Ωφ,
      (circCrossCorr hT (phaseSurrogate (Φ ω.1) x) (phaseSurrogate (Φ ω.2) y) τ : ℂ) =
        (1 / (T : ℂ)) * ∑ f : Fin T,
          crossSpectrum (phaseSurrogate (Φ ω.1) x) (phaseSurrogate (Φ ω.2) y) f *
            (starRingEnd ℂ (dftRoot T)) ^ (τ.val * f.val) := by
    intro ω
    have h := cross_wiener_khinchin hT
      (fun t => (phaseSurrogate (Φ ω.1) x t : ℂ)) (fun t => (phaseSurrogate (Φ ω.2) y t : ℂ)) τ
    have hl : (circCrossCorr hT (phaseSurrogate (Φ ω.1) x) (phaseSurrogate (Φ ω.2) y) τ : ℂ) =
        ∑ t : Fin T, (phaseSurrogate (Φ ω.1) x (modAdd hT t τ) : ℂ) *
          starRingEnd ℂ (phaseSurrogate (Φ ω.2) y t : ℂ) := by
      unfold circCrossCorr
      simp only [Complex.conj_ofReal]
      push_cast
      rfl
    rw [hl, h]
    rfl
  simp_rw [hwk]
  unfold expectC
  calc
    ∑ ω : Ωφ × Ωφ, ((prodDist pφ pφ).prob ω : ℂ) *
        ((1 / (T : ℂ)) * ∑ f : Fin T,
          crossSpectrum (phaseSurrogate (Φ ω.1) x) (phaseSurrogate (Φ ω.2) y) f *
            (starRingEnd ℂ (dftRoot T)) ^ (τ.val * f.val))
        = (1 / (T : ℂ)) * ∑ f : Fin T,
            (∑ ω : Ωφ × Ωφ, ((prodDist pφ pφ).prob ω : ℂ) *
              crossSpectrum (phaseSurrogate (Φ ω.1) x) (phaseSurrogate (Φ ω.2) y) f) *
              (starRingEnd ℂ (dftRoot T)) ^ (τ.val * f.val) := by
          rw [Finset.mul_sum]
          have h1 : ∀ ω : Ωφ × Ωφ,
              ((prodDist pφ pφ).prob ω : ℂ) *
                ((1 / (T : ℂ)) * ∑ f : Fin T,
                  crossSpectrum (phaseSurrogate (Φ ω.1) x) (phaseSurrogate (Φ ω.2) y) f *
                    (starRingEnd ℂ (dftRoot T)) ^ (τ.val * f.val)) =
                ∑ f : Fin T, (1 / (T : ℂ)) *
                  (((prodDist pφ pφ).prob ω : ℂ) *
                    crossSpectrum (phaseSurrogate (Φ ω.1) x) (phaseSurrogate (Φ ω.2) y) f *
                    (starRingEnd ℂ (dftRoot T)) ^ (τ.val * f.val)) := by
            intro ω
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun f _ => by ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [← Finset.mul_sum, Finset.sum_mul]
    _ = (1 / (T : ℂ)) * ∑ f : Fin T, 0 * (starRingEnd ℂ (dftRoot T)) ^ (τ.val * f.val) := by
          congr 1
          refine Finset.sum_congr rfl fun f _ => ?_
          have h0 := expect_crossSpectrum_indep_conjSymm_eq_zero hT pφ Φ hSym x y f (hmean0 f)
          unfold expectC at h0
          rw [h0]
    _ = 0 := by simp

end PhaseSurrogates

/-! ### Section 5: Bridge to `Unification.DimensionEstimateLimit` (Finite-Record Ceilings) -/

section DimensionCeilingBridge

/-- Row `t` of a recording `X : Matrix (Fin T) (Fin P) ℝ` viewed as a point in Euclidean space
`EuclideanSpace ℝ (Fin P)`. -/
noncomputable def rowPoint {T P : ℕ} (X : Matrix (Fin T) (Fin P) ℝ) (t : Fin T) :
    EuclideanSpace ℝ (Fin P) :=
  WithLp.toLp 2 (fun p : Fin P => X t p)

/-- The finite set of distinct observed population states from a `T × P` recording `X`. -/
noncomputable def rowFinset {T P : ℕ} (X : Matrix (Fin T) (Fin P) ℝ) :
    Finset (EuclideanSpace ℝ (Fin P)) :=
  open Classical in
  Finset.univ.image (rowPoint X)

theorem card_rowFinset_le {T P : ℕ} (X : Matrix (Fin T) (Fin P) ℝ) :
    (rowFinset X).card ≤ T := by
  classical
  unfold rowFinset
  calc
    (Finset.univ.image (rowPoint X)).card ≤ (Finset.univ : Finset (Fin T)).card :=
      Finset.card_image_le
    _ = T := by simp

/-- **Column-centering rank ceiling (`rank(centerCols X) ≤ T - 1`):**
subtracting the temporal mean of each channel places the constant vector `1 ∈ ℝ^T` in the kernel
of `(centerCols X)ᵀ`, capping the matrix rank at `min (T - 1) P`. -/
theorem rank_centerCols_le {T P : ℕ} (hT : 1 ≤ T) (X : Matrix (Fin T) (Fin P) ℝ) :
    (centerCols X).rank ≤ T - 1 ∧ (centerCols X).rank ≤ P := by
  have hP : (centerCols X).rank ≤ P := by
    simpa using Matrix.rank_le_width (centerCols X)
  have hTm1 : (centerCols X).rank ≤ T - 1 := by
    rw [← Matrix.rank_transpose (centerCols X)]
    unfold Matrix.rank
    have hrn := LinearMap.finrank_range_add_finrank_ker (centerCols X)ᵀ.mulVecLin
    have hdom : Module.finrank ℝ (Fin T → ℝ) = T := by simp
    let ones : Fin T → ℝ := fun _ => 1
    have hones_ne : ones ≠ 0 := by
      intro h0
      have := congrFun h0 ⟨0, by omega⟩
      simp [ones] at this
    have hones_ker : ones ∈ LinearMap.ker (centerCols X)ᵀ.mulVecLin := by
      rw [LinearMap.mem_ker]
      ext p
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        centerCols, ones, mul_one, Pi.zero_apply]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hTne]
      ring
    have hspan_le : Submodule.span ℝ ({ones} : Set (Fin T → ℝ)) ≤
        LinearMap.ker (centerCols X)ᵀ.mulVecLin :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hones_ker)
    have hker_ge1 : 1 ≤ Module.finrank ℝ (LinearMap.ker (centerCols X)ᵀ.mulVecLin) := by
      have h1 : Module.finrank ℝ (Submodule.span ℝ ({ones} : Set (Fin T → ℝ))) = 1 :=
        finrank_span_singleton hones_ne
      calc
        1 = Module.finrank ℝ (Submodule.span ℝ ({ones} : Set (Fin T → ℝ))) := h1.symm
        _ ≤ Module.finrank ℝ (LinearMap.ker (centerCols X)ᵀ.mulVecLin) :=
            Submodule.finrank_mono hspan_le
    omega
  exact ⟨hTm1, hP⟩

/-- **Linear finite-record PR ceiling:** the centered sample covariance of any `T × P` recording
(`T ≥ 1`) satisfies `rank(sampleCov X) ≤ min (T - 1) P` and `prMatrix (sampleCov X) ≤ min (T - 1) P`. -/
theorem prMatrix_sampleCov_le_min {T P : ℕ} (hT : 1 ≤ T) (X : Matrix (Fin T) (Fin P) ℝ) :
    (sampleCov X).rank ≤ min (T - 1) P ∧
    prMatrix (sampleCov X) ≤ ((min (T - 1) P : ℕ) : ℝ) := by
  have hrank_sc : (sampleCov X).rank = (centerCols X).rank := by
    unfold sampleCov
    set A : Matrix (Fin P) (Fin P) ℝ := (centerCols X)ᵀ * centerCols X
    set c : ℝ := 1 / (T : ℝ)
    have hsmul : (c • A).rank = A.rank := by
      have hTc : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1 : c • A = Matrix.diagonal (fun _ : Fin P => c) * A := by
        ext i j; simp [Matrix.diagonal_mul]
      have h2 : A = Matrix.diagonal (fun _ : Fin P => c⁻¹) * (c • A) := by
        ext i j
        simp [Matrix.diagonal_mul, c]
        field_simp [hTc]
      exact le_antisymm
        (by rw [h1]; exact Matrix.rank_mul_le_right _ _)
        (by
          calc
            A.rank = (Matrix.diagonal (fun _ : Fin P => c⁻¹) * (c • A)).rank := by rw [← h2]
            _ ≤ (c • A).rank := Matrix.rank_mul_le_right _ _)
    rw [hsmul]
    exact Matrix.rank_transpose_mul_self (centerCols X)
  have hrc := rank_centerCols_le hT X
  have hrank_le : (sampleCov X).rank ≤ min (T - 1) P := by
    rw [hrank_sc]
    exact le_min hrc.1 hrc.2
  have hpsd := sampleCov_posSemidef X
  have hH := hpsd.isHermitian
  have hpr_le_rank : prMatrix (sampleCov X) ≤ ((sampleCov X).rank : ℝ) := by
    rw [prMatrix_eq_prVec_eigenvalues hH]
    have hrank_eq : (sampleCov X).rank = supportCard hH.eigenvalues := by
      classical
      rw [hH.rank_eq_card_non_zero_eigs]
      unfold supportCard
      rw [Fintype.card_subtype]
    rw [hrank_eq]
    exact prVec_le_supportCard hH.eigenvalues
  exact ⟨hrank_le, hpr_le_rank.trans (Nat.cast_le.mpr hrank_le)⟩

/-- **Joint finite-record dimension ceilings (bridge to `Unification.DimensionEstimateLimit`):**
for any finite recording `X : Matrix (Fin T) (Fin P) ℝ` whose `T` rows contain at least `2`
distinct observed states (`s = rowFinset X`, `2 ≤ s.card`):
1. **Linear covariance ceiling:** `prMatrix (sampleCov X) ≤ min (T - 1) P`.
2. **Nonlinear Eckmann–Ruelle ceiling over radius ratio `ρ > 1`:**
   `logLogSlope (correlationSum s) r₁ r₂ ≤ log(T² / 2) / log ρ`.
3. **Nonlinear Eckmann–Ruelle decade ceiling (`r₂ ≥ 10 * r₁`):**
   `logLogSlope (correlationSum s) r₁ r₂ ≤ 2 * log T / log 10`.

Thus a finite `T`-volume recording imposes simultaneous linear and nonlinear upper bounds on what
any dimension estimator can register, regardless of the true dimensionality of the underlying
biological whole. -/
theorem finite_record_dimension_ceilings {T P : ℕ} (X : Matrix (Fin T) (Fin P) ℝ)
    (hcard : 2 ≤ (rowFinset X).card) :
    prMatrix (sampleCov X) ≤ ((min (T - 1) P : ℕ) : ℝ) ∧
    (∀ {r₁ r₂ ρ : ℝ}, 0 < r₁ → r₁ ≤ r₂ → 1 < ρ → ρ * r₁ ≤ r₂ →
      0 < DimensionEstimateLimit.correlationSum (rowFinset X) r₁ →
      DimensionEstimateLimit.logLogSlope (DimensionEstimateLimit.correlationSum (rowFinset X))
          r₁ r₂ ≤ Real.log ((T : ℝ) ^ 2 / 2) / Real.log ρ) ∧
    (∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ → 10 * r₁ ≤ r₂ →
      0 < DimensionEstimateLimit.correlationSum (rowFinset X) r₁ →
      DimensionEstimateLimit.logLogSlope (DimensionEstimateLimit.correlationSum (rowFinset X))
          r₁ r₂ ≤ 2 * Real.log (T : ℝ) / Real.log 10) := by
  have hleT : (rowFinset X).card ≤ T := card_rowFinset_le X
  have hT2 : 2 ≤ T := le_trans hcard hleT
  have hT1 : 1 ≤ T := by omega
  have hlin := (prMatrix_sampleCov_le_min hT1 X).2
  have hcard_pos : (0 : ℝ) < ((rowFinset X).card : ℝ) :=
    Nat.cast_pos.mpr (by omega)
  have hcard_le_T : ((rowFinset X).card : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hleT
  refine ⟨hlin, ?_, ?_⟩
  · intro r₁ r₂ ρ hr₁ hr₂ hρ hratio hpos
    have her := DimensionEstimateLimit.logLogSlope_le_of_radius_ratio (rowFinset X)
      hcard hr₁ hr₂ hρ hratio hpos
    have hlogρ : 0 < Real.log ρ := Real.log_pos hρ
    have hnum_le : Real.log (((rowFinset X).card : ℝ) ^ 2 / 2) ≤ Real.log ((T : ℝ) ^ 2 / 2) := by
      refine DimensionEstimateLimit.log_mono (by positivity) ?_
      have hsq : ((rowFinset X).card : ℝ) ^ 2 ≤ (T : ℝ) ^ 2 := by nlinarith
      linarith
    exact her.trans (div_le_div_of_nonneg_right hnum_le hlogρ.le)
  · intro r₁ r₂ hr₁ hr₂ hratio hpos
    have hdec := DimensionEstimateLimit.logLogSlope_le_decade (rowFinset X)
      hcard hr₁ hr₂ hratio hpos
    have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
    have hlog_le : Real.log ((rowFinset X).card : ℝ) ≤ Real.log (T : ℝ) :=
      DimensionEstimateLimit.log_mono hcard_pos hcard_le_T
    have hnum_le : 2 * Real.log ((rowFinset X).card : ℝ) ≤ 2 * Real.log (T : ℝ) := by linarith
    exact hdec.trans (div_le_div_of_nonneg_right hnum_le hlog10.le)

/-- **Monotonicity of finite-record ceilings under temporal subsampling (`T' ≤ T`):**
subsampling from `T` to `T'` time points (`2 ≤ T' ≤ T`) lowers both the linear covariance ceiling
and the Eckmann–Ruelle nonlinear decade ceiling, motivating exact `T`-matched subsampling across
contrasted conditions (`FMRI_ANALYSIS_PLAN.md` Section 2.5). -/
theorem subsampled_record_ceilings_le {T' T P : ℕ} (hT' : 2 ≤ T') (hle : T' ≤ T) :
    min (T' - 1) P ≤ min (T - 1) P ∧
    2 * Real.log (T' : ℝ) / Real.log 10 ≤ 2 * Real.log (T : ℝ) / Real.log 10 := by
  have h1 : min (T' - 1) P ≤ min (T - 1) P := by omega
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hT'_pos : (0 : ℝ) < (T' : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_le : Real.log (T' : ℝ) ≤ Real.log (T : ℝ) :=
    DimensionEstimateLimit.log_mono hT'_pos (Nat.cast_le.mpr hle)
  have h2 : 2 * Real.log (T' : ℝ) / Real.log 10 ≤ 2 * Real.log (T : ℝ) / Real.log 10 :=
    div_le_div_of_nonneg_right (by linarith) hlog10.le
  exact ⟨h1, h2⟩

/-- **Exact cast bridge for computable `correlationSumQ`:**
when `pts : Fin N → Fin D → ℚ` has pairwise distinct points and `0 ≤ rSq`, the computable rational
correlation sum `correlationSumQ pts rSq` casts identically to
`DimensionEstimateLimit.correlationSum` in `EuclideanSpace ℝ (Fin D)` at radius `√rSq`. -/
theorem correlationSumQ_cast_eq {N D : ℕ} (pts : Fin N → Fin D → ℚ)
    (hinj : Function.Injective pts) {rSq : ℚ} (hr : 0 ≤ rSq) :
    (correlationSumQ pts rSq : ℝ) =
      DimensionEstimateLimit.correlationSum
        (rowFinset (Matrix.of (fun i d => (pts i d : ℝ)))) (Real.sqrt (rSq : ℝ)) := by
  classical
  let X : Matrix (Fin N) (Fin D) ℝ := Matrix.of (fun i d => (pts i d : ℝ))
  have hrow_inj : Function.Injective (rowPoint X) := by
    intro i j hij
    apply hinj
    funext d
    have hd : X i d = X j d := congrArg (fun v : EuclideanSpace ℝ (Fin D) => v d) hij
    simpa [X] using hd
  have hcard : (rowFinset X).card = N := by
    unfold rowFinset
    rw [Finset.card_image_of_injective _ hrow_inj]
    simp
  have hdist : ∀ i j : Fin N,
      dist (rowPoint X i) (rowPoint X j) ≤ Real.sqrt (rSq : ℝ) ↔
        ∑ d : Fin D, (pts i d - pts j d) ^ 2 ≤ rSq := by
    intro i j
    have hsq : dist (rowPoint X i) (rowPoint X j) ^ 2 =
        ∑ d : Fin D, ((pts i d : ℝ) - (pts j d : ℝ)) ^ 2 := by
      rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun d _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp [rowPoint, X, Real.dist_eq, sq_abs]
    have hcast_sum : ((∑ d : Fin D, (pts i d - pts j d) ^ 2 : ℚ) : ℝ) =
        ∑ d : Fin D, ((pts i d : ℝ) - (pts j d : ℝ)) ^ 2 := by
      push_cast
      rfl
    have hnn : 0 ≤ (rSq : ℝ) := Rat.cast_nonneg.mpr hr
    constructor
    · intro hle
      have hsq_le : dist (rowPoint X i) (rowPoint X j) ^ 2 ≤ (rSq : ℝ) := by
        calc
          dist (rowPoint X i) (rowPoint X j) ^ 2 ≤ (Real.sqrt (rSq : ℝ)) ^ 2 :=
            pow_le_pow_left₀ dist_nonneg hle 2
          _ = (rSq : ℝ) := Real.sq_sqrt hnn
      rw [hsq, ← hcast_sum] at hsq_le
      exact Rat.cast_le.mp hsq_le
    · intro hle
      have hleR : ∑ d : Fin D, ((pts i d : ℝ) - (pts j d : ℝ)) ^ 2 ≤ (rSq : ℝ) := by
        rw [← hcast_sum]
        exact Rat.cast_le.mpr hle
      rw [← hsq] at hleR
      calc
        dist (rowPoint X i) (rowPoint X j) = Real.sqrt (dist (rowPoint X i) (rowPoint X j) ^ 2) :=
          (Real.sqrt_sq dist_nonneg).symm
        _ ≤ Real.sqrt (rSq : ℝ) := Real.sqrt_le_sqrt hleR
  let closeQ :=
    (Finset.univ ×ˢ (Finset.univ : Finset (Fin N))).filter
      (fun p : Fin N × Fin N =>
        pts p.1 ≠ pts p.2 ∧ ∑ d : Fin D, (pts p.1 d - pts p.2 d) ^ 2 ≤ rSq)
  have hclose_card :
      closeQ.card = (DimensionEstimateLimit.closePairs (rowFinset X) (Real.sqrt (rSq : ℝ))).card := by
    refine Finset.card_bij (fun p _ => (rowPoint X p.1, rowPoint X p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [closeQ, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
      simp only [DimensionEstimateLimit.closePairs, Finset.mem_filter, Finset.mem_product,
        rowFinset, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨⟨⟨p.1, rfl⟩, ⟨p.2, rfl⟩⟩, ?_, (hdist p.1 p.2).mpr hp.2⟩
      intro heq
      exact hp.1 (congrArg pts (hrow_inj heq))
    · intro p₁ _ p₂ _ heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      exact Prod.ext (hrow_inj h1) (hrow_inj h2)
    · intro q hq
      simp only [DimensionEstimateLimit.closePairs, Finset.mem_filter, Finset.mem_product,
        rowFinset, Finset.mem_image, Finset.mem_univ, true_and] at hq
      rcases hq.1.1 with ⟨i, hi⟩
      rcases hq.1.2 with ⟨j, hj⟩
      refine ⟨(i, j), ?_, Prod.ext hi hj⟩
      simp only [closeQ, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      refine ⟨fun hij => hq.2.1 (by rw [← hi, ← hj, hinj hij]), ?_⟩
      exact (hdist i j).mp (by rw [hi, hj]; exact hq.2.2)
  unfold correlationSumQ DimensionEstimateLimit.correlationSum
  dsimp only
  rw [hcard]
  have hdec_eq :
      ((Finset.univ ×ˢ (Finset.univ : Finset (Fin N))).filter
        (fun p : Fin N × Fin N =>
          pts p.1 ≠ pts p.2 ∧ ∑ d : Fin D, (pts p.1 d - pts p.2 d) ^ 2 ≤ rSq)).card =
        closeQ.card := by
    congr 1
  rw [hdec_eq, hclose_card]
  push_cast
  rfl

end DimensionCeilingBridge

end Unification.NeuroMeasure

#print axioms Unification.NeuroMeasure.one_le_prVec
#print axioms Unification.NeuroMeasure.prVec_le_supportCard
#print axioms Unification.NeuroMeasure.prMatrix_bounds
#print axioms Unification.NeuroMeasure.prVec_eq_r_of_equal_nonzero
#print axioms Unification.NeuroMeasure.prVec_smul
#print axioms Unification.NeuroMeasure.prMatrix_smul
#print axioms Unification.NeuroMeasure.prVec_snoc_mean_active_gt
#print axioms Unification.NeuroMeasure.prVec_snoc_equal_of_uniform
#print axioms Unification.NeuroMeasure.continuousAt_prVec
#print axioms Unification.NeuroMeasure.continuousAt_prMatrix
#print axioms Unification.NeuroMeasure.residualPrVec_invariant_under_leading_mode
#print axioms Unification.NeuroMeasure.rank_ltiFilter_le
#print axioms Unification.NeuroMeasure.ltiFilter_covariance_laws
#print axioms Unification.NeuroMeasure.dft_circConv
#print axioms Unification.NeuroMeasure.spatialGram_circConv_dft
#print axioms Unification.NeuroMeasure.ltiFilter_pr_can_decrease_and_increase
#print axioms Unification.NeuroMeasure.subsample_rank_and_covariance
#print axioms Unification.NeuroMeasure.subsample_pr_can_decrease_and_increase
#print axioms Unification.NeuroMeasure.SplitHalfModel.expect_crossCov_eq_sharedCov
#print axioms Unification.NeuroMeasure.SplitHalfModel.expect_empiricalCrossCov_eq_sharedCov
#print axioms Unification.NeuroMeasure.SplitHalfModel.expect_cvVar_eq_sharedQuadForm
#print axioms Unification.NeuroMeasure.SplitHalfModel.expect_cvSpectrum_eq_sharedEigenvalue
#print axioms Unification.NeuroMeasure.SplitHalfModel.expect_cvVar_eq_zero_of_no_shared
#print axioms Unification.NeuroMeasure.SplitHalfModel.expect_withinVar_eq_shared_add_nonShared
#print axioms Unification.NeuroMeasure.powerSpectrum_phaseSurrogate
#print axioms Unification.NeuroMeasure.circAutocorr_phaseSurrogate
#print axioms Unification.NeuroMeasure.shared_phaseSurrogate_preserves_cross
#print axioms Unification.NeuroMeasure.expect_crossSpectrum_indep_uniform_phases_eq_zero
#print axioms Unification.NeuroMeasure.expect_crossSpectrum_indep_conjSymm_eq_zero
#print axioms Unification.NeuroMeasure.expect_circCrossCorr_indep_conjSymm_eq_zero
#print axioms Unification.NeuroMeasure.prMatrix_sampleCov_le_min
#print axioms Unification.NeuroMeasure.finite_record_dimension_ceilings
#print axioms Unification.NeuroMeasure.subsampled_record_ceilings_le
#print axioms Unification.NeuroMeasure.correlationSumQ_cast_eq
