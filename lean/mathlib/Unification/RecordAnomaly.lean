import Unification.Synchrony
import Unification.ZeitlinIntegrators
import Unification.PhaseCascade
import Unification.BracketClassification
import Whole.ZeitlinHardness
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Vanishing Dissipation in 2D Viscous Zeitlin Flow vs. 3D Vortex Stretching

This module formalises the textbook contrast between two-dimensional and three-dimensional
incompressible fluid dynamics at the level of finite-dimensional models already present in
this library:

1. **Part 1 — 2D matrix model (`Unification.RecordAnomaly`):**
   For the viscous Zeitlin matrix equation `dW/dt = [inv W, W] - ν Δ W` on `N × N` complex
   matrices (with `Δ` self-adjoint and positive semidefinite for the Hilbert–Schmidt /
   Frobenius inner product `⟨A, B⟩ = Re tr(Aᴴ B)`, `inv` a self-adjoint inverse modulo
   scalars of `Δ` preserving `u(N)`, and `ν ≥ 0`):
   - The Euler commutator term `[inv W, W]` preserves every Casimir `tr(W^k)`, the kinetic
     energy `E = ½ ⟨W, inv W⟩`, and the enstrophy `Ω = ⟨W, W⟩`.
   - Along viscous trajectories, only the viscous term changes the Casimirs:
     `d/dt tr(W^(k+1)) = -(k + 1) ν tr(W^k Δ W)`, and in particular
     `d/dt tr(W^2) = -2 ν tr(W Δ W)` (which for anti-Hermitian `W ∈ u(N)` equals
     `+2 ν ⟨W, Δ W⟩`, while the positive-definite quadratic Casimir `tr((iW)^2) = -tr(W^2) = Ω`
     satisfies `d/dt (-Re tr(W^2)) = -2 ν ⟨W, Δ W⟩`; for Hermitian `W`,
     `d/dt Re tr(W^2) = -2 ν ⟨W, Δ W⟩`).
   - Enstrophy is non-increasing: `dΩ/dt = -2 ν ⟨W, Δ W⟩ ≤ 0`, so `Ω(t) ≤ Ω(0)` for `t ≥ 0`.
   - Energy balance: `dE/dt = -ν ⟨inv W, Δ W⟩`. On the trace-zero subspace `tr(W) = 0`
     (which is invariant once `Δ 1 = 0`), `⟨inv W, Δ W⟩ = Ω(W)` exactly, so
     `dE/dt = -ν Ω(W)`. When `inv 1 = 0` and `N ≥ 1`, the scalar part is handled explicitly:
     `⟨inv W, Δ W⟩ = Ω(traceFree W) = Ω(W) - |tr W|² / N ≤ Ω(W)`.
   - Headline (`zeitlin_no_dissipative_anomaly`): the energy dissipation rate satisfies
     `0 ≤ ε(t) ≤ ν · Ω(0)` for all `t ≥ 0`, uniformly in the matrix size `N`. Consequently,
     for any family of viscous Zeitlin systems with uniformly bounded initial enstrophy,
     `ε(t) → 0` as `ν → 0` uniformly in `N` and `t ≥ 0`.
   - Concrete instantiation: for every `N ≥ 1` and every complex primitive `N`-th root of
     unity `ζ`, the double-commutator torus Laplacian `ZeitlinIntegrators.doubleCommTorusLaplacian`
     and its canonical trace-free pseudoinverse `torusPseudoInv` satisfy all hypotheses of Part 1
     (`doubleCommTorus_no_dissipative_anomaly`).

2. **Part 2 — 3D Fourier–Galerkin truncation: the bound fails at vortex stretching:**
   Using `Unification.Triads` and `Unification.PhaseCascade`, we define Fourier vorticity
   `ω̂(k) = i k × û(k)`, Galerkin enstrophy `Ω_T(u) = ½ ∑_k |ω̂(k)|²`, inviscid enstrophy
   production `enstrophyProduction`, and the vortex-stretching term `vortexStretching`.
   - On every finite truncation `T` and every solenoidal real field `u`,
     `enstrophyProduction T u = vortexStretching T u` identically, and along viscous
     Galerkin Navier–Stokes `dΩ_T/dt = vortexStretching T u - ν ∑_k |k|⁴ |û(k)|²`.
   - **2D (`stretching_zero_2d`):** on any 2D planar truncation / planar solenoidal real
     field (`k₂ = 0`, `u₂ = 0`), vorticity is orthogonal to every wavevector, so
     `vortexStretching T u = 0` and `enstrophyProduction T u = 0` identically; hence
     2D viscous Galerkin enstrophy is non-increasing.
   - **3D (`stretching_positive_3d`):** on `Triads.witnessTrunc` (and every extension `T`
     with `Triads.witnessK ⊆ T.K`), an explicit divergence-free real field with rational
     real/imaginary Fourier coefficients in `{0, ±1}` has `vortexStretching T u = 2 > 0`,
     so enstrophy is strictly increasing at `t = 0` along any inviscid 3D Galerkin Euler
     solution starting there (`stretching_positive_3d_not_antitone`).

## What is proved and what is not
- The 2D enstrophy monotonicity and vanishing-viscosity bound in Part 1 are textbook fluid
  mechanics, here machine-checked for the finite-dimensional viscous Zeitlin matrix model at
  every `N`.
- Part 2 proves only that the 2D enstrophy-monotonicity barrier fails once the third velocity
  component is present (`d ≥ 3`), via an exact finite-mode witness with strictly positive
  vortex stretching.
- **Not proved:** the 3D dissipative anomaly itself (`lim inf_{ν → 0⁺} ε_ν > 0` for Navier–Stokes
  solutions) is NOT proved here; it remains the empirical zeroth law of turbulence. Nor is
  `d = 3` uniquely selected over `d ≥ 4`: Part 2 shows `d ≥ 3` is where the 2D bound breaks.
-/

namespace Unification.RecordAnomaly

open Matrix Filter Set Finset
open scoped Topology Matrix BigOperators Matrix.Norms.L2Operator

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

/-! ## Part 1: 2D Viscous Zeitlin Matrix Model — No Dissipative Anomaly -/

section MatrixModel

variable {N : ℕ}
local notation "M" => Whole.Square N ℂ

/-- Real Frobenius / Hilbert–Schmidt inner product `⟨A, B⟩ = Re tr(Aᴴ B)` on `N × N`
complex matrices. -/
def hsInner (A B : M) : ℝ := (Aᴴ * B).trace.re

lemma hsInner_self (A : M) : hsInner A A = Unification.Correspondence.enstrophy A := rfl

lemma hsInner_nonneg (A : M) : 0 ≤ hsInner A A :=
  Unification.Synchrony.enstrophy_nonneg A

lemma hsInner_comm (A B : M) : hsInner A B = hsInner B A := by
  unfold hsInner
  have h : (Aᴴ * B).trace = star ((Bᴴ * A).trace) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [h, Complex.star_def, Complex.conj_re]

lemma hsInner_add_left (A₁ A₂ B : M) : hsInner (A₁ + A₂) B = hsInner A₁ B + hsInner A₂ B := by
  simp [hsInner, Matrix.conjTranspose_add, add_mul, Matrix.trace_add]

lemma hsInner_add_right (A B₁ B₂ : M) : hsInner A (B₁ + B₂) = hsInner A B₁ + hsInner A B₂ := by
  simp [hsInner, mul_add, Matrix.trace_add]

lemma hsInner_sub_right (A B₁ B₂ : M) : hsInner A (B₁ - B₂) = hsInner A B₁ - hsInner A B₂ := by
  simp [hsInner, mul_sub, Matrix.trace_sub]

lemma hsInner_smul_left (r : ℝ) (A B : M) : hsInner (r • A) B = r * hsInner A B := by
  simp [hsInner, Matrix.conjTranspose_smul, Matrix.trace_smul, Complex.real_smul]

lemma hsInner_smul_right (r : ℝ) (A B : M) : hsInner A (r • B) = r * hsInner A B := by
  simp [hsInner, Matrix.trace_smul, Complex.real_smul]

lemma hsInner_zero_left (B : M) : hsInner 0 B = 0 := by simp [hsInner]
lemma hsInner_zero_right (A : M) : hsInner A 0 = 0 := by simp [hsInner]

lemma hsInner_scalar_right (A : M) (c : ℂ) :
    hsInner A (c • (1 : M)) = (c * star A.trace).re := by
  unfold hsInner
  rw [Matrix.mul_smul, mul_one, Matrix.trace_smul, smul_eq_mul, Matrix.trace_conjTranspose]

lemma hsInner_scalar_right_of_trace_zero {A : M} (hA : A.trace = 0) (c : ℂ) :
    hsInner A (c • (1 : M)) = 0 := by
  rw [hsInner_scalar_right, hA, star_zero, mul_zero, Complex.zero_re]

lemma hsInner_scalar_left_of_trace_zero {B : M} (hB : B.trace = 0) (c : ℂ) :
    hsInner (c • (1 : M)) B = 0 := by
  rw [hsInner_comm]
  exact hsInner_scalar_right_of_trace_zero hB c

/-- Trace-free projection `A - (tr(A) / N) • 1` on `N × N` complex matrices (`N ≥ 1`). -/
def traceFree (A : M) : M := A - (A.trace / (N : ℂ)) • (1 : M)

lemma traceFree_trace [NeZero N] (A : M) : (traceFree A).trace = 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp [traceFree, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    div_mul_cancel₀ _ hN]

lemma traceFree_one [NeZero N] : traceFree (1 : M) = 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp [traceFree, Matrix.trace_one, Fintype.card_fin]

lemma traceFree_conjTranspose (A : M) : (traceFree A)ᴴ = traceFree (Aᴴ) := by
  simp only [traceFree, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Matrix.trace_conjTranspose]
  congr 2
  simp

/-- Pythagorean decomposition of enstrophy into trace-free and scalar parts:
`Ω(A) = Ω(traceFree A) + |tr A|² / N`. -/
theorem enstrophy_eq_traceFree_add_scalar [NeZero N] (A : M) :
    Unification.Correspondence.enstrophy A =
      Unification.Correspondence.enstrophy (traceFree A) +
        Complex.normSq A.trace / (N : ℝ) := by
  have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  set c : ℂ := A.trace / (N : ℂ)
  have hA : A = traceFree A + c • (1 : M) := by simp [traceFree, c]
  have horth : hsInner (traceFree A) (c • (1 : M)) = 0 :=
    hsInner_scalar_right_of_trace_zero (traceFree_trace A) c
  have hscalar : hsInner (c • (1 : M)) (c • (1 : M)) = Complex.normSq A.trace / (N : ℝ) := by
    unfold hsInner
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    simp only [smul_eq_mul, Complex.star_def]
    have hmul : (starRingEnd ℂ) c * c = (Complex.normSq c : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    rw [← mul_assoc, hmul]
    have hnorm : Complex.normSq c = Complex.normSq A.trace / ((N : ℝ) ^ 2) := by
      simp only [c, map_div₀, Complex.normSq_natCast, sq]
    rw [hnorm, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    field_simp [hNpos]
  conv_lhs => rw [← hsInner_self, hA]
  rw [hsInner_add_left, hsInner_add_right, hsInner_add_right,
    horth, hsInner_comm (c • (1 : M)), horth, hscalar, hsInner_self]
  ring

/-- A self-adjoint `ℂ`-linear operator annihilating `1` has trace-free image. -/
theorem trace_eq_zero_of_selfAdj_one {L : M →ₗ[ℂ] M}
    (hsa : ∀ A B, hsInner (L A) B = hsInner A (L B)) (h1 : L 1 = 0) (A : M) :
    (L A).trace = 0 := by
  have hre : (L A).trace.re = 0 := by
    have h := hsa 1 A
    rw [h1, hsInner_zero_left] at h
    simpa [hsInner] using h.symm
  have him : (L A).trace.im = 0 := by
    have h := hsa 1 (Complex.I • A)
    rw [h1, hsInner_zero_left] at h
    have h' : (Complex.I * (L A).trace).re = 0 := by
      simpa [hsInner, map_smul, Matrix.trace_smul] using h.symm
    simpa [Complex.mul_re] using h'
  exact Complex.ext hre him

/-! ### Recursive power derivative and Casimir differentiation -/

/-- Formal derivative of `A ^ k` along direction `A'`. -/
def powDeriv (A A' : M) : ℕ → M
  | 0 => 0
  | k + 1 => powDeriv A A' k * A + A ^ k * A'

lemma hasDerivAt_pow_matrix {W : ℝ → M} {W' : M} {t : ℝ} (h : HasDerivAt W W' t) (k : ℕ) :
    HasDerivAt (fun s => W s ^ k) (powDeriv (W t) W' k) t := by
  induction k with
  | zero => simpa [powDeriv] using hasDerivAt_const t (1 : M)
  | succ k ih =>
    simp only [pow_succ, powDeriv]
    exact ih.mul h

lemma trace_powDeriv_mul_pow (A A' : M) :
    ∀ (k m : ℕ), (powDeriv A A' (k + 1) * A ^ m).trace =
      ((k + 1 : ℕ) : ℂ) * (A ^ (k + m) * A').trace
  | 0, m => by
    simp only [powDeriv, zero_mul, pow_zero, one_mul, zero_add, Nat.cast_one]
    exact Matrix.trace_mul_comm A' (A ^ m)
  | k + 1, m => by
    have hstep : powDeriv A A' (k + 2) * A ^ m =
        powDeriv A A' (k + 1) * A ^ (m + 1) + A ^ (k + 1) * A' * A ^ m := by
      simp only [powDeriv, add_mul, mul_assoc, ← pow_succ']
    rw [hstep, Matrix.trace_add, trace_powDeriv_mul_pow A A' k (m + 1)]
    have hcyc : (A ^ (k + 1) * A' * A ^ m).trace = (A ^ (k + 1 + m) * A').trace := by
      rw [Matrix.trace_mul_comm (A ^ (k + 1) * A') (A ^ m), ← Matrix.mul_assoc, ← pow_add,
        Nat.add_comm m (k + 1)]
    rw [hcyc, show k + (m + 1) = k + 1 + m by omega]
    push_cast
    ring

/-- Derivative of any trace Casimir `tr(W(t)^(k+1))` along a differentiable matrix trajectory. -/
theorem hasDerivAt_trace_pow_succ {W : ℝ → M} {W' : M} {t : ℝ}
    (h : HasDerivAt W W' t) (k : ℕ) :
    HasDerivAt (fun s => (W s ^ (k + 1)).trace)
      (((k + 1 : ℕ) : ℂ) * (W t ^ k * W').trace) t := by
  have hd := Unification.Correspondence.hasDerivAt_trace (hasDerivAt_pow_matrix h (k + 1))
  convert hd using 1
  have ht := trace_powDeriv_mul_pow (W t) W' k 0
  simpa using ht.symm

/-- Trace of a power `W^k` against any commutator `[B, W]` vanishes identically. -/
theorem trace_pow_mul_commutator (B W : M) (k : ℕ) :
    (W ^ k * (B * W - W * B)).trace = 0 := by
  rw [mul_sub, Matrix.trace_sub, ← mul_assoc, Matrix.trace_mul_comm (W ^ k * B) W,
    ← mul_assoc, ← pow_succ', ← mul_assoc, ← pow_succ, sub_self]

/-- **Part 1(a), Casimirs (algebraic):** the Euler–Zeitlin commutator contributes zero to
the time derivative of every trace power `tr(W^(k+1))`. -/
theorem euler_casimir_deriv_zero (Δ inv : M →ₗ[ℂ] M) (W : M) (k : ℕ) :
    (W ^ k * Whole.zeitlinField ℂ Δ inv W).trace = 0 :=
  trace_pow_mul_commutator (inv W) W k

/-- **Part 1(a), enstrophy (algebraic):** for anti-Hermitian `W`, the Euler–Zeitlin commutator
is Hilbert–Schmidt orthogonal to `W`. -/
theorem euler_enstrophy_deriv_zero (Δ inv : M →ₗ[ℂ] M) {W : M} (hW : Wᴴ = -W) :
    hsInner W (Whole.zeitlinField ℂ Δ inv W) = 0 := by
  unfold hsInner Whole.zeitlinField
  rw [Unification.Correspondence.ViscousZeitlinFluid.trace_bracket_zero hW, Complex.zero_re]

/-- **Part 1(a), energy (algebraic):** when `inv W` is anti-Hermitian, the Euler–Zeitlin
commutator is Hilbert–Schmidt orthogonal to `inv W`. -/
theorem euler_energy_deriv_zero (Δ inv : M →ₗ[ℂ] M) {W : M} (hB : (inv W)ᴴ = -inv W) :
    hsInner (inv W) (Whole.zeitlinField ℂ Δ inv W) = 0 := by
  unfold hsInner Whole.zeitlinField
  have h : ((inv W)ᴴ * (inv W * W - W * inv W)).trace = 0 := by
    rw [hB, mul_sub, neg_mul, neg_mul, Matrix.trace_sub, Matrix.trace_neg, Matrix.trace_neg,
      ← mul_assoc, ← mul_assoc, Matrix.trace_mul_comm (inv W * W) (inv W), ← mul_assoc]
    simp
  rw [h, Complex.zero_re]

/-- Kinetic energy `E(W) = ½ ⟨W, inv W⟩` of a vorticity matrix `W`. -/
def zeitlinEnergy (inv : M →ₗ[ℂ] M) (W : M) : ℝ :=
  (1 / 2 : ℝ) * hsInner W (inv W)

/-- Derivative of `E(W(t)) = ½ ⟨W(t), inv (W(t))⟩` for a self-adjoint `ℂ`-linear `inv`. -/
theorem zeitlinEnergy_hasDerivAt {inv : M →ₗ[ℂ] M}
    (hinv_sa : ∀ A B, hsInner (inv A) B = hsInner A (inv B))
    {W : ℝ → M} {W' : M} {t : ℝ} (hW : HasDerivAt W W' t) :
    HasDerivAt (fun s => zeitlinEnergy inv (W s)) (hsInner (inv (W t)) W') t := by
  let invCLM : M →L[ℝ] M := (inv.restrictScalars ℝ).toContinuousLinearMap
  have hinvW : HasDerivAt (fun s => inv (W s)) (inv W') t :=
    invCLM.hasFDerivAt.comp_hasDerivAt t hW
  have hprod := (Unification.Correspondence.hasDerivAt_conjTranspose hW).mul hinvW
  have hinner : HasDerivAt (fun s => hsInner (W s) (inv (W s)))
      (hsInner W' (inv (W t)) + hsInner (W t) (inv W')) t := by
    have htr : HasDerivAt (fun s => hsInner (W s) (inv (W s)))
        ((W'ᴴ * inv (W t) + (W t)ᴴ * inv W').trace.re) t :=
      (Complex.reCLM.comp (Unification.Correspondence.traceCLM (ι := Fin N))).hasFDerivAt.comp_hasDerivAt t hprod
    convert htr using 1
    simp only [hsInner, Matrix.trace_add, Complex.add_re]
  have hE : HasDerivAt (fun s => zeitlinEnergy inv (W s))
      ((1 / 2 : ℝ) * (hsInner W' (inv (W t)) + hsInner (W t) (inv W'))) t :=
    hinner.const_mul (1 / 2 : ℝ)
  convert hE using 1
  rw [hsInner_comm W' (inv (W t)), ← hinv_sa (W t) W']
  ring

/-- A viscous Zeitlin matrix trajectory `dW/dt = [inv W, W] - ν Δ W` on `N × N` complex matrices,
with all operator hypotheses stated explicitly.

Hypotheses:
- `Δ`, `inv` are `ℂ`-linear maps on `N × N` complex matrices.
- `Δ_selfAdj`: `Δ` is self-adjoint for `⟨A, B⟩ = Re tr(Aᴴ B)`.
- `Δ_posSemidef`: `Δ ≥ 0` in the same inner product (`0 ≤ ⟨A, Δ A⟩`).
- `Δ_one`: `Δ 1 = 0` (constants are harmonic; with `Δ_selfAdj` this yields `tr(Δ A) = 0`).
- `inv_selfAdj`: `inv` is self-adjoint for `⟨·, ·⟩`.
- `inv_mod_scalars`: `Whole.InverseModScalars ℂ Δ inv` (`∀ S, ∃ c, inv (Δ S) = S + c • 1`).
- `inv_skew`: `inv` preserves anti-Hermitian matrices `u(N)`.
- `ν ≥ 0` (setting `ν = 0` recovers the inviscid Euler–Zeitlin model).
- `skew`: `W(t) ∈ u(N)` for all `t`.
- `eqn`: `dW/dt = zeitlinField ℂ Δ inv (W t) - ν • Δ (W t)`. -/
structure ViscousZeitlin (N : ℕ) where
  /-- Matrix Laplacian `Δ ≥ 0`. -/
  Δ : Whole.Square N ℂ →ₗ[ℂ] Whole.Square N ℂ
  /-- Inverse Laplacian modulo scalars. -/
  inv : Whole.Square N ℂ →ₗ[ℂ] Whole.Square N ℂ
  /-- Self-adjointness of `Δ` for the Frobenius inner product. -/
  Δ_selfAdj : ∀ A B, hsInner (Δ A) B = hsInner A (Δ B)
  /-- Positive semidefiniteness of `Δ` (`Δ ≥ 0`). -/
  Δ_posSemidef : ∀ A, 0 ≤ hsInner A (Δ A)
  /-- Constants lie in the kernel of `Δ`. -/
  Δ_one : Δ 1 = 0
  /-- Self-adjointness of `inv` for the Frobenius inner product. -/
  inv_selfAdj : ∀ A B, hsInner (inv A) B = hsInner A (inv B)
  /-- `inv` is a left inverse of `Δ` modulo scalar matrices (`Whole.InverseModScalars`). -/
  inv_mod_scalars : Whole.InverseModScalars ℂ Δ inv
  /-- `inv` preserves anti-Hermitian matrices `u(N)`. -/
  inv_skew : ∀ A, Aᴴ = -A → (inv A)ᴴ = -inv A
  /-- Kinematic viscosity `ν ≥ 0`. -/
  ν : ℝ
  /-- Non-negativity of viscosity. -/
  hν : 0 ≤ ν
  /-- Vorticity matrix trajectory `W(t)`. -/
  W : ℝ → Whole.Square N ℂ
  /-- Anti-Hermitian phase space `u(N)`. -/
  skew : ∀ t, (W t)ᴴ = -W t
  /-- Viscous Zeitlin equation `dW/dt = [inv W, W] - ν Δ W`. -/
  eqn : ∀ t, HasDerivAt W (Whole.zeitlinField ℂ Δ inv (W t) - ν • Δ (W t)) t

namespace ViscousZeitlin

variable (S : ViscousZeitlin N)

/-- Kinetic energy `E(t) = ½ ⟨W(t), inv(W(t))⟩`. -/
def energy (t : ℝ) : ℝ := zeitlinEnergy S.inv (S.W t)

/-- Enstrophy `Ω(t) = ⟨W(t), W(t)⟩ = Re tr(W(t)ᴴ W(t))`. -/
def omega (t : ℝ) : ℝ := Unification.Correspondence.enstrophy (S.W t)

/-- Energy dissipation rate `ε(t) = ν ⟨inv(W(t)), Δ(W(t))⟩` (so `dE/dt = -ε(t)`). -/
def dissipationRate (t : ℝ) : ℝ := S.ν * hsInner (S.inv (S.W t)) (S.Δ (S.W t))

/-- Every matrix in the image of `Δ` has trace zero. -/
theorem Δ_trace_zero (A : M) : (S.Δ A).trace = 0 :=
  trace_eq_zero_of_selfAdj_one S.Δ_selfAdj S.Δ_one A

/-- Total vorticity `tr(W(t))` is conserved along viscous Zeitlin trajectories. -/
theorem trace_conserved (s t : ℝ) : (S.W s).trace = (S.W t).trace := by
  refine Unification.Correspondence.const_of_hasDerivAt_zero
    (f := fun r => (S.W r).trace) (fun r => ?_) s t
  have h := Unification.Correspondence.hasDerivAt_trace (S.eqn r)
  convert h using 1
  rw [Matrix.trace_sub, Whole.zeitlinField, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self,
    Matrix.trace_smul, S.Δ_trace_zero, smul_zero, sub_self]

/-- If `tr(W(0)) = 0`, then `tr(W(t)) = 0` for all `t`. -/
theorem trace_zero_all (h0 : (S.W 0).trace = 0) (t : ℝ) : (S.W t).trace = 0 := by
  rw [S.trace_conserved t 0, h0]

/-- **Part 1(e), all Casimirs:** only the viscous term changes `tr(W^(k+1))`:
`d/dt tr(W^(k+1)) = -(k+1) ν tr(W^k Δ W)`. -/
theorem casimir_hasDerivAt (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s => (S.W s ^ (k + 1)).trace)
      (-((k + 1 : ℕ) : ℂ) * (S.ν : ℂ) * (S.W t ^ k * S.Δ (S.W t)).trace) t := by
  have h := hasDerivAt_trace_pow_succ (S.eqn t) k
  convert h using 1
  rw [mul_sub, Matrix.trace_sub, euler_casimir_deriv_zero, zero_sub,
    Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul]
  ring

/-- **Part 1(e), `k = 2` (complex trace):** `d/dt tr(W^2) = -2 ν tr(W Δ W)`. -/
theorem trace_sq_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s => (S.W s ^ 2).trace)
      (-2 * (S.ν : ℂ) * (S.W t * S.Δ (S.W t)).trace) t := by
  simpa [pow_one] using S.casimir_hasDerivAt 1 t

/-- **Part 1(e), `k = 2` (Frobenius form for `u(N)`):** since `Wᴴ = -W`, the positive-definite
quadratic Casimir `-Re tr(W^2) = Re tr((iW)^2) = Ω(W)` has exact derivative `-2 ν ⟨W, Δ W⟩`. -/
theorem neg_trace_sq_re_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s => -((S.W s ^ 2).trace.re))
      (-2 * S.ν * hsInner (S.W t) (S.Δ (S.W t))) t := by
  have h : HasDerivAt (fun s => -((S.W s ^ 2).trace.re))
      (-((-2 * (S.ν : ℂ) * (S.W t * S.Δ (S.W t)).trace).re)) t :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (S.trace_sq_hasDerivAt t)).neg
  convert h using 1
  have hskew : (S.W t * S.Δ (S.W t)).trace = -((S.W t)ᴴ * S.Δ (S.W t)).trace := by
    rw [S.skew t, neg_mul, Matrix.trace_neg, neg_neg]
  rw [hskew]
  have hc : -2 * (S.ν : ℂ) * -((S.W t)ᴴ * S.Δ (S.W t)).trace =
      ((2 * S.ν : ℝ) : ℂ) * ((S.W t)ᴴ * S.Δ (S.W t)).trace := by
    push_cast; ring
  rw [hc, Complex.re_ofReal_mul]
  unfold hsInner
  ring

/-- **Part 1(e), `k = 2` (Hermitian vorticity `H = iW`):** `d/dt Re tr((iW)^2) = -2 ν ⟨W, Δ W⟩`. -/
theorem hermitian_trace_sq_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s => ((Complex.I • S.W s) ^ 2).trace.re)
      (-2 * S.ν * hsInner (S.W t) (S.Δ (S.W t))) t := by
  have heq : (fun s => ((Complex.I • S.W s) ^ 2).trace.re) =
      fun s => -((S.W s ^ 2).trace.re) := by
    funext s
    rw [pow_two, pow_two, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I,
      neg_one_smul, Matrix.trace_neg, Complex.neg_re]
  rw [heq]
  exact S.neg_trace_sq_re_hasDerivAt t

/-- **Part 1(c), enstrophy derivative:** `dΩ/dt = -2 ν ⟨W, Δ W⟩`. -/
theorem omega_hasDerivAt (t : ℝ) :
    HasDerivAt S.omega (-2 * S.ν * hsInner (S.W t) (S.Δ (S.W t))) t := by
  have h : HasDerivAt S.omega
      (2 * ((S.W t)ᴴ * (Whole.zeitlinField ℂ S.Δ S.inv (S.W t) - S.ν • S.Δ (S.W t))).trace.re) t :=
    Unification.Synchrony.enstrophy_hasDerivAt (S.eqn t)
  convert h using 1
  change -2 * S.ν * hsInner (S.W t) (S.Δ (S.W t)) =
    2 * hsInner (S.W t) (Whole.zeitlinField ℂ S.Δ S.inv (S.W t) - S.ν • S.Δ (S.W t))
  rw [hsInner_sub_right, euler_enstrophy_deriv_zero S.Δ S.inv (S.skew t), zero_sub,
    hsInner_smul_right]
  ring

/-- **Part 1(c), enstrophy monotonicity:** `dΩ/dt ≤ 0`, so enstrophy is non-increasing. -/
theorem omega_antitone : Antitone S.omega := by
  refine antitone_of_hasDerivAt_nonpos S.omega_hasDerivAt fun t => ?_
  rw [Pi.zero_apply]
  have h1 : 0 ≤ 2 * S.ν * hsInner (S.W t) (S.Δ (S.W t)) :=
    mul_nonneg (mul_nonneg (by norm_num) S.hν) (S.Δ_posSemidef (S.W t))
  linarith

/-- For all `t ≥ 0`, `Ω(t) ≤ Ω(0)`. -/
theorem omega_le_initial {t : ℝ} (ht : 0 ≤ t) : S.omega t ≤ S.omega 0 :=
  S.omega_antitone ht

/-- **Part 1(b), general energy balance:** `dE/dt = -ν ⟨inv W, Δ W⟩ = -ε(t)`. -/
theorem energy_hasDerivAt (t : ℝ) :
    HasDerivAt S.energy (-S.dissipationRate t) t := by
  have h : HasDerivAt S.energy
      (hsInner (S.inv (S.W t)) (Whole.zeitlinField ℂ S.Δ S.inv (S.W t) - S.ν • S.Δ (S.W t))) t :=
    zeitlinEnergy_hasDerivAt S.inv_selfAdj (S.eqn t)
  convert h using 1
  unfold dissipationRate
  rw [hsInner_sub_right, euler_energy_deriv_zero S.Δ S.inv (S.inv_skew _ (S.skew t)),
    zero_sub, hsInner_smul_right]

/-- Pairing identity modulo scalars: `⟨inv A, Δ A⟩ = Ω(A) + Re(c · star(tr A))` for the scalar
`c` supplied by `InverseModScalars`. -/
theorem hsInner_inv_laplacian_mod_scalar (A : M) :
    ∃ c : ℂ, hsInner (S.inv A) (S.Δ A) =
      Unification.Correspondence.enstrophy A + (c * star A.trace).re := by
  obtain ⟨c, hc⟩ := S.inv_mod_scalars A
  refine ⟨c, ?_⟩
  rw [S.inv_selfAdj A (S.Δ A), hc, hsInner_add_right, hsInner_self, hsInner_scalar_right]

/-- On trace-zero vorticity (`tr A = 0`), `⟨inv A, Δ A⟩ = Ω(A)` identically. -/
theorem hsInner_inv_laplacian_of_trace_zero {A : M} (hA : A.trace = 0) :
    hsInner (S.inv A) (S.Δ A) = Unification.Correspondence.enstrophy A := by
  obtain ⟨c, hc⟩ := S.hsInner_inv_laplacian_mod_scalar A
  rw [hc, hA, star_zero, mul_zero, Complex.zero_re, add_zero]

/-- **Part 1(b), trace-zero energy balance:** when `tr(W(0)) = 0`, `dE/dt = -ν Ω(W(t))`
at every time `t`. -/
theorem energy_hasDerivAt_trace_zero (h0 : (S.W 0).trace = 0) (t : ℝ) :
    HasDerivAt S.energy (-S.ν * S.omega t) t := by
  have h := S.energy_hasDerivAt t
  convert h using 1
  unfold dissipationRate omega
  rw [S.hsInner_inv_laplacian_of_trace_zero (S.trace_zero_all h0 t), neg_mul]

/-- **Part 1(b), explicit scalar-part handling when `inv 1 = 0`:** even without `tr(W) = 0`,
for `N ≥ 1` and `inv 1 = 0`, `⟨inv A, Δ A⟩ = Ω(traceFree A) = Ω(A) - |tr A|² / N`. -/
theorem hsInner_inv_laplacian_of_inv_one [NeZero N] (hinv1 : S.inv 1 = 0) (A : M) :
    hsInner (S.inv A) (S.Δ A) = Unification.Correspondence.enstrophy (traceFree A) ∧
    hsInner (S.inv A) (S.Δ A) + Complex.normSq A.trace / (N : ℝ) =
      Unification.Correspondence.enstrophy A := by
  have htr : ∀ B, (S.inv B).trace = 0 := trace_eq_zero_of_selfAdj_one S.inv_selfAdj hinv1
  obtain ⟨c, hc⟩ := S.inv_mod_scalars A
  have h1 : hsInner (S.inv A) (S.Δ A) = Unification.Correspondence.enstrophy (traceFree A) := by
    rw [S.inv_selfAdj A (S.Δ A)]
    have hA : A = traceFree A + (A.trace / (N : ℂ)) • (1 : M) := by simp [traceFree]
    conv_lhs => arg 1; rw [hA]
    rw [hsInner_add_left, hsInner_scalar_left_of_trace_zero (htr (S.Δ A)), add_zero, hc,
      hsInner_add_right, hsInner_scalar_right_of_trace_zero (traceFree_trace A), add_zero]
    conv_lhs => arg 2; rw [hA]
    rw [hsInner_add_right, hsInner_scalar_right_of_trace_zero (traceFree_trace A), add_zero,
      hsInner_self]
  refine ⟨h1, ?_⟩
  rw [h1, ← enstrophy_eq_traceFree_add_scalar]

/-- **Part 1(a), inviscid conservation (`ν = 0`):** when `ν = 0`, the Euler–Zeitlin flow
conserves every trace Casimir `tr(W^k)`, kinetic energy `E`, and enstrophy `Ω`. -/
theorem inviscid_conservation (hν0 : S.ν = 0) :
    (∀ (k : ℕ) (s t : ℝ), (S.W s ^ k).trace = (S.W t ^ k).trace) ∧
    (∀ s t : ℝ, S.energy s = S.energy t) ∧
    (∀ s t : ℝ, S.omega s = S.omega t) := by
  refine ⟨fun k s t => ?_, fun s t => ?_, fun s t => ?_⟩
  · have hlax : ∀ r, HasDerivAt S.W (S.inv (S.W r) * S.W r - S.W r * S.inv (S.W r)) r := by
      intro r
      simpa [hν0, Whole.zeitlinField] using S.eqn r
    exact Unification.Quantum.lax_trace_powers hlax k s t
  · refine Unification.Correspondence.const_of_hasDerivAt_zero (fun r => ?_) s t
    simpa [dissipationRate, hν0] using S.energy_hasDerivAt r
  · refine Unification.Correspondence.const_of_hasDerivAt_zero (fun r => ?_) s t
    simpa [hν0] using S.omega_hasDerivAt r

/-- Single-trajectory dissipation bound (trace-zero case): `0 ≤ ε(t) ≤ ν · Ω(0)` for all `t ≥ 0`. -/
theorem dissipationRate_le_of_trace_zero (h0 : (S.W 0).trace = 0) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ S.dissipationRate t ∧ S.dissipationRate t ≤ S.ν * S.omega 0 := by
  have heq : S.dissipationRate t = S.ν * S.omega t := by
    unfold dissipationRate omega
    rw [S.hsInner_inv_laplacian_of_trace_zero (S.trace_zero_all h0 t)]
  rw [heq]
  exact ⟨mul_nonneg S.hν (Unification.Synchrony.enstrophy_nonneg _),
    mul_le_mul_of_nonneg_left (S.omega_le_initial ht) S.hν⟩

/-- Single-trajectory dissipation bound (arbitrary trace, with `inv 1 = 0` and `N ≥ 1`):
`0 ≤ ε(t) ≤ ν · Ω(0)` for all `t ≥ 0`. -/
theorem dissipationRate_le_of_inv_one [NeZero N] (hinv1 : S.inv 1 = 0) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ S.dissipationRate t ∧ S.dissipationRate t ≤ S.ν * S.omega 0 := by
  obtain ⟨h1, h2⟩ := S.hsInner_inv_laplacian_of_inv_one hinv1 (S.W t)
  unfold dissipationRate
  have hnn : 0 ≤ hsInner (S.inv (S.W t)) (S.Δ (S.W t)) := by
    rw [h1]; exact Unification.Synchrony.enstrophy_nonneg _
  have hle : hsInner (S.inv (S.W t)) (S.Δ (S.W t)) ≤ S.omega t := by
    have hsq : 0 ≤ Complex.normSq (S.W t).trace / (N : ℝ) := by
      exact div_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg N)
    unfold omega
    linarith
  exact ⟨mul_nonneg S.hν hnn,
    (mul_le_mul_of_nonneg_left hle S.hν).trans
      (mul_le_mul_of_nonneg_left (S.omega_le_initial ht) S.hν)⟩

end ViscousZeitlin

/-- **Part 1(d), Headline — `zeitlin_no_dissipative_anomaly`:**
In the 2D viscous Zeitlin matrix model on trace-zero vorticities, the energy dissipation rate
satisfies `0 ≤ ε(t) ≤ ν · Ω(0)` for every matrix size `N` and every `t ≥ 0` — an upper bound
completely independent of `N`. Consequently, for any family of trajectories with initial
enstrophy bounded by `Ω₀`, the dissipation rate tends to `0` as `ν → 0` uniformly in `N`
and `t ≥ 0`. -/
theorem zeitlin_no_dissipative_anomaly {Ω₀ : ℝ} (hΩ₀ : 0 ≤ Ω₀) :
    (∀ (N : ℕ) (S : ViscousZeitlin N),
      (S.W 0).trace = 0 → S.omega 0 ≤ Ω₀ →
      ∀ t, 0 ≤ t → 0 ≤ S.dissipationRate t ∧ S.dissipationRate t ≤ S.ν * Ω₀) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ (N : ℕ) (S : ViscousZeitlin N),
      (S.W 0).trace = 0 → S.omega 0 ≤ Ω₀ → S.ν < δ →
      ∀ t, 0 ≤ t → 0 ≤ S.dissipationRate t ∧ S.dissipationRate t < ε) := by
  refine ⟨?_, ?_⟩
  · intro N S htr hinit t ht
    obtain ⟨hnn, hle⟩ := S.dissipationRate_le_of_trace_zero htr ht
    exact ⟨hnn, hle.trans (mul_le_mul_of_nonneg_left hinit S.hν)⟩
  · intro ε hε
    refine ⟨ε / (Ω₀ + 1), div_pos hε (by linarith), fun N S htr hinit hνδ t ht => ?_⟩
    obtain ⟨hnn, hle⟩ := S.dissipationRate_le_of_trace_zero htr ht
    refine ⟨hnn, ?_⟩
    have h1 : S.dissipationRate t ≤ S.ν * Ω₀ := hle.trans (mul_le_mul_of_nonneg_left hinit S.hν)
    have h2 : S.ν * Ω₀ < (ε / (Ω₀ + 1)) * (Ω₀ + 1) := by
      have hpos : 0 < Ω₀ + 1 := by linarith
      have hlt1 : S.ν * Ω₀ ≤ S.ν * (Ω₀ + 1) := by nlinarith [S.hν]
      have hlt2 : S.ν * (Ω₀ + 1) < (ε / (Ω₀ + 1)) * (Ω₀ + 1) :=
        mul_lt_mul_of_pos_right hνδ hpos
      linarith
    have h3 : (ε / (Ω₀ + 1)) * (Ω₀ + 1) = ε := div_mul_cancel₀ ε (by linarith)
    linarith

/-- Filter-limit form of `zeitlin_no_dissipative_anomaly`: along any family of viscous Zeitlin
systems `(N a, S a)` with uniformly bounded initial enstrophy whose viscosity tends to `0`,
the dissipation rate tends to `0` at any sequence of non-negative times. -/
theorem zeitlin_dissipation_tendsto_zero {α : Type*} {l : Filter α}
    (N : α → ℕ) (S : (a : α) → ViscousZeitlin (N a)) (t : α → ℝ)
    (Ω₀ : ℝ) (hΩ₀ : 0 ≤ Ω₀)
    (htr : ∀ a, ((S a).W 0).trace = 0)
    (hinit : ∀ a, (S a).omega 0 ≤ Ω₀)
    (ht : ∀ a, 0 ≤ t a)
    (hν : Tendsto (fun a => (S a).ν) l (𝓝 0)) :
    Tendsto (fun a => (S a).dissipationRate (t a)) l (𝓝 0) := by
  have hbound := (zeitlin_no_dissipative_anomaly hΩ₀).1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hν.mul_const Ω₀)
    (Eventually.of_forall fun a => (hbound (N a) (S a) (htr a) (hinit a) (t a) (ht a)).1)
    (Eventually.of_forall fun a => (hbound (N a) (S a) (htr a) (hinit a) (t a) (ht a)).2)

/-! ### Concrete Instantiation: Double-Commutator Torus Laplacian -/

section ConcreteTorus

variable [NeZero N]

/-- The trace-zero subspace `sl_N(ℂ)` of `N × N` complex matrices. -/
def traceZeroSubmodule (N : ℕ) : Submodule ℂ (Whole.Square N ℂ) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin N) ℂ ℂ)

lemma mem_traceZeroSubmodule {A : M} : A ∈ traceZeroSubmodule N ↔ A.trace = 0 :=
  Iff.rfl

/-- Given any self-adjoint `ℂ`-linear Laplacian `Δ` on `N × N` matrices (`N ≥ 1`) with
`Δ 1 = 0` and `ker Δ ≤ ℂ ∙ 1`, construct its canonical trace-free pseudoinverse `pseudoInv Δ`. -/
def pseudoInvEquiv (Δ : M →ₗ[ℂ] M)
    (hsa : ∀ A B, hsInner (Δ A) B = hsInner A (Δ B))
    (h1 : Δ 1 = 0)
    (hker : LinearMap.ker Δ ≤ ℂ ∙ (1 : M)) :
    traceZeroSubmodule N ≃ₗ[ℂ] traceZeroSubmodule N := by
  let f : traceZeroSubmodule N →ₗ[ℂ] traceZeroSubmodule N :=
    { toFun := fun A => ⟨Δ A.1, trace_eq_zero_of_selfAdj_one hsa h1 A.1⟩
      map_add' := fun A B => Subtype.ext (map_add Δ A.1 B.1)
      map_smul' := fun c A => Subtype.ext (map_smul Δ c A.1) }
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro A hA
    have hΔ : A.1 ∈ LinearMap.ker Δ := by
      have hv := congrArg Subtype.val hA
      exact hv
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hker hΔ)
    have htr : A.1.trace = 0 := A.2
    rw [← hc, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at htr
    have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hc0 : c = 0 := (mul_eq_zero.mp htr).resolve_right hN
    apply Subtype.ext
    rw [← hc, hc0, zero_smul]
    rfl
  exact LinearEquiv.ofBijective f ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Canonical trace-free pseudoinverse of a self-adjoint matrix Laplacian with scalar kernel. -/
def pseudoInv (Δ : M →ₗ[ℂ] M)
    (hsa : ∀ A B, hsInner (Δ A) B = hsInner A (Δ B))
    (h1 : Δ 1 = 0)
    (hker : LinearMap.ker Δ ≤ ℂ ∙ (1 : M)) : M →ₗ[ℂ] M where
  toFun A := (pseudoInvEquiv Δ hsa h1 hker).symm ⟨traceFree A, traceFree_trace A⟩
  map_add' A B := by
    have htf : traceFree (A + B) = traceFree A + traceFree B := by
      simp [traceFree, Matrix.trace_add, add_div, add_smul]; abel
    have hsub : (⟨traceFree (A + B), traceFree_trace (A + B)⟩ : traceZeroSubmodule N) =
        ⟨traceFree A, traceFree_trace A⟩ + ⟨traceFree B, traceFree_trace B⟩ :=
      Subtype.ext htf
    rw [hsub, map_add]
    rfl
  map_smul' c A := by
    have htf : traceFree (c • A) = c • traceFree A := by
      simp [traceFree, Matrix.trace_smul, smul_sub, mul_div_assoc, smul_smul]
    have hsub : (⟨traceFree (c • A), traceFree_trace (c • A)⟩ : traceZeroSubmodule N) =
        c • ⟨traceFree A, traceFree_trace A⟩ :=
      Subtype.ext htf
    rw [hsub, map_smul]
    rfl

lemma pseudoInv_trace (Δ : M →ₗ[ℂ] M)
    (hsa : ∀ A B, hsInner (Δ A) B = hsInner A (Δ B))
    (h1 : Δ 1 = 0)
    (hker : LinearMap.ker Δ ≤ ℂ ∙ (1 : M)) (A : M) :
    (pseudoInv Δ hsa h1 hker A).trace = 0 :=
  ((pseudoInvEquiv Δ hsa h1 hker).symm ⟨traceFree A, traceFree_trace A⟩).2

lemma laplacian_pseudoInv (Δ : M →ₗ[ℂ] M)
    (hsa : ∀ A B, hsInner (Δ A) B = hsInner A (Δ B))
    (h1 : Δ 1 = 0)
    (hker : LinearMap.ker Δ ≤ ℂ ∙ (1 : M)) (A : M) :
    Δ (pseudoInv Δ hsa h1 hker A) = traceFree A := by
  have h := (pseudoInvEquiv Δ hsa h1 hker).apply_symm_apply ⟨traceFree A, traceFree_trace A⟩
  exact congrArg Subtype.val h

lemma pseudoInv_laplacian (Δ : M →ₗ[ℂ] M)
    (hsa : ∀ A B, hsInner (Δ A) B = hsInner A (Δ B))
    (h1 : Δ 1 = 0)
    (hker : LinearMap.ker Δ ≤ ℂ ∙ (1 : M)) (A : M) :
    pseudoInv Δ hsa h1 hker (Δ A) = traceFree A := by
  have hΔtf : Δ (traceFree A) = Δ A := by
    simp [traceFree, map_sub, map_smul, h1]
  have htf_Δ : traceFree (Δ A) = Δ A := by
    simp [traceFree, trace_eq_zero_of_selfAdj_one hsa h1 A]
  have harg : (⟨traceFree (Δ A), traceFree_trace (Δ A)⟩ : traceZeroSubmodule N) =
      pseudoInvEquiv Δ hsa h1 hker ⟨traceFree A, traceFree_trace A⟩ := by
    apply Subtype.ext
    change traceFree (Δ A) = Δ (traceFree A)
    rw [htf_Δ, hΔtf]
  change ((pseudoInvEquiv Δ hsa h1 hker).symm ⟨traceFree (Δ A), traceFree_trace (Δ A)⟩).1 = _
  rw [harg, LinearEquiv.symm_apply_apply]

/-- `pseudoInv Δ` satisfies `Whole.InverseModScalars ℂ Δ (pseudoInv Δ)`. -/
theorem pseudoInv_mod_scalars (Δ : M →ₗ[ℂ] M)
    (hsa : ∀ A B, hsInner (Δ A) B = hsInner A (Δ B))
    (h1 : Δ 1 = 0)
    (hker : LinearMap.ker Δ ≤ ℂ ∙ (1 : M)) :
    Whole.InverseModScalars ℂ Δ (pseudoInv Δ hsa h1 hker) := by
  intro A
  refine ⟨-(A.trace / (N : ℂ)), ?_⟩
  rw [pseudoInv_laplacian Δ hsa h1 hker A, traceFree, neg_smul, sub_eq_add_neg]

lemma pseudoInv_one (Δ : M →ₗ[ℂ] M)
    (hsa : ∀ A B, hsInner (Δ A) B = hsInner A (Δ B))
    (h1 : Δ 1 = 0)
    (hker : LinearMap.ker Δ ≤ ℂ ∙ (1 : M)) :
    pseudoInv Δ hsa h1 hker 1 = 0 := by
  have harg : (⟨traceFree (1 : M), traceFree_trace 1⟩ : traceZeroSubmodule N) = 0 :=
    Subtype.ext traceFree_one
  change ((pseudoInvEquiv Δ hsa h1 hker).symm ⟨traceFree (1 : M), traceFree_trace 1⟩).1 = 0
  rw [harg, map_zero]
  rfl

/-- `pseudoInv Δ` is self-adjoint for `hsInner`. -/
theorem pseudoInv_selfAdj (Δ : M →ₗ[ℂ] M)
    (hsa : ∀ A B, hsInner (Δ A) B = hsInner A (Δ B))
    (h1 : Δ 1 = 0)
    (hker : LinearMap.ker Δ ≤ ℂ ∙ (1 : M)) (A B : M) :
    hsInner (pseudoInv Δ hsa h1 hker A) B = hsInner A (pseudoInv Δ hsa h1 hker B) := by
  have hA : A = traceFree A + (A.trace / (N : ℂ)) • (1 : M) := by simp [traceFree]
  have hB : B = traceFree B + (B.trace / (N : ℂ)) • (1 : M) := by simp [traceFree]
  calc
    hsInner (pseudoInv Δ hsa h1 hker A) B
      = hsInner (pseudoInv Δ hsa h1 hker A) (traceFree B) := by
          conv_lhs => rw [hB]
          rw [hsInner_add_right, hsInner_scalar_right_of_trace_zero (pseudoInv_trace Δ hsa h1 hker A),
            add_zero]
    _ = hsInner (pseudoInv Δ hsa h1 hker A) (Δ (pseudoInv Δ hsa h1 hker B)) := by
          rw [laplacian_pseudoInv]
    _ = hsInner (Δ (pseudoInv Δ hsa h1 hker A)) (pseudoInv Δ hsa h1 hker B) :=
          (hsa _ _).symm
    _ = hsInner (traceFree A) (pseudoInv Δ hsa h1 hker B) := by
          rw [laplacian_pseudoInv]
    _ = hsInner A (pseudoInv Δ hsa h1 hker B) := by
          conv_rhs => rw [hA]
          rw [hsInner_add_left, hsInner_scalar_left_of_trace_zero (pseudoInv_trace Δ hsa h1 hker B),
            add_zero]

/-- If `Δ` commutes with `ᴴ`, then `pseudoInv Δ` commutes with `ᴴ` (and hence preserves `u(N)`). -/
theorem pseudoInv_conjTranspose (Δ : M →ₗ[ℂ] M)
    (hsa : ∀ A B, hsInner (Δ A) B = hsInner A (Δ B))
    (h1 : Δ 1 = 0)
    (hker : LinearMap.ker Δ ≤ ℂ ∙ (1 : M))
    (hstar : ∀ A, (Δ A)ᴴ = Δ (Aᴴ)) (A : M) :
    (pseudoInv Δ hsa h1 hker A)ᴴ = pseudoInv Δ hsa h1 hker (Aᴴ) := by
  have hmem : (pseudoInv Δ hsa h1 hker A)ᴴ ∈ traceZeroSubmodule N := by
    rw [mem_traceZeroSubmodule, Matrix.trace_conjTranspose, pseudoInv_trace, star_zero]
  have heq : pseudoInvEquiv Δ hsa h1 hker ⟨(pseudoInv Δ hsa h1 hker A)ᴴ, hmem⟩ =
      pseudoInvEquiv Δ hsa h1 hker ⟨pseudoInv Δ hsa h1 hker (Aᴴ), pseudoInv_trace Δ hsa h1 hker (Aᴴ)⟩ := by
    apply Subtype.ext
    change Δ ((pseudoInv Δ hsa h1 hker A)ᴴ) = Δ (pseudoInv Δ hsa h1 hker (Aᴴ))
    rw [← hstar, laplacian_pseudoInv, laplacian_pseudoInv, traceFree_conjTranspose]
  exact congrArg Subtype.val ((pseudoInvEquiv Δ hsa h1 hker).injective heq)

/-- Helper: unitary double-commutator `2W - Q W Qᴴ - Qᴴ W Q` is self-adjoint, positive
semidefinite, and star-commuting. -/
private lemma unitary_dc_props {Q : M} (hQ1 : Qᴴ * Q = 1) (hQ2 : Q * Qᴴ = 1) :
    (∀ A B, hsInner ((2 : ℂ) • A - Q * A * Qᴴ - Qᴴ * A * Q) B =
      hsInner A ((2 : ℂ) • B - Q * B * Qᴴ - Qᴴ * B * Q)) ∧
    (∀ A, hsInner A ((2 : ℂ) • A - Q * A * Qᴴ - Qᴴ * A * Q) =
      Unification.Correspondence.enstrophy (Q * A - A * Q)) ∧
    (∀ A, ((2 : ℂ) • A - Q * A * Qᴴ - Qᴴ * A * Q)ᴴ =
      (2 : ℂ) • Aᴴ - Q * Aᴴ * Qᴴ - Qᴴ * Aᴴ * Q) := by
  refine ⟨fun A B => ?_, fun A => ?_, fun A => ?_⟩
  · unfold hsInner
    have ht1 : ((Q * A * Qᴴ)ᴴ * B).trace = (Aᴴ * (Qᴴ * B * Q)).trace := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm Q]
      simp only [Matrix.mul_assoc]
    have ht2 : ((Qᴴ * A * Q)ᴴ * B).trace = (Aᴴ * (Q * B * Qᴴ)).trace := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm Qᴴ]
      simp only [Matrix.mul_assoc]
    have h2 : ((2 : ℂ) • A)ᴴ * B = (2 : ℂ) • (Aᴴ * B) := by
      simp [Matrix.conjTranspose_smul]
    congr 1
    simp only [Matrix.conjTranspose_sub, sub_mul, mul_sub, Matrix.trace_sub, h2,
      Matrix.mul_smul, Matrix.trace_smul, ht1, ht2]
    ring
  · unfold hsInner Unification.Correspondence.enstrophy
    congr 1
    have hexp : (Q * A - A * Q)ᴴ * (Q * A - A * Q) =
        Aᴴ * (Qᴴ * Q) * A - Aᴴ * (Qᴴ * A * Q) - Qᴴ * Aᴴ * Q * A + Qᴴ * Aᴴ * A * Q := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      noncomm_ring
    rw [hexp, hQ1, mul_one, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]
    have hc1 : (Qᴴ * Aᴴ * Q * A).trace = (Aᴴ * (Q * A * Qᴴ)).trace := by
      simp only [Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm Qᴴ]
      simp only [Matrix.mul_assoc]
    have hc2 : (Qᴴ * Aᴴ * A * Q).trace = (Aᴴ * A).trace := by
      simp only [Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm Qᴴ, Matrix.mul_assoc, Matrix.mul_assoc, hQ2, mul_one]
    rw [hc1, hc2, mul_sub, mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul]
    ring
  · simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, star_ofNat, Matrix.mul_assoc]

private lemma doubleCommTorus_unitary_form {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) (W : M) :
    let U : M := Matrix.diagonal (fun i : Fin N => ζ ^ i.val)
    let V : M := Whole.forwardShift (fun _ : Fin N => (1 : ℂ))
    Unification.ZeitlinIntegrators.doubleCommTorusLaplacian N ζ W =
      ((2 : ℂ) • W - U * W * Uᴴ - Uᴴ * W * U) +
      ((2 : ℂ) • W - V * W * Vᴴ - Vᴴ * W * V) ∧
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Vᴴ * V = 1 ∧ V * Vᴴ = 1 := by
  intro U V
  have hζne : ζ ≠ 0 := hz.ne_zero (NeZero.ne N)
  have hnorm : ‖ζ‖ = 1 := by
    have hp : ‖ζ‖ ^ N = 1 := by rw [← norm_pow, hz.pow_eq_one, norm_one]
    have hpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    by_contra hne
    rcases lt_trichotomy ‖ζ‖ 1 with hlt | heq | hgt
    · have := pow_lt_pow_left₀ hlt (norm_nonneg _) hpos.ne'
      rw [one_pow, hp] at this; exact lt_irrefl 1 this
    · exact hne heq
    · have := pow_lt_pow_left₀ hgt zero_le_one hpos.ne'
      rw [one_pow, hp] at this; exact lt_irrefl 1 this
  have hstar_pow : ∀ k : ℕ, star (ζ ^ k) = (ζ ^ k)⁻¹ := fun k => by
    have hnk : ‖ζ ^ k‖ = 1 := by rw [norm_pow, hnorm, one_pow]
    have hsq : Complex.normSq (ζ ^ k) = 1 := by rw [Complex.normSq_eq_norm_sq, hnk, one_pow]
    rw [Complex.inv_def, hsq]
    norm_num
  have hUh : Uᴴ = Matrix.diagonal (fun i : Fin N => (ζ ^ i.val)⁻¹) := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [U, hstar_pow]
    · simp [U, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne, hij, Ne.symm hij]
  have hU1 : Uᴴ * U = 1 := by
    rw [hUh]; ext i j
    by_cases hij : i = j
    · subst j; simp [U, pow_ne_zero _ hζne]
    · simp [U, Matrix.diagonal_apply_ne, hij]
  have hU2 : U * Uᴴ = 1 := mul_eq_one_comm.mp hU1
  have hVh : Vᴴ = Whole.reverseShift (fun _ : Fin N => (1 : ℂ)) := by
    ext i j
    simp only [V, Matrix.conjTranspose_apply, Whole.forwardShift, Whole.reverseShift,
      Matrix.of_apply, inv_one]
    have hiff : (j = i + 1) ↔ (i + 1 = j) := eq_comm
    split_ifs <;> simp_all
  obtain ⟨hV2, hV1⟩ := Whole.reverse_shift_inverse (fun _ : Fin N => (1 : ℂ)) (fun _ => one_ne_zero)
  rw [← hVh] at hV1 hV2
  have hpow_sub : ∀ a b : Fin N, ζ ^ (a - b).val = ζ ^ a.val / ζ ^ b.val := fun a b => by
    have hmod : ((a - b).val + b.val) % N = a.val := by rw [← Fin.val_add, sub_add_cancel]
    rw [eq_div_iff (pow_ne_zero _ hζne), ← pow_add, pow_eq_pow_mod _ hz.pow_eq_one, hmod]
  refine ⟨?_, hU1, hU2, hV1, hV2⟩
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hVh]
  have hsh := Whole.shift_conjugations (fun _ : Fin N => (1 : ℂ)) W i j
  rw [hsh.1, hsh.2]
  have hUW1 : (U * W * Uᴴ) i j = (ζ ^ i.val / ζ ^ j.val) * W i j := by
    rw [hUh]; dsimp [U]; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]; ring
  have hUW2 : (Uᴴ * W * U) i j = (ζ ^ j.val / ζ ^ i.val) * W i j := by
    rw [hUh]; dsimp [U]; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]; ring
  rw [hUW1, hUW2, ← hpow_sub i j, ← hpow_sub j i]
  simp [Unification.ZeitlinIntegrators.doubleCommTorusLaplacian,
    Unification.ZeitlinIntegrators.doubleCommDiag, Whole.localLaplacian]
  ring

/-- The concrete double-commutator torus Laplacian `doubleCommTorusLaplacian N ζ` is
self-adjoint, positive semidefinite, and star-commuting for every `N ≥ 1` and every complex
primitive `N`-th root of unity `ζ`. -/
theorem doubleCommTorus_selfAdj_posSemidef {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) :
    (∀ A B, hsInner (Unification.ZeitlinIntegrators.doubleCommTorusLaplacian N ζ A) B =
      hsInner A (Unification.ZeitlinIntegrators.doubleCommTorusLaplacian N ζ B)) ∧
    (∀ A, 0 ≤ hsInner A (Unification.ZeitlinIntegrators.doubleCommTorusLaplacian N ζ A)) ∧
    (∀ A, (Unification.ZeitlinIntegrators.doubleCommTorusLaplacian N ζ A)ᴴ =
      Unification.ZeitlinIntegrators.doubleCommTorusLaplacian N ζ (Aᴴ)) := by
  let U : M := Matrix.diagonal (fun i : Fin N => ζ ^ i.val)
  let V : M := Whole.forwardShift (fun _ : Fin N => (1 : ℂ))
  have h0 := doubleCommTorus_unitary_form hz (0 : M)
  obtain ⟨hU1, hU2, hV1, hV2⟩ := h0.2
  obtain ⟨hUsa, hUpos, hUstar⟩ := unitary_dc_props hU1 hU2
  obtain ⟨hVsa, hVpos, hVstar⟩ := unitary_dc_props hV1 hV2
  refine ⟨fun A B => ?_, fun A => ?_, fun A => ?_⟩
  · rw [(doubleCommTorus_unitary_form hz A).1, (doubleCommTorus_unitary_form hz B).1,
      hsInner_add_left, hsInner_add_right, hUsa A B, hVsa A B]
  · rw [(doubleCommTorus_unitary_form hz A).1, hsInner_add_right, hUpos A, hVpos A]
    exact add_nonneg (Unification.Synchrony.enstrophy_nonneg _)
      (Unification.Synchrony.enstrophy_nonneg _)
  · rw [(doubleCommTorus_unitary_form hz A).1, (doubleCommTorus_unitary_form hz Aᴴ).1,
      Matrix.conjTranspose_add, hUstar A, hVstar A]

/-- Canonical self-adjoint trace-free inverse of `doubleCommTorusLaplacian N ζ`. -/
def doubleCommTorusInv {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) : M →ₗ[ℂ] M :=
  pseudoInv
    (Unification.ZeitlinIntegrators.doubleCommTorusLaplacian N ζ)
    (doubleCommTorus_selfAdj_posSemidef hz).1
    (Unification.ZeitlinIntegrators.doubleCommTorusLaplacian_one_eq_zero ζ)
    (Unification.ZeitlinIntegrators.doubleCommTorus_ker_le_scalars hz)

/-- **Concrete instantiation of Part 1:** any trajectory of the viscous Zeitlin torus equation
with `doubleCommTorusLaplacian N ζ` and `doubleCommTorusInv hz` forms a `ViscousZeitlin N`,
so `dΩ/dt ≤ 0`, `dE/dt = -ε(t)`, and `0 ≤ ε(t) ≤ ν · Ω(0)` for every `t ≥ 0` (even without
assuming `tr(W 0) = 0`, because `doubleCommTorusInv hz 1 = 0`). -/
def doubleCommTorusSystem {ζ : ℂ} (hz : IsPrimitiveRoot ζ N)
    (ν : ℝ) (hν : 0 ≤ ν) (W : ℝ → M)
    (hskew : ∀ t, (W t)ᴴ = -W t)
    (heqn : ∀ t, HasDerivAt W
      (Whole.zeitlinField ℂ (Unification.ZeitlinIntegrators.doubleCommTorusLaplacian N ζ)
        (doubleCommTorusInv hz) (W t) -
        ν • Unification.ZeitlinIntegrators.doubleCommTorusLaplacian N ζ (W t)) t) :
    ViscousZeitlin N where
  Δ := Unification.ZeitlinIntegrators.doubleCommTorusLaplacian N ζ
  inv := doubleCommTorusInv hz
  Δ_selfAdj := (doubleCommTorus_selfAdj_posSemidef hz).1
  Δ_posSemidef := (doubleCommTorus_selfAdj_posSemidef hz).2.1
  Δ_one := Unification.ZeitlinIntegrators.doubleCommTorusLaplacian_one_eq_zero ζ
  inv_selfAdj := pseudoInv_selfAdj _ _ _ _
  inv_mod_scalars := pseudoInv_mod_scalars _ _ _ _
  inv_skew := fun A hA => by
    unfold doubleCommTorusInv
    rw [pseudoInv_conjTranspose _ _ _ _ (doubleCommTorus_selfAdj_posSemidef hz).2.2 A, hA,
      map_neg]
  ν := ν
  hν := hν
  W := W
  skew := hskew
  eqn := heqn

/-- **Concrete torus corollary:** for every `N ≥ 1`, every primitive `N`-th root `ζ`, and
every trajectory `W(t)` of the viscous Zeitlin torus equation, enstrophy is non-increasing
and dissipation satisfies `0 ≤ ε(t) ≤ ν · Ω(0)` for all `t ≥ 0`, uniformly in `N`. -/
theorem doubleCommTorus_no_dissipative_anomaly {ζ : ℂ} (hz : IsPrimitiveRoot ζ N)
    (ν : ℝ) (hν : 0 ≤ ν) (W : ℝ → M)
    (hskew : ∀ t, (W t)ᴴ = -W t)
    (heqn : ∀ t, HasDerivAt W
      (Whole.zeitlinField ℂ (Unification.ZeitlinIntegrators.doubleCommTorusLaplacian N ζ)
        (doubleCommTorusInv hz) (W t) -
        ν • Unification.ZeitlinIntegrators.doubleCommTorusLaplacian N ζ (W t)) t) :
    let S := doubleCommTorusSystem hz ν hν W hskew heqn
    Antitone S.omega ∧
    (∀ t, HasDerivAt S.energy (-S.dissipationRate t) t) ∧
    (∀ t, 0 ≤ t → 0 ≤ S.dissipationRate t ∧ S.dissipationRate t ≤ ν * S.omega 0) := by
  intro S
  refine ⟨S.omega_antitone, S.energy_hasDerivAt, fun t ht => ?_⟩
  exact S.dissipationRate_le_of_inv_one (pseudoInv_one _ _ _ _) ht

end ConcreteTorus

end MatrixModel

/-! ## Part 2: 3D Fourier–Galerkin Truncation — Vortex Stretching Breaks the Bound -/

section GalerkinStretching

open Unification.Triads Unification.PhaseCascade

/-- Complexification `k ↦ (k₀, k₁, k₂) ∈ ℂ³` of an integer wavevector `k ∈ ℤ³`. -/
def kVec (k : WaveVec) : Vec3C := fun j => (k j : ℂ)

/-- Complex 3D cross product `a × b` on `ℂ³`. -/
@[deprecated Unification.BracketClassification.cross3 +typeChanged (since := "2026-12-13")]
abbrev cross3 (a b : Vec3C) : Vec3C :=
  BracketClassification.cross3 a b

/-- Fourier vorticity mode `ω̂(k) = i k × û(k)` on a finite truncation `T`. -/
def vorticity (T : Truncation) (u : ModeField T) (k : T.K) : Vec3C :=
  Complex.I • BracketClassification.cross3 (kVec k.1) (u k)

/-- Fourier negative-Laplacian mode `(-Δ u)̂(k) = |k|² û(k)`. -/
def negLaplacianMode (T : Truncation) (u : ModeField T) (k : T.K) : Vec3C :=
  (waveNormSq k.1 : ℂ) • u k

/-- Galerkin enstrophy `Ω_T(u) = ½ ∑_{k ∈ K} |k|² |û(k)|²`. -/
def galerkinEnstrophy (T : Truncation) (u : ModeField T) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : T.K, (waveNormSq k.1 : ℝ) * modeNormSq (u k)

/-- Galerkin palinstrophy `P_T(u) = ∑_{k ∈ K} |k|⁴ |û(k)|²` (viscous enstrophy sink coefficient). -/
def galerkinPalinstrophy (T : Truncation) (u : ModeField T) : ℝ :=
  ∑ k : T.K, ((waveNormSq k.1 : ℝ) ^ 2) * modeNormSq (u k)

/-- Inviscid enstrophy production rate on truncation `T` for the Galerkin Euler equation
`dû/dt = -navierQuad T u u`:
`P(u) = -Re ∑_{k ∈ K} |k|² conj(û(k)) · N_k(u, u) = -Re T(u, u, -Δ u)`. -/
def enstrophyProduction (T : Truncation) (u : ModeField T) : ℝ :=
  -(triForm T u u (negLaplacianMode T u)).re

/-- Fourier vortex-stretching term `((ω · ∇) u)̂(k) = ∑_{p+q=k} i (ω̂(p) · q) û(q)`. -/
def stretchMode (T : Truncation) (u : ModeField T) (k : T.K) : Vec3C :=
  ∑ p : T.K, ∑ q : T.K,
    if p.1 + q.1 = k.1 then (Complex.I * kDot q.1 (vorticity T u p)) • u q else 0

/-- Vortex-stretching enstrophy production `Re ∑_{k ∈ K} conj(ω̂(k)) · ((ω · ∇) u)̂(k)`. -/
def vortexStretching (T : Truncation) (u : ModeField T) : ℝ :=
  (∑ k : T.K, cDot (vecConj (vorticity T u k)) (stretchMode T u k)).re

/-! ### Vector identities for `cross3` and `vorticity` -/

lemma cDot_kVec (k : WaveVec) (v : Vec3C) : cDot (kVec k) v = kDot k v := rfl

lemma cDot_kVec_self (k : WaveVec) : cDot (kVec k) (kVec k) = (waveNormSq k : ℂ) := by
  simp [cDot, kVec, waveNormSq]

lemma cross3_add_right (a b₁ b₂ : Vec3C) :
    BracketClassification.cross3 a (b₁ + b₂) =
      BracketClassification.cross3 a b₁ + BracketClassification.cross3 a b₂ :=
  BracketClassification.cross3_add_right a b₁ b₂

lemma cross3_add_left (a₁ a₂ b : Vec3C) :
    BracketClassification.cross3 (a₁ + a₂) b =
      BracketClassification.cross3 a₁ b + BracketClassification.cross3 a₂ b :=
  BracketClassification.cross3_add_left a₁ a₂ b

lemma cross3_smul_right (a : Vec3C) (α : ℂ) (b : Vec3C) :
    BracketClassification.cross3 a (α • b) = α • BracketClassification.cross3 a b :=
  BracketClassification.cross3_smul_right α a b

lemma cross3_smul_left (α : ℂ) (a b : Vec3C) :
    BracketClassification.cross3 (α • a) b = α • BracketClassification.cross3 a b :=
  BracketClassification.cross3_smul_left α a b

lemma cross3_zero_right (a : Vec3C) : BracketClassification.cross3 a 0 = 0 :=
  BracketClassification.cross3_zero_right a

lemma cross3_self (a : Vec3C) : BracketClassification.cross3 a a = 0 :=
  BracketClassification.cross3_self a

lemma cross3_sum_right {ι : Type*} (s : Finset ι) (a : Vec3C) (f : ι → Vec3C) :
    BracketClassification.cross3 a (∑ i ∈ s, f i) =
      ∑ i ∈ s, BracketClassification.cross3 a (f i) :=
  BracketClassification.cross3_sum_right s a f

lemma cDot_cross3_self_left (a b : Vec3C) :
    cDot a (BracketClassification.cross3 a b) = 0 := by
  simp [cDot, BracketClassification.cross3, Fin.sum_univ_three]
  ring

/-- Lagrange identity: `(a × b) · (a × c) = (a · a)(b · c) - (a · b)(a · c)`. -/
lemma cDot_cross3_cross3 (a b c : Vec3C) :
    cDot (BracketClassification.cross3 a b) (BracketClassification.cross3 a c) =
      cDot a a * cDot b c - cDot a b * cDot a c := by
  simp [cDot, BracketClassification.cross3, Fin.sum_univ_three]
  ring

/-- BAC–CAB left identity: `(a × b) × c = (a · c) b - (b · c) a`. -/
lemma cross3_cross3_left (a b c : Vec3C) :
    BracketClassification.cross3 (BracketClassification.cross3 a b) c =
      cDot a c • b - cDot b c • a := by
  ext j; fin_cases j <;> simp [BracketClassification.cross3, cDot, Fin.sum_univ_three] <;> ring

/-- BAC–CAB right identity: `a × (b × c) = (a · c) b - (a · b) c`. -/
lemma cross3_cross3_right (a b c : Vec3C) :
    BracketClassification.cross3 a (BracketClassification.cross3 b c) =
      cDot a c • b - cDot a b • c := by
  ext j; fin_cases j <;> simp [BracketClassification.cross3, cDot, Fin.sum_univ_three] <;> ring

lemma vecConj_cross3_kVec (k : WaveVec) (v : Vec3C) :
    vecConj (BracketClassification.cross3 (kVec k) v) =
      BracketClassification.cross3 (kVec k) (vecConj v) := by
  ext j; fin_cases j <;> simp [vecConj, BracketClassification.cross3, kVec]

lemma cross3_leray (k : WaveVec) (v : Vec3C) :
    BracketClassification.cross3 (kVec k) (leray k v) =
      BracketClassification.cross3 (kVec k) v := by
  have h : leray k v = v - (kDot k v / (waveNormSq k : ℂ)) • kVec k := by
    ext j; simp [leray, kVec]
  rw [h, sub_eq_add_neg, cross3_add_right, ← neg_one_smul ℂ, cross3_smul_right,
    cross3_smul_right, cross3_self, smul_zero, smul_zero, add_zero]

lemma vorticity_isIncomp (T : Truncation) (u : ModeField T) :
    IsIncomp T (vorticity T u) := by
  intro k
  unfold vorticity
  rw [kDot_smul, ← cDot_kVec, cDot_cross3_self_left, mul_zero]

lemma vorticity_isReal (T : Truncation) {u : ModeField T} (huR : IsReal T u) :
    IsReal T (vorticity T u) := by
  intro k
  unfold vorticity
  rw [Truncation.neg_val, huR k, vecConj_smul, Complex.conj_I, vecConj_cross3_kVec]
  have hneg : kVec (-k.1) = (-1 : ℂ) • kVec k.1 := by ext j; simp [kVec]
  rw [hneg, cross3_smul_left, smul_smul]
  congr 1
  ring

/-- For incompressible `u`, `|ω̂(k)|² = |k|² |û(k)|²`. -/
theorem vorticity_modeNormSq (T : Truncation) {u : ModeField T} (huI : IsIncomp T u) (k : T.K) :
    modeNormSq (vorticity T u k) = (waveNormSq k.1 : ℝ) * modeNormSq (u k) := by
  have hc : cDot (vecConj (vorticity T u k)) (vorticity T u k) =
      (((waveNormSq k.1 : ℝ) * modeNormSq (u k) : ℝ) : ℂ) := by
    unfold vorticity
    rw [vecConj_smul, Complex.conj_I, vecConj_cross3_kVec, cDot_smul_left, cDot_smul_right,
      cDot_cross3_cross3, cDot_kVec_self, cDot_kVec, cDot_kVec, huI k, mul_zero, sub_zero,
      cDot_vecConj_self]
    push_cast
    linear_combination -Complex.I_sq * (waveNormSq k.1 : ℂ) * (modeNormSq (u k) : ℂ)
  have hre := congrArg Complex.re hc
  rw [cDot_vecConj_self_re, Complex.ofReal_re] at hre
  exact hre

/-- Galerkin enstrophy equals half the summed squared vorticity norm:
`Ω_T(u) = ½ ∑_k |ω̂(k)|²`. -/
theorem galerkinEnstrophy_eq_vorticity_sum (T : Truncation) {u : ModeField T}
    (huI : IsIncomp T u) :
    galerkinEnstrophy T u = (1 / 2 : ℝ) * ∑ k : T.K, modeNormSq (vorticity T u k) := by
  unfold galerkinEnstrophy
  congr 1
  exact Finset.sum_congr rfl fun k _ => (vorticity_modeNormSq T huI k).symm

lemma negLaplacianMode_isIncomp (T : Truncation) {u : ModeField T} (huI : IsIncomp T u) :
    IsIncomp T (negLaplacianMode T u) := fun k => by
  simp [negLaplacianMode, kDot_smul, huI k]

lemma negLaplacianMode_isReal (T : Truncation) {u : ModeField T} (huR : IsReal T u) :
    IsReal T (negLaplacianMode T u) := fun k => by
  simp [negLaplacianMode, waveNormSq_neg, huR k, vecConj_smul]

/-- **Exact Galerkin vorticity-equation identity:** on any finite truncation `T` and any
incompressible field `u`, the curl of the Leray-projected advection splits exactly into
vorticity advection minus vortex stretching:
`i k × N_k(u, u) = ∑_{p+q=k} i (û(p) · q) ω̂(q) - ∑_{p+q=k} i (ω̂(p) · q) û(q)`. -/
theorem curl_navierQuad_eq (T : Truncation) {u : ModeField T} (huI : IsIncomp T u) (k : T.K) :
    Complex.I • BracketClassification.cross3 (kVec k.1) (navierQuad T u u k) =
      (∑ p : T.K, ∑ q : T.K,
        if p.1 + q.1 = k.1 then (Complex.I * kDot q.1 (u p)) • vorticity T u q else 0) -
      stretchMode T u k := by
  unfold navierQuad
  rw [cross3_leray]
  -- Rewrite `advectRaw` via `ω̂(p) × û(q)` plus a gradient term killed by `k × ·`.
  have hlamb :
      advectRaw T u u k =
        (∑ p : T.K, ∑ q : T.K,
          if p.1 + q.1 = k.1 then BracketClassification.cross3 (vorticity T u p) (u q) else 0) +
        ((Complex.I / 2 : ℂ) * ∑ p : T.K, ∑ q : T.K,
          if p.1 + q.1 = k.1 then cDot (u p) (u q) else 0) • kVec k.1 := by
    -- Expand `cross3 (vorticity T u p) (u q)` using BAC–CAB.
    have hbc (p q : T.K) :
        BracketClassification.cross3 (vorticity T u p) (u q) =
          (Complex.I * kDot p.1 (u q)) • u p - (Complex.I * cDot (u p) (u q)) • kVec p.1 := by
      unfold vorticity
      rw [cross3_smul_left, cross3_cross3_left, cDot_kVec, smul_sub, smul_smul, smul_smul]
    have hsplit :
        (∑ p : T.K, ∑ q : T.K,
          if p.1 + q.1 = k.1 then BracketClassification.cross3 (vorticity T u p) (u q) else 0) =
        (∑ p : T.K, ∑ q : T.K,
          if p.1 + q.1 = k.1 then (Complex.I * kDot p.1 (u q)) • u p else 0) -
        (∑ p : T.K, ∑ q : T.K,
          if p.1 + q.1 = k.1 then (Complex.I * cDot (u p) (u q)) • kVec p.1 else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs
      · exact hbc p q
      · simp
    -- Swap `p ↔ q` in the first sum to recover `advectRaw T u u k`.
    have hswap1 :
        (∑ p : T.K, ∑ q : T.K,
          if p.1 + q.1 = k.1 then (Complex.I * kDot p.1 (u q)) • u p else 0) =
        advectRaw T u u k := by
      unfold advectRaw
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
      rw [add_comm p.1 q.1]
    -- Symmetrize `p ↔ q` in the second sum to get `(i/2) (∑ u(p)·u(q)) • k`.
    have hgrad :
        (∑ p : T.K, ∑ q : T.K,
          if p.1 + q.1 = k.1 then (Complex.I * cDot (u p) (u q)) • kVec p.1 else 0) =
        ((Complex.I / 2 : ℂ) * ∑ p : T.K, ∑ q : T.K,
          if p.1 + q.1 = k.1 then cDot (u p) (u q) else 0) • kVec k.1 := by
      have hsym :
          (∑ p : T.K, ∑ q : T.K,
            if p.1 + q.1 = k.1 then (Complex.I * cDot (u p) (u q)) • kVec p.1 else 0) =
          (∑ p : T.K, ∑ q : T.K,
            if p.1 + q.1 = k.1 then (Complex.I * cDot (u p) (u q)) • kVec q.1 else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
        rw [add_comm p.1 q.1, cDot_comm (u q) (u p)]
      have h2 :
          (2 : ℂ) • (∑ p : T.K, ∑ q : T.K,
            if p.1 + q.1 = k.1 then (Complex.I * cDot (u p) (u q)) • kVec p.1 else 0) =
          (Complex.I * ∑ p : T.K, ∑ q : T.K,
            if p.1 + q.1 = k.1 then cDot (u p) (u q) else 0) • kVec k.1 := by
        rw [two_smul]
        conv_lhs => rhs; rw [hsym]
        rw [← Finset.sum_add_distrib]
        simp_rw [← Finset.sum_add_distrib]
        rw [Finset.mul_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun q _ => ?_
        split_ifs with hpq
        · rw [← smul_add]
          have hkv : kVec p.1 + kVec q.1 = kVec k.1 := by
            ext j; simp [kVec, ← hpq]
          rw [hkv]
        · simp
      have hinv : ((1 / 2 : ℂ) • ((2 : ℂ) • (∑ p : T.K, ∑ q : T.K,
            if p.1 + q.1 = k.1 then (Complex.I * cDot (u p) (u q)) • kVec p.1 else 0))) =
          (1 / 2 : ℂ) • ((Complex.I * ∑ p : T.K, ∑ q : T.K,
            if p.1 + q.1 = k.1 then cDot (u p) (u q) else 0) • kVec k.1) :=
        congrArg ((1 / 2 : ℂ) • ·) h2
      rw [smul_smul, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul] at hinv
      rw [hinv]
      congr 1
      ring
    rw [hsplit, hswap1, hgrad, sub_add_cancel]
  rw [hlamb, cross3_add_right, cross3_smul_right, cross3_self, smul_zero, add_zero]
  rw [cross3_sum_right, Finset.smul_sum]
  simp_rw [cross3_sum_right, Finset.smul_sum]
  -- Apply BAC–CAB right identity `i (p+q) × (ω̂(p) × û(q)) = i(p·û(q))ω̂(p) - i(q·ω̂(p))û(q)`.
  have hterm (p q : T.K) :
      Complex.I • BracketClassification.cross3 (kVec k.1)
        (if p.1 + q.1 = k.1 then BracketClassification.cross3 (vorticity T u p) (u q) else 0) =
      (if p.1 + q.1 = k.1 then (Complex.I * kDot p.1 (u q)) • vorticity T u p else 0) -
      (if p.1 + q.1 = k.1 then (Complex.I * kDot q.1 (vorticity T u p)) • u q else 0) := by
    split_ifs with hpq
    · rw [cross3_cross3_right, cDot_kVec, cDot_kVec, ← hpq, kDot_add_left, kDot_add_left,
        huI q, add_zero, vorticity_isIncomp T u p, zero_add, smul_sub, smul_smul, smul_smul]
    · simp [cross3_zero_right]
  simp_rw [hterm, Finset.sum_sub_distrib]
  refine congrArg (· - stretchMode T u k) ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  rw [add_comm p.1 q.1]

/-- **Exact Galerkin identity: inviscid enstrophy production equals vortex stretching** on
every finite truncation `T` and every solenoidal real field `u`. -/
theorem enstrophyProduction_eq_vortexStretching (T : Truncation) {u : ModeField T}
    (huI : IsIncomp T u) (huR : IsReal T u) :
    enstrophyProduction T u = vortexStretching T u := by
  -- Step 1: relate `cDot (vecConj (ω̂ k)) (i k × N_k)` to `|k|² cDot (vecConj (û k)) N_k`.
  have hcurl_dot (k : T.K) :
      cDot (vecConj (vorticity T u k))
          (Complex.I • BracketClassification.cross3 (kVec k.1) (navierQuad T u u k)) =
        (waveNormSq k.1 : ℂ) * cDot (vecConj (u k)) (navierQuad T u u k) := by
    unfold vorticity
    rw [vecConj_smul, Complex.conj_I, vecConj_cross3_kVec, cDot_smul_left, cDot_smul_right,
      cDot_cross3_cross3, cDot_kVec_self, cDot_kVec, cDot_kVec, navierQuad_preserves_incomp T u u k,
      mul_zero, sub_zero]
    linear_combination -Complex.I_sq * (waveNormSq k.1 : ℂ) * cDot (vecConj (u k)) (navierQuad T u u k)
  have htri :
      triForm T u u (negLaplacianMode T u) =
        ∑ k : T.K, cDot (vecConj (vorticity T u k))
          (Complex.I • BracketClassification.cross3 (kVec k.1) (navierQuad T u u k)) := by
    unfold triForm negLaplacianMode
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcurl_dot k, vecConj_smul, cDot_smul_left]
    simp
  -- Step 2: substitute `curl_navierQuad_eq`; vorticity advection cancels by `q ↔ r` skew-symmetry.
  have hadv_zero :
      (∑ k : T.K, cDot (vecConj (vorticity T u k))
        (∑ p : T.K, ∑ q : T.K,
          if p.1 + q.1 = k.1 then (Complex.I * kDot q.1 (u p)) • vorticity T u q else 0)) = 0 := by
    -- Reindex `k = -r` so `vecConj (ω̂ (-r)) = ω̂ r` and `p + q = -r ↔ p + q + r = 0`.
    rw [← Equiv.sum_comp T.negEquiv]
    have hωR := vorticity_isReal T huR
    have hrew :
        (∑ r : T.K, cDot (vecConj (vorticity T u (T.neg r)))
          (∑ p : T.K, ∑ q : T.K,
            if p.1 + q.1 = (T.neg r).1 then
              (Complex.I * kDot q.1 (u p)) • vorticity T u q else 0)) =
        ∑ p : T.K, ∑ q : T.K, ∑ r : T.K,
          if p.1 + q.1 + r.1 = 0 then
            Complex.I * kDot q.1 (u p) * cDot (vorticity T u r) (vorticity T u q)
          else 0 := by
      trans (∑ r : T.K, ∑ p : T.K, ∑ q : T.K,
          if p.1 + q.1 + r.1 = 0 then
            Complex.I * kDot q.1 (u p) * cDot (vorticity T u r) (vorticity T u q)
          else 0)
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [hωR r, vecConj_vecConj, cDot_sum_right]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [cDot_sum_right]
        refine Finset.sum_congr rfl fun q _ => ?_
        have hiff : (p.1 + q.1 = -r.1) ↔ (p.1 + q.1 + r.1 = 0) :=
          ⟨fun h => by rw [h, neg_add_cancel], fun h => eq_neg_of_add_eq_zero_left h⟩
        change cDot (vorticity T u r)
            (if p.1 + q.1 = -r.1 then (Complex.I * kDot q.1 (u p)) • vorticity T u q else 0) = _
        by_cases h : p.1 + q.1 + r.1 = 0
        · simp [hiff.mpr h, cDot_smul_right]
        · simp [h, mt hiff.mp h, cDot_zero_right]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
    dsimp only [Truncation.negEquiv, Equiv.coe_fn_mk]
    rw [hrew]
    -- Show the triple sum equals its own negative by swapping `q ↔ r`.
    have hneg :
        (∑ p : T.K, ∑ q : T.K, ∑ r : T.K,
          if p.1 + q.1 + r.1 = 0 then
            Complex.I * kDot q.1 (u p) * cDot (vorticity T u r) (vorticity T u q)
          else 0) =
        -(∑ p : T.K, ∑ q : T.K, ∑ r : T.K,
          if p.1 + q.1 + r.1 = 0 then
            Complex.I * kDot q.1 (u p) * cDot (vorticity T u r) (vorticity T u q)
          else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hiff : (p.1 + r.1 + q.1 = 0) ↔ (p.1 + q.1 + r.1 = 0) := by rw [add_right_comm]
      by_cases h : p.1 + q.1 + r.1 = 0
      · simp only [h, hiff.mpr h, ↓reduceIte]
        have hr : r.1 = -(p.1 + q.1) := eq_neg_of_add_eq_zero_right h
        have hdot : kDot r.1 (u p) = -kDot q.1 (u p) := by
          rw [hr, kDot_neg, kDot_add_left, huI p, zero_add]
        rw [hdot, cDot_comm (vorticity T u q) (vorticity T u r)]
        ring
      · simp [h, mt hiff.mp h]
    have h2 : (2 : ℂ) * (∑ p : T.K, ∑ q : T.K, ∑ r : T.K,
        if p.1 + q.1 + r.1 = 0 then
          Complex.I * kDot q.1 (u p) * cDot (vorticity T u r) (vorticity T u q)
        else 0) = 0 := by linear_combination hneg
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  unfold enstrophyProduction vortexStretching
  rw [htri]
  have hsum :
      (∑ k : T.K, cDot (vecConj (vorticity T u k))
        (Complex.I • BracketClassification.cross3 (kVec k.1) (navierQuad T u u k))) =
      -(∑ k : T.K, cDot (vecConj (vorticity T u k)) (stretchMode T u k)) := by
    have hsub :
        (∑ k : T.K, cDot (vecConj (vorticity T u k))
          (Complex.I • BracketClassification.cross3 (kVec k.1) (navierQuad T u u k))) =
        (∑ k : T.K, cDot (vecConj (vorticity T u k))
          (∑ p : T.K, ∑ q : T.K,
            if p.1 + q.1 = k.1 then (Complex.I * kDot q.1 (u p)) • vorticity T u q else 0)) -
        (∑ k : T.K, cDot (vecConj (vorticity T u k)) (stretchMode T u k)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [curl_navierQuad_eq T huI k, sub_eq_add_neg, cDot_add_right, ← neg_one_smul ℂ,
        cDot_smul_right]
      ring
    rw [hsub, hadv_zero, zero_sub]
  rw [hsum, Complex.neg_re, neg_neg]

/-! ### Exact Galerkin Enstrophy Balance along ODE Trajectories -/

lemma modeNormSq_hasDerivAt {v : ℝ → Vec3C} {v' : Vec3C} {t : ℝ}
    (h : HasDerivAt v v' t) :
    HasDerivAt (fun s => modeNormSq (v s)) (2 * (cDot (vecConj (v t)) v').re) t := by
  have hcomp : ∀ j : Fin 3,
      HasDerivAt (fun s => Complex.normSq (v s j))
        (2 * (starRingEnd ℂ (v t j) * v' j).re) t := fun j => by
    have hj : HasDerivAt (fun s => v s j) (v' j) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) j).hasFDerivAt.comp_hasDerivAt t h
    have hre : HasDerivAt (fun s => (v s j).re) (v' j).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hj
    have him : HasDerivAt (fun s => (v s j).im) (v' j).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hj
    have hsq := (hre.mul hre).add (him.mul him)
    convert hsq using 1
    · funext s; simp [Complex.normSq_apply]
    · simp [Complex.mul_re]; ring
  have hsum : HasDerivAt (fun s => modeNormSq (v s))
      (∑ j : Fin 3, 2 * (starRingEnd ℂ (v t j) * v' j).re) t :=
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hcomp j)
  convert hsum using 1
  unfold cDot vecConj
  rw [Complex.re_sum, Finset.mul_sum]

/-- **Viscous Galerkin enstrophy balance:** along any differentiable solenoidal real trajectory
solving `dû/dt = -navierQuad T u u + viscousTerm T ν u`,
`dΩ_T/dt = vortexStretching T u - ν * galerkinPalinstrophy T u`. -/
theorem galerkin_enstrophy_hasDerivAt (T : Truncation) (ν : ℝ)
    {u : ℝ → ModeField T} {t : ℝ}
    (huI : IsIncomp T (u t)) (huR : IsReal T (u t))
    (heqn : HasDerivAt u (-navierQuad T (u t) (u t) + viscousTerm T ν (u t)) t) :
    HasDerivAt (fun s => galerkinEnstrophy T (u s))
      (vortexStretching T (u t) - ν * galerkinPalinstrophy T (u t)) t := by
  have hk : ∀ k : T.K,
      HasDerivAt (fun s => (waveNormSq k.1 : ℝ) * modeNormSq (u s k))
        ((waveNormSq k.1 : ℝ) *
          (2 * (cDot (vecConj (u t k))
            ((-navierQuad T (u t) (u t) + viscousTerm T ν (u t)) k)).re)) t := fun k => by
    have hku : HasDerivAt (fun s => u s k)
        ((-navierQuad T (u t) (u t) + viscousTerm T ν (u t)) k) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T.K => Vec3C) k).hasFDerivAt.comp_hasDerivAt t heqn
    exact (modeNormSq_hasDerivAt hku).const_mul (waveNormSq k.1 : ℝ)
  have hsum : HasDerivAt (fun s => galerkinEnstrophy T (u s))
      ((1 / 2 : ℝ) * ∑ k : T.K, (waveNormSq k.1 : ℝ) *
        (2 * (cDot (vecConj (u t k))
          ((-navierQuad T (u t) (u t) + viscousTerm T ν (u t)) k)).re)) t :=
    (HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => hk k)).const_mul (1 / 2 : ℝ)
  convert hsum using 1
  rw [← enstrophyProduction_eq_vortexStretching T huI huR]
  unfold enstrophyProduction triForm negLaplacianMode galerkinPalinstrophy
  rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.add_apply, Pi.neg_apply, cDot_add_right, Complex.add_re]
  have h1 : (cDot (vecConj (u t k)) (-navierQuad T (u t) (u t) k)).re =
      -(cDot (vecConj (u t k)) (navierQuad T (u t) (u t) k)).re := by
    rw [← neg_one_smul ℂ, cDot_smul_right]; simp
  have h2 : (cDot (vecConj (u t k)) (viscousTerm T ν (u t) k)).re =
      -ν * (waveNormSq k.1 : ℝ) * modeNormSq (u t k) := by
    rw [viscousTerm_eq_complex, cDot_smul_right, cDot_vecConj_self]
    have hc : (-(ν : ℂ) * (waveNormSq k.1 : ℂ)) * (modeNormSq (u t k) : ℂ) =
        ((-ν * (waveNormSq k.1 : ℝ) * modeNormSq (u t k) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hc, Complex.ofReal_re]
  have h3 : (cDot (vecConj ((waveNormSq k.1 : ℂ) • u t k)) (navierQuad T (u t) (u t) k)).re =
      (waveNormSq k.1 : ℝ) * (cDot (vecConj (u t k)) (navierQuad T (u t) (u t) k)).re := by
    rw [vecConj_smul, cDot_smul_left]
    have hconj : starRingEnd ℂ (waveNormSq k.1 : ℂ) = ((waveNormSq k.1 : ℝ) : ℂ) := by
      simp
    rw [hconj, Complex.re_ofReal_mul]
  rw [h1, h2, h3]
  ring

/-! ### 2D Counterpart: Vortex Stretching Vanishes Identically -/

/-- A truncation `T` is 2D planar if every retained wavevector lies in the `xy`-plane (`k₂ = 0`). -/
def Is2DTruncation (T : Truncation) : Prop :=
  ∀ k : T.K, k.1 2 = 0

/-- A Fourier velocity field `u` is 2D planar if every active mode has `k₂ = 0` and `û(k)₂ = 0`. -/
def IsPlanar2D (T : Truncation) (u : ModeField T) : Prop :=
  ∀ k : T.K, u k ≠ 0 → k.1 2 = 0 ∧ u k 2 = 0

/-- Any velocity field with `û(k)₂ = 0` on a 2D truncation is `IsPlanar2D`. -/
lemma isPlanar2D_of_2DTruncation {T : Truncation} (hT : Is2DTruncation T)
    {u : ModeField T} (hu2 : ∀ k : T.K, u k 2 = 0) :
    IsPlanar2D T u := fun k _ => ⟨hT k, hu2 k⟩

/-- **Part 2, 2D counterpart (`stretching_zero_2d`):**
In any 2D planar truncation / 2D planar solenoidal real velocity field, vorticity is
perpendicular to every active wavevector (`ω̂(p) · q = 0`), so both the vortex-stretching term
and the inviscid enstrophy production vanish identically. -/
theorem stretching_zero_2d (T : Truncation) {u : ModeField T}
    (huI : IsIncomp T u) (huR : IsReal T u) (h2d : IsPlanar2D T u) :
    vortexStretching T u = 0 ∧ enstrophyProduction T u = 0 := by
  have hstretch_zero : ∀ k : T.K, stretchMode T u k = 0 := by
    intro k
    unfold stretchMode
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    split_ifs with hpq
    · by_cases hup : u p = 0
      · simp [vorticity, hup, cross3_zero_right, kDot_zero_right]
      · by_cases huq : u q = 0
        · simp [huq]
        · obtain ⟨hp2, hup2⟩ := h2d p hup
          obtain ⟨hq2, _⟩ := h2d q huq
          have hdot : kDot q.1 (vorticity T u p) = 0 := by
            simp [kDot, vorticity, BracketClassification.cross3, kVec, Fin.sum_univ_three, hp2,
              hup2, hq2]
          rw [hdot, mul_zero, zero_smul]
    · rfl
  have hv : vortexStretching T u = 0 := by
    unfold vortexStretching
    simp [hstretch_zero, cDot_zero_right]
  rw [enstrophyProduction_eq_vortexStretching T huI huR]
  exact ⟨hv, hv⟩

/-- Corollary: along any viscous 2D planar Galerkin Navier–Stokes trajectory (`ν ≥ 0`),
enstrophy is non-increasing (`dΩ_T/dt = -ν P_T(u) ≤ 0`). -/
theorem galerkin_2d_enstrophy_antitone (T : Truncation) (ν : ℝ) (hν : 0 ≤ ν)
    {u : ℝ → ModeField T}
    (huI : ∀ t, IsIncomp T (u t)) (huR : ∀ t, IsReal T (u t))
    (h2d : ∀ t, IsPlanar2D T (u t))
    (heqn : ∀ t, HasDerivAt u (-navierQuad T (u t) (u t) + viscousTerm T ν (u t)) t) :
    Antitone (fun t => galerkinEnstrophy T (u t)) := by
  refine antitone_of_hasDerivAt_nonpos (fun t => galerkin_enstrophy_hasDerivAt T ν
    (huI t) (huR t) (heqn t)) (fun t => ?_)
  rw [(stretching_zero_2d T (huI t) (huR t) (h2d t)).1, zero_sub]
  have hp : 0 ≤ galerkinPalinstrophy T (u t) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (modeNormSq_nonneg _)
  exact neg_nonpos.mpr (mul_nonneg hν hp)

/-! ### 3D Witness: Strictly Positive Vortex Stretching Breaks Enstrophy Monotonicity -/

/-- Ambient 3D velocity witness supported on `Triads.witnessK = {±(1,0,0), ±(0,1,0), ±(-1,-1,0)}`:
- `±(1, 0, 0) ↦ (0, 1, 0)`
- `±(0, 1, 0) ↦ (0, 0, 1)`
- `(-1, -1, 0) ↦ (0, 0, i)` and `(1, 1, 0) ↦ (0, 0, -i)`.
In physical space this is the exact divergence-free real velocity field
`u(x, y, z) = (0, 2 cos x, 2 cos y + 2 sin(x + y))` with integer amplitudes `2 ∈ ℚ`
(real and imaginary Fourier coefficients in `{0, ±1} ⊆ ℚ`). Purely real Fourier coefficients
(even fields `u(-x) = u(x)`) always have zero enstrophy production by parity, so at least one
sine mode (`±i`) is necessary. -/
def stretchWitnessVal (k : WaveVec) : Vec3C :=
  if k = k1p ∨ k = k1m then ![0, 1, 0]
  else if k = k2p ∨ k = k2m then ![0, 0, 1]
  else if k = k3p then ![0, 0, Complex.I]
  else if k = k3m then ![0, 0, -Complex.I]
  else 0

/-- Restriction of `stretchWitnessVal` to any truncation `T`. -/
def stretchWitness (T : Truncation) : ModeField T :=
  fun k => stretchWitnessVal k.1

private lemma witness_distinct_k1p_k1m : k1p ≠ k1m := by
  intro h; have := congrFun h 0; norm_num [k1p, k1m] at this
private lemma witness_distinct_k1p_k2p : k1p ≠ k2p := by
  intro h; have := congrFun h 0; norm_num [k1p, k2p] at this
private lemma witness_distinct_k1p_k2m : k1p ≠ k2m := by
  intro h; have := congrFun h 0; norm_num [k1p, k2m] at this
private lemma witness_distinct_k1p_k3p : k1p ≠ k3p := by
  intro h; have := congrFun h 0; norm_num [k1p, k3p] at this
private lemma witness_distinct_k1p_k3m : k1p ≠ k3m := by
  intro h; have := congrFun h 1; norm_num [k1p, k3m] at this
private lemma witness_distinct_k1m_k2p : k1m ≠ k2p := by
  intro h; have := congrFun h 0; norm_num [k1m, k2p] at this
private lemma witness_distinct_k1m_k2m : k1m ≠ k2m := by
  intro h; have := congrFun h 0; norm_num [k1m, k2m] at this
private lemma witness_distinct_k1m_k3p : k1m ≠ k3p := by
  intro h; have := congrFun h 1; norm_num [k1m, k3p] at this
private lemma witness_distinct_k1m_k3m : k1m ≠ k3m := by
  intro h; have := congrFun h 0; norm_num [k1m, k3m] at this
private lemma witness_distinct_k2p_k2m : k2p ≠ k2m := by
  intro h; have := congrFun h 1; norm_num [k2p, k2m] at this
private lemma witness_distinct_k2p_k3p : k2p ≠ k3p := by
  intro h; have := congrFun h 0; norm_num [k2p, k3p] at this
private lemma witness_distinct_k2p_k3m : k2p ≠ k3m := by
  intro h; have := congrFun h 0; norm_num [k2p, k3m] at this
private lemma witness_distinct_k2m_k3p : k2m ≠ k3p := by
  intro h; have := congrFun h 0; norm_num [k2m, k3p] at this
private lemma witness_distinct_k2m_k3m : k2m ≠ k3m := by
  intro h; have := congrFun h 0; norm_num [k2m, k3m] at this
private lemma witness_distinct_k3p_k3m : k3p ≠ k3m := by
  intro h; have := congrFun h 0; norm_num [k3p, k3m] at this

lemma stretchWitnessVal_k1p : stretchWitnessVal k1p = ![0, 1, 0] := by
  simp [stretchWitnessVal]
lemma stretchWitnessVal_k1m : stretchWitnessVal k1m = ![0, 1, 0] := by
  simp [stretchWitnessVal]
lemma stretchWitnessVal_k2p : stretchWitnessVal k2p = ![0, 0, 1] := by
  simp [stretchWitnessVal, witness_distinct_k1p_k2p.symm, witness_distinct_k1m_k2p.symm]
lemma stretchWitnessVal_k2m : stretchWitnessVal k2m = ![0, 0, 1] := by
  simp [stretchWitnessVal, witness_distinct_k1p_k2m.symm, witness_distinct_k1m_k2m.symm]
lemma stretchWitnessVal_k3p : stretchWitnessVal k3p = ![0, 0, Complex.I] := by
  simp [stretchWitnessVal, witness_distinct_k1p_k3p.symm, witness_distinct_k1m_k3p.symm,
    witness_distinct_k2p_k3p.symm, witness_distinct_k2m_k3p.symm]
lemma stretchWitnessVal_k3m : stretchWitnessVal k3m = ![0, 0, -Complex.I] := by
  simp [stretchWitnessVal, witness_distinct_k1p_k3m.symm, witness_distinct_k1m_k3m.symm,
    witness_distinct_k2p_k3m.symm, witness_distinct_k2m_k3m.symm, witness_distinct_k3p_k3m.symm]

lemma stretchWitnessVal_eq_zero_of_not_mem {k : WaveVec} (hk : k ∉ witnessK) :
    stretchWitnessVal k = 0 := by
  simp only [witnessK, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  rcases hk with ⟨h1, h2, h3, h4, h5, h6⟩
  simp [stretchWitnessVal, h1, h2, h3, h4, h5, h6]

lemma stretchWitness_isIncomp (T : Truncation) : IsIncomp T (stretchWitness T) := by
  intro k
  unfold stretchWitness
  by_cases hm : k.1 ∈ witnessK
  · simp only [witnessK, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h | h | h <;> rw [h]
    · rw [stretchWitnessVal_k1p]; simp [kDot, k1p, Fin.sum_univ_three]
    · rw [stretchWitnessVal_k1m]; simp [kDot, k1m, Fin.sum_univ_three]
    · rw [stretchWitnessVal_k2p]; simp [kDot, k2p, Fin.sum_univ_three]
    · rw [stretchWitnessVal_k2m]; simp [kDot, k2m, Fin.sum_univ_three]
    · rw [stretchWitnessVal_k3p]; simp [kDot, k3p, Fin.sum_univ_three]
    · rw [stretchWitnessVal_k3m]; simp [kDot, k3m, Fin.sum_univ_three]
  · rw [stretchWitnessVal_eq_zero_of_not_mem hm, kDot_zero_right]

lemma stretchWitness_isReal (T : Truncation) : IsReal T (stretchWitness T) := by
  intro k
  unfold stretchWitness
  rw [Truncation.neg_val]
  by_cases hm : k.1 ∈ witnessK
  · simp only [witnessK, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h | h | h <;> rw [h]
    · rw [show -k1p = k1m by ext j; fin_cases j <;> rfl,
        stretchWitnessVal_k1m, stretchWitnessVal_k1p]
      ext j; fin_cases j <;> simp [vecConj]
    · rw [show -k1m = k1p by ext j; fin_cases j <;> rfl,
        stretchWitnessVal_k1p, stretchWitnessVal_k1m]
      ext j; fin_cases j <;> simp [vecConj]
    · rw [show -k2p = k2m by ext j; fin_cases j <;> rfl,
        stretchWitnessVal_k2m, stretchWitnessVal_k2p]
      ext j; fin_cases j <;> simp [vecConj]
    · rw [show -k2m = k2p by ext j; fin_cases j <;> rfl,
        stretchWitnessVal_k2p, stretchWitnessVal_k2m]
      ext j; fin_cases j <;> simp [vecConj]
    · rw [show -k3p = k3m by ext j; fin_cases j <;> rfl,
        stretchWitnessVal_k3m, stretchWitnessVal_k3p]
      ext j; fin_cases j <;> simp [vecConj]
    · rw [show -k3m = k3p by ext j; fin_cases j <;> rfl,
        stretchWitnessVal_k3p, stretchWitnessVal_k3m]
      ext j; fin_cases j <;> simp [vecConj]
  · have hneg : -k.1 ∉ witnessK := fun hmem =>
      hm (by simpa [witnessTrunc] using witnessTrunc.neg_mem hmem)
    rw [stretchWitnessVal_eq_zero_of_not_mem hneg, stretchWitnessVal_eq_zero_of_not_mem hm,
      vecConj_zero]

/-- Exact computation of `triForm T (stretchWitness T) (stretchWitness T) (negLaplacianMode T (stretchWitness T)) = -2`
on every truncation `T` containing `Triads.witnessK`. -/
theorem stretchWitness_triForm_negLaplacian (T : Truncation) (hsub : witnessK ⊆ T.K) :
    triForm T (stretchWitness T) (stretchWitness T) (negLaplacianMode T (stretchWitness T)) = -2 := by
  have huI := stretchWitness_isIncomp T
  have huR := stretchWitness_isReal T
  rw [triForm_eq_triad_sum_of_solenoidal_real T _ _
    (negLaplacianMode_isIncomp T huI) (negLaplacianMode_isReal T huR)]
  unfold closedTriads
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hk1p : k1p ∈ T.K := hsub (by simp [witnessK])
  have hk1m : k1m ∈ T.K := hsub (by simp [witnessK])
  have hk2p : k2p ∈ T.K := hsub (by simp [witnessK])
  have hk2m : k2m ∈ T.K := hsub (by simp [witnessK])
  have hk3p : k3p ∈ T.K := hsub (by simp [witnessK])
  have hk3m : k3m ∈ T.K := hsub (by simp [witnessK])
  let P1p : T.K := ⟨k1p, hk1p⟩
  let P1m : T.K := ⟨k1m, hk1m⟩
  let P2p : T.K := ⟨k2p, hk2p⟩
  let P2m : T.K := ⟨k2m, hk2m⟩
  let P3p : T.K := ⟨k3p, hk3p⟩
  let P3m : T.K := ⟨k3m, hk3m⟩
  let term (p q r : T.K) : ℂ :=
    if p.1 + q.1 + r.1 = 0 then
      Complex.I * kDot q.1 (stretchWitness T p) *
        cDot (stretchWitness T q) (negLaplacianMode T (stretchWitness T) r)
    else 0
  change ∑ p : T.K, ∑ q : T.K, ∑ r : T.K, term p q r = -2
  -- Helper: any term with `p ∉ {P1p, P1m}` vanishes.
  have hp_zero : ∀ p : T.K, p ≠ P1p → p ≠ P1m → ∑ q : T.K, ∑ r : T.K, term p q r = 0 := by
    intro p hp1 hp2
    have hp1' : p.1 ≠ k1p := fun h => hp1 (Subtype.ext h)
    have hp2' : p.1 ≠ k1m := fun h => hp2 (Subtype.ext h)
    refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun r _ => ?_
    dsimp only [term]
    split_ifs
    · by_cases hq : q.1 ∈ witnessK
      · have hq2 : q.1 2 = 0 := by
          simp only [witnessK, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with h | h | h | h | h | h <;> rw [h] <;> rfl
        have hdot : kDot q.1 (stretchWitness T p) = 0 := by
          unfold stretchWitness stretchWitnessVal
          simp only [hp1', hp2', or_self, ↓reduceIte]
          split_ifs <;> simp [kDot, Fin.sum_univ_three, hq2]
        rw [hdot, mul_zero, zero_mul]
      · rw [show stretchWitness T q = 0 from stretchWitnessVal_eq_zero_of_not_mem hq,
          cDot_zero_left, mul_zero]
    · rfl
  -- Collapse outer sum over `p` to `P1p` and `P1m`.
  have hP1ne : P1p ≠ P1m := fun h => witness_distinct_k1p_k1m (congrArg Subtype.val h)
  have houter :
      (∑ p : T.K, ∑ q : T.K, ∑ r : T.K, term p q r) =
      (∑ q : T.K, ∑ r : T.K, term P1p q r) + (∑ q : T.K, ∑ r : T.K, term P1m q r) := by
    rw [← Finset.sum_subset (s₁ := ({P1p, P1m} : Finset T.K)) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hP1ne]
    · intro p _ hp
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      exact hp_zero p hp.1 hp.2
  -- Helper: evaluate `∑ r, term P1p q r` for any `q`.
  have hq_p1p_zero : ∀ q : T.K, q ≠ P2p → q ≠ P3p → ∑ r : T.K, term P1p q r = 0 := by
    intro q hq2p hq3p
    refine Finset.sum_eq_zero fun r _ => ?_
    dsimp only [term]
    split_ifs with hpqr
    · by_cases hqmem : q.1 ∈ witnessK
      · simp only [witnessK, Finset.mem_insert, Finset.mem_singleton] at hqmem
        rcases hqmem with hq | hq | hq | hq | hq | hq
        · rw [show stretchWitness T P1p = ![0, 1, 0] from stretchWitnessVal_k1p, hq]
          simp [kDot, k1p, Fin.sum_univ_three]
        · rw [show stretchWitness T P1p = ![0, 1, 0] from stretchWitnessVal_k1p, hq]
          simp [kDot, k1m, Fin.sum_univ_three]
        · exact absurd (Subtype.ext hq) hq2p
        · have hrnot : r.1 ∉ witnessK := by
            have hr : r.1 = -(k1p + k2m) := eq_neg_of_add_eq_zero_right (by simpa [P1p, hq] using hpqr)
            rw [hr]
            simp only [witnessK, Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq
            · have := congrFun heq 1; norm_num [k1p, k2m] at this
            · have := congrFun heq 1; norm_num [k1p, k2m, k1m] at this
            · have := congrFun heq 0; norm_num [k1p, k2m, k2p] at this
            · have := congrFun heq 0; norm_num [k1p, k2m] at this
            · have := congrFun heq 1; norm_num [k1p, k2m, k3p] at this
            · have := congrFun heq 0; norm_num [k1p, k2m, k3m] at this
          simp [negLaplacianMode, stretchWitness, stretchWitnessVal_eq_zero_of_not_mem hrnot,
            cDot_zero_right]
        · exact absurd (Subtype.ext hq) hq3p
        · have hrnot : r.1 ∉ witnessK := by
            have hr : r.1 = -(k1p + k3m) := eq_neg_of_add_eq_zero_right (by simpa [P1p, hq] using hpqr)
            rw [hr]
            simp only [witnessK, Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq
            · have := congrFun heq 0; norm_num [k1p, k3m] at this
            · have := congrFun heq 0; norm_num [k1p, k3m, k1m] at this
            · have := congrFun heq 0; norm_num [k1p, k3m, k2p] at this
            · have := congrFun heq 0; norm_num [k1p, k3m, k2m] at this
            · have := congrFun heq 0; norm_num [k1p, k3m, k3p] at this
            · have := congrFun heq 0; norm_num [k1p, k3m] at this
          simp [negLaplacianMode, stretchWitness, stretchWitnessVal_eq_zero_of_not_mem hrnot,
            cDot_zero_right]
      · rw [show stretchWitness T q = 0 from stretchWitnessVal_eq_zero_of_not_mem hqmem,
          cDot_zero_left, mul_zero]
    · rfl
  -- Helper: evaluate `∑ r, term P1m q r` for any `q`.
  have hq_p1m_zero : ∀ q : T.K, q ≠ P2m → q ≠ P3m → ∑ r : T.K, term P1m q r = 0 := by
    intro q hq2m hq3m
    refine Finset.sum_eq_zero fun r _ => ?_
    dsimp only [term]
    split_ifs with hpqr
    · by_cases hqmem : q.1 ∈ witnessK
      · simp only [witnessK, Finset.mem_insert, Finset.mem_singleton] at hqmem
        rcases hqmem with hq | hq | hq | hq | hq | hq
        · rw [show stretchWitness T P1m = ![0, 1, 0] from stretchWitnessVal_k1m, hq]
          simp [kDot, k1p, Fin.sum_univ_three]
        · rw [show stretchWitness T P1m = ![0, 1, 0] from stretchWitnessVal_k1m, hq]
          simp [kDot, k1m, Fin.sum_univ_three]
        · have hrnot : r.1 ∉ witnessK := by
            have hr : r.1 = -(k1m + k2p) := eq_neg_of_add_eq_zero_right (by simpa [P1m, hq] using hpqr)
            rw [hr]
            simp only [witnessK, Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq
            · have := congrFun heq 1; norm_num [k1m, k2p, k1p] at this
            · have := congrFun heq 0; norm_num [k1m, k2p] at this
            · have := congrFun heq 0; norm_num [k1m, k2p] at this
            · have := congrFun heq 0; norm_num [k1m, k2p, k2m] at this
            · have := congrFun heq 0; norm_num [k1m, k2p, k3p] at this
            · have := congrFun heq 1; norm_num [k1m, k2p, k3m] at this
          simp [negLaplacianMode, stretchWitness, stretchWitnessVal_eq_zero_of_not_mem hrnot,
            cDot_zero_right]
        · exact absurd (Subtype.ext hq) hq2m
        · have hrnot : r.1 ∉ witnessK := by
            have hr : r.1 = -(k1m + k3p) := eq_neg_of_add_eq_zero_right (by simpa [P1m, hq] using hpqr)
            rw [hr]
            simp only [witnessK, Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq
            · have := congrFun heq 0; norm_num [k1m, k3p, k1p] at this
            · have := congrFun heq 0; norm_num [k1m, k3p] at this
            · have := congrFun heq 0; norm_num [k1m, k3p, k2p] at this
            · have := congrFun heq 0; norm_num [k1m, k3p, k2m] at this
            · have := congrFun heq 0; norm_num [k1m, k3p] at this
            · have := congrFun heq 0; norm_num [k1m, k3p, k3m] at this
          simp [negLaplacianMode, stretchWitness, stretchWitnessVal_eq_zero_of_not_mem hrnot,
            cDot_zero_right]
        · exact absurd (Subtype.ext hq) hq3m
      · rw [show stretchWitness T q = 0 from stretchWitnessVal_eq_zero_of_not_mem hqmem,
          cDot_zero_left, mul_zero]
    · rfl
  -- Evaluate the 4 surviving inner sums.
  have h123 : ∑ r : T.K, term P1p P2p r = -2 := by
    rw [Finset.sum_eq_single P3p]
    · have hsum : P1p.1 + P2p.1 + P3p.1 = 0 := by ext j; fin_cases j <;> norm_num [P1p, P2p, P3p, k1p, k2p, k3p]
      dsimp only [term]
      simp only [hsum, ↓reduceIte]
      simp only [stretchWitness, negLaplacianMode, P1p, P2p, P3p, stretchWitnessVal_k1p,
        stretchWitnessVal_k2p, stretchWitnessVal_k3p]
      have hd : kDot k2p ![0, (1 : ℂ), 0] = 1 := by simp [kDot, k2p, Fin.sum_univ_three]
      have hw : waveNormSq k3p = 2 := by simp [waveNormSq, k3p, Fin.sum_univ_three]
      have hc : cDot ![0, 0, (1 : ℂ)] ((2 : ℂ) • ![0, 0, Complex.I]) = 2 * Complex.I := by
        simp [cDot, Fin.sum_univ_three]
      rw [hd, hw, Int.cast_ofNat, hc]
      linear_combination 2 * Complex.I_sq
    · intro r _ hr
      dsimp only [term]
      have hne : P1p.1 + P2p.1 + r.1 ≠ 0 := fun hsum => hr (Subtype.ext (by
        have h1 : r.1 = -(k1p + k2p) := eq_neg_of_add_eq_zero_right hsum
        rw [h1]; ext j; fin_cases j <;> norm_num [P3p, k1p, k2p, k3p]))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h132 : ∑ r : T.K, term P1p P3p r = 1 := by
    rw [Finset.sum_eq_single P2p]
    · have hsum : P1p.1 + P3p.1 + P2p.1 = 0 := by ext j; fin_cases j <;> norm_num [P1p, P2p, P3p, k1p, k2p, k3p]
      dsimp only [term]
      simp only [hsum, ↓reduceIte]
      simp only [stretchWitness, negLaplacianMode, P1p, P2p, P3p, stretchWitnessVal_k1p,
        stretchWitnessVal_k2p, stretchWitnessVal_k3p]
      have hd : kDot k3p ![0, (1 : ℂ), 0] = -1 := by simp [kDot, k3p, Fin.sum_univ_three]
      have hw : waveNormSq k2p = 1 := by simp [waveNormSq, k2p, Fin.sum_univ_three]
      have hc : cDot ![0, 0, Complex.I] ((1 : ℂ) • ![0, 0, (1 : ℂ)]) = Complex.I := by
        simp [cDot, Fin.sum_univ_three]
      rw [hd, hw, Int.cast_one, hc]
      linear_combination -Complex.I_sq
    · intro r _ hr
      dsimp only [term]
      have hne : P1p.1 + P3p.1 + r.1 ≠ 0 := fun hsum => hr (Subtype.ext (by
        have h1 : r.1 = -(k1p + k3p) := eq_neg_of_add_eq_zero_right hsum
        rw [h1]; ext j; fin_cases j <;> norm_num [P2p, k1p, k2p, k3p]))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h123m : ∑ r : T.K, term P1m P2m r = -2 := by
    rw [Finset.sum_eq_single P3m]
    · have hsum : P1m.1 + P2m.1 + P3m.1 = 0 := by ext j; fin_cases j <;> norm_num [P1m, P2m, P3m, k1m, k2m, k3m]
      dsimp only [term]
      simp only [hsum, ↓reduceIte]
      simp only [stretchWitness, negLaplacianMode, P1m, P2m, P3m, stretchWitnessVal_k1m,
        stretchWitnessVal_k2m, stretchWitnessVal_k3m]
      have hd : kDot k2m ![0, (1 : ℂ), 0] = -1 := by simp [kDot, k2m, Fin.sum_univ_three]
      have hw : waveNormSq k3m = 2 := by simp [waveNormSq, k3m, Fin.sum_univ_three]
      have hc : cDot ![0, 0, (1 : ℂ)] ((2 : ℂ) • ![0, 0, -Complex.I]) = -(2 * Complex.I) := by
        simp [cDot, Fin.sum_univ_three]
      rw [hd, hw, Int.cast_ofNat, hc]
      linear_combination 2 * Complex.I_sq
    · intro r _ hr
      dsimp only [term]
      have hne : P1m.1 + P2m.1 + r.1 ≠ 0 := fun hsum => hr (Subtype.ext (by
        have h1 : r.1 = -(k1m + k2m) := eq_neg_of_add_eq_zero_right hsum
        rw [h1]; ext j; fin_cases j <;> norm_num [P3m, k1m, k2m, k3m]))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h132m : ∑ r : T.K, term P1m P3m r = 1 := by
    rw [Finset.sum_eq_single P2m]
    · have hsum : P1m.1 + P3m.1 + P2m.1 = 0 := by ext j; fin_cases j <;> norm_num [P1m, P2m, P3m, k1m, k2m, k3m]
      dsimp only [term]
      simp only [hsum, ↓reduceIte]
      simp only [stretchWitness, negLaplacianMode, P1m, P2m, P3m, stretchWitnessVal_k1m,
        stretchWitnessVal_k2m, stretchWitnessVal_k3m]
      have hd : kDot k3m ![0, (1 : ℂ), 0] = 1 := by simp [kDot, k3m, Fin.sum_univ_three]
      have hw : waveNormSq k2m = 1 := by simp [waveNormSq, k2m, Fin.sum_univ_three]
      have hc : cDot ![0, 0, -Complex.I] ((1 : ℂ) • ![0, 0, (1 : ℂ)]) = -Complex.I := by
        simp [cDot, Fin.sum_univ_three]
      rw [hd, hw, Int.cast_one, hc]
      linear_combination -Complex.I_sq
    · intro r _ hr
      dsimp only [term]
      have hne : P1m.1 + P3m.1 + r.1 ≠ 0 := fun hsum => hr (Subtype.ext (by
        have h1 : r.1 = -(k1m + k3m) := eq_neg_of_add_eq_zero_right hsum
        rw [h1]; ext j; fin_cases j <;> norm_num [P2m, k1m, k2m, k3m]))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsum_p1p : ∑ q : T.K, ∑ r : T.K, term P1p q r = -1 := by
    have hne : P2p ≠ P3p := fun h => witness_distinct_k2p_k3p (congrArg Subtype.val h)
    rw [← Finset.sum_subset (s₁ := ({P2p, P3p} : Finset T.K)) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hne, h123, h132]; ring
    · intro q _ hq
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      exact hq_p1p_zero q hq.1 hq.2
  have hsum_p1m : ∑ q : T.K, ∑ r : T.K, term P1m q r = -1 := by
    have hne : P2m ≠ P3m := fun h => witness_distinct_k2m_k3m (congrArg Subtype.val h)
    rw [← Finset.sum_subset (s₁ := ({P2m, P3m} : Finset T.K)) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hne, h123m, h132m]; ring
    · intro q _ hq
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      exact hq_p1m_zero q hq.1 hq.2
  rw [houter, hsum_p1p, hsum_p1m]
  ring

/-- **Part 2, 3D witness (`stretching_positive_3d`):**
For every 3D Fourier–Galerkin truncation `T` containing the 6-mode triad `Triads.witnessK`
(in particular `Triads.witnessTrunc` and every periodic box `[-N, N]³` for `N ≥ 1`), the
explicit divergence-free real velocity field `stretchWitness T` (with exact rational real
and imaginary mode coefficients in `{0, ±1}`) has strictly positive inviscid enstrophy
production and vortex stretching equal to `2 > 0`.

Scope note: this proves that the 2D enstrophy-monotonicity barrier (`dΩ/dt ≤ 0`) fails once
the third velocity component is present (`d ≥ 3`). It does NOT prove the 3D dissipative
anomaly (`lim inf_{ν → 0⁺} ε_ν > 0`), which remains empirical, nor does it select `d = 3`
over `d ≥ 4`. -/
theorem stretching_positive_3d (T : Truncation) (hsub : witnessK ⊆ T.K) :
    ∃ u : ModeField T,
      IsIncomp T u ∧ IsReal T u ∧
      enstrophyProduction T u = 2 ∧
      vortexStretching T u = 2 ∧
      0 < enstrophyProduction T u ∧
      0 < vortexStretching T u := by
  refine ⟨stretchWitness T, stretchWitness_isIncomp T, stretchWitness_isReal T, ?_, ?_, ?_, ?_⟩
  · unfold enstrophyProduction
    rw [stretchWitness_triForm_negLaplacian T hsub]
    norm_num
  · rw [← enstrophyProduction_eq_vortexStretching T (stretchWitness_isIncomp T) (stretchWitness_isReal T)]
    unfold enstrophyProduction
    rw [stretchWitness_triForm_negLaplacian T hsub]
    norm_num
  · unfold enstrophyProduction
    rw [stretchWitness_triForm_negLaplacian T hsub]
    norm_num
  · rw [← enstrophyProduction_eq_vortexStretching T (stretchWitness_isIncomp T) (stretchWitness_isReal T)]
    unfold enstrophyProduction
    rw [stretchWitness_triForm_negLaplacian T hsub]
    norm_num

/-- **No 3D enstrophy monotonicity:** any differentiable inviscid 3D Galerkin Euler solution
(`ν = 0`) starting at `stretchWitness T` has strictly positive enstrophy derivative `2 > 0`
at `t = 0`, so its enstrophy is not antitone (non-increasing) on `ℝ`. -/
theorem stretching_positive_3d_not_antitone (T : Truncation) (hsub : witnessK ⊆ T.K)
    {u : ℝ → ModeField T} (h0 : u 0 = stretchWitness T)
    (heqn : HasDerivAt u (-navierQuad T (u 0) (u 0)) 0) :
    HasDerivAt (fun s => galerkinEnstrophy T (u s)) 2 0 ∧
    ¬ Antitone (fun s => galerkinEnstrophy T (u s)) := by
  have hvisc0 : viscousTerm T 0 (u 0) = 0 := by
    ext k j; simp [viscousTerm]
  have heqn' : HasDerivAt u (-navierQuad T (u 0) (u 0) + viscousTerm T 0 (u 0)) 0 := by
    simpa [hvisc0] using heqn
  have huI : IsIncomp T (u 0) := by rw [h0]; exact stretchWitness_isIncomp T
  have huR : IsReal T (u 0) := by rw [h0]; exact stretchWitness_isReal T
  have hd := galerkin_enstrophy_hasDerivAt T 0 huI huR heqn'
  have hv : vortexStretching T (u 0) = 2 := by
    rw [h0, ← enstrophyProduction_eq_vortexStretching T (stretchWitness_isIncomp T)
      (stretchWitness_isReal T)]
    unfold enstrophyProduction
    rw [stretchWitness_triForm_negLaplacian T hsub]
    norm_num
  have hd2 : HasDerivAt (fun s => galerkinEnstrophy T (u s)) 2 0 := by
    simpa [hv] using hd
  refine ⟨hd2, fun hanti => ?_⟩
  have hnonpos : deriv (fun s => galerkinEnstrophy T (u s)) 0 ≤ 0 :=
    hanti.deriv_nonpos
  rw [hd2.deriv] at hnonpos
  linarith

end GalerkinStretching

end
end Unification.RecordAnomaly

#print axioms Unification.RecordAnomaly.hsInner_self
#print axioms Unification.RecordAnomaly.hsInner_nonneg
#print axioms Unification.RecordAnomaly.hsInner_comm
#print axioms Unification.RecordAnomaly.hsInner_add_left
#print axioms Unification.RecordAnomaly.hsInner_add_right
#print axioms Unification.RecordAnomaly.hsInner_sub_right
#print axioms Unification.RecordAnomaly.hsInner_smul_left
#print axioms Unification.RecordAnomaly.hsInner_smul_right
#print axioms Unification.RecordAnomaly.hsInner_zero_left
#print axioms Unification.RecordAnomaly.hsInner_zero_right
#print axioms Unification.RecordAnomaly.hsInner_scalar_right
#print axioms Unification.RecordAnomaly.hsInner_scalar_right_of_trace_zero
#print axioms Unification.RecordAnomaly.hsInner_scalar_left_of_trace_zero
#print axioms Unification.RecordAnomaly.traceFree_trace
#print axioms Unification.RecordAnomaly.traceFree_one
#print axioms Unification.RecordAnomaly.traceFree_conjTranspose
#print axioms Unification.RecordAnomaly.enstrophy_eq_traceFree_add_scalar
#print axioms Unification.RecordAnomaly.trace_eq_zero_of_selfAdj_one
#print axioms Unification.RecordAnomaly.hasDerivAt_pow_matrix
#print axioms Unification.RecordAnomaly.trace_powDeriv_mul_pow
#print axioms Unification.RecordAnomaly.hasDerivAt_trace_pow_succ
#print axioms Unification.RecordAnomaly.trace_pow_mul_commutator
#print axioms Unification.RecordAnomaly.euler_casimir_deriv_zero
#print axioms Unification.RecordAnomaly.euler_enstrophy_deriv_zero
#print axioms Unification.RecordAnomaly.euler_energy_deriv_zero
#print axioms Unification.RecordAnomaly.zeitlinEnergy_hasDerivAt
#print axioms Unification.RecordAnomaly.ViscousZeitlin.Δ_trace_zero
#print axioms Unification.RecordAnomaly.ViscousZeitlin.trace_conserved
#print axioms Unification.RecordAnomaly.ViscousZeitlin.trace_zero_all
#print axioms Unification.RecordAnomaly.ViscousZeitlin.casimir_hasDerivAt
#print axioms Unification.RecordAnomaly.ViscousZeitlin.trace_sq_hasDerivAt
#print axioms Unification.RecordAnomaly.ViscousZeitlin.neg_trace_sq_re_hasDerivAt
#print axioms Unification.RecordAnomaly.ViscousZeitlin.hermitian_trace_sq_hasDerivAt
#print axioms Unification.RecordAnomaly.ViscousZeitlin.omega_hasDerivAt
#print axioms Unification.RecordAnomaly.ViscousZeitlin.omega_antitone
#print axioms Unification.RecordAnomaly.ViscousZeitlin.omega_le_initial
#print axioms Unification.RecordAnomaly.ViscousZeitlin.energy_hasDerivAt
#print axioms Unification.RecordAnomaly.ViscousZeitlin.hsInner_inv_laplacian_mod_scalar
#print axioms Unification.RecordAnomaly.ViscousZeitlin.hsInner_inv_laplacian_of_trace_zero
#print axioms Unification.RecordAnomaly.ViscousZeitlin.energy_hasDerivAt_trace_zero
#print axioms Unification.RecordAnomaly.ViscousZeitlin.hsInner_inv_laplacian_of_inv_one
#print axioms Unification.RecordAnomaly.ViscousZeitlin.inviscid_conservation
#print axioms Unification.RecordAnomaly.ViscousZeitlin.dissipationRate_le_of_trace_zero
#print axioms Unification.RecordAnomaly.ViscousZeitlin.dissipationRate_le_of_inv_one
#print axioms Unification.RecordAnomaly.zeitlin_no_dissipative_anomaly
#print axioms Unification.RecordAnomaly.zeitlin_dissipation_tendsto_zero
#print axioms Unification.RecordAnomaly.mem_traceZeroSubmodule
#print axioms Unification.RecordAnomaly.pseudoInv_trace
#print axioms Unification.RecordAnomaly.laplacian_pseudoInv
#print axioms Unification.RecordAnomaly.pseudoInv_laplacian
#print axioms Unification.RecordAnomaly.pseudoInv_mod_scalars
#print axioms Unification.RecordAnomaly.pseudoInv_one
#print axioms Unification.RecordAnomaly.pseudoInv_selfAdj
#print axioms Unification.RecordAnomaly.pseudoInv_conjTranspose
#print axioms Unification.RecordAnomaly.doubleCommTorus_selfAdj_posSemidef
#print axioms Unification.RecordAnomaly.doubleCommTorus_no_dissipative_anomaly
#print axioms Unification.RecordAnomaly.cDot_kVec
#print axioms Unification.RecordAnomaly.cDot_kVec_self
#print axioms Unification.RecordAnomaly.cross3_add_right
#print axioms Unification.RecordAnomaly.cross3_add_left
#print axioms Unification.RecordAnomaly.cross3_smul_right
#print axioms Unification.RecordAnomaly.cross3_smul_left
#print axioms Unification.RecordAnomaly.cross3_zero_right
#print axioms Unification.RecordAnomaly.cross3_self
#print axioms Unification.RecordAnomaly.cross3_sum_right
#print axioms Unification.RecordAnomaly.cDot_cross3_self_left
#print axioms Unification.RecordAnomaly.cDot_cross3_cross3
#print axioms Unification.RecordAnomaly.cross3_cross3_left
#print axioms Unification.RecordAnomaly.cross3_cross3_right
#print axioms Unification.RecordAnomaly.vecConj_cross3_kVec
#print axioms Unification.RecordAnomaly.cross3_leray
#print axioms Unification.RecordAnomaly.vorticity_isIncomp
#print axioms Unification.RecordAnomaly.vorticity_isReal
#print axioms Unification.RecordAnomaly.vorticity_modeNormSq
#print axioms Unification.RecordAnomaly.galerkinEnstrophy_eq_vorticity_sum
#print axioms Unification.RecordAnomaly.negLaplacianMode_isIncomp
#print axioms Unification.RecordAnomaly.negLaplacianMode_isReal
#print axioms Unification.RecordAnomaly.curl_navierQuad_eq
#print axioms Unification.RecordAnomaly.enstrophyProduction_eq_vortexStretching
#print axioms Unification.RecordAnomaly.modeNormSq_hasDerivAt
#print axioms Unification.RecordAnomaly.galerkin_enstrophy_hasDerivAt
#print axioms Unification.RecordAnomaly.isPlanar2D_of_2DTruncation
#print axioms Unification.RecordAnomaly.stretching_zero_2d
#print axioms Unification.RecordAnomaly.galerkin_2d_enstrophy_antitone
#print axioms Unification.RecordAnomaly.stretchWitnessVal_k1p
#print axioms Unification.RecordAnomaly.stretchWitnessVal_k1m
#print axioms Unification.RecordAnomaly.stretchWitnessVal_k2p
#print axioms Unification.RecordAnomaly.stretchWitnessVal_k2m
#print axioms Unification.RecordAnomaly.stretchWitnessVal_k3p
#print axioms Unification.RecordAnomaly.stretchWitnessVal_k3m
#print axioms Unification.RecordAnomaly.stretchWitnessVal_eq_zero_of_not_mem
#print axioms Unification.RecordAnomaly.stretchWitness_isIncomp
#print axioms Unification.RecordAnomaly.stretchWitness_isReal
#print axioms Unification.RecordAnomaly.stretchWitness_triForm_negLaplacian
#print axioms Unification.RecordAnomaly.stretching_positive_3d
#print axioms Unification.RecordAnomaly.stretching_positive_3d_not_antitone
