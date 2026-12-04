import Unification.RecordAnomaly
import Mathlib.Algebra.Lie.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Casimir Norms and Vanishing Dissipation in Geometric Hydrodynamics

This module abstracts the vanishing-dissipation argument of `Unification.RecordAnomaly` to
finite-dimensional Euler–Arnold hydrodynamics (Arnold 1966; Arnold–Khesin 1998, 2021) and
establishes its contrapositive and non-compact semidirect-product counterparts:

1. **Compact-type Lie algebras forbid a dissipative anomaly (`casimir_norm_dissipates`,
   `compactType_no_dissipative_anomaly`):**
   Let `g` be a finite-dimensional real Lie algebra carrying a positive-definite ad-invariant
   inner product (`AdInvariantInner`: `⟪⁅x, y⁆, z⟫ + ⟪y, ⁅x, z⁆⟫ = 0`), with viscous
   Euler–Arnold dynamics `dW/dt = ⁅ψ(W), W⁆ - ν Δ W`, where `Δ ≥ 0` is self-adjoint, `ν ≥ 0`,
   and `ψ` is a linear stream/inverse map (`EulerArnoldInverse`: `ψ` self-adjoint and
   `0 ≤ ⟪ψ x, Δ x⟫ ≤ ‖x‖²`).
   - By ad-invariance alone, `⟪W, ⁅ψ(W), W⁆⟫ = 0` (`inner_bracket_self_right`) and
     `⟪ψ(W), ⁅ψ(W), W⁆⟫ = 0` (`inner_bracket_self_left`).
   - Consequently (`casimir_norm_dissipates`), the Casimir norm `‖W‖²` obeys
     `d‖W‖²/dt = -2 ν ⟪W, Δ W⟫ ≤ 0`, so `‖W(t)‖² ≤ ‖W(0)‖²` for `t ≥ 0`.
   - Integrating over `[0, T]` (`T ≥ 0`) yields the exact Casimir (palinstrophy) dissipation
     identity `ν ∫_0^T ⟪W, Δ W⟫ = (‖W(0)‖² - ‖W(T)‖²) / 2 ≤ ‖W(0)‖² / 2`, uniformly in
     `dim g`, while kinetic energy `E(W) = ½ ⟪W, ψ(W)⟫` has dissipation rate
     `ε(t) = ν ⟪ψ(W), Δ W⟫` satisfying `0 ≤ ε(t) ≤ ν ‖W(0)‖²` and time-integrated energy
     dissipation `0 ≤ ∫_0^T ε(s) ds ≤ ν T ‖W(0)‖²`, both tending to `0` as `ν → 0` at fixed
     initial Casimir norm uniformly in `dim g` (`compactType_no_dissipative_anomaly`).
   - **Zeitlin `su(N)` / `u(N)` instantiation:** equipping `SpecialUnitaryLie N` (`su(N)`) and
     `UnitaryLie N` (`u(N)`) with the Frobenius inner product `hsInner` yields compact-type
     real Lie algebras, from which `RecordAnomaly.zeitlin_no_dissipative_anomaly` and the
     double-commutator torus corollary follow directly (`zeitlin_headline_from_compactType`,
     `doubleCommTorus_from_compactType`).

2. **Contrapositive bridge (`anomaly_needs_noncompact_closure`):**
   Any family of finite-dimensional viscous Euler–Arnold closures of compact type with uniformly
   bounded initial Casimir norm carries zero limiting energy dissipation as `ν → 0`. By
   contraposition, any structure-preserving discretisation family exhibiting a dissipative
   anomaly cannot be of compact type (`∃ a, ¬ AdInvariantInner (g a)`, and eventually every
   closure along the limit under a positive `liminf` floor). No claim is made here that 3D
   Navier–Stokes actually has an anomaly; that remains the empirical zeroth law.

3. **Non-compact semidirect-product models (`Se3Lie`, `AbelianSemidirect`, `ModinPrestonLie`):**
   - For any semidirect product `L ⋉ V_ab` of a Lie algebra `L` acting non-trivially on an
     abelian ideal `V`, every ad-invariant bilinear form vanishes on `(0, ⁅x, v⁆) ≠ 0`, so no
     positive-definite ad-invariant form exists (`semidirect_no_posDef_adInvariant`).
   - On `se(3) = so(3) ⋉ ℝ³` (`Se3Lie`), every symmetric ad-invariant bilinear form has the
     two-parameter form `α (ω₁ · ω₂) + β (ω₁ · b₂ + b₁ · ω₂)` (`se3_adInvariant_symm_eq`),
     reducing to a multiple of the indefinite helicity pairing when `Φ|_{so(3)} = 0`; none is
     positive-definite, and an explicit global inviscid trajectory `x(t) = ((1,0,0), (0,0,t))`
     conserves energy and helicity while `‖x(t)‖² = 1 + t² → +∞` (`se3_unbounded_trajectory`).
   - On Modin–Preston's axisymmetric `S³` matrix algebra `su(N) ⋉ u(N)_ab` (`ModinPrestonLie N`),
     the cross Casimir `⟪W, B⟫` is ad-invariant (`mpCrossForm_adInvariant`) and strictly
     indefinite for `N ≥ 2` (`mpCrossCasimir_indefinite`), the Frobenius norm `‖W‖² + ‖B‖²`
     fails ad-invariance via swirl stretching (`mpFrobenius_not_adInvariant`), and no
     positive-definite ad-invariant bilinear form exists for `N ≥ 2`
     (`modinPreston_no_posDef_adInvariant`).
-/

namespace Unification.CasimirNoAnomaly

open Matrix Filter Set Finset MeasureTheory Unification.RecordAnomaly
open scoped Topology Matrix BigOperators Matrix.Norms.L2Operator

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u v

/-! ## Part 1: Compact-Type Real Lie Algebras and Viscous Euler–Arnold Dynamics -/

section CompactType

/-- Diamond-free `Prop` mixin asserting that `[·, ·]` makes a real vector space `g` into a real
Lie algebra (avoiding the `NormedAddCommGroup` vs `LieRing` `AddCommGroup` diamond on abstract
normed spaces; every `[LieRing L] [LieAlgebra ℝ L]` satisfies this automatically). -/
class IsRealLieAlgebra (g : Type*) [AddCommGroup g] [Module ℝ g] [Bracket g g] : Prop where
  add_lie : ∀ x y z : g, ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆
  lie_add : ∀ x y z : g, ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆
  lie_self : ∀ x : g, ⁅x, x⁆ = 0
  leibniz_lie : ∀ x y z : g, ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆
  smul_lie : ∀ (r : ℝ) (x y : g), ⁅r • x, y⁆ = r • ⁅x, y⁆
  lie_smul : ∀ (r : ℝ) (x y : g), ⁅x, r • y⁆ = r • ⁅x, y⁆

/-- Every Mathlib `LieAlgebra ℝ L` automatically satisfies `IsRealLieAlgebra L`. -/
instance instIsRealLieAlgebraOfLieAlgebra {L : Type*} [LieRing L] [LieAlgebra ℝ L] :
    IsRealLieAlgebra L where
  add_lie := _root_.add_lie
  lie_add := _root_.lie_add
  lie_self := _root_.lie_self
  leibniz_lie := _root_.leibniz_lie
  smul_lie := _root_.smul_lie
  lie_smul := _root_.lie_smul

/-- Skew-symmetry `⁅x, y⁆ = -⁅y, x⁆` in any `IsRealLieAlgebra`. -/
theorem IsRealLieAlgebra.lie_skew {g : Type*} [AddCommGroup g] [Module ℝ g] [Bracket g g]
    [IsRealLieAlgebra g] (x y : g) :
    ⁅x, y⁆ = -⁅y, x⁆ := by
  have h : ⁅x + y, x + y⁆ = 0 := IsRealLieAlgebra.lie_self (x + y)
  rw [IsRealLieAlgebra.add_lie, IsRealLieAlgebra.lie_add, IsRealLieAlgebra.lie_add,
    IsRealLieAlgebra.lie_self, IsRealLieAlgebra.lie_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Jacobi identity `⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆ = 0` in any `IsRealLieAlgebra`. -/
theorem IsRealLieAlgebra.lie_jacobi {g : Type*} [AddCommGroup g] [Module ℝ g] [Bracket g g]
    [IsRealLieAlgebra g] (x y z : g) :
    ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆ = 0 := by
  have hleib := IsRealLieAlgebra.leibniz_lie x y z
  have h1 : ⁅y, ⁅z, x⁆⁆ = -⁅y, ⁅x, z⁆⁆ := by
    have hs : ⁅z, x⁆ = (-1 : ℝ) • ⁅x, z⁆ := by
      rw [IsRealLieAlgebra.lie_skew z x, neg_one_smul]
    rw [hs, IsRealLieAlgebra.lie_smul, neg_one_smul]
  have h2 : ⁅z, ⁅x, y⁆⁆ = -⁅⁅x, y⁆, z⁆ := IsRealLieAlgebra.lie_skew z ⁅x, y⁆
  rw [hleib, h1, h2]
  abel

/-- A real inner-product space carrying a bracket is of *compact type* (ad-invariant) when
every adjoint map `y ↦ ⁅x, y⁆` is skew-adjoint for the inner product:
`⟪⁅x, y⁆, z⟫ + ⟪y, ⁅x, z⁆⟫ = 0`. -/
class AdInvariantInner (g : Type*) [NormedAddCommGroup g] [InnerProductSpace ℝ g]
    [Bracket g g] : Prop where
  ad_invariant : ∀ x y z : g, inner ℝ ⁅x, y⁆ z + inner ℝ y ⁅x, z⁆ = 0

/-- Equivalent skew-symmetry form `⟪⁅x, y⁆, z⟫ = -⟪y, ⁅x, z⁆⟫` of ad-invariance. -/
theorem ad_invariant_eq_neg {g : Type*} [NormedAddCommGroup g] [InnerProductSpace ℝ g]
    [Bracket g g] [AdInvariantInner g] (x y z : g) :
    inner ℝ ⁅x, y⁆ z = -inner ℝ y ⁅x, z⁆ :=
  eq_neg_of_add_eq_zero_left (AdInvariantInner.ad_invariant x y z)

/-- **Bracket orthogonality to state (from ad-invariance alone):**
`⟪w, ⁅x, w⁆⟫ = 0` for every `x, w : g`. -/
theorem inner_bracket_self_right {g : Type*} [NormedAddCommGroup g] [InnerProductSpace ℝ g]
    [Bracket g g] [AdInvariantInner g] (x w : g) :
    inner ℝ w ⁅x, w⁆ = 0 := by
  have h := AdInvariantInner.ad_invariant x w w
  rw [real_inner_comm w ⁅x, w⁆, ← two_mul] at h
  exact (mul_eq_zero.mp h).resolve_left two_ne_zero

/-- **Bracket orthogonality to stream generator:** in any compact-type real Lie algebra,
`⟪x, ⁅x, w⁆⟫ = 0` for every `x, w : g` (`⁅x, x⁆ = 0` plus ad-invariance). -/
theorem inner_bracket_self_left {g : Type*} [NormedAddCommGroup g] [InnerProductSpace ℝ g]
    [Bracket g g] [IsRealLieAlgebra g] [AdInvariantInner g] (x w : g) :
    inner ℝ x ⁅x, w⁆ = 0 := by
  have h := AdInvariantInner.ad_invariant x x w
  rw [IsRealLieAlgebra.lie_self] at h
  simpa using h

/-- Raw Casimir-norm dissipation identity along `dW/dt = ⁅ψ(W), W⁆ - ν Δ W` for an arbitrary
(not necessarily linear) stream map `ψ : g → g`: ad-invariance alone kills the bracket term. -/
theorem casimir_norm_dissipates_raw {g : Type*} [NormedAddCommGroup g] [InnerProductSpace ℝ g]
    [Bracket g g] [AdInvariantInner g]
    {Δ : g → g} (hΔ_pos : ∀ x, 0 ≤ inner ℝ x (Δ x))
    (ψ : g → g) {ν : ℝ} (hν : 0 ≤ ν) {W : ℝ → g}
    (heqn : ∀ t, HasDerivAt W (⁅ψ (W t), W t⁆ - ν • Δ (W t)) t) :
    (∀ t, HasDerivAt (fun s => ‖W s‖ ^ 2) (-2 * ν * inner ℝ (W t) (Δ (W t))) t) ∧
    (∀ t, -2 * ν * inner ℝ (W t) (Δ (W t)) ≤ 0) ∧
    Antitone (fun s => ‖W s‖ ^ 2) := by
  have hderiv : ∀ t, HasDerivAt (fun s => ‖W s‖ ^ 2) (-2 * ν * inner ℝ (W t) (Δ (W t))) t := by
    intro t
    have h := (heqn t).norm_sq
    convert h using 1
    rw [inner_sub_right, inner_bracket_self_right, zero_sub, real_inner_smul_right]
    ring
  have hnonpos : ∀ t, -2 * ν * inner ℝ (W t) (Δ (W t)) ≤ 0 := by
    intro t
    have h1 : 0 ≤ 2 * ν * inner ℝ (W t) (Δ (W t)) :=
      mul_nonneg (mul_nonneg (by norm_num) hν) (hΔ_pos (W t))
    linarith
  exact ⟨hderiv, hnonpos, antitone_of_hasDerivAt_nonpos hderiv hnonpos⟩

/-- Hypothesis structure for a dissipative operator `Δ` and linear stream/inverse map `ψ`
on a real inner-product space `g`:
- `Δ` is self-adjoint and positive semidefinite;
- `ψ` is self-adjoint;
- `0 ≤ ⟪ψ x, Δ x⟫ ≤ ‖x‖²` (capturing both an exact inverse `ψ(Δ x) = x` and an orthogonal
  pseudoinverse modulo `ker Δ`). -/
structure EulerArnoldInverse (g : Type*) [NormedAddCommGroup g] [InnerProductSpace ℝ g]
    (Δ ψ : g →ₗ[ℝ] g) : Prop where
  Δ_selfAdj : ∀ x y : g, inner ℝ (Δ x) y = inner ℝ x (Δ y)
  Δ_posSemidef : ∀ x : g, 0 ≤ inner ℝ x (Δ x)
  ψ_selfAdj : ∀ x y : g, inner ℝ (ψ x) y = inner ℝ x (ψ y)
  inv_nonneg : ∀ x : g, 0 ≤ inner ℝ (ψ x) (Δ x)
  inv_le_norm_sq : ∀ x : g, inner ℝ (ψ x) (Δ x) ≤ ‖x‖ ^ 2

/-- Any self-adjoint left inverse `ψ (Δ x) = x` of a self-adjoint `Δ ≥ 0` satisfies
`EulerArnoldInverse g Δ ψ` with `⟪ψ x, Δ x⟫ = ‖x‖²`. -/
theorem EulerArnoldInverse.of_leftInverse {g : Type*} [NormedAddCommGroup g]
    [InnerProductSpace ℝ g] {Δ ψ : g →ₗ[ℝ] g}
    (hΔ_sa : ∀ x y, inner ℝ (Δ x) y = inner ℝ x (Δ y))
    (hΔ_pos : ∀ x, 0 ≤ inner ℝ x (Δ x))
    (hψ_sa : ∀ x y, inner ℝ (ψ x) y = inner ℝ x (ψ y))
    (hleft : ∀ x, ψ (Δ x) = x) :
    EulerArnoldInverse g Δ ψ where
  Δ_selfAdj := hΔ_sa
  Δ_posSemidef := hΔ_pos
  ψ_selfAdj := hψ_sa
  inv_nonneg x := by
    rw [hψ_sa, hleft, real_inner_self_eq_norm_sq]
    exact sq_nonneg ‖x‖
  inv_le_norm_sq x := by
    rw [hψ_sa, hleft, real_inner_self_eq_norm_sq]

/-- Any self-adjoint pseudoinverse whose composition `P x = ψ (Δ x)` is orthogonal to its
residual `x - P x` satisfies `EulerArnoldInverse g Δ ψ` with `⟪ψ x, Δ x⟫ = ‖P x‖² ≤ ‖x‖²`. -/
theorem EulerArnoldInverse.of_orthogonalProj {g : Type*} [NormedAddCommGroup g]
    [InnerProductSpace ℝ g] {Δ ψ : g →ₗ[ℝ] g}
    (hΔ_sa : ∀ x y, inner ℝ (Δ x) y = inner ℝ x (Δ y))
    (hΔ_pos : ∀ x, 0 ≤ inner ℝ x (Δ x))
    (hψ_sa : ∀ x y, inner ℝ (ψ x) y = inner ℝ x (ψ y))
    (horth : ∀ x, inner ℝ (ψ (Δ x)) (x - ψ (Δ x)) = 0) :
    EulerArnoldInverse g Δ ψ := by
  have hpair : ∀ x : g, inner ℝ (ψ x) (Δ x) = ‖ψ (Δ x)‖ ^ 2 := by
    intro x
    set p : g := ψ (Δ x)
    set q : g := x - p
    have hx : x = p + q := (add_sub_cancel _ _).symm
    have hqp : inner ℝ q p = 0 := by rw [real_inner_comm]; exact horth x
    rw [hψ_sa x (Δ x)]
    change inner ℝ x p = ‖p‖ ^ 2
    rw [hx, inner_add_left, hqp, add_zero, real_inner_self_eq_norm_sq]
  have hpyth : ∀ x : g, ‖x‖ ^ 2 = ‖ψ (Δ x)‖ ^ 2 + ‖x - ψ (Δ x)‖ ^ 2 := by
    intro x
    set p : g := ψ (Δ x)
    set q : g := x - p
    have hx : x = p + q := (add_sub_cancel _ _).symm
    have hpq : inner ℝ p q = 0 := horth x
    have hqp : inner ℝ q p = 0 := by rw [real_inner_comm]; exact hpq
    rw [← real_inner_self_eq_norm_sq x]
    change inner ℝ x x = ‖p‖ ^ 2 + ‖q‖ ^ 2
    rw [hx, inner_add_left, inner_add_right, inner_add_right, hpq, hqp,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  exact
    { Δ_selfAdj := hΔ_sa
      Δ_posSemidef := hΔ_pos
      ψ_selfAdj := hψ_sa
      inv_nonneg := fun x => by rw [hpair]; exact sq_nonneg _
      inv_le_norm_sq := fun x => by rw [hpair, hpyth x]; linarith [sq_nonneg ‖x - ψ (Δ x)‖] }

/-- A viscous Euler–Arnold trajectory `dW/dt = ⁅ψ(W), W⁆ - ν Δ W` on a real Lie algebra `g`
equipped with an inner product (`AdInvariantInner` is NOT assumed in the structure so that
both compact and non-compact closures share the same interface). -/
structure ViscousEulerArnold (g : Type*) [NormedAddCommGroup g] [InnerProductSpace ℝ g]
    [Bracket g g] [IsRealLieAlgebra g] where
  /-- Viscous dissipation operator `Δ ≥ 0`. -/
  Δ : g →ₗ[ℝ] g
  /-- Linear stream / inverse operator `ψ`. -/
  ψ : g →ₗ[ℝ] g
  /-- Self-adjointness, positivity, and inverse-contraction hypotheses on `(Δ, ψ)`. -/
  ops : EulerArnoldInverse g Δ ψ
  /-- Kinematic viscosity `ν ≥ 0`. -/
  ν : ℝ
  /-- Non-negativity of viscosity. -/
  hν : 0 ≤ ν
  /-- State / vorticity trajectory `W(t)`. -/
  W : ℝ → g
  /-- Viscous Euler–Arnold equation `dW/dt = ⁅ψ(W), W⁆ - ν Δ W`. -/
  eqn : ∀ t, HasDerivAt W (⁅ψ (W t), W t⁆ - ν • Δ (W t)) t

namespace ViscousEulerArnold

variable {g : Type*} [NormedAddCommGroup g] [InnerProductSpace ℝ g]
  [Bracket g g] [IsRealLieAlgebra g]
variable (S : ViscousEulerArnold g)

/-- Squared Casimir / enstrophy norm `‖W(t)‖²`. -/
def casimirNormSq (t : ℝ) : ℝ := ‖S.W t‖ ^ 2

/-- Kinetic energy `E(t) = ½ ⟪W(t), ψ(W(t))⟫`. -/
def energy (t : ℝ) : ℝ := (1 / 2 : ℝ) * inner ℝ (S.W t) (S.ψ (S.W t))

/-- Instantaneous kinetic energy dissipation rate `ε(t) = ν ⟪ψ(W(t)), Δ(W(t))⟫`. -/
def dissipationRate (t : ℝ) : ℝ := S.ν * inner ℝ (S.ψ (S.W t)) (S.Δ (S.W t))

/-- Continuity of the differentiable trajectory `S.W`. -/
theorem continuous_W : Continuous S.W :=
  continuous_iff_continuousAt.mpr fun t => (S.eqn t).continuousAt

/-- **Goal 1(a) — `casimir_norm_dissipates`:**
On a compact-type Lie algebra (`AdInvariantInner g`), the bracket term `⁅ψ(W), W⁆` drops out of
`d‖W‖²/dt` by ad-invariance alone, leaving `d‖W‖²/dt = -2 ν ⟪W, Δ W⟫ ≤ 0` and making `‖W(t)‖²`
non-increasing in time. -/
theorem casimir_norm_dissipates [AdInvariantInner g] :
    (∀ t, HasDerivAt (fun s => ‖S.W s‖ ^ 2) (-2 * S.ν * inner ℝ (S.W t) (S.Δ (S.W t))) t) ∧
    (∀ t, -2 * S.ν * inner ℝ (S.W t) (S.Δ (S.W t)) ≤ 0) ∧
    Antitone (fun s => ‖S.W s‖ ^ 2) :=
  casimir_norm_dissipates_raw S.ops.Δ_posSemidef S.ψ S.hν S.eqn

/-- For all `t ≥ 0`, `‖W(t)‖² ≤ ‖W(0)‖²` under `AdInvariantInner g`. -/
theorem norm_sq_le_initial [AdInvariantInner g] {t : ℝ} (ht : 0 ≤ t) :
    ‖S.W t‖ ^ 2 ≤ ‖S.W 0‖ ^ 2 :=
  S.casimir_norm_dissipates.2.2 ht

/-- Inviscid (`ν = 0`) conservation of the Casimir norm `‖W(t)‖²` on compact-type `g`. -/
theorem inviscid_casimir_conserved [AdInvariantInner g] (hν0 : S.ν = 0) (s t : ℝ) :
    ‖S.W s‖ ^ 2 = ‖S.W t‖ ^ 2 := by
  refine Unification.Correspondence.const_of_hasDerivAt_zero (f := fun r => ‖S.W r‖ ^ 2)
    (fun r => ?_) s t
  simpa [hν0] using S.casimir_norm_dissipates.1 r

/-- Exact kinetic energy balance `dE/dt = -ε(t)` on a finite-dimensional compact-type Lie
algebra (`⟪ψ(W), ⁅ψ(W), W⁆⟫ = 0` by ad-invariance). -/
theorem energy_hasDerivAt [FiniteDimensional ℝ g] [AdInvariantInner g] (t : ℝ) :
    HasDerivAt S.energy (-S.dissipationRate t) t := by
  let ψCLM : g →L[ℝ] g := S.ψ.toContinuousLinearMap
  have hψW : HasDerivAt (fun s => S.ψ (S.W s))
      (S.ψ (⁅S.ψ (S.W t), S.W t⁆ - S.ν • S.Δ (S.W t))) t :=
    (ψCLM.hasFDerivAt (x := S.W t)).comp_hasDerivAt t (S.eqn t)
  have hinner : HasDerivAt S.energy
      ((1 / 2 : ℝ) * (inner ℝ (S.W t) (S.ψ (⁅S.ψ (S.W t), S.W t⁆ - S.ν • S.Δ (S.W t))) +
        inner ℝ (⁅S.ψ (S.W t), S.W t⁆ - S.ν • S.Δ (S.W t)) (S.ψ (S.W t)))) t :=
    ((S.eqn t).inner ℝ hψW).const_mul (1 / 2 : ℝ)
  convert hinner using 1
  set W' : g := ⁅S.ψ (S.W t), S.W t⁆ - S.ν • S.Δ (S.W t)
  have hsym : (1 / 2 : ℝ) * (inner ℝ (S.W t) (S.ψ W') + inner ℝ W' (S.ψ (S.W t))) =
      inner ℝ (S.ψ (S.W t)) W' := by
    rw [← S.ops.ψ_selfAdj (S.W t) W', real_inner_comm W' (S.ψ (S.W t))]
    ring
  rw [hsym]
  dsimp [W', dissipationRate]
  rw [inner_sub_right, inner_bracket_self_left, zero_sub, real_inner_smul_right]

/-- Inviscid (`ν = 0`) conservation of kinetic energy `E(t)` on finite-dimensional compact-type `g`. -/
theorem inviscid_energy_conserved [FiniteDimensional ℝ g] [AdInvariantInner g]
    (hν0 : S.ν = 0) (s t : ℝ) :
    S.energy s = S.energy t := by
  refine Unification.Correspondence.const_of_hasDerivAt_zero (f := S.energy) (fun r => ?_) s t
  simpa [dissipationRate, hν0] using S.energy_hasDerivAt r

/-- Pointwise energy dissipation bound `0 ≤ ε(t) ≤ ν ‖W(0)‖²` for `t ≥ 0` on compact-type `g`. -/
theorem dissipationRate_le_initial [AdInvariantInner g] {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ S.dissipationRate t ∧ S.dissipationRate t ≤ S.ν * ‖S.W 0‖ ^ 2 := by
  unfold dissipationRate
  refine ⟨mul_nonneg S.hν (S.ops.inv_nonneg (S.W t)), ?_⟩
  exact (mul_le_mul_of_nonneg_left (S.ops.inv_le_norm_sq (S.W t)) S.hν).trans
    (mul_le_mul_of_nonneg_left (S.norm_sq_le_initial ht) S.hν)

/-- Continuity of `s ↦ ⟪W(s), Δ(W(s))⟫` on finite-dimensional `g`. -/
theorem continuous_inner_laplacian [FiniteDimensional ℝ g] :
    Continuous (fun s => inner ℝ (S.W s) (S.Δ (S.W s))) :=
  S.continuous_W.inner (S.Δ.toContinuousLinearMap.continuous.comp S.continuous_W)

/-- Continuity of `S.dissipationRate` on finite-dimensional `g`. -/
theorem continuous_dissipationRate [FiniteDimensional ℝ g] :
    Continuous S.dissipationRate :=
  continuous_const.mul
    ((S.ψ.toContinuousLinearMap.continuous.comp S.continuous_W).inner
      (S.Δ.toContinuousLinearMap.continuous.comp S.continuous_W))

/-- Exact time-integrated Casimir dissipation identity on `[0, T]`:
`ν ∫_0^T ⟪W(s), Δ(W(s))⟫ ds = (‖W(0)‖² - ‖W(T)‖²) / 2`. -/
theorem casimir_integrated_eq [FiniteDimensional ℝ g] [AdInvariantInner g] (T : ℝ) :
    S.ν * (∫ s in (0 : ℝ)..T, inner ℝ (S.W s) (S.Δ (S.W s))) =
      (‖S.W 0‖ ^ 2 - ‖S.W T‖ ^ 2) / 2 := by
  have hint : IntervalIntegrable
      (fun s => (-2 * S.ν) * inner ℝ (S.W s) (S.Δ (S.W s))) volume 0 T :=
    (continuous_const.mul S.continuous_inner_laplacian).intervalIntegrable 0 T
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => S.casimir_norm_dissipates.1 s) hint
  rw [intervalIntegral.integral_const_mul] at hftc
  linarith

/-- Uniform time-integrated Casimir (palinstrophy) dissipation bound for `T ≥ 0`:
`0 ≤ ν ∫_0^T ⟪W(s), Δ(W(s))⟫ ds ≤ ‖W(0)‖² / 2`, independent of `dim g`, `T`, and `‖Δ‖`. -/
theorem casimir_integrated_le [FiniteDimensional ℝ g] [AdInvariantInner g]
    {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ S.ν * (∫ s in (0 : ℝ)..T, inner ℝ (S.W s) (S.Δ (S.W s))) ∧
    S.ν * (∫ s in (0 : ℝ)..T, inner ℝ (S.W s) (S.Δ (S.W s))) ≤ ‖S.W 0‖ ^ 2 / 2 := by
  refine ⟨?_, ?_⟩
  · exact mul_nonneg S.hν
      (intervalIntegral.integral_nonneg hT fun s _ => S.ops.Δ_posSemidef (S.W s))
  · rw [S.casimir_integrated_eq T]
    linarith [sq_nonneg ‖S.W T‖]

/-- Under an operator spectral bound `⟪x, Δ x⟫ ≤ Λ ‖x‖²` (holding on any fixed finite closure
with `Λ = ‖Δ‖`), the time-integrated Casimir dissipation also satisfies
`ν ∫_0^T ⟪W, Δ W⟫ ≤ ν Λ T ‖W(0)‖²`, hence vanishes as `ν → 0` at fixed `Λ`. -/
theorem casimir_integrated_le_of_opBound [FiniteDimensional ℝ g] [AdInvariantInner g]
    {Λ T : ℝ} (hΛ : 0 ≤ Λ) (hop : ∀ x : g, inner ℝ x (S.Δ x) ≤ Λ * ‖x‖ ^ 2) (hT : 0 ≤ T) :
    S.ν * (∫ s in (0 : ℝ)..T, inner ℝ (S.W s) (S.Δ (S.W s))) ≤
      S.ν * Λ * T * ‖S.W 0‖ ^ 2 := by
  have hint : IntervalIntegrable (fun s => inner ℝ (S.W s) (S.Δ (S.W s))) volume 0 T :=
    S.continuous_inner_laplacian.intervalIntegrable 0 T
  have hmono : (∫ s in (0 : ℝ)..T, inner ℝ (S.W s) (S.Δ (S.W s))) ≤
      ∫ _ in (0 : ℝ)..T, Λ * ‖S.W 0‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on hT hint intervalIntegrable_const fun s hs => ?_
    exact (hop (S.W s)).trans
      (mul_le_mul_of_nonneg_left (S.norm_sq_le_initial hs.1) hΛ)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  calc
    S.ν * (∫ s in (0 : ℝ)..T, inner ℝ (S.W s) (S.Δ (S.W s)))
        ≤ S.ν * (T * (Λ * ‖S.W 0‖ ^ 2)) := mul_le_mul_of_nonneg_left hmono S.hν
    _ = S.ν * Λ * T * ‖S.W 0‖ ^ 2 := by ring

/-- Exact time-integrated energy dissipation identity on `[0, T]`:
`∫_0^T ε(s) ds = E(0) - E(T)`. -/
theorem energy_integrated_eq [FiniteDimensional ℝ g] [AdInvariantInner g] (T : ℝ) :
    (∫ s in (0 : ℝ)..T, S.dissipationRate s) = S.energy 0 - S.energy T := by
  have hint : IntervalIntegrable (fun s => -S.dissipationRate s) volume 0 T :=
    S.continuous_dissipationRate.neg.intervalIntegrable 0 T
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => S.energy_hasDerivAt s) hint
  rw [intervalIntegral.integral_neg] at hftc
  linarith

/-- Uniform time-integrated kinetic energy dissipation bound for `T ≥ 0`:
`0 ≤ ∫_0^T ε(s) ds ≤ ν T ‖W(0)‖²`, independent of `dim g` and `‖Δ‖`. -/
theorem energy_integrated_le [FiniteDimensional ℝ g] [AdInvariantInner g]
    {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ (∫ s in (0 : ℝ)..T, S.dissipationRate s) ∧
    (∫ s in (0 : ℝ)..T, S.dissipationRate s) ≤ S.ν * T * ‖S.W 0‖ ^ 2 := by
  refine ⟨intervalIntegral.integral_nonneg hT fun s hs => (S.dissipationRate_le_initial hs.1).1, ?_⟩
  have hint : IntervalIntegrable S.dissipationRate volume 0 T :=
    S.continuous_dissipationRate.intervalIntegrable 0 T
  have hmono : (∫ s in (0 : ℝ)..T, S.dissipationRate s) ≤ ∫ _ in (0 : ℝ)..T, S.ν * ‖S.W 0‖ ^ 2 :=
    intervalIntegral.integral_mono_on hT hint intervalIntegrable_const fun s hs =>
      (S.dissipationRate_le_initial hs.1).2
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  linarith

end ViscousEulerArnold

/-- **Goal 1(a) (module-level alias) — `casimir_norm_dissipates`:**
Along any viscous Euler–Arnold trajectory `dW/dt = ⁅ψ(W), W⁆ - ν Δ W` on a compact-type real
Lie algebra `g`, `d‖W‖²/dt = -2 ν ⟪W, Δ W⟫ ≤ 0` and `‖W(t)‖²` is non-increasing. -/
theorem casimir_norm_dissipates {g : Type*} [NormedAddCommGroup g] [InnerProductSpace ℝ g]
    [Bracket g g] [IsRealLieAlgebra g] [AdInvariantInner g] (S : ViscousEulerArnold g) :
    (∀ t, HasDerivAt (fun s => ‖S.W s‖ ^ 2) (-2 * S.ν * inner ℝ (S.W t) (S.Δ (S.W t))) t) ∧
    (∀ t, -2 * S.ν * inner ℝ (S.W t) (S.Δ (S.W t)) ≤ 0) ∧
    Antitone (fun s => ‖S.W s‖ ^ 2) :=
  S.casimir_norm_dissipates

/-- **Goal 1(b) — `compactType_no_dissipative_anomaly`:**
Uniformly across *every* finite-dimensional real Lie algebra `g` of compact type (with no
dependence on `dim g` or `‖Δ‖`) and every viscous Euler–Arnold trajectory `S` with initial
Casimir norm `‖W(0)‖² ≤ Ω₀`:
1. Time-integrated Casimir dissipation satisfies `0 ≤ ν ∫_0^T ⟪W, Δ W⟫ ≤ Ω₀ / 2` for `T ≥ 0`;
2. Instantaneous energy dissipation satisfies `0 ≤ ε(t) ≤ ν Ω₀` for `t ≥ 0`;
3. Time-integrated energy dissipation satisfies `0 ≤ ∫_0^T ε(s) ds ≤ ν T Ω₀` for `T ≥ 0`;
4. Both `ε(t)` and `∫_0^T ε(s) ds` tend to `0` as `ν → 0` uniformly across all compact-type
   Lie algebras `g`. -/
theorem compactType_no_dissipative_anomaly {Ω₀ : ℝ} (hΩ₀ : 0 ≤ Ω₀) :
    (∀ (g : Type u) [NormedAddCommGroup g] [InnerProductSpace ℝ g] [FiniteDimensional ℝ g]
        [Bracket g g] [IsRealLieAlgebra g] [AdInvariantInner g] (S : ViscousEulerArnold g),
      ‖S.W 0‖ ^ 2 ≤ Ω₀ →
      (∀ T, 0 ≤ T →
        0 ≤ S.ν * (∫ s in (0 : ℝ)..T, inner ℝ (S.W s) (S.Δ (S.W s))) ∧
        S.ν * (∫ s in (0 : ℝ)..T, inner ℝ (S.W s) (S.Δ (S.W s))) ≤ Ω₀ / 2) ∧
      (∀ t, 0 ≤ t → 0 ≤ S.dissipationRate t ∧ S.dissipationRate t ≤ S.ν * Ω₀) ∧
      (∀ T, 0 ≤ T →
        0 ≤ (∫ s in (0 : ℝ)..T, S.dissipationRate s) ∧
        (∫ s in (0 : ℝ)..T, S.dissipationRate s) ≤ S.ν * T * Ω₀)) ∧
    (∀ ε > 0, ∃ δ > 0,
      ∀ (g : Type u) [NormedAddCommGroup g] [InnerProductSpace ℝ g] [FiniteDimensional ℝ g]
          [Bracket g g] [IsRealLieAlgebra g] [AdInvariantInner g] (S : ViscousEulerArnold g),
        ‖S.W 0‖ ^ 2 ≤ Ω₀ → S.ν < δ →
        ∀ t, 0 ≤ t → 0 ≤ S.dissipationRate t ∧ S.dissipationRate t < ε) ∧
    (∀ T, 0 ≤ T → ∀ ε > 0, ∃ δ > 0,
      ∀ (g : Type u) [NormedAddCommGroup g] [InnerProductSpace ℝ g] [FiniteDimensional ℝ g]
          [Bracket g g] [IsRealLieAlgebra g] [AdInvariantInner g] (S : ViscousEulerArnold g),
        ‖S.W 0‖ ^ 2 ≤ Ω₀ → S.ν < δ →
        0 ≤ (∫ s in (0 : ℝ)..T, S.dissipationRate s) ∧
        (∫ s in (0 : ℝ)..T, S.dissipationRate s) < ε) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g _ _ _ _ _ _ S hinit
    refine ⟨fun T hT => ?_, fun t ht => ?_, fun T hT => ?_⟩
    · obtain ⟨hnn, hle⟩ := S.casimir_integrated_le hT
      exact ⟨hnn, hle.trans (by linarith)⟩
    · obtain ⟨hnn, hle⟩ := S.dissipationRate_le_initial ht
      exact ⟨hnn, hle.trans (mul_le_mul_of_nonneg_left hinit S.hν)⟩
    · obtain ⟨hnn, hle⟩ := S.energy_integrated_le hT
      refine ⟨hnn, hle.trans ?_⟩
      exact mul_le_mul_of_nonneg_left hinit (mul_nonneg S.hν hT)
  · intro ε hε
    refine ⟨ε / (Ω₀ + 1), div_pos hε (by linarith), ?_⟩
    intro g _ _ _ _ _ _ S hinit hνδ t ht
    obtain ⟨hnn, hle⟩ := S.dissipationRate_le_initial ht
    refine ⟨hnn, ?_⟩
    have h1 : S.dissipationRate t ≤ S.ν * Ω₀ := hle.trans (mul_le_mul_of_nonneg_left hinit S.hν)
    have hpos : 0 < Ω₀ + 1 := by linarith
    have hlt1 : S.ν * Ω₀ ≤ S.ν * (Ω₀ + 1) := by nlinarith [S.hν]
    have hlt2 : S.ν * (Ω₀ + 1) < (ε / (Ω₀ + 1)) * (Ω₀ + 1) :=
      mul_lt_mul_of_pos_right hνδ hpos
    have h3 : (ε / (Ω₀ + 1)) * (Ω₀ + 1) = ε := div_mul_cancel₀ ε hpos.ne'
    linarith
  · intro T hT ε hε
    refine ⟨ε / (T * Ω₀ + 1), div_pos hε (by nlinarith), ?_⟩
    intro g _ _ _ _ _ _ S hinit hνδ
    obtain ⟨hnn, hle⟩ := S.energy_integrated_le hT
    refine ⟨hnn, ?_⟩
    have h1 : (∫ s in (0 : ℝ)..T, S.dissipationRate s) ≤ S.ν * (T * Ω₀) := by
      have hm := mul_le_mul_of_nonneg_left hinit (mul_nonneg S.hν hT)
      linarith
    have hpos : 0 < T * Ω₀ + 1 := by nlinarith
    have hlt1 : S.ν * (T * Ω₀) ≤ S.ν * (T * Ω₀ + 1) := by nlinarith [S.hν]
    have hlt2 : S.ν * (T * Ω₀ + 1) < (ε / (T * Ω₀ + 1)) * (T * Ω₀ + 1) :=
      mul_lt_mul_of_pos_right hνδ hpos
    have h3 : (ε / (T * Ω₀ + 1)) * (T * Ω₀ + 1) = ε := div_mul_cancel₀ ε hpos.ne'
    linarith

/-- Filter-limit form of `compactType_no_dissipative_anomaly`: along any indexed family of
finite-dimensional compact-type closures with `‖W_a(0)‖² ≤ Ω₀` and `ν_a → 0`, both the
instantaneous dissipation rate `ε_a(t_a)` (`t_a ≥ 0`) and the time-integrated dissipation
`∫_0^T ε_a(s) ds` (`T ≥ 0`) converge to `0`. -/
theorem compactType_dissipation_tendsto_zero {α : Type v} {l : Filter α}
    (g : α → Type u)
    [∀ a, NormedAddCommGroup (g a)] [∀ a, InnerProductSpace ℝ (g a)]
    [∀ a, FiniteDimensional ℝ (g a)] [∀ a, Bracket (g a) (g a)] [∀ a, IsRealLieAlgebra (g a)]
    (hcomp : ∀ a, AdInvariantInner (g a))
    (S : (a : α) → ViscousEulerArnold (g a))
    (Ω₀ : ℝ) (hΩ₀ : 0 ≤ Ω₀) (hinit : ∀ a, ‖(S a).W 0‖ ^ 2 ≤ Ω₀)
    (hν : Tendsto (fun a => (S a).ν) l (𝓝 0)) :
    (∀ t : α → ℝ, (∀ a, 0 ≤ t a) →
      Tendsto (fun a => (S a).dissipationRate (t a)) l (𝓝 0)) ∧
    (∀ T : ℝ, 0 ≤ T →
      Tendsto (fun a => ∫ s in (0 : ℝ)..T, (S a).dissipationRate s) l (𝓝 0)) := by
  have hmain := (compactType_no_dissipative_anomaly.{u} hΩ₀).1
  refine ⟨fun t ht => ?_, fun T hT => ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hν.mul_const Ω₀)
      (Eventually.of_forall fun a => by
        have := hcomp a
        exact ((hmain (g a) (S a) (hinit a)).2.1 (t a) (ht a)).1)
      (Eventually.of_forall fun a => by
        have := hcomp a
        exact ((hmain (g a) (S a) (hinit a)).2.1 (t a) (ht a)).2)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by
        have h := hν.mul_const (T * Ω₀)
        simpa [mul_assoc] using h)
      (Eventually.of_forall fun a => by
        have := hcomp a
        exact ((hmain (g a) (S a) (hinit a)).2.2 T hT).1)
      (Eventually.of_forall fun a => by
        have := hcomp a
        have hb := ((hmain (g a) (S a) (hinit a)).2.2 T hT).2
        linarith)

end CompactType

/-! ## Part 2: Contrapositive Bridge — Dissipative Anomaly Forbids Compact-Type Closure -/

section ContrapositiveBridge

/-- Pointwise dissipative anomaly along a filter `l`: the energy dissipation rate fails to
converge to `0` at times `t a ≥ 0`. -/
def HasPointwiseAnomaly {α : Type v} (l : Filter α)
    (g : α → Type u) [∀ a, NormedAddCommGroup (g a)] [∀ a, InnerProductSpace ℝ (g a)]
    [∀ a, Bracket (g a) (g a)] [∀ a, IsRealLieAlgebra (g a)]
    (S : (a : α) → ViscousEulerArnold (g a)) (t : α → ℝ) : Prop :=
  ¬ Tendsto (fun a => (S a).dissipationRate (t a)) l (𝓝 0)

/-- Time-integrated dissipative anomaly on `[0, T]`: the integrated energy dissipation fails to
converge to `0` along `l`. -/
def HasIntegratedAnomaly {α : Type v} (l : Filter α)
    (g : α → Type u) [∀ a, NormedAddCommGroup (g a)] [∀ a, InnerProductSpace ℝ (g a)]
    [∀ a, Bracket (g a) (g a)] [∀ a, IsRealLieAlgebra (g a)]
    (S : (a : α) → ViscousEulerArnold (g a)) (T : ℝ) : Prop :=
  ¬ Tendsto (fun a => ∫ s in (0 : ℝ)..T, (S a).dissipationRate s) l (𝓝 0)

/-- Positive `liminf` floor (`∃ ε₀ > 0, ∀ᶠ a in l, ε₀ ≤ ∫_0^T ε_a`) for time-integrated
energy dissipation — the standard mathematical form of the empirical zeroth law. -/
def HasUniformAnomalyFloor {α : Type v} (l : Filter α)
    (g : α → Type u) [∀ a, NormedAddCommGroup (g a)] [∀ a, InnerProductSpace ℝ (g a)]
    [∀ a, Bracket (g a) (g a)] [∀ a, IsRealLieAlgebra (g a)]
    (S : (a : α) → ViscousEulerArnold (g a)) (T : ℝ) : Prop :=
  ∃ ε₀ > 0, ∀ᶠ a in l, ε₀ ≤ ∫ s in (0 : ℝ)..T, (S a).dissipationRate s

/-- A positive `liminf` dissipation floor along a nontrivial filter implies
`HasIntegratedAnomaly`. -/
theorem hasIntegratedAnomaly_of_floor {α : Type v} {l : Filter α} [l.NeBot]
    {g : α → Type u} [∀ a, NormedAddCommGroup (g a)] [∀ a, InnerProductSpace ℝ (g a)]
    [∀ a, Bracket (g a) (g a)] [∀ a, IsRealLieAlgebra (g a)]
    {S : (a : α) → ViscousEulerArnold (g a)} {T : ℝ}
    (hfloor : HasUniformAnomalyFloor l g S T) :
    HasIntegratedAnomaly l g S T := by
  obtain ⟨ε₀, hε₀, hev⟩ := hfloor
  intro htend
  have hlt : ∀ᶠ a in l, (∫ s in (0 : ℝ)..T, (S a).dissipationRate s) < ε₀ :=
    (tendsto_order.mp htend).2 ε₀ hε₀
  rcases (hev.and hlt).exists with ⟨a, hge, hle⟩
  exact lt_irrefl _ (hge.trans_lt hle)

/-- **Goal 2 — `anomaly_needs_noncompact_closure`:**
1. Every family of finite-dimensional viscous Euler–Arnold closures of compact type with
   uniformly bounded initial norm `‖W_a(0)‖² ≤ Ω₀` has vanishing pointwise and time-integrated
   dissipation as `ν_a → 0`.
2. Consequently (contrapositive), if a structure-preserving discretisation family with
   `‖W_a(0)‖² ≤ Ω₀` and `ν_a → 0` has a pointwise or time-integrated dissipative anomaly, then
   the family cannot be of compact type (`∃ a, ¬ AdInvariantInner (g a)`).
3. Under a positive `liminf` dissipation floor (`HasUniformAnomalyFloor`), *eventually every*
   closure along the vanishing-viscosity limit is non-compact (`∀ᶠ a in l, ¬ AdInvariantInner (g a)`). -/
theorem anomaly_needs_noncompact_closure {α : Type v} {l : Filter α}
    (g : α → Type u)
    [∀ a, NormedAddCommGroup (g a)] [∀ a, InnerProductSpace ℝ (g a)]
    [∀ a, FiniteDimensional ℝ (g a)] [∀ a, Bracket (g a) (g a)] [∀ a, IsRealLieAlgebra (g a)]
    (S : (a : α) → ViscousEulerArnold (g a))
    (Ω₀ : ℝ) (hΩ₀ : 0 ≤ Ω₀) (hinit : ∀ a, ‖(S a).W 0‖ ^ 2 ≤ Ω₀)
    (hν : Tendsto (fun a => (S a).ν) l (𝓝 0)) :
    ((∀ a, AdInvariantInner (g a)) →
      (∀ t : α → ℝ, (∀ a, 0 ≤ t a) → ¬ HasPointwiseAnomaly l g S t) ∧
      (∀ T : ℝ, 0 ≤ T → ¬ HasIntegratedAnomaly l g S T)) ∧
    (∀ t : α → ℝ, (∀ a, 0 ≤ t a) → HasPointwiseAnomaly l g S t →
      ∃ a, ¬ AdInvariantInner (g a)) ∧
    (∀ T : ℝ, 0 ≤ T → HasIntegratedAnomaly l g S T →
      ∃ a, ¬ AdInvariantInner (g a)) ∧
    (∀ T : ℝ, 0 ≤ T → HasUniformAnomalyFloor l g S T →
      ∀ᶠ a in l, ¬ AdInvariantInner (g a)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hcomp
    obtain ⟨hpt, hint⟩ := compactType_dissipation_tendsto_zero g hcomp S Ω₀ hΩ₀ hinit hν
    exact ⟨fun t ht hanom => hanom (hpt t ht), fun T hT hanom => hanom (hint T hT)⟩
  · intro t ht hanom
    by_contra h_none
    have h_all : ∀ a, AdInvariantInner (g a) := fun a =>
      Classical.not_not.mp fun hn => h_none ⟨a, hn⟩
    exact hanom ((compactType_dissipation_tendsto_zero g h_all S Ω₀ hΩ₀ hinit hν).1 t ht)
  · intro T hT hanom
    by_contra h_none
    have h_all : ∀ a, AdInvariantInner (g a) := fun a =>
      Classical.not_not.mp fun hn => h_none ⟨a, hn⟩
    exact hanom ((compactType_dissipation_tendsto_zero g h_all S Ω₀ hΩ₀ hinit hν).2 T hT)
  · intro T hT ⟨ε₀, hε₀, hfloor⟩
    have h_upper_tendsto : Tendsto (fun a => (S a).ν * T * Ω₀) l (𝓝 0) := by
      have h := hν.mul_const (T * Ω₀)
      simpa [mul_assoc] using h
    have hlt : ∀ᶠ a in l, (S a).ν * T * Ω₀ < ε₀ :=
      (tendsto_order.mp h_upper_tendsto).2 ε₀ hε₀
    filter_upwards [hfloor, hlt] with a hge hsmall hcomp_a
    have : AdInvariantInner (g a) := hcomp_a
    have hbound := ((S a).energy_integrated_le hT).2.trans
      (mul_le_mul_of_nonneg_left (hinit a) (mul_nonneg (S a).hν hT))
    linarith

end ContrapositiveBridge

/-! ## Part 3: Zeitlin `su(N)` / `u(N)` Instantiation and `RecordAnomaly` Corollaries -/

section ZeitlinInstantiation

/-- Positive definiteness of the Frobenius inner product `hsInner` on `N × N` complex matrices:
`hsInner A A = 0 ↔ A = 0`. -/
theorem hsInner_eq_zero_iff {N : ℕ} (A : Whole.Square N ℂ) :
    hsInner A A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hsum : ∑ i : Fin N, ∑ j : Fin N, Complex.normSq (A j i) = 0 := by
      have hexp : hsInner A A = ∑ i : Fin N, ∑ j : Fin N, Complex.normSq (A j i) := by
        simp only [hsInner, Matrix.trace, Matrix.diag, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      linarith
    ext j i
    have hi : ∑ k : Fin N, Complex.normSq (A k i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _).mp hsum i (Finset.mem_univ i)
    have hj : Complex.normSq (A j i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
        Complex.normSq_nonneg _).mp hi j (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp hj
  · rintro rfl
    exact hsInner_zero_left 0

/-- Ad-invariance of `hsInner` under commutation by any anti-Hermitian matrix `X` (`Xᴴ = -X`):
`hsInner (X * Y - Y * X) Z + hsInner Y (X * Z - Z * X) = 0`. -/
theorem hsInner_ad_skew {N : ℕ} {X : Whole.Square N ℂ} (hX : Xᴴ = -X)
    (Y Z : Whole.Square N ℂ) :
    hsInner (X * Y - Y * X) Z + hsInner Y (X * Z - Z * X) = 0 := by
  unfold hsInner
  rw [← Complex.add_re, ← Matrix.trace_add]
  have htr : ((X * Y - Y * X)ᴴ * Z + Yᴴ * (X * Z - Z * X)).trace = 0 := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hX]
    simp only [mul_neg, neg_mul, sub_neg_eq_add, add_mul, mul_sub,
      Matrix.trace_add, Matrix.trace_sub, Matrix.trace_neg, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm X (Yᴴ * Z), Matrix.mul_assoc]
    ring
  rw [htr, Complex.zero_re]

/-- Skew-Hermitian projection `½ (M - Mᴴ)` onto `u(N)`. -/
def skewProj {N : ℕ} (M : Whole.Square N ℂ) : Whole.Square N ℂ :=
  (1 / 2 : ℝ) • (M - Mᴴ)

theorem skewProj_skew {N : ℕ} (M : Whole.Square N ℂ) :
    (skewProj M)ᴴ = -skewProj M := by
  simp [skewProj, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, smul_sub]

theorem skewProj_eq_self {N : ℕ} {A : Whole.Square N ℂ} (hA : Aᴴ = -A) :
    skewProj A = A := by
  unfold skewProj
  rw [hA, sub_neg_eq_add, ← two_smul ℝ A, smul_smul]
  norm_num

theorem skewProj_trace_zero {N : ℕ} {M : Whole.Square N ℂ} (hM : M.trace = 0) :
    (skewProj M).trace = 0 := by
  simp [skewProj, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_conjTranspose, hM]

/-- Any anti-Hermitian matrix `A` pairs identically with `M` and `skewProj M` under `hsInner`. -/
theorem hsInner_skew_skewProj_right {N : ℕ} {A : Whole.Square N ℂ} (hA : Aᴴ = -A)
    (M : Whole.Square N ℂ) :
    hsInner A (skewProj M) = hsInner A M := by
  unfold skewProj
  rw [hsInner_smul_right, hsInner_sub_right]
  have hconj : hsInner A (Mᴴ) = -hsInner A M := by
    unfold hsInner
    have htr : (Aᴴ * Mᴴ).trace = -star ((Aᴴ * M).trace) := by
      have h1 : (Aᴴ * Mᴴ).trace = ((M * A)ᴴ).trace := by
        rw [Matrix.conjTranspose_mul]
      rw [h1, Matrix.trace_conjTranspose, Matrix.trace_mul_comm M A]
      have h2 : A = -Aᴴ := by rw [hA, neg_neg]
      conv_lhs => arg 1; arg 1; arg 1; rw [h2]
      rw [neg_mul, Matrix.trace_neg, star_neg]
    rw [htr, Complex.neg_re, Complex.star_def, Complex.conj_re]
  rw [hconj]
  ring

/-! ### The compact Lie algebra `u(N)` (`UnitaryLie N`) -/

/-- The real Lie algebra `u(N)` of `N × N` anti-Hermitian complex matrices (`Aᴴ = -A`). -/
@[ext]
structure UnitaryLie (N : ℕ) where
  val : Whole.Square N ℂ
  skew : valᴴ = -val

namespace UnitaryLie

variable {N : ℕ}

instance : Zero (UnitaryLie N) := ⟨⟨0, by simp⟩⟩
instance : Add (UnitaryLie N) :=
  ⟨fun A B => ⟨A.val + B.val, by rw [Matrix.conjTranspose_add, A.skew, B.skew, neg_add]⟩⟩
instance : Neg (UnitaryLie N) :=
  ⟨fun A => ⟨-A.val, by rw [Matrix.conjTranspose_neg, A.skew]⟩⟩
instance : Sub (UnitaryLie N) :=
  ⟨fun A B => ⟨A.val - B.val, by rw [Matrix.conjTranspose_sub, A.skew, B.skew]; abel⟩⟩
instance : SMul ℕ (UnitaryLie N) :=
  ⟨fun n A => ⟨n • A.val, by rw [Matrix.conjTranspose_nsmul, A.skew, smul_neg]⟩⟩
instance : SMul ℤ (UnitaryLie N) :=
  ⟨fun z A => ⟨z • A.val, by rw [Matrix.conjTranspose_zsmul, A.skew, smul_neg]⟩⟩
instance : SMul ℝ (UnitaryLie N) :=
  ⟨fun r A => ⟨r • A.val, by rw [Matrix.conjTranspose_smul, star_trivial, A.skew, smul_neg]⟩⟩

@[simp] lemma zero_val : (0 : UnitaryLie N).val = 0 := rfl
@[simp] lemma add_val (A B : UnitaryLie N) : (A + B).val = A.val + B.val := rfl
@[simp] lemma neg_val (A : UnitaryLie N) : (-A).val = -A.val := rfl
@[simp] lemma sub_val (A B : UnitaryLie N) : (A - B).val = A.val - B.val := rfl
@[simp] lemma nsmul_val (n : ℕ) (A : UnitaryLie N) : (n • A).val = n • A.val := rfl
@[simp] lemma zsmul_val (z : ℤ) (A : UnitaryLie N) : (z • A).val = z • A.val := rfl
@[simp] lemma smul_val (r : ℝ) (A : UnitaryLie N) : (r • A).val = r • A.val := rfl

instance : AddCommGroup (UnitaryLie N) where
  add_assoc _ _ _ := UnitaryLie.ext (add_assoc _ _ _)
  zero_add _ := UnitaryLie.ext (zero_add _)
  add_zero _ := UnitaryLie.ext (add_zero _)
  nsmul := (· • ·)
  nsmul_zero A := UnitaryLie.ext (zero_smul ℕ A.val)
  nsmul_succ n A := UnitaryLie.ext (succ_nsmul A.val n)
  zsmul := (· • ·)
  zsmul_zero' A := UnitaryLie.ext (zero_smul ℤ A.val)
  zsmul_succ' n A := UnitaryLie.ext (SubNegMonoid.zsmul_succ' n A.val)
  zsmul_neg' n A := UnitaryLie.ext (SubNegMonoid.zsmul_neg' n A.val)
  neg_add_cancel _ := UnitaryLie.ext (neg_add_cancel _)
  add_comm _ _ := UnitaryLie.ext (add_comm _ _)
  sub_eq_add_neg _ _ := UnitaryLie.ext (sub_eq_add_neg _ _)

instance : Module ℝ (UnitaryLie N) where
  one_smul A := UnitaryLie.ext (one_smul ℝ A.val)
  mul_smul r s A := UnitaryLie.ext (mul_smul r s A.val)
  smul_zero r := UnitaryLie.ext (smul_zero r)
  smul_add r A B := UnitaryLie.ext (smul_add r A.val B.val)
  add_smul r s A := UnitaryLie.ext (add_smul r s A.val)
  zero_smul A := UnitaryLie.ext (zero_smul ℝ A.val)

instance : Bracket (UnitaryLie N) (UnitaryLie N) where
  bracket A B := ⟨A.val * B.val - B.val * A.val, by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      A.skew, B.skew]
    noncomm_ring⟩

@[simp] lemma bracket_val (A B : UnitaryLie N) :
    ⁅A, B⁆.val = A.val * B.val - B.val * A.val := rfl

instance : IsRealLieAlgebra (UnitaryLie N) where
  add_lie A B C := UnitaryLie.ext (by simp only [bracket_val, add_val]; noncomm_ring)
  lie_add A B C := UnitaryLie.ext (by simp only [bracket_val, add_val]; noncomm_ring)
  lie_self A := UnitaryLie.ext (by simp [bracket_val])
  leibniz_lie A B C := UnitaryLie.ext (by simp only [bracket_val, add_val]; noncomm_ring)
  smul_lie r A B := UnitaryLie.ext (by simp [bracket_val, smul_val, smul_sub])
  lie_smul r A B := UnitaryLie.ext (by simp [bracket_val, smul_val, smul_sub])

instance innerCore : InnerProductSpace.Core ℝ (UnitaryLie N) where
  inner A B := hsInner A.val B.val
  conj_inner_symm A B := by simpa using hsInner_comm B.val A.val
  re_inner_nonneg A := by simpa using hsInner_nonneg A.val
  add_left A B C := hsInner_add_left A.val B.val C.val
  smul_left A B r := by simpa using hsInner_smul_left r A.val B.val
  definite A h := UnitaryLie.ext ((hsInner_eq_zero_iff A.val).mp h)

instance : NormedAddCommGroup (UnitaryLie N) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

instance : InnerProductSpace ℝ (UnitaryLie N) :=
  InnerProductSpace.ofCore _

@[simp] theorem inner_eq (A B : UnitaryLie N) :
    inner ℝ A B = hsInner A.val B.val := rfl

theorem norm_sq_eq (A : UnitaryLie N) :
    ‖A‖ ^ 2 = Unification.Correspondence.enstrophy A.val := by
  rw [← real_inner_self_eq_norm_sq, inner_eq, hsInner_self]

/-- Inclusion of `u(N)` into `N × N` complex matrices as an `ℝ`-linear map. -/
def valLinear (N : ℕ) : UnitaryLie N →ₗ[ℝ] Whole.Square N ℂ where
  toFun := UnitaryLie.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : FiniteDimensional ℝ (UnitaryLie N) :=
  FiniteDimensional.of_injective (valLinear N) fun _ _ h => UnitaryLie.ext h

instance : AdInvariantInner (UnitaryLie N) where
  ad_invariant A B C := hsInner_ad_skew A.skew B.val C.val

/-- Real-linear projection `M ↦ ½(M - Mᴴ)` from `Square N ℂ` onto `UnitaryLie N`. -/
def projLinear (N : ℕ) : Whole.Square N ℂ →ₗ[ℝ] UnitaryLie N where
  toFun M := ⟨skewProj M, skewProj_skew M⟩
  map_add' A B := UnitaryLie.ext (by
    change skewProj (A + B) = skewProj A + skewProj B
    simp only [skewProj, Matrix.conjTranspose_add]
    module)
  map_smul' r A := UnitaryLie.ext (by
    change skewProj (r • A) = r • skewProj A
    simp only [skewProj, Matrix.conjTranspose_smul, star_trivial]
    module)

@[simp] lemma projLinear_val (M : Whole.Square N ℂ) :
    (projLinear N M).val = skewProj M := rfl

end UnitaryLie

/-! ### The compact semisimple Zeitlin Lie algebra `su(N)` (`SpecialUnitaryLie N`) -/

/-- The real Lie algebra `su(N)` of trace-free anti-Hermitian `N × N` complex matrices
(`Aᴴ = -A` and `tr(A) = 0`) — Zeitlin's finite-mode algebra for 2D Euler flow. -/
@[ext]
structure SpecialUnitaryLie (N : ℕ) where
  val : Whole.Square N ℂ
  skew : valᴴ = -val
  trace_zero : val.trace = 0

namespace SpecialUnitaryLie

variable {N : ℕ}

instance : Zero (SpecialUnitaryLie N) := ⟨⟨0, by simp, by simp⟩⟩
instance : Add (SpecialUnitaryLie N) :=
  ⟨fun A B => ⟨A.val + B.val,
    by rw [Matrix.conjTranspose_add, A.skew, B.skew, neg_add],
    by rw [Matrix.trace_add, A.trace_zero, B.trace_zero, add_zero]⟩⟩
instance : Neg (SpecialUnitaryLie N) :=
  ⟨fun A => ⟨-A.val,
    by rw [Matrix.conjTranspose_neg, A.skew],
    by rw [Matrix.trace_neg, A.trace_zero, neg_zero]⟩⟩
instance : Sub (SpecialUnitaryLie N) :=
  ⟨fun A B => ⟨A.val - B.val,
    by rw [Matrix.conjTranspose_sub, A.skew, B.skew]; abel,
    by rw [Matrix.trace_sub, A.trace_zero, B.trace_zero, sub_zero]⟩⟩
instance : SMul ℕ (SpecialUnitaryLie N) :=
  ⟨fun n A => ⟨n • A.val,
    by rw [Matrix.conjTranspose_nsmul, A.skew, smul_neg],
    by
      change Matrix.traceLinearMap (Fin N) ℂ ℂ (n • A.val) = 0
      rw [map_nsmul, Matrix.traceLinearMap_apply, A.trace_zero, smul_zero]⟩⟩
instance : SMul ℤ (SpecialUnitaryLie N) :=
  ⟨fun z A => ⟨z • A.val,
    by rw [Matrix.conjTranspose_zsmul, A.skew, smul_neg],
    by
      change Matrix.traceLinearMap (Fin N) ℂ ℂ (z • A.val) = 0
      rw [map_zsmul, Matrix.traceLinearMap_apply, A.trace_zero, smul_zero]⟩⟩
instance : SMul ℝ (SpecialUnitaryLie N) :=
  ⟨fun r A => ⟨r • A.val,
    by rw [Matrix.conjTranspose_smul, star_trivial, A.skew, smul_neg],
    by rw [Matrix.trace_smul, A.trace_zero, smul_zero]⟩⟩

@[simp] lemma zero_val : (0 : SpecialUnitaryLie N).val = 0 := rfl
@[simp] lemma add_val (A B : SpecialUnitaryLie N) : (A + B).val = A.val + B.val := rfl
@[simp] lemma neg_val (A : SpecialUnitaryLie N) : (-A).val = -A.val := rfl
@[simp] lemma sub_val (A B : SpecialUnitaryLie N) : (A - B).val = A.val - B.val := rfl
@[simp] lemma nsmul_val (n : ℕ) (A : SpecialUnitaryLie N) : (n • A).val = n • A.val := rfl
@[simp] lemma zsmul_val (z : ℤ) (A : SpecialUnitaryLie N) : (z • A).val = z • A.val := rfl
@[simp] lemma smul_val (r : ℝ) (A : SpecialUnitaryLie N) : (r • A).val = r • A.val := rfl

instance : AddCommGroup (SpecialUnitaryLie N) where
  add_assoc _ _ _ := SpecialUnitaryLie.ext (add_assoc _ _ _)
  zero_add _ := SpecialUnitaryLie.ext (zero_add _)
  add_zero _ := SpecialUnitaryLie.ext (add_zero _)
  nsmul := (· • ·)
  nsmul_zero A := SpecialUnitaryLie.ext (zero_smul ℕ A.val)
  nsmul_succ n A := SpecialUnitaryLie.ext (succ_nsmul A.val n)
  zsmul := (· • ·)
  zsmul_zero' A := SpecialUnitaryLie.ext (zero_smul ℤ A.val)
  zsmul_succ' n A := SpecialUnitaryLie.ext (SubNegMonoid.zsmul_succ' n A.val)
  zsmul_neg' n A := SpecialUnitaryLie.ext (SubNegMonoid.zsmul_neg' n A.val)
  neg_add_cancel _ := SpecialUnitaryLie.ext (neg_add_cancel _)
  add_comm _ _ := SpecialUnitaryLie.ext (add_comm _ _)
  sub_eq_add_neg _ _ := SpecialUnitaryLie.ext (sub_eq_add_neg _ _)

instance : Module ℝ (SpecialUnitaryLie N) where
  one_smul A := SpecialUnitaryLie.ext (one_smul ℝ A.val)
  mul_smul r s A := SpecialUnitaryLie.ext (mul_smul r s A.val)
  smul_zero r := SpecialUnitaryLie.ext (smul_zero r)
  smul_add r A B := SpecialUnitaryLie.ext (smul_add r A.val B.val)
  add_smul r s A := SpecialUnitaryLie.ext (add_smul r s A.val)
  zero_smul A := SpecialUnitaryLie.ext (zero_smul ℝ A.val)

instance : Bracket (SpecialUnitaryLie N) (SpecialUnitaryLie N) where
  bracket A B := ⟨A.val * B.val - B.val * A.val,
    by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        A.skew, B.skew]
      noncomm_ring,
    by rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]⟩

@[simp] lemma bracket_val (A B : SpecialUnitaryLie N) :
    ⁅A, B⁆.val = A.val * B.val - B.val * A.val := rfl

instance : IsRealLieAlgebra (SpecialUnitaryLie N) where
  add_lie A B C := SpecialUnitaryLie.ext (by simp only [bracket_val, add_val]; noncomm_ring)
  lie_add A B C := SpecialUnitaryLie.ext (by simp only [bracket_val, add_val]; noncomm_ring)
  lie_self A := SpecialUnitaryLie.ext (by simp [bracket_val])
  leibniz_lie A B C := SpecialUnitaryLie.ext (by simp only [bracket_val, add_val]; noncomm_ring)
  smul_lie r A B := SpecialUnitaryLie.ext (by simp [bracket_val, smul_val, smul_sub])
  lie_smul r A B := SpecialUnitaryLie.ext (by simp [bracket_val, smul_val, smul_sub])

instance innerCore : InnerProductSpace.Core ℝ (SpecialUnitaryLie N) where
  inner A B := hsInner A.val B.val
  conj_inner_symm A B := by simpa using hsInner_comm B.val A.val
  re_inner_nonneg A := by simpa using hsInner_nonneg A.val
  add_left A B C := hsInner_add_left A.val B.val C.val
  smul_left A B r := by simpa using hsInner_smul_left r A.val B.val
  definite A h := SpecialUnitaryLie.ext ((hsInner_eq_zero_iff A.val).mp h)

instance : NormedAddCommGroup (SpecialUnitaryLie N) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

instance : InnerProductSpace ℝ (SpecialUnitaryLie N) :=
  InnerProductSpace.ofCore _

@[simp] theorem inner_eq (A B : SpecialUnitaryLie N) :
    inner ℝ A B = hsInner A.val B.val := rfl

theorem norm_sq_eq (A : SpecialUnitaryLie N) :
    ‖A‖ ^ 2 = Unification.Correspondence.enstrophy A.val := by
  rw [← real_inner_self_eq_norm_sq, inner_eq, hsInner_self]

/-- Inclusion of `su(N)` into `N × N` complex matrices as an `ℝ`-linear map. -/
def valLinear (N : ℕ) : SpecialUnitaryLie N →ₗ[ℝ] Whole.Square N ℂ where
  toFun := SpecialUnitaryLie.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : FiniteDimensional ℝ (SpecialUnitaryLie N) :=
  FiniteDimensional.of_injective (valLinear N) fun _ _ h => SpecialUnitaryLie.ext h

instance : AdInvariantInner (SpecialUnitaryLie N) where
  ad_invariant A B C := hsInner_ad_skew A.skew B.val C.val

/-- Real-linear orthogonal projection from `Square N ℂ` onto `su(N)` (`N ≥ 1`). -/
def projLinear (N : ℕ) [NeZero N] : Whole.Square N ℂ →ₗ[ℝ] SpecialUnitaryLie N where
  toFun M := ⟨traceFree (skewProj M),
    by
      rw [traceFree_conjTranspose, skewProj_skew]
      ext i j
      simp [traceFree, Matrix.trace_neg, neg_div]
      ring,
    traceFree_trace (skewProj M)⟩
  map_add' A B := SpecialUnitaryLie.ext (by
    have hsp : skewProj (A + B) = skewProj A + skewProj B :=
      congrArg UnitaryLie.val ((UnitaryLie.projLinear N).map_add A B)
    change traceFree (skewProj (A + B)) = traceFree (skewProj A) + traceFree (skewProj B)
    rw [hsp]
    simp [traceFree, Matrix.trace_add, add_div, add_smul]
    abel)
  map_smul' r A := SpecialUnitaryLie.ext (by
    have hsp : skewProj (r • A) = r • skewProj A :=
      congrArg UnitaryLie.val ((UnitaryLie.projLinear N).map_smul r A)
    change traceFree (skewProj (r • A)) = r • traceFree (skewProj A)
    rw [hsp]
    ext i j
    simp [traceFree, Matrix.trace_smul, Complex.real_smul, mul_div_assoc]
    ring)

@[simp] lemma projLinear_val [NeZero N] (M : Whole.Square N ℂ) :
    (projLinear N M).val = traceFree (skewProj M) := rfl

end SpecialUnitaryLie

/-! ### Lifting `RecordAnomaly.ViscousZeitlin` to `ViscousEulerArnold (SpecialUnitaryLie N)` -/

/-- Restricted skew-Hermitian Laplacian on `su(N)` associated with `S : ViscousZeitlin N`. -/
def zeitlinLaplacianSu {N : ℕ} (S : ViscousZeitlin N) :
    SpecialUnitaryLie N →ₗ[ℝ] SpecialUnitaryLie N where
  toFun A := ⟨skewProj (S.Δ A.val), skewProj_skew _, skewProj_trace_zero (S.Δ_trace_zero A.val)⟩
  map_add' A B := SpecialUnitaryLie.ext (by
    change skewProj (S.Δ (A.val + B.val)) = skewProj (S.Δ A.val) + skewProj (S.Δ B.val)
    rw [map_add]
    exact congrArg UnitaryLie.val ((UnitaryLie.projLinear N).map_add (S.Δ A.val) (S.Δ B.val)))
  map_smul' r A := SpecialUnitaryLie.ext (by
    change skewProj (S.Δ (r • A.val)) = r • skewProj (S.Δ A.val)
    have hlin : S.Δ (r • A.val) = r • S.Δ A.val := (S.Δ.restrictScalars ℝ).map_smul r A.val
    rw [hlin]
    exact congrArg UnitaryLie.val ((UnitaryLie.projLinear N).map_smul r (S.Δ A.val)))

/-- Restricted trace-free stream operator on `su(N)` associated with `S : ViscousZeitlin N`. -/
def zeitlinInvSu {N : ℕ} [NeZero N] (S : ViscousZeitlin N) :
    SpecialUnitaryLie N →ₗ[ℝ] SpecialUnitaryLie N where
  toFun A := ⟨traceFree (S.inv A.val),
    by
      rw [traceFree_conjTranspose, S.inv_skew A.val A.skew]
      ext i j
      simp [traceFree, Matrix.trace_neg, neg_div]
      ring,
    traceFree_trace (S.inv A.val)⟩
  map_add' A B := SpecialUnitaryLie.ext (by
    change traceFree (S.inv (A.val + B.val)) = traceFree (S.inv A.val) + traceFree (S.inv B.val)
    rw [map_add]
    simp [traceFree, Matrix.trace_add, add_div, add_smul]
    abel)
  map_smul' r A := SpecialUnitaryLie.ext (by
    change traceFree (S.inv (r • A.val)) = r • traceFree (S.inv A.val)
    have hlin : S.inv (r • A.val) = r • S.inv A.val :=
      (S.inv.restrictScalars ℝ).map_smul r A.val
    rw [hlin]
    ext i j
    simp [traceFree, Matrix.trace_smul, Complex.real_smul, mul_div_assoc]
    ring)

@[simp] lemma zeitlinLaplacianSu_val {N : ℕ} (S : ViscousZeitlin N) (A : SpecialUnitaryLie N) :
    (zeitlinLaplacianSu S A).val = skewProj (S.Δ A.val) := rfl

@[simp] lemma zeitlinInvSu_val {N : ℕ} [NeZero N] (S : ViscousZeitlin N)
    (A : SpecialUnitaryLie N) :
    (zeitlinInvSu S A).val = traceFree (S.inv A.val) := rfl

theorem zeitlinSu_ops {N : ℕ} [NeZero N] (S : ViscousZeitlin N) :
    EulerArnoldInverse (SpecialUnitaryLie N) (zeitlinLaplacianSu S) (zeitlinInvSu S) := by
  have hΔ_sa : ∀ A B : SpecialUnitaryLie N,
      inner ℝ (zeitlinLaplacianSu S A) B = inner ℝ A (zeitlinLaplacianSu S B) := by
    intro A B
    simp only [SpecialUnitaryLie.inner_eq, zeitlinLaplacianSu_val]
    rw [hsInner_comm (skewProj (S.Δ A.val)) B.val, hsInner_skew_skewProj_right B.skew,
      hsInner_comm B.val (S.Δ A.val), S.Δ_selfAdj,
      hsInner_skew_skewProj_right A.skew]
  have hΔ_pos : ∀ A : SpecialUnitaryLie N, 0 ≤ inner ℝ A (zeitlinLaplacianSu S A) := by
    intro A
    simp only [SpecialUnitaryLie.inner_eq, zeitlinLaplacianSu_val]
    rw [hsInner_skew_skewProj_right A.skew]
    exact S.Δ_posSemidef A.val
  have hψ_sa : ∀ A B : SpecialUnitaryLie N,
      inner ℝ (zeitlinInvSu S A) B = inner ℝ A (zeitlinInvSu S B) := by
    intro A B
    simp only [SpecialUnitaryLie.inner_eq, zeitlinInvSu_val]
    have hL : hsInner (traceFree (S.inv A.val)) B.val = hsInner (S.inv A.val) B.val := by
      simp only [traceFree, sub_eq_add_neg, ← neg_smul]
      rw [hsInner_add_left, hsInner_scalar_left_of_trace_zero B.trace_zero, add_zero]
    have hR : hsInner A.val (traceFree (S.inv B.val)) = hsInner A.val (S.inv B.val) := by
      simp only [traceFree, sub_eq_add_neg, ← neg_smul]
      rw [hsInner_add_right, hsInner_scalar_right_of_trace_zero A.trace_zero, add_zero]
    rw [hL, hR, S.inv_selfAdj]
  have hpair_eq : ∀ A : SpecialUnitaryLie N,
      inner ℝ (zeitlinInvSu S A) (zeitlinLaplacianSu S A) = ‖A‖ ^ 2 := by
    intro A
    simp only [SpecialUnitaryLie.inner_eq, SpecialUnitaryLie.norm_sq_eq,
      zeitlinInvSu_val, zeitlinLaplacianSu_val]
    have htr_Δ : (skewProj (S.Δ A.val)).trace = 0 := skewProj_trace_zero (S.Δ_trace_zero A.val)
    have h1 : hsInner (traceFree (S.inv A.val)) (skewProj (S.Δ A.val)) =
        hsInner (S.inv A.val) (skewProj (S.Δ A.val)) := by
      simp only [traceFree, sub_eq_add_neg, ← neg_smul]
      rw [hsInner_add_left, hsInner_scalar_left_of_trace_zero htr_Δ, add_zero]
    rw [h1, hsInner_skew_skewProj_right (S.inv_skew A.val A.skew),
      S.hsInner_inv_laplacian_of_trace_zero A.trace_zero]
  exact
    { Δ_selfAdj := hΔ_sa
      Δ_posSemidef := hΔ_pos
      ψ_selfAdj := hψ_sa
      inv_nonneg := fun A => by rw [hpair_eq]; exact sq_nonneg ‖A‖
      inv_le_norm_sq := fun A => by rw [hpair_eq] }

/-- Lift any trace-zero `ViscousZeitlin N` (`N ≥ 1`) trajectory to a `ViscousEulerArnold`
system on the compact Lie algebra `su(N) = SpecialUnitaryLie N`. -/
def zeitlinToSuEulerArnold {N : ℕ} [NeZero N] (S : ViscousZeitlin N)
    (htr0 : (S.W 0).trace = 0) :
    ViscousEulerArnold (SpecialUnitaryLie N) where
  Δ := zeitlinLaplacianSu S
  ψ := zeitlinInvSu S
  ops := zeitlinSu_ops S
  ν := S.ν
  hν := S.hν
  W := fun t => ⟨S.W t, S.skew t, S.trace_zero_all htr0 t⟩
  eqn := by
    intro t
    let W_su : ℝ → SpecialUnitaryLie N := fun s => ⟨S.W s, S.skew s, S.trace_zero_all htr0 s⟩
    have hW_eq : W_su = fun s => SpecialUnitaryLie.projLinear N (S.W s) := by
      funext s
      apply SpecialUnitaryLie.ext
      change S.W s = traceFree (skewProj (S.W s))
      rw [skewProj_eq_self (S.skew s)]
      simp [traceFree, S.trace_zero_all htr0 s]
    let projCLM := (SpecialUnitaryLie.projLinear N).toContinuousLinearMap
    have hd : HasDerivAt (fun s => SpecialUnitaryLie.projLinear N (S.W s))
        (SpecialUnitaryLie.projLinear N
          (Whole.zeitlinField ℂ S.Δ S.inv (S.W t) - S.ν • S.Δ (S.W t))) t :=
      (projCLM.hasFDerivAt (x := S.W t)).comp_hasDerivAt t (S.eqn t)
    change HasDerivAt W_su
      (⁅zeitlinInvSu S (W_su t), W_su t⁆ - S.ν • zeitlinLaplacianSu S (W_su t)) t
    rw [← hW_eq] at hd
    convert hd using 1
    apply SpecialUnitaryLie.ext
    simp only [SpecialUnitaryLie.sub_val, SpecialUnitaryLie.bracket_val,
      SpecialUnitaryLie.smul_val, SpecialUnitaryLie.projLinear_val,
      zeitlinInvSu_val, zeitlinLaplacianSu_val, W_su, map_sub, map_smul]
    have hcomm_tf : traceFree (S.inv (S.W t)) * S.W t - S.W t * traceFree (S.inv (S.W t)) =
        Whole.zeitlinField ℂ S.Δ S.inv (S.W t) := by
      simp [traceFree, Whole.zeitlinField, sub_mul, mul_sub]
    have hzf_skew : (Whole.zeitlinField ℂ S.Δ S.inv (S.W t))ᴴ =
        -Whole.zeitlinField ℂ S.Δ S.inv (S.W t) := by
      simp only [Whole.zeitlinField, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        S.skew t, S.inv_skew (S.W t) (S.skew t)]
      noncomm_ring
    have hzf_tr : (Whole.zeitlinField ℂ S.Δ S.inv (S.W t)).trace = 0 := by
      unfold Whole.zeitlinField
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
    rw [hcomm_tf, skewProj_eq_self hzf_skew]
    have htf1 : traceFree (Whole.zeitlinField ℂ S.Δ S.inv (S.W t)) =
        Whole.zeitlinField ℂ S.Δ S.inv (S.W t) := by
      simp [traceFree, hzf_tr]
    have htf2 : traceFree (skewProj (S.Δ (S.W t))) = skewProj (S.Δ (S.W t)) := by
      simp [traceFree, skewProj_trace_zero (S.Δ_trace_zero (S.W t))]
    rw [htf1, htf2]

/-- Exact observable agreement between `S : ViscousZeitlin N` (with `tr(W 0) = 0`) and its
`su(N)` lift `zeitlinToSuEulerArnold S htr0`. -/
theorem zeitlinToSuEulerArnold_observables {N : ℕ} [NeZero N] (S : ViscousZeitlin N)
    (htr0 : (S.W 0).trace = 0) (t : ℝ) :
    ‖(zeitlinToSuEulerArnold S htr0).W t‖ ^ 2 = S.omega t ∧
    (zeitlinToSuEulerArnold S htr0).dissipationRate t = S.dissipationRate t := by
  refine ⟨?_, ?_⟩
  · rw [SpecialUnitaryLie.norm_sq_eq]
    rfl
  · unfold ViscousEulerArnold.dissipationRate ViscousZeitlin.dissipationRate
    congr 1
    simp only [zeitlinToSuEulerArnold, SpecialUnitaryLie.inner_eq,
      zeitlinInvSu_val, zeitlinLaplacianSu_val]
    have htr_Δ : (skewProj (S.Δ (S.W t))).trace = 0 :=
      skewProj_trace_zero (S.Δ_trace_zero (S.W t))
    simp only [traceFree, sub_eq_add_neg, ← neg_smul]
    rw [hsInner_add_left, hsInner_scalar_left_of_trace_zero htr_Δ, add_zero,
      hsInner_skew_skewProj_right (S.inv_skew (S.W t) (S.skew t))]

/-- **Goal 1 Corollary — `zeitlin_headline_from_compactType`:**
`RecordAnomaly.zeitlin_no_dissipative_anomaly` recovered directly as a corollary of the
abstract compact-type theorem `compactType_no_dissipative_anomaly` applied to `su(N)`. -/
theorem zeitlin_headline_from_compactType {Ω₀ : ℝ} (hΩ₀ : 0 ≤ Ω₀) :
    (∀ (N : ℕ) (S : ViscousZeitlin N),
      (S.W 0).trace = 0 → S.omega 0 ≤ Ω₀ →
      ∀ t, 0 ≤ t → 0 ≤ S.dissipationRate t ∧ S.dissipationRate t ≤ S.ν * Ω₀) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ (N : ℕ) (S : ViscousZeitlin N),
      (S.W 0).trace = 0 → S.omega 0 ≤ Ω₀ → S.ν < δ →
      ∀ t, 0 ≤ t → 0 ≤ S.dissipationRate t ∧ S.dissipationRate t < ε) := by
  have ⟨hbounds, hlim, _⟩ := compactType_no_dissipative_anomaly.{0} hΩ₀
  refine ⟨?_, ?_⟩
  · intro N S htr0 hinit t ht
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · have hW0 : S.W t = 0 := Subsingleton.elim _ _
      have hd0 : S.dissipationRate t = 0 := by
        simp [ViscousZeitlin.dissipationRate, hW0, hsInner_zero_left]
      rw [hd0]
      exact ⟨le_rfl, mul_nonneg S.hν hΩ₀⟩
    · have : NeZero N := ⟨hNpos.ne'⟩
      let E := zeitlinToSuEulerArnold S htr0
      have hobs0 := (zeitlinToSuEulerArnold_observables S htr0 0).1
      have hobst := (zeitlinToSuEulerArnold_observables S htr0 t).2
      rw [← hobst]
      exact (hbounds (SpecialUnitaryLie N) E (hobs0.trans_le hinit)).2.1 t ht
  · intro ε hε
    obtain ⟨δ, hδ, hδ_bound⟩ := hlim ε hε
    refine ⟨δ, hδ, fun N S htr0 hinit hνδ t ht => ?_⟩
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · have hW0 : S.W t = 0 := Subsingleton.elim _ _
      have hd0 : S.dissipationRate t = 0 := by
        simp [ViscousZeitlin.dissipationRate, hW0, hsInner_zero_left]
      rw [hd0]
      exact ⟨le_rfl, hε⟩
    · have : NeZero N := ⟨hNpos.ne'⟩
      let E := zeitlinToSuEulerArnold S htr0
      have hobs0 := (zeitlinToSuEulerArnold_observables S htr0 0).1
      have hobst := (zeitlinToSuEulerArnold_observables S htr0 t).2
      rw [← hobst]
      exact hδ_bound (SpecialUnitaryLie N) E (hobs0.trans_le hinit) hνδ t ht

/-- Double-commutator torus Laplacian restricted to `u(N)`. -/
def torusLaplacianUnitary {N : ℕ} [NeZero N] {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) :
    UnitaryLie N →ₗ[ℝ] UnitaryLie N where
  toFun A := ⟨Unification.ZeitlinIntegrators.doubleCommTorusLaplacian N ζ A.val, by
    rw [(doubleCommTorus_selfAdj_posSemidef hz).2.2 A.val, A.skew, map_neg]⟩
  map_add' A B := UnitaryLie.ext (map_add _ A.val B.val)
  map_smul' r A := UnitaryLie.ext
    (((Unification.ZeitlinIntegrators.doubleCommTorusLaplacian N ζ).restrictScalars ℝ).map_smul r A.val)

/-- Canonical trace-free torus pseudoinverse restricted to `u(N)`. -/
def torusInvUnitary {N : ℕ} [NeZero N] {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) :
    UnitaryLie N →ₗ[ℝ] UnitaryLie N where
  toFun A := ⟨doubleCommTorusInv hz A.val, by
    unfold doubleCommTorusInv
    rw [pseudoInv_conjTranspose _ _ _ _ (doubleCommTorus_selfAdj_posSemidef hz).2.2 A.val,
      A.skew, map_neg]⟩
  map_add' A B := UnitaryLie.ext (map_add _ A.val B.val)
  map_smul' r A := UnitaryLie.ext (((doubleCommTorusInv hz).restrictScalars ℝ).map_smul r A.val)

theorem torusUnitary_ops {N : ℕ} [NeZero N] {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) :
    EulerArnoldInverse (UnitaryLie N) (torusLaplacianUnitary hz) (torusInvUnitary hz) := by
  refine EulerArnoldInverse.of_orthogonalProj
    (fun A B => (doubleCommTorus_selfAdj_posSemidef hz).1 A.val B.val)
    (fun A => (doubleCommTorus_selfAdj_posSemidef hz).2.1 A.val)
    (fun A B => pseudoInv_selfAdj _ _ _ _ A.val B.val)
    fun A => ?_
  simp only [UnitaryLie.inner_eq, UnitaryLie.sub_val, torusInvUnitary, torusLaplacianUnitary,
    LinearMap.coe_mk, AddHom.coe_mk]
  have hp : doubleCommTorusInv hz
      (Unification.ZeitlinIntegrators.doubleCommTorusLaplacian N ζ A.val) = traceFree A.val :=
    pseudoInv_laplacian _ _ _ _ A.val
  rw [hp]
  have hres : A.val - traceFree A.val = (A.val.trace / (N : ℂ)) • (1 : Whole.Square N ℂ) := by
    simp [traceFree]
  rw [hres]
  exact hsInner_scalar_right_of_trace_zero (traceFree_trace A.val) _

/-- Lift `RecordAnomaly.doubleCommTorusSystem` (arbitrary trace, on `u(N)`) directly to a
`ViscousEulerArnold (UnitaryLie N)` system via `EulerArnoldInverse.of_orthogonalProj`. -/
def doubleCommTorusToUnitaryEulerArnold {N : ℕ} [NeZero N] {ζ : ℂ} (hz : IsPrimitiveRoot ζ N)
    (ν : ℝ) (hν : 0 ≤ ν) (W : ℝ → Whole.Square N ℂ)
    (hskew : ∀ t, (W t)ᴴ = -W t)
    (heqn : ∀ t, HasDerivAt W
      (Whole.zeitlinField ℂ (Unification.ZeitlinIntegrators.doubleCommTorusLaplacian N ζ)
        (doubleCommTorusInv hz) (W t) -
        ν • Unification.ZeitlinIntegrators.doubleCommTorusLaplacian N ζ (W t)) t) :
    ViscousEulerArnold (UnitaryLie N) where
  Δ := torusLaplacianUnitary hz
  ψ := torusInvUnitary hz
  ops := torusUnitary_ops hz
  ν := ν
  hν := hν
  W := fun t => ⟨W t, hskew t⟩
  eqn := by
    intro t
    let W_u : ℝ → UnitaryLie N := fun s => ⟨W s, hskew s⟩
    have hW_eq : W_u = fun s => UnitaryLie.projLinear N (W s) := by
      funext s
      exact UnitaryLie.ext (skewProj_eq_self (hskew s)).symm
    let projCLM := (UnitaryLie.projLinear N).toContinuousLinearMap
    have hd : HasDerivAt (fun s => UnitaryLie.projLinear N (W s))
        (UnitaryLie.projLinear N
          (Whole.zeitlinField ℂ (Unification.ZeitlinIntegrators.doubleCommTorusLaplacian N ζ)
            (doubleCommTorusInv hz) (W t) -
            ν • Unification.ZeitlinIntegrators.doubleCommTorusLaplacian N ζ (W t))) t :=
      (projCLM.hasFDerivAt (x := W t)).comp_hasDerivAt t (heqn t)
    change HasDerivAt W_u
      (⁅torusInvUnitary hz (W_u t), W_u t⁆ - ν • torusLaplacianUnitary hz (W_u t)) t
    rw [← hW_eq] at hd
    convert hd using 1
    apply UnitaryLie.ext
    simp only [UnitaryLie.sub_val, UnitaryLie.bracket_val, UnitaryLie.smul_val,
      UnitaryLie.projLinear_val, map_sub, map_smul, torusInvUnitary, torusLaplacianUnitary,
      LinearMap.coe_mk, AddHom.coe_mk, W_u]
    have hinv_skew : (doubleCommTorusInv hz (W t))ᴴ = -doubleCommTorusInv hz (W t) := by
      unfold doubleCommTorusInv
      rw [pseudoInv_conjTranspose _ _ _ _ (doubleCommTorus_selfAdj_posSemidef hz).2.2 (W t),
        hskew t, map_neg]
    have hzf : (Whole.zeitlinField ℂ
        (Unification.ZeitlinIntegrators.doubleCommTorusLaplacian N ζ)
        (doubleCommTorusInv hz) (W t))ᴴ =
      -Whole.zeitlinField ℂ
        (Unification.ZeitlinIntegrators.doubleCommTorusLaplacian N ζ)
        (doubleCommTorusInv hz) (W t) := by
      simp only [Whole.zeitlinField, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        hskew t, hinv_skew]
      noncomm_ring
    have hΔw : (Unification.ZeitlinIntegrators.doubleCommTorusLaplacian N ζ (W t))ᴴ =
        -Unification.ZeitlinIntegrators.doubleCommTorusLaplacian N ζ (W t) := by
      rw [(doubleCommTorus_selfAdj_posSemidef hz).2.2 (W t), hskew t, map_neg]
    rw [skewProj_eq_self hzf, skewProj_eq_self hΔw]
    rfl

/-- **Concrete torus corollary via `UnitaryLie N`:**
`RecordAnomaly.doubleCommTorus_no_dissipative_anomaly` recovered directly from the abstract
compact-type Euler–Arnold theorems on `u(N)`. -/
theorem doubleCommTorus_from_compactType {N : ℕ} [NeZero N] {ζ : ℂ} (hz : IsPrimitiveRoot ζ N)
    (ν : ℝ) (hν : 0 ≤ ν) (W : ℝ → Whole.Square N ℂ)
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
  let E := doubleCommTorusToUnitaryEulerArnold hz ν hν W hskew heqn
  have homega : S.omega = fun s => ‖E.W s‖ ^ 2 := by
    funext s
    exact (UnitaryLie.norm_sq_eq (E.W s)).symm
  have henergy : S.energy = E.energy := by funext _; rfl
  have hdiss : S.dissipationRate = E.dissipationRate := by funext _; rfl
  rw [homega, henergy, hdiss]
  exact ⟨E.casimir_norm_dissipates.2.2, E.energy_hasDerivAt, fun t ht => E.dissipationRate_le_initial ht⟩

end ZeitlinInstantiation

/-! ## Part 4: Non-Compact Semidirect-Product Closures (`L ⋉ V_ab`, `se(3)`, `su(N) ⋉ u(N)_ab`) -/

section NonCompactSemidirect

/-- Semidirect product `L ⋉ V_ab` of a real Lie algebra `L` acting on an abelian ideal `V`
(`⁅(x₁, v₁), (x₂, v₂)⁆ = (⁅x₁, x₂⁆, ⁅x₁, v₂⁆ - ⁅x₂, v₁⁆)`). -/
@[ext]
structure AbelianSemidirect (L V : Type*) where
  act : L
  adv : V

namespace AbelianSemidirect

section Algebra
variable {L V : Type*} [LieRing L] [LieAlgebra ℝ L]
variable [AddCommGroup V] [Module ℝ V] [LieRingModule L V] [LieModule ℝ L V]

instance : Zero (AbelianSemidirect L V) := ⟨⟨0, 0⟩⟩
instance : Add (AbelianSemidirect L V) := ⟨fun p q => ⟨p.act + q.act, p.adv + q.adv⟩⟩
instance : Neg (AbelianSemidirect L V) := ⟨fun p => ⟨-p.act, -p.adv⟩⟩
instance : Sub (AbelianSemidirect L V) := ⟨fun p q => ⟨p.act - q.act, p.adv - q.adv⟩⟩
instance : SMul ℕ (AbelianSemidirect L V) := ⟨fun n p => ⟨n • p.act, n • p.adv⟩⟩
instance : SMul ℤ (AbelianSemidirect L V) := ⟨fun z p => ⟨z • p.act, z • p.adv⟩⟩
instance : SMul ℝ (AbelianSemidirect L V) := ⟨fun r p => ⟨r • p.act, r • p.adv⟩⟩

@[simp] lemma zero_act : (0 : AbelianSemidirect L V).act = 0 := rfl
@[simp] lemma zero_adv : (0 : AbelianSemidirect L V).adv = 0 := rfl
@[simp] lemma add_act (p q : AbelianSemidirect L V) : (p + q).act = p.act + q.act := rfl
@[simp] lemma add_adv (p q : AbelianSemidirect L V) : (p + q).adv = p.adv + q.adv := rfl
@[simp] lemma neg_act (p : AbelianSemidirect L V) : (-p).act = -p.act := rfl
@[simp] lemma neg_adv (p : AbelianSemidirect L V) : (-p).adv = -p.adv := rfl
@[simp] lemma sub_act (p q : AbelianSemidirect L V) : (p - q).act = p.act - q.act := rfl
@[simp] lemma sub_adv (p q : AbelianSemidirect L V) : (p - q).adv = p.adv - q.adv := rfl
@[simp] lemma nsmul_act (n : ℕ) (p : AbelianSemidirect L V) : (n • p).act = n • p.act := rfl
@[simp] lemma nsmul_adv (n : ℕ) (p : AbelianSemidirect L V) : (n • p).adv = n • p.adv := rfl
@[simp] lemma zsmul_act (z : ℤ) (p : AbelianSemidirect L V) : (z • p).act = z • p.act := rfl
@[simp] lemma zsmul_adv (z : ℤ) (p : AbelianSemidirect L V) : (z • p).adv = z • p.adv := rfl
@[simp] lemma smul_act (r : ℝ) (p : AbelianSemidirect L V) : (r • p).act = r • p.act := rfl
@[simp] lemma smul_adv (r : ℝ) (p : AbelianSemidirect L V) : (r • p).adv = r • p.adv := rfl

instance : AddCommGroup (AbelianSemidirect L V) where
  add_assoc _ _ _ := AbelianSemidirect.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := AbelianSemidirect.ext (zero_add _) (zero_add _)
  add_zero _ := AbelianSemidirect.ext (add_zero _) (add_zero _)
  nsmul := (· • ·)
  nsmul_zero _ := AbelianSemidirect.ext (zero_smul ℕ _) (zero_smul ℕ _)
  nsmul_succ n _ := AbelianSemidirect.ext (succ_nsmul _ n) (succ_nsmul _ n)
  zsmul := (· • ·)
  zsmul_zero' _ := AbelianSemidirect.ext (zero_smul ℤ _) (zero_smul ℤ _)
  zsmul_succ' n _ :=
    AbelianSemidirect.ext (SubNegMonoid.zsmul_succ' n _) (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ :=
    AbelianSemidirect.ext (SubNegMonoid.zsmul_neg' n _) (SubNegMonoid.zsmul_neg' n _)
  neg_add_cancel _ := AbelianSemidirect.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := AbelianSemidirect.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := AbelianSemidirect.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

instance : Module ℝ (AbelianSemidirect L V) where
  one_smul _ := AbelianSemidirect.ext (one_smul ℝ _) (one_smul ℝ _)
  mul_smul r s _ := AbelianSemidirect.ext (mul_smul r s _) (mul_smul r s _)
  smul_zero r := AbelianSemidirect.ext (smul_zero r) (smul_zero r)
  smul_add r _ _ := AbelianSemidirect.ext (smul_add r _ _) (smul_add r _ _)
  add_smul r s _ := AbelianSemidirect.ext (add_smul r s _) (add_smul r s _)
  zero_smul _ := AbelianSemidirect.ext (zero_smul ℝ _) (zero_smul ℝ _)

instance : Bracket (AbelianSemidirect L V) (AbelianSemidirect L V) where
  bracket p q := ⟨⁅p.act, q.act⁆, ⁅p.act, q.adv⁆ - ⁅q.act, p.adv⁆⟩

@[simp] lemma bracket_act (p q : AbelianSemidirect L V) :
    ⁅p, q⁆.act = ⁅p.act, q.act⁆ := rfl

@[simp] lemma bracket_adv (p q : AbelianSemidirect L V) :
    ⁅p, q⁆.adv = ⁅p.act, q.adv⁆ - ⁅q.act, p.adv⁆ := rfl

instance : LieRing (AbelianSemidirect L V) where
  add_lie p q r := AbelianSemidirect.ext (by simp [add_lie]) (by simp [add_lie, lie_add]; abel)
  lie_add p q r := AbelianSemidirect.ext (by simp [lie_add]) (by simp [add_lie, lie_add]; abel)
  lie_self p := AbelianSemidirect.ext (by simp) (by simp)
  leibniz_lie p q r :=
    AbelianSemidirect.ext (leibniz_lie p.act q.act r.act)
      (by simp only [bracket_act, bracket_adv, add_adv, lie_sub, lie_lie]; abel)

instance : LieAlgebra ℝ (AbelianSemidirect L V) where
  lie_smul r p q :=
    AbelianSemidirect.ext (by simp [lie_smul]) (by simp [lie_smul, smul_lie, smul_sub])

end Algebra
end AbelianSemidirect

/-- **General abelian-ideal obstruction (`semidirect_adInvariant_vanishes_on_derived`):**
On any semidirect product `L ⋉ V_ab`, every ad-invariant bilinear form `Φ` vanishes identically
between `(0, ⁅x, v⁆)` and `(0, w)` for all `x : L`, `v w : V`. -/
theorem semidirect_adInvariant_vanishes_on_derived
    {L V : Type*} [LieRing L] [LieAlgebra ℝ L]
    [AddCommGroup V] [Module ℝ V] [LieRingModule L V] [LieModule ℝ L V]
    (Φ : LinearMap.BilinForm ℝ (AbelianSemidirect L V))
    (had : ∀ p q r : AbelianSemidirect L V, Φ ⁅p, q⁆ r + Φ q ⁅p, r⁆ = 0)
    (x : L) (v w : V) :
    Φ ⟨0, ⁅x, v⁆⟩ ⟨0, w⟩ = 0 := by
  let pv : AbelianSemidirect L V := ⟨0, v⟩
  let qx : AbelianSemidirect L V := ⟨x, 0⟩
  let rw0 : AbelianSemidirect L V := ⟨0, w⟩
  let target : AbelianSemidirect L V := ⟨0, ⁅x, v⁆⟩
  have h := had pv qx rw0
  have hb1 : ⁅pv, qx⁆ = -target :=
    AbelianSemidirect.ext (by simp [pv, qx, target]) (by simp [pv, qx, target])
  have hb2 : ⁅pv, rw0⁆ = 0 :=
    AbelianSemidirect.ext (by simp [pv, rw0]) (by simp [pv, rw0])
  rw [hb1, hb2, map_neg, LinearMap.neg_apply, map_zero, add_zero, neg_eq_zero] at h
  exact h

/-- **No positive-definite ad-invariant bilinear form on `L ⋉ V_ab`:**
Whenever `L` acts non-trivially on `V` (`∃ x v, ⁅x, v⁆ ≠ 0`), `(0, ⁅x, v⁆)` is a nonzero
isotropic vector for *every* ad-invariant bilinear form `Φ`, so no positive-definite
ad-invariant form exists. -/
theorem semidirect_no_posDef_adInvariant
    {L V : Type*} [LieRing L] [LieAlgebra ℝ L]
    [AddCommGroup V] [Module ℝ V] [LieRingModule L V] [LieModule ℝ L V]
    (hact : ∃ (x : L) (v : V), ⁅x, v⁆ ≠ 0)
    (Φ : LinearMap.BilinForm ℝ (AbelianSemidirect L V))
    (had : ∀ p q r : AbelianSemidirect L V, Φ ⁅p, q⁆ r + Φ q ⁅p, r⁆ = 0) :
    ∃ p : AbelianSemidirect L V, p ≠ 0 ∧ Φ p p = 0 := by
  obtain ⟨x, v, hxv⟩ := hact
  refine ⟨⟨0, ⁅x, v⁆⟩, ?_, semidirect_adInvariant_vanishes_on_derived Φ had x v ⁅x, v⁆⟩
  intro h0
  exact hxv (congrArg AbelianSemidirect.adv h0)

/-! ### Small Real Prototype: `se(3) = so(3) ⋉ ℝ³` (`Se3Lie`) -/

/-- Three-dimensional real cross product `u × v` on `Fin 3 → ℝ`. -/
def realCross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Three-dimensional real dot product `u · v` on `Fin 3 → ℝ`. -/
def realDot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- The three-dimensional rotation Lie algebra `so(3)` on `Fin 3 → ℝ`. -/
@[ext]
structure So3Lie where
  vec : Fin 3 → ℝ

namespace So3Lie

instance : Zero So3Lie := ⟨⟨0⟩⟩
instance : Add So3Lie := ⟨fun u v => ⟨u.vec + v.vec⟩⟩
instance : Neg So3Lie := ⟨fun u => ⟨-u.vec⟩⟩
instance : Sub So3Lie := ⟨fun u v => ⟨u.vec - v.vec⟩⟩
instance : SMul ℕ So3Lie := ⟨fun n u => ⟨n • u.vec⟩⟩
instance : SMul ℤ So3Lie := ⟨fun z u => ⟨z • u.vec⟩⟩
instance : SMul ℝ So3Lie := ⟨fun r u => ⟨r • u.vec⟩⟩

@[simp] lemma zero_vec : (0 : So3Lie).vec = 0 := rfl
@[simp] lemma add_vec (u v : So3Lie) : (u + v).vec = u.vec + v.vec := rfl
@[simp] lemma neg_vec (u : So3Lie) : (-u).vec = -u.vec := rfl
@[simp] lemma sub_vec (u v : So3Lie) : (u - v).vec = u.vec - v.vec := rfl
@[simp] lemma nsmul_vec (n : ℕ) (u : So3Lie) : (n • u).vec = n • u.vec := rfl
@[simp] lemma zsmul_vec (z : ℤ) (u : So3Lie) : (z • u).vec = z • u.vec := rfl
@[simp] lemma smul_vec (r : ℝ) (u : So3Lie) : (r • u).vec = r • u.vec := rfl

instance : AddCommGroup So3Lie where
  add_assoc _ _ _ := So3Lie.ext (add_assoc _ _ _)
  zero_add _ := So3Lie.ext (zero_add _)
  add_zero _ := So3Lie.ext (add_zero _)
  nsmul := (· • ·)
  nsmul_zero _ := So3Lie.ext (zero_smul ℕ _)
  nsmul_succ n _ := So3Lie.ext (succ_nsmul _ n)
  zsmul := (· • ·)
  zsmul_zero' _ := So3Lie.ext (zero_smul ℤ _)
  zsmul_succ' n _ := So3Lie.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := So3Lie.ext (SubNegMonoid.zsmul_neg' n _)
  neg_add_cancel _ := So3Lie.ext (neg_add_cancel _)
  add_comm _ _ := So3Lie.ext (add_comm _ _)
  sub_eq_add_neg _ _ := So3Lie.ext (sub_eq_add_neg _ _)

instance : Module ℝ So3Lie where
  one_smul _ := So3Lie.ext (one_smul ℝ _)
  mul_smul r s _ := So3Lie.ext (mul_smul r s _)
  smul_zero r := So3Lie.ext (smul_zero r)
  smul_add r _ _ := So3Lie.ext (smul_add r _ _)
  add_smul r s _ := So3Lie.ext (add_smul r s _)
  zero_smul _ := So3Lie.ext (zero_smul ℝ _)

instance : Bracket So3Lie So3Lie where
  bracket u v := ⟨realCross3 u.vec v.vec⟩

@[simp] lemma bracket_vec (u v : So3Lie) : ⁅u, v⁆.vec = realCross3 u.vec v.vec := rfl

instance : LieRing So3Lie where
  add_lie a b c := So3Lie.ext (by funext i; fin_cases i <;> simp [realCross3] <;> ring)
  lie_add a b c := So3Lie.ext (by funext i; fin_cases i <;> simp [realCross3] <;> ring)
  lie_self a := So3Lie.ext (by funext i; fin_cases i <;> simp [realCross3] <;> ring)
  leibniz_lie a b c := So3Lie.ext (by funext i; fin_cases i <;> simp [realCross3] <;> ring)

instance : LieAlgebra ℝ So3Lie where
  lie_smul r a b := So3Lie.ext (by funext i; fin_cases i <;> simp [realCross3] <;> ring)

instance : Bracket So3Lie (Fin 3 → ℝ) where
  bracket u v := realCross3 u.vec v

@[simp] lemma act_apply (u : So3Lie) (v : Fin 3 → ℝ) : ⁅u, v⁆ = realCross3 u.vec v := rfl

instance : LieRingModule So3Lie (Fin 3 → ℝ) where
  add_lie a b v := by funext i; fin_cases i <;> simp [realCross3] <;> ring
  lie_add a v w := by funext i; fin_cases i <;> simp [realCross3] <;> ring
  leibniz_lie a b v := by funext i; fin_cases i <;> simp [realCross3] <;> ring

instance : LieModule ℝ So3Lie (Fin 3 → ℝ) where
  smul_lie r a v := by funext i; fin_cases i <;> simp [realCross3] <;> ring
  lie_smul r a v := by funext i; fin_cases i <;> simp [realCross3] <;> ring

end So3Lie

/-- The six-dimensional Euclidean Lie algebra `se(3) = so(3) ⋉ ℝ³`, prototype of Kirchhoff /
heavy-top / 3D axisymmetric swirl coupling. -/
abbrev Se3Lie := AbelianSemidirect So3Lie (Fin 3 → ℝ)

namespace Se3Lie

instance innerCore : InnerProductSpace.Core ℝ Se3Lie where
  inner x y := realDot3 x.act.vec y.act.vec + realDot3 x.adv y.adv
  conj_inner_symm x y := by simp [realDot3]; ring
  re_inner_nonneg x := by
    simp only [RCLike.re_to_real, realDot3]
    nlinarith [sq_nonneg (x.act.vec 0), sq_nonneg (x.act.vec 1), sq_nonneg (x.act.vec 2),
      sq_nonneg (x.adv 0), sq_nonneg (x.adv 1), sq_nonneg (x.adv 2)]
  add_left x y z := by simp [realDot3]; ring
  smul_left x y r := by simp [realDot3]; ring
  definite x h := by
    simp only [realDot3] at h
    have hsq0 : ∀ a : ℝ, a ^ 2 ≤ 0 → a = 0 := fun a ha =>
      sq_eq_zero_iff.mp (le_antisymm ha (sq_nonneg a))
    have hr0 : x.act.vec 0 = 0 := hsq0 _ (by
      nlinarith [sq_nonneg (x.act.vec 1), sq_nonneg (x.act.vec 2),
        sq_nonneg (x.adv 0), sq_nonneg (x.adv 1), sq_nonneg (x.adv 2)])
    have hr1 : x.act.vec 1 = 0 := hsq0 _ (by
      nlinarith [sq_nonneg (x.act.vec 0), sq_nonneg (x.act.vec 2),
        sq_nonneg (x.adv 0), sq_nonneg (x.adv 1), sq_nonneg (x.adv 2)])
    have hr2 : x.act.vec 2 = 0 := hsq0 _ (by
      nlinarith [sq_nonneg (x.act.vec 0), sq_nonneg (x.act.vec 1),
        sq_nonneg (x.adv 0), sq_nonneg (x.adv 1), sq_nonneg (x.adv 2)])
    have ha0 : x.adv 0 = 0 := hsq0 _ (by
      nlinarith [sq_nonneg (x.act.vec 0), sq_nonneg (x.act.vec 1), sq_nonneg (x.act.vec 2),
        sq_nonneg (x.adv 1), sq_nonneg (x.adv 2)])
    have ha1 : x.adv 1 = 0 := hsq0 _ (by
      nlinarith [sq_nonneg (x.act.vec 0), sq_nonneg (x.act.vec 1), sq_nonneg (x.act.vec 2),
        sq_nonneg (x.adv 0), sq_nonneg (x.adv 2)])
    have ha2 : x.adv 2 = 0 := hsq0 _ (by
      nlinarith [sq_nonneg (x.act.vec 0), sq_nonneg (x.act.vec 1), sq_nonneg (x.act.vec 2),
        sq_nonneg (x.adv 0), sq_nonneg (x.adv 1)])
    refine AbelianSemidirect.ext (So3Lie.ext (funext fun i => ?_)) (funext fun i => ?_)
    · fin_cases i <;> assumption
    · fin_cases i <;> assumption

instance : NormedAddCommGroup Se3Lie :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

instance : InnerProductSpace ℝ Se3Lie :=
  InnerProductSpace.ofCore _

@[simp] theorem inner_eq (x y : Se3Lie) :
    inner ℝ x y = realDot3 x.act.vec y.act.vec + realDot3 x.adv y.adv := rfl

theorem norm_sq_eq (x : Se3Lie) :
    ‖x‖ ^ 2 = realDot3 x.act.vec x.act.vec + realDot3 x.adv x.adv := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]

/-- Linear embedding of `Se3Lie` into `(Fin 3 → ℝ) × (Fin 3 → ℝ)`. -/
def toCoordLinear : Se3Lie →ₗ[ℝ] (Fin 3 → ℝ) × (Fin 3 → ℝ) where
  toFun x := (x.act.vec, x.adv)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : FiniteDimensional ℝ Se3Lie :=
  FiniteDimensional.of_injective toCoordLinear fun _ _ h => by
    injection h with h1 h2
    exact AbelianSemidirect.ext (So3Lie.ext h1) h2

/-- The symmetric cross (helicity) bilinear form `ω₁ · b₂ + b₁ · ω₂` on `se(3)`. -/
def crossForm : LinearMap.BilinForm ℝ Se3Lie :=
  LinearMap.mk₂ ℝ (fun x y => realDot3 x.act.vec y.adv + realDot3 x.adv y.act.vec)
    (fun x y z => by simp [realDot3]; ring)
    (fun r x y => by simp [realDot3]; ring)
    (fun x y z => by simp [realDot3]; ring)
    (fun r x y => by simp [realDot3]; ring)

/-- Quadratic cross Casimir (helicity) `ω · b` on `se(3)`. -/
def crossCasimir (x : Se3Lie) : ℝ := realDot3 x.act.vec x.adv

/-- Pullback `ω₁ · ω₂` of the `so(3)` invariant form to `se(3)`. -/
def rotForm : LinearMap.BilinForm ℝ Se3Lie :=
  LinearMap.mk₂ ℝ (fun x y => realDot3 x.act.vec y.act.vec)
    (fun x y z => by simp [realDot3]; ring)
    (fun r x y => by simp [realDot3]; ring)
    (fun x y z => by simp [realDot3]; ring)
    (fun r x y => by simp [realDot3]; ring)

/-- `crossForm` is symmetric and ad-invariant on `se(3)`. -/
theorem crossForm_adInvariant :
    (∀ x y : Se3Lie, crossForm x y = crossForm y x) ∧
    (∀ x y z : Se3Lie, crossForm ⁅x, y⁆ z + crossForm y ⁅x, z⁆ = 0) := by
  refine ⟨fun x y => by simp [crossForm, realDot3]; ring, fun x y z => ?_⟩
  simp [crossForm, realDot3, realCross3]
  ring

/-- `crossCasimir` is strictly indefinite: it takes strictly positive, strictly negative, and
nonzero-argument zero values. -/
theorem crossCasimir_indefinite :
    (∃ xpos : Se3Lie, 0 < crossCasimir xpos) ∧
    (∃ xneg : Se3Lie, crossCasimir xneg < 0) ∧
    (∃ xzero : Se3Lie, xzero ≠ 0 ∧ crossCasimir xzero = 0) := by
  refine ⟨⟨⟨⟨![1, 0, 0]⟩, ![1, 0, 0]⟩, ?_⟩,
    ⟨⟨⟨![1, 0, 0]⟩, ![-1, 0, 0]⟩, ?_⟩,
    ⟨⟨⟨0⟩, ![1, 0, 0]⟩, ?_, ?_⟩⟩
  · simp [crossCasimir, realDot3]
  · simp [crossCasimir, realDot3]
  · intro h
    have hv : (![1, 0, 0] : Fin 3 → ℝ) 0 = 0 := congrFun (congrArg AbelianSemidirect.adv h) 0
    norm_num at hv
  · simp [crossCasimir, realDot3]

/-- The standard Euclidean inner product on `se(3)` is NOT ad-invariant. -/
theorem not_adInvariantInner : ¬ AdInvariantInner Se3Lie := by
  intro had
  let p : Se3Lie := ⟨⟨0⟩, ![0, 1, 0]⟩
  let q : Se3Lie := ⟨⟨![1, 0, 0]⟩, 0⟩
  let r : Se3Lie := ⟨⟨0⟩, ![0, 0, 1]⟩
  have h := AdInvariantInner.ad_invariant p q r
  simp [p, q, r, inner_eq, realDot3, realCross3] at h

private lemma se3_ext (x y : Se3Lie)
    (ha : ∀ i : Fin 3, x.act.vec i = y.act.vec i)
    (hb : ∀ i : Fin 3, x.adv i = y.adv i) :
    x = y :=
  AbelianSemidirect.ext (So3Lie.ext (funext ha)) (funext hb)

/-- **Exact classification of ad-invariant symmetric bilinear forms on `se(3)`:**
Every symmetric ad-invariant bilinear form `Φ` on `Se3Lie` has the two-parameter form
`Φ = α • rotForm + β • crossForm`. In particular, if `Φ` vanishes on `so(3)`, it is a scalar
multiple `β • crossForm` of the indefinite pairing; if `β = 0` it is degenerate; if `β ≠ 0`
it takes both positive and negative values; and no ad-invariant form is positive-definite. -/
theorem se3_adInvariant_symm_eq (Φ : LinearMap.BilinForm ℝ Se3Lie)
    (hsym : ∀ x y : Se3Lie, Φ x y = Φ y x)
    (had : ∀ x y z : Se3Lie, Φ ⁅x, y⁆ z + Φ y ⁅x, z⁆ = 0) :
    ∃ α β : ℝ, ∀ x y : Se3Lie, Φ x y = α * rotForm x y + β * crossForm x y := by
  let r0 : Se3Lie := ⟨⟨![1, 0, 0]⟩, 0⟩
  let r1 : Se3Lie := ⟨⟨![0, 1, 0]⟩, 0⟩
  let r2 : Se3Lie := ⟨⟨![0, 0, 1]⟩, 0⟩
  let t0 : Se3Lie := ⟨⟨0⟩, ![1, 0, 0]⟩
  let t1 : Se3Lie := ⟨⟨0⟩, ![0, 1, 0]⟩
  let t2 : Se3Lie := ⟨⟨0⟩, ![0, 0, 1]⟩
  have h_br_r0_r1 : ⁅r0, r1⁆ = r2 := se3_ext _ _
    (fun i => by fin_cases i <;> simp [r0, r1, r2, realCross3])
    (fun i => by fin_cases i <;> simp [r0, r1, r2])
  have h_br_r1_r2 : ⁅r1, r2⁆ = r0 := se3_ext _ _
    (fun i => by fin_cases i <;> simp [r1, r2, r0, realCross3])
    (fun i => by fin_cases i <;> simp [r1, r2, r0])
  have h_br_r2_r0 : ⁅r2, r0⁆ = r1 := se3_ext _ _
    (fun i => by fin_cases i <;> simp [r2, r0, r1, realCross3])
    (fun i => by fin_cases i <;> simp [r2, r0, r1])
  have h_br_t2_r0 : ⁅t2, r0⁆ = t1 := se3_ext _ _
    (fun i => by fin_cases i <;> simp [t2, r0, t1, realCross3])
    (fun i => by fin_cases i <;> simp [t2, r0, t1, realCross3])
  have h_br_t2_r1 : ⁅t2, r1⁆ = -t0 := se3_ext _ _
    (fun i => by fin_cases i <;> simp [t2, r1, t0, realCross3])
    (fun i => by fin_cases i <;> simp [t2, r1, t0, realCross3])
  have h_br_t0_r1 : ⁅t0, r1⁆ = t2 := se3_ext _ _
    (fun i => by fin_cases i <;> simp [t0, r1, t2, realCross3])
    (fun i => by fin_cases i <;> simp [t0, r1, t2, realCross3])
  have h_br_t0_r2 : ⁅t0, r2⁆ = -t1 := se3_ext _ _
    (fun i => by fin_cases i <;> simp [t0, r2, t1, realCross3])
    (fun i => by fin_cases i <;> simp [t0, r2, t1, realCross3])
  have h_br_t1_r2 : ⁅t1, r2⁆ = t0 := se3_ext _ _
    (fun i => by fin_cases i <;> simp [t1, r2, t0, realCross3])
    (fun i => by fin_cases i <;> simp [t1, r2, t0, realCross3])
  have h_br_t1_r0 : ⁅t1, r0⁆ = -t2 := se3_ext _ _
    (fun i => by fin_cases i <;> simp [t1, r0, t2, realCross3])
    (fun i => by fin_cases i <;> simp [t1, r0, t2, realCross3])
  have htt : ∀ v w : Fin 3 → ℝ, Φ ⟨⟨0⟩, v⟩ ⟨⟨0⟩, w⟩ = 0 := by
    intro v w
    have hv : (⟨⟨0⟩, v⟩ : Se3Lie) = v 0 • t0 + v 1 • t1 + v 2 • t2 :=
      se3_ext _ _ (fun _ => by simp [t0, t1, t2]) (fun i => by fin_cases i <;> simp [t0, t1, t2])
    have ht0w : Φ t0 ⟨⟨0⟩, w⟩ = 0 := by
      have heq : (⟨0, ⁅(⟨![0, 1, 0]⟩ : So3Lie), (![0, 0, 1] : Fin 3 → ℝ)⁆⟩ : Se3Lie) = t0 :=
        se3_ext _ _ (fun _ => rfl) (fun i => by fin_cases i <;> simp [t0, realCross3])
      rw [← heq]
      exact semidirect_adInvariant_vanishes_on_derived Φ had ⟨![0, 1, 0]⟩ ![0, 0, 1] w
    have ht1w : Φ t1 ⟨⟨0⟩, w⟩ = 0 := by
      have heq : (⟨0, ⁅(⟨![0, 0, 1]⟩ : So3Lie), (![1, 0, 0] : Fin 3 → ℝ)⁆⟩ : Se3Lie) = t1 :=
        se3_ext _ _ (fun _ => rfl) (fun i => by fin_cases i <;> simp [t1, realCross3])
      rw [← heq]
      exact semidirect_adInvariant_vanishes_on_derived Φ had ⟨![0, 0, 1]⟩ ![1, 0, 0] w
    have ht2w : Φ t2 ⟨⟨0⟩, w⟩ = 0 := by
      have heq : (⟨0, ⁅(⟨![1, 0, 0]⟩ : So3Lie), (![0, 1, 0] : Fin 3 → ℝ)⁆⟩ : Se3Lie) = t2 :=
        se3_ext _ _ (fun _ => rfl) (fun i => by fin_cases i <;> simp [t2, realCross3])
      rw [← heq]
      exact semidirect_adInvariant_vanishes_on_derived Φ had ⟨![1, 0, 0]⟩ ![0, 1, 0] w
    rw [hv, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      map_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, ht0w, ht1w, ht2w]
    ring
  have h_rt_01 : Φ r0 t1 = 0 := by
    have h := had t2 r0 r0
    simp only [h_br_t2_r0, hsym t1 r0] at h; linarith
  have h_rt_02 : Φ r0 t2 = 0 := by
    have h := had t1 r0 r0
    simp only [h_br_t1_r0, map_neg, LinearMap.neg_apply, hsym t2 r0] at h; linarith
  have h_rt_12 : Φ r1 t2 = 0 := by
    have h := had t0 r1 r1
    simp only [h_br_t0_r1, hsym t2 r1] at h; linarith
  have h_rt_10 : Φ r1 t0 = 0 := by
    have h := had t2 r1 r1
    simp only [h_br_t2_r1, map_neg, LinearMap.neg_apply, hsym t0 r1] at h; linarith
  have h_rt_20 : Φ r2 t0 = 0 := by
    have h := had t1 r2 r2
    simp only [h_br_t1_r2, hsym t0 r2] at h; linarith
  have h_rt_21 : Φ r2 t1 = 0 := by
    have h := had t0 r2 r2
    simp only [h_br_t0_r2, map_neg, LinearMap.neg_apply, hsym t1 r2] at h; linarith
  have h_rt_11 : Φ r1 t1 = Φ r0 t0 := by
    have h := had t2 r0 r1
    simp only [h_br_t2_r0, h_br_t2_r1, map_neg, hsym t1 r1] at h; linarith
  have h_rt_22 : Φ r2 t2 = Φ r0 t0 := by
    have h := had t1 r2 r0
    simp only [h_br_t1_r2, h_br_t1_r0, map_neg, hsym t0 r0] at h; linarith
  have h_rr_01 : Φ r0 r1 = 0 := by
    have h := had r2 r0 r0
    simp only [h_br_r2_r0, hsym r1 r0] at h; linarith
  have h_rr_02 : Φ r0 r2 = 0 := by
    have h := had r1 r0 r0
    have hb : ⁅r1, r0⁆ = -r2 := by rw [IsRealLieAlgebra.lie_skew r1 r0, h_br_r0_r1]
    simp only [hb, map_neg, LinearMap.neg_apply, hsym r2 r0] at h; linarith
  have h_rr_12 : Φ r1 r2 = 0 := by
    have h := had r0 r1 r1
    simp only [h_br_r0_r1, hsym r2 r1] at h; linarith
  have h_rr_11 : Φ r1 r1 = Φ r0 r0 := by
    have h := had r2 r0 r1
    have hb : ⁅r2, r1⁆ = -r0 := by rw [IsRealLieAlgebra.lie_skew r2 r1, h_br_r1_r2]
    simp only [h_br_r2_r0, hb, map_neg] at h; linarith
  have h_rr_22 : Φ r2 r2 = Φ r0 r0 := by
    have h := had r1 r2 r0
    have hb : ⁅r1, r0⁆ = -r2 := by rw [IsRealLieAlgebra.lie_skew r1 r0, h_br_r0_r1]
    simp only [h_br_r1_r2, hb, map_neg] at h; linarith
  refine ⟨Φ r0 r0, Φ r0 t0, fun x y => ?_⟩
  have hx : x = (x.act.vec 0 • r0 + x.act.vec 1 • r1 + x.act.vec 2 • r2) + ⟨⟨0⟩, x.adv⟩ :=
    se3_ext _ _ (fun i => by fin_cases i <;> simp [r0, r1, r2])
      (fun i => by fin_cases i <;> simp [r0, r1, r2])
  have hy : y = (y.act.vec 0 • r0 + y.act.vec 1 • r1 + y.act.vec 2 • r2) + ⟨⟨0⟩, y.adv⟩ :=
    se3_ext _ _ (fun i => by fin_cases i <;> simp [r0, r1, r2])
      (fun i => by fin_cases i <;> simp [r0, r1, r2])
  have hadv_r0 : ∀ w : Fin 3 → ℝ, Φ r0 ⟨⟨0⟩, w⟩ = w 0 * Φ r0 t0 := by
    intro w
    have hw : (⟨⟨0⟩, w⟩ : Se3Lie) = w 0 • t0 + w 1 • t1 + w 2 • t2 :=
      se3_ext _ _ (fun _ => by simp [t0, t1, t2]) (fun i => by fin_cases i <;> simp [t0, t1, t2])
    rw [hw, map_add, map_add, map_smul, map_smul, map_smul, h_rt_01, h_rt_02]
    simp
  have hadv_r1 : ∀ w : Fin 3 → ℝ, Φ r1 ⟨⟨0⟩, w⟩ = w 1 * Φ r0 t0 := by
    intro w
    have hw : (⟨⟨0⟩, w⟩ : Se3Lie) = w 0 • t0 + w 1 • t1 + w 2 • t2 :=
      se3_ext _ _ (fun _ => by simp [t0, t1, t2]) (fun i => by fin_cases i <;> simp [t0, t1, t2])
    rw [hw, map_add, map_add, map_smul, map_smul, map_smul, h_rt_10, h_rt_11, h_rt_12]
    simp
  have hadv_r2 : ∀ w : Fin 3 → ℝ, Φ r2 ⟨⟨0⟩, w⟩ = w 2 * Φ r0 t0 := by
    intro w
    have hw : (⟨⟨0⟩, w⟩ : Se3Lie) = w 0 • t0 + w 1 • t1 + w 2 • t2 :=
      se3_ext _ _ (fun _ => by simp [t0, t1, t2]) (fun i => by fin_cases i <;> simp [t0, t1, t2])
    rw [hw, map_add, map_add, map_smul, map_smul, map_smul, h_rt_20, h_rt_21, h_rt_22]
    simp
  conv_lhs => rw [hx, hy]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    htt, hsym ⟨⟨0⟩, x.adv⟩ r0, hsym ⟨⟨0⟩, x.adv⟩ r1, hsym ⟨⟨0⟩, x.adv⟩ r2,
    hadv_r0, hadv_r1, hadv_r2,
    h_rr_01, h_rr_02, h_rr_12, hsym r1 r0, hsym r2 r0, hsym r2 r1,
    h_rr_11, h_rr_22]
  simp only [rotForm, crossForm, LinearMap.mk₂_apply, realDot3]
  ring

/-- No ad-invariant bilinear form on `se(3)` is positive-definite. -/
theorem se3_no_posDef_adInvariant (Φ : LinearMap.BilinForm ℝ Se3Lie)
    (had : ∀ x y z : Se3Lie, Φ ⁅x, y⁆ z + Φ y ⁅x, z⁆ = 0) :
    ∃ x : Se3Lie, x ≠ 0 ∧ Φ x x = 0 := by
  refine semidirect_no_posDef_adInvariant ⟨⟨![1, 0, 0]⟩, ![0, 1, 0], ?_⟩ Φ had
  intro h
  have hv := congrFun h 2
  simp [realCross3] at hv

/-- Self-adjoint shear stream operator `ψ(ω, b) = ((-b₁, 0, 0), (0, -ω₀, 0))` on `se(3)`. -/
def shearPsi : Se3Lie →ₗ[ℝ] Se3Lie where
  toFun x := ⟨⟨![-x.adv 1, 0, 0]⟩, ![0, -x.act.vec 0, 0]⟩
  map_add' x y := se3_ext _ _
    (fun i => by fin_cases i <;> simp [add_comm])
    (fun i => by fin_cases i <;> simp [add_comm])
  map_smul' r x := se3_ext _ _
    (fun i => by fin_cases i <;> simp)
    (fun i => by fin_cases i <;> simp)

/-- Explicit global inviscid trajectory `x(t) = ((1, 0, 0), (0, 0, t))` on `se(3)`. -/
def shearTrajectory (t : ℝ) : Se3Lie := ⟨⟨![1, 0, 0]⟩, ![0, 0, t]⟩

/-- **Dynamical witness of non-compactness on `se(3)` (`se3_unbounded_trajectory`):**
For the self-adjoint operator `shearPsi`, `shearTrajectory` solves the inviscid Euler–Arnold
equation `dx/dt = ⁅shearPsi(x(t)), x(t)⁆` globally on `ℝ`, conserves both kinetic energy and
helicity (`crossCasimir`), yet has unbounded norm `‖x(t)‖² = 1 + t² → +∞` as `t → +∞`. -/
theorem se3_unbounded_trajectory :
    (∀ x y : Se3Lie, inner ℝ (shearPsi x) y = inner ℝ x (shearPsi y)) ∧
    (∀ t : ℝ, HasDerivAt shearTrajectory ⁅shearPsi (shearTrajectory t), shearTrajectory t⁆ t) ∧
    (∀ t : ℝ, crossCasimir (shearTrajectory t) = 0) ∧
    (∀ t : ℝ, inner ℝ (shearTrajectory t) (shearPsi (shearTrajectory t)) = 0) ∧
    (∀ t : ℝ, ‖shearTrajectory t‖ ^ 2 = 1 + t ^ 2) ∧
    Tendsto (fun t : ℝ => ‖shearTrajectory t‖ ^ 2) atTop atTop := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    simp [shearPsi, inner_eq, realDot3]
    ring
  · intro t
    let base : Se3Lie := ⟨⟨![1, 0, 0]⟩, 0⟩
    let dir : Se3Lie := ⟨⟨0⟩, ![0, 0, 1]⟩
    have hlin : shearTrajectory = fun s : ℝ => base + s • dir := by
      funext s
      exact se3_ext _ _
        (fun i => by fin_cases i <;> simp [shearTrajectory, base, dir])
        (fun i => by fin_cases i <;> simp [shearTrajectory, base, dir])
    have hd : HasDerivAt (fun s : ℝ => base + s • dir) dir t := by
      simpa using ((hasDerivAt_id t).smul_const dir).const_add base
    have hrhs : ⁅shearPsi (shearTrajectory t), shearTrajectory t⁆ = dir :=
      se3_ext _ _
        (fun i => by fin_cases i <;> simp [shearTrajectory, shearPsi, dir, realCross3])
        (fun i => by fin_cases i <;> simp [shearTrajectory, shearPsi, dir, realCross3])
    rw [hrhs, hlin]
    exact hd
  · intro t
    simp [shearTrajectory, crossCasimir, realDot3]
  · intro t
    simp [shearTrajectory, shearPsi, inner_eq, realDot3]
  · intro t
    simp [shearTrajectory, norm_sq_eq, realDot3]
    ring
  · have heq : (fun t : ℝ => ‖shearTrajectory t‖ ^ 2) = fun t : ℝ => 1 + t ^ 2 := by
      funext t; simp [shearTrajectory, norm_sq_eq, realDot3]; ring
    rw [heq]
    exact Filter.tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop (by norm_num))

end Se3Lie

/-! ### Modin–Preston Axisymmetric `S³` Matrix Algebra `su(N) ⋉ u(N)_ab` (`ModinPrestonLie N`) -/

instance (N : ℕ) : LieRing (SpecialUnitaryLie N) where
  add_lie := IsRealLieAlgebra.add_lie
  lie_add := IsRealLieAlgebra.lie_add
  lie_self := IsRealLieAlgebra.lie_self
  leibniz_lie := IsRealLieAlgebra.leibniz_lie

instance (N : ℕ) : LieAlgebra ℝ (SpecialUnitaryLie N) where
  lie_smul := IsRealLieAlgebra.lie_smul

instance (N : ℕ) : Bracket (SpecialUnitaryLie N) (UnitaryLie N) where
  bracket W B := ⟨W.val * B.val - B.val * W.val, by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      W.skew, B.skew]
    noncomm_ring⟩

@[simp] lemma su_act_unitary_val {N : ℕ} (W : SpecialUnitaryLie N) (B : UnitaryLie N) :
    ⁅W, B⁆.val = W.val * B.val - B.val * W.val := rfl

instance (N : ℕ) : LieRingModule (SpecialUnitaryLie N) (UnitaryLie N) where
  add_lie W₁ W₂ B := UnitaryLie.ext (by
    simp only [su_act_unitary_val, SpecialUnitaryLie.add_val, UnitaryLie.add_val]; noncomm_ring)
  lie_add W B₁ B₂ := UnitaryLie.ext (by
    simp only [su_act_unitary_val, UnitaryLie.add_val]; noncomm_ring)
  leibniz_lie W₁ W₂ B := UnitaryLie.ext (by
    simp only [su_act_unitary_val, SpecialUnitaryLie.bracket_val, UnitaryLie.add_val]
    noncomm_ring)

instance (N : ℕ) : LieModule ℝ (SpecialUnitaryLie N) (UnitaryLie N) where
  smul_lie r W B := UnitaryLie.ext (by
    simp [su_act_unitary_val, SpecialUnitaryLie.smul_val, UnitaryLie.smul_val, smul_sub])
  lie_smul r W B := UnitaryLie.ext (by
    simp [su_act_unitary_val, UnitaryLie.smul_val, smul_sub])

/-- Modin–Preston's finite-dimensional matrix Lie algebra `su(N) ⋉ u(N)_ab` for 3D axisymmetric
hydrodynamics on `S³`. -/
abbrev ModinPrestonLie (N : ℕ) := AbelianSemidirect (SpecialUnitaryLie N) (UnitaryLie N)

namespace ModinPrestonLie

/-- Symmetric cross-Casimir bilinear form `hsInner W₁ B₂ + hsInner B₁ W₂` on `su(N) ⋉ u(N)_ab`. -/
def mpCrossForm (N : ℕ) : LinearMap.BilinForm ℝ (ModinPrestonLie N) :=
  LinearMap.mk₂ ℝ (fun x y => hsInner x.act.val y.adv.val + hsInner x.adv.val y.act.val)
    (fun x y z => by simp [hsInner_add_left]; ring)
    (fun r x y => by simp [hsInner_smul_left]; ring)
    (fun x y z => by simp [hsInner_add_right]; ring)
    (fun r x y => by simp [hsInner_smul_right]; ring)

/-- Quadratic cross Casimir `hsInner W B = Re tr(Wᴴ B)` on `su(N) ⋉ u(N)_ab`. -/
def mpCrossCasimir {N : ℕ} (x : ModinPrestonLie N) : ℝ :=
  hsInner x.act.val x.adv.val

/-- Positive-definite Frobenius norm squared `hsInner W W + hsInner B B` on `su(N) ⋉ u(N)_ab`. -/
def mpFrobeniusSq {N : ℕ} (x : ModinPrestonLie N) : ℝ :=
  hsInner x.act.val x.act.val + hsInner x.adv.val x.adv.val

/-- **Ad-invariance of the cross Casimir on `su(N) ⋉ u(N)_ab`:**
`mpCrossForm` is symmetric and ad-invariant for every `N`. -/
theorem mpCrossForm_adInvariant (N : ℕ) :
    (∀ x y : ModinPrestonLie N, mpCrossForm N x y = mpCrossForm N y x) ∧
    (∀ x y z : ModinPrestonLie N, mpCrossForm N ⁅x, y⁆ z + mpCrossForm N y ⁅x, z⁆ = 0) := by
  refine ⟨fun x y => by simp [mpCrossForm, hsInner_comm]; ring, fun x y z => ?_⟩
  simp only [mpCrossForm, LinearMap.mk₂_apply, AbelianSemidirect.bracket_act,
    AbelianSemidirect.bracket_adv, SpecialUnitaryLie.bracket_val, UnitaryLie.sub_val,
    su_act_unitary_val]
  have h1 := hsInner_ad_skew x.act.skew y.act.val z.adv.val
  have h2 := hsInner_ad_skew x.act.skew y.adv.val z.act.val
  have h3 := hsInner_ad_skew x.adv.skew y.act.val z.act.val
  have hsub1 : hsInner (x.act.val * y.adv.val - y.adv.val * x.act.val -
      (y.act.val * x.adv.val - x.adv.val * y.act.val)) z.act.val =
      hsInner (x.act.val * y.adv.val - y.adv.val * x.act.val) z.act.val +
      hsInner (x.adv.val * y.act.val - y.act.val * x.adv.val) z.act.val := by
    have hrew : x.act.val * y.adv.val - y.adv.val * x.act.val -
        (y.act.val * x.adv.val - x.adv.val * y.act.val) =
        (x.act.val * y.adv.val - y.adv.val * x.act.val) +
        (x.adv.val * y.act.val - y.act.val * x.adv.val) := by abel
    rw [hrew, hsInner_add_left]
  have hsub2 : hsInner y.act.val (x.act.val * z.adv.val - z.adv.val * x.act.val -
      (z.act.val * x.adv.val - x.adv.val * z.act.val)) =
      hsInner y.act.val (x.act.val * z.adv.val - z.adv.val * x.act.val) +
      hsInner y.act.val (x.adv.val * z.act.val - z.act.val * x.adv.val) := by
    have hrew : x.act.val * z.adv.val - z.adv.val * x.act.val -
        (z.act.val * x.adv.val - x.adv.val * z.act.val) =
        (x.act.val * z.adv.val - z.adv.val * x.act.val) +
        (x.adv.val * z.act.val - z.act.val * x.adv.val) := by abel
    rw [hrew, hsInner_add_right]
  rw [hsub1, hsub2]
  linarith

/-- Matrix `E₀₁ - E₁₀` on `Fin N` (`N ≥ 2`). -/
def pauliXMat (N : ℕ) : Whole.Square N ℂ :=
  Matrix.of fun a b =>
    if a.val = 0 ∧ b.val = 1 then 1
    else if a.val = 1 ∧ b.val = 0 then -1
    else 0

/-- Matrix `i(E₀₁ + E₁₀)` on `Fin N` (`N ≥ 2`). -/
def pauliYMat (N : ℕ) : Whole.Square N ℂ :=
  Matrix.of fun a b =>
    if (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) then Complex.I
    else 0

/-- Explicit Pauli-type generator `E₀₁ - E₁₀` inside `su(N)` for `N ≥ 2`. -/
def pauliX {N : ℕ} (_hN : 2 ≤ N) : SpecialUnitaryLie N where
  val := pauliXMat N
  skew := by
    ext a b
    simp only [pauliXMat, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.neg_apply]
    by_cases h01 : a.val = 0 ∧ b.val = 1
    · rcases h01 with ⟨ha, hb⟩; simp [ha, hb]
    · by_cases h10 : a.val = 1 ∧ b.val = 0
      · rcases h10 with ⟨ha, hb⟩; simp [ha, hb]
      · have hba10 : ¬(b.val = 0 ∧ a.val = 1) := fun ⟨hb, ha⟩ => h10 ⟨ha, hb⟩
        have hba01 : ¬(b.val = 1 ∧ a.val = 0) := fun ⟨hb, ha⟩ => h01 ⟨ha, hb⟩
        simp [h01, h10, hba10, hba01]
  trace_zero := by
    simp only [pauliXMat, Matrix.trace, Matrix.diag, Matrix.of_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk01 : ¬(k.val = 0 ∧ k.val = 1) := by omega
    have hk10 : ¬(k.val = 1 ∧ k.val = 0) := by omega
    simp [hk01, hk10]

/-- Explicit Pauli-type generator `i(E₀₁ + E₁₀)` inside `su(N)` for `N ≥ 2`. -/
def pauliY {N : ℕ} (_hN : 2 ≤ N) : SpecialUnitaryLie N where
  val := pauliYMat N
  skew := by
    ext a b
    simp only [pauliYMat, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.neg_apply]
    split_ifs with h1 h2 h2
    · simp
    · exfalso; rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · exfalso; rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · simp
  trace_zero := by
    simp only [pauliYMat, Matrix.trace, Matrix.diag, Matrix.of_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with hk
    · exfalso; rcases hk with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · rfl

lemma pauliX_ne_zero {N : ℕ} (hN : 2 ≤ N) : pauliX hN ≠ 0 := by
  intro h
  have hent := congrFun (congrFun (congrArg SpecialUnitaryLie.val h) ⟨0, by omega⟩) ⟨1, by omega⟩
  simp [pauliX, pauliXMat] at hent

lemma pauli_commutator_entry {N : ℕ} (hN : 2 ≤ N) :
    let i0 : Fin N := ⟨0, by omega⟩
    ((pauliX hN).val * (pauliY hN).val - (pauliY hN).val * (pauliX hN).val) i0 i0 =
      2 * Complex.I := by
  intro i0
  let i1 : Fin N := ⟨1, by omega⟩
  simp only [pauliX, pauliY, Matrix.sub_apply, Matrix.mul_apply]
  have h1 : ∑ j : Fin N, pauliXMat N i0 j * pauliYMat N j i0 = Complex.I := by
    rw [Finset.sum_eq_single i1]
    · simp [pauliXMat, pauliYMat, i0, i1]
    · intro b _ hb
      have hbv : b.val ≠ 1 := fun hv => hb (Fin.ext hv)
      simp [pauliXMat, i0, hbv]
    · simp
  have h2 : ∑ j : Fin N, pauliYMat N i0 j * pauliXMat N j i0 = -Complex.I := by
    rw [Finset.sum_eq_single i1]
    · simp [pauliXMat, pauliYMat, i0, i1]
    · intro b _ hb
      have hbv : b.val ≠ 1 := fun hv => hb (Fin.ext hv)
      simp [pauliYMat, i0, hbv]
    · simp
  rw [h1, h2]
  ring

/-- **Indefiniteness of the Modin–Preston cross Casimir (`mpCrossCasimir_indefinite`):**
For every `N ≥ 2`, `mpCrossCasimir` takes strictly positive, strictly negative, and
nonzero-argument zero values on `su(N) ⋉ u(N)_ab`. -/
theorem mpCrossCasimir_indefinite {N : ℕ} (hN : 2 ≤ N) :
    (∃ xpos : ModinPrestonLie N, 0 < mpCrossCasimir xpos) ∧
    (∃ xneg : ModinPrestonLie N, mpCrossCasimir xneg < 0) ∧
    (∃ xzero : ModinPrestonLie N, xzero ≠ 0 ∧ mpCrossCasimir xzero = 0) := by
  let W₀ := pauliX hN
  let B₀ : UnitaryLie N := ⟨W₀.val, W₀.skew⟩
  have hpos : 0 < hsInner W₀.val W₀.val := by
    rcases lt_or_eq_of_le (hsInner_nonneg W₀.val) with hlt | heq
    · exact hlt
    · exfalso
      apply pauliX_ne_zero hN
      exact SpecialUnitaryLie.ext ((hsInner_eq_zero_iff W₀.val).mp heq.symm)
  refine ⟨⟨⟨W₀, B₀⟩, hpos⟩, ⟨⟨W₀, -B₀⟩, ?_⟩, ⟨⟨0, B₀⟩, ?_, ?_⟩⟩
  · simp only [mpCrossCasimir, UnitaryLie.neg_val]
    have : hsInner W₀.val (-W₀.val) = -hsInner W₀.val W₀.val := by
      have := hsInner_smul_right (-1 : ℝ) W₀.val W₀.val
      simpa using this
    linarith
  · intro h0
    apply pauliX_ne_zero hN
    exact SpecialUnitaryLie.ext (congrArg UnitaryLie.val (congrArg AbelianSemidirect.adv h0))
  · simp [mpCrossCasimir, hsInner_zero_left]

/-- **Swirl stretching breaks Frobenius ad-invariance (`mpFrobenius_not_adInvariant`):**
For every `N ≥ 2`, the positive-definite Frobenius pairing on `su(N) ⋉ u(N)_ab` fails
ad-invariance because of the swirl-stretching term `-hsInner B [W, ψ_B]`. -/
theorem mpFrobenius_not_adInvariant {N : ℕ} (hN : 2 ≤ N) :
    ∃ x y : ModinPrestonLie N,
      hsInner ⁅x, y⁆.act.val y.act.val + hsInner ⁅x, y⁆.adv.val y.adv.val ≠ 0 := by
  let W := pauliX hN
  let ψB : UnitaryLie N := ⟨(pauliY hN).val, (pauliY hN).skew⟩
  let B : UnitaryLie N := ⁅W, ψB⁆
  have hBne : B.val ≠ 0 := by
    intro h0
    have hent := congrFun (congrFun h0 ⟨0, by omega⟩) ⟨0, by omega⟩
    rw [su_act_unitary_val, pauli_commutator_entry hN] at hent
    simp [Complex.I_ne_zero] at hent
  let x₀ : ModinPrestonLie N := ⟨0, ψB⟩
  let y₀ : ModinPrestonLie N := ⟨W, B⟩
  refine ⟨x₀, y₀, ?_⟩
  have hact0 : ⁅x₀, y₀⁆.act = 0 := by simp [x₀, y₀]
  have hadv : ⁅x₀, y₀⁆.adv = -B := by simp [x₀, y₀, B]
  rw [hact0, hadv, SpecialUnitaryLie.zero_val, hsInner_zero_left, zero_add, UnitaryLie.neg_val]
  have hneg : hsInner (-B.val) B.val = -hsInner B.val B.val := by
    simpa using hsInner_smul_left (-1 : ℝ) B.val B.val
  rw [hneg, neg_ne_zero]
  exact (hsInner_eq_zero_iff B.val).not.mpr hBne

/-- **No positive-definite ad-invariant bilinear form on `su(N) ⋉ u(N)_ab` (`N ≥ 2`):**
Modin–Preston's axisymmetric `S³` algebra is genuinely non-compact: for every `N ≥ 2` and
every ad-invariant bilinear form `Φ` on `ModinPrestonLie N`, there exists `x ≠ 0` with
`Φ x x = 0`. -/
theorem modinPreston_no_posDef_adInvariant {N : ℕ} (hN : 2 ≤ N)
    (Φ : LinearMap.BilinForm ℝ (ModinPrestonLie N))
    (had : ∀ x y z : ModinPrestonLie N, Φ ⁅x, y⁆ z + Φ y ⁅x, z⁆ = 0) :
    ∃ x : ModinPrestonLie N, x ≠ 0 ∧ Φ x x = 0 := by
  refine semidirect_no_posDef_adInvariant
    ⟨pauliX hN, ⟨(pauliY hN).val, (pauliY hN).skew⟩, ?_⟩ Φ had
  intro h0
  have hent := congrFun (congrFun (congrArg UnitaryLie.val h0) ⟨0, by omega⟩) ⟨0, by omega⟩
  rw [su_act_unitary_val, pauli_commutator_entry hN] at hent
  simp [Complex.I_ne_zero] at hent

end ModinPrestonLie

end NonCompactSemidirect

end
end Unification.CasimirNoAnomaly

#print axioms Unification.CasimirNoAnomaly.IsRealLieAlgebra.lie_skew
#print axioms Unification.CasimirNoAnomaly.IsRealLieAlgebra.lie_jacobi
#print axioms Unification.CasimirNoAnomaly.ad_invariant_eq_neg
#print axioms Unification.CasimirNoAnomaly.inner_bracket_self_right
#print axioms Unification.CasimirNoAnomaly.inner_bracket_self_left
#print axioms Unification.CasimirNoAnomaly.casimir_norm_dissipates_raw
#print axioms Unification.CasimirNoAnomaly.EulerArnoldInverse.of_leftInverse
#print axioms Unification.CasimirNoAnomaly.EulerArnoldInverse.of_orthogonalProj
#print axioms Unification.CasimirNoAnomaly.ViscousEulerArnold.continuous_W
#print axioms Unification.CasimirNoAnomaly.ViscousEulerArnold.casimir_norm_dissipates
#print axioms Unification.CasimirNoAnomaly.ViscousEulerArnold.norm_sq_le_initial
#print axioms Unification.CasimirNoAnomaly.ViscousEulerArnold.inviscid_casimir_conserved
#print axioms Unification.CasimirNoAnomaly.ViscousEulerArnold.energy_hasDerivAt
#print axioms Unification.CasimirNoAnomaly.ViscousEulerArnold.inviscid_energy_conserved
#print axioms Unification.CasimirNoAnomaly.ViscousEulerArnold.dissipationRate_le_initial
#print axioms Unification.CasimirNoAnomaly.ViscousEulerArnold.continuous_inner_laplacian
#print axioms Unification.CasimirNoAnomaly.ViscousEulerArnold.continuous_dissipationRate
#print axioms Unification.CasimirNoAnomaly.ViscousEulerArnold.casimir_integrated_eq
#print axioms Unification.CasimirNoAnomaly.ViscousEulerArnold.casimir_integrated_le
#print axioms Unification.CasimirNoAnomaly.ViscousEulerArnold.casimir_integrated_le_of_opBound
#print axioms Unification.CasimirNoAnomaly.ViscousEulerArnold.energy_integrated_eq
#print axioms Unification.CasimirNoAnomaly.ViscousEulerArnold.energy_integrated_le
#print axioms Unification.CasimirNoAnomaly.casimir_norm_dissipates
#print axioms Unification.CasimirNoAnomaly.compactType_no_dissipative_anomaly
#print axioms Unification.CasimirNoAnomaly.compactType_dissipation_tendsto_zero
#print axioms Unification.CasimirNoAnomaly.hasIntegratedAnomaly_of_floor
#print axioms Unification.CasimirNoAnomaly.anomaly_needs_noncompact_closure
#print axioms Unification.CasimirNoAnomaly.hsInner_eq_zero_iff
#print axioms Unification.CasimirNoAnomaly.hsInner_ad_skew
#print axioms Unification.CasimirNoAnomaly.skewProj_skew
#print axioms Unification.CasimirNoAnomaly.skewProj_eq_self
#print axioms Unification.CasimirNoAnomaly.skewProj_trace_zero
#print axioms Unification.CasimirNoAnomaly.hsInner_skew_skewProj_right
#print axioms Unification.CasimirNoAnomaly.UnitaryLie.zero_val
#print axioms Unification.CasimirNoAnomaly.UnitaryLie.add_val
#print axioms Unification.CasimirNoAnomaly.UnitaryLie.neg_val
#print axioms Unification.CasimirNoAnomaly.UnitaryLie.sub_val
#print axioms Unification.CasimirNoAnomaly.UnitaryLie.nsmul_val
#print axioms Unification.CasimirNoAnomaly.UnitaryLie.zsmul_val
#print axioms Unification.CasimirNoAnomaly.UnitaryLie.smul_val
#print axioms Unification.CasimirNoAnomaly.UnitaryLie.bracket_val
#print axioms Unification.CasimirNoAnomaly.UnitaryLie.inner_eq
#print axioms Unification.CasimirNoAnomaly.UnitaryLie.norm_sq_eq
#print axioms Unification.CasimirNoAnomaly.UnitaryLie.projLinear_val
#print axioms Unification.CasimirNoAnomaly.SpecialUnitaryLie.zero_val
#print axioms Unification.CasimirNoAnomaly.SpecialUnitaryLie.add_val
#print axioms Unification.CasimirNoAnomaly.SpecialUnitaryLie.neg_val
#print axioms Unification.CasimirNoAnomaly.SpecialUnitaryLie.sub_val
#print axioms Unification.CasimirNoAnomaly.SpecialUnitaryLie.nsmul_val
#print axioms Unification.CasimirNoAnomaly.SpecialUnitaryLie.zsmul_val
#print axioms Unification.CasimirNoAnomaly.SpecialUnitaryLie.smul_val
#print axioms Unification.CasimirNoAnomaly.SpecialUnitaryLie.bracket_val
#print axioms Unification.CasimirNoAnomaly.SpecialUnitaryLie.inner_eq
#print axioms Unification.CasimirNoAnomaly.SpecialUnitaryLie.norm_sq_eq
#print axioms Unification.CasimirNoAnomaly.SpecialUnitaryLie.projLinear_val
#print axioms Unification.CasimirNoAnomaly.zeitlinLaplacianSu_val
#print axioms Unification.CasimirNoAnomaly.zeitlinInvSu_val
#print axioms Unification.CasimirNoAnomaly.zeitlinSu_ops
#print axioms Unification.CasimirNoAnomaly.zeitlinToSuEulerArnold_observables
#print axioms Unification.CasimirNoAnomaly.zeitlin_headline_from_compactType
#print axioms Unification.CasimirNoAnomaly.torusUnitary_ops
#print axioms Unification.CasimirNoAnomaly.doubleCommTorus_from_compactType
#print axioms Unification.CasimirNoAnomaly.AbelianSemidirect.zero_act
#print axioms Unification.CasimirNoAnomaly.AbelianSemidirect.zero_adv
#print axioms Unification.CasimirNoAnomaly.AbelianSemidirect.add_act
#print axioms Unification.CasimirNoAnomaly.AbelianSemidirect.add_adv
#print axioms Unification.CasimirNoAnomaly.AbelianSemidirect.neg_act
#print axioms Unification.CasimirNoAnomaly.AbelianSemidirect.neg_adv
#print axioms Unification.CasimirNoAnomaly.AbelianSemidirect.sub_act
#print axioms Unification.CasimirNoAnomaly.AbelianSemidirect.sub_adv
#print axioms Unification.CasimirNoAnomaly.AbelianSemidirect.nsmul_act
#print axioms Unification.CasimirNoAnomaly.AbelianSemidirect.nsmul_adv
#print axioms Unification.CasimirNoAnomaly.AbelianSemidirect.zsmul_act
#print axioms Unification.CasimirNoAnomaly.AbelianSemidirect.zsmul_adv
#print axioms Unification.CasimirNoAnomaly.AbelianSemidirect.smul_act
#print axioms Unification.CasimirNoAnomaly.AbelianSemidirect.smul_adv
#print axioms Unification.CasimirNoAnomaly.AbelianSemidirect.bracket_act
#print axioms Unification.CasimirNoAnomaly.AbelianSemidirect.bracket_adv
#print axioms Unification.CasimirNoAnomaly.semidirect_adInvariant_vanishes_on_derived
#print axioms Unification.CasimirNoAnomaly.semidirect_no_posDef_adInvariant
#print axioms Unification.CasimirNoAnomaly.So3Lie.zero_vec
#print axioms Unification.CasimirNoAnomaly.So3Lie.add_vec
#print axioms Unification.CasimirNoAnomaly.So3Lie.neg_vec
#print axioms Unification.CasimirNoAnomaly.So3Lie.sub_vec
#print axioms Unification.CasimirNoAnomaly.So3Lie.nsmul_vec
#print axioms Unification.CasimirNoAnomaly.So3Lie.zsmul_vec
#print axioms Unification.CasimirNoAnomaly.So3Lie.smul_vec
#print axioms Unification.CasimirNoAnomaly.So3Lie.bracket_vec
#print axioms Unification.CasimirNoAnomaly.So3Lie.act_apply
#print axioms Unification.CasimirNoAnomaly.Se3Lie.inner_eq
#print axioms Unification.CasimirNoAnomaly.Se3Lie.norm_sq_eq
#print axioms Unification.CasimirNoAnomaly.Se3Lie.crossForm_adInvariant
#print axioms Unification.CasimirNoAnomaly.Se3Lie.crossCasimir_indefinite
#print axioms Unification.CasimirNoAnomaly.Se3Lie.not_adInvariantInner
#print axioms Unification.CasimirNoAnomaly.Se3Lie.se3_ext
#print axioms Unification.CasimirNoAnomaly.Se3Lie.se3_adInvariant_symm_eq
#print axioms Unification.CasimirNoAnomaly.Se3Lie.se3_no_posDef_adInvariant
#print axioms Unification.CasimirNoAnomaly.Se3Lie.se3_unbounded_trajectory
#print axioms Unification.CasimirNoAnomaly.su_act_unitary_val
#print axioms Unification.CasimirNoAnomaly.ModinPrestonLie.mpCrossForm_adInvariant
#print axioms Unification.CasimirNoAnomaly.ModinPrestonLie.pauliX_ne_zero
#print axioms Unification.CasimirNoAnomaly.ModinPrestonLie.pauli_commutator_entry
#print axioms Unification.CasimirNoAnomaly.ModinPrestonLie.mpCrossCasimir_indefinite
#print axioms Unification.CasimirNoAnomaly.ModinPrestonLie.mpFrobenius_not_adInvariant
#print axioms Unification.CasimirNoAnomaly.ModinPrestonLie.modinPreston_no_posDef_adInvariant
