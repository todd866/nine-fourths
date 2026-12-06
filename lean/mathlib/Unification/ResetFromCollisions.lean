import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Unification.K41FromLedger
import Unification.RecordMaintenanceCost
import Unification.StosszahlFromErasure
import Unification.Turbulence

/-!
# Deriving the `ν k²` Reset Law from Bath Collisions and Pinning Both Factors of `9 / 4 = 3 × 3 / 4`

This module discharges the residual **H2'** (`StosszahlFromErasure.MomentumFluxViscousIdentification`)
and the `ν k²` reset-law input of **H1** (`Unification.K41FromLedger`) by deriving the per-mode
reset law directly from the thermal bath's own reversible collision dynamics observed through a
marginal cut, and proves that **one root fact** — finite-variance collision steps (`α = 2`) —
simultaneously pins **both** factors of `9 / 4 = 3 × (3 / 4)`:

- the `3 / 4` cascade depth exponent (via the `k²` reset steepness balancing H1's `k^(2/3)` transfer),
- the `d = 3` spatial record dimension (via Pólya's `d > 2` transience threshold combined with
  Ehrenfest's `d < 4` bound-stability threshold in `Unification.RecordMaintenanceCost`).

## Epistemic Scope, Conjectures, and Adjacent Prior Art

All theorems proved here are mathematical statements about **finite cuts, their marginal records,
discrete Fourier modes, random-walk recurrence, and thermodynamic erasure bounds**.

- **CONJECTURE (physical identifications):** Identifying the microscopic bath's nearest-neighbour
  collision diffusivity `ν := stepVariance / (2 * tick)` with macroscopic fluid kinematic viscosity,
  identifying the per-mode marginal-cut mutual-information discard rate with the lattice collision
  eigenvalue `λ(k) = 2 D (1 - cos k)` (`ModeDiscardMutualInfoIdentification`), and identifying
  `α`-stable return transience + Ehrenfest orbital stability with physical record persistence in
  spacetime are explicit physical conjectures. The remaining continuum bridge is recorded as the
  new, smaller residual structure `ModeDiscardMutualInfoIdentification` (replacing the macroscopic
  continuum Navier–Stokes hypothesis `MomentumFluxViscousIdentification`), and general `d`-dimensional
  `α`-stable return asymptotics are carried as the explicit hypothesis structure `LevyRecurrence`
  (never as a global postulate).
- **Adjacent prior art:**
  - **A. Einstein (1905)**, *Über die von der molekularkinetischen Theorie der Wärme geforderte
    Bewegung von in ruhenden Flüssigkeiten suspendierten Teilchen*, Ann. Phys. 322(8), 549–560;
    **M. S. Green (1954)** / **R. Kubo (1957)** (transport coefficients / viscosity from microscopic
    fluctuations: `D = ⟨Δx²⟩ / (2 Δt)`).
  - **G. Pólya (1921)**, *Über eine Aufgabe der Wahrscheinlichkeitsrechnung betreffend die
    Irrfahrt im Straßennetz*, Math. Ann. 84, 149–160 (recurrence vs. transience at `d > 2`).
  - **K. L. Chung & W. H. J. Fuchs (1951)**, *On the distribution of values of sums of random
    variables*, Mem. AMS 6; **F. Spitzer (1964)**, *Principles of Random Walk*, Springer
    (characteristic-function recurrence criterion: `α`-stable walk on `ℤᵈ` is transient iff `d > α`).

## Main Results

1. **Part 1 — Exact `k²` lattice reset from a reversible collision dynamics through the marginal cut:**
   - `latticeCollisionEquiv N : (ZMod N × Bool) ≃ (ZMod N × Bool)` is a reversible bath-coupled
     shift bijection. Observed through `StosszahlFromErasure.productProject` (marginal cut), its
     one-particle marginal evolves **identically** by the nearest-neighbour symmetric random walk
     `rwStep` (`latticeCollision_marginal_eq_rwStep`), while creating strictly positive position–bath
     correlation (hence strictly positive discarded mutual information and Landauer heat) iff the
     distribution has a nonvanishing spatial gradient (`latticeCollision_creates_correlation_iff`).
   - Exact discrete Laplacian / random-walk generator eigenvalue identity via `Mathlib.Analysis.Fourier.ZMod`:
     `discreteLaplacian_fourierMode_eigenvalue`, `dft_discreteLaplacian`, `dft_rwMarkovOp`,
     `torusLaplacian_fourierMode_eigenvalue` (on `(Fin d → ZMod N)`), and `dft_symmetricWalkGenerator`
     for arbitrary symmetric step laws on `ZMod N`: `λ(k) = 2 D (1 - cos k)` per axis.
   - Explicit two-sided bounds (`latticeResetRate_bounds`):
     `D * k^2 * (1 - k^2 / 12) ≤ 2 * D * (1 - Real.cos k) ≤ D * k^2`,
     asymptotic equivalence `λ(k) ~ D k²` as `k → 0` (`latticeResetRate_isEquivalent`), and strict
     monotonicity on `(0, π]` (`latticeResetRate_strictMonoOn_Ioc`).
   - Diffusivity/viscosity definition `collisionDiffusivity stepVariance tick := stepVariance / (2 * tick)`
     and continuum limit `spacedLatticeResetRate_tendsto_resetRate` discharging H1's `ν k²` reset
     rate (`CollisionResetCutoff.toCascadeCutoffLedger`, `hK41_visc_from_collisions`), plus the new,
     smaller residual `ModeDiscardMutualInfoIdentification` discharging H2'
     (`discharge_momentumFluxViscousIdentification`, `stosszahlansatz_k41_viscous_floor_from_collisions`).

2. **Part 2 — General reset steepness `ν_β k^β` (`β > 2 / 3`):**
   - `general_cutoff_balance_iff` and `CascadeLedger.general_cutoff_balance_iff`: crossing `ν_β k^β`
     against H1's `ε^(1/3) k^(2/3)` gives `k_d L = Re^(3 / (3 β - 2))` and registered cells per tick
     `Re^(9 / (3 β - 2))` in `d = 3` (and `Re^(3 d / (3 β - 2))` in general `d`).
   - Exact match with `Unification.Turbulence.sideExp` / `cellExp` (`β = 2 α` for hyperviscosity `(-Δ)^α`),
     strict antitonicity `cutoffExp_strictAntiOn`, and trichotomy `cutoffExp_trichotomy` (`β = 2`,
     `β > 2` strictly less, `β < 2` strictly more).

3. **Part 3 — Lévy reset (`α ∈ (0, 2]`) and Spitzer / Chung–Fuchs recurrence (`d > α`):**
   - `LevyStepLaw α`: symmetric characteristic function `1 - c |k|^α + o(|k|^α)` gives mode discard
     rate `~ (c / dt) |k|^α`, so `β = α` (`levyModeResetRate_isEquivalent`), constructively inhabited
     at `α = 2` by `latticeLevyStepLaw`.
   - `levy_summable_iff_gt_alpha` & explicit hypothesis structure `LevyRecurrence d α` (citing
     Spitzer 1964 / Chung–Fuchs 1951, zero axioms): transience and bounded overwrite maintenance
     cost hold iff `d > α`.
   - Combined theorem `levy_both_factors_shift`: both factors of `9 / 4 = 3 × (3 / 4)` move together
     under Lévy index `α` (Pólya threshold `d > α` AND depth exponent `3 / (3 α - 2)`).

4. **Part 4 — Interlock theorem `finite_variance_pins_nine_fourths`:**
   - Single root fact `α = 2` (finite-variance collision steps) yields reset steepness `β = 2`,
     depth exponent `3 / 4`, Pólya threshold `d > 2` which with Ehrenfest `d < 4` (reusing
     `RecordMaintenanceCost.record_maintenance_bounded_iff_d3`) pins `d = 3`, and hence cells per
     tick `(k_d L)^d = Re^(9/4)` with `cellCountExp d 2 = 3 × (3 / 4) = 9 / 4`.

5. **Part 5 — Countermodels:**
   - (a) `countermodel_a_no_discard_no_cutoff`: reversible full-joint cut / storing reset (no discard
     through the cut) gives zero entropy production and no finite cutoff.
   - (b) `countermodel_b_levy_heavy_tail`: `α < 2` heavy-tailed steps give `9 / (3 α - 2) > 9 / 4`
     and a lowered recurrence threshold (transient already in `d = 2`, concrete Cauchy `α = 1` witness).
   - (c) `countermodel_c_critical_steepness_no_cutoff`: `β = 2 / 3` (reset as steep as transfer)
     gives no finite cutoff whenever `ν_{2/3} ≠ ε^(1/3)` (and transfer beats reset at all scales
     whenever `ν_{2/3} < ε^(1/3)`).
-/

namespace Unification.ResetFromCollisions

open Finset Filter Topology
open scoped BigOperators Asymptotics
open Unification.K41FromLedger
open Unification.StosszahlFromErasure
open Unification.RecordMaintenanceCost
open Unification.RecordStabilityD3
open Unification.Turbulence

noncomputable section

/-! ## Part 1: Lattice Collision Dynamics, Marginal Cut, Exact `2 D (1 - cos k)` Eigenvalue, and H2'/H1 Discharge -/

section LatticeReset

/-! ### 1a. Reversible Collision Dynamics on `ZMod N × Bool` Observed Through the Marginal Cut -/

/-- **Reversible nearest-neighbour collision bijection on `ZMod N × Bool`:**
a particle at torus site `x : ZMod N` paired with an unbiased bath direction `b : Bool` steps
reversibly to `(x + 1, true)` or `(x - 1, false)`. Globally bijective (zero fine-grained erasure). -/
def latticeCollisionEquiv (N : ℕ) : (ZMod N × Bool) ≃ (ZMod N × Bool) where
  toFun p := (if p.2 then p.1 + 1 else p.1 - 1, p.2)
  invFun p := (if p.2 then p.1 - 1 else p.1 + 1, p.2)
  left_inv p := by
    rcases p with ⟨x, b⟩
    cases b <;> simp
  right_inv p := by
    rcases p with ⟨x, b⟩
    cases b <;> simp

/-- Nearest-neighbour symmetric random-walk Markov operator on real functions over `ZMod N`:
`(rwStep f) x = (f (x - 1) + f (x + 1)) / 2`. -/
def rwStep {N : ℕ} (f : ZMod N → ℝ) (x : ZMod N) : ℝ :=
  (f (x - 1) + f (x + 1)) / 2

/-- After one reversible collision tick `latticeCollisionEquiv N` from product state
`pX × uniform(Bool)`, the one-particle position marginal equals **identically** the symmetric
nearest-neighbour random-walk update `rwStep pX.prob`. -/
theorem latticeCollision_marginal_eq_rwStep {N : ℕ} [NeZero N]
    (pX : Landauer.ProbDist (ZMod N)) (x : ZMod N) :
    (FeedbackBound.fstMarginal
      ((pX.prod (Landauer.ProbDist.uniform (Ω := Bool))).mapEquiv
        (latticeCollisionEquiv N))).prob x =
      rwStep pX.prob x := by
  unfold FeedbackBound.fstMarginal Landauer.ProbDist.mapEquiv Landauer.ProbDist.prod
    Landauer.ProbDist.uniform latticeCollisionEquiv rwStep
  simp only [Equiv.coe_fn_symm_mk]
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, Fintype.card_bool, Nat.cast_ofNat]
  ring

/-- After one reversible collision tick `latticeCollisionEquiv N` from `pX × uniform(Bool)`,
the bath marginal remains uniform on `Bool`. -/
theorem latticeCollision_bathMarginal_uniform {N : ℕ} [NeZero N]
    (pX : Landauer.ProbDist (ZMod N)) :
    FeedbackBound.sndMarginal
      ((pX.prod (Landauer.ProbDist.uniform (Ω := Bool))).mapEquiv
        (latticeCollisionEquiv N)) =
      Landauer.ProbDist.uniform := by
  ext b
  unfold FeedbackBound.sndMarginal Landauer.ProbDist.mapEquiv Landauer.ProbDist.prod
    Landauer.ProbDist.uniform latticeCollisionEquiv
  simp only [Equiv.coe_fn_symm_mk]
  rw [← Finset.sum_mul]
  have hsum : (∑ a : ZMod N, pX.prob (if b then a - 1 else a + 1)) = 1 := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h := Fintype.sum_equiv (Equiv.addRight (1 : ZMod N))
        (fun a : ZMod N => pX.prob (a + 1)) pX.prob (fun _ => rfl)
      rw [h, pX.sum_eq_one]
    · simp only [↓reduceIte]
      have h := Fintype.sum_equiv (Equiv.subRight (1 : ZMod N))
        (fun a : ZMod N => pX.prob (a - 1)) pX.prob (fun _ => rfl)
      rw [h, pX.sum_eq_one]
  rw [hsum, one_mul]

/-- **Correlation creation at the marginal cut:**
the reversible collision step `latticeCollisionEquiv N` creates genuine position–bath correlation
from `pX × uniform(Bool)` (so `productProject` discards strictly positive mutual information and
produces a strictly positive coarse entropy arrow) **if and only if** `pX` has a nonzero two-step
spatial gradient `∃ x, pX.prob (x - 1) ≠ pX.prob (x + 1)`. -/
theorem latticeCollision_creates_correlation_iff {N : ℕ} [NeZero N]
    (pX : Landauer.ProbDist (ZMod N)) :
    let q := (pX.prod (Landauer.ProbDist.uniform (Ω := Bool))).mapEquiv (latticeCollisionEquiv N)
    q ≠ StosszahlFromErasure.productProject q ↔
      ∃ x : ZMod N, pX.prob (x - 1) ≠ pX.prob (x + 1) := by
  dsimp only
  set q := (pX.prod (Landauer.ProbDist.uniform (Ω := Bool))).mapEquiv (latticeCollisionEquiv N)
  have hproj_val : ∀ (x : ZMod N) (b : Bool),
      (StosszahlFromErasure.productProject q).prob (x, b) = rwStep pX.prob x * (1 / 2) := by
    intro x b
    unfold StosszahlFromErasure.productProject Landauer.ProbDist.prod
    dsimp only
    rw [latticeCollision_marginal_eq_rwStep, latticeCollision_bathMarginal_uniform]
    simp [Landauer.ProbDist.uniform]
  constructor
  · intro hne
    by_contra hno
    push Not at hno
    apply hne
    ext ⟨x, b⟩
    rw [hproj_val x b]
    have hq : q.prob (x, b) = pX.prob (if b then x - 1 else x + 1) * (1 / 2) := by
      simp [q, Landauer.ProbDist.mapEquiv, Landauer.ProbDist.prod, Landauer.ProbDist.uniform,
        latticeCollisionEquiv]
    rw [hq]
    unfold rwStep
    have hx := hno x
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith
  · rintro ⟨x, hx⟩ heq
    have htrue := congrArg (fun d => d.prob (x, true)) heq
    rw [hproj_val x true] at htrue
    have hq : q.prob (x, true) = pX.prob (x - 1) * (1 / 2) := by
      simp [q, Landauer.ProbDist.mapEquiv, Landauer.ProbDist.prod, Landauer.ProbDist.uniform,
        latticeCollisionEquiv]
    rw [hq] at htrue
    unfold rwStep at htrue
    exact hx (by linarith)

/-- Connecting `latticeCollisionEquiv` directly to `StosszahlFromErasure`:
the per-tick coarse entropy rise of the marginal cut equals the discarded position–bath mutual
information in bits, and is strictly positive iff `∃ x, pX.prob (x - 1) ≠ pX.prob (x + 1)`. -/
theorem latticeCollision_marginal_entropy_pos_iff {N : ℕ} [NeZero N]
    (pX : Landauer.ProbDist (ZMod N)) :
    let T := latticeCollisionEquiv N
    let q := (pX.prod (Landauer.ProbDist.uniform (Ω := Bool))).mapEquiv T
    StosszahlFromErasure.coarseEntropyIncreaseBits T pX Landauer.ProbDist.uniform =
      StosszahlFromErasure.mutualInfoBits q ∧
    (0 < StosszahlFromErasure.coarseEntropyIncreaseBits T pX Landauer.ProbDist.uniform ↔
      ∃ x : ZMod N, pX.prob (x - 1) ≠ pX.prob (x + 1)) := by
  dsimp only
  refine ⟨StosszahlFromErasure.coarseEntropyIncreaseBits_eq_mutualInfoBits _ _ _, ?_⟩
  rw [StosszahlFromErasure.coarseEntropyIncreaseBits_pos_iff]
  exact latticeCollision_creates_correlation_iff pX

/-! ### 1b. Exact DFT Eigenvalue Identity for the Discrete Laplacian on `ZMod N` and `(Fin d → ZMod N)` -/

/-- Lattice wavenumber `θ(k) = 2 π k / N` associated to mode `k : ZMod N`. -/
def latticeWaveNumber (N : ℕ) (k : ZMod N) : ℝ :=
  2 * Real.pi * (k.val : ℝ) / (N : ℝ)

/-- Per-axis lattice reset rate (discrete Laplacian eigenvalue): `λ(k) = 2 D (1 - cos k)`. -/
def latticeResetRate (D k : ℝ) : ℝ :=
  2 * D * (1 - Real.cos k)

/-- Nearest-neighbour symmetric random-walk Markov operator on `ZMod N → ℂ`:
`(rwMarkovOp f) x = (f (x - 1) + f (x + 1)) / 2`. -/
def rwMarkovOp {N : ℕ} (f : ZMod N → ℂ) (x : ZMod N) : ℂ :=
  (f (x - 1) + f (x + 1)) / 2

/-- Nearest-neighbour discrete Laplacian (symmetric random-walk generator `2 D (I - P)`) on
`ZMod N → ℂ`: `(discreteLaplacian D f) x = D * (2 f(x) - f(x + 1) - f(x - 1))`. -/
def discreteLaplacian {N : ℕ} (D : ℝ) (f : ZMod N → ℂ) (x : ZMod N) : ℂ :=
  (D : ℂ) * (2 * f x - f (x + 1) - f (x - 1))

/-- `discreteLaplacian D = 2 D (I - rwMarkovOp)` identically. -/
theorem discreteLaplacian_eq_two_mul_sub_rwMarkovOp {N : ℕ} (D : ℝ) (f : ZMod N → ℂ) (x : ZMod N) :
    discreteLaplacian D f x = 2 * (D : ℂ) * (f x - rwMarkovOp f x) := by
  unfold discreteLaplacian rwMarkovOp
  ring

/-- Plane-wave Fourier basis mode `e_k(x) = stdAddChar (x * k) = exp(2 π i x k / N)` on `ZMod N`. -/
def fourierMode (N : ℕ) [NeZero N] (k x : ZMod N) : ℂ :=
  ZMod.stdAddChar (x * k)

/-- Fundamental trigonometric identity for `ZMod.stdAddChar`:
`stdAddChar k + stdAddChar (-k) = 2 cos(2 π k / N)`. -/
theorem stdAddChar_add_neg_eq_two_cos {N : ℕ} [NeZero N] (k : ZMod N) :
    ZMod.stdAddChar k + ZMod.stdAddChar (-k) =
      ((2 * Real.cos (latticeWaveNumber N k) : ℝ) : ℂ) := by
  have hk : ZMod.stdAddChar k = Complex.exp (((latticeWaveNumber N k : ℝ) : ℂ) * Complex.I) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    unfold latticeWaveNumber
    push_cast
    congr 1
    ring
  have hneg : ZMod.stdAddChar (-k) =
      Complex.exp (-(((latticeWaveNumber N k : ℝ) : ℂ) * Complex.I)) := by
    rw [AddChar.map_neg_eq_inv, hk, ← Complex.exp_neg]
  rw [hk, hneg, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos,
    neg_mul]
  ring

/-- **Exact Eigenvalue Identity on Fourier Modes (`ZMod N`):**
every plane-wave mode `e_k(x) = stdAddChar (x * k)` is an exact eigenvector of the nearest-neighbour
discrete Laplacian `discreteLaplacian D` with real eigenvalue `λ(k) = 2 D (1 - cos (2 π k / N))`. -/
theorem discreteLaplacian_fourierMode_eigenvalue {N : ℕ} [NeZero N] (D : ℝ) (k x : ZMod N) :
    discreteLaplacian D (fourierMode N k) x =
      ((latticeResetRate D (latticeWaveNumber N k) : ℝ) : ℂ) * fourierMode N k x := by
  unfold discreteLaplacian fourierMode latticeResetRate
  have hplus : ZMod.stdAddChar ((x + 1) * k) = ZMod.stdAddChar (x * k) * ZMod.stdAddChar k := by
    rw [add_mul, one_mul, AddChar.map_add_eq_mul]
  have hminus : ZMod.stdAddChar ((x - 1) * k) = ZMod.stdAddChar (x * k) * ZMod.stdAddChar (-k) := by
    rw [sub_mul, one_mul, sub_eq_add_neg, AddChar.map_add_eq_mul]
  rw [hplus, hminus]
  have hfac :
      (D : ℂ) * (2 * ZMod.stdAddChar (x * k) - ZMod.stdAddChar (x * k) * ZMod.stdAddChar k -
        ZMod.stdAddChar (x * k) * ZMod.stdAddChar (-k)) =
      (D : ℂ) * (2 - (ZMod.stdAddChar k + ZMod.stdAddChar (-k))) * ZMod.stdAddChar (x * k) := by
    ring
  rw [hfac, stdAddChar_add_neg_eq_two_cos k]
  push_cast
  ring

/-- **Exact DFT Diagonalization of the Nearest-Neighbour Random-Walk Markov Operator (`ZMod.dft`):**
applying `rwMarkovOp` multiplies the `k`-th discrete Fourier coefficient `ZMod.dft f k` by
`cos(2 π k / N)`. -/
theorem dft_rwMarkovOp {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (rwMarkovOp f) k =
      ((Real.cos (latticeWaveNumber N k) : ℝ) : ℂ) * ZMod.dft f k := by
  simp only [ZMod.dft_apply, smul_eq_mul, rwMarkovOp]
  have hsplit :
      (∑ j : ZMod N, ZMod.stdAddChar (-(j * k)) * ((f (j - 1) + f (j + 1)) / 2)) =
      (1 / 2 : ℂ) * (∑ j : ZMod N, ZMod.stdAddChar (-(j * k)) * f (j - 1)) +
      (1 / 2 : ℂ) * (∑ j : ZMod N, ZMod.stdAddChar (-(j * k)) * f (j + 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsplit]
  have h1 :
      (∑ j : ZMod N, ZMod.stdAddChar (-(j * k)) * f (j - 1)) =
      ZMod.stdAddChar (-k) * ∑ u : ZMod N, ZMod.stdAddChar (-(u * k)) * f u := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight (1 : ZMod N))
      (fun j => ZMod.stdAddChar (-(j * k)) * f (j - 1))
      (fun u => ZMod.stdAddChar (-k) * (ZMod.stdAddChar (-(u * k)) * f u)) fun j => ?_
    simp only [Equiv.subRight_apply]
    have harg : -(j * k) = -k + -((j - 1) * k) := by ring
    rw [harg, AddChar.map_add_eq_mul, mul_assoc]
  have h2 :
      (∑ j : ZMod N, ZMod.stdAddChar (-(j * k)) * f (j + 1)) =
      ZMod.stdAddChar k * ∑ u : ZMod N, ZMod.stdAddChar (-(u * k)) * f u := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod N))
      (fun j => ZMod.stdAddChar (-(j * k)) * f (j + 1))
      (fun u => ZMod.stdAddChar k * (ZMod.stdAddChar (-(u * k)) * f u)) fun j => ?_
    have harg : -(j * k) = k + -((j + 1) * k) := by ring
    simp only [Equiv.coe_addRight]
    rw [harg, AddChar.map_add_eq_mul, mul_assoc]
  rw [h1, h2]
  have hcomb :
      (1 / 2 : ℂ) * (ZMod.stdAddChar (-k) * ∑ u : ZMod N, ZMod.stdAddChar (-(u * k)) * f u) +
      (1 / 2 : ℂ) * (ZMod.stdAddChar k * ∑ u : ZMod N, ZMod.stdAddChar (-(u * k)) * f u) =
      ((1 / 2 : ℂ) * (ZMod.stdAddChar k + ZMod.stdAddChar (-k))) *
        ∑ u : ZMod N, ZMod.stdAddChar (-(u * k)) * f u := by
    ring
  rw [hcomb, stdAddChar_add_neg_eq_two_cos k]
  push_cast
  ring

/-- **Exact DFT Diagonalization of the Discrete Laplacian (`ZMod.dft`):**
for any function `f : ZMod N → ℂ`, the `k`-th Fourier mode of `discreteLaplacian D f` equals
`λ(k) * (ZMod.dft f k)` where `λ(k) = 2 D (1 - cos (2 π k / N))`. -/
theorem dft_discreteLaplacian {N : ℕ} [NeZero N] (D : ℝ) (f : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (discreteLaplacian D f) k =
      ((latticeResetRate D (latticeWaveNumber N k) : ℝ) : ℂ) * ZMod.dft f k := by
  have hfun : discreteLaplacian D f = fun x => 2 * (D : ℂ) * (f x - rwMarkovOp f x) :=
    funext (discreteLaplacian_eq_two_mul_sub_rwMarkovOp D f)
  rw [hfun, ZMod.dft_const_mul]
  dsimp only
  have hsub : ZMod.dft (fun x => f x - rwMarkovOp f x) k = ZMod.dft f k - ZMod.dft (rwMarkovOp f) k := by
    change ZMod.dft (f - rwMarkovOp f) k = _
    rw [map_sub]
    rfl
  rw [hsub, dft_rwMarkovOp f k]
  unfold latticeResetRate
  push_cast
  ring

/-- Multi-axis nearest-neighbour discrete Laplacian on the `d`-dimensional torus `Fin d → ZMod N`. -/
def torusLaplacian {d N : ℕ} (D : ℝ) (f : (Fin d → ZMod N) → ℂ) (x : Fin d → ZMod N) : ℂ :=
  ∑ i : Fin d, (D : ℂ) *
    (2 * f x - f (Function.update x i (x i + 1)) - f (Function.update x i (x i - 1)))

/-- Product Fourier mode `∏ i, stdAddChar (x i * k i)` on the `d`-dimensional torus `Fin d → ZMod N`. -/
def torusFourierMode (d N : ℕ) [NeZero N] (k x : Fin d → ZMod N) : ℂ :=
  ∏ i : Fin d, ZMod.stdAddChar (x i * k i)

/-- **Exact Per-Axis Eigenvalue Identity on the `d`-Dimensional Torus `(Fin d → ZMod N)`:**
the eigenvalue of `torusLaplacian D` on mode `k : Fin d → ZMod N` is the exact per-axis sum
`∑ i : Fin d, 2 D (1 - cos (2 π (k i) / N))`. -/
theorem torusLaplacian_fourierMode_eigenvalue {d N : ℕ} [NeZero N] (D : ℝ)
    (k x : Fin d → ZMod N) :
    torusLaplacian D (torusFourierMode d N k) x =
      ((∑ i : Fin d, latticeResetRate D (latticeWaveNumber N (k i)) : ℝ) : ℂ) *
        torusFourierMode d N k x := by
  unfold torusLaplacian
  rw [Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hupdate : ∀ (s : ZMod N),
      torusFourierMode d N k (Function.update x i (x i + s)) =
        torusFourierMode d N k x * ZMod.stdAddChar (s * k i) := by
    intro s
    unfold torusFourierMode
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest :
        (∏ j ∈ Finset.univ.erase i, ZMod.stdAddChar (Function.update x i (x i + s) j * k j)) =
          ∏ j ∈ Finset.univ.erase i, ZMod.stdAddChar (x j * k j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest, Function.update_self, add_mul, AddChar.map_add_eq_mul]
    ring
  have hplus := hupdate 1
  have hminus :
      torusFourierMode d N k (Function.update x i (x i - 1)) =
        torusFourierMode d N k x * ZMod.stdAddChar (-k i) := by
    simpa [sub_eq_add_neg] using hupdate (-1)
  rw [hplus, hminus, one_mul]
  have hfac :
      (D : ℂ) * (2 * torusFourierMode d N k x -
          torusFourierMode d N k x * ZMod.stdAddChar (k i) -
          torusFourierMode d N k x * ZMod.stdAddChar (-k i)) =
        (D : ℂ) * (2 - (ZMod.stdAddChar (k i) + ZMod.stdAddChar (-k i))) *
          torusFourierMode d N k x := by
    ring
  rw [hfac, stdAddChar_add_neg_eq_two_cos (k i)]
  unfold latticeResetRate
  push_cast
  ring

/-- General symmetric step-law random-walk generator on `ZMod N`:
`(1 / dt) * (f x - ∑ s, w s * f (x + s))` for step distribution `w : ZMod N → ℝ` with tick `dt`. -/
def symmetricWalkGenerator {N : ℕ} [NeZero N] (w : ZMod N → ℝ) (dt : ℝ)
    (f : ZMod N → ℂ) (x : ZMod N) : ℂ :=
  ((1 / dt : ℝ) : ℂ) * (f x - ∑ s : ZMod N, (w s : ℂ) * f (x + s))

/-- **General Symmetric Step-Law DFT Eigenvalue Identity on `ZMod N`:**
for any symmetric probability step law `w` on `ZMod N` (`∀ s, w (-s) = w s`, `∑ s, w s = 1`),
`ZMod.dft (symmetricWalkGenerator w dt f) k = λ_w(k) * ZMod.dft f k` with
`λ_w(k) = (1 / dt) * ∑ s, w s * (1 - cos(2 π (s * k) / N))`. -/
theorem dft_symmetricWalkGenerator {N : ℕ} [NeZero N] (w : ZMod N → ℝ) (dt : ℝ)
    (hw_symm : ∀ s : ZMod N, w (-s) = w s) (hw_sum : ∑ s : ZMod N, w s = 1)
    (f : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (symmetricWalkGenerator w dt f) k =
      (((1 / dt) * ∑ s : ZMod N, w s * (1 - Real.cos (latticeWaveNumber N (s * k))) : ℝ) : ℂ) *
        ZMod.dft f k := by
  have hfun : symmetricWalkGenerator w dt f =
      fun x => ((1 / dt : ℝ) : ℂ) * (f x - ∑ s : ZMod N, (w s : ℂ) * f (x + s)) := by
    funext x
    rfl
  rw [hfun, ZMod.dft_const_mul]
  dsimp only
  have hconv :
      ZMod.dft (fun x => ∑ s : ZMod N, (w s : ℂ) * f (x + s)) k =
        (∑ s : ZMod N, (w s : ℂ) * ZMod.stdAddChar (s * k)) * ZMod.dft f k := by
    simp only [ZMod.dft_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    calc
      ∑ j : ZMod N, ZMod.stdAddChar (-(j * k)) * ∑ s : ZMod N, (w s : ℂ) * f (j + s)
          = ∑ j : ZMod N, ∑ s : ZMod N, (w s : ℂ) * (ZMod.stdAddChar (-(j * k)) * f (j + s)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => ?_
              ring
      _ = ∑ s : ZMod N, ∑ j : ZMod N, (w s : ℂ) * (ZMod.stdAddChar (-(j * k)) * f (j + s)) :=
            Finset.sum_comm
      _ = ∑ s : ZMod N, (w s : ℂ) * ZMod.stdAddChar (s * k) *
            ∑ u : ZMod N, ZMod.stdAddChar (-(u * k)) * f u := by
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [← Finset.mul_sum, mul_assoc]
              congr 1
              rw [Finset.mul_sum]
              refine Fintype.sum_equiv (Equiv.addRight s)
                (fun j => ZMod.stdAddChar (-(j * k)) * f (j + s))
                (fun u => ZMod.stdAddChar (s * k) * (ZMod.stdAddChar (-(u * k)) * f u)) fun j => ?_
              simp only [Equiv.coe_addRight]
              have harg : -(j * k) = s * k + -((j + s) * k) := by ring
              rw [harg, AddChar.map_add_eq_mul, mul_assoc]
  have hsub :
      ZMod.dft (fun x => f x - ∑ s : ZMod N, (w s : ℂ) * f (x + s)) k =
        ZMod.dft f k - ZMod.dft (fun x => ∑ s : ZMod N, (w s : ℂ) * f (x + s)) k := by
    change ZMod.dft (f - fun x => ∑ s : ZMod N, (w s : ℂ) * f (x + s)) k = _
    rw [map_sub]
    rfl
  rw [hsub, hconv]
  have hchar :
      (∑ s : ZMod N, (w s : ℂ) * ZMod.stdAddChar (s * k)) =
        ((∑ s : ZMod N, w s * Real.cos (latticeWaveNumber N (s * k)) : ℝ) : ℂ) := by
    have hneg_sum :
        (∑ s : ZMod N, (w s : ℂ) * ZMod.stdAddChar (-(s * k))) =
          ∑ s : ZMod N, (w s : ℂ) * ZMod.stdAddChar (s * k) := by
      refine Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun s => ?_
      simp [Equiv.neg_apply, hw_symm s]
    have h2 :
        2 * (∑ s : ZMod N, (w s : ℂ) * ZMod.stdAddChar (s * k)) =
          2 * ((∑ s : ZMod N, w s * Real.cos (latticeWaveNumber N (s * k)) : ℝ) : ℂ) := by
      calc
        2 * (∑ s : ZMod N, (w s : ℂ) * ZMod.stdAddChar (s * k))
            = (∑ s : ZMod N, (w s : ℂ) * ZMod.stdAddChar (s * k)) +
                (∑ s : ZMod N, (w s : ℂ) * ZMod.stdAddChar (-(s * k))) := by
                  rw [hneg_sum]; ring
        _ = ∑ s : ZMod N, (w s : ℂ) * (ZMod.stdAddChar (s * k) + ZMod.stdAddChar (-(s * k))) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun s _ => by ring
        _ = ∑ s : ZMod N, (w s : ℂ) * ((2 * Real.cos (latticeWaveNumber N (s * k)) : ℝ) : ℂ) := by
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [stdAddChar_add_neg_eq_two_cos (s * k)]
        _ = 2 * ((∑ s : ZMod N, w s * Real.cos (latticeWaveNumber N (s * k)) : ℝ) : ℂ) := by
              rw [Complex.ofReal_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => ?_
              push_cast
              ring
    exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) h2
  rw [hchar]
  have h1 :
      (1 : ℂ) - ((∑ s : ZMod N, w s * Real.cos (latticeWaveNumber N (s * k)) : ℝ) : ℂ) =
        ((∑ s : ZMod N, w s * (1 - Real.cos (latticeWaveNumber N (s * k))) : ℝ) : ℂ) := by
    have hR :
        1 - ∑ s : ZMod N, w s * Real.cos (latticeWaveNumber N (s * k)) =
          ∑ s : ZMod N, w s * (1 - Real.cos (latticeWaveNumber N (s * k))) := by
      have hdist :
          (∑ s : ZMod N, w s * (1 - Real.cos (latticeWaveNumber N (s * k)))) =
            (∑ s : ZMod N, w s) - ∑ s : ZMod N, w s * Real.cos (latticeWaveNumber N (s * k)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [hdist, hw_sum]
    rw [← hR]
    push_cast
    rfl
  calc
    ((1 / dt : ℝ) : ℂ) * (ZMod.dft f k -
        ((∑ s : ZMod N, w s * Real.cos (latticeWaveNumber N (s * k)) : ℝ) : ℂ) * ZMod.dft f k)
      = ((1 / dt : ℝ) : ℂ) * ((1 -
          ((∑ s : ZMod N, w s * Real.cos (latticeWaveNumber N (s * k)) : ℝ) : ℂ)) * ZMod.dft f k) := by
            ring
    _ = ((1 / dt : ℝ) : ℂ) *
          (((∑ s : ZMod N, w s * (1 - Real.cos (latticeWaveNumber N (s * k))) : ℝ) : ℂ) *
            ZMod.dft f k) := by rw [h1]
    _ = (((1 / dt) * ∑ s : ZMod N, w s * (1 - Real.cos (latticeWaveNumber N (s * k))) : ℝ) : ℂ) *
          ZMod.dft f k := by
            push_cast
            ring

/-! ### 1c. Explicit Two-Sided Bounds `D k² (1 - k² / 12) ≤ 2 D (1 - cos k) ≤ D k²` and Monotonicity -/

/-- Fourth-order Taylor upper bound on cosine: `cos k ≤ 1 - k² / 2 + k⁴ / 24` for all `k : ℝ`. -/
theorem cos_le_one_sub_sq_div_two_add_pow_four (k : ℝ) :
    Real.cos k ≤ 1 - k ^ 2 / 2 + k ^ 4 / 24 := by
  wlog hk : 0 ≤ k generalizing k
  · have h := this (-k) (by linarith)
    have h4 : (-k) ^ 4 = k ^ 4 := by ring
    have h2 : (-k) ^ 2 = k ^ 2 := by ring
    rw [Real.cos_neg, h2, h4] at h
    exact h
  let g : ℝ → ℝ := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t
  have hderiv : ∀ t : ℝ, HasDerivAt g (Real.sin t - (t - t ^ 3 / 6)) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2 / 2 + x ^ 4 / 24) (-t + t ^ 3 / 6) t := by
      have ha : HasDerivAt (fun x : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const t 1
      have hb : HasDerivAt (fun x : ℝ => x ^ 2 / 2) ((2 * t ^ 1) / 2) t :=
        (hasDerivAt_pow 2 t).div_const 2
      have hc : HasDerivAt (fun x : ℝ => x ^ 4 / 24) ((4 * t ^ 3) / 24) t :=
        (hasDerivAt_pow 4 t).div_const 24
      convert (ha.sub hb).add hc using 1
      ring
    convert h1.sub (Real.hasDerivAt_cos t) using 1
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    rw [(hderiv t).deriv]
    linarith [Real.sin_gt_sub_cube ht]
  have h0 : g 0 ≤ g k := hmono (Set.mem_Ici.mpr le_rfl) hk hk
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h0
  dsimp only [g] at h0
  linarith

/-- **Upper bound:** `2 D (1 - cos k) ≤ D k²` for every `D ≥ 0` and `k : ℝ`. -/
theorem latticeResetRate_le {D : ℝ} (hD : 0 ≤ D) (k : ℝ) :
    latticeResetRate D k ≤ D * k ^ 2 := by
  unfold latticeResetRate
  have hcos : 1 - k ^ 2 / 2 ≤ Real.cos k := Real.one_sub_sq_div_two_le_cos
  nlinarith

/-- **Lower bound:** `D k² (1 - k² / 12) ≤ 2 D (1 - cos k)` for every `D ≥ 0` and `k : ℝ`. -/
theorem latticeResetRate_ge {D : ℝ} (hD : 0 ≤ D) (k : ℝ) :
    D * k ^ 2 * (1 - k ^ 2 / 12) ≤ latticeResetRate D k := by
  unfold latticeResetRate
  have hcos : Real.cos k ≤ 1 - k ^ 2 / 2 + k ^ 4 / 24 :=
    cos_le_one_sub_sq_div_two_add_pow_four k
  nlinarith

/-- **Combined explicit two-sided bounds:**
`D k² (1 - k² / 12) ≤ 2 D (1 - cos k) ≤ D k²` for all `D ≥ 0` and `k : ℝ`. -/
theorem latticeResetRate_bounds {D : ℝ} (hD : 0 ≤ D) (k : ℝ) :
    D * k ^ 2 * (1 - k ^ 2 / 12) ≤ latticeResetRate D k ∧
    latticeResetRate D k ≤ D * k ^ 2 :=
  ⟨latticeResetRate_ge hD k, latticeResetRate_le hD k⟩

/-- **Small-wavenumber asymptotic `λ(k) ~ D k²` as `k → 0` (`D > 0`):**
the ratio `2 D (1 - cos k) / (D k²) → 1` as `k → 0, k ≠ 0`, and `latticeResetRate D ~[𝓝[≠] 0] (D · k²)`. -/
theorem latticeResetRate_tendsto_ratio_one {D : ℝ} (hD : 0 < D) :
    Tendsto (fun k : ℝ => latticeResetRate D k / (D * k ^ 2)) (𝓝[≠] 0) (𝓝 1) := by
  have hlo : Tendsto (fun k : ℝ => 1 - k ^ 2 / 12) (𝓝[≠] 0) (𝓝 1) := by
    have hcont : Continuous (fun k : ℝ => 1 - k ^ 2 / 12) := by fun_prop
    have h0 := hcont.tendsto 0
    norm_num at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with k hk
    have hk2 : 0 < D * k ^ 2 := mul_pos hD (sq_pos_of_ne_zero hk)
    rw [le_div_iff₀ hk2]
    have := latticeResetRate_ge hD.le k
    linarith
  · filter_upwards [self_mem_nhdsWithin] with k hk
    have hk2 : 0 < D * k ^ 2 := mul_pos hD (sq_pos_of_ne_zero hk)
    rw [div_le_iff₀ hk2, one_mul]
    exact latticeResetRate_le hD.le k

/-- Asymptotic equivalence form `latticeResetRate D ~[𝓝[≠] 0] (fun k => D * k²)`. -/
theorem latticeResetRate_isEquivalent {D : ℝ} (hD : 0 < D) :
    (fun k : ℝ => latticeResetRate D k) ~[𝓝[≠] 0] (fun k : ℝ => D * k ^ 2) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · exact latticeResetRate_tendsto_ratio_one hD
  · filter_upwards [self_mem_nhdsWithin] with k hk
    exact (mul_pos hD (sq_pos_of_ne_zero hk)).ne'

/-- **Strict monotonicity on `[0, π]`:** for `D > 0`, `λ(k) = 2 D (1 - cos k)` is strictly
increasing on `[0, π]`. -/
theorem latticeResetRate_strictMonoOn {D : ℝ} (hD : 0 < D) :
    StrictMonoOn (latticeResetRate D) (Set.Icc 0 Real.pi) := by
  intro x hx y hy hxy
  unfold latticeResetRate
  have hcos : Real.cos y < Real.cos x := Real.strictAntiOn_cos hx hy hxy
  nlinarith

/-- **Strict monotonicity on `(0, π]`:** for `D > 0`, `λ(k) = 2 D (1 - cos k)` is strictly
increasing on `(0, π]`. -/
theorem latticeResetRate_strictMonoOn_Ioc {D : ℝ} (hD : 0 < D) :
    StrictMonoOn (latticeResetRate D) (Set.Ioc 0 Real.pi) :=
  (latticeResetRate_strictMonoOn hD).mono Set.Ioc_subset_Icc_self

/-! ### 1d. Diffusivity / Viscosity `ν := stepVariance / (2 * tick)` (Einstein 1905 / Green–Kubo) and Continuum Limit -/

/-- **Microscopic collision diffusivity / kinematic viscosity (Einstein 1905 / Green–Kubo):**
`ν := stepVariance / (2 * tick)`.

**CONJECTURE (physical identification):** Identifying the bath's microscopic collision diffusivity
`stepVariance / (2 * tick)` with the macroscopic fluid kinematic viscosity `ν` is an explicit
physical identification (Einstein 1905; Green 1954 / Kubo 1957). -/
def collisionDiffusivity (stepVariance tick : ℝ) : ℝ :=
  stepVariance / (2 * tick)

theorem collisionDiffusivity_pos {stepVariance tick : ℝ}
    (hv : 0 < stepVariance) (ht : 0 < tick) :
    0 < collisionDiffusivity stepVariance tick :=
  div_pos hv (mul_pos two_pos ht)

/-- Lattice reset rate at lattice spacing `a` and tick `dt` for physical wavenumber `k`:
`(1 / dt) * (1 - cos (k * a))`. -/
def spacedLatticeResetRate (a dt k : ℝ) : ℝ :=
  (1 / dt) * (1 - Real.cos (k * a))

/-- Expressing `spacedLatticeResetRate a dt k` in terms of `latticeResetRate` and
`ν = collisionDiffusivity (a²) dt`. -/
theorem spacedLatticeResetRate_eq {a dt : ℝ} (ha : a ≠ 0) (hdt : dt ≠ 0) (k : ℝ) :
    spacedLatticeResetRate a dt k =
      latticeResetRate (collisionDiffusivity (a ^ 2) dt) (k * a) / a ^ 2 := by
  unfold spacedLatticeResetRate latticeResetRate collisionDiffusivity
  field_simp [ha, hdt]

/-- Explicit two-sided bounds on `spacedLatticeResetRate a dt k` against `ν k² = resetRate ν k`
where `ν = collisionDiffusivity (a²) dt`:
`ν k² (1 - (k a)² / 12) ≤ (1 / dt)(1 - cos (k a)) ≤ ν k²`. -/
theorem spacedLatticeResetRate_bounds {a dt : ℝ} (ha : 0 < a) (hdt : 0 < dt) (k : ℝ) :
    let ν := collisionDiffusivity (a ^ 2) dt
    ν * k ^ 2 * (1 - (k * a) ^ 2 / 12) ≤ spacedLatticeResetRate a dt k ∧
    spacedLatticeResetRate a dt k ≤ K41FromLedger.resetRate ν k := by
  dsimp only [K41FromLedger.resetRate]
  set ν := collisionDiffusivity (a ^ 2) dt
  have hν : 0 < ν := collisionDiffusivity_pos (sq_pos_of_pos ha) hdt
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  rw [spacedLatticeResetRate_eq ha.ne' hdt.ne' k]
  have hb := latticeResetRate_bounds hν.le (k * a)
  constructor
  · rw [le_div_iff₀ ha2]
    have hmul : ν * k ^ 2 * (1 - (k * a) ^ 2 / 12) * a ^ 2 =
        ν * (k * a) ^ 2 * (1 - (k * a) ^ 2 / 12) := by ring
    rw [hmul]
    exact hb.1
  · rw [div_le_iff₀ ha2]
    have hmul : ν * k ^ 2 * a ^ 2 = ν * (k * a) ^ 2 := by ring
    rw [hmul]
    exact hb.2

/-- **Continuum limit recovers `K41FromLedger.resetRate ν k = ν k²` exactly:**
at fixed diffusivity `ν > 0`, as lattice spacing `a → 0` (`a ≠ 0`), the spaced lattice reset rate
`2 ν (1 - cos (k a)) / a²` converges to `K41FromLedger.resetRate ν k = ν k²`. -/
theorem spacedLatticeResetRate_tendsto_resetRate {ν : ℝ} (hν : 0 < ν) (k : ℝ) :
    Tendsto (fun a : ℝ => latticeResetRate ν (k * a) / a ^ 2) (𝓝[≠] 0)
      (𝓝 (K41FromLedger.resetRate ν k)) := by
  unfold K41FromLedger.resetRate
  have hlo : Tendsto (fun a : ℝ => ν * k ^ 2 * (1 - (k * a) ^ 2 / 12)) (𝓝[≠] 0) (𝓝 (ν * k ^ 2)) := by
    have hcont : Continuous (fun a : ℝ => ν * k ^ 2 * (1 - (k * a) ^ 2 / 12)) := by fun_prop
    have h0 := hcont.tendsto 0
    simp only [mul_zero, zero_pow two_ne_zero, zero_div, sub_zero, mul_one] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with a ha
    have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
    rw [le_div_iff₀ ha2]
    have hmul : ν * k ^ 2 * (1 - (k * a) ^ 2 / 12) * a ^ 2 =
        ν * (k * a) ^ 2 * (1 - (k * a) ^ 2 / 12) := by ring
    rw [hmul]
    exact latticeResetRate_ge hν.le (k * a)
  · filter_upwards [self_mem_nhdsWithin] with a ha
    have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
    rw [div_le_iff₀ ha2]
    have hmul : ν * k ^ 2 * a ^ 2 = ν * (k * a) ^ 2 := by ring
    rw [hmul]
    exact latticeResetRate_le hν.le (k * a)

/-! ### 1e. Discharging H2' (`MomentumFluxViscousIdentification`) and H1's `ν k²` Reset Input -/

/-- **New, Smaller Residual Replacing H2' (`ModeDiscardMutualInfoIdentification`):**
Rather than postulating the macroscopic continuum Navier–Stokes inequality
`ε_cut ≤ ν |∇u|²` (`StosszahlFromErasure.MomentumFluxViscousIdentification`), we only identify
the per-mode discarded mutual-information heat rate through the marginal cut (`modeDiscardRate i`)
with the bath's discrete lattice collision reset rate `spacedLatticeResetRate a dt (k i)` times
the mode weight `E i`.

The quadratic `ν k²` bound (`ν := a² / (2 dt)`, `ε_cut ≤ ν ∑ k_i² E_i = ν |∇u|²`) is then a
**proved theorem** (`discharge_momentumFluxViscousIdentification`) following from
`spacedLatticeResetRate_bounds`.

**CONJECTURE (physical identification — smaller residual):** Equating/bounding each Fourier mode's
marginal-cut discarded mutual-information heat rate by `λ_a(k_i) * E_i` is the sole remaining
microscopic-to-mode identification (strictly smaller than postulating `ν |∇u|²`). -/
structure ModeDiscardMutualInfoIdentification (ι : Type*) [Fintype ι] (ε_cut : ℝ) where
  /-- Lattice collision step spacing `a > 0` (step variance `= a²`). -/
  a : ℝ
  ha : 0 < a
  /-- Microscopic collision tick duration `dt > 0`. -/
  dt : ℝ
  hdt : 0 < dt
  /-- Wavenumber `k i` of spatial mode `i : ι`. -/
  k : ι → ℝ
  /-- Nonnegative mode energy / spectral occupation `E i ≥ 0` of mode `i : ι`. -/
  E : ι → ℝ
  hE : ∀ i, 0 ≤ E i
  /-- Per-mode discarded mutual-information heat rate through the marginal cut. -/
  modeDiscardRate : ι → ℝ
  /-- Total microscopic cut correlation-erasure heat rate is the sum over modes. -/
  cutHeatRate_eq_sum : ε_cut = ∑ i : ι, modeDiscardRate i
  /-- **Residual identification (CONJECTURE):** the per-mode discarded mutual-information heat rate
  through the marginal cut is bounded by the bath's lattice collision reset rate `λ_a(k_i) * E_i`. -/
  modeDiscard_le_latticeReset :
    ∀ i : ι, modeDiscardRate i ≤ spacedLatticeResetRate a dt (k i) * E i

/-- **Discharging Residual H2' (`StosszahlFromErasure.MomentumFluxViscousIdentification`):**
from the smaller mode-wise marginal-cut identification `ModeDiscardMutualInfoIdentification`,
combining `ν := collisionDiffusivity (a²) dt` with the proved lattice upper bound
`spacedLatticeResetRate a dt k ≤ ν k²` yields `MomentumFluxViscousIdentification ε_cut` as a
proved construction, with `gradUSq = ∑ i, (k i)² * E i` (Parseval gradient norm). -/
def discharge_momentumFluxViscousIdentification {ι : Type*} [Fintype ι] {ε_cut : ℝ}
    (id : ModeDiscardMutualInfoIdentification ι ε_cut) :
    StosszahlFromErasure.MomentumFluxViscousIdentification ε_cut where
  ν := collisionDiffusivity (id.a ^ 2) id.dt
  gradUSq := ∑ i : ι, (id.k i) ^ 2 * id.E i
  hν := collisionDiffusivity_pos (sq_pos_of_pos id.ha) id.hdt
  hgrad := Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (id.hE i)
  cutHeatRate_le_viscous := by
    calc
      ε_cut = ∑ i : ι, id.modeDiscardRate i := id.cutHeatRate_eq_sum
      _ ≤ ∑ i : ι, collisionDiffusivity (id.a ^ 2) id.dt * ((id.k i) ^ 2 * id.E i) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hlat := (spacedLatticeResetRate_bounds id.ha id.hdt (id.k i)).2
            unfold K41FromLedger.resetRate at hlat
            calc
              id.modeDiscardRate i ≤ spacedLatticeResetRate id.a id.dt (id.k i) * id.E i :=
                id.modeDiscard_le_latticeReset i
              _ ≤ (collisionDiffusivity (id.a ^ 2) id.dt * (id.k i) ^ 2) * id.E i :=
                mul_le_mul_of_nonneg_right hlat (id.hE i)
              _ = collisionDiffusivity (id.a ^ 2) id.dt * ((id.k i) ^ 2 * id.E i) := by ring
      _ = collisionDiffusivity (id.a ^ 2) id.dt * ∑ i : ι, (id.k i) ^ 2 * id.E i :=
            (Finset.mul_sum _ _ _).symm

/-- **Discharged Continuum Viscous Floor (`stosszahlansatz_k41_viscous_floor_from_collisions`):**
restates `StosszahlFromErasure.stosszahlansatz_k41_viscous_floor_of_identification` with
`MomentumFluxViscousIdentification` completely discharged by `ModeDiscardMutualInfoIdentification`
and `ν = collisionDiffusivity (a²) dt`. -/
theorem stosszahlansatz_k41_viscous_floor_from_collisions
    {A B ι Cell : Type*} [Fintype A] [Fintype B] [Fintype ι]
    {Re K γ ω τ δt Q_tick : ℝ}
    (hRe : 0 < Re) (hK : 0 < K) (hK2 : 2 ≤ Re ^ ((3 : ℝ) / 4))
    (hrate : γ = Re * K ^ (2 / 3 : ℝ)) (hbal : γ = K ^ 2)
    (bath : Landauer.ThermalBath)
    (T : (A × B) ≃ (A × B)) (pA : Landauer.ProbDist A) (pB : Landauer.ProbDist B)
    (hCorr : (pA.prod pB).mapEquiv T ≠ productProject ((pA.prod pB).mapEquiv T))
    (hδt : 0 < δt) (hτ : 0 < τ)
    (hQ : bath.kT * Real.log 2 * mutualInfoBits ((pA.prod pB).mapEquiv T) ≤ Q_tick)
    (id : ModeDiscardMutualInfoIdentification ι (Q_tick / δt))
    {d : ℕ}
    (hcut : Whole.RecordRestriction (Whole.resolvedVertex ⌊K⌋₊) (Whole.channelProduct (Fin d)))
    (hcorr : (d : ℝ) ≤ (mutualInfoBits ((pA.prod pB).mapEquiv T) / δt) * τ)
    (reg : Registration.Registrar Cell) (rec : Registration.Record Cell)
    (hkT_eq : reg.kT = bath.kT)
    (hP : (d : ℝ) ≤ (rec.card : ℝ))
    (Kfn : ℝ → ℝ) (γfn : ℝ → ℝ → ℝ)
    (hbal_ev : ∀ᶠ R in atTop, 0 < Kfn R ∧
      γfn R (Kfn R) = R * (Kfn R) ^ (2 / 3 : ℝ) ∧
      γfn R (Kfn R) = (Kfn R) ^ 2)
    (hexp : Tendsto (fun n : ℕ => Real.log (Whole.recordMatrixRank n) / Real.log n)
      atTop (𝓝 ω)) :
    let ν := collisionDiffusivity (id.a ^ 2) id.dt
    let gradUSq := ∑ i : ι, (id.k i) ^ 2 * id.E i
    K = Re ^ (3 / 4 : ℝ) ∧
    (Tendsto (fun R => Real.log (Whole.maximalRecordSide ⌊Kfn R⌋₊) / Real.log R) atTop (𝓝 1) ↔
      ω = 9 / 4) ∧
    ((1 : ℝ) / 64) * (bath.k * bath.T * Real.log 2) * Re ^ ((9 : ℝ) / 4) ≤
      reg.recordHeat rec ∧
    ((1 : ℝ) / 64) * (bath.k * bath.T * Real.log 2) * Re ^ ((9 : ℝ) / 4) ≤
      (ν * gradUSq) * τ :=
  StosszahlFromErasure.stosszahlansatz_k41_viscous_floor_of_identification
    hRe hK hK2 hrate hbal bath T pA pB hCorr hδt hτ hQ
    (discharge_momentumFluxViscousIdentification id) hcut hcorr reg rec hkT_eq hP
    Kfn γfn hbal_ev hexp

/-- **Collision-Derived Cascade Cutoff (`CollisionResetCutoff`, discharging H1's `ν k²` input):**
takes the microscopic bath collision step variance `stepVariance > 0` and tick `tick > 0` instead
of an abstract kinematic viscosity `ν`, sets `ν := collisionDiffusivity stepVariance tick`, and
balances the derived continuum collision reset rate `ν k_d²` (limit of `2 ν (1 - cos(k_d a)) / a²`
proved in `spacedLatticeResetRate_tendsto_resetRate`) against the quadratic ledger transfer rate
`1 / tau_d`. -/
structure CollisionResetCutoff where
  cascade : K41FromLedger.ShellCascade
  ledger : K41FromLedger.ShellLedgerCut
  eBit : ℝ
  heBit : 0 < eBit
  u : ℕ → ℝ
  hu : ∀ n, 0 < u n
  tau : ℕ → ℝ
  htau : ∀ n, 0 < tau n
  quadratic_tau : ∀ n, tau n = 1 / (cascade.k n * u n)
  flux_eq : ∀ n, u n ^ 2 / tau n = eBit * ledger.fluxOut n
  /-- Microscopic bath collision step variance `⟨Δx²⟩ > 0`. -/
  stepVariance : ℝ
  hstepVariance : 0 < stepVariance
  /-- Microscopic bath collision tick duration `Δt > 0`. -/
  tick : ℝ
  htick : 0 < tick
  /-- Resolving cutoff wavenumber `k_d > 0`, amplitude `u_d > 0`, and transfer time `tau_d > 0`. -/
  k_d : ℝ
  hk_d : 0 < k_d
  u_d : ℝ
  hu_d : 0 < u_d
  tau_d : ℝ
  htau_d : 0 < tau_d
  cutoff_quadratic_tau : tau_d = 1 / (k_d * u_d)
  cutoff_flux_eq : u_d ^ 2 / tau_d = eBit * ledger.recordFlux
  /-- Resolving cutoff balances the collision-derived diffusivity reset rate against `1 / tau_d`. -/
  cutoff_collision_balance :
    collisionDiffusivity stepVariance tick * k_d ^ 2 = 1 / tau_d

/-- Every `CollisionResetCutoff` constructs a `K41FromLedger.CascadeCutoffLedger` with
`nu = collisionDiffusivity stepVariance tick`, discharging H1's `ν k²` reset input. -/
def CollisionResetCutoff.toCascadeCutoffLedger (CC : CollisionResetCutoff) :
    K41FromLedger.CascadeCutoffLedger where
  cascade := CC.cascade
  ledger := CC.ledger
  eBit := CC.eBit
  heBit := CC.heBit
  u := CC.u
  hu := CC.hu
  tau := CC.tau
  htau := CC.htau
  quadratic_tau := CC.quadratic_tau
  flux_eq := CC.flux_eq
  nu := collisionDiffusivity CC.stepVariance CC.tick
  hnu := collisionDiffusivity_pos CC.hstepVariance CC.htick
  k_d := CC.k_d
  hk_d := CC.hk_d
  u_d := CC.u_d
  hu_d := CC.hu_d
  tau_d := CC.tau_d
  htau_d := CC.htau_d
  cutoff_quadratic_tau := CC.cutoff_quadratic_tau
  cutoff_flux_eq := CC.cutoff_flux_eq
  cutoff_reset_balance := CC.cutoff_collision_balance

/-- Discharging `hK41_visc` (`γ = K²`) and `K = Re^(3/4)` directly from microscopic bath collisions
(`CollisionResetCutoff`). -/
theorem hK41_visc_from_collisions (CC : CollisionResetCutoff) :
    let CL := CC.toCascadeCutoffLedger
    CL.nu = collisionDiffusivity CC.stepVariance CC.tick ∧
    CL.normalizedRate = CL.cutoffRatio ^ 2 ∧
    CL.cutoffRatio = CL.reynolds ^ ((3 : ℝ) / 4) :=
  ⟨rfl, CC.toCascadeCutoffLedger.hK41_visc_derived, CC.toCascadeCutoffLedger.cutoffRatio_eq⟩

end LatticeReset

/-! ## Part 2: General Reset Steepness `ν_β k^β` (`β > 2 / 3`), Exponents, Monotonicity, and `Turbulence.cellExp` -/

section GeneralResetSteepness

/-- General power-law per-mode reset rate `ν_β k^β` at wavenumber `k` with steepness `β`. -/
def generalResetRate (nu_beta beta k : ℝ) : ℝ :=
  nu_beta * k ^ beta

/-- At `β = 2`, `generalResetRate nu 2 k` equals `K41FromLedger.resetRate nu k = ν k²`. -/
theorem generalResetRate_two (nu k : ℝ) :
    generalResetRate nu 2 k = K41FromLedger.resetRate nu k := by
  unfold generalResetRate K41FromLedger.resetRate
  rw [Real.rpow_two]

/-- Dimensionless cutoff depth exponent `3 / (3 β - 2)` for reset steepness `β > 2 / 3`. -/
def cutoffExp (beta : ℝ) : ℝ :=
  3 / (3 * beta - 2)

/-- Registered cell-count exponent `d * 3 / (3 β - 2)` in `d` spatial dimensions for reset
steepness `β > 2 / 3`. -/
def cellCountExp (d : ℕ) (beta : ℝ) : ℝ :=
  (d : ℝ) * cutoffExp beta

/-- In `d = 3`, `cellCountExp 3 beta = 9 / (3 β - 2)`. -/
theorem cellCountExp_three_eq (beta : ℝ) :
    cellCountExp 3 beta = 9 / (3 * beta - 2) := by
  unfold cellCountExp cutoffExp
  push_cast
  ring

/-- Generalized Reynolds number `Re_β := U L^(β - 1) / ν_β`, equal to the ratio
`(U / L) / (ν_β (1 / L)^β)` of integral turnover rate to integral reset rate. -/
def generalReynolds (U L nu_beta beta : ℝ) : ℝ :=
  U * L ^ (beta - 1) / nu_beta

theorem generalReynolds_pos {U L nu_beta : ℝ} (hU : 0 < U) (hL : 0 < L) (hnu : 0 < nu_beta)
    (beta : ℝ) :
    0 < generalReynolds U L nu_beta beta :=
  div_pos (mul_pos hU (Real.rpow_pos_of_pos hL _)) hnu

/-- At `β = 2`, `generalReynolds U L nu 2 = U L / nu`, matching `CascadeLedger.reynolds`. -/
theorem generalReynolds_two_eq_cascadeLedger (C : K41FromLedger.CascadeLedger) :
    generalReynolds C.integralVelocity C.integralLength C.nu 2 = C.reynolds := by
  unfold generalReynolds K41FromLedger.CascadeLedger.reynolds
  norm_num

/-- **Part 2a — General reset-vs-transfer crossing (`k_d L = Re_β^(3 / (3 β - 2))`):**
for any `β > 2 / 3` and positive `U, L, ν_β, k_d`, the reset law `ν_β k_d^β` balances the H1
derived transfer rate `1 / derivedTau (U³ / L) k_d = (U³ / L)^(1/3) k_d^(2/3)` **if and only if**
`k_d L = Re_β^(3 / (3 β - 2))`. -/
theorem general_cutoff_balance_iff {U L nu_beta beta k_d : ℝ}
    (hU : 0 < U) (hL : 0 < L) (hnu : 0 < nu_beta) (hk : 0 < k_d) (hβ : (2 : ℝ) / 3 < beta) :
    generalResetRate nu_beta beta k_d = 1 / K41FromLedger.derivedTau (U ^ 3 / L) k_d ↔
      k_d * L = (generalReynolds U L nu_beta beta) ^ (cutoffExp beta) := by
  have heps : 0 < U ^ 3 / L := div_pos (pow_pos hU 3) hL
  have hkL : 0 < k_d * L := mul_pos hk hL
  have hRe : 0 < generalReynolds U L nu_beta beta := generalReynolds_pos hU hL hnu beta
  have hden : 0 < 3 * beta - 2 := by linarith
  have hdiff : 0 < beta - (2 : ℝ) / 3 := by linarith
  have hinv_prod : (beta - (2 : ℝ) / 3) * cutoffExp beta = 1 := by
    unfold cutoffExp
    have hsub : beta - (2 : ℝ) / 3 = (3 * beta - 2) / 3 := by ring
    rw [hsub]
    field_simp [hden.ne']
  have hinv_prod' : cutoffExp beta * (beta - (2 : ℝ) / 3) = 1 := by
    rw [mul_comm]; exact hinv_prod
  rw [K41FromLedger.derivedTransferRate_eq heps hk]
  unfold generalResetRate
  -- Step 1: Simplify `(U³ / L)^(1/3) = U * L^(-1/3)`.
  have heps13 : (U ^ 3 / L) ^ ((1 : ℝ) / 3) = U * L ^ (-((1 : ℝ) / 3)) := by
    rw [Real.div_rpow (pow_pos hU 3).le hL.le]
    have hU3 : (U ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = U := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hU.le]
      norm_num
    rw [hU3, div_eq_mul_inv, ← Real.rpow_neg hL.le]
  rw [heps13]
  -- Step 2: Multiply both sides by `L^β / nu_beta` to express in terms of `k_d * L` and `Re_β`.
  have hscale_pos : 0 < L ^ beta / nu_beta := div_pos (Real.rpow_pos_of_pos hL beta) hnu
  have hnorm :
      nu_beta * k_d ^ beta = U * L ^ (-((1 : ℝ) / 3)) * k_d ^ ((2 : ℝ) / 3) ↔
        (k_d * L) ^ beta = generalReynolds U L nu_beta beta * (k_d * L) ^ ((2 : ℝ) / 3) := by
    have hlhs : (nu_beta * k_d ^ beta) * (L ^ beta / nu_beta) = (k_d * L) ^ beta := by
      rw [Real.mul_rpow hk.le hL.le]
      field_simp [hnu.ne']
    have hrhs :
        (U * L ^ (-((1 : ℝ) / 3)) * k_d ^ ((2 : ℝ) / 3)) * (L ^ beta / nu_beta) =
          generalReynolds U L nu_beta beta * (k_d * L) ^ ((2 : ℝ) / 3) := by
      unfold generalReynolds
      rw [Real.mul_rpow hk.le hL.le]
      have hLcomb : L ^ (-((1 : ℝ) / 3)) * L ^ beta = L ^ (beta - 1) * L ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_add hL, ← Real.rpow_add hL]
        congr 1
        ring
      calc
        U * L ^ (-((1 : ℝ) / 3)) * k_d ^ ((2 : ℝ) / 3) * (L ^ beta / nu_beta)
            = U * (L ^ (-((1 : ℝ) / 3)) * L ^ beta) * k_d ^ ((2 : ℝ) / 3) / nu_beta := by ring
        _ = U * (L ^ (beta - 1) * L ^ ((2 : ℝ) / 3)) * k_d ^ ((2 : ℝ) / 3) / nu_beta := by
              rw [hLcomb]
        _ = U * L ^ (beta - 1) / nu_beta * (k_d ^ ((2 : ℝ) / 3) * L ^ ((2 : ℝ) / 3)) := by ring
    rw [← hlhs, ← hrhs]
    exact ⟨fun h => by rw [h], fun h => mul_right_cancel₀ hscale_pos.ne' h⟩
  rw [hnorm]
  -- Step 3: Factor `(k_d L)^β = (k_d L)^(β - 2/3) * (k_d L)^(2/3)` and cancel `(k_d L)^(2/3)`.
  have hsplit :
      (k_d * L) ^ beta = (k_d * L) ^ (beta - (2 : ℝ) / 3) * (k_d * L) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_add hkL]
    congr 1
    ring
  have hkL23_pos : 0 < (k_d * L) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hkL _
  constructor
  · intro hbal
    rw [hsplit] at hbal
    have hpow : (k_d * L) ^ (beta - (2 : ℝ) / 3) = generalReynolds U L nu_beta beta :=
      mul_right_cancel₀ hkL23_pos.ne' hbal
    calc
      k_d * L = (k_d * L) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ = (k_d * L) ^ ((beta - (2 : ℝ) / 3) * cutoffExp beta) := by rw [hinv_prod]
      _ = ((k_d * L) ^ (beta - (2 : ℝ) / 3)) ^ (cutoffExp beta) := Real.rpow_mul hkL.le _ _
      _ = (generalReynolds U L nu_beta beta) ^ (cutoffExp beta) := by rw [hpow]
  · intro hkdL
    have hpow : (k_d * L) ^ (beta - (2 : ℝ) / 3) = generalReynolds U L nu_beta beta := by
      rw [hkdL, ← Real.rpow_mul hRe.le, hinv_prod', Real.rpow_one]
    rw [hsplit, hpow]

/-- **Part 2b — General reset steepness directly on `K41FromLedger.CascadeLedger`:**
choosing `ν_β := C.nu * C.integralLength^(β - 2)` so the integral-scale reset rate matches
`C.nu * k₀²` (hence `generalReynolds = C.reynolds` identically), for every `β > 2 / 3` and `k_d > 0`:
1. `ν_β k_d^β = 1 / derivedTau C.eps k_d ↔ k_d * L = C.reynolds^(3 / (3 β - 2))`;
2. at the balanced cutoff, the `d`-dimensional registered cells per tick scale as
   `(k_d * L)^d = C.reynolds^(3 d / (3 β - 2))`, and in `d = 3` as
   `(k_d * L)^3 = C.reynolds^(9 / (3 β - 2))`. -/
theorem CascadeLedger.general_cutoff_balance_iff (C : K41FromLedger.CascadeLedger)
    {beta k_d : ℝ} (hβ : (2 : ℝ) / 3 < beta) (hk : 0 < k_d) :
    let nu_beta := C.nu * C.integralLength ^ (beta - 2)
    (generalResetRate nu_beta beta k_d = 1 / K41FromLedger.derivedTau C.eps k_d ↔
      k_d * C.integralLength = C.reynolds ^ (cutoffExp beta)) ∧
    (generalResetRate nu_beta beta k_d = 1 / K41FromLedger.derivedTau C.eps k_d →
      (∀ d : ℕ, (k_d * C.integralLength) ^ d = C.reynolds ^ (cellCountExp d beta)) ∧
      (k_d * C.integralLength) ^ (3 : ℕ) = C.reynolds ^ ((9 : ℝ) / (3 * beta - 2))) := by
  dsimp only
  set nu_beta := C.nu * C.integralLength ^ (beta - 2)
  have hnu_pos : 0 < nu_beta :=
    mul_pos C.hnu (Real.rpow_pos_of_pos C.integralLength_pos _)
  have hRe_eq :
      generalReynolds C.integralVelocity C.integralLength nu_beta beta = C.reynolds := by
    unfold generalReynolds K41FromLedger.CascadeLedger.reynolds
    dsimp only [nu_beta]
    have hLpow :
        C.integralLength ^ (beta - 1) =
          C.integralLength * C.integralLength ^ (beta - 2) := by
      conv_rhs => arg 1; rw [← Real.rpow_one C.integralLength]
      rw [← Real.rpow_add C.integralLength_pos]
      congr 1
      ring
    have hL2ne : C.integralLength ^ (beta - 2) ≠ 0 :=
      (Real.rpow_pos_of_pos C.integralLength_pos _).ne'
    rw [hLpow]
    field_simp [C.hnu.ne', hL2ne]
  have hiff :
      generalResetRate nu_beta beta k_d = 1 / K41FromLedger.derivedTau C.eps k_d ↔
        k_d * C.integralLength = C.reynolds ^ (cutoffExp beta) := by
    rw [C.eps_eq_integral_cube_div_length, ← hRe_eq]
    exact _root_.Unification.ResetFromCollisions.general_cutoff_balance_iff
      C.integralVelocity_pos C.integralLength_pos hnu_pos hk hβ
  refine ⟨hiff, fun hbal => ?_⟩
  have hkdL := hiff.mp hbal
  have hd_eq : ∀ d : ℕ, (k_d * C.integralLength) ^ d = C.reynolds ^ (cellCountExp d beta) := by
    intro d
    rw [hkdL, ← Real.rpow_natCast, ← Real.rpow_mul C.reynolds_pos.le]
    unfold cellCountExp
    congr 1
    ring
  refine ⟨hd_eq, ?_⟩
  simpa [cellCountExp_three_eq] using hd_eq 3

/-- At `β = 2`, `cutoffExp 2 = 3 / 4`. -/
theorem cutoffExp_two : cutoffExp 2 = (3 : ℝ) / 4 := by
  unfold cutoffExp
  norm_num

/-- At `β = 2`, `cellCountExp 3 2 = 9 / 4`. -/
theorem cellCountExp_three_two : cellCountExp 3 2 = (9 : ℝ) / 4 := by
  rw [cellCountExp_three_eq]
  norm_num

/-- **Exact match with `Unification.Turbulence.sideExp` (hyperviscosity `(-Δ)^α`, `β = 2 α`):**
`cutoffExp (2 * α) = Turbulence.sideExp α`. -/
theorem cutoffExp_eq_turbulence_sideExp (α : ℚ) :
    cutoffExp (2 * (α : ℝ)) = (Turbulence.sideExp α : ℝ) := by
  unfold cutoffExp Turbulence.sideExp
  push_cast
  ring

/-- **Exact match with `Unification.Turbulence.cellExp` (hyperviscosity `(-Δ)^α`, `β = 2 α`):**
`cellCountExp d (2 * α) = Turbulence.cellExp d α`. -/
theorem cellCountExp_eq_turbulence_cellExp (d : ℕ) (α : ℚ) :
    cellCountExp d (2 * (α : ℝ)) = (Turbulence.cellExp d α : ℝ) := by
  unfold cellCountExp Turbulence.cellExp
  rw [cutoffExp_eq_turbulence_sideExp]
  push_cast
  rfl

/-- **Strict monotonicity:** the cutoff depth exponent `cutoffExp β = 3 / (3 β - 2)` is strictly
decreasing on `(2 / 3, ∞)`. -/
theorem cutoffExp_strictAntiOn : StrictAntiOn cutoffExp (Set.Ioi ((2 : ℝ) / 3)) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  unfold cutoffExp
  have h1 : 0 < 3 * β₁ - 2 := by
    rw [Set.mem_Ioi] at hβ₁
    linarith
  have hden : 3 * β₁ - 2 < 3 * β₂ - 2 := by linarith
  exact div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 3) h1 hden

/-- The `d`-dimensional cell-count exponent `cellCountExp d β` is strictly decreasing on
`(2 / 3, ∞)` for every `d ≥ 1`. -/
theorem cellCountExp_strictAntiOn {d : ℕ} (hd : 0 < d) :
    StrictAntiOn (cellCountExp d) (Set.Ioi ((2 : ℝ) / 3)) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  unfold cellCountExp
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  exact mul_lt_mul_of_pos_left (cutoffExp_strictAntiOn hβ₁ hβ₂ hlt) hdR

/-- **Part 2c — Complete Trichotomy Around `β = 2`:**
for every `β > 2 / 3`:
- `β = 2` gives `cutoffExp 2 = 3 / 4` and `cellCountExp 3 2 = 9 / 4`;
- `β > 2` (hyperviscous / steeper reset) gives strictly smaller exponents (`< 3 / 4`, `< 9 / 4`);
- `β < 2` (sub-diffusive / Lévy reset) gives strictly larger exponents (`> 3 / 4`, `> 9 / 4`);
- `cutoffExp β = 3 / 4 ↔ β = 2` and `cellCountExp 3 β = 9 / 4 ↔ β = 2`. -/
theorem cutoffExp_trichotomy {beta : ℝ} (hβ : (2 : ℝ) / 3 < beta) :
    (beta = 2 → cutoffExp beta = (3 : ℝ) / 4 ∧ cellCountExp 3 beta = (9 : ℝ) / 4) ∧
    (2 < beta → cutoffExp beta < (3 : ℝ) / 4 ∧ cellCountExp 3 beta < (9 : ℝ) / 4) ∧
    (beta < 2 → (3 : ℝ) / 4 < cutoffExp beta ∧ (9 : ℝ) / 4 < cellCountExp 3 beta) ∧
    (cutoffExp beta = (3 : ℝ) / 4 ↔ beta = 2) ∧
    (cellCountExp 3 beta = (9 : ℝ) / 4 ↔ beta = 2) := by
  have h2mem : (2 : ℝ) ∈ Set.Ioi ((2 : ℝ) / 3) := by norm_num
  have hβmem : beta ∈ Set.Ioi ((2 : ℝ) / 3) := hβ
  have hgt : 2 < beta → cutoffExp beta < (3 : ℝ) / 4 ∧ cellCountExp 3 beta < (9 : ℝ) / 4 := by
    intro h
    rw [← cutoffExp_two, ← cellCountExp_three_two]
    exact ⟨cutoffExp_strictAntiOn h2mem hβmem h,
      cellCountExp_strictAntiOn (by omega) h2mem hβmem h⟩
  have hlt : beta < 2 → (3 : ℝ) / 4 < cutoffExp beta ∧ (9 : ℝ) / 4 < cellCountExp 3 beta := by
    intro h
    rw [← cutoffExp_two, ← cellCountExp_three_two]
    exact ⟨cutoffExp_strictAntiOn hβmem h2mem h,
      cellCountExp_strictAntiOn (by omega) hβmem h2mem h⟩
  refine ⟨fun h => by rw [h]; exact ⟨cutoffExp_two, cellCountExp_three_two⟩, hgt, hlt, ?_, ?_⟩
  · constructor
    · intro heq
      rcases lt_trichotomy beta 2 with h | h | h
      · linarith [(hlt h).1]
      · exact h
      · linarith [(hgt h).1]
    · rintro rfl; exact cutoffExp_two
  · constructor
    · intro heq
      rcases lt_trichotomy beta 2 with h | h | h
      · linarith [(hlt h).2]
      · exact h
      · linarith [(hgt h).2]
    · rintro rfl; exact cellCountExp_three_two

end GeneralResetSteepness

/-! ## Part 3: Lévy Reset (`α ∈ (0, 2]`) and Spitzer / Chung–Fuchs Recurrence (`d > α`) -/

section LevyReset

/-- **Symmetric Lévy / `α`-stable step law (`α ∈ (0, 2]`):**
a symmetric step distribution whose characteristic function `φ : ℝ → ℝ` satisfies
`1 - φ(k) = c |k|^α + o(|k|^α)` as `k → 0` (`c > 0`).
`α = 2` corresponds to finite-variance steps (CLT / diffusive regime); `α ∈ (0, 2)` corresponds to
heavy-tailed symmetric `α`-stable steps. -/
structure LevyStepLaw (α : ℝ) where
  hα_pos : 0 < α
  hα_le : α ≤ 2
  /-- Characteristic function `φ(k) = E[cos(k X)]`. -/
  phi : ℝ → ℝ
  phi_zero : phi 0 = 1
  phi_even : ∀ k, phi (-k) = phi k
  abs_phi_le_one : ∀ k, |phi k| ≤ 1
  /-- Positive scale constant `c > 0` in `1 - φ(k) = c |k|^α + o(|k|^α)`. -/
  scale : ℝ
  hscale : 0 < scale
  /-- Small-wavenumber expansion `1 - φ(k) - c |k|^α = o(|k|^α)` as `k → 0`. -/
  charFun_asymptotic :
    (fun k : ℝ => (1 - phi k) - scale * |k| ^ α) =o[𝓝 0] (fun k : ℝ => |k| ^ α)

/-- Per-mode discard rate `(1 - φ(k)) / dt` induced by a symmetric Lévy step law with tick `dt`. -/
def levyModeResetRate {α : ℝ} (L : LevyStepLaw α) (dt k : ℝ) : ℝ :=
  (1 - L.phi k) / dt

/-- **Part 3a — Lévy mode discard rate scales as `(c / dt) |k|^α`, fixing `β = α`:**
for any `L : LevyStepLaw α` and tick `dt > 0`, `levyModeResetRate L dt ~[𝓝[≠] 0] ((c / dt) · |k|^α)`,
and for `k > 0` the leading reset law is `generalResetRate (L.scale / dt) α k`. -/
theorem levyModeResetRate_isEquivalent {α : ℝ} (L : LevyStepLaw α) {dt : ℝ} (hdt : 0 < dt) :
    (fun k : ℝ => levyModeResetRate L dt k) ~[𝓝[≠] 0]
      (fun k : ℝ => (L.scale / dt) * |k| ^ α) := by
  have h1 : (fun k : ℝ => (1 - L.phi k) - L.scale * |k| ^ α) =o[𝓝[≠] 0]
      (fun k : ℝ => |k| ^ α) :=
    L.charFun_asymptotic.mono nhdsWithin_le_nhds
  have h2 : (fun k : ℝ => (1 - L.phi k) - L.scale * |k| ^ α) =o[𝓝[≠] 0]
      (fun k : ℝ => L.scale * |k| ^ α) :=
    h1.const_mul_right L.hscale.ne'
  have h3 : (fun k : ℝ => (1 / dt) * ((1 - L.phi k) - L.scale * |k| ^ α)) =o[𝓝[≠] 0]
      (fun k : ℝ => (1 / dt) * (L.scale * |k| ^ α)) :=
    (h2.const_mul_left (1 / dt)).const_mul_right (div_ne_zero one_ne_zero hdt.ne')
  have hl : (fun k : ℝ => levyModeResetRate L dt k) - (fun k : ℝ => (L.scale / dt) * |k| ^ α) =
      fun k : ℝ => (1 / dt) * ((1 - L.phi k) - L.scale * |k| ^ α) := by
    funext k
    simp only [Pi.sub_apply, levyModeResetRate]
    ring
  have hr : (fun k : ℝ => (L.scale / dt) * |k| ^ α) =
      fun k : ℝ => (1 / dt) * (L.scale * |k| ^ α) := by
    funext k
    ring
  change ((fun k : ℝ => levyModeResetRate L dt k) - (fun k : ℝ => (L.scale / dt) * |k| ^ α))
      =o[𝓝[≠] 0] (fun k : ℝ => (L.scale / dt) * |k| ^ α)
  rw [hl, hr]
  exact h3

/-- For positive wavenumbers `k > 0`, the leading Lévy reset law `(c / dt) |k|^α` equals
`generalResetRate (c / dt) α k` (so `β = α`). -/
theorem levyLeadingReset_eq_generalResetRate {α : ℝ} (L : LevyStepLaw α) (dt : ℝ)
    {k : ℝ} (hk : 0 < k) :
    (L.scale / dt) * |k| ^ α = generalResetRate (L.scale / dt) α k := by
  unfold generalResetRate
  rw [abs_of_pos hk]

/-- **Constructive `α = 2` witness (`latticeLevyStepLaw`):**
the nearest-neighbour lattice step (`±1` with probability `1/2`, characteristic function
`φ(k) = cos k`) inhabits `LevyStepLaw 2` with `scale = 1 / 2`. -/
def latticeLevyStepLaw : LevyStepLaw 2 where
  hα_pos := by norm_num
  hα_le := le_rfl
  phi := Real.cos
  phi_zero := Real.cos_zero
  phi_even := Real.cos_neg
  abs_phi_le_one := Real.abs_cos_le_one
  scale := 1 / 2
  hscale := by norm_num
  charFun_asymptotic := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hδ : 0 < Real.sqrt (24 * c) := Real.sqrt_pos.mpr (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with k hk
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hk
    have hsq : |k| ^ 2 = k ^ 2 := sq_abs k
    have hpow2 : |k| ^ (2 : ℝ) = k ^ 2 := by rw [Real.rpow_two, hsq]
    have hlo : k ^ 2 / 2 - k ^ 4 / 24 ≤ 1 - Real.cos k := by
      linarith [cos_le_one_sub_sq_div_two_add_pow_four k]
    have hhi : 1 - Real.cos k ≤ k ^ 2 / 2 := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := k)]
    have habs : |(1 - Real.cos k) - (1 / 2 : ℝ) * k ^ 2| ≤ k ^ 4 / 24 := by
      rw [abs_le]
      constructor <;> linarith
    have hk2_lt : k ^ 2 < 24 * c := by
      have hlt : |k| ^ 2 < (Real.sqrt (24 * c)) ^ 2 :=
        pow_lt_pow_left₀ hk (abs_nonneg k) two_ne_zero
      rw [hsq, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 24 * c)] at hlt
      exact hlt
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hpow2, abs_of_nonneg (sq_nonneg k)]
    calc
      |(1 - Real.cos k) - (1 / 2 : ℝ) * k ^ 2| ≤ k ^ 4 / 24 := habs
      _ = (k ^ 2 / 24) * k ^ 2 := by ring
      _ ≤ c * k ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg k)

/-- **Unconditional `p`-series transience threshold (`Summable p ↔ α < d`):**
generalizes `RecordStabilityD3.transience_iff` from `α = 2` (`n^(-d/2)`) to any stability index
`α > 0` (`n^(-d/α)`): if `c₁ n^(-d/α) ≤ p n ≤ c₂ n^(-d/α)` eventually (`c₁, c₂ > 0`), then
`Summable p ↔ α < d`. -/
theorem levy_summable_iff_gt_alpha {d α c₁ c₂ : ℝ} (hα : 0 < α)
    (hc₁ : 0 < c₁) (_hc₂ : 0 < c₂) {p : ℕ → ℝ}
    (hp : ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ^ (-(d / α)) ≤ p n ∧ p n ≤ c₂ * (n : ℝ) ^ (-(d / α))) :
    Summable p ↔ α < d := by
  have hpseries : Summable (fun n : ℕ => ((n : ℝ) ^ (d / α))⁻¹) ↔ α < d := by
    rw [Real.summable_nat_rpow_inv, one_lt_div hα]
  rcases eventually_atTop.mp (hp.and (eventually_ge_atTop 1)) with ⟨N, hN⟩
  have htail : ∀ k : ℕ,
      c₁ * (((k + N : ℕ) : ℝ) ^ (d / α))⁻¹ ≤ p (k + N) ∧
      p (k + N) ≤ c₂ * (((k + N : ℕ) : ℝ) ^ (d / α))⁻¹ := by
    intro k
    have hk := (hN (k + N) (Nat.le_add_left N k)).1
    rwa [Real.rpow_neg (Nat.cast_nonneg (k + N))] at hk
  rw [← hpseries, ← summable_nat_add_iff (f := p) N,
    ← summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ (d / α))⁻¹) N]
  constructor
  · intro hsum
    have hlow : Summable (fun k : ℕ => c₁ * (((k + N : ℕ) : ℝ) ^ (d / α))⁻¹) :=
      Summable.of_nonneg_of_le
        (fun k => mul_nonneg hc₁.le (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
        (fun k => (htail k).1)
        hsum
    exact (summable_mul_left_iff hc₁.ne').mp hlow
  · intro hsum
    have hup : Summable (fun k : ℕ => c₂ * (((k + N : ℕ) : ℝ) ^ (d / α))⁻¹) :=
      hsum.mul_left c₂
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => (htail k).2) hup
    exact le_trans
      (mul_nonneg hc₁.le (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
      (htail k).1

/-- **Explicit Hypothesis Structure for `d`-Dimensional `α`-Stable Recurrence (`LevyRecurrence`,
zero axioms):**
Mathlib v4.36.0 does not formalize the general `d`-dimensional `α`-stable local limit theorem and
Chung–Fuchs / Spitzer recurrence criterion. We therefore carry the return-probability asymptotic
`c₁ n^(-d/α) ≤ p_n ≤ c₂ n^(-d/α)` as an explicit hypothesis structure — never a postulate — and
derive transience (`Summable p ↔ d > α`) and bounded record overwrite cost directly from it.

- **Literature citation:** F. Spitzer (1964), *Principles of Random Walk*, Springer, Chapter II,
  §8 (characteristic-function criterion: a symmetric `α`-stable random walk on `ℤᵈ` with
  `1 - φ(k) ~ c ‖k‖^α` has return probability `p_n ~ C n^(-d/α)` and is transient iff `d > α`);
  K. L. Chung & W. H. J. Fuchs (1951), *Mem. AMS* 6.
- **Note on `α = 2`:** For the simple symmetric random walk (`α = 2`), this structure is
  discharged unconditionally in `Unification.PolyaReturns.srwEvenReturnProb_local_clt_bounds`. -/
structure LevyRecurrence (d : ℕ) (α : ℝ) where
  hα_pos : 0 < α
  hα_le : α ≤ 2
  /-- Origin return probability `p_n` after `n` steps (or `2n` steps for bipartite walks) on `ℤᵈ`. -/
  returnProb : ℕ → ℝ
  returnProb_nonneg : ∀ n, 0 ≤ returnProb n
  c₁ : ℝ
  c₂ : ℝ
  hc₁ : 0 < c₁
  hc₂ : 0 < c₂
  /-- Local-CLT / Spitzer return-probability decay `c₁ n^(-d/α) ≤ p_n ≤ c₂ n^(-d/α)` eventually. -/
  returnProb_asymptotic :
    ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ^ (-((d : ℝ) / α)) ≤ returnProb n ∧
        returnProb n ≤ c₂ * (n : ℝ) ^ (-((d : ℝ) / α))

/-- **Chung–Fuchs / Spitzer Transience Criterion on `LevyRecurrence d α`:**
expected returns `∑' n, p_n` converge (`Summable`) **if and only if** `d > α`. -/
theorem LevyRecurrence.summable_iff {d : ℕ} {α : ℝ} (lr : LevyRecurrence d α) :
    Summable lr.returnProb ↔ α < (d : ℝ) :=
  levy_summable_iff_gt_alpha lr.hα_pos lr.hc₁ lr.hc₂ lr.returnProb_asymptotic

/-- **Shifted Pólya Half of Record Maintenance Cost:**
under `LevyRecurrence d α`, cumulative overwrite erasures `RecordMaintenanceCost.overwriteBits`
stay bounded as `N → ∞` **if and only if** `d > α` (and likewise for `expectedOverwriteHeat`). -/
theorem LevyRecurrence.overwriteBits_bounded_iff {d : ℕ} {α b : ℝ}
    (lr : LevyRecurrence d α) (hb : 1 ≤ b) :
    BddAbove (Set.range (RecordMaintenanceCost.overwriteBits lr.returnProb b)) ↔ α < (d : ℝ) := by
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  unfold RecordMaintenanceCost.overwriteBits
  rw [RecordMaintenanceCost.bddAbove_range_const_mul_iff hb_pos,
    ← RecordMaintenanceCost.summable_iff_bddAbove_expectedRewrites lr.returnProb_nonneg]
  exact lr.summable_iff

/-- Bounded single maintenance heat `RecordMaintenanceCost.maintenanceHeat` under `LevyRecurrence d α`
forces `d > α`. -/
theorem LevyRecurrence.maintenanceHeat_bounded_imp_gt_alpha {d : ℕ} {α : ℝ}
    (lr : LevyRecurrence d α)
    (bath : Landauer.ThermalBath) (hOv : CleanOverwriteHypothesis bath)
    {r₀ s m δ₀ Δv ε dt : ℝ} (hm : 0 < m) (hδ₀ : 0 < δ₀) (hΔv : 0 < Δv) (hε : 0 < ε)
    (hdt : 0 < dt)
    (hBdd : BddAbove (Set.range (RecordMaintenanceCost.maintenanceHeat bath lr.returnProb
      hOv.bitsPerRewrite r₀ s m δ₀ Δv ε dt))) :
    α < (d : ℝ) := by
  have hland : 0 < bath.kT * Real.log 2 := mul_pos bath.kT_pos (Real.log_pos one_lt_two)
  have hb_nn : 0 ≤ hOv.bitsPerRewrite := le_trans zero_le_one hOv.one_le_bits
  have hBitsBdd :
      BddAbove (Set.range (RecordMaintenanceCost.maintenanceBits lr.returnProb
        hOv.bitsPerRewrite r₀ s m δ₀ Δv ε dt)) :=
    (RecordMaintenanceCost.bddAbove_range_const_mul_iff hland _).mp hBdd
  have hSplit := (RecordMaintenanceCost.bddAbove_range_add_iff_of_nonneg
    (fun N => RecordMaintenanceCost.overwriteBits_nonneg lr.returnProb_nonneg hb_nn N)
    (fun N => RecordMaintenanceCost.instabilityBits_nonneg hm hδ₀.le hΔv.le hε
      (mul_nonneg (Nat.cast_nonneg N) hdt.le))).mp hBitsBdd
  exact (lr.overwriteBits_bounded_iff hOv.one_le_bits).mp hSplit.1

/-- **Part 3b — Combined Lévy Theorem (`levy_both_factors_shift`):**
Under symmetric Lévy steps of index `α ∈ (2 / 3, 2]` (`LevyStepLaw α` + `LevyRecurrence d α`),
**both** factors of `9 / 4 = 3 × (3 / 4)` move together with `α`:
1. the mode discard rate scales as `(c / dt) |k|^α` (`β = α`);
2. record-maintenance overwrite cost is bounded iff `d > α` (and bounded total maintenance heat
   requires `d > α` — the Pólya half shifts to `α`);
3. the cascade cut depth balances at `k_d * L = Re^(3 / (3 α - 2))` (the depth exponent shifts
   from `3 / 4` to `3 / (3 α - 2)`);
4. the `d`-dimensional cell count per tick scales as `(k_d * L)^d = Re^(d * 3 / (3 α - 2))`
   (and in `d = 3` as `Re^(9 / (3 α - 2))`). -/
theorem levy_both_factors_shift {d : ℕ} {α : ℝ} (hα : (2 : ℝ) / 3 < α)
    (L : LevyStepLaw α) (lr : LevyRecurrence d α)
    (bath : Landauer.ThermalBath) (hOv : CleanOverwriteHypothesis bath)
    (C : K41FromLedger.CascadeLedger) {dt k_d : ℝ} (hdt : 0 < dt) (hk : 0 < k_d) :
    let nu_α := C.nu * C.integralLength ^ (α - 2)
    ((fun k : ℝ => levyModeResetRate L dt k) ~[𝓝[≠] 0] (fun k : ℝ => (L.scale / dt) * |k| ^ α)) ∧
    (BddAbove (Set.range (RecordMaintenanceCost.overwriteBits lr.returnProb hOv.bitsPerRewrite)) ↔
      α < (d : ℝ)) ∧
    (∀ {r₀ s m δ₀ Δv ε dt_cut : ℝ},
      0 < m → 0 < δ₀ → 0 < Δv → 0 < ε → 0 < dt_cut →
      BddAbove (Set.range (RecordMaintenanceCost.maintenanceHeat bath lr.returnProb
        hOv.bitsPerRewrite r₀ s m δ₀ Δv ε dt_cut)) → α < (d : ℝ)) ∧
    (generalResetRate nu_α α k_d = 1 / K41FromLedger.derivedTau C.eps k_d ↔
      k_d * C.integralLength = C.reynolds ^ (cutoffExp α)) ∧
    (generalResetRate nu_α α k_d = 1 / K41FromLedger.derivedTau C.eps k_d →
      (k_d * C.integralLength) ^ d = C.reynolds ^ (cellCountExp d α)) := by
  dsimp only
  have hcut := CascadeLedger.general_cutoff_balance_iff C hα hk
  refine ⟨levyModeResetRate_isEquivalent L hdt,
    lr.overwriteBits_bounded_iff hOv.one_le_bits,
    fun hm hδ₀ hΔv hε hdt_cut hBdd =>
      lr.maintenanceHeat_bounded_imp_gt_alpha bath hOv hm hδ₀ hΔv hε hdt_cut hBdd,
    hcut.1,
    fun hbal => (hcut.2 hbal).1 d⟩

end LevyReset

/-! ## Part 4: Interlock Theorem `finite_variance_pins_nine_fourths` -/

section InterlockNineFourths

/-- **Headline Interlock Theorem (`finite_variance_pins_nine_fourths`):**
One root fact — **finite-variance symmetric collision steps (`α = 2`)** — simultaneously feeds and
pins **both** factors of `9 / 4 = 3 × (3 / 4)`:

- **Factor 2 (depth exponent `3 / 4`):** finite-variance nearest-neighbour collisions (`α = 2`,
  spacing `a`, tick `dt`, `ν := collisionDiffusivity (a²) dt`) have exact lattice mode discard rate
  `2 ν (1 - cos(k a)) / a² → ν k²` (`β = 2`, `latticeLevyStepLaw`), whose balance against H1's
  ledger transfer rate `1 / derivedTau C.eps k_d` pins `cutoffExp 2 = 3 / 4` and
  `k_d * C.integralLength = C.reynolds^(3 / 4)`.
- **Factor 1 (record dimension `d = 3`):** the **same** `α = 2` gives diffusive return decay
  `n^(-d/2)` (`lr : LevyRecurrence d 2`), whose Pólya threshold `2 < d` combined with the Ehrenfest
  bound-stability half (`d < 4`, reusing `RecordMaintenanceCost.record_maintenance_bounded_iff_d3`)
  pins `d = 3` from bounded single maintenance heat.
- **Combined emergent exponent (`9 / 4 = 3 × 3 / 4`):** neither factor is fixed in advance
  (`d` is arbitrary `1 ≤ d` in the hypotheses); combining the derived `d = 3` and derived
  `k_d L = Re^(3/4)` yields `cellCountExp d 2 = 9 / 4` and `(k_d * L)^d = Re^(9 / 4)`.

**CONJECTURE (physical identification):** Reading this mathematical interlock as the physical
origin of the `9 / 4 = 3 × (3 / 4)` scaling of 3D turbulent registrations is a physical conjecture. -/
theorem finite_variance_pins_nine_fourths
    {d : ℕ} (hd : 1 ≤ d)
    -- Finite-variance lattice collision step (α = 2) with spacing `a > 0`, tick `dt > 0`
    {a dt : ℝ} (ha : 0 < a) (hdt : 0 < dt)
    -- Same α = 2 feeding the Pólya return-probability half on ℤᵈ
    (lr : LevyRecurrence d 2)
    -- Thermal bath, clean-overwrite hypothesis, and Ehrenfest cut parameters
    (bath : Landauer.ThermalBath) (hOv : CleanOverwriteHypothesis bath)
    {L_orb mass δ₀ Δv ε dt_cut : ℝ}
    (hL_orb : 0 < L_orb) (hmass : 0 < mass)
    (hδ₀ : 0 < δ₀) (hΔv : 0 < Δv) (hε : 0 < ε) (hdt_cut : 0 < dt_cut)
    -- Bounded single record-maintenance heat at a circular equilibrium of `V_eff(L_orb, d)`
    (hMaint : ∃ r₀ : ℝ, 0 < r₀ ∧ deriv (RecordStabilityD3.vEff L_orb (d : ℝ)) r₀ = 0 ∧
      BddAbove (Set.range (RecordMaintenanceCost.maintenanceHeat bath lr.returnProb
        hOv.bitsPerRewrite r₀ (deriv (deriv (RecordStabilityD3.vEff L_orb (d : ℝ))) r₀)
        mass δ₀ Δv ε dt_cut)))
    -- H1 CascadeLedger whose viscosity equals the collision diffusivity `ν = a² / (2 dt)`
    (C : K41FromLedger.CascadeLedger)
    (hnu_eq : C.nu = collisionDiffusivity (a ^ 2) dt)
    {k_d : ℝ} (hk_d : 0 < k_d)
    (hbal : generalResetRate C.nu 2 k_d = 1 / K41FromLedger.derivedTau C.eps k_d) :
    -- (1) Reset exponent β = 2 derived from finite-variance lattice collisions
    ((∀ k : ℝ, spacedLatticeResetRate a dt k ≤ generalResetRate C.nu 2 k) ∧
      (∀ k : ℝ, Tendsto (fun h : ℝ => latticeResetRate C.nu (k * h) / h ^ 2) (𝓝[≠] 0)
        (𝓝 (generalResetRate C.nu 2 k))) ∧
      ((fun k : ℝ => levyModeResetRate latticeLevyStepLaw dt k) ~[𝓝[≠] 0]
        (fun k : ℝ => (1 / (2 * dt)) * |k| ^ (2 : ℝ)))) ∧
    -- (2) Depth exponent 3 / 4 from β = 2 balancing H1 transfer
    (cutoffExp 2 = (3 : ℝ) / 4 ∧
      k_d * C.integralLength = C.reynolds ^ ((3 : ℝ) / 4)) ∧
    -- (3) Spatial dimension d = 3 from α = 2 Pólya (d > 2) + Ehrenfest (d < 4)
    (d = 3) ∧
    -- (4) Emergent cells-per-tick exponent 3 × (3 / 4) = 9 / 4
    (cellCountExp d 2 = (9 : ℝ) / 4 ∧
      (k_d * C.integralLength) ^ d = C.reynolds ^ ((9 : ℝ) / 4)) := by
  -- Step 1: Lattice reset rate converges to `generalResetRate C.nu 2 k = C.nu * k²` (β = 2).
  have hbound : ∀ k : ℝ, spacedLatticeResetRate a dt k ≤ generalResetRate C.nu 2 k := by
    intro k
    rw [generalResetRate_two, hnu_eq]
    exact (spacedLatticeResetRate_bounds ha hdt k).2
  have hlim : ∀ k : ℝ, Tendsto (fun h : ℝ => latticeResetRate C.nu (k * h) / h ^ 2) (𝓝[≠] 0)
      (𝓝 (generalResetRate C.nu 2 k)) := by
    intro k
    rw [generalResetRate_two]
    exact spacedLatticeResetRate_tendsto_resetRate C.hnu k
  have hlevy :
      (fun k : ℝ => levyModeResetRate latticeLevyStepLaw dt k) ~[𝓝[≠] 0]
        (fun k : ℝ => (1 / (2 * dt)) * |k| ^ (2 : ℝ)) := by
    have h := levyModeResetRate_isEquivalent latticeLevyStepLaw hdt
    refine h.congr_right ?_
    filter_upwards with k
    change ((1 / 2 : ℝ) / dt) * |k| ^ (2 : ℝ) = (1 / (2 * dt)) * |k| ^ (2 : ℝ)
    ring
  -- Step 2: Depth exponent 3 / 4 from β = 2 crossing H1 transfer.
  have hcut := CascadeLedger.general_cutoff_balance_iff C (beta := 2) (by norm_num) hk_d
  have hnu2 : C.nu * C.integralLength ^ ((2 : ℝ) - 2) = C.nu := by
    simp
  have hbal' : generalResetRate (C.nu * C.integralLength ^ ((2 : ℝ) - 2)) 2 k_d =
      1 / K41FromLedger.derivedTau C.eps k_d := by
    rwa [hnu2]
  have hkdL : k_d * C.integralLength = C.reynolds ^ ((3 : ℝ) / 4) := by
    have h := hcut.1.mp hbal'
    rwa [cutoffExp_two] at h
  -- Step 3: Dimension d = 3 from α = 2 (Pólya d > 2) + Ehrenfest (d < 4) via `record_maintenance_bounded_iff_d3`.
  have hd3 : d = 3 :=
    (RecordMaintenanceCost.record_maintenance_bounded_iff_d3 hd bath hOv
      hL_orb hmass lr.hc₁ lr.hc₂ hδ₀ hΔv hε hdt_cut lr.returnProb_nonneg
      lr.returnProb_asymptotic).mp hMaint
  -- Step 4: Combine derived `d = 3` and derived `k_d * L = Re^(3 / 4)` to pin `9 / 4`.
  have hcellExp : cellCountExp d 2 = (9 : ℝ) / 4 := by
    rw [hd3]
    exact cellCountExp_three_two
  have hcells : (k_d * C.integralLength) ^ d = C.reynolds ^ ((9 : ℝ) / 4) := by
    have h := (hcut.2 hbal').1 d
    rwa [hcellExp] at h
  exact ⟨⟨hbound, hlim, hlevy⟩, ⟨cutoffExp_two, hkdL⟩, hd3, ⟨hcellExp, hcells⟩⟩

end InterlockNineFourths

/-! ## Part 5: Countermodels (a), (b), (c) -/

section Countermodels

/-- **Countermodel (5a) — Non-Reversible / Storing Reset (No Discard Through the Cut) Gives No Cutoff:**
1. On `latticeCollisionEquiv N`, keeping the full joint state (no correlation discard) gives zero
   entropy production per tick and zero-heat reversible evolution (`StosszahlFromErasure`);
2. With zero reset rate (`0`, no discard through the cut), for any positive flux `eps > 0`,
   no positive cutoff wavenumber `k_d > 0` satisfies `0 = 1 / derivedTau eps k_d`;
3. More generally, any storing reset rate `r : ℝ → ℝ` strictly below transfer (`∀ k > 0, r k < 1 / derivedTau eps k`)
   gives no finite cutoff `k_d > 0`;
4. Storing net records in a finite shell register requires native blanks
   (`K41FromLedger.shell_storage_requires_native_blanks`). -/
theorem countermodel_a_no_discard_no_cutoff {N : ℕ} [NeZero N]
    {Cell : Type*} [DecidableEq Cell] [Fintype Cell]
    (bath : Landauer.ThermalBath)
    (p : Landauer.ProbDist (ZMod N × Bool))
    {eps : ℝ} (heps : 0 < eps) :
    -- (i) Full-joint cut on `latticeCollisionEquiv N`: zero entropy rise & zero heat
    ((∀ t : ℕ,
        entropyBits (p.mapEquiv ((latticeCollisionEquiv N) ^ (t + 1))) -
          entropyBits (p.mapEquiv ((latticeCollisionEquiv N) ^ t)) = 0) ∧
      (∀ t : ℕ, ∃ proc : Landauer.ThermodynamicProcess (Ω := ZMod N × Bool) bath,
        proc.initial = p.mapEquiv ((latticeCollisionEquiv N) ^ t) ∧
        proc.final = p.mapEquiv ((latticeCollisionEquiv N) ^ (t + 1)) ∧
        proc.heat = 0)) ∧
    -- (ii) Zero discard rate `λ(k) = 0`: strictly below transfer at every `k > 0`, so no cutoff
    ((∀ k : ℝ, 0 < k → (0 : ℝ) < 1 / K41FromLedger.derivedTau eps k) ∧
      ¬ ∃ k_d : ℝ, 0 < k_d ∧ (0 : ℝ) = 1 / K41FromLedger.derivedTau eps k_d) ∧
    -- (iii) Any sub-transfer storing reset `r` gives no finite cutoff
    (∀ r : ℝ → ℝ, (∀ k : ℝ, 0 < k → r k < 1 / K41FromLedger.derivedTau eps k) →
      ¬ ∃ k_d : ℝ, 0 < k_d ∧ r k_d = 1 / K41FromLedger.derivedTau eps k_d) ∧
    -- (iv) Net storage in a finite shell register contradicts no-native-blanks
    (∀ R : RecordPrice.FiniteRegistrarRun Cell bath,
      SteadyRegistrar.resets R.ops < SteadyRegistrar.writes R.ops →
      R.start ≠ Finset.univ ∧ ∃ c : Cell, c ∉ R.start) := by
  have hfull := StosszahlFromErasure.fullJointCut_zero_entropy_production
    bath (latticeCollisionEquiv N) p
  have hpos : ∀ k : ℝ, 0 < k → (0 : ℝ) < 1 / K41FromLedger.derivedTau eps k := by
    intro k hk
    rw [K41FromLedger.derivedTransferRate_eq heps hk]
    exact mul_pos (Real.rpow_pos_of_pos heps _) (Real.rpow_pos_of_pos hk _)
  refine ⟨⟨hfull.1, hfull.2.2⟩, ⟨hpos, ?_⟩, ?_, ?_⟩
  · rintro ⟨k_d, hk_d, hEq⟩
    linarith [hpos k_d hk_d]
  · intro r hr
    rintro ⟨k_d, hk_d, hEq⟩
    linarith [hr k_d hk_d]
  · intro R hStore
    have hnotFull : R.start ≠ Finset.univ := by
      intro hFull
      have hle := ((RecordRequiresErasure.no_native_blank_registrar
        (Cell := Cell) (bath := bath)).2 R hFull).1
      omega
    have hexBlank : ∃ c : Cell, c ∉ R.start := by
      by_contra hAll
      push Not at hAll
      apply hnotFull
      ext c
      simp [hAll c]
    exact ⟨hnotFull, hexBlank⟩

/-- Concrete Cauchy (`α = 1`) witness inhabiting `LevyRecurrence 2 1` (`d = 2 > 1 = α`, transient
already in `d = 2` with `p_n = (n + 1)⁻²`). -/
def cauchyDim2Recurrence : LevyRecurrence 2 1 where
  hα_pos := by norm_num
  hα_le := by norm_num
  returnProb n := ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ)
  returnProb_nonneg n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  c₁ := 1 / 4
  c₂ := 1
  hc₁ := by norm_num
  hc₂ := by norm_num
  returnProb_asymptotic := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have hn1_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
    have hexp : -(((2 : ℕ) : ℝ) / (1 : ℝ)) = (-2 : ℝ) := by norm_num
    rw [hexp, hcast]
    constructor
    · rw [Real.rpow_neg hn_pos.le, Real.rpow_neg hn1_pos.le, Real.rpow_two, Real.rpow_two]
      have hsq : ((n : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
      have h1 : (4 * (n : ℝ) ^ 2)⁻¹ ≤ (((n : ℝ) + 1) ^ 2)⁻¹ :=
        inv_anti₀ (sq_pos_of_pos hn1_pos) hsq
      have heq : (1 / 4 : ℝ) * ((n : ℝ) ^ 2)⁻¹ = (4 * (n : ℝ) ^ 2)⁻¹ := by
        field_simp [hn_pos.ne']
      linarith
    · rw [one_mul, Real.rpow_neg hn_pos.le, Real.rpow_neg hn1_pos.le, Real.rpow_two, Real.rpow_two]
      exact inv_anti₀ (sq_pos_of_pos hn_pos) (by nlinarith)

/-- **Countermodel (5b) — Heavy-Tailed Lévy Steps (`2 / 3 < α < 2`) Raise the Exponent Above `9 / 4`
and Lower the Recurrence Threshold Below `d = 2`:**
1. `3 / 4 < cutoffExp α` and `9 / 4 < 9 / (3 α - 2) = cellCountExp 3 α`;
2. for every `Re > 1`, `Re^(9 / 4) < Re^(9 / (3 α - 2))`;
3. in `d = 2` (where every finite-variance `α = 2` walk is recurrent and has unbounded overwrite cost),
   every `LevyRecurrence 2 α` walk is **transient** (`Summable` and bounded `overwriteBits`);
4. concrete Cauchy (`α = 1`) witness: `cutoffExp 1 = 3`, `cellCountExp 3 1 = 9 > 9 / 4`, and
   `cauchyDim2Recurrence` is transient in `d = 2`. -/
theorem countermodel_b_levy_heavy_tail {α : ℝ} (hα_lo : (2 : ℝ) / 3 < α) (hα_hi : α < 2) :
    ((3 : ℝ) / 4 < cutoffExp α ∧ (9 : ℝ) / 4 < cellCountExp 3 α ∧
      (9 : ℝ) / 4 < (9 : ℝ) / (3 * α - 2)) ∧
    (∀ Re : ℝ, 1 < Re → Re ^ ((9 : ℝ) / 4) < Re ^ ((9 : ℝ) / (3 * α - 2))) ∧
    (∀ (lr2 : LevyRecurrence 2 α) (b : ℝ), 1 ≤ b →
      Summable lr2.returnProb ∧
      BddAbove (Set.range (RecordMaintenanceCost.overwriteBits lr2.returnProb b))) ∧
    (∀ (lr2_gauss : LevyRecurrence 2 2) (b : ℝ), 1 ≤ b →
      ¬ Summable lr2_gauss.returnProb ∧
      ¬ BddAbove (Set.range (RecordMaintenanceCost.overwriteBits lr2_gauss.returnProb b))) ∧
    (cutoffExp 1 = 3 ∧ cellCountExp 3 1 = 9 ∧ Summable cauchyDim2Recurrence.returnProb) := by
  have htri := (cutoffExp_trichotomy hα_lo).2.2.1 hα_hi
  have h9 : (9 : ℝ) / 4 < (9 : ℝ) / (3 * α - 2) := by
    simpa [cellCountExp_three_eq] using htri.2
  refine ⟨⟨htri.1, htri.2, h9⟩, ?_, ?_, ?_, ?_⟩
  · intro Re hRe
    exact Real.rpow_lt_rpow_of_exponent_lt hRe h9
  · intro lr2 b hb
    have hα2 : α < ((2 : ℕ) : ℝ) := by exact_mod_cast hα_hi
    exact ⟨lr2.summable_iff.mpr hα2, (lr2.overwriteBits_bounded_iff hb).mpr hα2⟩
  · intro lr2g b hb
    have hnot : ¬ ((2 : ℝ) < ((2 : ℕ) : ℝ)) := by norm_num
    exact ⟨mt lr2g.summable_iff.mp hnot, mt (lr2g.overwriteBits_bounded_iff hb).mp hnot⟩
  · refine ⟨by unfold cutoffExp; norm_num, by rw [cellCountExp_three_eq]; norm_num, ?_⟩
    exact cauchyDim2Recurrence.summable_iff.mpr (by norm_num)

/-- **Countermodel (5c) — Critical Steepness `β = 2 / 3` (Reset as Steep as Transfer) Gives No Finite Cutoff:**
when the reset rate scales as `ν_{2/3} k^(2/3)` (matching H1's `ε^(1/3) k^(2/3)` transfer slope),
the `k^(2/3)` factor cancels completely:
1. for every `k_d > 0`, `generalResetRate ν_{2/3} (2 / 3) k_d = 1 / derivedTau eps k_d ↔ ν_{2/3} = eps^(1/3)`
   (independent of `k_d`!);
2. whenever `ν_{2/3} ≠ eps^(1/3)` (equivalently `generalReynolds U L ν_{2/3} (2 / 3) ≠ 1` when
   `eps = U³ / L`), **no** finite positive cutoff wavenumber `k_d > 0` exists;
3. whenever `ν_{2/3} < eps^(1/3)` (`1 < generalReynolds U L ν_{2/3} (2 / 3)`), transfer strictly
   exceeds reset at **every** wavenumber `k > 0` (the cascade never cuts off). -/
theorem countermodel_c_critical_steepness_no_cutoff {U L nu_crit : ℝ}
    (hU : 0 < U) (hL : 0 < L) (hnu : 0 < nu_crit) :
    let eps := U ^ 3 / L
    let Re_crit := generalReynolds U L nu_crit ((2 : ℝ) / 3)
    (∀ k_d : ℝ, 0 < k_d →
      (generalResetRate nu_crit ((2 : ℝ) / 3) k_d = 1 / K41FromLedger.derivedTau eps k_d ↔
        nu_crit = eps ^ ((1 : ℝ) / 3))) ∧
    (nu_crit = eps ^ ((1 : ℝ) / 3) ↔ Re_crit = 1) ∧
    (Re_crit ≠ 1 →
      ¬ ∃ k_d : ℝ, 0 < k_d ∧
        generalResetRate nu_crit ((2 : ℝ) / 3) k_d = 1 / K41FromLedger.derivedTau eps k_d) ∧
    (1 < Re_crit →
      ∀ k : ℝ, 0 < k →
        generalResetRate nu_crit ((2 : ℝ) / 3) k < 1 / K41FromLedger.derivedTau eps k) := by
  dsimp only
  set eps := U ^ 3 / L
  set Re_crit := generalReynolds U L nu_crit ((2 : ℝ) / 3)
  have heps : 0 < eps := div_pos (pow_pos hU 3) hL
  have heps13 : eps ^ ((1 : ℝ) / 3) = U * L ^ ((2 : ℝ) / 3 - 1) := by
    dsimp only [eps]
    rw [Real.div_rpow (pow_pos hU 3).le hL.le]
    have hU3 : (U ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = U := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hU.le]
      norm_num
    rw [hU3, div_eq_mul_inv, ← Real.rpow_neg hL.le]
    congr 2
    norm_num
  have hRe_eq : Re_crit = eps ^ ((1 : ℝ) / 3) / nu_crit := by
    dsimp only [Re_crit]
    unfold generalReynolds
    rw [heps13]
  have hcancel : ∀ k_d : ℝ, 0 < k_d →
      (generalResetRate nu_crit ((2 : ℝ) / 3) k_d = 1 / K41FromLedger.derivedTau eps k_d ↔
        nu_crit = eps ^ ((1 : ℝ) / 3)) := by
    intro k_d hk_d
    rw [K41FromLedger.derivedTransferRate_eq heps hk_d]
    unfold generalResetRate
    have hkp : 0 < k_d ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hk_d _
    exact ⟨fun h => mul_right_cancel₀ hkp.ne' h, fun h => by rw [h]⟩
  have hRe1 : nu_crit = eps ^ ((1 : ℝ) / 3) ↔ Re_crit = 1 := by
    rw [hRe_eq, div_eq_one_iff_eq hnu.ne', eq_comm]
  refine ⟨hcancel, hRe1, ?_, ?_⟩
  · intro hne
    rintro ⟨k_d, hk_d, hbal⟩
    exact hne (hRe1.mp ((hcancel k_d hk_d).mp hbal))
  · intro hgt k hk
    rw [hRe_eq, one_lt_div hnu] at hgt
    rw [K41FromLedger.derivedTransferRate_eq heps hk]
    unfold generalResetRate
    exact mul_lt_mul_of_pos_right hgt (Real.rpow_pos_of_pos hk _)

end Countermodels

end

end Unification.ResetFromCollisions

-- Axiom audit for every theorem in Unification.ResetFromCollisions
#print axioms Unification.ResetFromCollisions.latticeCollision_marginal_eq_rwStep
#print axioms Unification.ResetFromCollisions.latticeCollision_bathMarginal_uniform
#print axioms Unification.ResetFromCollisions.latticeCollision_creates_correlation_iff
#print axioms Unification.ResetFromCollisions.latticeCollision_marginal_entropy_pos_iff
#print axioms Unification.ResetFromCollisions.discreteLaplacian_eq_two_mul_sub_rwMarkovOp
#print axioms Unification.ResetFromCollisions.stdAddChar_add_neg_eq_two_cos
#print axioms Unification.ResetFromCollisions.discreteLaplacian_fourierMode_eigenvalue
#print axioms Unification.ResetFromCollisions.dft_rwMarkovOp
#print axioms Unification.ResetFromCollisions.dft_discreteLaplacian
#print axioms Unification.ResetFromCollisions.torusLaplacian_fourierMode_eigenvalue
#print axioms Unification.ResetFromCollisions.dft_symmetricWalkGenerator
#print axioms Unification.ResetFromCollisions.cos_le_one_sub_sq_div_two_add_pow_four
#print axioms Unification.ResetFromCollisions.latticeResetRate_le
#print axioms Unification.ResetFromCollisions.latticeResetRate_ge
#print axioms Unification.ResetFromCollisions.latticeResetRate_bounds
#print axioms Unification.ResetFromCollisions.latticeResetRate_tendsto_ratio_one
#print axioms Unification.ResetFromCollisions.latticeResetRate_isEquivalent
#print axioms Unification.ResetFromCollisions.latticeResetRate_strictMonoOn
#print axioms Unification.ResetFromCollisions.latticeResetRate_strictMonoOn_Ioc
#print axioms Unification.ResetFromCollisions.collisionDiffusivity_pos
#print axioms Unification.ResetFromCollisions.spacedLatticeResetRate_eq
#print axioms Unification.ResetFromCollisions.spacedLatticeResetRate_bounds
#print axioms Unification.ResetFromCollisions.spacedLatticeResetRate_tendsto_resetRate
#print axioms Unification.ResetFromCollisions.stosszahlansatz_k41_viscous_floor_from_collisions
#print axioms Unification.ResetFromCollisions.hK41_visc_from_collisions
#print axioms Unification.ResetFromCollisions.generalResetRate_two
#print axioms Unification.ResetFromCollisions.cellCountExp_three_eq
#print axioms Unification.ResetFromCollisions.generalReynolds_pos
#print axioms Unification.ResetFromCollisions.generalReynolds_two_eq_cascadeLedger
#print axioms Unification.ResetFromCollisions.general_cutoff_balance_iff
#print axioms Unification.ResetFromCollisions.CascadeLedger.general_cutoff_balance_iff
#print axioms Unification.ResetFromCollisions.cutoffExp_two
#print axioms Unification.ResetFromCollisions.cellCountExp_three_two
#print axioms Unification.ResetFromCollisions.cutoffExp_eq_turbulence_sideExp
#print axioms Unification.ResetFromCollisions.cellCountExp_eq_turbulence_cellExp
#print axioms Unification.ResetFromCollisions.cutoffExp_strictAntiOn
#print axioms Unification.ResetFromCollisions.cellCountExp_strictAntiOn
#print axioms Unification.ResetFromCollisions.cutoffExp_trichotomy
#print axioms Unification.ResetFromCollisions.levyModeResetRate_isEquivalent
#print axioms Unification.ResetFromCollisions.levyLeadingReset_eq_generalResetRate
#print axioms Unification.ResetFromCollisions.levy_summable_iff_gt_alpha
#print axioms Unification.ResetFromCollisions.LevyRecurrence.summable_iff
#print axioms Unification.ResetFromCollisions.LevyRecurrence.overwriteBits_bounded_iff
#print axioms Unification.ResetFromCollisions.LevyRecurrence.maintenanceHeat_bounded_imp_gt_alpha
#print axioms Unification.ResetFromCollisions.levy_both_factors_shift
#print axioms Unification.ResetFromCollisions.finite_variance_pins_nine_fourths
#print axioms Unification.ResetFromCollisions.countermodel_a_no_discard_no_cutoff
#print axioms Unification.ResetFromCollisions.countermodel_b_levy_heavy_tail
#print axioms Unification.ResetFromCollisions.countermodel_c_critical_steepness_no_cutoff
