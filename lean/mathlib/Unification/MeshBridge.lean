/-
Copyright (c) 2026 Google DeepMind / Formal Papers 2024 contributors (ported sections).
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE
(https://www.apache.org/licenses/LICENSE-2.0).

Source paper attribution (adapted work):
  Adapted from: Quentin F. Stout, "Fine-Grained Computation in 3-Space: Matrix Multiplication
  and Graph Problems", arXiv:2412.14441, https://arxiv.org/abs/2412.14441.
  Original paper copyright (c) 2024 Quentin F. Stout, licensed under CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/), provided without warranties
  (see https://creativecommons.org/licenses/by/4.0/legalcode).

Modifications / Adaptation Notice:
  Section 1 ports and adapts the 3-D mesh model, Manhattan ball bound, causal light cone,
  free trace algebra, and classical (no-cancellation, single-copy-input) matrix multiplication
  lower bounds from `google-deepmind/formal-papers-2024`
  (`arxiv/2412.14441/Papers/arxiv_2412_14441/MeshModel.lean` and `LowerBounds.lean`,
  Apache-2.0, standard axioms only): `module`/`public`/`@[expose]` syntax has been stripped
  and the definitions have been consolidated into a self-contained section.
  Sections 2–5 are new additions (abstract `d`-dimensional packing law, turbulence and
  intermittent cascade instances, and countermodels). No endorsement by or affiliation with
  the original authors or copyright holders is implied.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Unification.K41FromLedger
import Unification.BitPriceUniform
import Unification.RegistrationCount
import Unification.Turbulence

/-!
# 3-Space Mesh Packing Law and the Kolmogorov Turbulence Bridge

This module connects Quentin F. Stout's 3-space matrix-multiplication lower bounds
(`arXiv:2412.14441`) to the Kolmogorov cascade ledger (`Unification.K41FromLedger`,
`Unification.BitPriceUniform`), active-set intermittency (`Unification.RegistrationCount`),
and hyperviscous scaling (`Unification.Turbulence`).

## Epistemic Status (Theorems vs. Physics Conjecture)

- **PROVED THEOREMS (standard Lean axioms `propext`, `Classical.choice`, `Quot.sound` only):**
  1. **Section 1 (Stout 3-space classical matmul lower bounds):** For any polymorphic
     black-box `(⊕, ⊗)` 3-D nearest-neighbour mesh program (`AlgebraicMesh3D`) with single-copy
     inputs (`IsSingleCopyInit`) and per-processor multiplication budget `b`:
     - Work bound: `n^3 ≤ T * V * b` (where `V = L^3`),
     - Light-cone bound: `n^3 ≤ T * (8 * T + 1)^3 * b`,
     - Explicit time floor: `(729 * b)^(-1/4) * n^(3/4) ≤ T`.
  2. **Section 2 (Abstract `d`-dimensional packing law):** Pure real analysis (no mesh needed):
     - If `V * T ≥ W` and `T ≥ V^(1/d)` (light-cone crossing), then `T ≥ W^(1/(d+1))`.
     - If `V * T ≥ W` and `T ≤ V^(1/d)` (single light-cone crossing) or `T ≤ W^(1/(d+1))`
       (time-optimal layout), then `V ≥ W^(d/(d+1))`.
     - Exact saturation `V * T = W ∧ T = V^(1/d)` holds iff `V = W^(d/(d+1)) ∧ T = W^(1/(d+1))`,
       and is unconditionally attained.
     - With `W = n^3`: `d = 3` gives `V = n^(9/4)` and `T = n^(3/4)`.
     - With `W = n^ω`: `V = n^(ω d / (d + 1))`; at `d = 3`, `3 ω / 4 = 9 / 4 ↔ ω = 3`.
     - Comparison with `Turbulence.cellExp d 1 = 3 d / 4`: coincides with the cubic packing
       exponent `3 d / (d + 1)` (for `d > 0`) iff `d = 3` (both equal `9/4`).
  3. **Section 3 (Turbulence instance — `turbulence_is_optimal_3space_cubic_layout`):**
     From `K41FromLedger.CascadeCutoffLedger` (and from `BitPriceUniform.SingleBathCutoffCascade`
     under `IsUniformExcessCutoff` or `IsEfficientCutoffCascade`), defining `η := 1 / k_d`,
     cells `N := (L / η)^3`, and crossing ticks `T := (L / u_d) / τ_d`:
     - Mesh speed `u_d * τ_d = η` (exactly one cell per tick, proved from `cutoff_quadratic_tau`),
     - `N = Re^(9/4)`, `T = L / η = Re^(3/4) = N^(1/3)`, `N * T = Re^3`,
     - The turbulent ledger **saturates** the `d = 3` packing law with `W = Re^3`.
  4. **Section 4 (Intermittent instance — `D ∈ (0, 3]`):**
     From `RegistrationCount.ActiveCascadeCutoff`, an active set of dimension `D ∈ (0, 3]` with
     `Re^(3D/(1+D))` active cells and crossing ticks `Re^(3/(1+D))` saturates the `D`-dimensional
     packing law with `W = Re^3`, giving strictly longer crossing time (`Re^(3/(1+D)) > Re^(3/4)`)
     and strictly fewer active cells (`Re^(3D/(1+D)) < Re^(9/4)`) whenever `D < 3` and `Re > 1`.
  5. **Section 5 (Countermodels):**
     - `(a)` Nonlocal communication (complete graph, `T ≥ 1` only): no time floor above `1`, no
       volume floor beyond `V ≥ W / T`, and an explicit 1-step complete-graph witness beating
       Stout's `Ω(n^(3/4))` bound for all `n ≥ 10`.
     - `(b)` Non-unit mesh speed `u_η τ_η = s η`: rescales crossing ticks to `Re^(3/4) / s` and
       breaks unit-speed packing saturation iff `s ≠ 1`.
     - `(c)` Fast ring schemes (cancellation allowed): explicit 7-multiplication `2 × 2` Strassen
       witness over any `[Ring α]` beating `2^3 = 8`, plus `W = n^ω` packing analysis showing
       that `ω < 3` yields `V = n^(3ω/4) < n^(9/4)` and `T = n^(ω/4) < n^(3/4)` (at `ω = 9/4`,
       `V = n^(27/16)` and `T = n^(9/16)`).

- **CONJECTURE (Physics identification — NOT proved in Lean):**
  *One large-eddy crossing of 3-D turbulence (at local Kolmogorov mesh speed `u_η`, equivalently
  one large-eddy turnover `T_L = L / U` at CFL step `η / U`, giving `L / η = Re^(3/4)` ticks)
  has the optimal 3-space layout of a classical `Re × Re` matrix multiply; analogously,
  beta-model intermittency of active dimension `D` corresponds to computing the same cubic work
  `Re^3` on a `D`-dimensional mesh.*

- **Scope Warning:**
  The `9/4` exponent here arises from **classical cubic work (`ω = 3`)** packed into `3 + 1`
  light-cone-limited spacetime: `9/4 = 3 * (3 / (3 + 1))`. It is **not** evidence for the ring
  matrix-multiplication exponent `ω = 9/4` (`ExternalOmegaNineFourths`), which under 3-D packing
  gives volume exponent `27/16 ≠ 9/4`.
-/

namespace Unification.MeshBridge

open scoped BigOperators
open Unification.K41FromLedger
open Unification.BitPriceUniform
open Unification.RegistrationCount
open Unification.Turbulence

/-! ## Section 1: Classical 3-D Nearest-Neighbour Mesh Lower Bounds (Stout, `arXiv:2412.14441`) -/

section StoutMesh3D

/-- Coordinates of a processor in a cubical `L × L × L` 3-dimensional mesh. -/
abbrev Coord3D (L : ℕ) : Type := Fin L × Fin L × Fin L

/-- The 6 orthogonal neighbor directions in a 3-dimensional mesh. -/
inductive Dir3D : Type
  | xp | xm | yp | ym | zp | zm
  deriving DecidableEq

/-- Equivalence between `Dir3D` and `Fin 6`. -/
def Dir3D.equivFin : Dir3D ≃ Fin 6 where
  toFun
    | .xp => 0
    | .xm => 1
    | .yp => 2
    | .ym => 3
    | .zp => 4
    | .zm => 5
  invFun
    | ⟨0, _⟩ => .xp
    | ⟨1, _⟩ => .xm
    | ⟨2, _⟩ => .yp
    | ⟨3, _⟩ => .ym
    | ⟨4, _⟩ => .zp
    | ⟨5, _⟩ => .zm
  left_inv d := by cases d <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeDir3D : Fintype Dir3D := Fintype.ofEquiv (Fin 6) Dir3D.equivFin.symm

/-- The number of processors (spatial volume `V`) in a cubical `L × L × L` 3-D mesh is `L ^ 3`. -/
theorem card_coord3D (L : ℕ) : Fintype.card (Coord3D L) = L ^ 3 := by
  simp only [Coord3D, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Immediate neighbor of a 3-D mesh processor in direction `d`, or `none` off the boundary. -/
def neighbor3D {L : ℕ} (p : Coord3D L) (d : Dir3D) : Option (Coord3D L) :=
  match d with
  | .xp => if h : p.1.val + 1 < L then some (⟨p.1.val + 1, h⟩, p.2.1, p.2.2) else none
  | .xm => if h : 0 < p.1.val then some (⟨p.1.val - 1, by omega⟩, p.2.1, p.2.2) else none
  | .yp => if h : p.2.1.val + 1 < L then some (p.1, ⟨p.2.1.val + 1, h⟩, p.2.2) else none
  | .ym => if h : 0 < p.2.1.val then some (p.1, ⟨p.2.1.val - 1, by omega⟩, p.2.2) else none
  | .zp => if h : p.2.2.val + 1 < L then some (p.1, p.2.1, ⟨p.2.2.val + 1, h⟩) else none
  | .zm => if h : 0 < p.2.2.val then some (p.1, p.2.1, ⟨p.2.2.val - 1, by omega⟩) else none

/-- Manhattan (`L₁`) distance between two 3-D mesh processors. -/
def dist3D {L : ℕ} (p q : Coord3D L) : ℕ :=
  Nat.dist p.1.val q.1.val + Nat.dist p.2.1.val q.2.1.val + Nat.dist p.2.2.val q.2.2.val

@[simp] theorem dist3D_self {L : ℕ} (p : Coord3D L) : dist3D p p = 0 := by
  simp [dist3D]

theorem dist3D_comm {L : ℕ} (p q : Coord3D L) : dist3D p q = dist3D q p := by
  simp only [dist3D, Nat.dist_comm]

private theorem nat_dist_triangle (a b c : ℕ) : Nat.dist a c ≤ Nat.dist a b + Nat.dist b c := by
  dsimp only [Nat.dist]
  omega

theorem dist3D_triangle {L : ℕ} (p q r : Coord3D L) :
    dist3D p r ≤ dist3D p q + dist3D q r := by
  have h1 := nat_dist_triangle p.1.val q.1.val r.1.val
  have h2 := nat_dist_triangle p.2.1.val q.2.1.val r.2.1.val
  have h3 := nat_dist_triangle p.2.2.val q.2.2.val r.2.2.val
  dsimp only [dist3D]
  omega

/-- Every immediate 3-D neighbor lies at Manhattan distance exactly 1 (unit light speed). -/
theorem dist3D_of_neighbor3D {L : ℕ} {p q : Coord3D L} {d : Dir3D}
    (h : neighbor3D p d = some q) : dist3D p q = 1 := by
  cases d <;> simp only [neighbor3D] at h <;> split at h <;> simp_all only [Option.some.injEq,
    reduceCtorEq] <;> subst h <;> simp only [dist3D, Nat.dist] <;> omega

private theorem card_nat_dist_le (L c r : ℕ) :
    (Finset.univ.filter fun x : Fin L => Nat.dist x.val c ≤ r).card ≤ 2 * r + 1 := by
  let f : Fin L → Fin (2 * r + 1) := fun x =>
    if h : x.val + r - c < 2 * r + 1 then ⟨x.val + r - c, h⟩ else ⟨0, by omega⟩
  have hinj : Set.InjOn f {x : Fin L | Nat.dist x.val c ≤ r} := by
    intro x hx y hy hxy
    simp only [Set.mem_ofPred_eq, Nat.dist] at hx hy
    have hfx : x.val + r - c < 2 * r + 1 := by omega
    have hfy : y.val + r - c < 2 * r + 1 := by omega
    simp only [f, hfx, hfy, dite_true, Fin.mk.injEq] at hxy
    exact Fin.ext (by omega)
  calc
    (Finset.univ.filter fun x : Fin L => Nat.dist x.val c ≤ r).card
        = ((Finset.univ.filter fun x : Fin L => Nat.dist x.val c ≤ r).image f).card := by
          symm
          exact Finset.card_image_of_injOn (fun x hx y hy hxy =>
            hinj (by simpa using hx) (by simpa using hy) hxy)
    _ ≤ (Finset.univ : Finset (Fin (2 * r + 1))).card := Finset.card_le_univ _
    _ = 2 * r + 1 := Fintype.card_fin _

/-- The Manhattan ball of radius `r` in a 3-D mesh has at most `(2 * r + 1) ^ 3` processors. -/
theorem card_ball3D_le {L : ℕ} (p : Coord3D L) (r : ℕ) :
    (Finset.univ.filter fun q : Coord3D L => dist3D p q ≤ r).card ≤ (2 * r + 1) ^ 3 := by
  let S1 := Finset.univ.filter fun x : Fin L => Nat.dist x.val p.1.val ≤ r
  let S2 := Finset.univ.filter fun y : Fin L => Nat.dist y.val p.2.1.val ≤ r
  let S3 := Finset.univ.filter fun z : Fin L => Nat.dist z.val p.2.2.val ≤ r
  have hsub : (Finset.univ.filter fun q : Coord3D L => dist3D p q ≤ r) ⊆ S1 ×ˢ (S2 ×ˢ S3) := by
    intro q hq
    have hq' : Nat.dist p.1.val q.1.val + Nat.dist p.2.1.val q.2.1.val +
        Nat.dist p.2.2.val q.2.2.val ≤ r := (Finset.mem_filter.mp hq).2
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩⟩
    · rw [Nat.dist_comm]; omega
    · rw [Nat.dist_comm]; omega
    · rw [Nat.dist_comm]; omega
  calc
    (Finset.univ.filter fun q : Coord3D L => dist3D p q ≤ r).card
        ≤ (S1 ×ˢ (S2 ×ˢ S3)).card := Finset.card_le_card hsub
    _ = S1.card * (S2.card * S3.card) := by rw [Finset.card_product, Finset.card_product]
    _ ≤ (2 * r + 1) * ((2 * r + 1) * (2 * r + 1)) :=
        Nat.mul_le_mul (card_nat_dist_le _ _ _)
          (Nat.mul_le_mul (card_nat_dist_le _ _ _) (card_nat_dist_le _ _ _))
    _ = (2 * r + 1) ^ 3 := by ring

/-- A synchronous program on an `L × L × L` 3-D mesh with local processor state type `State`.
At step `t`, each processor `p` updates its state using only `t`, `p`, its own state, and the
states of its at most 6 immediate orthogonal neighbors. -/
structure Mesh3D (L : ℕ) (State : Type*) where
  /-- Number of synchronous time steps executed by the program. -/
  steps : ℕ
  /-- Synchronous local transition function at step `t` and processor `p`. -/
  trans : ℕ → Coord3D L → State → (Dir3D → Option State) → State

/-- Execute one synchronous step `t` of a 3-D mesh transition function. -/
def Mesh3D.step {L : ℕ} {State : Type*}
    (trans : ℕ → Coord3D L → State → (Dir3D → Option State) → State) (t : ℕ)
    (cfg : Coord3D L → State) : Coord3D L → State :=
  fun p => trans t p (cfg p) (fun d => (neighbor3D p d).map cfg)

/-- Execute `k` synchronous steps of a 3-D mesh transition function starting at time `0`. -/
def Mesh3D.runSteps {L : ℕ} {State : Type*}
    (trans : ℕ → Coord3D L → State → (Dir3D → Option State) → State) :
    ℕ → (Coord3D L → State) → (Coord3D L → State)
  | 0, cfg => cfg
  | t + 1, cfg => Mesh3D.step trans t (Mesh3D.runSteps trans t cfg)

/-- Execute a 3-D mesh program for all `P.steps` steps. -/
def Mesh3D.run {L : ℕ} {State : Type*} (P : Mesh3D L State)
    (cfg : Coord3D L → State) : Coord3D L → State :=
  Mesh3D.runSteps P.trans P.steps cfg

theorem Mesh3D.step_apply {L : ℕ} {State : Type*}
    (trans : ℕ → Coord3D L → State → (Dir3D → Option State) → State) (t : ℕ)
    (cfg : Coord3D L → State) (p : Coord3D L) :
    Mesh3D.step trans t cfg p = trans t p (cfg p) (fun d => (neighbor3D p d).map cfg) := rfl

theorem Mesh3D.run_eq_runSteps {L : ℕ} {State : Type*} (P : Mesh3D L State)
    (cfg : Coord3D L → State) : P.run cfg = Mesh3D.runSteps P.trans P.steps cfg := rfl

@[simp] theorem Mesh3D.runSteps_zero {L : ℕ} {State : Type*}
    (trans : ℕ → Coord3D L → State → (Dir3D → Option State) → State) (cfg : Coord3D L → State) :
    Mesh3D.runSteps trans 0 cfg = cfg := rfl

@[simp] theorem Mesh3D.runSteps_succ {L : ℕ} {State : Type*}
    (trans : ℕ → Coord3D L → State → (Dir3D → Option State) → State) (t : ℕ)
    (cfg : Coord3D L → State) :
    Mesh3D.runSteps trans (t + 1) cfg = Mesh3D.step trans t (Mesh3D.runSteps trans t cfg) := rfl

/-- Causal light-cone bound for 3-D meshes: the state at processor `p` after `t` steps depends
only on initial states at processors within Manhattan distance `t` of `p` (speed = 1 cell/step). -/
theorem mesh3D_lightCone {L : ℕ} {State : Type*}
    (trans : ℕ → Coord3D L → State → (Dir3D → Option State) → State)
    (t : ℕ) {cfg₁ cfg₂ : Coord3D L → State} (p : Coord3D L)
    (h : ∀ q, dist3D p q ≤ t → cfg₁ q = cfg₂ q) :
    Mesh3D.runSteps trans t cfg₁ p = Mesh3D.runSteps trans t cfg₂ p := by
  induction t generalizing p with
  | zero => exact h p (by simp)
  | succ t ih =>
    simp only [Mesh3D.runSteps_succ, Mesh3D.step]
    have hself : Mesh3D.runSteps trans t cfg₁ p = Mesh3D.runSteps trans t cfg₂ p :=
      ih p fun q hq => h q (Nat.le_succ_of_le hq)
    have hnbr : (fun d => (neighbor3D p d).map (Mesh3D.runSteps trans t cfg₁)) =
        (fun d => (neighbor3D p d).map (Mesh3D.runSteps trans t cfg₂)) := by
      funext d
      cases hd : neighbor3D p d with
      | none => rfl
      | some q =>
        simp only [Option.map_some]
        congr 1
        refine ih q fun r hr => h r ?_
        have h1 : dist3D p q = 1 := dist3D_of_neighbor3D hd
        have htri := dist3D_triangle p q r
        omega
    rw [hself, hnbr]

/-- A single source for reading a register from a processor or one of its immediate neighbors. -/
inductive SrcLoc (Dir : Type) (R : ℕ) : Type
  | none
  | self (r : Fin R)
  | nbr (d : Dir) (r : Fin R)
  deriving DecidableEq

/-- A local algebraic operation producing one output register value: copy/empty, `⊕`, or `⊗`. -/
inductive AlgOp (Dir : Type) (R : ℕ) : Type
  | load (src : SrcLoc Dir R)
  | add (src₁ src₂ : SrcLoc Dir R)
  | mul (src₁ src₂ : SrcLoc Dir R)
  deriving DecidableEq

/-- Evaluate a register read source against local state `s` and neighbor states `nbr`. -/
def evalSrc {Dir : Type} {R : ℕ} {α : Type*} (s : Fin R → Option α)
    (nbr : Dir → Option (Fin R → Option α)) : SrcLoc Dir R → Option α
  | .none => Option.none
  | .self r => s r
  | .nbr d r => (nbr d).bind (fun ns => ns r)

@[simp] theorem evalSrc_none {Dir : Type} {R : ℕ} {α : Type*} (s : Fin R → Option α)
    (nbr : Dir → Option (Fin R → Option α)) : evalSrc s nbr .none = none := rfl

@[simp] theorem evalSrc_self {Dir : Type} {R : ℕ} {α : Type*} (s : Fin R → Option α)
    (nbr : Dir → Option (Fin R → Option α)) (r : Fin R) : evalSrc s nbr (.self r) = s r := rfl

@[simp] theorem evalSrc_nbr {Dir : Type} {R : ℕ} {α : Type*} (s : Fin R → Option α)
    (nbr : Dir → Option (Fin R → Option α)) (d : Dir) (r : Fin R) :
    evalSrc s nbr (.nbr d r) = (nbr d).bind (fun ns => ns r) := rfl

/-- Evaluate an `AlgOp` using black-box operations `opAdd` and `opMul`. -/
def evalAlgOp {Dir : Type} {R : ℕ} {α : Type*} (opAdd opMul : α → α → α)
    (s : Fin R → Option α) (nbr : Dir → Option (Fin R → Option α)) : AlgOp Dir R → Option α
  | .load src => evalSrc s nbr src
  | .add s₁ s₂ =>
    match evalSrc s nbr s₁, evalSrc s nbr s₂ with
    | Option.none, y => y
    | x, Option.none => x
    | some x, some y => some (opAdd x y)
  | .mul s₁ s₂ =>
    match evalSrc s nbr s₁, evalSrc s nbr s₂ with
    | some x, some y => some (opMul x y)
    | _, _ => Option.none

@[simp] theorem evalAlgOp_load {Dir : Type} {R : ℕ} {α : Type*} (opAdd opMul : α → α → α)
    (s : Fin R → Option α) (nbr : Dir → Option (Fin R → Option α)) (src : SrcLoc Dir R) :
    evalAlgOp opAdd opMul s nbr (.load src) = evalSrc s nbr src := rfl

@[simp] theorem evalAlgOp_add {Dir : Type} {R : ℕ} {α : Type*} (opAdd opMul : α → α → α)
    (s : Fin R → Option α) (nbr : Dir → Option (Fin R → Option α)) (s₁ s₂ : SrcLoc Dir R) :
    evalAlgOp opAdd opMul s nbr (.add s₁ s₂) =
      match evalSrc s nbr s₁, evalSrc s nbr s₂ with
      | Option.none, y => y
      | x, Option.none => x
      | some x, some y => some (opAdd x y) := rfl

@[simp] theorem evalAlgOp_mul {Dir : Type} {R : ℕ} {α : Type*} (opAdd opMul : α → α → α)
    (s : Fin R → Option α) (nbr : Dir → Option (Fin R → Option α)) (s₁ s₂ : SrcLoc Dir R) :
    evalAlgOp opAdd opMul s nbr (.mul s₁ s₂) =
      match evalSrc s nbr s₁, evalSrc s nbr s₂ with
      | some x, some y => some (opMul x y)
      | _, _ => Option.none := rfl

/-- Whether an `AlgOp` performs a `⊗` multiplication. -/
def AlgOp.isMul {Dir : Type} {R : ℕ} : AlgOp Dir R → Bool
  | .mul _ _ => true
  | _ => false

@[simp] theorem AlgOp.isMul_mul {Dir : Type} {R : ℕ} (s₁ s₂ : SrcLoc Dir R) :
    (AlgOp.mul s₁ s₂ : AlgOp Dir R).isMul = true := rfl

/-- A polymorphic 3-D algebraic mesh program with `R` registers per processor and at most
`opBudget` multiplications per processor per step (black-box `(⊕, ⊗)`, no cancellation). -/
structure AlgebraicMesh3D (L R opBudget : ℕ) where
  /-- Number of synchronous time steps `T`. -/
  steps : ℕ
  /-- At step `t` and processor `p`, the instruction updating each register `r : Fin R`. -/
  prog : ℕ → Coord3D L → Fin R → AlgOp Dir3D R
  /-- Per-processor multiplication budget `b` per step. -/
  mul_budget : ∀ t p, (Finset.univ.filter fun r : Fin R => (prog t p r).isMul = true).card ≤
    opBudget

/-- Instantiate an `AlgebraicMesh3D` program as a `Mesh3D` over `(α, opAdd, opMul)`. -/
def AlgebraicMesh3D.toMesh3D {L R opBudget : ℕ} (P : AlgebraicMesh3D L R opBudget)
    {α : Type*} (opAdd opMul : α → α → α) : Mesh3D L (Fin R → Option α) where
  steps := P.steps
  trans := fun t p s nbr r => evalAlgOp opAdd opMul s nbr (P.prog t p r)

@[simp] theorem AlgebraicMesh3D.steps_toMesh3D {L R opBudget : ℕ} (P : AlgebraicMesh3D L R opBudget)
    {α : Type*} (opAdd opMul : α → α → α) : (P.toMesh3D opAdd opMul).steps = P.steps := rfl

@[simp] theorem AlgebraicMesh3D.trans_toMesh3D {L R opBudget : ℕ} (P : AlgebraicMesh3D L R opBudget)
    {α : Type*} (opAdd opMul : α → α → α)
    (t : ℕ) (p : Coord3D L) (s : Fin R → Option α)
    (nbr : Dir3D → Option (Fin R → Option α)) (r : Fin R) :
    (P.toMesh3D opAdd opMul).trans t p s nbr r = evalAlgOp opAdd opMul s nbr (P.prog t p r) := rfl

/-- Option-lifted associative binary operation, adjoining `none` as a two-sided identity. -/
def optAdd {α : Type*} (opAdd : α → α → α) : Option α → Option α → Option α
  | none, y => y
  | x, none => x
  | some x, some y => some (opAdd x y)

/-- Fold a function `f : Fin m → Option α` from `0` to `m - 1` using `optAdd opAdd`. -/
def foldOpt {α : Type*} (opAdd : α → α → α) : ∀ {m : ℕ}, (Fin m → Option α) → Option α
  | 0, _ => none
  | m + 1, f => optAdd opAdd (foldOpt opAdd (fun k : Fin m => f k.castSucc)) (f (Fin.last m))

theorem foldOpt_succ {α : Type*} (opAdd : α → α → α) {m : ℕ} (f : Fin (m + 1) → Option α) :
    foldOpt opAdd f =
      optAdd opAdd (foldOpt opAdd (fun k : Fin m => f k.castSucc)) (f (Fin.last m)) := rfl

theorem foldOpt_one {α : Type*} (opAdd : α → α → α) (f : Fin 1 → Option α) :
    foldOpt opAdd f = f 0 := rfl

theorem foldOpt_eq_some_of_pos {α : Type*} (opAdd : α → α → α) :
    ∀ {m : ℕ}, 0 < m → (f : Fin m → α) →
      (foldOpt opAdd (fun k => some (f k))).isSome = true
  | 0, hm, _ => by omega
  | 1, _, f => by simp [foldOpt, optAdd]
  | m + 2, _, f => by
    rw [foldOpt_succ]
    have ih := foldOpt_eq_some_of_pos opAdd (Nat.succ_pos m) (fun k : Fin (m + 1) => f k.castSucc)
    cases h : foldOpt opAdd (fun k : Fin (m + 1) => some (f k.castSucc)) with
    | none => simp [h] at ih
    | some v => simp [optAdd]

/-- General `(⊕, ⊗)` matrix multiplication for `n × n` matrices (`arXiv:2412.14441`, Section 3):
`C(i, j) = ⨁_{k=0}^{n-1} (A(i, k) ⊗ B(k, j))`. -/
def generalMatMulOpt {α : Type*} (opAdd opMul : α → α → α) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) α) : Matrix (Fin n) (Fin n) (Option α) :=
  fun i j => foldOpt opAdd (fun k => some (opMul (A i k) (B k j)))

/-- Total general `(⊕, ⊗)` matrix multiplication for `n > 0`. -/
def generalMatMul {α : Type*} (opAdd opMul : α → α → α) {n : ℕ} (hn : 0 < n)
    (A B : Matrix (Fin n) (Fin n) α) : Matrix (Fin n) (Fin n) α :=
  fun i j => (generalMatMulOpt opAdd opMul A B i j).get
    (foldOpt_eq_some_of_pos opAdd hn (fun k => opMul (A i k) (B k j)))

theorem generalMatMulOpt_eq_some_generalMatMul {α : Type*} (opAdd opMul : α → α → α)
    {n : ℕ} (hn : 0 < n) (A B : Matrix (Fin n) (Fin n) α) (i j : Fin n) :
    generalMatMulOpt opAdd opMul A B i j = some (generalMatMul opAdd opMul hn A B i j) :=
  (Option.some_get _).symm

/-- Over any `[Semiring α]`, `generalMatMulOpt (· + ·) (· * ·)` agrees with standard `A * B`. -/
theorem generalMatMulOpt_eq_matrix_mul {α : Type*} [Semiring α] {n : ℕ} (hn : 0 < n)
    (A B : Matrix (Fin n) (Fin n) α) (i j : Fin n) :
    generalMatMulOpt (· + ·) (· * ·) A B i j = some ((A * B) i j) := by
  have hfold : ∀ {m : ℕ} (_ : 0 < m) (f : Fin m → α),
      foldOpt (· + ·) (fun k => some (f k)) = some (∑ k : Fin m, f k) := by
    intro m
    induction m with
    | zero => intro hm; omega
    | succ m ih =>
      intro _ f
      cases m with
      | zero => simp [foldOpt, optAdd]
      | succ m =>
        rw [foldOpt_succ, ih (Nat.succ_pos m) (fun k : Fin (m + 1) => f k.castSucc),
          optAdd, ← Fin.sum_univ_castSucc]
  simpa only [generalMatMulOpt, Matrix.mul_apply] using hfold hn (fun k => A i k * B k j)

/-- Free trace algebra for general `(⊕, ⊗)` matrix multiplication: each `⊗` creates at most one
product triple `(i, k, j)` from `atomA i k` and `atomB k j`, while `⊕` is associative union
(no subtraction, no cancellation, no distributivity). -/
inductive TraceElem (n : ℕ) : Type
  | atomA (i k : Fin n)
  | atomB (k j : Fin n)
  | bag (S : Finset (Fin n × Fin n × Fin n))
  deriving DecidableEq

private def traceToSet {n : ℕ} : TraceElem n → Finset (Fin n × Fin n × Fin n)
  | .atomA _ _ => ∅
  | .atomB _ _ => ∅
  | .bag S => S

private def traceAdd {n : ℕ} (x y : TraceElem n) : TraceElem n :=
  .bag (traceToSet x ∪ traceToSet y)

private def traceMul {n : ℕ} : TraceElem n → TraceElem n → TraceElem n
  | .atomA i k, .atomB k' j => if k = k' then .bag {(i, k, j)} else .bag ∅
  | _, _ => .bag ∅

private theorem traceAdd_assoc {n : ℕ} (x y z : TraceElem n) :
    traceAdd (traceAdd x y) z = traceAdd x (traceAdd y z) := by
  simp [traceAdd, traceToSet, Finset.union_assoc]

private theorem mem_traceToSet_foldOpt {n : ℕ} (i j : Fin n) :
    ∀ {m : ℕ} (hm : 0 < m) (f : Fin m → Fin n) (k : Fin m),
      (i, f k, j) ∈ traceToSet
        ((foldOpt traceAdd (fun idx : Fin m =>
          some (traceMul (TraceElem.atomA i (f idx)) (TraceElem.atomB (f idx) j)))).get
            (foldOpt_eq_some_of_pos traceAdd hm _))
  | 0, hm, _, _ => by omega
  | 1, _, f, k => by
    have hk : k = ⟨0, by omega⟩ := Subsingleton.elim k _
    subst hk
    simp [foldOpt_one, traceMul, traceToSet]
  | m + 2, _, f, k => by
    have hpos : 0 < m + 1 := Nat.succ_pos m
    have hprev := foldOpt_eq_some_of_pos traceAdd hpos
      (fun idx : Fin (m + 1) =>
        traceMul (TraceElem.atomA i (f idx.castSucc)) (TraceElem.atomB (f idx.castSucc) j))
    cases hval : foldOpt traceAdd
        (fun idx : Fin (m + 1) =>
          some (traceMul (TraceElem.atomA i (f idx.castSucc))
            (TraceElem.atomB (f idx.castSucc) j))) with
    | none => simp [hval] at hprev
    | some v =>
      have hstep : foldOpt traceAdd (fun idx : Fin (m + 2) =>
          some (traceMul (TraceElem.atomA i (f idx)) (TraceElem.atomB (f idx) j))) =
          some (traceAdd v (traceMul (TraceElem.atomA i (f (Fin.last (m + 1))))
            (TraceElem.atomB (f (Fin.last (m + 1))) j))) := by
        rw [foldOpt_succ, hval]; rfl
      simp only [hstep, Option.get_some, traceAdd, traceToSet, Finset.mem_union]
      refine Fin.lastCases ?_ ?_ k
      · right
        simp [traceMul]
      · intro k'
        left
        have ih := mem_traceToSet_foldOpt i j hpos (fun idx => f idx.castSucc) k'
        simp only [hval, Option.get_some] at ih
        exact ih

/-- Single-copy initial loading predicate for `AlgebraicMesh3D`: every initial register holding
`atomA i k` resides at `posA (i, k)`, and every initial register holding `atomB k j` resides at
`posB (k, j)` (no pre-duplication of inputs across the mesh). -/
def IsSingleCopyInit {L R n : ℕ} (posA posB : Fin n × Fin n → Coord3D L)
    (init : ∀ {α : Type}, Matrix (Fin n) (Fin n) α → Matrix (Fin n) (Fin n) α →
      Coord3D L → Fin R → Option α) : Prop :=
  ∀ (p : Coord3D L) (r : Fin R),
    match init (fun i k => TraceElem.atomA i k) (fun k j => TraceElem.atomB k j) p r with
    | none => True
    | some (.atomA i k) => posA (i, k) = p
    | some (.atomB k j) => posB (k, j) = p
    | some (.bag S) => S = ∅

/-- Canonical single-copy initial configuration placing `A` at `posA` (register `regA`) and `B`
at `posB` (register `regB`). -/
noncomputable def initAlgMat {L R n : ℕ} {α : Type*}
    (posA posB : Fin n × Fin n → Coord3D L) (regA regB : Fin R)
    (A B : Matrix (Fin n) (Fin n) α) : Coord3D L → Fin R → Option α :=
  fun p r =>
    if r = regA then
      if h : ∃ ik : Fin n × Fin n, posA ik = p then
        let ik := Classical.choose h
        some (A ik.1 ik.2)
      else none
    else if r = regB then
      if h : ∃ kj : Fin n × Fin n, posB kj = p then
        let kj := Classical.choose h
        some (B kj.1 kj.2)
      else none
    else none

theorem isSingleCopyInit_initAlgMat {L R n : ℕ}
    (posA posB : Fin n × Fin n → Coord3D L) (regA regB : Fin R) :
    IsSingleCopyInit posA posB (fun A B => initAlgMat posA posB regA regB A B) := by
  intro p r
  simp only [initAlgMat]
  by_cases hrA : r = regA
  · simp only [hrA, ite_true]
    by_cases h : ∃ ik : Fin n × Fin n, posA ik = p
    · simp only [h, dite_true]
      exact Classical.choose_spec h
    · simp [h]
  · simp only [hrA, ite_false]
    by_cases hrB : r = regB
    · simp only [hrB, ite_true]
      by_cases h : ∃ kj : Fin n × Fin n, posB kj = p
      · simp only [h, dite_true]
        exact Classical.choose_spec h
      · simp [h]
    · simp [hrB]

/-- Exact provenance invariant for `AlgebraicMesh3D` evaluated on the free trace algebra. -/
private theorem algebraicMesh3D_trace_provenance {L R opBudget n : ℕ}
    (P : AlgebraicMesh3D L R opBudget)
    (posA posB : Fin n × Fin n → Coord3D L)
    (initCfg : Coord3D L → Fin R → Option (TraceElem n))
    (hinit : ∀ p r, match initCfg p r with
      | none => True
      | some (.atomA i k) => posA (i, k) = p
      | some (.atomB k j) => posB (k, j) = p
      | some (.bag S) => S = ∅) :
    ∀ (t : ℕ) (p : Coord3D L) (r : Fin R),
      let state := Mesh3D.runSteps (P.toMesh3D traceAdd traceMul).trans t initCfg
      (∀ i k, state p r = some (.atomA i k) → dist3D (posA (i, k)) p ≤ t) ∧
      (∀ k j, state p r = some (.atomB k j) → dist3D (posB (k, j)) p ≤ t) ∧
      (∀ S i k j, state p r = some (.bag S) → (i, k, j) ∈ S →
        ∃ (t' : Fin t) (q : Coord3D L) (r' : Fin R),
          (P.prog t'.val q r').isMul = true ∧
          Mesh3D.runSteps (P.toMesh3D traceAdd traceMul).trans (t'.val + 1) initCfg q r' =
            some (.bag {(i, k, j)}) ∧
          dist3D (posA (i, k)) q ≤ t'.val + 1 ∧
          dist3D (posB (k, j)) q ≤ t'.val + 1 ∧
          dist3D q p ≤ t - (t'.val + 1)) := by
  intro t
  induction t with
  | zero =>
    intro p r
    have hi := hinit p r
    refine ⟨?_, ?_, ?_⟩
    · intro i k h
      simp only [Mesh3D.runSteps_zero] at h
      rw [h] at hi
      simp [hi]
    · intro k j h
      simp only [Mesh3D.runSteps_zero] at h
      rw [h] at hi
      simp [hi]
    · intro S i k j h hmem
      simp only [Mesh3D.runSteps_zero] at h
      rw [h] at hi
      subst hi
      simp at hmem
  | succ t ih =>
    intro p r
    set st := Mesh3D.runSteps (P.toMesh3D traceAdd traceMul).trans t initCfg
    set nbr : Dir3D → Option (Fin R → Option (TraceElem n)) := fun d => (neighbor3D p d).map st
    have hsrcA : ∀ (src : SrcLoc Dir3D R) (i k : Fin n),
        evalSrc (st p) nbr src = some (.atomA i k) → dist3D (posA (i, k)) p ≤ t + 1 := by
      intro src i k hs
      cases src with
      | none => simp at hs
      | self r₀ =>
        have h := (ih p r₀).1 i k hs
        omega
      | nbr d r₀ =>
        simp only [evalSrc_nbr, nbr] at hs
        cases hd : neighbor3D p d with
        | none => simp [hd] at hs
        | some q =>
          simp only [hd, Option.map_some, Option.bind_some] at hs
          have h := (ih q r₀).1 i k hs
          have h1 := dist3D_of_neighbor3D hd
          have htri := dist3D_triangle (posA (i, k)) q p
          rw [dist3D_comm q p] at htri
          omega
    have hsrcB : ∀ (src : SrcLoc Dir3D R) (k j : Fin n),
        evalSrc (st p) nbr src = some (.atomB k j) → dist3D (posB (k, j)) p ≤ t + 1 := by
      intro src k j hs
      cases src with
      | none => simp at hs
      | self r₀ =>
        have h := (ih p r₀).2.1 k j hs
        omega
      | nbr d r₀ =>
        simp only [evalSrc_nbr, nbr] at hs
        cases hd : neighbor3D p d with
        | none => simp [hd] at hs
        | some q =>
          simp only [hd, Option.map_some, Option.bind_some] at hs
          have h := (ih q r₀).2.1 k j hs
          have h1 := dist3D_of_neighbor3D hd
          have htri := dist3D_triangle (posB (k, j)) q p
          rw [dist3D_comm q p] at htri
          omega
    have hsrcBag : ∀ (src : SrcLoc Dir3D R) (S : Finset (Fin n × Fin n × Fin n)) (i k j : Fin n),
        evalSrc (st p) nbr src = some (.bag S) → (i, k, j) ∈ S →
        ∃ (t' : Fin (t + 1)) (q : Coord3D L) (r' : Fin R),
          (P.prog t'.val q r').isMul = true ∧
          Mesh3D.runSteps (P.toMesh3D traceAdd traceMul).trans (t'.val + 1) initCfg q r' =
            some (.bag {(i, k, j)}) ∧
          dist3D (posA (i, k)) q ≤ t'.val + 1 ∧
          dist3D (posB (k, j)) q ≤ t'.val + 1 ∧
          dist3D q p ≤ t + 1 - (t'.val + 1) := by
      intro src S i k j hs hmem
      cases src with
      | none => simp at hs
      | self r₀ =>
        obtain ⟨t', q, r', hm, hev, hA, hB, hD⟩ := (ih p r₀).2.2 S i k j hs hmem
        exact ⟨t'.castSucc, q, r', hm, hev, hA, hB, by simp; omega⟩
      | nbr d r₀ =>
        simp only [evalSrc_nbr, nbr] at hs
        cases hd : neighbor3D p d with
        | none => simp [hd] at hs
        | some p' =>
          simp only [hd, Option.map_some, Option.bind_some] at hs
          obtain ⟨t', q, r', hm, hev, hA, hB, hD⟩ := (ih p' r₀).2.2 S i k j hs hmem
          have h1 := dist3D_of_neighbor3D hd
          have htri := dist3D_triangle q p' p
          rw [dist3D_comm p' p] at htri
          exact ⟨t'.castSucc, q, r', hm, hev, hA, hB, by simp; omega⟩
    have hstepEq : Mesh3D.runSteps (P.toMesh3D traceAdd traceMul).trans (t + 1) initCfg p r =
        evalAlgOp traceAdd traceMul (st p) nbr (P.prog t p r) := by
      simp [Mesh3D.runSteps_succ, Mesh3D.step_apply, AlgebraicMesh3D.trans_toMesh3D, st, nbr]
    dsimp only
    cases hop : P.prog t p r with
    | load src =>
      rw [hstepEq, hop]
      simp only [evalAlgOp_load]
      exact ⟨hsrcA src, hsrcB src, hsrcBag src⟩
    | add s₁ s₂ =>
      rw [hstepEq, hop]
      simp only [evalAlgOp_add]
      cases hs₁ : evalSrc (st p) nbr s₁ with
      | none => exact ⟨hsrcA s₂, hsrcB s₂, hsrcBag s₂⟩
      | some v₁ =>
        cases hs₂ : evalSrc (st p) nbr s₂ with
        | none =>
          refine ⟨fun i k h => hsrcA s₁ i k (hs₁.trans h),
            fun k j h => hsrcB s₁ k j (hs₁.trans h),
            fun S i k j h hm => hsrcBag s₁ S i k j (hs₁.trans h) hm⟩
        | some v₂ =>
          refine ⟨fun i k h => by simp [traceAdd] at h,
            fun k j h => by simp [traceAdd] at h, ?_⟩
          intro S i k j h hmem
          simp only [traceAdd, Option.some.injEq, TraceElem.bag.injEq] at h
          rw [← h, Finset.mem_union] at hmem
          rcases hmem with h1 | h2
          · cases v₁ with
            | atomA _ _ => simp [traceToSet] at h1
            | atomB _ _ => simp [traceToSet] at h1
            | bag S₁ => exact hsrcBag s₁ S₁ i k j hs₁ h1
          · cases v₂ with
            | atomA _ _ => simp [traceToSet] at h2
            | atomB _ _ => simp [traceToSet] at h2
            | bag S₂ => exact hsrcBag s₂ S₂ i k j hs₂ h2
    | mul s₁ s₂ =>
      have hstep' : Mesh3D.runSteps (P.toMesh3D traceAdd traceMul).trans (t + 1) initCfg p r =
          evalAlgOp traceAdd traceMul (st p) nbr (.mul s₁ s₂) := by rw [hstepEq, hop]
      cases hs₁ : evalSrc (st p) nbr s₁ with
      | none =>
        rw [hstep']
        simp [hs₁]
      | some v₁ =>
        cases hs₂ : evalSrc (st p) nbr s₂ with
        | none =>
          rw [hstep']
          simp [hs₁, hs₂]
        | some v₂ =>
          cases v₁ with
          | atomA i₁ k₁ =>
            cases v₂ with
            | atomB k₂ j₂ =>
              by_cases hk : k₁ = k₂
              · subst hk
                have hval : Mesh3D.runSteps (P.toMesh3D traceAdd traceMul).trans (t + 1)
                    initCfg p r = some (.bag {(i₁, k₁, j₂)}) := by
                  rw [hstep']
                  simp [hs₁, hs₂, traceMul]
                rw [hval]
                refine ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), ?_⟩
                intro S i k j h hmem
                simp only [Option.some.injEq, TraceElem.bag.injEq] at h
                rw [← h, Finset.mem_singleton] at hmem
                rcases Prod.mk.inj hmem with ⟨rfl, hkj⟩
                rcases Prod.mk.inj hkj with ⟨rfl, rfl⟩
                exact ⟨Fin.last t, p, r, by simp [hop], hval,
                  hsrcA s₁ i k hs₁, hsrcB s₂ k j hs₂, by simp⟩
              · rw [hstep']
                simp only [evalAlgOp_mul, hs₁, hs₂, traceMul, hk, ite_false]
                exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
                  fun S _ _ _ h hmem => by cases h; exact absurd hmem (Finset.notMem_empty _)⟩
            | atomA _ _ =>
              rw [hstep']
              simp only [evalAlgOp_mul, hs₁, hs₂, traceMul]
              exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
                fun S _ _ _ h hmem => by cases h; exact absurd hmem (Finset.notMem_empty _)⟩
            | bag _ =>
              rw [hstep']
              simp only [evalAlgOp_mul, hs₁, hs₂, traceMul]
              exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
                fun S _ _ _ h hmem => by cases h; exact absurd hmem (Finset.notMem_empty _)⟩
          | atomB _ _ =>
            rw [hstep']
            simp only [evalAlgOp_mul, hs₁, hs₂, traceMul]
            exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
              fun S _ _ _ h hmem => by cases h; exact absurd hmem (Finset.notMem_empty _)⟩
          | bag _ =>
            rw [hstep']
            simp only [evalAlgOp_mul, hs₁, hs₂, traceMul]
            exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
              fun S _ _ _ h hmem => by cases h; exact absurd hmem (Finset.notMem_empty _)⟩

private theorem exists_mul_event_of_correct {L R opBudget n : ℕ} (hn : 0 < n)
    (P : AlgebraicMesh3D L R opBudget)
    (posA posB posC : Fin n × Fin n → Coord3D L) (regOut : Fin R)
    (init : ∀ {α : Type}, Matrix (Fin n) (Fin n) α → Matrix (Fin n) (Fin n) α →
      Coord3D L → Fin R → Option α)
    (hinit : IsSingleCopyInit posA posB init)
    (hcorrect : ∀ (α : Type) (opAdd opMul : α → α → α),
      (∀ a b c, opAdd (opAdd a b) c = opAdd a (opAdd b c)) →
      ∀ (A B : Matrix (Fin n) (Fin n) α) (i j : Fin n),
        (P.toMesh3D opAdd opMul).run (init A B) (posC (i, j)) regOut =
          generalMatMulOpt opAdd opMul A B i j) :
    let initCfg := init (fun i k => TraceElem.atomA i k) (fun k j => TraceElem.atomB k j)
    ∀ i k j : Fin n,
      ∃ (t' : Fin P.steps) (q : Coord3D L) (r' : Fin R),
        (P.prog t'.val q r').isMul = true ∧
        Mesh3D.runSteps (P.toMesh3D traceAdd traceMul).trans (t'.val + 1) initCfg q r' =
          some (.bag {(i, k, j)}) ∧
        dist3D (posA (i, k)) q ≤ t'.val + 1 ∧
        dist3D (posB (k, j)) q ≤ t'.val + 1 ∧
        dist3D q (posC (i, j)) ≤ P.steps - (t'.val + 1) := by
  intro initCfg i k j
  have hrun := hcorrect (TraceElem n) traceAdd traceMul traceAdd_assoc
    (fun i k => TraceElem.atomA i k) (fun k j => TraceElem.atomB k j) i j
  let A₀ : Matrix (Fin n) (Fin n) (TraceElem n) := fun i k => TraceElem.atomA i k
  let B₀ : Matrix (Fin n) (Fin n) (TraceElem n) := fun k j => TraceElem.atomB k j
  change (P.toMesh3D traceAdd traceMul).run (init A₀ B₀) (posC (i, j)) regOut =
    generalMatMulOpt traceAdd traceMul A₀ B₀ i j at hrun
  rw [generalMatMulOpt_eq_some_generalMatMul traceAdd traceMul hn] at hrun
  have hmem := mem_traceToSet_foldOpt i j hn id k
  cases hres : generalMatMul traceAdd traceMul hn A₀ B₀ i j with
  | atomA _ _ =>
    change (i, k, j) ∈ traceToSet (generalMatMul traceAdd traceMul hn A₀ B₀ i j) at hmem
    rw [hres] at hmem
    simp [traceToSet] at hmem
  | atomB _ _ =>
    change (i, k, j) ∈ traceToSet (generalMatMul traceAdd traceMul hn A₀ B₀ i j) at hmem
    rw [hres] at hmem
    simp [traceToSet] at hmem
  | bag S =>
    change (i, k, j) ∈ traceToSet (generalMatMul traceAdd traceMul hn A₀ B₀ i j) at hmem
    rw [hres] at hmem hrun
    rw [Mesh3D.run_eq_runSteps, AlgebraicMesh3D.steps_toMesh3D] at hrun
    exact (algebraicMesh3D_trace_provenance P posA posB initCfg hinit P.steps (posC (i, j))
      regOut).2.2 S i k j hrun hmem

/-- **Part (1a) — Work / Linear-Speedup Lower Bound in 3-Space** (`arXiv:2412.14441`, Theorem 1):
any polymorphic no-cancellation `(⊕, ⊗)` 3-D nearest-neighbour mesh program with single-copy
inputs computing `n × n` matrix multiplication on volume `V = L^3` with per-processor budget `b`
satisfies `n^3 ≤ T * V * b`. -/
theorem generalMatMul_linear_speedup_lower_bound_3D {L R opBudget n : ℕ}
    (P : AlgebraicMesh3D L R opBudget)
    (posA posB posC : Fin n × Fin n → Coord3D L) (regOut : Fin R)
    (init : ∀ {α : Type}, Matrix (Fin n) (Fin n) α → Matrix (Fin n) (Fin n) α →
      Coord3D L → Fin R → Option α)
    (hinit : IsSingleCopyInit posA posB init)
    (hcorrect : ∀ (α : Type) (opAdd opMul : α → α → α),
      (∀ a b c, opAdd (opAdd a b) c = opAdd a (opAdd b c)) →
      ∀ (A B : Matrix (Fin n) (Fin n) α) (i j : Fin n),
        (P.toMesh3D opAdd opMul).run (init A B) (posC (i, j)) regOut =
          generalMatMulOpt opAdd opMul A B i j) :
    n ^ 3 ≤ P.steps * L ^ 3 * opBudget := by
  by_cases hn : n = 0
  · subst hn; simp
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  have hev := exists_mul_event_of_correct hpos P posA posB posC regOut init hinit hcorrect
  choose tEvt qEvt rEvt hmul hval _ _ _ using fun x : Fin n × Fin n × Fin n =>
    hev x.1 x.2.1 x.2.2
  let f : Fin n × Fin n × Fin n → Fin P.steps × Coord3D L × Fin R :=
    fun x => (tEvt x, qEvt x, rEvt x)
  have hinj : Function.Injective f := by
    intro x y hxy
    have ht : tEvt x = tEvt y := congrArg Prod.fst hxy
    have hq : qEvt x = qEvt y := congrArg (fun z => z.2.1) hxy
    have hr : rEvt x = rEvt y := congrArg (fun z => z.2.2) hxy
    have hvx := hval x
    have hvy := hval y
    rw [ht, hq, hr] at hvx
    have hsing : ({(x.1, x.2.1, x.2.2)} : Finset _) = {(y.1, y.2.1, y.2.2)} := by
      have := hvx.symm.trans hvy
      simpa only [Option.some.injEq, TraceElem.bag.injEq] using this
    exact Finset.singleton_injective hsing
  let S : Finset (Fin P.steps × Coord3D L × Fin R) :=
    Finset.univ.filter fun e => (P.prog e.1.val e.2.1 e.2.2).isMul = true
  have hsub : Finset.univ.image f ⊆ S := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨x, -, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmul x⟩
  have hcardS : S.card ≤ P.steps * L ^ 3 * opBudget := by
    have hEq : S = (Finset.univ : Finset (Fin P.steps × Coord3D L)).biUnion fun tq =>
        (Finset.univ.filter fun r : Fin R => (P.prog tq.1.val tq.2 r).isMul = true).map
          ⟨fun r => (tq.1, tq.2, r), fun _ _ h => by injection h with _ h2; injection h2⟩ := by
      ext ⟨t, q, r⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map]
      constructor
      · intro h; exact ⟨(t, q), r, h, rfl⟩
      · rintro ⟨⟨t', q'⟩, r', h, heq⟩
        dsimp only [Function.Embedding.coeFn_mk] at heq
        injection heq with ht hqr
        injection hqr with hq hr
        subst ht hq hr
        exact h
    rw [hEq]
    calc
      ((Finset.univ : Finset (Fin P.steps × Coord3D L)).biUnion _).card
          ≤ ∑ tq : Fin P.steps × Coord3D L,
              ((Finset.univ.filter fun r : Fin R =>
                (P.prog tq.1.val tq.2 r).isMul = true).map _).card := Finset.card_biUnion_le
      _ = ∑ tq : Fin P.steps × Coord3D L,
            (Finset.univ.filter fun r : Fin R => (P.prog tq.1.val tq.2 r).isMul = true).card := by
          simp
      _ ≤ ∑ _tq : Fin P.steps × Coord3D L, opBudget :=
          Finset.sum_le_sum fun tq _ => P.mul_budget tq.1.val tq.2
      _ = P.steps * L ^ 3 * opBudget := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            smul_eq_mul]
          ring
  calc
    n ^ 3 = (Finset.univ : Finset (Fin n × Fin n × Fin n)).card := by
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ S.card := Finset.card_le_card hsub
    _ ≤ P.steps * L ^ 3 * opBudget := hcardS

/-- **Part (1b) — Light-Cone Lower Bound in 3-Space** (`arXiv:2412.14441`, Theorem 1 optimality):
independently of the total mesh side `L`, every multiplication event lies inside the 3-D causal
ball of radius `4 * T` around `posC (0, 0)` (size `≤ (8 * T + 1)^3`), forcing
`n^3 ≤ T * (8 * T + 1)^3 * b`. -/
theorem generalMatMul_universal_lower_bound_3D {L R opBudget n : ℕ}
    (P : AlgebraicMesh3D L R opBudget)
    (posA posB posC : Fin n × Fin n → Coord3D L) (regOut : Fin R)
    (init : ∀ {α : Type}, Matrix (Fin n) (Fin n) α → Matrix (Fin n) (Fin n) α →
      Coord3D L → Fin R → Option α)
    (hinit : IsSingleCopyInit posA posB init)
    (hcorrect : ∀ (α : Type) (opAdd opMul : α → α → α),
      (∀ a b c, opAdd (opAdd a b) c = opAdd a (opAdd b c)) →
      ∀ (A B : Matrix (Fin n) (Fin n) α) (i j : Fin n),
        (P.toMesh3D opAdd opMul).run (init A B) (posC (i, j)) regOut =
          generalMatMulOpt opAdd opMul A B i j) :
    n ^ 3 ≤ P.steps * (8 * P.steps + 1) ^ 3 * opBudget := by
  by_cases hn : n = 0
  · subst hn; simp
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  have hev := exists_mul_event_of_correct hpos P posA posB posC regOut init hinit hcorrect
  choose tEvt qEvt rEvt hmul hval hdA hdB hdC using fun x : Fin n × Fin n × Fin n =>
    hev x.1 x.2.1 x.2.2
  let i₀ : Fin n := ⟨0, hpos⟩
  let B4 : Finset (Coord3D L) :=
    Finset.univ.filter fun q : Coord3D L => dist3D (posC (i₀, i₀)) q ≤ 4 * P.steps
  have hqMem : ∀ x : Fin n × Fin n × Fin n, qEvt x ∈ B4 := by
    intro ⟨i, k, j⟩
    simp only [B4, Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : dist3D (posC (i₀, i₀)) (posB (k, i₀)) ≤ P.steps := by
      have ha := hdB (i₀, k, i₀)
      have hc := hdC (i₀, k, i₀)
      dsimp only at ha hc
      have ht := (tEvt (i₀, k, i₀)).isLt
      have htri := dist3D_triangle (posC (i₀, i₀)) (qEvt (i₀, k, i₀)) (posB (k, i₀))
      rw [dist3D_comm (posC (i₀, i₀)) (qEvt (i₀, k, i₀)),
        dist3D_comm (qEvt (i₀, k, i₀)) (posB (k, i₀))] at htri
      omega
    have h2 : dist3D (posB (k, i₀)) (posA (i, k)) ≤ 2 * P.steps := by
      have ha := hdA (i, k, i₀)
      have hb := hdB (i, k, i₀)
      dsimp only at ha hb
      have ht := (tEvt (i, k, i₀)).isLt
      have htri := dist3D_triangle (posB (k, i₀)) (qEvt (i, k, i₀)) (posA (i, k))
      rw [dist3D_comm (qEvt (i, k, i₀)) (posA (i, k))] at htri
      omega
    have h3 : dist3D (posA (i, k)) (qEvt (i, k, j)) ≤ P.steps := by
      have ha := hdA (i, k, j)
      dsimp only at ha
      have ht := (tEvt (i, k, j)).isLt
      omega
    have htri1 := dist3D_triangle (posC (i₀, i₀)) (posB (k, i₀)) (posA (i, k))
    have htri2 := dist3D_triangle (posC (i₀, i₀)) (posA (i, k)) (qEvt (i, k, j))
    omega
  let f : Fin n × Fin n × Fin n → Fin P.steps × Coord3D L × Fin R :=
    fun x => (tEvt x, qEvt x, rEvt x)
  have hinj : Function.Injective f := by
    intro x y hxy
    have ht : tEvt x = tEvt y := congrArg Prod.fst hxy
    have hq : qEvt x = qEvt y := congrArg (fun z => z.2.1) hxy
    have hr : rEvt x = rEvt y := congrArg (fun z => z.2.2) hxy
    have hvx := hval x
    have hvy := hval y
    rw [ht, hq, hr] at hvx
    have hsing : ({(x.1, x.2.1, x.2.2)} : Finset _) = {(y.1, y.2.1, y.2.2)} := by
      have := hvx.symm.trans hvy
      simpa only [Option.some.injEq, TraceElem.bag.injEq] using this
    exact Finset.singleton_injective hsing
  let S : Finset (Fin P.steps × Coord3D L × Fin R) :=
    ((Finset.univ : Finset (Fin P.steps)) ×ˢ B4).biUnion fun tq =>
      (Finset.univ.filter fun r : Fin R => (P.prog tq.1.val tq.2 r).isMul = true).map
        ⟨fun r => (tq.1, tq.2, r), fun _ _ h => by injection h with _ h2; injection h2⟩
  have hsub : Finset.univ.image f ⊆ S := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨x, -, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨(tEvt x, qEvt x),
      Finset.mem_product.mpr ⟨Finset.mem_univ _, hqMem x⟩, ?_⟩
    exact Finset.mem_map.mpr ⟨rEvt x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmul x⟩, rfl⟩
  have hcardB4 : B4.card ≤ (8 * P.steps + 1) ^ 3 := by
    calc
      B4.card ≤ (2 * (4 * P.steps) + 1) ^ 3 := card_ball3D_le _ _
      _ = (8 * P.steps + 1) ^ 3 := by ring
  have hcardS : S.card ≤ P.steps * (8 * P.steps + 1) ^ 3 * opBudget := by
    calc
      S.card ≤ ∑ tq ∈ (Finset.univ : Finset (Fin P.steps)) ×ˢ B4,
          ((Finset.univ.filter fun r : Fin R =>
            (P.prog tq.1.val tq.2 r).isMul = true).map _).card := Finset.card_biUnion_le
      _ = ∑ tq ∈ (Finset.univ : Finset (Fin P.steps)) ×ˢ B4,
            (Finset.univ.filter fun r : Fin R => (P.prog tq.1.val tq.2 r).isMul = true).card := by
          simp
      _ ≤ ∑ _tq ∈ (Finset.univ : Finset (Fin P.steps)) ×ˢ B4, opBudget :=
          Finset.sum_le_sum fun tq _ => P.mul_budget tq.1.val tq.2
      _ = P.steps * B4.card * opBudget := by
          simp [Finset.card_product]
      _ ≤ P.steps * (8 * P.steps + 1) ^ 3 * opBudget := by
          exact Nat.mul_le_mul_right opBudget (Nat.mul_le_mul_left P.steps hcardB4)
  calc
    n ^ 3 = (Finset.univ : Finset (Fin n × Fin n × Fin n)).card := by
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ S.card := Finset.card_le_card hsub
    _ ≤ P.steps * (8 * P.steps + 1) ^ 3 * opBudget := hcardS

/-- **Part (1c) — Explicit `c = (729 * b)^(-1/4)` Time Lower Bound** (`arXiv:2412.14441`):
for `n ≥ 1` and `b ≥ 1`, `n^3 ≤ T * (8 * T + 1)^3 * b` implies `(729 * b)^(-1/4) * n^(3/4) ≤ T`. -/
theorem generalMatMul_universal_lower_bound_3D_rpow {n T opBudget : ℕ}
    (hn : 1 ≤ n) (hop : 1 ≤ opBudget) (h : n ^ 3 ≤ T * (8 * T + 1) ^ 3 * opBudget) :
    ((729 * (opBudget : ℝ)) ^ (-(1 : ℝ) / 4)) * (n : ℝ) ^ ((3 : ℝ) / 4) ≤ T := by
  have hTpos : 1 ≤ T := by
    by_contra h0
    have hT0 : T = 0 := by omega
    subst hT0
    simp only [zero_mul] at h
    have : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n hn
    omega
  have hbound : n ^ 3 ≤ 729 * opBudget * T ^ 4 := by
    have h8 : 8 * T + 1 ≤ 9 * T := by omega
    have h83 : (8 * T + 1) ^ 3 ≤ (9 * T) ^ 3 := Nat.pow_le_pow_left h8 3
    calc
      n ^ 3 ≤ T * (8 * T + 1) ^ 3 * opBudget := h
      _ ≤ T * (9 * T) ^ 3 * opBudget :=
          Nat.mul_le_mul_right opBudget (Nat.mul_le_mul_left T h83)
      _ = 729 * opBudget * T ^ 4 := by ring
  have hR : (n : ℝ) ^ 3 ≤ (729 * (opBudget : ℝ)) * (T : ℝ) ^ 4 := by exact_mod_cast hbound
  have hcpos : (0 : ℝ) < 729 * (opBudget : ℝ) := by positivity
  have hdiv : (n : ℝ) ^ 3 / (729 * (opBudget : ℝ)) ≤ (T : ℝ) ^ 4 :=
    (div_le_iff₀ hcpos).mpr (by linarith)
  have h4 := Real.rpow_le_rpow (by positivity) hdiv (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  have hT4 : ((T : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = (T : ℝ) := by
    rw [← Real.rpow_natCast (T : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg T)]
    norm_num
  rw [hT4, Real.div_rpow (by positivity) hcpos.le, div_eq_mul_inv, mul_comm,
    ← Real.rpow_neg hcpos.le, ← Real.rpow_natCast (n : ℝ) 3,
    ← Real.rpow_mul (Nat.cast_nonneg n)] at h4
  have h34 : ((3 : ℕ) : ℝ) * ((1 : ℝ) / 4) = (3 : ℝ) / 4 := by norm_num
  have hneg : -((1 : ℝ) / 4) = -(1 : ℝ) / 4 := by ring
  rw [h34, hneg] at h4
  exact h4

/-- **Combined Classical 3-D Mesh Lower-Bound Package (`arXiv:2412.14441`):**
packages the work bound `n^3 ≤ T * V * b` (with `V = |Coord3D L| = L^3`), the light-cone bound
`n^3 ≤ T * (8 * T + 1)^3 * b`, and the explicit real time floor
`(729 * b)^(-1/4) * n^(3/4) ≤ T`. -/
theorem classical_matmul_3D_mesh_lower_bounds {L R b n : ℕ}
    (hn : 1 ≤ n) (hb : 1 ≤ b)
    (P : AlgebraicMesh3D L R b)
    (posA posB posC : Fin n × Fin n → Coord3D L) (regOut : Fin R)
    (init : ∀ {α : Type}, Matrix (Fin n) (Fin n) α → Matrix (Fin n) (Fin n) α →
      Coord3D L → Fin R → Option α)
    (hinit : IsSingleCopyInit posA posB init)
    (hcorrect : ∀ (α : Type) (opAdd opMul : α → α → α),
      (∀ a b c, opAdd (opAdd a b) c = opAdd a (opAdd b c)) →
      ∀ (A B : Matrix (Fin n) (Fin n) α) (i j : Fin n),
        (P.toMesh3D opAdd opMul).run (init A B) (posC (i, j)) regOut =
          generalMatMulOpt opAdd opMul A B i j) :
    n ^ 3 ≤ P.steps * Fintype.card (Coord3D L) * b ∧
    n ^ 3 ≤ P.steps * (8 * P.steps + 1) ^ 3 * b ∧
    ((729 * (b : ℝ)) ^ (-(1 : ℝ) / 4)) * (n : ℝ) ^ ((3 : ℝ) / 4) ≤ P.steps := by
  have hwork := generalMatMul_linear_speedup_lower_bound_3D P posA posB posC regOut init hinit hcorrect
  have hcone := generalMatMul_universal_lower_bound_3D P posA posB posC regOut init hinit hcorrect
  refine ⟨?_, hcone, generalMatMul_universal_lower_bound_3D_rpow hn hb hcone⟩
  rwa [card_coord3D]

end StoutMesh3D

/-! ## Section 2: Abstract Packing Law in `d` Dimensions (Pure Real Analysis) -/

section AbstractPackingLaw

noncomputable section

/-- The `d`-dimensional spacetime packing constraints for work `W`, spatial volume `V`, and
elapsed time `T`: work conservation (`W ≤ V * T`) and unit-speed light-cone crossing
(`V ^ (1 / d) ≤ T`). -/
def SatisfiesPacking (d W V T : ℝ) : Prop :=
  W ≤ V * T ∧ V ^ (1 / d) ≤ T

/-- Exact saturation of the `d`-dimensional spacetime packing law: work is tight (`V * T = W`)
and elapsed time equals one unit-speed light-cone crossing (`T = V ^ (1 / d)`). -/
def SaturatesPacking (d W V T : ℝ) : Prop :=
  V * T = W ∧ T = V ^ (1 / d)

theorem SaturatesPacking.toSatisfiesPacking {d W V T : ℝ} (h : SaturatesPacking d W V T) :
    SatisfiesPacking d W V T :=
  ⟨h.1.ge, h.2.ge⟩

/-- **Unconditional Time Lower Bound from `d`-Dimensional Packing:**
from `V * T ≥ W` and `T ≥ V ^ (1 / d)` alone (with `d, W, V, T > 0`), `V ≤ T^d`, hence
`W ≤ V * T ≤ T^(d + 1)`, and therefore `T ≥ W ^ (1 / (d + 1))`. -/
theorem packing_time_lower_bound {d W V T : ℝ}
    (hd : 0 < d) (hW : 0 < W) (hV : 0 < V) (hT : 0 < T)
    (hwork : W ≤ V * T) (hcone : V ^ (1 / d) ≤ T) :
    W ^ (1 / (d + 1)) ≤ T := by
  have hd1 : 0 < d + 1 := by linarith
  have hVle : V ≤ T ^ d := by
    have hpow := Real.rpow_le_rpow (Real.rpow_pos_of_pos hV _).le hcone hd.le
    rw [← Real.rpow_mul hV.le, one_div_mul_cancel hd.ne', Real.rpow_one] at hpow
    exact hpow
  have hWle : W ≤ T ^ (d + 1) := by
    calc
      W ≤ V * T := hwork
      _ ≤ T ^ d * T := mul_le_mul_of_nonneg_right hVle hT.le
      _ = T ^ d * T ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = T ^ (d + 1) := (Real.rpow_add hT d 1).symm
  have hroot := Real.rpow_le_rpow hW.le hWle (div_pos one_pos hd1).le
  rw [← Real.rpow_mul hT.le, mul_one_div_cancel hd1.ne', Real.rpow_one] at hroot
  exact hroot

/-- **Volume Lower Bound under Single-Crossing Tightness (`T ≤ V ^ (1 / d)`):**
when computation finishes within one light-cone crossing (`T ≤ V ^ (1 / d)`) and performs work
`V * T ≥ W`, `W ≤ V * V ^ (1 / d) = V ^ ((d + 1) / d)`, hence `V ≥ W ^ (d / (d + 1))`. -/
theorem packing_volume_lower_bound_of_crossing_le {d W V T : ℝ}
    (hd : 0 < d) (hW : 0 < W) (hV : 0 < V)
    (hwork : W ≤ V * T) (hcross : T ≤ V ^ (1 / d)) :
    W ^ (d / (d + 1)) ≤ V := by
  have hd1 : 0 < d + 1 := by linarith
  have hWle : W ≤ V ^ ((d + 1) / d) := by
    calc
      W ≤ V * T := hwork
      _ ≤ V * V ^ (1 / d) := mul_le_mul_of_nonneg_left hcross hV.le
      _ = V ^ (1 : ℝ) * V ^ (1 / d) := by rw [Real.rpow_one]
      _ = V ^ (1 + 1 / d) := (Real.rpow_add hV 1 (1 / d)).symm
      _ = V ^ ((d + 1) / d) := by congr 1; field_simp [hd.ne']
  have hroot := Real.rpow_le_rpow hW.le hWle (div_pos hd hd1).le
  have hexp : ((d + 1) / d) * (d / (d + 1)) = 1 := by field_simp [hd.ne', hd1.ne']
  rw [← Real.rpow_mul hV.le, hexp, Real.rpow_one] at hroot
  exact hroot

/-- **Volume Lower Bound at Optimal Time (`T ≤ W ^ (1 / (d + 1))`):**
any layout meeting the light-cone time floor `T ≤ W ^ (1 / (d + 1))` while performing work
`V * T ≥ W` must use spatial volume at least `V ≥ W ^ (d / (d + 1))`. -/
theorem packing_volume_lower_bound_of_optimal_time {d W V T : ℝ}
    (hd : 0 < d) (hW : 0 < W) (hV : 0 < V) (_hT : 0 < T)
    (hwork : W ≤ V * T) (hopt : T ≤ W ^ (1 / (d + 1))) :
    W ^ (d / (d + 1)) ≤ V := by
  have hd1 : 0 < d + 1 := by linarith
  have hW1 : 0 < W ^ (1 / (d + 1)) := Real.rpow_pos_of_pos hW _
  have hmul : W ≤ V * W ^ (1 / (d + 1)) :=
    hwork.trans (mul_le_mul_of_nonneg_left hopt hV.le)
  have hsplit : W = W ^ (d / (d + 1)) * W ^ (1 / (d + 1)) := by
    rw [← Real.rpow_add hW]
    have hsum : d / (d + 1) + 1 / (d + 1) = 1 := by field_simp [hd1.ne']
    rw [hsum, Real.rpow_one]
  have hmul' : W ^ (d / (d + 1)) * W ^ (1 / (d + 1)) ≤ V * W ^ (1 / (d + 1)) := by
    rwa [← hsplit]
  exact le_of_mul_le_mul_right hmul' hW1

/-- **Both Packing Lower Bounds under Exact Light-Cone Crossing (`T = V ^ (1 / d)`):**
when `W ≤ V * T` and `T = V ^ (1 / d)`, BOTH `V ≥ W ^ (d / (d + 1))` and `T ≥ W ^ (1 / (d + 1))`
hold unconditionally. -/
theorem packing_lower_bounds_of_exact_crossing {d W V T : ℝ}
    (hd : 0 < d) (hW : 0 < W) (hV : 0 < V) (hT : 0 < T)
    (hwork : W ≤ V * T) (hcross : T = V ^ (1 / d)) :
    W ^ (d / (d + 1)) ≤ V ∧ W ^ (1 / (d + 1)) ≤ T :=
  ⟨packing_volume_lower_bound_of_crossing_le hd hW hV hwork hcross.le,
   packing_time_lower_bound hd hW hV hT hwork hcross.ge⟩

/-- **Uniqueness of the Time-Optimal Packing Point:**
if `(V, T)` satisfies the `d`-dimensional packing constraints (`W ≤ V * T`, `V ^ (1 / d) ≤ T`)
and attains the optimal time bound (`T ≤ W ^ (1 / (d + 1))`), then `V` and `T` are uniquely
pinned to `V = W ^ (d / (d + 1))`, `T = W ^ (1 / (d + 1))`, and `(V, T)` saturates the packing
law. -/
theorem packing_optimal_time_unique {d W V T : ℝ}
    (hd : 0 < d) (hW : 0 < W) (hV : 0 < V) (hT : 0 < T)
    (hpack : SatisfiesPacking d W V T) (hopt : T ≤ W ^ (1 / (d + 1))) :
    V = W ^ (d / (d + 1)) ∧ T = W ^ (1 / (d + 1)) ∧ SaturatesPacking d W V T := by
  have hd1 : 0 < d + 1 := by linarith
  have hTge := packing_time_lower_bound hd hW hV hT hpack.1 hpack.2
  have hTeq : T = W ^ (1 / (d + 1)) := le_antisymm hopt hTge
  have hVge := packing_volume_lower_bound_of_optimal_time hd hW hV hT hpack.1 hopt
  have hVle : V ≤ W ^ (d / (d + 1)) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_pos_of_pos hV _).le hpack.2 hd.le
    rw [← Real.rpow_mul hV.le, one_div_mul_cancel hd.ne', Real.rpow_one, hTeq,
      ← Real.rpow_mul hW.le] at hpow
    have hexp : (1 / (d + 1)) * d = d / (d + 1) := by ring
    rwa [hexp] at hpow
  have hVeq : V = W ^ (d / (d + 1)) := le_antisymm hVle hVge
  refine ⟨hVeq, hTeq, ?_, ?_⟩
  · rw [hVeq, hTeq, ← Real.rpow_add hW]
    have hsum : d / (d + 1) + 1 / (d + 1) = 1 := by field_simp [hd1.ne']
    rw [hsum, Real.rpow_one]
  · rw [hVeq, hTeq, ← Real.rpow_mul hW.le]
    congr 1
    field_simp [hd.ne', hd1.ne']

/-- **Exact Saturation Characterization:**
for positive `d, W, V, T`, `(V, T)` saturates the `d`-dimensional packing law
(`V * T = W ∧ T = V ^ (1 / d)`) **if and only if** `V = W ^ (d / (d + 1))` and
`T = W ^ (1 / (d + 1))`. -/
theorem packing_saturation_iff {d W V T : ℝ}
    (hd : 0 < d) (hW : 0 < W) (hV : 0 < V) (_hT : 0 < T) :
    SaturatesPacking d W V T ↔ V = W ^ (d / (d + 1)) ∧ T = W ^ (1 / (d + 1)) := by
  have hd1 : 0 < d + 1 := by linarith
  constructor
  · rintro ⟨hwork, hcross⟩
    have hVpow : V ^ ((d + 1) / d) = W := by
      calc
        V ^ ((d + 1) / d) = V ^ (1 + 1 / d) := by congr 1; field_simp [hd.ne']
        _ = V ^ (1 : ℝ) * V ^ (1 / d) := Real.rpow_add hV 1 (1 / d)
        _ = V * T := by rw [Real.rpow_one, hcross]
        _ = W := hwork
    have hVeq : V = W ^ (d / (d + 1)) := by
      rw [← hVpow, ← Real.rpow_mul hV.le]
      have hexp : ((d + 1) / d) * (d / (d + 1)) = 1 := by field_simp [hd.ne', hd1.ne']
      rw [hexp, Real.rpow_one]
    have hTeq : T = W ^ (1 / (d + 1)) := by
      rw [hcross, hVeq, ← Real.rpow_mul hW.le]
      congr 1
      field_simp [hd.ne', hd1.ne']
    exact ⟨hVeq, hTeq⟩
  · rintro ⟨hVeq, hTeq⟩
    constructor
    · rw [hVeq, hTeq, ← Real.rpow_add hW]
      have hsum : d / (d + 1) + 1 / (d + 1) = 1 := by field_simp [hd1.ne']
      rw [hsum, Real.rpow_one]
    · rw [hVeq, hTeq, ← Real.rpow_mul hW.le]
      congr 1
      field_simp [hd.ne', hd1.ne']

/-- **Attainment of Saturation:**
for every `d > 0` and `W > 0`, the equality case `V = W ^ (d / (d + 1))`, `T = W ^ (1 / (d + 1))`
is explicitly attained. -/
theorem packing_saturation_attained {d W : ℝ} (hd : 0 < d) (hW : 0 < W) :
    ∃ V T : ℝ, 0 < V ∧ 0 < T ∧
      V = W ^ (d / (d + 1)) ∧ T = W ^ (1 / (d + 1)) ∧
      SaturatesPacking d W V T := by
  refine ⟨W ^ (d / (d + 1)), W ^ (1 / (d + 1)),
    Real.rpow_pos_of_pos hW _, Real.rpow_pos_of_pos hW _, rfl, rfl, ?_⟩
  exact (packing_saturation_iff hd hW (Real.rpow_pos_of_pos hW _)
    (Real.rpow_pos_of_pos hW _)).mpr ⟨rfl, rfl⟩

/-- **Honesty Lemma (Serial Trade-Off):**
the inequalities `W ≤ V * T` and `V ^ (1 / d) ≤ T` *alone* (without either time optimality
`T ≤ W ^ (1 / (d + 1))` or single-crossing tightness `T ≤ V ^ (1 / d)`) do NOT imply
`W ^ (d / (d + 1)) ≤ V`: a single serial processor (`V = 1`, `T = W`) satisfies `SatisfiesPacking`
for any `W > 1` while `1 < W ^ (d / (d + 1))`. (This matches Stout's Theorem 1 trade-off curve
`V = n^α`, `T = n^(3 - α)` for `2 ≤ α < 9/4`.) -/
theorem packing_serial_counterexample_without_time_optimality {d W : ℝ}
    (hd : 0 < d) (hW : 1 < W) :
    SatisfiesPacking d W 1 W ∧ (1 : ℝ) < W ^ (d / (d + 1)) := by
  have hd1 : 0 < d + 1 := by linarith
  refine ⟨⟨by linarith, ?_⟩, Real.one_lt_rpow hW (div_pos hd hd1)⟩
  rw [Real.one_rpow]
  linarith

/-- **Cubic Work Specialization (`W = n^3`) in `d` Dimensions:**
1. Under `SatisfiesPacking d (n^3) V T`: `n ^ (3 / (d + 1)) ≤ T`.
2. Under exact light-cone crossing (`n^3 ≤ V * T`, `T = V ^ (1 / d)`):
   `n ^ (3 * d / (d + 1)) ≤ V` and `n ^ (3 / (d + 1)) ≤ T`.
3. Saturation holds iff `V = n ^ (3 * d / (d + 1))` and `T = n ^ (3 / (d + 1))`. -/
theorem packing_cubic_work {d n V T : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hV : 0 < V) (hT : 0 < T) :
    (SatisfiesPacking d (n ^ (3 : ℝ)) V T → n ^ (3 / (d + 1)) ≤ T) ∧
    (n ^ (3 : ℝ) ≤ V * T → T = V ^ (1 / d) →
      n ^ ((3 * d) / (d + 1)) ≤ V ∧ n ^ (3 / (d + 1)) ≤ T) ∧
    (SaturatesPacking d (n ^ (3 : ℝ)) V T ↔
      V = n ^ ((3 * d) / (d + 1)) ∧ T = n ^ (3 / (d + 1))) := by
  have hW : 0 < n ^ (3 : ℝ) := Real.rpow_pos_of_pos hn 3
  have hVexp : (n ^ (3 : ℝ)) ^ (d / (d + 1)) = n ^ ((3 * d) / (d + 1)) := by
    rw [← Real.rpow_mul hn.le]; congr 1; ring
  have hTexp : (n ^ (3 : ℝ)) ^ (1 / (d + 1)) = n ^ (3 / (d + 1)) := by
    rw [← Real.rpow_mul hn.le]; congr 1; ring
  refine ⟨fun hpack => ?_, fun hwork hcross => ?_, ?_⟩
  · rw [← hTexp]
    exact packing_time_lower_bound hd hW hV hT hpack.1 hpack.2
  · rw [← hVexp, ← hTexp]
    exact packing_lower_bounds_of_exact_crossing hd hW hV hT hwork hcross
  · rw [← hVexp, ← hTexp]
    exact packing_saturation_iff hd hW hV hT

/-- **`d = 3` Cubic Packing Specialization:**
gives `V = n ^ (9 / 4)` and `T = n ^ (3 / 4)` (matching Stout's optimal 3-space layout). -/
theorem packing_cubic_work_d3 {n V T : ℝ} (hn : 0 < n) (hV : 0 < V) (hT : 0 < T) :
    (SatisfiesPacking 3 (n ^ (3 : ℝ)) V T → n ^ ((3 : ℝ) / 4) ≤ T) ∧
    (n ^ (3 : ℝ) ≤ V * T → T = V ^ ((1 : ℝ) / 3) →
      n ^ ((9 : ℝ) / 4) ≤ V ∧ n ^ ((3 : ℝ) / 4) ≤ T) ∧
    (SaturatesPacking 3 (n ^ (3 : ℝ)) V T ↔
      V = n ^ ((9 : ℝ) / 4) ∧ T = n ^ ((3 : ℝ) / 4)) := by
  have h := packing_cubic_work (d := 3) (by norm_num) hn hV hT
  have h34 : (3 : ℝ) / ((3 : ℝ) + 1) = (3 : ℝ) / 4 := by norm_num
  have h94 : (3 * (3 : ℝ)) / ((3 : ℝ) + 1) = (9 : ℝ) / 4 := by norm_num
  rwa [h34, h94] at h

/-- **General `ω`-Work Specialization (`W = n^ω`) in `d` Dimensions:**
1. Under `SatisfiesPacking d (n^ω) V T`: `n ^ (ω / (d + 1)) ≤ T`.
2. Under exact light-cone crossing (`n^ω ≤ V * T`, `T = V ^ (1 / d)`):
   `n ^ (ω * d / (d + 1)) ≤ V` and `n ^ (ω / (d + 1)) ≤ T`.
3. Saturation holds iff `V = n ^ (ω * d / (d + 1))` and `T = n ^ (ω / (d + 1))`. -/
theorem packing_omega_work {d n ω V T : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hV : 0 < V) (hT : 0 < T) :
    (SatisfiesPacking d (n ^ ω) V T → n ^ (ω / (d + 1)) ≤ T) ∧
    (n ^ ω ≤ V * T → T = V ^ (1 / d) →
      n ^ ((ω * d) / (d + 1)) ≤ V ∧ n ^ (ω / (d + 1)) ≤ T) ∧
    (SaturatesPacking d (n ^ ω) V T ↔
      V = n ^ ((ω * d) / (d + 1)) ∧ T = n ^ (ω / (d + 1))) := by
  have hW : 0 < n ^ ω := Real.rpow_pos_of_pos hn ω
  have hVexp : (n ^ ω) ^ (d / (d + 1)) = n ^ ((ω * d) / (d + 1)) := by
    rw [← Real.rpow_mul hn.le]; congr 1; ring
  have hTexp : (n ^ ω) ^ (1 / (d + 1)) = n ^ (ω / (d + 1)) := by
    rw [← Real.rpow_mul hn.le]; congr 1; ring
  refine ⟨fun hpack => ?_, fun hwork hcross => ?_, ?_⟩
  · rw [← hTexp]
    exact packing_time_lower_bound hd hW hV hT hpack.1 hpack.2
  · rw [← hVexp, ← hTexp]
    exact packing_lower_bounds_of_exact_crossing hd hW hV hT hwork hcross
  · rw [← hVexp, ← hTexp]
    exact packing_saturation_iff hd hW hV hT

/-- **Cubic-Work Uniqueness at `d = 3`:**
the `d`-dimensional `ω`-work volume exponent `ω * d / (d + 1)` at `d = 3` equals `9 / 4`
**if and only if** `ω = 3` (classical cubic work, not `ω = 9 / 4`). -/
theorem omega_packing_exp_d3_eq_nine_fourths_iff (ω : ℝ) :
    (ω * (3 : ℝ)) / ((3 : ℝ) + 1) = (9 : ℝ) / 4 ↔ ω = 3 := by
  constructor
  · intro h; linarith
  · rintro rfl; norm_num

/-- **Dimension Uniqueness for Cubic Packing and `Turbulence.cellExp`:**
for every positive spatial dimension `d : ℕ` (`0 < d`), the K41 hyperviscous volume exponent
`Turbulence.cellExp d 1 = 3 d / 4` coincides with Stout's `d`-dimensional cubic packing exponent
`3 d / (d + 1)` **if and only if** `d = 3` (where both equal `9 / 4`). -/
theorem cellExp_eq_cubic_packing_exp_iff {d : ℕ} (hd : 0 < d) :
    ((Turbulence.cellExp d 1 : ℚ) : ℝ) = (3 * (d : ℝ)) / ((d : ℝ) + 1) ↔ d = 3 := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hcell : ((Turbulence.cellExp d 1 : ℚ) : ℝ) = (3 * (d : ℝ)) / 4 := by
    unfold Turbulence.cellExp Turbulence.sideExp
    push_cast
    ring
  rw [hcell]
  constructor
  · intro h
    have hcross : (3 * (d : ℝ)) * ((d : ℝ) + 1) = (3 * (d : ℝ)) * 4 := by
      have := (div_eq_div_iff (by norm_num : (4 : ℝ) ≠ 0) hd1.ne').mp h
      linarith
    have h3d : 3 * (d : ℝ) ≠ 0 := by positivity
    have hd3 : (d : ℝ) + 1 = 4 := mul_left_cancel₀ h3d hcross
    have : (d : ℝ) = 3 := by linarith
    exact_mod_cast this
  · rintro rfl
    norm_num

end

end AbstractPackingLaw

/-! ## Section 3: Turbulence Instance (`KolmogorovMesh` Saturates `d = 3` Cubic Packing) -/

section TurbulenceInstance

noncomputable section

/-- Kolmogorov dissipation length scale `η := 1 / k_d` of a `CascadeCutoffLedger`. -/
def kolmogorovEta (CL : CascadeCutoffLedger) : ℝ :=
  1 / CL.k_d

theorem kolmogorovEta_pos (CL : CascadeCutoffLedger) : 0 < kolmogorovEta CL :=
  div_pos one_pos CL.hk_d

/-- Three-dimensional Kolmogorov mesh cell count `N := (L / η)^3` of a `CascadeCutoffLedger`. -/
def kolmogorovCells (CL : CascadeCutoffLedger) : ℝ :=
  (CL.integralLength / kolmogorovEta CL) ^ (3 : ℕ)

theorem kolmogorovCells_pos (CL : CascadeCutoffLedger) : 0 < kolmogorovCells CL :=
  pow_pos (div_pos CL.integralLength_pos (kolmogorovEta_pos CL)) 3

/-- Physical time `L / u_η` for a signal propagating at Kolmogorov mesh speed `u_η = CL.u_d` to
cross the integral scale `L = CL.integralLength`. -/
def kolmogorovCrossingTime (CL : CascadeCutoffLedger) : ℝ :=
  CL.integralLength / CL.u_d

/-- Number of Kolmogorov ticks `τ_η = CL.tau_d` in one crossing `L / u_η`:
`crossingTicks := (L / u_η) / τ_η`. -/
def kolmogorovCrossingTicks (CL : CascadeCutoffLedger) : ℝ :=
  kolmogorovCrossingTime CL / CL.tau_d

theorem kolmogorovCrossingTicks_pos (CL : CascadeCutoffLedger) :
    0 < kolmogorovCrossingTicks CL :=
  div_pos (div_pos CL.integralLength_pos CL.hu_d) CL.htau_d

/-- **Exact Unit Mesh Speed (`u_η * τ_η = η`, one cell per tick):**
proved directly from the ledger's quadratic coupling identity `τ_d = 1 / (k_d * u_d)` and
`η = 1 / k_d`, with no extra hypothesis. -/
theorem kolmogorov_mesh_speed_eq (CL : CascadeCutoffLedger) :
    CL.u_d * CL.tau_d = kolmogorovEta CL ∧
    CL.u_d * CL.tau_d / kolmogorovEta CL = 1 := by
  have h1 : CL.u_d * CL.tau_d = kolmogorovEta CL := by
    unfold kolmogorovEta
    rw [CL.cutoff_quadratic_tau]
    field_simp [CL.hk_d.ne', CL.hu_d.ne']
  exact ⟨h1, by rw [h1, div_self (kolmogorovEta_pos CL).ne']⟩

/-- The length-scale ratio `L / η` equals `CL.cutoffRatio` and hence `Re ^ (3 / 4)`. -/
theorem kolmogorov_scale_ratio_eq (CL : CascadeCutoffLedger) :
    CL.integralLength / kolmogorovEta CL = CL.cutoffRatio ∧
    CL.integralLength / kolmogorovEta CL = CL.reynolds ^ ((3 : ℝ) / 4) := by
  have h1 : CL.integralLength / kolmogorovEta CL = CL.cutoffRatio := by
    unfold kolmogorovEta CascadeCutoffLedger.cutoffRatio
    field_simp [CL.hk_d.ne']
  exact ⟨h1, h1.trans CL.cutoffRatio_eq⟩

/-- Because the mesh speed is exactly one cell per tick (`u_η * τ_η = η`), the crossing tick count
`(L / u_η) / τ_η` equals `L / η` identically. -/
theorem kolmogorov_crossingTicks_eq_ratio (CL : CascadeCutoffLedger) :
    kolmogorovCrossingTicks CL = CL.integralLength / kolmogorovEta CL := by
  unfold kolmogorovCrossingTicks kolmogorovCrossingTime
  rw [div_div, (kolmogorov_mesh_speed_eq CL).1]

/-- Package `CL : CascadeCutoffLedger` as a `Turbulence.KolmogorovScaling` record. -/
def toKolmogorovScaling (CL : CascadeCutoffLedger) : Turbulence.KolmogorovScaling where
  L := CL.integralLength
  η := kolmogorovEta CL
  Re := CL.reynolds
  hL := CL.integralLength_pos
  hη := kolmogorovEta_pos CL
  hRe := CL.reynolds_pos
  k41_scale := (kolmogorov_scale_ratio_eq CL).2

/-- The Kolmogorov cell count `N = (L / η)^3` equals `Re ^ (9 / 4)` (and agrees with
`Turbulence.KolmogorovScaling.recordCells`). -/
theorem kolmogorov_cells_eq (CL : CascadeCutoffLedger) :
    kolmogorovCells CL = CL.reynolds ^ ((9 : ℝ) / 4) ∧
    kolmogorovCells CL = (toKolmogorovScaling CL).recordCells :=
  ⟨(toKolmogorovScaling CL).recordCells_eq_rpow, rfl⟩

/-- **Headline Turbulence Saturation Theorem (`turbulence_is_optimal_3space_cubic_layout`):**
From any `CascadeCutoffLedger` (zero K41 dimensional-analysis input), the induced Kolmogorov mesh
with `η = 1 / k_d`, spatial volume `N = (L / η)^3`, and crossing ticks `T = (L / u_η) / τ_η`:
1. propagates at exact unit mesh speed `u_η * τ_η = η` (one cell per tick),
2. has spatial volume `N = Re ^ (9 / 4)`,
3. has crossing ticks `T = L / η = Re ^ (3 / 4) = N ^ (1 / 3)`,
4. has total spacetime work `N * T = Re ^ 3`, and
5. **saturates** the `d = 3` packing law (`SaturatesPacking 3 (Re^3) N T`) with cubic work
   `W = Re^3` (`n = Re`).

**CONJECTURE (Physics identification, NOT proved here):** Reading `n = Re`, one large-eddy
crossing of 3-D turbulence has the optimal 3-space layout of a classical `Re × Re` matrix
multiply. The theorem below proves the exact mathematical saturation of the ledger's quantities;
the physical identification with matrix multiplication is a conjecture. -/
theorem turbulence_is_optimal_3space_cubic_layout (CL : CascadeCutoffLedger) :
    CL.u_d * CL.tau_d = kolmogorovEta CL ∧
    kolmogorovCells CL = CL.reynolds ^ ((9 : ℝ) / 4) ∧
    kolmogorovCrossingTicks CL = CL.integralLength / kolmogorovEta CL ∧
    kolmogorovCrossingTicks CL = CL.reynolds ^ ((3 : ℝ) / 4) ∧
    kolmogorovCrossingTicks CL = (kolmogorovCells CL) ^ ((1 : ℝ) / 3) ∧
    kolmogorovCells CL * kolmogorovCrossingTicks CL = CL.reynolds ^ (3 : ℝ) ∧
    SaturatesPacking 3 (CL.reynolds ^ (3 : ℝ)) (kolmogorovCells CL) (kolmogorovCrossingTicks CL) := by
  have hRe := CL.reynolds_pos
  have hspeed := (kolmogorov_mesh_speed_eq CL).1
  have hratio := (kolmogorov_scale_ratio_eq CL).2
  have hcells := (kolmogorov_cells_eq CL).1
  have hticks_ratio := kolmogorov_crossingTicks_eq_ratio CL
  have hticks_Re : kolmogorovCrossingTicks CL = CL.reynolds ^ ((3 : ℝ) / 4) :=
    hticks_ratio.trans hratio
  have hsat : SaturatesPacking 3 (CL.reynolds ^ (3 : ℝ))
      (kolmogorovCells CL) (kolmogorovCrossingTicks CL) :=
    (packing_cubic_work_d3 hRe (kolmogorovCells_pos CL) (kolmogorovCrossingTicks_pos CL)).2.2.mpr
      ⟨hcells, hticks_Re⟩
  exact ⟨hspeed, hcells, hticks_ratio, hticks_Re, hsat.2, hsat.1, hsat⟩

/-- **Single-Bath Landauer Version (Zero `eBit` Input, Zero K41 Input):**
any `BitPriceUniform.SingleBathCutoffCascade` with shell-independent excess dissipation
(`IsUniformExcessCutoff`, in particular any Landauer-efficient cascade `IsEfficientCutoffCascade`)
saturates the `d = 3` cubic packing law with `W = Re^3`. -/
theorem singleBath_turbulence_is_optimal_3space_cubic_layout
    {bath : Landauer.ThermalBath} (SC : SingleBathCutoffCascade bath)
    (hUnif : SC.IsUniformExcessCutoff) :
    let CL := SC.toCascadeCutoffLedger_of_uniformExcess hUnif
    SC.u_d * SC.tau_d = 1 / SC.k_d ∧
    kolmogorovCells CL = SC.reynolds ^ ((9 : ℝ) / 4) ∧
    kolmogorovCrossingTicks CL = SC.reynolds ^ ((3 : ℝ) / 4) ∧
    kolmogorovCrossingTicks CL = (kolmogorovCells CL) ^ ((1 : ℝ) / 3) ∧
    kolmogorovCells CL * kolmogorovCrossingTicks CL = SC.reynolds ^ (3 : ℝ) ∧
    SaturatesPacking 3 (SC.reynolds ^ (3 : ℝ)) (kolmogorovCells CL) (kolmogorovCrossingTicks CL) := by
  dsimp only
  have h := turbulence_is_optimal_3space_cubic_layout (SC.toCascadeCutoffLedger_of_uniformExcess hUnif)
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- Efficient-cascade corollary of `singleBath_turbulence_is_optimal_3space_cubic_layout`. -/
theorem efficient_singleBath_turbulence_saturates_packing
    {bath : Landauer.ThermalBath} (SC : SingleBathCutoffCascade bath)
    (hEff : SC.IsEfficientCutoffCascade) :
    let CL := SC.toCascadeCutoffLedger_of_uniformExcess (SC.isUniformExcessCutoff_of_efficient hEff)
    SaturatesPacking 3 (SC.reynolds ^ (3 : ℝ)) (kolmogorovCells CL) (kolmogorovCrossingTicks CL) :=
  (singleBath_turbulence_is_optimal_3space_cubic_layout SC
    (SC.isUniformExcessCutoff_of_efficient hEff)).2.2.2.2.2

end

end TurbulenceInstance

/-! ## Section 4: Intermittent Instance (`D ∈ (0, 3]` Saturates `D`-Dimensional Cubic Packing) -/

section IntermittentInstance

noncomputable section

/-- **Pure Real-Analysis Intermittent Packing Law (`D ∈ (0, 3]`):**
for `Re > 0` and active dimension `D ∈ (0, 3]`, the beta-model active cell count
`V = Re ^ (3 D / (1 + D))` and implied crossing time `T = Re ^ (3 / (1 + D))` satisfy:
1. `V = W ^ (D / (D + 1))` and `T = W ^ (1 / (D + 1))` with `W = Re^3`,
2. `SaturatesPacking D (Re^3) V T` (so `V * T = Re^3` and `T = V ^ (1 / D)`),
3. For `D < 3` and `Re > 1`, the crossing time is **strictly longer** (`Re^(3/4) < T`) and the
   active cell count is **strictly smaller** (`V < Re^(9/4)`) than in space-filling `D = 3`. -/
theorem intermittent_active_saturates_packing {Re D : ℝ}
    (hRe : 0 < Re) (hD : 0 < D) (_hD_le : D ≤ 3) :
    let W := Re ^ (3 : ℝ)
    let V := Re ^ ((3 * D) / (1 + D))
    let T := Re ^ ((3 : ℝ) / (1 + D))
    V = W ^ (D / (D + 1)) ∧
    T = W ^ (1 / (D + 1)) ∧
    SaturatesPacking D W V T ∧
    (D < 3 → 1 < Re → Re ^ ((3 : ℝ) / 4) < T ∧ V < Re ^ ((9 : ℝ) / 4)) := by
  dsimp only
  have hVpos : 0 < Re ^ ((3 * D) / (1 + D)) := Real.rpow_pos_of_pos hRe _
  have hTpos : 0 < Re ^ ((3 : ℝ) / (1 + D)) := Real.rpow_pos_of_pos hRe _
  have h1D : 0 < 1 + D := by linarith
  have hVeq : Re ^ ((3 * D) / (1 + D)) = (Re ^ (3 : ℝ)) ^ (D / (D + 1)) := by
    rw [← Real.rpow_mul hRe.le]
    congr 1
    field_simp [h1D.ne']
    ring
  have hTeq : Re ^ ((3 : ℝ) / (1 + D)) = (Re ^ (3 : ℝ)) ^ (1 / (D + 1)) := by
    rw [← Real.rpow_mul hRe.le]
    congr 1
    field_simp [h1D.ne']
    ring
  have hsat : SaturatesPacking D (Re ^ (3 : ℝ))
      (Re ^ ((3 * D) / (1 + D))) (Re ^ ((3 : ℝ) / (1 + D))) :=
    (packing_saturation_iff hD (Real.rpow_pos_of_pos hRe 3) hVpos hTpos).mpr ⟨hVeq, hTeq⟩
  refine ⟨hVeq, hTeq, hsat, fun hDlt3 hRe1 => ?_⟩
  have hTexp : (3 : ℝ) / 4 < (3 : ℝ) / (1 + D) := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) h1D]
    linarith
  have hVexp : (3 * D) / (1 + D) < (9 : ℝ) / 4 :=
    (RegistrationCount.active_exponent_vs_nine_fourths hD).2.1.mpr hDlt3
  exact ⟨Real.rpow_lt_rpow_of_exponent_lt hRe1 hTexp,
         Real.rpow_lt_rpow_of_exponent_lt hRe1 hVexp⟩

/-- Dissipation length scale `η_D := 1 / k_d` of an `ActiveCascadeCutoff`. -/
def activeEta (AC : ActiveCascadeCutoff) : ℝ :=
  1 / AC.k_d

theorem activeEta_pos (AC : ActiveCascadeCutoff) : 0 < activeEta AC :=
  div_pos one_pos AC.hk_d

/-- Active cell count `V_D := (L / η_D)^D = (k_d L)^D` of an `ActiveCascadeCutoff`. -/
def activeCells (AC : ActiveCascadeCutoff) : ℝ :=
  (AC.L / activeEta AC) ^ AC.D

/-- Crossing ticks `T_D := (L / u_d) / τ_d` of an `ActiveCascadeCutoff`. -/
def activeCrossingTicks (AC : ActiveCascadeCutoff) : ℝ :=
  (AC.L / AC.u_d) / AC.tau_d

/-- **Intermittent Cascade Saturation Theorem (on `RegistrationCount.ActiveCascadeCutoff`):**
for any active-set cascade `AC` of dimension `D ∈ (0, 3]`, the active-eddy mesh speed is still
exactly one cell per tick (`u_d * τ_d = η_D`), the active cell count is
`V_D = Re ^ (3 D / (1 + D)) = W ^ (D / (D + 1))`, the crossing tick count is
`T_D = L / η_D = Re ^ (3 / (1 + D)) = W ^ (1 / (D + 1))`, and `(V_D, T_D)` saturates the
`D`-dimensional packing law with `W = Re^3` — with strictly longer crossing time and strictly
fewer active cells whenever `D < 3` and `Re > 1`. -/
theorem intermittent_cascade_saturates_packing (AC : ActiveCascadeCutoff) :
    AC.u_d * AC.tau_d = activeEta AC ∧
    activeCells AC = AC.reynolds ^ ((3 * AC.D) / (1 + AC.D)) ∧
    activeCells AC = (AC.reynolds ^ (3 : ℝ)) ^ (AC.D / (AC.D + 1)) ∧
    activeCrossingTicks AC = AC.reynolds ^ ((3 : ℝ) / (1 + AC.D)) ∧
    activeCrossingTicks AC = (AC.reynolds ^ (3 : ℝ)) ^ (1 / (AC.D + 1)) ∧
    SaturatesPacking AC.D (AC.reynolds ^ (3 : ℝ)) (activeCells AC) (activeCrossingTicks AC) ∧
    (AC.D < 3 → 1 < AC.reynolds →
      AC.reynolds ^ ((3 : ℝ) / 4) < activeCrossingTicks AC ∧
      activeCells AC < AC.reynolds ^ ((9 : ℝ) / 4)) := by
  have hspeed : AC.u_d * AC.tau_d = activeEta AC := by
    unfold activeEta
    rw [AC.cutoff_quadratic_tau]
    field_simp [AC.hk_d.ne', AC.hu_d.ne']
  have hratio : AC.L / activeEta AC = AC.cutoffRatio := by
    unfold activeEta ActiveCascadeCutoff.cutoffRatio
    field_simp [AC.hk_d.ne']
  have hV : activeCells AC = AC.reynolds ^ ((3 * AC.D) / (1 + AC.D)) := by
    unfold activeCells
    rw [hratio, AC.activeCells_eq]
  have hT : activeCrossingTicks AC = AC.reynolds ^ ((3 : ℝ) / (1 + AC.D)) := by
    unfold activeCrossingTicks
    rw [div_div, hspeed, hratio, AC.cutoffRatio_eq]
  have hbase := intermittent_active_saturates_packing AC.reynolds_pos AC.hD AC.hD_le
  rw [← hV, ← hT] at hbase
  exact ⟨hspeed, hV, hbase.1, hT, hbase.2.1, hbase.2.2.1, hbase.2.2.2⟩

/-- **Link to `RegistrationCount.ActiveRegistrations`:**
for any unit-prefactor (`A.c = 1`) `ActiveRegistrations W C t Re D`, the pair
`(A.activeCoords, A.K_d)` saturates the `D`-dimensional packing law with `W = Re^3`, and its
active-cell count `A.activeCoords = (Re^3)^(D/(D+1))` bounds `regCount W C t` from below. -/
theorem activeRegistrations_saturates_packing
    {Omega O M : Type*} [Fintype M]
    {W : TimeFromReversibleWhole.ReversibleWhole Omega}
    {C : TimeFromReversibleWhole.FiniteCut Omega O M} {t : ℕ} {Re D : ℝ}
    (A : ActiveRegistrations W C t Re D) (hc1 : A.c = 1) :
    A.activeCoords = (Re ^ (3 : ℝ)) ^ (D / (D + 1)) ∧
    A.K_d = (Re ^ (3 : ℝ)) ^ (1 / (D + 1)) ∧
    SaturatesPacking D (Re ^ (3 : ℝ)) A.activeCoords A.K_d ∧
    (Re ^ (3 : ℝ)) ^ (D / (D + 1)) ≤ regCount W C t := by
  have hbase := intermittent_active_saturates_packing A.hRe A.hD A.hD_le
  have hV : A.activeCoords = Re ^ ((3 * D) / (1 + D)) := by
    rw [A.activeCoords_eq_reynolds, hc1, one_mul]
  have hT : A.K_d = Re ^ ((3 : ℝ) / (1 + D)) := A.cutoff_eq
  have hreg : Re ^ ((3 * D) / (1 + D)) ≤ regCount W C t := by
    have h := A.regCount_ge
    rwa [hc1, one_mul] at h
  rw [← hV, ← hT] at hbase
  refine ⟨hbase.1, hbase.2.1, hbase.2.2.1, ?_⟩
  rw [← hbase.1, hV]
  exact hreg

end

end IntermittentInstance

/-! ## Section 5: Countermodels (Nonlocal Graph, Non-Unit Mesh Speed, Fast Ring Schemes) -/

section Countermodels

noncomputable section

/-! ### Countermodel (5a): Nonlocal Communication (Complete Graph, No Light Cone: `T ≥ 1` Only) -/

/-- **Countermodel (5a-i) — Abstract Nonlocal Packing (`T ≥ 1` only, no light cone):**
dropping `V ^ (1 / d) ≤ T` and retaining only `W ≤ V * T` and `1 ≤ T`:
1. For any `d > 0` and `W > 1`, `(V, T) = (W, 1)` performs all work in `T = 1 < W ^ (1 / (d + 1))`,
   breaking the light-cone time lower bound.
2. For any `d > 0`, `W > 0`, and ANY prescribed volume `V₀ > 0` (arbitrarily small, even
   `V₀ < W ^ (d / (d + 1))`), choosing `T = max 1 (W / V₀)` satisfies `W ≤ V₀ * T` and `1 ≤ T`,
   showing there is NO volume lower bound beyond `V ≥ W / T`. -/
theorem countermodel_a_nonlocal_no_lightcone {d W : ℝ} (hd : 0 < d) (hW : 0 < W) :
    (1 < W →
      W ≤ W * (1 : ℝ) ∧ (1 : ℝ) ≤ 1 ∧ (1 : ℝ) < W ^ (1 / (d + 1))) ∧
    (∀ V₀ : ℝ, 0 < V₀ →
      let T := max (1 : ℝ) (W / V₀)
      1 ≤ T ∧ W ≤ V₀ * T) := by
  have hd1 : 0 < d + 1 := by linarith
  refine ⟨fun hW1 => ⟨by linarith, le_rfl, Real.one_lt_rpow hW1 (div_pos one_pos hd1)⟩,
    fun V₀ hV₀ => ?_⟩
  dsimp only
  refine ⟨le_max_left _ _, ?_⟩
  have hge : W / V₀ ≤ max (1 : ℝ) (W / V₀) := le_max_right _ _
  calc
    W = V₀ * (W / V₀) := by field_simp [hV₀.ne']
    _ ≤ V₀ * max (1 : ℝ) (W / V₀) := mul_le_mul_of_nonneg_left hge hV₀.le

/-- One-step complete-graph multiplication layer on `n^3` processors: every processor `(i, k, j)`
reads `A i k` and `B k j` directly (complete-graph nonlocal routing) and computes
`opMul (A i k) (B k j)` in `T = 1` multiplication step with `b = 1` multiplication per processor. -/
def completeGraphMulStep {n : ℕ} {α : Type*} (opMul : α → α → α)
    (A B : Matrix (Fin n) (Fin n) α) : Fin n × Fin n × Fin n → α :=
  fun x => opMul (A x.1 x.2.1) (B x.2.1 x.2.2)

/-- **Countermodel (5a-ii) — Concrete Complete-Graph Witness Violating Stout's `Ω(n^(3/4))` Bound:**
on a complete graph of `V = n^3` nodes with `b = 1` multiplication per node per step, all `n^3`
products are computed in `T = 1` step (exact `n^3 = 1 * V * 1`) and folded into `generalMatMulOpt`;
for every `n ≥ 10`, `T = 1` strictly violates Stout's 3-D light-cone floor
`(729 * 1)^(-1/4) * n^(3/4) ≤ T`. -/
theorem countermodel_a_complete_graph_beats_lightcone {n : ℕ} (hn : 10 ≤ n) :
    (∀ (α : Type) (opAdd opMul : α → α → α) (A B : Matrix (Fin n) (Fin n) α) (i j : Fin n),
      foldOpt opAdd (fun k => some (completeGraphMulStep opMul A B (i, k, j))) =
        generalMatMulOpt opAdd opMul A B i j) ∧
    Fintype.card (Fin n × Fin n × Fin n) = n ^ 3 ∧
    (1 : ℝ) < ((729 * (1 : ℝ)) ^ (-(1 : ℝ) / 4)) * (n : ℝ) ^ ((3 : ℝ) / 4) := by
  refine ⟨fun _ _ _ _ _ _ _ => rfl, ?_, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]; ring
  · have hnR : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h729 : (0 : ℝ) < 729 * 1 := by norm_num
    have hlt3 : (729 * 1 : ℝ) < (n : ℝ) ^ (3 : ℝ) := by
      have h10 : (729 : ℝ) < (10 : ℝ) ^ (3 : ℕ) := by norm_num
      have hmono : (10 : ℝ) ^ (3 : ℕ) ≤ (n : ℝ) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) hnR 3
      rw [show (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ (3 : ℕ) by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
      linarith
    have h4 := Real.rpow_lt_rpow h729.le hlt3 (by norm_num : (0 : ℝ) < 1 / 4)
    have hmul := mul_lt_mul_of_pos_left h4
      (Real.rpow_pos_of_pos h729 (-(1 : ℝ) / 4))
    have hlhs : ((729 * 1 : ℝ) ^ (-(1 : ℝ) / 4)) * ((729 * 1 : ℝ) ^ ((1 : ℝ) / 4)) = 1 := by
      rw [← Real.rpow_add h729]
      norm_num
    have hrhs : ((n : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 4) = (n : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ n)]
      norm_num
    rw [hlhs, hrhs] at hmul
    exact hmul

/-! ### Countermodel (5b): Non-Unit Mesh Speed (`u_η * τ_η = s * η`, `s ≠ 1`) -/

/-- **Countermodel (5b-i) — Rescaling the Turbulence Mesh Speed Breaks Saturation Unless `s = 1`:**
if the Kolmogorov crossing speed is `u_s = s * CL.u_d` with `s > 0`, so `u_s * τ_d = s * η` (`s`
cells per tick instead of `1` cell per tick), then:
1. Crossing ticks rescale by `1 / s`: `T_s = (L / u_s) / τ_d = Re ^ (3 / 4) / s`;
2. Spacetime cell-ticks rescale by `1 / s`: `N * T_s = Re ^ 3 / s`;
3. `T_s = N ^ (1 / 3) ↔ s = 1`;
4. `N * T_s = Re ^ 3 ↔ s = 1`;
5. `SaturatesPacking 3 (Re^3) N T_s ↔ s = 1`. -/
theorem countermodel_b_rescaled_mesh_speed (CL : CascadeCutoffLedger) {s : ℝ} (hs : 0 < s) :
    let u_s := s * CL.u_d
    let T_s := (CL.integralLength / u_s) / CL.tau_d
    let N := kolmogorovCells CL
    u_s * CL.tau_d = s * kolmogorovEta CL ∧
    T_s = kolmogorovCrossingTicks CL / s ∧
    T_s = CL.reynolds ^ ((3 : ℝ) / 4) / s ∧
    N * T_s = CL.reynolds ^ (3 : ℝ) / s ∧
    (T_s = N ^ ((1 : ℝ) / 3) ↔ s = 1) ∧
    (N * T_s = CL.reynolds ^ (3 : ℝ) ↔ s = 1) ∧
    (SaturatesPacking 3 (CL.reynolds ^ (3 : ℝ)) N T_s ↔ s = 1) := by
  dsimp only
  have hRe := CL.reynolds_pos
  have hbase := turbulence_is_optimal_3space_cubic_layout CL
  have hspeed : s * CL.u_d * CL.tau_d = s * kolmogorovEta CL := by
    rw [mul_assoc, hbase.1]
  have hTs_eq : CL.integralLength / (s * CL.u_d) / CL.tau_d = kolmogorovCrossingTicks CL / s := by
    unfold kolmogorovCrossingTicks kolmogorovCrossingTime
    field_simp [hs.ne', CL.hu_d.ne', CL.htau_d.ne']
  have hTs_Re : CL.integralLength / (s * CL.u_d) / CL.tau_d = CL.reynolds ^ ((3 : ℝ) / 4) / s := by
    rw [hTs_eq, hbase.2.2.2.1]
  have hwork : kolmogorovCells CL * (CL.integralLength / (s * CL.u_d) / CL.tau_d) =
      CL.reynolds ^ (3 : ℝ) / s := by
    rw [hTs_eq, ← mul_div_assoc, hbase.2.2.2.2.2.1]
  have hN13_pos : 0 < (kolmogorovCells CL) ^ ((1 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (kolmogorovCells_pos CL) _
  have hW_pos : 0 < CL.reynolds ^ (3 : ℝ) := Real.rpow_pos_of_pos hRe 3
  have hcross_iff :
      CL.integralLength / (s * CL.u_d) / CL.tau_d = (kolmogorovCells CL) ^ ((1 : ℝ) / 3) ↔
        s = 1 := by
    rw [hTs_eq, hbase.2.2.2.2.1]
    constructor
    · intro h
      have h1 : (kolmogorovCells CL) ^ ((1 : ℝ) / 3) =
          (kolmogorovCells CL) ^ ((1 : ℝ) / 3) * s := (div_eq_iff hs.ne').mp h
      have h2 : (kolmogorovCells CL) ^ ((1 : ℝ) / 3) * 1 =
          (kolmogorovCells CL) ^ ((1 : ℝ) / 3) * s := by linarith
      exact (mul_left_cancel₀ hN13_pos.ne' h2).symm
    · rintro rfl; simp
  have hwork_iff :
      kolmogorovCells CL * (CL.integralLength / (s * CL.u_d) / CL.tau_d) = CL.reynolds ^ (3 : ℝ) ↔
        s = 1 := by
    rw [hwork]
    constructor
    · intro h
      have h1 : CL.reynolds ^ (3 : ℝ) = CL.reynolds ^ (3 : ℝ) * s := (div_eq_iff hs.ne').mp h
      have h2 : CL.reynolds ^ (3 : ℝ) * 1 = CL.reynolds ^ (3 : ℝ) * s := by linarith
      exact (mul_left_cancel₀ hW_pos.ne' h2).symm
    · rintro rfl; simp
  have hsat_iff :
      SaturatesPacking 3 (CL.reynolds ^ (3 : ℝ)) (kolmogorovCells CL)
        (CL.integralLength / (s * CL.u_d) / CL.tau_d) ↔ s = 1 := by
    unfold SaturatesPacking
    rw [hwork_iff, hcross_iff, and_self]
  exact ⟨hspeed, hTs_eq, hTs_Re, hwork, hcross_iff, hwork_iff, hsat_iff⟩

/-- **Countermodel (5b-ii) — General `s`-Speed Packing Law:**
if signals move at speed `s > 0` cells per tick (`V ^ (1 / d) ≤ s * T`) with work `W ≤ V * T`,
then `T ≥ (W / s^d) ^ (1 / (d + 1))`, with equality attained at
`V_s = (s * W) ^ (d / (d + 1))` and `T_s = (W / s^d) ^ (1 / (d + 1))`, which coincides with the
unit-speed optimal point `(W ^ (d / (d + 1)), W ^ (1 / (d + 1)))` **if and only if** `s = 1`. -/
theorem countermodel_b_rescaled_packing_law {d W s V T : ℝ}
    (hd : 0 < d) (hW : 0 < W) (hs : 0 < s) (hV : 0 < V) (hT : 0 < T) :
    (W ≤ V * T → V ^ (1 / d) ≤ s * T → (W / s ^ d) ^ (1 / (d + 1)) ≤ T) ∧
    (let V_s := (s * W) ^ (d / (d + 1))
     let T_s := (W / s ^ d) ^ (1 / (d + 1))
     V_s * T_s = W ∧
     s * T_s = V_s ^ (1 / d) ∧
     ((V_s = W ^ (d / (d + 1)) ∧ T_s = W ^ (1 / (d + 1))) ↔ s = 1)) := by
  have hd1 : 0 < d + 1 := by linarith
  have hsd : 0 < s ^ d := Real.rpow_pos_of_pos hs d
  constructor
  · intro hwork hcone
    have hpack := packing_time_lower_bound hd (mul_pos hs hW) hV (mul_pos hs hT)
      (by nlinarith) hcone
    have hdiv : (s * W) ^ (1 / (d + 1)) / s = (W / s ^ d) ^ (1 / (d + 1)) := by
      have hs_eq : s = (s ^ (d + 1)) ^ (1 / (d + 1)) := by
        rw [← Real.rpow_mul hs.le, mul_one_div_cancel hd1.ne', Real.rpow_one]
      conv_lhs => arg 2; rw [hs_eq]
      rw [← Real.div_rpow (mul_pos hs hW).le (Real.rpow_pos_of_pos hs _).le]
      congr 1
      rw [Real.rpow_add hs d 1, Real.rpow_one]
      field_simp [hs.ne', hsd.ne']
    rw [← hdiv, div_le_iff₀ hs]
    linarith
  · dsimp only
    have hsW : 0 < s * W := mul_pos hs hW
    have hWsd : 0 < W / s ^ d := div_pos hW hsd
    have hprod : (s * W) ^ (d / (d + 1)) * (W / s ^ d) ^ (1 / (d + 1)) = W := by
      rw [Real.mul_rpow hs.le hW.le, Real.div_rpow hW.le hsd.le, ← Real.rpow_mul hs.le]
      have hsd_eq : s ^ (d * (1 / (d + 1))) = s ^ (d / (d + 1)) := by
        congr 1; ring
      rw [hsd_eq]
      have hs_ne : s ^ (d / (d + 1)) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
      have hWsum : W ^ (d / (d + 1)) * W ^ (1 / (d + 1)) = W := by
        rw [← Real.rpow_add hW]
        have hsum : d / (d + 1) + 1 / (d + 1) = 1 := by field_simp [hd1.ne']
        rw [hsum, Real.rpow_one]
      calc
        s ^ (d / (d + 1)) * W ^ (d / (d + 1)) * (W ^ (1 / (d + 1)) / s ^ (d / (d + 1)))
            = (s ^ (d / (d + 1)) / s ^ (d / (d + 1))) *
                (W ^ (d / (d + 1)) * W ^ (1 / (d + 1))) := by ring
        _ = 1 * W := by rw [div_self hs_ne, hWsum]
        _ = W := one_mul W
    have hcone : s * (W / s ^ d) ^ (1 / (d + 1)) = ((s * W) ^ (d / (d + 1))) ^ (1 / d) := by
      rw [← Real.rpow_mul hsW.le]
      have hexp : (d / (d + 1)) * (1 / d) = 1 / (d + 1) := by field_simp [hd.ne', hd1.ne']
      rw [hexp, Real.mul_rpow hs.le hW.le, Real.div_rpow hW.le hsd.le, ← Real.rpow_mul hs.le]
      have hscomb : s / s ^ (d * (1 / (d + 1))) = s ^ (1 / (d + 1)) := by
        conv_lhs => arg 1; rw [← Real.rpow_one s]
        rw [← Real.rpow_sub hs]
        congr 1
        field_simp [hd1.ne']
        ring
      calc
        s * (W ^ (1 / (d + 1)) / s ^ (d * (1 / (d + 1))))
            = (s / s ^ (d * (1 / (d + 1)))) * W ^ (1 / (d + 1)) := by ring
        _ = s ^ (1 / (d + 1)) * W ^ (1 / (d + 1)) := by rw [hscomb]
    refine ⟨hprod, hcone, ?_⟩
    constructor
    · rintro ⟨hVeq, _⟩
      rw [Real.mul_rpow hs.le hW.le] at hVeq
      have hWpow : 0 < W ^ (d / (d + 1)) := Real.rpow_pos_of_pos hW _
      have hs1 : s ^ (d / (d + 1)) = 1 := by
        have : s ^ (d / (d + 1)) * W ^ (d / (d + 1)) = 1 * W ^ (d / (d + 1)) := by
          simpa [one_mul] using hVeq
        exact mul_right_cancel₀ hWpow.ne' this
      have hpow := congrArg (fun x : ℝ => x ^ ((d + 1) / d)) hs1
      rw [← Real.rpow_mul hs.le, Real.one_rpow] at hpow
      have hcancel : (d / (d + 1)) * ((d + 1) / d) = 1 := by field_simp [hd.ne', hd1.ne']
      rwa [hcancel, Real.rpow_one] at hpow
    · rintro rfl
      simp [Real.one_rpow]

/-! ### Countermodel (5c): Fast Ring Schemes (Cancellation Allowed) Are Outside Section 1 -/

/-- Explicit Strassen `2 × 2` ring matrix multiplication using only **7** ring multiplications
(requiring subtraction/cancellation and distributivity, which are absent from the polymorphic
black-box `(⊕, ⊗)` model `AlgebraicMesh3D` of Section 1). -/
def strassenMul {α : Type*} [Ring α] (A B : Matrix (Fin 2) (Fin 2) α) :
    Matrix (Fin 2) (Fin 2) α :=
  let a := A 0 0; let b := A 0 1; let c := A 1 0; let d := A 1 1
  let e := B 0 0; let f := B 0 1; let g := B 1 0; let h := B 1 1
  let m1 := (a + d) * (e + h)
  let m2 := (c + d) * e
  let m3 := a * (f - h)
  let m4 := d * (g - e)
  let m5 := (a + b) * h
  let m6 := (c - a) * (e + f)
  let m7 := (b - d) * (g + h)
  ![![m1 + m4 - m5 + m7, m3 + m5],
    ![m2 + m4, m1 - m2 + m3 + m6]]

/-- Strassen's 7-multiplication formula computes exact `2 × 2` matrix multiplication over ANY ring
`[Ring α]` (noncommutative rings included!). -/
theorem strassenMul_eq_mul {α : Type*} [Ring α] (A B : Matrix (Fin 2) (Fin 2) α) :
    strassenMul A B = A * B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [strassenMul, Matrix.mul_apply, Fin.sum_univ_two, mul_add, add_mul, mul_sub, sub_mul] <;>
    abel

/-- **Countermodel (5c-i) — Cancellation Escapes Stout's Polymorphic No-Cancellation Bound:**
Stout's lower bound `n^3 ≤ T * V * b` in Section 1 requires polymorphic black-box `(⊕, ⊗)`
correctness (no subtraction, no distributivity, no cancellation). Over any `[Ring α]`, Strassen's
scheme computes `2 × 2` matrix multiplication identically with `7` multiplications (`V = 1`, `b = 1`,
`T = 7`), strictly violating `2^3 ≤ 7 * 1 * 1`. -/
theorem countermodel_c_ring_strassen_beats_cubic_bound :
    (∀ (α : Type*) [Ring α] (A B : Matrix (Fin 2) (Fin 2) α), strassenMul A B = A * B) ∧
    7 < 2 ^ 3 ∧
    ¬ (2 ^ 3 ≤ 7 * 1 * 1) := by
  exact ⟨fun _ _ A B => strassenMul_eq_mul A B, by norm_num, by norm_num⟩

/-- **Countermodel (5c-ii) — Why Fast `ω`-Type Schemes Need `W = n^ω` (and Do Not Give `9/4` at `d = 3`):**
For any fast matrix-multiplication exponent `ω ∈ [2, 3)` and `n > 1`:
1. The `d = 3` packing law with work `W = n^ω` is saturated at `V = n ^ (3 * ω / 4)` and
   `T = n ^ (ω / 4)`, strictly beating both classical volume (`n^(3ω/4) < n^(9/4)`) and classical
   time (`n^(ω/4) < n^(3/4)`).
2. In particular, at `ω = 9 / 4` (ring bilinear rank exponent), `d = 3` work-volume packing yields
   volume exponent `27 / 16 < 9 / 4` and time exponent `9 / 16 < 2 / 3 < 3 / 4` — confirming that
   Stout's `9 / 4` is the `ω = 3` cubic-work packing exponent, distinct from `ω = 9 / 4`. -/
theorem countermodel_c_fast_omega_packing {ω n : ℝ}
    (_hω2 : 2 ≤ ω) (hω3 : ω < 3) (hn : 1 < n) :
    let V := n ^ ((3 * ω) / 4)
    let T := n ^ (ω / 4)
    SaturatesPacking 3 (n ^ ω) V T ∧
    V < n ^ ((9 : ℝ) / 4) ∧
    T < n ^ ((3 : ℝ) / 4) ∧
    (((9 : ℝ) / 4) * 3 / (3 + 1) = (27 : ℝ) / 16 ∧
     ((27 : ℝ) / 16 < (9 : ℝ) / 4) ∧
     (((9 : ℝ) / 4) / (3 + 1) = (9 : ℝ) / 16) ∧
     ((9 : ℝ) / 16 < (2 : ℝ) / 3)) := by
  dsimp only
  have hn0 : 0 < n := by linarith
  have hVpos : 0 < n ^ ((3 * ω) / 4) := Real.rpow_pos_of_pos hn0 _
  have hTpos : 0 < n ^ (ω / 4) := Real.rpow_pos_of_pos hn0 _
  have hsat : SaturatesPacking 3 (n ^ ω) (n ^ ((3 * ω) / 4)) (n ^ (ω / 4)) := by
    have h := (packing_omega_work (d := 3) (n := n) (ω := ω) (by norm_num) hn0 hVpos hTpos).2.2
    refine h.mpr ⟨?_, ?_⟩
    · congr 1; ring
    · congr 1; ring
  have hVlt : n ^ ((3 * ω) / 4) < n ^ ((9 : ℝ) / 4) :=
    Real.rpow_lt_rpow_of_exponent_lt hn (by linarith)
  have hTlt : n ^ (ω / 4) < n ^ ((3 : ℝ) / 4) :=
    Real.rpow_lt_rpow_of_exponent_lt hn (by linarith)
  refine ⟨hsat, hVlt, hTlt, ?_, ?_, ?_, ?_⟩ <;> norm_num

end

end Countermodels

end Unification.MeshBridge

-- Verify standard axioms only ([propext, Classical.choice, Quot.sound]) on every theorem.
#print axioms Unification.MeshBridge.card_coord3D
#print axioms Unification.MeshBridge.dist3D_self
#print axioms Unification.MeshBridge.dist3D_comm
#print axioms Unification.MeshBridge.dist3D_triangle
#print axioms Unification.MeshBridge.dist3D_of_neighbor3D
#print axioms Unification.MeshBridge.card_ball3D_le
#print axioms Unification.MeshBridge.Mesh3D.step_apply
#print axioms Unification.MeshBridge.Mesh3D.run_eq_runSteps
#print axioms Unification.MeshBridge.Mesh3D.runSteps_zero
#print axioms Unification.MeshBridge.Mesh3D.runSteps_succ
#print axioms Unification.MeshBridge.mesh3D_lightCone
#print axioms Unification.MeshBridge.evalSrc_none
#print axioms Unification.MeshBridge.evalSrc_self
#print axioms Unification.MeshBridge.evalSrc_nbr
#print axioms Unification.MeshBridge.evalAlgOp_load
#print axioms Unification.MeshBridge.evalAlgOp_add
#print axioms Unification.MeshBridge.evalAlgOp_mul
#print axioms Unification.MeshBridge.AlgOp.isMul_mul
#print axioms Unification.MeshBridge.AlgebraicMesh3D.steps_toMesh3D
#print axioms Unification.MeshBridge.AlgebraicMesh3D.trans_toMesh3D
#print axioms Unification.MeshBridge.foldOpt_succ
#print axioms Unification.MeshBridge.foldOpt_one
#print axioms Unification.MeshBridge.foldOpt_eq_some_of_pos
#print axioms Unification.MeshBridge.generalMatMulOpt_eq_some_generalMatMul
#print axioms Unification.MeshBridge.generalMatMulOpt_eq_matrix_mul
#print axioms Unification.MeshBridge.isSingleCopyInit_initAlgMat
#print axioms Unification.MeshBridge.generalMatMul_linear_speedup_lower_bound_3D
#print axioms Unification.MeshBridge.generalMatMul_universal_lower_bound_3D
#print axioms Unification.MeshBridge.generalMatMul_universal_lower_bound_3D_rpow
#print axioms Unification.MeshBridge.classical_matmul_3D_mesh_lower_bounds
#print axioms Unification.MeshBridge.SaturatesPacking.toSatisfiesPacking
#print axioms Unification.MeshBridge.packing_time_lower_bound
#print axioms Unification.MeshBridge.packing_volume_lower_bound_of_crossing_le
#print axioms Unification.MeshBridge.packing_volume_lower_bound_of_optimal_time
#print axioms Unification.MeshBridge.packing_lower_bounds_of_exact_crossing
#print axioms Unification.MeshBridge.packing_optimal_time_unique
#print axioms Unification.MeshBridge.packing_saturation_iff
#print axioms Unification.MeshBridge.packing_saturation_attained
#print axioms Unification.MeshBridge.packing_serial_counterexample_without_time_optimality
#print axioms Unification.MeshBridge.packing_cubic_work
#print axioms Unification.MeshBridge.packing_cubic_work_d3
#print axioms Unification.MeshBridge.packing_omega_work
#print axioms Unification.MeshBridge.omega_packing_exp_d3_eq_nine_fourths_iff
#print axioms Unification.MeshBridge.cellExp_eq_cubic_packing_exp_iff
#print axioms Unification.MeshBridge.kolmogorovEta_pos
#print axioms Unification.MeshBridge.kolmogorovCells_pos
#print axioms Unification.MeshBridge.kolmogorovCrossingTicks_pos
#print axioms Unification.MeshBridge.kolmogorov_mesh_speed_eq
#print axioms Unification.MeshBridge.kolmogorov_scale_ratio_eq
#print axioms Unification.MeshBridge.kolmogorov_crossingTicks_eq_ratio
#print axioms Unification.MeshBridge.kolmogorov_cells_eq
#print axioms Unification.MeshBridge.turbulence_is_optimal_3space_cubic_layout
#print axioms Unification.MeshBridge.singleBath_turbulence_is_optimal_3space_cubic_layout
#print axioms Unification.MeshBridge.efficient_singleBath_turbulence_saturates_packing
#print axioms Unification.MeshBridge.intermittent_active_saturates_packing
#print axioms Unification.MeshBridge.activeEta_pos
#print axioms Unification.MeshBridge.intermittent_cascade_saturates_packing
#print axioms Unification.MeshBridge.activeRegistrations_saturates_packing
#print axioms Unification.MeshBridge.countermodel_a_nonlocal_no_lightcone
#print axioms Unification.MeshBridge.countermodel_a_complete_graph_beats_lightcone
#print axioms Unification.MeshBridge.countermodel_b_rescaled_mesh_speed
#print axioms Unification.MeshBridge.countermodel_b_rescaled_packing_law
#print axioms Unification.MeshBridge.strassenMul_eq_mul
#print axioms Unification.MeshBridge.countermodel_c_ring_strassen_beats_cubic_bound
#print axioms Unification.MeshBridge.countermodel_c_fast_omega_packing
