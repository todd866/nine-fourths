import Unification.StatAudit.Basic
import Unification.CellBio.Networks.Circulation

/-!
# Stationary snapshot versus cycle current (snapshot blind spot)

A one-time stationary distribution on a finite state space cannot distinguish a
detailed-balanced (zero-current) process from a driven cycle with the same stationary
occupancy, nor can it distinguish a driven cycle from its time reversal. Reuses the
three-state driven cycle `Unification.CellBio.Networks.triangle` and its time reversal
`Unification.CellBio.Networks.timeReverse` from `Circulation.lean`.
-/

noncomputable section
namespace Unification.StatAudit

open Unification.CellBio.Motors.KineticCycle
open Unification.CellBio.Networks

/-- A finite reversible jump process together with a strictly positive stationary distribution. -/
structure StationarySystem (S : Type*) [Fintype S] [DecidableEq S] where
  /-- Kinetic transition-rate diagram on `S`. -/
  diagram : MotorStateDiagram S
  /-- Stationary state distribution. -/
  dist : S → ℝ
  /-- Certificate that `dist` is a positive steady state of `diagram`. -/
  steady : diagram.IsSteadyState dist

/-- Statistic: the one-time stationary distribution (cross-sectional snapshot). -/
def snapshotDist {S : Type*} [Fintype S] [DecidableEq S] (s : StationarySystem S) : S → ℝ :=
  s.dist

/-- Net stationary probability current summed around the directed 3-cycle `0 → 1 → 2 → 0`. -/
def cycleCurrent (s : StationarySystem (Fin 3)) : ℝ :=
  s.diagram.edgeFlux s.dist 0 1 + s.diagram.edgeFlux s.dist 1 2 + s.diagram.edgeFlux s.dist 2 0

/-- Property: the stationary current around the directed 3-cycle is zero. -/
def ZeroCycleCurrent (s : StationarySystem (Fin 3)) : Prop :=
  cycleCurrent s = 0

/-- Property: every edge carries zero net stationary current (detailed balance). -/
def HasZeroEdgeCurrent {S : Type*} [Fintype S] [DecidableEq S] (s : StationarySystem S) : Prop :=
  ∀ i j : S, s.diagram.edgeFlux s.dist i j = 0

/-- Property: the stationary current around the directed 3-cycle is strictly positive. -/
def PositiveCycleCurrent (s : StationarySystem (Fin 3)) : Prop :=
  0 < cycleCurrent s

/-- Symmetric three-state ring with equal unit rates between every pair of distinct states. -/
def balancedTriangle : MotorStateDiagram (Fin 3) where
  rate i j := if i = j then 0 else 1
  rate_nonneg i j := by split_ifs <;> norm_num
  rate_diag i := by simp
  reversible i j := by
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij, Ne.symm hij]

theorem balancedTriangle_edgeFlux (c : ℝ) (i j : Fin 3) :
    balancedTriangle.edgeFlux (fun _ => c) i j = 0 := by
  unfold MotorStateDiagram.edgeFlux balancedTriangle
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, Ne.symm hij]

theorem balancedTriangle_stationary :
    balancedTriangle.IsSteadyState (fun _ => 1 / 3) := by
  refine ⟨fun _ => by norm_num, by norm_num [Fin.sum_univ_three], fun i => ?_⟩
  simp [balancedTriangle_edgeFlux]

/-- Witness A (equilibrium): symmetric three-state ring with uniform occupancy and zero current. -/
def balancedSystem : StationarySystem (Fin 3) where
  diagram := balancedTriangle
  dist := fun _ => 1 / 3
  steady := balancedTriangle_stationary

/-- Witness B (driven clockwise cycle): `Unification.CellBio.Networks.triangle` with the same
uniform stationary occupancy `1 / 3`. -/
def forwardSystem : StationarySystem (Fin 3) where
  diagram := triangle
  dist := fun _ => 1 / 3
  steady := triangle_stationary

/-- Witness C (driven counterclockwise cycle): time reversal of `triangle`, with the same
uniform stationary occupancy `1 / 3`. -/
def reversedSystem : StationarySystem (Fin 3) where
  diagram := timeReverse triangle triangle_stationary
  dist := fun _ => 1 / 3
  steady := reverse_stationary triangle triangle_stationary

theorem balancedSystem_cycleCurrent : cycleCurrent balancedSystem = 0 := by
  simp [cycleCurrent, balancedSystem, balancedTriangle_edgeFlux]

theorem forwardSystem_edgeFlux_12 :
    triangle.edgeFlux (fun _ => 1 / 3) 1 2 = 1 / 3 := by
  have hf : (2 : Fin 3) = (1 : Fin 3) + 1 := by decide
  norm_num [MotorStateDiagram.edgeFlux, triangle, hf]

theorem forwardSystem_edgeFlux_20 :
    triangle.edgeFlux (fun _ => 1 / 3) 2 0 = 1 / 3 := by
  have hf : (0 : Fin 3) = (2 : Fin 3) + 1 := by decide
  norm_num [MotorStateDiagram.edgeFlux, triangle, hf]

theorem forwardSystem_cycleCurrent : cycleCurrent forwardSystem = 1 := by
  unfold cycleCurrent forwardSystem
  dsimp only
  rw [triangle_current, forwardSystem_edgeFlux_12, forwardSystem_edgeFlux_20]
  norm_num

theorem reversedSystem_cycleCurrent : cycleCurrent reversedSystem = -1 := by
  unfold cycleCurrent reversedSystem
  dsimp only
  rw [reverse_current, reverse_current, reverse_current,
      triangle_current, forwardSystem_edgeFlux_12, forwardSystem_edgeFlux_20]
  norm_num

/-- Blind spot: the stationary distribution cannot decide whether the stationary current
around a cycle is zero. -/
theorem snapshot_zeroCurrent_blindSpot :
    BlindSpot (snapshotDist (S := Fin 3)) ZeroCycleCurrent :=
  BlindSpot.ofPair
    balancedSystem
    forwardSystem
    rfl
    balancedSystem_cycleCurrent
    (by
      unfold ZeroCycleCurrent
      rw [forwardSystem_cycleCurrent]
      norm_num)

/-- Corollary: no function of the stationary distribution decides whether cycle current is zero. -/
theorem snapshot_zeroCurrent_not_decidable :
    ¬ ∃ g : (Fin 3 → ℝ) → Prop, ∀ s : StationarySystem (Fin 3),
      g (snapshotDist s) ↔ ZeroCycleCurrent s :=
  snapshot_zeroCurrent_blindSpot.not_decidable_by_stat

/-- Blind spot: the stationary distribution cannot decide detailed balance (zero current on
every edge). -/
theorem snapshot_detailedBalance_blindSpot :
    BlindSpot (snapshotDist (S := Fin 3)) (HasZeroEdgeCurrent (S := Fin 3)) :=
  BlindSpot.ofPair
    balancedSystem
    forwardSystem
    rfl
    (fun i j => balancedTriangle_edgeFlux (1 / 3) i j)
    (fun h => by
      have h01 := h 0 1
      dsimp [forwardSystem] at h01
      rw [triangle_current] at h01
      norm_num at h01)

/-- Corollary: no function of the stationary distribution decides detailed balance. -/
theorem snapshot_detailedBalance_not_decidable :
    ¬ ∃ g : (Fin 3 → ℝ) → Prop, ∀ s : StationarySystem (Fin 3),
      g (snapshotDist s) ↔ HasZeroEdgeCurrent s :=
  snapshot_detailedBalance_blindSpot.not_decidable_by_stat

/-- Blind spot: the stationary distribution cannot decide the direction of a nonzero
stationary cycle current (`triangle` versus its time reversal). -/
theorem snapshot_direction_blindSpot :
    BlindSpot (snapshotDist (S := Fin 3)) PositiveCycleCurrent :=
  BlindSpot.ofPair
    forwardSystem
    reversedSystem
    rfl
    (by
      unfold PositiveCycleCurrent
      rw [forwardSystem_cycleCurrent]
      norm_num)
    (by
      unfold PositiveCycleCurrent
      rw [reversedSystem_cycleCurrent]
      norm_num)

/-- Corollary: no function of the stationary distribution decides the sign of cycle current. -/
theorem snapshot_direction_not_decidable :
    ¬ ∃ g : (Fin 3 → ℝ) → Prop, ∀ s : StationarySystem (Fin 3),
      g (snapshotDist s) ↔ PositiveCycleCurrent s :=
  snapshot_direction_blindSpot.not_decidable_by_stat

end Unification.StatAudit
end
