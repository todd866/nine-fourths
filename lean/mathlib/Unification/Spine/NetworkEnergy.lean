import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

/-!
# Weighted network energy

The same symmetric network and Green identity support resistance
and oscillator comparisons. The original namespace is retained.
-/
namespace Unification.ResistanceWhole

open Finset
noncomputable section

/-- A finite undirected electrical network with symmetric nonnegative edge conductances `cond u v`. -/
structure ElectricNetwork (V : Type*) [Fintype V] [DecidableEq V] where
  /-- Edge conductance `c(u, v) = c(v, u) ≥ 0` (`0` means no edge). -/
  cond : V → V → ℝ
  /-- Undirected symmetry. -/
  cond_symm : ∀ u v, cond u v = cond v u
  /-- Nonnegativity of conductances. -/
  cond_nonneg : ∀ u v, 0 ≤ cond u v
  /-- No self-loops. -/
  cond_self : ∀ v, cond v v = 0

namespace ElectricNetwork

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Graph Laplacian `(L f)(u) = ∑_v c(u, v) (f u - f v)`. -/
def laplacian (N : ElectricNetwork V) (f : V → ℝ) (u : V) : ℝ :=
  ∑ v : V, N.cond u v * (f u - f v)

/-- Symmetric Dirichlet bilinear form `(1/2) ∑_{u, v} c(u, v) (f u - f v) (g u - g v)`. -/
def dirichletForm (N : ElectricNetwork V) (f g : V → ℝ) : ℝ :=
  (1 / 2) * ∑ u : V, ∑ v : V, N.cond u v * (f u - f v) * (g u - g v)

/-- Dirichlet energy `E(f) = (1/2) ∑_{u, v} c(u, v) (f u - f v)²`. -/
def dirichletEnergy (N : ElectricNetwork V) (f : V → ℝ) : ℝ :=
  (1 / 2) * ∑ u : V, ∑ v : V, N.cond u v * (f u - f v) ^ 2

/-- Dirichlet energy equals the diagonal of the Dirichlet bilinear form. -/
theorem dirichletEnergy_eq_dirichletForm (N : ElectricNetwork V) (f : V → ℝ) :
    N.dirichletEnergy f = N.dirichletForm f f := by
  unfold dirichletEnergy dirichletForm
  congr 1
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  ring

/-- Dirichlet energy is always nonnegative. -/
theorem dirichletEnergy_nonneg (N : ElectricNetwork V) (f : V → ℝ) :
    0 ≤ N.dirichletEnergy f := by
  unfold dirichletEnergy
  refine mul_nonneg (by norm_num) ?_
  exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
    mul_nonneg (N.cond_nonneg u v) (sq_nonneg _)

/-- **Discrete Green's first identity (summation by parts on any finite electrical network):**
`∑_u f(u) (L g)(u) = (1/2) ∑_{u, v} c(u, v) (f u - f v) (g u - g v)`. -/
theorem green_first_identity (N : ElectricNetwork V) (f g : V → ℝ) :
    (∑ u : V, f u * N.laplacian g u) = N.dirichletForm f g := by
  unfold laplacian dirichletForm
  have h1 : (∑ u : V, f u * ∑ v : V, N.cond u v * (g u - g v)) =
      ∑ u : V, ∑ v : V, N.cond u v * f u * (g u - g v) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  have h2 : (∑ u : V, ∑ v : V, N.cond u v * f u * (g u - g v)) =
      ∑ u : V, ∑ v : V, -(N.cond u v * f v * (g u - g v)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [N.cond_symm v u]; ring
  have hdouble :
      2 * (∑ u : V, ∑ v : V, N.cond u v * f u * (g u - g v)) =
        ∑ u : V, ∑ v : V, N.cond u v * (f u - f v) * (g u - g v) := by
    calc
      2 * (∑ u : V, ∑ v : V, N.cond u v * f u * (g u - g v))
          = (∑ u : V, ∑ v : V, N.cond u v * f u * (g u - g v)) +
            (∑ u : V, ∑ v : V, -(N.cond u v * f v * (g u - g v))) := by
              conv_lhs => rw [two_mul]
              rw [← h2]
      _ = ∑ u : V, ∑ v : V, (N.cond u v * f u * (g u - g v) + -(N.cond u v * f v * (g u - g v))) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [← Finset.sum_add_distrib]
      _ = ∑ u : V, ∑ v : V, N.cond u v * (f u - f v) * (g u - g v) := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  rw [h1, ← hdouble]
  ring

/-- Quadratic-form identity `E(f) = ⟨f, L f⟩`. -/
theorem dirichletEnergy_eq_quadForm (N : ElectricNetwork V) (f : V → ℝ) :
    N.dirichletEnergy f = ∑ u : V, f u * N.laplacian f u := by
  rw [N.dirichletEnergy_eq_dirichletForm, N.green_first_identity]

end ElectricNetwork
end
end Unification.ResistanceWhole

#print axioms Unification.ResistanceWhole.ElectricNetwork.dirichletEnergy_eq_dirichletForm
#print axioms Unification.ResistanceWhole.ElectricNetwork.dirichletEnergy_nonneg
#print axioms Unification.ResistanceWhole.ElectricNetwork.green_first_identity
#print axioms Unification.ResistanceWhole.ElectricNetwork.dirichletEnergy_eq_quadForm
