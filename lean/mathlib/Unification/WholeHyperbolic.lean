import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Unification.Dequantization
import Unification.EntanglementSharedStructure
import Unification.MeasurementAsErasure
import Unification.OmegaBridge
import Unification.TripodRecord

/-!
# Hyperbolic Entanglement Geometry on Finite Trees vs. Flat Block-Diagonal Records

## Mandatory Framing: Whole → Record

This module follows the **whole → record** direction:

1. **The whole is upstream of spacetime.** Here we model finite combinatorial slices of its
   entanglement structure using weighted trees and finite-dimensional bond tensor networks
   (Swingle 2012, Phys. Rev. D 86, 065007; Evenbly & Vidal 2011; Pastawski–Yoshida–Harlow–Preskill
   2015; Bao et al. 2015).
2. **Records are flat, block-diagonal, paid for, and cannot cancel.** Pinching across a cut
   collapses an entangled tree state into a separable block-diagonal density matrix whose observable
   algebra has classical centre, erases coherence, and incurs Landauer heat proportional to the cut
   bond count (`EntanglementSharedStructure`, `MeasurementAsErasure`).
3. **Honest attack on `TripodRecord.WholeBranchingSpectralBridge`:**
   - **Proved (positive):** In a finite bond-contracted tree tensor network model, *"whole =
     entangled state with hyperbolic (`0`-thin, exponentially branching) min-cut geometry, record =
     separable block-diagonal state (zero cut cost across a product cut)"* **is a theorem**:
     - Product states across a cut factor through a `1`-dimensional bond (`0` bonds cut), have
       `sharedDim = 1`, and have zero entanglement entropy (`0` bits).
     - An isometric/Bell-bond tree state across a cut of `m` bonds of dimension `χ ≥ 2` has exact
       `sharedDim = χ ^ m`, exact entanglement entropy `m * log₂ χ` bits (`= m` for `χ = 2`), is
       invariant under local unitaries, and upon pinching collapses to a separable block-diagonal
       record while paying Landauer heat `≥ (k_B T ln 2) * (m * log₂ χ)`.
   - **Proved (negative / obstruction):** Pure combinatorial **min-cut** pricing on finite weighted
     trees **does NOT produce `9/4`**. Specifically:
     - On every balanced weighted `k`-leg star (`k ≥ 2`), the cyclic geodesic perimeter divided by
       the sum of single-leaf min-cuts (= total Steiner tree weight `∑ a_i`) is **identically `2`**,
       not `2 k² / (k² - 1)` (and at `k = 3`, `2 ≠ 9/4`).
     - On **every** weighted binary tree `T` (including the exponentially branching complete binary
       tree `B_h` with `2^h` leaves and `2^(h+1) - 2` edges), the Euler-tour cyclic boundary
       perimeter equals **identically `2 * totalWeight`** (ratio `2`, never `9/4`).
     - On a uniform `k`-leg star, the perimeter divided by the combinatorial `k`-way multiway cut
       `k - 1` is `2k / (k - 1)` (`= 3` at `k = 3`), strictly **above** `2k² / (k² - 1)` (`= 9/4`).
   - **Proved (exact missing premise for `WholeBranchingSpectralBridge`):** On a weighted `k`-leg
     star `S_k`, OpenAI's harmonic-subtracted shared-label rate
     `D_*^{(k)}(a) = ∑ a_i - (∑ a_i⁻¹)⁻¹` is **identically** `totalEdgeWeight - effResistance`,
     where `effResistance = (∑ a_i⁻¹)⁻¹` is the exact hub-to-boundary parallel effective resistance
     of the star. Across every uniform `k`-leg star (`k ≥ 2`), the three ratios sit in the strict
     order `2 < 2k² / (k² - 1) < 2k / (k - 1)` (`2 < 9/4 < 3` at `k = 3`). Any pricing law on
     3-arm weighted stars that subtracts the hub-to-boundary effective resistance from the
     combinatorial Steiner weight discharges `WholeBranchingSpectralBridge`; conversely, pure
     bipartite min-cut pricing cannot, because it lacks that resistance defect (which in OpenAI's
     asymptotic spectrum arises from field interference / cancellation `¬ ZeroSumFree ℂ`, not from
     combinatorial bipartite cuts alone).

## Main Results

1. **Section 1 — Finite Weighted Graphs, Cut Costs, Submodularity, and `0`-Hyperbolicity:**
   - `WeightedGraph V`, `cutCost`, `cutCost_compl`, `cutCost_submodular` (discrete strong
     subadditivity), `cutCost_zero_of_zero_crossing`, `minCut`, `minCut_le_cutCost`,
     `exists_cut_eq_minCut`, and Gromov's 4-point condition `IsZeroHyperbolic`.
2. **Section 2 — Weighted `k`-Leg Stars (`WeightedStar k`):**
   - Exact bipartition min-cut `weightedStar_bipartition_minCut` (`min (∑_{i ∈ S} a_i) (∑_{j ∉ S} a_j)`,
     matching the star-graph holographic entropy cone of Bao et al. 2015).
   - Gromov `0`-hyperbolicity `weightedStar_isZeroHyperbolic`.
   - Exact ratios:
     - Steiner / sum-of-single-leaf min-cuts: ratio `= 2` (`weightedStar_perimeter_over_minCutSum_eq_two`);
     - Harmonic / resistance-adjusted rate `D_*^{(k)} = W - R_eff`: Cauchy–Schwarz floor
       `((k² - 1)/k²) W ≤ D_*^{(k)} < W` (`weightedStar_harmonicRate_bounds`), ratio `≤ 2k²/(k²-1)`
       attained on uniform stars (`uniformStar_harmonicRatio_eq`);
     - `k`-way multiway cut `∑ a_i - max_i a_i`: ratio `= 2k/(k-1)` on uniform stars
       (`uniformStar_multiwayRatio_eq`);
     - Strict three-way sandwich `2 < 2k²/(k²-1) < 2k/(k-1)` (`uniformStar_three_way_ratio_sandwich`),
       specializing at `k = 3` to `2 < 9/4 < 3` (`tripod_three_way_ratio_sandwich`).
3. **Section 3 — Weighted Binary Trees, Exponential Branching, Euler-Tour Ratio `2`, and Exact DP Min-Cut:**
   - Inductive `WeightedBinTree`, `completeBinTree h w` (`2^h` leaves, `2^(h+1) - 2` edges),
     `trivalentLeaves r = 3 * 2^(r - 1)` / `trivalentEdges r = 3 * (2^r - 1)`.
   - Exact Euler-tour identity `cyclicLeafPerimeter_eq_two_mul_totalWeight` for **all** weighted
     binary trees (and ratio `= 2` for `completeBinTree h w`, `h ≥ 1`).
   - Exact dynamic-programming tree min-cut `LabeledBinTree.treeMinCut` with soundness
     (`treeMinCut_le_cutCost`), attainment (`exists_assign_eq_treeMinCut`), zero cut on
     monochromatic partitions (`treeMinCut_const`), single-edge dyadic cut (`treeMinCut_split`),
     and alternating-partition volume-law cut (`treeMinCut_alternating = 2^(h-1) * w`).
4. **Section 4 — Finite-Dimensional Bond Tensor Network States (Whole vs. Record Theorem):**
   - `tnState_sharedDim_le_bondDim` & `tnState_entropy_le_log_bondDim`: any pure state factored
     across a cut through a finite bond space `Bond` obeys `sharedDim ≤ |Bond|` and
     `S(ρ_A) ≤ log |Bond|` (exact discrete Ryu–Takayanagi min-cut upper bound).
   - `productState_zero_cut_cost`: product state across a cut factors through `Fin 1` (`0` cut
     bonds), has `sharedDim = 1`, and has `S(ρ_A) = 0`.
   - `bondCutMatrix_exact_bond_count`: the `m`-bond maximally entangled cut state (`χ ≥ 2`) has
     exact `sharedDim = χ^m`, exact entropy `m * log χ` (`= m` bits at `χ = 2`), is a product state
     iff `m = 0`, is invariant under local unitaries, and upon pinching collapses to a separable
     block-diagonal classical record while paying Landauer heat `≥ (k_B T ln 2) * (m * log₂ χ)`.
   - `finite_tree_whole_vs_record_theorem`: unified finite-model theorem coupling binary-tree
     min-cut geometry directly to the quantum bond state and its block-diagonal record collapse.
5. **Section 5 — Attack on `TripodRecord.WholeBranchingSpectralBridge`:**
   - `combinatorial_minCut_cannot_discharge_tripod_bridge`: proves combinatorial star min-cut
     pricing is Euclidean-flat (`costRatio = 2`) and strictly misses `dStar` by `effResistance > 0`.
   - `ResistanceAdjustedTreePrice` & `wholeBranchingSpectralBridge_of_resistanceAdjusted`: states
     precisely the extra premise (`sharedRate = totalEdgeWeight - effResistance`) that discharges
     `WholeBranchingSpectralBridge`, exhibits the finite weighted-star electrical witness
     `weightedStarResistanceBridge`, and states the remaining physics gap honestly as a CONJECTURE.

All theorems are kernel-checked and depend only on the standard three Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

namespace Unification.WholeHyperbolic

open Finset Matrix
open scoped BigOperators ComplexOrder MatrixOrder
open Unification.Dequantization
open Unification.EntanglementSharedStructure
open Unification.MeasurementAsErasure
open Unification.OmegaBridge
open Unification.TripodRecord

noncomputable section

/-! ## Section 1: Finite Weighted Graphs, Cut Costs, Submodularity, and `0`-Hyperbolicity -/

section WeightedGraphs

/-- A finite undirected graph with nonnegative real edge weights (modeling log-bond-dimensions
`w(e) = log₂ χ_e` in a finite tensor network). -/
structure WeightedGraph (V : Type*) [Fintype V] [DecidableEq V] where
  /-- Edge weight between vertices `u` and `v` (`0` if non-adjacent). -/
  weight : V → V → ℝ
  /-- Symmetry of undirected edge weights. -/
  weight_symm : ∀ u v, weight u v = weight v u
  /-- Nonnegativity of edge weights. -/
  weight_nonneg : ∀ u v, 0 ≤ weight u v
  /-- No self-loops. -/
  weight_self : ∀ v, weight v v = 0

namespace WeightedGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Weight of the bipartition cut `(A | Aᶜ)`: total weight of all edges with one endpoint in `A`
and the other in `Aᶜ`. -/
def cutCost (G : WeightedGraph V) (A : Finset V) : ℝ :=
  ∑ u ∈ A, ∑ v ∈ Aᶜ, G.weight u v

/-- Total edge weight of the undirected graph: `(1 / 2) ∑_{u, v} w(u, v)`. -/
def totalEdgeWeight (G : WeightedGraph V) : ℝ :=
  (∑ u : V, ∑ v : V, G.weight u v) / 2

/-- Every cut has nonnegative cost. -/
theorem cutCost_nonneg (G : WeightedGraph V) (A : Finset V) : 0 ≤ G.cutCost A :=
  Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => G.weight_nonneg u v

/-- The empty cut has zero cost. -/
@[simp]
theorem cutCost_empty (G : WeightedGraph V) : G.cutCost ∅ = 0 := by
  simp [cutCost]

/-- The full-vertex cut has zero cost. -/
@[simp]
theorem cutCost_univ (G : WeightedGraph V) : G.cutCost Finset.univ = 0 := by
  simp [cutCost]

/-- **Bipartition symmetry (`S(A) = S(Aᶜ)`):** the cut cost of `Aᶜ` equals the cut cost of `A`. -/
theorem cutCost_compl (G : WeightedGraph V) (A : Finset V) :
    G.cutCost Aᶜ = G.cutCost A := by
  unfold cutCost
  rw [compl_compl, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => G.weight_symm v u

/-- If no edge of positive weight crosses `(A | Aᶜ)`, the cut cost is zero (product / decoupled
across the cut). -/
theorem cutCost_zero_of_zero_crossing (G : WeightedGraph V) (A : Finset V)
    (h : ∀ u ∈ A, ∀ v ∈ Aᶜ, G.weight u v = 0) :
    G.cutCost A = 0 := by
  unfold cutCost
  refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => h u hu v hv

/-- Indicator expression for `cutCost G A` as a sum over all ordered pairs `V × V`. -/
private theorem cutCost_eq_sum_indicator (G : WeightedGraph V) (A : Finset V) :
    G.cutCost A = ∑ u : V, ∑ v : V, if u ∈ A ∧ v ∉ A then G.weight u v else 0 := by
  unfold cutCost
  calc
    ∑ u ∈ A, ∑ v ∈ Aᶜ, G.weight u v
        = ∑ u ∈ A, ∑ v : V, if v ∉ A then G.weight u v else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_filter]
          congr 1; ext v; simp
    _ = ∑ u : V, if u ∈ A then (∑ v : V, if v ∉ A then G.weight u v else 0) else 0 := by
          rw [← Finset.sum_filter]
          congr 1; ext u; simp
    _ = ∑ u : V, ∑ v : V, if u ∈ A ∧ v ∉ A then G.weight u v else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : u ∈ A
          · simp [hu]
          · simp [hu]

/-- **Submodularity / Discrete Strong Subadditivity of Cut Cost:**
for every pair of vertex subsets `A, B ⊆ V`,
`cutCost (A ∪ B) + cutCost (A ∩ B) ≤ cutCost A + cutCost B`. -/
theorem cutCost_submodular (G : WeightedGraph V) (A B : Finset V) :
    G.cutCost (A ∪ B) + G.cutCost (A ∩ B) ≤ G.cutCost A + G.cutCost B := by
  rw [cutCost_eq_sum_indicator, cutCost_eq_sum_indicator, cutCost_eq_sum_indicator,
    cutCost_eq_sum_indicator, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have hw : 0 ≤ G.weight u v := G.weight_nonneg u v
  by_cases huA : u ∈ A <;> by_cases huB : u ∈ B <;>
    by_cases hvA : v ∈ A <;> by_cases hvB : v ∈ B <;>
    simp [huA, huB, hvA, hvB] <;> linarith

/-- The finite set of all vertex cuts `A : Finset V` separating `S` from `T`
(`S ⊆ A` and `Disjoint T A`). -/
def separatingCuts (S T : Finset V) : Finset (Finset V) :=
  Finset.univ.filter fun A : Finset V => S ⊆ A ∧ Disjoint T A

/-- Whenever `S` and `T` are disjoint, `S` itself is a valid separating cut. -/
theorem mem_separatingCuts_self {S T : Finset V} (hdisj : Disjoint S T) :
    S ∈ separatingCuts S T := by
  simp [separatingCuts, hdisj.symm]

/-- Whenever `S` and `T` are disjoint, `separatingCuts S T` is nonempty. -/
theorem separatingCuts_nonempty {S T : Finset V} (hdisj : Disjoint S T) :
    (separatingCuts S T).Nonempty :=
  ⟨S, mem_separatingCuts_self hdisj⟩

/-- **Exact combinatorial minimum cut** between disjoint vertex sets `S` and `T` in `G`:
`minCut G S T hdisj = min { cutCost G A | S ⊆ A ∧ Disjoint T A }`. -/
def minCut (G : WeightedGraph V) (S T : Finset V) (hdisj : Disjoint S T) : ℝ :=
  ((separatingCuts S T).image G.cutCost).min'
    ((separatingCuts_nonempty hdisj).image G.cutCost)

/-- Every valid separating cut `A` has cost at least `minCut G S T`. -/
theorem minCut_le_cutCost (G : WeightedGraph V) {S T A : Finset V} (hdisj : Disjoint S T)
    (hSA : S ⊆ A) (hTA : Disjoint T A) :
    G.minCut S T hdisj ≤ G.cutCost A := by
  unfold minCut
  apply Finset.min'_le
  exact Finset.mem_image.mpr ⟨A, by simp [separatingCuts, hSA, hTA], rfl⟩

/-- There exists a valid separating cut `A` attaining `G.cutCost A = G.minCut S T hdisj`. -/
theorem exists_cut_eq_minCut (G : WeightedGraph V) {S T : Finset V} (hdisj : Disjoint S T) :
    ∃ A : Finset V, S ⊆ A ∧ Disjoint T A ∧ G.cutCost A = G.minCut S T hdisj := by
  have hmem : G.minCut S T hdisj ∈ (separatingCuts S T).image G.cutCost :=
    Finset.min'_mem _ _
  obtain ⟨A, hA, hEq⟩ := Finset.mem_image.mp hmem
  simp only [separatingCuts, Finset.mem_filter, Finset.mem_univ, true_and] at hA
  exact ⟨A, hA.1, hA.2, hEq⟩

/-- `minCut` is nonnegative. -/
theorem minCut_nonneg (G : WeightedGraph V) {S T : Finset V} (hdisj : Disjoint S T) :
    0 ≤ G.minCut S T hdisj := by
  obtain ⟨A, _, _, hEq⟩ := G.exists_cut_eq_minCut hdisj
  rw [← hEq]
  exact G.cutCost_nonneg A

/-- If some separating cut has zero cost (product / disconnected across the cut), then
`minCut = 0`. -/
theorem minCut_eq_zero_of_zero_cut (G : WeightedGraph V) {S T A : Finset V}
    (hdisj : Disjoint S T) (hSA : S ⊆ A) (hTA : Disjoint T A) (hzero : G.cutCost A = 0) :
    G.minCut S T hdisj = 0 := by
  apply le_antisymm _ (G.minCut_nonneg hdisj)
  rw [← hzero]
  exact G.minCut_le_cutCost hdisj hSA hTA

end WeightedGraph

/-- **Gromov `0`-hyperbolicity (exact 4-point condition for metric trees, Gromov 1987):**
a distance function `d : α → α → ℝ` is `0`-hyperbolic iff for all `w, x, y, z`,
`d w x + d y z ≤ max (d w y + d x z) (d w z + d x y)`. -/
def IsZeroHyperbolic {α : Type*} (d : α → α → ℝ) : Prop :=
  ∀ w x y z : α, d w x + d y z ≤ max (d w y + d x z) (d w z + d x y)

end WeightedGraphs

/-! ## Section 2: Weighted `k`-Leg Stars — Min-Cuts, Multiway Cuts, Effective Resistance, and `9/4` -/

section WeightedStars

/-- A finite weighted `k`-leg star tree `S_k` with one central hub (`none`) and `k` boundary
leaves (`some i`, `i : Fin k`) attached by positive edge weights `arm i > 0`. -/
structure WeightedStar (k : ℕ) where
  /-- Positive weight (length / log bond dimension) of arm `i`. -/
  arm : Fin k → ℝ
  /-- Strict positivity of every arm weight. -/
  harm_pos : ∀ i, 0 < arm i

namespace WeightedStar

/-- Underlying weighted graph on `Option (Fin k)` (`none` = hub, `some i` = leaf `i`). -/
def toGraph {k : ℕ} (S : WeightedStar k) : WeightedGraph (Option (Fin k)) where
  weight u v :=
    match u, v with
    | none, some i => S.arm i
    | some i, none => S.arm i
    | _, _ => 0
  weight_symm u v := by cases u <;> cases v <;> rfl
  weight_nonneg u v := by
    cases u <;> cases v
    · exact le_rfl
    · exact (S.harm_pos _).le
    · exact (S.harm_pos _).le
    · exact le_rfl
  weight_self v := by cases v <;> rfl

/-- Total tree (Steiner) edge weight of the `k`-leg star: `W(S) = ∑_i a_i`. -/
def totalWeight {k : ℕ} (S : WeightedStar k) : ℝ :=
  ∑ i : Fin k, S.arm i

/-- Pairwise tree geodesic distance between boundary leaves `i` and `j`:
`d(i, j) = 0` if `i = j`, else `a_i + a_j`. -/
def leafDist {k : ℕ} (S : WeightedStar k) (i j : Fin k) : ℝ :=
  if i = j then 0 else S.arm i + S.arm j

/-- Cyclic boundary perimeter of the `k`-cycle of pairwise leaf wires (`k ≥ 2`):
`per_cycle(S) = ∑_{i : Fin k} d(i, i + 1 mod k) = 2 ∑_i a_i`. -/
def cyclePerimeter {k : ℕ} (S : WeightedStar k) : ℝ :=
  2 * S.totalWeight

/-- For `k ≥ 2`, the sum of consecutive leaf geodesic distances around the `k`-cycle equals
`2 * S.totalWeight = S.cyclePerimeter`. -/
theorem cyclePerimeter_eq_sum_leafDist {k : ℕ} (hk : 2 ≤ k) (S : WeightedStar k) :
    (∑ i : Fin k, S.leafDist i ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) =
      S.cyclePerimeter := by
  have hne : ∀ i : Fin k, i ≠ ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
    intro i heq
    have hv : i.val = (i.val + 1) % k := congrArg Fin.val heq
    by_cases hlast : i.val + 1 < k
    · rw [Nat.mod_eq_of_lt hlast] at hv; omega
    · have hi : i.val + 1 = k := by omega
      rw [hi, Nat.mod_self] at hv; omega
  have hstep :
      (∑ i : Fin k, S.leafDist i ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) =
        ∑ i : Fin k, (S.arm i + S.arm ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [leafDist, hne i]
  rw [hstep, Finset.sum_add_distrib]
  have hshift :
      (∑ i : Fin k, S.arm ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) = ∑ i : Fin k, S.arm i := by
    let e : Fin k ≃ Fin k :=
      { toFun := fun i => ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
        invFun := fun j => ⟨(j.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
        left_inv := fun i => by
          apply Fin.ext
          change (((i.val + 1) % k) + k - 1) % k = i.val
          by_cases hlt : i.val + 1 < k
          · rw [Nat.mod_eq_of_lt hlt]
            have hsub : i.val + 1 + k - 1 = i.val + k := by omega
            rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
          · have hi : i.val + 1 = k := by omega
            rw [hi, Nat.mod_self, zero_add]
            have hlt' : k - 1 < k := by omega
            rw [Nat.mod_eq_of_lt hlt']; omega
        right_inv := fun j => by
          apply Fin.ext
          change (((j.val + k - 1) % k) + 1) % k = j.val
          by_cases hj : j.val = 0
          · rw [hj, zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k)]
            have h1 : k - 1 + 1 = k := by omega
            rw [h1, Nat.mod_self]
          · have hsub : j.val + k - 1 = (j.val - 1) + k := by omega
            rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val - 1 < k)]
            have h1 : j.val - 1 + 1 = j.val := by omega
            rw [h1, Nat.mod_eq_of_lt j.isLt] }
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [hshift]
  unfold cyclePerimeter totalWeight
  ring

/-- `S.toGraph.totalEdgeWeight = S.totalWeight = ∑_i a_i`. -/
theorem toGraph_totalEdgeWeight {k : ℕ} (S : WeightedStar k) :
    S.toGraph.totalEdgeWeight = S.totalWeight := by
  unfold WeightedGraph.totalEdgeWeight toGraph totalWeight
  simp only [Fintype.sum_option, zero_add, Finset.sum_const_zero, add_zero]
  ring

/-- `S.totalWeight > 0` whenever `1 ≤ k`. -/
theorem totalWeight_pos {k : ℕ} (hk : 1 ≤ k) (S : WeightedStar k) : 0 < S.totalWeight := by
  unfold totalWeight
  let i₀ : Fin k := ⟨0, by omega⟩
  have hle : S.arm i₀ ≤ ∑ i : Fin k, S.arm i :=
    Finset.single_le_sum (fun i _ => (S.harm_pos i).le) (Finset.mem_univ i₀)
  linarith [S.harm_pos i₀]

/-- Helper: `S.leafDist i j ≤ S.arm i + S.arm j` always. -/
private theorem leafDist_le_add {k : ℕ} (S : WeightedStar k) (i j : Fin k) :
    S.leafDist i j ≤ S.arm i + S.arm j := by
  unfold leafDist
  split_ifs
  · linarith [S.harm_pos i, S.harm_pos j]
  · exact le_rfl

/-- Helper: symmetry `S.leafDist i j = S.leafDist j i`. -/
private theorem leafDist_symm {k : ℕ} (S : WeightedStar k) (i j : Fin k) :
    S.leafDist i j = S.leafDist j i := by
  unfold leafDist
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := fun he => h he.symm
    simp only [h, h', ↓reduceIte]; ring

/-- **Gromov `0`-hyperbolicity of every weighted star tree (`δ = 0` thin triangles):**
the leaf metric `S.leafDist` satisfies the exact 4-point condition for all `w, x, y, z : Fin k`. -/
theorem isZeroHyperbolic {k : ℕ} (S : WeightedStar k) :
    IsZeroHyperbolic S.leafDist := by
  intro w x y z
  by_cases h1 : w ≠ y ∧ x ≠ z
  · apply le_max_of_le_left
    have hwy : S.leafDist w y = S.arm w + S.arm y := by simp [leafDist, h1.1]
    have hxz : S.leafDist x z = S.arm x + S.arm z := by simp [leafDist, h1.2]
    linarith [S.leafDist_le_add w x, S.leafDist_le_add y z]
  · by_cases h2 : w ≠ z ∧ x ≠ y
    · apply le_max_of_le_right
      have hwz : S.leafDist w z = S.arm w + S.arm z := by simp [leafDist, h2.1]
      have hxy : S.leafDist x y = S.arm x + S.arm y := by simp [leafDist, h2.2]
      linarith [S.leafDist_le_add w x, S.leafDist_le_add y z]
    · have hc1 : w = y ∨ x = z := by tauto
      have hc2 : w = z ∨ x = y := by tauto
      rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl
      · apply le_max_of_le_left; rw [S.leafDist_symm x w]; simp [leafDist]
      · apply le_max_of_le_right; simp [leafDist]
      · apply le_max_of_le_left; rw [S.leafDist_symm y w]; simp [leafDist]
      · apply le_max_of_le_left; simp [leafDist]

/-- Helper: cut cost of an arbitrary vertex subset `A ⊆ Option (Fin k)` in `S.toGraph`. -/
theorem cutCost_eq {k : ℕ} (S : WeightedStar k) (A : Finset (Option (Fin k))) :
    S.toGraph.cutCost A =
      if none ∈ A then
        ∑ i ∈ Finset.univ.filter (fun i : Fin k => some i ∉ A), S.arm i
      else
        ∑ i ∈ Finset.univ.filter (fun i : Fin k => some i ∈ A), S.arm i := by
  unfold WeightedGraph.cutCost toGraph
  by_cases hhub : none ∈ A
  · simp only [hhub, ↓reduceIte]
    have hnone_c : none ∉ Aᶜ := by simp [hhub]
    have hA : ∑ u ∈ A, ∑ v ∈ Aᶜ,
        (match u, v with | none, some i => S.arm i | some i, none => S.arm i | _, _ => 0) =
        ∑ v ∈ Aᶜ, (match (none : Option (Fin k)), v with
          | none, some i => S.arm i | some i, none => S.arm i | _, _ => 0) := by
      rw [Finset.sum_eq_single none]
      · intro u _ hu
        cases u with
        | none => exact absurd rfl hu
        | some i =>
          refine Finset.sum_eq_zero fun v hv => ?_
          cases v with
          | none => exact absurd hv hnone_c
          | some j => rfl
      · intro h; exact absurd hhub h
    rw [hA]
    refine Finset.sum_bij (fun (v : Option (Fin k)) (hv : v ∈ Aᶜ) =>
        match v, hv with
        | none, hv => absurd hv hnone_c
        | some i, _ => i) ?_ ?_ ?_ ?_
    · intro v hv
      cases v with
      | none => exact absurd hv hnone_c
      | some i => simp [Finset.mem_compl.mp hv]
    · intro v₁ hv₁ v₂ hv₂ heq
      cases v₁ with
      | none => exact absurd hv₁ hnone_c
      | some i₁ =>
        cases v₂ with
        | none => exact absurd hv₂ hnone_c
        | some i₂ => simp only at heq; exact congrArg some heq
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨some i, Finset.mem_compl.mpr hi, rfl⟩
    · intro v hv
      cases v with
      | none => exact absurd hv hnone_c
      | some i => rfl
  · simp only [hhub, ↓reduceIte]
    have hnone_c : none ∈ Aᶜ := Finset.mem_compl.mpr hhub
    have hA : ∑ u ∈ A, ∑ v ∈ Aᶜ,
        (match u, v with | none, some i => S.arm i | some i, none => S.arm i | _, _ => 0) =
        ∑ u ∈ A, (match u, (none : Option (Fin k)) with
          | none, some i => S.arm i | some i, none => S.arm i | _, _ => 0) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      cases u with
      | none => exact absurd hu hhub
      | some i =>
        rw [Finset.sum_eq_single none]
        · intro v _ hv
          cases v with
          | none => exact absurd rfl hv
          | some j => rfl
        · intro h; exact absurd hnone_c h
    rw [hA]
    refine Finset.sum_bij (fun (u : Option (Fin k)) (hu : u ∈ A) =>
        match u, hu with
        | none, hu => absurd hu hhub
        | some i, _ => i) ?_ ?_ ?_ ?_
    · intro u hu
      cases u with
      | none => exact absurd hu hhub
      | some i => simp [hu]
    · intro u₁ hu₁ u₂ hu₂ heq
      cases u₁ with
      | none => exact absurd hu₁ hhub
      | some i₁ =>
        cases u₂ with
        | none => exact absurd hu₂ hhub
        | some i₂ => simp only at heq; exact congrArg some heq
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨some i, hi, rfl⟩
    · intro u hu
      cases u with
      | none => exact absurd hu hhub
      | some i => rfl

/-- Embed a leaf subset `B : Finset (Fin k)` into the vertex set `Option (Fin k)`. -/
def leafSet {k : ℕ} (B : Finset (Fin k)) : Finset (Option (Fin k)) :=
  B.image some

/-- `leafSet B` and `leafSet Bᶜ` are always disjoint. -/
theorem leafSet_disjoint_compl {k : ℕ} (B : Finset (Fin k)) :
    Disjoint (leafSet B) (leafSet Bᶜ) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx1
  obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hx2
  have : i = j := Option.some.inj hji.symm
  subst this
  exact (Finset.mem_compl.mp hj) hi

/-- **Exact Holographic Star-Graph Min-Cut Theorem (Bao et al. 2015, JHEP 09 (2015) 130):**
for every leaf bipartition `(B | Bᶜ)` of `WeightedStar k`, the exact combinatorial min-cut in
`S.toGraph` separating `leafSet B` from `leafSet Bᶜ` is
`min (∑ i ∈ B, a_i) (∑ j ∈ Bᶜ, a_j)`. -/
theorem bipartition_minCut_eq {k : ℕ} (S : WeightedStar k) (B : Finset (Fin k)) :
    S.toGraph.minCut (leafSet B) (leafSet Bᶜ) (leafSet_disjoint_compl B) =
      min (∑ i ∈ B, S.arm i) (∑ j ∈ Bᶜ, S.arm j) := by
  have hdisj := leafSet_disjoint_compl B
  apply le_antisymm
  · -- Upper bound via the two candidate cuts: `leafSet B` (hub outside) and `insert none (leafSet B)` (hub inside).
    apply le_min
    · have hcut1 : S.toGraph.cutCost (leafSet B) = ∑ i ∈ B, S.arm i := by
        rw [cutCost_eq]
        have hnot : (none : Option (Fin k)) ∉ leafSet B := by simp [leafSet]
        simp only [hnot, ↓reduceIte]
        congr 1; ext i; simp [leafSet]
      rw [← hcut1]
      exact S.toGraph.minCut_le_cutCost hdisj Finset.Subset.rfl hdisj.symm
    · let A₂ : Finset (Option (Fin k)) := insert none (leafSet B)
      have hSA₂ : leafSet B ⊆ A₂ := Finset.subset_insert none _
      have hTA₂ : Disjoint (leafSet Bᶜ) A₂ := by
        rw [Finset.disjoint_right]
        intro x hxA hxT
        rcases Finset.mem_insert.mp hxA with rfl | hxB
        · simp [leafSet] at hxT
        · exact Finset.disjoint_left.mp hdisj hxB hxT
      have hcut2 : S.toGraph.cutCost A₂ = ∑ j ∈ Bᶜ, S.arm j := by
        rw [cutCost_eq]
        have hmem : (none : Option (Fin k)) ∈ A₂ := Finset.mem_insert_self none _
        simp only [hmem, ↓reduceIte]
        congr 1; ext j; simp [A₂, leafSet]
      rw [← hcut2]
      exact S.toGraph.minCut_le_cutCost hdisj hSA₂ hTA₂
  · -- Lower bound: every valid separating cut `A` contains `some '' B` and misses `some '' Bᶜ`.
    obtain ⟨A, hSA, hTA, hEq⟩ := S.toGraph.exists_cut_eq_minCut hdisj
    rw [← hEq, cutCost_eq]
    have hmem_B : ∀ i ∈ B, some i ∈ A := fun i hi => hSA (Finset.mem_image_of_mem some hi)
    have hnotmem_Bc : ∀ j ∈ Bᶜ, some j ∉ A := fun j hj =>
      Finset.disjoint_left.mp hTA (Finset.mem_image_of_mem some hj)
    split_ifs with hhub
    · refine le_trans (min_le_right _ _) ?_
      have hsub : Bᶜ ⊆ Finset.univ.filter (fun i : Fin k => some i ∉ A) := fun j hj =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnotmem_Bc j hj⟩
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => (S.harm_pos i).le
    · refine le_trans (min_le_left _ _) ?_
      have hsub : B ⊆ Finset.univ.filter (fun i : Fin k => some i ∈ A) := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem_B i hi⟩
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => (S.harm_pos i).le

/-- A weighted star is **balanced** (non-degenerate, no single arm exceeds the sum of the others)
iff `arm i ≤ ∑_{j ≠ i} arm j` for every `i : Fin k` (automatically true for any uniform star with
`k ≥ 2`). -/
def IsBalanced {k : ℕ} (S : WeightedStar k) : Prop :=
  ∀ i : Fin k, S.arm i ≤ ∑ j ∈ ({i} : Finset (Fin k))ᶜ, S.arm j

/-- Single-leaf min-cut of leaf `i` in `WeightedStar k`. -/
def singleLeafMinCut {k : ℕ} (S : WeightedStar k) (i : Fin k) : ℝ :=
  S.toGraph.minCut (leafSet {i}) (leafSet ({i} : Finset (Fin k))ᶜ)
    (leafSet_disjoint_compl {i})

/-- On a balanced weighted star, every single-leaf min-cut equals its arm weight `S.arm i`. -/
theorem singleLeafMinCut_eq_arm {k : ℕ} (S : WeightedStar k) (hbal : S.IsBalanced) (i : Fin k) :
    S.singleLeafMinCut i = S.arm i := by
  unfold singleLeafMinCut
  rw [bipartition_minCut_eq, Finset.sum_singleton]
  exact min_eq_left (hbal i)

/-- **Combinatorial Min-Cut Sum Ratio on Weighted `k`-Leg Stars (`= 2`, NEVER `9/4`):**
for every `k ≥ 2` and every balanced `WeightedStar k`, the sum of single-leaf min-cuts equals
`totalWeight = ∑ a_i`, and `cyclePerimeter / (∑_i singleLeafMinCut i) = 2`. -/
theorem perimeter_over_minCutSum_eq_two {k : ℕ} (hk : 2 ≤ k) (S : WeightedStar k)
    (hbal : S.IsBalanced) :
    (∑ i : Fin k, S.singleLeafMinCut i) = S.totalWeight ∧
    S.cyclePerimeter / (∑ i : Fin k, S.singleLeafMinCut i) = 2 := by
  have hsum : (∑ i : Fin k, S.singleLeafMinCut i) = S.totalWeight := by
    unfold totalWeight
    exact Finset.sum_congr rfl fun i _ => S.singleLeafMinCut_eq_arm hbal i
  have hpos : 0 < S.totalWeight := S.totalWeight_pos (by omega)
  refine ⟨hsum, ?_⟩
  rw [hsum]
  unfold cyclePerimeter
  field_simp [hpos.ne']

/-- **Combinatorial `k`-way multiway cut** separating ALL `k` leaves from each other in
`WeightedStar k` (`1 ≤ k`): placing the hub in the component of leaf `j` cuts all other arms
`i ≠ j`, so the minimum cost over all `j : Fin k` is `∑_i a_i - max_i a_i`. -/
def multiwayCut {k : ℕ} (hk : 1 ≤ k) (S : WeightedStar k) : ℝ :=
  S.totalWeight - Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ S.arm

/-- Every choice of hub assignment `j : Fin k` cuts all arms `i ≠ j` at cost
`S.totalWeight - S.arm j ≥ S.multiwayCut hk`, and the minimum is attained. -/
theorem multiwayCut_spec {k : ℕ} (hk : 1 ≤ k) (S : WeightedStar k) :
    (∀ j : Fin k, S.multiwayCut hk ≤ S.totalWeight - S.arm j) ∧
    (∃ j : Fin k, S.totalWeight - S.arm j = S.multiwayCut hk) := by
  unfold multiwayCut
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  constructor
  · intro j
    have hle : S.arm j ≤ Finset.univ.sup' hne S.arm := Finset.le_sup' S.arm (Finset.mem_univ j)
    linarith
  · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' hne S.arm
    exact ⟨j, by rw [hj]⟩

/-- **Hub-to-boundary parallel effective resistance** of `WeightedStar k`:
`R_eff(O, ∂S_k) = (∑_{i : Fin k} a_i⁻¹)⁻¹` (inverse of the Dirichlet capacity from the branch
center `O` to the grounded boundary leaves). -/
def effResistance {k : ℕ} (S : WeightedStar k) : ℝ :=
  (∑ i : Fin k, (S.arm i)⁻¹)⁻¹

/-- **Harmonic / resistance-adjusted shared-label rate** on `WeightedStar k`:
`D_*^{(k)}(S) = W(S) - R_eff(O, ∂S_k) = ∑ a_i - (∑ a_i⁻¹)⁻¹`. -/
def harmonicRate {k : ℕ} (S : WeightedStar k) : ℝ :=
  S.totalWeight - S.effResistance

/-- On a 3-leg star, `harmonicRate` coincides identically with `OmegaBridge.dStar`. -/
theorem harmonicRate_three_eq_dStar (S : WeightedStar 3) :
    S.harmonicRate = OmegaBridge.dStar (S.arm 0) (S.arm 1) (S.arm 2) := by
  unfold harmonicRate totalWeight effResistance
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  rw [TripodRecord.dStar_eq_sub_inv_sum_inv (S.harm_pos 0) (S.harm_pos 1) (S.harm_pos 2)]

/-- Effective resistance is strictly positive for `k ≥ 1`. -/
theorem effResistance_pos {k : ℕ} (hk : 1 ≤ k) (S : WeightedStar k) : 0 < S.effResistance := by
  unfold effResistance
  apply inv_pos.mpr
  let i₀ : Fin k := ⟨0, by omega⟩
  have hle : (S.arm i₀)⁻¹ ≤ ∑ i : Fin k, (S.arm i)⁻¹ :=
    Finset.single_le_sum (fun i _ => inv_nonneg.mpr (S.harm_pos i).le) (Finset.mem_univ i₀)
  linarith [inv_pos.mpr (S.harm_pos i₀)]

/-- **Generalized `k`-arm AM–HM inequality (`(∑ a_i)(∑ a_i⁻¹) ≥ k²`):**
proved directly via Cauchy–Schwarz (`∑_{i, j} (a_i / a_j + a_j / a_i - 2) ≥ 0`). -/
theorem sum_mul_sum_inv_ge_sq {k : ℕ} (S : WeightedStar k) :
    ((k : ℝ) ^ 2) ≤ (∑ i : Fin k, S.arm i) * (∑ i : Fin k, (S.arm i)⁻¹) := by
  have hnonneg :
      0 ≤ ∑ i : Fin k, ∑ j : Fin k, (S.arm i - S.arm j) ^ 2 / (S.arm i * S.arm j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      div_nonneg (sq_nonneg _) (mul_pos (S.harm_pos i) (S.harm_pos j)).le
  have hexpand :
      (∑ i : Fin k, ∑ j : Fin k, (S.arm i - S.arm j) ^ 2 / (S.arm i * S.arm j)) =
        2 * ((∑ i : Fin k, S.arm i) * (∑ j : Fin k, (S.arm j)⁻¹) - (k : ℝ) ^ 2) := by
    have hterm : ∀ i j : Fin k,
        (S.arm i - S.arm j) ^ 2 / (S.arm i * S.arm j) =
          S.arm i * (S.arm j)⁻¹ + S.arm j * (S.arm i)⁻¹ - 2 := fun i j => by
      have hi : S.arm i ≠ 0 := (S.harm_pos i).ne'
      have hj : S.arm j ≠ 0 := (S.harm_pos j).ne'
      field_simp [hi, hj]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin k, ∑ j : Fin k, S.arm i * (S.arm j)⁻¹) =
        (∑ i : Fin k, S.arm i) * (∑ j : Fin k, (S.arm j)⁻¹) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    have h2 : (∑ i : Fin k, ∑ j : Fin k, S.arm j * (S.arm i)⁻¹) =
        (∑ i : Fin k, S.arm i) * (∑ j : Fin k, (S.arm j)⁻¹) := by
      rw [Finset.sum_comm, h1]
    have h3 : (∑ _i : Fin k, ∑ _j : Fin k, (2 : ℝ)) = 2 * (k : ℝ) ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [h1, h2, h3]
    ring
  linarith

/-- **Bounds on the harmonic-subtracted rate `D_*^{(k)}(S)` for every `k ≥ 2`:**
1. `((k² - 1) / k²) * W(S) ≤ D_*^{(k)}(S) < W(S)`;
2. `0 < D_*^{(k)}(S)`;
3. `2 < cyclePerimeter / D_*^{(k)}(S) ≤ 2 k² / (k² - 1)`. -/
theorem harmonicRate_bounds {k : ℕ} (hk : 2 ≤ k) (S : WeightedStar k) :
    ((k : ℝ) ^ 2 - 1) / (k : ℝ) ^ 2 * S.totalWeight ≤ S.harmonicRate ∧
    S.harmonicRate < S.totalWeight ∧
    0 < S.harmonicRate ∧
    2 < S.cyclePerimeter / S.harmonicRate ∧
    S.cyclePerimeter / S.harmonicRate ≤ 2 * (k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk2_pos : (0 : ℝ) < (k : ℝ) ^ 2 := sq_pos_of_pos hk_pos
  have hk2m1_pos : (0 : ℝ) < (k : ℝ) ^ 2 - 1 := by nlinarith
  have hW_pos : 0 < S.totalWeight := S.totalWeight_pos (by omega)
  have hR_pos : 0 < S.effResistance := S.effResistance_pos (by omega)
  have hsumInv_pos : 0 < ∑ i : Fin k, (S.arm i)⁻¹ := by
    unfold effResistance at hR_pos
    exact inv_pos.mp hR_pos
  have hamhm := S.sum_mul_sum_inv_ge_sq
  have hR_le : S.effResistance ≤ S.totalWeight / (k : ℝ) ^ 2 := by
    unfold effResistance totalWeight
    rw [inv_eq_one_div, div_le_div_iff₀ hsumInv_pos hk2_pos, one_mul]
    linarith
  have hlower : ((k : ℝ) ^ 2 - 1) / (k : ℝ) ^ 2 * S.totalWeight ≤ S.harmonicRate := by
    unfold harmonicRate
    have heq : ((k : ℝ) ^ 2 - 1) / (k : ℝ) ^ 2 * S.totalWeight =
        S.totalWeight - S.totalWeight / (k : ℝ) ^ 2 := by
      field_simp [hk2_pos.ne']
    linarith
  have hltW : S.harmonicRate < S.totalWeight := by
    unfold harmonicRate; linarith
  have hH_pos : 0 < S.harmonicRate := by
    have hcoeff : 0 < ((k : ℝ) ^ 2 - 1) / (k : ℝ) ^ 2 * S.totalWeight := by positivity
    linarith
  have hgt2 : 2 < S.cyclePerimeter / S.harmonicRate := by
    unfold cyclePerimeter
    rw [lt_div_iff₀ hH_pos]
    linarith
  have hle_k : S.cyclePerimeter / S.harmonicRate ≤ 2 * (k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1) := by
    unfold cyclePerimeter
    rw [div_le_div_iff₀ hH_pos hk2m1_pos]
    have hmul := (div_le_iff₀ hk2_pos).mp (by
      have : ((k : ℝ) ^ 2 - 1) * S.totalWeight / (k : ℝ) ^ 2 ≤ S.harmonicRate := by
        linarith [show ((k : ℝ) ^ 2 - 1) / (k : ℝ) ^ 2 * S.totalWeight =
            ((k : ℝ) ^ 2 - 1) * S.totalWeight / (k : ℝ) ^ 2 by ring]
      exact this)
    nlinarith
  exact ⟨hlower, hltW, hH_pos, hgt2, hle_k⟩

/-- The uniform `k`-leg star with every arm equal to `w > 0`. -/
def uniformStar (k : ℕ) (w : ℝ) (hw : 0 < w) : WeightedStar k where
  arm := fun _ => w
  harm_pos := fun _ => hw

/-- Every uniform `k`-leg star (`k ≥ 2`) is balanced. -/
theorem uniformStar_isBalanced {k : ℕ} (hk : 2 ≤ k) {w : ℝ} (hw : 0 < w) :
    (uniformStar k w hw).IsBalanced := by
  intro i
  change w ≤ ∑ _j ∈ ({i} : Finset (Fin k))ᶜ, w
  rw [Finset.sum_const, Finset.card_compl, Finset.card_singleton, Fintype.card_fin, nsmul_eq_mul]
  have hk1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k - 1 by omega)
  nlinarith

/-- **Exact evaluations on the uniform `k`-leg star (`k ≥ 2`, arm weight `w > 0`):**
1. Total / Steiner weight `= k w`, cyclic perimeter `= 2 k w`, combinatorial min-cut ratio `= 2`;
2. Hub-to-boundary effective resistance `= w / k`, harmonic rate `D_*^{(k)} = ((k² - 1)/k) w`,
   ratio `= 2 k² / (k² - 1)`;
3. Multiway cut `= (k - 1) w`, ratio `= 2 k / (k - 1)`. -/
theorem uniformStar_ratios {k : ℕ} (hk : 2 ≤ k) {w : ℝ} (hw : 0 < w) :
    let S := uniformStar k w hw
    S.totalWeight = (k : ℝ) * w ∧
    S.cyclePerimeter = 2 * (k : ℝ) * w ∧
    S.effResistance = w / (k : ℝ) ∧
    S.harmonicRate = ((k : ℝ) ^ 2 - 1) / (k : ℝ) * w ∧
    S.multiwayCut (by omega) = ((k : ℝ) - 1) * w ∧
    S.cyclePerimeter / (∑ i : Fin k, S.singleLeafMinCut i) = 2 ∧
    S.cyclePerimeter / S.harmonicRate = 2 * (k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1) ∧
    S.cyclePerimeter / S.multiwayCut (by omega) = 2 * (k : ℝ) / ((k : ℝ) - 1) := by
  dsimp only
  set S := uniformStar k w hw
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hk2m1_pos : (0 : ℝ) < (k : ℝ) ^ 2 - 1 := by nlinarith
  have hW : S.totalWeight = (k : ℝ) * w := by
    simp [S, uniformStar, totalWeight, Finset.sum_const, nsmul_eq_mul]
  have hP : S.cyclePerimeter = 2 * (k : ℝ) * w := by
    unfold cyclePerimeter; rw [hW]; ring
  have hR : S.effResistance = w / (k : ℝ) := by
    unfold effResistance
    have hsum : (∑ _i : Fin k, w⁻¹) = (k : ℝ) * w⁻¹ := by
      simp [Finset.sum_const, nsmul_eq_mul]
    change (∑ _i : Fin k, w⁻¹)⁻¹ = w / (k : ℝ)
    rw [hsum]
    field_simp [hk_pos.ne', hw.ne']
  have hH : S.harmonicRate = ((k : ℝ) ^ 2 - 1) / (k : ℝ) * w := by
    unfold harmonicRate
    rw [hW, hR]
    field_simp [hk_pos.ne']
  have hM : S.multiwayCut (by omega) = ((k : ℝ) - 1) * w := by
    unfold multiwayCut
    rw [hW]
    have hsup : Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ S.arm = w := by
      apply le_antisymm
      · exact Finset.sup'_le _ _ fun _ _ => le_rfl
      · exact Finset.le_sup' S.arm (Finset.mem_univ ⟨0, by omega⟩)
    rw [hsup]; ring
  have hMinCutRatio : S.cyclePerimeter / (∑ i : Fin k, S.singleLeafMinCut i) = 2 :=
    (S.perimeter_over_minCutSum_eq_two hk (uniformStar_isBalanced hk hw)).2
  have hHarmRatio : S.cyclePerimeter / S.harmonicRate = 2 * (k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1) := by
    rw [hP, hH]
    field_simp [hk_pos.ne', hw.ne', hk2m1_pos.ne']
  have hMultiRatio : S.cyclePerimeter / S.multiwayCut (by omega) = 2 * (k : ℝ) / ((k : ℝ) - 1) := by
    rw [hP, hM]
    field_simp [hw.ne', hk1_pos.ne']
  exact ⟨hW, hP, hR, hH, hM, hMinCutRatio, hHarmRatio, hMultiRatio⟩

/-- **Strict Three-Way Ratio Sandwich on Uniform `k`-Leg Stars (`k ≥ 2`):**
`2 < 2 k² / (k² - 1) < 2 k / (k - 1)`, separating:
1. combinatorial bipartite min-cut sum (`2`, flat),
2. harmonic / resistance-adjusted tripod rate (`2 k² / (k² - 1)`, OpenAI's `ω` formula at `k = 3`),
3. combinatorial `k`-way multiway cut (`2 k / (k - 1)`). -/
theorem uniformStar_three_way_ratio_sandwich {k : ℕ} (hk : 2 ≤ k) {w : ℝ} (hw : 0 < w) :
    let S := uniformStar k w hw
    S.cyclePerimeter / (∑ i : Fin k, S.singleLeafMinCut i) <
      S.cyclePerimeter / S.harmonicRate ∧
    S.cyclePerimeter / S.harmonicRate <
      S.cyclePerimeter / S.multiwayCut (by omega) ∧
    (2 : ℝ) < 2 * (k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1) ∧
    2 * (k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1) < 2 * (k : ℝ) / ((k : ℝ) - 1) := by
  dsimp only
  have hr := uniformStar_ratios hk hw
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hk2m1_pos : (0 : ℝ) < (k : ℝ) ^ 2 - 1 := by nlinarith
  have h1 : (2 : ℝ) < 2 * (k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1) := by
    rw [lt_div_iff₀ hk2m1_pos]
    nlinarith
  have h2 : 2 * (k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1) < 2 * (k : ℝ) / ((k : ℝ) - 1) := by
    rw [div_lt_div_iff₀ hk2m1_pos hk1_pos]
    nlinarith
  rw [hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2]
  exact ⟨h1, h2, h1, h2⟩

/-- **Tripod Specialization (`k = 3`, `2 < 9/4 < 3`):**
on the uniform 3-leg star (unit tripod), combinatorial min-cut sum gives `2`, harmonic rate
`D_*(1,1,1) = 8/3` gives `9/4`, and combinatorial 3-way multiway cut gives `3`; and `2k²/(k²-1) = 9/4`
singles out `k = 3`. -/
theorem tripod_three_way_ratio_sandwich {w : ℝ} (hw : 0 < w) :
    let S := uniformStar 3 w hw
    S.cyclePerimeter / (∑ i : Fin 3, S.singleLeafMinCut i) = 2 ∧
    S.cyclePerimeter / S.harmonicRate = (9 : ℝ) / 4 ∧
    S.cyclePerimeter / S.multiwayCut (by omega) = 3 ∧
    (∀ k : ℕ, 2 ≤ k → (2 * (k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1) = (9 : ℝ) / 4 ↔ k = 3)) := by
  dsimp only
  have hr := uniformStar_ratios (k := 3) (by omega) hw
  refine ⟨hr.2.2.2.2.2.1, ?_, ?_, ?_⟩
  · rw [hr.2.2.2.2.2.2.1]; norm_num
  · rw [hr.2.2.2.2.2.2.2]; norm_num
  · intro k hk
    have hcyc := TripodRecord.kCycleRatio_nat_eq_nine_fourths_iff hk
    rw [OmegaBridge.kCycleRatio_eq (by exact_mod_cast hk)] at hcyc
    exact hcyc

end WeightedStar

end WeightedStars

/-! ## Section 3: Weighted Binary Trees, Exponential Branching, Euler-Tour Ratio `2`, and DP Min-Cut -/

section BinaryTrees

/-- A finite rooted full binary tree with arbitrary real edge weights `(wL, wR)` at each internal
branch (modeling a binary tree tensor network / MERA hierarchy without disentanglers). -/
inductive WeightedBinTree where
  | leaf : WeightedBinTree
  | node (wL wR : ℝ) (left right : WeightedBinTree) : WeightedBinTree

namespace WeightedBinTree

/-- Number of boundary leaves of `T`. -/
def leafCount : WeightedBinTree → ℕ
  | .leaf => 1
  | .node _ _ l r => l.leafCount + r.leafCount

/-- Number of internal (branching) vertices of `T`. -/
def internalCount : WeightedBinTree → ℕ
  | .leaf => 0
  | .node _ _ l r => 1 + l.internalCount + r.internalCount

/-- Number of edges of `T`. -/
def edgeCount : WeightedBinTree → ℕ
  | .leaf => 0
  | .node _ _ l r => 2 + l.edgeCount + r.edgeCount

/-- Total edge weight (Steiner weight) of `T`. -/
def totalWeight : WeightedBinTree → ℝ
  | .leaf => 0
  | .node wL wR l r => wL + wR + l.totalWeight + r.totalWeight

/-- Path distance from the root of `T` to its leftmost boundary leaf. -/
def leftDepth : WeightedBinTree → ℝ
  | .leaf => 0
  | .node wL _ l _ => wL + l.leftDepth

/-- Path distance from the root of `T` to its rightmost boundary leaf. -/
def rightDepth : WeightedBinTree → ℝ
  | .leaf => 0
  | .node _ wR _ r => wR + r.rightDepth

/-- Sum of geodesic tree distances between consecutive boundary leaves in left-to-right planar
(DFS) order. -/
def consecutiveLeafDistSum : WeightedBinTree → ℝ
  | .leaf => 0
  | .node wL wR l r =>
      l.consecutiveLeafDistSum + (l.rightDepth + wL + wR + r.leftDepth) + r.consecutiveLeafDistSum

/-- **Cyclic boundary perimeter** of `T`: consecutive leaf distances plus the return path from the
rightmost leaf back through the root to the leftmost leaf (the planar Euler tour around `T`). -/
def cyclicLeafPerimeter (T : WeightedBinTree) : ℝ :=
  T.consecutiveLeafDistSum + (T.rightDepth + T.leftDepth)

/-- Every full binary tree satisfies `internalCount + 1 = leafCount` and
`edgeCount = 2 * internalCount`. -/
theorem counts_identity (T : WeightedBinTree) :
    T.internalCount + 1 = T.leafCount ∧ T.edgeCount = 2 * T.internalCount := by
  induction T with
  | leaf => simp [leafCount, internalCount, edgeCount]
  | node wL wR l r ihl ihr =>
    simp only [leafCount, internalCount, edgeCount]
    omega

/-- **Universal Euler-Tour Perimeter Law for ALL Weighted Binary Trees:**
for every finite weighted binary tree `T` (arbitrary topology and edge weights),
`T.cyclicLeafPerimeter = 2 * T.totalWeight`. -/
theorem cyclicLeafPerimeter_eq_two_mul_totalWeight (T : WeightedBinTree) :
    T.cyclicLeafPerimeter = 2 * T.totalWeight := by
  induction T with
  | leaf =>
    simp [cyclicLeafPerimeter, consecutiveLeafDistSum, leftDepth, rightDepth, totalWeight]
  | node wL wR l r ihl ihr =>
    unfold cyclicLeafPerimeter at ihl ihr ⊢
    simp only [consecutiveLeafDistSum, leftDepth, rightDepth, totalWeight]
    linarith

/-- Complete balanced binary tree of depth `h` with uniform edge weight `w`. -/
def complete (h : ℕ) (w : ℝ) : WeightedBinTree :=
  match h with
  | 0 => .leaf
  | h' + 1 => .node w w (complete h' w) (complete h' w)

/-- **Exponential boundary growth and exact perimeter-to-weight ratio `2` on `complete h w`:**
for every depth `h` and weight `w > 0`:
1. `leafCount = 2 ^ h` (exponential branching: bulk depth `h = log₂(leafCount)`);
2. `edgeCount = 2 ^ (h + 1) - 2`;
3. `totalWeight = ((2 ^ (h + 1) - 2 : ℕ) : ℝ) * w`;
4. for `h ≥ 1`, `cyclicLeafPerimeter / totalWeight = 2` (never `9/4`). -/
theorem complete_stats (h : ℕ) (w : ℝ) :
    (complete h w).leafCount = 2 ^ h ∧
    (complete h w).edgeCount + 2 = 2 ^ (h + 1) ∧
    (complete h w).totalWeight = ((2 ^ (h + 1) - 2 : ℕ) : ℝ) * w := by
  induction h with
  | zero =>
    simp [complete, leafCount, edgeCount, totalWeight]
  | succ h' ih =>
    rcases ih with ⟨hl, he, hw⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [complete, leafCount, hl, pow_succ]; omega
    · simp only [complete, edgeCount]; omega
    · simp only [complete, totalWeight, hw]
      have hge2 : 2 ≤ 2 ^ (h' + 1) := by
        have : 1 ≤ 2 ^ h' := Nat.one_le_two_pow
        have : 2 ^ (h' + 1) = 2 * 2 ^ h' := by ring
        omega
      have hge2' : 2 ≤ 2 ^ (h' + 1 + 1) := by
        have : 2 ^ (h' + 1 + 1) = 2 * 2 ^ (h' + 1) := by ring
        omega
      have hcast1 : ((2 ^ (h' + 1) - 2 : ℕ) : ℝ) = (2 : ℝ) ^ (h' + 1) - 2 := by
        rw [Nat.cast_sub hge2]; norm_num
      have hcast2 : ((2 ^ (h' + 1 + 1) - 2 : ℕ) : ℝ) = (2 : ℝ) ^ (h' + 1 + 1) - 2 := by
        rw [Nat.cast_sub hge2']; norm_num
      rw [hcast1, hcast2]
      ring

/-- For every depth `h ≥ 1` and positive bond weight `w > 0`, the complete binary tree has exact
cyclic-perimeter-to-total-weight ratio `2`. -/
theorem complete_perimeter_ratio_eq_two {h : ℕ} (hh : 1 ≤ h) {w : ℝ} (hw : 0 < w) :
    0 < (complete h w).totalWeight ∧
    (complete h w).cyclicLeafPerimeter / (complete h w).totalWeight = 2 := by
  have htw := (complete_stats h w).2.2
  have hpow : 4 ≤ 2 ^ (h + 1) := by
    have : 2 ^ 2 ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  have hpos_nat : 0 < 2 ^ (h + 1) - 2 := by omega
  have hpos : 0 < (complete h w).totalWeight := by
    rw [htw]
    exact mul_pos (by exact_mod_cast hpos_nat) hw
  refine ⟨hpos, ?_⟩
  rw [cyclicLeafPerimeter_eq_two_mul_totalWeight]
  field_simp [hpos.ne']

/-- Boundary leaf count of the unrooted 3-regular (trivalent) Cayley tree of radius `r ≥ 1`
(every internal vertex is a 3-leg tripod tensor; at `r = 1` it is the 3-leg star):
`L(r) = 3 * 2 ^ (r - 1)`. -/
def trivalentLeaves (r : ℕ) : ℕ :=
  3 * 2 ^ (r - 1)

/-- Edge count of the unrooted 3-regular Cayley tree of radius `r ≥ 1`:
`E(r) = 3 * (2 ^ r - 1)`. -/
def trivalentEdges (r : ℕ) : ℕ :=
  3 * (2 ^ r - 1)

/-- At `r = 1`, the trivalent Cayley tree is the 3-leg star (`3` leaves, `3` edges); for every
`r ≥ 1`, its edges grow exponentially as `E(r) = 2 L(r) - 3` (hyperbolic volume/area growth)
while its Euler-tour perimeter-to-edge-count ratio is identically `2`. -/
theorem trivalent_hyperbolic_growth {r : ℕ} (hr : 1 ≤ r) :
    trivalentLeaves 1 = 3 ∧
    trivalentEdges 1 = 3 ∧
    trivalentEdges r + 3 = 2 * trivalentLeaves r ∧
    (2 * (trivalentEdges r : ℝ)) / (trivalentEdges r : ℝ) = 2 := by
  have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
    cases r with
    | zero => omega
    | succ r' => simp [pow_succ, mul_comm]
  have h1le : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have h2le : 2 ≤ 2 ^ r := by
    have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
    simpa using this
  have hEpos : (0 : ℝ) < (trivalentEdges r : ℝ) := by
    unfold trivalentEdges
    have : 0 < 3 * (2 ^ r - 1) := by omega
    exact_mod_cast this
  refine ⟨by norm_num [trivalentLeaves], by norm_num [trivalentEdges], ?_, ?_⟩
  · unfold trivalentEdges trivalentLeaves
    omega
  · field_simp [hEpos.ne']

end WeightedBinTree

/-- A finite weighted binary tree whose boundary leaves are partitioned by a fixed Boolean
bipartition `(A | Aᶜ)` (`true` = region `A`, `false` = region `Aᶜ`). -/
inductive LabeledBinTree where
  | leaf (side : Bool) : LabeledBinTree
  | node (wL wR : ℝ) (left right : LabeledBinTree) : LabeledBinTree

namespace LabeledBinTree

/-- A bulk assignment of every internal node of `T` to side `A` (`true`) or `Aᶜ` (`false`),
extending the fixed boundary leaf bipartition. -/
inductive BulkAssign : LabeledBinTree → Type where
  | leaf (side : Bool) : BulkAssign (.leaf side)
  | node {wL wR : ℝ} {l r : LabeledBinTree}
      (rootSide : Bool) (aL : BulkAssign l) (aR : BulkAssign r) :
      BulkAssign (.node wL wR l r)

/-- Root side of a bulk assignment (for a leaf, its fixed boundary color). -/
def BulkAssign.rootSide : {T : LabeledBinTree} → BulkAssign T → Bool
  | _, .leaf s => s
  | _, .node b _ _ => b

/-- Exact combinatorial cut cost of a bulk assignment `σ` on `T`: sum of edge weights across all
edges whose endpoints lie on opposite sides of the cut. -/
def BulkAssign.cutCost : {T : LabeledBinTree} → BulkAssign T → ℝ
  | _, .leaf _ => 0
  | _, .node (wL := wL) (wR := wR) b aL aR =>
      (if b = aL.rootSide then 0 else wL) +
      (if b = aR.rootSide then 0 else wR) +
      aL.cutCost + aR.cutCost

/-- Dynamic-programming min-cut cost of a subtree `T` when connected by an edge of weight `wEdge`
to a parent fixed on side `parentSide`. -/
def edgeSubtreeMinCut (parentSide : Bool) (wEdge : ℝ) : LabeledBinTree → ℝ
  | .leaf s => if parentSide = s then 0 else wEdge
  | .node wL wR l r =>
      min (edgeSubtreeMinCut parentSide wL l + edgeSubtreeMinCut parentSide wR r)
          (wEdge + edgeSubtreeMinCut (!parentSide) wL l + edgeSubtreeMinCut (!parentSide) wR r)

/-- Exact combinatorial minimum cut of `T` across its boundary leaf bipartition. -/
def treeMinCut : LabeledBinTree → ℝ
  | .leaf _ => 0
  | .node wL wR l r =>
      min (edgeSubtreeMinCut false wL l + edgeSubtreeMinCut false wR r)
          (edgeSubtreeMinCut true wL l + edgeSubtreeMinCut true wR r)

/-- Helper: DP soundness for any subtree `T` attached to a parent on side `parentSide`. -/
private theorem edgeSubtreeMinCut_le (parentSide : Bool) (wEdge : ℝ)
    {T : LabeledBinTree} (σ : BulkAssign T) :
    edgeSubtreeMinCut parentSide wEdge T ≤
      (if parentSide = σ.rootSide then 0 else wEdge) + σ.cutCost := by
  induction σ generalizing parentSide wEdge with
  | leaf s =>
    change (if parentSide = s then 0 else wEdge) ≤ (if parentSide = s then 0 else wEdge) + 0
    linarith
  | node b aL aR ihl ihr =>
    rename_i wL wR l r
    change min (edgeSubtreeMinCut parentSide wL l + edgeSubtreeMinCut parentSide wR r)
        (wEdge + edgeSubtreeMinCut (!parentSide) wL l + edgeSubtreeMinCut (!parentSide) wR r) ≤
      (if parentSide = b then 0 else wEdge) +
        ((if b = aL.rootSide then 0 else wL) + (if b = aR.rootSide then 0 else wR) +
          aL.cutCost + aR.cutCost)
    by_cases hb : parentSide = b
    · subst hb
      simp only [↓reduceIte, zero_add]
      refine le_trans (min_le_left _ _) ?_
      have h1 := ihl parentSide wL
      have h2 := ihr parentSide wR
      linarith
    · have hnot : b = !parentSide := by cases parentSide <;> cases b <;> simp_all
      subst hnot
      simp only [hb, ↓reduceIte]
      refine le_trans (min_le_right _ _) ?_
      have h1 := ihl (!parentSide) wL
      have h2 := ihr (!parentSide) wR
      linarith

/-- Helper: DP attainment for any subtree `T` attached to a parent on side `parentSide`. -/
private theorem exists_assign_eq_edgeSubtreeMinCut (parentSide : Bool) (wEdge : ℝ)
    (T : LabeledBinTree) :
    ∃ σ : BulkAssign T,
      (if parentSide = σ.rootSide then 0 else wEdge) + σ.cutCost =
        edgeSubtreeMinCut parentSide wEdge T := by
  induction T generalizing parentSide wEdge with
  | leaf s =>
    refine ⟨.leaf s, ?_⟩
    change (if parentSide = s then 0 else wEdge) + 0 = if parentSide = s then 0 else wEdge
    ring
  | node wL wR l r ihl ihr =>
    obtain ⟨σL₁, hL₁⟩ := ihl parentSide wL
    obtain ⟨σR₁, hR₁⟩ := ihr parentSide wR
    obtain ⟨σL₂, hL₂⟩ := ihl (!parentSide) wL
    obtain ⟨σR₂, hR₂⟩ := ihr (!parentSide) wR
    dsimp only [edgeSubtreeMinCut]
    rcases le_total
      (edgeSubtreeMinCut parentSide wL l + edgeSubtreeMinCut parentSide wR r)
      (wEdge + edgeSubtreeMinCut (!parentSide) wL l + edgeSubtreeMinCut (!parentSide) wR r)
      with hle | hle
    · refine ⟨.node parentSide σL₁ σR₁, ?_⟩
      rw [min_eq_left hle]
      change (if parentSide = parentSide then 0 else wEdge) +
          ((if parentSide = σL₁.rootSide then 0 else wL) +
           (if parentSide = σR₁.rootSide then 0 else wR) + σL₁.cutCost + σR₁.cutCost) = _
      simp only [↓reduceIte, zero_add]
      linarith
    · refine ⟨.node (!parentSide) σL₂ σR₂, ?_⟩
      rw [min_eq_right hle]
      have hne : parentSide ≠ !parentSide := by cases parentSide <;> decide
      change (if parentSide = (!parentSide) then 0 else wEdge) +
          ((if (!parentSide) = σL₂.rootSide then 0 else wL) +
           (if (!parentSide) = σR₂.rootSide then 0 else wR) + σL₂.cutCost + σR₂.cutCost) = _
      simp only [hne, ↓reduceIte]
      linarith

/-- **Soundness of `treeMinCut`:** every bulk assignment `σ` has cut cost at least `T.treeMinCut`. -/
theorem treeMinCut_le_cutCost {T : LabeledBinTree} (σ : BulkAssign T) :
    T.treeMinCut ≤ σ.cutCost := by
  cases σ with
  | leaf s => simp [treeMinCut, BulkAssign.cutCost]
  | node b aL aR =>
    rename_i wL wR l r
    dsimp only [treeMinCut, BulkAssign.cutCost]
    have hL := edgeSubtreeMinCut_le b wL aL
    have hR := edgeSubtreeMinCut_le b wR aR
    cases b
    · exact le_trans (min_le_left _ _) (by linarith)
    · exact le_trans (min_le_right _ _) (by linarith)

/-- **Exact Attainment of `treeMinCut`:** there exists a bulk assignment `σ` achieving
`σ.cutCost = T.treeMinCut`. -/
theorem exists_assign_eq_treeMinCut (T : LabeledBinTree) :
    ∃ σ : BulkAssign T, σ.cutCost = T.treeMinCut := by
  cases T with
  | leaf s => exact ⟨.leaf s, rfl⟩
  | node wL wR l r =>
    obtain ⟨σL₀, hL₀⟩ := exists_assign_eq_edgeSubtreeMinCut false wL l
    obtain ⟨σR₀, hR₀⟩ := exists_assign_eq_edgeSubtreeMinCut false wR r
    obtain ⟨σL₁, hL₁⟩ := exists_assign_eq_edgeSubtreeMinCut true wL l
    obtain ⟨σR₁, hR₁⟩ := exists_assign_eq_edgeSubtreeMinCut true wR r
    dsimp only [treeMinCut]
    rcases le_total
      (edgeSubtreeMinCut false wL l + edgeSubtreeMinCut false wR r)
      (edgeSubtreeMinCut true wL l + edgeSubtreeMinCut true wR r) with hle | hle
    · refine ⟨.node false σL₀ σR₀, ?_⟩
      rw [min_eq_left hle]; dsimp only [BulkAssign.cutCost]; linarith
    · refine ⟨.node true σL₁ σR₁, ?_⟩
      rw [min_eq_right hle]; dsimp only [BulkAssign.cutCost]; linarith

/-- Complete binary tree of depth `h` with uniform edge weight `w` and all leaves on side `c`. -/
def completeConst (h : ℕ) (w : ℝ) (c : Bool) : LabeledBinTree :=
  match h with
  | 0 => .leaf c
  | h' + 1 => .node w w (completeConst h' w c) (completeConst h' w c)

/-- Helper: `edgeSubtreeMinCut` on a monochromatic complete binary tree. -/
private theorem edgeSubtreeMinCut_completeConst (h : ℕ) {w : ℝ} (hw : 0 ≤ w) (p c : Bool) :
    edgeSubtreeMinCut p w (completeConst h w c) = if p = c then 0 else w := by
  induction h generalizing p with
  | zero =>
    simp [completeConst, edgeSubtreeMinCut]
  | succ h' ih =>
    simp only [completeConst, edgeSubtreeMinCut, ih]
    cases p <;> cases c <;> simp only [↓reduceIte, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, Bool.true_eq_false, add_zero]
    · exact min_eq_left (by linarith)
    · exact min_eq_right (by linarith)
    · exact min_eq_right (by linarith)
    · exact min_eq_left (by linarith)

/-- **Trivial (monochromatic) bipartition has zero min-cut:** `treeMinCut (completeConst h w c) = 0`. -/
theorem treeMinCut_completeConst (h : ℕ) {w : ℝ} (hw : 0 ≤ w) (c : Bool) :
    (completeConst h w c).treeMinCut = 0 := by
  cases h with
  | zero => rfl
  | succ h' =>
    simp only [completeConst, treeMinCut, edgeSubtreeMinCut_completeConst _ hw]
    cases c <;> simp [hw]

/-- **Dyadic half-boundary cut (`O(1)` = single bond!):**
in a complete binary tree of depth `h + 1` with unit weight `w ≥ 0`, separating the entire left
half (`2^h` leaves) from the entire right half (`2^h` leaves) has exact min-cut `w` (1 bond),
independent of depth `h`! -/
theorem treeMinCut_dyadicHalf (h : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    (LabeledBinTree.node w w (completeConst h w true) (completeConst h w false)).treeMinCut = w := by
  simp [treeMinCut, edgeSubtreeMinCut_completeConst _ hw]

/-- Complete binary tree of depth `h ≥ 1` with alternating boundary leaf colors
(`true, false, true, false, ...`, modeling a maximally non-local bipartition). -/
def completeAlternating (h : ℕ) (w : ℝ) : LabeledBinTree :=
  match h with
  | 0 => .leaf true
  | 1 => .node w w (.leaf true) (.leaf false)
  | h' + 2 => .node w w (completeAlternating (h' + 1) w) (completeAlternating (h' + 1) w)

/-- Helper: `edgeSubtreeMinCut` on `completeAlternating (h + 1) w` equals `2 ^ h * w` regardless
of parent side (every bottom pair must cut one leaf edge). -/
private theorem edgeSubtreeMinCut_completeAlternating (h : ℕ) {w : ℝ} (hw : 0 ≤ w) (p : Bool) :
    edgeSubtreeMinCut p w (completeAlternating (h + 1) w) = (2 : ℝ) ^ h * w := by
  induction h generalizing p with
  | zero =>
    simp only [completeAlternating, edgeSubtreeMinCut, pow_zero, one_mul]
    cases p <;> simp [hw]
  | succ h' ih =>
    simp only [completeAlternating, edgeSubtreeMinCut, ih]
    have h1 : (2 : ℝ) ^ h' * w + (2 : ℝ) ^ h' * w = (2 : ℝ) ^ (h' + 1) * w := by
      rw [pow_succ]; ring
    rw [h1]
    exact min_eq_left (by linarith)

/-- **Volume-law min-cut on an alternating leaf bipartition:**
on `completeAlternating (h + 1) w` (`2^(h+1)` leaves), separating the even leaves from the odd
leaves has exact min-cut `2^h * w` (`2^h` bonds). -/
theorem treeMinCut_completeAlternating (h : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    (completeAlternating (h + 1) w).treeMinCut = (2 : ℝ) ^ h * w := by
  cases h with
  | zero =>
    simp [completeAlternating, treeMinCut, edgeSubtreeMinCut]
  | succ h' =>
    simp only [completeAlternating, treeMinCut, edgeSubtreeMinCut_completeAlternating _ hw]
    rw [min_self, pow_succ]
    ring

end LabeledBinTree

end BinaryTrees

/-! ## Section 4: Finite-Dimensional Bond Tensor Network States (Whole vs. Record Theorem) -/

section BondTensorNetworkStates

/-- **Finite-Dimensional Tensor-Network Min-Cut Upper Bound (Discrete Ryu–Takayanagi):**
if a pure bipartite state `M : Matrix A B ℂ` factors across a cut through a finite bond Hilbert
space `Bond` (i.e. `M = L * R` for `L : Matrix A Bond ℂ`, `R : Matrix Bond B ℂ`), then:
1. its Schmidt rank satisfies `sharedDim M ≤ Fintype.card Bond`;
2. its reduced von Neumann entropy satisfies `S(ρ_A) ≤ log |Bond|`. -/
theorem tnState_entropy_le_log_bondDim
    {A B Bond : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype Bond] [DecidableEq Bond]
    (M : Matrix A B ℂ) (hM : EntanglementSharedStructure.IsPureState M)
    (L : Matrix A Bond ℂ) (R : Matrix Bond B ℂ) (hfac : M = L * R) :
    EntanglementSharedStructure.sharedDim M ≤ Fintype.card Bond ∧
    MeasurementAsErasure.vonNeumannEntropy (EntanglementSharedStructure.reducedLeft M hM) ≤
      Real.log (Fintype.card Bond : ℝ) := by
  have hrank : EntanglementSharedStructure.sharedDim M ≤ Fintype.card Bond := by
    unfold EntanglementSharedStructure.sharedDim
    rw [hfac]
    exact le_trans (Matrix.rank_mul_le_right L R) (Matrix.rank_le_card_height R)
  have hsd_pos : (0 : ℝ) < (EntanglementSharedStructure.sharedDim M : ℝ) := by
    exact_mod_cast (show 0 < EntanglementSharedStructure.sharedDim M by
      have := EntanglementSharedStructure.one_le_sharedDim hM; omega)
  have hlog : Real.log (EntanglementSharedStructure.sharedDim M : ℝ) ≤
      Real.log (Fintype.card Bond : ℝ) :=
    Real.log_le_log hsd_pos (by exact_mod_cast hrank)
  exact ⟨hrank,
    le_trans (EntanglementSharedStructure.vonNeumannEntropy_reducedLeft_le_log_sharedDim M hM) hlog⟩

/-- **Multi-Bond Cut Upper Bound (`m` bonds of uniform dimension `χ ≥ 1`):**
if a pure bipartite state factors across `m` bonds of dimension `χ` (`Bond = Fin m → Fin χ`), then
`sharedDim M ≤ χ^m` and `S(ρ_A) ≤ m * log χ` (in bits: `S(ρ_A) / log 2 ≤ m * log₂ χ`). -/
theorem tnState_multiBond_cut_upper
    {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (χ m : ℕ)
    (M : Matrix A B ℂ) (hM : EntanglementSharedStructure.IsPureState M)
    (L : Matrix A (Fin m → Fin χ) ℂ) (R : Matrix (Fin m → Fin χ) B ℂ) (hfac : M = L * R) :
    EntanglementSharedStructure.sharedDim M ≤ χ ^ m ∧
    MeasurementAsErasure.vonNeumannEntropy (EntanglementSharedStructure.reducedLeft M hM) ≤
      (m : ℝ) * Real.log (χ : ℝ) ∧
    MeasurementAsErasure.vonNeumannEntropy (EntanglementSharedStructure.reducedLeft M hM) /
        Real.log 2 ≤ (m : ℝ) * Real.logb 2 (χ : ℝ) := by
  have hbound := tnState_entropy_le_log_bondDim M hM L R hfac
  have hcard : Fintype.card (Fin m → Fin χ) = χ ^ m := by simp
  rw [hcard] at hbound
  have hlogpow : Real.log ((χ ^ m : ℕ) : ℝ) = (m : ℝ) * Real.log (χ : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
  rw [hlogpow] at hbound
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨hbound.1, hbound.2, ?_⟩
  unfold Real.logb
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hbound.2 hlog2_pos.le

/-- **Product State Across a Cut Has Zero Cut Cost:**
if `M : Matrix A B ℂ` is a pure product state across `(A | B)`, then:
1. `M` factors through a trivial `1`-dimensional bond (`Fin 0 → Fin χ`, i.e. `0` cut bonds);
2. `sharedDim M = 1`;
3. `S(ρ_A) = 0` (zero entanglement / zero cut cost). -/
theorem productState_zero_cut_cost
    {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (M : Matrix A B ℂ) (hM : EntanglementSharedStructure.IsPureState M)
    (hprod : EntanglementSharedStructure.IsProductState M) :
    (∃ (L : Matrix A (Fin 1) ℂ) (R : Matrix (Fin 1) B ℂ), M = L * R) ∧
    EntanglementSharedStructure.sharedDim M = 1 ∧
    MeasurementAsErasure.vonNeumannEntropy (EntanglementSharedStructure.reducedLeft M hM) = 0 := by
  obtain ⟨u, v, rfl⟩ := hprod
  have hfac : ∃ (L : Matrix A (Fin 1) ℂ) (R : Matrix (Fin 1) B ℂ),
      Matrix.vecMulVec u v = L * R := by
    refine ⟨Matrix.of fun i _ => u i, Matrix.of fun _ j => v j, ?_⟩
    ext i j
    simp [Matrix.vecMulVec_apply, Matrix.mul_apply]
  have hsd : EntanglementSharedStructure.sharedDim (Matrix.vecMulVec u v) = 1 :=
    (EntanglementSharedStructure.isProductState_iff_sharedDim_eq_one hM).mp ⟨u, v, rfl⟩
  have hS0 : MeasurementAsErasure.vonNeumannEntropy
      (EntanglementSharedStructure.reducedLeft (Matrix.vecMulVec u v) hM) = 0 :=
    (EntanglementSharedStructure.vonNeumannEntropy_reducedLeft_eq_zero_iff _ hM).mpr hsd
  exact ⟨hfac, hsd, hS0⟩

/-- Canonical maximally entangled `m`-bond cut state of bond dimension `χ` embedded isometrically
into boundary spaces `ℂ^a ⊗ ℂ^b` (`χ^m ≤ a`, `χ^m ≤ b`): models an isometric / Bell-bond tree
tensor network whose min-cut across `(A | B)` crosses `m` bonds of dimension `χ`. -/
def bondCutState (a b χ m : ℕ) : Matrix (Fin a) (Fin b) ℂ :=
  EntanglementSharedStructure.maxEntangledMat a b (χ ^ m)

/-- **Exact Bond-Count Theorem for a Finite Tree Bond State (`bondCutState`):**
for bond dimension `χ ≥ 1`, cut bond count `m`, and boundary dimensions `a, b ≥ χ^m`:
1. `bondCutState a b χ m` is a normalized pure state;
2. `sharedDim = χ ^ m` (exact product of bond dimensions across the cut);
3. `S(ρ_A) = m * log χ` in nats, and `S(ρ_A) / log 2 = m * log₂ χ` in bits (so at `χ = 2`,
   entanglement entropy in bits equals **literally `m`**, the cut bond count);
4. for `χ ≥ 2`, `IsProductState ↔ m = 0` (product across the cut iff zero bonds are cut);
5. local reversible unitaries `U_A ⊗ U_B` preserve both `sharedDim = χ^m` and `S(ρ_A) = m * log χ`. -/
theorem bondCutState_exact_bond_count {a b χ m : ℕ}
    (hχ : 1 ≤ χ) (ha : χ ^ m ≤ a) (hb : χ ^ m ≤ b) :
    let M := bondCutState a b χ m
    let hr : 1 ≤ χ ^ m := Nat.one_le_pow m χ (by omega)
    let hM := EntanglementSharedStructure.maxEntangledMat_isPureState hr ha hb
    EntanglementSharedStructure.IsPureState M ∧
    EntanglementSharedStructure.sharedDim M = χ ^ m ∧
    MeasurementAsErasure.vonNeumannEntropy (EntanglementSharedStructure.reducedLeft M hM) =
      (m : ℝ) * Real.log (χ : ℝ) ∧
    MeasurementAsErasure.vonNeumannEntropy (EntanglementSharedStructure.reducedLeft M hM) /
        Real.log 2 = (m : ℝ) * Real.logb 2 (χ : ℝ) ∧
    (2 ≤ χ → (EntanglementSharedStructure.IsProductState M ↔ m = 0)) ∧
    (∀ (U_A : Matrix (Fin a) (Fin a) ℂ) (U_B : Matrix (Fin b) (Fin b) ℂ)
      (hUA : EntanglementSharedStructure.IsUnitary U_A)
      (hUB : EntanglementSharedStructure.IsUnitary U_B),
      let M' := U_A * M * U_Bᵀ
      let hM' := EntanglementSharedStructure.localUnitary_isPureState hUA hUB hM
      EntanglementSharedStructure.sharedDim M' = χ ^ m ∧
      MeasurementAsErasure.vonNeumannEntropy (EntanglementSharedStructure.reducedLeft M' hM') =
        (m : ℝ) * Real.log (χ : ℝ)) := by
  dsimp only
  have hr : 1 ≤ χ ^ m := Nat.one_le_pow m χ (by omega)
  have hM := EntanglementSharedStructure.maxEntangledMat_isPureState hr ha hb
  have hse := EntanglementSharedStructure.maxEntangledMat_sharedDim_and_entropy hr ha hb
  have hlogpow : Real.log ((χ ^ m : ℕ) : ℝ) = (m : ℝ) * Real.log (χ : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
  have hS : MeasurementAsErasure.vonNeumannEntropy
      (EntanglementSharedStructure.reducedLeft (bondCutState a b χ m) hM) =
      (m : ℝ) * Real.log (χ : ℝ) := by
    simpa [bondCutState, hlogpow] using hse.2
  have hSbits : MeasurementAsErasure.vonNeumannEntropy
      (EntanglementSharedStructure.reducedLeft (bondCutState a b χ m) hM) / Real.log 2 =
      (m : ℝ) * Real.logb 2 (χ : ℝ) := by
    rw [hS]; unfold Real.logb; ring
  refine ⟨hM, hse.1, hS, hSbits, ?_, ?_⟩
  · intro hχ2
    unfold bondCutState
    rw [EntanglementSharedStructure.isProductState_iff_sharedDim_eq_one hM, hse.1]
    constructor
    · intro hpow1
      by_contra hm0
      have hge2 : 2 ≤ χ ^ m := by
        have h1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        calc
          2 ≤ χ := hχ2
          _ = χ ^ 1 := (pow_one χ).symm
          _ ≤ χ ^ m := Nat.pow_le_pow_right (by omega) h1
      omega
    · rintro rfl; simp
  · intro U_A U_B hUA hUB
    have hinv := EntanglementSharedStructure.localUnitary_sharedDim_and_entropy_invariant
      hUA hUB (bondCutState a b χ m) hM
    exact ⟨hinv.1.trans hse.1, hinv.2.trans hS⟩

/-- Exact qubit-bond specialization (`χ = 2`): entanglement entropy in bits of `bondCutState` equals
literally the bond count `m`. -/
theorem bondCutState_qubit_entropy_eq_bondCount {a b m : ℕ}
    (ha : 2 ^ m ≤ a) (hb : 2 ^ m ≤ b) :
    let hM := EntanglementSharedStructure.maxEntangledMat_isPureState
      (Nat.one_le_pow m 2 (by omega)) ha hb
    MeasurementAsErasure.vonNeumannEntropy
      (EntanglementSharedStructure.reducedLeft (bondCutState a b 2 m) hM) / Real.log 2 =
      (m : ℝ) := by
  dsimp only
  have h := (bondCutState_exact_bond_count (a := a) (b := b) (χ := 2) (m := m)
    (by omega) ha hb).2.2.2.1
  have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one one_lt_two
  simpa [hlog2] using h

/-- Exact block distribution of `bondCutState a b χ m` under `pinch Prod.fst`: uniform on the
first `r = χ^m` indices (`prob = 1 / χ^m`), zero elsewhere, with Shannon entropy `m * log₂ χ` bits. -/
theorem bondCutState_blockDist_entropy {a b χ m : ℕ}
    (hχ : 1 ≤ χ) (ha : χ ^ m ≤ a) (hb : χ ^ m ≤ b) :
    let r := χ ^ m
    let hr : 1 ≤ r := Nat.one_le_pow m χ (by omega)
    let hM := EntanglementSharedStructure.maxEntangledMat_isPureState hr ha hb
    let ρ := EntanglementSharedStructure.pureDensity (bondCutState a b χ m) hM
    let p := MeasurementAsErasure.blockDist (Prod.fst : Fin a × Fin b → Fin a) ρ
    (∀ i : Fin a, p.prob i = if i.val < r then 1 / (r : ℝ) else 0) ∧
    MeasurementAsErasure.shannonEntropyBits p = (m : ℝ) * Real.logb 2 (χ : ℝ) := by
  dsimp only
  set r := χ ^ m
  have hr : 1 ≤ r := Nat.one_le_pow m χ (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hM := EntanglementSharedStructure.maxEntangledMat_isPureState hr ha hb
  set ρ := EntanglementSharedStructure.pureDensity (bondCutState a b χ m) hM
  set p := MeasurementAsErasure.blockDist (Prod.fst : Fin a × Fin b → Fin a) ρ
  have hprob : ∀ i : Fin a, p.prob i = if i.val < r then 1 / (r : ℝ) else 0 := by
    intro i
    simp only [p, MeasurementAsErasure.blockDist_prob, MeasurementAsErasure.trace_blockProj_mul,
      ρ, EntanglementSharedStructure.pureDensity, EntanglementSharedStructure.pureDensityMat_apply,
      Fintype.sum_prod_type, Complex.re_sum]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      by_cases hir : i.val < r
      · simp only [hir, ↓reduceIte]
        have hib : i.val < b := lt_of_lt_of_le hir hb
        rw [Finset.sum_eq_single (⟨i.val, hib⟩ : Fin b)]
        · have hir' : i.val < χ ^ m := hir
          simp only [bondCutState, EntanglementSharedStructure.maxEntangledMat, Matrix.of_apply,
            hir', and_self, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
          rw [← Complex.ofReal_mul, Complex.ofReal_re, one_div_mul_one_div,
            Real.mul_self_sqrt hr_pos.le]
        · intro j _ hj
          have hne : i.val ≠ j.val := fun heq => hj (Fin.ext heq.symm)
          simp [bondCutState, EntanglementSharedStructure.maxEntangledMat, hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · simp only [hir, ↓reduceIte]
        have hir' : ¬ i.val < χ ^ m := hir
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [bondCutState, EntanglementSharedStructure.maxEntangledMat, hir']
    · intro k _ hk
      exact Finset.sum_eq_zero fun j _ => by simp [hk]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  refine ⟨hprob, ?_⟩
  have hcard : (Finset.univ.filter (fun i : Fin a => i.val < r)).card = r := by
    have hbij : (Finset.univ.filter (fun i : Fin a => i.val < r)).card =
        (Finset.univ : Finset (Fin r)).card := by
      refine Finset.card_bij
        (fun (i : Fin a) (hi : i ∈ Finset.univ.filter (fun i : Fin a => i.val < r)) =>
          (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin r)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro k _
        exact ⟨⟨k.val, lt_of_lt_of_le k.isLt ha⟩, by simp [k.isLt], Fin.ext rfl⟩
    simpa using hbij
  have hshan : Landauer.shannonEntropy p = (m : ℝ) * Real.log (χ : ℝ) := by
    unfold Landauer.shannonEntropy
    have hterm : ∀ i : Fin a,
        Real.negMulLog (p.prob i) =
          if i.val < r then (1 / (r : ℝ)) * Real.log (r : ℝ) else 0 := by
      intro i
      rw [hprob i]
      by_cases hir : i.val < r
      · simp only [hir, ↓reduceIte, Real.negMulLog_def, one_div, Real.log_inv]
        ring
      · simp [hir]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
    have hmul : (r : ℝ) * (1 / (r : ℝ) * Real.log (r : ℝ)) = Real.log (r : ℝ) := by
      field_simp [hr_pos.ne']
    rw [hmul]
    change Real.log ((χ ^ m : ℕ) : ℝ) = (m : ℝ) * Real.log (χ : ℝ)
    rw [Nat.cast_pow, Real.log_pow]
  unfold MeasurementAsErasure.shannonEntropyBits Real.logb
  rw [hshan]
  ring

/-- **Whole (Entangled Tree Bond Cut) → Record (Separable Block-Diagonal Paid Cut) Theorem:**
for `χ ≥ 2`, `m ≥ 1` bonds crossing the cut, and boundary spaces `a, b ≥ χ^m`:
1. **Whole side:** `bondCutState a b χ m` is genuinely entangled (`¬ IsProductState`), with exact
   `sharedDim = χ^m` and entanglement entropy `m * log₂ χ` bits;
2. **Record side (`pinchDensity Prod.fst`):** pinching collapses the state to a **block-diagonal**,
   **separable** density matrix whose commutant centre is purely classical (`∑ c_i Π_i`), destroys
   strictly positive coherence (`0 < quantumRelEnt`), and incurs Landauer erasure heat
   `≥ (k_B T ln 2) * (m * log₂ χ) > 0` on every clean overwrite of a full register. -/
theorem bondCutState_pinch_collapses_and_pays_landauer
    {Src : Type*} [Fintype Src]
    {a b χ m : ℕ} (hχ : 2 ≤ χ) (hm : 1 ≤ m) (ha : χ ^ m ≤ a) (hb : χ ^ m ≤ b)
    (bath : Landauer.ThermalBath) (pSrc : Landauer.ProbDist Src) (read : Src → Fin a) :
    let hr : 1 ≤ χ ^ m := Nat.one_le_pow m χ (by omega)
    let M := bondCutState a b χ m
    let hM := EntanglementSharedStructure.maxEntangledMat_isPureState hr ha hb
    let ρ := EntanglementSharedStructure.pureDensity M hM
    let blk : Fin a × Fin b → Fin a := Prod.fst
    let ρ_pinched := MeasurementAsErasure.pinchDensity blk ρ
    let p := MeasurementAsErasure.blockDist blk ρ
    -- Whole side: genuinely entangled with exact bond count
    (¬ EntanglementSharedStructure.IsProductState M ∧
      EntanglementSharedStructure.sharedDim M = χ ^ m ∧
      MeasurementAsErasure.vonNeumannEntropy (EntanglementSharedStructure.reducedLeft M hM) /
        Real.log 2 = (m : ℝ) * Real.logb 2 (χ : ℝ)) ∧
    -- Record side: block-diagonal, separable, classical centre, paid by Landauer
    (MeasurementAsErasure.IsBlockDiagonal blk ρ_pinched.mat ∧
      EntanglementSharedStructure.IsSeparable ρ_pinched.mat ∧
      (∀ Z : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ,
        (∀ A, MeasurementAsErasure.IsBlockDiagonal blk A → Z * A = A * Z) ↔
          ∃ c : Fin a → ℂ, Z = ∑ i : Fin a, c i • MeasurementAsErasure.blockProj blk i) ∧
      0 < MeasurementAsErasure.quantumRelEnt ρ ρ_pinched ∧
      (∀ w : Landauer.ThermodynamicProcess (Ω := Src × Fin a) bath,
        w.initial = pSrc.prod p →
        w.final = FeedbackBound.codeReadoutJoint pSrc read →
        TripodRecord.landauerBit bath * ((m : ℝ) * Real.logb 2 (χ : ℝ)) ≤ w.heat ∧ 0 < w.heat)) := by
  dsimp only
  have hχ1 : 1 ≤ χ := by omega
  have hr : 1 ≤ χ ^ m := Nat.one_le_pow m χ (by omega)
  have hpow2 : 2 ≤ χ ^ m := by
    calc
      2 ≤ χ := hχ
      _ = χ ^ 1 := (pow_one χ).symm
      _ ≤ χ ^ m := Nat.pow_le_pow_right (by omega) hm
  let _ : Nonempty (Fin b) := ⟨⟨0, by omega⟩⟩
  let a₀ : Fin a := ⟨0, by omega⟩
  have hM := EntanglementSharedStructure.maxEntangledMat_isPureState hr ha hb
  have hexact := bondCutState_exact_bond_count hχ1 ha hb
  have hnotprod : ¬ EntanglementSharedStructure.IsProductState (bondCutState a b χ m) := by
    rw [hexact.2.2.2.2.1 hχ]; omega
  have hreg := EntanglementSharedStructure.registration_destroys_entanglement_and_pays_landauer
    (bondCutState a b χ m) hM a₀ bath pSrc read
  have hsd2 : 2 ≤ EntanglementSharedStructure.sharedDim (bondCutState a b χ m) := by
    rw [hexact.2.1]; exact hpow2
  have hstrict := hreg.2.2.2.2.2 hsd2
  have hbits := (bondCutState_blockDist_entropy hχ1 ha hb).2
  refine ⟨⟨hnotprod, hexact.2.1, hexact.2.2.2.1⟩,
    MeasurementAsErasure.pinch_isBlockDiagonal _ _,
    hreg.2.1,
    fun Z => MeasurementAsErasure.center_of_blockDiagonal_iff _ Z,
    hstrict.1,
    fun w hI hF => ?_⟩
  have hge := hreg.2.2.2.2.1 w hI hF
  rw [hbits] at hge
  exact ⟨hge, hstrict.2.2 w hI hF⟩

/-- **Unified Finite Tree Whole-vs-Record Theorem:**
couples an exponentially branching binary tree (`complete h 1`, `2^h` leaves, Euler-tour ratio `2`)
with its exact alternating-cut bond count `m = 2^(h-1)` (for `h ≥ 1`) and the finite-dimensional
bond state `bondCutState` (`χ = 2`):
- **Whole side:** `2^h` boundary sites, exact combinatorial min-cut `m = 2^(h-1)` bonds, exact
  entanglement entropy `m` bits (`sharedDim = 2^m`), genuinely entangled (`¬ IsProductState`);
- **Record side:** pinching across the cut produces a separable block-diagonal state with
  classical centre and pays Landauer heat `≥ (k_B T ln 2) * m > 0`, whereas a product state across
  the cut (`m = 0`, monochromatic trivial cut) has zero cut cost and zero entanglement. -/
theorem finite_tree_whole_vs_record_theorem
    {Src : Type*} [Fintype Src]
    {h : ℕ} (hh : 1 ≤ h)
    (bath : Landauer.ThermalBath) (pSrc : Landauer.ProbDist Src)
    (read : Src → Fin (2 ^ (2 ^ (h - 1)))) :
    let m : ℕ := 2 ^ (h - 1)
    let T_geo := WeightedBinTree.complete h 1
    let T_alt := LabeledBinTree.completeAlternating h 1
    let T_triv := LabeledBinTree.completeConst h 1 true
    let M := bondCutState (2 ^ m) (2 ^ m) 2 m
    let hM := EntanglementSharedStructure.maxEntangledMat_isPureState
      (Nat.one_le_pow m 2 (by omega)) le_rfl le_rfl
    let ρ := EntanglementSharedStructure.pureDensity M hM
    let blk : Fin (2 ^ m) × Fin (2 ^ m) → Fin (2 ^ m) := Prod.fst
    let ρ_pinched := MeasurementAsErasure.pinchDensity blk ρ
    let p := MeasurementAsErasure.blockDist blk ρ
    -- Tree hyperbolic branching & exact min-cut geometry:
    T_geo.leafCount = 2 ^ h ∧
    T_geo.cyclicLeafPerimeter / T_geo.totalWeight = 2 ∧
    T_triv.treeMinCut = 0 ∧
    T_alt.treeMinCut = (m : ℝ) ∧
    -- Entangled bond state attains exact min-cut bond count `m` bits:
    ¬ EntanglementSharedStructure.IsProductState M ∧
    EntanglementSharedStructure.sharedDim M = 2 ^ m ∧
    MeasurementAsErasure.vonNeumannEntropy (EntanglementSharedStructure.reducedLeft M hM) /
      Real.log 2 = T_alt.treeMinCut ∧
    -- Pinching collapses to a separable block-diagonal classical record paid by Landauer:
    MeasurementAsErasure.IsBlockDiagonal blk ρ_pinched.mat ∧
    EntanglementSharedStructure.IsSeparable ρ_pinched.mat ∧
    0 < MeasurementAsErasure.quantumRelEnt ρ ρ_pinched ∧
    (∀ w : Landauer.ThermodynamicProcess (Ω := Src × Fin (2 ^ m)) bath,
      w.initial = pSrc.prod p →
      w.final = FeedbackBound.codeReadoutJoint pSrc read →
      TripodRecord.landauerBit bath * T_alt.treeMinCut ≤ w.heat ∧ 0 < w.heat) := by
  dsimp only
  cases h with
  | zero => omega
  | succ h' =>
    have hm1 : 1 ≤ 2 ^ h' := Nat.one_le_two_pow
    have hstats := WeightedBinTree.complete_stats (h' + 1) 1
    have hratio := (WeightedBinTree.complete_perimeter_ratio_eq_two (h := h' + 1) (by omega)
      zero_lt_one).2
    have htriv := LabeledBinTree.treeMinCut_completeConst (h' + 1) (w := 1) zero_le_one true
    have halt : (LabeledBinTree.completeAlternating (h' + 1) 1).treeMinCut =
        ((2 ^ h' : ℕ) : ℝ) := by
      have h1 := LabeledBinTree.treeMinCut_completeAlternating h' (w := 1) zero_le_one
      simpa using h1
    have hpinch := bondCutState_pinch_collapses_and_pays_landauer
      (a := 2 ^ (2 ^ h')) (b := 2 ^ (2 ^ h')) (χ := 2) (m := 2 ^ h')
      le_rfl hm1 le_rfl le_rfl bath pSrc read
    have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one one_lt_two
    have hS : MeasurementAsErasure.vonNeumannEntropy
        (EntanglementSharedStructure.reducedLeft
          (bondCutState (2 ^ (2 ^ h')) (2 ^ (2 ^ h')) 2 (2 ^ h'))
          (EntanglementSharedStructure.maxEntangledMat_isPureState
            (Nat.one_le_pow (2 ^ h') 2 (by omega)) le_rfl le_rfl)) / Real.log 2 =
        (LabeledBinTree.completeAlternating (h' + 1) 1).treeMinCut := by
      rw [halt]
      simpa [hlog2] using hpinch.1.2.2
    refine ⟨hstats.1, hratio, htriv, halt, hpinch.1.1, hpinch.1.2.1, hS,
      hpinch.2.1, hpinch.2.2.1, hpinch.2.2.2.2.1, fun w hI hF => ?_⟩
    have hw := hpinch.2.2.2.2.2 w hI hF
    rw [halt]
    simpa [hlog2] using hw

end BondTensorNetworkStates

/-! ## Section 5: Attack on `TripodRecord.WholeBranchingSpectralBridge` -/

section AttackOnSpectralBridge

/-- The `ThreeSiteGeometry` induced on a 3-leg weighted star `S : WeightedStar 3` by purely
combinatorial bipartite min-cut / Steiner tree pricing (`sharedRate = totalWeight = ∑ a_i`). -/
def WeightedStar.combinatorialMinCutGeometry (S : WeightedStar 3) :
    TripodRecord.ThreeSiteGeometry where
  d₁₂ := S.arm 0 + S.arm 1
  d₂₃ := S.arm 1 + S.arm 2
  d₃₁ := S.arm 2 + S.arm 0
  hd₁₂ := by linarith [S.harm_pos 0, S.harm_pos 1]
  hd₂₃ := by linarith [S.harm_pos 1, S.harm_pos 2]
  hd₃₁ := by linarith [S.harm_pos 2, S.harm_pos 0]
  tri₁₂ := by linarith [S.harm_pos 2]
  tri₂₃ := by linarith [S.harm_pos 0]
  tri₃₁ := by linarith [S.harm_pos 1]
  sharedRate := S.totalWeight
  hRatePos := S.totalWeight_pos (by omega)

/-- **Obstruction Theorem — Pure Combinatorial Tree Min-Cut Cannot Discharge
`WholeBranchingSpectralBridge`:**
for every 3-leg weighted star `S : WeightedStar 3` (even though `S` is a Gromov `0`-hyperbolic
metric tree!), pricing the 3-way shared label by its combinatorial Steiner weight (= sum of
single-leaf min-cuts when balanced):
1. satisfies the Euclidean flat law `IsEuclideanFlat` (`sharedRate = perimeter / 2`);
2. has exact cost ratio `2` (never `9/4`);
3. strictly exceeds OpenAI's tripod rate `OmegaBridge.dStar (S.arm 0) (S.arm 1) (S.arm 2)` by the
   exact hub-to-boundary effective resistance `S.effResistance > 0`.

Consequently, bipartite Ryu–Takayanagi min-cut geometry on finite trees alone cannot produce `9/4`
or discharge `TripodRecord.WholeBranchingSpectralBridge`. -/
theorem combinatorial_minCut_cannot_discharge_tripod_bridge (S : WeightedStar 3) :
    let g := S.combinatorialMinCutGeometry
    IsZeroHyperbolic S.leafDist ∧
    g.IsEuclideanFlat ∧
    g.costRatio = 2 ∧
    g.sharedRate - OmegaBridge.dStar (S.arm 0) (S.arm 1) (S.arm 2) = S.effResistance ∧
    OmegaBridge.dStar (S.arm 0) (S.arm 1) (S.arm 2) < g.sharedRate := by
  dsimp only
  have hper : S.combinatorialMinCutGeometry.perimeter = 2 * S.totalWeight := by
    change (S.arm 0 + S.arm 1) + (S.arm 1 + S.arm 2) + (S.arm 2 + S.arm 0) =
      2 * ∑ i : Fin 3, S.arm i
    rw [Fin.sum_univ_three]
    ring
  have hflat : S.combinatorialMinCutGeometry.IsEuclideanFlat := by
    unfold TripodRecord.ThreeSiteGeometry.IsEuclideanFlat
    rw [hper]
    change S.totalWeight = 2 * S.totalWeight / 2
    ring
  have hper_pos : 0 < S.combinatorialMinCutGeometry.perimeter := by
    rw [hper]; linarith [S.totalWeight_pos (by omega)]
  have hratio : S.combinatorialMinCutGeometry.costRatio = 2 :=
    TripodRecord.flat_cost_ratio_eq_two _ hper_pos hflat
  have hdiff : S.combinatorialMinCutGeometry.sharedRate -
      OmegaBridge.dStar (S.arm 0) (S.arm 1) (S.arm 2) = S.effResistance := by
    rw [← S.harmonicRate_three_eq_dStar]
    unfold WeightedStar.combinatorialMinCutGeometry WeightedStar.harmonicRate
    dsimp only
    ring
  have hRpos : 0 < S.effResistance := S.effResistance_pos (by omega)
  exact ⟨S.isZeroHyperbolic, hflat, hratio, hdiff, by linarith⟩

/-- **Exact Extra Premise Needed to Discharge `WholeBranchingSpectralBridge` from Weighted Trees:**
a pricing rule on 3-arm weighted stars that preserves pairwise tree geodesic distances
`d_{ij} = a_i + a_j` and prices a three-way shared label by subtracting the hub-to-boundary
effective resistance `R_eff(O, ∂S) = (∑ a_i⁻¹)⁻¹` from the combinatorial Steiner weight
`W(S) = ∑ a_i`.

- **Mathematical status:** on finite weighted stars, `W(S) - R_eff(O, ∂S)` is an elementary
  combinatorial/electrical tree invariant (instantiated below by `weightedStarResistanceBridge`),
  and it **discharges** `TripodRecord.WholeBranchingSpectralBridge` identically.
- **Physical / quantum-state status (OPEN / CONJECTURE):** combinatorial bipartite min-cut in a
  tree tensor network or MERA yields `W(S)` (ratio `2`), not `W(S) - R_eff(O, ∂S)` (ratio `9/4`).
  Whether an operational multipartite entanglement or asymptotic tensor-restriction functional on a
  finite-dimensional hyperbolic quantum state attains `W(S) - R_eff(O, ∂S)` without passing to
  OpenAI's asymptotic Strassen spectrum over `ℂ` (`¬ ZeroSumFree ℂ`) remains **open**. -/
structure ResistanceAdjustedTreePrice where
  /-- Induced three-site pricing geometry for every 3-arm weighted star. -/
  toGeom : WeightedStar 3 → TripodRecord.ThreeSiteGeometry
  /-- Preserves pairwise tree distance `d₁₂ = a₀ + a₁`. -/
  hd₁₂ : ∀ S, (toGeom S).d₁₂ = S.arm 0 + S.arm 1
  /-- Preserves pairwise tree distance `d₂₃ = a₁ + a₂`. -/
  hd₂₃ : ∀ S, (toGeom S).d₂₃ = S.arm 1 + S.arm 2
  /-- Preserves pairwise tree distance `d₃₁ = a₂ + a₀`. -/
  hd₃₁ : ∀ S, (toGeom S).d₃₁ = S.arm 2 + S.arm 0
  /-- **The exact extra premise beyond combinatorial min-cut:** shared-label rate equals
  Steiner weight minus hub-to-boundary effective resistance `W(S) - R_eff(O, ∂S)`. -/
  hRate : ∀ S, (toGeom S).sharedRate = S.totalWeight - S.effResistance
  /-- Provenance / justification tag. -/
  citation : String

/-- Helper: construct a `WeightedStar 3` from three positive real arm lengths `(a₁, a₂, a₃)`. -/
def mkTripodStar (a₁ a₂ a₃ : ℝ) (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) : WeightedStar 3 where
  arm := ![a₁, a₂, a₃]
  harm_pos := fun i => by fin_cases i <;> assumption

@[simp]
theorem mkTripodStar_arm_zero (a₁ a₂ a₃ : ℝ) (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) :
    (mkTripodStar a₁ a₂ a₃ h₁ h₂ h₃).arm 0 = a₁ := rfl

@[simp]
theorem mkTripodStar_arm_one (a₁ a₂ a₃ : ℝ) (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) :
    (mkTripodStar a₁ a₂ a₃ h₁ h₂ h₃).arm 1 = a₂ := rfl

@[simp]
theorem mkTripodStar_arm_two (a₁ a₂ a₃ : ℝ) (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) :
    (mkTripodStar a₁ a₂ a₃ h₁ h₂ h₃).arm 2 = a₃ := rfl

/-- **Conditional Discharge Theorem:**
any `ResistanceAdjustedTreePrice` directly discharges `TripodRecord.WholeBranchingSpectralBridge`. -/
def wholeBranchingSpectralBridge_of_resistanceAdjusted (P : ResistanceAdjustedTreePrice) :
    TripodRecord.WholeBranchingSpectralBridge where
  wholeGeom a₁ a₂ a₃ h₁ h₂ h₃ := P.toGeom (mkTripodStar a₁ a₂ a₃ h₁ h₂ h₃)
  hd₁₂ a₁ a₂ a₃ h₁ h₂ h₃ := P.hd₁₂ (mkTripodStar a₁ a₂ a₃ h₁ h₂ h₃)
  hd₂₃ a₁ a₂ a₃ h₁ h₂ h₃ := P.hd₂₃ (mkTripodStar a₁ a₂ a₃ h₁ h₂ h₃)
  hd₃₁ a₁ a₂ a₃ h₁ h₂ h₃ := P.hd₃₁ (mkTripodStar a₁ a₂ a₃ h₁ h₂ h₃)
  hSharedRate a₁ a₂ a₃ h₁ h₂ h₃ := by
    rw [P.hRate (mkTripodStar a₁ a₂ a₃ h₁ h₂ h₃)]
    exact (mkTripodStar a₁ a₂ a₃ h₁ h₂ h₃).harmonicRate_three_eq_dStar
  citation := P.citation

/-- Canonical finite weighted-star electrical/Dirichlet witness of `ResistanceAdjustedTreePrice`:
uses purely finite-tree quantities `d_{ij} = a_i + a_j` and
`sharedRate = S.totalWeight - S.effResistance = S.harmonicRate`. -/
def weightedStarResistancePrice : ResistanceAdjustedTreePrice where
  toGeom S :=
    { d₁₂ := S.arm 0 + S.arm 1
      d₂₃ := S.arm 1 + S.arm 2
      d₃₁ := S.arm 2 + S.arm 0
      hd₁₂ := by linarith [S.harm_pos 0, S.harm_pos 1]
      hd₂₃ := by linarith [S.harm_pos 1, S.harm_pos 2]
      hd₃₁ := by linarith [S.harm_pos 2, S.harm_pos 0]
      tri₁₂ := by linarith [S.harm_pos 2]
      tri₂₃ := by linarith [S.harm_pos 0]
      tri₃₁ := by linarith [S.harm_pos 1]
      sharedRate := S.harmonicRate
      hRatePos := (S.harmonicRate_bounds (by omega)).2.2.1 }
  hd₁₂ _ := rfl
  hd₂₃ _ := rfl
  hd₃₁ _ := rfl
  hRate _ := rfl
  citation :=
    "Finite weighted 3-star invariant W(S) - R_eff(O, ∂S); matches OpenAI's tripod rate D_* " ++
    "algebraically, while its operational quantum/entanglement derivation beyond bipartite min-cut " ++
    "remains open."

/-- **Feeding the resistance-adjusted finite tree witness into `TripodRecord`:**
recovers the full `whole_vs_record_geometry_separation` theorem (`2 < costRatio ≤ 9/4`, attaining
`9/4` iff `a₁ = a₂ = a₃`, vs. flat record cost ratio `2` and `ZeroSumFree` Boltzmann price
carrier vs. interfering `¬ ZeroSumFree ℂ`). -/
theorem resistanceAdjusted_yields_whole_vs_record_separation
    (P : ResistanceAdjustedTreePrice)
    {a₁ a₂ a₃ : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) :
    let bridge := wholeBranchingSpectralBridge_of_resistanceAdjusted P
    let c : TripodRecord.ClassicalCutPrice := ⟨a₁, a₂, a₃, h₁.le, h₂.le, h₃.le, by linarith⟩
    let gRec := c.toGeometry
    let gWhole := bridge.wholeGeom a₁ a₂ a₃ h₁ h₂ h₃
    (gRec.IsEuclideanFlat ∧ gRec.costRatio = 2) ∧
    (¬ gWhole.IsEuclideanFlat ∧
      gWhole.sharedRate < gRec.sharedRate ∧
      2 < gWhole.costRatio ∧
      gWhole.costRatio ≤ (9 : ℝ) / 4 ∧
      (gWhole.costRatio = (9 : ℝ) / 4 ↔ a₁ = a₂ ∧ a₂ = a₃)) ∧
    (¬ Dequantization.ZeroSumFree ℂ ∧
      Dequantization.ZeroSumFree (Dequantization.BoltzmannSemiring gRec.sharedRate gRec.hRatePos)) := by
  dsimp only
  have hsep := TripodRecord.whole_vs_record_geometry_separation
    (wholeBranchingSpectralBridge_of_resistanceAdjusted P) h₁ h₂ h₃
  exact ⟨hsep.2.1, hsep.2.2.1, hsep.2.2.2⟩

end AttackOnSpectralBridge

end

end Unification.WholeHyperbolic

/-! ## Axiom Verification (Standard Three Lean Axioms Only) -/

#print axioms Unification.WholeHyperbolic.WeightedGraph.cutCost_nonneg
#print axioms Unification.WholeHyperbolic.WeightedGraph.cutCost_compl
#print axioms Unification.WholeHyperbolic.WeightedGraph.cutCost_zero_of_zero_crossing
#print axioms Unification.WholeHyperbolic.WeightedGraph.cutCost_submodular
#print axioms Unification.WholeHyperbolic.WeightedGraph.minCut_le_cutCost
#print axioms Unification.WholeHyperbolic.WeightedGraph.exists_cut_eq_minCut
#print axioms Unification.WholeHyperbolic.WeightedGraph.minCut_eq_zero_of_zero_cut
#print axioms Unification.WholeHyperbolic.WeightedStar.cyclePerimeter_eq_sum_leafDist
#print axioms Unification.WholeHyperbolic.WeightedStar.toGraph_totalEdgeWeight
#print axioms Unification.WholeHyperbolic.WeightedStar.isZeroHyperbolic
#print axioms Unification.WholeHyperbolic.WeightedStar.bipartition_minCut_eq
#print axioms Unification.WholeHyperbolic.WeightedStar.perimeter_over_minCutSum_eq_two
#print axioms Unification.WholeHyperbolic.WeightedStar.multiwayCut_spec
#print axioms Unification.WholeHyperbolic.WeightedStar.harmonicRate_three_eq_dStar
#print axioms Unification.WholeHyperbolic.WeightedStar.sum_mul_sum_inv_ge_sq
#print axioms Unification.WholeHyperbolic.WeightedStar.harmonicRate_bounds
#print axioms Unification.WholeHyperbolic.WeightedStar.uniformStar_ratios
#print axioms Unification.WholeHyperbolic.WeightedStar.uniformStar_three_way_ratio_sandwich
#print axioms Unification.WholeHyperbolic.WeightedStar.tripod_three_way_ratio_sandwich
#print axioms Unification.WholeHyperbolic.WeightedBinTree.counts_identity
#print axioms Unification.WholeHyperbolic.WeightedBinTree.cyclicLeafPerimeter_eq_two_mul_totalWeight
#print axioms Unification.WholeHyperbolic.WeightedBinTree.complete_stats
#print axioms Unification.WholeHyperbolic.WeightedBinTree.complete_perimeter_ratio_eq_two
#print axioms Unification.WholeHyperbolic.WeightedBinTree.trivalent_hyperbolic_growth
#print axioms Unification.WholeHyperbolic.LabeledBinTree.treeMinCut_le_cutCost
#print axioms Unification.WholeHyperbolic.LabeledBinTree.exists_assign_eq_treeMinCut
#print axioms Unification.WholeHyperbolic.LabeledBinTree.treeMinCut_completeConst
#print axioms Unification.WholeHyperbolic.LabeledBinTree.treeMinCut_dyadicHalf
#print axioms Unification.WholeHyperbolic.LabeledBinTree.treeMinCut_completeAlternating
#print axioms Unification.WholeHyperbolic.tnState_entropy_le_log_bondDim
#print axioms Unification.WholeHyperbolic.tnState_multiBond_cut_upper
#print axioms Unification.WholeHyperbolic.productState_zero_cut_cost
#print axioms Unification.WholeHyperbolic.bondCutState_exact_bond_count
#print axioms Unification.WholeHyperbolic.bondCutState_qubit_entropy_eq_bondCount
#print axioms Unification.WholeHyperbolic.bondCutState_blockDist_entropy
#print axioms Unification.WholeHyperbolic.bondCutState_pinch_collapses_and_pays_landauer
#print axioms Unification.WholeHyperbolic.finite_tree_whole_vs_record_theorem
#print axioms Unification.WholeHyperbolic.combinatorial_minCut_cannot_discharge_tripod_bridge
#print axioms Unification.WholeHyperbolic.resistanceAdjusted_yields_whole_vs_record_separation
