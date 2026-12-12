import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Whole.CutsVsWhole
import Whole.SeparatingTest
import Unification.OpenAI94.Ports
import Unification.Complexity.Tracking

/-!
# Ghosts: Flattening Resistance and "Like Sees Like"

Graph order, degree and total arc count (`totalArcs`) do not determine whether a finite
real-line Poincaré constant exists. A second pair of graphs shows that these statistics
also fail to determine the optimal scalar constant even for simple graphs of diameter at
most two. Empirical interpretations of flattening resistance are conjectural.

## Main Results

1. **Flattening resistance (`ResistsFlattening`, `FamilyResistsFlattening`, `realLineHadamard`):**
   A finite regular multigraph `G` resists flattening in a geometry class `C` with constant `γ`
   precisely when `OpenAI94.SatisfiesPoincare C G γ` holds (`pairVariance ≤ γ * edgeEnergy` for
   every placement into every space in `C`). Bounded-degree families resisting flattening uniformly
   at arbitrarily large order are exactly `OpenAI94.ClassHasPorts C`.
2. **Two pairs of graphs with matching order, degree and total arc count**
   - *Finite vs infinite constant at `(order = 4, deg = 2, totalArcs = 8)`*: `cycle4Graph` obeys
     `ResistsFlattening Set.univ cycle4Graph 1` across ALL Hadamard spaces, while `twoK2Graph`
     (same vertex count, degree, arc count, zero self-loops) fails `ResistsFlattening {realLineHadamard}`
     for every `γ : ℝ` (`poincare_not_function_of_counts`).
   - *Connected simple regular graphs at `(order = 6, deg = 3, totalArcs = 18)`*: `completeBipartite33`
     (`K_{3,3}`) obeys scalar Poincaré at `γ = 1`, while `prism3Graph` (`K_3 □ K_2`) violates `γ = 1`
     (`prism3_not_resistsFlattening_realLine_one`). The stronger bound `γ ≥ 3/2` is proved
     separately by `prism3_poincare_ge_three_halves`.
3. **Algebraic and geometric separation (`algebraic_and_geometric_flattening_resistance`)**
   The graph pairs above separate resistance at `γ = 1`. Over a field, for `n ≥ 2`, matching
   the three flattening ranks does not let matrix multiplication factor through exactly `n²`
   pointwise products. `Whole.witness_not_limit_of_simultaneous_diagonal` separately rules out
   an entrywise limit for the real `2 × 2` witness.
4. **Tracking error and distortion**
   Assume `ResistsFlattening C G γ` and `FlattensInto C Y dY κ` with `γ, κ ≥ 0` and nonnegative
   tracker distances. Write `V` and `E` for the source pair variance and edge energy.
   - A uniform pairwise squared-distance error bound satisfies `δ ≥ (V - κ² γ E) / (1 + κ² γ)`.
   - For nonnegative source distances, a uniform distance error bound `ε ≥ 0` satisfies
     `ε ≥ (√V - κ √γ √E) / (1 + κ √γ)`. Both floors are positive when `κ² γ E < V`.
   - Separately, `like_sees_like_distortion_floor` assumes `γ > 0`, `κ > 0`, `E > 0`,
     nonnegative source distances and, for every pair, `c₁ dS ≤ dY ≤ c₂ dS` with `c₁ > 0`
     and `c₂ ≥ 0`. Then `(c₂ / c₁)² ≥ V / (κ² γ E)`.
   For `K_{3,3}` with its shortest-path metric, `V = 11/6` and `E = 1`. Real-line trackers
   incur `δ ≥ 5/12`. The identity placement in the source metric has zero distance error.
-/

namespace Unification.Upstream

open scoped BigOperators
open Unification.OpenAI94
open Unification.Complexity.Tracking

/-- Epistemic status marker separating machine-checked theorems from external hypotheses,
philosophical theses, and empirical conjectures. -/
inductive EpistemicTag where
  | proved
  | assumed
  | thesis
  | conjecture
  deriving DecidableEq, Repr

/-! ## Section 1: Flattening Resistance and the Real Line as a Hadamard Space -/

/-- A regular multigraph `G` **resists flattening** in a class `C` of Hadamard spaces with
constant `γ` when every placement `x : G.Vert → X` into every `X ∈ C` obeys the nonlinear
Poincaré inequality `pairVariance ≤ γ * edgeEnergy`. -/
def ResistsFlattening (C : Set HadamardSpaceData) (G : RegularMultigraph) (γ : ℝ) : Prop :=
  SatisfiesPoincare C G γ

/-- An infinite bounded-degree family of arbitrarily large wholes uniformly resisting
flattening in `C` is exactly `OpenAI94.ClassHasPorts C`. -/
def FamilyResistsFlattening (C : Set HadamardSpaceData) : Prop :=
  ClassHasPorts C

theorem resistsFlattening_iff_satisfiesPoincare (C : Set HadamardSpaceData)
    (G : RegularMultigraph) (γ : ℝ) :
    ResistsFlattening C G γ ↔ SatisfiesPoincare C G γ :=
  Iff.rfl

theorem familyResistsFlattening_iff_classHasPorts (C : Set HadamardSpaceData) :
    FamilyResistsFlattening C ↔ ClassHasPorts C :=
  Iff.rfl

theorem resistsFlattening_mono_class {C₁ C₂ : Set HadamardSpaceData}
    (hsub : C₁ ⊆ C₂) {G : RegularMultigraph} {γ : ℝ}
    (h : ResistsFlattening C₂ G γ) : ResistsFlattening C₁ G γ :=
  fun X hX => h X (hsub hX)

theorem resistsFlattening_mono_const {C : Set HadamardSpaceData}
    {G : RegularMultigraph} {γ₁ γ₂ : ℝ} (hle : γ₁ ≤ γ₂)
    (h : ResistsFlattening C G γ₁) : ResistsFlattening C G γ₂ := by
  intro X hX x
  exact (h X hX x).trans (mul_le_mul_of_nonneg_right hle (G.edgeEnergy_nonneg X.dist x))

/-- The real line `(ℝ, |x - y|)` instantiated as a `HadamardSpaceData` (`CAT(0)` space). -/
noncomputable def realLineHadamard : HadamardSpaceData where
  Carrier := ℝ
  dist x y := |x - y|
  dist_self x := by simp
  dist_symm x y := abs_sub_comm x y
  dist_nonneg x y := abs_nonneg (x - y)
  dist_triangle x y z := abs_sub_le x y z
  quad_ineq a b c d := by
    simp only [sq_abs]
    nlinarith [sq_nonneg (a - b + c - d)]
  barycenter_variance {ι} _ w pts _ hwsum := by
    refine ⟨∑ i : ι, w i * pts i, fun z => ?_⟩
    set b : ℝ := ∑ i : ι, w i * pts i
    have hcross : ∑ i : ι, w i * (b - pts i) = 0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hwsum, one_mul]
      exact sub_self b
    have hexp : ∀ i : ι,
        w i * (z - pts i) ^ 2 =
          w i * (z - b) ^ 2 + 2 * (z - b) * (w i * (b - pts i)) + w i * (b - pts i) ^ 2 := by
      intro i; ring
    simp only [sq_abs]
    have hsum :
        ∑ i : ι, w i * (z - pts i) ^ 2 =
          (z - b) ^ 2 + ∑ i : ι, w i * (b - pts i) ^ 2 := by
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        hwsum, one_mul, hcross, mul_zero, add_zero]
    linarith

/-- Resisting flattening in `{realLineHadamard}` is equivalent to `SatisfiesScalarPoincare`. -/
theorem resistsFlattening_realLine_iff_scalar (G : RegularMultigraph) (γ : ℝ) :
    ResistsFlattening ({realLineHadamard} : Set HadamardSpaceData) G γ ↔
      SatisfiesScalarPoincare G γ := by
  constructor
  · intro h f
    exact h realLineHadamard (Set.mem_singleton _) f
  · intro h X hX f
    rcases Set.mem_singleton_iff.mp hX with rfl
    exact h f

/-! ## Section 2: Single-Scale Counts Do Not Determine the Poincaré Constant -/

/-- Total directed arc count of a regular multigraph (a single-scale edge count). -/
def totalArcs (G : RegularMultigraph) : ℕ :=
  ∑ u : G.Vert, ∑ v : G.Vert, G.arc u v

theorem totalArcs_eq (G : RegularMultigraph) : totalArcs G = G.order * G.deg := by
  unfold totalArcs RegularMultigraph.order
  simp_rw [G.row_sum]
  simp [Finset.sum_const, smul_eq_mul]

/-! ### Counterexample Pair 1: `C_4` vs `K_2 ⊔ K_2` at `(order = 4, deg = 2, totalArcs = 8)` -/

/-- The 4-cycle `cycle4Graph` satisfies the Poincaré inequality with constant `γ = 1` across
EVERY Hadamard space `X : HadamardSpaceData` (direct consequence of `X.quad_ineq`). -/
theorem cycle4_resistsFlattening_all_hadamard :
    ResistsFlattening (Set.univ : Set HadamardSpaceData) cycle4Graph 1 := by
  intro X _ x
  let y : Fin 4 → X.Carrier := x
  have hord : (cycle4Graph.order : ℝ) = 4 := by
    change ((Fintype.card (Fin 4) : ℕ) : ℝ) = 4
    norm_num
  have hV : cycle4Graph.pairVariance X.dist x =
      (1 / 8 : ℝ) *
        (X.dist (y 0) (y 1) ^ 2 + X.dist (y 1) (y 2) ^ 2 +
         X.dist (y 2) (y 3) ^ 2 + X.dist (y 3) (y 0) ^ 2 +
         X.dist (y 0) (y 2) ^ 2 + X.dist (y 1) (y 3) ^ 2) := by
    unfold RegularMultigraph.pairVariance RegularMultigraph.pairVarianceD
    rw [hord]
    change (1 / (4 : ℝ) ^ 2) * ∑ u : Fin 4, ∑ v : Fin 4, X.dist (y u) (y v) ^ 2 = _
    simp only [Fin.sum_univ_four, X.dist_self, zero_pow (by norm_num : 2 ≠ 0)]
    rw [X.dist_symm (y 1) (y 0), X.dist_symm (y 2) (y 0), X.dist_symm (y 2) (y 1),
      X.dist_symm (y 3) (y 1), X.dist_symm (y 3) (y 2), X.dist_symm (y 0) (y 3)]
    ring
  have hE : cycle4Graph.edgeEnergy X.dist x =
      (1 / 4 : ℝ) *
        (X.dist (y 0) (y 1) ^ 2 + X.dist (y 1) (y 2) ^ 2 +
         X.dist (y 2) (y 3) ^ 2 + X.dist (y 3) (y 0) ^ 2) := by
    unfold RegularMultigraph.edgeEnergy RegularMultigraph.edgeEnergyD RegularMultigraph.kernel
    rw [hord]
    change (1 / (4 : ℝ)) *
      ∑ u : Fin 4, ∑ v : Fin 4, ((cycle4Graph.arc u v : ℝ) / (2 : ℝ)) * X.dist (y u) (y v) ^ 2 = _
    simp only [Fin.sum_univ_four, cycle4Graph, X.dist_self]
    norm_num
    rw [X.dist_symm (y 1) (y 0), X.dist_symm (y 2) (y 1),
      X.dist_symm (y 3) (y 2), X.dist_symm (y 0) (y 3)]
    ring
  have hq := X.quad_ineq (y 0) (y 1) (y 2) (y 3)
  rw [hV, hE]
  linarith

/-- Disconnected 2-regular loopless multigraph on 4 vertices (`K_2 ⊔ K_2` with double edges
`0↔1` and `2↔3`): identical `(order = 4, deg = 2, totalArcs = 8)` to `cycle4Graph`. -/
def twoK2Graph : RegularMultigraph where
  Vert := Fin 4
  deg := 2
  deg_pos := by decide
  arc u v :=
    if (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) ∨
       (u.val = 2 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 2) then 2 else 0
  arc_symm u v := by revert u v; decide
  row_sum u := by revert u; decide

theorem cycle4_twoK2_same_counts :
    cycle4Graph.order = twoK2Graph.order ∧
    cycle4Graph.deg = twoK2Graph.deg ∧
    totalArcs cycle4Graph = totalArcs twoK2Graph := by
  refine ⟨rfl, rfl, ?_⟩
  rw [totalArcs_eq, totalArcs_eq]
  rfl

/-- `twoK2Graph` fails the scalar Poincaré inequality for EVERY finite constant `γ : ℝ`
(the indicator `![0, 0, 1, 1]` has zero edge energy and positive pair variance `1/2`). -/
theorem twoK2_not_resistsFlattening_realLine (γ : ℝ) :
    ¬ ResistsFlattening ({realLineHadamard} : Set HadamardSpaceData) twoK2Graph γ := by
  intro h
  have hspec := (resistsFlattening_realLine_iff_scalar twoK2Graph γ).mp h ![0, 0, 1, 1]
  have hord : (twoK2Graph.order : ℝ) = 4 := by
    change ((Fintype.card (Fin 4) : ℕ) : ℝ) = 4
    norm_num
  have hV : twoK2Graph.pairVariance (fun a b => |a - b|) ![0, 0, 1, 1] = 1 / 2 := by
    unfold RegularMultigraph.pairVariance RegularMultigraph.pairVarianceD
    rw [hord]
    change (1 / (4 : ℝ) ^ 2) *
      ∑ u : Fin 4, ∑ v : Fin 4, |((![0, 0, 1, 1] : Fin 4 → ℝ) u) - (![0, 0, 1, 1] : Fin 4 → ℝ) v| ^ 2 = 1 / 2
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hE : twoK2Graph.edgeEnergy (fun a b => |a - b|) ![0, 0, 1, 1] = 0 := by
    unfold RegularMultigraph.edgeEnergy RegularMultigraph.edgeEnergyD RegularMultigraph.kernel
    rw [hord]
    change (1 / (4 : ℝ)) *
      ∑ u : Fin 4, ∑ v : Fin 4,
        ((twoK2Graph.arc u v : ℝ) / (2 : ℝ)) *
          |((![0, 0, 1, 1] : Fin 4 → ℝ) u) - (![0, 0, 1, 1] : Fin 4 → ℝ) v| ^ 2 = 0
    simp only [Fin.sum_univ_four, twoK2Graph, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num
  rw [hV, hE, mul_zero] at hspec
  linarith

/-- **Order, degree and total arc count do not determine flattening resistance.**
There is no function `F : ℕ → ℕ → ℕ → ℝ` of `(order, deg, totalArcs)` such that
`ResistsFlattening {realLineHadamard} G (F G.order G.deg (totalArcs G))` holds for every
regular multigraph `G`, nor even a predicate on `(order, deg, totalArcs)` deciding whether
`∃ γ, ResistsFlattening {realLineHadamard} G γ`. -/
theorem poincare_not_function_of_counts :
    (¬ ∃ P : ℕ → ℕ → ℕ → Prop,
      ∀ G : RegularMultigraph,
        P G.order G.deg (totalArcs G) ↔
          ∃ γ : ℝ, ResistsFlattening ({realLineHadamard} : Set HadamardSpaceData) G γ) ∧
    (¬ ∃ F : ℕ → ℕ → ℕ → ℝ,
      ∀ G : RegularMultigraph,
        ResistsFlattening ({realLineHadamard} : Set HadamardSpaceData) G
          (F G.order G.deg (totalArcs G))) := by
  obtain ⟨hord, hdeg, harcs⟩ := cycle4_twoK2_same_counts
  constructor
  · rintro ⟨P, hP⟩
    have hc4 : ∃ γ : ℝ,
        ResistsFlattening ({realLineHadamard} : Set HadamardSpaceData) cycle4Graph γ :=
      ⟨1, resistsFlattening_mono_class (Set.subset_univ _) cycle4_resistsFlattening_all_hadamard⟩
    have hP1 : P cycle4Graph.order cycle4Graph.deg (totalArcs cycle4Graph) :=
      (hP cycle4Graph).mpr hc4
    rw [hord, hdeg, harcs] at hP1
    obtain ⟨γ, hγ⟩ := (hP twoK2Graph).mp hP1
    exact twoK2_not_resistsFlattening_realLine γ hγ
  · rintro ⟨F, hF⟩
    exact twoK2_not_resistsFlattening_realLine _ (hF twoK2Graph)

/-! ### Counterexample Pair 2: Connected Simple 3-Regular Graphs on 6 Vertices (`K_{3,3}` vs `Prism_3`) -/

/-- A regular multigraph is simple and loopless when every diagonal arc is `0` and every
off-diagonal arc is at most `1`. -/
def IsSimpleLoopless (G : RegularMultigraph) : Prop :=
  (∀ u : G.Vert, G.arc u u = 0) ∧ (∀ u v : G.Vert, G.arc u v ≤ 1)

/-- Two-step reachability / connectedness witness: every pair of vertices is connected by a
path of length at most `2` (sufficient to certify graph connectedness cleanly). -/
def ConnectedWithinTwo (G : RegularMultigraph) : Prop :=
  ∀ u v : G.Vert, u = v ∨ 0 < G.arc u v ∨ ∃ w : G.Vert, 0 < G.arc u w ∧ 0 < G.arc w v

/-- Complete bipartite graph `K_{3,3}` on `Fin 6` (parts `{0,1,2}` and `{3,4,5}`):
connected, simple, loopless, 3-regular, 6 vertices, 18 directed arcs. -/
def completeBipartite33 : RegularMultigraph where
  Vert := Fin 6
  deg := 3
  deg_pos := by decide
  arc u v := if (u.val < 3 ∧ 3 ≤ v.val) ∨ (3 ≤ u.val ∧ v.val < 3) then 1 else 0
  arc_symm u v := by revert u v; decide
  row_sum u := by revert u; decide

/-- Triangular prism `K_3 □ K_2` on `Fin 6` (triangles `{0,1,2}` and `{3,4,5}`, rungs `i ↔ i+3`):
connected, simple, loopless, 3-regular, 6 vertices, 18 directed arcs. -/
def prism3Graph : RegularMultigraph where
  Vert := Fin 6
  deg := 3
  deg_pos := by decide
  arc u v :=
    if u = v then 0
    else if (u.val < 3 ∧ v.val < 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val) ∨
            u.val + 3 = v.val ∨ v.val + 3 = u.val then 1 else 0
  arc_symm u v := by revert u v; decide
  row_sum u := by revert u; decide

theorem k33_and_prism3_structural_match :
    IsSimpleLoopless completeBipartite33 ∧
    IsSimpleLoopless prism3Graph ∧
    ConnectedWithinTwo completeBipartite33 ∧
    ConnectedWithinTwo prism3Graph ∧
    completeBipartite33.order = prism3Graph.order ∧
    completeBipartite33.deg = prism3Graph.deg ∧
    totalArcs completeBipartite33 = totalArcs prism3Graph := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, rfl, rfl, ?_⟩
  · intro u; revert u; decide
  · intro u v; revert u v; decide
  · intro u; revert u; decide
  · intro u v; revert u v; decide
  · intro u v; revert u v; decide
  · intro u v; revert u v; decide
  · rw [totalArcs_eq, totalArcs_eq]; rfl

/-- Helper: explicit expansion of a sum over `Fin 6`. -/
private theorem sum_fin6 {α : Type*} [AddCommMonoid α] (f : Fin 6 → α) :
    ∑ i : Fin 6, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]
  rfl

/-- `K_{3,3}` obeys the scalar Poincaré inequality with constant `γ = 1`:
`E_{K_{3,3}}(f) - V(f) = (1/18) * ((f 0 + f 1 + f 2) - (f 3 + f 4 + f 5))^2 ≥ 0`. -/
theorem completeBipartite33_scalar_poincare :
    SatisfiesScalarPoincare completeBipartite33 1 := by
  intro f
  let g : Fin 6 → ℝ := f
  have hord : (completeBipartite33.order : ℝ) = 6 := by
    change ((Fintype.card (Fin 6) : ℕ) : ℝ) = 6
    norm_num
  have hV : completeBipartite33.pairVariance (fun a b => |a - b|) f =
      (1 / 36 : ℝ) * ∑ u : Fin 6, ∑ v : Fin 6, (g u - g v) ^ 2 := by
    unfold RegularMultigraph.pairVariance RegularMultigraph.pairVarianceD
    rw [hord]
    change (1 / (6 : ℝ) ^ 2) * ∑ u : Fin 6, ∑ v : Fin 6, |g u - g v| ^ 2 = _
    simp only [sq_abs]
    norm_num
  have hE : completeBipartite33.edgeEnergy (fun a b => |a - b|) f =
      (1 / 9 : ℝ) *
        ((g 0 - g 3) ^ 2 + (g 0 - g 4) ^ 2 + (g 0 - g 5) ^ 2 +
         (g 1 - g 3) ^ 2 + (g 1 - g 4) ^ 2 + (g 1 - g 5) ^ 2 +
         (g 2 - g 3) ^ 2 + (g 2 - g 4) ^ 2 + (g 2 - g 5) ^ 2) := by
    unfold RegularMultigraph.edgeEnergy RegularMultigraph.edgeEnergyD RegularMultigraph.kernel
    rw [hord]
    change (1 / (6 : ℝ)) *
      ∑ u : Fin 6, ∑ v : Fin 6,
        ((completeBipartite33.arc u v : ℝ) / (3 : ℝ)) * |g u - g v| ^ 2 = _
    simp only [sum_fin6, completeBipartite33, sq_abs]
    norm_num
    ring
  rw [one_mul, hV, hE]
  simp only [sum_fin6]
  nlinarith [sq_nonneg ((g 0 + g 1 + g 2) - (g 3 + g 4 + g 5))]

theorem completeBipartite33_resistsFlattening_realLine :
    ResistsFlattening ({realLineHadamard} : Set HadamardSpaceData) completeBipartite33 1 :=
  (resistsFlattening_realLine_iff_scalar completeBipartite33 1).mpr
    completeBipartite33_scalar_poincare

/-- Any valid scalar Poincaré constant for the triangular prism `prism3Graph` must satisfy
`γ ≥ 3/2` (witnessed by the triangle indicator `![0, 0, 0, 1, 1, 1]`, which has `V = 1/2`, `E = 1/3`). -/
theorem prism3_poincare_ge_three_halves {γ : ℝ} (h : SatisfiesScalarPoincare prism3Graph γ) :
    (3 : ℝ) / 2 ≤ γ := by
  have hspec := h ![0, 0, 0, 1, 1, 1]
  have hord : (prism3Graph.order : ℝ) = 6 := by
    change ((Fintype.card (Fin 6) : ℕ) : ℝ) = 6
    norm_num
  have hV : prism3Graph.pairVariance (fun a b => |a - b|) ![0, 0, 0, 1, 1, 1] = 1 / 2 := by
    unfold RegularMultigraph.pairVariance RegularMultigraph.pairVarianceD
    rw [hord]
    change (1 / (6 : ℝ) ^ 2) *
      ∑ u : Fin 6, ∑ v : Fin 6,
        |((![0, 0, 0, 1, 1, 1] : Fin 6 → ℝ) u) - (![0, 0, 0, 1, 1, 1] : Fin 6 → ℝ) v| ^ 2 = 1 / 2
    simp only [sum_fin6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hE : prism3Graph.edgeEnergy (fun a b => |a - b|) ![0, 0, 0, 1, 1, 1] = 1 / 3 := by
    unfold RegularMultigraph.edgeEnergy RegularMultigraph.edgeEnergyD RegularMultigraph.kernel
    rw [hord]
    change (1 / (6 : ℝ)) *
      ∑ u : Fin 6, ∑ v : Fin 6,
        ((prism3Graph.arc u v : ℝ) / (3 : ℝ)) *
          |((![0, 0, 0, 1, 1, 1] : Fin 6 → ℝ) u) - (![0, 0, 0, 1, 1, 1] : Fin 6 → ℝ) v| ^ 2 = 1 / 3
    simp only [sum_fin6, prism3Graph, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  rw [hV, hE] at hspec
  linarith

theorem prism3_not_resistsFlattening_realLine_one :
    ¬ ResistsFlattening ({realLineHadamard} : Set HadamardSpaceData) prism3Graph 1 := by
  intro h
  have hge := prism3_poincare_ge_three_halves
    ((resistsFlattening_realLine_iff_scalar prism3Graph 1).mp h)
  linarith

/-- Order, degree and total arc count do not determine the optimal scalar Poincaré constant
even for simple loopless regular graphs of diameter at most two. `K_{3,3}` and `Prism_3`
share the triple `(6, 3, 18)`, yet the former admits `γ = 1` and the latter requires `γ ≥ 3/2`. -/
theorem connected_simple_poincare_not_function_of_counts :
    ¬ ∃ γOfCounts : ℕ → ℕ → ℕ → ℝ,
      ∀ G : RegularMultigraph,
        IsSimpleLoopless G → ConnectedWithinTwo G →
        (SatisfiesScalarPoincare G (γOfCounts G.order G.deg (totalArcs G)) ∧
         ∀ γ : ℝ, SatisfiesScalarPoincare G γ → γOfCounts G.order G.deg (totalArcs G) ≤ γ) := by
  rintro ⟨γOfCounts, hopt⟩
  obtain ⟨hs1, hs2, hc1, hc2, hord, hdeg, harcs⟩ := k33_and_prism3_structural_match
  have hk33 := (hopt completeBipartite33 hs1 hc1).2 1 completeBipartite33_scalar_poincare
  have hpr := (hopt prism3Graph hs2 hc2).1
  rw [← hord, ← hdeg, ← harcs] at hpr
  have hge := prism3_poincare_ge_three_halves hpr
  linarith

/-! ## Section 3: Synthesis with `Whole.cuts_do_not_fix_whole` -/

/-- Over a field `K` and for `n ≥ 2`, matrix multiplication and pointwise multiplication
on `Fin (n * n) → K` agree in all three flattening ranks. Matrix multiplication cannot
factor through exactly `n²` pointwise products via linear input and output maps.

Each graph pair agrees in order, degree and total arc count. On the real line `K_{3,3}`
admits `γ = 1` while the prism fails at `γ = 1`. The four-cycle admits `γ = 1` across all
Hadamard spaces while `twoK2Graph` fails for every real-line constant.

Separate results give the prism bound `γ ≥ 3/2` (`prism3_poincare_ge_three_halves`) and
exclude an entrywise limit of simultaneous diagonal factorizations for the real `2 × 2`
witness (`Whole.witness_not_limit_of_simultaneous_diagonal`). -/
theorem algebraic_and_geometric_flattening_resistance (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    (let μ := LinearMap.mul K (Matrix (Fin n) (Fin n) K)
     let δ := Whole.diagLaw (Fin (n * n)) K
     Module.finrank K (LinearMap.range (Whole.flattening₁ μ)) =
       Module.finrank K (LinearMap.range (Whole.flattening₁ δ)) ∧
     Module.finrank K (LinearMap.range (Whole.flattening₂ μ)) =
       Module.finrank K (LinearMap.range (Whole.flattening₂ δ)) ∧
     Module.finrank K (LinearMap.range (Whole.flattening₃ μ)) =
       Module.finrank K (LinearMap.range (Whole.flattening₃ δ))) ∧
    (¬ ∃ (P Q : Matrix (Fin n) (Fin n) K →ₗ[K] (Fin (n * n) → K))
        (R : (Fin (n * n) → K) →ₗ[K] Matrix (Fin n) (Fin n) K),
        ∀ A B, A * B = R (P A * Q B)) ∧
    (completeBipartite33.order = prism3Graph.order ∧
     completeBipartite33.deg = prism3Graph.deg ∧
     totalArcs completeBipartite33 = totalArcs prism3Graph ∧
     ResistsFlattening ({realLineHadamard} : Set HadamardSpaceData) completeBipartite33 1 ∧
     ¬ ResistsFlattening ({realLineHadamard} : Set HadamardSpaceData) prism3Graph 1) ∧
    (cycle4Graph.order = twoK2Graph.order ∧
     cycle4Graph.deg = twoK2Graph.deg ∧
     totalArcs cycle4Graph = totalArcs twoK2Graph ∧
     ResistsFlattening Set.univ cycle4Graph 1 ∧
     ∀ γ : ℝ, ¬ ResistsFlattening ({realLineHadamard} : Set HadamardSpaceData) twoK2Graph γ) := by
  obtain ⟨hm1, hm2, hm3, _⟩ := Whole.matrix_mul_flattening_ranks K n
  obtain ⟨hd1, hd2, hd3, _⟩ := Whole.diag_law_flattening_ranks K n
  obtain ⟨_, _, _, _, hord6, hdeg6, harcs6⟩ := k33_and_prism3_structural_match
  obtain ⟨hord4, hdeg4, harcs4⟩ := cycle4_twoK2_same_counts
  exact ⟨⟨hm1.trans hd1.symm, hm2.trans hd2.symm, hm3.trans hd3.symm⟩,
    Whole.cuts_do_not_fix_whole hn,
    ⟨hord6, hdeg6, harcs6, completeBipartite33_resistsFlattening_realLine,
     prism3_not_resistsFlattening_realLine_one⟩,
    ⟨hord4, hdeg4, harcs4, cycle4_resistsFlattening_all_hadamard,
     twoK2_not_resistsFlattening_realLine⟩⟩

/-! ## Section 4: "Like Sees Like" — Precise Coupling and Tracking Error Floors -/

/-- For an arbitrary function `dY`, there are `X ∈ C`, a map `φ : Y → X.Carrier` and `L > 0`
such that `L * dY y₁ y₂ ≤ X.dist (φ y₁) (φ y₂) ≤ (κ * L) * dY y₁ y₂` for every pair.
There is no injectivity requirement. If `dY` is a genuine metric, the lower bound forces
injectivity. For metric spaces and `κ ≥ 1` this gives a bi-Lipschitz embedding of distortion
at most `κ`, isometric when `κ = L = 1`. -/
def FlattensInto (C : Set HadamardSpaceData) (Y : Type*) (dY : Y → Y → ℝ) (κ : ℝ) : Prop :=
  ∃ X ∈ C, ∃ (φ : Y → X.Carrier) (L : ℝ), 0 < L ∧
    ∀ y₁ y₂ : Y, L * dY y₁ y₂ ≤ X.dist (φ y₁) (φ y₂) ∧
      X.dist (φ y₁) (φ y₂) ≤ (κ * L) * dY y₁ y₂

/-- Every space `X ∈ C` flattens into `C` with distortion `κ = 1`. -/
theorem flattensInto_self {C : Set HadamardSpaceData} {X : HadamardSpaceData} (hX : X ∈ C) :
    FlattensInto C X.Carrier X.dist 1 := by
  refine ⟨X, hX, id, 1, one_pos, fun y₁ y₂ => ?_⟩
  simp

/-- If `G` resists flattening in `C` with constant `γ ≥ 0` and `(Y, dY)` flattens into `C`
with distortion `κ ≥ 0`, then EVERY placement `y : G.Vert → Y` obeys the dilated Poincaré
ceiling `V_Y(y) ≤ (κ² γ) * E_Y(y)`. -/
theorem flattensInto_inherits_poincare {C : Set HadamardSpaceData} {G : RegularMultigraph}
    {Y : Type*} {dY : Y → Y → ℝ} {γ κ : ℝ}
    (hγ : 0 ≤ γ) (_hκ : 0 ≤ κ)
    (hdY : ∀ y₁ y₂, 0 ≤ dY y₁ y₂)
    (hRes : ResistsFlattening C G γ)
    (hFlat : FlattensInto C Y dY κ)
    (y : G.Vert → Y) :
    G.pairVariance dY y ≤ (κ ^ 2 * γ) * G.edgeEnergy dY y := by
  rcases hFlat with ⟨X, hX, φ, L, hL, hlip⟩
  have hL2 : 0 < L ^ 2 := pow_pos hL 2
  have hV : L ^ 2 * G.pairVariance dY y ≤ G.pairVariance X.dist (φ ∘ y) := by
    unfold RegularMultigraph.pairVariance RegularMultigraph.pairVarianceD
    rw [show L ^ 2 * (1 / (G.order : ℝ) ^ 2 * ∑ u, ∑ v, dY (y u) (y v) ^ 2) =
        1 / (G.order : ℝ) ^ 2 * ∑ u, ∑ v, (L * dY (y u) (y v)) ^ 2 by
      simp_rw [mul_pow, ← Finset.mul_sum]; ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum; intro u _
    apply Finset.sum_le_sum; intro v _
    have h1 := (hlip (y u) (y v)).1
    have hnn : 0 ≤ L * dY (y u) (y v) := mul_nonneg hL.le (hdY _ _)
    exact pow_le_pow_left₀ hnn h1 2
  have hE : G.edgeEnergy X.dist (φ ∘ y) ≤ (κ * L) ^ 2 * G.edgeEnergy dY y := by
    unfold RegularMultigraph.edgeEnergy RegularMultigraph.edgeEnergyD
    rw [show (κ * L) ^ 2 * (1 / (G.order : ℝ) * ∑ u, ∑ v, G.kernel u v * dY (y u) (y v) ^ 2) =
        1 / (G.order : ℝ) * ∑ u, ∑ v, G.kernel u v * ((κ * L) * dY (y u) (y v)) ^ 2 by
      simp_rw [mul_pow]
      have hterm : ∀ u v : G.Vert,
          G.kernel u v * (κ ^ 2 * L ^ 2 * dY (y u) (y v) ^ 2) =
          (κ ^ 2 * L ^ 2) * (G.kernel u v * dY (y u) (y v) ^ 2) := by
        intro u v; ring
      simp_rw [hterm, ← Finset.mul_sum]
      ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum; intro u _
    apply Finset.sum_le_sum; intro v _
    apply mul_le_mul_of_nonneg_left _ (G.kernel_nonneg u v)
    have h2 := (hlip (y u) (y v)).2
    have hnn : 0 ≤ X.dist (φ (y u)) (φ (y v)) := X.dist_nonneg _ _
    exact pow_le_pow_left₀ hnn h2 2
  have hP := hRes X hX (φ ∘ y)
  have hcomb : L ^ 2 * G.pairVariance dY y ≤ L ^ 2 * ((κ ^ 2 * γ) * G.edgeEnergy dY y) := by
    calc L ^ 2 * G.pairVariance dY y
        ≤ G.pairVariance X.dist (φ ∘ y) := hV
      _ ≤ γ * G.edgeEnergy X.dist (φ ∘ y) := hP
      _ ≤ γ * ((κ * L) ^ 2 * G.edgeEnergy dY y) := mul_le_mul_of_nonneg_left hE hγ
      _ = L ^ 2 * ((κ ^ 2 * γ) * G.edgeEnergy dY y) := by ring
  exact le_of_mul_le_mul_left hcomb hL2

/-- Helper: total uniform probability weight on `G.Vert × G.Vert` sums to `1`. -/
private theorem sum_uniform_pairs_one (G : RegularMultigraph) :
    (1 / ((G.order : ℝ) ^ 2)) * ∑ _u : G.Vert, ∑ _v : G.Vert, (1 : ℝ) = 1 := by
  have hord : (G.order : ℝ) ≠ 0 := by exact_mod_cast G.order_pos.ne'
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  change (1 / (G.order : ℝ) ^ 2) * ((G.order : ℝ) * (G.order : ℝ)) = 1
  field_simp [hord]

/-- Helper: total Markov edge weight `(1 / n) * K(u, v)` sums to `1`. -/
private theorem sum_markov_edges_one (G : RegularMultigraph) :
    (1 / (G.order : ℝ)) * ∑ u : G.Vert, ∑ v : G.Vert, G.kernel u v = 1 := by
  have hord : (G.order : ℝ) ≠ 0 := by exact_mod_cast G.order_pos.ne'
  simp_rw [G.kernel_row_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  change (1 / (G.order : ℝ)) * (G.order : ℝ) = 1
  field_simp [hord]

/-- **"Like Sees Like" (Squared-Distance Tracking Error Floor):**
Suppose a relational source `G` resists flattening in class `C` with constant `γ ≥ 0`, and
carries a source configuration `x : G.Vert → S` in a metric space `(S, dS)`.
If a tracker `y : G.Vert → Y` lives in a state space `(Y, dY)` that flattens into `C` with
distortion `κ ≥ 0` and tracks all pairwise squared distances of `x` within error `δ`:
`|dY(y u, y v)² - dS(x u, x v)²| ≤ δ`, then:
`(V_S(x) - (κ² γ) * E_S(x)) / (1 + κ² γ) ≤ δ`.
When `κ² γ E_S(x) < V_S(x)`, this gives a uniform positive lower bound for trackers
that flatten into `C` with distortion at most `κ`. -/
theorem like_sees_like_sq_error_floor {C : Set HadamardSpaceData} {G : RegularMultigraph}
    {S Y : Type*} {dS : S → S → ℝ} {dY : Y → Y → ℝ} {γ κ δ : ℝ}
    (hγ : 0 ≤ γ) (hκ : 0 ≤ κ)
    (hdY : ∀ y₁ y₂, 0 ≤ dY y₁ y₂)
    (hRes : ResistsFlattening C G γ)
    (hFlat : FlattensInto C Y dY κ)
    (x : G.Vert → S) (y : G.Vert → Y)
    (htrack : ∀ u v : G.Vert, |dY (y u) (y v) ^ 2 - dS (x u) (x v) ^ 2| ≤ δ) :
    (G.pairVariance dS x - (κ ^ 2 * γ) * G.edgeEnergy dS x) / (1 + κ ^ 2 * γ) ≤ δ := by
  have hP := flattensInto_inherits_poincare hγ hκ hdY hRes hFlat y
  have hV_diff : G.pairVariance dS x - δ ≤ G.pairVariance dY y := by
    have h1 : G.pairVariance dS x ≤ G.pairVariance dY y + δ := by
      unfold RegularMultigraph.pairVariance RegularMultigraph.pairVarianceD
      calc (1 / (G.order : ℝ) ^ 2) * ∑ u, ∑ v, dS (x u) (x v) ^ 2
          ≤ (1 / (G.order : ℝ) ^ 2) * ∑ u, ∑ v, (dY (y u) (y v) ^ 2 + δ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Finset.sum_le_sum; intro u _
            apply Finset.sum_le_sum; intro v _
            have h := (abs_le.mp (htrack u v)).1
            linarith
        _ = (1 / (G.order : ℝ) ^ 2) * ∑ u, ∑ v, dY (y u) (y v) ^ 2 +
            (1 / (G.order : ℝ) ^ 2) * ∑ _u : G.Vert, ∑ _v : G.Vert, δ := by
            simp_rw [Finset.sum_add_distrib, mul_add]
        _ = (1 / (G.order : ℝ) ^ 2) * ∑ u, ∑ v, dY (y u) (y v) ^ 2 + δ := by
            congr 1
            have h := sum_uniform_pairs_one G
            have hconst : ∑ _u : G.Vert, ∑ _v : G.Vert, δ =
                (∑ _u : G.Vert, ∑ _v : G.Vert, (1 : ℝ)) * δ := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
            rw [hconst, ← mul_assoc, h, one_mul]
    linarith
  have hE_diff : G.edgeEnergy dY y ≤ G.edgeEnergy dS x + δ := by
    unfold RegularMultigraph.edgeEnergy RegularMultigraph.edgeEnergyD
    calc (1 / (G.order : ℝ)) * ∑ u, ∑ v, G.kernel u v * dY (y u) (y v) ^ 2
        ≤ (1 / (G.order : ℝ)) * ∑ u, ∑ v, G.kernel u v * (dS (x u) (x v) ^ 2 + δ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum; intro u _
          apply Finset.sum_le_sum; intro v _
          apply mul_le_mul_of_nonneg_left _ (G.kernel_nonneg u v)
          have h := (abs_le.mp (htrack u v)).2
          linarith
      _ = (1 / (G.order : ℝ)) * ∑ u, ∑ v, G.kernel u v * dS (x u) (x v) ^ 2 +
          ((1 / (G.order : ℝ)) * ∑ u, ∑ v, G.kernel u v) * δ := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
          ring
      _ = (1 / (G.order : ℝ)) * ∑ u, ∑ v, G.kernel u v * dS (x u) (x v) ^ 2 + δ := by
          rw [sum_markov_edges_one G, one_mul]
  have hden : 0 < 1 + κ ^ 2 * γ := by positivity
  rw [div_le_iff₀ hden]
  have hmul : (κ ^ 2 * γ) * G.edgeEnergy dY y ≤ (κ ^ 2 * γ) * (G.edgeEnergy dS x + δ) :=
    mul_le_mul_of_nonneg_left hE_diff (by positivity)
  nlinarith

/-- When `κ² γ E_S(x) < V_S(x)`, every tracker that flattens into `C` with distortion
at most `κ` incurs strictly positive squared-distance error. -/
theorem like_sees_like_sq_error_pos {C : Set HadamardSpaceData} {G : RegularMultigraph}
    {S Y : Type*} {dS : S → S → ℝ} {dY : Y → Y → ℝ} {γ κ δ : ℝ}
    (hγ : 0 ≤ γ) (hκ : 0 ≤ κ)
    (hdY : ∀ y₁ y₂, 0 ≤ dY y₁ y₂)
    (hRes : ResistsFlattening C G γ)
    (hFlat : FlattensInto C Y dY κ)
    (x : G.Vert → S) (y : G.Vert → Y)
    (hgap : (κ ^ 2 * γ) * G.edgeEnergy dS x < G.pairVariance dS x)
    (htrack : ∀ u v : G.Vert, |dY (y u) (y v) ^ 2 - dS (x u) (x v) ^ 2| ≤ δ) :
    0 < δ := by
  have hfloor := like_sees_like_sq_error_floor hγ hκ hdY hRes hFlat x y htrack
  have hpos : 0 < (G.pairVariance dS x - (κ ^ 2 * γ) * G.edgeEnergy dS x) / (1 + κ ^ 2 * γ) :=
    div_pos (sub_pos.mpr hgap) (by positivity)
  exact hpos.trans_le hfloor

/-- Finite weighted `L²` triangle inequality (Minkowski step): if `∑ w_i = 1`, `w_i ≥ 0`,
and `0 ≤ a_i ≤ b_i + ε` (`b_i ≥ 0, ε ≥ 0`), then `√(∑ w_i a_i²) ≤ √(∑ w_i b_i²) + ε`. -/
private theorem weighted_l2_add_const_le {ι : Type*} [Fintype ι]
    (w a b : ι → ℝ) {ε : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hwsum : ∑ i, w i = 1)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hε : 0 ≤ ε)
    (hle : ∀ i, a i ≤ b i + ε) :
    Real.sqrt (∑ i, w i * a i ^ 2) ≤ Real.sqrt (∑ i, w i * b i ^ 2) + ε := by
  have hBnn : 0 ≤ ∑ i, w i * b i ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have hcs : (∑ i, w i * b i) ^ 2 ≤ (∑ i, w i) * (∑ i, w i * b i ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i) * b i)
    have hlhs : ∑ i : ι, Real.sqrt (w i) * (Real.sqrt (w i) * b i) = ∑ i, w i * b i := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← mul_assoc, Real.mul_self_sqrt (hw i)]
    have hrhs1 : ∑ i : ι, Real.sqrt (w i) ^ 2 = ∑ i, w i :=
      Finset.sum_congr rfl (fun i _ => Real.sq_sqrt (hw i))
    have hrhs2 : ∑ i : ι, (Real.sqrt (w i) * b i) ^ 2 = ∑ i, w i * b i ^ 2 := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [mul_pow, Real.sq_sqrt (hw i)]
    rw [hlhs, hrhs1, hrhs2] at h
    exact h
  rw [hwsum, one_mul] at hcs
  have hmean : ∑ i, w i * b i ≤ Real.sqrt (∑ i, w i * b i ^ 2) := by
    have hnn : 0 ≤ ∑ i, w i * b i :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hb i))
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hcs
  have hsq : ∑ i, w i * a i ^ 2 ≤ (Real.sqrt (∑ i, w i * b i ^ 2) + ε) ^ 2 := by
    calc ∑ i, w i * a i ^ 2
        ≤ ∑ i, w i * (b i + ε) ^ 2 := by
          apply Finset.sum_le_sum; intro i _
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha i) (hle i) 2) (hw i)
      _ = (∑ i, w i * b i ^ 2) + 2 * ε * (∑ i, w i * b i) + ε ^ 2 * (∑ i, w i) := by
          have hexp : ∀ i, w i * (b i + ε) ^ 2 =
              w i * b i ^ 2 + 2 * ε * (w i * b i) + ε ^ 2 * w i := by intro i; ring
          simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (∑ i, w i * b i ^ 2) + 2 * ε * Real.sqrt (∑ i, w i * b i ^ 2) + ε ^ 2 := by
          rw [hwsum, mul_one]
          nlinarith
      _ = (Real.sqrt (∑ i, w i * b i ^ 2) + ε) ^ 2 := by
          rw [add_sq, Real.sq_sqrt hBnn]
          ring
  have hrhs_nn : 0 ≤ Real.sqrt (∑ i, w i * b i ^ 2) + ε :=
    add_nonneg (Real.sqrt_nonneg _) hε
  calc Real.sqrt (∑ i, w i * a i ^ 2)
      ≤ Real.sqrt ((Real.sqrt (∑ i, w i * b i ^ 2) + ε) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (∑ i, w i * b i ^ 2) + ε := Real.sqrt_sq hrhs_nn

private theorem pairVariance_eq_prod_sum {Z : Type*} (G : RegularMultigraph)
    (dZ : Z → Z → ℝ) (z : G.Vert → Z) :
    G.pairVariance dZ z =
      ∑ p : G.Vert × G.Vert, (1 / (G.order : ℝ) ^ 2) * dZ (z p.1) (z p.2) ^ 2 := by
  unfold RegularMultigraph.pairVariance RegularMultigraph.pairVarianceD
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.mul_sum]

private theorem edgeEnergy_eq_prod_sum {Z : Type*} (G : RegularMultigraph)
    (dZ : Z → Z → ℝ) (z : G.Vert → Z) :
    G.edgeEnergy dZ z =
      ∑ p : G.Vert × G.Vert, ((1 / (G.order : ℝ)) * G.kernel p.1 p.2) * dZ (z p.1) (z p.2) ^ 2 := by
  unfold RegularMultigraph.edgeEnergy RegularMultigraph.edgeEnergyD
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun v _ => by ring)

/-- **"Like Sees Like" (Linear-Distance Tracking Error Floor):**
Under the same hypotheses, if a `C`-flattenable tracker `y : G.Vert → Y` tracks all pairwise
distances of `x` within unsquared error `ε ≥ 0` (`|dY(y u, y v) - dS(x u, x v)| ≤ ε`), then:
`(√(V_S(x)) - κ √γ √(E_S(x))) / (1 + κ √γ) ≤ ε`. -/
theorem like_sees_like_dist_error_floor {C : Set HadamardSpaceData} {G : RegularMultigraph}
    {S Y : Type*} {dS : S → S → ℝ} {dY : Y → Y → ℝ} {γ κ ε : ℝ}
    (hγ : 0 ≤ γ) (hκ : 0 ≤ κ) (hε : 0 ≤ ε)
    (hdS : ∀ s₁ s₂, 0 ≤ dS s₁ s₂) (hdY : ∀ y₁ y₂, 0 ≤ dY y₁ y₂)
    (hRes : ResistsFlattening C G γ)
    (hFlat : FlattensInto C Y dY κ)
    (x : G.Vert → S) (y : G.Vert → Y)
    (htrack : ∀ u v : G.Vert, |dY (y u) (y v) - dS (x u) (x v)| ≤ ε) :
    (Real.sqrt (G.pairVariance dS x) -
      κ * Real.sqrt γ * Real.sqrt (G.edgeEnergy dS x)) / (1 + κ * Real.sqrt γ) ≤ ε := by
  have hP := flattensInto_inherits_poincare hγ hκ hdY hRes hFlat y
  have hsqrtP : Real.sqrt (G.pairVariance dY y) ≤
      κ * Real.sqrt γ * Real.sqrt (G.edgeEnergy dY y) := by
    have h1 := Real.sqrt_le_sqrt hP
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq hκ] at h1
    exact h1
  have hV_tri : Real.sqrt (G.pairVariance dS x) ≤ Real.sqrt (G.pairVariance dY y) + ε := by
    rw [pairVariance_eq_prod_sum G dS x, pairVariance_eq_prod_sum G dY y]
    refine weighted_l2_add_const_le
      (fun _ : G.Vert × G.Vert => 1 / (G.order : ℝ) ^ 2)
      (fun p => dS (x p.1) (x p.2)) (fun p => dY (y p.1) (y p.2))
      (fun _ => by positivity) ?_ (fun p => hdS _ _) (fun p => hdY _ _) hε ?_
    · rw [Fintype.sum_prod_type]
      have h := sum_uniform_pairs_one G
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h ⊢
      linarith
    · intro p
      have h := (abs_le.mp (htrack p.1 p.2)).1
      linarith
  have hE_tri : Real.sqrt (G.edgeEnergy dY y) ≤ Real.sqrt (G.edgeEnergy dS x) + ε := by
    rw [edgeEnergy_eq_prod_sum G dY y, edgeEnergy_eq_prod_sum G dS x]
    refine weighted_l2_add_const_le
      (fun p : G.Vert × G.Vert => (1 / (G.order : ℝ)) * G.kernel p.1 p.2)
      (fun p => dY (y p.1) (y p.2)) (fun p => dS (x p.1) (x p.2))
      (fun p => mul_nonneg (by positivity) (G.kernel_nonneg p.1 p.2)) ?_
      (fun p => hdY _ _) (fun p => hdS _ _) hε ?_
    · rw [Fintype.sum_prod_type]
      have h := sum_markov_edges_one G
      simpa [Finset.mul_sum] using h
    · intro p
      have h := (abs_le.mp (htrack p.1 p.2)).2
      linarith
  have hden : 0 < 1 + κ * Real.sqrt γ := by positivity
  rw [div_le_iff₀ hden]
  have hmul : κ * Real.sqrt γ * Real.sqrt (G.edgeEnergy dY y) ≤
      κ * Real.sqrt γ * (Real.sqrt (G.edgeEnergy dS x) + ε) :=
    mul_le_mul_of_nonneg_left hE_tri (by positivity)
  nlinarith

/-- **"Like Sees Like" (Multiplicative Bi-Lipschitz Distortion Floor):**
If a `C`-flattenable tracker `y : G.Vert → Y` tracks `x : G.Vert → S` with bi-Lipschitz
bounds `c₁ * dS(x u, x v) ≤ dY(y u, y v) ≤ c₂ * dS(x u, x v)` (`0 < c₁`, `0 ≤ c₂`) and
`γ > 0`, `κ > 0`, `E_S(x) > 0`, then the tracking distortion satisfies:
`V_S(x) / (κ² γ E_S(x)) ≤ (c₂ / c₁)²`. -/
theorem like_sees_like_distortion_floor {C : Set HadamardSpaceData} {G : RegularMultigraph}
    {S Y : Type*} {dS : S → S → ℝ} {dY : Y → Y → ℝ} {γ κ c₁ c₂ : ℝ}
    (hγ : 0 < γ) (hκ : 0 < κ) (hc₁ : 0 < c₁) (_hc₂ : 0 ≤ c₂)
    (hdS : ∀ s₁ s₂, 0 ≤ dS s₁ s₂) (hdY : ∀ y₁ y₂, 0 ≤ dY y₁ y₂)
    (hRes : ResistsFlattening C G γ)
    (hFlat : FlattensInto C Y dY κ)
    (x : G.Vert → S) (y : G.Vert → Y)
    (hEpos : 0 < G.edgeEnergy dS x)
    (hlip : ∀ u v : G.Vert,
      c₁ * dS (x u) (x v) ≤ dY (y u) (y v) ∧ dY (y u) (y v) ≤ c₂ * dS (x u) (x v)) :
    G.pairVariance dS x / ((κ ^ 2 * γ) * G.edgeEnergy dS x) ≤ (c₂ / c₁) ^ 2 := by
  have hP := flattensInto_inherits_poincare hγ.le hκ.le hdY hRes hFlat y
  have hV : c₁ ^ 2 * G.pairVariance dS x ≤ G.pairVariance dY y := by
    unfold RegularMultigraph.pairVariance RegularMultigraph.pairVarianceD
    rw [show c₁ ^ 2 * (1 / (G.order : ℝ) ^ 2 * ∑ u, ∑ v, dS (x u) (x v) ^ 2) =
        1 / (G.order : ℝ) ^ 2 * ∑ u, ∑ v, (c₁ * dS (x u) (x v)) ^ 2 by
      simp_rw [mul_pow, ← Finset.mul_sum]; ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum; intro u _
    apply Finset.sum_le_sum; intro v _
    exact pow_le_pow_left₀ (mul_nonneg hc₁.le (hdS _ _)) (hlip u v).1 2
  have hE : G.edgeEnergy dY y ≤ c₂ ^ 2 * G.edgeEnergy dS x := by
    unfold RegularMultigraph.edgeEnergy RegularMultigraph.edgeEnergyD
    rw [show c₂ ^ 2 * (1 / (G.order : ℝ) * ∑ u, ∑ v, G.kernel u v * dS (x u) (x v) ^ 2) =
        1 / (G.order : ℝ) * ∑ u, ∑ v, G.kernel u v * (c₂ * dS (x u) (x v)) ^ 2 by
      simp_rw [mul_pow]
      have hterm : ∀ u v : G.Vert,
          G.kernel u v * (c₂ ^ 2 * dS (x u) (x v) ^ 2) =
          c₂ ^ 2 * (G.kernel u v * dS (x u) (x v) ^ 2) := by intro u v; ring
      simp_rw [hterm, ← Finset.mul_sum]; ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum; intro u _
    apply Finset.sum_le_sum; intro v _
    apply mul_le_mul_of_nonneg_left _ (G.kernel_nonneg u v)
    exact pow_le_pow_left₀ (hdY _ _) (hlip u v).2 2
  have hden : 0 < (κ ^ 2 * γ) * G.edgeEnergy dS x := by positivity
  rw [div_le_iff₀ hden, div_pow]
  have hcomb : c₁ ^ 2 * G.pairVariance dS x ≤ c₂ ^ 2 * ((κ ^ 2 * γ) * G.edgeEnergy dS x) := by
    calc c₁ ^ 2 * G.pairVariance dS x
        ≤ G.pairVariance dY y := hV
      _ ≤ (κ ^ 2 * γ) * G.edgeEnergy dY y := hP
      _ ≤ (κ ^ 2 * γ) * (c₂ ^ 2 * G.edgeEnergy dS x) :=
          mul_le_mul_of_nonneg_left hE (by positivity)
      _ = c₂ ^ 2 * ((κ ^ 2 * γ) * G.edgeEnergy dS x) := by ring
  have hc1sq : (0 : ℝ) < c₁ ^ 2 := pow_pos hc₁ 2
  rw [div_mul_eq_mul_div, le_div_iff₀ hc1sq]
  linarith

/-! ### Section 4a: Concrete Witness (`K_{3,3}` Intrinsic Metric vs Every 1D Tracker) -/

/-- Exact shortest-path graph distance on `K_{3,3}` (`Fin 6`):
`0` on diagonal, `1` across opposite parts, `2` between distinct vertices in the same part. -/
def k33DistNat (u v : Fin 6) : ℕ :=
  if u = v then 0
  else if completeBipartite33.arc u v = 1 then 1
  else 2

def k33Dist (u v : Fin 6) : ℝ := (k33DistNat u v : ℝ)

theorem k33Dist_metric :
    (∀ u, k33Dist u u = 0) ∧
    (∀ u v, k33Dist u v = k33Dist v u) ∧
    (∀ u v, 0 ≤ k33Dist u v) ∧
    (∀ u v w, k33Dist u w ≤ k33Dist u v + k33Dist v w) := by
  refine ⟨fun u => ?_, fun u v => ?_, fun u v => by unfold k33Dist; positivity, fun u v w => ?_⟩
  · have h : k33DistNat u u = 0 := by revert u; decide
    simp [k33Dist, h]
  · have h : k33DistNat u v = k33DistNat v u := by revert u v; decide
    simp [k33Dist, h]
  · have h : k33DistNat u w ≤ k33DistNat u v + k33DistNat v w := by revert u v w; decide
    unfold k33Dist
    exact_mod_cast h

theorem k33Dist_variance_and_energy :
    completeBipartite33.pairVariance k33Dist id = (11 : ℝ) / 6 ∧
    completeBipartite33.edgeEnergy k33Dist id = 1 := by
  have hord : (completeBipartite33.order : ℝ) = 6 := by
    change ((Fintype.card (Fin 6) : ℕ) : ℝ) = 6
    norm_num
  have hsumV : (∑ u : Fin 6, ∑ v : Fin 6, k33DistNat u v ^ 2) = 66 := by decide
  have hsumE : (∑ u : Fin 6, ∑ v : Fin 6, completeBipartite33.arc u v * k33DistNat u v ^ 2) = 18 := by
    decide
  constructor
  · unfold RegularMultigraph.pairVariance RegularMultigraph.pairVarianceD k33Dist
    rw [hord]
    have hcast : (∑ u : Fin 6, ∑ v : Fin 6, (k33DistNat u v : ℝ) ^ 2) = 66 := by
      exact_mod_cast hsumV
    change (1 / (6 : ℝ) ^ 2) * ∑ u : Fin 6, ∑ v : Fin 6, (k33DistNat u v : ℝ) ^ 2 = 11 / 6
    rw [hcast]
    norm_num
  · unfold RegularMultigraph.edgeEnergy RegularMultigraph.edgeEnergyD RegularMultigraph.kernel k33Dist
    rw [hord]
    have hcast :
        (∑ u : Fin 6, ∑ v : Fin 6,
          (completeBipartite33.arc u v : ℝ) * (k33DistNat u v : ℝ) ^ 2) = 18 := by
      exact_mod_cast hsumE
    have hterm : ∀ u v : Fin 6,
        ((completeBipartite33.arc u v : ℝ) / (completeBipartite33.deg : ℝ)) *
          (k33DistNat u v : ℝ) ^ 2 =
        ((completeBipartite33.arc u v : ℝ) * (k33DistNat u v : ℝ) ^ 2) *
          (completeBipartite33.deg : ℝ)⁻¹ := by
      intro u v; ring
    change (1 / (6 : ℝ)) *
      (∑ u : Fin 6, ∑ v : Fin 6,
        ((completeBipartite33.arc u v : ℝ) / (completeBipartite33.deg : ℝ)) *
          (k33DistNat u v : ℝ) ^ 2) = 1
    simp_rw [hterm, ← Finset.sum_mul]
    rw [hcast]
    change (1 / (6 : ℝ)) * (18 * (3 : ℝ)⁻¹) = 1
    norm_num

/-- **Concrete "Like Sees Like" Separation (`K_{3,3}` vs Real-Line Trackers):**
For the intrinsic shortest-path metric `k33Dist` on `K_{3,3}` (`V = 11/6, E = 1`):
1. For nonnegative `dY` satisfying `FlattensInto {realLineHadamard} Y dY 1`, every placement
   has squared-distance error `δ ≥ 5/12` and distance error `ε ≥ (√(11/6) - 1) / 2`.
2. The identity placement on `(Fin 6, k33Dist)` has zero distance error.

A separate dynamical interpretation uses `ConjugateTracker.refl` for a chosen source.
The zero-error statement itself concerns only the identity placement. -/
theorem k33_defeats_realLine_tracker
    {Y : Type*} {dY : Y → Y → ℝ}
    (hdY : ∀ y₁ y₂, 0 ≤ dY y₁ y₂)
    (hFlat : FlattensInto ({realLineHadamard} : Set HadamardSpaceData) Y dY 1)
    (y : Fin 6 → Y) :
    (∀ δ : ℝ, (∀ u v : Fin 6, |dY (y u) (y v) ^ 2 - k33Dist u v ^ 2| ≤ δ) →
      (5 : ℝ) / 12 ≤ δ) ∧
    (∀ ε : ℝ, 0 ≤ ε → (∀ u v : Fin 6, |dY (y u) (y v) - k33Dist u v| ≤ ε) →
      (Real.sqrt ((11 : ℝ) / 6) - 1) / 2 ≤ ε) ∧
    (∀ u v : Fin 6, |k33Dist (id u) (id v) - k33Dist u v| ≤ 0) := by
  obtain ⟨hV, hE⟩ := k33Dist_variance_and_energy
  refine ⟨fun δ hδ => ?_, fun ε hε htrack => ?_, fun u v => by simp⟩
  · have hfloor := like_sees_like_sq_error_floor
      (C := ({realLineHadamard} : Set HadamardSpaceData))
      (G := completeBipartite33) (dS := k33Dist) (dY := dY)
      zero_le_one zero_le_one hdY completeBipartite33_resistsFlattening_realLine hFlat
      id y hδ
    rw [hV, hE] at hfloor
    linarith
  · have hfloor := like_sees_like_dist_error_floor
      (C := ({realLineHadamard} : Set HadamardSpaceData))
      (G := completeBipartite33) (dS := k33Dist) (dY := dY)
      zero_le_one zero_le_one hε k33Dist_metric.2.2.1 hdY
      completeBipartite33_resistsFlattening_realLine hFlat id y htrack
    rw [hV, hE, Real.sqrt_one] at hfloor
    linarith

/-! ### Section 4b: Asymptotic `ClassHasPorts` Tracking Obstruction -/

/-- **Ports Family Tracking Obstruction:**
Whenever a geometry class `C` has ports (`ClassHasPorts C`), there exist a fixed degree `D > 0`
and uniform Poincaré constant `γ > 0` such that at every scale `M : ℕ`, there is a `D`-regular
multigraph `G` of order `≥ M` resisting flattening in `C` with constant `γ`; for EVERY source
configuration `x : G.Vert → S` on `G` and EVERY tracker `y : G.Vert → Y` whose state space
flattens into `C` with distortion `κ ≥ 0`, the squared-distance tracking error obeys the
uniform floor `(V_S(x) - κ² γ E_S(x)) / (1 + κ² γ) ≤ δ`. -/
theorem ports_family_defeats_flat_tracker {C : Set HadamardSpaceData}
    (hPorts : ClassHasPorts C) :
    ∃ (D : ℕ) (γ : ℝ), 0 < D ∧ 0 < γ ∧
      ∀ M : ℕ, ∃ G : RegularMultigraph,
        G.deg = D ∧ M ≤ G.order ∧ ResistsFlattening C G γ ∧
        ∀ {S Y : Type*} {dS : S → S → ℝ} {dY : Y → Y → ℝ} {κ δ : ℝ},
          0 ≤ κ → (∀ y₁ y₂, 0 ≤ dY y₁ y₂) →
          FlattensInto C Y dY κ →
          ∀ (x : G.Vert → S) (y : G.Vert → Y),
            (∀ u v : G.Vert, |dY (y u) (y v) ^ 2 - dS (x u) (x v) ^ 2| ≤ δ) →
            (G.pairVariance dS x - (κ ^ 2 * γ) * G.edgeEnergy dS x) / (1 + κ ^ 2 * γ) ≤ δ := by
  rcases hPorts with ⟨D, γ, hD, hγ, hfam⟩
  refine ⟨D, γ, hD, hγ, fun M => ?_⟩
  rcases hfam M with ⟨G, hdeg, hord, hP⟩
  exact ⟨G, hdeg, hord, hP, fun hκ hdY hFlat x y htrack =>
    like_sees_like_sq_error_floor hγ.le hκ hdY hP hFlat x y htrack⟩

/-- **CONJECTURE:** Empirical identification of biological/artificial neural representations
or turbulent environmental dynamics with high-dimensional `ResistsFlattening` structures. -/
def ghostsEmpiricalStatus : EpistemicTag := .conjecture

end Unification.Upstream

#print axioms Unification.Upstream.resistsFlattening_iff_satisfiesPoincare
#print axioms Unification.Upstream.familyResistsFlattening_iff_classHasPorts
#print axioms Unification.Upstream.resistsFlattening_mono_class
#print axioms Unification.Upstream.resistsFlattening_mono_const
#print axioms Unification.Upstream.resistsFlattening_realLine_iff_scalar
#print axioms Unification.Upstream.totalArcs_eq
#print axioms Unification.Upstream.cycle4_resistsFlattening_all_hadamard
#print axioms Unification.Upstream.cycle4_twoK2_same_counts
#print axioms Unification.Upstream.twoK2_not_resistsFlattening_realLine
#print axioms Unification.Upstream.poincare_not_function_of_counts
#print axioms Unification.Upstream.k33_and_prism3_structural_match
#print axioms Unification.Upstream.completeBipartite33_scalar_poincare
#print axioms Unification.Upstream.completeBipartite33_resistsFlattening_realLine
#print axioms Unification.Upstream.prism3_poincare_ge_three_halves
#print axioms Unification.Upstream.prism3_not_resistsFlattening_realLine_one
#print axioms Unification.Upstream.connected_simple_poincare_not_function_of_counts
#print axioms Unification.Upstream.algebraic_and_geometric_flattening_resistance
#print axioms Unification.Upstream.flattensInto_self
#print axioms Unification.Upstream.flattensInto_inherits_poincare
#print axioms Unification.Upstream.like_sees_like_sq_error_floor
#print axioms Unification.Upstream.like_sees_like_sq_error_pos
#print axioms Unification.Upstream.like_sees_like_dist_error_floor
#print axioms Unification.Upstream.like_sees_like_distortion_floor
#print axioms Unification.Upstream.k33Dist_metric
#print axioms Unification.Upstream.k33Dist_variance_and_energy
#print axioms Unification.Upstream.k33_defeats_realLine_tracker
#print axioms Unification.Upstream.ports_family_defeats_flat_tracker
