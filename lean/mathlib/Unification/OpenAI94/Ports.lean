import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Ports Property in OpenAI's 9/4 Preprint

This module formalizes the exact definition of a class of Hadamard (complete `CAT(0)`) spaces
or a field **having ports** from OpenAI's companion preprints `[oaG]` (*Euclidean geometry in
the asymptotic spectrum of tensors*, 24 Nov 2026, Definition `def:ports`) and `[oaP]` (*Circuit
lower bounds for Hamiltonian cycle and the permanent*, 24 Nov 2026, Sections `sec:prices` and
`sec:poincare`), as used in Section 4 (`build/list.tex`) of *The matrix multiplication exponent
is nine fourths*.

## Summary of proved results

1. **Exact definitions (`RegularMultigraph`, `edgeEnergy`, `pairVariance`, `SatisfiesPoincare`,
   `ClassHasPorts`, `FieldHasPorts`):**
   Formalizes regular symmetric multigraphs, their normalized walk energies `E_G(x)` and pair
   variances `V(x)` in a pseudometric space, the nonlinear Poincare inequality `V(x) ≤ γ E_G(x)`,
   and the ports property for a class of Hadamard spaces (and for a field via its spectral class).
2. **Characteristic invariance (`SameCharSameSpectralClass`, `fieldHasPorts_iff_of_same_char`):**
   Conditional on the named premise `SameCharSameSpectralClass` (`[oaG]` Lemma `lem:comparison`,
   unproved in this repository), `FieldHasPorts` depends only on `ringChar k`, so `F_2` and `F_4`
   have identical port status (and likewise every `F_{p^r}` agrees with `F_p`).
3. **Tree-to-scalar Poincare bound for a supplied median placement (`tree_poincare_le_four_scalar`):**
   For any regular multigraph `G` obeying a scalar (`ℝ`) Poincare bound `γ ≥ 0` and any supplied
   `T : TreeMedianPlacement G`, `G.pairVariance T.d id ≤ (4 * γ) * G.edgeEnergy T.d id` (proved
   by averaging over all `±1` component sign assignments). Constructing a `TreeMedianPlacement`
   from an arbitrary metric tree and lifting to finite `ℓ₂` products or Hilbert spaces are not
   formalized in this module.
4. **4-point `CAT(0)` quadrilateral-cone lower bound from 1-Lipschitz pseudometrics
   (`hadamard_sq_inQuadCone`, `pseudometric_inQuadCone`, `quad_poincare_ge_avg_graph_dist`):**
   Every Hadamard squared-distance table (`hadamard_sq_inQuadCone`) and every unsquared
   pseudometric `ρ` (`pseudometric_inQuadCone`) belong to `InQuadCone`. If `ρ` is 1-Lipschitz on
   arcs of `G` (`0 < G.arc u v → ρ u v ≤ 1`), then `G.edgeEnergyD ρ ≤ 1`, so any `γ ≥ 0`
   satisfying `G.pairVarianceD D ≤ γ * G.edgeEnergyD D` for all `D ∈ InQuadCone` obeys
   `G.pairVarianceD ρ ≤ γ` (`quad_poincare_ge_avg_graph_dist`). Defining the shortest-path metric
   `d_G` on connected graphs and proving `Ω(log n / log d)` growth are not formalized here.
5. **Finite-seed amplification (`barycenter_variance_le_half_pairVariance`,
   `replacement_step_bound`, `replacement_fixed_point`, `ReplacementProductStep`,
   `single_seed_implies_hasPorts`, `port_seed_order_lower_bound`):**
   Unconditionally proves the `CAT(0)` barycenter dispersion bound
   (`barycenter_variance_le_half_pairVariance`), the algebraic one-step recurrence
   (`replacement_step_bound`), its fixed-point stability (`replacement_fixed_point`), and the
   arithmetic lower bound `1 ≤ d → 3456 ≤ t → (2 * d + 1) ^ t ≤ n / 2 → 2 * 3 ^ 3456 ≤ n`
   (`port_seed_order_lower_bound`). Conditionally on the named premise
   `ReplacementProductStep C H β t`, `single_seed_implies_hasPorts` iterates from a 1-vertex
   `2 * H.deg`-regular loop graph to prove `ClassHasPorts C` whenever `2 ≤ H.order`, `0 < t`,
   and `3456 * max 1 β ≤ t`.
6. **Concrete finite graph certificates (`cycle4_quad_upper_bound`, `cycle5_quad_upper_bound`,
   `cycle5QuadWitness_quad_nat`, `cycle5QuadWitness_inQuadCone`, `cycle5QuadWitness_ratio`,
   `petersenQuadWitness_quad_nat`, `petersenQuadWitness_inQuadCone`, `petersenQuadWitness_ratio`):**
   Verified via `decide` on finite types and exact arithmetic:
   - Exact dual upper bounds `pairVarianceD D ≤ 1 * edgeEnergyD D` on `C_4` and
     `pairVarianceD D ≤ (8 / 5) * edgeEnergyD D` on `C_5` for every `D ∈ InQuadCone`.
   - `InQuadCone` primal witnesses achieving `V = 8/5, E = 1` on `C_5` (matching the upper bound,
     certifying `γ_quad(C_5) = 8/5`) and `V = 21/10, E = 1` on the Petersen graph.

All theorems depend solely on Lean's three standard foundations.
-/

namespace Unification.OpenAI94

open scoped BigOperators

/-! ## Section 1: Regular Multigraphs and Nonlinear Poincare Inequalities -/

/-- A finite `deg`-regular symmetric multigraph with nonnegative integer arc multiplicities
(holding arcs / self-loops count once on the diagonal, matching `[oaG]` Definition `def:ports`
and `[oaP]` Section `sec:poincare`). -/
structure RegularMultigraph where
  Vert : Type
  [finVert : Fintype Vert]
  [decVert : DecidableEq Vert]
  [nonemptyVert : Nonempty Vert]
  deg : ℕ
  deg_pos : 0 < deg
  arc : Vert → Vert → ℕ
  arc_symm : ∀ u v, arc u v = arc v u
  row_sum : ∀ u, ∑ v : Vert, arc u v = deg

attribute [instance] RegularMultigraph.finVert RegularMultigraph.decVert
  RegularMultigraph.nonemptyVert

namespace RegularMultigraph

/-- Number of vertices of a regular multigraph. -/
def order (G : RegularMultigraph) : ℕ := Fintype.card G.Vert

theorem order_pos (G : RegularMultigraph) : 0 < G.order :=
  Fintype.card_pos

/-- Normalized Markov transition kernel `G_{uv} = arc(u, v) / deg`. -/
noncomputable def kernel (G : RegularMultigraph) (u v : G.Vert) : ℝ :=
  (G.arc u v : ℝ) / (G.deg : ℝ)

theorem kernel_nonneg (G : RegularMultigraph) (u v : G.Vert) : 0 ≤ G.kernel u v := by
  unfold kernel; positivity

theorem kernel_symm (G : RegularMultigraph) (u v : G.Vert) :
    G.kernel u v = G.kernel v u := by
  unfold kernel; rw [G.arc_symm]

theorem kernel_row_sum (G : RegularMultigraph) (u : G.Vert) :
    ∑ v : G.Vert, G.kernel u v = 1 := by
  unfold kernel
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, G.row_sum u]
  have hd : (G.deg : ℝ) ≠ 0 := by exact_mod_cast G.deg_pos.ne'
  exact mul_inv_cancel₀ hd

/-- Mean squared distance along a uniform directed arc of `G` given a squared-distance table
`D : Vert → Vert → ℝ`. -/
noncomputable def edgeEnergyD (G : RegularMultigraph) (D : G.Vert → G.Vert → ℝ) : ℝ :=
  (1 / (G.order : ℝ)) * ∑ u : G.Vert, ∑ v : G.Vert, G.kernel u v * D u v

/-- Mean squared distance between two independent uniform vertices of `G` given a
squared-distance table `D : Vert → Vert → ℝ`. -/
noncomputable def pairVarianceD (G : RegularMultigraph) (D : G.Vert → G.Vert → ℝ) : ℝ :=
  (1 / ((G.order : ℝ) ^ 2)) * ∑ u : G.Vert, ∑ v : G.Vert, D u v

/-- Mean squared edge length `E_G(x)` for a placement `x : Vert → X` in a metric space `(X, d)`. -/
noncomputable def edgeEnergy {X : Type*} (d : X → X → ℝ) (G : RegularMultigraph)
    (x : G.Vert → X) : ℝ :=
  G.edgeEnergyD (fun u v => (d (x u) (x v)) ^ 2)

/-- Mean squared distance `V(x)` between two independent uniform vertices for `x : Vert → X`. -/
noncomputable def pairVariance {X : Type*} (d : X → X → ℝ) (G : RegularMultigraph)
    (x : G.Vert → X) : ℝ :=
  G.pairVarianceD (fun u v => (d (x u) (x v)) ^ 2)

theorem edgeEnergy_nonneg {X : Type*} (d : X → X → ℝ) (G : RegularMultigraph)
    (x : G.Vert → X) : 0 ≤ G.edgeEnergy d x := by
  unfold edgeEnergy edgeEnergyD
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg; intro u _
  apply Finset.sum_nonneg; intro v _
  exact mul_nonneg (G.kernel_nonneg u v) (sq_nonneg _)

theorem pairVariance_nonneg {X : Type*} (d : X → X → ℝ) (G : RegularMultigraph)
    (x : G.Vert → X) : 0 ≤ G.pairVariance d x := by
  unfold pairVariance pairVarianceD
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg; intro u _
  apply Finset.sum_nonneg; intro v _
  exact sq_nonneg _

end RegularMultigraph

/-! ## Section 2: Hadamard Spaces, `ClassHasPorts`, `FieldHasPorts`, and Characteristic Invariance -/

/-- A metric space equipped with the two `CAT(0)` / Hadamard properties used in `[oaG]` and `[oaP]`:
the 4-point quadrilateral inequality (`eq:cur-quad`) and the finite-measure Cartan barycenter
variance inequality (`oaP/build/entropy.tex`, Proof of Lemma `lem:power`). -/
structure HadamardSpaceData where
  Carrier : Type
  dist : Carrier → Carrier → ℝ
  dist_self : ∀ x, dist x x = 0
  dist_symm : ∀ x y, dist x y = dist y x
  dist_nonneg : ∀ x y, 0 ≤ dist x y
  dist_triangle : ∀ x y z, dist x z ≤ dist x y + dist y z
  quad_ineq : ∀ a b c d : Carrier,
    dist a c ^ 2 + dist b d ^ 2 ≤
      dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2
  barycenter_variance : ∀ {ι : Type} [Fintype ι] (w : ι → ℝ) (pts : ι → Carrier),
    (∀ i, 0 ≤ w i) → (∑ i, w i = 1) →
    ∃ b : Carrier, ∀ z : Carrier,
      dist z b ^ 2 + ∑ i, w i * dist b (pts i) ^ 2 ≤ ∑ i, w i * dist z (pts i) ^ 2

/-- A graph `G` satisfies the nonlinear Poincare inequality with constant `γ` across a class `C`
of Hadamard spaces. -/
def SatisfiesPoincare (C : Set HadamardSpaceData) (G : RegularMultigraph) (γ : ℝ) : Prop :=
  ∀ X ∈ C, ∀ x : G.Vert → X.Carrier,
    G.pairVariance X.dist x ≤ γ * G.edgeEnergy X.dist x

/-- **Exact Definition (`[oaG]` Definition `def:ports`, `port-graphs.tex`; `[oaP]` `prices.tex`)**:
a class `C` of Hadamard spaces **has ports** (or **admits ports**) iff there exist a fixed degree
`D ≥ 1` and a uniform constant `γ > 0` such that `C` admits `D`-regular symmetric multigraphs
of arbitrarily large order obeying `V(x) ≤ γ E_G(x)` for every placement into every `X ∈ C`. -/
def ClassHasPorts (C : Set HadamardSpaceData) : Prop :=
  ∃ (D : ℕ) (γ : ℝ), 0 < D ∧ 0 < γ ∧
    ∀ M : ℕ, ∃ G : RegularMultigraph,
      G.deg = D ∧ M ≤ G.order ∧ SatisfiesPoincare C G γ

/-- Monotonicity of `ClassHasPorts`: if `C₁ ⊆ C₂` and `C₂` has ports, then `C₁` has ports.
In particular, if the full class of all Hadamard spaces has ports (the Mendel-Naor Hadamard
expander problem), then every field has ports. -/
theorem classHasPorts_mono {C₁ C₂ : Set HadamardSpaceData} (hsub : C₁ ⊆ C₂)
    (h : ClassHasPorts C₂) : ClassHasPorts C₁ := by
  rcases h with ⟨D, γ, hD, hγ, hfam⟩
  refine ⟨D, γ, hD, hγ, fun M => ?_⟩
  rcases hfam M with ⟨G, hdeg, hord, hP⟩
  exact ⟨G, hdeg, hord, fun X hX => hP X (hsub hX)⟩

/-- Parameterized spectral class of a field `k`: the set of Hadamard spectral spaces realizable
over `k`. A field `k` **has ports** iff its spectral class has ports. -/
def FieldHasPorts (SpectralClass : ∀ (k : Type), [Field k] → Set HadamardSpaceData)
    (k : Type) [Field k] : Prop :=
  ClassHasPorts (SpectralClass k)

/-- `[oaG]` Lemma `lem:comparison` (field-characteristic invariance of binary-wire spectral spaces):
two fields of the same characteristic have the exact same Hadamard spectral class. -/
def SameCharSameSpectralClass
    (SpectralClass : ∀ (k : Type), [Field k] → Set HadamardSpaceData) : Prop :=
  ∀ (k₁ k₂ : Type) [Field k₁] [Field k₂],
    ringChar k₁ = ringChar k₂ → SpectralClass k₁ = SpectralClass k₂

/-- **Characteristic invariance of ports**: under `[oaG]` Lemma `lem:comparison`, `FieldHasPorts`
depends only on `ringChar k`. In particular, `F_2` has ports iff `F_4` has ports (and every
finite extension `F_{p^r}` agrees with `F_p`). -/
theorem fieldHasPorts_iff_of_same_char
    {SpectralClass : ∀ (k : Type), [Field k] → Set HadamardSpaceData}
    (hChar : SameCharSameSpectralClass SpectralClass)
    (k₁ k₂ : Type) [Field k₁] [Field k₂] (heq : ringChar k₁ = ringChar k₂) :
    FieldHasPorts SpectralClass k₁ ↔ FieldHasPorts SpectralClass k₂ := by
  unfold FieldHasPorts
  rw [hChar k₁ k₂ heq]

/-! ## Section 3: Universal Tree-to-Scalar Poincare Reduction -/

/-- The scalar (`ℝ`, `|x - y|`) Poincare inequality for a regular multigraph `G`. -/
def SatisfiesScalarPoincare (G : RegularMultigraph) (γ : ℝ) : Prop :=
  ∀ f : G.Vert → ℝ,
    G.pairVariance (fun a b => |a - b|) f ≤ γ * G.edgeEnergy (fun a b => |a - b|) f

/-- A median-decomposed tree placement of `G.Vert`: a radial height `φ : G.Vert → ℝ≥0` from a
median `m` and a component assignment `comp : G.Vert → Fin k` such that:
1. Every component holds at most half the vertices (`2 * |comp⁻¹(c)| ≤ |V|`).
2. Within the same component, `|φ(u) - φ(v)| ≤ d(u, v)`.
3. Across distinct components, `d(u, v) = φ(u) + φ(v)`.
4. Globally, `d(u, v) ≤ φ(u) + φ(v)`.
(Motivation: placements of a finite vertex set into a metric tree possess such a decomposition at a
1-median `m`; existence of this decomposition from an abstract tree metric is not formalized here.) -/
structure TreeMedianPlacement (G : RegularMultigraph) where
  numComp : ℕ
  d : G.Vert → G.Vert → ℝ
  phi : G.Vert → ℝ
  comp : G.Vert → Fin numComp
  phi_nonneg : ∀ u, 0 ≤ phi u
  d_nonneg : ∀ u v, 0 ≤ d u v
  d_le_sum : ∀ u v, d u v ≤ phi u + phi v
  diff_le_same : ∀ u v, comp u = comp v → |phi u - phi v| ≤ d u v
  eq_sum_diff : ∀ u v, comp u ≠ comp v → d u v = phi u + phi v
  median_half : ∀ c : Fin numComp,
    2 * (Finset.univ.filter (fun v : G.Vert => comp v = c)).card ≤ G.order

/-- Signed scalar projection `ψ_ε(u) = (if ε (comp u) then 1 else -1) * φ(u)`. -/
def TreeMedianPlacement.signedProj {G : RegularMultigraph} (T : TreeMedianPlacement G)
    (ε : Fin T.numComp → Bool) (u : G.Vert) : ℝ :=
  (if ε (T.comp u) then (1 : ℝ) else -1) * T.phi u

/-- Every signed projection `ψ_ε` is 1-Lipschitz with respect to the tree metric `T.d`. -/
theorem TreeMedianPlacement.signedProj_lipschitz {G : RegularMultigraph}
    (T : TreeMedianPlacement G) (ε : Fin T.numComp → Bool) (u v : G.Vert) :
    |T.signedProj ε u - T.signedProj ε v| ≤ T.d u v := by
  unfold signedProj
  by_cases hcomp : T.comp u = T.comp v
  · rw [hcomp]
    cases ε (T.comp v)
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul]
      have hsub : -T.phi u - -T.phi v = -(T.phi u - T.phi v) := by ring
      rw [hsub, abs_neg]
      exact T.diff_le_same u v hcomp
    · simp only [↓reduceIte, one_mul]
      exact T.diff_le_same u v hcomp
  · rw [T.eq_sum_diff u v hcomp]
    have hu := T.phi_nonneg u
    have hv := T.phi_nonneg v
    cases ε (T.comp u) <;> cases ε (T.comp v) <;> simp only [Bool.false_eq_true, ↓reduceIte,
      one_mul, neg_one_mul]
    · have h1 : -T.phi u - -T.phi v = T.phi v - T.phi u := by ring
      rw [h1, abs_le]; constructor <;> linarith
    · have h1 : -T.phi u - T.phi v = -(T.phi u + T.phi v) := by ring
      rw [h1, abs_neg, abs_of_nonneg (by linarith)]
    · have h1 : T.phi u - -T.phi v = T.phi u + T.phi v := by ring
      rw [h1, abs_of_nonneg (by linarith)]
    · rw [abs_le]; constructor <;> linarith

/-- Helper: averaging the squared difference `(s_a a - s_b b)^2` over all sign functions
`ε : Fin k → Bool` when `c₁ ≠ c₂` equals `2^k * (a^2 + b^2)`. -/
private theorem sum_bool_sign_prod_zero {k : ℕ} {c₁ c₂ : Fin k} (hne : c₁ ≠ c₂) :
    ∑ ε : Fin k → Bool,
      ((if ε c₁ then (1 : ℝ) else -1) * (if ε c₂ then (1 : ℝ) else -1)) = 0 := by
  let flip : (Fin k → Bool) ≃ (Fin k → Bool) :=
    { toFun := fun ε c => if c = c₁ then !(ε c) else ε c
      invFun := fun ε c => if c = c₁ then !(ε c) else ε c
      left_inv := fun ε => by funext c; by_cases hc : c = c₁ <;> simp [hc]
      right_inv := fun ε => by funext c; by_cases hc : c = c₁ <;> simp [hc] }
  have hflip :
      ∑ ε : Fin k → Bool,
        ((if ε c₁ then (1 : ℝ) else -1) * (if ε c₂ then (1 : ℝ) else -1)) =
      ∑ ε : Fin k → Bool,
        ((if flip ε c₁ then (1 : ℝ) else -1) * (if flip ε c₂ then (1 : ℝ) else -1)) :=
    (Fintype.sum_equiv flip _ _ (fun _ => rfl)).symm
  have hneg :
      ∀ ε : Fin k → Bool,
        (if flip ε c₁ then (1 : ℝ) else -1) * (if flip ε c₂ then (1 : ℝ) else -1) =
        -((if ε c₁ then (1 : ℝ) else -1) * (if ε c₂ then (1 : ℝ) else -1)) := by
    intro ε
    simp only [flip, Equiv.coe_fn_mk, ↓reduceIte, hne.symm]
    cases ε c₁ <;> cases ε c₂ <;> norm_num
  have hsum :
      ∑ ε : Fin k → Bool,
        ((if flip ε c₁ then (1 : ℝ) else -1) * (if flip ε c₂ then (1 : ℝ) else -1)) =
      -(∑ ε : Fin k → Bool,
        ((if ε c₁ then (1 : ℝ) else -1) * (if ε c₂ then (1 : ℝ) else -1))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun ε _ => hneg ε)
  linarith

/-- Sum of `(ψ_ε(u) - ψ_ε(v))^2` over all sign assignments `ε` when `comp u ≠ comp v`. -/
private theorem sum_signedProj_sq_diff_comp {G : RegularMultigraph} (T : TreeMedianPlacement G)
    {u v : G.Vert} (hne : T.comp u ≠ T.comp v) :
    ∑ ε : Fin T.numComp → Bool, (T.signedProj ε u - T.signedProj ε v) ^ 2 =
      ((2 : ℝ) ^ T.numComp) * (T.phi u ^ 2 + T.phi v ^ 2) := by
  have hexp : ∀ ε : Fin T.numComp → Bool,
      (T.signedProj ε u - T.signedProj ε v) ^ 2 =
        (T.phi u ^ 2 + T.phi v ^ 2) -
        2 * T.phi u * T.phi v *
          ((if ε (T.comp u) then (1 : ℝ) else -1) * (if ε (T.comp v) then (1 : ℝ) else -1)) := by
    intro ε
    unfold TreeMedianPlacement.signedProj
    cases ε (T.comp u) <;> cases ε (T.comp v) <;> simp <;> ring
  simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_bool_sign_prod_zero hne, mul_zero, sub_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]

/-- **Tree-to-Scalar Poincare Bound (for a supplied `TreeMedianPlacement`)**:
If a regular multigraph `G` satisfies the scalar (`ℝ`) Poincare inequality with constant `γ ≥ 0`,
then for any supplied `T : TreeMedianPlacement G`,
`G.pairVariance T.d id ≤ (4 * γ) * G.edgeEnergy T.d id`.
(Existence of a `TreeMedianPlacement` for arbitrary finite metric trees and extension to finite
`ℓ₂` products or Hilbert spaces are not formalized in this module.) -/
theorem tree_poincare_le_four_scalar (G : RegularMultigraph) {γ : ℝ} (hγ : 0 ≤ γ)
    (hScalar : SatisfiesScalarPoincare G γ) (T : TreeMedianPlacement G) :
    G.pairVariance T.d id ≤ (4 * γ) * G.edgeEnergy T.d id := by
  -- Step 1: Every signed projection ψ_ε has edgeEnergy ≤ edgeEnergy T.d id.
  have hedge : ∀ ε : Fin T.numComp → Bool,
      G.edgeEnergy (fun a b => |a - b|) (T.signedProj ε) ≤ G.edgeEnergy T.d id := by
    intro ε
    unfold RegularMultigraph.edgeEnergy RegularMultigraph.edgeEnergyD
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum; intro u _
    apply Finset.sum_le_sum; intro v _
    apply mul_le_mul_of_nonneg_left _ (G.kernel_nonneg u v)
    have hlip := T.signedProj_lipschitz ε u v
    change |T.signedProj ε u - T.signedProj ε v| ^ 2 ≤ T.d u v ^ 2
    exact sq_le_sq' (by linarith [abs_nonneg (T.signedProj ε u - T.signedProj ε v), T.d_nonneg u v])
      hlip
  -- Step 2: Average the scalar Poincare inequality over all 2^numComp sign assignments ε.
  have havg :
      ∑ ε : Fin T.numComp → Bool,
        G.pairVariance (fun a b => |a - b|) (T.signedProj ε) ≤
      ((2 : ℝ) ^ T.numComp) * (γ * G.edgeEnergy T.d id) := by
    calc ∑ ε : Fin T.numComp → Bool, G.pairVariance (fun a b => |a - b|) (T.signedProj ε)
        ≤ ∑ ε : Fin T.numComp → Bool, (γ * G.edgeEnergy (fun a b => |a - b|) (T.signedProj ε)) :=
          Finset.sum_le_sum (fun ε _ => hScalar (T.signedProj ε))
      _ ≤ ∑ _ε : Fin T.numComp → Bool, (γ * G.edgeEnergy T.d id) :=
          Finset.sum_le_sum (fun ε _ => mul_le_mul_of_nonneg_left (hedge ε) hγ)
      _ = ((2 : ℝ) ^ T.numComp) * (γ * G.edgeEnergy T.d id) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  -- Step 3: Lower-bound the sum over ε of pairVariance(ψ_ε) by 2^numComp * (1/4) * pairVariance(T.d).
  have hNpos : (0 : ℝ) < (G.order : ℝ) := by exact_mod_cast G.order_pos
  have hpowPos : (0 : ℝ) < (2 : ℝ) ^ T.numComp := by positivity
  -- First, for every u, ∑_v 1_{comp u ≠ comp v} ≥ |V| / 2.
  have hdiff_card : ∀ u : G.Vert,
      (G.order : ℝ) ≤ 2 * ((Finset.univ.filter (fun v : G.Vert => T.comp u ≠ T.comp v)).card : ℝ) := by
    intro u
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset G.Vert)) (p := fun v => T.comp v = T.comp u)
    have hhalf := T.median_half (T.comp u)
    have hcard_eq : (Finset.univ.filter (fun v : G.Vert => T.comp u ≠ T.comp v)).card =
        (Finset.univ.filter (fun v : G.Vert => ¬ T.comp v = T.comp u)).card := by
      congr 1; ext v; simp [ne_comm]
    rw [hcard_eq]
    have hord : (Finset.univ : Finset G.Vert).card = G.order := rfl
    rw [hord] at hpart
    exact_mod_cast (show G.order ≤ 2 * (Finset.univ.filter (fun v : G.Vert => ¬ T.comp v = T.comp u)).card by omega)
  -- Second, sum of φ(u)^2 + φ(v)^2 over pairs with comp u ≠ comp v is at least |V| * ∑_u φ(u)^2.
  have hcross_lb :
      (G.order : ℝ) * ∑ u : G.Vert, T.phi u ^ 2 ≤
      ∑ u : G.Vert, ∑ v : G.Vert,
        if T.comp u ≠ T.comp v then (T.phi u ^ 2 + T.phi v ^ 2) else 0 := by
    have h1 : ∀ u : G.Vert,
        (G.order : ℝ) / 2 * T.phi u ^ 2 ≤
        ∑ v : G.Vert, if T.comp u ≠ T.comp v then T.phi u ^ 2 else 0 := by
      intro u
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hd := hdiff_card u
      nlinarith [sq_nonneg (T.phi u)]
    have h2 :
        ∑ u : G.Vert, ∑ v : G.Vert,
          (if T.comp u ≠ T.comp v then (T.phi u ^ 2 + T.phi v ^ 2) else 0) =
        2 * ∑ u : G.Vert, ∑ v : G.Vert,
          (if T.comp u ≠ T.comp v then T.phi u ^ 2 else 0) := by
      have hsplit : ∀ u : G.Vert,
          ∑ v : G.Vert, (if T.comp u ≠ T.comp v then (T.phi u ^ 2 + T.phi v ^ 2) else 0) =
          (∑ v : G.Vert, if T.comp u ≠ T.comp v then T.phi u ^ 2 else 0) +
          (∑ v : G.Vert, if T.comp u ≠ T.comp v then T.phi v ^ 2 else 0) := by
        intro u
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun v _ => by split_ifs <;> ring)
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hswap :
          (∑ u : G.Vert, ∑ v : G.Vert, if T.comp u ≠ T.comp v then T.phi v ^ 2 else 0) =
          (∑ u : G.Vert, ∑ v : G.Vert, if T.comp u ≠ T.comp v then T.phi u ^ 2 else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun u _ => by
          by_cases h : T.comp u ≠ T.comp v
          · have h' : T.comp v ≠ T.comp u := h.symm; simp [h, h']
          · have h' : ¬ T.comp v ≠ T.comp u := fun hc => h hc.symm; simp [h, h']))
      rw [hswap]; ring
    rw [h2]
    have hsum1 := Finset.sum_le_sum (fun u (_ : u ∈ Finset.univ) => h1 u)
    rw [← Finset.mul_sum] at hsum1
    linarith
  -- Third, pairVariance(T.d) ≤ 4 / |V| * ∑_u φ(u)^2.
  have hV_ub :
      ∑ u : G.Vert, ∑ v : G.Vert, (T.d u v) ^ 2 ≤
      4 * (G.order : ℝ) * ∑ u : G.Vert, T.phi u ^ 2 := by
    calc ∑ u : G.Vert, ∑ v : G.Vert, (T.d u v) ^ 2
        ≤ ∑ u : G.Vert, ∑ v : G.Vert, (2 * T.phi u ^ 2 + 2 * T.phi v ^ 2) := by
          apply Finset.sum_le_sum; intro u _
          apply Finset.sum_le_sum; intro v _
          have hd1 := T.d_le_sum u v
          have hd0 := T.d_nonneg u v
          have hsq : T.d u v ^ 2 ≤ (T.phi u + T.phi v) ^ 2 :=
            sq_le_sq' (by linarith [T.phi_nonneg u, T.phi_nonneg v]) hd1
          nlinarith [sq_nonneg (T.phi u - T.phi v)]
      _ = 4 * (G.order : ℝ) * ∑ u : G.Vert, T.phi u ^ 2 := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.mul_sum]
          have hord : ((Fintype.card G.Vert : ℕ) : ℝ) = (G.order : ℝ) := rfl
          rw [hord]; ring
  -- Fourth, compare the raw double sum of signedProj squares with hcross_lb.
  have hraw_lb :
      ((2 : ℝ) ^ T.numComp) * ((G.order : ℝ) * ∑ u : G.Vert, T.phi u ^ 2) ≤
      ∑ ε : Fin T.numComp → Bool,
        ∑ u : G.Vert, ∑ v : G.Vert, |T.signedProj ε u - T.signedProj ε v| ^ 2 := by
    have hswap :
        (∑ ε : Fin T.numComp → Bool,
          ∑ u : G.Vert, ∑ v : G.Vert, |T.signedProj ε u - T.signedProj ε v| ^ 2) =
        ∑ u : G.Vert, ∑ v : G.Vert,
          ∑ ε : Fin T.numComp → Bool, (T.signedProj ε u - T.signedProj ε v) ^ 2 := by
      simp_rw [sq_abs]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun u _ => Finset.sum_comm)
    rw [hswap]
    calc ((2 : ℝ) ^ T.numComp) * ((G.order : ℝ) * ∑ u : G.Vert, T.phi u ^ 2)
        ≤ ((2 : ℝ) ^ T.numComp) *
          (∑ u : G.Vert, ∑ v : G.Vert,
            if T.comp u ≠ T.comp v then (T.phi u ^ 2 + T.phi v ^ 2) else 0) :=
          mul_le_mul_of_nonneg_left hcross_lb hpowPos.le
      _ = ∑ u : G.Vert, ∑ v : G.Vert,
            if T.comp u ≠ T.comp v then
              ((2 : ℝ) ^ T.numComp) * (T.phi u ^ 2 + T.phi v ^ 2) else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun v _ => ?_)
          split_ifs <;> ring
      _ ≤ ∑ u : G.Vert, ∑ v : G.Vert,
            ∑ ε : Fin T.numComp → Bool, (T.signedProj ε u - T.signedProj ε v) ^ 2 := by
          apply Finset.sum_le_sum; intro u _
          apply Finset.sum_le_sum; intro v _
          split_ifs with hne
          · exact (sum_signedProj_sq_diff_comp T hne).ge
          · exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  -- Combine all steps.
  have hvar_lb :
      ((2 : ℝ) ^ T.numComp) * (G.pairVariance T.d id) ≤
      4 * ∑ ε : Fin T.numComp → Bool,
        G.pairVariance (fun a b => |a - b|) (T.signedProj ε) := by
    unfold RegularMultigraph.pairVariance RegularMultigraph.pairVarianceD
    rw [← Finset.mul_sum]
    have hinv : (0 : ℝ) ≤ 1 / ((G.order : ℝ) ^ 2) := by positivity
    calc ((2 : ℝ) ^ T.numComp) * (1 / (G.order : ℝ) ^ 2 * ∑ u, ∑ v, T.d u v ^ 2)
        = 1 / (G.order : ℝ) ^ 2 * (((2 : ℝ) ^ T.numComp) * ∑ u, ∑ v, T.d u v ^ 2) := by ring
      _ ≤ 1 / (G.order : ℝ) ^ 2 *
          (((2 : ℝ) ^ T.numComp) * (4 * (G.order : ℝ) * ∑ u, T.phi u ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ hinv
          exact mul_le_mul_of_nonneg_left hV_ub hpowPos.le
      _ = 4 * (1 / (G.order : ℝ) ^ 2 *
          (((2 : ℝ) ^ T.numComp) * ((G.order : ℝ) * ∑ u, T.phi u ^ 2))) := by ring
      _ ≤ 4 * (1 / (G.order : ℝ) ^ 2 *
          ∑ ε, ∑ u, ∑ v, |T.signedProj ε u - T.signedProj ε v| ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_left hraw_lb hinv
  have hfinal :
      ((2 : ℝ) ^ T.numComp) * G.pairVariance T.d id ≤
      ((2 : ℝ) ^ T.numComp) * ((4 * γ) * G.edgeEnergy T.d id) := by
    calc ((2 : ℝ) ^ T.numComp) * G.pairVariance T.d id
        ≤ 4 * ∑ ε, G.pairVariance (fun a b => |a - b|) (T.signedProj ε) := hvar_lb
      _ ≤ 4 * (((2 : ℝ) ^ T.numComp) * (γ * G.edgeEnergy T.d id)) :=
          mul_le_mul_of_nonneg_left havg (by norm_num)
      _ = ((2 : ℝ) ^ T.numComp) * ((4 * γ) * G.edgeEnergy T.d id) := by ring
  exact le_of_mul_le_mul_left hfinal hpowPos

/-! ## Section 4: Universal 4-Point `CAT(0)` Quadrilateral Obstruction -/

/-- A symmetric nonnegative table `D : V → V → ℝ` belongs to the 4-point `CAT(0)` quadrilateral
cone if `D u u = 0`, `D u v = D v u ≥ 0`, and `D a c + D b d ≤ D a b + D b c + D c d + D d a`
for all `a, b, c, d : V`. -/
def InQuadCone {V : Type*} (D : V → V → ℝ) : Prop :=
  (∀ u, D u u = 0) ∧
  (∀ u v, D u v = D v u) ∧
  (∀ u v, 0 ≤ D u v) ∧
  (∀ a b c d : V, D a c + D b d ≤ D a b + D b c + D c d + D d a)

/-- Every squared-distance table of a placement into a `HadamardSpaceData` lies in `InQuadCone`. -/
theorem hadamard_sq_inQuadCone {V : Type*} (X : HadamardSpaceData) (x : V → X.Carrier) :
    InQuadCone (fun u v => X.dist (x u) (x v) ^ 2) := by
  refine ⟨fun u => by simp [X.dist_self], fun u v => by dsimp only; rw [X.dist_symm],
    fun u v => sq_nonneg _, fun a b c d => X.quad_ineq (x a) (x b) (x c) (x d)⟩

/-- Every pseudometric `ρ` (WITHOUT squaring!) lies in the 4-point `CAT(0)` quadrilateral cone. -/
theorem pseudometric_inQuadCone {V : Type*} (ρ : V → V → ℝ)
    (hself : ∀ u, ρ u u = 0) (hsymm : ∀ u v, ρ u v = ρ v u)
    (hnonneg : ∀ u v, 0 ≤ ρ u v) (htri : ∀ u v w, ρ u w ≤ ρ u v + ρ v w) :
    InQuadCone ρ := by
  refine ⟨hself, hsymm, hnonneg, fun a b c d => ?_⟩
  have h1 := htri a b c
  have h2 := htri a d c
  have h3 := htri b a d
  have h4 := htri b c d
  rw [hsymm d c, hsymm a d] at h2
  rw [hsymm b a, hsymm a d] at h3
  linarith

/-- **Lower bound on 4-point quadrilateral-cone Poincare constants from any 1-Lipschitz pseudometric**:
For any regular multigraph `G`, any pseudometric `ρ` on `G.Vert` that is 1-Lipschitz on arcs
(`0 < G.arc u v → ρ u v ≤ 1`), and any `γ ≥ 0` satisfying
`∀ D, InQuadCone D → G.pairVarianceD D ≤ γ * G.edgeEnergyD D`,
we have `G.pairVarianceD ρ ≤ γ` (since `ρ ∈ InQuadCone` by `pseudometric_inQuadCone` and
`G.edgeEnergyD ρ ≤ 1`).
(Defining shortest-path graph distance `d_G` on connected graphs and proving `Ω(log n / log d)`
growth are not formalized here.) -/
theorem quad_poincare_ge_avg_graph_dist (G : RegularMultigraph) (ρ : G.Vert → G.Vert → ℝ)
    (hself : ∀ u, ρ u u = 0) (hsymm : ∀ u v, ρ u v = ρ v u)
    (hnonneg : ∀ u v, 0 ≤ ρ u v) (htri : ∀ u v w, ρ u w ≤ ρ u v + ρ v w)
    (hedge : ∀ u v, 0 < G.arc u v → ρ u v ≤ 1)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hQuad : ∀ D : G.Vert → G.Vert → ℝ, InQuadCone D →
      G.pairVarianceD D ≤ γ * G.edgeEnergyD D) :
    G.pairVarianceD ρ ≤ γ := by
  have hin : InQuadCone ρ := pseudometric_inQuadCone ρ hself hsymm hnonneg htri
  have hE : G.edgeEnergyD ρ ≤ 1 := by
    unfold RegularMultigraph.edgeEnergyD
    have hrow : ∀ u : G.Vert, ∑ v : G.Vert, G.kernel u v * ρ u v ≤ 1 := by
      intro u
      calc ∑ v : G.Vert, G.kernel u v * ρ u v
          ≤ ∑ v : G.Vert, G.kernel u v * 1 := by
            apply Finset.sum_le_sum; intro v _
            by_cases ha : 0 < G.arc u v
            · exact mul_le_mul_of_nonneg_left (hedge u v ha) (G.kernel_nonneg u v)
            · have ha0 : G.arc u v = 0 := Nat.eq_zero_of_not_pos ha
              unfold RegularMultigraph.kernel
              simp [ha0]
        _ = 1 := by simp [G.kernel_row_sum u]
    calc (1 / (G.order : ℝ)) * ∑ u : G.Vert, ∑ v : G.Vert, G.kernel u v * ρ u v
        ≤ (1 / (G.order : ℝ)) * ∑ _u : G.Vert, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun u _ => hrow u)) (by positivity)
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
          have hord : (G.order : ℝ) ≠ 0 := by exact_mod_cast G.order_pos.ne'
          change (1 / (G.order : ℝ)) * (G.order : ℝ) = 1
          field_simp [hord]
  calc G.pairVarianceD ρ
      ≤ γ * G.edgeEnergyD ρ := hQuad ρ hin
    _ ≤ γ * 1 := mul_le_mul_of_nonneg_left hE hγ
    _ = γ := mul_one γ

/-! ## Section 5: Finite-Seed Amplification (`[oaP]` Theorem `thm:loggraph`) -/

/-- **CAT(0) Barycenter Dispersion Bound**:
In every Hadamard space `X`, for every finite placement `x : V → X` with uniform Cartan
barycenter `b`, the mean squared distance to `b` is at most HALF the pair variance `V(x)`:
`v₀ = (1/n) ∑_i d(x_i, b)^2 ≤ (1/2) V(x)`. -/
theorem barycenter_variance_le_half_pairVariance (X : HadamardSpaceData)
    {V : Type} [Fintype V] [Nonempty V] (x : V → X.Carrier) :
    ∃ b : X.Carrier,
      2 * ((1 / (Fintype.card V : ℝ)) * ∑ i : V, X.dist (x i) b ^ 2) ≤
      (1 / ((Fintype.card V : ℝ) ^ 2)) * ∑ i : V, ∑ j : V, X.dist (x i) (x j) ^ 2 := by
  have hNpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hw_nonneg : ∀ _ : V, (0 : ℝ) ≤ 1 / (Fintype.card V : ℝ) := fun _ => by positivity
  have hw_sum : ∑ _ : V, (1 / (Fintype.card V : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hNpos.ne']
  obtain ⟨b, hb⟩ := X.barycenter_variance (fun _ => 1 / (Fintype.card V : ℝ)) x hw_nonneg hw_sum
  refine ⟨b, ?_⟩
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hb (x i))
  simp_rw [← Finset.mul_sum] at hsum
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hsymm : ∑ i : V, X.dist b (x i) ^ 2 = ∑ i : V, X.dist (x i) b ^ 2 :=
    Finset.sum_congr rfl (fun i _ => by rw [X.dist_symm])
  rw [hsymm] at hsum
  have hdiv := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 1 / (Fintype.card V : ℝ) by positivity)
  have hlhs :
      (1 / (Fintype.card V : ℝ)) *
        ((∑ i : V, X.dist (x i) b ^ 2) +
          (Fintype.card V : ℝ) * (1 / (Fintype.card V : ℝ) * ∑ i : V, X.dist (x i) b ^ 2)) =
      2 * ((1 / (Fintype.card V : ℝ)) * ∑ i : V, X.dist (x i) b ^ 2) := by
    field_simp [hNpos.ne']; ring
  have hrhs :
      (1 / (Fintype.card V : ℝ)) *
        (1 / (Fintype.card V : ℝ) * ∑ i : V, ∑ j : V, X.dist (x i) (x j) ^ 2) =
      (1 / ((Fintype.card V : ℝ) ^ 2)) * ∑ i : V, ∑ j : V, X.dist (x i) (x j) ^ 2 := by
    field_simp [hNpos.ne']
  linarith

/-- **One-step replacement-product Poincare recurrence** (exact numerical sharpening of `[oaP]`
Theorem `thm:loggraph`, `entropy.tex` lines 135–153):
If internal cloud variance obeys `v₀ ≤ (b / 2) * E_in`, the rounded outer Cesàro walk obeys
`V(z) ≤ ρ * E_R(z)` with `ρ = 24 + 96 * γ / t`, and `E_R(z) ≤ 3 * (2 * v₀ + E_match)` and
`V(x) ≤ 3 * (2 * v₀ + V(z))`, with `E_new = (E_in + E_match) / 2` and `b ≥ 1`, then:
`V(x) ≤ (438 + 1728 * γ / t) * b * E_new`. -/
theorem replacement_step_bound
    {b γ t v₀ E_in E_match E_R V_z V_x : ℝ}
    (hb : 1 ≤ b) (hγ : 0 ≤ γ) (ht : 0 < t)
    (_hEin : 0 ≤ E_in) (hEmatch : 0 ≤ E_match)
    (hv₀ : v₀ ≤ (b / 2) * E_in)
    (hER : E_R ≤ 3 * (2 * v₀ + E_match))
    (hVz : V_z ≤ (24 + 96 * γ / t) * E_R)
    (hVx : V_x ≤ 3 * (2 * v₀ + V_z)) :
    V_x ≤ (438 + 1728 * γ / t) * b * ((E_in + E_match) / 2) := by
  have hρ : 0 ≤ 24 + 96 * γ / t := by positivity
  have h2v₀ : 2 * v₀ ≤ b * E_in := by linarith
  have hcomb : b * E_in + E_match ≤ b * (E_in + E_match) := by nlinarith
  have hER' : E_R ≤ 3 * b * (E_in + E_match) := by linarith
  have hVz' : V_z ≤ (24 + 96 * γ / t) * (3 * b * (E_in + E_match)) :=
    hVz.trans (mul_le_mul_of_nonneg_left hER' hρ)
  have hEin_le : b * E_in ≤ b * (E_in + E_match) := by nlinarith
  calc V_x ≤ 3 * (2 * v₀ + V_z) := hVx
    _ ≤ 3 * (b * (E_in + E_match) + (24 + 96 * γ / t) * (3 * b * (E_in + E_match))) := by
        linarith
    _ = (438 + 1728 * γ / t) * b * ((E_in + E_match) / 2) := by ring

/-- **Fixed-point stability of the replacement-product recurrence**:
When `3456 * b ≤ t`, the recurrence `γ_{k+1} = (438 + 1728 * γ_k / t) * b` maps `[0, 876 * b]`
into `[0, 876 * b]`. -/
theorem replacement_fixed_point {b t γ : ℝ} (hb : 1 ≤ b) (ht : 0 < t)
    (hthresh : 3456 * b ≤ t) (hγ_le : γ ≤ 876 * b) :
    (438 + 1728 * γ / t) * b ≤ 876 * b := by
  have hfrac : 1728 * γ / t ≤ 438 := by
    rw [div_le_iff₀ ht]
    nlinarith
  nlinarith

/-- **NAMED PREMISE** packaging one replacement-product step on a class `C` with contraction
factor `(438 + 1728 * γ / t) * max 1 β`.
(In `[oaP]` Theorem `thm:loggraph`, such a step is constructed from a `d`-regular seed `H`
obeying `SatisfiesPoincare C H β`, an even Cesàro length `t ≥ 2`, and
`(2 * H.deg + 1) ^ t ≤ H.order / 2`; that graph construction is not formalized here.) -/
def ReplacementProductStep (C : Set HadamardSpaceData) (H : RegularMultigraph)
    (β : ℝ) (t : ℕ) : Prop :=
  ∀ (G : RegularMultigraph) (γ : ℝ),
    G.deg = 2 * H.deg → 0 ≤ γ → SatisfiesPoincare C G γ →
    ∃ G' : RegularMultigraph,
      G'.deg = 2 * H.deg ∧
      G'.order = H.order * G.order ∧
      SatisfiesPoincare C G' ((438 + 1728 * γ / (t : ℝ)) * max 1 β)

/-- **CONDITIONAL (on `ReplacementProductStep C H β t`) — Iterative Amplification to `ClassHasPorts C`**:
Given a regular multigraph `H` with `2 ≤ H.order`, a real parameter `β`, a positive natural `t`,
the threshold `3456 * max 1 β ≤ (t : ℝ)`, and the named premise
`hStep : ReplacementProductStep C H β t`, iterating from a 1-vertex `2 * H.deg`-regular loop
graph produces `2 * H.deg`-regular multigraphs of order `H.order ^ k` for all `k : ℕ` with
uniform Poincare constant `876 * max 1 β`, yielding `ClassHasPorts C`. -/
theorem single_seed_implies_hasPorts (C : Set HadamardSpaceData)
    (H : RegularMultigraph) (hord : 2 ≤ H.order)
    (β : ℝ) (t : ℕ) (ht_pos : 0 < t)
    (hthresh : 3456 * max 1 β ≤ (t : ℝ))
    (hStep : ReplacementProductStep C H β t) :
    ClassHasPorts C := by
  let b : ℝ := max 1 β
  have hb : 1 ≤ b := le_max_left 1 β
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  -- Base 1-vertex graph with 2 * H.deg self-loops: pairVariance = 0, so Poincare holds for any γ ≥ 0!
  let G0 : RegularMultigraph :=
    { Vert := Fin 1
      deg := 2 * H.deg
      deg_pos := Nat.mul_pos (by decide) H.deg_pos
      arc := fun _ _ => 2 * H.deg
      arc_symm := fun _ _ => rfl
      row_sum := fun _ => by simp }
  have hG0_poinc : SatisfiesPoincare C G0 (876 * b) := by
    intro X _ x
    have hV0 : G0.pairVariance X.dist x = 0 := by
      unfold RegularMultigraph.pairVariance RegularMultigraph.pairVarianceD
      simp [G0, X.dist_self]
    rw [hV0]
    exact mul_nonneg (by positivity) (G0.edgeEnergy_nonneg X.dist x)
  -- Inductive tower of 2*H.deg-regular graphs of order H.order ^ k and Poincare bound 876 * b.
  have htower : ∀ k : ℕ, ∃ G : RegularMultigraph,
      G.deg = 2 * H.deg ∧ G.order = H.order ^ k ∧ SatisfiesPoincare C G (876 * b) := by
    intro k
    induction k with
    | zero =>
      refine ⟨G0, rfl, ?_, hG0_poinc⟩
      change Fintype.card (Fin 1) = H.order ^ 0
      simp
    | succ k ih =>
      rcases ih with ⟨Gk, hdeg, hGk_ord, hGk_poinc⟩
      rcases hStep Gk (876 * b) hdeg (by positivity) hGk_poinc with
        ⟨Gnext, hdeg', hord', hpoinc'⟩
      refine ⟨Gnext, hdeg', ?_, ?_⟩
      · rw [hord', hGk_ord, pow_succ']
      · intro X hX x
        have hstep := hpoinc' X hX x
        have hfp : (438 + 1728 * (876 * b) / (t : ℝ)) * b ≤ 876 * b :=
          replacement_fixed_point hb htR hthresh le_rfl
        have hE : 0 ≤ Gnext.edgeEnergy X.dist x := Gnext.edgeEnergy_nonneg X.dist x
        exact hstep.trans (mul_le_mul_of_nonneg_right hfp hE)
  refine ⟨2 * H.deg, 876 * b, Nat.mul_pos (by decide) H.deg_pos, by positivity, fun M => ?_⟩
  rcases htower M with ⟨GM, hdeg, hGM_ord, hGM_poinc⟩
  refine ⟨GM, hdeg, ?_, hGM_poinc⟩
  rw [hGM_ord]
  calc M ≤ 2 ^ M := Nat.lt_two_pow_self.le
    _ ≤ H.order ^ M := Nat.pow_le_pow_left hord M

/-! ## Section 6: Concrete Finite Graph Certificates (Verified via `decide` & Exact Arithmetic) -/

/-- The 4-cycle `C_4` as a 2-regular symmetric multigraph on `Fin 4`. -/
def cycle4Graph : RegularMultigraph where
  Vert := Fin 4
  deg := 2
  deg_pos := by decide
  arc u v := if (u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val then 1 else 0
  arc_symm u v := by revert u v; decide
  row_sum u := by revert u; decide

/-- The 5-cycle `C_5` as a 2-regular symmetric multigraph on `Fin 5`. -/
def cycle5Graph : RegularMultigraph where
  Vert := Fin 5
  deg := 2
  deg_pos := by decide
  arc u v := if (u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val then 1 else 0
  arc_symm u v := by revert u v; decide
  row_sum u := by revert u; decide

/-- Adjacency predicate of the Petersen graph on `Fin 10`:
outer 5-cycle `0-1-2-3-4-0`, inner pentagram `5-7-9-6-8-5`, spokes `i - (i+5)`. -/
def petersenAdj (u v : Fin 10) : Bool :=
  let a := u.val
  let b := v.val
  (a < 5 && b < 5 && ((a + 1) % 5 == b || (b + 1) % 5 == a)) ||
  (5 ≤ a && 5 ≤ b && (((a - 5) + 2) % 5 == b - 5 || ((b - 5) + 2) % 5 == a - 5)) ||
  (a < 5 && b == a + 5) ||
  (b < 5 && a == b + 5)

/-- The Petersen graph as a 3-regular symmetric multigraph on `Fin 10`. -/
def petersenGraph : RegularMultigraph where
  Vert := Fin 10
  deg := 3
  deg_pos := by decide
  arc u v := if petersenAdj u v then 1 else 0
  arc_symm u v := by revert u v; decide
  row_sum u := by revert u; decide

/-- Exact dual upper bound on `C_4`: every table `D ∈ InQuadCone` on `Fin 4` satisfies
`cycle4Graph.pairVarianceD D ≤ 1 * cycle4Graph.edgeEnergyD D`. -/
theorem cycle4_quad_upper_bound (D : Fin 4 → Fin 4 → ℝ) (hD : InQuadCone D) :
    cycle4Graph.pairVarianceD D ≤ 1 * cycle4Graph.edgeEnergyD D := by
  rcases hD with ⟨hself, hsymm, _, hquad⟩
  have hq := hquad 0 1 2 3
  have hs01 := hsymm 1 0; have hs12 := hsymm 2 1; have hs23 := hsymm 3 2; have hs30 := hsymm 0 3
  have hs02 := hsymm 2 0; have hs13 := hsymm 3 1
  have h0 := hself 0; have h1 := hself 1; have h2 := hself 2; have h3 := hself 3
  unfold RegularMultigraph.pairVarianceD RegularMultigraph.edgeEnergyD
    RegularMultigraph.order RegularMultigraph.kernel
  change (1 / ((Fintype.card (Fin 4) : ℕ) : ℝ) ^ 2) * ∑ u : Fin 4, ∑ v : Fin 4, D u v ≤
    1 * ((1 / ((Fintype.card (Fin 4) : ℕ) : ℝ)) *
      ∑ u : Fin 4, ∑ v : Fin 4, ((cycle4Graph.arc u v : ℝ) / (cycle4Graph.deg : ℝ)) * D u v)
  rw [Fintype.card_fin]
  simp only [Fin.sum_univ_four, cycle4Graph]
  norm_num
  linarith

/-- Exact dual upper bound on `C_5`: every table `D ∈ InQuadCone` on `Fin 5` satisfies
`cycle5Graph.pairVarianceD D ≤ (8 / 5) * cycle5Graph.edgeEnergyD D` (matching
`cycle5QuadWitness_ratio` and certifying `γ_quad(C_5) = 8/5` in Lean). -/
theorem cycle5_quad_upper_bound (D : Fin 5 → Fin 5 → ℝ) (hD : InQuadCone D) :
    cycle5Graph.pairVarianceD D ≤ (8 / 5 : ℝ) * cycle5Graph.edgeEnergyD D := by
  rcases hD with ⟨hself, hsymm, _, hquad⟩
  have hq0 := hquad 0 1 2 4
  have hq1 := hquad 1 2 3 0
  have hq2 := hquad 2 3 4 1
  have hq3 := hquad 3 4 0 2
  have hq4 := hquad 4 0 1 3
  have hs10 := hsymm 1 0; have hs21 := hsymm 2 1; have hs32 := hsymm 3 2
  have hs43 := hsymm 4 3; have hs04 := hsymm 0 4
  have hs20 := hsymm 2 0; have hs31 := hsymm 3 1; have hs42 := hsymm 4 2
  have hs03 := hsymm 0 3; have hs14 := hsymm 1 4
  have h0 := hself 0; have h1 := hself 1; have h2 := hself 2; have h3 := hself 3; have h4 := hself 4
  unfold RegularMultigraph.pairVarianceD RegularMultigraph.edgeEnergyD
    RegularMultigraph.order RegularMultigraph.kernel
  change (1 / ((Fintype.card (Fin 5) : ℕ) : ℝ) ^ 2) * ∑ u : Fin 5, ∑ v : Fin 5, D u v ≤
    (8 / 5 : ℝ) * ((1 / ((Fintype.card (Fin 5) : ℕ) : ℝ)) *
      ∑ u : Fin 5, ∑ v : Fin 5, ((cycle5Graph.arc u v : ℝ) / (cycle5Graph.deg : ℝ)) * D u v)
  rw [Fintype.card_fin]
  simp only [Fin.sum_univ_five, cycle5Graph]
  norm_num
  linarith

/-- 4-point `CAT(0)` squared-distance witness table on `C_5`: `0` on diagonal, `1` on edges,
`3` on non-edges (certified in `InQuadCone` with `pairVarianceD = 8/5` and `edgeEnergyD = 1`). -/
def cycle5QuadWitnessNat (u v : Fin 5) : ℕ :=
  if u = v then 0
  else if cycle5Graph.arc u v = 1 then 1
  else 3

theorem cycle5QuadWitness_quad_nat :
    ∀ a b c d : Fin 5,
      cycle5QuadWitnessNat a c + cycle5QuadWitnessNat b d ≤
      cycle5QuadWitnessNat a b + cycle5QuadWitnessNat b c +
      cycle5QuadWitnessNat c d + cycle5QuadWitnessNat d a := by
  decide

theorem cycle5QuadWitness_inQuadCone :
    InQuadCone (fun u v : Fin 5 => (cycle5QuadWitnessNat u v : ℝ)) := by
  refine ⟨fun u => ?_, fun u v => ?_, fun u v => by positivity, fun a b c d => ?_⟩
  · have h : cycle5QuadWitnessNat u u = 0 := by revert u; decide
    simp [h]
  · have h : cycle5QuadWitnessNat u v = cycle5QuadWitnessNat v u := by revert u v; decide
    simp [h]
  · dsimp only
    exact_mod_cast cycle5QuadWitness_quad_nat a b c d

theorem cycle5QuadWitness_ratio :
    cycle5Graph.pairVarianceD (fun u v => (cycle5QuadWitnessNat u v : ℝ)) = (8 : ℝ) / 5 ∧
    cycle5Graph.edgeEnergyD (fun u v => (cycle5QuadWitnessNat u v : ℝ)) = 1 := by
  have hsumV : (∑ u : Fin 5, ∑ v : Fin 5, cycle5QuadWitnessNat u v) = 40 := by decide
  have hsumE : (∑ u : Fin 5, ∑ v : Fin 5, cycle5Graph.arc u v * cycle5QuadWitnessNat u v) = 10 := by
    decide
  constructor
  · unfold RegularMultigraph.pairVarianceD RegularMultigraph.order
    have hcast : (∑ u : Fin 5, ∑ v : Fin 5, (cycle5QuadWitnessNat u v : ℝ)) = 40 := by
      exact_mod_cast hsumV
    change (1 / ((Fintype.card (Fin 5) : ℕ) : ℝ) ^ 2) *
      ∑ u : Fin 5, ∑ v : Fin 5, (cycle5QuadWitnessNat u v : ℝ) = 8 / 5
    rw [hcast, Fintype.card_fin]
    norm_num
  · unfold RegularMultigraph.edgeEnergyD RegularMultigraph.order RegularMultigraph.kernel
    have hcast :
        (∑ u : Fin 5, ∑ v : Fin 5, (cycle5Graph.arc u v : ℝ) * (cycle5QuadWitnessNat u v : ℝ)) =
          10 := by
      exact_mod_cast hsumE
    have hrw :
        (∑ u : Fin 5, ∑ v : Fin 5,
          ((cycle5Graph.arc u v : ℝ) / (cycle5Graph.deg : ℝ)) * (cycle5QuadWitnessNat u v : ℝ)) =
        (∑ u : Fin 5, ∑ v : Fin 5,
          (cycle5Graph.arc u v : ℝ) * (cycle5QuadWitnessNat u v : ℝ)) * (cycle5Graph.deg : ℝ)⁻¹ := by
      have hterm : ∀ u v : Fin 5,
          ((cycle5Graph.arc u v : ℝ) / (cycle5Graph.deg : ℝ)) * (cycle5QuadWitnessNat u v : ℝ) =
          ((cycle5Graph.arc u v : ℝ) * (cycle5QuadWitnessNat u v : ℝ)) * (cycle5Graph.deg : ℝ)⁻¹ := by
        intro u v; ring
      simp_rw [hterm, ← Finset.sum_mul]
    change (1 / ((Fintype.card (Fin 5) : ℕ) : ℝ)) *
      (∑ u : Fin 5, ∑ v : Fin 5,
        ((cycle5Graph.arc u v : ℝ) / (cycle5Graph.deg : ℝ)) * (cycle5QuadWitnessNat u v : ℝ)) = 1
    rw [hrw, hcast, Fintype.card_fin]
    change (1 / (5 : ℝ)) * (10 * (2 : ℝ)⁻¹) = 1
    norm_num

/-- 4-point `CAT(0)` squared-distance witness table on the Petersen graph (`n = 10, d = 3`):
`0` on diagonal, `1` on edges, `3` on non-edges (certified in `InQuadCone` with
`pairVarianceD = 21/10` and `edgeEnergyD = 1`). -/
def petersenQuadWitnessNat (u v : Fin 10) : ℕ :=
  if u = v then 0
  else if petersenAdj u v then 1
  else 3

theorem petersenQuadWitness_quad_nat :
    ∀ a b c d : Fin 10,
      petersenQuadWitnessNat a c + petersenQuadWitnessNat b d ≤
      petersenQuadWitnessNat a b + petersenQuadWitnessNat b c +
      petersenQuadWitnessNat c d + petersenQuadWitnessNat d a := by
  decide

theorem petersenQuadWitness_inQuadCone :
    InQuadCone (fun u v : Fin 10 => (petersenQuadWitnessNat u v : ℝ)) := by
  refine ⟨fun u => ?_, fun u v => ?_, fun u v => by positivity, fun a b c d => ?_⟩
  · have h : petersenQuadWitnessNat u u = 0 := by revert u; decide
    simp [h]
  · have h : petersenQuadWitnessNat u v = petersenQuadWitnessNat v u := by revert u v; decide
    simp [h]
  · dsimp only
    exact_mod_cast petersenQuadWitness_quad_nat a b c d

theorem petersenQuadWitness_ratio :
    petersenGraph.pairVarianceD (fun u v => (petersenQuadWitnessNat u v : ℝ)) = (21 : ℝ) / 10 ∧
    petersenGraph.edgeEnergyD (fun u v => (petersenQuadWitnessNat u v : ℝ)) = 1 := by
  have hsumV : (∑ u : Fin 10, ∑ v : Fin 10, petersenQuadWitnessNat u v) = 210 := by decide
  have hsumE : (∑ u : Fin 10, ∑ v : Fin 10, petersenGraph.arc u v * petersenQuadWitnessNat u v) =
      30 := by decide
  constructor
  · unfold RegularMultigraph.pairVarianceD RegularMultigraph.order
    have hcast : (∑ u : Fin 10, ∑ v : Fin 10, (petersenQuadWitnessNat u v : ℝ)) = 210 := by
      exact_mod_cast hsumV
    change (1 / ((Fintype.card (Fin 10) : ℕ) : ℝ) ^ 2) *
      ∑ u : Fin 10, ∑ v : Fin 10, (petersenQuadWitnessNat u v : ℝ) = 21 / 10
    rw [hcast, Fintype.card_fin]
    norm_num
  · unfold RegularMultigraph.edgeEnergyD RegularMultigraph.order RegularMultigraph.kernel
    have hcast :
        (∑ u : Fin 10, ∑ v : Fin 10,
          (petersenGraph.arc u v : ℝ) * (petersenQuadWitnessNat u v : ℝ)) = 30 := by
      exact_mod_cast hsumE
    have hrw :
        (∑ u : Fin 10, ∑ v : Fin 10,
          ((petersenGraph.arc u v : ℝ) / (petersenGraph.deg : ℝ)) *
            (petersenQuadWitnessNat u v : ℝ)) =
        (∑ u : Fin 10, ∑ v : Fin 10,
          (petersenGraph.arc u v : ℝ) * (petersenQuadWitnessNat u v : ℝ)) *
            (petersenGraph.deg : ℝ)⁻¹ := by
      have hterm : ∀ u v : Fin 10,
          ((petersenGraph.arc u v : ℝ) / (petersenGraph.deg : ℝ)) *
            (petersenQuadWitnessNat u v : ℝ) =
          ((petersenGraph.arc u v : ℝ) * (petersenQuadWitnessNat u v : ℝ)) *
            (petersenGraph.deg : ℝ)⁻¹ := by
        intro u v; ring
      simp_rw [hterm, ← Finset.sum_mul]
    change (1 / ((Fintype.card (Fin 10) : ℕ) : ℝ)) *
      (∑ u : Fin 10, ∑ v : Fin 10,
        ((petersenGraph.arc u v : ℝ) / (petersenGraph.deg : ℝ)) *
          (petersenQuadWitnessNat u v : ℝ)) = 1
    rw [hrw, hcast, Fintype.card_fin]
    change (1 / (10 : ℝ)) * (30 * (3 : ℝ)⁻¹) = 1
    norm_num

/-- **Arithmetic lower bound for the replacement-product size inequality**:
if `1 ≤ d`, `3456 ≤ t`, and `(2 * d + 1) ^ t ≤ n / 2`, then `2 * 3 ^ 3456 ≤ n`. -/
theorem port_seed_order_lower_bound {d n t : ℕ} (hd : 1 ≤ d)
    (ht : 3456 ≤ t) (hfit : (2 * d + 1) ^ t ≤ n / 2) :
    2 * 3 ^ 3456 ≤ n := by
  have hbase : 3 ≤ 2 * d + 1 := by omega
  have hpos : 0 < 2 * d + 1 := by omega
  have h1 : 3 ^ 3456 ≤ (2 * d + 1) ^ 3456 := Nat.pow_le_pow_left hbase 3456
  have h2 : (2 * d + 1) ^ 3456 ≤ (2 * d + 1) ^ t := Nat.pow_le_pow_right hpos ht
  have h3 : 3 ^ 3456 ≤ n / 2 := (h1.trans h2).trans hfit
  exact (Nat.mul_le_mul_left 2 h3).trans (Nat.mul_div_le n 2)

end Unification.OpenAI94
