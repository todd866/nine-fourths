import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Topology.ContinuousMap.Compact
import Unification.Clocks
import Unification.BitFromIt.CouplingSpace

/-!
# Oscillators Coupled Through Their Own Field: Graph → Field → Back-Action Loop

Formal companion to *Bit from It: Proofs, Ideas, and Machine-Checked Mathematics*.

## Scope and Modelling Status

This module formalizes the ontology's mathematical model of an oscillator system as a closed
loop of three coupled parts:

1. **The graph (wiring / connectome):** `n` oscillating or spiking units connected by a
   weighted directed graph `W : Fin n → Fin n → ℝ` with conduction delays along edges drawn
   from a continuum `DelayWindow τ := Set.Icc (-τ) 0` (`τ > 0`, no common clock and no
   fixed integer-tick grid), embedded in a compact Hausdorff continuum `K` (such as a
   `d`-dimensional `SpatialPatch d a b` from `Unification.BitFromIt.CouplingSpace`) at unit
   locations `unitPos : Fin n → K` and wire/synapse locations `edgePos : Fin n → Fin n → K`.
2. **The field (ephaptic), by definition:** A continuous spatial profile `φ ∈ C(K, ℝ)`
   defined as the linear functional `generatedField G g emb : GraphActivity n →ₗ[ℝ] C(K, ℝ)`
   of somatic and synaptic currents weighted by a continuous spatial kernel `G : C(K × K, ℝ)`:
   `φ(y) = ∑ j, G(y, unitPos j) * I_soma(j) + ∑ j, ∑ k, G(y, edgePos j k) * W j k * I_edge(j, k)`.
   For fixed `(G, g, emb)`, the instantaneous image of `generatedField` is finite-dimensional
   of rank at most `n + n²`. Extending over continuous activity histories yields the
   spatiotemporal field-history map `generatedFieldHistory : GraphActivityHistory n τ →ₗ[ℝ]
   FieldHistoryState K τ`.
3. **Back-action and delays:** The field acts back on unit `i` at `unitPos i` through a
   response `F(φ(unitPos i), θ_i)`, adding to intrinsic frequency `ω_i` and direct synaptic
   drive:
   - instantaneous drive `S.drive i θ`;
   - conduction-delayed drive `S.delayedDrive i θ h` reading `EdgeDelayState n τ` at
     `S.graph.delay j k ∈ [-τ, 0]`;
   - field-history-coupled drive `S.historyDrive fieldLag i w` reading all three components
     of `WholeState n K τ = (Fin n → ℝ) × EdgeDelayState n τ × FieldHistoryState K τ`.

We do **not** claim empirically that biological brains satisfy these exact equations; this
module states and proves theorems inside the mathematical model defined above.

## Summary of Main Results (Exact Statements Proved)

1. **Theorem 1 (`T1_embedding_changes_field` — The embedding changes `φ`):** Field
   generation is the definition of `generatedField G g emb` (linear in `GraphActivity n`, and
   a function of `(g, act)` when `emb` is held fixed). For any separating kernel `G`, every
   wiring graph `g` admits two embeddings `emb₁ ≠ emb₂` and a graph activity `act` with
   unequal fields, so no function of `(graph, activity)` alone equals `generatedField G g emb`
   across all embeddings. The general witness `two_embeddings_different_fields` sets every
   edge current `act.2 = 0` (so weights and delays do not enter); a companion lemma
   `two_wire_embeddings_different_fields` moves only a wire on an active edge (`weight ≠ 0`)
   with nonzero edge current.
2. **Corollary 2 (`T2_corollary_field_couples_no_inEdges`):** A corollary of positivity and
   monotonicity: when `G ≥ 0`, `G(x_i, x_j) > 0`, `W ≥ 0`, `s ≥ 0` is non-constant with
   presynaptic edge currents, and `F(·, θ_i)` is strictly increasing on `[0, ∞)`, a unit `i`
   with no incoming graph edges (`HasNoInEdges`, so `graphOnlyDrive = ω_i`) still has
   `EffectivelyCoupled S j i` (two phase vectors differing only at `j` produce unequal
   instantaneous drives at `i`; this is instantaneous-drive sensitivity, not an ODE trajectory
   theorem). On `emptyWiringGraph` with `G > 0`, every distinct pair `(j, i)` is coupled.
3. **Theorem 3 (`T3_nonlinear_nonconstant_gain_three_body` — Genuine three-body drive):**
   - Under presynaptic currents, the linear field layer `θ ↦ S.field θ y` has
     `mixedSecondDiff = 0`; graph-only (`F = 0`) and any affine back-action
     `F(φ, θ_i) = α(θ_i) * φ + β(θ_i)` are star-pairwise (`IsStarPairwiseDrive i`:
     `∑ m, g m (θ i) (θ m)`) and have `mixedSecondDiff = 0`.
   - A quadratic term with **constant** gain `F(φ, θ_i) = α(θ_i) * φ + c * φ²` breaks only
     the star ansatz (`mixedSecondDiff ≠ 0`): we prove explicitly that it **is** all-pairs
     pairwise (`IsAllPairsDrive`, hence `mixedThirdDiff = 0`).
   - With nonlinear quadratic back-action and **nonconstant** gain `β(θ_i)` (`β c' ≠ β c`,
     instantiated by `F(φ, θ_i) = φ + (1 + (sin θ_i)²) * φ²`), the third-order mixed
     difference `mixedThirdDiff` vanishes identically on every all-pairs pairwise model
     (`∑ p, ∑ q, g p q (θ p) (θ q)`, and in particular every ordered all-pairs model
     `(∑_{j < k} g(θ_j, θ_k)) + ∑_j h(θ_i, θ_j)`), yet equals
     `2 * (β c' - β c) * C_ij * C_ik * (s a' - s a) * (s b' - s b) ≠ 0` for the loop.
   The `Unification.Clocks` closed-triangle phase-shift theorem is independent of `field` and
   `drive` and is placed in its own standalone section outside Theorem 3.
4. **Theorem 4 (`T4_drive_sensitivity_and_connectome_equivalence`):**
   - **Sensitivity of `delayedDrive` and `drive`:** Varying the spatial embedding `emb` alone,
     the back-action `F` alone, or the conduction delay function `graph.delay` alone (holding
     graph weights, embedding, kernel, and response fixed) changes `delayedDrive` (and for
     embedding and `F`, also instantaneous `drive`). Varying the field-history lag changes
     `historyDrive`.
   - **Inverse underdetermination for instantaneous `drive` (moving embedding, `synCurrent = 0`,
     linear `F`):** On any compact Hausdorff infinite `K` (and concretely on
     `SpatialPatch d a b` with `ephapticKernel d a b`), for any `n ≥ 2`, two systems with
     **strictly distinct connectomes** (`S₁.graph.weight ≠ S₂.graph.weight`, `0` edges vs
     `2(n - 1)` strictly positive edges) that also move the spatial embedding
     (`S₁.emb ≠ S₂.emb`) and set `synCurrent = 0` with nonzero linear `backAction`
     (`F(φ, θ_i) = φ`) — sharing identical kernel, `omega`, non-constant `somaCurrent`, and
     nonzero `synDrive` — yield the exact same instantaneous drive `S₁.drive = S₂.drive`.
     (Same embedding, and the same whole — e.g. arbitrary non-constant histories `h` or
     nonlinear `F` — are not shown.)
5. **Theorem 5 (`T5_history_state_and_continuum_delay_dimension`):**
   - **Finite-rank instantaneous field:** For any `(G, g, emb)`, the instantaneous image
     `LinearMap.range (generatedField G g emb) ⊆ C(K, ℝ)` is finite-dimensional with
     `Module.finrank ≤ n + n²`, and every `S.field θ` and `S.delayedField θ h` lies in this
     same `≤ (n + n²)`-dimensional spatial subspace.
   - **History state type property:** `WholeState n K τ`, `EdgeDelayState n τ`, and
     `FieldHistoryState K τ` are infinite-dimensional (`ℵ₀ < Module.rank`) as continuous
     function spaces over `DelayWindow τ` (`τ > 0`, `[Nonempty K]`).
   - **Activity-history dimension vs. continuum-delay operator family:**
     (a) **Activity-history dimension:** The generated spatiotemporal field-history image
     `LinearMap.range (generatedFieldHistory G g emb) ⊆ FieldHistoryState K τ` is not
     contained in any finite-dimensional subspace (`ℵ₀ < Module.rank`, for `n ≥ 1`, `G > 0`),
     inheriting its infinite dimension from continuous somatic activity histories in
     `GraphActivityHistory n τ` (pointwise in time; `generatedFieldHistory` does not read
     `graph.delay`);
     (b) **Delay-operator family:** As the conduction delay `d ∈ DelayWindow τ` on an active
     edge ranges over the continuum `[-τ, 0]`, both the delayed-drive operator family
     `d ↦ (fun h => (S.withEdgeDelay j₀ k₀ d).delayedDrive i θ₀ h)` in
     `EdgeDelayState n τ → ℝ` and the delayed-field operator family
     `d ↦ (fun h => (S.withEdgeDelay j₀ k₀ d).delayedField θ₀ h)` in
     `EdgeDelayState n τ → C(K, ℝ)` are linearly independent over `DelayWindow τ` and hence
     not contained in any finite-dimensional subspace (while each spatial `delayedField` still
     lies in the rank-`≤ n + n²` image);
     (c) **Field-lag operator family:** Likewise, as the field-history lag `d ∈ DelayWindow τ`
     varies, the family `d ↦ (fun w => S.historyDrive (fun _ => d) i w)` in
     `WholeState n K τ → ℝ` is linearly independent and not contained in any
     finite-dimensional subspace.
   - Finite-grid and clocked-lag-stack non-factorization corollaries are stated explicitly as
     properties of the continuous history state spaces.

## What Remains Open

Existence, uniqueness, and regularity of global solutions to the coupled delay-differential /
integro-differential PDE system, fractal/attractor dimensions inside `WholeState n K τ`, and
empirical identification of `G`, `s`, and `F` in biological neural tissue are outside the
scope of this module.
-/

namespace Unification.BitFromIt.FieldOscillators

open Filter Finset MeasureTheory Set
open scoped Topology BigOperators
open Unification.BitFromIt.CouplingSpace
open Unification.Clocks

universe u

/-! ## Section 1: The Closed-Loop Model (Graph, Embedding, Field, Back-Action, Delays) -/

/-- The wiring diagram (connectome) of `n` units with directed synaptic weights and
conduction delays drawn from the continuum `DelayWindow τ = [-τ, 0]`, with no common
clock and no integer-tick grid. -/
structure WiringGraph (n : ℕ) (τ : ℝ) where
  /-- Directed synaptic weight from pre-synaptic unit `j` to post-synaptic unit `i`. -/
  weight : Fin n → Fin n → ℝ
  /-- Conduction delay along directed edge `j → i`, drawn from the continuum `[-τ, 0]`. -/
  delay : Fin n → Fin n → DelayWindow τ

/-- Directed edge relation: unit `j` has a nonzero synaptic weight onto unit `i`. -/
def HasEdge {n : ℕ} {τ : ℝ} (g : WiringGraph n τ) (j i : Fin n) : Prop :=
  g.weight j i ≠ 0

/-- Unit `i` has no incoming synaptic edges in `g`. -/
def HasNoInEdges {n : ℕ} {τ : ℝ} (g : WiringGraph n τ) (i : Fin n) : Prop :=
  ∀ j : Fin n, g.weight j i = 0

/-- There is a directed path of length `≥ 1` from `j` to `i` in the wiring graph `g`. -/
def HasDirectedPath {n : ℕ} {τ : ℝ} (g : WiringGraph n τ) (j i : Fin n) : Prop :=
  Relation.TransGen (HasEdge g) j i

/-- A unit with no incoming edges has no incoming directed graph path of length `≥ 1` from
any unit `j`. -/
theorem no_directedPath_of_hasNoInEdges {n : ℕ} {τ : ℝ} {g : WiringGraph n τ} {i : Fin n}
    (hno : HasNoInEdges g i) (j : Fin n) :
    ¬ HasDirectedPath g j i := by
  intro hpath
  cases hpath with
  | single h => exact h (hno j)
  | tail _ h => exact h (hno _)

/-- The empty (zero-edge) wiring graph on `n` units with zero conduction delay `0 ∈ [-τ, 0]`. -/
def emptyWiringGraph (n : ℕ) {τ : ℝ} (hτ : 0 < τ) : WiringGraph n τ where
  weight _ _ := 0
  delay _ _ := ⟨0, Set.right_mem_Icc.mpr (by linarith)⟩

/-- Spatial embedding of `n` units and their directed wires/synapses into a continuum `K`. -/
structure SpatialEmbedding (n : ℕ) (K : Type*) where
  /-- Spatial position `x_i ∈ K` of unit `i`. -/
  unitPos : Fin n → K
  /-- Effective spatial source position in `K` of synaptic current along edge `j → k`. -/
  edgePos : Fin n → Fin n → K

/-- Instantaneous current activity on the graph: somatic currents `Fin n → ℝ` at the units
and synaptic/wire currents `Fin n → Fin n → ℝ` along directed edges. -/
abbrev GraphActivity (n : ℕ) : Type := (Fin n → ℝ) × (Fin n → Fin n → ℝ)

/-- Continuous spatial slice `y ↦ G(y, z)` of a continuous ephaptic kernel `G : C(K × K, ℝ)`
for a source located at `z ∈ K`. -/
def kernelSlice {K : Type*} [TopologicalSpace K] (G : C(K × K, ℝ)) (z : K) : C(K, ℝ) :=
  ⟨fun y => G (y, z), G.continuous.comp (continuous_id.prodMk continuous_const)⟩

/-- **Definition of the ephaptic field generated by the graph:** linear functional mapping
graph activity `(I_soma, I_edge) : GraphActivity n` to a continuous spatial field
`φ ∈ C(K, ℝ)` determined by the kernel `G`, wiring graph `g`, and spatial embedding `emb`:
`φ(y) = ∑ j, G(y, unitPos j) * I_soma(j) + ∑ j, ∑ k, G(y, edgePos j k) * W j k * I_edge(j, k)`. -/
def generatedField {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (G : C(K × K, ℝ)) (g : WiringGraph n τ) (emb : SpatialEmbedding n K) :
    GraphActivity n →ₗ[ℝ] C(K, ℝ) where
  toFun act :=
    (∑ j : Fin n, act.1 j • kernelSlice G (emb.unitPos j)) +
    (∑ j : Fin n, ∑ k : Fin n, (g.weight j k * act.2 j k) • kernelSlice G (emb.edgePos j k))
  map_add' act₁ act₂ := by
    ext y
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ContinuousMap.coe_add,
      ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, kernelSlice, ContinuousMap.coe_mk]
    simp only [add_mul, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c act := by
    ext y
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, ContinuousMap.coe_add, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
      Finset.sum_apply, kernelSlice, ContinuousMap.coe_mk]
    simp only [mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      ring
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring

/-- Pointwise evaluation formula for `generatedField G g emb act` at `y ∈ K`. -/
theorem generatedField_apply {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (G : C(K × K, ℝ)) (g : WiringGraph n τ) (emb : SpatialEmbedding n K)
    (act : GraphActivity n) (y : K) :
    generatedField G g emb act y =
      (∑ j : Fin n, G (y, emb.unitPos j) * act.1 j) +
      (∑ j : Fin n, ∑ k : Fin n, G (y, emb.edgePos j k) * (g.weight j k * act.2 j k)) := by
  simp only [generatedField, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_add,
    ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, kernelSlice, ContinuousMap.coe_mk]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- Explicit regularized distance-decaying ephaptic kernel on a `d`-dimensional spatial
patch `SpatialPatch d a b`: `G(y, z) = 1 / (1 + ∑ r, (y_r - z_r)²)`. -/
noncomputable def ephapticKernel (d : ℕ) (a b : Fin d → ℝ) :
    C(SpatialPatch d a b × SpatialPatch d a b, ℝ) where
  toFun p := 1 / (1 + ∑ r : Fin d, (p.1.1 r - p.2.1 r) ^ 2)
  continuous_toFun := by
    have hsum_cont : ∀ s : Finset (Fin d),
        Continuous fun p : SpatialPatch d a b × SpatialPatch d a b =>
          ∑ r ∈ s, (p.1.1 r - p.2.1 r) ^ 2 := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons r s hrs ih =>
        have hr : Continuous fun p : SpatialPatch d a b × SpatialPatch d a b =>
            (p.1.1 r - p.2.1 r) ^ 2 := by
          have h1 : Continuous fun p : SpatialPatch d a b × SpatialPatch d a b => p.1.1 r :=
            (continuous_apply r).comp (continuous_subtype_val.comp continuous_fst)
          have h2 : Continuous fun p : SpatialPatch d a b × SpatialPatch d a b => p.2.1 r :=
            (continuous_apply r).comp (continuous_subtype_val.comp continuous_snd)
          exact (h1.sub h2).pow 2
        have hEq : (fun p : SpatialPatch d a b × SpatialPatch d a b =>
            ∑ x ∈ Finset.cons r s hrs, (p.1.1 x - p.2.1 x) ^ 2) =
            (fun p => (p.1.1 r - p.2.1 r) ^ 2 + ∑ x ∈ s, (p.1.1 x - p.2.1 x) ^ 2) := by
          funext p
          exact Finset.sum_cons hrs
        rw [hEq]
        exact hr.add ih
    refine continuous_const.div (continuous_const.add (hsum_cont Finset.univ)) (fun p => ?_)
    show (1 : ℝ) + ∑ r : Fin d, (p.1.1 r - p.2.1 r) ^ 2 ≠ 0
    have hnn : 0 ≤ ∑ r : Fin d, (p.1.1 r - p.2.1 r) ^ 2 :=
      Finset.sum_nonneg fun r _ => sq_nonneg _
    exact ne_of_gt (by linarith)

/-- `ephapticKernel d a b` is strictly positive everywhere on `SpatialPatch d a b`. -/
theorem ephapticKernel_pos {d : ℕ} {a b : Fin d → ℝ}
    (y z : SpatialPatch d a b) :
    0 < ephapticKernel d a b (y, z) := by
  change 0 < 1 / (1 + ∑ r : Fin d, (y.1 r - z.1 r) ^ 2)
  have hnn : 0 ≤ ∑ r : Fin d, (y.1 r - z.1 r) ^ 2 :=
    Finset.sum_nonneg fun r _ => sq_nonneg _
  positivity

/-- On the diagonal `y = z`, `ephapticKernel d a b (y, y) = 1`. -/
theorem ephapticKernel_self {d : ℕ} {a b : Fin d → ℝ} (y : SpatialPatch d a b) :
    ephapticKernel d a b (y, y) = 1 := by
  change 1 / (1 + ∑ r : Fin d, (y.1 r - y.1 r) ^ 2) = 1
  simp

/-- `ephapticKernel d a b` is symmetric in its two arguments. -/
theorem ephapticKernel_symm {d : ℕ} {a b : Fin d → ℝ} (y z : SpatialPatch d a b) :
    ephapticKernel d a b (y, z) = ephapticKernel d a b (z, y) := by
  change 1 / (1 + ∑ r : Fin d, (y.1 r - z.1 r) ^ 2) =
    1 / (1 + ∑ r : Fin d, (z.1 r - y.1 r) ^ 2)
  congr 2
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

/-- Off the diagonal (`y ≠ z`), `ephapticKernel d a b (y, z) < 1`. -/
theorem ephapticKernel_lt_one_of_ne {d : ℕ} {a b : Fin d → ℝ}
    {y z : SpatialPatch d a b} (hne : y ≠ z) :
    ephapticKernel d a b (y, z) < 1 := by
  change 1 / (1 + ∑ r : Fin d, (y.1 r - z.1 r) ^ 2) < 1
  have hex : ∃ r : Fin d, y.1 r ≠ z.1 r := by
    by_contra hall
    push Not at hall
    exact hne (Subtype.ext (funext hall))
  rcases hex with ⟨r₀, hr₀⟩
  have hsq_pos : 0 < (y.1 r₀ - z.1 r₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hr₀)
  have hsum_pos : 0 < ∑ r : Fin d, (y.1 r - z.1 r) ^ 2 :=
    Finset.sum_pos' (fun r _ => sq_nonneg _) ⟨r₀, Finset.mem_univ r₀, hsq_pos⟩
  rw [div_lt_one (by linarith)]
  linarith

/-- `ephapticKernel d a b` separates any two distinct locations `p ≠ q`. -/
theorem ephapticKernel_separates {d : ℕ} {a b : Fin d → ℝ}
    {p q : SpatialPatch d a b} (hne : p ≠ q) :
    ephapticKernel d a b (p, p) ≠ ephapticKernel d a b (p, q) := by
  rw [ephapticKernel_self]
  exact ne_of_gt (ephapticKernel_lt_one_of_ne hne)

/-- On any normal T2 space `K` with infinitely many points (in particular any compact
Hausdorff continuum `K` with `Infinite K`), Urysohn's lemma produces two distinct points
`p ≠ q` and a strictly positive, symmetric, constant-diagonal continuous kernel
`G : C(K × K, ℝ)` (`G(y, z) = 2 - (ψ y - ψ z)²`) with `G(p, q) < G(p, p)`. -/
theorem exists_positive_separating_kernel {K : Type*} [TopologicalSpace K]
    [T2Space K] [NormalSpace K] [Infinite K] :
    ∃ (p q : K) (G : C(K × K, ℝ)),
      p ≠ q ∧ (∀ y z : K, 0 < G (y, z)) ∧
      (∀ y z : K, G (y, z) = G (z, y)) ∧
      (∀ y z : K, G (y, y) = G (z, z)) ∧
      G (p, q) < G (p, p) := by
  obtain ⟨q⟩ := (inferInstance : Nonempty K)
  obtain ⟨p, ψ, hpq, hψ0, hψ1, hψp, hψq⟩ := exists_bump_off_finset ({q} : Finset K)
  have hne : p ≠ q := by
    intro h
    exact hpq (by simp [h])
  have hψq0 : ψ q = 0 := hψq q (by simp)
  let G : C(K × K, ℝ) :=
    ⟨fun x => 2 - (ψ x.1 - ψ x.2) ^ 2,
     continuous_const.sub (((ψ.continuous.comp continuous_fst).sub
       (ψ.continuous.comp continuous_snd)).pow 2)⟩
  refine ⟨p, q, G, hne, ?_, ?_, ?_, ?_⟩
  · intro y z
    change 0 < 2 - (ψ y - ψ z) ^ 2
    have hlo : -1 ≤ ψ y - ψ z := by linarith [hψ0 y, hψ1 z]
    have hhi : ψ y - ψ z ≤ 1 := by linarith [hψ1 y, hψ0 z]
    have hsq : (ψ y - ψ z) ^ 2 ≤ 1 := by nlinarith
    linarith
  · intro y z
    change 2 - (ψ y - ψ z) ^ 2 = 2 - (ψ z - ψ y) ^ 2
    ring
  · intro y z
    change 2 - (ψ y - ψ y) ^ 2 = 2 - (ψ z - ψ z) ^ 2
    ring
  · change 2 - (ψ p - ψ q) ^ 2 < 2 - (ψ p - ψ p) ^ 2
    rw [hψp, hψq0]
    norm_num

/-- Continuum conduction-delay history space along every directed edge `j → i` over
`DelayWindow τ = [-τ, 0]`. -/
abbrev EdgeDelayState (n : ℕ) (τ : ℝ) : Type :=
  Fin n → Fin n → C(DelayWindow τ, ℝ)

/-- Spatiotemporal ephaptic field and its delay history on `K × [-τ, 0]`. -/
abbrev FieldHistoryState (K : Type*) [TopologicalSpace K] (τ : ℝ) : Type _ :=
  C(K × DelayWindow τ, ℝ)

/-- **Full state space of the closed-loop graph + ephaptic field system:**
1. `Fin n → ℝ`: instantaneous unit phases `θ_i`;
2. `EdgeDelayState n τ`: continuum conduction-delay histories along all directed edges;
3. `FieldHistoryState K τ`: continuous spatiotemporal ephaptic field history on
   `K × [-τ, 0]`. -/
abbrev WholeState (n : ℕ) (K : Type*) [TopologicalSpace K] (τ : ℝ) : Type _ :=
  (Fin n → ℝ) × EdgeDelayState n τ × FieldHistoryState K τ

/-- Continuous graph activity histories over `DelayWindow τ = [-τ, 0]`: unit somatic current
histories `Fin n → C(DelayWindow τ, ℝ)` and directed edge current histories
`Fin n → Fin n → C(DelayWindow τ, ℝ)`. -/
abbrev GraphActivityHistory (n : ℕ) (τ : ℝ) : Type :=
  (Fin n → C(DelayWindow τ, ℝ)) × (Fin n → Fin n → C(DelayWindow τ, ℝ))

/-- Separable spatiotemporal product `(y, t) ↦ f y * g t` in `FieldHistoryState K τ`. -/
def spaceTimeProd {K : Type*} [TopologicalSpace K] {τ : ℝ}
    (f : C(K, ℝ)) (g : C(DelayWindow τ, ℝ)) : FieldHistoryState K τ :=
  ⟨fun p => f p.1 * g p.2,
   (f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)⟩

/-- **Generated spatiotemporal field history:** linear functional mapping continuous graph
activity histories over `DelayWindow τ` into `FieldHistoryState K τ = C(K × DelayWindow τ, ℝ)`:
`Φ(y, t) = ∑ j, G(y, unitPos j) * I_soma(j, t) + ∑ j, ∑ k, G(y, edgePos j k) * W j k * I_edge(j, k, t)`. -/
def generatedFieldHistory {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (G : C(K × K, ℝ)) (g : WiringGraph n τ) (emb : SpatialEmbedding n K) :
    GraphActivityHistory n τ →ₗ[ℝ] FieldHistoryState K τ where
  toFun actH :=
    (∑ j : Fin n, spaceTimeProd (kernelSlice G (emb.unitPos j)) (actH.1 j)) +
    (∑ j : Fin n, ∑ k : Fin n,
      (g.weight j k) • spaceTimeProd (kernelSlice G (emb.edgePos j k)) (actH.2 j k))
  map_add' actH₁ actH₂ := by
    ext p
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ContinuousMap.coe_add,
      ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, spaceTimeProd, kernelSlice, ContinuousMap.coe_mk]
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c actH := by
    ext p
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, ContinuousMap.coe_add, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
      Finset.sum_apply, spaceTimeProd, kernelSlice, ContinuousMap.coe_mk]
    simp only [mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      ring
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring

/-- Pointwise evaluation formula for `generatedFieldHistory G g emb actH` at `(y, t)`. -/
theorem generatedFieldHistory_apply {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (G : C(K × K, ℝ)) (g : WiringGraph n τ) (emb : SpatialEmbedding n K)
    (actH : GraphActivityHistory n τ) (y : K) (t : DelayWindow τ) :
    generatedFieldHistory G g emb actH (y, t) =
      (∑ j : Fin n, G (y, emb.unitPos j) * actH.1 j t) +
      (∑ j : Fin n, ∑ k : Fin n, G (y, emb.edgePos j k) * (g.weight j k * actH.2 j k t)) := by
  simp only [generatedFieldHistory, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_add,
    ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, spaceTimeProd, kernelSlice, ContinuousMap.coe_mk]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **Closed-loop oscillator-graph-field system** (the mathematical model of unclocked units
coupled both along an embedded directed graph and through the ephaptic field defined by
`generatedField`). -/
structure FieldOscillatorSystem (n : ℕ) (τ : ℝ) (K : Type*) [TopologicalSpace K] where
  /-- The underlying connectome (directed weights and continuum conduction delays). -/
  graph : WiringGraph n τ
  /-- Spatial embedding of units and wires into the compact continuum `K`. -/
  emb : SpatialEmbedding n K
  /-- Continuous ephaptic propagation kernel `G : C(K × K, ℝ)`. -/
  kernel : C(K × K, ℝ)
  /-- Intrinsic drive / frequency `ω_i` of each unit `i`. -/
  omega : Fin n → ℝ
  /-- Somatic current `s(θ_j)` produced by unit `j`. -/
  somaCurrent : ℝ → ℝ
  /-- Synaptic current `s_syn(θ_j, θ_k)` along directed edge `j → k`. -/
  synCurrent : ℝ → ℝ → ℝ
  /-- Direct synaptic coupling `c_syn(θ_i, θ_j)` along directed edge `j → i`. -/
  synDrive : ℝ → ℝ → ℝ
  /-- Nonlinear ephaptic back-action `F(φ(x_i), θ_i)` acting on unit `i`. -/
  backAction : ℝ → ℝ → ℝ

/-- Instantaneous graph activity `(I_soma, I_edge)` determined by phases `θ : Fin n → ℝ`. -/
def FieldOscillatorSystem.activity {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (S : FieldOscillatorSystem n τ K) (θ : Fin n → ℝ) : GraphActivity n :=
  (fun j => S.somaCurrent (θ j), fun j k => S.synCurrent (θ j) (θ k))

/-- Instantaneous ephaptic field `φ_θ ∈ C(K, ℝ)` generated by the embedded graph at phase
configuration `θ`. -/
def FieldOscillatorSystem.field {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (S : FieldOscillatorSystem n τ K) (θ : Fin n → ℝ) : C(K, ℝ) :=
  generatedField S.kernel S.graph S.emb (S.activity θ)

/-- Graph-only drive on unit `i` (dropping the ephaptic field and its back-action):
`ω_i + ∑ j, W j i * synDrive(θ_i, θ_j)`. -/
def FieldOscillatorSystem.graphOnlyDrive {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (S : FieldOscillatorSystem n τ K) (i : Fin n) (θ : Fin n → ℝ) : ℝ :=
  S.omega i + ∑ j : Fin n, S.graph.weight j i * S.synDrive (θ i) (θ j)

/-- Full closed-loop instantaneous drive on unit `i` (`graphOnlyDrive + F(φ_θ(x_i), θ_i)`). -/
def FieldOscillatorSystem.drive {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (S : FieldOscillatorSystem n τ K) (i : Fin n) (θ : Fin n → ℝ) : ℝ :=
  S.graphOnlyDrive i θ + S.backAction (S.field θ (S.emb.unitPos i)) (θ i)

/-- Delayed graph activity reading each directed edge's conduction-delay history `h j k`
at the continuum lag `S.graph.delay j k ∈ [-τ, 0]`. -/
def FieldOscillatorSystem.delayedActivity {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (S : FieldOscillatorSystem n τ K) (θ : Fin n → ℝ) (h : EdgeDelayState n τ) :
    GraphActivity n :=
  (fun j => S.somaCurrent (θ j), fun j k => S.synCurrent (h j k (S.graph.delay j k)) (θ k))

/-- Delayed ephaptic field generated by somatic currents and continuum-delayed edge
currents. -/
def FieldOscillatorSystem.delayedField {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (S : FieldOscillatorSystem n τ K) (θ : Fin n → ℝ) (h : EdgeDelayState n τ) : C(K, ℝ) :=
  generatedField S.kernel S.graph S.emb (S.delayedActivity θ h)

/-- Full closed-loop drive with continuum edge conduction delays evaluated on
`EdgeDelayState n τ`. Reads `S.graph.delay` both in the direct delayed synaptic sum and in
the delayed ephaptic field `S.delayedField`. -/
def FieldOscillatorSystem.delayedDrive {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (S : FieldOscillatorSystem n τ K) (i : Fin n) (θ : Fin n → ℝ) (h : EdgeDelayState n τ) :
    ℝ :=
  S.omega i +
  (∑ j : Fin n, S.graph.weight j i * S.synDrive (θ i) (h j i (S.graph.delay j i))) +
  S.backAction (S.delayedField θ h (S.emb.unitPos i)) (θ i)

/-- Full closed-loop drive reading all three components of `WholeState n K τ = (θ, h, Φ)`:
conduction-delayed direct synaptic drive reading `h j i (S.graph.delay j i)` plus nonlinear
back-action evaluated on the spatiotemporal field history `Φ : FieldHistoryState K τ` at
`(S.emb.unitPos i, fieldLag i)`. -/
def FieldOscillatorSystem.historyDrive {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (S : FieldOscillatorSystem n τ K) (fieldLag : Fin n → DelayWindow τ)
    (i : Fin n) (w : WholeState n K τ) : ℝ :=
  S.omega i +
  (∑ j : Fin n, S.graph.weight j i * S.synDrive (w.1 i) (w.2.1 j i (S.graph.delay j i))) +
  S.backAction (w.2.2 (S.emb.unitPos i, fieldLag i)) (w.1 i)

/-- Replace only the conduction delay along directed edge `j₀ → k₀` by `d : DelayWindow τ`,
preserving every graph weight, embedding, kernel, current, and back-action identically. -/
def FieldOscillatorSystem.withEdgeDelay {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (S : FieldOscillatorSystem n τ K) (j₀ k₀ : Fin n) (d : DelayWindow τ) :
    FieldOscillatorSystem n τ K :=
  { S with
    graph :=
      { weight := S.graph.weight
        delay := fun j k => if j = j₀ ∧ k = k₀ then d else S.graph.delay j k } }

/-- Constant edge-delay history carrying the instantaneous pre-synaptic phase `θ j` across
all lags in `[-τ, 0]`. -/
def constEdgeHistory {n : ℕ} {τ : ℝ} (θ : Fin n → ℝ) : EdgeDelayState n τ :=
  fun j _ => ContinuousMap.const (DelayWindow τ) (θ j)

/-- Constant-in-time field history carrying a spatial field `φ : C(K, ℝ)` across `[-τ, 0]`. -/
def constFieldHistory {K : Type*} [TopologicalSpace K] {τ : ℝ} (φ : C(K, ℝ)) :
    FieldHistoryState K τ :=
  ⟨fun p => φ p.1, φ.continuous.comp continuous_fst⟩

/-- On constant edge-delay histories, `delayedDrive` agrees identically with `drive`. -/
theorem delayedDrive_constEdgeHistory {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (S : FieldOscillatorSystem n τ K) (i : Fin n) (θ : Fin n → ℝ) :
    S.delayedDrive i θ (constEdgeHistory θ) = S.drive i θ := rfl

/-- On constant-in-time field history `constFieldHistory (S.delayedField θ h)`,
`historyDrive` agrees identically with `delayedDrive`. -/
theorem historyDrive_constFieldHistory {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (S : FieldOscillatorSystem n τ K) (fieldLag : Fin n → DelayWindow τ)
    (i : Fin n) (θ : Fin n → ℝ) (h : EdgeDelayState n τ) :
    S.historyDrive fieldLag i (θ, h, constFieldHistory (S.delayedField θ h)) =
      S.delayedDrive i θ h := rfl

/-! ## Section 2: Theorem 1 — The Embedding Changes the Generated Field `φ` -/

/-- **Two embeddings of the same graph, with the same activity, give different fields
(zero-edge-current witness):** For any `n ≥ 1`, any wiring graph `g`, and any continuous
kernel `G : C(K × K, ℝ)` separating two points `p, q ∈ K` (`∃ y, G (y, p) ≠ G (y, q)`),
there exist two spatial embeddings `emb₁ ≠ emb₂` and a graph activity `act` with zero edge
currents (`act.2 = 0`, so graph weights and delays do not enter this witness) such that
`generatedField G g emb₁ act ≠ generatedField G g emb₂ act`. -/
theorem two_embeddings_different_fields {n : ℕ} (hn : 1 ≤ n) {τ : ℝ}
    {K : Type*} [TopologicalSpace K]
    (G : C(K × K, ℝ)) (g : WiringGraph n τ) {p q : K}
    (hsep : ∃ y : K, G (y, p) ≠ G (y, q)) :
    ∃ (emb₁ emb₂ : SpatialEmbedding n K) (act : GraphActivity n),
      emb₁ ≠ emb₂ ∧ act.2 = (fun _ _ => 0) ∧
      generatedField G g emb₁ act ≠ generatedField G g emb₂ act := by
  rcases hsep with ⟨y, hy⟩
  let i0 : Fin n := ⟨0, hn⟩
  let emb₁ : SpatialEmbedding n K := ⟨fun _ => p, fun _ _ => p⟩
  let emb₂ : SpatialEmbedding n K := ⟨fun j => if j = i0 then q else p, fun _ _ => p⟩
  let act : GraphActivity n := (fun j => if j = i0 then (1 : ℝ) else 0, fun _ _ => 0)
  have hemb : emb₁ ≠ emb₂ := by
    intro h
    have hpq : p = q := by
      have h0 := congrFun (congrArg SpatialEmbedding.unitPos h) i0
      simpa [emb₁, emb₂] using h0
    exact hy (by rw [hpq])
  refine ⟨emb₁, emb₂, act, hemb, rfl, ?_⟩
  intro hfield
  have hval := congrArg (fun f : C(K, ℝ) => f y) hfield
  rw [generatedField_apply, generatedField_apply] at hval
  have h1 : (∑ j : Fin n, G (y, emb₁.unitPos j) * act.1 j) = G (y, p) := by
    rw [Finset.sum_eq_single i0]
    · simp [emb₁, act]
    · intro j _ hj; simp [act, hj]
    · intro hni; exact absurd (Finset.mem_univ i0) hni
  have h2 : (∑ j : Fin n, G (y, emb₂.unitPos j) * act.1 j) = G (y, q) := by
    rw [Finset.sum_eq_single i0]
    · simp [emb₂, act]
    · intro j _ hj; simp [act, hj]
    · intro hni; exact absurd (Finset.mem_univ i0) hni
  simp only [act, mul_zero, Finset.sum_const_zero, add_zero] at hval
  rw [h1, h2] at hval
  exact hy hval

/-- Companion nonzero-edge-current witness: even with identical unit (soma) positions, moving
a single active wire/synapse `j₀ → k₀` (`g.weight j₀ k₀ ≠ 0`) in `K` changes the ephaptic
field. -/
theorem two_wire_embeddings_different_fields {n : ℕ} {τ : ℝ}
    {K : Type*} [TopologicalSpace K]
    (G : C(K × K, ℝ)) (g : WiringGraph n τ) {j₀ k₀ : Fin n} (hw : g.weight j₀ k₀ ≠ 0)
    {p q : K} (hsep : ∃ y : K, G (y, p) ≠ G (y, q)) :
    ∃ (emb₁ emb₂ : SpatialEmbedding n K) (act : GraphActivity n),
      emb₁.unitPos = emb₂.unitPos ∧
      generatedField G g emb₁ act ≠ generatedField G g emb₂ act := by
  classical
  rcases hsep with ⟨y, hy⟩
  let emb₁ : SpatialEmbedding n K := ⟨fun _ => p, fun _ _ => p⟩
  let emb₂ : SpatialEmbedding n K :=
    ⟨fun _ => p, fun j k => if j = j₀ ∧ k = k₀ then q else p⟩
  let act : GraphActivity n :=
    (fun _ => 0, fun j k => if j = j₀ ∧ k = k₀ then (1 : ℝ) else 0)
  refine ⟨emb₁, emb₂, act, rfl, ?_⟩
  intro hfield
  have hval := congrArg (fun f : C(K, ℝ) => f y) hfield
  rw [generatedField_apply, generatedField_apply] at hval
  have he1 :
      (∑ j : Fin n, ∑ k : Fin n, G (y, emb₁.edgePos j k) * (g.weight j k * act.2 j k)) =
        G (y, p) * g.weight j₀ k₀ := by
    rw [Finset.sum_eq_single j₀]
    · rw [Finset.sum_eq_single k₀]
      · simp [emb₁, act]
      · intro k _ hk; simp [act, hk]
      · intro hnk; exact absurd (Finset.mem_univ k₀) hnk
    · intro j _ hj
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [act, hj]
    · intro hnj; exact absurd (Finset.mem_univ j₀) hnj
  have he2 :
      (∑ j : Fin n, ∑ k : Fin n, G (y, emb₂.edgePos j k) * (g.weight j k * act.2 j k)) =
        G (y, q) * g.weight j₀ k₀ := by
    rw [Finset.sum_eq_single j₀]
    · rw [Finset.sum_eq_single k₀]
      · simp [emb₂, act]
      · intro k _ hk; simp [act, hk]
      · intro hnk; exact absurd (Finset.mem_univ k₀) hnk
    · intro j _ hj
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [act, hj]
    · intro hnj; exact absurd (Finset.mem_univ j₀) hnj
  simp only [act, mul_zero, Finset.sum_const_zero, zero_add] at hval
  rw [he1, he2] at hval
  exact hy (mul_right_cancel₀ hw hval)

/-- **The wiring diagram alone does not determine `φ` across embeddings:** Given `n ≥ 1`,
`τ > 0`, and any kernel `G` separating two points in `K`, no function `Φ` of
`(graph, activity)` alone can equal `generatedField G g emb act` across all embeddings `emb`
(proved via the zero-edge-current witness `two_embeddings_different_fields`; with `emb` held
fixed, `generatedField G g emb` is by definition a function of `(g, act)`). -/
theorem wiring_alone_does_not_determine_field {n : ℕ} (hn : 1 ≤ n) {τ : ℝ} (hτ : 0 < τ)
    {K : Type*} [TopologicalSpace K]
    (G : C(K × K, ℝ)) {p q : K} (hsep : ∃ y : K, G (y, p) ≠ G (y, q)) :
    ¬ ∃ Φ : WiringGraph n τ → GraphActivity n → C(K, ℝ),
      ∀ (emb : SpatialEmbedding n K) (g : WiringGraph n τ) (act : GraphActivity n),
        Φ g act = generatedField G g emb act := by
  rintro ⟨Φ, hΦ⟩
  let g := emptyWiringGraph n hτ
  obtain ⟨emb₁, emb₂, act, _, _, hne⟩ := two_embeddings_different_fields hn G g hsep
  exact hne ((hΦ emb₁ g act).symm.trans (hΦ emb₂ g act))

/-- **Theorem 1 (`T1_embedding_changes_field` — The embedding changes `φ`):**
Field generation (`generatedField G g emb : GraphActivity n →ₗ[ℝ] C(K, ℝ)`) is a definition
(linear in `GraphActivity n` by construction, and a function of `(g, act)` when `emb` is
fixed). What this theorem proves is **embedding-dependence**:
1. On any compact Hausdorff continuum `K` with `Infinite K` and any `n ≥ 1`, `τ > 0`, there
   exists a strictly positive continuous kernel `G : C(K × K, ℝ)` such that for every wiring
   graph `g`, two embeddings `emb₁ ≠ emb₂` with identical zero-edge-current activity
   (`act.2 = 0`, so graph weights and delays do not enter) produce strictly different fields,
   and hence no function of `(graph, activity)` alone determines `φ` across all embeddings.
2. On any nondegenerate `d`-dimensional spatial patch `SpatialPatch d a b` (`1 ≤ d`,
   `∀ i, a i < b i`), this holds for the explicit distance-decaying kernel
   `ephapticKernel d a b`. -/
theorem T1_embedding_changes_field {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {τ : ℝ} (hτ : 0 < τ) {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (K : Type*) [TopologicalSpace K] [CompactSpace K] [T2Space K] [Infinite K] :
    (∃ G : C(K × K, ℝ),
      (∀ y z, 0 < G (y, z)) ∧
      (∀ g : WiringGraph n τ,
        ∃ (emb₁ emb₂ : SpatialEmbedding n K) (act : GraphActivity n),
          emb₁ ≠ emb₂ ∧ act.2 = (fun _ _ => 0) ∧
          generatedField G g emb₁ act ≠ generatedField G g emb₂ act) ∧
      ¬ ∃ Φ : WiringGraph n τ → GraphActivity n → C(K, ℝ),
        ∀ (emb : SpatialEmbedding n K) (g : WiringGraph n τ) (act : GraphActivity n),
          Φ g act = generatedField G g emb act) ∧
    ((∀ g : WiringGraph n τ,
        ∃ (emb₁ emb₂ : SpatialEmbedding n (SpatialPatch d a b)) (act : GraphActivity n),
          emb₁ ≠ emb₂ ∧ act.2 = (fun _ _ => 0) ∧
          generatedField (ephapticKernel d a b) g emb₁ act ≠
            generatedField (ephapticKernel d a b) g emb₂ act) ∧
      ¬ ∃ Φ : WiringGraph n τ → GraphActivity n → C(SpatialPatch d a b, ℝ),
        ∀ (emb : SpatialEmbedding n (SpatialPatch d a b)) (g : WiringGraph n τ)
          (act : GraphActivity n),
          Φ g act = generatedField (ephapticKernel d a b) g emb act) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨p, q, G, _, hpos, _, _, hlt⟩ := exists_positive_separating_kernel (K := K)
    have hsep : G (p, p) ≠ G (p, q) := ne_of_gt hlt
    exact ⟨G, hpos,
      fun g => two_embeddings_different_fields hn G g ⟨p, hsep⟩,
      wiring_alone_does_not_determine_field hn hτ G ⟨p, hsep⟩⟩
  · have : Infinite (SpatialPatch d a b) := infinite_spatialPatch hd hab
    obtain ⟨p, q, hpq⟩ := exists_pair_ne (SpatialPatch d a b)
    have hsep : ∃ y : SpatialPatch d a b,
        ephapticKernel d a b (y, p) ≠ ephapticKernel d a b (y, q) :=
      ⟨p, ephapticKernel_separates hpq⟩
    exact ⟨fun g => two_embeddings_different_fields hn (ephapticKernel d a b) g hsep,
      wiring_alone_does_not_determine_field hn hτ (ephapticKernel d a b) hsep⟩

/-! ## Section 3: Corollary (T2) — Positive Kernel and Strictly Monotone `F` Change Drive With No In-Edges -/

/-- Instantaneous drive sensitivity from unit `j` to unit `i` in `S`: changing only the
coordinate `θ j` changes the instantaneous closed-loop drive `S.drive i` (this is an
instantaneous-drive property, not a statement about ODE solution trajectories). -/
def EffectivelyCoupled {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (S : FieldOscillatorSystem n τ K) (j i : Fin n) : Prop :=
  ∃ (θ : Fin n → ℝ) (θ_j' : ℝ), S.drive i θ ≠ S.drive i (Function.update θ j θ_j')

/-- Instantaneous graph-only drive sensitivity from unit `j` to unit `i` (dropping the
ephaptic field). -/
def GraphOnlyCoupled {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (S : FieldOscillatorSystem n τ K) (j i : Fin n) : Prop :=
  ∃ (θ : Fin n → ℝ) (θ_j' : ℝ),
    S.graphOnlyDrive i θ ≠ S.graphOnlyDrive i (Function.update θ j θ_j')

/-- Without the field, a unit with no incoming graph edges experiences only its intrinsic
drive `ω_i` and has zero graph-only drive sensitivity from every unit `j`. -/
theorem graphOnlyDrive_eq_omega_of_hasNoInEdges {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (S : FieldOscillatorSystem n τ K) {i : Fin n} (hno : HasNoInEdges S.graph i) :
    (∀ θ : Fin n → ℝ, S.graphOnlyDrive i θ = S.omega i) ∧
    (∀ j : Fin n, ¬ GraphOnlyCoupled S j i) := by
  have hdrv : ∀ θ : Fin n → ℝ, S.graphOnlyDrive i θ = S.omega i := by
    intro θ
    simp [FieldOscillatorSystem.graphOnlyDrive, hno _]
  refine ⟨hdrv, fun j h => ?_⟩
  rcases h with ⟨θ, θ_j', hne⟩
  rw [hdrv θ, hdrv (Function.update θ j θ_j')] at hne
  exact hne rfl

/-- Effective field weight from unit `m`'s activity onto unit `i`'s location `unitPos i`
(combining `m`'s somatic source at `unitPos m` and all outgoing synaptic wires `m → r`
at `edgePos m r`, for presynaptic `synCurrent θ_pre _ = somaCurrent θ_pre`). -/
def effFieldWeight {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (S : FieldOscillatorSystem n τ K) (i m : Fin n) : ℝ :=
  S.kernel (S.emb.unitPos i, S.emb.unitPos m) +
  ∑ r : Fin n, S.kernel (S.emb.unitPos i, S.emb.edgePos m r) * S.graph.weight m r

/-- When synaptic currents are presynaptic (`synCurrent θ_pre _ = somaCurrent θ_pre`), the
ephaptic field read at unit `i`'s location expands as a weighted sum over units `m` with
coefficients `effFieldWeight S i m`. -/
theorem field_at_unit_eq_sum_effFieldWeight {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (S : FieldOscillatorSystem n τ K)
    (hpre : S.synCurrent = fun θ_pre _ => S.somaCurrent θ_pre)
    (i : Fin n) (θ : Fin n → ℝ) :
    S.field θ (S.emb.unitPos i) =
      ∑ m : Fin n, effFieldWeight S i m * S.somaCurrent (θ m) := by
  rw [FieldOscillatorSystem.field, generatedField_apply]
  simp only [FieldOscillatorSystem.activity, hpre, effFieldWeight, add_mul, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

/-- **Positivity + monotonicity corollary:** Suppose unit `i` has no in-edges
(`HasNoInEdges S.graph i`), unit `j ≠ i` satisfies `0 < G(x_i, x_j)`, `G ≥ 0`, `W ≥ 0`,
synaptic currents are presynaptic (`synCurrent θ_pre _ = s θ_pre`), `s ≥ 0` takes two
distinct values `s a < s b`, and `F(·, θ_i)` is strictly increasing on `[0, ∞)`. Then `i`
has no incoming directed graph path and no graph-only drive sensitivity from `j`, yet
`EffectivelyCoupled S j i` holds (two phase vectors differing only at `j` give unequal
instantaneous drives at `i`). -/
theorem field_drives_unit_with_no_inEdges {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (S : FieldOscillatorSystem n τ K) {j i : Fin n} (hji : j ≠ i)
    (hno : HasNoInEdges S.graph i)
    (hW : ∀ u v : Fin n, 0 ≤ S.graph.weight u v)
    (hG_nn : ∀ y z : K, 0 ≤ S.kernel (y, z))
    (hreach : 0 < S.kernel (S.emb.unitPos i, S.emb.unitPos j))
    (hpre : S.synCurrent = fun θ_pre _ => S.somaCurrent θ_pre)
    (hs_nn : ∀ x : ℝ, 0 ≤ S.somaCurrent x)
    {a b : ℝ} (hs_lt : S.somaCurrent a < S.somaCurrent b)
    (hF_mono : ∀ u v θ_i : ℝ, 0 ≤ u → u < v → S.backAction u θ_i < S.backAction v θ_i) :
    ¬ HasDirectedPath S.graph j i ∧
    ¬ GraphOnlyCoupled S j i ∧
    EffectivelyCoupled S j i := by
  refine ⟨no_directedPath_of_hasNoInEdges hno j,
    (graphOnlyDrive_eq_omega_of_hasNoInEdges S hno).2 j, ?_⟩
  let θ : Fin n → ℝ := fun _ => a
  let θ' : Fin n → ℝ := Function.update θ j b
  refine ⟨θ, b, ?_⟩
  change S.drive i θ ≠ S.drive i θ'
  have hgo1 : S.graphOnlyDrive i θ = S.omega i :=
    (graphOnlyDrive_eq_omega_of_hasNoInEdges S hno).1 θ
  have hgo2 : S.graphOnlyDrive i θ' = S.omega i :=
    (graphOnlyDrive_eq_omega_of_hasNoInEdges S hno).1 θ'
  have hθ'i : θ' i = θ i := by
    simp [θ', Function.update_of_ne (Ne.symm hji)]
  have heff_nn : ∀ m : Fin n, 0 ≤ effFieldWeight S i m := by
    intro m
    unfold effFieldWeight
    exact add_nonneg (hG_nn _ _)
      (Finset.sum_nonneg fun r _ => mul_nonneg (hG_nn _ _) (hW m r))
  have heff_pos : 0 < effFieldWeight S i j := by
    unfold effFieldWeight
    have hsum_nn : 0 ≤ ∑ r : Fin n, S.kernel (S.emb.unitPos i, S.emb.edgePos j r) * S.graph.weight j r :=
      Finset.sum_nonneg fun r _ => mul_nonneg (hG_nn _ _) (hW j r)
    linarith
  have hφ_nn : 0 ≤ S.field θ (S.emb.unitPos i) := by
    rw [field_at_unit_eq_sum_effFieldWeight S hpre i θ]
    exact Finset.sum_nonneg fun m _ => mul_nonneg (heff_nn m) (hs_nn _)
  have hφ_lt : S.field θ (S.emb.unitPos i) < S.field θ' (S.emb.unitPos i) := by
    rw [field_at_unit_eq_sum_effFieldWeight S hpre i θ,
      field_at_unit_eq_sum_effFieldWeight S hpre i θ']
    refine Finset.sum_lt_sum (fun m _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
    · by_cases hmj : m = j
      · subst hmj
        simp only [θ, θ', Function.update_self]
        exact mul_le_mul_of_nonneg_left hs_lt.le (heff_nn m)
      · simp [θ', Function.update_of_ne hmj]
    · simp only [θ, θ', Function.update_self]
      exact mul_lt_mul_of_pos_left hs_lt heff_pos
  have hF_lt := hF_mono _ _ (θ i) hφ_nn hφ_lt
  simp only [FieldOscillatorSystem.drive, hgo1, hgo2, hθ'i]
  exact ne_of_lt (by linarith)

/-- Concrete zero-edge witness system on `emptyWiringGraph n hτ` with strictly positive
kernel `G > 0`, `s(θ) = (Real.sin θ)²`, and strictly increasing `F(φ, θ) = φ + φ²`. -/
noncomputable def sparseGraphDenseFieldSystem (n : ℕ) {τ : ℝ} (hτ : 0 < τ)
    {K : Type*} [TopologicalSpace K]
    (emb : SpatialEmbedding n K) (G : C(K × K, ℝ)) : FieldOscillatorSystem n τ K where
  graph := emptyWiringGraph n hτ
  emb := emb
  kernel := G
  omega := fun _ => 0
  somaCurrent := fun x => (Real.sin x) ^ 2
  synCurrent := fun x _ => (Real.sin x) ^ 2
  synDrive := fun x y => Real.sin (y - x)
  backAction := fun φ _ => φ + φ ^ 2

/-- **Corollary (T2 — `T2_corollary_field_couples_no_inEdges`):**
A direct corollary of kernel positivity and back-action monotonicity:
1. For any `FieldOscillatorSystem` with nonnegative weights, nonnegative kernel, presynaptic
   synaptic currents, nonnegative non-constant `somaCurrent`, and strictly monotone
   `backAction` on `[0, ∞)`, a unit `i` with `HasNoInEdges` has no incoming graph path and
   no `GraphOnlyCoupled` sensitivity from `j ≠ i`, yet satisfies `EffectivelyCoupled S j i`
   whenever `0 < G(x_i, x_j)`.
2. Specializing to `emptyWiringGraph` with `G > 0` (`sparseGraphDenseFieldSystem`), every
   distinct pair `(j, i)` is `EffectivelyCoupled` despite zero graph edges. -/
theorem T2_corollary_field_couples_no_inEdges (n : ℕ) {τ : ℝ} (hτ : 0 < τ)
    {K : Type*} [TopologicalSpace K] :
    (∀ (S : FieldOscillatorSystem n τ K) (j i : Fin n),
      j ≠ i →
      HasNoInEdges S.graph i →
      (∀ u v, 0 ≤ S.graph.weight u v) →
      (∀ y z, 0 ≤ S.kernel (y, z)) →
      0 < S.kernel (S.emb.unitPos i, S.emb.unitPos j) →
      S.synCurrent = (fun θ_pre _ => S.somaCurrent θ_pre) →
      (∀ x, 0 ≤ S.somaCurrent x) →
      (∃ a b, S.somaCurrent a < S.somaCurrent b) →
      (∀ u v θ_i, 0 ≤ u → u < v → S.backAction u θ_i < S.backAction v θ_i) →
      ¬ HasDirectedPath S.graph j i ∧ ¬ GraphOnlyCoupled S j i ∧ EffectivelyCoupled S j i) ∧
    (∀ (emb : SpatialEmbedding n K) (G : C(K × K, ℝ)),
      (∀ y z, 0 < G (y, z)) →
      let S := sparseGraphDenseFieldSystem n hτ emb G
      (∀ j i : Fin n, ¬ HasEdge S.graph j i) ∧
      (∀ j i : Fin n, ¬ HasDirectedPath S.graph j i) ∧
      (∀ j i : Fin n, ¬ GraphOnlyCoupled S j i) ∧
      (∀ j i : Fin n, j ≠ i → EffectivelyCoupled S j i)) := by
  refine ⟨?_, ?_⟩
  · intro S j i hji hno hW hG_nn hreach hpre hs_nn ⟨a, b, hs_lt⟩ hF_mono
    exact field_drives_unit_with_no_inEdges S hji hno hW hG_nn hreach hpre hs_nn hs_lt hF_mono
  · intro emb G hGpos
    dsimp only
    let S := sparseGraphDenseFieldSystem n hτ emb G
    have hno : ∀ i, HasNoInEdges S.graph i := fun _ _ => rfl
    refine ⟨fun j i h => h rfl,
      fun j i => no_directedPath_of_hasNoInEdges (hno i) j,
      fun j i => (graphOnlyDrive_eq_omega_of_hasNoInEdges S (hno i)).2 j,
      fun j i hji => ?_⟩
    have hs_lt : S.somaCurrent 0 < S.somaCurrent (Real.pi / 2) := by
      simp [S, sparseGraphDenseFieldSystem, Real.sin_zero, Real.sin_pi_div_two]
    exact (field_drives_unit_with_no_inEdges S hji (hno i)
      (fun _ _ => le_rfl)
      (fun y z => (hGpos y z).le)
      (hGpos _ _)
      rfl
      (fun x => sq_nonneg _)
      hs_lt
      (fun u v _ hu huv => by
        change u + u ^ 2 < v + v ^ 2
        nlinarith)).2.2

/-! ## Section 4: Theorem 3 — Genuine Three-Body Drive (Nonconstant Gain `β(θ_i)`) -/

/-- A drive function `D : (Fin n → ℝ) → ℝ` on unit `i` is **star-pairwise** if it can be
written as a sum `∑ m : Fin n, g m (θ i) (θ m)` of pairwise functions involving `θ i`. -/
def IsStarPairwiseDrive {n : ℕ} (i : Fin n) (D : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ g : Fin n → ℝ → ℝ → ℝ, ∀ θ : Fin n → ℝ, D θ = ∑ m : Fin n, g m (θ i) (θ m)

/-- A drive function `D : (Fin n → ℝ) → ℝ` is **all-pairs pairwise** if it can be written as
a sum `∑ p : Fin n, ∑ q : Fin n, g p q (θ p) (θ q)` of arbitrary bivariate functions of pairs
of coordinates (including arbitrary `j–k` terms not involving `θ i`). -/
def IsAllPairsDrive {n : ℕ} (D : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ g : Fin n → Fin n → ℝ → ℝ → ℝ,
    ∀ θ : Fin n → ℝ, D θ = ∑ p : Fin n, ∑ q : Fin n, g p q (θ p) (θ q)

/-- Ordered all-pairs form `∑_{j < k} g(θ_j, θ_k) + ∑_j h(θ_i, θ_j)` for a drive on unit `i`. -/
def IsAllPairsOrderedDrive {n : ℕ} (i : Fin n) (D : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ (g : Fin n → Fin n → ℝ → ℝ → ℝ) (h : Fin n → ℝ → ℝ → ℝ),
    ∀ θ : Fin n → ℝ,
      D θ = (∑ p : Fin n, ∑ q ∈ Finset.Ioi p, g p q (θ p) (θ q)) +
        ∑ j : Fin n, h j (θ i) (θ j)

/-- Every star-pairwise drive is an all-pairs drive. -/
theorem isAllPairsDrive_of_isStarPairwiseDrive {n : ℕ} {i : Fin n} {D : (Fin n → ℝ) → ℝ}
    (h : IsStarPairwiseDrive i D) : IsAllPairsDrive D := by
  classical
  rcases h with ⟨g, hg⟩
  refine ⟨fun p q x y => if p = i then g q x y else 0, fun θ => ?_⟩
  rw [hg θ]
  have hsum :
      (∑ p : Fin n, ∑ q : Fin n, if p = i then g q (θ p) (θ q) else 0) =
        ∑ p : Fin n, if p = i then ∑ q : Fin n, g q (θ p) (θ q) else 0 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p = i <;> simp [hp]
  rw [hsum]
  simp

/-- Every ordered all-pairs drive `(∑_{j < k} g(θ_j, θ_k)) + ∑_j h(θ_i, θ_j)` is an
all-pairs drive `∑ p, ∑ q, G p q (θ p) (θ q)`. -/
theorem isAllPairsDrive_of_isAllPairsOrderedDrive {n : ℕ} {i : Fin n} {D : (Fin n → ℝ) → ℝ}
    (h : IsAllPairsOrderedDrive i D) : IsAllPairsDrive D := by
  classical
  rcases h with ⟨g, hstar, hD⟩
  refine ⟨fun p q x y => (if p < q then g p q x y else 0) + (if p = i then hstar q x y else 0),
    fun θ => ?_⟩
  rw [hD θ]
  have hsplit :
      (∑ p : Fin n, ∑ q : Fin n,
          ((if p < q then g p q (θ p) (θ q) else 0) +
            (if p = i then hstar q (θ p) (θ q) else 0))) =
        (∑ p : Fin n, ∑ q : Fin n, if p < q then g p q (θ p) (θ q) else 0) +
        (∑ p : Fin n, ∑ q : Fin n, if p = i then hstar q (θ p) (θ q) else 0) := by
    simp only [Finset.sum_add_distrib]
  rw [hsplit]
  congr 1
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext q
    simp [Finset.mem_Ioi]
  · have hsum :
        (∑ p : Fin n, ∑ q : Fin n, if p = i then hstar q (θ p) (θ q) else 0) =
          ∑ p : Fin n, if p = i then ∑ q : Fin n, hstar q (θ p) (θ q) else 0 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : p = i <;> simp [hp]
    rw [hsum]
    simp

/-- Mixed second finite difference of `D : (Fin n → ℝ) → ℝ` with respect to coordinates
`j` (step `a → a'`) and `k` (step `b → b'`) around base configuration `θ₀`. -/
def mixedSecondDiff {n : ℕ} (j k : Fin n) (a a' b b' : ℝ)
    (θ₀ : Fin n → ℝ) (D : (Fin n → ℝ) → ℝ) : ℝ :=
  D (Function.update (Function.update θ₀ j a') k b')
  - D (Function.update (Function.update θ₀ j a') k b)
  - D (Function.update (Function.update θ₀ j a) k b')
  + D (Function.update (Function.update θ₀ j a) k b)

/-- Third-order mixed finite difference of `D : (Fin n → ℝ) → ℝ` with respect to three
coordinates `i` (step `c → c'`), `j` (step `a → a'`), and `k` (step `b → b'`) around base
configuration `θ₀`. -/
def mixedThirdDiff {n : ℕ} (i j k : Fin n) (c c' a a' b b' : ℝ)
    (θ₀ : Fin n → ℝ) (D : (Fin n → ℝ) → ℝ) : ℝ :=
  mixedSecondDiff j k a a' b b' (Function.update θ₀ i c') D -
  mixedSecondDiff j k a a' b b' (Function.update θ₀ i c) D

/-- Any star-pairwise drive on unit `i` has identically zero mixed second difference with
respect to any two distinct other units `j, k` (`i ≠ j`, `i ≠ k`, `j ≠ k`). -/
theorem mixedSecondDiff_eq_zero_of_isStarPairwiseDrive {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a a' b b' : ℝ) (θ₀ : Fin n → ℝ) {D : (Fin n → ℝ) → ℝ}
    (hpair : IsStarPairwiseDrive i D) :
    mixedSecondDiff j k a a' b b' θ₀ D = 0 := by
  rcases hpair with ⟨g, hg⟩
  unfold mixedSecondDiff
  rw [hg, hg, hg, hg]
  have hi1 : Function.update (Function.update θ₀ j a') k b' i = θ₀ i := by
    simp [Function.update_of_ne hik, Function.update_of_ne hij]
  have hi2 : Function.update (Function.update θ₀ j a') k b i = θ₀ i := by
    simp [Function.update_of_ne hik, Function.update_of_ne hij]
  have hi3 : Function.update (Function.update θ₀ j a) k b' i = θ₀ i := by
    simp [Function.update_of_ne hik, Function.update_of_ne hij]
  have hi4 : Function.update (Function.update θ₀ j a) k b i = θ₀ i := by
    simp [Function.update_of_ne hik, Function.update_of_ne hij]
  simp only [hi1, hi2, hi3, hi4]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases hmk : m = k
  · subst hmk
    simp only [Function.update_self]
    ring
  · by_cases hmj : m = j
    · subst hmj
      simp only [Function.update_of_ne hjk, Function.update_self]
      ring
    · simp only [Function.update_of_ne hmk, Function.update_of_ne hmj]
      ring

/-- Any single bivariate term `θ ↦ g (θ p) (θ q)` has identically zero third-order mixed
difference with respect to any three pairwise distinct coordinates `i, j, k` (since at least
one of `i, j, k` lies outside `{p, q}`). -/
private theorem mixedThirdDiff_bivariate_eq_zero {n : ℕ} {i j k p q : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (c c' a a' b b' : ℝ) (θ₀ : Fin n → ℝ) (g : ℝ → ℝ → ℝ) :
    mixedThirdDiff i j k c c' a a' b b' θ₀ (fun θ => g (θ p) (θ q)) = 0 := by
  unfold mixedThirdDiff mixedSecondDiff
  by_cases hpk : p = k
  · subst hpk
    by_cases hqj : q = j
    · subst hqj
      -- Neither `p = k` nor `q = j` equals `i`, so updating `i` cancels identically.
      simp only [Function.update_self, Function.update_of_ne hjk]
      ring
    · by_cases hqp : q = p
      · subst hqp
        simp only [Function.update_self]
        ring
      · -- `q ≠ j` and `q ≠ p`, so updating `j` does not change `p` or `q`.
        simp only [Function.update_self, Function.update_of_ne hqp, Function.update_of_ne hqj]
        ring
  · by_cases hqk : q = k
    · subst hqk
      by_cases hpj : p = j
      · subst hpj
        simp only [Function.update_self, Function.update_of_ne hjk]
        ring
      · simp only [Function.update_self, Function.update_of_ne hpk, Function.update_of_ne hpj]
        ring
    · -- Neither `p` nor `q` equals `k`, so updating `k` cancels inside each `mixedSecondDiff`.
      simp only [Function.update_of_ne hpk, Function.update_of_ne hqk]
      ring

/-- **Third-order mixed difference vanishes identically on every all-pairs pairwise model:**
If `D` is `IsAllPairsDrive` (`∑ p, ∑ q, g p q (θ p) (θ q)`), then `mixedThirdDiff i j k`
vanishes identically for all pairwise distinct `i, j, k : Fin n`. -/
theorem mixedThirdDiff_eq_zero_of_isAllPairsDrive {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (c c' a a' b b' : ℝ) (θ₀ : Fin n → ℝ) {D : (Fin n → ℝ) → ℝ}
    (hpair : IsAllPairsDrive D) :
    mixedThirdDiff i j k c c' a a' b b' θ₀ D = 0 := by
  rcases hpair with ⟨g, hg⟩
  have hlin :
      mixedThirdDiff i j k c c' a a' b b' θ₀ D =
        ∑ p : Fin n, ∑ q : Fin n,
          mixedThirdDiff i j k c c' a a' b b' θ₀ (fun θ => g p q (θ p) (θ q)) := by
    unfold mixedThirdDiff mixedSecondDiff
    simp only [hg]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rw [hlin]
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
  exact mixedThirdDiff_bivariate_eq_zero hij hik hjk c c' a a' b b' θ₀ (g p q)

/-- Corollary: `mixedThirdDiff` also vanishes identically on every ordered all-pairs model
`∑_{j < k} g(θ_j, θ_k) + ∑_j h(θ_i, θ_j)`. -/
theorem mixedThirdDiff_eq_zero_of_isAllPairsOrderedDrive {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (c c' a a' b b' : ℝ) (θ₀ : Fin n → ℝ) {D : (Fin n → ℝ) → ℝ}
    (hpair : IsAllPairsOrderedDrive i D) :
    mixedThirdDiff i j k c c' a a' b b' θ₀ D = 0 :=
  mixedThirdDiff_eq_zero_of_isAllPairsDrive hij hik hjk c c' a a' b b' θ₀
    (isAllPairsDrive_of_isAllPairsOrderedDrive hpair)

/-- **Flat case 1 (dropping the field):** The graph-only drive `S.graphOnlyDrive i` is
always star-pairwise. -/
theorem graphOnlyDrive_isStarPairwise {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (S : FieldOscillatorSystem n τ K) (i : Fin n) :
    IsStarPairwiseDrive i (S.graphOnlyDrive i) := by
  classical
  refine ⟨fun m x y => (if m = i then S.omega i else 0) + S.graph.weight m i * S.synDrive x y,
    fun θ => ?_⟩
  unfold FieldOscillatorSystem.graphOnlyDrive
  rw [Finset.sum_add_distrib]
  simp

/-- Dropping the field (`S.backAction = 0`) leaves the star-pairwise graph-only model. -/
theorem zero_backAction_isStarPairwise {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (S : FieldOscillatorSystem n τ K) (hF0 : S.backAction = fun _ _ => 0) (i : Fin n) :
    S.drive i = S.graphOnlyDrive i ∧ IsStarPairwiseDrive i (S.drive i) := by
  have heq : S.drive i = S.graphOnlyDrive i := by
    funext θ
    simp [FieldOscillatorSystem.drive, hF0]
  exact ⟨heq, heq ▸ graphOnlyDrive_isStarPairwise S i⟩

/-- **Flat case 2 (affine field response):** When `S.backAction φ θ_i = α θ_i * φ + β θ_i`
is affine in `φ` (and synaptic field currents are presynaptic), the closed-loop drive reduces
to a star-pairwise sum `∑ m, g m (θ i) (θ m)` with `mixedSecondDiff = 0`. -/
theorem affine_backAction_isStarPairwise {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (S : FieldOscillatorSystem n τ K)
    (hpre : S.synCurrent = fun θ_pre _ => S.somaCurrent θ_pre)
    (α β : ℝ → ℝ) (hF : S.backAction = fun φ θ_i => α θ_i * φ + β θ_i) (i : Fin n) :
    IsStarPairwiseDrive i (S.drive i) := by
  classical
  refine ⟨fun m x y =>
      (if m = i then S.omega i + β x else 0) +
      S.graph.weight m i * S.synDrive x y +
      α x * (effFieldWeight S i m * S.somaCurrent y),
    fun θ => ?_⟩
  simp only [FieldOscillatorSystem.drive, FieldOscillatorSystem.graphOnlyDrive, hF,
    field_at_unit_eq_sum_effFieldWeight S hpre i θ, Finset.mul_sum]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- **The linear field layer alone has zero mixed second difference:** Under presynaptic
currents, for any location `y ∈ K` and any `j ≠ k`, `mixedSecondDiff j k` of
`θ ↦ S.field θ y` is identically `0`. -/
theorem field_layer_mixedSecondDiff_zero {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (S : FieldOscillatorSystem n τ K)
    (hpre : S.synCurrent = fun θ_pre _ => S.somaCurrent θ_pre)
    {j k : Fin n} (hjk : j ≠ k) (a a' b b' : ℝ) (θ₀ : Fin n → ℝ) (y : K) :
    mixedSecondDiff j k a a' b b' θ₀ (fun θ => S.field θ y) = 0 := by
  have hsum : ∀ θ : Fin n → ℝ, S.field θ y =
      ∑ m : Fin n, (S.kernel (y, S.emb.unitPos m) +
        ∑ r : Fin n, S.kernel (y, S.emb.edgePos m r) * S.graph.weight m r) * S.somaCurrent (θ m) := by
    intro θ
    rw [FieldOscillatorSystem.field, generatedField_apply]
    simp only [FieldOscillatorSystem.activity, hpre, add_mul, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  unfold mixedSecondDiff
  simp only [hsum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases hmk : m = k
  · subst hmk
    simp only [Function.update_self]
    ring
  · by_cases hmj : m = j
    · subst hmj
      simp only [Function.update_of_ne hjk, Function.update_self]
      ring
    · simp only [Function.update_of_ne hmk, Function.update_of_ne hmj]
      ring

/-- **Constant-gain quadratic back-action stays all-pairs pairwise:** When
`S.backAction φ θ_i = α θ_i * φ + c * φ²` with a constant coefficient `c : ℝ` (independent
of `θ_i`), the quadratic term `c * φ²` expands into bivariate `j–k` products
`c * C_ij * C_ik * s(θ_j) * s(θ_k)` with no `θ_i`, so `S.drive i` IS `IsAllPairsDrive`
(and its third-order mixed difference vanishes identically). Constant `β` only breaks the
star ansatz `IsStarPairwiseDrive`, not the all-pairs pairwise ansatz. -/
theorem const_quadratic_backAction_isAllPairsDrive {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (S : FieldOscillatorSystem n τ K)
    (hpre : S.synCurrent = fun θ_pre _ => S.somaCurrent θ_pre)
    (α : ℝ → ℝ) (c : ℝ) (hF : S.backAction = fun φ θ_i => α θ_i * φ + c * φ ^ 2) (i : Fin n) :
    IsAllPairsDrive (S.drive i) := by
  classical
  refine ⟨fun p q x y =>
      (if p = i ∧ q = i then S.omega i else 0) +
      (if p = i then S.graph.weight q i * S.synDrive x y +
        α x * (effFieldWeight S i q * S.somaCurrent y) else 0) +
      c * (effFieldWeight S i p * S.somaCurrent x) * (effFieldWeight S i q * S.somaCurrent y),
    fun θ => ?_⟩
  simp only [FieldOscillatorSystem.drive, FieldOscillatorSystem.graphOnlyDrive, hF,
    field_at_unit_eq_sum_effFieldWeight S hpre i θ]
  have h1 :
      (∑ p : Fin n, ∑ q : Fin n, if p = i ∧ q = i then S.omega i else 0) = S.omega i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro p _ hp
      refine Finset.sum_eq_zero fun q _ => ?_
      simp [hp]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have h2 :
      (∑ p : Fin n, ∑ q : Fin n,
          if p = i then S.graph.weight q i * S.synDrive (θ p) (θ q) +
            α (θ p) * (effFieldWeight S i q * S.somaCurrent (θ q)) else 0) =
        (∑ q : Fin n, S.graph.weight q i * S.synDrive (θ i) (θ q)) +
        α (θ i) * (∑ q : Fin n, effFieldWeight S i q * S.somaCurrent (θ q)) := by
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, Finset.sum_add_distrib, Finset.mul_sum]
    · intro p _ hp
      refine Finset.sum_eq_zero fun q _ => ?_
      simp [hp]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have h3 :
      (∑ p : Fin n, ∑ q : Fin n,
          c * (effFieldWeight S i p * S.somaCurrent (θ p)) *
            (effFieldWeight S i q * S.somaCurrent (θ q))) =
        c * (∑ m : Fin n, effFieldWeight S i m * S.somaCurrent (θ m)) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  simp only [Finset.sum_add_distrib, h1, h2, h3]
  ring

/-- **Exact mixed second difference for quadratic back-action:**
When `S.backAction φ θ_i = α θ_i * φ + β θ_i * φ²` and `i, j, k` are pairwise distinct,
the mixed second difference of `S.drive i` with respect to `(θ_j, θ_k)` equals
`2 * β(θ_i) * C_ij * C_ik * (s a' - s a) * (s b' - s b)`. -/
theorem quadratic_backAction_mixedSecondDiff {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (S : FieldOscillatorSystem n τ K)
    (hpre : S.synCurrent = fun θ_pre _ => S.somaCurrent θ_pre)
    (α β : ℝ → ℝ) (hF : S.backAction = fun φ θ_i => α θ_i * φ + β θ_i * φ ^ 2)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a a' b b' : ℝ) (θ₀ : Fin n → ℝ) :
    mixedSecondDiff j k a a' b b' θ₀ (S.drive i) =
      2 * β (θ₀ i) * effFieldWeight S i j * effFieldWeight S i k *
        (S.somaCurrent a' - S.somaCurrent a) * (S.somaCurrent b' - S.somaCurrent b) := by
  let S_lin : FieldOscillatorSystem n τ K :=
    { S with backAction := fun φ θ_i => α θ_i * φ }
  have hlin_pair : IsStarPairwiseDrive i (S_lin.drive i) :=
    affine_backAction_isStarPairwise S_lin hpre α (fun _ => 0) (by funext φ x; simp [S_lin]) i
  have hlin_zero : mixedSecondDiff j k a a' b b' θ₀ (S_lin.drive i) = 0 :=
    mixedSecondDiff_eq_zero_of_isStarPairwiseDrive hij hik hjk a a' b b' θ₀ hlin_pair
  have hdecomp : ∀ θ : Fin n → ℝ,
      S.drive i θ = S_lin.drive i θ + β (θ i) * (S.field θ (S.emb.unitPos i)) ^ 2 := by
    intro θ
    simp only [FieldOscillatorSystem.drive, S_lin, FieldOscillatorSystem.graphOnlyDrive,
      FieldOscillatorSystem.field, FieldOscillatorSystem.activity, hF]
    ring
  let R : ℝ := ∑ m ∈ (Finset.univ.erase j).erase k, effFieldWeight S i m * S.somaCurrent (θ₀ m)
  have hφ_split : ∀ x y : ℝ,
      S.field (Function.update (Function.update θ₀ j x) k y) (S.emb.unitPos i) =
        R + effFieldWeight S i j * S.somaCurrent x + effFieldWeight S i k * S.somaCurrent y := by
    intro x y
    rw [field_at_unit_eq_sum_effFieldWeight S hpre i]
    have hk_mem : k ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ k
    have hj_mem : j ∈ (Finset.univ.erase k : Finset (Fin n)) :=
      Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hk_mem, ← Finset.add_sum_erase _ _ hj_mem]
    have hrest :
        ∑ m ∈ (Finset.univ.erase k).erase j,
          effFieldWeight S i m * S.somaCurrent (Function.update (Function.update θ₀ j x) k y m) =
        R := by
      have herase : (Finset.univ.erase k).erase j = (Finset.univ.erase j).erase k :=
        Finset.erase_right_comm
      rw [herase]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmk : m ≠ k := (Finset.mem_erase.mp hm).1
      have hmj : m ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
      simp [Function.update_of_ne hmk, Function.update_of_ne hmj]
    rw [hrest]
    simp only [Function.update_self, Function.update_of_ne hjk]
    ring
  have hi_upd : ∀ x y : ℝ, Function.update (Function.update θ₀ j x) k y i = θ₀ i := by
    intro x y
    simp [Function.update_of_ne hik, Function.update_of_ne hij]
  unfold mixedSecondDiff at hlin_zero ⊢
  rw [hdecomp, hdecomp, hdecomp, hdecomp]
  simp only [hi_upd, hφ_split]
  linarith [show
      (β (θ₀ i) * (R + effFieldWeight S i j * S.somaCurrent a' + effFieldWeight S i k * S.somaCurrent b') ^ 2
      - β (θ₀ i) * (R + effFieldWeight S i j * S.somaCurrent a' + effFieldWeight S i k * S.somaCurrent b) ^ 2
      - β (θ₀ i) * (R + effFieldWeight S i j * S.somaCurrent a + effFieldWeight S i k * S.somaCurrent b') ^ 2
      + β (θ₀ i) * (R + effFieldWeight S i j * S.somaCurrent a + effFieldWeight S i k * S.somaCurrent b) ^ 2) =
      2 * β (θ₀ i) * effFieldWeight S i j * effFieldWeight S i k *
        (S.somaCurrent a' - S.somaCurrent a) * (S.somaCurrent b' - S.somaCurrent b) by ring]

/-- **Exact third-order mixed difference for quadratic back-action with state-dependent gain:**
When `S.backAction φ θ_i = α θ_i * φ + β θ_i * φ²` and `i, j, k` are pairwise distinct, the
third-order mixed difference `mixedThirdDiff i j k c c' a a' b b' θ₀ (S.drive i)` isolates
the genuine three-body coupling term
`2 * (β c' - β c) * C_ij * C_ik * (s a' - s a) * (s b' - s b)`. -/
theorem quadratic_backAction_mixedThirdDiff {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (S : FieldOscillatorSystem n τ K)
    (hpre : S.synCurrent = fun θ_pre _ => S.somaCurrent θ_pre)
    (α β : ℝ → ℝ) (hF : S.backAction = fun φ θ_i => α θ_i * φ + β θ_i * φ ^ 2)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (c c' a a' b b' : ℝ) (θ₀ : Fin n → ℝ) :
    mixedThirdDiff i j k c c' a a' b b' θ₀ (S.drive i) =
      2 * (β c' - β c) * effFieldWeight S i j * effFieldWeight S i k *
        (S.somaCurrent a' - S.somaCurrent a) * (S.somaCurrent b' - S.somaCurrent b) := by
  unfold mixedThirdDiff
  rw [quadratic_backAction_mixedSecondDiff S hpre α β hF hij hik hjk a a' b b',
    quadratic_backAction_mixedSecondDiff S hpre α β hF hij hik hjk a a' b b']
  simp only [Function.update_self]
  ring

/-- **Breaking the star ansatz (mixed second difference):** Under quadratic back-action with
`β(θ₀ i) ≠ 0`, `C_ij ≠ 0`, `C_ik ≠ 0`, and non-constant `s`, `S.drive i` is not
star-pairwise (`¬ IsStarPairwiseDrive i (S.drive i)`). -/
theorem quadratic_backAction_not_starPairwise {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (S : FieldOscillatorSystem n τ K)
    (hpre : S.synCurrent = fun θ_pre _ => S.somaCurrent θ_pre)
    (α β : ℝ → ℝ) (hF : S.backAction = fun φ θ_i => α θ_i * φ + β θ_i * φ ^ 2)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (θ₀ : Fin n → ℝ) (hβ : β (θ₀ i) ≠ 0)
    (hCj : effFieldWeight S i j ≠ 0) (hCk : effFieldWeight S i k ≠ 0)
    {a a' b b' : ℝ} (ha : S.somaCurrent a' ≠ S.somaCurrent a)
    (hb : S.somaCurrent b' ≠ S.somaCurrent b) :
    ¬ IsStarPairwiseDrive i (S.drive i) := by
  intro hpair
  have hzero := mixedSecondDiff_eq_zero_of_isStarPairwiseDrive hij hik hjk a a' b b' θ₀ hpair
  rw [quadratic_backAction_mixedSecondDiff S hpre α β hF hij hik hjk a a' b b' θ₀] at hzero
  have hne :
      2 * β (θ₀ i) * effFieldWeight S i j * effFieldWeight S i k *
        (S.somaCurrent a' - S.somaCurrent a) * (S.somaCurrent b' - S.somaCurrent b) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ hβ) hCj) hCk)
      (sub_ne_zero.mpr ha)) (sub_ne_zero.mpr hb)
    norm_num
  exact hne hzero

/-- **Genuine three-body drive (refuting every all-pairs pairwise model):** Under quadratic
back-action `F(φ, θ_i) = α θ_i * φ + β θ_i * φ²` with **nonconstant** gain `β c' ≠ β c`,
two distinct units `j, k` (`i ≠ j, i ≠ k, j ≠ k`) with nonzero effective field weights onto
`i`, and non-constant `somaCurrent`, the third-order mixed difference of `S.drive i` is
nonzero, so `S.drive i` **cannot** be written in any all-pairs form
`∑ p, ∑ q, g p q (θ p) (θ q)` nor in the ordered form
`∑_{j < k} g(θ_j, θ_k) + ∑_j h(θ_i, θ_j)`. -/
theorem quadratic_backAction_not_allPairs {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (S : FieldOscillatorSystem n τ K)
    (hpre : S.synCurrent = fun θ_pre _ => S.somaCurrent θ_pre)
    (α β : ℝ → ℝ) (hF : S.backAction = fun φ θ_i => α θ_i * φ + β θ_i * φ ^ 2)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (θ₀ : Fin n → ℝ) {c c' : ℝ} (hβ : β c' ≠ β c)
    (hCj : effFieldWeight S i j ≠ 0) (hCk : effFieldWeight S i k ≠ 0)
    {a a' b b' : ℝ} (ha : S.somaCurrent a' ≠ S.somaCurrent a)
    (hb : S.somaCurrent b' ≠ S.somaCurrent b) :
    mixedThirdDiff i j k c c' a a' b b' θ₀ (S.drive i) ≠ 0 ∧
    ¬ IsAllPairsDrive (S.drive i) ∧
    ¬ IsAllPairsOrderedDrive i (S.drive i) := by
  have hne : mixedThirdDiff i j k c c' a a' b b' θ₀ (S.drive i) ≠ 0 := by
    rw [quadratic_backAction_mixedThirdDiff S hpre α β hF hij hik hjk c c' a a' b b' θ₀]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_
      (sub_ne_zero.mpr hβ)) hCj) hCk) (sub_ne_zero.mpr ha)) (sub_ne_zero.mpr hb)
    norm_num
  refine ⟨hne, fun hpair => hne (mixedThirdDiff_eq_zero_of_isAllPairsDrive hij hik hjk
    c c' a a' b b' θ₀ hpair),
    fun hord => hne (mixedThirdDiff_eq_zero_of_isAllPairsOrderedDrive hij hik hjk
      c c' a a' b b' θ₀ hord)⟩

/-- Concrete `n ≥ 3` closed-loop system on `SpatialPatch d a b` with `ephapticKernel d a b`,
`s(θ) = Real.sin θ`, and nonlinear back-action `F(φ, θ_i) = φ + (1 + (Real.sin θ_i)²) * φ²`
carrying a strictly positive nonconstant gain `β(θ_i) = 1 + (Real.sin θ_i)²`. -/
noncomputable def quadraticFieldLoopSystem {n d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {a b : Fin d → ℝ} (emb : SpatialEmbedding n (SpatialPatch d a b)) :
    FieldOscillatorSystem n τ (SpatialPatch d a b) where
  graph := emptyWiringGraph n hτ
  emb := emb
  kernel := ephapticKernel d a b
  omega := fun _ => 0
  somaCurrent := Real.sin
  synCurrent := fun x _ => Real.sin x
  synDrive := fun x y => Real.sin (y - x)
  backAction := fun φ θ_i => φ + (1 + (Real.sin θ_i) ^ 2) * φ ^ 2

/-- **Theorem 3 (`T3_nonlinear_nonconstant_gain_three_body` — Genuine three-body drive):**
1. **Linear field & affine back-action stay star-pairwise:** Under presynaptic currents,
   the linear field layer `θ ↦ S.field θ y` has `mixedSecondDiff = 0`; graph-only (`F = 0`)
   and any affine back-action `F(φ, θ_i) = α(θ_i) * φ + β(θ_i)` are star-pairwise
   (`IsStarPairwiseDrive`, hence `mixedSecondDiff = 0`).
2. **Constant-gain `φ²` only breaks the star ansatz:** Any quadratic back-action
   `F(φ, θ_i) = α(θ_i) * φ + c * φ²` with constant `c : ℝ` is still all-pairs pairwise
   (`IsAllPairsDrive`), so its third-order mixed difference vanishes identically.
3. **Nonlinear back-action with nonconstant gain `β(θ_i)` is genuinely three-body:** On
   `n ≥ 3` units embedded in `SpatialPatch d a b` with `ephapticKernel d a b`,
   `quadraticFieldLoopSystem hτ emb` (`F(φ, θ_i) = φ + (1 + (sin θ_i)²) * φ²`) has a
   nonzero third-order mixed difference `mixedThirdDiff ≠ 0` on unit `0` and therefore is
   neither `IsAllPairsDrive` (`∑ p, ∑ q, g p q (θ p) (θ q)`) nor `IsAllPairsOrderedDrive`
   (`(∑_{j < k} g(θ_j, θ_k)) + ∑_j h(θ_0, θ_j)`). -/
theorem T3_nonlinear_nonconstant_gain_three_body {n d : ℕ} (hn : 3 ≤ n)
    {τ : ℝ} (hτ : 0 < τ) {a b : Fin d → ℝ}
    (emb : SpatialEmbedding n (SpatialPatch d a b)) :
    -- (1) Linear field layer has Δ_{j,k} = 0; graph-only and affine F are star-pairwise
    (∀ (S : FieldOscillatorSystem n τ (SpatialPatch d a b)) (i : Fin n),
      IsStarPairwiseDrive i (S.graphOnlyDrive i) ∧
      (S.backAction = (fun _ _ => 0) → IsStarPairwiseDrive i (S.drive i)) ∧
      (S.synCurrent = (fun θ_pre _ => S.somaCurrent θ_pre) →
        (∀ (j k : Fin n), j ≠ k → ∀ (u u' v v' : ℝ) (θ₀ : Fin n → ℝ) (y : SpatialPatch d a b),
          mixedSecondDiff j k u u' v v' θ₀ (fun θ => S.field θ y) = 0) ∧
        (∀ (α β : ℝ → ℝ),
          S.backAction = (fun φ θ_i => α θ_i * φ + β θ_i) →
          IsStarPairwiseDrive i (S.drive i)) ∧
        -- (2) Constant-gain φ² is still all-pairs pairwise (mixedThirdDiff = 0)
        (∀ (α : ℝ → ℝ) (c : ℝ),
          S.backAction = (fun φ θ_i => α θ_i * φ + c * φ ^ 2) →
          IsAllPairsDrive (S.drive i)))) ∧
    -- (3) Nonconstant-gain quadratic closed loop has nonzero mixedThirdDiff and is not all-pairs
    (let S := quadraticFieldLoopSystem hτ emb
     let i0 : Fin n := ⟨0, by omega⟩
     let i1 : Fin n := ⟨1, by omega⟩
     let i2 : Fin n := ⟨2, by omega⟩
     mixedThirdDiff i0 i1 i2 0 (Real.pi / 2) 0 (Real.pi / 2) 0 (Real.pi / 2)
       (fun _ => 0) (S.drive i0) ≠ 0 ∧
     ¬ IsAllPairsDrive (S.drive i0) ∧
     ¬ IsAllPairsOrderedDrive i0 (S.drive i0)) := by
  refine ⟨?_, ?_⟩
  · intro S i
    exact ⟨graphOnlyDrive_isStarPairwise S i,
      fun h0 => (zero_backAction_isStarPairwise S h0 i).2,
      fun hpre =>
        ⟨fun j k hjk u u' v v' θ₀ y => field_layer_mixedSecondDiff_zero S hpre hjk u u' v v' θ₀ y,
         fun α β hF => affine_backAction_isStarPairwise S hpre α β hF i,
         fun α c hF => const_quadratic_backAction_isAllPairsDrive S hpre α c hF i⟩⟩
  · dsimp only
    let S := quadraticFieldLoopSystem hτ emb
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
    have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
    have hC1 : effFieldWeight S i0 i1 ≠ 0 := by
      unfold effFieldWeight
      simp only [S, quadraticFieldLoopSystem, emptyWiringGraph, mul_zero, Finset.sum_const_zero,
        add_zero]
      exact (ephapticKernel_pos _ _).ne'
    have hC2 : effFieldWeight S i0 i2 ≠ 0 := by
      unfold effFieldWeight
      simp only [S, quadraticFieldLoopSystem, emptyWiringGraph, mul_zero, Finset.sum_const_zero,
        add_zero]
      exact (ephapticKernel_pos _ _).ne'
    have hsin : S.somaCurrent (Real.pi / 2) ≠ S.somaCurrent 0 := by
      simp [S, quadraticFieldLoopSystem, Real.sin_pi_div_two, Real.sin_zero]
    have hβ : (1 + (Real.sin (Real.pi / 2)) ^ 2 : ℝ) ≠ 1 + (Real.sin 0) ^ 2 := by
      simp [Real.sin_pi_div_two, Real.sin_zero]
    exact quadratic_backAction_not_allPairs S rfl (fun _ => 1) (fun x => 1 + (Real.sin x) ^ 2)
      (by funext φ x; simp [S, quadraticFieldLoopSystem])
      h01 h02 h12 (fun _ => 0) hβ hC1 hC2 hsin hsin

/-! ## Section 5: Theorem 4 — Drive Sensitivity (Embedding, `F`, Delays) and Connectome Equivalence -/

/-- Auxiliary strict monotonicity of `φ ↦ φ + φ ^ 3` on all of `ℝ`. -/
private theorem cubic_backAction_strictMono {u v : ℝ} (h : u < v) :
    u + u ^ 3 < v + v ^ 3 := by
  have hsq : 0 ≤ (u + v / 2) ^ 2 + 3 * v ^ 2 / 4 := by positivity
  have hfac : (v + v ^ 3) - (u + u ^ 3) =
      (v - u) * (1 + (u + v / 2) ^ 2 + 3 * v ^ 2 / 4) := by ring
  nlinarith

/-- **Sensitivity to spatial embedding alone (both `drive` and `delayedDrive`):**
For any `n ≥ 2`, any wiring graph `g : WiringGraph n τ`, and any continuous kernel `G` with
`G (p, p) ≠ G (p, q)`, two `FieldOscillatorSystem` instances sharing the exact same `graph`
(same weights and delays), `kernel`, `omega`, `somaCurrent`, `synCurrent`, `synDrive`, and
nonlinear `backAction` (`φ ↦ φ + φ³`), differing ONLY in their spatial embedding, have
strictly different `drive` AND strictly different `delayedDrive`. -/
theorem same_graph_different_dynamics_via_embedding {n : ℕ} (hn : 2 ≤ n) {τ : ℝ}
    {K : Type*} [TopologicalSpace K]
    (g : WiringGraph n τ) (G : C(K × K, ℝ)) {p q : K}
    (hsep : G (p, p) ≠ G (p, q)) :
    ∃ S₁ S₂ : FieldOscillatorSystem n τ K,
      S₁.graph = g ∧ S₂.graph = g ∧
      S₁.kernel = G ∧ S₂.kernel = G ∧
      S₁.backAction = S₂.backAction ∧
      S₁.emb ≠ S₂.emb ∧
      S₁.drive ≠ S₂.drive ∧
      S₁.delayedDrive ≠ S₂.delayedDrive := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let emb₁ : SpatialEmbedding n K := ⟨fun _ => p, fun _ _ => p⟩
  let emb₂ : SpatialEmbedding n K := ⟨fun m => if m = i1 then q else p, fun _ _ => p⟩
  let S₁ : FieldOscillatorSystem n τ K :=
    { graph := g
      emb := emb₁
      kernel := G
      omega := fun _ => 0
      somaCurrent := id
      synCurrent := fun x _ => x
      synDrive := fun x y => Real.sin (y - x)
      backAction := fun φ _ => φ + φ ^ 3 }
  let S₂ : FieldOscillatorSystem n τ K := { S₁ with emb := emb₂ }
  have hemb : emb₁ ≠ emb₂ := by
    intro h
    have hpq : p = q := by
      have h1 := congrFun (congrArg SpatialEmbedding.unitPos h) i1
      simpa [emb₁, emb₂] using h1
    exact hsep (by rw [hpq])
  have hdrv_ne : S₁.drive ≠ S₂.drive := by
    intro hdrv
    let θ : Fin n → ℝ := fun m => if m = i1 then 1 else 0
    have hval := congrFun (congrFun hdrv i0) θ
    have hgo : S₁.graphOnlyDrive i0 θ = S₂.graphOnlyDrive i0 θ := rfl
    simp only [FieldOscillatorSystem.drive, hgo, add_right_inj] at hval
    have hφ_ne : S₁.field θ (S₁.emb.unitPos i0) ≠ S₂.field θ (S₂.emb.unitPos i0) := by
      have hp1 : S₁.emb.unitPos i0 = p := rfl
      have hp2 : S₂.emb.unitPos i0 = p := by simp [S₂, emb₂, h01]
      rw [hp1, hp2, FieldOscillatorSystem.field, FieldOscillatorSystem.field,
        generatedField_apply, generatedField_apply]
      have h1 : (∑ j : Fin n, G (p, S₁.emb.unitPos j) * (S₁.activity θ).1 j) = G (p, p) := by
        rw [Finset.sum_eq_single i1]
        · simp [S₁, emb₁, FieldOscillatorSystem.activity, θ]
        · intro j _ hj; simp [S₁, FieldOscillatorSystem.activity, θ, hj]
        · intro hni; exact absurd (Finset.mem_univ i1) hni
      have h2 : (∑ j : Fin n, G (p, S₂.emb.unitPos j) * (S₂.activity θ).1 j) = G (p, q) := by
        rw [Finset.sum_eq_single i1]
        · simp [S₂, S₁, emb₂, FieldOscillatorSystem.activity, θ]
        · intro j _ hj; simp [S₂, S₁, FieldOscillatorSystem.activity, θ, hj]
        · intro hni; exact absurd (Finset.mem_univ i1) hni
      have hedges :
          (∑ j : Fin n, ∑ k : Fin n, G (p, S₁.emb.edgePos j k) * (g.weight j k * (S₁.activity θ).2 j k)) =
          (∑ j : Fin n, ∑ k : Fin n, G (p, S₂.emb.edgePos j k) * (g.weight j k * (S₂.activity θ).2 j k)) :=
        rfl
      intro heq
      change (∑ j : Fin n, G (p, S₁.emb.unitPos j) * (S₁.activity θ).1 j) +
        (∑ j : Fin n, ∑ k : Fin n, G (p, S₁.emb.edgePos j k) * (g.weight j k * (S₁.activity θ).2 j k)) =
        (∑ j : Fin n, G (p, S₂.emb.unitPos j) * (S₂.activity θ).1 j) +
        (∑ j : Fin n, ∑ k : Fin n, G (p, S₂.emb.edgePos j k) * (g.weight j k * (S₂.activity θ).2 j k)) at heq
      rw [h1, h2, hedges] at heq
      exact hsep (add_right_cancel heq)
    rcases lt_or_gt_of_ne hφ_ne with hlt | hgt
    · exact ne_of_lt (cubic_backAction_strictMono hlt) hval
    · exact ne_of_gt (cubic_backAction_strictMono hgt) hval
  have hdel_ne : S₁.delayedDrive ≠ S₂.delayedDrive := by
    intro hdel
    apply hdrv_ne
    funext i θ
    have := congrFun (congrFun (congrFun hdel i) θ) (constEdgeHistory θ)
    simpa only [delayedDrive_constEdgeHistory] using this
  exact ⟨S₁, S₂, rfl, rfl, rfl, rfl, rfl, hemb, hdrv_ne, hdel_ne⟩

/-- **Sensitivity to back-action response alone (both `drive` and `delayedDrive`):**
Comparing linear back-action `F₁(φ, θ) = φ` against quadratic back-action
`F₂(φ, θ) = φ + φ²` on any wiring graph `g`, any embedding `emb`, and any kernel `G` with
`G (x₀, x₀) ≠ 0` yields strictly different `drive` AND strictly different `delayedDrive`. -/
theorem same_graph_different_dynamics_via_response {n : ℕ} (hn : 1 ≤ n) {τ : ℝ}
    {K : Type*} [TopologicalSpace K]
    (g : WiringGraph n τ) (emb : SpatialEmbedding n K) (G : C(K × K, ℝ))
    (hG0 : G (emb.unitPos ⟨0, hn⟩, emb.unitPos ⟨0, hn⟩) ≠ 0) :
    ∃ S₁ S₂ : FieldOscillatorSystem n τ K,
      S₁.graph = g ∧ S₂.graph = g ∧
      S₁.emb = emb ∧ S₂.emb = emb ∧
      S₁.kernel = G ∧ S₂.kernel = G ∧
      S₁.backAction ≠ S₂.backAction ∧
      S₁.drive ≠ S₂.drive ∧
      S₁.delayedDrive ≠ S₂.delayedDrive := by
  let i0 : Fin n := ⟨0, hn⟩
  let S₁ : FieldOscillatorSystem n τ K :=
    { graph := g
      emb := emb
      kernel := G
      omega := fun _ => 0
      somaCurrent := id
      synCurrent := fun _ _ => 0
      synDrive := fun x y => Real.sin (y - x)
      backAction := fun φ _ => φ }
  let S₂ : FieldOscillatorSystem n τ K :=
    { S₁ with backAction := fun φ _ => φ + φ ^ 2 }
  have hFne : S₁.backAction ≠ S₂.backAction := by
    intro h
    have h1 := congrFun (congrFun h 1) 0
    norm_num [S₁, S₂] at h1
  have hdrv_ne : S₁.drive ≠ S₂.drive := by
    intro hdrv
    let θ : Fin n → ℝ := fun m => if m = i0 then 1 else 0
    have hval := congrFun (congrFun hdrv i0) θ
    have hgo : S₁.graphOnlyDrive i0 θ = S₂.graphOnlyDrive i0 θ := rfl
    have hfield_eq : S₁.field θ (emb.unitPos i0) = G (emb.unitPos i0, emb.unitPos i0) := by
      rw [FieldOscillatorSystem.field, generatedField_apply]
      simp only [FieldOscillatorSystem.activity, S₁, mul_zero, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single i0]
      · simp [θ]
      · intro j _ hj; simp [θ, hj]
      · intro hni; exact absurd (Finset.mem_univ i0) hni
    have hfield2_eq : S₂.field θ (emb.unitPos i0) = G (emb.unitPos i0, emb.unitPos i0) := hfield_eq
    simp only [FieldOscillatorSystem.drive, hgo, add_right_inj] at hval
    change S₁.field θ (emb.unitPos i0) =
      S₂.field θ (emb.unitPos i0) + (S₂.field θ (emb.unitPos i0)) ^ 2 at hval
    rw [hfield_eq, hfield2_eq] at hval
    have hsq : G (emb.unitPos i0, emb.unitPos i0) ^ 2 = 0 := by linarith
    exact hG0 (sq_eq_zero_iff.mp hsq)
  have hdel_ne : S₁.delayedDrive ≠ S₂.delayedDrive := by
    intro hdel
    apply hdrv_ne
    funext i θ
    have := congrFun (congrFun (congrFun hdel i) θ) (constEdgeHistory θ)
    simpa only [delayedDrive_constEdgeHistory] using this
  exact ⟨S₁, S₂, rfl, rfl, rfl, rfl, rfl, rfl, hFne, hdrv_ne, hdel_ne⟩

/-- Helper Urysohn bump on `DelayWindow τ`: given any `d₁ ≠ d₂` and target values `a, b : ℝ`,
there exists a continuous history `ψ : C(DelayWindow τ, ℝ)` with `ψ d₁ = b` and `ψ d₂ = a`. -/
theorem exists_delayWindow_bump {τ : ℝ} {d₁ d₂ : DelayWindow τ} (hne : d₁ ≠ d₂) (a b : ℝ) :
    ∃ ψ : C(DelayWindow τ, ℝ), ψ d₁ = b ∧ ψ d₂ = a := by
  have hdisj : Disjoint ({d₂} : Set (DelayWindow τ)) ({d₁} : Set (DelayWindow τ)) := by
    rw [Set.disjoint_singleton]
    exact hne.symm
  obtain ⟨f, hzero, hone, _⟩ :=
    exists_continuous_zero_one_of_isClosed isClosed_singleton isClosed_singleton hdisj
  let ψ : C(DelayWindow τ, ℝ) :=
    ContinuousMap.const (DelayWindow τ) a + (b - a) • f
  refine ⟨ψ, ?_, ?_⟩
  · have hf1 : f d₁ = 1 := hone (Set.mem_singleton d₁)
    simp [ψ, hf1]
  · have hf2 : f d₂ = 0 := hzero (Set.mem_singleton d₂)
    simp [ψ, hf2]

/-- **Delays change `delayedDrive` (and `delayedField`) with identical graph weights:**
Suppose `S : FieldOscillatorSystem n τ K` has a positive-weight edge `0 < S.graph.weight j₀ k₀`,
nonnegative weights, nonnegative kernel with `0 < G(x_i, edgePos j₀ k₀)` for a unit `i ≠ k₀`,
presynaptic `synCurrent`, nonnegative `somaCurrent` with `s a < s b`, and strictly increasing
`backAction(·, a)` on `[0, ∞)`. Then for any two distinct continuum delays
`d₁ ≠ d₂ ∈ DelayWindow τ`, the two systems `S₁ := S.withEdgeDelay j₀ k₀ d₁` and
`S₂ := S.withEdgeDelay j₀ k₀ d₂` have the exact same graph weights, embedding, kernel,
currents, and back-action, different delay functions (`S₁.graph.delay ≠ S₂.graph.delay`),
and strictly different `delayedField` AND `delayedDrive` (even though `i ≠ k₀`, so the
change propagates strictly through the delayed ephaptic field!). -/
theorem same_weights_different_delays_different_delayedDrive {n : ℕ} {τ : ℝ}
    {K : Type*} [TopologicalSpace K]
    (S : FieldOscillatorSystem n τ K) {i j₀ k₀ : Fin n} (hik : i ≠ k₀)
    (hw_pos : 0 < S.graph.weight j₀ k₀)
    (hW_nn : ∀ u v : Fin n, 0 ≤ S.graph.weight u v)
    (hG_nn : ∀ y z : K, 0 ≤ S.kernel (y, z))
    (hG_edge : 0 < S.kernel (S.emb.unitPos i, S.emb.edgePos j₀ k₀))
    (hpre : S.synCurrent = fun x _ => S.somaCurrent x)
    (hs_nn : ∀ x : ℝ, 0 ≤ S.somaCurrent x)
    {a b : ℝ} (hs_lt : S.somaCurrent a < S.somaCurrent b)
    (hF_mono : ∀ u v : ℝ, 0 ≤ u → u < v → S.backAction u a < S.backAction v a)
    {d₁ d₂ : DelayWindow τ} (hd : d₁ ≠ d₂) :
    let S₁ := S.withEdgeDelay j₀ k₀ d₁
    let S₂ := S.withEdgeDelay j₀ k₀ d₂
    S₁.graph.weight = S₂.graph.weight ∧
    S₁.graph.delay ≠ S₂.graph.delay ∧
    S₁.delayedField ≠ S₂.delayedField ∧
    S₁.delayedDrive ≠ S₂.delayedDrive := by
  classical
  dsimp only
  let S₁ := S.withEdgeDelay j₀ k₀ d₁
  let S₂ := S.withEdgeDelay j₀ k₀ d₂
  have hdel_ne : S₁.graph.delay ≠ S₂.graph.delay := by
    intro h
    have h0 := congrFun (congrFun h j₀) k₀
    simp [S₁, S₂, FieldOscillatorSystem.withEdgeDelay] at h0
    exact hd h0
  obtain ⟨ψ, hψ1, hψ2⟩ := exists_delayWindow_bump hd a b
  let θ : Fin n → ℝ := fun _ => a
  let h : EdgeDelayState n τ :=
    fun j k => if j = j₀ ∧ k = k₀ then ψ else ContinuousMap.const (DelayWindow τ) a
  have hφ_lt :
      S₂.delayedField θ h (S.emb.unitPos i) < S₁.delayedField θ h (S.emb.unitPos i) := by
    rw [FieldOscillatorSystem.delayedField, FieldOscillatorSystem.delayedField,
      generatedField_apply, generatedField_apply]
    have hsoma_eq :
        (∑ j : Fin n, S.kernel (S.emb.unitPos i, S.emb.unitPos j) * (S₂.delayedActivity θ h).1 j) =
        (∑ j : Fin n, S.kernel (S.emb.unitPos i, S.emb.unitPos j) * (S₁.delayedActivity θ h).1 j) :=
      rfl
    have hedge_lt :
        (∑ j : Fin n, ∑ k : Fin n,
          S.kernel (S.emb.unitPos i, S.emb.edgePos j k) *
            (S.graph.weight j k * (S₂.delayedActivity θ h).2 j k)) <
        (∑ j : Fin n, ∑ k : Fin n,
          S.kernel (S.emb.unitPos i, S.emb.edgePos j k) *
            (S.graph.weight j k * (S₁.delayedActivity θ h).2 j k)) := by
      refine Finset.sum_lt_sum (fun j _ => Finset.sum_le_sum fun k _ => ?_)
        ⟨j₀, Finset.mem_univ j₀, Finset.sum_lt_sum (fun k _ => ?_)
          ⟨k₀, Finset.mem_univ k₀, ?_⟩⟩
      · by_cases hjk : j = j₀ ∧ k = k₀
        · rcases hjk with ⟨rfl, rfl⟩
          simp only [FieldOscillatorSystem.delayedActivity, S₁, S₂,
            FieldOscillatorSystem.withEdgeDelay, hpre, h, and_self, ↓reduceIte, hψ1, hψ2]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hs_lt.le hw_pos.le) (hG_nn _ _)
        · have heq : (S₂.delayedActivity θ h).2 j k = (S₁.delayedActivity θ h).2 j k := by
            simp [FieldOscillatorSystem.delayedActivity, S₁, S₂,
              FieldOscillatorSystem.withEdgeDelay, hjk]
          rw [heq]
      · by_cases hk : k = k₀
        · subst hk
          simp only [FieldOscillatorSystem.delayedActivity, S₁, S₂,
            FieldOscillatorSystem.withEdgeDelay, hpre, h, and_self, ↓reduceIte, hψ1, hψ2]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hs_lt.le hw_pos.le) (hG_nn _ _)
        · have heq : (S₂.delayedActivity θ h).2 j₀ k = (S₁.delayedActivity θ h).2 j₀ k := by
            simp [FieldOscillatorSystem.delayedActivity, S₁, S₂,
              FieldOscillatorSystem.withEdgeDelay, hk]
          rw [heq]
      · simp only [FieldOscillatorSystem.delayedActivity, S₁, S₂,
          FieldOscillatorSystem.withEdgeDelay, hpre, h, and_self, ↓reduceIte, hψ1, hψ2]
        exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hs_lt hw_pos) hG_edge
    change (∑ j : Fin n, S.kernel (S.emb.unitPos i, S.emb.unitPos j) * (S₂.delayedActivity θ h).1 j) +
      (∑ j : Fin n, ∑ k : Fin n, S.kernel (S.emb.unitPos i, S.emb.edgePos j k) *
        (S.graph.weight j k * (S₂.delayedActivity θ h).2 j k)) <
      (∑ j : Fin n, S.kernel (S.emb.unitPos i, S.emb.unitPos j) * (S₁.delayedActivity θ h).1 j) +
      (∑ j : Fin n, ∑ k : Fin n, S.kernel (S.emb.unitPos i, S.emb.edgePos j k) *
        (S.graph.weight j k * (S₁.delayedActivity θ h).2 j k))
    linarith
  have hφ_nn : 0 ≤ S₂.delayedField θ h (S.emb.unitPos i) := by
    rw [FieldOscillatorSystem.delayedField, generatedField_apply]
    refine add_nonneg
      (Finset.sum_nonneg fun j _ => mul_nonneg (hG_nn _ _) (hs_nn _))
      (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
        mul_nonneg (hG_nn _ _) (mul_nonneg (hW_nn j k) (by
          simp only [FieldOscillatorSystem.delayedActivity, S₂,
            FieldOscillatorSystem.withEdgeDelay, hpre]
          exact hs_nn _)))
  have hfield_ne : S₁.delayedField ≠ S₂.delayedField := by
    intro hEq
    have := congrArg (fun f : C(K, ℝ) => f (S.emb.unitPos i))
      (congrFun (congrFun hEq θ) h)
    linarith
  have hdrv_ne : S₁.delayedDrive ≠ S₂.delayedDrive := by
    intro hEq
    have hval := congrFun (congrFun (congrFun hEq i) θ) h
    have hsyn_eq :
        (∑ j : Fin n, S₁.graph.weight j i * S₁.synDrive (θ i) (h j i (S₁.graph.delay j i))) =
        (∑ j : Fin n, S₂.graph.weight j i * S₂.synDrive (θ i) (h j i (S₂.graph.delay j i))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hne_pair : ¬ (j = j₀ ∧ i = k₀) := fun hp => hik hp.2
      simp [S₁, S₂, FieldOscillatorSystem.withEdgeDelay, hne_pair]
    have hF_lt := hF_mono _ _ hφ_nn hφ_lt
    unfold FieldOscillatorSystem.delayedDrive at hval
    have hω_eq : S₁.omega i = S₂.omega i := rfl
    have hpos1 : S₁.emb.unitPos i = S.emb.unitPos i := rfl
    have hpos2 : S₂.emb.unitPos i = S.emb.unitPos i := rfl
    rw [hω_eq, hsyn_eq, hpos1, hpos2] at hval
    change S₂.omega i +
      (∑ j : Fin n, S₂.graph.weight j i * S₂.synDrive (θ i) (h j i (S₂.graph.delay j i))) +
      S.backAction (S₁.delayedField θ h (S.emb.unitPos i)) a =
      S₂.omega i +
      (∑ j : Fin n, S₂.graph.weight j i * S₂.synDrive (θ i) (h j i (S₂.graph.delay j i))) +
      S.backAction (S₂.delayedField θ h (S.emb.unitPos i)) a at hval
    linarith
  exact ⟨rfl, hdel_ne, hfield_ne, hdrv_ne⟩

/-- **Field-history lag changes `historyDrive`:** For any system with strictly monotone
`backAction(·, a)` on `[0, ∞)` and any two distinct continuum lags `d₁ ≠ d₂ ∈ DelayWindow τ`,
changing the field-history readout lag from `d₁` to `d₂` changes `S.historyDrive` on
`WholeState n K τ`. -/
theorem different_fieldLag_different_historyDrive {n : ℕ} (hn : 1 ≤ n) {τ : ℝ}
    {K : Type*} [TopologicalSpace K]
    (S : FieldOscillatorSystem n τ K) (a : ℝ)
    (hF_mono : ∀ u v : ℝ, 0 ≤ u → u < v → S.backAction u a < S.backAction v a)
    {d₁ d₂ : DelayWindow τ} (hd : d₁ ≠ d₂) :
    S.historyDrive (fun _ => d₁) ≠ S.historyDrive (fun _ => d₂) := by
  let i0 : Fin n := ⟨0, hn⟩
  obtain ⟨ψ, hψ1, hψ2⟩ := exists_delayWindow_bump hd 0 1
  let Φ : FieldHistoryState K τ := ⟨fun p => ψ p.2, ψ.continuous.comp continuous_snd⟩
  let w : WholeState n K τ := (fun _ => a, fun _ _ => 0, Φ)
  intro hEq
  have hval := congrFun (congrFun hEq i0) w
  unfold FieldOscillatorSystem.historyDrive at hval
  have h1 : w.2.2 (S.emb.unitPos i0, d₁) = 1 := hψ1
  have h2 : w.2.2 (S.emb.unitPos i0, d₂) = 0 := hψ2
  rw [h1, h2] at hval
  have hlt := hF_mono 0 1 le_rfl zero_lt_one
  linarith

/-- **Genuine inverse underdetermination for instantaneous `drive` (two distinct connectomes
yielding the exact same closed-loop instantaneous drive):**
Given `n ≥ 2`, `τ > 0`, and any symmetric constant-diagonal kernel `G` with
`G (p, q) < G (p, p)` (instantiated both on any compact Hausdorff infinite `K` and on
`SpatialPatch d a b` with `ephapticKernel d a b`), there exist two systems `S₁, S₂` with:
- **strictly distinct connectomes** (`S₁.graph.weight ≠ S₂.graph.weight`, hence
  `S₁.graph ≠ S₂.graph`: `S₁` has `0` edges, while `S₂` has `2(n - 1)` strictly positive
  directed edges of weight `G(p, p) - G(p, q) > 0` incident to unit `1`),
- **identical** `kernel = G`, `omega`, non-constant `somaCurrent = Real.sin`,
  `synCurrent = 0`, nonzero `synDrive = fun _ x => Real.sin x`, and nonzero linear
  `backAction = fun φ _ => φ`,
- compensating spatial embeddings `S₁.emb ≠ S₂.emb` (moving unit `1` from `p` to `q`),
such that **`S₁.drive = S₂.drive`** identically for every unit `i : Fin n` and every phase
vector `θ : Fin n → ℝ`.

*Scope note:* This exact connectome equivalence is proved for instantaneous `drive` by also
moving the spatial embedding (`S₁.emb ≠ S₂.emb`) and setting `synCurrent = 0` with linear
`backAction` (`F(φ, θ_i) = φ`), where direct synaptic weight `G(p, p) - G(p, q)` compensates
the ephaptic attenuation caused by moving unit `1` from `p` to `q`. Same embedding, and the
same whole, are not shown. -/
theorem distinct_connectomes_same_instantaneous_drive {n : ℕ} (hn : 2 ≤ n) {τ : ℝ} (hτ : 0 < τ)
    {K : Type*} [TopologicalSpace K]
    (G : C(K × K, ℝ)) {p q : K}
    (hG_symm : ∀ y z : K, G (y, z) = G (z, y))
    (hG_diag : ∀ y z : K, G (y, y) = G (z, z))
    (hG_lt : G (p, q) < G (p, p)) :
    ∃ S₁ S₂ : FieldOscillatorSystem n τ K,
      S₁.graph ≠ S₂.graph ∧
      S₁.graph.weight ≠ S₂.graph.weight ∧
      (∀ j i, ¬ HasEdge S₁.graph j i) ∧
      (0 < S₂.graph.weight ⟨1, by omega⟩ ⟨0, by omega⟩) ∧
      S₁.kernel = G ∧ S₂.kernel = G ∧
      S₁.omega = S₂.omega ∧
      S₁.somaCurrent = S₂.somaCurrent ∧
      S₁.synDrive = S₂.synDrive ∧
      S₁.backAction = S₂.backAction ∧
      S₁.emb ≠ S₂.emb ∧
      S₁.drive = S₂.drive := by
  classical
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let δ : ℝ := G (p, p) - G (p, q)
  have hδ_pos : 0 < δ := sub_pos.mpr hG_lt
  let g₁ : WiringGraph n τ := emptyWiringGraph n hτ
  let g₂ : WiringGraph n τ :=
    { weight := fun j i => if (j = i1 ∧ i ≠ i1) ∨ (j ≠ i1 ∧ i = i1) then δ else 0
      delay := g₁.delay }
  let emb₁ : SpatialEmbedding n K := ⟨fun _ => p, fun _ _ => p⟩
  let emb₂ : SpatialEmbedding n K := ⟨fun m => if m = i1 then q else p, fun _ _ => p⟩
  let S₁ : FieldOscillatorSystem n τ K :=
    { graph := g₁
      emb := emb₁
      kernel := G
      omega := fun _ => 0
      somaCurrent := Real.sin
      synCurrent := fun _ _ => 0
      synDrive := fun _ x => Real.sin x
      backAction := fun φ _ => φ }
  let S₂ : FieldOscillatorSystem n τ K :=
    { S₁ with graph := g₂, emb := emb₂ }
  have hw2_pos : 0 < S₂.graph.weight i1 i0 := by
    simp [S₂, g₂, h01, hδ_pos]
  have hw_ne : S₁.graph.weight ≠ S₂.graph.weight := by
    intro h
    have h10 := congrFun (congrFun h i1) i0
    simp only [S₁, g₁, emptyWiringGraph] at h10
    linarith
  have hg_ne : S₁.graph ≠ S₂.graph := fun h => hw_ne (congrArg WiringGraph.weight h)
  have hemb_ne : S₁.emb ≠ S₂.emb := by
    intro h
    have hpq : p = q := by
      have h1 := congrFun (congrArg SpatialEmbedding.unitPos h) i1
      simpa [S₁, S₂, emb₁, emb₂] using h1
    rw [hpq] at hG_lt
    exact lt_irrefl _ hG_lt
  have hdrv_eq : S₁.drive = S₂.drive := by
    funext i θ
    simp only [FieldOscillatorSystem.drive, FieldOscillatorSystem.graphOnlyDrive,
      FieldOscillatorSystem.field, generatedField_apply, FieldOscillatorSystem.activity,
      S₁, S₂, g₁, g₂, emptyWiringGraph, mul_zero, zero_mul, Finset.sum_const_zero,
      zero_add, add_zero]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : i = i1 <;> by_cases hj : j = i1
    · subst hi; subst hj
      simp [emb₁, emb₂, hG_diag p q]
    · subst hi
      simp [emb₁, emb₂, hj, δ, hG_symm q p]
      ring
    · subst hj
      simp [emb₁, emb₂, hi, δ]
      ring
    · simp [emb₁, emb₂, hi, hj]
  exact ⟨S₁, S₂, hg_ne, hw_ne, fun _ _ h => h rfl, hw2_pos, rfl, rfl, rfl, rfl, rfl, rfl,
    hemb_ne, hdrv_eq⟩

/-- **Theorem 4 (`T4_drive_sensitivity_and_connectome_equivalence`):**
On any compact Hausdorff continuum `K` with `Infinite K`, for any `n ≥ 2` and `τ > 0`, there
exists a strictly positive, symmetric, constant-diagonal continuous kernel `G : C(K × K, ℝ)`
such that:
1. **Sensitivity of `delayedDrive` and `drive` to embedding and to `F`:** For every wiring
   graph `g`, varying `emb` alone changes both `drive` and `delayedDrive`, and varying
   `backAction` alone changes both `drive` and `delayedDrive`. Consequently, no function of
   `WiringGraph n τ` determines `S.drive` or `S.delayedDrive`.
2. **Sensitivity of `delayedDrive` to conduction delays (same weights, different delays):**
   For any two distinct continuum delays `d₁ ≠ d₂ ∈ DelayWindow τ`, there exist two systems
   with identical graph weights, embedding, kernel, currents, and nonlinear back-action,
   differing ONLY in `graph.delay`, that have strictly different `delayedField` and
   `delayedDrive`. Consequently, no function of `graph.weight` alone determines `S.delayedDrive`.
3. **Inverse underdetermination for instantaneous `drive` (moving embedding, `synCurrent = 0`,
   linear `F`):** There exist two systems (`distinct_connectomes_same_instantaneous_drive`)
   with **strictly distinct connectomes** (`S₁.graph.weight ≠ S₂.graph.weight`: `0` edges vs
   `2(n - 1)` positive edges) that also move the spatial embedding (`S₁.emb ≠ S₂.emb`) and
   set `synCurrent = 0` with linear `backAction` (`F(φ, θ_i) = φ`) — sharing identical kernel
   `G`, `omega`, `somaCurrent`, and nonzero `synDrive` — yet yield the exact same
   instantaneous drive `S₁.drive = S₂.drive`. Same embedding, and the same whole, are not
   shown. -/
theorem T4_drive_sensitivity_and_connectome_equivalence {n : ℕ} (hn : 2 ≤ n)
    {τ : ℝ} (hτ : 0 < τ)
    (K : Type*) [TopologicalSpace K] [CompactSpace K] [T2Space K] [Infinite K] :
    (∃ G : C(K × K, ℝ),
      (∀ y z, 0 < G (y, z)) ∧
      -- (1) Sensitivity to embedding and back-action on every wiring graph
      (∀ g : WiringGraph n τ,
        (∃ S₁ S₂ : FieldOscillatorSystem n τ K,
          S₁.graph = g ∧ S₂.graph = g ∧ S₁.kernel = G ∧ S₂.kernel = G ∧
          S₁.backAction = S₂.backAction ∧ S₁.emb ≠ S₂.emb ∧
          S₁.drive ≠ S₂.drive ∧ S₁.delayedDrive ≠ S₂.delayedDrive) ∧
        (∃ S₁ S₂ : FieldOscillatorSystem n τ K,
          S₁.graph = g ∧ S₂.graph = g ∧ S₁.kernel = G ∧ S₂.kernel = G ∧
          S₁.emb = S₂.emb ∧ S₁.backAction ≠ S₂.backAction ∧
          S₁.drive ≠ S₂.drive ∧ S₁.delayedDrive ≠ S₂.delayedDrive)) ∧
      -- (2) Sensitivity of delayedDrive to delays alone (identical weights)
      (∀ d₁ d₂ : DelayWindow τ, d₁ ≠ d₂ →
        ∃ S₁ S₂ : FieldOscillatorSystem n τ K,
          S₁.graph.weight = S₂.graph.weight ∧ S₁.graph.delay ≠ S₂.graph.delay ∧
          S₁.emb = S₂.emb ∧ S₁.kernel = G ∧ S₂.kernel = G ∧
          S₁.backAction = S₂.backAction ∧
          S₁.delayedField ≠ S₂.delayedField ∧ S₁.delayedDrive ≠ S₂.delayedDrive) ∧
      -- (3) Inverse underdetermination for instantaneous drive: the witness
      -- (`distinct_connectomes_same_instantaneous_drive`) also moves the embedding
      -- (`S₁.emb ≠ S₂.emb`) and sets `synCurrent = 0` with linear `F` (`backAction = fun φ _ => φ`);
      -- same embedding, and the same whole, are not shown
      (∃ S₁ S₂ : FieldOscillatorSystem n τ K,
        S₁.graph ≠ S₂.graph ∧ S₁.graph.weight ≠ S₂.graph.weight ∧
        S₁.kernel = G ∧ S₂.kernel = G ∧ S₁.drive = S₂.drive)) ∧
    -- No function of WiringGraph determines drive or delayedDrive; no function of weights determines delayedDrive
    (¬ ∃ Φ : WiringGraph n τ → (Fin n → (Fin n → ℝ) → ℝ),
      ∀ S : FieldOscillatorSystem n τ K, Φ S.graph = S.drive) ∧
    (¬ ∃ Φ : WiringGraph n τ → (Fin n → (Fin n → ℝ) → EdgeDelayState n τ → ℝ),
      ∀ S : FieldOscillatorSystem n τ K, Φ S.graph = S.delayedDrive) ∧
    (¬ ∃ Φ : (Fin n → Fin n → ℝ) → (Fin n → (Fin n → ℝ) → EdgeDelayState n τ → ℝ),
      ∀ S : FieldOscillatorSystem n τ K, Φ S.graph.weight = S.delayedDrive) := by
  obtain ⟨p, q, G, _, hGpos, hGsymm, hGdiag, hGlt⟩ := exists_positive_separating_kernel (K := K)
  have hsep : G (p, p) ≠ G (p, q) := ne_of_gt hGlt
  have hdel_wit : ∀ d₁ d₂ : DelayWindow τ, d₁ ≠ d₂ →
      ∃ S₁ S₂ : FieldOscillatorSystem n τ K,
        S₁.graph.weight = S₂.graph.weight ∧ S₁.graph.delay ≠ S₂.graph.delay ∧
        S₁.emb = S₂.emb ∧ S₁.kernel = G ∧ S₂.kernel = G ∧
        S₁.backAction = S₂.backAction ∧
        S₁.delayedField ≠ S₂.delayedField ∧ S₁.delayedDrive ≠ S₂.delayedDrive := by
    intro d₁ d₂ hd
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    let g0 : WiringGraph n τ :=
      { weight := fun j k => if j = i0 ∧ k = i1 then 1 else 0
        delay := fun _ _ => d₁ }
    let S0 : FieldOscillatorSystem n τ K :=
      { graph := g0
        emb := ⟨fun _ => p, fun _ _ => p⟩
        kernel := G
        omega := fun _ => 0
        somaCurrent := fun x => (Real.sin x) ^ 2
        synCurrent := fun x _ => (Real.sin x) ^ 2
        synDrive := fun x y => Real.sin (y - x)
        backAction := fun φ θ_i => φ + (1 + (Real.sin θ_i) ^ 2) * φ ^ 2 }
    have hs_lt : S0.somaCurrent 0 < S0.somaCurrent (Real.pi / 2) := by
      simp [S0, Real.sin_zero, Real.sin_pi_div_two]
    have hres := same_weights_different_delays_different_delayedDrive S0 (j₀ := i0) (k₀ := i1) h01
      (by simp [S0, g0])
      (fun u v => by dsimp only [S0, g0]; split_ifs <;> norm_num)
      (fun y z => (hGpos y z).le)
      (hGpos _ _)
      rfl
      (fun x => sq_nonneg _)
      hs_lt
      (fun u v hu huv => by
        change u + (1 + (Real.sin 0) ^ 2) * u ^ 2 < v + (1 + (Real.sin 0) ^ 2) * v ^ 2
        simp only [Real.sin_zero]
        nlinarith)
      hd
    exact ⟨S0.withEdgeDelay i0 i1 d₁, S0.withEdgeDelay i0 i1 d₂,
      hres.1, hres.2.1, rfl, rfl, rfl, rfl, hres.2.2.1, hres.2.2.2⟩
  refine ⟨⟨G, hGpos, fun g => ⟨?_, ?_⟩, hdel_wit, ?_⟩, ?_, ?_, ?_⟩
  · exact same_graph_different_dynamics_via_embedding hn g G hsep
  · let emb : SpatialEmbedding n K := ⟨fun _ => p, fun _ _ => p⟩
    obtain ⟨S₁, S₂, hg1, hg2, he1, he2, hk1, hk2, hF, hdrv, hdel⟩ :=
      same_graph_different_dynamics_via_response (by omega) g emb G (hGpos _ _).ne'
    exact ⟨S₁, S₂, hg1, hg2, hk1, hk2, he1.trans he2.symm, hF, hdrv, hdel⟩
  · obtain ⟨S₁, S₂, hg, hw, _, _, hk1, hk2, _, _, _, _, _, hdrv⟩ :=
      distinct_connectomes_same_instantaneous_drive hn hτ G hGsymm hGdiag hGlt
    exact ⟨S₁, S₂, hg, hw, hk1, hk2, hdrv⟩
  · rintro ⟨Φ, hΦ⟩
    let g := emptyWiringGraph n hτ
    obtain ⟨S₁, S₂, hg1, hg2, _, _, _, _, hne, _⟩ :=
      same_graph_different_dynamics_via_embedding hn g G hsep
    exact hne (by rw [← hΦ S₁, ← hΦ S₂, hg1, hg2])
  · rintro ⟨Φ, hΦ⟩
    let g := emptyWiringGraph n hτ
    obtain ⟨S₁, S₂, hg1, hg2, _, _, _, _, _, hne⟩ :=
      same_graph_different_dynamics_via_embedding hn g G hsep
    exact hne (by rw [← hΦ S₁, ← hΦ S₂, hg1, hg2])
  · rintro ⟨Φ, hΦ⟩
    have : Infinite (DelayWindow τ) := infinite_delayWindow hτ
    obtain ⟨d₁, d₂, hd⟩ := exists_pair_ne (DelayWindow τ)
    obtain ⟨S₁, S₂, hw, _, _, _, _, _, _, hne⟩ := hdel_wit d₁ d₂ hd
    exact hne (by rw [← hΦ S₁, ← hΦ S₂, hw])

/-! ## Section 6: Theorem 5 — History State Dimension, Finite-Rank Instantaneous Field, and Continuum-Delay Operators -/

/-- **Instantaneous `generatedField` has finite rank at most `n + n²`:**
For any kernel `G`, wiring graph `g`, and embedding `emb`, the range of the linear map
`generatedField G g emb : GraphActivity n →ₗ[ℝ] C(K, ℝ)` is finite-dimensional with
`Module.finrank ℝ (LinearMap.range (generatedField G g emb)) ≤ n + n ^ 2`.
In particular, every instantaneous field `S.field θ` and every instantaneous delayed field
`S.delayedField θ h` stays inside this fixed `≤ (n + n²)`-dimensional spatial subspace of
`C(K, ℝ)`. -/
theorem generatedField_range_finrank_le {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (G : C(K × K, ℝ)) (g : WiringGraph n τ) (emb : SpatialEmbedding n K) :
    FiniteDimensional ℝ (LinearMap.range (generatedField G g emb)) ∧
    Module.finrank ℝ (LinearMap.range (generatedField G g emb)) ≤ n + n ^ 2 := by
  have hfin_range : FiniteDimensional ℝ (LinearMap.range (generatedField G g emb)) :=
    LinearMap.finiteDimensional_range (generatedField G g emb)
  refine ⟨hfin_range, ?_⟩
  have hle : Module.finrank ℝ (LinearMap.range (generatedField G g emb)) ≤
      Module.finrank ℝ (GraphActivity n) :=
    LinearMap.finrank_range_le (generatedField G g emb)
  have hdom : Module.finrank ℝ (GraphActivity n) = n + n ^ 2 := by
    change Module.finrank ℝ ((Fin n → ℝ) × (Fin n → Fin n → ℝ)) = n + n ^ 2
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype]
    simp [sq]
  omega

/-- Every instantaneous field `S.field θ` and instantaneous delayed field `S.delayedField θ h`
lies in the `≤ (n + n²)`-dimensional spatial subspace `LinearMap.range (generatedField ...)`. -/
theorem field_and_delayedField_mem_finiteRank_range {n : ℕ} {τ : ℝ}
    {K : Type*} [TopologicalSpace K]
    (S : FieldOscillatorSystem n τ K) (θ : Fin n → ℝ) (h : EdgeDelayState n τ) :
    S.field θ ∈ LinearMap.range (generatedField S.kernel S.graph S.emb) ∧
    S.delayedField θ h ∈ LinearMap.range (generatedField S.kernel S.graph S.emb) :=
  ⟨⟨S.activity θ, rfl⟩, ⟨S.delayedActivity θ h, rfl⟩⟩

/-- General helper: an infinite linearly independent family in an `ℝ`-vector space `V` cannot
be contained in any finite-dimensional submodule of `V`. -/
theorem not_subset_finiteDimensional_of_linearIndependent_infinite
    {ι V : Type*} [Infinite ι] [AddCommGroup V] [Module ℝ V]
    {F : ι → V} (hlin : LinearIndependent ℝ F)
    (W : Submodule ℝ V) [FiniteDimensional ℝ W] :
    ¬ Set.range F ⊆ (W : Set V) := by
  intro hsub
  let m : ℕ := Module.finrank ℝ W + 1
  let emb : ℕ ↪ ι := Infinite.natEmbedding ι
  let idx : Fin m → ι := fun k => emb k.val
  have hidx_inj : Function.Injective idx := fun a b hab => Fin.ext (emb.injective hab)
  let v : Fin m → W := fun k => ⟨F (idx k), hsub ⟨idx k, rfl⟩⟩
  have hv_lin : LinearIndependent ℝ v := by
    have hcomp : LinearIndependent ℝ (W.subtype ∘ v) := hlin.comp idx hidx_inj
    exact hcomp.of_comp W.subtype
  have hle : Fintype.card (Fin m) ≤ Module.finrank ℝ W := hv_lin.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

/-- **Generated spatiotemporal field-history image is infinite-dimensional:**
Unlike the instantaneous spatial slice `range (generatedField G g emb) ⊆ C(K, ℝ)` (whose
finrank is at most `n + n²`), the spatiotemporal field-history image
`LinearMap.range (generatedFieldHistory G g emb) ⊆ FieldHistoryState K τ` is NOT
finite-dimensional, has uncountable algebraic rank (`ℵ₀ < Module.rank`), and is NOT
contained in any finite-dimensional subspace of `FieldHistoryState K τ`, whenever `τ > 0`
and some unit `j₀` has a nonzero kernel value `G (y₀, emb.unitPos j₀) ≠ 0`. -/
theorem generatedFieldHistory_range_infinite_dimensional {n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {K : Type u} [TopologicalSpace K]
    (G : C(K × K, ℝ)) (g : WiringGraph n τ) (emb : SpatialEmbedding n K)
    {j₀ : Fin n} {y₀ : K} (hG : G (y₀, emb.unitPos j₀) ≠ 0) :
    ¬ FiniteDimensional ℝ (LinearMap.range (generatedFieldHistory G g emb)) ∧
    Cardinal.aleph0 < Module.rank ℝ (LinearMap.range (generatedFieldHistory G g emb)) ∧
    (∀ W : Submodule ℝ (FieldHistoryState K τ), FiniteDimensional ℝ W →
      ¬ ((LinearMap.range (generatedFieldHistory G g emb) : Set (FieldHistoryState K τ)) ⊆
        (W : Set (FieldHistoryState K τ)))) := by
  classical
  have : Infinite (DelayWindow τ) := infinite_delayWindow hτ
  let lift : C(DelayWindow τ, ℝ) →ₗ[ℝ] GraphActivityHistory n τ :=
    { toFun := fun f => (fun j => if j = j₀ then f else 0, fun _ _ => 0)
      map_add' := fun f₁ f₂ => by
        ext j t <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ContinuousMap.coe_add,
          ContinuousMap.coe_zero, Pi.zero_apply, add_zero]
        by_cases hj : j = j₀ <;> simp [hj]
      map_smul' := fun c f => by
        ext j t <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, ContinuousMap.coe_smul,
          ContinuousMap.coe_zero, Pi.zero_apply, RingHom.id_apply, smul_zero]
        by_cases hj : j = j₀ <;> simp [hj] }
  let ι : C(DelayWindow τ, ℝ) →ₗ[ℝ] LinearMap.range (generatedFieldHistory G g emb) :=
    (generatedFieldHistory G g emb).rangeRestrict.comp lift
  have hinj : Function.Injective ι := by
    intro f₁ f₂ hEq
    have hval := congrArg Subtype.val hEq
    ext t
    have ht := congrArg (fun Φ : FieldHistoryState K τ => Φ (y₀, t)) hval
    change generatedFieldHistory G g emb (lift f₁) (y₀, t) =
      generatedFieldHistory G g emb (lift f₂) (y₀, t) at ht
    rw [generatedFieldHistory_apply, generatedFieldHistory_apply] at ht
    have hs1 : (∑ j : Fin n, G (y₀, emb.unitPos j) * (lift f₁).1 j t) =
        G (y₀, emb.unitPos j₀) * f₁ t := by
      rw [Finset.sum_eq_single j₀]
      · simp [lift]
      · intro j _ hj; simp [lift, hj]
      · intro hni; exact absurd (Finset.mem_univ j₀) hni
    have hs2 : (∑ j : Fin n, G (y₀, emb.unitPos j) * (lift f₂).1 j t) =
        G (y₀, emb.unitPos j₀) * f₂ t := by
      rw [Finset.sum_eq_single j₀]
      · simp [lift]
      · intro j _ hj; simp [lift, hj]
      · intro hni; exact absurd (Finset.mem_univ j₀) hni
    have he1 : (∑ j : Fin n, ∑ k : Fin n,
        G (y₀, emb.edgePos j k) * (g.weight j k * (lift f₁).2 j k t)) = 0 := by
      simp [lift]
    have he2 : (∑ j : Fin n, ∑ k : Fin n,
        G (y₀, emb.edgePos j k) * (g.weight j k * (lift f₂).2 j k t)) = 0 := by
      simp [lift]
    rw [hs1, hs2, he1, he2, add_zero, add_zero] at ht
    exact mul_left_cancel₀ hG ht
  have hnotfin : ¬ FiniteDimensional ℝ (LinearMap.range (generatedFieldHistory G g emb)) := by
    intro hfin
    exact not_finiteDimensional_delayWindow hτ (Module.Finite.of_injective ι hinj)
  have hrank : Cardinal.aleph0 < Module.rank ℝ (LinearMap.range (generatedFieldHistory G g emb)) := by
    have hlt : Cardinal.lift.{u} Cardinal.aleph0 <
        Cardinal.lift.{u} (Module.rank ℝ C(DelayWindow τ, ℝ)) :=
      Cardinal.lift_lt.mpr (aleph0_lt_rank_continuousMap_of_compact_infinite (K := DelayWindow τ))
    rw [Cardinal.lift_aleph0] at hlt
    have hle : Cardinal.lift.{u} (Module.rank ℝ C(DelayWindow τ, ℝ)) ≤
        Module.rank ℝ (LinearMap.range (generatedFieldHistory G g emb)) := by
      simpa using LinearMap.lift_rank_le_of_injective ι hinj
    exact lt_of_lt_of_le hlt hle
  refine ⟨hnotfin, hrank, fun W hW hsub => ?_⟩
  have hle : LinearMap.range (generatedFieldHistory G g emb) ≤ W := hsub
  exact hnotfin (Module.Finite.of_injective (Submodule.inclusion hle)
    (Submodule.inclusion_injective hle))

/-- Helper Urysohn bump on `DelayWindow τ` isolating a single element `d₀ ∈ s` from all
other elements of a finite set `s : Finset (DelayWindow τ)`. -/
private theorem exists_delayWindow_bump_on_finset {τ : ℝ}
    (s : Finset (DelayWindow τ)) {d₀ : DelayWindow τ} (_hd₀ : d₀ ∈ s) (b : ℝ) :
    ∃ ψ : C(DelayWindow τ, ℝ), ψ d₀ = b ∧ ∀ d ∈ s, d ≠ d₀ → ψ d = 0 := by
  let F : Set (DelayWindow τ) := (s.erase d₀ : Finset (DelayWindow τ))
  have hF_closed : IsClosed F := (s.erase d₀).finite_toSet.isClosed
  have hdisj : Disjoint F ({d₀} : Set (DelayWindow τ)) := by
    rw [Set.disjoint_singleton_right]
    simp [F]
  obtain ⟨f, hzero, hone, _⟩ :=
    exists_continuous_zero_one_of_isClosed hF_closed isClosed_singleton hdisj
  refine ⟨b • f, ?_, ?_⟩
  · have hf1 : f d₀ = 1 := hone (Set.mem_singleton d₀)
    simp [hf1]
  · intro d hd hne
    have hf0 : f d = 0 := hzero (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, hd⟩))
    simp [hf0]

/-- **Continuum-delay delayed-drive and delayed-field families are not contained in any
finite-dimensional subspace:**
Fix a base system `S₀` with an active edge `(j₀, k₀)` (`S₀.graph.weight j₀ k₀ ≠ 0`) and
zero-at-zero resting configuration (`omega i = 0`, `somaCurrent 0 = 0`, `synCurrent 0 0 = 0`,
`synDrive 0 0 = 0`, `backAction 0 0 = 0`), with unit `i ≠ k₀` such that activating edge
`(j₀, k₀)` to value `b` gives a nonzero delayed field at `unitPos i` and nonzero back-action.
Then as the conduction delay `d` ranges over the continuum `DelayWindow τ`:
1. The family of delayed drive functionals
   `d ↦ (fun h : EdgeDelayState n τ => (S₀.withEdgeDelay j₀ k₀ d).delayedDrive i 0 h)` in
   `EdgeDelayState n τ → ℝ` is linearly independent over `ℝ`, hence not contained in any
   finite-dimensional subspace of `EdgeDelayState n τ → ℝ`.
2. The family of delayed field operators
   `d ↦ (fun h : EdgeDelayState n τ => (S₀.withEdgeDelay j₀ k₀ d).delayedField 0 h)` in
   `EdgeDelayState n τ → C(K, ℝ)` is linearly independent over `ℝ`, hence not contained in
   any finite-dimensional subspace of `EdgeDelayState n τ → C(K, ℝ)`. -/
theorem continuum_delay_drive_and_field_linearIndependent {n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {K : Type*} [TopologicalSpace K]
    (S₀ : FieldOscillatorSystem n τ K) {i j₀ k₀ : Fin n} (hik : i ≠ k₀)
    (hω : S₀.omega i = 0)
    (hs0 : S₀.somaCurrent 0 = 0)
    (hsynC0 : S₀.synCurrent 0 0 = 0)
    (hsynD0 : S₀.synDrive 0 0 = 0)
    (hF0 : S₀.backAction 0 0 = 0)
    {b : ℝ}
    (hfield_nz : S₀.kernel (S₀.emb.unitPos i, S₀.emb.edgePos j₀ k₀) *
      (S₀.graph.weight j₀ k₀ * S₀.synCurrent b 0) ≠ 0)
    (hdrive_nz : S₀.backAction (S₀.kernel (S₀.emb.unitPos i, S₀.emb.edgePos j₀ k₀) *
      (S₀.graph.weight j₀ k₀ * S₀.synCurrent b 0)) 0 ≠ 0) :
    let driveFam : DelayWindow τ → (EdgeDelayState n τ → ℝ) :=
      fun d h => (S₀.withEdgeDelay j₀ k₀ d).delayedDrive i 0 h
    let fieldFam : DelayWindow τ → (EdgeDelayState n τ → C(K, ℝ)) :=
      fun d h => (S₀.withEdgeDelay j₀ k₀ d).delayedField 0 h
    LinearIndependent ℝ driveFam ∧
    LinearIndependent ℝ fieldFam ∧
    (∀ W : Submodule ℝ (EdgeDelayState n τ → ℝ), FiniteDimensional ℝ W →
      ¬ Set.range driveFam ⊆ (W : Set (EdgeDelayState n τ → ℝ))) ∧
    (∀ W : Submodule ℝ (EdgeDelayState n τ → C(K, ℝ)), FiniteDimensional ℝ W →
      ¬ Set.range fieldFam ⊆ (W : Set (EdgeDelayState n τ → C(K, ℝ)))) := by
  classical
  have : Infinite (DelayWindow τ) := infinite_delayWindow hτ
  dsimp only
  let driveFam : DelayWindow τ → (EdgeDelayState n τ → ℝ) :=
    fun d h => (S₀.withEdgeDelay j₀ k₀ d).delayedDrive i 0 h
  let fieldFam : DelayWindow τ → (EdgeDelayState n τ → C(K, ℝ)) :=
    fun d h => (S₀.withEdgeDelay j₀ k₀ d).delayedField 0 h
  have heval_field : ∀ (d : DelayWindow τ) (ψ : C(DelayWindow τ, ℝ)) (y : K),
      let h : EdgeDelayState n τ := fun u v => if u = j₀ ∧ v = k₀ then ψ else 0
      fieldFam d h y =
        S₀.kernel (y, S₀.emb.edgePos j₀ k₀) * (S₀.graph.weight j₀ k₀ * S₀.synCurrent (ψ d) 0) := by
    intro d ψ y
    dsimp only [fieldFam]
    rw [FieldOscillatorSystem.delayedField, generatedField_apply]
    have hsoma : (∑ j : Fin n, S₀.kernel (y, S₀.emb.unitPos j) *
        ((S₀.withEdgeDelay j₀ k₀ d).delayedActivity 0
          (fun u v => if u = j₀ ∧ v = k₀ then ψ else 0)).1 j) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [FieldOscillatorSystem.delayedActivity, FieldOscillatorSystem.withEdgeDelay, hs0]
    have hedges :
        (∑ j : Fin n, ∑ k : Fin n, S₀.kernel (y, S₀.emb.edgePos j k) *
          (S₀.graph.weight j k * ((S₀.withEdgeDelay j₀ k₀ d).delayedActivity 0
            (fun u v => if u = j₀ ∧ v = k₀ then ψ else 0)).2 j k)) =
          S₀.kernel (y, S₀.emb.edgePos j₀ k₀) * (S₀.graph.weight j₀ k₀ * S₀.synCurrent (ψ d) 0) := by
      rw [Finset.sum_eq_single j₀]
      · rw [Finset.sum_eq_single k₀]
        · simp [FieldOscillatorSystem.delayedActivity, FieldOscillatorSystem.withEdgeDelay]
        · intro k _ hk
          simp [FieldOscillatorSystem.delayedActivity, FieldOscillatorSystem.withEdgeDelay,
            hk, hsynC0]
        · intro hnk; exact absurd (Finset.mem_univ k₀) hnk
      · intro j _ hj
        refine Finset.sum_eq_zero fun k _ => ?_
        simp [FieldOscillatorSystem.delayedActivity, FieldOscillatorSystem.withEdgeDelay,
          hj, hsynC0]
      · intro hnj; exact absurd (Finset.mem_univ j₀) hnj
    change (∑ j : Fin n, S₀.kernel (y, S₀.emb.unitPos j) *
        ((S₀.withEdgeDelay j₀ k₀ d).delayedActivity 0
          (fun u v => if u = j₀ ∧ v = k₀ then ψ else 0)).1 j) +
      (∑ j : Fin n, ∑ k : Fin n, S₀.kernel (y, S₀.emb.edgePos j k) *
        (S₀.graph.weight j k * ((S₀.withEdgeDelay j₀ k₀ d).delayedActivity 0
          (fun u v => if u = j₀ ∧ v = k₀ then ψ else 0)).2 j k)) = _
    rw [hsoma, hedges, zero_add]
  have heval_drive : ∀ (d : DelayWindow τ) (ψ : C(DelayWindow τ, ℝ)),
      let h : EdgeDelayState n τ := fun u v => if u = j₀ ∧ v = k₀ then ψ else 0
      driveFam d h = S₀.backAction (S₀.kernel (S₀.emb.unitPos i, S₀.emb.edgePos j₀ k₀) *
        (S₀.graph.weight j₀ k₀ * S₀.synCurrent (ψ d) 0)) 0 := by
    intro d ψ
    dsimp only [driveFam]
    unfold FieldOscillatorSystem.delayedDrive
    have hsyn : (∑ j : Fin n, (S₀.withEdgeDelay j₀ k₀ d).graph.weight j i *
        (S₀.withEdgeDelay j₀ k₀ d).synDrive ((0 : Fin n → ℝ) i)
          ((fun u v => if u = j₀ ∧ v = k₀ then ψ else 0) j i
            ((S₀.withEdgeDelay j₀ k₀ d).graph.delay j i))) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne_pair : ¬ (j = j₀ ∧ i = k₀) := fun hp => hik hp.2
      simp [FieldOscillatorSystem.withEdgeDelay, hne_pair, hsynD0]
    have hω' : (S₀.withEdgeDelay j₀ k₀ d).omega i = 0 := hω
    have hfield_eq := heval_field d ψ (S₀.emb.unitPos i)
    rw [hω', hsyn, zero_add, zero_add]
    change S₀.backAction (fieldFam d (fun u v => if u = j₀ ∧ v = k₀ then ψ else 0)
      (S₀.emb.unitPos i)) 0 = _
    rw [hfield_eq]
  have hlin_drive : LinearIndependent ℝ driveFam := by
    rw [linearIndependent_iff']
    intro s c hsum d₀ hd₀
    obtain ⟨ψ, hψ_d0, hψ_off⟩ := exists_delayWindow_bump_on_finset s hd₀ b
    let h_test : EdgeDelayState n τ := fun u v => if u = j₀ ∧ v = k₀ then ψ else 0
    have h0 := congrFun hsum h_test
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    rw [Finset.sum_eq_single d₀] at h0
    · rw [heval_drive d₀ ψ, hψ_d0] at h0
      exact (mul_eq_zero.mp h0).resolve_right hdrive_nz
    · intro d hd hne
      rw [heval_drive d ψ, hψ_off d hd hne, hsynC0, mul_zero, mul_zero, hF0, mul_zero]
    · intro hni; exact absurd hd₀ hni
  have hlin_field : LinearIndependent ℝ fieldFam := by
    rw [linearIndependent_iff']
    intro s c hsum d₀ hd₀
    obtain ⟨ψ, hψ_d0, hψ_off⟩ := exists_delayWindow_bump_on_finset s hd₀ b
    let h_test : EdgeDelayState n τ := fun u v => if u = j₀ ∧ v = k₀ then ψ else 0
    have h0 := congrArg (fun f : C(K, ℝ) => f (S₀.emb.unitPos i)) (congrFun hsum h_test)
    simp only [Finset.sum_apply, Pi.smul_apply, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
      ContinuousMap.coe_zero, Pi.zero_apply, smul_eq_mul] at h0
    rw [Finset.sum_eq_single d₀] at h0
    · rw [heval_field d₀ ψ (S₀.emb.unitPos i), hψ_d0] at h0
      exact (mul_eq_zero.mp h0).resolve_right hfield_nz
    · intro d hd hne
      rw [heval_field d ψ (S₀.emb.unitPos i), hψ_off d hd hne, hsynC0, mul_zero, mul_zero,
        mul_zero]
    · intro hni; exact absurd hd₀ hni
  exact ⟨hlin_drive, hlin_field,
    fun W hW => not_subset_finiteDimensional_of_linearIndependent_infinite hlin_drive W,
    fun W hW => not_subset_finiteDimensional_of_linearIndependent_infinite hlin_field W⟩

/-- **Continuum field-history lag family for `historyDrive` is linearly independent:**
As the field-history readout lag `d` ranges over `DelayWindow τ`, the family of functionals
`d ↦ (fun w : WholeState n K τ => S₀.historyDrive (fun _ => d) i w)` in
`WholeState n K τ → ℝ` is linearly independent over `ℝ` and hence not contained in any
finite-dimensional subspace. -/
theorem continuum_fieldLag_historyDrive_linearIndependent {n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {K : Type*} [TopologicalSpace K]
    (S₀ : FieldOscillatorSystem n τ K) (i : Fin n)
    (hω : S₀.omega i = 0) (hsynD0 : S₀.synDrive 0 0 = 0)
    (hF0 : S₀.backAction 0 0 = 0) {b : ℝ} (hFb : S₀.backAction b 0 ≠ 0) :
    let histFam : DelayWindow τ → (WholeState n K τ → ℝ) :=
      fun d w => S₀.historyDrive (fun _ => d) i w
    LinearIndependent ℝ histFam ∧
    (∀ W : Submodule ℝ (WholeState n K τ → ℝ), FiniteDimensional ℝ W →
      ¬ Set.range histFam ⊆ (W : Set (WholeState n K τ → ℝ))) := by
  have : Infinite (DelayWindow τ) := infinite_delayWindow hτ
  dsimp only
  let histFam : DelayWindow τ → (WholeState n K τ → ℝ) :=
    fun d w => S₀.historyDrive (fun _ => d) i w
  have hlin : LinearIndependent ℝ histFam := by
    rw [linearIndependent_iff']
    intro s c hsum d₀ hd₀
    obtain ⟨ψ, hψ_d0, hψ_off⟩ := exists_delayWindow_bump_on_finset s hd₀ b
    let Φ : FieldHistoryState K τ := ⟨fun p => ψ p.2, ψ.continuous.comp continuous_snd⟩
    let w_test : WholeState n K τ := (0, 0, Φ)
    have h0 := congrFun hsum w_test
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    have hev : ∀ d : DelayWindow τ, histFam d w_test = S₀.backAction (ψ d) 0 := by
      intro d
      simp [histFam, FieldOscillatorSystem.historyDrive, w_test, Φ, hω, hsynD0]
    rw [Finset.sum_eq_single d₀] at h0
    · rw [hev d₀, hψ_d0] at h0
      exact (mul_eq_zero.mp h0).resolve_right hFb
    · intro d hd hne
      rw [hev d, hψ_off d hd hne, hF0, mul_zero]
    · intro hni; exact absurd hd₀ hni
  exact ⟨hlin, fun W hW => not_subset_finiteDimensional_of_linearIndependent_infinite hlin W⟩

/-- For any nonempty `K` and `τ > 0`, the spatiotemporal domain `K × DelayWindow τ` has
infinitely many points (needing only `[Nonempty K]` and `τ > 0`, not an infinite `K`). -/
theorem infinite_prod_delayWindow {K : Type*} [Nonempty K] {τ : ℝ} (hτ : 0 < τ) :
    Infinite (K × DelayWindow τ) := by
  have : Infinite (DelayWindow τ) := infinite_delayWindow hτ
  exact Prod.infinite_of_right

/-- History state type property: `FieldHistoryState K τ = C(K × [-τ, 0], ℝ)` is
infinite-dimensional with strictly uncountable algebraic rank (`ℵ₀ < Module.rank`) for any
compact Hausdorff nonempty `K` and `τ > 0`. -/
theorem fieldHistoryState_infinite_dimensional {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [Nonempty K] {τ : ℝ} (hτ : 0 < τ) :
    ¬ FiniteDimensional ℝ (FieldHistoryState K τ) ∧
    Cardinal.aleph0 < Module.rank ℝ (FieldHistoryState K τ) := by
  have : Infinite (K × DelayWindow τ) := infinite_prod_delayWindow hτ
  exact ⟨not_finiteDimensional_continuousMap_of_infinite,
    aleph0_lt_rank_continuousMap_of_compact_infinite⟩

/-- History state type property: for `n ≥ 1` and `τ > 0`, `EdgeDelayState n τ` is
infinite-dimensional with strictly uncountable algebraic rank (`ℵ₀ < Module.rank`). -/
theorem edgeDelayState_infinite_dimensional {n : ℕ} (hn : 1 ≤ n) {τ : ℝ} (hτ : 0 < τ) :
    ¬ FiniteDimensional ℝ (EdgeDelayState n τ) ∧
    Cardinal.aleph0 < Module.rank ℝ (EdgeDelayState n τ) := by
  have : Infinite (DelayWindow τ) := infinite_delayWindow hτ
  let i0 : Fin n := ⟨0, hn⟩
  let proj : EdgeDelayState n τ →ₗ[ℝ] C(DelayWindow τ, ℝ) :=
    { toFun := fun h => h i0 i0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective proj := fun f => ⟨fun _ _ => f, rfl⟩
  let emb : C(DelayWindow τ, ℝ) →ₗ[ℝ] EdgeDelayState n τ :=
    { toFun := fun f _ _ => f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective emb := fun f g h => by
    have h0 := congrFun (congrFun h i0) i0
    simpa [emb] using h0
  refine ⟨fun hfin => not_finiteDimensional_continuousMap_of_infinite (K := DelayWindow τ)
      (Module.Finite.of_surjective proj hsurj), ?_⟩
  exact lt_of_lt_of_le
    (aleph0_lt_rank_continuousMap_of_compact_infinite (K := DelayWindow τ))
    (LinearMap.rank_le_of_injective emb hinj)

/-- History state type property: the product state type `WholeState n K τ` is
infinite-dimensional with strictly uncountable algebraic rank (`ℵ₀ < Module.rank`). -/
theorem wholeState_infinite_dimensional (n : ℕ) {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [Nonempty K] {τ : ℝ} (hτ : 0 < τ) :
    ¬ FiniteDimensional ℝ (WholeState n K τ) ∧
    Cardinal.aleph0 < Module.rank ℝ (WholeState n K τ) := by
  have hfield := fieldHistoryState_infinite_dimensional (K := K) hτ
  let proj : WholeState n K τ →ₗ[ℝ] FieldHistoryState K τ :=
    (LinearMap.snd ℝ (EdgeDelayState n τ) (FieldHistoryState K τ)).comp
      (LinearMap.snd ℝ (Fin n → ℝ) (EdgeDelayState n τ × FieldHistoryState K τ))
  have hsurj : Function.Surjective proj := fun φ => ⟨(0, 0, φ), rfl⟩
  let emb : FieldHistoryState K τ →ₗ[ℝ] WholeState n K τ :=
    (LinearMap.inr ℝ (Fin n → ℝ) (EdgeDelayState n τ × FieldHistoryState K τ)).comp
      (LinearMap.inr ℝ (EdgeDelayState n τ) (FieldHistoryState K τ))
  have hinj : Function.Injective emb := fun φ₁ φ₂ h => by
    have h2 := congrArg (fun x : WholeState n K τ => x.2.2) h
    simpa [emb] using h2
  refine ⟨fun hfin => hfield.1 (Module.Finite.of_surjective proj hsurj),
    lt_of_lt_of_le hfield.2 (LinearMap.rank_le_of_injective emb hinj)⟩

/-- No finite-dimensional linear stack (in particular no `ClockedLagState L N`), paired with
any decoder, can factor an injective map on the history state type `WholeState n K τ`. -/
theorem no_clocked_stack_factors_wholeState_drive {n L N : ℕ}
    {K α : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [Nonempty K]
    {τ : ℝ} (hτ : 0 < τ) {T : WholeState n K τ → α} (hT : Function.Injective T) :
    ¬ ∃ (P : WholeState n K τ →ₗ[ℝ] ClockedLagState L N) (Φ : ClockedLagState L N → α),
      ∀ s : WholeState n K τ, T s = Φ (P s) := by
  rintro ⟨P, Φ, hfac⟩
  have hP_inj : Function.Injective P := by
    intro s₁ s₂ hEq
    apply hT
    rw [hfac s₁, hfac s₂, hEq]
  exact (wholeState_infinite_dimensional n (K := K) hτ).1 (Module.Finite.of_injective P hP_inj)

/-- Explicit homeomorphism identifying `SpatialPatch d a b × DelayWindow τ` with the
`(d + 1)`-dimensional spatiotemporal box `SpatialPatch (d + 1) (Fin.snoc a (-τ)) (Fin.snoc b 0)`. -/
def spatialPatchProdDelayHomeomorph (d : ℕ) (a b : Fin d → ℝ) (τ : ℝ) :
    (SpatialPatch d a b × DelayWindow τ) ≃ₜ
      SpatialPatch (d + 1) (Fin.snoc (α := fun _ => ℝ) a (-τ)) (Fin.snoc (α := fun _ => ℝ) b 0) where
  toFun p :=
    ⟨Fin.snoc (α := fun _ => ℝ) p.1.1 p.2.1, fun i _ => by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]
        exact p.2.2
      · simp only [Fin.snoc_castSucc]
        exact p.1.2 j (Set.mem_univ j)⟩
  invFun q :=
    (⟨fun j => q.1 j.castSucc, fun j _ => by
        have hq := q.2 j.castSucc (Set.mem_univ _)
        simpa only [Fin.snoc_castSucc] using hq⟩,
     ⟨q.1 (Fin.last d), by
        have hq := q.2 (Fin.last d) (Set.mem_univ _)
        simpa only [Fin.snoc_last] using hq⟩)
  left_inv p := by
    ext j
    · simp [Fin.snoc_castSucc]
    · simp [Fin.snoc_last]
  right_inv q := by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Fin.snoc_last]
    · simp [Fin.snoc_castSucc]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      exact continuous_subtype_val.comp continuous_snd
    · simp only [Fin.snoc_castSucc]
      exact (continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.subtype_mk ?_ _
      exact continuous_pi fun j => (continuous_apply j.castSucc).comp continuous_subtype_val
    · refine Continuous.subtype_mk ?_ _
      exact (continuous_apply (Fin.last d)).comp continuous_subtype_val

/-- Concrete strictly positive spatiotemporal Lebesgue integral coupling on
`SpatialPatch d a b × DelayWindow τ`, obtained by pulling back
`CouplingSpace.spatialIntegralCoupling` along `spatialPatchProdDelayHomeomorph`. -/
noncomputable def spatiotemporalIntegralCoupling {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) {τ : ℝ} (hτ : 0 < τ) :
    StrictlyPositiveCoupling (SpatialPatch d a b × DelayWindow τ) := by
  let e := spatialPatchProdDelayHomeomorph d a b τ
  let a' : Fin (d + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) a (-τ)
  let b' : Fin (d + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) b 0
  have hab' : ∀ i : Fin (d + 1), a' i < b' i := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [a', b', Fin.snoc_last]; linarith
    · simp only [a', b', Fin.snoc_castSucc]; exact hab j
  let I := spatialIntegralCoupling hab' (uniformSpatialKernel (d + 1) a' b') (fun _ => by
    change (0 : ℝ) < 1; norm_num)
  let pullback : C(SpatialPatch d a b × DelayWindow τ, ℝ) →ₗ[ℝ]
      C(SpatialPatch (d + 1) a' b', ℝ) :=
    { toFun := fun f => f.comp ⟨e.symm, e.symm.continuous⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact
    { eval := I.eval.comp pullback
      strictly_pos := fun f hf0 ⟨x₀, hx₀⟩ =>
        I.strictly_pos (pullback f)
          (fun y => hf0 (e.symm y))
          ⟨e x₀, by
            change 0 < f (e.symm (e x₀))
            simpa [Homeomorph.symm_apply_apply] using hx₀⟩ }

/-- **Theorem 5 (`T5_history_state_and_continuum_delay_dimension`):**
For any compact Hausdorff space `K` with `Infinite K` (note: the history-type clauses need
only `[Nonempty K]` and `0 < τ`), any `n ≥ 2`, `d ≥ 1`, `τ > 0`, and nondegenerate
`SpatialPatch d a b`:
1. **Finite-rank instantaneous image:** For every `(G, g, emb)`, the instantaneous image
   `LinearMap.range (generatedField G g emb) ⊆ C(K, ℝ)` is finite-dimensional with
   `Module.finrank ≤ n + n²` (and every `S.field θ` and `S.delayedField θ h` stays in this
   same `≤ (n + n²)`-dimensional spatial subspace).
2. **History state type property:** `WholeState n K τ`, `EdgeDelayState n τ`, and
   `FieldHistoryState K τ` are infinite-dimensional (`ℵ₀ < Module.rank`).
3. **Activity-history dimension and continuum-delay operator families:**
   - (a) **Activity-history dimension:** For any positive kernel `G > 0` and any `(g, emb)`,
     the generated spatiotemporal field-history image
     `LinearMap.range (generatedFieldHistory G g emb) ⊆ FieldHistoryState K τ` is NOT
     contained in any finite-dimensional subspace (`ℵ₀ < Module.rank`), inheriting its
     infinite dimension from somatic activity histories in `GraphActivityHistory n τ`
     (`generatedFieldHistory` acts pointwise in time and does not read `graph.delay`).
   - (b) **Delay-operator family:** As the conduction delay `d ∈ DelayWindow τ` on an active
     edge ranges over the continuum `[-τ, 0]`, there is a closed-loop system family
     `d ↦ S₀.withEdgeDelay i0 i1 d` (with fixed weights, embedding, positive kernel, and
     nonlinear nonconstant-gain back-action) whose delayed-drive operator family in
     `EdgeDelayState n τ → ℝ` AND delayed-field operator family in
     `EdgeDelayState n τ → C(K, ℝ)` are each linearly independent over `DelayWindow τ` and
     NOT contained in any finite-dimensional subspace (while each spatial `delayedField`
     still lies in the rank-`≤ n + n²` image).
   - (c) **Field-lag operator family:** Likewise, as the field-history lag `d ∈ DelayWindow τ`
     ranges over `[-τ, 0]`, the `historyDrive` operator family in `WholeState n K τ → ℝ` is
     linearly independent and NOT contained in any finite-dimensional subspace.
4. **Function-space grid and clocked-stack corollaries:** On the continuous history spaces
   `FieldHistoryState`, `EdgeDelayState`, and `WholeState`, no finite sensor/time grid
   determines a strictly positive coupling functional, and no finite clocked lag stack
   factors an injective map on `WholeState n K τ`. -/
theorem T5_history_state_and_continuum_delay_dimension {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    {τ : ℝ} (hτ : 0 < τ) {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (K : Type*) [TopologicalSpace K] [CompactSpace K] [T2Space K] [Infinite K] :
    -- (1) Instantaneous generatedField has rank ≤ n + n²
    (∀ (G : C(K × K, ℝ)) (g : WiringGraph n τ) (emb : SpatialEmbedding n K),
      FiniteDimensional ℝ (LinearMap.range (generatedField G g emb)) ∧
      Module.finrank ℝ (LinearMap.range (generatedField G g emb)) ≤ n + n ^ 2) ∧
    -- (2) History state type is infinite-dimensional
    (¬ FiniteDimensional ℝ (WholeState n K τ) ∧
     Cardinal.aleph0 < Module.rank ℝ (WholeState n K τ) ∧
     ¬ FiniteDimensional ℝ (EdgeDelayState n τ) ∧
     ¬ FiniteDimensional ℝ (FieldHistoryState K τ)) ∧
    -- (3a) Generated spatiotemporal field-history image is not in any finite-dim subspace
    (∀ (G : C(K × K, ℝ)), (∀ y z, 0 < G (y, z)) →
      ∀ (g : WiringGraph n τ) (emb : SpatialEmbedding n K),
        ¬ FiniteDimensional ℝ (LinearMap.range (generatedFieldHistory G g emb)) ∧
        Cardinal.aleph0 < Module.rank ℝ (LinearMap.range (generatedFieldHistory G g emb)) ∧
        (∀ W : Submodule ℝ (FieldHistoryState K τ), FiniteDimensional ℝ W →
          ¬ ((LinearMap.range (generatedFieldHistory G g emb) : Set (FieldHistoryState K τ)) ⊆
            (W : Set (FieldHistoryState K τ))))) ∧
    -- (3b, 3c) Continuum-delay delayedDrive, delayedField, and historyDrive images are
    -- linearly independent and not contained in any finite-dimensional subspace
    (∃ (S₀ : FieldOscillatorSystem n τ K) (i j₀ k₀ : Fin n),
      (∀ W : Submodule ℝ (EdgeDelayState n τ → ℝ), FiniteDimensional ℝ W →
        ¬ Set.range (fun d : DelayWindow τ => fun h : EdgeDelayState n τ =>
            (S₀.withEdgeDelay j₀ k₀ d).delayedDrive i 0 h) ⊆
          (W : Set (EdgeDelayState n τ → ℝ))) ∧
      (∀ W : Submodule ℝ (EdgeDelayState n τ → C(K, ℝ)), FiniteDimensional ℝ W →
        ¬ Set.range (fun d : DelayWindow τ => fun h : EdgeDelayState n τ =>
            (S₀.withEdgeDelay j₀ k₀ d).delayedField 0 h) ⊆
          (W : Set (EdgeDelayState n τ → C(K, ℝ)))) ∧
      (∀ W : Submodule ℝ (WholeState n K τ → ℝ), FiniteDimensional ℝ W →
        ¬ Set.range (fun d : DelayWindow τ => fun w : WholeState n K τ =>
            S₀.historyDrive (fun _ => d) i w) ⊆
          (W : Set (WholeState n K τ → ℝ)))) ∧
    -- (4) History-space sensor-grid and clocked-stack corollaries
    ((∀ (I : StrictlyPositiveCoupling (K × DelayWindow τ)) (S : Finset (K × DelayWindow τ)),
        ¬ ∃ Φ : (S → ℝ) → ℝ, ∀ φ : FieldHistoryState K τ, I.eval φ = Φ (fun s => φ s.1)) ∧
      (∀ (S : Finset (SpatialPatch d a b × DelayWindow τ)),
        ¬ ∃ Φ : (S → ℝ) → ℝ,
          ∀ φ : FieldHistoryState (SpatialPatch d a b) τ,
            (spatiotemporalIntegralCoupling hab hτ).eval φ = Φ (fun s => φ s.1)) ∧
      (∀ (w : C(DelayWindow τ, ℝ)) (hw : ∀ s, 0 < w s) (S : Finset (DelayWindow τ)),
        ¬ ∃ Φ : (S → ℝ) → ℝ,
          ∀ h : EdgeDelayState n τ,
            (delayIntegralCoupling hτ w hw).eval (h ⟨0, by omega⟩ ⟨0, by omega⟩) =
              Φ (fun s => h ⟨0, by omega⟩ ⟨0, by omega⟩ s.1)) ∧
      (∀ (L N : ℕ) {α : Type*} (T : WholeState n K τ → α), Function.Injective T →
        ¬ ∃ (P : WholeState n K τ →ₗ[ℝ] ClockedLagState L N) (Φ : ClockedLagState L N → α),
          ∀ s : WholeState n K τ, T s = Φ (P s))) := by
  have : Infinite (K × DelayWindow τ) := infinite_prod_delayWindow hτ
  have : CompactSpace (SpatialPatch d a b) := compactSpace_spatialPatch a b
  have : Infinite (SpatialPatch d a b) := infinite_spatialPatch hd hab
  have : Infinite (SpatialPatch d a b × DelayWindow τ) := infinite_prod_delayWindow hτ
  have : Infinite (DelayWindow τ) := infinite_delayWindow hτ
  obtain ⟨p, _, G, _, hGpos, _, _, _⟩ := exists_positive_separating_kernel (K := K)
  refine ⟨fun G g emb => generatedField_range_finrank_le G g emb,
    ⟨(wholeState_infinite_dimensional n (K := K) hτ).1,
     (wholeState_infinite_dimensional n (K := K) hτ).2,
     (edgeDelayState_infinite_dimensional (by omega) hτ).1,
     (fieldHistoryState_infinite_dimensional (K := K) hτ).1⟩,
    fun G hGpos g emb =>
      generatedFieldHistory_range_infinite_dimensional hτ G g emb (j₀ := ⟨0, by omega⟩)
        (y₀ := p) (hGpos _ _).ne',
    ?_,
    ⟨fun I S => no_finite_grid_determines_coupling I S,
     fun S => no_finite_grid_determines_coupling (spatiotemporalIntegralCoupling hab hτ) S,
     ?_,
     fun L N α T hT => no_clocked_stack_factors_wholeState_drive hτ hT⟩⟩
  · let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    let d0 : DelayWindow τ := ⟨0, Set.right_mem_Icc.mpr (by linarith)⟩
    let S₀ : FieldOscillatorSystem n τ K :=
      { graph := { weight := fun j k => if j = i0 ∧ k = i1 then 1 else 0
                   delay := fun _ _ => d0 }
        emb := ⟨fun _ => p, fun _ _ => p⟩
        kernel := G
        omega := fun _ => 0
        somaCurrent := fun x => (Real.sin x) ^ 2
        synCurrent := fun x _ => (Real.sin x) ^ 2
        synDrive := fun x y => Real.sin (y - x)
        backAction := fun φ θ_i => φ + (1 + (Real.sin θ_i) ^ 2) * φ ^ 2 }
    have hfield_nz : S₀.kernel (S₀.emb.unitPos i0, S₀.emb.edgePos i0 i1) *
        (S₀.graph.weight i0 i1 * S₀.synCurrent (Real.pi / 2) 0) ≠ 0 := by
      simp only [S₀, Real.sin_pi_div_two, one_pow, mul_one, and_self, ↓reduceIte]
      exact (hGpos _ _).ne'
    have hdrive_nz : S₀.backAction (S₀.kernel (S₀.emb.unitPos i0, S₀.emb.edgePos i0 i1) *
        (S₀.graph.weight i0 i1 * S₀.synCurrent (Real.pi / 2) 0)) 0 ≠ 0 := by
      simp only [S₀, Real.sin_pi_div_two, Real.sin_zero, one_pow, mul_one, and_self, ↓reduceIte]
      have hg : 0 < G (p, p) := hGpos p p
      have hpos : 0 < G (p, p) + (1 + (0 : ℝ) ^ 2) * G (p, p) ^ 2 := by positivity
      exact hpos.ne'
    have hcd := continuum_delay_drive_and_field_linearIndependent hτ S₀ h01 rfl
      (by simp [S₀, Real.sin_zero]) (by simp [S₀, Real.sin_zero])
      (by simp [S₀, Real.sin_zero]) (by simp [S₀, Real.sin_zero])
      hfield_nz hdrive_nz
    have hhl := continuum_fieldLag_historyDrive_linearIndependent hτ S₀ i0 rfl
      (by simp [S₀, Real.sin_zero]) (by simp [S₀, Real.sin_zero]) (b := 1)
      (by simp [S₀, Real.sin_zero])
    exact ⟨S₀, i0, i0, i1, hcd.2.2.1, hcd.2.2.2, hhl.2⟩
  · intro w hw S
    rintro ⟨Φ, hΦ⟩
    apply no_finite_grid_determines_coupling (delayIntegralCoupling hτ w hw) S
    refine ⟨Φ, fun f => ?_⟩
    exact hΦ (fun _ _ => f)

/-! ## Section 7: Standalone Algebraic Link to `Unification.Clocks` (Moved Out of Theorem 3)

The results in this section are standalone algebraic facts about complex phase-ratio matrices
`X p q = exp(I * (θ p - θ q))` and `Unification.Clocks.triangle`. They do **not** use
`FieldOscillatorSystem.field` or `FieldOscillatorSystem.drive` and are deliberately separated
from Theorem 3. -/

/-- Multiplicative unit-circle `ClockShift (Fin n) ℂ` induced by independent real
phase-origin shifts `δ : Fin n → ℝ`, sending `m ↦ exp(I * δ m)`. -/
noncomputable def phaseUnitShift {n : ℕ} (δ : Fin n → ℝ) : ClockShift (Fin n) ℂ :=
  fun m => Units.mk0 (Complex.exp (Complex.I * (δ m : ℂ))) (Complex.exp_ne_zero _)

/-- Pairwise complex phase-ratio matrix `X p q = exp(I * (θ p - θ q))` (always nonzero). -/
noncomputable def phaseRatio {n : ℕ} (θ : Fin n → ℝ) : NonzeroPairData (Fin n) ℂ :=
  ⟨fun p q => Complex.exp (Complex.I * ((θ p - θ q : ℝ) : ℂ)),
   fun _ _ => Complex.exp_ne_zero _⟩

/-- Shifting oscillator phase origins `θ m ↦ θ m + δ m` acts on `phaseRatio θ` by
`Unification.Clocks.shiftActionNZ (phaseUnitShift δ)`. -/
theorem phaseRatio_shift_eq_clockShift {n : ℕ} (θ δ : Fin n → ℝ) :
    phaseRatio (fun m => θ m + δ m) = shiftActionNZ (phaseUnitShift δ) (phaseRatio θ) := by
  apply Subtype.ext
  funext p q
  simp only [phaseRatio, shiftActionNZ, shiftAction, phaseUnitShift, Units.val_mk0]
  rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Three-way product of pairwise phase entries along three directed edges `e₁, e₂, e₃`. -/
def threeWayPhaseProd {n : ℕ} (X : PairData (Fin n) ℂ) (e₁ e₂ e₃ : Fin n × Fin n) : ℂ :=
  X e₁.1 e₁.2 * X e₂.1 e₂.2 * X e₃.1 e₃.2

/-- Three directed edges form a closed directed triangle (`e₁.2 = e₂.1, e₂.2 = e₃.1, e₃.2 = e₁.1`
or the swapped order `e₁.2 = e₃.1, e₃.2 = e₂.1, e₂.2 = e₁.1`). -/
def IsClosedTriangle {n : ℕ} (e₁ e₂ e₃ : Fin n × Fin n) : Prop :=
  (e₁.2 = e₂.1 ∧ e₂.2 = e₃.1 ∧ e₃.2 = e₁.1) ∨
  (e₁.2 = e₃.1 ∧ e₃.2 = e₂.1 ∧ e₂.2 = e₁.1)

/-- Net out-degree minus in-degree of the three directed edges `(e₁, e₂, e₃)` at vertex `v`. -/
def threeEdgeNetDeg {n : ℕ} (e₁ e₂ e₃ : Fin n × Fin n) (v : Fin n) : ℤ :=
  (if e₁.1 = v then 1 else 0) - (if e₁.2 = v then 1 else 0) +
  (if e₂.1 = v then 1 else 0) - (if e₂.2 = v then 1 else 0) +
  (if e₃.1 = v then 1 else 0) - (if e₃.2 = v then 1 else 0)

private theorem ite_one_zero_bounds (P : Prop) [Decidable P] :
    (0 : ℤ) ≤ (if P then 1 else 0) ∧ (if P then 1 else 0) ≤ 1 := by
  split_ifs <;> omega

private theorem threeEdgeNetDeg_bounds {n : ℕ} (e₁ e₂ e₃ : Fin n × Fin n) (v : Fin n) :
    -3 ≤ threeEdgeNetDeg e₁ e₂ e₃ v ∧ threeEdgeNetDeg e₁ e₂ e₃ v ≤ 3 := by
  unfold threeEdgeNetDeg
  have h1 := ite_one_zero_bounds (e₁.1 = v)
  have h2 := ite_one_zero_bounds (e₁.2 = v)
  have h3 := ite_one_zero_bounds (e₂.1 = v)
  have h4 := ite_one_zero_bounds (e₂.2 = v)
  have h5 := ite_one_zero_bounds (e₃.1 = v)
  have h6 := ite_one_zero_bounds (e₃.2 = v)
  omega

private theorem closedTriangle_of_netDeg_zero {n : ℕ} {e₁ e₂ e₃ : Fin n × Fin n}
    (h1 : e₁.1 ≠ e₁.2) (h2 : e₂.1 ≠ e₂.2) (h3 : e₃.1 ≠ e₃.2)
    (hdeg : ∀ v : Fin n, threeEdgeNetDeg e₁ e₂ e₃ v = 0) :
    IsClosedTriangle e₁ e₂ e₃ := by
  rcases e₁ with ⟨a, b⟩
  rcases e₂ with ⟨c, d⟩
  rcases e₃ with ⟨e, f⟩
  dsimp only at h1 h2 h3
  unfold IsClosedTriangle
  dsimp only
  have hsrc_needs_tgt : ∀ v : Fin n, (a = v ∨ c = v ∨ e = v) → b = v ∨ d = v ∨ f = v := by
    intro v hsrc
    by_contra htgt
    push Not at htgt
    have hv := hdeg v
    unfold threeEdgeNetDeg at hv
    dsimp only at hv
    simp only [htgt.1, htgt.2.1, htgt.2.2, ↓reduceIte] at hv
    have ha0 := ite_one_zero_bounds (a = v)
    have hc0 := ite_one_zero_bounds (c = v)
    have he0 := ite_one_zero_bounds (e = v)
    rcases hsrc with rfl | rfl | rfl <;> simp only [↓reduceIte] at hv <;> omega
  have htgt_needs_src : ∀ v : Fin n, (b = v ∨ d = v ∨ f = v) → a = v ∨ c = v ∨ e = v := by
    intro v htgt
    by_contra hsrc
    push Not at hsrc
    have hv := hdeg v
    unfold threeEdgeNetDeg at hv
    dsimp only at hv
    simp only [hsrc.1, hsrc.2.1, hsrc.2.2, ↓reduceIte] at hv
    have hb0 := ite_one_zero_bounds (b = v)
    have hd0 := ite_one_zero_bounds (d = v)
    have hf0 := ite_one_zero_bounds (f = v)
    rcases htgt with rfl | rfl | rfl <;> simp only [↓reduceIte] at hv <;> omega
  have hno_cancel : ∀ x y u w : Fin n, u ≠ w →
      ((if x = u then (1 : ℤ) else 0) - (if y = u then 1 else 0) +
       (if u = u then 1 else 0) - (if w = u then 1 else 0) +
       (if y = u then 1 else 0) - (if x = u then 1 else 0)) ≠ 0 := by
    intro x y u w huw
    simp only [Ne.symm huw, ↓reduceIte]
    omega
  have ha_tgt : d = a ∨ f = a := by
    rcases hsrc_needs_tgt a (Or.inl rfl) with hba | hda | hfa
    · exact absurd hba.symm h1
    · exact Or.inl hda
    · exact Or.inr hfa
  have hb_src : c = b ∨ e = b := by
    rcases htgt_needs_src b (Or.inl rfl) with hab | hcb | heb
    · exact absurd hab h1
    · exact Or.inl hcb
    · exact Or.inr heb
  rcases ha_tgt with hda | hfa <;> rcases hb_src with hcb | heb
  · have he := hdeg e
    unfold threeEdgeNetDeg at he
    dsimp only at he
    rw [hda, hcb] at he
    have hcontra :
        (if a = e then (1 : ℤ) else 0) - (if b = e then 1 else 0) +
        (if b = e then 1 else 0) - (if a = e then 1 else 0) +
        (if e = e then 1 else 0) - (if f = e then 1 else 0) = 0 := he
    simp only [Ne.symm h3, ↓reduceIte] at hcontra
    omega
  · right
    refine ⟨heb.symm, ?_, hda⟩
    have hf := hdeg f
    unfold threeEdgeNetDeg at hf
    dsimp only at hf
    rw [hda, heb] at hf
    by_contra hne
    simp only [Ne.symm hne, ↓reduceIte] at hf
    omega
  · left
    refine ⟨hcb.symm, ?_, hfa⟩
    have hd := hdeg d
    unfold threeEdgeNetDeg at hd
    dsimp only at hd
    rw [hfa, hcb] at hd
    by_contra hne
    simp only [Ne.symm hne, ↓reduceIte] at hd
    omega
  · have hc := hdeg c
    unfold threeEdgeNetDeg at hc
    dsimp only at hc
    rw [hfa, heb] at hc
    exact absurd hc (hno_cancel a b c d h2)

/-- **Standalone `Unification.Clocks` theorem (independent of `field` and `drive`):**
For any three non-self directed edges `e₁, e₂, e₃`:
1. `threeWayPhaseProd` survives all independent real phase-origin shifts `θ m ↦ θ m + δ m`
   if and only if it is invariant under all `Unification.Clocks.ClockShift (Fin n) ℂ`
   (`ShiftInvariantAll`), if and only if `IsClosedTriangle e₁ e₂ e₃`.
2. On every closed triangle, `threeWayPhaseProd X e₁ e₂ e₃` equals
   `Unification.Clocks.triangle X _ _ _`. -/
theorem threeWayPhaseProd_invariant_iff_closedTriangle {n : ℕ}
    {e₁ e₂ e₃ : Fin n × Fin n}
    (h1 : e₁.1 ≠ e₁.2) (h2 : e₂.1 ≠ e₂.2) (h3 : e₃.1 ≠ e₃.2) :
    ((∀ θ δ : Fin n → ℝ,
        threeWayPhaseProd (phaseRatio (fun m => θ m + δ m)).1 e₁ e₂ e₃ =
          threeWayPhaseProd (phaseRatio θ).1 e₁ e₂ e₃) ↔
      IsClosedTriangle e₁ e₂ e₃) ∧
    (ShiftInvariantAll (fun X : PairData (Fin n) ℂ => threeWayPhaseProd X e₁ e₂ e₃) ↔
      IsClosedTriangle e₁ e₂ e₃) ∧
    (IsClosedTriangle e₁ e₂ e₃ →
      ∀ X : PairData (Fin n) ℂ,
        threeWayPhaseProd X e₁ e₂ e₃ = triangle X e₁.1 e₂.1 e₃.1 ∨
        threeWayPhaseProd X e₁ e₂ e₃ = triangle X e₁.1 e₃.1 e₂.1) := by
  have htri_to_shift :
      IsClosedTriangle e₁ e₂ e₃ →
        ShiftInvariantAll (fun X : PairData (Fin n) ℂ => threeWayPhaseProd X e₁ e₂ e₃) := by
    rintro (⟨h12, h23, h31⟩ | ⟨h13, h32, h21⟩) u X
    · have heq : ∀ Y : PairData (Fin n) ℂ,
          threeWayPhaseProd Y e₁ e₂ e₃ = triangle Y e₁.1 e₂.1 e₃.1 := fun Y => by
        simp [threeWayPhaseProd, triangle, h12, h23, h31]
      change threeWayPhaseProd (shiftAction u X) e₁ e₂ e₃ = threeWayPhaseProd X e₁ e₂ e₃
      rw [heq, heq]
      exact triangle_shiftAction u X e₁.1 e₂.1 e₃.1
    · have heq : ∀ Y : PairData (Fin n) ℂ,
          threeWayPhaseProd Y e₁ e₂ e₃ = triangle Y e₁.1 e₃.1 e₂.1 := fun Y => by
        simp only [threeWayPhaseProd, triangle, h13, h32, h21]
        ring
      change threeWayPhaseProd (shiftAction u X) e₁ e₂ e₃ = threeWayPhaseProd X e₁ e₂ e₃
      rw [heq, heq]
      exact triangle_shiftAction u X e₁.1 e₃.1 e₂.1
  have hshift_to_real :
      ShiftInvariantAll (fun X : PairData (Fin n) ℂ => threeWayPhaseProd X e₁ e₂ e₃) →
        ∀ θ δ : Fin n → ℝ,
          threeWayPhaseProd (phaseRatio (fun m => θ m + δ m)).1 e₁ e₂ e₃ =
            threeWayPhaseProd (phaseRatio θ).1 e₁ e₂ e₃ := by
    intro hinv θ δ
    have hact := congrArg Subtype.val (phaseRatio_shift_eq_clockShift θ δ)
    rw [hact]
    exact hinv (phaseUnitShift δ) (phaseRatio θ).1
  have hreal_to_tri :
      (∀ θ δ : Fin n → ℝ,
        threeWayPhaseProd (phaseRatio (fun m => θ m + δ m)).1 e₁ e₂ e₃ =
          threeWayPhaseProd (phaseRatio θ).1 e₁ e₂ e₃) →
      IsClosedTriangle e₁ e₂ e₃ := by
    intro hinv
    apply closedTriangle_of_netDeg_zero h1 h2 h3
    intro v
    let δ : Fin n → ℝ := fun m => if m = v then Real.pi / 4 else 0
    have hδ_eq : ∀ m : Fin n,
        (δ m : ℂ) = (if m = v then (1 : ℂ) else 0) * ((Real.pi / 4 : ℝ) : ℂ) := by
      intro m
      by_cases hm : m = v <;> simp [δ, hm]
    have hcast :
        ((threeEdgeNetDeg e₁ e₂ e₃ v : ℤ) : ℂ) =
          (if e₁.1 = v then (1 : ℂ) else 0) - (if e₁.2 = v then 1 else 0) +
          (if e₂.1 = v then 1 else 0) - (if e₂.2 = v then 1 else 0) +
          (if e₃.1 = v then 1 else 0) - (if e₃.2 = v then 1 else 0) := by
      unfold threeEdgeNetDeg
      simp only [Int.cast_add, Int.cast_sub, apply_ite (Int.cast (R := ℂ)),
        Int.cast_one, Int.cast_zero]
    have heq := hinv (fun _ => 0) δ
    have hrhs : threeWayPhaseProd (phaseRatio (fun _ => 0)).1 e₁ e₂ e₃ = 1 := by
      simp [threeWayPhaseProd, phaseRatio]
    rw [hrhs] at heq
    have hlhs :
        threeWayPhaseProd (phaseRatio (fun m => (0 : ℝ) + δ m)).1 e₁ e₂ e₃ =
          Complex.exp (Complex.I * (((threeEdgeNetDeg e₁ e₂ e₃ v : ℤ) : ℂ) * ((Real.pi / 4 : ℝ) : ℂ))) := by
      simp only [threeWayPhaseProd, phaseRatio, zero_add]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      rw [hcast, Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_sub,
        hδ_eq e₁.1, hδ_eq e₁.2, hδ_eq e₂.1, hδ_eq e₂.2, hδ_eq e₃.1, hδ_eq e₃.2]
      ring
    rw [hlhs, Complex.exp_eq_one_iff] at heq
    rcases heq with ⟨m, hm⟩
    have him := congrArg Complex.im hm
    simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, one_mul, mul_zero, sub_zero, add_zero, zero_add] at him
    have hmul : (threeEdgeNetDeg e₁ e₂ e₃ v : ℝ) * (Real.pi / 4) = (m : ℝ) * (2 * Real.pi) := by
      linarith
    have hpi_ne : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    have hrat : (threeEdgeNetDeg e₁ e₂ e₃ v : ℝ) = (8 * m : ℤ) := by
      push_cast
      have : ((threeEdgeNetDeg e₁ e₂ e₃ v : ℝ) - 8 * (m : ℝ)) * Real.pi = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · linarith
      · exact absurd h0 hpi_ne
    have hint : threeEdgeNetDeg e₁ e₂ e₃ v = 8 * m := by exact_mod_cast hrat
    have ⟨hlo, hhi⟩ := threeEdgeNetDeg_bounds e₁ e₂ e₃ v
    omega
  refine ⟨⟨hreal_to_tri, fun h => hshift_to_real (htri_to_shift h)⟩,
    ⟨fun h => hreal_to_tri (hshift_to_real h), htri_to_shift⟩, ?_⟩
  rintro (⟨h12, h23, h31⟩ | ⟨h13, h32, h21⟩) X
  · left; simp [threeWayPhaseProd, triangle, h12, h23, h31]
  · right; simp only [threeWayPhaseProd, triangle, h13, h32, h21]; ring

/-! ## Section 8: Headline Synthesis (Theorems 1–5) -/

/-- **Headline synthesis (`field_oscillators_headline`):** Unites the restated Theorems 1–5:
1. **T1 (Embedding changes `φ`):** No function of `(graph, activity)` alone determines
   `generatedField (ephapticKernel d a b)` across embeddings (zero-edge-current witness).
2. **T2 (Corollary — positive kernel + monotone `F`):** On `emptyWiringGraph` with
   `ephapticKernel d a b`, every distinct pair `(j, i)` is `EffectivelyCoupled` despite zero
   graph edges.
3. **T3 (Genuine three-body drive):** With nonlinear back-action and nonconstant gain
   `β(θ_i) = 1 + (sin θ_i)²`, `quadraticFieldLoopSystem` has nonzero third-order mixed
   difference and is neither `IsAllPairsDrive` nor `IsAllPairsOrderedDrive`.
4. **T4 (Sensitivity of `delayedDrive` + connectome equivalence for instantaneous `drive`):**
   No function of `WiringGraph n τ` determines `S.delayedDrive`, no function of `graph.weight`
   alone determines `S.delayedDrive` (varying delays changes `delayedDrive`), and two strictly
   distinct connectomes (`S₁.graph.weight ≠ S₂.graph.weight`) yield identical instantaneous
   `S₁.drive = S₂.drive` via a witness (`distinct_connectomes_same_instantaneous_drive`) that
   also moves the spatial embedding (`S₁.emb ≠ S₂.emb`) and sets `synCurrent = 0` with linear
   back-action `F(φ, θ_i) = φ` (same embedding, and the same whole, are not shown).
5. **T5 (Finite-rank instantaneous field vs. infinite-dimensional history space and
   continuum-delay operator family):** Instantaneous `generatedField` has `finrank ≤ n + n²`;
   `WholeState n K τ` is infinite-dimensional (`ℵ₀ < Module.rank`, with the activity-history
   dimension of `LinearMap.range (generatedFieldHistory G g emb)` proved in `T5`); and as
   conduction delays range over `DelayWindow τ`, the delayed-drive operator family in
   `EdgeDelayState n τ → ℝ` is not contained in any finite-dimensional subspace. -/
theorem field_oscillators_headline {n d : ℕ} (hn : 3 ≤ n) (hd : 1 ≤ d)
    {τ : ℝ} (hτ : 0 < τ) {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (emb : SpatialEmbedding n (SpatialPatch d a b))
    (K : Type*) [TopologicalSpace K] [CompactSpace K] [T2Space K] [Infinite K] :
    -- T1: Embedding changes φ
    (¬ ∃ Φ : WiringGraph n τ → GraphActivity n → C(SpatialPatch d a b, ℝ),
      ∀ (e : SpatialEmbedding n (SpatialPatch d a b)) (g : WiringGraph n τ)
        (act : GraphActivity n),
        Φ g act = generatedField (ephapticKernel d a b) g e act) ∧
    -- T2 (Corollary): Positive kernel + monotone F couple zero-edge graph
    (let S := sparseGraphDenseFieldSystem n hτ emb (ephapticKernel d a b)
     (∀ j i : Fin n, ¬ HasEdge S.graph j i) ∧
     (∀ j i : Fin n, j ≠ i → EffectivelyCoupled S j i)) ∧
    -- T3: Nonconstant-gain quadratic loop is genuinely three-body (not all-pairs)
    (let S := quadraticFieldLoopSystem hτ emb
     let i0 : Fin n := ⟨0, by omega⟩
     ¬ IsAllPairsDrive (S.drive i0) ∧ ¬ IsAllPairsOrderedDrive i0 (S.drive i0)) ∧
    -- T4: delayedDrive is sensitive to embedding, F, and delays; distinct connectomes share
    -- instantaneous drive via a witness that also moves the embedding and sets `synCurrent = 0`
    -- with linear `F` (same embedding, and the same whole, are not shown)
    ((¬ ∃ Φ : WiringGraph n τ → (Fin n → (Fin n → ℝ) → EdgeDelayState n τ → ℝ),
        ∀ S : FieldOscillatorSystem n τ K, Φ S.graph = S.delayedDrive) ∧
      (¬ ∃ Φ : (Fin n → Fin n → ℝ) → (Fin n → (Fin n → ℝ) → EdgeDelayState n τ → ℝ),
        ∀ S : FieldOscillatorSystem n τ K, Φ S.graph.weight = S.delayedDrive) ∧
      (∃ S₁ S₂ : FieldOscillatorSystem n τ K,
        S₁.graph ≠ S₂.graph ∧ S₁.graph.weight ≠ S₂.graph.weight ∧ S₁.drive = S₂.drive)) ∧
    -- T5: Instantaneous field has rank ≤ n + n², while WholeState is infinite-dimensional
    -- and the continuum-delay delayedDrive operator family is not contained in any
    -- finite-dimensional subspace
    ((∀ (G : C(K × K, ℝ)) (g : WiringGraph n τ) (e : SpatialEmbedding n K),
        Module.finrank ℝ (LinearMap.range (generatedField G g e)) ≤ n + n ^ 2) ∧
      ¬ FiniteDimensional ℝ (WholeState n K τ) ∧
      Cardinal.aleph0 < Module.rank ℝ (WholeState n K τ) ∧
      (∃ (S₀ : FieldOscillatorSystem n τ K) (i j₀ k₀ : Fin n),
        ∀ W : Submodule ℝ (EdgeDelayState n τ → ℝ), FiniteDimensional ℝ W →
          ¬ Set.range (fun d : DelayWindow τ => fun h : EdgeDelayState n τ =>
              (S₀.withEdgeDelay j₀ k₀ d).delayedDrive i 0 h) ⊆
            (W : Set (EdgeDelayState n τ → ℝ)))) := by
  have h1 := T1_embedding_changes_field (n := n) (by omega) hd hτ hab K
  have h2 := (T2_corollary_field_couples_no_inEdges n hτ (K := SpatialPatch d a b)).2
    emb (ephapticKernel d a b) (fun y z => ephapticKernel_pos y z)
  have h3 := T3_nonlinear_nonconstant_gain_three_body hn hτ emb
  have h4 := T4_drive_sensitivity_and_connectome_equivalence (n := n) (by omega) hτ K
  have h5 := T5_history_state_and_continuum_delay_dimension.{_, 0} (n := n) (by omega) hd hτ hab K
  obtain ⟨G, _, _, _, ⟨S₁, S₂, hg, hw, _, _, hdrv⟩⟩ := h4.1
  obtain ⟨S₀, i, j₀, k₀, hcd, _, _⟩ := h5.2.2.2.1
  exact ⟨h1.2.2, ⟨h2.1, h2.2.2.2⟩, ⟨h3.2.2.1, h3.2.2.2⟩,
    ⟨h4.2.2.1, h4.2.2.2, ⟨S₁, S₂, hg, hw, hdrv⟩⟩,
    ⟨fun G g e => (h5.1 G g e).2, h5.2.1.1, h5.2.1.2.1, ⟨S₀, i, j₀, k₀, hcd⟩⟩⟩

end Unification.BitFromIt.FieldOscillators

#print axioms Unification.BitFromIt.FieldOscillators.T1_embedding_changes_field
#print axioms Unification.BitFromIt.FieldOscillators.T2_corollary_field_couples_no_inEdges
#print axioms Unification.BitFromIt.FieldOscillators.T3_nonlinear_nonconstant_gain_three_body
#print axioms Unification.BitFromIt.FieldOscillators.T4_drive_sensitivity_and_connectome_equivalence
#print axioms Unification.BitFromIt.FieldOscillators.T5_history_state_and_continuum_delay_dimension
#print axioms Unification.BitFromIt.FieldOscillators.threeWayPhaseProd_invariant_iff_closedTriangle
#print axioms Unification.BitFromIt.FieldOscillators.field_oscillators_headline
