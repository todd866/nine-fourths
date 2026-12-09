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

This module formalizes the ontology's mathematical model of a brain as a closed loop of
three coupled parts:

1. **The graph (wiring / connectome):** `n` oscillating or spiking units connected by a
   weighted directed graph `W : Fin n → Fin n → ℝ` with conduction delays along edges drawn
   from a continuum `DelayWindow τ := Set.Icc (-τ) 0` (`τ > 0`, no common clock and no
   fixed integer-tick grid), embedded in a compact Hausdorff continuum `K` (such as a
   `d`-dimensional `SpatialPatch d a b` from `Unification.BitFromIt.CouplingSpace`) at unit
   locations `unitPos : Fin n → K` and wire/synapse locations `edgePos : Fin n → Fin n → K`.
2. **The field (ephaptic):** A continuous spatial profile `φ ∈ C(K, ℝ)` generated as a
   linear functional of the graph's somatic and synaptic currents weighted by a continuous
   spatial Green's / ephaptic kernel `G : C(K × K, ℝ)`:
   `φ(y) = ∑ j, G(y, unitPos j) * I_soma(j) + ∑ j, ∑ k, G(y, edgePos j k) * W j k * I_edge(j, k)`.
3. **Back-action:** The field `φ` acts back on every unit `i` at its spatial location
   `unitPos i` through a (generally nonlinear) response `F(φ(unitPos i), θ_i)`, adding to
   the intrinsic frequency `ω_i` and direct synaptic drive:
   `θ̇_i = ω_i + ∑ j, W j i * synDrive(θ_i, θ_j) + F(φ(unitPos i), θ_i)`
   (and analogously with edge-delay histories `h j i (delay j i)` drawn from
   `C(DelayWindow τ, ℝ)`).

We do **not** claim empirically that biological brains satisfy these exact equations; this
module states and proves theorems inside the ontology's mathematical model.

## Explicit Hypotheses on `G`, `s`, `W`, `delay`, and `F`

- **`G : C(K × K, ℝ)`:** Jointly continuous ephaptic kernel on `K × K`. Theorem 1 and
  Theorem 4 require `G` to separate two distinct locations `p ≠ q` (`∃ y, G (y, p) ≠ G (y, q)`,
  instantiated both via Urysohn's lemma on any infinite compact Hausdorff `K` and via the
  explicit distance-decaying kernel `ephapticKernel d a b (y, z) = 1 / (1 + ∑ r, (y r - z r)²)`
  on `SpatialPatch d a b`). Theorem 2 requires `G ≥ 0` and `G(x_i, x_j) > 0` for units within
  kernel reach (everywhere positive for `ephapticKernel`).
- **`s : ℝ → ℝ` (`somaCurrent`) and `synCurrent`:** Somatic current as a function of phase.
  Theorem 2 uses nonnegative non-constant `s` (`∀ x, 0 ≤ s x` and `∃ a b, s a < s b`) with
  presynaptic `synCurrent θ_pre _ = s θ_pre`. Theorem 3 uses any non-constant `s` for the
  general quadratic non-pairwise theorem (instantiated with `s(θ) = Real.sin θ`).
- **`F : ℝ → ℝ → ℝ` (`backAction`):** Theorem 2 uses strict monotonicity in `φ` on `[0, ∞)`
  (satisfied by `F(φ, θ) = φ + φ²` and `F(φ, θ) = φ + φ³`). Theorem 3 proves that `F = 0`
  (dropping the field) and any affine `F(φ, θ_i) = α(θ_i) * φ + β(θ_i)` collapse to pairwise
  sums, whereas quadratic `F(φ, θ_i) = α(θ_i) * φ + β(θ_i) * φ²` (`β ≠ 0`) creates
  irreducible three-way terms.

## Five Main Theorems

1. **`T1_graph_produces_field` (The graph produces the field):** `generatedField G g emb`
   is a linear functional of `GraphActivity n` into `C(K, ℝ)` determined by the graph,
   activity, and spatial embedding together. Two embeddings of the exact same graph with
   the exact same activity produce strictly different fields, so no function of
   `(graph, activity)` alone determines `φ`.
2. **`T2_field_couples_beyond_graph` (The field couples what the graph does not):** A unit
   `i` with no incoming graph edges (`HasNoInEdges`, hence no incoming directed graph path
   and zero graph-only coupling) is still driven through the field by every active unit `j`
   within the kernel's reach. On the zero-edge graph with a strictly positive kernel, the
   effective coupling is the complete off-diagonal graph where the wiring graph has 0 edges.
3. **`T3_loop_creates_three_way_relations` (The loop has relations neither layer has):**
   Dropping the field (graph-only) or using an affine field response reduces the drive to
   a pairwise sum `∑ m, g m (θ i) (θ m)` whose mixed second difference `Δ_{j,k}` vanishes
   identically; the linear field layer itself also has `Δ_{j,k} = 0`. A quadratic
   back-action in the closed loop creates a nonzero mixed second difference
   `2 * β * C_ij * C_ik * (s a' - s a) * (s b' - s b)` that cannot be written as any sum
   of pairwise functions `∑ m, g m (θ i) (θ m)`. Furthermore, linking directly to
   `Unification.Clocks`, three-way pairwise-phase products on non-self edges survive
   independent phase-origin shifts `θ m ↦ θ m + δ m` if and only if the three edges form a
   closed directed triangle (`Unification.Clocks.triangle`), whereas individual pairwise
   terms do not.
4. **`T4_connectome_underdetermines_whole` (The connectome underdetermines the whole):**
   For any fixed wiring graph (identical weights and identical continuum conduction delays),
   two `FieldOscillatorSystem` instances differ in their dynamics either via their spatial
   embedding alone (same response, same kernel) or via their back-action response alone
   (same embedding, same kernel). Hence no function of `WiringGraph n τ` determines the
   closed-loop dynamics.
5. **`T5_whole_state_infinite_dimensional` (The state is infinite-dimensional):** The full
   state space `WholeState n K τ := (Fin n → ℝ) × (Fin n → Fin n → C(DelayWindow τ, ℝ)) ×
   C(K × DelayWindow τ, ℝ)` — uniting unit phases, continuum edge-delay histories, and the
   spatiotemporal ephaptic field history — is not finite-dimensional and has strictly
   uncountable algebraic rank (`ℵ₀ < Module.rank`). Reusing `Unification.BitFromIt.CouplingSpace`,
   no finite spatial, temporal, or spatiotemporal sensor grid determines a strictly positive
   coupling functional, and no finite clocked lag stack `ClockedLagState L N` factors an
   injective drive on `WholeState n K τ`.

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

/-! ## Section 1: The Closed-Loop Model (Graph, Embedding, Field, Back-Action) -/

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

/-- **The ephaptic field generated by the graph:** linear functional mapping graph activity
`(I_soma, I_edge) : GraphActivity n` to a continuous spatial field `φ ∈ C(K, ℝ)` determined
by the kernel `G`, wiring graph `g`, and spatial embedding `emb`:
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
`p ≠ q` and a strictly positive continuous kernel `G : C(K × K, ℝ)` with
`G (p, p) ≠ G (p, q)`. -/
theorem exists_positive_separating_kernel {K : Type*} [TopologicalSpace K]
    [T2Space K] [NormalSpace K] [Infinite K] :
    ∃ (p q : K) (G : C(K × K, ℝ)),
      p ≠ q ∧ (∀ y z : K, 0 < G (y, z)) ∧ G (p, p) ≠ G (p, q) := by
  obtain ⟨q⟩ := (inferInstance : Nonempty K)
  obtain ⟨p, ψ, hpq, hψ0, _, hψp, hψq⟩ := exists_bump_off_finset ({q} : Finset K)
  have hne : p ≠ q := by
    intro h
    exact hpq (by simp [h])
  have hψq0 : ψ q = 0 := hψq q (by simp)
  let G : C(K × K, ℝ) :=
    ⟨fun x => 1 + ψ x.1 * ψ x.2,
     continuous_const.add ((ψ.continuous.comp continuous_fst).mul
       (ψ.continuous.comp continuous_snd))⟩
  refine ⟨p, q, G, hne, ?_, ?_⟩
  · intro y z
    change 0 < 1 + ψ y * ψ z
    have hmul : 0 ≤ ψ y * ψ z := mul_nonneg (hψ0 y) (hψ0 z)
    linarith
  · change 1 + ψ p * ψ p ≠ 1 + ψ p * ψ q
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

/-- **Closed-loop oscillator-graph-field system** (the ontology's mathematical model of
unclocked units coupled both along an embedded directed graph and through the ephaptic
field that the graph generates). -/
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

/-- Full closed-loop drive on unit `i` (`θ̇_i = graphOnlyDrive + F(φ_θ(x_i), θ_i)`). -/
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
`EdgeDelayState n τ`. -/
def FieldOscillatorSystem.delayedDrive {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (S : FieldOscillatorSystem n τ K) (i : Fin n) (θ : Fin n → ℝ) (h : EdgeDelayState n τ) :
    ℝ :=
  S.omega i +
  (∑ j : Fin n, S.graph.weight j i * S.synDrive (θ i) (h j i (S.graph.delay j i))) +
  S.backAction (S.delayedField θ h (S.emb.unitPos i)) (θ i)

/-- Constant edge-delay history carrying the instantaneous pre-synaptic phase `θ j` across
all lags in `[-τ, 0]`. -/
def constEdgeHistory {n : ℕ} {τ : ℝ} (θ : Fin n → ℝ) : EdgeDelayState n τ :=
  fun j _ => ContinuousMap.const (DelayWindow τ) (θ j)

/-- On constant edge-delay histories, `delayedDrive` agrees identically with `drive`. -/
theorem delayedDrive_constEdgeHistory {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (S : FieldOscillatorSystem n τ K) (i : Fin n) (θ : Fin n → ℝ) :
    S.delayedDrive i θ (constEdgeHistory θ) = S.drive i θ := by
  rfl

/-! ## Section 2: Theorem 1 — The Graph Produces the Field -/

/-- **Two embeddings of the same graph, with the same activity, give different fields:**
For any `n ≥ 1`, any wiring graph `g`, and any continuous kernel `G : C(K × K, ℝ)`
separating two points `p, q ∈ K` (`∃ y, G (y, p) ≠ G (y, q)`), there exist two spatial
embeddings `emb₁, emb₂` and a graph activity `act` such that
`generatedField G g emb₁ act ≠ generatedField G g emb₂ act`. -/
theorem two_embeddings_different_fields {n : ℕ} (hn : 1 ≤ n) {τ : ℝ}
    {K : Type*} [TopologicalSpace K]
    (G : C(K × K, ℝ)) (g : WiringGraph n τ) {p q : K}
    (hsep : ∃ y : K, G (y, p) ≠ G (y, q)) :
    ∃ (emb₁ emb₂ : SpatialEmbedding n K) (act : GraphActivity n),
      emb₁ ≠ emb₂ ∧ generatedField G g emb₁ act ≠ generatedField G g emb₂ act := by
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
  refine ⟨emb₁, emb₂, act, hemb, ?_⟩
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

/-- Even with identical unit (soma) positions, moving a single active wire/synapse `j₀ → k₀`
(`g.weight j₀ k₀ ≠ 0`) in `K` changes the ephaptic field. -/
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

/-- **The wiring diagram alone does not determine the field:** Given `n ≥ 1`, `τ > 0`, and
any kernel `G` separating two points in `K`, no function `Φ` of `(graph, activity)` alone
can equal `generatedField G g emb act` across all embeddings `emb`. -/
theorem wiring_alone_does_not_determine_field {n : ℕ} (hn : 1 ≤ n) {τ : ℝ} (hτ : 0 < τ)
    {K : Type*} [TopologicalSpace K]
    (G : C(K × K, ℝ)) {p q : K} (hsep : ∃ y : K, G (y, p) ≠ G (y, q)) :
    ¬ ∃ Φ : WiringGraph n τ → GraphActivity n → C(K, ℝ),
      ∀ (emb : SpatialEmbedding n K) (g : WiringGraph n τ) (act : GraphActivity n),
        Φ g act = generatedField G g emb act := by
  rintro ⟨Φ, hΦ⟩
  let g := emptyWiringGraph n hτ
  obtain ⟨emb₁, emb₂, act, _, hne⟩ := two_embeddings_different_fields hn G g hsep
  exact hne ((hΦ emb₁ g act).symm.trans (hΦ emb₂ g act))

/-- **Theorem 1 (`T1_graph_produces_field` — The graph produces the field):**
1. On any compact Hausdorff continuum `K` with `Infinite K` and any `n ≥ 1`, `τ > 0`, there
   exists a strictly positive continuous kernel `G : C(K × K, ℝ)` such that for every
   wiring graph `g`, `generatedField G g emb` is a linear functional of `GraphActivity n`
   into `C(K, ℝ)`, two embeddings of `g` with identical activity produce strictly different
   fields, and no function of `(graph, activity)` alone determines the field.
2. On any nondegenerate `d`-dimensional spatial patch `SpatialPatch d a b` (`1 ≤ d`,
   `∀ i, a i < b i`), this holds for the explicit distance-decaying kernel
   `ephapticKernel d a b`. -/
theorem T1_graph_produces_field {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {τ : ℝ} (hτ : 0 < τ) {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (K : Type*) [TopologicalSpace K] [CompactSpace K] [T2Space K] [Infinite K] :
    (∃ G : C(K × K, ℝ),
      (∀ y z, 0 < G (y, z)) ∧
      (∀ g : WiringGraph n τ,
        ∃ (emb₁ emb₂ : SpatialEmbedding n K) (act : GraphActivity n),
          emb₁ ≠ emb₂ ∧ generatedField G g emb₁ act ≠ generatedField G g emb₂ act) ∧
      ¬ ∃ Φ : WiringGraph n τ → GraphActivity n → C(K, ℝ),
        ∀ (emb : SpatialEmbedding n K) (g : WiringGraph n τ) (act : GraphActivity n),
          Φ g act = generatedField G g emb act) ∧
    ((∀ g : WiringGraph n τ,
        ∃ (emb₁ emb₂ : SpatialEmbedding n (SpatialPatch d a b)) (act : GraphActivity n),
          emb₁ ≠ emb₂ ∧
          generatedField (ephapticKernel d a b) g emb₁ act ≠
            generatedField (ephapticKernel d a b) g emb₂ act) ∧
      ¬ ∃ Φ : WiringGraph n τ → GraphActivity n → C(SpatialPatch d a b, ℝ),
        ∀ (emb : SpatialEmbedding n (SpatialPatch d a b)) (g : WiringGraph n τ)
          (act : GraphActivity n),
          Φ g act = generatedField (ephapticKernel d a b) g emb act) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨p, q, G, _, hpos, hsep⟩ := exists_positive_separating_kernel (K := K)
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

/-! ## Section 3: Theorem 2 — The Field Couples What the Graph Does Not -/

/-- Effective dynamical coupling from unit `j` to unit `i` in `S`: changing only `θ j`
changes the closed-loop drive on unit `i`. -/
def EffectivelyCoupled {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (S : FieldOscillatorSystem n τ K) (j i : Fin n) : Prop :=
  ∃ (θ : Fin n → ℝ) (θ_j' : ℝ), S.drive i θ ≠ S.drive i (Function.update θ j θ_j')

/-- Graph-only dynamical coupling from unit `j` to unit `i` (dropping the ephaptic field). -/
def GraphOnlyCoupled {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (S : FieldOscillatorSystem n τ K) (j i : Fin n) : Prop :=
  ∃ (θ : Fin n → ℝ) (θ_j' : ℝ),
    S.graphOnlyDrive i θ ≠ S.graphOnlyDrive i (Function.update θ j θ_j')

/-- Without the field, a unit with no incoming graph edges experiences only its intrinsic
drive `ω_i` and is completely decoupled from every unit `j`. -/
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
ephaptic field read at unit `i`'s location expands cleanly as a weighted sum over units
`m` with coefficients `effFieldWeight S i m`. -/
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

/-- **A unit with no incoming graph edges is still driven by every active unit within the
kernel's reach:** Suppose unit `i` has no in-edges (`HasNoInEdges S.graph i`), unit `j ≠ i`
lies within `i`'s kernel reach (`0 < G(x_i, x_j)`), `G ≥ 0`, `W ≥ 0`, synaptic currents are
presynaptic (`synCurrent θ_pre _ = s θ_pre`), `s` is nonnegative and takes two distinct
values `s a < s b`, and the back-action `F(·, θ_i)` is strictly increasing on `[0, ∞)`.
Then `i` has no incoming directed graph path from `j` and no graph-only coupling from `j`,
yet `EffectivelyCoupled S j i` holds. -/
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

/-- **Dense effective coupling on a zero-edge (maximally sparse) graph:** Given any strictly
positive kernel `G > 0` on `K` and any embedding `emb`, the closed-loop system on
`emptyWiringGraph n hτ` with nonnegative somatic current `s(θ) = (Real.sin θ)²` and
nonlinear quadratic back-action `F(φ, θ) = φ + φ²` has **0** graph edges and **0**
graph-only couplings, yet **every** ordered pair `j ≠ i` is effectively coupled! -/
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

/-- **Theorem 2 (`T2_field_couples_beyond_graph` — The field couples what the graph does not):**
1. General statement: For any `FieldOscillatorSystem` with nonnegative weights, nonnegative
   kernel, presynaptic synaptic currents, nonnegative non-constant `somaCurrent`, and
   strictly monotone back-action on `[0, ∞)`, every unit `i` with no incoming graph edges
   (`HasNoInEdges`) is driven through the field by every unit `j ≠ i` within kernel reach
   (`0 < G(x_i, x_j)`), despite having no incoming directed graph path and no graph-only
   coupling.
2. Sparse-graph / dense-field witness: For any `n`, `τ > 0`, embedding `emb`, and strictly
   positive kernel `G > 0` (in particular `ephapticKernel d a b` on `SpatialPatch d a b`),
   `sparseGraphDenseFieldSystem n hτ emb G` has zero graph edges (`∀ j i, ¬ HasEdge`) and
   zero graph-only couplings, yet every distinct pair `(j, i)` is `EffectivelyCoupled`
   (complete off-diagonal coupling of density 1 where the wiring graph has 0 edges). -/
theorem T2_field_couples_beyond_graph (n : ℕ) {τ : ℝ} (hτ : 0 < τ)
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

/-! ## Section 4: Theorem 3 — The Loop Has Relations Neither Layer Has -/

/-- A drive function `D : (Fin n → ℝ) → ℝ` on unit `i` is purely pairwise if it can be
written as a sum `∑ m : Fin n, g m (θ i) (θ m)` of pairwise functions of `(θ_i, θ_m)`. -/
def IsPairwiseDrive {n : ℕ} (i : Fin n) (D : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ g : Fin n → ℝ → ℝ → ℝ, ∀ θ : Fin n → ℝ, D θ = ∑ m : Fin n, g m (θ i) (θ m)

/-- Mixed second finite difference of `D : (Fin n → ℝ) → ℝ` with respect to coordinates
`j` (step `a → a'`) and `k` (step `b → b'`) around base configuration `θ₀`. -/
def mixedSecondDiff {n : ℕ} (j k : Fin n) (a a' b b' : ℝ)
    (θ₀ : Fin n → ℝ) (D : (Fin n → ℝ) → ℝ) : ℝ :=
  D (Function.update (Function.update θ₀ j a') k b')
  - D (Function.update (Function.update θ₀ j a') k b)
  - D (Function.update (Function.update θ₀ j a) k b')
  + D (Function.update (Function.update θ₀ j a) k b)

/-- Any purely pairwise drive on unit `i` has identically zero mixed second difference
with respect to any two distinct other units `j, k` (`i ≠ j`, `i ≠ k`, `j ≠ k`). -/
theorem mixedSecondDiff_eq_zero_of_isPairwiseDrive {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a a' b b' : ℝ) (θ₀ : Fin n → ℝ) {D : (Fin n → ℝ) → ℝ}
    (hpair : IsPairwiseDrive i D) :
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

/-- **Flat case 1 (dropping the field):** The graph-only drive `S.graphOnlyDrive i` is
always purely pairwise. -/
theorem graphOnlyDrive_isPairwise {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (S : FieldOscillatorSystem n τ K) (i : Fin n) :
    IsPairwiseDrive i (S.graphOnlyDrive i) := by
  classical
  refine ⟨fun m x y => (if m = i then S.omega i else 0) + S.graph.weight m i * S.synDrive x y,
    fun θ => ?_⟩
  unfold FieldOscillatorSystem.graphOnlyDrive
  rw [Finset.sum_add_distrib]
  simp

/-- Dropping the field (`S.backAction = 0`) leaves the flat graph-only pairwise model. -/
theorem zero_backAction_isPairwise {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (S : FieldOscillatorSystem n τ K) (hF0 : S.backAction = fun _ _ => 0) (i : Fin n) :
    S.drive i = S.graphOnlyDrive i ∧ IsPairwiseDrive i (S.drive i) := by
  have heq : S.drive i = S.graphOnlyDrive i := by
    funext θ
    simp [FieldOscillatorSystem.drive, hF0]
  exact ⟨heq, heq ▸ graphOnlyDrive_isPairwise S i⟩

/-- **Flat case 2 (affine field response):** When `S.backAction φ θ_i = α θ_i * φ + β θ_i`
is affine in `φ` (and synaptic field currents are presynaptic), the entire closed-loop drive
reduces exactly to a pairwise weighted-graph sum. -/
theorem affine_backAction_isPairwise {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (S : FieldOscillatorSystem n τ K)
    (hpre : S.synCurrent = fun θ_pre _ => S.somaCurrent θ_pre)
    (α β : ℝ → ℝ) (hF : S.backAction = fun φ θ_i => α θ_i * φ + β θ_i) (i : Fin n) :
    IsPairwiseDrive i (S.drive i) := by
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

/-- **The linear field layer alone has no three-way terms:** For any presynaptic system and
any location `y ∈ K`, the ephaptic field `θ ↦ S.field θ y` has zero mixed second difference
between any two distinct units `j ≠ k`. -/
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

/-- **Exact three-way mixed second difference for quadratic back-action:**
When `S.backAction φ θ_i = α θ_i * φ + β θ_i * φ²` and `i, j, k` are pairwise distinct,
the mixed second difference of `S.drive i` with respect to `(θ_j, θ_k)` isolates the exact
three-way coupling term `2 * β(θ_i) * C_ij * C_ik * (s a' - s a) * (s b' - s b)`. -/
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
  have hlin_pair : IsPairwiseDrive i (S_lin.drive i) := by
    have h := affine_backAction_isPairwise S_lin hpre α (fun _ => 0) (by funext φ x; simp [S_lin]) i
    exact h
  have hlin_zero : mixedSecondDiff j k a a' b b' θ₀ (S_lin.drive i) = 0 :=
    mixedSecondDiff_eq_zero_of_isPairwiseDrive hij hik hjk a a' b b' θ₀ hlin_pair
  have hdecomp : ∀ θ : Fin n → ℝ,
      S.drive i θ = S_lin.drive i θ + β (θ i) * (S.field θ (S.emb.unitPos i)) ^ 2 := by
    intro θ
    simp only [FieldOscillatorSystem.drive, S_lin, FieldOscillatorSystem.graphOnlyDrive,
      FieldOscillatorSystem.field, FieldOscillatorSystem.activity, hF]
    ring
  -- Split `φ(x_i)` into `R + C_j * s(θ_j) + C_k * s(θ_k)` where `R` is independent of `θ_j, θ_k`.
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

/-- **Irreducible three-way drive (non-pairwise theorem):** Under quadratic back-action
`F(φ, θ_i) = α θ_i * φ + β θ_i * φ²` with `β(θ₀ i) ≠ 0`, two distinct units `j, k`
(`i ≠ j, i ≠ k, j ≠ k`) with nonzero effective field weights onto `i`, and non-constant
`somaCurrent`, the closed-loop drive `S.drive i` **cannot** be written as
`∑ m : Fin n, g m (θ i) (θ m)` for any functions `g : Fin n → ℝ → ℝ → ℝ`. -/
theorem quadratic_backAction_not_pairwise {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (S : FieldOscillatorSystem n τ K)
    (hpre : S.synCurrent = fun θ_pre _ => S.somaCurrent θ_pre)
    (α β : ℝ → ℝ) (hF : S.backAction = fun φ θ_i => α θ_i * φ + β θ_i * φ ^ 2)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (θ₀ : Fin n → ℝ) (hβ : β (θ₀ i) ≠ 0)
    (hCj : effFieldWeight S i j ≠ 0) (hCk : effFieldWeight S i k ≠ 0)
    {a a' b b' : ℝ} (ha : S.somaCurrent a' ≠ S.somaCurrent a)
    (hb : S.somaCurrent b' ≠ S.somaCurrent b) :
    ¬ IsPairwiseDrive i (S.drive i) := by
  intro hpair
  have hzero := mixedSecondDiff_eq_zero_of_isPairwiseDrive hij hik hjk a a' b b' θ₀ hpair
  rw [quadratic_backAction_mixedSecondDiff S hpre α β hF hij hik hjk a a' b b' θ₀] at hzero
  have hne :
      2 * β (θ₀ i) * effFieldWeight S i j * effFieldWeight S i k *
        (S.somaCurrent a' - S.somaCurrent a) * (S.somaCurrent b' - S.somaCurrent b) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ hβ) hCj) hCk)
      (sub_ne_zero.mpr ha)) (sub_ne_zero.mpr hb)
    norm_num
  exact hne hzero

/-! ### Phase-Origin Shift Invariance Selects Closed Triangles (Link to `Unification.Clocks`) -/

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

/-- **Three-way phase-shift invariance characterizes closed triangles (linked to
`Unification.Clocks`):** For any three non-self directed edges `e₁, e₂, e₃`:
1. `threeWayPhaseProd` survives all independent real phase-origin shifts `θ m ↦ θ m + δ m`
   if and only if it is invariant under all `Unification.Clocks.ClockShift (Fin n) ℂ`
   (`ShiftInvariantAll`), if and only if `IsClosedTriangle e₁ e₂ e₃`.
2. On every closed triangle, `threeWayPhaseProd X e₁ e₂ e₃` equals
   `Unification.Clocks.triangle X _ _ _`.
3. By contrast, no single off-diagonal pairwise entry `X p q` (`p ≠ q`) is shift-invariant
   (citing `Unification.Clocks.entry_not_shiftInvariant`). -/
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

/-- Concrete `n ≥ 3` quadratic closed-loop system on `SpatialPatch d a b` with
`ephapticKernel d a b`, `s(θ) = Real.sin θ`, and quadratic back-action `F(φ, θ) = φ + φ²`. -/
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
  backAction := fun φ _ => φ + φ ^ 2

/-- **Theorem 3 (`T3_loop_creates_three_way_relations` — The loop has relations neither layer has):**
1. Dropping the field (graph-only) and any affine field back-action both reduce to purely
   pairwise drives (`IsPairwiseDrive`), whose mixed second differences vanish; the linear
   field layer itself also has zero mixed second difference.
2. With quadratic back-action (`F(φ, θ) = φ + φ²`) on `n ≥ 3` units embedded in
   `SpatialPatch d a b` with `ephapticKernel d a b`, the closed-loop drive on unit `0` is
   strictly non-pairwise (`¬ IsPairwiseDrive 0 (S.drive 0)`), with an explicit nonzero
   three-way mixed second difference.
3. Three-way pairwise-phase products on non-self edges survive independent phase-origin
   shifts `θ m ↦ θ m + δ m` if and only if the three edges form a closed directed triangle
   (`Unification.Clocks.triangle`), whereas individual off-diagonal pairwise entries do not
   (`Unification.Clocks.entry_not_shiftInvariant`). -/
theorem T3_loop_creates_three_way_relations {n d : ℕ} (hn : 3 ≤ n)
    {τ : ℝ} (hτ : 0 < τ) {a b : Fin d → ℝ}
    (emb : SpatialEmbedding n (SpatialPatch d a b)) :
    -- (1) Graph-only and affine-response layers are pairwise; field layer has Δ_{j,k} = 0
    (∀ (S : FieldOscillatorSystem n τ (SpatialPatch d a b)) (i : Fin n),
      IsPairwiseDrive i (S.graphOnlyDrive i) ∧
      (S.backAction = (fun _ _ => 0) → IsPairwiseDrive i (S.drive i)) ∧
      (∀ (α β : ℝ → ℝ),
        S.synCurrent = (fun θ_pre _ => S.somaCurrent θ_pre) →
        S.backAction = (fun φ θ_i => α θ_i * φ + β θ_i) →
        IsPairwiseDrive i (S.drive i))) ∧
    -- (2) Quadratic closed-loop system has irreducible three-way drive
    (¬ IsPairwiseDrive (⟨0, by omega⟩ : Fin n)
      ((quadraticFieldLoopSystem hτ emb).drive ⟨0, by omega⟩)) ∧
    -- (3) Phase-origin shift invariance selects closed triangles; single pairs are not invariant
    ((∀ e₁ e₂ e₃ : Fin n × Fin n,
        e₁.1 ≠ e₁.2 → e₂.1 ≠ e₂.2 → e₃.1 ≠ e₃.2 →
        ((∀ θ δ : Fin n → ℝ,
            threeWayPhaseProd (phaseRatio (fun m => θ m + δ m)).1 e₁ e₂ e₃ =
              threeWayPhaseProd (phaseRatio θ).1 e₁ e₂ e₃) ↔
          IsClosedTriangle e₁ e₂ e₃)) ∧
      (∀ p q : Fin n, p ≠ q →
        ¬ ShiftInvariant (fun X : NonzeroPairData (Fin n) ℂ => X.1 p q))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S i
    exact ⟨graphOnlyDrive_isPairwise S i,
      fun h0 => (zero_backAction_isPairwise S h0 i).2,
      fun α β hpre hF => affine_backAction_isPairwise S hpre α β hF i⟩
  · let S := quadraticFieldLoopSystem hτ emb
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
    exact quadratic_backAction_not_pairwise S rfl (fun _ => 1) (fun _ => 1)
      (by funext φ _; simp [S, quadraticFieldLoopSystem])
      h01 h02 h12 (fun _ => 0) one_ne_zero hC1 hC2 hsin hsin
  · exact ⟨fun e₁ e₂ e₃ h1 h2 h3 => (threeWayPhaseProd_invariant_iff_closedTriangle h1 h2 h3).1,
      fun p q hpq => entry_not_shiftInvariant hpq⟩

/-! ## Section 5: Theorem 4 — The Connectome Underdetermines the Whole -/

/-- Auxiliary strict monotonicity of `φ ↦ φ + φ ^ 3` on all of `ℝ` (used so that the
embedding-variation witness works for arbitrary signed graph weights `g.weight`). -/
private theorem cubic_backAction_strictMono {u v : ℝ} (h : u < v) :
    u + u ^ 3 < v + v ^ 3 := by
  have hsq : 0 ≤ (u + v / 2) ^ 2 + 3 * v ^ 2 / 4 := by positivity
  have hfac : (v + v ^ 3) - (u + u ^ 3) =
      (v - u) * (1 + (u + v / 2) ^ 2 + 3 * v ^ 2 / 4) := by ring
  nlinarith

/-- **Same connectome (identical weights and continuum delays), different dynamics via the
embedding alone:** For any `n ≥ 2`, any wiring graph `g : WiringGraph n τ`, and any
continuous kernel `G` with `G (p, p) ≠ G (p, q)`, there exist two `FieldOscillatorSystem`
instances sharing the exact same `graph`, `kernel`, `omega`, `somaCurrent`, `synCurrent`,
`synDrive`, and nonlinear `backAction` (`φ ↦ φ + φ³`), differing ONLY in their spatial
embedding, whose drives are unequal (`S₁.drive ≠ S₂.drive`). -/
theorem same_graph_different_dynamics_via_embedding {n : ℕ} (hn : 2 ≤ n) {τ : ℝ}
    {K : Type*} [TopologicalSpace K]
    (g : WiringGraph n τ) (G : C(K × K, ℝ)) {p q : K}
    (hsep : G (p, p) ≠ G (p, q)) :
    ∃ S₁ S₂ : FieldOscillatorSystem n τ K,
      S₁.graph = g ∧ S₂.graph = g ∧
      S₁.kernel = G ∧ S₂.kernel = G ∧
      S₁.backAction = S₂.backAction ∧
      S₁.emb ≠ S₂.emb ∧
      S₁.drive ≠ S₂.drive := by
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
  refine ⟨S₁, S₂, rfl, rfl, rfl, rfl, rfl, hemb, ?_⟩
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

/-- **Same connectome (identical weights and continuum delays) and same spatial embedding,
different dynamics via the back-action response alone:** Comparing linear back-action
`F₁(φ, θ) = φ` against quadratic back-action `F₂(φ, θ) = φ + φ²` (both vanishing at `φ = 0`)
on any wiring graph `g`, any embedding `emb`, and any kernel `G` with `G (x₀, x₀) ≠ 0`
yields strictly different drives (`S₁.drive ≠ S₂.drive`). -/
theorem same_graph_different_dynamics_via_response {n : ℕ} (hn : 1 ≤ n) {τ : ℝ}
    {K : Type*} [TopologicalSpace K]
    (g : WiringGraph n τ) (emb : SpatialEmbedding n K) (G : C(K × K, ℝ))
    (hG0 : G (emb.unitPos ⟨0, hn⟩, emb.unitPos ⟨0, hn⟩) ≠ 0) :
    ∃ S₁ S₂ : FieldOscillatorSystem n τ K,
      S₁.graph = g ∧ S₂.graph = g ∧
      S₁.emb = emb ∧ S₂.emb = emb ∧
      S₁.kernel = G ∧ S₂.kernel = G ∧
      S₁.backAction ≠ S₂.backAction ∧
      S₁.drive ≠ S₂.drive := by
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
  refine ⟨S₁, S₂, rfl, rfl, rfl, rfl, rfl, rfl, hFne, ?_⟩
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

/-- **Theorem 4 (`T4_connectome_underdetermines_whole` — The connectome underdetermines the whole):**
On any compact Hausdorff continuum `K` with `Infinite K`, for any `n ≥ 2` and `τ > 0`:
1. There exists a strictly positive continuous kernel `G` such that for **every** wiring
   graph `g` (fixing weights and continuum conduction delays), two systems with `graph = g`
   differ in their dynamics via their embedding alone (with identical response `F`), AND
   two systems with `graph = g` and identical embedding differ in their dynamics via their
   back-action response alone.
2. Consequently, no function `Φ : WiringGraph n τ → (Fin n → (Fin n → ℝ) → ℝ)` of the
   connectome alone determines the closed-loop drive `S.drive`. -/
theorem T4_connectome_underdetermines_whole {n : ℕ} (hn : 2 ≤ n) {τ : ℝ} (hτ : 0 < τ)
    (K : Type*) [TopologicalSpace K] [CompactSpace K] [T2Space K] [Infinite K] :
    (∃ G : C(K × K, ℝ),
      (∀ y z, 0 < G (y, z)) ∧
      (∀ g : WiringGraph n τ,
        (∃ S₁ S₂ : FieldOscillatorSystem n τ K,
          S₁.graph = g ∧ S₂.graph = g ∧ S₁.kernel = G ∧ S₂.kernel = G ∧
          S₁.backAction = S₂.backAction ∧ S₁.emb ≠ S₂.emb ∧ S₁.drive ≠ S₂.drive) ∧
        (∃ S₁ S₂ : FieldOscillatorSystem n τ K,
          S₁.graph = g ∧ S₂.graph = g ∧ S₁.kernel = G ∧ S₂.kernel = G ∧
          S₁.emb = S₂.emb ∧ S₁.backAction ≠ S₂.backAction ∧ S₁.drive ≠ S₂.drive))) ∧
    ¬ ∃ Φ : WiringGraph n τ → (Fin n → (Fin n → ℝ) → ℝ),
      ∀ S : FieldOscillatorSystem n τ K, Φ S.graph = S.drive := by
  obtain ⟨p, q, G, _, hGpos, hsep⟩ := exists_positive_separating_kernel (K := K)
  refine ⟨⟨G, hGpos, fun g => ⟨?_, ?_⟩⟩, ?_⟩
  · exact same_graph_different_dynamics_via_embedding hn g G hsep
  · let emb : SpatialEmbedding n K := ⟨fun _ => p, fun _ _ => p⟩
    obtain ⟨S₁, S₂, hg1, hg2, he1, he2, hk1, hk2, hF, hdrv⟩ :=
      same_graph_different_dynamics_via_response (by omega) g emb G (hGpos _ _).ne'
    exact ⟨S₁, S₂, hg1, hg2, hk1, hk2, he1.trans he2.symm, hF, hdrv⟩
  · rintro ⟨Φ, hΦ⟩
    let g := emptyWiringGraph n hτ
    obtain ⟨S₁, S₂, hg1, hg2, _, _, _, _, hne⟩ :=
      same_graph_different_dynamics_via_embedding hn g G hsep
    have heq : S₁.drive = S₂.drive := by
      rw [← hΦ S₁, ← hΦ S₂, hg1, hg2]
    exact hne heq

/-! ## Section 6: Theorem 5 — The State Is Infinite-Dimensional (Including Edge-Delay Continuum) -/

/-- For any nonempty `K` and `τ > 0`, the spatiotemporal domain `K × DelayWindow τ` has
infinitely many points. -/
theorem infinite_prod_delayWindow {K : Type*} [Nonempty K] {τ : ℝ} (hτ : 0 < τ) :
    Infinite (K × DelayWindow τ) := by
  have : Infinite (DelayWindow τ) := infinite_delayWindow hτ
  exact Prod.infinite_of_right

/-- The spatiotemporal field-history space `FieldHistoryState K τ = C(K × [-τ, 0], ℝ)` is
infinite-dimensional with strictly uncountable algebraic rank (`ℵ₀ < Module.rank`). -/
theorem fieldHistoryState_infinite_dimensional {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [Nonempty K] {τ : ℝ} (hτ : 0 < τ) :
    ¬ FiniteDimensional ℝ (FieldHistoryState K τ) ∧
    Cardinal.aleph0 < Module.rank ℝ (FieldHistoryState K τ) := by
  have : Infinite (K × DelayWindow τ) := infinite_prod_delayWindow hτ
  exact ⟨not_finiteDimensional_continuousMap_of_infinite,
    aleph0_lt_rank_continuousMap_of_compact_infinite⟩

/-- For `n ≥ 1` and `τ > 0`, the continuum edge-delay history space
`EdgeDelayState n τ = Fin n → Fin n → C(DelayWindow τ, ℝ)` is itself infinite-dimensional
with strictly uncountable algebraic rank (`ℵ₀ < Module.rank`). -/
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

/-- The full closed-loop state space `WholeState n K τ` is infinite-dimensional with
strictly uncountable algebraic rank (`ℵ₀ < Module.rank`). -/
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
any decoder (even nonlinear), can factor an injective drive operator on `WholeState n K τ`. -/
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

/-- **Theorem 5 (`T5_whole_state_infinite_dimensional` — The state is infinite-dimensional):**
For any compact Hausdorff continuum `K` with `Infinite K`, any `n ≥ 1`, `d ≥ 1`, `τ > 0`,
and nondegenerate `SpatialPatch d a b`:
1. The full state space `WholeState n K τ` (phases × edge-delay continuum × spatiotemporal
   field history), the edge-delay continuum `EdgeDelayState n τ`, and the field-history
   space `FieldHistoryState K τ` are each infinite-dimensional with strictly uncountable
   algebraic rank (`ℵ₀ < Module.rank`).
2. Reusing `Unification.BitFromIt.CouplingSpace`, no finite spatiotemporal sensor grid
   `S : Finset (K × DelayWindow τ)` determines any strictly positive spatiotemporal
   coupling functional (instantiated concretely by `spatiotemporalIntegralCoupling` on
   `SpatialPatch d a b × DelayWindow τ`), and no finite spatial sensor grid `S : Finset K`
   determines any strictly positive spatial field coupling.
3. No finite time-sample grid `S : Finset (DelayWindow τ)` determines any strictly positive
   edge conduction-delay coupling (instantiated by `CouplingSpace.delayIntegralCoupling`).
4. No finite clocked lag stack `ClockedLagState L N` with any decoder factors an injective
   drive on `WholeState n K τ`. -/
theorem T5_whole_state_infinite_dimensional {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {τ : ℝ} (hτ : 0 < τ) {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (K : Type*) [TopologicalSpace K] [CompactSpace K] [T2Space K] [Infinite K] :
    -- (1) Whole state, edge-delay continuum, and field history are all infinite-dimensional
    (¬ FiniteDimensional ℝ (WholeState n K τ) ∧
     Cardinal.aleph0 < Module.rank ℝ (WholeState n K τ) ∧
     ¬ FiniteDimensional ℝ (EdgeDelayState n τ) ∧
     ¬ FiniteDimensional ℝ (FieldHistoryState K τ)) ∧
    -- (2) No finite spatiotemporal or spatial sensor grid determines the field coupling
    ((∀ (I : StrictlyPositiveCoupling (K × DelayWindow τ)) (S : Finset (K × DelayWindow τ)),
        ¬ ∃ Φ : (S → ℝ) → ℝ, ∀ φ : FieldHistoryState K τ, I.eval φ = Φ (fun s => φ s.1)) ∧
      (∀ (S : Finset (SpatialPatch d a b × DelayWindow τ)),
        ¬ ∃ Φ : (S → ℝ) → ℝ,
          ∀ φ : FieldHistoryState (SpatialPatch d a b) τ,
            (spatiotemporalIntegralCoupling hab hτ).eval φ = Φ (fun s => φ s.1)) ∧
      (∀ (I : StrictlyPositiveCoupling K) (S : Finset K),
        ¬ ∃ Φ : (S → ℝ) → ℝ, ∀ φ : C(K, ℝ), I.eval φ = Φ (fun s => φ s.1))) ∧
    -- (3) No finite time grid determines a strictly positive edge-delay coupling
    (∀ (w : C(DelayWindow τ, ℝ)) (hw : ∀ s, 0 < w s) (S : Finset (DelayWindow τ)),
      ¬ ∃ Φ : (S → ℝ) → ℝ,
        ∀ h : EdgeDelayState n τ,
          (delayIntegralCoupling hτ w hw).eval (h ⟨0, hn⟩ ⟨0, hn⟩) =
            Φ (fun s => h ⟨0, hn⟩ ⟨0, hn⟩ s.1)) ∧
    -- (4) No finite clocked lag stack factors an injective drive on WholeState
    (∀ (L N : ℕ) {α : Type*} (T : WholeState n K τ → α), Function.Injective T →
      ¬ ∃ (P : WholeState n K τ →ₗ[ℝ] ClockedLagState L N) (Φ : ClockedLagState L N → α),
        ∀ s : WholeState n K τ, T s = Φ (P s)) := by
  have : Infinite (K × DelayWindow τ) := infinite_prod_delayWindow hτ
  have : CompactSpace (SpatialPatch d a b) := compactSpace_spatialPatch a b
  have : Infinite (SpatialPatch d a b) := infinite_spatialPatch hd hab
  have : Infinite (SpatialPatch d a b × DelayWindow τ) := infinite_prod_delayWindow hτ
  have : Infinite (DelayWindow τ) := infinite_delayWindow hτ
  refine ⟨⟨(wholeState_infinite_dimensional n (K := K) hτ).1,
      (wholeState_infinite_dimensional n (K := K) hτ).2,
      (edgeDelayState_infinite_dimensional hn hτ).1,
      (fieldHistoryState_infinite_dimensional (K := K) hτ).1⟩,
    ⟨fun I S => no_finite_grid_determines_coupling I S,
     fun S => no_finite_grid_determines_coupling (spatiotemporalIntegralCoupling hab hτ) S,
     fun I S => no_finite_grid_determines_coupling I S⟩,
    ?_,
    fun L N α T hT => no_clocked_stack_factors_wholeState_drive hτ hT⟩
  intro w hw S
  rintro ⟨Φ, hΦ⟩
  apply no_finite_grid_determines_coupling (delayIntegralCoupling hτ w hw) S
  refine ⟨Φ, fun f => ?_⟩
  exact hΦ (fun _ _ => f)

/-! ## Section 7: Headline Synthesis (Theorems 1–5) -/

/-- **Headline synthesis (`field_oscillators_headline`):** Unites Theorems 1–5 of the
closed-loop graph → field → back-action model:
1. **Graph produces the field:** Two embeddings of the same graph with the same activity
   yield different fields, so the wiring diagram alone does not determine `φ`.
2. **Field couples what the graph does not:** On a zero-edge graph with a strictly positive
   kernel, every distinct pair `(j, i)` is effectively coupled through the field despite
   zero graph edges and zero graph-only coupling.
3. **Loop has relations neither layer has:** Dropping the field (or using an affine
   response) stays pairwise, whereas quadratic back-action creates an irreducible three-way
   drive (`¬ IsPairwiseDrive`), and three-way phase terms survive independent phase-origin
   shifts iff they form a closed directed triangle (`Unification.Clocks.triangle`).
4. **Connectome underdetermines the whole:** No function of `WiringGraph n τ` determines
   the closed-loop drive `S.drive` (failing via embedding variation and via response
   variation).
5. **State is infinite-dimensional:** `WholeState n K τ` (phases × edge-delay continuum ×
   field history) is not finite-dimensional (`ℵ₀ < Module.rank`), no finite sensor grid
   determines a strictly positive coupling, and no finite clocked stack factors an
   injective drive. -/
theorem field_oscillators_headline {n d : ℕ} (hn : 3 ≤ n) (hd : 1 ≤ d)
    {τ : ℝ} (hτ : 0 < τ) {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (emb : SpatialEmbedding n (SpatialPatch d a b))
    (K : Type*) [TopologicalSpace K] [CompactSpace K] [T2Space K] [Infinite K] :
    -- T1: Wiring diagram alone does not determine the field
    (¬ ∃ Φ : WiringGraph n τ → GraphActivity n → C(SpatialPatch d a b, ℝ),
      ∀ (e : SpatialEmbedding n (SpatialPatch d a b)) (g : WiringGraph n τ)
        (act : GraphActivity n),
        Φ g act = generatedField (ephapticKernel d a b) g e act) ∧
    -- T2: Zero-edge graph becomes completely coupled through the field
    (let S := sparseGraphDenseFieldSystem n hτ emb (ephapticKernel d a b)
     (∀ j i : Fin n, ¬ HasEdge S.graph j i) ∧
     (∀ j i : Fin n, j ≠ i → EffectivelyCoupled S j i)) ∧
    -- T3: Quadratic closed loop is non-pairwise, and phase-shift invariance selects triangles
    (¬ IsPairwiseDrive (⟨0, by omega⟩ : Fin n)
      ((quadraticFieldLoopSystem hτ emb).drive ⟨0, by omega⟩) ∧
     (∀ e₁ e₂ e₃ : Fin n × Fin n,
        e₁.1 ≠ e₁.2 → e₂.1 ≠ e₂.2 → e₃.1 ≠ e₃.2 →
        ((∀ θ δ : Fin n → ℝ,
            threeWayPhaseProd (phaseRatio (fun m => θ m + δ m)).1 e₁ e₂ e₃ =
              threeWayPhaseProd (phaseRatio θ).1 e₁ e₂ e₃) ↔
          IsClosedTriangle e₁ e₂ e₃))) ∧
    -- T4: Connectome alone does not determine the closed-loop dynamics
    (¬ ∃ Φ : WiringGraph n τ → (Fin n → (Fin n → ℝ) → ℝ),
      ∀ S : FieldOscillatorSystem n τ K, Φ S.graph = S.drive) ∧
    -- T5: Whole state space (with edge-delay continuum) is infinite-dimensional and
    -- undetermined by any finite spatiotemporal sensor grid
    (¬ FiniteDimensional ℝ (WholeState n K τ) ∧
     Cardinal.aleph0 < Module.rank ℝ (WholeState n K τ) ∧
     (∀ (I : StrictlyPositiveCoupling (K × DelayWindow τ)) (S : Finset (K × DelayWindow τ)),
       ¬ ∃ Φ : (S → ℝ) → ℝ, ∀ φ : FieldHistoryState K τ, I.eval φ = Φ (fun s => φ s.1))) := by
  have h1 := T1_graph_produces_field (n := n) (by omega) hd hτ hab K
  have h2 := (T2_field_couples_beyond_graph n hτ (K := SpatialPatch d a b)).2
    emb (ephapticKernel d a b) (fun y z => ephapticKernel_pos y z)
  have h3 := T3_loop_creates_three_way_relations hn hτ emb
  have h4 := T4_connectome_underdetermines_whole (n := n) (by omega) hτ K
  have h5_dim := wholeState_infinite_dimensional n (K := K) hτ
  have : Infinite (K × DelayWindow τ) := infinite_prod_delayWindow hτ
  exact ⟨h1.2.2, ⟨h2.1, h2.2.2.2⟩, ⟨h3.2.1, h3.2.2.1⟩, h4.2,
    ⟨h5_dim.1, h5_dim.2, fun I S => no_finite_grid_determines_coupling I S⟩⟩

end Unification.BitFromIt.FieldOscillators

#print axioms Unification.BitFromIt.FieldOscillators.T1_graph_produces_field
#print axioms Unification.BitFromIt.FieldOscillators.T2_field_couples_beyond_graph
#print axioms Unification.BitFromIt.FieldOscillators.T3_loop_creates_three_way_relations
#print axioms Unification.BitFromIt.FieldOscillators.T4_connectome_underdetermines_whole
#print axioms Unification.BitFromIt.FieldOscillators.T5_whole_state_infinite_dimensional
#print axioms Unification.BitFromIt.FieldOscillators.field_oscillators_headline
