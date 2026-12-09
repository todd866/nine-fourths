import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.ContinuousMap.Compact
import Unification.Clocks
import Unification.OmegaBridge
import Unification.Turbulence
import Unification.BitFromIt.CouplingSpace
import Unification.BitFromIt.FieldOscillators
import Vendor.PaperLib.PiTensorProduct.MatrixMultiplication
import Whole.RecordRank

/-!
# Embedded Field Loops Across Scales, Three-Hop Matrix Multiplication, and Point Readout

Formal companion to *Bit from It: Proofs, Ideas, and Machine-Checked Mathematics* and the
`9 / 4` scaling programme (`AMBITION_LEAN_MAP.md`).

## Scope and Modelling Status

This module generalizes `Unification.BitFromIt.FieldOscillators` from neural oscillators to an
abstract scale-free structure **`EmbeddedFieldLoop`** consisting of:

1. **Generator graph:** `n` units connected by a weighted directed graph `graph : WiringGraph n τ`
   with continuum edge delays drawn from `DelayWindow τ := Set.Icc (-τ) 0` (`τ > 0`), embedded in
   a compact Hausdorff continuum `K` via `emb : SpatialEmbedding n K`.
2. **Field source map:** a linear map `sourceMap : GraphActivity n →ₗ[ℝ] C(K, ℝ)` sending unit
   and edge activity into a continuous spatial field `φ ∈ C(K, ℝ)` through a continuous kernel
   `kernel : C(K × K, ℝ)`.
3. **Nonlinear back-action:** `backAction (φ (emb.unitPos i)) (θ i)` feeding the field value at
   each unit's spatial position back onto that unit's drive.

All four concrete physical/biological instances below (**brain**, **chromosome**, **vesicle array**,
and **turbulence**) are **mathematical models** whose simplifying premises are named explicitly in
their docstrings. We do **not** claim empirically that biological brains, chromosomes, vesicle
arrays, or real Navier–Stokes fluids satisfy these exact model equations or the `SameShape`
morphism hypotheses, nor do we prove physical identifications such as `modes per hop = Re` from
underlying PDEs — all physical identifications stay explicit named hypotheses.

## Main Contents (Items 1–8)

1. **`EmbeddedFieldLoop` and `AdmissibleLoop`** (Section 1): abstract domain-neutral closed-loop
   structure with bijective bridge to `FieldOscillators.FieldOscillatorSystem`.
2. **Abstract Theorems T1–T6 and unified `EmbeddedFieldLoop.all_theorems`** (Section 2):
   re-proved once for `EmbeddedFieldLoop` (graph produces field; embedding matters; field couples
   every non-edge `(j, i)` and every `HasNoInEdges` unit; loop creates irreducible three-way
   relations with closed-triangle phase-shift invariance; connectome underdetermines the whole;
   `WholeState` is infinite-dimensional).
3. **Four concrete model instances** (Section 3):
   - `brainLoop`: neurons, synapses, ephaptic field (`ephapticKernel`);
   - `chromosomeLoop`: loci on a polymer backbone + loop contacts, screened counterion /
     electrostatic field (`screenedElectrostaticKernel`), compaction/accessibility back-action;
   - `vesicleArrayLoop`: vesicles on a tether network, local Ca²⁺ / membrane potential
     (`calciumSpreadKernel`), cooperative fusion back-action;
   - `turbulenceLoop`: vortex structures, regularized Biot–Savart velocity field
     (`biotSavartKernel`), quadratic advective back-action.
   Each instance inherits every theorem of `EmbeddedFieldLoop` by a one-line application of
   `EmbeddedFieldLoop.all_theorems`.
4. **Scale map `SameShape`** (Section 4): instance morphism (maps of units, edges, activities,
   and fields commuting with source and back-action), with identity/composition and proof that it
   preserves three-way mixed second differences, non-pairwiseness, and closed-triangle invariants.
5. **Three-hop loop = matrix multiplication `T_n`** (Section 5): proves that the closed three-hop
   contribution (`unit → field → unit → field → unit → field → back`) with one-hop matrices
   `X, Y, Z : Matrix (Fin n) (Fin n) ℝ` is `(X * Y * Z).trace`, matching
   `Vendor.PaperLib.PiTensorProduct.matMulTensor ℝ n n n`, invariant under
   `Unification.Clocks.shiftAction`, summing `Unification.Clocks.triangle`, matching
   `Whole.RecordRank.RecordRestriction`, and linking to `Unification.OmegaBridge.rectExponent`.
6. **Bridge to the `9 / 4` chain (`P1_from_loop`)** (Section 6): if `n` field modes per hop
   survive erosion inside an `N`-mode loop (`n ≤ N`), the three-hop law restricts to `T_n`;
   premise P1 then reduces to the named hypothesis `ModesPerHopEqRe n Re`.
7. **One point holds the whole, given time** (Section 7):
   - Kalman observability & Hautus/PBH eigenmode criterion (`kalman_observability_determines_state`,
     `hautus_observability_iff_of_diag`, `invisible_eigenvector_breaks_observability`), and proof
     that loop closure (every mode reaching the observation point) gives observability
     (`loop_closure_gives_observability`).
   - Finite-time Vandermonde cap (`finiteTime_vandermonde_mode_cap`, `vandermonde_det_upper_bound`):
     over read window `T > 0` with turnover time `τ > 0` and `ℓ^∞` reconstruction conditioning
     `≤ κ`, at most `1 + κ * (T / τ)` modes are recoverable (explicit constant `κ`).
   - `P1_from_point_readout`: under named physical hypotheses (`T = L² / ν`, `τ = L / U`,
     `Re = U * L / ν`), `T / τ = Re`, capping recoverable modes at `1 + κ * Re` and reducing P1 to
     the named saturation hypothesis `(n : ℝ) = T / τ`.
-/

namespace Unification.BitFromIt.EmbeddedLoop

open Filter Finset Matrix Set
open scoped Topology BigOperators
open Unification.BitFromIt.CouplingSpace
open Unification.BitFromIt.FieldOscillators
open Unification.Clocks
open Vendor.PaperLib.PiTensorProduct
open Whole

/-! ## Section 1: Abstract Structure `EmbeddedFieldLoop` -/

/-- **Abstract embedded graph–field–back-action loop:**
A weighted directed graph of `n` units (`graph : WiringGraph n τ`, carrying continuum edge delays
in `DelayWindow τ = [-τ, 0]`) embedded in a compact continuum `K` (`emb : SpatialEmbedding n K`),
with a linear field source map into `C(K, ℝ)` mediated by a continuous kernel
`kernel : C(K × K, ℝ)`, and a nonlinear back-action `backAction (φ (emb.unitPos i)) (θ i)` of the
field evaluated at each unit's location back onto every unit `i`. -/
structure EmbeddedFieldLoop (n : ℕ) (τ : ℝ) (K : Type*) [TopologicalSpace K] where
  /-- Weighted directed generator graph with continuum edge delays in `[-τ, 0]`. -/
  graph : WiringGraph n τ
  /-- Spatial embedding of units and directed edges into the compact continuum `K`. -/
  emb : SpatialEmbedding n K
  /-- Continuous spatial propagation kernel `G : C(K × K, ℝ)`. -/
  kernel : C(K × K, ℝ)
  /-- Intrinsic drive of each unit `i`. -/
  intrinsicDrive : Fin n → ℝ
  /-- Unit source activity `s_unit(θ_j)` emitted by unit `j` into the field. -/
  unitSource : ℝ → ℝ
  /-- Edge source activity `s_edge(θ_j, θ_k)` emitted along directed edge `j → k` into the field. -/
  edgeSource : ℝ → ℝ → ℝ
  /-- Direct graph coupling `c_dir(θ_i, θ_j)` along directed edge `j → i`. -/
  directCoupling : ℝ → ℝ → ℝ
  /-- Nonlinear back-action `F(φ(x_i), θ_i)` of the field evaluated at unit `i`'s position. -/
  backAction : ℝ → ℝ → ℝ

/-- Linear source map from unit and edge activity `GraphActivity n` to a continuous field
`φ ∈ C(K, ℝ)` mediated by `L.kernel`. -/
def EmbeddedFieldLoop.sourceMap {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (L : EmbeddedFieldLoop n τ K) : GraphActivity n →ₗ[ℝ] C(K, ℝ) :=
  generatedField L.kernel L.graph L.emb

/-- Instantaneous unit and edge activity generated by unit state vector `θ : Fin n → ℝ`. -/
def EmbeddedFieldLoop.activity {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (L : EmbeddedFieldLoop n τ K) (θ : Fin n → ℝ) : GraphActivity n :=
  (fun j => L.unitSource (θ j), fun j k => L.edgeSource (θ j) (θ k))

/-- Instantaneous continuous field `φ_θ ∈ C(K, ℝ)` produced by the embedded graph at state `θ`. -/
def EmbeddedFieldLoop.field {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (L : EmbeddedFieldLoop n τ K) (θ : Fin n → ℝ) : C(K, ℝ) :=
  L.sourceMap (L.activity θ)

/-- Direct graph-only drive on unit `i` (dropping the field and its back-action). -/
def EmbeddedFieldLoop.graphOnlyDrive {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (L : EmbeddedFieldLoop n τ K) (i : Fin n) (θ : Fin n → ℝ) : ℝ :=
  L.intrinsicDrive i + ∑ j : Fin n, L.graph.weight j i * L.directCoupling (θ i) (θ j)

/-- Full closed-loop drive on unit `i`: direct graph drive plus nonlinear field back-action read
at unit `i`'s spatial position `L.emb.unitPos i`. -/
def EmbeddedFieldLoop.drive {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (L : EmbeddedFieldLoop n τ K) (i : Fin n) (θ : Fin n → ℝ) : ℝ :=
  L.graphOnlyDrive i θ + L.backAction (L.field θ (L.emb.unitPos i)) (θ i)

/-- Continuum-delayed graph activity reading each edge's history at lag `L.graph.delay j k`. -/
def EmbeddedFieldLoop.delayedActivity {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (L : EmbeddedFieldLoop n τ K) (θ : Fin n → ℝ) (h : EdgeDelayState n τ) : GraphActivity n :=
  (fun j => L.unitSource (θ j), fun j k => L.edgeSource (h j k (L.graph.delay j k)) (θ k))

/-- Continuum-delayed continuous field generated by unit and delayed edge activities. -/
def EmbeddedFieldLoop.delayedField {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (L : EmbeddedFieldLoop n τ K) (θ : Fin n → ℝ) (h : EdgeDelayState n τ) : C(K, ℝ) :=
  L.sourceMap (L.delayedActivity θ h)

/-- Full closed-loop drive with continuum edge delays evaluated on `EdgeDelayState n τ`. -/
def EmbeddedFieldLoop.delayedDrive {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (L : EmbeddedFieldLoop n τ K) (i : Fin n) (θ : Fin n → ℝ) (h : EdgeDelayState n τ) : ℝ :=
  L.intrinsicDrive i +
  (∑ j : Fin n, L.graph.weight j i * L.directCoupling (θ i) (h j i (L.graph.delay j i))) +
  L.backAction (L.delayedField θ h (L.emb.unitPos i)) (θ i)

/-- Effective field weight from unit `m` onto unit `i`'s spatial position (unit source plus all
weighted outgoing edge sources, for presynaptic `edgeSource x _ = unitSource x`). -/
def EmbeddedFieldLoop.effWeight {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (L : EmbeddedFieldLoop n τ K) (i m : Fin n) : ℝ :=
  L.kernel (L.emb.unitPos i, L.emb.unitPos m) +
  ∑ r : Fin n, L.kernel (L.emb.unitPos i, L.emb.edgePos m r) * L.graph.weight m r

/-- Effective closed-loop dynamical coupling from unit `j` to unit `i`. -/
def LoopEffectivelyCoupled {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (L : EmbeddedFieldLoop n τ K) (j i : Fin n) : Prop :=
  ∃ (θ : Fin n → ℝ) (θ_j' : ℝ), L.drive i θ ≠ L.drive i (Function.update θ j θ_j')

/-- Direct graph-only dynamical coupling from unit `j` to unit `i` (without the field). -/
def LoopGraphOnlyCoupled {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (L : EmbeddedFieldLoop n τ K) (j i : Fin n) : Prop :=
  ∃ (θ : Fin n → ℝ) (θ_j' : ℝ),
    L.graphOnlyDrive i θ ≠ L.graphOnlyDrive i (Function.update θ j θ_j')

/-- Canonical view of an `EmbeddedFieldLoop` as a `FieldOscillators.FieldOscillatorSystem`. -/
def EmbeddedFieldLoop.toOscillatorSystem {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (L : EmbeddedFieldLoop n τ K) : FieldOscillatorSystem n τ K where
  graph := L.graph
  emb := L.emb
  kernel := L.kernel
  omega := L.intrinsicDrive
  somaCurrent := L.unitSource
  synCurrent := L.edgeSource
  synDrive := L.directCoupling
  backAction := L.backAction

/-- Canonical lift of a `FieldOscillators.FieldOscillatorSystem` to an `EmbeddedFieldLoop`. -/
def ofOscillatorSystem {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (S : FieldOscillatorSystem n τ K) : EmbeddedFieldLoop n τ K where
  graph := S.graph
  emb := S.emb
  kernel := S.kernel
  intrinsicDrive := S.omega
  unitSource := S.somaCurrent
  edgeSource := S.synCurrent
  directCoupling := S.synDrive
  backAction := S.backAction

theorem EmbeddedFieldLoop.toOscillatorSystem_drive {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (L : EmbeddedFieldLoop n τ K) :
    L.toOscillatorSystem.drive = L.drive := rfl

theorem EmbeddedFieldLoop.ofOscillatorSystem_toOscillatorSystem {n : ℕ} {τ : ℝ} {K : Type*}
    [TopologicalSpace K] (L : EmbeddedFieldLoop n τ K) :
    ofOscillatorSystem L.toOscillatorSystem = L := rfl

/-- Standard modelling hypotheses on an `EmbeddedFieldLoop` sufficient to inherit all six
abstract theorems at once: `3 ≤ n` units, `τ > 0`, nonnegative graph weights, strictly positive
separating kernel, presynaptic edge source, nonnegative non-constant unit source, and quadratic
back-action `α(θ) φ + β(θ) φ²` with `α ≥ 0` and `β > 0`. -/
structure AdmissibleLoop {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (L : EmbeddedFieldLoop n τ K) : Prop where
  hn : 3 ≤ n
  hτ : 0 < τ
  hW_nn : ∀ u v : Fin n, 0 ≤ L.graph.weight u v
  hG_pos : ∀ y z : K, 0 < L.kernel (y, z)
  hG_sep : ∃ p q : K, L.kernel (p, p) ≠ L.kernel (p, q)
  hpre : L.edgeSource = fun x _ => L.unitSource x
  hs_nn : ∀ x : ℝ, 0 ≤ L.unitSource x
  hs_nontriv : ∃ a b : ℝ, L.unitSource a < L.unitSource b
  hF_quad : ∃ α β : ℝ → ℝ,
    (L.backAction = fun φ θ_i => α θ_i * φ + β θ_i * φ ^ 2) ∧
    (∀ x : ℝ, 0 ≤ α x) ∧ (∀ x : ℝ, 0 < β x)

/-! ## Section 2: Abstract Theorems (Re-proved Once for `EmbeddedFieldLoop`) -/

/-- **Abstract T1 (The graph produces the field):** `L.sourceMap` is a linear functional of
`GraphActivity n` into `C(K, ℝ)`, and `L.field θ = L.sourceMap (L.activity θ)`. -/
theorem EmbeddedFieldLoop.graph_produces_field {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (L : EmbeddedFieldLoop n τ K) (θ : Fin n → ℝ) (y : K) :
    L.field θ = L.sourceMap (L.activity θ) ∧
    L.field θ y =
      (∑ j : Fin n, L.kernel (y, L.emb.unitPos j) * L.unitSource (θ j)) +
      (∑ j : Fin n, ∑ k : Fin n,
        L.kernel (y, L.emb.edgePos j k) * (L.graph.weight j k * L.edgeSource (θ j) (θ k))) :=
  ⟨rfl, generatedField_apply L.kernel L.graph L.emb (L.activity θ) y⟩

/-- **Abstract T2 (The embedding matters):** For any `n ≥ 1`, `τ > 0`, and separating kernel
`L.kernel`, two spatial embeddings of the exact same graph `L.graph` with identical activity
produce strictly different fields, and no function of `(graph, activity)` alone determines the
field. -/
theorem EmbeddedFieldLoop.embedding_matters {n : ℕ} (hn : 1 ≤ n) {τ : ℝ} (hτ : 0 < τ)
    {K : Type*} [TopologicalSpace K] (L : EmbeddedFieldLoop n τ K)
    {p q : K} (hsep : ∃ y : K, L.kernel (y, p) ≠ L.kernel (y, q)) :
    (∃ (emb₁ emb₂ : SpatialEmbedding n K) (act : GraphActivity n),
      emb₁ ≠ emb₂ ∧
      generatedField L.kernel L.graph emb₁ act ≠ generatedField L.kernel L.graph emb₂ act) ∧
    ¬ ∃ Φ : WiringGraph n τ → GraphActivity n → C(K, ℝ),
      ∀ (emb : SpatialEmbedding n K) (g : WiringGraph n τ) (act : GraphActivity n),
        Φ g act = generatedField L.kernel g emb act :=
  ⟨two_embeddings_different_fields hn L.kernel L.graph hsep,
   wiring_alone_does_not_determine_field hn hτ L.kernel hsep⟩

/-- Without the field, a missing directed edge `j ↛ i` (`¬ HasEdge L.graph j i`, with `j ≠ i`)
produces zero direct graph-only coupling from `j` to `i` (even when `i` has other incoming
edges). -/
theorem EmbeddedFieldLoop.not_graphOnlyCoupled_of_not_hasEdge {n : ℕ} {τ : ℝ}
    {K : Type*} [TopologicalSpace K] (L : EmbeddedFieldLoop n τ K)
    {j i : Fin n} (hji : j ≠ i) (hnoedge : ¬ HasEdge L.graph j i) :
    ¬ LoopGraphOnlyCoupled L j i := by
  have hw0 : L.graph.weight j i = 0 := not_not.mp hnoedge
  rintro ⟨θ, θ_j', hne⟩
  apply hne
  unfold EmbeddedFieldLoop.graphOnlyDrive
  have hi : Function.update θ j θ_j' i = θ i := Function.update_of_ne (Ne.symm hji) _ _
  rw [hi]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hmj : m = j
  · subst hmj
    simp [hw0]
  · simp [Function.update_of_ne hmj]

/-- Presynaptic field expansion at unit `i`'s location in terms of `L.effWeight i m`. -/
theorem EmbeddedFieldLoop.field_at_unit_eq_sum_effWeight {n : ℕ} {τ : ℝ}
    {K : Type*} [TopologicalSpace K] (L : EmbeddedFieldLoop n τ K)
    (hpre : L.edgeSource = fun x _ => L.unitSource x) (i : Fin n) (θ : Fin n → ℝ) :
    L.field θ (L.emb.unitPos i) = ∑ m : Fin n, L.effWeight i m * L.unitSource (θ m) :=
  field_at_unit_eq_sum_effFieldWeight L.toOscillatorSystem hpre i θ

/-- **Abstract T3 (The field couples what the graph does not):**
For any distinct units `j ≠ i` with no direct graph edge `j ↛ i` (`¬ HasEdge L.graph j i`),
under nonnegative weights, nonnegative kernel with `0 < G(x_i, x_j)`, presynaptic edge source,
nonnegative non-constant unit source, and strictly monotone back-action on `[0, ∞)`:
unit `j` has **zero** graph-only coupling onto `i`, yet **is** effectively coupled onto `i`
through the field. Moreover, if `HasNoInEdges L.graph i`, then `¬ HasDirectedPath L.graph j i`. -/
theorem EmbeddedFieldLoop.field_couples_non_edge {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (L : EmbeddedFieldLoop n τ K) {j i : Fin n} (hji : j ≠ i)
    (hnoedge : ¬ HasEdge L.graph j i)
    (hW : ∀ u v : Fin n, 0 ≤ L.graph.weight u v)
    (hG_nn : ∀ y z : K, 0 ≤ L.kernel (y, z))
    (hreach : 0 < L.kernel (L.emb.unitPos i, L.emb.unitPos j))
    (hpre : L.edgeSource = fun x _ => L.unitSource x)
    (hs_nn : ∀ x : ℝ, 0 ≤ L.unitSource x)
    {a b : ℝ} (hs_lt : L.unitSource a < L.unitSource b)
    (hF_mono : ∀ u v θ_i : ℝ, 0 ≤ u → u < v → L.backAction u θ_i < L.backAction v θ_i) :
    ¬ LoopGraphOnlyCoupled L j i ∧
    LoopEffectivelyCoupled L j i ∧
    (HasNoInEdges L.graph i → ¬ HasDirectedPath L.graph j i) := by
  have hnog := L.not_graphOnlyCoupled_of_not_hasEdge hji hnoedge
  refine ⟨hnog, ?_, fun hno => no_directedPath_of_hasNoInEdges hno j⟩
  let θ : Fin n → ℝ := fun _ => a
  let θ' : Fin n → ℝ := Function.update θ j b
  refine ⟨θ, b, ?_⟩
  change L.drive i θ ≠ L.drive i θ'
  have hgo : L.graphOnlyDrive i θ = L.graphOnlyDrive i θ' := by
    by_contra hneq
    exact hnog ⟨θ, b, hneq⟩
  have hθ'i : θ' i = θ i := by simp [θ', Function.update_of_ne (Ne.symm hji)]
  have heff_nn : ∀ m : Fin n, 0 ≤ L.effWeight i m := fun m =>
    add_nonneg (hG_nn _ _) (Finset.sum_nonneg fun r _ => mul_nonneg (hG_nn _ _) (hW m r))
  have heff_pos : 0 < L.effWeight i j := by
    unfold EmbeddedFieldLoop.effWeight
    have hsum_nn : 0 ≤ ∑ r : Fin n, L.kernel (L.emb.unitPos i, L.emb.edgePos j r) *
        L.graph.weight j r :=
      Finset.sum_nonneg fun r _ => mul_nonneg (hG_nn _ _) (hW j r)
    linarith
  have hφ_nn : 0 ≤ L.field θ (L.emb.unitPos i) := by
    rw [L.field_at_unit_eq_sum_effWeight hpre i θ]
    exact Finset.sum_nonneg fun m _ => mul_nonneg (heff_nn m) (hs_nn _)
  have hφ_lt : L.field θ (L.emb.unitPos i) < L.field θ' (L.emb.unitPos i) := by
    rw [L.field_at_unit_eq_sum_effWeight hpre i θ, L.field_at_unit_eq_sum_effWeight hpre i θ']
    refine Finset.sum_lt_sum (fun m _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
    · by_cases hmj : m = j
      · subst hmj
        simp only [θ, θ', Function.update_self]
        exact mul_le_mul_of_nonneg_left hs_lt.le (heff_nn m)
      · simp [θ', Function.update_of_ne hmj]
    · simp only [θ, θ', Function.update_self]
      exact mul_lt_mul_of_pos_left hs_lt heff_pos
  have hF_lt := hF_mono _ _ (θ i) hφ_nn hφ_lt
  simp only [EmbeddedFieldLoop.drive, hgo, hθ'i]
  exact ne_of_lt (by linarith)

/-- **Abstract T4 (The loop has three-way, triangle-invariant relations):**
1. The graph-only drive is always pairwise (`IsPairwiseDrive`), and the linear field layer has
   zero mixed second difference between any two distinct units `j ≠ k`.
2. Under `AdmissibleLoop L`, the quadratic back-action creates an irreducible three-way drive
   (`¬ IsPairwiseDrive i (L.drive i)`) on **every** unit `i : Fin n`.
3. Three-way pairwise-phase products on non-self edges survive independent phase-origin shifts
   `θ m ↦ θ m + δ m` if and only if they form a closed directed triangle (`IsClosedTriangle`),
   whereas individual off-diagonal pairs do not (`Unification.Clocks.entry_not_shiftInvariant`). -/
theorem EmbeddedFieldLoop.loop_three_way_triangle_invariant {n : ℕ} {τ : ℝ}
    {K : Type*} [TopologicalSpace K] (L : EmbeddedFieldLoop n τ K) (hL : AdmissibleLoop L) :
    (∀ i : Fin n, IsPairwiseDrive i (L.graphOnlyDrive i)) ∧
    (∀ (j k : Fin n) (_ : j ≠ k) (a a' b b' : ℝ) (θ₀ : Fin n → ℝ) (y : K),
      FieldOscillators.mixedSecondDiff j k a a' b b' θ₀ (fun θ => L.field θ y) = 0) ∧
    (∀ i : Fin n, ¬ IsPairwiseDrive i (L.drive i)) ∧
    ((∀ e₁ e₂ e₃ : Fin n × Fin n,
        e₁.1 ≠ e₁.2 → e₂.1 ≠ e₂.2 → e₃.1 ≠ e₃.2 →
        ((∀ θ δ : Fin n → ℝ,
            threeWayPhaseProd (phaseRatio (fun m => θ m + δ m)).1 e₁ e₂ e₃ =
              threeWayPhaseProd (phaseRatio θ).1 e₁ e₂ e₃) ↔
          IsClosedTriangle e₁ e₂ e₃)) ∧
      (∀ p q : Fin n, p ≠ q →
        ¬ ShiftInvariant (fun X : NonzeroPairData (Fin n) ℂ => X.1 p q))) := by
  refine ⟨fun i => graphOnlyDrive_isPairwise L.toOscillatorSystem i,
    fun j k hjk a a' b b' θ₀ y =>
      field_layer_mixedSecondDiff_zero L.toOscillatorSystem hL.hpre hjk a a' b b' θ₀ y,
    ?_,
    ⟨fun e₁ e₂ e₃ h1 h2 h3 => (threeWayPhaseProd_invariant_iff_closedTriangle h1 h2 h3).1,
     fun p q hpq => entry_not_shiftInvariant hpq⟩⟩
  intro i
  obtain ⟨a, b, hs_lt⟩ := hL.hs_nontriv
  obtain ⟨α, β, hF_quad, _, hβ_pos⟩ := hL.hF_quad
  -- Since `3 ≤ n`, pick two distinct units `j, k` both distinct from `i`.
  have hcard : 2 ≤ (Finset.univ.erase i : Finset (Fin n)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have := hL.hn
    omega
  have h1lt : 1 < (Finset.univ.erase i : Finset (Fin n)).card := by omega
  obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.mp h1lt
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  have hik : i ≠ k := (Finset.mem_erase.mp hk).1.symm
  have heff_pos : ∀ m : Fin n, 0 < effFieldWeight L.toOscillatorSystem i m := fun m => by
    unfold effFieldWeight EmbeddedFieldLoop.toOscillatorSystem
    have hsum_nn : 0 ≤ ∑ r : Fin n, L.kernel (L.emb.unitPos i, L.emb.edgePos m r) *
        L.graph.weight m r :=
      Finset.sum_nonneg fun r _ => mul_nonneg (hL.hG_pos _ _).le (hL.hW_nn m r)
    linarith [hL.hG_pos (L.emb.unitPos i) (L.emb.unitPos m)]
  exact quadratic_backAction_not_pairwise L.toOscillatorSystem hL.hpre α β hF_quad
    hij hik hjk (fun _ => 0) (hβ_pos 0).ne' (heff_pos j).ne' (heff_pos k).ne'
    hs_lt.ne' hs_lt.ne'

/-- **Abstract T5 (The connectome underdetermines the whole):**
For any `L : EmbeddedFieldLoop n τ K` with `2 ≤ n`, `τ > 0`, and a separating positive kernel:
1. Two `EmbeddedFieldLoop`s with the exact same `graph = L.graph`, `kernel = L.kernel`, and
   `backAction` differ in their dynamics via `emb` alone;
2. Two `EmbeddedFieldLoop`s with the exact same `graph = L.graph`, `kernel = L.kernel`, and
   `emb = L.emb` differ in their dynamics via `backAction` alone;
3. No function `Φ : WiringGraph n τ → (Fin n → (Fin n → ℝ) → ℝ)` determines `L.drive`. -/
theorem EmbeddedFieldLoop.connectome_underdetermines_whole {n : ℕ} (hn : 2 ≤ n) {τ : ℝ}
    {K : Type*} [TopologicalSpace K] (L : EmbeddedFieldLoop n τ K)
    {p q : K} (hsep : L.kernel (p, p) ≠ L.kernel (p, q))
    (hG0 : L.kernel (L.emb.unitPos ⟨0, by omega⟩, L.emb.unitPos ⟨0, by omega⟩) ≠ 0) :
    (∃ L₁ L₂ : EmbeddedFieldLoop n τ K,
      L₁.graph = L.graph ∧ L₂.graph = L.graph ∧
      L₁.kernel = L.kernel ∧ L₂.kernel = L.kernel ∧
      L₁.backAction = L₂.backAction ∧ L₁.emb ≠ L₂.emb ∧ L₁.drive ≠ L₂.drive) ∧
    (∃ L₁ L₂ : EmbeddedFieldLoop n τ K,
      L₁.graph = L.graph ∧ L₂.graph = L.graph ∧
      L₁.kernel = L.kernel ∧ L₂.kernel = L.kernel ∧
      L₁.emb = L.emb ∧ L₂.emb = L.emb ∧ L₁.backAction ≠ L₂.backAction ∧ L₁.drive ≠ L₂.drive) ∧
    ¬ ∃ Φ : WiringGraph n τ → (Fin n → (Fin n → ℝ) → ℝ),
      ∀ M : EmbeddedFieldLoop n τ K, Φ M.graph = M.drive := by
  obtain ⟨S₁, S₂, hg1, hg2, hk1, hk2, hF, hemb, hdrv⟩ :=
    same_graph_different_dynamics_via_embedding hn L.graph L.kernel hsep
  obtain ⟨R₁, R₂, rhg1, rhg2, rhe1, rhe2, rhk1, rhk2, rhF, rhdrv⟩ :=
    same_graph_different_dynamics_via_response (by omega) L.graph L.emb L.kernel hG0
  refine ⟨⟨ofOscillatorSystem S₁, ofOscillatorSystem S₂, hg1, hg2, hk1, hk2, hF, hemb, hdrv⟩,
    ⟨ofOscillatorSystem R₁, ofOscillatorSystem R₂, rhg1, rhg2, rhk1, rhk2, rhe1, rhe2, rhF, rhdrv⟩,
    ?_⟩
  rintro ⟨Φ, hΦ⟩
  have heq : (ofOscillatorSystem S₁).drive = (ofOscillatorSystem S₂).drive := by
    rw [← hΦ (ofOscillatorSystem S₁), ← hΦ (ofOscillatorSystem S₂)]
    exact congrArg Φ (hg1.trans hg2.symm)
  exact hdrv heq

/-- **Abstract T6 (The state is infinite-dimensional):**
For any compact Hausdorff infinite continuum `K`, `1 ≤ n`, and `0 < τ`, the full state space
`WholeState n K τ` (unit states × continuum edge-delay histories × spatiotemporal field history)
is not finite-dimensional with `ℵ₀ < Module.rank`, no finite spatiotemporal or spatial sensor
grid determines a strictly positive coupling, and no finite clocked lag stack `ClockedLagState`
factors an injective drive on `WholeState n K τ`. -/
theorem EmbeddedFieldLoop.whole_state_infinite_dimensional {n : ℕ} (hn : 1 ≤ n) {τ : ℝ}
    (hτ : 0 < τ) (K : Type*) [TopologicalSpace K] [CompactSpace K] [T2Space K] [Infinite K] :
    (¬ FiniteDimensional ℝ (WholeState n K τ) ∧
     Cardinal.aleph0 < Module.rank ℝ (WholeState n K τ) ∧
     ¬ FiniteDimensional ℝ (EdgeDelayState n τ) ∧
     ¬ FiniteDimensional ℝ (FieldHistoryState K τ)) ∧
    ((∀ (I : StrictlyPositiveCoupling (K × DelayWindow τ)) (S : Finset (K × DelayWindow τ)),
        ¬ ∃ Φ : (S → ℝ) → ℝ, ∀ φ : FieldHistoryState K τ, I.eval φ = Φ (fun s => φ s.1)) ∧
      (∀ (I : StrictlyPositiveCoupling K) (S : Finset K),
        ¬ ∃ Φ : (S → ℝ) → ℝ, ∀ φ : C(K, ℝ), I.eval φ = Φ (fun s => φ s.1))) ∧
    (∀ (L_lag N : ℕ) {α : Type*} (T : WholeState n K τ → α), Function.Injective T →
      ¬ ∃ (P : WholeState n K τ →ₗ[ℝ] ClockedLagState L_lag N) (Φ : ClockedLagState L_lag N → α),
        ∀ s : WholeState n K τ, T s = Φ (P s)) := by
  have : Infinite (K × DelayWindow τ) := infinite_prod_delayWindow hτ
  exact ⟨⟨(FieldOscillators.wholeState_infinite_dimensional n (K := K) hτ).1,
      (FieldOscillators.wholeState_infinite_dimensional n (K := K) hτ).2,
      (edgeDelayState_infinite_dimensional hn hτ).1,
      (fieldHistoryState_infinite_dimensional (K := K) hτ).1⟩,
    ⟨fun I S => no_finite_grid_determines_coupling I S,
     fun I S => no_finite_grid_determines_coupling I S⟩,
    fun L_lag N α T hT => no_clocked_stack_factors_wholeState_drive hτ hT⟩

/-- Conjunction of all six abstract theorems for an `EmbeddedFieldLoop`. -/
def AllLoopTheorems {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (L : EmbeddedFieldLoop n τ K) : Prop :=
  -- (1) The graph produces the field
  (∀ θ y, L.field θ = L.sourceMap (L.activity θ) ∧
    L.field θ y =
      (∑ j : Fin n, L.kernel (y, L.emb.unitPos j) * L.unitSource (θ j)) +
      (∑ j : Fin n, ∑ k : Fin n,
        L.kernel (y, L.emb.edgePos j k) * (L.graph.weight j k * L.edgeSource (θ j) (θ k)))) ∧
  -- (2) The embedding matters
  ((∃ (emb₁ emb₂ : SpatialEmbedding n K) (act : GraphActivity n),
      emb₁ ≠ emb₂ ∧
      generatedField L.kernel L.graph emb₁ act ≠ generatedField L.kernel L.graph emb₂ act) ∧
    ¬ ∃ Φ : WiringGraph n τ → GraphActivity n → C(K, ℝ),
      ∀ (emb : SpatialEmbedding n K) (g : WiringGraph n τ) (act : GraphActivity n),
        Φ g act = generatedField L.kernel g emb act) ∧
  -- (3) The field couples what the graph does not
  (∀ j i : Fin n, j ≠ i → ¬ HasEdge L.graph j i →
    ¬ LoopGraphOnlyCoupled L j i ∧ LoopEffectivelyCoupled L j i ∧
    (HasNoInEdges L.graph i → ¬ HasDirectedPath L.graph j i)) ∧
  -- (4) The loop has three-way, triangle-invariant relations
  ((∀ i : Fin n, IsPairwiseDrive i (L.graphOnlyDrive i)) ∧
    (∀ i : Fin n, ¬ IsPairwiseDrive i (L.drive i)) ∧
    ((∀ e₁ e₂ e₃ : Fin n × Fin n,
        e₁.1 ≠ e₁.2 → e₂.1 ≠ e₂.2 → e₃.1 ≠ e₃.2 →
        ((∀ θ δ : Fin n → ℝ,
            threeWayPhaseProd (phaseRatio (fun m => θ m + δ m)).1 e₁ e₂ e₃ =
              threeWayPhaseProd (phaseRatio θ).1 e₁ e₂ e₃) ↔
          IsClosedTriangle e₁ e₂ e₃)) ∧
      (∀ p q : Fin n, p ≠ q →
        ¬ ShiftInvariant (fun X : NonzeroPairData (Fin n) ℂ => X.1 p q)))) ∧
  -- (5) The connectome underdetermines the whole
  (¬ ∃ Φ : WiringGraph n τ → (Fin n → (Fin n → ℝ) → ℝ),
    ∀ M : EmbeddedFieldLoop n τ K, Φ M.graph = M.drive) ∧
  -- (6) The state is infinite-dimensional
  (¬ FiniteDimensional ℝ (WholeState n K τ) ∧
   Cardinal.aleph0 < Module.rank ℝ (WholeState n K τ) ∧
   (∀ (I : StrictlyPositiveCoupling (K × DelayWindow τ)) (S : Finset (K × DelayWindow τ)),
     ¬ ∃ Φ : (S → ℝ) → ℝ, ∀ φ : FieldHistoryState K τ, I.eval φ = Φ (fun s => φ s.1)))

/-- **Unified Inheritance Theorem (`EmbeddedFieldLoop.all_theorems`):**
Any concrete instance `L : EmbeddedFieldLoop n τ K` over a compact Hausdorff infinite continuum `K`
satisfying `AdmissibleLoop L` inherits all six abstract theorems in one step. -/
theorem EmbeddedFieldLoop.all_theorems {n : ℕ} {τ : ℝ} {K : Type*}
    [TopologicalSpace K] [CompactSpace K] [T2Space K] [Infinite K]
    (L : EmbeddedFieldLoop n τ K) (hL : AdmissibleLoop L) :
    AllLoopTheorems L := by
  obtain ⟨p, q, hsep⟩ := hL.hG_sep
  obtain ⟨a, b, hs_lt⟩ := hL.hs_nontriv
  obtain ⟨α, β, hF_quad, hα_nn, hβ_pos⟩ := hL.hF_quad
  have h1 : ∀ θ y, _ := fun θ y => L.graph_produces_field θ y
  have h2 := L.embedding_matters (by have := hL.hn; omega) hL.hτ ⟨p, hsep⟩
  have hF_mono : ∀ u v θ_i : ℝ, 0 ≤ u → u < v → L.backAction u θ_i < L.backAction v θ_i := by
    intro u v θ_i hu huv
    rw [hF_quad]
    have hα := hα_nn θ_i
    have hβ := hβ_pos θ_i
    have hsq : u ^ 2 < v ^ 2 := by nlinarith
    have hlin : α θ_i * u ≤ α θ_i * v := mul_le_mul_of_nonneg_left huv.le hα
    have hqlt : β θ_i * u ^ 2 < β θ_i * v ^ 2 := mul_lt_mul_of_pos_left hsq hβ
    linarith
  have h3 : ∀ j i : Fin n, j ≠ i → ¬ HasEdge L.graph j i → _ := fun j i hji hno =>
    L.field_couples_non_edge hji hno hL.hW_nn (fun y z => (hL.hG_pos y z).le)
      (hL.hG_pos _ _) hL.hpre hL.hs_nn hs_lt hF_mono
  have h4 := L.loop_three_way_triangle_invariant hL
  have h5 := L.connectome_underdetermines_whole (by have := hL.hn; omega) hsep
    (hL.hG_pos _ _).ne'
  have : Infinite (K × DelayWindow τ) := infinite_prod_delayWindow hL.hτ
  have h6_dim := FieldOscillators.wholeState_infinite_dimensional n (K := K) hL.hτ
  exact ⟨h1, h2, h3, ⟨h4.1, h4.2.2.1, h4.2.2.2⟩, h5.2.2,
    ⟨h6_dim.1, h6_dim.2, fun I S => no_finite_grid_determines_coupling I S⟩⟩

/-! ## Section 3: Four Concrete Model Instances (Brain, Chromosome, Vesicle Array, Turbulence) -/

/-- Squared Euclidean distance on `SpatialPatch d a b × SpatialPatch d a b`, proved continuous. -/
private def patchSqDist (d : ℕ) (a b : Fin d → ℝ) :
    C(SpatialPatch d a b × SpatialPatch d a b, ℝ) where
  toFun p := ∑ r : Fin d, (p.1.1 r - p.2.1 r) ^ 2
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
    exact hsum_cont Finset.univ

private theorem patchSqDist_nonneg {d : ℕ} {a b : Fin d → ℝ}
    (y z : SpatialPatch d a b) : 0 ≤ patchSqDist d a b (y, z) := by
  change 0 ≤ ∑ r : Fin d, (y.1 r - z.1 r) ^ 2
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem patchSqDist_self {d : ℕ} {a b : Fin d → ℝ}
    (y : SpatialPatch d a b) : patchSqDist d a b (y, y) = 0 := by
  simp [patchSqDist]

private theorem patchSqDist_pos_of_ne {d : ℕ} {a b : Fin d → ℝ}
    {y z : SpatialPatch d a b} (hne : y ≠ z) : 0 < patchSqDist d a b (y, z) := by
  have hex : ∃ r : Fin d, y.1 r ≠ z.1 r := by
    by_contra hall
    push Not at hall
    exact hne (Subtype.ext (funext hall))
  rcases hex with ⟨r₀, hr₀⟩
  change 0 < ∑ r : Fin d, (y.1 r - z.1 r) ^ 2
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨r₀, Finset.mem_univ r₀, sq_pos_of_ne_zero (sub_ne_zero.mpr hr₀)⟩

/-- Regularized screened electrostatic / counterion kernel on `SpatialPatch d a b`:
`G_κ(y, z) = exp(-κ ‖y - z‖²) / (1 + ‖y - z‖²)` for screening rate `κ ≥ 0`. -/
noncomputable def screenedElectrostaticKernel (d : ℕ) (a b : Fin d → ℝ) (κ : ℝ) :
    C(SpatialPatch d a b × SpatialPatch d a b, ℝ) where
  toFun p := Real.exp (-κ * patchSqDist d a b p) / (1 + patchSqDist d a b p)
  continuous_toFun := by
    have hnum : Continuous fun p : SpatialPatch d a b × SpatialPatch d a b =>
        Real.exp (-κ * patchSqDist d a b p) :=
      Real.continuous_exp.comp (continuous_const.mul (patchSqDist d a b).continuous)
    have hden : Continuous fun p : SpatialPatch d a b × SpatialPatch d a b =>
        1 + patchSqDist d a b p :=
      continuous_const.add (patchSqDist d a b).continuous
    refine hnum.div hden fun p => ?_
    show (1 : ℝ) + patchSqDist d a b p ≠ 0
    have hnn := patchSqDist_nonneg p.1 p.2
    exact ne_of_gt (by linarith)

theorem screenedElectrostaticKernel_pos {d : ℕ} {a b : Fin d → ℝ} (κ : ℝ)
    (y z : SpatialPatch d a b) : 0 < screenedElectrostaticKernel d a b κ (y, z) := by
  change 0 < Real.exp (-κ * patchSqDist d a b (y, z)) / (1 + patchSqDist d a b (y, z))
  have hnn := patchSqDist_nonneg y z
  positivity

theorem screenedElectrostaticKernel_separates {d : ℕ} {a b : Fin d → ℝ} {κ : ℝ} (hκ : 0 ≤ κ)
    {p q : SpatialPatch d a b} (hne : p ≠ q) :
    screenedElectrostaticKernel d a b κ (p, p) ≠ screenedElectrostaticKernel d a b κ (p, q) := by
  have hself : screenedElectrostaticKernel d a b κ (p, p) = 1 := by
    change Real.exp (-κ * patchSqDist d a b (p, p)) / (1 + patchSqDist d a b (p, p)) = 1
    simp [patchSqDist_self]
  rw [hself]
  change (1 : ℝ) ≠ Real.exp (-κ * patchSqDist d a b (p, q)) / (1 + patchSqDist d a b (p, q))
  have hpos := patchSqDist_pos_of_ne hne
  have hexp_le : Real.exp (-κ * patchSqDist d a b (p, q)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hlt : Real.exp (-κ * patchSqDist d a b (p, q)) / (1 + patchSqDist d a b (p, q)) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  exact ne_of_gt hlt

/-- Regularized diffusive Ca²⁺ / membrane-potential spread kernel on `SpatialPatch d a b`:
`G_λ(y, z) = 1 / (1 + λ ‖y - z‖²)` for decay constant `λ > 0`. -/
noncomputable def calciumSpreadKernel (d : ℕ) (a b : Fin d → ℝ) (lam : ℝ) (hlam : 0 < lam) :
    C(SpatialPatch d a b × SpatialPatch d a b, ℝ) where
  toFun p := 1 / (1 + lam * patchSqDist d a b p)
  continuous_toFun := by
    refine continuous_const.div
      (continuous_const.add (continuous_const.mul (patchSqDist d a b).continuous)) fun p => ?_
    show (1 : ℝ) + lam * patchSqDist d a b p ≠ 0
    have hnn := patchSqDist_nonneg p.1 p.2
    exact ne_of_gt (by nlinarith)

theorem calciumSpreadKernel_pos {d : ℕ} {a b : Fin d → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (y z : SpatialPatch d a b) : 0 < calciumSpreadKernel d a b lam hlam (y, z) := by
  change 0 < 1 / (1 + lam * patchSqDist d a b (y, z))
  have hnn := patchSqDist_nonneg y z
  have : 0 < 1 + lam * patchSqDist d a b (y, z) := by nlinarith
  positivity

theorem calciumSpreadKernel_separates {d : ℕ} {a b : Fin d → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {p q : SpatialPatch d a b} (hne : p ≠ q) :
    calciumSpreadKernel d a b lam hlam (p, p) ≠ calciumSpreadKernel d a b lam hlam (p, q) := by
  have hself : calciumSpreadKernel d a b lam hlam (p, p) = 1 := by
    change 1 / (1 + lam * patchSqDist d a b (p, p)) = 1
    simp [patchSqDist_self]
  rw [hself]
  change (1 : ℝ) ≠ 1 / (1 + lam * patchSqDist d a b (p, q))
  have hpos := patchSqDist_pos_of_ne hne
  have hlt : 1 / (1 + lam * patchSqDist d a b (p, q)) < 1 := by
    rw [div_lt_one (by nlinarith)]
    nlinarith
  exact ne_of_gt hlt

/-- Regularized 3D Biot–Savart inverse-square velocity kernel on `SpatialPatch d a b` with
vortex core radius `δ > 0`: `G_BS(y, z) = 1 / (δ² + ‖y - z‖²)`. -/
noncomputable def biotSavartKernel (d : ℕ) (a b : Fin d → ℝ) (δ : ℝ) (hδ : 0 < δ) :
    C(SpatialPatch d a b × SpatialPatch d a b, ℝ) where
  toFun p := 1 / (δ ^ 2 + patchSqDist d a b p)
  continuous_toFun := by
    refine continuous_const.div (continuous_const.add (patchSqDist d a b).continuous) fun p => ?_
    show δ ^ 2 + patchSqDist d a b p ≠ 0
    have hnn := patchSqDist_nonneg p.1 p.2
    have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
    exact ne_of_gt (by linarith)

theorem biotSavartKernel_pos {d : ℕ} {a b : Fin d → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (y z : SpatialPatch d a b) : 0 < biotSavartKernel d a b δ hδ (y, z) := by
  change 0 < 1 / (δ ^ 2 + patchSqDist d a b (y, z))
  have hnn := patchSqDist_nonneg y z
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have : 0 < δ ^ 2 + patchSqDist d a b (y, z) := by linarith
  positivity

theorem biotSavartKernel_separates {d : ℕ} {a b : Fin d → ℝ} {δ : ℝ} (hδ : 0 < δ)
    {p q : SpatialPatch d a b} (hne : p ≠ q) :
    biotSavartKernel d a b δ hδ (p, p) ≠ biotSavartKernel d a b δ hδ (p, q) := by
  have hself : biotSavartKernel d a b δ hδ (p, p) = 1 / δ ^ 2 := by
    change 1 / (δ ^ 2 + patchSqDist d a b (p, p)) = 1 / δ ^ 2
    simp [patchSqDist_self]
  rw [hself]
  change 1 / δ ^ 2 ≠ 1 / (δ ^ 2 + patchSqDist d a b (p, q))
  have hpos := patchSqDist_pos_of_ne hne
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hlt : 1 / (δ ^ 2 + patchSqDist d a b (p, q)) < 1 / δ ^ 2 :=
    one_div_lt_one_div_of_lt hδ2 (by linarith)
  exact ne_of_gt hlt

/-- Helper polymer backbone + loop-contact wiring graph on `n` loci: adjacent backbone edges
`j → j + 1` carry weight `backboneW ≥ 0`, plus optional architectural loop weights `loopW j i ≥ 0`. -/
def polymerLoopGraph (n : ℕ) {τ : ℝ} (backboneW : ℝ) (loopW : Fin n → Fin n → ℝ)
    (delays : Fin n → Fin n → DelayWindow τ) : WiringGraph n τ where
  weight j i := (if i.val = j.val + 1 then backboneW else 0) + loopW j i
  delay := delays

/-- **Instance 1 — Brain (`brainLoop`):**
*Modelling premises (mathematical model, not an empirical claim about biological brains):*
- **Units:** `n` neurons (`3 ≤ n`) characterized by scalar phase/membrane state `θ_i`.
- **Generator graph:** directed synaptic connectome `g : WiringGraph n τ` with nonnegative
  synaptic weights and continuum axonal/synaptic delays in `[-τ, 0]`.
- **Field:** extracellular ephaptic potential `φ ∈ C(SpatialPatch d a b, ℝ)` linearly sourced by
  somatic and presynaptic transmembrane currents `s(θ) = (sin θ)²` through the regularized
  distance-decaying kernel `ephapticKernel d a b (y, z) = 1 / (1 + ‖y - z‖²)`.
- **Back-action:** nonlinear subthreshold/threshold ephaptic modulation
  `F(φ, θ_i) = α_e φ + β_e φ²` (`α_e ≥ 0, β_e > 0`) read at each neuron's somatic location. -/
noncomputable def brainLoop {n d : ℕ} {τ : ℝ} {a b : Fin d → ℝ}
    (g : WiringGraph n τ) (emb : SpatialEmbedding n (SpatialPatch d a b))
    (omega : Fin n → ℝ) (α_e β_e : ℝ) :
    EmbeddedFieldLoop n τ (SpatialPatch d a b) where
  graph := g
  emb := emb
  kernel := ephapticKernel d a b
  intrinsicDrive := omega
  unitSource := fun θ => (Real.sin θ) ^ 2
  edgeSource := fun θ _ => (Real.sin θ) ^ 2
  directCoupling := fun θ_i θ_j => Real.sin (θ_j - θ_i)
  backAction := fun φ _ => α_e * φ + β_e * φ ^ 2

theorem brainLoop_admissible {n d : ℕ} (hn : 3 ≤ n) (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ)
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (g : WiringGraph n τ) (hW : ∀ u v, 0 ≤ g.weight u v)
    (emb : SpatialEmbedding n (SpatialPatch d a b)) (omega : Fin n → ℝ)
    {α_e β_e : ℝ} (hα : 0 ≤ α_e) (hβ : 0 < β_e) :
    AdmissibleLoop (brainLoop g emb omega α_e β_e) := by
  have : Infinite (SpatialPatch d a b) := infinite_spatialPatch hd hab
  obtain ⟨p, q, hpq⟩ := exists_pair_ne (SpatialPatch d a b)
  exact
    { hn := hn, hτ := hτ, hW_nn := hW
      hG_pos := fun y z => ephapticKernel_pos y z
      hG_sep := ⟨p, q, ephapticKernel_separates hpq⟩
      hpre := rfl
      hs_nn := fun x => sq_nonneg _
      hs_nontriv := ⟨0, Real.pi / 2, by simp [brainLoop, Real.sin_zero, Real.sin_pi_div_two]⟩
      hF_quad := ⟨fun _ => α_e, fun _ => β_e, rfl, fun _ => hα, fun _ => hβ⟩ }

/-- **Brain inherits every abstract theorem by a one-line application.** -/
theorem brainLoop_all_theorems {n d : ℕ} (hn : 3 ≤ n) (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ)
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (g : WiringGraph n τ) (hW : ∀ u v, 0 ≤ g.weight u v)
    (emb : SpatialEmbedding n (SpatialPatch d a b)) (omega : Fin n → ℝ)
    {α_e β_e : ℝ} (hα : 0 ≤ α_e) (hβ : 0 < β_e) :
    AllLoopTheorems (brainLoop g emb omega α_e β_e) :=
  haveI : CompactSpace (SpatialPatch d a b) := compactSpace_spatialPatch a b
  haveI : Infinite (SpatialPatch d a b) := infinite_spatialPatch hd hab
  (brainLoop g emb omega α_e β_e).all_theorems
    (brainLoop_admissible hn hd hτ hab g hW emb omega hα hβ)

/-- **Instance 2 — Chromosome (`chromosomeLoop`):**
*Modelling premises (mathematical model, not an empirical claim about chromatin physics):*
- **Units:** `n` chromatin loci (`3 ≤ n`) along a polymer with scalar accessibility/ionization
  coordinate `θ_i`.
- **Generator graph:** polymer backbone plus architectural loop contacts (`g : WiringGraph n τ`,
  e.g. `polymerLoopGraph`) with nonnegative mechanical/contact weights and continuum conformational
  propagation delays in `[-τ, 0]`.
- **Field:** continuous counterion / electrostatic field `φ ∈ C(SpatialPatch d a b, ℝ)` sourced
  linearly by locus charge activity `s(θ) = 1 / (1 + exp(-θ))` through the regularized screened
  kernel `screenedElectrostaticKernel d a b κ (y, z) = exp(-κ ‖y - z‖²) / (1 + ‖y - z‖²)` (`κ ≥ 0`).
- **Back-action:** nonlinear electrostatic compaction / accessibility response
  `F(φ, θ_i) = α_c φ + β_c φ²` (`α_c ≥ 0, β_c > 0`) evaluated at each locus's 3D position. -/
noncomputable def chromosomeLoop {n d : ℕ} {τ : ℝ} {a b : Fin d → ℝ}
    (g : WiringGraph n τ) (emb : SpatialEmbedding n (SpatialPatch d a b))
    (κ : ℝ) (intrinsic : Fin n → ℝ) (α_c β_c : ℝ) :
    EmbeddedFieldLoop n τ (SpatialPatch d a b) where
  graph := g
  emb := emb
  kernel := screenedElectrostaticKernel d a b κ
  intrinsicDrive := intrinsic
  unitSource := fun x => 1 / (1 + Real.exp (-x))
  edgeSource := fun x _ => 1 / (1 + Real.exp (-x))
  directCoupling := fun x_i x_j => x_j - x_i
  backAction := fun φ _ => α_c * φ + β_c * φ ^ 2

theorem chromosomeLoop_admissible {n d : ℕ} (hn : 3 ≤ n) (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ)
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (g : WiringGraph n τ) (hW : ∀ u v, 0 ≤ g.weight u v)
    (emb : SpatialEmbedding n (SpatialPatch d a b)) {κ : ℝ} (hκ : 0 ≤ κ)
    (intrinsic : Fin n → ℝ) {α_c β_c : ℝ} (hα : 0 ≤ α_c) (hβ : 0 < β_c) :
    AdmissibleLoop (chromosomeLoop g emb κ intrinsic α_c β_c) := by
  have : Infinite (SpatialPatch d a b) := infinite_spatialPatch hd hab
  obtain ⟨p, q, hpq⟩ := exists_pair_ne (SpatialPatch d a b)
  exact
    { hn := hn, hτ := hτ, hW_nn := hW
      hG_pos := fun y z => screenedElectrostaticKernel_pos κ y z
      hG_sep := ⟨p, q, screenedElectrostaticKernel_separates hκ hpq⟩
      hpre := rfl
      hs_nn := fun x => by
        change 0 ≤ 1 / (1 + Real.exp (-x))
        positivity
      hs_nontriv := ⟨0, 1, by
        change 1 / (1 + Real.exp (-0)) < 1 / (1 + Real.exp (-1))
        have hlt : Real.exp (-1) < Real.exp (-0) := Real.exp_lt_exp.mpr (by norm_num)
        exact one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩
      hF_quad := ⟨fun _ => α_c, fun _ => β_c, rfl, fun _ => hα, fun _ => hβ⟩ }

/-- **Chromosome inherits every abstract theorem by a one-line application.** -/
theorem chromosomeLoop_all_theorems {n d : ℕ} (hn : 3 ≤ n) (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ)
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (g : WiringGraph n τ) (hW : ∀ u v, 0 ≤ g.weight u v)
    (emb : SpatialEmbedding n (SpatialPatch d a b)) {κ : ℝ} (hκ : 0 ≤ κ)
    (intrinsic : Fin n → ℝ) {α_c β_c : ℝ} (hα : 0 ≤ α_c) (hβ : 0 < β_c) :
    AllLoopTheorems (chromosomeLoop g emb κ intrinsic α_c β_c) :=
  haveI : CompactSpace (SpatialPatch d a b) := compactSpace_spatialPatch a b
  haveI : Infinite (SpatialPatch d a b) := infinite_spatialPatch hd hab
  (chromosomeLoop g emb κ intrinsic α_c β_c).all_theorems
    (chromosomeLoop_admissible hn hd hτ hab g hW emb hκ intrinsic hα hβ)

/-- **Instance 3 — Vesicle Array (`vesicleArrayLoop`):**
*Modelling premises (mathematical model, not an empirical claim about biological vesicles):*
- **Units:** `n` vesicles (`3 ≤ n`) with scalar priming/fusion-readiness state `θ_i`.
- **Generator graph:** inter-vesicle tether network `g : WiringGraph n τ` with nonnegative tether
  couplings and continuum mechanical/diffusive delays in `[-τ, 0]`.
- **Field:** continuous local Ca²⁺ / membrane-potential field `φ ∈ C(SpatialPatch d a b, ℝ)`
  sourced linearly by saturating vesicle release activity `s(v) = v² / (1 + v²)` through the
  regularized spread kernel `calciumSpreadKernel d a b lam hlam (y, z) = 1 / (1 + lam ‖y - z‖²)`.
- **Back-action:** cooperative nonlinear fusion back-action `F(φ, v_i) = α_v φ + β_v φ²`
  (`α_v ≥ 0, β_v > 0`) read at each vesicle's spatial location. -/
noncomputable def vesicleArrayLoop {n d : ℕ} {τ : ℝ} {a b : Fin d → ℝ}
    (g : WiringGraph n τ) (emb : SpatialEmbedding n (SpatialPatch d a b))
    (lam : ℝ) (hlam : 0 < lam) (intrinsic : Fin n → ℝ) (α_v β_v : ℝ) :
    EmbeddedFieldLoop n τ (SpatialPatch d a b) where
  graph := g
  emb := emb
  kernel := calciumSpreadKernel d a b lam hlam
  intrinsicDrive := intrinsic
  unitSource := fun v => v ^ 2 / (1 + v ^ 2)
  edgeSource := fun v _ => v ^ 2 / (1 + v ^ 2)
  directCoupling := fun v_i v_j => v_j - v_i
  backAction := fun φ _ => α_v * φ + β_v * φ ^ 2

theorem vesicleArrayLoop_admissible {n d : ℕ} (hn : 3 ≤ n) (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ)
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (g : WiringGraph n τ) (hW : ∀ u v, 0 ≤ g.weight u v)
    (emb : SpatialEmbedding n (SpatialPatch d a b)) {lam : ℝ} (hlam : 0 < lam)
    (intrinsic : Fin n → ℝ) {α_v β_v : ℝ} (hα : 0 ≤ α_v) (hβ : 0 < β_v) :
    AdmissibleLoop (vesicleArrayLoop g emb lam hlam intrinsic α_v β_v) := by
  have : Infinite (SpatialPatch d a b) := infinite_spatialPatch hd hab
  obtain ⟨p, q, hpq⟩ := exists_pair_ne (SpatialPatch d a b)
  exact
    { hn := hn, hτ := hτ, hW_nn := hW
      hG_pos := fun y z => calciumSpreadKernel_pos hlam y z
      hG_sep := ⟨p, q, calciumSpreadKernel_separates hlam hpq⟩
      hpre := rfl
      hs_nn := fun x => by
        change 0 ≤ x ^ 2 / (1 + x ^ 2)
        positivity
      hs_nontriv := ⟨0, 1, by
        change (0 : ℝ) ^ 2 / (1 + 0 ^ 2) < 1 ^ 2 / (1 + 1 ^ 2)
        norm_num⟩
      hF_quad := ⟨fun _ => α_v, fun _ => β_v, rfl, fun _ => hα, fun _ => hβ⟩ }

/-- **Vesicle array inherits every abstract theorem by a one-line application.** -/
theorem vesicleArrayLoop_all_theorems {n d : ℕ} (hn : 3 ≤ n) (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ)
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (g : WiringGraph n τ) (hW : ∀ u v, 0 ≤ g.weight u v)
    (emb : SpatialEmbedding n (SpatialPatch d a b)) {lam : ℝ} (hlam : 0 < lam)
    (intrinsic : Fin n → ℝ) {α_v β_v : ℝ} (hα : 0 ≤ α_v) (hβ : 0 < β_v) :
    AllLoopTheorems (vesicleArrayLoop g emb lam hlam intrinsic α_v β_v) :=
  haveI : CompactSpace (SpatialPatch d a b) := compactSpace_spatialPatch a b
  haveI : Infinite (SpatialPatch d a b) := infinite_spatialPatch hd hab
  (vesicleArrayLoop g emb lam hlam intrinsic α_v β_v).all_theorems
    (vesicleArrayLoop_admissible hn hd hτ hab g hW emb hlam intrinsic hα hβ)

/-- **Instance 4 — Turbulence (`turbulenceLoop`):**
*Modelling premises (scalarized finite-vortex mathematical model, NOT a claim about exact
Navier–Stokes or Euler PDE solutions):*
- **Units:** `n` discrete vortex structures (`3 ≤ n`) with scalar vorticity amplitude `ω_i`.
- **Generator graph:** local vortex-filament / reconnection interaction graph `g : WiringGraph n τ`
  with nonnegative weights and continuum advection lags in `[-τ, 0]`.
- **Field:** scalarized nonlocal velocity field `u ∈ C(SpatialPatch d a b, ℝ)` sourced linearly
  by vortex strength `s(ω) = ω²` through the regularized 3D Biot–Savart inverse-square kernel
  `biotSavartKernel d a b δ hδ (y, z) = 1 / (δ² + ‖y - z‖²)` (core radius `δ > 0`, replacing the
  singular vector kernel `(y - z) × · / (4π ‖y - z‖³)`).
- **Back-action:** quadratic advective / convective feedback `F(u, ω_i) = α_t u + β_t u²`
  (`α_t ≥ 0, β_t > 0`, modelling quadratic convective advection of every vortex by the velocity
  field evaluated at its core position). -/
noncomputable def turbulenceLoop {n d : ℕ} {τ : ℝ} {a b : Fin d → ℝ}
    (g : WiringGraph n τ) (emb : SpatialEmbedding n (SpatialPatch d a b))
    (δ : ℝ) (hδ : 0 < δ) (forcing : Fin n → ℝ) (α_t β_t : ℝ) :
    EmbeddedFieldLoop n τ (SpatialPatch d a b) where
  graph := g
  emb := emb
  kernel := biotSavartKernel d a b δ hδ
  intrinsicDrive := forcing
  unitSource := fun ω => ω ^ 2
  edgeSource := fun ω _ => ω ^ 2
  directCoupling := fun ω_i ω_j => ω_j - ω_i
  backAction := fun u _ => α_t * u + β_t * u ^ 2

theorem turbulenceLoop_admissible {n d : ℕ} (hn : 3 ≤ n) (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ)
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (g : WiringGraph n τ) (hW : ∀ u v, 0 ≤ g.weight u v)
    (emb : SpatialEmbedding n (SpatialPatch d a b)) {δ : ℝ} (hδ : 0 < δ)
    (forcing : Fin n → ℝ) {α_t β_t : ℝ} (hα : 0 ≤ α_t) (hβ : 0 < β_t) :
    AdmissibleLoop (turbulenceLoop g emb δ hδ forcing α_t β_t) := by
  have : Infinite (SpatialPatch d a b) := infinite_spatialPatch hd hab
  obtain ⟨p, q, hpq⟩ := exists_pair_ne (SpatialPatch d a b)
  exact
    { hn := hn, hτ := hτ, hW_nn := hW
      hG_pos := fun y z => biotSavartKernel_pos hδ y z
      hG_sep := ⟨p, q, biotSavartKernel_separates hδ hpq⟩
      hpre := rfl
      hs_nn := fun x => sq_nonneg _
      hs_nontriv := ⟨0, 1, by
        change (0 : ℝ) ^ 2 < 1 ^ 2
        norm_num⟩
      hF_quad := ⟨fun _ => α_t, fun _ => β_t, rfl, fun _ => hα, fun _ => hβ⟩ }

/-- **Turbulence inherits every abstract theorem by a one-line application.** -/
theorem turbulenceLoop_all_theorems {n d : ℕ} (hn : 3 ≤ n) (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ)
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (g : WiringGraph n τ) (hW : ∀ u v, 0 ≤ g.weight u v)
    (emb : SpatialEmbedding n (SpatialPatch d a b)) {δ : ℝ} (hδ : 0 < δ)
    (forcing : Fin n → ℝ) {α_t β_t : ℝ} (hα : 0 ≤ α_t) (hβ : 0 < β_t) :
    AllLoopTheorems (turbulenceLoop g emb δ hδ forcing α_t β_t) :=
  haveI : CompactSpace (SpatialPatch d a b) := compactSpace_spatialPatch a b
  haveI : Infinite (SpatialPatch d a b) := infinite_spatialPatch hd hab
  (turbulenceLoop g emb δ hδ forcing α_t β_t).all_theorems
    (turbulenceLoop_admissible hn hd hτ hab g hW emb hδ forcing hα hβ)

/-! ## Section 4: Scale Map `SameShape` (Instance Morphism) -/

/-- Lift a unit-state vector `θ₁ : Fin n₁ → ℝ` along an injective map `u : Fin n₁ → Fin n₂`,
filling target units outside `Set.range u` with a fixed background configuration `bg`. -/
noncomputable def liftState {n₁ n₂ : ℕ} (u : Fin n₁ → Fin n₂) (bg : Fin n₂ → ℝ)
    (θ₁ : Fin n₁ → ℝ) : Fin n₂ → ℝ :=
  fun m₂ =>
    if h : ∃ m₁ : Fin n₁, u m₁ = m₂ then θ₁ h.choose else bg m₂

theorem liftState_apply_unitMap {n₁ n₂ : ℕ} {u : Fin n₁ → Fin n₂} (hu : Function.Injective u)
    (bg : Fin n₂ → ℝ) (θ₁ : Fin n₁ → ℝ) (m₁ : Fin n₁) :
    liftState u bg θ₁ (u m₁) = θ₁ m₁ := by
  classical
  unfold liftState
  have hex : ∃ x : Fin n₁, u x = u m₁ := ⟨m₁, rfl⟩
  simp only [hex, ↓reduceDIte]
  exact congrArg θ₁ (hu hex.choose_spec)

theorem liftState_apply_not_mem {n₁ n₂ : ℕ} (u : Fin n₁ → Fin n₂) (bg : Fin n₂ → ℝ)
    (θ₁ : Fin n₁ → ℝ) {m₂ : Fin n₂} (hnot : ¬ ∃ m₁ : Fin n₁, u m₁ = m₂) :
    liftState u bg θ₁ m₂ = bg m₂ := by
  unfold liftState
  simp [hnot]

theorem liftState_update {n₁ n₂ : ℕ} {u : Fin n₁ → Fin n₂} (hu : Function.Injective u)
    (bg : Fin n₂ → ℝ) (θ₁ : Fin n₁ → ℝ) (j : Fin n₁) (x : ℝ) :
    liftState u bg (Function.update θ₁ j x) = Function.update (liftState u bg θ₁) (u j) x := by
  classical
  funext m₂
  by_cases hmem : ∃ m₁ : Fin n₁, u m₁ = m₂
  · rcases hmem with ⟨m₁, rfl⟩
    rw [liftState_apply_unitMap hu]
    by_cases hmj : m₁ = j
    · subst hmj
      simp
    · have hum : u m₁ ≠ u j := fun h => hmj (hu h)
      rw [Function.update_of_ne hmj, Function.update_of_ne hum, liftState_apply_unitMap hu]
  · have hne : m₂ ≠ u j := fun h => hmem ⟨j, h.symm⟩
    rw [liftState_apply_not_mem u bg _ hmem, Function.update_of_ne hne,
      liftState_apply_not_mem u bg _ hmem]

/-- **Scale map (`SameShape`):** an instance morphism between two embedded field loops
`L₁ : EmbeddedFieldLoop n₁ τ₁ K₁` and `L₂ : EmbeddedFieldLoop n₂ τ₂ K₂` (potentially at different
scales, sizes, and domains), consisting of:
- an injective map of units `unitMap : Fin n₁ → Fin n₂`;
- a compatible map of directed edges `edgeMap : Fin n₁ × Fin n₁ → Fin n₂ × Fin n₂`;
- a linear map of graph activities `actMap : GraphActivity n₁ →ₗ[ℝ] GraphActivity n₂`;
- a linear map of fields `fieldMap : C(K₁, ℝ) →ₗ[ℝ] C(K₂, ℝ)`;
that commutes with the field source map, activity map, direct graph drive, and nonlinear
back-action up to a nonzero scale factor `scale ≠ 0` (`scale = 1` for strict commutation).

*Modelling disclaimer:* We do **not** claim that any physical instance (brain, chromosome,
vesicle array, or turbulence) satisfies these morphism equations empirically. -/
structure SameShape {n₁ n₂ : ℕ} {τ₁ τ₂ : ℝ}
    {K₁ K₂ : Type*} [TopologicalSpace K₁] [TopologicalSpace K₂]
    (L₁ : EmbeddedFieldLoop n₁ τ₁ K₁) (L₂ : EmbeddedFieldLoop n₂ τ₂ K₂) where
  /-- Injective map of units from `L₁` to `L₂`. -/
  unitMap : Fin n₁ → Fin n₂
  unitMap_inj : Function.Injective unitMap
  /-- Induced map of directed edges. -/
  edgeMap : Fin n₁ × Fin n₁ → Fin n₂ × Fin n₂
  edgeMap_eq : ∀ e : Fin n₁ × Fin n₁, edgeMap e = (unitMap e.1, unitMap e.2)
  /-- Linear map of graph activities. -/
  actMap : GraphActivity n₁ →ₗ[ℝ] GraphActivity n₂
  /-- Linear map of continuous fields. -/
  fieldMap : C(K₁, ℝ) →ₗ[ℝ] C(K₂, ℝ)
  /-- Fixed background state on units of `L₂` outside `Set.range unitMap`. -/
  bgState : Fin n₂ → ℝ
  /-- Nonzero drive scale factor (`1` for strict commutation). -/
  scale : ℝ
  scale_ne_zero : scale ≠ 0
  /-- Source commutation: `fieldMap ∘ L₁.sourceMap = L₂.sourceMap ∘ actMap`. -/
  comm_source : ∀ act : GraphActivity n₁,
    fieldMap (L₁.sourceMap act) = L₂.sourceMap (actMap act)
  /-- Activity commutation on lifted unit states. -/
  comm_activity : ∀ θ₁ : Fin n₁ → ℝ,
    L₂.activity (liftState unitMap bgState θ₁) = actMap (L₁.activity θ₁)
  /-- Back-action commutation at every mapped unit location. -/
  comm_backAction : ∀ (i : Fin n₁) (φ : C(K₁, ℝ)) (θ_i : ℝ),
    L₂.backAction (fieldMap φ (L₂.emb.unitPos (unitMap i))) θ_i =
      scale * L₁.backAction (φ (L₁.emb.unitPos i)) θ_i
  /-- Direct graph-drive commutation on lifted unit states. -/
  comm_direct : ∀ (i : Fin n₁) (θ₁ : Fin n₁ → ℝ),
    L₂.graphOnlyDrive (unitMap i) (liftState unitMap bgState θ₁) =
      scale * L₁.graphOnlyDrive i θ₁

/-- Identity scale morphism on any `EmbeddedFieldLoop`. -/
def SameShape.id {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (L : EmbeddedFieldLoop n τ K) : SameShape L L where
  unitMap := _root_.id
  unitMap_inj := Function.injective_id
  edgeMap := _root_.id
  edgeMap_eq := fun _ => rfl
  actMap := LinearMap.id
  fieldMap := LinearMap.id
  bgState := fun _ => 0
  scale := 1
  scale_ne_zero := one_ne_zero
  comm_source := fun _ => rfl
  comm_activity := fun θ => by
    have hlift : liftState _root_.id (fun _ => 0) θ = θ := by
      funext m
      exact liftState_apply_unitMap Function.injective_id _ θ m
    rw [hlift]
    rfl
  comm_backAction := fun _ _ _ => by simp
  comm_direct := fun i θ => by
    have hlift : liftState _root_.id (fun _ => 0) θ = θ := by
      funext m
      exact liftState_apply_unitMap Function.injective_id _ θ m
    rw [hlift]
    simp

/-- Composition of two scale morphisms `f : SameShape L₁ L₂` and `g : SameShape L₂ L₃`. -/
noncomputable def SameShape.comp {n₁ n₂ n₃ : ℕ} {τ₁ τ₂ τ₃ : ℝ}
    {K₁ K₂ K₃ : Type*} [TopologicalSpace K₁] [TopologicalSpace K₂] [TopologicalSpace K₃]
    {L₁ : EmbeddedFieldLoop n₁ τ₁ K₁} {L₂ : EmbeddedFieldLoop n₂ τ₂ K₂}
    {L₃ : EmbeddedFieldLoop n₃ τ₃ K₃}
    (g : SameShape L₂ L₃) (f : SameShape L₁ L₂) : SameShape L₁ L₃ := by
  have hlift_comp : ∀ θ₁ : Fin n₁ → ℝ,
      liftState (g.unitMap ∘ f.unitMap) (liftState g.unitMap g.bgState f.bgState) θ₁ =
        liftState g.unitMap g.bgState (liftState f.unitMap f.bgState θ₁) := by
    intro θ₁
    funext m₃
    by_cases h3 : ∃ m₂ : Fin n₂, g.unitMap m₂ = m₃
    · rcases h3 with ⟨m₂, rfl⟩
      rw [liftState_apply_unitMap g.unitMap_inj]
      by_cases h2 : ∃ m₁ : Fin n₁, f.unitMap m₁ = m₂
      · rcases h2 with ⟨m₁, rfl⟩
        rw [show g.unitMap (f.unitMap m₁) = (g.unitMap ∘ f.unitMap) m₁ from rfl,
          liftState_apply_unitMap (g.unitMap_inj.comp f.unitMap_inj) _ θ₁ m₁,
          liftState_apply_unitMap f.unitMap_inj]
      · have hnot : ¬ ∃ m₁ : Fin n₁, (g.unitMap ∘ f.unitMap) m₁ = g.unitMap m₂ := by
          rintro ⟨m₁, hm⟩
          exact h2 ⟨m₁, g.unitMap_inj hm⟩
        rw [liftState_apply_not_mem _ _ _ hnot,
          liftState_apply_unitMap g.unitMap_inj,
          liftState_apply_not_mem _ _ _ h2]
    · have hnot : ¬ ∃ m₁ : Fin n₁, (g.unitMap ∘ f.unitMap) m₁ = m₃ := by
        rintro ⟨m₁, hm⟩
        exact h3 ⟨f.unitMap m₁, hm⟩
      rw [liftState_apply_not_mem _ _ _ hnot,
        liftState_apply_not_mem _ _ _ h3,
        liftState_apply_not_mem _ _ _ h3]
  exact
    { unitMap := g.unitMap ∘ f.unitMap
      unitMap_inj := g.unitMap_inj.comp f.unitMap_inj
      edgeMap := g.edgeMap ∘ f.edgeMap
      edgeMap_eq := fun e => by simp [g.edgeMap_eq, f.edgeMap_eq]
      actMap := g.actMap.comp f.actMap
      fieldMap := g.fieldMap.comp f.fieldMap
      bgState := liftState g.unitMap g.bgState f.bgState
      scale := g.scale * f.scale
      scale_ne_zero := mul_ne_zero g.scale_ne_zero f.scale_ne_zero
      comm_source := fun act => by
        simp only [LinearMap.comp_apply, f.comm_source, g.comm_source]
      comm_activity := fun θ₁ => by
        rw [hlift_comp θ₁, g.comm_activity, f.comm_activity]
        rfl
      comm_backAction := fun i φ θ_i => by
        simp only [LinearMap.comp_apply, Function.comp_apply,
          g.comm_backAction (f.unitMap i) (f.fieldMap φ) θ_i,
          f.comm_backAction i φ θ_i]
        ring
      comm_direct := fun i θ₁ => by
        rw [hlift_comp θ₁]
        simp only [Function.comp_apply, g.comm_direct (f.unitMap i), f.comm_direct i]
        ring }

/-- A `SameShape` morphism commutes with field generation on lifted unit states. -/
theorem SameShape.comm_field {n₁ n₂ : ℕ} {τ₁ τ₂ : ℝ}
    {K₁ K₂ : Type*} [TopologicalSpace K₁] [TopologicalSpace K₂]
    {L₁ : EmbeddedFieldLoop n₁ τ₁ K₁} {L₂ : EmbeddedFieldLoop n₂ τ₂ K₂}
    (f : SameShape L₁ L₂) (θ₁ : Fin n₁ → ℝ) :
    f.fieldMap (L₁.field θ₁) = L₂.field (liftState f.unitMap f.bgState θ₁) := by
  unfold EmbeddedFieldLoop.field
  rw [f.comm_source, f.comm_activity]

/-- A `SameShape` morphism commutes with the full closed-loop drive up to `f.scale`. -/
theorem SameShape.comm_drive {n₁ n₂ : ℕ} {τ₁ τ₂ : ℝ}
    {K₁ K₂ : Type*} [TopologicalSpace K₁] [TopologicalSpace K₂]
    {L₁ : EmbeddedFieldLoop n₁ τ₁ K₁} {L₂ : EmbeddedFieldLoop n₂ τ₂ K₂}
    (f : SameShape L₁ L₂) (i : Fin n₁) (θ₁ : Fin n₁ → ℝ) :
    L₂.drive (f.unitMap i) (liftState f.unitMap f.bgState θ₁) = f.scale * L₁.drive i θ₁ := by
  unfold EmbeddedFieldLoop.drive
  rw [f.comm_direct i θ₁, ← f.comm_field θ₁, liftState_apply_unitMap f.unitMap_inj,
    f.comm_backAction i (L₁.field θ₁) (θ₁ i)]
  ring

/-- **Preservation of three-way interaction strength (`mixedSecondDiff`):**
`SameShape` transports every three-way mixed second finite difference of the closed-loop drive
exact up to `f.scale`. -/
theorem SameShape.preserves_mixedSecondDiff {n₁ n₂ : ℕ} {τ₁ τ₂ : ℝ}
    {K₁ K₂ : Type*} [TopologicalSpace K₁] [TopologicalSpace K₂]
    {L₁ : EmbeddedFieldLoop n₁ τ₁ K₁} {L₂ : EmbeddedFieldLoop n₂ τ₂ K₂}
    (f : SameShape L₁ L₂) (i j k : Fin n₁) (a a' b b' : ℝ) (θ₀ : Fin n₁ → ℝ) :
    FieldOscillators.mixedSecondDiff (f.unitMap j) (f.unitMap k) a a' b b'
        (liftState f.unitMap f.bgState θ₀) (L₂.drive (f.unitMap i)) =
      f.scale * FieldOscillators.mixedSecondDiff j k a a' b b' θ₀ (L₁.drive i) := by
  unfold FieldOscillators.mixedSecondDiff
  simp only [← liftState_update f.unitMap_inj, f.comm_drive]
  ring

/-- **Preservation of irreducible three-way (non-pairwise) drives:**
If `L₁.drive i` is not purely pairwise, then `L₂.drive (f.unitMap i)` is not purely pairwise
either. -/
theorem SameShape.preserves_not_isPairwiseDrive {n₁ n₂ : ℕ} {τ₁ τ₂ : ℝ}
    {K₁ K₂ : Type*} [TopologicalSpace K₁] [TopologicalSpace K₂]
    {L₁ : EmbeddedFieldLoop n₁ τ₁ K₁} {L₂ : EmbeddedFieldLoop n₂ τ₂ K₂}
    (f : SameShape L₁ L₂) {i : Fin n₁} (hnp : ¬ IsPairwiseDrive i (L₁.drive i)) :
    ¬ IsPairwiseDrive (f.unitMap i) (L₂.drive (f.unitMap i)) := by
  classical
  intro hpair2
  apply hnp
  rcases hpair2 with ⟨g₂, hg₂⟩
  -- Split the sum over `Fin n₂` into units in `Finset.image f.unitMap Finset.univ` and the rest.
  let S : Finset (Fin n₂) := Finset.univ.image f.unitMap
  let bgSum : ℝ → ℝ := fun x => ∑ m₂ ∈ Finset.univ \ S, g₂ m₂ x (f.bgState m₂)
  refine ⟨fun m₁ x y =>
      (1 / f.scale) * (g₂ (f.unitMap m₁) x y + if m₁ = i then bgSum x else 0),
    fun θ₁ => ?_⟩
  have hdrv := f.comm_drive i θ₁
  rw [hg₂ (liftState f.unitMap f.bgState θ₁), liftState_apply_unitMap f.unitMap_inj] at hdrv
  have hsplit :
      (∑ m₂ : Fin n₂, g₂ m₂ (θ₁ i) (liftState f.unitMap f.bgState θ₁ m₂)) =
        (∑ m₁ : Fin n₁, g₂ (f.unitMap m₁) (θ₁ i) (θ₁ m₁)) + bgSum (θ₁ i) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
    congr 1
    · rw [Finset.sum_image (fun a _ b _ h => f.unitMap_inj h)]
      refine Finset.sum_congr rfl fun m₁ _ => ?_
      rw [liftState_apply_unitMap f.unitMap_inj]
    · refine Finset.sum_congr rfl fun m₂ hm₂ => ?_
      have hnot : ¬ ∃ m₁ : Fin n₁, f.unitMap m₁ = m₂ := by
        rintro ⟨m₁, rfl⟩
        exact (Finset.mem_sdiff.mp hm₂).2 (Finset.mem_image_of_mem f.unitMap (Finset.mem_univ m₁))
      rw [liftState_apply_not_mem _ _ _ hnot]
  rw [hsplit] at hdrv
  have hsum_eq :
      (∑ m₁ : Fin n₁, (1 / f.scale) *
        (g₂ (f.unitMap m₁) (θ₁ i) (θ₁ m₁) + if m₁ = i then bgSum (θ₁ i) else 0)) =
      (1 / f.scale) * ((∑ m₁ : Fin n₁, g₂ (f.unitMap m₁) (θ₁ i) (θ₁ m₁)) + bgSum (θ₁ i)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    simp
  rw [hsum_eq, hdrv]
  have hs : f.scale ≠ 0 := f.scale_ne_zero
  field_simp

/-- **Preservation of closed directed triangles and `Unification.Clocks.triangle` invariants:** -/
theorem SameShape.preserves_closedTriangle_and_invariant {n₁ n₂ : ℕ} {τ₁ τ₂ : ℝ}
    {K₁ K₂ : Type*} [TopologicalSpace K₁] [TopologicalSpace K₂]
    {L₁ : EmbeddedFieldLoop n₁ τ₁ K₁} {L₂ : EmbeddedFieldLoop n₂ τ₂ K₂}
    (f : SameShape L₁ L₂) :
    (∀ e₁ e₂ e₃ : Fin n₁ × Fin n₁,
      IsClosedTriangle e₁ e₂ e₃ ↔
        IsClosedTriangle (f.edgeMap e₁) (f.edgeMap e₂) (f.edgeMap e₃)) ∧
    (∀ (θ₂ : Fin n₂ → ℝ) (i j k : Fin n₁),
      triangle (phaseRatio (θ₂ ∘ f.unitMap)).1 i j k =
        triangle (phaseRatio θ₂).1 (f.unitMap i) (f.unitMap j) (f.unitMap k)) ∧
    (∀ (θ₂ : Fin n₂ → ℝ) (e₁ e₂ e₃ : Fin n₁ × Fin n₁),
      threeWayPhaseProd (phaseRatio (θ₂ ∘ f.unitMap)).1 e₁ e₂ e₃ =
        threeWayPhaseProd (phaseRatio θ₂).1 (f.edgeMap e₁) (f.edgeMap e₂) (f.edgeMap e₃)) := by
  refine ⟨fun e₁ e₂ e₃ => ?_, fun θ₂ i j k => ?_, fun θ₂ e₁ e₂ e₃ => ?_⟩
  · simp only [IsClosedTriangle, f.edgeMap_eq, f.unitMap_inj.eq_iff]
  · simp [triangle, phaseRatio]
  · simp [threeWayPhaseProd, phaseRatio, f.edgeMap_eq]

/-- **Synthesis (`SameShape.preserves_three_way_relations`):** Every scale morphism `SameShape`
preserves mixed second differences, non-pairwiseness (`¬ IsPairwiseDrive`), closed triangles
(`IsClosedTriangle`), and `Unification.Clocks.triangle` invariants. -/
theorem SameShape.preserves_three_way_relations {n₁ n₂ : ℕ} {τ₁ τ₂ : ℝ}
    {K₁ K₂ : Type*} [TopologicalSpace K₁] [TopologicalSpace K₂]
    {L₁ : EmbeddedFieldLoop n₁ τ₁ K₁} {L₂ : EmbeddedFieldLoop n₂ τ₂ K₂}
    (f : SameShape L₁ L₂) :
    (∀ i j k a a' b b' θ₀,
      FieldOscillators.mixedSecondDiff (f.unitMap j) (f.unitMap k) a a' b b'
          (liftState f.unitMap f.bgState θ₀) (L₂.drive (f.unitMap i)) =
        f.scale * FieldOscillators.mixedSecondDiff j k a a' b b' θ₀ (L₁.drive i)) ∧
    (∀ i, ¬ IsPairwiseDrive i (L₁.drive i) →
      ¬ IsPairwiseDrive (f.unitMap i) (L₂.drive (f.unitMap i))) ∧
    (∀ e₁ e₂ e₃, IsClosedTriangle e₁ e₂ e₃ ↔
      IsClosedTriangle (f.edgeMap e₁) (f.edgeMap e₂) (f.edgeMap e₃)) ∧
    (∀ θ₂ i j k,
      triangle (phaseRatio (θ₂ ∘ f.unitMap)).1 i j k =
        triangle (phaseRatio θ₂).1 (f.unitMap i) (f.unitMap j) (f.unitMap k)) :=
  ⟨f.preserves_mixedSecondDiff,
   fun _ h => f.preserves_not_isPairwiseDrive h,
   f.preserves_closedTriangle_and_invariant.1,
   f.preserves_closedTriangle_and_invariant.2.1⟩

/-! ## Section 5: Three-Hop Loop = Matrix Multiplication (`T_n`) -/

/-- Closed three-hop loop contribution (`unit → field → unit → field → unit → field → back`)
for three one-hop field-mode transition matrices `X, Y, Z : Matrix (Fin n) (Fin n) ℝ`:
`threeHopTrace n X Y Z = tr(X * Y * Z)`. -/
def threeHopTrace (n : ℕ) (X Y Z : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (X * Y * Z).trace

/-- Explicit factorized three-hop loop (`unit → field → unit → field → unit → field → back`)
where hop `r` reads `n` field modes into `m_r` units via `R_r : Matrix (Fin m_r) (Fin n) ℝ` and
emits back into `n` field modes via `S_r : Matrix (Fin n) (Fin m_r) ℝ`, giving one-hop mode
matrices `X = S₁ * R₁`, `Y = S₂ * R₂`, `Z = S₃ * R₃`. -/
def factorizedThreeHopTrace {n m₁ m₂ m₃ : ℕ}
    (S₁ : Matrix (Fin n) (Fin m₁) ℝ) (R₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (S₂ : Matrix (Fin n) (Fin m₂) ℝ) (R₂ : Matrix (Fin m₂) (Fin n) ℝ)
    (S₃ : Matrix (Fin n) (Fin m₃) ℝ) (R₃ : Matrix (Fin m₃) (Fin n) ℝ) : ℝ :=
  ((S₁ * R₁) * (S₂ * R₂) * (S₃ * R₃)).trace

theorem factorizedThreeHopTrace_eq_threeHopTrace {n m₁ m₂ m₃ : ℕ}
    (S₁ : Matrix (Fin n) (Fin m₁) ℝ) (R₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (S₂ : Matrix (Fin n) (Fin m₂) ℝ) (R₂ : Matrix (Fin m₂) (Fin n) ℝ)
    (S₃ : Matrix (Fin n) (Fin m₃) ℝ) (R₃ : Matrix (Fin m₃) (Fin n) ℝ) :
    factorizedThreeHopTrace S₁ R₁ S₂ R₂ S₃ R₃ =
      threeHopTrace n (S₁ * R₁) (S₂ * R₂) (S₃ * R₃) := rfl

/-- Explicit triple-sum expansion `tr(X * Y * Z) = ∑ i, ∑ j, ∑ k, X i j * Y j k * Z k i`. -/
theorem threeHopTrace_eq_sum (n : ℕ) (X Y Z : Matrix (Fin n) (Fin n) ℝ) :
    threeHopTrace n X Y Z = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, X i j * Y j k * Z k i := by
  unfold threeHopTrace
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.sum_mul]

/-- **Three-hop loop equals the matrix multiplication tensor `T_n = matMulTensor ℝ n n n`:**
Contracting `Vendor.PaperLib.PiTensorProduct.matMulTensor ℝ n n n` against `(X, Y, Z)` yields
`threeHopTrace n X Y Z = tr(X * Y * Z)` identically. -/
theorem threeHopTrace_eq_matMulTensor_contraction (n : ℕ) (X Y Z : Matrix (Fin n) (Fin n) ℝ) :
    threeHopTrace n X Y Z =
      ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n, ∑ r : Fin n × Fin n,
        matMulTensor ℝ n n n (p, q, r) * X p.1 p.2 * Y q.1 q.2 * Z r.1 r.2 := by
  rw [threeHopTrace_eq_sum]
  symm
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single i]
      · simp [matMulTensor_apply]
      · intro i' _ hi'
        simp [matMulTensor_apply, hi']
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro k' _ hk'
      refine Finset.sum_eq_zero fun i' _ => ?_
      simp [matMulTensor_apply, hk'.symm]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · intro j' _ hj'
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun k' _ =>
      Finset.sum_eq_zero fun i' _ => ?_
    simp [matMulTensor_apply, hj'.symm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Standard matrix unit `E_{i, j} : Matrix (Fin n) (Fin n) ℝ`. -/
def matUnit (n : ℕ) (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c => if r = i ∧ c = j then 1 else 0

/-- Evaluating `threeHopTrace n` on standard matrix units recovers the coordinate tensor
`matMulTensor ℝ n n n` entry for entry. -/
theorem threeHopTrace_matUnit_eq_matMulTensor (n : ℕ)
    (i j j' k k' i' : Fin n) :
    threeHopTrace n (matUnit n i j) (matUnit n j' k) (matUnit n k' i') =
      matMulTensor ℝ n n n ((i, j), (j', k), (k', i')) := by
  rw [threeHopTrace_eq_sum, matMulTensor_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single k]
      · dsimp only [matUnit, Matrix.of_apply]
        by_cases hjj : j = j' <;> by_cases hkk : k = k' <;> by_cases hii : i' = i <;>
          simp [hjj, hkk, hii, Ne.symm]
      · intro c _ hc
        dsimp only [matUnit, Matrix.of_apply]
        simp [hc]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · intro b _ hb
      refine Finset.sum_eq_zero fun c _ => ?_
      dsimp only [matUnit, Matrix.of_apply]
      simp [hb]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
    dsimp only [matUnit, Matrix.of_apply]
    simp [ha]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **Link to `Unification.Clocks` (clock-shift invariance of the three-hop trace):**
Conjugating all three one-hop matrices by any independent mode clock-origin shift
`u : ClockShift (Fin n) ℝ` leaves `threeHopTrace n` invariant, and on a single matrix `X` the
three-hop trace is the exact sum of all closed triangles `Unification.Clocks.triangle X i j k`. -/
theorem threeHopTrace_clockShift_invariant_and_triangles (n : ℕ) :
    (∀ (u : ClockShift (Fin n) ℝ) (X Y Z : Matrix (Fin n) (Fin n) ℝ),
      threeHopTrace n (Matrix.of (shiftAction u X)) (Matrix.of (shiftAction u Y))
          (Matrix.of (shiftAction u Z)) =
        threeHopTrace n X Y Z) ∧
    (∀ X : Matrix (Fin n) (Fin n) ℝ,
      threeHopTrace n X X X = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, triangle X i j k) := by
  refine ⟨fun u X Y Z => ?_, fun X => ?_⟩
  · rw [threeHopTrace_eq_sum, threeHopTrace_eq_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.of_apply, shiftAction]
    have hui : (u i : ℝ) ≠ 0 := Units.ne_zero (u i)
    have huj : (u j : ℝ) ≠ 0 := Units.ne_zero (u j)
    have huk : (u k : ℝ) ≠ 0 := Units.ne_zero (u k)
    field_simp
  · rw [threeHopTrace_eq_sum]
    rfl

/-- **Exact rank / restriction equivalence between `Vendor.PaperLib`'s `matMulTensor ℝ n n n`
and `Whole.RecordRank`'s `RecordRestriction (recordMatMul n) (channelProduct (Fin r))`:** -/
theorem hasTriRankAtMost_matMulTensor_iff_recordRestriction (n r : ℕ) :
    HasTriRankAtMost ℝ r (matMulTensor ℝ n n n) ↔
      RecordRestriction (recordMatMul n) (channelProduct (Fin r)) := by
  rw [hasTriRankAtMost_matMulTensor_iff_exists_bilinear_decomp]
  constructor
  · rintro ⟨U, V, W, hUVW⟩
    let P : recordMat n →ₗ[ℝ] (Fin r → ℝ) := LinearMap.pi U
    let Q : recordMat n →ₗ[ℝ] (Fin r → ℝ) := LinearMap.pi V
    let D : (Fin r → ℝ) →ₗ[ℝ] recordMat n :=
      { toFun := fun c => ∑ t : Fin r, c t • W t
        map_add' := fun c₁ c₂ => by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun s c => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
    exact ⟨P, Q, D, fun A B => by
      change A * B = ∑ t : Fin r, (U t A * V t B) • W t
      exact hUVW A B⟩
  · rintro ⟨P, Q, D, hPQD⟩
    refine ⟨fun t => (LinearMap.proj t).comp P,
      fun t => (LinearMap.proj t).comp Q,
      fun t => D (Pi.single t 1),
      fun A B => ?_⟩
    have hdecomp : P A * Q B = ∑ t : Fin r, (P A t * Q B t) • Pi.single t (1 : ℝ) := by
      ext t
      rw [Finset.sum_apply]
      simp [Pi.single_apply]
    calc
      A * B = D (P A * Q B) := hPQD A B
      _ = D (∑ t : Fin r, (P A t * Q B t) • Pi.single t (1 : ℝ)) := by rw [hdecomp]
      _ = ∑ t : Fin r, (P A t * Q B t) • D (Pi.single t 1) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun t _ => map_smul D _ _

/-- **Link to the tripod `9 / 4` core (`Unification.OmegaBridge`):**
For the balanced three-hop matrix multiplication tensor `T_n` (`a = b = c = 1`), the tripod polar
benchmark equals `9 / 4` and `wireLoad 1 1 1 x y z ≤ (9 / 4) * dStar x y z` on all positive
3-arm tripods. -/
theorem threeHop_tripod_nine_fourths_link :
    Unification.OmegaBridge.rectExponent 1 1 1 = 9 / 4 ∧
    ∀ {x y z : ℝ}, 0 < x → 0 < y → 0 < z →
      Unification.OmegaBridge.wireLoad 1 1 1 x y z ≤
        (9 / 4) * Unification.OmegaBridge.dStar x y z :=
  ⟨Unification.OmegaBridge.rectExponent_square,
   fun hx hy hz => Unification.OmegaBridge.square_load_le_nine_fourths_dStar hx hy hz⟩

/-! ## Section 6: Bridge to the `9 / 4` Chain (`P1_from_loop`) -/

/-- The coordinate 3-tensor of an `N`-mode closed three-hop loop (`tr(X * Y * Z)`). -/
abbrev threeHopTensor (N : ℕ) :
    (Fin N × Fin N) × (Fin N × Fin N) × (Fin N × Fin N) → ℝ :=
  matMulTensor ℝ N N N

/-- The bilinear product dual of an `N`-mode closed three-hop loop (`(X, Y) ↦ X * Y`). -/
abbrev threeHopBilinear (N : ℕ) : recordMat N → recordMat N → recordMat N :=
  recordMatMul N

/-- **Named physical hypothesis (`ModesPerHopEqRe`, Premise P1 reduction):**
The number `n` of distinguishable field modes per hop surviving before viscous erosion equals the
Reynolds number `Re`. This is kept as an explicit named hypothesis; it is NOT derived from
Navier–Stokes. -/
def ModesPerHopEqRe (n : ℕ) (Re : ℝ) : Prop :=
  (n : ℝ) = Re

/-- Asymptotic form of `ModesPerHopEqRe` for a family of surviving-mode counts `n : ℝ → ℕ`:
`log (n Re) / log Re → 1` as `Re → ∞`. -/
def ModesPerHopAsymptoticRe (n : ℝ → ℕ) : Prop :=
  Tendsto (fun R : ℝ => Real.log (n R) / Real.log R) atTop (𝓝 (1 : ℝ))

/-- Restricting the bilinear law of an `N`-mode three-hop loop to `n ≤ N` surviving modes per hop
yields `recordMatMul n`. -/
theorem recordRestriction_matMul_of_le {n N : ℕ} (h : n ≤ N) :
    RecordRestriction (recordMatMul n) (threeHopBilinear N) := by
  let embed : recordMat n →ₗ[ℝ] recordMat N :=
    { toFun := fun A => Matrix.of fun i j =>
        if hi : i.val < n then
          if hj : j.val < n then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
        else 0
      map_add' := fun A B => by
        ext i j; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
      map_smul' := fun c A => by
        ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
  let proj : recordMat N →ₗ[ℝ] recordMat n :=
    { toFun := fun C => Matrix.of fun i j => C (Fin.castLE h i) (Fin.castLE h j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨embed, embed, proj, fun A B => ?_⟩
  ext i j
  change (A * B) i j = (embed A * embed B) (Fin.castLE h i) (Fin.castLE h j)
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hsplit :
      (∑ k : Fin N, embed A (Fin.castLE h i) k * embed B k (Fin.castLE h j)) =
        ∑ k : Fin n, A i k * B k j := by
    let S : Finset (Fin N) := Finset.univ.image (Fin.castLE h)
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · rw [Finset.sum_image (fun a _ b _ hab => Fin.castLE_injective h hab)]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [embed, i.isLt, j.isLt, k.isLt]
    · intro k _ hkS
      have hge : ¬ k.val < n := by
        intro hlt
        exact hkS (Finset.mem_image.mpr ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [embed, hge]
  exact hsplit.symm

/-- **Bridge to the `9 / 4` chain (`P1_from_loop`):**
Suppose `n` distinct field modes per hop survive erosion inside an `N`-mode closed three-hop loop
(`n ≤ N`). Then:
1. The loop's three-hop tensor restricts to `T_n = matMulTensor ℝ n n n` (`TriRestrictsTo`), and
   its bilinear product restricts to `recordMatMul n` (`RecordRestriction`);
2. Any `r`-cell separated record realising the loop's bilinear law requires `recordMatrixRank n ≤ r`
   and `triRank ℝ (matMulTensor ℝ n n n) ≤ triRank ℝ (threeHopTensor N)`;
3. Under the named physical hypothesis `ModesPerHopEqRe n Re`, the matrix side realised by the
   three-hop loop equals `Re` (`(n : ℝ) = Re`). -/
theorem P1_from_loop {n N : ℕ} (hle : n ≤ N) (Re : ℝ) :
    TriRestrictsTo ℝ (matMulTensor ℝ n n n) (threeHopTensor N) ∧
    RecordRestriction (recordMatMul n) (threeHopBilinear N) ∧
    triRank ℝ (matMulTensor ℝ n n n) ≤ triRank ℝ (threeHopTensor N) ∧
    (∀ r : ℕ, RecordRestriction (threeHopBilinear N) (channelProduct (Fin r)) →
      recordMatrixRank n ≤ r) ∧
    (ModesPerHopEqRe n Re → (n : ℝ) = Re) := by
  have htri : TriRestrictsTo ℝ (matMulTensor ℝ n n n) (threeHopTensor N) :=
    triRestrictsTo_matMulTensor_of_le ℝ hle hle hle
  have hbil : RecordRestriction (recordMatMul n) (threeHopBilinear N) :=
    recordRestriction_matMul_of_le hle
  refine ⟨htri, hbil, triRank_le_of_triRestrictsTo htri, ?_, fun h => h⟩
  intro r hrec
  exact (record_rank_le_iff n r).mpr (record_restriction_trans hbil hrec)

/-- **Asymptotic `9 / 4` exponent from `P1_from_loop`:**
Under the named asymptotic premise `ModesPerHopAsymptoticRe n` (`log (n Re) / log Re → 1`, with
`n Re → ∞`), if the real matrix-multiplication rank has exponent
`ω = Unification.OmegaBridge.rectExponent 1 1 1 = 9 / 4`, then the minimal separated record
size `recordMatrixRank (n Re)` has Reynolds exponent `9 / 4`, matching the K41 cell count
`Unification.Turbulence.recordCellsOfRe Re = Re ^ (9 / 4)`. -/
theorem P1_from_loop_asymptotic_nine_fourths (n : ℝ → ℕ)
    (hP1 : ModesPerHopAsymptoticRe n)
    (hgrow : Tendsto n atTop atTop)
    (hω : Tendsto (fun m : ℕ => Real.log (recordMatrixRank m) / Real.log m)
      atTop (𝓝 (Unification.OmegaBridge.rectExponent 1 1 1))) :
    Tendsto (fun R : ℝ => Real.log (recordMatrixRank (n R)) / Real.log R) atTop (𝓝 (9 / 4 : ℝ)) ∧
    (∀ R : ℝ, 0 < R → Unification.Turbulence.recordCellsOfRe R = R ^ ((9 : ℝ) / 4)) := by
  rw [Unification.OmegaBridge.rectExponent_square] at hω
  refine ⟨?_, fun R hR => Unification.Turbulence.recordCellsOfRe_eq_rpow hR⟩
  have hprod := (hω.comp hgrow).mul hP1
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [hgrow.eventually_ge_atTop 2, eventually_gt_atTop (1 : ℝ)] with R hnR hR
  have hn1 : (1 : ℝ) < (n R : ℝ) := by exact_mod_cast (show 1 < n R by omega)
  have hlogn : Real.log (n R : ℝ) ≠ 0 := (Real.log_pos hn1).ne'
  have hlogR : Real.log R ≠ 0 := (Real.log_pos hR).ne'
  change (Real.log (recordMatrixRank (n R)) / Real.log (n R)) *
    (Real.log (n R) / Real.log R) = Real.log (recordMatrixRank (n R)) / Real.log R
  field_simp

/-! ## Section 7: One Point Holds the Whole, Given Time -/

/-! ### 7A. Linearised Loop Observability (Kalman / Hautus Rank Condition and Loop Closure) -/

/-- Discrete-time Kalman observability matrix `O(A, c)` of a linearised `m`-mode loop operator
`A : Matrix (Fin m) (Fin m) ℝ` read at a single location with mode readout weights `c : Fin m → ℝ`:
row `t : Fin m` is `c ᵥ* A ^ t.val`, so `(O(A, c) *ᵥ x₀) t = c ⬝ᵥ (A ^ t.val *ᵥ x₀)`. -/
def observabilityMatrix {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (c : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun t j => (c ᵥ* A ^ t.val) j

/-- The `m`-step scalar time series read at a single point `y₀` from initial mode state `x₀`. -/
def pointTimeSeries {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (c : Fin m → ℝ) (x₀ : Fin m → ℝ) :
    Fin m → ℝ :=
  fun t => dotProduct c (A ^ t.val *ᵥ x₀)

/-- Pointwise identity: `pointTimeSeries A c x₀ = observabilityMatrix A c *ᵥ x₀`. -/
theorem pointTimeSeries_eq_mulVec {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (c x₀ : Fin m → ℝ) :
    pointTimeSeries A c x₀ = observabilityMatrix A c *ᵥ x₀ := by
  funext t
  change dotProduct c (A ^ t.val *ᵥ x₀) =
    ∑ j : Fin m, (c ᵥ* A ^ t.val) j * x₀ j
  rw [dotProduct_mulVec]
  rfl

/-- Continuous spatial field reconstructed from mode amplitudes `x₀ : Fin m → ℝ` and continuous
mode basis fields `basis : Fin m → C(K, ℝ)` (for example `kernelSlice G (emb.unitPos j)`). -/
def fieldOfModes {m : ℕ} {K : Type*} [TopologicalSpace K]
    (basis : Fin m → C(K, ℝ)) (x₀ : Fin m → ℝ) : C(K, ℝ) :=
  ∑ j : Fin m, x₀ j • basis j

/-- **Kalman observability theorem (`kalman_observability_determines_state`):**
The `m`-step time series at a single spatial location determines the full mode state `x₀`
injectively **if and only if** the Kalman observability matrix `observabilityMatrix A c` has
nonzero determinant (full rank `m`). When this holds, the time series at that one point uniquely
determines the entire continuous spatial field `fieldOfModes basis x₀ ∈ C(K, ℝ)` everywhere on `K`. -/
theorem kalman_observability_determines_state {m : ℕ} {K : Type*} [TopologicalSpace K]
    (A : Matrix (Fin m) (Fin m) ℝ) (c : Fin m → ℝ) (basis : Fin m → C(K, ℝ)) :
    (Function.Injective (pointTimeSeries A c) ↔ (observabilityMatrix A c).det ≠ 0) ∧
    ((observabilityMatrix A c).det ≠ 0 →
      ∃ reconstruct : (Fin m → ℝ) → C(K, ℝ),
        ∀ x₀ : Fin m → ℝ, reconstruct (pointTimeSeries A c x₀) = fieldOfModes basis x₀) := by
  have hiff : Function.Injective (pointTimeSeries A c) ↔ (observabilityMatrix A c).det ≠ 0 := by
    constructor
    · intro hinj hdet0
      have hker : LinearMap.ker (Matrix.mulVecLin (observabilityMatrix A c)) ≠ ⊥ := by
        intro hbot
        have hlin_inj : Function.Injective (Matrix.mulVecLin (observabilityMatrix A c)) :=
          LinearMap.ker_eq_bot.mp hbot
        have hsurj : Function.Surjective (Matrix.mulVecLin (observabilityMatrix A c)) :=
          LinearMap.injective_iff_surjective.mp hlin_inj
        let e : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) :=
          LinearEquiv.ofBijective (Matrix.mulVecLin (observabilityMatrix A c)) ⟨hlin_inj, hsurj⟩
        let M_inv : Matrix (Fin m) (Fin m) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
        have hM_mul : observabilityMatrix A c * M_inv = 1 := by
          apply Matrix.toLin'.injective
          apply LinearMap.ext
          intro v
          simp only [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_one, LinearMap.id_apply,
            M_inv, Matrix.toLin'_toMatrix']
          exact e.apply_symm_apply v
        have hM_mul' : M_inv * observabilityMatrix A c = 1 := by
          apply Matrix.toLin'.injective
          apply LinearMap.ext
          intro v
          simp only [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_one, LinearMap.id_apply,
            M_inv, Matrix.toLin'_toMatrix']
          exact e.symm_apply_apply v
        have hu : IsUnit (observabilityMatrix A c) :=
          ⟨⟨observabilityMatrix A c, M_inv, hM_mul, hM_mul'⟩, rfl⟩
        exact (Matrix.isUnit_iff_isUnit_det _ |>.mp hu).ne_zero hdet0
      obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
      have hmv : observabilityMatrix A c *ᵥ v = 0 := hv_mem
      have hts : pointTimeSeries A c v = pointTimeSeries A c 0 := by
        rw [pointTimeSeries_eq_mulVec, pointTimeSeries_eq_mulVec, hmv, Matrix.mulVec_zero]
      exact hv_ne (hinj hts)
    · intro hdet x y hxy
      rw [pointTimeSeries_eq_mulVec, pointTimeSeries_eq_mulVec] at hxy
      have hdiff : observabilityMatrix A c *ᵥ (x - y) = 0 := by
        rw [Matrix.mulVec_sub, hxy, sub_self]
      exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hdet hdiff)
  refine ⟨hiff, fun hdet => ?_⟩
  let M_inv : Matrix (Fin m) (Fin m) ℝ := (observabilityMatrix A c)⁻¹
  have hmul : M_inv * observabilityMatrix A c = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  refine ⟨fun y => fieldOfModes basis (M_inv *ᵥ y), fun x₀ => ?_⟩
  dsimp only
  rw [pointTimeSeries_eq_mulVec, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]

/-- **Invisible-eigenmode obstruction (non-generic caveat):**
If `A` admits a nonzero right eigenvector `v ≠ 0` (`A *ᵥ v = μ • v`) that is invisible at the
sensor location (`c ⬝ᵥ v = 0`), then `v` produces identically zero readout at **every** time
`t : ℕ`, so the single-point time series fails to determine the state (`det O(A, c) = 0`). -/
theorem invisible_eigenvector_breaks_observability {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (c v : Fin m → ℝ) (μ : ℝ)
    (hv : v ≠ 0) (heig : A *ᵥ v = μ • v) (hinv : dotProduct c v = 0) :
    (∀ t : ℕ, dotProduct c (A ^ t *ᵥ v) = 0) ∧
    (observabilityMatrix A c).det = 0 := by
  have hpow : ∀ t : ℕ, A ^ t *ᵥ v = (μ ^ t) • v := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul, pow_succ',
        mul_comm]
  have hall : ∀ t : ℕ, dotProduct c (A ^ t *ᵥ v) = 0 := by
    intro t
    rw [hpow t, dotProduct_smul, hinv, smul_zero]
  refine ⟨hall, ?_⟩
  by_contra hdet
  have hts : pointTimeSeries A c v = pointTimeSeries A c 0 := by
    funext t
    simp [pointTimeSeries, hall t.val]
  exact hv (((kalman_observability_determines_state A c
    (fun _ => ContinuousMap.const Unit 0)).1.mpr hdet) hts)

/-- Algebraic factorization of the Kalman observability matrix in an eigenbasis `P` with
`A * P = P * diagonal λ`: `O(A, c) * P = (vandermonde λ)ᵀ * diagonal (c ᵥ* P)`. -/
theorem observabilityMatrix_mul_eigenbasis {m : ℕ}
    (A P : Matrix (Fin m) (Fin m) ℝ) (c lam : Fin m → ℝ)
    (heig : A * P = P * Matrix.diagonal lam) :
    observabilityMatrix A c * P =
      (Matrix.vandermonde lam)ᵀ * Matrix.diagonal (c ᵥ* P) := by
  have hpow : ∀ t : ℕ, A ^ t * P = P * Matrix.diagonal (fun j => lam j ^ t) := by
    intro t
    induction t with
    | zero =>
      simp [Matrix.diagonal_one]
    | succ t ih =>
      calc
        A ^ (t + 1) * P = A * (A ^ t * P) := by rw [pow_succ', Matrix.mul_assoc]
        _ = (A * P) * Matrix.diagonal (fun j => lam j ^ t) := by rw [ih, Matrix.mul_assoc]
        _ = P * (Matrix.diagonal lam * Matrix.diagonal (fun j => lam j ^ t)) := by
              rw [heig, Matrix.mul_assoc]
        _ = P * Matrix.diagonal (fun j => lam j ^ (t + 1)) := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 2
              funext j
              rw [pow_succ']
  ext t j
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  simp only [observabilityMatrix, Matrix.of_apply, Matrix.transpose_apply, Matrix.vandermonde_apply]
  have hrow : ∑ k : Fin m, (c ᵥ* A ^ t.val) k * P k j = (c ᵥ* (A ^ t.val * P)) j := by
    change ((c ᵥ* A ^ t.val) ᵥ* P) j = (c ᵥ* (A ^ t.val * P)) j
    rw [Matrix.vecMul_vecMul]
  rw [hrow, hpow t.val, ← Matrix.vecMul_vecMul, Matrix.vecMul_diagonal]
  ring

/-- **Hautus / PBH eigenmode observability characterization (`hautus_observability_iff_of_diag`):**
For a linearised loop `A` with invertible eigenbasis `P` (`P.det ≠ 0`, `A * P = P * diagonal λ`)
and distinct eigenvalues (`Function.Injective λ`), the Kalman observability matrix has full rank
**if and only if** every eigenmode has nonzero projection onto the single sensor (`∀ j, (c ᵥ* P) j ≠ 0`). -/
theorem hautus_observability_iff_of_diag {m : ℕ}
    (A P : Matrix (Fin m) (Fin m) ℝ) (c lam : Fin m → ℝ)
    (hP : P.det ≠ 0) (heig : A * P = P * Matrix.diagonal lam)
    (hlam : Function.Injective lam) :
    (observabilityMatrix A c).det ≠ 0 ↔ ∀ j : Fin m, (c ᵥ* P) j ≠ 0 := by
  have hdet_eq : (observabilityMatrix A c).det * P.det =
      (Matrix.vandermonde lam).det * ∏ j : Fin m, (c ᵥ* P) j := by
    calc
      (observabilityMatrix A c).det * P.det = (observabilityMatrix A c * P).det :=
        (Matrix.det_mul _ _).symm
      _ = ((Matrix.vandermonde lam)ᵀ * Matrix.diagonal (c ᵥ* P)).det := by
            rw [observabilityMatrix_mul_eigenbasis A P c lam heig]
      _ = (Matrix.vandermonde lam).det * ∏ j : Fin m, (c ᵥ* P) j := by
            rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  have hvand : (Matrix.vandermonde lam).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hlam
  constructor
  · intro hO j hj0
    have hprod0 : (∏ k : Fin m, (c ᵥ* P) k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hj0
    rw [hprod0, mul_zero] at hdet_eq
    exact mul_ne_zero hO hP hdet_eq
  · intro hall hO0
    rw [hO0, zero_mul] at hdet_eq
    have hprod_ne : (∏ k : Fin m, (c ᵥ* P) k) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => hall k
    exact mul_ne_zero hvand hprod_ne hdet_eq.symm

/-- **Loop closure gives observability (`loop_closure_gives_observability`):**
In a closed linearised embedded field loop where every mode source reaches the observation point
`y₀ ∈ K` with strictly positive coupling (`∀ j, 0 < (c ᵥ* P) j` in eigenmode coordinates — in
particular `∀ j, 0 < G(y₀, x_j)` when `P = 1` and `G` is strictly positive everywhere on `K × K`),
the Hautus condition holds automatically, `observabilityMatrix A c` is invertible, and the
`m`-step time series at the **single point `y₀`** uniquely reconstructs the entire continuous
field `fieldOfModes basis x₀ ∈ C(K, ℝ)`. -/
theorem loop_closure_gives_observability {m : ℕ} {K : Type*} [TopologicalSpace K]
    (A P : Matrix (Fin m) (Fin m) ℝ) (c lam : Fin m → ℝ)
    (basis : Fin m → C(K, ℝ))
    (hP : P.det ≠ 0) (heig : A * P = P * Matrix.diagonal lam)
    (hlam : Function.Injective lam)
    (hclosure : ∀ j : Fin m, 0 < (c ᵥ* P) j) :
    (observabilityMatrix A c).det ≠ 0 ∧
    Function.Injective (pointTimeSeries A c) ∧
    ∃ reconstruct : (Fin m → ℝ) → C(K, ℝ),
      ∀ x₀ : Fin m → ℝ, reconstruct (pointTimeSeries A c x₀) = fieldOfModes basis x₀ := by
  have hdet : (observabilityMatrix A c).det ≠ 0 :=
    (hautus_observability_iff_of_diag A P c lam hP heig hlam).mpr fun j => (hclosure j).ne'
  have hkal := kalman_observability_determines_state A c basis
  exact ⟨hdet, hkal.1.mpr hdet, hkal.2 hdet⟩

/-- Direct spatial-kernel specialization of `loop_closure_gives_observability`: for any strictly
positive kernel `G : C(K × K, ℝ)` (`∀ y z, 0 < G (y, z)`), any observation point `y₀ ∈ K`, and
distinct mode multipliers `λ : Fin m → ℝ` (`A = diagonal λ`), reading `φ(y₀)` at `m` steps
uniquely reconstructs the entire field `y ↦ ∑ j, x₀ j * G(y, pos j)` everywhere on `K`. -/
theorem positive_kernel_point_readout_determines_field {m : ℕ} {K : Type*} [TopologicalSpace K]
    (G : C(K × K, ℝ)) (hG : ∀ y z : K, 0 < G (y, z))
    (pos : Fin m → K) (y₀ : K) (lam : Fin m → ℝ) (hlam : Function.Injective lam) :
    let c : Fin m → ℝ := fun j => G (y₀, pos j)
    let A : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal lam
    (observabilityMatrix A c).det ≠ 0 ∧
    ∃ reconstruct : (Fin m → ℝ) → C(K, ℝ),
      ∀ x₀ : Fin m → ℝ,
        reconstruct (pointTimeSeries A c x₀) = fieldOfModes (fun j => kernelSlice G (pos j)) x₀ := by
  dsimp only
  have h := loop_closure_gives_observability
    (Matrix.diagonal lam) (1 : Matrix (Fin m) (Fin m) ℝ)
    (fun j => G (y₀, pos j)) lam (fun j => kernelSlice G (pos j))
    (by simp) (by simp) hlam (fun j => by simpa using hG y₀ (pos j))
  exact ⟨h.1, h.2.2⟩

/-! ### 7B. Finite-Time Vandermonde Cap (Explicit Conditioning Constant) -/

/-- `ℓ^∞` reconstruction stability (bounded inverse conditioning `≤ κ`): if the observed
`m`-sample time series `V *ᵥ x` has every entry bounded in magnitude by `ε`, then every mode
amplitude `x j` is bounded by `κ * ε` (equivalently `‖V⁻¹‖_{∞→∞} ≤ κ`). -/
def BoundedConditioning {m : ℕ} (V : Matrix (Fin m) (Fin m) ℝ) (κ : ℝ) : Prop :=
  ∀ (x : Fin m → ℝ) (ε : ℝ), (∀ k : Fin m, |(V *ᵥ x) k| ≤ ε) → ∀ j : Fin m, |x j| ≤ κ * ε

/-- Elementary `1`-Lipschitz inequality for `x ↦ exp(-x)` on `[0, ∞)` (proved directly from
`Real.add_one_le_exp`). -/
private theorem abs_exp_neg_sub_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.exp (-u) - Real.exp (-v)| ≤ |u - v| := by
  have hle : ∀ a b : ℝ, 0 ≤ a → a ≤ b → Real.exp (-a) - Real.exp (-b) ≤ b - a := by
    intro a b ha hab
    have h1 : 1 - (b - a) ≤ Real.exp (-(b - a)) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(b - a))
    have h2 : 0 ≤ 1 - Real.exp (-(b - a)) := by
      have : Real.exp (-(b - a)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have h3 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hfac : Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2
      ring
    rw [hfac]
    nlinarith
  rcases le_total u v with huv | hvu
  · have hpos : 0 ≤ Real.exp (-u) - Real.exp (-v) := by
      have : Real.exp (-v) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
      linarith
    rw [abs_of_nonneg hpos, abs_of_nonpos (by linarith)]
    linarith [hle u v hu huv]
  · have hneg : Real.exp (-u) - Real.exp (-v) ≤ 0 := by
      have : Real.exp (-u) ≤ Real.exp (-v) := Real.exp_le_exp.mpr (by linarith)
      linarith
    rw [abs_of_nonpos hneg, abs_of_nonneg (by linarith)]
    linarith [hle v u hv hvu]

/-- Pigeonhole gap lemma: among `m ≥ 2` numbers `ω : Fin m → ℝ` in `[0, B]` (`0 ≤ B`), there
exist two distinct indices `p ≠ q` separated by at most `B / (m - 1)`. -/
theorem pigeonhole_min_gap {m : ℕ} (hm : 2 ≤ m) {B : ℝ} (ω : Fin m → ℝ)
    (hω : ∀ j : Fin m, 0 ≤ ω j ∧ ω j ≤ B) :
    ∃ p q : Fin m, p ≠ q ∧ |ω p - ω q| ≤ B / ((m - 1 : ℕ) : ℝ) := by
  let σ : Equiv.Perm (Fin m) := Tuple.sort ω
  have hmono : Monotone (ω ∘ σ) := Tuple.monotone_sort ω
  let u : Fin m → ℝ := ω ∘ σ
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
    have : 0 < m - 1 := by omega
    exact_mod_cast this
  -- Telescoping sum of adjacent gaps over `k : Fin (m - 1)`.
  let gap : Fin (m - 1) → ℝ := fun k =>
    u ⟨k.val + 1, by omega⟩ - u ⟨k.val, by omega⟩
  have hsum_le : (∑ k : Fin (m - 1), gap k) ≤ B := by
    let uNat : ℕ → ℝ := fun k => if hk : k < m then u ⟨k, hk⟩ else 0
    have hteleNat : ∀ r : ℕ, (∑ k ∈ Finset.range r, (uNat (k + 1) - uNat k)) = uNat r - uNat 0 := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    have hgap_eq : (∑ k : Fin (m - 1), gap k) =
        ∑ k ∈ Finset.range (m - 1), (uNat (k + 1) - uNat k) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => uNat (k + 1) - uNat k)]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk1 : k.val + 1 < m := by omega
      have hk0 : k.val < m := by omega
      simp [gap, uNat, hk1, hk0]
    rw [hgap_eq, hteleNat (m - 1)]
    have hlast : m - 1 < m := by omega
    have hzero : 0 < m := by omega
    simp only [uNat, hlast, hzero, ↓reduceDIte]
    have hlo : 0 ≤ u ⟨0, hzero⟩ := (hω (σ ⟨0, hzero⟩)).1
    have hhi : u ⟨m - 1, hlast⟩ ≤ B := (hω (σ ⟨m - 1, hlast⟩)).2
    linarith
  have hex : ∃ k : Fin (m - 1), gap k ≤ B / ((m - 1 : ℕ) : ℝ) := by
    by_contra hall
    push Not at hall
    have hgt : (∑ _k : Fin (m - 1), B / ((m - 1 : ℕ) : ℝ)) < ∑ k : Fin (m - 1), gap k :=
      Finset.sum_lt_sum_of_nonempty
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun k _ => hall k)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hgt
    have hmul : ((m - 1 : ℕ) : ℝ) * (B / ((m - 1 : ℕ) : ℝ)) = B :=
      mul_div_cancel₀ B hm1_pos.ne'
    linarith
  rcases hex with ⟨k, hk⟩
  refine ⟨σ ⟨k.val, by omega⟩, σ ⟨k.val + 1, by omega⟩, ?_, ?_⟩
  · intro heq
    have := congrArg Fin.val (σ.injective heq)
    dsimp only at this
    omega
  · have hle : u ⟨k.val, by omega⟩ ≤ u ⟨k.val + 1, by omega⟩ :=
      hmono (show (⟨k.val, by omega⟩ : Fin m) ≤ ⟨k.val + 1, by omega⟩ from Nat.le_succ k.val)
    change |u ⟨k.val, by omega⟩ - u ⟨k.val + 1, by omega⟩| ≤ B / ((m - 1 : ℕ) : ℝ)
    rw [abs_of_nonpos (by linarith)]
    linarith [hk]

/-- Discrete-time Vandermonde multipliers `r j = exp(-ω j * Δt)` for `m ≥ 2` modes with rates
`ω j ∈ [0, 1 / τ]` sampled uniformly across `[0, T]` with step `Δt = T / (m - 1)`. -/
noncomputable def sampledModeMultipliers {m : ℕ} (T : ℝ) (ω : Fin m → ℝ) : Fin m → ℝ :=
  fun j => Real.exp (-ω j * (T / ((m - 1 : ℕ) : ℝ)))

/-- **Vandermonde determinant upper bound over a finite read window `[0, T]`:**
For `m ≥ 2` modes with rates `ω j ∈ [0, 1 / τ]` sampled uniformly on `[0, T]` (`Δt = T / (m - 1)`),
every pairwise difference `|r j - r i|` is bounded by `(T / τ) / (m - 1)`, so
`|det (vandermonde r)| ≤ ((T / τ) / (m - 1)) ^ (m.choose 2)`. -/
theorem vandermonde_det_upper_bound {m : ℕ} (hm : 2 ≤ m) {T τ : ℝ} (hT : 0 < T) (hτ : 0 < τ)
    (ω : Fin m → ℝ) (hω : ∀ j : Fin m, 0 ≤ ω j ∧ ω j ≤ 1 / τ) :
    |(Matrix.vandermonde (sampledModeMultipliers T ω)).det| ≤
      ((T / τ) / ((m - 1 : ℕ) : ℝ)) ^ (m.choose 2) := by
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
    have : 0 < m - 1 := by omega
    exact_mod_cast this
  let Δt : ℝ := T / ((m - 1 : ℕ) : ℝ)
  have hΔt : 0 < Δt := div_pos hT hm1_pos
  let C : ℝ := (T / τ) / ((m - 1 : ℕ) : ℝ)
  have hC_nn : 0 ≤ C := by positivity
  have hpair : ∀ i j : Fin m,
      |sampledModeMultipliers T ω j - sampledModeMultipliers T ω i| ≤ C := by
    intro i j
    unfold sampledModeMultipliers
    have h1 := abs_exp_neg_sub_le (mul_nonneg (hω j).1 hΔt.le) (mul_nonneg (hω i).1 hΔt.le)
    have hdiff : |ω j * Δt - ω i * Δt| ≤ C := by
      have hfac : ω j * Δt - ω i * Δt = (ω j - ω i) * Δt := by ring
      rw [hfac, abs_mul, abs_of_pos hΔt]
      have hω_diff : |ω j - ω i| ≤ 1 / τ := by
        rw [abs_le]
        constructor <;> linarith [(hω i).1, (hω i).2, (hω j).1, (hω j).2]
      calc
        |ω j - ω i| * Δt ≤ (1 / τ) * Δt := mul_le_mul_of_nonneg_right hω_diff hΔt.le
        _ = C := by simp only [C, Δt]; ring
    simpa [neg_mul] using h1.trans hdiff
  rw [Matrix.det_vandermonde, abs_prod]
  have hprod_mono : ∀ (s : Finset (Fin m)) (f g : Fin m → ℝ),
      (∀ a ∈ s, 0 ≤ f a) → (∀ a ∈ s, f a ≤ g a) → ∏ a ∈ s, f a ≤ ∏ a ∈ s, g a := by
    intro s f g hf hfg
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      refine mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
            (fun b hb => hfg b (Finset.mem_insert_of_mem hb)))
        (Finset.prod_nonneg fun b hb => hf b (Finset.mem_insert_of_mem hb))
        (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))
  have hprod_le :
      (∏ i : Fin m, |∏ j ∈ Finset.Ioi i,
          (sampledModeMultipliers T ω j - sampledModeMultipliers T ω i)|) ≤
        ∏ i : Fin m, ∏ _j ∈ Finset.Ioi i, C := by
    refine hprod_mono (Finset.univ : Finset (Fin m)) _ _ (fun _ _ => abs_nonneg _) (fun i _ => ?_)
    rw [abs_prod]
    exact hprod_mono (Finset.Ioi i) _ _ (fun _ _ => abs_nonneg _) (fun j _ => hpair i j)
  have hcard_eq : (∑ i : Fin m, (Finset.Ioi i).card) = m.choose 2 := by
    have hIoi : ∀ i : Fin m, (Finset.Ioi i).card = m - 1 - i.val := by
      intro i
      have hbi : (Finset.Ioi i).card = (Finset.Ioo i.val m).card := by
        refine Finset.card_bij (fun (j : Fin m) _ => j.val)
          (fun j hj => by
            have hij : i < j := Finset.mem_Ioi.mp hj
            exact Finset.mem_Ioo.mpr ⟨hij, j.isLt⟩)
          (fun _ _ _ _ h => Fin.ext h)
          (fun k hk => ⟨⟨k, (Finset.mem_Ioo.mp hk).2⟩,
            Finset.mem_Ioi.mpr (Finset.mem_Ioo.mp hk).1, rfl⟩)
      rw [hbi, Nat.card_Ioo]
      omega
    simp_rw [hIoi]
    have hrev : (∑ i : Fin m, (m - 1 - i.val)) = ∑ k ∈ Finset.range m, k := by
      rw [Fin.sum_univ_eq_sum_range (fun k => m - 1 - k)]
      rw [← Finset.sum_range_reflect (fun k => k) m]
    rw [hrev, Finset.sum_range_id, Nat.choose_two_right]
  calc
    (∏ i : Fin m, |∏ j ∈ Finset.Ioi i,
        (sampledModeMultipliers T ω j - sampledModeMultipliers T ω i)|)
      ≤ ∏ i : Fin m, ∏ _j ∈ Finset.Ioi i, C := hprod_le
    _ = ∏ i : Fin m, C ^ (Finset.Ioi i).card := by
          simp [Finset.prod_const]
    _ = C ^ (∑ i : Fin m, (Finset.Ioi i).card) := by
          rw [Finset.prod_pow_eq_pow_sum]
    _ = C ^ (m.choose 2) := by rw [hcard_eq]

/-- **Finite-time Vandermonde mode cap (`finiteTime_vandermonde_mode_cap`):**
Suppose `m ≥ 2` modes with rates `ω j ∈ [0, 1 / τ]` (characteristic turnover time `τ > 0`) are
sampled uniformly across read window `[0, T]` (`T > 0`), forming the Vandermonde observation
matrix `V := (Matrix.vandermonde (sampledModeMultipliers T ω))ᵀ`.
If `V` has bounded `ℓ^∞` reconstruction conditioning `≤ κ` (`BoundedConditioning V κ`, with
recorded explicit constant `κ`), then:
1. `(m - 1 : ℝ) / (T / τ) ≤ κ` (Vandermonde conditioning lower bound);
2. `(m : ℝ) ≤ 1 + κ * (T / τ)` (at most `1 + κ * (T / τ)` modes are recoverable). -/
theorem finiteTime_vandermonde_mode_cap {m : ℕ} (hm : 2 ≤ m) {T τ κ : ℝ}
    (hT : 0 < T) (hτ : 0 < τ)
    (ω : Fin m → ℝ) (hω : ∀ j : Fin m, 0 ≤ ω j ∧ ω j ≤ 1 / τ)
    (hcond : BoundedConditioning (Matrix.vandermonde (sampledModeMultipliers T ω))ᵀ κ) :
    ((m - 1 : ℕ) : ℝ) / (T / τ) ≤ κ ∧ (m : ℝ) ≤ 1 + κ * (T / τ) := by
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
    have : 0 < m - 1 := by omega
    exact_mod_cast this
  obtain ⟨p, q, hpq, hgap⟩ := pigeonhole_min_gap hm ω hω
  let V : Matrix (Fin m) (Fin m) ℝ := (Matrix.vandermonde (sampledModeMultipliers T ω))ᵀ
  let x : Fin m → ℝ := fun j => (if j = p then (1 : ℝ) else 0) - (if j = q then (1 : ℝ) else 0)
  let Δt : ℝ := T / ((m - 1 : ℕ) : ℝ)
  have hΔt_pos : 0 < Δt := div_pos hT hm1_pos
  have hVx : ∀ k : Fin m, |(V *ᵥ x) k| ≤ (T / τ) / ((m - 1 : ℕ) : ℝ) := by
    intro k
    have hval : (V *ᵥ x) k =
        (sampledModeMultipliers T ω p) ^ k.val - (sampledModeMultipliers T ω q) ^ k.val := by
      simp only [Matrix.mulVec, dotProduct, V, Matrix.transpose_apply, Matrix.vandermonde_apply, x,
        mul_sub, Finset.sum_sub_distrib]
      simp [Finset.sum_ite_eq']
    rw [hval]
    have hpow_exp : ∀ j : Fin m,
        (sampledModeMultipliers T ω j) ^ k.val = Real.exp (-(ω j * ((k.val : ℝ) * Δt))) := by
      intro j
      unfold sampledModeMultipliers
      rw [← Real.exp_nat_mul]
      congr 1
      simp only [Δt]
      ring
    rw [hpow_exp p, hpow_exp q]
    have htk_nn : 0 ≤ (k.val : ℝ) * Δt := by positivity
    have htk_le : (k.val : ℝ) * Δt ≤ T := by
      have hk_le : (k.val : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
        have : k.val ≤ m - 1 := by omega
        exact_mod_cast this
      calc
        (k.val : ℝ) * Δt ≤ ((m - 1 : ℕ) : ℝ) * (T / ((m - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hk_le hΔt_pos.le
        _ = T := mul_div_cancel₀ T hm1_pos.ne'
    have hlip := abs_exp_neg_sub_le (mul_nonneg (hω p).1 htk_nn) (mul_nonneg (hω q).1 htk_nn)
    have hfac : ω p * ((k.val : ℝ) * Δt) - ω q * ((k.val : ℝ) * Δt) =
        (ω p - ω q) * ((k.val : ℝ) * Δt) := by ring
    rw [hfac, abs_mul, abs_of_nonneg htk_nn] at hlip
    calc
      |Real.exp (-(ω p * ((k.val : ℝ) * Δt))) - Real.exp (-(ω q * ((k.val : ℝ) * Δt)))|
        ≤ |ω p - ω q| * ((k.val : ℝ) * Δt) := hlip
      _ ≤ ((1 / τ) / ((m - 1 : ℕ) : ℝ)) * T := by
            refine mul_le_mul hgap htk_le htk_nn ?_
            positivity
      _ = (T / τ) / ((m - 1 : ℕ) : ℝ) := by ring
  have h1 : (1 : ℝ) ≤ κ * ((T / τ) / ((m - 1 : ℕ) : ℝ)) := by
    have hxp := hcond x ((T / τ) / ((m - 1 : ℕ) : ℝ)) hVx p
    have hxval : |x p| = 1 := by simp [x, hpq]
    rwa [hxval] at hxp
  have hTτ_pos : 0 < T / τ := div_pos hT hτ
  have hbound : ((m - 1 : ℕ) : ℝ) ≤ κ * (T / τ) := by
    have hmul := mul_le_mul_of_nonneg_right h1 hm1_pos.le
    rw [one_mul] at hmul
    have hsimp : κ * ((T / τ) / ((m - 1 : ℕ) : ℝ)) * ((m - 1 : ℕ) : ℝ) = κ * (T / τ) := by
      field_simp [hm1_pos.ne']
    linarith
  have hm_cast : (m : ℝ) = 1 + ((m - 1 : ℕ) : ℝ) := by
    have : m = 1 + (m - 1) := by omega
    exact_mod_cast this
  exact ⟨(div_le_iff₀ hTτ_pos).mpr hbound, by linarith⟩

/-! ### 7C. `P1_from_point_readout` (Viscous Erosion Window / Turnover Time = `Re`) -/

/-- **Named physical identifications for single-point readout (`PointReadoutPremises`):**
Every physical identification is stored as an explicit field (NOT proved from Navier–Stokes):
- `hT_erosion`: read time `T` is capped by viscous erosion at the viscous time `L² / ν`;
- `hτ_turnover`: mode timescale `τ` is the outer turnover time `L / U`;
- `hRe_def`: Reynolds number `Re = U * L / ν`. -/
structure PointReadoutPremises where
  L : ℝ
  U : ℝ
  ν : ℝ
  T : ℝ
  τ : ℝ
  Re : ℝ
  hL : 0 < L
  hU : 0 < U
  hν : 0 < ν
  /-- Named physical hypothesis: read time capped by erosion at the viscous time `L² / ν`. -/
  hT_erosion : T = L ^ 2 / ν
  /-- Named physical hypothesis: mode timescale equals outer eddy turnover time `L / U`. -/
  hτ_turnover : τ = L / U
  /-- Definition of Reynolds number `Re = U * L / ν`. -/
  hRe_def : Re = U * L / ν

theorem PointReadoutPremises.hT_pos (P : PointReadoutPremises) : 0 < P.T := by
  rw [P.hT_erosion]
  have := P.hL; have := P.hν
  positivity

theorem PointReadoutPremises.hτ_pos (P : PointReadoutPremises) : 0 < P.τ := by
  rw [P.hτ_turnover]
  have := P.hL; have := P.hU
  positivity

/-- Exact algebraic identity: viscous erosion time `L² / ν` divided by turnover time `L / U`
equals the Reynolds number `U * L / ν`. -/
theorem PointReadoutPremises.readTime_div_turnover_eq_Re (P : PointReadoutPremises) :
    P.T / P.τ = P.Re := by
  rw [P.hT_erosion, P.hτ_turnover, P.hRe_def]
  have hL : P.L ≠ 0 := P.hL.ne'
  have hU : P.U ≠ 0 := P.hU.ne'
  have hν : P.ν ≠ 0 := P.hν.ne'
  field_simp

/-- **Named saturation hypothesis (`PointReadoutSaturates`):**
The number `n` of distinguishable modes per hop realized by the single-point readout saturates
the finite-time budget `T / τ`. Kept as an explicit named hypothesis. -/
def PointReadoutSaturates (n : ℕ) (P : PointReadoutPremises) : Prop :=
  (n : ℝ) = P.T / P.τ

/-- **Bridge from single-point readout to Premise P1 (`P1_from_point_readout`):**
Given the named physical identifications `P : PointReadoutPremises` (`T = L² / ν`, `τ = L / U`,
`Re = U * L / ν`):
1. The finite-time mode ratio is `P.T / P.τ = P.Re` identically;
2. Any `m ≥ 2` modes in band `[0, 1 / P.τ]` recovered at one point over `[0, P.T]` with
   Vandermonde conditioning `≤ κ` satisfy `(m : ℝ) ≤ 1 + κ * P.Re` (explicit constant `κ`);
3. Under the named saturation hypothesis `PointReadoutSaturates n P` (`(n : ℝ) = P.T / P.τ`),
   the modes per point equal `P.Re` (`ModesPerHopEqRe n P.Re`), and for any ambient `N ≥ n` the
   three-hop loop restricts to `T_n = matMulTensor ℝ n n n` with `(n : ℝ) = P.Re`. -/
theorem P1_from_point_readout (P : PointReadoutPremises) :
    P.T / P.τ = P.Re ∧
    (∀ {m : ℕ} (_ : 2 ≤ m) {κ : ℝ} (ω : Fin m → ℝ),
      (∀ j : Fin m, 0 ≤ ω j ∧ ω j ≤ 1 / P.τ) →
      BoundedConditioning (Matrix.vandermonde (sampledModeMultipliers P.T ω))ᵀ κ →
      (m : ℝ) ≤ 1 + κ * P.Re) ∧
    (∀ {n N : ℕ}, n ≤ N → PointReadoutSaturates n P →
      ModesPerHopEqRe n P.Re ∧
      TriRestrictsTo ℝ (matMulTensor ℝ n n n) (threeHopTensor N) ∧
      RecordRestriction (recordMatMul n) (threeHopBilinear N)) := by
  have hratio : P.T / P.τ = P.Re := P.readTime_div_turnover_eq_Re
  refine ⟨hratio, ?_, ?_⟩
  · intro m hm κ ω hω hcond
    have hcap := (finiteTime_vandermonde_mode_cap hm P.hT_pos P.hτ_pos ω hω hcond).2
    rwa [hratio] at hcap
  · intro n N hle hsat
    have hP1 : ModesPerHopEqRe n P.Re := hsat.trans hratio
    have hloop := P1_from_loop hle P.Re
    exact ⟨hP1, hloop.1, hloop.2.1⟩

end Unification.BitFromIt.EmbeddedLoop

/-! ## Section 8: Foundation / Axiom Audit -/

#print axioms Unification.BitFromIt.EmbeddedLoop.EmbeddedFieldLoop.all_theorems
#print axioms Unification.BitFromIt.EmbeddedLoop.brainLoop_all_theorems
#print axioms Unification.BitFromIt.EmbeddedLoop.chromosomeLoop_all_theorems
#print axioms Unification.BitFromIt.EmbeddedLoop.vesicleArrayLoop_all_theorems
#print axioms Unification.BitFromIt.EmbeddedLoop.turbulenceLoop_all_theorems
#print axioms Unification.BitFromIt.EmbeddedLoop.SameShape.preserves_three_way_relations
#print axioms Unification.BitFromIt.EmbeddedLoop.threeHopTrace_eq_matMulTensor_contraction
#print axioms Unification.BitFromIt.EmbeddedLoop.threeHopTrace_matUnit_eq_matMulTensor
#print axioms Unification.BitFromIt.EmbeddedLoop.threeHopTrace_clockShift_invariant_and_triangles
#print axioms Unification.BitFromIt.EmbeddedLoop.hasTriRankAtMost_matMulTensor_iff_recordRestriction
#print axioms Unification.BitFromIt.EmbeddedLoop.P1_from_loop
#print axioms Unification.BitFromIt.EmbeddedLoop.P1_from_loop_asymptotic_nine_fourths
#print axioms Unification.BitFromIt.EmbeddedLoop.kalman_observability_determines_state
#print axioms Unification.BitFromIt.EmbeddedLoop.hautus_observability_iff_of_diag
#print axioms Unification.BitFromIt.EmbeddedLoop.loop_closure_gives_observability
#print axioms Unification.BitFromIt.EmbeddedLoop.vandermonde_det_upper_bound
#print axioms Unification.BitFromIt.EmbeddedLoop.finiteTime_vandermonde_mode_cap
#print axioms Unification.BitFromIt.EmbeddedLoop.P1_from_point_readout
