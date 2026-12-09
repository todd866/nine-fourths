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
# Embedded Field Loops Across Scales, Loop-Derived Three-Hop Tensors (`T_n` vs. `D_n`), and Point Readout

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

All four concrete instances below (**brain**, **chromosome**, **vesicle array**, and **scalar
vortex-field toy model**) are **mathematical models** whose simplifying premises are named
explicitly in their docstrings. We do **not** claim empirically that biological brains,
chromosomes, vesicle arrays, or Navier–Stokes fluids satisfy these model equations, nor do we
claim that these four instances satisfy `SameShape`, nor do we derive physical identifications
such as `T = L² / ν` or `log (n Re) / log Re → 1` from PDEs — all physical identifications stay
explicit named hypotheses.

## Main Contents

1. **`EmbeddedFieldLoop` and `AdmissibleLoop`** (Section 1): abstract domain-neutral closed-loop
   structure with bijective bridge to `FieldOscillators.FieldOscillatorSystem`.
2. **Abstract Theorems T1–T6 and unified `EmbeddedFieldLoop.all_theorems`** (Section 2):
   re-proved once for `EmbeddedFieldLoop`, with `AllLoopTheorems` being the **exact full
   conjunction** of every clause of T1–T6:
   - T1 (definition + finite rank): linearity of `L.sourceMap` is in its type; the theorem records
     `L.field θ = L.sourceMap (L.activity θ)`, the kernel double sum, and `finrank ≤ n + n²`;
   - T2 (embedding sensitivity of `generatedField`): two spatial embeddings of `L.graph` with
     identical zero-edge-current activity (`act.2 = 0`) yield unequal `generatedField`s, and no
     `Φ(graph, activity)` recovers `generatedField` across embeddings;
   - T3 (corollary — positive kernel + monotone `F`): changes instantaneous drive on every
     non-edge `(j, i)` (and every `HasNoInEdges` unit has no directed path);
   - T4 (genuine three-body drive): linear field has `mixedSecondDiff = 0`, graph-only drive is
     star-pairwise, and nonlinear back-action with **nonconstant** gain `β(θ_i)` refutes
     `IsStarPairwiseDrive`, `IsAllPairsDrive`, and `IsAllPairsOrderedDrive` (with the
     `Unification.Clocks` triangle theorem kept separate);
   - T5 (drive sensitivity + connectome equivalence): embedding, `backAction`, and continuum-delay
     witnesses, distinct-connectome instantaneous-drive equivalence, and non-determination of
     `drive` / `delayedDrive` by `graph` or `graph.weight`;
   - T6 (history state dimension & continuum-delay operators): instantaneous finite rank,
     infinite-dimensional `WholeState`/`EdgeDelayState`/`FieldHistoryState`,
     infinite-dimensional `generatedFieldHistory` range, continuum-delay `delayedDrive` and
     `historyDrive` images outside every finite-dimensional subspace, and sensor-grid /
     clocked-stack corollaries.
3. **Four concrete model instances** (Section 3):
   - `brainLoop`: neurons, synapses, `ephapticKernel`, phase-modulated quadratic back-action;
   - `chromosomeLoop`: loci on `polymerLoopGraph n backboneW loopW delays`,
     `screenedElectrostaticKernel`, accessibility-gated quadratic back-action;
   - `vesicleArrayLoop`: vesicles on a tether network, `calciumSpreadKernel`, priming-gated
     quadratic back-action;
   - `turbulenceLoop`: scalar vortex-field toy model using `regularizedInvSqKernel`
     (`1 / (δ² + ‖y - z‖²)`) and scalar state-dependent quadratic feedback (NOT vector
     Biot–Savart and NOT positional advection).
   Each instance inherits the full conjunction `AllLoopTheorems` by one call to
   `EmbeddedFieldLoop.all_theorems`.
4. **Scale map `SameShape`** (Section 4): instance morphism commuting with source and back-action
   up to `scale ≠ 0`, with identity/composition and preservation of `mixedThirdDiff`,
   `¬ IsAllPairsDrive`, `mixedSecondDiff`, and `¬ IsStarPairwiseDrive` (plus standalone
   `Unification.Clocks.triangle` compatibility).
5. **Loop-derived one-hop Jacobians and `T_n` vs. `D_n`** (Section 5):
   - Exact analytic derivation `IsDriveJacobian` (`EmbeddedFieldLoop.hasDriveJacobian`) of
     one-hop coupling matrices from `L.drive`, with `loopFamilyHopSet` and one-family non-vacuity
     witness `exists_loopFamily_spansAllMatrixUnits` (which uses `kernel = 0` and `backAction = 0`,
     outside `AdmissibleLoop`, so every admissible loop — including the four instances — still
     needs `HopsIndependentlySpanMatrixUnits`).
   - Separate from the unconditional matrix contraction identity
     `threeHopTrace_eq_matMulTensor_contraction` (which holds for every matrix triple `(X, Y, Z)`),
     span membership of every matrix unit in each hop span requires the explicit hypothesis
     `HopsIndependentlySpanMatrixUnits` (`loop_threeHop_realizes_matMulTensor`).
   - On diagonal, lower-triangular, causal (lower-triangular in any shared time order `π`), or
     simultaneously diagonalizable families (including powers of a single diagonalizable matrix),
     `threeHopTrace` collapses to the diagonal tensor `diagTensor n` (`D_n`:
     `∑ i, X i i * Y i i * Z i i`), causal families fail `SpansAllMatrixUnits` for `n ≥ 2`,
     `triRank ℝ (diagTensor n) = n`, and `¬ TriRestrictsTo ℝ (matMulTensor ℝ n n n) (diagTensor n)`
     for `n ≥ 2`.
   - Standalone `tripod_load_nine_fourths_bound` (`Unification.OmegaBridge.rectExponent 1 1 1 = 9 / 4`
     and `wireLoad ≤ (9 / 4) * dStar`), kept separate from `recordMatrixRank`.
6. **Bridge to `recordMatrixRank` under independent matrix-unit hops** (Section 6):
   - `P1_from_loop` requires three `EmbeddedFieldLoop` families satisfying
     `HopsIndependentlySpanMatrixUnits N` before restricting `matMulTensor ℝ N N N` to `n ≤ N`.
   - `recordMatrixRank_exponent_of_asymptotic_modes` composes `ModesPerHopAsymptoticRe n` with an
     explicit real exponent parameter `ω` (NOT equated to `rectExponent 1 1 1`);
     `k41_recordCells_eq_rpow` is split off as a standalone identity.
7. **Single-point observability of an `m`-mode span and Vandermonde conditioning bounds** (Section 7):
   - Kalman observability & Hautus criterion (`kalman_observability_determines_state`,
     `hautus_observability_iff_of_diag`, `positive_hautus_gives_observability`), plus
     `EmbeddedFieldLoop.point_readout_observability` deriving readout weights `c` from BOTH
     `L.graph` and `L.kernel` and reconstructing the finite `n`-mode span `fieldOfModes` (not
     `WholeState`).
   - Concrete closed-form conditioning constant `vandermondeCondBound` proved to satisfy
     `BoundedConditioning (Matrix.vandermonde (sampledModeMultipliers T ω))ᵀ κ` for all injective
     `ω` (`sampledModeMultipliers_boundedConditioning`), separation bound
     `vandermondeCondBound_le_of_sep`, determinant upper bound `vandermonde_det_upper_bound`,
     exponential conditioning lower bound `vandermondeCondBound_lower_of_det`, and
     `finiteTime_vandermonde_mode_cap` (which caps `m` only when `κ` is fixed before `m`; the
     concrete `κ = vandermondeCondBound (sampledModeMultipliers T ω)` depends on those `m` modes
     and does not cap `m`).
   - `point_readout_Re_budget_and_cap`: proves `T / τ = Re`, the fixed-`κ` bound
     `(m : ℝ) ≤ 1 + κ * Re`, the mode-dependent concrete `vandermondeCondBound` clauses (which do
     not cap `m` unless `κ` is fixed before `m`), and `PointReadoutSaturates n P → (n : ℝ) = Re`
     without passing `n` to `matMulTensor`.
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

/-- Full closed-loop drive reading all three components of `WholeState n K τ = (θ, h, Φ)`
with field-history evaluation at `(L.emb.unitPos i, fieldLag i)`. -/
def EmbeddedFieldLoop.historyDrive {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (L : EmbeddedFieldLoop n τ K) (fieldLag : Fin n → DelayWindow τ)
    (i : Fin n) (w : WholeState n K τ) : ℝ :=
  L.intrinsicDrive i +
  (∑ j : Fin n, L.graph.weight j i * L.directCoupling (w.1 i) (w.2.1 j i (L.graph.delay j i))) +
  L.backAction (w.2.2 (L.emb.unitPos i, fieldLag i)) (w.1 i)

/-- Replace only the conduction delay on directed edge `j₀ → k₀` by `d : DelayWindow τ`. -/
def EmbeddedFieldLoop.withEdgeDelay {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (L : EmbeddedFieldLoop n τ K) (j₀ k₀ : Fin n) (d : DelayWindow τ) :
    EmbeddedFieldLoop n τ K :=
  { L with
    graph :=
      { weight := L.graph.weight
        delay := fun j k => if j = j₀ ∧ k = k₀ then d else L.graph.delay j k } }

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
symmetric constant-diagonal separating kernel (`G(p, q) < G(p, p)`), presynaptic edge source,
nonnegative non-constant unit source, and quadratic back-action `α(θ) φ + β(θ) φ²` with
`α ≥ 0`, `β > 0`, and **nonconstant** gain `∃ c c', β c ≠ β c'`. -/
structure AdmissibleLoop {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (L : EmbeddedFieldLoop n τ K) : Prop where
  hn : 3 ≤ n
  hτ : 0 < τ
  hW_nn : ∀ u v : Fin n, 0 ≤ L.graph.weight u v
  hG_pos : ∀ y z : K, 0 < L.kernel (y, z)
  hG_symm : ∀ y z : K, L.kernel (y, z) = L.kernel (z, y)
  hG_diag : ∀ y z : K, L.kernel (y, y) = L.kernel (z, z)
  hG_sep : ∃ p q : K, L.kernel (p, q) < L.kernel (p, p)
  hpre : L.edgeSource = fun x _ => L.unitSource x
  hs_nn : ∀ x : ℝ, 0 ≤ L.unitSource x
  hs_nontriv : ∃ a b : ℝ, L.unitSource a < L.unitSource b
  hF_quad : ∃ α β : ℝ → ℝ,
    (L.backAction = fun φ θ_i => α θ_i * φ + β θ_i * φ ^ 2) ∧
    (∀ x : ℝ, 0 ≤ α x) ∧ (∀ x : ℝ, 0 < β x) ∧ (∃ c c' : ℝ, β c ≠ β c')

/-! ## Section 2: Abstract Theorems (Re-proved Once for `EmbeddedFieldLoop`) -/

/-- **Abstract T1 (Field generation by definition, with finite-rank instantaneous image):**
Linearity of `L.sourceMap : GraphActivity n →ₗ[ℝ] C(K, ℝ)` is part of its linear-map type.
This theorem records the definitional identity `L.field θ = L.sourceMap (L.activity θ)`, the
expanded unit + edge kernel double sum, and the finite-rank bound `finrank ≤ n + n²` on the
instantaneous range `LinearMap.range L.sourceMap`. -/
theorem EmbeddedFieldLoop.graph_produces_field {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (L : EmbeddedFieldLoop n τ K) (θ : Fin n → ℝ) (y : K) :
    L.field θ = L.sourceMap (L.activity θ) ∧
    L.field θ y =
      (∑ j : Fin n, L.kernel (y, L.emb.unitPos j) * L.unitSource (θ j)) +
      (∑ j : Fin n, ∑ k : Fin n,
        L.kernel (y, L.emb.edgePos j k) * (L.graph.weight j k * L.edgeSource (θ j) (θ k))) ∧
    (FiniteDimensional ℝ (LinearMap.range L.sourceMap) ∧
      Module.finrank ℝ (LinearMap.range L.sourceMap) ≤ n + n ^ 2) :=
  ⟨rfl, generatedField_apply L.kernel L.graph L.emb (L.activity θ) y,
   generatedField_range_finrank_le L.kernel L.graph L.emb⟩

/-- **Abstract T2 (Embedding sensitivity of `generatedField`, zero-edge-current witness):**
For any `n ≥ 1`, `τ > 0`, and separating kernel `L.kernel`, there exist two spatial embeddings
`emb₁ ≠ emb₂` of `L.graph` and a zero-edge-current activity `act` (`act.2 = 0`, so weights and
delays do not enter) yielding unequal `generatedField L.kernel L.graph`, and no function of
`(graph, activity)` alone determines `generatedField` across all embeddings. (This varies the
embedding argument of `generatedField`, not `L.emb` inside `L.field` directly.) -/
theorem EmbeddedFieldLoop.embedding_matters {n : ℕ} (hn : 1 ≤ n) {τ : ℝ} (hτ : 0 < τ)
    {K : Type*} [TopologicalSpace K] (L : EmbeddedFieldLoop n τ K)
    {p q : K} (hsep : ∃ y : K, L.kernel (y, p) ≠ L.kernel (y, q)) :
    (∃ (emb₁ emb₂ : SpatialEmbedding n K) (act : GraphActivity n),
      emb₁ ≠ emb₂ ∧ act.2 = (fun _ _ => 0) ∧
      generatedField L.kernel L.graph emb₁ act ≠ generatedField L.kernel L.graph emb₂ act) ∧
    ¬ ∃ Φ : WiringGraph n τ → GraphActivity n → C(K, ℝ),
      ∀ (emb : SpatialEmbedding n K) (g : WiringGraph n τ) (act : GraphActivity n),
        Φ g act = generatedField L.kernel g emb act :=
  ⟨two_embeddings_different_fields hn L.kernel L.graph hsep,
   wiring_alone_does_not_determine_field hn hτ L.kernel hsep⟩

/-- Without the field, a missing directed edge `j ↛ i` (`¬ HasEdge L.graph j i`, with `j ≠ i`)
produces zero direct graph-only drive sensitivity from `j` to `i` (even when `i` has other
incoming edges). -/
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

/-- **Abstract T3 (Corollary — positive kernel and strictly monotone `F` change instantaneous
drive on a non-edge):**
For any distinct units `j ≠ i` with no direct graph edge `j ↛ i` (`¬ HasEdge L.graph j i`),
under nonnegative weights, nonnegative kernel with `0 < G(x_i, x_j)`, presynaptic edge source,
nonnegative non-constant unit source, and strictly monotone back-action on `[0, ∞)`:
unit `j` has zero graph-only drive sensitivity onto `i`, yet `LoopEffectivelyCoupled L j i`
holds (two phase vectors differing only at `j` give unequal instantaneous drives at `i`).
Moreover, if `HasNoInEdges L.graph i`, then `¬ HasDirectedPath L.graph j i`. -/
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

/-- **Abstract T4 (Genuine three-body drive with nonconstant gain `β(θ_i)`):**
1. The graph-only drive is always star-pairwise (`IsStarPairwiseDrive`), and the linear field
   layer has zero mixed second difference between any two distinct units `j ≠ k`.
2. Under `AdmissibleLoop L` (nonlinear quadratic back-action with **nonconstant** gain `β`),
   on **every** unit `i : Fin n`, `L.drive i` breaks the star ansatz
   (`¬ IsStarPairwiseDrive i (L.drive i)`) AND has a nonzero third-order mixed difference,
   refuting every all-pairs pairwise model (`¬ IsAllPairsDrive (L.drive i)` and
   `¬ IsAllPairsOrderedDrive i (L.drive i)`).
(The `Unification.Clocks` triangle shift-invariance theorem is independent of `field` and
`drive` and is NOT bundled here.) -/
theorem EmbeddedFieldLoop.loop_three_way_relations {n : ℕ} {τ : ℝ}
    {K : Type*} [TopologicalSpace K] (L : EmbeddedFieldLoop n τ K) (hL : AdmissibleLoop L) :
    (∀ i : Fin n, IsStarPairwiseDrive i (L.graphOnlyDrive i)) ∧
    (∀ (j k : Fin n) (_ : j ≠ k) (a a' b b' : ℝ) (θ₀ : Fin n → ℝ) (y : K),
      FieldOscillators.mixedSecondDiff j k a a' b b' θ₀ (fun θ => L.field θ y) = 0) ∧
    (∀ i : Fin n, ¬ IsStarPairwiseDrive i (L.drive i)) ∧
    (∀ i : Fin n, ¬ IsAllPairsDrive (L.drive i) ∧ ¬ IsAllPairsOrderedDrive i (L.drive i)) := by
  refine ⟨fun i => graphOnlyDrive_isStarPairwise L.toOscillatorSystem i,
    fun j k hjk a a' b b' θ₀ y =>
      field_layer_mixedSecondDiff_zero L.toOscillatorSystem hL.hpre hjk a a' b b' θ₀ y,
    ?_, ?_⟩
  · intro i
    obtain ⟨a, b, hs_lt⟩ := hL.hs_nontriv
    obtain ⟨α, β, hF_quad, _, hβ_pos, _⟩ := hL.hF_quad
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
    exact quadratic_backAction_not_starPairwise L.toOscillatorSystem hL.hpre α β hF_quad
      hij hik hjk (fun _ => 0) (hβ_pos 0).ne' (heff_pos j).ne' (heff_pos k).ne'
      hs_lt.ne' hs_lt.ne'
  · intro i
    obtain ⟨a, b, hs_lt⟩ := hL.hs_nontriv
    obtain ⟨α, β, hF_quad, _, _, ⟨c, c', hβ_nc⟩⟩ := hL.hF_quad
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
    have hres := quadratic_backAction_not_allPairs L.toOscillatorSystem hL.hpre α β hF_quad
      hij hik hjk (fun _ => 0) hβ_nc.symm (heff_pos j).ne' (heff_pos k).ne'
      hs_lt.ne' hs_lt.ne'
    exact ⟨hres.2.1, hres.2.2⟩

/-- **Abstract T5 (Drive sensitivity to embedding, `F`, and delays + connectome equivalence):**
For any `L : EmbeddedFieldLoop n τ K` with `2 ≤ n`, `τ > 0`, and a positive symmetric
constant-diagonal separating kernel `L.kernel (p, q) < L.kernel (p, p)`:
1. Two loops with `graph = L.graph`, `kernel = L.kernel`, and identical `backAction` differ
   in both `drive` and `delayedDrive` via `emb` alone;
2. Two loops with `graph = L.graph`, `kernel = L.kernel`, and `emb = L.emb` differ in both
   `drive` and `delayedDrive` via `backAction` alone;
3. For any two distinct continuum delays `d₁ ≠ d₂ ∈ DelayWindow τ`, two loops with `L.kernel`,
   identical graph weights, identical `emb`, and identical nonlinear `backAction` differ in
   both `delayedField` and `delayedDrive` via `graph.delay` alone;
4. Two loops with `L.kernel` and **strictly distinct connectomes** (`M₁.graph.weight ≠
   M₂.graph.weight`) yield identical instantaneous `M₁.drive = M₂.drive`;
5. No function of `WiringGraph n τ` determines `M.drive` or `M.delayedDrive`, and no function
   of `graph.weight` alone determines `M.delayedDrive`. -/
theorem EmbeddedFieldLoop.drive_sensitivity_and_connectome_equivalence {n : ℕ} (hn : 2 ≤ n)
    {τ : ℝ} (hτ : 0 < τ) {K : Type*} [TopologicalSpace K] (L : EmbeddedFieldLoop n τ K)
    (hG_pos : ∀ y z : K, 0 < L.kernel (y, z))
    (hG_symm : ∀ y z : K, L.kernel (y, z) = L.kernel (z, y))
    (hG_diag : ∀ y z : K, L.kernel (y, y) = L.kernel (z, z))
    {p q : K} (hG_lt : L.kernel (p, q) < L.kernel (p, p)) :
    (∃ L₁ L₂ : EmbeddedFieldLoop n τ K,
      L₁.graph = L.graph ∧ L₂.graph = L.graph ∧
      L₁.kernel = L.kernel ∧ L₂.kernel = L.kernel ∧
      L₁.backAction = L₂.backAction ∧ L₁.emb ≠ L₂.emb ∧
      L₁.drive ≠ L₂.drive ∧ L₁.delayedDrive ≠ L₂.delayedDrive) ∧
    (∃ L₁ L₂ : EmbeddedFieldLoop n τ K,
      L₁.graph = L.graph ∧ L₂.graph = L.graph ∧
      L₁.kernel = L.kernel ∧ L₂.kernel = L.kernel ∧
      L₁.emb = L.emb ∧ L₂.emb = L.emb ∧ L₁.backAction ≠ L₂.backAction ∧
      L₁.drive ≠ L₂.drive ∧ L₁.delayedDrive ≠ L₂.delayedDrive) ∧
    (∀ d₁ d₂ : DelayWindow τ, d₁ ≠ d₂ →
      ∃ L₁ L₂ : EmbeddedFieldLoop n τ K,
        L₁.graph.weight = L₂.graph.weight ∧ L₁.graph.delay ≠ L₂.graph.delay ∧
        L₁.emb = L₂.emb ∧ L₁.kernel = L.kernel ∧ L₂.kernel = L.kernel ∧
        L₁.backAction = L₂.backAction ∧
        L₁.delayedField ≠ L₂.delayedField ∧ L₁.delayedDrive ≠ L₂.delayedDrive) ∧
    (∃ L₁ L₂ : EmbeddedFieldLoop n τ K,
      L₁.graph ≠ L₂.graph ∧ L₁.graph.weight ≠ L₂.graph.weight ∧
      L₁.kernel = L.kernel ∧ L₂.kernel = L.kernel ∧ L₁.drive = L₂.drive) ∧
    (¬ ∃ Φ : WiringGraph n τ → (Fin n → (Fin n → ℝ) → ℝ),
      ∀ M : EmbeddedFieldLoop n τ K, Φ M.graph = M.drive) ∧
    (¬ ∃ Φ : WiringGraph n τ → (Fin n → (Fin n → ℝ) → EdgeDelayState n τ → ℝ),
      ∀ M : EmbeddedFieldLoop n τ K, Φ M.graph = M.delayedDrive) ∧
    (¬ ∃ Φ : (Fin n → Fin n → ℝ) → (Fin n → (Fin n → ℝ) → EdgeDelayState n τ → ℝ),
      ∀ M : EmbeddedFieldLoop n τ K, Φ M.graph.weight = M.delayedDrive) := by
  have hsep : L.kernel (p, p) ≠ L.kernel (p, q) := ne_of_gt hG_lt
  obtain ⟨S₁, S₂, hg1, hg2, hk1, hk2, hF, hemb, hdrv, hdel⟩ :=
    same_graph_different_dynamics_via_embedding hn L.graph L.kernel hsep
  obtain ⟨R₁, R₂, rhg1, rhg2, rhe1, rhe2, rhk1, rhk2, rhF, rhdrv, rhdel⟩ :=
    same_graph_different_dynamics_via_response (by omega) L.graph L.emb L.kernel (hG_pos _ _).ne'
  obtain ⟨C₁, C₂, chg, chw, _, _, chk1, chk2, _, _, _, _, _, chdrv⟩ :=
    distinct_connectomes_same_instantaneous_drive hn hτ L.kernel hG_symm hG_diag hG_lt
  have hdel_wit : ∀ d₁ d₂ : DelayWindow τ, d₁ ≠ d₂ →
      ∃ L₁ L₂ : EmbeddedFieldLoop n τ K,
        L₁.graph.weight = L₂.graph.weight ∧ L₁.graph.delay ≠ L₂.graph.delay ∧
        L₁.emb = L₂.emb ∧ L₁.kernel = L.kernel ∧ L₂.kernel = L.kernel ∧
        L₁.backAction = L₂.backAction ∧
        L₁.delayedField ≠ L₂.delayedField ∧ L₁.delayedDrive ≠ L₂.delayedDrive := by
    intro d₁ d₂ hd
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    let S0 : FieldOscillatorSystem n τ K :=
      { graph := { weight := fun j k => if j = i0 ∧ k = i1 then 1 else 0
                   delay := fun _ _ => d₁ }
        emb := ⟨fun _ => p, fun _ _ => p⟩
        kernel := L.kernel
        omega := fun _ => 0
        somaCurrent := fun x => (Real.sin x) ^ 2
        synCurrent := fun x _ => (Real.sin x) ^ 2
        synDrive := fun x y => Real.sin (y - x)
        backAction := fun φ θ_i => φ + (1 + (Real.sin θ_i) ^ 2) * φ ^ 2 }
    have hs_lt : S0.somaCurrent 0 < S0.somaCurrent (Real.pi / 2) := by
      simp [S0, Real.sin_zero, Real.sin_pi_div_two]
    have hres := same_weights_different_delays_different_delayedDrive S0 (j₀ := i0) (k₀ := i1) h01
      (by simp [S0]) (fun u v => by dsimp only [S0]; split_ifs <;> norm_num)
      (fun y z => (hG_pos y z).le) (hG_pos _ _) rfl (fun x => sq_nonneg _) hs_lt
      (fun u v hu huv => by
        change u + (1 + (Real.sin 0) ^ 2) * u ^ 2 < v + (1 + (Real.sin 0) ^ 2) * v ^ 2
        simp only [Real.sin_zero]
        nlinarith)
      hd
    exact ⟨ofOscillatorSystem (S0.withEdgeDelay i0 i1 d₁),
      ofOscillatorSystem (S0.withEdgeDelay i0 i1 d₂),
      hres.1, hres.2.1, rfl, rfl, rfl, rfl, hres.2.2.1, hres.2.2.2⟩
  refine ⟨⟨ofOscillatorSystem S₁, ofOscillatorSystem S₂, hg1, hg2, hk1, hk2, hF, hemb, hdrv, hdel⟩,
    ⟨ofOscillatorSystem R₁, ofOscillatorSystem R₂, rhg1, rhg2, rhk1, rhk2, rhe1, rhe2, rhF,
      rhdrv, rhdel⟩,
    hdel_wit,
    ⟨ofOscillatorSystem C₁, ofOscillatorSystem C₂, chg, chw, chk1, chk2, chdrv⟩,
    ?_, ?_, ?_⟩
  · rintro ⟨Φ, hΦ⟩
    have heq : (ofOscillatorSystem S₁).drive = (ofOscillatorSystem S₂).drive := by
      rw [← hΦ (ofOscillatorSystem S₁), ← hΦ (ofOscillatorSystem S₂)]
      exact congrArg Φ (hg1.trans hg2.symm)
    exact hdrv heq
  · rintro ⟨Φ, hΦ⟩
    have heq : (ofOscillatorSystem S₁).delayedDrive = (ofOscillatorSystem S₂).delayedDrive := by
      rw [← hΦ (ofOscillatorSystem S₁), ← hΦ (ofOscillatorSystem S₂)]
      exact congrArg Φ (hg1.trans hg2.symm)
    exact hdel heq
  · rintro ⟨Φ, hΦ⟩
    have : Infinite (DelayWindow τ) := infinite_delayWindow hτ
    obtain ⟨d₁, d₂, hd⟩ := exists_pair_ne (DelayWindow τ)
    obtain ⟨M₁, M₂, hw, _, _, _, _, _, _, hne⟩ := hdel_wit d₁ d₂ hd
    exact hne (by rw [← hΦ M₁, ← hΦ M₂, hw])

/-- **Abstract T6 (History state dimension, finite-rank instantaneous field, and
infinite-dimensional field-history and continuum-delay images):**
For any compact Hausdorff infinite continuum `K`, `2 ≤ n`, `0 < τ`, and `L : EmbeddedFieldLoop n τ K`
with positive kernel `L.kernel > 0`:
1. Instantaneous `L.sourceMap` has finite-dimensional range with `finrank ≤ n + n²`;
2. `WholeState n K τ`, `EdgeDelayState n τ`, and `FieldHistoryState K τ` are infinite-dimensional
   (`ℵ₀ < Module.rank`);
3. The generated spatiotemporal field-history image
   `LinearMap.range (generatedFieldHistory L.kernel L.graph L.emb)` is infinite-dimensional
   (`ℵ₀ < Module.rank`) and not contained in any finite-dimensional subspace of
   `FieldHistoryState K τ`;
4. Continuum-delay `delayedDrive` and `historyDrive` operator images (as delays range over
   `DelayWindow τ`) are not contained in any finite-dimensional subspace;
5. Function-space sensor-grid and clocked-stack corollaries hold on the continuous history
   spaces. -/
theorem EmbeddedFieldLoop.whole_state_infinite_dimensional {n : ℕ} (hn : 2 ≤ n) {τ : ℝ}
    (hτ : 0 < τ) {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [Infinite K]
    (L : EmbeddedFieldLoop n τ K) (hG_pos : ∀ y z : K, 0 < L.kernel (y, z)) :
    (FiniteDimensional ℝ (LinearMap.range L.sourceMap) ∧
      Module.finrank ℝ (LinearMap.range L.sourceMap) ≤ n + n ^ 2) ∧
    (¬ FiniteDimensional ℝ (WholeState n K τ) ∧
     Cardinal.aleph0 < Module.rank ℝ (WholeState n K τ) ∧
     ¬ FiniteDimensional ℝ (EdgeDelayState n τ) ∧
     ¬ FiniteDimensional ℝ (FieldHistoryState K τ)) ∧
    (¬ FiniteDimensional ℝ (LinearMap.range (generatedFieldHistory L.kernel L.graph L.emb)) ∧
     Cardinal.aleph0 < Module.rank ℝ (LinearMap.range (generatedFieldHistory L.kernel L.graph L.emb)) ∧
     ∀ W : Submodule ℝ (FieldHistoryState K τ), FiniteDimensional ℝ W →
       ¬ ((LinearMap.range (generatedFieldHistory L.kernel L.graph L.emb) : Set (FieldHistoryState K τ)) ⊆
         (W : Set (FieldHistoryState K τ)))) ∧
    (∃ (M₀ : EmbeddedFieldLoop n τ K) (i j₀ k₀ : Fin n),
      M₀.kernel = L.kernel ∧
      (∀ W : Submodule ℝ (EdgeDelayState n τ → ℝ), FiniteDimensional ℝ W →
        ¬ Set.range (fun d : DelayWindow τ => fun h : EdgeDelayState n τ =>
            (M₀.withEdgeDelay j₀ k₀ d).delayedDrive i 0 h) ⊆
          (W : Set (EdgeDelayState n τ → ℝ))) ∧
      (∀ W : Submodule ℝ (WholeState n K τ → ℝ), FiniteDimensional ℝ W →
        ¬ Set.range (fun d : DelayWindow τ => fun w : WholeState n K τ =>
            M₀.historyDrive (fun _ => d) i w) ⊆
          (W : Set (WholeState n K τ → ℝ)))) ∧
    ((∀ (I : StrictlyPositiveCoupling (K × DelayWindow τ)) (S : Finset (K × DelayWindow τ)),
        ¬ ∃ Φ : (S → ℝ) → ℝ, ∀ φ : FieldHistoryState K τ, I.eval φ = Φ (fun s => φ s.1)) ∧
      (∀ (I : StrictlyPositiveCoupling K) (S : Finset K),
        ¬ ∃ Φ : (S → ℝ) → ℝ, ∀ φ : C(K, ℝ), I.eval φ = Φ (fun s => φ s.1)) ∧
      (∀ (L_lag N : ℕ) {α : Type} (T : WholeState n K τ → α), Function.Injective T →
        ¬ ∃ (P : WholeState n K τ →ₗ[ℝ] ClockedLagState L_lag N) (Φ : ClockedLagState L_lag N → α),
          ∀ s : WholeState n K τ, T s = Φ (P s))) := by
  have : Infinite (K × DelayWindow τ) := infinite_prod_delayWindow hτ
  obtain ⟨p⟩ := (inferInstance : Nonempty K)
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let d0 : DelayWindow τ := ⟨0, Set.right_mem_Icc.mpr (by linarith)⟩
  let S₀ : FieldOscillatorSystem n τ K :=
    { graph := { weight := fun j k => if j = i0 ∧ k = i1 then 1 else 0
                 delay := fun _ _ => d0 }
      emb := ⟨fun _ => p, fun _ _ => p⟩
      kernel := L.kernel
      omega := fun _ => 0
      somaCurrent := fun x => (Real.sin x) ^ 2
      synCurrent := fun x _ => (Real.sin x) ^ 2
      synDrive := fun x y => Real.sin (y - x)
      backAction := fun φ θ_i => φ + (1 + (Real.sin θ_i) ^ 2) * φ ^ 2 }
  have hfield_nz : S₀.kernel (S₀.emb.unitPos i0, S₀.emb.edgePos i0 i1) *
      (S₀.graph.weight i0 i1 * S₀.synCurrent (Real.pi / 2) 0) ≠ 0 := by
    simp only [S₀, Real.sin_pi_div_two, one_pow, mul_one, and_self, ↓reduceIte]
    exact (hG_pos _ _).ne'
  have hdrive_nz : S₀.backAction (S₀.kernel (S₀.emb.unitPos i0, S₀.emb.edgePos i0 i1) *
      (S₀.graph.weight i0 i1 * S₀.synCurrent (Real.pi / 2) 0)) 0 ≠ 0 := by
    simp only [S₀, Real.sin_pi_div_two, Real.sin_zero, one_pow, mul_one, and_self, ↓reduceIte]
    have hg : 0 < L.kernel (p, p) := hG_pos p p
    have hpos : 0 < L.kernel (p, p) + (1 + (0 : ℝ) ^ 2) * L.kernel (p, p) ^ 2 := by positivity
    exact hpos.ne'
  have hcd := continuum_delay_drive_and_field_linearIndependent hτ S₀ h01 rfl
    (by simp [S₀, Real.sin_zero]) (by simp [S₀, Real.sin_zero])
    (by simp [S₀, Real.sin_zero]) (by simp [S₀, Real.sin_zero])
    hfield_nz hdrive_nz
  have hhl := continuum_fieldLag_historyDrive_linearIndependent hτ S₀ i0 rfl
    (by simp [S₀, Real.sin_zero]) (by simp [S₀, Real.sin_zero]) (b := 1)
    (by simp [S₀, Real.sin_zero])
  exact ⟨generatedField_range_finrank_le L.kernel L.graph L.emb,
    ⟨(FieldOscillators.wholeState_infinite_dimensional n (K := K) hτ).1,
     (FieldOscillators.wholeState_infinite_dimensional n (K := K) hτ).2,
     (edgeDelayState_infinite_dimensional (by omega) hτ).1,
     (fieldHistoryState_infinite_dimensional (K := K) hτ).1⟩,
    generatedFieldHistory_range_infinite_dimensional hτ L.kernel L.graph L.emb
      (j₀ := i0) (y₀ := p) (hG_pos _ _).ne',
    ⟨ofOscillatorSystem S₀, i0, i0, i1, rfl, hcd.2.2.1, hhl.2⟩,
    ⟨fun I S => no_finite_grid_determines_coupling I S,
     fun I S => no_finite_grid_determines_coupling I S,
     fun L_lag N α T hT => no_clocked_stack_factors_wholeState_drive hτ hT⟩⟩

/-- Exact conjunction of all six abstract theorems T1–T6 for an `EmbeddedFieldLoop` (retaining
every clause of `graph_produces_field`, `embedding_matters`, `field_couples_non_edge`,
`loop_three_way_relations`, `drive_sensitivity_and_connectome_equivalence`, and
`whole_state_infinite_dimensional`). -/
def AllLoopTheorems {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (L : EmbeddedFieldLoop n τ K) : Prop :=
  -- (1) Full T1: field generation by definition + finite-rank instantaneous image (≤ n + n²)
  ((∀ θ y, L.field θ = L.sourceMap (L.activity θ) ∧
      L.field θ y =
        (∑ j : Fin n, L.kernel (y, L.emb.unitPos j) * L.unitSource (θ j)) +
        (∑ j : Fin n, ∑ k : Fin n,
          L.kernel (y, L.emb.edgePos j k) * (L.graph.weight j k * L.edgeSource (θ j) (θ k)))) ∧
    FiniteDimensional ℝ (LinearMap.range L.sourceMap) ∧
    Module.finrank ℝ (LinearMap.range L.sourceMap) ≤ n + n ^ 2) ∧
  -- (2) Full T2: embedding sensitivity of generatedField (zero-edge-current witness)
  ((∃ (emb₁ emb₂ : SpatialEmbedding n K) (act : GraphActivity n),
      emb₁ ≠ emb₂ ∧ act.2 = (fun _ _ => 0) ∧
      generatedField L.kernel L.graph emb₁ act ≠ generatedField L.kernel L.graph emb₂ act) ∧
    ¬ ∃ Φ : WiringGraph n τ → GraphActivity n → C(K, ℝ),
      ∀ (emb : SpatialEmbedding n K) (g : WiringGraph n τ) (act : GraphActivity n),
        Φ g act = generatedField L.kernel g emb act) ∧
  -- (3) Full T3: positive kernel and monotone F change instantaneous drive on every non-edge
  (∀ j i : Fin n, j ≠ i → ¬ HasEdge L.graph j i →
    ¬ LoopGraphOnlyCoupled L j i ∧ LoopEffectivelyCoupled L j i ∧
    (HasNoInEdges L.graph i → ¬ HasDirectedPath L.graph j i)) ∧
  -- (4) Full T4: genuine three-body drive (star-pairwise graph-only, Δ_field = 0,
  --     ¬ IsStarPairwiseDrive, ¬ IsAllPairsDrive, ¬ IsAllPairsOrderedDrive)
  ((∀ i : Fin n, IsStarPairwiseDrive i (L.graphOnlyDrive i)) ∧
    (∀ (j k : Fin n) (_ : j ≠ k) (a a' b b' : ℝ) (θ₀ : Fin n → ℝ) (y : K),
      FieldOscillators.mixedSecondDiff j k a a' b b' θ₀ (fun θ => L.field θ y) = 0) ∧
    (∀ i : Fin n, ¬ IsStarPairwiseDrive i (L.drive i)) ∧
    (∀ i : Fin n, ¬ IsAllPairsDrive (L.drive i) ∧ ¬ IsAllPairsOrderedDrive i (L.drive i))) ∧
  -- (5) Full T5: embedding, back-action, and delay sensitivity witnesses +
  --     distinct connectomes sharing instantaneous drive + all three non-determination clauses
  ((∃ L₁ L₂ : EmbeddedFieldLoop n τ K,
      L₁.graph = L.graph ∧ L₂.graph = L.graph ∧
      L₁.kernel = L.kernel ∧ L₂.kernel = L.kernel ∧
      L₁.backAction = L₂.backAction ∧ L₁.emb ≠ L₂.emb ∧
      L₁.drive ≠ L₂.drive ∧ L₁.delayedDrive ≠ L₂.delayedDrive) ∧
    (∃ L₁ L₂ : EmbeddedFieldLoop n τ K,
      L₁.graph = L.graph ∧ L₂.graph = L.graph ∧
      L₁.kernel = L.kernel ∧ L₂.kernel = L.kernel ∧
      L₁.emb = L.emb ∧ L₂.emb = L.emb ∧ L₁.backAction ≠ L₂.backAction ∧
      L₁.drive ≠ L₂.drive ∧ L₁.delayedDrive ≠ L₂.delayedDrive) ∧
    (∀ d₁ d₂ : DelayWindow τ, d₁ ≠ d₂ →
      ∃ L₁ L₂ : EmbeddedFieldLoop n τ K,
        L₁.graph.weight = L₂.graph.weight ∧ L₁.graph.delay ≠ L₂.graph.delay ∧
        L₁.emb = L₂.emb ∧ L₁.kernel = L.kernel ∧ L₂.kernel = L.kernel ∧
        L₁.backAction = L₂.backAction ∧
        L₁.delayedField ≠ L₂.delayedField ∧ L₁.delayedDrive ≠ L₂.delayedDrive) ∧
    (∃ L₁ L₂ : EmbeddedFieldLoop n τ K,
      L₁.graph ≠ L₂.graph ∧ L₁.graph.weight ≠ L₂.graph.weight ∧
      L₁.kernel = L.kernel ∧ L₂.kernel = L.kernel ∧ L₁.drive = L₂.drive) ∧
    (¬ ∃ Φ : WiringGraph n τ → (Fin n → (Fin n → ℝ) → ℝ),
      ∀ M : EmbeddedFieldLoop n τ K, Φ M.graph = M.drive) ∧
    (¬ ∃ Φ : WiringGraph n τ → (Fin n → (Fin n → ℝ) → EdgeDelayState n τ → ℝ),
      ∀ M : EmbeddedFieldLoop n τ K, Φ M.graph = M.delayedDrive) ∧
    (¬ ∃ Φ : (Fin n → Fin n → ℝ) → (Fin n → (Fin n → ℝ) → EdgeDelayState n τ → ℝ),
      ∀ M : EmbeddedFieldLoop n τ K, Φ M.graph.weight = M.delayedDrive)) ∧
  -- (6) Full T6: WholeState, EdgeDelayState, FieldHistoryState, generatedFieldHistory,
  --     continuum-delay delayedDrive and historyDrive, sensor-grid, and clocked-stack clauses
  ((FiniteDimensional ℝ (LinearMap.range L.sourceMap) ∧
      Module.finrank ℝ (LinearMap.range L.sourceMap) ≤ n + n ^ 2) ∧
    (¬ FiniteDimensional ℝ (WholeState n K τ) ∧
     Cardinal.aleph0 < Module.rank ℝ (WholeState n K τ) ∧
     ¬ FiniteDimensional ℝ (EdgeDelayState n τ) ∧
     ¬ FiniteDimensional ℝ (FieldHistoryState K τ)) ∧
    (¬ FiniteDimensional ℝ (LinearMap.range (generatedFieldHistory L.kernel L.graph L.emb)) ∧
     Cardinal.aleph0 < Module.rank ℝ (LinearMap.range (generatedFieldHistory L.kernel L.graph L.emb)) ∧
     ∀ W : Submodule ℝ (FieldHistoryState K τ), FiniteDimensional ℝ W →
       ¬ ((LinearMap.range (generatedFieldHistory L.kernel L.graph L.emb) : Set (FieldHistoryState K τ)) ⊆
         (W : Set (FieldHistoryState K τ)))) ∧
    (∃ (M₀ : EmbeddedFieldLoop n τ K) (i j₀ k₀ : Fin n),
      M₀.kernel = L.kernel ∧
      (∀ W : Submodule ℝ (EdgeDelayState n τ → ℝ), FiniteDimensional ℝ W →
        ¬ Set.range (fun d : DelayWindow τ => fun h : EdgeDelayState n τ =>
            (M₀.withEdgeDelay j₀ k₀ d).delayedDrive i 0 h) ⊆
          (W : Set (EdgeDelayState n τ → ℝ))) ∧
      (∀ W : Submodule ℝ (WholeState n K τ → ℝ), FiniteDimensional ℝ W →
        ¬ Set.range (fun d : DelayWindow τ => fun w : WholeState n K τ =>
            M₀.historyDrive (fun _ => d) i w) ⊆
          (W : Set (WholeState n K τ → ℝ)))) ∧
    ((∀ (I : StrictlyPositiveCoupling (K × DelayWindow τ)) (S : Finset (K × DelayWindow τ)),
        ¬ ∃ Φ : (S → ℝ) → ℝ, ∀ φ : FieldHistoryState K τ, I.eval φ = Φ (fun s => φ s.1)) ∧
      (∀ (I : StrictlyPositiveCoupling K) (S : Finset K),
        ¬ ∃ Φ : (S → ℝ) → ℝ, ∀ φ : C(K, ℝ), I.eval φ = Φ (fun s => φ s.1)) ∧
      (∀ (L_lag N : ℕ) {α : Type} (T : WholeState n K τ → α), Function.Injective T →
        ¬ ∃ (P : WholeState n K τ →ₗ[ℝ] ClockedLagState L_lag N) (Φ : ClockedLagState L_lag N → α),
          ∀ s : WholeState n K τ, T s = Φ (P s))))

/-- **Unified Inheritance Theorem (`EmbeddedFieldLoop.all_theorems`):**
Any concrete instance `L : EmbeddedFieldLoop n τ K` over a compact Hausdorff infinite continuum `K`
satisfying `AdmissibleLoop L` inherits every clause of T1–T6 in one step. -/
theorem EmbeddedFieldLoop.all_theorems {n : ℕ} {τ : ℝ} {K : Type*}
    [TopologicalSpace K] [CompactSpace K] [T2Space K] [Infinite K]
    (L : EmbeddedFieldLoop n τ K) (hL : AdmissibleLoop L) :
    AllLoopTheorems L := by
  obtain ⟨p, q, hG_lt⟩ := hL.hG_sep
  obtain ⟨a, b, hs_lt⟩ := hL.hs_nontriv
  obtain ⟨α, β, hF_quad, hα_nn, hβ_pos, _⟩ := hL.hF_quad
  have h1_rank := generatedField_range_finrank_le L.kernel L.graph L.emb
  have h2 := L.embedding_matters (by have := hL.hn; omega) hL.hτ ⟨p, ne_of_gt hG_lt⟩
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
  have h4 := L.loop_three_way_relations hL
  have h5 := L.drive_sensitivity_and_connectome_equivalence (by have := hL.hn; omega) hL.hτ
    hL.hG_pos hL.hG_symm hL.hG_diag hG_lt
  have h6 := L.whole_state_infinite_dimensional (by have := hL.hn; omega) hL.hτ hL.hG_pos
  exact ⟨⟨fun θ y => ⟨rfl, generatedField_apply L.kernel L.graph L.emb (L.activity θ) y⟩,
      h1_rank.1, h1_rank.2⟩,
    h2, h3, h4, h5, h6⟩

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

private theorem patchSqDist_symm {d : ℕ} {a b : Fin d → ℝ}
    (y z : SpatialPatch d a b) : patchSqDist d a b (y, z) = patchSqDist d a b (z, y) := by
  change ∑ r : Fin d, (y.1 r - z.1 r) ^ 2 = ∑ r : Fin d, (z.1 r - y.1 r) ^ 2
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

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

theorem screenedElectrostaticKernel_symm {d : ℕ} {a b : Fin d → ℝ} (κ : ℝ)
    (y z : SpatialPatch d a b) :
    screenedElectrostaticKernel d a b κ (y, z) = screenedElectrostaticKernel d a b κ (z, y) := by
  change Real.exp (-κ * patchSqDist d a b (y, z)) / (1 + patchSqDist d a b (y, z)) =
    Real.exp (-κ * patchSqDist d a b (z, y)) / (1 + patchSqDist d a b (z, y))
  rw [patchSqDist_symm]

theorem screenedElectrostaticKernel_diag {d : ℕ} {a b : Fin d → ℝ} (κ : ℝ)
    (y z : SpatialPatch d a b) :
    screenedElectrostaticKernel d a b κ (y, y) = screenedElectrostaticKernel d a b κ (z, z) := by
  change Real.exp (-κ * patchSqDist d a b (y, y)) / (1 + patchSqDist d a b (y, y)) =
    Real.exp (-κ * patchSqDist d a b (z, z)) / (1 + patchSqDist d a b (z, z))
  simp [patchSqDist_self]

theorem screenedElectrostaticKernel_lt_diag {d : ℕ} {a b : Fin d → ℝ} {κ : ℝ} (hκ : 0 ≤ κ)
    {p q : SpatialPatch d a b} (hne : p ≠ q) :
    screenedElectrostaticKernel d a b κ (p, q) < screenedElectrostaticKernel d a b κ (p, p) := by
  have hself : screenedElectrostaticKernel d a b κ (p, p) = 1 := by
    change Real.exp (-κ * patchSqDist d a b (p, p)) / (1 + patchSqDist d a b (p, p)) = 1
    simp [patchSqDist_self]
  rw [hself]
  change Real.exp (-κ * patchSqDist d a b (p, q)) / (1 + patchSqDist d a b (p, q)) < 1
  have hpos := patchSqDist_pos_of_ne hne
  have hexp_le : Real.exp (-κ * patchSqDist d a b (p, q)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  rw [div_lt_one (by linarith)]
  linarith

theorem screenedElectrostaticKernel_separates {d : ℕ} {a b : Fin d → ℝ} {κ : ℝ} (hκ : 0 ≤ κ)
    {p q : SpatialPatch d a b} (hne : p ≠ q) :
    screenedElectrostaticKernel d a b κ (p, p) ≠ screenedElectrostaticKernel d a b κ (p, q) :=
  ne_of_gt (screenedElectrostaticKernel_lt_diag hκ hne)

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

theorem calciumSpreadKernel_symm {d : ℕ} {a b : Fin d → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (y z : SpatialPatch d a b) :
    calciumSpreadKernel d a b lam hlam (y, z) = calciumSpreadKernel d a b lam hlam (z, y) := by
  change 1 / (1 + lam * patchSqDist d a b (y, z)) = 1 / (1 + lam * patchSqDist d a b (z, y))
  rw [patchSqDist_symm]

theorem calciumSpreadKernel_diag {d : ℕ} {a b : Fin d → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (y z : SpatialPatch d a b) :
    calciumSpreadKernel d a b lam hlam (y, y) = calciumSpreadKernel d a b lam hlam (z, z) := by
  change 1 / (1 + lam * patchSqDist d a b (y, y)) = 1 / (1 + lam * patchSqDist d a b (z, z))
  simp [patchSqDist_self]

theorem calciumSpreadKernel_lt_diag {d : ℕ} {a b : Fin d → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {p q : SpatialPatch d a b} (hne : p ≠ q) :
    calciumSpreadKernel d a b lam hlam (p, q) < calciumSpreadKernel d a b lam hlam (p, p) := by
  have hself : calciumSpreadKernel d a b lam hlam (p, p) = 1 := by
    change 1 / (1 + lam * patchSqDist d a b (p, p)) = 1
    simp [patchSqDist_self]
  rw [hself]
  change 1 / (1 + lam * patchSqDist d a b (p, q)) < 1
  have hpos := patchSqDist_pos_of_ne hne
  rw [div_lt_one (by nlinarith)]
  nlinarith

theorem calciumSpreadKernel_separates {d : ℕ} {a b : Fin d → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {p q : SpatialPatch d a b} (hne : p ≠ q) :
    calciumSpreadKernel d a b lam hlam (p, p) ≠ calciumSpreadKernel d a b lam hlam (p, q) :=
  ne_of_gt (calciumSpreadKernel_lt_diag hlam hne)

/-- Scalar regularized inverse-square spatial interaction kernel on `SpatialPatch d a b` with
regularization radius `δ > 0`: `G_δ(y, z) = 1 / (δ² + ‖y - z‖²)`.
*Note:* This is a scalar toy kernel, NOT the 3D vector Biot–Savart cross-product kernel. -/
noncomputable def regularizedInvSqKernel (d : ℕ) (a b : Fin d → ℝ) (δ : ℝ) (hδ : 0 < δ) :
    C(SpatialPatch d a b × SpatialPatch d a b, ℝ) where
  toFun p := 1 / (δ ^ 2 + patchSqDist d a b p)
  continuous_toFun := by
    refine continuous_const.div (continuous_const.add (patchSqDist d a b).continuous) fun p => ?_
    show δ ^ 2 + patchSqDist d a b p ≠ 0
    have hnn := patchSqDist_nonneg p.1 p.2
    have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
    exact ne_of_gt (by linarith)

theorem regularizedInvSqKernel_pos {d : ℕ} {a b : Fin d → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (y z : SpatialPatch d a b) : 0 < regularizedInvSqKernel d a b δ hδ (y, z) := by
  change 0 < 1 / (δ ^ 2 + patchSqDist d a b (y, z))
  have hnn := patchSqDist_nonneg y z
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have : 0 < δ ^ 2 + patchSqDist d a b (y, z) := by linarith
  positivity

theorem regularizedInvSqKernel_symm {d : ℕ} {a b : Fin d → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (y z : SpatialPatch d a b) :
    regularizedInvSqKernel d a b δ hδ (y, z) = regularizedInvSqKernel d a b δ hδ (z, y) := by
  change 1 / (δ ^ 2 + patchSqDist d a b (y, z)) = 1 / (δ ^ 2 + patchSqDist d a b (z, y))
  rw [patchSqDist_symm]

theorem regularizedInvSqKernel_diag {d : ℕ} {a b : Fin d → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (y z : SpatialPatch d a b) :
    regularizedInvSqKernel d a b δ hδ (y, y) = regularizedInvSqKernel d a b δ hδ (z, z) := by
  change 1 / (δ ^ 2 + patchSqDist d a b (y, y)) = 1 / (δ ^ 2 + patchSqDist d a b (z, z))
  simp [patchSqDist_self]

theorem regularizedInvSqKernel_lt_diag {d : ℕ} {a b : Fin d → ℝ} {δ : ℝ} (hδ : 0 < δ)
    {p q : SpatialPatch d a b} (hne : p ≠ q) :
    regularizedInvSqKernel d a b δ hδ (p, q) < regularizedInvSqKernel d a b δ hδ (p, p) := by
  have hself : regularizedInvSqKernel d a b δ hδ (p, p) = 1 / δ ^ 2 := by
    change 1 / (δ ^ 2 + patchSqDist d a b (p, p)) = 1 / δ ^ 2
    simp [patchSqDist_self]
  rw [hself]
  change 1 / (δ ^ 2 + patchSqDist d a b (p, q)) < 1 / δ ^ 2
  have hpos := patchSqDist_pos_of_ne hne
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  exact one_div_lt_one_div_of_lt hδ2 (by linarith)

theorem regularizedInvSqKernel_separates {d : ℕ} {a b : Fin d → ℝ} {δ : ℝ} (hδ : 0 < δ)
    {p q : SpatialPatch d a b} (hne : p ≠ q) :
    regularizedInvSqKernel d a b δ hδ (p, p) ≠ regularizedInvSqKernel d a b δ hδ (p, q) :=
  ne_of_gt (regularizedInvSqKernel_lt_diag hδ hne)

/-- Polymer backbone + loop-contact wiring graph on `n` loci: adjacent backbone edges
`j → j + 1` carry weight `backboneW ≥ 0`, plus architectural loop weights `loopW j i ≥ 0`. -/
def polymerLoopGraph (n : ℕ) {τ : ℝ} (backboneW : ℝ) (loopW : Fin n → Fin n → ℝ)
    (delays : Fin n → Fin n → DelayWindow τ) : WiringGraph n τ where
  weight j i := (if i.val = j.val + 1 then backboneW else 0) + loopW j i
  delay := delays

theorem polymerLoopGraph_weight_nonneg {n : ℕ} {τ : ℝ} {backboneW : ℝ}
    {loopW : Fin n → Fin n → ℝ} (delays : Fin n → Fin n → DelayWindow τ)
    (hbw : 0 ≤ backboneW) (hlw : ∀ u v : Fin n, 0 ≤ loopW u v) :
    ∀ u v : Fin n, 0 ≤ (polymerLoopGraph n backboneW loopW delays).weight u v := by
  intro u v
  unfold polymerLoopGraph
  dsimp only
  have h1 : 0 ≤ if v.val = u.val + 1 then backboneW else 0 := by
    split_ifs <;> linarith
  linarith [hlw u v]

/-- **Instance 1 — Brain (`brainLoop`):**
*Modelling premises (mathematical model, not an empirical claim about biological brains):*
- **Units:** `n` neurons (`3 ≤ n`) characterized by scalar phase/membrane state `θ_i`.
- **Generator graph:** directed synaptic connectome `g : WiringGraph n τ` with nonnegative
  synaptic weights and continuum axonal/synaptic delays in `[-τ, 0]`.
- **Field:** extracellular ephaptic potential `φ ∈ C(SpatialPatch d a b, ℝ)` linearly sourced by
  somatic and presynaptic transmembrane currents `s(θ) = (sin θ)²` through the regularized
  distance-decaying kernel `ephapticKernel d a b (y, z) = 1 / (1 + ‖y - z‖²)`.
- **Back-action:** phase-modulated nonlinear subthreshold/threshold ephaptic modulation
  `F(φ, θ_i) = α_e φ + β_e * (1 + (sin θ_i)²) * φ²` (`α_e ≥ 0, β_e > 0`, nonconstant gain in
  `θ_i`) read at each neuron's somatic location. -/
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
  backAction := fun φ θ_i => α_e * φ + β_e * (1 + (Real.sin θ_i) ^ 2) * φ ^ 2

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
      hG_symm := fun y z => ephapticKernel_symm y z
      hG_diag := fun y z => by
        change ephapticKernel d a b (y, y) = ephapticKernel d a b (z, z)
        rw [ephapticKernel_self, ephapticKernel_self]
      hG_sep := ⟨p, q, by
        change ephapticKernel d a b (p, q) < ephapticKernel d a b (p, p)
        rw [ephapticKernel_self]
        exact ephapticKernel_lt_one_of_ne hpq⟩
      hpre := rfl
      hs_nn := fun x => sq_nonneg _
      hs_nontriv := ⟨0, Real.pi / 2, by simp [brainLoop, Real.sin_zero, Real.sin_pi_div_two]⟩
      hF_quad := ⟨fun _ => α_e, fun θ_i => β_e * (1 + (Real.sin θ_i) ^ 2), rfl,
        fun _ => hα,
        fun θ_i => mul_pos hβ (by positivity),
        ⟨0, Real.pi / 2, by
          simp only [Real.sin_zero, Real.sin_pi_div_two]
          intro h
          linarith⟩⟩ }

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
- **Generator graph:** `polymerLoopGraph n backboneW loopW delays`, combining adjacent backbone
  edges `j → j + 1` of weight `backboneW ≥ 0` with architectural loop contacts `loopW j i ≥ 0`
  and continuum propagation delays `delays` in `[-τ, 0]`.
- **Field:** continuous counterion / electrostatic field `φ ∈ C(SpatialPatch d a b, ℝ)` sourced
  linearly by locus charge activity `s(θ) = 1 / (1 + exp(-θ))` through the regularized screened
  kernel `screenedElectrostaticKernel d a b κ (y, z) = exp(-κ ‖y - z‖²) / (1 + ‖y - z‖²)` (`κ ≥ 0`).
- **Back-action:** accessibility-gated nonlinear electrostatic compaction response
  `F(φ, x_i) = α_c φ + β_c * (1 + 1 / (1 + exp(-x_i))) * φ²` (`α_c ≥ 0, β_c > 0`, nonconstant
  gain in `x_i`) evaluated at each locus's spatial position. -/
noncomputable def chromosomeLoop {n d : ℕ} {τ : ℝ} {a b : Fin d → ℝ}
    (backboneW : ℝ) (loopW : Fin n → Fin n → ℝ)
    (delays : Fin n → Fin n → DelayWindow τ)
    (emb : SpatialEmbedding n (SpatialPatch d a b))
    (κ : ℝ) (intrinsic : Fin n → ℝ) (α_c β_c : ℝ) :
    EmbeddedFieldLoop n τ (SpatialPatch d a b) where
  graph := polymerLoopGraph n backboneW loopW delays
  emb := emb
  kernel := screenedElectrostaticKernel d a b κ
  intrinsicDrive := intrinsic
  unitSource := fun x => 1 / (1 + Real.exp (-x))
  edgeSource := fun x _ => 1 / (1 + Real.exp (-x))
  directCoupling := fun x_i x_j => x_j - x_i
  backAction := fun φ x_i => α_c * φ + β_c * (1 + 1 / (1 + Real.exp (-x_i))) * φ ^ 2

theorem chromosomeLoop_admissible {n d : ℕ} (hn : 3 ≤ n) (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ)
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {backboneW : ℝ} (hbw : 0 ≤ backboneW)
    {loopW : Fin n → Fin n → ℝ} (hlw : ∀ u v, 0 ≤ loopW u v)
    (delays : Fin n → Fin n → DelayWindow τ)
    (emb : SpatialEmbedding n (SpatialPatch d a b)) {κ : ℝ} (hκ : 0 ≤ κ)
    (intrinsic : Fin n → ℝ) {α_c β_c : ℝ} (hα : 0 ≤ α_c) (hβ : 0 < β_c) :
    AdmissibleLoop (chromosomeLoop backboneW loopW delays emb κ intrinsic α_c β_c) := by
  have : Infinite (SpatialPatch d a b) := infinite_spatialPatch hd hab
  obtain ⟨p, q, hpq⟩ := exists_pair_ne (SpatialPatch d a b)
  have hsig_lt : (1 : ℝ) / (1 + Real.exp (-0)) < 1 / (1 + Real.exp (-1)) := by
    have hlt : Real.exp (-1) < Real.exp (-0) := Real.exp_lt_exp.mpr (by norm_num)
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  exact
    { hn := hn, hτ := hτ, hW_nn := polymerLoopGraph_weight_nonneg delays hbw hlw
      hG_pos := fun y z => screenedElectrostaticKernel_pos κ y z
      hG_symm := fun y z => screenedElectrostaticKernel_symm κ y z
      hG_diag := fun y z => screenedElectrostaticKernel_diag κ y z
      hG_sep := ⟨p, q, screenedElectrostaticKernel_lt_diag hκ hpq⟩
      hpre := rfl
      hs_nn := fun x => by
        change 0 ≤ 1 / (1 + Real.exp (-x))
        positivity
      hs_nontriv := ⟨0, 1, hsig_lt⟩
      hF_quad := ⟨fun _ => α_c, fun x_i => β_c * (1 + 1 / (1 + Real.exp (-x_i))), rfl,
        fun _ => hα,
        fun x_i => mul_pos hβ (by positivity),
        ⟨0, 1, ne_of_lt (mul_lt_mul_of_pos_left (by linarith) hβ)⟩⟩ }

/-- **Chromosome inherits every abstract theorem (full T1–T6) by a one-line application.** -/
theorem chromosomeLoop_all_theorems {n d : ℕ} (hn : 3 ≤ n) (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ)
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {backboneW : ℝ} (hbw : 0 ≤ backboneW)
    {loopW : Fin n → Fin n → ℝ} (hlw : ∀ u v, 0 ≤ loopW u v)
    (delays : Fin n → Fin n → DelayWindow τ)
    (emb : SpatialEmbedding n (SpatialPatch d a b)) {κ : ℝ} (hκ : 0 ≤ κ)
    (intrinsic : Fin n → ℝ) {α_c β_c : ℝ} (hα : 0 ≤ α_c) (hβ : 0 < β_c) :
    AllLoopTheorems (chromosomeLoop backboneW loopW delays emb κ intrinsic α_c β_c) :=
  haveI : CompactSpace (SpatialPatch d a b) := compactSpace_spatialPatch a b
  haveI : Infinite (SpatialPatch d a b) := infinite_spatialPatch hd hab
  (chromosomeLoop backboneW loopW delays emb κ intrinsic α_c β_c).all_theorems
    (chromosomeLoop_admissible hn hd hτ hab hbw hlw delays emb hκ intrinsic hα hβ)

/-- **Instance 3 — Vesicle Array (`vesicleArrayLoop`):**
*Modelling premises (mathematical model, not an empirical claim about biological vesicles):*
- **Units:** `n` vesicles (`3 ≤ n`) with scalar priming/fusion-readiness state `θ_i`.
- **Generator graph:** inter-vesicle tether network `g : WiringGraph n τ` with nonnegative tether
  couplings and continuum mechanical/diffusive delays in `[-τ, 0]`.
- **Field:** continuous local Ca²⁺ / membrane-potential field `φ ∈ C(SpatialPatch d a b, ℝ)`
  sourced linearly by saturating vesicle release activity `s(v) = v² / (1 + v²)` through the
  regularized spread kernel `calciumSpreadKernel d a b lam hlam (y, z) = 1 / (1 + lam ‖y - z‖²)`.
- **Back-action:** priming-gated cooperative nonlinear fusion back-action
  `F(φ, v_i) = α_v φ + β_v * (1 + v_i² / (1 + v_i²)) * φ²` (`α_v ≥ 0, β_v > 0`, nonconstant
  gain in `v_i`) read at each vesicle's spatial location. -/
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
  backAction := fun φ v_i => α_v * φ + β_v * (1 + v_i ^ 2 / (1 + v_i ^ 2)) * φ ^ 2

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
      hG_symm := fun y z => calciumSpreadKernel_symm hlam y z
      hG_diag := fun y z => calciumSpreadKernel_diag hlam y z
      hG_sep := ⟨p, q, calciumSpreadKernel_lt_diag hlam hpq⟩
      hpre := rfl
      hs_nn := fun x => by
        change 0 ≤ x ^ 2 / (1 + x ^ 2)
        positivity
      hs_nontriv := ⟨0, 1, by
        change (0 : ℝ) ^ 2 / (1 + 0 ^ 2) < 1 ^ 2 / (1 + 1 ^ 2)
        norm_num⟩
      hF_quad := ⟨fun _ => α_v, fun v_i => β_v * (1 + v_i ^ 2 / (1 + v_i ^ 2)), rfl,
        fun _ => hα,
        fun v_i => mul_pos hβ (by positivity),
        ⟨0, 1, ne_of_lt (mul_lt_mul_of_pos_left (by norm_num) hβ)⟩⟩ }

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

/-- **Instance 4 — Scalar Vortex-Field Toy Model (`turbulenceLoop`):**
*Modelling premises (scalar quadratic toy loop model — NOT vector Biot–Savart, NOT positional
advection of vortex cores, and NOT Navier–Stokes or Euler PDEs):*
- **Units:** `n` discrete units (`3 ≤ n`) carrying scalar amplitudes `ω_i`.
- **Generator graph:** directed interaction graph `g : WiringGraph n τ` with nonnegative weights
  and continuum delays in `[-τ, 0]`, with linear difference coupling `ω_j - ω_i`.
- **Field:** scalar continuous field `u ∈ C(SpatialPatch d a b, ℝ)` sourced linearly by
  `s(ω) = ω²` through the scalar regularized inverse-square kernel
  `regularizedInvSqKernel d a b δ hδ (y, z) = 1 / (δ² + ‖y - z‖²)` (`δ > 0`).
- **Back-action:** scalar state-dependent quadratic feedback
  `F(u, ω_i) = α_t u + β_t * (1 + ω_i²) * u²` (`α_t ≥ 0, β_t > 0`, nonconstant gain in `ω_i`)
  evaluated at each unit's fixed spatial coordinate `emb.unitPos i`. -/
noncomputable def turbulenceLoop {n d : ℕ} {τ : ℝ} {a b : Fin d → ℝ}
    (g : WiringGraph n τ) (emb : SpatialEmbedding n (SpatialPatch d a b))
    (δ : ℝ) (hδ : 0 < δ) (forcing : Fin n → ℝ) (α_t β_t : ℝ) :
    EmbeddedFieldLoop n τ (SpatialPatch d a b) where
  graph := g
  emb := emb
  kernel := regularizedInvSqKernel d a b δ hδ
  intrinsicDrive := forcing
  unitSource := fun ω => ω ^ 2
  edgeSource := fun ω _ => ω ^ 2
  directCoupling := fun ω_i ω_j => ω_j - ω_i
  backAction := fun u ω_i => α_t * u + β_t * (1 + ω_i ^ 2) * u ^ 2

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
      hG_pos := fun y z => regularizedInvSqKernel_pos hδ y z
      hG_symm := fun y z => regularizedInvSqKernel_symm hδ y z
      hG_diag := fun y z => regularizedInvSqKernel_diag hδ y z
      hG_sep := ⟨p, q, regularizedInvSqKernel_lt_diag hδ hpq⟩
      hpre := rfl
      hs_nn := fun x => sq_nonneg _
      hs_nontriv := ⟨0, 1, by
        change (0 : ℝ) ^ 2 < 1 ^ 2
        norm_num⟩
      hF_quad := ⟨fun _ => α_t, fun ω_i => β_t * (1 + ω_i ^ 2), rfl,
        fun _ => hα,
        fun ω_i => mul_pos hβ (by positivity),
        ⟨0, 1, ne_of_lt (mul_lt_mul_of_pos_left (by norm_num) hβ)⟩⟩ }

/-- **Scalar vortex-field toy model inherits every abstract theorem (full T1–T6) in one line.** -/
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

/-- **Preservation of third-order mixed difference (`mixedThirdDiff`):**
`SameShape` transports every genuine three-body third-order mixed finite difference of the
closed-loop drive exact up to `f.scale`. -/
theorem SameShape.preserves_mixedThirdDiff {n₁ n₂ : ℕ} {τ₁ τ₂ : ℝ}
    {K₁ K₂ : Type*} [TopologicalSpace K₁] [TopologicalSpace K₂]
    {L₁ : EmbeddedFieldLoop n₁ τ₁ K₁} {L₂ : EmbeddedFieldLoop n₂ τ₂ K₂}
    (f : SameShape L₁ L₂) (i j k : Fin n₁) (c c' a a' b b' : ℝ) (θ₀ : Fin n₁ → ℝ) :
    FieldOscillators.mixedThirdDiff (f.unitMap i) (f.unitMap j) (f.unitMap k)
        c c' a a' b b' (liftState f.unitMap f.bgState θ₀) (L₂.drive (f.unitMap i)) =
      f.scale * FieldOscillators.mixedThirdDiff i j k c c' a a' b b' θ₀ (L₁.drive i) := by
  unfold FieldOscillators.mixedThirdDiff
  rw [← liftState_update f.unitMap_inj, ← liftState_update f.unitMap_inj,
    f.preserves_mixedSecondDiff, f.preserves_mixedSecondDiff]
  ring

/-- **Preservation of non-star-pairwiseness (`¬ IsStarPairwiseDrive`):**
If `L₁.drive i` is not star-pairwise, then `L₂.drive (f.unitMap i)` is not star-pairwise
either. -/
theorem SameShape.preserves_not_isStarPairwiseDrive {n₁ n₂ : ℕ} {τ₁ τ₂ : ℝ}
    {K₁ K₂ : Type*} [TopologicalSpace K₁] [TopologicalSpace K₂]
    {L₁ : EmbeddedFieldLoop n₁ τ₁ K₁} {L₂ : EmbeddedFieldLoop n₂ τ₂ K₂}
    (f : SameShape L₁ L₂) {i : Fin n₁} (hnp : ¬ IsStarPairwiseDrive i (L₁.drive i)) :
    ¬ IsStarPairwiseDrive (f.unitMap i) (L₂.drive (f.unitMap i)) := by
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

/-- **Preservation of genuine three-body (non-all-pairs) drives:**
If `L₁.drive i` is not all-pairs pairwise (`¬ IsAllPairsDrive`), then `L₂.drive (f.unitMap i)`
is not all-pairs pairwise either. -/
theorem SameShape.preserves_not_isAllPairsDrive {n₁ n₂ : ℕ} {τ₁ τ₂ : ℝ}
    {K₁ K₂ : Type*} [TopologicalSpace K₁] [TopologicalSpace K₂]
    {L₁ : EmbeddedFieldLoop n₁ τ₁ K₁} {L₂ : EmbeddedFieldLoop n₂ τ₂ K₂}
    (f : SameShape L₁ L₂) {i : Fin n₁} (hnp : ¬ IsAllPairsDrive (L₁.drive i)) :
    ¬ IsAllPairsDrive (L₂.drive (f.unitMap i)) := by
  classical
  intro hpair2
  apply hnp
  rcases hpair2 with ⟨g₂, hg₂⟩
  let S : Finset (Fin n₂) := Finset.univ.image f.unitMap
  let leftBg : Fin n₁ → ℝ → ℝ := fun p₁ x =>
    ∑ q₂ ∈ Finset.univ \ S, g₂ (f.unitMap p₁) q₂ x (f.bgState q₂)
  let rightBg : Fin n₁ → ℝ → ℝ := fun q₁ y =>
    ∑ p₂ ∈ Finset.univ \ S, g₂ p₂ (f.unitMap q₁) (f.bgState p₂) y
  let bothBg : ℝ :=
    ∑ p₂ ∈ Finset.univ \ S, ∑ q₂ ∈ Finset.univ \ S, g₂ p₂ q₂ (f.bgState p₂) (f.bgState q₂)
  refine ⟨fun p₁ q₁ x y =>
      (1 / f.scale) * (g₂ (f.unitMap p₁) (f.unitMap q₁) x y +
        (if p₁ = q₁ then leftBg p₁ x + rightBg q₁ y else 0) +
        (if p₁ = i ∧ q₁ = i then bothBg else 0)),
    fun θ₁ => ?_⟩
  have hdrv := f.comm_drive i θ₁
  rw [hg₂ (liftState f.unitMap f.bgState θ₁)] at hdrv
  have hnot_mem : ∀ {m₂ : Fin n₂}, m₂ ∈ Finset.univ \ S → ¬ ∃ m₁ : Fin n₁, f.unitMap m₁ = m₂ := by
    intro m₂ hm₂
    rintro ⟨m₁, rfl⟩
    exact (Finset.mem_sdiff.mp hm₂).2 (Finset.mem_image_of_mem f.unitMap (Finset.mem_univ m₁))
  have hsplit :
      (∑ p₂ : Fin n₂, ∑ q₂ : Fin n₂,
          g₂ p₂ q₂ (liftState f.unitMap f.bgState θ₁ p₂) (liftState f.unitMap f.bgState θ₁ q₂)) =
        (∑ p₁ : Fin n₁, ∑ q₁ : Fin n₁, g₂ (f.unitMap p₁) (f.unitMap q₁) (θ₁ p₁) (θ₁ q₁)) +
        (∑ p₁ : Fin n₁, leftBg p₁ (θ₁ p₁)) +
        (∑ q₁ : Fin n₁, rightBg q₁ (θ₁ q₁)) +
        bothBg := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S)]
    have hA :
        (∑ p₂ ∈ S, ∑ q₂ : Fin n₂,
            g₂ p₂ q₂ (liftState f.unitMap f.bgState θ₁ p₂) (liftState f.unitMap f.bgState θ₁ q₂)) =
          (∑ p₁ : Fin n₁, ∑ q₁ : Fin n₁, g₂ (f.unitMap p₁) (f.unitMap q₁) (θ₁ p₁) (θ₁ q₁)) +
          (∑ p₁ : Fin n₁, leftBg p₁ (θ₁ p₁)) := by
      rw [Finset.sum_image (fun a _ b _ h => f.unitMap_inj h), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
      congr 1
      · rw [Finset.sum_image (fun a _ b _ h => f.unitMap_inj h)]
        refine Finset.sum_congr rfl fun q₁ _ => ?_
        rw [liftState_apply_unitMap f.unitMap_inj, liftState_apply_unitMap f.unitMap_inj]
      · refine Finset.sum_congr rfl fun q₂ hq₂ => ?_
        rw [liftState_apply_unitMap f.unitMap_inj, liftState_apply_not_mem _ _ _ (hnot_mem hq₂)]
    have hB :
        (∑ p₂ ∈ Finset.univ \ S, ∑ q₂ : Fin n₂,
            g₂ p₂ q₂ (liftState f.unitMap f.bgState θ₁ p₂) (liftState f.unitMap f.bgState θ₁ q₂)) =
          (∑ q₁ : Fin n₁, rightBg q₁ (θ₁ q₁)) + bothBg := by
      have hB' :
          (∑ p₂ ∈ Finset.univ \ S, ∑ q₂ : Fin n₂,
              g₂ p₂ q₂ (liftState f.unitMap f.bgState θ₁ p₂) (liftState f.unitMap f.bgState θ₁ q₂)) =
            (∑ p₂ ∈ Finset.univ \ S, ∑ q₁ : Fin n₁, g₂ p₂ (f.unitMap q₁) (f.bgState p₂) (θ₁ q₁)) +
            bothBg := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
        rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
        congr 1
        · rw [Finset.sum_image (fun a _ b _ h => f.unitMap_inj h)]
          refine Finset.sum_congr rfl fun q₁ _ => ?_
          rw [liftState_apply_not_mem _ _ _ (hnot_mem hp₂), liftState_apply_unitMap f.unitMap_inj]
        · refine Finset.sum_congr rfl fun q₂ hq₂ => ?_
          rw [liftState_apply_not_mem _ _ _ (hnot_mem hp₂),
            liftState_apply_not_mem _ _ _ (hnot_mem hq₂)]
      rw [hB', Finset.sum_comm]
    rw [hA, hB]
    ring
  rw [hsplit] at hdrv
  have hdiag :
      (∑ p₁ : Fin n₁, ∑ q₁ : Fin n₁, if p₁ = q₁ then leftBg p₁ (θ₁ p₁) + rightBg q₁ (θ₁ q₁) else 0) =
        (∑ p₁ : Fin n₁, leftBg p₁ (θ₁ p₁)) + (∑ q₁ : Fin n₁, rightBg q₁ (θ₁ q₁)) := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_add_distrib]
  have hboth :
      (∑ p₁ : Fin n₁, ∑ q₁ : Fin n₁, if p₁ = i ∧ q₁ = i then bothBg else 0) = bothBg := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro p₁ _ hp₁
      refine Finset.sum_eq_zero fun q₁ _ => ?_
      simp [hp₁]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsum_eq :
      (∑ p₁ : Fin n₁, ∑ q₁ : Fin n₁,
        (1 / f.scale) * (g₂ (f.unitMap p₁) (f.unitMap q₁) (θ₁ p₁) (θ₁ q₁) +
          (if p₁ = q₁ then leftBg p₁ (θ₁ p₁) + rightBg q₁ (θ₁ q₁) else 0) +
          (if p₁ = i ∧ q₁ = i then bothBg else 0))) =
      (1 / f.scale) *
        ((∑ p₁ : Fin n₁, ∑ q₁ : Fin n₁, g₂ (f.unitMap p₁) (f.unitMap q₁) (θ₁ p₁) (θ₁ q₁)) +
          (∑ p₁ : Fin n₁, leftBg p₁ (θ₁ p₁)) +
          (∑ q₁ : Fin n₁, rightBg q₁ (θ₁ q₁)) +
          bothBg) := by
    have hpull : ∀ p₁ : Fin n₁,
        (∑ q₁ : Fin n₁,
          (1 / f.scale) * (g₂ (f.unitMap p₁) (f.unitMap q₁) (θ₁ p₁) (θ₁ q₁) +
            (if p₁ = q₁ then leftBg p₁ (θ₁ p₁) + rightBg q₁ (θ₁ q₁) else 0) +
            (if p₁ = i ∧ q₁ = i then bothBg else 0))) =
        (1 / f.scale) * ∑ q₁ : Fin n₁,
          (g₂ (f.unitMap p₁) (f.unitMap q₁) (θ₁ p₁) (θ₁ q₁) +
            (if p₁ = q₁ then leftBg p₁ (θ₁ p₁) + rightBg q₁ (θ₁ q₁) else 0) +
            (if p₁ = i ∧ q₁ = i then bothBg else 0)) := fun p₁ => (Finset.mul_sum ..).symm
    simp_rw [hpull, ← Finset.mul_sum, Finset.sum_add_distrib]
    rw [hdiag, hboth]
    ring
  rw [hsum_eq, hdrv]
  have hs : f.scale ≠ 0 := f.scale_ne_zero
  field_simp

/-- **Standalone algebraic compatibility with `Unification.Clocks.triangle`:**
Because `f.unitMap` is injective and `f.edgeMap` is induced on pairs, `f` preserves closed
directed triangles and pulls back `phaseRatio` triangle products. -/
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
preserves third-order mixed differences (`mixedThirdDiff`), genuine three-body non-pairwiseness
(`¬ IsAllPairsDrive`), mixed second differences (`mixedSecondDiff`), and non-star-pairwiseness
(`¬ IsStarPairwiseDrive`). -/
theorem SameShape.preserves_three_way_relations {n₁ n₂ : ℕ} {τ₁ τ₂ : ℝ}
    {K₁ K₂ : Type*} [TopologicalSpace K₁] [TopologicalSpace K₂]
    {L₁ : EmbeddedFieldLoop n₁ τ₁ K₁} {L₂ : EmbeddedFieldLoop n₂ τ₂ K₂}
    (f : SameShape L₁ L₂) :
    (∀ i j k c c' a a' b b' θ₀,
      FieldOscillators.mixedThirdDiff (f.unitMap i) (f.unitMap j) (f.unitMap k)
          c c' a a' b b' (liftState f.unitMap f.bgState θ₀) (L₂.drive (f.unitMap i)) =
        f.scale * FieldOscillators.mixedThirdDiff i j k c c' a a' b b' θ₀ (L₁.drive i)) ∧
    (∀ i, ¬ IsAllPairsDrive (L₁.drive i) →
      ¬ IsAllPairsDrive (L₂.drive (f.unitMap i))) ∧
    (∀ i j k a a' b b' θ₀,
      FieldOscillators.mixedSecondDiff (f.unitMap j) (f.unitMap k) a a' b b'
          (liftState f.unitMap f.bgState θ₀) (L₂.drive (f.unitMap i)) =
        f.scale * FieldOscillators.mixedSecondDiff j k a a' b b' θ₀ (L₁.drive i)) ∧
    (∀ i, ¬ IsStarPairwiseDrive i (L₁.drive i) →
      ¬ IsStarPairwiseDrive (f.unitMap i) (L₂.drive (f.unitMap i))) :=
  ⟨f.preserves_mixedThirdDiff,
   fun _ h => f.preserves_not_isAllPairsDrive h,
   f.preserves_mixedSecondDiff,
   fun _ h => f.preserves_not_isStarPairwiseDrive h⟩

/-! ## Section 5: Loop-Derived Three-Hop Trace — `T_n` Under Independent Matrix-Unit Spanning vs. `D_n` on Diagonal/Causal Families -/

private theorem hasDerivAt_comp_fun {f g : ℝ → ℝ} {x f' g' : ℝ}
    (hg : HasDerivAt g g' (f x)) (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => g (f t)) (g' * f') x :=
  hg.comp x hf

/-- Exact partial-derivative Jacobian of an `EmbeddedFieldLoop`'s instantaneous closed-loop drive:
`J i j = ∂(L.drive i) / ∂(θ_j)` evaluated at base state `θ₀`. -/
def IsDriveJacobian {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (L : EmbeddedFieldLoop n τ K) (θ₀ : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, HasDerivAt (fun x => L.drive i (Function.update θ₀ j x)) (J i j) (θ₀ j)

/-- **Analytic derivation of the off-diagonal one-hop Jacobian of `EmbeddedFieldLoop`:**
For any presynaptic loop `L` (`edgeSource x _ = unitSource x`), base state `θ₀`, and distinct
units `j ≠ i`, the partial derivative `∂(L.drive i)/∂θ_j` at `θ₀` equals the sum of the direct
graph coupling derivative `L.graph.weight j i * c' i j` and the field-mediated one-hop coupling
`fPhi i * L.effWeight i j * s' j`. -/
theorem EmbeddedFieldLoop.hasDerivAt_drive_offDiag {n : ℕ} {τ : ℝ}
    {K : Type*} [TopologicalSpace K] (L : EmbeddedFieldLoop n τ K)
    (hpre : L.edgeSource = fun x _ => L.unitSource x) (θ₀ : Fin n → ℝ)
    {i j : Fin n} (hji : j ≠ i) {s'_j c'_ij fPhi_i : ℝ}
    (hs' : HasDerivAt L.unitSource s'_j (θ₀ j))
    (hc' : HasDerivAt (fun x => L.directCoupling (θ₀ i) x) c'_ij (θ₀ j))
    (hF' : HasDerivAt (fun φ => L.backAction φ (θ₀ i)) fPhi_i (L.field θ₀ (L.emb.unitPos i))) :
    HasDerivAt (fun x => L.drive i (Function.update θ₀ j x))
      (L.graph.weight j i * c'_ij + fPhi_i * (L.effWeight i j * s'_j)) (θ₀ j) := by
  have hij : i ≠ j := hji.symm
  -- Direct graph-only drive derivative w.r.t. θ_j (only term m = j depends on x).
  have hgo : HasDerivAt (fun x => L.graphOnlyDrive i (Function.update θ₀ j x))
      (L.graph.weight j i * c'_ij) (θ₀ j) := by
    have hfun : (fun x => L.graphOnlyDrive i (Function.update θ₀ j x)) =
        fun x => L.intrinsicDrive i +
          ∑ m : Fin n, if m = j then L.graph.weight j i * L.directCoupling (θ₀ i) x
            else L.graph.weight m i * L.directCoupling (θ₀ i) (θ₀ m) := by
      funext x
      unfold EmbeddedFieldLoop.graphOnlyDrive
      rw [Function.update_of_ne hij]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hmj : m = j
      · subst hmj; simp
      · simp [hmj]
    rw [hfun]
    have hsum : HasDerivAt
        (fun x => ∑ m : Fin n, if m = j then L.graph.weight j i * L.directCoupling (θ₀ i) x
          else L.graph.weight m i * L.directCoupling (θ₀ i) (θ₀ m))
        (∑ m : Fin n, if m = j then L.graph.weight j i * c'_ij else 0) (θ₀ j) := by
      refine HasDerivAt.fun_sum fun m _ => ?_
      by_cases hmj : m = j
      · subst hmj
        simpa using hc'.const_mul (L.graph.weight m i)
      · simpa [hmj] using hasDerivAt_const (θ₀ j)
          (L.graph.weight m i * L.directCoupling (θ₀ i) (θ₀ m))
    have hsum_val : (∑ m : Fin n, if m = j then L.graph.weight j i * c'_ij else 0) =
        L.graph.weight j i * c'_ij := by
      simp [Finset.sum_ite_eq']
    rw [hsum_val] at hsum
    exact hsum.const_add (L.intrinsicDrive i)
  -- Field derivative at unit i's spatial position w.r.t. θ_j.
  have hfield : HasDerivAt (fun x => L.field (Function.update θ₀ j x) (L.emb.unitPos i))
      (L.effWeight i j * s'_j) (θ₀ j) := by
    have hfun : (fun x => L.field (Function.update θ₀ j x) (L.emb.unitPos i)) =
        fun x => ∑ m : Fin n, if m = j then L.effWeight i j * L.unitSource x
          else L.effWeight i m * L.unitSource (θ₀ m) := by
      funext x
      rw [L.field_at_unit_eq_sum_effWeight hpre i (Function.update θ₀ j x)]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hmj : m = j
      · subst hmj; simp
      · simp [hmj]
    rw [hfun]
    have hsum : HasDerivAt
        (fun x => ∑ m : Fin n, if m = j then L.effWeight i j * L.unitSource x
          else L.effWeight i m * L.unitSource (θ₀ m))
        (∑ m : Fin n, if m = j then L.effWeight i j * s'_j else 0) (θ₀ j) := by
      refine HasDerivAt.fun_sum fun m _ => ?_
      by_cases hmj : m = j
      · subst hmj
        simpa using hs'.const_mul (L.effWeight i m)
      · simpa [hmj] using hasDerivAt_const (θ₀ j) (L.effWeight i m * L.unitSource (θ₀ m))
    have hsum_val : (∑ m : Fin n, if m = j then L.effWeight i j * s'_j else 0) =
        L.effWeight i j * s'_j := by
      simp [Finset.sum_ite_eq']
    rw [hsum_val] at hsum
    exact hsum
  -- Compose back-action with the field and add to graphOnlyDrive.
  let φFun : ℝ → ℝ := fun x => L.field (Function.update θ₀ j x) (L.emb.unitPos i)
  have hfield_at : φFun (θ₀ j) = L.field θ₀ (L.emb.unitPos i) := by simp [φFun]
  have hback : HasDerivAt (fun x => L.backAction (φFun x) (θ₀ i))
      (fPhi_i * (L.effWeight i j * s'_j)) (θ₀ j) := by
    rw [← hfield_at] at hF'
    exact hasDerivAt_comp_fun hF' hfield
  have hdrive_eq : (fun x => L.drive i (Function.update θ₀ j x)) =
      fun x => L.graphOnlyDrive i (Function.update θ₀ j x) +
        L.backAction (φFun x) (θ₀ i) := by
    funext x
    unfold EmbeddedFieldLoop.drive
    rw [Function.update_of_ne hij]
  rw [hdrive_eq]
  exact HasDerivAt.fun_add hgo hback

/-- **Full one-hop drive Jacobian of `EmbeddedFieldLoop`:**
Combining off-diagonal partial derivatives (`hasDerivAt_drive_offDiag`) with diagonal self-drive
derivatives yields an explicit matrix `J` satisfying `IsDriveJacobian L θ₀ J`. -/
theorem EmbeddedFieldLoop.hasDriveJacobian {n : ℕ} {τ : ℝ}
    {K : Type*} [TopologicalSpace K] (L : EmbeddedFieldLoop n τ K)
    (hpre : L.edgeSource = fun x _ => L.unitSource x) (θ₀ : Fin n → ℝ)
    (s' fPhi diagD : Fin n → ℝ) (c' : Fin n → Fin n → ℝ)
    (hs' : ∀ j : Fin n, HasDerivAt L.unitSource (s' j) (θ₀ j))
    (hc' : ∀ i j : Fin n, j ≠ i → HasDerivAt (fun x => L.directCoupling (θ₀ i) x) (c' i j) (θ₀ j))
    (hF' : ∀ i : Fin n, HasDerivAt (fun φ => L.backAction φ (θ₀ i)) (fPhi i)
      (L.field θ₀ (L.emb.unitPos i)))
    (hdiag : ∀ i : Fin n, HasDerivAt (fun x => L.drive i (Function.update θ₀ i x))
      (diagD i) (θ₀ i)) :
    IsDriveJacobian L θ₀
      (Matrix.of fun i j =>
        if j = i then diagD i else L.graph.weight j i * c' i j + fPhi i * (L.effWeight i j * s' j)) := by
  intro i j
  dsimp only [Matrix.of_apply]
  by_cases hji : j = i
  · subst hji
    simpa using hdiag j
  · simp only [hji, ↓reduceIte]
    exact L.hasDerivAt_drive_offDiag hpre θ₀ hji (hs' j) (hc' i j hji) (hF' i)

/-- **Set of loop-derived one-hop mode matrices (`loopFamilyHopSet`):**
Given a family `ℱ` of `EmbeddedFieldLoop`s on `n` units and linear mode encoder/decoder matrices
`Q : Matrix (Fin n) (Fin m) ℝ`, `P : Matrix (Fin m) (Fin n) ℝ`, this is the set of all `m × m`
projected one-hop matrices `P * J * Q` where `J` is the exact drive Jacobian `IsDriveJacobian L θ₀ J`
of some loop `L ∈ ℱ` at some base state `θ₀`. -/
def loopFamilyHopSet {n m : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (ℱ : Set (EmbeddedFieldLoop n τ K))
    (P : Matrix (Fin m) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin m) ℝ) :
    Set (Matrix (Fin m) (Fin m) ℝ) :=
  { M | ∃ (L : EmbeddedFieldLoop n τ K) (θ₀ : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ),
      L ∈ ℱ ∧ IsDriveJacobian L θ₀ J ∧ M = P * J * Q }

/-- Standard matrix unit `E_{i, j} : Matrix (Fin n) (Fin n) ℝ`. -/
def matUnit (n : ℕ) (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c => if r = i ∧ c = j then 1 else 0

/-- Every `n × n` matrix decomposes uniquely in the standard matrix-unit basis. -/
theorem matrix_eq_sum_matUnit (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    M = ∑ i : Fin n, ∑ j : Fin n, M i j • matUnit n i j := by
  ext r c
  rw [Matrix.sum_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matUnit, Matrix.of_apply]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single c]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro hc; exact absurd (Finset.mem_univ c) hc
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ => by simp [hi.symm]
  · intro hr; exact absurd (Finset.mem_univ r) hr

/-- A set `ℋ` of `m × m` matrices spans every standard matrix unit `E_{i, j}`. -/
def SpansAllMatrixUnits (m : ℕ) (ℋ : Set (Matrix (Fin m) (Fin m) ℝ)) : Prop :=
  ∀ i j : Fin m, matUnit m i j ∈ Submodule.span ℝ ℋ

theorem spansAllMatrixUnits_iff_span_eq_top (m : ℕ) (ℋ : Set (Matrix (Fin m) (Fin m) ℝ)) :
    SpansAllMatrixUnits m ℋ ↔ Submodule.span ℝ ℋ = ⊤ := by
  constructor
  · intro h
    rw [eq_top_iff]
    intro M _
    rw [matrix_eq_sum_matUnit m M]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (h i j)
  · intro h i j
    rw [h]
    trivial

/-- **Explicit independent matrix-unit spanning hypothesis (`HopsIndependentlySpanMatrixUnits`):**
Three hop families `ℋ₁, ℋ₂, ℋ₃` each span every standard matrix unit `matUnit m i j`
(`i, j : Fin m`), so `Submodule.span ℝ ℋ_r = ⊤` for `r = 1, 2, 3`.
Separate from the **unconditional** contraction identity `threeHopTrace_eq_matMulTensor_contraction`
(which holds for every matrix triple `(X, Y, Z)`), this hypothesis is what supplies **span
membership** of every matrix unit `matUnit m i j` in each hop span (used in
`loop_threeHop_realizes_matMulTensor`). Without it (e.g. on diagonal or causal families, where
`causal_family_not_spansAllMatrixUnits` fails for `m ≥ 2`), the restricted hop spans do not contain
all matrix units and `threeHopTrace` on those families collapses to `diagTensor m` (`D_m`). -/
def HopsIndependentlySpanMatrixUnits (m : ℕ)
    (ℋ₁ ℋ₂ ℋ₃ : Set (Matrix (Fin m) (Fin m) ℝ)) : Prop :=
  SpansAllMatrixUnits m ℋ₁ ∧ SpansAllMatrixUnits m ℋ₂ ∧ SpansAllMatrixUnits m ℋ₃

/-- **Non-vacuity witness (`exists_loopFamily_spansAllMatrixUnits`):**
For any `n : ℕ`, `0 < τ`, and nonempty topological space `K`, there exists a single family
`ℱ : Set (EmbeddedFieldLoop n τ K)` whose exact drive-Jacobian hop set `loopFamilyHopSet ℱ 1 1`
contains every `n × n` matrix and therefore satisfies `SpansAllMatrixUnits n`.
*Scope:* The constructed witness `loopOfMat` sets `kernel = 0` and `backAction = 0` (with arbitrary
real graph weights), so it lies **outside** `AdmissibleLoop`. Consequently, this theorem does not
establish spanning for any `AdmissibleLoop` family: every admissible loop, including the four
concrete instances (`brainLoop`, `chromosomeLoop`, `vesicleArrayLoop`, `turbulenceLoop`), still
needs `HopsIndependentlySpanMatrixUnits` as an explicit hypothesis. -/
theorem exists_loopFamily_spansAllMatrixUnits {n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {K : Type*} [TopologicalSpace K] [Nonempty K] :
    ∃ ℱ : Set (EmbeddedFieldLoop n τ K),
      (∀ M : Matrix (Fin n) (Fin n) ℝ, M ∈ loopFamilyHopSet ℱ 1 1) ∧
      SpansAllMatrixUnits n (loopFamilyHopSet ℱ 1 1) := by
  obtain ⟨p⟩ := (inferInstance : Nonempty K)
  let d0 : DelayWindow τ := ⟨0, Set.right_mem_Icc.mpr (by linarith)⟩
  let loopOfMat : Matrix (Fin n) (Fin n) ℝ → EmbeddedFieldLoop n τ K := fun M =>
    { graph := { weight := fun j i => M i j, delay := fun _ _ => d0 }
      emb := ⟨fun _ => p, fun _ _ => p⟩
      kernel := ContinuousMap.const (K × K) 0
      intrinsicDrive := fun _ => 0
      unitSource := fun x => x
      edgeSource := fun x _ => x
      directCoupling := fun _ y => y
      backAction := fun _ _ => 0 }
  refine ⟨Set.range loopOfMat, ?_, ?_⟩
  · intro M
    refine ⟨loopOfMat M, fun _ => 0, M, ⟨M, rfl⟩, ?_, by simp⟩
    intro i j
    have hfun : (fun x => (loopOfMat M).drive i (Function.update (fun _ => (0 : ℝ)) j x)) =
        fun x => M i j * x := by
      funext x
      simp only [EmbeddedFieldLoop.drive, EmbeddedFieldLoop.graphOnlyDrive, loopOfMat, zero_add,
        add_zero]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [Function.update_of_ne hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hfun]
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (M i j)
  · intro i j
    exact Submodule.subset_span (by
      refine ⟨loopOfMat (matUnit n i j), fun _ => 0, matUnit n i j, ⟨matUnit n i j, rfl⟩, ?_,
        by simp⟩
      intro r c
      have hfun : (fun x => (loopOfMat (matUnit n i j)).drive r
            (Function.update (fun _ => (0 : ℝ)) c x)) =
          fun x => matUnit n i j r c * x := by
        funext x
        simp only [EmbeddedFieldLoop.drive, EmbeddedFieldLoop.graphOnlyDrive, loopOfMat, zero_add,
          add_zero]
        rw [Finset.sum_eq_single c]
        · simp
        · intro k _ hkc
          simp [Function.update_of_ne hkc]
        · intro hc; exact absurd (Finset.mem_univ c) hc
      rw [hfun]
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (matUnit n i j r c))

/-- Algebraic three-hop trace `(X * Y * Z).trace` on arbitrary `n × n` real matrices `X, Y, Z`.
As a trilinear form on all of `(Matrix (Fin n) (Fin n) ℝ)³`, it unconditionally equals the
contraction against `matMulTensor ℝ n n n` (`threeHopTrace_eq_matMulTensor_contraction`) and
evaluates to `matMulTensor ℝ n n n` entry for entry on standard matrix units
(`threeHopTrace_matUnit_eq_matMulTensor`). Separate from that unconditional matrix identity,
applying `threeHopTrace` to loop-derived hop sets `ℋ₁, ℋ₂, ℋ₃` requires the span-membership
hypothesis `HopsIndependentlySpanMatrixUnits` to place every matrix unit inside each
`Submodule.span ℝ ℋ_r` (`loop_threeHop_realizes_matMulTensor`); restricted to diagonal or causal
families, `threeHopTrace` collapses to the diagonal tensor `diagTensor n` (`D_n`). -/
def threeHopTrace (n : ℕ) (X Y Z : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (X * Y * Z).trace

/-- Factorized three-hop trace `((S₁ * R₁) * (S₂ * R₂) * (S₃ * R₃)).trace` on arbitrary matrices. -/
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

/-- Algebraic contraction identity on arbitrary `n × n` matrices:
`threeHopTrace n X Y Z = ∑ p q r, matMulTensor ℝ n n n (p, q, r) * X p.1 p.2 * Y q.1 q.2 * Z r.1 r.2`.
(This is a matrix identity on all of `(Matrix (Fin n) (Fin n) ℝ)³`; see
`loop_threeHop_realizes_matMulTensor` for the loop derivation under
`HopsIndependentlySpanMatrixUnits`, and `threeHopTrace_causal_eq_diagTensor` for the collapse
to `D_n` on diagonal and causal families.) -/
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

/-- Evaluating `threeHopTrace n` on standard matrix units recovers `matMulTensor ℝ n n n`
entry for entry. -/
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

/-- **Derived `T_m` theorem for `EmbeddedFieldLoop` families (`loop_threeHop_realizes_matMulTensor`):**
Given three families `ℱ₁, ℱ₂, ℱ₃` of `EmbeddedFieldLoop n τ K` and mode projections
`P : Matrix (Fin m) (Fin n) ℝ`, `Q : Matrix (Fin n) (Fin m) ℝ`, suppose their exact
drive-Jacobian hop sets `ℋ_r := loopFamilyHopSet ℱ_r P Q` satisfy the explicit hypothesis
`HopsIndependentlySpanMatrixUnits m ℋ₁ ℋ₂ ℋ₃`. Then:
1. Each hop span `Submodule.span ℝ ℋ_r` equals all of `Matrix (Fin m) (Fin m) ℝ`;
2. Every triple of matrix units `(E_{ij}, E_{j'k}, E_{k'i'})` lies in
   `span ℋ₁ × span ℋ₂ × span ℋ₃` and evaluates under `threeHopTrace m` to
   `matMulTensor ℝ m m m ((i, j), (j', k), (k', i'))`;
3. For all `X ∈ span ℋ₁`, `Y ∈ span ℋ₂`, `Z ∈ span ℋ₃`, `threeHopTrace m X Y Z` equals the
   contraction of `matMulTensor ℝ m m m` against `(X, Y, Z)`.
(Note that the matrix-unit evaluation and contraction identities hold unconditionally for all
matrices via `threeHopTrace_matUnit_eq_matMulTensor` and
`threeHopTrace_eq_matMulTensor_contraction`; `HopsIndependentlySpanMatrixUnits` is what supplies
span membership of every matrix unit in each `Submodule.span ℝ ℋ_r`.) -/
theorem loop_threeHop_realizes_matMulTensor {n m : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (ℱ₁ ℱ₂ ℱ₃ : Set (EmbeddedFieldLoop n τ K))
    (P : Matrix (Fin m) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin m) ℝ)
    (hspan : HopsIndependentlySpanMatrixUnits m
      (loopFamilyHopSet ℱ₁ P Q) (loopFamilyHopSet ℱ₂ P Q) (loopFamilyHopSet ℱ₃ P Q)) :
    (Submodule.span ℝ (loopFamilyHopSet ℱ₁ P Q) = ⊤ ∧
     Submodule.span ℝ (loopFamilyHopSet ℱ₂ P Q) = ⊤ ∧
     Submodule.span ℝ (loopFamilyHopSet ℱ₃ P Q) = ⊤) ∧
    (∀ i j j' k k' i' : Fin m,
      matUnit m i j ∈ Submodule.span ℝ (loopFamilyHopSet ℱ₁ P Q) ∧
      matUnit m j' k ∈ Submodule.span ℝ (loopFamilyHopSet ℱ₂ P Q) ∧
      matUnit m k' i' ∈ Submodule.span ℝ (loopFamilyHopSet ℱ₃ P Q) ∧
      threeHopTrace m (matUnit m i j) (matUnit m j' k) (matUnit m k' i') =
        matMulTensor ℝ m m m ((i, j), (j', k), (k', i'))) ∧
    (∀ X ∈ Submodule.span ℝ (loopFamilyHopSet ℱ₁ P Q),
     ∀ Y ∈ Submodule.span ℝ (loopFamilyHopSet ℱ₂ P Q),
     ∀ Z ∈ Submodule.span ℝ (loopFamilyHopSet ℱ₃ P Q),
      threeHopTrace m X Y Z =
        ∑ p : Fin m × Fin m, ∑ q : Fin m × Fin m, ∑ r : Fin m × Fin m,
          matMulTensor ℝ m m m (p, q, r) * X p.1 p.2 * Y q.1 q.2 * Z r.1 r.2) := by
  refine ⟨⟨(spansAllMatrixUnits_iff_span_eq_top m _).mp hspan.1,
      (spansAllMatrixUnits_iff_span_eq_top m _).mp hspan.2.1,
      (spansAllMatrixUnits_iff_span_eq_top m _).mp hspan.2.2⟩,
    fun i j j' k k' i' => ⟨hspan.1 i j, hspan.2.1 j' k, hspan.2.2 k' i',
      threeHopTrace_matUnit_eq_matMulTensor m i j j' k k' i'⟩,
    fun X _ Y _ Z _ => threeHopTrace_eq_matMulTensor_contraction m X Y Z⟩

/-! ### Diagonal and Causal (Lower-Triangular) Families: `D_n`, NOT `T_n` -/

/-- The diagonal (unit) coordinate 3-tensor `D_n` on `Fin n × Fin n × Fin n → ℝ`:
`diagTensor n (i, j, k) = 1` if `i = j = k`, else `0`. -/
def diagTensor (n : ℕ) : Fin n × Fin n × Fin n → ℝ :=
  fun p => if p.1 = p.2.1 ∧ p.2.1 = p.2.2 then 1 else 0

/-- A matrix `M : Matrix (Fin n) (Fin n) ℝ` is **causal in a shared time order** `π : Equiv.Perm (Fin n)`
if later modes (`π i < π j`) exert zero influence on earlier modes (`M i j = 0`).
In the identity order `π = Equiv.refl (Fin n)`, this is standard lower-triangularity. -/
def IsCausalInOrder {n : ℕ} (π : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, π i < π j → M i j = 0

/-- Standard lower-triangular matrices (`M i j = 0` for `i < j`). -/
abbrev IsLowerTriangular {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsCausalInOrder (Equiv.refl (Fin n)) M

theorem isCausalInOrder_diagonal {n : ℕ} (π : Equiv.Perm (Fin n)) (d : Fin n → ℝ) :
    IsCausalInOrder π (Matrix.diagonal d) := by
  intro i j hij
  have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
  simp [Matrix.diagonal_apply_ne d hne]

/-- **Causal (lower-triangular in a shared time order) three-hop trace collapses to `D_n`:**
If `X, Y, Z` are all causal in a shared time order `π` (`IsCausalInOrder π`), then every off-diagonal
cycle in `tr(X * Y * Z)` vanishes and `threeHopTrace n X Y Z = ∑ i, X i i * Y i i * Z i i`,
matching the diagonal tensor `diagTensor n` (`D_n`) rather than `T_n`. -/
theorem threeHopTrace_causal_eq_diagTensor {n : ℕ} (π : Equiv.Perm (Fin n))
    {X Y Z : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsCausalInOrder π X) (hY : IsCausalInOrder π Y) (hZ : IsCausalInOrder π Z) :
    threeHopTrace n X Y Z = ∑ i : Fin n, X i i * Y i i * Z i i ∧
    threeHopTrace n X Y Z =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        diagTensor n (i, j, k) * X i i * Y j j * Z k k := by
  have hsum : threeHopTrace n X Y Z = ∑ i : Fin n, X i i * Y i i * Z i i := by
    rw [threeHopTrace_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · intro k _ hki
        by_cases hlt : π i < π k
        · simp [hY i k hlt]
        · have hgt : π k < π i := lt_of_le_of_ne (not_lt.mp hlt) (fun h => hki (π.injective h))
          simp [hZ k i hgt]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro j _ hji
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hij : π i < π j
      · simp [hX i j hij]
      · have hji_lt : π j < π i := lt_of_le_of_ne (not_lt.mp hij) (fun h => hji (π.injective h))
        by_cases hjk : π j < π k
        · simp [hY j k hjk]
        · have hki : π k < π i := lt_of_le_of_lt (not_lt.mp hjk) hji_lt
          simp [hZ k i hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  refine ⟨hsum, hsum.trans ?_⟩
  symm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single i]
    · simp [diagTensor]
    · intro k _ hki; simp [diagTensor, hki.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro j _ hji
    exact Finset.sum_eq_zero fun k _ => by simp [diagTensor, hji.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Specialization of `threeHopTrace_causal_eq_diagTensor` to lower-triangular matrices. -/
theorem threeHopTrace_lowerTriangular_eq_diagTensor {n : ℕ}
    {X Y Z : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsLowerTriangular X) (hY : IsLowerTriangular Y) (hZ : IsLowerTriangular Z) :
    threeHopTrace n X Y Z = ∑ i : Fin n, X i i * Y i i * Z i i ∧
    threeHopTrace n X Y Z =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        diagTensor n (i, j, k) * X i i * Y j j * Z k k :=
  threeHopTrace_causal_eq_diagTensor (Equiv.refl (Fin n)) hX hY hZ

/-- Specialization of `threeHopTrace_causal_eq_diagTensor` to diagonal matrices:
`tr(diag(x) * diag(y) * diag(z)) = ∑ i, x i * y i * z i` (the diagonal tensor `D_n`). -/
theorem threeHopTrace_diagonal_eq_diagTensor {n : ℕ} (x y z : Fin n → ℝ) :
    threeHopTrace n (Matrix.diagonal x) (Matrix.diagonal y) (Matrix.diagonal z) =
      ∑ i : Fin n, x i * y i * z i ∧
    threeHopTrace n (Matrix.diagonal x) (Matrix.diagonal y) (Matrix.diagonal z) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        diagTensor n (i, j, k) * x i * y j * z k := by
  simpa using threeHopTrace_causal_eq_diagTensor (Equiv.refl (Fin n))
    (isCausalInOrder_diagonal (Equiv.refl (Fin n)) x)
    (isCausalInOrder_diagonal (Equiv.refl (Fin n)) y)
    (isCausalInOrder_diagonal (Equiv.refl (Fin n)) z)

/-- **Simultaneously diagonalizable hops (and powers of a single diagonalizable matrix) collapse
to `D_n`:** if `X, Y, Z` share an invertible eigenbasis `P` (`P.det ≠ 0`), then
`threeHopTrace n X Y Z = ∑ i, x i * y i * z i` (the diagonal tensor `D_n`, NOT `T_n`). -/
theorem threeHopTrace_commuting_diag_eq_diagTensor {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.det ≠ 0) (x y z : Fin n → ℝ) :
    threeHopTrace n (P * Matrix.diagonal x * P⁻¹) (P * Matrix.diagonal y * P⁻¹)
        (P * Matrix.diagonal z * P⁻¹) =
      ∑ i : Fin n, x i * y i * z i := by
  have hPi : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP)
  have hprod :
      (P * Matrix.diagonal x * P⁻¹) * (P * Matrix.diagonal y * P⁻¹) *
        (P * Matrix.diagonal z * P⁻¹) =
      P * (Matrix.diagonal x * Matrix.diagonal y * Matrix.diagonal z) * P⁻¹ := by
    calc
      (P * Matrix.diagonal x * P⁻¹) * (P * Matrix.diagonal y * P⁻¹) *
          (P * Matrix.diagonal z * P⁻¹)
        = P * Matrix.diagonal x * (P⁻¹ * P) * Matrix.diagonal y * (P⁻¹ * P) *
            Matrix.diagonal z * P⁻¹ := by simp only [Matrix.mul_assoc]
      _ = P * (Matrix.diagonal x * Matrix.diagonal y * Matrix.diagonal z) * P⁻¹ := by
            simp only [hPi, Matrix.mul_one, Matrix.mul_assoc]
  unfold threeHopTrace
  rw [hprod, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hPi, Matrix.one_mul]
  exact (threeHopTrace_diagonal_eq_diagTensor x y z).1

/-- Powers of a single diagonalizable operator `A` (`A * P = P * diagonal λ`, `P.det ≠ 0`) remain
in the simultaneously diagonalizable family and realize only `D_n`:
`threeHopTrace n (A^a) (A^b) (A^c) = ∑ i, λ i ^ a * λ i ^ b * λ i ^ c`. -/
theorem threeHopTrace_single_diag_powers_eq_diagTensor {n : ℕ}
    (A P : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (hP : P.det ≠ 0) (heig : A * P = P * Matrix.diagonal lam) (a b c : ℕ) :
    threeHopTrace n (A ^ a) (A ^ b) (A ^ c) =
      ∑ i : Fin n, lam i ^ a * lam i ^ b * lam i ^ c := by
  have hPi : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP)
  have hpow : ∀ k : ℕ, A ^ k = P * Matrix.diagonal (fun i => lam i ^ k) * P⁻¹ := by
    intro k
    have hmul : A ^ k * P = P * Matrix.diagonal (fun i => lam i ^ k) := by
      induction k with
      | zero => simp [Matrix.diagonal_one]
      | succ k ih =>
        calc
          A ^ (k + 1) * P = A * (A ^ k * P) := by rw [pow_succ', Matrix.mul_assoc]
          _ = (A * P) * Matrix.diagonal (fun i => lam i ^ k) := by rw [ih, Matrix.mul_assoc]
          _ = P * (Matrix.diagonal lam * Matrix.diagonal (fun i => lam i ^ k)) := by
                rw [heig, Matrix.mul_assoc]
          _ = P * Matrix.diagonal (fun i => lam i ^ (k + 1)) := by
                rw [Matrix.diagonal_mul_diagonal]
                congr 2; funext i; rw [pow_succ']
    calc
      A ^ k = A ^ k * (P * P⁻¹) := by rw [hPi, Matrix.mul_one]
      _ = (A ^ k * P) * P⁻¹ := by rw [Matrix.mul_assoc]
      _ = P * Matrix.diagonal (fun i => lam i ^ k) * P⁻¹ := by rw [hmul]
  rw [hpow a, hpow b, hpow c]
  exact threeHopTrace_commuting_diag_eq_diagTensor P hP _ _ _

/-- **Causal/diagonal families fail `SpansAllMatrixUnits` for every `n ≥ 2`:**
If a hop family `ℋ` consists of matrices causal in a shared time order `π` (in particular, any
lower-triangular or diagonal family), then `ℋ` cannot span all `n²` matrix units. -/
theorem causal_family_not_spansAllMatrixUnits {n : ℕ} (hn : 2 ≤ n)
    (π : Equiv.Perm (Fin n)) (ℋ : Set (Matrix (Fin n) (Fin n) ℝ))
    (hℋ : ∀ M ∈ ℋ, IsCausalInOrder π M) :
    ¬ SpansAllMatrixUnits n ℋ := by
  let S : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
    { carrier := { M | IsCausalInOrder π M }
      add_mem' := fun {A B} hA hB i j hij => by
        simp [hA i j hij, hB i j hij]
      zero_mem' := fun _ _ _ => rfl
      smul_mem' := fun c {A} hA i j hij => by
        simp [hA i j hij] }
  have hle : Submodule.span ℝ ℋ ≤ S := Submodule.span_le.mpr hℋ
  intro hspan
  let i₀ : Fin n := π.symm ⟨0, by omega⟩
  let j₀ : Fin n := π.symm ⟨1, by omega⟩
  have hij : π i₀ < π j₀ := by
    simp [i₀, j₀]
  have hmem : matUnit n i₀ j₀ ∈ S := hle (hspan i₀ j₀)
  have h0 : matUnit n i₀ j₀ i₀ j₀ = 0 := hmem i₀ j₀ hij
  simp [matUnit] at h0

/-- Exact coordinate tensor rank of the diagonal tensor `D_n`: `triRank ℝ (diagTensor n) = n`. -/
theorem triRank_diagTensor_eq (n : ℕ) : triRank ℝ (diagTensor n) = n := by
  apply le_antisymm
  · refine (triRank_le_iff ℝ).mpr ?_
    refine ⟨fun t i => if t = i then (1 : ℝ) else 0,
      fun t j => if t = j then (1 : ℝ) else 0,
      fun t k => if t = k then (1 : ℝ) else 0, fun i j k => ?_⟩
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j <;> by_cases hjk : j = k <;> simp [diagTensor, hij, hjk]
    · intro t _ hti; simp [hti]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rcases hasTriRankAtMost_triRank ℝ (diagTensor n) with ⟨u, v, w, hT⟩
    let r := triRank ℝ (diagTensor n)
    have hrec : RecordRestriction (channelProduct (Fin n)) (channelProduct (Fin r)) := by
      let P : (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
        { toFun := fun a t => ∑ i : Fin n, u t i * a i
          map_add' := fun a b => by funext t; simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c a => by
            funext t
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring }
      let Q : (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
        { toFun := fun b t => ∑ j : Fin n, v t j * b j
          map_add' := fun a b => by funext t; simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c b => by
            funext t
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring }
      let D : (Fin r → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
        { toFun := fun c k => ∑ t : Fin r, c t * w t k
          map_add' := fun a b => by funext k; simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun s c => by
            funext k
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun t _ => by ring }
      refine ⟨P, Q, D, fun a b => ?_⟩
      funext k
      change a k * b k = ∑ t : Fin r, (∑ i : Fin n, u t i * a i) * (∑ j : Fin n, v t j * b j) * w t k
      symm
      calc
        ∑ t : Fin r, (∑ i : Fin n, u t i * a i) * (∑ j : Fin n, v t j * b j) * w t k
          = ∑ t : Fin r, ∑ i : Fin n, ∑ j : Fin n, a i * b j * (u t i * v t j * w t k) := by
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin r, a i * b j * (u t i * v t j * w t k) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ i : Fin n, ∑ j : Fin n, a i * b j * diagTensor n (i, j, k) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [← Finset.mul_sum, ← hT i j k]
        _ = a k * b k := by
              rw [Finset.sum_eq_single k]
              · rw [Finset.sum_eq_single k]
                · simp [diagTensor]
                · intro j _ hjk; simp [diagTensor, hjk]
                · intro hk; exact absurd (Finset.mem_univ k) hk
              · intro i _ hik
                exact Finset.sum_eq_zero fun j _ => by
                  by_cases hij : i = j
                  · subst hij; simp [diagTensor, hik]
                  · simp [diagTensor, hij]
              · intro hk; exact absurd (Finset.mem_univ k) hk
    exact diagonal_record_lower hrec

/-- **Strict separation of `D_n` from `T_n` (`n ≥ 2`):**
`matMulTensor ℝ n n n` (`T_n`) CANNOT restrict to `diagTensor n` (`D_n`), because
`n² ≤ triRank ℝ (matMulTensor ℝ n n n)` while `triRank ℝ (diagTensor n) = n < n²`. -/
theorem not_triRestrictsTo_matMulTensor_diagTensor {n : ℕ} (hn : 2 ≤ n) :
    ¬ TriRestrictsTo ℝ (matMulTensor ℝ n n n) (diagTensor n) := by
  intro hres
  have h1 : n * n ≤ triRank ℝ (matMulTensor ℝ n n n) :=
    mul_le_triRank_matMulTensor ℝ (a := n) (b := n) (c := n) (by omega)
  have h2 : triRank ℝ (matMulTensor ℝ n n n) ≤ triRank ℝ (diagTensor n) :=
    triRank_le_of_triRestrictsTo hres
  rw [triRank_diagTensor_eq n] at h2
  nlinarith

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

/-- **Standalone tripod polar load bound (`tripod_load_nine_fourths_bound`):**
Records the `Unification.OmegaBridge` tripod benchmark `rectExponent 1 1 1 = 9 / 4` and the
3-arm tripod load inequality `wireLoad 1 1 1 x y z ≤ (9 / 4) * dStar x y z`.
*Note:* This is a standalone tripod load bound; it does NOT prove an identity between
`rectExponent 1 1 1` and the matrix-multiplication rank exponent of `matMulTensor`. -/
theorem tripod_load_nine_fourths_bound :
    Unification.OmegaBridge.rectExponent 1 1 1 = 9 / 4 ∧
    ∀ {x y z : ℝ}, 0 < x → 0 < y → 0 < z →
      Unification.OmegaBridge.wireLoad 1 1 1 x y z ≤
        (9 / 4) * Unification.OmegaBridge.dStar x y z :=
  ⟨Unification.OmegaBridge.rectExponent_square,
   fun hx hy hz => Unification.OmegaBridge.square_load_le_nine_fourths_dStar hx hy hz⟩

/-! ## Section 6: Bridge to `recordMatrixRank` Under Independent Matrix-Unit Hops -/

/-- **Named asymptotic hypothesis (`ModesPerHopAsymptoticRe`):**
For a Reynolds-indexed family `n : ℝ → ℕ` of surviving mode counts per hop,
`log (n Re) / log Re → 1` as `Re → ∞`. Kept as an explicit named hypothesis; NOT derived from
Navier–Stokes. -/
def ModesPerHopAsymptoticRe (n : ℝ → ℕ) : Prop :=
  Tendsto (fun R : ℝ => Real.log (n R) / Real.log R) atTop (𝓝 (1 : ℝ))

/-- Restricting the bilinear matrix product `recordMatMul N` to `n ≤ N` surviving modes per hop
yields `recordMatMul n`. -/
theorem recordRestriction_matMul_of_le {n N : ℕ} (h : n ≤ N) :
    RecordRestriction (recordMatMul n) (recordMatMul N) := by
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

/-- **Loop-derived `T_n` restriction bridge (`P1_from_loop`):**
Given three `EmbeddedFieldLoop` families `ℱ₁, ℱ₂, ℱ₃` on `m_u` units projected onto `N` modes via
`P, Q` whose exact drive-Jacobian hop sets satisfy `HopsIndependentlySpanMatrixUnits N` (so the
loop families genuinely realize `matMulTensor ℝ N N N` via `loop_threeHop_realizes_matMulTensor`),
for any `n ≤ N`:
1. The loop-derived three-hop trace on `span (loopFamilyHopSet ℱ_r P Q)` realizes
   `matMulTensor ℝ N N N` entry for entry on matrix units;
2. `matMulTensor ℝ n n n` restricts to `matMulTensor ℝ N N N` (`TriRestrictsTo`), and
   `recordMatMul n` restricts to `recordMatMul N` (`RecordRestriction`);
3. `triRank ℝ (matMulTensor ℝ n n n) ≤ triRank ℝ (matMulTensor ℝ N N N)`, and any `r`-cell
   separated record realising `recordMatMul N` satisfies `recordMatrixRank n ≤ r`. -/
theorem P1_from_loop {m_u n N : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (ℱ₁ ℱ₂ ℱ₃ : Set (EmbeddedFieldLoop m_u τ K))
    (P : Matrix (Fin N) (Fin m_u) ℝ) (Q : Matrix (Fin m_u) (Fin N) ℝ)
    (hspan : HopsIndependentlySpanMatrixUnits N
      (loopFamilyHopSet ℱ₁ P Q) (loopFamilyHopSet ℱ₂ P Q) (loopFamilyHopSet ℱ₃ P Q))
    (hle : n ≤ N) :
    (∀ i j j' k k' i' : Fin N,
      matUnit N i j ∈ Submodule.span ℝ (loopFamilyHopSet ℱ₁ P Q) ∧
      matUnit N j' k ∈ Submodule.span ℝ (loopFamilyHopSet ℱ₂ P Q) ∧
      matUnit N k' i' ∈ Submodule.span ℝ (loopFamilyHopSet ℱ₃ P Q) ∧
      threeHopTrace N (matUnit N i j) (matUnit N j' k) (matUnit N k' i') =
        matMulTensor ℝ N N N ((i, j), (j', k), (k', i'))) ∧
    TriRestrictsTo ℝ (matMulTensor ℝ n n n) (matMulTensor ℝ N N N) ∧
    RecordRestriction (recordMatMul n) (recordMatMul N) ∧
    triRank ℝ (matMulTensor ℝ n n n) ≤ triRank ℝ (matMulTensor ℝ N N N) ∧
    (∀ r : ℕ, RecordRestriction (recordMatMul N) (channelProduct (Fin r)) →
      recordMatrixRank n ≤ r) := by
  have hreal := (loop_threeHop_realizes_matMulTensor ℱ₁ ℱ₂ ℱ₃ P Q hspan).2.1
  have htri : TriRestrictsTo ℝ (matMulTensor ℝ n n n) (matMulTensor ℝ N N N) :=
    triRestrictsTo_matMulTensor_of_le ℝ hle hle hle
  have hbil : RecordRestriction (recordMatMul n) (recordMatMul N) :=
    recordRestriction_matMul_of_le hle
  refine ⟨hreal, htri, hbil, triRank_le_of_triRestrictsTo htri, ?_⟩
  intro r hrec
  exact (record_rank_le_iff n r).mpr (record_restriction_trans hbil hrec)

/-- **Asymptotic rank-exponent composition (`recordMatrixRank_exponent_of_asymptotic_modes`):**
Under the named asymptotic hypothesis `ModesPerHopAsymptoticRe n` (`log (n R) / log R → 1`, with
`n R → ∞`), if `log (recordMatrixRank m) / log m → ω` for some real exponent `ω`, then
`log (recordMatrixRank (n R)) / log R → ω`.
*Note:* `ω` is an explicit real parameter — this theorem does NOT equate `ω` with
`Unification.OmegaBridge.rectExponent 1 1 1` or with `Unification.Turbulence.recordCellsOfRe`. -/
theorem recordMatrixRank_exponent_of_asymptotic_modes (n : ℝ → ℕ) (ω : ℝ)
    (hP1 : ModesPerHopAsymptoticRe n)
    (hgrow : Tendsto n atTop atTop)
    (hω : Tendsto (fun m : ℕ => Real.log (recordMatrixRank m) / Real.log m) atTop (𝓝 ω)) :
    Tendsto (fun R : ℝ => Real.log (recordMatrixRank (n R)) / Real.log R) atTop (𝓝 ω) := by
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

/-- **Standalone K41 cell-count identity (`k41_recordCells_eq_rpow`):**
Split off from `recordMatrixRank_exponent_of_asymptotic_modes`: for `R > 0`,
`Unification.Turbulence.recordCellsOfRe R = R ^ (9 / 4)`. This is a standalone algebraic identity
on `Turbulence.recordCellsOfRe`, NOT a consequence of the `recordMatrixRank` limit above. -/
theorem k41_recordCells_eq_rpow {R : ℝ} (hR : 0 < R) :
    Unification.Turbulence.recordCellsOfRe R = R ^ ((9 : ℝ) / 4) :=
  Unification.Turbulence.recordCellsOfRe_eq_rpow hR

/-! ## Section 7: Single-Point Observability of an `m`-Mode Span and Finite-Time Vandermonde Cap -/

/-! ### 7A. Linearised Observability (Kalman / Hautus Criterion and Loop-Derived Readout `c`) -/

/-- Discrete-time Kalman observability matrix `O(A, c)` of a linearised `m`-mode operator
`A : Matrix (Fin m) (Fin m) ℝ` read at a single location with mode readout weights `c : Fin m → ℝ`:
row `t : Fin m` is `c ᵥ* A ^ t.val`, so `(O(A, c) *ᵥ x₀) t = c ⬝ᵥ (A ^ t.val *ᵥ x₀)`. -/
def observabilityMatrix {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (c : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun t j => (c ᵥ* A ^ t.val) j

/-- The `m`-step scalar time series read at a single point `y₀` from initial `m`-mode state `x₀`. -/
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

/-- Continuous spatial field in the finite `m`-mode span generated by `basis : Fin m → C(K, ℝ)`
with mode amplitudes `x₀ : Fin m → ℝ`. (This is an `m`-mode spatial span in `C(K, ℝ)`, NOT the
infinite-dimensional history state `WholeState n K τ`.) -/
def fieldOfModes {m : ℕ} {K : Type*} [TopologicalSpace K]
    (basis : Fin m → C(K, ℝ)) (x₀ : Fin m → ℝ) : C(K, ℝ) :=
  ∑ j : Fin m, x₀ j • basis j

/-- **Kalman observability theorem (`kalman_observability_determines_state`):**
The `m`-step time series at a single spatial location determines the initial `m`-mode vector `x₀`
injectively **if and only if** the Kalman observability matrix `observabilityMatrix A c` has
nonzero determinant (full rank `m`). When this holds, the time series uniquely reconstructs the
`m`-mode spatial field `fieldOfModes basis x₀ ∈ C(K, ℝ)` (not `WholeState`). -/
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

/-- **Invisible-eigenmode obstruction:**
If `A` admits a nonzero right eigenvector `v ≠ 0` (`A *ᵥ v = μ • v`) with zero sensor projection
(`c ⬝ᵥ v = 0`), then `v` produces identically zero readout at every step `t : ℕ` and
`det O(A, c) = 0`. -/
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
For a linearised operator `A` with invertible eigenbasis `P` (`P.det ≠ 0`, `A * P = P * diagonal λ`)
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

/-- **Strict Hautus positivity implies observability (`positive_hautus_gives_observability`):**
If `A` is diagonalizable with invertible eigenbasis `P` and distinct eigenvalues `λ`, and the
readout vector `c` satisfies the strict Hautus inequality `∀ j, 0 < (c ᵥ* P) j`, then
`observabilityMatrix A c` is invertible, `pointTimeSeries A c` is injective, and the `m`-step
time series uniquely reconstructs the `m`-mode span `fieldOfModes basis x₀` (not `WholeState`). -/
theorem positive_hautus_gives_observability {m : ℕ} {K : Type*} [TopologicalSpace K]
    (A P : Matrix (Fin m) (Fin m) ℝ) (c lam : Fin m → ℝ)
    (basis : Fin m → C(K, ℝ))
    (hP : P.det ≠ 0) (heig : A * P = P * Matrix.diagonal lam)
    (hlam : Function.Injective lam)
    (hhautus : ∀ j : Fin m, 0 < (c ᵥ* P) j) :
    (observabilityMatrix A c).det ≠ 0 ∧
    Function.Injective (pointTimeSeries A c) ∧
    ∃ reconstruct : (Fin m → ℝ) → C(K, ℝ),
      ∀ x₀ : Fin m → ℝ, reconstruct (pointTimeSeries A c x₀) = fieldOfModes basis x₀ := by
  have hdet : (observabilityMatrix A c).det ≠ 0 :=
    (hautus_observability_iff_of_diag A P c lam hP heig hlam).mpr fun j => (hhautus j).ne'
  have hkal := kalman_observability_determines_state A c basis
  exact ⟨hdet, hkal.1.mpr hdet, hkal.2 hdet⟩

/-- **Loop-derived point readout weights `c_L(y₀)` from `L.graph`, `L.emb`, and `L.kernel`:**
For a presynaptic `EmbeddedFieldLoop` (`edgeSource x _ = unitSource x`), the field value
`L.field θ y₀` at observation point `y₀ ∈ K` is the dot product of `L.pointReadoutWeights y₀`
with the unit-source vector `j ↦ L.unitSource (θ j)`, combining both the somatic kernel term
`L.kernel (y₀, L.emb.unitPos j)` and all outgoing weighted edge kernel terms
`∑ k, L.kernel (y₀, L.emb.edgePos j k) * L.graph.weight j k`. -/
def EmbeddedFieldLoop.pointReadoutWeights {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (L : EmbeddedFieldLoop n τ K) (y₀ : K) : Fin n → ℝ :=
  fun j => L.kernel (y₀, L.emb.unitPos j) +
    ∑ k : Fin n, L.kernel (y₀, L.emb.edgePos j k) * L.graph.weight j k

/-- Continuous unit-mode field basis derived from `L.graph`, `L.emb`, and `L.kernel`:
unit `j` contributes its somatic slice plus its outgoing edge slices weighted by `L.graph.weight`. -/
def EmbeddedFieldLoop.unitFieldBasis {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (L : EmbeddedFieldLoop n τ K) (j : Fin n) : C(K, ℝ) :=
  kernelSlice L.kernel (L.emb.unitPos j) +
    ∑ k : Fin n, L.graph.weight j k • kernelSlice L.kernel (L.emb.edgePos j k)

theorem EmbeddedFieldLoop.field_eq_fieldOfModes {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (L : EmbeddedFieldLoop n τ K) (hpre : L.edgeSource = fun x _ => L.unitSource x)
    (θ : Fin n → ℝ) :
    L.field θ = fieldOfModes L.unitFieldBasis (fun j => L.unitSource (θ j)) := by
  ext y
  have h1 := (L.graph_produces_field θ y).2.1
  rw [h1, hpre]
  simp only [fieldOfModes, EmbeddedFieldLoop.unitFieldBasis, ContinuousMap.coe_sum,
    ContinuousMap.coe_smul, ContinuousMap.coe_add, ContinuousMap.coe_mk, Finset.sum_apply,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul, kernelSlice]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_add, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    ring

theorem EmbeddedFieldLoop.field_apply_eq_dotProduct_pointReadoutWeights {n : ℕ} {τ : ℝ}
    {K : Type*} [TopologicalSpace K] (L : EmbeddedFieldLoop n τ K)
    (hpre : L.edgeSource = fun x _ => L.unitSource x) (y₀ : K) (θ : Fin n → ℝ) :
    L.field θ y₀ = dotProduct (L.pointReadoutWeights y₀) (fun j => L.unitSource (θ j)) := by
  have h1 := (L.graph_produces_field θ y₀).2.1
  rw [h1, hpre]
  unfold EmbeddedFieldLoop.pointReadoutWeights dotProduct
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem EmbeddedFieldLoop.pointReadoutWeights_pos {n : ℕ} {τ : ℝ} {K : Type*} [TopologicalSpace K]
    (L : EmbeddedFieldLoop n τ K) (hG_pos : ∀ y z : K, 0 < L.kernel (y, z))
    (hW_nn : ∀ u v : Fin n, 0 ≤ L.graph.weight u v) (y₀ : K) (j : Fin n) :
    0 < L.pointReadoutWeights y₀ j := by
  unfold EmbeddedFieldLoop.pointReadoutWeights
  have hsum_nn : 0 ≤ ∑ k : Fin n, L.kernel (y₀, L.emb.edgePos j k) * L.graph.weight j k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hG_pos _ _).le (hW_nn j k)
  linarith [hG_pos y₀ (L.emb.unitPos j)]

/-- **Loop-derived single-point observability (`EmbeddedFieldLoop.point_readout_observability`):**
Derives the readout vector `c := L.pointReadoutWeights y₀` directly from `L.graph`, `L.emb`, and
`L.kernel`. Under a strictly positive kernel and nonnegative graph weights, for any diagonalizable
`n`-mode operator `A` (`A * P = P * diagonal λ`, `P.det ≠ 0`, injective `λ`) whose eigenbasis
columns are nonnegative and nonzero (`∀ i j, 0 ≤ P i j` and `∀ j, ∃ i, 0 < P i j`), the strict
Hautus inequality `0 < (c ᵥ* P) j` holds automatically, `det O(A, c) ≠ 0`, and the `n`-step time
series at `y₀` reconstructs the `n`-mode generated field `fieldOfModes L.unitFieldBasis x₀`.
(Note: this reconstructs the finite `n`-mode span, not `WholeState`; powers of a single
diagonalizable `A` stay in the `D_n` family, not `T_n`.) -/
theorem EmbeddedFieldLoop.point_readout_observability {n : ℕ} {τ : ℝ}
    {K : Type*} [TopologicalSpace K] (L : EmbeddedFieldLoop n τ K)
    (hG_pos : ∀ y z : K, 0 < L.kernel (y, z))
    (hW_nn : ∀ u v : Fin n, 0 ≤ L.graph.weight u v) (y₀ : K)
    (A P : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (hP : P.det ≠ 0) (heig : A * P = P * Matrix.diagonal lam)
    (hlam : Function.Injective lam)
    (hP_nn : ∀ i j : Fin n, 0 ≤ P i j) (hP_col : ∀ j : Fin n, ∃ i : Fin n, 0 < P i j) :
    let c : Fin n → ℝ := L.pointReadoutWeights y₀
    (∀ j : Fin n, 0 < (c ᵥ* P) j) ∧
    (observabilityMatrix A c).det ≠ 0 ∧
    ∃ reconstruct : (Fin n → ℝ) → C(K, ℝ),
      ∀ x₀ : Fin n → ℝ,
        reconstruct (pointTimeSeries A c x₀) = fieldOfModes L.unitFieldBasis x₀ := by
  dsimp only
  have hhautus : ∀ j : Fin n, 0 < (L.pointReadoutWeights y₀ ᵥ* P) j := by
    intro j
    obtain ⟨i₀, hi₀⟩ := hP_col j
    change 0 < ∑ i : Fin n, L.pointReadoutWeights y₀ i * P i j
    exact Finset.sum_pos'
      (fun i _ => mul_nonneg (L.pointReadoutWeights_pos hG_pos hW_nn y₀ i).le (hP_nn i j))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (L.pointReadoutWeights_pos hG_pos hW_nn y₀ i₀) hi₀⟩
  have hobs := positive_hautus_gives_observability A P (L.pointReadoutWeights y₀) lam
    L.unitFieldBasis hP heig hlam hhautus
  exact ⟨hhautus, hobs.1, hobs.2.2⟩

/-! ### 7B. Fixed-`κ` Finite-Time Vandermonde Cap and Mode-Dependent Conditioning Constant `vandermondeCondBound` -/

/-- `ℓ^∞` reconstruction stability (bounded inverse conditioning `≤ κ`): if the observed
`m`-sample time series `V *ᵥ x` has every entry bounded in magnitude by `ε`, then every mode
amplitude `x j` is bounded by `κ * ε` (equivalently `‖V⁻¹‖_{∞→∞} ≤ κ`). -/
def BoundedConditioning {m : ℕ} (V : Matrix (Fin m) (Fin m) ℝ) (κ : ℝ) : Prop :=
  ∀ (x : Fin m → ℝ) (ε : ℝ), (∀ k : Fin m, |(V *ᵥ x) k| ≤ ε) → ∀ j : Fin m, |x j| ≤ κ * ε

/-- Explicit Gautschi-type row bound for row `j` of the inverse of `(Matrix.vandermonde r)ᵀ`:
`(∏_{i ≠ j} (1 + |r i|)) / (∏_{i ≠ j} |r j - r i|)`. -/
noncomputable def vandermondeRowBound {m : ℕ} (r : Fin m → ℝ) (j : Fin m) : ℝ :=
  (∏ i ∈ Finset.univ.erase j, (1 + |r i|)) /
    ∏ i ∈ Finset.univ.erase j, |r j - r i|

/-- Explicit concrete `ℓ^∞` conditioning constant `κ` for `(Matrix.vandermonde r)ᵀ`:
the maximum of `vandermondeRowBound r j` over `j : Fin m` (or `0` when `m = 0`). -/
noncomputable def vandermondeCondBound {m : ℕ} (r : Fin m → ℝ) : ℝ :=
  if h : 0 < m then
    Finset.sup' Finset.univ ⟨⟨0, h⟩, Finset.mem_univ _⟩ (vandermondeRowBound r)
  else 0

theorem vandermondeRowBound_le_condBound {m : ℕ} (r : Fin m → ℝ) (j : Fin m) :
    vandermondeRowBound r j ≤ vandermondeCondBound r := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  unfold vandermondeCondBound
  simp only [hm, ↓reduceDIte]
  exact Finset.le_sup' (vandermondeRowBound r) (Finset.mem_univ j)

/-- Helper: abstract `Finset.range` telescoping bound for a sequence `f` bounded by `g` and `|c|`. -/
private theorem range_l1_step_bound (f g : ℕ → ℝ) (d : ℕ) (a : ℝ)
    (h0 : f 0 = a * g 0) (hstep : ∀ k : ℕ, f (k + 1) ≤ g k + a * g (k + 1))
    (hzero : g (d + 1) = 0) :
    (∑ k ∈ Finset.range (d + 2), f k) ≤ (1 + a) * ∑ k ∈ Finset.range (d + 1), g k := by
  have hsum_split : (∑ k ∈ Finset.range (d + 2), f k) =
      (∑ k ∈ Finset.range (d + 1), f (k + 1)) + f 0 :=
    Finset.sum_range_succ' f (d + 1)
  have hsum_le : (∑ k ∈ Finset.range (d + 1), f (k + 1)) ≤
      (∑ k ∈ Finset.range (d + 1), g k) + a * (∑ k ∈ Finset.range (d + 1), g (k + 1)) := by
    calc
      (∑ k ∈ Finset.range (d + 1), f (k + 1))
        ≤ ∑ k ∈ Finset.range (d + 1), (g k + a * g (k + 1)) :=
          Finset.sum_le_sum fun k _ => hstep k
      _ = (∑ k ∈ Finset.range (d + 1), g k) + a * (∑ k ∈ Finset.range (d + 1), g (k + 1)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hshift : (∑ k ∈ Finset.range (d + 1), g (k + 1)) + g 0 =
      ∑ k ∈ Finset.range (d + 1), g k := by
    rw [← Finset.sum_range_succ' g (d + 1), Finset.sum_range_succ, hzero, add_zero]
  rw [hsum_split, h0]
  calc
    (∑ k ∈ Finset.range (d + 1), f (k + 1)) + a * g 0
      ≤ (∑ k ∈ Finset.range (d + 1), g k) +
        a * ((∑ k ∈ Finset.range (d + 1), g (k + 1)) + g 0) := by linarith
    _ = (1 + a) * ∑ k ∈ Finset.range (d + 1), g k := by rw [hshift]; ring

/-- Helper: one-step coefficient-`ℓ¹` bound for multiplying a polynomial `Q` (with
`Q.coeff (d + 1) = 0`) by `X - C c`. -/
private theorem poly_l1_mul_X_sub_C (Q : Polynomial ℝ) (d : ℕ)
    (hdeg : Q.coeff (d + 1) = 0) (c : ℝ) :
    (∑ k ∈ Finset.range (d + 2), |((Polynomial.X - Polynomial.C c) * Q).coeff k|) ≤
      (1 + |c|) * ∑ k ∈ Finset.range (d + 1), |Q.coeff k| := by
  have hmul_eq : (Polynomial.X - Polynomial.C c) * Q =
      Q * Polynomial.X - Q * Polynomial.C c := by ring
  have hcoeff0 : ((Polynomial.X - Polynomial.C c) * Q).coeff 0 = -(Q.coeff 0 * c) := by
    rw [hmul_eq, Polynomial.coeff_sub, Polynomial.coeff_mul_X_zero, Polynomial.coeff_mul_C,
      zero_sub]
  have hcoeff_succ : ∀ k : ℕ, ((Polynomial.X - Polynomial.C c) * Q).coeff (k + 1) =
      Q.coeff k - Q.coeff (k + 1) * c := by
    intro k
    rw [hmul_eq, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
  refine range_l1_step_bound
    (fun k => |((Polynomial.X - Polynomial.C c) * Q).coeff k|)
    (fun k => |Q.coeff k|) d |c| ?_ ?_ (by rw [hdeg, abs_zero])
  · rw [hcoeff0, abs_neg, abs_mul, mul_comm]
  · intro k
    rw [hcoeff_succ k]
    calc
      |Q.coeff k - Q.coeff (k + 1) * c| ≤ |Q.coeff k| + |Q.coeff (k + 1) * c| := abs_sub _ _
      _ = |Q.coeff k| + |c| * |Q.coeff (k + 1)| := by rw [abs_mul, mul_comm]

/-- Helper: degree and coefficient-`ℓ¹` bound for a monic nodal product polynomial
`∏ i ∈ s, (X - C (r i))`. -/
private theorem nodalPoly_coeff_and_l1_bound {m : ℕ} (r : Fin m → ℝ) (s : Finset (Fin m)) :
    let P : Polynomial ℝ := ∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))
    (∀ k : ℕ, s.card < k → P.coeff k = 0) ∧
    (∑ k ∈ Finset.range (s.card + 1), |P.coeff k|) ≤ ∏ i ∈ s, (1 + |r i|) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    dsimp only
    simp only [Finset.prod_empty, Finset.card_empty]
    refine ⟨fun k hk => ?_, by simp⟩
    have hne : k ≠ 0 := Nat.ne_of_gt hk
    simp [Polynomial.coeff_one, hne]
  | insert a s ha ih =>
    dsimp only at ih ⊢
    rcases ih with ⟨hdeg, hl1⟩
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    let Q : Polynomial ℝ := ∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))
    change (∀ k : ℕ, s.card + 1 < k → ((Polynomial.X - Polynomial.C (r a)) * Q).coeff k = 0) ∧
      (∑ k ∈ Finset.range (s.card + 2), |((Polynomial.X - Polynomial.C (r a)) * Q).coeff k|) ≤
        (1 + |r a|) * ∏ i ∈ s, (1 + |r i|)
    refine ⟨?_, ?_⟩
    · intro k hk
      cases k with
      | zero => omega
      | succ k' =>
        have hmul_eq : (Polynomial.X - Polynomial.C (r a)) * Q =
            Q * Polynomial.X - Q * Polynomial.C (r a) := by ring
        rw [hmul_eq, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
          hdeg k' (by omega), hdeg (k' + 1) (by omega)]
        ring
    · exact (poly_l1_mul_X_sub_C Q s.card (hdeg (s.card + 1) (Nat.lt_succ_self _)) (r a)).trans
        (mul_le_mul_of_nonneg_left hl1 (by positivity))

/-- **Concrete `BoundedConditioning` proof for any injective Vandermonde matrix:**
For any injective node vector `r : Fin m → ℝ`, `(Matrix.vandermonde r)ᵀ` satisfies
`BoundedConditioning (Matrix.vandermonde r)ᵀ (vandermondeCondBound r)` with the explicit closed-form
Gautschi constant `vandermondeCondBound r`. -/
theorem vandermonde_boundedConditioning {m : ℕ} (r : Fin m → ℝ) (hr : Function.Injective r) :
    BoundedConditioning (Matrix.vandermonde r)ᵀ (vandermondeCondBound r) := by
  intro x ε hVx j
  have hε_nn : 0 ≤ ε := le_trans (abs_nonneg _) (hVx j)
  let s : Finset (Fin m) := Finset.univ.erase j
  let P : Polynomial ℝ := ∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))
  have hcard : s.card + 1 = m := by
    have hpos : 0 < m := lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
    simp only [s, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨hdeg, hl1⟩ := nodalPoly_coeff_and_l1_bound r s
  have hnatDeg : P.natDegree < m := by
    have hle : P.natDegree ≤ s.card := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hdeg
    omega
  have heval_sum : ∀ t : ℝ, P.eval t = ∑ k : Fin m, P.coeff k.val * t ^ k.val := by
    intro t
    rw [Polynomial.eval_eq_sum_range' hnatDeg, ← Fin.sum_univ_eq_sum_range]
  have heval_prod : ∀ t : ℝ, P.eval t = ∏ i ∈ s, (t - r i) := by
    intro t
    simp [P, Polynomial.eval_prod]
  have heval_ne : ∀ l : Fin m, l ≠ j → P.eval (r l) = 0 := by
    intro l hlj
    rw [heval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hlj, Finset.mem_univ l⟩) (sub_self _)
  have hkey : P.eval (r j) * x j =
      ∑ k : Fin m, P.coeff k.val * ((Matrix.vandermonde r)ᵀ *ᵥ x) k := by
    calc
      P.eval (r j) * x j = ∑ l : Fin m, P.eval (r l) * x l := by
        symm
        rw [Finset.sum_eq_single j]
        · intro l _ hlj; simp [heval_ne l hlj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      _ = ∑ l : Fin m, (∑ k : Fin m, P.coeff k.val * r l ^ k.val) * x l := by
        refine Finset.sum_congr rfl fun l _ => by rw [heval_sum (r l)]
      _ = ∑ l : Fin m, ∑ k : Fin m, P.coeff k.val * (r l ^ k.val * x l) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k : Fin m, ∑ l : Fin m, P.coeff k.val * (r l ^ k.val * x l) := Finset.sum_comm
      _ = ∑ k : Fin m, P.coeff k.val * ((Matrix.vandermonde r)ᵀ *ᵥ x) k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.mul_sum]
        rfl
  have hden_pos : 0 < ∏ i ∈ s, |r j - r i| := by
    refine Finset.prod_pos fun i hi => ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    exact abs_pos.mpr (sub_ne_zero.mpr fun h => hij (hr h.symm))
  have hEval_abs : |P.eval (r j)| = ∏ i ∈ s, |r j - r i| := by
    rw [heval_prod, Finset.abs_prod]
  have hl1_fin : (∑ k : Fin m, |P.coeff k.val|) ≤ ∏ i ∈ s, (1 + |r i|) := by
    have hfin_eq : (∑ k : Fin m, |P.coeff k.val|) = ∑ k ∈ Finset.range m, |P.coeff k| :=
      Fin.sum_univ_eq_sum_range (fun k => |P.coeff k|) m
    rw [hfin_eq]
    simpa only [hcard] using hl1
  have habs_le : |P.eval (r j)| * |x j| ≤ (∏ i ∈ s, (1 + |r i|)) * ε := by
    rw [← abs_mul, hkey]
    calc
      |∑ k : Fin m, P.coeff k.val * ((Matrix.vandermonde r)ᵀ *ᵥ x) k|
        ≤ ∑ k : Fin m, |P.coeff k.val * ((Matrix.vandermonde r)ᵀ *ᵥ x) k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin m, |P.coeff k.val| * ε := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hVx k) (abs_nonneg _)
      _ = (∑ k : Fin m, |P.coeff k.val|) * ε := (Finset.sum_mul _ _ _).symm
      _ ≤ (∏ i ∈ s, (1 + |r i|)) * ε := mul_le_mul_of_nonneg_right hl1_fin hε_nn
  rw [hEval_abs] at habs_le
  have hrow_le : |x j| ≤ vandermondeRowBound r j * ε := by
    unfold vandermondeRowBound
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
    linarith
  exact hrow_le.trans (mul_le_mul_of_nonneg_right (vandermondeRowBound_le_condBound r j) hε_nn)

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

theorem sampledModeMultipliers_injective {m : ℕ} (hm : 2 ≤ m) {T : ℝ} (hT : 0 < T)
    {ω : Fin m → ℝ} (hω_inj : Function.Injective ω) :
    Function.Injective (sampledModeMultipliers T ω) := by
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
    have : 0 < m - 1 := by omega
    exact_mod_cast this
  have hΔt : 0 < T / ((m - 1 : ℕ) : ℝ) := div_pos hT hm1_pos
  intro i j hij
  have hexp : -ω i * (T / ((m - 1 : ℕ) : ℝ)) = -ω j * (T / ((m - 1 : ℕ) : ℝ)) :=
    Real.exp_injective hij
  have hneg : -ω i = -ω j := mul_right_cancel₀ hΔt.ne' hexp
  exact hω_inj (neg_inj.mp hneg)

/-- **Concrete `κ` proved for `sampledModeMultipliers` (`sampledModeMultipliers_boundedConditioning`):**
For any `m ≥ 2`, `T > 0`, and injective mode rates `ω : Fin m → ℝ`,
`BoundedConditioning (Matrix.vandermonde (sampledModeMultipliers T ω))ᵀ κ` holds with the explicit
closed-form constant `κ = vandermondeCondBound (sampledModeMultipliers T ω)`. -/
theorem sampledModeMultipliers_boundedConditioning {m : ℕ} (hm : 2 ≤ m) {T : ℝ} (hT : 0 < T)
    {ω : Fin m → ℝ} (hω_inj : Function.Injective ω) :
    BoundedConditioning (Matrix.vandermonde (sampledModeMultipliers T ω))ᵀ
      (vandermondeCondBound (sampledModeMultipliers T ω)) :=
  vandermonde_boundedConditioning (sampledModeMultipliers T ω)
    (sampledModeMultipliers_injective hm hT hω_inj)

/-- Helper: product monotonicity on nonnegative real functions over a `Finset`. -/
private theorem finset_prod_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f g : ι → ℝ) (hf : ∀ a ∈ s, 0 ≤ f a) (hfg : ∀ a ∈ s, f a ≤ g a) :
    ∏ a ∈ s, f a ≤ ∏ a ∈ s, g a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
          (fun b hb => hfg b (Finset.mem_insert_of_mem hb)))
      (Finset.prod_nonneg fun b hb => hf b (Finset.mem_insert_of_mem hb))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

/-- Helper: strict product monotonicity on positive real functions over a nonempty `Finset`. -/
private theorem finset_prod_lt_prod_of_nonempty {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (hs : s.Nonempty) (f g : ι → ℝ) (hf : ∀ a ∈ s, 0 < f a) (hfg : ∀ a ∈ s, f a < g a) :
    ∏ a ∈ s, f a < ∏ a ∈ s, g a := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    by_cases hs0 : s.Nonempty
    · exact mul_lt_mul (hfg a (Finset.mem_insert_self a s))
        (ih hs0 (fun b hb => hf b (Finset.mem_insert_of_mem hb))
          (fun b hb => hfg b (Finset.mem_insert_of_mem hb))).le
        (Finset.prod_pos fun b hb => hf b (Finset.mem_insert_of_mem hb))
        (lt_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s))).le
    · have hs_eq : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs0
      subst hs_eq
      simpa using hfg a (Finset.mem_insert_self a ∅)

/-- Explicit separation upper bound on the concrete constant `vandermondeCondBound`: if every node
has `|r i| ≤ 1` (which holds for `sampledModeMultipliers T ω` when `ω i ≥ 0`, `T > 0`) and every
distinct pair is separated by at least `δ > 0`, then `vandermondeCondBound r ≤ (2 / δ) ^ (m - 1)`. -/
theorem vandermondeCondBound_le_of_sep {m : ℕ} (hm : 1 ≤ m) (r : Fin m → ℝ)
    (hr_le : ∀ i : Fin m, |r i| ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i j : Fin m, i ≠ j → δ ≤ |r i - r j|) :
    vandermondeCondBound r ≤ (2 / δ) ^ (m - 1) := by
  have hm0 : 0 < m := by omega
  unfold vandermondeCondBound
  simp only [hm0, ↓reduceDIte]
  refine Finset.sup'_le _ _ fun j _ => ?_
  unfold vandermondeRowBound
  have hcard : (Finset.univ.erase j).card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  have hnum : (∏ i ∈ Finset.univ.erase j, (1 + |r i|)) ≤ 2 ^ (m - 1) := by
    calc
      (∏ i ∈ Finset.univ.erase j, (1 + |r i|))
        ≤ ∏ _i ∈ Finset.univ.erase j, (2 : ℝ) :=
          finset_prod_le_prod (Finset.univ.erase j) _ _
            (fun i _ => by positivity) (fun i _ => by linarith [hr_le i])
      _ = 2 ^ (m - 1) := by simp [Finset.prod_const, hcard]
  have hden : δ ^ (m - 1) ≤ ∏ i ∈ Finset.univ.erase j, |r j - r i| := by
    calc
      δ ^ (m - 1) = ∏ _i ∈ Finset.univ.erase j, δ := by simp [Finset.prod_const, hcard]
      _ ≤ ∏ i ∈ Finset.univ.erase j, |r j - r i| :=
          finset_prod_le_prod (Finset.univ.erase j) _ _
            (fun _ _ => hδ.le)
            (fun i hi => hsep j i (Finset.mem_erase.mp hi).1.symm)
  have hden_pos : 0 < δ ^ (m - 1) := pow_pos hδ _
  rw [div_pow]
  exact div_le_div₀ (by positivity) hnum hden_pos hden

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
  have hprod_le :
      (∏ i : Fin m, |∏ j ∈ Finset.Ioi i,
          (sampledModeMultipliers T ω j - sampledModeMultipliers T ω i)|) ≤
        ∏ i : Fin m, ∏ _j ∈ Finset.Ioi i, C := by
    refine finset_prod_le_prod (Finset.univ : Finset (Fin m)) _ _ (fun _ _ => abs_nonneg _) (fun i _ => ?_)
    rw [abs_prod]
    exact finset_prod_le_prod (Finset.Ioi i) _ _ (fun _ _ => abs_nonneg _) (fun j _ => hpair i j)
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

/-- **Exponential conditioning lower bound derived directly from `vandermonde_det_upper_bound`:**
For `m ≥ 2` injective rates `ω j ∈ [0, 1 / τ]` sampled on `[0, T]`, the concrete conditioning
constant satisfies `((m - 1) / (T / τ)) ^ (m - 1) ≤ vandermondeCondBound (sampledModeMultipliers T ω)`. -/
theorem vandermondeCondBound_lower_of_det {m : ℕ} (hm : 2 ≤ m) {T τ : ℝ} (hT : 0 < T) (hτ : 0 < τ)
    (ω : Fin m → ℝ) (hω : ∀ j : Fin m, 0 ≤ ω j ∧ ω j ≤ 1 / τ) (hω_inj : Function.Injective ω) :
    (((m - 1 : ℕ) : ℝ) / (T / τ)) ^ (m - 1) ≤
      vandermondeCondBound (sampledModeMultipliers T ω) := by
  let r : Fin m → ℝ := sampledModeMultipliers T ω
  have hr_inj : Function.Injective r := sampledModeMultipliers_injective hm hT hω_inj
  -- Product of all pairwise absolute differences equals |det (vandermonde r)|^2.
  have hprod_sq :
      (∏ j : Fin m, ∏ i ∈ Finset.univ.erase j, |r j - r i|) =
        |(Matrix.vandermonde r).det| ^ 2 := by
    have hsplit : ∀ j : Fin m,
        (∏ i ∈ Finset.univ.erase j, |r j - r i|) =
          (∏ i ∈ Finset.Iio j, |r j - r i|) * (∏ i ∈ Finset.Ioi j, |r j - r i|) := by
      intro j
      have hunion : Finset.Iio j ∪ Finset.Ioi j = Finset.univ.erase j := by
        ext i
        simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ioi, Finset.mem_erase,
          Finset.mem_univ, and_true, ne_iff_lt_or_gt]
      have hdisj : Disjoint (Finset.Iio j) (Finset.Ioi j) := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        exact lt_asymm (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2)
      rw [← hunion, Finset.prod_union hdisj]
    simp_rw [hsplit]
    rw [Finset.prod_mul_distrib]
    have hupper : (∏ j : Fin m, ∏ i ∈ Finset.Ioi j, |r j - r i|) =
        |(Matrix.vandermonde r).det| := by
      rw [Matrix.det_vandermonde, Finset.abs_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Finset.abs_prod]
      exact Finset.prod_congr rfl fun i _ => abs_sub_comm _ _
    have hlower : (∏ j : Fin m, ∏ i ∈ Finset.Iio j, |r j - r i|) =
        |(Matrix.vandermonde r).det| := by
      rw [Matrix.det_vandermonde, Finset.abs_prod]
      simp_rw [Finset.abs_prod]
      have hL : (∏ j : Fin m, ∏ i ∈ Finset.Iio j, |r j - r i|) =
          ∏ p ∈ (Finset.univ : Finset (Fin m)).sigma (fun j => Finset.Iio j), |r p.1 - r p.2| :=
        (Finset.prod_sigma (Finset.univ : Finset (Fin m)) (fun j => Finset.Iio j)
          (fun p => |r p.1 - r p.2|)).symm
      have hR : (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |r j - r i|) =
          ∏ q ∈ (Finset.univ : Finset (Fin m)).sigma (fun i => Finset.Ioi i), |r q.2 - r q.1| :=
        (Finset.prod_sigma (Finset.univ : Finset (Fin m)) (fun i => Finset.Ioi i)
          (fun q => |r q.2 - r q.1|)).symm
      rw [hL, hR]
      refine Finset.prod_bij (fun p _ => ⟨p.2, p.1⟩)
        (fun p hp => by
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi,
            true_and] at hp ⊢
          exact hp)
        (fun p₁ _ p₂ _ h => by
          cases p₁; cases p₂
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
          rcases h with ⟨rfl, rfl⟩; rfl)
        (fun q hq => ⟨⟨q.2, q.1⟩, by
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi,
            true_and] at hq ⊢
          exact hq, rfl⟩)
        (fun _ _ => rfl)
    rw [hlower, hupper, sq]
  let C : ℝ := (T / τ) / ((m - 1 : ℕ) : ℝ)
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
    have : 0 < m - 1 := by omega
    exact_mod_cast this
  have hC_pos : 0 < C := div_pos (div_pos hT hτ) hm1_pos
  have hdet_le : |(Matrix.vandermonde r).det| ≤ C ^ (m.choose 2) :=
    vandermonde_det_upper_bound hm hT hτ ω hω
  have hpow_eq : (C ^ (m.choose 2)) ^ 2 = (C ^ (m - 1)) ^ m := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    rw [Nat.choose_two_right]
    have heven : 2 ∣ m * (m - 1) := Nat.even_mul_pred_self m |>.two_dvd
    calc
      m * (m - 1) / 2 * 2 = m * (m - 1) := Nat.div_mul_cancel heven
      _ = (m - 1) * m := Nat.mul_comm _ _
  have hprod_le : (∏ j : Fin m, ∏ i ∈ Finset.univ.erase j, |r j - r i|) ≤
      ∏ _j : Fin m, C ^ (m - 1) := by
    rw [hprod_sq, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← hpow_eq]
    exact pow_le_pow_left₀ (abs_nonneg _) hdet_le 2
  have hex : ∃ j : Fin m, (∏ i ∈ Finset.univ.erase j, |r j - r i|) ≤ C ^ (m - 1) := by
    by_contra hall
    push Not at hall
    have hgt : (∏ _j : Fin m, C ^ (m - 1)) <
        ∏ j : Fin m, ∏ i ∈ Finset.univ.erase j, |r j - r i| :=
      finset_prod_lt_prod_of_nonempty Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ _ _
        (fun _ _ => pow_pos hC_pos _)
        (fun j _ => hall j)
    linarith
  obtain ⟨j, hj⟩ := hex
  have hden_pos : 0 < ∏ i ∈ Finset.univ.erase j, |r j - r i| :=
    Finset.prod_pos fun i hi =>
      abs_pos.mpr (sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hi).1 (hr_inj h.symm))
  have hnum_ge : (1 : ℝ) ≤ ∏ i ∈ Finset.univ.erase j, (1 + |r i|) := by
    calc
      (1 : ℝ) = ∏ _i ∈ Finset.univ.erase j, (1 : ℝ) := by simp
      _ ≤ ∏ i ∈ Finset.univ.erase j, (1 + |r i|) :=
          finset_prod_le_prod (Finset.univ.erase j) _ _
            (fun _ _ => by norm_num) (fun i _ => by linarith [abs_nonneg (r i)])
  have hinv_eq : (((m - 1 : ℕ) : ℝ) / (T / τ)) ^ (m - 1) = 1 / C ^ (m - 1) := by
    rw [one_div, ← inv_pow]
    congr 1
    simp [C]
  rw [hinv_eq]
  calc
    1 / C ^ (m - 1)
      ≤ (∏ i ∈ Finset.univ.erase j, (1 + |r i|)) / ∏ i ∈ Finset.univ.erase j, |r j - r i| :=
        div_le_div₀ (by positivity) hnum_ge hden_pos hj
    _ = vandermondeRowBound r j := rfl
    _ ≤ vandermondeCondBound r := vandermondeRowBound_le_condBound r j

/-- **Finite-time Vandermonde conditioning bound / fixed-`κ` mode cap (`finiteTime_vandermonde_mode_cap`):**
Suppose `m ≥ 2` modes with rates `ω j ∈ [0, 1 / τ]` (characteristic turnover time `τ > 0`) are
sampled uniformly across read window `[0, T]` (`T > 0`), forming the Vandermonde observation
matrix `V := (Matrix.vandermonde (sampledModeMultipliers T ω))ᵀ`.
If `V` satisfies `BoundedConditioning V κ`, then:
1. `(m - 1 : ℝ) / (T / τ) ≤ κ` (Vandermonde conditioning lower bound);
2. `(m : ℝ) ≤ 1 + κ * (T / τ)`.
**Scope of the cap:** Inequality (2) caps `m` only when `κ` is a conditioning budget fixed
**before** `m` (and `ω`) is chosen. By contrast, the concrete constant
`κ = vandermondeCondBound (sampledModeMultipliers T ω)` from
`sampledModeMultipliers_boundedConditioning` depends on those `m` modes `ω` (and by
`vandermondeCondBound_lower_of_det` satisfies `((m - 1) / (T / τ)) ^ (m - 1) ≤ κ`), so with that
mode-dependent `κ` the inequality `(m : ℝ) ≤ 1 + κ * (T / τ)` holds for every injective
band-limited `ω` and does **not** cap `m`. -/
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

/-! ### 7C. Finite-Time Readout Budget (`T / τ = Re`) and Fixed-`κ` Mode Cap -/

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
The mode count `n` equals the finite-time budget `P.T / P.τ`. Kept as an explicit named
hypothesis; it does NOT by itself instantiate `matMulTensor ℝ n n n`. -/
def PointReadoutSaturates (n : ℕ) (P : PointReadoutPremises) : Prop :=
  (n : ℝ) = P.T / P.τ

/-- **Single-point readout budget and Vandermonde conditioning bounds (`point_readout_Re_budget_and_cap`):**
Given the named physical identifications `P : PointReadoutPremises` (`T = L² / ν`, `τ = L / U`,
`Re = U * L / ν`):
1. `P.T / P.τ = P.Re` identically;
2. Any `m ≥ 2` modes in band `[0, 1 / P.τ]` recovered over `[0, P.T]` with `BoundedConditioning … κ`
   satisfy `(m : ℝ) ≤ 1 + κ * P.Re` (this is a recovery cap on `m` only when `κ` is fixed
   **before** `m` and `ω` are chosen);
3. For any `m ≥ 2` **injective** rates `ω` in `[0, 1 / P.τ]`, `BoundedConditioning` holds with the
   concrete constant `κ := vandermondeCondBound (sampledModeMultipliers P.T ω)`, which satisfies
   both `(m : ℝ) ≤ 1 + κ * P.Re` and `((m - 1) / P.Re) ^ (m - 1) ≤ κ`. Because this `κ` depends
   on those `m` modes `ω` (and grows at least like `((m - 1) / P.Re) ^ (m - 1)`), clause (3) holds
   for every injective band-limited `ω` and is **not** a cap on `m` unless a conditioning budget
   `κ` is fixed before `m` is chosen;
4. Under the named hypothesis `PointReadoutSaturates n P`, `(n : ℝ) = P.Re`.
*Note:* This theorem does NOT pass `n` to `matMulTensor`; single-point diagonal eigenmode
dynamics stay in the `D_m` family (`threeHopTrace_single_diag_powers_eq_diagTensor`) and do not
produce `T_n` without `HopsIndependentlySpanMatrixUnits`. -/
theorem point_readout_Re_budget_and_cap (P : PointReadoutPremises) :
    P.T / P.τ = P.Re ∧
    (∀ {m : ℕ} (_ : 2 ≤ m) {κ : ℝ} (ω : Fin m → ℝ),
      (∀ j : Fin m, 0 ≤ ω j ∧ ω j ≤ 1 / P.τ) →
      BoundedConditioning (Matrix.vandermonde (sampledModeMultipliers P.T ω))ᵀ κ →
      (m : ℝ) ≤ 1 + κ * P.Re) ∧
    (∀ {m : ℕ} (_ : 2 ≤ m) (ω : Fin m → ℝ),
      (∀ j : Fin m, 0 ≤ ω j ∧ ω j ≤ 1 / P.τ) →
      Function.Injective ω →
      let κ := vandermondeCondBound (sampledModeMultipliers P.T ω)
      BoundedConditioning (Matrix.vandermonde (sampledModeMultipliers P.T ω))ᵀ κ ∧
      (m : ℝ) ≤ 1 + κ * P.Re ∧
      (((m - 1 : ℕ) : ℝ) / P.Re) ^ (m - 1) ≤ κ) ∧
    (∀ {n : ℕ}, PointReadoutSaturates n P → (n : ℝ) = P.Re) := by
  have hratio : P.T / P.τ = P.Re := P.readTime_div_turnover_eq_Re
  refine ⟨hratio, ?_, ?_, fun hsat => hsat.trans hratio⟩
  · intro m hm κ ω hω hcond
    have hcap := (finiteTime_vandermonde_mode_cap hm P.hT_pos P.hτ_pos ω hω hcond).2
    rwa [hratio] at hcap
  · intro m hm ω hω hinj
    dsimp only
    have hcond := sampledModeMultipliers_boundedConditioning hm P.hT_pos hinj
    have hcap := (finiteTime_vandermonde_mode_cap hm P.hT_pos P.hτ_pos ω hω hcond).2
    have hlow := vandermondeCondBound_lower_of_det hm P.hT_pos P.hτ_pos ω hω hinj
    rw [hratio] at hcap hlow
    exact ⟨hcond, hcap, hlow⟩

end Unification.BitFromIt.EmbeddedLoop

/-! ## Section 8: Foundation / Axiom Audit -/

#print axioms Unification.BitFromIt.EmbeddedLoop.EmbeddedFieldLoop.all_theorems
#print axioms Unification.BitFromIt.EmbeddedLoop.brainLoop_all_theorems
#print axioms Unification.BitFromIt.EmbeddedLoop.chromosomeLoop_all_theorems
#print axioms Unification.BitFromIt.EmbeddedLoop.vesicleArrayLoop_all_theorems
#print axioms Unification.BitFromIt.EmbeddedLoop.turbulenceLoop_all_theorems
#print axioms Unification.BitFromIt.EmbeddedLoop.SameShape.preserves_three_way_relations
#print axioms Unification.BitFromIt.EmbeddedLoop.EmbeddedFieldLoop.hasDriveJacobian
#print axioms Unification.BitFromIt.EmbeddedLoop.exists_loopFamily_spansAllMatrixUnits
#print axioms Unification.BitFromIt.EmbeddedLoop.threeHopTrace_eq_matMulTensor_contraction
#print axioms Unification.BitFromIt.EmbeddedLoop.threeHopTrace_matUnit_eq_matMulTensor
#print axioms Unification.BitFromIt.EmbeddedLoop.loop_threeHop_realizes_matMulTensor
#print axioms Unification.BitFromIt.EmbeddedLoop.threeHopTrace_causal_eq_diagTensor
#print axioms Unification.BitFromIt.EmbeddedLoop.threeHopTrace_diagonal_eq_diagTensor
#print axioms Unification.BitFromIt.EmbeddedLoop.threeHopTrace_commuting_diag_eq_diagTensor
#print axioms Unification.BitFromIt.EmbeddedLoop.threeHopTrace_single_diag_powers_eq_diagTensor
#print axioms Unification.BitFromIt.EmbeddedLoop.causal_family_not_spansAllMatrixUnits
#print axioms Unification.BitFromIt.EmbeddedLoop.triRank_diagTensor_eq
#print axioms Unification.BitFromIt.EmbeddedLoop.not_triRestrictsTo_matMulTensor_diagTensor
#print axioms Unification.BitFromIt.EmbeddedLoop.threeHopTrace_clockShift_invariant_and_triangles
#print axioms Unification.BitFromIt.EmbeddedLoop.hasTriRankAtMost_matMulTensor_iff_recordRestriction
#print axioms Unification.BitFromIt.EmbeddedLoop.tripod_load_nine_fourths_bound
#print axioms Unification.BitFromIt.EmbeddedLoop.P1_from_loop
#print axioms Unification.BitFromIt.EmbeddedLoop.recordMatrixRank_exponent_of_asymptotic_modes
#print axioms Unification.BitFromIt.EmbeddedLoop.k41_recordCells_eq_rpow
#print axioms Unification.BitFromIt.EmbeddedLoop.kalman_observability_determines_state
#print axioms Unification.BitFromIt.EmbeddedLoop.hautus_observability_iff_of_diag
#print axioms Unification.BitFromIt.EmbeddedLoop.positive_hautus_gives_observability
#print axioms Unification.BitFromIt.EmbeddedLoop.EmbeddedFieldLoop.point_readout_observability
#print axioms Unification.BitFromIt.EmbeddedLoop.vandermonde_boundedConditioning
#print axioms Unification.BitFromIt.EmbeddedLoop.sampledModeMultipliers_boundedConditioning
#print axioms Unification.BitFromIt.EmbeddedLoop.vandermondeCondBound_le_of_sep
#print axioms Unification.BitFromIt.EmbeddedLoop.vandermonde_det_upper_bound
#print axioms Unification.BitFromIt.EmbeddedLoop.vandermondeCondBound_lower_of_det
#print axioms Unification.BitFromIt.EmbeddedLoop.finiteTime_vandermonde_mode_cap
#print axioms Unification.BitFromIt.EmbeddedLoop.point_readout_Re_budget_and_cap
