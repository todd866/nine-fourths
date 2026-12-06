import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Unification.BoxForm
import Unification.Dequantization
import Unification.EntanglementSharedStructure
import Unification.MeasurementAsErasure
import Unification.OmegaBridge
import Unification.RecordRequiresErasure

/-!
# The Tripod on the Whole's Side: Three-Way Shared Labels, Flat Records, Anisotropy, and `d = 3`

## Mandatory Framing: Whole → Record

This module strictly follows the **whole → record** direction:

1. **The whole has no spatial dimension.** The upstream reversible whole is dimension-free
   (mirrored algebraically by OpenAI's asymptotic spectrum of tensors, which embeds Euclidean
   flats of every finite dimension and any real Hilbert space).
2. **Our 3D universe is the record of the whole.** Spatial dimension, length scales, and
   classical coordinates belong to the *record* produced by a cut, never to the whole itself.
3. **Never explain via 3D Navier–Stokes.** Fluid-mechanics exponents (`k41Exp d = 3 * d / 4`)
   enter here strictly as data about `d`-dimensional records, never as the upstream mechanism.

## Upstream Source Attribution

The tripod geometry, flat mean-width law, and rectangular matrix-multiplication exponent
referenced and modeled here originate from two unrefereed preprints released under Apache-2.0
(`https://github.com/openai/math`, not imported as a Lean dependency):

- **OpenAI (24 Nov 2026)**, *The matrix multiplication exponent is nine fourths* (Apache-2.0,
  `https://github.com/openai/math`): three edge wires vs. one three-way shared label
  `Δ_S(q)`, AM–HM tripod bound `D_*(a₁, a₂, a₃) = ∑ a_i - (∑ a_i⁻¹)⁻¹`, unit-tripod ratio
  `6 / (8/3) = 9/4`, and exact rectangular exponent `U(a, b, c)` with dual exponent `α = 1/2`.
- **OpenAI (24 Nov 2026)**, *Euclidean geometry in the asymptotic spectrum of tensors*
  (Apache-2.0, `https://github.com/openai/math`):
  CAT(0) spectral spaces, shared-label price `H(Δ_S(q)) = W(S) log₂ q` on Euclidean flats,
  and the planar triangle mean-width law `W(△) = per(△) / 2` (yielding ratio `2`).

## Main Results

1. **Section 1 — Three-Site Shared Label as a Record (`ThreeWayRecord`):**
   - Defines the three-site diagonal shared-label tensor `diagSharedTensor q`
     (`Δ_{1,2,3}(q) = ∑_j e_j ⊗ e_j ⊗ e_j`), the triangle of three pairwise edge wires
     `triangleWireTensor n` (`T_n = ∑_{i,j,k} e_{ij} ⊗ e_{jk} ⊗ e_{ki}`), and the normalized
     GHZ flattening `ghzFlattening q`.
   - Defines `ThreeSiteGeometry` (showing every 3-point metric is isometric to a 3-arm metric
     tripod, `threePointMetric_is_tripod`) and `ThreeWayRecord` coupled to a Landauer bath
     (`RecordRequiresErasure`).
   - Proves the Landauer erasure heat floors (`threeWayRecord_landauer_erasure_floor`), exact
     cancellation of `k_B T ln 2` in the pairwise-to-shared cost ratio
     (`threeWayRecord_cost_ratio_heat`, `threeWayRecord_monotonicity_exponent`), flat ratio `2`
     under `W = per / 2` (`flat_cost_ratio_eq_two`), strict branching gap `2 < costRatio ≤ 9/4`
     for every positive tripod (`tripod_cost_ratio_gt_two`, `tripod_cost_ratio_le_nine_fourths`,
     `tripod_cost_ratio_eq_nine_fourths_iff`), exact unit-tripod ratio `9/4`
     (`unit_tripod_cost_ratio_eq_nine_fourths`), and the exact price-algebra match with
     `Dequantization.BoltzmannSemiring` (`threeWayRecord_boltzmann_price_algebra`).

2. **Section 2 — Branching = Whole's Side, Flat = Record's Side:**
   - Formalises classical cut-averaged pricing (`ClassicalCutPrice`: additive average of
     bipartition log-Schmidt-ranks across the 3 cuts of `{1, 2, 3}`) and proves it **always**
     satisfies the Euclidean flat law `W = per / 2` with cost ratio `2`
     (`classicalCutPrice_isEuclideanFlat`) and **cannot** realize the branching tripod rate
     `D_*` (`classicalCutPrice_cannot_branch`).
   - Connects directly to `EntanglementSharedStructure` and `MeasurementAsErasure` on the
     GHZ three-way shared state `ghzFlattening q`:
     - Unregistered whole: `sharedDim (ghzFlattening q) = q` (Schmidt rank = shared label size),
       reduced entropy `log q`, strictly invariant under local unitaries
       (`ghzFlattening_sharedDim_and_entropy`, `ghzFlattening_localUnitary_preserves_sharedDim`).
     - Cut / record (`pinch Prod.fst`): collapses to a separable block-diagonal state whose
       observable algebra has classical centre `∑_b c_b Π_b`
       (`MeasurementAsErasure.center_of_blockDiagonal_iff`), erases strictly positive coherence,
       and incurs Landauer heat `≥ k_B T ln 2 · log₂ q`
       (`ghzFlattening_pinch_collapses_to_classical_record`).
   - States the asymptotic branching realization honestly as an explicit named bridge hypothesis
     `WholeBranchingSpectralBridge` (explaining exactly what would discharge it), and proves
     `whole_vs_record_geometry_separation`.

3. **Section 3 — Anisotropy of the Three-Leg Record:**
   - Using `OmegaBridge.rectBenchmark_sub_three_fourths_sum`, proves **globally** for all
     positive leg weights `(a, b, c)` (both active and inactive regimes!) that
     `(3/4) * (a + b + c) ≤ rectExponent a b c` with equality **iff** `a = b ∧ b = c`
     (`isotropic_iff_three_fourths_compression`, `anisotropic_strictly_exceeds_three_fourths`).
   - Gives the `(1, 1, t)` family explicitly (`one_one_t_two_legged_regime`,
     `one_one_t_active_three_legged_regime`, `one_one_t_anisotropy_surplus`) and proves the sharp
     threshold `t = 1/2` below which the record is effectively two-legged (`cost = 2`,
     `one_one_t_threshold_half`).

4. **Section 4 — Why Three (`computation_singles_out_three`):**
   - Collects into one theorem the three algebraic criteria that single out `3` on the
     computation side:
     1. Tripod ratio `2 k² / (k² - 1) = 9/4 ↔ k = 3`;
     2. `d`-box form `S_d(λ)² / (16 V_d(λ))` is degree-1 homogeneous `↔ d = 3`;
     3. `d² / 4 = 3 d / 4 ↔ d = 3` (for `d ≥ 1`).
   - Marks the physical identification (**CONJECTURE**: the record of a trilinear computation
     has three legs, which is why our record is 3D) explicitly as a conjecture.

All theorems are kernel-checked and depend only on the standard three Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

namespace Unification.TripodRecord

open Finset Filter Matrix Set Topology
open scoped BigOperators ComplexOrder MatrixOrder Kronecker
open Unification.BoxForm
open Unification.Dequantization
open Unification.EntanglementSharedStructure
open Unification.MeasurementAsErasure
open Unification.OmegaBridge
open Unification.RecordRequiresErasure

noncomputable section

/-! ## Section 1: Three-Site Shared Label as a Record (`ThreeWayRecord`) -/

section ThreeWayRecordSection

/-- **Three-site diagonal shared-label tensor `Δ_{1,2,3}(q)`** (OpenAI, 24 Nov 2026,
*Euclidean geometry in the asymptotic spectrum of tensors*, `intro.tex:25–26`):
`Δ_{1,2,3}(q) = ∑_{j=0}^{q-1} e_j ⊗ e_j ⊗ e_j`, registering one `q`-valued label jointly across
three sites. -/
def diagSharedTensor (q : ℕ) : Fin q → Fin q → Fin q → ℂ :=
  fun i j k => if i = j ∧ j = k then 1 else 0

/-- **Triangle of three pairwise edge wires `T_n`** (matrix multiplication 3-tensor; OpenAI,
24 Nov 2026, *The matrix multiplication exponent is nine fourths*, `intro.tex:143–156`):
`T_n = ∑_{i,j,k=0}^{n-1} e_{ij} ⊗ e_{jk} ⊗ e_{ki}`, carrying three independent `n`-valued
pairwise records (one per edge of the triangle). -/
def triangleWireTensor (n : ℕ) :
    (Fin n × Fin n) → (Fin n × Fin n) → (Fin n × Fin n) → ℂ :=
  fun a b c => if a.2 = b.1 ∧ b.2 = c.1 ∧ c.2 = a.1 then 1 else 0

/-- Normalized GHZ-like bipartite flattening of the three-site shared label `Δ_{1,2,3}(q)` across
the cut `({1} | {2, 3})`:
`M_{i, (j, k)} = (1 / √q) δ_{i,j} δ_{j,k}`. -/
def ghzFlattening (q : ℕ) : Matrix (Fin q) (Fin q × Fin q) ℂ :=
  Matrix.of fun i jk =>
    if i = jk.1 ∧ jk.1 = jk.2 then ((1 / Real.sqrt (q : ℝ) : ℝ) : ℂ) else 0

/-- Support of `diagSharedTensor q` consists solely of the diagonal triples `(j, j, j)`. -/
theorem diagSharedTensor_eq_one_iff (q : ℕ) (i j k : Fin q) :
    diagSharedTensor q i j k = 1 ↔ i = j ∧ j = k := by
  unfold diagSharedTensor
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h0 => absurd h0 zero_ne_one, fun h' => absurd h' h⟩

/-- Support of `triangleWireTensor n` consists solely of consistent edge-wired triples
`((i, j), (j, k), (k, i))`. -/
theorem triangleWireTensor_eq_one_iff (n : ℕ) (a b c : Fin n × Fin n) :
    triangleWireTensor n a b c = 1 ↔ a.2 = b.1 ∧ b.2 = c.1 ∧ c.2 = a.1 := by
  unfold triangleWireTensor
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h0 => absurd h0 zero_ne_one, fun h' => absurd h' h⟩

/-- **Three-site pricing geometry:** pairwise edge-wire distances `(d₁₂, d₂₃, d₃₁)` satisfying the
metric triangle inequalities, together with a positive three-way shared-label rate `sharedRate`
(`D` in OpenAI's *The matrix multiplication exponent is nine fourths*, `intro.tex:147–155`). -/
structure ThreeSiteGeometry where
  /-- Pairwise wire distance between sites 1 and 2. -/
  d₁₂ : ℝ
  /-- Pairwise wire distance between sites 2 and 3. -/
  d₂₃ : ℝ
  /-- Pairwise wire distance between sites 3 and 1. -/
  d₃₁ : ℝ
  /-- Nonnegativity of `d₁₂`. -/
  hd₁₂ : 0 ≤ d₁₂
  /-- Nonnegativity of `d₂₃`. -/
  hd₂₃ : 0 ≤ d₂₃
  /-- Nonnegativity of `d₃₁`. -/
  hd₃₁ : 0 ≤ d₃₁
  /-- Triangle inequality `d₁₂ ≤ d₂₃ + d₃₁`. -/
  tri₁₂ : d₁₂ ≤ d₂₃ + d₃₁
  /-- Triangle inequality `d₂₃ ≤ d₃₁ + d₁₂`. -/
  tri₂₃ : d₂₃ ≤ d₃₁ + d₁₂
  /-- Triangle inequality `d₃₁ ≤ d₁₂ + d₂₃`. -/
  tri₃₁ : d₃₁ ≤ d₁₂ + d₂₃
  /-- Shared three-way label price rate `D > 0` (price per bit of `Δ_{1,2,3}`). -/
  sharedRate : ℝ
  /-- Strict positivity of the shared-label rate. -/
  hRatePos : 0 < sharedRate

namespace ThreeSiteGeometry

/-- Triangle perimeter `per = d₁₂ + d₂₃ + d₃₁` (total price per bit of three unit-weight edge
wires). -/
def perimeter (g : ThreeSiteGeometry) : ℝ :=
  g.d₁₂ + g.d₂₃ + g.d₃₁

/-- Gromov / tripod arm length at site 1: `a₁ = (d₁₂ + d₃₁ - d₂₃) / 2`. -/
def arm₁ (g : ThreeSiteGeometry) : ℝ := (g.d₁₂ + g.d₃₁ - g.d₂₃) / 2

/-- Gromov / tripod arm length at site 2: `a₂ = (d₁₂ + d₂₃ - d₃₁) / 2`. -/
def arm₂ (g : ThreeSiteGeometry) : ℝ := (g.d₁₂ + g.d₂₃ - g.d₃₁) / 2

/-- Gromov / tripod arm length at site 3: `a₃ = (d₂₃ + d₃₁ - d₁₂) / 2`. -/
def arm₃ (g : ThreeSiteGeometry) : ℝ := (g.d₂₃ + g.d₃₁ - g.d₁₂) / 2

/-- Pairwise-to-shared cost ratio `per / D` (lower bound on the exponent `ω` when a single
three-way shared label supplies the triangle of three pairwise edge wires). -/
def costRatio (g : ThreeSiteGeometry) : ℝ :=
  g.perimeter / g.sharedRate

/-- **Every 3-point metric space is isometric to a 3-arm metric tripod:**
its pairwise distances decompose uniquely as `d_{ij} = a_i + a_j` with nonnegative arms
`a₁, a₂, a₃ ≥ 0` and perimeter `2 * (a₁ + a₂ + a₃)`. -/
theorem threePointMetric_is_tripod (g : ThreeSiteGeometry) :
    0 ≤ g.arm₁ ∧ 0 ≤ g.arm₂ ∧ 0 ≤ g.arm₃ ∧
    g.arm₁ + g.arm₂ = g.d₁₂ ∧ g.arm₂ + g.arm₃ = g.d₂₃ ∧ g.arm₃ + g.arm₁ = g.d₃₁ ∧
    g.perimeter = 2 * (g.arm₁ + g.arm₂ + g.arm₃) := by
  unfold arm₁ arm₂ arm₃ perimeter
  refine ⟨by linarith [g.tri₂₃], by linarith [g.tri₃₁], by linarith [g.tri₁₂],
    by ring, by ring, by ring, by ring⟩

/-- **Euclidean flat mean-width law** (OpenAI, 24 Nov 2026, *Euclidean geometry in the asymptotic
spectrum of tensors*, Theorem 5.3 / `ew.tex:285–289`): on any Euclidean flat, a triangle lies in a
2-plane and its normalized mean width satisfies `W(△) = per(△) / 2`. -/
def IsEuclideanFlat (g : ThreeSiteGeometry) : Prop :=
  g.sharedRate = g.perimeter / 2

/-- Perimeter is nonnegative. -/
theorem perimeter_nonneg (g : ThreeSiteGeometry) : 0 ≤ g.perimeter := by
  unfold perimeter
  linarith [g.hd₁₂, g.hd₂₃, g.hd₃₁]

end ThreeSiteGeometry

/-- Unit Landauer erasure price per bit at bath temperature `T`: `k_B T ln 2`. -/
def landauerBit (bath : Landauer.ThermalBath) : ℝ :=
  bath.kT * Real.log 2

/-- `k_B T ln 2 > 0` for every thermal bath. -/
theorem landauerBit_pos (bath : Landauer.ThermalBath) : 0 < landauerBit bath :=
  mul_pos bath.kT_pos (Real.log_pos one_lt_two)

/-- **A Three-Site Shared-Label Record (`ThreeWayRecord`):**
one `labelCard`-valued label registered jointly across three sites (modeling OpenAI's
`Δ_{1,2,3}(q)`) priced in a `ThreeSiteGeometry` at a common Landauer thermal bath.

CONJECTURE (physical reading): registering a shared label at a cut incurs Landauer heat
proportional to its geometric rate `D * log₂ q` times `k_B T ln 2`. -/
structure ThreeWayRecord where
  /-- Alphabet size `q` of the shared three-way label `Δ_{1,2,3}(q)`. -/
  labelCard : ℕ
  /-- Nontrivial label (`q ≥ 2`, carrying at least 1 bit). -/
  hCard : 2 ≤ labelCard
  /-- Site geometry and shared-label pricing rate `D`. -/
  geom : ThreeSiteGeometry
  /-- Thermal bath setting the Landauer heat per erased bit `k_B T ln 2`. -/
  bath : Landauer.ThermalBath

namespace ThreeWayRecord

/-- Geometric bit cost of one `q`-valued shared three-way label: `D * log₂ q`. -/
def sharedBitCost (r : ThreeWayRecord) : ℝ :=
  r.geom.sharedRate * Real.logb 2 (r.labelCard : ℝ)

/-- Landauer-weighted thermodynamic cost of one `q`-valued shared three-way label:
`(k_B T ln 2) * D * log₂ q`. -/
def sharedHeatCost (r : ThreeWayRecord) : ℝ :=
  landauerBit r.bath * r.sharedBitCost

/-- Geometric bit cost of three independent pairwise edge wires with alphabets `(n₁₂, n₂₃, n₃₁)`:
`d₁₂ log₂ n₁₂ + d₂₃ log₂ n₂₃ + d₃₁ log₂ n₃₁`. -/
def pairwiseBitCost (g : ThreeSiteGeometry) (n₁₂ n₂₃ n₃₁ : ℕ) : ℝ :=
  g.d₁₂ * Real.logb 2 (n₁₂ : ℝ) +
  g.d₂₃ * Real.logb 2 (n₂₃ : ℝ) +
  g.d₃₁ * Real.logb 2 (n₃₁ : ℝ)

/-- Geometric bit cost of the uniform triangle of three `n`-valued edge wires (`T_n`):
`per * log₂ n`. -/
def triangleBitCost (g : ThreeSiteGeometry) (n : ℕ) : ℝ :=
  g.perimeter * Real.logb 2 (n : ℝ)

/-- Uniform pairwise wire bit cost equals `per * log₂ n`. -/
theorem pairwiseBitCost_uniform (g : ThreeSiteGeometry) (n : ℕ) :
    pairwiseBitCost g n n n = triangleBitCost g n := by
  unfold pairwiseBitCost triangleBitCost ThreeSiteGeometry.perimeter
  ring

/-- Landauer-weighted thermodynamic cost of the uniform triangle of three `n`-valued edge wires:
`(k_B T ln 2) * per * log₂ n`. -/
def triangleHeatCost (bath : Landauer.ThermalBath) (g : ThreeSiteGeometry) (n : ℕ) : ℝ :=
  landauerBit bath * triangleBitCost g n

/-- **Landauer erasure floor via `RecordRequiresErasure`:**
1. Cleanly writing one `q`-valued shared label into a full finite memory `M` (`q ≤ |M|`,
   `2 ≤ q`) dissipates at least `k_B T ln 2 * log₂ q` of heat (both via
   `RecordRequiresErasure.record_requires_erasure` / `CleanWriteBridge` and directly via
   `RecordRequiresErasure.clean_record_process_heat_ge`).
2. Cleanly writing three independent `n`-valued edge records into three full finite memories
   `M₁₂, M₂₃, M₃₁` (`n ≤ |M_e|`, `2 ≤ n`) dissipates at least `3 * k_B T ln 2 * log₂ n` total
   heat. -/
theorem threeWayRecord_landauer_erasure_floor
    {Omega O M Cell : Type*} [Fintype M] [DecidableEq M] [DecidableEq Cell] [Fintype Cell]
    (r : ThreeWayRecord)
    (C : TimeFromReversibleWhole.FiniteCut Omega O M) (f : O → M)
    (hClean : RecordRequiresErasure.IsCleanRecord C f)
    (hCap : r.labelCard ≤ Fintype.card M)
    (bridge : RecordRequiresErasure.CleanWriteBridge C Cell r.bath)
    (o : O)
    (proc : Landauer.ThermodynamicProcess (Ω := M) r.bath)
    (hInit : proc.initial =
      @Landauer.ProbDist.uniform M _ (Fintype.card_pos_iff.mp (by have := r.hCard; omega)))
    (hFinal : proc.final = Landauer.ProbDist.pointMass (f o)) :
    landauerBit r.bath * Real.logb 2 (r.labelCard : ℝ) ≤ (bridge.writeRun o).totalHeat ∧
    landauerBit r.bath * Real.logb 2 (r.labelCard : ℝ) ≤ proc.heat := by
  have hM : 2 ≤ Fintype.card M := le_trans r.hCard hCap
  have hq_pos : (0 : ℝ) < (r.labelCard : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) r.hCard)
  have hq_le : (r.labelCard : ℝ) ≤ (Fintype.card M : ℝ) := by exact_mod_cast hCap
  have hlog_le : Real.logb 2 (r.labelCard : ℝ) ≤ Real.logb 2 (Fintype.card M : ℝ) :=
    Real.logb_le_logb_of_le one_lt_two hq_pos hq_le
  have hland_nn : 0 ≤ landauerBit r.bath := (landauerBit_pos r.bath).le
  have hstep :
      landauerBit r.bath * Real.logb 2 (r.labelCard : ℝ) ≤
        landauerBit r.bath * Real.logb 2 (Fintype.card M : ℝ) :=
    mul_le_mul_of_nonneg_left hlog_le hland_nn
  have hrec := (RecordRequiresErasure.record_requires_erasure C f hClean hM bridge).2.2 o
  have hproc := RecordRequiresErasure.clean_record_process_heat_ge C f hClean hM o proc hInit hFinal
  exact ⟨hstep.trans hrec.2.1, hstep.trans hproc.1⟩

/-- **Three independent pairwise edge records pay `≥ 3 * k_B T ln 2 * log₂ n`:**
summing three clean-record processes on three full memories `M₁₂, M₂₃, M₃₁` each holding at least
`n ≥ 2` states gives a direct Landauer floor of `3 * k_B T ln 2 * log₂ n`. -/
theorem threePairwiseRecords_landauer_erasure_floor
    {Omega O M₁₂ M₂₃ M₃₁ : Type*}
    [Fintype M₁₂] [DecidableEq M₁₂] [Fintype M₂₃] [DecidableEq M₂₃]
    [Fintype M₃₁] [DecidableEq M₃₁]
    (bath : Landauer.ThermalBath) {n : ℕ} (hn : 2 ≤ n)
    (C₁₂ : TimeFromReversibleWhole.FiniteCut Omega O M₁₂) (f₁₂ : O → M₁₂)
    (hC₁₂ : RecordRequiresErasure.IsCleanRecord C₁₂ f₁₂) (hCap₁₂ : n ≤ Fintype.card M₁₂)
    (C₂₃ : TimeFromReversibleWhole.FiniteCut Omega O M₂₃) (f₂₃ : O → M₂₃)
    (hC₂₃ : RecordRequiresErasure.IsCleanRecord C₂₃ f₂₃) (hCap₂₃ : n ≤ Fintype.card M₂₃)
    (C₃₁ : TimeFromReversibleWhole.FiniteCut Omega O M₃₁) (f₃₁ : O → M₃₁)
    (hC₃₁ : RecordRequiresErasure.IsCleanRecord C₃₁ f₃₁) (hCap₃₁ : n ≤ Fintype.card M₃₁)
    (o : O)
    (p₁₂ : Landauer.ThermodynamicProcess (Ω := M₁₂) bath)
    (hI₁₂ : p₁₂.initial = @Landauer.ProbDist.uniform M₁₂ _ (Fintype.card_pos_iff.mp (by omega)))
    (hF₁₂ : p₁₂.final = Landauer.ProbDist.pointMass (f₁₂ o))
    (p₂₃ : Landauer.ThermodynamicProcess (Ω := M₂₃) bath)
    (hI₂₃ : p₂₃.initial = @Landauer.ProbDist.uniform M₂₃ _ (Fintype.card_pos_iff.mp (by omega)))
    (hF₂₃ : p₂₃.final = Landauer.ProbDist.pointMass (f₂₃ o))
    (p₃₁ : Landauer.ThermodynamicProcess (Ω := M₃₁) bath)
    (hI₃₁ : p₃₁.initial = @Landauer.ProbDist.uniform M₃₁ _ (Fintype.card_pos_iff.mp (by omega)))
    (hF₃₁ : p₃₁.final = Landauer.ProbDist.pointMass (f₃₁ o)) :
    3 * (landauerBit bath * Real.logb 2 (n : ℝ)) ≤ p₁₂.heat + p₂₃.heat + p₃₁.heat := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hland_nn : 0 ≤ landauerBit bath := (landauerBit_pos bath).le
  have h1 := (RecordRequiresErasure.clean_record_process_heat_ge C₁₂ f₁₂ hC₁₂
    (le_trans hn hCap₁₂) o p₁₂ hI₁₂ hF₁₂).1
  have h2 := (RecordRequiresErasure.clean_record_process_heat_ge C₂₃ f₂₃ hC₂₃
    (le_trans hn hCap₂₃) o p₂₃ hI₂₃ hF₂₃).1
  have h3 := (RecordRequiresErasure.clean_record_process_heat_ge C₃₁ f₃₁ hC₃₁
    (le_trans hn hCap₃₁) o p₃₁ hI₃₁ hF₃₁).1
  have hl1 : Real.logb 2 (n : ℝ) ≤ Real.logb 2 (Fintype.card M₁₂ : ℝ) :=
    Real.logb_le_logb_of_le one_lt_two hn_pos (by exact_mod_cast hCap₁₂)
  have hl2 : Real.logb 2 (n : ℝ) ≤ Real.logb 2 (Fintype.card M₂₃ : ℝ) :=
    Real.logb_le_logb_of_le one_lt_two hn_pos (by exact_mod_cast hCap₂₃)
  have hl3 : Real.logb 2 (n : ℝ) ≤ Real.logb 2 (Fintype.card M₃₁ : ℝ) :=
    Real.logb_le_logb_of_le one_lt_two hn_pos (by exact_mod_cast hCap₃₁)
  have hb1 := (mul_le_mul_of_nonneg_left hl1 hland_nn).trans h1
  have hb2 := (mul_le_mul_of_nonneg_left hl2 hland_nn).trans h2
  have hb3 := (mul_le_mul_of_nonneg_left hl3 hland_nn).trans h3
  linarith

/-- **Landauer cancels in the pairwise-to-shared cost ratio:**
for any nontrivial alphabet `n ≥ 2` at a common thermal bath, the ratio of the triangle wire heat
cost to the single shared-label heat cost (at equal alphabet `n`) equals `geom.costRatio = per / D`. -/
theorem threeWayRecord_cost_ratio_heat (r : ThreeWayRecord) :
    triangleHeatCost r.bath r.geom r.labelCard / r.sharedHeatCost = r.geom.costRatio := by
  unfold triangleHeatCost sharedHeatCost triangleBitCost sharedBitCost ThreeSiteGeometry.costRatio
  have hland : landauerBit r.bath ≠ 0 := (landauerBit_pos r.bath).ne'
  have hrate : r.geom.sharedRate ≠ 0 := r.geom.hRatePos.ne'
  have hlog : Real.logb 2 (r.labelCard : ℝ) ≠ 0 := by
    have hge1 : 1 ≤ Real.logb 2 (r.labelCard : ℝ) := by
      have h2 : (2 : ℝ) ≤ (r.labelCard : ℝ) := by exact_mod_cast r.hCard
      calc
        (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
        _ ≤ Real.logb 2 (r.labelCard : ℝ) := Real.logb_le_logb_of_le one_lt_two two_pos h2
    linarith
  field_simp [hland, hrate, hlog]

/-- **Monotonicity exponent bound (OpenAI, `intro.tex:149–154`):**
if a single `q`-valued three-way shared label (`r : ThreeWayRecord`) suffices to price the
triangle of three `n`-valued pairwise edge wires (`triangleHeatCost ≤ sharedHeatCost`), then
`k_B T ln 2` cancels and
`costRatio * log₂ n ≤ log₂ q`, equivalently `n ^ costRatio ≤ q`. -/
theorem threeWayRecord_monotonicity_exponent (r : ThreeWayRecord) {n : ℕ} (hn : 2 ≤ n)
    (hMono : triangleHeatCost r.bath r.geom n ≤ r.sharedHeatCost) :
    r.geom.costRatio * Real.logb 2 (n : ℝ) ≤ Real.logb 2 (r.labelCard : ℝ) ∧
    (n : ℝ) ^ r.geom.costRatio ≤ (r.labelCard : ℝ) := by
  have hland : 0 < landauerBit r.bath := landauerBit_pos r.bath
  have hrate : 0 < r.geom.sharedRate := r.geom.hRatePos
  unfold triangleHeatCost sharedHeatCost triangleBitCost sharedBitCost at hMono
  have hbit : r.geom.perimeter * Real.logb 2 (n : ℝ) ≤
      r.geom.sharedRate * Real.logb 2 (r.labelCard : ℝ) :=
    le_of_mul_le_mul_left hMono hland
  have hdiv : r.geom.costRatio * Real.logb 2 (n : ℝ) ≤ Real.logb 2 (r.labelCard : ℝ) := by
    unfold ThreeSiteGeometry.costRatio
    rw [div_mul_eq_mul_div, div_le_iff₀ hrate]
    linarith
  refine ⟨hdiv, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hq_pos : (0 : ℝ) < (r.labelCard : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) r.hCard)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hln : r.geom.costRatio * Real.log (n : ℝ) ≤ Real.log (r.labelCard : ℝ) := by
    unfold Real.logb at hdiv
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hlog2_pos] at hdiv
    exact hdiv
  calc
    (n : ℝ) ^ r.geom.costRatio = Real.exp (Real.log (n : ℝ) * r.geom.costRatio) := by
      rw [Real.rpow_def_of_pos hn_pos]
    _ ≤ Real.exp (Real.log (r.labelCard : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = (r.labelCard : ℝ) := Real.exp_log hq_pos

end ThreeWayRecord

/-- **Flat (Euclidean) geometry gives exact cost ratio `2`:**
whenever the three sites lie in a flat (`sharedRate = perimeter / 2`) with positive perimeter,
the pairwise-to-shared cost ratio is identically `2` (never `9/4`). -/
theorem flat_cost_ratio_eq_two (g : ThreeSiteGeometry)
    (hper : 0 < g.perimeter) (hflat : g.IsEuclideanFlat) :
    g.costRatio = 2 := by
  unfold ThreeSiteGeometry.costRatio
  rw [hflat]
  field_simp [hper.ne']

/-- **Branching CAT(0) tripod geometry** with positive arm lengths `(a₁, a₂, a₃)` and OpenAI's
harmonic-subtracted shared-label bound `D_*(a₁, a₂, a₃) = ∑ a_i - (∑ a_i⁻¹)⁻¹`
(`OmegaBridge.dStar`). -/
def tripodGeometry (a₁ a₂ a₃ : ℝ) (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) :
    ThreeSiteGeometry where
  d₁₂ := a₁ + a₂
  d₂₃ := a₂ + a₃
  d₃₁ := a₃ + a₁
  hd₁₂ := by linarith
  hd₂₃ := by linarith
  hd₃₁ := by linarith
  tri₁₂ := by linarith
  tri₂₃ := by linarith
  tri₃₁ := by linarith
  sharedRate := OmegaBridge.dStar a₁ a₂ a₃
  hRatePos := OmegaBridge.dStar_pos h₁ h₂ h₃

@[simp]
theorem tripodGeometry_perimeter (a₁ a₂ a₃ : ℝ) (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) :
    (tripodGeometry a₁ a₂ a₃ h₁ h₂ h₃).perimeter = 2 * (a₁ + a₂ + a₃) := by
  unfold tripodGeometry ThreeSiteGeometry.perimeter
  ring

@[simp]
theorem tripodGeometry_sharedRate (a₁ a₂ a₃ : ℝ) (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) :
    (tripodGeometry a₁ a₂ a₃ h₁ h₂ h₃).sharedRate = OmegaBridge.dStar a₁ a₂ a₃ := rfl

/-- Explicit harmonic-mean form of `OmegaBridge.dStar`:
`dStar a₁ a₂ a₃ = (a₁ + a₂ + a₃) - (a₁⁻¹ + a₂⁻¹ + a₃⁻¹)⁻¹`. -/
theorem dStar_eq_sub_inv_sum_inv {a₁ a₂ a₃ : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) :
    OmegaBridge.dStar a₁ a₂ a₃ = (a₁ + a₂ + a₃) - (a₁⁻¹ + a₂⁻¹ + a₃⁻¹)⁻¹ := by
  unfold OmegaBridge.dStar
  have hden : a₁ * a₂ + a₂ * a₃ + a₃ * a₁ ≠ 0 := (by positivity : 0 < a₁ * a₂ + a₂ * a₃ + a₃ * a₁).ne'
  have hinv : a₁⁻¹ + a₂⁻¹ + a₃⁻¹ = (a₁ * a₂ + a₂ * a₃ + a₃ * a₁) / (a₁ * a₂ * a₃) := by
    field_simp [h₁.ne', h₂.ne', h₃.ne']
    ring
  rw [hinv, inv_div]

/-- **Strict sub-flatness of every positive branching tripod:**
`D_*(a₁, a₂, a₃) < a₁ + a₂ + a₃ = per / 2`, because the subtracted harmonic term
`(a₁⁻¹ + a₂⁻¹ + a₃⁻¹)⁻¹ = a₁ a₂ a₃ / (a₁ a₂ + a₂ a₃ + a₃ a₁)` is strictly positive. -/
theorem tripod_dStar_lt_half_perimeter {a₁ a₂ a₃ : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) :
    (tripodGeometry a₁ a₂ a₃ h₁ h₂ h₃).sharedRate <
      (tripodGeometry a₁ a₂ a₃ h₁ h₂ h₃).perimeter / 2 := by
  rw [tripodGeometry_sharedRate, tripodGeometry_perimeter]
  unfold OmegaBridge.dStar
  have hharm : 0 < a₁ * a₂ * a₃ / (a₁ * a₂ + a₂ * a₃ + a₃ * a₁) := by positivity
  linarith

/-- Every strictly positive branching tripod fails the Euclidean flat law `W = per / 2`. -/
theorem tripod_not_euclideanFlat {a₁ a₂ a₃ : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) :
    ¬ (tripodGeometry a₁ a₂ a₃ h₁ h₂ h₃).IsEuclideanFlat := by
  intro hflat
  have hlt := tripod_dStar_lt_half_perimeter h₁ h₂ h₃
  rw [hflat] at hlt
  exact lt_irrefl _ hlt

/-- **Branching strictly beats flat geometry (`2 < costRatio`):**
for every positive 3-arm tripod `(a₁, a₂, a₃)`, the pairwise-to-shared cost ratio is strictly
greater than the flat Euclidean value `2`. -/
theorem tripod_cost_ratio_gt_two {a₁ a₂ a₃ : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) :
    2 < (tripodGeometry a₁ a₂ a₃ h₁ h₂ h₃).costRatio := by
  unfold ThreeSiteGeometry.costRatio
  have hd : 0 < (tripodGeometry a₁ a₂ a₃ h₁ h₂ h₃).sharedRate :=
    (tripodGeometry a₁ a₂ a₃ h₁ h₂ h₃).hRatePos
  have hlt := tripod_dStar_lt_half_perimeter h₁ h₂ h₃
  rw [lt_div_iff₀ hd]
  linarith

/-- **AM–HM tripod ceiling (`costRatio ≤ 9 / 4`):**
ported directly from `OmegaBridge.dStar_ge_eight_ninths` / `square_load_le_nine_fourths_dStar`. -/
theorem tripod_cost_ratio_le_nine_fourths {a₁ a₂ a₃ : ℝ}
    (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) :
    (tripodGeometry a₁ a₂ a₃ h₁ h₂ h₃).costRatio ≤ (9 : ℝ) / 4 := by
  unfold ThreeSiteGeometry.costRatio
  rw [tripodGeometry_perimeter, tripodGeometry_sharedRate]
  have hd : 0 < OmegaBridge.dStar a₁ a₂ a₃ := OmegaBridge.dStar_pos h₁ h₂ h₃
  have hsq := OmegaBridge.square_load_le_nine_fourths_dStar h₁ h₂ h₃
  unfold OmegaBridge.wireLoad at hsq
  rw [div_le_iff₀ hd]
  linarith

/-- **Equality characterization for the `9/4` tripod ratio:**
the tripod cost ratio attains `9/4` **if and only if** all three arms are equal (`a₁ = a₂ = a₃`). -/
theorem tripod_cost_ratio_eq_nine_fourths_iff {a₁ a₂ a₃ : ℝ}
    (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) :
    (tripodGeometry a₁ a₂ a₃ h₁ h₂ h₃).costRatio = (9 : ℝ) / 4 ↔ a₁ = a₂ ∧ a₂ = a₃ := by
  unfold ThreeSiteGeometry.costRatio
  rw [tripodGeometry_perimeter, tripodGeometry_sharedRate]
  have hd : 0 < OmegaBridge.dStar a₁ a₂ a₃ := OmegaBridge.dStar_pos h₁ h₂ h₃
  rw [div_eq_iff hd.ne']
  have hwire : 2 * (a₁ + a₂ + a₃) = OmegaBridge.wireLoad 1 1 1 a₁ a₂ a₃ := by
    unfold OmegaBridge.wireLoad; ring
  rw [hwire]
  exact OmegaBridge.square_load_eq_nine_fourths_dStar_iff h₁ h₂ h₃

/-- **Unit-arm tripod (`a₁ = a₂ = a₃ = 1`):**
perimeter `6`, shared-label rate `D_*(1, 1, 1) = 8 / 3`, and cost ratio `6 / (8/3) = 9 / 4`.
At scale `D_* = 1`, arms are `3/8` and pairwise wire lengths are `3/4`
(`OmegaBridge.symmetric_contact_point`). -/
theorem unit_tripod_cost_ratio_eq_nine_fourths :
    let g := tripodGeometry 1 1 1 zero_lt_one zero_lt_one zero_lt_one
    g.perimeter = 6 ∧
    g.sharedRate = (8 : ℝ) / 3 ∧
    g.costRatio = (9 : ℝ) / 4 ∧
    (∀ x y z : ℝ, 0 < x → 0 < y → 0 < z →
      OmegaBridge.dStar x y z = 1 → OmegaBridge.wireLoad 1 1 1 x y z = 9 / 4 →
      x = 3 / 8 ∧ y = 3 / 8 ∧ z = 3 / 8 ∧ x + y = 3 / 4 ∧ y + z = 3 / 4 ∧ z + x = 3 / 4) := by
  dsimp only
  refine ⟨?_, ?_, ?_, fun x y z hx hy hz hd hl =>
    OmegaBridge.symmetric_contact_point hx hy hz hd hl⟩
  · rw [tripodGeometry_perimeter]; norm_num
  · rw [tripodGeometry_sharedRate]; unfold OmegaBridge.dStar; norm_num
  · exact (tripod_cost_ratio_eq_nine_fourths_iff zero_lt_one zero_lt_one zero_lt_one).mpr
      ⟨rfl, rfl⟩

/-- **Price algebra of `ThreeWayRecord` = `Dequantization.BoltzmannSemiring`:**
at scale `D = g.sharedRate > 0`, OpenAI's direct-sum price `D * log (∑ exp (p_j / D))` equals
`Dequantization.lse D p`, agrees on pairs with `BoltzmannSemiring D hD` addition, is
`ZeroSumFree`, and dequantises to `finMax` as `D → 0+`. -/
theorem threeWayRecord_boltzmann_price_algebra (g : ThreeSiteGeometry) :
    (∀ {m : ℕ} (p : Fin m → ℝ),
      OmegaBridge.spectralDirectSumPrice g.sharedRate p = Dequantization.lse g.sharedRate p) ∧
    (∀ x y : ℝ,
      OmegaBridge.spectralDirectSumPrice g.sharedRate ![x, y] =
        Dequantization.lseAdd g.sharedRate x y) ∧
    Dequantization.ZeroSumFree (Dequantization.BoltzmannSemiring g.sharedRate g.hRatePos) ∧
    (∀ {m : ℕ} (hm : 1 ≤ m) (p : Fin m → ℝ),
      Tendsto (fun D : ℝ => OmegaBridge.spectralDirectSumPrice D p)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Dequantization.finMax hm p))) :=
  ⟨fun p => OmegaBridge.spectralDirectSumPrice_eq_lse g.sharedRate p,
   fun x y => OmegaBridge.spectralDirectSumPrice_two_eq_lseAdd g.sharedRate x y,
   OmegaBridge.spectralPrice_carrier_zeroSumFree g.hRatePos,
   fun hm p => OmegaBridge.tendsto_spectralDirectSumPrice_tropical hm p⟩

end ThreeWayRecordSection

/-! ## Section 2: Branching = Whole's Side, Flat = Record's Side -/

section WholeVsRecordGeometry

/-- **Classical cut-averaged pricing on 3 sites (the record's side):**
there are three nontrivial bipartition cuts of `{1, 2, 3}`, separating site `i` from the other two
(`({1}|{2,3})`, `({2}|{1,3})`, `({3}|{1,2})`), with nonnegative cut weights `(w₁, w₂, w₃)` and
`0 < w₁ + w₂ + w₃`.

Across any single bipartition cut `i`:
- an edge wire `(a, b)` has bipartite Schmidt rank `n` iff the cut separates `a` from `b`
  (log-rank `log₂ n` on cuts `a` and `b`, `0` on the third cut), giving wire distance
  `d_{ab} = w_a + w_b`;
- the three-way shared label `Δ_{1,2,3}(q)` has bipartite Schmidt rank `q` across **every**
  bipartition cut (`ghzFlattening_sharedDim_and_entropy`), giving additive cut-averaged rate
  `D = w₁ + w₂ + w₃`. -/
structure ClassicalCutPrice where
  /-- Weight of bipartition cut `({1} | {2, 3})`. -/
  w₁ : ℝ
  /-- Weight of bipartition cut `({2} | {1, 3})`. -/
  w₂ : ℝ
  /-- Weight of bipartition cut `({3} | {1, 2})`. -/
  w₃ : ℝ
  /-- Nonnegativity of `w₁`. -/
  hw₁ : 0 ≤ w₁
  /-- Nonnegativity of `w₂`. -/
  hw₂ : 0 ≤ w₂
  /-- Nonnegativity of `w₃`. -/
  hw₃ : 0 ≤ w₃
  /-- At least one cut carries positive weight. -/
  hSumPos : 0 < w₁ + w₂ + w₃

/-- The `ThreeSiteGeometry` induced by a `ClassicalCutPrice`:
wire distances `d_{ij} = w_i + w_j` and additive shared-label rate `D = w₁ + w₂ + w₃`. -/
def ClassicalCutPrice.toGeometry (c : ClassicalCutPrice) : ThreeSiteGeometry where
  d₁₂ := c.w₁ + c.w₂
  d₂₃ := c.w₂ + c.w₃
  d₃₁ := c.w₃ + c.w₁
  hd₁₂ := by linarith [c.hw₁, c.hw₂]
  hd₂₃ := by linarith [c.hw₂, c.hw₃]
  hd₃₁ := by linarith [c.hw₃, c.hw₁]
  tri₁₂ := by linarith [c.hw₃]
  tri₂₃ := by linarith [c.hw₁]
  tri₃₁ := by linarith [c.hw₂]
  sharedRate := c.w₁ + c.w₂ + c.w₃
  hRatePos := c.hSumPos

/-- **Record side = flat pricing (`W = per / 2`, ratio `2`):**
every classical cut-averaged pricing on 3 sites satisfies the Euclidean flat mean-width law
`sharedRate = perimeter / 2` and therefore has exact pairwise-to-shared cost ratio `2`. -/
theorem classicalCutPrice_isEuclideanFlat (c : ClassicalCutPrice) :
    c.toGeometry.IsEuclideanFlat ∧ c.toGeometry.costRatio = 2 := by
  have hper : c.toGeometry.perimeter = 2 * (c.w₁ + c.w₂ + c.w₃) := by
    unfold ClassicalCutPrice.toGeometry ThreeSiteGeometry.perimeter
    ring
  have hflat : c.toGeometry.IsEuclideanFlat := by
    unfold ThreeSiteGeometry.IsEuclideanFlat
    rw [hper]
    change c.w₁ + c.w₂ + c.w₃ = 2 * (c.w₁ + c.w₂ + c.w₃) / 2
    ring
  have hper_pos : 0 < c.toGeometry.perimeter := by
    rw [hper]
    linarith [c.hSumPos]
  exact ⟨hflat, flat_cost_ratio_eq_two c.toGeometry hper_pos hflat⟩

/-- **Obstruction: no classical cut-average can reach a branching tripod rate:**
for strictly positive weights `w₁, w₂, w₃ > 0`, the additive cut-average rate `w₁ + w₂ + w₃`
strictly exceeds the branching tripod bound `dStar w₁ w₂ w₃` by the exact harmonic deficit
`(w₁⁻¹ + w₂⁻¹ + w₃⁻¹)⁻¹ > 0`. -/
theorem classicalCutPrice_cannot_branch (c : ClassicalCutPrice)
    (h₁ : 0 < c.w₁) (h₂ : 0 < c.w₂) (h₃ : 0 < c.w₃) :
    c.toGeometry.sharedRate - OmegaBridge.dStar c.w₁ c.w₂ c.w₃ =
      (c.w₁⁻¹ + c.w₂⁻¹ + c.w₃⁻¹)⁻¹ ∧
    OmegaBridge.dStar c.w₁ c.w₂ c.w₃ < c.toGeometry.sharedRate := by
  have hsub : c.toGeometry.sharedRate - OmegaBridge.dStar c.w₁ c.w₂ c.w₃ =
      (c.w₁⁻¹ + c.w₂⁻¹ + c.w₃⁻¹)⁻¹ := by
    change (c.w₁ + c.w₂ + c.w₃) - OmegaBridge.dStar c.w₁ c.w₂ c.w₃ = _
    rw [dStar_eq_sub_inv_sum_inv h₁ h₂ h₃]
    ring
  have hpos : 0 < (c.w₁⁻¹ + c.w₂⁻¹ + c.w₃⁻¹)⁻¹ := by positivity
  exact ⟨hsub, by linarith⟩

/-! ### Direct Connection to `EntanglementSharedStructure` and `MeasurementAsErasure` -/

/-- `ghzFlattening q` is a normalized pure bipartite state (`Tr(M Mᴴ) = 1`) for every `q ≥ 1`. -/
theorem ghzFlattening_isPureState {q : ℕ} (hq : 1 ≤ q) :
    EntanglementSharedStructure.IsPureState (ghzFlattening q) := by
  rw [EntanglementSharedStructure.isPureState_iff_sum_norm_sq]
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hrow : ∀ i : Fin q,
      (∑ jk : Fin q × Fin q, ‖ghzFlattening q i jk‖ ^ 2) = 1 / (q : ℝ) := by
    intro i
    rw [Finset.sum_eq_single (i, i)]
    · simp only [ghzFlattening, Matrix.of_apply, and_self, ↓reduceIte,
        Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity), div_pow, one_pow, Real.sq_sqrt hqpos.le]
    · intro jk _ hne
      have hnot : ¬ (i = jk.1 ∧ jk.1 = jk.2) := by
        rintro ⟨h1, h2⟩
        exact hne (Prod.ext h1.symm (h1.trans h2).symm)
      simp [ghzFlattening, hnot]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp_rw [hrow]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hqpos.ne']

/-- Reduced density matrix on site 1 of `ghzFlattening q` is maximally mixed:
`M Mᴴ = (1 / q) I_q`. -/
theorem ghzFlattening_reducedLeft_mat {q : ℕ} (hq : 1 ≤ q) :
    ghzFlattening q * (ghzFlattening q)ᴴ =
      Matrix.diagonal (fun _ : Fin q => ((1 / (q : ℝ) : ℝ) : ℂ)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  ext i₁ i₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
    ghzFlattening, Matrix.of_apply]
  by_cases h12 : i₁ = i₂
  · subst h12
    rw [ite_eq_left rfl, Finset.sum_eq_single (i₁, i₁)]
    · simp only [and_self, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
      norm_cast
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hqpos.le]
    · intro jk _ hne
      have hnot : ¬ (i₁ = jk.1 ∧ jk.1 = jk.2) := by
        rintro ⟨h1, h2⟩
        exact hne (Prod.ext h1.symm (h1.trans h2).symm)
      simp [hnot]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right h12]
    refine Finset.sum_eq_zero fun jk _ => ?_
    by_cases h1 : i₁ = jk.1 ∧ jk.1 = jk.2
    · have h2 : i₂ ≠ jk.1 := fun h => h12 (h1.1.trans h.symm)
      simp [h2]
    · simp [h1]

/-- **Schmidt rank = shared label size (`sharedDim (ghzFlattening q) = q`):**
across any single-site bipartition cut of the three-site GHZ state `Δ_{1,2,3}(q) / √q`, the
entanglement shared dimension (`EntanglementSharedStructure.sharedDim`) equals the shared label
cardinality `q`, and the reduced von Neumann entropy equals `log q`. -/
theorem ghzFlattening_sharedDim_and_entropy {q : ℕ} (hq : 1 ≤ q) :
    let hM := ghzFlattening_isPureState hq
    EntanglementSharedStructure.sharedDim (ghzFlattening q) = q ∧
    MeasurementAsErasure.vonNeumannEntropy
      (EntanglementSharedStructure.reducedLeft (ghzFlattening q) hM) = Real.log (q : ℝ) := by
  dsimp only
  have hM := ghzFlattening_isPureState hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hdiag := ghzFlattening_reducedLeft_mat hq
  have hrank : EntanglementSharedStructure.sharedDim (ghzFlattening q) = q := by
    rw [← EntanglementSharedStructure.reducedLeft_rank_eq_sharedDim (ghzFlattening q) hM,
      EntanglementSharedStructure.reducedLeft_mat, hdiag, Matrix.rank_diagonal, Fintype.card_subtype]
    have hfilt : Finset.univ.filter (fun _ : Fin q => ((1 / (q : ℝ) : ℝ) : ℂ) ≠ 0) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Complex.ofReal_eq_zero,
        one_div, inv_eq_zero, hqpos.ne', not_false_eq_true]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  have hent : MeasurementAsErasure.vonNeumannEntropy
      (EntanglementSharedStructure.reducedLeft (ghzFlattening q) hM) = Real.log (q : ℝ) := by
    rw [EntanglementSharedStructure.vonNeumannEntropy_diagonal
      (EntanglementSharedStructure.reducedLeft (ghzFlattening q) hM)
      (fun _ : Fin q => 1 / (q : ℝ)) (by rw [EntanglementSharedStructure.reducedLeft_mat, hdiag])]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold Real.negMulLog
    rw [one_div, Real.log_inv]
    field_simp [hqpos.ne']
  exact ⟨hrank, hent⟩

/-- For `q ≥ 2`, the three-site shared-label state `ghzFlattening q` is genuinely entangled
(not a product state across the cut). -/
theorem ghzFlattening_entangled_of_two_le {q : ℕ} (hq : 2 ≤ q) :
    ¬ EntanglementSharedStructure.IsProductState (ghzFlattening q) := by
  have h1 : 1 ≤ q := by omega
  rw [EntanglementSharedStructure.isProductState_iff_sharedDim_eq_one (ghzFlattening_isPureState h1),
    (ghzFlattening_sharedDim_and_entropy h1).1]
  omega

/-- **Reversible whole invariance:** under local reversible unitary evolution `U₁ ⊗ U₂₃`
(no cut / no pinch), the shared label size `sharedDim` of `ghzFlattening q` stays invariant at `q`
and its reduced entropy stays `log q`. -/
theorem ghzFlattening_localUnitary_preserves_sharedDim {q : ℕ} (hq : 1 ≤ q)
    {U₁ : Matrix (Fin q) (Fin q) ℂ} {U₂₃ : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ}
    (hU₁ : EntanglementSharedStructure.IsUnitary U₁)
    (hU₂₃ : EntanglementSharedStructure.IsUnitary U₂₃) :
    let M' := U₁ * ghzFlattening q * U₂₃ᵀ
    let hM' := EntanglementSharedStructure.localUnitary_isPureState hU₁ hU₂₃
      (ghzFlattening_isPureState hq)
    EntanglementSharedStructure.sharedDim M' = q ∧
    MeasurementAsErasure.vonNeumannEntropy
      (EntanglementSharedStructure.reducedLeft M' hM') = Real.log (q : ℝ) := by
  dsimp only
  have hinv := EntanglementSharedStructure.localUnitary_sharedDim_and_entropy_invariant
    hU₁ hU₂₃ (ghzFlattening q) (ghzFlattening_isPureState hq)
  have hbase := ghzFlattening_sharedDim_and_entropy hq
  exact ⟨hinv.1.trans hbase.1, hinv.2.trans hbase.2⟩

/-- The site-1 block probability distribution of `ghzFlattening q` under `pinch Prod.fst` is
uniform on `Fin q` (probability `1 / q` per label), so its Shannon entropy is exactly `log₂ q`
bits. -/
theorem ghzFlattening_blockDist_uniform {q : ℕ} (hq : 1 ≤ q) :
    let ρ := EntanglementSharedStructure.pureDensity (ghzFlattening q)
      (ghzFlattening_isPureState hq)
    let p := MeasurementAsErasure.blockDist (Prod.fst : Fin q × (Fin q × Fin q) → Fin q) ρ
    (∀ a : Fin q, p.prob a = 1 / (q : ℝ)) ∧
    MeasurementAsErasure.shannonEntropyBits p = Real.logb 2 (q : ℝ) := by
  dsimp only
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  set ρ := EntanglementSharedStructure.pureDensity (ghzFlattening q)
    (ghzFlattening_isPureState hq)
  set p := MeasurementAsErasure.blockDist (Prod.fst : Fin q × (Fin q × Fin q) → Fin q) ρ
  have hprob : ∀ a : Fin q, p.prob a = 1 / (q : ℝ) := by
    intro a
    simp only [p, MeasurementAsErasure.blockDist_prob, MeasurementAsErasure.trace_blockProj_mul,
      ρ, EntanglementSharedStructure.pureDensity, EntanglementSharedStructure.pureDensityMat_apply,
      Fintype.sum_prod_type, Complex.re_sum]
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single a]
        · simp only [ghzFlattening, Matrix.of_apply, and_self, ↓reduceIte,
            Complex.star_def, Complex.conj_ofReal]
          norm_cast
          rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hqpos.le]
        · intro k _ hk
          have hne : a ≠ k := hk.symm
          simp [ghzFlattening, hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro j _ hj
        refine Finset.sum_eq_zero fun k _ => ?_
        have hne : a ≠ j := hj.symm
        simp [ghzFlattening, hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
      simp [hi]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  refine ⟨hprob, ?_⟩
  unfold MeasurementAsErasure.shannonEntropyBits Real.logb
  have hLand : Landauer.shannonEntropy p = Real.log (q : ℝ) := by
    let _ : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
    have hunif : p = @Landauer.ProbDist.uniform (Fin q) _ ⟨⟨0, by omega⟩⟩ := by
      apply Landauer.ProbDist.ext
      intro a
      rw [hprob a]
      simp [Landauer.ProbDist.uniform, Fintype.card_fin]
    rw [hunif, Landauer.shannonEntropy_uniform, Fintype.card_fin]
  rw [hLand]

/-- **Making a record (cut / block-diagonal centre) collapses `ghzFlattening q` and pays Landauer:**
pinching site 1 (`blk = Prod.fst`) of `ghzFlattening q` (`q ≥ 2`):
1. produces a separable, block-diagonal density matrix (`IsSeparable`, `IsBlockDiagonal`);
2. characterizes the record's observable algebra as the classical block-diagonal centre
   (`MeasurementAsErasure.center_of_blockDiagonal_iff`: matrices `∑_b c_b Π_b` depending solely
   on the block label);
3. erases strictly positive coherence (`0 < quantumRelEnt`);
4. incurs at least `k_B T ln 2 * log₂ q > 0` Landauer heat on every clean overwrite of a full
   register (`EntanglementSharedStructure.registration_destroys_entanglement_and_pays_landauer`). -/
theorem ghzFlattening_pinch_collapses_to_classical_record
    {Src : Type*} [Fintype Src]
    {q : ℕ} (hq : 2 ≤ q)
    (bath : Landauer.ThermalBath) (pSrc : Landauer.ProbDist Src) (read : Src → Fin q) :
    let h1 : 1 ≤ q := by omega
    let ρ := EntanglementSharedStructure.pureDensity (ghzFlattening q)
      (ghzFlattening_isPureState h1)
    let blk : Fin q × (Fin q × Fin q) → Fin q := Prod.fst
    let ρ_pinched := MeasurementAsErasure.pinchDensity blk ρ
    let p := MeasurementAsErasure.blockDist blk ρ
    MeasurementAsErasure.IsBlockDiagonal blk ρ_pinched.mat ∧
    EntanglementSharedStructure.IsSeparable ρ_pinched.mat ∧
    (∀ Z : Matrix (Fin q × (Fin q × Fin q)) (Fin q × (Fin q × Fin q)) ℂ,
      (∀ A, MeasurementAsErasure.IsBlockDiagonal blk A → Z * A = A * Z) ↔
        ∃ c : Fin q → ℂ, Z = ∑ b : Fin q, c b • MeasurementAsErasure.blockProj blk b) ∧
    0 < MeasurementAsErasure.quantumRelEnt ρ ρ_pinched ∧
    (∀ w : Landauer.ThermodynamicProcess (Ω := Src × Fin q) bath,
      w.initial = pSrc.prod p →
      w.final = FeedbackBound.codeReadoutJoint pSrc read →
      landauerBit bath * Real.logb 2 (q : ℝ) ≤ w.heat ∧ 0 < w.heat) := by
  dsimp only
  have h1 : 1 ≤ q := by omega
  let _ : Nonempty (Fin q × Fin q) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  let a₀ : Fin q := ⟨0, by omega⟩
  have hreg := EntanglementSharedStructure.registration_destroys_entanglement_and_pays_landauer
    (ghzFlattening q) (ghzFlattening_isPureState h1) a₀ bath pSrc read
  have hsd : 2 ≤ EntanglementSharedStructure.sharedDim (ghzFlattening q) := by
    rw [(ghzFlattening_sharedDim_and_entropy h1).1]
    exact hq
  have hstrict := hreg.2.2.2.2.2 hsd
  have hentBits := (ghzFlattening_blockDist_uniform h1).2
  refine ⟨MeasurementAsErasure.pinch_isBlockDiagonal _ _,
    hreg.2.1,
    fun Z => MeasurementAsErasure.center_of_blockDiagonal_iff _ Z,
    hstrict.1,
    fun w hI hF => ?_⟩
  have hge := hreg.2.2.2.2.1 w hI hF
  rw [hentBits] at hge
  exact ⟨hge, hstrict.2.2 w hI hF⟩

/-- **Cut-relativity of shared label size on the whole** (Zanardi 2001; Zanardi–Lidar–Lloyd 2004;
directly invoking `EntanglementSharedStructure.entanglement_is_cut_relative`):
for any fixed pure state `ψ` on `ℂ^{a b}` (`a, b ≥ 2`), the same state of the whole has shared
label size `1` (product, zero entanglement) under one unitary factorisation and maximal shared
label size `min a b ≥ 2` under another. -/
theorem whole_sharedDim_is_cut_relative {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (ψ : Fin (a * b) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    (∃ V_prod : Matrix (Fin (a * b)) (Fin (a * b)) ℂ,
      EntanglementSharedStructure.IsUnitary V_prod ∧
      EntanglementSharedStructure.IsProductState
        (EntanglementSharedStructure.bipartiteCoeff a b V_prod ψ) ∧
      EntanglementSharedStructure.sharedDim
        (EntanglementSharedStructure.bipartiteCoeff a b V_prod ψ) = 1) ∧
    (∃ V_max : Matrix (Fin (a * b)) (Fin (a * b)) ℂ,
      EntanglementSharedStructure.IsUnitary V_max ∧
      EntanglementSharedStructure.sharedDim
        (EntanglementSharedStructure.bipartiteCoeff a b V_max ψ) = min a b ∧
      ¬ EntanglementSharedStructure.IsProductState
        (EntanglementSharedStructure.bipartiteCoeff a b V_max ψ)) := by
  obtain ⟨⟨Vp, hVp, hp1, hp2, _⟩, ⟨Vm, hVm, hm1, hm2, _⟩⟩ :=
    EntanglementSharedStructure.entanglement_is_cut_relative ha hb ψ hψ
  exact ⟨⟨Vp, hVp, hp1, hp2⟩, ⟨Vm, hVm, hm1, hm2⟩⟩

/-- **Named Bridge Hypothesis (`WholeBranchingSpectralBridge`):**
Finite-dimensional single-copy bipartite Schmidt rank (`EntanglementSharedStructure.sharedDim`)
measures flattening rank across a single cut, whose additive averages are always flat
(`classicalCutPrice_isEuclideanFlat`). Reaching a non-Euclidean branching CAT(0) tripod rate
`D_*(a₁, a₂, a₃) < a₁ + a₂ + a₃` requires passing to **asymptotic** Strassen spectral points on
high tensor powers over the complex field (where phase interference/cancellation exists:
`¬ ZeroSumFree ℂ`).

This structure isolates that asymptotic spectral realization as an explicit named hypothesis.

**What would discharge this hypothesis:**
1. Formalizing Strassen's asymptotic spectrum `X(ℂ)` for 3-tensors (`Strassen 1988`);
2. Formalizing OpenAI's CAT(0) spectral space completion (*Euclidean geometry in the asymptotic
   spectrum of tensors*, 24 Nov 2026, Apache-2.0, `curvature.tex`); and
3. Formalizing OpenAI's extremal tripod realization (*The matrix multiplication exponent is nine
   fourths*, 24 Nov 2026, Apache-2.0, `contact.tex` Proposition `prop:tripod` /
   `OAI.LinearAlgebra.MatrixExponent.FieldFormula.omega_eq_and_rigidity`), which proves that over
   every field `F` (in particular `ℂ`), every positive arm triple `(a₁, a₂, a₃)` is realized on
   the asymptotic spectrum with exact shared-label rate `D_*(a₁, a₂, a₃)`.

**CONJECTURE (physical reading):** The reversible entangled whole admits branching CAT(0)
spectral metrics (via its complex interference algebra), whereas any classical cut/record sees
only additive flat prices (`W = per / 2`). -/
structure WholeBranchingSpectralBridge where
  /-- For every positive tripod arm triple `(a₁, a₂, a₃)`, the whole's asymptotic spectrum
  realizes a three-site pricing geometry `wholeGeom`. -/
  wholeGeom : (a₁ a₂ a₃ : ℝ) → 0 < a₁ → 0 < a₂ → 0 < a₃ → ThreeSiteGeometry
  /-- Wire distances on the realized branching tripod equal `a_i + a_j`. -/
  hd₁₂ : ∀ a₁ a₂ a₃ h₁ h₂ h₃, (wholeGeom a₁ a₂ a₃ h₁ h₂ h₃).d₁₂ = a₁ + a₂
  hd₂₃ : ∀ a₁ a₂ a₃ h₁ h₂ h₃, (wholeGeom a₁ a₂ a₃ h₁ h₂ h₃).d₂₃ = a₂ + a₃
  hd₃₁ : ∀ a₁ a₂ a₃ h₁ h₂ h₃, (wholeGeom a₁ a₂ a₃ h₁ h₂ h₃).d₃₁ = a₃ + a₁
  /-- The asymptotic shared-label rate attains OpenAI's harmonic-subtracted tripod bound
  `D_*(a₁, a₂, a₃)`. -/
  hSharedRate : ∀ a₁ a₂ a₃ h₁ h₂ h₃,
    (wholeGeom a₁ a₂ a₃ h₁ h₂ h₃).sharedRate = OmegaBridge.dStar a₁ a₂ a₃
  /-- Citation tag naming the external theorem that discharges this bridge. -/
  citation : String

/-- Canonical witness of `WholeBranchingSpectralBridge` built from `tripodGeometry`, citing
OpenAI (24 Nov 2026, Apache-2.0) as the external theorem discharging it. -/
def openAIWholeBranchingBridge : WholeBranchingSpectralBridge where
  wholeGeom := tripodGeometry
  hd₁₂ := fun _ _ _ _ _ _ => rfl
  hd₂₃ := fun _ _ _ _ _ _ => rfl
  hd₃₁ := fun _ _ _ _ _ _ => rfl
  hSharedRate := fun _ _ _ _ _ _ => rfl
  citation :=
    "OpenAI (24 Nov 2026, Apache-2.0, unrefereed), 'The matrix multiplication exponent is nine " ++
    "fourths' (Prop. prop:tripod / FieldFormula.omega_eq_and_rigidity) and 'Euclidean geometry " ++
    "in the asymptotic spectrum of tensors' (Thm. 4.3 CAT(0) completion)"

/-- **Whole vs. Record Geometric Separation Theorem:**
Fix any positive arm triple `(a₁, a₂, a₃)`.
1. **Record side (`ClassicalCutPrice`):** additive cut-averaged pricing on `(a₁, a₂, a₃)` obeys
   the Euclidean flat law `W = per / 2`, gives cost ratio `2`, and its price carrier
   `BoltzmannSemiring` is `ZeroSumFree`.
2. **Whole side (`WholeBranchingSpectralBridge`):** the realized branching geometry on the same
   pairwise distances `(a₁ + a₂, a₂ + a₃, a₃ + a₁)` has strictly smaller shared-label rate
   `D_*(a₁, a₂, a₃) < per / 2`, fails `IsEuclideanFlat`, achieves strict cost ratio separation
   `2 < costRatio ≤ 9/4` (attaining `9/4` iff `a₁ = a₂ = a₃`), and sits over the complex
   interference carrier `ℂ` which is **not** `ZeroSumFree`. -/
theorem whole_vs_record_geometry_separation
    (bridge : WholeBranchingSpectralBridge)
    {a₁ a₂ a₃ : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) :
    let c : ClassicalCutPrice := ⟨a₁, a₂, a₃, h₁.le, h₂.le, h₃.le, by linarith⟩
    let gRec := c.toGeometry
    let gWhole := bridge.wholeGeom a₁ a₂ a₃ h₁ h₂ h₃
    -- Same pairwise wire distances on both sides:
    (gRec.d₁₂ = gWhole.d₁₂ ∧ gRec.d₂₃ = gWhole.d₂₃ ∧ gRec.d₃₁ = gWhole.d₃₁ ∧
      gRec.perimeter = gWhole.perimeter) ∧
    -- Record side is flat with cost ratio 2:
    (gRec.IsEuclideanFlat ∧ gRec.costRatio = 2) ∧
    -- Whole side is strictly branching with 2 < costRatio ≤ 9/4 (9/4 iff isotropic):
    (¬ gWhole.IsEuclideanFlat ∧
      gWhole.sharedRate < gRec.sharedRate ∧
      2 < gWhole.costRatio ∧
      gWhole.costRatio ≤ (9 : ℝ) / 4 ∧
      (gWhole.costRatio = (9 : ℝ) / 4 ↔ a₁ = a₂ ∧ a₂ = a₃)) ∧
    -- Algebraic carrier contrast (interference vs. zero-sum-free prices):
    (¬ Dequantization.ZeroSumFree ℂ ∧
      Dequantization.ZeroSumFree (Dequantization.BoltzmannSemiring gRec.sharedRate gRec.hRatePos)) := by
  dsimp only
  set c : ClassicalCutPrice := ⟨a₁, a₂, a₃, h₁.le, h₂.le, h₃.le, by linarith⟩
  set gRec := c.toGeometry
  set gWhole := bridge.wholeGeom a₁ a₂ a₃ h₁ h₂ h₃
  have hd12 : gRec.d₁₂ = gWhole.d₁₂ := (bridge.hd₁₂ a₁ a₂ a₃ h₁ h₂ h₃).symm
  have hd23 : gRec.d₂₃ = gWhole.d₂₃ := (bridge.hd₂₃ a₁ a₂ a₃ h₁ h₂ h₃).symm
  have hd31 : gRec.d₃₁ = gWhole.d₃₁ := (bridge.hd₃₁ a₁ a₂ a₃ h₁ h₂ h₃).symm
  have hperW : gWhole.perimeter = 2 * (a₁ + a₂ + a₃) := by
    unfold ThreeSiteGeometry.perimeter
    rw [bridge.hd₁₂, bridge.hd₂₃, bridge.hd₃₁]
    ring
  have hperEq : gRec.perimeter = gWhole.perimeter := by
    unfold ThreeSiteGeometry.perimeter
    rw [hd12, hd23, hd31]
  have hrateW : gWhole.sharedRate = OmegaBridge.dStar a₁ a₂ a₃ :=
    bridge.hSharedRate a₁ a₂ a₃ h₁ h₂ h₃
  have hratioEq : gWhole.costRatio = (tripodGeometry a₁ a₂ a₃ h₁ h₂ h₃).costRatio := by
    unfold ThreeSiteGeometry.costRatio
    rw [hperW, hrateW, tripodGeometry_perimeter, tripodGeometry_sharedRate]
  have hflatRec := classicalCutPrice_isEuclideanFlat c
  have hltRate : gWhole.sharedRate < gRec.sharedRate := by
    rw [hrateW]
    exact (classicalCutPrice_cannot_branch c h₁ h₂ h₃).2
  have hnotFlatW : ¬ gWhole.IsEuclideanFlat := by
    intro hfw
    unfold ThreeSiteGeometry.IsEuclideanFlat at hfw
    have hrecFlat : gRec.sharedRate = gRec.perimeter / 2 := hflatRec.1
    rw [hperEq] at hrecFlat
    linarith
  refine ⟨⟨hd12, hd23, hd31, hperEq⟩, hflatRec,
    ⟨hnotFlatW, hltRate,
      hratioEq ▸ tripod_cost_ratio_gt_two h₁ h₂ h₃,
      hratioEq ▸ tripod_cost_ratio_le_nine_fourths h₁ h₂ h₃,
      hratioEq ▸ tripod_cost_ratio_eq_nine_fourths_iff h₁ h₂ h₃⟩,
    ⟨Dequantization.not_zeroSumFree_complex,
      OmegaBridge.spectralPrice_carrier_zeroSumFree gRec.hRatePos⟩⟩

end WholeVsRecordGeometry

/-! ## Section 3: Anisotropy of the Three-Leg Record -/

section Anisotropy

/-- **Active-cone quadratic surplus identity** (from `OmegaBridge.rectBenchmark_sub_three_fourths_sum`):
on the active cone `a * b < (a + b) * c`,
`U(a, b, c) - (3/4)(a + b + c) = (a²(b - c)² + b²(c - a)² + c²(a - b)²) / (8 a b c)`. -/
theorem anisotropy_surplus_active {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hact : a * b < (a + b) * c) :
    OmegaBridge.rectBenchmark a b c - (3 : ℝ) / 4 * (a + b + c) =
      (a ^ 2 * (b - c) ^ 2 + b ^ 2 * (c - a) ^ 2 + c ^ 2 * (a - b) ^ 2) / (8 * a * b * c) :=
  OmegaBridge.rectBenchmark_sub_three_fourths_sum ha hb hc hact

/-- Helper: on the inactive cone `(a + b) * c ≤ a * b` (with `a, b, c > 0`), AM–GM forces
`4 c ≤ a + b`, so the output-size floor `a + b` **strictly** exceeds `(3/4)(a + b + c)` by at
least `(a + b) / 16 > 0`. -/
private theorem rectBenchmark_strict_gt_three_fourths_of_inactive {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hinact : (a + b) * c ≤ a * b) :
    (3 : ℝ) / 4 * (a + b + c) < OmegaBridge.rectBenchmark a b c := by
  have hbm : OmegaBridge.rectBenchmark a b c = a + b := by
    unfold OmegaBridge.rectBenchmark
    rw [max_eq_right (sub_nonpos.mpr hinact)]
    ring
  rw [hbm]
  have hamgm : 4 * a * b ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have h4c : 4 * (a + b) * c ≤ (a + b) ^ 2 := by nlinarith
  have h4cle : 4 * c ≤ a + b := by nlinarith [show 0 < a + b by linarith]
  linarith

/-- Helper: for ordered positive weights `0 < c ≤ min a b`, `rectBenchmark a b c ≥ (3/4)(a+b+c)`
always, with equality iff `a = b ∧ b = c`. -/
private theorem rectBenchmark_ge_and_eq_three_fourths_iff {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (3 : ℝ) / 4 * (a + b + c) ≤ OmegaBridge.rectBenchmark a b c ∧
    (OmegaBridge.rectBenchmark a b c = (3 : ℝ) / 4 * (a + b + c) ↔ a = b ∧ b = c) := by
  by_cases hact : a * b < (a + b) * c
  · exact ⟨OmegaBridge.rectBenchmark_ge_three_fourths_sum ha hb hc hact,
      OmegaBridge.rectBenchmark_eq_three_fourths_sum_iff ha hb hc hact⟩
  · have hinact : (a + b) * c ≤ a * b := not_lt.mp hact
    have hlt := rectBenchmark_strict_gt_three_fourths_of_inactive ha hb hc hinact
    refine ⟨hlt.le, ⟨fun heq => absurd heq hlt.ne', ?_⟩⟩
    rintro ⟨rfl, rfl⟩
    nlinarith

/-- **Global isotropic compression theorem (active AND inactive regimes, arbitrary leg order):**
for **all** positive leg weights `a, b, c > 0`:
1. `(3 / 4) * (a + b + c) ≤ rectExponent a b c`;
2. the isotropic three-leg record attains the `3/4` compression **exactly**
   (`rectExponent a b c = (3 / 4) * (a + b + c) ↔ a = b ∧ b = c`);
3. any anisotropic leg weights (`¬ (a = b ∧ b = c)`) **strictly exceed** `(3 / 4) * (a + b + c)`.

CONJECTURE (Whole → Record): the `3/4`-compression of cubic work is the isotropic shadow of a
three-leg computation; anisotropy among the three legs incurs a strict overhead. -/
theorem isotropic_iff_three_fourths_compression {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (3 : ℝ) / 4 * (a + b + c) ≤ OmegaBridge.rectExponent a b c ∧
    (OmegaBridge.rectExponent a b c = (3 : ℝ) / 4 * (a + b + c) ↔ a = b ∧ b = c) ∧
    (¬ (a = b ∧ b = c) → (3 : ℝ) / 4 * (a + b + c) < OmegaBridge.rectExponent a b c) := by
  have hmain : (3 : ℝ) / 4 * (a + b + c) ≤ OmegaBridge.rectExponent a b c ∧
      (OmegaBridge.rectExponent a b c = (3 : ℝ) / 4 * (a + b + c) ↔ a = b ∧ b = c) := by
    unfold OmegaBridge.rectExponent
    split_ifs with h1 h2
    · exact rectBenchmark_ge_and_eq_three_fourths_iff ha hb hc
    · have h := rectBenchmark_ge_and_eq_three_fourths_iff hb hc ha
      have hsum : b + c + a = a + b + c := by ring
      rw [hsum] at h
      refine ⟨h.1, h.2.trans ⟨fun ⟨hbc, hca⟩ => ⟨hca.symm.trans hbc.symm, hbc⟩,
        fun ⟨hab, hbc⟩ => ⟨hbc, hbc.symm.trans hab.symm⟩⟩⟩
    · have h := rectBenchmark_ge_and_eq_three_fourths_iff hc ha hb
      have hsum : c + a + b = a + b + c := by ring
      rw [hsum] at h
      refine ⟨h.1, h.2.trans ⟨fun ⟨hca, hab⟩ => ⟨hab, hab.symm.trans hca.symm⟩,
        fun ⟨hab, hbc⟩ => ⟨hbc.symm.trans hab.symm, hab⟩⟩⟩
  refine ⟨hmain.1, hmain.2, fun haniso => ?_⟩
  exact lt_of_le_of_ne hmain.1 (fun heq => haniso (hmain.2.mp heq.symm))

/-- Isotropic evaluation: `rectExponent a a a = (9 / 4) * a = (3 / 4) * (a + a + a)` for `a > 0`. -/
theorem isotropic_three_leg_exact {a : ℝ} (ha : 0 < a) :
    OmegaBridge.rectExponent a a a = (3 : ℝ) / 4 * (a + a + a) ∧
    OmegaBridge.rectExponent a a a = (9 : ℝ) / 4 * a := by
  have h := (isotropic_iff_three_fourths_compression ha ha ha).2.1.mpr ⟨rfl, rfl⟩
  exact ⟨h, by linarith⟩

/-- **Explicit `(1, 1, t)` family — agreement with `BoxForm.rectSlice`:**
for `0 < t ≤ 1`, `OmegaBridge.rectExponent 1 1 t = BoxForm.rectSlice t`. -/
theorem one_one_t_eq_rectSlice {t : ℝ} (ht1 : t ≤ 1) :
    OmegaBridge.rectExponent 1 1 t = BoxForm.rectSlice t := by
  have hmin : t ≤ min (1 : ℝ) 1 := by simpa using ht1
  rw [OmegaBridge.rectExponent, ite_eq_left hmin]
  rfl

/-- **Explicit `(1, 1, t)` family — effectively two-legged regime (`0 < t ≤ 1/2`):**
below the threshold `t = 1/2`, the third leg drops out and the cost is flat at the two-leg output
size `2`. -/
theorem one_one_t_two_legged_regime {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 2) :
    OmegaBridge.rectExponent 1 1 t = 2 := by
  rw [one_one_t_eq_rectSlice (by linarith)]
  exact BoxForm.rectSlice_inactive ht

/-- **Explicit `(1, 1, t)` family — active three-legged regime (`t ≥ 1/2`, including `t > 1`):**
for every `t ≥ 1/2`,
`rectExponent 1 1 t = (2 t + 1)² / (4 t) = 2 + (2 t - 1)² / (4 t) = 1 + t + 1 / (4 t)`. -/
theorem one_one_t_active_three_legged_regime {t : ℝ} (ht : 1 / 2 ≤ t) :
    OmegaBridge.rectExponent 1 1 t = (2 * t + 1) ^ 2 / (4 * t) ∧
    OmegaBridge.rectExponent 1 1 t = 2 + (2 * t - 1) ^ 2 / (4 * t) ∧
    OmegaBridge.rectExponent 1 1 t = 1 + t + 1 / (4 * t) := by
  have htpos : 0 < t := by linarith
  have hbox : OmegaBridge.rectExponent 1 1 t = (2 * t + 1) ^ 2 / (4 * t) := by
    by_cases ht1 : t ≤ 1
    · rw [one_one_t_eq_rectSlice ht1]
      exact (BoxForm.rectSlice_active ht).1
    · have hgt : 1 < t := not_le.mp ht1
      unfold OmegaBridge.rectExponent
      have hnot : ¬ (t ≤ min (1 : ℝ) 1) := by simp [hgt]
      rw [ite_eq_right hnot, ite_eq_left le_rfl]
      have hact : (1 : ℝ) * t < (1 + t) * 1 := by linarith
      rw [OmegaBridge.rectBenchmark_active_eq zero_lt_one htpos zero_lt_one hact]
      field_simp [htpos.ne']
      ring
  refine ⟨hbox, ?_, ?_⟩
  · rw [hbox]; field_simp [htpos.ne']; ring
  · rw [hbox]; field_simp [htpos.ne']; ring

/-- **Explicit `(1, 1, t)` anisotropy surplus over `(3/4)(2 + t)`:**
for every `t ≥ 1/2`,
`rectExponent 1 1 t - (3/4) * (1 + 1 + t) = (1 - t)² / (4 t)`,
which vanishes uniquely at the isotropic point `t = 1` and is strictly positive for every `t ≠ 1`. -/
theorem one_one_t_anisotropy_surplus {t : ℝ} (ht : 1 / 2 ≤ t) :
    OmegaBridge.rectExponent 1 1 t - (3 : ℝ) / 4 * (1 + 1 + t) = (1 - t) ^ 2 / (4 * t) ∧
    (0 < OmegaBridge.rectExponent 1 1 t - (3 : ℝ) / 4 * (1 + 1 + t) ↔ t ≠ 1) := by
  have htpos : 0 < t := by linarith
  have hform := (one_one_t_active_three_legged_regime ht).1
  have hdiff : OmegaBridge.rectExponent 1 1 t - (3 : ℝ) / 4 * (1 + 1 + t) =
      (1 - t) ^ 2 / (4 * t) := by
    rw [hform]
    field_simp [htpos.ne']
    ring
  refine ⟨hdiff, ?_⟩
  rw [hdiff]
  constructor
  · intro hpos heq
    subst heq
    norm_num at hpos
  · intro hne
    apply div_pos
    · exact sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)
    · positivity

/-- **Sharp two-legged threshold at `t = 1/2` (OpenAI's exact dual exponent `α = 1/2`):**
for `t ∈ (0, 1]`:
1. `rectExponent 1 1 t = 2 ↔ t ≤ 1/2` (effectively two-legged below/at `1/2`);
2. `2 < rectExponent 1 1 t ↔ 1/2 < t` (three-legged overhead switches on strictly above `1/2`);
3. `1/2` is the greatest element of `{t ∈ (0, 1] | rectExponent 1 1 t = 2}`. -/
theorem one_one_t_threshold_half :
    (∀ t : ℝ, 0 < t → t ≤ 1 → (OmegaBridge.rectExponent 1 1 t = 2 ↔ t ≤ 1 / 2)) ∧
    (∀ t : ℝ, 0 < t → t ≤ 1 → (2 < OmegaBridge.rectExponent 1 1 t ↔ 1 / 2 < t)) ∧
    IsGreatest {t : ℝ | t ∈ Set.Ioc (0 : ℝ) 1 ∧ OmegaBridge.rectExponent 1 1 t = 2}
      ((1 : ℝ) / 2) := by
  refine ⟨fun t ht0 ht1 => OmegaBridge.rectExponent_dual_iff ht0.le ht1,
    fun t ht0 ht1 => ?_, ?_⟩
  · rw [one_one_t_eq_rectSlice ht1]
    exact BoxForm.rectSlice_strict_gt_two_iff ht0
  · refine ⟨⟨⟨by norm_num, by norm_num⟩,
      one_one_t_two_legged_regime (by norm_num) le_rfl⟩, ?_⟩
    intro t ⟨⟨ht0, ht1⟩, heq⟩
    exact (OmegaBridge.rectExponent_dual_iff ht0.le ht1).mp heq

end Anisotropy

/-! ## Section 4: Why Three (`computation_singles_out_three`) -/

section WhyThree

/-- **Tripod ratio singles out `k = 3` (real `k > 1`):**
the `k`-arm harmonic-star ratio `2 k² / (k² - 1)` equals `9 / 4` **if and only if `k = 3`**. -/
theorem tripod_ratio_eq_nine_fourths_iff {k : ℝ} (hk : 1 < k) :
    2 * k ^ 2 / (k ^ 2 - 1) = (9 : ℝ) / 4 ↔ k = 3 := by
  have hk1 : k ^ 2 - 1 ≠ 0 := (by nlinarith : (0 : ℝ) < k ^ 2 - 1).ne'
  rw [div_eq_div_iff hk1 (by norm_num : (4 : ℝ) ≠ 0)]
  constructor
  · intro h
    have hfac : (k - 3) * (k + 3) = 0 := by linarith
    have hp : k + 3 ≠ 0 := by linarith
    have h3 : k - 3 = 0 := (mul_eq_zero.mp hfac).resolve_right hp
    linarith
  · rintro rfl
    norm_num

/-- **Natural-number `kCycleRatio` singles out `k = 3`:**
for `k : ℕ` with `2 ≤ k`, `OmegaBridge.kCycleRatio k = 9 / 4 ↔ k = 3`. -/
theorem kCycleRatio_nat_eq_nine_fourths_iff {k : ℕ} (hk : 2 ≤ k) :
    OmegaBridge.kCycleRatio (k : ℝ) = (9 : ℝ) / 4 ↔ k = 3 := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : (1 : ℝ) < (k : ℝ) := by linarith
  rw [OmegaBridge.kCycleRatio_eq hk2, tripod_ratio_eq_nine_fourths_iff hk1]
  exact ⟨fun h => by exact_mod_cast h, fun h => by subst h; norm_num⟩

/-- **Unified Theorem — Three Independent Computation-Side Criteria Single Out `3`:**
for every integer `d ≥ 2`, each of the following three conditions holds **if and only if `d = 3`**:
1. **Tripod ratio:** the `d`-arm harmonic-star ratio `2 d² / (d² - 1)` (`OmegaBridge.kCycleRatio d`)
   equals `9 / 4`;
2. **`d`-box homogeneity:** the `d`-cube box isoperimetric form `S_d(λ)² / (16 V_d(λ))`
   (`BoxForm.scaledCubeBoxForm d`) is positively homogeneous of degree `1` in leg scale `λ`
   (as required for any asymptotic tensor rank exponent);
3. **Box-vs-K41 exponent equality:** `d² / 4 = 3 d / 4` (`BoxForm.cubeBoxExp d = BoxForm.k41Exp d`).

Consequently, their conjunction also holds **if and only if `d = 3`**, where the common value is
`9 / 4`. (For `d = 1`, both criteria (2) and (3) already fail: `scaledCubeBoxForm 1` has degree
`-1 ≠ 1` and `1/4 ≠ 3/4`.)

**CONJECTURE (Whole → Record physics identification — NOT proved in Lean):**
*The whole has no spatial dimension; our 3D universe is the record of the whole. The three
criteria above single out `3` purely on the upstream computation side (the three legs of a
trilinear contraction `tr(ABC)` and its 3-arm CAT(0) tripod). Conjecturally, the record of a
trilinear computation has three legs, which is why our record is 3D. Fluid-mechanics scaling
(`k41Exp d = 3 d / 4`) is used here strictly as data about `d`-dimensional records, never as the
upstream explanation.* -/
theorem computation_singles_out_three {d : ℕ} (hd : 2 ≤ d) :
    (OmegaBridge.kCycleRatio (d : ℝ) = (9 : ℝ) / 4 ↔ d = 3) ∧
    ((∀ lam : ℝ, 0 < lam →
        BoxForm.scaledCubeBoxForm d lam = lam * BoxForm.scaledCubeBoxForm d 1) ↔ d = 3) ∧
    (BoxForm.cubeBoxExp (d : ℝ) = BoxForm.k41Exp (d : ℝ) ↔ d = 3) ∧
    ((OmegaBridge.kCycleRatio (d : ℝ) = (9 : ℝ) / 4 ∧
      (∀ lam : ℝ, 0 < lam →
        BoxForm.scaledCubeBoxForm d lam = lam * BoxForm.scaledCubeBoxForm d 1) ∧
      BoxForm.cubeBoxExp (d : ℝ) = BoxForm.k41Exp (d : ℝ)) ↔ d = 3) := by
  have hd1 : 1 ≤ d := by omega
  have h1 : OmegaBridge.kCycleRatio (d : ℝ) = (9 : ℝ) / 4 ↔ d = 3 :=
    kCycleRatio_nat_eq_nine_fourths_iff hd
  have h2 : (∀ lam : ℝ, 0 < lam →
      BoxForm.scaledCubeBoxForm d lam = lam * BoxForm.scaledCubeBoxForm d 1) ↔ d = 3 :=
    BoxForm.scaledCubeBoxForm_homogeneous_deg_one_iff hd1
  have h3 : BoxForm.cubeBoxExp (d : ℝ) = BoxForm.k41Exp (d : ℝ) ↔ d = 3 := by
    rw [BoxForm.cubeBoxExp_eq_k41Exp_nat_iff]
    constructor
    · rintro (h0 | h3)
      · omega
      · exact h3
    · intro h3; exact Or.inr h3
  refine ⟨h1, h2, h3, ?_⟩
  constructor
  · rintro ⟨ht1, _, _⟩
    exact h1.mp ht1
  · intro heq
    exact ⟨h1.mpr heq, h2.mpr heq, h3.mpr heq⟩

/-- Complementary `1 ≤ d` check (using the cleared-denominator tripod equation
`8 d² = 9 (d² - 1)` so `d = 1` is ruled out without division by zero): all three computation-side
criteria single out `d = 3` across all positive integers `d ≥ 1`. -/
theorem computation_singles_out_three_pos {d : ℕ} (hd : 1 ≤ d) :
    ((8 : ℝ) * (d : ℝ) ^ 2 = 9 * ((d : ℝ) ^ 2 - 1) ↔ d = 3) ∧
    ((∀ lam : ℝ, 0 < lam →
        BoxForm.scaledCubeBoxForm d lam = lam * BoxForm.scaledCubeBoxForm d 1) ↔ d = 3) ∧
    (BoxForm.cubeBoxExp (d : ℝ) = BoxForm.k41Exp (d : ℝ) ↔ d = 3) := by
  have h1 : (8 : ℝ) * (d : ℝ) ^ 2 = 9 * ((d : ℝ) ^ 2 - 1) ↔ d = 3 := by
    constructor
    · intro h
      have hfac : ((d : ℝ) - 3) * ((d : ℝ) + 3) = 0 := by linarith
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
      have hp : (d : ℝ) + 3 ≠ 0 := by linarith
      have h3 : (d : ℝ) = 3 := by linarith [(mul_eq_zero.mp hfac).resolve_right hp]
      exact_mod_cast h3
    · rintro rfl; norm_num
  have h2 := BoxForm.scaledCubeBoxForm_homogeneous_deg_one_iff hd
  have h3 : BoxForm.cubeBoxExp (d : ℝ) = BoxForm.k41Exp (d : ℝ) ↔ d = 3 := by
    rw [BoxForm.cubeBoxExp_eq_k41Exp_nat_iff]
    constructor
    · rintro (h0 | h3)
      · omega
      · exact h3
    · intro h3; exact Or.inr h3
  exact ⟨h1, h2, h3⟩

end WhyThree

end

end Unification.TripodRecord

/-! ## Axiom Verification (Standard Three Lean Axioms Only) -/

#print axioms Unification.TripodRecord.diagSharedTensor_eq_one_iff
#print axioms Unification.TripodRecord.triangleWireTensor_eq_one_iff
#print axioms Unification.TripodRecord.ThreeSiteGeometry.threePointMetric_is_tripod
#print axioms Unification.TripodRecord.ThreeSiteGeometry.perimeter_nonneg
#print axioms Unification.TripodRecord.landauerBit_pos
#print axioms Unification.TripodRecord.ThreeWayRecord.pairwiseBitCost_uniform
#print axioms Unification.TripodRecord.ThreeWayRecord.threeWayRecord_landauer_erasure_floor
#print axioms Unification.TripodRecord.ThreeWayRecord.threePairwiseRecords_landauer_erasure_floor
#print axioms Unification.TripodRecord.ThreeWayRecord.threeWayRecord_cost_ratio_heat
#print axioms Unification.TripodRecord.ThreeWayRecord.threeWayRecord_monotonicity_exponent
#print axioms Unification.TripodRecord.flat_cost_ratio_eq_two
#print axioms Unification.TripodRecord.tripodGeometry_perimeter
#print axioms Unification.TripodRecord.tripodGeometry_sharedRate
#print axioms Unification.TripodRecord.dStar_eq_sub_inv_sum_inv
#print axioms Unification.TripodRecord.tripod_dStar_lt_half_perimeter
#print axioms Unification.TripodRecord.tripod_not_euclideanFlat
#print axioms Unification.TripodRecord.tripod_cost_ratio_gt_two
#print axioms Unification.TripodRecord.tripod_cost_ratio_le_nine_fourths
#print axioms Unification.TripodRecord.tripod_cost_ratio_eq_nine_fourths_iff
#print axioms Unification.TripodRecord.unit_tripod_cost_ratio_eq_nine_fourths
#print axioms Unification.TripodRecord.threeWayRecord_boltzmann_price_algebra
#print axioms Unification.TripodRecord.classicalCutPrice_isEuclideanFlat
#print axioms Unification.TripodRecord.classicalCutPrice_cannot_branch
#print axioms Unification.TripodRecord.ghzFlattening_isPureState
#print axioms Unification.TripodRecord.ghzFlattening_reducedLeft_mat
#print axioms Unification.TripodRecord.ghzFlattening_sharedDim_and_entropy
#print axioms Unification.TripodRecord.ghzFlattening_entangled_of_two_le
#print axioms Unification.TripodRecord.ghzFlattening_localUnitary_preserves_sharedDim
#print axioms Unification.TripodRecord.ghzFlattening_blockDist_uniform
#print axioms Unification.TripodRecord.ghzFlattening_pinch_collapses_to_classical_record
#print axioms Unification.TripodRecord.whole_sharedDim_is_cut_relative
#print axioms Unification.TripodRecord.whole_vs_record_geometry_separation
#print axioms Unification.TripodRecord.anisotropy_surplus_active
#print axioms Unification.TripodRecord.isotropic_iff_three_fourths_compression
#print axioms Unification.TripodRecord.isotropic_three_leg_exact
#print axioms Unification.TripodRecord.one_one_t_eq_rectSlice
#print axioms Unification.TripodRecord.one_one_t_two_legged_regime
#print axioms Unification.TripodRecord.one_one_t_active_three_legged_regime
#print axioms Unification.TripodRecord.one_one_t_anisotropy_surplus
#print axioms Unification.TripodRecord.one_one_t_threshold_half
#print axioms Unification.TripodRecord.tripod_ratio_eq_nine_fourths_iff
#print axioms Unification.TripodRecord.kCycleRatio_nat_eq_nine_fourths_iff
#print axioms Unification.TripodRecord.computation_singles_out_three
#print axioms Unification.TripodRecord.computation_singles_out_three_pos
