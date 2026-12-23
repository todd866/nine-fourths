/-
External sources cited (not imported):
  - OpenAI, "The matrix multiplication exponent is nine fourths", Nov 24, 2026,
    https://github.com/openai/math (Apache-2.0): over every field F, ω_F = 9/4
    (with rectangular rigidity U(a, b, c) formalized in OpenAI's Lean repository). The real
    case is an input in this library, `TimeFromCancellation.MatMulExponent (9 / 4)`; it is proved
    in the workshop repository at `OmegaNetworks/Closed.lean` (`separatedOmega_real`).
    `TimeFromCancellation.record_volume_eq_field_exponent`, downstream of this module, ties it to
    this module's exponent.
  - Quentin F. Stout, "Fine-Grained Computation in 3-Space: Matrix Multiplication
    and Graph Problems", arXiv:2412.14441 (2024), licensed under CC BY 4.0
    (https://creativecommons.org/licenses/by/4.0/): polymorphic no-cancellation
    3-D mesh matmul requires n^3 ≤ T * V * b, optimal time T = Θ(n^(3/4)) and
    3-D spatial volume V = Θ(n^(9/4)) = (n^3)^(3/4), collapsing to V = Θ(n^2)
    and T = Θ(n^(2/3)) over any ring (Theorem 2 / Gentleman 1978).
  - Monotone (no-cancellation) lower bounds: L. R. Kerr (1970), V. R. Pratt
    (1974/1975), M. S. Paterson (1975), K. Mehlhorn & Z. Galil (1976),
    C. P. Schnorr (1976), S. Jukna (2023). The library proves their term-count form,
    `NineFourthsTime.card_triples_le_rank`, downstream of this module.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Multiset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Unification.Dequantization
import Unification.MeshBridge
import Unification.OmegaBridge
import Unification.Registration

/-!
# Cancellation Meets Spacetime: Whole Field Rank vs. Record Light-Cone Volume

**Framing (whole → record).** The reversible whole interferes: amplitudes carry phases and
cancel (a field/ring such as `ℂ`, which is **not** `ZeroSumFree`). The record cannot cancel:
once a registration occurs it cannot be un-written by a later subtraction (the dequantised,
`ZeroSumFree` / tropical / positive-Boltzmann side; see `Unification.Dequantization`).

This module models the quantitative meeting of two distinct regimes at `9/4` for `n × n` matrix
multiplication and tests its predictions across other bilinear computations:

- **Whole side (cancellation allowed, over a field `F`):** algebraic rank exponent `w`
  (OpenAI `github.com/openai/math`, Apache-2.0: `w = 9/4` over every field `F`).
- **Record side (no cancellation, `d`-dimensional unit-speed light-cone mesh):** monotone work
  `W = n^m` packed under `V * T = W` and `T = V^(1/d)` (`Unification.MeshBridge`) yields
  **`d`-dimensional spatial volume** `V = W^(d/(d+1)) = n^(m * d / (d + 1))`, crossing time
  `T = W^(1/(d+1)) = n^(m / (d + 1))`, and total `(d + 1)`-dimensional spacetime work
  `V * T = W = n^m` (Stout `arXiv:2412.14441`, CC BY 4.0: at `m = 3, d = 3`, spatial volume
  `V = n^(9/4)`, time `T = n^(3/4)`, and 4-D processor-step work `V * T = n^3`).

## Epistemic Status (Proved Theorems vs. Physics Conjecture)

- **PROVED THEOREMS (standard Lean axioms `propext`, `Classical.choice`, `Quot.sound` only):**
  1. **Section 1 (Abstract whole & record cost models):** connects `recordVolumeExp m d` and
     `recordTimeExp m d` directly to `MeshBridge.SaturatesPacking` and
     `MeshBridge.packing_omega_work`. The exponents `m = 3` and `w = 9/4` enter as numbers.
     Their sources are stated downstream: `m = 3` is the least number of terms, `n ^ 3`, of a
     decomposition over a carrier that cannot cancel (`TimeFromCancellation.record_least_cost`,
     from `NineFourthsTime.card_triples_le_rank`; for the record this needs the premise
     `RecordCarrierIsZeroSumFree`),
     and `w = 9/4` is `separatedOmega ℝ` (`TimeFromCancellation.record_volume_eq_field_exponent`,
     given the input `TimeFromCancellation.MatMulExponent (9 / 4)`).
  2. **Section 2 (Exact `9/4` coincidence and full characterization):**
     - At `m = 3, d = 3`, `recordVolumeExp 3 3 = 9/4` (distinguishing 3-D spatial volume
       `n^(9/4)` from 4-D spacetime work `V * T = n^3`), coinciding with the field exponent
       `w = 9/4`.
     - Exact characterization (`coincidence_iff_dim`): for `d, m, w > 0`,
       `m * d / (d + 1) = w ↔ w < m ∧ d = w / (m - w)`.
     - No finite `d > 0` works when `m ≤ w` (`no_coincidence_of_monotone_le_field`).
     - Uniqueness against the tripod formula `2 * k^2 / (k^2 - 1)` at `k = d ≥ 2`: with `m = 3`
       (and also with `m = k`), coincidence holds **if and only if** `d = k = 3`.
  3. **Section 3 (Connection to `Dequantization` and the `ZeroSumFree` record bridge):**
     - Separates field carriers (`¬ ZeroSumFree F`, additive inverses and Strassen `7 < 8`)
       from nontrivial `ZeroSumFree` semirings (`ℝ≥0`, `BoltzmannSemiring`, `MaxTropical`, no
       additive-inverse operation).
     - Proves the discharge theorem `zeroSumFree_of_faithful_monotone_cost`: any `AddMonoid`
       carrying a faithful, zero-anchored, composition-monotone cost functional is `ZeroSumFree`.
     - Instantiates this on the ledger of registrations, `Registration.Record Cell`
       (`Finset Cell` under union with Landauer cost `Registrar.recordHeat`), and on
       `Multiset Cell`: the ledger is zero-sum-free. The carrier in which the record of the
       whole forms a job's answer is a separate matter, the named hypothesis
       `RecordCarrierIsZeroSumFree`, with its discharge constructor
       `RecordCarrierIsZeroSumFree.ofFaithfulMonotoneCost`.
  4. **Section 4 (Predictions for other bilinear computations):**
     - Univariate and `k`-D polynomial multiplication (`m = 2, w = 1` / `m = 2k, w = k`):
       **fails** at `d = 3` (`3/2 > 1`), coincides uniquely at **`d = 1`**.
     - Rectangular matrix multiplication (`a, b, c > 0`, `m = a + b + c`,
       `w = OmegaBridge.rectExponent a b c`): at `d = 3`, coincides **iff** `a = b = c`; for
       every non-square shape `recordVolumeExp (a + b + c) 3 < w`, requiring `d > 3` (e.g.
       `d = 2 / t ≥ 4` for `0 < t ≤ 1/2`, and `d = 3 + 4(1 - t)^2 / (4t - 1)` for
       `1/2 < t < 1`, giving `d = 49/15` at `t = 2/3`).
     - Zero-cancellation-gain bilinear maps (`m = w`: matrix–vector, inner/Hadamard/outer
       product): **fails** in every finite dimension `d > 0`.
     - Contrast with Stout Theorem 2 / Gentleman ring collapse (`V = n^2, T = n^(2/3)` vs.
       `V = n^(27/16), T = n^(9/16)` under 3-D packing of `w = 9/4`).

- **CONJECTURE (Physics identification — NOT proved in Lean):**
  *The reversible whole computes over a field with phase cancellation (`¬ ZeroSumFree`), while
  the record of the whole forms its answers only by adding its registrations, over a
  `ZeroSumFree` semiring; read as one light-cone crossing of its cells, it has `d = 3`
  (`coincidence_iff_dim`). For isotropic `n × n` matrix
  multiplication, the record's spatial volume bill without cancellation (`n^(9/4)`) equals the
  whole's algebraic rank bill with cancellation (`n^(9/4)`): cancellation is what the whole has
  and the record lacks, and the record pays for its absence in spatial volume.*
  A clocked computer need not be such a record: it can subtract, as Strassen's scheme does (see
  `RecordCarrierIsZeroSumFree`).
-/

namespace Unification.CancellationMeet

open Unification.Dequantization
open Unification.MeshBridge
open Unification.OmegaBridge
open Unification.Registration
open scoped NNReal

noncomputable section

/-! ## Section 1: Abstract Whole and Record Cost Models -/

section CostModels

/-- Optimal `d`-dimensional spatial volume exponent `m * d / (d + 1)` obtained by packing
no-cancellation work `W = n^m` into a `d`-dimensional unit-speed light-cone mesh
(`V * T = W`, `T = V^(1/d)`).

Note on what "volume" counts (Stout `arXiv:2412.14441`, CC BY 4.0):
- `V = n ^ recordVolumeExp m d` is the **`d`-dimensional spatial volume** (processor / site
  count in the mesh),
- `T = n ^ recordTimeExp m d` is the elapsed crossing time, and
- `V * T = n ^ m` is the total `(d + 1)`-dimensional spacetime work (processor-steps). -/
def recordVolumeExp (m d : ℝ) : ℝ :=
  m * d / (d + 1)

/-- Optimal crossing-time exponent `m / (d + 1)` obtained by packing no-cancellation work
`W = n^m` into a `d`-dimensional unit-speed light-cone mesh. -/
def recordTimeExp (m d : ℝ) : ℝ :=
  m / (d + 1)

/-- The unique spatial dimension `d_* = w / (m - w)` at which the `d`-dimensional record
volume exponent `m * d / (d + 1)` equals the whole's field rank exponent `w` (meaningful when
`0 < w < m`). It is the cancellation-leverage ratio: surviving exponent divided by the
exponent saved by cancellation. -/
def matchingDim (m w : ℝ) : ℝ :=
  w / (m - w)

/-- Abstract cost data for a family of bilinear computations parameterized by size `n`:
- `monotoneExp`: exponent `m` of no-cancellation (monotone / tropical / `ZeroSumFree`) work
  `W = n^m`;
- `fieldExp`: exponent `w` of algebraic rank / formal arithmetic circuit complexity over a
  field (cancellation allowed). -/
structure BilinearCostSpec where
  /-- Monotone (no-cancellation) work exponent `m`. -/
  monotoneExp : ℝ
  /-- Field (cancellation-allowed) algebraic rank exponent `w`. -/
  fieldExp : ℝ
  /-- Positivity of monotone work exponent. -/
  hMonotone_pos : 0 < monotoneExp
  /-- Positivity of field rank exponent. -/
  hField_pos : 0 < fieldExp

/-- **Record packing law (`MeshBridge.packing_omega_work` link):**
packing no-cancellation work `W = n^m` into a `d`-dimensional unit-speed light-cone mesh:
1. under `SatisfiesPacking d (n^m) V T`, time satisfies `n ^ recordTimeExp m d ≤ T`;
2. under work conservation `n^m ≤ V * T` and exact light-cone crossing `T = V^(1/d)`, both
   `n ^ recordVolumeExp m d ≤ V` and `n ^ recordTimeExp m d ≤ T`;
3. exact saturation `SaturatesPacking d (n^m) V T` holds **iff**
   `V = n ^ recordVolumeExp m d ∧ T = n ^ recordTimeExp m d`;
4. in saturation, the `(d + 1)`-dimensional spacetime work product is `V * T = n^m`. -/
theorem record_packing_volume_and_time {d m n V T : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hV : 0 < V) (hT : 0 < T) :
    (SatisfiesPacking d (n ^ m) V T → n ^ recordTimeExp m d ≤ T) ∧
    (n ^ m ≤ V * T → T = V ^ (1 / d) →
      n ^ recordVolumeExp m d ≤ V ∧ n ^ recordTimeExp m d ≤ T) ∧
    (SaturatesPacking d (n ^ m) V T ↔
      V = n ^ recordVolumeExp m d ∧ T = n ^ recordTimeExp m d) ∧
    (SaturatesPacking d (n ^ m) V T → V * T = n ^ m) := by
  have h := MeshBridge.packing_omega_work (d := d) (n := n) (ω := m) hd hn hV hT
  exact ⟨h.1, h.2.1, h.2.2, fun hsat => hsat.1⟩

/-- The volume and time exponents always sum to the monotone work exponent `m`:
`recordVolumeExp m d + recordTimeExp m d = m` (for `d ≠ -1`, in particular `0 < d`). -/
theorem recordVolumeExp_add_recordTimeExp {m d : ℝ} (hd : 0 < d) :
    recordVolumeExp m d + recordTimeExp m d = m := by
  have hd1 : d + 1 ≠ 0 := by linarith
  unfold recordVolumeExp recordTimeExp
  field_simp [hd1]

end CostModels

/-! ## Section 2: The `9/4` Coincidence and Exact Characterization -/

section CoincidenceCharacterization

/-- At monotone work exponent `m = 3` and spatial dimension `d = 3`, the record spatial volume
exponent is `9/4` and the crossing-time exponent is `3/4`. -/
theorem recordVolumeExp_cubic_d3 :
    recordVolumeExp 3 3 = (9 : ℝ) / 4 ∧ recordTimeExp 3 3 = (3 : ℝ) / 4 := by
  unfold recordVolumeExp recordTimeExp
  norm_num

/-- **3-D Spatial Volume vs. 4-D Spacetime Work Distinction (Stout `arXiv:2412.14441`):**
with work exponent `m = 3`, saturating the `d = 3` light-cone mesh yields:
- 3-D spatial volume (processor count) `V = n ^ (9 / 4)`,
- crossing time `T = n ^ (3 / 4)`,
- 4-D spacetime work (processor-steps) `V * T = n ^ 3` (strictly greater than `V` for `n > 1`).

The `3` is written as a number. Its source is the least number of terms, `n ^ 3`, of a
decomposition over a carrier that cannot cancel (`TimeFromCancellation.record_least_cost`, from
`NineFourthsTime.card_triples_le_rank`). `d = 3` is an input here. -/
theorem record_cubic_d3_spatial_vs_spacetime {n V T : ℝ}
    (hn : 0 < n) (hV : 0 < V) (hT : 0 < T)
    (hsat : SaturatesPacking 3 (n ^ (3 : ℝ)) V T) :
    V = n ^ ((9 : ℝ) / 4) ∧
    T = n ^ ((3 : ℝ) / 4) ∧
    V * T = n ^ (3 : ℝ) ∧
    (1 < n → V < V * T) := by
  have hpack := record_packing_volume_and_time (d := 3) (m := 3) (by norm_num) hn hV hT
  obtain ⟨hVeq, hTeq⟩ := hpack.2.2.1.mp hsat
  rw [recordVolumeExp_cubic_d3.1] at hVeq
  rw [recordVolumeExp_cubic_d3.2] at hTeq
  refine ⟨hVeq, hTeq, hsat.1, fun hn1 => ?_⟩
  rw [hsat.1, hVeq]
  exact Real.rpow_lt_rpow_of_exponent_lt hn1 (by norm_num)

/-- **Whole–Record `9/4` Coincidence Theorem:**
at spatial dimension `d = 3`, the record's no-cancellation volume exponent with `m = 3` is
`9/4`, the matching dimension of `m = 3` and `w = 9/4` is `3`, and the scaling laws agree
(`n^v = n^w`).

Stated with the exponents written as numbers, this is the arithmetic `3 · 3 / 4 = 9/4` and
`(9/4) / (3 - 9/4) = 3`. The numbers have their sources downstream of this module. `3` is the
least number of terms, `n ^ 3`, of a decomposition over a carrier that cannot cancel
(`TimeFromCancellation.record_least_cost`, from `NineFourthsTime.card_triples_le_rank`).
`9/4` is the separated rank exponent over `ℝ`, `separatedOmega ℝ`
(`TimeFromCancellation.record_volume_eq_field_exponent`, given the input
`TimeFromCancellation.MatMulExponent (9 / 4)`). Over every field, `ω_F = 9/4` is OpenAI's claim
(`github.com/openai/math`, an unrefereed preprint, Lean-checked in that repository); the
real case is proved in the workshop repository at `OmegaNetworks/Closed.lean`. `d = 3` is an input here.

**CONJECTURE (physics reading):** cancellation is what the reversible whole has and the record
of the whole lacks; the record pays for its absence in 3-D light-cone spatial volume, and for
`n × n` matrix multiplication the two bills come out equal at `n^(9/4)`. -/
theorem whole_record_coincide_at_nine_fourths :
    recordVolumeExp 3 3 = (9 : ℝ) / 4 ∧
    matchingDim 3 ((9 : ℝ) / 4) = 3 ∧
    ∀ n : ℝ, 0 < n → n ^ recordVolumeExp 3 3 = n ^ ((9 : ℝ) / 4) := by
  refine ⟨recordVolumeExp_cubic_d3.1, by unfold matchingDim; norm_num, fun n _ => ?_⟩
  rw [recordVolumeExp_cubic_d3.1]

/-- **Algebraic Coincidence Equivalence (`(m - w) * d = w`):**
for any positive spatial dimension `d > 0`, `recordVolumeExp m d = w` holds **iff**
`(m - w) * d = w`. -/
theorem coincidence_iff_mul {m d w : ℝ} (hd : 0 < d) :
    recordVolumeExp m d = w ↔ (m - w) * d = w := by
  have hd1 : d + 1 ≠ 0 := by linarith
  unfold recordVolumeExp
  rw [div_eq_iff hd1]
  constructor <;> intro h <;> linarith

/-- **No Coincidence Without Cancellation Gain (`m ≤ w`):**
if `0 < m` and `m ≤ w` (cancellation produces no strict reduction in the exponent), then for
**every** positive dimension `d > 0`, `recordVolumeExp m d < w` (in particular, coincidence
fails in every finite positive dimension). -/
theorem no_coincidence_of_monotone_le_field {m d w : ℝ}
    (hd : 0 < d) (hm : 0 < m) (hmw : m ≤ w) :
    recordVolumeExp m d < w := by
  have hd1 : 0 < d + 1 := by linarith
  unfold recordVolumeExp
  have hlt : m * d / (d + 1) < m := by
    rw [div_lt_iff₀ hd1]
    nlinarith
  linarith

/-- **Exact Characterization of Coincidence `(m, d, w)`:**
for positive `m, d, w > 0`, the coincidence `m * d / (d + 1) = w` holds **if and only if**
cancellation strictly reduces the exponent (`w < m`) and the spatial dimension equals the
cancellation-leverage ratio `d = w / (m - w) = matchingDim m w`. -/
theorem coincidence_iff_dim {m d w : ℝ}
    (hd : 0 < d) (hw : 0 < w) :
    recordVolumeExp m d = w ↔ w < m ∧ d = matchingDim m w := by
  rw [coincidence_iff_mul hd]
  unfold matchingDim
  constructor
  · intro h
    have hmw : 0 < m - w := by nlinarith
    refine ⟨by linarith, ?_⟩
    rw [eq_div_iff hmw.ne']
    linarith
  · rintro ⟨hlt, rfl⟩
    have hmw : m - w ≠ 0 := by linarith
    field_simp [hmw]

/-- **Existence and Uniqueness of the Matching Dimension:**
whenever `0 < w < m`, `matchingDim m w = w / (m - w)` is strictly positive and is the **unique**
positive real dimension `d > 0` satisfying `recordVolumeExp m d = w`. -/
theorem coincidence_unique_dim {m w : ℝ} (hw : 0 < w) (hwm : w < m) :
    0 < matchingDim m w ∧
    recordVolumeExp m (matchingDim m w) = w ∧
    ∀ d : ℝ, 0 < d → recordVolumeExp m d = w → d = matchingDim m w := by
  have hmw : 0 < m - w := by linarith
  have hdpos : 0 < matchingDim m w := div_pos hw hmw
  refine ⟨hdpos, (coincidence_iff_dim hdpos hw).mpr ⟨hwm, rfl⟩, ?_⟩
  intro d hd heq
  exact ((coincidence_iff_dim hd hw).mp heq).2

/-- **Tripod Uniqueness at `m = 3` (`k = d`):**
with monotone work exponent `m = 3` and field exponent given by the `k`-leg tripod formula
`2 * k^2 / (k^2 - 1)` (`OmegaBridge.kCycleRatio`) at leg count `k = d ≥ 2`, the record volume
exponent `recordVolumeExp 3 d = 3 * d / (d + 1)` coincides with the tripod exponent
**if and only if `d = 3`** (where both equal `9/4`). -/
theorem tripod_coincidence_iff_three {d : ℝ} (hd : 2 ≤ d) :
    recordVolumeExp 3 d = 2 * d ^ 2 / (d ^ 2 - 1) ↔ d = 3 := by
  have hcy := OmegaBridge.kCycleRatio_eq hd
  have hiff := OmegaBridge.kCycleRatio_eq_cubic_packing_iff hd
  rw [← hcy]
  unfold recordVolumeExp
  rw [eq_comm]
  exact hiff

/-- **Bonus Tripod Uniqueness at `m = k = d`:**
even if the monotone work exponent scales with leg count `m = d` (as in a `d`-cycle of `d`
wires with naive work `n^d`), `recordVolumeExp d d = d^2 / (d + 1)` coincides with the tripod
formula `2 * d^2 / (d^2 - 1)` for `d ≥ 2` **if and only if `d = 3`**. -/
theorem tripod_kWork_coincidence_iff_three {d : ℝ} (hd : 2 ≤ d) :
    recordVolumeExp d d = 2 * d ^ 2 / (d ^ 2 - 1) ↔ d = 3 := by
  have hcy := OmegaBridge.kCycleRatio_eq hd
  have hcl := OmegaBridge.kCliqueRatio_eq hd
  have hiff := OmegaBridge.kCycleRatio_eq_kCliqueRatio_iff hd
  have hrec : recordVolumeExp d d = d ^ 2 / (d + 1) := by
    unfold recordVolumeExp; ring
  rw [hrec, ← hcy, ← hcl, eq_comm]
  exact hiff

end CoincidenceCharacterization

/-! ## Section 3: Dequantisation Bridge — Field Cancellation vs. `ZeroSumFree` Record Carrier -/

section DequantizationBridge

/-- Every field `F` fails `ZeroSumFree` (cancellation is always available, witnessed by
`1 + (-1) = 0`). -/
theorem not_zeroSumFree_of_field (F : Type*) [Field F] : ¬ ZeroSumFree F :=
  Dequantization.not_zeroSumFree_of_nontrivial_ring

/-- **Algebraic Separation Between Whole (Field) and Record (`ZeroSumFree` Semiring):**
1. Over any field `F` (in particular `ℂ`), `¬ ZeroSumFree F` and Strassen's 7-multiplication
   `2 × 2` cancellation scheme (`7 < 8`) computes exact matrix multiplication.
2. Over any nontrivial `ZeroSumFree` semiring `S` (exemplified by `ℝ≥0`,
   `BoltzmannSemiring T hT`, and `MaxTropical (WithBot ℝ)`), no additive-inverse operation
   `neg : S → S` exists, obstructing subtraction-based fast schemes. -/
theorem whole_vs_record_carrier_separation (F : Type*) [Field F]
    {S : Type*} [Semiring S] [Nontrivial S] (hS : ZeroSumFree S) :
    (¬ ZeroSumFree F) ∧
    (∀ A B : Matrix (Fin 2) (Fin 2) F, Dequantization.strassenMul A B = A * B) ∧
    (¬ ∃ neg : S → S, ∀ a : S, a + neg a = 0) ∧
    ZeroSumFree ℝ≥0 ∧
    ZeroSumFree (MaxTropical (WithBot ℝ)) ∧
    (∀ (T : ℝ) (hT : 0 < T), ZeroSumFree (BoltzmannSemiring T hT)) :=
  ⟨not_zeroSumFree_of_field F,
   fun A B => Dequantization.strassenMul_eq_mul A B,
   Dequantization.no_add_inverse_op_of_zeroSumFree hS,
   Dequantization.zeroSumFree_nnreal,
   Dequantization.zeroSumFree_maxTropical,
   fun _ hT => Dequantization.zeroSumFree_boltzmannSemiring hT⟩

/-- **Discharge Lemma for `ZeroSumFree` from a Faithful Monotone Cost Functional:**
if an additive monoid `(M, +, 0)` carries a cost (e.g., Landauer dissipated heat)
`cost : M → ℝ` such that:
1. the empty/zero state costs zero (`cost 0 = 0`),
2. every nonzero state has strictly positive cost (`∀ a ≠ 0, 0 < cost a`), and
3. composing two elements cannot decrease the cost below either constituent
   (`∀ a b, cost a ≤ cost (a + b) ∧ cost b ≤ cost (a + b)`),
then `M` is **proved** `ZeroSumFree`.

Applied with Landauer heat to the ledger of registrations, whose addition is the union of
events (`zeroSumFree_recordUnion_of_registrar`), this makes the ledger zero-sum-free:
irreversibility (`a ≠ 0 → heat a > 0`) plus heat that does not cancel under composition
(`heat a ≤ heat (a + b)`). It does not make the carrier in which a job's answer is formed
zero-sum-free. A clocked computer has an irreversible, monotone heat ledger and can still form
its answer in a ring by subtracting (Strassen 1969; the October 2026 algorithms for counting
3-SAT solutions, 3SUM and all-pairs shortest paths). The record's `n ^ 3` needs more: that
the record forms its answer only by adding its registrations (`RecordCarrierIsZeroSumFree`). -/
theorem zeroSumFree_of_faithful_monotone_cost {M : Type*} [AddMonoid M]
    (cost : M → ℝ)
    (hzero : cost 0 = 0)
    (hpos : ∀ a : M, a ≠ 0 → 0 < cost a)
    (hmono : ∀ a b : M, cost a ≤ cost (a + b) ∧ cost b ≤ cost (a + b)) :
    ZeroSumFree M := by
  intro a b hab
  constructor
  · by_contra ha
    have h1 : 0 < cost a := hpos a ha
    have h2 : cost a ≤ cost (a + b) := (hmono a b).1
    rw [hab, hzero] at h2
    linarith
  · by_contra hb
    have h1 : 0 < cost b := hpos b hb
    have h2 : cost b ≤ cost (a + b) := (hmono a b).2
    rw [hab, hzero] at h2
    linarith

/-- Union-monoid wrapper around `Unification.Registration.Record Cell = Finset Cell`,
representing set-valued records composed by union (`∅` = empty record, `∪` = combining
registered events). -/
@[ext]
structure RecordUnion (Cell : Type*) where
  /-- Underlying finite set of registered cells (`Registration.Record Cell`). -/
  cells : Registration.Record Cell

instance instZeroRecordUnion (Cell : Type*) : Zero (RecordUnion Cell) :=
  ⟨⟨∅⟩⟩

instance instAddRecordUnion (Cell : Type*) [DecidableEq Cell] : Add (RecordUnion Cell) :=
  ⟨fun a b => ⟨a.cells ∪ b.cells⟩⟩

instance instAddCommMonoidRecordUnion (Cell : Type*) [DecidableEq Cell] :
    AddCommMonoid (RecordUnion Cell) where
  add_assoc a b c := RecordUnion.ext (Finset.union_assoc a.cells b.cells c.cells)
  zero_add a := RecordUnion.ext (Finset.empty_union a.cells)
  add_zero a := RecordUnion.ext (Finset.union_empty a.cells)
  add_comm a b := RecordUnion.ext (Finset.union_comm a.cells b.cells)
  nsmul := nsmulRec

/-- Set-valued records under union are additively idempotent (`a + a = a`), matching the
idempotent tropical side. -/
theorem recordUnion_add_self {Cell : Type*} [DecidableEq Cell] (a : RecordUnion Cell) :
    a + a = a := by
  ext x
  change x ∈ a.cells ∪ a.cells ↔ x ∈ a.cells
  simp

/-- **Proved Spine Instance (Landauer heat discharges `ZeroSumFree` on `Registration.Record`):**
given any physical `Registrar Cell` from `Unification.Registration`, the Landauer heat
functional `a ↦ reg.recordHeat a.cells` satisfies `zeroSumFree_of_faithful_monotone_cost`,
directly proving `ZeroSumFree (RecordUnion Cell)`. This is the ledger of registrations. It says
nothing about the carrier in which a job's answer is formed (`RecordCarrierIsZeroSumFree`). -/
theorem zeroSumFree_recordUnion_of_registrar {Cell : Type*} [DecidableEq Cell]
    (reg : Registration.Registrar Cell) :
    ZeroSumFree (RecordUnion Cell) := by
  refine zeroSumFree_of_faithful_monotone_cost (fun a => reg.recordHeat a.cells)
    reg.recordHeat_empty ?_ ?_
  · intro a ha
    have hne : a.cells.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      exact ha (RecordUnion.ext hemp)
    exact reg.recordHeat_pos_of_nonempty hne
  · intro a b
    exact ⟨reg.recordHeat_mono Finset.subset_union_left,
           reg.recordHeat_mono Finset.subset_union_right⟩

/-- Pure combinatorial proof that `RecordUnion Cell` is `ZeroSumFree` (independent of any
particular registrar). -/
theorem zeroSumFree_recordUnion (Cell : Type*) [DecidableEq Cell] :
    ZeroSumFree (RecordUnion Cell) := by
  intro a b hab
  have hcells : a.cells ∪ b.cells = ∅ := congrArg RecordUnion.cells hab
  obtain ⟨ha, hb⟩ := Finset.union_eq_empty.mp hcells
  exact ⟨RecordUnion.ext ha, RecordUnion.ext hb⟩

/-- Counted (multiplicity-preserving) registrations `Multiset Cell` are also `ZeroSumFree`. -/
theorem zeroSumFree_multiset (Cell : Type*) : ZeroSumFree (Multiset Cell) := by
  intro a b hab
  have hcard : (a + b).card = 0 := by rw [hab]; simp
  rw [Multiset.card_add] at hcard
  have ha0 : a.card = 0 := by omega
  have hb0 : b.card = 0 := by omega
  exact ⟨Multiset.card_eq_zero.mp ha0, Multiset.card_eq_zero.mp hb0⟩

/-- **Named Physical Bridge Hypothesis (`RecordCarrierIsZeroSumFree`):**
for the record of the whole, whose carrier for the answer to a job is modeled by an
`AddMonoid M`, asserts that `M` is `ZeroSumFree` (no two nonzero entries cancel to zero).

- **CONJECTURE (Physics identification):** *The record of the whole forms its answer only by
  adding its registrations.* This is the ontology's "the record cannot cancel"
  (`docs/ONTOLOGY.md`), taken as a premise. Landauer's floor does not supply it.
- **Scope.** The hypothesis is about the record of the whole, not an arbitrary physical
  registering cut. A clocked computer is a registering cut whose heat ledger is irreversible
  and monotone, and it can still form its answer in a ring by subtracting. Strassen's 1969 scheme
  does so for matrix multiplication. So do the October 2026 algorithms for counting 3-SAT
  solutions (OpenAI, "The Exponential Time Hypothesis is False"; Anthropic,
  hexagon:2610.00577v1) and for 3SUM and all-pairs shortest paths (Alman and Vassilevska Williams,
  arXiv:2610.06783). A written value can be cancelled later, though the heat of writing it
  cannot.
- **What is proved:**
  1. For set-valued records (`RecordUnion Cell`) and counted records (`Multiset Cell`), as well
     as pinched nonnegative probabilities (`ℝ≥0`), finite-temperature Boltzmann log-weights
     (`BoltzmannSemiring T hT`), and zero-temperature tropical weights (`MaxTropical (WithBot ℝ)`),
     `ZeroSumFree` is **already proved** above and in `Unification.Dequantization`.
  2. `RecordCarrierIsZeroSumFree.ofFaithfulMonotoneCost` gives the hypothesis for any `M` whose
     addition is measured by a faithful, zero-anchored, composition-monotone cost
     `cost : M → ℝ`. With Landauer heat on the ledger of registrations, which adds by union
     of events, this makes the ledger zero-sum-free (`zeroSumFree_recordUnion_of_registrar`).
     It does not make the carrier of the answer zero-sum-free; that is the premise above. -/
structure RecordCarrierIsZeroSumFree (M : Type*) [AddMonoid M] : Prop where
  /-- The record carrier has no nontrivial additive cancellation. -/
  zeroSumFree : ZeroSumFree M

/-- Discharge constructor for `RecordCarrierIsZeroSumFree` via any faithful, zero-anchored,
composition-monotone cost (Landauer heat) functional on `M`. -/
theorem RecordCarrierIsZeroSumFree.ofFaithfulMonotoneCost {M : Type*} [AddMonoid M]
    (cost : M → ℝ)
    (hzero : cost 0 = 0)
    (hpos : ∀ a : M, a ≠ 0 → 0 < cost a)
    (hmono : ∀ a b : M, cost a ≤ cost (a + b) ∧ cost b ≤ cost (a + b)) :
    RecordCarrierIsZeroSumFree M :=
  ⟨zeroSumFree_of_faithful_monotone_cost cost hzero hpos hmono⟩

/-- Any nontrivial semiring satisfying `RecordCarrierIsZeroSumFree` excludes additive inverses,
and therefore excludes subtraction-based fast matrix-multiplication schemes (such as Strassen's
7-product identity). -/
theorem recordCarrier_excludes_subtraction {S : Type*} [Semiring S] [Nontrivial S]
    (hRec : RecordCarrierIsZeroSumFree S) :
    ¬ ∃ neg : S → S, ∀ a : S, a + neg a = 0 :=
  Dequantization.no_add_inverse_op_of_zeroSumFree hRec.zeroSumFree

end DequantizationBridge

/-! ## Section 4: Predictions for Other Bilinear Computations -/

section OtherBilinearMaps

/-- **Prediction 1 — Univariate Polynomial Multiplication / 1-D Convolution (`m = 2, w = 1`):**
monotone arithmetic / tropical work exponent `m = 2` (Schnorr 1976; Jukna 2023) vs. field
bilinear rank / FFT exponent `w = 1` (Winograd 1977: rank `2n - 1`; FFT `O(n log n)`):
1. At `d = 3`, the record volume exponent is `3 / 2 > 1` — **coincidence FAILS in 3-D**
   (the record overshoots the whole's rank exponent).
2. For `d > 0`, coincidence `recordVolumeExp 2 d = 1` holds **if and only if `d = 1`**
   (a 1-D systolic line of `V = n` processors in `T = n` steps). -/
theorem polyMul_prediction {d : ℝ} (hd : 0 < d) :
    recordVolumeExp 2 3 = (3 : ℝ) / 2 ∧
    (1 : ℝ) < recordVolumeExp 2 3 ∧
    matchingDim 2 1 = 1 ∧
    (recordVolumeExp 2 d = 1 ↔ d = 1) := by
  refine ⟨by unfold recordVolumeExp; norm_num, by unfold recordVolumeExp; norm_num,
    by unfold matchingDim; norm_num, ?_⟩
  rw [coincidence_iff_dim hd (by norm_num)]
  unfold matchingDim
  norm_num

/-- **Prediction 2 — `k`-Dimensional Multivariate Polynomial Multiplication (`m = 2k, w = k`):**
for any dimension `k > 0` (parameterized by grid side `n`, input size `N = n^k`), the
cancellation-leverage ratio is scale-invariant (`matchingDim (2 * k) k = 1`):
1. At `d = 3`, `recordVolumeExp (2 * k) 3 = (3 / 2) * k > k` (coincidence **fails** in 3-D).
2. For `d > 0`, `recordVolumeExp (2 * k) d = k ↔ d = 1`. -/
theorem kDimPolyMul_prediction {k d : ℝ} (hk : 0 < k) (hd : 0 < d) :
    recordVolumeExp (2 * k) 3 = (3 : ℝ) / 2 * k ∧
    k < recordVolumeExp (2 * k) 3 ∧
    matchingDim (2 * k) k = 1 ∧
    (recordVolumeExp (2 * k) d = k ↔ d = 1) := by
  have hmd : matchingDim (2 * k) k = 1 := by
    unfold matchingDim
    have hsub : 2 * k - k = k := by ring
    rw [hsub, div_self hk.ne']
  refine ⟨by unfold recordVolumeExp; ring,
    by unfold recordVolumeExp; linarith,
    hmd, ?_⟩
  rw [coincidence_iff_dim hd hk, hmd]
  exact ⟨fun h => h.2, fun h => ⟨by linarith, h⟩⟩

/-- **Prediction 3a — Rectangular Matrix Multiplication (`d = 3`, Active Cone):**
for `0 < c ≤ min a b` in the active cone `a * b < (a + b) * c`, with monotone work exponent
`m = a + b + c` and OpenAI's exact field exponent `w = OmegaBridge.rectExponent a b c`
(OpenAI's scope note `lean/docs/107.md` in `github.com/openai/math`, "Exact rectangular
exponent", over every field; here `rectExponent` is a formula, and nothing in this module
proves that it is the rectangular exponent):
1. `recordVolumeExp (a + b + c) 3 ≤ OmegaBridge.rectExponent a b c`, and
2. coincidence at `d = 3` holds **if and only if** the product is isotropic square
   (`a = b ∧ b = c`). Every non-square active shape strictly fails at `d = 3` in the opposite
   direction from polynomial multiplication (record volume undershoots field rank). -/
theorem rectMatMul_d3_active_iff_square {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hca : c ≤ a) (hcb : c ≤ b)
    (hact : a * b < (a + b) * c) :
    recordVolumeExp (a + b + c) 3 ≤ OmegaBridge.rectExponent a b c ∧
    (recordVolumeExp (a + b + c) 3 = OmegaBridge.rectExponent a b c ↔ a = b ∧ b = c) := by
  have hmin : c ≤ min a b := le_min hca hcb
  have hrect : OmegaBridge.rectExponent a b c = OmegaBridge.rectBenchmark a b c := by
    unfold OmegaBridge.rectExponent
    rw [ite_eq_left hmin]
  have hv : recordVolumeExp (a + b + c) 3 = (3 : ℝ) / 4 * (a + b + c) := by
    unfold recordVolumeExp; ring
  rw [hrect, hv, eq_comm]
  exact ⟨OmegaBridge.rectBenchmark_ge_three_fourths_sum ha hb hc hact,
         OmegaBridge.rectBenchmark_eq_three_fourths_sum_iff ha hb hc hact⟩

/-- **Prediction 3b — Rectangular Matrix Multiplication (`(1, 1, t)`, Inactive Cone `0 < t ≤ 1/2`):**
here `m = 2 + t` and `w = OmegaBridge.rectExponent 1 1 t = 2`:
1. At `d = 3`, `recordVolumeExp (2 + t) 3 < 2 = w` (strict failure; also below input size `2`).
2. The unique matching dimension is `matchingDim (2 + t) 2 = 2 / t ≥ 4` (e.g., `d = 4` at
   `t = 1 / 2`). -/
theorem rectMatMul_d3_inactive_strict {t : ℝ} (ht0 : 0 < t) (hthalf : t ≤ 1 / 2) :
    OmegaBridge.rectExponent 1 1 t = 2 ∧
    recordVolumeExp (2 + t) 3 < OmegaBridge.rectExponent 1 1 t ∧
    matchingDim (2 + t) 2 = 2 / t ∧
    (4 : ℝ) ≤ matchingDim (2 + t) 2 := by
  have hw : OmegaBridge.rectExponent 1 1 t = 2 :=
    (OmegaBridge.rectExponent_dual_iff ht0.le (by linarith)).mpr hthalf
  have hmd : matchingDim (2 + t) 2 = 2 / t := by
    unfold matchingDim
    congr 1; ring
  have h4 : (4 : ℝ) ≤ 2 / t := by
    rw [le_div_iff₀ ht0]
    linarith
  refine ⟨hw, ?_, hmd, by rwa [hmd]⟩
  rw [hw]
  unfold recordVolumeExp
  linarith

/-- **Prediction 3c — Rectangular Matrix Multiplication (`(1, 1, t)`, Active Non-Square `1/2 < t < 1`):**
here `m = 2 + t` and `w = OmegaBridge.rectExponent 1 1 t = (2 * t + 1)^2 / (4 * t)`:
1. At `d = 3`, `recordVolumeExp (2 + t) 3 < w` strictly.
2. The unique matching dimension is
   `matchingDim (2 + t) w = 3 + 4 * (1 - t)^2 / (4 * t - 1) > 3`. -/
theorem rectMatMul_one_one_matchingDim {t : ℝ} (htlo : 1 / 2 < t) (hthi : t < 1) :
    let w := OmegaBridge.rectExponent 1 1 t
    w = (2 * t + 1) ^ 2 / (4 * t) ∧
    recordVolumeExp (2 + t) 3 < w ∧
    matchingDim (2 + t) w = 3 + 4 * (1 - t) ^ 2 / (4 * t - 1) ∧
    (3 : ℝ) < matchingDim (2 + t) w := by
  dsimp only
  have htpos : 0 < t := by linarith
  have h4t1 : 0 < 4 * t - 1 := by linarith
  have hact : (1 : ℝ) * 1 < (1 + 1) * t := by linarith
  have hmin : t ≤ min (1 : ℝ) 1 := by simpa using hthi.le
  have hw : OmegaBridge.rectExponent 1 1 t = (2 * t + 1) ^ 2 / (4 * t) := by
    unfold OmegaBridge.rectExponent
    rw [ite_eq_left hmin, OmegaBridge.rectBenchmark_active_eq zero_lt_one zero_lt_one htpos hact]
    field_simp [htpos.ne']
    ring
  have hlt3 : recordVolumeExp (2 + t) 3 < OmegaBridge.rectExponent 1 1 t := by
    have hsep := OmegaBridge.rectExponent_one_one_strictly_beats_three_fourths htlo hthi
    have hv : recordVolumeExp (2 + t) 3 = (3 : ℝ) / 4 * (2 + t) := by
      unfold recordVolumeExp; ring
    rw [hv]
    exact lt_of_le_of_lt (le_max_right _ _) hsep
  have hmd : matchingDim (2 + t) (OmegaBridge.rectExponent 1 1 t) =
      3 + 4 * (1 - t) ^ 2 / (4 * t - 1) := by
    rw [hw]
    unfold matchingDim
    have h4t : (4 * t : ℝ) ≠ 0 := by positivity
    have hsub : (2 + t) - (2 * t + 1) ^ 2 / (4 * t) = (4 * t - 1) / (4 * t) := by
      rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff h4t]
      ring
    rw [hsub, div_div_div_cancel_right₀ h4t]
    have hrhs :
        3 + 4 * (1 - t) ^ 2 / (4 * t - 1) =
          (3 * (4 * t - 1) + 4 * (1 - t) ^ 2) / (4 * t - 1) := by
      rw [add_div, mul_div_cancel_right₀ _ h4t1.ne']
    rw [hrhs]
    congr 1
    ring
  have hgt3 : (3 : ℝ) < matchingDim (2 + t) (OmegaBridge.rectExponent 1 1 t) := by
    rw [hmd]
    have hsq : 0 < (1 - t) ^ 2 := sq_pos_of_pos (by linarith)
    have hfrac : 0 < 4 * (1 - t) ^ 2 / (4 * t - 1) := div_pos (by linarith) h4t1
    linarith
  exact ⟨hw, hlt3, hmd, hgt3⟩

/-- Explicit non-integer matching dimension witness for rectangular matmul at `t = 2 / 3`:
`m = 8 / 3`, `w = 49 / 24`, `recordVolumeExp (8/3) 3 = 2 < 49/24`, and `matchingDim = 49 / 15`
(strictly between `3` and `4`, not an integer). -/
theorem rectMatMul_two_thirds_witness :
    OmegaBridge.rectExponent 1 1 (2 / 3) = (49 : ℝ) / 24 ∧
    recordVolumeExp ((2 : ℝ) + 2 / 3) 3 = 2 ∧
    matchingDim ((2 : ℝ) + 2 / 3) (OmegaBridge.rectExponent 1 1 (2 / 3)) = (49 : ℝ) / 15 ∧
    ((3 : ℝ) < (49 : ℝ) / 15 ∧ (49 : ℝ) / 15 < 4) := by
  have hw := OmegaBridge.rectExponent_two_thirds_witness.2
  rw [hw]
  refine ⟨rfl, by unfold recordVolumeExp; norm_num, by unfold matchingDim; norm_num, by norm_num⟩

/-- **Prediction 4 — Zero-Cancellation-Gain Bilinear Maps (`m = w > 0`):**
for any bilinear map where cancellation gives no exponent savings (e.g., matrix–vector
multiplication `m = w = 2`, inner/Hadamard product `m = w = 1`, outer product `m = w = 2`),
coincidence fails in **every** finite positive dimension `d > 0`. -/
theorem zeroGain_no_finite_dim {m d : ℝ} (hm : 0 < m) (hd : 0 < d) :
    recordVolumeExp m d < m ∧
    recordVolumeExp 2 d < 2 ∧
    recordVolumeExp 1 d < 1 :=
  ⟨no_coincidence_of_monotone_le_field hd hm le_rfl,
   no_coincidence_of_monotone_le_field hd (by norm_num) le_rfl,
   no_coincidence_of_monotone_le_field hd (by norm_num) le_rfl⟩

/-- **Stout Ring Collapse vs. No-Cancellation 3-D Volume (`arXiv:2412.14441`, Theorems 1 & 2):**
contrasts the three 3-D volume/time regimes for `n × n` matrix multiplication:
1. No-cancellation 3-D mesh (`m = 3`, Stout Theorem 1): `V = n^(9/4)`, `T = n^(3/4)`.
2. Ring 3-D mesh (Stout Theorem 2 / Gentleman 1978 communication floor): `V = n^2`, `T = n^(2/3)`.
3. Abstract 3-D packing of field rank `w = 9/4` (`MeshBridge.packing_omega_work`):
   `V = n^(27/16)`, `T = n^(9/16)`, strictly below Gentleman's communication floor `n^(2/3)`
   (confirming that `V = n^(9/4)` in Stout Theorem 1 is the no-cancellation `m = 3` regime, not
   the ring `w = 9/4` regime). -/
theorem stout_ring_collapse_comparison :
    recordVolumeExp 3 3 = (9 : ℝ) / 4 ∧
    recordTimeExp 3 3 = (3 : ℝ) / 4 ∧
    recordVolumeExp ((9 : ℝ) / 4) 3 = (27 : ℝ) / 16 ∧
    recordTimeExp ((9 : ℝ) / 4) 3 = (9 : ℝ) / 16 ∧
    ((27 : ℝ) / 16 < 2 ∧ (2 : ℝ) < 9 / 4) ∧
    ((9 : ℝ) / 16 < 2 / 3 ∧ (2 : ℝ) / 3 < 3 / 4) := by
  unfold recordVolumeExp recordTimeExp
  norm_num

end OtherBilinearMaps

end

end Unification.CancellationMeet

-- Standard-three axioms audit ([propext, Classical.choice, Quot.sound]) on every theorem.
#print axioms Unification.CancellationMeet.record_packing_volume_and_time
#print axioms Unification.CancellationMeet.recordVolumeExp_add_recordTimeExp
#print axioms Unification.CancellationMeet.recordVolumeExp_cubic_d3
#print axioms Unification.CancellationMeet.record_cubic_d3_spatial_vs_spacetime
#print axioms Unification.CancellationMeet.whole_record_coincide_at_nine_fourths
#print axioms Unification.CancellationMeet.coincidence_iff_mul
#print axioms Unification.CancellationMeet.no_coincidence_of_monotone_le_field
#print axioms Unification.CancellationMeet.coincidence_unique_dim
#print axioms Unification.CancellationMeet.coincidence_iff_dim
#print axioms Unification.CancellationMeet.tripod_coincidence_iff_three
#print axioms Unification.CancellationMeet.tripod_kWork_coincidence_iff_three
#print axioms Unification.CancellationMeet.not_zeroSumFree_of_field
#print axioms Unification.CancellationMeet.whole_vs_record_carrier_separation
#print axioms Unification.CancellationMeet.zeroSumFree_of_faithful_monotone_cost
#print axioms Unification.CancellationMeet.recordUnion_add_self
#print axioms Unification.CancellationMeet.zeroSumFree_recordUnion_of_registrar
#print axioms Unification.CancellationMeet.zeroSumFree_recordUnion
#print axioms Unification.CancellationMeet.zeroSumFree_multiset
#print axioms Unification.CancellationMeet.RecordCarrierIsZeroSumFree.ofFaithfulMonotoneCost
#print axioms Unification.CancellationMeet.recordCarrier_excludes_subtraction
#print axioms Unification.CancellationMeet.polyMul_prediction
#print axioms Unification.CancellationMeet.kDimPolyMul_prediction
#print axioms Unification.CancellationMeet.rectMatMul_d3_active_iff_square
#print axioms Unification.CancellationMeet.rectMatMul_d3_inactive_strict
#print axioms Unification.CancellationMeet.rectMatMul_one_one_matchingDim
#print axioms Unification.CancellationMeet.rectMatMul_two_thirds_witness
#print axioms Unification.CancellationMeet.zeroGain_no_finite_dim
#print axioms Unification.CancellationMeet.stout_ring_collapse_comparison
