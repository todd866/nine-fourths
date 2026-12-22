import Unification.Program.QuantumToHeat
import Unification.Program.HeatToGeometry

/-!
# The composite program: from quantum measurement histories to the geometric record

Premise 33 of `docs/ONTOLOGY.md`: the bridge from quantum mechanics to thermodynamics
(`QuantumToHeat.qmToHeatProgram`) and from thermodynamics to gravity
(`HeatToGeometry.regionGeometryProgram`) composes as one morphism in the category of
stateful programs (`Mealy.comp`).

**The composite** (`unifiedProgram`).
```
List (MeasOp ι β)  ──[ Stage 1: qmToHeatProgram ]──▶  HeatStep β
                   ──[ Stage 2: regionGeometryProgram ]──▶  HeatStep β × (Vec 4 → CutBook 4)
```
Its internal state is `(QMState ι β × ℕ)`: the post-measurement quantum state, the
accumulated outcome record, cumulative heat paid, and the metatime cut index `n`.

**Proved.**
* `unified`: under the named INPUTs (`QuantumInputs`: a `QuantumCutRecord` realizing the
  measurement history with a full initial memory; `FieldInputs`: `LinkField`, `Whole.Links`,
  `Whole.Balanced` over a 4D region `U`), the composite program's output satisfies:
  1. **Quantum Clausius (Stage 1)**: the summed Landauer heats emitted along `xs` telescope
     to `k_B T (S(ρ_t) − S(ρ₀))` and are bounded above by the `QuantumCutRecord`'s exported
     heat (`QuantumCutRecord.quantum_clausius_of_full`).
  2. **Landauer in every cut (Stage 2, every step)**: at every step `k < xs.length`, every
     point `p ∈ U`, and every frame `u`, the geometric record satisfies
     `linksLost u = heat u - waste u`, `0 ≤ waste u`, and `linksLost u ≤ gained u ≤ heat u`.
  3. **Field equation with one `Λ` in the limit (Stage 2, `n → ∞`)**: there exists a unique
     symmetric, conserved tensor field `T : Tensor 4` that the heat reads at every point of
     `U`, satisfying `G + Λ g = 8πG T` with `G = 1/(4ħη)` and one `Λ`, together with the
     pointwise `Whole.consequences` at every `p ∈ U`.
* `unified_not_equation`: for the qubit initial state `|0⟩⟨0|` and any region whole `W`, the
  composite `unifiedProgram bath ket0 W` equals no memoryless equation — deduced directly from
  `NotEquation.not_equation_of_comp_proj` and `QuantumToHeat.qmToHeatProgram_not_equation`.
* `unified_inhabited`: inhabits both `QuantumInputs` (via `tightFullCutRecord` on `ket0`)
  and `FieldInputs` (via `Whole.dust_universe`), showing the hypotheses of `unified` hold
  together non-vacuously.

**INPUT.** `QuantumInputs` (Landauer's second law for the quantum measurement record) and
`FieldInputs` (`LinkField`, `Whole.Links`, `Whole.Balanced`). No assumption ties the finite
measurement history `xs` dynamically to the balls' internal unitaries `(W p n).U`; the
composition chains their types and metatime step index.

**READING.** Unification here is a composition of stateful programs, not a single
memoryless equation mapping quantum states to spacetime curvature.
-/

namespace Unification.Program

open Unification.RegistrationCore Unification.Geometry MeasurementAsErasure Landauer
open Filter Topology Matrix
open Unification.Jacobson (minkowskiMatrix minkowskiTrace IsNull)
open Unification.EntanglementEquilibrium (IsRestFrame)
open CutEquilibrium (z0)
open EntropyFirstLaw (modEnergy)

noncomputable section

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
variable {A M_ball : Vec 4 → ℕ → Type*}
  [∀ p n, Fintype (A p n)] [∀ p n, DecidableEq (A p n)]
  [∀ p n, Fintype (M_ball p n)] [∀ p n, DecidableEq (M_ball p n)]

/-- **The composite program (QM → heat → geometry).** Sequential composition (`Mealy.comp`)
of Stage 1 (`qmToHeatProgram`) and Stage 2 (`regionGeometryProgram`). -/
def unifiedProgram (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (W : ∀ p, Whole 4 (A p) (M_ball p)) :
    Mealy (QMState ι β × ℕ) (MeasOp ι β) (HeatStep β × (Vec 4 → CutBook 4)) :=
  (qmToHeatProgram bath ρ₀).comp (regionGeometryProgram (HeatStep β) W)

/-- **NAMED INPUTS for Stage 1 (QM → heat)** on a finite measurement history `xs`: a
`QuantumCutRecord` (second-law process at every step) matching `xs` with a full initial
memory. -/
structure QuantumInputs (bath : ThermalBath) (ρ₀ : DensityMatrix ι) (xs : List (MeasOp ι β))
    (M_rec : Type*) [Fintype M_rec] [DecidableEq M_rec] where
  /-- INPUT (second law at every measurement step): the cut record realizing the history. -/
  record : QuantumCutRecord bath ι β M_rec
  /-- The record's quantum history matches the input list `xs`. -/
  matchesHist : MatchesHistory record.hist ρ₀ xs
  /-- The record starts at full capacity (`H(init) = ln |M_rec|`). -/
  full : shannonEntropy record.init = Real.log (Fintype.card M_rec : ℝ)

theorem unifiedProgram_run_fst (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (W : ∀ p, Whole 4 (A p) (M_ball p)) (xs : List (MeasOp ι β)) :
    ((unifiedProgram bath ρ₀ W).run xs).map Prod.fst = (qmToHeatProgram bath ρ₀).run xs := by
  unfold unifiedProgram
  rw [Mealy.run_comp, regionGeometryProgram_run_fst]

theorem unifiedProgram_output_cut (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (W : ∀ p, Whole 4 (A p) (M_ball p)) (xs : List (MeasOp ι β)) (k : ℕ) (hk : k < xs.length) :
    (((unifiedProgram bath ρ₀ W).run xs)[k]'(by rw [Mealy.run_length]; exact hk)).2 =
      fun p => CutBook.ofWhole (W p) k := by
  unfold unifiedProgram
  have hlen : ((qmToHeatProgram bath ρ₀).run xs).length = xs.length := Mealy.run_length _ xs
  have hk' : k < ((qmToHeatProgram bath ρ₀).run xs).length := hlen.symm ▸ hk
  have h := regionGeometryProgram_output_cut (HeatStep β) W ((qmToHeatProgram bath ρ₀).run xs) k hk'
  simpa only [Mealy.run_comp] using h

/-- **THEOREM (`unified`).** Composing Stage 1 (`qmToHeatProgram`) and Stage 2
(`regionGeometryProgram`) into `unifiedProgram`: under the named `QuantumInputs` and
`FieldInputs` on a four-dimensional region `U`:
1. **Quantum registration books**: the emitted Stage-1 Landauer heats along `xs` telescope
   to `k_B T (S(ρ_t) − S(ρ₀))`, bounded above by `qinp.record`'s exported heat.
2. **Landauer in every cut**: at every step `k < xs.length`, every point `p ∈ U`, and every
   frame `u`, the emitted geometric cut book satisfies `linksLost u = heat u - waste u`,
   `0 ≤ waste u`, and `linksLost u ≤ gained u ≤ heat u`.
3. **Field equation with one `Λ` in the limit**: there exists a unique symmetric, conserved
   tensor field `T : Tensor 4` read by the heat at every `p ∈ U` with `G + Λ g = 8πG T`
   (`G = 1/(4ħη)`) and one `Λ` across `U`, and at every `p ∈ U` the limit of cuts satisfies
   all conclusions of `Whole.consequences` (Landauer floor met, vanishing mutual
   information, unique blind reading costing nothing in the limit). -/
theorem unified {U : Set (Vec 4)} {bath : ThermalBath} {ρ₀ : DensityMatrix ι}
    {W : ∀ p, Whole 4 (A p) (M_ball p)} {xs : List (MeasOp ι β)}
    {M_rec : Type*} [Fintype M_rec] [DecidableEq M_rec]
    (qinp : QuantumInputs bath ρ₀ xs M_rec) (finp : FieldInputs U W) :
    let out := (unifiedProgram bath ρ₀ W).run xs
    -- (1) Quantum registration heat telescopes and obeys QuantumCutRecord's Clausius floor
    (((out.map Prod.fst).map HeatStep.vnHeat).sum =
        bath.kT * (vonNeumannEntropy ((qmToHeatProgram bath ρ₀).stateAfter xs).ρ -
          vonNeumannEntropy ρ₀) ∧
      ((out.map Prod.fst).map HeatStep.vnHeat).sum ≤ qinp.record.toHistory.heat 0 xs.length) ∧
    -- (2) Landauer books hold in every cut emitted along xs, at every point and frame
    (∀ (k : ℕ) (hk : k < xs.length) (p : Vec 4) (u : Fin 4 → ℝ),
      let b := (out[k]'(by rw [Mealy.run_length]; exact hk)).2 p
      b.linksLost u = b.heat u - b.waste u ∧
        0 ≤ b.waste u ∧
        b.linksLost u ≤ b.gained u ∧ b.gained u ≤ b.heat u) ∧
    -- (3) Field equation with one Λ and conserved T in the limit, plus pointwise consequences
    (∃ T : Tensor 4, T.IsSymm ∧ (∀ b, divTensor (finp.S.metric finp.hη) T b = 0) ∧
      (∀ p ∈ U, ∀ t, (W p).Reads finp.ħ t ↔ t = (finp.F p)ᵀ * atPoint p T * finp.F p) ∧
      (∀ p ∈ U, ∀ a b,
        ev p (Curvature.einsteinTrace (finp.S.metric finp.hη) a b) +
          finp.Λ * ev p ((finp.S.metric finp.hη).g a b) =
        8 * Real.pi * Unification.Jacobson.newtonG finp.ħ finp.η * ev p (T a b)) ∧
      ∀ p ∈ U,
        Whole.Vanishes (fun n u =>
          ((CutBook.ofWhole (W p) n).heat u - (CutBook.ofWhole (W p) n).linksLost u) /
            (CutBook.ofWhole (W p) n).weight) ∧
        Whole.Vanishes (fun n u =>
          (CutBook.ofWhole (W p) n).mutualInfo u / (CutBook.ofWhole (W p) n).weight) ∧
        Whole.Vanishes (fun n u =>
          (CutBook.ofWhole (W p) n).readCost u / (CutBook.ofWhole (W p) n).weight)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [unifiedProgram_run_fst]
    exact ⟨qmToHeat_sum_vnHeat bath ρ₀ xs,
      qmToHeat_le_cutRecord_heat qinp.record qinp.matchesHist qinp.full⟩
  · intro k hk p u
    rw [unifiedProgram_output_cut bath ρ₀ W xs k hk]
    exact CutBook.ofWhole_books (W p) k u
  · obtain ⟨T, hTsymm, hdiv, hreads, hfield⟩ := regionGeometry_field_equation finp
    refine ⟨T, hTsymm, hdiv, hreads, hfield, fun p hp => ?_⟩
    obtain ⟨_, _, ⟨_, hland⟩, hmi, ⟨_, hread⟩, _, _⟩ :=
      pointGeometry_consequences (finp.pointInputs hp)
    exact ⟨hland, hmi, hread⟩

/-- **THEOREM (The composite program is not an equation).** Deduced from Step 2
(`not_equation_of_comp_proj`) and Step 3 (`qmToHeatProgram_not_equation`): for the qubit
initial state `|0⟩⟨0|` and any region whole `W`, `unifiedProgram bath ket0 W` equals no
memoryless equation. -/
theorem unified_not_equation (bath : ThermalBath) (W : ∀ p, Whole 4 (A p) (M_ball p)) :
    ¬ IsEquation (unifiedProgram (β := Bool) bath ket0 W) :=
  not_equation_of_comp_proj Prod.fst
    (regionGeometryProgram_run_fst (HeatStep Bool) W)
    (qmToHeatProgram_not_equation bath)

/-- **THEOREM (Inhabitation of all hypotheses of `unified`).** For any thermal bath, any
nonempty finite set of primes `P`, any `N ≥ 1`, coldness `β > 0`, and radius `a ≠ 0`, both
`QuantumInputs` (on the non-commuting qubit history `[measZ, measX]`) and `FieldInputs` (on
Einstein's static universe with prime-oscillator dust) are inhabited simultaneously. -/
theorem unified_inhabited (bath : ThermalBath) {P : Finset Nat.Primes} (hP : P.Nonempty)
    {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 < β) {a : ℝ} (ha : a ≠ 0) :
    ∃ (W : Vec 4 → Whole 4 (fun _ => FoldThermo.Config P N) (fun _ => FoldThermo.Config P N))
      (_ : QuantumInputs bath ket0 [measZ, measX] Unit)
      (_ : FieldInputs Set.univ W),
      ¬ IsEquation (unifiedProgram (β := Bool) bath ket0 W) := by
  obtain ⟨W, finp, -, -, -⟩ := fieldInputs_inhabited_dust hP hN hβ ha
  let H := MeasOp.toQuantumHistory ket0 id [measZ, measX]
  let qinp : QuantumInputs bath ket0 [measZ, measX] Unit :=
    { record := tightFullCutRecord bath H false
      matchesHist := MeasOp.toQuantumHistory_matches ket0 id [measZ, measX]
      full := tightFullCutRecord_full bath H false }
  exact ⟨W, qinp, finp, unified_not_equation bath W⟩

end

end Unification.Program

#print axioms Unification.Program.unified
#print axioms Unification.Program.unified_not_equation
#print axioms Unification.Program.unified_inhabited
