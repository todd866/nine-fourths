import Unification.Program.QuantumToHeat
import Unification.Program.HeatToGeometry

/-!
# The composite program: from quantum measurement histories to the geometric record

Premises 0 and 33 of `docs/ONTOLOGY.md`: the bridge from quantum mechanics to thermodynamics
(`QuantumToHeat.qmToHeatProgram`) and from thermodynamics to gravity
(`HeatToGeometry.regionGeometryProgram`) composes via `Mealy.comp` (universe-polymorphic;
when state and alphabets share a universe `Type u`, `ProgHom.mk` presents the same
composition as a morphism in `CategoryTheory.Category Alphabet`).

**The composite** (`unifiedProgram`).
```
List (MeasOp ι β)  ──[ Stage 1: qmToHeatProgram ]──▶  HeatStep β
                   ──[ Stage 2: regionGeometryProgram ]──▶  HeatStep β × (Vec 4 → CutBook 4)
```
Its internal state is `(QMState ι β × ℕ)`: the post-measurement quantum state, the
accumulated outcome record, cumulative heat paid, and the geometric cut index `n`.
Stage 2 consumes Stage 1's emitted `HeatStep β` and advances `n ↦ n + 1` **only** when
Stage 1 registered (`0 < h.erasureHeat`), so `n` equals the registration tick count of the
quantum history (`RegistrationCore.TickCount`).

**Proved.**
* `unifiedProgram_state_cut`, `unifiedProgram_cut_eq_tickCount`,
  `unifiedProgram_cut_zero_of_no_reg`: the geometric cut index reached after `xs` equals
  the registration count of Stage 1's output (and equals `H.regTickCount.count xs.length`
  for any matching `QuantumHistory`); a history with no registration leaves the geometry at
  cut `0`.
* `unifiedProgram_qubit_zero_reg`, `unifiedProgram_qubit_order_changes_cut`,
  `unifiedProgram_qubit_growing_seq`: concrete qubit witnesses on `|0⟩⟨0|` showing `[measZ, measZ]`
  stays at cut `0`, `[measZ, measX]` reaches cut `1` while `[measX, measZ]` reaches cut `2`,
  and `List.replicate m measX` reaches cut `m` (`→ ∞`).
* `unified`: under the named INPUTs (`QuantumInputs`: a `QuantumCutRecord` realizing `xs`
  with a full initial memory; `FieldInputs`: `LinkField`, `Whole.Links`, `Whole.Balanced`
  over a 4D region `U`) and any sequence of quantum measurement histories `seq` whose
  registration count tends to infinity, the composite program satisfies:
  1. **Quantum Clausius and tick count (Stage 1 → Stage 2 along `xs`)**: the summed Landauer
     heats emitted along `xs` telescope to `k_B T (S(ρ_t) − S(ρ₀))`, are bounded above by
     `qinp.record`'s exported heat (`QuantumCutRecord.quantum_clausius_of_full`), and the
     cut index reached by `unifiedProgram` equals `qinp.record.hist.regTickCount.count xs.length`.
  2. **Landauer in every emitted cut (Stage 2 along `xs`)**: at every step `k < xs.length`,
     every point `p : Vec 4`, and every frame `u`, the emitted geometric cut book satisfies
     `linksLost u = heat u - waste u`, `0 ≤ waste u`, and `linksLost u ≤ gained u ≤ heat u`.
  3. **Field equation with one `Λ` along the growing-registration runs `seq`**: there exists
     a symmetric, conserved tensor field `T : Tensor 4` (`T.IsSymm`, `divTensor = 0`) such
     that at every `p ∈ U` the cuts `unifiedCutReached bath ρ₀ W (seq m) p` reached by
     `unifiedProgram` uniquely read `(finp.F p)ᵀ * atPoint p T * finp.F p` via their matter
     heats as `m → ∞`, their link deficits converge to `u ⬝ᵥ (G_p *ᵥ u) - finp.Λ`, and
     `G + Λ g = 8πG T` holds with `G = 1/(4ħη)` and one `Λ` across `U`. (Symmetry,
     `divTensor = 0`, and `G + Λ g = 8πG T` are statements about the limiting tensor field `T`
     uniquely determined by the run's cuts.) From `Whole.consequences`, `unified` keeps
     **exactly** these five pointwise conclusions: (i) unique tensor `T` read by the heat
     along `seq`, (ii) `G + Λ g = 8πG T`, (iii) Landauer floor met in the limit
     `((b m p).heat u - (b m p).linksLost u) / (b m p).weight → 0`, (iv) vanishing mutual
     information `(b m p).mutualInfo u / (b m p).weight → 0`, and (v) vanishing blind-reading
     cost `(b m p).readCost u / (b m p).weight → 0`. The remaining four pointwise clauses of
     `Whole.consequences` (time-time order-face, blind-reading uniqueness & `readCost ≤ waste`,
     `LinksHotter` energy nonnegativity, and unbounded single-cut error when `T` is not a
     multiple of the metric) are proved in `HeatToGeometry.pointGeometry_consequences`.
* `unified_not_equation`: for the qubit initial state `|0⟩⟨0|` (`ket0`) and any region whole
  `W`, `unifiedProgram bath ket0 W` equals no memoryless equation — deduced via
  `NotEquation.not_equation_of_comp_proj` from `QuantumToHeat.qmToHeatProgram_not_equation`
  (which rests on the non-commuting order `[measZ, measX]` vs `[measX, measZ]`).
* `unified_inhabited`: inhabits `QuantumInputs` on `M = Bool` (the 1-bit outcome-storing
  `tightFullCutRecord` on `ket0`), `FieldInputs` (via `Whole.dust_universe`), and the
  growing-registration qubit sequence `m ↦ List.replicate m measX`, showing all hypotheses
  of `unified` hold together non-vacuously.

**INPUT.** `QuantumInputs` (Landauer's second law for the quantum measurement record) and
`FieldInputs` (`LinkField`, `Whole.Links`, `Whole.Balanced`). Stage 2 reads Stage 1's
registration tick count (`0 < erasureHeat`) to advance the cut index, while nothing here
derives the balls' internal unitaries `(W p n).U` dynamically from `xs`.

**READING.** Unification here is a composition of stateful programs where quantum
registrations drive the geometric cut count (premise 0), not a single memoryless equation
mapping quantum states to spacetime curvature.
-/

namespace Unification.Program

open Unification.RegistrationCore Unification.Geometry MeasurementAsErasure Landauer
open Filter Topology Matrix
open Unification.Jacobson (minkowskiMatrix minkowskiTrace IsNull)
open Unification.EntanglementEquilibrium (IsRestFrame)

noncomputable section

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
variable {A M_ball : Vec 4 → ℕ → Type*}
  [∀ p n, Fintype (A p n)] [∀ p n, DecidableEq (A p n)]
  [∀ p n, Fintype (M_ball p n)] [∀ p n, DecidableEq (M_ball p n)]

/-- **The composite program (QM → heat → geometry).** Sequential composition (`Mealy.comp`)
of Stage 1 (`qmToHeatProgram`) and Stage 2 (`regionGeometryProgram`), where Stage 2
advances its geometric cut index only on steps where Stage 1 registered (`0 < erasureHeat`). -/
def unifiedProgram (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (W : ∀ p, Whole 4 (A p) (M_ball p)) :
    Mealy (QMState ι β × ℕ) (MeasOp ι β) (HeatStep β × (Vec 4 → CutBook 4)) :=
  (qmToHeatProgram bath ρ₀).comp (regionGeometryProgram β W)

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

/-- **THEOREM (Geometry cut index equals Stage 1 registration count).** After running a
measurement history `xs`, the geometric cut state of `unifiedProgram` equals the number of
registered steps emitted by `qmToHeatProgram`. -/
theorem unifiedProgram_state_cut (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (W : ∀ p, Whole 4 (A p) (M_ball p)) (xs : List (MeasOp ι β)) :
    ((unifiedProgram bath ρ₀ W).stateAfter xs).2 =
      registrationCount ((qmToHeatProgram bath ρ₀).run xs) := by
  unfold unifiedProgram Mealy.stateAfter
  change (((qmToHeatProgram bath ρ₀).comp (regionGeometryProgram β W)).runFrom
    ((qmToHeatProgram bath ρ₀).init, (regionGeometryProgram β W).init) xs).1.2 = _
  rw [Mealy.runFrom_comp]
  exact regionGeometryProgram_stateAfter β W ((qmToHeatProgram bath ρ₀).run xs)

/-- **THEOREM (Geometry cut index equals the quantum history's `TickCount`).** For any
`QuantumHistory` matching `xs`, the cut reached by `unifiedProgram` equals
`H.regTickCount.count xs.length` (and `(qmTickCount bath ρ₀ xs).count xs.length`). -/
theorem unifiedProgram_cut_eq_tickCount (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (W : ∀ p, Whole 4 (A p) (M_ball p)) {H : QuantumHistory ι β} {xs : List (MeasOp ι β)}
    (hmatch : MatchesHistory H ρ₀ xs) :
    (((unifiedProgram bath ρ₀ W).stateAfter xs).2 : ℝ) = H.regTickCount.count xs.length := by
  rw [unifiedProgram_state_cut]
  exact qmToHeat_regCount_eq_history_tickCount bath ρ₀ hmatch

/-- **THEOREM (No registration leaves geometry at cut `0`).** If no step along `xs`
registers (`¬ h.registered`), `unifiedProgram` stays at cut `0`. -/
theorem unifiedProgram_cut_zero_of_no_reg (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (W : ∀ p, Whole 4 (A p) (M_ball p)) (xs : List (MeasOp ι β))
    (h0 : ∀ h ∈ (qmToHeatProgram bath ρ₀).run xs, ¬ h.registered) :
    ((unifiedProgram bath ρ₀ W).stateAfter xs).2 = 0 := by
  rw [unifiedProgram_state_cut, registrationCount_eq_zero_of_all_not_registered h0]

theorem unifiedProgram_output_cut (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (W : ∀ p, Whole 4 (A p) (M_ball p)) (xs : List (MeasOp ι β)) (k : ℕ) (hk : k < xs.length) :
    (((unifiedProgram bath ρ₀ W).run xs)[k]'(by rw [Mealy.run_length]; exact hk)).2 =
      fun p => CutBook.ofWhole (W p)
        (registrationCount (((qmToHeatProgram bath ρ₀).run xs).take (k + 1))) := by
  unfold unifiedProgram
  have hlen : ((qmToHeatProgram bath ρ₀).run xs).length = xs.length := Mealy.run_length _ xs
  have hk' : k < ((qmToHeatProgram bath ρ₀).run xs).length := hlen.symm ▸ hk
  have h := regionGeometryProgram_output_cut β W ((qmToHeatProgram bath ρ₀).run xs) k hk'
  simpa only [Mealy.run_comp] using h

/-- The geometric cut field reached by `unifiedProgram` after running `xs`. -/
def unifiedCutReached (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (W : ∀ p, Whole 4 (A p) (M_ball p)) (xs : List (MeasOp ι β)) : Vec 4 → CutBook 4 :=
  fun p => CutBook.ofWhole (W p) (((unifiedProgram bath ρ₀ W).stateAfter xs).2)

/-- On any nonempty history `xs`, `unifiedCutReached` equals the geometric cut field in the
last output emitted by `(unifiedProgram bath ρ₀ W).run xs`. -/
theorem unifiedCutReached_eq_getLast (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (W : ∀ p, Whole 4 (A p) (M_ball p)) {xs : List (MeasOp ι β)} (hne : xs ≠ []) :
    unifiedCutReached bath ρ₀ W xs =
      (((unifiedProgram bath ρ₀ W).run xs).getLast
        (by intro h; apply hne; have := congrArg List.length h; simp at this; exact this)).2 := by
  have hne' : (qmToHeatProgram bath ρ₀).run xs ≠ [] := by
    intro h
    apply hne
    have := congrArg List.length h
    simp at this
    exact this
  have hlast := regionCutReached_eq_getLast (β := β) W hne'
  have hstate : ((unifiedProgram bath ρ₀ W).stateAfter xs).2 =
      (regionGeometryProgram β W).stateAfter ((qmToHeatProgram bath ρ₀).run xs) := by
    rw [unifiedProgram_state_cut, regionGeometryProgram_stateAfter]
  have hcut : unifiedCutReached bath ρ₀ W xs =
      regionCutReached W ((qmToHeatProgram bath ρ₀).run xs) := by
    funext p
    simp only [unifiedCutReached, regionCutReached, hstate]
  rw [hcut, hlast]
  simp only [unifiedProgram, Mealy.run_comp]

/-- **THEOREM (`unified`).** Composing Stage 1 (`qmToHeatProgram`) and Stage 2
(`regionGeometryProgram`) into `unifiedProgram`: under the named `QuantumInputs` (on `xs`),
`FieldInputs` (on a 4D region `U`), and any sequence of quantum measurement histories `seq`
whose registration count tends to infinity:
1. **Quantum registration books and tick count along `xs`**: the emitted Stage-1 Landauer
   heats telescope to `k_B T (S(ρ_t) − S(ρ₀))`, bounded above by `qinp.record`'s exported
   heat, and the geometric cut index reached equals `qinp.record.hist.regTickCount.count xs.length`.
2. **Landauer in every cut emitted along `xs`**: at every step `k < xs.length`, every point
   `p : Vec 4`, and every frame `u`, the emitted geometric cut book satisfies
   `linksLost u = heat u - waste u`, `0 ≤ waste u`, and `linksLost u ≤ gained u ≤ heat u`.
3. **Field equation with one `Λ` along the growing-registration runs `seq`**: let
   `b m := unifiedCutReached bath ρ₀ W (seq m)`. There exists a symmetric, conserved tensor
   field `T : Tensor 4` (`T.IsSymm`, `divTensor = 0`) such that at every `p ∈ U`:
   * the cuts `b m p` reached by `unifiedProgram` uniquely read `(finp.F p)ᵀ * atPoint p T * finp.F p`
     via their matter heats in every rest frame as `m → ∞`;
   * the link deficits `(b m p).linksLost u / (finp.η * (b m p).weight)` converge to
     `u ⬝ᵥ (G_p *ᵥ u) - finp.Λ` in every rest frame as `m → ∞`;
   * `G + Λ g = 8πG T` holds with `G = 1/(4ħη)` and one `Λ` across `U` (an algebraic
     identity on the limiting tensor field `T`, along with symmetry and `divTensor = 0`);
   * from `Whole.consequences`, `unified` keeps **exactly** these three additional run-limit
     conclusions at every `p ∈ U` and rest frame `u` as `m → ∞`:
     (a) Landauer floor met: `((b m p).heat u - (b m p).linksLost u) / (b m p).weight → 0`,
     (b) vanishing mutual information: `(b m p).mutualInfo u / (b m p).weight → 0`,
     (c) vanishing blind-reading cost: `(b m p).readCost u / (b m p).weight → 0`.
     (The other four pointwise clauses of `Whole.consequences` — order-face, blind-reading
     uniqueness & `readCost ≤ waste`, `LinksHotter` energy nonnegativity, and unbounded
     single-cut error — are in `HeatToGeometry.pointGeometry_consequences`.) -/
theorem unified {U : Set (Vec 4)} {bath : ThermalBath} {ρ₀ : DensityMatrix ι}
    {W : ∀ p, Whole 4 (A p) (M_ball p)} {xs : List (MeasOp ι β)}
    {M_rec : Type*} [Fintype M_rec] [DecidableEq M_rec]
    (qinp : QuantumInputs bath ρ₀ xs M_rec) (finp : FieldInputs U W)
    (seq : ℕ → List (MeasOp ι β))
    (hgrow : Tendsto (fun m => registrationCount ((qmToHeatProgram bath ρ₀).run (seq m))) atTop atTop) :
    let out := (unifiedProgram bath ρ₀ W).run xs
    let b : ℕ → Vec 4 → CutBook 4 := fun m => unifiedCutReached bath ρ₀ W (seq m)
    -- (1) Quantum registration heat telescopes, obeys Clausius, and drives the cut tick count
    ((((out.map Prod.fst).map HeatStep.vnHeat).sum =
        bath.kT * (vonNeumannEntropy ((qmToHeatProgram bath ρ₀).stateAfter xs).ρ -
          vonNeumannEntropy ρ₀) ∧
      ((out.map Prod.fst).map HeatStep.vnHeat).sum ≤ qinp.record.toHistory.heat 0 xs.length) ∧
      (((unifiedProgram bath ρ₀ W).stateAfter xs).2 : ℝ) =
        qinp.record.hist.regTickCount.count xs.length) ∧
    -- (2) Landauer books hold in every cut emitted along xs, at every point and frame
    (∀ (k : ℕ) (hk : k < xs.length) (p : Vec 4) (u : Fin 4 → ℝ),
      let c := (out[k]'(by rw [Mealy.run_length]; exact hk)).2 p
      c.linksLost u = c.heat u - c.waste u ∧
        0 ≤ c.waste u ∧
        c.linksLost u ≤ c.gained u ∧ c.gained u ≤ c.heat u) ∧
    -- (3) Field equation with one Λ and conserved T along seq, plus the 3 kept Vanishes limits
    (∃ T : Tensor 4, T.IsSymm ∧ (∀ a, divTensor (finp.S.metric finp.hη) T a = 0) ∧
      (∀ p ∈ U, ∀ t, (t.IsSymm ∧ ∀ u, IsRestFrame u →
          Tendsto (fun m => finp.ħ / (2 * Real.pi) * (b m p).heat u / (b m p).weight) atTop
            (𝓝 (u ⬝ᵥ (t *ᵥ u)))) ↔
        t = (finp.F p)ᵀ * atPoint p T * finp.F p) ∧
      (∀ p ∈ U, ∀ u, IsRestFrame u →
        Tendsto (fun m => (b m p).linksLost u / (finp.η * (b m p).weight)) atTop
          (𝓝 (u ⬝ᵥ (((finp.F p)ᵀ * atPoint p (Curvature.einsteinTrace (finp.S.metric finp.hη)) *
            finp.F p) *ᵥ u) - finp.Λ))) ∧
      (∀ p ∈ U, ∀ a c,
        ev p (Curvature.einsteinTrace (finp.S.metric finp.hη) a c) +
          finp.Λ * ev p ((finp.S.metric finp.hη).g a c) =
        8 * Real.pi * Unification.Jacobson.newtonG finp.ħ finp.η * ev p (T a c)) ∧
      ∀ p ∈ U, ∀ u, IsRestFrame u →
        Tendsto (fun m => ((b m p).heat u - (b m p).linksLost u) / (b m p).weight) atTop (𝓝 0) ∧
        Tendsto (fun m => (b m p).mutualInfo u / (b m p).weight) atTop (𝓝 0) ∧
        Tendsto (fun m => (b m p).readCost u / (b m p).weight) atTop (𝓝 0)) := by
  dsimp only
  let heatSeq : ℕ → List (HeatStep β) := fun m => (qmToHeatProgram bath ρ₀).run (seq m)
  have hgrow_reg : Tendsto (fun m => (regionGeometryProgram β W).stateAfter (heatSeq m)) atTop atTop := by
    simpa [heatSeq, regionGeometryProgram_stateAfter] using hgrow
  have hb_eq : ∀ m, unifiedCutReached bath ρ₀ W (seq m) = regionCutReached W (heatSeq m) := by
    intro m
    funext p
    simp only [unifiedCutReached, regionCutReached, unifiedProgram_state_cut,
      regionGeometryProgram_stateAfter, heatSeq]
  refine ⟨?_, ?_, ?_⟩
  · rw [unifiedProgram_run_fst]
    exact ⟨⟨qmToHeat_sum_vnHeat bath ρ₀ xs,
        qmToHeat_le_cutRecord_heat qinp.record qinp.matchesHist qinp.full⟩,
      unifiedProgram_cut_eq_tickCount bath ρ₀ W qinp.matchesHist⟩
  · intro k hk p u
    rw [unifiedProgram_output_cut bath ρ₀ W xs k hk]
    exact CutBook.ofWhole_books (W p) _ u
  · obtain ⟨T, hTsymm, hdiv, hreads, hlinks, hfield⟩ :=
      regionGeometry_field_equation finp heatSeq hgrow_reg
    refine ⟨T, hTsymm, hdiv, ?_, ?_, hfield, ?_⟩
    · intro p hp t
      simpa only [hb_eq] using hreads p hp t
    · intro p hp u hu
      simpa only [hb_eq] using hlinks p hp u hu
    · intro p hp u hu
      have hgrow_pt : Tendsto (fun m => (pointGeometryProgram β (W p)).stateAfter (heatSeq m)) atTop atTop := by
        simpa [heatSeq, pointGeometryProgram_stateAfter] using hgrow
      obtain ⟨_, _, ⟨_, hland⟩, hmi, ⟨_, hread⟩, _, _⟩ :=
        pointGeometry_consequences (finp.pointInputs hp) heatSeq hgrow_pt
      have hbp : ∀ m, unifiedCutReached bath ρ₀ W (seq m) p = pointCutReached (W p) (heatSeq m) := by
        intro m
        simp only [unifiedCutReached, pointCutReached, unifiedProgram_state_cut,
          pointGeometryProgram_stateAfter, heatSeq]
      simpa only [hbp] using ⟨hland u hu, hmi u hu, hread u hu⟩

/-! ## Concrete qubit witnesses on `unifiedProgram` -/

/-- On `|0⟩⟨0|`, `[measZ, measZ]` produces zero registrations and leaves the geometric cut at `0`. -/
theorem unifiedProgram_qubit_zero_reg (bath : ThermalBath) (W : ∀ p, Whole 4 (A p) (M_ball p)) :
    ((unifiedProgram (β := Bool) bath ket0 W).stateAfter [measZ, measZ]).2 = 0 := by
  rw [unifiedProgram_state_cut, qubit_measZ_ket0_zero_reg]

/-- On `|0⟩⟨0|`, the measurement order changes which geometric cut Stage 2 reaches:
`[measZ, measX]` reaches cut `1` whereas `[measX, measZ]` reaches cut `2`. -/
theorem unifiedProgram_qubit_order_changes_cut (bath : ThermalBath)
    (W : ∀ p, Whole 4 (A p) (M_ball p)) :
    ((unifiedProgram (β := Bool) bath ket0 W).stateAfter [measZ, measX]).2 = 1 ∧
      ((unifiedProgram (β := Bool) bath ket0 W).stateAfter [measX, measZ]).2 = 2 := by
  rw [unifiedProgram_state_cut, unifiedProgram_state_cut]
  exact qubit_diff_reg_count bath

/-- On `|0⟩⟨0|`, running `m` copies of `measX` advances the geometry of `unifiedProgram`
to cut `m`, so the reached cut index (and Stage 1 registration count) tends to infinity as
`m → ∞`. -/
theorem unifiedProgram_qubit_growing_seq (bath : ThermalBath)
    (W : ∀ p, Whole 4 (A p) (M_ball p)) :
    Tendsto (fun m => ((unifiedProgram (β := Bool) bath ket0 W).stateAfter
      (List.replicate m measX)).2) atTop atTop := by
  simp only [unifiedProgram_state_cut, qubit_measX_ket0_reg_count]
  exact tendsto_id

/-- **THEOREM (The composite program is not an equation).** Deduced from Step 2
(`not_equation_of_comp_proj`) and Step 3 (`qmToHeatProgram_not_equation`, resting on
`[measZ, measX]` vs `[measX, measZ]`): for the qubit initial state `|0⟩⟨0|` (`ket0`) and
any region whole `W`, `unifiedProgram bath ket0 W` equals no memoryless equation. -/
theorem unified_not_equation (bath : ThermalBath) (W : ∀ p, Whole 4 (A p) (M_ball p)) :
    ¬ IsEquation (unifiedProgram (β := Bool) bath ket0 W) :=
  not_equation_of_comp_proj Prod.fst
    (regionGeometryProgram_run_fst Bool W)
    (qmToHeatProgram_not_equation bath)

/-- **THEOREM (Inhabitation of all hypotheses of `unified`).** For any thermal bath, any
nonempty finite set of primes `P`, any `N ≥ 1`, coldness `β > 0`, and radius `a ≠ 0`,
`QuantumInputs` (with a 1-bit outcome-storing memory `M = Bool` on `[measZ, measX]` from
`ket0`), `FieldInputs` (on Einstein's static universe with prime-oscillator dust), and a
sequence of qubit measurement histories `seq` whose registration count tends to infinity
are inhabited simultaneously. -/
theorem unified_inhabited (bath : ThermalBath) {P : Finset Nat.Primes} (hP : P.Nonempty)
    {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 < β) {a : ℝ} (ha : a ≠ 0) :
    ∃ (W : Vec 4 → Whole 4 (fun _ => FoldThermo.Config P N) (fun _ => FoldThermo.Config P N))
      (_ : QuantumInputs bath ket0 [measZ, measX] Bool)
      (_ : FieldInputs Set.univ W)
      (seq : ℕ → List (MeasOp Bool Bool)),
      Tendsto (fun m => registrationCount ((qmToHeatProgram (β := Bool) bath ket0).run (seq m)))
        atTop atTop ∧
      ¬ IsEquation (unifiedProgram (β := Bool) bath ket0 W) := by
  obtain ⟨W, finp, -, -, -⟩ := fieldInputs_inhabited_dust hP hN hβ ha
  let H := MeasOp.toQuantumHistory ket0 id [measZ, measX]
  let qinp : QuantumInputs bath ket0 [measZ, measX] Bool :=
    { record := tightFullCutRecord bath H false
      matchesHist := MeasOp.toQuantumHistory_matches ket0 id [measZ, measX]
      full := tightFullCutRecord_full bath H false }
  exact ⟨W, qinp, finp, fun m => List.replicate m measX,
    by simpa only [← unifiedProgram_state_cut bath ket0 W] using
      unifiedProgram_qubit_growing_seq bath W,
    unified_not_equation bath W⟩

end

end Unification.Program

#print axioms Unification.Program.unifiedProgram_state_cut
#print axioms Unification.Program.unifiedProgram_cut_eq_tickCount
#print axioms Unification.Program.unifiedProgram_cut_zero_of_no_reg
#print axioms Unification.Program.unifiedCutReached_eq_getLast
#print axioms Unification.Program.unified
#print axioms Unification.Program.unifiedProgram_qubit_zero_reg
#print axioms Unification.Program.unifiedProgram_qubit_order_changes_cut
#print axioms Unification.Program.unifiedProgram_qubit_growing_seq
#print axioms Unification.Program.unified_not_equation
#print axioms Unification.Program.unified_inhabited
