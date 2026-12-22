import Unification.Program.QuantumToHeat
import Unification.Program.HeatToGeometry

/-!
# The composite program: from selective quantum measurement histories to the geometric record

Premises 0 and 33 of `docs/ONTOLOGY.md`: the bridge from selective quantum mechanics to
thermodynamics (`QuantumToHeat.qmToHeatProgram`) and from thermodynamics to gravity
(`HeatToGeometry.regionGeometryProgram`) composes via `Mealy.comp` (universe-polymorphic;
when state and alphabets share a universe `Type u`, `ProgHom.mk` presents the same
composition as a morphism in `CategoryTheory.Category Alphabet`).

**The composite** (`unifiedProgram`).
```
List (MeasOp ι β × β)  ──[ Stage 1: qmToHeatProgram (selective) ]──▶  HeatStep β
                       ──[ Stage 2: regionGeometryProgram ]─────────▶  HeatStep β × (Vec 4 → CutBook 4)
```
Its internal state is `(QMState ι β × ℕ)`: the conditional post-outcome quantum state,
cumulative branch probability, accumulated outcome record, cumulative selective heats, and
the geometric cut index `n`. Stage 2 consumes Stage 1's emitted `HeatStep β` and advances
`n ↦ n + 1` **only** when Stage 1 selectively registered (`0 < h.surprisalHeat`, i.e.,
`0 < p < 1`), so `n` equals Stage 1's selective registration tick count
(`RegistrationCore.TickCount`).

**Proved.**
* `unifiedProgram_state_cut`, `unifiedProgram_cut_eq_tickCount`,
  `unifiedProgram_cut_zero_of_no_reg`: the geometric cut index reached after `xs` equals
  the selective registration count of Stage 1's output (matching `(qmTickCount bath ρ₀ xs).count xs.length`
  and, along any stream prefix, `(qmStreamTickCount bath ρ₀ stream).count m`); a history
  with no registration leaves the geometry at cut `0`.
* `unifiedProgram_qubit_zero_reg`, `unifiedProgram_qubit_repeat_measX_cut_one`,
  `unifiedProgram_qubit_order_changes_cut`, `unifiedProgram_qubit_growing_alternating`:
  concrete selective qubit witnesses on `|0⟩⟨0|` showing `[(measZ, false), (measZ, false)]`
  stays at cut `0`, repeating `(measX, false)` (`[(measX, false), (measX, false)]` and
  `List.replicate (m + 1) (measX, false)`) stays at cut `1`, `[(measZ, false), (measX, false)]`
  reaches cut `1` while `[(measX, false), (measZ, false)]` reaches cut `2`, and the
  alternating non-commuting sequence `alternatingZX m` reaches cut `m` (`→ ∞`).
* `unified`: stated on **one single infinite selective measurement history**
  `stream : ℕ → MeasOp ι β × β` (prefixes `streamPrefix stream m`, with measurement stream
  `opStream k := (stream k).1`), under one `QuantumStreamInputs` matching that same
  `opStream`, one `FieldInputs` on a 4D region `U`, validity `ValidBranch ρ₀ (streamPrefix stream m)`
  for all `m`, and unbounded selective registration count along `streamPrefix stream m`:
  1. **Selective ↔ ensemble Quantum Clausius and cut tick count (for every prefix `m`)**:
     averaging Stage 1's selective trajectories over `qinp.record.hist.seqDist m` recovers
     the ensemble state `qinp.record.hist.state m` (rotated back to lab frame) and satisfies
     `k_B T (S(Q.hist.state m) − S(ρ₀)) ≤ 𝔼[totalSurprisalHeat] = 𝔼[totalCondErasureHeat] = k_B T H(Q.hist.seqDist m) ≤ Q.toHistory.heat 0 m`;
     along the realized trajectory `streamPrefix stream m`, the reached geometric cut index
     equals `(qmStreamTickCount bath ρ₀ stream).count m`.
  2. **Landauer in every emitted cut (for every prefix `m` and step `k < m`)**: at every
     point `p : Vec 4` and every frame `u`, the emitted geometric cut book satisfies
     `linksLost u = heat u - waste u`, `0 ≤ waste u`, and `linksLost u ≤ gained u ≤ heat u`.
  3. **Field equation with one `Λ` along the same stream prefixes `streamPrefix stream m`**:
     there exists a symmetric, conserved tensor field `T : Tensor 4` (`T.IsSymm`,
     `divTensor = 0`) such that at every `p ∈ U` the cuts `b m p := unifiedCutReached bath ρ₀ W (streamPrefix stream m) p`
     uniquely determine **both** the frame matrix `(finp.F p)ᵀ * atPoint p T * finp.F p` and
     the pointwise tensor `atPoint p T` via their matter heats as `m → ∞` (on `U = Set.univ`
     this fixes `T` everywhere; outside a proper subset `U ⊂ Vec 4`, `T` is not constrained
     by the cuts on `U`), their link deficits converge to `u ⬝ᵥ (G_p *ᵥ u) - finp.Λ`, and
     `G + Λ g = 8πG T` holds with `G = 1/(4ħη)` and one `Λ` across `U`. From
     `Whole.consequences`, `unified` keeps **exact** five pointwise conclusions: (i) tensor
     `T` unique on `U` read by the heat along `streamPrefix stream m`, (ii) `G + Λ g = 8πG T`,
     (iii) Landauer floor met in the limit `((b m p).heat u - (b m p).linksLost u) / (b m p).weight → 0`,
     (iv) vanishing mutual information `(b m p).mutualInfo u / (b m p).weight → 0`, and
     (v) vanishing blind-reading cost `(b m p).readCost u / (b m p).weight → 0`. The remaining
     four pointwise clauses of `Whole.consequences` (order-face, blind-reading uniqueness &
     `readCost ≤ waste`, `LinksHotter` energy nonnegativity, and unbounded single-cut error)
     are proved in `HeatToGeometry.pointGeometry_consequences`.
* `unified_not_equation`: for the qubit initial state `|0⟩⟨0|` (`ket0`) and any region whole
  `W`, `unifiedProgram bath ket0 W` equals no memoryless equation — deduced via
  `NotEquation.not_equation_of_comp_proj` from `QuantumToHeat.qmToHeatProgram_not_equation`
  (which rests on the selective non-commuting order `[(measZ, false), (measX, false)]` vs
  `[(measX, false), (measZ, false)]`).
* `unified_inhabited`: inhabits all hypotheses of `unified` simultaneously on **one single
  alternating non-commuting qubit stream** `alternatingZXStep` (`(measX, false), (measZ, false), …`):
  `QuantumStreamInputs` on `M = Bool` (`tightFullCutRecord` matching `alternatingZXStep`),
  `FieldInputs` on `Set.univ` (`Whole.dust_universe`), validity (`branchProb = (1/2)^m > 0`),
  and unbounded registration count (`m → ∞`), together with `¬ IsEquation`.

**INPUT.** `QuantumStreamInputs` (Landauer's second law for the quantum measurement record)
and `FieldInputs` (`LinkField`, `Whole.Links`, `Whole.Balanced`).

**What is not yet shown (Stage 1 → Stage 2 decoupling).**
`regionGeometryProgram` collapses each Stage-1 `HeatStep β` to a single spatially uniform
1-bit registration tick `h.tick ∈ {0, 1}`, advancing every point `p : Vec 4` in lockstep.
Because `bath.kT > 0` cancels out of `0 < bath.kT * (-Real.log p)`, `unifiedCutReached`
depends on Stage 1 solely through that global tick count — independent of `bath.kT`, the
magnitudes of `surprisalHeat` or `condErasureHeat`, `finp`, and `(W p n).ρ`, `(W p n).U`,
or `(W p n).ℓ`. Under `hgrow`, clause (3) is subsequence convergence along this spatially
uniform index into a pre-given family of balls `W` with uncoupled `bath`. Nothing here
derives `(W p n).U`, `(W p n).ρ`, `(W p n).ℓ`, or local point-dependent clock rates from
the quantum measurement history.

**READING.** Unification here is a composition of stateful programs where selective quantum
registrations drive the geometric cut index (premise 0), not a single memoryless equation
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

/-- **The composite program (QM → heat → geometry, selective).** Sequential composition
(`Mealy.comp`) of Stage 1 (`qmToHeatProgram`, selective) and Stage 2 (`regionGeometryProgram`),
where Stage 2 advances its geometric cut index only on steps where Stage 1 selectively
registered (`0 < h.surprisalHeat`). -/
def unifiedProgram (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (W : ∀ p, Whole 4 (A p) (M_ball p)) :
    Mealy (QMState ι β × ℕ) (MeasOp ι β × β) (HeatStep β × (Vec 4 → CutBook 4)) :=
  (qmToHeatProgram bath ρ₀).comp (regionGeometryProgram β W)

/-- **NAMED INPUTS for Stage 1 (QM → heat)** on an infinite measurement stream `opStream`:
a `QuantumCutRecord` (second-law process at every step) matching `opStream` with a full
initial memory. -/
structure QuantumStreamInputs (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (opStream : ℕ → MeasOp ι β) (M_rec : Type*) [Fintype M_rec] [DecidableEq M_rec] where
  /-- INPUT (second law at every measurement step): the cut record realizing the stream. -/
  record : QuantumCutRecord bath ι β M_rec
  /-- The record's quantum history matches the lab-frame measurement stream `opStream`. -/
  matchesStream : MatchesStream record.hist ρ₀ opStream
  /-- The record starts at full capacity (`H(init) = ln |M_rec|`). -/
  full : shannonEntropy record.init = Real.log (Fintype.card M_rec : ℝ)

theorem unifiedProgram_run_fst (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (W : ∀ p, Whole 4 (A p) (M_ball p)) (xs : List (MeasOp ι β × β)) :
    ((unifiedProgram bath ρ₀ W).run xs).map Prod.fst = (qmToHeatProgram bath ρ₀).run xs := by
  unfold unifiedProgram
  rw [Mealy.run_comp, regionGeometryProgram_run_fst]

/-- **THEOREM (Geometry cut index equals Stage 1 selective registration count).** After
running a selective measurement-outcome history `xs`, the geometric cut state of
`unifiedProgram` equals the number of registered steps emitted by `qmToHeatProgram`. -/
theorem unifiedProgram_state_cut (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (W : ∀ p, Whole 4 (A p) (M_ball p)) (xs : List (MeasOp ι β × β)) :
    ((unifiedProgram bath ρ₀ W).stateAfter xs).2 =
      registrationCount ((qmToHeatProgram bath ρ₀).run xs) := by
  unfold unifiedProgram Mealy.stateAfter
  change (((qmToHeatProgram bath ρ₀).comp (regionGeometryProgram β W)).runFrom
    ((qmToHeatProgram bath ρ₀).init, (regionGeometryProgram β W).init) xs).1.2 = _
  rw [Mealy.runFrom_comp]
  exact regionGeometryProgram_stateAfter β W ((qmToHeatProgram bath ρ₀).run xs)

/-- **THEOREM (Geometry cut index equals the selective `TickCount`).** -/
theorem unifiedProgram_cut_eq_tickCount (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (W : ∀ p, Whole 4 (A p) (M_ball p)) (xs : List (MeasOp ι β × β)) :
    (((unifiedProgram bath ρ₀ W).stateAfter xs).2 : ℝ) =
      (qmTickCount bath ρ₀ xs).count xs.length := by
  rw [unifiedProgram_state_cut, qmTickCount_length]

/-- **THEOREM (Geometry cut index along a stream prefix equals `qmStreamTickCount`).** -/
theorem unifiedProgram_cut_eq_streamTickCount (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (W : ∀ p, Whole 4 (A p) (M_ball p)) (stream : ℕ → MeasOp ι β × β) (m : ℕ) :
    (((unifiedProgram bath ρ₀ W).stateAfter (streamPrefix stream m)).2 : ℝ) =
      (qmStreamTickCount bath ρ₀ stream).count m := by
  rw [unifiedProgram_state_cut]
  rfl

/-- **THEOREM (No registration leaves geometry at cut `0`).** If no step along `xs`
registers (`¬ h.registered`), `unifiedProgram` stays at cut `0`. -/
theorem unifiedProgram_cut_zero_of_no_reg (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (W : ∀ p, Whole 4 (A p) (M_ball p)) (xs : List (MeasOp ι β × β))
    (h0 : ∀ h ∈ (qmToHeatProgram bath ρ₀).run xs, ¬ h.registered) :
    ((unifiedProgram bath ρ₀ W).stateAfter xs).2 = 0 := by
  rw [unifiedProgram_state_cut, registrationCount_eq_zero_of_all_not_registered h0]

theorem unifiedProgram_output_cut (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (W : ∀ p, Whole 4 (A p) (M_ball p)) (xs : List (MeasOp ι β × β)) (k : ℕ) (hk : k < xs.length) :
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
    (W : ∀ p, Whole 4 (A p) (M_ball p)) (xs : List (MeasOp ι β × β)) : Vec 4 → CutBook 4 :=
  fun p => CutBook.ofWhole (W p) (((unifiedProgram bath ρ₀ W).stateAfter xs).2)

/-- On any nonempty history `xs`, `unifiedCutReached` equals the geometric cut field in the
last output emitted by `(unifiedProgram bath ρ₀ W).run xs`. -/
theorem unifiedCutReached_eq_getLast (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (W : ∀ p, Whole 4 (A p) (M_ball p)) {xs : List (MeasOp ι β × β)} (hne : xs ≠ []) :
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

/-- **THEOREM (`unified`, single coupled selective history).** Composing Stage 1
(`qmToHeatProgram`, selective) and Stage 2 (`regionGeometryProgram`) into `unifiedProgram`:
given **one single infinite selective measurement history** `stream : ℕ → MeasOp ι β × β`
(with measurement stream `opStream k := (stream k).1` and prefixes `xs m := streamPrefix stream m`),
under the named `QuantumStreamInputs` on that same `opStream`, `FieldInputs` on a 4D region
`U`, branch validity (`ValidBranch ρ₀ (xs m)` for every `m`), and growing selective
registration count along `xs m`:
1. **Selective ↔ ensemble Quantum Clausius and cut tick count (for every prefix `m`)**:
   * averaging Stage 1's selective conditional states over `qinp.record.hist.seqDist m`
     recovers the non-selective ensemble state `qinp.record.hist.state m` (rotated back to
     the lab frame);
   * the expected total selective surprisal heat equals the expected total conditional
     erasure heat, equals `k_B T H(qinp.record.hist.seqDist m)`, sits above the ensemble
     Landauer floor `k_B T (S(Q.hist.state m) − S(ρ₀))`, and is bounded above by
     `qinp.record`'s exported heat `qinp.record.toHistory.heat 0 m`;
   * along the realized branch `xs m`, every emitted Stage-1 step has nonnegative
     `surprisalHeat` and `condErasureHeat`, the realized branch probability is strictly
     positive, and the geometric cut index reached by `unifiedProgram` equals
     `(qmStreamTickCount bath ρ₀ stream).count m`.
2. **Landauer in every cut emitted along `xs m` (for every prefix `m` and step `k < m`)**:
   at every point `p : Vec 4` and every frame `u`, the emitted geometric cut book satisfies
   `linksLost u = heat u - waste u`, `0 ≤ waste u`, and `linksLost u ≤ gained u ≤ heat u`.
3. **Field equation with one `Λ` along the same stream prefixes `xs m`**: let
   `b m := unifiedCutReached bath ρ₀ W (xs m)`. There exists a symmetric, conserved tensor
   field `T : Tensor 4` (`T.IsSymm`, `divTensor = 0`) such that at every `p ∈ U`:
   * the cuts `b m p` reached by `unifiedProgram` uniquely determine both the frame matrix
     `(finp.F p)ᵀ * atPoint p T * finp.F p` and the pointwise tensor `atPoint p T` via their
     matter heats in every rest frame as `m → ∞` (on `U = Set.univ` this uniquely fixes `T`
     everywhere; outside a proper subset `U ⊂ Vec 4`, `T` is not constrained by the cuts on `U`);
   * the link deficits `(b m p).linksLost u / (finp.η * (b m p).weight)` converge to
     `u ⬝ᵥ (G_p *ᵥ u) - finp.Λ` in every rest frame as `m → ∞`;
   * `G + Λ g = 8πG T` holds with `G = 1/(4ħη)` and one `Λ` across `U`;
   * from `Whole.consequences`, `unified` keeps **exact** three additional run-limit
     conclusions at every `p ∈ U` and rest frame `u` as `m → ∞`:
     (a) Landauer floor met: `((b m p).heat u - (b m p).linksLost u) / (b m p).weight → 0`,
     (b) vanishing mutual information: `(b m p).mutualInfo u / (b m p).weight → 0`,
     (c) vanishing blind-reading cost: `(b m p).readCost u / (b m p).weight → 0`. -/
theorem unified {U : Set (Vec 4)} {bath : ThermalBath} {ρ₀ : DensityMatrix ι}
    {W : ∀ p, Whole 4 (A p) (M_ball p)} {stream : ℕ → MeasOp ι β × β}
    {M_rec : Type*} [Fintype M_rec] [DecidableEq M_rec]
    (qinp : QuantumStreamInputs bath ρ₀ (fun k => (stream k).1) M_rec)
    (finp : FieldInputs U W)
    (hvalid : ∀ m : ℕ, ValidBranch ρ₀ (streamPrefix stream m))
    (hgrow : Tendsto (fun m => registrationCount
      ((qmToHeatProgram bath ρ₀).run (streamPrefix stream m))) atTop atTop) :
    let opStream : ℕ → MeasOp ι β := fun k => (stream k).1
    let xs : ℕ → List (MeasOp ι β × β) := streamPrefix stream
    let out : ℕ → List (HeatStep β × (Vec 4 → CutBook 4)) :=
      fun m => (unifiedProgram bath ρ₀ W).run (xs m)
    let b : ℕ → Vec 4 → CutBook 4 := fun m => unifiedCutReached bath ρ₀ W (xs m)
    -- (1) For every prefix m: selective ↔ ensemble state & Clausius chain, valid branch, cut = tickCount
    (∀ m : ℕ,
      let expSurp := ∑ bs : Fin m → β, (qinp.record.hist.seqDist m).prob bs *
        ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m bs)).totalSurprisalHeat
      let expCond := ∑ bs : Fin m → β, (qinp.record.hist.seqDist m).prob bs *
        ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m bs)).totalCondErasureHeat
      (∑ bs : Fin m → β, (((qinp.record.hist.seqDist m).prob bs : ℝ) : ℂ) •
          ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m bs)).ρ.mat =
        unitaryConj (prevUStream opStream m)ᴴ (qinp.record.hist.state m).mat) ∧
      (bath.kT * (vonNeumannEntropy (qinp.record.hist.state m) - vonNeumannEntropy ρ₀) ≤ expSurp ∧
        expSurp = expCond ∧
        expSurp = bath.kT * shannonEntropy (qinp.record.hist.seqDist m) ∧
        expSurp ≤ qinp.record.toHistory.heat 0 m) ∧
      0 < ((qmToHeatProgram bath ρ₀).stateAfter (xs m)).branchProb ∧
      (((unifiedProgram bath ρ₀ W).stateAfter (xs m)).2 : ℝ) =
        (qmStreamTickCount bath ρ₀ stream).count m) ∧
    -- (2) Landauer books hold in every cut emitted along xs m, at every point and frame
    (∀ (m k : ℕ) (hk : k < m) (p : Vec 4) (u : Fin 4 → ℝ),
      let c := ((out m)[k]'(by rw [Mealy.run_length, streamPrefix_length]; exact hk)).2 p
      c.linksLost u = c.heat u - c.waste u ∧
        0 ≤ c.waste u ∧
        c.linksLost u ≤ c.gained u ∧ c.gained u ≤ c.heat u) ∧
    -- (3) Field equation with one Λ and T unique on U along the same prefixes xs m, plus 3 kept limits
    (∃ T : Tensor 4, T.IsSymm ∧ (∀ a, divTensor (finp.S.metric finp.hη) T a = 0) ∧
      (∀ p ∈ U, ∀ t, (t.IsSymm ∧ ∀ u, IsRestFrame u →
          Tendsto (fun m => finp.ħ / (2 * Real.pi) * (b m p).heat u / (b m p).weight) atTop
            (𝓝 (u ⬝ᵥ (t *ᵥ u)))) ↔
        t = (finp.F p)ᵀ * atPoint p T * finp.F p) ∧
      (∀ p ∈ U, ∀ T' : Tensor 4, T'.IsSymm →
        (∀ u, IsRestFrame u →
          Tendsto (fun m => finp.ħ / (2 * Real.pi) * (b m p).heat u / (b m p).weight) atTop
            (𝓝 (u ⬝ᵥ (((finp.F p)ᵀ * atPoint p T' * finp.F p) *ᵥ u)))) →
        atPoint p T' = atPoint p T) ∧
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
  let heatSeq : ℕ → List (HeatStep β) :=
    fun m => (qmToHeatProgram bath ρ₀).run (streamPrefix stream m)
  have hgrow_reg : Tendsto (fun m => (regionGeometryProgram β W).stateAfter (heatSeq m)) atTop atTop := by
    simpa [heatSeq, regionGeometryProgram_stateAfter] using hgrow
  have hb_eq : ∀ m, unifiedCutReached bath ρ₀ W (streamPrefix stream m) =
      regionCutReached W (heatSeq m) := by
    intro m
    funext p
    simp only [unifiedCutReached, regionCutReached, unifiedProgram_state_cut,
      regionGeometryProgram_stateAfter, heatSeq]
  refine ⟨?_, ?_, ?_⟩
  · intro m
    refine ⟨qmToHeat_expected_state_eq_ensemble bath ρ₀ qinp.matchesStream m,
      qmToHeat_expected_selective_le_cutRecord_heat qinp.record qinp.matchesStream qinp.full m,
      (validBranch_iff_stateAfter_pos bath ρ₀ (streamPrefix stream m)).mp (hvalid m),
      unifiedProgram_cut_eq_streamTickCount bath ρ₀ W stream m⟩
  · intro m k hk p u
    have hk' : k < (streamPrefix stream m).length := by rwa [streamPrefix_length]
    rw [unifiedProgram_output_cut bath ρ₀ W (streamPrefix stream m) k hk']
    exact CutBook.ofWhole_books (W p) _ u
  · obtain ⟨T, hTsymm, hdiv, hreads, hatPt, hlinks, hfield⟩ :=
      regionGeometry_field_equation finp heatSeq hgrow_reg
    refine ⟨T, hTsymm, hdiv, ?_, ?_, ?_, hfield, ?_⟩
    · intro p hp t
      simpa only [hb_eq] using hreads p hp t
    · intro p hp T' hT'symm hlim
      exact hatPt p hp T' hT'symm (by simpa only [← hb_eq] using hlim)
    · intro p hp u hu
      simpa only [hb_eq] using hlinks p hp u hu
    · intro p hp u hu
      have hgrow_pt : Tendsto (fun m => (pointGeometryProgram β (W p)).stateAfter (heatSeq m)) atTop atTop := by
        simpa [heatSeq, pointGeometryProgram_stateAfter] using hgrow
      obtain ⟨_, _, ⟨_, hland⟩, hmi, ⟨_, hread⟩, _, _⟩ :=
        pointGeometry_consequences (finp.pointInputs hp) heatSeq hgrow_pt
      have hbp : ∀ m, unifiedCutReached bath ρ₀ W (streamPrefix stream m) p =
          pointCutReached (W p) (heatSeq m) := by
        intro m
        simp only [unifiedCutReached, pointCutReached, unifiedProgram_state_cut,
          pointGeometryProgram_stateAfter, heatSeq]
      simpa only [hbp] using ⟨hland u hu, hmi u hu, hread u hu⟩

/-! ## Concrete selective qubit witnesses on `unifiedProgram` -/

/-- On `|0⟩⟨0|`, `[(measZ, false), (measZ, false)]` produces zero registrations and leaves
the geometric cut at `0`. -/
theorem unifiedProgram_qubit_zero_reg (bath : ThermalBath) (W : ∀ p, Whole 4 (A p) (M_ball p)) :
    ((unifiedProgram (β := Bool) bath ket0 W).stateAfter
      [(measZ, false), (measZ, false)]).2 = 0 := by
  rw [unifiedProgram_state_cut]
  exact (qubit_measZ_ket0_zero_reg bath).2

/-- On `|0⟩⟨0|`, repeating `(measX, false)` advances the geometric cut **once** (to cut `1`),
never further: `[(measX, false), (measX, false)]` and `List.replicate (m + 1) (measX, false)`
both stay at cut `1`. -/
theorem unifiedProgram_qubit_repeat_measX_cut_one (bath : ThermalBath)
    (W : ∀ p, Whole 4 (A p) (M_ball p)) :
    ((unifiedProgram (β := Bool) bath ket0 W).stateAfter
      [(measX, false), (measX, false)]).2 = 1 ∧
    ∀ m : ℕ, ((unifiedProgram (β := Bool) bath ket0 W).stateAfter
      (List.replicate (m + 1) (measX, false))).2 = 1 := by
  constructor
  · rw [unifiedProgram_state_cut]
    exact (qubit_repeat_measX_registers_once bath).2.2.2.1
  · intro m
    rw [unifiedProgram_state_cut]
    exact (qubit_repeat_measX_registers_once bath).2.2.2.2 m

/-- On `|0⟩⟨0|`, the measurement order changes which geometric cut Stage 2 reaches:
`[(measZ, false), (measX, false)]` reaches cut `1` whereas
`[(measX, false), (measZ, false)]` reaches cut `2`. -/
theorem unifiedProgram_qubit_order_changes_cut (bath : ThermalBath)
    (W : ∀ p, Whole 4 (A p) (M_ball p)) :
    ((unifiedProgram (β := Bool) bath ket0 W).stateAfter
        [(measZ, false), (measX, false)]).2 = 1 ∧
      ((unifiedProgram (β := Bool) bath ket0 W).stateAfter
        [(measX, false), (measZ, false)]).2 = 2 := by
  rw [unifiedProgram_state_cut, unifiedProgram_state_cut]
  exact ⟨(qubit_diff_order_ZX_vs_XZ bath).2.2.2.2.2.2.2.1,
    (qubit_diff_order_ZX_vs_XZ bath).2.2.2.2.2.2.2.2⟩

/-- On `|0⟩⟨0|`, alternating non-commuting measurements `alternatingZX m` advance the
geometry of `unifiedProgram` to cut `m`, so the reached cut index (and Stage 1 selective
registration count) tends to infinity as `m → ∞`. -/
theorem unifiedProgram_qubit_growing_alternating (bath : ThermalBath)
    (W : ∀ p, Whole 4 (A p) (M_ball p)) :
    Tendsto (fun m => ((unifiedProgram (β := Bool) bath ket0 W).stateAfter
      (alternatingZX m)).2) atTop atTop := by
  simp only [unifiedProgram_state_cut, qubit_alternatingZX_reg_count]
  exact tendsto_id

/-- **THEOREM (The composite selective program is not an equation).** Deduced via
`not_equation_of_comp_proj` from `qmToHeatProgram_not_equation` (resting on the selective
Z/X order `[(measZ, false), (measX, false)]` vs `[(measX, false), (measZ, false)]`): for
the qubit initial state `|0⟩⟨0|` (`ket0`) and any region whole `W`,
`unifiedProgram bath ket0 W` equals no memoryless equation. -/
theorem unified_not_equation (bath : ThermalBath) (W : ∀ p, Whole 4 (A p) (M_ball p)) :
    ¬ IsEquation (unifiedProgram (β := Bool) bath ket0 W) :=
  not_equation_of_comp_proj Prod.fst
    (regionGeometryProgram_run_fst Bool W)
    (qmToHeatProgram_not_equation bath)

/-- **THEOREM (Inhabitation of all hypotheses of `unified` on one single alternating stream).**
For any thermal bath, any nonempty finite set of primes `P`, any `N ≥ 1`, coldness `β > 0`,
and radius `a ≠ 0`, `QuantumStreamInputs` (1-bit outcome-storing `M = Bool` on
`alternatingZXStep`), `FieldInputs` (Einstein's static universe with prime-oscillator dust
on `Set.univ`), branch validity at every prefix, and unbounded selective registration count
(`m → ∞`) are inhabited simultaneously on the same single stream `alternatingZXStep`,
together with `¬ IsEquation (unifiedProgram bath ket0 W)`. -/
theorem unified_inhabited (bath : ThermalBath) {P : Finset Nat.Primes} (hP : P.Nonempty)
    {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 < β) {a : ℝ} (ha : a ≠ 0) :
    ∃ (W : Vec 4 → Whole 4 (fun _ => FoldThermo.Config P N) (fun _ => FoldThermo.Config P N))
      (_ : QuantumStreamInputs bath ket0 (fun k => (alternatingZXStep k).1) Bool)
      (_ : FieldInputs Set.univ W),
      (∀ m : ℕ, ValidBranch ket0 (streamPrefix alternatingZXStep m)) ∧
      Tendsto (fun m => registrationCount ((qmToHeatProgram (β := Bool) bath ket0).run
        (streamPrefix alternatingZXStep m))) atTop atTop ∧
      ¬ IsEquation (unifiedProgram (β := Bool) bath ket0 W) := by
  obtain ⟨W, finp, -, -, -⟩ := fieldInputs_inhabited_dust hP hN hβ ha
  let H := MeasOp.streamToQuantumHistory ket0 (fun k => (alternatingZXStep k).1)
  let qinp : QuantumStreamInputs bath ket0 (fun k => (alternatingZXStep k).1) Bool :=
    { record := tightFullCutRecord bath H false
      matchesStream := MeasOp.streamToQuantumHistory_matches ket0 (fun k => (alternatingZXStep k).1)
      full := tightFullCutRecord_full bath H false }
  exact ⟨W, qinp, finp,
    fun m => (qubit_alternatingZX_valid m).1,
    by
      change Tendsto (fun m => registrationCount ((qmToHeatProgram (β := Bool) bath ket0).run
        (alternatingZX m))) atTop atTop
      simp only [qubit_alternatingZX_reg_count]
      exact tendsto_id,
    unified_not_equation bath W⟩

end

end Unification.Program

#print axioms Unification.Program.unifiedProgram_state_cut
#print axioms Unification.Program.unifiedProgram_cut_eq_tickCount
#print axioms Unification.Program.unifiedProgram_cut_eq_streamTickCount
#print axioms Unification.Program.unifiedProgram_cut_zero_of_no_reg
#print axioms Unification.Program.unifiedCutReached_eq_getLast
#print axioms Unification.Program.unified
#print axioms Unification.Program.unifiedProgram_qubit_zero_reg
#print axioms Unification.Program.unifiedProgram_qubit_repeat_measX_cut_one
#print axioms Unification.Program.unifiedProgram_qubit_order_changes_cut
#print axioms Unification.Program.unifiedProgram_qubit_growing_alternating
#print axioms Unification.Program.unified_not_equation
#print axioms Unification.Program.unified_inhabited
