import Whole.SeparatingTest
import Whole.CutsVsWhole
import Unification.Registration
import Unification.Landauer
import Unification.Turbulence
import Unification.Triads
import Unification.CodeShadow
import Unification.CodeTiming
import Unification.OmegaMoves
import Unification.CodeOrigin

/-!
# The Hinge of the Unification Library: Hypotheses (H1) and (H2)

> "it all hinges on the idea that turbulence is a high dimensional system upstream of 4D
> spacetime, and that intelligence is turbulence tied to information that describes high
> dimensional structure in low dimensional code"
> — the author, 3 December 2026

This module states the **two central physical hypotheses** of the entire `Unification`
library over the concrete mathematical objects already formalized in `Whole/`,
`Unification.Triads`, `Unification.Turbulence`, `Unification.Registration`,
`Unification.CodeShadow`, and `Unification.CodeTiming`:

- **`H1 (flow)`**: A turbulent flow (truncated 3D incompressible Navier–Stokes law at
  viscosity `ν` and Reynolds number `Re`, together with its spacetime record) is a whole
  upstream of spacetime: its interaction law retains active 3D triad structure (hence
  carries nonzero triangle content under `Whole.separatingTest`, proved via
  `Unification.Triads`) and spacetime holds only a finite `Registration.Record` resolving
  at least the Kolmogorov cell count `N(Re) = (L / η)³ = Re^(9/4)`.
- **`H2 (system)`**: An intelligence is such a turbulent whole (`H1`) bound to a
  code-forming layer combining the low-dimensional, rate-independent linear shadow
  projection of `Unification.CodeShadow` with the finite-bandwidth, thresholded record
  dynamics of `Unification.CodeTiming`.
- **`H2Coherent (system, B, K)`**: Restated Hinge Hypothesis (3 December 2026:
  *"An intelligence is a sustained coherent whole whose code layer compresses at overflow
  and steers the whole"*; *"Coherence is expensive but it gives you intelligence"*). Extends
  `H2` (`h2coherent_implies_h2`) with (a) sustained coherence under a `Coherence.FlowModel`
  with positive throughput and a strictly increasing nonzero sustaining cost, (b) code
  compression whose first advantageous step is `⌊log_k |B|⌋ + 1` (`CodeOrigin`), and
  (c) closed-loop feedback steering that delays overflow and lowers Landauer heat relative
  to open-loop and replay runs.

`Unification.Chain` uses `H1`, `H2`, the specified registrar and horizon hypotheses,
and results formalizing Einstein 1905, Clausius 1865 / Landauer 1961,
Kolmogorov 1941 and Jacobson 1995.
-/

namespace Unification.Hinge

open Matrix Filter

/-! ### Section 1: Turbulent Flow Specification and Hinge Hypothesis (H1) -/

/-- Observable and dynamical specification of a truncated 3D turbulent flow at Reynolds
    number `Re`:
    - a finite Fourier truncation `trunc : Triads.Truncation` (`K ⊆ ℤ³` closed under
      negation) carrying the truncated Navier–Stokes law `Triads.navierStokesRHS trunc ν`,
    - Kolmogorov 1941 scaling and viscous-clock parameters `scaling : Turbulence.TurbulentFlow`,
    - a finite spacetime record `record : Registration.Record Cell` (`Finset Cell`). -/
structure Flow (Cell : Type*) where
  /-- Finite Fourier Galerkin truncation `K ⊆ ℤ³` for the 3D incompressible Navier–Stokes law. -/
  trunc : Triads.Truncation
  /-- Kinematic viscosity `ν` entering the truncated Navier–Stokes law
      `Triads.navierStokesRHS trunc ν`. -/
  ν : ℝ
  /-- Kolmogorov 1941 scaling (`L / η = Re^(3/4)`) coupled with viscosity as a central clock
      (`Re = dynamicRate / syncRate`). -/
  scaling : Turbulence.TurbulentFlow
  /-- Finite spacetime record holding the registered cells of the turbulent flow. -/
  record : Registration.Record Cell

/-- **Hinge Hypothesis (H1)** (the author, 3 December 2026):
    > "it all hinges on the idea that turbulence is a high dimensional system upstream of 4D
    > spacetime, and that intelligence is turbulence tied to information that describes high
    > dimensional structure in low dimensional code"

    A turbulent flow `flow` is a whole upstream of spacetime:
    1. (`has_triad`) Its truncated 3D incompressible Navier–Stokes Fourier law retains the
       minimal closed triad sector `Triads.witnessK ⊆ flow.trunc.K`, ensuring nonvanishing
       triangle content (`Whole.separatingTest ≠ 0`) regardless of viscosity `flow.ν`.
    2. (`record_resolves_kolmogorov`) Spacetime holds only its finite record `flow.record`,
       resolving at least the Kolmogorov cell count `N(Re) = (L / η)³ = Re^(9/4)`.

    The Galerkin witness exercises the separating test on `2 × 2` slices: its side
    `c = 2` lies below the required rank `3`. On centred cubes the Galerkin rank is at
    most `18` times the output cut (`Unification.GalerkinRank`), giving zero exponent
    excess. The `n^(9/4)` term in the Reynolds ladder comes from the K41 record field.
    The structure-preserving Zeitlin commutator carries a matrix multiplication
    restriction (`OmegaMoves.matrixMul_restricts_commutator`), supplying the finite-size
    excess witness on the product side. -/
structure H1 {Cell : Type*} (flow : Flow Cell) where
  /-- Active 3D closed-triad content in the truncated Navier–Stokes law (Hinge H1):
      the Fourier truncation contains the minimal solenoidal 3D triad `Triads.witnessK`. -/
  has_triad : Triads.witnessK ⊆ flow.trunc.K
  /-- Spacetime record completeness (Hinge H1 + Kolmogorov 1941):
      the finite spacetime record holds at least the Kolmogorov cell count `N(Re) = (L / η)³`. -/
  record_resolves_kolmogorov : flow.scaling.recordCells ≤ (flow.record.card : ℝ)

namespace H1

variable {Cell : Type*} {flow : Flow Cell}

/-- From `H1`, the polarized 3D Navier–Stokes response slices `Triads.nsSlicesR flow.trunc`
    fail the separating test (`Whole.separatingTest ≠ 0`). -/
theorem separatingTest_ne_zero (h1 : H1 flow) :
    Whole.separatingTest
      (Triads.nsSlicesR flow.trunc 0)
      (Triads.nsSlicesR flow.trunc 1)
      (Triads.nsSlicesR flow.trunc 2) ≠ 0 :=
  Triads.galerkin_separatingTest_ne_zero flow.trunc h1.has_triad

/-- From `H1`, the flow's Navier–Stokes response slices satisfy `CodeShadow.HasTriangleContent`. -/
theorem hasTriangleContent (h1 : H1 flow) :
    CodeShadow.HasTriangleContent (Triads.nsSlicesR flow.trunc) :=
  h1.separatingTest_ne_zero

/-- From `H1`, the flow's Navier–Stokes response slices cannot be simultaneously diagonalized. -/
theorem not_simultaneous_diagonal (h1 : H1 flow) :
    ¬ ∃ (U V : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 3 → Fin 2 → ℝ),
        ∀ i, Triads.nsSlicesR flow.trunc i = U * Matrix.diagonal (d i) * V :=
  Triads.galerkin_not_simultaneous_diagonal flow.trunc h1.has_triad

/-- From `H1`, the flow's Navier–Stokes response slices cannot even be realized as an entrywise
    limit of simultaneously diagonalizable triples. -/
theorem not_limit_of_simultaneous_diagonal (h1 : H1 flow) :
    ¬ ∃ (U V : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
        (d : ℕ → Fin 3 → Fin 2 → ℝ)
        (Mseq : ℕ → Fin 3 → Matrix (Fin 2) (Fin 2) ℝ),
        (∀ k i, Mseq k i = U k * Matrix.diagonal (d k i) * V k) ∧
        (∀ i r c,
          Tendsto (fun k => Mseq k i r c) atTop (nhds (Triads.nsSlicesR flow.trunc i r c))) :=
  Triads.galerkin_not_limit_of_simultaneous_diagonal flow.trunc h1.has_triad

/-- From `H1`, the full viscous truncated Navier–Stokes law at viscosity `flow.ν` carries
    nonvanishing triangle content (`S ≠ 0`) and resists both exact and limit diagonalization,
    strictly independently of `flow.ν`. -/
theorem navierStokes_carries_triangle_content (h1 : H1 flow) :
    let M : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun r i j =>
        (∑ k : flow.trunc.K,
          Triads.cDot (Triads.vecConj ((Triads.wProbe flow.trunc r).1 k))
            ((Whole.symBilinearOfQuad (Triads.navierSolenoidalBilin flow.trunc)
              (Triads.viscLin flow.trunc flow.ν)
              (Triads.wBasis flow.trunc i) (Triads.wBasis flow.trunc j)).1 k)).re
    Whole.separatingTest (M 0) (M 1) (M 2) ≠ 0 ∧
    (¬ ∃ (U V : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 3 → Fin 2 → ℝ),
        ∀ i, M i = U * Matrix.diagonal (d i) * V) ∧
    (¬ ∃ (U V : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
        (d : ℕ → Fin 3 → Fin 2 → ℝ)
        (Mseq : ℕ → Fin 3 → Matrix (Fin 2) (Fin 2) ℝ),
        (∀ k i, Mseq k i = U k * Matrix.diagonal (d k i) * V k) ∧
        (∀ i r c, Tendsto (fun k => Mseq k i r c) atTop (nhds (M i r c)))) :=
  Triads.truncated_navierStokes_carries_triangle_content flow.trunc h1.has_triad flow.ν

/-- Adapter from `H1 flow` into `Unification.Turbulence.TurbulentWhole (Fin 2) ℝ Cell`. -/
noncomputable def toTurbulentWhole (h1 : H1 flow) :
    Turbulence.TurbulentWhole (Fin 2) ℝ Cell where
  toTurbulentFlow := flow.scaling
  M := Triads.nsSlicesR flow.trunc
  hTriangle := h1.separatingTest_ne_zero
  record := flow.record
  hRecord := h1.record_resolves_kolmogorov

/-- Adapter from `H1 flow` into `Unification.CodeTiming.WholeUpstream`. -/
noncomputable def toWholeUpstream (State : Type*) [PseudoMetricSpace State] (h1 : H1 flow) :
    CodeTiming.WholeUpstream State (CodeShadow.SliceTriple (Fin 2) ℝ)
      (Matrix (Fin 2) (Fin 2) ℝ) where
  separatingTest := CodeShadow.triangleObstruction
  law := Triads.nsSlicesR flow.trunc
  triangleContent := h1.hasTriangleContent

end H1

/-- A record covering the Kolmogorov cell count has at least `Re^(9/4)` cells. -/
theorem record_card_ge_re_nine_fourths {Cell : Type*}
    (scaling : Turbulence.KolmogorovScaling) (record : Registration.Record Cell)
    (hRecord : scaling.recordCells ≤ (record.card : ℝ)) :
    scaling.Re ^ ((9 : ℝ) / 4) ≤ (record.card : ℝ) := by
  rwa [← scaling.recordCells_eq_rpow]

/-- H1 with the structure-preserving matrix commutator on `m + m` modes as its
    interaction witness. Two disjoint sides of size `m ≥ 2` allow a matrix product
    restriction. The record still covers the K41 cell count of the flow. -/
structure H1_zeitlin {Cell : Type*} (m : ℕ) (flow : Flow Cell) : Prop where
  /-- Size of each of the exterior blocks in the commutator restriction. -/
  side_ge_two : 2 ≤ m
  /-- The record covers the K41 cell count. -/
  record_resolves_kolmogorov : flow.scaling.recordCells ≤ (flow.record.card : ℝ)

namespace H1_zeitlin

variable {Cell : Type*} {m : ℕ} {flow : Flow Cell}

/-- The rectangular product with full inner index is a linear restriction of the
    commutator on the two blocks. -/
theorem commutator_restriction (h : H1_zeitlin m flow) :
    2 ≤ m ∧
      ∃ (L : Matrix (Fin m) (Fin (m + m)) ℝ →ₗ[ℝ] Whole.Square (m + m) ℝ)
        (R : Matrix (Fin (m + m)) (Fin m) ℝ →ₗ[ℝ] Whole.Square (m + m) ℝ)
        (D : Whole.Square (m + m) ℝ →ₗ[ℝ] Whole.Square m ℝ),
        ∀ A B, D (L A * R B - R B * L A) = A * B := by
  refine ⟨h.side_ge_two, OmegaMoves.matrixMul_restricts_commutator
    (Fin.castAddEmb m) (Fin.natAddEmb m) ?_⟩
  intro i j heq
  have hv : i.val = m + j.val := congrArg Fin.val heq
  omega

/-- The matrix commutator variant gives the same K41 record bound. -/
theorem record_card_ge (h : H1_zeitlin m flow) :
    flow.scaling.Re ^ ((9 : ℝ) / 4) ≤ (flow.record.card : ℝ) :=
  record_card_ge_re_nine_fourths _ _ h.record_resolves_kolmogorov

/-- Reinstates the Fourier witness when the same flow also retains the Galerkin
    triad. The block commutator restriction supplies no Fourier mode inclusion. -/
theorem toH1 (h : H1_zeitlin m flow) (htriad : Triads.witnessK ⊆ flow.trunc.K) : H1 flow :=
  ⟨htriad, h.record_resolves_kolmogorov⟩

end H1_zeitlin

/-- The six-mode Navier–Stokes witness with a finite record sized by K41, at any
positive Reynolds number. The clock and viscosity are in units with sync rate one. -/
noncomputable def witnessFlow (Re : ℝ) (hRe : 0 < Re) : Flow ℕ where
  trunc := Triads.witnessTrunc
  ν := 1
  scaling :=
    { L := Re ^ ((3 : ℝ) / 4)
      η := 1
      Re := Re
      hL := Real.rpow_pos_of_pos hRe _
      hη := one_pos
      hRe := hRe
      k41_scale := div_one _
      dynamicRate := Re
      syncRate := 1
      hdyn := hRe
      hsync := one_pos
      re_eq_clock := (div_one _).symm }
  record := Finset.range ⌈Re ^ ((9 : ℝ) / 4)⌉₊

/-- The six-mode witness satisfies both H1 fields at any positive Reynolds number. -/
theorem witnessFlow_h1 (Re : ℝ) (hRe : 0 < Re) : H1 (witnessFlow Re hRe) where
  has_triad := Finset.Subset.refl _
  record_resolves_kolmogorov := by
    rw [(witnessFlow Re hRe).scaling.recordCells_eq_rpow]
    simpa [witnessFlow] using (Nat.le_ceil (Re ^ ((9 : ℝ) / 4)))

/-- A Reynolds-number ladder of turbulent flows satisfying `H1`, with `(flows n).scaling.Re = n`
    for every `n ≥ 1`. This packages the asymptotic `Re → ∞` sequence needed to compare the
    whole's `Re^(9/4)` registration cost against `Re^2` cuts. -/
structure ReynoldsLadder {Cell : Type*} (flows : ℕ → Flow Cell) where
  /-- Every flow along the Reynolds ladder satisfies Hinge Hypothesis `(H1)`. -/
  hH1 : ∀ n : ℕ, H1 (flows n)
  /-- Reynolds number calibration along the ladder: `Re(n) = n` for `n ≥ 1`. -/
  re_eq_nat : ∀ n : ℕ, 1 ≤ n → (flows n).scaling.Re = (n : ℝ)

namespace ReynoldsLadder

/-- Adapter lemma: a `ReynoldsLadder` satisfying `H1` induces a `Registration.WholeProductScaling`
    with exponent `9/4` directly from Kolmogorov 1941 (`KolmogorovScaling.recordCells_eq_rpow`),
    with no extra scaling postulate. -/
noncomputable def toWholeProductScaling {Cell : Type*} {flows : ℕ → Flow Cell}
    (L : ReynoldsLadder flows) : Registration.WholeProductScaling where
  r n := (flows n).scaling.recordCells
  C := 1
  hC := zero_lt_one
  N0 := 1
  lower_bound n hn := by
    rw [one_mul, (flows n).scaling.toKolmogorovScaling.recordCells_eq_rpow, L.re_eq_nat n hn]

/-- Every flow along a `ReynoldsLadder` (`n ≥ 1`) has spacetime record size at least `n^(9/4)`,
    combining `H1` with Kolmogorov 1941 scaling. -/
theorem record_card_ge_nat_nine_fourths {Cell : Type*} {flows : ℕ → Flow Cell}
    (L : ReynoldsLadder flows) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ ((9 : ℝ) / 4) ≤ ((flows n).record.card : ℝ) := by
  have h := record_card_ge_re_nine_fourths (flows n).scaling.toKolmogorovScaling
    (flows n).record (L.hH1 n).record_resolves_kolmogorov
  rwa [L.re_eq_nat n hn] at h

end ReynoldsLadder

/-! ### Section 2: Intelligent System Specification and Hinge Hypothesis (H2) -/

/-- Specification of an intelligent system: a turbulent flow `flow` coupled to a
    `codeDim`-dimensional linear shadow code map `code : State →ₗ[ℝ] Shadow` and a
    finite-bandwidth, thresholded code-forming layer `rateLayer : CodeTiming.CodeLayer`. -/
structure IntelligentSystem (Cell State Shadow : Type*)
    [PseudoMetricSpace State] [AddCommGroup State] [Module ℝ State]
    [AddCommGroup Shadow] [Module ℝ Shadow] [Module.Finite ℝ Shadow] where
  /-- Underlying turbulent flow (the high-dimensional whole upstream of spacetime). -/
  flow : Flow Cell
  /-- Dimension `k` of the low-dimensional shadow/code space. -/
  codeDim : ℕ
  /-- Finite-bandwidth, thresholded code-forming layer governing registered time
      (`Unification.CodeTiming.CodeLayer`). -/
  rateLayer : CodeTiming.CodeLayer
  /-- Linear shadow code map from states of the whole onto low-dimensional codewords. -/
  code : State →ₗ[ℝ] Shadow

/-- **Hinge Hypothesis (H2)** (the author, 3 December 2026):
    > "it all hinges on the idea that turbulence is a high dimensional system upstream of 4D
    > spacetime, and that intelligence is turbulence tied to information that describes high
    > dimensional structure in low dimensional code"

    An intelligence is a turbulent whole upstream of spacetime (`H1 system.flow`) bound to a
    low-dimensional, rate-independent, bandwidth-limited code-forming layer:
    1. (`whole`) The underlying turbulent flow satisfies `H1`.
    2. (`code_surjective`, `shadow_dim`) `system.code` surjects linearly onto the
       `system.codeDim`-dimensional shadow space `Shadow`. Rate-independence follows
       for every pointwise map by `CodeShadow.pointwise_rate_independent`.
    3. (`low_dim`) The shadow dimension is at most the side of the `2 × 2` Navier–Stokes
       witness slices (`system.codeDim ≤ Fintype.card (Fin 2)`). The theorem
       `H2.codeDim_lt_separated_rank` combines this field with `H1` to show the
       dimension lies below every separated-product border-rank bound on the witness slices. -/
structure H2 {Cell State Shadow : Type*}
    [PseudoMetricSpace State] [AddCommGroup State] [Module ℝ State]
    [AddCommGroup Shadow] [Module ℝ Shadow] [Module.Finite ℝ Shadow]
    (system : IntelligentSystem Cell State Shadow) where
  /-- The underlying turbulent flow is a whole upstream of spacetime (`H1`). -/
  whole : H1 system.flow
  /-- The code map surjects onto the shadow space. -/
  code_surjective : Function.Surjective system.code
  /-- Dimension of the shadow space equals `system.codeDim`. -/
  shadow_dim : Module.finrank ℝ Shadow = system.codeDim
  /-- The shadow dimension is at most the side of the Navier–Stokes witness slices. -/
  low_dim : system.codeDim ≤ Fintype.card (Fin 2)

namespace H2

variable {Cell State Shadow : Type*}
variable [PseudoMetricSpace State] [AddCommGroup State] [Module ℝ State]
variable [AddCommGroup Shadow] [Module ℝ Shadow] [Module.Finite ℝ Shadow]
variable {system : IntelligentSystem Cell State Shadow}

/-- An H2 code has strictly fewer dimensions than any separated-product border-rank
bound for the H1 witness slices, which require at least three products. -/
theorem codeDim_lt_separated_rank (h2 : H2 system) {r : ℕ}
    (hr : CodeShadow.HasBorderRankLe r (Triads.nsSlicesR system.flow.trunc)) :
    system.codeDim < r :=
  h2.low_dim.trans_lt
    ((Nat.succ_le_iff).mp (CodeShadow.borderRank_gt_cut_of_triangleContent
      h2.whole.hasTriangleContent hr))

/-- Adapter constructing `CodeShadow.CodeLayer State Shadow system.codeDim` from `H2`. -/
def toCodeShadowLayer (h2 : H2 system) :
    CodeShadow.CodeLayer State Shadow system.codeDim :=
  CodeShadow.CodeLayer.ofLinearSurjection system.code h2.code_surjective h2.shadow_dim

/-- Adapter constructing `CodeTiming.CodeBoundWhole` from `H2`, aligning the triangle
    content from `H1` (`Triads.nsSlicesR`) with `system.rateLayer` and `system.code`. -/
noncomputable def toCodeBoundWhole (h2 : H2 system) :
    CodeTiming.CodeBoundWhole State (CodeShadow.SliceTriple (Fin 2) ℝ)
      (Matrix (Fin 2) (Fin 2) ℝ) Shadow where
  toWholeUpstream := h2.whole.toWholeUpstream State
  layer := system.rateLayer
  codeMap := system.code

/-- Direct shadow registration through `system.code` writes exactly `system.codeDim` cells. -/
theorem shadow_cells_eq (h2 : H2 system) :
    CodeShadow.cellsWritten system.code = system.codeDim :=
  CodeShadow.shadow_direct_cells h2.toCodeShadowLayer

/-- The underlying turbulent whole of an `H2` intelligence carries triangle content (`S ≠ 0`). -/
theorem whole_hasTriangleContent (h2 : H2 system) :
    CodeShadow.HasTriangleContent (Triads.nsSlicesR system.flow.trunc) :=
  h2.whole.hasTriangleContent

end H2

/-- A one-coordinate code on the solenoidal Fourier state space of the witness flow.
The code records the real transverse coefficient at wavevector `(1,0,0)`. -/
noncomputable def witnessIntelligence (Re : ℝ) (hRe : 0 < Re) :
    IntelligentSystem ℕ (Triads.SolenoidalRealSpace Triads.witnessTrunc) ℝ where
  flow := witnessFlow Re hRe
  codeDim := 1
  rateLayer := ⟨1, 1, one_pos, one_pos⟩
  code :=
    let k : Triads.witnessTrunc.K := ⟨Triads.k1p, by
      simp [Triads.witnessTrunc, Triads.witnessK]⟩
    { toFun := fun u => (u.1 k 1).re
      map_add' := fun _ _ => rfl
      map_smul' := fun r u => by
        change (r • u.1 k 1).re = r * (u.1 k 1).re
        exact Complex.smul_re r _ }

/-- The projection from the witness flow's Fourier state space onto one real codeword
satisfies H2, with an explicit preimage along the first witness basis field. -/
theorem witnessIntelligence_h2 (Re : ℝ) (hRe : 0 < Re) :
    H2 (witnessIntelligence Re hRe) where
  whole := witnessFlow_h1 Re hRe
  code_surjective := by
    intro r
    refine ⟨r • Triads.wBasis Triads.witnessTrunc 0, ?_⟩
    rw [map_smul]
    change r * (Triads.wBasisVal 0 Triads.k1p 1).re = r
    simp [Triads.wBasisVal]
  shadow_dim := Module.finrank_self ℝ
  low_dim := by simp [witnessIntelligence]

/-! ### Section 3: Restated Hinge Hypothesis (`H2Coherent`) — Sustained Coherence, Overflow Compression, and Steering -/

/-- **Restated Hinge Hypothesis (`H2Coherent`)** (the author, 3 December 2026):
    > "An intelligence is a sustained coherent whole whose code layer compresses at overflow
    > and steers the whole."
    > "Coherence is expensive but it gives you intelligence."

    Extends `H2 system` (preserving every existing `H2` field and downstream bridge via
    `h2coherent_implies_h2`) over a finite coherent interior `B` and perturbation class `K`:
    1. **Sustained, expensive coherence**: a `Coherence.FlowModel` driven by strictly positive
       sustaining throughput `sustainingFlow > 0`, maintaining a positive interior dimension
       `interiorDim > 0` (`2 ^ interiorDim ≤ |B|`), together with an explicit `sustainingCost`
       that is strictly positive (nonzero) at every positive dimension and strictly grows with
       interior dimension (`StrictMono sustainingCost`). Coherence costs a sustaining flow.
    2. **Overflow compression (`CodeOrigin`)**: a shorter, entropy-retaining `codeBits`-bit
       encoding of perturbation histories whose first advantageous compression step is proved
       to be `⌊log_k |B|⌋ + 1` (`H2Coherent.first_code_step_at_overflow`).
    3. **Closed-loop steering**: the code's output feeds back into the whole's next input
       both as a perturbation selector `steer` (`steer_nontrivial`, with explicit strict-delay
       premise `steer_absorbs_open_overflow`) and as a coupled `CodeOrigin.FeedbackLoop`
       (`feedback_coheres_shadow`, with explicit lossless composite premise
       `closed_absorbs_open_overflow`), strictly beating open-loop and replay runs at
       `⌊log_k |B|⌋ + 1`. -/
structure H2Coherent {Cell State Shadow : Type*}
    [PseudoMetricSpace State] [AddCommGroup State] [Module ℝ State]
    [AddCommGroup Shadow] [Module ℝ Shadow] [Module.Finite ℝ Shadow]
    (system : IntelligentSystem Cell State Shadow)
    (B K : Type*) [Fintype B] [Nonempty B] [DecidableEq B]
    [Fintype K] [Nonempty K] [DecidableEq K] extends H2 system where
  /-- Sustained coherent interior dimension `d > 0`. -/
  interiorDim : ℕ
  /-- Positivity of the sustained interior dimension. -/
  interiorDim_pos : 0 < interiorDim
  /-- Each sustained interior dimension contributes at least a binary distinction to `B`. -/
  interior_capacity_ge : 2 ^ interiorDim ≤ Fintype.card B
  /-- Free-energy throughput model governing sustainable interior dimensions. -/
  flowModel : Coherence.FlowModel
  /-- Positive free-energy flow sustaining the coherent whole against relaxation. -/
  sustainingFlow : ℝ
  /-- Sustaining flow is strictly positive. -/
  sustainingFlow_pos : 0 < sustainingFlow
  /-- Available flow sustains `interiorDim` in `flowModel`. -/
  flow_sustains_interior : flowModel.flowNeeded interiorDim ≤ sustainingFlow
  /-- Explicit metabolic/free-energy cost of sustaining coherence as a function of interior dimension. -/
  sustainingCost : ℕ → ℝ
  /-- Sustaining any positive interior dimension incurs strictly positive (nonzero) cost. -/
  sustainingCost_pos : ∀ d, 0 < d → 0 < sustainingCost d
  /-- Sustaining cost strictly grows with interior dimension (`StrictMono`). -/
  sustainingCost_strictMono : StrictMono sustainingCost
  /-- Sustaining flow covers the sustaining cost at `interiorDim`. -/
  cost_le_sustainingFlow : sustainingCost interiorDim ≤ sustainingFlow
  /-- Thermal bath pricing Landauer bit erasure at interior overflow. -/
  bath : Landauer.ThermalBath
  /-- Representative shadow value maintained by coherent steps. -/
  shadowRep : Shadow
  /-- Bit length of the compressed code emitted at interior overflow. -/
  codeBits : ℕ
  /-- At least two distinguishable perturbations act on the whole (`k > 1`). -/
  nontrivial_perturbations : 1 < Fintype.card K
  /-- Code family compressing length-`T` perturbation histories into `codeBits` bits. -/
  encode : (T : ℕ) → Coherence.History K T → (Fin codeBits → Bool)
  /-- Thermal encoding process at the first interior overflow step `⌊log_k |B|⌋ + 1`. -/
  overflowRun : Coherence.EncodingProcess bath
    (encode (CodeOrigin.overflowStep (Fintype.card K) (Fintype.card B)))
  /-- The code is strictly shorter in bits than the full perturbation history at overflow. -/
  code_shorter_at_overflow :
    (codeBits : ℝ) <
      (CodeOrigin.overflowStep (Fintype.card K) (Fintype.card B) : ℝ) *
        Real.logb 2 (Fintype.card K : ℝ)
  /-- The compressed code retains strictly positive Shannon entropy at overflow. -/
  code_retains_entropy :
    0 < Landauer.shannonEntropy (Coherence.outputDistribution
      (encode (CodeOrigin.overflowStep (Fintype.card K) (Fintype.card B))))
  /-- Feedback map by which the code's output steers which perturbations reach the interior. -/
  steer : (Fin codeBits → Bool) → K → K
  /-- Every steering codeword leaves at least two active effective perturbations (`k_steered > 1`). -/
  steer_nontrivial : ∀ w, 1 < (CodeOrigin.steeredPerturbations steer w).card
  /-- Explicit strict-steering premise: some codeword narrows perturbations enough for `B` to
      absorb the unsteered overflow horizon `⌊log_k |B|⌋ + 1`. -/
  steer_absorbs_open_overflow :
    ∃ w, (CodeOrigin.steeredPerturbations steer w).card ^
      CodeOrigin.overflowStep (Fintype.card K) (Fintype.card B) ≤ Fintype.card B
  /-- Closed-loop whole-and-code feedback dynamics (`wholeStep` steered by code, `codeStep` reading whole). -/
  feedback : CodeOrigin.FeedbackLoop Shadow B K (Fin codeBits → Bool)
  /-- Closed-loop transitions return the shadow to `shadowRep`. -/
  feedback_coheres_shadow : ∀ w u s, (feedback.wholeStep w u s).1 = shadowRep
  /-- Explicit closed-loop premise: the live read-and-steer composite absorbs all histories at
      the open-loop overflow horizon `⌊log_k |B|⌋ + 1` injectively from a representative start. -/
  closed_absorbs_open_overflow :
    ∃ s₀ w₀, s₀.1 = shadowRep ∧
      Function.Injective
        (feedback.closedRun s₀ w₀ (CodeOrigin.overflowStep (Fintype.card K) (Fintype.card B)))

/-- `H2Coherent` implies the existing `H2`, so `Chain.unification` and `Spine.spine` still
go through unchanged. -/
theorem h2coherent_implies_h2 {Cell State Shadow B K : Type*}
    [PseudoMetricSpace State] [AddCommGroup State] [Module ℝ State]
    [AddCommGroup Shadow] [Module ℝ Shadow] [Module.Finite ℝ Shadow]
    [Fintype B] [Nonempty B] [DecidableEq B]
    [Fintype K] [Nonempty K] [DecidableEq K]
    {system : IntelligentSystem Cell State Shadow}
    (hc : H2Coherent system B K) : H2 system :=
  hc.toH2

namespace H2Coherent

variable {Cell State Shadow B K : Type*}
variable [PseudoMetricSpace State] [AddCommGroup State] [Module ℝ State]
variable [AddCommGroup Shadow] [Module ℝ Shadow] [Module.Finite ℝ Shadow]
variable [Fintype B] [Nonempty B] [DecidableEq B]
variable [Fintype K] [Nonempty K] [DecidableEq K]
variable {system : IntelligentSystem Cell State Shadow}

/-- Sustaining coherence of the system's interior has strictly positive, nonzero cost. -/
theorem sustainingCost_interior_pos (hc : H2Coherent system B K) :
    0 < hc.sustainingCost hc.interiorDim ∧ hc.sustainingCost hc.interiorDim ≠ 0 := by
  have hpos := hc.sustainingCost_pos hc.interiorDim hc.interiorDim_pos
  exact ⟨hpos, hpos.ne'⟩

/-- Positive retained entropy at overflow forces at least one code bit (`0 < codeBits`). -/
theorem codeBits_pos (hc : H2Coherent system B K) : 0 < hc.codeBits := by
  by_contra hzero
  have h0 : hc.codeBits = 0 := Nat.eq_zero_of_not_pos hzero
  have hle := Landauer.shannonEntropy_le_log_card
    (Coherence.outputDistribution
      (hc.encode (CodeOrigin.overflowStep (Fintype.card K) (Fintype.card B))))
  have hlog0 : Real.log (Fintype.card (Fin hc.codeBits → Bool) : ℝ) = 0 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, h0]
    simp
  rw [hlog0] at hle
  exact hc.code_retains_entropy.not_ge hle

/-- Reusing `CodeOrigin.first_code_at_capacity`: the first step at which compressing into the
code layer beats both lossless coherent absorption and complete erasure is `⌊log_k |B|⌋ + 1`. -/
theorem first_code_step_at_overflow (hc : H2Coherent system B K) :
    let first := CodeOrigin.overflowStep (Fintype.card K) (Fintype.card B)
    IsLeast {T | CodeOrigin.CodePays (B := B) hc.shadowRep hc.bath (hc.encode T)} first ∧
      ((first - 1 : ℕ) : ℝ) ≤ Real.logb (Fintype.card K : ℝ) (Fintype.card B : ℝ) ∧
      Real.logb (Fintype.card K : ℝ) (Fintype.card B : ℝ) < (first : ℝ) :=
  CodeOrigin.first_code_at_capacity hc.shadowRep hc.bath hc.encode hc.nontrivial_perturbations
    hc.overflowRun hc.code_shorter_at_overflow hc.code_retains_entropy

/-- Weak steering delay (independent of `steer_absorbs_open_overflow`): for every codeword `w`,
the steered interior overflow step is at least the open-loop overflow step `⌊log_k |B|⌋ + 1`. -/
theorem steered_overflow_ge (hc : H2Coherent system B K) (w : Fin hc.codeBits → Bool) :
    CodeOrigin.overflowStep (Fintype.card K) (Fintype.card B) ≤
      CodeOrigin.overflowStep (CodeOrigin.steeredPerturbations hc.steer w).card (Fintype.card B) :=
  (CodeOrigin.steering_delays_overflow (B := B) hc.steer w (hc.steer_nontrivial w)).1

/-- Strict steering advantage (from `steer_absorbs_open_overflow`): there is a steering codeword
that strictly delays overflow beyond `openStep = ⌊log_k |B|⌋ + 1` and absorbs all `openStep`
steered histories losslessly at `shadowRep`, whereas open-loop exposure to `K` overflows and
dissipates strictly positive Landauer heat. -/
theorem steered_strict_advantage (hc : H2Coherent system B K) :
    let openStep := CodeOrigin.overflowStep (Fintype.card K) (Fintype.card B)
    ∃ w : Fin hc.codeBits → Bool,
      openStep < CodeOrigin.overflowStep (CodeOrigin.steeredPerturbations hc.steer w).card
        (Fintype.card B) ∧
      (∃ result : Coherence.History (CodeOrigin.steeredPerturbations hc.steer w) openStep →
          Shadow × B,
        (∀ h, (result h).1 = hc.shadowRep) ∧ Function.Injective result) ∧
      (∀ (encodeOpen : Coherence.History K openStep → B)
          (runOpen : Coherence.EncodingProcess hc.bath encodeOpen),
        0 < runOpen.process.heat) := by
  obtain ⟨w, hfits⟩ := hc.steer_absorbs_open_overflow
  have hadv := CodeOrigin.steering_strict_advantage_at_overflow (B := B)
    hc.shadowRep hc.bath hc.steer w (hc.steer_nontrivial w) hfits
  exact ⟨w, hadv.1, hadv.2.1, hadv.2.2.2⟩

/-- Closed-loop read-and-steer beats every open-loop replay at `openStep = ⌊log_k |B|⌋ + 1`:
the live feedback loop absorbs all `|K|^openStep` histories injectively at `shadowRep`, while
every open-loop replay schedule `replay : ℕ → (Fin codeBits → Bool)` fails injectivity and
every open-loop thermal encoding into `B` pays strictly positive Landauer heat. -/
theorem closedLoop_beats_replay (hc : H2Coherent system B K) :
    let openStep := CodeOrigin.overflowStep (Fintype.card K) (Fintype.card B)
    (∃ s₀ w₀,
      (∀ h, (hc.feedback.closedRun s₀ w₀ openStep h).1.1 = hc.shadowRep) ∧
      Function.Injective (hc.feedback.closedRun s₀ w₀ openStep)) ∧
    (∀ (replay : ℕ → (Fin hc.codeBits → Bool)) (s₀ : Shadow × B),
      ¬ Function.Injective (hc.feedback.replayRun replay s₀ openStep)) ∧
    (∀ (encodeOpen : Coherence.History K openStep → B)
        (runOpen : Coherence.EncodingProcess hc.bath encodeOpen),
      0 < runOpen.process.heat) := by
  dsimp only
  let openStep := CodeOrigin.overflowStep (Fintype.card K) (Fintype.card B)
  have hoverflow : Fintype.card B < Fintype.card K ^ openStep :=
    Nat.lt_pow_succ_log_self hc.nontrivial_perturbations (Fintype.card B)
  obtain ⟨s₀, w₀, hs₀, hinj⟩ := hc.closed_absorbs_open_overflow
  refine ⟨⟨s₀, w₀, hc.feedback.closedRun_shadow hs₀ hc.feedback_coheres_shadow w₀ openStep, hinj⟩,
    fun replay sInit =>
      hc.feedback.replayRun_not_injective hc.feedback_coheres_shadow hoverflow replay sInit,
    fun encodeOpen runOpen => ?_⟩
  have hheat := Coherence.coherence_overflow_heat runOpen hoverflow
  exact hheat.1.trans_le hheat.2

end H2Coherent

/-- Explicit bijection `(Bool × Bool) ≃ (Fin 2 → Bool)` used by the finite `H2Coherent` witness. -/
def pairCodeEquiv : (Bool × Bool) ≃ (Fin 2 → Bool) where
  toFun p := fun i => if i.val = 0 then p.1 else p.2
  invFun w := (w 0, w 1)
  left_inv p := by cases p; rfl
  right_inv w := by
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl

/-- Witness history encoder recording the latest two-bit perturbation via `pairCodeEquiv`. -/
def witnessCoherentEncode :
    (T : ℕ) → Coherence.History (Bool × Bool) T → (Fin 2 → Bool)
  | 0, _ => fun _ => false
  | _ + 1, h => pairCodeEquiv (h 0)

private theorem witness_overflowStep_eq (d : ℕ) :
    CodeOrigin.overflowStep (Fintype.card (Bool × Bool))
      (Fintype.card (Fin d → Bool × Bool)) = d + 1 := by
  have hK : Fintype.card (Bool × Bool) = 4 := by decide
  have hB : Fintype.card (Fin d → Bool × Bool) = 4 ^ d := by
    simp [hK]
  rw [CodeOrigin.overflowStep, hK, hB, Nat.log_pow (by decide : 1 < 4) d]

private theorem witness_steered_card (w : Fin 2 → Bool) :
    (CodeOrigin.steeredPerturbations
      (fun (c : Fin 2 → Bool) (u : Bool × Bool) => (u.1, c 0)) w).card = 2 := by
  change (Finset.univ.image (fun u : Bool × Bool => (u.1, w 0))).card = 2
  generalize w 0 = b
  cases b <;> decide

/-- Finite witness inhabiting `H2Coherent` at every positive interior dimension `d > 0` and
every positive Reynolds number `Re > 0`. -/
noncomputable def witnessIntelligence_h2coherent (d : ℕ) (hd : 0 < d) (Re : ℝ) (hRe : 0 < Re) :
    H2Coherent (witnessIntelligence Re hRe) (Fin d → Bool × Bool) (Bool × Bool) where
  toH2 := witnessIntelligence_h2 Re hRe
  interiorDim := d
  interiorDim_pos := hd
  interior_capacity_ge := by
    have hB : Fintype.card (Fin d → Bool × Bool) = 4 ^ d := by simp
    rw [hB]
    exact Nat.pow_le_pow_left (by decide : 2 ≤ 4) d
  flowModel := ⟨fun m => (m : ℝ), fun _ _ h => Nat.cast_le.mpr h⟩
  sustainingFlow := (d : ℝ)
  sustainingFlow_pos := Nat.cast_pos.mpr hd
  flow_sustains_interior := le_rfl
  sustainingCost := fun m => (m : ℝ)
  sustainingCost_pos := fun _ hm => Nat.cast_pos.mpr hm
  sustainingCost_strictMono := fun _ _ h => Nat.cast_lt.mpr h
  cost_le_sustainingFlow := le_rfl
  bath := ⟨1, 1, one_pos, one_pos⟩
  shadowRep := 0
  codeBits := 2
  nontrivial_perturbations := by decide
  encode := witnessCoherentEncode
  overflowRun :=
    CodeOrigin.idealEncodingProcess ⟨1, 1, one_pos, one_pos⟩
      (fun _ => (false, false)) (fun _ => false) (witnessCoherentEncode _)
  code_shorter_at_overflow := by
    rw [witness_overflowStep_eq d]
    have hcard : (Fintype.card (Bool × Bool) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [hcard, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    have hd' : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    push_cast
    linarith
  code_retains_entropy := by
    rw [witness_overflowStep_eq d]
    change 0 < Landauer.shannonEntropy
      (Coherence.outputDistribution (fun h : Coherence.History (Bool × Bool) (d + 1) =>
        pairCodeEquiv (h 0)))
    rw [CodeOrigin.outputDistribution_head_equiv pairCodeEquiv d, Landauer.shannonEntropy_uniform]
    have hcard : (Fintype.card (Fin 2 → Bool) : ℝ) = 4 := by norm_num
    rw [hcard]
    exact Real.log_pos (by norm_num)
  steer := fun w u => (u.1, w 0)
  steer_nontrivial := fun w => by
    rw [witness_steered_card w]
    decide
  steer_absorbs_open_overflow := by
    refine ⟨fun _ => false, ?_⟩
    rw [witness_steered_card, witness_overflowStep_eq d]
    have hB : Fintype.card (Fin d → Bool × Bool) = 2 ^ (2 * d) := by
      have h4 : Fintype.card (Fin d → Bool × Bool) = (2 ^ 2) ^ d := by simp
      rw [h4, ← Nat.pow_mul]
    rw [hB]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  feedback :=
    CodeOrigin.shiftFeedbackLoop hd (0 : ℝ)
      (fun w u => (bne u.1 (w 0), bne u.2 (w 1))) pairCodeEquiv
  feedback_coheres_shadow := fun _ _ _ => rfl
  closed_absorbs_open_overflow := by
    rw [witness_overflowStep_eq d]
    refine ⟨((0 : ℝ), fun _ => (false, false)), fun _ => false, rfl, ?_⟩
    exact CodeOrigin.shiftFeedbackLoop_closedRun_injective hd (0 : ℝ)
      (false, false) (fun _ => false)
      (fun w u => (bne u.1 (w 0), bne u.2 (w 1))) pairCodeEquiv
      (fun u => by cases u; simp)
      (by funext i; dsimp [pairCodeEquiv]; split_ifs <;> rfl)
      pairCodeEquiv.injective

/-- Finite satisfiability of `H2Coherent` at every positive size `d > 0`. -/
theorem h2coherent_satisfiable (d : ℕ) (hd : 0 < d) :
    Nonempty (H2Coherent
      (witnessIntelligence (d : ℝ) (Nat.cast_pos.mpr hd))
      (Fin d → Bool × Bool) (Bool × Bool)) :=
  ⟨witnessIntelligence_h2coherent d hd (d : ℝ) (Nat.cast_pos.mpr hd)⟩

end Unification.Hinge

-- Foundation audit for every theorem proved in Unification.Hinge
#print axioms Unification.Hinge.H1.separatingTest_ne_zero
#print axioms Unification.Hinge.H1.hasTriangleContent
#print axioms Unification.Hinge.H1.not_simultaneous_diagonal
#print axioms Unification.Hinge.H1.not_limit_of_simultaneous_diagonal
#print axioms Unification.Hinge.H1.navierStokes_carries_triangle_content
#print axioms Unification.Hinge.record_card_ge_re_nine_fourths
#print axioms Unification.Hinge.H1_zeitlin.commutator_restriction
#print axioms Unification.Hinge.H1_zeitlin.record_card_ge
#print axioms Unification.Hinge.H1_zeitlin.toH1
#print axioms Unification.Hinge.witnessFlow_h1
#print axioms Unification.Hinge.ReynoldsLadder.record_card_ge_nat_nine_fourths
#print axioms Unification.Hinge.H2.codeDim_lt_separated_rank
#print axioms Unification.Hinge.H2.shadow_cells_eq
#print axioms Unification.Hinge.H2.whole_hasTriangleContent
#print axioms Unification.Hinge.witnessIntelligence_h2
#print axioms Unification.Hinge.h2coherent_implies_h2
#print axioms Unification.Hinge.H2Coherent.sustainingCost_interior_pos
#print axioms Unification.Hinge.H2Coherent.codeBits_pos
#print axioms Unification.Hinge.H2Coherent.first_code_step_at_overflow
#print axioms Unification.Hinge.H2Coherent.steered_overflow_ge
#print axioms Unification.Hinge.H2Coherent.steered_strict_advantage
#print axioms Unification.Hinge.H2Coherent.closedLoop_beats_replay
#print axioms Unification.Hinge.h2coherent_satisfiable
