import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Unification.Clocks
import Unification.Metatime
import Unification.QuantumClassical
import Unification.Simultaneity

/-!
# Target 7: The Root Is Time — Clocked versus Relational Timing

Formal companion to the paper (*Bit from It: Proofs, Ideas, and Machine-Checked
Mathematics*), Sections 1, 3.3, and 4.1–4.3.

## What is proved here (linking `nine-fourths` directly)

1. **No free central clock (`no_free_central_clock_1d`, `no_free_central_clock_4d`,
   `supplied_clock_breaks_boost`).**
   Links `Unification.Simultaneity.no_central_clock`,
   `Unification.Simultaneity.not_exists_central_clock_4d`, and
   `Unification.Simultaneity.SuppliedCentralClock.not_boost_invariant`.
2. **Unclocked relational data versus clocked single-part laws
   (`unclocked_entries_not_invariant`, `unclocked_invariants_are_cycles`,
   `clocked_law_is_partByPart`, `unclocked_triangle_carriesWhole`,
   `clocked_vs_unclocked_dichotomy`).**
   Links `Unification.Clocks.entry_not_shiftInvariant`,
   `Unification.Clocks.shiftInvariant_iff_factors_through_cycles`,
   `Unification.QuantumClassical.ClockedSinglePartLaw.partByPart`,
   `Unification.QuantumClassical.matMulLaw_carriesWhole`, and
   `Unification.QuantumClassical.pairDataLaw_dichotomy`.
3. **Continuous change upstream of bounded-rate clocks (`silent_change_between_ticks`).**
   Links `Unification.Metatime.silent_change_on_arc`.
4. **Delay-history spaces are infinite-dimensional (`continuousDelayHistory_not_finite_dim`).**
   Paper Section 3.3 (citing Izhikevich 2006, p. 246, fn. 1): for any positive
   conduction delay `τ > 0`, the real vector space `C(Set.Icc (-τ) 0, ℝ)` of
   continuous initial histories across the delay window `[-τ, 0]` is not
   finite-dimensional.
5. **Clocked synchronous systems (`ClockedSystem`, `clocked_state_determines_trajectory`)
   and named empirical/philosophical premises (`UnclockedMindPremise`,
   `TransformerClockedPremise`).**
   Separates the proved mathematical contrast from the paper's empirical premises
   about mammalian cortex and synchronous transformers.
-/

namespace Unification.BitFromIt.TimeRoot

open Unification.Simultaneity Unification.Clocks Unification.QuantumClassical Unification.Metatime

/-! ### 1. Links to `nine-fourths`: no free central clock, cycles, and clocked vs unclocked laws -/

/-- No boost-invariant global central clock exists in 1+1 Minkowski space
(links `Unification.Simultaneity.no_central_clock`). -/
theorem no_free_central_clock_1d : IsEmpty GlobalCentralClock :=
  Simultaneity.no_central_clock

/-- No boost-invariant global central clock exists in 1+3 Minkowski space
(links `Unification.Simultaneity.not_exists_central_clock_4d`). -/
theorem no_free_central_clock_4d :
    ¬ ∃ τ : Event4 → ℝ,
        (∀ v : Velocity, ∀ e : Event4, τ (boostX v e) = τ e) ∧
        (∀ x y z t₁ t₂ : ℝ, t₁ < t₂ → τ ![t₁, x, y, z] < τ ![t₂, x, y, z]) :=
  Simultaneity.not_exists_central_clock_4d

/-- Supplying a central clock breaks Lorentz boost invariance
(links `Unification.Simultaneity.SuppliedCentralClock.not_boost_invariant`). -/
theorem supplied_clock_breaks_boost (C : SuppliedCentralClock) (v : Velocity)
    (hv : v.val ≠ 0) :
    ∃ e : Event, C.time (boost v e) ≠ C.time e :=
  C.not_boost_invariant v hv

/-- Without a central clock, no off-diagonal pairwise entry is shift-invariant
over a characteristic-zero field (links `Unification.Clocks.entry_not_shiftInvariant`). -/
theorem unclocked_entries_not_invariant {ι K : Type*} [DecidableEq ι] [Field K] [CharZero K]
    {i j : ι} (hij : i ≠ j) :
    ¬ ShiftInvariant (fun X : NonzeroPairData ι K => X.1 i j) :=
  Clocks.entry_not_shiftInvariant hij

/-- Without a central clock, a readout of nonzero pair data is shift-invariant iff
it factors through closed cycle products
(links `Unification.Clocks.shiftInvariant_iff_factors_through_cycles`). -/
theorem unclocked_invariants_are_cycles {ι K : Type*} [Field K] [Fintype ι] {α : Type*}
    (F : NonzeroPairData ι K → α) :
    ShiftInvariant F ↔
      ∃ g : ((m : ℕ) → (Fin (m + 1) → ι) → K) → α,
        ∀ X : NonzeroPairData ι K, F X = g (fun _ c => cycleProd X.1 c) :=
  Clocks.shiftInvariant_iff_factors_through_cycles F

/-- A clocked single-part law reduces to part-by-part form
(links `Unification.QuantumClassical.ClockedSinglePartLaw.partByPart`). -/
theorem clocked_law_is_partByPart {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ClockedSinglePartLaw ι) : PartByPart L.law :=
  L.partByPart

/-- Unclocked matrix multiplication carries a whole (`¬ PartByPart`) for every `n ≥ 2`
(links `Unification.QuantumClassical.matMulLaw_carriesWhole`). -/
theorem unclocked_triangle_carriesWhole {n : ℕ} (hn : 2 ≤ n) :
    CarriesWhole (matMulLaw n) :=
  QuantumClassical.matMulLaw_carriesWhole hn

/-- Sharp dichotomy in the two-parameter shift-equivariant pair-data family:
a law carries a whole iff its closed-triangle weight `α` is nonzero
(links `Unification.QuantumClassical.pairDataLaw_dichotomy`). -/
theorem clocked_vs_unclocked_dichotomy {n : ℕ} (hn : 2 ≤ n) (α β : ℝ) :
    CarriesWhole (pairDataLaw n α β) ↔ α ≠ 0 :=
  QuantumClassical.pairDataLaw_dichotomy hn α β

/-- Continuous change always occurs silently between ticks of any bounded-rate
registered clock (links `Unification.Metatime.silent_change_on_arc`). -/
theorem silent_change_between_ticks {X : Type*} [MetricSpace X] {x : ℝ → X}
    (C : RegisteredClock) {a b : ℝ} (hab : a < b) (hx : ContinuousOn x (Set.Icc a b))
    (hne : x a ≠ x b) :
    ∃ s ∈ Set.Icc a b, ∃ t ∈ Set.Icc a b, s < t ∧ C.count s = C.count t ∧ x s ≠ x t :=
  Metatime.silent_change_on_arc C hab hx hne

/-! ### 2. Delay-history spaces are infinite-dimensional (Paper Section 3.3, Izhikevich 2006) -/

/-- The closed delay window `[-τ, 0]` of signals in flight for conduction delay `τ`. -/
abbrev DelayWindow (τ : ℝ) := Set.Icc (-τ) 0

/-- Grid node `-τ * k / (m + 1)` inside the delay window `[-τ, 0]`. -/
private noncomputable def delayNode {τ : ℝ} (hτ : 0 < τ) (m : ℕ) (k : Fin (m + 1)) : DelayWindow τ :=
  ⟨-(τ * (k.val : ℝ) / ((m + 1 : ℕ) : ℝ)), by
    have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hk_le : (k.val : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast le_of_lt k.isLt
    have hfrac_le : (k.val : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hm).mpr hk_le
    have hmul_le : τ * ((k.val : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ τ := by
      nlinarith
    have hnonneg : 0 ≤ τ * (k.val : ℝ) / ((m + 1 : ℕ) : ℝ) := by positivity
    constructor
    · have : τ * (k.val : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ τ := by
        simpa [mul_div_assoc] using hmul_le
      linarith
    · linarith⟩

/-- Continuous tent function peaking at `1` at `delayNode hτ m k` and vanishing at every
other grid node `delayNode hτ m j` (`j ≠ k`). -/
private noncomputable def delayTent {τ : ℝ} (hτ : 0 < τ) (m : ℕ) (k : Fin (m + 1)) :
    C(DelayWindow τ, ℝ) :=
  ⟨fun t => max 0 (1 - (((m + 1 : ℕ) : ℝ) / τ) * |t.1 - (delayNode hτ m k).1|),
   by fun_prop⟩

private theorem delayTent_apply_self {τ : ℝ} (hτ : 0 < τ) (m : ℕ) (k : Fin (m + 1)) :
    delayTent hτ m k (delayNode hτ m k) = 1 := by
  simp [delayTent]

private theorem delayTent_apply_ne {τ : ℝ} (hτ : 0 < τ) (m : ℕ) {k j : Fin (m + 1)}
    (hne : j ≠ k) : delayTent hτ m k (delayNode hτ m j) = 0 := by
  have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hdiff : |(delayNode hτ m j).1 - (delayNode hτ m k).1| =
      (τ / ((m + 1 : ℕ) : ℝ)) * |(j.val : ℝ) - (k.val : ℝ)| := by
    simp only [delayNode]
    have heq : -(τ * (j.val : ℝ) / ((m + 1 : ℕ) : ℝ)) - -(τ * (k.val : ℝ) / ((m + 1 : ℕ) : ℝ)) =
        -(τ / ((m + 1 : ℕ) : ℝ) * ((j.val : ℝ) - (k.val : ℝ))) := by ring
    rw [heq, abs_neg, abs_mul, abs_of_pos (div_pos hτ hm)]
  have hge1 : (1 : ℝ) ≤ |(j.val : ℝ) - (k.val : ℝ)| := by
    have hval_ne : j.val ≠ k.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have h1 : (j.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]
      linarith
    · have h1 : (k.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]
      linarith
  have hprod : 1 ≤ (((m + 1 : ℕ) : ℝ) / τ) * |(delayNode hτ m j).1 - (delayNode hτ m k).1| := by
    rw [hdiff]
    have hcancel : (((m + 1 : ℕ) : ℝ) / τ) * (τ / ((m + 1 : ℕ) : ℝ)) = 1 := by
      field_simp [hτ.ne', hm.ne']
    calc
      1 ≤ |(j.val : ℝ) - (k.val : ℝ)| := hge1
      _ = 1 * |(j.val : ℝ) - (k.val : ℝ)| := (one_mul _).symm
      _ = ((((m + 1 : ℕ) : ℝ) / τ) * (τ / ((m + 1 : ℕ) : ℝ))) * |(j.val : ℝ) - (k.val : ℝ)| := by
            rw [hcancel]
      _ = (((m + 1 : ℕ) : ℝ) / τ) * ((τ / ((m + 1 : ℕ) : ℝ)) * |(j.val : ℝ) - (k.val : ℝ)|) := by
            ring
  simp only [delayTent, ContinuousMap.coe_mk]
  exact max_eq_left (by linarith)

/-- **Paper Section 3.3 (Izhikevich 2006, p. 246, fn. 1):** for any positive conduction
delay `τ > 0`, the space `C(Set.Icc (-τ) 0, ℝ)` of continuous initial histories across
the delay window `[-τ, 0]` is infinite-dimensional over `ℝ`. -/
theorem continuousDelayHistory_not_finite_dim {τ : ℝ} (hτ : 0 < τ) :
    ¬ Module.Finite ℝ C(DelayWindow τ, ℝ) := by
  intro hfin
  let d : ℕ := Module.finrank ℝ C(DelayWindow τ, ℝ)
  let eval : C(DelayWindow τ, ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) :=
    { toFun := fun g k => g (delayNode hτ d k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective eval := by
    intro v
    refine ⟨∑ k : Fin (d + 1), v k • delayTent hτ d k, ?_⟩
    rw [map_sum]
    funext j
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, eval,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single j]
    · rw [delayTent_apply_self, mul_one]
    · intro k _ hkj
      rw [delayTent_apply_ne hτ d (Ne.symm hkj), mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hle : Module.finrank ℝ (Fin (d + 1) → ℝ) ≤ Module.finrank ℝ C(DelayWindow τ, ℝ) :=
    LinearMap.finrank_le_finrank_of_surjective hsurj
  rw [Module.finrank_pi, Fintype.card_fin] at hle
  dsimp only [d] at hle
  omega

/-! ### 3. Clocked synchronous systems and named premises (Paper Sections 3.3 & 4.1–4.3) -/

/-- A clocked synchronous system (such as a discrete transformer pass): computation
advances in discrete global ticks `step : State → State`, with state cleanly readable
and copyable between ticks. -/
structure ClockedSystem (State : Type*) where
  step : State → State

/-- Trajectory of a clocked system starting from initial state `s₀`. -/
def ClockedSystem.run {State : Type*} (S : ClockedSystem State) (s₀ : State) (n : ℕ) : State :=
  S.step^[n] s₀

/-- In a clocked system, reading the state at tick `n` determines the next tick
and the entire future trajectory uniquely, with exact state copying possible at every tick. -/
theorem clocked_state_determines_trajectory {State : Type*} (S : ClockedSystem State)
    {s₁ s₂ : State} {n : ℕ} (h : S.run s₁ n = S.run s₂ n) (k : ℕ) :
    S.run s₁ (n + k) = S.run s₂ (n + k) := by
  simp only [ClockedSystem.run] at h ⊢
  rw [add_comm n k, Function.iterate_add_apply, Function.iterate_add_apply, h]

/-- **Named Premise (Paper Sections 3.3 & 4.1 — Unclocked Relational Mind):**
biological mathematical thought is realised by an unclocked continuous system whose
next state depends causally on relative timings across finite conduction delays,
so no finite readout taken at an instant registers the full causal state. -/
structure UnclockedMindPremise (CausalState Readout : Type*) where
  /-- Readout map from the unclocked causal state to a finite-precision record. -/
  readout : CausalState → Readout
  /-- True next-state evolution of the unclocked system. -/
  evolve : CausalState → CausalState
  /-- Some distinct causal states share the same readout yet evolve to distinct readouts
      (arrival-order / relative-timing sensitivity not captured by the record). -/
  timing_sensitive : ∃ x y : CausalState, readout x = readout y ∧ readout (evolve x) ≠ readout (evolve y)

/-- Direct contrapositive restatement of `P.timing_sensitive` (CONDITIONAL on
`UnclockedMindPremise`): because `P.timing_sensitive` already supplies two causal
states with equal readout and unequal next readout, no function `Readout → Readout`
can predict `P.readout (P.evolve x)` from `P.readout x`. -/
theorem unclocked_mind_not_closed_under_readout {CausalState Readout : Type*}
    (P : UnclockedMindPremise CausalState Readout) :
    ¬ ∃ f : Readout → Readout, ∀ x : CausalState, P.readout (P.evolve x) = f (P.readout x) := by
  rintro ⟨f, hf⟩
  rcases P.timing_sensitive with ⟨x, y, hxy, hne⟩
  apply hne
  rw [hf x, hf y, hxy]

/-- **Named Premise (Paper Sections 4.2 & 4.3 — Moderate-Dimensional Clocked Transformer):**
a transformer occupies a clocked regime with a large countable residual stream
(`residualDim`) and synchronous step updates; whether its combinatorics hold a
"frozen form" of an idea is deliberately omitted from this interface. -/
structure TransformerClockedPremise (State : Type*) where
  system : ClockedSystem State
  residualDim : ℕ
  residualDim_pos : 0 < residualDim

/-- Bundled theorem uniting four `TimeRoot` results behind Paper Section 3.3
("The root is time"):
(1) no boost-invariant global central clock in 1+1 Minkowski space (`IsEmpty GlobalCentralClock`),
(2) no boost-invariant global central clock in 1+3 Minkowski space,
(3) unclocked matrix multiplication `matMulLaw n` satisfies `CarriesWhole` (`n ≥ 2`), and
(4) any positive delay window `[-τ, 0]` (`τ > 0`) has an infinite-dimensional continuous
history space `C(DelayWindow τ, ℝ)`.
(Cycle-only invariance of unclocked pair data and `PartByPart` reduction of clocked
single-part laws are proved separately above in `unclocked_invariants_are_cycles` and
`clocked_law_is_partByPart`.) -/
theorem time_root_bundle {n : ℕ} (hn : 2 ≤ n) {τ : ℝ} (hτ : 0 < τ) :
    IsEmpty GlobalCentralClock ∧
    (¬ ∃ f : Event4 → ℝ,
      (∀ v : Velocity, ∀ e : Event4, f (boostX v e) = f e) ∧
      (∀ x y z t₁ t₂ : ℝ, t₁ < t₂ → f ![t₁, x, y, z] < f ![t₂, x, y, z])) ∧
    CarriesWhole (matMulLaw n) ∧
    ¬ Module.Finite ℝ C(DelayWindow τ, ℝ) :=
  ⟨no_free_central_clock_1d, no_free_central_clock_4d,
   unclocked_triangle_carriesWhole hn, continuousDelayHistory_not_finite_dim hτ⟩

end Unification.BitFromIt.TimeRoot

#print axioms Unification.BitFromIt.TimeRoot.no_free_central_clock_1d
#print axioms Unification.BitFromIt.TimeRoot.no_free_central_clock_4d
#print axioms Unification.BitFromIt.TimeRoot.supplied_clock_breaks_boost
#print axioms Unification.BitFromIt.TimeRoot.unclocked_entries_not_invariant
#print axioms Unification.BitFromIt.TimeRoot.unclocked_invariants_are_cycles
#print axioms Unification.BitFromIt.TimeRoot.clocked_law_is_partByPart
#print axioms Unification.BitFromIt.TimeRoot.unclocked_triangle_carriesWhole
#print axioms Unification.BitFromIt.TimeRoot.clocked_vs_unclocked_dichotomy
#print axioms Unification.BitFromIt.TimeRoot.silent_change_between_ticks
#print axioms Unification.BitFromIt.TimeRoot.continuousDelayHistory_not_finite_dim
#print axioms Unification.BitFromIt.TimeRoot.clocked_state_determines_trajectory
#print axioms Unification.BitFromIt.TimeRoot.unclocked_mind_not_closed_under_readout
#print axioms Unification.BitFromIt.TimeRoot.time_root_bundle
