import Unification.BitFromIt.InformationVsIdea
import Unification.BitFromIt.ProofIrrelevance
import Unification.BitFromIt.CertificationVsDigestion
import Unification.BitFromIt.MeasurabilityHorizon
import Unification.BitFromIt.GrokkingResonance
import Unification.BitFromIt.IncompletenessExtender
import Unification.BitFromIt.TimeRoot

/-!
# Formal Companion to *Bit from It* (Paper 123)

Aggregates the seven audited Lean 4 + Mathlib modules accompanying Ian Todd's
paper *Bit from It: Proofs, Ideas, and Machine-Checked Mathematics* (targeted at
*Minds and Machines*):

1. `Unification.BitFromIt.InformationVsIdea` — finite traces, decidable checking,
   identical cut readouts for non-equivalent wholes (`Whole.cuts_do_not_fix_whole`),
   matched parity readout vs. proper subsets, factored multilinear products, and
   existence without fixing internal realisation.
2. `Unification.BitFromIt.ProofIrrelevance` — definitional proof irrelevance in
   Lean's kernel, certificate-records-THAT-not-WHAT, and the gear-train model of
   idle gears and shortening/padding invariance.
3. `Unification.BitFromIt.CertificationVsDigestion` — the "remove every mind" test,
   non-determination of reader digestion/understanding by trace, separation of
   "digested" from "understood", Table 1 quadrants, cues/basins/silence, and
   prover vs. pedagogical engine.
4. `Unification.BitFromIt.MeasurabilityHorizon` — relative volume `ε^d → 0`,
   exact `(1 / ε)^d` covering lower bound on `[0, 1]^d`, `O(log N / log (1 / ε))`
   dimension ceiling, Lloyd (2002) and Eckmann–Ruelle (1992) numeric corollaries
   under named resource hypotheses, and differential-entropy coordinate shift.
5. `Unification.BitFromIt.GrokkingResonance` — faithful representation of modular
   addition on `ZMod n` via unit-circle additive phase characters, trigonometric
   angle-addition circuit (Nanda et al. 2023), and character-orthogonality resonance.
6. `Unification.BitFromIt.IncompletenessExtender` — strict extension chains,
   non-membership of any extender choice function in the chain it extends,
   named Gödel incompleteness interface (citing `FormalizedFormalLogic/Foundation`),
   and free will as a named premise linked to `Unification.Premises.FW`.
7. `Unification.BitFromIt.TimeRoot` — links to `Simultaneity`, `Clocks`,
   `QuantumClassical`, and `Metatime`, infinite-dimensionality of continuous
   delay-history spaces, and clocked vs. unclocked named premises.

See `docs/BIT_FROM_IT.md` for the full claim-by-claim mapping and residue table.
-/

namespace Unification.BitFromIt

open InformationVsIdea ProofIrrelevance CertificationVsDigestion
  MeasurabilityHorizon GrokkingResonance IncompletenessExtender TimeRoot

/-- Top-level synthesis bundling the core pure-mathematics theorems across all
seven targets of the *Bit from It* formal companion (zero physical or
philosophical hypotheses required for this core mathematical bundle). -/
theorem bit_from_it_core_bundle {n m : ℕ} (hn : 2 ≤ n) [NeZero m]
    {P : Prop} (p q : P) {τ : ℝ} (hτ : 0 < τ) :
    -- (1) Cuts do not fix the whole
    (¬ ∃ (P_map Q_map : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin (n * n) → ℝ))
        (R_map : (Fin (n * n) → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ),
        ∀ A B, A * B = R_map (P_map A * Q_map B)) ∧
    -- (2) Kernel definitional proof irrelevance
    (p = q) ∧
    -- (3) Digested does not imply understood
    (∃ s : EpistemicStage, 0 < stageGrade s ∧ ¬ stageUnderstood s) ∧
    -- (4) Covering lower bound diverges at fixed precision 1/2
    Filter.Tendsto (fun d : ℕ => (1 / (1 / 2 : ℝ)) ^ d) Filter.atTop Filter.atTop ∧
    -- (5) Modular addition becomes phase multiplication on ZMod m
    (∀ k a b : ZMod m, phaseChar m k (a + b) = phaseChar m k a * phaseChar m k b) ∧
    -- (6) No member of a strict chain strictly extends every stage of the chain
    (∀ {Theory Sentence : Type*} (S : FormalSystem Theory Sentence)
      (c : ℕ → Theory) (U : Theory), (∀ k, S.StrictExtends (c k) U) → U ∉ Set.range c) ∧
    -- (7) No free global central clock and infinite-dimensional delay history space
    (IsEmpty Unification.Simultaneity.GlobalCentralClock ∧
      ¬ Module.Finite ℝ C(DelayWindow τ, ℝ)) :=
  ⟨Whole.cuts_do_not_fix_whole hn,
   kernel_proof_irrelevance p q,
   digested_does_not_imply_understood,
   covering_diverges_with_dim (by norm_num) (by norm_num),
   fun k a b => phaseChar_add m k a b,
   fun S c U hU => no_member_extends_nat_chain S c U hU,
   ⟨no_free_central_clock_1d, continuousDelayHistory_not_finite_dim hτ⟩⟩

end Unification.BitFromIt

#print axioms Unification.BitFromIt.bit_from_it_core_bundle
