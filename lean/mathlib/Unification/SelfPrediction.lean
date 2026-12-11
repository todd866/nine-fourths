import Mathlib.Computability.Halting
import Mathlib.Computability.RE
import Unification.SpaceTimeSplit
import Unification.Upstream.Extender

/-!
# Self-prediction: the diagonal, the unbounded horizon, and the scale

## THESIS

A mind is a high-dimensional return: a torus of many tuned clocks that loops back on itself. A
system that loops back on itself contains its own predictor. Below the scale where its records
concentrate, what it does next cannot be settled from inside.

This header is a thesis, not a theorem. Reading the mathematics below as an account of free
will, or as a statement about an infinite-dimensional intelligence, is THESIS. Nothing in this
module shows that a mind, a brain or any living system meets the premises of any statement
below, and nothing here confirms that reading or any hypothesis about living systems. The
mathematics is about Boolean functions, computable maps on `ℕ`, and independent bounded random
variables. What is proved is the formal core: self-reference and undecidability.

## Grounding in Mathlib and literature

- **Mathlib (`Mathlib.Computability.Halting`, `Mathlib.Computability.RE`):** the same imports
  `Unification/Upstream/Extender.lean` builds on. `ComputablePred.halting_problem` and
  `ComputablePred.halting_problem_not_re` are the two undecidability results used below.
- **Moore (1990):** C. Moore, *Unpredictability and undecidability in dynamical systems*,
  Physical Review Letters 64 (1990), as cited in `docs/ZEITLIN_PRIOR_ART.md`. The claim that
  finitely specified dynamics can simulate
  any Turing machine is taken from there as the explicit hypothesis `SimulatesTuringMachines`
  (BRIDGE). It is not proved here.

## Status of each claim

- **DEFINITION** `PredictiveSystem` (a next-step action and a predictor it consults), `Correct`,
  and `contrary` (consult a predictor, then negate), restated by `contrary_mem`.
- **PROVED** (diagonal) `contrary_predictor_wrong` and `contrary_not_correct`: a system that acts
  contrary to its predictor at a state makes that predictor wrong there.
- **PROVED** (diagonal, general form) `no_predictor_correct_on_contrary_closed_class`: on a
  nonempty state space, for a nonempty class of systems closed under "consult `pred`, then
  negate", `pred` is not correct on every system of the class.
- **DEFINITION** `Dynamics` and `Enters`; **BRIDGE** `SimulatesTuringMachines`: a computably
  listed family of finitely specified dynamics whose trajectories enter a halting point exactly
  when a Turing machine halts.
- **PROVED** from that bridge `no_point_decider`, `no_point_corecider` and
  `no_region_decider`: no computable decider settles, across the family, whether the trajectory
  from `x` ever enters a region `A`, and the complement is not even enumerable.
- **PROVED** `enters_re` and `Dynamics.enters_re`: for each finitely specified dynamics, entry
  into a point is recursively enumerable. So the question is semidecidable for each system and
  undecidable across a universal family.
- **PROVED** `character_and_step` (the scale): a corollary of the diagonal theorem and of the
  concentration results of `Unification.SpaceTimeSplit`, with nothing added.
- **THESIS** the reading of the last corollary as "who someone is" against "what they do next".
- **THESIS** `selfPredictionInterpretationStatus`: the first paragraph.

## Vocabulary

"Free will" is not used for any statement in this module. The proved statement about a single
next step is that its deviation probability does not fall with the number of couplings.
-/

namespace Unification.SelfPrediction

open Computable Nat.Partrec
open Unification.SpaceTimeSplit Unification.CertaintyFront

/-! ## Section 1: Diagonal self-prediction -/

/-- **DEFINITION** (system with a predictor). The next action `act` of a system as a function of
its state, and a predictor `pred` that it consults. -/
structure PredictiveSystem (S : Type*) where
  act : S → Bool
  pred : S → Bool

/-- **DEFINITION** (correct predictor). `pred` agrees with the system's action at every state. -/
def Correct {S : Type*} (pred : S → Bool) (sys : PredictiveSystem S) : Prop :=
  ∀ s, pred s = sys.act s

/-- **DEFINITION** (consult, then negate). The system whose action is the negation of what the
predictor `pred` says, and which consults `pred`. It is formed from a predictor alone: the
negated system does not depend on the system it is formed from. -/
def contrary {S : Type*} (pred : S → Bool) : PredictiveSystem S where
  act := fun s => !pred s
  pred := pred

/-- **DEFINITION** (restated, not a result). The system formed by "consult `pred`, then negate"
acts contrary to the predictor it consults at every state. This is `contrary` unfolded. -/
theorem contrary_mem {S : Type*} (pred : S → Bool) (s : S) :
    (contrary pred).act s = !(contrary pred).pred s := rfl

/-- **PROVED** (diagonal self-prediction). If the system can act contrary to its predictor, so
that some state has `act s = !pred s`, then its predictor is wrong on that state. -/
theorem contrary_predictor_wrong {S : Type*} (sys : PredictiveSystem S) {s : S}
    (h : sys.act s = !sys.pred s) : sys.pred s ≠ sys.act s := by
  rw [h]
  exact (Bool.not_ne_self _).symm

/-- **PROVED** (diagonal self-prediction). A system that can act contrary to its predictor at
some state has an incorrect predictor. -/
theorem contrary_not_correct {S : Type*} (sys : PredictiveSystem S) {s : S}
    (h : sys.act s = !sys.pred s) : ¬ Correct sys.pred sys :=
  fun hcorrect => contrary_predictor_wrong sys h (hcorrect s)

/-- **PROVED** (the general form). Let the state space be nonempty and let `C` be a nonempty
class of systems closed under "consult `pred`, then negate". Then `pred` is not correct on
every system in `C`. -/
theorem no_predictor_correct_on_contrary_closed_class {S : Type*} [Nonempty S]
    (C : Set (PredictiveSystem S)) (hC : C.Nonempty) (pred : S → Bool)
    (hclosed : ∀ sys ∈ C, contrary pred ∈ C) :
    ¬ ∀ sys ∈ C, Correct pred sys := by
  rintro hcorrect
  obtain ⟨sys, hsys⟩ := hC
  have hin : contrary pred ∈ C := hclosed sys hsys
  refine Nonempty.elim (α := S) inferInstance fun s => ?_
  exact contrary_predictor_wrong (contrary pred) (contrary_mem pred s) (hcorrect _ hin s)

/-! ## Section 2: Unbounded-horizon prediction for universal systems -/

/-- **DEFINITION** (finitely specified dynamics). A discrete dynamics on coded states whose
step is primitive recursive, hence computable: the dynamics is given by a finite description. -/
structure Dynamics where
  step : ℕ → ℕ
  step_primrec : Primrec step

/-- **DEFINITION** (enters a region). The trajectory from `x` is ever in the region `A`. -/
def Enters (step : ℕ → ℕ) (x : ℕ) (A : Set ℕ) : Prop :=
  ∃ n, step^[n] x ∈ A

/-- **PROVED** (semidecidable). For a primitive recursive step, entry into a point is
recursively enumerable: run the trajectory and stop at the first hit. Built on Mathlib's
`Primrec.nat_iterate`, `Partrec.rfind` and `Partrec.dom_re`. -/
theorem enters_re {step : ℕ → ℕ} (hstep : Primrec step) (y : ℕ) :
    REPred fun x : ℕ => Enters step x {y} := by
  have hiter : Primrec fun p : ℕ × ℕ => step^[p.2] p.1 :=
    Primrec.nat_iterate Primrec.snd Primrec.fst (hstep.comp₂ Primrec₂.right)
  have hdec : Computable fun p : ℕ × ℕ => decide (step^[p.2] p.1 = y) :=
    (Primrec.eq.comp hiter (Primrec.const y)).decide.to_comp
  have hp : Partrec₂ (fun (x : ℕ) (n : ℕ) => Part.some (decide (step^[n] x = y))) := by
    refine Partrec.of_eq (hdec.computablePred.decide.partrec.to₂) ?_
    intro x
    rfl
  have hr : Partrec fun x : ℕ =>
      Nat.rfind (fun n => Part.some (decide (step^[n] x = y)) : ℕ →. Bool) := Partrec.rfind hp
  refine hr.dom_re.of_eq fun x => ?_
  refine Iff.trans (Nat.rfind_dom
    (p := (fun n => Part.some (decide (step^[n] x = y)) : ℕ →. Bool))) ?_
  constructor
  · rintro ⟨n, hn, -⟩
    exact ⟨n, by simpa using hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by simpa using hn, fun _ => Part.some_dom _⟩

/-- **PROVED** (semidecidable, for each member). For each finitely specified dynamics, entry
into a point is recursively enumerable. -/
theorem Dynamics.enters_re (D : Dynamics) (y : ℕ) :
    REPred fun x : ℕ => Enters D.step x {y} :=
  Unification.SelfPrediction.enters_re D.step_primrec y

/-- **BRIDGE** (simulation, after Moore 1990). A family `fam` of finitely specified dynamics,
listed by natural number, simulates every Turing machine: for each code `c`, the member
`fam (spec c)` has a start point `start c` whose trajectory enters the point `halt c` exactly
when the machine `c` halts on `0`. The specification, start and halt points are computable in
the code. This is a hypothesis about the family, not a result of this module. -/
structure SimulatesTuringMachines (fam : ℕ → Dynamics) where
  spec : Code → ℕ
  start : Code → ℕ
  halt : Code → ℕ
  spec_computable : Computable spec
  start_computable : Computable start
  halt_computable : Computable halt
  simulates : ∀ c : Code,
    Enters (fam (spec c)).step (start c) {halt c} ↔ (Code.eval c 0).Dom

/-- **PROVED** from the bridge (undecidability of the unbounded horizon). If the family
simulates every Turing machine, then no computable procedure settles, for every member `k`,
start `x` and point `y`, whether the trajectory from `x` ever reaches `y`. The proof is the
reduction to Mathlib's `ComputablePred.halting_problem`. -/
theorem no_point_decider {fam : ℕ → Dynamics} (H : SimulatesTuringMachines fam) :
    ¬ ComputablePred fun q : ℕ × ℕ × ℕ => Enters (fam q.1).step q.2.1 {q.2.2} := by
  intro hdec
  classical
  obtain ⟨f, hf, hp⟩ := ComputablePred.computable_iff.1 hdec
  refine ComputablePred.halting_problem 0 ⟨inferInstance, ?_⟩
  refine (hf.comp (H.spec_computable.pair (H.start_computable.pair H.halt_computable))).of_eq
    fun c => ?_
  have h₁ := (congrFun hp (H.spec c, H.start c, H.halt c)).symm
  have hdec : decide (f (H.spec c, H.start c, H.halt c) = true) =
      f (H.spec c, H.start c, H.halt c) := by
    cases f (H.spec c, H.start c, H.halt c) <;> simp
  refine Eq.trans hdec.symm ?_
  -- the decider says `true` exactly when the machine halts
  have hmp : (f (H.spec c, H.start c, H.halt c) = true) → (Code.eval c 0).Dom :=
    fun h => (H.simulates c).mp (Eq.mp h₁ h)
  have hpm : (Code.eval c 0).Dom → f (H.spec c, H.start c, H.halt c) = true :=
    fun h => Eq.mp h₁.symm ((H.simulates c).mpr h)
  rw [← hdec]
  by_cases hP : (Code.eval c 0).Dom
  · simp [hpm hP, hP]
  · have hf : f (H.spec c, H.start c, H.halt c) = false :=
      Bool.eq_false_iff.mpr fun h => hP (hmp h)
    simp [hf, hP]

/-- **PROVED** from the bridge (the complement is not enumerable). Under the same hypothesis,
no computable procedure enumerates the triples whose trajectory never reaches the point. Built
on `ComputablePred.halting_problem_not_re`, as in
`Unification.Upstream.Extender.incompleteness_from_halting`. -/
theorem no_point_corecider {fam : ℕ → Dynamics} (H : SimulatesTuringMachines fam) :
    ¬ REPred fun q : ℕ × ℕ × ℕ => ¬ Enters (fam q.1).step q.2.1 {q.2.2} := by
  intro hdec
  have h : REPred fun c : Code =>
      ¬ Enters (fam (H.spec c)).step (H.start c) {H.halt c} := by
    show Partrec fun c : Code => Part.assert _ _
    exact Partrec.comp hdec (H.spec_computable.pair (H.start_computable.pair H.halt_computable))
  exact ComputablePred.halting_problem_not_re 0 (h.of_eq fun c => not_congr (H.simulates c))

/-- **PROVED** from the bridge (regions). Under the same hypothesis there is no decider for
regions that is correct on every region and computable when the region is a point: a point is
a region, so such a decider would decide the point case. -/
theorem no_region_decider {fam : ℕ → Dynamics} (H : SimulatesTuringMachines fam)
    (dec : ℕ → ℕ → Set ℕ → Bool)
    (hcorrect : ∀ k x (A : Set ℕ), dec k x A = true ↔ Enters (fam k).step x A)
    (hcomputable : Computable fun q : ℕ × ℕ × ℕ => dec q.1 q.2.1 {q.2.2}) : False := by
  classical
  refine no_point_decider H ⟨inferInstance, hcomputable.of_eq fun q => ?_⟩
  by_cases h : Enters (fam q.1).step q.2.1 {q.2.2}
  · have hdec := (hcorrect _ _ _).2 h
    simp [hdec, h]
  · have hdec := (hcorrect _ _ _).not.2 h
    simp [hdec, h]

/-! ## Section 3: The scale: the character concentrates, the step does not

Take `n` fair coins as the couplings. The next step is one coin; the character is their mean.

**PROVED**, a corollary of Section 1 and of `Unification.SpaceTimeSplit.coins_character_bound`
and `Unification.SpaceTimeSplit.coins_thread_deviation_eq_one`, with nothing added
(`character_and_step`): on a class of systems on the coin configurations that contains the
next-step system `stepSystem i` and is closed under "consult `pred`, then negate", no predictor
is right on every system; the character of `n` couplings deviates by `t` with probability at
most `2 • exp (-2 • n • t²)`; and a single step deviates by any `t ≤ 1 / 2` with probability
`1`, whatever `n` is.

**THESIS**, a reading and not a theorem: predictability holds for the character and fails for
the step. The two probability statements are about independent fair coins. They stand beside
the diagonal theorem because they share a state space with it; no statement in Lean ties the
measure of the coins to a physical system. -/

/-- **DEFINITION** (the next step as a system). The state is a configuration of `n` coins, the
action reads coin `i`, and the predictor consulted is constant. -/
def stepSystem {n : ℕ} (i : Fin n) : PredictiveSystem (Fin n → Bool) where
  act := fun ω => ω i
  pred := fun _ => true

/-- **PROVED** (the scale; corollary). Let `n ≥ 1` and let `C` be a class of systems on the
coin configurations that contains the next-step system `stepSystem i` and, for every predictor
`pred` and every member, contains the system that consults `pred` and negates it. Then:

1. no predictor is correct on every system of `C` (diagonal);
2. the character, the mean of the `n` coins, deviates from `1 / 2` by at least `t` with
   probability at most `2 • exp (-2 • n • t²)` (concentration);
3. the step, coin `i`, deviates from `1 / 2` by any `t ≤ 1 / 2` with probability `1`, for
   every `n` (no improvement with `n`). -/
theorem character_and_step {n : ℕ} (hn : 0 < n) (i : Fin n)
    (C : Set (PredictiveSystem (Fin n → Bool))) (hstep : stepSystem i ∈ C)
    (hclosed : ∀ (pred : (Fin n → Bool) → Bool), ∀ sys ∈ C, contrary pred ∈ C) :
    (¬ ∃ pred, ∀ sys ∈ C, Correct pred sys) ∧
    (∀ {t : ℝ}, 0 ≤ t →
      (fairCoinProductMeasure n).real
          {ω | t ≤ |armMean (fun j ω => trueIndicator (ω j)) ω - 1 / 2|} ≤
        2 * Real.exp (-2 * n * t ^ 2)) ∧
    (∀ {t : ℝ}, t ≤ 1 / 2 →
      (fairCoinProductMeasure n).real {ω | t ≤ |trueIndicator ((stepSystem i).act ω) - 1 / 2|} = 1) :=
  ⟨fun ⟨pred, hcorrect⟩ =>
    no_predictor_correct_on_contrary_closed_class C ⟨_, hstep⟩ pred (hclosed pred) hcorrect,
    fun ht => coins_character_bound n hn ht,
    fun ht => coins_thread_deviation_eq_one n i ht⟩

/-- **THESIS:** the identification of a system that contains its own predictor with a mind, and
of the open next step with free will, lies outside Lean. -/
def selfPredictionInterpretationStatus : Unification.Upstream.EpistemicTag := .thesis

end Unification.SelfPrediction

#print axioms Unification.SelfPrediction.contrary_mem
#print axioms Unification.SelfPrediction.contrary_predictor_wrong
#print axioms Unification.SelfPrediction.contrary_not_correct
#print axioms Unification.SelfPrediction.no_predictor_correct_on_contrary_closed_class
#print axioms Unification.SelfPrediction.enters_re
#print axioms Unification.SelfPrediction.Dynamics.enters_re
#print axioms Unification.SelfPrediction.no_point_decider
#print axioms Unification.SelfPrediction.no_point_corecider
#print axioms Unification.SelfPrediction.no_region_decider
#print axioms Unification.SelfPrediction.character_and_step
