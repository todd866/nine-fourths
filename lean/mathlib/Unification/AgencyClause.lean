import Unification.Premises
import Unification.Landauer
import Unification.PrimeBathArrow

/-!
# Agency at the infinite-dimensional interface

**Premise.** A reversible whole is observed through a finite registrar; commitment of a
distinction costs heat; the whole may carry conserved quantities that bound reversible motion;
the register cannot fix which continuation occurs at thermal overflow.

**THESIS (minds / free will).** Nothing in this file identifies agency with minds, subjects, or
causal powers of conscious agents. Record unpredictability reuses the proved merge
non-functionality of `Unification.Premises.FW`, which is a structural fact about
minimum-heat encodings, not a claim about volition.

## `AgencyInterface`

Bundles:

1. a reversible whole (`step : W ≃ W`);
2. a conserved quantity `inv : W → I` preserved by `step`;
3. a finite record readout (field `readout : W → R`, written `rec` in prose; `R` finite);
4. a commit map `commit : W → C` (the choice visible after registration).

Reversible reachability is bidirectional iteration of `step`.
-/

namespace Unification.AgencyClause

open Coherence Landauer Unification.Premises Unification.Premises.FW
open Unification.PrimeBathArrow
open scoped BigOperators

/-! ## Reversible interface -/

/-- **Agency interface:** reversible whole, conserved `inv`, finite readout, and commit map. -/
structure AgencyInterface (W I R C : Type*) [Fintype R] where
  /-- Reversible one-step evolution on the whole. -/
  step : W ≃ W
  /-- Conserved quantity `inv : W → I` (field `invariant`; `inv` is reserved). -/
  invariant : W → I
  /-- Preservation of the invariant along `step`. -/
  invariant_step : ∀ w, invariant (step w) = invariant w
  /-- Finite registrar readout `rec : W → R` (named `readout` because `rec` is reserved). -/
  readout : W → R
  /-- Committed choice after registration (may depend on whole state beyond the record). -/
  commit : W → C

namespace AgencyInterface

variable {W I R C : Type*} [Fintype R]

/-- `n`-fold application of the reversible step. -/
def stepIterate (A : AgencyInterface W I R C) : ℕ → W → W
  | 0, w => w
  | n + 1, w => stepIterate A n (A.step w)

/-- One step forward from `w₀` reaches `w`. -/
def ReachesForward (A : AgencyInterface W I R C) (w₀ w : W) : Prop :=
  ∃ n : ℕ, stepIterate A n w₀ = w

/-- One step backward from `w₀` reaches `w` (same permutation, reversed time). -/
def ReachesBackward (A : AgencyInterface W I R C) (w₀ w : W) : Prop :=
  ∃ n : ℕ, stepIterate A n w = w₀

/-- Bidirectional reachability along the reversible whole. -/
def Reaches (A : AgencyInterface W I R C) (w₀ w : W) : Prop :=
  ReachesForward A w₀ w ∨ ReachesBackward A w₀ w

lemma invariant_preserved_iterate (A : AgencyInterface W I R C) (n : ℕ) (w : W) :
    A.invariant (stepIterate A n w) = A.invariant w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    dsimp [stepIterate]
    exact (ih (A.step w)).trans (A.invariant_step w)

/-- **Invariant containment (one direction).** Every state reachable from `w₀` carries the same
invariant value as `w₀`. Transitivity of connectivity across invariant level sets is not claimed. -/
theorem choice_free_within_invariants (A : AgencyInterface W I R C) (w₀ w : W)
    (h : Reaches A w₀ w) : A.invariant w = A.invariant w₀ := by
  rcases h with h | h
  · obtain ⟨n, hn⟩ := h
    rw [← hn, invariant_preserved_iterate A n w₀]
  · obtain ⟨n, hn⟩ := h
    rw [← invariant_preserved_iterate A n w, hn]

theorem reaches_subset_invariant_fiber (A : AgencyInterface W I R C) (w₀ : W) :
    {w | Reaches A w₀ w} ⊆ A.invariant ⁻¹' {A.invariant w₀} :=
  fun w hw => Set.mem_preimage.mpr (choice_free_within_invariants A w₀ w hw)

end AgencyInterface

/-! ## Record vs commit (thermal overflow, reuse `Premises.FW`) -/

/-- Thermal overflow data matching `Premises.FW` and `Premises.H2'`. -/
structure ThermalOverflow (Past K B : Type*) (T : ℕ)
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype B] [Nonempty B] [DecidableEq B] where
  bath : ThermalBath
  past : Past
  capacity : 1 < Fintype.card B
  overflow : Fintype.card B < Fintype.card K ^ T

/-- **Equal record, distinct commit.** Some pair of minimum-heat continuations share the
registered past but disagree on which histories merge (`Premises.FW.not_which`). -/
theorem exists_equal_record_distinct_commit
    {Past K B : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype B] [Nonempty B] [DecidableEq B] {T : ℕ}
    (ctx : ThermalOverflow Past K B T) :
    ∃ a b : Choice Past K B T,
      a.past = ctx.past ∧ b.past = ctx.past ∧
        ∃ x y, a.next x = a.next y ∧ b.next x ≠ b.next y := by
  obtain ⟨a, b, ha, hb, _, _, _, _, _, x, y, hxy, hne⟩ :=
    not_which ctx.past ctx.bath ctx.capacity ctx.overflow
  exact ⟨a, b, ha, hb, ⟨x, y, hxy, hne⟩⟩

/-- **Choice is not a function of the record** at thermal overflow. Reuses
`Premises.FW.no_selection_from_record`. -/
theorem choice_not_function_of_record
    {Past K B : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype B] [Nonempty B] [DecidableEq B] {T : ℕ}
    (ctx : ThermalOverflow Past K B T) :
    ¬ ∃ merge : Past → History K T → History K T → Prop,
      ∀ (choice : Choice Past K B T) (run : EncodingProcess ctx.bath choice.next),
        IsMinimum run → ∀ x y, merge choice.past x y ↔ choice.next x = choice.next y :=
  no_selection_from_record ctx.past ctx.bath ctx.capacity ctx.overflow

/-- If two whole states share the same finite readout but commit differently, no function of the
readout alone predicts the commit. -/
theorem agency_commit_not_function_of_readout
    {Past K B : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype B] [Nonempty B] [DecidableEq B] {T : ℕ}
    {W I : Type*} [Fintype Past]
    (A : AgencyInterface W I Past (History K T → B))
    (ctx : ThermalOverflow Past K B T)
    (hreadout : ∀ w, A.readout w = ctx.past)
    {w₁ w₂ : W} (hsame : A.readout w₁ = A.readout w₂) (hdiff : A.commit w₁ ≠ A.commit w₂) :
    ¬ ∃ f : Past → (History K T → B), ∀ w, A.commit w = f (A.readout w) := by
  rintro ⟨f, hf⟩
  have heq : f (A.readout w₁) = f (A.readout w₂) := by rw [hsame]
  have : A.commit w₁ = A.commit w₂ := by simpa [hf] using heq
  exact hdiff this

/-! ## Landauer cost of committing a distinction -/

theorem log_two_le_shannonEntropy_uniform_of_card_ge_two {R : Type*} [Fintype R]
    [DecidableEq R] [Nonempty R] (hcard : 2 ≤ Fintype.card R) :
    Real.log 2 ≤ shannonEntropy (ProbDist.uniform (Ω := R)) := by
  rw [shannonEntropy_uniform]
  exact Real.log_le_log (by norm_num) (Nat.cast_le.mpr hcard)

/-- **Commit heat.** Erasing a uniform distribution on at least two record outcomes to a definite
commitment costs at least `k_B T ln 2`. -/
theorem commit_costs_landauer {R : Type*} [Fintype R] [DecidableEq R] [Nonempty R]
    (bath : ThermalBath) (r₀ : R) (hcard : 2 ≤ Fintype.card R)
    (proc : ThermodynamicProcess (Ω := R) bath)
    (hinit : proc.initial = ProbDist.uniform)
    (hfinal : proc.final = ProbDist.pointMass r₀) :
    bath.kT * Real.log 2 ≤ proc.heat := by
  have hS := log_two_le_shannonEntropy_uniform_of_card_ge_two (R := R) hcard
  have hheat := erasure_to_pointMass_heat_ge proc r₀ hfinal
  rw [hinit] at hheat
  exact le_trans (mul_le_mul_of_nonneg_left hS bath.kT_pos.le) hheat

/-! ## Finite registrar recurrence vs infinite non-return (`PrimeBathArrow`) -/

/-- Every finite prime cut returns arbitrarily late. -/
theorem finite_registrar_recurs (s : Finset Nat.Primes) (c : Nat.Primes → ℂ)
    {ε : ℝ} (hε : 0 < ε) (T₀ : ℝ) :
    ∃ t > T₀,
      ‖finiteCutAmp s c t - finiteCutAmp s c 0‖ < ε ∧
        |‖finiteCutAmp s c t‖ ^ 2 - ‖finiteCutAmp s c 0‖ ^ 2| < ε :=
  finiteCutAmp_recurrence s c hε T₀

/-- Equal-weight cuts over all primes at most `P` do not return exactly to unity except at `t = 0`
once `π(P) ≥ 2`. -/
theorem infinite_cut_no_exact_return {P : ℕ} (hP : 2 ≤ Nat.primeCounting P) {t : ℝ}
    (ht : t ≠ 0) : equalCutAmp P t ≠ 1 :=
  fun h => ht (Iff.mp (equalCutAmp_eq_one_iff hP t) h)

theorem infinite_side_never_recurs (hP : 2 ≤ Nat.primeCounting 3) :
    (∀ (s : Finset Nat.Primes) (c : Nat.Primes → ℂ) (ε : ℝ) (hε : 0 < ε) (T₀ : ℝ),
      ∃ t > T₀,
        ‖finiteCutAmp s c t - finiteCutAmp s c 0‖ < ε) ∧
      (∀ t : ℝ, t ≠ 0 → equalCutAmp 3 t ≠ 1) := by
  refine ⟨?finite, ?infinite⟩
  · intro s c ε hε T₀
    obtain ⟨t, ht, hamp, _⟩ := finite_registrar_recurs s c (hε := hε) (T₀ := T₀)
    exact ⟨t, ht, hamp⟩
  · intro t ht
    exact infinite_cut_no_exact_return hP ht

/-! ## Packaging -/

/-- Reachable whole states share the invariant value of the start. -/
def AgencyInvariantBounded (W I R C : Type*) [Fintype R]
    (A : AgencyInterface W I R C) : Prop :=
  ∀ w₀ w : W, AgencyInterface.Reaches A w₀ w → A.invariant w = A.invariant w₀

theorem agency_invariant_bounded {W I R C : Type*} [Fintype R]
    (A : AgencyInterface W I R C) : AgencyInvariantBounded W I R C A :=
  fun w₀ w h => AgencyInterface.choice_free_within_invariants A w₀ w h

/-- Packaged clauses 2–5 for one `AgencyInterface` at thermal/Landauer/prime-bath parameters. -/
structure AgencyAtInterfacePack (Past K B : Type*) (T : ℕ)
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype B] [Nonempty B] [DecidableEq B]
    (W I R C : Type*) [Fintype R] [DecidableEq R] [Nonempty R]
    (A : AgencyInterface W I R C) (ctx : ThermalOverflow Past K B T)
    (bath : ThermalBath) (r₀ : R) (hcard : 2 ≤ Fintype.card R)
    (proc : ThermodynamicProcess (Ω := R) bath)
    (hinit : proc.initial = ProbDist.uniform)
    (hfinal : proc.final = ProbDist.pointMass r₀)
    (hPrime : 2 ≤ Nat.primeCounting 3) where
  /-- Clause 2: reachability stays inside an invariant fibre. -/
  inv_bounded : AgencyInvariantBounded W I R C A
  /-- Clause 3: commit/merge not determined by the registered record alone. -/
  not_fun :
    ¬ ∃ merge : Past → History K T → History K T → Prop,
      ∀ (choice : Choice Past K B T) (run : EncodingProcess ctx.bath choice.next),
        IsMinimum run → ∀ x y, merge choice.past x y ↔ choice.next x = choice.next y
  /-- Clause 4: Landauer floor for committing among ≥ two outcomes. -/
  landauer : bath.kT * Real.log 2 ≤ proc.heat
  /-- Clause 5a: finite prime cuts recur (`PrimeBathArrow`). -/
  finite_recurs :
    ∀ (s : Finset Nat.Primes) (c : Nat.Primes → ℂ) (ε : ℝ) (hε : 0 < ε) (T₀ : ℝ),
      ∃ t > T₀, ‖finiteCutAmp s c t - finiteCutAmp s c 0‖ < ε
  /-- Clause 5b: infinite equal cut has no exact return at `t ≠ 0`. -/
  infinite_no_return : ∀ t : ℝ, t ≠ 0 → equalCutAmp 3 t ≠ 1

/-- **`agency_at_the_interface`:** constructs an `AgencyAtInterfacePack` for any instance. -/
theorem agency_at_the_interface (Past K B : Type*) (T : ℕ)
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype B] [Nonempty B] [DecidableEq B]
    (W I R C : Type*) [Fintype R] [DecidableEq R] [Nonempty R]
    (A : AgencyInterface W I R C) (ctx : ThermalOverflow Past K B T)
    (bath : ThermalBath) (r₀ : R) (hcard : 2 ≤ Fintype.card R)
    (proc : ThermodynamicProcess (Ω := R) bath)
    (hinit : proc.initial = ProbDist.uniform)
    (hfinal : proc.final = ProbDist.pointMass r₀)
    (hPrime : 2 ≤ Nat.primeCounting 3) :
    AgencyAtInterfacePack Past K B T W I R C A ctx bath r₀ hcard proc hinit hfinal hPrime :=
  { inv_bounded := agency_invariant_bounded A
    not_fun := choice_not_function_of_record ctx
    landauer := commit_costs_landauer bath r₀ hcard proc hinit hfinal
    finite_recurs := fun s c ε hε T₀ => by
      obtain ⟨t, ht, hamp, _⟩ := finite_registrar_recurs s c (hε := hε) (T₀ := T₀)
      exact ⟨t, ht, hamp⟩
    infinite_no_return := fun t ht => infinite_cut_no_exact_return hPrime ht }

/-! ## Non-vacuity witness -/

/-- Two-state reversible whole, trivial invariant and record, distinguishable commits. -/
def boolAgencyWitness : AgencyInterface Bool Unit Unit Bool where
  step := Equiv.swap false true
  invariant := fun _ => ()
  invariant_step := by intro b; cases b <;> rfl
  readout := fun _ => ()
  commit := id

theorem boolAgencyWitness_nontrivial :
    boolAgencyWitness.commit false ≠ boolAgencyWitness.commit true := by
  decide

/-- Thermal overflow at `K = Fin 2`, `B = Fin 2`, `T = 2`. -/
noncomputable def thermalOverflowWitness : ThermalOverflow Unit (Fin 2) (Fin 2) 2 where
  bath := { k := 1, T := 1, hk := one_pos, hT := one_pos }
  past := ()
  capacity := by decide
  overflow := by decide

theorem primeCounting_three_ge_two : 2 ≤ Nat.primeCounting 3 := by decide

/-- Non-vacuity: some interface carries equal readouts and unequal commits. -/
theorem agencyWitness :
    ∃ A : AgencyInterface Bool Unit Unit Bool,
      ∃ w₁ w₂, A.readout w₁ = A.readout w₂ ∧ A.commit w₁ ≠ A.commit w₂ :=
  ⟨boolAgencyWitness, false, true, rfl, boolAgencyWitness_nontrivial⟩

end Unification.AgencyClause

#print axioms Unification.AgencyClause.AgencyInterface.choice_free_within_invariants
#print axioms Unification.AgencyClause.choice_not_function_of_record
#print axioms Unification.AgencyClause.commit_costs_landauer
#print axioms Unification.AgencyClause.agency_at_the_interface