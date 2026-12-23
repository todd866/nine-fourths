import Unification.CellBio.Folding.Budget
import Unification.CellBio.Folding.ManyFolds
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finiteness

/-!
# What it costs to load patterns

Premises 40 and 41 (docs/ONTOLOGY.md): load enough patterns in reversible space and the
solution presents itself; and an exponent is a cost in energy and modes, not in time.

A whole holds `n` modes ready, each with `q` values. They carry `q ^ n` patterns. What does
that cost, what does an answer cost, what does it cost someone else to read it, and what
does it cost to go on?

* `load`, `load_exact`: **getting `n` modes ready costs `n k_B T log q`, which is `k_B T`
  times the logarithm of the number of patterns.** No less, and that much can be enough.
* `recorded_search`: writing the patterns out one after another costs that same amount
  for each of the `q ^ n`. So the price of holding them is the logarithm of the price of
  listing them, up to a factor.
* `answer`: writing an answer of `k` folds costs `k k_B T log q`, however many
  patterns were loaded. `still_loaded`: and it leaves at least `q ^ n / q ^ k` of them. So a
  whole that writes little keeps nearly all it holds.
* `read_share`: a reader with `k` probes settles at most `q ^ k` of the `q ^ n` folds. **To
  read the whole takes as many registrations as were loaded, and a reader who stops one
  short has at most one fold in `q`.**
* `rounds`: if `r` of its modes are read in each round and have to be made ready again, an
  energy `E` lasts at most `E / (r k_B T log q)` rounds.

**Reading.** Intelligence is patterns held unread (premise 40). Holding them is cheap: twice
the patterns is one more bit. Writing is what is paid for, and an answer is small. What
wears a whole down is being read by what is around it, and `rounds` is how long it can
afford that. The rounds are counted by the reader. That is the clock outside, and its ticks
are its readings.

**Taken, not derived.** The heat law, and that a mode is got ready by clearing it from every
value equally likely. `load_exact` is the ideal case that the law allows.

**Not here.** That the answer presents itself: `OneMove.one_move` says it is one motion
away, and that the whole makes the motion is premise 27. What sets how often a
mode is read: `Read`. How many modes a real protein or brain holds.
-/

namespace Unification.CellBio.Folding.Load

open Unification.Landauer ManyFolds

variable {q : ℕ} [Fact q.Prime] {bath : ThermalBath}

theorem log_patterns (n : ℕ) :
    Real.log (Fintype.card (Fin n → ZMod q)) = n * Real.log q := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Real.log_pow]

/-- **What it costs to load `n` modes**, at the least. -/
theorem load {n : ℕ} (ready : RegistrationCycle bath (ProbDist.uniform (Ω := Fin n → ZMod q))) :
    n * (bath.kT * Real.log q) ≤ ready.totalHeat := by
  have h := LastingFold.clearing_heat ready
  rw [log_patterns] at h
  linarith

/-- **And that much can be enough.** -/
theorem load_exact (bath : ThermalBath) (n : ℕ) :
    ∃ ready : RegistrationCycle bath (ProbDist.uniform (Ω := Fin n → ZMod q)),
      ready.totalHeat = n * (bath.kT * Real.log q) := by
  let p : ProbDist (Fin n → ZMod q) := ProbDist.uniform
  have hT : bath.T ≠ 0 := bath.hT.ne'
  refine ⟨{ blank := 0
            write := ⟨p.prod (ProbDist.pointMass 0), ProbDist.copyDist p, 0, ?_⟩
            write_init := rfl
            write_final := rfl
            reset := ⟨p, ProbDist.pointMass 0, n * (bath.kT * Real.log q), ?_⟩
            reset_init := rfl
            reset_final := rfl }, by simp [RegistrationCycle.totalHeat]⟩
  · simp [gibbsEntropy, ThermalBath.entropyChange, shannonEntropy_prod_pointMass,
      shannonEntropy_copyDist]
  · have hp : shannonEntropy p = n * Real.log q := by
      rw [← log_patterns]; exact shannonEntropy_uniform
    simp only [gibbsEntropy, ThermalBath.entropyChange, ThermalBath.kT,
      shannonEntropy_pointMass, hp]
    field_simp
    simp

/-- **Listing the patterns** costs the same again for every one of them. -/
theorem recorded_search {n : ℕ}
    (write : Fin (q ^ n) → RegistrationCycle bath (ProbDist.uniform (Ω := Fin n → ZMod q)))
    {E : ℝ} (hE : ∑ i, (write i).totalHeat ≤ E) :
    (q : ℝ) ^ n * (n * (bath.kT * Real.log q)) ≤ E := by
  have h := Budget.tries write hE
  rw [log_patterns] at h
  push_cast at h
  linarith

/-- **The answer leaves the rest.** After `l` folds are written at least `q ^ n / q ^ l` of the
patterns are still held. -/
theorem still_loaded {ι : Type*} {n : ℕ} (f : ι → (Fin n → ZMod q) →+ ZMod q) (l : List ι) :
    q ^ n ≤ Nat.card (left f l) * q ^ l.length := by
  have h := (left f l).card_mul_index
  rw [outcomes, Nat.card_zmod, Nat.card_fun, Nat.card_zmod, Nat.card_fin] at h
  have ho : ∀ l : List ι, openSteps f l ≤ l.length := fun l => by
    induction l with
    | nil => simp [openSteps]
    | cons i l ih => rw [openSteps, List.length_cons]; split_ifs <;> omega
  rw [← h]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Fact.out : q.Prime).pos (ho l))

/-- **What a reader gets.** Of the `q ^ n` folds of the whole, `k` probes settle at most
`q ^ k`. -/
theorem read_share {n k : ℕ} (f : Fin k → Module.Dual (ZMod q) (Fin n → ZMod q)) :
    Nat.card {b : Module.Dual (ZMod q) (Fin n → ZMod q) //
      ∀ w, (∀ i, f i w = 0) → b w = 0} ≤ q ^ k ∧
    Nat.card (Module.Dual (ZMod q) (Fin n → ZMod q)) = q ^ n := by
  have hc : ∀ (V : Type) [AddCommGroup V] [Module (ZMod q) V] [Module.Finite (ZMod q) V],
      Nat.card V = q ^ Module.finrank (ZMod q) V := fun V _ _ _ => by
    rw [Module.natCard_eq_pow_finrank (K := ZMod q), Nat.card_zmod]
  have : Finite (Module.Dual (ZMod q) (Fin n → ZMod q)) := Module.finite_of_finite (ZMod q)
  constructor
  · have hs : {b : Module.Dual (ZMod q) (Fin n → ZMod q) | ∀ w, (∀ i, f i w = 0) → b w = 0}
        ⊆ (Submodule.span (ZMod q) (Set.range f) : Set _) := fun b hb =>
      mem_span_of_iInf_ker_le_ker fun w hw => by
        simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hw ⊢
        exact hb w hw
    refine (Nat.card_mono (Set.toFinite _) hs).trans ?_
    change Nat.card (Submodule.span (ZMod q) (Set.range f)) ≤ _
    rw [hc]
    refine Nat.pow_le_pow_right (Fact.out : q.Prime).pos ?_
    exact (finrank_range_le_card (R := ZMod q) f).trans_eq (Fintype.card_fin k)
  · rw [hc, Subspace.dual_finrank_eq]; simp

/-- **How long it can go on being read.** -/
theorem rounds {r R : ℕ}
    (again : Fin R → RegistrationCycle bath (ProbDist.uniform (Ω := Fin r → ZMod q)))
    {E : ℝ} (hE : ∑ i, (again i).totalHeat ≤ E) : R * (r * (bath.kT * Real.log q)) ≤ E := by
  have h := Budget.tries again hE
  rw [log_patterns] at h
  linarith

#print axioms load
#print axioms load_exact
#print axioms recorded_search
#print axioms still_loaded
#print axioms read_share
#print axioms rounds

end Unification.CellBio.Folding.Load
