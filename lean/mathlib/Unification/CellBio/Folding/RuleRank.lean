import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.CategoryTheory.Category.Preorder

/-!
# What a fold costs: the rank of its rules, not the number of its contacts

The degrees of freedom of a chain are its modes of oscillation, one coordinate
each, and a state of motion is the vector of their frequencies. A contact is a
**rule**: a relation among those modes, written as its vector of coefficients,
that the motion obeys once the contact is made. Making the contact is the
registration that imposes the rule, and it collapses the set of motions left.

The dynamics is what makes the rule a rule. A mode's phase runs as `ω t`, so a
relation holds along the whole history exactly when the frequency vector obeys it
(`flow_obeys_iff`): a rule is a resonance among modes, not a condition at an
instant. Folding is the accumulation of resonances -- each one locking modes
together and removing a dimension of the motion.

The whole content of this file is one consequence of that reading. Adding a rule
already implied by the rules in force changes nothing -- not the admissible set,
not the count -- so the price of a fold is the **rank** of its rule set, not the
number of its contacts, and it does not depend on the order the contacts are
made in.

* `cost` is the rank of the span of the rules; `freedom` is the dimension of the
  admissible set; `cost_add_freedom` says the two add to the number of modes.
* `admissible_insert_of_mem`, `cost_insert_of_mem`: an implied rule is free.
* `cost_insert_of_notMem`, `admissible_insert_lt`: an independent rule removes
  exactly one dimension, and strictly shrinks the admissible set.
* `ticks_add_cost`, `ticks_eq_cost`: walking a list of contacts and counting the
  steps that collapse something gives the rank of the whole set, whatever the
  order. The count is a function of the set, not of the path.
* `flow_obeys_iff`, `flow_admissible_iff`: a rule holds for the whole history of
  a motion exactly when its frequency vector is admissible. Rules constrain the
  spectrum, not a single configuration.
* `loop_free_contact`: if the rules around a cycle sum to zero then one of them
  is implied by the others, so closing a loop of `k` contacts costs `k - 1`.
* `priceFunctor`: folds ordered by what they force are a category, and the price
  is a functor out of it. `price_sup_of_disjoint` and `price_sup_add_price_inf`
  are what that functor does to joins: independent folds' prices add, and in
  general the price is a valuation, so rules shared by two folds are paid once.

**READING.** Counting independent constraints against degrees of freedom is
what rigidity theory already does for proteins (Maxwell counting, rigidity
percolation, the pebble game), where a contact beyond the rank is called
redundant. What is added here is the price: a redundant constraint is not merely
redundant, it registers nothing, and the registered total is path-independent.
Whether the two counts agree on real structures is to be checked, not assumed.

**READING.** This is `RegistrationCore.tick_iff_collapse` for contacts: a step
advances a count exactly when it is not injective, and `cost_insert_of_mem` is
the case where nothing collapses. Rules as integer relations among phases, and a
rule as the thing that removes one dimension, are the substrate picture in
`docs/ONTOLOGY.md` ("The folds") and `Unification.OscillatorLogic`; this file is
that picture for a chain, where the modes are its rotatable bonds.

**Not claimed.** That a particular contact is linear in particular coordinates:
the rules here are given, not derived from a force field. Nor that real contacts
in a real protein are rationally dependent -- that is a measurement, and the
point of stating the law is that the measurement is now worth making. What is
claimed is that *whatever* the dependencies are, they and not the contact count
set the price.
-/

noncomputable section
namespace Unification.CellBio.Folding

open Module Submodule

variable {m : ℕ}

/-- The modes of oscillation of a chain, one coordinate each. A point is a vector
of frequencies, or of the phases they have run to. -/
abbrev Modes (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- A rule is a linear relation among the modes, given by its coefficients.
A vector `φ` of frequencies, or of phases, obeys it when `⟪r, φ⟫ = 0`. -/
abbrev Rule (m : ℕ) := Modes m

/-- Everything a set of rules forces, closed under combination. -/
def ruleSpan (R : Set (Rule m)) : Submodule ℝ (Modes m) := span ℝ R

/-- The registered cost of a set of rules: how many dimensions it removes. -/
def cost (R : Set (Rule m)) : ℕ := finrank ℝ (ruleSpan R)

/-- The configurations that obey every rule in `R`. -/
def admissible (R : Set (Rule m)) : Submodule ℝ (Modes m) := (ruleSpan R)ᗮ

/-- How many dimensions the admissible set still has. -/
def freedom (R : Set (Rule m)) : ℕ := finrank ℝ (admissible R)

theorem mem_admissible_iff {R : Set (Rule m)} {φ : Modes m} :
    φ ∈ admissible R ↔ ∀ r ∈ R, inner ℝ r φ = 0 := by
  constructor
  · intro hφ r hr
    exact hφ r (subset_span hr)
  · intro h r hr
    induction hr using span_induction with
    | mem x hx => exact h x hx
    | zero => simp
    | add x y _ _ hx hy => simp [inner_add_left, hx, hy]
    | smul a x _ hx => simp [inner_smul_left, hx]

/-- What a fold has spent and what it has left add to the whole. -/
theorem cost_add_freedom (R : Set (Rule m)) : cost R + freedom R = m := by
  have h := (ruleSpan R).finrank_add_finrank_orthogonal (𝕜 := ℝ)
  rw [finrank_euclideanSpace_fin] at h
  exact h

theorem ruleSpan_mono {R S : Set (Rule m)} (h : R ⊆ S) : ruleSpan R ≤ ruleSpan S :=
  span_mono h

theorem cost_mono {R S : Set (Rule m)} (h : R ⊆ S) : cost R ≤ cost S :=
  Submodule.finrank_mono (ruleSpan_mono h)

theorem admissible_antitone {R S : Set (Rule m)} (h : R ⊆ S) :
    admissible S ≤ admissible R :=
  Submodule.orthogonal_le (ruleSpan_mono h)

theorem ruleSpan_insert (r : Rule m) (R : Set (Rule m)) :
    ruleSpan (insert r R) = span ℝ {r} ⊔ ruleSpan R := by
  simp [ruleSpan, span_insert]

/-- A rule the others already force removes nothing. -/
theorem ruleSpan_insert_of_mem {r : Rule m} {R : Set (Rule m)} (h : r ∈ ruleSpan R) :
    ruleSpan (insert r R) = ruleSpan R := by
  rw [ruleSpan_insert]
  exact sup_eq_right.2 ((span_singleton_le_iff_mem _ _).2 h)

/-- An implied contact leaves the admissible set exactly where it was. -/
theorem admissible_insert_of_mem {r : Rule m} {R : Set (Rule m)} (h : r ∈ ruleSpan R) :
    admissible (insert r R) = admissible R := by
  unfold admissible
  rw [ruleSpan_insert_of_mem h]

/-- An implied contact costs no registration. -/
theorem cost_insert_of_mem {r : Rule m} {R : Set (Rule m)} (h : r ∈ ruleSpan R) :
    cost (insert r R) = cost R := by
  unfold cost
  rw [ruleSpan_insert_of_mem h]

/-- An independent contact removes exactly one dimension. -/
theorem cost_insert_of_notMem {r : Rule m} {R : Set (Rule m)} (h : r ∉ ruleSpan R) :
    cost (insert r R) = cost R + 1 := by
  rw [cost, ruleSpan_insert, sup_comm, cost]
  exact finrank_sup_span_singleton h

/-- An independent contact strictly shrinks the admissible set: it collapses. -/
theorem admissible_insert_lt {r : Rule m} {R : Set (Rule m)} (h : r ∉ ruleSpan R) :
    admissible (insert r R) < admissible R := by
  refine lt_of_le_of_ne (admissible_antitone (Set.subset_insert _ _)) fun hEq => ?_
  have h1 := cost_add_freedom (insert r R)
  have h2 := cost_add_freedom R
  rw [cost_insert_of_notMem h, freedom, hEq, ← freedom] at h1
  omega

open Classical in
/-- Walking a list of contacts in order, counting the steps that collapse something. -/
def ticks (R : Set (Rule m)) : List (Rule m) → ℕ
  | [] => 0
  | r :: l => (if r ∈ ruleSpan R then 0 else 1) + ticks (insert r R) l

/-- The registrations spent walking `l` from `R` carry the cost from `cost R` up to
the cost of everything, in whatever order `l` presents the contacts. -/
theorem ticks_add_cost (R : Set (Rule m)) (l : List (Rule m)) :
    ticks R l + cost R = cost (R ∪ {x | x ∈ l}) := by
  induction l generalizing R with
  | nil => simp [ticks]
  | cons r l ih =>
    have hset : insert r R ∪ {x | x ∈ l} = R ∪ {x | x ∈ r :: l} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq,
        List.mem_cons]; tauto
    rw [ticks, ← hset, ← ih (insert r R)]
    split_ifs with h
    · rw [cost_insert_of_mem h]; ring
    · rw [cost_insert_of_notMem h]; ring

@[simp] theorem cost_empty : cost (∅ : Set (Rule m)) = 0 := by
  unfold cost ruleSpan
  rw [Submodule.span_empty, finrank_bot]

/-- **The price of a fold is a function of its contacts, not of its path.** However
the contacts are ordered, the number of steps that collapse anything is the rank of
the set. -/
theorem ticks_eq_cost (l : List (Rule m)) : ticks (∅ : Set (Rule m)) l = cost {x | x ∈ l} := by
  have := ticks_add_cost (∅ : Set (Rule m)) l
  simpa using this

theorem cost_range_le {k : ℕ} (r : Fin k → Rule m) : cost (Set.range r) ≤ k := by
  classical
  have h := finrank_span_le_card (R := ℝ) (Set.range r)
  have hcard : (Set.range r).toFinset.card ≤ k := by
    rw [Set.toFinset_range]
    exact le_trans (Finset.card_image_le) (by simp)
  exact le_trans h hcard

/-- A cycle of contacts: `Set.range r` is the last one together with the rest. -/
theorem range_eq_insert_last {k : ℕ} (r : Fin (k + 1) → Rule m) :
    Set.range r = insert (r (Fin.last k)) (Set.range fun i : Fin k => r i.castSucc) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.lastCases ?_ ?_ i
    · exact Set.mem_insert _ _
    · intro j; exact Set.mem_insert_of_mem _ ⟨j, rfl⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨Fin.last k, rfl⟩
    · exact ⟨j.castSucc, rfl⟩

/-- **A loop's last contact is free.** If the rules around a cycle sum to zero, the
last of them is already forced by the others. -/
theorem loop_free_contact {k : ℕ} (r : Fin (k + 1) → Rule m) (hsum : ∑ i, r i = 0) :
    r (Fin.last k) ∈ ruleSpan (Set.range fun i : Fin k => r i.castSucc) := by
  have hlast : r (Fin.last k) = -∑ i : Fin k, r i.castSucc := by
    rw [Fin.sum_univ_castSucc] at hsum
    exact eq_neg_of_add_eq_zero_right hsum
  rw [hlast]
  refine neg_mem (sum_mem fun i _ => subset_span ⟨i, rfl⟩)

/-- Closing a loop of `k + 1` contacts costs at most `k` registrations: one contact
of every cycle is paid for by the others. -/
theorem cost_loop_le {k : ℕ} (r : Fin (k + 1) → Rule m) (hsum : ∑ i, r i = 0) :
    cost (Set.range r) ≤ k := by
  rw [range_eq_insert_last, cost_insert_of_mem (loop_free_contact r hsum)]
  exact cost_range_le _

section Flow

/-- The phases a motion of frequencies `ω` has run to at label `t`. -/
def flow (ω : Modes m) (t : ℝ) : Modes m := t • ω

/-- **A rule is a resonance.** It holds along the whole history of a motion
exactly when the frequency vector obeys it: a rule constrains the spectrum, not
one configuration. -/
theorem flow_obeys_iff (r : Rule m) (ω : Modes m) :
    (∀ t : ℝ, inner ℝ r (flow ω t) = 0) ↔ inner ℝ r ω = 0 := by
  constructor
  · intro h
    simpa [flow] using h 1
  · intro h t
    simp [flow, inner_smul_right, h]

/-- A motion stays admissible for its whole history exactly when its frequency
vector is admissible. Folding confines the spectrum to a smaller subspace at each
registration; `cost_add_freedom` counts what is left. -/
theorem flow_admissible_iff (R : Set (Rule m)) (ω : Modes m) :
    (∀ t : ℝ, flow ω t ∈ admissible R) ↔ ω ∈ admissible R := by
  simp only [mem_admissible_iff]
  constructor
  · intro h r hr
    exact (flow_obeys_iff r ω).1 (fun t => h t r hr)
  · intro h t r hr
    exact (flow_obeys_iff r ω).2 (h r hr) t

end Flow

section Category

open CategoryTheory

/-- A fold of a chain is what it has fixed: the subspace of rules in force. Folds
are ordered by that, and the order makes them a category with one arrow from a
fold to every fold that forces at least as much. -/
abbrev Fold (m : ℕ) := Submodule ℝ (Modes m)

theorem monotone_price : Monotone fun K : Fold m => finrank ℝ K :=
  fun _ _ h => Submodule.finrank_mono h

/-- **The price is a functor** on the folds of a chain: a fold that forces more
costs at least as much, and the price of a composite is the price of its parts
composed, because there is nothing else an arrow can be in a preorder. -/
def priceFunctor (m : ℕ) : Fold m ⥤ ℕ := (monotone_price (m := m)).functor

@[simp] theorem priceFunctor_obj (K : Fold m) : (priceFunctor m).obj K = finrank ℝ K := rfl

theorem cost_eq_price (R : Set (Rule m)) : cost R = (priceFunctor m).obj (ruleSpan R) := rfl

/-- Folds with no rule in common: their prices add. -/
theorem price_sup_of_disjoint {K L : Fold m} (h : Disjoint K L) :
    finrank ℝ ↥(K ⊔ L) = finrank ℝ ↥K + finrank ℝ ↥L := by
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq K L
  rw [h.eq_bot, finrank_bot, add_zero] at hmod
  exact hmod

/-- The price is a valuation: what two folds share is paid once, not twice. The
gap between `finrank K + finrank L` and the price of the two together is exactly
the rules they hold in common. -/
theorem price_sup_add_price_inf (K L : Fold m) :
    finrank ℝ ↥(K ⊔ L) + finrank ℝ ↥(K ⊓ L) = finrank ℝ ↥K + finrank ℝ ↥L :=
  Submodule.finrank_sup_add_finrank_inf_eq K L

end Category

end Unification.CellBio.Folding
