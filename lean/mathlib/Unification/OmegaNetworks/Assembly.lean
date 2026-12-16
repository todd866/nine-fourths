import Unification.OmegaNetworks.Compression
import Unification.OmegaNetworks.Descent
import Unification.OmegaNetworks.Exponent
import Unification.OmegaNetworks.Sorting

/-!
# Reducing the prime-field lower bound to four network estimates

One trivalent size predicate witnesses the seed estimate over every field.
Resistance and compilation imply joint hardness. Routing and arity reduction
under a strict circuit saving give compression under a strict separated-rank
saving. The four inputs are hypotheses of the reduction.
-/

namespace Unification.OmegaNetworks

open OmegaLowerInternal OmegaUpper

variable {F : Type} [Field F]

/-- The two diagonal estimates imply the required lower bound for joint
networks, including networks with connections between lists. -/
theorem hard_of_resistance_and_compilation
    (resist : Diagonal.Resists F (Processor.Cheap F 50000 2))
    (compile : ¬Tagged.Hard F → BatchDescent.Compilation F) :
    Lists.Hard (Realizes F) :=
  Tagged.manyList_of_tag (Diagonal.hard_of_resists resist (BatchDescent.descent compile))

/-- Routing supplies short tagged verifiers for the lookup construction.
A uniform arity step then suffices for list compression. -/
theorem compress_of_protocol_and_stage (route : Radix.Protocol F)
    (stage : Shaving.UniformStage F) : Lists.Compress (Realizes F) := by
  obtain ⟨q, hq, hq', tag⟩ := Radix.short_of_wide (Radix.wide_of_protocol route)
  exact (compresses_of_stages hq hq' (Lookup.sorting_of_tag hq.le tag) stage.reduction).lists

/-- The remaining statements for a fixed field. The two upper estimates
are needed only in the presence of a strict saving. -/
structure NetworkBounds (F : Type) [Field F] : Prop where
  resist : Diagonal.Resists F (Processor.Cheap F 50000 2)
  compile : ¬Tagged.Hard F → BatchDescent.Compilation F
  route : Circuit.omega F < 9 / 4 → Radix.Protocol F
  stage : Circuit.omega F < 9 / 4 → Shaving.UniformStage F

/-- All three estimates use the same exact network and size convention. -/
theorem NetworkBounds.estimates (h : NetworkBounds F) :
    Lists.Seed (Realizes F) ∧ Lists.Hard (Realizes F) ∧
      (separatedOmega F < 9 / 4 → Lists.Compress (Realizes F)) := by
  refine ⟨seed F, hard_of_resistance_and_compilation h.resist h.compile, fun saving => ?_⟩
  rw [← Circuit.omega_eq_separatedOmega] at saving
  exact compress_of_protocol_and_stage (h.route saving) (h.stage saving)

/-- Joint list distinctness over the prime field, extended by the empty
predicate at nonprime indices. -/
def P (p : ℕ) : ℕ → ℕ → ℕ → Prop :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    Realizes (ZMod p)
  else fun _ _ _ => False

theorem P_prime (p : ℕ) [hp : Fact p.Prime] : P p = Realizes (ZMod p) := by
  unfold P
  rw [dite_eq_left hp.out]

/-- The prime-field predicate satisfies the seed bound without any of
the four remaining estimates. -/
theorem prime_seed (p : ℕ) (hp : p.Prime) : Lists.Seed (P p) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [P_prime]
  exact seed (ZMod p)

/-- The four estimates on an unbounded set of prime fields suffice for
the prime-field lower bound. -/
theorem primeFieldLower_of_network_bounds
    (bounds : ∀ N : ℕ, ∃ p : ℕ, ∃ _ : Fact p.Prime, N < p ∧ NetworkBounds (ZMod p)) :
    PrimeFieldLower := by
  apply primeFieldLower_of_list_estimates P
  intro N
  obtain ⟨p, hp, hN, h⟩ := bounds N
  exact ⟨p, hp.out, hN, by rw [P_prime]; exact h.estimates⟩

end Unification.OmegaNetworks
