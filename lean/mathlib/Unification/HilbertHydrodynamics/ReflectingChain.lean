import Unification.HilbertHydrodynamics.ChainClock
import Unification.HilbertHydrodynamics.ChainTail

/-!
# Transport to large occupation labels in one fixed reversible system

Every fixed finite cut loses its energy at late times in either direction.
The ordinary squared norm of the chain tends to zero too. The logarithmic
energy of the chain and the clock energy are each conserved. Neither the
initial data nor the dynamics change with the observation horizon.
-/

noncomputable section
namespace HilbertSpine.Chain
open Scattering Observation Filter Topology Unification.Primes

def cut (K : ℕ) (P : Ports) :=
  ‖P.cavity‖ ^ 2 + ∑ j ∈ Finset.range K, (‖P.outgoing j‖ ^ 2 + ‖P.incoming j‖ ^ 2)

def population (P : Ports) :=
  ‖physical 0 P.cavity‖ ^ 2 +
    (∑' j, ‖physical (2*j+2) (P.incoming j)‖ ^ 2) +
    ∑' j, ‖physical (2*j+1) (P.outgoing j)‖ ^ 2

theorem physical_finite {f : ℕ → ℂ} (h : FiniteStream f) (k : ℕ → ℕ) :
    Summable (fun j => ‖physical (k j) (f j)‖ ^ 2) := by
  have bound (j : ℕ) : level 0 ≤ level (k j) := by
    rw [level_log, level_log, Nat.cast_zero, zero_add]
    exact Real.log_le_log (by norm_num) (le_add_of_nonneg_left (by positivity))
  have hs : Summable fun j => ‖f j‖ ^ 2 := h
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ (hs.mul_left (level 0)⁻¹)
  intro j
  rw [physical_sq]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (level_pos 0) (bound j)) (sq_nonneg _)

theorem cut_limit {P : ℕ → Ports} (h : Escapes P) (K : ℕ) :
    Tendsto (fun n => cut K (P n)) atTop (𝓝 0) := by
  have side : Tendsto (fun n => ∑ j ∈ Finset.range K,
      (‖(P n).outgoing j‖ ^ 2 + ‖(P n).incoming j‖ ^ 2)) atTop
      (𝓝 (∑ _j ∈ Finset.range K, ((0:ℝ)+0))) :=
    tendsto_finsetSum _ fun j _ => (outgoing_visits h.1 j).tendsto_atTop_zero.add
      (incoming_visits h.1 j).tendsto_atTop_zero
  simpa only [cut, add_zero, Finset.sum_const_zero] using h.2.add side

theorem level_weight (d : ℕ) : Tendsto (fun j : ℕ => (level (2*j+d))⁻¹) atTop (𝓝 0) := by
  have hl : Tendsto (fun j : ℕ => 2*j+d) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun j => by dsimp; omega) tendsto_id
  exact tendsto_inv_atTop_zero.comp (high_levels.comp hl)

theorem population_limit {P : ℕ → Ports}
    (ok : ∀ n, Admissible (P n) ∧ mass (P n) = mass (P 0)) (h : Escapes P) :
    Tendsto (fun n => population (P n)) atTop (𝓝 0) := by
  have pos (f : ℕ → ℂ) : 0 ≤ ∑' j, ‖f j‖ ^ 2 :=
    tsum_nonneg fun _ => sq_nonneg _
  have i (n : ℕ) : ∑' j, ‖(P n).incoming j‖ ^ 2 ≤ mass (P 0) := by
    rw [← (ok n).2, mass]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (le_add_of_nonneg_right (pos _))
  have o (n : ℕ) : ∑' j, ‖(P n).outgoing j‖ ^ 2 ≤ mass (P 0) := by
    rw [← (ok n).2, mass]
    exact le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (pos _))
  have hi := weighted_escape (f := fun n j => ‖(P n).incoming j‖ ^ 2)
    (fun _ _ => sq_nonneg _) (fun n => (ok n).1.1) i
    (fun j => (incoming_visits h.1 j).tendsto_atTop_zero)
    (fun _ => inv_nonneg.mpr (level_pos _).le) (level_weight 2)
  have ho := weighted_escape (f := fun n j => ‖(P n).outgoing j‖ ^ 2)
    (fun _ _ => sq_nonneg _) (fun n => (ok n).1.2) o
    (fun j => (outgoing_visits h.1 j).tendsto_atTop_zero)
    (fun _ => inv_nonneg.mpr (level_pos _).le) (level_weight 1)
  simpa only [population, physical_sq, mul_zero, add_zero] using
    ((h.2.const_mul (level 0)⁻¹).add hi).add ho

def Transport (R : ℕ → State) (E : ℝ) :=
  (∀ n, Cost (R n).1 E ∧ Admissible (R n).2 ∧ energy (R n).2 = energy (R 0).2) ∧
    FiniteVisits (fun n => (R n).2) ∧
    (∀ K, Tendsto (fun n => cut K (R n).2) atTop (𝓝 0)) ∧
    Tendsto (fun n => population (R n).2) atTop (𝓝 0)

theorem transport_of_escape {R : ℕ → State} {E : ℝ} (he : ∀ n, Cost (R n).1 E)
    (h : (∀ n, Admissible (R n).2 ∧ mass (R n).2 = mass (R 0).2) ∧
      Escapes (fun n => (R n).2)) : Transport R E :=
  ⟨fun n => ⟨he n, (h.1 n).1, by rw [energy_eq, energy_eq, (h.1 n).2]⟩,
    h.2.1, cut_limit h.2, population_limit h.1 h.2⟩

theorem both_directions {D : Medium} (hd : WeakReflection D) {s : State} {E : ℝ}
    (hc : HasSum (fun p => ‖s.1 p‖ ^ 2) 2) (he : Cost s.1 E) (hp : Admissible s.2) :
    Transport (ahead D s) E ∧ Transport (behind D s) E := by
  constructor
  · apply transport_of_escape (fun n => (clock_cost D he n).1)
    exact forward hd (P := fun n => (ahead D s n).2) (z := read two s.1)
      (ahead_step D s) hp (excitation two hc)
  · apply transport_of_escape (fun n => (clock_cost D he n).2)
    exact backward hd (P := fun n => (behind D s n).2) (z := previous s)
      (behind_step D s) hp (previous_driven hc)

theorem reflecting_chain {s : State} {E : ℝ}
    (hc : HasSum (fun p => ‖s.1 p‖ ^ 2) 2) (he : Cost s.1 E) (hp : Admissible s.2) :
    (∀ j, medium.h j ≠ 0) ∧ Transport (ahead medium s) E ∧ Transport (behind medium s) E :=
  ⟨all_reflect, both_directions weak hc he hp⟩

/-- The same initial state that exhibits a phase-sensitive echo also
exports unit chain energy out of every finite cut in both directions. -/
theorem loaded_transport :
    energy loaded = 1 ∧
    Transport (ahead medium (single, loaded)) (modeEnergy two * 2) ∧
    Transport (behind medium (single, loaded)) (modeEnergy two * 2) :=
  ⟨loaded_ok.2, both_directions weak (s := (single, loaded)) single_norm single_cost loaded_ok.1⟩

end HilbertSpine.Chain

#print axioms HilbertSpine.Chain.physical_finite
#print axioms HilbertSpine.Chain.cut_limit
#print axioms HilbertSpine.Chain.level_weight
#print axioms HilbertSpine.Chain.population_limit
#print axioms HilbertSpine.Chain.transport_of_escape
#print axioms HilbertSpine.Chain.both_directions
#print axioms HilbertSpine.Chain.reflecting_chain
#print axioms HilbertSpine.Chain.loaded_transport
