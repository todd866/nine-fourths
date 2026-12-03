import Unification.SteadyRegistrar
import Whole.ZeitlinHardness
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Premise P for restoring machines

P1 is a definition: registered time counts completed writes, as in
`Metatime.RegisteredClock.count`. In this finite model each completed restoring
step is one write.

Reversible (carry-forward) computation is exempt from the erasure charge,
consistent with Bennett (1982, Int. J. Theor. Phys. 21:905). It pays instead by
not keeping a stable record in the sense of restoration: injectivity preserves
the distinction between a perturbed input and the original input.

Theorem 4 (`premiseP_for_restoring_machines`) replaces P for restoring (clocked)
machines. The logarithmic bound uses the uniform ensemble on a largest
occurring tolerance class at each write. Cardinality alone gives a worst-case
logical loss, and the heat theorem concerns writes with that input ensemble.
-/

namespace Unification.Restoring

open Landauer Registration
open scoped BigOperators

/-- A tolerance partition with a chosen representative belonging to each class. -/
structure TolerancePartition (S C : Type*) where
  classOf : S → C
  representative : C → S
  classOf_representative : ∀ c, classOf (representative c) = c

variable {S C : Type*}

/-- A restoring step sends every state to the representative of its own class. -/
def IsRestoring (P : TolerancePartition S C) (step : S → S) : Prop :=
  ∀ s, step s = P.representative (P.classOf s)

/-- A carry-forward step preserves distinguishing information about its input. -/
def IsCarryForward (step : S → S) : Prop := Function.Injective step

/-- The possible inputs to a step that lie in class `c`. -/
def occurringClass [DecidableEq C] (P : TolerancePartition S C)
    (occurring : Finset S) (c : C) : Finset S :=
  occurring.filter fun s => P.classOf s = c

/-- Largest number of possible inputs in one class. Restoration is nontrivial
when this number is at least two. -/
def multiplicity [DecidableEq C] (P : TolerancePartition S C) (occurring : Finset S) : ℕ :=
  occurring.sup fun s => (occurringClass P occurring (P.classOf s)).card

private theorem exists_largest_class [DecidableEq C] (P : TolerancePartition S C)
    {occurring : Finset S} (hk : 2 ≤ multiplicity P occurring) :
    ∃ c, (occurringClass P occurring c).card = multiplicity P occurring := by
  have hne : occurring.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, multiplicity, Finset.sup_empty] at hk
    exact (by decide : ¬ 2 ≤ (⊥ : ℕ)) hk
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_sup occurring hne
    (fun s => (occurringClass P occurring (P.classOf s)).card)
  exact ⟨P.classOf s, hs.symm⟩

/-- (1) Nontrivial restoration identifies two distinct possible input states. -/
theorem restoring_not_injective [DecidableEq C] {P : TolerancePartition S C} {step : S → S}
    (restores : IsRestoring P step) {occurring : Finset S}
    (hk : 2 ≤ multiplicity P occurring) : ¬ Function.Injective step := by
  obtain ⟨c, hc⟩ := exists_largest_class P hk
  have htwo : 1 < (occurringClass P occurring c).card := hc.symm ▸ hk
  obtain ⟨s, hs, s', hs', hne⟩ := Finset.one_lt_card.mp htwo
  have hclass := (Finset.mem_filter.mp hs).2
  have hclass' := (Finset.mem_filter.mp hs').2
  intro hinj
  apply hne
  apply hinj
  rw [restores s, restores s', hclass, hclass']

/-- (1) A largest class of possible inputs is collapsed to a single output.
For the uniform ensemble on those inputs the drop in the library's Shannon
entropy, converted from nats to bits, is exactly `log₂ k`. -/
theorem restoring_erasure_bits [Fintype S] [DecidableEq S] [DecidableEq C]
    {P : TolerancePartition S C} {step : S → S} (restores : IsRestoring P step)
    {occurring : Finset S} (hk : 2 ≤ multiplicity P occurring) :
    ∃ (inputs : Finset S) (nonempty : inputs.Nonempty) (output : S),
      inputs.card = multiplicity P occurring ∧ (∀ s ∈ inputs, step s = output) ∧
      (shannonEntropy (ProbDist.uniformOn inputs nonempty) -
        shannonEntropy (ProbDist.pointMass output)) / Real.log 2 =
          Real.logb 2 (multiplicity P occurring : ℝ) := by
  obtain ⟨c, hc⟩ := exists_largest_class P hk
  have hne := Finset.card_pos.mp (hc.symm ▸ (Nat.zero_lt_two.trans_le hk))
  refine ⟨occurringClass P occurring c, hne, P.representative c, hc, ?_, ?_⟩
  · intro s hs
    rw [restores s, (Finset.mem_filter.mp hs).2]
  · rw [shannonEntropy_uniformOn, shannonEntropy_pointMass, sub_zero, hc, Real.logb]

/-- A completed restoring write, with a thermal realization of erasure on a
uniform ensemble supported on a largest occurring class. The finite state
space models all the information retained by the step. -/
structure RestoringWrite [Fintype S] [DecidableEq S] [DecidableEq C]
    (bath : ThermalBath) (P : TolerancePartition S C) where
  step : S → S
  restores : IsRestoring P step
  occurring : Finset S
  erasedClass : C
  largest : (occurringClass P occurring erasedClass).card = multiplicity P occurring
  class_nonempty : (occurringClass P occurring erasedClass).Nonempty
  process : ThermodynamicProcess (Ω := S) bath
  initial_eq : process.initial = ProbDist.uniformOn (occurringClass P occurring erasedClass)
    class_nonempty
  final_eq : process.final = ProbDist.pointMass (P.representative erasedClass)

section Writes

variable [Fintype S] [DecidableEq S] [DecidableEq C]
variable {bath : ThermalBath} {P : TolerancePartition S C}

/-- Landauer heat of one restoring write, with multiplicity bounded below by `k`. -/
theorem restoring_write_heat_ge (w : RestoringWrite bath P) {k : ℕ}
    (hk : 0 < k) (hle : k ≤ multiplicity P w.occurring) :
    bath.kT * Real.log (k : ℝ) ≤ w.process.heat := by
  have hheat := erasure_to_pointMass_heat_ge w.process _ w.final_eq
  rw [w.initial_eq, shannonEntropy_uniformOn, w.largest] at hheat
  exact (mul_le_mul_of_nonneg_left
    (Real.log_le_log (Nat.cast_pos.mpr hk) (Nat.cast_le.mpr hle)) bath.kT_pos.le).trans hheat

variable {T : ℕ}

/-- P1 is a definition: registered time is the number of completed writes. The
finite write log has one entry for each completed restoring step. -/
def registeredTime (_run : Fin T → RestoringWrite bath P) : ℕ :=
  SteadyRegistrar.writes ((List.finRange T).map SteadyRegistrar.Op.write)

/-- (2) Counting completed writes recovers the number of restoring steps. -/
theorem registered_time_eq_restoring_count (run : Fin T → RestoringWrite bath P) :
    registeredTime run = T := by
  simp [registeredTime, SteadyRegistrar.writes_map_write]

/-- The restoring run supplies the existing one-bit Landauer field for each
write, since every write erases a uniform ensemble of at least two states. -/
def toRegistrar (run : Fin T → RestoringWrite bath P)
    (nontrivial : ∀ i, 2 ≤ multiplicity P (run i).occurring) : Registrar (Fin T) where
  kT := bath.kT
  hkT := bath.kT_pos
  cellHeat i := (run i).process.heat
  landauer i := by
    exact restoring_write_heat_ge (run i) (k := 2) (by decide) (nontrivial i)

/-- (2) If each of `T` writes has restoration multiplicity at least `k ≥ 2`,
the registrar pays at least `T · k_B T_env · ln 2 · log₂ k` in restoration
heat. The full factor follows from the general entropy-drop bound for each
write. The registrar's Landauer field is its one-bit specialization. -/
theorem restoring_run_heat_ge (run : Fin T → RestoringWrite bath P) {k : ℕ}
    (hk : 2 ≤ k) (hle : ∀ i, k ≤ multiplicity P (run i).occurring) :
    let reg := toRegistrar run (fun i => hk.trans (hle i))
    reg.minHeat ((T : ℝ) * Real.logb 2 (k : ℝ)) ≤ reg.recordHeat Finset.univ := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  calc
    _ = (T : ℝ) * (bath.kT * Real.log (k : ℝ)) := by
      dsimp [Registrar.minHeat, toRegistrar, Real.logb]
      field_simp
    _ = ∑ _i : Fin T, bath.kT * Real.log (k : ℝ) := by simp
    _ ≤ ∑ i : Fin T, (run i).process.heat :=
      Finset.sum_le_sum fun i _ => restoring_write_heat_ge (run i) (by omega) (hle i)

end Writes

/-- (3) Carry-forward is a permutation on the finite state space. Its
pushforward preserves Shannon entropy for every input ensemble, giving zero
on the erasure side of Landauer's inequality, consistent with Bennett (1982). -/
theorem carry_forward_erasure_zero [Fintype S] {step : S → S}
    (carryForward : IsCarryForward step) (p : ProbDist S) :
    shannonEntropy p -
      shannonEntropy
        (p.mapEquiv (Equiv.ofBijective step
          ⟨carryForward, Finite.surjective_of_injective carryForward⟩)) = 0 := by
  rw [shannonEntropy_mapEquiv, sub_self]

/-- (3) A perturbation into another tolerance class remains distinguishable
after a carry-forward step. Hence that step cannot merge both inputs into the
same stable record state. -/
theorem carry_forward_preserves_deviation (P : TolerancePartition S C) {step : S → S}
    (carryForward : IsCarryForward step) {s s' : S} (moved : P.classOf s ≠ P.classOf s') :
    step s ≠ step s' :=
  fun h => moved (congrArg P.classOf (carryForward h))

section Products

variable [Fintype S] [DecidableEq S] [DecidableEq C]
variable {bath : ThermalBath} {P : TolerancePartition S C} {r : ℕ}

/-- The run is indexed by the separated products, with one completed restoring
write after each product. Each write must restore at least two possible inputs
in some class. -/
def RestoresAfterEachProduct (run : Fin r → RestoringWrite bath P) : Prop :=
  ∀ i, 2 ≤ multiplicity P (run i).occurring

/-- (4) Replaces P for restoring (clocked) machines. A separated-product
evaluation with a nontrivial restoring write after each product registers
`r` events and pays at least `r · k_B T_env · ln 2` in restoration heat. -/
theorem premiseP_for_restoring_machines {A B D : Type*}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B] [AddCommGroup D] [Module ℝ D]
    {law : A → B → D} (_computes : Whole.Separated ℝ law (Fin r))
    (run : Fin r → RestoringWrite bath P) (restoresAfterEachProduct : RestoresAfterEachProduct run) :
    registeredTime run = r ∧
      (toRegistrar run restoresAfterEachProduct).minHeat (r : ℝ) ≤
        (toRegistrar run restoresAfterEachProduct).recordHeat Finset.univ := by
  exact ⟨registered_time_eq_restoring_count run, by
    simpa [Registrar.minHeat] using
      (toRegistrar run restoresAfterEachProduct).recordHeat_ge_card_mul_landauer Finset.univ⟩

/-- Any lower bound on the separated rank of matrix multiplication transfers
to the restoration heat of a machine satisfying `RestoresAfterEachProduct`. -/
theorem matrix_mul_restoring_heat_ge_rank {n : ℕ}
    (computes : Whole.Separated ℝ (Whole.matMul n ℝ) (Fin r))
    (run : Fin r → RestoringWrite bath P) (restoresAfterEachProduct : RestoresAfterEachProduct run) :
    (toRegistrar run restoresAfterEachProduct).minHeat (Whole.separatedRank ℝ n : ℝ) ≤
      (toRegistrar run restoresAfterEachProduct).recordHeat Finset.univ := by
  have hrank : Whole.separatedRank ℝ n ≤ r :=
    Nat.sInf_le ⟨Fin r, inferInstance, Fintype.card_fin r, computes⟩
  exact (toRegistrar run restoresAfterEachProduct).recordHeat_ge_of_le_card Finset.univ
    (by simpa only [Finset.card_univ, Fintype.card_fin] using (Nat.cast_le.mpr hrank : (_ : ℝ) ≤ _))

end Products

end Unification.Restoring
