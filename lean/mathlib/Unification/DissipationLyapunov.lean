/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Order.Preorder.Finite
import Unification.WholeImpedance

/-!
# Dissipation as a Lyapunov function on cuts

The partition pinch factor counts copies of the weighted star's effective resistance.
A step on cuts satisfying `DissipationShedding` reaches the one-copy level in finite time.
-/

namespace Unification.DissipationLyapunov

open Function
open Unification.TripodElectrical (TripodPriceAxioms)
open Unification.WholeHyperbolic (WeightedStar)
open Unification.WholeImpedance (dLambda lambda_one_unique_intersection partitionPinchFactor
  partition_pinch_weighted_purity)

noncomputable section

/-- The cut's dissipation in units of the star's effective resistance. -/
def dissipation {k : ℕ} {B : Type*} [DecidableEq B] (S : WeightedStar k) (f : Fin k → B) : ℝ :=
  partitionPinchFactor S f

section Dynamics

variable {k : ℕ} {B : Type*} [DecidableEq B]
variable {S : WeightedStar k} {step : (Fin k → B) → (Fin k → B)}

section Minimum

variable [Fintype B]

/-- One copy is the lower bound, attained precisely by cuts that resolve every arm. -/
theorem dissipation_minimum (hk : 1 ≤ k) (f : Fin k → B) :
    1 ≤ dissipation S f ∧ (dissipation S f = 1 ↔ Injective f) := by
  have h := partition_pinch_weighted_purity hk S f
  exact ⟨h.2.1, h.2.2.2.1⟩

/-- A cut that merges arms pays strictly more than one copy. -/
theorem one_lt_dissipation_iff (hk : 1 ≤ k) (f : Fin k → B) :
    1 < dissipation S f ↔ ¬ Injective f := by
  obtain ⟨hmin, hEq⟩ := dissipation_minimum (S := S) hk f
  rw [← hEq]
  exact ⟨ne_of_gt, fun hne => lt_of_le_of_ne hmin (fun heq => hne heq.symm)⟩

end Minimum

/-- Dissipation never increases and falls strictly at every step from a non-injective cut. -/
structure DissipationShedding (S : WeightedStar k) (step : (Fin k → B) → (Fin k → B)) : Prop where
  nonincreasing : ∀ f, dissipation S (step f) ≤ dissipation S f
  strict_decrease : ∀ f, ¬ Injective f → dissipation S (step f) < dissipation S f

/-- A non-increasing step may pause above the minimum if it eventually makes progress
from every non-injective cut. -/
def DissipationFair (S : WeightedStar k) (step : (Fin k → B) → (Fin k → B)) : Prop :=
  ∀ f, ¬ Injective f → ∃ n : ℕ, dissipation S (step^[n] f) < dissipation S f

theorem DissipationShedding.fair (h : DissipationShedding S step) : DissipationFair S step :=
  fun f hf => ⟨1, by simpa only [iterate_one] using h.strict_decrease f hf⟩

theorem dissipation_antitone (h : ∀ f, dissipation S (step f) ≤ dissipation S f)
    (f : Fin k → B) : Antitone (fun n : ℕ => dissipation S (step^[n] f)) :=
  antitone_nat_of_succ_le fun n => by rw [iterate_succ_apply']; exact h (step^[n] f)

/-- A fixed cut, including a merged cut, cannot shed dissipation at that step. -/
theorem fixed_cut_fails_strict_decrease {f : Fin k → B} (hf : step f = f) :
    ¬ dissipation S (step f) < dissipation S f := by
  rw [hf]
  exact lt_irrefl _

/-- Every fixed cut of a shedding step is injective. -/
theorem DissipationShedding.injective_of_fixed (h : DissipationShedding S step)
    {f : Fin k → B} (hf : step f = f) : Injective f := by
  by_contra hmerged
  exact fixed_cut_fails_strict_decrease (S := S) hf (h.strict_decrease f hmerged)

variable [Fintype B]

/-- The injective cuts are forward invariant under every non-increasing step. -/
theorem injective_cuts_forward_invariant (hk : 1 ≤ k)
    (h : ∀ f, dissipation S (step f) ≤ dissipation S f) :
    Set.MapsTo step {f | Injective f} {f | Injective f} := by
  intro f hf
  have hstart := (dissipation_minimum (S := S) hk f).2.mpr hf
  have hend := dissipation_minimum (S := S) hk (step f)
  exact hend.2.mp (le_antisymm ((h f).trans_eq hstart) hend.1)

/-- Once the orbit reaches one copy, its dissipation stays there. -/
theorem dissipation_eq_one_after (hk : 1 ≤ k)
    (h : ∀ f, dissipation S (step f) ≤ dissipation S f) {f : Fin k → B} {m n : ℕ}
    (hm : dissipation S (step^[m] f) = 1) (hmn : m ≤ n) :
    dissipation S (step^[n] f) = 1 :=
  le_antisymm ((dissipation_antitone h f hmn).trans_eq hm)
    (dissipation_minimum hk _).1

/-- The distinct dissipation values of all cuts with this label type. -/
def dissipationValues (S : WeightedStar k) (B : Type*) [Fintype B] [DecidableEq B] :
    Finset ℝ := by
  classical
  exact Finset.univ.image (dissipation (B := B) S)

/-- Every orbit reaches an injective cut within one fewer step than the number of distinct
values. Staying above one at that time would give more distinct values than are available. -/
theorem injective_at_dissipation_bound (hk : 1 ≤ k) (h : DissipationShedding S step)
    (f : Fin k → B) : Injective (step^[(dissipationValues S B).card - 1] f) := by
  classical
  let N := (dissipationValues S B).card - 1
  let price (n : ℕ) := dissipation S (step^[n] f)
  have hanti : Antitone price := dissipation_antitone h.nonincreasing f
  change Injective (step^[N] f)
  by_contra hN
  have hdrop (i : ℕ) (hi : i ≤ N) : price (i + 1) < price i := by
    have hinj : ¬ Injective (step^[i] f) := by
      intro hinj
      apply hN
      exact (dissipation_minimum hk _).2.mp
        (dissipation_eq_one_after hk h.nonincreasing ((dissipation_minimum hk _).2.mpr hinj) hi)
    simpa only [price, iterate_succ_apply'] using h.strict_decrease _ hinj
  let prices : Fin (N + 2) → (dissipationValues S B) := fun i =>
    ⟨price i, Finset.mem_image.mpr ⟨step^[i.val] f, Finset.mem_univ _, rfl⟩⟩
  have hprices : StrictAnti (fun i : Fin (N + 2) => price i) := by
    intro i j hij
    have hij' : i.val < j.val := hij
    have hj := j.isLt
    exact (hanti (show i.val + 1 ≤ j.val by omega)).trans_lt (hdrop i (by omega))
  have hcard := Fintype.card_le_of_injective prices
    (fun _ _ heq => hprices.injective (congrArg Subtype.val heq))
  simp only [Fintype.card_fin, Fintype.card_coe] at hcard
  dsimp [N] at hcard
  omega

/-- Uniform finite-time convergence to the minimum level for a shedding step. -/
theorem dissipation_eq_one_from_bound (hk : 1 ≤ k) (h : DissipationShedding S step)
    (f : Fin k → B) {n : ℕ} (hn : (dissipationValues S B).card - 1 ≤ n) :
    dissipation S (step^[n] f) = 1 :=
  dissipation_eq_one_after hk h.nonincreasing
    ((dissipation_minimum hk _).2.mpr (injective_at_dissipation_bound hk h f)) hn

/-- Fairness suffices for finite-time convergence with plateaus. The least price actually
visited by the orbit has no further strict decrease available. -/
theorem fair_dissipation_converges (hk : 1 ≤ k)
    (h : ∀ f, dissipation S (step f) ≤ dissipation S f) (hfair : DissipationFair S step)
    (f : Fin k → B) : ∃ m : ℕ, ∀ n ≥ m, dissipation S (step^[n] f) = 1 := by
  let orbit (n : ℕ) := step^[n] f
  obtain ⟨_, ⟨m, rfl⟩, hmin⟩ :=
    Set.Finite.exists_minimalFor (dissipation S) (Set.range orbit)
      (Set.toFinite _) (Set.range_nonempty orbit)
  have hm : Injective (orbit m) := by
    by_contra hmerged
    obtain ⟨j, hj⟩ := hfair _ hmerged
    have hmem : step^[j] (orbit m) ∈ Set.range orbit :=
      ⟨j + m, iterate_add_apply step j m f⟩
    exact hj.not_ge (hmin hmem hj.le)
  exact ⟨m, fun n hmn => dissipation_eq_one_after hk h ((dissipation_minimum hk _).2.mpr hm) hmn⟩

end Dynamics

section Attraction

variable {α : Type*} {step : α → α}

/-- Exact invariance and uniform entrance in finite time. Exact invariance also keeps
orbits in the set after entrance. -/
def IsInvariantAttractor (step : α → α) (A : Set α) : Prop :=
  step '' A = A ∧ ∃ N : ℕ, ∀ x, step^[N] x ∈ A

/-- Every exactly invariant set is contained in any set entered by all orbits at a common time. -/
private theorem subset_of_uniform_entrance {A D : Set α} (hA : step '' A = A)
    (N : ℕ) (hD : ∀ x, step^[N] x ∈ D) : A ⊆ D := by
  intro x hx
  rw [← (show IsFixedPt (Set.image step) A from hA).image_iterate N] at hx
  obtain ⟨y, _, rfl⟩ := hx
  exact hD y

/-- The periodic cuts form the unique exactly invariant global attractor of a finite step.
In particular, dissipation shedding can have a proper subset of the injective cuts as its attractor. -/
theorem periodicPts_unique_invariantAttractor [Finite α] (step : α → α) :
    IsInvariantAttractor step (periodicPts step) ∧
    ∀ A, IsInvariantAttractor step A → A = periodicPts step := by
  have himage := Set.image_eq_iff_surjOn_mapsTo.mpr
    ⟨(bijOn_periodicPts (f := step)).surjOn, (bijOn_periodicPts (f := step)).mapsTo⟩
  obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => step^[n])
  obtain ⟨m, n, hlt, hsame⟩ : ∃ m n : ℕ, m < n ∧ step^[m] = step^[n] := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨i, j, hlt, heq⟩
    · exact ⟨j, i, hgt, heq.symm⟩
  have henter (x : α) : step^[m] x ∈ periodicPts step := by
    apply mk_mem_periodicPts (n := n - m) (by omega)
    change step^[n - m] (step^[m] x) = step^[m] x
    rw [← iterate_add_apply, Nat.sub_add_cancel hlt.le, hsame]
  refine ⟨⟨himage, m, henter⟩, ?_⟩
  rintro A ⟨hA, N, hN⟩
  exact Set.Subset.antisymm (subset_of_uniform_entrance hA m henter)
    (subset_of_uniform_entrance himage N hN)

variable {k : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
variable {S : WeightedStar k} {step : (Fin k → B) → (Fin k → B)}

/-- Under shedding, every point in the exactly invariant attractor is at the minimum. -/
theorem periodic_cuts_injective (hk : 1 ≤ k) (h : DissipationShedding S step) :
    periodicPts step ⊆ {f | Injective f} :=
  subset_of_uniform_entrance (periodicPts_unique_invariantAttractor step).1.1 _
    (injective_at_dissipation_bound hk h)

/-- The injective set is the unique exactly invariant global attractor whenever every
injective cut has an injective predecessor. -/
theorem injective_cuts_invariantAttractor (hk : 1 ≤ k) (h : DissipationShedding S step)
    (hsurj : Set.SurjOn step {f | Injective f} {f | Injective f}) :
    IsInvariantAttractor step {f | Injective f} ∧
    ∀ A, IsInvariantAttractor step A → A = {f | Injective f} := by
  have hA : IsInvariantAttractor step {f | Injective f} :=
    ⟨Set.image_eq_iff_surjOn_mapsTo.mpr ⟨hsurj, injective_cuts_forward_invariant hk h.nonincreasing⟩,
      _, injective_at_dissipation_bound hk h⟩
  exact ⟨hA, fun A h' => ((periodicPts_unique_invariantAttractor step).2 A h').trans
    ((periodicPts_unique_invariantAttractor step).2 _ hA).symm⟩

end Attraction

section TripodPrice

variable {B : Type*} [Fintype B] [DecidableEq B]
variable {S : WeightedStar 3} {step : (Fin 3 → B) → (Fin 3 → B)}

/-- Tripod pricing is admissible at and after the dissipation bound. -/
theorem tripod_price_admissible_from_bound (h : DissipationShedding S step)
    (f : Fin 3 → B) {n : ℕ} (hn : (dissipationValues S B).card - 1 ≤ n) :
    TripodPriceAxioms (dLambda (dissipation S (step^[n] f))) := by
  have hvalue := dissipation_eq_one_from_bound (by decide) h f hn
  change TripodPriceAxioms (dLambda (partitionPinchFactor S (step^[n] f)))
  exact (lambda_one_unique_intersection S (step^[n] f)).1.mpr hvalue

end TripodPrice

section Tripod

/-- The tripod with equal unit weights. -/
def unitStar : WeightedStar 3 := ⟨fun _ => 1, fun _ => one_pos⟩

/-- Resolve arm 2 and keep arms 0 and 1 together. -/
def mergedTripodCut (i : Fin 3) : Fin 3 := if i = 2 then 2 else 0

/-- Split the all-merged cut into two blocks, then split the remaining pair.
A cut with two blocks goes directly to the identity labeling. -/
def tripodStep (f : Fin 3 → Fin 3) : Fin 3 → Fin 3 :=
  if Injective f then f else if ∀ i j, f i = f j then mergedTripodCut else id

theorem mergedTripodCut_dissipation : dissipation unitStar mergedTripodCut = (5 : ℝ) / 3 := by
  unfold dissipation partitionPinchFactor unitStar mergedTripodCut
    Unification.ResistanceWhole.ohmSplit WeightedStar.effResistance
  simp only [Fin.sum_univ_three]
  norm_num

theorem tripodStep_shedding : DissipationShedding unitStar tripodStep := by
  have hk : 1 ≤ (3 : ℕ) := by decide
  have hid : dissipation unitStar (id : Fin 3 → Fin 3) = 1 :=
    (dissipation_minimum hk _).2.mpr injective_id
  have hstrict (f : Fin 3 → Fin 3) (hf : ¬ Injective f) :
      dissipation unitStar (tripodStep f) < dissipation unitStar f := by
    by_cases hconst : ∀ i j, f i = f j
    · have htop := (partition_pinch_weighted_purity hk unitStar f).2.2.2.2.1.mpr hconst
      change dissipation unitStar f = (3 : ℝ) at htop
      rw [tripodStep, ite_eq_right hf, ite_eq_left hconst, mergedTripodCut_dissipation, htop]
      norm_num
    · rw [tripodStep, ite_eq_right hf, ite_eq_right hconst, hid]
      exact (one_lt_dissipation_iff hk f).2 hf
  refine ⟨fun f => ?_, hstrict⟩
  by_cases hf : Injective f
  · simp [tripodStep, hf]
  · exact (hstrict f hf).le

theorem tripodStep_splits_in_two_steps :
    tripodStep (fun _ => 0) = mergedTripodCut ∧ tripodStep mergedTripodCut = id := by
  decide

/-- The identity step leaves a merged tripod at five thirds forever. -/
theorem identity_step_stalls :
    (∀ f : Fin 3 → Fin 3, dissipation unitStar (id f) ≤ dissipation unitStar f) ∧
    ¬ DissipationShedding (B := Fin 3) unitStar id ∧
    ∀ n : ℕ, dissipation unitStar (id^[n] mergedTripodCut) = (5 : ℝ) / 3 := by
  refine ⟨fun _ => le_rfl, ?_, fun n => ?_⟩
  · intro h
    have hmerged : ¬ Injective mergedTripodCut := by
      intro hf
      exact (by decide : (0 : Fin 3) ≠ 1) (hf (by decide))
    exact fixed_cut_fails_strict_decrease (S := unitStar) (step := id) rfl
      (h.strict_decrease _ hmerged)
  · rw [iterate_id]
    exact mergedTripodCut_dissipation

/-- Shedding alone allows injective cuts with no injective predecessor. -/
theorem tripod_reset_attractor_proper :
    let reset : (Fin 3 → Fin 3) → (Fin 3 → Fin 3) := fun _ => id
    DissipationShedding unitStar reset ∧ ¬ IsInvariantAttractor reset {f | Injective f} := by
  dsimp only
  have hk : 1 ≤ (3 : ℕ) := by decide
  have hid : dissipation unitStar (id : Fin 3 → Fin 3) = 1 :=
    (dissipation_minimum hk _).2.mpr injective_id
  refine ⟨⟨fun f => hid.trans_le (dissipation_minimum hk f).1, fun f hf => ?_⟩, ?_⟩
  · rw [hid]
    exact (one_lt_dissipation_iff hk f).2 hf
  · intro h
    let swap : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
    have hs : (swap : Fin 3 → Fin 3) ∈ {f | Injective f} := swap.injective
    rw [← h.1] at hs
    obtain ⟨_, _, heq⟩ := hs
    have h01 : (0 : Fin 3) = 1 := by simpa [swap] using congrFun heq (0 : Fin 3)
    exact (by decide : (0 : Fin 3) ≠ 1) h01

end Tripod

/-! ## Axiom verification -/

#print axioms dissipation_minimum
#print axioms one_lt_dissipation_iff
#print axioms DissipationShedding.fair
#print axioms dissipation_antitone
#print axioms fixed_cut_fails_strict_decrease
#print axioms DissipationShedding.injective_of_fixed
#print axioms injective_cuts_forward_invariant
#print axioms dissipation_eq_one_after
#print axioms injective_at_dissipation_bound
#print axioms dissipation_eq_one_from_bound
#print axioms fair_dissipation_converges
#print axioms subset_of_uniform_entrance
#print axioms periodicPts_unique_invariantAttractor
#print axioms periodic_cuts_injective
#print axioms injective_cuts_invariantAttractor
#print axioms tripod_price_admissible_from_bound
#print axioms mergedTripodCut_dissipation
#print axioms tripodStep_shedding
#print axioms tripodStep_splits_in_two_steps
#print axioms identity_step_stalls
#print axioms tripod_reset_attractor_proper

end

end Unification.DissipationLyapunov
