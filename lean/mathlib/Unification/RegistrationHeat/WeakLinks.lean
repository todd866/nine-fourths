import Unification.RegistrationHeat.HorizonForced
import Unification.RegistrationHeat.RelEntConvex
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# How entangled is a link? The three counts

Weakly entangled links pull apart three counts of a horizon crossing that `HorizonForced` compares: the forced
registrations, the lost capacity and the entropy of the cut. The Schmidt weight is written `s`. States are density matrices
on finite index types. Section AO of `docs/archive/REGISTRATION_HEAT_LOG.md`.

* `entropy_weak`, `info_weak`, `info_weak_eq_zero_iff`: a qubit link with weights `(1 − s, s)` has
  entanglement `h(s)` and information `ln 2 − h(s)`, which is zero only at `s = ½`. `weak_end_room`:
  its held end can gain entropy up to that information.
* `capacity_weak_own`: at the link's own temperature capacity and entropy are equal.
* `newtonG_ratio`, `newtonG_ratio_eq_one_iff`: Newton's constant read from the capacity and from the
  entropy agree only if the crossing end is in the cut's own state.
* `locked_weak`, `info_weak_locked`: a weak link is a folded link, with locked energy `½ − s`.

The window of ball sizes and the means over many balls were removed on 22 December 2026: the field equation now takes balls
that shrink (`Whole`), so no single ball has to move a whole number of links. They are in commit `57e271a3`.
-/

namespace Unification.RegistrationCore.WeakLinks

open MeasurementAsErasure Matrix Filter Topology
open Unification.RegistrationCore.ModularFlow
open Unification.RegistrationCore.EntropyFirstLaw
open Unification.RegistrationCore.FoldThermo
open Unification.EntanglementEquilibrium

set_option linter.unusedSectionVars false

noncomputable section

/-! ## A weak link and the three counts -/

section WeakLink

/-- A two-level link end with level spacing one: energies `0` and `1`. -/
def linkE : Fin 2 → ℝ := ![0, 1]

/-- The inverse temperature (in units of the level spacing) at which the two-level end has
weights `(1 − s, s)`: `β_s = ln((1 − s)/s)`. -/
def foldBeta (s : ℝ) : ℝ := Real.log ((1 - s) / s)

/-- The crossing end of a qubit link in the pure state with Schmidt weights `(1 − s, s)`: the
diagonal state `diag(1 − s, s)`, which is the two-level cut state at `β_s`. -/
def weakEnd (s : ℝ) : DensityMatrix (Fin 2) := gibbs linkE (foldBeta s)

theorem partition_linkE (β : ℝ) : partition linkE β = 1 + Real.exp (-β) := by
  simp [partition, weight, linkE, Fin.sum_univ_two]

theorem meanE_linkE (β : ℝ) : meanE linkE β = Real.exp (-β) / (1 + Real.exp (-β)) := by
  simp [meanE, prob, weight, partition, linkE, Fin.sum_univ_two]

theorem exp_neg_foldBeta {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    Real.exp (-foldBeta s) = s / (1 - s) := by
  have h : 0 < (1 - s) / s := div_pos (by linarith) h0
  rw [foldBeta, Real.exp_neg, Real.exp_log h, inv_div]

/-- **THEOREM** (the weak end's weights). For `0 < s < 1` the state `weakEnd s` has weight `s` on
the upper level and `1 − s` on the lower. -/
theorem prob_weak {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    prob linkE (foldBeta s) 1 = s ∧ prob linkE (foldBeta s) 0 = 1 - s := by
  have hZ := partition_linkE (foldBeta s)
  rw [exp_neg_foldBeta h0 h1] at hZ
  have h1' : (1 - s) ≠ 0 := by linarith
  constructor
  · rw [prob, hZ, weight]
    simp only [linkE, Matrix.cons_val_one, Matrix.cons_val_zero, mul_one]
    rw [exp_neg_foldBeta h0 h1]; field_simp; ring
  · rw [prob, hZ, weight]
    simp only [linkE, Matrix.cons_val_zero, mul_zero, Real.exp_zero]
    field_simp; ring

/-- The weak end's mean energy is `s` level spacings. -/
theorem meanE_weak {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : meanE linkE (foldBeta s) = s := by
  rw [meanE_linkE, exp_neg_foldBeta h0 h1]
  have : (1 - s) ≠ 0 := by linarith
  field_simp; ring

theorem partition_weak {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    partition linkE (foldBeta s) = 1 / (1 - s) := by
  rw [partition_linkE, exp_neg_foldBeta h0 h1]
  have : (1 - s) ≠ 0 := by linarith
  field_simp; ring

/-- **THEOREM** (the cut's entropy per crossing). `S(σ_s) = h(s) = −s ln s − (1 − s) ln(1 − s)`:
the entanglement of the link. -/
theorem entropy_weak {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    vonNeumannEntropy (weakEnd s) = Real.binEntropy s := by
  rw [weakEnd, entropy_gibbs, meanE_weak h0 h1, partition_weak h0 h1, foldBeta,
    Real.binEntropy]
  have h1' : 0 < 1 - s := by linarith
  rw [Real.log_div h1'.ne' h0.ne', Real.log_div one_ne_zero h1'.ne', Real.log_inv,
    Real.log_inv, Real.log_one]
  ring

/-- **THEOREM** (the maximally entangled link is the unfolded end). `β_{1/2} = 0`, so
`weakEnd (1/2)` is the unfolded state. -/
theorem weakEnd_half : weakEnd (1 / 2) = unfolded linkE := by
  rw [weakEnd, foldBeta]; norm_num

/-- **THEOREM** (information per crossing). `I(σ_s) = ln 2 − h(s)`: the forced count `ln 2` less the
entanglement. -/
theorem info_weak {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    info linkE (weakEnd s) = Real.log 2 - Real.binEntropy s := by
  have h := HorizonForced.forced_eq_entropy_add_info' linkE (weakEnd s)
  rw [entropy_weak h0 h1, Fintype.card_fin] at h
  push_cast at h
  linarith

theorem linkE_nonconst : ¬ ∀ c d : Fin 2, linkE c = linkE d := by
  intro h; have := h 0 1; simp [linkE] at this

/-- **THEOREM** (a weak link is folded). For `0 < s < 1`, the information of the link end is zero
exactly when `s = ½`: every weak link holds information. -/
theorem info_weak_eq_zero_iff {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    info linkE (weakEnd s) = 0 ↔ s = 1 / 2 := by
  rw [weakEnd, info_eq_zero_iff, or_iff_left linkE_nonconst, foldBeta]
  have hpos : 0 < (1 - s) / s := div_pos (by linarith) h0
  constructor
  · intro h
    rcases Real.log_eq_zero.1 h with h' | h' | h'
    · linarith
    · rw [div_eq_one_iff_eq h0.ne'] at h'; linarith
    · linarith
  · rintro rfl; norm_num

/-- **THEOREM** (a weak link's end can gain entanglement). For every state `τ` of the two-level end,
`S(τ) − S(σ_s) ≤ ln 2 − h(s) = I(σ_s)`, with equality exactly when `τ` is unfolded. A held end that
starts maximally mixed can only lose entropy (`CutStationarity.finite_sign`); a weak link's held end
can gain up to its information. -/
theorem weak_end_room {s : ℝ} (h0 : 0 < s) (h1 : s < 1) (τ : DensityMatrix (Fin 2)) :
    vonNeumannEntropy τ - vonNeumannEntropy (weakEnd s) ≤ info linkE (weakEnd s) ∧
      (vonNeumannEntropy τ - vonNeumannEntropy (weakEnd s) = info linkE (weakEnd s) ↔
        τ = unfolded linkE) := by
  have hle := HorizonForced.entropy_le_forced τ
  have hiff := HorizonForced.entropy_eq_forced_iff linkE τ
  rw [Fintype.card_fin] at hle hiff
  rw [info_weak h0 h1, entropy_weak h0 h1]
  push_cast at hle hiff
  refine ⟨by linarith, ?_⟩
  rw [← hiff]
  constructor <;> intro h <;> linarith

/-- **THEOREM** (lost capacity per crossing). Measured by the cut's generator at `β`, the weak
end's modular energy is `βs + ln(1 + e^{−β})`. -/
theorem capacity_weak {s : ℝ} (h0 : 0 < s) (h1 : s < 1) (β : ℝ) :
    modEnergy (gibbs linkE β) (weakEnd s) = β * s + Real.log (1 + Real.exp (-β)) := by
  rw [modEnergy_gibbs, weakEnd, energy_gibbs, meanE_weak h0 h1, partition_linkE]

/-- **THEOREM** (the gap). `D(σ_s ‖ ρ_β) = βs + ln(1 + e^{−β}) − h(s)`. -/
theorem gap_weak {s : ℝ} (h0 : 0 < s) (h1 : s < 1) (β : ℝ) :
    quantumRelEnt (weakEnd s) (gibbs linkE β) =
      β * s + Real.log (1 + Real.exp (-β)) - Real.binEntropy s := by
  have h := HorizonForced.capacity_eq_entropy_add_relEnt linkE β (weakEnd s)
  rw [capacity_weak h0 h1, entropy_weak h0 h1] at h
  linarith

/-- **THEOREM** (at the unfolded reference the capacity is the forced count). `β = 0`: `ln 2`
for every `s`. -/
theorem capacity_weak_unfolded {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    modEnergy (gibbs linkE 0) (weakEnd s) = Real.log 2 := by
  rw [capacity_weak h0 h1]; norm_num

/-- **THEOREM** (measured by its own state the capacity is the entropy). At `β = β_s` the
capacity is `h(s)` for every `s`. -/
theorem capacity_weak_own {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    modEnergy (gibbs linkE (foldBeta s)) (weakEnd s) = Real.binEntropy s := by
  rw [← entropy_weak h0 h1]
  exact (HorizonForced.capacity_eq_entropy_iff linkE _ _).2 rfl

/-- **THEOREM** (Newton's constant read two ways). With one area `a` per link, the entropy route has
`G_entropy = 1/(4ħ η)` with `η = S(σ)/a` and the capacity route `G_capacity = 1/(4ħ η)` with
`η = ⟨K_β⟩_σ/a`. For `S(σ) > 0`: `G_capacity/G_entropy = S(σ)/⟨K_β⟩_σ = S(σ)/(S(σ) + D(σ ‖ ρ_β))`.
-/
theorem newtonG_ratio {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] (E : S → ℝ)
    {ħ a : ℝ} (hħ : 0 < ħ) (ha : 0 < a) (β : ℝ) (σ : DensityMatrix S)
    (hS : 0 < vonNeumannEntropy σ) :
    Unification.Jacobson.newtonG ħ (modEnergy (gibbs E β) σ / a) /
        Unification.Jacobson.newtonG ħ (vonNeumannEntropy σ / a) =
      vonNeumannEntropy σ / (vonNeumannEntropy σ + quantumRelEnt σ (gibbs E β)) := by
  have hcap := HorizonForced.capacity_eq_entropy_add_relEnt E β σ
  have hle := HorizonForced.entropy_le_capacity E β σ
  have hC : 0 < modEnergy (gibbs E β) σ := lt_of_lt_of_le hS hle
  rw [← hcap]
  unfold Unification.Jacobson.newtonG
  field_simp

/-- **THEOREM** (the two Newton constants agree exactly when the crossing is in the cut's
state). For `S(σ) > 0`, `G_capacity = G_entropy ⇔ σ = ρ_β`. -/
theorem newtonG_ratio_eq_one_iff {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (E : S → ℝ) {ħ a : ℝ} (hħ : 0 < ħ) (ha : 0 < a) (β : ℝ) (σ : DensityMatrix S)
    (hS : 0 < vonNeumannEntropy σ) :
    Unification.Jacobson.newtonG ħ (modEnergy (gibbs E β) σ / a) =
        Unification.Jacobson.newtonG ħ (vonNeumannEntropy σ / a) ↔ σ = gibbs E β := by
  rw [← HorizonForced.capacity_eq_entropy_iff E β σ]
  have hle := HorizonForced.entropy_le_capacity E β σ
  have hC : 0 < modEnergy (gibbs E β) σ := lt_of_lt_of_le hS hle
  unfold Unification.Jacobson.newtonG
  constructor
  · intro h
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul, one_mul] at h
    have : modEnergy (gibbs E β) σ / a = vonNeumannEntropy σ / a := by
      have h4 : (4 * ħ) ≠ 0 := by positivity
      field_simp at h; field_simp; linarith
    field_simp at this; linarith
  · intro h; rw [h]

end WeakLink

/-! ## The locked energy -/

section Readings

/-- **THEOREM** (the energy a weak link has locked). The weak end holds `½ − s` level spacings
below the unfolded state (premise 22's locked energy). -/
theorem locked_weak {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    locked linkE (weakEnd s) = 1 / 2 - s := by
  rw [locked, weakEnd, energy_gibbs, energy_gibbs, meanE_weak h0 h1, meanE_linkE]
  norm_num

/-- **THEOREM** (information is locked energy, for a weak link).
`ln 2 − h(s) = β_s (½ − s) − D(ρ₀ ‖ σ_s)` (`FoldThermo.info_eq_locked` at `β_s`). -/
theorem info_weak_locked {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    Real.log 2 - Real.binEntropy s =
      foldBeta s * (1 / 2 - s) - quantumRelEnt (unfolded linkE) (weakEnd s) := by
  rw [← info_weak h0 h1, ← locked_weak h0 h1]
  exact info_eq_locked linkE (foldBeta s)

end Readings

end

end Unification.RegistrationCore.WeakLinks

#print axioms Unification.RegistrationCore.WeakLinks.partition_linkE
#print axioms Unification.RegistrationCore.WeakLinks.meanE_linkE
#print axioms Unification.RegistrationCore.WeakLinks.exp_neg_foldBeta
#print axioms Unification.RegistrationCore.WeakLinks.prob_weak
#print axioms Unification.RegistrationCore.WeakLinks.meanE_weak
#print axioms Unification.RegistrationCore.WeakLinks.partition_weak
#print axioms Unification.RegistrationCore.WeakLinks.entropy_weak
#print axioms Unification.RegistrationCore.WeakLinks.weakEnd_half
#print axioms Unification.RegistrationCore.WeakLinks.info_weak
#print axioms Unification.RegistrationCore.WeakLinks.linkE_nonconst
#print axioms Unification.RegistrationCore.WeakLinks.info_weak_eq_zero_iff
#print axioms Unification.RegistrationCore.WeakLinks.weak_end_room
#print axioms Unification.RegistrationCore.WeakLinks.capacity_weak
#print axioms Unification.RegistrationCore.WeakLinks.gap_weak
#print axioms Unification.RegistrationCore.WeakLinks.capacity_weak_unfolded
#print axioms Unification.RegistrationCore.WeakLinks.capacity_weak_own
#print axioms Unification.RegistrationCore.WeakLinks.newtonG_ratio
#print axioms Unification.RegistrationCore.WeakLinks.newtonG_ratio_eq_one_iff
#print axioms Unification.RegistrationCore.WeakLinks.locked_weak
#print axioms Unification.RegistrationCore.WeakLinks.info_weak_locked
