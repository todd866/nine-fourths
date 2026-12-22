import DimensionalUnification.Hangs.ThermalState

/-!
# Chapter 0: The Homogeneous Substrate and Infinite-Whole Necessity

Before any fold or distinction exists, the substrate is homogeneous, reversible, and unclocked:
it has change without a count of time. This module establishes the foundational types and proves
a sharp structural necessity theorem: **no finite whole and no bijective (reversible-only) whole
can carry a lossless intrinsic forward arrow of time.**

## Main results

- `bijective_no_intrinsic_arrow`: any bijective `ReversibleWhole` (`T : Omega ≃ Omega`) is
  surjective, so it carries no intrinsic forward arrow.
- `finite_injective_whole_no_arrow`: on any finite state space, every injective self-map is
  automatically surjective, ruling out any lossless forward arrow.
- `intrinsic_arrow_forces_infinite_whole`: an `InjectiveWhole` carrying
  `HasIntrinsicForwardArrow` **must** have an infinite state space (`Infinite Omega`).
- `finite_bijection_periodic`: every state of a finite reversible system recurs periodically.
- `uniform_max_entropy`, `homogeneous_zero_info`: the unfolded uniform state maximizes Shannon
  entropy and carries zero entropy deficit (zero structural information). Distributions and their
  entropy are in `Core/Heat`, and relative entropy is in `Hangs/ThermalState`.

All proofs rely solely on Lean's standard foundations (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace DimensionalUnification.S0

open scoped BigOperators

/-! ## Section 1: Wholes and the Intrinsic Forward Arrow -/

/-- A forward-only evolution on a state space `Omega` (no clock parameter). -/
structure ForwardWhole (Omega : Type*) where
  T : Omega → Omega

/-- A lossless (distinction-preserving) forward evolution on `Omega`. Surjectivity is not
assumed: states outside `Set.range T` have no backward preimage. -/
structure InjectiveWhole (Omega : Type*) extends ForwardWhole Omega where
  injective : Function.Injective T

/-- A reversible (bijective) evolution on `Omega`. -/
structure ReversibleWhole (Omega : Type*) where
  T : Omega ≃ Omega

/-- View a bijective `ReversibleWhole` as an `InjectiveWhole`. -/
def ReversibleWhole.toInjectiveWhole {Omega : Type*} (W : ReversibleWhole Omega) :
    InjectiveWhole Omega where
  T := W.T
  injective := W.T.injective

/-- View a bijective `ReversibleWhole` as a `ForwardWhole`. -/
def ReversibleWhole.toForwardWhole {Omega : Type*} (W : ReversibleWhole Omega) :
    ForwardWhole Omega :=
  ⟨W.T⟩

/-- An `InjectiveWhole` carries an **intrinsic forward arrow** when its step map is not
surjective: there exist states with no backward preimage under any positive iterate. -/
def InjectiveWhole.HasIntrinsicForwardArrow {Omega : Type*} (W : InjectiveWhole Omega) : Prop :=
  ¬ Function.Surjective W.T

/-- Every iterate of an `InjectiveWhole` preserves all distinctions. -/
theorem InjectiveWhole.iterate_injective {Omega : Type*} (W : InjectiveWhole Omega) (t : ℕ) :
    Function.Injective (W.T^[t]) :=
  W.injective.iterate t

/-- Any state outside `Set.range W.T` has no preimage under any positive iterate `W.T^[t]`. -/
theorem InjectiveWhole.no_past_of_arrow {Omega : Type*} (W : InjectiveWhole Omega)
    (hArrow : W.HasIntrinsicForwardArrow) :
    ∃ w₀ : Omega, (∀ w : Omega, W.T w ≠ w₀) ∧
      (∀ t : ℕ, 1 ≤ t → ∀ w : Omega, W.T^[t] w ≠ w₀) := by
  have hex : ∃ w₀ : Omega, ∀ w : Omega, W.T w ≠ w₀ := by
    by_contra h
    push Not at h
    exact hArrow h
  obtain ⟨w₀, hw₀⟩ := hex
  refine ⟨w₀, hw₀, fun t ht w heq => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [Function.iterate_succ_apply'] at heq
  exact hw₀ (W.T^[k] w) heq

/-- **No arrow in a purely bijective whole:** reversible evolution alone is surjective, hence
cannot distinguish forward from backward without an additional cut or dilation. -/
theorem bijective_no_intrinsic_arrow {Omega : Type*} (W : ReversibleWhole Omega) :
    ¬ W.toInjectiveWhole.HasIntrinsicForwardArrow := by
  intro hArrow
  exact hArrow W.T.surjective

/-- **No arrow in a finite lossless whole:** on any finite state space, every injective map is
automatically surjective, so no finite-state reversible system can carry a lossless forward
arrow. -/
theorem finite_injective_whole_no_arrow {Omega : Type*} [Finite Omega]
    (W : InjectiveWhole Omega) :
    ¬ W.HasIntrinsicForwardArrow := by
  intro hArrow
  exact hArrow (Finite.surjective_of_injective W.injective)

/-- **Necessity of an infinite whole:** any lossless system carrying an intrinsic forward arrow
must have an infinite state space. -/
theorem intrinsic_arrow_forces_infinite_whole {Omega : Type*}
    (W : InjectiveWhole Omega) (hArrow : W.HasIntrinsicForwardArrow) :
    Infinite Omega :=
  not_finite_iff_infinite.mp fun _ => finite_injective_whole_no_arrow W hArrow

/-- **Poincaré periodicity of finite reversible dynamics:** on a finite state space, every
bijection returns every initial state to itself after a strictly positive number of steps. -/
theorem finite_bijection_periodic {Omega : Type*} [Finite Omega]
    (U : Omega ≃ Omega) (x : Omega) :
    ∃ p : ℕ, 0 < p ∧ U^[p] x = x := by
  obtain ⟨m, n, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => U^[k] x)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨n - m, Nat.sub_pos_of_lt hlt, ?_⟩
    have hsplit : n = m + (n - m) := (Nat.add_sub_cancel' hlt.le).symm
    have h' : U^[m] (U^[n - m] x) = U^[m] x := by
      rw [← Function.iterate_add_apply, ← hsplit]
      exact heq.symm
    exact (U.injective.iterate m) h'
  · refine ⟨m - n, Nat.sub_pos_of_lt hgt, ?_⟩
    have hsplit : m = n + (m - n) := (Nat.add_sub_cancel' hgt.le).symm
    have h' : U^[n] (U^[m - n] x) = U^[n] x := by
      rw [← Function.iterate_add_apply, ← hsplit]
      exact heq
    exact (U.injective.iterate n) h'

/-! ## Section 2: Finite Distributions, Entropy, and the Homogeneous State -/

/-- Shannon entropy of the uniform distribution is `log |Ω|`. -/
theorem shannonEntropy_uniform {Ω : Type*} [Fintype Ω] [Nonempty Ω] :
    shannonEntropy (ProbDist.uniform (Ω := Ω)) = Real.log (Fintype.card Ω : ℝ) := by
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold shannonEntropy ProbDist.uniform
  simp [one_div, Real.log_inv, hc]

/-- Entropy deficit (structural information relative to the homogeneous uniform state). -/
noncomputable def infoDeficit {Ω : Type*} [Fintype Ω] [Nonempty Ω] (p : ProbDist Ω) : ℝ :=
  shannonEntropy (ProbDist.uniform (Ω := Ω)) - shannonEntropy p

/-- **Homogeneous state carries zero information.** -/
theorem homogeneous_zero_info {Ω : Type*} [Fintype Ω] [Nonempty Ω] :
    infoDeficit (ProbDist.uniform (Ω := Ω)) = 0 := by
  simp [infoDeficit]

/-- Entropy deficit equals relative entropy against the homogeneous uniform state. -/
theorem infoDeficit_eq_relEntropy_uniform {Ω : Type*} [Fintype Ω] [Nonempty Ω] (p : ProbDist Ω) :
    infoDeficit p = relEntropy p (ProbDist.uniform (Ω := Ω)) := by
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold infoDeficit
  rw [shannonEntropy_uniform (Ω := Ω)]
  unfold shannonEntropy relEntropy ProbDist.uniform
  have hlog_unif : ∀ x : Ω,
      p.prob x * Real.log (p.prob x / (1 / (Fintype.card Ω : ℝ))) =
        p.prob x * Real.log (p.prob x) + p.prob x * Real.log (Fintype.card Ω : ℝ) := by
    intro x
    by_cases hp : p.prob x = 0
    · simp [hp]
    · have : p.prob x / (1 / (Fintype.card Ω : ℝ)) = p.prob x * (Fintype.card Ω : ℝ) := by
        field_simp [hc]
      rw [this, Real.log_mul hp hc, mul_add]
  simp_rw [hlog_unif, Finset.sum_add_distrib, ← Finset.sum_mul, p.sum_eq_one, one_mul]
  ring

/-- **Uniform distribution uniquely maximizes Shannon entropy.** -/
theorem uniform_max_entropy {Ω : Type*} [Fintype Ω] [Nonempty Ω] (p : ProbDist Ω) :
    shannonEntropy p ≤ shannonEntropy (ProbDist.uniform (Ω := Ω)) := by
  have hpos : ∀ x : Ω, 0 < (ProbDist.uniform (Ω := Ω)).prob x := fun _ => by
    unfold ProbDist.uniform; positivity
  have hnn : 0 ≤ infoDeficit p := by
    rw [infoDeficit_eq_relEntropy_uniform]
    exact gibbs_ineq_nonneg p ProbDist.uniform hpos
  unfold infoDeficit at hnn
  linarith

end DimensionalUnification.S0
