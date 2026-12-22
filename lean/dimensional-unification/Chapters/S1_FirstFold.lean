import Chapters.S0_HomogeneousSubstrate

/-!
# Chapter 1: The First Geometric Fold (1 DoF, Locked Energy = Information, Metatime)

The first geometric fold introduces a single binary distinction across the homogeneous substrate:
1. **Dimensional creation (`AbstractFold`):** creates one Boolean degree of freedom (`2^1 = 2`
   distinguishable sectors), strictly exceeding the featureless singleton (`1`).
2. **Thermodynamics of a fold (`gibbsDist`, `fold_info_eq_locked_sub_relEnt`,
   `fold_info_eq_zero_iff`):** information is energy locked into a configuration
   (`I(ρ_β) = β · L(ρ_β) - D(ρ₀ ‖ ρ_β) ≤ β · L(ρ_β)`), and `I(ρ_β) = 0` iff `β = 0` (no fold)
   or the energy is flat (no distinction).
3. **Metatime (`growingHistoryWhole`):** once a binary distinction can be written onto a growing
   history tape while reading from an infinite tail, the whole acquires an intrinsic forward arrow
   (`HasIntrinsicForwardArrow`) — order without a clock.

All proofs use only Lean's standard foundations (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace DimensionalUnification.S1

open DimensionalUnification.S0
open scoped BigOperators

/-! ## Section 1: The First Distinction -/

/-- A first geometric fold partitions a substrate `W` into two nonempty opposing sides. -/
structure AbstractFold (W : Type*) where
  side : W → Bool
  hasFalse : ∃ w₀ : W, side w₀ = false
  hasTrue : ∃ w₁ : W, side w₁ = true

/-- The first fold is strictly non-constant and creates exactly `2` distinguishable sectors (`1`
bit / `1` binary degree of freedom), strictly more than the unfolded singleton (`1`). -/
theorem firstFold_creates_two_sectors {W : Type*} (F : AbstractFold W) :
    Function.Surjective F.side ∧
    Fintype.card Unit < Fintype.card Bool ∧
    Fintype.card Bool = 2 := by
  refine ⟨fun b => ?_, by decide, by decide⟩
  cases b
  · exact F.hasFalse
  · exact F.hasTrue

/-! ## Section 2: Fold Information as Locked Energy -/

section Gibbs

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Energy locked by the fold relative to the unfolded homogeneous state `uniform`. -/
noncomputable def lockedEnergy (E : ι → ℝ) (β : ℝ) : ℝ :=
  meanEnergy E ProbDist.uniform - meanEnergy E (gibbsDist E β)

/-- Information created by the fold: `I(β) = H(uniform) - H(gibbsDist E β)`. -/
noncomputable def foldInfo (E : ι → ℝ) (β : ℝ) : ℝ :=
  infoDeficit (gibbsDist E β)

/-- **Exact locked-energy identity:**
`I(ρ_β) = β · L(ρ_β) - D(ρ₀ ‖ ρ_β)`. -/
theorem fold_info_eq_locked_sub_relEnt (E : ι → ℝ) (β : ℝ) :
    foldInfo E β = β * lockedEnergy E β - relEntropy ProbDist.uniform (gibbsDist E β) := by
  have hrel :
      relEntropy ProbDist.uniform (gibbsDist E β) =
        -shannonEntropy (ProbDist.uniform (Ω := ι)) +
          β * meanEnergy E ProbDist.uniform + Real.log (partition E β) := by
    unfold relEntropy shannonEntropy meanEnergy
    have hrew : ∀ i : ι,
        (ProbDist.uniform (Ω := ι)).prob i *
            Real.log ((ProbDist.uniform (Ω := ι)).prob i / (gibbsDist E β).prob i) =
          (ProbDist.uniform (Ω := ι)).prob i * Real.log ((ProbDist.uniform (Ω := ι)).prob i) +
            β * ((ProbDist.uniform (Ω := ι)).prob i * E i) +
            (ProbDist.uniform (Ω := ι)).prob i * Real.log (partition E β) := by
      intro i
      rw [Real.log_div (by unfold ProbDist.uniform; positivity) (gibbsDist_pos E β i).ne',
        log_gibbsDist]
      ring
    simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      (ProbDist.uniform (Ω := ι)).sum_eq_one, one_mul]
    ring
  unfold foldInfo infoDeficit lockedEnergy
  rw [shannonEntropy_gibbsDist, hrel]
  ring

/-- **Information is bounded by locked energy:** `I(ρ_β) ≤ β · L(ρ_β)`. -/
theorem fold_info_le_beta_locked (E : ι → ℝ) (β : ℝ) :
    foldInfo E β ≤ β * lockedEnergy E β := by
  have h := fold_info_eq_locked_sub_relEnt E β
  have hnn := gibbs_ineq_nonneg ProbDist.uniform (gibbsDist E β) (gibbsDist_pos E β)
  linarith

/-- **No fold, no information:** `I(ρ_β) = 0` iff `β = 0` or the energy landscape is flat. -/
theorem fold_info_eq_zero_iff (E : ι → ℝ) (β : ℝ) :
    foldInfo E β = 0 ↔ β = 0 ∨ ∀ i j : ι, E i = E j := by
  unfold foldInfo
  rw [infoDeficit_eq_relEntropy_uniform,
    relEntropy_eq_zero_iff (gibbsDist E β) ProbDist.uniform (fun _ => by
      unfold ProbDist.uniform; positivity)]
  constructor
  · intro heq
    by_cases hβ : β = 0
    · exact Or.inl hβ
    · right
      intro i j
      have hi := congrArg (fun p : ProbDist ι => Real.log (p.prob i)) heq
      have hj := congrArg (fun p : ProbDist ι => Real.log (p.prob j)) heq
      rw [log_gibbsDist] at hi hj
      have hsame : -β * E i - Real.log (partition E β) = -β * E j - Real.log (partition E β) :=
        hi.trans hj.symm
      have hmul : -β * E i = -β * E j := by linarith
      exact mul_left_cancel₀ (neg_ne_zero.mpr hβ) hmul
  · rintro (rfl | hflat)
    · apply ProbDist.ext
      intro i
      unfold gibbsDist partition ProbDist.uniform
      simp
    · apply ProbDist.ext
      intro i
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      have hconst : ∀ j : ι, E j = E i₀ := fun j => hflat j i₀
      unfold gibbsDist partition ProbDist.uniform
      simp_rw [hconst]
      simp [Finset.sum_const, Finset.card_univ]
      have hne : Real.exp (-β * E i₀) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hne]

end Gibbs

/-! ## Section 3: Metatime from the First Fold -/

/-- A growing-history whole built from a binary fold alphabet: each step reads the head of the
unexplored tail `ℕ → Bool` and prepends it to the growing past `List Bool`. -/
def growingHistoryWhole : InjectiveWhole (List Bool × (ℕ → Bool)) where
  T p := (p.2 0 :: p.1, fun k => p.2 (k + 1))
  injective := by
    rintro ⟨h₁, f₁⟩ ⟨h₂, f₂⟩ heq
    simp only [Prod.mk.injEq, List.cons.injEq] at heq
    rcases heq with ⟨⟨hf0, hh⟩, hfsucc⟩
    refine Prod.ext hh (funext fun k => ?_)
    cases k with
    | zero => exact hf0
    | succ k => exact congrFun hfsucc k

/-- **The first fold generates metatime (order without a clock):** `growingHistoryWhole` loses
zero distinctions yet carries an intrinsic forward arrow (the empty past `([], _)` has no
preimage). -/
theorem first_fold_creates_metatime :
    Function.Injective growingHistoryWhole.T ∧
    growingHistoryWhole.HasIntrinsicForwardArrow := by
  refine ⟨growingHistoryWhole.injective, fun hsurj => ?_⟩
  obtain ⟨⟨h, f⟩, heq⟩ := hsurj ([], fun _ => false)
  have hnil : f 0 :: h = [] := congrArg Prod.fst heq
  exact List.cons_ne_nil _ _ hnil

end DimensionalUnification.S1
