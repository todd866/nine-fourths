import Unification.Leray.DuhamelForced

/-!
# A force with compact spatial support, and its derivatives

The force class of the forced Leray bound. `Solution.CompactForce` says that one compact set `L`
holds the spatial support of every force slice `f(s)`, `0 < s < T`. OpenAI's force has compact
support in space-time (`CompactPositiveTimeSupport` in its `R3/ProblemStatement.lean`), so it is
in this class (`compactForce_of_hasCompactSupport`).

For such a force this module bounds, uniformly in `s ∈ (0, T)`, the field
`forceGradDiv s = ∇(∇·f(s))` that carries the gradient part of the force:

**THEOREM** (`continuous_forceGradDiv_joint`). `(s, y) ↦ ∇(∇·f(s))(y)` is continuous on `ℝ × ℝ³`:
spatial derivatives of a jointly `C^∞` map are jointly `C^∞` (`ContDiff.fderiv`).

**THEOREM** (`exists_bound_forceGradDiv`). There is `A ≥ 0` with `‖∇(∇·f(s))(y)‖ ≤ A` for all
`s ∈ (0, T)` and all `y`, and the field vanishes off `L`. The supremum is taken over the compact
set `[0, T] × L`.
-/

namespace Unification.Leray

open MeasureTheory Set Real Filter
open scoped ContDiff Topology

noncomputable section

namespace Solution

variable {ν T : ℝ} (S : Solution ν T)

/-- The force has compact spatial support, uniformly for `s ∈ (0, T)`. -/
def CompactForce : Prop :=
  ∃ L : Set Space, IsCompact L ∧ ∀ s ∈ Ioo 0 T, ∀ y ∉ L, S.f s y = 0

/-- **THEOREM**. A force with compact support in space-time (OpenAI's class) is a
`CompactForce`. -/
theorem compactForce_of_hasCompactSupport
    (h : HasCompactSupport fun z : ℝ × Space => S.f z.1 z.2) : S.CompactForce := by
  refine ⟨Prod.snd '' tsupport (fun z : ℝ × Space => S.f z.1 z.2), h.isCompact.image
    continuous_snd, fun s _ y hy => ?_⟩
  by_contra hne
  exact hy ⟨(s, y), subset_tsupport _ hne, rfl⟩

/-- `f(s)` is `C^∞` in space. -/
lemma fslice_contDiff (s : ℝ) : ContDiff ℝ ∞ (S.f s) :=
  S.f_smooth.comp (contDiff_const.prodMk contDiff_id)

/-- The field `∇(∇·f(s))`. -/
def forceGradDiv (s : ℝ) (y : Space) : Space := gradient (div (S.f s)) y

lemma div_eq_sum (V : Space → Space) (y : Space) :
    div V y = ∑ i : Fin 3, coord i (fderiv ℝ V y (e i)) := rfl

/-- `∇·f(s)` is `C^∞` in space. -/
lemma contDiff_div_fslice (s : ℝ) : ContDiff ℝ ∞ (div (S.f s)) := by
  have h : div (S.f s) = fun y => ∑ i : Fin 3, coord i (fderiv ℝ (S.f s) y (e i)) :=
    funext (div_eq_sum _)
  rw [h]
  have hd : ContDiff ℝ ∞ (fun y => fderiv ℝ (S.f s) y) :=
    (S.fslice_contDiff s).fderiv_right (m := ∞) (by simp)
  refine ContDiff.sum fun i _ => ?_
  exact (innerSL ℝ (e i)).contDiff.comp (hd.clm_apply contDiff_const)

/-- `(s, y) ↦ ∇·f(s)(y)` is jointly `C^∞`. -/
lemma contDiff_div_joint : ContDiff ℝ ∞ (fun z : ℝ × Space => div (S.f z.1) z.2) := by
  have hf : ContDiff ℝ ∞ (Function.uncurry fun (z : ℝ × Space) (w : Space) => S.f z.1 w) := by
    have : (Function.uncurry fun (z : ℝ × Space) (w : Space) => S.f z.1 w) =
        (fun z : ℝ × Space => S.f z.1 z.2) ∘ (fun q : (ℝ × Space) × Space => (q.1.1, q.2)) := by
      funext q; rfl
    rw [this]
    exact S.f_smooth.comp (by fun_prop)
  have hd : ContDiff ℝ ∞ (fun z : ℝ × Space => fderiv ℝ (S.f z.1) z.2) :=
    hf.fderiv (g := Prod.snd) contDiff_snd (by simp)
  have h : (fun z : ℝ × Space => div (S.f z.1) z.2) =
      fun z => ∑ i : Fin 3, coord i (fderiv ℝ (S.f z.1) z.2 (e i)) := funext fun _ => rfl
  rw [h]
  refine ContDiff.sum fun i _ => ?_
  exact (innerSL ℝ (e i)).contDiff.comp (hd.clm_apply contDiff_const)

/-- **THEOREM**. `(s, y) ↦ ∇(∇·f(s))(y)` is continuous. -/
theorem continuous_forceGradDiv_joint :
    Continuous (fun z : ℝ × Space => S.forceGradDiv z.1 z.2) := by
  have hf : ContDiff ℝ ∞ (Function.uncurry fun (z : ℝ × Space) (w : Space) => div (S.f z.1) w) := by
    have : (Function.uncurry fun (z : ℝ × Space) (w : Space) => div (S.f z.1) w) =
        (fun z : ℝ × Space => div (S.f z.1) z.2) ∘
          (fun q : (ℝ × Space) × Space => (q.1.1, q.2)) := by
      funext q; rfl
    rw [this]
    exact S.contDiff_div_joint.comp (by fun_prop)
  have hd : ContDiff ℝ ∞ (fun z : ℝ × Space => fderiv ℝ (div (S.f z.1)) z.2) :=
    hf.fderiv (g := Prod.snd) contDiff_snd (by simp)
  have h : (fun z : ℝ × Space => S.forceGradDiv z.1 z.2) =
      fun z => (InnerProductSpace.toDual ℝ Space).symm (fderiv ℝ (div (S.f z.1)) z.2) :=
    funext fun _ => rfl
  rw [h]
  exact (InnerProductSpace.toDual ℝ Space).symm.continuous.comp hd.continuous

lemma continuous_forceGradDiv (s : ℝ) : Continuous (S.forceGradDiv s) := by
  have h := S.continuous_forceGradDiv_joint.comp
    (continuous_const.prodMk continuous_id : Continuous fun y : Space => (s, y))
  exact h

variable {S}

lemma tsupport_fslice_subset {L : Set Space} (hL : IsCompact L)
    (hfL : ∀ s ∈ Ioo 0 T, ∀ y ∉ L, S.f s y = 0) {s : ℝ} (hs : s ∈ Ioo 0 T) :
    tsupport (S.f s) ⊆ L :=
  closure_minimal (fun y hy => by_contra fun hyL => hy (hfL s hs y hyL)) hL.isClosed

lemma div_fslice_eq_zero {L : Set Space} (hL : IsCompact L)
    (hfL : ∀ s ∈ Ioo 0 T, ∀ y ∉ L, S.f s y = 0) {s : ℝ} (hs : s ∈ Ioo 0 T) {y : Space}
    (hy : y ∉ L) : div (S.f s) y = 0 := by
  have h : fderiv ℝ (S.f s) y = 0 :=
    fderiv_of_notMem_tsupport (𝕜 := ℝ) fun h => hy (tsupport_fslice_subset hL hfL hs h)
  simp [div_eq_sum, h]

lemma tsupport_div_fslice_subset {L : Set Space} (hL : IsCompact L)
    (hfL : ∀ s ∈ Ioo 0 T, ∀ y ∉ L, S.f s y = 0) {s : ℝ} (hs : s ∈ Ioo 0 T) :
    tsupport (div (S.f s)) ⊆ L :=
  closure_minimal (fun _ hy => by_contra fun hyL => hy (div_fslice_eq_zero hL hfL hs hyL))
    hL.isClosed

lemma forceGradDiv_eq_zero {L : Set Space} (hL : IsCompact L)
    (hfL : ∀ s ∈ Ioo 0 T, ∀ y ∉ L, S.f s y = 0) {s : ℝ} (hs : s ∈ Ioo 0 T) {y : Space}
    (hy : y ∉ L) : S.forceGradDiv s y = 0 := by
  have h : fderiv ℝ (div (S.f s)) y = 0 :=
    fderiv_of_notMem_tsupport (𝕜 := ℝ) fun h => hy (tsupport_div_fslice_subset hL hfL hs h)
  simp [forceGradDiv, gradient, h]

/-- **THEOREM**. `‖∇(∇·f(s))(y)‖ ≤ A` for all `s ∈ (0, T)` and `y`. -/
theorem exists_bound_forceGradDiv {L : Set Space} (hL : IsCompact L)
    (hfL : ∀ s ∈ Ioo 0 T, ∀ y ∉ L, S.f s y = 0) :
    ∃ A, 0 ≤ A ∧ ∀ s ∈ Ioo 0 T, ∀ y, ‖S.forceGradDiv s y‖ ≤ A := by
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).prod hL |>.exists_bound_of_continuousOn
    S.continuous_forceGradDiv_joint.continuousOn
  refine ⟨max A 0, le_max_right _ _, fun s hs y => ?_⟩
  by_cases hy : y ∈ L
  · exact (hA (s, y) ⟨Ioo_subset_Icc_self hs, hy⟩).trans (le_max_left _ _)
  · rw [forceGradDiv_eq_zero hL hfL hs hy, norm_zero]
    exact le_max_right _ _

end Solution

end

end Unification.Leray

#print axioms Unification.Leray.Solution.compactForce_of_hasCompactSupport
#print axioms Unification.Leray.Solution.continuous_forceGradDiv_joint
#print axioms Unification.Leray.Solution.exists_bound_forceGradDiv
