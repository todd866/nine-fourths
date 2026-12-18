import Unification.Leray.KernelIdentities
import Unification.Leray.Solution

/-!
# Regularity of a `Solution` for the Duhamel formula

For `S : Solution ν T` and `s ∈ (0, T)`:

* `slice_contDiff`, `pslice_contDiff`: `u(s)` and `p(s)` are `C^∞` in space (also at `s = 0`
  for `u`).
* `ut s y`, the time derivative `∂ₛu(s, y)`: `hasDerivAt_ut`, its joint continuity on
  `(0, T) × ℝ³` (`continuousOn_ut`), and `ut = 0` off the support set `K` (`ut_eq_zero`).
* `hasCompactSupport_slice`, `div_slice`: `u(s)` has compact support and `∇·u(s) = 0`.
* `gradient_p_eq`: the Navier–Stokes equation solved for the pressure gradient,
  `∇p = f − ∂ₛu − (u·∇)u + νΔu`.
-/

namespace Unification.Leray

open MeasureTheory Set Real Filter
open scoped ContDiff Topology

noncomputable section

namespace Solution

variable {ν T : ℝ} (S : Solution ν T)

lemma Ioo_prod_subset : Ioo 0 T ×ˢ (univ : Set Space) ⊆ Ico 0 T ×ˢ univ :=
  prod_mono Ioo_subset_Ico_self subset_rfl

lemma isOpen_Ioo_prod : IsOpen (Ioo 0 T ×ˢ (univ : Set Space)) := isOpen_Ioo.prod isOpen_univ

/-- `u(s)` is `C^∞` in space for `s ∈ [0, T)`. -/
lemma slice_contDiff {s : ℝ} (hs : s ∈ Ico 0 T) : ContDiff ℝ ∞ (S.u s) := by
  have h := S.u_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (s := univ) (fun y _ => ⟨hs, trivial⟩)
  exact contDiffOn_univ.mp h

/-- `p(s)` is `C^∞` in space for `s ∈ [0, T)`. -/
lemma pslice_contDiff {s : ℝ} (hs : s ∈ Ico 0 T) : ContDiff ℝ ∞ (S.p s) := by
  have h := S.p_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (s := univ) (fun y _ => ⟨hs, trivial⟩)
  exact contDiffOn_univ.mp h

lemma hasCompactSupport_slice {s : ℝ} (hs : s ∈ Ico 0 T) : HasCompactSupport (S.u s) :=
  HasCompactSupport.intro S.K_compact (S.u_support s hs)

lemma div_slice {s : ℝ} (hs : s ∈ Ico 0 T) (y : Space) : div (S.u s) y = 0 :=
  S.divergence_free s hs y

/-- The time derivative `∂ₛu(s, y)`, the derivative of the joint map in the direction `(1, 0)`. -/
def ut (s : ℝ) (y : Space) : Space :=
  fderiv ℝ (fun z : ℝ × Space => S.u z.1 z.2) (s, y) (1, 0)

lemma contDiffAt_joint {s : ℝ} (hs : s ∈ Ioo 0 T) (y : Space) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Space => S.u z.1 z.2) (s, y) :=
  (S.u_smooth.mono Ioo_prod_subset).contDiffAt (isOpen_Ioo_prod.mem_nhds ⟨hs, trivial⟩)

/-- **THEOREM**. `∂ₛu(s, y) = ut s y` for `s ∈ (0, T)`. -/
theorem hasDerivAt_ut {s : ℝ} (hs : s ∈ Ioo 0 T) (y : Space) :
    HasDerivAt (fun τ => S.u τ y) (S.ut s y) s := by
  have hd := ((S.contDiffAt_joint hs y).differentiableAt (by simp)).hasFDerivAt
  have hp : HasDerivAt (fun τ : ℝ => (τ, y)) ((1 : ℝ), (0 : Space)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
  exact hd.comp_hasDerivAt s hp

/-- `ut` is continuous on `(0, T) × ℝ³`. -/
theorem continuousOn_ut :
    ContinuousOn (fun z : ℝ × Space => S.ut z.1 z.2) (Ioo 0 T ×ˢ univ) := by
  have h := ((S.u_smooth.mono Ioo_prod_subset).continuousOn_fderiv_of_isOpen isOpen_Ioo_prod
    (by simp)).clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : Space))))
  exact h

lemma continuousOn_u_Ioo :
    ContinuousOn (fun z : ℝ × Space => S.u z.1 z.2) (Ioo 0 T ×ˢ univ) :=
  S.u_continuousOn.mono Ioo_prod_subset

/-- `ut = 0` off `K`. -/
theorem ut_eq_zero {s : ℝ} (hs : s ∈ Ioo 0 T) {y : Space} (hy : y ∉ S.K) : S.ut s y = 0 := by
  refine (S.hasDerivAt_ut hs y).unique ((hasDerivAt_const s (0 : Space)).congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with τ hτ
  exact S.u_support τ (Ioo_subset_Ico_self hτ) y hy

lemma ut_slice_continuous {s : ℝ} (hs : s ∈ Ioo 0 T) : Continuous (S.ut s) :=
  continuous_slice_of_continuousOn S.continuousOn_ut hs

lemma hasCompactSupport_ut {s : ℝ} (hs : s ∈ Ioo 0 T) : HasCompactSupport (S.ut s) :=
  HasCompactSupport.intro S.K_compact fun _ hy => S.ut_eq_zero hs hy

/-- **THEOREM** (the pressure gradient from the equation). For `s ∈ (0, T)`,
`∇p(s) = f(s) − ∂ₛu − (u·∇)u + ν Δu`. -/
theorem gradient_p_eq {s : ℝ} (hs : s ∈ Ioo 0 T) (y : Space) :
    gradient (S.p s) y =
      S.f s y - S.ut s y - fderiv ℝ (S.u s) y (S.u s y) + ν • lap (S.u s) y := by
  have h := S.navier_stokes s hs y
  unfold nsResidual at h
  rw [(S.hasDerivAt_ut hs y).deriv] at h
  rw [← h]
  simp only [lap, e]
  abel

end Solution

end

end Unification.Leray

#print axioms Unification.Leray.Solution.hasDerivAt_ut
#print axioms Unification.Leray.Solution.continuousOn_ut
#print axioms Unification.Leray.Solution.ut_eq_zero
#print axioms Unification.Leray.Solution.gradient_p_eq
