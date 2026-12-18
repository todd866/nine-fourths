import Unification.Leray.ForceRegularity

/-!
# The forced solution class is inhabited by a non-zero solution

Any smooth, compactly supported, divergence-free field `ψ` on `ℝ³`, held fixed in time, with
pressure `p = 0`, is a forced `Solution` once the force is defined as the residual
`f = (ψ·∇)ψ − ν Δψ`. That force is smooth and vanishes off the support of `ψ`, so it is a
`CompactForce`. Here `ψ = (−∂₂b, ∂₁b, 0)` for a smooth bump `b`, the planar curl of `b`, which is
divergence-free by the symmetry of second derivatives.

**THEOREM** (`exists_forced_solution`). For every `ν > 0` and `T > 0` there is a
`Solution ν T` with a force of compact spatial support whose velocity is not identically zero.
So the hypotheses of `leray_lower_bound_forced_unconditional` and
`navierStokes_emergent_global_forced` (apart from blowup) are met by a non-trivial solution.

**RESTRICTION.** This solution is stationary: its peak speed is constant and it does not blow
up. It shows the forced class is not empty, nothing more. Whether a member of the class blows up
is the content of OpenAI's construction, which is not formalised here.
-/

namespace Unification.Leray

open Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace ForcedExample

/-- A smooth bump on `ℝ³`, equal to `1` on the unit ball and to `0` outside the ball of
radius `2`. -/
def bump : ContDiffBump (0 : Space) := ⟨1, 2, one_pos, one_lt_two⟩

lemma bump_contDiff : ContDiff ℝ ∞ (bump : Space → ℝ) := bump.contDiff

/-- The planar curl of the bump: `ψ = (−∂₂b, ∂₁b, 0)` (coordinates `0, 1, 2`). -/
def ψ (x : Space) : Space := (-dir (bump : Space → ℝ) (e 1) x) • e 0 + dir (bump : Space → ℝ) (e 0) x • e 1

lemma contDiff_ψ : ContDiff ℝ ∞ ψ := by
  have h0 := contDiff_dir bump_contDiff (e 0)
  have h1 := contDiff_dir bump_contDiff (e 1)
  exact (h1.neg.smul contDiff_const).add (h0.smul contDiff_const)

lemma hasCompactSupport_ψ : HasCompactSupport ψ := by
  have h0 := hasCompactSupport_dir (bump.hasCompactSupport) (e 0)
  have h1 := hasCompactSupport_dir (bump.hasCompactSupport) (e 1)
  exact (h1.neg.smul_right).add h0.smul_right

lemma fderiv_ψ (x w : Space) :
    fderiv ℝ ψ x w = (-dir (dir (bump : Space → ℝ) (e 1)) w x) • e 0 +
      dir (dir (bump : Space → ℝ) (e 0)) w x • e 1 := by
  have hd0 : Differentiable ℝ (dir (bump : Space → ℝ) (e 0)) :=
    (contDiff_dir bump_contDiff (e 0)).differentiable (by simp)
  have hd1 : Differentiable ℝ (dir (bump : Space → ℝ) (e 1)) :=
    (contDiff_dir bump_contDiff (e 1)).differentiable (by simp)
  have h := ((hd1 x).hasFDerivAt.neg.smul_const (e 0)).add ((hd0 x).hasFDerivAt.smul_const (e 1))
  have h' : HasFDerivAt ψ ((-fderiv ℝ (dir (bump : Space → ℝ) (e 1)) x).smulRight (e 0) +
      (fderiv ℝ (dir (bump : Space → ℝ) (e 0)) x).smulRight (e 1)) x := h
  rw [h'.fderiv]
  simp [dir]

/-- The residual `(ψ·∇)ψ − ν Δψ`, the force of the example. -/
def force (ν : ℝ) (x : Space) : Space := fderiv ℝ ψ x (ψ x) - ν • lap ψ x

lemma contDiff_lap_ψ : ContDiff ℝ ∞ (lap ψ) := by
  have h : lap ψ = fun y => ∑ i : Fin 3, dir (dir ψ (e i)) (e i) y := by
    funext y; simp only [lap, iteratedFDeriv_two_eq_dir contDiff_ψ]
  rw [h]
  exact ContDiff.sum fun i _ => contDiff_dir (contDiff_dir contDiff_ψ _) _

lemma contDiff_force (ν : ℝ) : ContDiff ℝ ∞ (force ν) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ ψ) := contDiff_ψ.fderiv_right (m := ∞) (by simp)
  exact (hd.clm_apply contDiff_ψ).sub (contDiff_lap_ψ.const_smul ν)

lemma force_eq_zero (ν : ℝ) {x : Space} (hx : x ∉ tsupport ψ) : force ν x = 0 := by
  simp [force, image_eq_zero_of_notMem_tsupport hx, lap_eq_zero_of_notMem hx]

lemma hasCompactSupport_force (ν : ℝ) : HasCompactSupport (force ν) :=
  HasCompactSupport.intro hasCompactSupport_ψ fun _ hx => force_eq_zero ν hx

lemma divergence_ψ (x : Space) :
    ∑ i : Fin 3, inner ℝ (EuclideanSpace.single i (1 : ℝ) : Space)
      (fderiv ℝ ψ x (EuclideanSpace.single i (1 : ℝ))) = 0 := by
  have hc := dir_comm bump_contDiff (e 0) (e 1)
  have hc' := congrFun hc x
  simp only [Fin.sum_univ_three]
  simp only [show (EuclideanSpace.single 0 (1 : ℝ) : Space) = e 0 from rfl,
    show (EuclideanSpace.single 1 (1 : ℝ) : Space) = e 1 from rfl,
    show (EuclideanSpace.single 2 (1 : ℝ) : Space) = e 2 from rfl, fderiv_ψ]
  simp [e, EuclideanSpace.inner_single_left, hc']

lemma exists_ne_zero : ∃ x, ψ x ≠ 0 := by
  have hb : Differentiable ℝ (bump : Space → ℝ) := bump_contDiff.differentiable (by simp)
  have hd0 : ∃ x, dir (bump : Space → ℝ) (e 0) x ≠ 0 := by
    by_contra h
    push Not at h
    set g : ℝ → ℝ := fun s => bump (s • e 0) with hg
    have hgd : ∀ s, HasDerivAt g (fderiv ℝ (bump : Space → ℝ) (s • e 0) ((1 : ℝ) • e 0)) s :=
      fun s => HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => s • e 0)
        (l := (bump : Space → ℝ)) s (hb (s • e 0)).hasFDerivAt
        ((hasDerivAt_id s).smul_const (e 0))
    have hconst := is_const_of_deriv_eq_zero (fun s => (hgd s).differentiableAt)
      (fun s => by rw [(hgd s).deriv, one_smul]; exact h (s • e 0)) 0 3
    have h0 : g 0 = 1 := by
      simp only [hg, zero_smul]
      exact bump.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num [bump]))
    have h3 : g 3 = 0 := by
      simp only [hg]
      refine bump.zero_of_le_dist ?_
      rw [dist_zero_right, norm_smul, PiLp.norm_single]
      norm_num [bump]
    rw [h0, h3] at hconst
    exact one_ne_zero hconst
  obtain ⟨x, hx⟩ := hd0
  refine ⟨x, fun h => hx ?_⟩
  have h1 := congrArg (fun v : Space => v 1) h
  simpa [ψ, e, PiLp.single_apply] using h1

end ForcedExample

open ForcedExample

/-- The example solution: `u(t) = ψ`, `p = 0`, `f(t) = (ψ·∇)ψ − ν Δψ`. -/
def forcedExample {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) : Solution ν T where
  u := fun _ => ψ
  p := fun _ _ => 0
  f := fun _ => force ν
  ν_pos := hν
  T_pos := hT
  u_smooth := (contDiff_ψ.comp contDiff_snd).contDiffOn
  p_smooth := contDiffOn_const
  f_smooth := (contDiff_force ν).comp contDiff_snd
  f_bounded := (contDiff_force ν).continuous.bounded_above_of_compact_support
    (hasCompactSupport_force ν) |>.imp fun _ h _ x => h x
  K := tsupport ψ
  K_compact := hasCompactSupport_ψ
  u_support := fun _ _ _ hx => image_eq_zero_of_notMem_tsupport hx
  divergence_free := fun _ _ x => divergence_ψ x
  navier_stokes := fun t _ x => by
    simp [nsResidual, force, lap, e]

/-- **THEOREM** (the forced class is inhabited). For `ν > 0` and `T > 0` there is a
`Solution ν T` whose force has compact spatial support and whose velocity is not identically
zero. It is stationary and does not blow up. -/
theorem exists_forced_solution {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) :
    ∃ S : Solution ν T, S.CompactForce ∧ ∃ t ∈ Ico 0 T, ∃ x, S.u t x ≠ 0 := by
  refine ⟨forcedExample hν hT, ⟨tsupport ψ, hasCompactSupport_ψ, fun _ _ _ hy =>
    force_eq_zero ν hy⟩, ?_⟩
  obtain ⟨x, hx⟩ := exists_ne_zero
  exact ⟨0, ⟨le_rfl, hT⟩, x, hx⟩

end

end Unification.Leray

#print axioms Unification.Leray.forcedExample
#print axioms Unification.Leray.exists_forced_solution
