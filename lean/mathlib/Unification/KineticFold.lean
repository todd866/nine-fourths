import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

/-!
# Free particles and loss of a single velocity graph

The projected graph first loses differentiability and then ceases to be
single-valued. The full phase curve stays regular and injective. The
particles pass through one another freely, with no shock selection rule.
-/
namespace Unification.KineticFold
open Real Filter Set Topology
noncomputable section

def speed (a : ℝ) := -sin a
def pos (t a : ℝ) := a - t * sin a
def phase (t a : ℝ) := (pos t a, speed a)
def Graph (t : ℝ) (u : ℝ → ℝ) := ∀ a, u (pos t a) = speed a

theorem ballistic (t a : ℝ) :
    HasDerivAt (fun s => pos s a) (speed a) t ∧ |speed a| ≤ 1 := by
  constructor
  · simpa [pos,speed,Pi.sub_def] using
      (hasDerivAt_const t a).sub ((hasDerivAt_id' t).mul_const (sin a))
  · simpa [speed] using abs_sin_le_one a

theorem position_deriv (t a : ℝ) : HasDerivAt (pos t) (1 - t * cos a) a :=
  (hasDerivAt_id' a).sub ((hasDerivAt_sin a).const_mul t)

theorem speed_deriv (a : ℝ) : HasDerivAt speed (-cos a) a := (hasDerivAt_sin a).neg

theorem recover_label (t a : ℝ) : (phase t a).1 - t * (phase t a).2 = a := by
  simp [phase,pos,speed]

theorem phase_injective (t : ℝ) : Function.Injective (phase t) := by
  intro a b h
  exact (recover_label t a).symm.trans (by rw [h,recover_label])

theorem phase_regular (t a : ℝ) :
    deriv (pos t) a - t * deriv speed a = 1 := by
  rw [(position_deriv t a).deriv,(speed_deriv a).deriv]
  ring

theorem position_zero (t : ℝ) : pos t 0 = 0 := by simp [pos]

theorem separation {t : ℝ} (ht : 0 ≤ t) (a b : ℝ) :
    (1-t) * |a-b| ≤ |pos t a - pos t b| := by
  have h := abs_add_le (pos t a - pos t b) (t * (sin a - sin b))
  rw [show pos t a - pos t b + t * (sin a - sin b) = a-b by unfold pos; ring,
    abs_mul,abs_of_nonneg ht] at h
  linarith [mul_le_mul_of_nonneg_left (abs_sin_sub_sin_le a b) ht]

theorem pre_bijective {t : ℝ} (ht : 0 ≤ t) (h1 : t < 1) : Function.Bijective (pos t) := by
  constructor
  · intro a b h
    have k := separation ht a b
    rw [h,sub_self,abs_zero] at k
    by_contra hn
    exact (not_lt_of_ge k) (mul_pos (by linarith) (abs_pos.mpr (sub_ne_zero.mpr hn)))
  · intro x
    have hc : Continuous (pos t) := continuous_iff_continuousAt.mpr fun a =>
      (position_deriv t a).continuousAt
    have hl : pos t (x-t) ≤ x := by
      unfold pos
      nlinarith [mul_le_mul_of_nonneg_left (neg_one_le_sin (x-t)) ht]
    have hu : x ≤ pos t (x+t) := by
      unfold pos
      nlinarith [mul_le_mul_of_nonneg_left (sin_le_one (x+t)) ht]
    obtain ⟨a,_,ha⟩ := intermediate_value_Icc (show x-t ≤ x+t by linarith)
      hc.continuousOn (show x ∈ Icc _ _ from ⟨hl,hu⟩)
    exact ⟨a,ha⟩

theorem pre_graph {t : ℝ} (ht : 0 ≤ t) (h1 : t < 1) : ∃ u, Graph t u := by
  let e := Equiv.ofBijective (pos t) (pre_bijective ht h1)
  exact ⟨speed ∘ e.symm,fun a => congrArg speed (e.symm_apply_apply a)⟩

theorem pre_slope {t : ℝ} (ht : 0 ≤ t) (h1 : t < 1)
    {u : ℝ → ℝ} (hu : Graph t u) : HasDerivAt u (-1 / (1-t)) 0 := by
  let e := Equiv.ofBijective (pos t) (pre_bijective ht h1)
  have inv (x : ℝ) : pos t (e.symm x) = x := e.apply_symm_apply x
  have zero : e.symm 0 = 0 := (pre_bijective ht h1).1 ((inv _).trans (position_zero t).symm)
  have hc : ContinuousAt e.symm 0 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨(1-t)*ε,mul_pos (by linarith) hε,?_⟩
    intro y hy
    rw [Real.dist_eq] at hy ⊢
    have hk := separation ht (e.symm y) (e.symm 0)
    rw [inv,inv] at hk
    exact lt_of_mul_lt_mul_left (hk.trans_lt hy) (by linarith : 0 ≤ 1-t)
  have hd : HasDerivAt (pos t) (1-t) (e.symm 0) := by
    rw [zero]
    simpa using position_deriv t 0
  have hi := HasDerivAt.of_local_left_inverse hc hd (by linarith) (Eventually.of_forall inv)
  have eu : u = speed ∘ e.symm := funext fun x => by
    simpa only [inv,Function.comp_apply] using hu (e.symm x)
  rw [eu]
  simpa [zero,div_eq_mul_inv] using (speed_deriv (e.symm 0)).comp 0 hi

theorem slope_unbounded (B : ℝ) (hb : 0 < B) :
    ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ ∃ u, Graph t u ∧ deriv u 0 < -B := by
  let t := B/(B+1)
  have ht : 0 ≤ t := by unfold t; positivity
  have h1 : t < 1 := (div_lt_one (by linarith : 0 < B+1)).mpr (by linarith)
  obtain ⟨u,hu⟩ := pre_graph ht h1
  refine ⟨t,ht,h1,u,hu,?_⟩
  rw [(pre_slope ht h1 hu).deriv,show -1 / (1-t) = -(B+1) by unfold t; field_simp; ring]
  linarith

theorem critical {u : ℝ → ℝ} (hu : Graph 1 u) : ¬ DifferentiableAt ℝ u 0 := by
  intro hd
  have h : HasDerivAt u (deriv u 0) (pos 1 0) := by rw [position_zero]; exact hd.hasDerivAt
  have hv := h.comp 0 (position_deriv 1 0)
  rw [show u ∘ pos 1 = speed from funext hu] at hv
  have he := hv.unique (speed_deriv 0)
  norm_num at he

theorem crossing {t : ℝ} (ht : 1 < t) :
    ∃ a : ℝ, 0 < a ∧ pos t a = pos t 0 ∧ speed a ≠ speed 0 := by
  have hd : HasDerivWithinAt (pos t) (1-t) (Ioi 0) 0 := by
    simpa using (position_deriv t 0).hasDerivWithinAt (s := Ioi 0)
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ) ∉ Ioi 0 by simp)).mp hd
  obtain ⟨b,hb,hn⟩ := ((show ∀ᶠ z in 𝓝[>] (0:ℝ), z ∈ Ioo 0 π from Ioo_mem_nhdsGT pi_pos).and
    (hlim.eventually (gt_mem_nhds (by linarith : 1-t < 0)))).exists
  rw [slope_def_field,position_zero,sub_zero,sub_zero] at hn
  have hn' : pos t b < 0 := by simpa only [zero_mul] using (div_lt_iff₀ hb.1).mp hn
  have hc : Continuous (pos t) := continuous_iff_continuousAt.mpr fun a =>
    (position_deriv t a).continuousAt
  have hp : 0 ≤ pos t π := by simpa [pos] using pi_pos.le
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc hb.2.le hc.continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨hn'.le,hp⟩)
  have ha' := hb.1.trans_le ha.1
  refine ⟨a,ha',he.trans (position_zero t).symm,?_⟩
  intro hh
  have eq : phase t a = phase t 0 := Prod.ext (he.trans (position_zero t).symm) hh
  exact ha'.ne' (phase_injective t eq)

theorem no_graph {t : ℝ} (ht : 1 < t) : ¬ ∃ u, Graph t u := by
  obtain ⟨a,_,ha,hv⟩ := crossing ht
  rintro ⟨u,hu⟩
  exact hv ((hu a).symm.trans ((congrArg u ha).trans (hu 0)))
theorem at_one_injective : Function.Injective (pos 1) := by
  suffices StrictMono (pos 1) from this.injective
  intro a b hab
  have h : sin b - sin a < b - a := by
    by_cases h : b-a ≤ 2
    · let m := (b+a)/2
      let r := (b-a)/2
      have hr : 0 < r := by unfold r; linarith
      have hpi := sin_lt (half_pos pi_pos)
      rw [sin_pi_div_two] at hpi
      have hp := sin_pos_of_pos_of_lt_pi hr (by unfold r; linarith)
      have eq : sin b - sin a = 2 * (cos m * sin r) := by
        conv_lhs =>
          rw [show b = m + r by unfold m r; ring,show a = m - r by unfold m r; ring]
        rw [sin_add,sin_sub]; ring
      rw [eq]
      have hu := mul_le_of_le_one_left hp.le (cos_le_one m)
      have hl := sin_lt hr
      change sin r < (b-a)/2 at hl
      linarith
    · linarith [sin_le_one b,neg_one_le_sin a]
  unfold pos
  linarith

/-- At equality the graph still exists, although it has no finite slope. -/
theorem graph_iff {t : ℝ} (ht : 0 ≤ t) : (∃ u, Graph t u) ↔ t ≤ 1 := by
  constructor
  · exact fun h => le_of_not_gt fun hn => no_graph hn h
  · intro h
    rcases h.eq_or_lt with he | hl
    · subst t
      exact ⟨speed ∘ Function.invFun (pos 1),fun a =>
        congrArg speed (Function.leftInverse_invFun at_one_injective a)⟩
    · exact pre_graph ht hl

/-! Two equally weighted streams moving at ±r. The initial density and
momentum do not determine the initial derivative of momentum. -/

def profile (x : ℝ) := 2 + cos x
def density (r t x : ℝ) := (profile (x-r*t) + profile (x+r*t)) / 2
def momentum (r t x : ℝ) := r * (profile (x-r*t) - profile (x+r*t)) / 2
def stress (r t x : ℝ) := r^2 * density r t x

theorem snapshot (r : ℝ) :
    density r 0 = profile ∧ momentum r 0 = 0 ∧ stress r 0 = fun x => r^2 * profile x := by
  have he : density r 0 = profile := by ext x; simp [density]
  refine ⟨he,?_,?_⟩
  · ext x; simp [momentum]
  · ext x; simp [stress, he]

theorem momentum_deriv (r t x : ℝ) : HasDerivAt (fun s => momentum r s x)
    (r^2 * (sin (x-r*t) + sin (x+r*t)) / 2) t := by
  have hm := ((hasDerivAt_const t x).sub ((hasDerivAt_id' t).const_mul r)).cos.const_add 2
  have hp := ((hasDerivAt_const t x).add ((hasDerivAt_id' t).const_mul r)).cos.const_add 2
  convert ((hm.sub hp).const_mul r).div_const 2 using 1
  · simp [momentum,profile]
  · simp only [Pi.sub_apply,Pi.add_apply]; ring

theorem momentum_balance (r t x : ℝ) :
    deriv (fun s => momentum r s x) t = -deriv (stress r t) x := by
  have hm := ((hasDerivAt_id' x).sub_const (r*t)).cos.const_add 2
  have hp := ((hasDerivAt_id' x).add_const (r*t)).cos.const_add 2
  have he : HasDerivAt (stress r t) (r^2 * ((-sin (x-r*t) - sin (x+r*t))/2)) x := by
    convert ((hm.add hp).div_const 2).const_mul (r^2) using 1
    · rfl
    · ring
  rw [(momentum_deriv r t x).deriv,he.deriv]
  ring

theorem no_density_momentum_law :
    ¬ ∃ law : (ℝ → ℝ) → (ℝ → ℝ) → ℝ,
      ∀ r : ℝ, 0 < r → law (density r 0) (momentum r 0) =
        deriv (fun t => momentum r t (π/2)) 0 := by
  rintro ⟨law,h⟩
  have eq (r : ℝ) (hr : 0 < r) : law profile 0 = r^2 := by
    have he := h r hr
    rw [(snapshot r).1,(snapshot r).2.1,(momentum_deriv r 0 (π/2)).deriv] at he
    norm_num at he
    linarith
  have h1 := eq 1 (by norm_num)
  have h2 := eq 2 (by norm_num)
  linarith

end
end Unification.KineticFold

#print axioms Unification.KineticFold.ballistic
#print axioms Unification.KineticFold.position_deriv
#print axioms Unification.KineticFold.speed_deriv
#print axioms Unification.KineticFold.recover_label
#print axioms Unification.KineticFold.phase_injective
#print axioms Unification.KineticFold.phase_regular
#print axioms Unification.KineticFold.position_zero
#print axioms Unification.KineticFold.separation
#print axioms Unification.KineticFold.pre_bijective
#print axioms Unification.KineticFold.pre_graph
#print axioms Unification.KineticFold.pre_slope
#print axioms Unification.KineticFold.slope_unbounded
#print axioms Unification.KineticFold.critical
#print axioms Unification.KineticFold.crossing
#print axioms Unification.KineticFold.no_graph
#print axioms Unification.KineticFold.at_one_injective
#print axioms Unification.KineticFold.graph_iff
#print axioms Unification.KineticFold.snapshot
#print axioms Unification.KineticFold.momentum_deriv
#print axioms Unification.KineticFold.momentum_balance
#print axioms Unification.KineticFold.no_density_momentum_law
