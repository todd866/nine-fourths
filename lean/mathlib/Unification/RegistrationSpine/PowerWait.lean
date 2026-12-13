import Unification.RegistrationSpine.PowerTail

/-!
# Waiting for captured energy at any common phase

Fix a threshold Q and a lower level 2r². Above-threshold samples force
a surrounding interval above the lower level. The average density bound
then limits how often such intervals can cover the line.
-/
namespace Unification.RegistrationSpine.PowerWait
open PhaseBlind PowerTail TimeInfiniteD PrimeBathArrow MeasureTheory Filter Set Real
open scoped Topology
noncomputable section
variable {P : ℕ} {r L d : ℝ}

theorem translate (P : ℕ) (θ : PrimeTorus) (a t : ℝ) :
    signal P (θ + primeFlow a) t = signal P θ (a+t) := by
  unfold signal
  apply Finset.sum_congr rfl
  intro p _
  rw [Pi.add_apply,primeMode_add,primeMode_eq_toCircle p a]
  simp only [unitPhase,AddCircle.toCircle_add,Circle.coe_mul]
  ring

theorem density_floor {S : Set ℝ} (pl : 0 < L) (pd : 0 < d)
    (cover : ∀ a : ℝ, 0 ≤ a → ∃ t ∈ Ioc a (a+L), Icc (t-d) (t+d) ⊆ S) :
    min d (L/2) / L ≤ limsup (occupation S) atTop := by
  have bounded : IsBoundedUnder (· ≤ ·) atTop (occupation S) := by
    apply isBoundedUnder_of_eventually_le (a := (1:ℝ))
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T pt
    rw [occupation,div_le_iff₀ pt,one_mul]
    exact (measureReal_mono (μ := volume) (inter_subset_right (s := S) (t := Icc 0 T))
      (by rw [Real.volume_Icc]; finiteness)).trans (by rw [Real.volume_real_Icc,sub_zero,max_eq_left pt.le])
  apply le_limsup_of_frequently_le _ bounded
  rw [frequently_atTop]
  intro T
  obtain ⟨k,h⟩ := exists_nat_gt (max T 0/L)
  have v := (div_lt_iff₀ pl).mp h
  have pk : 0 < k := by
    by_contra! le
    have e : k = 0 := by omega
    rw [e,Nat.cast_zero,zero_mul] at v
    exact v.not_ge (le_max_right _ _)
  refine ⟨k*L,(le_max_left _ _).trans v.le,(block_density_lower_bound pl pd cover pk).trans ?_⟩
  exact div_le_div_of_nonneg_right
    (measureReal_mono (inter_subset_inter Subset.rfl Ioc_subset_Icc_self) (window _)) (by positivity)

theorem count_pos (hp : 2 ≤ P) : 0 < Nat.primeCounting P := by
  have h : 1 ≤ Nat.primeCounting 2 := primeCounting_two_pow_ge 1
  exact h.trans (Nat.monotone_primeCounting hp)

/-- The slack d is in amplitude units. The high threshold is
(√2 r + d)² in power units. -/
theorem wait_bound (hp : 2 ≤ P) (θ : PrimeTorus) (pr : 0 < r) (pd : 0 < d)
    (small : 4*exp (-(r^2*Nat.primeCounting P)) < 1/2)
    (pl : 0 < L) (cover : ∀ a : ℝ, 0 ≤ a → ∃ t ∈ Ioc a (a+L),
      sqrt 2*r+d ≤ ‖signal P θ t‖) :
    d/4 * (exp (r^2*Nat.primeCounting P) / log P) ≤ L := by
  have lp : 0 < log P := log_pos (by exact_mod_cast (show 1 < P by omega))
  let w := d / log P
  have pw : 0 < w := div_pos pd lp
  have hits (a : ℝ) (ha : 0 ≤ a) :
      ∃ t ∈ Ioc a (a+L), Icc (t-w) (t+w) ⊆ bright P θ r := by
    obtain ⟨t,ht,h⟩ := cover a ha
    refine ⟨t,ht,fun s hs => ?_⟩
    have dif : |t-s| ≤ w := abs_le.mpr ⟨by linarith [hs.2],by linarith [hs.1]⟩
    have mv := (norm_sub_norm_le (signal P θ t) (signal P θ s)).trans
      ((movement (count_pos hp) θ t s).trans (mul_le_mul_of_nonneg_left dif lp.le))
    rw [show log P*w = d from mul_div_cancel₀ d lp.ne'] at mv
    have ge : sqrt 2*r ≤ ‖signal P θ s‖ := by linarith
    show 2*r^2 ≤ ‖signal P θ s‖^2
    simpa only [mul_pow,sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)] using
      pow_le_pow_left₀ (by positivity) ge 2
  have b := (density_floor pl pw hits).trans (power_tail (count_pos hp) θ pr)
  have lt : w ≤ L/2 := by
    by_contra! gt
    rw [min_eq_right gt.le,show L/2/L = 1/2 by field_simp] at b
    exact small.not_ge b
  rw [min_eq_left lt,exp_neg] at b
  unfold w at b
  rw [← div_eq_mul_inv] at b
  have ep := exp_pos (r^2*Nat.primeCounting P)
  field_simp at b ⊢
  linarith

/-- Starting phases and the lower label bound may both depend on P. -/
theorem gaps (pr : 0 < r) (pd : 0 < d) (pl : 0 < L) :
    ∀ᶠ P : ℕ in atTop, ∀ θ : PrimeTorus, ∀ A : ℝ,
      ∃ a ≥ A, ∀ t ∈ Ioc a (a+L), ‖signal P θ t‖ < sqrt 2*r+d := by
  have big : Tendsto (fun P : ℕ => r^2*(Nat.primeCounting P : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting).const_mul_atTop
      (sq_pos_of_pos pr)
  have small := (Real.tendsto_exp_neg_atTop_nhds_zero.comp big).const_mul (4:ℝ)
  rw [mul_zero] at small
  have grow := (tendsto_exp_primeCounting_div_log (sq_pos_of_pos pr)).const_mul_atTop
    (show 0 < d/4 by positivity)
  filter_upwards [eventually_ge_atTop 2,small.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    grow.eventually (eventually_gt_atTop L)] with P hp sm lg
  intro θ A
  by_contra! always
  apply (not_le.mpr lg)
  apply wait_bound hp (θ + primeFlow A) pr pd sm pl
  intro a ha
  obtain ⟨t,ht,h⟩ := always (A+a) (by linarith)
  exact ⟨t-A,⟨by linarith [ht.1],by linarith [ht.2]⟩,by
    rw [translate,show A+(t-A)=t by ring]; exact h⟩

end
end Unification.RegistrationSpine.PowerWait
#print axioms Unification.RegistrationSpine.PowerWait.translate
#print axioms Unification.RegistrationSpine.PowerWait.density_floor
#print axioms Unification.RegistrationSpine.PowerWait.count_pos
#print axioms Unification.RegistrationSpine.PowerWait.wait_bound
#print axioms Unification.RegistrationSpine.PowerWait.gaps
