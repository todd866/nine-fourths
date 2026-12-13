import Unification.RegistrationSpine.ThermalShape

/-!
# When does a common penalty profile have Gibbs form?

Only the nonnegative half-line is sampled. Combining two contributions
adds their intensities. Requiring their relative weights to multiply is
an additional assumption. No time parameter enters this comparison.
-/
namespace Unification.RegistrationSpine.ThermalProduct
open ThermalShape ThermalInterval ThermalBackground RecordCone DetectorCone Real
noncomputable section

structure Multiplicative (w : ℝ → ℝ) : Prop where
  cont : Continuous w
  pos : ∀ t, 0 < w t
  suppress : w 1 < 1
  product : ∀ x y, 0 ≤ x → 0 ≤ y → w (x+y) = w x * w y

variable {w : ℝ → ℝ}

theorem gibbs (h : Multiplicative w) :
    0 < -log (w 1) ∧ ∀ x, 0 ≤ x → w x = exp (-(-log (w 1))*x) := by
  have unit : w 0 = 1 := by
    have a := h.product 0 0 le_rfl le_rfl
    rw [add_zero] at a
    exact mul_left_cancel₀ (h.pos 0).ne' (a.symm.trans (mul_one _).symm)
  let l (x : ℝ) := log (w (max x 0)) - log (w (max (-x) 0))
  have lpos (x : ℝ) (hx : 0 ≤ x) : l x = log (w x) := by
    simp [l,max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),unit]
  have side (x : ℝ) : max x 0 - max (-x) 0 = x := by
    rcases le_total 0 x with a|a
    · rw [max_eq_left a,max_eq_right (neg_nonpos.mpr a),sub_zero]
    rw [max_eq_right a,max_eq_left (neg_nonneg.mpr a),zero_sub,neg_neg]
  have add (x y : ℝ) : l (x+y) = l x + l y := by
    have eq : max (x+y) 0 + (max (-x) 0 + max (-y) 0) =
        max (-(x+y)) 0 + (max x 0 + max y 0) := by linarith [side x,side y,side (x+y)]
    have a := congrArg (fun z => log (w z)) eq
    have last (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
        log (w (s+t)) = log (w s) + log (w t) := by
      rw [h.product s t hs ht,log_mul (h.pos s).ne' (h.pos t).ne']
    rw [last _ _ (le_max_right _ _) (add_nonneg (le_max_right _ _) (le_max_right _ _)),
      last _ _ (le_max_right _ _) (le_max_right _ _),
      last _ _ (le_max_right _ _) (add_nonneg (le_max_right _ _) (le_max_right _ _)),
      last _ _ (le_max_right _ _) (le_max_right _ _)] at a
    unfold l
    linarith
  have cl : Continuous l :=
    (h.cont.comp (continuous_id.max continuous_const)).log (fun x => (h.pos _).ne') |>.sub
      ((h.cont.comp (continuous_id.neg.max continuous_const)).log (fun x => (h.pos _).ne'))
  refine ⟨neg_pos.mpr (log_neg (h.pos _) h.suppress),fun x hx => ?_⟩
  have a : l (x*1) = x*l 1 := map_real_smul (AddMonoidHom.mk' l add) cl x 1
  rw [mul_one,lpos x hx,lpos 1 zero_le_one] at a
  rw [neg_neg,mul_comm,← a,exp_log (h.pos x)]

theorem normalizer_eq (h : Multiplicative w) {v : V} (hv : Generated v) :
    normalizer w v = Z (-log (w 1)) v := by
  have e : (fun x => w (energy v x)) = weight (-log (w 1)) v := by
    funext x
    exact (gibbs h).2 _ (ThermalStability.nonneg (builds frame hv) x)
  exact congrArg (fun f : Plane → ℝ => ∫ x, f x) e

theorem profile (h : Multiplicative w) : Profile w := by
  have t := balanced_trap (by norm_num : (0:ℝ) < 1)
  have b := (gibbs h).1
  refine ⟨h.cont,h.pos,?_⟩
  rw [normalizer_eq h t.feasible,(ThermalInterval.partition t.feasible t.interior b).2]
  have g := t.interior
  positivity

end
end Unification.RegistrationSpine.ThermalProduct
#print axioms Unification.RegistrationSpine.ThermalProduct.gibbs
#print axioms Unification.RegistrationSpine.ThermalProduct.normalizer_eq
#print axioms Unification.RegistrationSpine.ThermalProduct.profile
