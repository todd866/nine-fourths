import Unification.RegistrationSpine.DetectorSelection
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Free probe directions prevent thermal normalization

A candidate record supplies the entire energy penalty on the accessible
probe space. Reference volume is translation invariant. A positive weight
constant along a nonzero direction cannot have finite total mass there.
No coordinate count or identification of a direction with time is used.
-/
namespace Unification.RegistrationSpine.ThermalStability
open DetectorSelection MeasureTheory Real
noncomputable section

section Shift
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Translating a finite equilibrium cannot strictly raise the mean
of a bounded observable. Take the arctangent of a separating functional. -/
theorem no_shift {w : E → ℝ} (c : Continuous w) (pos : ∀ x, 0 < w x)
    {v : E} (nv : v ≠ 0) (flat : ∀ x, w (x+v) = w x) : ¬ Integrable w μ := by
  intro h
  obtain ⟨l,_,hl⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr nv)
  have up : 0 < l v := by simpa [hl] using norm_pos_iff.mpr nv
  let g := fun x => w x * arctan (l x)
  have cg : Continuous g := c.mul ((continuous_arctan.comp l.continuous))
  have bound (x : E) : ‖arctan (l x)‖ ≤ π/2 := by
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨(neg_pi_div_two_lt_arctan _).le,(arctan_lt_pi_div_two _).le⟩
  have hg : Integrable g μ :=
    h.mul_bdd (continuous_arctan.comp l.continuous).aestronglyMeasurable (Filter.Eventually.of_forall bound)
  have hs : Integrable (fun x => g (x+v)) μ := hg.comp_add_right v
  have diff : ∀ x, 0 < g (x+v) - g x := by
    intro x
    dsimp [g]
    rw [flat,map_add,sub_pos]
    exact mul_lt_mul_of_pos_left (arctan_strictMono (lt_add_of_pos_right _ up)) (pos x)
  have p := integral_pos_of_integrable_nonneg_ne_zero
    ((cg.comp (continuous_id.add (continuous_const (y := v)))).sub cg) (hs.sub hg)
    (fun x => (diff x).le) (diff 0).ne'
  change 0 < ∫ x, g (x+v) - g x ∂μ at p
  rw [integral_sub hs hg,integral_add_right_eq_self g v,sub_self] at p
  exact lt_irrefl _ p

end Shift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {r : E → ℝ}

theorem nonneg (h : Built r) (x : E) : 0 ≤ r x := by
  induction h with
  | one p => exact Complex.normSq_nonneg (p x)
  | add _ _ h k => exact add_nonneg h k

theorem flat_direction (h : Built r) {v : E} (z : r v = 0) (x : E) :
    r (x+v) = r x := by
  induction h with
  | one p =>
    have e : p v = 0 := Complex.normSq_eq_zero.mp z
    simp [intensity,e]
  | @add a b ha hb ia ib =>
    change a v + b v = 0 at z
    have av := nonneg ha v
    have bv := nonneg hb v
    simp only [Pi.add_apply,ia (by linarith),ib (by linarith)]

theorem quadruple (h : Built r) (x : E) : r (x+x) = 4 * r x := by
  induction h with
  | one p =>
    simp only [intensity,map_add,Complex.normSq_apply,Complex.add_re,Complex.add_im]
    ring
  | add _ _ a b => simp only [Pi.add_apply,a,b,mul_add]

variable [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

omit [MeasurableSpace E] [BorelSpace E] in
theorem regular (h : Built r) : Continuous r := by
  induction h with
  | one p => exact Complex.continuous_normSq.comp p.continuous_of_finiteDimensional
  | add _ _ a b => exact a.add b

/-- A strictly positive continuous profile at fixed energy includes
Gibbs weights at any temperature. -/
theorem blind_diverges (h : Built r) (b : Blind r) {w : ℝ → ℝ}
    (c : Continuous w) (p : ∀ a, 0 < w a) : ¬ Integrable (fun x => w (r x)) μ := by
  obtain ⟨v,nv,z⟩ := b
  exact no_shift μ (c.comp (regular h)) (fun x => p _) nv
    (fun x => congrArg w (flat_direction h z x))

end
end Unification.RegistrationSpine.ThermalStability
#print axioms Unification.RegistrationSpine.ThermalStability.no_shift
#print axioms Unification.RegistrationSpine.ThermalStability.nonneg
#print axioms Unification.RegistrationSpine.ThermalStability.flat_direction
#print axioms Unification.RegistrationSpine.ThermalStability.quadruple
#print axioms Unification.RegistrationSpine.ThermalStability.regular
#print axioms Unification.RegistrationSpine.ThermalStability.blind_diverges
