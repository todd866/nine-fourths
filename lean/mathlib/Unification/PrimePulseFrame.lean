import Unification.PrimeFolding
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Lifted phase coordinates and partners for the prime preparation

Only the prime coordinates participate. We work in a fixed phase chart
of width π/2 at each prime. Its origin includes the static gauge.
-/

noncomputable section
namespace Unification.PrimeTransport.Exchange

open PrimeOrbitStates ChannelBound Real

variable {d : ℕ} [NeZero d]

def partner (d : ℕ) [NeZero d] (f : ℤ → ℤ) (n : ℕ) : ℕ :=
  if hp : n.Prime then
    let ji := (slots d).symm ⟨n,hp⟩
    (slots d (f ji.1,ji.2)).val
  else n

def liftPhase (x : CubeRecord d) (n : ℕ) : ℝ :=
  if hp : n.Prime then
    let ji := (slots d).symm ⟨n,hp⟩
    arccos (x ji.1 ji.2).val
  else 0

def frame (d : ℕ) [NeZero d] (a : ℝ) (n : ℕ) : ℂ :=
  if hp : n.Prime then
    let ji := (slots d).symm ⟨n,hp⟩
    gauge a ji.1 ji.2
  else 1

theorem partner_slot (f : ℤ → ℤ) (j : ℤ) (i : Fin d) :
    partner d f (slots d (j,i)).val = (slots d (f j,i)).val := by
  have hs : (slots d).symm ⟨(slots d (j,i)).val, (slots d (j,i)).property⟩ = (j,i) :=
    (slots d).symm_apply_apply _
  simp only [partner, dite_eq_left (slots d (j,i)).property, hs]

theorem partner_involutive (d : ℕ) [NeZero d] {f : ℤ → ℤ} (hf : Function.Involutive f) :
    Function.Involutive (partner d f) := by
  intro n
  by_cases hp : n.Prime
  · obtain ⟨⟨j,i⟩,he⟩ := (slots d).surjective ⟨n,hp⟩
    have hval : (slots d (j,i)).val = n := congrArg Subtype.val he
    rw [← hval, partner_slot, partner_slot, hf j]
  · simp only [partner, dite_eq_right hp]

theorem lift_slot (x : CubeRecord d) (j : ℤ) (i : Fin d) :
    liftPhase x (slots d (j,i)).val = arccos (x j i).val := by
  have hs : (slots d).symm ⟨(slots d (j,i)).val, (slots d (j,i)).property⟩ = (j,i) :=
    (slots d).symm_apply_apply _
  simp only [liftPhase, dite_eq_left (slots d (j,i)).property, hs]

theorem lift_range (x : CubeRecord d) (n : ℕ) : liftPhase x n ∈ Set.Icc 0 (π/2) := by
  by_cases hp : n.Prime
  · simp only [liftPhase, dite_eq_left hp]
    exact ⟨arccos_nonneg _, arccos_le_pi_div_two.mpr (x _ _).property.1⟩
  · simp only [liftPhase, dite_eq_right hp]
    exact ⟨le_rfl, by positivity⟩

theorem lift_reindex (f : ℤ → ℤ) (x : CubeRecord d) (n : ℕ) :
    liftPhase (reindex f x) n = liftPhase x (partner d f n) := by
  by_cases hp : n.Prime
  · obtain ⟨⟨j,i⟩,he⟩ := (slots d).surjective ⟨n,hp⟩
    have hval : (slots d (j,i)).val = n := congrArg Subtype.val he
    rw [← hval, partner_slot, lift_slot, lift_slot]
    rfl
  · simp only [partner, liftPhase, dite_eq_right hp]

theorem lift_continuous (d : ℕ) [NeZero d] (n : ℕ) :
    Continuous (fun x : CubeRecord d => liftPhase x n) := by
  by_cases hp : n.Prime
  · simp only [liftPhase, dite_eq_left hp]
    exact continuous_arccos.comp (continuous_subtype_val.comp
      ((continuous_apply _).comp (continuous_apply _)))
  · simp only [liftPhase, dite_eq_right hp]
    exact continuous_const

theorem frame_unit (d : ℕ) [NeZero d] (a : ℝ) (n : ℕ) : ‖frame d a n‖ = 1 := by
  by_cases hp : n.Prime
  · simp only [frame, dite_eq_left hp, gauge_unit]
  · simp only [frame, dite_eq_right hp, norm_one]

theorem exp_lift (a : ℝ) (x : CubeRecord d) (n : ℕ) :
    frame d a n * Complex.exp (liftPhase x n * Complex.I) = phase a x n := by
  have he (y : Set.Icc (0 : ℝ) 1) :
      Complex.exp ((arccos y.val : ℂ) * Complex.I) = turn y := by
    rw [Complex.exp_ofReal_mul_I, cos_arccos (by linarith [y.property.1]) y.property.2,
      sin_arccos]
    rfl
  by_cases hp : n.Prime
  · simp only [frame, liftPhase, phase, dite_eq_left hp, he]
  · simp [frame, liftPhase, phase, hp]

theorem weight_slot_pos (σ : ℝ) (j : ℤ) (i : Fin d) :
    0 < weight σ (slots d (j,i)).val := by
  have hp := (slots d (j,i)).property
  rw [weight, ArithmeticFunction.vonMangoldt_apply_prime hp]
  have h : (1 : ℝ) < (slots d (j,i)).val := by exact_mod_cast hp.one_lt
  exact div_pos (log_pos h) (rpow_pos_of_pos (zero_lt_one.trans h) _)

end Unification.PrimeTransport.Exchange

#print axioms Unification.PrimeTransport.Exchange.partner_slot
#print axioms Unification.PrimeTransport.Exchange.partner_involutive
#print axioms Unification.PrimeTransport.Exchange.lift_slot
#print axioms Unification.PrimeTransport.Exchange.lift_range
#print axioms Unification.PrimeTransport.Exchange.lift_reindex
#print axioms Unification.PrimeTransport.Exchange.lift_continuous
#print axioms Unification.PrimeTransport.Exchange.frame_unit
#print axioms Unification.PrimeTransport.Exchange.exp_lift
#print axioms Unification.PrimeTransport.Exchange.weight_slot_pos
