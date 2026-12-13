import Unification.PrimeBathArrow

/-!
# Removing the phase reference from a prime-bath readout

A finite cut with arbitrary initial phases can be approximated uniformly
in the real label by a translate of the unshifted cut. Use a second
translate for its perpendicular projection. The translates depend on
the preparation, the cutoff and the accuracy, never on the label.
-/
namespace Unification.RegistrationSpine.PhaseBlind
open TimeInfiniteD TimeLineHull PrimeBathArrow Real Set
noncomputable section
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

def weight (P : ℕ) (p : Nat.Primes) := ‖equalWeights (primeFinset P) p‖ ^ 2
def unitPhase (x : Phase) : ℂ := AddCircle.toCircle x
def signal (P : ℕ) (θ : PrimeTorus) (t : ℝ) :=
  ∑ p ∈ primeFinset P, (weight P p : ℂ) * unitPhase (θ p) * primeMode p t
def quarter (θ : PrimeTorus) : PrimeTorus :=
  fun p => θ p + ((Real.pi / 2 : ℝ) : Phase)

theorem zero (P : ℕ) (t : ℝ) : signal P 0 t = equalCutAmp P t := by
  simp [signal,equalCutAmp,finiteCutAmp,unitPhase,weight]

theorem rotate (P : ℕ) (θ : PrimeTorus) (t : ℝ) :
    signal P (quarter θ) t = signal P θ t * Complex.I := by
  have c : unitPhase ((Real.pi / 2 : ℝ) : Phase) = Complex.I := by
    rw [unitPhase,AddCircle.toCircle_apply_mk,Circle.coe_exp,div_self Real.two_pi_pos.ne',one_mul]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  unfold signal
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  rw [show unitPhase (quarter θ p) =
    unitPhase (θ p) * unitPhase ((Real.pi / 2 : ℝ) : Phase) by
      simp [quarter,unitPhase,AddCircle.toCircle_add],c]
  ring

theorem offset (P : ℕ) (θ : PrimeTorus) {ε : ℝ} (he : 0 < ε) :
    ∃ u ≥ (0:ℝ), ∀ t, ‖equalCutAmp P (t+u) - signal P θ t‖ < ε := by
  let error (x : PrimeTorus) :=
    ∑ p ∈ primeFinset P, weight P p * ‖unitPhase (x p) - unitPhase (θ p)‖
  have ct : Continuous error := by
    apply continuous_finsetSum
    intro p _
    have cp : Continuous (fun x : PrimeTorus => unitPhase (x p)) :=
      continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp (continuous_apply p))
    exact continuous_const.mul (cp.sub continuous_const).norm
  obtain ⟨_,⟨u,hu,rfl⟩,small⟩ := (dense_primeFlow_tail 0).exists_mem_open
    (isOpen_lt ct (continuous_const (y := ε))) ⟨θ,by simpa [error] using he⟩
  refine ⟨u,hu,fun t => lt_of_le_of_lt ?_ (show error (primeFlow u) < ε from small)⟩
  unfold equalCutAmp finiteCutAmp signal error
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro p _
  change ‖(weight P p : ℂ) * primeMode p (t+u) - _‖ ≤ _
  rw [primeMode_add,show unitPhase (primeFlow u p) = primeMode p u from
    (primeMode_eq_toCircle p u).symm]
  rw [show (weight P p : ℂ) * (primeMode p t * primeMode p u) -
      (weight P p : ℂ) * unitPhase (θ p) * primeMode p t =
      (weight P p : ℂ) * (primeMode p u - unitPhase (θ p)) * primeMode p t by ring]
  rw [norm_mul,norm_mul,norm_primeMode,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ weight P p from sq_nonneg _)]

theorem real_test {P : ℕ} (n : 0 < Nat.primeCounting P) (t : ℝ) {a : ℝ} :
    a ≤ |(equalCutAmp P t).re| ↔ a * Nat.primeCounting P ≤ |primeReading P t| := by
  have h : (0:ℝ) < Nat.primeCounting P := by exact_mod_cast n
  rw [equalCutAmp_re,abs_mul,abs_inv,abs_of_pos h,inv_mul_eq_div,le_div_iff₀ h]

theorem projections {P : ℕ} (n : 0 < Nat.primeCounting P) (θ : PrimeTorus)
    {a r : ℝ} (lt : a < r) :
    ∃ u ≥ (0:ℝ), ∃ v ≥ (0:ℝ), ∀ t, 2*r^2 ≤ ‖signal P θ t‖^2 →
      a*Nat.primeCounting P ≤ |primeReading P (t+u)| ∨
      a*Nat.primeCounting P ≤ |primeReading P (t+v)| := by
  obtain ⟨u,hu,one⟩ := offset P θ (sub_pos.mpr lt)
  obtain ⟨v,hv,two⟩ := offset P (quarter θ) (sub_pos.mpr lt)
  refine ⟨u,hu,v,hv,fun t high => ?_⟩
  rw [← real_test n,← real_test n]
  by_contra! small
  have proj {z w : ℂ} (d : ‖z-w‖ < r-a) (b : |z.re| < a) : w.re^2 < r^2 := by
    have l := (Complex.abs_re_le_norm _).trans_lt d
    rw [Complex.sub_re,abs_lt] at l
    rw [abs_lt] at b
    nlinarith
  have x := proj (one t) small.1
  have y := proj (two t) small.2
  rw [rotate,Complex.mul_I_re,neg_sq] at y
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply] at high
  nlinarith

theorem movement {P : ℕ} (n : 0 < Nat.primeCounting P) (θ : PrimeTorus) (s t : ℝ) :
    ‖signal P θ s - signal P θ t‖ ≤ Real.log P * |s-t| := by
  have w : ∑ p ∈ primeFinset P, weight P p = 1 :=
    equalWeights_sum_sq (Finset.card_pos.mp (by rwa [card_primeFinset]))
  unfold signal
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  rw [← one_mul (Real.log P * |s-t|),← w,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p hp
  rw [← mul_sub,norm_mul,norm_mul,unitPhase,Circle.norm_coe,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ weight P p from sq_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have idn : primeMode p s - primeMode p t = primeMode p t * (primeMode p (s-t)-1) := by
    rw [mul_sub,← primeMode_add,show t+(s-t)=s by ring,mul_one]
  rw [idn,norm_mul,norm_primeMode,one_mul]
  apply (norm_exp_I_mul_sub_one_le (Real.log p.val * (s-t))).trans
  rw [abs_mul,abs_of_pos (prime_log_pos p)]
  exact mul_le_mul_of_nonneg_right (Real.log_le_log (by exact_mod_cast p.property.pos)
    (by exact_mod_cast (mem_primeFinset_iff.mp hp))) (abs_nonneg _)

end
end Unification.RegistrationSpine.PhaseBlind
#print axioms Unification.RegistrationSpine.PhaseBlind.zero
#print axioms Unification.RegistrationSpine.PhaseBlind.rotate
#print axioms Unification.RegistrationSpine.PhaseBlind.offset
#print axioms Unification.RegistrationSpine.PhaseBlind.real_test
#print axioms Unification.RegistrationSpine.PhaseBlind.projections
#print axioms Unification.RegistrationSpine.PhaseBlind.movement
