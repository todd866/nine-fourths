import Unification.RegistrationSpine.CaptureResolution

/-!
# A relative-phase memory coupled to the common receiver

Fix the middle unit phasor as the phase reference. Two links compare
with it, a third compares against an inverted copy. The common receiver
supplies a second comparison on each ordinary link. Unit amplitudes
and the inverted link are explicit model choices.
-/
namespace Unification.RegistrationSpine.PhaseMemory
open Real
noncomputable section

abbrev State := ℂ × ℂ
def Valid (x : State) := Complex.normSq x.1 = 1 ∧ Complex.normSq x.2 = 1
def side (x : State) := x.1.im
def link (m a : ℂ) := Complex.normSq (a - 1) + Complex.normSq (m*a - m)
def coupled (m : ℂ) (x : State) :=
  link m x.1 + link m x.2 + Complex.normSq (x.1 + x.2)
def energy (q : ℝ) (x : State) :=
  (1+q)*(Complex.normSq (x.1 - 1) + Complex.normSq (x.2 - 1)) + Complex.normSq (x.1 + x.2)
def base (q : ℝ) := 4*(1+q) - (1+q)^2
def excess (q : ℝ) (x : State) := Complex.normSq (x.1 + x.2 - ((1+q:ℝ):ℂ))
def barrier (q : ℝ) := (1-q)^2
def height (q : ℝ) := sqrt (1 - ((1+q)/2)^2)
def pair (a b : ℝ) : State := (⟨a,b⟩,⟨a,-b⟩)
def well (q : ℝ) (b : Bool) := pair ((1+q)/2) (if b then height q else -height q)

theorem receiver (m : ℂ) (x : State) : coupled m x = energy (Complex.normSq m) x := by
  have e (a : ℂ) : m*a-m = m*(a-1) := by ring
  simp only [coupled,link,energy,e,Complex.normSq_mul]
  ring

theorem square {x : State} (h : Valid x) (q : ℝ) :
    energy q x = base q + excess q x := by
  obtain ⟨a,b⟩ := h
  simp [energy,base,excess,Complex.normSq_apply] at a b ⊢
  linear_combination (1+q)*a + (1+q)*b

theorem height_sq {q : ℝ} (l : 0 ≤ q) (u : q ≤ 1) :
    height q ^ 2 = 1 - ((1+q)/2)^2 := by
  apply sq_sqrt
  nlinarith

theorem distinct {q : ℝ} (l : 0 ≤ q) (u : q < 1) :
    side (well q false) < 0 ∧ 0 < side (well q true) := by
  have h : 0 < height q := sqrt_pos.mpr (by nlinarith)
  exact ⟨neg_neg_of_pos h,h⟩

theorem valid_pair {a b : ℝ} (h : a^2+b^2 = 1) : Valid (pair a b) := by
  simp [Valid,pair,Complex.normSq_apply,← sq,h]

theorem well_valid {q : ℝ} (l : 0 ≤ q) (u : q ≤ 1) (b : Bool) : Valid (well q b) := by
  apply valid_pair
  cases b <;> simp [height_sq l u]

theorem well_cost (q : ℝ) (b : Bool) : excess q (well q b) = 0 := by
  rw [excess,Complex.normSq_eq_zero]
  apply Complex.ext <;> simp [well,pair]

theorem ground {q : ℝ} (l : 0 ≤ q) (u : q ≤ 1) {x : State} (h : Valid x) :
    energy q x = base q ↔ ∃ b, x = well q b := by
  rw [square h,add_eq_left]
  constructor
  · intro z
    rw [excess,Complex.normSq_eq_zero,sub_eq_zero] at z
    have r := congrArg Complex.re z
    have i := congrArg Complex.im z
    simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im] at r i
    obtain ⟨a,b⟩ := h
    rw [Complex.normSq_apply] at a b
    have eq : (1+q)*(x.1.re-x.2.re) = 0 := by
      linear_combination a - b - (x.1.im-x.2.im)*i - (x.1.re-x.2.re)*r
    have same := (mul_eq_zero.mp eq).resolve_left (by linarith)
    have re : x.1.re = (1+q)/2 := by linarith
    have im : x.1.im ^ 2 = height q ^ 2 := by
      rw [height_sq l u,← re]
      nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp im with pos|neg
    · refine ⟨true,?_⟩
      apply Prod.ext <;> apply Complex.ext <;> simp [well,pair] <;> linarith
    refine ⟨false,?_⟩
    apply Prod.ext <;> apply Complex.ext <;> simp [well,pair] <;> linarith
  rintro ⟨b,rfl⟩
  exact well_cost q b

theorem merge (b : Bool) : well 1 b = (1,1) := by
  apply Prod.ext <;> apply Complex.ext <;> norm_num [well,pair,height]

/-- Control with no inverted comparison. -/
theorem ordinary (m : ℂ) (x : State) :
    link m x.1 + link m x.2 + Complex.normSq (x.1-x.2) = 0 ↔ x = (1,1) := by
  constructor
  · intro z
    have a (y : ℂ) : Complex.normSq (y-1) ≤ link m y :=
      le_add_of_nonneg_right (Complex.normSq_nonneg _)
    have b (y : ℂ) : 0 ≤ link m y := (Complex.normSq_nonneg _).trans (a y)
    apply Prod.ext <;> apply sub_eq_zero.mp <;> apply Complex.normSq_eq_zero.mp
    · exact le_antisymm (by change Complex.normSq (x.1-1) ≤ 0; linarith [a x.1,b x.2,Complex.normSq_nonneg (x.1-x.2)])
        (Complex.normSq_nonneg _)
    exact le_antisymm (by change Complex.normSq (x.2-1) ≤ 0; linarith [a x.2,b x.1,Complex.normSq_nonneg (x.1-x.2)])
      (Complex.normSq_nonneg _)
  rintro rfl
  simp [link]

end
end Unification.RegistrationSpine.PhaseMemory
#print axioms Unification.RegistrationSpine.PhaseMemory.receiver
#print axioms Unification.RegistrationSpine.PhaseMemory.square
#print axioms Unification.RegistrationSpine.PhaseMemory.height_sq
#print axioms Unification.RegistrationSpine.PhaseMemory.distinct
#print axioms Unification.RegistrationSpine.PhaseMemory.valid_pair
#print axioms Unification.RegistrationSpine.PhaseMemory.well_valid
#print axioms Unification.RegistrationSpine.PhaseMemory.well_cost
#print axioms Unification.RegistrationSpine.PhaseMemory.ground
#print axioms Unification.RegistrationSpine.PhaseMemory.merge
#print axioms Unification.RegistrationSpine.PhaseMemory.ordinary
