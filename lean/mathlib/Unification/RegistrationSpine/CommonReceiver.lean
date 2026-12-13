import Unification.AlignmentArrow

/-!
# A reversible common receiver

A label i names a complex amplitude, with neither position nor duration.
The receiver has the same quadratic weight as the collective mode. The
exchange swaps that mode with the receiver, retaining every deviation.
-/
namespace Unification.RegistrationSpine.CommonReceiver
noncomputable section
variable {N : ℕ}

def mean (x : Fin N → ℂ) : ℂ := (1 / (N:ℂ)) * ∑ i, x i
def cost (x : Fin N → ℂ) (z : ℂ) := ∑ i, Complex.normSq (x i - z)
def power (z : ℂ) (n : ℕ) : ℝ := n * Complex.normSq z
def collective (x : Fin N → ℂ) := power (mean x) N
def rest (x : Fin N → ℂ) := cost x (mean x)

theorem centered (h : 1 ≤ N) (x : Fin N → ℂ) :
    ∑ i, (x i - mean x) = 0 := by
  have n : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mean]
  field_simp
  ring

theorem shift_energy (y : Fin N → ℂ) (zero : ∑ i, y i = 0) (z : ℂ) :
    ∑ i, Complex.normSq (y i + z) = (∑ i, Complex.normSq (y i)) + power z N := by
  have e (i) : Complex.normSq (y i + z) =
      Complex.normSq (y i) + Complex.normSq z +
        (y i).re * (2*z.re) + (y i).im * (2*z.im) := by
    simp [Complex.normSq_apply]
    ring
  simp only [e,Finset.sum_add_distrib,← Finset.sum_mul,← Complex.re_sum,
    ← Complex.im_sum,zero,Complex.zero_re,Complex.zero_im,zero_mul,add_zero]
  simp [power]

theorem square (h : 1 ≤ N) (x : Fin N → ℂ) (z : ℂ) :
    cost x z = rest x + power (mean x - z) N := by
  have e := shift_energy (fun i => x i - mean x) (centered h x) (mean x - z)
  simpa only [rest,cost,sub_add_sub_cancel] using e

theorem least (h : 1 ≤ N) (x : Fin N → ℂ) (z : ℂ) :
    rest x ≤ cost x z ∧ (cost x z = rest x ↔ z = mean x) := by
  have n : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [square h x z,power]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _))
  rw [add_eq_left,mul_eq_zero,or_iff_right n,Complex.normSq_eq_zero,sub_eq_zero,eq_comm]

/-- Equal-weight source modes exchange their mean with one receiver.
This is one algebraic involution on the whole state. -/
def swap (x : Fin N → ℂ) (z : ℂ) : (Fin N → ℂ) × ℂ :=
  (fun i => x i - mean x + z, mean x)

theorem swapped_mean (h : 1 ≤ N) (x : Fin N → ℂ) (z : ℂ) :
    mean (swap x z).1 = z := by
  have n : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  change 1 / (N:ℂ) * (∑ i, (x i - mean x + z)) = z
  rw [Finset.sum_add_distrib,centered h,zero_add,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem reversible (h : 1 ≤ N) (x : Fin N → ℂ) (z : ℂ) :
    swap (swap x z).1 (swap x z).2 = (x,z) := by
  rw [swap,swapped_mean h]
  simp [swap]

theorem conserved (h : 1 ≤ N) (x : Fin N → ℂ) (z : ℂ) :
    cost (swap x z).1 0 + power (swap x z).2 N = cost x 0 + power z N := by
  have e : cost (swap x z).1 0 = rest x + power z N := by
    simpa only [cost,swap,rest,sub_zero] using
      shift_energy (fun i => x i - mean x) (centered h x) z
  rw [e,square h x 0,sub_zero]
  change rest x + power z N + power (mean x) N = _
  ring

theorem blank (h : 1 ≤ N) (x : Fin N → ℂ) :
    cost (swap x 0).1 0 = rest x ∧ power (swap x 0).2 N = collective x ∧
    cost x 0 = rest x + collective x := by
  refine ⟨by simp [cost,swap,rest],rfl,?_⟩
  rw [square h x 0,sub_zero]; rfl

end
end Unification.RegistrationSpine.CommonReceiver
#print axioms Unification.RegistrationSpine.CommonReceiver.centered
#print axioms Unification.RegistrationSpine.CommonReceiver.shift_energy
#print axioms Unification.RegistrationSpine.CommonReceiver.square
#print axioms Unification.RegistrationSpine.CommonReceiver.least
#print axioms Unification.RegistrationSpine.CommonReceiver.swapped_mean
#print axioms Unification.RegistrationSpine.CommonReceiver.reversible
#print axioms Unification.RegistrationSpine.CommonReceiver.conserved
#print axioms Unification.RegistrationSpine.CommonReceiver.blank
