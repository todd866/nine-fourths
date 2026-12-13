import Unification.RegistrationSpine.MemorySelection

/-!
# Supporting inequality at the separating energy

Orient both imaginary parts by the message sign. A candidate with
first phasor (a,h) and second phasor ((1+q-a)/(2-q),-h/(2-q))
lies at energy four when a(1+q) = 3q-1 and a²+h² = 1.
-/
namespace Unification.RegistrationSpine.MemoryBoundary
open PhaseMemory MemorySelection Real
noncomputable section

def point (b : Bool) (a h t w : ℝ) : State :=
  (⟨a,if b then h else -h⟩,⟨t,if b then w else -w⟩)

theorem valid_point (b : Bool) {a h t w : ℝ}
    (ha : a^2+h^2 = 1) (ht : t^2+w^2 = 1) : Valid (point b a h t w) := by
  cases b <;> simp [Valid,point,Complex.normSq_apply,← sq,ha,ht]

theorem oriented_point (b : Bool) (a h t w : ℝ) : orient b (point b a h t w) = h := by
  cases b <;> simp [point,orient,side]

theorem point_energy (b : Bool) (q a h t w : ℝ) (ha : a^2+h^2 = 1) :
    energy q (point b a h t w) =
      (1+q)*(1+(t-1)^2+w^2+1) + 1+t^2+w^2 - (2*(1+q-t)*a - 2*w*h) := by
  cases b <;> simp [point,energy,Complex.normSq_apply] <;> linear_combination (2+q)*ha

variable {q a h : ℝ}

def edge (b : Bool) (q a h : ℝ) := point b a h ((1+q-a)/(2-q)) (-h/(2-q))

theorem on_edge (b : Bool) (hi : q < 1) (ha : (1+q)*a = 3*q-1) (unit : a^2+h^2 = 1) :
    Valid (edge b q a h) ∧ energy q (edge b q a h) = 4 := by
  have v : 0 < 2-q := by linarith
  have e : ((1+q-a)/(2-q))^2 + (-h/(2-q))^2 = 1 := by
    field_simp
    linear_combination unit - 2*ha
  refine ⟨valid_point b unit e,?_⟩
  rw [show energy q (edge b q a h) = _ from square (valid_point b unit e) q]
  change base q + excess q (edge b q a h) = 4
  suffices z : excess q (edge b q a h) = (1-q)^2 by rw [z,base]; ring
  cases b <;> simp [edge,point,excess,Complex.normSq_apply] <;> field_simp <;>
    linear_combination (1-q)^2 * unit - 2*(1-q)^2 * ha

theorem support {x : State} (valid : Valid x) (ha : (1+q)*a = 3*q-1) :
    2*(1+q)*(1-q)*(a-x.1.re) ≤ (2-q)*(energy q x-4) := by
  have e : (2-q)*(energy q x-4) - 2*(1+q)*(1-q)*(a-x.1.re) =
      (x.1.re + (2-q)*x.2.re - (1+q))^2 + (x.1.im + (2-q)*x.2.im)^2 := by
    rw [square valid]
    obtain ⟨f,g⟩ := valid
    simp [base,excess,Complex.normSq_apply] at f g ⊢
    linear_combination (1-q)*f - (2-q)*(1-q)*g - 2*(1-q)*ha
  exact sub_nonneg.mp (e.symm ▸ add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem tangent {x : State} (b : Bool) (valid : Valid x) (unit : a^2+h^2 = 1) :
    2*h*(orient b x-h)+(orient b x-h)^2 ≤ 2*a*(a-x.1.re) := by
  have e : x.1.re^2+(orient b x)^2 = 1 := by
    cases b <;> simpa [orient,side,Complex.normSq_apply,← sq] using valid.1
  nlinarith [sq_nonneg (a-x.1.re)]

theorem stationary {A B : ℝ} (unit : a^2+h^2 = 1)
    (best : ∀ r s : ℝ, r^2+s^2 = 1 → A*r+B*s ≤ A*a+B*h) :
    A*h = B*a := by
  have n : 0 ≤ A^2+B^2 := by positivity
  have sqr : (sqrt (A^2+B^2))^2 = A^2+B^2 := sq_sqrt n
  have d : (A*a+B*h)^2 + (A*h-B*a)^2 = A^2+B^2 := by
    linear_combination (A^2+B^2)*unit
  rcases n.eq_or_lt with z | p
  · apply sub_eq_zero.mp
    nlinarith [sq_nonneg (A*a+B*h)]
  have l := sqrt_pos.mpr p
  have c := best (A/sqrt (A^2+B^2)) (B/sqrt (A^2+B^2)) (by field_simp; linarith)
  have ge : sqrt (A^2+B^2) ≤ A*a+B*h := by
    have eq : A*(A/sqrt (A^2+B^2)) + B*(B/sqrt (A^2+B^2)) = sqrt (A^2+B^2) := by
      field_simp
      linarith
    exact eq.symm.trans_le c
  apply sub_eq_zero.mp
  nlinarith [pow_le_pow_left₀ l.le ge 2]

def Best (b : Bool) (q η : ℝ) (x : State) : Prop :=
  Valid x ∧ ∀ y, Valid y → energy q x - η*orient b x ≤ energy q y - η*orient b y

theorem point_best {b : Bool} {η t w : ℝ} (unit : a^2+h^2 = 1)
    (best : Best b q η (point b a h t w)) : 2*(1+q-t)*h = (η-2*w)*a := by
  apply stationary unit
  intro r s hs
  have u : t^2+w^2 = 1 := by
    have v := best.1.2
    cases b <;> simpa [point,Complex.normSq_apply,← sq] using v
  have c := best.2 _ (valid_point b hs u)
  rw [point_energy b _ _ _ _ _ unit,point_energy b _ _ _ _ _ hs,
    oriented_point,oriented_point] at c
  linarith

theorem edge_best {b : Bool} {η : ℝ} (hi : q < 1) (unit : a^2+h^2 = 1)
    (best : Best b q η (edge b q a h)) : a*(2-q)*η = 2*(1+q)*(1-q)*h := by
  have st := point_best unit best
  have v : 0 < 2-q := by linarith
  field_simp at st
  linarith

end
end Unification.RegistrationSpine.MemoryBoundary
#print axioms Unification.RegistrationSpine.MemoryBoundary.valid_point
#print axioms Unification.RegistrationSpine.MemoryBoundary.oriented_point
#print axioms Unification.RegistrationSpine.MemoryBoundary.point_energy
#print axioms Unification.RegistrationSpine.MemoryBoundary.on_edge
#print axioms Unification.RegistrationSpine.MemoryBoundary.support
#print axioms Unification.RegistrationSpine.MemoryBoundary.tangent
#print axioms Unification.RegistrationSpine.MemoryBoundary.stationary
#print axioms Unification.RegistrationSpine.MemoryBoundary.point_best
#print axioms Unification.RegistrationSpine.MemoryBoundary.edge_best
