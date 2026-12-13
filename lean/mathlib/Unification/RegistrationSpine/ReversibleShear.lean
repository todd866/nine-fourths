import Unification.RegistrationSpine.DetectorSelection
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Repeated reversible changes of probe labels

For p(v) = 0 the substitution x ↦ x + t p(x) v has inverse t ↦ -t
and its coefficients add under composition. It changes neither the
number of probes nor the ability to distinguish them. The integer n
below counts copies of one substitution, with no duration or dynamics.
-/
namespace Unification.RegistrationSpine.ReversibleShear
open DetectorSelection
noncomputable section
variable {E : Type*} [AddCommGroup E] [Module ℂ E]

def shift (v : E) (p : Pulse E) (t : ℂ) (x : E) := x + (t*p x) • v

def pull (v : E) (p : Pulse E) (t : ℂ) (u : Pulse E) : Pulse E :=
  u + (t*u v) • p

theorem apply_pull (v : E) (p : Pulse E) (t : ℂ) (u : Pulse E) (x : E) :
    pull v p t u x = u (shift v p t x) := by
  simp [pull,shift]
  ring

theorem add_shift {v : E} {p : Pulse E} (h : p v = 0) (s t : ℂ) (x : E) :
    shift v p s (shift v p t x) = shift v p (s+t) x := by
  simp [shift,h,add_mul,add_smul,add_comm,add_left_comm]

theorem reversible {v : E} {p : Pulse E} (h : p v = 0) (t : ℂ) (x : E) :
    shift v p (-t) (shift v p t x) = x := by
  rw [add_shift h,neg_add_cancel]
  simp [shift]

theorem combine {v : E} {p : Pulse E} (h : p v = 0) (s t : ℂ) (u : Pulse E) :
    pull v p s (pull v p t u) = pull v p (s+t) u := by
  ext x
  rw [apply_pull,apply_pull,add_shift h,add_comm t s,apply_pull]

theorem copies {v : E} {p : Pulse E} (h : p v = 0) (n : ℕ) (u : Pulse E) :
    (pull v p 1)^[n] u = pull v p n u := by
  induction n with
  | zero => simp [pull]
  | succ n ih => rw [Function.iterate_succ_apply',ih,combine h,Nat.cast_succ,add_comm]

theorem fixed {v : E} {q : Pulse E} (h : q v = 0) (p : Pulse E) (t : ℂ) :
    pull v p t q = q := by simp [pull,h]

/-- Nontrivial mixing excludes a single complex scalar and the zero space.
There is no upper bound on dimension in this premise. -/
def HasShear (E : Type*) [AddCommGroup E] [Module ℂ E] :=
  ∃ v w : E, ∃ p : Pulse E, v ≠ 0 ∧ p v = 0 ∧ p w ≠ 0

theorem missed (h : HasShear E) (q : Pulse E) : Blind (intensity q) := by
  obtain ⟨v,w,p,nv,pv,pw⟩ := h
  by_cases z : q v = 0
  · exact ⟨v,nv,Complex.normSq_eq_zero.mpr z⟩
  refine ⟨w - (q w / q v) • v,?_,Complex.normSq_eq_zero.mpr ?_⟩
  · intro eq
    apply pw
    rw [sub_eq_zero.mp eq,map_smul,pv,smul_zero]
  rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ z,sub_self]

def score (F : (E → ℝ) → ℝ) (p q : Pulse E) :=
  cross F (intensity p) (intensity q)

/-- A bound for each fixed pair and fixed substitution. The bound need
not be shared between experiments. No exact invariance is assumed. -/
def Bounded (F : (E → ℝ) → ℝ) : Prop :=
  ∀ (v : E) (p : Pulse E), p v = 0 → ∀ u q : Pulse E, ∃ M : ℝ, ∀ n : ℤ,
    |score F (pull v p n u) (pull v p n q)| ≤ M

def Invariant (F : (E → ℝ) → ℝ) : Prop :=
  ∀ (v : E) (p : Pulse E), p v = 0 → ∀ (u q : Pulse E) (t : ℂ),
    score F (pull v p t u) (pull v p t q) = score F u q

theorem invariant_bounded {F : (E → ℝ) → ℝ} (h : Invariant F) : Bounded F := by
  intro v p pv u q
  exact ⟨|score F u q|,fun n => by rw [h v p pv]⟩

/-- The difference of two oppositely sheared intensities from twice
the initial intensity is exactly quadratic in the repetition count. -/
theorem symmetric {v : E} {u : Pulse E} (hu : u v = 1) (p : Pulse E) (n : ℕ) :
    intensity (pull v p n u) + intensity (pull v p (-(n:ℂ)) u) =
      (intensity u + intensity u) + n^2 • (intensity p + intensity p) := by
  funext x
  simp [intensity,pull,hu,Complex.normSq_apply,nsmul_eq_mul]
  ring

end
end Unification.RegistrationSpine.ReversibleShear
#print axioms Unification.RegistrationSpine.ReversibleShear.apply_pull
#print axioms Unification.RegistrationSpine.ReversibleShear.add_shift
#print axioms Unification.RegistrationSpine.ReversibleShear.reversible
#print axioms Unification.RegistrationSpine.ReversibleShear.combine
#print axioms Unification.RegistrationSpine.ReversibleShear.copies
#print axioms Unification.RegistrationSpine.ReversibleShear.fixed
#print axioms Unification.RegistrationSpine.ReversibleShear.missed
#print axioms Unification.RegistrationSpine.ReversibleShear.invariant_bounded
#print axioms Unification.RegistrationSpine.ReversibleShear.symmetric
