import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith

/-!
# How many independent probes can a pairwise response resolve?

The probe space is an arbitrary complex vector space, possibly infinite.
A pulse is a linear amplitude followed by intensity detection. Addition
combines the intensities of separate pulses. No number of outputs, basis,
spatial direction or time index is specified.
-/
namespace Unification.RegistrationSpine.DetectorSelection
noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

abbrev Pulse (E : Type*) [AddCommGroup E] [Module ℂ E] := E →ₗ[ℂ] ℂ

def intensity (p : Pulse E) (z : E) : ℝ := Complex.normSq (p z)

inductive Built : (E → ℝ) → Prop where
  | one (p : Pulse E) : Built (intensity p)
  | add {r s : E → ℝ} : Built r → Built s → Built (r+s)

def Blind (r : E → ℝ) : Prop := ∃ z, z ≠ 0 ∧ r z = 0

/-- Only applied to actual sums in the necessity argument. -/
def PairLaw (F : (E → ℝ) → ℝ) : Prop :=
  ∀ x y z, F (x+y+z) + F x + F y + F z = F (x+y) + F (x+z) + F (y+z)

structure Admissible (F : (E → ℝ) → ℝ) : Prop where
  single : ∀ p : Pulse E, Blind (intensity p)
  silent : ∀ r, Built r → Blind r → F r = 0
  law : PairLaw F
  live : ∃ r, Built r ∧ F r ≠ 0

variable {F : (E → ℝ) → ℝ}

def cross (F : (E → ℝ) → ℝ) (r s : E → ℝ) := F (r+s) - F r - F s

omit [AddCommGroup E] [Module ℂ E] in
theorem split (h : PairLaw F) (r s t : E → ℝ) :
    cross F (r+s) t = cross F r t + cross F s t := by
  unfold cross
  linarith [h r s t]

omit [AddCommGroup E] [Module ℂ E] in
theorem swap (F : (E → ℝ) → ℝ) (r s : E → ℝ) : cross F r s = cross F s r := by
  unfold cross
  rw [add_comm r s]
  ring

/-- A pairwise response that vanishes on all singles and pairs vanishes
on every finite record. No regularity, positivity or rank is assumed. -/
theorem vanish (h : PairLaw F) (one : ∀ p, F (intensity p) = 0)
    (two : ∀ p q, F (intensity p + intensity q) = 0) {r : E → ℝ} (hr : Built r) :
    F r = 0 := by
  have left (s : E → ℝ) (hs : Built s) (p : Pulse E) : cross F s (intensity p) = 0 := by
    induction hs with
    | one q => simp only [cross,two,one,sub_zero]
    | add _ _ a b => rw [split h,a,b,add_zero]
  have both (s t : E → ℝ) (hs : Built s) (ht : Built t) : cross F s t = 0 := by
    induction ht with
    | one p => exact left s hs p
    | @add x y _ _ a b => rw [swap,split h,swap F x,swap F y,a,b,add_zero]
  induction hr with
  | one p => exact one p
  | @add x y hx hy a b =>
    have e := both x y hx hy
    simpa only [cross,a,b,sub_zero] using e

theorem live_pair (h : Admissible F) :
    ∃ p q : Pulse E, F (intensity p + intensity q) ≠ 0 := by
  by_contra! no
  obtain ⟨r,hr,hne⟩ := h.live
  exact hne (vanish h.law (fun p => h.silent _ (.one p) (h.single p)) no hr)

theorem separates (h : Admissible F) {p q : Pulse E}
    (live : F (intensity p + intensity q) ≠ 0) (z : E) (a : p z = 0) (b : q z = 0) :
    z = 0 := by
  by_contra ne
  exact live (h.silent _ (.add (.one p) (.one q)) ⟨z,ne,by simp [intensity,a,b]⟩)

/-- The two active pulses are themselves a coordinate system.
Surjectivity uses the blind direction of each single pulse. -/
theorem coordinates (h : Admissible F) {p q : Pulse E}
    (live : F (intensity p + intensity q) ≠ 0) :
    Function.Bijective (p.prod q) := by
  have sep := separates h live
  constructor
  · intro z w eq
    have a : p z = p w := congrArg Prod.fst eq
    have b : q z = q w := congrArg Prod.snd eq
    exact sub_eq_zero.mp (sep (z-w) (by rw [map_sub,a,sub_self]) (by rw [map_sub,b,sub_self]))
  obtain ⟨x,nx,x0⟩ := h.single q
  obtain ⟨y,ny,y0⟩ := h.single p
  have zx := Complex.normSq_eq_zero.mp x0
  have zy := Complex.normSq_eq_zero.mp y0
  have px : p x ≠ 0 := fun a => nx (sep x a zx)
  have qy : q y ≠ 0 := fun b => ny (sep y zy b)
  rintro ⟨a,b⟩
  refine ⟨(a / p x) • x + (b / q y) • y,?_⟩
  apply Prod.ext
  · change p _ = a
    simp [zy,div_mul_cancel₀ _ px]
  · change q _ = b
    simp [zx,div_mul_cancel₀ _ qy]

theorem two_modes (h : Admissible F) : Nonempty (E ≃ₗ[ℂ] ℂ × ℂ) := by
  obtain ⟨p,q,hpq⟩ := live_pair h
  exact ⟨LinearEquiv.ofBijective (p.prod q) (coordinates h hpq)⟩

end
end Unification.RegistrationSpine.DetectorSelection
#print axioms Unification.RegistrationSpine.DetectorSelection.split
#print axioms Unification.RegistrationSpine.DetectorSelection.swap
#print axioms Unification.RegistrationSpine.DetectorSelection.vanish
#print axioms Unification.RegistrationSpine.DetectorSelection.live_pair
#print axioms Unification.RegistrationSpine.DetectorSelection.separates
#print axioms Unification.RegistrationSpine.DetectorSelection.coordinates
#print axioms Unification.RegistrationSpine.DetectorSelection.two_modes
