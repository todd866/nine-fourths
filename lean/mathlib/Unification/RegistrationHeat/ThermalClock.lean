import Unification.RegistrationHeat.ThermalDigits
import Unification.Metatime

/-!
# Affine registration and the time orientation of thermal conformal solutions

The affine parameter of the chart ray is used as the time budget of
a finite-rate registrar. This is a choice of channel, not proper time
along a null ray. The increasing chart direction is specified explicitly.
-/

namespace Unification.RegistrationCore.ThermalDigits.Conformal

open Geometry Geometry.ConformalTime Response Jacobson Metatime
open PhaseOrbit.Retarded (affineClock clock_rate clock_strict)

noncomputable section

namespace Affine

variable {a : ℝ} (f : Profile)

def Solves (a : ℝ) : Prop := ∀ t, f.d1.1 t ^ 2 - f.d1.d1.1 t = a ^ 2

theorem origin : affineClock f 0 = 0 := by simp [affineClock]

theorem invariant (ode : Solves f a) (init : f.1 0 = 0) (t : ℝ) :
    (a - f.d1.1 t) * Real.exp (-f.1 t - a*t) = a - f.d1.1 0 := by
  let y (s : ℝ) := (a - f.d1.1 s) * Real.exp (-f.1 s - a*s)
  have dy (s : ℝ) : HasDerivAt y 0 s := by
    have d : HasDerivAt f.1 (f.d1.1 s) s := (f.differentiable s).hasDerivAt
    have e : HasDerivAt f.d1.1 (f.d1.1 s ^ 2 - a ^ 2) s := by
      rw [show f.d1.1 s ^ 2 - a ^ 2 = f.d1.d1.1 s by linarith [ode s]]
      exact (f.d1.differentiable s).hasDerivAt
    convert (e.const_sub a).mul (d.neg.sub ((hasDerivAt_id' s).const_mul a)).exp using 1
    simp only [Pi.neg_apply,Pi.sub_apply]
    ring
  simpa [y,init] using is_const_of_deriv_eq_zero (fun s => (dy s).differentiableAt)
    (fun s => (dy s).deriv) t 0

/-- The gap between the initial slope and one of the two linear
solutions controls the remaining affine interval. -/
theorem identity (ode : Solves f a) (init : f.1 0 = 0) (t : ℝ) :
    (a - f.d1.1 0) * affineClock f t + Real.exp (f.1 t - a*t) = 1 := by
  let y (s : ℝ) := (a - f.d1.1 0) * affineClock f s + Real.exp (f.1 s - a*s)
  have dy (s : ℝ) : HasDerivAt y 0 s := by
    have d : HasDerivAt f.1 (f.d1.1 s) s := (f.differentiable s).hasDerivAt
    convert ((clock_rate f s).const_mul (a - f.d1.1 0)).add
      (d.sub ((hasDerivAt_id' s).const_mul a)).exp using 1
    simp only [Pi.sub_apply]
    rw [← invariant f ode init s,mul_assoc,← Real.exp_add,
      show -f.1 s - a*s + 2*f.1 s = f.1 s - a*s by ring]
    ring
  simpa [y,init,origin] using is_const_of_deriv_eq_zero (fun s => (dy s).differentiableAt)
    (fun s => (dy s).deriv) t 0

theorem budget (ode : Solves f a) (init : f.1 0 = 0) (below : f.d1.1 0 < a) (t : ℝ) :
    affineClock f t < 1 / (a - f.d1.1 0) := by
  rw [lt_div_iff₀ (sub_pos.mpr below),mul_comm]
  exact (lt_add_of_pos_right _ (Real.exp_pos _)).trans_eq (identity f ode init t)

theorem expanding (ha : 0 < a) (ode : Solves f a) (init : f.1 0 = 0)
    (above : a ≤ f.d1.1 0) : f = linear a := by
  have pos (s : ℝ) : 0 ≤ f.d1.1 s := by
    have e := (invariant f ode init s).trans_le (sub_nonpos.mpr above)
    by_contra! h
    exact (mul_pos (sub_pos.mpr (h.trans ha)) (Real.exp_pos _)).not_ge e
  have p := rigidity f ha ode pos
  have z (s : ℝ) : HasDerivAt (fun t => f.1 t - a*t) 0 s := by
    have d : HasDerivAt f.1 a s := (p s) ▸ (f.differentiable s).hasDerivAt
    simpa using! d.sub ((hasDerivAt_id' s).const_mul a)
  apply Subtype.ext
  funext t
  have e := is_const_of_deriv_eq_zero (fun s => (z s).differentiableAt)
    (fun s => (z s).deriv) t 0
  exact sub_eq_zero.mp (by simpa [init] using! e)

theorem linear_clock (ha : 0 < a) (t : ℝ) :
    t ≤ affineClock (linear a) t := by
  have ode : Solves (linear a) (-a) := fun s => by rw [first,second,sub_zero,neg_sq]
  have e := identity (linear a) ode (by simp [linear]) t
  rw [first] at e
  change (-a - a) * _ + Real.exp (a*t - -a*t) = 1 at e
  apply le_of_mul_le_mul_left _ (show 0 < 2*a by positivity)
  linarith [Real.add_one_le_exp (a*t - -a*t)]

/-- A registrar starts with no work and spends at most its finite
service rate per unit of the ray's affine parameter. -/
def OnRay (C : RegisteredClock) := C.ownTime = affineClock f ∧ C.work 0 = 0

def Endless (C : RegisteredClock) := ∀ n : ℕ, ∃ t : ℝ, 0 ≤ t ∧ n ≤ C.count t

theorem finite_writes (ode : Solves f a) (init : f.1 0 = 0) (below : f.d1.1 0 < a)
    (C : RegisteredClock) (ray : OnRay f C) {t : ℝ} (ht : 0 ≤ t) :
    (C.count t : ℝ) < C.channel.rate / (a - f.d1.1 0) := by
  have e := C.count_from_reset ht ray.2
  rw [ray.1,origin,sub_zero] at e
  exact e.trans_lt ((mul_lt_mul_of_pos_left (budget f ode init below t)
    C.channel.rate_pos).trans_eq (by ring))

def registrar (r : InfiniteWhole.BoundedRateChannel) : RegisteredClock where
  ownTime := affineClock f
  time_mono := (clock_strict f).monotone
  channel := r
  work t := max 0 (r.rate * affineClock f t)
  work_nonneg _ := le_max_left _ _
  work_mono _ _ h := max_le_max le_rfl (mul_le_mul_of_nonneg_left
    ((clock_strict f).monotone h) r.rate_pos.le)
  rate_bound s t le := by
    have m := mul_le_mul_of_nonneg_left ((clock_strict f).monotone le) r.rate_pos.le
    rw [mul_sub]
    rcases le_total 0 (r.rate * affineClock f s) with h|h
    · rw [max_eq_right h,max_eq_right (h.trans m)]
    rw [max_eq_left h,sub_zero]
    exact max_le (sub_nonneg.mpr m) (by linarith)

theorem ray_registrar (r : InfiniteWhole.BoundedRateChannel) : OnRay f (registrar f r) :=
  ⟨rfl,by simp [registrar,origin]⟩

theorem endless_linear (ha : 0 < a) (r : InfiniteWhole.BoundedRateChannel) :
    Endless (registrar (linear a) r) := by
  intro n
  have pos := r.rate_pos
  refine ⟨n / r.rate,by positivity,Nat.le_floor ?_⟩
  apply le_trans _ (le_max_right _ _)
  exact (mul_div_cancel₀ (n : ℝ) pos.ne').symm.trans_le
    (mul_le_mul_of_nonneg_left (linear_clock ha _) pos.le)

theorem selection (ha : 0 < a) (ode : Solves f a) (init : f.1 0 = 0) :
    (∃ C, OnRay f C ∧ Endless C) ↔ f = linear a := by
  constructor
  · rintro ⟨C,ray,endless⟩
    apply expanding f ha ode init
    by_contra! h
    obtain ⟨n,hn⟩ := exists_nat_gt (C.channel.rate / (a - f.d1.1 0))
    obtain ⟨t,ht,le⟩ := endless n
    exact hn.not_ge ((Nat.cast_le.mpr le).trans (finite_writes f ode init h C ray ht).le)
  · rintro rfl
    let r : InfiniteWhole.BoundedRateChannel := ⟨1,one_pos⟩
    exact ⟨_,ray_registrar _ r,endless_linear ha r⟩

def reverse : Profile := ⟨fun t => f.1 (-t),f.2.comp (contDiff_id.neg)⟩

theorem reverse_first (t : ℝ) : (reverse f).d1.1 t = -f.d1.1 (-t) := by
  have d := (f.differentiable (-t)).hasDerivAt.comp t (hasDerivAt_id' t).neg
  exact d.deriv.trans (by simp [Profile.d1])

theorem reversed (ode : Solves f a) : Solves (reverse f) a := by
  intro t
  have e : (reverse f).d1.d1.1 t = f.d1.d1.1 (-t) := by
    change deriv (reverse f).d1.1 t = _
    rw [funext (reverse_first f)]
    have d := ((f.d1.differentiable (-t)).hasDerivAt.comp t (hasDerivAt_id' t).neg).neg
    exact d.deriv.trans (by simp [Profile.d1])
  rw [e,reverse_first,neg_sq,ode (-t)]

theorem past (ha : 0 < a) (ode : Solves f a) (init : f.1 0 = 0) :
    (∃ C, OnRay (reverse f) C ∧ Endless C) ↔ f = linear (-a) := by
  rw [selection _ ha (reversed f ode) (by change f.1 (-0) = 0; simpa)]
  constructor
  · intro e
    apply Subtype.ext
    funext t
    have b := congrArg (fun g : Profile => g.1 (-t)) e
    simpa [reverse,linear] using b
  · rintro rfl
    apply Subtype.ext
    funext t
    simp [reverse,linear]

theorem exclusive (ha : 0 < a) (ode : Solves f a) (init : f.1 0 = 0) :
    ¬ ((∃ C, OnRay f C ∧ Endless C) ∧ (∃ C, OnRay (reverse f) C ∧ Endless C)) := by
  rw [selection f ha ode init,past f ha ode init]
  rintro ⟨e,b⟩
  have h := congrArg (fun g : Profile => g.d1.1 0) (e.symm.trans b)
  simp only [first] at h
  linarith

theorem shape (ode : Solves f a) (init : f.1 0 = 0) (t : ℝ) :
    2 * a * Real.exp (-f.1 t) =
      (a + f.d1.1 0) * Real.exp (-(a*t)) + (a - f.d1.1 0) * Real.exp (a*t) := by
  have neg : Solves f (-a) := fun s => by rw [ode s,neg_sq]
  have e := identity f ode init t
  have b := identity f neg init t
  rw [sub_eq_add_neg (f.1 t),Real.exp_add] at e
  rw [show f.1 t - -a*t = f.1 t + a*t by ring,Real.exp_add] at b
  apply mul_left_cancel₀ (Real.exp_pos (f.1 t)).ne'
  rw [← mul_assoc,mul_comm (Real.exp _),mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero]
  linear_combination -(a + f.d1.1 0) * e - (a - f.d1.1 0) * b

def symmetric (a : ℝ) : Profile :=
  ⟨fun t => -Real.log (Real.cosh (a*t)), by
    apply ContDiff.neg
    apply ContDiff.log
    · fun_prop
    · exact fun _ => (Real.cosh_pos _).ne'⟩

theorem symmetric_first (a t : ℝ) :
    (symmetric a).d1.1 t = -(Real.sinh (a*t) * a / Real.cosh (a*t)) := by
  have d := ((((hasDerivAt_id' t).const_mul a).cosh).log (Real.cosh_pos _).ne').neg
  exact d.deriv.trans (by simp)

theorem symmetric_solves (a : ℝ) : Solves (symmetric a) a := by
  intro t
  have d := (hasDerivAt_id' t).const_mul a
  have e := ((d.sinh.mul_const a).div d.cosh (Real.cosh_pos _).ne').neg
  rw [symmetric_first]
  change _ - deriv (symmetric a).d1.1 t = _
  rw [funext (symmetric_first a)]
  have g : HasDerivAt (fun s => -(Real.sinh (a*s)*a / Real.cosh (a*s)))
      (-((Real.cosh (a*t) * a * a * Real.cosh (a*t) -
        Real.sinh (a*t) * a * (Real.sinh (a*t) * a)) / Real.cosh (a*t)^2)) t := by
    simpa using! e
  rw [g.deriv]
  have := Real.cosh_pos (a*t)
  field_simp
  ring

theorem symmetric_bound (ha : 0 < a) (C : RegisteredClock)
    (ray : OnRay (symmetric a) C ∨ OnRay (reverse (symmetric a)) C)
    {t : ℝ} (ht : 0 ≤ t) : (C.count t : ℝ) < C.channel.rate / a := by
  have e : reverse (symmetric a) = symmetric a := by
    apply Subtype.ext
    funext s
    simp [reverse,symmetric]
  rw [e,or_self] at ray
  have z : (symmetric a).d1.1 0 = 0 := by simp [symmetric_first]
  simpa only [z,sub_zero] using finite_writes _ (symmetric_solves a) (by simp [symmetric])
    (by rw [z]; exact ha) C ray ht

variable {n : ℕ} (D : ArrayData 4 n) {η c : ℝ}

/-- The channel condition can replace the global sign restriction
on the derivative. The direction in which it is required still matters. -/
theorem match_iff (h : Temporal D) (he : 0 < η) (hc : 0 < c)
    (active : 0 < strength D) {k : Vec 4} (hk : IsNull k) (init : f.1 0 = 0) :
    (Matches D η c f ∧ ∃ C, OnRay f C ∧ Endless C) ↔ f = linear (rate D η c) := by
  have ha : 0 < rate D η c := Real.sqrt_pos.mpr (div_pos active (by positivity))
  constructor
  · rintro ⟨m,e⟩
    exact (selection f ha (necessary D h he hc f m hk) init).mp e
  · rintro rfl
    exact ⟨(branches D h he hc).1,_,ray_registrar _ ⟨1,one_pos⟩,
      endless_linear ha ⟨1,one_pos⟩⟩

theorem finite_alternative (h : Temporal D) (he : 0 < η) (hc : 0 < c)
    (active : 0 < strength D) :
    let a := rate D η c
    Matches D η c (symmetric a) ∧
      ∀ C, OnRay (symmetric a) C ∨ OnRay (reverse (symmetric a)) C →
        ∀ t : ℝ, 0 ≤ t → (C.count t : ℝ) < C.channel.rate / a := by
  intro a
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos active (by positivity))
  exact ⟨sufficient D h he hc _ (symmetric_solves a),
    fun C ray _ ht => symmetric_bound ha C ray ht⟩

/-- Continuity of the homogeneous fluid leaves one integration
constant. The selected branch satisfies the corresponding equation
with a single cosmological constant over the chart. -/
theorem selected_field (h : Temporal D) (he : 0 < η) (hc : 0 < c)
    (active : 0 < strength D) {k : Vec 4} (hk : IsNull k) (init : f.1 0 = 0)
    (m : Matches D η c f) (writes : ∃ C, OnRay f C ∧ Endless C)
    (p : ℝ → ℝ) (cons : Conserved D c (rate D η c) p) :
    ∃ Λ : ℝ, ∀ x : Vec 4, einsteinL f Λ x =
      couplingConstant D.ħ η • stress D c (rate D η c) p x := by
  rw [(match_iff f D h he hc active hk init).mp ⟨m,writes⟩]
  exact field D he hc rfl p cons

#print axioms origin
#print axioms invariant
#print axioms identity
#print axioms budget
#print axioms expanding
#print axioms linear_clock
#print axioms finite_writes
#print axioms ray_registrar
#print axioms endless_linear
#print axioms selection
#print axioms reverse_first
#print axioms reversed
#print axioms past
#print axioms exclusive
#print axioms shape
#print axioms symmetric_first
#print axioms symmetric_solves
#print axioms symmetric_bound
#print axioms match_iff
#print axioms finite_alternative
#print axioms selected_field

end Affine

end
end Unification.RegistrationCore.ThermalDigits.Conformal
