import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Arcosh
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

namespace Sampling

open Filter Topology Matrix Asymptotics
open HorizonPencil (null_time_ne_zero)

variable {a : ℝ} {n : ℕ} (D : ArrayData 4 n) (k : Vec 4)

/-- Each trial begins with the same thermal input. This sums the
individual gains, so it does not describe repeated use without reset. -/
def pulse (u : ℝ) :=
  ∑ i, gain (D.valid i).1 (u * (D.row i ⬝ᵥ k))

theorem nonneg (u : ℝ) : 0 ≤ pulse D k u :=
  Finset.sum_nonneg fun i _ => sub_nonneg.mpr ((trial (D.valid i).1 _).entropy_succ_ge 0)

def coefficient := k ⬝ᵥ (D.form D.entropyWeight *ᵥ k)

theorem limit {u : ℕ → ℝ} (pos : ∀ i, 0 < u i) (small : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun i => pulse D k (u i) / (u i)^2) atTop (𝓝 (coefficient D k)) := by
  have g : Tendsto u atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ small
      (Eventually.of_forall fun i => (pos i).ne')
  simp only [pulse,Finset.sum_div]
  exact (D.entropy_limit k).comp g

theorem criterion (hit : 0 < coefficient D k) {u : ℕ → ℝ}
    (pos : ∀ i, 0 < u i) (small : Tendsto u atTop (𝓝 0)) :
    Summable (fun i => pulse D k (u i)) ↔ Summable (fun i => (u i)^2) := by
  have e := isTheta_of_div_tendsto_nhds_ne_zero (limit D k pos small) hit.ne'
  exact ⟨fun h => summable_of_isBigO_nat h e.1,fun h => summable_of_isBigO_nat h e.2⟩

/-- Attenuation of a fixed coordinate drive in the local frame. -/
def drive (a t : ℝ) := Real.exp (-(a*t))

theorem local_probe (a : ℝ) (x : Vec 4) :
    pulse D k (drive a (x 0)) = pulse D (probe (linear a) x k) 1 := by
  simp [pulse,probe,linear,drive,dotProduct_smul]

theorem affine_time (ha : 0 < a) (t : ℝ) :
    affineClock (linear a) t = (Real.exp (2*a*t) - 1) / (2*a) := by
  have ode : Affine.Solves (linear a) (-a) := fun s => by rw [first,second,sub_zero,neg_sq]
  have e := Affine.identity (linear a) ode (by simp [linear]) t
  rw [first] at e
  change (-a-a) * _ + Real.exp (a*t - -a*t) = 1 at e
  rw [show a*t - -a*t = 2*a*t by ring] at e
  rw [eq_div_iff (by positivity)]
  linarith

def proper (a t : ℝ) := (Real.exp (a*t) - 1) / a

theorem proper_rate (ha : 0 < a) (t : ℝ) :
    HasDerivAt (proper a) (Real.exp (a*t)) t := by
  unfold proper
  convert ((((hasDerivAt_id' t).const_mul a).exp).sub_const 1).div_const a using 1
  field_simp

theorem redshift (ha : 0 < a) (t : ℝ) :
    drive a t = 1 / (1 + a * proper a t) ∧
    drive a t ^ 2 = 1 / (1 + 2*a * affineClock (linear a) t) := by
  rw [drive,proper,affine_time ha,mul_div_cancel₀ _ ha.ne',
    mul_div_cancel₀ _ (show 2*a ≠ 0 by positivity),sq,← Real.exp_add,
    show -(a*t) + -(a*t) = -(2*a*t) by ring]
  simp [Real.exp_neg]

def marker (a : ℝ) (j : ℕ) := Real.log (j+1 : ℝ) / (2*a)

theorem at_marker (ha : 0 < a) (j : ℕ) :
    affineClock (linear a) (marker a j) = j / (2*a) := by
  rw [affine_time ha,marker,mul_div_cancel₀ _ (by positivity),Real.exp_log (by positivity)]
  simp

theorem affine_scale (ha : 0 < a) (j : ℕ) :
    drive a (marker a j) ^ 2 = 1 / (j+1 : ℝ) := by
  rw [(redshift ha _).2,at_marker ha,mul_div_cancel₀ _ (by positivity),add_comm]

theorem affine_small (ha : 0 < a) :
    Tendsto (fun j => drive a (marker a j)) atTop (𝓝 0) := by
  have t : Tendsto (fun j : ℕ => 1 / (j+1 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have e (j : ℕ) := (Real.sqrt_sq (Real.exp_pos (-(a*marker a j))).le).symm
  have r (j : ℕ) : drive a (marker a j) = Real.sqrt (1 / (j+1 : ℝ)) := by
    rw [← affine_scale ha]; exact e j
  simp only [r]
  simpa using t.sqrt

theorem affine_gain (ha : 0 < a) :
    Tendsto (fun j : ℕ => (j+1 : ℝ) * pulse D k (drive a (marker a j))) atTop
      (𝓝 (coefficient D k)) := by
  simpa only [affine_scale ha,one_div,div_inv_eq_mul,mul_comm] using
    limit D k (u := fun j => drive a (marker a j)) (fun _ => Real.exp_pos _) (affine_small ha)

theorem affine_total (ha : 0 < a) (hit : 0 < coefficient D k) :
    Tendsto (fun N => ∑ j ∈ Finset.range N, pulse D k (drive a (marker a j))) atTop atTop := by
  rw [← not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ => nonneg D k _),
    criterion D k hit (u := fun j => drive a (marker a j)) (fun _ => Real.exp_pos _) (affine_small ha)]
  simp only [affine_scale ha]
  simpa using mt (summable_nat_add_iff (f := fun i : ℕ => 1 / (i : ℝ)) 1).mp
    Real.not_summable_one_div_natCast

/-- Probe j+1 requires that many completed writes on the clock.
The chart times may be irregular. -/
def Timed (a : ℝ) (C : RegisteredClock) (times : ℕ → ℝ) :=
  C.ownTime = proper a ∧ C.work 0 = 0 ∧
    ∀ j, 0 ≤ times j ∧ j + 1 ≤ C.count (times j)

theorem proper_bound (ha : 0 < a) (C : RegisteredClock) {times : ℕ → ℝ}
    (sched : Timed a C times) (j : ℕ) :
    drive a (times j) ≤ (C.channel.rate / a) / (j+1 : ℝ) := by
  obtain ⟨clock,reset,h⟩ := sched
  have e := (Nat.cast_le (α := ℝ) |>.mpr (h j).2).trans (C.count_from_reset (h j).1 reset)
  rw [clock,Nat.cast_add,Nat.cast_one,show proper a 0 = 0 by simp [proper],sub_zero] at e
  have r := C.channel.rate_pos
  rw [drive,Real.exp_neg,inv_eq_one_div,div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  unfold proper at e
  field_simp at e ⊢
  linarith

theorem proper_small (ha : 0 < a) (C : RegisteredClock) {times : ℕ → ℝ}
    (sched : Timed a C times) : Tendsto (fun j => drive a (times j)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
      (fun _ => (Real.exp_pos _).le) (proper_bound ha C sched)

theorem proper_total (ha : 0 < a) (C : RegisteredClock) {times : ℕ → ℝ}
    (sched : Timed a C times) (hit : 0 < coefficient D k) :
    Summable (fun j => pulse D k (drive a (times j))) := by
  have small := proper_small ha C sched
  rw [criterion D k hit (u := fun j => drive a (times j)) (fun _ => Real.exp_pos _) small]
  have s : Summable (fun j : ℕ => 1 / (j+1 : ℝ)^2) := by
    simpa using (summable_nat_add_iff (f := fun i : ℕ => 1 / (i : ℝ)^2) 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_
    (s.mul_left ((C.channel.rate / a)^2))
  intro j
  simpa [mul_pow,div_eq_mul_inv,drive] using pow_le_pow_left₀ (Real.exp_pos _).le (proper_bound ha C sched j) 2

/-- The parameter above has the metric proper-time rate of the
comoving coordinate line. -/
def axis : Vec 4 := fun i => if i = 0 then 1 else 0

theorem proper_metric (ha : 0 < a) (x : Vec 4) :
    metricForm (ConformalTime.metric (linear a)) x axis axis =
      -(deriv (proper a) (x 0))^2 := by
  rw [(proper_rate ha _).deriv]
  have h := ConformallyFlat.metricForm_scaled (lift (linear a)) x axis axis
  change metricForm (ConformalTime.metric (linear a)) x
    (Real.exp (-(a * x 0)) • axis) axis = Real.exp (a * x 0) * minkowskiForm axis axis at h
  have b : minkowskiForm axis axis = -1 := by
    norm_num [minkowskiForm,minkowskiMatrix,dotProduct,mulVec,axis,Fin.sum_univ_succ]
  rw [b,metricForm,smul_dotProduct,smul_eq_mul,Real.exp_neg] at h
  unfold metricForm
  have p := Real.exp_pos (a * x 0)
  field_simp at h
  linarith

def observer (ha : 0 < a) : RegisteredClock where
  ownTime := proper a
  time_mono := (strictMono_of_deriv_pos (fun t => by
    rw [(proper_rate ha t).deriv]; exact Real.exp_pos _)).monotone
  channel := ⟨1,one_pos⟩
  work t := max 0 (proper a t)
  work_nonneg _ := le_max_left _ _
  work_mono _ _ h := max_le_max le_rfl ((strictMono_of_deriv_pos (f := proper a)
    (fun t => by rw [(proper_rate ha t).deriv]; exact Real.exp_pos _)).monotone h)
  rate_bound s t le := by
    have m := (strictMono_of_deriv_pos (f := proper a)
      (fun t => by rw [(proper_rate ha t).deriv]; exact Real.exp_pos _)).monotone le
    change max 0 (proper a t) - max 0 (proper a s) ≤ 1 * _
    rw [one_mul]
    rcases le_total 0 (proper a s) with h|h
    · rw [max_eq_right h,max_eq_right (h.trans m)]
    rw [max_eq_left h,sub_zero]
    exact max_le (sub_nonneg.mpr m) (by linarith)

theorem observer_schedule (ha : 0 < a) :
    Timed a (observer ha) (fun j => Real.log (1 + a * (j+1 : ℝ)) / a) := by
  refine ⟨rfl,by simp [observer,proper],fun j => ?_⟩
  have h : 0 ≤ a * (j+1 : ℝ) := by positivity
  refine ⟨div_nonneg (Real.log_nonneg (by linarith)) ha.le,Nat.le_floor ?_⟩
  apply le_trans _ (le_max_right _ _)
  rw [proper,mul_div_cancel₀ _ ha.ne',Real.exp_log (by positivity),add_sub_cancel_left,
    mul_div_cancel_left₀ _ ha.ne']
  simp

theorem marker_count (ha : 0 < a) (j : ℕ) :
    (Affine.registrar (linear a) ⟨2*a,by positivity⟩).count (marker a j) = j := by
  simp [RegisteredClock.count,Affine.registrar,at_marker ha,
    mul_div_cancel₀ _ (show 2*a ≠ 0 by positivity)]

theorem incompatible (ha : 0 < a) (hit : 0 < coefficient D k) (C : RegisteredClock) :
    ¬ Timed a C (fun j => marker a (j+1)) := by
  intro sched
  have s := (summable_nat_add_iff (f := fun j => pulse D k (drive a (marker a j))) 1).mp
    (proper_total D k ha C sched hit)
  exact (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ => nonneg D k _)).mpr
    (affine_total D k ha hit) s

/-- Per trial, the drive supplies the change of mean excitation
energy of the fresh modes. No preparation cost is included. -/
def energy (u : ℝ) :=
  ∑ i, D.ħ * D.ω i *
    (after (D.base i) (u * (D.row i ⬝ᵥ k)) - excited (D.base i))

theorem energy_nonneg (u : ℝ) : 0 ≤ energy D k u := by
  apply Finset.sum_nonneg
  intro i _
  obtain ⟨p,h⟩ := D.valid i
  have b : 0 < 1 - 2 * excited (D.base i) := by
    unfold excited
    rw [sub_pos,← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith
  rw [after,add_sub_cancel_left]
  exact mul_nonneg (mul_pos D.hp (D.wp i)).le (mul_nonneg b.le (sq_nonneg _))

theorem energy_limit {u : ℕ → ℝ} (pos : ∀ i, 0 < u i) (small : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun i => energy D k (u i) / (u i)^2) atTop
      (𝓝 (D.temperature * coefficient D k)) := by
  have g : Tendsto u atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ small
      (Eventually.of_forall fun i => (pos i).ne')
  rw [coefficient,← D.first_law]
  simp only [energy,Finset.sum_div,mul_div_assoc]
  exact (D.energy_limit k).comp g

theorem same_budget (hit : 0 < coefficient D k) {u : ℕ → ℝ}
    (pos : ∀ i, 0 < u i) (small : Tendsto u atTop (𝓝 0)) :
    Summable (fun i => energy D k (u i)) ↔ Summable (fun i => pulse D k (u i)) := by
  have temp : 0 < D.temperature := div_pos (mul_pos D.hp D.kp) (by positivity)
  have e := isTheta_of_div_tendsto_nhds_ne_zero (energy_limit D k pos small)
    (mul_pos temp hit).ne'
  rw [criterion D k hit pos small]
  exact ⟨fun h => summable_of_isBigO_nat h e.1,fun h => summable_of_isBigO_nat h e.2⟩

theorem affine_energy (ha : 0 < a) (hit : 0 < coefficient D k) :
    Tendsto (fun N => ∑ j ∈ Finset.range N, energy D k (drive a (marker a j))) atTop atTop := by
  rw [← not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ => energy_nonneg D k _),
    same_budget D k hit (u := fun j => drive a (marker a j)) (fun _ => Real.exp_pos _)
      (affine_small ha)]
  exact (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ => nonneg D k _)).mpr
    (affine_total D k ha hit)

theorem bright (h : Temporal D) (active : 0 < strength D) (hk : IsNull k) :
    0 < coefficient D k := by
  have e := Conformal.response D h (linear 0) 0 k
  have ne := null_time_ne_zero hk
  simpa [signal,probe,linear,coefficient] using
    (show 0 < probe (linear 0) 0 k ⬝ᵥ (D.form D.entropyWeight *ᵥ probe (linear 0) 0 k) by
      rw [e,signal]; positivity)

theorem proper_energy (ha : 0 < a) (C : RegisteredClock) {times : ℕ → ℝ}
    (sched : Timed a C times) (hit : 0 < coefficient D k) :
    Summable (fun j => energy D k (drive a (times j))) :=
  (same_budget D k hit (u := fun j => drive a (times j)) (fun _ => Real.exp_pos _)
    (proper_small ha C sched)).mpr (proper_total D k ha C sched hit)

theorem geometric_limit {η c : ℝ} (he : 0 < η) (hc : 0 < c)
    (h : Temporal D) (active : 0 < strength D) (hk : IsNull k) :
    let b := rate D η c
    Tendsto (fun j : ℕ => (j+1 : ℝ) * pulse D k (drive b (marker b j))) atTop
      (𝓝 (η * area c (linear b) 0 k)) := by
  intro b
  have ha : 0 < b := Real.sqrt_pos.mpr (div_pos active (by positivity))
  have g : Matches D η c (linear b) := (branches D h he hc).1
  have e := tendsto_nhds_unique (D.entropy_limit (probe (linear b) 0 k)) (g 0 k hk)
  rw [← e,show probe (linear b) 0 k = k by simp [probe,linear]]
  exact affine_gain D k ha

#print axioms nonneg
#print axioms limit
#print axioms criterion
#print axioms local_probe
#print axioms affine_time
#print axioms proper_rate
#print axioms redshift
#print axioms at_marker
#print axioms affine_scale
#print axioms affine_small
#print axioms affine_gain
#print axioms affine_total
#print axioms proper_bound
#print axioms proper_small
#print axioms proper_total
#print axioms proper_metric
#print axioms observer_schedule
#print axioms marker_count
#print axioms incompatible
#print axioms energy_nonneg
#print axioms energy_limit
#print axioms same_budget
#print axioms affine_energy
#print axioms bright
#print axioms proper_energy
#print axioms geometric_limit

end Sampling

namespace Outcomes

open Filter Topology Landauer MeasurementAsErasure Sampling

variable {q : ℝ} (hq : 0 < q)

theorem split (x : ℝ) :
    shannonEntropy (outcome hq x) = shannonEntropy (Bank.bit hq) + gain hq x := by
  rw [gain_eq,Bank.bit_entropy,binary,born,excited]
  ring

theorem baseline : 0 < shannonEntropy (Bank.bit hq) := by
  rw [Bank.bit_entropy]
  exact Real.binEntropy_pos (by positivity) ((div_lt_one (by positivity)).mpr (by linarith))

variable {M : Type*} [Fintype M] [DecidableEq M] {B : ThermalBath}

/-- With no side information in memory, recording the thermal output
incurs the full input entropy in addition to the quantum increase. -/
theorem fresh (H : CorrRecordHistory B M (Fin 2)) (x : ℕ → ℝ)
    (ind : ∀ j, H.joint j = (H.record j).prod (outcome hq (x j))) (N : ℕ) :
    H.condInfo 0 N = N * shannonEntropy (Bank.bit hq) +
      ∑ j ∈ Finset.range N, gain hq (x j) := by
  simp only [CorrRecordHistory.condInfo,Nat.Ico_zero_eq_range,ind,condEntropy_prod,
    split,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

theorem fresh_heat (H : CorrRecordHistory B M (Fin 2)) (x : ℕ → ℝ)
    (ind : ∀ j, H.joint j = (H.record j).prod (outcome hq (x j))) (N : ℕ) :
    B.kT * (N * shannonEntropy (Bank.bit hq) + (∑ j ∈ Finset.range N, gain hq (x j)) -
      Real.log (Fintype.card M : ℝ)) ≤ H.heat 0 N := by
  rw [← fresh hq H x ind]
  exact H.heat_ge_sub_capacity (Nat.zero_le _)

theorem diverges (H : CorrRecordHistory B M (Fin 2)) (x : ℕ → ℝ)
    (ind : ∀ j, H.joint j = (H.record j).prod (outcome hq (x j))) :
    Tendsto (fun N => H.heat 0 N) atTop atTop := by
  apply tendsto_atTop_mono _ ((tendsto_atTop_add_const_right _
    (-Real.log (Fintype.card M : ℝ))
    (tendsto_natCast_atTop_atTop.atTop_mul_const (baseline hq))).const_mul_atTop B.kT_pos)
  intro N
  refine le_trans ?_ (fresh_heat hq H x ind N)
  rw [← sub_eq_add_neg]
  apply mul_le_mul_of_nonneg_left _ B.kT_pos.le
  exact sub_le_sub (le_add_of_nonneg_right
    (Finset.sum_nonneg fun j _ => sub_nonneg.mpr ((trial hq (x j)).entropy_succ_ge 0))) le_rfl

/-- A classical input tag is retained. The rotation flips the
energy label with probability sin² x. -/
def noise (x : ℝ) : ProbDist (Fin 2) where
  prob b := if b = 0 then Real.cos x ^ 2 else Real.sin x ^ 2
  nonneg b := by split <;> exact sq_nonneg _
  sum_eq_one := by simp [Fin.sum_univ_two]

def combine (z : Fin 2 × Fin 2) := (z.1,z.1 + z.2)

def tagged (x : ℝ) := pushDist combine ((Bank.bit hq).prod (noise x))

theorem input (x : ℝ) : fstDist (tagged hq x) = Bank.bit hq := by
  rw [fstDist,tagged,pushDist_pushDist]
  exact fstDist_prod _ _

theorem price (x : ℝ) : condEntropy (tagged hq x) = Real.binEntropy (Real.sin x ^ 2) := by
  have inj : Function.Injective combine := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    simp [combine] at e
    obtain ⟨rfl,e⟩ := e
    simp_all
  have e := shannonEntropy_eq_add_condEntropy (tagged hq x)
  rw [input,tagged,(shannonEntropy_push_eq_iff_injOn _ _).mpr inj.injOn,shannonEntropy_prod] at e
  rw [tagged,← add_left_cancel e,binary]
  simp [noise]

theorem output (x : ℝ) : sndDist (tagged hq x) = outcome hq x := by
  have b : (sndDist (tagged hq x)).prob 1 = (outcome hq x).prob 1 := by
    rw [born,sndDist,tagged,pushDist_pushDist,pushDist_prob,Finset.sum_filter,
      Fintype.sum_prod_type]
    simp [Fin.sum_univ_two,combine,ProbDist.prod,noise,Bank.bit,sectorLaw,partition,
      weight,after,excited]
    field_simp
    linear_combination q * (Real.sin_sq_add_cos_sq x)
  ext i
  fin_cases i
  · have a := (sndDist (tagged hq x)).sum_eq_one
    have e := (outcome hq x).sum_eq_one
    rw [Fin.sum_univ_two] at a e
    change (sndDist (tagged hq x)).prob 0 = (outcome hq x).prob 0
    linarith
  · exact b

/-- The gap is exactly the remaining uncertainty about the input
given the output. -/
theorem gap (x : ℝ) :
    condEntropy (tagged hq x) = gain hq x + condEntropy (pushDist Prod.swap (tagged hq x)) := by
  have e := shannonEntropy_eq_add_condEntropy (pushDist Prod.swap (tagged hq x))
  have inj : Function.Injective (Prod.swap : Fin 2 × Fin 2 → Fin 2 × Fin 2) :=
    (Equiv.prodComm _ _).injective
  rw [(shannonEntropy_push_eq_iff_injOn _ _).mpr inj.injOn,
    fstDist,pushDist_pushDist] at e
  change _ = shannonEntropy (sndDist (tagged hq x)) + _ at e
  rw [shannonEntropy_eq_add_condEntropy,input,output,split] at e
  linarith

theorem entropy_upper {p : ℝ} (hp : 0 ≤ p) (le : p ≤ 1) :
    Real.binEntropy p ≤ 5 * p ^ (3/4 : ℝ) := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have e := Real.negMulLog_le_one_sub_self (sub_nonneg.mpr le)
  rw [sub_sub_cancel] at e
  rcases hp.eq_or_lt with rfl|pos
  · norm_num
  have f : p ≤ p ^ (3/4 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge pos le
      (by norm_num : (3/4 : ℝ) ≤ 1)
  have u := Real.neg_rpow_div_le_log hp (by norm_num : (0:ℝ) < 1/4)
  have a : p ^ (3/4 : ℝ) = p * p ^ (-(1/4 : ℝ)) := by
    rw [show (3/4 : ℝ) = 1 + -(1/4 : ℝ) by norm_num,Real.rpow_add pos,Real.rpow_one]
  rw [Real.negMulLog_def] at e ⊢
  linarith [mul_le_mul_of_nonneg_left u hp]

theorem price_bound (x : ℝ) : condEntropy (tagged hq x) ≤ 5 * |x| ^ (3/2 : ℝ) := by
  rw [price]
  have h : Real.sin x ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq x,sq_nonneg (Real.cos x)]
  apply (entropy_upper (sq_nonneg _) h).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have b : Real.sin x ^ 2 ≤ |x|^2 := by
    rw [← sq_abs (Real.sin x)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  apply (Real.rpow_le_rpow (sq_nonneg _) b (by norm_num : (0:ℝ) ≤ 3/4)).trans_eq
  rw [← Real.rpow_natCast_mul (abs_nonneg x)]
  norm_num

variable {a : ℝ} {n : ℕ} (D : ArrayData 4 n) (k : Vec 4)

def angle (u : ℝ) (i : Fin n) := u * (D.row i ⬝ᵥ k)

def conditional (u : ℝ) := ∑ i, condEntropy (tagged (D.valid i).1 (angle D k u i))

theorem cost_ge (u : ℝ) : pulse D k u ≤ conditional D k u := by
  apply Finset.sum_le_sum
  intro i _
  rw [gap]
  exact le_add_of_nonneg_right (condEntropy_nonneg _)

theorem affine_cost (ha : 0 < a) (hit : 0 < coefficient D k) :
    Tendsto (fun N => ∑ j ∈ Finset.range N, conditional D k (drive a (marker a j))) atTop atTop :=
  tendsto_atTop_mono (fun _ => Finset.sum_le_sum fun _ _ => cost_ge D k _) (affine_total D k ha hit)

theorem proper_cost (ha : 0 < a) (C : RegisteredClock) {times : ℕ → ℝ}
    (sched : Timed a C times) :
    Summable (fun j => conditional D k (drive a (times j))) := by
  have s : Summable (fun j : ℕ => 1 / (j+1 : ℝ)^(3/2 : ℝ)) := by
    simpa using (summable_nat_add_iff (f := fun i : ℕ => 1 / (i : ℝ)^(3/2 : ℝ)) 1).mpr
      (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2))
  unfold conditional
  apply summable_sum
  intro i _
  let M := (C.channel.rate / a) * |D.row i ⬝ᵥ k|
  refine Summable.of_nonneg_of_le (fun _ => condEntropy_nonneg _) ?_
    (s.mul_left (5 * M^(3/2 : ℝ)))
  intro j
  have b : |angle D k (drive a (times j)) i| ≤ M / (j+1 : ℝ) := by
    rw [angle,abs_mul,abs_of_pos (show 0 < drive a (times j) from Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_right (proper_bound ha C sched j) (abs_nonneg _)).trans_eq
      (by unfold M; ring)
  apply (price_bound _ _).trans
  apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) b
    (by norm_num : (0:ℝ) ≤ 3/2)) (by norm_num : (0:ℝ) ≤ 5)).trans_eq
  have r := C.channel.rate_pos
  rw [Real.div_rpow (by unfold M; positivity) (by positivity)]
  ring

/-- Ideal entropy-drop process for clearing the output, keeping the input tag. -/
def clearOutput (bath : ThermalBath) (x : ℝ) :=
  tightProcess bath (tagged hq x) ((Bank.bit hq).prod (ProbDist.pointMass (0 : Fin 2)))

theorem clear_heat (bath : ThermalBath) (x : ℝ) :
    (clearOutput hq bath x).heat / bath.kT = condEntropy (tagged hq x) := by
  simp only [clearOutput,tightProcess,mul_div_cancel_left₀ _ bath.kT_pos.ne',
    shannonEntropy_prod,shannonEntropy_pointMass,add_zero]
  rw [shannonEntropy_eq_add_condEntropy,input,add_sub_cancel_left]

/-- Joint reset also pays for the tag. -/
def clearBoth (bath : ThermalBath) (x : ℝ) :=
  tightProcess bath (tagged hq x) (ProbDist.pointMass (0,0))

theorem both_heat (bath : ThermalBath) (x : ℝ) :
    (clearBoth hq bath x).heat / bath.kT =
      shannonEntropy (Bank.bit hq) + condEntropy (tagged hq x) := by
  simp only [clearBoth,tightProcess,mul_div_cancel_left₀ _ bath.kT_pos.ne',
    shannonEntropy_pointMass,sub_zero]
  rw [shannonEntropy_eq_add_condEntropy,input]

theorem both_diverge (bath : ThermalBath) (x : ℕ → ℝ) :
    Tendsto (fun N => ∑ j ∈ Finset.range N, (clearBoth hq bath (x j)).heat / bath.kT)
      atTop atTop := by
  apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop.atTop_mul_const (baseline hq))
  intro N
  simp only [both_heat,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => condEntropy_nonneg _)

#print axioms split
#print axioms baseline
#print axioms fresh
#print axioms fresh_heat
#print axioms diverges
#print axioms input
#print axioms price
#print axioms output
#print axioms gap
#print axioms entropy_upper
#print axioms price_bound
#print axioms cost_ge
#print axioms affine_cost
#print axioms proper_cost
#print axioms clear_heat
#print axioms both_heat
#print axioms both_diverge

end Outcomes

namespace Feedback

open Landauer MeasurementAsErasure Outcomes Conformal.Affine

variable {n : ℕ} (D : ArrayData 4 n) {S : Type*} [Fintype S] [DecidableEq S]

/-- A controller can keep the thermal input and output, or discard either.
Its time request is relative to the chosen direction of the chart. -/
structure Policy (n : ℕ) (S : Type*) where
  mode : S → Fin n
  time : S → ℝ
  ray : S → Vec 4
  update : S → Fin 2 × Fin 2 → S

variable (P : Policy n S) (B : ThermalBath)

def phase (f : Profile) (dir : ℝ) (s : S) :=
  angle D (P.ray s) (Real.exp (-f.1 (dir * P.time s))) (P.mode s)

def readout (f : Profile) (dir : ℝ) (s : S) :=
  tagged (D.valid (P.mode s)).1 (phase D P f dir s)

/-- One fresh probe followed by the controller's update. -/
def step (f : Profile) (dir : ℝ) (μ : ProbDist S) : ProbDist S where
  prob t := ∑ s, μ.prob s * (pushDist (P.update s) (readout D P f dir s)).prob t
  nonneg t := Finset.sum_nonneg fun s _ => mul_nonneg (μ.nonneg s) (ProbDist.nonneg _ _)
  sum_eq_one := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,ProbDist.sum_eq_one,mul_one]

/-- The expected ideal joint reset heat per step, excluding controller work. -/
def heat (f : Profile) (dir : ℝ) (μ : ProbDist S) :=
  ∑ s, μ.prob s * (clearBoth (D.valid (P.mode s)).1 B (phase D P f dir s)).heat

def traceLaw (f : Profile) (dir : ℝ) (μ : ProbDist S) (j : ℕ) :=
  let ν := (step D P f dir)^[j] μ
  (ν,heat D P B f dir ν)

theorem reflected (f : Profile) (dir : ℝ) :
    traceLaw D P B (reverse f) (-dir) = traceLaw D P B f dir := by
  have e : phase D P (reverse f) (-dir) = phase D P f dir := by
    funext s
    simp [phase,reverse]
  have same : step D P (reverse f) (-dir) = step D P f dir := by
    funext μ
    ext t
    simp only [step,readout,e]
  funext μ j
  simp only [traceLaw,same,e,heat]

theorem paired (a : ℝ) :
    traceLaw D P B (linear (-a)) (-1) = traceLaw D P B (linear a) 1 := by
  have e : linear (-a) = reverse (linear a) := by
    apply Subtype.ext
    funext t
    simp [linear,reverse]
  rw [e,reflected]

variable {η c : ℝ}

/-- The same pressure constant works on both branches. -/
theorem paired_field (he : 0 < η) (hc : 0 < c) (p : ℝ → ℝ)
    (cons : Conserved D c (rate D η c) p) :
    ∃ Λ : ℝ, ∀ x : Vec 4,
      einsteinL (linear (rate D η c)) Λ x =
        couplingConstant D.ħ η • stress D c (rate D η c) p x ∧
      einsteinL (linear (-rate D η c)) Λ x =
        couplingConstant D.ħ η • stress D c (-rate D η c) (fun t => p (-t)) x := by
  obtain ⟨z,e⟩ := (pressure D c _ _).mp cons
  refine ⟨_,fun x => ⟨field_at D he hc rfl p z e x,
    field_at D he hc (neg_sq _) _ z ?_ x⟩⟩
  intro t
  simp [e,enthalpy]

/-- With the chart held fixed, the same nonzero null probe distinguishes
the two small-amplitude entropy limits away from the origin. -/
theorem oriented (h : Temporal D) (active : 0 < strength D)
    {a : ℝ} (ha : 0 < a) {x k : Vec 4} (hx : 0 < x 0) (hk : IsNull k) :
    Sampling.coefficient D (probe (linear a) x k) <
      Sampling.coefficient D (probe (linear (-a)) x k) := by
  unfold Sampling.coefficient
  rw [Conformal.response D h,Conformal.response D h]
  apply mul_lt_mul_of_pos_right _ (sq_pos_of_ne_zero (HorizonPencil.null_time_ne_zero hk))
  apply mul_lt_mul_of_pos_right _ active
  apply Real.exp_lt_exp.mpr
  simp only [linear,neg_mul]
  linarith [mul_pos ha hx]

/-- Even access to all step laws and mean reset heats for every initial
memory distribution cannot decide which branch was used if the chart
orientation is also reflected. -/
theorem no_selector (h : Temporal D) (he : 0 < η) (hc : 0 < c)
    (active : 0 < strength D) :
    ¬ ∃ decideBranch : (ProbDist S → ℕ → ProbDist S × ℝ) → Prop,
      ∀ (f : Profile) (dir : ℝ), Matches D η c f → (dir = 1 ∨ dir = -1) →
        (decideBranch (traceLaw D P B f dir) ↔ 0 < f.d1.1 0) := by
  rintro ⟨classify,correct⟩
  obtain ⟨plus,minus⟩ := branches D h he hc
  have ha : 0 < rate D η c := Real.sqrt_pos.mpr (div_pos active (by positivity))
  have p := correct _ 1 plus (.inl rfl)
  have m := correct _ (-1) minus (.inr rfl)
  rw [paired,first] at m
  rw [first] at p
  exact (neg_neg_of_pos ha).not_gt (m.mp (p.mpr ha))

/-- Endless registration in increasing chart time differs even though
the controller data agree in the two locally oriented experiments. -/
theorem clock_separates (h : Temporal D) (he : 0 < η) (hc : 0 < c)
    (active : 0 < strength D) {k : Vec 4} (hk : IsNull k) :
    let a := rate D η c
    traceLaw D P B (linear (-a)) (-1) = traceLaw D P B (linear a) 1 ∧
    (∃ C, OnRay (linear a) C ∧ Endless C) ∧
    ¬ (∃ C, OnRay (linear (-a)) C ∧ Endless C) := by
  intro a
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos active (by positivity))
  refine ⟨paired D P B a, ⟨_,ray_registrar _ ⟨1,one_pos⟩,endless_linear ha _⟩,?_⟩
  intro w
  have eq := (match_iff (linear (-a)) D h he hc active hk (by simp [linear])).mp
    ⟨(branches D h he hc).2,w⟩
  have e := congrArg (fun f : Profile => f.d1.1 0) eq
  simp only [first] at e
  change -a = a at e
  linarith

#print axioms reflected
#print axioms paired
#print axioms paired_field
#print axioms oriented
#print axioms no_selector
#print axioms clock_separates

end Feedback

namespace Calibration

open Conformal.Affine

variable (f : Profile) {a t : ℝ}

/-- The two first integrals determine the drive, including for nonlinear profiles. -/
theorem envelope (ode : Solves f a) (init : f.1 0 = 0) (t : ℝ) :
    2*a * Real.exp (-f.1 t) =
      (a - f.d1.1 0) * Real.exp (a*t) + (a + f.d1.1 0) * Real.exp (-(a*t)) := by
  have neg : Solves f (-a) := fun s => by rw [ode,neg_sq]
  have u := congrArg (· * Real.exp (a*t)) (invariant f ode init t)
  have v := congrArg (· * Real.exp (-(a*t))) (invariant f neg init t)
  rw [mul_assoc,← Real.exp_add,sub_add_cancel] at u
  rw [mul_assoc,← Real.exp_add,neg_mul,sub_add_cancel] at v
  linear_combination u - v

theorem limits (ha : 0 < a) (ode : Solves f a) (init : f.1 0 = 0) :
    -a ≤ f.d1.1 0 ∧ f.d1.1 0 ≤ a := by
  have aux (g : Profile) (o : Solves g a) (z : g.1 0 = 0) : g.d1.1 0 ≤ a := by
    by_contra! h
    rw [expanding g ha o z h.le,first] at h
    exact lt_irrefl _ h
  have e := aux (reverse f) (reversed f ode) (by simp [reverse,init])
  rw [reverse_first,neg_zero] at e
  exact ⟨by linarith,aux f ode init⟩

theorem drive_bounds (ha : 0 < a) (ode : Solves f a) (init : f.1 0 = 0) (ht : 0 < t) :
    Real.exp (-(a*t)) ≤ Real.exp (-f.1 t) ∧ Real.exp (-f.1 t) ≤ Real.exp (a*t) := by
  obtain ⟨lo,hi⟩ := limits f ha ode init
  have pos := mul_pos ha ht
  have gap := sub_pos.mpr (Real.exp_lt_exp.mpr (show -(a*t) < a*t by linarith))
  have e := envelope f ode init t
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < 2*a by positivity)
    linarith only [e,mul_nonneg (sub_nonneg.mpr hi) gap.le]
  · apply le_of_mul_le_mul_left _ (show 0 < 2*a by positivity)
    linarith only [e,mul_nonneg (show 0 ≤ a + f.d1.1 0 by linarith) gap.le]

/-- Calibration is chosen before knowing the branch. -/
def scale (a t : ℝ) := Real.pi / 2 / Real.exp (a*t)

variable {q : ℝ} (hq : 0 < q)

def reading (a t : ℝ) :=
  (outcome hq (scale a t * Real.exp (-f.1 t))).prob 1

def decode (q a t p : ℝ) :=
  Real.arcsin (Real.sqrt ((p - excited q) / contrast q)) / scale a t

theorem recover_bounded {b : ℝ} (bound : a ≤ b) (cold : q < 1) (ha : 0 < a) (ode : Solves f a)
    (init : f.1 0 = 0) (ht : 0 < t) :
    decode q b t (reading f hq b t) = Real.exp (-f.1 t) := by
  have c : 0 < contrast q := by
    unfold contrast excited
    rw [sub_pos,← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith
  have s : 0 < scale b t := by unfold scale; positivity
  have lo := mul_pos s (Real.exp_pos (-f.1 t))
  have hi := mul_le_mul_of_nonneg_left
    ((drive_bounds f ha ode init ht).2.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right bound ht.le))) s.le
  rw [show scale b t * Real.exp (b*t) = Real.pi / 2 from
    div_mul_cancel₀ _ (Real.exp_pos _).ne'] at hi
  have sn := Real.sin_nonneg_of_nonneg_of_le_pi lo.le (hi.trans (by linarith [Real.pi_pos]))
  rw [decode,reading,born,after,add_sub_cancel_left,← contrast,mul_div_cancel_left₀ _ c.ne',
    Real.sqrt_sq sn,Real.arcsin_sin (by linarith [Real.pi_pos]) hi,mul_div_cancel_left₀ _ s.ne']

theorem recover_drive (cold : q < 1) (ha : 0 < a) (ode : Solves f a)
    (init : f.1 0 = 0) (ht : 0 < t) :
    decode q a t (reading f hq a t) = Real.exp (-f.1 t) :=
  recover_bounded f hq le_rfl cold ha ode init ht

/-- The gap to the expanding slope sets the upper bound on affine writes. -/
def deficit (q a t p : ℝ) :=
  2*a * (decode q a t p - Real.exp (-(a*t))) / (Real.exp (a*t) - Real.exp (-(a*t)))

theorem recover (cold : q < 1) (ha : 0 < a) (ode : Solves f a)
    (init : f.1 0 = 0) (ht : 0 < t) :
    deficit q a t (reading f hq a t) = a - f.d1.1 0 := by
  have pos := mul_pos ha ht
  have gap := sub_pos.mpr (Real.exp_lt_exp.mpr (show -(a*t) < a*t by linarith))
  rw [deficit,recover_drive f hq cold ha ode init ht,div_eq_iff gap.ne']
  linear_combination envelope f ode init t

theorem reconstruct (cold : q < 1) (ha : 0 < a) (ode : Solves f a)
    (init : f.1 0 = 0) (ht : 0 < t) (u : ℝ) :
    let d := deficit q a t (reading f hq a t)
    Real.exp (-f.1 u) =
      (d * Real.exp (a*u) + (2*a-d) * Real.exp (-(a*u))) / (2*a) := by
  dsimp only
  rw [recover f hq cold ha ode init ht,eq_div_iff (by positivity : 2*a ≠ 0)]
  linear_combination envelope f ode init u

theorem capacity (cold : q < 1) (ha : 0 < a) (ode : Solves f a)
    (init : f.1 0 = 0) (ht : 0 < t) :
    let d := deficit q a t (reading f hq a t)
    ((∃ C, OnRay f C ∧ Endless C) ↔ d = 0) ∧
    (0 < d → ∀ C, OnRay f C → ∀ u : ℝ, 0 ≤ u → (C.count u : ℝ) < C.channel.rate / d) := by
  dsimp only
  rw [recover f hq cold ha ode init ht,selection f ha ode init]
  refine ⟨⟨?_,fun e => expanding f ha ode init (by linarith)⟩,
    fun pos C ray _ hu => finite_writes f ode init (sub_pos.mp pos) C ray hu⟩
  rintro rfl
  rw [first,sub_self]

open Matrix Landauer MeasurementAsErasure

variable {n : ℕ} (D : ArrayData 4 n) (i : Fin n) (k : Vec 4)

/-- Rescale a visible ray to implement the calibration with the feedback controller. -/
def instrument (a t : ℝ) : Feedback.Policy n Unit where
  mode _ := i
  time _ := t
  ray _ := (scale a t / (D.row i ⬝ᵥ k)) • k
  update _ _ := ()

def measured (a t : ℝ) :=
  (sndDist (Feedback.readout D (instrument D i k a t) f 1 ())).prob 1

theorem implements (hit : D.row i ⬝ᵥ k ≠ 0) (a t : ℝ) :
    measured f D i k a t = reading f (D.valid i).1 a t := by
  rw [measured,Feedback.readout,Outcomes.output]
  simp only [Feedback.phase,instrument,one_mul,Outcomes.angle,dotProduct_smul,
    smul_eq_mul,div_mul_cancel₀ _ hit,reading,mul_comm (scale a t)]

variable {η c : ℝ}

theorem identify (h : Temporal D) (he : 0 < η) (hc : 0 < c)
    (active : 0 < strength D) (hk : IsNull k) (hit : D.row i ⬝ᵥ k ≠ 0)
    (init : f.1 0 = 0) (m : Matches D η c f) (ht : 0 < t) :
    let r := rate D η c
    let d := deficit (D.base i) r t (measured f D i k r t)
    f.d1.1 0 = r - d ∧ ((∃ C, OnRay f C ∧ Endless C) ↔ d = 0) ∧
      (0 < d → ∀ C, OnRay f C → ∀ u : ℝ, 0 ≤ u → (C.count u : ℝ) < C.channel.rate / d) := by
  have ha : 0 < rate D η c := Real.sqrt_pos.mpr (div_pos active (by positivity))
  have ode := necessary D h he hc f m hk
  dsimp only
  rw [implements f D i k hit]
  refine ⟨?_,capacity f (D.valid i).1 (D.valid i).2 ha ode init ht⟩
  rw [recover f (D.valid i).1 (D.valid i).2 ha ode init ht,sub_sub_cancel]

theorem calibrated_field (h : Temporal D) (he : 0 < η) (hc : 0 < c)
    (active : 0 < strength D) (hk : IsNull k) (hit : D.row i ⬝ᵥ k ≠ 0)
    (init : f.1 0 = 0) (m : Matches D η c f) (ht : 0 < t)
    (edge : deficit (D.base i) (rate D η c) t (measured f D i k (rate D η c) t) = 0)
    (p : ℝ → ℝ) (cons : Conserved D c (rate D η c) p) :
    ∃ Λ : ℝ, ∀ x : Vec 4, einsteinL f Λ x =
      couplingConstant D.ħ η • stress D c (rate D η c) p x :=
  selected_field f D h he hc active hk init m
    ((identify f D i k h he hc active hk hit init m ht).2.1.mpr edge) p cons

/-- A supplied lower bound on the true probability suffices for a
finite-capacity certificate whenever its decoded deficit is positive. -/
theorem certified_bound (h : Temporal D) (he : 0 < η) (hc : 0 < c)
    (active : 0 < strength D) (hk : IsNull k) (hit : D.row i ⬝ᵥ k ≠ 0)
    (init : f.1 0 = 0) (m : Matches D η c f) (ht : 0 < t)
    {p : ℝ} (low : p ≤ measured f D i k (rate D η c) t)
    (pos : 0 < deficit (D.base i) (rate D η c) t p)
    (C : RegisteredClock) (ray : OnRay f C) {u : ℝ} (hu : 0 ≤ u) :
    (C.count u : ℝ) < C.channel.rate / deficit (D.base i) (rate D η c) t p := by
  let r := rate D η c
  have ha : 0 < r := Real.sqrt_pos.mpr (div_pos active (by positivity))
  have gap := sub_pos.mpr (Real.exp_lt_exp.mpr (show -(r*t) < r*t by
    linarith [mul_pos ha ht]))
  have co : 0 < contrast (D.base i) := by
    obtain ⟨b,e⟩ := D.valid i
    unfold contrast excited
    rw [sub_pos,← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith
  have le : deficit (D.base i) r t p ≤ deficit (D.base i) r t (measured f D i k r t) := by
    apply div_le_div_of_nonneg_right _ gap.le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine sub_le_sub ?_ le_rfl
    apply div_le_div_of_nonneg_right _ (by unfold scale; positivity)
    apply Real.arcsin_le_arcsin
    apply Real.sqrt_le_sqrt
    exact div_le_div_of_nonneg_right (sub_le_sub low le_rfl) co.le
  exact ((identify f D i k h he hc active hk hit init m ht).2.2 (pos.trans_le le) C ray u hu).trans_le
    (div_le_div_of_nonneg_left C.channel.rate_pos.le pos le)

#print axioms envelope
#print axioms limits
#print axioms drive_bounds
#print axioms recover_bounded
#print axioms recover_drive
#print axioms recover
#print axioms reconstruct
#print axioms capacity
#print axioms implements
#print axioms identify
#print axioms calibrated_field
#print axioms certified_bound

end Calibration

namespace Inference

open Conformal.Affine Calibration

variable (f : Profile) {a b t : ℝ}

/-- The unknown slope drops out of the three-point relation at 0, t, 2t. -/
theorem recurrence (ha : 0 < a) (ode : Solves f a) (init : f.1 0 = 0) (t : ℝ) :
    (Real.exp (-f.1 (2*t)) + 1) / (2 * Real.exp (-f.1 t)) = Real.cosh (a*t) := by
  have u := envelope f ode init t
  have v := envelope f ode init (2*t)
  have e : Real.exp (a*t) * Real.exp (-(a*t)) = 1 := by
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  rw [show a*(2*t) = a*t + a*t by ring,neg_add,Real.exp_add,Real.exp_add] at v
  rw [div_eq_iff (by positivity),Real.cosh_eq]
  apply mul_left_cancel₀ (show 2*a ≠ 0 by positivity)
  linear_combination v - (Real.exp (a*t) + Real.exp (-(a*t))) * u - 2*a * e

/-- Two probabilities use the same known upper bound on the rate. -/
def estimate (q b t p₁ p₂ : ℝ) :=
  Real.arcosh ((decode q b (2*t) p₂ + 1) / (2 * decode q b t p₁)) / t

def slope (q b t p₁ p₂ : ℝ) :=
  let r := estimate q b t p₁ p₂
  r - 2*r * (decode q b t p₁ - Real.exp (-(r*t))) /
    (Real.exp (r*t) - Real.exp (-(r*t)))

variable {q : ℝ} (hq : 0 < q)

theorem inverse (cold : q < 1) (ha : 0 < a) (bound : a ≤ b)
    (ode : Solves f a) (init : f.1 0 = 0) (ht : 0 < t) :
    let p₁ := reading f hq b t
    let p₂ := reading f hq b (2*t)
    estimate q b t p₁ p₂ = a ∧ slope q b t p₁ p₂ = f.d1.1 0 := by
  have u := recover_bounded f hq bound cold ha ode init ht
  have v := recover_bounded f hq bound cold ha ode init (show 0 < 2*t by positivity)
  dsimp only
  constructor
  · rw [estimate,v,u,recurrence f ha ode init,Real.arcosh_cosh (mul_pos ha ht).le,
      mul_div_cancel_right₀ _ ht.ne']
  · simp only [slope,estimate,v,u,recurrence f ha ode init,Real.arcosh_cosh (mul_pos ha ht).le,
      mul_div_cancel_right₀ _ ht.ne']
    have e := recover f hq cold ha ode init ht
    rw [deficit,recover_drive f hq cold ha ode init ht] at e
    rw [e,sub_sub_cancel]

variable {n : ℕ} (D : ArrayData 4 n) (i : Fin n) (k : Vec 4) {η c : ℝ}

def inferred (b t : ℝ) :=
  estimate (D.base i) b t (measured f D i k b t) (measured f D i k b (2*t))

theorem calibrated (hit : D.row i ⬝ᵥ k ≠ 0) (ha : 0 < a) (bound : a ≤ b)
    (ode : Solves f a) (init : f.1 0 = 0) (ht : 0 < t) :
    inferred f D i k b t = a ∧
    slope (D.base i) b t (measured f D i k b t) (measured f D i k b (2*t)) = f.d1.1 0 := by
  simp only [inferred,implements f D i k hit]
  exact inverse f (D.valid i).1 (D.valid i).2 ha bound ode init ht

/-- Under the constant-coefficient evolution, matching fixes precisely
the product of the entropy and area normalizations. -/
theorem match_test (h : Temporal D) (he : 0 < η) (hc : 0 < c)
    (hk : IsNull k) (hit : D.row i ⬝ᵥ k ≠ 0) (ha : 0 < a) (bound : a ≤ b)
    (ode : Solves f a) (init : f.1 0 = 0) (ht : 0 < t) :
    Matches D η c f ↔ η * c = strength D / (2 * inferred f D i k b t ^ 2) := by
  rw [(calibrated f D i k hit ha bound ode init ht).1,eq_div_iff (by positivity)]
  have e := square D he hc
  constructor
  · intro m
    rw [← necessary D h he hc f m hk 0,ode] at e
    linarith
  · intro m
    apply sufficient D h he hc
    intro u
    rw [ode]
    apply mul_left_cancel₀ (show 2 * η * c ≠ 0 by positivity)
    linarith

/-- The sum of the two displaced drives relative to the central drive
depends only on the displacement. This is a separate dynamical hypothesis. -/
def wave (t : ℝ) := Real.exp (-f.1 t)

def Stationary : Prop := ∀ u v : ℝ,
  wave f (u+v) + wave f (u-v) = wave f u * (wave f v + wave f (-v))

def velocity (t : ℝ) := -f.d1.1 t * wave f t

def acceleration (t : ℝ) := (f.d1.1 t ^ 2 - f.d1.d1.1 t) * wave f t

theorem wave_deriv (t : ℝ) : HasDerivAt (wave f) (velocity f t) t :=
  (f.differentiable t).hasDerivAt.neg.exp.congr_deriv (by simp [velocity,wave,Profile.d1,mul_comm])

theorem velocity_deriv (t : ℝ) : HasDerivAt (velocity f) (acceleration f t) t := by
  have e : HasDerivAt f.d1.1 (f.d1.d1.1 t) t := (f.d1.differentiable t).hasDerivAt
  convert e.neg.mul (wave_deriv f t) using 1
  · rfl
  unfold acceleration velocity
  rw [Pi.neg_apply]
  ring

theorem stationary_solves (stat : Stationary f)
    (origin : f.d1.1 0 ^ 2 - f.d1.d1.1 0 = a ^ 2) (init : f.1 0 = 0) : Solves f a := by
  intro u
  have d (v : ℝ) : velocity f (u+v) - velocity f (u-v) =
      wave f u * (velocity f v - velocity f (-v)) := by
    have l := ((wave_deriv f (u+v)).comp v ((hasDerivAt_id' v).const_add u)).add
      ((wave_deriv f (u-v)).comp v ((hasDerivAt_id' v).const_sub u))
    have r := ((wave_deriv f v).add ((wave_deriv f (-v)).comp v
      (hasDerivAt_id' v).neg)).const_mul (wave f u)
    have eq : ((fun x => wave f (u+x)) + fun x => wave f (u-x)) =
        fun x => wave f u * (wave f x + wave f (-x)) := funext (stat u)
    simp only [Function.comp_def,eq] at l r
    simpa [sub_eq_add_neg] using l.unique r
  have l := ((velocity_deriv f (u+0)).comp 0 ((hasDerivAt_id' (0:ℝ)).const_add u)).sub
    ((velocity_deriv f (u-0)).comp 0 ((hasDerivAt_id' (0:ℝ)).const_sub u))
  have r := ((velocity_deriv f 0).sub ((velocity_deriv f (-0)).comp 0
    (hasDerivAt_id' (0:ℝ)).neg)).const_mul (wave f u)
  have eq : ((fun x => velocity f (u+x)) - fun x => velocity f (u-x)) =
      fun x => wave f u * (velocity f x - velocity f (-x)) := funext d
  simp only [Function.comp_def,eq] at l r
  have e := l.unique r
  simp [acceleration,origin,wave,init] at e
  apply mul_right_cancel₀ (Real.exp_pos (-f.1 u)).ne'
  linarith

theorem stationary_of_solves (ha : 0 < a) (ode : Solves f a)
    (init : f.1 0 = 0) : Stationary f := by
  intro u v
  have sym : wave f v + wave f (-v) = Real.exp (a*v) + Real.exp (-(a*v)) := by
    have e := envelope f ode init (-v)
    rw [mul_neg,neg_neg] at e
    unfold wave
    apply mul_left_cancel₀ (show 2*a ≠ 0 by positivity)
    linear_combination envelope f ode init v + e
  rw [sym]
  have p := envelope f ode init (u+v)
  have m := envelope f ode init (u-v)
  rw [mul_add,neg_add,Real.exp_add,Real.exp_add] at p
  rw [sub_eq_add_neg u v,mul_add,mul_neg,neg_add,neg_neg,Real.exp_add,Real.exp_add] at m
  unfold wave
  apply mul_left_cancel₀ (show 2*a ≠ 0 by positivity)
  linear_combination p + m - (Real.exp (a*v) + Real.exp (-(a*v))) * envelope f ode init u

/-- Global matching splits into a shift law and one scalar normalization.
No known value of the rate is needed to state the shift law. -/
theorem match_iff_stationary (h : Temporal D) (he : 0 < η) (hc : 0 < c)
    (active : 0 < strength D) (hk : IsNull k) (init : f.1 0 = 0) :
    Matches D η c f ↔ Stationary f ∧
      2 * η * c * (f.d1.1 0 ^ 2 - f.d1.d1.1 0) = strength D := by
  constructor
  · intro m
    have ha : 0 < rate D η c := Real.sqrt_pos.mpr (div_pos active (by positivity))
    have ode := necessary D h he hc f m hk
    exact ⟨stationary_of_solves f ha ode init,by rw [ode,square D he hc]⟩
  · rintro ⟨stat,norm⟩
    apply sufficient D h he hc
    apply stationary_solves f stat _ init
    apply mul_left_cancel₀ (show 2*η*c ≠ 0 by positivity)
    rw [norm,square D he hc]

/-- With positive bounded curvature at the origin and the shift law, the
two thermal probabilities determine exactly which normalizations match. -/
theorem observed_match (h : Temporal D) (he : 0 < η) (hc : 0 < c)
    (hk : IsNull k) (hit : D.row i ⬝ᵥ k ≠ 0) (init : f.1 0 = 0)
    (stat : Stationary f) (pos : 0 < f.d1.1 0 ^ 2 - f.d1.d1.1 0)
    (bound : Real.sqrt (f.d1.1 0 ^ 2 - f.d1.d1.1 0) ≤ b) (ht : 0 < t) :
    Matches D η c f ↔ η * c = strength D / (2 * inferred f D i k b t ^ 2) :=
  match_test f D i k h he hc hk hit (Real.sqrt_pos.mpr pos) bound
    (stationary_solves f stat (Real.sq_sqrt pos.le).symm init) init ht

#print axioms recurrence
#print axioms inverse
#print axioms calibrated
#print axioms match_test
#print axioms wave_deriv
#print axioms velocity_deriv
#print axioms stationary_solves
#print axioms stationary_of_solves
#print axioms match_iff_stationary
#print axioms observed_match

end Inference

namespace Collective

open Conformal.Affine Inference

variable {n : ℕ} (D : ArrayData 4 n) (f : Profile) (g : ℝ) (y : Fin n → ℝ → ℝ)

/-- A proposed reversible coupling. Each mode receives the common drive
weighted by its measured energy response. The scalar gain is free. -/
def Evolves : Prop :=
  (∀ t, HasDerivAt (wave f) (∑ i, D.row i 0 * y i t) t) ∧
  ∀ i t, HasDerivAt (y i) (g * D.energyWeight i * D.row i 0 * wave f t) t

theorem temperature_pos : 0 < D.temperature := by
  have := D.hp
  have := D.kp
  unfold ArrayData.temperature
  positivity

theorem energy_pos (i : Fin n) : 0 < D.energyWeight i := by
  rw [D.thermal]
  exact mul_pos (temperature_pos D) (D.positive_weight i)

theorem projection (ev : Evolves D f g y) (t : ℝ) :
    velocity f t = ∑ i, D.row i 0 * y i t :=
  (wave_deriv f t).unique (ev.1 t)

theorem collapse (x : ℝ) :
    (∑ i, D.row i 0 * (g * D.energyWeight i * D.row i 0 * x)) =
      g * D.temperature * strength D * x := by
  rw [strength,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [D.thermal]
  ring

theorem curvature (ev : Evolves D f g y) (t : ℝ) :
    f.d1.1 t ^ 2 - f.d1.d1.1 t = g * D.temperature * strength D := by
  have d : HasDerivAt (fun s => ∑ i, D.row i 0 * y i s)
      (∑ i, D.row i 0 * (g * D.energyWeight i * D.row i 0 * wave f t)) t := by
    apply HasDerivAt.fun_sum
    intro i _
    exact (ev.2 i t).const_mul _
  rw [← funext (projection D f g y ev),collapse] at d
  exact mul_right_cancel₀ (Real.exp_pos (-f.1 t)).ne' ((velocity_deriv f t).unique d)

theorem reverse_flow (ev : Evolves D f g y) :
    Evolves D (reverse f) g (fun i t => -y i (-t)) := by
  constructor
  · intro t
    have d := (ev.1 (-t)).comp t (hasDerivAt_id' t).neg
    simpa [wave,reverse,Function.comp_def,Finset.sum_neg_distrib] using! d
  · intro i t
    have d := ((ev.2 i (-t)).comp t (hasDerivAt_id' t).neg).neg
    simpa [wave,reverse,Function.comp_def] using! d

/-- This conserved form is indefinite for positive gain. -/
def invariantForm (t : ℝ) :=
  g * wave f t ^ 2 - ∑ i, y i t ^ 2 / D.energyWeight i

theorem conserved (ev : Evolves D f g y) (t : ℝ) :
    invariantForm D f g y t = invariantForm D f g y 0 := by
  have d (s : ℝ) : HasDerivAt (invariantForm D f g y) 0 s := by
    have h : HasDerivAt (fun u => ∑ i, y i u ^ 2 / D.energyWeight i)
        (∑ i, 2 * g * wave f s * (D.row i 0 * y i s)) s := by
      apply HasDerivAt.fun_sum
      intro i _
      convert ((ev.2 i s).pow 2).div_const (D.energyWeight i) using 1
      have := energy_pos D i
      field_simp
      ring
    rw [← Finset.mul_sum] at h
    convert (((ev.1 s).pow 2).const_mul g).sub h using 1
    · rfl
    ring
  exact is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
    (fun s => (d s).deriv) t 0

variable {η c : ℝ}

theorem shift (ev : Evolves D f g y) (pos : 0 < g) (active : 0 < strength D)
    (init : f.1 0 = 0) : Stationary f := by
  have p := mul_pos (mul_pos pos (temperature_pos D)) active
  apply stationary_of_solves f (Real.sqrt_pos.mpr p) _ init
  intro t
  rw [curvature D f g y ev,Real.sq_sqrt p.le]

theorem normalization (ev : Evolves D f g y) (h : Temporal D) (he : 0 < η) (hc : 0 < c)
    (active : 0 < strength D) (init : f.1 0 = 0) {k : Vec 4} (hk : IsNull k) :
    Matches D η c f ↔ 2 * η * c * g * D.temperature = 1 := by
  rw [match_iff_stationary f D k h he hc active hk init,curvature D f g y ev]
  constructor
  · intro e
    apply mul_right_cancel₀ active.ne'
    linear_combination e.2
  · intro eq
    have pos : 0 < g := by
      by_contra! hle
      have neg := mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2*η*c) hle) (temperature_pos D).le
      linarith
    exact ⟨shift D f g y ev pos active init,by linear_combination strength D * eq⟩

theorem restoring_excluded (ev : Evolves D f g y) (sgn : g ≤ 0) (h : Temporal D)
    (he : 0 < η) (hc : 0 < c) (active : 0 < strength D) (init : f.1 0 = 0)
    {k : Vec 4} (hk : IsNull k) : ¬ Matches D η c f := by
  intro m
  have eq := (normalization D f g y ev h he hc active init hk).mp m
  have neg := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2*η*c) sgn) (temperature_pos D).le
  linarith

/-- Explicit mode amplitudes for the normalized coupling. -/
def modes (i : Fin n) (t : ℝ) :=
  D.entropyWeight i * D.row i 0 * velocity f t / strength D

theorem realize (active : 0 < strength D) (norm : 2 * η * c * g * D.temperature = 1)
    (h : Temporal D) (he : 0 < η) (hc : 0 < c) {k : Vec 4} (hk : IsNull k)
    (m : Matches D η c f) : Evolves D f g (modes D f) := by
  constructor
  · intro t
    have e : (∑ i, D.row i 0 * modes D f i t) = velocity f t := by
      calc
        _ = (∑ i, D.entropyWeight i * D.row i 0 ^ 2) * velocity f t / strength D := by
          rw [Finset.sum_mul,Finset.sum_div]
          apply Finset.sum_congr rfl
          intro i _
          unfold modes
          ring
        _ = _ := mul_div_cancel_left₀ _ active.ne'
    rw [e]
    exact wave_deriv f t
  · intro i t
    have e : rate D η c ^ 2 = g * D.temperature * strength D := by
      apply mul_left_cancel₀ (show 2*η*c ≠ 0 by positivity)
      rw [square D he hc]
      linear_combination -strength D * norm
    convert ((velocity_deriv f t).const_mul (D.entropyWeight i * D.row i 0)).div_const
      (strength D) using 1
    · rfl
    rw [Inference.acceleration,necessary D h he hc f m hk t,e,D.thermal]
    field_simp

/-- No uniformly bounded drive realizes this model on the whole real line.
The proof uses both directions and does not choose an arrow. -/
theorem unbounded (ev : Evolves D f g y) (pos : 0 < g) (active : 0 < strength D)
    (init : f.1 0 = 0) (M : ℝ) : ∃ t, M < wave f t := by
  let a := Real.sqrt (g * D.temperature * strength D)
  have p := mul_pos (mul_pos pos (temperature_pos D)) active
  have ha : 0 < a := Real.sqrt_pos.mpr p
  have ode : Solves f a := fun t => (curvature D f g y ev t).trans (Real.sq_sqrt p.le).symm
  obtain ⟨t,ht⟩ := exists_gt (2*M/a)
  have big := (div_lt_iff₀ ha).mp ht
  have e := Calibration.envelope f ode init (-t)
  rw [mul_neg,neg_neg] at e
  have sum : wave f t + wave f (-t) = Real.exp (a*t) + Real.exp (-(a*t)) := by
    unfold wave
    apply mul_left_cancel₀ (show 2*a ≠ 0 by positivity)
    linear_combination Calibration.envelope f ode init t + e
  by_contra! h
  linarith [h t,h (-t),Real.add_one_le_exp (a*t),Real.exp_pos (-(a*t))]

theorem matched_unbounded (h : Temporal D) (he : 0 < η) (hc : 0 < c)
    (active : 0 < strength D) (init : f.1 0 = 0) {k : Vec 4} (hk : IsNull k)
    (m : Matches D η c f) (M : ℝ) : ∃ t, M < wave f t := by
  let gain := (2 * η * c * D.temperature)⁻¹
  have temp := temperature_pos D
  have pos : 0 < gain := by unfold gain; positivity
  have norm : 2 * η * c * gain * D.temperature = 1 := by
    unfold gain
    field_simp
  exact unbounded D f gain _ (realize D f gain active norm h he hc hk m) pos active init M

theorem collective_field (ev : Evolves D f g y) (norm : 2 * η * c * g * D.temperature = 1)
    (h : Temporal D) (he : 0 < η) (hc : 0 < c) (active : 0 < strength D)
    {k : Vec 4} (hk : IsNull k) (init : f.1 0 = 0)
    (writes : ∃ C, OnRay f C ∧ Endless C)
    (p : ℝ → ℝ) (cons : Conserved D c (rate D η c) p) :
    ∃ Λ : ℝ, ∀ x : Vec 4, einsteinL f Λ x =
      couplingConstant D.ħ η • stress D c (rate D η c) p x :=
  selected_field f D h he hc active hk init
    ((normalization D f g y ev h he hc active init hk).mpr norm) writes p cons

#print axioms temperature_pos
#print axioms energy_pos
#print axioms projection
#print axioms collapse
#print axioms curvature
#print axioms reverse_flow
#print axioms conserved
#print axioms shift
#print axioms normalization
#print axioms restoring_excluded
#print axioms realize
#print axioms unbounded
#print axioms matched_unbounded
#print axioms collective_field

end Collective

namespace Quadrature

open Conformal.Affine Inference Filter Topology

variable {a : ℝ} (θ : ℝ → ℝ)

/-- The chart speed of a unit circular oscillator is proportional to the
product of the two quadratures. Only one open quadrant is used. -/
def Clock (a : ℝ) : Prop :=
  Real.tan (θ 0) = 1 ∧ ∀ t, 0 < θ t ∧ θ t < Real.pi / 2 ∧
    HasDerivAt θ (a * Real.sin (θ t) * Real.cos (θ t)) t

def phase (a t : ℝ) := Real.arctan (Real.exp (a*t))

theorem exists_clock (a : ℝ) : Clock (phase a) a := by
  constructor
  · simp [phase]
  intro t
  refine ⟨Real.arctan_pos.mpr (Real.exp_pos _),Real.arctan_lt_pi_div_two _,?_⟩
  have d := (Real.hasDerivAt_arctan _).comp t ((hasDerivAt_id' t).const_mul a).exp
  apply d.congr_deriv
  simp only [phase,Real.sin_arctan,Real.cos_arctan]
  rw [mul_assoc a,div_mul_div_comm,Real.mul_self_sqrt (by positivity)]
  ring

theorem unit_energy (t : ℝ) :
    Real.sin (θ t)^2 + Real.cos (θ t)^2 = 1 :=
  Real.sin_sq_add_cos_sq _

theorem ratio_deriv (clk : Clock θ a) (t : ℝ) :
    HasDerivAt (fun s => Real.tan (θ s)) (a * Real.tan (θ t)) t := by
  obtain ⟨lo,hi,d⟩ := clk.2 t
  have co := Real.cos_pos_of_mem_Ioo (show θ t ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith [Real.pi_pos],hi⟩)
  apply ((Real.hasDerivAt_tan co.ne').comp t d).congr_deriv
  rw [Real.tan_eq_sin_div_cos]
  field_simp

theorem ratio (clk : Clock θ a) (t : ℝ) : Real.tan (θ t) = Real.exp (a*t) := by
  let r (s : ℝ) := Real.tan (θ s) / Real.exp (a*s)
  have d (s : ℝ) : HasDerivAt r 0 s := by
    apply ((ratio_deriv θ clk s).div ((hasDerivAt_id' s).const_mul a).exp
      (Real.exp_pos _).ne').congr_deriv
    ring
  have e := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
    (fun s => (d s).deriv) t 0
  simpa [r,clk.1,div_eq_iff (Real.exp_pos _).ne'] using e

/-- The mixture parameter belongs to the readout, not the oscillator. -/
def read (w t : ℝ) :=
  w * Real.tan (θ t) + (1-w) * (Real.tan (θ t))⁻¹

theorem read_eq (clk : Clock θ a) (w t : ℝ) :
    read θ w t = w * Real.exp (a*t) + (1-w) * Real.exp (-(a*t)) := by
  rw [read,ratio θ clk,Real.exp_neg]

variable (f : Profile)

theorem representation (clk : Clock θ a) (ha : 0 < a) (init : f.1 0 = 0)
    (ode : Solves f a) : ∃ w ∈ Set.Icc (0:ℝ) 1, wave f = read θ w := by
  obtain ⟨lo,hi⟩ := Calibration.limits f ha ode init
  refine ⟨(a-f.d1.1 0)/(2*a),⟨div_nonneg (by linarith) (by positivity),
    (div_le_one (by positivity)).mpr (by linarith)⟩,?_⟩
  funext t
  rw [read_eq θ clk,wave]
  field_simp
  linear_combination Calibration.envelope f ode init t

theorem solves (clk : Clock θ a) {w : ℝ} (eq : wave f = read θ w) : Solves f a := by
  let z (b t : ℝ) := Real.exp (b*t)
  have d (b t : ℝ) : HasDerivAt (z b) (b * z b t) t := by
    simpa [z,mul_comm] using ((hasDerivAt_id' t).const_mul b).exp
  have e : wave f = fun t => w * z a t + (1-w) * z (-a) t := by
    funext t
    rw [eq,read_eq θ clk]
    simp [z]
  have v : velocity f = fun t => w * (a * z a t) + (1-w) * (-a * z (-a) t) := by
    funext t
    have h := wave_deriv f t
    rw [e] at h
    exact h.unique (((d a t).const_mul w).add ((d (-a) t).const_mul (1-w)))
  intro t
  have h := velocity_deriv f t
  rw [v] at h
  have u := h.unique ((((d a t).const_mul a).const_mul w).add
    (((d (-a) t).const_mul (-a)).const_mul (1-w)))
  apply mul_right_cancel₀ (show wave f t ≠ 0 from (Real.exp_pos _).ne')
  rw [Inference.acceleration,e] at u
  rw [e]
  linear_combination u

variable {n : ℕ} (D : ArrayData 4 n) {η c : ℝ}

theorem characterization (clk : Clock θ (rate D η c)) (h : Temporal D)
    (he : 0 < η) (hc : 0 < c) (active : 0 < strength D) (init : f.1 0 = 0)
    {k : Vec 4} (hk : IsNull k) :
    Matches D η c f ↔ ∃ w ∈ Set.Icc (0:ℝ) 1, wave f = read θ w := by
  have ha : 0 < rate D η c := Real.sqrt_pos.mpr (div_pos active (by positivity))
  exact ⟨fun m => representation θ f clk ha init (necessary D h he hc f m hk),
    fun ⟨_,_,e⟩ => sufficient D h he hc f (solves θ f clk e)⟩

/-- Even a subsequence returning to the initial drive is impossible
in unchanged chart time. -/
theorem no_return (ha : 0 < a) (ode : Solves f a) (init : f.1 0 = 0)
    {s : ℕ → ℝ} (late : Tendsto s atTop atTop) :
    ¬ Tendsto (fun j => wave f (s j)) atTop (𝓝 (wave f 0)) := by
  intro back
  have small : Tendsto (fun j => Real.exp (-(a*s j))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (late.const_mul_atTop ha)
  obtain ⟨w,_,e⟩ := representation _ f (exists_clock a) ha init ode
  have eq (j : ℕ) : wave f (s j) * Real.exp (-(a*s j)) =
      w + (1-w) * Real.exp (-(a*s j)) ^ 2 := by
    rw [e,read_eq _ (exists_clock a),add_mul,mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero]
    ring
  have u := back.mul small
  simp only [eq,mul_zero] at u
  have v := tendsto_const_nhds (x := w) |>.add ((small.pow 2).const_mul (1-w))
  have z : w = 0 := by simpa using tendsto_nhds_unique v u
  have origin : wave f 0 = 1 := by simp [wave,init]
  rw [origin] at back
  simp only [e,read_eq _ (exists_clock a),z,zero_mul,sub_zero,one_mul,zero_add] at back
  exact zero_ne_one (tendsto_nhds_unique small back)

/-- This excludes any observation continuous at a recurrent starting
state, even if the observation is singular somewhere else. -/
theorem recurrent_excluded {X : Type*} [TopologicalSpace X] (path : ℝ → X) (observe : X → ℝ)
    (cont : ContinuousAt observe (path 0)) (view : ∀ t, wave f t = observe (path t))
    {s : ℕ → ℝ} (late : Tendsto s atTop atTop)
    (back : Tendsto (fun j => path (s j)) atTop (𝓝 (path 0)))
    (h : Temporal D) (he : 0 < η) (hc : 0 < c) (active : 0 < strength D)
    (init : f.1 0 = 0) {k : Vec 4} (hk : IsNull k) : ¬ Matches D η c f := by
  intro m
  have ha : 0 < rate D η c := Real.sqrt_pos.mpr (div_pos active (by positivity))
  apply no_return f ha (necessary D h he hc f m hk) init late
  simp only [view]
  exact cont.tendsto.comp back

theorem unique_phase (clk : Clock θ a) : θ = phase a := by
  funext t
  obtain ⟨lo,hi,_⟩ := clk.2 t
  rw [phase,← ratio θ clk,Real.arctan_tan (by linarith [Real.pi_pos]) hi]

theorem endpoints (clk : Clock θ a) (ha : 0 < a) :
    Tendsto (fun t => Real.cos (θ t)) atTop (𝓝 0) ∧
    Tendsto (fun t => Real.sin (θ (-t))) atTop (𝓝 0) := by
  rw [unique_phase θ clk]
  have up : Tendsto (fun t : ℝ => a*t) atTop atTop := tendsto_id.const_mul_atTop ha
  have far : Tendsto (phase a) atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (Real.tendsto_exp_atTop.comp up)
  have near : Tendsto (fun t => phase a (-t)) atTop (𝓝 0) := by
    simpa [phase,Function.comp_def] using
      (Real.continuous_arctan.tendsto 0).comp (Real.tendsto_exp_neg_atTop_nhds_zero.comp up)
  exact ⟨by simpa [Function.comp_def] using (Real.continuous_cos.tendsto _).comp far,
    by simpa [Function.comp_def] using (Real.continuous_sin.tendsto _).comp near⟩

/-- Only the pure reciprocal ratio allows endless registration
in the increasing chart direction. -/
theorem endless_iff (clk : Clock θ a) (ha : 0 < a) (init : f.1 0 = 0)
    {w : ℝ} (eq : wave f = read θ w) :
    (∃ C, OnRay f C ∧ Endless C) ↔ w = 0 := by
  rw [selection f ha (solves θ f clk eq) init]
  constructor
  · intro h
    have e := congrFun eq 1
    rw [h,wave,read_eq θ clk] at e
    simp only [linear,mul_one] at e
    have gap := sub_pos.mpr (Real.exp_lt_exp.mpr (show -a < a by linarith))
    apply mul_right_cancel₀ gap.ne'
    linarith
  · intro e
    apply Subtype.ext
    funext t
    have u := congrFun eq t
    simp [wave,read_eq θ clk,e] at u
    exact u

#print axioms exists_clock
#print axioms unit_energy
#print axioms ratio_deriv
#print axioms ratio
#print axioms read_eq
#print axioms representation
#print axioms solves
#print axioms characterization
#print axioms no_return
#print axioms recurrent_excluded
#print axioms unique_phase
#print axioms endpoints
#print axioms endless_iff

end Quadrature

namespace Evidence

open Landauer MeasurementAsErasure Outcomes Quadrature

variable {q a : ℝ} (hq : 0 < q)

/-- A latent bit with odds x is compared to a fresh thermal bit. The
pair retains the latent bit, so the comparison itself is reversible. -/
def joint {x : ℝ} (hx : 0 < x) :=
  pushDist combine ((Bank.bit hx).prod (Bank.bit hq))

theorem reversible : Function.Involutive combine := by
  unfold Function.Involutive
  decide

theorem cells {x : ℝ} (hx : 0 < x) (b r : Fin 2) :
    (joint hq hx).prob (b,r) = (Bank.bit hx).prob b * (Bank.bit hq).prob (b+r) := by
  rw [joint,pushDist_prob,Finset.sum_filter,Fintype.sum_prod_type]
  fin_cases b <;> fin_cases r <;> simp [Fin.sum_univ_two,combine,ProbDist.prod]

def evidence {x : ℝ} (hx : 0 < x) (r : Fin 2) :=
  (joint hq hx).prob (0,r) + (joint hq hx).prob (1,r)

theorem masses {x : ℝ} (hx : 0 < x) :
    evidence hq hx 1 = (q+x)/((1+x)*(1+q)) ∧
    evidence hq hx 0 = (1+x*q)/((1+x)*(1+q)) := by
  simp [evidence,cells,Bank.bit,sectorLaw,partition,weight,Fin.sum_univ_two]
  constructor <;> field_simp

def posterior {x : ℝ} (hx : 0 < x) (r : Fin 2) (b : Fin 2) :=
  (joint hq hx).prob (b,r) / evidence hq hx r

theorem update {x : ℝ} (hx : 0 < x) (b : Fin 2) :
    posterior hq hx 1 b = (Bank.bit (div_pos hx hq)).prob b ∧
    posterior hq hx 0 b = (Bank.bit (mul_pos hx hq)).prob b := by
  unfold posterior
  rw [(masses hq hx).1,(masses hq hx).2,cells,cells]
  fin_cases b <;> simp [Bank.bit,sectorLaw,partition,weight,Fin.sum_univ_two] <;>
    constructor <;> field_simp

theorem average {x : ℝ} (hx : 0 < x) (b : Fin 2) :
    evidence hq hx 1 * posterior hq hx 1 b + evidence hq hx 0 * posterior hq hx 0 b =
      (Bank.bit hx).prob b := by
  have p := masses hq hx
  have m : 0 < evidence hq hx 1 := by rw [p.1]; positivity
  have n : 0 < evidence hq hx 0 := by rw [p.2]; positivity
  rw [posterior,posterior,mul_div_cancel₀ _ m.ne',mul_div_cancel₀ _ n.ne',cells,cells,
    ← mul_add]
  have z := (Bank.bit hq).sum_eq_one
  rw [Fin.sum_univ_two] at z
  fin_cases b <;> simp [add_comm _ ((Bank.bit hq).prob 0),z]

theorem reinforces {x : ℝ} (hx : 0 < x) (cold : q < 1) :
    evidence hq hx 0 < evidence hq hx 1 ↔ 1 < x := by
  rw [(masses hq hx).1,(masses hq hx).2,div_lt_div_iff_of_pos_right (by positivity)]
  constructor
  · intro e
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr cold.le)]
  · intro e
    nlinarith [mul_pos (sub_pos.mpr e) (sub_pos.mpr cold)]

def odds (a t : ℝ) := Real.exp (2*a*t)

theorem phase_law (a t : ℝ) :
    noise (Quadrature.phase a t) = Bank.bit (show 0 < odds a t from Real.exp_pos _) := by
  have e : odds a t = Real.exp (a*t)^2 := by rw [odds,show 2*a*t = a*t+a*t by ring,
    Real.exp_add,sq]
  ext b
  fin_cases b <;> simp [noise,Quadrature.phase,Real.sin_arctan,Real.cos_arctan,div_pow,
    Real.sq_sqrt (by positivity : 0 ≤ 1 + Real.exp (a*t)^2),Bank.bit,sectorLaw,
    partition,weight,Fin.sum_univ_two,e]

def tick (q a : ℝ) := -Real.log q / (2*a)

include hq in
theorem tick_pos (cold : q < 1) (ha : 0 < a) : 0 < tick q a :=
  div_pos (neg_pos.mpr (Real.log_neg hq cold)) (by positivity)

include hq in
theorem translation (ha : 0 < a) (t : ℝ) :
    odds a (t + tick q a) = odds a t / q ∧ odds a (t - tick q a) = odds a t * q := by
  have e : 2*a*tick q a = -Real.log q := mul_div_cancel₀ _ (by positivity)
  unfold odds
  rw [mul_add,mul_sub,e,sub_neg_eq_add,Real.exp_add,Real.exp_neg,Real.exp_log hq,
    Real.exp_add,Real.exp_log hq,div_eq_mul_inv]
  exact ⟨rfl,rfl⟩

theorem conditional_phase (ha : 0 < a) (t : ℝ) (b : Fin 2) :
    let hx : 0 < odds a t := Real.exp_pos _
    posterior hq hx 1 b = (noise (Quadrature.phase a (t + tick q a))).prob b ∧
    posterior hq hx 0 b = (noise (Quadrature.phase a (t - tick q a))).prob b := by
  dsimp only
  rw [phase_law,phase_law]
  simpa only [Bank.bit,sectorLaw,(translation hq ha t).1,(translation hq ha t).2] using
    update hq (show 0 < odds a t from Real.exp_pos _) b

/-- The first comparison is unbiased. Either initial result makes its
own repetition more probable under a fresh independent comparison. -/
theorem first_pair (cold : q < 1) :
    evidence hq one_pos 1 = 1/2 ∧ evidence hq one_pos 0 = 1/2 ∧
    1/2 < evidence hq (div_pos one_pos hq) 1 ∧
    1/2 < evidence hq (mul_pos one_pos hq) 0 := by
  rw [(masses hq one_pos).1,(masses hq one_pos).2,
    (masses hq (div_pos one_pos hq)).1,(masses hq (mul_pos one_pos hq)).2]
  have e := sq_pos_of_ne_zero (sub_ne_zero.mpr cold.ne)
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> nlinarith

/-- After swapping latent and thermal inputs, the recorded marginal is
the existing quantum trial's energy outcome. -/
theorem quantum (a t : ℝ) :
    sndDist (joint hq (show 0 < odds a t from Real.exp_pos _)) =
      outcome hq (Quadrature.phase a t) := by
  rw [← output,tagged,joint,← phase_law,sndDist,sndDist,pushDist_pushDist,pushDist_pushDist]
  ext r
  rw [pushDist_prob,pushDist_prob,Finset.sum_filter,Finset.sum_filter,
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp [combine,ProbDist.prod,add_comm,mul_comm]
  rfl

variable {n : ℕ} (D : ArrayData 4 n) (i : Fin n)

theorem frequency (ha : 0 < a) :
    tick (D.base i) a = Real.pi * D.ω i / (D.κ * a) := by
  unfold tick ArrayData.base Unification.Unruh.rindlerBase
  rw [Real.log_exp]
  have := D.kp
  field_simp

/-- A fixed thermal mode gives only discrete steps. A continuum of
positive frequencies at fixed κ realizes every positive step size. -/
theorem tune {κ d : ℝ} (hk : 0 < κ) (ha : 0 < a) (hd : 0 < d) :
    ∃ ω : ℝ, 0 < ω ∧ tick (Unification.Unruh.rindlerBase ω κ) a = d := by
  refine ⟨d * κ * a / Real.pi,by positivity,?_⟩
  unfold tick Unification.Unruh.rindlerBase
  rw [Real.log_exp]
  field_simp

/-- For a fixed latent bit, the probability of a word of comparison
results factors over fresh thermal bits. -/
def likelihood (b : Fin 2) (rs : List (Fin 2)) :=
  (rs.map fun r => (Bank.bit hq).prob (b+r)).prod

def displacement (q a : ℝ) (rs : List (Fin 2)) :=
  (rs.map fun r => if r = 1 then tick q a else -tick q a).sum

theorem word (ha : 0 < a) (rs : List (Fin 2)) :
    likelihood hq 1 rs = odds a (displacement q a rs) * likelihood hq 0 rs := by
  induction rs with
  | nil => simp [likelihood,displacement,odds]
  | cons r rs ih =>
    simp only [likelihood,List.map_cons,List.prod_cons,displacement,List.sum_cons] at *
    rw [ih,add_comm _ (List.map _ rs).sum]
    fin_cases r
    · simp [← sub_eq_add_neg,(translation hq ha _).2,
        Bank.bit,sectorLaw,partition,weight,Fin.sum_univ_two]
      ring
    · simp [(translation hq ha _).1,
        Bank.bit,sectorLaw,partition,weight,Fin.sum_univ_two]
      field_simp

/-- The probability of staying on the increasing path for N trials
from a balanced prior goes to zero. -/
theorem straight_rare (cold : q < 1) :
    Filter.Tendsto (fun N => (likelihood hq 0 (List.replicate N 1) +
      likelihood hq 1 (List.replicate N 1)) / 2) Filter.atTop (nhds 0) := by
  have p := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ q / (1+q)) ((div_lt_one (by positivity)).mpr (by linarith))
  have u := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ 1 / (1+q)) ((div_lt_one (by positivity)).mpr (by linarith))
  simpa [likelihood,Bank.bit,sectorLaw,partition,weight,Fin.sum_univ_two] using
    (p.add u).div_const 2

/-- Conditioning a balanced input once realizes either displacement
with equal probability, when the frequency can be chosen for that size. -/
theorem signed_pair {κ d : ℝ} (hk : 0 < κ) (ha : 0 < a) (hd : 0 < d) :
    ∃ ω : ℝ, ∃ hw : 0 < ω,
      let hp := (Unification.Unruh.rindlerBase_mem_Ioo ω κ hw hk).1
      let hx : 0 < odds a 0 := Real.exp_pos _
      evidence hp hx 1 = 1/2 ∧ evidence hp hx 0 = 1/2 ∧
      ∀ b : Fin 2, posterior hp hx 1 b = (noise (Quadrature.phase a d)).prob b ∧
        posterior hp hx 0 b = (noise (Quadrature.phase a (-d))).prob b := by
  obtain ⟨ω,hw,e⟩ := tune hk ha hd
  obtain ⟨hp,cold⟩ := Unification.Unruh.rindlerBase_mem_Ioo ω κ hw hk
  refine ⟨ω,hw,?_,?_,?_⟩
  · simpa only [odds,mul_zero,Real.exp_zero] using (first_pair hp cold).1
  · simpa only [odds,mul_zero,Real.exp_zero] using (first_pair hp cold).2.1
  · intro b
    simpa only [e,zero_add,zero_sub] using conditional_phase hp ha 0 b

#print axioms reversible
#print axioms cells
#print axioms masses
#print axioms update
#print axioms average
#print axioms reinforces
#print axioms phase_law
#print axioms tick_pos
#print axioms translation
#print axioms conditional_phase
#print axioms first_pair
#print axioms quantum
#print axioms frequency
#print axioms tune
#print axioms word
#print axioms straight_rare
#print axioms signed_pair

end Evidence

namespace Persistence

open Evidence MeasureTheory Filter Topology

variable {q a : ℝ} (hq : 0 < q)

def overlap (q : ℝ) := 2 * (Real.sqrt q / (1+q))

include hq in
theorem contracts (cold : q < 1) : overlap q < 1 := by
  have e := Real.sq_sqrt hq.le
  have ne : Real.sqrt q ≠ 1 := by intro z; rw [z] at e; linarith
  rw [overlap,← mul_div_assoc,div_lt_one (by positivity)]
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]

/-- The two likelihoods have constant geometric mean at fixed length. -/
theorem product (rs : List (Fin 2)) :
    likelihood hq 0 rs * likelihood hq 1 rs =
      ((Real.sqrt q / (1+q)) ^ rs.length)^2 := by
  induction rs with
  | nil => simp [likelihood]
  | cons r rs ih =>
    simp only [likelihood,List.map_cons,List.prod_cons,List.length_cons] at *
    rw [mul_mul_mul_comm,ih,pow_succ _ rs.length,mul_pow _ _ 2,div_pow _ _ 2,Real.sq_sqrt hq.le]
    rw [mul_comm _ (q / (1 + q)^2)]
    congr 1
    fin_cases r <;> simp [Bank.bit,sectorLaw,partition,weight,Fin.sum_univ_two] <;> field_simp

def signed (q a : ℝ) (b : Fin 2) (rs : List (Fin 2)) :=
  if b = 1 then displacement q a rs else -displacement q a rs

theorem exact_mass (ha : 0 < a) (b : Fin 2) (rs : List (Fin 2)) :
    likelihood hq b rs =
      Real.exp (a * signed q a b rs) * (Real.sqrt q / (1+q)) ^ rs.length := by
  have p := product hq rs
  have e := word hq ha rs
  rw [odds,show 2*a*displacement q a rs = a*displacement q a rs + a*displacement q a rs by ring,
    Real.exp_add,← sq] at e
  have nonneg (i : Fin 2) : 0 ≤ likelihood hq i rs := by
    unfold likelihood
    apply List.prod_nonneg
    intro x hx
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
    exact (Bank.bit hq).nonneg _
  apply (sq_eq_sq₀ (nonneg b) (by positivity)).mp
  rw [mul_pow,← p]
  fin_cases b
  · simp [signed,e,Real.exp_neg]
    field_simp
  · simp [signed,e]
    ring

variable {v : ℝ}

theorem per_word (ha : 0 < a) (b : Fin 2) {N : ℕ} (r : Fin N → Fin 2)
    (low : signed q a b (List.ofFn r) ≤ v * N) :
    likelihood hq b (List.ofFn r) ≤ (Real.exp (a*v) * (Real.sqrt q / (1+q))) ^ N := by
  rw [exact_mass hq ha,List.length_ofFn,mul_pow,← Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left low ha.le]

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (record : Ω → ℕ → Fin 2) (b : Fin 2)

def prefixWord (N : ℕ) (x : Ω) (i : Fin N) := record x i.val

/-- Only the finite word laws are needed. Successive prefixes of the
same stream are typically very strongly dependent. -/
def Fresh : Prop := ∀ N (r : Fin N → Fin 2),
  μ {x | prefixWord record N x = r} = ENNReal.ofReal (likelihood hq b (List.ofFn r))

def position (q a : ℝ) (N : ℕ) (x : Ω) :=
  signed q a b (List.ofFn (prefixWord record N x))

theorem error (law : Fresh hq μ record b) (ha : 0 < a) (v : ℝ) (N : ℕ) :
    μ {x | position record b q a N x ≤ v * N} ≤
      ENNReal.ofReal (overlap q * Real.exp (a*v)) ^ N := by
  let S := {x | position record b q a N x ≤ v * N}
  let E (r : Fin N → Fin 2) := S ∩ {x | prefixWord record N x = r}
  let C := Real.exp (a*v) * (Real.sqrt q / (1+q))
  have small (r : Fin N → Fin 2) : μ (E r) ≤ ENNReal.ofReal (C ^ N) := by
    rcases (E r).eq_empty_or_nonempty with h|⟨x,hx,e⟩
    · simp [h]
    have low : signed q a b (List.ofFn r) ≤ v * N := by
      change prefixWord record N x = r at e
      rw [← e]
      exact hx
    apply (measure_mono (Set.inter_subset_right (s := S) (t := {x | prefixWord record N x = r}))).trans
    rw [law N r]
    exact ENNReal.ofReal_le_ofReal (per_word hq ha b r low)
  calc
    μ S ≤ μ (⋃ r ∈ Finset.univ, E r) := by
      apply measure_mono
      intro x hx
      exact Set.mem_iUnion₂.mpr ⟨prefixWord record N x,Finset.mem_univ _,hx,rfl⟩
    _ ≤ ∑ r ∈ Finset.univ, μ (E r) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _r : Fin N → Fin 2, ENNReal.ofReal (C ^ N) :=
      Finset.sum_le_sum fun r _ => small r
    _ = _ := by
      have cp : 0 ≤ C := by unfold C; positivity
      rw [show overlap q * Real.exp (a*v) = 2*C by unfold overlap C; ring,
        ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_pow cp,mul_pow]
      simp [nsmul_eq_mul]

theorem eventual (law : Fresh hq μ record b) (ha : 0 < a)
    (slow : overlap q * Real.exp (a*v) < 1) :
    ∀ᵐ x ∂μ, ∀ᶠ N : ℕ in atTop, v * N < position record b q a N x := by
  let bad (N : ℕ) := {x | position record b q a N x ≤ v * N}
  have e : ENNReal.ofReal (overlap q * Real.exp (a*v)) < 1 := by
    exact ENNReal.ofReal_lt_one.mpr slow
  have s : (∑' N, μ (bad N)) ≠ ⊤ :=
    ((tsum_le_tsum (error hq μ record b law ha v)).trans_lt
      (tsum_geometric_lt_top.mpr e)).ne
  simpa [bad] using (ae_eventually_notMem (s := bad) s)

theorem escape (law : Fresh hq μ record b) (ha : 0 < a) (cold : q < 1) :
    ∀ᵐ x ∂μ, Tendsto (fun N => position record b q a N x) atTop atTop := by
  have lt := contracts hq cold
  have p : 0 < overlap q := by unfold overlap; positivity
  let v := -Real.log (overlap q) / (2*a)
  have vp : 0 < v := div_pos (neg_pos.mpr (Real.log_neg p lt)) (by positivity)
  have slow : overlap q * Real.exp (a*v) < 1 := by
    have e : a*v < -Real.log (overlap q) := by
      unfold v
      have := Real.log_neg p lt
      field_simp
      linarith
    have u := Real.exp_lt_exp.mpr e
    rw [Real.exp_neg,Real.exp_log p] at u
    exact (mul_lt_mul_of_pos_left u p).trans_eq (mul_inv_cancel₀ p.ne')
  filter_upwards [eventual hq μ record b law ha slow] with x hx
  exact tendsto_atTop_mono' atTop (hx.mono fun _ h => h.le)
    (tendsto_natCast_atTop_atTop.const_mul_atTop vp)

def sample : Measure (Fin 2) :=
  ∑ r : Fin 2, ENNReal.ofReal ((Bank.bit hq).prob r) • Measure.dirac r

theorem atom (r : Fin 2) : sample hq {r} = ENNReal.ofReal ((Bank.bit hq).prob r) := by
  fin_cases r <;> simp [sample]

theorem sample_prob : IsProbabilityMeasure (sample hq) where
  measure_univ := by
    simp only [sample,sum_apply,smul_apply,
      measure_univ,smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (Bank.bit hq).nonneg i),
      (Bank.bit hq).sum_eq_one,ENNReal.ofReal_one]

attribute [local instance] sample_prob

def stream := Measure.infinitePi (fun _ : ℕ => sample hq)

def compareBit (b : Fin 2) (x : ℕ → Fin 2) (j : ℕ) := b + x j

theorem independent : Fresh hq (stream hq) (compareBit b) b := by
  intro N r
  let t (j : ℕ) : Set (Fin 2) := if hj : j < N then {b + r ⟨j,hj⟩} else Set.univ
  have eq : {x | prefixWord (compareBit b) N x = r} = Set.pi (Finset.range N) t := by
    ext x
    constructor
    · intro hx j hj
      have m := Finset.mem_range.mp hj
      have e := congrFun (show prefixWord (compareBit b) N x = r from hx) ⟨j,m⟩
      simp only [t,dite_eq_left m,Set.mem_singleton_iff,← e]
      exact (congrArg Prod.snd (Evidence.reversible (b,x j))).symm
    · intro hx
      funext i
      have e := hx i.val (Finset.mem_range.mpr i.isLt)
      simp only [t,dite_eq_left i.isLt,Set.mem_singleton_iff] at e
      rw [prefixWord,compareBit,e]
      exact congrArg Prod.snd (Evidence.reversible (b,r i))
  rw [eq,stream,Measure.infinitePi_pi _ (by intro j _; exact Set.toFinite _ |>.measurableSet)]
  rw [← Fin.prod_univ_eq_prod_range]
  simp only [t,dite_eq_left (Fin.isLt _),atom,likelihood,List.map_ofFn,List.prod_ofFn,Function.comp_apply]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => (Bank.bit hq).nonneg (b + r i))]

theorem probability : IsProbabilityMeasure (stream hq) := by
  unfold stream
  infer_instance

/-- With equal initial weights on the two latent values, this is the
posterior probability assigned to the specified one. -/
def confidence (b : Fin 2) (rs : List (Fin 2)) :=
  likelihood hq b rs / (likelihood hq 0 rs + likelihood hq 1 rs)

theorem confidence_eq (ha : 0 < a) (rs : List (Fin 2)) :
    confidence hq b rs = 1 / (1 + Real.exp (-(2*a*signed q a b rs))) := by
  have pos : 0 < (Real.sqrt q / (1+q)) ^ rs.length := by positivity
  rw [confidence,exact_mass hq ha,exact_mass hq ha,exact_mass hq ha,
    show 2*a*signed q a b rs = a*signed q a b rs + a*signed q a b rs by ring,
    Real.exp_neg,Real.exp_add]
  fin_cases b <;> simp [signed,Real.exp_neg] <;> field_simp
  ring

theorem persistent (ha : 0 < a) (cold : q < 1) :
    ∀ᵐ x ∂stream hq,
      Tendsto (fun N => position (compareBit b) b q a N x) atTop atTop ∧
      Tendsto (fun N => confidence hq b (List.ofFn (prefixWord (compareBit b) N x)))
        atTop (𝓝 1) := by
  filter_upwards [escape hq _ _ b (independent hq b) ha cold] with x hx
  refine ⟨hx,?_⟩
  have z := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (hx.const_mul_atTop (by positivity : 0 < 2*a))
  simp only [confidence_eq hq b ha]
  simpa [position,Function.comp_def] using (z.const_add 1).inv₀ (by norm_num)

/-- Reversals of individual steps persist even after the cumulative
sign has settled. A thermal one flips either value of the latent bit. -/
theorem reversals :
    ∀ᵐ x ∂stream hq, ∀ N : ℕ, ∃ j ≥ N, compareBit b x j ≠ b := by
  rw [ae_all_iff]
  intro N
  rw [ae_iff]
  let S := {x : ℕ → Fin 2 | ¬ ∃ j ≥ N, compareBit b x j ≠ b}
  have e (k : ℕ) : stream hq S ≤ ENNReal.ofReal ((1/(1+q))^k) := by
    have sub : S ⊆ Set.pi (↑(Finset.Ico N (N+k)) : Set ℕ) (fun _ => {(0 : Fin 2)}) := by
      intro x hx j hj
      have u : b + x j = b := by
        by_contra ne
        exact hx ⟨j,(Finset.mem_Ico.mp hj).1,ne⟩
      exact add_left_cancel (u.trans (add_zero b).symm)
    apply (measure_mono sub).trans
    rw [stream,Measure.infinitePi_pi _ (by intro i _; exact measurableSet_singleton _)]
    rw [ENNReal.ofReal_pow (by positivity : 0 ≤ 1/(1+q))]
    simp [atom,Bank.bit,sectorLaw,partition,weight,Fin.sum_univ_two]
  have z := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ 1 / (1+q)) ((div_lt_one (by positivity)).mpr (by linarith))
  have u : Tendsto (fun k : ℕ => ENNReal.ofReal ((1/(1+q))^k)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp z
  exact nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds u e)

#print axioms contracts
#print axioms product
#print axioms exact_mass
#print axioms per_word
#print axioms error
#print axioms eventual
#print axioms escape
#print axioms atom
#print axioms sample_prob
#print axioms independent
#print axioms probability
#print axioms confidence_eq
#print axioms persistent
#print axioms reversals

end Persistence

namespace SignFeedback

open Evidence Persistence Filter Topology MeasureTheory

abbrev Tape := ℕ → Fin 2

variable (x tie : Tape)

/-- At zero, a new fair bit selects the next step. Away from zero a
fresh thermal zero reinforces the current sign and a one opposes it.
The depth is unbounded, and neither input tape is modified. -/
def depth : ℕ → ℕ
  | 0 => 0
  | n+1 => if depth n = 0 ∨ x n = 0 then depth n + 1 else depth n - 1

/-- At a tie this is the proposed sign of the outgoing step. -/
def side : ℕ → Fin 2
  | 0 => tie 0
  | n+1 => if depth x (n+1) = 0 then tie (n+1) else side n

def outputBit (n : ℕ) :=
  if depth x n = 0 then side x tie n else side x tie n + x n

def dir (b : Fin 2) : ℝ := if b = 1 then 1 else -1

def score (n : ℕ) := dir (side x tie n) * (depth x n : ℝ)

theorem step (n : ℕ) :
    score x tie (n+1) = score x tie n + dir (outputBit x tie n) := by
  have e : score x tie (n+1) = dir (side x tie n) * (depth x (n+1) : ℝ) := by
    rw [score,side]
    split
    · simp_all
    · rfl
  rw [e,score,outputBit,depth]
  by_cases z : depth x n = 0
  · simp [z]
  by_cases h : x n = 0
  · simp [z,h,mul_add]
  have flip : dir (side x tie n + x n) = -dir (side x tie n) := by
    generalize side x tie n = b
    generalize x n = r at *
    fin_cases r <;> fin_cases b <;> simp_all [dir]
  simp [z,h,Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr z),flip]
  ring

theorem cumulative (n : ℕ) :
    score x tie n = ∑ j ∈ Finset.range n, dir (outputBit x tie j) := by
  induction n with
  | zero => simp [score,depth]
  | succ n ih => rw [step,ih,Finset.sum_range_succ]

theorem tie_side {n : ℕ} (zero : depth x n = 0) : side x tie n = tie n := by
  cases n with
  | zero => rfl
  | succ n => rw [side,ite_eq_left zero]

variable {q a : ℝ} (hq : 0 < q)

include hq in
theorem radial (cold : q < 1) (ha : 0 < a) (n : ℕ) :
    position (compareBit 0) 0 q a n x ≤ depth x n * tick q a := by
  have pos := tick_pos hq cold ha
  induction n with
  | zero => simp [position,signed,displacement,depth]
  | succ n ih =>
    have e : position (compareBit 0) 0 q a (n+1) x =
        position (compareBit 0) 0 q a n x -
          (if x n = 1 then tick q a else -tick q a) := by
      unfold position signed displacement
      rw [List.ofFn_succ',List.concat_eq_append]
      have p : prefixWord (compareBit 0) n x = fun i => x i.val := by
        funext i
        simp [prefixWord,compareBit]
      simp [p,prefixWord,compareBit]
      ring
    rw [e,depth]
    by_cases h : depth x n = 0 ∨ x n = 0
    · rw [ite_eq_left h]
      push_cast
      split <;> nlinarith
    · rw [ite_eq_right h]
      have ne : depth x n ≠ 0 := fun u => h (.inl u)
      have one : x n = 1 := by
        have hn : x n ≠ 0 := fun u => h (.inr u)
        revert hn
        generalize x n = r
        fin_cases r <;> decide
      rw [ite_eq_left one,Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr ne)]
      push_cast
      nlinarith

theorem grows (cold : q < 1) :
    ∀ᵐ z ∂stream hq, Tendsto (fun n => (depth z n : ℝ)) atTop atTop := by
  filter_upwards [escape hq _ _ 0 (independent hq 0) one_pos cold] with z hz
  have p := tick_pos hq cold one_pos
  have u := tendsto_atTop_mono (radial z hq cold one_pos) hz
  simpa only [mul_div_cancel_right₀ _ p.ne'] using u.atTop_div_const p

theorem last_zero (esc : Tendsto (fun n => (depth x n : ℝ)) atTop atTop) :
    ∃ k, depth x k = 0 ∧ ∀ n > k, depth x n ≠ 0 := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (esc.eventually (eventually_gt_atTop 0))
  let S := (Finset.range (N+1)).filter (fun j => depth x j = 0)
  have ne : S.Nonempty := ⟨0,by simp [S,depth]⟩
  refine ⟨S.max' ne,(Finset.mem_filter.mp (S.max'_mem ne)).2,?_⟩
  intro n hn zero
  have lt : n < N := by
    by_contra! h
    simpa [zero] using hN n h
  exact hn.not_ge (Finset.le_max' S n (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),zero⟩))

theorem after_last {k : ℕ} (zero : depth x k = 0) (last : ∀ n > k, depth x n ≠ 0)
    (n : ℕ) (hn : k ≤ n) : side x tie n = tie k := by
  induction n, hn using Nat.le_induction with
  | base => exact tie_side x tie zero
  | succ n h ih => rw [side,ite_eq_right (last _ (by omega)),ih]

theorem selected (cold : q < 1) :
    ∀ᵐ z ∂stream hq, ∃ k, depth z k = 0 ∧ ∀ u : Tape,
      (∀ᶠ n in atTop, side z u n = u k) ∧
      Tendsto (fun n => dir (u k) * score z u n) atTop atTop ∧
      ∀ N : ℕ, ∃ j ≥ N, outputBit z u j ≠ u k := by
  filter_upwards [grows hq cold,reversals hq 0] with z esc rev
  obtain ⟨k,zero,last⟩ := last_zero z esc
  refine ⟨k,zero,fun u => ?_⟩
  have stable := after_last z u zero last
  refine ⟨eventually_atTop.2 ⟨k,stable⟩,esc.congr' ?_,?_⟩
  · filter_upwards [eventually_ge_atTop k] with n hn
    simp only [score,stable n hn,dir]
    split <;> ring
  · intro N
    obtain ⟨j,hj,h⟩ := rev (max N (k+1))
    have l : j > k := by omega
    refine ⟨j,by omega,?_⟩
    rw [outputBit,ite_eq_right (last j l),stable j l.le]
    simp [compareBit] at h
    simpa using h

/-- Conditional on any escaping thermal tape, the selected sign has
equal weights under an independent fair tie tape. -/
theorem fair (esc : Tendsto (fun n => (depth x n : ℝ)) atTop atTop) (b : Fin 2) :
    stream one_pos {u | ∀ᶠ n in atTop, side x u n = b} = 1/2 := by
  obtain ⟨k,zero,last⟩ := last_zero x esc
  have eq : {u | ∀ᶠ n in atTop, side x u n = b} =
      Set.pi (↑({k} : Finset ℕ) : Set ℕ) (fun _ => {b}) := by
    ext u
    have e : (∀ᶠ n in atTop, side x u n = b) ↔ u k = b := by
      constructor
      · intro h
        obtain ⟨n,hn,en⟩ := ((eventually_ge_atTop k).and h).exists
        exact (after_last x u zero last n hn).symm.trans en
      · intro h
        exact eventually_atTop.2 ⟨k,fun n hn => (after_last x u zero last n hn).trans h⟩
    simpa [Set.pi] using e
  let := sample_prob (show (0:ℝ) < 1 from one_pos)
  rw [eq,stream,Measure.infinitePi_pi _ (by intro i _; exact measurableSet_singleton _)]
  simp [atom,Bank.bit,sectorLaw,partition,weight]

/-- The score update can be undone if its emitted bit is retained. -/
theorem undo (n : ℕ) :
    score x tie n = score x tie (n+1) - dir (outputBit x tie n) := by
  rw [step,add_sub_cancel_right]

/-- At the level of score alone, opposite first steps can already
merge at the second step. -/
theorem merge :
    let z : Tape := fun _ => 1
    let l : Tape := fun _ => 0
    let r : Tape := fun _ => 1
    score z l 1 ≠ score z r 1 ∧ score z l 2 = score z r 2 := by
  norm_num [score,depth,side,dir]

theorem late_return (cold : q < 1) (N : ℕ) :
    stream hq {z | ∃ n ≥ N, depth z n = 0} ≤
      ENNReal.ofReal (overlap q) ^ N * (1 - ENNReal.ofReal (overlap q))⁻¹ := by
  let E (j : ℕ) := {z | depth z (N+j) = 0}
  let r := ENNReal.ofReal (overlap q)
  have bound (j : ℕ) : stream hq (E j) ≤ r ^ (N+j) := by
    have e := Persistence.error hq _ _ 0 (independent hq 0) one_pos 0 (N+j)
    simp only [mul_zero,zero_mul,Real.exp_zero,mul_one] at e
    refine le_trans (measure_mono ?_) e
    intro z hz
    change depth z (N+j) = 0 at hz
    have u := radial z hq cold one_pos (N+j)
    simpa [hz] using u
  calc
    _ ≤ stream hq (⋃ j, E j) := by
      apply measure_mono
      rintro z ⟨n,hn,h⟩
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
      exact Set.mem_iUnion.mpr ⟨j,h⟩
    _ ≤ ∑' j, stream hq (E j) := measure_iUnion_le _
    _ ≤ ∑' j, r ^ (N+j) := tsum_le_tsum bound
    _ = _ := by
      simp only [pow_add,ENNReal.tsum_mul_left,ENNReal.tsum_geometric,r]

/-- Any finite prefix still admits a continuation returning to zero.
Thus the eventual sign is not certified by any finite run. -/
theorem can_return (N : ℕ) :
    ∃ z : Tape, (∀ j < N, z j = x j) ∧ depth z (N + depth x N) = 0 := by
  let z : Tape := fun j => if j < N then x j else 1
  have same (j : ℕ) (hj : j ≤ N) : depth z j = depth x j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [depth,depth,ih (by omega),show z j = x j from ite_eq_left (by omega)]
  have run (j : ℕ) (hj : j ≤ depth x N) : depth z (N+j) = depth x N - j := by
    induction j with
    | zero => simpa using same N le_rfl
    | succ j ih =>
      rw [← Nat.add_assoc,depth,ih (by omega)]
      have pos : depth x N - j ≠ 0 := by omega
      simp [pos,z]
      omega
  exact ⟨z,fun j hj => ite_eq_left hj,by rw [run _ le_rfl,Nat.sub_self]⟩

/-- On the selected orientation the reciprocal quadrature drive tends
to zero, even though contrary steps keep occurring. -/
theorem drive_limit (cold : q < 1) (ha : 0 < a) :
    ∀ᵐ z ∂stream hq, ∀ u : Tape, ∃ b : Fin 2,
      (∀ᶠ n in atTop, side z u n = b) ∧
      Tendsto (fun n => Quadrature.read (Quadrature.phase a) 0
        (tick q a * (dir b * score z u n))) atTop (𝓝 0) := by
  filter_upwards [selected hq cold] with z hz
  obtain ⟨k,_,h⟩ := hz
  intro u
  refine ⟨u k,(h u).1,?_⟩
  have e := ((h u).2.1.const_mul_atTop (tick_pos hq cold ha)).const_mul_atTop ha
  simpa [Quadrature.read_eq _ (Quadrature.exists_clock a),Function.comp_def] using
    Real.tendsto_exp_neg_atTop_nhds_zero.comp e

#print axioms step
#print axioms cumulative
#print axioms tie_side
#print axioms radial
#print axioms grows
#print axioms last_zero
#print axioms after_last
#print axioms selected
#print axioms fair
#print axioms undo
#print axioms merge
#print axioms late_return
#print axioms can_return
#print axioms drive_limit

end SignFeedback

namespace Scatter

open SignFeedback Persistence Filter Topology MeasureTheory Landauer MeasurementAsErasure

abbrev Cell := Fin 2 × Fin 2
abbrev Stack := ℕ → Cell

/-- At zero we exchange the thermal and tie slots. Otherwise the
current sign controls a permutation of the thermal bit. -/
def gate (s : ℝ) (c : Cell) : Cell :=
  if s = 0 then c.swap else if 0 < s then (1 + c.1,c.2) else c

theorem involution (s : ℝ) : Function.Involutive (gate s) := by
  intro c
  unfold gate
  split
  · exact Prod.swap_swap _
  · split
    · exact Prod.ext (congrArg Prod.snd (Evidence.reversible (1,c.1))) rfl
    · rfl

structure World where
  value : ℝ
  incoming : Stack
  outgoing : Stack

def push (c : Cell) (v : Stack) : Stack
  | 0 => c
  | n+1 => v n

def pop (v : Stack) : Stack := fun n => v (n+1)

theorem restore (v : Stack) : push (v 0) (pop v) = v := by
  funext n
  cases n <;> rfl

def forward (w : World) : World :=
  let c := gate w.value (w.incoming 0)
  ⟨w.value + dir c.1,pop w.incoming,push c w.outgoing⟩

def backward (w : World) : World :=
  let c := w.outgoing 0
  let s := w.value - dir c.1
  ⟨s,push (gate s c) w.incoming,pop w.outgoing⟩

/-- One fixed permutation, with no external time index or blank stack. -/
def dynamics : Equiv.Perm World where
  toFun := forward
  invFun := backward
  left_inv := by
    rintro ⟨s,u,v⟩
    simp only [forward,backward,push,add_sub_cancel_right,involution s _,restore]
    rfl
  right_inv := by
    rintro ⟨s,u,v⟩
    simp only [forward,backward,push,involution _ _,sub_add_cancel,restore]
    rfl

variable (x u : Tape) (v : Stack)

def start : World := ⟨0,fun j => (x j,u j),v⟩

def run (n : ℕ) := dynamics^[n] (start x u v)

theorem gate_output (j : ℕ) :
    (gate (score x u j) (x j,u j)).1 = outputBit x u j := by
  rw [gate,outputBit,score]
  by_cases z : depth x j = 0
  · simp [z,tie_side x u z]
  have pos : 0 < (depth x j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero z
  rw [ite_eq_right z]
  generalize side x u j = b
  fin_cases b <;> simp [dir,pos,pos.ne',pos.not_gt]

theorem orbit (n : ℕ) :
    (run x u v n).value = score x u n ∧
    (∀ j, (run x u v n).incoming j = (x (n+j),u (n+j))) := by
  induction n with
  | zero => simp [run,start,score,depth]
  | succ n ih =>
    have e : run x u v (n+1) = forward (run x u v n) := Function.iterate_succ_apply' _ _ _
    rw [e]
    simp only [forward,ih.1,ih.2,Nat.add_zero,gate_output,step,pop]
    simp [Nat.add_assoc,Nat.add_comm 1]

theorem emitted (n : ℕ) :
    (run x u v (n+1)).outgoing = push (gate (score x u n) (x n,u n)) (run x u v n).outgoing := by
  have e : run x u v (n+1) = forward (run x u v n) := Function.iterate_succ_apply' _ _ _
  rw [e]
  simp only [forward,(orbit x u v n).1,(orbit x u v n).2,Nat.add_zero]

variable {q : ℝ} (hq : 0 < q)

theorem selects (cold : q < 1) :
    ∀ᵐ z ∂stream hq, ∃ k, ∀ t : Tape, ∀ past : Stack,
      Tendsto (fun n => dir (t k) * (run z t past n).value) atTop atTop ∧
      ∀ N : ℕ, ∃ j ≥ N, ((run z t past (j+1)).outgoing 0).1 ≠ t k := by
  filter_upwards [selected hq cold] with z h
  obtain ⟨k,_,lock⟩ := h
  refine ⟨k,fun t past => ?_⟩
  simp only [(orbit z t past _).1,emitted,push,gate_output]
  exact (lock t).2

variable {N : ℕ}

abbrev Block (N : ℕ) := (Fin N → Fin 2) × (Fin N → Fin 2)

def pad (p : Fin N → Fin 2) : Tape := fun n => if h : n < N then p ⟨n,h⟩ else 0

def encode (p : Block N) (i : Fin N) : Cell :=
  gate (score (pad p.1) (pad p.2) i.val) (p.1 i,p.2 i)

theorem encoded_bit (p : Block N) (i : Fin N) :
    (encode p i).1 = outputBit (pad p.1) (pad p.2) i.val := by
  rw [← gate_output]
  simp [encode,pad,i.isLt]

theorem lossless : Function.Injective (encode (N := N)) := by
  intro p r h
  have e (i : Fin N) : (p.1 i,p.2 i) = (r.1 i,r.2 i) := by
    have s : score (pad p.1) (pad p.2) i.val = score (pad r.1) (pad r.2) i.val := by
      rw [cumulative,cumulative]
      apply Finset.sum_congr rfl
      intro j hj
      let k : Fin N := ⟨j,(Finset.mem_range.mp hj).trans i.isLt⟩
      exact congrArg dir ((encoded_bit p k).symm.trans ((congrArg Prod.fst
        (congrFun h k)).trans (encoded_bit r k)))
    have eq := congrFun h i
    rw [encode,encode,s] at eq
    exact (involution _).injective eq
  exact Prod.ext (funext fun i => congrArg Prod.fst (e i))
    (funext fun i => congrArg Prod.snd (e i))

open PhaseOrbit.Retarded.Tape.Hidden.Exchange.PhaseFlow.Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Scatter.WaveSpace.Joint.Spectrum.Shared.Ladder

def inputs (N : ℕ) :=
  (iid (Bank.bit hq) N).prod (iid (Bank.bit one_pos) N)

theorem entropy (N : ℕ) :
    shannonEntropy (pushDist encode (inputs hq N)) =
      N * (shannonEntropy (Bank.bit hq) + shannonEntropy (Bank.bit one_pos)) := by
  rw [(shannonEntropy_push_eq_iff_injOn _ _).mpr lossless.injOn,inputs,
    shannonEntropy_prod,Bank.parallel,Bank.parallel,mul_add]

/-- Group the emitted direction bits and residual bits into two words. -/
def splitBlock (p : Block N) : Block N :=
  (fun i => (encode p i).1,fun i => (encode p i).2)

def visible (N : ℕ) := fstDist (pushDist splitBlock (inputs hq N))

theorem visible_entropy (N : ℕ) :
    N * shannonEntropy (Bank.bit hq) ≤ shannonEntropy (visible hq N) := by
  have inj : Function.Injective (splitBlock (N := N)) := by
    intro p r e
    apply lossless
    funext j
    exact Prod.ext (congrFun (congrArg Prod.fst e) j) (congrFun (congrArg Prod.snd e) j)
  let J := pushDist splitBlock (inputs hq N)
  have e := shannonEntropy_eq_add_condEntropy J
  have cap := (condEntropy_le J).trans (shannonEntropy_le_log_card (sndDist J))
  have fair : shannonEntropy (Bank.bit one_pos) = Real.log 2 := by
    rw [Bank.bit_entropy,Real.binEntropy]
    norm_num
    ring
  have full : shannonEntropy J = N * shannonEntropy (Bank.bit hq) + N * Real.log 2 := by
    unfold J
    rw [(shannonEntropy_push_eq_iff_injOn _ _).mpr inj.injOn,inputs,
      shannonEntropy_prod,Bank.parallel,Bank.parallel,fair]
  simp [Real.log_pow] at cap
  change _ ≤ shannonEntropy (fstDist J)
  linarith

theorem clear_visible {bath : ThermalBath}
    (proc : ThermodynamicProcess (Ω := Fin N → Fin 2) bath)
    (startLaw : proc.initial = visible hq N) (blank : Fin N → Fin 2)
    (cleared : proc.final = ProbDist.pointMass blank) :
    bath.kT * (N * shannonEntropy (Bank.bit hq)) ≤ proc.heat := by
  refine le_trans ?_ (erasure_to_pointMass_heat_ge proc blank cleared)
  rw [startLaw]
  exact mul_le_mul_of_nonneg_left (visible_entropy hq N) bath.kT_pos.le

/-- The finite block law uses exactly the gates applied by the autonomous
permutation, independently of the rest of the input and output stacks. -/
theorem block_orbit (i : Fin N) :
    let p : Block N := (fun j => x j.val,fun j => u j.val)
    encode p i = (run x u v (i.val+1)).outgoing 0 := by
  let p : Block N := (fun j => x j.val,fun j => u j.val)
  have e (j : ℕ) (hj : j ≤ N) : score (pad p.1) (pad p.2) j = score x u j := by
    induction j with
    | zero => simp [score,depth]
    | succ j ih =>
      rw [step,step,← gate_output,← gate_output,ih (by omega)]
      simp [pad,p,show j < N by omega]
  rw [emitted,push]
  change encode p i = _
  rw [encode,e _ i.isLt.le]

theorem score_merges (past : Stack) :
    let l := start (fun _ => 1) (fun _ => 0) past
    let r := start (fun _ => 1) (fun _ => 1) past
    (dynamics l).value ≠ (dynamics r).value ∧
    (dynamics (dynamics l)).value = (dynamics (dynamics r)).value ∧
    dynamics (dynamics l) ≠ dynamics (dynamics r) := by
  let z : Tape := fun _ => 1
  let a : Tape := fun _ => 0
  have e := SignFeedback.merge
  change score z a 1 ≠ score z z 1 ∧ score z a 2 = score z z 2 at e
  rw [← (orbit z a past 1).1,← (orbit z z past 1).1,
    ← (orbit z a past 2).1,← (orbit z z past 2).1] at e
  refine ⟨e.1,e.2,fun h => e.1 ?_⟩
  exact congrArg World.value (dynamics.injective h)

theorem inverse_laws : Function.LeftInverse backward forward ∧
    Function.RightInverse backward forward :=
  ⟨dynamics.left_inv,dynamics.right_inv⟩

#print axioms inverse_laws
#print axioms involution
#print axioms restore
#print axioms gate_output
#print axioms orbit
#print axioms emitted
#print axioms selects
#print axioms encoded_bit
#print axioms lossless
#print axioms entropy
#print axioms visible_entropy
#print axioms clear_visible
#print axioms block_orbit
#print axioms score_merges

end Scatter

namespace Energetics

open Scatter SignFeedback Persistence Filter Topology MeasureTheory Landauer

/-- Additive local conservation with the same cell Hamiltonian on
incoming and outgoing slots, allowing an arbitrary score potential. -/
def Balanced (H : Cell → ℝ) (V : ℝ → ℝ) : Prop :=
  ∀ s c, V s + H c = V (s + dir (gate s c).1) + H (gate s c)

theorem degenerate {H : Cell → ℝ} {V : ℝ → ℝ} (bal : Balanced H V) (c : Cell) :
    H c = H (0,0) := by
  have up := bal 0 (1,1)
  have sw := bal 0 (0,1)
  have x := bal 1 (1,0)
  have y := bal 1 (1,1)
  norm_num [gate,dir] at up sw x y
  obtain ⟨i,j⟩ := c
  fin_cases i <;> fin_cases j <;> norm_num <;> linarith

variable {q gap : ℝ} (hq : 0 < q)

def supply := (Bank.bit hq).prod (Bank.bit one_pos)

/-- A biased input law cannot be a Gibbs law for any such H. -/
theorem not_gibbs (cold : q < 1) {H : Cell → ℝ} {V : ℝ → ℝ}
    (bal : Balanced H V) (β Z : ℝ) :
    ¬ ∀ c, (supply hq).prob c = Real.exp (-β * H c) / Z := by
  intro eq
  have e := eq (1,0)
  rw [degenerate bal,← eq (0,0)] at e
  simp [supply,ProbDist.prod,Bank.bit,sectorLaw,partition,weight,Fin.sum_univ_two] at e
  field_simp at e
  linarith

/-- Dual rail encoding with one excitation per pair of modes. -/
def rails (b : Fin 2) : ℕ × ℕ := (b.val,1-b.val)

def quanta (p : ℕ × ℕ) := p.1+p.2

theorem single (b : Fin 2) : quanta (rails b) = 1 := by
  fin_cases b <;> rfl

def railEnergy (gap : ℝ) (c : Cell) :=
  gap * (quanta (rails c.1) + quanta (rails c.2) : ℕ)

theorem rail_balanced (gap : ℝ) : Balanced (railEnergy gap) (fun _ => 0) := by
  intro s c
  simp [railEnergy,single]

/-- With one gapped thermal slot and a degenerate tie slot, the
change of cell energy must be supplied by another system. -/
def energy (gap : ℝ) (c : Cell) := gap * c.1.val

def work (gap s : ℝ) (c : Cell) := energy gap (gate s c) - energy gap c

/-- The extra real coordinate is an ideal work reservoir with no lower bound. -/
def powered (gap : ℝ) : Equiv.Perm (World × ℝ) where
  toFun p := (dynamics p.1,p.2 - work gap p.1.value (p.1.incoming 0))
  invFun p :=
    let w := dynamics.symm p.1
    (w,p.2 + work gap w.value (w.incoming 0))
  left_inv := by intro p; simp
  right_inv := by intro p; simp

theorem balance (gap : ℝ) (p : World × ℝ) :
    (powered gap p).2 + energy gap ((powered gap p).1.outgoing 0) =
      p.2 + energy gap (p.1.incoming 0) := by
  change p.2 - work gap p.1.value (p.1.incoming 0) +
    energy gap (gate p.1.value (p.1.incoming 0)) = _
  unfold work
  ring

variable (x u : Tape)

def cost (gap : ℝ) (N : ℕ) :=
  ∑ j ∈ Finset.range N, work gap (score x u j) (x j,u j)

theorem battery (gap initial : ℝ) (v : Stack) (N : ℕ) :
    (powered gap)^[N] (start x u v,initial) = (run x u v N,initial - cost x u gap N) := by
  induction N with
  | zero => simp [run,cost]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    have e : run x u v (n+1) = dynamics (run x u v n) := Function.iterate_succ_apply' _ _ _
    rw [e]
    simp only [powered,Equiv.coe_fn_mk,(orbit x u v n).1,(orbit x u v n).2,
      Nat.add_zero,cost,Finset.sum_range_succ,sub_sub]

theorem local_work (gap : ℝ) (n : ℕ) (nz : depth x n ≠ 0) :
    work gap (score x u n) (x n,u n) =
      if side x u n = 1 then gap * (score x u (n+1) - score x u n) else 0 := by
  rw [step,add_sub_cancel_left,outputBit,ite_eq_right nz]
  have pos : 0 < (depth x n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero nz
  unfold work energy gate score
  generalize side x u n = b
  generalize x n = r
  fin_cases b <;> fin_cases r <;> simp [dir,pos,pos.ne',pos.not_gt]

theorem tail_cost (gap : ℝ) {k : ℕ} (zero : depth x k = 0)
    (last : ∀ n > k, depth x n ≠ 0) (n : ℕ) (hn : k+1 ≤ n) :
    cost x u gap n = cost x u gap (k+1) +
      if u k = 1 then gap * (score x u n - score x u (k+1)) else 0 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    have e : cost x u gap (n+1) =
        cost x u gap n + work gap (score x u n) (x n,u n) := Finset.sum_range_succ _ _
    rw [e,ih,local_work x u gap n (last n h),after_last x u zero last n (by omega)]
    split <;> ring

theorem draw_iff (hp : 0 < gap) (esc : Tendsto (fun n => (depth x n : ℝ)) atTop atTop) :
    Tendsto (cost x u gap) atTop atTop ↔ ∀ᶠ n in atTop, side x u n = 1 := by
  obtain ⟨k,zero,last⟩ := last_zero x esc
  have stable := after_last x u zero last
  have e := tail_cost x u gap zero last
  constructor
  · intro h
    by_cases b : u k = 1
    · exact eventually_atTop.2 ⟨k,fun n hn => (stable n hn).trans b⟩
    obtain ⟨n,hn,lt⟩ := ((eventually_ge_atTop (k+1)).and
      (h.eventually (eventually_gt_atTop (cost x u gap (k+1))))).exists
    rw [e n hn,ite_eq_right b,add_zero] at lt
    exact (lt_irrefl _ lt).elim
  · intro h
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_atTop_add_const_left _ (cost x u gap (k+1))
        ((tendsto_atTop_add_const_right _ (-score x u (k+1)) esc).const_mul_atTop hp))
    filter_upwards [h,eventually_ge_atTop (k+1)] with n en hn
    have b := (stable n (by omega)).symm.trans en
    rw [e n hn,ite_eq_left b]
    simp [score,en,dir,sub_eq_add_neg]

theorem draw_probability (cold : q < 1) (hp : 0 < gap) :
    ∀ᵐ z ∂stream hq, stream one_pos {t | Tendsto (cost z t gap) atTop atTop} = 1/2 := by
  filter_upwards [grows hq cold] with z esc
  simp only [draw_iff z _ hp esc]
  exact fair z esc 1

theorem depleted (hp : 0 < gap) (esc : Tendsto (fun n => (depth x n : ℝ)) atTop atTop)
    (plus : ∀ᶠ n in atTop, side x u n = 1) (initial : ℝ) (v : Stack) :
    ∀ᶠ n in atTop, ((powered gap)^[n] (start x u v,initial)).2 < 0 := by
  filter_upwards [((draw_iff x u hp esc).mpr plus).eventually
    (eventually_gt_atTop initial)] with n h
  rw [battery]
  exact sub_neg.mpr h

variable {n : ℕ} (D : ArrayData 4 n) (i : Fin n)

/-- The single gapped slot has exactly the array's thermal input
weights at inverse temperature 1/T, with a fair second slot. -/
theorem gibbs (c : Cell) :
    (supply (D.valid i).1).prob c =
      Real.exp (-(D.temperature)⁻¹ * energy (D.ħ * D.ω i) c) / (2 * (1 + D.base i)) := by
  have p := D.hp
  have k := D.kp
  have h := (D.valid i).1
  have e : Real.exp (-(D.temperature)⁻¹ * (D.ħ * D.ω i)) = D.base i := by
    unfold ArrayData.temperature ArrayData.base Unification.Unruh.rindlerBase
    congr 1
    field_simp
  obtain ⟨r,b⟩ := c
  fin_cases r <;> simp [supply,ProbDist.prod,Bank.bit,sectorLaw,partition,weight,energy]
  field_simp
  simpa [div_eq_mul_inv,mul_comm] using e.symm

#print axioms degenerate
#print axioms not_gibbs
#print axioms single
#print axioms rail_balanced
#print axioms balance
#print axioms battery
#print axioms local_work
#print axioms tail_cost
#print axioms draw_iff
#print axioms draw_probability
#print axioms depleted
#print axioms gibbs

end Energetics

namespace RadialBalance

open Filter Topology

/-- Each depth may contain any finite number of microstates, including
the incoming cell and internal memory. The state space may be infinite. -/
structure Model (X : Type*) where
  level : X → ℕ
  ball : ℕ → Finset X
  mem : ∀ n x, x ∈ ball n ↔ level x ≤ n
  update : Equiv.Perm X
  adjacent : ∀ x, level (update x) = level x + 1 ∨ level x = level (update x) + 1
  weight : X → ℝ
  positive : ∀ x, 0 < weight x
  invariant : ∀ x, weight (update x) = weight x

namespace Model

variable {X : Type*} (M : Model X)

def shell (n : ℕ) := (M.ball n).filter (fun x => M.level x = n)

def up (n : ℕ) := (M.shell n).filter (fun x => M.level (M.update x) = n+1)

def down (n : ℕ) := (M.shell n).filter (fun x => M.level (M.update x) ≠ n+1)

def mass (n : ℕ) := ∑ x ∈ M.shell n, M.weight x

def outward (n : ℕ) := ∑ x ∈ M.up n, M.weight x

def inward (n : ℕ) := ∑ x ∈ M.down n, M.weight x

theorem member (x : X) (n : ℕ) : x ∈ M.shell n ↔ M.level x = n := by
  simp [shell,M.mem]
  omega

theorem partition (n : ℕ) : M.outward n + M.inward n = M.mass n :=
  Finset.sum_filter_add_sum_filter_not (M.shell n)
    (fun x => M.level (M.update x) = n+1) M.weight

/-- Invariant weights imply equal total traffic across each finite cut.
No detailed balance or time reversal involution is assumed. -/
theorem flux (n : ℕ) : M.outward n = M.inward (n+1) := by
  let stay := (M.ball n).filter (fun x => M.level (M.update x) ≤ n)
  have cut : (M.ball n).filter (fun x => ¬ M.level (M.update x) ≤ n) = M.up n := by
    ext x
    simp only [up,Finset.mem_filter,M.member,M.mem]
    have := M.adjacent x
    omega
  have source : (∑ x ∈ stay, M.weight x) + M.outward n = ∑ x ∈ M.ball n, M.weight x := by
    unfold outward
    rw [← cut]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  have into (x : X) : x ∈ M.down (n+1) ↔ n < M.level x ∧ M.level (M.update x) ≤ n := by
    simp only [down,Finset.mem_filter,M.member]
    have := M.adjacent x
    omega
  classical
  have dis : Disjoint stay (M.down (n+1)) := by
    rw [Finset.disjoint_left]
    intro x h g
    exact (into x |>.mp g).1.not_ge ((M.mem n x).mp (Finset.mem_filter.mp h).1)
  have image : ∑ x ∈ stay ∪ M.down (n+1), M.weight x = ∑ x ∈ M.ball n, M.weight x := by
    refine Finset.sum_bij (fun x _ => M.update x) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_union,stay,Finset.mem_filter,M.mem,into] at hx
      rw [M.mem]
      omega
    · exact fun _ _ _ _ e => M.update.injective e
    · intro y hy
      refine ⟨M.update.symm y,?_,M.update.apply_symm_apply y⟩
      simp only [Finset.mem_union,stay,Finset.mem_filter,M.mem,into,M.update.apply_symm_apply]
      rw [M.mem] at hy
      omega
    · exact fun x _ => (M.invariant x).symm
  rw [Finset.sum_union dis] at image
  exact add_left_cancel (source.trans image.symm)

/-- Only a ratio of total shell weights is required. The same
probability law need not hold separately at each microstate. -/
def Bias (q : ℝ) : Prop := ∀ n, M.inward (n+1) = q * M.outward (n+1)

theorem origin : M.outward 0 = M.mass 0 := by
  have e : M.up 0 = M.shell 0 := by
    ext x
    simp only [up,Finset.mem_filter,M.member]
    have := M.adjacent x
    omega
  rw [outward,e,mass]

variable {q : ℝ}

theorem growth (bias : M.Bias q) (n : ℕ) : q^n * M.outward n = M.mass 0 := by
  induction n with
  | zero => simpa using M.origin
  | succ n ih =>
    rw [pow_succ,mul_assoc,← bias,← M.flux,ih]

theorem mass_formula (bias : M.Bias q) (n : ℕ) :
    q^(n+1) * M.mass (n+1) = (1+q) * M.mass 0 := by
  rw [← M.partition,bias,← M.growth bias (n+1)]
  ring

theorem divergence (bias : M.Bias q) (hq : 0 < q) (cold : q < 1)
    (start : 0 < M.mass 0) : Tendsto M.outward atTop atTop := by
  have e : M.outward = fun n : ℕ => (q⁻¹)^n * M.mass 0 := by
    funext n
    rw [inv_pow,← M.growth bias n,inv_mul_cancel_left₀ (by positivity)]
  rw [e]
  exact (tendsto_pow_atTop_atTop_of_one_lt (one_lt_inv₀ hq |>.mpr cold)).atTop_mul_const start

theorem capacity {W : ℝ} (bound : ∀ x, M.weight x ≤ W) (n : ℕ) :
    M.outward n ≤ (M.shell n).card * W := by
  calc
    _ ≤ M.mass n := by
      rw [← M.partition]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => (M.positive x).le)
    _ ≤ ∑ _x ∈ M.shell n, W := Finset.sum_le_sum fun x _ => bound x
    _ = _ := by simp

theorem required_states (bias : M.Bias q) (hq : 0 < q) {W : ℝ}
    (bound : ∀ x, M.weight x ≤ W) (n : ℕ) :
    (q⁻¹)^n * M.mass 0 ≤ (M.shell n).card * W := by
  rw [inv_pow,← M.growth bias n,inv_mul_cancel_left₀ (by positivity)]
  exact M.capacity bound n

theorem no_bounded_cells (bias : M.Bias q) (hq : 0 < q) (cold : q < 1)
    (start : 0 < M.mass 0) {W : ℝ} (pos : 0 < W) (bound : ∀ x, M.weight x ≤ W)
    (K : ℕ) : ¬ ∀ n, (M.shell n).card ≤ K := by
  intro cap
  obtain ⟨n,hn⟩ := ((M.divergence bias hq cold start).eventually
    (eventually_gt_atTop (K * W))).exists
  exact hn.not_ge ((M.capacity bound n).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cap n)) pos.le))

/-- The equilibrium weight need not factor into a cell and a potential.
Even interaction energies can be included if bounded below. -/
theorem gibbs_bound (H : X → ℝ) {β L : ℝ} (temp : 0 < β) (floor : ∀ x, L ≤ H x)
    (law : ∀ x, M.weight x = Real.exp (-β * H x)) (x : X) :
    M.weight x ≤ Real.exp (-β * L) := by
  rw [law]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (floor x) (by linarith))

variable {d : ℕ} (D : ArrayData 4 d) (i : Fin d)

theorem thermal_capacity (bias : M.Bias (D.base i)) (H : X → ℝ)
    {L : ℝ} (floor : ∀ x, L ≤ H x)
    (law : ∀ x, M.weight x = Real.exp (-(D.temperature)⁻¹ * H x)) (n : ℕ) :
    Real.exp (n * (D.ħ * D.ω i / D.temperature)) * M.mass 0 ≤
      (M.shell n).card * Real.exp (-(D.temperature)⁻¹ * L) := by
  have temp := Collective.temperature_pos D
  have p := D.hp
  have k := D.kp
  have e : (D.base i)⁻¹ = Real.exp (D.ħ * D.ω i / D.temperature) := by
    unfold ArrayData.base Unification.Unruh.rindlerBase ArrayData.temperature
    rw [← Real.exp_neg]
    congr 1
    field_simp
  rw [Real.exp_nat_mul,← e]
  exact M.required_states bias (D.valid i).1
    (M.gibbs_bound H (inv_pos.mpr temp) floor law) n

/-- If all microscopic weights are equal, one step of multiplicity
growth determines the oscillator frequency. -/
theorem selected_frequency (bias : M.Bias (D.base i)) (flat : ∀ x, M.weight x = 1)
    (start : 0 < M.mass 0) (n : ℕ) :
    D.ω i = D.κ / (2 * Real.pi) *
      Real.log ((M.up (n+1)).card / ((M.up n).card : ℝ)) := by
  have hp := (D.valid i).1
  have pos : 0 < M.outward n := pos_of_mul_pos_right
    (by rw [M.growth bias n]; exact start) (by positivity)
  have card (j : ℕ) : ((M.up j).card : ℝ) = M.outward j := by simp [outward,flat]
  have e : M.outward (n+1) / M.outward n = (D.base i)⁻¹ := by
    rw [div_eq_iff pos.ne',M.flux n,bias,inv_mul_cancel_left₀ hp.ne']
  rw [card,card,e,Real.log_inv]
  unfold ArrayData.base Unification.Unruh.rindlerBase
  rw [Real.log_exp]
  have := D.kp
  field_simp

end Model

namespace Channels

/-- At edge n there are B^n channels. Each channel has one state
pointing out from n and one pointing in from n+1. -/
abbrev State (B : ℕ) := Σ n : ℕ, Fin (B^n) × Bool

variable (B : ℕ)

def level (x : State B) := x.1 + (if x.2.2 then 1 else 0)

def flip (x : State B) : State B := ⟨x.1,x.2.1,!x.2.2⟩

theorem twice (x : State B) : flip B (flip B x) = x := by simp [flip]

def network : Model (State B) where
  level := level B
  ball n := ((Finset.range (n+1)).sigma
    (fun j => (Finset.univ : Finset (Fin (B^j) × Bool)))).filter (fun x => level B x ≤ n)
  mem n x := by
    rw [Finset.mem_filter,Finset.mem_sigma,Finset.mem_range]
    exact ⟨fun h => h.2,fun h => ⟨⟨by unfold level at h; omega,Finset.mem_univ _⟩,h⟩⟩
  update := ⟨flip B,flip B,twice B,twice B⟩
  adjacent := by
    rintro ⟨j,r,b⟩
    cases b <;> simp [flip,level]
  weight _ := 1
  positive _ := one_pos
  invariant _ := rfl

theorem outward_count (n : ℕ) : (network B).outward n = (B:ℝ)^n := by
  let f : Fin (B^n) → State B := fun i => ⟨n,i,false⟩
  have inj : Function.Injective f := by
    intro i j e
    simpa [f] using e
  have eq : (network B).up n = Finset.univ.image f := by
    ext x
    rw [Model.up,Finset.mem_filter,Model.member]
    obtain ⟨j,r,b⟩ := x
    rw [Finset.mem_image]
    constructor
    · intro h
      cases b
      · have e : j = n := h.1
        subst j
        exact ⟨r,Finset.mem_univ _,rfl⟩
      · change j+1 = n ∧ j = n+1 at h
        omega
    · rintro ⟨i,_,e⟩
      rw [← e]
      exact ⟨rfl,rfl⟩
  rw [Model.outward,eq]
  simp [network,Finset.card_image_of_injective _ inj]

theorem bias (pos : 0 < B) : (network B).Bias (B:ℝ)⁻¹ := by
  intro n
  rw [← Model.flux,outward_count,outward_count,pow_succ',inv_mul_cancel_left₀ (by positivity)]

/-- Equilibrium shell bias alone gives no pathwise escape. -/
theorem periodic (x : State B) :
    (network B).update ((network B).update x) = x := twice B x

theorem thermal_iff {d : ℕ} (D : ArrayData 4 d) (i : Fin d) (pos : 0 < B) :
    (network B).Bias (D.base i) ↔
      D.ω i = D.κ / (2 * Real.pi) * Real.log (B:ℝ) := by
  constructor
  · intro h
    have e := h 0
    rw [← Model.flux,outward_count,outward_count,pow_zero,pow_one] at e
    have bp : (0:ℝ) < B := by positivity
    have u : D.base i = (B:ℝ)⁻¹ := by
      rw [← one_div,eq_div_iff bp.ne']
      exact e.symm
    have l := congrArg Real.log u
    unfold ArrayData.base Unification.Unruh.rindlerBase at l
    rw [Real.log_exp,Real.log_inv] at l
    have k := D.kp
    field_simp at l ⊢
    linarith
  · intro h
    have k := D.kp
    have e : D.base i = (B:ℝ)⁻¹ := by
      unfold ArrayData.base Unification.Unruh.rindlerBase
      rw [h,show -2 * Real.pi * (D.κ / (2 * Real.pi) * Real.log (B:ℝ)) / D.κ =
        -Real.log (B:ℝ) by field_simp,Real.exp_neg,Real.exp_log (by positivity)]
    rw [e]
    exact bias B pos

end Channels

#print axioms Model.member
#print axioms Model.partition
#print axioms Model.flux
#print axioms Model.origin
#print axioms Model.growth
#print axioms Model.mass_formula
#print axioms Model.divergence
#print axioms Model.capacity
#print axioms Model.required_states
#print axioms Model.no_bounded_cells
#print axioms Model.gibbs_bound
#print axioms Model.thermal_capacity
#print axioms Model.selected_frequency
#print axioms Channels.twice
#print axioms Channels.outward_count
#print axioms Channels.bias
#print axioms Channels.periodic
#print axioms Channels.thermal_iff

end RadialBalance

namespace Routing

open RadialBalance RadialBalance.Channels Filter Topology

variable {B : ℕ} (pos : 0 < B)

def extend {n : ℕ} (r : Fin (B^n)) : Fin (B^(n+1)) :=
  ⟨r.val,r.isLt.trans_le (Nat.pow_le_pow_right pos (Nat.le_succ n))⟩

/-- At each vertex, pair the arriving channels with equally indexed
outward ones. Extra channels reflect. This operation preserves depth. -/
def scatter : State B → State B
  | ⟨n,r,true⟩ => ⟨n+1,extend pos r,false⟩
  | ⟨0,r,false⟩ => ⟨0,r,false⟩
  | ⟨n+1,r,false⟩ =>
    if h : r.val < B^n then ⟨n,⟨r.val,h⟩,true⟩ else ⟨n+1,r,false⟩

theorem involution : Function.Involutive (scatter pos) := by
  rintro ⟨n,r,b⟩
  cases b
  · cases n with
    | zero => rfl
    | succ n =>
      by_cases h : r.val < B^n
      · rw [scatter,dite_eq_left h,scatter]
        rfl
      · rw [scatter,dite_eq_right h,scatter,dite_eq_right h]
  · rw [scatter,scatter,dite_eq_left (show (extend pos r).val < B^n from r.isLt)]
    rfl

theorem preserves (x : State B) : level B (scatter pos x) = level B x := by
  obtain ⟨n,r,b⟩ := x
  cases b
  · cases n with
    | zero => rfl
    | succ n => rw [scatter]; split <;> rfl
  · rfl

def route : Equiv.Perm (State B) where
  toFun x := scatter pos (flip B x)
  invFun x := flip B (scatter pos x)
  left_inv x := by dsimp only; rw [involution pos _,twice]
  right_inv x := by dsimp only; rw [twice,involution pos _]

theorem reversal (x : State B) :
    scatter pos (route pos (scatter pos x)) = (route pos).symm x := by
  exact involution pos _

def model : Model (State B) where
  level := level B
  ball := (network B).ball
  mem := (network B).mem
  update := route pos
  adjacent x := by
    change level B (scatter pos (flip B x)) = _ ∨ _ = level B (scatter pos (flip B x)) + 1
    rw [preserves]
    exact (network B).adjacent x
  weight _ := 1
  positive _ := one_pos
  invariant _ := rfl

theorem counts (n : ℕ) : (model pos).outward n = (B:ℝ)^n := by
  have eq : (model pos).up n = (network B).up n := by
    ext x
    simp only [Model.up,Finset.mem_filter,Model.member]
    change level B x = n ∧ level B (scatter pos (flip B x)) = n+1 ↔ _
    rw [preserves]
    rfl
  rw [Model.outward,eq]
  exact outward_count B n

theorem same_bias (q : ℝ) : (model pos).Bias q ↔ (network B).Bias q := by
  simp only [Model.Bias,← Model.flux,counts,outward_count]

theorem compatible {d : ℕ} (D : ArrayData 4 d) (i : Fin d) :
    (model pos).Bias (D.base i) ↔
      D.ω i = D.κ / (2 * Real.pi) * Real.log (B:ℝ) :=
  (same_bias pos _).trans (thermal_iff B D i pos)

theorem ray {n : ℕ} (r : Fin (B^n)) (k : ℕ) :
    level B ((route pos)^[k] ⟨n,r,false⟩) = n+k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    change level B ((route pos)^[k] ⟨n+1,extend pos r,false⟩) = _
    rw [ih]
    omega

theorem escape (x : State B) :
    Tendsto (fun k => level B ((route pos)^[k] x)) atTop atTop := by
  obtain ⟨n,r,b⟩ := x
  cases b
  · simp only [ray]
    exact tendsto_atTop_mono (fun k => Nat.le_add_left k n) tendsto_id
  · induction n with
    | zero =>
      rw [← tendsto_add_atTop_iff_nat 1]
      simp only [Function.iterate_succ_apply]
      change Tendsto (fun k => level B ((route pos)^[k] ⟨0,r,false⟩)) atTop atTop
      simp only [ray,zero_add]
      exact tendsto_id
    | succ n ih =>
      rw [← tendsto_add_atTop_iff_nat 1]
      simp only [Function.iterate_succ_apply]
      change Tendsto (fun k => level B ((route pos)^[k] (scatter pos ⟨n+1,r,false⟩))) atTop atTop
      simp only [scatter]
      split
      · exact ih _
      · simp only [ray]
        exact tendsto_atTop_mono (fun k => Nat.le_add_left k (n+1)) tendsto_id

theorem mirror (x : State B) (k : ℕ) :
    scatter pos ((route pos)^[k] (scatter pos x)) = (route pos).symm^[k] x := by
  induction k with
  | zero => exact involution pos x
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih]
    simp only [route,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk,involution pos _]

theorem reverse_escape (x : State B) :
    Tendsto (fun k => level B ((route pos).symm^[k] x)) atTop atTop := by
  simp only [← mirror pos,preserves]
  exact escape pos _

def root (B : ℕ) : State B := ⟨0,⟨0,by simp⟩,false⟩

theorem two_sided (k : ℕ) :
    level B ((route pos)^[k] (root B)) = k ∧ level B ((route pos).symm^[k] (root B)) = k := by
  rw [← mirror pos,preserves,show scatter pos (root B) = root B from rfl]
  simp only [root,ray,zero_add,and_self]

/-- δ is the supplied chart interval between successive depths. -/
def slope (B : ℕ) (δ : ℝ) := Real.log (B:ℝ) / (2*δ)

variable {d : ℕ} (D : ArrayData 4 d) {δ η c : ℝ}

theorem sampled_signal (hd : 0 < δ) (k : ℕ) (x : Vec 4) (hx : x 0 = k * δ) :
    signal D (linear (slope B δ)) x =
      strength D / (model pos).outward (level B ((route pos)^[k] (root B))) := by
  have hp : (0:ℝ) < B := by positivity
  rw [signal,(two_sided pos k).1,counts]
  change Real.exp (-2 * (slope B δ * x 0)) * _ = _
  rw [hx,show -2 * (slope B δ * (k * δ)) = -((k:ℝ) * Real.log (B:ℝ)) by
    unfold slope; field_simp,Real.exp_neg,Real.exp_nat_mul,Real.exp_log hp]
  ring

theorem calibrated (i : Fin d) (bias : (model pos).Bias (D.base i))
    {a : ℝ} (ha : 0 < a) : slope B (Evidence.tick (D.base i) a) = a := by
  have e := (compatible pos D i).mp bias
  have k := D.kp
  have t := Evidence.tick_pos (D.valid i).1 (D.valid i).2 ha
  rw [slope,div_eq_iff (by positivity),Evidence.frequency D i ha,e]
  field_simp

theorem entropy_on_ray (h : Temporal D) (hd : 0 < δ) (n : ℕ) (x k : Vec 4)
    (hx : x 0 = n * δ) :
    Tendsto (D.entropySignal (probe (linear (slope B δ)) x k)) (𝓝[≠] 0)
      (𝓝 (strength D / (model pos).outward (level B ((route pos)^[n] (root B))) * k 0 ^ 2)) := by
  have e := D.entropy_limit (probe (linear (slope B δ)) x k)
  rw [Conformal.response D h,sampled_signal pos D hd n x hx] at e
  exact e

theorem on_branch (i : Fin d) (bias : (model pos).Bias (D.base i))
    (h : Temporal D) (he : 0 < η) (hc : 0 < c) (active : 0 < strength D)
    (p : ℝ → ℝ) (cons : Conserved D c (rate D η c) p) :
    let a := slope B (Evidence.tick (D.base i) (rate D η c))
    Matches D η c (linear a) ∧ ∃ Λ : ℝ, ∀ x : Vec 4, einsteinL (linear a) Λ x =
      couplingConstant D.ħ η • stress D c a p x := by
  have ha : 0 < rate D η c := Real.sqrt_pos.mpr (div_pos active (by positivity))
  dsimp only
  rw [calibrated pos D i bias ha]
  exact ⟨(branches D h he hc).1,field D he hc rfl p cons⟩

/-- A matching profile cannot have weaker signal on both sides at
equal chart offsets. Its two drives sum to at least twice the initial one. -/
theorem one_side (h : Temporal D) (he : 0 < η) (hc : 0 < c)
    (active : 0 < strength D) {k : Vec 4} (hk : IsNull k)
    (f : Profile) (init : f.1 0 = 0) (m : Matches D η c f)
    (x y : Vec 4) (opposite : y 0 = -x 0) :
    strength D ≤ signal D f x ∨ strength D ≤ signal D f y := by
  let a := rate D η c
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos active (by positivity))
  have ode : Affine.Solves f a := necessary D h he hc f m hk
  have e := Calibration.envelope f ode init (-(x 0))
  rw [mul_neg,neg_neg] at e
  have sum : Real.exp (-f.1 (x 0)) + Real.exp (-f.1 (y 0)) =
      Real.exp (a*x 0) + Real.exp (-(a*x 0)) := by
    rw [opposite]
    apply mul_left_cancel₀ (show 2*a ≠ 0 by positivity)
    linear_combination Calibration.envelope f ode init (x 0) + e
  have weak (u : Vec 4) (lt : signal D f u < strength D) : Real.exp (-f.1 (u 0)) < 1 := by
    have r : Real.exp (-2*f.1 (u 0)) < 1 :=
      lt_of_mul_lt_mul_right (by simpa only [signal,one_mul] using lt :
        Real.exp (-2*f.1 (u 0)) * strength D < 1 * strength D) active.le
    rw [Real.exp_lt_one_iff] at r ⊢
    linarith
  by_contra! contra
  linarith [weak x contra.1,weak y contra.2,Real.add_one_le_exp (a*x 0),
    Real.add_one_le_exp (-(a*x 0))]

/-- The inverse channel count interpretation works on either outward
branch. A single normalized matching profile cannot realize both readings
even at the first pair of opposite sample points. -/
theorem obstruction (growth : 1 < B) (h : Temporal D) (he : 0 < η) (hc : 0 < c)
    (active : 0 < strength D) {k : Vec 4} (hk : IsNull k)
    (f : Profile) (init : f.1 0 = 0) (m : Matches D η c f)
    (x y : Vec 4) (opposite : y 0 = -x 0) :
    ¬ (signal D f x = strength D / (model pos).outward (level B (route pos (root B))) ∧
       signal D f y = strength D / (model pos).outward (level B ((route pos).symm (root B)))) := by
  rintro ⟨p,r⟩
  have e : level B (route pos (root B)) = 1 := (two_sided pos 1).1
  have u : level B ((route pos).symm (root B)) = 1 := (two_sided pos 1).2
  have z := one_side D h he hc active hk f init m x y opposite
  rw [p,r,e,u,counts,pow_one,or_self] at z
  exact (div_lt_self active (show (1:ℝ) < B by exact_mod_cast growth)).not_ge z

#print axioms involution
#print axioms preserves
#print axioms reversal
#print axioms counts
#print axioms same_bias
#print axioms compatible
#print axioms ray
#print axioms escape
#print axioms mirror
#print axioms reverse_escape
#print axioms two_sided
#print axioms sampled_signal
#print axioms calibrated
#print axioms entropy_on_ray
#print axioms on_branch
#print axioms one_side
#print axioms obstruction

end Routing

namespace TwoBranches

open Conformal.Affine Filter Topology Matrix Inference

variable (f : Profile) {a : ℝ}

/-- The product of the two first integrals is independent of chart time. -/
theorem first_integral (ode : Solves f a) (init : f.1 0 = 0) (t : ℝ) :
    Real.exp (-2 * f.1 t) * (f.d1.1 t ^ 2 - a^2) = f.d1.1 0 ^ 2 - a^2 := by
  have neg : Solves f (-a) := fun s => by rw [ode,neg_sq]
  have e := congrArg₂ (· * ·) (invariant f ode init t) (invariant f neg init t)
  rw [mul_mul_mul_comm,← Real.exp_add,show -f.1 t - a*t + (-f.1 t - -a*t) = -2*f.1 t by ring] at e
  linear_combination e

variable {n : ℕ} (D : ArrayData 4 n) {η c : ℝ}

def fluidEnthalpy (c t : ℝ) :=
  D.temperature * (Real.exp (-2 * f.1 t) * strength D) / (D.κ * c)

def fluid (c : ℝ) (p : ℝ → ℝ) (x : Vec 4) :=
  p (x 0) • minkowskiMatrix 4 + fluidEnthalpy f D c (x 0) • e00 4

theorem flux_limit (h : Temporal D) (hc : 0 < c) (p : ℝ → ℝ) (x k : Vec 4)
    (hk : IsNull k) :
    Tendsto (D.energySignal (probe f x k)) (𝓝[≠] 0)
      (𝓝 ((D.κ * c) * (k ⬝ᵥ (fluid f D c p x *ᵥ k)))) := by
  have b := D.energy_limit (probe f x k)
  rw [D.first_law,Conformal.response D h,signal] at b
  rw [fluid,quad_comb,hk.1,mul_zero,zero_add,fluidEnthalpy]
  convert b using 2
  have := D.kp
  field_simp

theorem dilution (c t : ℝ) :
    HasDerivAt (fluidEnthalpy f D c) (-2 * f.d1.1 t * fluidEnthalpy f D c t) t := by
  have d : HasDerivAt f.1 (f.d1.1 t) t := (f.differentiable t).hasDerivAt
  have e := (((d.const_mul (-2)).exp.mul_const (strength D)).const_mul D.temperature)
  unfold fluidEnthalpy
  convert e.div_const (D.κ * c) using 1
  ring

def Continuity (c : ℝ) (p : ℝ → ℝ) :=
  ∀ t, HasDerivAt (fun s => fluidEnthalpy f D c s - p s)
    (-3 * f.d1.1 t * fluidEnthalpy f D c t) t

theorem pressure_law (c : ℝ) (p : ℝ → ℝ) :
    Continuity f D c p ↔ ∃ z : ℝ, ∀ t, p t = z - fluidEnthalpy f D c t / 2 := by
  constructor
  · intro cons
    let u (t : ℝ) := fluidEnthalpy f D c t * (3/2) - (fluidEnthalpy f D c t - p t)
    have z (t : ℝ) : HasDerivAt u 0 t := by
      convert ((dilution f D c t).mul_const (3/2)).sub (cons t) using 1
      ring
    refine ⟨u 0,fun t => ?_⟩
    rw [← is_const_of_deriv_eq_zero (fun s => (z s).differentiableAt)
      (fun s => (z s).deriv) t 0]
    unfold u
    ring
  · rintro ⟨z,e⟩ t
    have d := dilution f D c t
    simp only [e]
    convert d.sub ((d.div_const 2).const_sub z) using 1
    ring

theorem field_identity (he : 0 < η) (hc : 0 < c)
    (ode : Solves f (rate D η c)) (init : f.1 0 = 0)
    (p : ℝ → ℝ) (z : ℝ) (e : ∀ t, p t = z - fluidEnthalpy f D c t / 2) (x : Vec 4) :
    einsteinL f (couplingConstant D.ħ η * z + 3 * (f.d1.1 0 ^ 2 - rate D η c ^ 2)) x =
      couplingConstant D.ħ η • fluid f D c p x := by
  have link : couplingConstant D.ħ η * fluidEnthalpy f D c (x 0) =
      2 * Real.exp (-2 * f.1 (x 0)) * rate D η c ^ 2 := by
    rw [fluidEnthalpy,couplingConstant,ArrayData.temperature,← square D he hc]
    have := D.hp
    have := D.kp
    field_simp
  have d := first_integral f ode init (x 0)
  rw [einsteinL,einstein_eq,fluid,e,smul_add,smul_smul,smul_smul]
  norm_num at link d
  congr 2
  · norm_num
    linear_combination link / 2 - 3 * d + 2 * Real.exp (-(2 * f.1 (x 0))) * ode (x 0)
  · norm_num
    linear_combination -link + 2 * Real.exp (-(2 * f.1 (x 0))) * ode (x 0)

theorem matched_field (h : Temporal D) (he : 0 < η) (hc : 0 < c)
    {k : Vec 4} (hk : IsNull k) (init : f.1 0 = 0) (m : Matches D η c f)
    (p : ℝ → ℝ) (cons : Continuity f D c p) :
    ∃ Λ : ℝ, ∀ x : Vec 4, einsteinL f Λ x = couplingConstant D.ħ η • fluid f D c p x := by
  obtain ⟨z,e⟩ := (pressure_law f D c p).mp cons
  exact ⟨_,field_identity f D he hc (necessary D h he hc f m hk) init p z e⟩

/-- Average the two reciprocal amplitudes before computing the response. -/
theorem mean_drive (a t : ℝ) :
    wave (symmetric a) t = (wave (linear a) t + wave (linear (-a)) t) / 2 := by
  simp [wave,symmetric,linear,Real.cosh_eq,add_comm]
  exact Real.exp_log (by positivity)

theorem unique_even (ha : 0 < a) (ode : Solves f a) (init : f.1 0 = 0)
    (even : ∀ t, f.1 (-t) = f.1 t) : f = symmetric a := by
  have eq : reverse f = f := Subtype.ext (funext even)
  have e := reverse_first f 0
  rw [eq,neg_zero] at e
  have z : f.d1.1 0 = 0 := by linarith
  apply Subtype.ext
  funext t
  apply neg_injective
  apply Real.exp_injective
  have u := Calibration.envelope f ode init t
  rw [z] at u
  change _ = wave (symmetric a) t
  rw [mean_drive]
  simp only [wave,linear,neg_mul,neg_neg]
  apply mul_left_cancel₀ (show 2*a ≠ 0 by positivity)
  linear_combination u

theorem squared (x : Vec 4) :
    signal D f x = wave f (x 0)^2 * strength D := by
  rw [signal,wave,sq,← Real.exp_add,show -2 * f.1 (x 0) = -f.1 (x 0) + -f.1 (x 0) by ring]

/-- The arithmetic mean of the two entropy coefficients exceeds the
coefficient of the mean drive by the variance term. -/
theorem variance (a : ℝ) (x : Vec 4) :
    (signal D (linear a) x + signal D (linear (-a)) x) / 2 =
      signal D (symmetric a) x +
        (wave (linear a) (x 0) - wave (linear (-a)) (x 0))^2 * strength D / 4 := by
  rw [squared,squared,squared,mean_drive]
  ring

theorem symmetric_field (h : Temporal D) (he : 0 < η) (hc : 0 < c) (z : ℝ) :
    let a := rate D η c
    let f := symmetric a
    let p := fun t => z - fluidEnthalpy f D c t / 2
    Matches D η c f ∧ Continuity f D c p ∧
    (∀ x k : Vec 4, IsNull k →
      Tendsto (D.energySignal (probe f x k)) (𝓝[≠] 0)
        (𝓝 ((D.κ * c) * (k ⬝ᵥ (fluid f D c p x *ᵥ k))))) ∧
    ∀ x : Vec 4, einsteinL f (couplingConstant D.ħ η * z - 3*a^2) x =
      couplingConstant D.ħ η • fluid f D c p x := by
  intro a f p
  refine ⟨sufficient D h he hc f (symmetric_solves a),
    (pressure_law f D c p).mpr ⟨z,fun _ => rfl⟩,flux_limit f D h hc p,?_⟩
  have eq := field_identity f D he hc (symmetric_solves a) (by simp [f,symmetric]) p z
    (fun _ => rfl)
  have zero : f.d1.1 0 = 0 := by simp [f,symmetric_first]
  rw [zero] at eq
  convert eq using 1
  simp [a,sub_eq_add_neg]

open Routing RadialBalance.Channels

variable {B : ℕ} (pos : 0 < B)

/-- A different readout from simply dividing by the outward count.
The two amplitudes are reciprocal and only their mean is squared. -/
theorem routed_signal {δ : ℝ} (hd : 0 < δ) (k : ℕ) (x : Vec 4)
    (hx : x 0 = k * δ) :
    let m := (model pos).outward (level B ((route pos)^[k] (root B)))
    signal D (symmetric (Routing.slope B δ)) x = (m + 2 + m⁻¹) * strength D / 4 := by
  have hp : (0:ℝ) < B := by positivity
  dsimp only
  rw [squared,mean_drive,(two_sided pos k).1,counts]
  simp only [wave,linear,neg_mul,neg_neg,hx]
  let r := Routing.slope B δ * (k * δ)
  have e : Real.exp r ^ 2 = (B:ℝ)^k := by
    rw [sq,← Real.exp_add,show r+r = (k:ℝ) * Real.log (B:ℝ) by
      unfold r Routing.slope; field_simp; ring,Real.exp_nat_mul,Real.exp_log hp]
  rw [Real.exp_neg,← e]
  have p := Real.exp_pos r
  change (((Real.exp r)⁻¹ + Real.exp r) / 2)^2 * _ = _
  field_simp
  ring

/-- Averaging the two responses after squaring cannot produce an even
matching profile at a nonzero offset in the active model. -/
theorem excludes_response_mean (h : Temporal D) (he : 0 < η) (hc : 0 < c)
    (active : 0 < strength D) {k : Vec 4} (hk : IsNull k)
    (init : f.1 0 = 0) (m : Matches D η c f) (even : ∀ t, f.1 (-t) = f.1 t)
    (x : Vec 4) (hx : x 0 ≠ 0) :
    let a := rate D η c
    signal D f x < (signal D (linear a) x + signal D (linear (-a)) x) / 2 := by
  intro a
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos active (by positivity))
  have ne : wave (linear a) (x 0) ≠ wave (linear (-a)) (x 0) := by
    simp only [wave,linear,neg_mul,neg_neg,ne_eq,Real.exp_eq_exp]
    intro eq
    exact (mul_ne_zero ha.ne' hx) (by linarith)
  rw [unique_even f ha (necessary D h he hc f m hk) init even,variance]
  exact lt_add_of_pos_right _ (div_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
    active) (by norm_num))

#print axioms first_integral
#print axioms flux_limit
#print axioms dilution
#print axioms pressure_law
#print axioms field_identity
#print axioms matched_field
#print axioms mean_drive
#print axioms unique_even
#print axioms squared
#print axioms variance
#print axioms symmetric_field
#print axioms routed_signal
#print axioms excludes_response_mean

end TwoBranches

namespace PulsePair

open Landauer MeasurementAsErasure Matrix Filter Topology Inference
open PhaseOrbit.Retarded.Tape.Hidden.Exchange.PhaseFlow.Pointer.Wave.Box.MixedPort.Compare
  (classicalState classical_entropy)

variable {q : ℝ} (hq : 0 < q)

def turn (x : ℝ) (ρ : DensityMatrix (Fin 2)) :=
  unitaryConjDensity (Response.unitary x) ρ

theorem addition (y x : ℝ) : rotate y * rotate x = rotate (x+y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotate,Matrix.mul_apply,Fin.sum_univ_two,Real.cos_add,Real.sin_add,
      -Complex.ofReal_cos,-Complex.ofReal_sin] <;> ring

theorem compose (x y : ℝ) (ρ : DensityMatrix (Fin 2)) :
    turn y (turn x ρ) = turn (x+y) ρ := by
  apply DensityMatrix.ext
  simp only [turn,unitaryConjDensity,unitaryConj,← addition y x,
    Matrix.conjTranspose_mul,Matrix.mul_assoc]

/-- Same two rotations, with optional energy dephasing at the midpoint. -/
def finalState (cut : Bool) (x y : ℝ) :=
  let ρ := turn x (classicalState (Bank.bit hq))
  pinchDensity id (turn y (if cut then pinchDensity id ρ else ρ))

def increase (cut : Bool) (x y : ℝ) :=
  vonNeumannEntropy (finalState hq cut x y) - vonNeumannEntropy (classicalState (Bank.bit hq))

theorem uncut (x y : ℝ) : finalState hq false x y = (trial hq (x+y)).state 1 := by
  simp only [finalState,Bool.false_eq_true,ite_false,compose]
  rfl

theorem uncut_gain (x y : ℝ) : increase hq false x y = gain hq (x+y) := by
  rw [increase,uncut]
  rfl

theorem measured (ρ : DensityMatrix (Fin 2)) (y : ℝ) :
    (diagDist (pinchDensity id (turn y (pinchDensity id ρ)))).prob 1 =
      (diagDist ρ).prob 1 + (1 - 2 * (diagDist ρ).prob 1) * Real.sin y ^ 2 := by
  have e := (diagDist ρ).sum_eq_one
  rw [Fin.sum_univ_two] at e
  have b : (ρ.mat 0 0).re = 1 - (ρ.mat 1 1).re := eq_sub_of_add_eq e
  simp [turn,diagDist,pinchDensity_mat,pinch_apply,unitaryConjDensity,unitaryConj,rotate,
    Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,vecMul,dotProduct,b,
    -Complex.ofReal_cos,-Complex.ofReal_sin]
  linear_combination (ρ.mat 1 1).re * (Real.sin_sq_add_cos_sq y)

def disturbed (q x y : ℝ) := after q x + (1 - 2 * after q x) * Real.sin y ^ 2

theorem cut_born (x y : ℝ) :
    (diagDist (finalState hq true x y)).prob 1 = disturbed q x y := by
  have b : (diagDist (turn x (classicalState (Bank.bit hq)))).prob 1 = after q x := by
    rw [← born hq x,outcome,QuantumHistory.state_succ]
    simp only [diagDist,pinchDensity_mat,pinch_apply,ite_true]
    rfl
  simp only [finalState,ite_true,measured,b,disturbed]

theorem cut_gain (x y : ℝ) :
    increase hq true x y = Real.binEntropy (disturbed q x y) - Real.binEntropy (excited q) := by
  have e : pinchDensity id (finalState hq true x y) = finalState hq true x y := by
    apply DensityMatrix.ext
    ext i j
    by_cases h : i = j <;> simp [finalState,pinchDensity_mat,pinch_apply,h]
  have b := vonNeumann_pinch_id (finalState hq true x y)
  rw [show (fun i : Fin 2 => i) = id from rfl,e] at b
  rw [increase,b,binary,cut_born,classical_entropy,Bank.bit_entropy]
  rfl

theorem sign_average (q x y : ℝ) :
    disturbed q x y = (after q (x+y) + after q (x-y)) / 2 := by
  simp only [disturbed,after,Real.sin_add,Real.sin_sub]
  linear_combination -(1-2*excited q)*Real.sin y^2 * (Real.sin_sq_add_cos_sq x)
    - (1-2*excited q)*Real.sin x^2 * (Real.sin_sq_add_cos_sq y)

theorem cut_response (q a b : ℝ) :
    Tendsto (fun t : ℝ => (disturbed q (t*a) (t*b) - excited q) / t^2) (𝓝[≠] 0)
      (𝓝 (contrast q * (a^2+b^2))) := by
  have e := ((Response.response q (a+b)).add (Response.response q (a-b))).div_const 2
  rw [show (contrast q * (a+b)^2 + contrast q * (a-b)^2)/2 =
    contrast q * (a^2+b^2) by ring] at e
  apply e.congr'
  filter_upwards with t
  rw [sign_average,mul_add,mul_sub]
  ring

theorem weak_cut (a b : ℝ) :
    Tendsto (fun t : ℝ => increase hq true (t*a) (t*b) / t^2) (𝓝[≠] 0)
      (𝓝 (contrast q * (a^2+b^2) * (-Real.log q))) := by
  have pos : 0 < excited q := by unfold excited; positivity
  have low : excited q < 1 := (div_lt_one (by positivity : 0 < 1+q)).mpr (by linarith)
  have f : ContinuousAt (dslope Real.binEntropy (excited q)) (excited q) :=
    continuousAt_dslope_same.mpr (Real.differentiableAt_binEntropy pos.ne' low.ne)
  have g : Tendsto (fun t : ℝ => disturbed q (t*a) (t*b)) (𝓝[≠] 0) (𝓝 (excited q)) := by
    have hc : Continuous (fun t : ℝ => disturbed q (t*a) (t*b)) := by
      unfold disturbed after
      fun_prop
    simpa [disturbed,after] using (hc.continuousWithinAt (x := 0) (s := ({0} : Set ℝ)ᶜ)).tendsto
  have u := (cut_response q a b).mul (f.tendsto.comp g)
  have log : dslope Real.binEntropy (excited q) (excited q) = -Real.log q := by
    rw [dslope_same,Real.deriv_binEntropy,← Real.log_div (sub_ne_zero.mpr low.ne') pos.ne',
      show (1 - excited q) / excited q = q⁻¹ by unfold excited; field_simp; ring,Real.log_inv]
  rw [log] at u
  apply u.congr'
  filter_upwards with t
  have e := sub_smul_dslope Real.binEntropy (excited q) (disturbed q (t*a) (t*b))
  rw [smul_eq_mul] at e
  simp only [Function.comp_apply,cut_gain]
  rw [div_mul_eq_mul_div,e]

variable {n : ℕ} (D : ArrayData 4 n) (k : Vec 4)

def signalPair (cut : Bool) (u v t : ℝ) :=
  ∑ i, increase (D.valid i).1 cut (t * (u * (D.row i ⬝ᵥ k)))
    (t * (v * (D.row i ⬝ᵥ k))) / t^2

theorem uncut_signal (u v t : ℝ) :
    signalPair D k false u v t = D.entropySignal ((u+v) • k) t := by
  apply Finset.sum_congr rfl
  intro i _
  rw [uncut_gain,dotProduct_smul,smul_eq_mul,add_mul,mul_add]

theorem cut_limit (u v : ℝ) :
    Tendsto (signalPair D k true u v) (𝓝[≠] 0)
      (𝓝 ((u^2+v^2) * Sampling.coefficient D k)) := by
  rw [Sampling.coefficient,D.quadratic,Finset.mul_sum]
  unfold signalPair
  apply tendsto_finsetSum
  intro i _
  convert weak_cut (D.valid i).1 (u * (D.row i ⬝ᵥ k)) (v * (D.row i ⬝ᵥ k)) using 2
  rw [ArrayData.entropyWeight]
  ring

open Conformal.Affine

def protocol (cut : Bool) (a : ℝ) (x : Vec 4) :=
  signalPair D k cut (wave (linear a) (x 0) / 2) (wave (linear (-a)) (x 0) / 2)

theorem coherent (a : ℝ) (x : Vec 4) :
    protocol D k false a x = D.entropySignal (probe (symmetric a) x k) := by
  funext t
  rw [protocol,uncut_signal,← add_div,← TwoBranches.mean_drive]
  rfl

theorem difference (a : ℝ) (x : Vec 4) :
    Tendsto (fun t => protocol D k false a x t - protocol D k true a x t)
      (𝓝[≠] 0) (𝓝 (Sampling.coefficient D k / 2)) := by
  rw [coherent]
  have e := D.entropy_limit (probe (symmetric a) x k)
  have f : probe (symmetric a) x k = wave (symmetric a) (x 0) • k := rfl
  rw [f,Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul,smul_dotProduct,smul_eq_mul,
    TwoBranches.mean_drive] at e
  have p : wave (linear a) (x 0) * wave (linear (-a)) (x 0) = 1 := by
    simp [wave,linear,← Real.exp_add]
  unfold protocol
  convert e.sub (cut_limit D k (wave (linear a) (x 0) / 2)
    (wave (linear (-a)) (x 0) / 2)) using 2
  · rw [f,TwoBranches.mean_drive]
  unfold Sampling.coefficient
  linear_combination -(k ⬝ᵥ (D.form D.entropyWeight *ᵥ k)) * p / 2

variable {η c : ℝ}

theorem area_test (h : Temporal D) (he : 0 < η) (hc : 0 < c)
    (active : 0 < strength D) (hk : IsNull k) (x : Vec 4) (cut : Bool) :
    let a := rate D η c
    Tendsto (protocol D k cut a x) (𝓝[≠] 0)
      (𝓝 (η * area c (symmetric a) x k)) ↔ cut = false := by
  intro a
  have good : Tendsto (protocol D k false a x) (𝓝[≠] 0)
      (𝓝 (η * area c (symmetric a) x k)) := by
    rw [coherent]
    exact sufficient D h he hc _ (symmetric_solves a) x k hk
  constructor
  · intro test
    cases cut
    · rfl
    have e := tendsto_nhds_unique (difference D k a x) (good.sub test)
    rw [sub_self] at e
    exact ((half_pos (Sampling.bright D k h active hk)).ne' e).elim
  · rintro rfl
    exact good

theorem intact_limit (a : ℝ) (x : Vec 4) :
    Tendsto (protocol D k false a x) (𝓝[≠] 0)
      (𝓝 (Real.cosh (a*x 0)^2 * Sampling.coefficient D k)) := by
  rw [coherent]
  have e := D.entropy_limit (probe (symmetric a) x k)
  have f : probe (symmetric a) x k = Real.cosh (a*x 0) • k := by
    simp [probe,symmetric,Real.exp_log (Real.cosh_pos _)]
  rw [f,Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul,smul_dotProduct,smul_eq_mul,
    ← mul_assoc,← sq] at e
  rw [f]
  exact e

/-- No single rescaling of the original area coefficient compensates
for intermediate dephasing at both the origin and a nonzero offset. -/
theorem no_rescaling (h : Temporal D) (he : 0 < η) (hc : 0 < c)
    (active : 0 < strength D) (hk : IsNull k) (factor : ℝ) :
    let a := rate D η c
    ¬ ∀ x : Vec 4, Tendsto (protocol D k true a x) (𝓝[≠] 0)
      (𝓝 (factor * (η * area c (symmetric a) x k))) := by
  intro a test
  have pos := Sampling.bright D k h active hk
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos active (by positivity))
  have eq (x : Vec 4) : (1-factor) * Real.cosh (a*x 0)^2 = 1/2 := by
    have e := intact_limit D k a x
    have good := (area_test D k h he hc active hk x false).mpr rfl
    have u := tendsto_nhds_unique e good
    have v := tendsto_nhds_unique (good.sub (test x)) (difference D k a x)
    change η * area c (symmetric a) x k - factor * (η * area c (symmetric a) x k) = _ at v
    rw [← u] at v
    apply mul_right_cancel₀ pos.ne'
    linear_combination v
  have zero := eq 0
  have one := eq (fun _ => 1)
  simp only [Pi.zero_apply,mul_zero,Real.cosh_zero,one_pow,mul_one] at zero
  rw [zero,mul_one] at one
  nlinarith [Real.one_lt_cosh.mpr ha.ne']

#print axioms addition
#print axioms compose
#print axioms uncut
#print axioms uncut_gain
#print axioms measured
#print axioms cut_born
#print axioms cut_gain
#print axioms sign_average
#print axioms cut_response
#print axioms weak_cut
#print axioms uncut_signal
#print axioms cut_limit
#print axioms coherent
#print axioms difference
#print axioms area_test
#print axioms intact_limit
#print axioms no_rescaling

end PulsePair

namespace NormalModes

open Conformal.Affine Filter Topology Matrix Inference PulsePair

variable {n : ℕ} (D : ArrayData 4 n) (f : Profile) (y : Fin n → ℝ → ℝ)
  {g a : ℝ}

def current (t : ℝ) := ∑ i, D.row i 0 * y i t

/-- Projections of the common drive and its measured current onto the
two real eigenmodes of the collective equations. -/
def rising (a t : ℝ) := (a * wave f t + current D y t) / (2*a)
def falling (a t : ℝ) := (a * wave f t - current D y t) / (2*a)

theorem recombine (ha : 0 < a) (t : ℝ) :
    falling D f y a t + rising D f y a t = wave f t := by
  unfold falling rising
  field_simp
  ring

theorem equal_iff (ha : 0 < a) (t : ℝ) :
    falling D f y a t = rising D f y a t ↔ current D y t = 0 := by
  rw [falling,rising,div_left_inj₀ (by positivity)]
  constructor <;> intro e <;> linarith

theorem current_eq (ev : Collective.Evolves D f g y) (t : ℝ) :
    current D y t = -f.d1.1 t * wave f t :=
  (Collective.projection D f g y ev t).symm

theorem dynamics (ev : Collective.Evolves D f g y)
    (freq : a^2 = g * D.temperature * strength D) : Solves f a := by
  intro t
  exact (Collective.curvature D f g y ev t).trans freq.symm

theorem modes (ev : Collective.Evolves D f g y) (ha : 0 < a)
    (freq : a^2 = g * D.temperature * strength D) (init : f.1 0 = 0) (t : ℝ) :
    rising D f y a t = rising D f y a 0 * Real.exp (a*t) ∧
    falling D f y a t = falling D f y a 0 * Real.exp (-(a*t)) := by
  have ode := dynamics D f y ev freq
  have other : Solves f (-a) := fun s => by rw [ode,neg_sq]
  have u := congrArg (· * Real.exp (a*t)) (invariant f ode init t)
  have v := congrArg (· * Real.exp (-(a*t))) (invariant f other init t)
  rw [mul_assoc,← Real.exp_add,sub_add_cancel] at u
  rw [mul_assoc,← Real.exp_add,neg_mul,sub_add_cancel] at v
  simp only [rising,falling,current_eq D f y ev,wave,init,neg_zero,Real.exp_zero]
  constructor
  · field_simp
    linear_combination u
  · field_simp
    linear_combination -v

/-- Normalized weak response lost to a midpoint measurement. -/
def loss (a : ℝ) := (a^2 - f.d1.1 0 ^ 2) / (2*a^2)

theorem cross (ev : Collective.Evolves D f g y) (ha : 0 < a)
    (freq : a^2 = g * D.temperature * strength D) (init : f.1 0 = 0) (t : ℝ) :
    2 * falling D f y a t * rising D f y a t = loss f a := by
  obtain ⟨p,m⟩ := modes D f y ev ha freq init t
  rw [p,m,Real.exp_neg]
  simp only [falling,rising,current_eq D f y ev,wave,init,neg_zero,Real.exp_zero,loss]
  field_simp
  ring

variable (k : Vec 4)

def experiment (a t : ℝ) (cut : Bool) :=
  signalPair D k cut (falling D f y a t) (rising D f y a t)

theorem intact (ha : 0 < a) (x : Vec 4) :
    experiment D f y k a (x 0) false = D.entropySignal (probe f x k) := by
  funext u
  rw [experiment,uncut_signal,recombine D f y ha]
  rfl

theorem loss_limit (ev : Collective.Evolves D f g y) (ha : 0 < a)
    (freq : a^2 = g * D.temperature * strength D) (init : f.1 0 = 0)
    (hit : 0 < Sampling.coefficient D k) (t : ℝ) :
    Tendsto (fun u => (experiment D f y k a t false u - experiment D f y k a t true u) /
      Sampling.coefficient D k) (𝓝[≠] 0) (𝓝 (loss f a)) := by
  let l := falling D f y a t
  let r := rising D f y a t
  have e := D.entropy_limit ((l+r) • k)
  rw [Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul,smul_dotProduct,smul_eq_mul] at e
  have p := (e.sub (cut_limit D k l r)).div_const (Sampling.coefficient D k)
  have eq : ((l+r) * ((l+r) * Sampling.coefficient D k) -
      (l^2+r^2) * Sampling.coefficient D k) / Sampling.coefficient D k = loss f a := by
    rw [← cross D f y ev ha freq init t,div_eq_iff hit.ne']
    unfold l r
    ring
  simp only [experiment,uncut_signal]
  rw [← eq]
  exact p

theorem range_loss (ha : 0 < a) (ode : Solves f a) (init : f.1 0 = 0) :
    0 ≤ loss f a ∧ loss f a ≤ 1/2 := by
  obtain ⟨lo,hi⟩ := Calibration.limits f ha ode init
  unfold loss
  constructor
  · exact div_nonneg (by nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo)])
      (by positivity)
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg (f.d1.1 0)]

theorem maximal (ev : Collective.Evolves D f g y) (ha : 0 < a) (init : f.1 0 = 0) :
    loss f a = 1/2 ↔ current D y 0 = 0 := by
  rw [loss,div_eq_div_iff (by positivity) (by norm_num),current_eq D f y ev,wave,init]
  simp only [neg_zero,Real.exp_zero,mul_one,neg_eq_zero]
  constructor
  · intro e
    nlinarith
  · intro e
    rw [e]
    ring

theorem zero_loss (ha : 0 < a) (ode : Solves f a) (init : f.1 0 = 0) :
    loss f a = 0 ↔
      (∃ C, OnRay f C ∧ Endless C) ∨ (∃ C, OnRay (reverse f) C ∧ Endless C) := by
  rw [selection f ha ode init,past f ha ode init,loss,div_eq_zero_iff]
  constructor
  · rintro (e|e)
    · have h := sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp e)
      rcases h with p|p
      · exact Or.inl (expanding f ha ode init p.le)
      · right
        apply (past f ha ode init).mp
        have z : (reverse f).1 0 = 0 := by simp [reverse,init]
        apply (selection _ ha (reversed f ode) z).mpr
        apply expanding _ ha (reversed f ode) z
        rw [reverse_first,neg_zero]
        linarith
    · exfalso
      exact (by positivity : 0 < 2*a^2).ne' e
  · rintro (rfl|rfl) <;> simp [first]

/-- Any decomposition with the indicated opposite exponential rates
and the same drive must be the current projections. -/
theorem forced (ev : Collective.Evolves D f g y) (ha : 0 < a)
    (freq : a^2 = g * D.temperature * strength D) (init : f.1 0 = 0)
    (L R : ℝ → ℝ) (sum : ∀ t, L t + R t = wave f t)
    (left : ∀ t, L t = L 0 * Real.exp (-(a*t)))
    (right : ∀ t, R t = R 0 * Real.exp (a*t)) :
    L = falling D f y a ∧ R = rising D f y a := by
  have zero := (sum 0).trans (recombine D f y ha 0).symm
  have one := (sum 1).trans (recombine D f y ha 1).symm
  have e := modes D f y ev ha freq init
  rw [left 1,right 1,(e 1).1,(e 1).2,mul_one] at one
  have gap := sub_pos.mpr (Real.exp_lt_exp.mpr (show -a < a by linarith))
  have p : R 0 = rising D f y a 0 := by
    apply mul_right_cancel₀ gap.ne'
    linear_combination one - Real.exp (-a) * zero
  have m : L 0 = falling D f y a 0 := by linarith
  constructor
  · funext t
    rw [left t,(e t).2,m]
  · funext t
    rw [right t,(e t).1,p]

theorem symmetric_protocol (ev : Collective.Evolves D f g y) (ha : 0 < a)
    (freq : a^2 = g * D.temperature * strength D) (init : f.1 0 = 0)
    (rest : current D y 0 = 0) (x : Vec 4) (cut : Bool) :
    experiment D f y k a (x 0) cut = protocol D k cut a x := by
  have e := (equal_iff D f y ha 0).mpr rest
  have r := recombine D f y ha 0
  rw [wave,init,neg_zero,Real.exp_zero] at r
  have z : rising D f y a 0 = 1/2 := by linarith
  obtain ⟨p,m⟩ := modes D f y ev ha freq init (x 0)
  rw [experiment,protocol,p,m,e,z]
  simp [wave,linear,div_eq_mul_inv,mul_comm]

open TwoBranches

variable {η c : ℝ}

/-- The inferred response difference fixes the geometric contribution
to Λ. The independent pressure integration constant z remains free. -/
theorem observed_field (ev : Collective.Evolves D f g y) (h : Temporal D)
    (he : 0 < η) (hc : 0 < c) (active : 0 < strength D) (hk : IsNull k)
    (norm : 2 * η * c * g * D.temperature = 1) (init : f.1 0 = 0)
    (p : ℝ → ℝ) (z : ℝ) (pressure : ∀ t, p t = z - fluidEnthalpy f D c t / 2)
    (t ℓ : ℝ)
    (measured : Tendsto (fun u =>
      (experiment D f y k (rate D η c) t false u -
       experiment D f y k (rate D η c) t true u) / Sampling.coefficient D k)
      (𝓝[≠] 0) (𝓝 ℓ)) (x : Vec 4) :
    einsteinL f (couplingConstant D.ħ η * z - 6 * rate D η c ^ 2 * ℓ) x =
      couplingConstant D.ħ η • fluid f D c p x := by
  have ha : 0 < rate D η c := Real.sqrt_pos.mpr (div_pos active (by positivity))
  have m := (Collective.normalization D f g y ev h he hc active init hk).mpr norm
  have ode := necessary D h he hc f m hk
  have freq := (ode 0).symm.trans (Collective.curvature D f g y ev 0)
  have e := tendsto_nhds_unique measured (loss_limit D f y k ev ha freq init
    (Sampling.bright D k h active hk) t)
  rw [e,loss,show couplingConstant D.ħ η * z - 6 * rate D η c ^ 2 *
      ((rate D η c ^ 2 - f.d1.1 0 ^ 2) / (2 * rate D η c ^ 2)) =
      couplingConstant D.ħ η * z + 3 * (f.d1.1 0 ^ 2 - rate D η c ^ 2) by
        field_simp; ring]
  exact field_identity f D he hc ode init p z pressure x

/-- Positive loss bounds the product of the two registration counts
at arbitrary nonnegative offsets on the opposite affine clocks. -/
theorem count_product (ha : 0 < a) (ode : Solves f a) (init : f.1 0 = 0)
    (pos : 0 < loss f a) (C R : RegisteredClock) (c : OnRay f C) (r : OnRay (reverse f) R)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    (C.count t : ℝ) * R.count s <
      C.channel.rate * R.channel.rate / (2*a^2 * loss f a) := by
  have p := (div_pos_iff_of_pos_right (by positivity : 0 < 2*a^2)).mp pos
  have hi : f.d1.1 0 < a := by nlinarith
  have lo : -a < f.d1.1 0 := by nlinarith
  have b : (reverse f).d1.1 0 < a := by rw [reverse_first,neg_zero]; linarith
  have l := finite_writes f ode init hi C c ht
  have u := finite_writes _ (reversed f ode) (by simp [reverse,init]) b R r hs
  rw [reverse_first,neg_zero] at u
  have e := (mul_le_mul_of_nonneg_right l.le (Nat.cast_nonneg (α := ℝ) (R.count s))).trans_lt
    (mul_lt_mul_of_pos_left u (div_pos C.channel.rate_pos (sub_pos.mpr hi)))
  rw [div_mul_div_comm] at e
  rw [loss,mul_div_cancel₀ _ (by positivity : 2*a^2 ≠ 0),
    show a^2-f.d1.1 0^2 = (a-f.d1.1 0)*(a - -f.d1.1 0) by ring]
  exact e

#print axioms recombine
#print axioms equal_iff
#print axioms current_eq
#print axioms dynamics
#print axioms modes
#print axioms cross
#print axioms intact
#print axioms loss_limit
#print axioms range_loss
#print axioms maximal
#print axioms zero_loss
#print axioms forced
#print axioms symmetric_protocol
#print axioms observed_field
#print axioms count_product

end NormalModes

namespace SpectrumTest

open Inference Conformal.Affine Filter Topology

variable {n : ℕ} (f : Profile) (p w r : Fin n → ℝ) (θ : Fin n → ℝ → ℝ)
  {a : ℝ}

/-- The two quadratures may have different weights in each mode.
Only the total mode shares p are required to be nonnegative. -/
def Reads : Prop := ∀ t, wave f t =
  ∑ i, p i * Quadrature.read (θ i) (w i) t

theorem even_part (view : Reads f p w θ)
    (clk : ∀ i, Quadrature.Clock (θ i) (r i)) (t : ℝ) :
    (wave f t + wave f (-t)) / 2 = ∑ i, p i * Real.cosh (r i * t) := by
  rw [view,view,← Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Quadrature.read_eq _ (clk i),Quadrature.read_eq _ (clk i),mul_neg,neg_neg,Real.cosh_eq]
  ring

theorem moment (view : Reads f p w θ) (clk : ∀ i, Quadrature.Clock (θ i) (r i))
    (ode : Solves f a) (ha : 0 < a) (init : f.1 0 = 0) (t : ℝ) :
    ∑ i, p i * Real.cosh (r i * t) = Real.cosh (a*t) := by
  rw [← even_part f p w r θ view clk,wave,wave,Real.cosh_eq]
  have e := Calibration.envelope f ode init (-t)
  rw [mul_neg,neg_neg] at e
  apply mul_left_cancel₀ (show 2*a ≠ 0 by positivity)
  linear_combination (Calibration.envelope f ode init t + e) / 2

theorem double_angle (x : ℝ) : Real.cosh (2*x) = 2 * Real.cosh x ^ 2 - 1 := by
  rw [Real.cosh_two_mul]
  linear_combination -(Real.cosh_sq_sub_sinh_sq x)

/-- Two nonzero sample offsets and the origin determine a zero
variance criterion for a positive sum of these drives. -/
theorem rigidity (view : Reads f p w θ) (clk : ∀ i, Quadrature.Clock (θ i) (r i))
    (ode : Solves f a) (ha : 0 < a) (init : f.1 0 = 0)
    (nonneg : ∀ i, 0 ≤ p i) (rates : ∀ i, 0 ≤ r i)
    (j : Fin n) (active : 0 < p j) : r j = a := by
  have e := moment f p w r θ view clk ode ha init
  have mass : ∑ i, p i = 1 := by simpa using e 0
  have first : ∑ i, p i * Real.cosh (r i) = Real.cosh a := by simpa using e 1
  have second := e 2
  simp only [mul_comm _ (2:ℝ),double_angle] at second
  have z : ∑ i, p i * (Real.cosh (r i) - Real.cosh a)^2 = 0 := by
    calc
      _ = ∑ i, (p i * (2 * Real.cosh (r i)^2 - 1) / 2 -
            (p i * Real.cosh (r i)) * (2 * Real.cosh a) +
            p i * (Real.cosh a ^ 2 + 1/2)) := by
              apply Finset.sum_congr rfl
              intro i _
              ring
      _ = 0 := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_div,
          ← Finset.sum_mul,← Finset.sum_mul,second,first,mass]
        ring
  have u := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (nonneg i) (sq_nonneg _))).mp z j (Finset.mem_univ _)
  have eq := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp u).resolve_left active.ne'))
  exact Real.cosh_strictMonoOn.injOn (rates j) ha.le eq

theorem combine (view : Reads f p w θ) (clk : ∀ i, Quadrature.Clock (θ i) (r i))
    (mass : ∑ i, p i = 1) (same : ∀ i, p i ≠ 0 → r i = a) : Solves f a := by
  apply Quadrature.solves _ f (Quadrature.exists_clock a) (w := ∑ i, p i * w i)
  funext t
  rw [view,Quadrature.read_eq _ (Quadrature.exists_clock a)]
  calc
    _ = ∑ i, ((p i * w i) * Real.exp (a*t) + (p i - p i*w i) * Real.exp (-(a*t))) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases z : p i = 0
      · simp [z]
      rw [Quadrature.read_eq _ (clk i),same i z]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,Finset.sum_sub_distrib,mass]

variable (D : ArrayData 4 n) {δ η c : ℝ}

/-- The fixed comparison interval is a cross-mode constraint. -/
theorem frequency_iff (view : Reads f p w θ) (clk : ∀ i, Quadrature.Clock (θ i) (r i))
    (rates : ∀ i, 0 < r i) (nonneg : ∀ i, 0 ≤ p i)
    (common : ∀ i, Evidence.tick (D.base i) (r i) = δ)
    (h : Temporal D) (he : 0 < η) (hc : 0 < c) (active : 0 < strength D)
    (init : f.1 0 = 0) {k : Vec 4} (hk : IsNull k) :
    Matches D η c f ↔ ∀ i, 0 < p i → D.ω i = δ * D.κ * rate D η c / Real.pi := by
  have ha : 0 < rate D η c := Real.sqrt_pos.mpr (div_pos active (by positivity))
  have kp := D.kp
  have norm (i : Fin n) : D.ω i = δ * D.κ * r i / Real.pi := by
    rw [← common i,Evidence.frequency D i (rates i)]
    have := rates i
    field_simp
  constructor
  · intro m i pi
    rw [norm i,rigidity f p w r θ view clk (necessary D h he hc f m hk) ha init
      nonneg (fun j => (rates j).le) i pi]
  · intro target
    have mass : ∑ i, p i = 1 := by
      simpa [wave,init] using (even_part f p w r θ view clk 0).symm
    apply sufficient D h he hc f
    apply combine f p w r θ view clk mass
    intro i ne
    have hd : 0 < δ := (common i) ▸ Evidence.tick_pos (D.valid i).1 (D.valid i).2 (rates i)
    have e := (norm i).symm.trans (target i ((nonneg i).lt_of_ne ne.symm))
    exact mul_left_cancel₀ (by positivity : δ * D.κ ≠ 0)
      ((div_left_inj₀ Real.pi_pos.ne').mp e)

/-- x is the dimensionless frequency πω/κ. The divided difference
extends x coth(x) continuously to x = 0. -/
def shape (x : ℝ) := Real.cosh x / dslope Real.sinh 0 x

theorem origin : shape 0 = 1 := by simp [shape,dslope_same,Real.deriv_sinh]

theorem formula {x : ℝ} (hx : 0 < x) :
    shape x = x * Real.cosh x / Real.sinh x := by
  rw [shape,dslope_of_ne _ hx.ne',slope_def_field]
  simp [div_div_eq_mul_div,mul_comm]

theorem continuous_shape : ContinuousOn shape (Set.Ici 0) := by
  intro x hx
  rcases (show 0 ≤ x from hx).eq_or_lt with rfl|p
  · have d : ContinuousAt (dslope Real.sinh 0) 0 :=
      continuousAt_dslope_same.mpr (Real.hasDerivAt_sinh 0).differentiableAt
    exact (Real.continuous_cosh.continuousAt.div d
      (by simp [dslope_same,Real.deriv_sinh])).continuousWithinAt
  · have s := Real.sinh_pos_iff.mpr p
    have e : shape =ᶠ[𝓝 x] fun y => y * Real.cosh y / Real.sinh y :=
      (eventually_gt_nhds p).mono fun _ h => formula h
    exact ((continuousAt_id.mul Real.continuous_cosh.continuousAt |>.div
      Real.continuous_sinh.continuousAt s.ne').congr e.symm).continuousWithinAt

theorem strict_shape : StrictMonoOn shape (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) continuous_shape
  rw [interior_Ici]
  intro x hx
  have p : 0 < x := hx
  have s := Real.sinh_pos_iff.mpr p
  have e : shape =ᶠ[𝓝 x] fun y => y * Real.cosh y / Real.sinh y :=
    (eventually_gt_nhds p).mono fun _ h => formula h
  have d := ((hasDerivAt_id' x).mul (Real.hasDerivAt_cosh x)).div (Real.hasDerivAt_sinh x) s.ne'
  rw [e.deriv_eq]
  change 0 < deriv ((fun y : ℝ => y) * Real.cosh / Real.sinh) x
  rw [d.deriv]
  apply div_pos _ (by positivity)
  have u := Real.self_lt_sinh_iff.mpr (show 0 < 2*x by positivity)
  rw [Real.sinh_two_mul] at u
  simp only [Pi.mul_apply]
  nlinarith [Real.cosh_sq_sub_sinh_sq x]

theorem threshold (C : ℝ) : (∃! x, 0 < x ∧ shape x = C) ↔ 1 < C := by
  constructor
  · rintro ⟨x,⟨p,rfl⟩,_⟩
    rw [← origin]
    exact strict_shape (Set.mem_Ici.mpr (le_refl (0:ℝ))) p.le p
  intro h
  have p : 0 < C := by linarith
  have s := Real.sinh_pos_iff.mpr p
  have le : C ≤ shape C := by
    rw [formula p,le_div_iff₀ s]
    apply mul_le_mul_of_nonneg_left _ p.le
    rw [Real.sinh_eq,Real.cosh_eq]
    linarith [Real.exp_pos (-C)]
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc p.le
    (continuous_shape.mono Set.Icc_subset_Ici_self) (show C ∈ Set.Icc (shape 0) (shape C)
      from ⟨by rw [origin]; exact h.le,le⟩)
  have px := hx.1.lt_of_ne (by intro z; rw [← z,origin] at e; linarith)
  exact ⟨x,⟨px,e⟩,fun y hy => strict_shape.injOn hy.1.le px.le (hy.2.trans e.symm)⟩

def power := ∑ i, D.row i 0 ^ 2

def dimensionless (i : Fin n) := Real.pi * D.ω i / D.κ

theorem weight_identity (i : Fin n) :
    shape (dimensionless D i) * D.entropyWeight i = 2 * dimensionless D i ^ 2 := by
  let x := dimensionless D i
  have k := D.kp
  have ω := D.wp i
  have p : 0 < x := by unfold x dimensionless; positivity
  have base : D.base i = Real.exp (-(2*x)) := by
    unfold ArrayData.base Unification.Unruh.rindlerBase x dimensionless
    congr 1
    ring
  have e : contrast (D.base i) = Real.sinh x / Real.cosh x := by
    rw [contrast,excited,base,Real.sinh_eq,Real.cosh_eq,two_mul x,neg_add,Real.exp_add,
      Real.exp_neg]
    have := Real.exp_pos x
    field_simp
    ring
  have s := Real.sinh_pos_iff.mpr p
  have u := Real.cosh_pos x
  change shape x * _ = 2*x^2
  rw [formula p,ArrayData.entropyWeight,e,base,Real.log_exp]
  field_simp

theorem power_identity {x : ℝ} (same : ∀ i, dimensionless D i = x) :
    shape x * strength D = 2*x^2 * power D := by
  rw [strength,power,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc,← same i,weight_identity]

theorem consistency {x : ℝ} (px : 0 < x) (same : ∀ i, dimensionless D i = x)
    (he : 0 < η) (hc : 0 < c) (hd : 0 < δ) :
    x = δ * rate D η c ↔ shape x = δ^2 * power D / (η*c) := by
  have s := power_identity D same
  have u := square D he hc
  have pos : 0 < shape x := by
    rw [formula px]
    exact div_pos (mul_pos px (Real.cosh_pos _)) (Real.sinh_pos_iff.mpr px)
  rw [eq_div_iff (by positivity)]
  constructor
  · intro eq
    rw [← u,← show (x/δ)^2 = rate D η c ^ 2 by rw [eq,mul_div_cancel_left₀ _ hd.ne']] at s
    field_simp at s
    linarith
  · intro eq
    have e : x^2 = (δ * rate D η c)^2 := by
      apply mul_left_cancel₀ (show 2*power D ≠ 0 by
        have : 0 < power D := by
          by_contra! h
          nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg δ) h,
            mul_pos pos (mul_pos he hc)]
        positivity)
      linear_combination -s - shape x * u + 2*rate D η c ^ 2 * eq
    exact (sq_eq_sq₀ px.le (mul_nonneg hd.le (Real.sqrt_nonneg _))).mp e

/-- Change only the frequencies, holding the coupling rows and bath fixed. -/
def tuned {x : ℝ} (px : 0 < x) : ArrayData 4 n :=
  { D with
    ω := fun _ => x * D.κ / Real.pi
    wp := fun _ => div_pos (mul_pos px D.kp) Real.pi_pos }

theorem tuned_value {x : ℝ} (px : 0 < x) (i : Fin n) :
    dimensionless (tuned D px) i = x := by
  have := D.kp
  simp only [dimensionless,tuned]
  field_simp

def admissible (η c δ x : ℝ) : Prop :=
  ∃ px : 0 < x, x = δ * rate (tuned D px) η c

theorem unique_tuning (he : 0 < η) (hc : 0 < c) (hd : 0 < δ) :
    (∃! x, admissible D η c δ x) ↔ η*c < δ^2 * power D := by
  have e : admissible D η c δ =
      fun x => 0 < x ∧ shape x = δ^2 * power D / (η*c) := by
    funext x
    apply propext
    constructor
    · rintro ⟨px,eq⟩
      exact ⟨px,(consistency _ px (tuned_value D px) he hc hd).mp eq⟩
    · rintro ⟨px,eq⟩
      exact ⟨px,(consistency _ px (tuned_value D px) he hc hd).mpr eq⟩
  rw [e,threshold,lt_div_iff₀ (by positivity),one_mul]

/-- Every mode in the retuned array realizes the same thermal step,
with its rate computed from that very array. -/
theorem realized {x : ℝ} (px : 0 < x) (hd : 0 < δ)
    (eq : x = δ * rate (tuned D px) η c) (i : Fin n) :
    let A := tuned D px
    Evidence.tick (A.base i) (rate A η c) = δ := by
  intro A
  have pos : 0 < rate A η c := pos_of_mul_pos_right (eq ▸ px : 0 < δ * rate A η c) hd.le
  rw [Evidence.frequency A i pos,div_mul_eq_div_div]
  change dimensionless A i / _ = _
  rw [show dimensionless A i = x from tuned_value D px i,eq,mul_div_cancel_right₀ _ pos.ne']

theorem matched_tuning (view : Reads f p w θ) (clk : ∀ i, Quadrature.Clock (θ i) (r i))
    (rates : ∀ i, 0 < r i) (positive : ∀ i, 0 < p i)
    (common : ∀ i, Evidence.tick (D.base i) (r i) = δ)
    (h : Temporal D) (he : 0 < η) (hc : 0 < c) (hd : 0 < δ) (active : 0 < strength D)
    (init : f.1 0 = 0) {k : Vec 4} (hk : IsNull k) (m : Matches D η c f) :
    η*c < δ^2 * power D ∧ ∃ x, admissible D η c δ x ∧ ∀ i, dimensionless D i = x := by
  let x := δ * rate D η c
  have ha : 0 < rate D η c := Real.sqrt_pos.mpr (div_pos active (by positivity))
  have px : 0 < x := mul_pos hd ha
  have all := (frequency_iff f p w r θ D view clk rates (fun i => (positive i).le)
    common h he hc active init hk).mp m
  have same (i : Fin n) : dimensionless D i = x := by
    have := D.kp
    rw [dimensionless,all i (positive i)]
    unfold x
    field_simp
  have law := (consistency D px same he hc hd).mp rfl
  have gt := strict_shape (Set.mem_Ici.mpr (le_refl (0:ℝ))) px.le px
  rw [origin,law,lt_div_iff₀ (by positivity),one_mul] at gt
  exact ⟨gt,x,⟨px,(consistency _ px (tuned_value D px) he hc hd).mpr law⟩,same⟩

/-- Equal quadrature weights realize the selected thermal interval with
a time-symmetric drive. Frequency selection alone allows this symmetry. -/
theorem realization (h : Temporal D) (he : 0 < η) (hc : 0 < c) (hd : 0 < δ)
    (above : η*c < δ^2 * power D) (weights : ∑ i,p i = 1) :
    ∃ x : ℝ, ∃ px : 0 < x,
      let A := tuned D px
      let a := rate A η c
      (∀ i, Evidence.tick (A.base i) a = δ) ∧
      Reads (symmetric a) p (fun _ => 1/2) (fun _ => Quadrature.phase a) ∧
      Matches A η c (symmetric a) ∧
      ∀ t, wave (symmetric a) (-t) = wave (symmetric a) t := by
  obtain ⟨x,⟨px,eq⟩,_⟩ := (unique_tuning D he hc hd).mpr above
  refine ⟨x,px,?_⟩
  intro A a
  refine ⟨realized D px hd eq,?_,(TwoBranches.symmetric_field A h he hc 0).1,?_⟩
  · intro t
    rw [← Finset.sum_mul,weights,one_mul,Quadrature.read_eq _ (Quadrature.exists_clock a),
      TwoBranches.mean_drive]
    simp only [wave,linear,neg_mul,neg_neg]
    ring
  · intro t
    simp [wave,symmetric]

#print axioms even_part
#print axioms moment
#print axioms double_angle
#print axioms rigidity
#print axioms combine
#print axioms frequency_iff
#print axioms origin
#print axioms formula
#print axioms continuous_shape
#print axioms strict_shape
#print axioms threshold
#print axioms weight_identity
#print axioms power_identity
#print axioms consistency
#print axioms tuned_value
#print axioms unique_tuning
#print axioms realized
#print axioms matched_tuning
#print axioms realization

end SpectrumTest

namespace Capacity

open Conformal.Affine Filter Topology

variable (f : Profile) {a : ℝ}

/-- The minimum service rate in the sense of an infimum for one write.
The parameter t is a chart coordinate, not the clock's work. -/
def cutoff (a : ℝ) := a - f.d1.1 0

def Can (R : ℝ) (n : ℕ) : Prop :=
  ∃ C : RegisteredClock, OnRay f C ∧ C.channel.rate = R ∧
    ∃ t : ℝ, 0 ≤ t ∧ n ≤ C.count t

/-- A finite waiting time suffices anywhere inside the open affine budget. -/
theorem reach (ha : 0 < a) (ode : Solves f a) (init : f.1 0 = 0)
    {u : ℝ} (hu : 0 ≤ u) (room : u * cutoff f a < 1) :
    ∃ t : ℝ, 0 ≤ t ∧ u ≤ affineClock f t := by
  let d := 1 - u * cutoff f a
  have hd : 0 < d := sub_pos.mpr room
  let t := (u+1) / d
  refine ⟨t,div_nonneg (by positivity) hd.le,?_⟩
  by_contra! h
  have neg : Solves f (-a) := fun s => by rw [ode,neg_sq]
  have x := identity f ode init t
  have y := identity f neg init t
  have bounds := Calibration.limits f ha ode init
  have low : 0 ≤ cutoff f a := sub_nonneg.mpr bounds.2
  have b : d ≤ Real.exp (f.1 t - a*t) := by
    unfold d
    unfold cutoff at *
    nlinarith
  have e := mul_le_mul (Real.add_one_le_exp (2*a*t)) b hd.le (Real.exp_pos _).le
  rw [← Real.exp_add,show 2*a*t + (f.1 t - a*t) = f.1 t - -a*t by ring] at e
  have td : t*d = u+1 := div_mul_cancel₀ _ hd.ne'
  have l : (2*a*t+1)*d = 1 + (a+f.d1.1 0)*u + 2*a := by
    rw [add_mul,mul_assoc,td,one_mul]
    unfold d cutoff
    ring
  rw [l] at e
  have := mul_le_mul_of_nonneg_left h.le (show 0 ≤ a + f.d1.1 0 by linarith)
  linarith

theorem exact_count (ha : 0 < a) (ode : Solves f a) (init : f.1 0 = 0)
    (R : ℝ) (n : ℕ) : Can f R n ↔ n * cutoff f a < R := by
  constructor
  · rintro ⟨C,ray,rfl,t,ht,le⟩
    rcases (Calibration.limits f ha ode init).2.eq_or_lt with e|h
    · simpa [cutoff,e] using C.channel.rate_pos
    exact (lt_div_iff₀ (sub_pos.mpr h)).mp
      ((Nat.cast_le.mpr le).trans_lt (finite_writes f ode init h C ray ht))
  · intro h
    have low : 0 ≤ cutoff f a := sub_nonneg.mpr (Calibration.limits f ha ode init).2
    have pos : 0 < R := lt_of_le_of_lt (by positivity) h
    obtain ⟨t,ht,le⟩ := reach f ha ode init (u := n/R) (by positivity)
      (by rw [div_mul_eq_mul_div,div_lt_one pos]; exact h)
    let r : InfiniteWhole.BoundedRateChannel := ⟨R,pos⟩
    refine ⟨_,ray_registrar f r,rfl,t,ht,Nat.le_floor ?_⟩
    exact ((div_le_iff₀' pos).mp le).trans (le_max_right _ _)

/-- The threshold is defined solely by possible registrations across
service rates. This presumes access to a family of clocks. -/
def Threshold (b : ℝ) : Prop := ∀ R : ℝ, Can f R 1 ↔ b < R

theorem recover (ha : 0 < a) (ode : Solves f a) (init : f.1 0 = 0)
    (b : ℝ) : Threshold f b ↔ b = cutoff f a := by
  have e (R : ℝ) : Can f R 1 ↔ cutoff f a < R := by
    simpa using exact_count f ha ode init R 1
  constructor
  · intro test
    exact le_antisymm (le_of_not_gt (fun h => lt_irrefl _ ((test b).mp ((e b).mpr h))))
      (le_of_not_gt (fun h => lt_irrefl _ ((e _).mp ((test _).mpr h))))
  · rintro rfl
    exact e

theorem pair (ha : 0 < a) (ode : Solves f a) (init : f.1 0 = 0)
    {b d : ℝ} (front : Threshold f b) (back : Threshold (reverse f) d) :
    b+d = 2*a ∧ d-b = 2*f.d1.1 0 ∧ b*d = a^2 - f.d1.1 0^2 := by
  rw [(recover f ha ode init b).mp front,
    (recover _ ha (reversed f ode) (by simp [reverse,init]) d).mp back,
    cutoff,cutoff,reverse_first,neg_zero]
  constructor
  · ring
  constructor <;> ring

open NormalModes TwoBranches

variable {n : ℕ} (D : ArrayData 4 n) (y : Fin n → ℝ → ℝ)
  {η c g : ℝ} (k : Vec 4)

/-- The unordered pair determines both the oscillator contrast and the
geometric shift in the field equation. The pressure offset remains free. -/
theorem prediction (ev : Collective.Evolves D f g y) (h : Temporal D)
    (he : 0 < η) (hc : 0 < c) (active : 0 < strength D) (hk : IsNull k)
    (norm : 2 * η * c * g * D.temperature = 1) (init : f.1 0 = 0)
    {b d : ℝ} (front : Threshold f b) (back : Threshold (reverse f) d)
    (p : ℝ → ℝ) (z : ℝ) (pressure : ∀ t, p t = z - fluidEnthalpy f D c t / 2)
    (t : ℝ) :
    let r := (b+d)/2
    r = rate D η c ∧
    Tendsto (fun u =>
      (experiment D f y k r t false u - experiment D f y k r t true u) /
        Sampling.coefficient D k) (𝓝[≠] 0) (𝓝 (2*b*d / (b+d)^2)) ∧
    ∀ x : Vec 4, einsteinL f (couplingConstant D.ħ η * z - 3*b*d) x =
      couplingConstant D.ħ η • fluid f D c p x := by
  intro r
  have ha : 0 < rate D η c := Real.sqrt_pos.mpr (div_pos active (by positivity))
  have m := (Collective.normalization D f g y ev h he hc active init hk).mpr norm
  have ode := necessary D h he hc f m hk
  obtain ⟨sum,_,prod⟩ := pair f ha ode init front back
  have e : r = rate D η c := by unfold r; linarith
  refine ⟨e,?_,?_⟩
  · have freq := (ode 0).symm.trans (Collective.curvature D f g y ev 0)
    rw [e,show 2*b*d / (b+d)^2 = loss f (rate D η c) by
      rw [mul_assoc,prod,sum,loss]
      ring]
    exact loss_limit D f y k ev ha freq init (Sampling.bright D k h active hk) t
  · intro x
    rw [show couplingConstant D.ħ η * z - 3*b*d =
      couplingConstant D.ħ η * z + 3 * (f.d1.1 0 ^ 2 - rate D η c ^ 2) by
        linear_combination -3 * prod]
    exact field_identity f D he hc ode init p z pressure x

/-- Assigning each threshold to its ray recovers the full normalized drive. -/
theorem reconstruct (ha : 0 < a) (ode : Solves f a) (init : f.1 0 = 0)
    {b d : ℝ} (front : Threshold f b) (back : Threshold (reverse f) d) (t : ℝ) :
    let r := (b+d)/2
    Inference.wave f t = (b * Real.exp (r*t) + d * Real.exp (-(r*t))) / (b+d) := by
  intro r
  obtain ⟨sum,diff,_⟩ := pair f ha ode init front back
  have e : r = a := by unfold r; linarith
  rw [e,eq_div_iff (by linarith),sum,mul_comm,Inference.wave,
    show b = a - f.d1.1 0 by linarith,show d = a + f.d1.1 0 by linarith]
  exact Calibration.envelope f ode init t

/-- All one-write feasibility tests agree across orientations exactly
when the normalized profile itself is invariant under reversal. -/
theorem indistinguishable (ha : 0 < a) (ode : Solves f a) (init : f.1 0 = 0) :
    (∀ R, Can f R 1 ↔ Can (reverse f) R 1) ↔ f = reverse f := by
  constructor
  · intro tests
    let b := cutoff f a
    have front : Threshold f b := (recover f ha ode init b).mpr rfl
    have back : Threshold (reverse f) b := fun R => (tests R).symm.trans (front R)
    apply Subtype.ext
    funext t
    apply neg_injective
    apply Real.exp_injective
    change Inference.wave f t = Inference.wave f (-t)
    rw [reconstruct f ha ode init front back t,reconstruct f ha ode init front back (-t)]
    simp [add_comm]
  · intro e R
    exact iff_of_eq (congrArg (fun g => Can g R 1) e)

#print axioms reach
#print axioms exact_count
#print axioms recover
#print axioms pair
#print axioms prediction
#print axioms reconstruct
#print axioms indistinguishable

end Capacity

namespace InitialData

open Conformal.Affine Inference NormalModes Capacity

variable {n : ℕ} (D : ArrayData 4 n) (v : Fin n → ℝ) {a g : ℝ}

def projected := ∑ i, D.row i 0 * v i

def Starts (g : ℝ) (f : Profile) : Prop :=
  f.1 0 = 0 ∧ ∃ y, Collective.Evolves D f g y ∧ ∀ i, y i 0 = v i

theorem slope {f : Profile} (start : Starts D v g f) :
    f.d1.1 0 = -projected D v := by
  obtain ⟨init,y,ev,e⟩ := start
  have eq := Collective.projection D f g y ev 0
  simp only [velocity,wave,init,neg_zero,Real.exp_zero,mul_one,e] at eq
  unfold projected
  linarith

/-- The component of the initial state orthogonal to the coupling row
persists as a constant offset throughout the collective flow. -/
theorem lift {f : Profile} (init : f.1 0 = 0) (ode : Solves f a)
    (freq : a^2 = g * D.temperature * strength D) (active : 0 < strength D)
    (e : f.d1.1 0 = -projected D v) : Starts D v g f := by
  let z := Collective.modes D f
  have sum (t : ℝ) : ∑ i, D.row i 0 * z i t = velocity f t := by
    calc
      _ = (∑ i, D.entropyWeight i * D.row i 0 ^ 2) * velocity f t / strength D := by
        rw [Finset.sum_mul,Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        unfold z Collective.modes
        ring
      _ = _ := mul_div_cancel_left₀ _ active.ne'
  refine ⟨init,fun i t => z i t - z i 0 + v i,⟨?_,?_⟩,fun i => by simp⟩
  · intro t
    simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,sum]
    rw [show velocity f 0 = projected D v by simp [velocity,wave,init,e]]
    unfold projected
    rw [sub_add_cancel]
    exact wave_deriv f t
  · intro i t
    have d : HasDerivAt (z i) (g * D.energyWeight i * D.row i 0 * wave f t) t := by
      convert ((velocity_deriv f t).const_mul (D.entropyWeight i * D.row i 0)).div_const
        (strength D) using 1
      · rfl
      rw [Inference.acceleration,ode,freq,D.thermal]
      field_simp
    exact (d.sub_const _).add_const _

theorem profile_exists (ha : 0 < a) {j : ℝ} (hj : |j| ≤ a) :
    ∃ f : Profile, f.1 0 = 0 ∧ Solves f a ∧ f.d1.1 0 = -j := by
  let w := (a+j)/(2*a)
  let u := fun t => w * Real.exp (a*t) + (1-w) * Real.exp (-(a*t))
  have pos (t : ℝ) : 0 < u t := by
    have lo : 0 ≤ w := div_nonneg (by linarith [(abs_le.mp hj).1]) (by positivity)
    have hi : w ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [(abs_le.mp hj).2])
    unfold u
    rcases lo.eq_or_lt with h|h
    · simp [← h,Real.exp_pos]
    exact add_pos_of_pos_of_nonneg (by positivity)
      (mul_nonneg (sub_nonneg.mpr hi) (Real.exp_pos _).le)
  let f : Profile := ⟨fun t => -Real.log (u t), by
    apply ContDiff.neg
    apply ContDiff.log
    · unfold u
      fun_prop
    exact fun t => (pos t).ne'⟩
  have view : wave f = u := by
    funext t
    simp [wave,f,Real.exp_log (pos t)]
  have init : f.1 0 = 0 := by simp [f,u]
  refine ⟨f,init,Quadrature.solves _ f (Quadrature.exists_clock a) (w := w) ?_,?_⟩
  · funext t
    rw [view,Quadrature.read_eq _ (Quadrature.exists_clock a)]
  · have d := wave_deriv f 0
    rw [view] at d
    have z := (hasDerivAt_id' (0:ℝ)).const_mul a
    have h := d.unique ((z.exp.const_mul w).add (z.neg.exp.const_mul (1-w)))
    simp only [velocity,wave,init,neg_zero,Real.exp_zero,mul_one,mul_zero,Pi.neg_apply] at h
    unfold w at h
    field_simp at h
    linarith

theorem global_iff (ha : 0 < a) (freq : a^2 = g * D.temperature * strength D)
    (active : 0 < strength D) :
    (∃ f, Starts D v g f) ↔ |projected D v| ≤ a := by
  constructor
  · rintro ⟨f,s⟩
    have e := slope D v s
    obtain ⟨init,y,ev,_⟩ := s
    obtain ⟨lo,hi⟩ := Calibration.limits f ha (dynamics D f y ev freq) init
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro h
    obtain ⟨f,init,ode,e⟩ := profile_exists ha h
    exact ⟨f,lift D v init ode freq active e⟩

theorem thresholds (ha : 0 < a) (freq : a^2 = g * D.temperature * strength D)
    {f : Profile} (s : Starts D v g f) :
    Threshold f (a + projected D v) ∧ Threshold (reverse f) (a - projected D v) := by
  have e := slope D v s
  obtain ⟨init,y,ev,_⟩ := s
  have ode := dynamics D f y ev freq
  rw [recover f ha ode init,recover _ ha (reversed f ode) (by simp [reverse,init])]
  simp [cutoff,reverse_first,e]

/-- The mask acts once on initial data. No sign change is inserted
into the subsequent differential equations. -/
def flip (mask : Fin n → Bool) (x : Fin n → ℝ) (i : Fin n) :=
  if mask i then -x i else x i

theorem undo (mask : Fin n → Bool) : Function.Involutive (flip mask) := by
  intro x
  funext i
  unfold flip
  split <;> simp

def aligned (a : ℝ) (i : Fin n) :=
  D.entropyWeight i * D.row i 0 * a / strength D

def share (mask : Fin n → Bool) :=
  ∑ i, if mask i then D.entropyWeight i * D.row i 0 ^ 2 else 0

theorem mask_projection (mask : Fin n → Bool) (a : ℝ) :
    projected D (flip mask (aligned D a)) =
      (strength D - 2*share D mask) * a / strength D := by
  rw [projected,strength,share,Finset.mul_sum,← Finset.sum_sub_distrib,
    Finset.sum_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  unfold flip aligned strength
  split <;> ring

theorem range (mask : Fin n → Bool) (ha : 0 < a) (active : 0 < strength D) :
    |projected D (flip mask (aligned D a))| ≤ a := by
  have bounds (i : Fin n) : 0 ≤ D.entropyWeight i * D.row i 0 ^ 2 :=
    mul_nonneg (D.positive_weight i).le (sq_nonneg _)
  have lo : 0 ≤ share D mask := Finset.sum_nonneg fun i _ => by
    split <;> simp [bounds]
  have hi : share D mask ≤ strength D := Finset.sum_le_sum fun i _ => by
    split <;> simp [bounds]
  rw [mask_projection,abs_le,le_div_iff₀ active,div_le_iff₀ active]
  constructor <;> nlinarith

theorem invariant {f F : Profile} {y Y : Fin n → ℝ → ℝ}
    (init : f.1 0 = 0) (init' : F.1 0 = 0)
    (ev : Collective.Evolves D f g y) (ev' : Collective.Evolves D F g Y)
    (mask : Fin n → Bool) (link : ∀ i, Y i 0 = flip mask (fun j => y j 0) i)
    (t s : ℝ) :
    Collective.invariantForm D f g y t = Collective.invariantForm D F g Y s := by
  rw [Collective.conserved D f g y ev,Collective.conserved D F g Y ev']
  simp only [Collective.invariantForm,wave,init,init',link]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold flip
  split <;> simp

/-- All sign masks are admissible, even at maximal alignment. -/
theorem mask_flow (mask : Fin n → Bool) (ha : 0 < a)
    (freq : a^2 = g * D.temperature * strength D) (active : 0 < strength D) :
    ∃ f, Starts D (flip mask (aligned D a)) g f ∧
      Threshold f (2*a*(strength D - share D mask) / strength D) ∧
      Threshold (reverse f) (2*a*share D mask / strength D) := by
  obtain ⟨f,s⟩ := (global_iff D _ ha freq active).mpr (range D mask ha active)
  have e := thresholds D _ ha freq s
  rw [mask_projection] at e
  refine ⟨f,s,?_⟩
  convert e using 2 <;> field_simp <;> ring

/-- With the two groups balanced, the hidden signs cannot produce
a directional difference later under the unchanged collective equations. -/
theorem symmetric_iff (mask : Fin n → Bool) (ha : 0 < a)
    (freq : a^2 = g * D.temperature * strength D) (active : 0 < strength D)
    {f : Profile} (s : Starts D (flip mask (aligned D a)) g f) :
    f = reverse f ↔ 2*share D mask = strength D := by
  obtain ⟨front,back⟩ := thresholds D _ ha freq s
  obtain ⟨init,y,ev,_⟩ := s
  have ode := dynamics D f y ev freq
  rw [← indistinguishable f ha ode init]
  constructor
  · intro test
    have same : Threshold f (a - projected D (flip mask (aligned D a))) :=
      fun R => (test R).trans (back R)
    have e := ((recover f ha ode init _).mp front).trans
      ((recover f ha ode init _).mp same).symm
    rw [mask_projection] at e
    field_simp at e
    linarith
  · intro bal R
    rw [mask_projection,bal,sub_self,zero_mul,zero_div,add_zero] at front
    rw [mask_projection,bal,sub_self,zero_mul,zero_div,sub_zero] at back
    exact (front R).trans (back R).symm

open TwoBranches

/-- At fixed pressure offset the geometric shift depends on the product
of the strengths on opposite sides of the sign partition. -/
theorem masked_field (mask : Fin n → Bool) {η c : ℝ} (he : 0 < η) (hc : 0 < c)
    (freq : rate D η c ^ 2 = g * D.temperature * strength D)
    (active : 0 < strength D) {f : Profile}
    (s : Starts D (flip mask (aligned D (rate D η c))) g f)
    (p : ℝ → ℝ) (z : ℝ) (pressure : ∀ t, p t = z - fluidEnthalpy f D c t / 2)
    (x : Vec 4) :
    einsteinL f (couplingConstant D.ħ η * z - 12 * rate D η c ^ 2 *
      share D mask * (strength D - share D mask) / strength D ^ 2) x =
      couplingConstant D.ħ η • fluid f D c p x := by
  have e := slope D _ s
  obtain ⟨init,y,ev,_⟩ := s
  have eq := field_identity f D he hc (dynamics D f y ev freq) init p z pressure x
  rw [e,mask_projection] at eq
  convert eq using 2
  field_simp
  ring

/-- For fully aligned amplitudes, the two opposite preparations support
endless registration on opposite rays. -/
theorem endpoints (ha : 0 < a) (freq : a^2 = g * D.temperature * strength D)
    (active : 0 < strength D) :
    Starts D (aligned D a) g (linear (-a)) ∧
    Starts D (flip (fun _ => true) (aligned D a)) g (linear a) ∧
    (∃ C, OnRay (reverse (linear (-a))) C ∧ Endless C) ∧
    (∃ C, OnRay (linear a) C ∧ Endless C) := by
  have e : projected D (aligned D a) = a := by
    simpa [projected,share,flip,mul_div_cancel_left₀ _ active.ne'] using
      mask_projection D (fun _ => false) a
  have b : projected D (flip (fun _ => true) (aligned D a)) = -a := by
    unfold projected at e ⊢
    simp [flip,Finset.sum_neg_distrib,e]
  have o : Solves (linear a) a := fun t => by simp [first,second]
  have r : Solves (linear (-a)) a := fun t => by simp [first,second]
  exact ⟨lift D _ (by simp [linear]) r freq active (by rw [first,e]),
    lift D _ (by simp [linear]) o freq active (by rw [first,b,neg_neg]),
    (past _ ha r (by simp [linear])).mpr rfl,
    (selection _ ha o (by simp [linear])).mpr rfl⟩

#print axioms InitialData.slope
#print axioms InitialData.lift
#print axioms InitialData.profile_exists
#print axioms InitialData.global_iff
#print axioms InitialData.thresholds
#print axioms InitialData.undo
#print axioms InitialData.mask_projection
#print axioms InitialData.range
#print axioms InitialData.invariant
#print axioms InitialData.mask_flow
#print axioms InitialData.symmetric_iff
#print axioms InitialData.masked_field
#print axioms InitialData.endpoints

end InitialData

namespace Programming

open Scatter SignFeedback Persistence InitialData Conformal.Affine Filter MeasureTheory

variable {n : ℕ} (seed : Fin n → Bool) (delay : Fin n → ℕ)

/-- At zero score keep the supplied signs. Each mode changes its preparation
once the score passes its own threshold, in either direction. -/
def mask (s : ℝ) (i : Fin n) : Bool :=
  if delay i < s then true else if s < -(delay i : ℝ) then false else seed i

abbrev State (n : ℕ) := World × (Fin n → ℝ)

def control : Equiv.Perm (State n) where
  toFun p := (p.1,InitialData.flip (mask seed delay p.1.value) p.2)
  invFun p := (p.1,InitialData.flip (mask seed delay p.1.value) p.2)
  left_inv _ := Prod.ext rfl (InitialData.undo _ _)
  right_inv _ := Prod.ext rfl (InitialData.undo _ _)

/-- Undo the current sign control, advance the reversible score machine,
then apply the next control. This programs initial data for separate
collective solutions, without splicing their chart trajectories. -/
def step : Equiv.Perm (State n) :=
  ((control seed delay).symm.trans (Scatter.dynamics.prodCongr (Equiv.refl _))).trans
    (control seed delay)

variable (x u : Tape) (v : Stack) (z : Fin n → ℝ)

def prepare (j : ℕ) :=
  (step seed delay)^[j] (start x u v,InitialData.flip seed z)

theorem orbit (j : ℕ) :
    prepare seed delay x u v z j =
      (run x u v j,InitialData.flip (mask seed delay (run x u v j).value) z) := by
  induction j with
  | zero =>
    have e : mask seed delay 0 = seed := by
      funext i
      simp [mask,not_lt.mpr (Nat.cast_nonneg (α := ℝ) (delay i))]
    change (_,InitialData.flip seed z) = (_,InitialData.flip (mask seed delay 0) z)
    rw [e]
    rfl
  | succ j ih =>
    have e : prepare seed delay x u v z (j+1) =
        step seed delay (prepare seed delay x u v z j) := Function.iterate_succ_apply' _ _ _
    rw [e,ih]
    change control seed delay ((Scatter.dynamics.prodCongr (Equiv.refl _))
      ((control seed delay).symm (control seed delay (run x u v j,z)))) = _
    rw [Equiv.symm_apply_apply]
    have h : run x u v (j+1) = Scatter.dynamics (run x u v j) :=
      Function.iterate_succ_apply' _ _ _
    rw [h]
    rfl

theorem unchanged (j : ℕ) (i : Fin n) :
    (prepare seed delay x u v z j).2 i ^ 2 = z i ^ 2 := by
  rw [orbit]
  simp only [InitialData.flip]
  split <;> simp

def target (b : Fin 2) : Bool := decide (b = 1)

theorem stable {b : Fin 2}
    (esc : Tendsto (fun j => dir b * (run x u v j).value) atTop atTop) :
    ∀ᶠ j in atTop, (prepare seed delay x u v z j).2 = InitialData.flip (fun _ => target b) z := by
  have allModes : ∀ᶠ j in atTop, ∀ i, mask seed delay (run x u v j).value i = target b := by
    rw [Filter.eventually_all]
    intro i
    filter_upwards [esc.eventually (eventually_gt_atTop (delay i : ℝ))] with j hj
    fin_cases b
    · simp [dir] at hj
      have h : (run x u v j).value < -(delay i : ℝ) := by linarith
      have l : ¬ (delay i : ℝ) < (run x u v j).value := by linarith [(Nat.cast_nonneg (α := ℝ) (delay i))]
      simp [mask,l,h,target]
    · simp [dir] at hj
      simp [mask,hj,target]
  filter_upwards [allModes] with j hj
  rw [orbit,funext hj]

variable (D : ArrayData 4 n) {a g q : ℝ}

def data (a : ℝ) (j : ℕ) :=
  (prepare seed delay x u v (aligned D a) j).2

theorem admissible (ha : 0 < a) (freq : a^2 = g * D.temperature * strength D)
    (active : 0 < strength D) (j : ℕ) :
    ∃ f, Starts D (data seed delay x u v D a j) g f := by
  unfold data
  rw [orbit]
  exact (mask_flow D _ ha freq active).imp fun _ h => h.1

theorem unique {w : Fin n → ℝ} (ha : 0 < a) (freq : a^2 = g * D.temperature * strength D)
    {f F : Profile} (s : Starts D w g f) (r : Starts D w g F) : f = F := by
  have e := (InitialData.slope D w s).trans (InitialData.slope D w r).symm
  obtain ⟨init,y,ev,_⟩ := s
  obtain ⟨init',Y,ev',_⟩ := r
  apply Subtype.ext
  funext t
  apply neg_injective
  apply Real.exp_injective
  apply mul_left_cancel₀ (show 2*a ≠ 0 by positivity)
  rw [Affine.shape f (NormalModes.dynamics D f y ev freq) init,
    Affine.shape F (NormalModes.dynamics D F Y ev' freq) init',e]

def Locked (a g : ℝ) (b : Fin 2) : Prop :=
  ∀ᶠ j in atTop, ∀ f, Starts D (data seed delay x u v D a j) g f ↔ f = linear (dir b * a)

theorem lock_of_escape (ha : 0 < a) (freq : a^2 = g * D.temperature * strength D)
    (active : 0 < strength D) {b : Fin 2}
    (esc : Tendsto (fun j => dir b * (run x u v j).value) atTop atTop) :
    Locked seed delay x u v D a g b := by
  filter_upwards [stable seed delay x u v (aligned D a) esc] with j hj
  have e : Starts D (data seed delay x u v D a j) g (linear (dir b * a)) := by
    rw [data,hj]
    have h := InitialData.endpoints D ha freq active
    fin_cases b
    · simpa [dir,target,InitialData.flip,show InitialData.flip (fun _ : Fin n => false) (aligned D a) = aligned D a by
        funext i; simp [InitialData.flip]] using h.1
    · simpa [dir,target] using h.2.1
  intro f
  exact ⟨fun s => unique D ha freq s e,fun h => h.symm ▸ e⟩

theorem exclusive (ha : 0 < a) {b c : Fin 2}
    (l : Locked seed delay x u v D a g b) (r : Locked seed delay x u v D a g c) :
    b = c := by
  obtain ⟨j,h,k⟩ := (l.and r).exists
  have e := (k _).mp ((h _).mpr rfl)
  have f := congrArg (fun F : Profile => F.d1.1 0) e
  simp only [first] at f
  fin_cases b <;> fin_cases c <;> simp [dir] at f ⊢ <;> linarith

variable (hq : 0 < q)

/-- Almost every thermal tape selects a single tie location for all
finite mode thresholds. Contrary emitted bits continue after selection. -/
theorem selection (cold : q < 1) (ha : 0 < a)
    (freq : a^2 = g * D.temperature * strength D) (active : 0 < strength D) :
    ∀ᵐ z ∂stream hq, ∃ k, ∀ t : Tape, ∀ past : Stack,
      Locked seed delay z t past D a g (t k) ∧
      ∀ N : ℕ, ∃ j ≥ N, ((run z t past (j+1)).outgoing 0).1 ≠ t k := by
  filter_upwards [Scatter.selects hq cold] with z h
  obtain ⟨k,e⟩ := h
  exact ⟨k,fun t past =>
    ⟨lock_of_escape seed delay z t past D ha freq active (e t past).1,(e t past).2⟩⟩

theorem unbiased (cold : q < 1) (ha : 0 < a)
    (freq : a^2 = g * D.temperature * strength D) (active : 0 < strength D) :
    ∀ᵐ z ∂stream hq, ∀ b : Fin 2,
      stream one_pos {t | Locked seed delay z t v D a g b} = 1/2 := by
  filter_upwards [selection seed delay D hq cold ha freq active] with z h
  obtain ⟨k,e⟩ := h
  intro b
  have eq : {t | Locked seed delay z t v D a g b} =
      Set.pi (↑({k} : Finset ℕ) : Set ℕ) (fun _ => {b}) := by
    ext t
    have iff : Locked seed delay z t v D a g b ↔ t k = b := by
      exact ⟨exclusive seed delay z t v D ha (e t v).1,fun p => p ▸ (e t v).1⟩
    simpa [Set.pi] using iff
  let := sample_prob (show (0:ℝ) < 1 from one_pos)
  rw [eq,stream,Measure.infinitePi_pi _ (by intro i _; exact measurableSet_singleton _)]
  simp [atom,Bank.bit,sectorLaw,partition,weight]

theorem balanced_start (ha : 0 < a) (freq : a^2 = g * D.temperature * strength D)
    (active : 0 < strength D) (balance : 2*share D seed = strength D) :
    ∃ f, Starts D (data seed delay x u v D a 0) g f ∧ f = reverse f := by
  obtain ⟨f,s⟩ := admissible seed delay x u v D ha freq active 0
  exact ⟨f,s,(symmetric_iff D seed ha freq active s).mpr balance⟩

def oriented (b : Fin 2) (f : Profile) := if b = 1 then f else reverse f

/-- Use a mode's thermal ratio for the law of the independent input tape.
Both orientations use the same pressure constant. -/
theorem branches_from_tape {η c : ℝ} (h : Temporal D) (he : 0 < η) (hc : 0 < c)
    (freq : rate D η c ^ 2 = g * D.temperature * strength D) (active : 0 < strength D)
    (i : Fin n) (p : ℝ → ℝ) (cons : Conserved D c (rate D η c) p) :
    let a := rate D η c
    ∃ Λ : ℝ, ∀ᵐ z ∂stream (D.valid i).1, ∃ k, ∀ t : Tape, ∀ past : Stack,
      ∀ᶠ j in atTop, ∃ f, Starts D (data seed delay z t past D a j) g f ∧
        Matches D η c f ∧ (∃ C, OnRay (oriented (t k) f) C ∧ Endless C) ∧
        ∀ w : Vec 4, einsteinL f Λ w = couplingConstant D.ħ η •
          stress D c (dir (t k)*a) (fun s => p (dir (t k)*s)) w := by
  intro a
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos active (by positivity))
  obtain ⟨Λ,field⟩ := Feedback.paired_field D he hc p cons
  obtain ⟨_,_,back,front⟩ := InitialData.endpoints D ha freq active
  refine ⟨Λ,?_⟩
  filter_upwards [selection seed delay D (D.valid i).1 (D.valid i).2 ha freq active] with z hz
  obtain ⟨k,lock⟩ := hz
  refine ⟨k,fun t past => ?_⟩
  filter_upwards [(lock t past).1] with j hj
  refine ⟨linear (dir (t k)*a),(hj _).mpr rfl,?_⟩
  generalize t k = b
  fin_cases b
  · simp [dir,oriented]
    exact ⟨(branches D h he hc).2,back,fun w => (field w).2⟩
  · simp [dir,oriented]
    exact ⟨(branches D h he hc).1,front,fun w => (field w).1⟩

#print axioms Programming.orbit
#print axioms Programming.unchanged
#print axioms Programming.stable
#print axioms Programming.admissible
#print axioms Programming.unique
#print axioms Programming.lock_of_escape
#print axioms Programming.exclusive
#print axioms Programming.selection
#print axioms Programming.unbiased
#print axioms Programming.balanced_start
#print axioms Programming.branches_from_tape

end Programming

namespace Driven

open Conformal.Affine Inference TwoBranches Filter Topology

variable {n : ℕ} (D : ArrayData 4 n) (f : Profile) (y u : Fin n → ℝ → ℝ)
  {g a η c : ℝ}

/-- The extra mode derivatives u are supplied by a controller. -/
def Flow (g : ℝ) : Prop :=
  (∀ t, HasDerivAt (wave f) (NormalModes.current D y t) t) ∧
  ∀ i t, HasDerivAt (y i) (g * D.energyWeight i * D.row i 0 * wave f t + u i t) t

def source (t : ℝ) := ∑ i, D.row i 0 * u i t

theorem balance (ev : Flow D f y u g) (freq : a^2 = g * D.temperature * strength D)
    (t : ℝ) : Inference.acceleration f t = a^2 * wave f t + source D u t := by
  have e : velocity f = NormalModes.current D y :=
    funext fun s => (wave_deriv f s).unique (ev.1 s)
  have d : HasDerivAt (NormalModes.current D y)
      (∑ i, D.row i 0 * (g * D.energyWeight i * D.row i 0 * wave f t + u i t)) t := by
    apply HasDerivAt.fun_sum
    intro i _
    exact (ev.2 i t).const_mul _
  simp only [mul_add,Finset.sum_add_distrib,Collective.collapse,← freq,← e] at d
  exact (velocity_deriv f t).unique d

theorem unchanged_iff (ev : Flow D f y u g)
    (freq : rate D η c ^ 2 = g * D.temperature * strength D)
    (h : Temporal D) (he : 0 < η) (hc : 0 < c) {k : Vec 4} (hk : IsNull k) :
    Matches D η c f ↔ ∀ t, source D u t = 0 := by
  constructor
  · intro m t
    have e := balance D f y u ev freq t
    rw [Inference.acceleration,necessary D h he hc f m hk t] at e
    linarith
  · intro zero
    apply sufficient D h he hc
    intro t
    apply mul_right_cancel₀ (show wave f t ≠ 0 from (Real.exp_pos _).ne')
    exact (balance D f y u ev freq t).trans (by rw [zero,add_zero])

/-- Additional enthalpy in units with the gravitational coupling absorbed. -/
def extra (t : ℝ) := 2 * wave f t * source D u t

def density (a t : ℝ) := 3 * Real.exp (-2*f.1 t) * (f.d1.1 t ^ 2 - a^2)

theorem continuity (ev : Flow D f y u g)
    (freq : a^2 = g * D.temperature * strength D) (t : ℝ) :
    HasDerivAt (density f a) (-3*f.d1.1 t * extra D f u t) t := by
  have d : HasDerivAt f.1 (f.d1.1 t) t := (f.differentiable t).hasDerivAt
  have b : HasDerivAt f.d1.1 (f.d1.d1.1 t) t := (f.d1.differentiable t).hasDerivAt
  convert (((d.const_mul (-2)).exp.const_mul 3).mul ((b.pow 2).sub_const (a^2))) using 1
  · rfl
  have e := balance D f y u ev freq t
  rw [Inference.acceleration] at e
  rw [show Real.exp (-2*f.1 t) = wave f t ^ 2 by
    rw [wave,sq,← Real.exp_add]; congr 1; ring,extra]
  norm_num
  linear_combination 6 * f.d1.1 t * wave f t * e

def correction (a : ℝ) (x : Vec 4) :=
  (extra D f u (x 0) - density f a (x 0)) • minkowskiMatrix 4 +
    extra D f u (x 0) • e00 4

theorem field (ev : Flow D f y u g)
    (freq : rate D η c ^ 2 = g * D.temperature * strength D)
    (he : 0 < η) (hc : 0 < c) (p : ℝ → ℝ) (z : ℝ)
    (pressure : ∀ t, p t = z - fluidEnthalpy f D c t / 2) (x : Vec 4) :
    einsteinL f (couplingConstant D.ħ η * z) x =
      couplingConstant D.ħ η • fluid f D c p x + correction D f u (rate D η c) x := by
  have link : couplingConstant D.ħ η * fluidEnthalpy f D c (x 0) =
      2 * Real.exp (-2 * f.1 (x 0)) * rate D η c ^ 2 := by
    rw [fluidEnthalpy,couplingConstant,ArrayData.temperature,← square D he hc]
    have := D.hp
    have := D.kp
    field_simp
  have e := balance D f y u ev freq (x 0)
  rw [Inference.acceleration] at e
  have sqw : Real.exp (-2*f.1 (x 0)) = wave f (x 0) ^ 2 := by
    rw [wave,sq,← Real.exp_add]; congr 1; ring
  rw [einsteinL,einstein_eq,fluid,pressure,smul_add,smul_smul,smul_smul,correction,
    add_add_add_comm,← add_smul,← add_smul,density,extra,sqw]
  rw [sqw] at link
  norm_num
  congr 2
  · linear_combination link / 2 + 2 * wave f (x 0) * e
  · linear_combination -link + 2 * wave f (x 0) * e

/-- The extra source also measures exactly the mismatch of the
oscillator entropy limit with the geometric area target. -/
theorem area_limit (ev : Flow D f y u g)
    (freq : rate D η c ^ 2 = g * D.temperature * strength D)
    (h : Temporal D) (he : 0 < η) (hc : 0 < c) (x k : Vec 4) (hk : IsNull k) :
    Tendsto (D.entropySignal (probe f x k)) (𝓝[≠] 0)
      (𝓝 (η * area c f x k - η*c*extra D f u (x 0)*k 0^2)) := by
  have b := D.entropy_limit (probe f x k)
  rw [Conformal.response D h,signal,← square D he hc] at b
  have e := balance D f y u ev freq (x 0)
  rw [Inference.acceleration] at e
  have sqw : Real.exp (-2*f.1 (x 0)) = wave f (x 0) ^ 2 := by
    rw [wave,sq,← Real.exp_add]; congr 1; ring
  rw [focus c f x k hk,extra,sqw]
  rw [sqw] at b
  convert b using 2
  linear_combination 2 * η*c * wave f (x 0) * k 0^2 * e

theorem increasing (acc : ∀ t : ℝ, 0 ≤ t → 0 ≤ Inference.acceleration f t) :
    MonotoneOn (velocity f) (Set.Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · exact (continuous_iff_continuousAt.mpr fun t =>
      (velocity_deriv f t).continuousAt).continuousOn
  · exact fun t _ => (velocity_deriv f t).differentiableAt.differentiableWithinAt
  · intro t h
    rw [(velocity_deriv f t).deriv]
    exact acc t (interior_subset h)

theorem ceiling (acc : ∀ t : ℝ, 0 ≤ t → 0 ≤ Inference.acceleration f t)
    {s : ℝ} (hs : 0 ≤ s) (pos : 0 < velocity f s) (t : ℝ) :
    affineClock f t ≤ affineClock f s + Real.exp (f.1 s) / velocity f s := by
  rcases le_total t s with h|h
  · exact ((clock_strict f).monotone h).trans (le_add_of_nonneg_right (by positivity))
  let m (r : ℝ) := velocity f s * affineClock f r + Real.exp (f.1 r)
  have d (r : ℝ) : HasDerivAt m
      ((velocity f s - velocity f r) * Real.exp (2*f.1 r)) r := by
    have e : HasDerivAt f.1 (f.d1.1 r) r := (f.differentiable r).hasDerivAt
    convert ((clock_rate f r).const_mul (velocity f s)).add e.exp using 1
    rw [sub_mul,show velocity f r = -f.d1.1 r * Real.exp (-f.1 r) from rfl,mul_assoc,← Real.exp_add,
      show -f.1 r + 2*f.1 r = f.1 r by ring]
    ring
  have anti : AntitoneOn m (Set.Ici s) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact (continuous_iff_continuousAt.mpr fun r => (d r).continuousAt).continuousOn
    · exact fun r _ => (d r).differentiableAt.differentiableWithinAt
    · intro r hr
      have l : s ≤ r := interior_subset hr
      rw [(d r).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (increasing f acc hs (hs.trans l) l)) (Real.exp_pos _).le
  have b := anti (le_refl s) h h
  unfold m at b
  rw [← sub_le_iff_le_add',le_div_iff₀ pos]
  linarith [Real.exp_pos (f.1 t)]

theorem stationary (rest : velocity f 0 = 0)
    (acc : ∀ t : ℝ, 0 ≤ t → 0 ≤ Inference.acceleration f t)
    (writes : ∃ C, OnRay f C ∧ Endless C) :
    ∀ t : ℝ, 0 ≤ t → f.1 t = f.1 0 := by
  obtain ⟨C,ray,endless⟩ := writes
  have zero (s : ℝ) (hs : 0 ≤ s) : velocity f s = 0 := by
    refine le_antisymm ?_ (rest.ge.trans (increasing f acc (le_refl (0:ℝ)) hs hs))
    by_contra! pos
    obtain ⟨n,hn⟩ := exists_nat_gt (C.channel.rate *
      (affineClock f s + Real.exp (f.1 s) / velocity f s))
    obtain ⟨t,ht,le⟩ := endless n
    have e := C.count_from_reset ht ray.2
    rw [ray.1,Affine.origin,sub_zero] at e
    exact hn.not_ge ((Nat.cast_le.mpr le).trans (e.trans
      (mul_le_mul_of_nonneg_left (ceiling f acc hs pos t) C.channel.rate_pos.le)))
  have d (s : ℝ) (hs : s ∈ interior (Set.Ici (0:ℝ))) : deriv (wave f) s = 0 :=
    (wave_deriv f s).deriv.trans (zero s (interior_subset hs))
  have cont : ContinuousOn (wave f) (Set.Ici 0) :=
    (continuous_iff_continuousAt.mpr fun t => (wave_deriv f t).continuousAt).continuousOn
  have diff : DifferentiableOn ℝ (wave f) (interior (Set.Ici 0)) :=
    fun t _ => (wave_deriv f t).differentiableAt.differentiableWithinAt
  have inc := monotoneOn_of_deriv_nonneg (convex_Ici _) cont diff (fun s h => (d s h).ge)
  have dec := antitoneOn_of_deriv_nonpos (convex_Ici _) cont diff (fun s h => (d s h).le)
  intro t ht
  exact neg_injective (Real.exp_injective (le_antisymm (dec (le_refl (0:ℝ)) ht ht)
    (inc (le_refl (0:ℝ)) ht ht)))

theorem negative_required (ev : Flow D f y u g)
    (freq : a^2 = g * D.temperature * strength D)
    (rest : NormalModes.current D y 0 = 0)
    (changes : ∃ t : ℝ, 0 ≤ t ∧ f.1 t ≠ f.1 0)
    (writes : ∃ C, OnRay f C ∧ Endless C) :
    ∃ t : ℝ, 0 ≤ t ∧ extra D f u t < -(2 * wave f t ^ 2 * a ^ 2) := by
  by_contra! bound
  obtain ⟨s,hs,ne⟩ := changes
  apply ne
  refine stationary f (((wave_deriv f 0).unique (ev.1 0)).trans rest) ?_ writes s hs
  intro t ht
  rw [balance D f y u ev freq]
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2 * wave f t by unfold wave; positivity)
  have h := bound t ht
  unfold extra at h
  linarith

/-- Inverse control realizes a specified smooth history. This does not
derive the controller from a record or assign its thermodynamic cost. -/
theorem realize (active : 0 < strength D) (g : ℝ) :
    ∃ U, Flow D f (Collective.modes D f) U g := by
  refine ⟨fun i t => D.entropyWeight i * D.row i 0 * Inference.acceleration f t /
      strength D - g * D.energyWeight i * D.row i 0 * wave f t,?_,?_⟩
  · intro t
    have e : NormalModes.current D (Collective.modes D f) t = velocity f t := by
      calc
        _ = (∑ i, D.entropyWeight i * D.row i 0 ^ 2) * velocity f t / strength D := by
          rw [Finset.sum_mul,Finset.sum_div]
          apply Finset.sum_congr rfl
          intro i _
          unfold Collective.modes
          ring
        _ = _ := mul_div_cancel_left₀ _ active.ne'
    rw [e]
    exact wave_deriv f t
  · intro i t
    rw [add_sub_cancel]
    exact ((velocity_deriv f t).const_mul (D.entropyWeight i * D.row i 0)).div_const _

def cubic : Profile := ⟨fun t => t^3,by fun_prop⟩

theorem cubic_first (t : ℝ) : cubic.d1.1 t = 3*t^2 := by
  simp [Profile.d1,cubic]

theorem cubic_endless : ∃ C, OnRay cubic C ∧ Endless C := by
  have bound : MonotoneOn (fun t => affineClock cubic t - t) (Set.Ici 0) := by
    have d (t : ℝ) := (clock_rate cubic t).sub (hasDerivAt_id' t)
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact (continuous_iff_continuousAt.mpr fun t => (d t).continuousAt).continuousOn
    · exact fun t _ => (d t).differentiableAt.differentiableWithinAt
    · intro t ht
      have p : 0 ≤ t := interior_subset ht
      change 0 ≤ deriv (affineClock cubic - (fun x => x)) t
      rw [(d t).deriv]
      exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by unfold cubic; dsimp; positivity))
  let r : InfiniteWhole.BoundedRateChannel := ⟨1,one_pos⟩
  refine ⟨_,ray_registrar cubic r,fun n => ⟨n,by positivity,Nat.le_floor ?_⟩⟩
  apply le_trans _ (le_max_right _ _)
  have e := bound (le_refl (0:ℝ)) (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) n)
  simpa [r,Affine.origin] using e

theorem cubic_past : ¬ ∃ C, OnRay (reverse cubic) C ∧ Endless C := by
  intro writes
  have rest : velocity (reverse cubic) 0 = 0 := by
    simp [velocity,reverse_first,cubic_first]
  have acc (t : ℝ) (ht : 0 ≤ t) : 0 ≤ Inference.acceleration (reverse cubic) t := by
    have e : (reverse cubic).d1.1 = fun s => -(3*s^2) := by
      funext s
      simp [reverse_first,cubic_first]
    have h : (reverse cubic).d1.d1.1 t = -(6*t) := by
      change deriv (reverse cubic).d1.1 t = _
      rw [e]
      refine ((((hasDerivAt_id' t).pow 2).const_mul 3).neg).deriv.trans ?_
      ring
    rw [Inference.acceleration,h]
    exact mul_nonneg (by nlinarith [sq_nonneg ((reverse cubic).d1.1 t)]) (Real.exp_pos _).le
  have e := stationary _ rest acc writes 1 one_pos.le
  norm_num [reverse,cubic] at e

/-- The area target itself becomes negative on a nonzero null test.
Adding another nonnegative entropy response cannot repair this case. -/
theorem negative_area (rest : velocity f 0 = 0)
    (changes : ∃ t : ℝ, 0 ≤ t ∧ f.1 t ≠ f.1 0)
    (writes : ∃ C, OnRay f C ∧ Endless C)
    (hc : 0 < c) {k : Vec 4} (hk : IsNull k) :
    ∃ x : Vec 4, 0 ≤ x 0 ∧ area c f x k < 0 := by
  obtain ⟨s,hs,ne⟩ := changes
  by_contra! h
  apply ne
  refine stationary f rest ?_ writes s hs
  intro t ht
  have e := h (fun _ => t) ht
  rw [focus c f _ k hk] at e
  have p := sq_pos_of_ne_zero (HorizonPencil.null_time_ne_zero hk)
  rw [Inference.acceleration]
  exact mul_nonneg (nonneg_of_mul_nonneg_right
    (nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_right e hc) p)
    (by positivity)) (Real.exp_pos _).le

theorem example_flow (active : 0 < strength D) (g : ℝ) :
    ∃ y u, Flow D cubic y u g ∧ (∀ i, y i 0 = 0) ∧
      (∃ C, OnRay cubic C ∧ Endless C) ∧
      ¬ ∃ C, OnRay (reverse cubic) C ∧ Endless C := by
  obtain ⟨U,flow⟩ := realize D cubic active g
  exact ⟨_,U,flow,fun i => by simp [Collective.modes,velocity,cubic_first],
    cubic_endless,cubic_past⟩

#print axioms Driven.balance
#print axioms Driven.unchanged_iff
#print axioms Driven.continuity
#print axioms Driven.field
#print axioms Driven.area_limit
#print axioms Driven.increasing
#print axioms Driven.ceiling
#print axioms Driven.stationary
#print axioms Driven.negative_required
#print axioms Driven.realize
#print axioms Driven.cubic_first
#print axioms Driven.cubic_endless
#print axioms Driven.cubic_past
#print axioms Driven.negative_area
#print axioms Driven.example_flow

end Driven

namespace PhaseGate

open Conformal.Affine Inference Filter Topology

variable {n : ℕ} (D : ArrayData 4 n) (r : ℝ)

/-- The signed clock rate supplies the initial orientation. The controller
reads a bounded contrast of the two reciprocal quadratures. -/
def contrastAt (θ : ℝ → ℝ) (t : ℝ) :=
  (Real.tan (θ t) - (Real.tan (θ t))⁻¹) / (Real.tan (θ t) + (Real.tan (θ t))⁻¹)

def memory (t : ℝ) := Real.tanh (2*r*t)

theorem readout (θ : ℝ → ℝ) (clk : Quadrature.Clock θ (2*r)) (t : ℝ) :
    contrastAt θ t = memory r t := by
  rw [contrastAt,Quadrature.ratio θ clk,memory,Real.tanh_eq,Real.exp_neg]

theorem update (t : ℝ) :
    HasDerivAt (memory r) (2*r*(1-memory r t ^ 2)) t := by
  have d := (hasDerivAt_id' t).const_mul (2*r)
  unfold memory
  simp only [Real.tanh_eq_sinh_div_cosh]
  apply (d.sinh.div d.cosh (Real.cosh_pos _).ne').congr_deriv
  field_simp

def path : Profile := ⟨fun t => r*t - memory r t / 2,by
  simp only [memory,Real.tanh_eq_sinh_div_cosh]
  have h : ∀ t : ℝ, Real.cosh (2*r*t) ≠ 0 := fun _ => (Real.cosh_pos _).ne'
  fun_prop⟩

theorem first (t : ℝ) : (path r).d1.1 t = r * memory r t ^ 2 := by
  refine (((hasDerivAt_id' t).const_mul r).sub ((update r t).div_const 2)).deriv.trans ?_
  ring

theorem second (t : ℝ) : (path r).d1.d1.1 t = 4*r^2*memory r t*(1-memory r t^2) := by
  change deriv (path r).d1.1 t = _
  rw [funext (first r)]
  refine (((update r t).pow 2).const_mul r).deriv.trans ?_
  ring

def gain (m : ℝ) := m^4 - 4*m*(1-m^2)

theorem curvature (t : ℝ) :
    (path r).d1.1 t ^ 2 - (path r).d1.d1.1 t = r^2 * gain (memory r t) := by
  rw [first,second,gain]
  ring

theorem reverse_path : reverse (path r) = path (-r) := by
  apply Subtype.ext
  funext t
  simp [reverse,path,memory,mul_neg,neg_mul]

variable (g : ℝ) (θ : ℝ → ℝ) (f : Profile)

/-- Autonomous gain modulation. No chart time enters the gate separately
from the current quadratures and drive. -/
def input (i : Fin n) (t : ℝ) :=
  (gain (contrastAt θ t) - 1) * (g * D.energyWeight i * D.row i 0 * wave f t)

def Coupled (y : Fin n → ℝ → ℝ) :=
  Quadrature.Clock θ (2*r) ∧ Driven.Flow D f y (input D g θ f) g

theorem realizes (active : 0 < strength D) (freq : r^2 = g * D.temperature * strength D)
    (clk : Quadrature.Clock θ (2*r)) :
    Coupled D r g θ (path r) (Collective.modes D (path r)) := by
  obtain ⟨_,h,_⟩ := Driven.realize D (path r) active g
  refine ⟨clk,h,?_⟩
  intro i t
  convert ((velocity_deriv (path r) t).const_mul (D.entropyWeight i * D.row i 0)).div_const
    (strength D) using 1
  · rfl
  rw [input,readout r θ clk,Inference.acceleration,curvature,freq,D.thermal]
  field_simp
  ring

theorem equation {y : Fin n → ℝ → ℝ} (ev : Coupled D r g θ f y)
    (freq : r^2 = g * D.temperature * strength D) (t : ℝ) :
    Inference.acceleration f t = r^2 * gain (memory r t) * wave f t := by
  rw [Driven.balance D f y _ ev.2 freq,Driven.source]
  simp only [input,readout r θ ev.1,mul_left_comm (D.row _ 0) (gain (memory r t) - 1),
    ← Finset.mul_sum,Collective.collapse,← freq]
  ring

/-- The gate determines the whole profile from a unit drive at rest. -/
theorem unique {y : Fin n → ℝ → ℝ} (ev : Coupled D r g θ f y)
    (freq : r^2 = g * D.temperature * strength D)
    (init : f.1 0 = 0) (rest : ∀ i, y i 0 = 0) : f = path r := by
  have zero : velocity f 0 = 0 := by
    rw [(wave_deriv f 0).unique (ev.2.1 0)]
    simp [NormalModes.current,rest]
  let F := path r
  let W (t : ℝ) := velocity f t * wave F t - wave f t * velocity F t
  have d (t : ℝ) : HasDerivAt W 0 t := by
    apply (((velocity_deriv f t).mul (wave_deriv F t)).sub
      ((wave_deriv f t).mul (velocity_deriv F t))).congr_deriv
    rw [equation D r g θ f ev freq]
    unfold F
    rw [Inference.acceleration,curvature]
    ring
  have e (t : ℝ) : velocity f t * wave F t = wave f t * velocity F t := by
    apply sub_eq_zero.mp
    change W t = 0
    rw [is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
      (fun s => (d s).deriv) t 0]
    simp [W,F,velocity,first,memory,show f.d1.1 0 = 0 by
      simpa [velocity,wave,init] using zero]
  have z (t : ℝ) : HasDerivAt (fun s => wave f s / wave F s) 0 t := by
    apply ((wave_deriv f t).div (wave_deriv F t) (Real.exp_pos _).ne').congr_deriv
    simp [e]
  apply Subtype.ext
  funext t
  have q := is_const_of_deriv_eq_zero (fun s => (z s).differentiableAt)
    (fun s => (z s).deriv) t 0
  simp [wave,F,path,memory,init,div_eq_iff (Real.exp_pos _).ne'] at q
  simp only [path,memory]
  linarith

theorem endless (hr : 0 < r) : ∃ C, OnRay (path r) C ∧ Endless C := by
  have mono : Monotone (path r).1 := by
    apply monotone_of_deriv_nonneg (fun t => (path r).differentiable t)
    intro t
    change 0 ≤ (path r).d1.1 t
    rw [first]
    positivity
  have bound : MonotoneOn (fun t => affineClock (path r) t - t) (Set.Ici 0) := by
    have d (t : ℝ) := (clock_rate (path r) t).sub (hasDerivAt_id' t)
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact (continuous_iff_continuousAt.mpr fun t => (d t).continuousAt).continuousOn
    · exact fun t _ => (d t).differentiableAt.differentiableWithinAt
    · intro t ht
      have p : 0 ≤ t := interior_subset ht
      have h : 0 ≤ (path r).1 t := (show (path r).1 0 = 0 by simp [path,memory]) ▸ mono p
      change 0 ≤ deriv (affineClock (path r) - (fun x => x)) t
      rw [(d t).deriv]
      exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
  let b : InfiniteWhole.BoundedRateChannel := ⟨1,one_pos⟩
  refine ⟨_,ray_registrar (path r) b,fun n => ⟨n,by positivity,Nat.le_floor ?_⟩⟩
  apply le_trans _ (le_max_right _ _)
  have e := bound (le_refl (0:ℝ)) (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) n)
  simpa [b,Affine.origin] using e

theorem finite_reverse (hr : 0 < r) :
    ¬ ∃ C, OnRay (reverse (path r)) C ∧ Endless C := by
  rw [reverse_path]
  intro writes
  have rest : velocity (path (-r)) 0 = 0 := by simp [velocity,first,memory]
  have acc (t : ℝ) (ht : 0 ≤ t) : 0 ≤ Inference.acceleration (path (-r)) t := by
    have m : memory (-r) t ≤ 0 := by
      rw [memory,Real.tanh_eq_sinh_div_cosh]
      exact div_nonpos_of_nonpos_of_nonneg (Real.sinh_nonpos_iff.mpr
        (by rw [mul_neg,neg_mul]; exact neg_nonpos.mpr (by positivity))) (Real.cosh_pos _).le
    have l : memory (-r) t ^ 2 < 1 := Real.tanh_sq_lt_one _
    rw [Inference.acceleration,curvature,gain]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr
      ((mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr l.le)).trans
        (by positivity)))) (Real.exp_pos _).le
  have e := Driven.stationary _ rest acc writes (1/r) (by positivity)
  have l := Real.tanh_lt_one 2
  simp [path,memory,hr.ne'] at e
  linarith

theorem reflection {y : Fin n → ℝ → ℝ} (ev : Coupled D r g θ f y) :
    Coupled D (-r) g (fun t => θ (-t)) (reverse f) (fun i t => -y i (-t)) := by
  refine ⟨⟨by simpa using ev.1.1,?_⟩,?_,?_⟩
  · intro t
    obtain ⟨lo,hi,d⟩ := ev.1.2 (-t)
    refine ⟨lo,hi,?_⟩
    apply (d.comp t (hasDerivAt_id' t).neg).congr_deriv
    ring
  · intro t
    have d := (ev.2.1 (-t)).comp t (hasDerivAt_id' t).neg
    simpa [wave,reverse,NormalModes.current,Function.comp_def,Finset.sum_neg_distrib] using! d
  · intro i t
    have d := ((ev.2.2 i (-t)).comp t (hasDerivAt_id' t).neg).neg
    simpa [wave,reverse,input,contrastAt,Function.comp_def] using! d

theorem saturates (hr : 0 < r) : Tendsto (memory r) atTop (𝓝 1) := by
  have z : Tendsto (fun t : ℝ => Real.exp (-(2*r*t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (show 0 < 2*r by positivity))
  have b := z.pow 2
  have e := (b.const_sub 1).div (b.const_add 1) (by norm_num)
  have eq : memory r = fun t => (1 - Real.exp (-(2*r*t)) ^ 2) /
      (1 + Real.exp (-(2*r*t)) ^ 2) := by
    funext t
    rw [memory,Real.tanh_eq,Real.exp_neg]
    have := Real.exp_pos (2*r*t)
    field_simp
  rw [eq]
  simpa using! e

theorem settles (hr : 0 < r) :
    Tendsto (fun t => (path r).d1.1 t ^ 2 - (path r).d1.d1.1 t) atTop (𝓝 (r^2)) := by
  have m := saturates r hr
  have h := ((m.pow 4).sub ((m.const_mul 4).mul ((m.pow 2).const_sub 1))).const_mul (r^2)
  simp only [curvature,gain]
  simpa using h

theorem fades (hr : 0 < r) :
    Tendsto (wave (path r)) atTop (𝓝 0) := by
  have up : Tendsto (path r).1 atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop ((b+1)/r)] with t ht
    have m : memory r t < 1 := Real.tanh_lt_one _
    change b ≤ r*t - memory r t / 2
    linarith [(div_le_iff₀' hr).mp ht]
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp up

theorem transient {y : Fin n → ℝ → ℝ} (ev : Coupled D r g θ f y)
    (freq : r^2 = g * D.temperature * strength D)
    (init : f.1 0 = 0) (rest : ∀ i, y i 0 = 0) (hr : 0 < r) :
    Tendsto (Driven.extra D f (input D g θ f)) atTop (𝓝 0) ∧
    Tendsto (Driven.density f r) atTop (𝓝 0) := by
  have eq := unique D r g θ f ev freq init rest
  subst f
  have w := fades r hr
  have s := settles r hr
  have m := saturates r hr
  constructor
  · have e (t : ℝ) : Driven.source D (input D g θ (path r)) t =
        ((path r).d1.1 t ^ 2 - (path r).d1.d1.1 t) * wave (path r) t -
        r^2 * wave (path r) t := by
      have b := Driven.balance D _ y _ ev.2 freq t
      rw [Inference.acceleration] at b
      linarith
    unfold Driven.extra
    simp only [e]
    simpa using! (w.const_mul 2).mul ((s.mul w).sub (w.const_mul (r^2)))
  · have e (t : ℝ) : Real.exp (-2*(path r).1 t) = wave (path r) t ^ 2 := by
      rw [wave,sq,← Real.exp_add]; congr 1; ring
    unfold Driven.density
    simp only [e,first]
    simpa using! ((w.pow 2).const_mul 3).mul ((((m.pow 2).const_mul r).pow 2).sub_const (r^2))

/-- The selected direction persists in a single history. Its transition
still violates the original positive area target on some null test. -/
theorem orientation {y : Fin n → ℝ → ℝ} (ev : Coupled D r g θ f y)
    (freq : r^2 = g * D.temperature * strength D)
    (init : f.1 0 = 0) (rest : ∀ i, y i 0 = 0) (hr : 0 < r)
    {c : ℝ} (hc : 0 < c) {k : Vec 4} (hk : IsNull k) :
    (∃ C, OnRay f C ∧ Endless C) ∧
    (¬ ∃ C, OnRay (reverse f) C ∧ Endless C) ∧
    ∃ x : Vec 4, 0 ≤ x 0 ∧ area c f x k < 0 := by
  rw [unique D r g θ f ev freq init rest]
  refine ⟨endless r hr,finite_reverse r hr,
    Driven.negative_area _ (by simp [velocity,first,memory]) ?_ (endless r hr) hc hk⟩
  refine ⟨1/r,by positivity,?_⟩
  have m : memory r (1/r) < 1 := Real.tanh_lt_one _
  change r*(1/r) - memory r (1/r)/2 ≠ r*0 - memory r 0/2
  rw [show memory r 0 = 0 by simp [memory],one_div,mul_inv_cancel₀ hr.ne']
  rw [one_div] at m
  linarith

#print axioms PhaseGate.readout
#print axioms PhaseGate.update
#print axioms PhaseGate.first
#print axioms PhaseGate.second
#print axioms PhaseGate.curvature
#print axioms PhaseGate.reverse_path
#print axioms PhaseGate.realizes
#print axioms PhaseGate.equation
#print axioms PhaseGate.unique
#print axioms PhaseGate.endless
#print axioms PhaseGate.finite_reverse
#print axioms PhaseGate.reflection
#print axioms PhaseGate.saturates
#print axioms PhaseGate.settles
#print axioms PhaseGate.fades
#print axioms PhaseGate.transient
#print axioms PhaseGate.orientation

end PhaseGate

namespace ReturnRisk

open Evidence Persistence SignFeedback Filter MeasureTheory

variable {q : ℝ} (hq : 0 < q)

/-- Zeros reinforce a positive lead and ones oppose it. This counter
measures the accumulated opposition before the first tie. -/
def count (w : Tape) (N : ℕ) : ℤ :=
  ∑ j ∈ Finset.range N, if w j = 1 then 1 else -1

def First (d N : ℕ) (w : Tape) : Prop :=
  count w N = d ∧ ∀ j < N, count w j ≠ d

def Hit (d : ℕ) (w : Tape) : Prop := ∃ N, count w N = d

theorem step (w : Tape) (N : ℕ) :
    count w (N+1) = count w N + if w N = 1 then 1 else -1 :=
  Finset.sum_range_succ _ _

theorem crosses (w : Tape) (d N : ℕ) (h : (d : ℤ) ≤ count w N) : Hit d w := by
  induction N with
  | zero =>
    simp [count] at h
    exact ⟨0,by simp [count,h]⟩
  | succ N ih =>
    by_cases e : count w (N+1) = d
    · exact ⟨N+1,e⟩
    rw [step] at h e
    apply ih
    split at h <;> split at e <;> omega

theorem distance (q : ℝ) (w : Tape) (N : ℕ) :
    displacement q 1 (List.ofFn (prefixWord id N w)) = count w N * tick q 1 := by
  induction N with
  | zero => simp [count,displacement]
  | succ N ih =>
    unfold displacement at *
    rw [List.ofFn_succ',List.concat_eq_append,step]
    simp only [List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
    rw [show (fun i : Fin N => prefixWord id (N+1) w i.castSucc) =
        prefixWord id N w from rfl,ih]
    by_cases h : w N = 1 <;> simp [prefixWord,h] <;> ring

theorem transport {N d : ℕ} (r : Fin N → Fin 2) (h : First d N (Scatter.pad r)) :
    likelihood hq 0 (List.ofFn r) = q^d * likelihood hq 1 (List.ofFn r) := by
  have e := distance q (Scatter.pad r) N
  rw [h.1,show prefixWord id N (Scatter.pad r) = r by
    funext i; simp [prefixWord,Scatter.pad]] at e
  rw [word hq one_pos,e,odds,tick]
  push_cast
  rw [show 2*1*((d:ℝ)*(-Real.log q/(2*1))) = -(d * Real.log q) by ring,
    Real.exp_neg,Real.exp_nat_mul,Real.exp_log hq]
  field_simp

theorem local_test (w : Tape) (d N : ℕ) :
    First d N (Scatter.pad (prefixWord id N w)) ↔ First d N w := by
  have e (j : ℕ) (hj : j ≤ N) : count (Scatter.pad (prefixWord id N w)) j = count w j := by
    apply Finset.sum_congr rfl
    intro i hi
    have l := (Finset.mem_range.mp hi).trans_le hj
    simp [Scatter.pad,l,prefixWord]
  unfold First
  rw [e N le_rfl]
  exact and_congr_right fun _ => forall_congr' fun j =>
    forall_congr' fun hj => by rw [e j hj.le]

def cell (b : Fin 2) (d N : ℕ) (r : Fin N → Fin 2) : Set Tape :=
  {z | First d N (Scatter.pad r) ∧ prefixWord (compareBit b) N z = r}

theorem measurable_cell (b : Fin 2) (d N : ℕ) (r : Fin N → Fin 2) :
    MeasurableSet (cell b d N r) := by
  have m : Measurable (prefixWord (compareBit b) N) :=
    Measurable.of_eval fun i => (measurable_of_finite (fun a : Fin 2 => b+a)).comp
      (measurable_pi_apply i.val)
  by_cases h : First d N (Scatter.pad r)
  · simp only [cell,h,true_and]
    exact m (measurableSet_singleton r)
  · simp [cell,h]

def passage (b : Fin 2) (d N : ℕ) := {z : Tape | First d N (compareBit b z)}

theorem partition_cells (b : Fin 2) (d N : ℕ) :
    passage b d N = ⋃ r, cell b d N r := by
  ext z
  rw [Set.mem_iUnion]
  constructor
  · intro h
    exact ⟨_,(local_test _ _ _).mpr h,rfl⟩
  · rintro ⟨r,h,e⟩
    subst r
    exact (local_test _ _ _).mp h

theorem mass (b : Fin 2) (d N : ℕ) :
    stream hq (passage b d N) = ∑' r, stream hq (cell b d N r) := by
  rw [partition_cells]
  apply measure_iUnion _ (measurable_cell b d N)
  intro r s ne
  exact Set.disjoint_left.mpr fun _ hr hs => ne (hr.2.symm.trans hs.2)

theorem passage_ratio (d N : ℕ) :
    stream hq (passage 0 d N) = ENNReal.ofReal (q^d) * stream hq (passage 1 d N) := by
  rw [mass,mass,← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro r
  by_cases e : First d N (Scatter.pad r)
  · simp only [cell,e,true_and]
    rw [independent hq 0 N r,independent hq 1 N r,transport hq r e,
      ENNReal.ofReal_mul (by positivity)]
  · simp [cell,e]

theorem total (b : Fin 2) (d : ℕ) :
    stream hq {z | Hit d (compareBit b z)} = ∑' N, stream hq (passage b d N) := by
  have eq : {z | Hit d (compareBit b z)} = ⋃ N, passage b d N := by
    ext z
    rw [Set.mem_iUnion]
    constructor
    · intro h
      change ∃ N, count (compareBit b z) N = d at h
      exact ⟨Nat.find h,Nat.find_spec h,fun j hj => Nat.find_min h hj⟩
    · rintro ⟨N,h⟩
      exact ⟨N,h.1⟩
  rw [eq]
  apply measure_iUnion
  · intro j k ne
    apply Set.disjoint_left.mpr
    intro z hj hk
    rcases lt_or_gt_of_ne ne with l|l
    · exact hk.2 j l hj.1
    · exact hj.2 k l hk.1
  · intro N
    rw [partition_cells]
    exact MeasurableSet.iUnion (measurable_cell b d N)

theorem eventual_hit (cold : q < 1) (d : ℕ) :
    stream hq {z | Hit d (compareBit 1 z)} = 1 := by
  let := probability hq
  have ae : ∀ᵐ z ∂stream hq, Hit d (compareBit 1 z) := by
    filter_upwards [escape hq _ _ 1 (independent hq 1) one_pos cold] with z h
    obtain ⟨N,hn⟩ := (h.eventually (eventually_ge_atTop (d * tick q 1))).exists
    have e := distance q (compareBit 1 z) N
    change displacement q 1 (List.ofFn (prefixWord id N (compareBit 1 z))) ≥ _ at hn
    rw [e] at hn
    apply crosses _ _ N
    have l := le_of_mul_le_mul_right hn (tick_pos hq cold one_pos)
    exact_mod_cast l
  exact (measure_congr (ae_eq_univ.mpr ae)).trans measure_univ

theorem risk (cold : q < 1) (d : ℕ) :
    stream hq {z | Hit d z} = ENNReal.ofReal (q^d) := by
  have h := total hq 0 d
  rw [show compareBit 0 = id by funext z j; simp [compareBit]] at h
  simp only [id_eq] at h
  rw [h]
  simp_rw [passage_ratio hq]
  rw [ENNReal.tsum_mul_left,← total,eventual_hit hq cold,mul_one]

open Scatter

def trial (b : Fin 2) (d : ℕ) (z u : Tape) (v : Stack) (N : ℕ) :=
  dynamics^[N] (World.mk (dir b * d) (fun j => (z j,u j)) v)

theorem input_at (b : Fin 2) (d : ℕ) (z u : Tape) (v : Stack) (N j : ℕ) :
    (trial b d z u v N).incoming j = (z (N+j),u (N+j)) := by
  induction N generalizing j with
  | zero => simp [trial]
  | succ N ih =>
    have e : trial b d z u v (N+1) = forward (trial b d z u v N) :=
      Function.iterate_succ_apply' _ _ _
    rw [e]
    simp [forward,pop,ih,Nat.add_assoc,Nat.add_comm 1]

theorem before (b : Fin 2) (d : ℕ) (z u : Tape) (v : Stack) (N : ℕ)
    (safe : ∀ j < N, count z j < d) :
    (trial b d z u v N).value = dir b * (d - (count z N : ℝ)) := by
  induction N with
  | zero => simp [trial,count]
  | succ N ih =>
    have e : trial b d z u v (N+1) = forward (trial b d z u v N) :=
      Function.iterate_succ_apply' _ _ _
    have h : (count z N : ℝ) < d := by exact_mod_cast safe N (by omega)
    rw [e,step]
    simp only [forward,input_at,Nat.add_zero,ih (fun j hj => safe j (by omega))]
    have p := sub_pos.mpr h
    generalize z N = r
    fin_cases b <;> fin_cases r <;> simp [dir,gate,p,p.ne',h.not_gt,(sub_neg.mpr h).ne] <;> ring

theorem below (z : Tape) (d j : ℕ) (miss : ∀ i ≤ j, count z i ≠ d) :
    count z j < d := by
  induction j with
  | zero =>
    have e := miss 0 le_rfl
    simp [count] at e ⊢
    omega
  | succ j ih =>
    have l := ih (fun i hi => miss i (by omega))
    have e := miss (j+1) le_rfl
    rw [step] at e ⊢
    split at e <;> split <;> omega

theorem tie_iff (b : Fin 2) (d : ℕ) (z u : Tape) (v : Stack) :
    (∃ N, (trial b d z u v N).value = 0) ↔ Hit d z := by
  constructor
  · rintro ⟨N,h⟩
    by_contra miss
    have l (j : ℕ) := below z d j (fun i _ e => miss ⟨i,e⟩)
    rw [before b d z u v N (fun j _ => l j)] at h
    have p : (count z N : ℝ) < d := by exact_mod_cast l N
    exact (mul_ne_zero (show dir b ≠ 0 by unfold dir; split <;> norm_num) (sub_pos.mpr p).ne') h
  · intro hit
    unfold Hit at hit
    refine ⟨Nat.find hit,?_⟩
    rw [before b d z u v _ (fun j hj => below z d j
      (fun i hi => Nat.find_min hit (hi.trans_lt hj))),Nat.find_spec hit]
    simp

theorem tie_probability (cold : q < 1) (b : Fin 2) (d : ℕ) (u : Tape) (v : Stack) :
    stream hq {z | ∃ N, (trial b d z u v N).value = 0} = ENNReal.ofReal (q^d) := by
  simp_rw [tie_iff]
  exact risk hq cold d

theorem departure (b : Fin 2) (d : ℕ) (z u : Tape) (v : Stack) {N : ℕ}
    (h : First d N z) :
    (trial b d z u v N).value = 0 ∧ (trial b d z u v (N+1)).value = dir (u N) := by
  have zero : (trial b d z u v N).value = 0 := by
    rw [before b d z u v N (fun j hj => below z d j
      (fun i hi => h.2 i (hi.trans_lt hj))),h.1]
    simp
  have e : trial b d z u v (N+1) = forward (trial b d z u v N) :=
    Function.iterate_succ_apply' _ _ _
  exact ⟨zero,by rw [e]; simp [forward,zero,input_at,gate]⟩

def switchAt (b : Fin 2) (d N : ℕ) :=
  passage 0 d N ×ˢ {u : Tape | u N ≠ b}

theorem fair_coin (b : Fin 2) (N : ℕ) :
    stream one_pos {u : Tape | u N ≠ b} = 1/2 := by
  have eq : {u : Tape | u N ≠ b} =
      Set.pi (↑({N} : Finset ℕ) : Set ℕ) (fun _ => {1+b}) := by
    ext u
    simp [Set.pi]
    generalize u N = j
    fin_cases j <;> fin_cases b <;> decide
  let := sample_prob (show (0:ℝ) < 1 from one_pos)
  rw [eq,stream,Measure.infinitePi_pi _ (by intro i _; exact measurableSet_singleton _)]
  fin_cases b <;> simp [atom,Bank.bit,sectorLaw,partition,weight]

theorem switch_probability (cold : q < 1) (b : Fin 2) (d : ℕ) :
    ((stream hq).prod (stream one_pos)) (⋃ N, switchAt b d N) =
      ENNReal.ofReal (q^d) * (1/2) := by
  let := probability hq
  let := probability (show (0:ℝ) < 1 from one_pos)
  rw [measure_iUnion]
  · simp only [switchAt,Measure.prod_prod,fair_coin]
    rw [ENNReal.tsum_mul_right,← total]
    have e : compareBit 0 = id := by funext z j; simp [compareBit]
    rw [e]
    simp only [id_eq,risk hq cold]
  · intro j k ne
    apply Set.disjoint_left.mpr
    intro z hj hk
    rcases lt_or_gt_of_ne ne with l|l
    · exact hk.1.2 j l hj.1.1
    · exact hj.1.2 k l hk.1.1
  · intro N
    unfold switchAt
    rw [partition_cells]
    have m : Measurable (fun u : Tape => u N) := measurable_pi_apply N
    exact (MeasurableSet.iUnion (measurable_cell 0 d N)).prod
      (m (measurableSet_singleton b)).compl

include hq in
/-- At d thermal steps of the controller quadrature, the same risk
determines the contrast that modulates the collective acceleration. -/
theorem contrast (d : ℕ) {a : ℝ} (ha : 0 < a) :
    PhaseGate.memory a (d * tick q (2*a)) = (1 - q^d)/(1 + q^d) := by
  have e : 2*a*(d * tick q (2*a)) = -(d * Real.log q)/2 := by
    unfold tick
    field_simp
  rw [PhaseGate.memory,Real.tanh_eq,e]
  let x := -(d * Real.log q)/2
  have k : Real.exp (-x) = Real.exp x * q^d := by
    rw [show q^d = Real.exp (d * Real.log q) by rw [Real.exp_nat_mul,Real.exp_log hq],
      ← Real.exp_add]
    congr 1
    unfold x
    ring
  change (Real.exp x - Real.exp (-x))/(Real.exp x + Real.exp (-x)) = _
  rw [k]
  have := Real.exp_pos x
  field_simp

theorem thermal_scale {n : ℕ} (D : ArrayData 4 n) (i : Fin n) (d : ℕ) :
    -D.temperature * Real.log (D.base i ^ d) = d * (D.ħ * D.ω i) := by
  rw [Real.log_pow]
  unfold ArrayData.temperature ArrayData.base Unification.Unruh.rindlerBase
  rw [Real.log_exp]
  have := D.kp
  field_simp

/-- The gate is launched from the sign on leaving the first tie.
This compares two initializations, without resetting a running history. -/
theorem launch (b : Fin 2) (d N : ℕ) (z u : Tape) (v : Stack) (a : ℝ)
    (event : (z,u) ∈ switchAt b d N) :
    (trial b d z u v N).value = 0 ∧
    PhaseGate.path ((trial b d z u v (N+1)).value * a) =
      Conformal.Affine.reverse (PhaseGate.path (dir b * a)) := by
  have h : First d N z := by
    have e : compareBit 0 z = z := by funext j; simp [compareBit]
    exact e ▸ (show First d N (compareBit 0 z) from event.1)
  have ne : u N ≠ b := event.2
  obtain ⟨zero,stepEq⟩ := departure b d z u v h
  refine ⟨zero,?_⟩
  rw [stepEq,PhaseGate.reverse_path]
  have flip : dir (u N) = -dir b := by
    generalize u N = j at *
    fin_cases j <;> fin_cases b <;> simp_all [dir]
  rw [flip,neg_mul]

#print axioms ReturnRisk.step
#print axioms ReturnRisk.crosses
#print axioms ReturnRisk.distance
#print axioms ReturnRisk.transport
#print axioms ReturnRisk.local_test
#print axioms ReturnRisk.measurable_cell
#print axioms ReturnRisk.partition_cells
#print axioms ReturnRisk.mass
#print axioms ReturnRisk.passage_ratio
#print axioms ReturnRisk.total
#print axioms ReturnRisk.eventual_hit
#print axioms ReturnRisk.risk
#print axioms ReturnRisk.input_at
#print axioms ReturnRisk.before
#print axioms ReturnRisk.below
#print axioms ReturnRisk.tie_iff
#print axioms ReturnRisk.tie_probability
#print axioms ReturnRisk.departure
#print axioms ReturnRisk.fair_coin
#print axioms ReturnRisk.switch_probability
#print axioms ReturnRisk.contrast
#print axioms ReturnRisk.thermal_scale
#print axioms ReturnRisk.launch

end ReturnRisk

namespace HorizonTest

open HorizonPencil PhaseOrbit PhaseGate Filter Topology Matrix

variable {n : ℕ} (D : ArrayData 4 n) {r g η c : ℝ} (f : Profile)
  {θ : ℝ → ℝ} {y : Fin n → ℝ → ℝ} {k : Vec 4}

/-- A chart location chosen by half contrast. The auxiliary ratio 1/3
locates the test and imposes no frequency condition on the array. -/
def sampleTime (r : ℝ) := Evidence.tick (1/3) (2*r)

theorem half (hr : 0 < r) :
    0 < sampleTime r ∧ memory r (sampleTime r) = 1/2 := by
  refine ⟨Evidence.tick_pos (by norm_num) (by norm_num) (by positivity),?_⟩
  have e := ReturnRisk.contrast (show (0:ℝ) < 1/3 by norm_num) 1 hr
  norm_num [sampleTime] at e ⊢
  linarith

theorem ratio (ev : Coupled D r g θ f y) (freq : r^2 = g * D.temperature * strength D)
    (init : f.1 0 = 0) (rest : ∀ i, y i 0 = 0) (hr : 0 < r)
    (x : Vec 4) (hx : x 0 = sampleTime r) :
    f.d1.1 (x 0)^2 - f.d1.d1.1 (x 0) = -(23/16) * r^2 := by
  rw [PhaseGate.unique D r g θ f ev freq init rest,curvature,hx,(half hr).2,PhaseGate.gain]
  ring

/-- At the same point the thermal entropy coefficient is positive
and the geometric target is negative with a fixed relative magnitude. -/
theorem mismatch (ev : Coupled D r g θ f y) (freq : r^2 = g * D.temperature * strength D)
    (init : f.1 0 = 0) (rest : ∀ i, y i 0 = 0) (hr : 0 < r)
    (h : Temporal D) (he : 0 < η) (hc : 0 < c) (cal : r = rate D η c)
    (x : Vec 4) (hx : x 0 = sampleTime r) (hk : IsNull k) :
    let S := signal D f x * k 0 ^ 2
    0 < S ∧ Tendsto (D.entropySignal (probe f x k)) (𝓝[≠] 0) (𝓝 S) ∧
      η * area c f x k = -(23/16) * S := by
  have sqr := square D he hc
  rw [← cal] at sqr
  have a := D.entropy_limit (probe f x k)
  rw [Conformal.response D h] at a
  refine ⟨?_,a,?_⟩
  · have := sq_pos_of_ne_zero (HorizonPencil.null_time_ne_zero hk)
    rw [signal,← sqr]
    positivity
  · rw [focus c f x k hk,ratio D f ev freq init rest hr x hx,signal,← sqr]
    ring

variable {A : Type*} (F : SpacetimeHorizonField (Vec 4) 4)
  (loss : ∀ x, LostRegistrars (F.horizon x) A)

/-- Only the Ricci contraction along one null direction is identified.
The stress tensor and cosmological constant remain unrestricted. -/
def SameRay (k : Vec 4) : Prop :=
  ∀ x : Vec 4, 0 ≤ x 0 → k ⬝ᵥ (F.R x *ᵥ k) = k ⬝ᵥ (Rhat f x *ᵥ k)

theorem same_area (share : SameRay f F k) (hk : IsNull k) (x : Vec 4) (hx : 0 ≤ x 0) :
    (F.horizon x).deltaA k = area F.c f x k := by
  rw [(F.horizon x).raychaudhuri_area k hk,F.horizon_c,F.horizon_R,share x hx,
    null_Rhat f x hk,focus F.c f x k hk]
  norm_num

def Field (η : ℝ) : Prop :=
  ∃ Λ : ℝ, ∀ x : Vec 4,
    F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix 4 +
      Λ • minkowskiMatrix 4 = couplingConstant F.ħ η • F.T x

include loss in
theorem heat_nonneg (x : Vec 4) (hk : IsNull k) :
    0 ≤ (F.horizon x).deltaQ k := by
  have p := horizon_TU_pos (F.horizon x)
  exact (mul_nonneg p.le (mul_nonneg (Real.log_pos one_lt_two).le
    ((loss x).bits_nonneg k))).trans ((loss x).heat_ge k hk)

include loss in
/-- Removing quantum tightness or allowing irreversible emitters does
not remove the sign conflict. The lower bound on exported heat suffices. -/
theorem excluded (share : SameRay f F k) (hk : IsNull k)
    (negative : ∃ x : Vec 4, 0 ≤ x 0 ∧ area F.c f x k < 0) (he : 0 < η) :
    ¬ Field F η := by
  intro field
  obtain ⟨x,hx,neg⟩ := negative
  have law := (clausius_iff_einstein (by decide : 3 ≤ 4)
    (fieldWithEta F η he)).mpr field x k hk
  change (F.horizon x).deltaQ k = (F.horizon x).TU * η * (F.horizon x).deltaA k at law
  rw [same_area f F share hk x hx] at law
  have p := horizon_TU_pos (F.horizon x)
  exact (heat_nonneg F loss x hk).not_gt (law.trans_lt
    (mul_neg_of_pos_of_neg (mul_pos p he) neg))

variable (cross : ∀ x, CrossSection (F.horizon x))
  (cuts : ∀ x, HorizonCut (loss x) (cross x))
  (Q : ∀ x, QuantumHorizonStretch (cuts x)) {σ : ℝ}

/-- The two routes give a joint obstruction for the same future ray.
This concerns a field sourced exclusively by the given lost registrars. -/
theorem incompatible (ev : Coupled D r g θ f y)
    (freq : r^2 = g * D.temperature * strength D)
    (init : f.1 0 = 0) (rest : ∀ i, y i 0 = 0) (hr : 0 < r)
    (share : SameRay f F k) (hk : IsNull k)
    (pos : 0 < σ) (common : ∀ x, (cross x).σ = σ)
    (rev : ∀ x, (loss x).Reversible)
    (tight : ∀ x k, IsNull k → accounted (cuts x) k = produced (Q x) k) :
    ¬ Field F (σ * Real.log 2) ∧
    ¬ (∀ x k, IsNull k → produced (Q x) k = σ * Real.log 2 * (F.horizon x).deltaA k) := by
  have neg := (PhaseGate.orientation D r g θ f ev freq init rest hr F.c_pos hk).2.2
  have no := excluded f F loss share hk neg (densityEta_pos pos)
  exact ⟨no,fun law => no ((einstein_iff_orbit (by decide) F loss cross pos common
    rev cuts Q tight).mpr law)⟩

/-- Each stream has its own nonnegative count and its own flux.
Neither individual flux is identified with the net horizon flux. -/
structure Stream (A : Type*) where
  geom : HorizonGeometry 4
  ledger : LostRegistrars geom A
  sectionData : CrossSection geom
  cut : HorizonCut ledger sectionData
  quantum : QuantumHorizonStretch cut
  reversible : ledger.Reversible
  tight : ∀ k, IsNull k → accounted cut k = produced quantum k

variable {B : Type*}

theorem flux (s : Stream A) (hk : IsNull k) :
    s.geom.deltaQ k = s.geom.TU * produced s.quantum k := by
  rw [tight_bits s.quantum hk (s.tight k hk)]
  exact s.ledger.heat_law s.reversible k hk

theorem positive_count (s : Stream A) (hk : IsNull k) :
    0 ≤ produced s.quantum k := by
  rw [tight_bits s.quantum hk (s.tight k hk)]
  exact mul_nonneg (Real.log_pos one_lt_two).le (s.ledger.bits_nonneg k)

variable (outward : Vec 4 → Stream A) (inward : Vec 4 → Stream B)

/-- A proposed signed flux identification at a common local temperature.
This is an additional physical hypothesis. -/
structure Exchange : Prop where
  out_temp : ∀ x, (outward x).geom.TU = (F.horizon x).TU
  in_temp : ∀ x, (inward x).geom.TU = (F.horizon x).TU
  net : ∀ x k, IsNull k → (F.horizon x).deltaQ k =
    (outward x).geom.deltaQ k - (inward x).geom.deltaQ k

theorem signed_iff (ex : Exchange F outward inward) (he : 0 < η) :
    Field F η ↔ ∀ x k, IsNull k →
      produced (outward x).quantum k - produced (inward x).quantum k =
        η * (F.horizon x).deltaA k := by
  have bridge := clausius_iff_einstein (by decide : 3 ≤ 4) (fieldWithEta F η he)
  change (∀ x k, IsNull k → (F.horizon x).deltaQ k =
    (F.horizon x).TU * η * (F.horizon x).deltaA k) ↔ Field F η at bridge
  rw [← bridge]
  refine forall_congr' fun x => forall_congr' fun v => forall_congr' fun hv => ?_
  rw [ex.net x v hv,flux (outward x) hv,flux (inward x) hv,ex.out_temp,ex.in_temp,
    ← mul_sub,mul_assoc,mul_right_inj' (horizon_TU_pos _).ne']

/-- At half contrast the inward entropy must exceed the outward
entropy by exactly 23/16 of the positive thermal response. -/
theorem required_inflow (ev : Coupled D r g θ f y)
    (freq : r^2 = g * D.temperature * strength D)
    (init : f.1 0 = 0) (rest : ∀ i, y i 0 = 0) (hr : 0 < r)
    (h : Temporal D) (he : 0 < η) (cal : r = rate D η F.c)
    (share : SameRay f F k) (hk : IsNull k)
    (ex : Exchange F outward inward) (field : Field F η)
    (x : Vec 4) (hx : x 0 = sampleTime r) :
    let S := signal D f x * k 0 ^ 2
    0 < S ∧ Tendsto (D.entropySignal (probe f x k)) (𝓝[≠] 0) (𝓝 S) ∧
    produced (inward x).quantum k = produced (outward x).quantum k + 23/16 * S ∧
    23/16 * S ≤ produced (inward x).quantum k := by
  intro S
  obtain ⟨pos,lim,e⟩ := mismatch D f ev freq init rest hr h he F.c_pos cal x hx hk
  have a := (signed_iff F outward inward ex he).mp field x k hk
  rw [same_area f F share hk x (hx.symm ▸ (half hr).1.le),e] at a
  refine ⟨pos,lim,?_,?_⟩ <;> unfold S <;> linarith [positive_count (outward x) hk]

/-- A fixed direction of net transfer cannot cover the transition and
the late regime on the same ray. The comparison uses the same streams. -/
theorem reversal (ev : Coupled D r g θ f y)
    (freq : r^2 = g * D.temperature * strength D)
    (init : f.1 0 = 0) (rest : ∀ i, y i 0 = 0) (hr : 0 < r)
    (he : 0 < η) (share : SameRay f F k) (hk : IsNull k)
    (ex : Exchange F outward inward) (field : Field F η) :
    (∀ x : Vec 4, x 0 = sampleTime r →
      produced (outward x).quantum k < produced (inward x).quantum k) ∧
    ∃ T : ℝ, sampleTime r < T ∧ ∀ x : Vec 4, T ≤ x 0 →
      produced (inward x).quantum k < produced (outward x).quantum k := by
  have law (x : Vec 4) := (signed_iff F outward inward ex he).mp field x k hk
  have link (x : Vec 4) (hx : 0 ≤ x 0) :
      produced (outward x).quantum k - produced (inward x).quantum k =
      η * (F.c * (2 * Real.exp (-2*f.1 (x 0)) *
        (f.d1.1 (x 0)^2 - f.d1.d1.1 (x 0)) * k 0 ^ 2)) := by
    rw [law x,same_area f F share hk x hx,focus F.c f x k hk]
  have pk := sq_pos_of_ne_zero (HorizonPencil.null_time_ne_zero hk)
  have hc := F.c_pos
  constructor
  · intro x hx
    apply sub_neg.mp
    rw [link x (hx.symm ▸ (half hr).1.le),ratio D f ev freq init rest hr x hx]
    exact mul_neg_of_pos_of_neg he (mul_neg_of_pos_of_neg hc
      (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity)
        (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hr))) pk))
  · have late : Tendsto (fun t => f.d1.1 t ^ 2 - f.d1.d1.1 t) atTop (𝓝 (r^2)) := by
      rw [PhaseGate.unique D r g θ f ev freq init rest]
      exact settles r hr
    obtain ⟨T,ht⟩ := eventually_atTop.1 ((eventually_gt_atTop (sampleTime r)).and
      (late.eventually (lt_mem_nhds (sq_pos_of_pos hr))))
    refine ⟨T,(ht T le_rfl).1,?_⟩
    intro x hx
    apply sub_pos.mp
    rw [link x ((half hr).1.trans (ht _ hx).1).le]
    have p : 0 < f.d1.1 (x 0)^2 - f.d1.d1.1 (x 0) := (ht _ hx).2
    positivity

#print axioms HorizonTest.half
#print axioms HorizonTest.ratio
#print axioms HorizonTest.mismatch
#print axioms HorizonTest.same_area
#print axioms HorizonTest.heat_nonneg
#print axioms HorizonTest.excluded
#print axioms HorizonTest.incompatible
#print axioms HorizonTest.flux
#print axioms HorizonTest.positive_count
#print axioms HorizonTest.signed_iff
#print axioms HorizonTest.required_inflow
#print axioms HorizonTest.reversal

end HorizonTest

namespace QuadratureStreams

open HorizonPencil PhaseOrbit PhaseGate HorizonTest Matrix Filter Topology

/-- Two positive response weights. Their difference realizes the signed
gain, while their common background is a modelling choice. -/
def weight (outward : Bool) (m : ℝ) :=
  if outward then m^4 + (1-m)^2 * (1-m^2) else (1+m)^2 * (1-m^2)

theorem difference (m : ℝ) :
    weight true m - weight false m = PhaseGate.gain m := by
  simp [weight,PhaseGate.gain]
  ring

theorem positive (b : Bool) (r t : ℝ) : 0 < weight b (memory r t) := by
  have p := sub_pos.mpr (Real.tanh_sq_lt_one (2*r*t))
  have a := sub_pos.mpr (Real.tanh_lt_one (2*r*t))
  have c : 0 < 1 + Real.tanh (2*r*t) := by linarith [Real.neg_one_lt_tanh (2*r*t)]
  cases b <;> simp only [weight,memory,Bool.false_eq_true,↓reduceIte] <;> positivity

def streamOf (W : WitnessData) : HorizonTest.Stream Unit where
  geom := W.horizon 4
  ledger := W.lost 4
  sectionData := W.crossSection 4
  cut := W.cut
  quantum := W.quantumStretch
  reversible := W.lost_reversible
  tight _ hk := (PhaseOrbit.witness W hk).2.1

variable {n : ℕ} (D : ArrayData 4 n) (r : ℝ) (f : Profile)
  {η c : ℝ} (he : 0 < η) (hc : 0 < c) (active : 0 < strength D)

/-- Each local append witness uses the same mode temperature and density
of bits per area. Only its dust density varies between the two streams. -/
def data (b : Bool) (x : Vec 4) : WitnessData where
  ρ := D.temperature * (signal D f x * weight b (memory r (x 0))) / (D.κ*c)
  σ := η / Real.log 2
  ħ := D.ħ
  κ := D.κ
  c := c
  A₀ := 0
  ρ_pos := by
    have := Collective.temperature_pos D
    have := positive b r (x 0)
    have := D.kp
    have := active
    have := hc
    unfold signal
    positivity
  σ_pos := div_pos he (Real.log_pos one_lt_two)
  ħ_pos := D.hp
  κ_pos := D.kp
  c_pos := hc
  A₀_nonneg := le_rfl

def channel (b : Bool) (x : Vec 4) := streamOf (data D r f he hc active b x)

variable (x : Vec 4) {k : Vec 4}

theorem temperature (b : Bool) :
    (channel D r f he hc active b x).geom.TU = D.temperature := rfl

theorem append_heat (b : Bool) (hk : IsNull k) :
    (channel D r f he hc active b x).cut.heat k = 0 :=
  (PhaseOrbit.witness (data D r f he hc active b x) hk).1

theorem response (b : Bool) (hk : IsNull k) :
    produced (channel D r f he hc active b x).quantum k =
      weight b (memory r (x 0)) * (signal D f x * k 0 ^ 2) := by
  let W := data D r f he hc active b x
  have e := HorizonTest.flux (streamOf W) hk
  change (W.horizon 4).deltaQ k = D.temperature * _ at e
  rw [(W.horizon 4).heat_flux k hk] at e
  change D.κ * c * (k ⬝ᵥ (dustT W.ρ *ᵥ k)) = _ at e
  rw [dust_quad] at e
  have t := Collective.temperature_pos D
  have p := D.kp
  apply mul_left_cancel₀ t.ne'
  change D.temperature * produced (streamOf W).quantum k = _
  rw [← e]
  simp only [W,data]
  field_simp

theorem net (hk : IsNull k) :
    produced (channel D r f he hc active true x).quantum k -
    produced (channel D r f he hc active false x).quantum k =
    PhaseGate.gain (memory r (x 0)) * (signal D f x * k 0^2) := by
  rw [response D r f he hc active x true hk,response D r f he hc active x false hk,
    ← sub_mul,difference]

variable {g : ℝ} {y : Fin n → ℝ → ℝ} {θ : ℝ → ℝ}

theorem area_law (ev : Coupled D r g θ f y)
    (freq : r^2 = g * D.temperature * strength D) (cal : r = rate D η c)
    (init : f.1 0 = 0) (rest : ∀ i, y i 0 = 0) (hk : IsNull k) :
    produced (channel D r f he hc active true x).quantum k -
    produced (channel D r f he hc active false x).quantum k =
    η * area c f x k := by
  have sqr := square D he hc
  rw [← cal] at sqr
  rw [net D r f he hc active x hk,PhaseGate.unique D r g θ f ev freq init rest,
    focus c _ x k hk,curvature,signal,← sqr]
  ring

theorem heat_law (ev : Coupled D r g θ f y)
    (freq : r^2 = g * D.temperature * strength D) (cal : r = rate D η c)
    (init : f.1 0 = 0) (rest : ∀ i, y i 0 = 0) (hk : IsNull k) :
    (channel D r f he hc active true x).geom.deltaQ k -
    (channel D r f he hc active false x).geom.deltaQ k =
    D.temperature * (η * area c f x k) := by
  rw [HorizonTest.flux _ hk,HorizonTest.flux _ hk,temperature,temperature,← mul_sub,
    area_law D r f he hc active x ev freq cal init rest hk]

/-- Both target entropies are small-pulse limits on the same thermal
array. The two probe amplitudes use only the current phase and drive. -/
def test (θ : ℝ → ℝ) (b : Bool) (k : Vec 4) :=
  Real.sqrt (weight b (contrastAt θ (x 0))) • probe f x k

theorem measured (clk : Quadrature.Clock θ (2*r)) (h : Temporal D)
    (b : Bool) (hk : IsNull k) :
    Tendsto (D.entropySignal (test f x θ b k)) (𝓝[≠] 0)
      (𝓝 (produced (channel D r f he hc active b x).quantum k)) := by
  have a := D.entropy_limit (test f x θ b k)
  rw [test,readout r θ clk,mulVec_smul,dotProduct_smul,smul_dotProduct,
    smul_eq_mul,smul_eq_mul,Conformal.response D h] at a
  rw [response D r f he hc active x b hk,test,readout r θ clk]
  convert a using 2
  rw [← mul_assoc (Real.sqrt _),Real.mul_self_sqrt (positive b r _).le]

include he hc active in
theorem signed_limit (ev : Coupled D r g θ f y)
    (freq : r^2 = g * D.temperature * strength D) (cal : r = rate D η c)
    (init : f.1 0 = 0) (rest : ∀ i, y i 0 = 0) (h : Temporal D) (hk : IsNull k) :
    Tendsto (fun u => D.entropySignal (test f x θ true k) u -
      D.entropySignal (test f x θ false k) u) (𝓝[≠] 0) (𝓝 (η * area c f x k)) := by
  rw [← area_law D r f he hc active x ev freq cal init rest hk]
  exact (measured D r f he hc active x ev.1 h true hk).sub
    (measured D r f he hc active x ev.1 h false hk)

theorem measured_flux (clk : Quadrature.Clock θ (2*r)) (h : Temporal D)
    (b : Bool) (hk : IsNull k) :
    Tendsto (D.energySignal (test f x θ b k)) (𝓝[≠] 0)
      (𝓝 ((channel D r f he hc active b x).geom.deltaQ k)) := by
  have a := D.energy_limit (test f x θ b k)
  have e := tendsto_nhds_unique (D.entropy_limit (test f x θ b k))
    (measured D r f he hc active x clk h b hk)
  rw [D.first_law,e] at a
  rw [HorizonTest.flux _ hk,temperature]
  exact a

variable (F : SpacetimeHorizonField (Vec 4) 4)

/-- The empirical flux identification can be tested using differences
of energy signals, without a prior assumption about the net entropy. -/
def ReadsFlux (θ : ℝ → ℝ) :=
  ∀ x k, IsNull k →
    Tendsto (fun u => D.energySignal (test f x θ true k) u -
      D.energySignal (test f x θ false k) u) (𝓝[≠] 0) (𝓝 ((F.horizon x).deltaQ k))

theorem exchange_iff (clk : Quadrature.Clock θ (2*r)) (h : Temporal D)
    (temp : ∀ x, (F.horizon x).TU = D.temperature) :
    Exchange F (channel D r f he hc active true) (channel D r f he hc active false) ↔
      ReadsFlux D f F θ := by
  have law (x k : Vec 4) (hk : IsNull k) :=
    (measured_flux D r f he hc active x clk h true hk).sub
      (measured_flux D r f he hc active x clk h false hk)
  constructor
  · intro ex z v hv
    rw [ex.net z v hv]
    exact law z v hv
  · intro reading
    exact ⟨fun z => (temp z).symm,fun z => (temp z).symm,
      fun z v hv => tendsto_nhds_unique (reading z v hv) (law z v hv)⟩

include he active in
/-- The area side is supplied by the controller and the conformal
curvature. The remaining test on the field is a measured energy flux. -/
theorem field_iff (ev : Coupled D r g θ f y)
    (freq : r^2 = g * D.temperature * strength D) (cal : r = rate D η F.c)
    (init : f.1 0 = 0) (rest : ∀ i, y i 0 = 0) (h : Temporal D)
    (temp : ∀ z, (F.horizon z).TU = D.temperature)
    (ricci : ∀ z, F.R z = Rhat f z) :
    HorizonTest.Field F η ↔ ReadsFlux D f F θ := by
  have pos := F.c_pos
  have eq (z v : Vec 4) (hv : IsNull v) :
      (F.horizon z).deltaA v = area F.c f z v := by
    rw [(F.horizon z).raychaudhuri_area v hv,F.horizon_c,F.horizon_R,ricci,
      null_Rhat f z hv,focus F.c f z v hv]
    norm_num
  rw [← exchange_iff D r f he pos active F ev.1 h temp]
  constructor
  · intro field
    have e := (clausius_iff_einstein (by decide : 3 ≤ 4) (fieldWithEta F η he)).mpr field
    refine ⟨fun z => (temp z).symm,fun z => (temp z).symm,?_⟩
    intro z v hv
    have a := e z v hv
    change (F.horizon z).deltaQ v = (F.horizon z).TU * η * (F.horizon z).deltaA v at a
    rw [a,temp,eq z v hv,heat_law D r f he pos active z ev freq cal init rest hv,mul_assoc]
  · intro ex
    apply (signed_iff F _ _ ex he).mpr
    intro z v hv
    rw [eq z v hv]
    exact area_law D r f he pos active z ev freq cal init rest hv

open TwoBranches

/-- A concrete local stress including the controller contribution. -/
def stressAt (η c g : ℝ) (θ : ℝ → ℝ) (p : ℝ → ℝ) (x : Vec 4) :=
  fluid f D c p x + (couplingConstant D.ħ η)⁻¹ •
    Driven.correction D f (PhaseGate.input D g θ f) (rate D η c) x

theorem stress_flux (ev : Coupled D r g θ f y)
    (freq : r^2 = g * D.temperature * strength D) (cal : r = rate D η c)
    (init : f.1 0 = 0) (rest : ∀ i, y i 0 = 0)
    (p : ℝ → ℝ) (z : ℝ) (pressure : ∀ t, p t = z - fluidEnthalpy f D c t / 2)
    (hk : IsNull k) :
    (channel D r f he hc active true x).geom.deltaQ k -
    (channel D r f he hc active false x).geom.deltaQ k =
    (D.κ*c) * (k ⬝ᵥ (stressAt D f η c g θ p x *ᵥ k)) := by
  rw [heat_law D r f he hc active x ev freq cal init rest hk]
  have hp := D.hp
  have pos : 0 < couplingConstant D.ħ η := by unfold couplingConstant; positivity
  have e : einsteinL f (couplingConstant D.ħ η * z) x =
      couplingConstant D.ħ η • stressAt D f η c g θ p x := by
    rw [stressAt,smul_add,smul_smul,mul_inv_cancel₀ pos.ne',one_smul]
    exact Driven.field D f y _ ev.2 (cal ▸ freq) he hc p z pressure x
  have a : area c f x k = c * (k ⬝ᵥ (einsteinL f (couplingConstant D.ħ η * z) x *ᵥ k)) := by
    rw [area,ConformallyFlat.deltaA_from_congruence _ _ _ _ hk]
    change c * (k ⬝ᵥ (Rhat f x *ᵥ k)) = _
    simp only [einsteinL,add_mulVec,sub_mulVec,smul_mulVec,dotProduct_add,
      dotProduct_sub,dotProduct_smul,smul_eq_mul]
    have zero := hk.1
    unfold minkowskiForm at zero
    rw [zero]
    ring
  rw [a,e,smul_mulVec,dotProduct_smul,smul_eq_mul,ArrayData.temperature,couplingConstant]
  field_simp

include he hc active in
theorem observed_stress (ev : Coupled D r g θ f y)
    (freq : r^2 = g * D.temperature * strength D) (cal : r = rate D η c)
    (init : f.1 0 = 0) (rest : ∀ i, y i 0 = 0) (h : Temporal D)
    (p : ℝ → ℝ) (z : ℝ) (pressure : ∀ t, p t = z - fluidEnthalpy f D c t / 2)
    (hk : IsNull k) :
    Tendsto (fun u => D.energySignal (test f x θ true k) u -
      D.energySignal (test f x θ false k) u) (𝓝[≠] 0)
      (𝓝 ((D.κ*c) * (k ⬝ᵥ (stressAt D f η c g θ p x *ᵥ k)))) := by
  rw [← stress_flux D r f he hc active x ev freq cal init rest p z pressure hk]
  exact (measured_flux D r f he hc active x ev.1 h true hk).sub
    (measured_flux D r f he hc active x ev.1 h false hk)

/-- Both quantum streams have positive entropy at half contrast.
The inward excess follows without assuming a field or net flux. -/
theorem crossing (hr : 0 < r) (hx : x 0 = sampleTime r) (hk : IsNull k) :
    let S := signal D f x * k 0 ^ 2
    0 < S ∧
    produced (channel D r f he hc active true x).quantum k = S/4 ∧
    produced (channel D r f he hc active false x).quantum k = 27*S/16 := by
  intro S
  have pos := sq_pos_of_ne_zero (HorizonPencil.null_time_ne_zero hk)
  refine ⟨by unfold S signal; positivity,?_,?_⟩ <;>
    rw [response D r f he hc active x _ hk,hx,(half hr).2] <;>
    simp [weight,S] <;> ring

theorem late_outward (hr : 0 < r) (hk : IsNull k) :
    ∃ T : ℝ, sampleTime r < T ∧ ∀ z : Vec 4, T ≤ z 0 →
      produced (channel D r f he hc active false z).quantum k <
      produced (channel D r f he hc active true z).quantum k := by
  have m := saturates r hr
  have lim : Tendsto (fun t => PhaseGate.gain (memory r t)) atTop (𝓝 1) := by
    simpa [PhaseGate.gain] using! (m.pow 4).sub ((m.const_mul 4).mul ((m.pow 2).const_sub 1))
  obtain ⟨T,ht⟩ := eventually_atTop.1 ((eventually_gt_atTop (sampleTime r)).and
    (lim.eventually (lt_mem_nhds one_pos)))
  refine ⟨T,(ht T le_rfl).1,?_⟩
  intro z hz
  apply sub_pos.mp
  rw [net D r f he hc active z hk]
  have pos := sq_pos_of_ne_zero (HorizonPencil.null_time_ne_zero hk)
  exact mul_pos (ht _ hz).2 (by unfold signal; positivity)

#print axioms QuadratureStreams.difference
#print axioms QuadratureStreams.positive
#print axioms QuadratureStreams.temperature
#print axioms QuadratureStreams.append_heat
#print axioms QuadratureStreams.response
#print axioms QuadratureStreams.net
#print axioms QuadratureStreams.area_law
#print axioms QuadratureStreams.heat_law
#print axioms QuadratureStreams.measured
#print axioms QuadratureStreams.signed_limit
#print axioms QuadratureStreams.measured_flux
#print axioms QuadratureStreams.exchange_iff
#print axioms QuadratureStreams.field_iff
#print axioms QuadratureStreams.stress_flux
#print axioms QuadratureStreams.observed_stress
#print axioms QuadratureStreams.crossing
#print axioms QuadratureStreams.late_outward

end QuadratureStreams

end
end Unification.RegistrationCore.ThermalDigits.Conformal
