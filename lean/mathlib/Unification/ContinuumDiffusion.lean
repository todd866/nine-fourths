import Mathlib.Analysis.Normed.Group.Tannery
import Unification.ContinuumShear
import Unification.ExchangeDiffusion

/-!
# One continuum shear trace has a viscous limit and infinite linear dimension

For positive streaming d and relaxation r the heat approximation has
rate d²/(2r). Its absolute error from a uniform preparation is at most
3(d/r)² at all forward times, and at least 3(d/r)²/40 at time 1/(2r)
when d ≤ r. The lower estimate exposes the loss of uniformity in the
spatial frequency. The proofs use the full circle of velocity labels.
-/
namespace Unification.ContinuumDiffusion
open Unification.ContinuumShear Complex MeasureTheory AddCircle Set
noncomputable section

/-- A pointwise integrating factor retains the initial term. The
imaginary part of the coefficient can be arbitrarily large. -/
theorem damped (f g : ℝ → ℂ) (z : ℂ) (C : ℝ)
    (hd : ∀ t, HasDerivAt f (g t) t) {t : ℝ} (ht : 0 ≤ t)
    (hb : ∀ s ∈ Ico 0 t, ‖g s + z*f s‖ ≤ z.re*C) :
    Real.exp (z.re*t) * ‖f t‖ ≤ ‖f 0‖ + (Real.exp (z.re*t) - 1)*C := by
  let A (s : ℝ) := Complex.exp (z*s)
  let B (s : ℝ) := Real.exp (z.re*s)
  let F (s : ℝ) := A s * f s
  let G (s : ℝ) := A s * (g s + z*f s)
  have hn (s : ℝ) : ‖A s‖ = B s := by simp [A,B,Complex.norm_exp]
  have ha (s : ℝ) : HasDerivAt A (A s * z) s := by
    have h : HasDerivAt (fun u : ℝ => (u:ℂ)) 1 s := ofRealCLM.hasFDerivAt.hasDerivAt
    simpa only [A,mul_one] using (h.const_mul z).cexp
  have hf (s : ℝ) : HasDerivAt F (G s) s := by
    convert (ha s).mul (hd s) using 1
    unfold G
    ring
  have hB (s : ℝ) : HasDerivAt (fun u => ‖f 0‖ + (B u - 1)*C)
      (B s * z.re * C) s := by
    have b : HasDerivAt B (B s*z.re) s := by
      simpa only [B,mul_one] using ((hasDerivAt_id' s).const_mul z.re).exp
    exact (((b.sub_const 1).mul_const C).const_add _)
  have h : ‖F t‖ ≤ ‖f 0‖ + (B t - 1)*C := by
    apply image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := F) (a := 0) (b := t) (f' := G) (B := fun s => ‖f 0‖ + (B s - 1)*C)
      (B' := fun s => B s * z.re * C) (fun s _ => (hf s).continuousAt.continuousWithinAt)
      (fun s _ => (hf s).hasDerivWithinAt) _ hB _ ⟨ht,le_refl _⟩
    · simp [F,A,B]
    · intro s hs
      unfold G
      rw [norm_mul,hn,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb s hs) (Real.exp_pos _).le
  rw [show F t = A t * f t from rfl,norm_mul,hn] at h
  exact h

theorem mean_bound (h : State) : ‖mean h‖ ≤ ‖h‖ := by
  change ‖∫ x, h x ∂haarAddCircle‖ ≤ ‖h‖
  simpa using norm_integral_le_of_norm_le_const (μ := (haarAddCircle : Measure Angle))
    (f := fun x => h x) (Filter.Eventually.of_forall (fun x => h.norm_coe_le_norm x))

theorem wave_bound (n : ℕ) : ‖wave n‖ ≤ 1 := by
  unfold wave
  rw [norm_smul,norm_inv,norm_ofNat]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0:ℝ) ≤ 2⁻¹)).trans
  rw [fourier_norm,fourier_norm]
  norm_num

theorem wave_real (n : ℕ) (x : Angle) : (wave n x).im = 0 := by
  simp only [wave,ContinuousMap.smul_apply,ContinuousMap.add_apply,smul_eq_mul,fourier_neg]
  rw [Complex.add_conj]
  simp

/-- The entire distribution contracts in the supremum norm. At a time
of maximum norm the transported initial value still has positive weight. -/
theorem contraction (d : ℝ) {r : ℝ} (hr : 0 ≤ r) (h : State) {t : ℝ} (ht : 0 ≤ t) :
    ‖flow d r t h‖ ≤ ‖h‖ := by
  let v := fun s => flow d r s h
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun s => (solves d r s h).continuousAt
  have hc : Continuous (fun s => ‖v s‖) := hvc.norm
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) hc.continuousOn
  apply le_trans (hm (right_mem_Icc.mpr ht))
  let E := Real.exp (r*u)
  have he : 0 < E := Real.exp_pos _
  have he1 : 1 ≤ E := Real.one_le_exp_iff.mpr (mul_nonneg hr hu.1)
  suffices hs : ‖v u‖ ≤ (‖h‖ + (E-1)*‖v u‖)/E by
    have hm' := (le_div_iff₀ he).mp hs
    change ‖v u‖ ≤ ‖h‖
    linarith
  apply (ContinuousMap.norm_le _ (div_nonneg (add_nonneg (norm_nonneg _)
    (mul_nonneg (sub_nonneg.mpr he1) (norm_nonneg _))) he.le)).mpr
  intro x
  let z : ℂ := r + I*d*wave 1 x
  have hz : z.re = r := by simp [z,mul_re,wave_real]
  let f := fun s => v s x
  let g := fun s => gen d r (v s) x
  let ev : State →L[ℝ] ℂ := ContinuousMap.evalCLM ℝ x
  have hd (s : ℝ) : HasDerivAt f (g s) s :=
    ev.hasFDerivAt.comp_hasDerivAt s (solves d r s h)
  have hb (s : ℝ) (hs : s ∈ Ico 0 u) : ‖g s + z * f s‖ ≤ z.re * ‖v u‖ := by
    have e : g s + z * f s = (r:ℂ)*mean (v s) := by
      simp only [g,f,z,action,wave_zero,ContinuousMap.add_apply,ContinuousMap.smul_apply,
        ContinuousMap.mul_apply,ContinuousMap.sub_apply,ContinuousMap.one_apply,smul_eq_mul]
      ring
    rw [e,hz,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left ((mean_bound _).trans
      (hm (show s ∈ Icc 0 t from ⟨hs.1,hs.2.le.trans hu.2⟩))) hr
  have e := damped f g z ‖v u‖ hd hu.1 hb
  have ini : ‖f 0‖ ≤ ‖h‖ := by simpa [f,v,flow,evolve_zero] using h.norm_coe_le_norm x
  rw [hz] at e
  rw [le_div_iff₀ he,mul_comm]
  exact e.trans (add_le_add ini le_rfl)

def moment (n : ℕ) : State →L[ℂ] ℂ :=
  mean.comp (ContinuousLinearMap.mul ℂ State (wave n))

theorem value (n : ℕ) (h : State) : moment n h = mean (wave n * h) := rfl

theorem zeroth (h : State) : moment 0 h = mean h := by rw [value,wave_zero,one_mul]

theorem moment_bound (n : ℕ) (h : State) : ‖moment n h‖ ≤ ‖h‖ := by
  rw [value]
  exact (mean_bound _).trans ((norm_mul_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (wave_bound n)))

theorem mass_rate (d r : ℝ) (h : State) :
    moment 0 (gen d r h) = (-I*d) * moment 1 h := by
  rw [zeroth,action,map_add,map_smul,map_smul,map_sub,map_smul,mean_wave,value]
  simp

theorem hierarchy (d r : ℝ) (n : ℕ) (h : State) :
    moment (n+1) (gen d r h) = (-I*d/2)*(moment n h + moment (n+2) h) -
      r*moment (n+1) h := by
  rw [value,action,mul_add,mul_smul_comm,mul_smul_comm,mul_sub,mul_smul_comm,wave_zero,
    mul_one,← mul_assoc,mul_comm (wave (n+1)),wave_step,smul_mul_assoc,add_mul]
  simp only [value,map_add,map_smul,map_sub,mean_wave,smul_eq_mul,
    ite_eq_right (Nat.succ_ne_zero n)]
  ring

def u (d r : ℝ) (n : ℕ) (t : ℝ) := moment n (flow d r t (wave 0))

theorem origin (d r : ℝ) (n : ℕ) : u d r n 0 = if n = 0 then 1 else 0 := by
  simp only [u,flow,evolve_zero,one_apply_eq_self,value,wave_zero,mul_one]
  exact mean_wave n

theorem unit_bound (d : ℝ) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖u d r n t‖ ≤ 1 :=
  (moment_bound _ _).trans ((contraction d hr _ ht).trans (wave_bound 0))

theorem velocity (d r t : ℝ) :
    HasDerivAt (u d r 0) ((-I*d)*u d r 1 t) t := by
  have h := ((moment 0).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (solves d r t (wave 0))
  change HasDerivAt (u d r 0) (moment 0 (gen d r (flow d r t (wave 0)))) t at h
  rw [mass_rate] at h
  exact h

theorem flux (d r t : ℝ) (n : ℕ) :
    HasDerivAt (u d r (n+1)) ((-I*d/2)*(u d r n t + u d r (n+2) t) -
      r*u d r (n+1) t) t := by
  have h := ((moment (n+1)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (solves d r t (wave 0))
  change HasDerivAt (u d r (n+1)) (moment (n+1) (gen d r (flow d r t (wave 0)))) t at h
  rw [hierarchy] at h
  exact h

variable {d r t : ℝ}

theorem forcing (hd : 0 < d) {x y : ℂ} {a : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ a) :
    ‖(-I*d/2) * (x+y)‖ ≤ d*a := by
  rw [norm_mul,norm_div,norm_mul,norm_neg,norm_I,one_mul,norm_ofNat,Complex.norm_real,
    Real.norm_of_nonneg hd.le]
  exact (mul_le_mul_of_nonneg_left ((norm_add_le x y).trans (add_le_add hx hy))
    (by positivity : 0 ≤ d/2)).trans_eq (by ring)

/-- Each extra angular harmonic contributes a further factor of d/r
to the all-time bound. -/
theorem geometric (hd : 0 < d) (hr : 0 < r) {k n : ℕ} (hkn : k ≤ n) (ht : 0 ≤ t) :
    ‖u d r n t‖ ≤ (d/r)^k := by
  induction k generalizing n t with
  | zero => simpa using unit_bound d hr.le n ht
  | succ k ih =>
    obtain _|n := n
    · omega
    let g := fun s => (-I*d/2) * (u d r n s + u d r (n+2) s) - r*u d r (n+1) s
    have ini : ‖u d r (n+1) 0 - 0‖ ≤ (d/r)^(k+1) := by
      rw [origin,ite_eq_right (Nat.succ_ne_zero n),sub_zero,norm_zero]
      positivity
    have hb (s : ℝ) (hs : 0 ≤ s) :
        ‖g s + (r:ℂ)*u d r (n+1) s‖ ≤ r*(d/r)^(k+1) := by
      unfold g
      rw [sub_add_cancel]
      exact (forcing hd (ih (show k ≤ n by omega) hs)
        (ih (show k ≤ n+2 by omega) hs)).trans_eq (by rw [pow_succ]; field_simp)
    simpa using ExchangeDiffusion.heat_comparison _ g 0 r ((d/r)^(k+1))
      (fun s => flux d r s n) ini hb ht

def rate (d r : ℝ) := d^2/(2*r)
def corrected (d r t : ℝ) := u d r 0 t - I*(d/r:ℝ)*u d r 1 t

theorem cancellation (d : ℝ) (hr : 0 < r) (t : ℝ) :
    HasDerivAt (corrected d r) (-(rate d r:ℂ) * (u d r 0 t + u d r 2 t)) t := by
  have e : -(rate d r:ℂ) * (u d r 0 t + u d r 2 t) =
      (-I*d)*u d r 1 t - I*(d/r:ℝ)*((-I*d/2)*(u d r 0 t + u d r 2 t) - r*u d r 1 t) := by
    unfold rate
    push_cast
    have hr' : (r:ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
    field_simp
    ring_nf
    rw [I_sq]
    ring
  rw [e]
  exact (velocity d r t).sub ((flux d r t 0).const_mul (I*(d/r:ℝ)))

theorem small (hd : 0 < d) (hr : 0 < r) (ht : 0 ≤ t) :
    ‖u d r 0 t - corrected d r t‖ ≤ (d/r)^2 := by
  rw [corrected,sub_sub_cancel,norm_mul,norm_mul,norm_I,one_mul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ d/r),sq]
  exact mul_le_mul_of_nonneg_left (by simpa using geometric hd hr (le_refl 1) ht) (by positivity)

def gap (d r t : ℝ) := ‖u d r 0 t - (Real.exp (-rate d r*t):ℂ)‖

/-- The error is quadratic in the ratio of streaming and collision rates,
uniformly over the entire forward time axis. -/
theorem heat_bound (hd : 0 < d) (hr : 0 < r) (ht : 0 ≤ t) :
    gap d r t ≤ 3*(d/r)^2 := by
  let F := corrected d r
  let G := fun s => -(rate d r:ℂ) * (u d r 0 s + u d r 2 s)
  have ini : ‖F 0 - 1‖ ≤ 2*(d/r)^2 := by
    simp [F,corrected,origin]
    positivity
  have hb (s : ℝ) (hs : 0 ≤ s) :
      ‖G s + (rate d r:ℂ)*F s‖ ≤ rate d r*(2*(d/r)^2) := by
    have e : G s + (rate d r:ℂ)*F s =
        -(rate d r:ℂ) * ((u d r 0 s - F s) + u d r 2 s) := by unfold G; ring
    have hp : 0 ≤ rate d r := by unfold rate; positivity
    rw [e,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg hp]
    apply mul_le_mul_of_nonneg_left _ hp
    rw [two_mul]
    exact (norm_add_le _ _).trans (add_le_add (small hd hr hs) (geometric hd hr (le_refl 2) hs))
  have h := ExchangeDiffusion.heat_comparison F G 1 (rate d r) (2*(d/r)^2)
    (cancellation d hr) ini hb ht
  rw [mul_one] at h
  exact (norm_sub_le_norm_sub_add_norm_sub _ (F t) _).trans
    ((add_le_add (small hd hr ht) h).trans_eq (by ring))

/-- Initially the first flux grows at most linearly, even if d/r is large. -/
theorem initial_flux (hd : 0 < d) (hr : 0 < r) (ht : 0 ≤ t) :
    ‖u d r 1 t‖ ≤ d*t := by
  let g := fun s => (-I*d/2) * (u d r 0 s + u d r 2 s) - r*u d r 1 s
  have hb (s : ℝ) (hs : s ∈ Ico 0 t) :
      ‖g s + (r:ℂ)*u d r 1 s‖ ≤ (r:ℂ).re*(d/r) := by
    unfold g
    rw [sub_add_cancel,ofReal_re,mul_div_cancel₀ _ hr.ne']
    simpa using forcing hd (unit_bound d hr.le 0 hs.1) (unit_bound d hr.le 2 hs.1)
  have h := damped _ g (r:ℂ) (d/r) (fun s => flux d r s 0) ht hb
  simp only [ofReal_re,origin,ite_eq_right (by decide : (1:ℕ) ≠ 0),norm_zero,zero_add] at h
  apply le_of_mul_le_mul_left _ (Real.exp_pos (r*t))
  apply h.trans
  have e := Real.add_one_le_exp (-(r*t))
  rw [Real.exp_neg] at e
  have p : 1 - r*t ≤ (Real.exp (r*t))⁻¹ := by linarith
  have b := mul_le_mul_of_nonneg_left p (Real.exp_pos (r*t)).le
  rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at b
  have c : Real.exp (r*t) - 1 ≤ Real.exp (r*t)*(r*t) := by linarith
  exact (mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ d/r)).trans_eq (by field_simp)

theorem quadratic_start (hd : 0 < d) (hr : 0 < r) (ht : 0 ≤ t) :
    ‖u d r 0 t - 1‖ ≤ d^2*t^2/2 := by
  let F := fun s => u d r 0 s - 1
  let G := fun s => (-I*d)*u d r 1 s
  have h (s : ℝ) : HasDerivAt F (G s) s := (velocity d r s).sub_const 1
  have b (s : ℝ) : HasDerivAt (fun x : ℝ => d^2*x^2/2) (d^2*s) s := by
    convert (((hasDerivAt_id' s).pow 2).const_mul (d^2)).div_const 2 using 1
    norm_num
    ring
  apply image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := F) (a := 0) (b := t) (f' := G) (B := fun s => d^2*s^2/2)
    (B' := fun s => d^2*s) (fun s _ => (h s).continuousAt.continuousWithinAt)
    (fun s _ => (h s).hasDerivWithinAt) _ b _ ⟨ht,le_rfl⟩
  · simp [F,origin]
  · intro s hs
    unfold G
    rw [norm_mul,norm_mul,norm_neg,norm_I,one_mul,Complex.norm_real,Real.norm_of_nonneg hd.le]
    exact (mul_le_mul_of_nonneg_left (initial_flux hd hr hs.1) hd.le).trans_eq (by ring)

/-- The heat solution has already decayed by a fixed multiple of q². -/
theorem heat_drop {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    q^2/5 ≤ 1 - Real.exp (-(q^2/4)) := by
  have p : 0 < 1 + q^2/4 := by positivity
  rw [Real.exp_neg]
  have h := one_div_le_one_div_of_le p (show 1 + q^2/4 ≤ Real.exp (q^2/4) by
    rw [add_comm]; exact Real.add_one_le_exp _)
  rw [one_div,one_div] at h
  have e : (1 + q^2/4)⁻¹ ≤ 1 - q^2/5 := by
    rw [inv_eq_one_div,div_le_iff₀ p]
    nlinarith [mul_nonneg (sq_nonneg q) (show 0 ≤ 1 - q^2 by nlinarith)]
  linarith

/-- At half a collision time the same quadratic order is unavoidable. -/
theorem heat_lower (hd : 0 < d) (hr : 0 < r) (hs : d ≤ r) :
    3/40*(d/r)^2 ≤ gap d r (1/(2*r)) := by
  let a := 1/(2*r)
  have ea : -rate d r*a = -((d/r)^2/4) := by unfold a rate; field_simp; ring
  have eb : d^2*a^2/2 = (d/r)^2/8 := by unfold a; field_simp; ring
  have hb := quadratic_start hd hr (show 0 ≤ a by unfold a; positivity)
  rw [eb,norm_sub_rev] at hb
  have he := heat_drop (by positivity : 0 ≤ d/r) ((div_le_one hr).mpr hs)
  rw [← ea] at he
  have hl : 1 - Real.exp (-rate d r*a) ≤ ‖(1:ℂ) - (Real.exp (-rate d r*a):ℂ)‖ := by
    simpa only [sub_re,one_re,ofReal_re] using
      (le_abs_self _).trans (abs_re_le_norm ((1:ℂ) - (Real.exp (-rate d r*a):ℂ)))
  have b := (he.trans hl).trans (norm_sub_le_norm_sub_add_norm_sub _ (u d r 0 a) _)
  change 3/40*(d/r)^2 ≤ ‖u d r 0 a - (Real.exp (-rate d r*a):ℂ)‖
  linarith

theorem curvature (d r : ℝ) :
    iteratedDeriv 2 (u d r 0) 0 = -(d:ℂ)^2/2 := by
  have h1 : deriv (u d r 0) = fun s => (-I*d)*u d r 1 s :=
    funext fun s => (velocity d r s).deriv
  rw [iteratedDeriv_succ,iteratedDeriv_one,h1,
    ((flux d r 0 0).const_mul (-I*d)).deriv]
  simp [origin]
  ring_nf
  simp [I_sq]
  ring

/-- The obstruction and the sharp approximation estimate refer to
the same observable on the same trajectory, starting at the constant. -/
theorem single_record (hd : 0 < d) (hr : 0 < r) (hs : d ≤ r) :
    (∀ t ≥ 0, gap d r t ≤ 3*(d/r)^2) ∧
    3/40*(d/r)^2 ≤ gap d r (1/(2*r)) ∧
    ∀ (E : Type) [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E]
      (A : E →ₗ[ℂ] E) (b : E) (c : E →ₗ[ℂ] ℂ),
        ¬ ∀ k : ℕ, iteratedDeriv k (u d r 0) 0 = c ((A ^ k) b) := by
  refine ⟨fun _ ht => heat_bound hd hr ht,heat_lower hd hr hs,?_⟩
  intro E _ _ _ A b c
  have he : u d r 0 = probe d r (wave 0) := funext fun _ => zeroth _
  rw [he]
  exact no_finite_realization hd.ne' r A b c

/-- Spatial frequency k under the diffusive scaling. -/
def modeGap (ε k t : ℝ) := gap (k/ε) (1/ε^2) t

theorem scaled_rate {ε : ℝ} (he : 0 < ε) (k : ℝ) :
    rate (k/ε) (1/ε^2) = k^2/2 := by
  unfold rate
  field_simp

theorem spatial_bound {ε k : ℝ} (he : 0 < ε) (hk : 0 < k) (ht : 0 ≤ t) :
    modeGap ε k t ≤ min 2 (3*(ε*k)^2) := by
  apply le_min
  · have h : Real.exp (-rate (k/ε) (1/ε^2)*t) ≤ 1 := by
      rw [scaled_rate he]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) ht)
    unfold modeGap gap
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (add_le_add (unit_bound _ (by positivity) 0 ht) h).trans_eq (by norm_num)
  · exact (heat_bound (div_pos hk he) (by positivity : 0 < 1/ε^2) ht).trans_eq
      (by rw [show k/ε/(1/ε^2) = ε*k by field_simp])

/-- Taking ε = 1/k moves the observation to the collision scale.
The error survives even along arbitrarily large integer frequencies. -/
theorem moving_mode {k : ℝ} (hk : 0 < k) :
    3/40 ≤ modeGap (1/k) k (1/(2*k^2)) := by
  unfold modeGap
  rw [show k/(1/k) = k^2 by field_simp,show 1/(1/k)^2 = k^2 by field_simp]
  have h := heat_lower (by positivity : 0 < k^2) (by positivity : 0 < k^2) le_rfl
  simpa [div_self (by positivity : k^2 ≠ 0)] using h

open Filter Topology

/-- A fixed summable weight can encode modal energy, enstrophy or
higher squared Sobolev norms. The zero spatial mode has no error. -/
def envelope (w : ℕ → ℝ) (ε : ℝ) (j : ℕ) :=
  w j * (min 2 (3*(ε*((j:ℝ)+1))^2))^2

theorem envelope_bound {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) (ε : ℝ) (j : ℕ) :
    ‖envelope w ε j‖ ≤ w j * 4 := by
  have hlo : 0 ≤ min 2 (3*(ε*((j:ℝ)+1))^2) := by positivity
  have hhi : min 2 (3*(ε*((j:ℝ)+1))^2) ≤ 2 := min_le_left _ _
  unfold envelope
  rw [Real.norm_of_nonneg (mul_nonneg (hw _) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (hw _)

theorem summable_envelope {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) (hs : Summable w) (ε : ℝ) :
    Summable (envelope w ε) :=
  (hs.mul_right 4).of_norm_bounded (envelope_bound hw ε)

theorem vanishing_envelope {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) (hs : Summable w) :
    Tendsto (fun ε => ∑' j, envelope w ε j) (𝓝 0) (𝓝 0) := by
  have hc (j : ℕ) : Tendsto (fun ε => envelope w ε j) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun ε => envelope w ε j) := by unfold envelope; fun_prop
    simpa [envelope] using h.tendsto 0
  simpa using tendsto_tsum_of_dominated_convergence (f := fun ε j => envelope w ε j)
    (g := fun _ => 0) (hs.mul_right 4) hc (Eventually.of_forall (envelope_bound hw))

def errorSum (w : ℕ → ℝ) (ε t : ℝ) :=
  ∑' j, w j * modeGap ε ((j:ℝ)+1) t ^ 2

theorem spectrum_bound {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) (hs : Summable w)
    {ε : ℝ} (he : 0 < ε) (ht : 0 ≤ t) :
    Summable (fun j => w j * modeGap ε ((j:ℝ)+1) t ^ 2) ∧
      errorSum w ε t ≤ ∑' j, envelope w ε j := by
  have hn (j : ℕ) : 0 ≤ w j * modeGap ε ((j:ℝ)+1) t ^ 2 :=
    mul_nonneg (hw _) (sq_nonneg _)
  have hb (j : ℕ) : w j * modeGap ε ((j:ℝ)+1) t ^ 2 ≤ envelope w ε j := by
    apply mul_le_mul_of_nonneg_left _ (hw _)
    exact pow_le_pow_left₀ (norm_nonneg _) (spatial_bound he (by positivity) ht) _
  have hy := summable_envelope hw hs ε
  have hx := Summable.of_nonneg_of_le hn hb hy
  exact ⟨hx,hx.tsum_le_tsum hb hy⟩

/-- Uniform in forward time for each fixed spectrum. The tolerance
can depend on the spectrum. -/
theorem fixed_spectrum {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) (hs : Summable w)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > (0:ℝ), ∀ ε ∈ Ioo 0 η, ∀ t ≥ 0, errorSum w ε t < δ := by
  obtain ⟨η,hη,hu⟩ := Metric.tendsto_nhds_nhds.mp (vanishing_envelope hw hs) δ hδ
  refine ⟨η,hη,?_⟩
  intro ε he s ht
  have h := hu (show dist ε 0 < η by
    rw [Real.dist_eq,sub_zero,abs_of_pos he.1]; exact he.2)
  rw [Real.dist_eq,sub_zero] at h
  exact ((spectrum_bound hw hs he.1 ht).2.trans (le_abs_self _)).trans_lt h

end
end Unification.ContinuumDiffusion

#print axioms Unification.ContinuumDiffusion.damped
#print axioms Unification.ContinuumDiffusion.mean_bound
#print axioms Unification.ContinuumDiffusion.wave_bound
#print axioms Unification.ContinuumDiffusion.wave_real
#print axioms Unification.ContinuumDiffusion.contraction
#print axioms Unification.ContinuumDiffusion.value
#print axioms Unification.ContinuumDiffusion.zeroth
#print axioms Unification.ContinuumDiffusion.moment_bound
#print axioms Unification.ContinuumDiffusion.mass_rate
#print axioms Unification.ContinuumDiffusion.hierarchy
#print axioms Unification.ContinuumDiffusion.origin
#print axioms Unification.ContinuumDiffusion.unit_bound
#print axioms Unification.ContinuumDiffusion.velocity
#print axioms Unification.ContinuumDiffusion.flux
#print axioms Unification.ContinuumDiffusion.forcing
#print axioms Unification.ContinuumDiffusion.geometric
#print axioms Unification.ContinuumDiffusion.cancellation
#print axioms Unification.ContinuumDiffusion.small
#print axioms Unification.ContinuumDiffusion.heat_bound
#print axioms Unification.ContinuumDiffusion.initial_flux
#print axioms Unification.ContinuumDiffusion.quadratic_start
#print axioms Unification.ContinuumDiffusion.heat_drop
#print axioms Unification.ContinuumDiffusion.heat_lower
#print axioms Unification.ContinuumDiffusion.curvature
#print axioms Unification.ContinuumDiffusion.single_record
#print axioms Unification.ContinuumDiffusion.scaled_rate
#print axioms Unification.ContinuumDiffusion.spatial_bound
#print axioms Unification.ContinuumDiffusion.moving_mode
#print axioms Unification.ContinuumDiffusion.envelope_bound
#print axioms Unification.ContinuumDiffusion.summable_envelope
#print axioms Unification.ContinuumDiffusion.vanishing_envelope
#print axioms Unification.ContinuumDiffusion.spectrum_bound
#print axioms Unification.ContinuumDiffusion.fixed_spectrum
