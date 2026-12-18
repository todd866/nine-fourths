import Unification.KineticExchange
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A viscous shear limit from a colliding discrete gas

For the unit spatial harmonic, use transport 1/ε and exchange rate 1/ε².
The mean transverse momentum approaches heat evolution at the variance
of the longitudinal velocities. The error bound is uniform in time for
each fixed velocity set and initial amplitude. No equilibrium initial
condition is required.
-/
namespace Unification.ExchangeDiffusion
open Unification.KineticExchange Complex Set Filter Topology
noncomputable section

variable {n : ℕ}

def viscosity (n : ℕ) := (∑ j : Slot n, speed j ^ 2) / size n

theorem viscosity_pos (hn : 0 < n) : 0 < viscosity n := by
  apply div_pos _ (size_pos n)
  have he : speed (0 : Slot n) ≠ 0 := by
    simp [speed,hn.ne']
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨0,Finset.mem_univ _,sq_pos_of_ne_zero he⟩

theorem one_sum (n : ℕ) : (∑ j : Slot n, (speed j:ℂ)^1) = 0 := by
  simp only [pow_one,← ofReal_sum,centered,ofReal_zero]

theorem two_sum (h : State n) :
    (∑ j : Slot n, (speed j:ℂ)^2) * avg h = (viscosity n:ℂ) * moment 0 h := by
  simp only [viscosity,ofReal_div,ofReal_sum,ofReal_pow,avg]
  ring

theorem zero_sum (h : State n) :
    (∑ j : Slot n, (speed j:ℂ)^0) * avg h = moment 0 h := by
  rw [mul_comm]
  have he : (∑ j : Slot n, (speed j:ℂ)^0) = (size n:ℂ) := by simp [size]
  rw [he,avg_sum,zeroth]

def scaled (ε : ℝ) (h : State n) := rhs ε⁻¹ (ε⁻¹^2) h
def trajectory (ε : ℝ) (h : State n) := flow ε⁻¹ (ε⁻¹^2) h

def correction (ε : ℝ) (h : State n) :=
  -(I*ε) * moment 1 h - (ε:ℂ)^2 * moment 2 h
def corrected (ε : ℝ) (h : State n) := moment 0 h + correction ε h

/-- Exact cancellation of both singular rates, including the derivative
of the stress. No replacement of a moment by an equilibrium value. -/
theorem cancellation {ε : ℝ} (he : ε ≠ 0) (h : State n) :
    corrected ε (scaled ε h) =
      -(viscosity n:ℂ) * moment 0 h + I*ε * moment 3 h := by
  unfold corrected correction scaled
  rw [hierarchy,hierarchy,hierarchy,zero_sum,one_sum,two_sum]
  simp only [Nat.zero_add,Nat.reduceAdd,ofReal_pow,ofReal_inv]
  have hε := ofReal_ne_zero.mpr he
  field_simp
  ring_nf
  simp [I_sq]
  ring

theorem corrected_deriv {ε : ℝ} (he : ε ≠ 0) (h : State n) (t : ℝ) :
    HasDerivAt (fun s => corrected ε (trajectory ε h s))
      (-(viscosity n:ℂ) * moment 0 (trajectory ε h t) +
        I*ε * moment 3 (trajectory ε h t)) t := by
  rw [← cancellation he]
  have hd := moment_deriv ε⁻¹ (ε⁻¹^2) h t
  exact (hd 0).add (((hd 1).const_mul (-(I*ε))).sub ((hd 2).const_mul ((ε:ℂ)^2)))

def bound (k : ℕ) (h : State n) :=
  (∑ j : Slot n, ‖(speed j:ℂ)^k‖) * Real.sqrt (energy h)

theorem bound_nonneg (k : ℕ) (h : State n) : 0 ≤ bound k h := by unfold bound; positivity

theorem moment_bound (ε : ℝ) (h : State n) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖moment k (trajectory ε h t)‖ ≤ bound k h := by
  unfold moment bound
  rw [Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (component_bound _ (sq_nonneg _) _ ht j) (norm_nonneg _)

def delta (ε : ℝ) (h : State n) := ε * bound 1 h + ε^2 * bound 2 h

theorem small_correction {ε : ℝ} (he : 0 < ε) (h : State n) {t : ℝ} (ht : 0 ≤ t) :
    ‖correction ε (trajectory ε h t)‖ ≤ delta ε h := by
  unfold correction delta
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_neg,norm_mul,norm_I,one_mul,norm_mul,norm_pow,
    Complex.norm_real,Real.norm_of_nonneg he.le]
  exact add_le_add (mul_le_mul_of_nonneg_left (moment_bound _ _ _ ht) he.le)
    (mul_le_mul_of_nonneg_left (moment_bound _ _ _ ht) (sq_nonneg ε))

/-- Integrating factor estimate for a complex amplitude. -/
theorem heat_comparison (f g : ℝ → ℂ) (u : ℂ) (μ C : ℝ)
    (hd : ∀ t, HasDerivAt f (g t) t) (hi : ‖f 0 - u‖ ≤ C)
    (hr : ∀ t ≥ 0, ‖g t + (μ:ℂ)*f t‖ ≤ μ*C) {t : ℝ} (ht : 0 ≤ t) :
    ‖f t - (Real.exp (-μ*t):ℂ)*u‖ ≤ C := by
  let A := fun s => Real.exp (μ*s)
  let F := fun s => (A s : ℂ) * f s - u
  let G := fun s => (A s : ℂ) * (g s + (μ:ℂ)*f s)
  have ha (s : ℝ) : HasDerivAt A (A s * μ) s := by
    have e := ((hasDerivAt_id' s).const_mul μ).exp
    rw [mul_one] at e
    exact e
  have hf (s : ℝ) : HasDerivAt F (G s) s := by
    have hae : HasDerivAt (fun z => (A z:ℂ)) (↑(A s * μ):ℂ) s :=
      ofRealCLM.hasFDerivAt.comp_hasDerivAt s (ha s)
    convert (hae.mul (hd s)).sub_const u using 1
    unfold G
    rw [ofReal_mul]
    ring
  have hh : ‖F t‖ ≤ A t * C := by
    apply image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := F) (a := 0) (b := t) (f' := G) (B := fun s => A s * C)
      (B' := fun s => A s * μ * C) (fun s _ => (hf s).continuousAt.continuousWithinAt)
      (fun s _ => (hf s).hasDerivWithinAt) _ (fun s => (ha s).mul_const C) _ ⟨ht,le_rfl⟩
    · simpa [F,A] using hi
    · intro s hs
      unfold G
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hr s hs.1) (Real.exp_pos _).le
  have hpos : 0 < A t := Real.exp_pos _
  apply le_of_mul_le_mul_left _ hpos
  have eq : F t = (A t : ℂ) * (f t - (Real.exp (-μ*t):ℂ)*u) := by
    unfold F A
    rw [mul_sub,← mul_assoc,← ofReal_mul,← Real.exp_add,show μ*t + -μ*t = 0 by ring]
    simp
  rw [eq,norm_mul,Complex.norm_real,Real.norm_of_nonneg hpos.le] at hh
  exact hh

def allowance (ε : ℝ) (h : State n) := delta ε h + ε * bound 3 h / viscosity n

/-- An explicit bound valid for every forward time, including the
fast initial layer. The observable is the unnormalised transverse sum. -/
theorem viscous_limit_bound (hn : 0 < n) {ε : ℝ} (he : 0 < ε) (h : State n)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖moment 0 (trajectory ε h t) - (Real.exp (-viscosity n*t):ℂ) * moment 0 h‖ ≤
      delta ε h + allowance ε h := by
  let μ := viscosity n
  let F := fun s => corrected ε (trajectory ε h s)
  let G := fun s => -(μ:ℂ) * moment 0 (trajectory ε h s) + I*ε * moment 3 (trajectory ε h s)
  have hp : 0 < μ := viscosity_pos hn
  have h3 := bound_nonneg 3 h
  have hi : ‖F 0 - moment 0 h‖ ≤ allowance ε h := by
    have hs := small_correction he h (le_refl (0:ℝ))
    unfold F corrected
    rw [show trajectory ε h 0 = h by simp [trajectory,initial],add_sub_cancel_left]
    simp only [trajectory,initial] at hs
    exact hs.trans (le_add_of_nonneg_right (div_nonneg (mul_nonneg he.le h3) hp.le))
  have hg (s : ℝ) (hs : 0 ≤ s) : ‖G s + (μ:ℂ)*F s‖ ≤ μ * allowance ε h := by
    have eq : G s + (μ:ℂ) * F s =
        (μ:ℂ)*correction ε (trajectory ε h s) + I*ε * moment 3 (trajectory ε h s) := by
      unfold G F corrected; ring
    rw [eq]
    apply (norm_add_le _ _).trans
    have heq : μ * allowance ε h = μ * delta ε h + ε * bound 3 h := by
      unfold allowance
      rw [mul_add,mul_div_cancel₀ _ hp.ne']
    rw [heq,norm_mul,norm_mul,norm_mul,norm_I,one_mul,Complex.norm_real,Complex.norm_real,
        Real.norm_of_nonneg hp.le,Real.norm_of_nonneg he.le]
    exact add_le_add (mul_le_mul_of_nonneg_left (small_correction he h hs) hp.le)
      (mul_le_mul_of_nonneg_left (moment_bound ε h 3 hs) he.le)
  have hF := heat_comparison F G (moment 0 h) μ (allowance ε h)
    (corrected_deriv he.ne' h) hi hg ht
  have hb : ‖moment 0 (trajectory ε h t) - F t‖ ≤ delta ε h := by
    unfold F corrected
    rw [sub_add_cancel_left,norm_neg]
    exact small_correction he h ht
  exact (norm_sub_le_norm_sub_add_norm_sub _ (F t) _).trans (add_le_add hb hF)

/-- Uniform-in-time convergence for a fixed gas and any fixed initial
harmonic, even one carrying unresolved flux. -/
theorem uniform_shear_limit (hn : 0 < n) (h : State n) {δ : ℝ} (hd : 0 < δ) :
    ∃ η > (0:ℝ), ∀ ε ∈ Ioo 0 η, ∀ t ≥ 0,
      ‖moment 0 (trajectory ε h t) - (Real.exp (-viscosity n*t):ℂ) * moment 0 h‖ < δ := by
  let B := fun ε => delta ε h + allowance ε h
  have hc : Continuous B := by unfold B allowance delta; fun_prop
  have h0 : B 0 = 0 := by simp [B,allowance,delta]
  obtain ⟨η,hη,hb⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) δ hd
  refine ⟨η,hη,?_⟩
  intro ε hε t ht
  have hdist : dist ε 0 < η := by rw [Real.dist_eq,sub_zero,abs_of_pos hε.1]; exact hε.2
  have hs := hb hdist
  rw [h0,Real.dist_eq,sub_zero] at hs
  exact (viscous_limit_bound hn hε.1 h ht).trans_lt (lt_of_le_of_lt (le_abs_self _) hs)

/-- The limiting signal in this sector; it obeys the scalar heat equation (`shear_heat`).
**READING**: as the second component of `(0, W(t,x), 0)` it is divergence-free with zero advective
term, hence an unforced incompressible shear at constant pressure. That embedding is not proved
here. -/
def heat (n : ℕ) (z : ℂ) (t x : ℝ) :=
  Real.exp (-viscosity n*t) * signal z x

theorem shear_heat (n : ℕ) (z : ℂ) (t x : ℝ) :
    deriv (fun s => heat n z s x) t = viscosity n * deriv (deriv (heat n z t)) x := by
  have hd (s : ℝ) := (re_deriv ((carrier_deriv s).mul_const z))
  have h1 : deriv (heat n z t) =
      fun s => Real.exp (-viscosity n*t) * (carrier s * I * z).re :=
    funext fun s => ((hd s).const_mul _).deriv
  have h2 := ((re_deriv (((carrier_deriv x).mul_const I).mul_const z)).const_mul
    (Real.exp (-viscosity n*t))).deriv
  have h3 := (((hasDerivAt_id' t).const_mul (-viscosity n)).exp.mul_const (signal z x)).deriv
  rw [h1]
  unfold heat
  rw [h2,h3, mul_assoc (carrier x) I I, I_mul_I]
  simp only [signal,mul_neg,mul_one,neg_mul,neg_re]
  ring

theorem field_limit (hn : 0 < n) (h : State n) (B : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ η > (0:ℝ), ∀ ε ∈ Ioo 0 η, ∀ t ≥ 0, ∀ x : ℝ,
      |raw B 0 1 (trajectory ε h t) x - 2 * heat n (moment 0 h) t x| < δ := by
  obtain ⟨η,hη,ha⟩ := uniform_shear_limit hn h (half_pos hd)
  refine ⟨η,hη,?_⟩
  intro ε hε t ht x
  let z := moment 0 (trajectory ε h t) - (Real.exp (-viscosity n*t):ℂ) * moment 0 h
  have hk : |signal z x| < δ/2 := by
    apply lt_of_le_of_lt (abs_re_le_norm _)
    rw [norm_mul,carrier_norm,one_mul]
    exact ha ε hε t ht
  have eq : raw B 0 1 (trajectory ε h t) x - 2 * heat n (moment 0 h) t x =
      2 * signal z x := by
    rw [raw_eq]
    unfold heat z
    generalize Real.exp (-viscosity n*t) = a
    norm_num [signal,mul_sub,sub_re,mul_re,mul_im]
    ring
  rw [eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

/-- For the alternating seed the first surviving derivative has a
singular scaling even though the shear field tends uniformly to zero.
The derivative is of the complex Fourier coefficient, before normalising
by the constant density. -/
theorem initial_layer (hn : 0 < n) (B : ℝ) {δ R : ℝ} (hd : 0 < δ) (hR : 0 < R) :
    ∃ η > (0:ℝ), ∀ ε ∈ Ioo 0 η,
      (∀ t ≥ 0, ∀ x, |raw B 0 1 (trajectory ε (seed n) t) x| < δ) ∧
      R < ‖iteratedDeriv n (fun t => moment 0 (trajectory ε (seed n) t)) 0‖ := by
  obtain ⟨η,hη,hf⟩ := field_limit hn (seed n) B hd
  refine ⟨min η (min 1 R⁻¹),by positivity,?_⟩
  intro ε hε
  obtain ⟨he,hsmall⟩ := hε
  obtain ⟨hη',hh⟩ := lt_min_iff.mp hsmall
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hh
  constructor
  · intro t ht x
    have hz : moment 0 (seed n) = 0 := by rw [seed_moment n 0 hn.le,ite_eq_right hn.ne]
    simpa [hz,heat,signal] using hf ε ⟨he,hη'⟩ t ht x
  · unfold trajectory
    rw [first_response n ε⁻¹ (ε⁻¹^2) n 0 (by omega),ite_eq_left (zero_add n),
      norm_mul,norm_pow,norm_mul,norm_neg,norm_I,one_mul,Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ ε⁻¹),Complex.norm_natCast]
    have hle : R < ε⁻¹ := by
      have hh' := one_div_lt_one_div_of_lt he h2
      simpa only [one_div,inv_inv] using hh'
    have hp : 1 ≤ ε⁻¹ := one_le_inv₀ he |>.mpr h1.le
    have hfac : (1:ℝ) ≤ (n.factorial:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (Nat.factorial_pos n))
    exact hle.trans_le ((le_self_pow₀ hp hn.ne').trans
      (le_mul_of_one_le_right (by positivity) hfac))

end
end Unification.ExchangeDiffusion

#print axioms Unification.ExchangeDiffusion.viscosity_pos
#print axioms Unification.ExchangeDiffusion.one_sum
#print axioms Unification.ExchangeDiffusion.two_sum
#print axioms Unification.ExchangeDiffusion.zero_sum
#print axioms Unification.ExchangeDiffusion.cancellation
#print axioms Unification.ExchangeDiffusion.corrected_deriv
#print axioms Unification.ExchangeDiffusion.bound_nonneg
#print axioms Unification.ExchangeDiffusion.moment_bound
#print axioms Unification.ExchangeDiffusion.small_correction
#print axioms Unification.ExchangeDiffusion.heat_comparison
#print axioms Unification.ExchangeDiffusion.viscous_limit_bound
#print axioms Unification.ExchangeDiffusion.uniform_shear_limit
#print axioms Unification.ExchangeDiffusion.shear_heat
#print axioms Unification.ExchangeDiffusion.field_limit
#print axioms Unification.ExchangeDiffusion.initial_layer
