import Mathlib.Analysis.SpecialFunctions.Integrals.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite-window constraints given an ordered motion parameter

Consolidated from registration-clocks at 8291d60. See docs/REGISTRATION_SPINE.md. -/

noncomputable section
open Set Filter MeasureTheory Real
namespace PrimeWindow

/-! A finite-window constraint on adaptive products of oscillator gates.
The phase at x is 2*w*x + 2*b - π. Set w = log p / 2 and b = (θ p + π) / 2.
The active set may depend arbitrarily on x, with integrable output.
No equidistribution, probability, or independence assumption is needed. -/

def loss (y : ℝ) := (-2 : ℝ) * log (sin y)

theorem phase_gate (ω θ x : ℝ) :
    sin (ω/2 * x + (θ+π)/2)^2 = (1+cos (ω*x+θ))/2 := by
  rw [show ω/2*x + (θ+π)/2 = (ω*x+θ)/2 + π/2 by ring, sin_add_pi_div_two]
  linarith [show cos (ω*x+θ) = 2*cos ((ω*x+θ)/2)^2-1 by
    rw [← cos_two_mul, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]]

theorem nonneg_loss (y : ℝ) : 0 ≤ loss y := by
  unfold loss
  have hh := log_nonpos (abs_nonneg (sin y)) (abs_sin_le_one y)
  rw [log_abs] at hh
  linarith

theorem integrable_loss (a b : ℝ) : IntervalIntegrable loss volume a b :=
  intervalIntegrable_log_sin.const_mul (-2)

theorem period_loss : Function.Periodic loss π := by
  intro x
  simp only [loss, sin_add_pi, log_neg_eq_log]

theorem mean_loss : (∫ y in 0..π, loss y) = π * log 4 := by
  unfold loss
  rw [intervalIntegral.integral_const_mul, integral_log_sin_zero_pi,
    show (4 : ℝ) = 2^2 by norm_num, log_pow]
  push_cast
  ring

theorem cover_loss (a d : ℝ) (hd : 0 ≤ d) :
    (∫ y in a..a+d, loss y) ≤ (d+π)*log 4 := by
  let n := ⌈d/π⌉
  have hin : d ≤ (n:ℝ)*π := (div_le_iff₀ pi_pos).mp (Int.le_ceil _)
  have hout : (n:ℝ)*π < d+π := by
    have h := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (d/π)) pi_pos
    rw [add_mul, div_mul_cancel₀ _ pi_pos.ne', one_mul] at h
    exact h
  have sub : a+d ≤ a+n • π := by
    rw [zsmul_eq_mul]
    exact add_le_add_right hin a
  refine (intervalIntegral.integral_mono_interval (le_refl a) (by linarith : a ≤ a+d)
    sub (Filter.Eventually.of_forall fun x => nonneg_loss x) (integrable_loss _ _)).trans ?_
  rw [period_loss.intervalIntegral_add_zsmul_eq n a integrable_loss,
    period_loss.intervalIntegral_add_eq a 0, zero_add, mean_loss, zsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hout.le (log_nonneg (by norm_num))

theorem affine_integrable {w : ℝ} (hw : 0 < w) (b s t : ℝ) :
    IntervalIntegrable (fun x => loss (w*x+b)) volume s t := by
  have h := ((integrable_loss (w*s+b) (w*t+b)).comp_add_right b).comp_mul_left (c := w)
  simpa only [add_sub_cancel_right, mul_div_cancel_left₀ _ hw.ne'] using h

theorem one_window {w : ℝ} (hw : 0 < w) (b s P : ℝ) (hP : 0 < P) :
    (∫ x in s..s+P, loss (w*x+b)) ≤ (P+π/w)*log 4 := by
  rw [intervalIntegral.integral_comp_mul_add loss hw.ne' b, smul_eq_mul,
    show w*(s+P)+b = w*s+b+w*P by ring]
  refine (mul_le_mul_of_nonneg_left (cover_loss (w*s+b) (w*P) (by positivity))
    (inv_nonneg.mpr hw.le)).trans ?_
  exact le_of_eq (by field_simp)

theorem positive_ae {w : ℝ} (hw : 0 < w) (b : ℝ) :
    ∀ᵐ x : ℝ, 0 < sin (w*x+b)^2 := by
  rw [ae_iff]
  refine measure_mono_null (t := Set.range (fun n : ℤ => (n*π-b)/w)) ?_
    ((Set.countable_range _).measure_zero volume)
  intro x hx
  change ¬ 0 < sin (w*x+b)^2 at hx
  obtain ⟨n, hn⟩ := sin_eq_zero_iff.mp (not_not.mp fun h => hx (sq_pos_of_ne_zero h))
  exact ⟨n, by dsimp; rw [hn, add_sub_cancel_right, mul_div_cancel_left₀ _ hw.ne']⟩

variable (w b : ℕ → ℝ) (U : Finset ℕ)

def value (A : Finset ℕ) (x : ℝ) := ∏ i ∈ A, sin (w i*x+b i)^2

theorem subset_gate (A : Finset ℕ) (h : A ⊆ U) (x : ℝ) : value w b U x ≤ value w b A x := by
  unfold value
  rw [← Finset.prod_sdiff h]
  refine mul_le_of_le_one_left (Finset.prod_nonneg fun i _ => sq_nonneg _) ?_
  exact Finset.prod_le_one₀ (fun i _ => sq_nonneg _) fun i _ => by
    nlinarith [abs_le.mp (abs_sin_le_one (w i*x+b i)) |>.1,
      abs_le.mp (abs_sin_le_one (w i*x+b i)) |>.2]

theorem tangent (B x : ℝ) (hx : ∀ i ∈ U, 0 < sin (w i*x+b i)^2) :
    (B+1) - (∑ i ∈ U, loss (w i*x+b i)) ≤ exp B * value w b U x := by
  have hp : 0 < value w b U x := Finset.prod_pos hx
  have h := log_le_sub_one_of_pos (mul_pos (exp_pos B) hp)
  rw [log_mul (exp_pos B).ne' hp.ne', log_exp] at h
  have e : log (value w b U x) = -(∑ i ∈ U, loss (w i*x+b i)) := by
    unfold value
    rw [Real.log_prod (fun i hi => (hx i hi).ne'), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [log_pow, loss]
    push_cast
    ring
  rw [e] at h
  linarith

/-- If the integral over *one* interval is no larger than P exp(-B), a finite
pool must pay at least B in summed log loss, even under adaptive recruitment. -/
theorem recruitment {s P B : ℝ} (hP : 0 < P)
    (hw : ∀ i ∈ U, 0 < w i) (A : ℝ → Finset ℕ)
    (hA : ∀ x ∈ Icc s (s+P), A x ⊆ U)
    (hf : IntervalIntegrable (fun x => value w b (A x) x) volume s (s+P))
    (mass : (∫ x in s..s+P, value w b (A x) x) ≤ P * exp (-B)) :
    P*B ≤ ∑ i ∈ U, (P+π/w i)*log 4 := by
  let L := fun (i : ℕ) (x : ℝ) => loss (w i*x+b i)
  have li : ∀ i ∈ U, IntervalIntegrable (L i) volume s (s+P) :=
    fun i hi => affine_integrable (hw i hi) _ _ _
  have lis : IntervalIntegrable (fun x => ∑ i ∈ U, L i x) volume s (s+P) := by
    rw [show (fun x => ∑ i ∈ U, L i x) = ∑ i ∈ U, L i by ext x; rw [Finset.sum_apply]]
    exact IntervalIntegrable.sum U li
  have ae : ∀ᵐ x : ℝ, ∀ i ∈ U, 0 < sin (w i*x+b i)^2 :=
    (ae_ball_iff U.countable_toSet).mpr fun i hi => positive_ae (hw i hi) (b i)
  have est := intervalIntegral.integral_mono_ae_restrict (show s ≤ s+P by linarith)
    ((intervalIntegrable_const (c := B+1)).sub lis) (hf.const_mul (exp B)) (by
      filter_upwards [ae_restrict_of_ae ae, ae_restrict_mem measurableSet_Icc] with x hx hxs
      exact (tangent w b U B x hx).trans
        (mul_le_mul_of_nonneg_left (subset_gate w b U (A x) (hA x hxs) x) (exp_pos B).le))
  rw [intervalIntegral.integral_sub intervalIntegrable_const lis,
    intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
    intervalIntegral.integral_finsetSum li, intervalIntegral.integral_const_mul] at est
  have hi := est.trans (mul_le_mul_of_nonneg_left mass (exp_pos B).le)
  rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, exp_zero, mul_one] at hi
  refine le_trans ?_ (Finset.sum_le_sum (s := U) (fun i h => one_window (hw i h) (b i) s P hP))
  dsimp [L] at hi
  linarith



/-- With a uniform lower frequency, the window union count must grow at
least linearly in minus the logarithm of the mean clock rate. -/
theorem union_bound {P B m : ℝ} (hm : 0 < m)
    (hw : ∀ i ∈ U, m ≤ w i)
    (h : P*B ≤ ∑ i ∈ U, (P+π/w i)*log 4) :
    P*B ≤ U.card * ((P+π/m)*log 4) := by
  calc
    P*B ≤ _ := h
    _ ≤ ∑ _i ∈ U, (P+π/m)*log 4 := Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_right (add_le_add_right (div_le_div_of_nonneg_left
        pi_pos.le hm (hw i hi)) _) (log_nonneg (by norm_num))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Excess log loss over the cut R. -/
def excess (R y : ℝ) := max 0 (loss y - R)

theorem excess_int {ω : ℝ} (h : 0 < ω) (d R s t : ℝ) :
    IntervalIntegrable (fun x => excess R (ω*x+d)) volume s t := by
  have hi := (affine_integrable h d s t).sub (intervalIntegrable_const (c := R))
  have eq : (fun x => excess R (ω*x+d)) =
      (fun x => (loss (ω*x+d)-R+|loss (ω*x+d)-R|)/2) := by
    ext x
    unfold excess
    rcases le_total 0 (loss (ω*x+d)-R) with hp|hp
    · rw [max_eq_right hp, abs_of_nonneg hp]; ring
    · rw [max_eq_left hp, abs_of_nonpos hp]; ring
  rw [eq]
  exact (hi.add hi.abs).div_const 2

theorem cap {R D x : ℝ} (hR : 0 ≤ R) (A : Finset ℕ) (hs : A ⊆ U) (hd : A.card ≤ D) :
    (∑ i ∈ A, loss (w i*x+b i)) ≤ D*R + ∑ i ∈ U, excess R (w i*x+b i) := by
  refine le_trans (b := ∑ i ∈ A, (R+excess R (w i*x+b i))) ?_ ?_
  · exact Finset.sum_le_sum fun i _ => by
      unfold excess
      linarith [le_max_right (0:ℝ) (loss (w i*x+b i)-R)]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hd hR)
    (Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => le_max_left _ _)

/-- The simultaneous count D can be smaller than the pool size.
This inequality holds for every cut R. It charges rare large losses separately. -/
theorem concurrent {s P B D R : ℝ} (hP : 0 < P) (hR : 0 ≤ R)
    (hw : ∀ i ∈ U, 0 < w i) (A : ℝ → Finset ℕ)
    (hA : ∀ x ∈ Icc s (s+P), A x ⊆ U) (hd : ∀ x ∈ Icc s (s+P), (A x).card ≤ D)
    (hf : IntervalIntegrable (fun x => value w b (A x) x) volume s (s+P))
    (mass : (∫ x in s..s+P, value w b (A x) x) ≤ P * exp (-B)) :
    P*B ≤ P*D*R + ∑ i ∈ U, ∫ x in s..s+P, excess R (w i*x+b i) := by
  let L := fun (i : ℕ) (x : ℝ) => excess R (w i*x+b i)
  have li : ∀ i ∈ U, IntervalIntegrable (L i) volume s (s+P) :=
    fun i hi => excess_int (hw i hi) _ _ _ _
  have lis : IntervalIntegrable (fun x => ∑ i ∈ U, L i x) volume s (s+P) := by
    rw [show (fun x => ∑ i ∈ U, L i x) = ∑ i ∈ U, L i by ext x; rw [Finset.sum_apply]]
    exact IntervalIntegrable.sum U li
  have ae : ∀ᵐ x : ℝ, ∀ i ∈ U, 0 < sin (w i*x+b i)^2 :=
    (ae_ball_iff U.countable_toSet).mpr fun i hi => positive_ae (hw i hi) (b i)
  have est := intervalIntegral.integral_mono_ae_restrict (show s ≤ s+P by linarith)
    ((intervalIntegrable_const (c := B+1-D*R)).sub lis) (hf.const_mul (exp B)) (by
      filter_upwards [ae_restrict_of_ae ae, ae_restrict_mem measurableSet_Icc] with x hx hxs
      refine le_trans ?_ (tangent w b (A x) B x (fun i hi => hx i (hA x hxs hi)))
      dsimp [L]
      linarith [cap w b U (x := x) hR (A x) (hA x hxs) (hd x hxs)])
  rw [intervalIntegral.integral_sub intervalIntegrable_const lis,
    intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
    intervalIntegral.integral_finsetSum li, intervalIntegral.integral_const_mul] at est
  have hi := est.trans (mul_le_mul_of_nonneg_left mass (exp_pos B).le)
  rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, exp_zero, mul_one] at hi
  dsimp [L] at hi
  linarith


end PrimeWindow
end

/-! A state-only recruitment rule, locally restricted to finite pools near
a compact set of possible late states, cannot reproduce exponentially
shrinking cycle increments. No independence assumption on initial phases. -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology
namespace PrimeWindow

variable {X : Type*} [TopologicalSpace X] {K : Set X} {z : ℝ → X}
    {A : X → Finset ℕ}

/-- Local control of the identities of the oscillators implies an eventual
finite pool, even if the active subset changes discontinuously. -/
theorem finite_pool (hk : IsCompact K) (hz : Tendsto z atTop (𝓝ˢ K))
    (ha : ∀ x ∈ K, ∃ U : Finset ℕ, ∀ᶠ y in 𝓝 x, A y ⊆ U) :
    ∃ U : Finset ℕ, ∀ᶠ s in atTop, A (z s) ⊆ U := by
  classical
  choose V hv using ha
  obtain ⟨I,hI⟩ := hk.elim_nhds_subcover_nhdsSet'
    (fun x hx => {y | A y ⊆ V x hx}) hv
  refine ⟨I.biUnion (fun i => V i.1 i.2), ?_⟩
  filter_upwards [hz.eventually (eventually_mem_set.mpr hI)] with s hs
  obtain ⟨i, hi, h⟩ := Set.mem_iUnion₂.mp hs
  exact fun _ hj => Finset.mem_biUnion.mpr ⟨i, hi, h hj⟩

/-- The gate's integrated progress must eventually exceed *every* fixed
multiple of the shrinking increment. This also rules out matching only
along any unbounded sequence of cycle starts. -/
theorem compact_obstruction (hk : IsCompact K) (hz : Tendsto z atTop (𝓝ˢ K))
    (ha : ∀ x ∈ K, ∃ U : Finset ℕ, ∀ᶠ y in 𝓝 x, A y ⊆ U)
    (w b : ℕ → ℝ) (hw : ∀ i, 0 < w i) (C : ℝ) {P : ℝ} (hP : 0 < P)
    (hf : ∀ s, IntervalIntegrable (fun x => value w b (A (z x)) x) volume s (s+P)) :
    ∀ᶠ s in atTop, P*exp (C-s) < ∫ x in s..s+P, value w b (A (z x)) x := by
  obtain ⟨U,hU⟩ := finite_pool hk hz ha
  obtain ⟨s₀,h₀⟩ := eventually_atTop.1 hU
  let L := ∑ i ∈ U, (P+π/w i)*log 4
  filter_upwards [eventually_ge_atTop s₀, eventually_gt_atTop (C+L/P)] with s hs h
  by_contra! hbad
  have hsub : ∀ x ∈ Icc s (s+P), A (z x) ⊆ U := fun x hx => h₀ x (hs.trans hx.1)
  rw [show C-s = -(s-C) by ring] at hbad
  have hcost : P*(s-C) ≤ L :=
    recruitment w b U hP (fun i _ => hw i) (fun x => A (z x)) hsub (hf s) hbad
  have ht : L/P < s-C := by linarith
  linarith [(div_lt_iff₀ hP).mp ht]

end PrimeWindow
end

/-! How long must many oscillators actually participate?
We bound the integrated excess of the log loss, then use it on
arbitrarily selected measurable portions of the same time window. -/
noncomputable section
open Real Set Filter MeasureTheory
namespace PrimeWindow

theorem compress {R : ℝ} (hR : 0 ≤ R) {x : ℝ} (hx : x ∈ Icc 0 (π/2)) :
    excess R (exp (-R/2)*x) ≤ loss x := by
  let a := exp (-R/2)
  have ha : 0 < a := exp_pos _
  have hu : a ≤ 1 := exp_le_one_iff.mpr (by linarith)
  rcases hx.1.eq_or_lt with h | h
  · subst x
    simpa [excess, loss] using hR
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi h (by linarith [hx.2, pi_pos])
  have hc : a * sin x ≤ sin (a*x) := by
    simpa using strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_refl (0:ℝ), pi_pos.le⟩
      ⟨h.le, show x ≤ π by linarith [hx.2, pi_pos]⟩ (sub_nonneg.mpr hu) ha.le (by ring)
  have hl := log_le_log (mul_pos ha hs) hc
  rw [log_mul ha.ne' hs.ne', show log a = -R/2 from log_exp _] at hl
  apply max_le (nonneg_loss x)
  change -2 * log (sin (a*x)) - R ≤ -2 * log (sin x)
  linarith

theorem off_peak {R : ℝ} (hR : 0 ≤ R) {x : ℝ}
    (hx : x ∈ Icc (exp (-R/2)*(π/2)) (π/2)) : excess R x = 0 := by
  have h := le_sin_mul (exp_pos (-R/2)).le (exp_le_one_iff.mpr (by linarith))
  rw [mul_comm] at h
  have hs := h.trans (sin_le_sin_of_le_of_le_pi_div_two
    (by have := pi_div_two_pos; exact le_trans (by linarith) (show 0 ≤ exp (-R/2)*(π/2) by positivity))
    hx.2 hx.1)
  have hl := log_le_log (exp_pos _) hs
  rw [log_exp] at hl
  exact max_eq_left (by unfold loss; linarith)

theorem full_int (R s t : ℝ) : IntervalIntegrable (excess R) volume s t := by
  simpa using excess_int (show (0:ℝ)<1 by norm_num) 0 R s t

theorem half_tail {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in (0:ℝ)..π/2, excess R x) ≤ exp (-R/2) * (∫ x in (0:ℝ)..π/2, loss x) := by
  let a := exp (-R/2)
  have ha : 0 < a := exp_pos _
  have hu : a ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have h : a*(π/2) ≤ π/2 := mul_le_of_le_one_left pi_div_two_pos.le hu
  have zero : (∫ x in a*(π/2)..π/2, excess R x) = 0 := by
    have eq : EqOn (excess R) (fun _ => (0:ℝ)) (uIcc (a*(π/2)) (π/2)) := by
      rw [uIcc_of_le h]
      exact fun _ hx => off_peak hR hx
    rw [intervalIntegral.integral_congr eq]
    simp
  have hi : IntervalIntegrable (fun x => excess R (a*x)) volume 0 (π/2) := by
    simpa using excess_int ha 0 R 0 (π/2)
  have bound := intervalIntegral.integral_mono_on pi_div_two_pos.le hi
    (integrable_loss _ _) (fun _ h => compress hR h)
  rw [← intervalIntegral.integral_add_adjacent_intervals (full_int R 0 (a*(π/2))) (full_int R _ _),
    zero, add_zero]
  have changeVar := intervalIntegral.smul_integral_comp_mul_left (excess R)
    (a := 0) (b := π/2) a
  rw [mul_zero, smul_eq_mul] at changeVar
  rw [← changeVar]
  exact mul_le_mul_of_nonneg_left bound ha.le

theorem reflect_integral (f : ℝ → ℝ) (hf : ∀ x, f (π-x) = f x)
    (hi : ∀ s t, IntervalIntegrable f volume s t) :
    (∫ x in (0:ℝ)..π, f x) = 2 * ∫ x in (0:ℝ)..π/2, f x := by
  have h := intervalIntegral.integral_comp_sub_left f (a := 0) (b := π/2) π
  simp only [hf, sub_zero, show π - π/2 = π/2 by ring] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (π/2)) (hi _ _), ← h, two_mul]

theorem period_tail {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in (0:ℝ)..π, excess R x) ≤ π * (log 4 * exp (-R/2)) := by
  rw [reflect_integral _ (fun x => by simp [excess, loss, sin_pi_sub]) (full_int R)]
  have h := mean_loss
  rw [reflect_integral _ (fun x => by simp [loss, sin_pi_sub]) integrable_loss] at h
  linarith [half_tail hR, congrArg (fun z => exp (-R/2)*z) h]

theorem window_tail {R w : ℝ} (hR : 0 ≤ R) (hw : 0 < w) (b s P : ℝ) (hP : 0 < P) :
    (∫ x in s..s+P, excess R (w*x+b)) ≤ (P+π/w)*(log 4 * exp (-R/2)) := by
  let a := w*s+b
  let d := w*P
  let n := ⌈d/π⌉
  have hd : 0 < d := mul_pos hw hP
  have hin : d ≤ (n:ℝ)*π := (div_le_iff₀ pi_pos).mp (Int.le_ceil _)
  have hn : 0 ≤ (n:ℝ) := by nlinarith [pi_pos]
  have hout : (n:ℝ)*π < d+π := by
    have h := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (d/π)) pi_pos
    rw [add_mul, div_mul_cancel₀ _ pi_pos.ne', one_mul] at h
    exact h
  have sub : a+d ≤ a+n • π := by
    rw [zsmul_eq_mul]
    exact add_le_add_right hin a
  have hper : Function.Periodic (excess R) π := by
    intro t
    simp only [excess, period_loss t]
  have bound := intervalIntegral.integral_mono_interval (le_refl a) (by linarith : a ≤ a+d)
    sub (Filter.Eventually.of_forall fun x => show 0 ≤ excess R x from le_max_left _ _)
    (full_int R _ _)
  rw [hper.intervalIntegral_add_zsmul_eq n a (full_int R),
    hper.intervalIntegral_add_eq a 0, zero_add, zsmul_eq_mul] at bound
  have est := bound.trans (mul_le_mul_of_nonneg_left (period_tail hR) hn)
  rw [← mul_assoc] at est
  have total := est.trans (mul_le_mul_of_nonneg_right hout.le
    (mul_nonneg (log_nonneg (by norm_num : (1:ℝ) ≤ 4)) (exp_pos _).le))
  rw [intervalIntegral.integral_comp_mul_add (excess R) hw.ne' b, smul_eq_mul,
    show w*(s+P)+b = a+d by dsimp [a,d]; ring]
  refine (mul_le_mul_of_nonneg_left total (inv_nonneg.mpr hw.le)).trans ?_
  exact le_of_eq (by dsimp [d]; field_simp)

variable (w b : ℕ → ℝ) (U : Finset ℕ)
def poolTime (P : ℝ) := ∑ i ∈ U, (P+π/w i)

/-- A bound on any integrable lower estimate of the positive part of
T + 1 - R times the active count. T and R are free parameters. -/
theorem deficit {s P B T R : ℝ} (hP : 0 < P) (hR : 0 ≤ R)
    (hw : ∀ i ∈ U, 0 < w i) (A : ℝ → Finset ℕ)
    (hA : ∀ x ∈ Icc s (s+P), A x ⊆ U)
    (hf : IntervalIntegrable (fun x => value w b (A x) x) volume s (s+P))
    (mass : (∫ x in s..s+P, value w b (A x) x) ≤ P * exp (-B))
    {f : ℝ → ℝ} (fi : IntervalIntegrable f volume s (s+P))
    (hk : ∀ x ∈ Icc s (s+P), f x ≤ 0 ∨ f x + (A x).card * R ≤ T+1) :
    (∫ x in s..s+P, f x) ≤ P*exp (T-B) + poolTime w U P * (log 4 * exp (-R/2)) := by
  let L := fun (i : ℕ) (x : ℝ) => excess R (w i*x+b i)
  have li : ∀ i ∈ U, IntervalIntegrable (L i) volume s (s+P) :=
    fun i hi => excess_int (hw i hi) _ _ _ _
  have lis : IntervalIntegrable (fun x => ∑ i ∈ U, L i x) volume s (s+P) := by
    rw [show (fun x => ∑ i ∈ U, L i x) = ∑ i ∈ U, L i by ext x; rw [Finset.sum_apply]]
    exact IntervalIntegrable.sum U li
  have ae : ∀ᵐ x : ℝ, ∀ i ∈ U, 0 < sin (w i*x+b i)^2 :=
    (ae_ball_iff U.countable_toSet).mpr fun i hi => positive_ae (hw i hi) (b i)
  have est := intervalIntegral.integral_mono_ae_restrict (show s ≤ s+P by linarith)
    (fi.sub lis) (hf.const_mul (exp T)) (by
      filter_upwards [ae_restrict_of_ae ae, ae_restrict_mem measurableSet_Icc] with x hx hxs
      dsimp only [L]
      rcases hk x hxs with h|h
      · exact le_trans (sub_nonpos.mpr (h.trans (Finset.sum_nonneg fun _ _ => le_max_left _ _)))
          (mul_nonneg (exp_pos T).le (Finset.prod_nonneg fun _ _ => sq_nonneg _))
      refine le_trans ?_ (tangent w b (A x) T x (fun i hi => hx i (hA x hxs hi)))
      linarith [cap w b U (x := x) hR (A x) (hA x hxs) le_rfl])
  rw [intervalIntegral.integral_sub fi lis,
    intervalIntegral.integral_finsetSum li, intervalIntegral.integral_const_mul] at est
  have hi := est.trans (mul_le_mul_of_nonneg_left mass (exp_pos T).le)
  rw [mul_left_comm, ← Real.exp_add, ← sub_eq_add_neg] at hi
  apply (sub_le_iff_le_add.mp hi).trans
  apply add_le_add le_rfl
  rw [poolTime, Finset.sum_mul]
  exact Finset.sum_le_sum fun i h => window_tail hR (hw i h) _ _ _ hP

def low (A : ℝ → Finset ℕ) (D x : ℝ) : ℝ :=
  if ((A x).card : ℝ) ≤ D then 1 else 0

variable {s P B : ℝ} (hP : 0 < P) (hw : ∀ i ∈ U, 0 < w i) (A : ℝ → Finset ℕ)
    (hA : ∀ x ∈ Icc s (s+P), A x ⊆ U)
    (hf : IntervalIntegrable (fun x => value w b (A x) x) volume s (s+P))
    (mass : (∫ x in s..s+P, value w b (A x) x) ≤ P * exp (-B))
include hP hw hA hf mass

/-- Total participation in oscillator-time units, independent of the
number of changes in the roster. -/
theorem participation {R : ℝ} (hR : 0 ≤ R)
    (hi : IntervalIntegrable (fun x => ((A x).card : ℝ)) volume s (s+P)) :
    P*B ≤ R*(∫ x in s..s+P, ((A x).card : ℝ)) + poolTime w U P * (log 4 * exp (-R/2)) := by
  have e := deficit w b U (T := B) hP hR hw A hA hf mass
    ((intervalIntegrable_const (c := B+1)).sub (hi.const_mul R))
    (fun x _ => Or.inr (by linarith))
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hi.const_mul R),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    add_sub_cancel_left, sub_self, exp_zero] at e
  linarith

/-- Exponential bound on time spent at or below a given simultaneous count.
No independence, bound on switching speed, or bound on the peak is used. -/
theorem low_time {D : ℝ} (hd : 0 ≤ D) (hb : 0 ≤ B)
    (hi : IntervalIntegrable (low A D) volume s (s+P)) :
    (∫ x in s..s+P, low A D x) ≤ (P+poolTime w U P * log 4)*exp (-B/(2*D+1)) := by
  let t := B/(2*D+1)
  have ht : 0 ≤ t := by unfold t; positivity
  have et : (2*D+1)*t = B := mul_div_cancel₀ B (by positivity)
  have e := deficit w b U (T := 2*D*t) (R := 2*t) hP (by positivity) hw A hA hf mass hi
    (fun x _ => by
      unfold low
      split
      · next h => exact Or.inr (by nlinarith [mul_le_mul_of_nonneg_right h ht])
      · exact Or.inl le_rfl)
  rw [show 2*D*t-B = -t by linarith, show -(2*t)/2 = -t by ring] at e
  rw [neg_div, add_mul, mul_assoc (poolTime w U P)]
  exact e

/-- Stronger low-count bound when the pool is large. exp L is any upper
bound on the ratio of effective pool size to D. -/
theorem low_fraction {D L : ℝ} (hd : 0 < D)
    (hsize : poolTime w U P ≤ P*D*exp L)
    (hcost : D * log 4 ≤ B + L)
    (hi : IntervalIntegrable (low A D) volume s (s+P)) :
    (∫ x in s..s+P, low A D x) ≤
      P * exp ((D * (2*L + log 4) - B)/(2*D+1)) := by
  let t := (B+L-D*log 4)/(2*D+1)
  have ht : 0 ≤ t := div_nonneg (by linarith) (by positivity)
  have et : (2*D+1)*t = B+L-D*log 4 := mul_div_cancel₀ _ (by positivity)
  have hlog : 0 ≤ log 4 := log_nonneg (by norm_num)
  let c := 1 + D*log 4
  have hc : 0 < c := by unfold c; positivity
  have e := deficit w b U (T := 2*D*t+D*log 4) (R := 2*t) hP (by positivity)
    hw A hA hf mass (hi.const_mul c) (fun x _ => by
      dsimp only [low]
      split
      · next h => exact Or.inr (by dsimp [c]; nlinarith [mul_le_mul_of_nonneg_right h ht])
      · exact Or.inl (by simp))
  rw [intervalIntegral.integral_const_mul, show 2*D*t+D*log 4-B = L+ -t by linarith,
      show -(2*t)/2 = -t by ring, exp_add] at e
  have eq : (D*(2*L+log 4)-B)/(2*D+1) = L+ -t := by
    apply (div_eq_iff (by positivity : 2*D+1 ≠ 0)).mpr
    linarith
  rw [eq, exp_add]
  apply le_of_mul_le_mul_left _ hc
  refine e.trans ?_
  have hl := mul_le_mul_of_nonneg_right hsize (mul_nonneg hlog (exp_pos (-t)).le)
  unfold c
  linarith

end PrimeWindow
end

/-! A matching schedule on a single window. Activate only aligned gates until
a switching time. Use pairs of additional nearly equal frequencies with
opposite phases afterwards. The phases are fixed throughout. -/
noncomputable section
open Real Set MeasureTheory
namespace PrimeWindow

def aligned (w : ℕ → ℝ) (d : ℕ) (x : ℝ) :=
  ∏ i ∈ Finset.range d, sin (w i*x)^2

def pairs (u v : ℕ → ℝ) (n : ℕ) (x : ℝ) :=
  ∏ i ∈ Finset.range n, cos (u i*x)^2 * sin (v i*x)^2

theorem pair_bound {a b : ℝ} (h : |b-a| ≤ 1/5) :
    cos a ^ 2 * sin b ^ 2 ≤ 9/25 := by
  have hh := abs_le.mp ((abs_sin_le_abs (x := b-a)).trans h)
  have hl := abs_le.mp (abs_sin_le_one (b+a))
  rw [sin_sub] at hh
  rw [sin_add] at hl
  have hp : -3/5 ≤ cos a * sin b := by linarith
  have hq : cos a * sin b ≤ 3/5 := by linarith
  rw [← mul_pow]
  nlinarith

theorem pairs_bound (u v : ℕ → ℝ) (n : ℕ) {x : ℝ}
    (h : ∀ i ∈ Finset.range n, |v i*x-u i*x| ≤ 1/5) :
    pairs u v n x ≤ (9/25 : ℝ)^n := by
  unfold pairs
  have hh := Finset.prod_le_prod₀ (s := Finset.range n)
    (fun i _ => mul_nonneg (sq_nonneg (cos (u i*x))) (sq_nonneg (sin (v i*x))))
    (fun i hi => pair_bound (h i hi))
  simpa only [Finset.prod_const, Finset.card_range] using hh

theorem aligned_bound (w : ℕ → ℝ) (d : ℕ) {x h : ℝ} (hx : x ∈ Icc 0 h) :
    aligned w d x ≤ (∏ i ∈ Finset.range d, (w i)^2) * (h^2)^d := by
  unfold aligned
  have hi (i : ℕ) : sin (w i*x)^2 ≤ (w i)^2*h^2 := by
    refine sin_sq_le_sq.trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith [hx.1, hx.2]) (sq_nonneg _)
  have hh := Finset.prod_le_prod₀ (s := Finset.range d)
    (fun i _ => sq_nonneg (sin (w i*x))) (fun i _ => hi i)
  simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] using hh

/-- The target M is an integrated increment. Conditions pay half of M for
each piece at the initial cut h. If the all-aligned window gives enough
progress, some later cut hits M exactly. -/
theorem exact_switch (w u v : ℕ → ℝ) (d n : ℕ) {P h M : ℝ}
    (hh : 0 ≤ h) (hp : h ≤ P)
    (phase : ∀ x ∈ Icc h P, ∀ i ∈ Finset.range n, |v i*x-u i*x| ≤ 1/5)
    (early : (∏ i ∈ Finset.range d, (w i)^2) * h^(2*d+1) ≤ M/2)
    (late : P * (9/25)^n ≤ M/2)
    (reachable : M ≤ ∫ x in (0:ℝ)..P, aligned w d x) :
    ∃ t ∈ Icc h P, (∫ x in (0:ℝ)..t, aligned w d x) +
      (∫ x in t..P, pairs u v n x) = M := by
  have ha : Continuous (aligned w d) := by unfold aligned; fun_prop
  have hb : Continuous (pairs u v n) := by unfold pairs; fun_prop
  have lo := intervalIntegral.integral_mono_on (μ := volume) hh (ha.intervalIntegrable 0 h)
    intervalIntegrable_const (fun x hx => aligned_bound w d hx)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at lo
  have hi := intervalIntegral.integral_mono_on (μ := volume) hp (hb.intervalIntegrable h P)
    intervalIntegrable_const (fun x hx => pairs_bound u v n (phase x hx))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  rw [pow_succ, pow_mul] at early
  let f := fun t : ℝ => (∫ x in (0:ℝ)..t, aligned w d x) -
    (∫ x in P..t, pairs u v n x)
  have hc : Continuous f := (intervalIntegral.continuous_primitive
    (fun a b => ha.intervalIntegrable a b) 0).sub
      (intervalIntegral.continuous_primitive (fun a b => hb.intervalIntegrable a b) P)
  have hl : f h ≤ M := by
    unfold f
    rw [intervalIntegral.integral_symm h P]
    linarith [mul_nonneg hh (by positivity : (0:ℝ) ≤ (9/25)^n)]
  have hr : M ≤ f P := by simpa [f] using reachable
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hp hc.continuousOn (show M ∈ Icc (f h) (f P) from ⟨hl,hr⟩)
  refine ⟨t,ht,?_⟩
  rw [intervalIntegral.integral_symm P t, ← sub_eq_add_neg]
  exact he


/-- For exponentially shrinking cycle increments and sufficiently slow pool
growth, the total motion spent at or below a fixed count is finite. -/
theorem finite_low_time (w b : ℕ → ℝ) (A : ℝ → Finset ℕ) (U : ℕ → Finset ℕ)
    {D P C r : ℝ} (hD : 0 ≤ D) (hP : 0 < P) (hr : r < P/(2*D+1))
    (hw : ∀ i, 0 < w i)
    (hA : ∀ n : ℕ, ∀ x ∈ Icc (n*P) (n*P+P), A x ⊆ U n)
    (size : ∀ n : ℕ, P+poolTime w (U n) P * log 4 ≤ C * exp (n*r))
    (hf : ∀ n : ℕ, IntervalIntegrable (fun x => value w b (A x) x) volume (n*P) (n*P+P))
    (mass : ∀ n : ℕ, (∫ x in n*P..n*P+P, value w b (A x) x) ≤ P * exp (-(n*P)))
    (hi : ∀ n : ℕ, IntervalIntegrable (low A D) volume (n*P) (n*P+P)) :
    Summable (fun n : ℕ => ∫ x in n*P..n*P+P, low A D x) := by
  refine Summable.of_nonneg_of_le (fun n =>
    intervalIntegral.integral_nonneg (by linarith) (fun x _ => by unfold low; split <;> norm_num))
    ?_ ((summable_geometric_of_lt_one (exp_pos (r-P/(2*D+1))).le
      (exp_lt_one_iff.mpr (by linarith))).mul_left C)
  intro n
  have h := low_time w b (U n) hP (fun i _ => hw i) A (hA n) (hf n) (mass n)
    hD (by positivity) (hi n)
  refine (h.trans (mul_le_mul_of_nonneg_right (size n) (exp_pos _).le)).trans ?_
  rw [mul_assoc, ← exp_add, ← exp_nat_mul]
  exact le_of_eq (by ring_nf)

end PrimeWindow
end

#print axioms PrimeWindow.phase_gate
#print axioms PrimeWindow.nonneg_loss
#print axioms PrimeWindow.integrable_loss
#print axioms PrimeWindow.period_loss
#print axioms PrimeWindow.mean_loss
#print axioms PrimeWindow.cover_loss
#print axioms PrimeWindow.affine_integrable
#print axioms PrimeWindow.one_window
#print axioms PrimeWindow.positive_ae
#print axioms PrimeWindow.subset_gate
#print axioms PrimeWindow.tangent
#print axioms PrimeWindow.recruitment
#print axioms PrimeWindow.union_bound
#print axioms PrimeWindow.excess_int
#print axioms PrimeWindow.cap
#print axioms PrimeWindow.concurrent
#print axioms PrimeWindow.finite_pool
#print axioms PrimeWindow.compact_obstruction
#print axioms PrimeWindow.compress
#print axioms PrimeWindow.off_peak
#print axioms PrimeWindow.full_int
#print axioms PrimeWindow.half_tail
#print axioms PrimeWindow.reflect_integral
#print axioms PrimeWindow.period_tail
#print axioms PrimeWindow.window_tail
#print axioms PrimeWindow.deficit
#print axioms PrimeWindow.participation
#print axioms PrimeWindow.low_time
#print axioms PrimeWindow.low_fraction
#print axioms PrimeWindow.pair_bound
#print axioms PrimeWindow.pairs_bound
#print axioms PrimeWindow.aligned_bound
#print axioms PrimeWindow.exact_switch
#print axioms PrimeWindow.finite_low_time
