import Unification.Primes
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Two limits of a prime oscillator bath

A fixed probability distribution over countably many frequencies has
arbitrarily late near-returns. A different limit gives decay. Prepare
equal weights on the prime occupation vectors of 1 through N, subtract
the common reference energy log N, then take N to infinity before time.
The resulting survival probability is 1 / (1 + t²). The underlying
rotation is invertible. Neither limit assigns heat to projection.
-/

noncomputable section
namespace HilbertSpine.Bath

open Filter MeasureTheory Set Unification.Primes
open scoped Topology

def rotor (t a : ℝ) : ℂ := Complex.exp (((-(t * a) : ℝ) : ℂ) * Complex.I)

theorem rotor_norm (t a : ℝ) : ‖rotor t a‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- On any frequency space the inverse multiplies by the opposite phase. -/
theorem reverse (t a : ℝ) (z : ℂ) : rotor (-t) a * (rotor t a * z) = z := by
  rw [← mul_assoc, rotor, rotor, ← Complex.exp_add]
  push_cast
  rw [show -(-(t : ℂ) * a) * Complex.I + -((t : ℂ) * a) * Complex.I = 0 by ring,
    Complex.exp_zero, one_mul]

/-- With unit initial amplitude, the whole retains its unit norm. -/
theorem whole (t : ℝ) :
    (∫ x in Ioc (0 : ℝ) 1, ‖rotor t (Real.log x)‖ ^ 2) = 1 := by
  simp [rotor_norm]

/-- Compactness of the countable torus gives a common sequence of late
times. Each coordinate has its own convergence rate. -/
theorem phase_recurrence {ι : Type} [Countable ι] (a : ι → ℝ) :
    ∃ τ : ℕ → ℝ, Tendsto τ atTop atTop ∧
      ∀ i, Tendsto (fun n => rotor (τ n) (a i)) atTop (𝓝 1) := by
  let x : ℕ → (ι → Circle) := fun n i => Circle.exp (-((n : ℝ) * a i))
  obtain ⟨z, φ, hφ, hφlim⟩ := CompactSpace.tendsto_subseq x
  let τ : ℕ → ℝ := fun n => (φ (φ n + n) : ℝ) - (φ n : ℝ)
  have hτ : Tendsto τ atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    apply le_sub_iff_add_le.mpr
    exact_mod_cast (by rw [add_comm]; exact hφ.id_le (φ n + n) : n + φ n ≤ φ (φ n + n))
  refine ⟨τ, hτ, ?_⟩
  intro i
  have harg : Tendsto (fun n => φ n + n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n (φ n)) tendsto_id
  have hright : Tendsto (fun n => x (φ n) i) atTop (𝓝 (z i)) :=
    (tendsto_pi_nhds.mp hφlim) i
  have hleft : Tendsto (fun n => x (φ (φ n + n)) i) atTop (𝓝 (z i)) := hright.comp harg
  have hc : Tendsto (fun n => Circle.exp (-(τ n * a i))) atTop (𝓝 1) := by
    have hq : Tendsto (fun n => x (φ (φ n + n)) i / x (φ n) i) atTop (𝓝 1) := by
      simpa using hleft.div' hright
    refine hq.congr' (Eventually.of_forall fun n => ?_)
    unfold x τ
    rw [← Circle.exp_sub]
    congr 1
    ring
  have hcoe : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
  exact (hcoe.tendsto 1).comp hc

def amplitude {ι : Type} (a w : ι → ℝ) (t : ℝ) : ℂ :=
  ∑' i, (w i : ℂ) * rotor t (a i)

/-- A fixed normalized countable pure-point law returns arbitrarily
close to its starting probability, even with infinite support. -/
theorem amplitude_recurrence {ι : Type} [Countable ι] (a w : ι → ℝ)
    (hw : HasSum w 1) (hp : ∀ i, 0 ≤ w i) :
    ∃ τ : ℕ → ℝ, Tendsto τ atTop atTop ∧
      Tendsto (fun n => ‖amplitude a w (τ n)‖ ^ 2) atTop (𝓝 1) := by
  obtain ⟨τ, hτ, hphase⟩ := phase_recurrence a
  refine ⟨τ, hτ, ?_⟩
  have hampl : Tendsto (fun n => amplitude a w (τ n)) atTop (𝓝 (1 : ℂ)) := by
    have hsum : (∑' i, (w i : ℂ)) = 1 := by rw [← Complex.ofReal_tsum, hw.tsum_eq, Complex.ofReal_one]
    rw [← hsum]
    refine tendsto_tsum_of_dominated_convergence
      (f := fun n i => (w i : ℂ) * rotor (τ n) (a i)) hw.summable ?_ ?_
    · intro i
      simpa using (hphase i).const_mul (w i : ℂ)
    · exact Eventually.of_forall fun n i => by
        rw [norm_mul, rotor_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp i)]
  simpa using hampl.norm.pow 2

theorem prime_nondecay (w : Nat.Primes → ℝ) (hw : HasSum w 1) (hp : ∀ i, 0 ≤ w i) :
    ¬ Tendsto (fun t => ‖amplitude modeEnergy w t‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨τ, ht, h⟩ := amplitude_recurrence modeEnergy w hw hp
  exact fun hz => one_ne_zero (tendsto_nhds_unique h (hz.comp ht))

/-- Exact right-endpoint quadrature for the step approximant. Each cell
is left open so the ceiling picks its right endpoint. -/
theorem right_grid (f : ℝ → ℂ) {N : ℕ} (hN : 0 < N) :
    (∫ x in Ioc (0 : ℝ) 1, f ((⌈x * (N : ℝ)⌉₊ : ℝ) / (N : ℝ))) =
      (N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, f (((j : ℝ) + 1) / (N : ℝ)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  let a (j : ℕ) := (j : ℝ) / (N : ℝ)
  let g (x : ℝ) := f ((⌈x * (N : ℝ)⌉₊ : ℝ) / (N : ℝ))
  have cell (j : ℕ) : g =ᵐ[volume.restrict (uIoc (a j) (a (j+1)))]
      (fun _ => f (((j : ℝ) + 1) / (N : ℝ))) := by
    have hle : a j ≤ a (j+1) := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hn.le
    rw [uIoc_of_le hle]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hceil : ⌈x * (N : ℝ)⌉₊ = j + 1 := by
      rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _), Nat.succ_sub_one]
      exact ⟨(div_lt_iff₀ hn).mp hx.1, (le_div_iff₀ hn).mp hx.2⟩
    simp only [g, hceil, Nat.cast_add, Nat.cast_one]
  have hint (j : ℕ) (_ : j < N) : IntervalIntegrable g volume (a j) (a (j+1)) :=
    (intervalIntegrable_congr_ae (cell j)).mpr intervalIntegrable_const
  have hs := intervalIntegral.sum_integral_adjacent_intervals (n := N) hint
  have ha : a N = 1 := div_self hn.ne'
  have hz : a 0 = 0 := by simp [a]
  rw [ha, hz, intervalIntegral.integral_of_le zero_le_one] at hs
  rw [← hs, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_congr_ae_restrict (cell j), intervalIntegral.integral_const]
  have hd : a (j+1) - a j = (N : ℝ)⁻¹ := by
    simp only [a, Nat.cast_add, Nat.cast_one, ← sub_div, add_sub_cancel_left, one_div]
  rw [hd, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]

/-- Equal weights on all factorizations of the positive integers up to N.
Subtracting a common energy only rotates the survival amplitude. -/
def occupied (N : ℕ) (t : ℝ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ j ∈ Finset.range N,
    rotor t (gasEnergy (primeFactorization ⟨j+1, Nat.succ_pos j⟩) - Real.log N)

def grid (N : ℕ) (x : ℝ) := (⌈x * (N : ℝ)⌉₊ : ℝ) / (N : ℝ)

set_option maxHeartbeats 800000 in
theorem occupied_integral {N : ℕ} (hN : 0 < N) (t : ℝ) :
    occupied N t = ∫ x in Ioc (0 : ℝ) 1, rotor t (Real.log (grid N x)) := by
  rw [show (∫ x in Ioc (0 : ℝ) 1, rotor t (Real.log (grid N x))) =
    _ from right_grid (fun y => rotor t (Real.log y)) hN]
  unfold occupied
  apply congrArg (fun z : ℂ => (N : ℂ)⁻¹ * z)
  apply Finset.sum_congr rfl
  intro j _
  have hj : (0 : ℝ) < j + 1 := by positivity
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have he := gasEnergy_factorization ⟨j+1, Nat.succ_pos j⟩
  change _ = Real.log (((j+1 : ℕ) : ℝ)) at he
  rw [Nat.cast_add, Nat.cast_one] at he
  exact congrArg (rotor t) ((congrArg (fun y => y - Real.log N) he).trans
    (Real.log_div hj.ne' hn.ne').symm)

set_option maxHeartbeats 1000000 in
/-- Joint convergence along any cutoff sequence tending to infinity
and any sequence of observation times tending to a finite time. -/
theorem occupied_limit {N : ℕ → ℕ} {s : ℕ → ℝ} {t : ℝ}
    (hN : Tendsto N atTop atTop) (hs : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun n => occupied (N n) (s n)) atTop
      (𝓝 (∫ x in Ioc (0 : ℝ) 1, rotor t (Real.log x))) := by
  let F (n : ℕ) (x : ℝ) := rotor (s n) (Real.log (grid (N n) x))
  have h : Tendsto (fun n => ∫ x in Ioc (0 : ℝ) 1, F n x) atTop
      (𝓝 (∫ x in Ioc (0 : ℝ) 1, rotor t (Real.log x))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · intro n
      have hm : Measurable (grid (N n)) :=
        (measurable_of_countable (fun k : ℕ => (k : ℝ) / (N n : ℝ))).comp
          (measurable_id.mul_const (N n : ℝ)).nat_ceil
      unfold F rotor
      exact (by fun_prop : Measurable (fun x => Complex.exp
        (((-(s n * Real.log (grid (N n) x)) : ℝ) : ℂ) * Complex.I))).aestronglyMeasurable
    · exact integrableOn_const (by simp)
    · intro n
      exact Eventually.of_forall fun x => (rotor_norm _ _).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hg : Tendsto (fun n => grid (N n) x) atTop (𝓝 x) :=
        (tendsto_nat_ceil_mul_div_atTop hx.1.le).comp (tendsto_natCast_atTop_atTop.comp hN)
      exact (((hs.mul (hg.log hx.1.ne')).neg.ofReal).mul_const Complex.I).cexp
  exact h.congr' ((hN.eventually (eventually_gt_atTop 0)).mono fun n hn =>
    (occupied_integral hn (s n)).symm)

/-- The limiting amplitude is the Mellin integral of a uniform coordinate. -/
theorem evaluate (t : ℝ) :
    (∫ x in Ioc (0 : ℝ) 1, rotor t (Real.log x)) = (-(t : ℂ) * Complex.I + 1)⁻¹ := by
  let r := -(t : ℂ) * Complex.I
  have hr : -1 < r.re := by simp [r]
  have hn : r + 1 ≠ 0 := by
    intro he
    have he' := congrArg Complex.re he
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at he'
    linarith
  calc
    _ = ∫ x in Ioc (0 : ℝ) 1, (x : ℂ) ^ r := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      change rotor t (Real.log x) = (x : ℂ) ^ r
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.1.ne'),
        ← Complex.ofReal_log hx.1.le]
      unfold rotor r
      push_cast
      congr 1
      ring
    _ = _ := by
      rw [← intervalIntegral.integral_of_le zero_le_one, integral_cpow (Or.inl hr),
        Complex.ofReal_one, Complex.ofReal_zero, Complex.one_cpow, Complex.zero_cpow hn,
        sub_zero, one_div]

/-- Probability of return to the initial ray after the cutoff is removed. -/
theorem survival (t : ℝ) :
    Tendsto (fun N => ‖occupied N t‖ ^ 2) atTop (𝓝 ((1 + t^2)⁻¹)) := by
  have h := (occupied_limit (N := id) (s := fun _ => t) tendsto_id tendsto_const_nhds).norm.pow 2
  rw [evaluate, norm_inv, inv_pow, Complex.sq_norm, Complex.normSq_apply] at h
  simpa [sq] using h

/-- Once away from zero, returns above a fixed threshold strictly greater
than the limiting value at a must escape every bounded time window.
This uses the changing preparations. No such conclusion follows just
from adding frequencies to a fixed summable distribution. -/
theorem late_returns {s : ℕ → ℝ} {a r : ℝ} (ha : 0 < a) (hr : (1 + a^2)⁻¹ < r)
    (hs : ∀ n, a ≤ s n) (hh : ∀ᶠ n in atTop, r ≤ ‖occupied n (s n)‖ ^ 2) :
    Tendsto s atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  by_contra h
  have hf : ∃ᶠ n in atTop, s n ∈ Icc a b :=
    (not_eventually.mp h).mono fun n hn => ⟨hs n, (lt_of_not_ge hn).le⟩
  obtain ⟨t, ht, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq' (x := s) hf
  have hv := (occupied_limit hφ.tendsto_atTop hlim).norm.pow 2
  rw [evaluate, norm_inv, inv_pow, Complex.sq_norm, Complex.normSq_apply] at hv
  have hl : r ≤ (1 + t^2)⁻¹ := by
    have he := ge_of_tendsto hv (hφ.tendsto_atTop.eventually hh)
    simpa [sq] using he
  have hm : (1 + t^2)⁻¹ ≤ (1 + a^2)⁻¹ :=
    inv_anti₀ (by positivity) (by nlinarith [ht.1])
  exact (not_le.mpr hr) (hl.trans hm)

theorem decay : Tendsto (fun t : ℝ => (1 + t^2)⁻¹) atTop (𝓝 0) :=
  (show Tendsto (fun t : ℝ => 1 + t^2) atTop atTop from
    tendsto_atTop_mono (fun t => le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1))
      (tendsto_pow_atTop (by decide : 2 ≠ 0))).inv_tendsto_atTop

/-- Every finite occupation cutoff still recurs. The times can depend on N. -/
theorem occupied_recurrence {N : ℕ} (hN : 0 < N) :
    ∃ τ : ℕ → ℝ, Tendsto τ atTop atTop ∧
      Tendsto (fun n => ‖occupied N (τ n)‖ ^ 2) atTop (𝓝 1) := by
  let a (j : ℕ) := gasEnergy (primeFactorization ⟨j+1, Nat.succ_pos j⟩) - Real.log N
  obtain ⟨τ, ht, h⟩ := phase_recurrence a
  refine ⟨τ, ht, ?_⟩
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hc : Tendsto (fun n => occupied N (τ n)) atTop (𝓝 1) := by
    have hs : Tendsto (fun n => ∑ j ∈ Finset.range N, rotor (τ n) (a j)) atTop
        (𝓝 (∑ _j ∈ Finset.range N, (1 : ℂ))) := tendsto_finsetSum _ fun j _ => h j
    simpa [occupied, a, hn] using hs.const_mul (N : ℂ)⁻¹
  simpa using hc.norm.pow 2

/-- The unsampled cut has a continuous, time-symmetric signal. -/
def signal (t : ℝ) := (1 + t^2)⁻¹

theorem smooth_cut : Continuous signal ∧ ∀ t, signal (-t) = signal t := by
  constructor
  · exact (continuous_const.add (continuous_id.pow 2)).inv₀ fun t => by
      change (1 : ℝ) + t ^ 2 ≠ 0
      positivity
  · intro t
    simp [signal]

/-- The half-power detector bins the continuous observable. -/
def detector (t : ℝ) : ℝ := if 1 / 2 ≤ signal t then 1 else 0

theorem detector_jump : ¬ ContinuousAt detector 1 ∧ ∀ t, detector (-t) = detector t := by
  constructor
  · intro hc
    obtain ⟨d, hd, h⟩ := Metric.continuousAt_iff.mp hc (1/2) (by norm_num)
    have hx : dist (1 + d/2) (1 : ℝ) < d := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
      linarith
    have hlt : signal (1 + d/2) < 1/2 := by
      rw [signal, inv_eq_one_div]
      apply one_div_lt_one_div_of_lt (by norm_num)
      nlinarith [sq_nonneg d]
    have hone : detector 1 = 1 := by norm_num [detector, signal]
    have hz : detector (1 + d/2) = 0 := ite_eq_right (not_le.mpr hlt)
    have he := h hx
    rw [hz, hone] at he
    norm_num [Real.dist_eq] at he
  · intro t
    rw [detector, detector, smooth_cut.2]


/-- Relative to the chosen common reference, the imaginary quadrature
retains precisely the signed factor lost by taking the squared norm. -/
def quadrature (t : ℝ) := (∫ x in Ioc (0 : ℝ) 1, rotor t (Real.log x)).im

theorem quadrature_eq (t : ℝ) : quadrature t = t * signal t := by
  have hn : (1 : ℝ) + t^2 ≠ 0 := by positivity
  have hc : ((1 + t^2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  have h : (-(t : ℂ) * Complex.I + 1)⁻¹ =
      (1 + (t : ℂ) * Complex.I) / ((1 + t^2 : ℝ) : ℂ) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← mul_div_assoc, div_eq_iff hc, one_mul]
    push_cast
    linear_combination -(t : ℂ)^2 * Complex.I_sq
  rw [quadrature, evaluate, h, Complex.div_ofReal_im]
  simp [signal, div_eq_mul_inv]

/-- A phase-sensitive readout predicts the instantaneous slope. -/
theorem phase_slope (t : ℝ) :
    HasDerivAt signal (-2 * signal t * quadrature t) t := by
  rw [quadrature_eq]
  unfold signal
  have hn : (1 : ℝ) + t^2 ≠ 0 := by positivity
  convert (((hasDerivAt_id' t).pow 2).const_add 1).inv hn using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- No autonomous scalar law assigns this slope to the intensity alone
on both sides of the preparation, even for a discontinuous predictor. -/
theorem no_scalar_law : ¬ ∃ f : ℝ → ℝ, ∀ t, deriv signal t = f (signal t) := by
  rintro ⟨f, h⟩
  have he : deriv signal (-1) = deriv signal 1 := by rw [h, h, smooth_cut.2]
  rw [(phase_slope _).deriv, (phase_slope _).deriv, quadrature_eq, quadrature_eq] at he
  norm_num [signal] at he

end HilbertSpine.Bath

#print axioms HilbertSpine.Bath.rotor_norm
#print axioms HilbertSpine.Bath.reverse
#print axioms HilbertSpine.Bath.whole
#print axioms HilbertSpine.Bath.phase_recurrence
#print axioms HilbertSpine.Bath.amplitude_recurrence
#print axioms HilbertSpine.Bath.prime_nondecay
#print axioms HilbertSpine.Bath.right_grid
#print axioms HilbertSpine.Bath.occupied_integral
#print axioms HilbertSpine.Bath.occupied_limit
#print axioms HilbertSpine.Bath.evaluate
#print axioms HilbertSpine.Bath.survival
#print axioms HilbertSpine.Bath.decay
#print axioms HilbertSpine.Bath.occupied_recurrence
#print axioms HilbertSpine.Bath.smooth_cut
#print axioms HilbertSpine.Bath.detector_jump
#print axioms HilbertSpine.Bath.late_returns
#print axioms HilbertSpine.Bath.quadrature_eq
#print axioms HilbertSpine.Bath.phase_slope
#print axioms HilbertSpine.Bath.no_scalar_law
