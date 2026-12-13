import Unification.HilbertHydrodynamics.PrimePotential
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The force from the finite prime potential

Differentiate the modulus of the actual occupation sum. The derivative
of each phase is bounded by the absolute log frequency. The common
integrable envelope on the unit interval survives every cutoff.
Only the potential and spatial lag are specified. No force channel
or choice of common phase is needed.
-/

noncomputable section
namespace HilbertSpine.PrimeForce

open Filter Set MeasureTheory Bath PhasePotential PrimePotential
open scoped Topology

def wave (q : ℝ → ℝ) (t : ℝ) :=
  ∫ x in Ioc (0 : ℝ) 1, rotor t (Real.log (q x))

def tangent (t y : ℝ) : ℂ :=
  rotor t (Real.log y) * ((-Real.log y : ℝ) : ℂ) * Complex.I

def velocity (q : ℝ → ℝ) (t : ℝ) :=
  ∫ x in Ioc (0 : ℝ) 1, tangent t (q x)

private theorem tangent_norm (t y : ℝ) : ‖tangent t y‖ = |Real.log y| := by
  simp [tangent, rotor_norm]

private theorem tangent_deriv (t y : ℝ) :
    HasDerivAt (fun s => rotor s (Real.log y)) (tangent t y) t := by
  simpa only [rotor, tangent, one_mul, Pi.neg_apply, mul_assoc] using!
    ((((hasDerivAt_id' t).mul_const (Real.log y)).neg.ofReal_comp).mul_const Complex.I).cexp

private theorem envelope :
    Integrable (fun x : ℝ => |Real.log x|) (volume.restrict (Ioc (0 : ℝ) 1)) := by
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    intervalIntegral.intervalIntegrable_log'.abs

private theorem grid_meas (N : ℕ) : Measurable (grid N) :=
  (measurable_of_countable (fun k : ℕ => (k : ℝ) / (N : ℝ))).comp
    (measurable_id.mul_const (N : ℝ)).nat_ceil

private theorem grid_bound (N : ℕ) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    |Real.log (grid N x)| ≤ |Real.log x| := by
  by_cases hn : N = 0
  · simp [grid, hn]
  have hp : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hl : x ≤ grid N x := (le_div_iff₀ hp).mpr (Nat.le_ceil _)
  have hu : grid N x ≤ 1 := by
    rw [grid, div_le_iff₀ hp, one_mul]
    exact_mod_cast (Nat.ceil_le.mpr (mul_le_of_le_one_left hp.le hx.2) :
      ⌈x * (N : ℝ)⌉₊ ≤ N)
  rw [abs_of_nonpos (Real.log_nonpos (hx.1.le.trans hl) hu),
    abs_of_nonpos (Real.log_nonpos hx.1.le hx.2)]
  exact neg_le_neg (Real.log_le_log hx.1 hl)

private theorem wave_deriv {q : ℝ → ℝ} (hm : Measurable q)
    (hb : ∀ x ∈ Ioc (0 : ℝ) 1, |Real.log (q x)| ≤ |Real.log x|) (t : ℝ) :
    HasDerivAt (wave q) (velocity q t) t := by
  have hm' (s : ℝ) : Measurable (fun x => rotor s (Real.log (q x))) := by
    unfold rotor
    fun_prop
  have hi : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    integrableOn_const (by simp)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => rotor s (Real.log (q x))) (F' := fun s x => tangent s (q x))
    (x₀ := t) (s := univ) univ_mem (Eventually.of_forall fun s => (hm' s).aestronglyMeasurable)
    (hi.mono' (hm' t).aestronglyMeasurable
      (Eventually.of_forall fun x => (rotor_norm _ _).le)) ?_ ?_ envelope ?_).2
  · apply Measurable.aestronglyMeasurable
    unfold tangent rotor
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx s _
    exact (tangent_norm _ _).le.trans (hb x hx)
  · exact Eventually.of_forall fun x s _ => tangent_deriv s (q x)

theorem occupied_deriv {N : ℕ} (hn : 0 < N) (t : ℝ) :
    HasDerivAt (occupied N) (velocity (grid N) t) t := by
  rw [show occupied N = wave (grid N) from funext (occupied_integral hn)]
  exact wave_deriv (grid_meas N) (fun _ hx => grid_bound N hx) t

theorem velocity_limit {N : ℕ → ℕ} {s : ℕ → ℝ} {t : ℝ}
    (hN : Tendsto N atTop atTop) (hs : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun n => velocity (grid (N n)) (s n)) atTop (𝓝 (velocity id t)) := by
  unfold velocity
  apply tendsto_integral_of_dominated_convergence (fun x : ℝ => |Real.log x|)
  · intro n
    have hm := grid_meas (N n)
    apply Measurable.aestronglyMeasurable
    unfold tangent rotor
    fun_prop
  · exact envelope
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (tangent_norm _ _).le.trans (grid_bound _ hx)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hg : Tendsto (fun n => grid (N n) x) atTop (𝓝 x) :=
      (tendsto_nat_ceil_mul_div_atTop hx.1.le).comp (tendsto_natCast_atTop_atTop.comp hN)
    have hl := hg.log hx.1.ne'
    exact (((((hs.mul hl).neg.ofReal).mul_const Complex.I).cexp).mul
      hl.neg.ofReal).mul_const Complex.I

/-- The true finite potential and its force. We use the force at points of
differentiability only. Lean assigns a default derivative at other points. -/
def pot (μ a : ℝ) (N : ℕ) (r : ℝ) := readPotential μ a (occupied N (r/a))

def force (μ a : ℝ) (N : ℕ) (r : ℝ) := -deriv (pot μ a N) r

/-- An arbitrary common phase, including one varying with radius, drops out
before differentiation. -/
theorem gauge (μ a : ℝ) (N : ℕ) (θ : ℝ → ℝ) :
    (fun r => readPotential μ a (rotor (θ r) 1 * occupied N (r/a))) = pot μ a N := by
  funext r
  simp only [readPotential, norm_mul, rotor_norm, one_mul, pot]

def slope (z v : ℂ) := 2 * inner ℝ z v / (2 * ‖z‖)

private theorem slope_limit {z v : ℂ} {Z V : ℕ → ℂ}
    (hz : Tendsto Z atTop (𝓝 z)) (hv : Tendsto V atTop (𝓝 v)) (hn : z ≠ 0) :
    Tendsto (fun n => slope (Z n) (V n)) atTop (𝓝 (slope z v)) := by
  have hi : Tendsto (fun n => inner ℝ (Z n) (V n)) atTop (𝓝 (inner ℝ z v)) :=
    (hz.inner hv)
  exact (hi.const_mul 2).div (hz.norm.const_mul 2)
    (mul_ne_zero (by norm_num) (norm_ne_zero_iff.mpr hn))

private theorem potential_deriv (μ a r : ℝ) {f : ℝ → ℂ} {v : ℂ}
    (hd : HasDerivAt f v (r/a)) (hn : f (r/a) ≠ 0) :
    HasDerivAt (fun x => readPotential μ a (f (x/a)))
      (-(μ * slope (f (r/a)) v / a^2)) r := by
  have hn' : ‖f (r/a)‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)
  have hs : HasDerivAt (fun t => ‖f t‖) (slope (f (r/a)) v) (r/a) := by
    simpa only [slope, Real.sqrt_sq (norm_nonneg _)] using hd.norm_sq.sqrt hn'
  have he : -(μ * slope (f (r/a)) v / a^2) =
      -μ * (slope (f (r/a)) v * (1/a)) / a := by
    simp only [div_eq_mul_inv, inv_pow]
    ring
  rw [he]
  exact ((hs.comp r ((hasDerivAt_id' r).div_const a)).const_mul (-μ)).div_const a

theorem force_eq (μ a r : ℝ) {N : ℕ} (hN : 0 < N) (hn : occupied N (r/a) ≠ 0) :
    DifferentiableAt ℝ (pot μ a N) r ∧
    force μ a N r = μ * slope (occupied N (r/a)) (velocity (grid N) (r/a)) / a^2 := by
  have h := potential_deriv μ a r (occupied_deriv hN _) hn
  exact ⟨h.differentiableAt, (congrArg Neg.neg h.deriv).trans (neg_neg _)⟩

private theorem wave_ne (t : ℝ) : wave id t ≠ 0 := by
  change (∫ x in Ioc (0 : ℝ) 1, rotor t (Real.log x)) ≠ 0
  rw [evaluate]
  apply inv_ne_zero
  intro h
  have hr := congrArg Complex.re h
  simp at hr

private theorem limiting_potential (μ : ℝ) {a : ℝ} (ha : 0 < a) :
    (fun r => readPotential μ a (wave id (r/a))) = potential μ a := by
  funext r
  have hz : Tendsto (fun N => occupied N (r/a)) atTop (𝓝 (wave id (r/a))) :=
    occupied_limit (N := id) (s := fun _ => r/a) tendsto_id tendsto_const_nhds
  exact tendsto_nhds_unique ((hz.norm.const_mul (-μ)).div_const a)
    (decode μ ha (N := id) (s := fun _ => r) tendsto_id tendsto_const_nhds).fst_nhds

theorem force_limit (μ : ℝ) {a r : ℝ} (ha : 0 < a)
    {N : ℕ → ℕ} {s : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) (hs : Tendsto s atTop (𝓝 r)) :
    (∀ᶠ n in atTop, DifferentiableAt ℝ (pot μ a (N n)) (s n)) ∧
    Tendsto (fun n => force μ a (N n) (s n)) atTop (𝓝 (field μ a r)) := by
  have hz : Tendsto (fun n => occupied (N n) (s n / a)) atTop (𝓝 (wave id (r/a))) :=
    occupied_limit hN (hs.div_const a)
  have hv := velocity_limit hN (hs.div_const a)
  have he := (hN.eventually (eventually_gt_atTop 0)).and
    (hz.eventually_ne (wave_ne _))
  refine ⟨he.mono fun n h => (force_eq μ a (s n) h.1 h.2).1, ?_⟩
  have hd := wave_deriv measurable_id (fun _ _ => le_rfl) (r/a)
  have h := potential_deriv μ a r hd (wave_ne _)
  rw [limiting_potential μ ha] at h
  have hid := neg_injective (h.unique (attraction μ (by positivity : 0 < a^2 + r^2)))
  rw [← hid]
  refine (((slope_limit hz hv (wave_ne _)).const_mul μ).div_const (a^2)).congr' ?_
  exact he.mono fun n h => (force_eq μ a (s n) h.1 h.2).2.symm

/-- For a fixed finite bath we can revisit a chosen lag together with
its slope. This is stronger than return of the squared amplitude. -/
theorem shifted_return (N : ℕ) (t : ℝ) (hN : 0 < N) :
    ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧
      Tendsto (fun k => occupied N (s k)) atTop (𝓝 (occupied N t)) ∧
      Tendsto (fun k => velocity (grid N) (s k)) atTop (𝓝 (velocity (grid N) t)) := by
  obtain ⟨τ, ht, hh⟩ := phase_recurrence (fun j : ℕ => Real.log ((j : ℝ) / N))
  let s := fun k => τ k + t
  have hr (x : ℝ) : Tendsto (fun k => rotor (s k) (Real.log (grid N x)))
      atTop (𝓝 (rotor t (Real.log (grid N x)))) := by
    have h : Tendsto (fun k => rotor (τ k) (Real.log (grid N x))) atTop (𝓝 1) :=
      hh ⌈x * (N : ℝ)⌉₊
    have h' := h.mul_const (rotor t (Real.log (grid N x)))
    rw [one_mul] at h'
    refine h'.congr' (Eventually.of_forall fun k => ?_)
    unfold s rotor
    rw [← Complex.exp_add]
    push_cast
    congr 1
    ring
  refine ⟨s, tendsto_atTop_add_const_right _ t ht, ?_, ?_⟩
  · simp only [occupied_integral hN]
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · intro k
      have hm := grid_meas N
      apply Measurable.aestronglyMeasurable
      unfold rotor
      fun_prop
    · exact integrableOn_const (by simp)
    · exact fun _ => Eventually.of_forall fun x => (rotor_norm _ _).le
    · exact Eventually.of_forall hr
  · unfold velocity
    apply tendsto_integral_of_dominated_convergence (fun x : ℝ => |Real.log x|)
    · intro k
      have hm := grid_meas N
      apply Measurable.aestronglyMeasurable
      unfold tangent rotor
      fun_prop
    · exact envelope
    · intro k
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact (tangent_norm _ _).le.trans (grid_bound _ hx)
    · exact Eventually.of_forall fun x =>
        ((hr x).mul_const ((-Real.log (grid N x) : ℝ) : ℂ)).mul_const Complex.I

/-- There is no unrestricted two-parameter point limit. For every sufficiently
large cutoff one can tune arbitrarily small cores so the true force at
the specified positive radius is outward, with a positive lower bound
on its value after multiplication by the square of the width. -/
theorem outward {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop, ∀ ε : ℝ, 0 < ε →
      ∃ a : ℝ, 0 < a ∧ a < ε ∧ DifferentiableAt ℝ (pot μ a N) r ∧
        c / a^2 < force μ a N r := by
  have hp : 0 < field μ 1 (-1) := by
    rw [field, radius, mul_neg_one, neg_neg]
    positivity
  let c := field μ 1 (-1) / 2
  refine ⟨c, half_pos hp, ?_⟩
  have hf := (force_limit μ zero_lt_one (r := -1) (N := id)
    (s := fun _ => -1) tendsto_id tendsto_const_nhds).2
  have hz : Tendsto (fun N => occupied N (-1)) atTop (𝓝 (wave id (-1))) :=
    occupied_limit (N := id) (s := fun _ => -1) tendsto_id tendsto_const_nhds
  filter_upwards [eventually_gt_atTop 0, hf.eventually (lt_mem_nhds (half_lt_self hp)),
    hz.eventually_ne (wave_ne _)] with N hN hgt hn ε hε
  have hg : c < μ * slope (occupied N (-1)) (velocity (grid N) (-1)) := by
    have e := (force_eq μ 1 (-1) hN (by simpa only [div_one] using hn)).2
    change c < force μ 1 N (-1) at hgt
    rw [e] at hgt
    simpa only [div_one, one_pow] using hgt
  obtain ⟨s, hs, hZ, hV⟩ := shifted_return N (-1) hN
  have hsl := (slope_limit hZ hV hn).const_mul μ
  obtain ⟨k, hk, hk', hk''⟩ := ((hs.eventually (eventually_gt_atTop (r/ε))).and
    ((hZ.eventually_ne hn).and (hsl.eventually (lt_mem_nhds hg)))).exists
  have hsk : 0 < s k := (div_pos hr hε).trans hk
  have ha : 0 < r / s k := div_pos hr hsk
  have he : r / (r / s k) = s k := by field_simp
  have h := force_eq μ (r/s k) r hN (by rw [he]; exact hk')
  refine ⟨r/s k, ha, (div_lt_iff₀ hsk).mpr ?_, h.1, ?_⟩
  · rw [mul_comm]
    exact (div_lt_iff₀ hε).mp hk
  · rw [h.2, he]
    exact div_lt_div_of_pos_right hk'' (pow_pos ha 2)

end HilbertSpine.PrimeForce

#print axioms HilbertSpine.PrimeForce.occupied_deriv
#print axioms HilbertSpine.PrimeForce.velocity_limit
#print axioms HilbertSpine.PrimeForce.gauge
#print axioms HilbertSpine.PrimeForce.force_eq
#print axioms HilbertSpine.PrimeForce.force_limit
#print axioms HilbertSpine.PrimeForce.shifted_return
#print axioms HilbertSpine.PrimeForce.outward
