import Unification.HilbertHydrodynamics.ShearPickup
import Unification.HilbertHydrodynamics.ShearReciprocal
import Unification.HilbertHydrodynamics.ShearBody

/-!
# Reading a modal energy derivative through a reciprocal oscillator

The sensor starts at rest. It exerts no initial force but changes the
flow as soon as it moves. On the calibrated initial slice the first
velocity derivative is common. The second derivative identifies the
initial energy slope of the retained wave (0,1,2) after correcting for
damping. Frequency
enters the equations but drops out of this leading response.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Unification Unification.Triads Unification.PrimeOrbitStates OrbitSector Filter Set
open scoped Topology

def Released (T : Truncation) (ν g ω γ : ℝ) (x : ModeField T)
    (u : ℝ → ModeField T) (q p : ℝ → ℝ) : Prop :=
  u 0 = x ∧ q 0 = 0 ∧ p 0 = 0 ∧
    Coupled T ν g ω γ (pickup T) (work T (pickup T)) u q p

theorem release (T : Truncation) (ν g ω γ : ℝ) (x : ModeField T)
    (hi : IsIncomp T x) (hr : IsReal T x) :
    ∃ u q p, Released T ν g ω γ x u q p :=
  coupled_exists T ν g ω γ _ _ (solenoidal _ _ _) (real_field _ _ _) x hi hr 0 0

/-- Integrating a leading power on a right neighborhood. -/
theorem integrate_leading {f v : ℝ → ℝ} {a : ℝ} (n : ℕ)
    (h0 : f 0 = 0) (hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (v t) t)
    (hv : Tendsto (fun t => v t / t^n) (𝓝[>] (0 : ℝ)) (𝓝 a)) :
    Tendsto (fun t => f t / t^(n+1)) (𝓝[>] (0 : ℝ)) (𝓝 (a / (n+1))) := by
  apply HasDerivAt.lhopital_zero_nhdsGT (f' := v) (g' := fun t => (n+1 : ℝ) * t^n)
  · exact hd.filter_mono nhdsWithin_le_nhds
  · filter_upwards with t
    have h := (hasDerivAt_id' t).pow (n+1)
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_one] at h
    exact h
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    exact ne_of_gt (by positivity)
  · have h := hd.self_of_nhds.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rw [h0] at h
    exact h
  · have h0 : ContinuousAt (fun t : ℝ => t^(n+1)) 0 := by fun_prop
    have h := h0.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simp only [zero_pow (Nat.succ_ne_zero n)] at h
    exact h
  · refine (hv.div_const (n + 1 : ℝ)).congr' ?_
    filter_upwards with t
    rw [div_div, mul_comm]

variable {T : Truncation} {ν g ω γ : ℝ} {x : ModeField T}
  {u : ℝ → ModeField T} {q p : ℝ → ℝ}

theorem response_jet (h : Released T ν g ω γ x u q p) :
    HasDerivAt u (rhs T ν x) 0 ∧
    HasDerivAt p (g * work T (pickup T) x) 0 ∧
    HasDerivAt (deriv p) (g * work T (pickup T) (rhs T ν x) -
      γ * (g * work T (pickup T) x)) 0 := by
  obtain ⟨hu, hq, hp, H⟩ := h
  obtain ⟨_, _, du, dq, dp⟩ := H.self_of_nhds
  rw [hp, mul_zero, zero_smul, sub_zero, hu] at du
  rw [hp] at dq
  rw [hu, hq, hp, mul_zero, mul_zero, sub_zero, sub_zero] at dp
  refine ⟨du, dp, ?_⟩
  let W := (work T (pickup T)).toContinuousLinearMap
  have dW : HasDerivAt (fun t => W (u t)) (W (rhs T ν x)) 0 :=
    W.hasFDerivAt.comp_hasDerivAt 0 du
  have dd := ((dW.const_mul g).sub (dq.const_mul (ω^2))).sub (dp.const_mul γ)
  rw [mul_zero, sub_zero] at dd
  refine dd.congr_of_eventuallyEq ?_
  filter_upwards [H] with t ht
  exact ht.2.2.2.2.deriv

theorem calibrated_jet (hl : ray 2 ∈ T.K)
    (hx : x ⟨ray 2, hl⟩ = ![1, 0, 0]) (h : Released T ν g ω γ x u q p) :
    HasDerivAt p (2 * g) 0 ∧
    HasDerivAt (deriv p) (2 * g * (slope T ν ⟨ray 2, hl⟩ x - γ)) 0 := by
  obtain ⟨hi, hr, _⟩ := h.2.2.2.self_of_nhds
  rw [h.1] at hi hr
  have hr' : IsReal T (rhs T ν x) := by
    let z : ↥(SolenoidalRealSpace T) := ⟨x, hi, hr⟩
    exact (-navierSolenoidalBilin T z z + viscLin T ν z).2.2
  have h1 : work T (pickup T) x = 2 := by rw [pickup_work T hl hr, hx]; simp
  have h2 : work T (pickup T) (rhs T ν x) = 2 * slope T ν ⟨ray 2, hl⟩ x := by
    rw [pickup_work T hl hr']
    unfold slope
    rw [hx]
    simp [cDot, vecConj, Fin.sum_univ_succ]
  obtain ⟨_, dp, dd⟩ := response_jet h
  rw [h1, mul_comm] at dp
  rw [h1, h2] at dd
  refine ⟨dp, ?_⟩
  convert dd using 1
  ring

theorem velocity_limit (hl : ray 2 ∈ T.K)
    (hx : x ⟨ray 2, hl⟩ = ![1, 0, 0]) (h : Released T ν g ω γ x u q p) :
    Tendsto (fun t => (p t - 2*g*t) / t^2) (𝓝[>] (0 : ℝ))
      (𝓝 (g * (slope T ν ⟨ray 2, hl⟩ x - γ))) := by
  obtain ⟨dp, dd⟩ := calibrated_jet hl hx h
  have hd : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (fun s => p s - 2*g*s) (deriv p t - 2*g) t := by
    filter_upwards [h.2.2.2] with t ht
    have H := ht.2.2.2.2
    rw [H.deriv]
    convert H.sub ((hasDerivAt_id' t).const_mul (2*g)) using 1
    ring
  have hc := (hasDerivAt_iff_tendsto_slope_left_right.mp dd).2
  have hh : Tendsto (fun t => (deriv p t - 2*g)/t^1) (𝓝[>] (0 : ℝ))
      (𝓝 (2 * g * (slope T ν ⟨ray 2, hl⟩ x - γ))) := by
    refine hc.congr' ?_
    filter_upwards with t
    rw [slope_def_field, dp.deriv, sub_zero, pow_one]
  have hq := integrate_leading (v := fun t => deriv p t - 2*g) 1
    (by simp [h.2.2.1] : p 0 - 2*g*0 = 0) hd hh
  convert hq using 2
  push_cast
  ring

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.release
#print axioms HilbertSpine.ShearSector.integrate_leading
#print axioms HilbertSpine.ShearSector.response_jet
#print axioms HilbertSpine.ShearSector.calibrated_jet
#print axioms HilbertSpine.ShearSector.velocity_limit
