import Unification.HilbertHydrodynamics.ShearResponse
import Unification.HilbertHydrodynamics.ShearBalance
import Unification.HilbertHydrodynamics.ShearTranslation

/-!
# What a coupled oscillator can and cannot infer

For nonzero coupling, a single calibrated force probe identifies the
initial energy derivative of the retained wave (0,1,2) from the local
velocity trace. For fixed positive shear and nonzero coupling, distinct
hidden signs split velocity at order two and position at order three,
with limits −2gb and −2gb/3. Reversing
both signs gives a translated solution with identical sensor motion.
This is a family of solutions of the actual finite Galerkin equation.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Unification Unification.Triads Unification.PrimeOrbitStates OrbitSector Filter Set
open scoped Topology

variable {T : Truncation} {ν g ω γ : ℝ} {x y : ModeField T}
  {u v : ℝ → ModeField T} {q p r w : ℝ → ℝ}

/-- No knowledge of the drift is needed for this initial rate on the
calibrated slice. The estimator uses an exact second derivative. -/
theorem recovered_rate (hl : ray 2 ∈ T.K) (hg : g ≠ 0)
    (hx : x ⟨ray 2, hl⟩ = ![1, 0, 0]) (h : Released T ν g ω γ x u q p) :
    deriv (deriv p) 0 / (2*g) + γ = slope T ν ⟨ray 2, hl⟩ x := by
  rw [(calibrated_jet hl hx h).2.deriv, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hg)]
  ring

/-- Displacement is an integrated velocity trace. -/
theorem from_velocity {a : ℝ}
    (hq : q 0 = 0) (hr : r 0 = 0)
    (hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt q (p t) t ∧ HasDerivAt r (w t) t)
    (hp : Tendsto (fun t => (p t - w t)/t^2) (𝓝[>] (0 : ℝ)) (𝓝 a)) :
    Tendsto (fun t => (q t - r t)/t^3) (𝓝[>] (0 : ℝ)) (𝓝 (a/3)) := by
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s => q s - r s) (p t - w t) t := by
    filter_upwards [hd] with t ht
    exact ht.1.sub ht.2
  have h := integrate_leading (v := fun t => p t - w t) 2
    (by rw [hq, hr, sub_zero] : q 0 - r 0 = 0) he hp
  norm_num at h
  exact h

theorem response_gap (hl : ray 2 ∈ T.K)
    (hx : x ⟨ray 2, hl⟩ = ![1, 0, 0]) (hy : y ⟨ray 2, hl⟩ = ![1, 0, 0])
    (h : Released T ν g ω γ x u q p) (k : Released T ν g ω γ y v r w) :
    let d := g * (slope T ν ⟨ray 2, hl⟩ x - slope T ν ⟨ray 2, hl⟩ y)
    Tendsto (fun t => (p t - w t)/t^2) (𝓝[>] (0 : ℝ)) (𝓝 d) ∧
    Tendsto (fun t => (q t - r t)/t^3) (𝓝[>] (0 : ℝ)) (𝓝 (d/3)) := by
  let d := g * (slope T ν ⟨ray 2, hl⟩ x - slope T ν ⟨ray 2, hl⟩ y)
  have hp : Tendsto (fun t => (p t - w t)/t^2) (𝓝[>] (0 : ℝ)) (𝓝 d) := by
    have hh := (velocity_limit hl hx h).sub (velocity_limit hl hy k)
    rw [show g * (slope T ν ⟨ray 2, hl⟩ x - γ) -
        g * (slope T ν ⟨ray 2, hl⟩ y - γ) = d by unfold d; ring] at hh
    refine hh.congr' ?_
    filter_upwards with t
    rw [← sub_div, sub_sub_sub_cancel_right]
  refine ⟨hp, from_velocity h.2.1 k.2.1 ?_ hp⟩
  filter_upwards [h.2.2.2, k.2.2.2] with t ht kt
  exact ⟨ht.2.2.2.1, kt.2.2.2.1⟩

theorem packet_unit (T : Truncation) (hl : ray 2 ∈ T.K) (b a : ℝ) :
    field T b (packet a) ⟨ray 2, hl⟩ = ![1, 0, 0] := by
  have he : shear b (ray 2) = 0 := shear_off b (Or.inr (by decide))
  simp [field, velocity, signal_at, he, packet_at]

/-- A genuinely moving probe takes energy from a lossless fluid. -/
theorem fluid_pays (hl : ray 2 ∈ T.K) (hg : 0 < g)
    (hx : x ⟨ray 2, hl⟩ = ![1, 0, 0]) (h : Released T 0 g ω 0 x u q p) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), flowEnergy T (u t) < flowEnergy T x ∧
      flowEnergy T x - flowEnergy T (u t) = sensorEnergy ω (q t) (p t) := by
  have hp := rises (calibrated_jet hl hx h).1 (by positivity)
  filter_upwards [hp, (joint_conserved h.2.2.2).filter_mono nhdsWithin_le_nhds] with t ht he
  rw [h.2.2.1] at ht
  have hpos : 0 < sensorEnergy ω (q t) (p t) := by
    unfold sensorEnergy
    positivity
  rw [h.1, h.2.1, h.2.2.1, jointEnergy, jointEnergy,
    show sensorEnergy ω 0 0 = 0 by simp [sensorEnergy], add_zero] at he
  constructor <;> linarith

theorem opposite_response (T : Truncation) (hc : carrier ∈ T.K)
    (hl : ray 2 ∈ T.K) (hh : ray 4 ∈ T.K) (ν g ω γ b : ℝ) :
    ∃ u q p v r w,
      Released T ν g ω γ (field T b (packet 1)) u q p ∧
      Released T ν g ω γ (field T b (packet (-1))) v r w ∧
      record T (u 0) = record T (v 0) ∧
      Tendsto (fun t => (p t - w t)/t^2) (𝓝[>] (0 : ℝ)) (𝓝 (-2*g*b)) ∧
      Tendsto (fun t => (q t - r t)/t^3) (𝓝[>] (0 : ℝ)) (𝓝 (-2*g*b/3)) := by
  obtain ⟨u,q,p,h⟩ := release T ν g ω γ (field T b (packet 1))
    (solenoidal _ _ _) (real_field _ _ _)
  obtain ⟨v,r,w,k⟩ := release T ν g ω γ (field T b (packet (-1)))
    (solenoidal _ _ _) (real_field _ _ _)
  refine ⟨u,q,p,v,r,w,h,k,?_,?_⟩
  · rw [h.1, k.1, same_record]
  have hd := response_gap hl (packet_unit _ _ _ _) (packet_unit _ _ _ _) h k
  dsimp only at hd
  rw [low_slope T hc hl hh, low_slope T hc hl hh,
    show g * (-b * 1 - 5 * ν - (-b * -1 - 5 * ν)) = -2*g*b by ring] at hd
  exact hd

/-- A full local history cannot determine the hidden sign when the
background shear sign is also unknown. The two fluid trajectories
are translates of each other and share the very same sensor functions. -/
theorem simultaneous_flip (hl : ray 2 ∈ T.K) {b a : ℝ}
    (h : Released T ν g ω γ (field T b (packet a)) u q p) :
    Released T ν g ω γ (field T (-b) (packet (-a))) (fun t => translate T shift (u t)) q p := by
  refine ⟨by simp only [h.1, translate_packet], h.2.1, h.2.2.1, ?_⟩
  apply translate_solution h.2.2.2 shift
  · simp [pickup, translate_packet]
  intro z hz
  rw [pickup_work T hl (translate_preserves_real T shift hz), pickup_work T hl hz]
  simp [translate, shift_low]

theorem no_universal_sign (T : Truncation) (hl : ray 2 ∈ T.K) (ν g ω γ : ℝ) :
    ¬ ∃ decideSign : (ℝ → ℝ) → (ℝ → ℝ) → ℝ,
      ∀ (b a : ℝ) (u : ℝ → ModeField T) (q p : ℝ → ℝ), (b = 1 ∨ b = -1) →
        (a = 1 ∨ a = -1) → Released T ν g ω γ (field T b (packet a)) u q p →
        decideSign q p = a := by
  rintro ⟨decideSign, rule⟩
  obtain ⟨u,q,p,h⟩ := release T ν g ω γ (field T 1 (packet 1))
    (solenoidal _ _ _) (real_field _ _ _)
  have h₁ := rule 1 1 u q p (.inl rfl) (.inl rfl) h
  have h₂ := rule (-1) (-1) _ q p (.inr rfl) (.inr rfl) (simultaneous_flip hl h)
  linarith

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.recovered_rate
#print axioms HilbertSpine.ShearSector.from_velocity
#print axioms HilbertSpine.ShearSector.response_gap
#print axioms HilbertSpine.ShearSector.packet_unit
#print axioms HilbertSpine.ShearSector.fluid_pays
#print axioms HilbertSpine.ShearSector.opposite_response
#print axioms HilbertSpine.ShearSector.simultaneous_flip
#print axioms HilbertSpine.ShearSector.no_universal_sign
