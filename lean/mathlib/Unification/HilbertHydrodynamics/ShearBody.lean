import Unification.HilbertHydrodynamics.ShearSignal
import Unification.HilbertHydrodynamics.ShearScript
import Unification.HilbertHydrodynamics.ShearViscousRail
import Unification.HilbertHydrodynamics.ShearProbe

/-!
# An informative motion can be entirely prearranged

A single threshold comparison suffices on the binary family. It is
robust to bounded error even with an unknown drift with |b| ≤ 2, on a
grid L = 4m > 0. Supplying
the drift separately also recovers the initial modal energy rate of
the corresponding finite field. The sampled curve is the exact Euler
shear, not a positive-time solution of the viscous Galerkin system.

A separate local calculation concerns the initial viscous correction
to the reading itself. It assumes the two traces have the indicated
material derivatives at the starting point.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Real Unification Unification.Triads Unification.PrimeOrbitStates OrbitSector

def scriptedSample (L : ℕ) (b a : ℝ) :=
  let t := 1 / (20 * (L : ℝ))
  carried L b a t (-π / 2 - t) (π / 4 - t)

def classify (u : ℝ) : ℝ := if u < 2 then 1 else -1

/-- The sampling time depends on grid spacing. Neither the decision nor
the prescribed motion depends on the drift, sign or past measurements. -/
theorem script_noise (L m : ℕ) (hL : L = 4 * m) (h : 0 < L)
    (b a u : ℝ) (hb : |b| ≤ 2) (ha : a = 1 ∨ a = -1)
    (hu : |u - scriptedSample L b a| < 189/1000) :
    classify u = a := by
  have hs : 189/1000 ≤ a * (2 - scriptedSample L b a) :=
    script_threshold L m hL h b a hb ha
  rw [abs_lt] at hu
  unfold classify
  rcases ha with rfl | rfl
  · exact ite_eq_left (by linarith)
  · exact ite_eq_right (by linarith)

/-- Use the decoded bit to reconstruct a *retrospective* initial rate,
with b and viscosity supplied. The compensator is present in T. -/
theorem script_to_rate (T : Truncation) (hc : carrier ∈ T.K) (hl : ray 2 ∈ T.K)
    (hh : ray 4 ∈ T.K) {L m : ℕ} (hL : L = 4 * m) (h : 0 < L)
    (_hz : ray (4 + 2 * L) ∈ T.K) (b a u ν : ℝ) (hb : |b| ≤ 2)
    (ha : a = 1 ∨ a = -1) (hu : |u - scriptedSample L b a| < 189/1000) :
    -b * classify u - 5 * ν = slope T ν ⟨ray 2, hl⟩ (field T b (extended L a)) := by
  rw [script_noise L m hL h b a u hb ha hu, extended_slope T hc hl hh h]

/-- The transverse velocity at release supplies the missing drift.
This uses two scalar observations, with only the later one thresholded. -/
theorem two_readings (T : Truncation) (hc : carrier ∈ T.K) (hl : ray 2 ∈ T.K)
    (hh : ray 4 ∈ T.K) {L m : ℕ} (hL : L = 4 * m) (h : 0 < L)
    (hz : ray (4 + 2 * L) ∈ T.K) (b a u ν : ℝ) (hb : |b| ≤ 2)
    (ha : a = 1 ∨ a = -1) (hu : |u - scriptedSample L b a| < 189/1000) :
    drift b (π/4) / 2 * classify u - 5 * ν =
      slope T ν ⟨ray 2, hl⟩ (field T b (extended L a)) := by
  rw [← script_to_rate T hc hl hh hL h hz b a u ν hb ha hu, drift,
    show 2 * (π/4) = π/2 by ring, sin_pi_div_two]
  ring

/-- A new question can break an exact summary. Reversing the drift
preserves the recorded sign and switches the inviscid rate from -1
to +1. This concerns the single stored bit, not the raw sample. -/
theorem changed_question (T : Truncation) (hc : carrier ∈ T.K) (hl : ray 2 ∈ T.K)
    (hh : ray 4 ∈ T.K) {L m : ℕ} (hL : L = 4 * m) (h : 0 < L)
    (hz : ray (4 + 2 * L) ∈ T.K) :
    let bit := fun b => classify (scriptedSample L b 1)
    let rate := fun b => slope T 0 ⟨ray 2, hl⟩ (field T b (extended L 1))
    bit 1 = bit (-1) ∧ rate 1 = -1 ∧ rate (-1) = 1 ∧
      ¬ ∃ f : ℝ → ℝ, f (bit 1) = rate 1 ∧ f (bit (-1)) = rate (-1) := by
  have hr (b : ℝ) (hb : |b| ≤ 2) :
      classify (scriptedSample L b 1) = 1 ∧
      slope T 0 ⟨ray 2, hl⟩ (field T b (extended L 1)) = -b := by
    have hu : |scriptedSample L b 1 - scriptedSample L b 1| < 189/1000 := by norm_num
    have he := script_noise L m hL h b 1 _ hb (.inl rfl) hu
    refine ⟨he, ?_⟩
    rw [← script_to_rate T hc hl hh hL h hz b 1 _ 0 hb (.inl rfl) hu, he]
    ring
  obtain ⟨bp, rp⟩ := hr 1 (by norm_num)
  obtain ⟨bm, rm⟩ := hr (-1) (by norm_num)
  dsimp only
  rw [bp, bm, rp, rm, neg_neg]
  refine ⟨rfl, rfl, rfl, ?_⟩
  rintro ⟨f, hp, hm⟩
  linarith

def movingRate (m : ℕ) (b a ν : ℝ) :=
  deriv (fun t => carried (4*m) b a t (railY b t) (railZ b t)) 0 +
    ν * (deriv (deriv (fun y => profile (4*m) a y (π/4))) (-π/2) +
         deriv (deriv (fun z => profile (4*m) a (-π/2) z)) (π/4))

/-- Diffusion contributes the same initial correction to both readings
at this starting phase. This cancellation is specific to the site. -/
theorem moving_gap (m : ℕ) (b ν : ℝ) :
    movingRate m b 1 ν - movingRate m b (-1) ν = -32 * m * b := by
  let f := fun a t => carried (4*m) b a t (railY b t) (railZ b t)
  have hf (a : ℝ) : DifferentiableAt ℝ (f a) 0 := by
    have hy := (railY_deriv b 0).differentiableAt
    have hz := (railZ_deriv b 0).differentiableAt
    unfold f carried profile drift
    fun_prop
  have hd := ((hf 1).hasDerivAt.sub (hf (-1)).hasDerivAt).unique (passive_slope m b)
  unfold movingRate
  rw [rail_diffusion, rail_diffusion, add_sub_add_right_eq_sub]
  exact hd

theorem moving_traces (m : ℕ) (b ν : ℝ) {f g : ℝ → ℝ}
    (hf : HasDerivAt f (movingRate m b 1 ν) 0)
    (hg : HasDerivAt g (movingRate m b (-1) ν) 0) :
    HasDerivAt (f - g) (-32 * m * b) 0 := by
  rw [← moving_gap m b ν]
  exact hf.sub hg

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.script_noise
#print axioms HilbertSpine.ShearSector.script_to_rate
#print axioms HilbertSpine.ShearSector.two_readings
#print axioms HilbertSpine.ShearSector.changed_question
#print axioms HilbertSpine.ShearSector.moving_gap
#print axioms HilbertSpine.ShearSector.moving_traces
