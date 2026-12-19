import PhaseConvention
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Can a small-scale measurement distinguish the two locking regimes?

Use the nine relative-phase channels from PhaseConvention. Probe a
direction (x,y,z) near alignment at scales a and 2a. The leading
response divides the energy by a². Divide the difference of these two
responses by a² once more to extract a fourth-order measurement.
The calculation concerns the phase energy. Using it as a physical
registration rate would require an additional dynamical assumption.

The final sections test identifiability. A half-turn cost and a
quadratic coefficient can force the frequency restriction when
nonnegative harmonic energies add independently. Squaring a mixture
of harmonic amplitudes allows a different answer. A quarter turn
separates the two models constructed here.

Run from lean/mathlib with the imported library modules built.

```sh
lake env bash -eu -c '
  out=$(mktemp -d)
  export LEAN_PATH="$out:$LEAN_PATH"
  lean --root=../../checks -o "$out/PhaseConvention.olean" ../../checks/PhaseConvention.lean
  lean ../../checks/PhaseScaling.lean
  unlink "$out/PhaseConvention.olean"
  rmdir "$out"
'
```
-/

namespace PhaseScaling
open PhaseConvention Filter
open scoped Topology
noncomputable section

private def scaled (k x y z a : ℝ) :=
  relativeEnergy k (a*x) (a*y) (a*z) / a^2

private def observe (k x y z a : ℝ) :=
  (scaled k x y z a, (scaled k x y z a - scaled k x y z (2*a)) / a^2)

-- Write the exact continuous extension of one scaled channel using
-- sinc. The double-angle identity makes the second component one half
-- the square of that kernel, before summing over channels.
private def kernel (a t : ℝ) := t^2/2 * Real.sinc (a*t/2) ^ 2
private def regular (k x y z a : ℝ) :=
  (stencil k (kernel a) x y z, stencil k (fun t => (kernel a t)^2/2) x y z)

variable (k x y z : ℝ)
#guard_msgs (drop info) in
#check (show Tendsto (observe k x y z) (𝓝[≠] 0)
    (𝓝 (stencil k (fun t => t^2/2) x y z, stencil k (fun t => t^4/8) x y z)) from by
  have he (a t : ℝ) : 1 - Real.cos (a*t) = a^2 * kernel a t := by
    unfold kernel
    have hc := Real.cos_two_mul_eq_one_sub (a*t/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hc
    rw [hc]
    by_cases h : a*t/2 = 0
    · have h0 : a*t = 0 := by linarith
      rw [h, Real.sin_zero, Real.sinc_zero]
      linear_combination -(a*t/2) * h0
    · rw [Real.sinc_of_ne_zero h]
      have hn : a*t ≠ 0 := fun h0 => h (by rw [h0, zero_div])
      obtain ⟨ha, ht⟩ := mul_ne_zero_iff.mp hn
      field_simp
      ring
  have hd (a t : ℝ) : 1 - Real.cos (2*a*t) =
      4 * (a^2 * kernel a t) - 2 * (a^2 * kernel a t)^2 := by
    rw [← he, mul_assoc, Real.cos_two_mul]
    ring
  have lift (a : ℝ) : relativeEnergy k (a*x) (a*y) (a*z) =
      stencil k (fun t => 1 - Real.cos (a*t)) x y z := by
    simp only [relativeEnergy, stencil, mul_add, mul_sub]
    ring_nf
  have hcont : Continuous (regular k x y z) := by
    unfold regular stencil kernel
    fun_prop
  have h0 : regular k x y z 0 =
      (stencil k (fun t => t^2/2) x y z, stencil k (fun t => t^4/8) x y z) := by
    have ha : kernel 0 = fun t => t^2/2 := by funext t; simp [kernel]
    have hb : (fun t => (t^2/2 : ℝ)^2/2) = fun t => t^4/8 := by funext t; ring
    simp only [regular, ha, hb]
  rw [← h0]
  refine Tendsto.congr' ?_ ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hne : a ≠ 0 := ha
  simp only [observe, scaled, lift, regular, stencil, hd, he, Prod.mk.injEq]
  constructor <;> field_simp
  ring)

/-! ## A directional test

Restoring pair strength J multiplies both limits by J. The quartet
strength is J*k. Name the quadratic coefficient ν and the second
measurement Q. Compare directions (3,0,0) and (2,2,1) of equal length.
-/
private def ν (J k : ℝ) := J * (2 + 2*k/3)
private def Q (J k x y z : ℝ) := J * stencil k (fun t => t^4/8) x y z
private def contrast (J k : ℝ) := Q J k 3 0 0 - Q J k 2 2 1

variable (J : ℝ) (hJ : 0 < J)

#guard_msgs (drop info) in
#check (show J * stencil k (fun t => t^2/2) x y z = ν J k * (x^2 + y^2 + z^2) from by
  unfold ν stencil
  ring)

-- Q is independent of direction at fixed length at k = 3/8.
-- At every other k the two equal-length probes distinguish directions.
#guard_msgs (drop info) in
#check (show Q J k x y z = J * (3/4 * (x^2+y^2+z^2)^2 +
    (2*k/3-1/4) * (x^4+y^4+z^4)) from by
  unfold Q stencil
  ring)
#guard_msgs (drop info) in
#check (show contrast J k = J * (32*k-12) from by
  unfold contrast Q stencil
  ring)
#guard_msgs (drop info) in
#check (show contrast J k = 0 ↔ k = 3/8 from by
  have he : contrast J k = J * (32*k-12) := by unfold contrast Q stencil; ring
  rw [he, mul_eq_zero, or_iff_right hJ.ne']
  constructor <;> intro h <;> linarith)

/-! ## From small disturbances to a finite contact

Start with phases (π,0,0,0). In relative coordinates this is (π/2,π/2,π/2).
Different proposed sites lead to alignment or balance. The drops
below are signed energy differences. They equal the exported energy only
for accepted proposals with a fresh carrier of sufficient capacity.
-/
private def dropTo (J k x : ℝ) :=
  J * (relativeEnergy k (Real.pi/2) (Real.pi/2) (Real.pi/2) - relativeEnergy k x 0 0)

#guard_msgs (drop info) in
#check (show dropTo J k 0 = 3 * ν J k ∧ dropTo J k Real.pi = 2 * J * (k-1) from by
  simp [dropTo, relativeEnergy, stencil, ν, two_mul, Real.cos_add]
  constructor <;> ring)

#guard_msgs (drop info) in
#check (show 2 * contrast J k = 5 * dropTo J k 0 + 27 * dropTo J k Real.pi from by
  simp [contrast, Q, dropTo, relativeEnergy, stencil, two_mul, Real.cos_add]
  ring)

-- k > 3 is the collective stability threshold in PhaseConvention.
-- The two equivalent inequalities test it at different scales.
#guard_msgs (drop info) in
#check (show (21 * ν J k < contrast J k ↔ 3 < k) ∧
    (dropTo J k 0 < 3 * dropTo J k Real.pi ↔ 3 < k) from by
  have h1 : contrast J k - 21 * ν J k = 18*J*(k-3) := by
    unfold contrast Q ν stencil
    ring
  have h2 : 3 * dropTo J k Real.pi - dropTo J k 0 = 4*J*(k-3) := by
    simp [dropTo, relativeEnergy, stencil, two_mul, Real.cos_add]
    ring
  constructor
  · rw [← sub_pos, h1, mul_pos_iff_of_pos_left (by positivity), sub_pos]
  · rw [← sub_pos, h2, mul_pos_iff_of_pos_left (by positivity), sub_pos])

-- Compare (J,k) = (1,2) and (1/2,7). Both have ν = 10/3.
-- The binary transfers are also checked directly in PhaseConvention.
#guard_msgs (drop info) in
#check (show ν 1 2 = 10/3 ∧ ν (1/2) 7 = 10/3 ∧
    contrast 1 2 = 52 ∧ contrast (1/2) 7 = 106 from by
  norm_num [ν, contrast, Q, stencil])

/-! ## Can observations force the harmonic restriction?

Allow a finite sum of independent channels with nonnegative weights.
Displace a single site by u from alignment. A harmonic with integer
coefficient n on this site contributes w (1 − cos (n u)). Four times
its quadratic coefficient minus its half-turn cost is w times the
gap below. Testing each of the four sites restricts each active
coefficient separately. Constant channels are harmless.
-/
private def gap (n : ℤ) := 2 * (n : ℝ)^2 - (1 - Real.cos (n * Real.pi))

section
variable {ι : Type} [Fintype ι] (w : ι → ℝ) (n : ι → ℤ) (hw : ∀ i, 0 ≤ w i)

#guard_msgs (drop info) in
#check (show
    (4 * (∑ i, w i * ((n i : ℝ)^2/2)) =
        ∑ i, w i * (1 - Real.cos (n i * Real.pi))) ↔
      ∀ i, 0 < w i → -1 ≤ n i ∧ n i ≤ 1 from by
  have one (m : ℤ) : 0 ≤ gap m ∧ (gap m = 0 ↔ -1 ≤ m ∧ m ≤ 1) := by
    by_cases h : -1 ≤ m ∧ m ≤ 1
    · obtain ⟨hl, hu⟩ := h
      interval_cases m <;> norm_num [gap]
    · have h4 : 4 ≤ m^2 := by
        have cases : m ≤ -2 ∨ 2 ≤ m := by omega
        rcases cases with h | h <;> nlinarith
      have hs : (4 : ℝ) ≤ (m : ℝ)^2 := by exact_mod_cast h4
      have hp : 0 < gap m := by
        unfold gap
        linarith [Real.neg_one_le_cos (m * Real.pi)]
      exact ⟨hp.le, iff_of_false hp.ne' h⟩
  rw [← sub_eq_zero, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have term (i : ι) : 4 * (w i * ((n i : ℝ)^2/2)) -
      w i * (1 - Real.cos (n i * Real.pi)) = w i * gap (n i) := by unfold gap; ring
  simp_rw [term]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hw i) (one (n i)).1)]
  simp only [Finset.mem_univ, forall_const, mul_eq_zero]
  constructor
  · intro h i hi
    exact (one (n i)).2.mp ((h i).resolve_left hi.ne')
  · intro h i
    rcases (hw i).eq_or_lt with hz | hp
    · exact Or.inl hz.symm
    · exact Or.inr ((one (n i)).2.mpr (h i hp)))

-- In the calibrated model a single-site displacement u has relative
-- coordinates (u/2,u/2,u/2) up to signs, so this test is saturated.
#guard_msgs (drop info) in
#check (show 4 * (ν J k * ((1/2)^2 + (1/2)^2 + (1/2)^2)) = dropTo J k 0 from by
  simp [dropTo, relativeEnergy, stencil, ν, two_mul]
  ring)
end

/-! ## Nonnegative energy alone leaves other interactions open

Add the following function of a phase difference t to each pair.
At m = 0 it is the square of a response combining two harmonics.
The added energy vanishes at every binary configuration. Its order
at alignment can be made arbitrarily high by choosing m.
-/
private def extra (m : ℕ) (t : ℝ) :=
  (1-Real.cos t)^(m+3) * (1+Real.cos t)

private def extended (m : ℕ) (x y z : ℝ) :=
  relativeEnergy 2 x y z + stencil 0 (extra m) x y z

variable (m : ℕ) (t : ℝ)
#guard_msgs (drop info) in
#check (show extra 0 t = (Real.sin t - Real.sin (2*t) / 2)^2 from by
  rw [extra, Real.sin_two_mul]
  linear_combination -(1-Real.cos t)^2 * Real.sin_sq_add_cos_sq t)

#guard_msgs (drop info) in
#check (show (Real.cos t = 1 ∨ Real.cos t = -1) → extra m t = 0 from by
  intro h
  rcases h with h | h <;> simp [extra, h])

-- For every fixed channel argument a*t the added energy divided by
-- a^(2m+4) tends to zero. A finite sum has the same property. In
-- particular the scale-a and scale-2a tests above have identical
-- limits with and without the extra term.
#guard_msgs (drop info) in
#check (show Tendsto (fun a : ℝ => extra m (a*t) / a^(2*m+4)) (𝓝[≠] 0) (𝓝 0) from by
  have bound (u : ℝ) : 0 ≤ extra m u ∧ extra m u ≤ (u^2/2)^(m+3) * 2 := by
    have hc := Real.cos_le_one u
    have hl := Real.neg_one_le_cos u
    have hp : 0 ≤ 1 - Real.cos u := by linarith
    have hq : 0 ≤ 1 + Real.cos u := by linarith
    exact ⟨mul_nonneg (pow_nonneg hp _) hq,
      mul_le_mul (pow_le_pow_left₀ hp
        (Unification.OscillatorNavierStokes.one_sub_cos_le u) _) (by linarith) hq (by positivity)⟩
  have ht : Tendsto (fun a : ℝ => a^2 * ((t^2/2)^(m+3) * 2)) (𝓝[≠] 0) (𝓝 0) := by
    have hcont : Continuous (fun a : ℝ => a^2 * ((t^2/2)^(m+3) * 2)) := by fun_prop
    simpa using ((hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards with a
    rw [show 2*m+4 = 2*(m+2) by omega, pow_mul]
    exact div_nonneg (bound (a*t)).1 (by positivity)
  · filter_upwards [self_mem_nhdsWithin] with a ha
    have hne : a ≠ 0 := ha
    rw [show 2*m+4 = 2*(m+2) by omega, pow_mul, div_le_iff₀ (by positivity)]
    refine (bound (a*t)).2.trans ?_
    apply le_of_eq
    rw [mul_pow, mul_div_assoc, mul_pow, pow_succ (a^2) (m+2)]
    ring)

-- In the balanced pattern (π,π,0,0) the four cross-pair cosines
-- are −1, the other two +1. The extended pair cost is strictly
-- minimised near both endpoints. The three quartet costs already
-- vanish at balance and are nonnegative everywhere.
private def pairCost (m : ℕ) (t : ℝ) := 1-Real.cos t + extra m t

#guard_msgs (drop info) in
#check (show 0 ≤ pairCost m t ∧ (pairCost m t = 0 ↔ Real.cos t = 1) from by
  have hp := sub_nonneg.mpr (Real.cos_le_one t)
  have he : 0 ≤ extra m t := mul_nonneg (pow_nonneg hp _) (by linarith [Real.neg_one_le_cos t])
  unfold pairCost
  refine ⟨add_nonneg hp he, fun h => ?_, fun h => ?_⟩
  · linarith
  · simp [extra, h])

#guard_msgs (drop info) in
#check (show Real.cos t < 0 → 2 ≤ pairCost m t ∧
    (pairCost m t = 2 ↔ Real.cos t = -1) from by
  intro hneg
  have hp : 1 < (1-Real.cos t)^(m+3) := one_lt_pow₀ (by linarith) (by omega)
  have hc : 0 ≤ 1 + Real.cos t := by linarith [Real.neg_one_le_cos t]
  have hid : pairCost m t - 2 = (1 + Real.cos t) * ((1-Real.cos t)^(m+3)-1) := by
    unfold pairCost extra
    ring
  constructor
  · exact sub_nonneg.mp (hid.symm ▸ mul_nonneg hc (sub_nonneg.mpr hp.le))
  · rw [← sub_eq_zero, hid, mul_eq_zero, or_iff_left (sub_pos.mpr hp).ne']
    constructor <;> intro h <;> linarith)

-- As long as the cross-pair cosines stay negative, every summand
-- on the right is nonnegative. Equality forces all pair differences
-- to remain fixed modulo a turn. This leaves only common rotation.
#guard_msgs (drop info) in
#check (show extended m x y z - extended m Real.pi 0 0 =
    (pairCost m (x+y)-2) + (pairCost m (x-y)-2) +
    (pairCost m (x+z)-2) + (pairCost m (x-z)-2) +
    pairCost m (y+z) + pairCost m (y-z) +
    2/3 * ((1-Real.cos (2*x)) + (1-Real.cos (2*y)) + (1-Real.cos (2*z))) from by
  simp [extended, stencil, relativeEnergy, pairCost, extra, Real.cos_two_pi]
  ring)

-- A one-site quarter turn from alignment costs five in the original
-- law. The other model adds three for all m. A single such test
-- distinguishes this pair of models. It need not identify a general
-- interaction.
#guard_msgs (drop info) in
#check (show relativeEnergy 2 (Real.pi/4) (Real.pi/4) (Real.pi/4) = 5 from by
  have hh : Real.pi/4 + Real.pi/4 = Real.pi/2 := by ring
  norm_num [relativeEnergy, stencil, two_mul, hh])

#guard_msgs (drop info) in
#check (show extended m (Real.pi/4) (Real.pi/4) (Real.pi/4) -
    relativeEnergy 2 (Real.pi/4) (Real.pi/4) (Real.pi/4) = 3 from by
  have hh : Real.pi/4 + Real.pi/4 = Real.pi/2 := by ring
  norm_num [extended, stencil, extra, hh])

end
end PhaseScaling
