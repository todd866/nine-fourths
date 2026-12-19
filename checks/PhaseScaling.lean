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

end
end PhaseScaling
