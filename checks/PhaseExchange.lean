import Unification.HilbertHydrodynamics.BoundedEvolution
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import PhaseConvention
import Unification.FoldContinuousExchange
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Can a reversible exchange give the single-site phase law?

Hold three phases aligned and move the fourth by θ. Interpret the
mismatch amplitude d of FoldContinuousExchange as tan(θ/2). This
choice of phase coordinate and the incoming wave are physical inputs.
The exchange is reversible when incoming and outgoing waves are kept.
Extending the phase law to π lets us compare a prescribed input with
a second phase connected by a lossless pair of waves. In the latter
case we test whether the first phase can reach alignment and stay there.

A different junction lets the two phases share one outgoing wave.
We test when the first phase can retain a direction and how long
that signal can remain visible if a second wave carries away the
difference between the two responses.

The final checks give global existence and uniqueness under quiet
inputs and compare the exact sign with a finite detector threshold.

Run from lean/mathlib after building the library imports.

```sh
lake env bash -eu -c '
  out=$(mktemp -d)
  export LEAN_PATH="$out:$LEAN_PATH"
  lean --root=../../checks -o "$out/PhaseConvention.olean" ../../checks/PhaseConvention.lean
  lean ../../checks/PhaseExchange.lean
  unlink "$out/PhaseConvention.olean"
  rmdir "$out"
'
```
-/

namespace PhaseExchange
open FoldContinuousExchange PhaseConvention Filter
open scoped Topology
noncomputable section

private def angle (x : ℝ) := 2 * Real.arctan x
private def strength (b : ℝ) := b^2/2
private def storage (H θ : ℝ) := H * (1 - Real.cos θ)
private def port (b : ℝ) (d w : ℝ → ℝ) (t : ℝ) := b * w t / (1 + d t ^ 2)
private def phase (d : ℝ → ℝ) := angle ∘ d

-- The two ports satisfy θ' = I − O and I + O = H sin θ.
-- Position and both waves use the same phase parameter t.
private def Ports (H : ℝ) (θ I O : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt θ (I t - O t) t ∧ I t + O t = H * Real.sin (θ t)

section
variable (b : ℝ) (d i o : ℝ → ℝ) (h : Channel b d i o) (t x : ℝ)

-- Raw exchange and the phase readout have different energy functions.
#check (flux h t : HasDerivAt (fun s => d s ^ 2) (i t ^ 2 - o t ^ 2) t)
#guard_msgs (drop info) in
#check (show storage (strength b) (angle x) = b^2 * x^2 / (1+x^2) from by
  rw [storage, strength, angle, Real.cos_two_mul_eq_one_sub, Real.sin_arctan,
    div_pow, Real.sq_sqrt (by positivity)]
  ring)

-- Both orientations of the same exchange obey the port equations.
#guard_msgs (drop info) in
#check (show Ports (strength b) (phase d) (port b d i) (port b d o) ∧
    Ports (strength b) (fun s => phase d (-s))
      (fun s => port b d o (-s)) (fun s => port b d i (-s)) from by
  have lift {f g j : ℝ → ℝ} (he : Channel b f g j) :
      Ports (strength b) (phase f) (port b f g) (port b f j) := by
    intro s
    obtain ⟨hd, ho⟩ := he s
    constructor
    · have hp := ((Real.hasDerivAt_arctan (f s)).comp s hd).const_mul 2
      unfold phase angle port
      convert hp using 1
      · rfl
      rw [ho]
      ring
    · simp only [port, phase, Function.comp_apply, angle, strength, ho,
        Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
      have hs : Real.sqrt (1 + f s ^ 2) ^ 2 = 1 + f s ^ 2 := Real.sq_sqrt (by positivity)
      field_simp
      rw [hs]
      ring
  exact ⟨lift h, lift (reverse h)⟩)
end

section
variable (H : ℝ) (θ I O : ℝ → ℝ) (hp : Ports H θ I O) (t : ℝ)

-- Integrating the signed port power gives the change in bounded
-- phase energy. The raw waves in FoldContinuousExchange instead
-- balance the unbounded squared mismatch d².
variable (s : ℝ) (hi : Continuous I) (ho : Continuous O)
#guard_msgs (drop info) in
#check (show (∫ r in s..t, (I r ^ 2 - O r ^ 2)) =
    storage H (θ t) - storage H (θ s) from by
  have hc : Continuous (fun r => I r ^ 2 - O r ^ 2) := (hi.pow 2).sub (ho.pow 2)
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hc.intervalIntegrable s t)
  intro r _
  obtain ⟨hd, he⟩ := hp r
  unfold storage
  convert ((hd.cos.const_sub 1).const_mul H) using 1
  linear_combination (I r - O r) * he)

-- Zero incoming amplitude selects the zero-detuning Adler equation.
-- Its angular rate can vanish at an unstable antipode as well as at rest.
#guard_msgs (drop info) in
#check (show I t = 0 →
    HasDerivAt θ (Unification.WeakEntrainment.adlerRate 0 H (θ t)) t from by
  intro hi
  obtain ⟨hd, he⟩ := hp t
  convert hd using 1
  unfold Unification.WeakEntrainment.adlerRate
  linarith)
end

/-! ## The same energy as in the collective model

One displaced phase u corresponds to the three coordinates (u/2,u/2,u/2).
At pair strength J and quartet strength J*k, the slice field is J*(k+3).
Matching b²/2 to this field is the calibration. The decay rate is then
the quadratic coefficient ν = J*(2+2*k/3) times 3/2.
-/
section
variable (J k u b a t : ℝ)
#guard_msgs (drop info) in
#check (show J * relativeEnergy k (u/2) (u/2) (u/2) =
    storage (J*(k+3)) u ∧ J*(k+3) = 3/2 * (J*(2+2*k/3)) from by
  have hh : u/2 + u/2 = u := by ring
  simp [storage, relativeEnergy, stencil, two_mul, hh]
  constructor <;> ring)

-- A quiet and a sustained channel can have the same initial mismatch.
-- Only the quiet solution has the exponential loss of mismatch.
#check solution b a
#check sustained b a

-- Every finite d gives a phase strictly inside (−π,π). At the antipode
-- the undriven Adler rate is zero. No finite departure from that exact
-- state follows from the coordinate change.
#guard_msgs (drop info) in
#check (show -Real.pi < angle a ∧ angle a < Real.pi ∧
    Unification.WeakEntrainment.adlerRate 0 (strength b) Real.pi = 0 from by
  unfold angle
  refine ⟨?_, ?_, by simp [Unification.WeakEntrainment.adlerRate]⟩
  · linarith [Real.neg_pi_div_two_lt_arctan a]
  · linarith [Real.arctan_lt_pi_div_two a])

-- Initial stored energy approaches the full half-turn cost as d grows.
-- At every fixed finite horizon t the quiet channel releases a
-- vanishing amount in this same limit. Waiting for full relaxation
-- first instead releases the initial energy when b ≠ 0, as checked
-- below. The antipode is excluded from all these preparations.
#guard_msgs (drop info) in
#check (show Tendsto (fun r => storage (strength b) (angle r)) atTop (𝓝 (b^2)) ∧
    Tendsto (fun r => storage (strength b) (angle r) -
      storage (strength b) (angle (r * Real.exp (-(strength b)*t)))) atTop (𝓝 0) from by
  have ha : Tendsto Real.arctan atTop (𝓝 (Real.pi/2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have hv : Continuous (fun r => storage (strength b) (2*r)) := by
    unfold storage
    fun_prop
  have hv' := (hv.tendsto (Real.pi/2)).comp ha
  have hlim : storage (strength b) (2*(Real.pi/2)) = b^2 := by
    rw [show (2:ℝ)*(Real.pi/2) = Real.pi by ring, storage, Real.cos_pi, strength]
    ring
  rw [hlim] at hv'
  have initial : Tendsto (fun r => storage (strength b) (angle r)) atTop (𝓝 (b^2)) := hv'
  have later := initial.comp (tendsto_id.atTop_mul_const (Real.exp_pos (-(strength b)*t)))
  refine ⟨initial, ?_⟩
  simpa only [sub_self, Function.comp_apply, id_eq] using initial.sub later)

-- The original one-site test at J = 1 and k = 2 has H = 5.
-- An initially orthogonal phase releases five units in full relaxation.
-- Ten is the limiting energy, also the discrete proposal's transfer.
#guard_msgs (drop info) in
#check (show strength (Real.sqrt 10) = 5 ∧ storage 5 (angle 1) = 5 ∧
    storage 5 Real.pi = 10 from by
  norm_num [strength, storage, angle, Real.arctan_one,
    show (2:ℝ)*(Real.pi/4) = Real.pi/2 by ring])
end

/-! ## Alignment and a variable threshold crossing

The receiver asks whether a positive phase lies within π/2 of alignment.
This threshold is an input. Crossing it is distinct from reaching zero,
which is asymptotic. The parameter labels samples, with no registration
or memory update assumed.
-/
section
variable (b : ℝ) (d o : ℝ → ℝ) (h : Channel b d 0 o) (hb : b ≠ 0)
  (τ t Δ c : ℝ) (n : ℕ)

-- A visible discrete exchange at spacing Δ reproduces the same angles.
-- For a reversible discrete whole choose c so exp(−b²Δ/2)² + c² = 1.
#check congrArg angle (sampled h Δ n c)

#guard_msgs (drop info) in
#check (show Tendsto (phase d) atTop (𝓝 0) from by
  have hl := (aligns h hb (fun _ => 0)).div_const 2
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa [sub_eq_add_neg, ← two_mul] using hl
  have ha : Continuous angle := by unfold angle; fun_prop
  have hlim := (ha.tendsto 0).comp hd
  rw [show angle 0 = 0 by simp [angle]] at hlim
  exact hlim)

-- With the quiet boundary the entire initial bounded energy escapes
-- through the calibrated port. This is wave power, with no heat bath
-- or erasure protocol assumed.
#guard_msgs (drop info) in
#check (show Tendsto (fun T => ∫ r in (0:ℝ)..T, port b d o r ^ 2)
    atTop (𝓝 (b^2 * d 0 ^ 2 / (1 + d 0 ^ 2))) from by
  let E := fun r => b^2 * d r ^ 2 / (1 + d r ^ 2)
  have hc : Continuous d := continuous_iff_continuousAt.mpr fun r => (h r).1.continuousAt
  have ho : o = fun r => b * d r := funext fun r => by simpa using (h r).2
  have hp : Continuous (port b d o) := by
    rw [ho]
    unfold port
    fun_prop (disch := (intro r; positivity))
  have hd (r : ℝ) : HasDerivAt (fun s => -E s) (port b d o r ^ 2) r := by
    have hs := flux h r
    have hn : 1 + d r ^ 2 ≠ 0 := by positivity
    have he := ((hs.const_mul (b^2)).div (hs.const_add 1) hn).neg
    convert he using 1
    simp only [port, Pi.zero_apply]
    field_simp
    ring
  have bal (T : ℝ) : (∫ r in (0:ℝ)..T, port b d o r ^ 2) = E 0 - E T := by
    have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
      ((hp.pow 2).intervalIntegrable 0 T)
    simpa [sub_eq_add_neg, add_comm] using eq
  have hl := (aligns h hb (fun _ => 0)).div_const 2
  have hzero : Tendsto d atTop (𝓝 0) := by
    simpa [sub_eq_add_neg, ← two_mul] using hl
  have hv : Continuous (fun r : ℝ => b^2 * r^2 / (1+r^2)) := by fun_prop (disch := (intro r; positivity))
  have he : Tendsto E atTop (𝓝 0) := by
    simpa [E, Function.comp_def] using (hv.tendsto 0).comp hzero
  simp_rw [bal]
  simpa only [sub_zero] using he.const_sub (E 0))

-- The preparation d(0) = exp(b² τ/2) selects any desired crossing label.
#guard_msgs (drop info) in
#check (show d 0 = Real.exp (strength b * τ) →
    (phase d t ≤ Real.pi/2 ↔ τ ≤ t) from by
  intro h0
  have hb' : 0 < strength b := by unfold strength; positivity
  have he : d t = Real.exp (strength b * (τ-t)) := by
    rw [quiet h t, h0, ← Real.exp_add]
    unfold strength
    congr 1
    ring
  change 2 * Real.arctan (d t) ≤ Real.pi/2 ↔ _
  rw [show Real.pi/2 = 2 * Real.arctan 1 by rw [Real.arctan_one]; ring,
    mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2), Real.arctan_le_arctan_iff, he,
    Real.exp_le_one_iff, ← mul_zero (strength b), mul_le_mul_iff_right₀ hb', sub_nonpos])
end

/-! ## Finite transfer from the exact antipode

Here we explicitly extend the phase port equations to θ = π. The
finite mismatch chart above cannot supply that initial condition.
Ask for exact endpoints in a finite interval [0,T]. No monotonicity,
speed profile or upper bound on the incident wave is imposed.
-/

section
variable (H r T : ℝ) (θ I O : ℝ → ℝ) (hp : Ports H θ I O)
  (hH : 0 ≤ H) (hr : 0 < r) (hT : 0 < T)
  (hi : Continuous I) (ho : Continuous O)
  (start : θ 0 = Real.pi) (finish : θ T = 0)

-- Integrating the signed rate gives the net release 2H. The gross
-- output has to carry the supplied energy as well.
#guard_msgs (drop info) in
#check (show (∫ t in (0:ℝ)..T, O t ^ 2) = 2*H + ∫ t in (0:ℝ)..T, I t ^ 2 from by
  have hc : Continuous (fun t => O t ^ 2 - I t ^ 2) := (ho.pow 2).sub (hi.pow 2)
  have he (t : ℝ) : HasDerivAt (fun s => H * Real.cos (θ s)) (O t ^ 2 - I t ^ 2) t := by
    obtain ⟨hd, hs⟩ := hp t
    convert hd.cos.const_mul H using 1
    linear_combination (O t - I t) * hs
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => he t)
    (hc.intervalIntegrable 0 T)
  have hI : Continuous (fun t => I t ^ 2) := hi.pow 2
  have hO : Continuous (fun t => O t ^ 2) := ho.pow 2
  rw [intervalIntegral.integral_sub (hO.intervalIntegrable 0 T)
    (hI.intervalIntegrable 0 T), start, finish, Real.cos_pi, Real.cos_zero] at eq
  linarith)

-- Multiply half the squared chord from the antipode, 1 + cos θ, by a
-- decaying weight. Completing the square bounds the derivative by incoming
-- power. The auxiliary positive rate r is free.
#guard_msgs (drop info) in
#check (show 2*r*Real.exp (-(2*(H+r))*T) ≤ ∫ t in (0:ℝ)..T, I t ^ 2 from by
  let w := fun t => Real.exp (-(2*(H+r))*t)
  let V := fun t => r * w t * (1 + Real.cos (θ t))
  let D := fun t => w t * (I t ^ 2 - (I t + r * Real.sin (θ t))^2 -
      r*(H+r)*(1+Real.cos (θ t))^2)
  have he (t : ℝ) : HasDerivAt V (D t) t := by
    obtain ⟨hd, hs⟩ := hp t
    have hw := ((hasDerivAt_id' t).const_mul (-(2*(H+r)))).exp
    unfold V D w
    convert (hw.const_mul r).mul (hd.cos.const_add 1) using 1
    rw [show O t = H * Real.sin (θ t) - I t by linarith]
    linear_combination -r * (H+r) * Real.exp (-(2*(H+r))*t) *
      Real.sin_sq_add_cos_sq (θ t)
  have hθ : Continuous θ := continuous_iff_continuousAt.mpr fun t => (hp t).1.continuousAt
  have hc : Continuous D := by unfold D w; fun_prop
  have hle (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) T) : D t ≤ I t ^ 2 := by
    have hw : w t ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht.1)
    have hpos : 0 ≤ w t := (Real.exp_pos _).le
    unfold D
    refine le_trans (b := w t * I t ^ 2) ?_ (mul_le_of_le_one_left (sq_nonneg _) hw)
    exact mul_le_mul_of_nonneg_left (le_trans (sub_le_self _ (by positivity))
      (sub_le_self _ (sq_nonneg _))) hpos
  have hI : Continuous (fun t => I t ^ 2) := hi.pow 2
  have bound : (∫ t in (0:ℝ)..T, D t) ≤ ∫ t in (0:ℝ)..T, I t ^ 2 :=
    intervalIntegral.integral_mono_on hT.le (hc.intervalIntegrable 0 T)
      (hI.intervalIntegrable 0 T) hle
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => he t)
    (hc.intervalIntegrable 0 T)] at bound
  simp only [V, w, start, finish, Real.cos_pi, Real.cos_zero] at bound
  linarith)
end

-- With r = 1/(2T) the lower bound is exp(−2HT−1)/T. It is
-- strictly positive for every finite T > 0. For the ten-unit
-- transition the outgoing integral must therefore exceed ten.
section
variable (H T : ℝ) (hT : 0 < T)
#guard_msgs (drop info) in
#check
  let r := 1/(2*T)
  (show 0 < r ∧ 0 < 2*r*Real.exp (-(2*(H+r))*T) ∧
      2*r*Real.exp (-(2*(H+r))*T) = Real.exp (-(2*H)*T-1)/T from by
    unfold r
    refine ⟨by positivity, by positivity, ?_⟩
    rw [show -(2*(H+1/(2*T)))*T = -(2*H)*T-1 by field_simp; ring]
    ring)
end

/-! ## An explicit finite trajectory in the extended phase model

Take a uniform angular speed v > 0 over the interval from 0 to π/v.
The formulas extend through the endpoints so derivatives exist there.
No switch-on or switch-off mechanism is assumed. The signed parameter
s is −v for the incoming wave and v for the outgoing wave.
-/
private def sweep (v t : ℝ) := Real.pi - v*t
private def wave (H v s t : ℝ) := (H * Real.sin (v*t) + s)/2
private def budget (H v s : ℝ) := Real.pi * (H^2 + 2*s^2)/(8*v) + H*s/v

section
variable (H v s : ℝ) (hv : 0 < v)

#guard_msgs (drop info) in
#check (show Ports H (sweep v) (wave H v (-v)) (wave H v v) ∧
    sweep v 0 = Real.pi ∧ sweep v (Real.pi/v) = 0 from by
  refine ⟨?_, by simp [sweep], ?_⟩
  · intro t
    unfold sweep wave
    constructor
    · convert (((hasDerivAt_id' t).const_mul v).const_sub Real.pi) using 1
      ring
    · rw [Real.sin_pi_sub]
      ring
  · simp [sweep, mul_div_cancel₀ _ hv.ne'])

#guard_msgs (drop info) in
#check (show (∫ t in (0:ℝ)..(Real.pi/v), wave H v s t ^ 2) = budget H v s from by
  let F := fun t => (H^2+2*s^2)/8*t - H^2/(16*v)*Real.sin (2*(v*t)) -
      H*s/(2*v)*Real.cos (v*t)
  have he (t : ℝ) : HasDerivAt F (wave H v s t ^ 2) t := by
    have ht := hasDerivAt_id' t
    have hvt := ht.const_mul v
    unfold F wave
    convert ((ht.const_mul ((H^2+2*s^2)/8)).sub
      (((hvt.const_mul 2).sin).const_mul (H^2/(16*v)))).sub
      (hvt.cos.const_mul (H*s/(2*v))) using 1
    rw [Real.cos_two_mul_eq_one_sub]
    field_simp
    ring
  have hc : Continuous (fun t => wave H v s t ^ 2) := by unfold wave; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => he t)
    (hc.intervalIntegrable _ _)]
  simp only [F, budget, mul_div_cancel₀ _ hv.ne', Real.sin_two_pi, Real.cos_pi,
    mul_zero, Real.sin_zero, Real.cos_zero]
  ring)

-- Within uniform sweeps the least incident energy occurs at v = H/√2
-- for H > 0. This does not optimise over general time-dependent drives.
#guard_msgs (drop info) in
#check (show budget H v v - budget H v (-v) = 2*H ∧
    budget H v (-v) - H * (Real.pi * Real.sqrt 2 / 4 - 1) =
      Real.pi * (Real.sqrt 2 * v - H)^2 / (8*v) from by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold budget
  constructor
  · field_simp
    ring
  · field_simp
    ring_nf
    rw [hs]
    ring)
end

-- The discrete carrier bounds a net transfer. A cap on integrated
-- outgoing power is an additional physical constraint. Under a cap of
-- ten, the rescaled alignment example (J = 1/2, k = 4) still fits.
-- Use H = 7/2 and v = H. The outgoing energy need not be integral.
#guard_msgs (drop info) in
#check
  let H : ℝ := 7/2
  (show 0 < budget H H (-H) ∧ budget H H H < 10 ∧
      budget H H H - budget H H (-H) = 7 from by
    unfold budget H
    constructor
    · linarith [Real.pi_gt_three]
    constructor
    · linarith [Real.pi_lt_four]
    · ring)

/-! ## A second phase instead of a prescribed drive

Connect the two outgoing waves to the opposite inputs, reversing
one sign. The connection preserves power. This is a chosen boundary
condition on the extended phase equations. It supplies no prescribed
function of the evolution parameter. The initial angles π and π/2
place 2H in the first system and G in the second, with room for
another G. These quantities measure stored energy. The integral of
outgoing power can count the same energy as it circulates.
-/

private def coupled (H G : ℝ) (θ φ : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt θ (-(G * Real.sin (φ t))) t ∧
       HasDerivAt φ (H * Real.sin (θ t)) t

section
variable (H G : ℝ) (θ φ : ℝ → ℝ)

#guard_msgs (drop info) in
#check (show coupled H G θ φ ↔
    ∃ I O, Ports H θ I O ∧ Ports G φ O (fun t => -I t) from by
  constructor
  · intro h
    let I := fun t => (H * Real.sin (θ t) - G * Real.sin (φ t))/2
    let O := fun t => (H * Real.sin (θ t) + G * Real.sin (φ t))/2
    refine ⟨I, O, fun t => ?_, fun t => ?_⟩
    · constructor
      · convert (h t).1 using 1
        unfold I O
        ring
      · unfold I O
        ring
    · constructor
      · convert (h t).2 using 1
        unfold I O
        ring
      · unfold I O
        ring
  · rintro ⟨I, O, h₁, h₂⟩ t
    obtain ⟨hd,hs⟩ := h₁ t
    obtain ⟨he,hg⟩ := h₂ t
    constructor
    · convert hd using 1
      linarith
    · convert he using 1
      linarith)

-- Reversing the parameter also reflects the second phase.
#guard_msgs (drop info) in
#check (show coupled H G θ φ → coupled H G (fun t => θ (-t)) (fun t => -φ (-t)) from by
  intro h t
  have hn := (hasDerivAt_id' t).neg
  constructor
  · convert (h (-t)).1.comp t hn using 1
    · rfl
    rw [Real.sin_neg]
    ring
  · convert ((h (-t)).2.comp t hn).neg using 1
    · rfl
    ring)
end

/-! ### Necessity of spare capacity

Conservation excludes G < 2H. At equality the two systems would
simultaneously have to reach their respective energy extrema. An
exponential lower bound keeps the first energy positive at every
finite nonnegative label. With room to spare, conservation fixes
the speed at any complete transfer. It is strictly positive, so
no such crossing can be a lasting alignment.
-/
section
variable (H G : ℝ) (θ φ : ℝ → ℝ) (h : coupled H G θ φ)
  (hH : 0 < H) (hG : 0 < G)
  (hθ : θ 0 = Real.pi) (hφ : φ 0 = Real.pi/2)

#guard_msgs (drop info) in
#check (show ∀ T : ℝ, 0 ≤ T → storage H (θ T) = 0 →
    2*H < G ∧ (deriv θ T)^2 = G^2 - (2*H)^2 ∧ deriv θ T ≠ 0 from by
  let E := fun t => storage H (θ t) + storage G (φ t)
  have he (t : ℝ) : HasDerivAt E 0 t := by
    obtain ⟨ha,hb⟩ := h t
    unfold E storage
    convert ((ha.cos.const_sub 1).const_mul H).add ((hb.cos.const_sub 1).const_mul G) using 1
    ring
  have conserved (t : ℝ) : storage H (θ t) + storage G (φ t) = 2*H + G := by
    have hu := is_const_of_deriv_eq_zero (fun t => (he t).differentiableAt)
      (fun t => (he t).deriv) t 0
    simp only [E, hθ, hφ, storage, Real.cos_pi, Real.cos_pi_div_two] at hu
    unfold storage
    linarith
  intro T ht hz
  have hcos : G * Real.cos (φ T) = -(2*H) := by
    have heq := conserved T
    rw [hz, storage] at heq
    linarith
  have hge : 2*H ≤ G := by nlinarith [Real.neg_one_le_cos (φ T)]
  have hspeed : (deriv θ T)^2 = G^2 - (2*H)^2 := by
    rw [((h T).1).deriv, neg_sq, mul_pow, Real.sin_sq, mul_sub, mul_one, ← mul_pow,
      hcos, neg_sq]
  have hroom : 2*H < G := by
    refine hge.lt_of_ne (fun heq => ?_)
    have eq (t : ℝ) : G * (1 + Real.cos (φ t)) = storage H (θ t) := by
      have hh := conserved t
      unfold storage at *
      linarith
    let f := fun t => Real.exp ((H+G)*t) * storage H (θ t)
    let rateAt := fun t => Real.exp ((H+G)*t) *
      ((H+G)*storage H (θ t) - H*G*Real.sin (θ t)*Real.sin (φ t))
    have hd (t : ℝ) : HasDerivAt f (rateAt t) t := by
      unfold f rateAt storage
      convert (((hasDerivAt_id' t).const_mul (H+G)).exp).mul
        (((h t).1.cos.const_sub 1).const_mul H) using 1
      ring
    have hm : Monotone f := by
      apply monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
      intro t
      rw [(hd t).deriv]
      apply mul_nonneg (Real.exp_pos _).le
      have hxy : Real.sin (θ t) * Real.sin (φ t) ≤
          (1 - Real.cos (θ t)) + (1 + Real.cos (φ t)) := by
        nlinarith [sq_nonneg (Real.sin (θ t) - Real.sin (φ t)),
          sq_nonneg (1 - Real.cos (θ t)), sq_nonneg (1 + Real.cos (φ t)),
          Real.sin_sq_add_cos_sq (θ t), Real.sin_sq_add_cos_sq (φ t)]
      have hh := mul_le_mul_of_nonneg_left hxy (mul_pos hH hG).le
      have hs := congrArg (fun r => H*r) (eq t)
      unfold storage at hs ⊢
      linarith
    have impossible := hm ht
    simp only [f, hz, mul_zero, hθ] at impossible
    simp only [storage, Real.cos_pi, Real.exp_zero, one_mul] at impossible
    linarith
  refine ⟨hroom, hspeed, fun hz' => ?_⟩
  rw [hz'] at hspeed
  nlinarith [mul_pos (sub_pos.mpr hroom) (show 0 < G + 2*H by positivity)])
end

/-! ### A full trajectory when G > 2H

Parameterise by the amount s through which the first phase has
turned. Energy conservation fixes cos φ. Taking the branch with
sin φ positive gives a positive speed v. The inverse of the integral
of 1/v is the phase advance at a given evolution label.
-/
private def ratio (H G s : ℝ) := -H * (1 - Real.cos s) / G
private def speed (H G s : ℝ) := G * Real.sqrt (1 - ratio H G s ^ 2)
private def travel (H G s : ℝ) := ∫ u in (0:ℝ)..s, (speed H G u)⁻¹

section
variable (H G : ℝ) (hH : 0 < H) (hroom : 2*H < G)
#guard_msgs (drop info) in
#check (show ∃ θ φ : ℝ → ℝ, coupled H G θ φ ∧ θ 0 = Real.pi ∧ φ 0 = Real.pi/2 ∧
    0 < travel H G Real.pi ∧ travel H G Real.pi < travel H G (2*Real.pi) ∧
    θ (travel H G Real.pi) = 0 ∧ storage G (φ (travel H G Real.pi)) = G + 2*H ∧
    θ (travel H G (2*Real.pi)) = -Real.pi ∧ φ (travel H G (2*Real.pi)) = Real.pi/2 ∧
    StrictAnti θ from by
  have hG : 0 < G := by linarith
  have hq (s : ℝ) : -1 < ratio H G s ∧ ratio H G s < 1 := by
    unfold ratio
    rw [lt_div_iff₀ hG, div_lt_iff₀ hG]
    constructor <;> nlinarith [Real.neg_one_le_cos s, Real.cos_le_one s]
  have hs (s : ℝ) : 0 < 1 - ratio H G s ^ 2 := by
    obtain ⟨hl,hu⟩ := hq s
    nlinarith
  have hv (s : ℝ) : 0 < speed H G s :=
    mul_pos hG (Real.sqrt_pos.mpr (hs s))
  have hvle (s : ℝ) : speed H G s ≤ G := by
    apply mul_le_of_le_one_right hG.le
    exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (ratio H G s)])
  have hc : Continuous (fun s => (speed H G s)⁻¹) := by
    have hc' : Continuous (speed H G) := by unfold speed ratio; fun_prop
    exact hc'.inv₀ (fun s => (hv s).ne')
  have hd (s : ℝ) : HasDerivAt (travel H G) (speed H G s)⁻¹ s :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have ht : StrictMono (travel H G) := strictMono_of_deriv_pos fun s => by
    rw [(hd s).deriv]
    exact inv_pos.mpr (hv s)
  have ht0 : travel H G 0 = 0 := by simp [travel]
  have htc : Continuous (travel H G) := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  have hbound : Monotone (fun s => travel H G s - s/G) := by
    have hdiff (s : ℝ) : HasDerivAt (fun x => travel H G x - x/G)
        ((speed H G s)⁻¹ - 1/G) s := (hd s).sub ((hasDerivAt_id' s).div_const G)
    apply monotone_of_deriv_nonneg (fun s => (hdiff s).differentiableAt)
    intro s
    rw [(hdiff s).deriv, one_div, sub_nonneg]
    simpa only [one_div] using one_div_le_one_div_of_le (hv s) (hvle s)
  have onto : Function.Surjective (travel H G) := by
    intro t
    rcases le_total 0 t with hp | hn
    · have hpos := mul_nonneg hp hG.le
      have hh := hbound hpos
      simp only [ht0, zero_div, sub_zero, mul_div_cancel_right₀ _ hG.ne'] at hh
      have hmem : t ∈ Set.Icc (travel H G 0) (travel H G (t*G)) := ⟨by linarith, by linarith⟩
      obtain ⟨u, _, hu⟩ := intermediate_value_Icc hpos htc.continuousOn hmem
      exact ⟨u, hu⟩
    · have hneg := mul_nonpos_of_nonpos_of_nonneg hn hG.le
      have hh := hbound hneg
      simp only [ht0, zero_div, sub_zero, mul_div_cancel_right₀ _ hG.ne'] at hh
      have hmem : t ∈ Set.Icc (travel H G (t*G)) (travel H G 0) := ⟨by linarith, by linarith⟩
      obtain ⟨u, _, hu⟩ := intermediate_value_Icc hneg htc.continuousOn hmem
      exact ⟨u, hu⟩
  let turn := (StrictMono.orderIsoOfSurjective (travel H G) ht onto).symm
  have hl (s : ℝ) : turn (travel H G s) = s := turn.apply_symm_apply s
  have hr (t : ℝ) : travel H G (turn t) = t := turn.symm_apply_apply t
  have hturn (t : ℝ) : HasDerivAt turn (speed H G (turn t)) t := by
    have ht' := HasDerivAt.of_local_left_inverse turn.continuous.continuousAt
      (hd (turn t)) (inv_ne_zero (hv _).ne') (Eventually.of_forall hr)
    simpa using ht'
  have hzero : turn 0 = 0 := by simpa [ht0] using hl 0
  refine ⟨fun t => Real.pi - turn t, fun t => Real.arccos (ratio H G (turn t)), ?_,
    by simp [hzero], by simp [hzero, ratio], ht0 ▸ ht Real.pi_pos,
    ht (by linarith [Real.pi_pos]), by simp [hl], ?_, ?_, by simp [hl, ratio],
    fun _ _ hab => sub_lt_sub_left (turn.strictMono hab) _⟩
  · intro t
    have hqt := hq (turn t)
    constructor
    · rw [Real.sin_arccos]
      convert (hturn t).const_sub Real.pi using 1
      rfl
    · have hrat := (((hturn t).cos.const_sub 1).const_mul (-H)).div_const G
      have hder := (Real.hasDerivAt_arccos hqt.1.ne' hqt.2.ne).comp t hrat
      convert hder using 1
      · rfl
      rw [Real.sin_pi_sub]
      unfold speed
      have hnn := (Real.sqrt_pos.mpr (hs (turn t))).ne'
      field_simp
  · dsimp only
    rw [hl, storage, Real.cos_arccos (hq _).1.le (hq _).2.le, ratio, Real.cos_pi]
    field_simp
    ring
  · dsimp only
    rw [hl]
    ring)
end

/-! With G = 10 the receiver initially has ten units free. For H = 5
these checks exclude complete transfer at any finite label. For
H = 7/2 the trajectory transfers seven units, strictly crosses
alignment, then brings the energy back. A return from π to −π is
a full turn. This exchange supplies a pulse but no enduring lock.
A bound on free storage is different from the earlier bound on
integrated outgoing power. -/
#guard (10 : ℚ)^2 - (2 * 5)^2 = 0 ∧ (10 : ℚ)^2 - (2 * (7/2))^2 = 51

/-! ## Can the first phase retain a direction?

Keep the same two storage laws and change the connection. A third
wave carries the sum of the two responses away under quiet input.
At the junction (o,p,a) arrive and (i,j,b) leave. Here o,p leave
the two systems and a comes from outside. This particular scattering
matrix is an assumption. Its square is the identity and it preserves
instantaneous power.
-/

private def junction (o p a i j b : ℝ) : Prop :=
  3*i = o - 2*p + 2*a ∧ 3*j = p - 2*o + 2*a ∧ 3*b = 2*o + 2*p + a

private def routed (H G : ℝ) (θ φ A B : ℝ → ℝ) : Prop :=
  ∃ i j o p, Ports H θ i o ∧ Ports G φ j p ∧
    ∀ t, junction (o t) (p t) (A t) (i t) (j t) (B t)

-- A second channel, with incoming C and outgoing D, can couple to
-- the difference of the two responses. Its gain k is zero for this
-- junction. We will vary k below to test the stability of the readout.
private def exterior (H G k : ℝ) (θ φ A B C D : ℝ → ℝ) : Prop :=
  ∀ t, A t + B t = H * Real.sin (θ t) + G * Real.sin (φ t) ∧
       C t + D t = k * (H * Real.sin (θ t) - G * Real.sin (φ t)) ∧
       HasDerivAt θ (A t - B t + k*(C t - D t)) t ∧
       HasDerivAt φ (A t - B t - k*(C t - D t)) t

private def shared (H G : ℝ) (θ φ A B : ℝ → ℝ) : Prop :=
  exterior H G 0 θ φ A B 0 0

section
variable (o p a i j b H G : ℝ) (θ φ A B : ℝ → ℝ)
#guard_msgs (drop info) in
#check (show junction o p a i j b →
    junction i j b o p a ∧ i^2 + j^2 + b^2 = o^2 + p^2 + a^2 from by
  rintro ⟨hi,hj,hb⟩
  constructor
  · unfold junction
    exact ⟨by linarith, by linarith, by linarith⟩
  · linear_combination
      ((3*i + (o-2*p+2*a))/9)*hi + ((3*j + (p-2*o+2*a))/9)*hj +
      ((3*b + (2*o+2*p+a))/9)*hb)

#guard_msgs (drop info) in
#check (show routed H G θ φ A B ↔ shared H G θ φ A B from by
  constructor
  · rintro ⟨i,j,o,p,h,l,hj⟩ t
    obtain ⟨hd,hs⟩ := h t
    obtain ⟨he,hg⟩ := l t
    obtain ⟨h₁,h₂,h₃⟩ := hj t
    simp only [zero_mul, add_zero, sub_zero, Pi.zero_apply]
    exact ⟨by linarith, trivial, by convert hd using 1; linarith, by convert he using 1; linarith⟩
  · intro hx
    let f := fun t => H * Real.sin (θ t)
    let g := fun t => G * Real.sin (φ t)
    let d := fun t => A t - B t
    refine ⟨fun t => (f t + d t)/2, fun t => (g t + d t)/2,
      fun t => (f t - d t)/2, fun t => (g t - d t)/2, ?_, ?_, ?_⟩
    · intro t
      constructor
      · convert (hx t).2.2.1 using 1
        unfold d
        ring
      · unfold f
        ring
    · intro t
      constructor
      · convert (hx t).2.2.2 using 1
        unfold d
        ring
      · unfold g
        ring
    · intro t
      have hh : A t + B t = f t + g t := (hx t).1
      unfold junction d
      exact ⟨by linarith, by linarith, by linarith⟩)

-- Equal angular rates preserve the initial separation, even under
-- incoming disturbances. The second phase supplies the direction.
#guard_msgs (drop info) in
#check (show shared H G θ φ A B → ∀ t, θ t - φ t = θ 0 - φ 0 from by
  intro hx t
  have hd (s : ℝ) : HasDerivAt (fun r => θ r - φ r) 0 s := by
    simpa [Pi.sub_def] using (hx s).2.2.1.sub (hx s).2.2.2
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0)

-- Mirror preparations have the same energy readings at both phases
-- and the same outgoing power. Signed wave amplitudes can tell them apart.
#guard_msgs (drop info) in
#check (show shared H G θ φ A B →
    shared H G (fun t => 2*Real.pi - θ t) (-φ) (-A) (-B) ∧
    ∀ t, storage H (2*Real.pi - θ t) = storage H (θ t) ∧
      storage G (-φ t) = storage G (φ t) ∧ (-B t)^2 = B t^2 from by
  intro hx
  refine ⟨?_, by simp [storage, Real.cos_two_pi_sub]⟩
  intro t
  obtain ⟨hs,_,hd,he⟩ := hx t
  simp only [Pi.neg_apply, Real.sin_two_pi_sub, Real.sin_neg, Pi.zero_apply,
    zero_mul, add_zero, sub_zero] at *
  exact ⟨by linarith, trivial, by convert hd.const_sub (2*Real.pi) using 1; ring,
    by convert he.neg using 1; ring⟩)
end

/-! ### A collective coordinate with a finite initial mismatch

Write H = R cos α and G = R sin α with 0 < α < π/2. Then
R² = H² + G². At separation π/2 the sum of the two responses
is R sin u, where θ = α + u. The combined storage has a constant
part H + G − R and an exchangeable part R (1 − cos u).
-/
section
variable (R α : ℝ) (u A B : ℝ → ℝ)
#guard_msgs (drop info) in
#check (show
    (shared (R * Real.cos α) (R * Real.sin α)
      (fun t => α + u t) (fun t => α + u t - Real.pi/2) A B ↔ Ports R u A B) ∧
    ∀ t, storage (R * Real.cos α) (α + u t) +
      storage (R * Real.sin α) (α + u t - Real.pi/2) =
      R * Real.cos α + R * Real.sin α - R + storage R (u t) from by
  let f := fun t => R * Real.cos α * Real.sin (α + u t)
  let g := fun t => R * Real.sin α * Real.sin (α + u t - Real.pi/2)
  have he (t : ℝ) : f t + g t = R * Real.sin (u t) := by
    unfold f g
    rw [Real.sin_sub_pi_div_two, Real.sin_add, Real.cos_add]
    linear_combination R * Real.sin (u t) * (Real.sin_sq_add_cos_sq α)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro hx t
    obtain ⟨hs,_,hd,_⟩ := hx t
    exact ⟨by simpa using hd.sub_const α, hs.trans (he t)⟩
  · intro hp t
    obtain ⟨hd,hs⟩ := hp t
    exact ⟨hs.trans (he t).symm, by simp, by simpa using hd.const_add α,
      by simpa using (hd.const_add α).sub_const (Real.pi/2)⟩
  · intro t
    unfold storage
    rw [Real.cos_sub_pi_div_two, Real.cos_add, Real.sin_add]
    linear_combination -R * Real.cos (u t) * (Real.sin_sq_add_cos_sq α))
end

-- The common mode can start at any v strictly between −π and π.
-- In particular v = π − α starts the first phase exactly at π.
-- The same finite channel run backwards supplies a controlled return.
section
variable (b v : ℝ) (hb : b ≠ 0) (hl : -Real.pi < v) (hu : v < Real.pi)
#guard_msgs (drop info) in
#check (show ∃ u B, Ports (strength b) u 0 B ∧
    Ports (strength b) (fun t => u (-t)) (fun t => B (-t)) 0 ∧
    u 0 = v ∧ Tendsto u atTop (𝓝 0) ∧ Continuous B from by
  let a := Real.tan (v/2)
  let d := fun t => a * Real.exp (-(b^2/2)*t)
  let o := fun t => b * d t
  have h : Channel b d 0 o := solution b a
  have hp : Ports (strength b) (phase d) 0 (port b d o) := by
    intro t
    have hd := (h t).1
    simp only [Pi.zero_apply, mul_zero] at hd
    constructor
    · convert ((Real.hasDerivAt_arctan (d t)).comp t hd).const_mul 2 using 1
      · rfl
      simp only [Pi.zero_apply, port, o]
      ring
    · simp only [Pi.zero_apply, port, o, phase, Function.comp_apply,
        angle, strength, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
      have hs : Real.sqrt (1 + d t ^ 2) ^ 2 = 1 + d t ^ 2 := Real.sq_sqrt (by positivity)
      field_simp
      rw [hs]
      ring
  refine ⟨phase d, port b d o, hp, ?_, ?_, ?_, ?_⟩
  · intro t
    obtain ⟨hd,hs⟩ := hp (-t)
    constructor
    · convert hd.comp t (hasDerivAt_id' t).neg using 1
      · rfl
      simp
    · simpa using hs
  · have h₀ : d 0 = a := by simp [d]
    simp only [phase, Function.comp_apply, angle, h₀, a,
      Real.arctan_tan (show -(Real.pi / 2) < v / 2 by linarith)
        (show v / 2 < Real.pi / 2 by linarith)]
    ring
  · have hd : Tendsto d atTop (𝓝 0) := by
      simpa [sub_eq_add_neg, ← two_mul] using (aligns h hb (fun _ => 0)).div_const 2
    have ha : Continuous angle := by unfold angle; fun_prop
    have hh := (ha.tendsto 0).comp hd
    rw [show angle 0 = 0 by simp [angle]] at hh
    exact hh
  · have hc : Continuous d := continuous_iff_continuousAt.mpr fun t => (h t).1.continuousAt
    unfold port o
    fun_prop (disch := (intro t; positivity)))
end

/-! ### Reading the direction at the first phase

Start at (π,π/2) or (π,−π/2). A detector of the sine of the
first phase initially sees zero in both cases. With quiet input its
limiting values have opposite signs. The stored energy available
to the common channel tends to zero, leaving a positive margin
R − H against a disturbance in that channel.
-/
section
variable (R α : ℝ) (hR : 0 < R) (ha : 0 < α) (ha' : α < Real.pi/2)
  (u A B : ℝ → ℝ)
#guard_msgs (drop info) in
#check (show u 0 = Real.pi - α → Tendsto u atTop (𝓝 0) →
    let θ := fun t => α + u t
    let φ := fun t => θ t - Real.pi/2
    θ 0 = Real.pi ∧ 2*Real.pi - θ 0 = Real.pi ∧ φ 0 = Real.pi/2 ∧
    0 < Real.sin α ∧
    Tendsto (fun t => Real.sin (θ t)) atTop (𝓝 (Real.sin α)) ∧
    Tendsto (fun t => Real.sin (2*Real.pi - θ t)) atTop (𝓝 (-Real.sin α)) ∧
    ∀ᶠ t in atTop, storage R (u t) < (R - R * Real.cos α)/2 from by
  intro hi hlim θ φ
  have hs : Tendsto (fun t => Real.sin (θ t)) atTop (𝓝 (Real.sin α)) := by
    have hh : Tendsto θ atTop (𝓝 α) := by simpa [θ] using hlim.const_add α
    exact (Real.continuous_sin.tendsto α).comp hh
  refine ⟨by simp [θ,hi], by simp [θ,hi]; ring, by simp [φ,θ,hi]; ring,
    Real.sin_pos_of_pos_of_lt_pi ha (by linarith), hs, ?_, ?_⟩
  · simp only [Real.sin_two_pi_sub]
    exact hs.neg
  · have he : Continuous (storage R) := by unfold storage; fun_prop
    apply ((he.tendsto 0).comp hlim).eventually (gt_mem_nhds ?_)
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (le_refl 0) ha'.le ha
    rw [Real.cos_zero] at hc
    simp only [storage, Real.cos_zero]
    nlinarith)

-- The energy budget here is the sum of remaining collective storage
-- at s and incident energy until t. With less than R − H, neither
-- mirrored reading can reach zero. The statement applies at every
-- later label for which the budget holds.
#guard_msgs (drop info) in
#check (show Ports R u A B → Continuous A → Continuous B →
    ∀ s t : ℝ, s ≤ t →
    storage R (u s) + (∫ r in s..t, A r ^ 2) < R - R * Real.cos α →
    0 < Real.sin (α + u t) ∧ Real.sin (2*Real.pi - (α + u t)) < 0 from by
  intro hp hi ho s t hst hbudget
  have hd (r : ℝ) : HasDerivAt (fun x => storage R (u x)) (A r ^ 2 - B r ^ 2) r := by
    obtain ⟨hu,he⟩ := hp r
    unfold storage
    convert (hu.cos.const_sub 1).const_mul R using 1
    linear_combination (A r - B r) * he
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    (((hi.pow 2).sub (ho.pow 2)).intervalIntegrable s t)
  have hin : Continuous (fun r => A r ^ 2) := hi.pow 2
  have hout' : Continuous (fun r => B r ^ 2) := ho.pow 2
  rw [intervalIntegral.integral_sub (hin.intervalIntegrable s t)
    (hout'.intervalIntegrable s t)] at he
  have hout : 0 ≤ ∫ r in s..t, B r ^ 2 :=
    intervalIntegral.integral_nonneg hst (fun _ _ => sq_nonneg _)
  have hc : Real.cos α < Real.cos (u t) := by
    have hh : storage R (u t) < R - R * Real.cos α := by linarith
    unfold storage at hh
    exact (mul_lt_mul_iff_right₀ hR).mp (by linarith)
  have hca : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha'⟩
  have hsa := Real.sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hs : -Real.sin α < Real.sin (u t) := by
    nlinarith [Real.sin_sq_add_cos_sq α, Real.sin_sq_add_cos_sq (u t),
      mul_pos (sub_pos.mpr hc) (show 0 < Real.cos (u t) + Real.cos α by linarith)]
  rw [Real.sin_two_pi_sub, Real.sin_add]
  have hpos := add_pos (mul_pos hsa (sub_pos.mpr hc)) (mul_pos hca (sub_pos.mpr hs))
  constructor <;> linarith)

-- Equality is attainable with the reverse quiet solution at v = −α.
-- The combined budget includes the storage at the start of the return.
-- That contribution tends to zero as the start recedes to −∞.
#guard_msgs (drop info) in
#check (show Ports R u A 0 → Continuous A → u 0 = -α →
    ∀ s : ℝ, storage R (u s) + (∫ r in s..(0:ℝ), A r ^ 2) = R - R * Real.cos α ∧
      Real.sin (α + u 0) = 0 from by
  intro hp hi hu s
  have hd (t : ℝ) : HasDerivAt (fun x => storage R (u x)) (A t ^ 2) t := by
    obtain ⟨ht,he⟩ := hp t
    simp only [Pi.zero_apply, sub_zero, add_zero] at ht he
    unfold storage
    convert (ht.cos.const_sub 1).const_mul R using 1
    linear_combination A t * he
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((hi.pow 2).intervalIntegrable s 0)
  rw [hu, storage, storage, Real.cos_neg] at hh
  exact ⟨by unfold storage; linarith, by simp [hu]⟩)
end

/-! This protects a local readout against disturbances at the common
port. The initial separation carries the sign already. A second
independent input could change that separation. Neither a permanent
loss of the outgoing wave nor a thermodynamic registration follows
from the junction equations. -/

/-! ### What if the separation can move?

Use the sum of the two responses as before, and couple their
difference to a second exterior with amplitude gain k. A and C
arrive, B and D leave. Here k is a wave coupling, independent of
the earlier quartet coefficient. The same k in the angular rates
and in the second wave makes the power balance exact. This choice
of interaction lets us vary the number of independent responses
the exterior can carry without changing either storage law.
-/

section
variable (H G k : ℝ) (θ φ A B C D : ℝ → ℝ)

#guard_msgs (drop info) in
#check (show exterior H G k θ φ A B C D →
    exterior H G k (fun t => θ (-t)) (fun t => φ (-t))
      (fun t => B (-t)) (fun t => A (-t)) (fun t => D (-t)) (fun t => C (-t)) ∧
    ∀ t, HasDerivAt (fun s => storage H (θ s) + storage G (φ s))
      (A t ^ 2 + C t ^ 2 - (B t ^ 2 + D t ^ 2)) t from by
  intro hx
  constructor
  · intro t
    obtain ⟨ha,hc,hd,he⟩ := hx (-t)
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · convert hd.comp t (hasDerivAt_id' t).neg using 1
      · rfl
      ring
    · convert he.comp t (hasDerivAt_id' t).neg using 1
      · rfl
      ring
  · intro t
    obtain ⟨ha,hc,hd,he⟩ := hx t
    unfold storage
    convert ((hd.cos.const_sub 1).const_mul H).add ((he.cos.const_sub 1).const_mul G) using 1
    linear_combination (A t - B t)*ha + (C t - D t)*hc)

-- First bound how fast the separation can drift. The sum response
-- cancels from its derivative. Next complete the square in the
-- second response. Whenever |H sin θ| ≥ m, at least 4 k² m²/(1+k²)
-- of power escapes under quiet inputs.
#guard_msgs (drop info) in
#check (show exterior H G k θ φ 0 B 0 D → 0 < H → 0 < G →
    ∀ s t : ℝ, s ≤ t →
    (θ s - φ s = Real.pi/2 →
      G - (storage H (θ s) + storage G (φ s)) ≤
        G * (Real.sin (θ t) + 2*k^2*(H+G)*(t-s))) ∧
    (k ≠ 0 → ∀ m : ℝ, 0 < m →
      (∀ r ∈ Set.Icc s t, m ≤ |H * Real.sin (θ r)|) →
      t - s ≤ (1+k^2) * (storage H (θ s) + storage G (φ s)) / (4*k^2*m^2)) from by
  intro hx hH hG s t hst
  let E := fun r => storage H (θ r) + storage G (φ r)
  have hu (r : ℝ) : HasDerivAt E (-(B r ^ 2 + D r ^ 2)) r := by
    obtain ⟨ha,hc,hd,he⟩ := hx r
    simp only [Pi.zero_apply, zero_add, zero_sub] at ha hc hd he
    unfold E storage
    convert ((hd.cos.const_sub 1).const_mul H).add ((he.cos.const_sub 1).const_mul G) using 1
    linear_combination -B r * ha - D r * hc
  constructor
  · intro hsep
    let gap := fun r => θ r - φ r
    have hg (r : ℝ) : HasDerivAt gap
        (-(2*k^2)*(H * Real.sin (θ r) - G * Real.sin (φ r))) r := by
      obtain ⟨_,hc,ha,hb⟩ := hx r
      simp only [Pi.zero_apply, zero_add] at hc ha hb
      convert ha.sub hb using 1
      rw [hc]
      ring
    have hbound (r : ℝ) (_ : r ∈ Set.univ) : ‖deriv gap r‖ ≤ 2*k^2*(H+G) := by
      rw [(hg r).deriv, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ 2*k^2)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply abs_le.mpr
      constructor <;> nlinarith [Real.neg_one_le_sin (θ r), Real.sin_le_one (θ r),
        Real.neg_one_le_sin (φ r), Real.sin_le_one (φ r)]
    have hg' := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun r _ => (hg r).differentiableAt) hbound (Set.mem_univ s) (Set.mem_univ t)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] at hg'
    have hcos := Real.abs_cos_sub_cos_le (θ t - Real.pi/2) (φ t)
    rw [Real.cos_sub_pi_div_two, show θ t - Real.pi/2 - φ t = gap t - gap s by
      unfold gap; linarith] at hcos
    have hrel := (abs_le.mp (hcos.trans hg')).1
    have hE : Antitone E := by
      apply antitone_of_deriv_nonpos (fun r => (hu r).differentiableAt)
      intro r
      rw [(hu r).deriv]
      exact neg_nonpos.mpr (by positivity)
    have hle := hE hst
    unfold E at hle
    have hn : 0 ≤ storage H (θ t) := mul_nonneg hH.le (sub_nonneg.mpr (Real.cos_le_one _))
    unfold storage at *
    linarith [mul_le_mul_of_nonneg_left hrel hG.le]
  intro hk m hm hread
  let F := fun r => (1+k^2) * E r + 4*k^2*m^2*r
  have hd (r : ℝ) : HasDerivAt F (4*k^2*m^2 - (1+k^2)*(B r ^ 2 + D r ^ 2)) r := by
    unfold F
    convert ((hu r).const_mul (1+k^2)).add ((hasDerivAt_id' r).const_mul (4*k^2*m^2)) using 1
    ring
  have hf : Differentiable ℝ F := fun r => (hd r).differentiableAt
  have hanti : AntitoneOn F (Set.Icc s t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc s t) hf.continuous.continuousOn hf.differentiableOn
    intro r hr
    rw [(hd r).deriv]
    let x := H * Real.sin (θ r)
    let y := G * Real.sin (φ r)
    have h₁ : B r = x + y := by simpa [x,y] using (hx r).1
    have h₂ : D r = k * (x - y) := by simpa [x,y] using (hx r).2.1
    have hm' : m^2 ≤ x^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ hm.le (hread r (interior_subset hr)) 2
    rw [h₁,h₂]
    linear_combination 4*k^2*hm' + sq_nonneg ((1-k^2)*x + (1+k^2)*y)
  have he := hanti (Set.left_mem_Icc.mpr hst) (Set.right_mem_Icc.mpr hst) hst
  have hn : 0 ≤ E t := add_nonneg
    (mul_nonneg hH.le (sub_nonneg.mpr (Real.cos_le_one _)))
    (mul_nonneg hG.le (sub_nonneg.mpr (Real.cos_le_one _)))
  apply (le_div_iff₀ (by positivity : 0 < 4*k^2*m^2)).mpr
  change _ ≤ (1+k^2) * E s
  unfold F at he
  linarith [mul_nonneg (show 0 ≤ 1+k^2 by positivity) hn])
end

/-! Any nonzero gain therefore rules out a fixed positive reading
margin lasting forever under quiet inputs. This duration bound
does not say that the sign must reverse or that a clock ticks. -/

/-! Take H = 3 and G = 4 at the resting configuration of the shared
channel. Then R = 5, the energy is 2 and H sin θ is 12/5. For a
signal threshold of 6/5, the first inequality above guarantees the
signal through 1/(140 k²) for k ≠ 0. The second excludes an unbroken
signal beyond 25(1+k²)/(72 k²). Both bounds grow as the inverse
square of a small amplitude gain. These are bounds on the evolution
parameter for any solution, with no registration rule imposed. -/
section
variable (k Δ z : ℝ)
#guard_msgs (drop info) in
#check (show
    (let α := Real.arctan (4/3)
     storage 3 α + storage 4 (α - Real.pi/2) = 2 ∧ 3 * Real.sin α = 12/5) ∧
    (4 - 2 ≤ 4 * (z + 2*k^2*(3+4)*Δ) → 140*k^2*Δ ≤ 1 → 6/5 ≤ 3*z) ∧
    (Δ ≤ (1+k^2)*2/(4*k^2*(6/5)^2) → Δ ≤ 25*(1+k^2)/(72*k^2)) from by
  refine ⟨?_, by intros; linarith, ?_⟩
  · have hs : Real.sqrt (1 + (4/3:ℝ)^2) = 5/3 :=
      (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
    simp only [storage, Real.cos_sub_pi_div_two, Real.cos_arctan, Real.sin_arctan, hs]
    norm_num
  · intro h
    convert h using 1
    ring)
end

/-! ### Global dynamics with both inputs quiet

The two angular rates form a bounded Lipschitz vector field in the
maximum norm. Apply the same global evolution result used for the
harmonic model. Specifying both angles at any one label fixes the
entire path. We use real lifts of the angles throughout.
-/

section
variable (H G k θ₀ φ₀ : ℝ)
#guard_msgs (drop info) in
#check (show ∃ θ φ B D : ℝ → ℝ,
    exterior H G k θ φ 0 B 0 D ∧ θ 0 = θ₀ ∧ φ 0 = φ₀ ∧
    ∀ θ' φ' B' D' : ℝ → ℝ, exterior H G k θ' φ' 0 B' 0 D' →
      ∀ s : ℝ, θ' s = θ s → φ' s = φ s → θ' = θ ∧ φ' = φ ∧ B' = B ∧ D' = D from by
  let L : NNReal := ⟨(1+k^2) * (|H| + |G|), by positivity⟩
  let drive := fun x y : ℝ => (-(x+y) - k*(k*(x-y)), -(x+y) + k*(k*(x-y)))
  let v := fun p : ℝ × ℝ => drive (H * Real.sin p.1) (G * Real.sin p.2)
  have bound (x y r : ℝ) (hx : |x| ≤ |H| * r) (hy : |y| ≤ |G| * r) :
      ‖drive x y‖ ≤ L*r := by
    have ha := (abs_add_le x y).trans (add_le_add hx hy)
    have hd := (abs_sub x y).trans (add_le_add hx hy)
    rw [show (L : ℝ) = (1+k^2) * (|H| + |G|) by rfl]
    simp only [drive, Prod.norm_def, Real.norm_eq_abs, max_le_iff]
    rw [abs_le] at ha hd
    have hh := mul_le_mul_of_nonneg_left hd.1 (sq_nonneg k)
    have hu := mul_le_mul_of_nonneg_left hd.2 (sq_nonneg k)
    constructor <;> apply abs_le.mpr <;> constructor <;> linarith
  have hL (p : ℝ × ℝ) : ‖v p‖ ≤ L := by
    rw [← mul_one (L : ℝ)]
    apply bound <;> rw [abs_mul] <;> exact mul_le_mul_of_nonneg_left
      (Real.abs_sin_le_one _) (abs_nonneg _)
  have hv : LipschitzWith L v := by
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro p q
    have hdiff : v p - v q =
        drive (H * (Real.sin p.1 - Real.sin q.1)) (G * (Real.sin p.2 - Real.sin q.2)) := by
      ext <;> simp only [v, drive, Prod.fst_sub, Prod.snd_sub] <;> ring
    rw [hdiff]
    apply bound
    · rw [abs_mul, Prod.norm_def]
      exact mul_le_mul_of_nonneg_left ((Real.abs_sin_sub_sin_le _ _).trans (le_max_left _ _))
        (abs_nonneg H)
    · rw [abs_mul, Prod.norm_def]
      exact mul_le_mul_of_nonneg_left ((Real.abs_sin_sub_sin_le _ _).trans (le_max_right _ _))
        (abs_nonneg G)
  obtain ⟨p,hp,hd⟩ := HilbertSpine.Harmonic.bounded_evolution v L L hv hL (θ₀,φ₀)
  let B := fun t => H * Real.sin (p t).1 + G * Real.sin (p t).2
  let D := fun t => k * (H * Real.sin (p t).1 - G * Real.sin (p t).2)
  refine ⟨fun t => (p t).1, fun t => (p t).2, B, D, ?_, by simp [hp], by simp [hp], ?_⟩
  · intro t
    have h₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hd t)
    have h₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hd t)
    simp only [Pi.zero_apply, zero_add, zero_sub, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
    exact ⟨rfl,rfl,h₁,h₂⟩
  · intro θ φ B' D' h s hs hs'
    let q := fun t => (θ t, φ t)
    have hq (t : ℝ) : HasDerivAt q (v (q t)) t := by
      obtain ⟨hb,hc,h₁,h₂⟩ := h t
      simp only [Pi.zero_apply, zero_add, zero_sub] at hb hc h₁ h₂
      rw [hb,hc,mul_neg,← sub_eq_add_neg] at h₁
      rw [hb,hc,mul_neg,sub_neg_eq_add] at h₂
      exact h₁.prodMk h₂
    have heq : q = p := ODE_solution_unique_univ (v := fun _ => v)
      (s := fun _ => Set.univ) (t₀ := s) (fun _ => hv.lipschitzOnWith)
      (fun t => ⟨hq t,trivial⟩) (fun t => ⟨hd t,trivial⟩) (Prod.ext hs hs')
    have h₁ : θ = fun t => (p t).1 := funext fun t => congrArg Prod.fst (congrFun heq t)
    have h₂ : φ = fun t => (p t).2 := funext fun t => congrArg Prod.snd (congrFun heq t)
    refine ⟨h₁,h₂,funext fun t => ?_,funext fun t => ?_⟩
    · simpa [B,h₁,h₂] using (h t).1
    · simpa [D,h₁,h₂] using (h t).2.1)
end

/-! ### An exact sign and a finite detector

Start below both quarter-turn energies, with the sines of the two
phases of opposite sign. This includes the shared resting pair at
H = 3 and G = 4 above. No incoming power can replenish storage.

For 0 < k² ≤ 1 the outgoing power is at least 2 k² times the sum
of the squared responses. The low initial energy keeps both cosines
positive. As a result each squared response is at least its strength
times its storage. This gives an exponential upper bound valid at
all later labels, including after any temporary dip in the signal.
-/

section
variable (H G k : ℝ) (θ φ B D : ℝ → ℝ)
  (hx : exterior H G k θ φ 0 B 0 D) (hH : 0 < H) (hG : 0 < G)
  (hk : k ≠ 0) (hweak : k^2 ≤ 1)
  (hstart : storage H (θ 0) + storage G (φ 0) < min H G)
  (ha : 0 < Real.sin (θ 0)) (hb : Real.sin (φ 0) < 0)

#guard_msgs (drop info) in
#check (show
    let E := fun t => storage H (θ t) + storage G (φ t)
    let c := 2*k^2*min H G
    (∀ t : ℝ, 0 ≤ t → E t ≤ E 0 * Real.exp (-c*t)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, |Real.sin (θ t)| < ε ∧ |Real.sin (φ t)| < ε) ∧
    (∀ t : ℝ, 0 ≤ t → 0 < Real.sin (θ t) ∧ Real.sin (φ t) < 0) from by
  intro E c
  have hd (t : ℝ) : HasDerivAt E (-(B t ^ 2 + D t ^ 2)) t := by
    obtain ⟨hu,hv,ht,hp⟩ := hx t
    simp only [Pi.zero_apply, zero_add, zero_sub] at hu hv ht hp
    unfold E storage
    convert ((ht.cos.const_sub 1).const_mul H).add ((hp.cos.const_sub 1).const_mul G) using 1
    linear_combination -B t * hu - D t * hv
  have decrease : Antitone E := by
    apply antitone_of_deriv_nonpos (fun t => (hd t).differentiableAt)
    intro t
    rw [(hd t).deriv]
    exact neg_nonpos.mpr (by positivity)
  have he (t : ℝ) : 0 ≤ storage H (θ t) ∧ 0 ≤ storage G (φ t) :=
    ⟨mul_nonneg hH.le (sub_nonneg.mpr (Real.cos_le_one _)),
      mul_nonneg hG.le (sub_nonneg.mpr (Real.cos_le_one _))⟩
  have quadrant (t : ℝ) (ht : 0 ≤ t) : 0 < Real.cos (θ t) ∧ 0 < Real.cos (φ t) := by
    have hu := (decrease ht).trans_lt hstart
    obtain ⟨hp,hq⟩ := lt_min_iff.mp hu
    obtain ⟨hs,hr⟩ := he t
    unfold E storage at hp hq
    unfold storage at hs hr
    constructor
    · apply pos_of_mul_pos_right _ hH.le
      linarith
    · apply pos_of_mul_pos_right _ hG.le
      linarith
  have loss (t : ℝ) (ht : 0 ≤ t) : c * E t ≤ B t ^ 2 + D t ^ 2 := by
    let x := H * Real.sin (θ t)
    let y := G * Real.sin (φ t)
    have h₁ : B t = x + y := by simpa [x,y] using (hx t).1
    have h₂ : D t = k * (x - y) := by simpa [x,y] using (hx t).2.1
    have hf (w a : ℝ) (hw : 0 ≤ storage w a) (hc : 0 < Real.cos a)
        (hm : min H G ≤ w) : min H G * storage w a ≤ (w * Real.sin a)^2 := by
      have hp := mul_nonneg (mul_nonneg (le_trans (le_min hH.le hG.le) hm) hc.le) hw
      apply le_trans (mul_le_mul_of_nonneg_right hm hw)
      unfold storage at hp ⊢
      linear_combination hp - w^2 * (Real.sin_sq_add_cos_sq a)
    have hh : min H G * E t ≤ x^2 + y^2 := by
      unfold E
      rw [mul_add]
      exact add_le_add (hf H _ (he t).1 (quadrant t ht).1 (min_le_left _ _))
        (hf G _ (he t).2 (quadrant t ht).2 (min_le_right _ _))
    rw [h₁,h₂]
    unfold c
    have hnon := mul_nonneg (sub_nonneg.mpr hweak) (sq_nonneg (x+y))
    linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg k)]
  let F := fun t => Real.exp (c*t) * E t
  have hF (t : ℝ) : HasDerivAt F (Real.exp (c*t)*(c*E t - (B t^2 + D t^2))) t := by
    unfold F
    convert (((hasDerivAt_id' t).const_mul c).exp).mul (hd t) using 1
    ring
  have hdiff : Differentiable ℝ F := fun t => (hF t).differentiableAt
  have hanti : AntitoneOn F (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn
    intro t ht
    rw [(hF t).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (loss t (interior_subset ht)))
  have expBound (t : ℝ) (ht : 0 ≤ t) : E t ≤ E 0 * Real.exp (-c*t) := by
    have hh := hanti (Set.self_mem_Ici) ht ht
    simp only [F, mul_zero, Real.exp_zero, one_mul] at hh
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    rwa [mul_comm]
  refine ⟨expBound, ?_, ?_⟩
  · intro ε hε
    have hc : 0 < c := by unfold c; positivity
    have hlimit : Tendsto (fun t => E 0 * Real.exp (-c*t)) atTop (𝓝 0) := by
      simp_rw [neg_mul]
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc))).const_mul (E 0)
    filter_upwards [eventually_ge_atTop (0:ℝ),
      hlimit.eventually (gt_mem_nhds (show 0 < min H G * ε^2 / 2 by positivity))] with t ht hu
    have hh := (expBound t ht).trans_lt hu
    have small (w a : ℝ) (hw : 0 < w) (hm : min H G ≤ w)
        (hs : storage w a ≤ E t) : |Real.sin a| < ε := by
      have hs' := (hs.trans_lt hh).trans_le
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm (sq_nonneg ε)) (by norm_num))
      unfold storage at hs'
      have hl : 2*(1 - Real.cos a) < ε^2 := by
        apply (mul_lt_mul_iff_right₀ hw).mp
        linarith
      nlinarith [Real.sin_sq_add_cos_sq a, sq_nonneg (1-Real.cos a), sq_abs (Real.sin a)]
    exact ⟨small H _ hH (min_le_left _ _) (le_add_of_nonneg_right (he t).2),
      small G _ hG (min_le_right _ _) (le_add_of_nonneg_left (he t).1)⟩
  · -- The product of opposing sines cannot reach zero. An integrating
    -- factor leaves its derivative as a sum of nonnegative terms.
    let P := fun t => -Real.sin (θ t) * Real.sin (φ t)
    let a := fun t => (1+k^2) * (H * Real.cos (θ t) + G * Real.cos (φ t))
    let source := fun t => (1-k^2) * (G * Real.cos (θ t) * Real.sin (φ t)^2 +
      H * Real.cos (φ t) * Real.sin (θ t)^2)
    have hθ : Continuous θ := continuous_iff_continuousAt.mpr fun t =>
      (hx t).2.2.1.continuousAt
    have hφ : Continuous φ := continuous_iff_continuousAt.mpr fun t =>
      (hx t).2.2.2.continuousAt
    have hp (t : ℝ) : HasDerivAt P (source t - a t * P t) t := by
      obtain ⟨hu,hv,ht,hp⟩ := hx t
      simp only [Pi.zero_apply, zero_add, zero_sub] at hu hv ht hp
      unfold P source a
      convert ht.sin.neg.mul hp.sin using 1
      rw [hu,hv,Pi.neg_apply]
      ring
    let W := fun t => Real.exp (∫ r in (0:ℝ)..t, a r)
    let Q := fun t => W t * P t
    have hQ (t : ℝ) : HasDerivAt Q (W t * source t) t := by
      have hac : Continuous a := by unfold a; fun_prop
      have hw : HasDerivAt (fun x => ∫ r in (0:ℝ)..x, a r) (a t) t :=
        intervalIntegral.integral_hasDerivAt_right (hac.intervalIntegrable 0 t)
          hac.stronglyMeasurable.stronglyMeasurableAtFilter hac.continuousAt
      unfold Q W
      convert hw.exp.mul (hp t) using 1
      ring
    have hdq : Differentiable ℝ Q := fun t => (hQ t).differentiableAt
    have hm : MonotoneOn Q (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hdq.continuous.continuousOn
        hdq.differentiableOn
      intro t ht
      rw [(hQ t).deriv]
      obtain ⟨h₁,h₂⟩ := quadrant t (interior_subset ht)
      apply mul_nonneg (Real.exp_pos _).le
      unfold source
      exact mul_nonneg (sub_nonneg.mpr hweak) (by positivity)
    have hpos (t : ℝ) (ht : 0 ≤ t) : 0 < P t := by
      have hzero : 0 < Q 0 := mul_pos (Real.exp_pos _) (mul_pos_of_neg_of_neg (neg_neg_of_pos ha) hb)
      exact pos_of_mul_pos_right (hzero.trans_le (hm Set.self_mem_Ici ht ht)) (Real.exp_pos _).le
    intro t ht
    have hsin : 0 < Real.sin (θ t) := by
      by_contra! hneg
      obtain ⟨r, hr, hz⟩ := intermediate_value_Icc' ht
        (Real.continuous_sin.comp hθ).continuousOn (show (0:ℝ) ∈ Set.Icc (Real.sin (θ t))
          (Real.sin (θ 0)) from ⟨hneg, ha.le⟩)
      have hnr := hpos r hr.1
      change Real.sin (θ r) = 0 at hz
      simp [P, hz] at hnr
    have hn := hpos t ht
    unfold P at hn
    exact ⟨hsin, neg_of_mul_pos_right hn (neg_nonpos.mpr hsin.le)⟩)
end

/-! ### Two possible preparations, one instantaneous readout

The detector reports a sign only above a specified amplitude.
A silent detector makes no distinction between the signs. This
models a measurement of one phase without a memory of earlier
readings. Its threshold is an input.

Use the two conclusions about the signs and their magnitudes from
the preceding check. Each bounded interval admits a positive
threshold that distinguishes the mirror histories throughout that
interval. Every fixed positive threshold eventually fails forever.
The underlying trajectories still differ. The loss of this readout
alone establishes no irreversible registration or clock.
-/

private def detect (ε x : ℝ) : Option Bool :=
  if ε < |Real.sin x| then some (decide (0 < Real.sin x)) else none

section
variable (H G k : ℝ) (θ φ B D : ℝ → ℝ)
  (hx : exterior H G k θ φ 0 B 0 D)
  (hs : ∀ t : ℝ, 0 ≤ t → 0 < Real.sin (θ t) ∧ Real.sin (φ t) < 0)
  (hf : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, |Real.sin (θ t)| < ε ∧ |Real.sin (φ t)| < ε)

#guard_msgs (drop info) in
#check (show exterior H G k (-θ) (-φ) 0 (-B) 0 (-D) ∧
    (∀ t, storage H (-θ t) = storage H (θ t) ∧ storage G (-φ t) = storage G (φ t)) ∧
    (∀ T : ℝ, 0 ≤ T → ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Icc (0:ℝ) T,
      detect ε (θ t) = some true ∧ detect ε (-θ t) = some false) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop,
      detect ε (θ t) = none ∧ detect ε (-θ t) = none) from by
  refine ⟨?_, by simp [storage], ?_, ?_⟩
  · intro t
    obtain ⟨hu,hv,ht,hp⟩ := hx t
    simp only [Pi.zero_apply, Pi.neg_apply, Real.sin_neg, zero_add, zero_sub] at *
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · convert ht.neg using 1
      ring
    · convert hp.neg using 1
      ring
  · intro T hT
    have hc : Continuous θ := continuous_iff_continuousAt.mpr fun t =>
      (hx t).2.2.1.continuousAt
    obtain ⟨s,hmem,hm⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hT)
      (Real.continuous_sin.comp hc).continuousOn
    have hpos := (hs s hmem.1).1
    refine ⟨Real.sin (θ s) / 2, by positivity, ?_⟩
    intro t ht
    have hlo : Real.sin (θ s) ≤ Real.sin (θ t) := hm ht
    have hp := (hs t ht.1).1
    have hε : Real.sin (θ s) / 2 < Real.sin (θ t) := by linarith
    simp [detect, Real.sin_neg, abs_of_pos hp, hε, hp, hp.le]
  · intro ε hε
    filter_upwards [hf ε hε] with t ht
    simp [detect, Real.sin_neg, not_lt.mpr ht.1.le])
end

-- In the worked example both sign and energy hypotheses hold.
-- Switching the difference channel off leaves an exact stationary
-- solution. A detector at threshold 1/2 then reads the sign forever.
#guard_msgs (drop info) in
#check (show
    let α := Real.arctan (4/3)
    let β := α - Real.pi/2
    0 < Real.sin α ∧ Real.sin β < 0 ∧ storage 3 α + storage 4 β < min 3 4 ∧
    exterior 3 4 0 (fun _ => α) (fun _ => β) 0 0 0 0 ∧
    detect (1/2) α = some true ∧ detect (1/2) (-α) = some false from by
  intro α β
  have hs : Real.sqrt (1 + (4/3:ℝ)^2) = 5/3 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have hc : Real.cos α = 3/5 := by unfold α; rw [Real.cos_arctan,hs]; norm_num
  have ha : Real.sin α = 4/5 := by unfold α; rw [Real.sin_arctan,hs]; norm_num
  have hb : Real.sin β = -(3/5) := by rw [Real.sin_sub_pi_div_two,hc]
  refine ⟨by rw [ha]; norm_num, by rw [hb]; norm_num, ?_, ?_, ?_, ?_⟩
  · simp only [storage, β, Real.cos_sub_pi_div_two, ha, hc]
    norm_num
  · intro t
    norm_num [ha,hb]
    exact ⟨hasDerivAt_const t α, hasDerivAt_const t β⟩
  · norm_num [detect,ha]
  · norm_num [detect,Real.sin_neg,ha])

/-! ### The gain restriction matters

For k² > 1 a low-energy trajectory can reverse the first sign.
Specify the trajectory at its zero crossing. Just before it both
signs are visible and opposite. Just after it the first sign has
changed. The global existence check supplies the two sides of the
trajectory, and the equations are autonomous.
-/
section
variable (k : ℝ) (θ φ B D : ℝ → ℝ)
  (hx : exterior 1 1 k θ φ 0 B 0 D) (hk : 1 < k^2)
  (hθ : θ 0 = 0) (hφ : φ 0 = -(Real.pi/6))

#guard_msgs (drop info) in
#check (show ∃ s t : ℝ, s < 0 ∧ 0 < t ∧
    storage 1 (θ s) + storage 1 (φ s) < 1 ∧
    0 < Real.sin (θ s) ∧ Real.sin (φ s) < 0 ∧ Real.sin (θ t) < 0 from by
  obtain ⟨hb,hd,ht,hp⟩ := hx 0
  have hc : ContinuousAt (fun t => storage 1 (θ t) + storage 1 (φ t)) 0 := by
    have hu := ht.continuousAt
    have hv := hp.continuousAt
    unfold storage
    fun_prop
  have hlow : ∀ᶠ s in 𝓝 (0:ℝ), storage 1 (θ s) + storage 1 (φ s) < 1 := by
    apply hc.eventually (gt_mem_nhds ?_)
    have hcos : 0 < Real.cos (Real.pi/6) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    simp only [storage, hθ, hφ, Real.cos_zero, Real.cos_neg]
    linarith
  have hneg : ∀ᶠ s in 𝓝 (0:ℝ), Real.sin (φ s) < 0 := by
    apply hp.sin.continuousAt.eventually (gt_mem_nhds ?_)
    change Real.sin (φ 0) < 0
    rw [hφ,Real.sin_neg,Real.sin_pi_div_six]
    norm_num
  have hs : HasDerivAt (fun t => Real.sin (θ t)) ((1-k^2)/2) 0 := by
    simp only [Pi.zero_apply, zero_add, hθ, hφ, Real.sin_zero, Real.sin_neg,
      Real.sin_pi_div_six] at hb hd
    convert ht.sin using 1
    rw [hb,hd,hθ,Real.cos_zero,Pi.zero_apply]
    ring
  obtain ⟨hl,hr⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hs
  have hn : (1-k^2)/2 < 0 := by linarith
  have hslt : ∀ᶠ s in 𝓝[<] (0:ℝ), s < 0 := self_mem_nhdsWithin
  have htgt : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨s,hsl,hss,he,hf⟩ := ((hl.eventually (gt_mem_nhds hn)).and
    (hslt.and ((hlow.and hneg).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨t,htr,htt⟩ := ((hr.eventually (gt_mem_nhds hn)).and htgt).exists
  simp only [slope_def_field,hθ,Real.sin_zero,sub_zero] at hsl htr
  refine ⟨s,t,hss,htt,he,?_,hf,?_⟩
  · simpa using (div_lt_iff_of_neg hss).mp hsl
  · simpa using (div_lt_iff₀ htt).mp htr)
end

end
end PhaseExchange
