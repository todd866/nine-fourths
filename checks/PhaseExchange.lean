import PhaseConvention
import Unification.FoldContinuousExchange
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Can a reversible exchange give the single-site phase law?

Hold three phases aligned and move the fourth by θ. Interpret the
mismatch amplitude d of FoldContinuousExchange as tan(θ/2). This
choice of phase coordinate and the incoming wave are physical inputs.
The exchange is reversible when incoming and outgoing waves are kept.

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

end
end PhaseExchange
