import PhaseExchange
import Unification.MeanDimensionFlow
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Unification.RegistrationCoreCuts
import Unification.RegistrationHeat.Collapse
import Unification.RegistrationHeat.Law

/-!
# When does a fading phase advance a finite receiver's count?

The two signs are mirror preparations. Sample at integer labels.
The threshold is the amplitude at label N, and equality is silent.
First check the actual trajectory and detector. Then compare a
receiver which clears a bit on silence with one which keeps it.

For example, set N = 3 and take seven samples. The two signs
starting at the peak give one merge on the fourth sample. Over
all starts at or after the peak, the clearing receiver counts
three bits and the retaining receiver counts zero. Allow every
integer offset and the clearing receiver counts six bits.

A receiver that loads only at the peak counts one bit on the
forward domain. It clears on the fourth sample in this example.
An extra sign reading through that sample reduces the count to
zero. The two versions have identical memory histories. We compare
their energy budgets and ask how a fixed reversible receiver could
reproduce the same visible bit for every allowed start.

For N > 0, reproducing the display through L identical silent
samples takes exactly L+2 internal states, counting the clearing
sample as the first silent one. One extra threshold that marks
that first sample lets three states suffice indefinitely for this
single pulse. The sign survives in the hidden state.

Next, reuse one receiver across r+1 complete pulses with any
sequence of signs. Each pulse begins at its peak and ends on the
first silent sample. With the unsigned marker, the exact capacity
required is 3 times 2^r states. With a sign reading at clearing,
two states suffice for every length. A late start can make that
two-state rule display the wrong bit.

For the same complete pulses, test the energy capacity needed to
return the pair to its next peak. An ideal store that can drive
both inputs needs exactly the energy released by one pulse.
Restricting the drive to the difference input raises the required
capacity to two model units. These are storage requirements for
controlled returns. The signs are supplied by a reversible shift.

For one positive tail returning to a negative peak, a linear
oscillator with two fixed couplings attains the smaller storage
bound. At the empty peak a switch is essential. The charge cannot
remain nonnegative and differentiable across a join to the exact
quiet pulse, even for an arbitrarily short outgoing interval.

On the resulting alternating orbit, the exact phases select the
law at every join. Charge alone cannot select it. Two receivers
at the same switch have different counts according to whether the
update preserves the previous bit or identifies its two values.

With bounded observation error, exact continuous switching has
no uniform tolerance. At the sampled positions a correctly
initialised sign bit can tolerate strictly more error than a
decoder of the current sign alone. At fixed error this can extend
the delay before the return by at most one sample. These checks
perturb the readings while leaving the source orbit unchanged.

Finally vary the source couplings themselves. Hitting the opposite
peak forces their ratio. An arbitrarily small increase in the ratio
can reverse the sign while leaving charge in the store. A continuous
path to the mirror preparation then needs at least two real store
coordinates if it is to preserve the charge of the quiet pulse.
Power fixes how fast the radius changes. For a constant angle
per unit charge, reaching the mirror state requires an odd number
of half turns. Leaving the direction fixed gives the same charge
history and a different squared speed at the next rotor contact.

The constant angle per unit charge follows if each increment
rotates the direction independently of the starting charge,
successive transfers compose, and the response is differentiable
at zero. For a reversal, halfway through the charge transfer the
store points perpendicular to its start. Allow the rotation to
depend on the starting charge and that prediction can fail.

Allow the angular reference itself to depend on charge.
Test whether one change of reference works for every route.
If the two rules are available as reversible transfers, a round
trip via the halfway charge leaves a 45° difference. The rotor
can read it at the starting charge.

Both transfers can run on a positive-charge pulse using the
difference port. For a return with zero outgoing wave, the store
can supply the input from its charge and one retained sign bit.
At detector silence charge alone cannot choose the input.

Repeat the uniform outward route and quadratic return.
Given the starting direction, when can charge and angle alone
select the active leg? For a turn strictly inside the calibrated
range, the switch must occur by half charge and each trip must
advance by one Nth of a full turn for an integer N of at least
eight. These conditions suffice on the exact orbit.

Now let the two profiles vary. With a continuous difference
starting at zero, orient any nonzero net turn positively.
The difference must stay strictly between its endpoint values
throughout the interior, and the net turn must divide a full
revolution exactly. Together these conditions suffice. Every
positive integer period occurs. Even perfect charge readings
leave no uniform tolerance for angular error near the base.

One correctly initialised direction bit toggled on each endpoint
arrival removes the period restriction. This bit is separate from
the preparation sign. Its update merges no records. With a suitable
turning point even the original wave circuit can run indefinitely
without an exact angular return. This assumes one event per arrival.
The physical cost of the controller and uniqueness under discontinuous
switching remain open.

Now permit repeated reports of the same endpoint. The bare
toggle fails. A reader that overwrites its bit with the reported
endpoint stays correct. Its count over n+1 reports is n bits if
an arrival and a repeat can look identical at either endpoint.
A tag distinguishing the two at both endpoints removes the count
while leaving the displayed record unchanged.

The receiver can generate the tag from its old bit and the
incoming report after the first sample. If a repeat always has
the same label, a lossless binary tag must signal change or its
complement. For a fixed final endpoint the n tags encode all
n previous reports. Discarding that information and retaining
only the endpoint costs one bit per update after the first under
the uniform implementation contract.

What survives in the wave alone? Start from a known endpoint
and angle. Among n further reports, the final endpoint and
angle depend only on how many changes occurred. At the
aperiodic setting they determine this number exactly. To
reconstruct the positions as well, the smallest extra record
then has n choose floor(n/2) states. For eight reports, the
70 ways to place four changes share a single final wave state.
Even an arbitrarily long common continuation cannot always
reveal whether the most recent report was a repeat.

The same capacity suffices while the reports are arriving. Fix
a positive maximum length. One reversible receiver works for
every prefix up to that length. It reads the current endpoint,
the exact angle and the new report, without a report counter.
The decoder knows the prefix length. The source retains the
schedule. This construction assumes ideal angular readings and
does not supply a mechanism for detecting the reports.

Finally replace the schedule by a reversible pair of phases.
Each step sends (x,y) to (y,6y−x) modulo 2π. Reading their
signs supplies the previous and current reports. Every history
of the coupled receiver is reproduced for suitable initial
phases. These preparations tolerate measurement error below
π/6 on each sample. Arbitrarily small changes to the starting
phases can still change a later bit. The infinite information
is supplied by preparation, and the step rule is postulated.

No jointly continuous evolution from the identity on the
entire angle pair space gives this update. Retaining real
representatives makes a continuous solution possible. Two
linear modes realise the step after wrapping and reproduce
all two-sided histories at integer samples. Different
windings can agree at every such sample and separate by
half a turn in between. The two real modes have a conserved
product, but no nonzero solution stays bounded for all real
parameters.

The unbounded growth is specific to that real lift. The
library's compact suspension gives a continuous flow with
the same return rule. One internal cycle phase and two
banks of four real amplitudes identify its state. Their
total squared amplitude stays at two. At phase zero one
bank gives the two driver angles and the other is empty.
No continuous decoder to those two angles works over the
entire flow while agreeing at every return. This model
postulates the cycle phase. Its squared amplitude constraint
does not determine the physical energy or cost of readout.

The two banks also evolve autonomously without a separate
phase reading. The cross term between them and the intensity
of the second bank determine the fractional cycle in motion.
Only stationary readings lose phase. On moving trajectories
the second bank vanishes precisely at returns. Every binary
history has a moving realisation, including a constant history.
An observable return need not merge any receiver records.
The continuous parameter and the unit return interval are
still assumptions.

For the receiver, only the order of the returns is needed.
Take the first positive instant when the second bank is empty
again. Any increasing change of parameter onto the real line
fixing zero gives the same next state on the moving section.
With the same displayed record, the endpoint alone gives n
bits of count over n+1 reports. Including the change flag
gives zero. These counts compare possible histories.

Run from lean/mathlib after building the library imports.

```sh
lake env bash -eu -c '
  out=$(mktemp -d)
  export LEAN_PATH="$out:$LEAN_PATH"
  for m in PhaseConvention PhaseExchange; do
    lean --root=../../checks -o "$out/$m.olean" "../../checks/$m.lean"
  done
  lean ../../checks/PhaseRegistration.lean
  unlink "$out/PhaseExchange.olean"
  unlink "$out/PhaseConvention.olean"
  rmdir "$out"
'
```
-/

namespace PhaseRegistration
open PhaseExchange Unification.TimeFromReversibleWhole Unification.RegistrationCore
noncomputable section

private def pulse (t : ℝ) := angle (Real.exp (-2*t))
private def signed (b : Bool) (t : ℝ) := if b then pulse t else -pulse t
private def threshold (N : ℕ) := Real.sin (pulse N)
private def sample (N : ℕ) (b : Bool) (j : ℤ) := detect (threshold N) (signed b j)

-- Both channels are connected, with equal unit gains and quiet inputs.
-- The sum response vanishes. The difference wave carries the sign.
#guard_msgs (drop info) in
#check (show ∀ b : Bool, exterior 1 1 1 (signed b) (-(signed b)) 0 0 0
    (fun t => 2 * Real.sin (signed b t)) from by
  intro b t
  let d := fun s : ℝ => Real.exp (-2*s)
  have hd : HasDerivAt d (d t * (-2)) t := by
    simpa [d] using ((hasDerivAt_id' t).const_mul (-2)).exp
  have hp : HasDerivAt pulse (-(2 * Real.sin (pulse t))) t := by
    convert ((Real.hasDerivAt_arctan (d t)).comp t hd).const_mul 2 using 1
    · rfl
    change -(2 * Real.sin (2 * Real.arctan (d t))) = _
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have hs : Real.sqrt (1 + d t ^ 2) ^ 2 = 1 + d t ^ 2 := Real.sq_sqrt (by positivity)
    field_simp
    rw [hs]
  have hu : HasDerivAt (signed b) (-(2 * Real.sin (signed b t))) t := by
    cases b
    · change HasDerivAt (-pulse) (-(2 * Real.sin (-pulse t))) t
      simpa using hp.neg
    · exact hp
  simp only [Pi.zero_apply, Pi.neg_apply, Real.sin_neg, one_mul, zero_add, sub_zero, zero_sub]
  exact ⟨by ring, by ring, hu, by simpa using hu.neg⟩)

-- The first N nonnegative samples reveal the sign. N = 0 leaves
-- no visible sample on this half of the trajectory.
#guard_msgs (drop info) in
#check (show StrictAnti threshold ∧ (∀ N, 0 < threshold N) ∧
    ∀ N b (n : ℕ), sample N b n = if n < N then some b else none from by
  have hb (n : ℕ) : 0 < pulse n ∧ pulse n ≤ Real.pi/2 := by
    unfold pulse angle
    have hu : Real.exp (-2*(n:ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by simp)
    have hv := Real.arctan_le_arctan_iff.mpr hu
    rw [Real.arctan_one] at hv
    exact ⟨mul_pos (by norm_num) (Real.arctan_pos.mpr (Real.exp_pos _)), by linarith⟩
  have hpos (n : ℕ) : 0 < threshold n :=
    Real.sin_pos_of_pos_of_lt_pi (hb n).1 (by linarith [(hb n).2,Real.pi_pos])
  have ha : StrictAnti threshold := by
    intro m n hm
    apply Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [(hb n).1,Real.pi_pos]) (hb m).2
    unfold pulse angle
    apply mul_lt_mul_of_pos_left _ (by norm_num)
    apply Real.arctan_strictMono
    rw [Real.exp_lt_exp]
    linarith [show (m:ℝ) < n by exact_mod_cast hm]
  refine ⟨ha,hpos,?_⟩
  intro N b n
  have hp : 0 < Real.sin (pulse n) := hpos n
  have he : threshold N < Real.sin (pulse n) ↔ n < N := ha.lt_iff_gt
  cases b <;> simp [sample, signed, detect, Real.sin_neg, hp, not_lt.mpr hp.le, abs_of_pos hp, he])

/-! ## Starting at the peak or later

The state (b,j) specifies a sign and a position on its trajectory.
Both receivers start at false. Both copy any visible sign into their
one-bit memory. A silent sample clears the first receiver and leaves
the second alone. The observation type distinguishes a negative sign
from silence even though both leave a cleared bit in the first
receiver.
-/

private def forward : ForwardWhole (Bool × ℕ) :=
  ⟨fun p => (p.1, p.2+1)⟩

private def whole : ReversibleWhole (Bool × ℤ) :=
  ⟨Equiv.prodCongr (Equiv.refl Bool) (Equiv.addRight (1 : ℤ))⟩

private def readF (N : ℕ) (p : Bool × ℕ) := sample N p.1 p.2
private def readZ (N : ℕ) (p : Bool × ℤ) := sample N p.1 p.2

private def clear {Ω : Type} (obs : Ω → Option Bool) : FiniteCut Ω (Option Bool) Bool :=
  ⟨obs, fun _ o => o.getD false⟩
private def keep {Ω : Type} (obs : Ω → Option Bool) : FiniteCut Ω (Option Bool) Bool :=
  ⟨obs, fun m o => o.getD m⟩

section
variable (N : ℕ)
  (hs : ∀ b (n : ℕ), sample N b n = if n < N then some b else none)

-- Use the sampled trajectory just checked. Restricting the two
-- initial states to (true,0) and (false,0) gives exactly one
-- meeting of previously distinct clear memories when N > 0.
#guard_msgs (drop info) in
#check (show
    let C := clear (readF N)
    let K := keep (readF N)
    let M := recordAtF forward C false
    (∀ n : ℕ, (M n (true,0) ≠ M n (false,0) ∧
        M (n+1) (true,0) = M (n+1) (false,0)) ↔ 0 < N ∧ n = N) ∧
    (∀ b (n : ℕ), 0 < N → recordAtF forward K false (n+1) (b,0) = b) ∧
    (∀ n, (cutCount forward K false).count n = 0) from by
  intro C K M
  have obs (b : Bool) (j n : ℕ) : readF N (forward.T^[n] (b,j)) =
      if j+n < N then some b else none := by
    have step : forward.T^[n] (b,j) = (b,j+n) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl
    rw [step]
    exact hs b _
  have last (b : Bool) (j n : ℕ) : M (n+1) (b,j) = if j+n < N then b else false := by
    change (readF N (forward.T^[n] (b,j))).getD false = _
    rw [obs]
    split <;> rfl
  have kept (b : Bool) (j n : ℕ) :
      recordAtF forward K false (n+1) (b,j) = if j < N then b else false := by
    induction n with
    | zero =>
      change (readF N (forward.T^[0] (b,j))).getD false = _
      rw [obs, Nat.add_zero]
      split <;> rfl
    | succ n ih =>
      change (readF N (forward.T^[n+1] (b,j))).getD (recordAtF forward K false (n+1) (b,j)) = _
      rw [obs, ih]
      by_cases h : j+n.succ < N
      · simp [h, show j < N by omega]
      · simp [h]
  refine ⟨?_, fun b n hn => (kept b 0 n).trans (ite_eq_left hn), ?_⟩
  · intro n
    cases n with
    | zero =>
      have blank (p : Bool × ℕ) : M 0 p = false := by simp only [M, recordAtF, foldHistory]
      rw [blank, blank]
      simp
      omega
    | succ n =>
      simp only [last, zero_add]
      split_ifs <;> simp <;> omega
  · intro n
    change (∑ k ∈ Finset.range n, stepMergedBits forward K false k) = 0
    apply Finset.sum_eq_zero
    intro k _
    rw [stepMergedBits_eq_zero_iff]
    intro o _ m₁ h₁ m₂ h₂ he
    cases o with
    | none => exact he
    | some b =>
      have forced (m : Bool) (hm : m ∈ compatibleMem forward K false k (some b)) :
          m = if k = 0 then false else b := by
        obtain ⟨⟨a,j⟩, rfl,ho⟩ := (mem_compatibleMem forward K false k (some b) m).mp hm
        change readF N (forward.T^[k] (a,j)) = _ at ho
        rw [obs] at ho
        split at ho
        · cases k with
          | zero => rfl
          | succ n =>
            have : a = b := Option.some.inj ho
            rw [kept, ite_eq_left (show j < N by omega), this, ite_eq_right (by omega)]
        · contradiction
      exact (forced m₁ h₁).trans (forced m₂ h₂).symm)
end

/-! ## What the count ranges over

At step k the library counts the largest merge on any realised
observation, from all starting states of the whole. Different steps
can use different starting states. For an overwrite, a visible sign
followed by silence is enough to realise a full bit at that step
when both signs are possible.

On the forward domain the sign can be at its last visible sample
at any of the first N positions. On the full reversible domain
any finite delay can be realised by choosing the starting point.
The samples at negative labels come from the same phase law.

The first write onto a blank bit costs zero merged bits. After n
further samples the counts are min(n,N) and n respectively. Even
in the second case each individual trajectory goes silent for good.
-/

section
variable (N : ℕ) (hN : 0 < N)
  (hs : ∀ b (n : ℕ), sample N b n = if n < N then some b else none)

#guard_msgs (drop info) in
#check (show
    let C := clear (readF N)
    let W := whole.toForwardWhole
    let Z := clear (readZ N)
    (∀ n : ℕ, (cutCount forward C false).count (n+1) = (min n N : ℕ)) ∧
    (∀ n : ℕ, (cutCount W Z false).count (n+1) = n) ∧
    (∀ p : Bool × ℤ, ∃ n : ℕ, ∀ m : ℕ, n ≤ m → readZ N (W.T^[m] p) = none) from by
  intro C W Z
  have blank {Ω : Type} (V : ForwardWhole Ω) (R : FiniteCut Ω (Option Bool) Bool)
      (k : ℕ) (h : ∀ w, recordAtF V R false k w = false) : stepMergedBits V R false k = 0 := by
    rw [stepMergedBits_eq_zero_iff]
    intro o _ m₁ h₁ m₂ h₂ _
    obtain ⟨w, hw, _⟩ := (mem_compatibleMem V R false k o m₁).mp h₁
    obtain ⟨v, hv, _⟩ := (mem_compatibleMem V R false k o m₂).mp h₂
    exact hw.symm.trans ((h w).trans ((h v).symm.trans hv))
  have start {Ω : Type} (V : ForwardWhole Ω) (R : FiniteCut Ω (Option Bool) Bool) :
      updateCutTime V R false 1 = 0 := by
    rw [updateCutTime_succ, updateCutTime_zero, blank V R 0 (fun _ => rfl), add_zero]
  have bit {Ω : Type} (V : ForwardWhole Ω) (obs : Ω → Option Bool) (k : ℕ)
      (w : Bool → Ω)
      (hp : ∀ b, obs (V.T^[k] (w b)) = some b)
      (hq : ∀ b, obs (V.T^[k+1] (w b)) = none) :
      stepMergedBits V (clear obs) false (k+1) = 1 := by
    let R := clear obs
    have hc : compatibleMem V R false (k+1) none = Finset.univ := by
      ext b
      simp only [Finset.mem_univ, iff_true, mem_compatibleMem]
      refine ⟨w b, ?_, hq b⟩
      change (obs (V.T^[k] (w b))).getD false = b
      rw [hp]
      rfl
    have hm : postUpdateMem V R false (k+1) none = {false} := by
      unfold postUpdateMem
      rw [hc]
      ext b
      simp [R,clear]
    have hbit : stepMergedBitsAt V R false (k+1) none = 1 := by
      unfold stepMergedBitsAt
      rw [hc,hm]
      simp
    have hr : none ∈ realizedObs V R (k+1) := ⟨w true,hq true⟩
    exact le_antisymm (by simpa using stepMergedBits_le_logb_card V R false (k+1))
      (hbit.ge.trans (stepMergedBitsAt_le_stepMergedBits V R false (k+1) hr))
  have stepF (b : Bool) (j k : ℕ) : forward.T^[k] (b,j) = (b,j+k) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl
  have stepZ (b : Bool) (j : ℤ) (k : ℕ) : W.T^[k] (b,j) = (b,j+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih]
      change (b,j+k+1) = _
      simp [add_assoc]
  have high (b : Bool) : sample N b (↑(N-1 : ℕ)) = some b := by
    rw [hs, ite_eq_left (by omega)]
  have low (b : Bool) : sample N b N = none := by rw [hs,ite_eq_right (by omega)]
  refine ⟨?_,?_,?_⟩
  · intro n
    change updateCutTime forward C false (n+1) = _
    induction n with
    | zero => simpa using start forward C
    | succ n ih =>
      rw [updateCutTime_succ,ih]
      by_cases h : n < N
      · have hb : stepMergedBits forward C false (n+1) = 1 := by
          apply bit forward (readF N) n (fun b => (b,N-1-n))
          · intro b
            rw [stepF,show N-1-n+n = N-1 by omega]
            exact high b
          · intro b
            rw [stepF,show N-1-n+(n+1) = N by omega]
            exact low b
        rw [hb,min_eq_left h.le,min_eq_left h]
        simp
      · have hz : stepMergedBits forward C false (n+1) = 0 := by
          apply blank
          rintro ⟨b,j⟩
          change (readF N (forward.T^[n] (b,j))).getD false = false
          rw [stepF]
          change (sample N b (↑(j+n : ℕ))).getD false = false
          rw [hs,ite_eq_right (by omega)]
          rfl
        rw [hz, add_zero, min_eq_right (by omega : N ≤ n),
          min_eq_right (by omega : N ≤ n+1)]
  · intro n
    change updateCutTime W Z false (n+1) = _
    induction n with
    | zero => simpa using start W Z
    | succ n ih =>
      have hb : stepMergedBits W Z false (n+1) = 1 := by
        apply bit W (readZ N) n (fun b => (b,(N:ℤ)-1-n))
        · intro b
          rw [stepZ,show (N:ℤ)-1-n+n = ↑(N-1 : ℕ) by omega]
          exact high b
        · intro b
          rw [stepZ,show (N:ℤ)-1-n+↑(n+1 : ℕ) = N by omega]
          exact low b
      rw [updateCutTime_succ,ih,hb]
      simp
  · rintro ⟨b,j⟩
    refine ⟨((N:ℤ)-j).toNat, ?_⟩
    intro m hm
    rw [stepZ,show j + (m:ℤ) = ↑(j + m : ℤ).toNat by omega]
    change sample N b ↑(j + m : ℤ).toNat = none
    rw [hs,ite_eq_right (by omega)])
end

/-! ## Testing a heat budget against one pulse

The registration heat law sets a positive price for each bit in
the count. If that count includes every starting offset, the heat
ledger eventually exceeds the wave energy of any one pulse over
any interval, even with a fixed positive conversion factor.

This rules out using one pulse as the sole energy budget for that
ledger. It does not identify outgoing power with heat. The comparison
also does not put all the maximising preparations on one history.
-/

section
variable (N : ℕ) (R : RegistrationHeat ℕ) (scale : ℝ) (hscale : 0 < scale)
  (hcount : ∀ n : ℕ,
    (cutCount whole.toForwardWhole (clear (readZ N)) false).count (n+1) = n)
  (hpulse : ∀ b : Bool, exterior 1 1 1 (signed b) (-(signed b)) 0 0 0
    (fun t => 2 * Real.sin (signed b t)))

#guard_msgs (drop info) in
#check (show R.count = cutCount whole.toForwardWhole (clear (readZ N)) false →
    ∃ n : ℕ, ∀ b : Bool, ∀ s t : ℝ, s ≤ t →
      scale * (∫ r in s..t, (2 * Real.sin (signed b r))^2) < R.heat (n+1) - R.heat 1 from by
  intro hr
  obtain ⟨n,hn⟩ := exists_nat_gt (4*scale / R.bitCost)
  refine ⟨n, ?_⟩
  intro b s t _
  let E := fun r => 2 * (1 - Real.cos (signed b r))
  have hd (r : ℝ) : HasDerivAt (fun x => -E x) ((2 * Real.sin (signed b r))^2) r := by
    have hu := (hpulse b r).2.2.1
    unfold E
    convert ((hu.cos.const_sub 1).const_mul 2).neg using 1
    simp only [Pi.zero_apply]
    ring
  have hc : Continuous (signed b) :=
    continuous_iff_continuousAt.mpr fun r => (hpulse b r).2.2.1.continuousAt
  have hw : Continuous (fun r => (2 * Real.sin (signed b r))^2) := by fun_prop
  have hbound : (∫ r in s..t, (2 * Real.sin (signed b r))^2) ≤ 4 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
      (hw.intervalIntegrable s t)]
    unfold E
    linarith [Real.neg_one_le_cos (signed b s), Real.cos_le_one (signed b t)]
  have he : R.count.elapsed 1 (n+1) = n := by
    rw [hr, TickCount.elapsed, hcount, hcount 0]
    simp
  have hheat := R.heat_ge_bitCost (by omega : 1 ≤ n+1)
  rw [he] at hheat
  have hn' := (div_lt_iff₀ R.bitCost_pos).mp hn
  linarith [mul_le_mul_of_nonneg_left hbound hscale.le])
end

/-! ## Preparing the bit from the pulse

Use two thresholds on the same phase at each sample. The higher
threshold reads the sign at the peak. The lower one only reports
whether a signal is still present. A receiver on the forward domain
loads the bit at the peak, holds it through the weaker samples and
clears it on silence. It cannot load a bit from a late start.

The receiver does not read the sample index. N sets the lower
threshold. For N = 1 the two thresholds coincide.
-/

open Unification.Landauer

private abbrev Reading := Option Bool × Bool
private def peakCut (N : ℕ) : FiniteCut (Bool × ℕ) Reading Bool :=
  ⟨fun p => (readF 1 p, (readF N p).isSome),
   fun m o => o.1.getD (if o.2 then m else false)⟩

private def silent : Reading := (none, false)

section
variable (N : ℕ) (hN : 0 < N)
  (hs : ∀ L b (n : ℕ), sample L b n = if n < L then some b else none)

-- Use the exact detector rule checked at the start of the file.
-- Every allowed starting offset participates in the standard count.
-- At the clearing sample the two peak starts alone already cover
-- the full compatible memory, with the same silent observation.
#guard_msgs (drop info) in
#check (show
    let C := peakCut N
    let M := recordAtF forward C false
    (∀ b j k, M k (b,j) = if j = 0 ∧ 0 < k ∧ k ≤ N then b else false) ∧
    (∀ b, M N (b,0) = b ∧ C.obs (forward.T^[N] (b,0)) = silent) ∧
    compatibleMem forward C false N silent = Finset.univ ∧
    stepMergedBitsAt forward C false N silent = 1 ∧
    (∀ k, (cutCount forward C false).count k = if N < k then 1 else 0) from by
  intro C M
  have obs (b : Bool) (j k : ℕ) : C.obs (forward.T^[k] (b,j)) =
      (if j+k = 0 then some b else none, decide (j+k < N)) := by
    have step : forward.T^[k] (b,j) = (b,j+k) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl
    rw [step]
    change (sample 1 b ↑(j+k : ℕ), (sample N b ↑(j+k : ℕ)).isSome) = _
    rw [hs,hs]
    by_cases h : j+k < N <;> simp [h]
  have mem (b : Bool) (j k : ℕ) :
      M k (b,j) = if j = 0 ∧ 0 < k ∧ k ≤ N then b else false := by
    induction k with
    | zero => simp [M,recordAtF,foldHistory]
    | succ k ih =>
      change C.u (M k (b,j)) (C.obs (forward.T^[k] (b,j))) = _
      rw [ih,obs]
      simp only [C,peakCut,decide_eq_true_eq]
      split_ifs <;> first | rfl | omega
  have hit (b : Bool) : M N (b,0) = b ∧ C.obs (forward.T^[N] (b,0)) = silent := by
    rw [mem,obs]
    simp [hN,hN.ne',silent]
  have hc : compatibleMem forward C false N silent = Finset.univ := by
    ext b
    simp only [Finset.mem_univ, iff_true, mem_compatibleMem]
    exact ⟨(b,0), (hit b).1, (hit b).2⟩
  have hb : stepMergedBitsAt forward C false N silent = 1 := by
    have hpost : postUpdateMem forward C false N silent = {false} := by
      rw [postUpdateMem_eq,hc]
      ext b
      simp [C,peakCut,silent]
    unfold stepMergedBitsAt
    rw [hc,hpost]
    simp
  have step (k : ℕ) : stepMergedBits forward C false k = if k = N then 1 else 0 := by
    split
    · subst k
      have hr : silent ∈ realizedObs forward C N := ⟨(true,0),(hit true).2⟩
      exact le_antisymm (by simpa using stepMergedBits_le_logb_card forward C false N)
        (hb.ge.trans (stepMergedBitsAt_le_stepMergedBits forward C false N hr))
    · rename_i hne
      rw [stepMergedBits_eq_zero_iff]
      intro o _ m₁ h₁ m₂ h₂ he
      have good (m : Bool) (hm : m ∈ compatibleMem forward C false k o) :
          if k = 0 then m = false else C.u m o = m := by
        obtain ⟨⟨b,j⟩, rfl,rfl⟩ := (mem_compatibleMem forward C false k o m).mp hm
        change if k = 0 then M k (b,j) = false else C.u (M k (b,j)) _ = M k (b,j)
        rw [obs,mem]
        simp only [C,peakCut,decide_eq_true_eq]
        split_ifs <;> first | rfl | omega
      have ha := good m₁ h₁
      have hd := good m₂ h₂
      by_cases hk : k = 0
      · rw [ite_eq_left hk] at ha hd
        exact ha.trans hd.symm
      · rw [ite_eq_right hk] at ha hd
        exact ha.symm.trans (he.trans hd)
  refine ⟨mem,hit,hc,hb,?_⟩
  intro k
  change updateCutTime forward C false k = _
  induction k with
  | zero => simp [updateCutTime_zero]
  | succ k ih =>
    rw [updateCutTime_succ, ih, step]
    split_ifs <;> first | norm_num; done | omega)
end

/-! ## Cost of that single merge

Use the library's implementation contract, which takes the uniform
distribution over compatible memories on the given observation.
At the clearing step a fair choice between the two peak starts
realises it. The model requires the second law and admits equality.
This is a budget test. It gives no microscopic erasure protocol.
-/

private def affordable (bath : ThermalBath) (N : ℕ) (Q : ℝ) : Prop :=
  ∃ p : ThermodynamicProcess (Ω := Bool) bath,
    Implements forward (peakCut N) false N silent p ∧ p.heat ≤ Q

section
variable (bath : ThermalBath) (N : ℕ)
  (hc : compatibleMem forward (peakCut N) false N silent = Finset.univ)
  (hb : stepMergedBitsAt forward (peakCut N) false N silent = 1)
  (ht : ∀ k, (cutCount forward (peakCut N) false).count k = if N < k then 1 else 0)

#guard_msgs (drop info) in
#check (show
    (∀ Q : ℝ, affordable bath N Q ↔ bath.kT * Real.log 2 ≤ Q) ∧
    (∀ k : ℕ, k ≠ N → ∀ o ∈ realizedObs forward (peakCut N) k,
      ∃ p : ThermodynamicProcess (Ω := Bool) bath,
        Implements forward (peakCut N) false k o p ∧ p.heat = 0) from by
  constructor
  · intro Q
    constructor
    · rintro ⟨p,hp,hq⟩
      have hh := collapse_heat_ge forward (peakCut N) false N silent p hp
      rw [hb,mul_one] at hh
      exact hh.trans hq
    · intro hq
      have ha : (compatibleMem forward (peakCut N) false N silent).Nonempty := by
        rw [hc]
        exact Finset.univ_nonempty
      let U := ProbDist.uniformOn _ ha
      let V := pushDist (fun m => (peakCut N).u m silent) U
      have hu : shannonEntropy U = Real.log 2 := by
        unfold U
        rw [shannonEntropy_uniformOn,hc]
        simp
      refine ⟨⟨U, V, bath.kT * Real.log 2, ?_⟩, ⟨ha,rfl,rfl⟩, hq⟩
      apply second_law_of_heat_ge_entropy_drop
      rw [hu]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (shannonEntropy_nonneg V)) bath.kT_pos.le
  · intro k hne o ho
    have ha := compatibleMem_nonempty_of_mem_realizedObs forward (peakCut N) false k ho
    apply (collapse_free_iff bath forward (peakCut N) false k o ha).mpr
    by_contra h
    have hpos := (tick_iff_collapse forward (peakCut N) false k).mpr ⟨o,ho,h⟩
    rw [TickCount.elapsed,ht,ht] at hpos
    split_ifs at hpos <;> first | linarith | omega)
end

/-! ## Energy available at the clearing sample

Compare two budgets for a receiver starting at the peak. With
storage it can draw on the difference wave from label 0 through
label N. Without storage we give it just the last sampling interval.
The factor scale converts wave energy into the usable budget. This
assumes a source of work with that conversion, lossless storage in
the first case and no access to the wave sign during erasure. The
model does not derive these engineering assumptions.

For either peak sign the total released by label N is 2 cos(θ N).
It approaches two from below. The final interval contributes a
vanishing amount. At any positive temperature the second budget
therefore fails for sufficiently delayed clearing.
-/

open Filter
open scoped Topology

private def released (b : Bool) (m n : ℕ) :=
  ∫ r in (m:ℝ)..(n:ℝ), (2 * Real.sin (signed b r))^2

section
variable (bath : ThermalBath) (b : Bool) (scale : ℝ) (hscale : 0 < scale)
  (hpulse : exterior 1 1 1 (signed b) (-(signed b)) 0 0 0
    (fun t => 2 * Real.sin (signed b t)))
  (hb : ∀ N : ℕ, 0 < N → ∀ Q : ℝ, affordable bath N Q ↔ bath.kT * Real.log 2 ≤ Q)

#guard_msgs (drop info) in
#check (show
    (∀ n, released b 0 n = 2 * Real.cos (pulse n)) ∧
    ((∃ N : ℕ, 0 < N ∧ affordable bath N (scale * released b 0 N)) ↔
      bath.kT * Real.log 2 < 2 * scale) ∧
    (∀ᶠ n : ℕ in atTop,
      (affordable bath (n+1) (scale * released b 0 (n+1)) ↔
        bath.kT * Real.log 2 < 2 * scale) ∧
      ¬ affordable bath (n+1) (scale * released b n (n+1))) from by
  let F := fun t => 2 * Real.cos (signed b t)
  have hd (t : ℝ) : HasDerivAt F ((2 * Real.sin (signed b t))^2) t := by
    have hu := (hpulse t).2.2.1
    unfold F
    convert hu.cos.const_mul 2 using 1
    simp only [Pi.zero_apply]
    ring
  have hc : Continuous (signed b) :=
    continuous_iff_continuousAt.mpr fun t => (hpulse t).2.2.1.continuousAt
  have hw : Continuous (fun t => (2 * Real.sin (signed b t))^2) := by fun_prop
  have bal (m n : ℕ) : released b m n = F n - F m :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hw.intervalIntegrable m n)
  have hf (n : ℕ) : F n = 2 * Real.cos (pulse n) := by cases b <;> simp [F,signed]
  have hzero : F (0:ℕ) = 0 := by
    rw [hf]
    simp [pulse, angle, Real.arctan_one, show (2:ℝ)*(Real.pi/4) = Real.pi/2 by ring]
  have total (n : ℕ) : released b 0 n = 2 * Real.cos (pulse n) := by
    rw [bal,hzero,sub_zero,hf]
  have upper (n : ℕ) : scale * released b 0 n < 2 * scale := by
    have hp : 0 < pulse n := mul_pos (by norm_num) (Real.arctan_pos.mpr (Real.exp_pos _))
    have hu : pulse n ≤ Real.pi := by
      unfold pulse angle
      linarith [Real.arctan_lt_pi_div_two (Real.exp (-2*(n:ℝ)))]
    have hh := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hu hp
    rw [Real.cos_zero] at hh
    rw [total]
    nlinarith
  have lim : Tendsto (fun n : ℕ => scale * released b 0 n) atTop (𝓝 (2*scale)) := by
    have he : Tendsto (fun n : ℕ => Real.exp (-2*(n:ℝ))) atTop (𝓝 0) := by
      simp_rw [neg_mul]
      exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2)))
    have hc' : Continuous (fun x => scale * (2 * Real.cos (angle x))) := by
      unfold angle
      fun_prop
    simp_rw [total]
    simpa [Function.comp_def, pulse, angle, mul_comm] using (hc'.tendsto 0).comp he
  have later := lim.comp (tendsto_add_atTop_nat 1)
  have last : Tendsto (fun n => scale * released b n (n+1)) atTop (𝓝 0) := by
    have h := later.sub lim
    rw [sub_self] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, bal]
    ring
  have below := last.eventually (gt_mem_nhds (mul_pos bath.kT_pos (Real.log_pos one_lt_two)))
  refine ⟨total, ?_, ?_⟩
  · constructor
    · rintro ⟨n, hn, hh⟩
      exact ((hb n hn _).mp hh).trans_lt (upper n)
    · intro h
      obtain ⟨n,hn,hu⟩ := ((eventually_gt_atTop 0).and
        (lim.eventually (lt_mem_nhds h))).exists
      exact ⟨n,hn,(hb n hn _).mpr hu.le⟩
  · by_cases h : bath.kT * Real.log 2 < 2 * scale
    · filter_upwards [below, later.eventually (lt_mem_nhds h)] with n hn hu
      rw [hb _ (Nat.succ_pos n), hb _ (Nat.succ_pos n)]
      exact ⟨iff_of_true hu.le h, not_le.mpr hn⟩
    · filter_upwards [below] with n hn
      rw [hb _ (Nat.succ_pos n), hb _ (Nat.succ_pos n)]
      exact ⟨iff_of_false (fun he => h (he.trans_lt (upper _))) h, not_le.mpr hn⟩)
end

/-! ## The sign at the clearing sample

Give the receiver one more reading, from the threshold for N+1.
Keep the same memory update, including clearing on the original
schedule. The memory histories agree exactly. At step N, the finer
reading distinguishes every compatible old memory. The core charges
zero ticks and its branchwise implementation test permits zero heat.

This comparison conditions on the extra reading being available.
It does not pay for acquiring or subsequently discarding that reading.
-/

private def informed (N : ℕ) : FiniteCut (Bool × ℕ) (Reading × Option Bool) Bool :=
  ⟨fun p => ((peakCut N).obs p, readF (N+1) p), fun m o => (peakCut N).u m o.1⟩

section
variable (bath : ThermalBath) (N : ℕ) (hN : 0 < N)
  (hs : ∀ b (n : ℕ), sample (N+1) b n = if n < N+1 then some b else none)
  (hm : ∀ b j k, recordAtF forward (peakCut N) false k (b,j) =
    if j = 0 ∧ 0 < k ∧ k ≤ N then b else false)
  (ht : ∀ k, (cutCount forward (peakCut N) false).count k = if N < k then 1 else 0)

#guard_msgs (drop info) in
#check (show
    let C := peakCut N
    let R := informed N
    (∀ k w, recordAtF forward R false k w = recordAtF forward C false k w) ∧
    (∀ k, (cutCount forward R false).count k = 0) ∧
    (∀ k, ∀ o ∈ realizedObs forward R k, ∃ p : ThermodynamicProcess (Ω := Bool) bath,
      Implements forward R false k o p ∧ p.heat = 0) from by
  intro C R
  have same (k : ℕ) (w : Bool × ℕ) :
      recordAtF forward R false k w = recordAtF forward C false k w := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change C.u (recordAtF forward R false k w) (C.obs (forward.T^[k] w)) =
        C.u (recordAtF forward C false k w) (C.obs (forward.T^[k] w))
      rw [ih]
  have inject (k : ℕ) (o : Reading × Option Bool) (ho : o ∈ realizedObs forward R k) :
      Set.InjOn (fun m => R.u m o) (compatibleMem forward R false k o : Set Bool) := by
    by_cases hk : k = N
    · subst k
      have known (m : Bool) (h : m ∈ compatibleMem forward R false N o) :
          m = o.2.getD false := by
        obtain ⟨⟨b,j⟩,rfl,rfl⟩ := (mem_compatibleMem forward R false N o m).mp h
        have step (i : ℕ) : forward.T^[i] (b,j) = (b,j+i) := by
          induction i with
          | zero => rfl
          | succ i ih => rw [Function.iterate_succ_apply',ih]; rfl
        rw [same,step]
        change recordAtF forward (peakCut N) false N (b,j) =
          (sample (N+1) b ↑(j+N : ℕ)).getD false
        rw [hm,hs]
        split_ifs <;> first | rfl | omega
      exact fun m hm' n hn _ => (known m hm').trans (known n hn).symm
    · have liftMem (m : Bool) (h : m ∈ compatibleMem forward R false k o) :
          m ∈ compatibleMem forward C false k o.1 := by
        obtain ⟨w,hw,hw'⟩ := (mem_compatibleMem forward R false k o m).mp h
        exact (mem_compatibleMem forward C false k o.1 m).mpr
          ⟨w,(same k w).symm.trans hw,congrArg Prod.fst hw'⟩
      obtain ⟨w,hw⟩ := ho
      intro m ha n hb he
      by_contra hne
      have hpos := (tick_iff_collapse forward C false k).mpr
        ⟨o.1, ⟨w,congrArg Prod.fst hw⟩, fun inj => hne (inj (liftMem m ha) (liftMem n hb) he)⟩
      unfold C at hpos
      rw [TickCount.elapsed,ht,ht] at hpos
      split_ifs at hpos <;> first | linarith | omega
  refine ⟨same,?_,?_⟩
  · intro k
    change (∑ i ∈ Finset.range k, stepMergedBits forward R false i) = 0
    exact Finset.sum_eq_zero fun i _ =>
      (stepMergedBits_eq_zero_iff forward R false i).mpr (inject i)
  · intro k o ho
    exact (collapse_free_iff bath forward R false k o
      (compatibleMem_nonempty_of_mem_realizedObs forward R false k ho)).mpr (inject k o ho))
end

/-! ## A fixed reversible receiver

The zero count for the informed receiver was checked separately
at each step on the memories compatible at that step. Now ask for
one fixed update, injective in its internal state for each reading,
and one fixed projection to the visible bit. The source continues
unchanged. All starts at or after the peak use the same blank state.

For N > 0 the bit is true after N samples from the positive peak. It must
stay false from the next sample on. A receiver started blank at
position N sees the identical future and has to stay false from
the outset. If the next L readings are identical, this takes at
least L+2 internal states.
-/

private def tracks {O M : Type} [Fintype M] (N t : ℕ)
    (C : FiniteCut (Bool × ℕ) O M) (blank : M) (view : M → Bool) : Prop :=
  ∀ k ≤ t, ∀ w, view (recordAtF forward C blank k w) =
    recordAtF forward (peakCut N) false k w

section
variable (N : ℕ) (hN : 0 < N)
  (hm : ∀ b j k, recordAtF forward (peakCut N) false k (b,j) =
    if j = 0 ∧ 0 < k ∧ k ≤ N then b else false)
  {O M : Type} [Fintype M] (C : FiniteCut (Bool × ℕ) O M)
  (blank : M) (view : M → Bool)
  (hi : ∀ o, Function.Injective (fun m => C.u m o))

-- L = 1 gives a three-state lower bound even if C can see the
-- full current source state. The original observation stays silent
-- for every L, so no finite such receiver can match it forever.
#guard_msgs (drop info) in
#check (show ∀ L : ℕ, tracks N (N+L) C blank view →
    (∀ i < L, C.obs (true,N+i) = C.obs (true,N)) →
    L+2 ≤ Fintype.card M from by
  intro L ht hobs
  let R := recordAtF forward C blank
  let f := fun m => C.u m (C.obs (true,N))
  let a := R N (true,0)
  have step (j k : ℕ) : forward.T^[k] (true,j) = (true,j+k) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ih]; rfl
  have move (j k : ℕ) : R (k+1) (true,j) = C.u (R k (true,j)) (C.obs (true,j+k)) := by
    rw [← step]
    rfl
  have runs (i : ℕ) (h : i ≤ L) :
      f^[i] a = R (N+i) (true,0) ∧ f^[i] blank = R i (true,N) := by
    induction i with
    | zero => exact ⟨rfl,rfl⟩
    | succ i ih =>
      obtain ⟨hu,hv⟩ := ih (by omega)
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',hu,hv,
        ← Nat.add_assoc, move, move, zero_add,hobs i h]
      exact ⟨rfl,rfl⟩
  have start : view a = true := by
    unfold a R
    rw [ht N (by omega), hm]
    simp [hN]
  have noRepeat (i j : ℕ) (hij : i < j) (hj : j ≤ L) : f^[i] a ≠ f^[j] a := by
    intro he
    have hg : a = f^[j-i] a := by
      apply (hi (C.obs (true,N))).iterate i
      change f^[i] a = f^[i] (f^[j-i] a)
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hij.le]
      exact he
    have hfalse : view (f^[j-i] a) = false := by
      rw [(runs (j-i) (by omega)).1, ht _ (by omega), hm, ite_eq_right (by omega)]
    exact (by decide : true ≠ false) (start.symm.trans ((congrArg view hg).trans hfalse))
  have distinct (i : ℕ) (h : i ≤ L) : f^[i] a ≠ f^[L] blank := by
    intro he
    have hg : a = f^[L-i] blank := by
      apply (hi (C.obs (true,N))).iterate i
      change f^[i] a = f^[i] (f^[L-i] blank)
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le h]
      exact he
    have hfalse : view (f^[L-i] blank) = false := by
      rw [(runs (L-i) (by omega)).2, ht _ (by omega), hm, ite_eq_right (by omega)]
    exact (by decide : true ≠ false) (start.symm.trans ((congrArg view hg).trans hfalse))
  let encode : Option (Fin (L+1)) → M
    | none => f^[L] blank
    | some i => f^[i.val] a
  have hinj : Function.Injective encode := by
    intro x y he
    cases x <;> cases y
    · rfl
    · exact (distinct _ (by omega) he.symm).elim
    · exact (distinct _ (by omega) he).elim
    · rename_i i j
      rcases lt_trichotomy i.val j.val with h | h | h
      · exact (noRepeat _ _ h (by omega) he).elim
      · exact congrArg some (Fin.ext h)
      · exact (noRepeat _ _ h (by omega) he.symm).elim
  have he := Fintype.card_le_of_injective encode hinj
  rw [Fintype.card_option,Fintype.card_fin] at he
  exact he)
end

/-! ### Matching the bound

Use one blank state and a cycle of L+1 states. Only position zero
on the cycle displays true. A positive peak swaps that position
with the blank. Silence advances the cycle while the blank stays
put. This implements the requested display through L silent
samples. The next one brings the visible bit back.

The marked version adds a single amplitude test. The finer detector
is still live on the first silent sample, so the cycle advances
exactly once. It never needs the finer detector's sign. Both rules
are permutations for every input, including inputs the pulse never
produces. Neither rule receives the step index.
-/

open Fin.NatCast

private abbrev Cell (L : ℕ) := Option (Fin (L+1))
private def display {L : ℕ} (m : Cell L) : Bool := decide (m = some 0)

private def action (L : ℕ) (o : Reading × Bool) : Equiv.Perm (Cell L) :=
  if o.1.1 = some true then Equiv.swap none (some 0)
  else if o.1.2 = false ∧ o.2 = true then Equiv.optionCongr (Equiv.addRight 1)
  else Equiv.refl _

private def machine (N L : ℕ) (marked : Bool) :
    FiniteCut (Bool × ℕ) (Reading × Bool) (Cell L) :=
  ⟨fun p => ((peakCut N).obs p, !marked || (readF (N+1) p).isSome),
    fun m o => action L o m⟩

private def advances (N k : ℕ) (marked : Bool) :=
  if marked then min (k-N) 1 else k-N

section
variable (N L : ℕ) (marked : Bool) (hN : 0 < N)
  (hs : ∀ D b (n : ℕ), sample D b n = if n < D then some b else none)

#guard_msgs (drop info) in
#check (show
    let C := machine N L marked
    (∀ o, Function.Injective (fun m => C.u m o)) ∧
    (∀ k, (cutCount forward C none).count k = 0) ∧
    (∀ b j k, recordAtF forward C none k (b,j) =
      if j = 0 ∧ b = true ∧ 0 < k then some (advances N k marked : Fin (L+1)) else none) from by
  intro C
  have inj (o : Reading × Bool) : Function.Injective (fun m => C.u m o) :=
    (action L o).injective
  refine ⟨inj, sliceInjective_updateCutTime_eq_zero forward C inj none, ?_⟩
  intro b j k
  have obs (i : ℕ) : C.obs (forward.T^[i] (b,j)) =
      ((if j+i = 0 then some b else none, decide (j+i < N)),
        !marked || decide (j+i < N+1)) := by
    have step : forward.T^[i] (b,j) = (b,j+i) := by
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply',ih]; rfl
    rw [step]
    simp only [C,machine,peakCut,readF,hs]
    by_cases h : j+i < N <;> by_cases q : j+i < N+1 <;> simp [h,q]
  induction k with
  | zero => simp [recordAtF,foldHistory]
  | succ k ih =>
    change action L (C.obs (forward.T^[k] (b,j))) (recordAtF forward C none k (b,j)) = _
    rw [ih,obs]
    by_cases hp : j+k = 0
    · have hj : j = 0 := by omega
      have hk : k = 0 := by omega
      subst j k
      cases b
      · simp [action]
        split <;> rfl
      · simp [action, advances, show 1 - N = 0 by omega]
    rw [ite_eq_right hp]
    by_cases ha : j = 0 ∧ b = true
    · obtain ⟨rfl,rfl⟩ := ha
      have hk : 0 < k := by omega
      simp only [action, zero_add, reduceCtorEq, ↓reduceIte, hk, Nat.succ_pos, and_self]
      split
      · rename_i h
        have hinc : advances N (k+1) marked = advances N k marked + 1 := by
          cases marked <;> simp [advances] at h ⊢ <;> omega
        rw [hinc,Nat.cast_add,Nat.cast_one]
        rfl
      · rename_i h
        have heq : advances N (k+1) marked = advances N k marked := by
          cases marked <;> simp [advances] at h ⊢ <;> omega
        rw [heq]
        rfl
    · rw [ite_eq_right (by tauto : ¬ (j = 0 ∧ b = true ∧ 0 < k)),
          ite_eq_right (by tauto : ¬ (j = 0 ∧ b = true ∧ 0 < k+1))]
      simp only [action, reduceCtorEq, ↓reduceIte]
      split <;> rfl)
end

-- Specialise the state formula to the required visible history.
-- The unmarked machine receives a constant extra flag. Its only
-- varying input is the original reading. The marked machine needs
-- two positions on the cycle, for three internal states in total.
section
variable (N L : ℕ) (hN : 0 < N)
  (hs : ∀ D b (n : ℕ), sample D b n = if n < D then some b else none)
  (hm : ∀ b j k, recordAtF forward (peakCut N) false k (b,j) =
    if j = 0 ∧ 0 < k ∧ k ≤ N then b else false)
  (hr : ∀ R (flag b : Bool) j k, recordAtF forward (machine N R flag) none k (b,j) =
    if j = 0 ∧ b = true ∧ 0 < k then some (advances N k flag : Fin (R+1)) else none)

#guard_msgs (drop info) in
#check (show
    let C := machine N L false
    (∀ i : ℕ, C.obs (true,N+i) = (silent,true)) ∧
    Fintype.card (Cell L) = L+2 ∧ tracks N (N+L) C none display ∧
    display (recordAtF forward C none (N+L+1) (true,0)) = true ∧
    recordAtF forward (peakCut N) false (N+L+1) (true,0) = false ∧
    Fintype.card (Cell 1) = 3 ∧
    (∀ t, tracks N t (machine N 1 true) none display) from by
  intro C
  have agrees (R : ℕ) (flag : Bool) (k : ℕ) (b : Bool) (j : ℕ)
      (hfit : advances N k flag < R+1) :
      display (recordAtF forward (machine N R flag) none k (b,j)) =
        recordAtF forward (peakCut N) false k (b,j) := by
    have hz : (advances N k flag : Fin (R+1)) = 0 ↔ k ≤ N := by
      rw [Fin.ext_iff, Fin.val_cast_of_lt hfit, Fin.val_zero]
      unfold advances
      split <;> omega
    rw [hr,hm]
    by_cases hj : j = 0 <;> by_cases hp : 0 < k <;> cases b <;>
      simp [display,hj,hp,hz]
  refine ⟨?_, by simp [Cell], ?_, ?_, ?_, by simp [Cell], ?_⟩
  · intro i
    have hb : ¬ N+i < N := by omega
    simp [C,machine,peakCut,readF,hs,hN.ne',hb,silent]
  · rintro k hk ⟨b,j⟩
    exact agrees L false k b j (by simp [advances]; omega)
  · unfold C
    rw [hr,ite_eq_left (by simp)]
    have he : advances N (N+L+1) false = L+1 := by simp [advances]; omega
    simp [display,he]
  · rw [hm,ite_eq_right (by omega)]
  · rintro t k _ ⟨b,j⟩
    exact agrees 1 true k b j (by simp [advances]))

-- After the marked receiver clears, both peak runs display false.
-- Their internal states still determine which sign arrived.
#guard_msgs (drop info) in
#check (show ∀ k, N < k →
    recordAtF forward (machine N 1 true) none k (true,0) = some 1 ∧
    recordAtF forward (machine N 1 true) none k (false,0) = none ∧
    display (L := 1) (some 1) = display (L := 1) none from by
  intro k hk
  have ha : advances N k true = 1 := by simp [advances]; omega
  rw [hr,hr]
  simp [ha,show 0 < k by omega,display])
end

/-! ## Reusing the receiver for independent signs

Feed one receiver a sequence of prepared pulses. Each starts at
its peak and runs through its first silent sample, inclusive. The
next pulse inherits the entire receiver memory. Only the source
is prepared anew. First check the memory requirement assuming a
supply of pulses. The last sections test the return to each peak.

A word lists the most recent pulse first. All words are allowed.
The display must show each sign through the live samples, then
clear, even on the last pulse. The receiver gets no pulse index.
-/

section
variable {O M : Type} [Fintype M]

private def carried (N : ℕ) (C : FiniteCut (Bool × ℕ) O M) (blank : M) :
    (k : ℕ) → (Fin k → Bool) → M
  | 0, _ => blank
  | k+1, w => recordAtF forward C (carried N C blank k (Fin.tail w)) (N+1) (w 0,0)

private def repeats (N n : ℕ) (C : FiniteCut (Bool × ℕ) O M)
    (blank : M) (view : M → Bool) : Prop :=
  view blank = false ∧ ∀ k < n, ∀ (w : Fin k → Bool) (b : Bool),
    let R := recordAtF forward C (carried N C blank k w)
    (∀ i, 0 < i → i ≤ N → view (R i (b,0)) = b) ∧ view (R (N+1) (b,0)) = false

-- With identical readings at clearing, the state after k pulses
-- still determines the whole word. The last positive display also
-- needs its own states, disjoint from all cleared states.
#guard_msgs (drop info) in
#check (show ∀ (N r : ℕ), 0 < N → ∀ (C : FiniteCut (Bool × ℕ) O M)
    (blank : M) (view : M → Bool),
    (∀ o, Function.Injective (fun m => C.u m o)) →
    C.obs (true,N) = C.obs (false,N) →
    repeats N (r+1) C blank view →
    (∀ k ≤ r+1, Function.Injective (carried N C blank k)) ∧
    3 * 2^r ≤ Fintype.card M from by
  intro N r hN C blank view hi hs h
  let R := carried N C blank
  let live := fun (m : M) (b : Bool) => recordAtF forward C m N (b,0)
  have last (k : ℕ) (w : Fin (k+1) → Bool) :
      R (k+1) w = C.u (live (R k (Fin.tail w)) (w 0)) (C.obs (false,N)) := by
    have step (i : ℕ) : forward.T^[i] (w 0,0) = (w 0,i) := by
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply',ih]; rfl
    have same : C.obs (forward.T^[N] (w 0,0)) = C.obs (false,N) := by
      rw [step]
      cases w 0 <;> first | rfl | exact hs
    rw [← same]
    rfl
  have undo (b : Bool) (i : ℕ) :
      Function.Injective (fun m => recordAtF forward C m i (b,0)) := by
    induction i with
    | zero => exact Function.injective_id
    | succ i ih => exact (hi (C.obs (forward.T^[i] (b,0)))).comp ih
  have inj (k : ℕ) (hk : k ≤ r+1) : Function.Injective (R k) := by
    induction k with
    | zero => exact fun _ _ _ => Subsingleton.elim _ _
    | succ k ih =>
      intro w v hw
      rw [last,last] at hw
      have he := hi _ hw
      have sign : w 0 = v 0 :=
        ((h.2 k hk (Fin.tail w) (w 0)).1 N hN le_rfl).symm.trans
          ((congrArg view he).trans ((h.2 k hk (Fin.tail v) (v 0)).1 N hN le_rfl))
      change live _ (w 0) = live _ (v 0) at he
      rw [sign] at he
      have tail := ih (by omega) (undo _ N he)
      exact (Fin.cons_self_tail w).symm.trans (by rw [sign,tail,Fin.cons_self_tail])
  let pos := fun w => live (R r w) true
  have sep (w : Fin (r+1) → Bool) (v : Fin r → Bool) : R (r+1) w ≠ pos v := by
    intro he
    have a : view (R (r+1) w) = false := (h.2 r (Nat.lt_succ_self r) (Fin.tail w) (w 0)).2
    have b : view (pos v) = true := (h.2 r (Nat.lt_succ_self r) v true).1 N hN le_rfl
    rw [he,b] at a
    contradiction
  have embed : Function.Injective (Sum.elim (R (r+1)) pos) := by
    intro x y he
    cases x <;> cases y
    · exact congrArg Sum.inl (inj _ le_rfl he)
    · exact (sep _ _ he).elim
    · exact (sep _ _ he.symm).elim
    · exact congrArg Sum.inr (inj r (by omega) (undo true N he))
  have card := Fintype.card_le_of_injective _ embed
  simp only [Fintype.card_sum,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,pow_succ] at card
  exact ⟨inj, by omega⟩)
end

/-! ### The two observation rules

Use the original peak and presence readings, plus either the
presence or the signed reading of the finer detector. At the peak
apply the permutation selected by the sign. On weak live samples
do nothing. On silence apply the permutation selected by the extra
reading. Each pulse uses the same rule.
-/

private def device {D M : Type} [Fintype M] (N : ℕ) (mark : Option Bool → D)
    (load : Bool → Equiv.Perm M) (close : D → Equiv.Perm M) :
    FiniteCut (Bool × ℕ) (Reading × D) M :=
  ⟨fun p => ((peakCut N).obs p, mark (readF (N+1) p)),
   fun m o => match o.1.1 with
     | some b => load b m
     | none => if o.1.2 then m else close o.2 m⟩

private def pulseRule (N : ℕ) : Prop :=
  ∀ {D M : Type} [Fintype M] (mark : Option Bool → D)
      (load : Bool → Equiv.Perm M) (close : D → Equiv.Perm M),
    let C := device N mark load close
    (∀ o, Function.Injective (fun m => C.u m o)) ∧
    (∀ m k, (cutCount forward C m).count k = 0) ∧
    ∀ (m : M) (b : Bool),
      (∀ i, 0 < i → i ≤ N → recordAtF forward C m i (b,0) = load b m) ∧
      recordAtF forward C m (N+1) (b,0) = close (mark (some b)) (load b m)

section
variable (N : ℕ) (hN : 0 < N)
  (hs : ∀ D b (n : ℕ), sample D b n = if n < D then some b else none)

#guard_msgs (drop info) in
#check (show pulseRule N from by
  intro D M inst mark load close C
  have inj (o : Reading × D) : Function.Injective (fun m => C.u m o) := by
    rcases o with ⟨⟨_|b,f⟩,d⟩
    · cases f
      · exact (close d).injective
      · exact Function.injective_id
    · exact (load b).injective
  refine ⟨inj, fun m => sliceInjective_updateCutTime_eq_zero forward C inj m, ?_⟩
  intro m b
  have step (i : ℕ) : forward.T^[i] (b,0) = (b,i) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',ih]; rfl
  have next (i : ℕ) : recordAtF forward C m (i+1) (b,0) =
      C.u (recordAtF forward C m i (b,0)) (C.obs (b,i)) := by
    rw [← step i]
    rfl
  have live (i : ℕ) (hi : 0 < i) (hle : i ≤ N) :
      recordAtF forward C m i (b,0) = load b m := by
    induction i with
    | zero => omega
    | succ i ih =>
      rw [next]
      by_cases hz : i = 0
      · subst i
        simp [C,device,peakCut,readF,hs,recordAtF,foldHistory]
      rw [ih (by omega) (by omega)]
      simp [C,device,peakCut,readF,hs,hz,show i < N by omega]
  exact ⟨live, by rw [next,live N hN le_rfl]; simp [C,device,peakCut,readF,hs,hN.ne']⟩)
end

/-! ### Sharp capacity with the unsigned marker

For r+1 pulses put B = 2^r. Before each peak the stored word
is a number x below B, padded with leading zeros. A negative peak
leaves x in place. A positive peak moves it to 2B+x, the region
where the display is true. Clearing maps those two regions to 2x
and 2x+1 respectively. This appends one bit. The maps specified on
these inputs extend to permutations of all 3B states. No promise
is made about a further pulse after capacity is reached.
-/

section
variable (N : ℕ) (hN : 0 < N) (hp : pulseRule N)
  (hs : ∀ D b (n : ℕ), sample D b n = if n < D then some b else none)

#guard_msgs (drop info) in
#check (show ∀ r : ℕ,
    let M := Fin (3 * 2^r)
    ∃ (C : FiniteCut (Bool × ℕ) (Reading × Bool) M) (blank : M) (view : M → Bool),
      C.obs = (machine N 1 true).obs ∧ C.obs (true,N) = C.obs (false,N) ∧
      (∀ o, Function.Injective (fun m => C.u m o)) ∧
      repeats N (r+1) C blank view from by
  intro r M
  let B := 2^r
  have hb : 0 < B := by unfold B; positivity
  let base : Fin B → M := fun x => ⟨x.val, by change x.val < 3*B; omega⟩
  let peak : Bool → Fin B → M := fun b x =>
    ⟨if b then 2*B + x.val else x.val, by change _ < 3*B; split <;> omega⟩
  let pack : Bool × Fin B → M := fun p =>
    ⟨2*p.2.val + (if p.1 then 1 else 0), by change _ < 3*B; split <;> omega⟩
  have hin : Function.Injective base := by
    intro x y he
    have e := congrArg Fin.val he
    exact Fin.ext e
  have hpeak : Function.Injective (Function.uncurry peak) := by
    rintro ⟨b,x⟩ ⟨c,y⟩ he
    have e := congrArg Fin.val he
    cases b <;> cases c <;> simp [Function.uncurry,peak] at e ⊢ <;> omega
  have hpack : Function.Injective pack := by
    rintro ⟨b,x⟩ ⟨c,y⟩ he
    have e := congrArg Fin.val he
    cases b <;> cases c <;> simp [pack] at e ⊢ <;> omega
  have select (b : Bool) : ∃ f : Equiv.Perm M, ∀ x, f (base x) = peak b x := by
    apply Equiv.Perm.exists_extending_pair _ _ hin
    intro x y he
    exact congrArg Prod.snd (hpeak (a₁ := (b,x)) (a₂ := (b,y)) he)
  choose load hl using select
  obtain ⟨put,hu⟩ := Equiv.Perm.exists_extending_pair _ _ hpeak hpack
  let close := fun d : Bool => if d then put else Equiv.refl M
  let C := device N Option.isSome load close
  let blank : M := ⟨0, by change 0 < 3*B; omega⟩
  let view := fun x : M => decide (2*B ≤ x.val)
  have rule := hp Option.isSome load close
  have putBit (b : Bool) (x : Fin B) :
      recordAtF forward C (base x) (N+1) (b,0) = pack (b,x) := by
    rw [(rule.2.2 _ _).2,hl]
    exact hu (b,x)
  have small (k : ℕ) (hk : k ≤ r) (w : Fin k → Bool) :
      (carried N C blank k w).val < 2^k := by
    induction k with
    | zero => simp [carried,blank]
    | succ k ih =>
      have h := ih (by omega) (Fin.tail w)
      have bound : 2^k ≤ B := Nat.pow_le_pow_right (by decide) (by omega)
      let x : Fin B := ⟨_, h.trans_le bound⟩
      change (recordAtF forward C (base x) (N+1) (w 0,0)).val < _
      rw [putBit,pow_succ]
      simp only [pack,x]
      split <;> omega
  refine ⟨C, blank, view, ?_, ?_, rule.1, ?_, ?_⟩
  · funext p
    simp [C,device,machine]
  · simp [C,device,peakCut,readF,hs,hN.ne']
  · simp [view,blank]; omega
  · intro k hk w b R
    have bound : 2^k ≤ B := Nat.pow_le_pow_right (by decide) (by omega)
    let x : Fin B := ⟨_, (small k (by omega) w).trans_le bound⟩
    constructor
    · intro i hi hle
      change view (recordAtF forward C (base x) i (b,0)) = b
      rw [(rule.2.2 _ _).1 i hi hle,hl]
      cases b <;> simp [view,peak]
      omega
    · change view (recordAtF forward C (base x) (N+1) (b,0)) = false
      rw [putBit]
      cases b <;> simp [view,pack]
      omega)
end

/-! ### Reusing one bit with the signed reading

When the finer detector still gives the sign on clearing, the
same flip can be applied twice. The whole memory then returns to
blank. This works for arbitrarily many complete pulses. Starting
partway through a pulse breaks the pairing, so this does not meet
the earlier requirement covering all starting offsets.
-/

section
variable (N : ℕ) (hp : pulseRule N) (hN : 0 < N)
  (hs : ∀ D b (n : ℕ), sample D b n = if n < D then some b else none)
  (hm : ∀ b j k, recordAtF forward (peakCut N) false k (b,j) =
    if j = 0 ∧ 0 < k ∧ k ≤ N then b else false)

-- Check the target display directly against the original receiver.
#guard_msgs (drop info) in
#check (show (∀ n, repeats N n (peakCut N) false id) ∧
    recordAtF forward (peakCut N) false 1 (true,N) = false from by
  have clear (k : ℕ) (w : Fin k → Bool) : carried N (peakCut N) false k w = false := by
    induction k with
    | zero => rfl
    | succ k ih => rw [carried,ih,hm,ite_eq_right (by omega)]
  refine ⟨?_, by rw [hm,ite_eq_right (by omega)]⟩
  intro n
  refine ⟨rfl,?_⟩
  intro k _ w b R
  unfold R
  rw [clear]
  exact ⟨fun i hi hle => by simp [hm,hi,hle], by simp [hm]⟩)

#guard_msgs (drop info) in
#check (show ∃ C : FiniteCut (Bool × ℕ) (Reading × Option Bool) Bool,
    C.obs = (informed N).obs ∧
    (∀ o, Function.Injective (fun m => C.u m o)) ∧
    (∀ k w, carried N C false k w = false) ∧
    (∀ n, repeats N n C false id) ∧
    recordAtF forward C false 1 (true,N) = true from by
  let flip := fun b : Bool => if b then Equiv.swap false true else Equiv.refl Bool
  let close := fun o : Option Bool => flip (o.getD false)
  let C := device N id flip close
  have rule := hp id flip close
  have clear (k : ℕ) (w : Fin k → Bool) : carried N C false k w = false := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [carried,ih,(rule.2.2 _ _).2]
      cases w 0 <;> simp [flip,close]
  have late : recordAtF forward C false 1 (true,N) = true := by
    change C.u false (C.obs (true,N)) = true
    simp [C,device,peakCut,readF,hs,hN.ne',flip,close]
  refine ⟨C,rfl,rule.1,clear,?_,late⟩
  intro n
  refine ⟨rfl,?_⟩
  intro k _ w b R
  unfold R
  rw [clear]
  constructor
  · intro i hi hle
    rw [(rule.2.2 _ _).1 i hi hle]
    cases b <;> simp [flip]
  · rw [(rule.2.2 _ _).2]
    cases b <;> simp [flip,close])
end

/-! ## Returning the wave energy to prepare the next peak

At unit gains the two phases store 2 - cos θ - cos φ. Give the
source an ideal energy store, empty at each peak. It accepts both
outgoing waves and supplies both incoming waves at their net power.
Its charge is therefore cos θ + cos φ. Require the charge to stay
between zero and capacity Q throughout each segment.

A return consists of finitely many controlled segments between
samples. The phases must agree at the joins. The port amplitudes
can change there. With quietCommon true the incoming common wave
is zero. The difference wave can still drive the return. The
controls and the sign sequence are supplied, with no bound on
power or model for the cost of the controls.
-/

private def charge (p : ℝ × ℝ) := Real.cos p.1 + Real.cos p.2
private def pairAt (b : Bool) (t : ℝ) := (signed b t, -signed b t)

private def leg (Q : ℝ) (quietCommon : Bool) (p q : ℝ × ℝ) : Prop :=
  ∃ x y A B C D : ℝ → ℝ, exterior 1 1 1 x y A B C D ∧
    (x 0,y 0) = p ∧ (x 1,y 1) = q ∧
    ∀ t ∈ Set.Icc (0:ℝ) 1, charge (x t,y t) ∈ Set.Icc 0 Q ∧
      (quietCommon = true → A t = 0)

private def cycling (N : ℕ) (Q : ℝ) (quietCommon : Bool) : Prop :=
  (∀ b t, t ∈ Set.Icc (0:ℝ) N → charge (pairAt b t) ∈ Set.Icc 0 Q) ∧
  ∀ b c, Relation.ReflTransGen (leg Q quietCommon) (pairAt b N) (pairAt c 0)

-- The charge follows the same exterior power law on the quiet
-- pulse and every controlled return segment.
#guard_msgs (drop info) in
#check (show ∀ x y A B C D, exterior 1 1 1 x y A B C D →
    ∀ t, HasDerivAt (fun s => charge (x s,y s))
      (B t ^ 2 + D t ^ 2 - (A t ^ 2 + C t ^ 2)) t from by
  intro x y A B C D h t
  obtain ⟨ha,hc,hd,he⟩ := h t
  unfold charge
  convert hd.cos.add he.cos using 1
  linear_combination (B t - A t)*ha + (D t - C t)*hc)

-- If the common input is quiet, the deficit 1 - cos (x+y)
-- has derivative -2 * charge * deficit. From a mirrored start it
-- stays zero. Crossing x = 0 would therefore fill a two-unit store.
private def barrier : Prop :=
  ∀ (Q : ℝ), Q < 2 → ∀ p q, Relation.ReflTransGen (leg Q true) p q →
    Real.cos (p.1+p.2) = 1 → 0 < p.1 → Real.cos (q.1+q.2) = 1 ∧ 0 < q.1

#guard_msgs (drop info) in
#check (show barrier from by
  intro Q hQ p q h hsum hpos
  induction h with
  | refl => exact ⟨hsum,hpos⟩
  | tail _ hl ih =>
    obtain ⟨x,y,A,B,C,D,hx,rfl,rfl,hr⟩ := hl
    let F := fun t => Real.cos (x t + y t)
    have hd (t : ℝ) : HasDerivAt F (-Real.sin (x t+y t) *
        ((A t - B t + 1*(C t - D t)) + (A t - B t - 1*(C t - D t)))) t :=
      ((hx t).2.2.1.add (hx t).2.2.2).cos
    have hf : Differentiable ℝ F := fun t => (hd t).differentiableAt
    have mono : MonotoneOn F (Set.Icc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hf.continuous.continuousOn hf.differentiableOn
      intro t ht
      obtain ⟨hbound,hzero⟩ := hr t (interior_subset ht)
      have a := hzero rfl
      have b : B t = Real.sin (x t) + Real.sin (y t) := by simpa [a] using (hx t).1
      rw [(hd t).deriv,a,b]
      have key : Real.sin (x t + y t) * (Real.sin (x t) + Real.sin (y t)) =
          charge (x t,y t) * (1 - Real.cos (x t + y t)) := by
        simp only [charge,Real.sin_add,Real.cos_add]
        linear_combination Real.cos (y t) * Real.sin_sq_add_cos_sq (x t) +
          Real.cos (x t) * Real.sin_sq_add_cos_sq (y t)
      nlinarith only [key,mul_nonneg hbound.1 (sub_nonneg.mpr (Real.cos_le_one (x t + y t)))]
    have same (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : F t = 1 :=
      le_antisymm (Real.cos_le_one _) (ih.1 ▸ mono (Set.left_mem_Icc.mpr zero_le_one) ht ht.1)
    refine ⟨same 1 (Set.right_mem_Icc.mpr zero_le_one),?_⟩
    change 0 < x 1
    by_contra! hneg
    have cx : Continuous x := continuous_iff_continuousAt.mpr fun t =>
      (hx t).2.2.1.continuousAt
    obtain ⟨s,hs,hz⟩ := intermediate_value_Icc' zero_le_one cx.continuousOn
      (show (0:ℝ) ∈ Set.Icc (x 1) (x 0) from ⟨hneg,ih.2.le⟩)
    have he := same s hs
    have hb := (hr s hs).1.2
    simp [F,charge,hz] at he hb
    linarith)

/-! ### Straight segments at the two ports

Set the incoming and outgoing amplitudes from the specified
constant angular rates. Opposite angles need no common wave.
-/

private def ramp (a b t : ℝ) := a + (b-a)*t
private def straight : Prop :=
  ∀ (Q : ℝ) (quiet : Bool) (x y u v : ℝ),
    (∀ t ∈ Set.Icc (0:ℝ) 1, charge (ramp x u t, ramp y v t) ∈ Set.Icc 0 Q) →
    (quiet = true → y = -x ∧ v = -u) → leg Q quiet (x,y) (u,v)

#guard_msgs (drop info) in
#check (show straight from by
  intro Q quiet x y u v hb hm
  let X := ramp x u
  let Y := ramp y v
  let sum := fun (s t : ℝ) => (Real.sin (X t) + Real.sin (Y t))/2 + s/4
  let diff := fun (s t : ℝ) => (Real.sin (X t) - Real.sin (Y t))/2 + s/4
  let a := (u-x)+(v-y)
  let c := (u-x)-(v-y)
  refine ⟨X,Y,sum a,sum (-a),diff c,diff (-c),?_,by simp [X,Y,ramp],
    by simp [X,Y,ramp],?_⟩
  · intro t
    have d (p q : ℝ) : HasDerivAt (ramp p q) (q-p) t := by
      simpa only [mul_one] using! (((hasDerivAt_id' t).const_mul (q-p)).const_add p)
    refine ⟨by unfold sum; ring, by unfold diff; ring,?_,?_⟩
    · convert d x u using 1
      unfold sum diff a c
      ring
    · convert d y v using 1
      unfold sum diff a c
      ring
  · intro t ht
    refine ⟨hb t ht,?_⟩
    intro h
    obtain ⟨hy,hv⟩ := hm h
    have he : Y t = -X t := by unfold Y X ramp; rw [hy,hv]; ring
    simp only [sum,he,Real.sin_neg,a,hy,hv]
    ring)

-- The release by a positive integer N exceeds one unit and
-- stays below two. This leaves enough room to move one phase
-- while the other stays at a peak.
private def capacity (N : ℕ) := 2 * Real.cos (pulse N)

private def decayBounds (N : ℕ) : Prop :=
  1 ≤ capacity N ∧ capacity N < 2 ∧
  (∀ t, t ∈ Set.Icc (0:ℝ) N → pulse N ≤ pulse t ∧ pulse t ≤ Real.pi/2) ∧
  0 < pulse N ∧ pulse 0 = Real.pi/2

#guard_msgs (drop info) in
#check (show ∀ N, 0 < N → decayBounds N from by
  intro N hN
  have peak : pulse 0 = Real.pi/2 := by simp [pulse,angle,Real.arctan_one]; ring
  have anti : Antitone pulse := by
    intro x y h
    exact mul_le_mul_of_nonneg_left (Real.arctan_le_arctan_iff.mpr
      (Real.exp_le_exp.mpr (by linarith))) (by norm_num)
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < pulse N := mul_pos (by norm_num) (Real.arctan_pos.mpr (Real.exp_pos _))
  have small : Real.exp (-2*N) ≤ 1/3 := by
    rw [neg_mul,Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (2*N)])
  refine ⟨?_,?_,fun t ht => ⟨anti ht.2,(anti ht.1).trans_eq peak⟩,hp,peak⟩
  · have hs : Real.exp (-2*N)^2 ≤ (1/3:ℝ)^2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le small 2
    rw [capacity,pulse,angle,Real.cos_two_mul_eq_one_sub,Real.sin_arctan,
      div_pow,Real.sq_sqrt (by positivity)]
    field_simp
    rw [neg_mul] at hs
    linarith
  · have ha : pulse N ≤ Real.pi := by
      have := (anti (show (0:ℝ) ≤ N by positivity)).trans_eq peak
      linarith [Real.pi_pos]
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) ha hp
    rw [Real.cos_zero] at this
    unfold capacity
    linarith)

/-! ### Exact energy capacity for all transitions

The difference input alone can reverse a sign by driving the pair
through zero together. With both inputs, first return to the old
peak, then move one phase at a time to the new peak. A phase held
at a peak keeps one unit of energy in the pair. The store needs
only the capacity already required by the outgoing pulse.
-/

section
variable (N : ℕ) (hb : decayBounds N) (hs : straight) (hi : barrier)

#guard_msgs (drop info) in
#check (show ∀ Q quiet, cycling N Q quiet ↔ (if quiet then 2 else capacity N) ≤ Q from by
  intro Q quiet
  obtain ⟨hl,hu,range,hpos,hpeak⟩ := hb
  have hn := (range N (Set.right_mem_Icc.mpr (Nat.cast_nonneg _))).2
  constructor
  · intro h
    cases quiet
    · simpa [capacity,charge,pairAt,signed,two_mul] using
        (h.1 true N (Set.right_mem_Icc.mpr (Nat.cast_nonneg _))).2
    · change 2 ≤ Q
      by_contra! hQ
      have hbad := (hi Q hQ _ _ (h.2 true false)
        (by simp [pairAt]) (by simpa [pairAt,signed] using hpos)).2
      simp [pairAt,signed,hpeak] at hbad
      linarith only [hbad,Real.pi_pos]
  intro hQ
  have hc : capacity N ≤ Q := by split at hQ <;> linarith only [hu,hQ]
  have inside (a b t : ℝ) (ha : |a| ≤ Real.pi/2) (hb : |b| ≤ Real.pi/2)
      (ht : t ∈ Set.Icc (0:ℝ) 1) : |ramp a b t| ≤ Real.pi/2 := by
    rcases abs_le.mp ha with ⟨ha,ha'⟩
    rcases abs_le.mp hb with ⟨hb,hb'⟩
    unfold ramp
    rw [abs_le]
    constructor
    · linarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha),
        mul_nonneg ht.1 (sub_nonneg.mpr hb)]
    · linarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha'),
        mul_nonneg ht.1 (sub_nonneg.mpr hb')]
  have nonneg (a : ℝ) (h : |a| ≤ Real.pi/2) : 0 ≤ Real.cos a :=
    Real.cos_nonneg_of_mem_Icc (by simpa [neg_div] using abs_le.mp h)
  have region (a : ℝ) (lo : pulse N ≤ |a|) (up : |a| ≤ Real.pi/2) :
      charge (a,-a) ∈ Set.Icc 0 Q := by
    have e := Real.cos_le_cos_of_nonneg_of_le_pi hpos.le (by linarith only [up,Real.pi_pos] : |a| ≤ Real.pi) lo
    rw [Real.cos_abs] at e
    simp only [Set.mem_Icc,charge,Real.cos_neg]
    unfold capacity at hc
    constructor <;> linarith only [nonneg a up,e,hc]
  have atPeak (b : Bool) : |signed b 0| ≤ Real.pi/2 := by
    cases b <;> simp [signed,hpeak,abs_of_pos (show 0 < Real.pi/2 by positivity)]
  have atEnd (b : Bool) : |signed b N| ≤ Real.pi/2 := by
    cases b <;> simpa [signed,abs_of_pos hpos] using hn
  have zero (b : Bool) : Real.cos (signed b 0) = 0 := by
    cases b <;> simp [signed,hpeak]
  have opp (a b t : ℝ) : ramp (-a) (-b) t = -ramp a b t := by unfold ramp; ring
  constructor
  · intro b t ht
    obtain ⟨lo,up⟩ := range t ht
    have ht' : 0 < pulse t := lt_of_lt_of_le hpos lo
    apply region <;> cases b <;> simp [signed,abs_of_pos ht',lo,up]
  intro b c
  cases quiet
  · have one : leg Q false (pairAt b N) (pairAt b 0) := by
      apply hs _ _ _ _ _ _ _ (by simp)
      intro t ht
      rw [opp]
      apply region _ _ (inside _ _ _ (atEnd b) (atPeak b) ht)
      have lo : pulse N ≤ ramp (pulse N) (pulse 0) t := by
        unfold ramp
        rw [hpeak]
        exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hn) ht.1)
      cases b <;> simp [signed,opp,abs_of_pos (hpos.trans_le lo),lo]
    have still (a t : ℝ) : ramp a a t = a := by simp [ramp]
    have two : leg Q false (pairAt b 0) (signed c 0,-signed b 0) := by
      apply hs _ _ _ _ _ _ _ (by simp)
      intro t ht
      have hn' := nonneg _ (inside _ _ _ (atPeak b) (atPeak c) ht)
      simpa only [charge,still,Real.cos_neg,zero,add_zero,zero_add] using
        (show Real.cos (ramp (signed b 0) (signed c 0) t) ∈ Set.Icc 0 Q from
          ⟨hn',(Real.cos_le_one _).trans (hl.trans hc)⟩)
    have three : leg Q false (signed c 0,-signed b 0) (pairAt c 0) := by
      apply hs _ _ _ _ _ _ _ (by simp)
      intro t ht
      rw [opp]
      have hn' := nonneg _ (inside _ _ _ (atPeak b) (atPeak c) ht)
      simpa only [charge,still,Real.cos_neg,zero,add_zero,zero_add] using
        (show Real.cos (ramp (signed b 0) (signed c 0) t) ∈ Set.Icc 0 Q from
          ⟨hn',(Real.cos_le_one _).trans (hl.trans hc)⟩)
    exact .tail (.tail (.single one) two) three
  · apply Relation.ReflTransGen.single
    apply hs _ _ _ _ _ _ _ (by simp)
    intro t ht
    rw [opp]
    have hn' := nonneg _ (inside _ _ _ (atEnd b) (atPeak c) ht)
    change 2 ≤ Q at hQ
    simp only [Set.mem_Icc,charge,Real.cos_neg]
    constructor <;> linarith only [hQ,hn',Real.cos_le_one (ramp (signed b N) (signed c 0) t)])
end

/-! ### One reversible sign source for the receiver

The two-sided shift carries the full sign sequence, including
past choices. At a peak, the current and next signs select a
return path. Reuse that choice for each occurrence of the same
ordered pair. The receiver samples only the pulse, including the
first silent sample. It has no access to the return controls.

Grouping the samples of each pulse into one update compares the
carried memory. Such grouping does not compute the count of
individual merges within the pulse.
-/

private def blockCut {O M : Type} [Fintype M] (N : ℕ)
    (C : FiniteCut (Bool × ℕ) O M) : FiniteCut (ℤ → Bool) Bool M :=
  ⟨fun w => w 0, fun m b => recordAtF forward C m (N+1) (b,0)⟩

private def recent (k : ℕ) (w : ℤ → Bool) : Fin k → Bool :=
  fun i => w ((k : ℤ) - 1 - i.val)

section
variable {O M : Type} [Fintype M] (N : ℕ)
  (C : FiniteCut (Bool × ℕ) O M) (blank : M)

#guard_msgs (drop info) in
#check (show
    (∀ k v, ∃ w, recent k w = v) ∧
    ∀ k w, recordAt bernoulliReversibleWhole (blockCut N C) blank k w =
      carried N C blank k (recent k w) from by
  constructor
  · intro k v
    refine ⟨fun z => if h : ((k:ℤ)-1-z).toNat < k then v ⟨_,h⟩ else false,?_⟩
    funext i
    simp [recent,show (k:ℤ)-1-((k:ℤ)-1-i.val) = i.val by ring]
  intro k w
  induction k with
  | zero => rfl
  | succ k ih =>
    have head : recent (k+1) w 0 = w k := by
      unfold recent
      congr 1
      simp
    have tail : Fin.tail (recent (k+1) w) = recent k w := by
      funext i
      unfold Fin.tail recent
      congr 1
      simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
      ring
    change recordAtF forward C
      (recordAt bernoulliReversibleWhole (blockCut N C) blank k w)
      (N+1) ((bernoulliShiftEquiv^[k] w) 0,0) = _
    rw [ih,bernoulliShiftEquiv_iterate,zero_add,carried,head,tail])
end

-- The capacity test applies to all transitions in every stream.
-- At each peak the store is empty again. No net heat for an
-- irreversible receiver is supplied by a cycle of this store.
section
variable (N : ℕ) (hb : decayBounds N)
  (hc : ∀ Q quiet, cycling N Q quiet ↔ (if quiet then 2 else capacity N) ≤ Q)

#guard_msgs (drop info) in
#check (show
    (∀ b, charge (pairAt b 0) = 0 ∧ charge (pairAt b N) = capacity N) ∧
    ∀ Q quiet, (if quiet then 2 else capacity N) ≤ Q ↔
      ∀ (w : ℤ → Bool) (k : ℕ),
        let s := bernoulliShiftEquiv^[k] w
        (∀ t ∈ Set.Icc (0:ℝ) N, charge (pairAt (s 0) t) ∈ Set.Icc 0 Q) ∧
        Relation.ReflTransGen (leg Q quiet) (pairAt (s 0) N) (pairAt (s 1) 0) from by
  refine ⟨?_,?_⟩
  · intro b
    cases b <;> simp [charge,pairAt,capacity,signed,hb.2.2.2.2,two_mul]
  intro Q quiet
  rw [← hc]
  constructor
  · exact fun h w k => ⟨h.1 _,h.2 _ _⟩
  · intro h
    exact ⟨fun b => (h (fun _ => b) 0).1,
      fun b c => (h (fun i => if i = 0 then b else c) 0).2⟩)
end

/-! ## Can a fixed interaction make the return?

There are two separate requirements. One is to reach the next
peak. The other is to join the quiet outgoing pulse there. The
controlled model allowed the ports to switch at each join.

At an interior peak where the store is empty and remains
nonnegative nearby, a differentiable charge must have derivative
zero. The difference input must then match the difference output,
even with the common port available. The quiet pulse has difference
input zero and outgoing power four there. A smooth join to that
pulse would contradict the power balance.
-/

section
variable (hpower : ∀ x y A B C D, exterior 1 1 1 x y A B C D →
    ∀ t, HasDerivAt (fun s => charge (x s,y s))
      (B t ^ 2 + D t ^ 2 - (A t ^ 2 + C t ^ 2)) t)

#guard_msgs (drop info) in
#check (show ∀ x y A B C D, exterior 1 1 1 x y A B C D →
    ∀ t b, (x t,y t) = pairAt b 0 →
    (∀ᶠ r in 𝓝 t, 0 ≤ charge (x r,y r)) →
    C t = D t ∧ (C t)^2 = 1 from by
  intro x y A B C D hx t b hpeak hpos
  have hp : pulse 0 = Real.pi/2 := by simp [pulse,angle,Real.arctan_one]; ring
  have zero : charge (x t,y t) = 0 := by
    rw [hpeak]
    cases b <;> simp [charge,pairAt,signed,hp]
  have low : IsLocalMin (fun r => charge (x r,y r)) t := by
    filter_upwards [hpos] with r hr
    exact zero.le.trans hr
  have h := low.hasDerivAt_eq_zero (hpower _ _ _ _ _ _ hx t)
  have ex := congrArg Prod.fst hpeak
  have ey := congrArg Prod.snd hpeak
  have hA := (hx t).1
  have hC := (hx t).2.1
  cases b <;> simp [pairAt,signed,hp] at ex ey <;>
    simp [ex,ey] at hA hC <;> rw [show B t = -A t by linarith] at h <;>
    (have eq : C t = D t := by nlinarith only [h,hC]
     exact ⟨eq,by nlinarith only [hC,eq]⟩))

-- Even if the port values at the join can be assigned freely,
-- the charge of the exact quiet pulse has right derivative four.
-- A nonnegative differentiable continuation cannot meet it at zero.
variable (hpulse : ∀ b : Bool, exterior 1 1 1 (signed b) (-(signed b)) 0 0 0
    (fun t => 2 * Real.sin (signed b t)))

#guard_msgs (drop info) in
#check (show ∀ (b : Bool) (δ : ℝ), 0 < δ → ∀ E : ℝ → ℝ,
    (∀ t ∈ Set.Icc (0:ℝ) δ, E t = charge (pairAt b t)) →
    (∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ E t) → ¬ DifferentiableAt ℝ E 0 from by
  intro b δ hδ E he hn hd
  have hp : pulse 0 = Real.pi/2 := by simp [pulse,angle,Real.arctan_one]; ring
  have hi := Set.left_mem_Icc.mpr hδ.le
  have hzero : E 0 = 0 := by
    rw [he 0 hi]
    cases b <;> simp [charge,pairAt,signed,hp]
  have low : IsLocalMin E 0 := by
    filter_upwards [hn] with t ht
    exact hzero.le.trans ht
  have d : HasDerivAt (fun t => charge (pairAt b t)) 4 0 := by
    have h := hpower _ _ _ _ _ _ (hpulse b) 0
    cases b <;> norm_num [pairAt,signed,hp] at h ⊢ <;> exact h
  have right : HasDerivWithinAt E 4 (Set.Icc (0:ℝ) δ) 0 :=
    d.hasDerivWithinAt.congr_of_mem he hi
  have uniq := uniqueDiffOn_Icc hδ 0 hi
  have eq := (hd.hasDerivAt.hasDerivWithinAt.derivWithin uniq).symm.trans
    (right.derivWithin uniq)
  linarith [low.hasDerivAt_eq_zero hd.hasDerivAt])
end

/-! ### A conservative interaction of three real coordinates

Use x and y for the difference and sum of the two sines of half
angles, normalised by √2. The remaining coordinate z stores 2z².
Two constant couplings a and b give a skew symmetric linear
system. No waveforms are specified. The formulas below solve its
initial value problem, then recover the four waves from the state.
-/

private def rotor (a b : ℝ) (x y z : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt x (-Real.pi*a*y t) t ∧
       HasDerivAt y (Real.pi*(a*x t + b*z t)) t ∧
       HasDerivAt z (-Real.pi*b*y t) t

-- The squared distance of any two solutions is constant.
-- In particular, the state at one label fixes the whole trajectory.
#guard_msgs (drop info) in
#check (show ∀ a b x y z u v w, rotor a b x y z → rotor a b u v w →
    ∀ t, (x t-u t)^2 + (y t-v t)^2 + (z t-w t)^2 =
         (x 0-u 0)^2 + (y 0-v 0)^2 + (z 0-w 0)^2 from by
  intro a b x y z u v w h g t
  let F := fun r => (x r-u r)^2 + (y r-v r)^2 + (z r-w r)^2
  have hd (s : ℝ) : HasDerivAt F 0 s := by
    obtain ⟨hx,hy,hz⟩ := h s
    obtain ⟨hu,hv,hw⟩ := g s
    convert (((hx.sub hu).pow 2).add ((hy.sub hv).pow 2)).add ((hz.sub hw).pow 2) using 1
    norm_num
    ring
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0)

private def mix (x y : ℝ) := Real.sqrt 2 / 2 * (x+y)
private def readAngle (v : ℝ) := 2 * Real.arcsin v
private def rate (v d : ℝ) := 2 * ((1 / Real.sqrt (1-v^2))*d)

-- On the unit sphere, the only singularities of the two angle
-- charts have z = 0 and y nonzero. The orbit below avoids them.
private def chartRule : Prop :=
  ∀ x y z : ℝ, x^2 + y^2 + z^2 = 1 → (z = 0 → y = 0) →
    |mix x y| < 1 ∧ |mix (-x) y| < 1 ∧
    charge (readAngle (mix x y),readAngle (mix (-x) y)) = 2*z^2

#guard_msgs (drop info) in
#check (show chartRule from by
  intro x y z he hz
  have sq (u : ℝ) : mix u y ^ 2 = (u+y)^2/2 := by
    rw [mix,mul_pow,div_pow,Real.sq_sqrt (by norm_num)]
    ring
  have strict (u : ℝ) (hu : u^2+y^2+z^2 = 1) : |mix u y| < 1 := by
    have h : 0 < (u-y)^2 + 2*z^2 := by
      by_cases h : z = 0
      · have hy := hz h
        rw [hy,h] at hu ⊢
        nlinarith
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)
    nlinarith only [hu,h,sq u,sq_abs (mix u y)]
  have ha := strict x he
  have hb := strict (-x) (by simpa using he)
  have read (u : ℝ) (h : |u| < 1) : Real.cos (readAngle u) = 1 - 2*u^2 := by
    rw [readAngle,Real.cos_two_mul_eq_one_sub,
      Real.sin_arcsin (abs_lt.mp h).1.le (abs_lt.mp h).2.le]
  refine ⟨ha,hb,?_⟩
  simp only [charge,read _ ha,read _ hb,sq]
  linarith)

-- Each rate is a function of the current state and the two
-- constant couplings. The exterior variables below depend on
-- these rates and the two current phase readings only.
private def waveRule : Prop :=
  ∀ a b x y z, rotor a b x y z →
    (∀ t, (x t)^2 + (y t)^2 + (z t)^2 = 1) → (∀ t, z t = 0 → y t = 0) →
    let θ := fun t => readAngle (mix (x t) (y t))
    let φ := fun t => readAngle (mix (-(x t)) (y t))
    let u := fun t => -Real.pi*a*y t
    let v := fun t => Real.pi*(a*x t + b*z t)
    let p := fun t => rate (mix (x t) (y t)) (mix (u t) (v t))
    let q := fun t => rate (mix (-(x t)) (y t)) (mix (-(u t)) (v t))
    let S := fun (s t : ℝ) => (Real.sin (θ t)+Real.sin (φ t))/2 + s*(p t+q t)/4
    let D := fun (s t : ℝ) => (Real.sin (θ t)-Real.sin (φ t))/2 + s*(p t-q t)/4
    exterior 1 1 1 θ φ (S 1) (S (-1)) (D 1) (D (-1)) ∧
      ∀ t, charge (θ t,φ t) = 2*(z t)^2

section
variable (hc : chartRule)

#guard_msgs (drop info) in
#check (show waveRule from by
  intro a b x y z h he hz θ φ u v p q S D
  have fit (t : ℝ) := hc _ _ _ (he t) (hz t)
  refine ⟨?_,fun t => (fit t).2.2⟩
  intro t
  obtain ⟨hx,hy,_⟩ := h t
  have move (f : ℝ → ℝ) (d : ℝ) (hf : HasDerivAt f d t) (ha : |mix (f t) (y t)| < 1) :
      HasDerivAt (fun r => readAngle (mix (f r) (y r)))
        (rate (mix (f t) (y t)) (mix d (v t))) t := by
    have hu : HasDerivAt (fun r => mix (f r) (y r)) (mix d (v t)) t :=
      (hf.add hy).const_mul (Real.sqrt 2 / 2)
    have ho := Real.hasDerivAt_arcsin (x := mix (f t) (y t))
      (abs_lt.mp ha).1.ne' (abs_lt.mp ha).2.ne
    exact (ho.comp t hu).const_mul 2
  have hθ : HasDerivAt θ (p t) t := move _ _ hx (fit t).1
  have hφ : HasDerivAt φ (q t) t := move _ _ hx.neg (fit t).2.1
  refine ⟨by unfold S; ring,by unfold D; ring,?_,?_⟩
  · convert hθ using 1
    unfold S D
    ring
  · convert hφ using 1
    unfold S D
    ring)
end

/-! ### A half turn takes the positive tail to the negative peak

The initial difference is a²-b². The sum coordinate starts at
zero and the store coordinate starts at 2ab. A half turn takes
the difference to -1 with both other coordinates zero.
-/

private def turnRule : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → a^2+b^2 = 1 →
    ∃ x y z, rotor a b x y z ∧
      (∀ t, (x t)^2 + (y t)^2 + (z t)^2 = 1) ∧ (∀ t, z t = 0 → y t = 0) ∧
      x 0 = a^2-b^2 ∧ y 0 = 0 ∧ z 0 = 2*a*b ∧
      x 1 = -1 ∧ y 1 = 0 ∧ z 1 = 0 ∧
      (∀ t, 0 ≤ z t ∧ z t ≤ 2*a*b) ∧ ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < y t

#guard_msgs (drop info) in
#check (show turnRule from by
  intro a b ha hb he
  let x := fun t => a^2 * Real.cos (Real.pi*t) - b^2
  let y := fun t => a * Real.sin (Real.pi*t)
  let z := fun t => a*b*(1 + Real.cos (Real.pi*t))
  refine ⟨x,y,z,?_,?_,?_,by simp [x],by simp [y],by simp [z]; ring,
    by simp [x]; linarith, by simp [y], by simp [z],?_,?_⟩
  · intro t
    have hd : HasDerivAt (fun s => Real.pi*s) Real.pi t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul Real.pi
    refine ⟨?_,?_,?_⟩
    · convert (hd.cos.const_mul (a^2)).sub_const (b^2) using 1
      unfold y
      ring
    · convert hd.sin.const_mul a using 1
      unfold x z
      linear_combination Real.pi*a*Real.cos (Real.pi*t) * he
    · convert (hd.cos.const_add 1).const_mul (a*b) using 1
      unfold y
      ring
  · intro t
    unfold x y z
    linear_combination (a^2 * Real.cos (Real.pi*t)^2 + b^2 + 1) * he +
      a^2 * Real.sin_sq_add_cos_sq (Real.pi*t)
  · intro t ht
    have hcos := (mul_eq_zero.mp ht).resolve_left (mul_pos ha hb).ne'
    have hsin := Real.sin_sq_add_cos_sq (Real.pi*t)
    unfold y
    rw [show Real.cos (Real.pi*t) = -1 by linarith] at hsin
    rw [show Real.sin (Real.pi*t) = 0 by nlinarith, mul_zero]
  · intro t
    unfold z
    constructor
    · exact mul_nonneg (mul_pos ha hb).le (by linarith [Real.neg_one_le_cos (Real.pi*t)])
    · nlinarith [mul_nonneg (mul_pos ha hb).le (sub_nonneg.mpr (Real.cos_le_one (Real.pi*t)))]
  · intro t h
    exact mul_pos ha (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h.1)
      (by simpa using mul_lt_mul_of_pos_left h.2 Real.pi_pos)))

private def phases (x y : ℝ → ℝ) (t : ℝ) :=
  (readAngle (mix (x t) (y t)),readAngle (mix (-(x t)) (y t)))

private def returnPath (N : ℕ) (a b : ℝ) (x y z : ℝ → ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ a^2+b^2 = 1 ∧ rotor a b x y z ∧
  (∀ t, (x t)^2 + (y t)^2 + (z t)^2 = 1) ∧ (∀ t, z t = 0 → y t = 0) ∧
  phases x y 0 = pairAt true N ∧ phases x y 1 = pairAt false 0 ∧
  2*(z 0)^2 = capacity N ∧ z 1 = 0 ∧ (∀ t, 2*(z t)^2 ≤ capacity N) ∧
  ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < y t

-- Pick the couplings from the detector threshold once, before
-- the turn. The starting charge equals the entire available
-- capacity. No intermediate state needs more. The end state is
-- the opposite peak. The pulse and rotor obey different laws at
-- their join, as the peak power check requires.
section
variable (N : ℕ) (hb : decayBounds N) (ht : turnRule) (hw : waveRule)

#guard_msgs (drop info) in
#check (show
    (∃ a b x y z, returnPath N a b x y z) ∧
    leg (capacity N) false (pairAt true N) (pairAt false 0) from by
  obtain ⟨hl,_,range,hpos,hpeak⟩ := hb
  have hn := (range N (Set.right_mem_Icc.mpr (Nat.cast_nonneg _))).2
  let d := Real.sqrt 2 * Real.sin (pulse N/2)
  have hc : capacity N = 2*(1-d^2) := by
    have h := Real.cos_two_mul_eq_one_sub (pulse N/2)
    rw [show 2*(pulse N/2) = pulse N by ring] at h
    rw [capacity,h]
    unfold d
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
  let a := Real.sqrt ((1+d)/2)
  let b := Real.sqrt ((1-d)/2)
  have ha : 0 < (1+d)/2 := by nlinarith
  have hb : 0 < (1-d)/2 := by nlinarith
  have h₁ : a^2 = (1+d)/2 := Real.sq_sqrt ha.le
  have h₂ : b^2 = (1-d)/2 := Real.sq_sqrt hb.le
  have hnorm : a^2+b^2 = 1 := by linarith
  have hp : 0 < a := Real.sqrt_pos.mpr ha
  have hq : 0 < b := Real.sqrt_pos.mpr hb
  obtain ⟨x,y,z,hr,he,hz,hx,hy,hstart,hx',hy',hend,hrange,hinside⟩ := ht a b hp hq hnorm
  have read (u : ℝ) : readAngle (mix (-u) 0) = -readAngle (mix u 0) := by
    simp [readAngle,mix,Real.arcsin_neg]
  have first : readAngle (mix (x 0) (y 0)) = pulse N := by
    have h : mix d 0 = Real.sin (pulse N/2) := by
      unfold mix d
      linear_combination Real.sin (pulse N/2)/2 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    rw [hx,hy,show a^2-b^2 = d by linarith,h,readAngle,
        Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    ring
  have last : readAngle (mix 1 0) = Real.pi/2 := by
    have h : mix 1 0 = Real.sin (Real.pi/4) := by simp [mix,Real.sin_pi_div_four]
    rw [h,readAngle,Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    ring
  have p : (readAngle (mix (x 0) (y 0)),readAngle (mix (-(x 0)) (y 0))) = pairAt true N := by
    rw [hy] at first ⊢
    rw [read,first]
    rfl
  have q : (readAngle (mix (x 1) (y 1)),readAngle (mix (-(x 1)) (y 1))) = pairAt false 0 := by
    rw [hx',hy',neg_neg,read,last]
    simp [pairAt,signed,hpeak]
  have full : 2*(2*a*b)^2 = capacity N := by rw [hc,mul_pow,mul_pow,h₁,h₂]; ring
  have bound (t : ℝ) : 2*(z t)^2 ≤ capacity N := by
    rw [← full]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hrange t).1 (hrange t).2 2) (by norm_num)
  refine ⟨⟨a,b,x,y,z,hp,hq,hnorm,hr,he,hz,p,q,by rw [hstart,full],hend,bound,hinside⟩,?_⟩
  have h := hw _ _ _ _ _ hr he hz
  refine ⟨_,_,_,_,_,_,h.1,p,q,?_⟩
  intro t _
  rw [h.2]
  exact ⟨⟨by positivity,bound t⟩,by simp⟩)
end

/-! ## Selecting the next law from the current phases

On the exact paths, use the rotor when the store is full or
the angles are no longer opposite. Otherwise use the quiet pulse.
This is a proposed switching rule. It reads no label or external
sign sequence. The rule selects a branch on a prescribed orbit.
It assumes exact comparisons and an instantaneous change of law.

At the tail the store fills. The sum coordinate of the rotor
then stays nonzero until the opposite peak. Negating all three
coordinates gives the return for the other sign, with the same
two couplings. The two paths therefore join in alternation.
-/

private def useRotor (N : ℕ) (p : ℝ × ℝ) : Prop :=
  charge p = capacity N ∨ p.1 + p.2 ≠ 0

private def pulseSwitch (N : ℕ) : Prop :=
  ∀ b t, t ∈ Set.Icc (0:ℝ) N → (useRotor N (pairAt b t) ↔ t = N)

section
variable (N : ℕ) (hb : decayBounds N)

#guard_msgs (drop info) in
#check (show pulseSwitch N from by
  intro b t ht
  obtain ⟨_,hu⟩ := hb.2.2.1 t ht
  have peak : charge (pairAt b t) = 2*Real.cos (pulse t) := by
    cases b <;> simp [charge,pairAt,signed,two_mul]
  have sum : (pairAt b t).1 + (pairAt b t).2 = 0 := by simp [pairAt]
  rw [useRotor,peak,sum,capacity]
  constructor
  · intro h
    by_contra hn
    have hlt : pulse N < pulse t := mul_lt_mul_of_pos_left
      (Real.arctan_lt_arctan_iff.mpr (Real.exp_lt_exp.mpr
        (by linarith [lt_of_le_of_ne ht.2 hn]))) (by norm_num)
    have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi hb.2.2.2.1.le
      (by linarith [Real.pi_pos] : pulse t ≤ Real.pi) hlt
    rcases h with h | h
    · linarith
    · exact h rfl
  · intro h; exact Or.inl (by rw [h]))
end

private def returning (x y : ℝ → ℝ) (s : Bool) (t : ℝ) :=
  if s then phases x y t else phases (-x) (-y) t

private def returnSwitch (N : ℕ) (x y : ℝ → ℝ) : Prop :=
  ∀ s, returning x y s 0 = pairAt s N ∧ returning x y s 1 = pairAt (!s) 0 ∧
    ∀ t ∈ Set.Icc (0:ℝ) 1, useRotor N (returning x y s t) ↔ t < 1

section
variable (N : ℕ) (a b : ℝ) (x y z : ℝ → ℝ) (hb : decayBounds N)
  (h : returnPath N a b x y z) (hc : chartRule)

#guard_msgs (drop info) in
#check (show rotor a b (-x) (-y) (-z) ∧ returnSwitch N x y from by
  obtain ⟨_,_,_,hr,he,hz,h0,h1,_,_,_,hy⟩ := h
  have neg (t : ℝ) : phases (-x) (-y) t = -phases x y t := by
    have odd (u v : ℝ) : mix (-u) (-v) = -mix u v := by unfold mix; ring
    simp only [phases,Pi.neg_apply,odd,readAngle,Real.arcsin_neg]
    ext <;> simp
  have symm (p : ℝ × ℝ) : useRotor N (-p) ↔ useRotor N p := by
    change (charge (-p) = capacity N ∨ -p.1 + -p.2 ≠ 0) ↔ _
    rw [← neg_add]
    simp only [useRotor,charge,Prod.fst_neg,Prod.snd_neg,Real.cos_neg,neg_ne_zero]
  have rule (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : useRotor N (phases x y t) ↔ t < 1 := by
    rcases ht.2.eq_or_lt with rfl | lt
    · have hp := hb.2.2.2.2
      have hl := hb.1
      rw [h1]
      simp [useRotor,charge,pairAt,signed,hp]
      linarith
    refine iff_of_true ?_ lt
    rcases ht.1.eq_or_lt with rfl | pos
    · left
      rw [h0]
      simp [charge,capacity,pairAt,signed,two_mul]
    right
    obtain ⟨hu,hv,_⟩ := hc _ _ _ (he t) (hz t)
    intro eq
    change readAngle (mix (x t) (y t)) + readAngle (mix (-(x t)) (y t)) = 0 at eq
    unfold readAngle at eq
    have hv' : Real.arcsin (mix (x t) (y t)) = -Real.arcsin (mix (-(x t)) (y t)) :=
      by linarith
    have heq := congrArg Real.sin hv'
    rw [Real.sin_neg,Real.sin_arcsin (abs_lt.mp hu).1.le (abs_lt.mp hu).2.le,
      Real.sin_arcsin (abs_lt.mp hv).1.le (abs_lt.mp hv).2.le] at heq
    unfold mix at heq
    nlinarith only [heq,mul_pos (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)) (hy t ⟨pos,lt⟩)]
  constructor
  · intro t
    obtain ⟨hx,hy,hz⟩ := hr t
    refine ⟨?_,?_,?_⟩
    · convert hx.neg using 1; simp
    · convert hy.neg using 1; simp; ring
    · convert hz.neg using 1; simp
  · intro s
    cases s
    · simp only [returning,Bool.false_eq_true,↓reduceIte,neg,symm,h0,h1]
      exact ⟨by simp [pairAt,signed],by simp [pairAt,signed],rule⟩
    · exact ⟨h0,h1,rule⟩)
end

-- Every interior charge occurs on both branches. A rule using only
-- that number cannot tell the receiver which dynamics apply.
section
variable (N : ℕ) (a b : ℝ) (x y z : ℝ → ℝ) (hb : decayBounds N)
  (h : returnPath N a b x y z) (hc : chartRule)
  (hp : pulseSwitch N) (hr : returnSwitch N x y)

#guard_msgs (drop info) in
#check (show ∀ q ∈ Set.Ioo 0 (capacity N),
    ∃ t ∈ Set.Ioo (0:ℝ) N, ∃ u ∈ Set.Ioo (0:ℝ) 1,
      charge (pairAt true t) = q ∧ charge (phases x y u) = q ∧
      ¬useRotor N (pairAt true t) ∧ useRotor N (phases x y u) from by
  intro q hq
  obtain ⟨_,_,_,rot,he,hz,_,_,full,empty,_,_⟩ := h
  let f := fun t => charge (pairAt true t)
  let g := fun t => 2 * (z t)^2
  have cf : Continuous f := by unfold f charge pairAt signed pulse angle; simp; fun_prop
  have cz : Continuous z := continuous_iff_continuousAt.mpr fun t => (rot t).2.2.continuousAt
  have cg : Continuous g := by unfold g; fun_prop
  have f0 : f 0 = 0 := by simp [f,charge,pairAt,signed,hb.2.2.2.2]
  have fn : f N = capacity N := by simp [f,charge,pairAt,signed,capacity,two_mul]
  have g0 : g 0 = capacity N := full
  have g1 : g 1 = 0 := by simp [g,empty]
  obtain ⟨t,ht,et⟩ := intermediate_value_Icc (Nat.cast_nonneg N) cf.continuousOn
    (show q ∈ Set.Icc (f 0) (f N) from ⟨f0.trans_le hq.1.le,hq.2.le.trans_eq fn.symm⟩)
  obtain ⟨u,hu,eu⟩ := intermediate_value_Icc' zero_le_one cg.continuousOn
    (show q ∈ Set.Icc (g 1) (g 0) from ⟨g1.trans_le hq.1.le,hq.2.le.trans_eq g0.symm⟩)
  have st : t < N := ht.2.lt_of_ne (by rintro rfl; exact hq.2.ne (et.symm.trans fn))
  have su : u < 1 := hu.2.lt_of_ne (by rintro rfl; exact hq.1.ne (g1.symm.trans eu))
  exact ⟨t,⟨ht.1.lt_of_ne (by rintro rfl; exact hq.1.ne (f0.symm.trans et)),st⟩,
    u,⟨hu.1.lt_of_ne (by rintro rfl; exact hq.2.ne (eu.symm.trans g0)),su⟩,
    et, (hc _ _ _ (he u) (hz u)).2.2.trans eu,mt (hp true t ht).mp st.ne,
    ((hr true).2.2 u hu).mpr su⟩)
end

/-! ### Reversibility at the samples

Index the samples of a quiet pulse by its sign and a position
from zero through N. On the last sample, take the entire return
to the opposite peak. The exact phase pair determines both indices.
The test for starting a return reads the phases alone. This model
does not assign a common duration to quiet and return steps.
-/

private abbrev Site (N : ℕ) := Bool × Fin (N+1)
private def sampledPair {N : ℕ} (p : Site N) := pairAt p.1 p.2.val

private def alternate (N : ℕ) : ReversibleWhole (Site N) :=
  let flip := fun p : Site N => (if p.2.val = N then !p.1 else p.1,p.2)
  have inv : Function.Involutive flip := by
    rintro ⟨s,j⟩
    by_cases h : j.val = N <;> simp [flip,h]
  ⟨(inv.toPerm).trans (Equiv.prodCongr (Equiv.refl Bool) (Equiv.addRight 1))⟩

open scoped Classical in
private def toggle (N : ℕ) : FiniteCut (Site N) Bool Bool :=
  ⟨fun p => decide (useRotor N (sampledPair p)),fun m o => if o then !m else m⟩

private def follows (N : ℕ) : Prop :=
  let W := (alternate N).toForwardWhole
  (∀ p, (toggle N).obs p = true ↔ p.2.val = N) ∧
  (∀ s (k : ℕ) (hk : k ≤ N), W.T^[k] (s,0) = (s,⟨k,by omega⟩)) ∧
  (∀ s, W.T^[N+1] (s,0) = (!s,0))

section
variable (N : ℕ) (hp : pulseSwitch N)
  (ha : StrictAnti threshold) (ht : ∀ D, 0 < threshold D)

#guard_msgs (drop info) in
#check (show Function.Injective (sampledPair (N := N)) ∧ follows N from by
  constructor
  · rintro ⟨s,i⟩ ⟨b,j⟩ he
    have e := congrArg (fun p => Real.sin p.1) he
    change Real.sin (signed s i.val) = Real.sin (signed b j.val) at e
    have f (i j : Fin (N+1)) (h : Real.sin (pulse i.val) = Real.sin (pulse j.val)) :
        i = j := Fin.ext (ha.injective h)
    have pi : 0 < Real.sin (pulse i.val) := ht _
    have pj : 0 < Real.sin (pulse j.val) := ht _
    cases s <;> cases b <;> simp [signed] at e ⊢ <;> first | exact f _ _ e | linarith
  unfold follows
  intro W
  have along (s : Bool) (k : ℕ) (hk : k ≤ N) :
      W.T^[k] (s,0) = (s,⟨k,by omega⟩) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih (by omega)]
      let j : Fin (N+1) := ⟨k,by omega⟩
      change ((if k = N then !s else s), j+1) = _
      rw [ite_eq_right (by omega)]
      congr 1
      apply Fin.ext
      rw [Fin.val_add_one_of_lt (by change k < N; omega)]
  refine ⟨?_,along,?_⟩
  · rintro ⟨s,i⟩
    have h : (i.val:ℝ) ∈ Set.Icc (0:ℝ) N :=
      ⟨by positivity,by exact_mod_cast (show i.val ≤ N by omega)⟩
    simp [toggle,sampledPair,hp s _ h]
  · intro s
    rw [Function.iterate_succ_apply',along s N le_rfl]
    change ((if N = N then !s else s), Fin.last N + 1) = _
    simp)
end

/-! ### Does the switch register a bit?

A bit tracking the sign toggles on each return. Given the same
switch reading, the update is a permutation of this bit. It tracks
the sign when initialised to it. A different receiver loads at the
peak and clears on silence as before. At the very same switch, the
two peak starts reach that receiver with different records. Its
update then identifies them.
-/

private def erasing (N : ℕ) : FiniteCut (Site N) Reading Bool :=
  ⟨fun p => (peakCut N).obs (p.1,p.2.val),(peakCut N).u⟩

section
variable (N : ℕ) (hf : follows N)
  (hh : ∀ s, recordAtF forward (peakCut N) false N (s,0) = s ∧
    (peakCut N).obs (forward.T^[N] (s,0)) = silent)

#guard_msgs (drop info) in
#check (show
    let W := (alternate N).toForwardWhole
    (∀ m k, (cutCount W (toggle N) m).count k = 0) ∧
    (∀ p k, recordAtF W (toggle N) p.1 k p = (W.T^[k] p).1) ∧
    (∀ s, (toggle N).obs (W.T^[N] (s,0)) = true) from by
  intro W
  obtain ⟨flag,along,_⟩ := hf
  have inv (o : Bool) : Function.Injective (fun m => (toggle N).u m o) := by
    intro m n e
    cases o <;> simpa [toggle] using e
  have advance (p : Site N) : (toggle N).u p.1 ((toggle N).obs p) = (W.T p).1 := by
    change (if (toggle N).obs p then !p.1 else p.1) = if p.2.val = N then !p.1 else p.1
    simp only [flag p]
  refine ⟨fun m => sliceInjective_updateCutTime_eq_zero W (toggle N) inv m,?_,?_⟩
  · intro p k
    induction k with
    | zero => rfl
    | succ k ih =>
      change (toggle N).u (recordAtF W (toggle N) p.1 k p) ((toggle N).obs (W.T^[k] p)) = _
      rw [ih,advance,Function.iterate_succ_apply']
  · intro s
    apply (flag _).mpr
    rw [along s N le_rfl])

-- Any receiver with the peak update and these first N+1 readings
-- has the same two compatible memories at clearing.
private def synced (N : ℕ) {Ω : Type} (W : ForwardWhole Ω)
    (C : FiniteCut Ω Reading Bool) (start : Bool → Ω) : Prop :=
  C.u = (peakCut N).u ∧ ∀ s k, k ≤ N →
    C.obs (W.T^[k] (start s)) = (peakCut N).obs (forward.T^[k] (s,0))

#guard_msgs (drop info) in
#check (show ∀ {Ω : Type} (W : ForwardWhole Ω)
    (C : FiniteCut Ω Reading Bool) (start : Bool → Ω),
    synced N W C start → 0 < (cutCount W C false).elapsed N (N+1) from by
  intro Ω W C start h
  obtain ⟨hu,obs⟩ := h
  have mem (s : Bool) (k : ℕ) (hk : k ≤ N) :
      recordAtF W C false k (start s) = recordAtF forward (peakCut N) false k (s,0) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change C.u (recordAtF W C false k (start s)) (C.obs (W.T^[k] (start s))) = _
      rw [hu]
      exact congrArg₂ (peakCut N).u (ih (by omega)) (obs s k (by omega))
  have same (s : Bool) : C.obs (W.T^[N] (start s)) = silent :=
    (obs s N le_rfl).trans (hh s).2
  have ok (s : Bool) : s ∈ compatibleMem W C false N silent :=
    (mem_compatibleMem W C false N silent s).mpr
      ⟨start s,(mem s N le_rfl).trans (hh s).1,same s⟩
  have eq : C.u true silent = C.u false silent := by rw [hu]; rfl
  exact (tick_iff_collapse W C false N).mpr
    ⟨silent,⟨start true,same true⟩,fun i => (by decide : true ≠ false) (i (ok true) (ok false) eq)⟩)

#guard_msgs (drop info) in
#check (show synced N (alternate N).toForwardWhole (erasing N) (fun s => (s,0)) from by
  obtain ⟨_,along,_⟩ := hf
  refine ⟨rfl,?_⟩
  intro s k hk
  have move : forward.T^[k] (s,0) = (s,k) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ih (by omega)]; rfl
  exact (congrArg (erasing N).obs (along s k hk)).trans
    (congrArg (peakCut N).obs move.symm))
end

/-! ## What can a detector with bounded error recover?

The continuous switching test has no uniform tolerance. Even on
the positive pulse alone, a point strictly before the tail can
give the same perturbed phase pair as the tail. This obstruction
concerns exact switching at the prescribed point.
-/

section
variable (N : ℕ) (hN : 0 < N) (hp : pulseSwitch N)

#guard_msgs (drop info) in
#check (show ∀ ε : ℝ, 0 < ε → ¬ ∃ classify : ℝ × ℝ → Bool,
    ∀ t ∈ Set.Icc (0:ℝ) N, ∀ q, dist q (pairAt true t) ≤ ε →
      (classify q = true ↔ useRotor N (pairAt true t)) from by
  rintro ε he ⟨classify,h⟩
  have hc : Continuous (pairAt true) := by
    unfold pairAt signed pulse angle
    simp
    fun_prop
  obtain ⟨δ,hd,close⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := (N:ℝ))) ε he
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  obtain ⟨t,ht,lt⟩ := exists_between (max_lt hn (sub_lt_self _ hd))
  have before : t ∈ Set.Icc (0:ℝ) N := ⟨(lt_of_le_of_lt (le_max_left _ _) ht).le,lt.le⟩
  have near : dist t (N:ℝ) < δ := by
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [lt_of_le_of_lt (le_max_right _ _) ht]
  have atTail := Set.right_mem_Icc.mpr hn.le
  have hit := (h N atTail _ (by simpa using he.le : dist (pairAt true N) (pairAt true N) ≤ ε)).mpr
    ((hp true N atTail).mpr rfl)
  exact lt.ne ((hp true t before).mp
    ((h t before _ ((dist_comm _ _).trans_le (close near).le)).mp hit)))
end

/-! ### Two sharp error bounds at the samples

Let N = n+1. The input is one signed sine reading r with arbitrary
additive error of magnitude at most ε at each sample. A sign
decoder must distinguish the two weakest samples. A switch decoder
must distinguish the last sample from its neighbour of the same
sign. The midpoint between their magnitudes is the optimal cutoff.
The bounds are strict since an error at the endpoint admits a tie.
-/

private def signal {N : ℕ} (p : Site N) := Real.sin (sampledPair p).1
private def margin (n : ℕ) := (threshold n - threshold (n+1))/2
private def midpoint (n : ℕ) := (threshold n + threshold (n+1))/2
private def flagAt (n : ℕ) (r : ℝ) : Bool := decide (|r| ≤ midpoint n)

-- At this spacing the switch margin always exceeds the smallest
-- sign amplitude. The factor three is enough for strict separation.
#guard_msgs (drop info) in
#check (show (∀ n, threshold n = 1 / Real.cosh (2*n)) ∧
    ∀ n, threshold (n+1) < margin n from by
  have form (n : ℕ) : threshold n = 1 / Real.cosh (2*n) := by
    rw [threshold,pulse,angle,Real.sin_two_mul,Real.sin_arctan,Real.cos_arctan,
      Real.cosh_eq,neg_mul,Real.exp_neg]
    have h := Real.sq_sqrt (show 0 ≤ 1 + (Real.exp (2*n))⁻¹ ^ 2 by positivity)
    rw [mul_assoc,div_mul_div_comm,← sq,h]
    field_simp
  have grow : 3 < Real.cosh 2 := by
    have low : 6 < Real.exp 2 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/5+1) (Real.add_one_le_exp (1/5)) 10
      rw [← Real.exp_nat_mul,show (↑(10:ℕ):ℝ)*(1/5) = 2 by norm_num] at h
      exact lt_of_lt_of_le (by norm_num) h
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-2)]
  refine ⟨form,?_⟩
  intro n
  have large : 3 * Real.cosh (2*n) < Real.cosh (2*↑(n+1 : ℕ)) := by
    rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,Real.cosh_add]
    have pos := mul_nonneg (Real.sinh_nonneg_iff.mpr (by positivity : 0 ≤ 2*(n:ℝ)))
      (Real.sinh_nonneg_iff.mpr (by norm_num : (0:ℝ) ≤ 2))
    nlinarith only [pos,mul_lt_mul_of_pos_left grow (Real.cosh_pos (2*n))]
  have sep : 3 * threshold (n+1) < threshold n := by
    rw [form,form,← mul_div_assoc,div_lt_div_iff₀ (Real.cosh_pos _) (Real.cosh_pos _)]
    simpa using large
  unfold margin
  linarith)

private def recovers {N : ℕ} (ε : ℝ) (target : Site N → Bool) (decode : ℝ → Bool) : Prop :=
  ∀ p r, |r - signal p| ≤ ε → decode r = target p

private def instant (n : ℕ) (ε : ℝ) : Prop :=
  ∃ decode, recovers ε (fun p : Site (n+1) => p.1) decode

section
variable (n : ℕ) (ha : StrictAnti threshold) (ht : ∀ j, 0 < threshold j)
  (hf : follows (n+1))

#guard_msgs (drop info) in
#check (show ∀ ε, instant n ε ↔ ε < threshold (n+1) from by
  intro ε
  constructor
  · rintro ⟨decode,h⟩
    by_contra! hle
    have same (b : Bool) : decode 0 = b := by
      apply h (b,Fin.last (n+1))
      rw [zero_sub,abs_neg]
      cases b <;> simp only [signal,sampledPair,pairAt,signed,Bool.false_eq_true,
        ↓reduceIte,Real.sin_neg,abs_neg] <;> exact (abs_of_pos (ht (n+1))).trans_le hle
    exact (by decide : true ≠ false) ((same true).symm.trans (same false))
  · intro he
    refine ⟨fun r => decide (0 < r),?_⟩
    rintro ⟨b,i⟩ r hr
    have hi : ε < Real.sin (pulse i.val) := he.trans_le (ha.antitone (by omega))
    cases b <;> simp [signal,sampledPair,pairAt,signed,abs_le] at hr ⊢ <;> linarith)

-- The construction returns exactly the original observation
-- of the toggle receiver, including at the first possible N = 1.
#guard_msgs (drop info) in
#check (show ∀ ε,
    (ε < margin n → recovers ε (toggle (n+1)).obs (flagAt n)) ∧
    ((∃ decode, recovers ε (toggle (n+1)).obs decode) ↔ ε < margin n) from by
  intro ε
  have flag := hf.1
  have good (he : ε < margin n) : recovers ε (toggle (n+1)).obs (flagAt n) := by
    intro p r hr
    have hb : |signal p| = threshold p.2.val := by
      rcases p with ⟨b,i⟩
      cases b <;> simp only [signal,sampledPair,pairAt,signed,Bool.false_eq_true,
        ↓reduceIte,Real.sin_neg,abs_neg] <;> exact abs_of_pos (ht i.val)
    have err := abs_sub_abs_le_abs_sub r (signal p)
    have err' := abs_sub_abs_le_abs_sub (signal p) r
    rw [abs_sub_comm (signal p) r] at err'
    rw [hb] at err err'
    apply Bool.eq_iff_iff.mpr
    rw [flagAt,decide_eq_true_eq,flag]
    unfold margin at he
    unfold midpoint
    constructor
    · intro h
      by_contra hne
      have le : threshold n ≤ threshold p.2.val := ha.antitone (by omega)
      linarith
    · intro h
      rw [h] at err
      linarith
  refine ⟨good,?_,fun he => ⟨_,good he⟩⟩
  rintro ⟨decode,h⟩
  by_contra! large
  let before : Site (n+1) := (true,⟨n,by omega⟩)
  let tail : Site (n+1) := (true,Fin.last (n+1))
  have tie (p : Site (n+1)) (hval : signal p = threshold n ∨ signal p = threshold (n+1)) :
      decode (midpoint n) = (toggle (n+1)).obs p := by
    apply h
    unfold midpoint
    unfold margin at large
    have ht := ha (Nat.lt_succ_self n)
    rcases hval with h | h <;> rw [h,abs_le] <;> constructor <;> linarith
  have h₁ := tie before (Or.inl rfl)
  have h₂ := tie tail (Or.inr rfl)
  have bad := (flag before).mp (h₁.symm.trans (h₂.trans ((flag tail).mpr rfl)))
  exact (Nat.ne_of_lt (Nat.lt_succ_self n)) bad)
end

/-! ### What one preserved bit buys

Start with the correct sign at an arbitrary point on the sampled
orbit. The bit is the only memory and is itself the reported sign.
Use the same update at every sample. Errors may change adversarially.
For each fixed reading the proposed update permutes the bit.

Even allowing arbitrary updates of that bit, one step from a
positive sign forces the switch decision. Giving the receiver a
position counter or a known starting index would change this test.
-/

private def runBit (update : Bool → ℝ → Bool) (start : Bool) (r : ℕ → ℝ) : ℕ → Bool
  | 0 => start
  | k+1 => update (runBit update start r k) (r k)

private def throughNoise (n : ℕ) (ε : ℝ) (update : Bool → ℝ → Bool) : Prop :=
  let W := (alternate (n+1)).toForwardWhole
  ∀ p : Site (n+1), ∀ r k, (∀ i < k, |r i - signal (W.T^[i] p)| ≤ ε) →
    runBit update p.1 r k = (W.T^[k] p).1

private def flipIfTail (n : ℕ) (m : Bool) (r : ℝ) :=
  if flagAt n r then !m else m

section
variable (n : ℕ) (hf : follows (n+1))
  (hg : ∀ ε, ε < margin n → recovers ε (toggle (n+1)).obs (flagAt n))
  (ha : StrictAnti threshold)

#guard_msgs (drop info) in
#check (show
    (∀ r, Function.Injective (fun m => flipIfTail n m r)) ∧
    ∀ ε, (ε < margin n → throughNoise n ε (flipIfTail n)) ∧
         ((∃ update, throughNoise n ε update) ↔ ε < margin n) from by
  constructor
  · intro r m m' eq
    cases h : flagAt n r <;> simpa [flipIfTail,h] using eq
  intro ε
  let W := (alternate (n+1)).toForwardWhole
  have good (he : ε < margin n) : throughNoise n ε (flipIfTail n) := by
    unfold throughNoise
    intro W p r k h
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [runBit,ih (fun i hi => h i (by omega))]
      have step (s : Site (n+1)) (v : ℝ) (hv : |v - signal s| ≤ ε) :
          flipIfTail n s.1 v = (W.T s).1 := by
        change (if flagAt n v then !s.1 else s.1) = if s.2.val = n+1 then !s.1 else s.1
        simp only [hg ε he s v hv,hf.1 s]
      rw [step _ _ (h k (Nat.lt_succ_self _)),Function.iterate_succ_apply']
  refine ⟨good,?_,fun he => ⟨_,good he⟩⟩
  rintro ⟨update,h⟩
  by_contra! large
  let v := midpoint n
  have step (j : Fin (n+1+1)) (hj : j.val = n ∨ j.val = n+1) :
      update true v = (W.T (true,j)).1 := by
    apply h (true,j) (fun _ => v) 1
    intro i hi
    have hi0 : i = 0 := by omega
    subst i
    change |midpoint n - threshold j.val| ≤ ε
    have hlt := ha (Nat.lt_succ_self n)
    unfold midpoint
    unfold margin at large
    rcases hj with hj | hj <;> rw [hj,abs_le] <;> constructor <;> linarith
  have early : update true v = true := by
    rw [step ⟨n,by omega⟩ (Or.inl rfl)]
    change (if n = n+1 then !true else true) = true
    simp
  have late : update true v = false := by
    rw [step (Fin.last (n+1)) (Or.inr rfl)]
    change (if n+1 = n+1 then !true else true) = false
    simp
  exact (by decide : true ≠ false) (early.symm.trans late))
end

-- The gain in tolerated delay is at most one sample at fixed
-- error. Every delay has a nonempty interval of errors attaining
-- that gain. Below, n denotes the penultimate sample index.
section
variable (ha : StrictAnti threshold) (ht : ∀ j, 0 < threshold j)
  (hgap : ∀ n, threshold (n+1) < margin n)
  (hi : ∀ n ε, instant n ε ↔ ε < threshold (n+1))
  (hu : ∀ n ε, (∃ update, throughNoise n ε update) ↔ ε < margin n)

#guard_msgs (drop info) in
#check (show ∀ n, (∃ ε : ℝ, 0 < ε ∧ threshold (n+1) ≤ ε ∧ ε < margin n) ∧
    ∀ ε, ((¬instant n ε ∧ ∃ update, throughNoise n ε update) ↔
      threshold (n+1) ≤ ε ∧ ε < margin n) ∧
      ((∃ update, throughNoise n ε update) → ∀ m < n, instant m ε) ∧
      (¬instant n ε → ∀ m > n, ¬∃ update, throughNoise m ε update) from by
  intro n
  refine ⟨⟨threshold (n+1),ht _,le_rfl,hgap n⟩,?_⟩
  intro ε
  simp only [hi,hu,not_lt]
  refine ⟨trivial,?_,?_⟩
  · intro he m hm
    have h := ha.antitone (show m+1 ≤ n by omega)
    unfold margin at he
    linarith [ht (n+1),ht n]
  · intro he m hm
    have h := ha.antitone (show n+1 ≤ m by omega)
    unfold margin
    linarith [ht (m+1),ht m])
end

/-! ## Changing the couplings while keeping the same tail

Write the starting rotor state as (d,0,h), with d and h positive
and d²+h² = 1. The target is (-1,0,0). The quantity a z - b x
is constant. Thus a h = b (1+d) is necessary at every speed.
Changing both couplings in the same proportion changes the rate.
Changing their ratio can prevent an exact return at every label.
-/

private def mismatch (a b d h : ℝ) := a*h - b*(1+d)

#guard_msgs (drop info) in
#check (show ∀ a b x y z, rotor a b x y z →
    (∀ t, a*z t - b*x t = a*z 0 - b*x 0) ∧
    (∀ t, x t = -1 → z t = 0 → mismatch a b (x 0) (z 0) = 0) ∧
    ∀ c : ℝ, rotor (c*a) (c*b) (fun t => x (c*t)) (fun t => y (c*t)) (fun t => z (c*t)) from by
  intro a b x y z hr
  have hd (s : ℝ) : HasDerivAt (fun t => a*z t - b*x t) 0 s := by
    obtain ⟨hx,_,hz⟩ := hr s
    convert (hz.const_mul a).sub (hx.const_mul b) using 1
    ring
  have same := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv)
  refine ⟨fun t => same t 0,?_,?_⟩
  · intro t hx hz
    have e := same t 0
    rw [hx,hz] at e
    unfold mismatch
    linarith
  · intro c t
    obtain ⟨hx,hy,hz⟩ := hr (c*t)
    have h : HasDerivAt (fun r => c*r) c t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul c
    refine ⟨?_,?_,?_⟩
    · convert hx.comp t h using 1 <;> first | rfl | ring
    · convert hy.comp t h using 1 <;> first | rfl | ring
    · convert hz.comp t h using 1 <;> first | rfl | ring)

-- Normalise the speed so the half turn ends at label one.
-- The two endpoint identities record the miss in the difference
-- and store coordinates without dividing by the mismatch.
private def turnFrom (a b d h : ℝ) : Prop :=
  ∃ x y z, rotor a b x y z ∧
    x 0 = d ∧ y 0 = 0 ∧ z 0 = h ∧ y 1 = 0 ∧
    (∀ t, (x t)^2 + (y t)^2 + (z t)^2 = 1) ∧
    (∀ t, x 1 ≤ x t ∧ z 1 ≤ z t ∧ z t ≤ h) ∧
    (∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < y t) ∧
    (1+d)*(1+x 1) = (mismatch a b d h)^2 ∧
    (1+d)*z 1 = mismatch a b d h * (a*(1+d) + b*h) ∧
    x 1+d = 2*b*(b*d-a*h)

section
variable (a b d h : ℝ) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hh : 0 < h)
  (hab : a^2+b^2 = 1) (hdh : d^2+h^2 = 1)
  (hiso : ∀ a b x y z u v w, rotor a b x y z → rotor a b u v w →
    ∀ t, (x t-u t)^2 + (y t-v t)^2 + (z t-w t)^2 =
         (x 0-u 0)^2 + (y 0-v 0)^2 + (z 0-w 0)^2)

#guard_msgs (drop info) in
#check (show turnFrom a b d h from by
  let p := a*d + b*h
  have hp : 0 < p := by unfold p; positivity
  let x := fun t => d - a*p*(1 - Real.cos (Real.pi*t))
  let y := fun t => p*Real.sin (Real.pi*t)
  let z := fun t => h - b*p*(1 - Real.cos (Real.pi*t))
  have hr : rotor a b x y z := by
    intro t
    have dt : HasDerivAt (fun r => Real.pi*r) Real.pi t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul Real.pi
    refine ⟨?_,?_,?_⟩
    · convert ((dt.cos.const_sub 1).const_mul (a*p)).const_sub d using 1
      unfold y
      ring
    · convert dt.sin.const_mul p using 1
      unfold x z p
      linear_combination -Real.pi*(a*d+b*h)*(1-Real.cos (Real.pi*t))*hab
    · convert ((dt.cos.const_sub 1).const_mul (b*p)).const_sub h using 1
      unfold y
      ring
  have zero : rotor a b 0 0 0 := by
    intro t
    simp
  have last : x 1 = d - 2*a*p ∧ z 1 = h - 2*b*p := by
    simp [x,z]; constructor <;> ring
  refine ⟨x,y,z,hr,by simp [x],by simp [y],by simp [z],by simp [y],?_,?_,?_,?_,?_,?_⟩
  · intro t
    simpa [x,y,z,hdh] using hiso _ _ _ _ _ _ _ _ hr zero t
  · intro t
    have low := Real.neg_one_le_cos (Real.pi*t)
    have high := Real.cos_le_one (Real.pi*t)
    rw [last.1,last.2]
    unfold x z
    constructor
    · nlinarith only [mul_nonneg (mul_pos ha hp).le (sub_nonneg.mpr low)]
    constructor
    · nlinarith only [mul_nonneg (mul_pos hb hp).le (sub_nonneg.mpr low)]
    · exact sub_le_self _ (mul_nonneg (mul_pos hb hp).le (sub_nonneg.mpr high))
  · intro t ht
    exact mul_pos hp (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1)
      (by simpa using mul_lt_mul_of_pos_left ht.2 Real.pi_pos))
  · rw [last.1]
    unfold mismatch p
    linear_combination -(1+d)^2*hab - a^2*hdh
  · rw [last.2]
    unfold mismatch p
    linear_combination -(1+d)*h*hab - a*b*hdh
  · rw [last.1]
    unfold p
    linear_combination -2*d*hab)
end

-- At the nearest approach, the squared distance to (-1,0,0)
-- is 2 times the squared mismatch divided by 1+d. This vanishes
-- precisely for the calibrated ratio.
section
variable (a b d h : ℝ) (hd : 0 < d) (turn : turnFrom a b d h)

#guard_msgs (drop info) in
#check (show ∃ x y z, rotor a b x y z ∧ x 0 = d ∧ y 0 = 0 ∧ z 0 = h ∧
    (let distSq := fun t => (x t+1)^2+(y t)^2+(z t)^2
     (∀ t, distSq 1 ≤ distSq t) ∧ (1+d)*distSq 1 = 2*(mismatch a b d h)^2) ∧
    ((∃ t, x t = -1 ∧ y t = 0 ∧ z t = 0) ↔ mismatch a b d h = 0) from by
  obtain ⟨x,y,z,hr,hx,hy,hz,hend,unit,bounds,_,ex,ez,_⟩ := turn
  let D := fun t => (x t+1)^2+(y t)^2+(z t)^2
  have formula (t : ℝ) : D t = 2*(1+x t) := by
    unfold D
    linarith only [unit t]
  have low (t : ℝ) : D 1 ≤ D t := by
    rw [formula,formula]
    linarith only [(bounds t).1]
  have error : (1+d)*D 1 = 2*(mismatch a b d h)^2 := by rw [formula]; linarith only [ex]
  refine ⟨x,y,z,hr,hx,hy,hz,⟨low,error⟩,?_⟩
  constructor
  · rintro ⟨t,h₁,h₂,h₃⟩
    have le := low t
    have zero : D t = 0 := by simp [D,h₁,h₂,h₃]
    nlinarith only [error, mul_le_mul_of_nonneg_left (le.trans_eq zero)
      (by positivity : 0 ≤ 1+d),sq_nonneg (mismatch a b d h)]
  · intro hm
    rw [hm] at ex ez
    exact ⟨1,by nlinarith, hend,by nlinarith⟩)
end

/-! ### A reversed sign with energy still in the store

Increase a relative to b so that a h > b (1+d). The store
coordinate stays strictly positive throughout the return. The
half turn ends on the opposite quiet pulse at a label r strictly
between its peak and its tail. This still satisfies the two-port
equations and the same capacity bound. Continuing that quiet pulse
from r to N never empties the store.
-/

private def differenceAt (s : ℝ) := Real.sqrt 2 * Real.sin (pulse s/2)
private def storeAt (N : ℕ) := Real.sqrt (Real.cos (pulse N))

private def tailData (N : ℕ) (d h : ℝ) : Prop :=
  d = differenceAt N ∧ 0 < d ∧ 0 < h ∧ d^2+h^2 = 1 ∧ 2*h^2 = capacity N

section
variable (N : ℕ) (hb : decayBounds N)

#guard_msgs (drop info) in
#check (show tailData N (differenceAt N) (storeAt N) from by
  obtain ⟨hl,_,range,hp,_⟩ := hb
  have hn := (range N (Set.right_mem_Icc.mpr (Nat.cast_nonneg _))).2
  unfold capacity at hl
  have pos : 0 < Real.cos (pulse N) := by linarith
  refine ⟨rfl,mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by linarith [Real.pi_pos])),Real.sqrt_pos.mpr pos,?_,?_⟩
  · have eq := Real.cos_two_mul_eq_one_sub (pulse N/2)
    rw [show 2*(pulse N/2) = pulse N by ring] at eq
    rw [differenceAt,storeAt,Real.sq_sqrt pos.le,mul_pow,Real.sq_sqrt (by norm_num)]
    linarith
  · rw [storeAt,capacity,Real.sq_sqrt pos.le])
end

private def partialReturn (N : ℕ) (d h a b : ℝ) : Prop :=
  ∃ (r k : ℝ), r ∈ Set.Ioo (0:ℝ) N ∧ 0 < k ∧ k < h ∧
    leg (capacity N) false (pairAt true N) (pairAt false r) ∧
    charge (pairAt false r) = 2*k^2 ∧ charge (pairAt false N) = 2*h^2 ∧
    (∀ s ∈ Set.Icc r (N:ℝ), 0 < charge (pairAt false s) ∧ charge (pairAt false s) ≤ capacity N) ∧
    ∃ x y z, rotor a b x y z ∧ x 0 = d ∧ y 0 = 0 ∧ z 0 = h ∧
      x 1 = -differenceAt r ∧ y 1 = 0 ∧ z 1 = k ∧
      (∀ t, k ≤ z t ∧ z t ≤ h) ∧ (∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < y t)

section
variable (N : ℕ) (a b d h : ℝ) (ha : 0 < a) (hb : 0 < b)
  (ht : tailData N d h) (hd : decayBounds N)
  (turn : turnFrom a b d h) (hw : waveRule)

#guard_msgs (drop info) in
#check (show 0 < mismatch a b d h → partialReturn N d h a b from by
  intro hm
  obtain ⟨de,dp,hp,_,cap⟩ := ht
  obtain ⟨_,_,range,pos,peak⟩ := hd
  obtain ⟨x,y,z,hr,hx,hy,hz,hend,unit,bounds,inside,ex,ez,shift⟩ := turn
  have kz : 0 < z 1 := pos_of_mul_pos_right (ez.symm ▸
    (mul_pos hm (by positivity : 0 < a*(1+d)+b*h)) : 0 < (1+d)*z 1) (by positivity)
  have lower : -1 < x 1 := by
    have := pos_of_mul_pos_right (ex.symm ▸ sq_pos_of_pos hm : 0 < (1+d)*(1+x 1))
      (by positivity : 0 ≤ 1+d)
    linarith
  have upper : x 1 < -d := by
    have hneg : b*d-a*h < 0 := by unfold mismatch at hm; linarith
    linarith only [shift,mul_neg_of_pos_of_neg (by positivity : 0 < 2*b) hneg]
  have lt : z 1 < h := by
    have le := (bounds 1).2.2
    have diff : z 1 ≠ h := by
      intro e
      have hh := unit 1
      have init := unit 0
      rw [hx,hy,hz] at init
      rw [e,hend] at hh
      nlinarith only [hh,init,mul_pos (by linarith : 0 < -x 1-d) (by linarith : 0 < -x 1+d)]
    exact le.lt_of_ne diff
  have origin : differenceAt 0 = 1 := by
    rw [differenceAt,peak,show Real.pi/2/2 = Real.pi/4 by ring,Real.sin_pi_div_four]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have cont : Continuous differenceAt := by unfold differenceAt pulse angle; fun_prop
  obtain ⟨r,rr,er⟩ := intermediate_value_Icc' (Nat.cast_nonneg N) cont.continuousOn
    (show -x 1 ∈ Set.Icc (differenceAt N) (differenceAt 0) by rw [← de,origin]; constructor <;> linarith)
  have rp : 0 < r := rr.1.lt_of_ne (by rintro rfl; linarith)
  have rn : r < N := rr.2.lt_of_ne (by intro e; rw [e] at er; linarith)
  have read (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) N) : readAngle (mix (differenceAt s) 0) = pulse s := by
    obtain ⟨lo,up⟩ := range s hs
    have idx : mix (differenceAt s) 0 = Real.sin (pulse s/2) := by
      unfold mix differenceAt
      linear_combination Real.sin (pulse s/2)/2 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    rw [idx,readAngle,Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    ring
  have odd (u : ℝ) : readAngle (mix (-u) 0) = -readAngle (mix u 0) := by
    simp [readAngle,mix,Real.arcsin_neg]
  have start : phases x y 0 = pairAt true N := by
    rw [phases,hx,hy,de,odd,read _ (Set.right_mem_Icc.mpr (Nat.cast_nonneg N))]
    rfl
  have finish : phases x y 1 = pairAt false r := by
    rw [phases,hend,← er,show x 1 = -differenceAt r by linarith,odd,read r rr]
    simp [pairAt,signed]
  have waves := hw a b x y z hr unit (fun t hz' =>
    ((kz.trans_le (bounds t).2.1).ne' hz').elim)
  refine ⟨r,z 1,⟨rp,rn⟩,kz,lt,?_,?_,?_,?_,x,y,z,hr,hx,hy,hz,by linarith,hend,rfl,
    fun t => (bounds t).2,inside⟩
  · refine ⟨_,_,_,_,_,_,waves.1,start,finish,?_⟩
    intro t _
    rw [waves.2,← cap]
    exact ⟨⟨by positivity,mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (kz.le.trans (bounds t).2.1) (bounds t).2.2 2) (by norm_num)⟩,by simp⟩
  · rw [← finish]
    exact waves.2 1
  · rw [cap]
    simp [charge,pairAt,signed,capacity,two_mul]
  · intro s hs
    have sp := rp.trans_le hs.1
    obtain ⟨lo,_⟩ := range s ⟨sp.le,hs.2⟩
    have less : pulse s < Real.pi/2 := by
      rw [← peak]
      exact mul_lt_mul_of_pos_left (Real.arctan_lt_arctan_iff.mpr
        (Real.exp_lt_exp.mpr (by linarith))) (by norm_num)
    have cp := Real.cos_pos_of_mem_Ioo
      (show pulse s ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [Real.pi_pos],less⟩)
    have le := Real.cos_le_cos_of_nonneg_of_le_pi pos.le (by linarith [Real.pi_pos] : pulse s ≤ Real.pi) lo
    simp only [charge,pairAt,signed,Bool.false_eq_true,↓reduceIte,Real.cos_neg,neg_neg,capacity]
    constructor <;> linarith)
end

-- Such perturbations exist arbitrarily close to calibration.
-- Add ε to the numerator of the calibrated ratio (1+d)/h,
-- then normalise the speed.
#guard_msgs (drop info) in
#check (show ∀ d h : ℝ, 0 < d → 0 < h → ∀ ε : ℝ, 0 < ε →
    ∃ a b, 0 < a ∧ 0 < b ∧ a^2+b^2 = 1 ∧ a/b = (1+d+ε)/h ∧
      0 < mismatch a b d h ∧ mismatch a b d h < ε from by
  intro d h hd hh ε he
  let L := Real.sqrt ((1+d+ε)^2 + h^2)
  have sq : L^2 = (1+d+ε)^2 + h^2 := Real.sq_sqrt (by positivity)
  have pos : 0 < L := by unfold L; positivity
  have large : h < L := by nlinarith [sq_pos_of_pos (by positivity : 0 < 1+d+ε)]
  let a := (1+d+ε)/L
  let b := h/L
  have eq : mismatch a b d h = ε*h/L := by unfold mismatch a b; ring
  refine ⟨a,b,div_pos (by positivity) pos,div_pos hh pos,?_,?_,?_,?_⟩
  · unfold a b
    rw [div_pow,div_pow,← add_div,← sq,div_self (by positivity)]
  · unfold a b
    field_simp
  · rw [eq]; positivity
  · rw [eq,div_lt_iff₀ pos]
    exact mul_lt_mul_of_pos_left large he)

/-! ### Keeping the stored energy while changing direction

The mirror return starts with the store coordinate -h. The
positive return above leaves it at k > 0. Require continuity of
the internal store coordinates across the intervening quiet pulse.

One real coordinate cannot change sign along this pulse. Two
coordinates in the same store suffice. Rotate the direction by
half a turn as a function of charge, without changing the charge
or adding another wave channel. The next section tests a local
equation for driving that rotation at positive charge.
-/

private def storePassage (r t k h : ℝ) (E : ℝ → ℝ) : Prop :=
  (¬∃ z : ℝ → ℝ, ContinuousOn z (Set.Icc r t) ∧ z r = k ∧ z t = -h ∧
    ∀ s ∈ Set.Icc r t, 2*(z s)^2 = E s) ∧
  ∃ X Y : ℝ → ℝ, Continuous X ∧ Continuous Y ∧ Continuous (X ∘ E) ∧ Continuous (Y ∘ E) ∧
    (X (E r),Y (E r)) = (k,0) ∧ (X (E t),Y (E t)) = (-h,0) ∧
    ∀ s ∈ Set.Icc r t, 2*((X (E s))^2 + (Y (E s))^2) = E s

#guard_msgs (drop info) in
#check (show ∀ r t k h : ℝ, r < t → 0 < k → k < h → ∀ E : ℝ → ℝ,
    Continuous E → E r = 2*k^2 → E t = 2*h^2 → (∀ s ∈ Set.Icc r t, 0 < E s) →
    storePassage r t k h E from by
  intro r t k h hrt hk hkh E ce er et pos
  have hh := hk.trans hkh
  constructor
  · rintro ⟨z,hz,hk',hh',law⟩
    obtain ⟨s,hs,eq⟩ := intermediate_value_Icc' hrt.le hz
      (show (0:ℝ) ∈ Set.Icc (z t) (z r) by rw [hk',hh']; exact ⟨by linarith,hk.le⟩)
    have h := law s hs
    rw [eq] at h
    linarith [pos s hs]
  let α := fun q => Real.pi*((q-2*k^2)/(2*h^2-2*k^2))
  have gap : 2*h^2-2*k^2 ≠ 0 := by nlinarith
  have start : α (E r) = 0 := by simp [α,er]
  have finish : α (E t) = Real.pi := by simp [α,et,gap]
  let radius := fun q : ℝ => Real.sqrt (q/2)
  have atK : radius (E r) = k := by
    unfold radius
    rw [er,show 2*k^2/2 = k^2 by ring,Real.sqrt_sq hk.le]
  have atH : radius (E t) = h := by
    unfold radius
    rw [et,show 2*h^2/2 = h^2 by ring,Real.sqrt_sq hh.le]
  have ca : Continuous α := by unfold α; fun_prop
  have cr : Continuous radius := by unfold radius; fun_prop
  have cx := cr.mul (Real.continuous_cos.comp ca)
  have cy := cr.mul (Real.continuous_sin.comp ca)
  refine ⟨_,_,cx,cy,cx.comp ce,cy.comp ce,?_,?_,?_⟩
  · simp [Function.comp_def,start,atK]
  · simp [Function.comp_def,finish,atH]
  intro s hs
  have hr : radius (E s)^2 = E s/2 := Real.sq_sqrt (by linarith [pos s hs])
  simp only [Pi.mul_apply,Function.comp_apply]
  rw [mul_pow,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,hr]
  ring)

-- Apply the continuity test to the actual charge between the
-- shortened return and the next tail of the negative pulse.
section
variable (N : ℕ) (d h a b : ℝ) (hr : partialReturn N d h a b)
  (hs : ∀ r t k h : ℝ, r < t → 0 < k → k < h → ∀ E : ℝ → ℝ,
    Continuous E → E r = 2*k^2 → E t = 2*h^2 → (∀ s ∈ Set.Icc r t, 0 < E s) →
    storePassage r t k h E)

#guard_msgs (drop info) in
#check (show ∃ r k, r ∈ Set.Ioo (0:ℝ) N ∧
    leg (capacity N) false (pairAt true N) (pairAt false r) ∧
    storePassage r N k h (fun t => charge (pairAt false t)) ∧
    ∃ x y z, rotor a b x y z ∧ x 0 = d ∧ y 0 = 0 ∧ z 0 = h ∧
      x 1 = -differenceAt r ∧ y 1 = 0 ∧ z 1 = k from by
  obtain ⟨r,k,rr,hk,hkh,path,er,en,range,x,y,z,rot,hx,hy,hz,hx',hy',hz',_⟩ := hr
  have ce : Continuous (fun t => charge (pairAt false t)) := by
    unfold charge pairAt signed pulse angle
    simp
    fun_prop
  exact ⟨r,k,rr,path,hs r N k h rr.2 hk hkh _ ce er en (fun s ht => (range s ht).1),
    x,y,z,rot,hx,hy,hz,hx',hy',hz'⟩)
end

/-! ### What does the measured power fix?

At positive charge q = 2(x² + y²), the power fixes the radial
velocity. Every angular velocity is compatible with that reading.
The quiet pulse supplies power 4 - q². We can therefore drive the
store from its present coordinates, with no external label.

Test an extra assumption. Let the angle advanced per unit charge
be constant. The required change of direction then constrains
that constant. The quiet power by itself cannot select it.
-/

private def velocity (q P ω x y : ℝ) : ℝ × ℝ :=
  (P/(2*q)*x - ω*y, P/(2*q)*y + ω*x)

#guard_msgs (drop info) in
#check (show ∀ q P x y u v : ℝ, 0 < q → q = 2*(x^2+y^2) →
    (4*(x*u+y*v) = P ↔ ∃! ω, (u,v) = velocity q P ω x y) from by
  intro q P x y u v hq norm
  constructor
  · intro power
    refine ⟨2*(x*v-y*u)/q,?_,?_⟩
    · rw [← power]
      apply Prod.ext <;> simp only [velocity] <;> field_simp <;> rw [norm] <;> ring
    intro ω eq
    rw [eq_div_iff hq.ne']
    simp only [velocity,Prod.mk.injEq] at eq
    rw [eq.1,eq.2,norm]
    ring
  · rintro ⟨ω,eq,_⟩
    simp only [velocity,Prod.mk.injEq] at eq
    rw [eq.1,eq.2]
    field_simp
    rw [norm]
    ring)

private def quietPower (E : ℝ → ℝ) : Prop :=
  ∀ s, HasDerivAt E (4 - (E s)^2) s

section
variable (hp : ∀ b : Bool, exterior 1 1 1 (signed b) (-(signed b)) 0 0 0
    (fun t => 2 * Real.sin (signed b t)))
  (hw : ∀ x y A B C D, exterior 1 1 1 x y A B C D →
    ∀ t, HasDerivAt (fun s => charge (x s,y s))
      (B t ^ 2 + D t ^ 2 - (A t ^ 2 + C t ^ 2)) t)

#guard_msgs (drop info) in
#check (show ∀ b, quietPower (fun t => charge (pairAt b t)) from by
  intro b s
  convert hw _ _ _ _ _ _ (hp b) s using 1
  · rfl
  simp only [pairAt,charge,Real.cos_neg,Pi.zero_apply]
  linear_combination -4 * Real.sin_sq_add_cos_sq (signed b s))
end

private def storeMotion (r t k g : ℝ) (E X Y : ℝ → ℝ) : Prop :=
  X r = k ∧ Y r = 0 ∧ ∀ s ∈ Set.Icc r t,
    let q := E s
    let P := 4 - q^2
    let V := velocity q P (g*P) (X s) (Y s)
    2*((X s)^2+(Y s)^2) = q ∧ HasDerivAt X V.1 s ∧ HasDerivAt Y V.2 s

private def response : Prop :=
  ∀ r t k h g : ℝ, 0 < k → 0 < h → ∀ E, quietPower E →
    E r = 2*k^2 → E t = 2*h^2 → (∀ s ∈ Set.Icc r t, 0 < E s) →
    ∃ X Y, storeMotion r t k g E X Y ∧
      X t = h*Real.cos (g*(2*h^2-2*k^2)) ∧ Y t = h*Real.sin (g*(2*h^2-2*k^2))

#guard_msgs (drop info) in
#check (show response from by
  intro r t k h g hk hh E law er et pos
  let R := fun s => Real.sqrt (E s/2)
  let α := fun s => g*(E s - 2*k^2)
  have start : R r = k := by
    unfold R
    rw [er,show 2*k^2/2 = k^2 by ring,Real.sqrt_sq hk.le]
  have finish : R t = h := by
    unfold R
    rw [et,show 2*h^2/2 = h^2 by ring,Real.sqrt_sq hh.le]
  refine ⟨fun s => R s*Real.cos (α s),fun s => R s*Real.sin (α s),
    ⟨by simp [start,α,er],by simp [α,er],?_⟩,by simp [finish,α,et],by simp [finish,α,et]⟩
  intro s hs
  have ep := pos s hs
  have eq : R s ^ 2 = E s / 2 := Real.sq_sqrt (by positivity)
  have rp : 0 < R s := by unfold R; positivity
  have dr : HasDerivAt R ((4-(E s)^2)/(2*E s)*R s) s := by
    convert ((law s).div_const 2).sqrt (by positivity) using 1
    change _ = _ / (2 * R s)
    field_simp
    rw [eq]
    ring
  have da : HasDerivAt α (g*(4-(E s)^2)) s :=
    ((law s).sub_const (2*k^2)).const_mul g
  refine ⟨?_,?_,?_⟩
  · rw [mul_pow,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,eq]
    ring
  · convert dr.mul da.cos using 1
    unfold velocity
    dsimp
    ring
  · convert dr.mul da.sin using 1
    unfold velocity
    dsimp
    ring)

-- Compare two responses with the same power history and gain.
-- The squared separation divided by charge stays constant.
private def responseUnique : Prop :=
  ∀ r t k g E X Y U V, quietPower E → (∀ s ∈ Set.Icc r t, 0 < E s) →
    storeMotion r t k g E X Y → storeMotion r t k g E U V →
    ∀ s ∈ Set.Icc r t, X s = U s ∧ Y s = V s

#guard_msgs (drop info) in
#check (show responseUnique from by
  intro r t k g E X Y U V law pos H K s hs
  let F := fun w => ((X w - U w)^2 + (Y w - V w)^2) / E w
  have hd (w : ℝ) (hw : w ∈ Set.Icc r t) : HasDerivAt F 0 w := by
    obtain ⟨_,hx,hy⟩ := H.2.2 w hw
    obtain ⟨_,hu,hv⟩ := K.2.2 w hw
    have ep := pos w hw
    convert ((((hx.sub hu).pow 2).add ((hy.sub hv).pow 2)).div (law w) ep.ne') using 1
    simp only [velocity,Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.sub_apply,Pi.add_apply,Pi.pow_apply]
    field_simp
    ring
  have start : F r = 0 := by simp [F,H.1,H.2.1,K.1,K.2.1]
  rcases hs.1.eq_or_lt with he|hlt
  · rw [← he,H.1,H.2.1,K.1,K.2.1]
    exact ⟨rfl,rfl⟩
  have sub : Set.Icc r s ⊆ Set.Icc r t := Set.Icc_subset_Icc_right hs.2
  obtain ⟨w,_,eq⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) hlt
    (fun z hz => (hd z (sub hz)).continuousAt.continuousWithinAt)
    (fun z hz => hd z (sub (Set.Ioo_subset_Icc_self hz)))
  rw [start,sub_zero,eq_div_iff (sub_pos.mpr hlt).ne',zero_mul] at eq
  have zero := (div_eq_zero_iff.mp (show F s = 0 from eq.symm)).resolve_right (pos s hs).ne'
  exact ⟨by nlinarith [sq_nonneg (Y s - V s)],by nlinarith [sq_nonneg (X s - U s)]⟩)

-- Return the first store coordinate to the same rotor port.
-- Its contribution to the initial common-mode velocity is π b z.
-- Squaring the velocity also removes any choice of sign for that mode.
private def launch (a b x z : ℝ) := (Real.pi*(a*x + b*z))^2

#guard_msgs (drop info) in
#check (show ∀ a b x y z, rotor a b x y z →
    (deriv y 0)^2 = launch a b (x 0) (z 0) from by
  intro a b x y z hr
  rw [(hr 0).2.1.deriv]
  rfl)

private def gainTest (r t k h a b d : ℝ) (E : ℝ → ℝ) : Prop :=
  (∀ g X Y, storeMotion r t k g E X Y →
    ((X t,Y t) = (-h,0) ↔ ∃ n : ℤ, Real.pi + n*(2*Real.pi) = g*(2*h^2-2*k^2))) ∧
  ∃ X Y U V, storeMotion r t k (Real.pi/(2*h^2-2*k^2)) E X Y ∧ storeMotion r t k 0 E U V ∧
    (X t,Y t) = (-h,0) ∧ (U t,V t) = (h,0) ∧
    launch a b (-d) (U t) < launch a b (-d) (X t)

section
variable (N : ℕ) (d h a b : ℝ) (hd : 0 < d) (ha : 0 < a) (hb : 0 < b)
  (hr : partialReturn N d h a b)
  (hp : ∀ b, quietPower (fun t => charge (pairAt b t)))
  (drive : response) (unique : responseUnique)

#guard_msgs (drop info) in
#check (show ∃ r k, r ∈ Set.Ioo (0:ℝ) N ∧ 0 < k ∧ k < h ∧
    leg (capacity N) false (pairAt true N) (pairAt false r) ∧
    gainTest r N k h a b d (fun t => charge (pairAt false t)) ∧
    ∃ x y z, rotor a b x y z ∧ x 0 = d ∧ y 0 = 0 ∧ z 0 = h ∧
      x 1 = -differenceAt r ∧ y 1 = 0 ∧ z 1 = k from by
  obtain ⟨r,k,rr,hk,hkh,path,er,en,range,x,y,z,rot,hx,hy,hz,hx',hy',hz',_⟩ := hr
  refine ⟨r,k,rr,hk,hkh,path,?_,x,y,z,rot,hx,hy,hz,hx',hy',hz'⟩
  have hh := hk.trans hkh
  have pos := fun s hs => (range s hs).1
  have get := fun g => drive r N k h g hk hh _ (hp false) er en pos
  constructor
  · intro g X Y H
    obtain ⟨U,V,K,u,v⟩ := get g
    obtain ⟨ex,ey⟩ := unique _ _ _ _ _ _ _ _ _ (hp false) pos H K N (Set.right_mem_Icc.mpr rr.2.le)
    rw [ex,ey,u,v,← Real.cos_eq_neg_one_iff]
    constructor
    · intro he
      apply mul_left_cancel₀ hh.ne'
      simpa using congrArg Prod.fst he
    intro he
    have hs := Real.sin_sq_add_cos_sq (g*(2*h^2-2*k^2))
    rw [he] at hs
    simp [he,show Real.sin (g*(2*h^2-2*k^2)) = 0 by nlinarith]
  have gap : 2*h^2-2*k^2 ≠ 0 := by nlinarith
  obtain ⟨X,Y,H,ex,ey⟩ := get (Real.pi/(2*h^2-2*k^2))
  obtain ⟨U,V,K,eu,ev⟩ := get 0
  simp [gap] at ex ey eu ev
  refine ⟨X,Y,U,V,H,K,by rw [ex,ey],by rw [eu,ev],?_⟩
  rw [ex,eu,launch,launch]
  have diff : 0 < 4*Real.pi^2*a*b*d*h := by positivity
  linarith only [diff])
end

/-! ### When is the turn proportional to the charge transferred?

The store has positive charge below two. Compare directions after
removing the radius. Suppose a signed charge increment acts by the
same rotation at every starting charge. Splitting the transfer must
compose those rotations. Require differentiability only at zero
transfer. Neither a clock nor an unwrapped angle enters this rule.
-/

private def increments := Set.Ioo (-2:ℝ) 2

private def uniformTurns (C S : ℝ → ℝ) : Prop :=
  C 0 = 1 ∧ S 0 = 0 ∧ DifferentiableAt ℝ C 0 ∧ DifferentiableAt ℝ S 0 ∧
  (∀ q ∈ increments, C q ^ 2 + S q ^ 2 = 1) ∧
  ∀ q ∈ increments, ∀ u ∈ increments, q+u ∈ increments →
    C (q+u) = C q * C u - S q * S u ∧ S (q+u) = S q * C u + C q * S u

private def turnLaw : Prop :=
  ∀ C S, uniformTurns C S → ∀ q ∈ increments,
    C q = Real.cos (deriv S 0 * q) ∧ S q = Real.sin (deriv S 0 * q)

#guard_msgs (drop info) in
#check (show turnLaw from by
  intro C S H q hq
  obtain ⟨c,s,dc,ds,unit,add⟩ := H
  have op : IsOpen increments := isOpen_Ioo
  have zero : (0:ℝ) ∈ increments := by unfold increments; constructor <;> norm_num
  have radial : HasDerivAt C 0 0 := by
    have h := (dc.hasDerivAt.pow 2).add (ds.hasDerivAt.pow 2)
    have one : HasDerivAt (fun _ : ℝ => (1:ℝ))
        (↑(2:ℕ) * C 0 ^ (2-1) * deriv C 0 + ↑(2:ℕ) * S 0 ^ (2-1) * deriv S 0) 0 :=
      h.congr_of_eventuallyEq (by
        filter_upwards [op.mem_nhds zero] with w hw using (unit w hw).symm)
    have he := one.unique (hasDerivAt_const (0:ℝ) (1:ℝ))
    norm_num [c,s] at he
    simpa [he] using dc.hasDerivAt
  let g := deriv S 0
  have rates (x : ℝ) (hx : x ∈ increments) :
      HasDerivAt C (-g * S x) x ∧ HasDerivAt S (g * C x) x := by
    have sub := (hasDerivAt_id' x).sub_const x
    have hc := radial.comp_of_eq x sub (by simp)
    have hs := ds.hasDerivAt.comp_of_eq x sub (by simp)
    have near := sub.continuousAt.eventually_mem (op.mem_nhds (by simpa using zero))
    constructor
    · convert ((hc.const_mul (C x)).sub (hs.const_mul (S x))).congr_of_eventuallyEq ?_ using 1
      · unfold g; ring
      filter_upwards [op.mem_nhds hx, near] with w hw hu
      simpa [Function.comp] using (add x hx (w-x) hu (by simpa using hw)).1
    · convert ((hc.const_mul (S x)).add (hs.const_mul (C x))).congr_of_eventuallyEq ?_ using 1
      · unfold g; ring
      filter_upwards [op.mem_nhds hx, near] with w hw hu
      simpa [Function.comp] using (add x hx (w-x) hu (by simpa using hw)).2
  let F := fun w => (C w - Real.cos (g*w))^2 + (S w - Real.sin (g*w))^2
  have hd (w : ℝ) (hw : w ∈ increments) : HasDerivAt F 0 w := by
    obtain ⟨hc,hs⟩ := rates w hw
    have du := (hasDerivAt_id' w).const_mul g
    convert ((hc.sub du.cos).pow 2).add ((hs.sub du.sin).pow 2) using 1
    norm_num
    ring
  have eq := op.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hd w hw).deriv) hq zero
  have he : F q = 0 := by simpa [show F 0 = 0 by simp [F,c,s]] using eq
  unfold F g at he
  exact ⟨by nlinarith [sq_nonneg (S q - Real.sin (deriv S 0*q))],
    by nlinarith [sq_nonneg (C q - Real.cos (deriv S 0*q))]⟩)

-- Conversely every real gain defines such a rule, including zero.
#guard_msgs (drop info) in
#check (show ∀ g : ℝ, uniformTurns (fun q => Real.cos (g*q)) (fun q => Real.sin (g*q)) ∧
    deriv (fun q => Real.sin (g*q)) 0 = g from by
  intro g
  have hd := (hasDerivAt_id' (0:ℝ)).const_mul g
  refine ⟨⟨by simp,by simp,hd.cos.differentiableAt,hd.sin.differentiableAt,
    fun q _ => Real.cos_sq_add_sin_sq _,?_⟩,by simpa using hd.sin.deriv⟩
  intro q _ u _ _
  dsimp
  rw [mul_add,Real.cos_add,Real.sin_add]
  exact ⟨rfl,rfl⟩)

-- The midpoint prediction uses only splitting and unit length.
-- If reflection in the input axis must also preserve the rule,
-- a step starting on that axis cannot reach either midpoint.
private def midpointRule : Prop :=
  ∀ C S, uniformTurns C S → ∀ D ∈ increments, C D = -1 →
    C (D/2) = 0 ∧ (S (D/2) = 1 ∨ S (D/2) = -1) ∧
    ¬ (∀ q ∈ increments, S q = -S q)

#guard_msgs (drop info) in
#check (show midpointRule from by
  rintro C S ⟨_,_,_,_,unit,add⟩ D hD flip
  have half : D/2 ∈ increments := ⟨by linarith [hD.1],by linarith [hD.2]⟩
  have twice : D/2 + D/2 = D := by ring
  have eq := (add _ half _ half (by rwa [twice])).1
  rw [twice,flip] at eq
  have norm := unit _ half
  have c : C (D/2) = 0 := by nlinarith
  have s : S (D/2) = 1 ∨ S (D/2) = -1 := by
    rw [c] at norm
    have fact : (S (D/2)-1)*(S (D/2)+1) = 0 := by nlinarith
    rcases mul_eq_zero.mp fact with h|h
    · left; linarith
    · right; linarith
  refine ⟨c,s,?_⟩
  intro refl
  rcases s with h|h <;> linarith [refl _ half])

-- On the quiet leg, halfway means half the charge transferred.
-- The two signs are internal directions. The scalar energy record
-- at this point is identical, and no irreversible update is needed.
private def midCharge (r t k h : ℝ) (E : ℝ → ℝ) : Prop :=
  ∃ m ∈ Set.Ioo r t, E m = k^2 + h^2 ∧
    ∀ C S, uniformTurns C S → C (E t-E r) = -1 →
    ∃ X Y, storeMotion r t k (deriv S 0) E X Y ∧
      (X t,Y t) = (-h,0) ∧ X m = 0 ∧
      (Y m = Real.sqrt (E m/2) ∨ Y m = -Real.sqrt (E m/2))

section
variable (classify : turnLaw) (half : midpointRule)
  (drive : response) (unique : responseUnique)

#guard_msgs (drop info) in
#check (show ∀ r t k h : ℝ, r < t → 0 < k → k < h → ∀ E, quietPower E →
    E r = 2*k^2 → E t = 2*h^2 → E t < 2 →
    (∀ s ∈ Set.Icc r t, 0 < E s) → midCharge r t k h E from by
  intro r t k h rt hk kh E law er et bound pos
  have hh := hk.trans kh
  have start : E r < k^2+h^2 := by rw [er]; nlinarith
  have finish : k^2+h^2 < E t := by rw [et]; nlinarith
  have ce : Continuous E := continuous_iff_continuousAt.mpr fun s => (law s).continuousAt
  obtain ⟨m,hm,em⟩ := intermediate_value_Icc rt.le ce.continuousOn ⟨start.le,finish.le⟩
  have rm := lt_of_le_of_ne hm.1 (fun e => start.ne (e ▸ em : E r = k^2+h^2))
  have mt := lt_of_le_of_ne hm.2 (fun e => finish.ne (e ▸ em.symm : k^2+h^2 = E t))
  refine ⟨m,⟨rm,mt⟩,em,?_⟩
  intro C S H flip
  have inside : E t-E r ∈ increments := ⟨by linarith,by nlinarith⟩
  obtain ⟨c,s,_⟩ := half C S H _ inside flip
  obtain ⟨ct,st⟩ := classify C S H _ inside
  have sz : S (E t-E r) = 0 := by
    have hu := H.2.2.2.2.1 _ inside
    rw [flip] at hu
    nlinarith
  rw [flip,et,er] at ct
  rw [sz,et,er] at st
  obtain ⟨X,Y,Hxy,x,y⟩ := drive r t k h (deriv S 0) hk hh E law er et pos
  refine ⟨X,Y,Hxy,by simp [x,y,← ct,← st],?_⟩
  let R := Real.sqrt (E m/2)
  have ep := pos m hm
  have rp : 0 < R := by unfold R; positivity
  have mr : E m = 2*R^2 := by
    have eq : R^2 = E m/2 := Real.sq_sqrt (by positivity)
    linarith
  have sub : Set.Icc r m ⊆ Set.Icc r t := Set.Icc_subset_Icc_right hm.2
  have pos' := fun w hw => pos w (sub hw)
  obtain ⟨U,V,Huv,u,v⟩ := drive r m k R (deriv S 0) hk rp E law er mr pos'
  have localMotion : storeMotion r m k (deriv S 0) E X Y :=
    ⟨Hxy.1,Hxy.2.1,fun w hw => Hxy.2.2 w (sub hw)⟩
  obtain ⟨ex,ey⟩ := unique _ _ _ _ _ _ _ _ _ law pos' localMotion Huv m
    (Set.right_mem_Icc.mpr hm.1)
  have split : 2*R^2-2*k^2 = (E t-E r)/2 := by linarith
  obtain ⟨cm,sm⟩ := classify C S H ((E t-E r)/2)
    ⟨by linarith [inside.1],by linarith [inside.2]⟩
  rw [ex,ey,u,v,split,← cm,← sm,c]
  rcases s with e|e <;> simp [e,R])
end

-- Splitting alone is weaker. With a fixed reference charge q₀
-- and scale D, a potential proportional to (q-q₀)² gives a
-- reversible turn that depends on the starting charge. It also
-- flips at D, but the first half turns by π/4 and the second by
-- 3π/4. The retained component along the input axis is positive.
#guard_msgs (drop info) in
#check (show ∀ q₀ D : ℝ, 0 < D →
    ∃ A : ℝ → ℝ → ℝ,
      (∀ a b c, A a b + A b c = A a c) ∧ (∀ a b, A b a = -A a b) ∧
      A q₀ (q₀+D) = Real.pi ∧ A q₀ (q₀+D/2) = Real.pi/4 ∧
      A (q₀+D/2) (q₀+D) = 3*Real.pi/4 ∧
      0 < Real.cos (A q₀ (q₀+D/2)) from by
  intro q₀ D hd
  let F := fun q => Real.pi*((q-q₀)/D)^2
  have a : F q₀ = 0 := by simp [F]
  have b : F (q₀+D) = Real.pi := by simp [F,hd.ne']
  have c : F (q₀+D/2) = Real.pi/4 := by unfold F; field_simp; ring
  refine ⟨fun x y => F y - F x,fun _ _ _ => by ring,fun _ _ => by ring,?_⟩
  simp only [a,b,c,sub_zero,Real.cos_pi_div_four]
  exact ⟨trivial,trivial,by ring,by positivity⟩)

/-! ### Which changes of direction can a common reader detect?

Changing the zero of angle at each charge can change every open
transfer. A reader recalibrated by the same amount sees the same
relative angle. Compare two routes by going out along one and
returning along the other. The start and end now use one frame.

Assume each route is available between every pair of allowed
states and composes within that route. One reference route and
one base state suffice to compare all routes. This is a condition
on the interface. The final section checks a controlled reversal
of a quiet pulse segment using the wave equations.
-/

section
variable {I Q : Type}

/-- I indexes the routes and Q the allowed charge states.
Angles are taken modulo full turns. -/
private def composes (A : I → Q → Q → Real.Angle) : Prop :=
  ∀ i x y z, A i x y + A i y z = A i x z

private def circuit (A : I → Q → Q → Real.Angle) (j : I) (o : Q) (i : I) (x : Q) :=
  A i o x + A j x o

private def sharedRotation (A B : I → Q → Q → Real.Angle) (o : Q) : Prop :=
  ∃ f : Q → Real.Angle, f o = 0 ∧ ∀ i x y, B i x y = A i x y + f y - f x

#guard_msgs (drop info) in
#check (show ∀ (A B : I → Q → Q → Real.Angle), composes A → composes B →
    ∀ j o, ∀ {T : Type} (read : Real.Angle → T), Function.Injective read →
    ((∀ i x, read (circuit A j o i x) = read (circuit B j o i x)) ↔ sharedRotation A B o) from by
  intro A B ha hb j o T read inj
  constructor
  · intro eq
    let f := fun x => A j x o - B j x o
    have shift (i : I) (x : Q) : B i o x = A i o x + f x := by
      have e : A i o x + A j x o = B i o x + B j x o := inj (eq i x)
      unfold f
      rw [← add_sub_assoc,e,add_sub_cancel_right]
    refine ⟨f,?_,?_⟩
    · have a := ha j o o o
      have b := hb j o o o
      simp only [add_eq_left] at a b
      simp [f,a,b]
    intro i x y
    apply add_left_cancel (a := B i o x)
    rw [hb,shift,shift,← ha i o x y]
    abel
  · rintro ⟨f,_,shift⟩
    intro i x
    apply congrArg read
    rw [circuit,circuit,shift,shift]
    abel)
end

-- Use opposite preparations of the difference mode on two
-- identical copies. Couple only the projection on the selected
-- axis to the rotor and subtract the initial squared speeds.
-- A second pair of copies tests the perpendicular axis.
private def along (a b d R : ℝ) (θ : Real.Angle) :=
  launch a b d (R*θ.cos) - launch a b (-d) (R*θ.cos)

private def readAxes (a b d R : ℝ) (θ : Real.Angle) :=
  (along a b d R θ, along a b d R (θ - ↑(Real.pi/2)))

#guard_msgs (drop info) in
#check (show ∀ a b d R : ℝ, 0 < a → 0 < b → 0 < d → 0 < R →
    (∀ θ ψ, along a b d R θ = along a b d R ψ ↔ θ = ψ ∨ θ = -ψ) ∧
    Function.Injective (readAxes a b d R) from by
  intro a b d R ha hb hd hr
  let L := 4*Real.pi^2*a*b*d*R
  have pos : 0 < L := by unfold L; positivity
  have val (θ : Real.Angle) : along a b d R θ = L*θ.cos := by
    unfold along launch L
    ring
  constructor
  · intro θ ψ
    rw [val,val,mul_right_inj' pos.ne',Real.Angle.cos_eq_iff_eq_or_eq_neg]
  intro θ ψ eq
  simp only [readAxes,Prod.mk.injEq,val,mul_right_inj' pos.ne',
    Real.Angle.cos_sub_pi_div_two] at eq
  induction θ using Real.Angle.induction_on
  induction ψ using Real.Angle.induction_on
  exact Real.Angle.cos_sin_inj eq.1 eq.2)

-- A joint change of the state and reader angles is invisible.
#guard_msgs (drop info) in
#check (show ∀ a b d R (θ φ α : Real.Angle),
    readAxes a b d R ((θ+α)-(φ+α)) = readAxes a b d R (θ-φ) from by
  intros
  rw [add_sub_add_right_eq_sub])

-- Take the two transfer rules above, with angles measured
-- from q₀. A single route can be relabelled while keeping both
-- endpoints fixed. With both routes available in one apparatus,
-- go out by the uniform rule and back by the quadratic rule.
private def turnProfile (q₀ D : ℝ) (quadratic : Bool) (x : ℝ) : Real.Angle :=
  let u := (x-q₀)/D
  ↑(Real.pi * (if quadratic then u^2 else u))

private def byProfile (F : Bool → ℝ → Real.Angle) (i : Bool) (x y : ℝ) :=
  F i y - F i x

#guard_msgs (drop info) in
#check (show ∀ q₀ D : ℝ, 0 < D →
    let F := turnProfile q₀ D
    let A := byProfile F
    composes A ∧
    (∃ f : ℝ → Real.Angle, f q₀ = 0 ∧ f (q₀+D) = 0 ∧
      ∀ x y, A true x y = A false x y + f y - f x) ∧
    circuit A true q₀ false (q₀+D) = 0 ∧
    circuit A true q₀ false (q₀+D/2) = ↑(Real.pi/4) ∧
    circuit A false q₀ true (q₀+D/2) = -↑(Real.pi/4) ∧
    ¬ sharedRotation (byProfile (fun _ => F false)) A q₀ from by
  intro q₀ D hd F A
  have start (i) : F i q₀ = 0 := by cases i <;> simp [F,turnProfile]
  have finish (i) : F i (q₀+D) = ↑Real.pi := by cases i <;> simp [F,turnProfile,hd.ne']
  have m : (q₀+D/2-q₀)/D = 1/2 := by field_simp; ring
  have left : F false (q₀+D/2) = ↑(Real.pi/2) := by
    simp only [F,turnProfile,m,Bool.false_eq_true,ite_false]
    congr 1
    ring
  have right : F true (q₀+D/2) = ↑(Real.pi/4) := by
    simp only [F,turnProfile,m,ite_true]
    congr 1
    ring
  have out : circuit A true q₀ false (q₀+D/2) = ↑(Real.pi/4) := by
    simp only [circuit,A,byProfile,start,left,right,sub_zero,zero_sub,← sub_eq_add_neg,
      ← Real.Angle.coe_sub]
    congr 1
    ring
  refine ⟨?_,⟨fun x => F true x - F false x,by simp [start],by simp [finish],?_⟩,
    by simp [circuit,A,byProfile,start,finish],out,?_,?_⟩
  · intro i x y z
    unfold A byProfile
    abel
  · intro x y
    dsimp only [A,byProfile]
    abel
  · rw [← out]
    unfold circuit A byProfile
    abel
  rintro ⟨f,_,shift⟩
  have z : circuit A true q₀ false (q₀+D/2) = 0 := by
    rw [circuit,shift,shift]
    unfold byProfile
    abel
  rw [out] at z
  have bad := congrArg Real.Angle.sin z
  simp only [Real.Angle.sin_coe,Real.sin_pi_div_four,Real.Angle.sin_zero] at bad
  exact (by positivity : 0 < Real.sqrt 2 / 2).ne' bad)

-- The first axis distinguishes the mixed trip from no turn.
-- Reading both axes distinguishes its two traversal orders.
section
variable (a b d R : ℝ)
  (oneAxis : ∀ θ ψ, along a b d R θ = along a b d R ψ ↔ θ = ψ ∨ θ = -ψ)
  (bothAxes : Function.Injective (readAxes a b d R))

#guard_msgs (drop info) in
#check (show let θ : Real.Angle := ↑(Real.pi/4)
    along a b d R θ ≠ along a b d R 0 ∧
    along a b d R θ = along a b d R (-θ) ∧
    readAxes a b d R θ ≠ readAxes a b d R (-θ) from by
  intro θ
  have lt : 0 < Real.Angle.sin θ := by
    rw [show θ = ↑(Real.pi/4) from rfl,Real.Angle.sin_coe,Real.sin_pi_div_four]
    positivity
  refine ⟨?_,(oneAxis _ _).mpr (Or.inr (neg_neg θ).symm),?_⟩
  · rw [Ne,oneAxis,neg_zero,or_self]
    intro eq
    rw [eq,Real.Angle.sin_zero] at lt
    exact lt_irrefl _ lt
  intro eq
  have e := congrArg Real.Angle.sin (bothAxes eq)
  rw [Real.Angle.sin_neg] at e
  linarith)
end

/-! ### Running the two routes through the same wave port

Use the positive-charge portion of either mirror pulse. The store
has charge q, direction modulo a turn, and access to the sign b.
The common channel stays quiet. On the way out the store absorbs
the difference wave. On the way back it supplies the same wave as
a function of its present charge and b. No waveform is replayed
from a list of samples. A switch still selects the direction of
power flow and which of the two rotation rules to use.
-/

private def waveAt (b : Bool) (q : ℝ) :=
  if b then Real.sqrt (4-q^2) else -Real.sqrt (4-q^2)

private def waveMatch : Prop :=
  ∀ b t, waveAt b (charge (pairAt b t)) = 2*Real.sin (signed b t)

#guard_msgs (drop info) in
#check (show waveMatch from by
  intro b t
  have hp : 0 < pulse t := mul_pos (by norm_num) (Real.arctan_pos.mpr (Real.exp_pos _))
  have hs : 0 < Real.sin (pulse t) := Real.sin_pos_of_pos_of_lt_pi hp (by
    unfold pulse angle
    linarith [Real.arctan_lt_pi_div_two (Real.exp (-2*t))])
  have eq : 4-(Real.cos (pulse t)+Real.cos (pulse t))^2 = (2*Real.sin (pulse t))^2 := by
    linear_combination -4 * Real.sin_sq_add_cos_sq (pulse t)
  cases b <;> simp [waveAt,charge,pairAt,signed,eq,Real.sqrt_sq (by positivity :
    0 ≤ 2*Real.sin (pulse t))])

-- Given charge and the same additional record for the two
-- preparations, no deterministic transmitter can serve both.
-- Two record values suffice and work for every charge in (0,2).
#guard_msgs (drop info) in
#check (show ∀ {M : Type} (record : Bool → M) (q : ℝ), 0 < q → q < 2 →
    ((∃ send : M → ℝ → ℝ, ∀ b, send (record b) q = waveAt b q) ↔
      Function.Injective record) from by
  intro M record q pos bound
  constructor
  · rintro ⟨send,h⟩
    have ne : record true ≠ record false := by
      intro eq
      have e := h true
      rw [eq,h] at e
      have p := Real.sqrt_pos.mpr (show 0 < 4-q^2 by nlinarith)
      simp [waveAt] at e
      linarith
    intro b c eq
    cases b <;> cases c <;> first | rfl | exact False.elim (ne eq) | exact False.elim (ne eq.symm)
  intro inj
  refine ⟨fun m => waveAt (Function.invFun record m),?_⟩
  intro b
  simp [Function.leftInverse_invFun inj b])

-- At the silent sample the reverse port is uniquely fixed by
-- the requirement of zero outgoing difference wave. Charge and
-- the detector reading coincide for the two preparations.
section
variable (ht : ∀ N, 0 < threshold N)
  (hs : ∀ N b (n : ℕ), sample N b n = if n < N then some b else none)
  (hw : waveMatch)

#guard_msgs (drop info) in
#check (show ∀ N : ℕ,
    (∀ b, sample N b N = none) ∧
    charge (pairAt true N) = charge (pairAt false N) ∧
    (∀ b (x C : ℝ → ℝ), exterior 1 1 1 x (-x) 0 0 C 0 → ∀ t, x t = signed b N →
      C t = waveAt b (charge (pairAt b N))) ∧
    waveAt true (charge (pairAt true N)) ≠ waveAt false (charge (pairAt false N)) from by
  intro N
  refine ⟨fun b => by simp [hs],by simp [charge,pairAt,signed],?_,?_⟩
  · intro b x C h t hx
    have e := (h t).2.1
    rw [hw]
    simp only [Pi.zero_apply,Pi.neg_apply,hx,add_zero,one_mul,Real.sin_neg] at e
    linarith
  rw [hw,hw]
  have p : 0 < Real.sin (pulse N) := ht N
  simp only [signed,ite_true,Bool.false_eq_true,ite_false,Real.sin_neg]
  linarith)
end

private def traversal (back : Bool) (r m t : ℝ) :=
  if back then r+m-t else t

private def connected : Prop :=
  ∀ (b back : Bool) (r m : ℝ),
    let x := fun t => signed b (traversal back r m t)
    let w := fun t => waveAt b (charge (x t,-x t))
    exterior 1 1 1 x (-x) 0 0 (if back then w else 0) (if back then 0 else w)

section
variable (hp : ∀ b : Bool, exterior 1 1 1 (signed b) (-(signed b)) 0 0 0
    (fun t => 2 * Real.sin (signed b t))) (hw : waveMatch)

#guard_msgs (drop info) in
#check (show connected from by
  intro b back r m x w
  have eq : w = fun t => 2*Real.sin (x t) := funext fun _ => hw _ _
  rw [eq]
  cases back
  · exact hp b
  intro t
  let u := fun s => r+m-s
  obtain ⟨ha,hc,hx,hy⟩ := hp b (u t)
  have du : HasDerivAt u (-1) t := (hasDerivAt_id' t).const_sub (r+m)
  simp only [ite_true]
  refine ⟨ha,?_,?_,?_⟩
  · rw [add_comm]; exact hc
  · convert hx.comp t du using 1
    · rfl
    unfold x traversal u
    simp only [ite_true,Pi.zero_apply]
    ring
  · convert hy.comp t du using 1
    · rfl
    unfold x traversal u
    simp only [ite_true,Pi.zero_apply]
    ring)
end

-- Angle advanced per unit charge at the *current* charge q.
private def turnRate (q₀ D : ℝ) (i : Bool) (q : ℝ) :=
  if i then 2*Real.pi*(q-q₀)/D^2 else Real.pi/D

-- Both legs use the same coordinates. Charge is twice the
-- squared radius. α and β mark the angles at the two joins.
private def portLeg (q₀ D : ℝ) (i b back : Bool) (r m : ℝ) (α β : Real.Angle) : Prop :=
  let x := fun t => signed b (traversal back r m t)
  let E := fun t => charge (x t,-x t)
  let w := fun t => waveAt b (E t)
  let C := if back then w else 0
  let L := if back then 0 else w
  let P := fun t => (L t)^2 - (C t)^2
  exterior 1 1 1 x (-x) 0 0 C L ∧
  (∀ t ∈ Set.Icc r m, 0 < E t ∧ E t < 2) ∧
  (∀ t, HasDerivAt E (P t) t) ∧
  ∃ θ : ℝ → ℝ, (θ r : Real.Angle) = α ∧ (θ m : Real.Angle) = β ∧
    (∀ t, (θ t : Real.Angle) = α + byProfile (turnProfile q₀ D) i (E r) (E t)) ∧
    ∀ t, HasDerivAt θ (turnRate q₀ D i (E t) * P t) t

private def legRule : Prop :=
  ∀ q₀ D : ℝ, 0 < D → ∀ i b back r m α,
    (∀ s ∈ Set.Icc r m, 0 < charge (pairAt b s) ∧ charge (pairAt b s) < 2) →
    let E := fun t => charge (pairAt b (traversal back r m t))
    portLeg q₀ D i b back r m α (α + byProfile (turnProfile q₀ D) i (E r) (E m))

section
variable (ports : connected)
  (power : ∀ x y A B C D, exterior 1 1 1 x y A B C D →
    ∀ t, HasDerivAt (fun s => charge (x s,y s))
      (B t ^ 2 + D t ^ 2 - (A t ^ 2 + C t ^ 2)) t)

#guard_msgs (drop info) in
#check (show legRule from by
  intro q₀ D _ i b back r m α range E
  let x := fun t => signed b (traversal back r m t)
  let w := fun t => waveAt b (E t)
  let C := if back then w else 0
  let L := if back then 0 else w
  let P := fun t => (L t)^2 - (C t)^2
  have law : exterior 1 1 1 x (-x) 0 0 C L := ports b back r m
  have de (t : ℝ) : HasDerivAt E (P t) t := by
    have h := power _ _ _ _ _ _ law t
    simp only [Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),zero_add] at h
    exact h
  let u := fun q => (q-q₀)/D
  let F := fun q => Real.pi * (if i then (u q)^2 else u q)
  refine ⟨law,?_,de,fun t => α.toReal + (F (E t)-F (E r)),?_,?_,?_,?_⟩
  · intro t ht
    apply range
    unfold traversal
    split
    · constructor <;> linarith [ht.1,ht.2]
    · exact ht
  · simp
  · rw [Real.Angle.coe_add,Real.Angle.coe_toReal,Real.Angle.coe_sub]
    rfl
  · intro t
    rw [Real.Angle.coe_add,Real.Angle.coe_toReal,Real.Angle.coe_sub]
    rfl
  intro t
  have du := ((de t).sub_const q₀).div_const D
  have df : HasDerivAt (fun s => F (E s)) (turnRate q₀ D i (E t) * P t) t := by
    cases i
    · convert du.const_mul Real.pi using 1
      · rfl
      simp [turnRate]
      ring
    · convert (du.pow 2).const_mul Real.pi using 1
      · rfl
      simp [turnRate]
      ring
  exact (df.sub_const (F (E r))).const_add α.toReal)
end

-- The switch is at m. Both legs run over a local interval
-- [r,m]. The returning oscillator visits the same states in
-- reverse order, with exactly the same charge at each state.
section
variable (step : legRule)

#guard_msgs (drop info) in
#check (show ∀ q₀ D : ℝ, 0 < D → ∀ i j b r m α, r < m →
    (∀ s ∈ Set.Icc r m, 0 < charge (pairAt b s) ∧ charge (pairAt b s) < 2) →
    let A := byProfile (turnProfile q₀ D)
    let q := charge (pairAt b r)
    let p := charge (pairAt b m)
    ∃ β, portLeg q₀ D i b false r m α β ∧
      portLeg q₀ D j b true r m β (α + circuit A j q i p) ∧
      pairAt b (traversal true r m r) = pairAt b m ∧
      pairAt b (traversal true r m m) = pairAt b r from by
  intro q₀ D hd i j b r m α _ range A q p
  have start : traversal true r m r = m := by simp [traversal]
  have finish : traversal true r m m = r := by simp [traversal]
  refine ⟨α + A i q p,step q₀ D hd _ _ false _ _ α range,?_,by rw [start],by rw [finish]⟩
  have h := step q₀ D hd j b true r m (α + A i q p) range
  dsimp only at h
  rw [start,finish,add_assoc] at h
  exact h)
end

/-! ### Can the current charge and angle select the next leg?

Fix the sign bit. Let u be the charge increase divided by the
calibrated scale D. Turn at u = a, strictly between 0 and 1.
Every trip takes the uniform route out and the quadratic one
back. Start at angle zero. At a join use the newly starting leg.
The reader sees u and the angle modulo a full turn. It has no
trip counter or extra direction bit.

The angle gained per trip in units of π is a - a². At a given
charge the two formulas below include the gains from previous
trips. The test asks for one reader on the entire repeated path,
including every intermediate charge.
-/

private def outward (a : ℝ) (n : ℕ) (u : ℝ) : Real.Angle :=
  ↑(Real.pi * (n*(a-a^2) + u))

private def inward (a : ℝ) (n : ℕ) (u : ℝ) : Real.Angle :=
  ↑(Real.pi * ((n+1:ℝ)*(a-a^2) + u^2))

private def selects (a : ℝ) (back : ℝ → Real.Angle → Prop) : Prop :=
  ∀ n : ℕ, ∀ u ∈ Set.Icc (0:ℝ) a,
    (back u (outward a n u) ↔ u = a) ∧ (back u (inward a n u) ↔ u ≠ 0)

/-! ### Changing the rotation rules

Use any two angle profiles F and G, in units of π, with the same
reference at zero charge increase. At the top, changing from F to
G leaves a difference d = F a - G a. Each trip adds d to the base
direction. A shared shift of the profiles changes the reference
at each charge and cancels in their difference.

Take the orientation with d positive first. Only the difference
has to be continuous. The profiles may turn back on themselves.
-/

private def readable (a : ℝ) (F G : ℝ → ℝ) : Prop :=
  let d := F a - G a
  ∃ back : ℝ → Real.Angle → Prop, ∀ n : ℕ, ∀ u ∈ Set.Icc (0:ℝ) a,
    (back u ↑(Real.pi * (n*d + F u)) ↔ u = a) ∧
    (back u ↑(Real.pi * ((n+1:ℝ)*d + G u)) ↔ u ≠ 0)

private def profileRule : Prop :=
  ∀ (a : ℝ) (F G : ℝ → ℝ), 0 < a → F 0 = G 0 →
    ContinuousOn (fun u => F u - G u) (Set.Icc 0 a) → 0 < F a - G a →
    (readable a F G ↔
      (∀ u ∈ Set.Ioo (0:ℝ) a, 0 < F u - G u ∧ F u - G u < F a - G a) ∧
      ∃ N : ℕ, N*(F a - G a) = 2)

private def angleSwitch (N : ℕ) (F : ℝ → ℝ) (a u : ℝ) (θ : Real.Angle) : Prop :=
  u = a ∨ (u ≠ 0 ∧ N • (θ - ↑(Real.pi*F u)) ≠ 0)

-- Meeting either endpoint value of the difference in the
-- interior causes a collision. If a full turn leaves a nonzero
-- remainder after whole steps of size d, that remainder is
-- reached in the interior and gives a collision as well.
#guard_msgs (drop info) in
#check (show profileRule from by
  intro a F G ha same cont pos
  let g := fun u => F u - G u
  let d := g a
  have start : g 0 = 0 := sub_eq_zero.mpr same
  have dp : 0 < d := pos
  constructor
  · rintro ⟨back,hb⟩
    have separate (n : ℕ) (u : ℝ) (hu : u ∈ Set.Ioo (0:ℝ) a) :
        (↑(Real.pi * (n*d + F u)) : Real.Angle) ≠ ↑(Real.pi * (d + G u)) := by
      have inside := Set.Ioo_subset_Icc_self hu
      intro eq
      have h := (hb 0 u inside).2.mpr hu.1.ne'
      change back u ↑(Real.pi * (((0:ℕ)+1:ℝ)*d + G u)) at h
      rw [Nat.cast_zero,zero_add,one_mul,← eq] at h
      exact hu.2.ne ((hb n u inside).1.mp h)
    have interior (u : ℝ) (hu : u ∈ Set.Ioo (0:ℝ) a) : 0 < g u ∧ g u < d := by
      constructor
      · by_contra! h
        obtain ⟨v,hv,eq⟩ := intermediate_value_Icc hu.2.le
          (show ContinuousOn g (Set.Icc u a) from cont.mono (Set.Icc_subset_Icc_left hu.1.le))
          (show (0:ℝ) ∈ Set.Icc (g u) (g a) from ⟨h,dp.le⟩)
        apply separate 1 v ⟨hu.1.trans_le hv.1,lt_of_le_of_ne hv.2
          (fun e => dp.ne (e ▸ eq.symm : 0 = g a))⟩
        rw [Nat.cast_one,one_mul,sub_eq_zero.mp (show F v - G v = 0 from eq)]
      by_contra! h
      obtain ⟨v,hv,eq⟩ := intermediate_value_Icc hu.1.le
        (show ContinuousOn g (Set.Icc 0 u) from cont.mono (Set.Icc_subset_Icc_right hu.2.le))
        (show d ∈ Set.Icc (g 0) (g u) from ⟨by rw [start]; exact dp.le,h⟩)
      have vp := lt_of_le_of_ne hv.1 (by intro e; rw [← e,start] at eq; exact dp.ne eq)
      apply separate 0 v ⟨vp,hv.2.trans_lt hu.2⟩
      rw [Nat.cast_zero,zero_mul,zero_add,sub_eq_iff_eq_add.mp (show F v - G v = d from eq)]
    let N := ⌊2/d⌋₊
    have lo : N*d ≤ 2 := (le_div_iff₀ dp).mp (Nat.floor_le (by positivity))
    have hi : 2 < (N+1:ℝ)*d := (div_lt_iff₀ dp).mp (Nat.lt_floor_add_one _)
    refine ⟨interior,N,?_⟩
    change N*d = 2
    by_contra ne
    obtain ⟨u,hu,eq⟩ := intermediate_value_Ioo ha.le
      (show ContinuousOn g (Set.Icc 0 a) from cont)
      (show 2 - N*d ∈ Set.Ioo (g 0) (g a) from
        ⟨by rw [start]; exact sub_pos.mpr (lt_of_le_of_ne lo ne),show 2-N*d < d by linarith⟩)
    apply separate (N+1) u hu
    apply Real.Angle.angle_eq_iff_two_pi_dvd_sub.mpr
    refine ⟨1,?_⟩
    push_cast
    change F u - G u = 2 - N*d at eq
    linear_combination Real.pi * eq
  rintro ⟨inside,N,period⟩
  change N*d = 2 at period
  have np : 0 < (N:ℝ) := pos_of_mul_pos_left (period.symm ▸ (by norm_num : (0:ℝ) < 2)) dp.le
  refine ⟨angleSwitch N F a,?_⟩
  intro n u hu
  have base (j : ℕ) : (↑(Real.pi * ((j:ℝ)*N*d)) : Real.Angle) = 0 := by
    rw [mul_assoc (j:ℝ),period,show Real.pi * (j * 2) = (j:ℝ)*(2*Real.pi) by ring,
      Real.Angle.natCast_mul_eq_nsmul,Real.Angle.coe_two_pi,smul_zero]
  have out : N • ((↑(Real.pi * (n*d + F u)) : Real.Angle) - ↑(Real.pi*F u)) = 0 := by
    rw [← Real.Angle.coe_sub,← Real.Angle.natCast_mul_eq_nsmul]
    convert base n using 2
    ring
  constructor
  · change angleSwitch N F a u ↑(Real.pi * (n*d + F u)) ↔ u = a
    simp [angleSwitch,out]
  constructor
  · rintro (eq|h)
    · exact eq.symm ▸ ha.ne'
    · exact h.1
  intro nz
  rcases hu.2.eq_or_lt with h|h
  · exact Or.inl h
  refine Or.inr ⟨nz,?_⟩
  obtain ⟨up,lt⟩ := inside u ⟨lt_of_le_of_ne hu.1 nz.symm,h⟩
  have lower := mul_pos np up
  have upper : N*(F u-G u) < 2 := (mul_lt_mul_of_pos_left lt np).trans_eq period
  have eq : N • ((↑(Real.pi * ((n+1:ℝ)*d + G u)) : Real.Angle) - ↑(Real.pi*F u)) =
      (↑(Real.pi * (((n+1:ℕ):ℝ)*N*d)) : Real.Angle) - ↑(Real.pi*(N*(F u-G u))) := by
    rw [← Real.Angle.coe_sub,← Real.Angle.natCast_mul_eq_nsmul,← Real.Angle.coe_sub]
    congr 1
    push_cast
    ring
  change N • ((↑(Real.pi * ((n+1:ℝ)*d + G u)) : Real.Angle) - ↑(Real.pi*F u)) ≠ 0
  rw [eq,base,zero_sub,neg_ne_zero]
  intro zero
  obtain ⟨k,hk⟩ := Real.Angle.coe_eq_zero_iff.mp zero
  rw [zsmul_eq_mul] at hk
  have ek : 2*(k:ℝ) = N*(F u-G u) := by
    apply mul_left_cancel₀ Real.pi_ne_zero
    linarith
  have kp : (0:ℤ) < k := by exact_mod_cast (show (0:ℝ) < k by linarith)
  have kl : k < (1:ℤ) := by exact_mod_cast (show (k:ℝ) < 1 by linarith)
  omega)

-- Reversing the orientation preserves readability. If the
-- net angle is zero even as a real number, the two readings
-- at a given charge need only be distinct modulo a full turn.
#guard_msgs (drop info) in
#check (show ∀ a F G, readable a F G ↔ readable a (-F) (-G) from by
  have reflect (a : ℝ) (F G : ℝ → ℝ) : readable a F G → readable a (-F) (-G) := by
    rintro ⟨back,hb⟩
    refine ⟨fun u θ => back u (-θ),?_⟩
    intro n u hu
    simp only [Pi.neg_apply,← Real.Angle.coe_neg]
    convert hb n u hu using 4 <;> ring
  intro a F G
  exact ⟨reflect a F G,fun h => by simpa using reflect a (-F) (-G) h⟩)

#guard_msgs (drop info) in
#check (show ∀ a F G, 0 < a → F a = G a → (readable a F G ↔
    ∀ u ∈ Set.Ioo (0:ℝ) a, (↑(Real.pi * F u) : Real.Angle) ≠ ↑(Real.pi * G u)) from by
  intro a F G ha eq
  simp only [readable,eq,sub_self,mul_zero,zero_add]
  constructor
  · rintro ⟨back,hb⟩ u hu e
    obtain ⟨x,y⟩ := hb 0 u (Set.Ioo_subset_Icc_self hu)
    rw [e] at x
    exact hu.2.ne (x.mp (y.mpr hu.1.ne'))
  intro separate
  refine ⟨fun u θ => u = a ∨ (u ≠ 0 ∧ θ ≠ ↑(Real.pi * F u)),?_⟩
  intro _ u hu
  refine ⟨by simp,?_⟩
  constructor
  · rintro (h|h)
    · exact h.symm ▸ ha.ne'
    · exact h.1
  intro nz
  rcases hu.2.eq_or_lt with h|h
  · exact Or.inl h
  exact Or.inr ⟨nz,(separate u ⟨lt_of_le_of_ne hu.1 nz.symm,h⟩).symm⟩)

private def firstReturn (d : ℝ) (N : ℕ) : Prop :=
  (↑(Real.pi * (N*d)) : Real.Angle) = 0 ∧
  ∀ n : ℕ, 0 < n → n < N → (↑(Real.pi * (n*d)) : Real.Angle) ≠ 0

private def periodRule : Prop :=
  ∀ (d : ℝ) (N : ℕ), 0 < d → N*d = 2 → firstReturn d N

#guard_msgs (drop info) in
#check (show periodRule from by
  intro d N diff eq
  constructor
  · rw [eq,mul_comm,Real.Angle.coe_two_pi]
  intro n hn lt hit
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have low := mul_pos np diff
  have high := mul_lt_mul_of_pos_right (show (n:ℝ) < N by exact_mod_cast lt) diff
  obtain ⟨k,hk⟩ := Real.Angle.coe_eq_zero_iff.mp hit
  rw [zsmul_eq_mul] at hk
  have ek : 2*(k:ℝ) = n*d := by
    apply mul_left_cancel₀ Real.pi_ne_zero
    linarith
  have kp : (0:ℤ) < k := by exact_mod_cast (show (0:ℝ) < k by linarith)
  have kl : k < (1:ℤ) := by exact_mod_cast (show (k:ℝ) < 1 by linarith)
  omega)

section
variable (rule : profileRule) (period : periodRule)

-- No lower bound above one survives a change of profiles.
-- With a linear difference of 2/N over the unit interval,
-- each positive N works.
#guard_msgs (drop info) in
#check (show ∀ N : ℕ, 0 < N → firstReturn (2/N) N ∧
    readable 1 (fun u => (2/N)*u) (fun _ => 0) from by
  intro N hn
  have slope : 0 < 2/(N:ℝ) := by positivity
  refine ⟨period _ _ slope (by field_simp),?_⟩
  apply (rule _ _ _ zero_lt_one (by simp) (by fun_prop) (by simpa using slope)).mpr
  simp only [sub_zero,mul_one]
  refine ⟨fun u hu => ⟨mul_pos slope hu.1,?_⟩,N,?_⟩
  · simpa using mul_lt_mul_of_pos_left hu.2 slope
  field_simp)

-- For the wave circuit, the difference u-u² can reach at
-- most 1/4. Beyond u = 1/2 it repeats an earlier value.
#guard_msgs (drop info) in
#check (show ∀ a : ℝ, 0 < a → a < 1 →
    ((∃ back, selects a back) ↔ a ≤ 1/2 ∧ ∃ N : ℕ, 8 ≤ N ∧ N*(a-a^2) = 2) from by
  intro a ha h1
  change readable a (fun u => u) (fun u => u^2) ↔ _
  rw [rule _ _ _ ha (by norm_num) (by fun_prop) (by nlinarith)]
  constructor
  · rintro ⟨inside,N,hit⟩
    have half : a ≤ 1/2 := by
      by_contra! h
      have clash := (inside (1-a) ⟨by linarith,by linarith⟩).2
      nlinarith
    refine ⟨half,N,?_,hit⟩
    have low : (8:ℝ) ≤ N := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (sq_nonneg (a-1/2))]
    exact_mod_cast low
  rintro ⟨half,N,_,hit⟩
  refine ⟨?_,N,hit⟩
  intro u hu
  have diff := mul_pos (sub_pos.mpr hu.2) (show 0 < 1-a-u by linarith [hu.2])
  constructor <;> nlinarith [hu.1,hu.2])

-- Every integer from eight onwards occurs. N is the first
-- return of the direction at the base charge. It counts trips,
-- not the dimension of the store.
#guard_msgs (drop info) in
#check (show ∀ N : ℕ, 8 ≤ N →
    ∃ a : ℝ, 0 < a ∧ a ≤ 1/2 ∧ N*(a-a^2) = 2 ∧
      firstReturn (a-a^2) N from by
  intro N hN
  have large : (8:ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨a,ha,eq⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1/2 by norm_num)
    (show ContinuousOn (fun x : ℝ => N*(x-x^2)) (Set.Icc 0 (1/2)) by fun_prop)
    (show (2:ℝ) ∈ Set.Icc ((N:ℝ)*(0-0^2)) ((N:ℝ)*(1/2-(1/2)^2)) from ⟨by norm_num,by linarith⟩)
  change N*(a-a^2) = 2 at eq
  have pos := lt_of_le_of_ne ha.1 (by intro h; rw [← h] at eq; norm_num at eq)
  exact ⟨a,pos,ha.2,eq,period _ _ (by nlinarith [ha.2]) eq⟩)
end

-- Even perfect charge measurements cannot compensate for a
-- positive uniform angular error allowance on a continuous path.
-- Compare the first return with the second outward leg just
-- above the base charge. At the same u, the error needed to
-- make them look identical tends to zero. No endpoint ambiguity
-- or assumption on the net angle is needed.
#guard_msgs (drop info) in
#check (show ∀ (a : ℝ) (F G : ℝ → ℝ), 0 < a → F 0 = G 0 →
    ContinuousOn (fun u => F u - G u) (Set.Icc 0 a) →
    ∀ ε : ℝ, 0 < ε →
    let d := F a - G a
    ¬ ∃ back : ℝ → Real.Angle → Prop,
      ∀ u ∈ Set.Ioo (0:ℝ) a, ∀ e : ℝ, |e| < ε →
        ¬ back u ↑(Real.pi * (d + F u + e)) ∧ back u ↑(Real.pi * (d + G u + e)) from by
  rintro a F G ha same cont ε he d ⟨back,hb⟩
  obtain ⟨δ,hd,near⟩ := Metric.continuousWithinAt_iff.mp
    (cont 0 (Set.left_mem_Icc.mpr ha.le)) ε he
  obtain ⟨u,hu,lt⟩ := exists_between (lt_min ha hd)
  have inside : u ∈ Set.Ioo (0:ℝ) a := ⟨hu,lt.trans_le (min_le_left _ _)⟩
  have small := near (Set.Ioo_subset_Icc_self inside)
    (show dist u 0 < δ by rw [Real.dist_eq,sub_zero,abs_of_pos hu]; exact lt.trans_le (min_le_right _ _))
  simp only [Real.dist_eq,same,sub_self,sub_zero] at small
  have out := (hb u inside 0 (by simpa using he)).1
  have ret := (hb u inside (F u-G u) small).2
  rw [show d+G u+(F u-G u) = d+F u+0 by ring] at ret
  exact out ret)

-- If the initial direction is arbitrary and hidden from the
-- selector, any interior reading can come from either leg.
#guard_msgs (drop info) in
#check (show ∀ a : ℝ, 0 < a → ¬ ∃ back : ℝ → Real.Angle → Prop,
    ∀ α : Real.Angle, selects a (fun u θ => back u (α+θ)) from by
  rintro a ha ⟨back,h⟩
  have inside : a/2 ∈ Set.Icc (0:ℝ) a := ⟨by linarith,by linarith⟩
  have out := (h (-(outward a 0 (a/2))) 0 _ inside).1
  have ret := (h (-(inward a 0 (a/2))) 0 _ inside).2
  simp only [neg_add_cancel] at out ret
  linarith [out.mp (ret.mpr (by linarith))])

-- Match the selector to the wave trajectories. At the point
-- labelled s on the outward leg the return visits the same
-- charge at r+m-s. Strict increase ensures all intermediate
-- charges occur and only the joins take the endpoint values.
section
variable (step : legRule) (power : ∀ b, quietPower (fun t => charge (pairAt b t)))

#guard_msgs (drop info) in
#check (show ∀ b (r m D : ℝ), r < m → 0 < D →
    (∀ s ∈ Set.Icc r m, 0 < charge (pairAt b s) ∧ charge (pairAt b s) < 2) →
    let E := fun s => charge (pairAt b s)
    let u := fun s => (E s - E r)/D
    let a := u m
    let A := byProfile (turnProfile (E r) D)
    (∀ n : ℕ, portLeg (E r) D false b false r m (outward a n 0) (outward a n a) ∧
      portLeg (E r) D true b true r m (outward a n a) (outward a (n+1) 0)) ∧
    ∀ back, selects a back ↔ ∀ n : ℕ, ∀ s ∈ Set.Icc r m,
      (back (u s) (outward a n 0 + A false (E r) (E s)) ↔ s = m) ∧
      (back (u s) (outward a n a + A true (E m) (E s)) ↔ s ≠ r) from by
  intro b r m D rm hd range E u a A
  have out (n : ℕ) (s : ℝ) :
      outward a n 0 + A false (E r) (E s) = outward a n (u s) := by
    simp only [A,byProfile,turnProfile,Bool.false_eq_true,ite_false,outward,
      ← Real.Angle.coe_sub,← Real.Angle.coe_add]
    congr 1
    unfold u
    ring
  have ret (n : ℕ) (s : ℝ) :
      outward a n a + A true (E m) (E s) = inward a n (u s) := by
    simp only [A,byProfile,turnProfile,ite_true,outward,inward,
      ← Real.Angle.coe_sub,← Real.Angle.coe_add]
    congr 1
    unfold a u
    ring
  have start : u r = 0 := by simp [u]
  constructor
  · intro n
    constructor
    · rw [show outward a n a = _ from (out n m).symm]
      exact step _ _ hd false b false r m _ range
    have finish : outward a (n+1) 0 = outward a n a + A true (E m) (E r) := by
      rw [ret,start,inward,outward]
      push_cast
      congr 1
      ring
    rw [finish]
    have h := step (E r) D hd true b true r m (outward a n a) range
    dsimp only at h
    rw [show traversal true r m r = m by simp [traversal],
      show traversal true r m m = r by simp [traversal]] at h
    exact h
  have de : quietPower E := power b
  have ce : Continuous E := continuous_iff_continuousAt.mpr fun s => (de s).continuousAt
  have mono : StrictMonoOn E (Set.Icc r m) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc r m) ce.continuousOn
    intro s hs
    rw [(de s).deriv]
    obtain ⟨p,h⟩ : 0 < E s ∧ E s < 2 := range s (interior_subset hs)
    nlinarith
  have rise : StrictMonoOn u (Set.Icc r m) := fun _ ht _ hs lt =>
    div_lt_div_of_pos_right (sub_lt_sub_right (mono ht hs lt) _) hd
  have hr := Set.left_mem_Icc.mpr rm.le
  have hm := Set.right_mem_Icc.mpr rm.le
  have top (s) (hs : s ∈ Set.Icc r m) : u s = a ↔ s = m :=
    ⟨fun h => rise.injOn hs hm h,fun h => by rw [h]⟩
  have bottom (s) (hs : s ∈ Set.Icc r m) : u s ≠ 0 ↔ s ≠ r := by
    rw [← start]
    exact not_congr ⟨fun h => rise.injOn hs hr h,fun h => by rw [h]⟩
  intro back
  constructor
  · intro read n s hs
    have inside : u s ∈ Set.Icc (0:ℝ) a :=
      ⟨start ▸ rise.monotoneOn hr hs hs.1,rise.monotoneOn hs hm hs.2⟩
    rw [out,ret,← top s hs,← bottom s hs]
    exact read n _ inside
  intro read n v hv
  obtain ⟨s,hs,rfl⟩ := intermediate_value_Icc rm.le
    (show ContinuousOn u (Set.Icc r m) by unfold u; fun_prop)
    (show v ∈ Set.Icc (u r) (u m) by rw [start]; exact hv)
  rw [top s hs,bottom s hs,← out,← ret]
  exact read n s hs)
end

/-! ### What changes if the controller retains one direction bit?

Keep the preparation sign separate. A step here goes from one
charge endpoint to the next. The whole retains the leg and the
angle. The receiver starts with the correct leg and receives
one event at each arrival, with no angular reading. Between
arrivals the bit stays fixed. Missed or repeated events are
outside this test.
-/

private def legCycle (U V : Real.Angle) : ReversibleWhole (Bool × Real.Angle) :=
  ⟨{ toFun := fun p => (!p.1, p.2 + if p.1 then V else U)
     invFun := fun p => (!p.1, p.2 - if p.1 then U else V)
     left_inv := by rintro ⟨b,θ⟩; cases b <;> simp
     right_inv := by rintro ⟨b,θ⟩; cases b <;> simp }⟩

private def legBit (a : ℝ) : FiniteCut (Bool × Real.Angle) ℝ Bool :=
  ⟨fun p => if p.1 then 0 else a,fun m u => if u = 0 ∨ u = a then !m else m⟩

-- Step lengths U and V are the signed angles of the two legs.
-- There is no restriction on their sum or the initial angle.
#guard_msgs (drop info) in
#check (show ∀ a : ℝ, 0 < a → ∀ U V,
    let W := (legCycle U V).toForwardWhole
    let C := legBit a
    (∀ m k, (cutCount W C m).count k = 0) ∧
    (∀ m k, stepMergedBits W C m k = 0) ∧
    (∀ p k, recordAtF W C p.1 k p = (W.T^[k] p).1) ∧
    (∀ u ∈ Set.Ioc (0:ℝ) a, C.u false u = true ↔ u = a) ∧
    (∀ u ∈ Set.Ico (0:ℝ) a, C.u true u = true ↔ u ≠ 0) ∧
    (∀ (θ : Real.Angle) (n : ℕ), W.T^[2*n] (false,θ) = (false,θ+n • (U+V))) from by
  intro a _ U V W C
  have inv (u : ℝ) : Function.Injective (fun m => C.u m u) := by
    intro x y eq
    by_cases h : u = 0 ∨ u = a <;> simpa [C,legBit,h] using eq
  have advance (p : Bool × Real.Angle) : C.u p.1 (C.obs p) = (W.T p).1 := by
    rcases p with ⟨b,θ⟩
    change C.u b (C.obs (b,θ)) = !b
    cases b <;> simp [C,legBit]
  refine ⟨fun m => sliceInjective_updateCutTime_eq_zero W C inv m,?_,?_,?_,?_,?_⟩
  · intro m k
    exact (stepMergedBits_eq_zero_iff W C m k).mpr fun u _ => (inv u).injOn
  · intro p k
    induction k with
    | zero => rfl
    | succ k ih =>
      change C.u (recordAtF W C p.1 k p) (C.obs (W.T^[k] p)) = _
      rw [ih,advance,Function.iterate_succ_apply']
  · intro u hu
    simp [C,legBit,hu.1.ne']
  · intro u hu
    simp [C,legBit,hu.2.ne]
  intro θ n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,add_comm,Function.iterate_add_apply,ih,add_smul,one_smul]
    change (false,(θ+n • (U+V)+U)+V) = _
    rw [add_assoc,add_assoc])

-- Match each step of the reversible whole to an actual port
-- trajectory, including arbitrary initial store directions.
private def waveCycle (a : ℝ) :=
  legCycle ↑(Real.pi*a) (-↑(Real.pi*a^2))

section
variable (step : legRule)

#guard_msgs (drop info) in
#check (show ∀ b (r m a : ℝ), r < m → 0 < a → charge (pairAt b r) < charge (pairAt b m) →
    (∀ s ∈ Set.Icc r m, 0 < charge (pairAt b s) ∧ charge (pairAt b s) < 2) →
    let q := charge (pairAt b r)
    let p := charge (pairAt b m)
    ∃ D : ℝ, 0 < D ∧ (p-q)/D = a ∧ ∀ z : Bool × Real.Angle,
      portLeg q D z.1 b z.1 r m z.2 ((waveCycle a).T z).2 from by
  intro b r m a _ ha rise range q p
  let D := (p-q)/a
  have pos : 0 < D := div_pos (sub_pos.mpr rise) ha
  have eq : (p-q)/D = a := by rw [div_eq_iff pos.ne']; unfold D; field_simp
  refine ⟨D,pos,eq,?_⟩
  rintro ⟨back,θ⟩
  have h := step q D pos back b back r m θ range
  have base (i) : turnProfile q D i q = 0 := by cases i <;> simp [turnProfile]
  have first : turnProfile q D false p = ↑(Real.pi*a) := by simp [turnProfile,eq]
  have second : turnProfile q D true p = ↑(Real.pi*a^2) := by simp [turnProfile,eq]
  cases back
  · change portLeg q D false b false r m θ (θ + (turnProfile q D false p -
      turnProfile q D false q)) at h
    rw [base,first,sub_zero] at h
    exact h
  · dsimp only at h
    rw [show traversal true r m r = m by simp [traversal],
      show traversal true r m m = r by simp [traversal]] at h
    change portLeg q D true b true r m θ (θ + (turnProfile q D true q -
      turnProfile q D true p)) at h
    rw [base,second,zero_sub] at h
    exact h)
end

-- A setting in the first half of the charge range whose
-- direction never returns. Its gain per trip in units of π
-- is (√2 - 1)/2.
private def irrationalTurn := 1 - Real.sqrt 2 / 2

#guard_msgs (drop info) in
#check (show let a := irrationalTurn
    0 < a ∧ a < 1/2 ∧ ∀ n : ℕ, 0 < n → outward a n 0 ≠ 0 from by
  intro a
  have sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have sp := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)
  have eq : a-a^2 = (Real.sqrt 2-1)/2 := by unfold a irrationalTurn; nlinarith
  refine ⟨by unfold a irrationalTurn; nlinarith,by unfold a irrationalTurn; nlinarith,?_⟩
  intro n hn hit
  rw [outward,add_zero,eq] at hit
  obtain ⟨k,hk⟩ := Real.Angle.coe_eq_zero_iff.mp hit
  rw [zsmul_eq_mul] at hk
  have ek : 2*(k:ℝ) = n*((Real.sqrt 2-1)/2) := by
    apply mul_left_cancel₀ Real.pi_ne_zero
    linarith
  apply irrational_sqrt_two.ne_rational (4*k+n) n
  push_cast
  rw [eq_div_iff (by positivity)]
  linarith)

-- The same wave circuit fails the memoryless test but has a
-- two-state direction record. From every initial angle, the
-- full state differs after any positive number of round trips.
section
variable (bounds : 0 < irrationalTurn ∧ irrationalTurn < 1/2 ∧
    ∀ n : ℕ, 0 < n → outward irrationalTurn n 0 ≠ 0)
  (criterion : ∀ a : ℝ, 0 < a → a < 1 →
    ((∃ back, selects a back) ↔ a ≤ 1/2 ∧ ∃ N : ℕ, 8 ≤ N ∧ N*(a-a^2) = 2))
  (iterate : ∀ (θ : Real.Angle) (n : ℕ),
    (waveCycle irrationalTurn).toForwardWhole.T^[2*n] (false,θ) =
    (false,θ+n • ((↑(Real.pi*irrationalTurn) : Real.Angle) + -↑(Real.pi*irrationalTurn^2))))

#guard_msgs (drop info) in
#check (show (¬∃ back, selects irrationalTurn back) ∧
    ∀ θ : Real.Angle, ∀ n : ℕ, 0 < n →
      (waveCycle irrationalTurn).toForwardWhole.T^[2*n] (false,θ) ≠ (false,θ) from by
  obtain ⟨pos,half,never⟩ := bounds
  constructor
  · intro read
    obtain ⟨_,N,large,hit⟩ := (criterion _ pos (by linarith)).mp read
    apply never N (by omega)
    rw [outward,hit,add_zero,mul_comm,Real.Angle.coe_two_pi]
  intro θ n hn eq
  rw [iterate,Prod.mk.injEq,add_eq_left] at eq
  apply never n hn
  have h := eq.2
  rw [← sub_eq_add_neg,← Real.Angle.coe_sub,← Real.Angle.natCast_mul_eq_nsmul] at h
  rw [outward]
  convert h using 2
  ring)
end

/-! ### Repeated reports of one arrival

Let each report name the current endpoint. The two endpoints
alternate on actual travel, but the same endpoint can be
reported again before any travel. No arrivals are skipped.
Allow every such schedule, with no bound on repeats. The
schedule is extra input. A report step need not be a wave leg.

The whole keeps the two-sided schedule. A change of endpoint
runs exactly one previous wave step. A duplicate leaves both
the leg and the angle alone. The comparison below is over the
allowed histories at a fixed report index, with no distribution
assumed for the schedules.
-/

open Unification.RegistrationCore.HorizonCollapse

private abbrev Reports := (ℤ → Bool) × Real.Angle

private def atEndpoint (z : Reports) : Bool × Real.Angle := (z.1 (-1),z.2)

private def reportTurn (a : ℝ) (w : ℤ → Bool) : Real.Angle :=
  if w (-1) = w 0 then 0 else if w (-1) then -↑(Real.pi*a^2) else ↑(Real.pi*a)

private def reports (a : ℝ) : ReversibleWhole Reports :=
  ⟨{ toFun := fun z => (inflow z.1,z.2 + reportTurn a z.1)
     invFun := fun z => (inflow.symm z.1,z.2 - reportTurn a (inflow.symm z.1))
     left_inv := by rintro ⟨w,θ⟩; simp
     right_inv := by rintro ⟨w,θ⟩; simp }⟩

#guard_msgs (drop info) in
#check (show ∀ a : ℝ, ∀ z : Reports,
    atEndpoint ((reports a).T z) =
      if z.1 (-1) = z.1 0 then atEndpoint z else (waveCycle a).T (atEndpoint z) from by
  rintro a ⟨w,θ⟩
  change (w (-1+1),θ + reportTurn a w) =
    if w (-1) = w 0 then (w (-1),θ) else
      (!w (-1),θ + if w (-1) then -↑(Real.pi*a^2) else ↑(Real.pi*a))
  rw [neg_add_cancel]
  unfold reportTurn
  cases w (-1) <;> cases w 0 <;> simp)

-- Endpoint alone and endpoint with an extra tag both store
-- exactly the next leg. A tag may distinguish a repeat from a
-- new arrival. The update stores only the endpoint in either case.
private def tagged {T : Type} (tag : Bool → Bool → T) : FiniteCut Reports (Bool × T) Bool :=
  ⟨fun z => (z.1 0, tag (z.1 (-1)) (z.1 0)),fun _ o => o.1⟩

private def distinguishes {T : Type} (tag : Bool → Bool → T) : Prop :=
  ∀ c, tag false c ≠ tag true c

private def currentRecord {T : Type} (tag : Bool → Bool → T) (a : ℝ) : Prop :=
  let W := (reports a).toForwardWhole
  ∀ m k z, recordAtF W (tagged tag) m (k+1) z = (atEndpoint (W.T^[k+1] z)).1

#guard_msgs (drop info) in
#check (show ∀ {T} (tag : Bool → Bool → T) a, currentRecord tag a from by
  intro T tag a
  unfold currentRecord
  intro W m k z
  rw [Function.iterate_succ_apply']
  change (W.T^[k] z).1 0 = (W.T^[k] z).1 (-1+1)
  rw [neg_add_cancel])

section
variable {T : Type} (tag : Bool → Bool → T) (a : ℝ) (tracks : currentRecord tag a)

-- At every step after the first, the compatible old records
-- are precisely the previous endpoints that fit the report.
private def tagCompat {T : Type} (f : Bool → Bool → T) (a : ℝ) : Prop :=
  ∀ m k c t b, b ∈ compatibleMem (reports a).toForwardWhole (tagged f) m (k+1) (c,t) ↔
    f b c = t

#guard_msgs (drop info) in
#check (show tagCompat tag a from by
  intro m k c t b
  rw [mem_compatibleMem]
  constructor
  · rintro ⟨z,rfl,h⟩
    rw [tracks]
    simp only [tagged,Prod.mk.injEq] at h
    rw [← h.1]
    exact h.2
  intro e
  let w : ℤ → Bool := fun i => if i = 0 then c else b
  have onto := (reports a).T.surjective.iterate (k+1)
  obtain ⟨z,hz⟩ := onto (w,0)
  change (reports a).toForwardWhole.T^[k+1] z = (w,0) at hz
  refine ⟨z,?_,?_⟩
  · rw [tracks,hz]
    simp [atEndpoint,w]
  · rw [hz]
    simp [tagged,w,e])
end

section
variable {T : Type} (tag : Bool → Bool → T) (a : ℝ) (fit : tagCompat tag a)

-- Both receivers overwrite. The count takes the largest merge
-- across compatible histories at the same report index. Ambiguity
-- at just one of the endpoints suffices to attain a full bit.
open scoped Classical in
#guard_msgs (drop info) in
#check (show ∀ m n, (cutCount (reports a).toForwardWhole (tagged tag) m).count (n+1) =
    if distinguishes tag then 0 else (n:ℝ) from by
  intro m n
  let W := (reports a).toForwardWhole
  let C := tagged tag
  rw [ExchangeSpace.count_eq_sum,Finset.sum_range_succ',ExchangeSpace.stepMergedBits_zero_eq_zero,add_zero]
  split
  · rename_i good
    apply Finset.sum_eq_zero
    intro k _
    apply (stepMergedBits_eq_zero_iff W C m (k+1)).mpr
    rintro ⟨c,t⟩ _ b hb d hd _
    have eq := ((fit m k c t b).mp hb).trans ((fit m k c t d).mp hd).symm
    cases b <;> cases d <;> first | rfl | exact False.elim (good c eq) | exact False.elim (good c eq.symm)
  rename_i bad
  unfold distinguishes at bad
  push Not at bad
  obtain ⟨c,hc⟩ := bad
  let o := (c,tag true c)
  have each (k : ℕ) : stepMergedBits W C m (k+1) = 1 := by
    have mem : compatibleMem W C m (k+1) o = Finset.univ := by
      ext b
      change b ∈ compatibleMem _ _ _ _ (c,tag true c) ↔ _
      rw [fit,iff_true_intro (Finset.mem_univ b),iff_true]
      cases b
      · exact hc
      · rfl
    have post : postUpdateMem W C m (k+1) o = {c} := by
      rw [postUpdateMem_eq,mem]
      ext b
      simp [C,tagged,o,eq_comm]
    have full : stepMergedBitsAt W C m (k+1) o = 1 := by
      unfold stepMergedBitsAt
      rw [post,mem]
      simp
    have realObs : o ∈ realizedObs W C (k+1) := by
      obtain ⟨z,_,hz⟩ := (mem_compatibleMem W C m (k+1) o true).mp (by simp [mem])
      exact ⟨z,hz⟩
    exact le_antisymm (by simpa using stepMergedBits_le_logb_card W C m (k+1))
      (full.ge.trans (stepMergedBitsAt_le_stepMergedBits W C m (k+1) realObs))
  change (∑ k ∈ Finset.range n, stepMergedBits W C m (k+1)) = _
  simp [each])
end

-- A single change flag works. The original unconditional toggle
-- gets the wrong leg if fired again at the same endpoint.
#guard_msgs (drop info) in
#check (show distinguishes (fun b c => xor b c) ∧
    ¬ distinguishes (fun _ _ => ()) ∧
    ∀ a : ℝ, ∀ b : Bool, (legBit a).u b (if b then a else 0) ≠ b from by
  refine ⟨?_,fun h => h false rfl,?_⟩
  · intro c; cases c <;> decide
  intro a b
  cases b <;> simp [legBit])

-- Apply the horizon theorem to the very same whole. For an
-- untagged endpoint, unrestricted repetition allows either next
-- report after any finite prefix. Retaining auxiliary states can
-- postpone the count only up to the capacity of the receiver.
section
variable {M : Type} [Fintype M] [DecidableEq M] (a : ℝ)
  (C : FiniteCut Reports Bool M) (obs : ∀ z, C.obs z = z.1 0) (keepLast : KeepsLatest C)

#guard_msgs (drop info) in
#check (show ∀ m (n : ℕ), (n:ℝ) - Real.logb 2 (Fintype.card M) ≤
    (cutCount (reports a).toForwardWhole C m).count n from by
  intro m n
  let W := (reports a).toForwardWhole
  have shift (k : ℕ) (z : Reports) : (W.T^[k] z).1 = inflowWhole.T^[k] z.1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      change inflowWhole.T (W.T^[k] z).1 = _
      rw [ih]
  have read (k : ℕ) (z : Reports) : C.obs (W.T^[k] z) = z.1 k := by
    rw [obs,shift,inflow_iterate,zero_add]
  have fresh : FreshInflow W C m := by
    intro k z y
    refine ⟨(fun i => if i < k then z.1 i else y.1 i,z.2),?_,by simp [read]⟩
    unfold recordAtF
    congr 1
    funext j
    simp [historyF,read,show (↑j.val:ℤ) < k by exact_mod_cast j.isLt]
  have both (k : ℕ) : obsAt W C k = Finset.univ := by
    ext b
    simp only [obsAt,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    exact ⟨(fun _ => b,0),read k _⟩
  have bound := forced_count_ge fresh keepLast n
  simpa [both] using bound)
end

/-! ### Generating the tag at the receiver

The receiver has only the current report and its previous bit.
It can send a tag out as it writes the new endpoint. After the
first report this gives exactly the tagged observation above.
The first report has no such guarantee for an arbitrary blank.

For lossless transmission the two possible old bits must give
different tags at each fixed endpoint. If the tag itself must
also give repeats the same name at both endpoints, a binary tag
is forced up to swapping its labels. Just copying the old bit is
lossless too, but needs the endpoint to interpret it.
-/

private def sendTag {T : Type} (tag : Bool → Bool → T) (p : Bool × Bool) :=
  (p.2,tag p.1 p.2)

#guard_msgs (drop info) in
#check (show ∀ {T} (tag : Bool → Bool → T),
    Function.Injective (sendTag tag) ↔ distinguishes tag from by
  intro T tag
  constructor
  · intro inj c h
    have e := inj (show sendTag tag (false,c) = sendTag tag (true,c) by simp [sendTag,h])
    simp at e
  intro good
  rintro ⟨b,c⟩ ⟨d,f⟩ eq
  obtain ⟨rfl,h⟩ := Prod.mk.inj eq
  cases b <;> cases d <;> first | rfl | exact False.elim (good _ h) | exact False.elim (good _ h.symm))

#guard_msgs (drop info) in
#check (show ∀ tag : Bool → Bool → Bool,
    distinguishes tag ∧ tag false false = tag true true ↔
      ∃ r : Bool, ∀ b c, tag b c = xor (xor b c) r from by
  intro tag
  constructor
  · rintro ⟨good,same⟩
    refine ⟨tag false false,?_⟩
    have off : ∀ a b : Bool, a ≠ b → a = !b := by decide
    have left := off _ _ (good false).symm
    have right := off _ _ ((good true).trans_eq same.symm)
    intro b c
    cases b <;> cases c <;> simp [left,right,← same]
  rintro ⟨r,h⟩
  constructor
  · intro c; cases c <;> simp [h]
  simp [h])

section
variable (a : ℝ) (tracksBare : currentRecord (fun _ _ => ()) a)

#guard_msgs (drop info) in
#check (show ∀ {T} (tag : Bool → Bool → T) m k z,
    let W := (reports a).toForwardWhole
    let C := tagged (fun _ _ => ())
    let old := recordAtF W C m (k+1) z
    let now := C.obs (W.T^[k+1] z)
    sendTag tag (old,now.1) = (tagged tag).obs (W.T^[k+1] z) ∧
      (sendTag tag (old,now.1)).1 = C.u old now from by
  intro T tag m k z W C old now
  unfold old
  rw [tracksBare]
  exact ⟨rfl,rfl⟩)
end

-- Fix the last endpoint c. Read the other n reports newest
-- first. Each tag links the next older report to its successor.
-- No tag from the initial blank is needed.
private def sent (tag : Bool → Bool → Bool) :
    (n : ℕ) → Bool → (Fin n → Bool) → (Fin n → Bool)
  | 0, _, w => w
  | n+1, c, w => Fin.cons (sendTag tag (w 0,c)).2 (sent tag n (w 0) (Fin.tail w))

section
variable (tag : Bool → Bool → Bool) (inj : Function.Injective (sendTag tag))

#guard_msgs (drop info) in
#check (show ∀ n c, Function.Bijective (sent tag n c) from by
  intro n
  induction n with
  | zero => intro _; exact Function.bijective_id
  | succ n ih =>
    intro c
    apply Finite.injective_iff_bijective.mp
    intro w v eq
    have head : tag (w 0) c = tag (v 0) c := by
      simpa only [sent,Fin.cons_zero,sendTag] using congrFun eq 0
    have old : w 0 = v 0 := congrArg Prod.fst
      (inj (show sendTag tag (w 0,c) = sendTag tag (v 0,c) from Prod.ext rfl head))
    have tail : Fin.tail w = Fin.tail v := by
      apply (ih (v 0)).injective
      funext i
      simpa only [sent,Fin.cons_succ,old] using congrFun eq i.succ
    exact (Fin.cons_self_tail w).symm.trans (by rw [old,tail,Fin.cons_self_tail]))
end

-- Even if the decoder knows c, a separate store that can
-- recover every history without access to the original schedule
-- needs at least 2^n states. The output above attains this size.
#guard_msgs (drop info) in
#check (show ∀ tag n c, Function.Bijective (sent tag n c) → ∀ {R : Type} [Fintype R],
    (∃ write : (Fin n → Bool) → R, Function.Injective (write ∘ sent tag n c)) ↔
      2^n ≤ Fintype.card R from by
  intro tag n c bij R inst
  constructor
  · rintro ⟨_,h⟩
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ h
  intro bound
  obtain ⟨f⟩ : Nonempty ((Fin n → Bool) ↪ R) :=
    Function.Embedding.nonempty_iff_card_le.mpr (by simpa [Fintype.card_fun] using bound)
  exact ⟨f,f.injective.comp bij.injective⟩)

/-! ### Discarding the tag

Suppose only the new endpoint is left available. The process
then implements the bare overwrite. On either endpoint after
the first report the implementation contract takes a uniform
mixture of the two compatible old bits. Its minimum heat is
one bit's cost on either branch. With the tag as additional
side information, the contract instead permits zero heat on
each realised branch.

These are alternative descriptions of the receiver boundary.
Do not add their costs. No erasure of the whole schedule, no
thermal distribution of wave histories and no microscopic
mechanism for resetting a physical wire are assumed.
-/

section
variable (a : ℝ) (bareFit : tagCompat (fun _ _ => ()) a)
  (tag : Bool → Bool → Bool) (fit : tagCompat tag a) (good : distinguishes tag)

#guard_msgs (drop info) in
#check (show ∀ (bath : ThermalBath) m k c,
    let W := (reports a).toForwardWhole
    let C := tagged (fun _ _ => ())
    let D := tagged tag
    (∀ Q : ℝ, (∃ p : ThermodynamicProcess (Ω := Bool) bath,
      Implements W C m (k+1) (c,()) p ∧ p.heat ≤ Q) ↔ bath.kT * Real.log 2 ≤ Q) ∧
    (∀ old, ∃ p : ThermodynamicProcess (Ω := Bool) bath,
      Implements W D m (k+1) (c,tag old c) p ∧ p.heat = 0) from by
  intro bath m k c W C D
  constructor
  · intro Q
    have mem : compatibleMem W C m (k+1) (c,()) = Finset.univ := by
      ext b
      rw [bareFit]
      simp
    have post : postUpdateMem W C m (k+1) (c,()) = {c} := by
      rw [postUpdateMem_eq,mem]
      ext b
      simp [C,tagged,eq_comm]
    constructor
    · rintro ⟨p,hp,hq⟩
      have h := collapse_heat_ge W C m (k+1) (c,()) p hp
      exact le_trans (by simpa [stepMergedBitsAt,post,mem] using h) hq
    intro hq
    have ha : (compatibleMem W C m (k+1) (c,())).Nonempty := mem.symm ▸ Finset.univ_nonempty
    let U := ProbDist.uniformOn _ ha
    let V := pushDist (fun b => C.u b (c,())) U
    have hu : shannonEntropy U = Real.log 2 := by
      unfold U
      rw [shannonEntropy_uniformOn,mem]
      simp
    refine ⟨⟨U, V, bath.kT * Real.log 2, ?_⟩, ⟨ha,rfl,rfl⟩, hq⟩
    apply second_law_of_heat_ge_entropy_drop
    rw [hu]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (shannonEntropy_nonneg V)) bath.kT_pos.le
  intro old
  let t := tag old c
  have ha : (compatibleMem W D m (k+1) (c,t)).Nonempty :=
    ⟨old,(fit m k c t old).mpr rfl⟩
  apply (collapse_free_iff bath W D m (k+1) (c,t) ha).mpr
  intro b hb d hd _
  have eq := ((fit m k c t b).mp hb).trans ((fit m k c t d).mp hd).symm
  cases b <;> cases d <;> first | rfl | exact False.elim (good c eq) | exact False.elim (good c eq.symm))
end

/-! ### How much of the report history survives in the wave?

Fix the initial endpoint and store angle. A change runs a leg.
A repeat takes no wave step. Consequently the endpoint and
angle depend on the number of changes, even when the reports
are arbitrarily interleaved. The schedule remains in the whole.
-/

private def arrivals (n : ℕ) (z : Reports) :=
  (Finset.range n).filter fun i : ℕ => z.1 (-1+i) ≠ z.1 i

private def projected (a : ℝ) (n : ℕ) (z : Reports) :=
  atEndpoint ((reports a).T^[n] z)

private def runsByCount (a : ℝ) : Prop :=
  ∀ n z, projected a n z = (waveCycle a).T^[(arrivals n z).card] (atEndpoint z)

section
variable (a : ℝ) (step : ∀ z : Reports, atEndpoint ((reports a).T z) =
  if z.1 (-1) = z.1 0 then atEndpoint z else (waveCycle a).T (atEndpoint z))

#guard_msgs (drop info) in
#check (show runsByCount a from by
  intro n z
  have shift (k : ℕ) : ((reports a).T^[k] z).1 = inflowWhole.T^[k] z.1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      change inflowWhole.T ((reports a).T^[k] z).1 = _
      rw [ih]
  unfold projected arrivals
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',step,shift,inflow_iterate,inflow_iterate,zero_add,
      Finset.range_add_one,Finset.filter_insert]
    have fresh : n ∉ (Finset.range n).filter (fun i : ℕ => z.1 (-1+i) ≠ z.1 i) := by simp
    by_cases h : z.1 (-1+n) = z.1 n
    · rw [ite_eq_left h,ite_eq_right (not_not.mpr h),ih]
    rw [ite_eq_right h,ite_eq_left h,Finset.card_insert_of_notMem fresh,Function.iterate_succ_apply',ih])
end

-- Conversely every choice of change positions is realised by
-- some schedule. The position 0 compares the first report with
-- the known initial endpoint, here false.
private def sideAfter (s : Finset ℕ) : ℕ → Bool
  | 0 => false
  | k+1 => if k ∈ s then !sideAfter s k else sideAfter s k

private def schedule (θ : Real.Angle) (s : Finset ℕ) : Reports :=
  (fun i => sideAfter s (i+1).toNat,θ)

#guard_msgs (drop info) in
#check (show ∀ θ n s, s ⊆ Finset.range n →
    atEndpoint (schedule θ s) = (false,θ) ∧ arrivals n (schedule θ s) = s from by
  intro θ n s hs
  refine ⟨rfl,?_⟩
  ext i
  rw [arrivals,Finset.mem_filter]
  change i ∈ Finset.range n ∧ sideAfter s (-1+(i:ℤ)+1).toNat ≠
    sideAfter s ((i:ℤ)+1).toNat ↔ i ∈ s
  rw [show (-1+(i:ℤ)+1).toNat = i by omega,show ((i:ℤ)+1).toNat = i+1 by omega,sideAfter]
  by_cases h : i ∈ s
  · rw [ite_eq_left h]
    exact ⟨fun _ => h,fun _ => ⟨hs h,by cases sideAfter s i <;> decide⟩⟩
  simp [h])

-- If no positive number of round trips returns the wave to
-- its start, the projection identifies the exact number of legs.
-- This uses perfect angle resolution and a fixed initial state.
private def resolves (a : ℝ) (θ : Real.Angle) : Prop :=
  Function.Injective fun k : ℕ => (waveCycle a).T^[k] (false,θ)

section
variable (a : ℝ) (never : ∀ θ : Real.Angle, ∀ n : ℕ, 0 < n →
  (waveCycle a).toForwardWhole.T^[2*n] (false,θ) ≠ (false,θ))

#guard_msgs (drop info) in
#check (show ∀ θ, resolves a θ from by
  intro θ
  let T := (waveCycle a).T
  let p := (false,θ)
  have diff (i j : ℕ) (lt : i < j) : T^[i] p ≠ T^[j] p := by
    intro eq
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lt.le
    rw [Function.iterate_add_apply] at eq
    have once := (T.injective.iterate i) eq
    apply never θ d (by omega)
    change T^[2*d] p = p
    rw [two_mul,Function.iterate_add_apply,← once,← once]
  intro i j eq
  exact le_antisymm (le_of_not_gt fun h => diff j i h eq.symm) (le_of_not_gt fun h => diff i j h eq))
end

-- Give a decoder the exact final endpoint and angle. Its
-- additional record may depend on the whole change pattern
-- within the n reports. It has no access to the source during
-- decoding. This tests storage capacity at a fixed horizon,
-- without requiring a single online update for all horizons.
private def recoversArrivals (a : ℝ) (θ : Real.Angle) (n : ℕ) (R : Type) : Prop :=
  ∃ write : Finset ℕ → R, ∀ z w : Reports,
    atEndpoint z = (false,θ) → atEndpoint w = (false,θ) →
    projected a n z = projected a n w →
    write (arrivals n z) = write (arrivals n w) → arrivals n z = arrivals n w

section
variable (a : ℝ) (θ : Real.Angle) (run : runsByCount a)
  (realise : ∀ θ n s, s ⊆ Finset.range n →
    atEndpoint (schedule θ s) = (false,θ) ∧ arrivals n (schedule θ s) = s)

-- For any turn setting, all schedules with k changes share one
-- final state. The largest such family occurs at k = floor(n/2).
#guard_msgs (drop info) in
#check (show ∀ n {R : Type} [Fintype R], recoversArrivals a θ n R →
    n.choose (n/2) ≤ Fintype.card R from by
  rintro n R inst ⟨write,read⟩
  let G := (Finset.range n).powersetCard (n/2)
  have inj : Function.Injective (fun s : ↥G => write s.val) := by
    rintro ⟨s,hs⟩ ⟨t,ht⟩ eq
    obtain ⟨sub,cs⟩ := Finset.mem_powersetCard.mp hs
    obtain ⟨sub',ct⟩ := Finset.mem_powersetCard.mp ht
    obtain ⟨p,h⟩ := realise θ n s sub
    obtain ⟨q,g⟩ := realise θ n t sub'
    have same := read _ _ p q (by rw [run,run,p,q,h,g,cs,ct]) (by rw [h,g]; exact eq)
    exact Subtype.ext (h.symm.trans (same.trans g))
  simpa [G,Finset.card_powersetCard] using Fintype.card_le_of_injective _ inj)
end

section
variable (a : ℝ) (θ : Real.Angle) (run : runsByCount a) (exactLegs : resolves a θ)

-- At an aperiodic setting the wave tells the decoder which
-- family to use. The same storage states can therefore be reused
-- for different numbers of changes.
#guard_msgs (drop info) in
#check (show ∀ n {R : Type} [Fintype R], n.choose (n/2) ≤ Fintype.card R →
    recoversArrivals a θ n R from by
  intro n R inst enough
  let G (k : ℕ) := (Finset.range n).powersetCard k
  have fits (k : ℕ) : Nonempty (↥(G k) ↪ R) := by
    apply Function.Embedding.nonempty_iff_card_le.mpr
    simpa [G,Finset.card_powersetCard] using (Nat.choose_le_middle k n).trans enough
  let enc (k : ℕ) := Classical.choice (fits k)
  let write (s : Finset ℕ) := if h : s ⊆ Finset.range n then
      enc s.card ⟨s,Finset.mem_powersetCard.mpr ⟨h,rfl⟩⟩
    else enc 0 ⟨∅,by simp [G]⟩
  have code (k : ℕ) (s : Finset ℕ) (h : s ⊆ Finset.range n) (c : s.card = k) :
      write s = enc k ⟨s,Finset.mem_powersetCard.mpr ⟨h,c⟩⟩ := by
    subst k
    simp [write,h]
  refine ⟨write,?_⟩
  intro z w hz hw state same
  rw [run,run,hz,hw] at state
  have count : (arrivals n z).card = (arrivals n w).card := exactLegs state
  have sub (x : Reports) : arrivals n x ⊆ Finset.range n := Finset.filter_subset _ _
  rw [code _ _ (sub z) count,code _ _ (sub w) rfl] at same
  exact congrArg Subtype.val ((enc _).injective same))
end

-- Even watching every subsequent endpoint and angle cannot
-- recover whether the second report was a repeat. Start at
-- false. The first two reports are true,true or false,true,
-- then the same arbitrary continuation, including further legs.
private def delayed (θ : Real.Angle) (u : ℤ → Bool) (first : Bool) : Reports :=
  (fun i => if i < 0 then false else if i = 0 then first else if i = 1 then true else u i,θ)

section
variable (a : ℝ) (run : runsByCount a)

#guard_msgs (drop info) in
#check (show ∀ θ u,
    let start := delayed θ u
    (∀ b, atEndpoint (start b) = (false,θ) ∧ (start b).1 0 = b ∧ (start b).1 1 = true) ∧
    (∀ i : ℤ, 2 ≤ i → ∀ b, (start b).1 i = u i) ∧
    (∀ j, projected a (2+j) (start true) = projected a (2+j) (start false)) from by
  intro θ u start
  have init (b) : atEndpoint (start b) = (false,θ) := rfl
  refine ⟨fun b => ⟨init b,rfl,rfl⟩,?_,?_⟩
  · intro i hi b
    simp [start,delayed,show ¬i < 0 by omega,show i ≠ 0 by omega,show i ≠ 1 by omega]
  intro j
  rw [run,run,init,init]
  suffices count : (arrivals (2+j) (start true)).card = (arrivals (2+j) (start false)).card by
    rw [count]
  have next (n : ℕ) (b) : (arrivals (n+1) (start b)).card =
      (arrivals n (start b)).card + if (start b).1 (-1+n) = (start b).1 n then 0 else 1 := by
    unfold arrivals
    rw [Finset.range_add_one,Finset.filter_insert]
    have fresh : n ∉ (Finset.range n).filter (fun i : ℕ => (start b).1 (-1+i) ≠ (start b).1 i) :=
      by simp
    split_ifs <;> first | contradiction | simp [Finset.card_insert_of_notMem fresh]
  induction j with
  | zero =>
    change (arrivals (1+1) (start true)).card = (arrivals (1+1) (start false)).card
    rw [next,next,show (1:ℕ) = 0+1 by rfl,next,next]
    simp [arrivals,start,delayed]
  | succ j ih =>
    rw [← Nat.add_assoc,next,next,ih]
    have agree (i : ℤ) (hi : 0 < i) : (start true).1 i = (start false).1 i := by
      simp [start,delayed,hi.ne']
    rw [agree _ (by omega),agree _ (by omega)])
end

/-! ### Can a fixed receiver write the record as reports arrive?

The previous encoding used a whole set of positions. Instead
store the ages of past changes, measured in subsequent reports.
Each report increments every age and adds age zero only for an
arrival. No report index enters this operation. The decoder
knows the length of the requested prefix, so it can also
recover any initial string of repeats.
-/

private def ages (n : ℕ) (s : Finset ℕ) := s.image (fun i => n-1-i)

private def ageStep (b c : Bool) (s : Finset ℕ) :=
  if b = c then s.image Nat.succ else insert 0 (s.image Nat.succ)

#guard_msgs (drop info) in
#check (show ∀ n s, s ⊆ Finset.range n →
    ages n s ⊆ Finset.range n ∧ (ages n s).card = s.card ∧ ages n (ages n s) = s from by
  intro n s hs
  have lt (i) (hi : i ∈ s) := Finset.mem_range.mp (hs hi)
  refine ⟨?_,Finset.card_image_of_injOn ?_,?_⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (by have := lt i hi; omega)
  · intro i hi j hj eq
    change n-1-i = n-1-j at eq
    have := lt i hi
    have := lt j hj
    omega
  unfold ages
  rw [Finset.image_image]
  have h : Set.EqOn ((fun i => n-1-i) ∘ (fun i => n-1-i)) id (s : Set ℕ) := by
    intro i hi
    change n-1-(n-1-i) = i
    have := lt i hi
    omega
  rw [Finset.image_congr h,Finset.image_id])

#guard_msgs (drop info) in
#check (show ∀ n z, ages (n+1) (arrivals (n+1) z) =
    ageStep (z.1 (-1+n)) (z.1 n) (ages n (arrivals n z)) from by
  intro n z
  have shift : ages (n+1) (arrivals n z) = (ages n (arrivals n z)).image Nat.succ := by
    unfold ages
    rw [Finset.image_image]
    apply Finset.image_congr
    intro i hi
    have lt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    change n+1-1-i = (n-1-i).succ
    omega
  rw [ageStep,← shift]
  unfold ages arrivals
  rw [Finset.range_add_one,Finset.filter_insert]
  split_ifs <;> first | contradiction | rfl | simp [Finset.image_insert])

#guard_msgs (drop info) in
#check (show ∀ b c, Function.Injective (ageStep b c) ∧
    ∀ n s, s ⊆ Finset.range n →
      ageStep b c s ⊆ Finset.range (n+1) ∧
      (ageStep b c s).card = s.card + if b = c then 0 else 1 from by
  intro b c
  have see (i : ℕ) (s) : i+1 ∈ ageStep b c s ↔ i ∈ s := by
    by_cases h : b = c <;> simp [ageStep,h]
  constructor
  · intro s t same
    ext i
    rw [← see i s,← see i t,same]
  intro n s sub
  constructor
  · intro i hi
    cases i with
    | zero => simp
    | succ i =>
      have lt := Finset.mem_range.mp (sub ((see i s).mp hi))
      exact Finset.mem_range.mpr (Nat.succ_lt_succ lt)
  have size := Finset.card_image_of_injective s Nat.succ_injective
  by_cases h : b = c <;> simp [ageStep,h,size])

-- If the wave resolves the number of changes, the record
-- may reuse a state for sets of different sizes. Any successful
-- encoding above must separate sets of the same size.
private def withinCount {R : Type} (N : ℕ) (write : Finset ℕ → R) : Prop :=
  ∀ s t, s ⊆ Finset.range N → t ⊆ Finset.range N → s.card = t.card → write s = write t → s = t

section
variable {R : Type} (a : ℝ) (θ : Real.Angle) (run : runsByCount a)
  (realise : ∀ θ n s, s ⊆ Finset.range n →
    atEndpoint (schedule θ s) = (false,θ) ∧ arrivals n (schedule θ s) = s)

#guard_msgs (drop info) in
#check (show ∀ N, recoversArrivals a θ N R → ∃ write : Finset ℕ → R, withinCount N write from by
  rintro N ⟨write,read⟩
  refine ⟨write,?_⟩
  intro s t hs ht card eq
  obtain ⟨p,h⟩ := realise θ N s hs
  obtain ⟨q,g⟩ := realise θ N t ht
  have same := read _ _ p q (by rw [run,run,p,q,h,g,card]) (by rw [h,g]; exact eq)
  exact h.symm.trans (same.trans g))
end

-- Extend each required update to a permutation of the whole
-- memory. The wave gives the count k before this report. Only
-- sets of k ages below N need to be updated at that count.
private abbrev Control (R : Type) := (Bool × Real.Angle) → Bool → Equiv.Perm R

private def advancesAges {R : Type} (a : ℝ) (θ : Real.Angle) (N : ℕ)
    (write : Finset ℕ → R) (u : Control R) : Prop :=
  ∀ s, s ⊆ Finset.range N → ∀ c,
    let p := (waveCycle a).T^[s.card] (false,θ)
    u p c (write s) = write (ageStep p.1 c s)

section
variable {R : Type} (a : ℝ) (θ : Real.Angle) (exactLegs : resolves a θ)
  (pushAge : ∀ b c, Function.Injective (ageStep b c) ∧
    ∀ n s, s ⊆ Finset.range n → ageStep b c s ⊆ Finset.range (n+1) ∧
      (ageStep b c s).card = s.card + if b = c then 0 else 1)

#guard_msgs (drop info) in
#check (show ∀ N (write : Finset ℕ → R), withinCount (N+1) write →
    ∃ u, advancesAges a θ N write u from by
  intro N write good
  let leg := fun k : ℕ => (waveCycle a).T^[k] (false,θ)
  let G (k : ℕ) := (Finset.range N).powersetCard k
  have perms (k : ℕ) (b c : Bool) : ∃ σ : Equiv.Perm R,
      ∀ s : ↥(G k), σ (write s.val) = write (ageStep b c s.val) := by
    apply Equiv.Perm.exists_extending_pair (fun s : ↥(G k) => write s.val)
      (fun s => write (ageStep b c s.val))
    · rintro ⟨s,hs⟩ ⟨t,ht⟩ eq
      obtain ⟨sub,cs⟩ := Finset.mem_powersetCard.mp hs
      obtain ⟨sub',ct⟩ := Finset.mem_powersetCard.mp ht
      have inc := Finset.range_mono (Nat.le_succ N)
      exact Subtype.ext (good _ _ (sub.trans inc) (sub'.trans inc) (cs.trans ct.symm) eq)
    rintro ⟨s,hs⟩ ⟨t,ht⟩ eq
    obtain ⟨sub,cs⟩ := Finset.mem_powersetCard.mp hs
    obtain ⟨sub',ct⟩ := Finset.mem_powersetCard.mp ht
    obtain ⟨l,ls⟩ := (pushAge b c).2 N s sub
    obtain ⟨r,rs⟩ := (pushAge b c).2 N t sub'
    exact Subtype.ext ((pushAge b c).1 (good _ _ l r (by rw [ls,rs,cs,ct]) eq))
  choose σ act using perms
  refine ⟨fun p c => σ (Function.invFun leg p) p.1 c,?_⟩
  intro s hs c p
  have count : Function.invFun leg p = s.card := Function.leftInverse_invFun exactLegs s.card
  change σ (Function.invFun leg p) p.1 c (write s) = _
  rw [count]
  exact act s.card p.1 c ⟨s,Finset.mem_powersetCard.mpr ⟨hs,rfl⟩⟩)
end

-- The coupled system is reversible. The source retains its
-- schedule. The local update has access only to the current
-- endpoint, angle and incoming report, together with its own
-- memory. The count is read using exact angles on the orbit.
private def recorder {R : Type} (a : ℝ) (u : Control R) : ReversibleWhole (Reports × R) :=
  ⟨Equiv.prodShear (reports a).T fun z => u (atEndpoint z) (z.1 0)⟩

private def onlineRecovery (a : ℝ) (θ : Real.Angle) (N : ℕ) (R : Type) : Prop :=
  ∃ (u : Control R) (blank : R), ∀ n ≤ N, ∀ z w : Reports,
    atEndpoint z = (false,θ) → atEndpoint w = (false,θ) →
    projected a n z = projected a n w →
    ((recorder a u).T^[n] (z,blank)).2 = ((recorder a u).T^[n] (w,blank)).2 →
    arrivals n z = arrivals n w

section
variable {R : Type} (a : ℝ) (θ : Real.Angle) (run : runsByCount a) (exactLegs : resolves a θ)
  (mirror : ∀ n s, s ⊆ Finset.range n →
    ages n s ⊆ Finset.range n ∧ (ages n s).card = s.card ∧ ages n (ages n s) = s)
  (next : ∀ n z, ages (n+1) (arrivals (n+1) z) =
    ageStep (z.1 (-1+n)) (z.1 n) (ages n (arrivals n z)))

#guard_msgs (drop info) in
#check (show ∀ N (write : Finset ℕ → R) u, withinCount (N+1) write →
    advancesAges a θ N write u → onlineRecovery a θ (N+1) R from by
  intro N write u good advance
  let W := (recorder a u).T
  let blank := write ∅
  have shift (n : ℕ) (z : Reports) : ((reports a).T^[n] z).1 = inflowWhole.T^[n] z.1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      change inflowWhole.T ((reports a).T^[n] z).1 = _
      rw [ih]
  have sub (n) (z) : arrivals n z ⊆ Finset.range n := Finset.filter_subset _ _
  have enc (z) (hz : atEndpoint z = (false,θ)) (n) (hn : n ≤ N+1) :
      W^[n] (z,blank) = ((reports a).T^[n] z,write (ages n (arrivals n z))) := by
    induction n with
    | zero => simp [arrivals,ages,blank]
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih (by omega),Function.iterate_succ_apply']
      change ((reports a).T _,u (projected a n z) (((reports a).T^[n] z).1 0)
        (write (ages n (arrivals n z)))) = _
      rw [next,shift,inflow_iterate,zero_add]
      obtain ⟨bounds,card,_⟩ := mirror n _ (sub n z)
      have old : (projected a n z).1 = z.1 (-1+n) := by
        change ((reports a).T^[n] z).1 (-1) = _
        rw [shift,inflow_iterate]
      rw [← old,run,hz,← card]
      exact Prod.ext rfl (advance _ (bounds.trans (Finset.range_mono (by omega))) _)
  refine ⟨u,blank,?_⟩
  intro n hn z w hz hw state same
  rw [run,run,hz,hw] at state
  have count : (arrivals n z).card = (arrivals n w).card := exactLegs state
  change (W^[n] (z,blank)).2 = (W^[n] (w,blank)).2 at same
  rw [enc z hz n hn,enc w hw n hn] at same
  obtain ⟨sz,cz,ez⟩ := mirror n _ (sub n z)
  obtain ⟨sw,cw,ew⟩ := mirror n _ (sub n w)
  have inc := Finset.range_mono hn
  have eq := good _ _ (sz.trans inc) (sw.trans inc) (by rw [cz,cw,count]) same
  exact ez.symm.trans ((congrArg (ages n) eq).trans ew))
end

-- Conversely run any proposed recorder on the prepared
-- schedule for each set. Its final memory is an encoding
-- of the kind used in the fixed horizon lower bound.
section
variable {R : Type} (a : ℝ) (θ : Real.Angle) (run : runsByCount a)
  (realise : ∀ θ n s, s ⊆ Finset.range n →
    atEndpoint (schedule θ s) = (false,θ) ∧ arrivals n (schedule θ s) = s)

#guard_msgs (drop info) in
#check (show ∀ N, onlineRecovery a θ N R → recoversArrivals a θ N R from by
  rintro N ⟨u,blank,read⟩
  refine ⟨fun s => ((recorder a u).T^[N] (schedule θ s,blank)).2,?_⟩
  intro z w hz hw state same
  have sub (x) : arrivals N x ⊆ Finset.range N := Finset.filter_subset _ _
  obtain ⟨p,h⟩ := realise θ N _ (sub z)
  obtain ⟨q,g⟩ := realise θ N _ (sub w)
  have eq := read N le_rfl _ _ p q (by
    rw [run,run,p,q,h,g]
    rwa [run,run,hz,hw] at state) same
  exact h.symm.trans (eq.trans g))
end

/-! ### Generating the reports with a pair of phases

The earlier whole advances a supplied sequence. Replace it
by two angles x,y with the fixed update (y,6y−x) modulo 2π.
Exchange the two coordinates to reverse the dynamics. Read the
side of zero in the principal representative of each angle.

The test is whether *every* two-sided report history arises.
We use the desired history only to find initial conditions.
It never enters the update. A step here is discrete. Below
we test continuous realisations of the source separately.
-/

private abbrev Driver := Real.Angle × Real.Angle

private def driver : ReversibleWhole Driver :=
  ⟨{ toFun := fun p => (p.2,6 • p.2 - p.1)
     invFun := fun p => (6 • p.1 - p.2,p.1)
     left_inv := by rintro ⟨x,y⟩; simp
     right_inv := by rintro ⟨x,y⟩; simp }⟩

private def readSide (x : Real.Angle) : Bool := decide (0 < x.toReal)

-- Find representatives in the central half of the circle.
-- The two neighbours determine a correction of at most π/6
-- to the nominal value ±π/3. The interval is closed under the
-- correction and the map is monotone in all its inputs.
private def turnSign (b : Bool) : ℝ := if b then 2*Real.pi else -(2*Real.pi)
private def represents (w : ℤ → Bool) (x : ℤ → ℝ) : Prop :=
  ∀ i, x i ∈ Set.Icc (-Real.pi/2) (Real.pi/2) ∧
    6*x i = x (i-1) + x (i+1) + turnSign (w i)

#guard_msgs (drop info) in
#check (show ∀ w, ∃ x, represents w x from by
  intro w
  have : Fact (-Real.pi/2 ≤ Real.pi/2) := ⟨by linarith [Real.pi_pos]⟩
  let I := Set.Icc (-Real.pi/2) (Real.pi/2)
  let F : (ℤ → ↥I) →o (ℤ → ↥I) :=
    { toFun := fun x i => ⟨((x (i-1)).val + (x (i+1)).val + turnSign (w i))/6,by
        have h := (x (i-1)).property
        have g := (x (i+1)).property
        unfold turnSign
        split <;> constructor <;> linarith [h.1,h.2,g.1,g.2,Real.pi_pos]⟩
      monotone' := by
        intro x y le i
        have l : (x (i-1)).val ≤ (y (i-1)).val := le (i-1)
        have r : (x (i+1)).val ≤ (y (i+1)).val := le (i+1)
        change ((x (i-1)).val + (x (i+1)).val + turnSign (w i))/6 ≤
          ((y (i-1)).val + (y (i+1)).val + turnSign (w i))/6
        linarith }
  refine ⟨fun i => (F.lfp i).val,?_⟩
  intro i
  refine ⟨(F.lfp i).property,?_⟩
  have h := congrArg Subtype.val (congrFun F.map_lfp i)
  change ((F.lfp (i-1)).val + (F.lfp (i+1)).val + turnSign (w i))/6 = (F.lfp i).val at h
  linarith)

private def driveAt (x : ℤ → ℝ) (i : ℤ) : Driver := (↑(x (i-1)),↑(x i))

private def plays (w : ℤ → Bool) (x : ℤ → ℝ) : Prop :=
  ∀ i, driver.T (driveAt x i) = driveAt x (i+1) ∧
    readSide (driveAt x i).1 = w (i-1) ∧ readSide (driveAt x i).2 = w i

-- A perturbation to the measured angle smaller than π/6
-- cannot change the reported bit on this orbit. This does
-- not allow perturbing the state before subsequent iterations.
#guard_msgs (drop info) in
#check (show ∀ w x, represents w x → plays w x ∧
    ∀ i (e : ℝ), |e| < Real.pi/6 → readSide ↑(x i + e) = w i from by
  intro w x code
  have read (i : ℤ) (e : ℝ) (he : |e| < Real.pi/6) : readSide ↑(x i + e) = w i := by
    obtain ⟨hl,hu⟩ := (code i).1
    obtain ⟨el,eu⟩ := abs_lt.mp he
    have repr : (↑(x i + e) : Real.Angle).toReal = x i + e :=
      Real.Angle.toReal_coe_eq_self_iff.mpr (by constructor <;> linarith [Real.pi_pos])
    have eq := (code i).2
    obtain ⟨l,r⟩ := (code (i-1)).1
    obtain ⟨l',r'⟩ := (code (i+1)).1
    rw [readSide,repr]
    cases h : w i <;> simp [h,turnSign] at eq ⊢ <;> linarith
  have see (i : ℤ) : readSide ↑(x i) = w i := by
    simpa using read i 0 (by rw [abs_zero]; positivity)
  refine ⟨fun i => ⟨?_,see _,see _⟩,read⟩
  have wraps : (↑(turnSign (w i)) : Real.Angle) = 0 := by
    cases w i <;> simp [turnSign,Real.Angle.coe_two_pi]
  change ((↑(x i) : Real.Angle),6 • (↑(x i) : Real.Angle) - ↑(x (i-1))) = _
  unfold driveAt
  have eq : (6:ℕ) * (x i) - x (i-1) = x (i+1) + turnSign (w i) := by
    push_cast
    linarith [(code i).2]
  rw [add_sub_cancel_right,← Real.Angle.natCast_mul_eq_nsmul,← Real.Angle.coe_sub,eq,
    Real.Angle.coe_add,wraps,add_zero])

-- The sequence below is an observation of the orbit. No
-- sequence occurs in the state type of the coupled dynamics.
private def turnMap : Equiv.Perm Driver := driver.T
private def heard (p : Driver) (i : ℤ) := readSide ((turnMap ^ i) p).2

#guard_msgs (drop info) in
#check (show ∀ w x, plays w x → heard (driveAt x 0) = w from by
  intro w x h
  have adv (i : ℤ) : turnMap ^ (i+1) = turnMap * turnMap ^ i := by
    rw [add_comm,zpow_add,zpow_one]
  have orbit (i : ℤ) : (turnMap ^ i) (driveAt x 0) = driveAt x i := by
    induction i using Int.induction_on with
    | zero => rfl
    | succ n ih =>
      rw [adv,Equiv.Perm.mul_apply,ih]
      exact (h n).1
    | pred n ih =>
      apply turnMap.injective
      have e := (h (-(n:ℤ)-1)).1
      rw [sub_add_cancel] at e
      rw [← Equiv.Perm.mul_apply,← adv,sub_add_cancel,ih]
      exact e.symm
  funext i
  rw [heard,orbit]
  exact (h i).2.2)

private def driven {R : Type} (a : ℝ) (u : Control R) :
    ReversibleWhole (Driver × Real.Angle × R) :=
  ⟨Equiv.prodShear turnMap fun p =>
    let b := readSide p.1
    let c := readSide p.2
    let δ : Real.Angle := if b = c then 0 else if b then -↑(Real.pi*a^2) else ↑(Real.pi*a)
    Equiv.prodShear (Equiv.addRight δ) fun θ => u (b,θ) c⟩

private def recordView {R : Type} (z : Driver × Real.Angle × R) : Reports × R :=
  ((heard z.1,z.2.1),z.2.2)

-- A decoder can compare the two descriptions at every step.
-- Surjectivity means that restricting to this autonomous driver
-- leaves none of the earlier histories out.
section
variable {R : Type} (onto : Function.Surjective heard)

#guard_msgs (drop info) in
#check (show Function.Surjective (recordView (R := R)) ∧ ∀ (a : ℝ) (u : Control R) n z,
    recordView ((driven a u).T^[n] z) = (recorder a u).T^[n] (recordView z) from by
  constructor
  · rintro ⟨⟨w,θ⟩,m⟩
    obtain ⟨p,rfl⟩ := onto w
    exact ⟨(p,θ,m),rfl⟩
  intro a u n z
  have step (y : Driver × Real.Angle × R) :
      recordView ((driven a u).T y) = (recorder a u).T (recordView y) := by
    rcases y with ⟨p,θ,m⟩
    have shift : heard (turnMap p) = inflow (heard p) := by
      funext i
      change readSide ((turnMap ^ i) (turnMap p)).2 = readSide ((turnMap ^ (i+1)) p).2
      rw [zpow_add_one,Equiv.Perm.mul_apply]
    have before : heard p (-1) = readSide p.1 := by rw [heard,zpow_neg_one]; rfl
    have now : heard p 0 = readSide p.2 := rfl
    change ((heard (turnMap p),_),_) =
      ((inflow (heard p),θ + reportTurn a (heard p)),u (heard p (-1),θ) (heard p 0) m)
    rw [reportTurn,before,now,shift]
    rfl
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',step,ih,Function.iterate_succ_apply'])
end

/-! ### Reading accuracy and preparation accuracy

There is no uniform tolerance for the initial phases. If two
desired words agree before report N, their prepared starting
phases differ by at most π / 3^N in each coordinate. This also
applies when their bits at N are opposite. The construction puts
the information into the initial conditions.
-/

#guard_msgs (drop info) in
#check (show ∀ (w v : ℤ → Bool) x y, represents w x → represents v y →
    ∀ N : ℕ, (∀ i : ℤ, i < N → w i = v i) →
    |x (-1)-y (-1)| ≤ Real.pi*(1/3)^N ∧ |x 0-y 0| ≤ Real.pi*(1/3)^N from by
  intro w v x y hx hy N eq
  have bound (n : ℕ) (i : ℤ) (hi : i+n ≤ N) : |x i-y i| ≤ Real.pi*(1/3)^n := by
    induction n generalizing i with
    | zero =>
      rw [pow_zero,mul_one]
      obtain ⟨l,r⟩ := (hx i).1
      obtain ⟨l',r'⟩ := (hy i).1
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    | succ n ih =>
      have l := abs_le.mp (ih (i-1) (by omega))
      have r := abs_le.mp (ih (i+1) (by omega))
      have h := (hx i).2
      rw [eq i (by omega)] at h
      rw [pow_succ]
      apply abs_le.mpr
      constructor <;> linarith [(hy i).2,l.1,l.2,r.1,r.2]
  exact ⟨bound N (-1) (by omega),bound N 0 (by omega)⟩)

section
variable (prepare : ∀ w, ∃ x, represents w x)
  (recover : ∀ w x, represents w x → heard (driveAt x 0) = w)
  (close : ∀ (w v : ℤ → Bool) x y, represents w x → represents v y →
    ∀ N : ℕ, (∀ i : ℤ, i < N → w i = v i) →
    |x (-1)-y (-1)| ≤ Real.pi*(1/3)^N ∧ |x 0-y 0| ≤ Real.pi*(1/3)^N)

#guard_msgs (drop info) in
#check (show Function.Surjective heard ∧
    ∀ w, ∃ p, heard p = w ∧ ∀ ε : ℝ, 0 < ε → ∃ q, ∃ N : ℕ,
      |p.1.toReal-q.1.toReal| < ε ∧ |p.2.toReal-q.2.toReal| < ε ∧
      (∀ i : ℤ, i < N → heard p i = heard q i) ∧ heard p N ≠ heard q N from by
  constructor
  · intro w
    obtain ⟨x,hx⟩ := prepare w
    exact ⟨driveAt x 0,recover w x hx⟩
  intro w
  obtain ⟨x,hx⟩ := prepare w
  refine ⟨driveAt x 0,recover w x hx,?_⟩
  intro ε pos
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one (div_pos pos Real.pi_pos)
    (show (1:ℝ)/3 < 1 by norm_num)
  have size := (lt_div_iff₀' Real.pi_pos).mp hN
  let v : ℤ → Bool := fun i => if i = N then !w i else w i
  have eq (i : ℤ) (hi : i < N) : w i = v i := by simp [v,hi.ne]
  obtain ⟨y,hy⟩ := prepare v
  obtain ⟨l,r⟩ := close w v x y hx hy N eq
  have coord (b f) (h : represents b f) (i) : (↑(f i) : Real.Angle).toReal = f i := by
    obtain ⟨lo,up⟩ := (h i).1
    exact Real.Angle.toReal_coe_eq_self_iff.mpr (by constructor <;> linarith [Real.pi_pos])
  refine ⟨driveAt y 0,N,?_,?_,?_,?_⟩
  · simpa [driveAt,coord w x hx,coord v y hy] using l.trans_lt size
  · simpa [driveAt,coord w x hx,coord v y hy] using r.trans_lt size
  · rw [recover w x hx,recover v y hy]
    exact eq
  rw [recover w x hx,recover v y hy]
  simp [v])
end

-- Continuity here concerns the uncoupled pair of phases.
-- Reading a side at the cut is a separate discontinuous operation.
#guard_msgs (drop info) in
#check (show Continuous driver.T ∧ Continuous driver.T.symm ∧
    ∀ p : Driver, Prod.swap (driver.T (Prod.swap p)) = driver.T.symm p from by
  refine ⟨?_,?_,fun _ => rfl⟩
  · change Continuous (fun p : Driver => (p.2,(6:ℕ) • p.2 - p.1))
    fun_prop
  change Continuous (fun p : Driver => ((6:ℕ) • p.1 - p.2,p.1))
  fun_prop)

/-! ### Can a continuous evolution on the two angles produce the step?

Ask for joint continuity in the starting pair and in the
parameter from zero to one. Even without requiring intermediate
maps to be invertible, no such evolution works on the whole
torus. On starting pairs (0,y), the first output would have to
deform a constant into one full turn. Lifting that deformation
would give a continuous real representative for every angle.
-/

#guard_msgs (drop info) in
#check (show ¬ ∃ H : unitInterval × Driver → Driver, Continuous H ∧
    (∀ p, H (0,p) = p) ∧ (∀ p, H (1,p) = driver.T p) from by
  rintro ⟨H,cont,start,finish⟩
  have cov : IsCoveringMap ((↑) : ℝ → Real.Angle) :=
    AddCircle.isCoveringMap_coe (2*Real.pi)
  let h : C(unitInterval × Real.Angle,Real.Angle) :=
    ⟨fun z => (H (z.1,(0,z.2))).1,by fun_prop⟩
  let f : C(Real.Angle,ℝ) := ContinuousMap.const _ 0
  have init (x : Real.Angle) : h (0,x) = (↑(f x) : Real.Angle) := by
    change (H (0,(0,x))).1 = (↑(0:ℝ) : Real.Angle)
    rw [start,Real.Angle.coe_zero]
  let L := cov.liftHomotopy h f init
  have atOne (x : Real.Angle) : (↑(L (1,x)) : Real.Angle) = x := by
    have e := congrFun (cov.liftHomotopy_lifts h f init) (1,x)
    change (↑(L (1,x)) : Real.Angle) = (H (1,(0,x))).1 at e
    rw [finish] at e
    exact e
  let g (x : ℝ) := L (1,↑x) - x
  have flat (x : ℝ) : (↑(g x) : Real.Angle) = 0 := by
    unfold g
    rw [Real.Angle.coe_sub,atOne,sub_self]
  have eq := cov.const_of_comp (show Continuous g by unfold g; fun_prop)
    (fun x y => (flat x).trans (flat y).symm) (2*Real.pi) 0
  unfold g at eq
  rw [Real.Angle.coe_two_pi,Real.Angle.coe_zero] at eq
  linarith [Real.pi_pos])

/-! ### A continuous flow before wrapping

Use two real amplitudes. One grows by a factor 3+√8 per unit
and the other shrinks by its reciprocal 3−√8. Their product
is invariant. These modes give two unwrapped coordinates by
an invertible linear change of variables. Wrap only when
reading the angles. Different representatives of a single
angle pair need not agree between integer readings.
-/

private def gainUp : ℝ := 3+Real.sqrt 8
private def gainDown : ℝ := 3-Real.sqrt 8
private def modeRate := Real.log gainUp

private def modes (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.exp (modeRate*t)*p.1,Real.exp (-(modeRate*t))*p.2)

private def fromModes (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1+p.2,gainUp*p.1+gainDown*p.2)

private def coverPair (p : ℝ × ℝ) : Driver := (↑(fromModes p).1,↑(fromModes p).2)

#guard_msgs (drop info) in
#check (show 0 < modeRate ∧ (∀ p, modes 0 p = p) ∧
    (∀ s t p, modes (s+t) p = modes s (modes t p)) ∧
    Continuous (fun z : ℝ × (ℝ × ℝ) => modes z.1 z.2) ∧
    ∀ t p, (modes t p).1 * (modes t p).2 = p.1*p.2 ∧
      HasDerivAt (fun s => (modes s p).1) (modeRate * (modes t p).1) t ∧
      HasDerivAt (fun s => (modes s p).2) (-modeRate * (modes t p).2) t from by
  refine ⟨Real.log_pos (by unfold gainUp; linarith [Real.sqrt_nonneg 8]),?_,?_,?_,?_⟩
  · intro p; simp [modes]
  · intro s t p
    simp [modes,mul_add,Real.exp_add,mul_assoc,mul_left_comm]
  · unfold modes; fun_prop
  intro t p
  unfold modes
  refine ⟨?_,?_,?_⟩
  · have _e := Real.exp_pos (modeRate*t)
    rw [Real.exp_neg]
    field_simp
  · convert (((hasDerivAt_id' t).const_mul modeRate).exp.mul_const p.1) using 1
    ring
  convert (((hasDerivAt_id' t).const_mul modeRate).neg.exp.mul_const p.2) using 1
  simp only [Pi.neg_apply]
  ring)

#guard_msgs (drop info) in
#check (show Function.Bijective fromModes ∧ Function.Surjective coverPair ∧
    Continuous coverPair from by
  have ne : gainUp - gainDown ≠ 0 := by
    unfold gainUp gainDown
    linarith [Real.sqrt_pos.mpr (by norm_num : (8:ℝ) > 0)]
  have onto : Function.Surjective fromModes := by
    rintro ⟨x,y⟩
    refine ⟨((y-gainDown*x)/(gainUp-gainDown),(gainUp*x-y)/(gainUp-gainDown)),?_⟩
    ext <;> simp only [fromModes] <;> field_simp <;> ring
  refine ⟨⟨?_,onto⟩,?_,?_⟩
  · rintro ⟨u,v⟩ ⟨s,t⟩ eq
    simp only [fromModes,Prod.mk.injEq] at eq
    have e : u = s := by
      apply mul_left_cancel₀ ne
      linear_combination eq.2 - gainDown*eq.1
    exact Prod.ext e (show v = t by linarith [eq.1])
  · rintro ⟨x,y⟩
    obtain ⟨p,h⟩ := onto (x.toReal,y.toReal)
    exact ⟨p,by simp [coverPair,h]⟩
  unfold coverPair fromModes
  fun_prop)

-- The two factors are the distinct roots of r²−6r+1.
-- Every interval of length one gives the same driver step,
-- including intervals that start at a nonintegral parameter.
#guard_msgs (drop info) in
#check (show ∀ p : ℝ × ℝ, ∀ t : ℝ,
    fromModes (modes (t+1) p) = ((fromModes (modes t p)).2,
      6*(fromModes (modes t p)).2 - (fromModes (modes t p)).1) ∧
    coverPair (modes (t+1) p) = driver.T (coverPair (modes t p)) from by
  intro p t
  have sq : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have up : Real.exp modeRate = gainUp :=
    Real.exp_log (by unfold gainUp; positivity)
  have down : Real.exp (-modeRate) = gainDown := by
    rw [Real.exp_neg,up]
    apply inv_eq_of_mul_eq_one_right
    unfold gainUp gainDown
    nlinarith
  have step : fromModes (modes (t+1) p) = ((fromModes (modes t p)).2,
      6*(fromModes (modes t p)).2 - (fromModes (modes t p)).1) := by
    simp only [fromModes,modes,mul_add,mul_one,neg_add_rev,Real.exp_add,up,down,Prod.mk.injEq]
    constructor
    · ring
    unfold gainUp gainDown
    linear_combination (Real.exp (modeRate*t)*p.1+Real.exp (-(modeRate*t))*p.2)*sq
  refine ⟨step,?_⟩
  unfold coverPair
  rw [step]
  change (_, (↑(6*(fromModes (modes t p)).2 - (fromModes (modes t p)).1) : Real.Angle)) =
    (_, (6:ℕ) • (↑(fromModes (modes t p)).2 : Real.Angle) - ↑(fromModes (modes t p)).1)
  rw [Real.Angle.coe_sub,← Real.Angle.natCast_mul_eq_nsmul]
  norm_num)

section
variable (onto : Function.Surjective fromModes)
  (atZero : ∀ p, modes 0 p = p)
  (step : ∀ p : ℝ × ℝ, ∀ t : ℝ,
    fromModes (modes (t+1) p) = ((fromModes (modes t p)).2,
      6*(fromModes (modes t p)).2 - (fromModes (modes t p)).1) ∧
    coverPair (modes (t+1) p) = driver.T (coverPair (modes t p)))

-- Start with a single extra winding of the first coordinate.
-- The two readings agree at every nonnegative integer. At
-- some intermediate point they differ by half a turn.
#guard_msgs (drop info) in
#check (show ∃ p q, fromModes p = (2*Real.pi,0) ∧ fromModes q = (0,0) ∧
    (∀ n : ℕ, coverPair (modes n p) = coverPair (modes n q)) ∧
    ∃ t ∈ Set.Ioo (0:ℝ) 1,
      (coverPair (modes t p)).1 - (coverPair (modes t q)).1 = ↑Real.pi from by
  obtain ⟨p,hp⟩ := onto (2*Real.pi,0)
  obtain ⟨q,hq⟩ := onto (0,0)
  refine ⟨p,q,hp,hq,?_,?_⟩
  · intro n
    induction n with
    | zero => simp [atZero,coverPair,hp,hq,Real.Angle.coe_two_pi]
    | succ n ih => rw [Nat.cast_succ,(step p n).2,(step q n).2,ih]
  let d := fun t => (fromModes (modes t p)).1 - (fromModes (modes t q)).1
  have d0 : d 0 = 2*Real.pi := by simp [d,atZero,hp,hq]
  have d1 : d 1 = 0 := by
    have ep := (step p 0).1
    have eq := (step q 0).1
    rw [zero_add,atZero,hp] at ep
    rw [zero_add,atZero,hq] at eq
    simp [d,ep,eq]
  obtain ⟨t,ht,hit⟩ := intermediate_value_Icc' (zero_le_one' ℝ)
    (show ContinuousOn d (Set.Icc (0:ℝ) 1) by unfold d fromModes modes; fun_prop)
    (show Real.pi ∈ Set.Icc (d 1) (d 0) by rw [d0,d1]; constructor <;> linarith [Real.pi_pos])
  have lo : t ≠ 0 := by rintro rfl; linarith [Real.pi_pos]
  have hi : t ≠ 1 := by rintro rfl; linarith [Real.pi_pos]
  refine ⟨t,⟨lt_of_le_of_ne ht.1 lo.symm,lt_of_le_of_ne ht.2 hi⟩,?_⟩
  change (↑(fromModes (modes t p)).1 : Real.Angle) - ↑(fromModes (modes t q)).1 = _
  rw [← Real.Angle.coe_sub,← hit])
end

-- The conserved product gives no bound on either amplitude.
-- Only the origin stays bounded in both directions in this flow.
section
variable (pos : 0 < modeRate)

#guard_msgs (drop info) in
#check (show ∀ p, (∃ B : ℝ, ∀ t, |(modes t p).1| ≤ B ∧ |(modes t p).2| ≤ B) ↔
    p = (0,0) from by
  intro p
  constructor
  · rintro ⟨B,h⟩
    have vanish (x : ℝ) (bound : ∀ t, |Real.exp (modeRate*t)*x| ≤ B) : x = 0 := by
      by_contra ne
      have hx := abs_pos.mpr ne
      have b := bound (B/|x|/modeRate)
      rw [mul_div_cancel₀ _ pos.ne',abs_mul,abs_of_pos (Real.exp_pos _)] at b
      have e := (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (B/|x|)) hx.le).trans b
      rw [add_mul,div_mul_cancel₀ _ hx.ne',one_mul] at e
      linarith
    refine Prod.ext (vanish p.1 (fun t => (h t).1)) (vanish p.2 ?_)
    intro t
    simpa [modes] using (h (-t)).2
  rintro rfl
  exact ⟨0,fun _ => by simp [modes]⟩)
end

-- Transfer the complete two-sided readout, including negative
-- indices. The real motion supplies the phase source only.
-- The receiver still samples and updates at discrete events.
section
variable (allWords : Function.Surjective heard) (allPairs : Function.Surjective coverPair)
  (atZero : ∀ p, modes 0 p = p)
  (advance : ∀ p t, coverPair (modes (t+1) p) = driver.T (coverPair (modes t p)))

#guard_msgs (drop info) in
#check (show ∀ w : ℤ → Bool, ∃ p, ∀ i : ℤ,
    readSide (coverPair (modes i p)).2 = w i from by
  intro w
  obtain ⟨z,rfl⟩ := allWords w
  obtain ⟨p,rfl⟩ := allPairs z
  refine ⟨p,?_⟩
  have adv (i : ℤ) : turnMap ^ (i+1) = turnMap * turnMap ^ i := by
    rw [add_comm,zpow_add,zpow_one]
  have orbit (i : ℤ) : coverPair (modes i p) = (turnMap ^ i) (coverPair p) := by
    induction i using Int.induction_on with
    | zero => rw [Int.cast_zero,atZero]; rfl
    | succ n ih =>
      rw [Int.cast_add,Int.cast_one,advance,ih,adv,Equiv.Perm.mul_apply]
      rfl
    | pred n ih =>
      apply turnMap.injective
      rw [← Equiv.Perm.mul_apply,← adv,sub_add_cancel,← ih]
      change driver.T (coverPair (modes _ p)) = _
      rw [← advance,Int.cast_sub,Int.cast_one,sub_add_cancel]
  intro i
  rw [orbit]
  rfl)
end

/-! ### A compact motion with an internal cycle phase

Use the library suspension. Its state joins (p,1) to
(driver.T p,0) and retains the fractional cycle as a circle
phase. The two driver angles are read at phase zero. There
is no requirement to keep two separate unit signals between
readings. Instead use two banks of four real amplitudes.
-/

open Unification.MeanDimensionFlow
open Unification.MeanDimensionFlow.UnitSuspension

local instance : CompactSpace Real.Angle := by
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

private def turnHomeo : Driver ≃ₜ Driver :=
  { driver.T with
    continuous_toFun := by
      change Continuous (fun p : Driver => (p.2,(6:ℕ) • p.2 - p.1))
      fun_prop
    continuous_invFun := by
      change Continuous (fun p : Driver => ((6:ℕ) • p.1 - p.2,p.1))
      fun_prop }

private abbrev Stage := UnitSuspension turnHomeo
private abbrev Bank := Fin 4 → ℝ
private abbrev Banks := Bank × Bank

private def tone (p : Driver) : Bank :=
  ![p.1.cos,p.1.sin,p.2.cos,p.2.sin]

private def intensity (x : Bank) : ℝ := ∑ i, (x i)^2

#guard_msgs (drop info) in
#check (show Continuous tone ∧ Function.Injective tone ∧ ∀ p, intensity (tone p) = 2 from by
  refine ⟨?_,?_,?_⟩
  · apply continuous_pi
    intro i
    fin_cases i <;> simp [tone]
    · exact Real.Angle.continuous_cos.comp continuous_fst
    · exact Real.Angle.continuous_sin.comp continuous_fst
    · exact Real.Angle.continuous_cos.comp continuous_snd
    exact Real.Angle.continuous_sin.comp continuous_snd
  · have unique (x y : Real.Angle) (hc : x.cos = y.cos) (hs : x.sin = y.sin) : x = y := by
      induction x using Real.Angle.induction_on with
      | h x =>
        induction y using Real.Angle.induction_on with
        | h y => exact Real.Angle.cos_sin_inj hc hs
    intro p q eq
    exact Prod.ext (unique _ _ (congrFun eq 0) (congrFun eq 1))
      (unique _ _ (congrFun eq 2) (congrFun eq 3))
  intro p
  simp [intensity,tone,Fin.sum_univ_succ]
  linarith [Real.Angle.cos_sq_add_sin_sq p.1,Real.Angle.cos_sq_add_sin_sq p.2])

-- For u=(1-t)² and v=t², the first bank blends successive
-- tones with weights u²,v². The other bank carries their
-- difference. Its sign matters for recovery.
private def relay (p : Driver) (t : ℝ) : Banks :=
  let u := (1-t)^2
  let v := t^2
  let D := u^2+v^2
  let x := tone p
  let y := tone (turnHomeo p)
  (fun i => (u^2*x i + v^2*y i)/D,fun i => u*v*(x i-y i)/D)

#guard_msgs (drop info) in
#check (show (∀ t : ℝ, 0 < ((1-t)^2)^2 + (t^2)^2) ∧
    ∀ p, relay p 0 = (tone p,0) ∧ relay p 1 = (tone (turnHomeo p),0) from by
  constructor
  · intro t
    by_cases h : t = 0
    · norm_num [h]
    positivity
  intro p
  simp [relay,funext_iff])

section
variable (cont : Continuous tone) (inj : Function.Injective tone)
  (level : ∀ p, intensity (tone p) = 2)
  (pos : ∀ t : ℝ, 0 < ((1-t)^2)^2 + (t^2)^2)

#guard_msgs (drop info) in
#check (show Continuous (fun z : Driver × ℝ => relay z.1 z.2) ∧
    (∀ p t, intensity (relay p t).1 + intensity (relay p t).2 = 2) ∧
    (∀ t : ℝ, t < 1 → Function.Injective (fun p => relay p t)) from by
  refine ⟨?_,?_,?_⟩
  · have l : Continuous (fun z : Driver × ℝ => (1-z.2)^2) := by fun_prop
    have r : Continuous (fun z : Driver × ℝ => z.2^2) := by fun_prop
    have x (i : Fin 4) : Continuous (fun z : Driver × ℝ => tone z.1 i) :=
      (continuous_apply i).comp (cont.comp continuous_fst)
    have y (i : Fin 4) : Continuous (fun z : Driver × ℝ => tone (turnHomeo z.1) i) :=
      (continuous_apply i).comp (cont.comp (turnHomeo.continuous.comp continuous_fst))
    have d := (l.pow 2).add (r.pow 2)
    refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
    · exact (((l.pow 2).mul (x i)).add ((r.pow 2).mul (y i))).div d fun z => (pos z.2).ne'
    exact ((l.mul r).mul ((x i).sub (y i))).div d fun z => (pos z.2).ne'
  · intro p t
    let u := (1-t)^2
    let v := t^2
    have d : 0 < u^2 + v^2 := pos t
    have law (x y : ℝ) :
        (u^2+v^2)*(((u^2*x+v^2*y)/(u^2+v^2))^2 + (u*v*(x-y)/(u^2+v^2))^2) =
          u^2*x^2 + v^2*y^2 := by
      field_simp
      ring
    have s := Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun i _ => law (tone p i) (tone (turnHomeo p) i))
    rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,
      ← Finset.mul_sum,← Finset.mul_sum] at s
    apply mul_left_cancel₀ d.ne'
    change (u^2+v^2) * (intensity (relay p t).1 + intensity (relay p t).2) =
      u^2 * intensity (tone p) + v^2 * intensity (tone (turnHomeo p)) at s
    rw [s,level,level]
    ring
  intro t ht p q eq
  let u := (1-t)^2
  let v := t^2
  have d : 0 < u^2 + v^2 := pos t
  have recover (r : Driver) (i) :
      u * (relay r t).1 i + v * (relay r t).2 i = u * tone r i := by
    change u*((u^2*tone r i + v^2*tone (turnHomeo r) i)/(u^2+v^2)) +
      v*(u*v*(tone r i-tone (turnHomeo r) i)/(u^2+v^2)) = _
    field_simp
    ring
  apply inj
  funext i
  apply mul_left_cancel₀ (show u ≠ 0 from pow_ne_zero _ (sub_pos.mpr ht).ne')
  change relay p t = relay q t at eq
  rw [← recover,← recover,eq])
end

-- Glue the interval displays at the return. Away from the
-- seam the two banks determine the driver if the cycle phase
-- is known. At the seam the second bank is empty.
private def chart (z : Driver × unitInterval) : Stage :=
  ofProd turnHomeo (z.1,z.2)

private def showsBanks (B : Stage → Banks) : Prop :=
  ∀ p t, t ∈ Set.Icc (0:ℝ) 1 → B (ofProd turnHomeo (p,t)) = relay p t

section
variable (cont : Continuous (fun z : Driver × ℝ => relay z.1 z.2))
  (ends : ∀ p, relay p 0 = (tone p,0) ∧ relay p 1 = (tone (turnHomeo p),0))

#guard_msgs (drop info) in
#check (show ∀ x y, chart x = chart y → relay x.1 x.2 = relay y.1 y.2 from by
    rintro ⟨p,⟨s,hs⟩⟩ ⟨q,⟨t,ht⟩⟩ e
    change ofProd turnHomeo (p,s) = ofProd turnHomeo (q,t) at e
    obtain ⟨n,eq,act⟩ := (ofProd_eq_iff turnHomeo).mp e
    change s = t + (n:ℝ) at eq
    change (turnHomeo ^ n) p = q at act
    change relay p s = relay q t
    have low : -1 ≤ n := by exact_mod_cast (show (-1:ℝ) ≤ n by linarith [hs.1,ht.2])
    have high : n ≤ 1 := by exact_mod_cast (show (n:ℝ) ≤ 1 by linarith [hs.2,ht.1])
    interval_cases n
    · norm_num at eq
      have es : s = 0 := by linarith [hs.1,ht.2]
      have et : t = 1 := by linarith [hs.1,ht.2]
      have ep : turnHomeo q = p := by
        rw [← act,zpow_neg_one]
        exact turnHomeo.apply_symm_apply p
      rw [es,et,(ends _).1,(ends _).2,ep]
    · simp at eq act
      rw [eq,act]
    norm_num at eq act
    rw [show s = 1 by linarith [hs.2,ht.1],show t = 0 by linarith [hs.2,ht.1],
      (ends _).1,(ends _).2,act])

#guard_msgs (drop info) in
#check (show Topology.IsQuotientMap chart from by
  have hc : Continuous chart :=
    (continuous_ofProd turnHomeo).comp (show Continuous (fun z : Driver × unitInterval =>
      (z.1,(z.2:ℝ))) by fun_prop)
  apply Topology.IsQuotientMap.of_surjective_continuous _ hc
  intro z
  obtain ⟨p,t,ht,h⟩ := exists_rep_Ico turnHomeo z
  exact ⟨(p,⟨t,ht.1,ht.2.le⟩),h.symm⟩)

variable (quot : Topology.IsQuotientMap chart)
  (fit : ∀ x y, chart x = chart y → relay x.1 x.2 = relay y.1 y.2)

#guard_msgs (drop info) in
#check (show ∃ B : Stage → Banks, Continuous B ∧ showsBanks B from by
  let f (z : Driver × unitInterval) := relay z.1 z.2
  obtain ⟨rep,right⟩ := quot.surjective.hasRightInverse
  let B := f ∘ rep
  have factor : B ∘ chart = f := funext fun x => fit _ x (right _)
  refine ⟨B,?_,?_⟩
  · rw [quot.continuous_iff,factor]
    have c := cont.comp (show Continuous (fun z : Driver × unitInterval => (z.1,(z.2:ℝ))) by fun_prop)
    simp only [Function.comp_def] at c
    exact c
  intro p t ht
  change B (chart (p,⟨t,ht⟩)) = f (p,⟨t,ht⟩)
  exact congrFun factor _)
end

section
variable (B : Stage → Banks) (hc : Continuous B) (showB : showsBanks B)
  (level : ∀ p t, intensity (relay p t).1 + intensity (relay p t).2 = 2)
  (unique : ∀ t : ℝ, t < 1 → Function.Injective (fun p => relay p t))

-- The joint reading is a continuous embedding. In particular
-- it specifies the full state, hence also the past and future.
#guard_msgs (drop info) in
#check (show Topology.IsClosedEmbedding (fun z : Stage => (phase turnHomeo z,B z)) ∧
    ∀ z, intensity (B z).1 + intensity (B z).2 = 2 from by
  constructor
  · apply ((continuous_phase turnHomeo).prodMk hc).isClosedEmbedding
    intro x y eq
    obtain ⟨p,s,hs,rfl⟩ := exists_rep_Ico turnHomeo x
    obtain ⟨q,t,ht,rfl⟩ := exists_rep_Ico turnHomeo y
    obtain ⟨clock,bank⟩ := Prod.mk.inj eq
    rw [phase_ofProd,phase_ofProd] at clock
    have same : s = t := (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (a := 0) (p := (1:ℝ)) (by simpa using hs) (by simpa using ht)).mp clock
    subst t
    rw [showB _ _ ⟨hs.1,hs.2.le⟩,showB _ _ ⟨hs.1,hs.2.le⟩] at bank
    rw [unique s hs.2 bank]
  intro z
  obtain ⟨p,t,ht,rfl⟩ := exists_rep_Ico turnHomeo z
  rw [showB _ _ ⟨ht.1,ht.2.le⟩]
  exact level p t)
end

section
variable (B : Stage → Banks) (showB : showsBanks B)
  (start : ∀ p, relay p 0 = (tone p,0)) (allWords : Function.Surjective heard)

-- Phase zero is the return event. The two banks display the
-- exact tones there, with an empty second bank. Every two-sided
-- sequence occurs under the same continuous flow.
#guard_msgs (drop info) in
#check (show
    (∀ p t, phase turnHomeo ((suspensionFlow turnHomeo).act t (zeroSection turnHomeo p)) = 0 ↔
      ∃ n : ℤ, (n : ℝ) = t) ∧
    ∀ w : ℤ → Bool, ∃ p, ∀ i : ℤ,
      B ((suspensionFlow turnHomeo).act i (zeroSection turnHomeo p)) =
        (tone ((turnMap ^ i) p),0) ∧ readSide ((turnMap ^ i) p).2 = w i from by
  constructor
  · intro p t
    rw [zeroSection,suspensionFlow_act_ofProd,zero_add,phase_ofProd,AddCircle.coe_eq_zero_iff]
    simp [zsmul_eq_mul]
  intro w
  obtain ⟨p,rfl⟩ := allWords w
  refine ⟨p,fun i => ⟨?_,rfl⟩⟩
  have act (n : ℤ) : (turnHomeo ^ n) p = (turnMap ^ n) p := by
    induction n using Int.induction_on generalizing p with
    | zero => rfl
    | succ n ih =>
      rw [zpow_add_one,zpow_add_one,Homeomorph.mul_apply,Equiv.Perm.mul_apply,ih]
      rfl
    | pred n ih =>
      rw [zpow_sub_one,zpow_sub_one,Homeomorph.mul_apply,Equiv.Perm.mul_apply,ih]
      rfl
  rw [zeroSection,suspensionFlow_act_ofProd,ofProd_add_int,act,
    showB _ 0 (by simp),start])
end

-- No continuous map on the whole compact state space can
-- report the two driver angles correctly at every return.
-- Such a map would give the forbidden deformation above.
section
variable (obstruction : ¬ ∃ H : unitInterval × Driver → Driver, Continuous H ∧
    (∀ p, H (0,p) = p) ∧ (∀ p, H (1,p) = driver.T p))

#guard_msgs (drop info) in
#check (show ¬ ∃ read : Stage → Driver, Continuous read ∧
    ∀ p, read (zeroSection turnHomeo p) = p from by
  rintro ⟨read,cont,correct⟩
  let S := suspensionFlow turnHomeo
  let H (z : unitInterval × Driver) := read (S.act z.1 (zeroSection turnHomeo z.2))
  apply obstruction
  refine ⟨H,?_,?_,?_⟩
  · have c := cont.comp (S.continuous_act.comp
      ((continuous_subtype_val.comp (continuous_fst (Y := Driver) (X := unitInterval))).prodMk
        ((continuous_zeroSection turnHomeo).comp continuous_snd)))
    exact c
  · intro p
    change read (S.act 0 (zeroSection turnHomeo p)) = p
    rw [S.map_zero,correct]
  intro p
  have eq := congrFun (zeroSection_equivariant turnHomeo) p
  change read ((suspensionFlow turnHomeo).act 1 (zeroSection turnHomeo p)) = _
  rw [← show zeroSection turnHomeo (turnHomeo p) =
    (suspensionFlow turnHomeo).act 1 (zeroSection turnHomeo p) from eq,correct]
  rfl)
end

/-! ### Do the banks require a separate phase reading?

Both endpoint tones have squared amplitude two. This fixes a
relation between the cross term of the banks and the intensity
of the second bank. Whenever that bank is nonzero, the relation
determines the fractional cycle. At zero we must distinguish a
return from a stationary pair.
-/

private def crossTerm (z : Banks) : ℝ := ∑ i, z.1 i * z.2 i

private def balanceAt (t : ℝ) (z : Banks) : Prop :=
  let u := (1-t)^2
  let v := t^2
  2*u*v*crossTerm z = (u^2-v^2)*intensity z.2

section
variable (level : ∀ p, intensity (tone p) = 2)
  (pos : ∀ t : ℝ, 0 < ((1-t)^2)^2 + (t^2)^2)

#guard_msgs (drop info) in
#check (show ∀ p t, balanceAt t (relay p t) from by
  intro p t
  let u := (1-t)^2
  let v := t^2
  let c := u^2*v^2/(u^2+v^2)
  have d : 0 < u^2+v^2 := pos t
  have law (x y : ℝ) :
      let a := (u^2*x+v^2*y)/(u^2+v^2)
      let b := u*v*(x-y)/(u^2+v^2)
      2*u*v*(a*b) - (u^2-v^2)*b^2 = c*(x^2-y^2) := by
    intro a b
    unfold a b c
    field_simp
    ring
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => law (tone p i) (tone (turnHomeo p) i))
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_sub_distrib] at eq
  change 2*u*v*crossTerm (relay p t) - (u^2-v^2)*intensity (relay p t).2 =
    c*(intensity (tone p)-intensity (tone (turnHomeo p))) at eq
  rw [level,level,sub_self,mul_zero] at eq
  exact sub_eq_zero.mp eq)
end

#guard_msgs (drop info) in
#check (show ∀ (z : Banks) (s t : ℝ), 0 < s → s < 1 → 0 < t → t < 1 →
    z.2 ≠ 0 → balanceAt s z → balanceAt t z → s = t from by
  intro z s t hs ls ht lt ex a b
  have light : 0 < intensity z.2 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ex
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
  let u := (1-s)^2
  let v := s^2
  let r := (1-t)^2
  let w := t^2
  change 2*u*v*crossTerm z = (u^2-v^2)*intensity z.2 at a
  change 2*r*w*crossTerm z = (r^2-w^2)*intensity z.2 at b
  have _l := sub_pos.mpr ls
  have _h := sub_pos.mpr lt
  have plus : 0 < u*r+v*w := by unfold u v r w; positivity
  have dif : u*w-v*r = 0 := by
    apply mul_right_cancel₀ light.ne'
    apply mul_right_cancel₀ plus.ne'
    linear_combination u*v*b - r*w*a
  have nonzero : 0 < (1-s)*t+s*(1-t) := by positivity
  apply sub_eq_zero.mp
  apply mul_right_cancel₀ nonzero.ne'
  unfold u v r w at dif
  linear_combination -dif)

private def blankBank : Prop :=
  ∀ p t, t ∈ Set.Ico (0:ℝ) 1 →
    ((relay p t).2 = 0 ↔ t = 0 ∨ turnHomeo p = p) ∧
    ((relay p t).2 = 0 → relay p t = (tone p,0))

section
variable (inj : Function.Injective tone) (start : ∀ p, relay p 0 = (tone p,0))
  (pos : ∀ t : ℝ, 0 < ((1-t)^2)^2 + (t^2)^2)

#guard_msgs (drop info) in
#check (show blankBank from by
  intro p t ht
  have fixed (e : turnHomeo p = p) : relay p t = (tone p,0) := by
    let u := (1-t)^2
    let v := t^2
    have d : 0 < u^2+v^2 := pos t
    unfold relay
    rw [e]
    apply Prod.ext
    · funext i
      change (u^2*tone p i + v^2*tone p i)/(u^2+v^2) = tone p i
      rw [div_eq_iff d.ne']
      ring
    simp [funext_iff]
  have zero (h : (relay p t).2 = 0) : t = 0 ∨ turnHomeo p = p := by
    by_cases hz : t = 0
    · exact Or.inl hz
    right
    apply inj
    funext i
    have eq := congrFun h i
    change (1-t)^2*t^2*(tone p i-tone (turnHomeo p) i)/(((1-t)^2)^2+(t^2)^2) = 0 at eq
    rw [div_eq_zero_iff,or_iff_left (pos t).ne'] at eq
    have u : (1-t)^2*t^2 ≠ 0 := mul_ne_zero (pow_ne_zero _ (sub_pos.mpr ht.2).ne')
      (pow_ne_zero _ hz)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left u)).symm
  have output (h : t = 0 ∨ turnHomeo p = p) : relay p t = (tone p,0) := by
    rcases h with rfl | e
    · exact start p
    exact fixed e
  exact ⟨⟨zero,fun h => congrArg Prod.snd (output h)⟩,fun h => output (zero h)⟩)
end

-- Equality of bank readings loses only the phase along a
-- stationary pair. At any moving pair the banks separate all
-- fractional phases, including the instant of return.
private def sameBanks : Prop :=
  ∀ p q s t, s ∈ Set.Ico (0:ℝ) 1 → t ∈ Set.Ico (0:ℝ) 1 →
    (relay p s = relay q t ↔ p = q ∧ (s = t ∨ turnHomeo p = p))

section
variable (inj : Function.Injective tone)
  (pick : ∀ t : ℝ, t < 1 → Function.Injective (fun p => relay p t))
  (blank : blankBank) (law : ∀ p t, balanceAt t (relay p t))
  (unique : ∀ (z : Banks) (s t : ℝ), 0 < s → s < 1 → 0 < t → t < 1 →
    z.2 ≠ 0 → balanceAt s z → balanceAt t z → s = t)

#guard_msgs (drop info) in
#check (show sameBanks from by
  intro p q s t hs ht
  constructor
  · intro h
    by_cases empty : (relay p s).2 = 0
    · have also : (relay q t).2 = 0 := h ▸ empty
      have sig := ((blank p s hs).2 empty).symm.trans (h.trans ((blank q t ht).2 also))
      have ep : p = q := inj (congrArg Prod.fst sig)
      subst q
      have left := (blank p s hs).1.mp empty
      have right := (blank p t ht).1.mp also
      exact ⟨rfl,by grind⟩
    have ls : 0 < s := lt_of_le_of_ne hs.1 (fun e => empty ((blank p s hs).1.mpr (.inl e.symm)))
    have lt : 0 < t := lt_of_le_of_ne ht.1 (fun e => empty (by
      rw [h]; exact (blank q t ht).1.mpr (.inl e.symm)))
    have eq := unique _ s t ls hs.2 lt ht.2 empty (law p s) (h.symm ▸ law q t)
    subst t
    exact ⟨pick _ hs.2 h,.inl rfl⟩
  rintro ⟨rfl,rfl | fixed⟩
  · rfl
  rw [(blank p s hs).2 ((blank p s hs).1.mpr (.inr fixed)),
      (blank p t ht).2 ((blank p t ht).1.mpr (.inr fixed))])
end

section
variable (B : Stage → Banks) (view : showsBanks B) (blank : blankBank) (same : sameBanks)

-- Losing the phase on a stationary pair changes no later or
-- earlier bank reading. Off stationary trajectories, the second
-- bank alone marks the returns by vanishing.
#guard_msgs (drop info) in
#check (show
    (∀ x y, B x = B y → ∀ r : ℝ,
      B ((suspensionFlow turnHomeo).act r x) = B ((suspensionFlow turnHomeo).act r y)) ∧
    (∀ z, (B z).2 = 0 ↔ phase turnHomeo z = 0 ∨
      ∀ r : ℝ, B ((suspensionFlow turnHomeo).act r z) = B z) from by
  have rest (p) (hp : turnHomeo p = p) (t : ℝ) :
      B (ofProd turnHomeo (p,t)) = (tone p,0) := by
    have stays (i : ℤ) : (turnHomeo ^ i) p = p := by
      induction i using Int.induction_on with
      | zero => rfl
      | succ n ih => rw [zpow_add_one,Homeomorph.mul_apply,hp,ih]
      | pred n ih =>
        have back : turnHomeo.symm p = p := turnHomeo.symm_apply_eq.mpr hp.symm
        rw [zpow_sub_one,Homeomorph.mul_apply]
        change (turnHomeo ^ (-(n:ℤ))) (turnHomeo.symm p) = p
        rw [back,ih]
    have h : Int.fract t ∈ Set.Ico (0:ℝ) 1 := ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
    rw [ofProd_floor_fract,stays,view _ _ ⟨h.1,h.2.le⟩]
    exact (blank _ _ h).2 ((blank _ _ h).1.mpr (.inr hp))
  constructor
  · intro x y
    obtain ⟨p,s,hs,rfl⟩ := exists_rep_Ico turnHomeo x
    obtain ⟨q,t,ht,rfl⟩ := exists_rep_Ico turnHomeo y
    rw [view p s ⟨hs.1,hs.2.le⟩,view q t ⟨ht.1,ht.2.le⟩,same p q s t hs ht]
    rintro ⟨rfl,rfl | hp⟩ r
    · rfl
    rw [suspensionFlow_act_ofProd,suspensionFlow_act_ofProd,rest p hp,rest p hp]
  intro z
  obtain ⟨p,s,hs,rfl⟩ := exists_rep_Ico turnHomeo z
  have phaseZero : phase turnHomeo (ofProd turnHomeo (p,s)) = 0 ↔ s = 0 := by
    rw [phase_ofProd]
    exact AddCircle.coe_eq_zero_iff_of_mem_Ico hs
  rw [phaseZero]
  constructor
  · intro empty
    rw [view _ _ ⟨hs.1,hs.2.le⟩] at empty
    rcases (blank _ _ hs).1.mp empty with h | hp
    · exact .inl h
    exact .inr fun r => by rw [suspensionFlow_act_ofProd,rest p hp,rest p hp]
  have first : (B (ofProd turnHomeo (p,0))).2 = 0 := by
    rw [view _ _ (by simp)]
    exact (blank _ _ (by simp)).1.mpr (.inl rfl)
  rintro (rfl | fixed)
  · exact first
  rw [← fixed (-s),suspensionFlow_act_ofProd,add_neg_cancel]
  exact first)
end

-- Construct a jointly continuous, reversible flow directly
-- on the attainable bank readings. No choice of a particular
-- fractional phase can affect this flow.
private def bankState (B : Stage → Banks) (x : Stage) : Set.range B :=
  ⟨B x,x,rfl⟩

section
variable (B : Stage → Banks) (cont : Continuous B)
  (future : ∀ x y, B x = B y → ∀ r : ℝ,
      B ((suspensionFlow turnHomeo).act r x) = B ((suspensionFlow turnHomeo).act r y))

#guard_msgs (drop info) in
#check (show ∃ F : Unification.MeanDimensionFlow.Flow (Set.range B), ∀ r x,
    F.act r (bankState B x) = bankState B ((suspensionFlow turnHomeo).act r x) from by
  let S := suspensionFlow turnHomeo
  let πB := bankState B
  have onto : Function.Surjective πB := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  have hc : Continuous πB := cont.subtype_mk _
  obtain ⟨lift,right⟩ := onto.hasRightInverse
  let move (r : ℝ) (b : Set.range B) := πB (S.act r (lift b))
  have agree (r) (x) : move r (πB x) = πB (S.act r x) :=
    Subtype.ext (future _ _ (congrArg Subtype.val (right (πB x))) r)
  refine ⟨⟨move,?_,?_,?_⟩,agree⟩
  · intro b
    obtain ⟨x,rfl⟩ := onto b
    exact (agree _ _).trans (congrArg πB (S.map_zero x))
  · intro r t b
    obtain ⟨x,rfl⟩ := onto b
    rw [agree (r+t) x,agree r x,agree t (S.act r x),S.map_add]
  let q := Prod.map (id : ℝ → ℝ) πB
  have proper : IsProperMap q := isProperMap_id.prodMap hc.isProperMap
  have surj : Function.Surjective q := by
    rintro ⟨r,b⟩
    obtain ⟨x,rfl⟩ := onto b
    exact ⟨(r,x),rfl⟩
  have quot := proper.isClosedMap.isQuotientMap proper.continuous surj
  apply quot.continuous_iff.mpr
  have eq : (fun z : ℝ × Set.range B => move z.1 z.2) ∘ q =
      πB ∘ (fun z : ℝ × Stage => S.act z.1 z.2) := funext fun _ => agree _ _
  rw [eq]
  exact hc.comp S.continuous_act)
end

-- A constant report need not come from a stationary pair.
-- The two positive angles 5π/8 and 7π/8 trade places at each
-- step. Their negatives give the other constant word.
#guard_msgs (drop info) in
#check (show ∀ b : Bool, ∃ p, turnHomeo p ≠ p ∧ ∀ i, heard p i = b from by
  intro b
  let a := if b then Real.pi else -Real.pi
  let x := 5*a/8
  let y := 7*a/8
  let p : Driver := (↑x,↑y)
  let q : Driver := (↑y,↑x)
  have zero : (↑(2*a) : Real.Angle) = 0 := by
    cases b <;> simp [a,Real.Angle.coe_two_pi]
  have e : turnMap p = q := by
    refine Prod.ext rfl ?_
    change (6:ℕ) • (↑y : Real.Angle) - ↑x = ↑x
    rw [← Real.Angle.natCast_mul_eq_nsmul,← Real.Angle.coe_sub,
      show (6:ℕ)*y - x = x + (2*a+2*a) by push_cast; unfold x y; ring,
      Real.Angle.coe_add,Real.Angle.coe_add,zero,add_zero,add_zero]
  have f : turnMap q = p := by
    refine Prod.ext rfl ?_
    change (6:ℕ) • (↑x : Real.Angle) - ↑y = ↑y
    rw [← Real.Angle.natCast_mul_eq_nsmul,← Real.Angle.coe_sub,
      show (6:ℕ)*x - y = y + 2*a by push_cast; unfold x y; ring,
      Real.Angle.coe_add,zero,add_zero]
  have xval : (↑x : Real.Angle).toReal = x := by
    apply Real.Angle.toReal_coe_eq_self_iff.mpr
    cases b <;> simp [x,a] <;> constructor <;> linarith [Real.pi_pos]
  have yval : (↑y : Real.Angle).toReal = y := by
    apply Real.Angle.toReal_coe_eq_self_iff.mpr
    cases b <;> simp [y,a] <;> constructor <;> linarith [Real.pi_pos]
  refine ⟨p,?_,?_⟩
  · intro h
    change turnMap p = p at h
    rw [e] at h
    have eq : (↑y : Real.Angle).toReal = (↑x : Real.Angle).toReal :=
      congrArg Real.Angle.toReal (congrArg Prod.fst h)
    rw [yval,xval] at eq
    cases b <;> simp [y,x,a] at eq
  intro i
  have cycle (n : ℤ) : (turnMap ^ n) p = p ∨ (turnMap ^ n) p = q := by
    induction n using Int.induction_on with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [add_comm,zpow_add,zpow_one,Equiv.Perm.mul_apply]
      rcases ih with g | g <;> rw [g] <;> first | exact .inl f | exact .inr e
    | pred n ih =>
      rw [sub_eq_add_neg,add_comm,zpow_add,zpow_neg_one,Equiv.Perm.mul_apply]
      have r : turnMap⁻¹ p = q := turnMap.symm_apply_eq.mpr f.symm
      have s : turnMap⁻¹ q = p := turnMap.symm_apply_eq.mpr e.symm
      rcases ih with g | g <;> rw [g] <;> first | exact .inl s | exact .inr r
  rw [heard]
  rcases cycle i with h | h <;> rw [h] <;> cases b <;>
    simp [p,q,readSide,xval,yval] <;> simp [x,y,a] <;> linarith [Real.pi_pos])

section
variable (allWords : Function.Surjective heard)
  (twoCycle : ∀ b : Bool, ∃ p, turnHomeo p ≠ p ∧ ∀ i, heard p i = b)

#guard_msgs (drop info) in
#check (show ∀ w : ℤ → Bool, ∃ p, turnHomeo p ≠ p ∧ heard p = w from by
  intro w
  obtain ⟨p,rfl⟩ := allWords w
  by_cases fixed : turnHomeo p = p
  · have step : turnMap p = p := fixed
    have inverse : turnMap⁻¹ p = p := turnMap.symm_apply_eq.mpr step.symm
    obtain ⟨q,hq,h⟩ := twoCycle (readSide p.2)
    refine ⟨q,hq,?_⟩
    funext i
    have stay (n : ℤ) : (turnMap ^ n) p = p := by
      induction n using Int.induction_on with
      | zero => rfl
      | succ n ih => rw [zpow_add_one,Equiv.Perm.mul_apply,step,ih]
      | pred n ih => rw [zpow_sub_one,Equiv.Perm.mul_apply,inverse,ih]
    rw [h,heard,stay]
  exact ⟨p,fixed,rfl⟩)
end

-- For every word there is a moving realisation. Read returns
-- from the second bank, then decode the tones in the first.
-- A return need not change the decoded bit.
section
variable (B : Stage → Banks) (view : showsBanks B) (inj : Function.Injective tone)
  (start : ∀ p, relay p 0 = (tone p,0))
  (moving : ∀ w : ℤ → Bool, ∃ p, turnHomeo p ≠ p ∧ heard p = w)
  (marks : ∀ z, (B z).2 = 0 ↔ phase turnHomeo z = 0 ∨
    ∀ r : ℝ, B ((suspensionFlow turnHomeo).act r z) = B z)
  (clock : ∀ p t, phase turnHomeo ((suspensionFlow turnHomeo).act t (zeroSection turnHomeo p)) = 0 ↔
    ∃ n : ℤ, (n : ℝ) = t)
  (F : Unification.MeanDimensionFlow.Flow (Set.range B))
  (act : ∀ r x, F.act r (bankState B x) = bankState B ((suspensionFlow turnHomeo).act r x))

#guard_msgs (drop info) in
#check (show ∀ w : ℤ → Bool, ∃ z : Set.range B,
    (∀ t, (F.act t z).val.2 = 0 ↔ ∃ n : ℤ, (n:ℝ) = t) ∧
    ∀ i : ℤ, ∃ p, (F.act i z).val.1 = tone p ∧ readSide p.2 = w i from by
  intro w
  obtain ⟨p,hp,rfl⟩ := moving w
  let S := suspensionFlow turnHomeo
  let x := zeroSection turnHomeo p
  refine ⟨bankState B x,?_,?_⟩
  · intro t
    rw [act]
    change (B (S.act t x)).2 = 0 ↔ _
    rw [marks,clock]
    refine or_iff_left ?_
    intro still
    have same (r : ℝ) : B (S.act r x) = B (S.act t x) := by
      have e := still (r-t)
      rw [← S.map_add,add_sub_cancel] at e
      exact e
    have eq := (same 1).trans (same 0).symm
    rw [S.map_zero] at eq
    change B (ofProd turnHomeo (p,0+1)) = B (ofProd turnHomeo (p,0)) at eq
    rw [ofProd_add_one,view _ _ (by simp),view _ _ (by simp),start,start] at eq
    exact hp (inj (congrArg Prod.fst eq))
  intro i
  clear hp
  have ep (k : ℤ) : (turnHomeo ^ k) p = (turnMap ^ k) p := by
    induction k using Int.induction_on generalizing p with
    | zero => rfl
    | succ k ih =>
      rw [zpow_add_one,zpow_add_one,Homeomorph.mul_apply,Equiv.Perm.mul_apply,ih]
      rfl
    | pred k ih =>
      rw [zpow_sub_one,zpow_sub_one,Homeomorph.mul_apply,Equiv.Perm.mul_apply,ih]
      rfl
  refine ⟨(turnMap ^ i) p,?_,rfl⟩
  rw [act]
  change (B (ofProd turnHomeo (p,0+(i:ℝ)))).1 = _
  rw [ofProd_add_int,view _ _ (by simp),start,ep])
end

/-! ### Counting by the order of bank returns

Use only moving states at the return. A stationary state
has an empty second bank throughout, so there is no least
positive return there. Each leg may have a different strictly
increasing reparametrisation onto the real line fixing zero.
Neither a duration nor an index enters the first-return test.
-/

private abbrev Moving := {p : Driver // turnMap p ≠ p}

private def returns : ReversibleWhole Moving :=
  ⟨{ toFun := fun p => ⟨turnMap p.val,fun h => p.property (turnMap.injective h)⟩
     invFun := fun p => ⟨turnMap.symm p.val,fun h => p.property (by
       rw [turnMap.apply_symm_apply] at h
       exact turnMap.symm_apply_eq.mp h.symm |>.symm)⟩
     left_inv := fun p => Subtype.ext (turnMap.symm_apply_apply _)
     right_inv := fun p => Subtype.ext (turnMap.apply_symm_apply _) }⟩

private def landing (B : Stage → Banks) (p : Moving) : Set.range B :=
  bankState B (zeroSection turnHomeo p.val)

private def followsReturns (B : Stage → Banks)
    (F : Unification.MeanDimensionFlow.Flow (Set.range B))
    (ρ : Moving → ℝ ≃o ℝ) (T : Moving → Moving) : Prop :=
  ∀ p, ∃ t, IsLeast {r : ℝ | 0 < r ∧ (F.act (ρ p r) (landing B p)).val.2 = 0} t ∧
    F.act (ρ p t) (landing B p) = landing B (T p)

section
variable (B : Stage → Banks) (view : showsBanks B) (inj : Function.Injective tone)
  (start : ∀ p, relay p 0 = (tone p,0)) (blank : blankBank)
  (F : Unification.MeanDimensionFlow.Flow (Set.range B))
  (act : ∀ r x, F.act r (bankState B x) = bankState B ((suspensionFlow turnHomeo).act r x))

#guard_msgs (drop info) in
#check (show (∀ p, (landing B p).val = (tone p.val,0)) ∧
    ∀ ρ : Moving → ℝ ≃o ℝ, (∀ p, ρ p 0 = 0) →
      ∀ T, followsReturns B F ρ T ↔ T = returns.T from by
  have atZero (p : Moving) : (landing B p).val = (tone p.val,0) := by
    change B (ofProd turnHomeo (p.val,0)) = _
    rw [view _ _ (by simp),start]
  refine ⟨atZero,?_⟩
  intro ρ origin
  have first : followsReturns B F ρ returns.T := by
    intro p
    have step : F.act 1 (landing B p) = landing B (returns.T p) := by
      unfold landing
      rw [act,zeroSection,suspensionFlow_act_ofProd,ofProd_add_one]
      rfl
    refine ⟨(ρ p).symm 1,⟨⟨?_,?_⟩,?_⟩,?_⟩
    · rw [← (ρ p).lt_iff_lt,origin,OrderIso.apply_symm_apply]
      norm_num
    · rw [OrderIso.apply_symm_apply,step,atZero]
    · rintro r ⟨hr,empty⟩
      rw [← (ρ p).le_iff_le,OrderIso.apply_symm_apply]
      by_contra! h
      have pos : 0 < ρ p r := (origin p) ▸ (ρ p).strictMono hr
      rw [landing,act,zeroSection,suspensionFlow_act_ofProd,zero_add] at empty
      change (B (ofProd turnHomeo (p.val,ρ p r))).2 = 0 at empty
      rw [view _ _ ⟨pos.le,h.le⟩] at empty
      exact p.property (((blank _ _ ⟨pos.le,h⟩).1.mp empty).resolve_left pos.ne')
    rw [OrderIso.apply_symm_apply,step]
  intro T
  refine ⟨?_,fun h => h.symm ▸ first⟩
  intro follows
  funext p
  obtain ⟨s,hs,es⟩ := follows p
  obtain ⟨t,ht,et⟩ := first p
  rw [hs.unique ht] at es
  have eq := congrArg Subtype.val (es.symm.trans et)
  rw [atZero,atZero] at eq
  exact Subtype.ext (inj (congrArg Prod.fst eq)))
end

-- At a return, decode the first bank only. Its two unit
-- signals give the previous and current side. The tag selects
-- how much of that information reaches the receiving bit.
private def bankCut {T : Type} (B : Stage → Banks) (tag : Bool → Bool → T) :
    FiniteCut Moving (Bool × T) Bool :=
  ⟨fun p =>
    let q := Function.invFun tone (landing B p).val.1
    (readSide q.2,tag (readSide q.1) (readSide q.2)),fun _ o => o.1⟩

private def readsReturns {T : Type} (B : Stage → Banks) (tag : Bool → Bool → T) (a : ℝ) : Prop :=
  ∀ (p : Moving) (z : Reports), heard p.val = z.1 → ∀ k,
    (bankCut B tag).obs (returns.T^[k] p) = (tagged tag).obs ((reports a).T^[k] z)

section
variable (B : Stage → Banks) (inj : Function.Injective tone)
  (atZero : ∀ p : Moving, (landing B p).val = (tone p.val,0))

#guard_msgs (drop info) in
#check (show ∀ {T} (tag : Bool → Bool → T) a, readsReturns B tag a from by
  intro T tag a p z h k
  have pair (x : Moving) (y : Reports) (eq : heard x.val = y.1) :
      (bankCut B tag).obs x = (tagged tag).obs y := by
    have read : Function.invFun tone (tone x.val) = x.val :=
      Function.leftInverse_invFun inj x.val
    simp only [bankCut,atZero,read,tagged,← eq]
    rw [heard,heard,zpow_neg_one]
    rfl
  apply pair
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    funext i
    change readSide ((turnMap ^ i) (turnMap (returns.T^[k] p).val)).2 =
      ((reports a).T^[k] z).1 (i+1)
    rw [← ih,heard,zpow_add_one,Equiv.Perm.mul_apply])
end

section
variable (B : Stage → Banks) (moving : ∀ w : ℤ → Bool, ∃ p, turnHomeo p ≠ p ∧ heard p = w)
  {T : Type} (tag : Bool → Bool → T) (a : ℝ) (same : readsReturns B tag a)

-- Both directions matter for the count. A moving source
-- realises every report sequence, even a constant one. Hence
-- the two descriptions give exactly the same compatible
-- memories and the same possible observations at every index.
#guard_msgs (drop info) in
#check (show ∀ m n,
    let W := returns.toForwardWhole
    let V := (reports a).toForwardWhole
    let C := bankCut B tag
    let D := tagged tag
    (∀ p z, heard p.val = z.1 → recordAtF W C m n p = recordAtF V D m n z) ∧
    (∀ o, compatibleMem W C m n o = compatibleMem V D m n o) ∧
    (cutCount W C m).count n = (cutCount V D m).count n from by
  intro m n W V C D
  have matchMem (p : Moving) (z : Reports) (h : heard p.val = z.1) (k) :
      recordAtF W C m k p = recordAtF V D m k z := by
    cases k with
    | zero => rfl
    | succ k =>
      change (C.obs (W.T^[k] p)).1 = (D.obs (V.T^[k] z)).1
      exact congrArg Prod.fst (same p z h k)
  have old (k o) : compatibleMem W C m k o = compatibleMem V D m k o := by
    ext b
    rw [mem_compatibleMem,mem_compatibleMem]
    constructor
    · rintro ⟨p,hb,ho⟩
      let z : Reports := (heard p.val,0)
      exact ⟨z,(matchMem p z rfl k).symm.trans hb,(same p z rfl k).symm.trans ho⟩
    rintro ⟨z,hb,ho⟩
    obtain ⟨p,active,h⟩ := moving z.1
    let q : Moving := ⟨p,active⟩
    exact ⟨q,(matchMem q z h k).trans hb,(same q z h k).trans ho⟩
  refine ⟨fun p z h => matchMem p z h n,old n,?_⟩
  rw [ExchangeSpace.count_eq_sum,ExchangeSpace.count_eq_sum]
  apply Finset.sum_congr rfl
  intro k _
  have seen : realizedObs W C k = realizedObs V D k := by
    ext o
    constructor
    · rintro ⟨p,ho⟩
      let z : Reports := (heard p.val,0)
      exact ⟨z,(same p z rfl k).symm.trans ho⟩
    rintro ⟨z,ho⟩
    obtain ⟨p,active,h⟩ := moving z.1
    exact ⟨⟨p,active⟩,(same ⟨p,active⟩ z h k).trans ho⟩
  have bits (o) : stepMergedBitsAt W C m k o = stepMergedBitsAt V D m k o := by
    unfold stepMergedBitsAt
    rw [postUpdateMem_eq,postUpdateMem_eq,old]
    rfl
  unfold stepMergedBits
  simp only [seen,bits])
end

-- Apply the previous two tag counts to any first-return
-- implementation. The elapsed parameter between two events
-- plays no role. Both receivers display the same bit. The
-- counts use all compatible starts, not a single trajectory.
section
variable (B : Stage → Banks) (F : Unification.MeanDimensionFlow.Flow (Set.range B))
  (next : ∀ ρ : Moving → ℝ ≃o ℝ, (∀ p, ρ p 0 = 0) →
    ∀ T, followsReturns B F ρ T ↔ T = returns.T)
  (a : ℝ)
  (transfer : ∀ {T} (tag : Bool → Bool → T) m k,
    (cutCount returns.toForwardWhole (bankCut B tag) m).count k =
      (cutCount (reports a).toForwardWhole (tagged tag) m).count k)
  (counts : ∀ m n,
    (cutCount (reports a).toForwardWhole (tagged (fun _ _ => ())) m).count (n+1) = n ∧
    (cutCount (reports a).toForwardWhole (tagged (fun b c => xor b c)) m).count (n+1) = 0)

#guard_msgs (drop info) in
#check (show ∀ (ρ : Moving → ℝ ≃o ℝ), (∀ p, ρ p 0 = 0) →
    ∀ W : ForwardWhole Moving, followsReturns B F ρ W.T →
    ∀ m n,
      let C := bankCut B (fun _ _ => ())
      let D := bankCut B (fun b c => xor b c)
      (∀ p, recordAtF W C m (n+1) p = recordAtF W D m (n+1) p) ∧
      (cutCount W C m).count (n+1) = n ∧
      (cutCount W D m).count (n+1) = 0 from by
  rintro ρ origin ⟨step⟩ h m n C D
  have eq : step = returns.T := (next ρ origin _).mp h
  subst step
  exact ⟨fun _ => rfl,(transfer _ m _).trans (counts m n).1,
    (transfer _ m _).trans (counts m n).2⟩)
end

end
end PhaseRegistration
