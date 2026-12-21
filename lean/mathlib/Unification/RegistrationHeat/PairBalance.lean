import Unification.RegistrationHeat.ThermalDigits

/-!
# A reversible contact that selects the ladder law

A two-state probe exchanges one quantum with the ladder. Its incoming
excitation odds q are fixed and its state is independent of the ladder.
Only the ladder marginal is required to return after contact.
-/

namespace Unification.RegistrationCore.ThermalDigits.PairBalance

open Filter Topology Landauer MeasurementAsErasure Unification.Unruh InfiniteLadder
open PhaseOrbit.Retarded.Tape.Hidden.Exchange.PhaseFlow.Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Scatter.WaveSpace.Joint.Spectrum
open Shared Shared.Ladder

noncomputable section

def contact : ℕ × Bool → ℕ × Bool
  | (0,false) => (0,false)
  | (n+1,false) => (n,true)
  | (n,true) => (n+1,false)

theorem reversible : Function.Involutive contact := by
  rintro ⟨n,b⟩
  cases b <;> cases n <;> simp [contact]

theorem conserves (s : ℕ × Bool) :
    (contact s).1 + (contact s).2.toNat = s.1 + s.2.toNat := by
  obtain ⟨n,b⟩ := s
  cases b <;> cases n <;> rfl

variable (P : LadderState ℕ) {q : ℝ}

def incoming (q : ℝ) (s : ℕ × Bool) :=
  P.p s.1 * (if s.2 then q else 1) / (1 + q)

def Stationary (q : ℝ) : Prop :=
  ∀ n : ℕ, incoming P q (contact (n,false)) + incoming P q (contact (n,true)) = P.p n

theorem balance (hq : 0 < q) :
    Stationary P q ↔ ∀ n, P.p (n+1) = q * P.p n := by
  have pos : 0 < 1 + q := by positivity
  constructor
  · intro h n
    induction n with
    | zero =>
      have e := h 0
      simp [incoming,contact] at e
      field_simp at e
      linarith
    | succ n ih =>
      have e := h (n+1)
      simp [incoming,contact] at e
      field_simp at e
      linarith
  · intro h n
    cases n with
    | zero =>
      simp [incoming,contact,h]
      field_simp
    | succ n =>
      simp [incoming,contact,h]
      field_simp

theorem powers_law (hq : 0 < q) (st : Stationary P q) (n : ℕ) :
    P.p n = P.p 0 * q ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [(balance P hq).mp st n,ih,pow_succ]; ring

theorem ground (hq : 0 < q) (st : Stationary P q) : P.p 0 = 1 - q := by
  have shift : HasSum (fun n => P.p (n+1)) (1 - P.p 0) := by
    simpa using (hasSum_nat_add_iff' 1).mpr P.hasSum
  have scale := P.hasSum.mul_left q
  simp only [← (balance P hq).mp st,mul_one] at scale
  linarith [shift.unique scale]

theorem subcritical (hq : 0 < q) (st : Stationary P q) : q < 1 := by
  have pos : P.p 0 ≠ 0 := by
    intro z
    have e : P.p = fun _ => 0 := by
      funext n
      rw [powers_law P hq st n,z,zero_mul]
    have s := P.hasSum
    rw [e] at s
    exact one_ne_zero (s.unique hasSum_zero)
  linarith [lt_of_le_of_ne (P.nonneg 0) pos.symm, ground P hq st]

theorem classification (hq : 0 < q) :
    Stationary P q ↔ ∀ n, P.p n = (1 - q) * q ^ n := by
  constructor
  · intro st n
    rw [powers_law P hq st n,ground P hq st]
  · intro e
    apply (balance P hq).mpr
    intro n
    rw [e,e,pow_succ]
    ring

theorem joint (hq : 0 < q) (st : Stationary P q) (s : ℕ × Bool) :
    incoming P q (contact s) = incoming P q s := by
  obtain ⟨n,b⟩ := s
  cases b <;> cases n <;> simp [contact,incoming,(balance P hq).mp st,mul_comm]

/-- Every step uses a fresh probe with the same odds. -/
def Run (A : ℕ → LadderState ℕ) (q : ℝ) : Prop :=
  ∀ t n : ℕ, (A (t+1)).p n = incoming (A t) q (contact (n,false)) +
    incoming (A t) q (contact (n,true))

def mean (A : ℕ → LadderState ℕ) (n N : ℕ) :=
  (∑ t ∈ Finset.range N, (A t).p n) / (N : ℝ)

variable {A : ℕ → LadderState ℕ}

theorem shift (A : ℕ → LadderState ℕ) (n : ℕ) :
    Tendsto (fun N => (∑ t ∈ Finset.range N, (A (t+1)).p n) / (N : ℝ) - mean A n N)
      atTop (𝓝 0) := by
  have vanish (f : ℕ → LadderState ℕ) :
      Tendsto (fun N : ℕ => (f N).p n / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      (fun N => div_nonneg ((f N).nonneg n) (by positivity))
      (fun N => div_le_div_of_nonneg_right ((f N).le_one n) (by positivity))
  have lim := (vanish A).sub (vanish (fun _ => A 0))
  rw [sub_zero] at lim
  apply lim.congr'
  filter_upwards with N
  simp only [mean,← sub_div]
  exact congrArg (· / (N : ℝ)) (Finset.sum_range_sub (fun t => (A t).p n) N).symm
    |>.trans (by rw [Finset.sum_sub_distrib])

/-- No stationarity of individual snapshots is assumed. The pointwise
limits must form a probability law, so no mass escapes to infinity. -/
theorem long_run (run : Run A q)
    (obs : ∀ n, Tendsto (mean A n) atTop (𝓝 (P.p n))) : Stationary P q := by
  have limb (s : ℕ × Bool) :
      Tendsto (fun N : ℕ => (∑ t ∈ Finset.range N, incoming (A t) q s) / (N : ℝ))
        atTop (𝓝 (incoming P q s)) := by
    apply (((obs s.1).mul_const (if s.2 then q else 1)).div_const (1+q)).congr'
    filter_upwards with N
    simp only [incoming,mean,← Finset.sum_div,← Finset.sum_mul]
    ring
  intro n
  have e := (shift A n).add (obs n)
  simp only [zero_add,sub_add_cancel] at e
  apply tendsto_nhds_unique _ e
  apply ((limb (contact (n,false))).add (limb (contact (n,true)))).congr'
  filter_upwards with N
  unfold Run at run
  simp only [run,
    Finset.sum_add_distrib,add_div]

variable {B : ℕ} [NeZero B]

theorem residues (hq : 0 < q) (st : Stationary P q) {k : ℕ} (x : Fin k → Fin B) :
    HasSum (fun j : ℕ => P.p (index x + B ^ k * j)) ((record B hq k).prob x) := by
  simp only [(classification P hq).mp st]
  exact geometric_record hq (subcritical P hq st) x

/-- Only residue-class readout is supplied. No independence of digits is required. -/
def Observed (μ : ∀ k : ℕ, ProbDist (Fin k → Fin B)) : Prop :=
  ∀ k x, HasSum (fun j : ℕ => P.p (index x + B ^ k * j)) ((μ k).prob x)

variable {μ : ∀ k : ℕ, ProbDist (Fin k → Fin B)}

theorem digits (hq : 0 < q) (st : Stationary P q) (obs : Observed P μ) :
    μ = record B hq := by
  funext k
  apply ProbDist.ext
  intro x
  exact (obs k x).unique (residues P hq st x)

theorem selection {T : ℝ} [Fact (0 < T)] {m : ℕ} {L : Law T} (h : 1 < B)
    (hm : 0 < m) (law : Represents m L) (hq : 0 < q) (st : Stationary P q)
    (obs : Observed P μ) (w : ℕ → ℕ) :
    (∀ k, separates L B w k ∧ Passive w (μ k)) ↔ w = fun t => B ^ t := by
  rw [digits P hq st obs]
  exact schedule h hm law hq (subcritical P hq st) w

theorem limit (h : 1 < B) (hq : 0 < q) (st : Stationary P q) (obs : Observed P μ) :
    Tendsto (fun k => shannonEntropy (μ k)) atTop (𝓝 (boseEntropy (meanOccupation q))) := by
  rw [digits P hq st obs]
  exact entropy_limit h hq (subcritical P hq st)

theorem observed_schedule {T : ℝ} [Fact (0 < T)] {m : ℕ} {L : Law T} (h : 1 < B)
    (hm : 0 < m) (law : Represents m L) (hq : 0 < q) (run : Run A q)
    (conv : ∀ n, Tendsto (mean A n) atTop (𝓝 (P.p n))) (obs : Observed P μ)
    (w : ℕ → ℕ) :
    q < 1 ∧ (∀ n, P.p n = (1 - q) * q ^ n) ∧
    ((∀ k, separates L B w k ∧ Passive w (μ k)) ↔ w = fun t => B ^ t) ∧
    Tendsto (fun k => shannonEntropy (μ k)) atTop (𝓝 (boseEntropy (meanOccupation q))) := by
  have st := long_run P run conv
  exact ⟨subcritical P hq st,(classification P hq).mp st,
    selection P h hm law hq st obs w,limit P h hq st obs⟩

#print axioms reversible
#print axioms conserves
#print axioms balance
#print axioms powers_law
#print axioms ground
#print axioms subcritical
#print axioms classification
#print axioms joint
#print axioms residues
#print axioms digits
#print axioms selection
#print axioms limit
#print axioms shift
#print axioms long_run
#print axioms observed_schedule
end
end Unification.RegistrationCore.ThermalDigits.PairBalance
