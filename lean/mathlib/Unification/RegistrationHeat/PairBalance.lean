import Mathlib.Analysis.Normed.Group.Tannery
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

def below (P : LadderState ℕ) (n : ℕ) := ∑ i ∈ Finset.range n, P.p i

theorem transport (run : Run A q) (t n : ℕ) :
    below (A (t+1)) (n+1) =
      (q * below (A t) n + below (A t) (n+2)) / (1+q) := by
  induction n with
  | zero =>
    simp [below,Finset.sum_range_succ,run t,contact,incoming]
    ring
  | succ n ih =>
    have step (S : LadderState ℕ) (k : ℕ) :
        below S (k+1) = below S k + S.p k := Finset.sum_range_succ _ _
    rw [step _ (n+1),ih,step (A t) n,step (A t) (n+2),run t]
    simp only [incoming,contact,Bool.false_eq_true,↓reduceIte]
    ring

/-- An exponential bound with a freely chosen tail tolerance. The constant
depends on the initial distribution and may grow as the tolerance shrinks. -/
theorem envelope (hq : 0 < q) (run : Run A q) {D : ℕ → LadderState ℕ}
    (other : Run D q) {r a ε C : ℝ} (hr : 0 < r) (ha : 0 < a)
    (eig : a * r * (1+q) = q + r^2) (he : 0 < ε) (hc : 0 ≤ C)
    (init : ∀ n, |below (A 0) n - below (D 0) n| ≤ ε + C * r^n) (t n : ℕ) :
    |below (A t) n - below (D t) n| ≤ ε + C * r^n * a^t := by
  induction t generalizing n with
  | zero => simpa using init n
  | succ t ih =>
    cases n with
    | zero => simp only [below,Finset.range_zero,Finset.sum_empty,sub_self,abs_zero]; positivity
    | succ n =>
      have den : 0 < 1+q := by positivity
      rw [transport run,transport other,← sub_div,abs_div,abs_of_pos den,div_le_iff₀ den]
      rw [show ∀ x y z w : ℝ, q*x+y-(q*z+w) = q*(x-z)+(y-w) by intros; ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_pos hq]
      refine (add_le_add (mul_le_mul_of_nonneg_left (ih n) hq.le) (ih (n+2))).trans ?_
      rw [pow_add r n 2,pow_succ r,pow_succ a]
      exact le_of_eq (by linear_combination -C * r^n * a^t * eig)

theorem coalescence (hq : 0 < q) (lt : q < 1) (run : Run A q)
    {D : ℕ → LadderState ℕ} (other : Run D q) (n : ℕ) :
    Tendsto (fun t => below (A t) n - below (D t) n) atTop (𝓝 0) := by
  let r := (1+q)/2
  let a := (q+r^2)/(r*(1+q))
  have hr : 0 < r := by unfold r; positivity
  have small : r < 1 := by unfold r; linarith
  have ha : 0 < a := by unfold a; positivity
  have eig : a * r * (1+q) = q+r^2 := by unfold a; field_simp
  have decay : a < 1 := by
    apply (div_lt_one (by positivity : 0 < r*(1+q))).mpr
    nlinarith [mul_pos (show 0 < r-q by unfold r; linarith) (sub_pos.mpr small)]
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have half := half_pos he
  have tail : Tendsto (fun k => below (A 0) k - below (D 0) k) atTop (𝓝 0) := by
    simpa only [below,sub_self] using (A 0).hasSum.tendsto_sum_nat.sub (D 0).hasSum.tendsto_sum_nat
  obtain ⟨K,hK⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp tail (ε/2) half)
  let C := (r^K)⁻¹
  have hc : 0 ≤ C := by unfold C; positivity
  have init (k : ℕ) : |below (A 0) k - below (D 0) k| ≤ ε/2 + C*r^k := by
    rcases le_total K k with big|little
    · have h := hK k big
      rw [Real.dist_eq,sub_zero] at h
      exact h.le.trans (le_add_of_nonneg_right (by positivity))
    have bounds (S : LadderState ℕ) : 0 ≤ below S k ∧ below S k ≤ 1 := by
      exact ⟨Finset.sum_nonneg fun i _ => S.nonneg i,
        (S.summable.sum_le_tsum (Finset.range k) (fun i _ => S.nonneg i)).trans_eq S.tsum_eq⟩
    have one : 1 ≤ C*r^k := by
      unfold C
      rw [inv_mul_eq_div,le_div_iff₀ (by positivity),one_mul]
      exact pow_le_pow_of_le_one hr.le small.le little
    exact abs_le.mpr ⟨by linarith [bounds (A 0),bounds (D 0)],
      by linarith [bounds (A 0),bounds (D 0)]⟩
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le decay).const_mul (C*r^n)
  rw [mul_zero] at lim
  filter_upwards [lim.eventually (gt_mem_nhds half)] with t ht
  rw [Real.dist_eq,sub_zero]
  exact (envelope hq run other hr ha eig half hc init t n).trans_lt (by linarith)

theorem converges (hq : 0 < q) (lt : q < 1) (run : Run A q) (n : ℕ) :
    Tendsto (fun t => (A t).p n) atTop (𝓝 ((geom q hq.le lt).p n)) := by
  let G := geom q hq.le lt
  have st : Stationary G q := (classification G hq).mpr fun _ => rfl
  have other : Run (fun _ => G) q := fun _ i => (st i).symm
  have diff := (coalescence hq lt run other (n+1)).sub (coalescence hq lt run other n)
  have e := diff.add_const (G.p n)
  rw [sub_zero,zero_add] at e
  apply e.congr'
  filter_upwards with t
  simp only [below,Finset.sum_range_succ]
  ring

theorem averages (hq : 0 < q) (lt : q < 1) (run : Run A q) (n : ℕ) :
    Tendsto (mean A n) atTop (𝓝 ((geom q hq.le lt).p n)) := by
  unfold mean
  simpa only [div_eq_inv_mul] using (converges hq lt run n).cesaro


/-- The sum of absolute population errors is twice total variation distance. -/
theorem total_variation (hq : 0 < q) (lt : q < 1) (run : Run A q) :
    Tendsto (fun t => ∑' n, |(A t).p n - (geom q hq.le lt).p n|) atTop (𝓝 0) := by
  let G := geom q hq.le lt
  let f (t n : ℕ) := |(A t).p n - G.p n| - (A t).p n
  have bound (t n : ℕ) : ‖f t n‖ ≤ G.p n := by
    rw [Real.norm_eq_abs]
    unfold f
    have := (A t).nonneg n
    have := G.nonneg n
    rcases le_total ((A t).p n) (G.p n) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have point (n : ℕ) : Tendsto (f · n) atTop (𝓝 (-G.p n)) := by
    have e : Tendsto (fun t => (A t).p n) atTop (𝓝 (G.p n)) := converges hq lt run n
    simpa only [sub_self,abs_zero,zero_sub] using ((e.sub_const (G.p n)).abs.sub e)
  have lim := tendsto_tsum_of_dominated_convergence (f := f) (g := fun n => -G.p n)
    G.summable point (Eventually.of_forall bound)
  have e := lim.add_const 1
  rw [tsum_neg,G.tsum_eq,neg_add_cancel] at e
  apply e.congr'
  filter_upwards with t
  have hf : Summable (f t) := Summable.of_norm_bounded G.summable (bound t)
  rw [← (A t).tsum_eq,← hf.tsum_add (A t).summable]
  exact tsum_congr fun n => sub_add_cancel _ _

/-- Register probabilities at a fixed depth converge without first
averaging over contact number. -/
theorem readout (hq : 0 < q) (lt : q < 1) (run : Run A q)
    (R : ℕ → ∀ k : ℕ, ProbDist (Fin k → Fin B)) (obs : ∀ t, Observed (A t) (R t))
    (k : ℕ) (x : Fin k → Fin B) :
    Tendsto (fun t => (R t k).prob x) atTop (𝓝 ((record B hq k).prob x)) := by
  let G := geom q hq.le lt
  let u := fun j : ℕ => index x + B ^ k * j
  have inj : Function.Injective u := by
    intro i j e
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.pos_of_ne_zero (NeZero.ne B)) k)
      (Nat.add_left_cancel e)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [(total_variation hq lt run).eventually (gt_mem_nhds he)] with t ht
  let d := fun n => (A t).p n - G.p n
  have hs : Summable (fun n => |d n|) := ((A t).summable.sub G.summable).abs
  have s : HasSum (fun j => d (u j)) ((R t k).prob x - (record B hq k).prob x) :=
    (obs t k x).sub (geometric_record hq lt x)
  rw [Real.dist_eq,← s.tsum_eq]
  change |∑' j, d (u j)| < ε
  rw [← Real.norm_eq_abs]
  have sub : Summable (fun j => ‖d (u j)‖) := s.summable.norm
  exact (norm_tsum_le_tsum_norm sub).trans_lt
    ((Summable.tsum_le_tsum_of_inj u inj (fun _ _ => abs_nonneg _)
      (fun j => (Real.norm_eq_abs (d (u j))).le) sub hs).trans_lt ht)

theorem register_entropy (hq : 0 < q) (lt : q < 1) (run : Run A q)
    (R : ℕ → ∀ k : ℕ, ProbDist (Fin k → Fin B)) (obs : ∀ t, Observed (A t) (R t))
    (k : ℕ) :
    Tendsto (fun t => shannonEntropy (R t k)) atTop (𝓝 (shannonEntropy (record B hq k))) := by
  unfold shannonEntropy
  exact tendsto_finsetSum _ fun x _ =>
    Real.continuous_negMulLog.continuousAt.tendsto.comp (readout hq lt run R obs k x)

/-- Take the contact limit first at fixed depth, then increase register depth.
No convergence of the untruncated entropy at finite contact number is used. -/
theorem thermal_readout {T : ℝ} [Fact (0 < T)] {m : ℕ} {L : Law T} (h : 1 < B)
    (hm : 0 < m) (law : Represents m L) (hq : 0 < q) (lt : q < 1) (run : Run A q)
    (R : ℕ → ∀ k : ℕ, ProbDist (Fin k → Fin B)) (obs : ∀ t, Observed (A t) (R t))
    (w : ℕ → ℕ) :
    ∃ ν : ∀ k : ℕ, ProbDist (Fin k → Fin B),
      (∀ k x, Tendsto (fun t => (R t k).prob x) atTop (𝓝 ((ν k).prob x))) ∧
      (∀ k, Tendsto (fun t => shannonEntropy (R t k)) atTop (𝓝 (shannonEntropy (ν k)))) ∧
      Tendsto (fun k => shannonEntropy (ν k)) atTop (𝓝 (boseEntropy (meanOccupation q))) ∧
      ((∀ k, separates L B w k ∧ Passive w (ν k)) ↔ w = fun t => B ^ t) := by
  exact ⟨record B hq,readout hq lt run R obs,register_entropy hq lt run R obs,
    entropy_limit h hq lt,schedule h hm law hq lt w⟩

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
#print axioms transport
#print axioms envelope
#print axioms coalescence
#print axioms converges
#print axioms averages
#print axioms total_variation
#print axioms readout
#print axioms register_entropy
#print axioms thermal_readout
end
end Unification.RegistrationCore.ThermalDigits.PairBalance
