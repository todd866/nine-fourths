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

namespace Supply

abbrev Bits (n : ℕ) := Fin n → Bool

def split (n : ℕ) : (ℕ × Bits (n+1)) ≃ (Bool × ℕ × Bits n) where
  toFun s := (s.2 0,s.1,fun i => s.2 i.succ)
  invFun s := (s.2.1,Fin.cons s.1 s.2.2)
  left_inv := by rintro ⟨i,w⟩; simp; funext j; cases j using Fin.cases <;> simp
  right_inv := by rintro ⟨b,i,w⟩; simp

def hit (n : ℕ) : Equiv.Perm (Bool × ℕ × Bits n) where
  toFun s := ((contact (s.2.1,s.1)).2,(contact (s.2.1,s.1)).1,s.2.2)
  invFun s := ((contact (s.2.1,s.1)).2,(contact (s.2.1,s.1)).1,s.2.2)
  left_inv := by rintro ⟨b,i,w⟩; simp [reversible (i,b)]
  right_inv := by rintro ⟨b,i,w⟩; simp [reversible (i,b)]

/-- Newest bit first. Run the older contacts before using the head.
The output contains every spent probe in the same order. -/
def scatter : (n : ℕ) → Equiv.Perm (ℕ × Bits n)
  | 0 => Equiv.refl _
  | n+1 => (split n).trans (((Equiv.refl Bool).prodCongr (scatter n)).trans
      ((hit n).trans (split n).symm))

theorem rewind {n : ℕ} (j : ℕ) (b : Bool) (w : Bits n) :
    (scatter (n+1)).symm (j,Fin.cons b w) =
      let old := (scatter n).symm ((contact (j,b)).1,w)
      (old.1,Fin.cons (contact (j,b)).2 old.2) := by
  simp [scatter,split,hit]

def bit (q : ℝ) (b : Bool) := (if b then q else 1) / (1+q)

def source (hq : 0 < q) (n : ℕ) : LadderState (Bits n) where
  p w := ∏ i, bit q (w i)
  nonneg w := Finset.prod_nonneg fun i _ => by unfold bit; split <;> positivity
  hasSum := by
    have e : ∑ b, bit q b = 1 := by
      rw [Fintype.sum_bool]
      simp only [bit,↓reduceIte,Bool.false_eq_true]
      field_simp
      ring
    suffices (∑ w : Bits n, ∏ i, bit q (w i)) = 1 by rw [← this]; exact hasSum_fintype _
    rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => bit q b)]
    simp only [e,Finset.prod_const_one]

def output (hq : 0 < q) (n : ℕ) : LadderState (ℕ × Bits n) where
  p s := (P.prod (source hq n)).p ((scatter n).symm s)
  nonneg _ := (P.prod (source hq n)).nonneg _
  hasSum := (scatter n).symm.hasSum_iff.mpr (P.prod (source hq n)).hasSum

theorem extend (hq : 0 < q) {n : ℕ} (b : Bool) (w : Bits n) :
    (source hq (n+1)).p (Fin.cons b w) = bit q b * (source hq n).p w := by
  simp [source,Fin.prod_univ_succ]

theorem consistent (hq : 0 < q) {n : ℕ} (w : Bits n) :
    ∑ b : Bool, (source hq (n+1)).p (Fin.cons b w) = (source hq n).p w := by
  rw [Fintype.sum_bool,extend,extend]
  simp [bit]
  field_simp
  ring

theorem path (hq : 0 < q) {n : ℕ} (j : ℕ) (b : Bool) (w : Bits n) :
    (output P hq (n+1)).p (j,Fin.cons b w) =
      (output P hq n).p ((contact (j,b)).1,w) * bit q (contact (j,b)).2 := by
  simp only [output,LadderState.prod,rewind,extend]
  ring

def ladder (hq : 0 < q) (n : ℕ) : LadderState ℕ where
  p j := ∑ w, (output P hq n).p (j,w)
  nonneg _ := Finset.sum_nonneg fun _ _ => (output P hq n).nonneg _
  hasSum := (output P hq n).hasSum.prod_fiberwise fun _ => hasSum_fintype _

theorem marginal (hq : 0 < q) (n j : ℕ) (b : Bool) :
    (∑ w : Bits n, (output P hq (n+1)).p (j,Fin.cons b w)) =
      incoming (ladder P hq n) q (contact (j,b)) := by
  simp only [path,← Finset.sum_mul,incoming,ladder,bit,mul_div_assoc]

theorem realizes (hq : 0 < q) : Run (ladder P hq) q := by
  intro n j
  change (∑ w, (output P hq (n+1)).p (j,w)) = _
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp,
    Fintype.sum_prod_type,Fintype.sum_bool,← marginal,← marginal,add_comm]
  rfl

theorem thermal (hq : 0 < q) (lt : q < 1) :
    Tendsto (fun n => ∑' j, |(ladder P hq n).p j - (geom q hq.le lt).p j|)
      atTop (𝓝 0) :=
  total_variation hq lt (realizes P hq)


theorem starts (hq : 0 < q) (j : ℕ) : (ladder P hq 0).p j = P.p j := by
  simp [ladder,output,scatter,LadderState.prod,source]

theorem invariant (hq : 0 < q) (st : Stationary P q) (n : ℕ) (s : ℕ × Bits n) :
    (output P hq n).p s = (P.prod (source hq n)).p s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨j,w⟩ := s
    obtain ⟨⟨b,v⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).surjective w
    change (output P hq (n+1)).p (j,Fin.cons b v) =
      (P.prod (source hq (n+1))).p (j,Fin.cons b v)
    rw [path,ih]
    simp only [LadderState.prod,extend]
    have e := joint P hq st (j,b)
    simp only [incoming,mul_div_assoc] at e
    unfold bit
    linear_combination (source hq n).p v * e

/-- Distinguishability of two initial populations is exactly preserved
when the entire outgoing word is kept. -/
theorem preserved (Q : LadderState ℕ) (hq : 0 < q) (n : ℕ) :
    (∑' s, |(output P hq n).p s - (output Q hq n).p s|) = ∑' j, |P.p j - Q.p j| := by
  let f := fun s : ℕ × Bits n => |P.p s.1 - Q.p s.1| * (source hq n).p s.2
  have hs : Summable (fun j => |P.p j - Q.p j|) := (P.summable.sub Q.summable).abs
  have e : HasSum f ((∑' j, |P.p j - Q.p j|) * 1) :=
    hasSum_mul_prod (f := fun j => |P.p j - Q.p j|) (g := (source hq n).p) hs.hasSum (source hq n).hasSum
  rw [mul_one] at e
  rw [← e.tsum_eq,← (scatter n).symm.tsum_eq f]
  apply tsum_congr
  intro s
  simp only [output,LadderState.prod,← sub_mul,abs_mul,f,
    abs_of_nonneg ((source hq n).nonneg _)]

theorem contrast (hq : 0 < q) (lt : q < 1) (n : ℕ) :
    (∑' s, |(output P hq n).p s - ((geom q hq.le lt).prod (source hq n)).p s|) =
      ∑' j, |P.p j - (geom q hq.le lt).p j| := by
  have st : Stationary (geom q hq.le lt) q := (classification _ hq).mpr fun _ => rfl
  simpa only [invariant _ hq st] using preserved P (geom q hq.le lt) hq n

/-- A single initial population mismatch gives a uniform positive lower
bound at every depth for the full state, alongside local convergence. -/
theorem separation (hq : 0 < q) (lt : q < 1) (j : ℕ)
    (diff : P.p j ≠ (geom q hq.le lt).p j) :
    Tendsto (fun n => ∑' i, |(ladder P hq n).p i - (geom q hq.le lt).p i|) atTop (𝓝 0) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ,
      ε ≤ ∑' s, |(output P hq n).p s - ((geom q hq.le lt).prod (source hq n)).p s| := by
  refine ⟨thermal P hq lt,_,abs_pos.mpr (sub_ne_zero.mpr diff),fun n => ?_⟩
  rw [contrast P hq lt]
  have hs : Summable (fun i => |P.p i - (geom q hq.le lt).p i|) :=
    (P.summable.sub (geom q hq.le lt).summable).abs
  exact hs.le_tsum j (fun _ _ => abs_nonneg _)

#print axioms rewind
#print axioms extend
#print axioms consistent
#print axioms path
#print axioms marginal
#print axioms realizes
#print axioms thermal
#print axioms starts
#print axioms invariant
#print axioms preserved
#print axioms contrast
#print axioms separation


/-- Rewind from a candidate terminal level. The observer uses zero,
the smallest possible candidate, without seeing the actual ladder. -/
def estimate {n : ℕ} (w : Bits n) (j : ℕ) := ((scatter n).symm (j,w)).1

theorem ordered_estimate {n : ℕ} (w : Bits n) : Monotone (estimate w) := by
  induction n with
  | zero => exact monotone_id
  | succ n ih =>
    obtain ⟨⟨b,v⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).surjective w
    intro i j le
    change estimate (Fin.cons b v) i ≤ estimate (Fin.cons b v) j
    simp only [estimate,rewind]
    apply ih v
    cases b <;> cases i <;> cases j <;> simp [contact] <;> omega

theorem forward {n : ℕ} (i : ℕ) (b : Bool) (v : Bits n) :
    scatter (n+1) (i,Fin.cons b v) =
      let s := scatter n (i,v)
      let p := contact (s.1,b)
      (p.1,Fin.cons p.2 s.2) := by
  simp [scatter,split,hit]

theorem exact_rewind {n : ℕ} (i : ℕ) (v : Bits n) :
    estimate (scatter n (i,v)).2 (scatter n (i,v)).1 = i := by
  simp [estimate]

theorem improves {n : ℕ} (i : ℕ) (b : Bool) (v : Bits n) :
    estimate (scatter n (i,v)).2 0 ≤ estimate (scatter (n+1) (i,Fin.cons b v)).2 0 ∧
    estimate (scatter (n+1) (i,Fin.cons b v)).2 0 ≤ i := by
  constructor
  · rw [forward]
    simp only [estimate,rewind]
    exact ordered_estimate _ (Nat.zero_le _)
  · exact (ordered_estimate _ (Nat.zero_le _)).trans_eq (exact_rewind i (Fin.cons b v))

theorem ambiguous (n i : ℕ) :
    scatter n (i,fun _ => true) = (i+n,fun _ => false) := by
  induction n with
  | zero => simp [scatter,funext_iff]
  | succ n ih =>
    have e (b : Bool) : (fun _ : Fin (n+1) => b) = Fin.cons b (fun _ => b) := by
      funext j
      cases j using Fin.cases <;> simp
    rw [e true,forward,ih,e false]
    simp [contact,Nat.add_assoc]

def factor (r : ℝ) (b : Bool) := if b then r else r⁻¹

/-- If the estimate is still wrong the path never reached zero, so
the exponential weight evolves without boundary corrections. -/
theorem missed {n : ℕ} (i : ℕ) (v : Bits n) {r : ℝ} (hr : 1 < r)
    (bad : estimate (scatter n (i,v)).2 0 ≠ i) :
    r ^ (scatter n (i,v)).1 = r^i * ∏ j, factor r (v j) := by
  induction n with
  | zero => simp [scatter]
  | succ n ih =>
    obtain ⟨⟨b,w⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).surjective v
    change estimate (scatter (n+1) (i,Fin.cons b w)).2 0 ≠ i at bad
    have old : estimate (scatter n (i,w)).2 0 ≠ i := by
      have := improves i b w
      omega
    have nz : (scatter n (i,w)).1 ≠ 0 := by
      intro z
      exact old (z ▸ exact_rewind i w)
    change r ^ (scatter (n+1) (i,Fin.cons b w)).1 = r^i * ∏ j, factor r ((Fin.cons b w : Bits (n+1)) j)
    rw [forward,Fin.prod_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    rw [mul_comm (factor r b),← mul_assoc,← ih w old]
    cases h : (scatter n (i,w)).1 with
    | zero => contradiction
    | succ k =>
      have rp : 0 < r := by linarith
      cases b <;> simp [contact,factor,pow_succ]
      field_simp

def risk (hq : 0 < q) (i n : ℕ) :=
  ∑ v : Bits n, if estimate (scatter n (i,v)).2 0 = i then 0 else (source hq n).p v

theorem risk_bounds (hq : 0 < q) (i n : ℕ) :
    0 ≤ risk hq i n ∧ risk hq i n ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun v _ => by split; exact le_rfl; exact (source hq n).nonneg v
  · have e := (source hq n).tsum_eq
    rw [tsum_fintype] at e
    exact (Finset.sum_le_sum fun v _ => by split; exact (source hq n).nonneg v; exact le_rfl).trans_eq e

def rate (q r : ℝ) := (q*r + r⁻¹)/(1+q)

theorem risk_bound (hq : 0 < q) (i n : ℕ) {r : ℝ} (hr : 1 < r) :
    risk hq i n ≤ r^i * rate q r ^ n := by
  have pos : 0 < r := by linarith
  have e : ∑ b : Bool, bit q b * factor r b = rate q r := by
    rw [Fintype.sum_bool]
    simp [bit,factor,rate]
    ring
  calc
    _ ≤ ∑ v : Bits n, r^i * ∏ j, (bit q (v j) * factor r (v j)) := by
      unfold risk
      refine Finset.sum_le_sum fun v _ => ?_
      rw [Finset.prod_mul_distrib,mul_comm (∏ j, bit q (v j)),← mul_assoc]
      have h := (source hq n).nonneg v
      change _ ≤ _ * (source hq n).p v
      split
      · exact mul_nonneg (mul_nonneg (by positivity)
          (Finset.prod_nonneg fun j _ => by unfold factor; split <;> positivity)) h
      next bad =>
          rw [← missed i v hr bad]
          exact le_mul_of_one_le_left h (one_le_pow₀ hr.le)
    _ = _ := by
      rw [← Finset.mul_sum,← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => bit q b * factor r b)]
      simp only [e,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem reliable (hq : 0 < q) (lt : q < 1) (i : ℕ) :
    Tendsto (risk hq i) atTop (𝓝 0) := by
  let r := (1+q)/(2*q)
  have hr : 1 < r := (one_lt_div (by positivity : 0 < 2*q)).mpr (by linarith)
  have rp : 0 < r := by linarith
  have qr : q*r < 1 := by unfold r; field_simp; linarith
  have low : 0 ≤ rate q r := by unfold rate; positivity
  have high : rate q r < 1 := by
    apply (div_lt_one (by positivity : 0 < 1+q)).mpr
    apply lt_of_mul_lt_mul_right _ rp.le
    rw [add_mul,inv_mul_cancel₀ rp.ne']
    nlinarith [mul_pos (sub_pos.mpr hr) (sub_pos.mpr qr)]
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one low high).const_mul (r^i)
  rw [mul_zero] at lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun n => (risk_bounds hq i n).1) (fun n => risk_bound hq i n hr)

theorem recovery (hq : 0 < q) (lt : q < 1) :
    Tendsto (fun n => ∑' i, P.p i * risk hq i n) atTop (𝓝 0) := by
  have point (i : ℕ) : Tendsto (fun n => P.p i * risk hq i n) atTop (𝓝 0) := by
    simpa using (reliable hq lt i).const_mul (P.p i)
  have bound (n i : ℕ) : ‖P.p i * risk hq i n‖ ≤ P.p i := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (P.nonneg i) (risk_bounds hq i n).1)]
    exact mul_le_of_le_one_right (P.nonneg i) (risk_bounds hq i n).2
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
    (f := fun n i => P.p i * risk hq i n) (g := fun _ => 0)
    P.summable point (Eventually.of_forall bound)

def errorAt (hq : 0 < q) {n : ℕ} (read : Bits n → ℕ) (i : ℕ) :=
  ∑ v : Bits n, if read (scatter n (i,v)).2 = i then 0 else (source hq n).p v

theorem finite_floor (hq : 0 < q) {n : ℕ} (read : Bits n → ℕ) {i j : ℕ} (ne : i ≠ j) :
    (q / (1+q))^n ≤ max (errorAt hq read i) (errorAt hq read j) := by
  have lower (k : ℕ) (miss : read (fun _ => false) ≠ k) :
      (q / (1+q))^n ≤ errorAt hq read k := by
    let v : Bits n := fun _ => true
    let loss (w : Bits n) := if read (scatter n (k,w)).2 = k then 0 else (source hq n).p w
    have e : loss v = (q / (1+q))^n := by
      simp [loss,v,ambiguous,miss,source,bit,div_pow]
    rw [← e]
    exact Finset.single_le_sum (f := loss)
      (fun w _ => by unfold loss; split; exact le_rfl; exact (source hq n).nonneg w)
      (Finset.mem_univ v)
  by_cases a : read (fun _ => false) = i
  · exact le_max_of_le_right (lower j (by rw [a]; exact ne))
  · exact le_max_of_le_left (lower i a)

theorem at_ground {n : ℕ} (i : ℕ) (v : Bits n) (z : (scatter n (i,v)).1 = 0) :
    estimate (scatter n (i,v)).2 0 = i := by
  simpa only [z] using exact_rewind i v

theorem retained {n : ℕ} (i : ℕ) (v : Bits n) (b : Bool)
    (ok : estimate (scatter n (i,v)).2 0 = i) :
    estimate (scatter (n+1) (i,Fin.cons b v)).2 0 = i := by
  have h := improves i b v
  omega

theorem local_and_recorded (hq : 0 < q) (lt : q < 1) :
    Tendsto (fun n => ∑' j, |(ladder P hq n).p j - (geom q hq.le lt).p j|) atTop (𝓝 0) ∧
    Tendsto (fun n => ∑' i, P.p i * errorAt hq (fun w : Bits n => estimate w 0) i)
      atTop (𝓝 0) :=
  ⟨thermal P hq lt,recovery P hq lt⟩

#print axioms ordered_estimate
#print axioms forward
#print axioms exact_rewind
#print axioms improves
#print axioms ambiguous
#print axioms missed
#print axioms risk_bounds
#print axioms risk_bound
#print axioms reliable
#print axioms recovery
#print axioms finite_floor
#print axioms at_ground
#print axioms retained
#print axioms local_and_recorded


namespace Counter

/-- The first counter is the estimate. The second counts how many
new excited outputs can be absorbed before the estimate increases. -/
def update (s : ℕ × ℕ) (b : Bool) : ℕ × ℕ :=
  if b then if s.2 = 0 then (s.1+1,0) else (s.1,s.2-1)
  else (s.1,s.2+1)

def scan : {n : ℕ} → Bits n → ℕ × ℕ
  | 0, _ => (0,0)
  | _+1, w => update (scan (fun i => w i.succ)) (w 0)

theorem step {n : ℕ} (w : Bits n) (b : Bool) :
    scan (Fin.cons b w : Bits (n+1)) = update (scan w) b := by
  simp [scan]

theorem formula {n : ℕ} (w : Bits n) (j : ℕ) :
    estimate w j = (scan w).1 + (j - (scan w).2) := by
  induction n generalizing j with
  | zero => simp [estimate,scatter,scan]
  | succ n ih =>
    obtain ⟨⟨b,v⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).surjective w
    have e : estimate (Fin.cons b v) j = estimate v (contact (j,b)).1 := by
      simp only [estimate,rewind]
    change estimate (Fin.cons b v) j = (scan (Fin.cons b v : Bits (n+1))).1 +
      (j - (scan (Fin.cons b v : Bits (n+1))).2)
    rw [e,ih,step]
    cases b <;> cases j <;> simp [contact,update] <;> split_ifs <;> simp <;> omega

theorem sufficient (hq : 0 < q) (lt : q < 1) :
    Tendsto (fun n => ∑' i, P.p i * errorAt hq (fun w : Bits n => (scan w).1) i)
      atTop (𝓝 0) := by
  simpa only [formula,Nat.zero_sub,add_zero] using (local_and_recorded P hq lt).2

/-- j further excited outputs test the response to terminal level j. -/
def more : {n : ℕ} → Bits n → (j : ℕ) → Bits (n+j)
  | _,w,0 => w
  | _,w,j+1 => Fin.cons true (more w j)

theorem probe {n : ℕ} (w : Bits n) (j k : ℕ) :
    estimate (more w j) k = estimate w (k+j) := by
  induction j generalizing k with
  | zero => rfl
  | succ j ih =>
    have e : estimate (more w (j+1)) k = estimate (more w j) (k+1) := by
      change estimate (Fin.cons true (more w j) : Bits (n+j+1)) k = _
      simp [estimate,rewind,contact]
    rw [e,ih,show k+1+j = k+(j+1) by omega]

theorem distinguish {n : ℕ} (v w : Bits n) :
    (∀ j, estimate (more v j) 0 = estimate (more w j) 0) ↔ scan v = scan w := by
  simp only [probe,zero_add]
  simp only [formula]
  constructor
  · intro h
    have a := h 0
    have b := h ((scan v).2 + (scan w).2)
    exact Prod.ext (by omega) (by omega)
  · intro h j
    rw [h]

def Fits (n : ℕ) (s : ℕ × ℕ) : Prop :=
  s.1+s.2 ≤ n ∧ (s.1+s.2)%2 = n%2

theorem reachable (n a b : ℕ) :
    (∃ w : Bits n, scan w = (a,b)) ↔ Fits n (a,b) := by
  induction n generalizing a b with
  | zero =>
    simp only [Fits,scan]
    constructor
    · rintro ⟨_,e⟩
      simp at e
      omega
    · intro h
      exact ⟨fun _ => false,Prod.ext (by simp; omega) (by simp; omega)⟩
  | succ n ih =>
    constructor
    · rintro ⟨w,e⟩
      obtain ⟨⟨c,v⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).surjective w
      have f := (ih (scan v).1 (scan v).2).mp ⟨v,rfl⟩
      change scan (Fin.cons c v : Bits (n+1)) = (a,b) at e
      rw [step] at e
      simp only [Fits] at f ⊢
      cases c
      · simp [update] at e; omega
      · simp [update] at e; split_ifs at e <;> simp at e <;> omega
    · simp only [Fits]
      intro h
      cases b with
      | succ b =>
        obtain ⟨v,e⟩ := (ih a b).mpr (by simp only [Fits]; omega)
        exact ⟨Fin.cons false v,by rw [step,e]; rfl⟩
      | zero =>
        cases a with
        | succ a =>
          obtain ⟨v,e⟩ := (ih a 0).mpr (by simp only [Fits]; omega)
          exact ⟨Fin.cons true v,by rw [step,e]; rfl⟩
        | zero =>
          obtain ⟨v,e⟩ := (ih 0 1).mpr (by simp only [Fits]; omega)
          exact ⟨Fin.cons true v,by rw [step,e]; rfl⟩

abbrev Grid (n : ℕ) := Fin (n/2+1) × Fin ((n+1)/2+1)

/-- Fold the two possible parities of the first counter into a rectangle. -/
def unpack (n : ℕ) (g : Grid n) : ℕ × ℕ :=
  if g.1.val + g.2.val ≤ n/2 then (2*g.1.val,2*g.2.val+n%2)
  else (2*(n/2-g.1.val)+1,2*((n+1)/2-g.2.val)+(1-n%2))

theorem valid (n : ℕ) (g : Grid n) : Fits n (unpack n g) := by
  have := g.1.isLt
  have := g.2.isLt
  unfold unpack Fits
  split <;> simp only <;> omega

theorem unique (n : ℕ) : Function.Injective (unpack n) := by
  intro g h e
  have := g.1.isLt
  have := g.2.isLt
  have := h.1.isLt
  have := h.2.isLt
  unfold unpack at e
  split_ifs at e <;> simp only [Prod.mk.injEq] at e <;>
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem covers {n : ℕ} (a b : ℕ) (h : Fits n (a,b)) :
    ∃ g : Grid n, unpack n g = (a,b) := by
  simp only [Fits] at h
  by_cases even : a%2 = 0
  · refine ⟨(⟨a/2,by omega⟩,⟨b/2,by omega⟩),?_⟩
    simp only [unpack]
    split <;> simp only [Prod.mk.injEq] <;> omega
  · refine ⟨(⟨n/2-a/2,by omega⟩,⟨(n+1)/2-b/2,by omega⟩),?_⟩
    simp only [unpack]
    split <;> simp only [Prod.mk.injEq] <;> omega

theorem fits_scan {n : ℕ} (w : Bits n) : Fits n (scan w) :=
  (reachable n (scan w).1 (scan w).2).mp ⟨w,rfl⟩

def pack {n : ℕ} (w : Bits n) : Grid n :=
  (covers _ _ (fits_scan w)).choose

theorem unpack_pack {n : ℕ} (w : Bits n) : unpack n (pack w) = scan w :=
  (covers _ _ (fits_scan w)).choose_spec

theorem onto (n : ℕ) : Function.Surjective (pack (n := n)) := by
  intro g
  obtain ⟨w,e⟩ := (reachable n _ _).mpr (valid n g)
  exact ⟨w,unique n ((unpack_pack w).trans e)⟩

def Exact {n : ℕ} {M : Type} (store : Bits n → M) : Prop :=
  ∀ v w, store v = store w → ∀ j, estimate (more v j) 0 = estimate (more w j) 0

theorem exact_pack (n : ℕ) : Exact (pack (n := n)) := by
  intro v w e
  apply (distinguish v w).mpr
  rw [← unpack_pack v,← unpack_pack w,e]

theorem size (n : ℕ) : Fintype.card (Grid n) = (n/2+1)*((n+1)/2+1) := by
  simp [Grid]

theorem minimum {n : ℕ} {M : Type} [Fintype M] (store : Bits n → M)
    (ok : Exact store) : (n/2+1)*((n+1)/2+1) ≤ Fintype.card M := by
  choose word hw using onto n
  rw [← size n]
  apply Fintype.card_le_of_injective (fun g => store (word g))
  intro g h e
  have eq := (distinguish _ _).mp (ok _ _ e)
  apply unique n
  rw [← hw g,← hw h,unpack_pack,unpack_pack,eq]

/-- The update needs only the previous grid cell and the arriving bit. -/
def advance {n : ℕ} (g : Grid n) (b : Bool) : Grid (n+1) :=
  pack (Fin.cons b ((onto n g).choose) : Bits (n+1))

theorem online {n : ℕ} (w : Bits n) (b : Bool) :
    advance (pack w) b = pack (Fin.cons b w : Bits (n+1)) := by
  apply unique (n+1)
  unfold advance
  rw [unpack_pack,unpack_pack,step,step,← unpack_pack ((onto n (pack w)).choose),
    (onto n (pack w)).choose_spec,unpack_pack]

theorem packed_recovery (hq : 0 < q) (lt : q < 1) :
    Tendsto (fun n => ∑' i, P.p i *
      errorAt hq (fun w : Bits n => (unpack n (pack w)).1) i) atTop (𝓝 0) := by
  simpa only [unpack_pack] using sufficient P hq lt

variable {n : ℕ} (bath : ThermalBath) (μ : ProbDist (Bits n))

def reset (blank : Grid n) :=
  tightProcess bath (pushDist pack μ) (ProbDist.pointMass blank)

theorem ceiling (blank : Grid n) :
    (reset bath μ blank).heat ≤ bath.kT * Real.log (((n/2+1)*((n+1)/2+1) : ℕ) : ℝ) := by
  simp only [reset,tightProcess,shannonEntropy_pointMass,sub_zero,← size n]
  exact mul_le_mul_of_nonneg_left (shannonEntropy_le_log_card _) bath.kT_pos.le

/-- If the raw word is also cleared, discarding it while retaining its
summary and then clearing that summary costs the full word entropy. -/
def discardWord (blank : Bits n) :=
  tightProcess bath (pushDist (fun w => (w,pack w)) μ)
    (pushDist (fun w => (blank,pack w)) μ)

theorem clearing (blank : Bits n) (cell : Grid n) :
    (discardWord bath μ blank).heat + (reset bath μ cell).heat =
      bath.kT * shannonEntropy μ := by
  have a : Function.Injective (fun w : Bits n => (w,pack w)) :=
    fun _ _ e => congrArg Prod.fst e
  have b : Function.Injective (fun g : Grid n => (blank,g)) :=
    fun _ _ e => congrArg Prod.snd e
  have e := (shannonEntropy_push_eq_iff_injOn _ (pushDist pack μ)).mpr b.injOn
  rw [pushDist_pushDist] at e
  simp only [Function.comp_def] at e
  simp only [discardWord,reset,tightProcess,shannonEntropy_pointMass,sub_zero]
  rw [(shannonEntropy_push_eq_iff_injOn _ μ).mpr a.injOn,e]
  ring

theorem lower (blank : Bits n) (cell : Grid n)
    (raw : ThermodynamicProcess (Ω := Bits n × Grid n) bath)
    (summary : ThermodynamicProcess (Ω := Grid n) bath)
    (a : raw.initial = (discardWord bath μ blank).initial)
    (b : raw.final = (discardWord bath μ blank).final)
    (c : summary.initial = (reset bath μ cell).initial)
    (d : summary.final = (reset bath μ cell).final) :
    bath.kT * shannonEntropy μ ≤ raw.heat + summary.heat := by
  rw [← clearing bath μ blank cell]
  exact add_le_add (by simpa only [a,b,discardWord,tightProcess] using heat_ge_of_second_law raw)
    (by simpa only [c,d,reset,tightProcess] using heat_ge_of_second_law summary)

#print axioms step
#print axioms formula
#print axioms sufficient
#print axioms probe
#print axioms distinguish
#print axioms reachable
#print axioms valid
#print axioms unique
#print axioms covers
#print axioms fits_scan
#print axioms unpack_pack
#print axioms onto
#print axioms exact_pack
#print axioms size
#print axioms minimum
#print axioms online
#print axioms packed_recovery
#print axioms ceiling
#print axioms clearing
#print axioms lower


namespace Update

def expose (n : ℕ) : Bits (n+1) ≃ Bits n × Bool :=
  (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).symm.trans (Equiv.prodComm _ _)

def history (p : ProbDist (Bits (n+1))) := pushDist (expose n) p

def past (p : ProbDist (Bits (n+1))) := fstDist (history p)

def input (p : ProbDist (Bits (n+1))) :=
  pushDist (fun x => (pack x.1,x.2)) (history p)

def next (s : Grid n × Bool) := advance s.1 s.2

theorem implements (p : ProbDist (Bits (n+1))) :
    pushDist next (input p) = pushDist pack p := by
  unfold input history
  rw [pushDist_pushDist,pushDist_pushDist]
  congr 1
  funext w
  obtain ⟨⟨b,v⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).surjective w
  simp [expose,next,online,Fin.consEquiv]

/-- At each step the old cell and incoming bit are cleared while the
new cell is kept. The output workspace starts blank. -/
def process (p : ProbDist (Bits (n+1))) :=
  tightProcess bath ((input p).prod (ProbDist.pointMass (default : Grid (n+1))))
    ((ProbDist.pointMass (default : Grid n × Bool)).prod (pushDist next (input p)))

theorem price (p : ProbDist (Bits (n+1))) :
    (process bath p).heat =
      bath.kT * (shannonEntropy (input p) - shannonEntropy (pushDist pack p)) := by
  simp only [process,tightProcess,shannonEntropy_prod,shannonEntropy_pointMass,
    zero_add,add_zero,implements]

theorem nonnegative (p : ProbDist (Bits (n+1))) : 0 ≤ (process bath p).heat := by
  rw [price,← implements]
  exact mul_nonneg bath.kT_pos.le (sub_nonneg.mpr (shannonEntropy_push_le _ _))

/-- The extra uncertainty of the newest bit when only the old counters
are available to predict it. Entropies are measured in nats. -/
def gap (p : ProbDist (Bits (n+1))) := condEntropy (input p) - condEntropy (history p)

theorem gap_nonneg (p : ProbDist (Bits (n+1))) : 0 ≤ gap p :=
  sub_nonneg.mpr (condEntropy_le_push (history p) pack)

def cost : (k : ℕ) → ProbDist (Bits k) → ℝ
  | 0,_ => 0
  | k+1,p => cost k (past p) + (process bath p).heat

def overhead : (k : ℕ) → ProbDist (Bits k) → ℝ
  | 0,_ => 0
  | k+1,p => overhead k (past p) + gap p

theorem overhead_nonneg (k : ℕ) (p : ProbDist (Bits k)) : 0 ≤ overhead k p := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact add_nonneg (ih _) (gap_nonneg p)

theorem chain (p : ProbDist (Bits (n+1))) :
    shannonEntropy (input p) = shannonEntropy (pushDist pack (past p)) +
      (shannonEntropy p - shannonEntropy (past p)) + gap p := by
  have a := shannonEntropy_eq_add_condEntropy (input p)
  have f : fstDist (input p) = pushDist pack (past p) := fstDist_push_map_fst _ _
  rw [f] at a
  have b := shannonEntropy_eq_add_condEntropy (history p)
  have e : shannonEntropy (history p) = shannonEntropy p :=
    shannonEntropy_push_of_injective (expose n).injective _
  rw [e] at b
  unfold gap past
  unfold past at a
  linarith only [a,b]

theorem balance (k : ℕ) (p : ProbDist (Bits k)) :
    cost bath k p = bath.kT *
      (shannonEntropy p + overhead k p - shannonEntropy (pushDist pack p)) := by
  induction k with
  | zero =>
    have inj : Function.Injective (pack (n := 0)) := fun _ _ _ => Subsingleton.elim _ _
    rw [cost,overhead,shannonEntropy_push_of_injective inj,add_zero,sub_self,mul_zero]
  | succ k ih =>
    rw [cost,ih,price,chain,overhead]
    ring

theorem cycle (p : ProbDist (Bits n)) (blank : Grid n) :
    cost bath n p + (reset bath p blank).heat =
      bath.kT * (shannonEntropy p + overhead n p) := by
  rw [balance]
  simp only [reset,tightProcess,shannonEntropy_pointMass,sub_zero]
  ring

theorem floor (p : ProbDist (Bits n)) :
    bath.kT * (shannonEntropy p - Real.log (((n/2+1)*((n+1)/2+1) : ℕ) : ℝ)) ≤
      cost bath n p := by
  have a := ceiling bath p default
  have b := cycle bath p default
  linarith only [a,b,mul_nonneg bath.kT_pos.le (overhead_nonneg n p)]

def words (hq : 0 < q) (k : ℕ) : ProbDist (Bits k) where
  prob := (source hq k).p
  nonneg := (source hq k).nonneg
  sum_eq_one := by simpa only [tsum_fintype] using (source hq k).tsum_eq

def coin (hq : 0 < q) : ProbDist Bool where
  prob := bit q
  nonneg b := by unfold bit; split <;> positivity
  sum_eq_one := by
    rw [Fintype.sum_bool]
    simp [bit]
    field_simp
    ring

theorem independent (hq : 0 < q) (k : ℕ) :
    history (words hq (k+1)) = (words hq k).prod (coin hq) := by
  apply ProbDist.ext
  rintro ⟨v,b⟩
  unfold history
  rw [pushDist_prob,Finset.sum_filter]
  rw [← (expose k).symm.sum_comp]
  simp only [Equiv.apply_symm_apply,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  change (source hq (k+1)).p (Fin.cons b v) = (source hq k).p v * bit q b
  rw [extend,mul_comm]

theorem iid_gap (hq : 0 < q) (k : ℕ) : gap (words hq (k+1)) = 0 := by
  unfold gap input
  rw [independent,condEntropy_prod]
  apply sub_eq_zero.mpr
  apply le_antisymm
  · have h := condEntropy_le
      (pushDist (fun x => (pack x.1,x.2)) ((words hq k).prod (coin hq)))
    rw [sndDist,pushDist_pushDist] at h
    exact h.trans_eq (congrArg shannonEntropy (sndDist_prod (words hq k) (coin hq)))
  · rw [← condEntropy_prod (words hq k) (coin hq)]
    exact condEntropy_le_push _ _

theorem iid_totals (hq : 0 < q) (k : ℕ) :
    overhead k (words hq k) = 0 ∧
    shannonEntropy (words hq k) = k * shannonEntropy (coin hq) := by
  induction k with
  | zero =>
    have e : shannonEntropy (words hq 0) ≤ 0 := by
      simpa [Bits,Fintype.card_fun] using shannonEntropy_le_log_card (words hq 0)
    exact ⟨rfl,by rw [Nat.cast_zero,zero_mul]; exact le_antisymm e (shannonEntropy_nonneg _)⟩
  | succ k ih =>
    constructor
    · rw [overhead,iid_gap,past,independent,fstDist_prod,ih.1,add_zero]
    · have h : shannonEntropy (history (words hq (k+1))) = shannonEntropy (words hq (k+1)) :=
        shannonEntropy_push_of_injective (expose k).injective _
      rw [← h,independent,shannonEntropy_prod,ih.2,Nat.cast_succ]
      ring

theorem equilibrium (hq : 0 < q) (st : Stationary P q) (k : ℕ) (v : Bits k) :
    HasSum (fun j => (output P hq k).p (j,v)) ((words hq k).prob v) := by
  simp only [invariant P hq st,LadderState.prod,words]
  simpa only [one_mul] using P.hasSum.mul_right ((source hq k).p v)

theorem thermal_cycle (hq : 0 < q) (st : Stationary P q) (k : ℕ) (blank : Grid k) :
    (∀ v, HasSum (fun j => (output P hq k).p (j,v)) ((words hq k).prob v)) ∧
    cost bath k (words hq k) + (reset bath (words hq k) blank).heat =
      bath.kT * (k * shannonEntropy (coin hq)) := by
  refine ⟨equilibrium P hq st k,?_⟩
  rw [cycle,(iid_totals hq k).1,(iid_totals hq k).2,add_zero]

/- The extra label here is only for the proof. The recorder sees
the outgoing bits and has no access to the initial level. -/
variable {X : Type}

theorem spread (k i : ℕ) (v : Bits k) :
    (scatter k (i,v)).1 ≤ i+k ∧ i ≤ (scatter k (i,v)).1+k := by
  induction k with
  | zero => simp [scatter]
  | succ k ih =>
    obtain ⟨⟨b,w⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (k+1) => Bool)).surjective v
    change (scatter (k+1) (i,Fin.cons b w)).1 ≤ _ ∧ i ≤ (scatter (k+1) (i,Fin.cons b w)).1+_
    rw [forward]
    have h := ih w
    have e := conserves ((scatter k (i,w)).1,b)
    have bound (c : Bool) : c.toNat ≤ 1 := by cases c <;> decide
    simp only at e ⊢
    have := bound b
    have := bound (contact ((scatter k (i,w)).1,b)).2
    omega

def archive (level : X → ℕ) (k : ℕ) (x : X × Bits k) : X × Fin (2*k+1) × Bits k :=
  let s := scatter k (level x.1,x.2)
  (x.1,⟨s.1+k-level x.1,by have := spread k (level x.1) x.2; dsimp [s]; omega⟩,s.2)

theorem faithful (level : X → ℕ) (k : ℕ) : Function.Injective (archive level k) := by
  rintro ⟨x,u⟩ ⟨y,v⟩ e
  have a : x = y := congrArg Prod.fst e
  subst y
  have b := congrArg (fun z => z.2.1.val) e
  have c := congrArg (fun z => z.2.2) e
  simp only [archive] at b c
  have l := spread k (level x) u
  have r := spread k (level x) v
  have h : scatter k (level x,u) = scatter k (level x,v) := Prod.ext (by omega) c
  exact Prod.ext rfl (congrArg (fun z : ℕ × Bits k => z.2) ((scatter k).injective h))

variable [Fintype X] [DecidableEq X]

def spent (hq : 0 < q) (level : X → ℕ) (p : ProbDist X) (k : ℕ) :=
  pushDist (fun x : X × Bits k => (scatter k (level x.1,x.2)).2) (p.prod (words hq k))

theorem spent_entropy (hq : 0 < q) (level : X → ℕ) (p : ProbDist X) (k : ℕ) :
    k * shannonEntropy (coin hq) - Real.log ((2*k+1 : ℕ) : ℝ) ≤
      shannonEntropy (spent hq level p k) := by
  let J := pushDist (archive level k) (p.prod (words hq k))
  have a := shannonEntropy_le_add_marginals J
  have b := shannonEntropy_le_add_marginals (sndDist J)
  have f : fstDist J = p := by
    unfold J fstDist
    rw [pushDist_pushDist]
    exact fstDist_prod _ _
  have g : sndDist (sndDist J) = spent hq level p k := by
    unfold J sndDist
    rw [pushDist_pushDist,pushDist_pushDist]
    rfl
  have e : shannonEntropy J = shannonEntropy p + k * shannonEntropy (coin hq) := by
    unfold J
    rw [shannonEntropy_push_of_injective (faithful level k),shannonEntropy_prod,
      (iid_totals hq k).2]
  have h := shannonEntropy_le_log_card (fstDist (sndDist J))
  rw [Fintype.card_fin] at h
  rw [f,e] at a
  rw [g] at b
  linarith only [a,b,h]

theorem update_floor (hq : 0 < q) (level : X → ℕ) (p : ProbDist X) (k : ℕ) :
    bath.kT * (k * shannonEntropy (coin hq) - Real.log ((2*k+1 : ℕ) : ℝ) -
      Real.log (((k/2+1)*((k+1)/2+1) : ℕ) : ℝ)) ≤ cost bath k (spent hq level p k) :=
  (mul_le_mul_of_nonneg_left (sub_le_sub (spent_entropy hq level p k) (le_refl _))
    bath.kT_pos.le).trans (floor bath _)

theorem least_step (p : ProbDist (Bits (n+1)))
    (device : ThermodynamicProcess (Ω := (Grid n × Bool) × Grid (n+1)) bath)
    (start : device.initial = (process bath p).initial)
    (finish : device.final = (process bath p).final) :
    (process bath p).heat ≤ device.heat := by
  simpa only [start,finish,process,tightProcess] using heat_ge_of_second_law device

theorem upper (k : ℕ) (p : ProbDist (Bits k)) :
    cost bath k p + bath.kT * shannonEntropy (pushDist pack p) ≤
      bath.kT * (k * Real.log 2) := by
  induction k with
  | zero =>
    have e : shannonEntropy (pushDist pack p) ≤ 0 := by
      simpa [size] using shannonEntropy_le_log_card (pushDist pack p)
    simpa [cost] using mul_nonpos_of_nonneg_of_nonpos bath.kT_pos.le e
  | succ k ih =>
    have a := shannonEntropy_le_add_marginals (input p)
    have b := shannonEntropy_le_log_card (sndDist (input p))
    have f : fstDist (input p) = pushDist pack (past p) := fstDist_push_map_fst _ _
    rw [f] at a
    simp only [Fintype.card_bool,Nat.cast_ofNat] at b
    rw [cost,price,Nat.cast_succ]
    linarith only [ih (past p),mul_le_mul_of_nonneg_left a bath.kT_pos.le,
      mul_le_mul_of_nonneg_left b bath.kT_pos.le]

#print axioms implements
#print axioms price
#print axioms nonnegative
#print axioms gap_nonneg
#print axioms overhead_nonneg
#print axioms chain
#print axioms balance
#print axioms cycle
#print axioms floor
#print axioms independent
#print axioms iid_gap
#print axioms iid_totals
#print axioms equilibrium
#print axioms thermal_cycle
#print axioms spread
#print axioms faithful
#print axioms spent_entropy
#print axioms update_floor
#print axioms least_step
#print axioms upper


namespace Predict

/-- Marginalize the final ladder, leaving only the ordered output bits. -/
def law (hq : 0 < q) (k : ℕ) : ProbDist (Bits k) where
  prob w := ∑' j, (output P hq k).p (j,w)
  nonneg _ := tsum_nonneg fun _ => (output P hq k).nonneg _
  sum_eq_one := by
    have e : HasSum (fun x : Bits k × ℕ => (output P hq k).p (x.2,x.1)) 1 :=
      (Equiv.prodComm _ _).hasSum_iff.mpr (output P hq k).hasSum
    have h : HasSum (fun w : Bits k => ∑' j, (output P hq k).p (j,w)) 1 :=
      e.prod_fiberwise fun w =>
        ((output P hq k).summable.comp_injective
          (show Function.Injective (fun j : ℕ => (j,w)) from fun _ _ a => congrArg Prod.fst a)).hasSum
    simpa only [tsum_fintype] using h.tsum_eq

theorem positive_word (hq : 0 < q) (w : Bits n) : 0 < (source hq n).p w := by
  change 0 < ∏ i, bit q (w i)
  apply Finset.prod_pos
  intro i _
  unfold bit
  split <;> positivity

/-- Relative to equilibrium, the weight of an output atom depends on
its reconstructed initial level alone. -/
theorem tilt (hq : 0 < q) (lt : q < 1) (j : ℕ) (w : Bits n) :
    (output P hq n).p (j,w) * (geom q hq.le lt).p (estimate w j) =
      P.p (estimate w j) * ((geom q hq.le lt).p j * (source hq n).p w) := by
  let G := geom q hq.le lt
  have st : Stationary G q := (classification G hq).mpr fun _ => rfl
  have e := invariant G hq st n (j,w)
  change G.p (estimate w j) * (source hq n).p ((scatter n).symm (j,w)).2 =
    G.p j * (source hq n).p w at e
  change P.p (estimate w j) * (source hq n).p ((scatter n).symm (j,w)).2 * G.p _ =
    _ * (G.p j * _)
  rw [← e]
  ring

def Aligned (hq : 0 < q) (p : ProbDist (Bits n)) : Prop :=
  ∀ v w, pack v = pack w →
    p.prob v * (source hq n).p w = p.prob w * (source hq n).p v

theorem proportional (hq : 0 < q) (lt : q < 1) (j : ℕ) {v w : Bits n}
    (same : pack v = pack w) :
    (output P hq n).p (j,v) * (source hq n).p w =
      (output P hq n).p (j,w) * (source hq n).p v := by
  have eq : scan v = scan w := by rw [← unpack_pack v,← unpack_pack w,same]
  have h : estimate v j = estimate w j := by rw [formula,formula,eq]
  have e := tilt P hq lt j v
  rw [h] at e
  have pos : 0 < (geom q hq.le lt).p (estimate w j) := by
    change 0 < (1-q)*q^_
    exact mul_pos (sub_pos.mpr lt) (pow_pos hq _)
  apply mul_right_cancel₀ pos.ne'
  linear_combination (source hq n).p w * e - (source hq n).p v * tilt P hq lt j w

theorem aligned (hq : 0 < q) (lt : q < 1) (k : ℕ) : Aligned hq (law P hq k) := by
  intro v w same
  simp only [law,← tsum_mul_right]
  apply tsum_congr
  intro j
  exact proportional P hq lt j same

/-- Two positive-probability histories in one grid cell give the same
conditional distribution of the current level. -/
theorem posterior (hq : 0 < q) (lt : q < 1) (j : ℕ) {v w : Bits n}
    (same : pack v = pack w) (a : 0 < (law P hq n).prob v)
    (b : 0 < (law P hq n).prob w) :
    (output P hq n).p (j,v) / (law P hq n).prob v =
      (output P hq n).p (j,w) / (law P hq n).prob w := by
  rw [div_eq_div_iff a.ne' b.ne']
  apply mul_right_cancel₀ (positive_word hq w).ne'
  linear_combination (law P hq n).prob w * proportional P hq lt j same -
    (output P hq n).p (j,w) * aligned P hq lt n v w same

/-- The inferred starting level for each possible current level is
also identical, hence so is the conditional joint law of both endpoints. -/
theorem endpoints (hq : 0 < q) (lt : q < 1) (i j : ℕ) {v w : Bits n}
    (same : pack v = pack w) (a : 0 < (law P hq n).prob v)
    (b : 0 < (law P hq n).prob w) :
    (if estimate v j = i then (output P hq n).p (j,v) / (law P hq n).prob v else 0) =
    (if estimate w j = i then (output P hq n).p (j,w) / (law P hq n).prob w else 0) := by
  have eq : scan v = scan w := by rw [← unpack_pack v,← unpack_pack w,same]
  rw [posterior P hq lt j same a b,formula,formula,eq]

variable {p : ProbDist (Bits (n+1))}

theorem atom (v : Bits n) (b : Bool) :
    (history p).prob (v,b) = p.prob (Fin.cons b v) := by
  unfold history
  rw [pushDist_prob,Finset.sum_filter,← (expose n).symm.sum_comp]
  simp only [Equiv.apply_symm_apply,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  rfl

theorem rows (hq : 0 < q) (h : Aligned hq p) (v w : Bits n)
    (same : pack v = pack w) (b : Bool) :
    (history p).prob (v,b) * (source hq n).p w =
      (history p).prob (w,b) * (source hq n).p v := by
  rw [atom,atom]
  have e := h (Fin.cons b v) (Fin.cons b w) (by rw [← online,← online,same])
  rw [extend,extend] at e
  have pos : 0 < bit q b := by unfold bit; split <;> positivity
  apply mul_left_cancel₀ pos.ne'
  linear_combination e

theorem earlier (hq : 0 < q) (h : Aligned hq p) : Aligned hq (past p) := by
  intro v w same
  unfold past fstDist
  rw [pushDist_fst_prob,pushDist_fst_prob,Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => rows hq h v w same b

theorem compressed (v : Bits n) (b : Bool) :
    (input p).prob (pack v,b) =
      ∑ w : Bits n, if pack w = pack v then (history p).prob (w,b) else 0 := by
  unfold input
  rw [pushDist_prob,Finset.sum_filter,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases e : pack w = pack v <;> simp [e]

theorem prediction (hq : 0 < q) (h : Aligned hq p) (v : Bits n) (b : Bool)
    (support : 0 < (past p).prob v) :
    (input p).prob (pack v,b) / (fstDist (input p)).prob (pack v) =
      (history p).prob (v,b) / (past p).prob v := by
  have f : fstDist (input p) = pushDist pack (past p) := fstDist_push_map_fst _ _
  rw [f]
  have pos := support.trans_le (le_pushDist_prob pack (past p) v)
  rw [div_eq_div_iff pos.ne' support.ne',compressed,pushDist_prob,Finset.sum_filter,
    Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  split
  next same =>
    have a := rows hq h w v same b
    have c := earlier hq h w v same
    apply mul_right_cancel₀ (positive_word hq v).ne'
    linear_combination (past p).prob v * a - (history p).prob (v,b) * c
  next => simp

theorem no_gap (hq : 0 < q) (h : Aligned hq p) : gap p = 0 := by
  let F := fun x : Bits n × Bool => (pack x.1,x.2)
  have e := sum_pushDist_mul F (history p)
    (fun y => -Real.log ((input p).prob y / (fstDist (input p)).prob y.1))
  simp only [mul_neg] at e
  apply sub_eq_zero.mpr
  unfold condEntropy
  change (∑ y, -((pushDist F (history p)).prob y *
    Real.log ((input p).prob y / (fstDist (input p)).prob y.1))) = _
  rw [e]
  apply Finset.sum_congr rfl
  rintro ⟨v,b⟩ _
  rcases ((history p).nonneg (v,b)).eq_or_lt with z|pos
  · rw [← z,zero_mul,zero_mul]
  · have s : 0 < (past p).prob v :=
      pos.trans_le (le_pushDist_prob Prod.fst (history p) (v,b))
    simp only [F,prediction hq h v b s,past]

theorem zero_overhead (hq : 0 < q) (k : ℕ) (μ : ProbDist (Bits k)) (h : Aligned hq μ) :
    overhead k μ = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [overhead,ih _ (earlier hq h),no_gap hq h,add_zero]

theorem exact_cycle (hq : 0 < q) (lt : q < 1) (k : ℕ) (blank : Grid k) :
    cost bath k (law P hq k) + (reset bath (law P hq k) blank).heat =
      bath.kT * shannonEntropy (law P hq k) := by
  rw [cycle,zero_overhead hq _ _ (aligned P hq lt k),add_zero]

/-- At equilibrium, preserving all conditional endpoint probabilities
requires every grid distinction. The current level alone is independent
of the word, but the joint endpoints still distinguish the cells. -/
def endpointMass (hq : 0 < q) (w : Bits n) (i j : ℕ) :=
  if estimate w j = i then (output P hq n).p (j,w) / (law P hq n).prob w else 0

theorem stationary_mass (hq : 0 < q) (st : Stationary P q) (w : Bits n) (i j : ℕ) :
    endpointMass P hq w i j = if estimate w j = i then P.p j else 0 := by
  have e : (law P hq n).prob w = (source hq n).p w :=
    (equilibrium P hq st n w).tsum_eq
  rw [endpointMass,e,invariant P hq st]
  simp only [LadderState.prod,mul_div_cancel_right₀ _ (positive_word hq w).ne']

theorem minimal_endpoints (hq : 0 < q) (lt : q < 1)
    {M : Type} [Fintype M] (store : Bits n → M)
    (sufficient : ∀ v w, store v = store w → ∀ i j,
      endpointMass (geom q hq.le lt) hq v i j = endpointMass (geom q hq.le lt) hq w i j) :
    (n/2+1)*((n+1)/2+1) ≤ Fintype.card M := by
  have st : Stationary (geom q hq.le lt) q := (classification _ hq).mpr fun _ => rfl
  apply minimum store
  intro v w same j
  rw [probe,probe,zero_add]
  have e := sufficient v w same (estimate v j) j
  rw [stationary_mass _ hq st,stationary_mass _ hq st,ite_eq_left rfl] at e
  by_contra ne
  rw [ite_eq_right (Ne.symm ne)] at e
  exact (mul_pos (sub_pos.mpr lt) (pow_pos hq j)).ne' e

#print axioms positive_word
#print axioms tilt
#print axioms proportional
#print axioms aligned
#print axioms posterior
#print axioms endpoints
#print axioms atom
#print axioms rows
#print axioms earlier
#print axioms compressed
#print axioms prediction
#print axioms no_gap
#print axioms zero_overhead
#print axioms exact_cycle
#print axioms stationary_mass
#print axioms minimal_endpoints

end Predict
end Update
end Counter
end Supply
end
end Unification.RegistrationCore.ThermalDigits.PairBalance
