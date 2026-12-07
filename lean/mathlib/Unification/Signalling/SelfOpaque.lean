import Unification.FeedbackBound
import Unification.Landauer

set_option linter.unusedSectionVars false

/-!
# Self-opaque senders

Author's thesis: a high-dimensional intelligence does not know what it will do
next, so a costly signal is how it becomes predictable.

Standard signalling gives the sender its type as an argument
(`Unification.Signalling.Classical`). Here the sender's present information
about its own future action is a channel from that action. Full self-knowledge
is the identity channel. A fully opaque sender has a channel that ignores the
action.

(a) Cheap talk is a function of what the sender knows now. For a deterministic
channel — a finite partition of the action, the identity and the constant
channel included — mutual information obeys the data-processing bound: no
message carries more about the action than the sender's own partition does.
An aligned sender can forward the partition and meet the bound. A fully opaque
sender, deterministic or stochastic, leaves every such message independent of
the action.

(b) A costly signal here is a sunk cost attached to a later action. It changes
which action the sender takes when the later circumstance arrives. With the
same opacity, the receiver's uncertainty about the action drops, by an amount
the cost selects, and the drop does not read the sender's channel.

(c) An informative cheap-talk message requires a partition that distinguishes
some actions. The commitment does not.

Players are one sender and one receiver. The later circumstance is part of
what the sender will meet, treated as genuine situational variation rather than an exogenous perturbation.
-/

namespace Unification.Signalling.SelfOpaque

open Finset Unification.Landauer Unification.FeedbackBound
open scoped BigOperators

noncomputable section

variable {A ι M : Type*} [Fintype A] [Fintype ι] [Fintype M]
  [DecidableEq ι] [DecidableEq M]

/-- What the sender can know now about its future action. `kernel a` is the
distribution of the sender's present observation when the future action is `a`. -/
structure SelfChannel (A ι : Type*) [Fintype A] [Fintype ι] where
  kernel : A → ProbDist ι

/-- Full self-knowledge: the sender's observation is the action. -/
def identityChannel [DecidableEq A] : SelfChannel A A where
  kernel := ProbDist.pointMass

/-- A channel that ignores the action and always yields `i₀`. -/
def opaquePointChannel (i₀ : ι) : SelfChannel A ι where
  kernel _ := ProbDist.pointMass i₀

/-- A deterministic channel. The observation is `know a`. -/
def ofFunction (know : A → ι) : SelfChannel A ι where
  kernel a := ProbDist.pointMass (know a)

/-- The channel does not depend on the action. -/
def IsOpaque (κ : SelfChannel A ι) : Prop :=
  ∀ a a', κ.kernel a = κ.kernel a'

theorem opaquePointChannel_opaque (i₀ : ι) : IsOpaque (opaquePointChannel i₀ : SelfChannel A ι) :=
  fun _ _ => rfl

theorem ofFunction_id [DecidableEq A] : ofFunction (id : A → A) = identityChannel := by
  rfl

/-- Joint distribution of an action drawn from `p` and a deterministic observation. -/
def detJoint (p : ProbDist A) (know : A → ι) : ProbDist (A × ι) where
  prob ai := if ai.2 = know ai.1 then p.prob ai.1 else 0
  nonneg ai := by
    by_cases h : ai.2 = know ai.1
    · simpa [h] using p.nonneg ai.1
    · simp [h]
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a, ∑ i : ι, (if i = know a then p.prob a else 0) = p.prob a := by
      intro a
      refine (Finset.sum_eq_single (know a) ?_ ?_).trans ?_
      · intro i _ hi
        simp [hi]
      · intro h
        exact absurd (Finset.mem_univ (know a)) h
      · simp
    simp_rw [hinner]
    exact p.sum_eq_one

/-- Law of `f` applied to a draw from `q`. -/
def push (q : ProbDist A) (f : A → ι) : ProbDist ι where
  prob i := ∑ a : A, if i = f a then q.prob a else 0
  nonneg i := Finset.sum_nonneg fun a _ => by
    by_cases h : i = f a
    · simpa [h] using q.nonneg a
    · simp [h]
  sum_eq_one := by
    rw [Finset.sum_comm]
    have hinner : ∀ a, ∑ i : ι, (if i = f a then q.prob a else 0) = q.prob a := by
      intro a
      refine (Finset.sum_eq_single (f a) ?_ ?_).trans ?_
      · intro i _ hi
        simp [hi]
      · intro h
        exact absurd (Finset.mem_univ (f a)) h
      · simp
    simp_rw [hinner]
    exact q.sum_eq_one

theorem shannonEntropy_detJoint (p : ProbDist A) (know : A → ι) :
    shannonEntropy (detJoint p know) = shannonEntropy p := by
  unfold shannonEntropy detJoint
  rw [Fintype.sum_prod_type]
  have hinner : ∀ a,
      ∑ i : ι, Real.negMulLog (if i = know a then p.prob a else 0) =
        Real.negMulLog (p.prob a) := by
    intro a
    refine (Finset.sum_eq_single (know a) ?_ ?_).trans ?_
    · intro i _ hi
      simp [hi, Real.negMulLog_zero]
    · intro h
      exact absurd (Finset.mem_univ (know a)) h
    · simp
  simp_rw [hinner]

theorem fstMarginal_detJoint (p : ProbDist A) (know : A → ι) :
    fstMarginal (detJoint p know) = p := by
  ext a
  unfold fstMarginal detJoint
  refine (Finset.sum_eq_single (know a) ?_ ?_).trans ?_
  · intro i _ hi
    simp [hi]
  · intro h
    exact absurd (Finset.mem_univ (know a)) h
  · simp

theorem sndMarginal_detJoint (p : ProbDist A) (know : A → ι) :
    sndMarginal (detJoint p know) = push p know := by
  ext i
  simp [sndMarginal, detJoint, push]

/-- Information in a deterministic observation equals the entropy of the
observation. The observation is a function of the action, so the joint entropy
is the action's entropy. -/
theorem mutualInfo_detJoint (p : ProbDist A) (know : A → ι) :
    mutualInfo (detJoint p know) = shannonEntropy (push p know) := by
  unfold mutualInfo
  rw [fstMarginal_detJoint, shannonEntropy_detJoint, sndMarginal_detJoint]
  ring

theorem push_id [DecidableEq A] (p : ProbDist A) : push p (id : A → A) = p := by
  ext a
  unfold push
  refine (Finset.sum_eq_single a ?_ ?_).trans ?_
  · intro b _ hb
    simp only [id]
    exact ite_eq_right (ne_comm.mp hb)
  · intro h
    exact absurd (Finset.mem_univ a) h
  · simp

theorem push_const (q : ProbDist A) (i₀ : ι) :
    push q (fun _ => i₀) = ProbDist.pointMass i₀ := by
  ext i
  by_cases h : i = i₀
  · simp [push, ProbDist.pointMass, h, q.sum_eq_one]
  · simp [push, ProbDist.pointMass, h]

/-- Entropy does not rise when a value is replaced by a function of itself. -/
theorem shannonEntropy_push_le (q : ProbDist ι) (f : ι → M) :
    shannonEntropy (push q f) ≤ shannonEntropy q := by
  have hent := shannonEntropy_detJoint q f
  have hsnd := sndMarginal_detJoint q f
  have hle := shannonEntropy_sndMarginal_le (detJoint q f)
  rw [hsnd, hent] at hle
  exact hle

theorem push_comp (p : ProbDist A) (know : A → ι) (f : ι → M) :
    push p (f ∘ know) = push (push p know) f := by
  ext m
  simp only [push, Function.comp_apply]
  have hinner : ∀ a,
      (∑ i : ι, if m = f i ∧ i = know a then p.prob a else 0) =
        if m = f (know a) then p.prob a else 0 := by
    intro a
    refine (Finset.sum_eq_single (know a) ?_ ?_).trans ?_
    · intro i _ hi
      simp [hi]
    · intro h
      exact absurd (Finset.mem_univ (know a)) h
    · simp
  have hsplit : ∀ i,
      (if m = f i then ∑ a : A, if i = know a then p.prob a else 0 else 0) =
        ∑ a : A, if m = f i ∧ i = know a then p.prob a else 0 := by
    intro i
    by_cases hm : m = f i
    · simp only [hm, ite_true]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : i = know a
      · simp [ha]
      · simp [ha]
    · simp only [hm, ite_false]
      symm
      apply Finset.sum_eq_zero
      intro a _
      simp
  simp_rw [← hinner]
  rw [Finset.sum_comm]
  simp_rw [← hsplit]

/-- Finite-partition data processing. A cheap-talk message is a function of the
sender's observation, so it is a coarser partition of the action. Its mutual
information with the action is at most the observation's. -/
theorem cheapTalk_le_selfKnowledge (p : ProbDist A) (know : A → ι) (f : ι → M) :
    mutualInfo (detJoint p (f ∘ know)) ≤ mutualInfo (detJoint p know) := by
  rw [mutualInfo_detJoint, mutualInfo_detJoint, push_comp]
  exact shannonEntropy_push_le (push p know) f

/-- Aligned interests: the sender can forward its observation. That message
meets the data-processing bound, so the bound is the best cheap talk can do. -/
theorem best_cheapTalk_eq_selfKnowledge (p : ProbDist A) (know : A → ι) :
    (∀ f : ι → ι, mutualInfo (detJoint p (f ∘ know)) ≤ mutualInfo (detJoint p know)) ∧
      mutualInfo (detJoint p (id ∘ know)) = mutualInfo (detJoint p know) := by
  constructor
  · intro f
    exact cheapTalk_le_selfKnowledge p know f
  · rfl

theorem detJoint_const (p : ProbDist A) (i₀ : ι) :
    detJoint p (fun _ => i₀) = p.prod (ProbDist.pointMass i₀) := by
  ext ai
  by_cases h : ai.2 = i₀
  · simp [detJoint, ProbDist.prod, ProbDist.pointMass, h]
  · simp [detJoint, ProbDist.prod, ProbDist.pointMass, h]

/-- A constant observation carries nothing about the action, and neither does
any message read off it. -/
theorem opaque_cheapTalk_uninformative (p : ProbDist A) (i₀ : ι) (f : ι → M) :
    mutualInfo (detJoint p (f ∘ fun _ => i₀)) = 0 := by
  have hf : f ∘ (fun _ : A => i₀) = fun _ => f i₀ := rfl
  rw [hf, detJoint_const, mutualInfo_prod]

theorem identity_carries_entropy [DecidableEq A] (p : ProbDist A) :
    mutualInfo (detJoint p (id : A → A)) = shannonEntropy p := by
  rw [mutualInfo_detJoint, push_id]

/-- Joint of a prior and a stochastic self-channel. -/
def channelJoint (p : ProbDist A) (κ : SelfChannel A ι) : ProbDist (A × ι) where
  prob ai := p.prob ai.1 * (κ.kernel ai.1).prob ai.2
  nonneg ai := mul_nonneg (p.nonneg ai.1) ((κ.kernel ai.1).nonneg ai.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    simp [(κ.kernel _).sum_eq_one, p.sum_eq_one]

theorem channelJoint_ofFunction (p : ProbDist A) (know : A → ι) :
    channelJoint p (ofFunction know) = detJoint p know := by
  ext ai
  by_cases h : ai.2 = know ai.1
  · simp [channelJoint, ofFunction, detJoint, ProbDist.pointMass, h]
  · simp [channelJoint, ofFunction, detJoint, ProbDist.pointMass, h]

theorem channelJoint_identity [DecidableEq A] (p : ProbDist A) :
    channelJoint p identityChannel = detJoint p (id : A → A) := by
  rw [← ofFunction_id, channelJoint_ofFunction]

theorem nonempty_of_dist (p : ProbDist A) : Nonempty A :=
  Fintype.card_pos_iff.mp p.card_pos

theorem opaque_channel_mutualInfo (p : ProbDist A) (κ : SelfChannel A ι) (h : IsOpaque κ) :
    mutualInfo (channelJoint p κ) = 0 := by
  obtain ⟨a0⟩ := nonempty_of_dist p
  have hprod : channelJoint p κ = p.prod (κ.kernel a0) := by
    ext ai
    have hk : κ.kernel ai.1 = κ.kernel a0 := h ai.1 a0
    simp [channelJoint, ProbDist.prod, hk]
  rw [hprod, mutualInfo_prod]

/-- Push the observation coordinate of a joint forward along `f`. This is cheap
talk that can use only the sender's observation. -/
def marginalizeMessage (p : ProbDist (A × ι)) (f : ι → M) : ProbDist (A × M) where
  prob am := ∑ i : ι, if am.2 = f i then p.prob (am.1, i) else 0
  nonneg am := Finset.sum_nonneg fun i _ => by
    by_cases h : am.2 = f i
    · simpa [h] using p.nonneg (am.1, i)
    · simp [h]
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a,
        (∑ m : M, ∑ i : ι, if m = f i then p.prob (a, i) else 0) =
          ∑ i : ι, p.prob (a, i) := by
      intro a
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine (Finset.sum_eq_single (f i) ?_ ?_).trans ?_
      · intro m _ hm
        simp [hm]
      · intro h
        exact absurd (Finset.mem_univ (f i)) h
      · simp
    simp_rw [hinner]
    rw [← Fintype.sum_prod_type]
    exact p.sum_eq_one

theorem marginalizeMessage_prod (pA : ProbDist A) (q : ProbDist ι) (f : ι → M) :
    marginalizeMessage (pA.prod q) f = pA.prod (push q f) := by
  ext am
  simp only [marginalizeMessage, ProbDist.prod, push]
  have hpull : ∀ i,
      (if am.2 = f i then pA.prob am.1 * q.prob i else 0) =
        pA.prob am.1 * (if am.2 = f i then q.prob i else 0) := by
    intro i
    by_cases h : am.2 = f i <;> simp [h]
  simp_rw [hpull]
  rw [← Finset.mul_sum]

/-- A fully opaque stochastic channel leaves the observation independent of the
action, and therefore leaves every message read off that observation
independent of the action. -/
theorem opaque_channel_cheapTalk (p : ProbDist A) (κ : SelfChannel A ι)
    (h : IsOpaque κ) (f : ι → M) :
    mutualInfo (marginalizeMessage (channelJoint p κ) f) = 0 := by
  obtain ⟨a0⟩ := nonempty_of_dist p
  have hjoint : channelJoint p κ = p.prod (κ.kernel a0) := by
    ext ai
    have hk : κ.kernel ai.1 = κ.kernel a0 := h ai.1 a0
    simp [channelJoint, ProbDist.prod, hk]
  rw [hjoint, marginalizeMessage_prod, mutualInfo_prod]

/-- An informative cheap-talk message requires the sender's partition to
separate some pair of actions. Revelation needs self-knowledge. -/
theorem revelation_needs_selfKnowledge (p : ProbDist A) (know : A → ι) (f : ι → M)
    (hinfo : 0 < mutualInfo (detJoint p (f ∘ know))) :
    ∃ a a', know a ≠ know a' := by
  by_contra hflat
  push Not at hflat
  obtain ⟨a0⟩ := nonempty_of_dist p
  have hconst : know = fun _ => know a0 := by
    funext a
    exact hflat a a0
  rw [hconst] at hinfo
  have h0 : mutualInfo (detJoint p (f ∘ fun _ => know a0)) = 0 :=
    opaque_cheapTalk_uninformative p (know a0) f
  linarith

/-! ## A coarser partition

The sender of a uniform action in `Fin 4` sees only the parity. That is
self-knowledge strictly short of the action. Cheap talk cannot restore the
missing bit: every message is a function of the parity, so it carries at most
`log 2` nats, while the action has entropy `log 4`. -/

def parity : Fin 4 → Fin 2
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 1

theorem sum_fin4 (f : Fin 4 → ℝ) : ∑ i : Fin 4, f i = f 0 + f 1 + f 2 + f 3 := by
  have h0 : (0 : Fin 4) ∉ (∅ : Finset (Fin 4)) := Finset.notMem_empty _
  have h1 : (1 : Fin 4) ∉ insert (0 : Fin 4) (∅ : Finset (Fin 4)) := by decide
  have h2 : (2 : Fin 4) ∉ insert (1 : Fin 4) (insert 0 (∅ : Finset (Fin 4))) := by decide
  have h3 : (3 : Fin 4) ∉
      insert (2 : Fin 4) (insert 1 (insert 0 (∅ : Finset (Fin 4)))) := by decide
  have huniv : (Finset.univ : Finset (Fin 4)) =
      insert (3 : Fin 4) (insert 2 (insert 1 (insert 0 (∅ : Finset (Fin 4))))) := by decide
  rw [huniv, Finset.sum_insert h3, Finset.sum_insert h2, Finset.sum_insert h1,
    Finset.sum_insert h0, Finset.sum_empty]
  ring

theorem parity_push_uniform :
    push (ProbDist.uniform : ProbDist (Fin 4)) parity = (ProbDist.uniform : ProbDist (Fin 2)) := by
  ext i
  match i with
  | 0 =>
      simp only [push, ProbDist.uniform, Fintype.card_fin]
      rw [sum_fin4]
      simp [parity]
      field_simp
      ring
  | 1 =>
      simp only [push, ProbDist.uniform, Fintype.card_fin]
      rw [sum_fin4]
      simp [parity]
      field_simp
      ring

theorem parity_mutualInfo :
    mutualInfo (detJoint (ProbDist.uniform : ProbDist (Fin 4)) parity) = Real.log 2 := by
  rw [mutualInfo_detJoint, parity_push_uniform, shannonEntropy_uniform]
  simp

theorem parity_cheapTalk_le (f : Fin 2 → Fin 2) :
    mutualInfo (detJoint (ProbDist.uniform : ProbDist (Fin 4)) (f ∘ parity)) ≤ Real.log 2 := by
  have h := cheapTalk_le_selfKnowledge (ProbDist.uniform : ProbDist (Fin 4)) parity f
  rwa [parity_mutualInfo] at h

theorem parity_short_of_the_action :
    mutualInfo (detJoint (ProbDist.uniform : ProbDist (Fin 4)) parity) <
      shannonEntropy (ProbDist.uniform : ProbDist (Fin 4)) := by
  rw [parity_mutualInfo, shannonEntropy_uniform]
  simp only [Fintype.card_fin]
  have h2 : (0 : ℝ) < 2 := two_pos
  have h4 : (2 : ℝ) < 4 := by
    have h : (0 : ℝ) + 2 < 2 + 2 := add_lt_add_left two_pos 2
    rw [zero_add] at h
    have hsum : (2 : ℝ) + 2 = 4 := by ring
    rwa [hsum] at h
  have hlog := Real.log_lt_log h2 h4
  simpa using hlog

/-! ## Commitment

`0` is the calm circumstance, `1` the tempted one, each with probability `1/2`
before the sender knows which will arrive. Action `0` keeps. Action `1` breaks.
Breaking pays `temptation` in the tempted circumstance and nothing in the calm
one. A sunk cost `cost` is attached to breaking. The sender keeps when breaking
does not pay more than that cost.

The action law is a function of `temptation` and `cost` alone. -/

/-- `0` keeps, `1` breaks. The tempted circumstance is shock `1`. -/
def chosen (temptation cost : ℚ) : Fin 2 → Fin 2
  | 0 => 0
  | 1 => if cost < temptation then 1 else 0

def actionLaw (temptation cost : ℚ) : ProbDist (Fin 2) :=
  push (ProbDist.uniform : ProbDist (Fin 2)) (chosen temptation cost)

theorem chosen_open {temptation cost : ℚ} (h : cost < temptation) :
    chosen temptation cost = id := by
  funext s
  match s with
  | 0 => rfl
  | 1 => simp [chosen, h]

theorem chosen_committed {temptation cost : ℚ} (h : temptation ≤ cost) :
    chosen temptation cost = fun _ => 0 := by
  funext s
  match s with
  | 0 => rfl
  | 1 =>
      have hlt : ¬ cost < temptation := not_lt_of_ge h
      simp [chosen, hlt]

theorem actionLaw_open {temptation cost : ℚ} (h : cost < temptation) :
    actionLaw temptation cost = ProbDist.uniform := by
  unfold actionLaw
  rw [chosen_open h, push_id]

theorem actionLaw_committed {temptation cost : ℚ} (h : temptation ≤ cost) :
    actionLaw temptation cost = ProbDist.pointMass 0 := by
  unfold actionLaw
  rw [chosen_committed h, push_const]

theorem entropy_open {temptation cost : ℚ} (h : cost < temptation) :
    shannonEntropy (actionLaw temptation cost) = Real.log 2 := by
  rw [actionLaw_open h, shannonEntropy_uniform]
  simp

theorem entropy_committed {temptation cost : ℚ} (h : temptation ≤ cost) :
    shannonEntropy (actionLaw temptation cost) = 0 := by
  rw [actionLaw_committed h, shannonEntropy_pointMass]

/-- With the cost below the temptation, the action stays evenly split.
Once the sunk cost meets the temptation, the action is keeping, and the
receiver's uncertainty falls from `log 2` nats to zero. -/
theorem commitment_improves_prediction {temptation cost : ℚ}
    (ht : 0 < temptation) (hc : temptation ≤ cost) :
    shannonEntropy (actionLaw temptation 0) = Real.log 2 ∧
      shannonEntropy (actionLaw temptation cost) = 0 ∧
        shannonEntropy (actionLaw temptation cost) <
          shannonEntropy (actionLaw temptation 0) := by
  have hopen : (0 : ℚ) < temptation := ht
  refine ⟨entropy_open hopen, entropy_committed hc, ?_⟩
  rw [entropy_open hopen, entropy_committed hc]
  exact Real.log_pos one_lt_two

/-- The size of the drop is selected by whether the sunk cost meets the
temptation. Below it, the drop is zero. At and above it, the drop is `log 2`. -/
theorem cost_controls_improvement {temptation cost : ℚ} (ht : 0 < temptation) :
    (temptation ≤ cost ∧
        shannonEntropy (actionLaw temptation 0) -
            shannonEntropy (actionLaw temptation cost) = Real.log 2) ∨
      (cost < temptation ∧
        shannonEntropy (actionLaw temptation 0) -
            shannonEntropy (actionLaw temptation cost) = 0) := by
  by_cases h : temptation ≤ cost
  · left
    refine ⟨h, ?_⟩
    rw [entropy_open ht, entropy_committed h]
    ring
  · right
    have hlt : cost < temptation := lt_of_not_ge h
    refine ⟨hlt, ?_⟩
    rw [entropy_open ht, entropy_open hlt]
    ring

/-- The same opaque observation that makes cheap talk silent sits beside a
commitment that strictly lowers the entropy of the action. The action law
does not take the channel as an argument. -/
theorem commitment_needs_no_selfKnowledge {temptation cost : ℚ}
    (ht : 0 < temptation) (hc : temptation ≤ cost) (i₀ : ι) :
    IsOpaque (opaquePointChannel (A := Fin 2) i₀) ∧
      mutualInfo (detJoint (actionLaw temptation 0) (fun _ : Fin 2 => i₀)) = 0 ∧
        shannonEntropy (actionLaw temptation cost) <
          shannonEntropy (actionLaw temptation 0) := by
  exact ⟨opaquePointChannel_opaque i₀,
    opaque_cheapTalk_uninformative (actionLaw temptation 0) i₀ (id : ι → ι),
    (commitment_improves_prediction ht hc).2.2⟩

end

end Unification.Signalling.SelfOpaque

#print axioms Unification.Signalling.SelfOpaque.opaquePointChannel_opaque
#print axioms Unification.Signalling.SelfOpaque.ofFunction_id
#print axioms Unification.Signalling.SelfOpaque.shannonEntropy_detJoint
#print axioms Unification.Signalling.SelfOpaque.fstMarginal_detJoint
#print axioms Unification.Signalling.SelfOpaque.sndMarginal_detJoint
#print axioms Unification.Signalling.SelfOpaque.mutualInfo_detJoint
#print axioms Unification.Signalling.SelfOpaque.push_id
#print axioms Unification.Signalling.SelfOpaque.push_const
#print axioms Unification.Signalling.SelfOpaque.shannonEntropy_push_le
#print axioms Unification.Signalling.SelfOpaque.push_comp
#print axioms Unification.Signalling.SelfOpaque.cheapTalk_le_selfKnowledge
#print axioms Unification.Signalling.SelfOpaque.best_cheapTalk_eq_selfKnowledge
#print axioms Unification.Signalling.SelfOpaque.detJoint_const
#print axioms Unification.Signalling.SelfOpaque.opaque_cheapTalk_uninformative
#print axioms Unification.Signalling.SelfOpaque.identity_carries_entropy
#print axioms Unification.Signalling.SelfOpaque.channelJoint_ofFunction
#print axioms Unification.Signalling.SelfOpaque.channelJoint_identity
#print axioms Unification.Signalling.SelfOpaque.nonempty_of_dist
#print axioms Unification.Signalling.SelfOpaque.opaque_channel_mutualInfo
#print axioms Unification.Signalling.SelfOpaque.marginalizeMessage_prod
#print axioms Unification.Signalling.SelfOpaque.opaque_channel_cheapTalk
#print axioms Unification.Signalling.SelfOpaque.revelation_needs_selfKnowledge
#print axioms Unification.Signalling.SelfOpaque.sum_fin4
#print axioms Unification.Signalling.SelfOpaque.parity_push_uniform
#print axioms Unification.Signalling.SelfOpaque.parity_mutualInfo
#print axioms Unification.Signalling.SelfOpaque.parity_cheapTalk_le
#print axioms Unification.Signalling.SelfOpaque.parity_short_of_the_action
#print axioms Unification.Signalling.SelfOpaque.chosen_open
#print axioms Unification.Signalling.SelfOpaque.chosen_committed
#print axioms Unification.Signalling.SelfOpaque.actionLaw_open
#print axioms Unification.Signalling.SelfOpaque.actionLaw_committed
#print axioms Unification.Signalling.SelfOpaque.entropy_open
#print axioms Unification.Signalling.SelfOpaque.entropy_committed
#print axioms Unification.Signalling.SelfOpaque.commitment_improves_prediction
#print axioms Unification.Signalling.SelfOpaque.cost_controls_improvement
#print axioms Unification.Signalling.SelfOpaque.commitment_needs_no_selfKnowledge
