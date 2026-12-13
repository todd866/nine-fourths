import Unification.RegistrationSpine.MemoryRelease

/-!
# A write with a finite energy tolerance

The preparation need only come within δ of the best driven energy.
Require every such preparation to read correctly, with more than δ
of undriven energy headroom below the separating level. The two tests
could be calibrated separately. Here one tolerance is used for both.
-/
namespace Unification.RegistrationSpine.RobustCommit
open PhaseMemory MemorySelection CommitInformation PhaseBarrier Set
noncomputable section

def Prepared (m : ℂ) (g δ : ℝ) (b : Bool) (x : State) : Prop :=
  Valid x ∧ ∀ y, Valid y → drive m (encode m b) g x ≤ drive m (encode m b) g y + δ

def Reliable (m : ℂ) (g δ : ℝ) (b : Bool) : Prop :=
  ∀ x, Prepared m g δ b x → readBit x = b ∧ energy (Complex.normSq m) x + δ < 4

variable {g δ : ℝ} {m : ℂ} {b : Bool}

theorem realizable (m : ℂ) (g : ℝ) (d : 0 ≤ δ) (b : Bool) :
    ∃ x, Prepared m g δ b x := by
  obtain ⟨x,v,opt⟩ := minimum m (encode m b) g
  exact ⟨x,v,fun y hy => (opt y hy).trans (le_add_of_nonneg_right d)⟩

theorem bounded (b : Bool) {x : State} (v : Valid x) :
    orient b x ≤ 1 ∧ -1 ≤ orient b x := by
  have e := v.1
  rw [Complex.normSq_apply] at e
  cases b <;> simp [orient,side] <;> constructor <;> nlinarith [sq_nonneg x.1.re]

/-- Opposite undriven wells cost the same. If even the wrong one is
within tolerance, no selection guarantee is possible. -/
theorem required (pos : 0 < g) (hi : Complex.normSq m < 1) (ok : Reliable m g δ b) :
    δ < 8*g*Complex.normSq m := by
  let q := Complex.normSq m
  have lo : 0 ≤ q := Complex.normSq_nonneg _
  by_contra! small
  let x := well q (!b)
  have valid : Valid x := well_valid lo hi.le _
  have h : Prepared m g δ b x := by
    refine ⟨valid,fun y hy => ?_⟩
    rw [interference,interference,square valid,square hy]
    have zero : excess q x = 0 := well_cost ..
    have ep : 0 ≤ 4*g*q := by positivity
    have cost : 0 ≤ excess q y := Complex.normSq_nonneg _
    change base q + excess q x - 4*g*q*orient b x ≤ base q + excess q y - 4*g*q*orient b y + δ
    change 8*g*q ≤ δ at small
    linarith [mul_le_of_le_one_right ep (bounded b hy).1,
      mul_le_mul_of_nonneg_left (bounded b valid).2 ep]
  have read := (ok x h).1
  obtain ⟨neg,above⟩ := distinct lo hi
  cases b <;> simp [x,readBit,above,neg.not_gt] at read

theorem sufficient (pos : 0 < g) (hi : Complex.normSq m < 1)
    (write : δ < 4*g*Complex.normSq m * height (Complex.normSq m))
    (hold : 4*g*Complex.normSq m + δ ≤ barrier (Complex.normSq m)) (b : Bool) :
    Reliable m g δ b := by
  let q := Complex.normSq m
  have lo : 0 ≤ q := Complex.normSq_nonneg _
  have ep : 0 ≤ 4*g*q := by positivity
  rintro x ⟨v,opt⟩
  have c := opt _ (well_valid lo hi.le b)
  rw [interference,interference,square v,square (well_valid lo hi.le b),well_cost] at c
  have eq : orient b (well q b) = height q := by cases b <;> simp [orient,well,side,pair]
  change base q + excess q x - 4*g*q*orient b x ≤ base q + 0 - 4*g*q*orient b (well q b) + δ at c
  rw [eq] at c
  change δ < 4*g*q*height q at write
  have gain : excess q x < 4*g*q*orient b x := by linarith
  have p : 0 < orient b x :=
    pos_of_mul_pos_right ((show 0 ≤ excess q x from Complex.normSq_nonneg _).trans_lt gain) ep
  constructor
  · cases b
    · have e : side x < 0 := neg_pos.mp p
      simp [readBit,e.not_gt]
    · have e : 0 < side x := p
      simp [readBit,e]
  change 4*g*q+δ ≤ barrier q at hold
  change energy q x + δ < 4
  rw [square v]
  unfold barrier at hold
  unfold base
  linarith [mul_le_of_le_one_right ep (bounded b v).1]

theorem half {m : ℂ} (h : Complex.normSq m = 1/2) (b : Bool) :
    Reliable m (1/16) (1/16) b := by
  apply sufficient (by norm_num) (by rw [h]; norm_num) _ _ b
  · rw [h]
    have sq := height_sq (q := 1/2) (by norm_num) (by norm_num)
    have p : 0 ≤ height (1/2) := Real.sqrt_nonneg _
    nlinarith
  rw [h,barrier]
  norm_num

theorem headroom (d : 0 ≤ δ) (ok : Reliable m g δ b) :
    δ < barrier (Complex.normSq m) := by
  obtain ⟨x,h⟩ := realizable m g d b
  have c := (ok x h).2
  rw [square h.1] at c
  unfold base at c
  unfold barrier
  linarith [show 0 ≤ excess (Complex.normSq m) x from Complex.normSq_nonneg _]

/-- A connected perturbation of at most δ above the released energy,
even with a moving input, preserves the selected sign. -/
theorem durable (ok : Reliable m g δ b) {x : State} (prep : Prepared m g δ b x)
    {S : Set (ℝ × State)} (connected : IsPreconnected S) (start : (Complex.normSq m,x) ∈ S)
    (budget : ∀ z ∈ S, 0 ≤ z.1 ∧ Valid z.2 ∧ energy z.1 z.2 ≤ energy (Complex.normSq m) x + δ)
    {z : ℝ × State} (hz : z ∈ S) : readBit z.2 = b := by
  obtain ⟨read,cap⟩ := ok _ prep
  exact (protected_read connected (fun t ht => ⟨(budget t ht).1,(budget t ht).2.1,
    (budget t ht).2.2.trans_lt cap⟩) hz start).trans read

end
end Unification.RegistrationSpine.RobustCommit
#print axioms Unification.RegistrationSpine.RobustCommit.realizable
#print axioms Unification.RegistrationSpine.RobustCommit.bounded
#print axioms Unification.RegistrationSpine.RobustCommit.required
#print axioms Unification.RegistrationSpine.RobustCommit.sufficient
#print axioms Unification.RegistrationSpine.RobustCommit.half
#print axioms Unification.RegistrationSpine.RobustCommit.headroom
#print axioms Unification.RegistrationSpine.RobustCommit.durable
