import Unification.RegistrationSpine.Loop
import Mathlib.Topology.Order.Compact

/-!
# A resource obstruction to exact real loop readings

A rectangle of n copies of each of two controls has n² copies of
the base shift, but requires only 4n elementary actions. This bounds
the range of exact readout when each action has bounded output.
-/
namespace Unification.RegistrationSpine.LoopBounds
open RecordCone Loop

variable {S : Type*} {A B : Control S} {w : V → V → ℝ}

/-- The bound concerns the register change per action, not register size. -/
def StepBound (A : Control S) (x : V) (a : ℝ) : Prop :=
  ∀ z, |(A.act x z).2 - z.2| ≤ a

theorem repetitions {x : V} {a : ℝ} (h : StepBound A x a) (n : ℕ) :
    StepBound A (n • x) ((n:ℝ) * a) := by
  intro z
  induction n with
  | zero => simp [A.zero]
  | succ n ih =>
    rw [succ_nsmul,add_comm (n • x) x,A.merge]
    have u := h (A.act (n • x) z)
    rw [abs_le] at u ih ⊢
    push_cast
    constructor <;> linarith

theorem square_law (s : S) (h : Clean A B w) (x y : V) (n : ℕ) :
    w (n • x) (n • y) = (n:ℝ)^2 * w x y := by
  have l : ∀ m : ℕ, ∀ z, w (m • x) z = (m:ℝ) * w x z := by
    intro m z
    induction m with
    | zero =>
      have e := Loop.add_left s h 0 0 z
      rw [add_zero] at e
      simp only [zero_smul,Nat.cast_zero,zero_mul]
      linarith
    | succ m ih =>
      rw [succ_nsmul,Loop.add_left s h,ih,Nat.cast_succ]
      ring
  have r : ∀ m : ℕ, w x (m • y) = (m:ℝ) * w x y := by
    intro m
    induction m with
    | zero =>
      have e := Loop.add_right s h x 0 0
      rw [add_zero] at e
      simp only [zero_smul,Nat.cast_zero,zero_mul]
      linarith
    | succ m ih =>
      rw [succ_nsmul,Loop.add_right s h,ih,Nat.cast_succ]
      ring
  rw [l,r]
  ring

/-- The two execution orders can differ by at most twice the sum
of their two single-action budgets. Only forward actions are bounded. -/
theorem exchange_bound (s : S) {x y : V} {a b r : ℝ}
    (ha : StepBound A x a) (hb : StepBound B y b)
    (exchange : B.act y (A.act x (s,0)) = shift r (A.act x (B.act y (s,0)))) :
    |r| ≤ 2*(a+b) := by
  have e : (B.act y (A.act x (s,0))).2 = (A.act x (B.act y (s,0))).2 + r :=
    congrArg Prod.snd exchange
  have ha₁ := abs_le.mp (ha (s,0))
  have ha₂ := abs_le.mp (ha (B.act y (s,0)))
  have hb₁ := abs_le.mp (hb (s,0))
  have hb₂ := abs_le.mp (hb (A.act x (s,0)))
  rw [abs_le]
  constructor <;> linarith

/-- A finite dynamic-range test even if one only measures the exchange
at a single scale. -/
theorem resolution_bound (s : S) {x y : V} {a b r : ℝ}
    (ha : StepBound A x a) (hb : StepBound B y b) {n : ℕ} (hn : 0 < n)
    (exchange : B.act (n • y) (A.act (n • x) (s,0)) =
      shift ((n:ℝ)^2 * r) (A.act (n • x) (B.act (n • y) (s,0)))) :
    (n:ℝ)*|r| ≤ 2*(a+b) := by
  have e := exchange_bound s (repetitions ha n) (repetitions hb n) exchange
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)] at e
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ))
  linarith

theorem bounded_zero (s : S) (h : Clean A B w) {x y : V} {a b : ℝ}
    (ha : StepBound A x a) (hb : StepBound B y b) : w x y = 0 := by
  by_contra ne
  have pos := abs_pos.mpr ne
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (2*(a+b) / |w x y|))
  have npos : 0 < n := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hn)
  have big := (div_lt_iff₀ pos).mp (lt_of_le_of_lt (le_max_right _ _) hn)
  have e := exchange_iff.mp h (n • x) (n • y) (s,0)
  rw [square_law s h] at e
  exact big.not_ge (resolution_bound s ha hb npos e)

section Compact
variable [TopologicalSpace S] [CompactSpace S]

/-- Compactness is imposed on hidden states only. The passive real
register is allowed to range over all of ℝ. -/
theorem compact_bound {x : V} (c : Continuous fun s : S => (A.act x (s,0)).2) :
    ∃ a, StepBound A x a := by
  obtain ⟨a,ha⟩ := isCompact_univ.bddAbove_image c.abs.continuousOn
  refine ⟨a,?_⟩
  rintro ⟨s,r⟩
  have eq := congrArg Prod.snd (A.passive x r (s,0))
  simp [shift] at eq
  have bound : |(A.act x (s,0)).2| ≤ a := ha (Set.mem_image_of_mem _ (Set.mem_univ s))
  simpa only [eq,add_sub_cancel_right] using bound

/-- In particular, an arbitrary product of compact oscillator phase
spaces has this obstruction for continuous real register increments. -/
theorem compact_zero (s : S) (h : Clean A B w) (x y : V)
    (a : Continuous fun u : S => (A.act x (u,0)).2)
    (b : Continuous fun u : S => (B.act y (u,0)).2) : w x y = 0 := by
  obtain ⟨_,ha⟩ := compact_bound a
  obtain ⟨_,hb⟩ := compact_bound b
  exact bounded_zero s h ha hb

end Compact

theorem product_zero {ι : Type*} {K : ι → Type*}
    [∀ i, TopologicalSpace (K i)] [∀ i, CompactSpace (K i)]
    {P Q : Control ((i : ι) → K i)} (s : (i : ι) → K i)
    (h : Clean P Q w) (x y : V)
    (a : Continuous fun u => (P.act x (u,0)).2)
    (b : Continuous fun u => (Q.act y (u,0)).2) : w x y = 0 :=
  compact_zero s h x y a b

end Unification.RegistrationSpine.LoopBounds
#print axioms Unification.RegistrationSpine.LoopBounds.repetitions
#print axioms Unification.RegistrationSpine.LoopBounds.square_law
#print axioms Unification.RegistrationSpine.LoopBounds.exchange_bound
#print axioms Unification.RegistrationSpine.LoopBounds.resolution_bound
#print axioms Unification.RegistrationSpine.LoopBounds.bounded_zero
#print axioms Unification.RegistrationSpine.LoopBounds.compact_bound
#print axioms Unification.RegistrationSpine.LoopBounds.compact_zero
#print axioms Unification.RegistrationSpine.LoopBounds.product_zero
