import Unification.RegistrationSpine.MemoryEncounter

/-!
# Selecting and retaining a sign

The coherence-dependent coupling has no preference between mirror
states. Add a signed interaction with the difference of the two
interference powers. A static energy comparison suffices for selection.
Reaching that energy and disconnecting the signal are separate questions.
-/
namespace Unification.RegistrationSpine.MemorySelection
open PhaseMemory PhaseBarrier CommitInformation Set
noncomputable section

def orient (b : Bool) (x : State) := if b then side x else -side x
def readBit (x : State) := decide (0 < side x)
def drive (m z : ℂ) (g : ℝ) (x : State) :=
  energy (Complex.normSq m) x +
    g * (Complex.normSq (m+z) - Complex.normSq (m-z)) * side x

theorem mirror (q : ℝ) (x : State) : energy q (x.2,x.1) = energy q x := by
  simp only [energy,add_comm]

theorem interference (m : ℂ) (b : Bool) (g : ℝ) (x : State) :
    drive m (encode m b) g x =
      energy (Complex.normSq m) x - (4*g*Complex.normSq m) * orient b x := by
  cases b <;> simp [drive,encode,orient,Complex.normSq_apply] <;> ring_nf; simp

theorem compact_valid : IsCompact {x : State | Valid x} := by
  have unit (x : ℂ) : Complex.normSq x = 1 ↔ x ∈ Metric.sphere (0:ℂ) 1 := by
    rw [Complex.normSq_eq_norm_sq,Metric.mem_sphere,dist_zero_right]
    constructor
    · intro h
      nlinarith [norm_nonneg x]
    intro h
    rw [h,one_pow]
  have e : {x : State | Valid x} = Metric.sphere (0:ℂ) 1 ×ˢ Metric.sphere (0:ℂ) 1 := by
    ext x
    exact and_congr (unit x.1) (unit x.2)
  rw [e]
  exact (isCompact_sphere _ _).prod (isCompact_sphere _ _)

theorem minimum (m z : ℂ) (g : ℝ) :
    ∃ x : State, Valid x ∧ ∀ y, Valid y → drive m z g x ≤ drive m z g y := by
  have ct : Continuous (drive m z g) := by
    unfold drive energy side
    fun_prop
  obtain ⟨x,h,v⟩ := compact_valid.exists_isMinOn
    ⟨well 0 false,well_valid le_rfl zero_le_one false⟩ ct.continuousOn
  exact ⟨x,h,fun _ hy => v hy⟩

theorem select {m : ℂ} {g : ℝ} {x : State} (b : Bool) (valid : Valid x)
    (lo : 0 < Complex.normSq m) (hi : Complex.normSq m < 1) (pos : 0 < g)
    (cheap : drive m (encode m b) g x ≤ drive m (encode m b) g (well (Complex.normSq m) b)) :
    0 < orient b x ∧ excess (Complex.normSq m) x < 4*g*Complex.normSq m := by
  let q := Complex.normSq m
  let w := well q b
  let η := 4*g*q
  have ep : 0 < η := mul_pos (by positivity) lo
  have wp : 0 < orient b w := by
    cases b
    · exact neg_pos.mpr (distinct lo.le hi).1
    · exact (distinct lo.le hi).2
  have bound : orient b x ≤ 1 := by
    have u := valid.1
    rw [Complex.normSq_apply] at u
    cases b <;> simp [orient,side] <;> nlinarith [sq_nonneg x.1.re]
  rw [interference,interference,square valid,square (well_valid lo.le hi.le b),well_cost] at cheap
  change base q + excess q x - η * orient b x ≤ base q + 0 - η * orient b w at cheap
  have pay : excess q x < η * orient b x := by linarith [mul_pos ep wp]
  refine ⟨pos_of_mul_pos_right (lt_of_le_of_lt (Complex.normSq_nonneg _) pay) ep.le,?_⟩
  exact pay.trans_le (mul_le_of_le_one_right ep.le bound)

/-- The bias is absent on S. The input may vary throughout S. -/
theorem retain {A : Type*} [TopologicalSpace A] {S : Set A} (connected : IsPreconnected S)
    (x : A → State) (ct : ContinuousOn x S) (q : A → ℝ)
    (valid : ∀ t ∈ S, Valid (x t)) (lo : ∀ t ∈ S, 0 ≤ q t)
    (safe : ∀ t ∈ S, excess (q t) (x t) < barrier (q t))
    {u v : A} (hu : u ∈ S) (hv : v ∈ S) :
    readBit (x u) = readBit (x v) := by
  have impossible {a b : A} (ha : a ∈ S) (hb : b ∈ S)
      (neg : side (x a) ≤ 0) (pos : 0 < side (x b)) : False := by
    obtain ⟨t,ht,z⟩ := crossing connected x ct q valid lo ha hb neg pos.le
    exact (safe t ht).not_ge z
  by_cases a : 0 < side (x u) <;> by_cases b : 0 < side (x v)
  · simp [readBit,a,b]
  · exact (impossible hv hu (not_lt.mp b) a).elim
  · exact (impossible hu hv (not_lt.mp a) b).elim
  · simp [readBit,a,b]

theorem written {m : ℂ} {g : ℝ} (b : Bool) (lo : 0 < Complex.normSq m)
    (hi : Complex.normSq m < 1) (pos : 0 < g)
    (weak : 4*g*Complex.normSq m ≤ barrier (Complex.normSq m)) :
    ∃ x : State, Valid x ∧ (∀ y, Valid y → drive m (encode m b) g x ≤ drive m (encode m b) g y) ∧
      readBit x = b ∧ excess (Complex.normSq m) x < barrier (Complex.normSq m) := by
  obtain ⟨x,h,minim⟩ := minimum m (encode m b) g
  obtain ⟨a,d⟩ := select b h lo hi pos (minim _ (well_valid lo.le hi.le b))
  refine ⟨x,h,minim,?_,d.trans_le weak⟩
  cases b
  · have e : side x < 0 := neg_pos.mp a
    simp [readBit,e.not_gt]
  · have e : 0 < side x := a
    simp [readBit,e]

theorem ceiling {x : State} (valid : Valid x) (q : ℝ) :
    excess q x < barrier q ↔ energy q x < 4 := by
  rw [square valid]
  unfold barrier base
  constructor <;> intro h <;> linarith

theorem withdraw {q r : ℝ} (le : r ≤ q) (x : State) : energy r x ≤ energy q x :=
  by
    unfold energy
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith)
      (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))) le_rfl

/-- Removing the bias at fixed phases and withdrawing the bank leaves
the readout below the same separating ceiling at every lower fraction.
This is a possible preparation, with no assumption of automatic relaxation. -/
theorem store {m : ℂ} {g : ℝ} (b : Bool) (lo : 0 < Complex.normSq m)
    (hi : Complex.normSq m < 1) (pos : 0 < g)
    (weak : 4*g*Complex.normSq m ≤ barrier (Complex.normSq m)) :
    ∃ x : State, Valid x ∧ readBit x = b ∧
      (∀ y, Valid y → drive m (encode m b) g x ≤ drive m (encode m b) g y) ∧
      ∀ q ≤ Complex.normSq m, energy q x < 4 := by
  obtain ⟨x,h,mn,a,e⟩ := written b lo hi pos weak
  exact ⟨x,h,a,mn,fun _ le => (withdraw le x).trans_lt ((ceiling h _).mp e)⟩

theorem protected_read {S : Set (ℝ × State)} (connected : IsPreconnected S)
    (safe : ∀ z ∈ S, 0 ≤ z.1 ∧ Valid z.2 ∧ energy z.1 z.2 < 4)
    {u v : ℝ × State} (hu : u ∈ S) (hv : v ∈ S) :
    readBit u.2 = readBit v.2 := by
  exact retain connected Prod.snd continuous_snd.continuousOn Prod.fst
    (fun z hz => (safe z hz).2.1) (fun z hz => (safe z hz).1)
    (fun z hz => (ceiling (safe z hz).2.1 z.1).mpr (safe z hz).2.2) hu hv

end
end Unification.RegistrationSpine.MemorySelection
#print axioms Unification.RegistrationSpine.MemorySelection.mirror
#print axioms Unification.RegistrationSpine.MemorySelection.interference
#print axioms Unification.RegistrationSpine.MemorySelection.compact_valid
#print axioms Unification.RegistrationSpine.MemorySelection.minimum
#print axioms Unification.RegistrationSpine.MemorySelection.select
#print axioms Unification.RegistrationSpine.MemorySelection.retain
#print axioms Unification.RegistrationSpine.MemorySelection.written
#print axioms Unification.RegistrationSpine.MemorySelection.ceiling
#print axioms Unification.RegistrationSpine.MemorySelection.withdraw
#print axioms Unification.RegistrationSpine.MemorySelection.store
#print axioms Unification.RegistrationSpine.MemorySelection.protected_read
