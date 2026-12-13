import Unification.RegistrationSpine.PhaseBarrier

/-!
# A switch that can draw on collective alignment

Let q be the captured fraction. In units of the memory coupling,
the source has energy c (1-q), with c nonnegative. We compare
configurations to an initial well at q = r. The allowed collection
of joint configurations may explore any coherence up to cap.
-/
namespace Unification.RegistrationSpine.MemoryControl
open PhaseMemory PhaseBarrier Set
noncomputable section

abbrev Joint := ℝ × State
def total (c : ℝ) (z : Joint) := c * (1-z.1) + energy z.1 z.2
def rise (c r : ℝ) (z : Joint) := total c z - (c * (1-r) + base r)
def allowed (c r cap budget : ℝ) (z : Joint) : Prop :=
  0 ≤ z.1 ∧ z.1 ≤ cap ∧ Valid z.2 ∧ rise c r z ≤ budget

/-- The connected set can dip below the initial coherence r. -/
def Route (c r cap budget : ℝ) : Prop :=
  ∃ S : Set Joint, IsPreconnected S ∧ (r,well r false) ∈ S ∧
    (r,well r true) ∈ S ∧ ∀ z ∈ S, allowed c r cap budget z

def entry (c r : ℝ) := (max 0 (1-r-c/2))^2
def crest (c r q : ℝ) := barrier r - c * (q-r)
def heightNeeded (c r cap : ℝ) := max (entry c r) (crest c r cap)

variable {c r cap budget : ℝ}

theorem split_rise (c r : ℝ) {z : Joint} (valid : Valid z.2) :
    rise c r z = crest c r z.1 - barrier z.1 + excess z.1 z.2 := by
  rw [rise,total,square valid]
  unfold crest barrier base
  ring

theorem along_well (c r : ℝ) {q : ℝ} (l : 0 ≤ q) (u : q ≤ 1) (b : Bool) :
    rise c r (q,well q b) = (q-r) * (2*(1-r-c/2) - (q-r)) := by
  rw [split_rise c r (well_valid l u b)]
  simp only [well_cost,crest,barrier]
  ring

theorem climb_le (c r : ℝ) {q : ℝ} (l : 0 ≤ q) (u : q ≤ 1) (a : r ≤ q) (b : Bool) :
    rise c r (q,well q b) ≤ entry c r := by
  rw [along_well c r l u]
  unfold entry
  rcases le_total (1-r-c/2) 0 with h|h
  · rw [max_eq_left h]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr a) h]
  rw [max_eq_right h]
  nlinarith [sq_nonneg (q-r-(1-r-c/2))]

theorem crossing_cost {S : Set Joint} (s : IsPreconnected S)
    (a : (r,well r false) ∈ S) (b : (r,well r true) ∈ S)
    (ok : ∀ z ∈ S, allowed c r cap budget z) :
    ∃ z ∈ S, crest c r z.1 ≤ budget := by
  have h : 0 ≤ height r := Real.sqrt_nonneg _
  obtain ⟨z,hz,cut⟩ := crossing s Prod.snd continuous_snd.continuousOn Prod.fst
    (fun t ht => (ok t ht).2.2.1) (fun t ht => (ok t ht).1) a b (neg_nonpos.mpr h) h
  have eq := split_rise c r (ok z hz).2.2.1
  exact ⟨z,hz,by linarith [(ok z hz).2.2.2]⟩

/-- Every route has to cover both the cost at sign loss and the
highest intervening minimum before reaching that sign loss. -/
theorem lower (pos : 0 ≤ c) (lr : 0 ≤ r) (ru : r ≤ 1)
    (path : Route c r cap budget) : heightNeeded c r cap ≤ budget := by
  obtain ⟨S,s,a,b,ok⟩ := path
  obtain ⟨z,hz,cut⟩ := crossing_cost s a b ok
  have cheap {q : ℝ} (le : z.1 ≤ q) : crest c r q ≤ budget := by
    unfold crest at cut ⊢
    nlinarith [mul_le_mul_of_nonneg_left le pos]
  refine max_le ?_ (cheap (ok z hz).2.1)
  unfold entry
  rcases le_total (1-r-c/2) 0 with h|h
  · rw [max_eq_left h]
    have e := (ok _ a).2.2.2
    rw [along_well c r lr ru] at e
    linarith
  rw [max_eq_right h]
  by_cases small : z.1 ≤ 1-c/2
  · have hcut := cheap small
    unfold crest barrier at hcut
    nlinarith [sq_nonneg (c/2)]
  have mid : 1-c/2 ∈ Icc r z.1 := ⟨by linarith,le_of_not_ge small⟩
  obtain ⟨y,hy,eq⟩ := s.intermediate_value a hz continuous_fst.continuousOn mid
  have e := (ok y hy).2.2.2
  rw [split_rise c r (ok y hy).2.2.1,eq] at e
  have nn : 0 ≤ excess (1-c/2) y.2 := Complex.normSq_nonneg _
  unfold crest barrier at e
  linarith

end
end Unification.RegistrationSpine.MemoryControl
#print axioms Unification.RegistrationSpine.MemoryControl.split_rise
#print axioms Unification.RegistrationSpine.MemoryControl.along_well
#print axioms Unification.RegistrationSpine.MemoryControl.climb_le
#print axioms Unification.RegistrationSpine.MemoryControl.crossing_cost
#print axioms Unification.RegistrationSpine.MemoryControl.lower
