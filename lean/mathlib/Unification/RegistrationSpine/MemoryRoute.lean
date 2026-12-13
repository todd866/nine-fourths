import Unification.RegistrationSpine.MemoryControl

/-!
# A sharp joint barrier, including the cost of moving the receiver

Follow one minimum as the coherence increases, cross at the maximum
available coherence, and follow the other minimum back. These are
connected sets of configurations, with no chosen speed or dynamics.
-/
namespace Unification.RegistrationSpine.MemoryRoute
open PhaseMemory PhaseBarrier MemoryControl Real Set
noncomputable section
variable {c r cap budget : ℝ}

def track (b : Bool) (q : ℝ) : Joint := (q,well q b)

theorem continuous_track (b : Bool) : Continuous (track b) := by
  have e : track b = (fun q : ℝ => (q,
      (((((1+q)/2:ℝ):ℂ) + ((if b then height q else -height q : ℝ):ℂ)*Complex.I),
       ((((1+q)/2:ℝ):ℂ) - ((if b then height q else -height q : ℝ):ℂ)*Complex.I)))) := by
    funext q
    apply Prod.ext
    · rfl
    apply Prod.ext <;> apply Complex.ext <;> simp [track,well,pair]
  rw [e]
  cases b <;> simp only [height,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

theorem upper (lr : 0 ≤ r) (rc : r ≤ cap) (cu : cap ≤ 1)
    (h : heightNeeded c r cap ≤ budget) : Route c r cap budget := by
  obtain ⟨entryOK,crestOK⟩ := max_le_iff.mp h
  have lp := lr.trans rc
  obtain ⟨cut,hcut,f,t,ok⟩ := (exact_height lp cu (barrier cap)).mpr le_rfl
  let bridge := (fun x : State => (cap,x)) '' cut
  let leg := fun b => track b '' Icc r cap
  have connected (b) : IsPreconnected (leg b) :=
    isPreconnected_Icc.image _ (continuous_track b).continuousOn
  have join : IsPreconnected bridge := hcut.image _ (by fun_prop)
  have endpt (b) : (cap,well cap b) ∈ leg b := ⟨cap,⟨rc,le_rfl⟩,rfl⟩
  have start (b) : (r,well r b) ∈ leg b := ⟨r,⟨le_rfl,rc⟩,rfl⟩
  have first := IsPreconnected.union (cap,well cap false) (endpt false)
    (show (cap,well cap false) ∈ bridge from ⟨_,f,rfl⟩) (connected false) join
  have corner : (cap,well cap true) ∈ leg false ∪ bridge := Or.inr ⟨_,t,rfl⟩
  have both := IsPreconnected.union _ corner (endpt true) first (connected true)
  have safe (b) : ∀ z ∈ leg b, allowed c r cap budget z := by
    rintro _ ⟨q,⟨a,d⟩,rfl⟩
    exact ⟨lr.trans a,d,well_valid (lr.trans a) (d.trans cu) b,
      (climb_le c r (lr.trans a) (d.trans cu) a b).trans entryOK⟩
  refine ⟨_,both,Or.inl (Or.inl (start false)),Or.inr (start true),?_⟩
  rintro z ((l|m)|u)
  · exact safe false z l
  · obtain ⟨x,hx,rfl⟩ := m
    refine ⟨lp,le_rfl,(ok x hx).1,?_⟩
    rw [split_rise c r (ok x hx).1]
    change crest c r cap - barrier cap + excess cap x ≤ budget
    linarith [(ok x hx).2]
  exact safe true z u

theorem exact (pos : 0 ≤ c) (lr : 0 ≤ r) (rc : r ≤ cap) (cu : cap ≤ 1)
    (budget : ℝ) : Route c r cap budget ↔ heightNeeded c r cap ≤ budget :=
  ⟨lower pos lr (rc.trans cu),upper lr rc cu⟩

/-- Zero extra height above the starting energy is a geometric statement.
It says nothing about the time to switch or the heat of a thermal reset. -/
theorem no_climb (pos : 0 ≤ c) (lr : 0 ≤ r) (rc : r ≤ cap) (cu : cap ≤ 1) :
    Route c r cap 0 ↔ 2*(1-r) ≤ c ∧ barrier r ≤ c*(cap-r) := by
  rw [exact pos lr rc cu,heightNeeded,max_le_iff,entry,crest,sub_nonpos]
  have z : (max 0 (1-r-c/2))^2 ≤ 0 ↔ 2*(1-r) ≤ c := by
    constructor
    · intro h
      nlinarith [le_max_right (0:ℝ) (1-r-c/2)]
    intro h
    rw [max_eq_left (by linarith : 1-r-c/2 ≤ 0)]
    norm_num
  rw [z]

theorem half_way (pos : 0 ≤ c) (lr : 0 ≤ r) (ru : r ≤ 1) :
    Route c r ((1+r)/2) 0 ↔ 2*(1-r) ≤ c := by
  rw [no_climb pos lr (by linarith : r ≤ (1+r)/2) (by linarith)]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  unfold barrier
  nlinarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr ru)]

theorem free_limit (c : ℝ) (ru : r ≤ 1) :
    heightNeeded c r 1 = entry c r := by
  unfold heightNeeded entry crest barrier
  apply max_eq_left
  rcases le_total (1-r-c/2) 0 with a|a
  · rw [max_eq_left a]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ru) a]
  rw [max_eq_right a]
  nlinarith [sq_nonneg (c/2)]

end
end Unification.RegistrationSpine.MemoryRoute
#print axioms Unification.RegistrationSpine.MemoryRoute.continuous_track
#print axioms Unification.RegistrationSpine.MemoryRoute.upper
#print axioms Unification.RegistrationSpine.MemoryRoute.exact
#print axioms Unification.RegistrationSpine.MemoryRoute.no_climb
#print axioms Unification.RegistrationSpine.MemoryRoute.half_way
#print axioms Unification.RegistrationSpine.MemoryRoute.free_limit
