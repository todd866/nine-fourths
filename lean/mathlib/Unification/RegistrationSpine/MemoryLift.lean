import Unification.RegistrationSpine.MemoryRoute

/-!
# Lifting switching routes to an actual family of bank configurations

The first coordinate of a labelled state is the bank label s. The
energy is evaluated at the supplied fraction f(s), never a freely
adjustable control. A label carries no assumption on duration or motion.
-/
namespace Unification.RegistrationSpine.MemoryLift
open PhaseMemory PhaseBarrier MemoryControl MemoryRoute Set
noncomputable section

abbrev Labelled := ℝ × State
def project (f : ℝ → ℝ) (w : Labelled) : Joint := (f w.1,w.2)
def Passage (f : ℝ → ℝ) (c r a d budget : ℝ) : Prop :=
  ∃ S : Set Labelled, IsPreconnected S ∧ (a,well r false) ∈ S ∧
    (d,well r true) ∈ S ∧ ∀ w ∈ S, w.1 ∈ Icc a d ∧
      allowed c r 1 budget (project f w)

variable {f : ℝ → ℝ} {r a b d c : ℝ}

/-- Pick a closed excursion containing the peak sample. The endpoint
levels are exact even when the initial bracket overshoots them. -/
theorem excursion (cf : Continuous f) {x y : ℝ}
    (xb : x < b) (by' : b < y) (lo : f x ≤ r) (hi : r < f b) (back : f y ≤ r) :
    ∃ a d, x ≤ a ∧ a < b ∧ b < d ∧ d ≤ y ∧ f a = r ∧ f d = r ∧
      ∀ s ∈ Icc a d, r ≤ f s := by
  have closed : IsClosed {s | f s = r} := isClosed_eq cf continuous_const
  obtain ⟨u,hu,fu⟩ := intermediate_value_Icc xb.le cf.continuousOn
    (show r ∈ Icc _ _ from ⟨lo,hi.le⟩)
  obtain ⟨v,hv,fv⟩ := intermediate_value_Icc' by'.le cf.continuousOn
    (show r ∈ Icc _ _ from ⟨back,hi.le⟩)
  obtain ⟨a,ha⟩ := (isCompact_Icc.inter_right closed).exists_isGreatest ⟨u,hu,fu⟩
  obtain ⟨d,hd⟩ := (isCompact_Icc.inter_right closed).exists_isLeast ⟨v,hv,fv⟩
  have fa : f a = r := ha.1.2
  have fd : f d = r := hd.1.2
  have ab := lt_of_le_of_ne ha.1.1.2 (fun e => hi.ne (fa.symm.trans (congrArg f e)))
  have bd := lt_of_le_of_ne hd.1.1.1 (fun e => hi.ne (fd.symm.trans (congrArg f e.symm)))
  refine ⟨a,d,ha.1.1.1,ab,bd,hd.1.1.2,fa,fd,?_⟩
  rintro s ⟨sa,sd⟩
  by_contra! lt
  rcases le_total s b with sb|bs
  · obtain ⟨z,⟨sz,zb⟩,fz⟩ := intermediate_value_Icc sb cf.continuousOn
      (show r ∈ Icc _ _ from ⟨lt.le,hi.le⟩)
    have za := ha.2 (show z ∈ Icc x b ∩ {w | f w = r} from
      ⟨⟨ha.1.1.1.trans (sa.trans sz),zb⟩,fz⟩)
    exact lt.ne ((congrArg f (le_antisymm (sz.trans za) sa)).trans fa)
  obtain ⟨z,⟨bz,zs⟩,fz⟩ := intermediate_value_Icc' bs cf.continuousOn
    (show r ∈ Icc _ _ from ⟨lt.le,hi.le⟩)
  have dz := hd.2 (show z ∈ Icc b y ∩ {w | f w = r} from
    ⟨⟨bz,zs.trans (sd.trans hd.1.1.2)⟩,fz⟩)
  exact lt.ne ((congrArg f (le_antisymm sd (dz.trans zs))).trans fd)

theorem necessity (cf : Continuous f) (fa : f a = r) (fd : f d = r)
    {budget : ℝ} (path : Passage f c r a d budget) : Route c r 1 budget := by
  obtain ⟨S,s,a',d',ok⟩ := path
  have cp : Continuous (project f) := (cf.comp continuous_fst).prodMk continuous_snd
  refine ⟨_,s.image _ cp.continuousOn,⟨_,a',?_⟩,⟨_,d',?_⟩,?_⟩
  · simp [project,fa]
  · simp [project,fd]
  rintro _ ⟨z,hz,rfl⟩
  exact (ok z hz).2

def follow (f : ℝ → ℝ) (bit : Bool) (s : ℝ) : Labelled := (s,well (f s) bit)

theorem continuous_follow (cf : Continuous f) (bit : Bool) : Continuous (follow f bit) :=
  continuous_id.prodMk (((continuous_track bit).comp cf).snd)

theorem passage (cf : Continuous f) (ab : a ≤ b) (bd : b ≤ d) (lr : 0 ≤ r)
    (fa : f a = r) (fd : f d = r) (band : ∀ s ∈ Icc a d, f s ∈ Icc r 1)
    (c budget : ℝ) (entryOK : entry c r ≤ budget) (crestOK : crest c r (f b) ≤ budget) :
    Passage f c r a d budget := by
  have mid : b ∈ Icc a d := ⟨ab,bd⟩
  have hb := band b mid
  obtain ⟨cut,hcut,left,right,ok⟩ :=
    (exact_height (lr.trans hb.1) hb.2 (barrier (f b))).mpr le_rfl
  let L := follow f false '' Icc a b
  let B := (fun x : State => (b,x)) '' cut
  let R := follow f true '' Icc b d
  have lc : IsPreconnected L := isPreconnected_Icc.image _ (continuous_follow cf _).continuousOn
  have bc : IsPreconnected B := hcut.image _ (by fun_prop)
  have rc : IsPreconnected R := isPreconnected_Icc.image _ (continuous_follow cf _).continuousOn
  have join := IsPreconnected.union (b,well (f b) false)
    (show (b,well (f b) false) ∈ L from ⟨b,⟨ab,le_rfl⟩,rfl⟩)
    (show (b,well (f b) false) ∈ B from ⟨_,left,rfl⟩) lc bc
  have both := IsPreconnected.union (b,well (f b) true)
    (show (b,well (f b) true) ∈ L ∪ B from Or.inr ⟨_,right,rfl⟩)
    (show (b,well (f b) true) ∈ R from ⟨b,⟨le_rfl,bd⟩,rfl⟩) join rc
  have safe (s) (hs : s ∈ Icc a d) (bit : Bool) :
      allowed c r 1 budget (project f (follow f bit s)) := by
    have h := band s hs
    exact ⟨lr.trans h.1,h.2,well_valid (lr.trans h.1) h.2 bit,
      (climb_le c r (lr.trans h.1) h.2 h.1 bit).trans entryOK⟩
  refine ⟨_,both,Or.inl (Or.inl ⟨a,⟨le_rfl,ab⟩,by simp [follow,fa]⟩),
    Or.inr ⟨d,⟨bd,le_rfl⟩,by simp [follow,fd]⟩,?_⟩
  rintro z ((l|m)|u)
  · obtain ⟨s,⟨x,y⟩,rfl⟩ := l
    exact ⟨⟨x,y.trans bd⟩,safe s ⟨x,y.trans bd⟩ false⟩
  · obtain ⟨x,hx,rfl⟩ := m
    refine ⟨mid,lr.trans hb.1,hb.2,(ok x hx).1,?_⟩
    change rise c r (f b,x) ≤ budget
    rw [split_rise c r (ok x hx).1]
    simp only
    linarith [(ok x hx).2]
  obtain ⟨s,⟨x,y⟩,rfl⟩ := u
  exact ⟨⟨ab.trans x,y⟩,safe s ⟨ab.trans x,y⟩ true⟩

end
end Unification.RegistrationSpine.MemoryLift
#print axioms Unification.RegistrationSpine.MemoryLift.excursion
#print axioms Unification.RegistrationSpine.MemoryLift.necessity
#print axioms Unification.RegistrationSpine.MemoryLift.continuous_follow
#print axioms Unification.RegistrationSpine.MemoryLift.passage
