import Unification.RegistrationSpine.MemoryValley

/-!
# Exact test for escape after removal of the signal

A state is open to both signs when the undriven energy sublevel at
that state connects to both wells. The positive direction constructs
a curve to (1,1), then uses the two halves of the symmetric arc.
-/
namespace Unification.RegistrationSpine.MemoryRelease
open PhaseMemory PhaseBarrier MemorySelection MemoryBoundary MemoryValley
  MemoryThreshold CommitInformation Set Real
noncomputable section
variable {q η : ℝ} {x : State} {b : Bool}

def OpenToBoth (q : ℝ) (x : State) : Prop :=
  ∃ S : Set State, IsPreconnected S ∧ x ∈ S ∧ well q false ∈ S ∧ well q true ∈ S ∧
    ∀ y ∈ S, Valid y ∧ energy q y ≤ energy q x

theorem necessary (l : 0 < q) (hi : q < 1) (path : OpenToBoth q x) :
    4 ≤ energy q x := by
  obtain ⟨S,s,_,a,c,ok⟩ := path
  obtain ⟨neg,pos⟩ := distinct l.le hi
  obtain ⟨y,hy,hit⟩ := crossing s id continuousOn_id (fun _ => q)
    (fun t ht => (ok t ht).1) (fun _ _ => l.le) a c neg.le pos.le
  exact le_trans (le_of_not_gt (fun h => hit.not_gt ((ceiling (ok y hy).1 q).mpr h))) (ok y hy).2

theorem to_center (l : 0 < q) (hi : q < 1) (best : Best b q η x) (high : 4 ≤ energy q x) :
    ∃ S : Set State, IsPreconnected S ∧ x ∈ S ∧ (1,1) ∈ S ∧
      ∀ y ∈ S, Valid y ∧ energy q y ≤ energy q x := by
  obtain ⟨h,σ,s,e⟩ := on_curve l best
  have sub : Icc x.1.re 1 ⊆ Icc (-1:ℝ) 1 := Icc_subset_Icc h.1 le_rfl
  refine ⟨curve q σ '' Icc x.1.re 1,
    isPreconnected_Icc.image _ ((continuous_curve l σ).mono sub),
    ⟨_,⟨le_rfl,h.2⟩,e.symm⟩,⟨_,⟨h.2,le_rfl⟩,end_curve l σ⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have ok := valid_curve l s (sub hz)
  refine ⟨ok,?_⟩
  have cost : energy q x = base q + (radius q x.1.re-1)^2 :=
    (congrArg (energy q) e).trans ((square (valid_curve l s h) q).trans
      (congrArg (base q + ·) (curve_cost l s h)))
  rw [square ok,curve_cost l s (sub hz)]
  have lower := (radial l hz.2).1
  have upper : radius q z ≤ radius q x.1.re := by
    unfold radius
    exact sqrt_le_sqrt (by nlinarith [hz.1])
  rcases le_total (radius q z) 1 with low | above
  · unfold base
    nlinarith
  rw [cost]
  exact add_le_add le_rfl (pow_le_pow_left₀ (sub_nonneg.mpr above) (sub_le_sub_right upper _) 2)

theorem both (l : 0 < q) (hi : q < 1) (best : Best b q η x) :
    OpenToBoth q x ↔ 4 ≤ energy q x := by
  refine ⟨necessary l hi,fun high => ?_⟩
  obtain ⟨S,s,hx,mid,ok⟩ := to_center l hi best high
  let T := arc '' Icc (-height q) (height q)
  have t : IsPreconnected T := isPreconnected_Icc.image _ continuous_arc.continuousOn
  have pos : 0 ≤ height q := sqrt_nonneg _
  have z : (1,1) ∈ T := by
    refine ⟨0,⟨by linarith,pos⟩,?_⟩
    apply Prod.ext <;> apply Complex.ext <;> simp [arc,pair]
  refine ⟨S ∪ T,IsPreconnected.union _ mid z s t,Or.inl hx,
    Or.inr ⟨_,⟨le_rfl,by linarith⟩,arc_wells l.le hi.le false⟩,
    Or.inr ⟨_,⟨by linarith,le_rfl⟩,arc_wells l.le hi.le true⟩,?_⟩
  rintro y (hy | ⟨a,ha,rfl⟩)
  · exact ok y hy
  obtain ⟨v,cap⟩ := arc_cost l.le hi.le ha
  refine ⟨v,?_⟩
  rw [square v]
  unfold barrier at cap
  unfold base
  linarith

theorem exact_release {m : ℂ} {g : ℝ} (lo : 0 < Complex.normSq m)
    (hi : Complex.normSq m < 1) (pos : 0 < g) (valid : Valid x)
    (opt : ∀ y, Valid y → drive m (encode m b) g x ≤ drive m (encode m b) g y) :
    OpenToBoth (Complex.normSq m) x ↔ margin (Complex.normSq m) g ≤ 0 := by
  have best : Best b (Complex.normSq m) (4*g*Complex.normSq m) x := by
    refine ⟨valid,fun y hy => ?_⟩
    simpa only [interference] using opt y hy
  rw [both lo hi best]
  exact not_lt.symm.trans ((not_congr (release lo hi pos valid opt).1).trans not_lt)

open AlignmentPotential PrimeCapture CommonReceiver

/-- Every fixed positive gain admits recurrent encounters with a
correctly selected sign and a route to both wells after disconnection. -/
theorem prime_escape {k : ℕ} (p : Fin (k+1) → Nat.Primes) {i j l : Fin (k+1)}
    (ij : p i ≠ p j) (il : p i ≠ p l) (jl : p j ≠ p l)
    {g : ℝ} (pos : 0 < g) (L : ℝ) :
    ∃ s > L, let m := mean (wave (phases p s))
             0 < Complex.normSq m ∧ Complex.normSq m < 1 ∧
             ∀ bit : Bool, ∃ y : State, Valid y ∧
               (∀ z, Valid z → drive m (encode m bit) g y ≤ drive m (encode m bit) g z) ∧
               readBit y = bit ∧ OpenToBoth (Complex.normSq m) y := by
  obtain ⟨s,hs,lo,hi,all⟩ := overdrive p ij il jl pos L
  let m := mean (wave (phases p s))
  refine ⟨s,hs,lo,hi,fun bit => ?_⟩
  obtain ⟨y,v,opt⟩ := minimum m (encode m bit) g
  obtain ⟨correct,above⟩ := all bit y v opt
  have neg := (release lo hi pos v opt).2.mp above
  exact ⟨y,v,opt,correct,(exact_release lo hi pos v opt).mpr neg.le⟩

end
end Unification.RegistrationSpine.MemoryRelease
#print axioms Unification.RegistrationSpine.MemoryRelease.necessary
#print axioms Unification.RegistrationSpine.MemoryRelease.to_center
#print axioms Unification.RegistrationSpine.MemoryRelease.both
#print axioms Unification.RegistrationSpine.MemoryRelease.exact_release
#print axioms Unification.RegistrationSpine.MemoryRelease.prime_escape
