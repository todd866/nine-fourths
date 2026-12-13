import Unification.RegistrationSpine.PhaseMemory

/-!
# Exact communication height of the oscillator memory

A switching route may use any connected set of valid states. A
parameter in the constructive upper bound labels configurations
on a circle. No propagation speed, dynamics or clock is specified.
-/
namespace Unification.RegistrationSpine.PhaseBarrier
open PhaseMemory Real Set
noncomputable section
variable {q : ℝ}

theorem separator {x : State} (h : Valid x) (l : 0 ≤ q) (z : side x = 0) :
    barrier q ≤ excess q x := by
  obtain ⟨a,b⟩ := h
  change x.1.im = 0 at z
  rw [Complex.normSq_apply,z] at a
  rw [Complex.normSq_apply] at b
  have unit : x.1.re = 1 ∨ x.1.re = -1 := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    nlinarith
  have bound : x.2.re ≤ 1 := by nlinarith [sq_nonneg x.2.im]
  simp only [barrier,excess,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,z]
  rcases unit with e|e <;> rw [e] <;> nlinarith

theorem continuous_side : Continuous side := Complex.continuous_im.comp continuous_fst

/-- This obstruction survives a varying control q. No continuity
of q is needed as long as the stored phasors vary continuously. -/
theorem crossing {A : Type*} [TopologicalSpace A] {S : Set A}
    (connected : IsPreconnected S) (f : A → State) (c : ContinuousOn f S)
    (q : A → ℝ) (v : ∀ t ∈ S, Valid (f t)) (l : ∀ t ∈ S, 0 ≤ q t)
    {a b : A} (ha : a ∈ S) (hb : b ∈ S)
    (neg : side (f a) ≤ 0) (pos : 0 ≤ side (f b)) :
    ∃ t ∈ S, barrier (q t) ≤ excess (q t) (f t) := by
  obtain ⟨t,ht,z⟩ := connected.intermediate_value ha hb
    (continuous_side.comp_continuousOn c) (show (0:ℝ) ∈ Icc _ _ from ⟨neg,pos⟩)
  exact ⟨t,ht,separator (v t ht) (l t ht) z⟩

def arc (t : ℝ) := pair (sqrt (1-t^2)) t

theorem continuous_arc : Continuous arc := by
  have e : arc = fun t : ℝ =>
      ((((sqrt (1-t^2)):ℝ):ℂ) + t*Complex.I,
       (((sqrt (1-t^2)):ℝ):ℂ) - t*Complex.I) := by
    funext t
    apply Prod.ext <;> apply Complex.ext <;> simp [arc,pair]
  rw [e]
  fun_prop

theorem arc_wells (l : 0 ≤ q) (u : q ≤ 1) (b : Bool) :
    arc (if b then height q else -height q) = well q b := by
  have e : sqrt (1 - height q ^ 2) = (1+q)/2 := by
    rw [height_sq l u,sub_sub_cancel,sqrt_sq (by linarith)]
  cases b <;> simp only [arc,well,Bool.false_eq_true,ite_false,ite_true,neg_sq,e]

theorem arc_cost (l : 0 ≤ q) (u : q ≤ 1) {t : ℝ} (ht : t ∈ Icc (-height q) (height q)) :
    Valid (arc t) ∧ excess q (arc t) ≤ barrier q := by
  have b := sq_le_sq.mpr ((abs_le.mpr ht).trans (le_abs_self _))
  rw [height_sq l u] at b
  have pos : 0 ≤ 1-t^2 := by nlinarith [sq_nonneg ((1+q)/2)]
  have low : (1+q)/2 ≤ sqrt (1-t^2) := by
    rw [← sqrt_sq (show 0 ≤ (1+q)/2 by linarith)]
    exact sqrt_le_sqrt (by linarith)
  have high : sqrt (1-t^2) ≤ 1 := by
    simpa using sqrt_le_sqrt (show 1-t^2 ≤ 1 by nlinarith)
  refine ⟨valid_pair (by rw [sq_sqrt pos]; ring),?_⟩
  have a := pow_le_pow_left₀ (show 0 ≤ 2*sqrt (1-t^2) - (1+q) by linarith)
    (show 2*sqrt (1-t^2) - (1+q) ≤ 1-q by linarith) 2
  simp [arc,pair,excess,Complex.normSq_apply,barrier]
  linarith

def Reach (q budget : ℝ) : Prop :=
  ∃ S : Set State, IsPreconnected S ∧ well q false ∈ S ∧ well q true ∈ S ∧
    ∀ x ∈ S, Valid x ∧ excess q x ≤ budget

/-- Necessity allows every connected route. Sufficiency exhibits one
continuous arc. The energy budget is measured above the common minimum. -/
theorem exact_height (l : 0 ≤ q) (u : q ≤ 1) (budget : ℝ) :
    Reach q budget ↔ barrier q ≤ budget := by
  have h : 0 ≤ height q := sqrt_nonneg _
  constructor
  · rintro ⟨S,c,a,b,safe⟩
    obtain ⟨x,hx,e⟩ := crossing c id continuousOn_id (fun _ => q)
      (fun x hx => (safe x hx).1) (fun _ _ => l) a b (neg_nonpos.mpr h) h
    exact e.trans (safe x hx).2
  intro d
  refine ⟨arc '' Icc (-height q) (height q),
    isPreconnected_Icc.image _ continuous_arc.continuousOn,?_,?_,?_⟩
  · exact ⟨-height q,⟨le_rfl,by linarith⟩,arc_wells l u false⟩
  · exact ⟨height q,⟨by linarith,le_rfl⟩,arc_wells l u true⟩
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨(arc_cost l u ht).1,(arc_cost l u ht).2.trans d⟩

end
end Unification.RegistrationSpine.PhaseBarrier
#print axioms Unification.RegistrationSpine.PhaseBarrier.separator
#print axioms Unification.RegistrationSpine.PhaseBarrier.continuous_side
#print axioms Unification.RegistrationSpine.PhaseBarrier.crossing
#print axioms Unification.RegistrationSpine.PhaseBarrier.continuous_arc
#print axioms Unification.RegistrationSpine.PhaseBarrier.arc_wells
#print axioms Unification.RegistrationSpine.PhaseBarrier.arc_cost
#print axioms Unification.RegistrationSpine.PhaseBarrier.exact_height
