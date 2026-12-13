import Unification.RegistrationSpine.ShearArray

/-!
# Undoing a substitution using only the registered interaction

The response is allowed to change. A decoder knows the substitution
and the fixed partner, but receives only one scalar about the other
pulse. A nonzero interaction in a shared kernel gives an exact collision
and a lower bound on the error of every such decoder.
-/
namespace Unification.RegistrationSpine.ShearRecall
open DetectorSelection ReversibleShear ShearSelection ShearThermal PhaseArray
noncomputable section
variable {E : Type*} [AddCommGroup E] [Module ℂ E] {F : (E → ℝ) → ℝ}

/-- There is no restriction on the decoder. In particular it need
not be monotone, linear, continuous or the same for different partners. -/
def Recall (F : (E → ℝ) → ℝ) : Prop :=
  ∀ (v : E) (p : Pulse E), p v = 0 → ∀ q : Pulse E, q v = 0 →
    ∃ undo : ℝ → ℝ, ∀ u : Pulse E, undo (score F (pull v p 1 u) q) = score F u q

/-- Equal readings remain equal on undoing the substitution. -/
def Ties (F : (E → ℝ) → ℝ) : Prop :=
  ∀ (v : E) (p : Pulse E), p v = 0 → ∀ q : Pulse E, q v = 0 →
    ∀ u w : Pulse E, score F (pull v p 1 u) q = score F (pull v p 1 w) q →
      score F u q = score F w q

theorem recall_ties (r : Recall F) : Ties F := by
  intro v p pv q qv u w eq
  obtain ⟨undo,d⟩ := r v p pv q qv
  rw [← d u,← d w,eq]

theorem invariant_recall (h : Invariant F) : Recall F := by
  intro v p pv q qv
  refine ⟨id,fun u => ?_⟩
  simpa only [fixed qv,id_eq] using h v p pv u q 1

/-- The quadratic coefficient is the hidden interaction. -/
theorem parabola (h : PairLaw F) (c : Continuous F) {v : E} {u : Pulse E}
    (hu : u v = 1) (p q : Pulse E) :
    ∃ b : ℝ, ∀ t : ℝ, score F (pull v p t u) q =
      score F u q + t*b + t^2*score F p q := by
  let r := fun x : E => 2*((u x).re*(p x).re + (u x).im*(p x).im)
  let g := fun y => cross F y (intensity q)
  have cg : Continuous g := by unfold g cross; fun_prop
  let L : (E → ℝ) →L[ℝ] ℝ :=
    (AddMonoidHom.mk' g (fun a b => DetectorSelection.split h a b _)).toRealLinearMap cg
  refine ⟨L r,fun t => ?_⟩
  have a : intensity (pull v p t u) = intensity u + t • r + t^2 • intensity p := by
    funext x
    simp [intensity,pull,hu,Complex.normSq_apply,r]
    ring
  change L (intensity (pull v p t u)) = L (intensity u) + t*L r + t^2*L (intensity p)
  rw [a,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

/-- Two inputs have old scores with arbitrary separation but the same new score.
Translation of the parabola about its vertex gives the exact separation. -/
theorem collision (h : PairLaw F) (c : Continuous F) {v : E} (nv : v ≠ 0)
    {p : Pulse E} (pv : p v = 0) (q : Pulse E) (ne : score F p q ≠ 0) (d : ℝ) :
    ∃ u w : Pulse E, score F (pull v p 1 u) q = score F (pull v p 1 w) q ∧
      score F u q - score F w q = 2 * (d * score F p q) := by
  obtain ⟨a,ha⟩ := Module.Projective.exists_dual_eq_one ℂ nv
  obtain ⟨b,f⟩ := parabola h c ha p q
  let t := -(b + d * score F p q) / (2 * score F p q)
  have z : t * (2 * score F p q) = -(b + d * score F p q) :=
    div_mul_cancel₀ _ (mul_ne_zero (by norm_num) ne)
  refine ⟨pull v p ((t-1:ℝ):ℂ) a,pull v p ((t+d-1:ℝ):ℂ) a,?_,?_⟩
  · rw [combine pv,combine pv,show (1:ℂ) + ((t-1:ℝ):ℂ) = t by push_cast; ring,
      show (1:ℂ) + ((t+d-1:ℝ):ℂ) = ((t+d:ℝ):ℂ) by push_cast; ring,f,f]
    linear_combination -d * z
  rw [f,f]
  linear_combination -d * z

theorem error_floor (h : PairLaw F) (c : Continuous F) {v : E} (nv : v ≠ 0)
    {p : Pulse E} (pv : p v = 0) (q : Pulse E) (undo : ℝ → ℝ) (d : ℝ) {ε : ℝ}
    (err : ∀ u, |undo (score F (pull v p 1 u) q) - score F u q| ≤ ε) :
    |d * score F p q| ≤ ε := by
  by_cases ne : score F p q = 0
  · rw [ne,mul_zero,abs_zero]
    exact (abs_nonneg _).trans (err p)
  obtain ⟨u,w,tie,d⟩ := collision h c nv pv q ne d
  have a := err u
  have b := err w
  rw [tie,abs_le] at a
  rw [abs_le] at b ⊢
  constructor <;> linarith

/-- Even a decoder with some finite worst-case error for each
substitution and partner suffices. Pulse amplitudes are unrestricted. -/
def Approximate (F : (E → ℝ) → ℝ) : Prop :=
  ∀ (v : E) (p : Pulse E), p v = 0 → ∀ q : Pulse E, q v = 0 →
    ∃ (undo : ℝ → ℝ) (ε : ℝ), ∀ u : Pulse E,
      |undo (score F (pull v p 1 u) q) - score F u q| ≤ ε

theorem approximate_quiet (h : PairLaw F) (c : Continuous F) (r : Approximate F) :
    Quiet F := by
  intro v nv p q pv qv
  by_contra ne
  obtain ⟨undo,ε,err⟩ := r v p pv q qv
  have e := error_floor h c nv pv q undo ((ε+1)/score F p q) err
  rw [div_mul_cancel₀ _ ne,abs_le] at e
  linarith

theorem quiet (h : PairLaw F) (c : Continuous F) (t : Ties F) : Quiet F := by
  intro v nv p q pv qv
  by_contra ne
  obtain ⟨u,w,tie,d⟩ := collision h c nv pv q ne 1
  rw [one_mul,t v p pv q qv u w tie,sub_self] at d
  exact ne (by linarith)

theorem ties_iff (mixing : HasShear E) (h : PairLaw F) (c : Continuous F)
    (dbl : ∀ r, F (r+r) = 4 * F r) (live : ∃ r, Built r ∧ F r ≠ 0) :
    Ties F ↔ Matches F := by
  exact ⟨fun t => admissible_matches (of_quiet mixing h dbl (quiet h c t) live) c,
    fun m => recall_ties (invariant_recall (matches_invariant m))⟩

theorem robust_iff (mixing : HasShear E) (h : PairLaw F) (c : Continuous F)
    (dbl : ∀ r, F (r+r) = 4 * F r) (live : ∃ r, Built r ∧ F r ≠ 0) :
    Approximate F ↔ Matches F := by
  constructor
  · intro r
    exact admissible_matches (of_quiet mixing h dbl (approximate_quiet h c r) live) c
  intro m v p pv q qv
  obtain ⟨undo,d⟩ := invariant_recall (matches_invariant m) v p pv q qv
  exact ⟨undo,0,fun u => by rw [d,sub_self,abs_zero]⟩

/-- Starting with only the array, its live response and a nontrivial
mixing, recover the calibrated Gibbs law iff the scalar suffices. -/
theorem oscillator {ι : Type*} [Fintype ι] (f : (E → ℝ) →ₗ[ℝ] (ι → ℝ)) (q : ι → ℝ)
    (mixing : HasShear E) (c : Continuous f) (live : ∃ r, Built r ∧ signal f q r ≠ 0) :
    Recall (signal f q) ↔ Matches (signal f q) := by
  have h := composition f q (fun _ => (hasSum_fintype _).summable)
  have e := ties_iff mixing h (ShearArray.continuous_signal f q c) (ShearArray.twice f q) live
  exact ⟨fun r => e.mp (recall_ties r),fun m => invariant_recall (matches_invariant m)⟩

end
end Unification.RegistrationSpine.ShearRecall
#print axioms Unification.RegistrationSpine.ShearRecall.recall_ties
#print axioms Unification.RegistrationSpine.ShearRecall.invariant_recall
#print axioms Unification.RegistrationSpine.ShearRecall.parabola
#print axioms Unification.RegistrationSpine.ShearRecall.collision
#print axioms Unification.RegistrationSpine.ShearRecall.error_floor
#print axioms Unification.RegistrationSpine.ShearRecall.approximate_quiet
#print axioms Unification.RegistrationSpine.ShearRecall.quiet
#print axioms Unification.RegistrationSpine.ShearRecall.ties_iff
#print axioms Unification.RegistrationSpine.ShearRecall.robust_iff
#print axioms Unification.RegistrationSpine.ShearRecall.oscillator
