import Unification.FoldBranchCost
import Unification.WriteResetCycle

/-!
# What can a partner still supply when a record is cleared?

Use the same finite joint state space for both strokes. The first coordinate
is the stored word. The second is what remains at the partner. Only the
first coordinate is reset. The model prices the reset stroke alone.
-/

namespace FoldContactReset
noncomputable section
open Unification Unification.Landauer Unification.FeedbackBound
open Unification.WriteResetCycle Unification.Collapse Unification.ComplexityEngine
open FoldSharedMotion FoldBranchCost Real

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Heat values admitted by Clausius while restoring the word to blank
and retaining the distribution of the partner. -/
def resetHeat (bath : ThermalBath) (p : ProbDist (A × B)) (blank : A) : Set ℝ :=
  {Q | ∃ e : ThermodynamicProcess (Ω := A × B) bath,
    e.initial = p ∧ e.final = (ProbDist.pointMass blank).prod (sndMarginal p) ∧ e.heat = Q}

/-- Includes noisy contacts. Only the available joint law enters. -/
theorem conditional (bath : ThermalBath) (p : ProbDist (A × B)) (blank : A) :
    IsLeast (resetHeat bath p blank)
      (bath.kT * (shannonEntropy (fstMarginal p) - mutualInfo p)) := by
  have eq : shannonEntropy (fstMarginal p) - mutualInfo p =
      shannonEntropy p - shannonEntropy (sndMarginal p) := by unfold mutualInfo; ring
  rw [eq]
  constructor
  · refine ⟨⟨p, (ProbDist.pointMass blank).prod (sndMarginal p),
        bath.kT * (shannonEntropy p - shannonEntropy (sndMarginal p)),
        ?_⟩, rfl, rfl, rfl⟩
    apply second_law_of_heat_ge_entropy_drop
    rw [shannonEntropy_prod, shannonEntropy_pointMass, zero_add]
  · rintro _ ⟨e, hi, hf, rfl⟩
    have e' := heat_ge_of_second_law e
    rwa [hi, hf, shannonEntropy_prod, shannonEntropy_pointMass, zero_add] at e'

/-- An r-bit contact can save at most r bits on a uniform m-bit reset.
No determinism, independence of errors or particular code is required. -/
theorem limited {m r : ℕ} (bath : ThermalBath) (p : ProbDist (Cube m × Cube r))
    (hu : fstMarginal p = ProbDist.uniform) (blank : Cube m)
    {Q : ℝ} (hQ : Q ∈ resetHeat bath p blank) :
    bath.kT * (((m : ℝ) - r) * Real.log 2) ≤ Q := by
  apply le_trans _ ((conditional bath p blank).2 hQ)
  rw [hu, shannonEntropy_uniform_cube, sub_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (mutualInfo_le_codeBits p) _)
    bath.kT_pos.le

/-- Specialise to a partner that is a deterministic function of the word. -/
abbrev costs (bath : ThermalBath) (p : ProbDist A) (side : A → B) (blank : A) :=
  resetHeat bath (codeReadoutJoint p side) blank

theorem exact_cost (bath : ThermalBath) (p : ProbDist A) (side : A → B) (blank : A) :
    IsLeast (costs bath p side blank)
      (bath.kT * (shannonEntropy p - shannonEntropy (sndMarginal (codeReadoutJoint p side)))) := by
  have h := conditional bath (codeReadoutJoint p side) blank
  unfold mutualInfo at h
  rw [shannonEntropy_codeReadoutJoint, show ∀ a b c : ℝ, a - (a + b - c) = c - b by
    intros; ring] at h
  exact h

theorem full (bath : ThermalBath) (p : ProbDist A) (blank : A) :
    IsLeast (costs bath p id blank) 0 := by
  have h := exact_cost bath p id blank
  rwa [← copyDist_eq_codeReadoutJoint, sndMarginal_copyDist, sub_self, mul_zero] at h

theorem expired (bath : ThermalBath) (p : ProbDist A) (blank : A) (b : B) :
    IsLeast (costs bath p (fun _ => b) blank) (bath.kT * shannonEntropy p) := by
  have h := exact_cost bath p (fun _ => b) blank
  have e : codeReadoutJoint p (fun _ => b) = p.prod (ProbDist.pointMass b) := by
    ext x
    rfl
  rwa [e, sndMarginal_prod, shannonEntropy_pointMass, sub_zero] at h

/-- The word is uniform here. Access to n out of n+k entries leaves
precisely k bits to clear. -/
theorem partial_contact (bath : ThermalBath) (n k : ℕ) (blank : Cube (n+k)) :
    IsLeast (costs bath ProbDist.uniform (cubeProject n k) blank)
      (k * (bath.kT * Real.log 2)) := by
  have h := exact_cost bath ProbDist.uniform (id ∘ cubeProject n k) blank
  rw [sndMarginal_codeReadoutJoint_uniform_cubeProject, ← copyDist_eq_codeReadoutJoint,
      sndMarginal_copyDist, shannonEntropy_uniform_cube, shannonEntropy_uniform_cube] at h
  rw [Nat.cast_add, show bath.kT * (((n : ℝ) + k) * Real.log 2 - n * Real.log 2) =
    k * (bath.kT * Real.log 2) by ring] at h
  exact h

/-- Each row is a lawful time history. Every row has the same past and
eventually the same future. At the peak a partner carries the stored word.
Later even its full position and velocity are back at the common origin. -/
theorem timing {m : ℕ} {κ : ℝ} (hk : 0 < κ) (bath : ThermalBath)
    (p : ProbDist (Cube m)) (blank : Cube m) :
    ∃ X U : Cube m → Fin m → ℝ → ℝ,
      (∀ w, Ensemble κ (X w) (U w) (X w) (U w)) ∧
      (∀ w i t, t ≤ 0 ∨ 2*π ≤ t → X w i t = 0 ∧ U w i t = 0) ∧
      ∀ Y V : Cube m → Fin m → ℝ → ℝ, (∀ w, Ensemble κ (X w) (U w) (Y w) (V w)) →
      (∀ (w : Cube m) (i : Fin m), decide (2 < Y w i π) = w i) ∧
      IsLeast (costs bath p (fun w i => decide (2 < Y w i π)) blank) 0 ∧
      ∀ t, 2*π ≤ t → IsLeast (costs bath p (fun w i => decide (2 < Y w i t)) blank)
        (bath.kT * shannonEntropy p) := by
  choose X U c r e z using (fun w : Cube m => all_patterns κ w)
  have fam (w : Cube m) : Ensemble κ (X w) (U w) (X w) (U w) := by
    intro i
    obtain ⟨a,b⟩ := r w i 0 (Or.inl le_rfl)
    exact ⟨c w i,a,b,a,b⟩
  refine ⟨X, U, fam, r, ?_⟩
  intro Y V h
  have peak (w : Cube m) (i : Fin m) : decide (2 < Y w i π) = w i := by
    rw [← (following hk (h w) i π).1, e]
    cases w i <;> norm_num
  refine ⟨peak, ?_, ?_⟩
  · rw [show (fun w i => decide (2 < Y w i π)) = id from funext fun w => funext (peak w)]
    exact full bath p blank
  · intro t ht
    have a : (fun w i => decide (2 < Y w i t)) = (fun _ : Cube m => fun _ : Fin m => false) := by
      funext w i
      rw [← (following hk (h w) i t).1, (r w i t (Or.inr ht)).1]
      norm_num
    rw [a]
    exact expired bath p blank _

end
end FoldContactReset
