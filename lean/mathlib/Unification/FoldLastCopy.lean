import Unification.FoldContactReset

/-!
# Clearing the last copy

For two finite systems, the least heat of successive resets with side
information is independent of their order. A whole family of responses to
one shared input can be cleared together. Isolating each copy changes the
accounting boundary.
-/

namespace FoldLastCopy
noncomputable section
open Unification.Landauer Unification.FeedbackBound Unification.WriteResetCycle
open FoldContactReset

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- First blank A with access to B. Then exchange coordinate order and
blank B with access to the now blank A. -/
def clearBoth (bath : ThermalBath) (p : ProbDist (A × B)) (a : A) (b : B) : Set ℝ :=
  {Q | ∃ q ∈ resetHeat bath p a, ∃ r ∈ resetHeat bath
    (((ProbDist.pointMass a).prod (sndMarginal p)).mapEquiv (Equiv.prodComm A B)) b,
    Q = q + r}

/-- The second reset is on the actual endpoint distribution of the first. -/
theorem last (bath : ThermalBath) (p : ProbDist (A × B)) (a : A) (b : B) :
    IsLeast (resetHeat bath
      (((ProbDist.pointMass a).prod (sndMarginal p)).mapEquiv (Equiv.prodComm A B)) b)
      (bath.kT * shannonEntropy (sndMarginal p)) := by
  have h := conditional bath
    (((ProbDist.pointMass a).prod (sndMarginal p)).mapEquiv (Equiv.prodComm A B)) b
  rwa [fstMarginal_swap, sndMarginal_prod, mutualInfo_symm, mutualInfo_prod, sub_zero] at h

theorem total (bath : ThermalBath) (p : ProbDist (A × B)) (a : A) (b : B) :
    IsLeast (clearBoth bath p a b) (bath.kT * shannonEntropy p) := by
  have f := conditional bath p a
  have g := last bath p a b
  have e : bath.kT * shannonEntropy p =
      bath.kT * (shannonEntropy (fstMarginal p) - mutualInfo p) +
        bath.kT * shannonEntropy (sndMarginal p) := by unfold mutualInfo; ring
  constructor
  · exact ⟨_, f.1, _, g.1, e⟩
  · rintro _ ⟨q, hq, r, hr, rfl⟩
    rw [e]
    exact add_le_add (f.2 hq) (g.2 hr)

theorem either_order (bath : ThermalBath) (p : ProbDist (A × B)) (a : A) (b : B) :
    IsLeast (clearBoth bath p a b) (bath.kT * shannonEntropy p) ∧
    IsLeast (clearBoth bath (p.mapEquiv (Equiv.prodComm A B)) b a)
      (bath.kT * shannonEntropy p) := by
  refine ⟨total bath p a b, ?_⟩
  simpa only [shannonEntropy_mapEquiv] using
    total bath (p.mapEquiv (Equiv.prodComm A B)) b a

/-- All records are functions of the same source. They may be different,
redundant or constant. The source is available to the first reset. -/
theorem responses (bath : ThermalBath) (p : ProbDist A) {n : ℕ}
    (act : Fin n → A → B) (a : A) (blanks : Fin n → B) :
    let joint := (codeReadoutJoint p (fun x i => act i x)).mapEquiv
      (Equiv.prodComm A (Fin n → B))
    IsLeast (resetHeat bath joint blanks) 0 ∧
    IsLeast (clearBoth bath joint blanks a) (bath.kT * shannonEntropy p) := by
  let read := fun x i => act i x
  have e : fstMarginal (codeReadoutJoint p read) = p := fstMarginal_channelJoint p _
  let joint := (codeReadoutJoint p read).mapEquiv (Equiv.prodComm A (Fin n → B))
  have s : shannonEntropy joint = shannonEntropy p := by
    unfold joint
    rw [shannonEntropy_mapEquiv, shannonEntropy_codeReadoutJoint]
  have t : sndMarginal joint = p := by
    unfold joint
    rw [sndMarginal_swap, e]
  constructor
  · have h := conditional bath joint blanks
    unfold mutualInfo at h
    rw [s, t, add_sub_cancel_right, sub_self, mul_zero] at h
    exact h
  · have h := total bath joint blanks a
    rw [s] at h
    exact h

/-- Contrast a device restricted to each marginal in turn. Each of
these n copies has the same law, with no independence assumption. -/
theorem isolated (bath : ThermalBath) (p : ProbDist A) {n : ℕ} (a : A)
    (e : Fin n → ThermodynamicProcess (Ω := A) bath)
    (hi : ∀ i, (e i).initial = p) (hf : ∀ i, (e i).final = ProbDist.pointMass a) :
    n * (bath.kT * shannonEntropy p) ≤ ∑ i, (e i).heat := by
  calc
    _ = ∑ _i : Fin n, bath.kT * shannonEntropy p := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      have h := erasure_to_pointMass_heat_ge (e i) a (hf i)
      rwa [hi] at h

end
end FoldLastCopy
