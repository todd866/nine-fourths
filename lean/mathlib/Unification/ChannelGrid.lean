import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Small open boxes with one more colour than coordinates

In units of the target width, each colour translates the integer grid
by a different fraction of a step. A coordinate can lie on a boundary
for at most one colour. Thus some grid contains the point in an open
box, even when different coordinates hit different boundaries.
-/

noncomputable section
namespace Unification.ChannelBound

def gridShift {n : ℕ} (r : Fin (n + 1)) : ℝ :=
  (r.val : ℝ) / ((n + 1 : ℕ) : ℝ)

theorem gridShift_mem {n : ℕ} (r : Fin (n + 1)) :
    0 ≤ gridShift r ∧ gridShift r < 1 := by
  unfold gridShift
  have hp : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  exact ⟨by positivity, (div_lt_one hp).mpr (Nat.cast_lt.mpr r.isLt)⟩

theorem gridShift_injective {n : ℕ} :
    Function.Injective (gridShift (n := n)) := by
  intro r s he
  have hp : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  exact Fin.ext (Nat.cast_injective ((div_left_inj₀ hp.ne').mp he))

theorem grid_avoid {I : Type} [Fintype I] (y : I → ℝ) :
    ∃ r : Fin (Fintype.card I + 1), ∀ i, Int.fract (y i) ≠ gridShift r := by
  by_contra hn
  have bad : ∀ r : Fin (Fintype.card I + 1), ∃ i, Int.fract (y i) = gridShift r := by
    intro r
    by_contra h
    exact hn ⟨r, fun i hi => h ⟨i, hi⟩⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice bad
  have inj : Function.Injective f := by
    intro r s h
    apply gridShift_injective
    rw [← hf r, ← hf s, h]
  have hc := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin] at hc
  exact Nat.not_succ_le_self _ hc

theorem small_grid {I : Type} [Fintype I] {η : ℝ} (hη : 0 < η) :
    ∃ (A : Type) (V : A → Set (I → ℝ)) (c : A → Fin (Fintype.card I + 1)),
      (∀ a, IsOpen (V a)) ∧
      (∀ z, ∃ a, z ∈ V a) ∧
      (∀ a b, c a = c b → ∀ z, z ∈ V a → z ∈ V b → a = b) ∧
      (∀ a, ∀ z ∈ V a, ∀ w ∈ V a, ∀ i, dist (z i) (w i) < η) := by
  let A := Fin (Fintype.card I + 1) × (I → ℤ)
  let V : A → Set (I → ℝ) := fun a =>
    {z | ∀ i, z i / η - gridShift a.1 ∈ Set.Ioo (a.2 i : ℝ) ((a.2 i : ℝ) + 1)}
  refine ⟨A, V, Prod.fst, ?_, ?_, ?_, ?_⟩
  · intro a
    unfold V
    rw [Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    have hd : Continuous (fun z : I → ℝ => z i / η) :=
      (continuous_apply (A := fun _ : I => ℝ) i).div_const η
    have hs : Continuous (fun _ : I → ℝ => gridShift a.1) := continuous_const
    have hc : Continuous (fun z : I → ℝ => z i / η - gridShift a.1) := hd.sub hs
    exact isOpen_Ioo.preimage hc
  · intro z
    obtain ⟨r, hr⟩ := grid_avoid (fun i => z i / η)
    refine ⟨(r, fun i => ⌊z i / η - gridShift r⌋), ?_⟩
    intro i
    refine ⟨lt_of_le_of_ne (Int.floor_le _) ?_, Int.lt_floor_add_one _⟩
    intro he
    exact hr i (Int.fract_eq_iff.mpr
      ⟨(gridShift_mem r).1, (gridShift_mem r).2, _, he.symm⟩)
  · rintro ⟨r, u⟩ ⟨s, v⟩ h z hu hv
    change r = s at h
    subst s
    refine Prod.ext ?_ ?_
    · rfl
    funext i
    have eu : ⌊z i / η - gridShift r⌋ = u i :=
      Int.floor_eq_iff.mpr ⟨(hu i).1.le, (hu i).2⟩
    have ev : ⌊z i / η - gridShift r⌋ = v i :=
      Int.floor_eq_iff.mpr ⟨(hv i).1.le, (hv i).2⟩
    exact eu.symm.trans ev
  · intro a z hz w hw i
    have h : |(z i - w i) / η| < 1 := by
      rw [sub_div, abs_lt]
      constructor <;> linarith only [(hz i).1, (hz i).2, (hw i).1, (hw i).2]
    rw [abs_div, abs_of_pos hη, div_lt_one hη] at h
    exact (Real.dist_eq _ _).trans_lt h

end Unification.ChannelBound

#print axioms Unification.ChannelBound.gridShift_mem
#print axioms Unification.ChannelBound.gridShift_injective
#print axioms Unification.ChannelBound.grid_avoid
#print axioms Unification.ChannelBound.small_grid
