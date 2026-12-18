import Vendor.Harfe.CubicalSperner
import Unification.CubeRate
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# The finite cube covering inequality

Choose one member of a small open cover around each vertex of a fine grid.
Give each member the index of the first upper face it touches, or the
dimension when it touches none. Opposite faces cannot meet one member.
Kuhn's cubical Sperner lemma supplies a small simplex with distinct labels.
A common Lebesgue number makes every chosen member contain its first vertex.
-/

noncomputable section
namespace Unification.ChannelBound

open MeanDimension Vendor.Harfe
open scoped ENNReal

abbrev BoxPoint (I : Type) := I → Set.Icc (0 : ℝ) 1

variable {I : Type} {n p : ℕ}

/-- The first upper face met by the set, using n as a sentinel. -/
theorem face_labelling (e : I ≃ Fin n) (U : Finset (Set (BoxPoint I)))
    (small : ∀ s ∈ U, ∀ x ∈ s, ∀ y ∈ s, ∀ i, |(x i : ℝ) - (y i : ℝ)| < 1) :
    ∃ L : Set (BoxPoint I) → ℕ, ∀ s ∈ U, ∀ x ∈ s, L s ≤ n ∧
      ∀ k : Fin n, (((x (e.symm k) : ℝ) = 0) → L s ≠ k.val) ∧
        (((x (e.symm k) : ℝ) = 1) → L s ≤ k.val) := by
  classical
  let P (s : Set (BoxPoint I)) (a : ℕ) :=
    a = n ∨ ∃ k : Fin n, a = k.val ∧ ∃ y ∈ s, (y (e.symm k) : ℝ) = 1
  have hex (s) : ∃ a, P s a := ⟨n, Or.inl rfl⟩
  refine ⟨fun s => Nat.find (hex s), fun s hs x hx =>
    ⟨Nat.find_min' (hex s) (Or.inl rfl), fun k => ⟨?_, ?_⟩⟩⟩
  · intro h0 he
    have hmem := Nat.find_spec (hex s)
    change Nat.find (hex s) = k.val at he
    rw [he] at hmem
    rcases hmem with h | ⟨l,hl,y,hy,hy1⟩
    · exact k.isLt.ne h
    · obtain rfl : k = l := Fin.ext hl
      have h := small s hs x hx y hy (e.symm k)
      simp [h0, hy1] at h
  · intro h1
    exact Nat.find_min' (hex s) (Or.inr ⟨k,rfl,x,hx,h1⟩)

def gridPoint (e : I ≃ Fin n) (hp : 0 < p) (v : Fin n → Fin (p+1)) :
    BoxPoint I := fun i =>
  ⟨(v (e i)).val / (p : ℝ), div_nonneg (by positivity) (by positivity),
    (div_le_one (by positivity : 0 < (p : ℝ))).mpr
      (Nat.cast_le.mpr (Nat.le_of_lt_succ (v (e i)).isLt))⟩

theorem gridPoint_close [Fintype I] (e : I ≃ Fin n) (hp : 0 < p)
    (v w : Fin n → Fin (p+1))
    (hv : ∀ k, (v k).val ≤ (w k).val + 1) (hw : ∀ k, (w k).val ≤ (v k).val + 1) :
    dist (gridPoint e hp v) (gridPoint e hp w) ≤ 1 / (p : ℝ) := by
  refine (dist_pi_le_iff (by positivity)).mpr fun i => ?_
  rw [Subtype.dist_eq, Real.dist_eq]
  change |((v (e i)).val : ℝ) / p - ((w (e i)).val : ℝ) / p| ≤ 1 / (p : ℝ)
  rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < (p : ℝ)),
    div_le_div_iff_of_pos_right (by positivity : 0 < (p : ℝ)), abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add']
    exact_mod_cast hv (e i)
  · rw [sub_le_iff_le_add']
    exact_mod_cast hw (e i)

/-- A small cover of an n-cube has n+1 members through one point.
The conclusion also works for the zero-dimensional cube. -/
theorem cube_cover_lower : CubeCoverLower := by
  classical
  intro I inst U ho small
  let n := Fintype.card I
  let e : I ≃ Fin n := Fintype.equivFin I
  obtain ⟨L, hL⟩ := face_labelling e U small
  have hc : Set.univ ⊆ ⋃₀ (U : Set (Set (BoxPoint I))) := by
    intro x _
    obtain ⟨s,hs,hx⟩ := ho.exists_mem x
    exact Set.mem_sUnion.mpr ⟨s,hs,hx⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric_sUnion isCompact_univ ho.1 hc
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  let p := m+1
  have hp : 0 < p := Nat.succ_pos _
  have hmesh : 1 / (p : ℝ) < δ := by simpa [p] using hm
  let g := gridPoint e hp
  choose pick hu hb using fun v => hball (g v) (Set.mem_univ _)
  let C : SpernerCube := {
    n := n, p := p, RL := fun v => L (pick v)
    rl_proper := by
      intro v
      have h := hL (pick v) (hu v) (g v) (hb v (Metric.mem_ball_self hδ))
      refine ⟨h.1, fun k => ⟨fun h0 => (h.2 k).1 ?_,fun h1 => (h.2 k).2 ?_⟩⟩
      · simp [g, gridPoint, h0]
      · simp [g, gridPoint, h1, hp.ne'] }
  obtain ⟨J, hj⟩ := weaker_cubical_sperner C
  let x := g (J 0)
  let W := U.filter (fun s => x ∈ s)
  have hw (i : Fin (C.n+1)) : pick (J i) ∈ W := by
    refine Finset.mem_filter.mpr ⟨hu _, hb _ ?_⟩
    exact Metric.mem_ball.mpr (lt_of_le_of_lt (gridPoint_close e hp _ _
      (le_add_one_of_simplex C J hj.1 0 i) (le_add_one_of_simplex C J hj.1 i 0)) hmesh)
  let f : Fin (C.n+1) → ↥W := fun i => ⟨pick (J i),hw i⟩
  have inj : Function.Injective f := fun i j h =>
    rl_inj_of_complete _ J hj i j (congrArg L (congrArg Subtype.val h))
  have hcard : n+1 ≤ W.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective f inj
  have hx := (coverOrd_le_iff U (coverOrd U)).mp le_rfl x
  rw [pointMult_eq_filter_card] at hx
  exact Nat.le_of_succ_le_succ (hcard.trans hx)

theorem cube_mdim_eq (d : ℕ) :
    @mdim (CubeRecord d) (cubeMetric d) (cubeShift d) = (d : ℝ≥0∞) :=
  cube_mdim_eq_of_lower cube_cover_lower d

end Unification.ChannelBound

#print axioms Unification.ChannelBound.face_labelling
#print axioms Unification.ChannelBound.gridPoint_close
#print axioms Unification.ChannelBound.cube_cover_lower
#print axioms Unification.ChannelBound.cube_mdim_eq
