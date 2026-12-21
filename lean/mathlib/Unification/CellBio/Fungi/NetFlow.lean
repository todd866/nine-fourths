import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counterflow and cargo in a hypha

Pooling counts loses the distinction between opposite crossings within
a time bin and reversals across bins. Independently bounded loads give
a separate test for the direction of net cargo transport.
-/

namespace CellBio.Fungi.NetFlow

private lemma self_eq_min_add_posPart (u v : ℝ) :
    u = min u v + max (u - v) 0 := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
    ring

private lemma min_add_left (c a b : ℝ) :
    min (c + a) (c + b) = c + min a b := by
  rcases le_total a b with h | h
  · have h' : c + a ≤ c + b := by linarith
    rw [min_eq_left h', min_eq_left h]
  · have h' : c + b ≤ c + a := by linarith
    rw [min_eq_right h', min_eq_right h]

/-- Decomposition of aggregate balanced flow into within-bin overlap
plus cross-bin counterflow across a finite set of bins `s`. -/
theorem pooled_overlap
    {ι : Type*} (s : Finset ι) (U V : ι → ℝ) :
    min (∑ i ∈ s, U i) (∑ i ∈ s, V i) =
      (∑ i ∈ s, min (U i) (V i)) +
        min (∑ i ∈ s, max (U i - V i) 0) (∑ i ∈ s, max (V i - U i) 0) := by
  have hsumU :
      ∑ i ∈ s, U i = (∑ i ∈ s, min (U i) (V i)) + ∑ i ∈ s, max (U i - V i) 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => self_eq_min_add_posPart (U i) (V i)
  have hsumV :
      ∑ i ∈ s, V i = (∑ i ∈ s, min (U i) (V i)) + ∑ i ∈ s, max (V i - U i) 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [min_comm]
      exact self_eq_min_add_posPart (V i) (U i)
  rw [hsumU, hsumV, min_add_left]

/-- Directional counts u,v and independently bounded mean loads a,b. -/
theorem cargo_bounds {u v l h a b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : l ≤ a ∧ a ≤ h) (hb : l ≤ b ∧ b ≤ h) :
    l * u - h * v ≤ a * u - b * v ∧ a * u - b * v ≤ h * u - l * v :=
  ⟨sub_le_sub (mul_le_mul_of_nonneg_right ha.1 hu) (mul_le_mul_of_nonneg_right hb.2 hv),
   sub_le_sub (mul_le_mul_of_nonneg_right ha.2 hu) (mul_le_mul_of_nonneg_right hb.1 hv)⟩

/-- The worst case is attained, including at the zero transport boundary. -/
theorem forward_iff {u v l h : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hlh : l ≤ h) :
    (∀ a b : ℝ, (l ≤ a ∧ a ≤ h) → (l ≤ b ∧ b ≤ h) → 0 < a * u - b * v) ↔
      h * v < l * u := by
  constructor
  · intro hall
    exact sub_pos.mp (hall l h ⟨le_rfl, hlh⟩ ⟨hlh, le_rfl⟩)
  · intro hpos a b ha hb
    exact lt_of_lt_of_le (sub_pos.mpr hpos) (cargo_bounds hu hv ha hb).1

#print axioms pooled_overlap
#print axioms cargo_bounds
#print axioms forward_iff

end CellBio.Fungi.NetFlow
