import Unification.CellBio.Fungi.PairOutput

/-!
# What a yield curve can rule out

A comparison of a balanced mixture with the two pure populations
constrains the sum of the two rare-type advantages in the paired-founder
model. Redistributing a mixed pair's output leaves the entire yield curve
unchanged. The curve alone cannot determine both advantages.
-/

namespace CellBio.Fungi.PairOutput
variable (a b c d : ℝ)

/-- The height above the chord is exactly the sum of invasion margins
times the frequency product. -/
theorem chord_gap (x : ℝ) :
    total a b c d x - ((1-x)*total a b c d 0 + x*total a b c d 1) =
      x*(1-x)*((c-a)+(b-d)) := by
  unfold total
  ring

theorem midpoint_excess_iff :
    (total a b c d 0 + total a b c d 1)/2 < total a b c d (1/2) ↔
      0 < (c-a)+(b-d) := by
  constructor <;> intro h <;> linarith only [chord_gap a b c d (1/2), h]

/-- A linear yield model cannot supply the two strict inequalities used
by the coexistence theorem. A single midpoint equality suffices. -/
theorem linear_excludes_mutual_invasion
    (h : total a b c d (1/2) = (total a b c d 0 + total a b c d 1)/2) :
    ¬ (a < c ∧ d < b) := by
  rintro ⟨hc, hb⟩
  exact h.not_gt ((midpoint_excess_iff a b c d).mpr (add_pos (sub_pos.mpr hc) (sub_pos.mpr hb)))

theorem allocation_invisible (u x : ℝ) :
    total a (b+u) (c-u) d x = total a b c d x := by
  unfold total
  ring

/-- The two allocations give the same declining yield curve and move
initial odds of one third in opposite directions. -/
theorem same_curve_distinct_drift :
    StrictAntiOn (total 4 2 5 1) (Set.Icc 0 1) ∧
    (∀ x, total 4 2 5 1 x = total 4 4 3 1 x) ∧
    update 4 2 5 1 (1/3) > 1/3 ∧ update 4 4 3 1 (1/3) < 1/3 := by
  refine ⟨falling_total 4 2 5 1 (by norm_num) (by norm_num), ?_, ?_, ?_⟩
  · intro x
    unfold total
    ring
  · norm_num [update]
  · norm_num [update]

/-- Interior mixtures cannot lie on opposite sides of the endpoint chord
for a single fixed allocation. The hypotheses can use any two frequencies. -/
theorem no_opposite_gaps {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (below : total a b c d x < (1-x)*total a b c d 0 + x*total a b c d 1)
    (above : (1-y)*total a b c d 0 + y*total a b c d 1 < total a b c d y) :
    False := by
  have hn := sub_neg.mpr below
  have hp := sub_pos.mpr above
  rw [chord_gap] at hn hp
  rcases le_total 0 ((c-a)+(b-d)) with h | h
  · exact hn.not_ge (mul_nonneg (mul_pos hx.1 (sub_pos.mpr hx.2)).le h)
  · exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos (mul_pos hy.1 (sub_pos.mpr hy.2)).le h)

#print axioms no_opposite_gaps
#print axioms chord_gap
#print axioms midpoint_excess_iff
#print axioms linear_excludes_mutual_invasion
#print axioms allocation_invisible
#print axioms same_curve_distinct_drift
end CellBio.Fungi.PairOutput
