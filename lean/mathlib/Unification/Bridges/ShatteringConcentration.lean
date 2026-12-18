import Unification.Complexity.Shattering
import Unification.ProductMcDiarmid

/-!
# Product probability of separated clusters

For two sets separated by more than `gap` in the binary cube (`n > 0`),
the smaller mass under any product probability measure is at most `exp (-(gap + 1)² / (2n))`.

Distance to a nonempty set changes by at most one when a single coordinate changes.
A gap between clusters therefore puts one cluster in a one-sided tail at least half
the gap from the mean distance.
-/

namespace Unification.Bridges.ShatteringConcentration

open MeasureTheory Unification.Complexity.Shattering Unification.ProductMcDiarmid

private theorem hDist_update_le_one {n : ℕ} (x : Config n) (i : Fin n) (b : Bool) :
    hDist x (Function.update x i b) ≤ 1 := by
  unfold hDist
  have hsub : (Finset.univ.filter fun j => x j ≠ Function.update x i b j) ⊆ {i} := by
    intro j hj
    apply Finset.mem_singleton.mpr
    by_contra h
    exact (Finset.mem_filter.mp hj).2 (Function.update_of_ne h b x).symm
  simpa using Finset.card_le_card hsub

/-- For two sets separated by strictly more than `gap` coordinates in the binary cube of
positive dimension `n`, every product probability gives at least one of the sets mass
at most `exp (-(gap + 1)² / (2n))`. -/
theorem min_mass_le_of_separated {n gap : ℕ} (hn : 0 < n) (μ : Fin n → Measure Bool)
    [∀ i, IsProbabilityMeasure (μ i)] {A B : Set (Config n)} (hAB : Separated A B gap) :
    min ((Measure.pi μ).real A) ((Measure.pi μ).real B) ≤
      Real.exp (-((gap : ℝ) + 1) ^ 2 / (2 * (n : ℝ))) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact (min_le_left _ _).trans (by simp [Real.exp_nonneg])
  choose near hmem hmin using
    fun x : Config n => Set.exists_min_image A (fun a => hDist a x) A.toFinite hA
  let F (x : Config n) : ℝ := hDist (near x) x
  have htriangle (x y : Config n) : F x ≤ F y + (hDist y x : ℝ) := by
    dsimp only [F]
    exact_mod_cast (hmin x (near y) (hmem y)).trans (hDist_triangle (near y) y x)
  have hdiff : BoundedDifferences F (fun _ => 1) := by
    intro x i b
    let y := Function.update x i b
    have hxy : (hDist x y : ℝ) ≤ 1 := by exact_mod_cast hDist_update_le_one x i b
    have hyx := htriangle x y
    rw [hDist_comm y x] at hyx
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith [htriangle y x]⟩
  let s := ((gap : ℝ) + 1) / 2
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have tail (f : Config n → ℝ) (hf : BoundedDifferences f (fun _ => 1)) :
      (Measure.pi μ).real {x | s ≤ f x - ∫ z, f z ∂(Measure.pi μ)} ≤
        Real.exp (-((gap : ℝ) + 1) ^ 2 / (2 * (n : ℝ))) := by
    refine (mcdiarmid (μ := μ) (measurable_of_countable f) hf hs).trans_eq ?_
    congr 1
    simp [s]
    field_simp
  by_cases hm : (∫ z, F z ∂(Measure.pi μ)) ≤ s
  · refine (min_le_right _ _).trans ((measureReal_mono ?_).trans (tail F hdiff))
    intro x hx
    have hfar : (gap : ℝ) + 1 ≤ F x := by
      dsimp only [F]
      exact_mod_cast Nat.succ_le_of_lt (hAB (near x) (hmem x) x hx)
    change s ≤ F x - ∫ z, F z ∂(Measure.pi μ)
    dsimp only [s] at hm ⊢
    linarith
  · have hneg : BoundedDifferences (fun x => -F x) (fun _ => 1) := by
      intro x i b
      simpa only [neg_sub_neg, abs_sub_comm (F (Function.update x i b))] using hdiff x i b
    refine (min_le_left _ _).trans ((measureReal_mono ?_).trans (tail _ hneg))
    intro x hx
    have hzero : hDist (near x) x = 0 := Nat.eq_zero_of_le_zero (by
      simpa only [hDist_self] using hmin x x hx)
    change s ≤ -F x - ∫ z, -F z ∂(Measure.pi μ)
    simp only [F, hzero, Nat.cast_zero, neg_zero, integral_neg, sub_neg_eq_add, zero_add]
    exact le_of_not_ge hm

/-- In a shattered decomposition of a subset of the binary cube, the smaller mass of
any two distinct clusters is at most `exp (-(gap + 1)² / (2n))` under any product law
in positive dimension `n`. -/
theorem min_cluster_mass_le {n k diam gap : ℕ} (hn : 0 < n) (μ : Fin n → Measure Bool)
    [∀ i, IsProbabilityMeasure (μ i)] {S : Set (Config n)}
    (D : ShatteredDecomposition S k diam gap) {i j : Fin k} (hij : i ≠ j) :
    min ((Measure.pi μ).real (D.cluster i)) ((Measure.pi μ).real (D.cluster j)) ≤
      Real.exp (-((gap : ℝ) + 1) ^ 2 / (2 * (n : ℝ))) :=
  min_mass_le_of_separated hn μ (D.inter_gap i j hij)

end Unification.Bridges.ShatteringConcentration

#print axioms Unification.Bridges.ShatteringConcentration.min_mass_le_of_separated
#print axioms Unification.Bridges.ShatteringConcentration.min_cluster_mass_le
