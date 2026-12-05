import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic

/-!
# Finite resolution of a continuous winding readout

For a real lift whose displacement in one circuit is `W`, the increments over
`p` equal steps sum to `W`. At some initial phase, one step advances the lift
by exactly the mean `W / p`. Consequently a uniform observation within a
strict `1 / p` turns of an integer at every phase forces `p` to divide an
integer winding. No differentiability or constant angular speed is required.
-/

namespace Unification.WindingResolution

open scoped BigOperators NNReal

/-- Some initial phase has step displacement equal to the mean. In fact this
uses only the displacement between the endpoints of the first circuit. -/
theorem exists_step_eq_mean_winding (H : ℝ → ℝ) (hcont : Continuous H)
    (W : ℝ) (hcycle : H 1 = H 0 + W) {p : ℕ} (hp : 0 < p) :
    ∃ t : ℝ, H (t + (p : ℝ)⁻¹) - H t = W / p := by
  let step (t : ℝ) := H (t + (p : ℝ)⁻¹) - H t
  have hstep : Continuous step :=
    (hcont.comp (continuous_id.add continuous_const)).sub hcont
  let point (j : ℕ) := (j : ℝ) * (p : ℝ)⁻¹
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have nextPoint (j : ℕ) : point (j + 1) = point j + (p : ℝ)⁻¹ := by
    simp [point, Nat.cast_add, add_mul]
  have hsum : ∑ j ∈ Finset.range p, step (point j) = W := by
    calc
      _ = ∑ j ∈ Finset.range p, (H (point (j + 1)) - H (point j)) := by
        simp only [nextPoint, step]
      _ = H (point p) - H (point 0) := Finset.sum_range_sub (H ∘ point) p
      _ = W := by simp [point, hp', hcycle]
  have havg : ∑ _j ∈ Finset.range p, W / (p : ℝ) = W := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have hne : (Finset.range p).Nonempty := ⟨0, Finset.mem_range.mpr hp⟩
  apply mem_range_of_exists_le_of_exists_ge hstep
  · by_contra! h
    have hlt := Finset.sum_lt_sum_of_nonempty hne (fun j _ ↦ h (point j))
    linarith only [hlt, hsum, havg]
  · by_contra! h
    have hlt := Finset.sum_lt_sum_of_nonempty hne (fun j _ ↦ h (point j))
    linarith only [hlt, hsum, havg]

/-- A uniform sub-`1/p` alias of an integer winding certifies exact divisibility. -/
theorem dvd_winding_of_uniform_alias (H : ℝ → ℝ) (hcont : Continuous H)
    (W : ℤ) (hlift : ∀ t, H (t + 1) = H t + W) {p : ℕ} (hp : 0 < p)
    (halias : ∀ t, ∃ k : ℤ, |H (t + (p : ℝ)⁻¹) - H t - k| < (p : ℝ)⁻¹) :
    (p : ℤ) ∣ W := by
  have hcycle : H 1 = H 0 + W := by simpa using hlift 0
  obtain ⟨t, ht⟩ := exists_step_eq_mean_winding H hcont W hcycle hp
  obtain ⟨k, hk⟩ := halias t
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [ht, ← one_div, div_sub' hp'.ne', abs_div,
    abs_of_pos hp', div_lt_div_iff_of_pos_right hp'] at hk
  have hint : |W - (p : ℤ) * k| < 1 := by
    exact_mod_cast hk
  rw [abs_lt] at hint
  exact ⟨k, by omega⟩

/-- A finite mesh in one period suffices when the measured residual and the
Lipschitz error between mesh points together stay below the divisibility threshold. -/
theorem dvd_winding_of_finite_mesh (H : ℝ → ℝ) {L : ℝ≥0} (hLip : LipschitzWith L H)
    (W : ℤ) (hlift : ∀ t, H (t + 1) = H t + W) {p : ℕ} (hp : 0 < p)
    (S : Finset ℝ) (radius error : ℝ)
    (hcover : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ s ∈ S, |t - s| ≤ radius)
    (hsample : ∀ s ∈ S, ∃ k : ℤ, |H (s + (p : ℝ)⁻¹) - H s - k| ≤ error)
    (hbudget : error + 2 * (L : ℝ) * radius < (p : ℝ)⁻¹) :
    (p : ℤ) ∣ W := by
  let step (t : ℝ) := H (t + (p : ℝ)⁻¹) - H t
  have period : Function.Periodic step 1 := by
    intro t
    dsimp [step]
    rw [add_right_comm t 1, hlift, hlift]
    ring
  apply dvd_winding_of_uniform_alias H hLip.continuous W hlift hp
  intro t
  obtain ⟨s, hs, hclose⟩ := hcover (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  obtain ⟨k, hk⟩ := hsample s hs
  have same : step (Int.fract t) = step t := by
    simpa only [Int.fract, mul_one] using period.sub_int_mul_eq (x := t) ⌊t⌋
  have bound (x y : ℝ) (hxy : |x - y| ≤ radius) :
      |H x - H y| ≤ L * radius := by
    have h := hLip.dist_le_mul x y
    rw [Real.dist_eq, Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left hxy L.coe_nonneg)
  have hfirst := bound (Int.fract t + (p : ℝ)⁻¹) (s + (p : ℝ)⁻¹) (by simpa using hclose)
  have hsecond := bound s (Int.fract t) (by rwa [abs_sub_comm])
  refine ⟨k, ?_⟩
  change |step t - k| < _
  rw [← same]
  calc
    _ = |(H (Int.fract t + (p : ℝ)⁻¹) - H (s + (p : ℝ)⁻¹)) +
          (H s - H (Int.fract t)) + (step s - k)| := by
            congr 1
            dsimp [step]
            ring
    _ ≤ (|H (Int.fract t + (p : ℝ)⁻¹) - H (s + (p : ℝ)⁻¹)| + |H s - H (Int.fract t)|) +
          |step s - k| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ < _ := by
      change |step s - k| ≤ error at hk
      linarith only [hfirst, hsecond, hk, hbudget]

/-- On the equispaced grid `0, 1/N, …, 1` the covering radius is `1/(2N)`.
The two endpoint samples represent the same phase in a closed winding readout. -/
theorem dvd_winding_of_regular_grid (H : ℝ → ℝ) {L : ℝ≥0} (hLip : LipschitzWith L H)
    (W : ℤ) (hlift : ∀ t, H (t + 1) = H t + W) {p N : ℕ} (hp : 0 < p) (hN : 0 < N)
    (error : ℝ) (hsample : ∀ j : ℤ, 0 ≤ j → j ≤ N → ∃ k : ℤ,
      |H ((j : ℝ) / N + (p : ℝ)⁻¹) - H ((j : ℝ) / N) - k| ≤ error)
    (hbudget : error + (L : ℝ) / N < (p : ℝ)⁻¹) : (p : ℤ) ∣ W := by
  classical
  let S := (Finset.Icc (0 : ℤ) N).image fun (j : ℤ) ↦ (j : ℝ) / N
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  apply dvd_winding_of_finite_mesh H hLip W hlift hp S (1 / 2 / N) error
  · intro t ht
    let j := round (t * N)
    have mono : Monotone (round : ℝ → ℤ) := by
      intro x y h
      simp only [round_eq]
      exact Int.floor_mono (add_le_add_left h _)
    have hj₀ : 0 ≤ j := by
      simpa [j] using mono (mul_nonneg ht.1 hN'.le)
    have hj₁ : j ≤ N := by
      simpa [j] using mono (mul_le_of_le_one_left hN'.le ht.2)
    refine ⟨(j : ℝ) / N, Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj₀, hj₁⟩, rfl⟩, ?_⟩
    rw [show t - (j : ℝ) / N = (t * N - j) / N by
      rw [sub_div, mul_div_cancel_right₀ _ hN'.ne']]
    rw [abs_div, abs_of_pos hN', div_le_div_iff_of_pos_right hN']
    exact abs_sub_round (t * N)
  · intro s hs
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
    exact hsample j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
  · convert hbudget using 1
    ring

/-- The identity winding meets the threshold with equality at every phase,
although no modulus greater than one divides its winding. -/
theorem unit_winding_endpoint {p : ℕ} (hp : 2 ≤ p) :
    (∀ t : ℝ, |(t + (p : ℝ)⁻¹) - t - (0 : ℤ)| = (p : ℝ)⁻¹) ∧ ¬ (p : ℤ) ∣ 1 := by
  constructor
  · intro t
    simp
  · intro hdvd
    have hd : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using hdvd)
    have := Nat.le_of_dvd Nat.one_pos hd
    omega

#print axioms exists_step_eq_mean_winding
#print axioms dvd_winding_of_uniform_alias
#print axioms dvd_winding_of_finite_mesh
#print axioms dvd_winding_of_regular_grid
#print axioms unit_winding_endpoint

end Unification.WindingResolution
