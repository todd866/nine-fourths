import Unification.AlignmentArrow

/-!
# Directional phase information and instantaneous coherence drift

The phase velocity at one time follows the equal-frequency Kuramoto
field. This local law does not assume that any yeast trace obeys it.
The drift formula uses one real projection of the second harmonic
relative to the first. This projection alone does not recover the phase.
-/

noncomputable section
namespace CellBio.Fungi.PhaseDrift
open Unification.AlignmentArrow
variable {N : ℕ}

/-- Real part of the second harmonic times the squared conjugate first
harmonic. Using the unnormalised Cartesian sums avoids choosing a mean
angle when the first harmonic vanishes. -/
def projection (θ : Fin N → ℝ) : ℝ :=
  let C := ∑ i, Real.cos (θ i)
  let S := ∑ i, Real.sin (θ i)
  (∑ i, ((C^2-S^2)*Real.cos (2*θ i) + 2*C*S*Real.sin (2*θ i))) / (N : ℝ)^3

theorem cartesian (hN : 1 ≤ N) (θ : Fin N → ℝ) :
    (∑ i, Real.cos (θ i))^2 + (∑ i, Real.sin (θ i))^2 =
      (N : ℝ)^2 * orderParamSq θ := by
  rw [← sum_cos_sub_eq_N_sq_mul_orderParamSq hN θ, sq, sq,
    Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.cos_sub]
  ring

theorem transverse (C S x : ℝ) :
    2*(S*Real.cos x - C*Real.sin x)^2 =
      C^2+S^2-((C^2-S^2)*Real.cos (2*x)+2*C*S*Real.sin (2*x)) := by
  rw [Real.cos_two_mul, Real.sin_two_mul]
  have h : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by
    linarith only [Real.sin_sq_add_cos_sq x]
  ring_nf
  rw [h]
  ring

/-- Instantaneous slope of squared coherence. No integration or
forecast accuracy is assumed. All cells have the same intrinsic rate. -/
theorem slope (hN : 1 ≤ N) (θ : ℝ → Fin N → ℝ) (K ω t : ℝ)
    (motion : ∀ i, HasDerivAt (fun u => θ u i)
      (kuramotoField K (fun _ => ω) (θ t) i) t) :
    HasDerivAt (fun u => orderParamSq (θ u))
      (K*(orderParamSq (θ t) - projection (θ t))) t := by
  let C := ∑ i, Real.cos (θ t i)
  let S := ∑ i, Real.sin (θ t i)
  let v := kuramotoField K (fun _ => ω) (θ t)
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc : HasDerivAt (fun u => ∑ i, Real.cos (θ u i))
      (∑ i, -Real.sin (θ t i) * v i) t :=
    HasDerivAt.fun_sum fun i _ => (motion i).cos
  have hs : HasDerivAt (fun u => ∑ i, Real.sin (θ u i))
      (∑ i, Real.cos (θ t i) * v i) t :=
    HasDerivAt.fun_sum fun i _ => (motion i).sin
  have hv (i : Fin N) : v i = ω + K/(N : ℝ)*(S*Real.cos (θ t i)-C*Real.sin (θ t i)) := by
    simp only [v, kuramotoField, Real.sin_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, C, S]
  have hf : (fun u => orderParamSq (θ u)) = fun u =>
      ((∑ i, Real.cos (θ u i))^2 + (∑ i, Real.sin (θ u i))^2) / (N : ℝ)^2 := by
    funext u
    rw [cartesian hN, mul_div_cancel_left₀ _ (pow_ne_zero 2 hn)]
  rw [hf]
  have deriv := ((hc.pow 2).add (hs.pow 2)).div_const ((N : ℝ)^2)
  have hsum :
      2*C*(∑ i, -Real.sin (θ t i)*v i) + 2*S*(∑ i, Real.cos (θ t i)*v i) =
      K/(N : ℝ)*((N : ℝ)*(C^2+S^2) - (∑ i, ((C^2-S^2)*Real.cos (2*θ t i) +
        2*C*S*Real.sin (2*θ t i)))) := by
    rw [Finset.mul_sum _ _ (2*C), Finset.mul_sum _ _ (2*S), ← Finset.sum_add_distrib]
    calc
      _ = ∑ i, (2*ω*(S*Real.cos (θ t i)-C*Real.sin (θ t i)) +
          K/(N : ℝ)*(C^2+S^2-((C^2-S^2)*Real.cos (2*θ t i)+2*C*S*Real.sin (2*θ t i)))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hv, ← transverse]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        change 2*ω*(S*C-C*S) + _ = _
        rw [mul_comm S C, sub_self, mul_zero, zero_add]
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at deriv
  rw [hsum, show C^2+S^2 = _ from cartesian hN (θ t)] at deriv
  convert deriv using 1
  unfold projection
  dsimp only [C,S]
  field_simp
  <;> ring

/-- The moment appearing in the slope is bounded by squared coherence. -/
theorem projection_le (hN : 1 ≤ N) (θ : Fin N → ℝ) :
    projection θ ≤ orderParamSq θ := by
  let C := ∑ i, Real.cos (θ i)
  let S := ∑ i, Real.sin (θ i)
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from hN)
  unfold projection
  apply (div_le_iff₀ (pow_pos hn 3)).mpr
  calc
    _ ≤ ∑ _i : Fin N, (C^2+S^2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h := transverse C S (θ i)
      have hp : 0 ≤ 2*(S*Real.cos (θ i) - C*Real.sin (θ i))^2 :=
        mul_nonneg (by norm_num) (sq_nonneg _)
      rw [h] at hp
      exact sub_nonneg.mp hp
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        show C^2+S^2 = _ from cartesian hN θ]
      ring

/-- A decline in exact squared coherence cannot occur on a fixed,
equal-frequency trajectory with nonnegative coupling. -/
theorem no_decline (hN : 1 ≤ N) (θ : ℝ → Fin N → ℝ) (K ω : ℝ) (hk : 0 ≤ K)
    (motion : ∀ t i, HasDerivAt (fun u => θ u i)
      (kuramotoField K (fun _ => ω) (θ t) i) t) :
    Monotone (fun u => orderParamSq (θ u)) :=
  monotone_of_hasDerivAt_nonneg (fun t => slope hN θ K ω t (motion t))
    (fun t => mul_nonneg hk (sub_nonneg.mpr (projection_le hN (θ t))))

#print axioms projection_le
#print axioms no_decline
#print axioms cartesian
#print axioms transverse
#print axioms slope
end CellBio.Fungi.PhaseDrift
