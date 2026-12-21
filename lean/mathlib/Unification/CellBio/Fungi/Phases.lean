import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Unification.AlignmentArrow
import Unification.OrderParameter

/-!
# Phase harmonics, coherence drift and changing membership

What a single synchrony score misses, the instantaneous slope of squared coherence from
two oriented harmonics, a four-axis witness, and how much of a coherence drop changing
track membership can explain.

Was 4 modules (PhaseHarmonics, PhaseDrift, PhaseWitness, TrackTurnover); each keeps its namespace, so no theorem name changed.
-/

/-! ## Variation in pairwise alignment during the yeast cell cycle

Each frame of estimated cell phases defines a population of ordered
pairs, including the diagonal. Their alignment is the cosine of the phase
difference. The usual squared order parameter gives the mean. Doubling
the phases recovers a second moment without enumerating the pairs.
-/

namespace CellBio.Fungi.PhaseHarmonics
open Unification.AlignmentArrow
variable {N : ℕ}

/-- The mean squared cosine is half of one plus the doubled-phase
squared order parameter. The identity is written without division by N. -/
theorem second_moment (hN : 1 ≤ N) (θ : Fin N → ℝ) :
    (∑ i, ∑ j, Real.cos (θ j - θ i) ^ 2) =
      (N : ℝ)^2 * ((1 + orderParamSq (fun i => 2 * θ i)) / 2) := by
  have h := sum_cos_sub_eq_N_sq_mul_orderParamSq hN (fun i => 2 * θ i)
  have point (i j : Fin N) :
      Real.cos (2 * θ j - 2 * θ i) = 2 * Real.cos (θ j - θ i)^2 - 1 := by
    rw [← mul_sub, Real.cos_two_mul]
  simp only [point, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith only [h]

/-- The two harmonics together determine the variance of pair alignment. -/
theorem pair_variance (hN : 1 ≤ N) (θ : Fin N → ℝ) :
    (∑ i, ∑ j, (Real.cos (θ j - θ i) - orderParamSq θ)^2) =
      (N : ℝ)^2 * ((1 + orderParamSq (fun i => 2 * θ i)) / 2 - (orderParamSq θ)^2) := by
  have point (i j : Fin N) :
      (Real.cos (θ j - θ i) - orderParamSq θ)^2 =
        Real.cos (θ j - θ i)^2 - (2 * orderParamSq θ) * Real.cos (θ j - θ i) +
        (orderParamSq θ)^2 := by ring
  simp only [point, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [second_moment hN θ, sum_cos_sub_eq_N_sq_mul_orderParamSq hN θ]
  ring

/-- The variance must be nonnegative, restricting possible readings. -/
theorem harmonic_bound (hN : 1 ≤ N) (θ : Fin N → ℝ) :
    2 * (orderParamSq θ)^2 - 1 ≤ orderParamSq (fun i => 2 * θ i) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from hN)
  have h := pair_variance hN θ
  have hpos : 0 ≤ (1 + orderParamSq (fun i => 2 * θ i)) / 2 - (orderParamSq θ)^2 := by
    apply nonneg_of_mul_nonneg_right _ (pow_pos hn 2)
    rw [← h]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  linarith only [hpos]

#print axioms second_moment
#print axioms pair_variance
#print axioms harmonic_bound
end CellBio.Fungi.PhaseHarmonics

/-! ## Directional phase information and instantaneous coherence drift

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

/-! ## Equal harmonic magnitudes and different instantaneous slopes

Two eight-cell configurations place all phase estimates on the cardinal
axes. Their squared first and second harmonic magnitudes agree exactly.
Any two equal-rate Kuramoto trajectories passing through them at unit
coupling have different instantaneous derivatives of squared coherence.
-/

noncomputable section
namespace CellBio.Fungi.PhaseWitness
open Unification.AlignmentArrow CellBio.Fungi.PhaseDrift

/-- Four east, two west, one north and one south. -/
def first : Fin 8 → ℝ :=
  ![0, 0, 0, 0, Real.pi, Real.pi, Real.pi/2, -(Real.pi/2)]

/-- Two east, three north and three south. -/
def second : Fin 8 → ℝ :=
  ![0, 0, Real.pi/2, Real.pi/2, Real.pi/2, -(Real.pi/2), -(Real.pi/2), -(Real.pi/2)]

private theorem values (θ : Fin 8 → ℝ) (q : ℝ)
    (hc : ∑ i, Real.cos (θ i) = 2) (hs : ∑ i, Real.sin (θ i) = 0)
    (h₂ : ∑ i, Real.cos (2*θ i) = q) (hs₂ : ∑ i, Real.sin (2*θ i) = 0) :
    orderParamSq θ = 1/16 ∧ orderParamSq (fun i => 2*θ i) = q^2/64 ∧
    projection θ = q/128 := by
  have h := cartesian (by decide : 1 ≤ 8) θ
  have hd := cartesian (by decide : 1 ≤ 8) (fun i => 2*θ i)
  rw [hc, hs] at h
  rw [h₂, hs₂] at hd
  norm_num at h hd
  refine ⟨by linarith, by linarith, ?_⟩
  unfold projection
  simp only [hc, hs, mul_zero, zero_mul, add_zero, ← Finset.mul_sum, h₂]
  norm_num
  <;> ring

theorem first_values :
    orderParamSq first = 1/16 ∧ orderParamSq (fun i => 2*first i) = 4^2/64 ∧
    projection first = 4/128 := by
  apply values first 4
  all_goals norm_num [first, Fin.sum_univ_succ, Real.cos_two_mul, Real.sin_two_mul]

theorem second_values :
    orderParamSq second = 1/16 ∧ orderParamSq (fun i => 2*second i) = (-4)^2/64 ∧
    projection second = -4/128 := by
  apply values second (-4)
  all_goals norm_num [second, Fin.sum_univ_succ, Real.cos_two_mul, Real.sin_two_mul]

theorem same_magnitudes :
    orderParamSq first = orderParamSq second ∧
    orderParamSq (fun i => 2*first i) = orderParamSq (fun i => 2*second i) := by
  rw [first_values.1, second_values.1, first_values.2.1, second_values.2.1]
  norm_num

theorem distinct_slopes (a b : ℝ → Fin 8 → ℝ) (t ω : ℝ)
    (ha : a t = first) (hb : b t = second)
    (ma : ∀ i, HasDerivAt (fun u => a u i)
      (kuramotoField 1 (fun _ => ω) (a t) i) t)
    (mb : ∀ i, HasDerivAt (fun u => b u i)
      (kuramotoField 1 (fun _ => ω) (b t) i) t) :
    HasDerivAt (fun u => orderParamSq (a u)) (1/32) t ∧
    HasDerivAt (fun u => orderParamSq (b u)) (3/32) t := by
  have p := slope (by decide) a 1 ω t ma
  have q := slope (by decide) b 1 ω t mb
  rw [ha, first_values.1, first_values.2.2] at p
  rw [hb, second_values.1, second_values.2.2] at q
  constructor
  · convert p using 1 <;> norm_num
  · convert q using 1 <;> norm_num

#print axioms first_values
#print axioms second_values
#print axioms same_magnitudes
#print axioms distinct_slopes
end CellBio.Fungi.PhaseWitness

/-! ## Phase coherence when the tracked population changes

Use unnormalised sums of unit phasors. Their lengths equal cell count
times mean phase coherence. Leaving and entering tracks can each change
that length by at most one per track. A larger drop forces a decline
among the shared tracks even without matching their individual phases.
This interpretation requires a correct partition into shared and unique
tracks at each observation.
-/

namespace CellBio.Fungi.TrackTurnover

theorem count_times_coherence {N : ℕ} (hn : 0 < N) (θ : Fin N → ℝ) :
    (N : ℝ) * Unification.OrderParameter.orderParameter θ =
      ‖∑ i, Complex.exp (Complex.I * (θ i : ℂ))‖ := by
  unfold Unification.OrderParameter.orderParameter
  rw [norm_div, Complex.norm_natCast, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

variable {ι : Type*}

theorem unit_budget (s : Finset ι) (z : ι → ℂ) (hu : ∀ i ∈ s, ‖z i‖ = 1) :
    ‖∑ i ∈ s, z i‖ ≤ (s.card : ℝ) := by
  refine (norm_sum_le s z).trans_eq ?_
  rw [Finset.sum_congr rfl hu]
  simp

/-- C is the common cohort, L and E the lost and entering labels.
The two frames use C with L and C with E respectively. The inequality
also holds for lists of contributions represented with repeated labels
across these sets, since it only uses the additive decomposition. -/
theorem decline_bound (C L E : Finset ι) (z w : ι → ℂ)
    (hl : ∀ i ∈ L, ‖z i‖ = 1) (he : ∀ i ∈ E, ‖w i‖ = 1) :
    ‖(∑ i ∈ C, z i) + ∑ i ∈ L, z i‖ - ‖(∑ i ∈ C, w i) + ∑ i ∈ E, w i‖ -
      ((L.card : ℝ) + E.card) ≤ ‖∑ i ∈ C, z i‖ - ‖∑ i ∈ C, w i‖ := by
  have h := norm_add_le (∑ i ∈ C, z i) (∑ i ∈ L, z i)
  have g := norm_sub_le ((∑ i ∈ C, w i) + ∑ i ∈ E, w i) (∑ i ∈ E, w i)
  rw [add_sub_cancel_right] at g
  linarith only [h, g, unit_budget L z hl, unit_budget E w he]

/-- Whatever the change of membership, the excess drop is a lower
bound on total chordal displacement of the shared tracks. -/
theorem movement_bound (C L E : Finset ι) (z w : ι → ℂ)
    (hl : ∀ i ∈ L, ‖z i‖ = 1) (he : ∀ i ∈ E, ‖w i‖ = 1) :
    ‖(∑ i ∈ C, z i) + ∑ i ∈ L, z i‖ - ‖(∑ i ∈ C, w i) + ∑ i ∈ E, w i‖ -
      ((L.card : ℝ) + E.card) ≤ ∑ i ∈ C, ‖z i - w i‖ := by
  refine (decline_bound C L E z w hl he).trans ?_
  refine (norm_sub_norm_le _ _).trans ?_
  rw [← Finset.sum_sub_distrib]
  exact norm_sum_le _ _

#print axioms count_times_coherence
#print axioms unit_budget
#print axioms decline_bound
#print axioms movement_bound
end CellBio.Fungi.TrackTurnover
