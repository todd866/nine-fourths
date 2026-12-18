import Unification.PrimePulseFrame
import Unification.PrimeExchange

/-!
# A simultaneous pulse with summable action

The smaller prepared action sets the scale on each edge. Even a full
quarter-circle mismatch moves at most half of that action. In particular
a pulse never takes a positive port through the origin. The factor
multiplying the quadratic momentum term need not be uniformly bounded.
-/

noncomputable section
namespace Unification.PrimeTransport.Exchange

open PrimeOrbitStates ChannelBound Real

def stiffness (σ : ℝ) (n m : ℕ) : ℝ := min (weight σ n) (weight σ m) / π

theorem stiffness_comm (σ : ℝ) (n m : ℕ) : stiffness σ n m = stiffness σ m n := by
  rw [stiffness, stiffness, min_comm]

theorem stiffness_nonneg (σ : ℝ) (n m : ℕ) : 0 ≤ stiffness σ n m :=
  div_nonneg (le_min (weight_nonneg σ n) (weight_nonneg σ m)) pi_pos.le

variable {d : ℕ} [NeZero d] (σ : ℝ)

theorem stiffness_pos (j k : ℤ) (i : Fin d) :
    0 < stiffness σ (slots d (j,i)).val (slots d (k,i)).val :=
  div_pos (lt_min (weight_slot_pos σ j i) (weight_slot_pos σ k i)) pi_pos

theorem lift_sub_le (x : CubeRecord d) (n m : ℕ) :
    |liftPhase x n - liftPhase x m| ≤ π/2 := by
  obtain ⟨hn,hn'⟩ := lift_range x n
  obtain ⟨hm,hm'⟩ := lift_range x m
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem excursion (x : CubeRecord d) (n m : ℕ) (t : ℝ) :
    |impulse (stiffness σ n m) (liftPhase x n) (liftPhase x m) t| ≤ weight σ n / 2 := by
  have hc := stiffness_nonneg σ n m
  rw [impulse, abs_mul, abs_mul, abs_neg, abs_of_nonneg hc]
  calc
    _ ≤ stiffness σ n m * (π/2) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (lift_sub_le x n m) hc)
        (abs_sin_le_one t) (abs_nonneg _) (by positivity)
    _ = min (weight σ n) (weight σ m) / 2 := by
      unfold stiffness
      have hp := pi_pos
      field_simp
    _ ≤ _ := by gcongr; exact min_le_left _ _

variable (f : ℤ → ℤ) (x : CubeRecord d) (t : ℝ)

def mass (n : ℕ) : ℝ :=
  action (weight σ n) (stiffness σ n (partner d f n)) (liftPhase x n)
    (liftPhase x (partner d f n)) t

theorem mass_bounds (n : ℕ) :
    weight σ n / 2 ≤ mass σ f x t n ∧ mass σ f x t n ≤ 2 * weight σ n := by
  obtain ⟨hl,hu⟩ := abs_le.mp (excursion σ x n (partner d f n) t)
  unfold mass action
  constructor <;> linarith [weight_nonneg σ n]

theorem mass_nonneg (n : ℕ) : 0 ≤ mass σ f x t n :=
  (div_nonneg (weight_nonneg σ n) (by norm_num : (0 : ℝ) ≤ 2)).trans (mass_bounds σ f x t n).1

theorem mass_summable (h : 1 < σ) : Summable (mass σ f x t) :=
  Summable.of_nonneg_of_le (mass_nonneg σ f x t) (fun n => (mass_bounds σ f x t n).2)
    (((weight_summable_iff σ).mpr h).mul_left 2)

theorem mass_pair (hf : Function.Involutive f) (n : ℕ) :
    mass σ f x t n + mass σ f x t (partner d f n) = weight σ n + weight σ (partner d f n) := by
  unfold mass
  rw [partner_involutive d hf n, stiffness_comm σ (partner d f n) n, action_sum]

theorem total_mass (h : 1 < σ) (hf : Function.Involutive f) :
    ∑' n, mass σ f x t n = ∑' n, weight σ n := by
  let e : Equiv.Perm ℕ := ⟨partner d f, partner d f, partner_involutive d hf,
    partner_involutive d hf⟩
  have hm := mass_summable σ f x t h
  have hw := (weight_summable_iff σ).mpr h
  have he : ∑' n, (mass σ f x t n + mass σ f x t (e n)) =
      ∑' n, (weight σ n + weight σ (e n)) := tsum_congr (mass_pair σ f x t hf)
  have hm' : Summable (fun n => mass σ f x t (e n)) := hm.comp_injective e.injective
  have hw' : Summable (fun n => weight σ (e n)) := hw.comp_injective e.injective
  rw [hm.tsum_add hm', hw.tsum_add hw', e.tsum_eq, e.tsum_eq] at he
  linarith

end Unification.PrimeTransport.Exchange

#print axioms Unification.PrimeTransport.Exchange.stiffness_comm
#print axioms Unification.PrimeTransport.Exchange.stiffness_nonneg
#print axioms Unification.PrimeTransport.Exchange.stiffness_pos
#print axioms Unification.PrimeTransport.Exchange.lift_sub_le
#print axioms Unification.PrimeTransport.Exchange.excursion
#print axioms Unification.PrimeTransport.Exchange.mass_bounds
#print axioms Unification.PrimeTransport.Exchange.mass_nonneg
#print axioms Unification.PrimeTransport.Exchange.mass_summable
#print axioms Unification.PrimeTransport.Exchange.mass_pair
#print axioms Unification.PrimeTransport.Exchange.total_mass
