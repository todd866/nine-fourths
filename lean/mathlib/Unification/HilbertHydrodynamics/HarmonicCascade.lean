import Unification.HilbertHydrodynamics.HarmonicMirror
import Unification.HilbertHydrodynamics.HarmonicReversal
import Unification.HilbertHydrodynamics.HarmonicSpectrum
import Unification.HilbertHydrodynamics.ChainTail

/-!
# A reversible cascade with a definite direction on one real sector

Energy coordinates are real amplitudes in the rotating frame. Within
the nonnegative sector, every finite prefix loses energy monotonically
to higher harmonics. The inverse exists on the whole signed ladder.
-/

noncomputable section
namespace HilbertSpine.Harmonic
open Filter Topology

def profile (x : Ladder) (j : ℕ) := (x j).1 ^ 2 + (x j).2 ^ 2 / 2
def population (p : Nat.Primes) (x : Ladder) :=
  ∑' j, (freq p (2*j))⁻¹ * profile x j

theorem profile_weight (p : Nat.Primes) (x : Ladder) (j : ℕ) :
    (freq p (2*j))⁻¹ * profile x j =
      (x j).1 ^ 2 / freq p (2*j) + (x j).2 ^ 2 / freq p (2*j+1) := by
  rw [profile, freq_step]
  ring

theorem profile_bounds (x : Ladder) (j : ℕ) : 0 ≤ profile x j ∧ profile x j ≤ cell x j := by
  unfold profile cell
  constructor
  · positivity
  · linarith only [sq_nonneg (x j).2]

theorem profile_sum {x : Ladder} {E : ℝ} (he : Energy x E) :
    Summable (profile x) ∧ ∑' j, profile x j ≤ E := by
  have h : HasSum (cell x) E := he
  have hs := Summable.of_nonneg_of_le (fun j => (profile_bounds x j).1)
    (fun j => (profile_bounds x j).2) h.summable
  exact ⟨hs, (hs.tsum_le_tsum (fun j => (profile_bounds x j).2) h.summable).trans_eq h.tsum_eq⟩

theorem population_finite (p : Nat.Primes) {x : Ladder} {E : ℝ} (he : Energy x E) :
    Summable (fun j => (freq p (2*j))⁻¹ * profile x j) := by
  have mono : Monotone (freq p) := by
    apply monotone_nat_of_le_succ
    intro j
    rw [freq_step]
    linarith [freq_pos p j]
  exact Summable.of_nonneg_of_le
    (fun j => mul_nonneg (inv_nonneg.mpr (freq_pos _ _).le) (profile_bounds _ _).1)
    (fun j => mul_le_mul_of_nonneg_right (inv_anti₀ (freq_pos p 0) (mono (Nat.zero_le (2*j))))
      (profile_bounds x j).1) ((profile_sum he).1.mul_left (freq p 0)⁻¹)

theorem population_limit (p : Nat.Primes) {x : Ladder} {E : ℝ} (he : Energy x E)
    (ha : Aligned x) : Tendsto (fun n => population p (run x n)) atTop (𝓝 0) := by
  have h (n : ℕ) := profile_sum (conserved he n).1
  have arg : Tendsto (fun j : ℕ => 2*j) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun j => by dsimp; omega) tendsto_id
  refine Chain.weighted_escape (f := fun n => profile (run x n))
    (w := fun j => (freq p (2*j))⁻¹) (M := E)
    (fun n j => (profile_bounds _ _).1) (fun n => (h n).1) (fun n => (h n).2) ?_
    (fun j => inv_nonneg.mpr (freq_pos _ _).le)
    (tendsto_inv_atTop_zero.comp ((freq_high p).comp arg))
  intro j
  exact squeeze_zero (fun n => (profile_bounds _ _).1)
    (fun n => (profile_bounds _ _).2) (cell_limit he ha j)

theorem cascade (p : Nat.Primes) {x : Ladder} {E : ℝ} (he : Energy x E) (ha : Aligned x) :
    (∀ n, Energy (run x n) E ∧ Energy (cycle.symm^[n] x) E) ∧
    (∀ j, Antitone (fun n => middle (run x n) j) ∧
      Antitone (fun n => before (run x n) (j+1)) ∧
      Tendsto (fun n => middle (run x n) j) atTop (𝓝 0) ∧
      Tendsto (fun n => before (run x n) (j+1)) atTop (𝓝 0)) ∧
    Tendsto (fun n => population p (run x n)) atTop (𝓝 0) :=
  ⟨conserved he, fun j => ⟨(low_visits he ha j).1, (high_visits he ha j).1,
    middle_limit he ha j, before_limit he ha (j+1)⟩, population_limit p he ha⟩

def seed (j : ℕ) : ℝ × ℝ := if j = 0 then (1,0) else (0,0)

theorem seed_ready : Energy seed 1 ∧ Aligned seed := by
  constructor
  · have h : cell seed = fun j => if j = 0 then (1:ℝ) else 0 := by
      funext j
      by_cases hj : j = 0 <;> simp [cell, seed, hj]
    rw [Energy, h]
    exact hasSum_ite_eq _ _
  · intro j
    by_cases hj : j = 0 <;> simp [seed, hj]

theorem seed_no_return :
    (∀ n, Energy (run seed n) 1) ∧
    ∀ ε : ℝ, 0 < ε → ∀ j, ∀ᶠ n in atTop, before (run seed n) (j+1) < ε :=
  ⟨fun n => (conserved seed_ready.1 n).1, fun _ h j =>
    (before_limit seed_ready.1 seed_ready.2 (j+1)).eventually_lt_const h⟩

theorem mirror_seed : mirror seed = seed := by
  have h : reflect seed = seed := by
    funext j
    by_cases hj : j = 0 <;> simp [reflect, seed, hj]
  rw [mirror, h]
  have u (j : ℕ) : (seed j).2 = 0 := by by_cases hj : j = 0 <;> simp [seed, hj]
  have v (j : ℕ) : (seed (j+1)).1 = 0 := by simp [seed]
  funext j
  apply Prod.ext
  · cases j with
    | zero => rfl
    | succ j => simp [(across_pair seed j).2, u, v, upper]
  · simp [(across_pair seed j).1, u, v, lower]

/-- The same seed and the same clock origin. A cut through a cell gives
identical readings going into the past and the future. A cut between
cells introduces exactly one tick of offset. -/
theorem past_seed (n j : ℕ) :
    middle (cycle.symm^[n] seed) j = middle (run seed n) j ∧
    before (cycle.symm^[n+1] seed) j = before (run seed n) j := by
  simpa only [mirror_seed] using mirror_cuts seed n j

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.profile_weight
#print axioms HilbertSpine.Harmonic.profile_bounds
#print axioms HilbertSpine.Harmonic.profile_sum
#print axioms HilbertSpine.Harmonic.population_finite
#print axioms HilbertSpine.Harmonic.population_limit
#print axioms HilbertSpine.Harmonic.cascade
#print axioms HilbertSpine.Harmonic.seed_ready
#print axioms HilbertSpine.Harmonic.seed_no_return
#print axioms HilbertSpine.Harmonic.mirror_seed
#print axioms HilbertSpine.Harmonic.past_seed
