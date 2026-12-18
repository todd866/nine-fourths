import Unification.HilbertHydrodynamics.FiniteHistory

/-!
# Uniform finite-precision prediction on the very same detector

A single delay can approximate every complex reading, simultaneously
over time and over the whole sphere of preparations of squared norm two.
This gives no small upper bound on the delay.
-/

noncomputable section
namespace HilbertSpine.Observation
open Filter Topology Bath Unification.Primes

theorem conserved {c : Nat.Primes → ℂ} (hc : HasSum (fun p => ‖c p‖ ^ 2) 2) (t : ℝ) :
    HasSum (fun p => ‖rotor t (modeEnergy p) * c p‖ ^ 2) 2 := by
  simpa only [norm_mul, rotor_norm, one_mul] using hc

/-- Integer form of the compactness argument in Bath.phase_recurrence.
The delay counts samples, with a fixed physical interval. -/
theorem integer_returns (r : Nat.Primes) :
    ∃ L : ℕ → ℕ, Tendsto L atTop atTop ∧
      ∀ p, Tendsto (fun n => node r p ^ L n) atTop (𝓝 1) := by
  let x : ℕ → (Nat.Primes → Circle) :=
    fun k p => Circle.exp (-(k * period r * modeEnergy p))
  obtain ⟨z, φ, hφ, lim⟩ := CompactSpace.tendsto_subseq x
  let L := fun n => φ (φ n + n) - φ n
  have hL : Tendsto L atTop atTop := by
    refine tendsto_atTop_mono (f := id) ?_ tendsto_id
    intro n
    exact Nat.le_sub_of_add_le (by rw [add_comm]; exact hφ.id_le (φ n + n))
  refine ⟨L, hL, ?_⟩
  intro p
  have arg : Tendsto (fun n => φ n + n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n (φ n)) tendsto_id
  have b : Tendsto (fun n => x (φ n) p) atTop (𝓝 (z p)) := tendsto_pi_nhds.mp lim p
  have a : Tendsto (fun n => x (φ (φ n + n)) p) atTop (𝓝 (z p)) := b.comp arg
  have q : Tendsto (fun n => x (φ (φ n + n)) p / x (φ n) p) atTop (𝓝 1) := by
    simpa using a.div' b
  have u : Tendsto (fun n => x (L n) p) atTop (𝓝 1) := by
    refine q.congr' (Eventually.of_forall fun n => ?_)
    have le : φ n ≤ φ (φ n + n) := (Nat.le_add_right _ _).trans (hφ.id_le _)
    dsimp only [x, L]
    rw [← Circle.exp_sub, Nat.cast_sub le]
    congr 1
    ring
  have hc : Continuous (fun y : Circle => (y : ℂ)) := continuous_subtype_val
  simp_rw [← sample]
  exact (hc.tendsto 1).comp u

def defect (r : Nat.Primes) (L : ℕ) (p : Nat.Primes) :=
  (weight p * ‖node r p ^ L - 1‖) ^ 2

theorem node_norm (r p : Nat.Primes) : ‖node r p‖ = 1 := rotor_norm _ _

theorem majorant (r : Nat.Primes) (L : ℕ) (p : Nat.Primes) :
    ‖defect r L p‖ ≤ 4 * weight p ^ 2 := by
  have ht := norm_sub_le (node r p ^ L) 1
  rw [norm_pow, node_norm, one_pow, norm_one] at ht
  unfold defect
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, mul_comm (weight p ^ 2)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith [norm_nonneg (node r p ^ L - 1)]

def term (r : Nat.Primes) (c : Nat.Primes → ℂ) (k : ℕ) (p : Nat.Primes) :=
  (weight p : ℂ) * c p * node r p ^ k

theorem readable (r : Nat.Primes) {c : Nat.Primes → ℂ}
    (hc : HasSum (fun p => ‖c p‖ ^ 2) 2) (k : ℕ) : Summable (term r c k) := by
  apply Summable.of_norm_bounded (square_summable.add hc.summable)
  intro p
  simp only [term, norm_mul, norm_pow, node_norm, one_pow, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (weight_pos _).le]
  nlinarith [sq_nonneg (weight p - ‖c p‖)]

theorem read_eq (r : Nat.Primes) (c : Nat.Primes → ℂ) (k : ℕ) :
    read r c k = ∑' p, term r c k p := by simp only [read, sample, term]

/-- The scaled elementary inequality 2ab ≤ a² + b² gives a bound
uniform in the preparation and the starting index. -/
theorem delay_bound (r : Nat.Primes) (L : ℕ) {ε : ℝ} (he : 0 < ε)
    (small : ∑' p, defect r L p < ε^2 / 2)
    {c : Nat.Primes → ℂ} (hc : HasSum (fun p => ‖c p‖ ^ 2) 2) (k : ℕ) :
    ‖read r c (k+L) - read r c k‖ < ε := by
  let f := fun p => term r c (k+L) p - term r c k p
  have hf : Summable (fun p => ‖f p‖) := ((readable r hc (k+L)).sub (readable r hc k)).norm
  have hd : Summable (defect r L) :=
    Summable.of_norm_bounded (square_summable.mul_left 4) (majorant r L)
  have point (p) : ε * ‖f p‖ ≤ defect r L p + (ε/2)^2 * ‖c p‖^2 := by
    have factor : f p = (weight p : ℂ) * c p * node r p ^ k * (node r p ^ L - 1) := by
      unfold f term
      ring
    rw [factor, norm_mul, norm_mul, norm_mul, norm_pow, node_norm, one_pow,
      Complex.norm_real, Real.norm_of_nonneg (weight_pos _).le, defect]
    nlinarith only [sq_nonneg (weight p * ‖node r p ^ L - 1‖ - ε/2 * ‖c p‖)]
  have h := (hf.mul_left ε).tsum_le_tsum point (hd.add (hc.summable.mul_left ((ε/2)^2)))
  rw [tsum_mul_left, hd.tsum_add (hc.summable.mul_left _), tsum_mul_left, hc.tsum_eq] at h
  rw [read_eq, read_eq, ← (readable r hc _).tsum_sub (readable r hc _)]
  refine (norm_tsum_le_tsum_norm hf).trans_lt ?_
  apply (mul_lt_mul_iff_right₀ he).mp
  nlinarith only [h, small]

/-- The delay may be chosen arbitrarily late, before seeing any data. -/
theorem uniform_delay (r : Nat.Primes) {ε : ℝ} (he : 0 < ε) (start : ℕ) :
    ∃ L ≥ start, ∀ c : Nat.Primes → ℂ, HasSum (fun p => ‖c p‖ ^ 2) 2 →
      ∀ k, ‖read r c (k+L) - read r c k‖ < ε := by
  obtain ⟨L, large, phases⟩ := integer_returns r
  have lim : Tendsto (fun n => ∑' p, defect r (L n) p) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence
      (f := fun n p => defect r (L n) p) (g := fun _ => (0:ℝ))
      (𝓕 := atTop) (square_summable.mul_left 4)
      (fun p => by simpa [defect] using
        ((((phases p).sub_const 1).norm.const_mul (weight p)).pow 2))
      (Eventually.of_forall fun n => majorant r (L n))
    simpa using h
  obtain ⟨n, hn, hε⟩ := ((large.eventually_ge_atTop start).and
    (lim.eventually_lt_const (show 0 < ε^2/2 by positivity))).exists
  exact ⟨L n, hn, fun _ hc => delay_bound r (L n) he hε hc⟩

/-- Once the two future amplitudes are separated by a specified margin,
two *past* intensity samples with a suitably long delay rank them correctly.
The time indices k and k+1 both precede k+L. -/
theorem finite_precision (r : Nat.Primes) {ε : ℝ} (he : 0 < ε) :
    ∃ L ≥ 2, ∀ c : Nat.Primes → ℂ, HasSum (fun p => ‖c p‖ ^ 2) 2 →
      ∀ k, 2 * ε < |‖read r c (k+L)‖ - ‖read r c (k+L+1)‖| →
        (‖read r c (k+1)‖ ^ 2 < ‖read r c k‖ ^ 2 ↔
          ‖read r c (k+L+1)‖ ^ 2 < ‖read r c (k+L)‖ ^ 2) := by
  obtain ⟨L, hL, good⟩ := uniform_delay r he 2
  refine ⟨L, hL, ?_⟩
  intro c hc k margin
  have first := abs_lt.mp ((abs_norm_sub_norm_le _ _).trans_lt (good c hc k))
  have second := abs_lt.mp ((abs_norm_sub_norm_le _ _).trans_lt (good c hc (k+1)))
  rw [show k+1+L = k+L+1 by omega] at second
  rw [sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  rcases lt_abs.mp margin with h | h
  · exact iff_of_true (by linarith) (by linarith)
  · exact iff_of_false (by linarith) (by linarith)

/-- Any two states agreeing on a long enough record must nearly agree
on both prospective amplitudes. This holds for *all* longer records.
The input data need only be intensities. -/
theorem ambiguity_vanishes (r : Nat.Primes) {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℕ, ∀ m ≥ L, ∀ x y : Nat.Primes → ℂ,
      HasSum (fun p => ‖x p‖ ^ 2) 2 → HasSum (fun p => ‖y p‖ ^ 2) 2 →
      (∀ k < m, ‖read r x k‖ ^ 2 = ‖read r y k‖ ^ 2) →
      ∀ i ≤ 1, |‖read r x (m+i)‖ - ‖read r y (m+i)‖| < ε := by
  obtain ⟨L, hL, good⟩ := uniform_delay r (half_pos he) 2
  refine ⟨L, ?_⟩
  intro m hm x y hx hy past i hi
  let k := m + i - L
  have hk : k < m := by unfold k; omega
  have eq : ‖read r x k‖ = ‖read r y k‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (past k hk)
  have a := (abs_norm_sub_norm_le _ _).trans_lt (good x hx k)
  have b := (abs_norm_sub_norm_le _ _).trans_lt (good y hy k)
  have ix : k + L = m+i := by unfold k; omega
  rw [ix, eq] at a
  rw [ix, abs_sub_comm] at b
  exact (abs_sub_le _ ‖read r y k‖ _).trans_lt ((add_lt_add a b).trans_eq (add_halves ε))

end HilbertSpine.Observation

#print axioms HilbertSpine.Observation.conserved
#print axioms HilbertSpine.Observation.integer_returns
#print axioms HilbertSpine.Observation.node_norm
#print axioms HilbertSpine.Observation.majorant
#print axioms HilbertSpine.Observation.readable
#print axioms HilbertSpine.Observation.read_eq
#print axioms HilbertSpine.Observation.delay_bound
#print axioms HilbertSpine.Observation.uniform_delay
#print axioms HilbertSpine.Observation.finite_precision
#print axioms HilbertSpine.Observation.ambiguity_vanishes
