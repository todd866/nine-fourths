import Mathlib.Data.ENat.Lattice
import Unification.ForwardHorizon
import Unification.PrimePhaseCycles

/-!
# Prediction horizons in steps

For any frequency sequence, positive tolerance and finite step count, some nonzero
signed combination on a finite prefix stays within tolerance modulo whole turns throughout.

For frequencies in `[0, F]` with `F > 0`, the unwrapped phase bound lasts for
`⌊ε (2^d - 1) / (2π d F)⌋` steps. The real bound grows by a factor of at least `4/3`
per added mode from dimension one. A logarithmic cutoff guarantees more than a given
number of steps. For arbitrary frequencies in turns per step, removing whole turns
allows the same estimate with `F = 1` on the circle. The supremum of the attainable
counts over finite subfamilies is infinite. There are `3^d - 1` nonzero coefficient
vectors with entries in `{-1, 0, 1}`. The argument gives no selection algorithm.

THESIS: A substrate with unboundedly many independent modes carries combinations that
stay coherent for any finite number of steps, so no finite horizon is intrinsic to it.
A finite horizon belongs to a reader restricted to finitely many modes. This reading
is not proved here.
-/

namespace Unification.HorizonLimit

open Filter ForwardHorizon

/-- The number of complete steps in the guaranteed horizon. -/
noncomputable def steps (d : ℕ) (F ε : ℝ) : ℕ := ⌊horizon d F ε⌋₊

/-- A sufficient dimension. The extra unit in the numerator covers rounding down. -/
noncomputable def cutoff (B F ε : ℝ) : ℕ :=
  ⌈Real.log ((max B 0 + 1) / singleHorizon F ε) / Real.log (4 / 3)⌉₊ + 1

/-- The real horizon exceeds any real bound from the explicit cutoff onwards,
with at least one full unit of slack. -/
theorem horizon_ge_bound_add_one {F ε : ℝ} (hF : 0 < F) (hε : 0 < ε)
    (B : ℝ) {d : ℕ} (hd : cutoff B F ε ≤ d) : B + 1 ≤ horizon d F ε := by
  unfold cutoff at hd
  have hs : 0 < singleHorizon F ε := by unfold singleHorizon; positivity
  have hratio : 0 < (max B 0 + 1) / singleHorizon F ε :=
    div_pos (by linarith [le_max_right B (0 : ℝ)]) hs
  have hlog : Real.log ((max B 0 + 1) / singleHorizon F ε) / Real.log (4 / 3) ≤
      ((d - 1 : ℕ) : ℝ) := Nat.ceil_le.mp (by omega)
  calc
    B + 1 ≤ max B 0 + 1 := by gcongr; exact le_max_left _ _
    _ ≤ (4 / 3 : ℝ) ^ (d - 1) * singleHorizon F ε := by
      rw [← div_le_iff₀ hs, ← Real.log_le_log_iff hratio (by positivity), Real.log_pow]
      exact (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 4 / 3))).mp hlog
    _ ≤ horizon d F ε := horizon_ge_singleHorizon_exp (by omega) hF hε

/-- Every dimension from the cutoff onwards guarantees strictly more than `B` steps. -/
theorem steps_gt {F ε : ℝ} (hF : 0 < F) (hε : 0 < ε)
    (B : ℕ) {d : ℕ} (hd : cutoff B F ε ≤ d) : B < steps d F ε := by
  apply Nat.le_floor
  simpa using horizon_ge_bound_add_one hF hε B hd

/-- At fixed positive frequency bound and tolerance the whole-step count tends to infinity. -/
theorem steps_tendsto {F ε : ℝ} (hF : 0 < F) (hε : 0 < ε) :
    Tendsto (fun d => steps d F ε) atTop atTop :=
  tendsto_nat_floor_atTop.comp (horizon_tendsto_atTop hF hε)

/-- The same count with unit frequency bound diverges along the rational dimensions
of the prime frequency cutoffs. -/
theorem prime_dimension_steps_tendsto {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun C => steps (Module.finrank ℚ (PrimePhaseCycles.cutoffFrequencySpace C)) 1 ε)
      atTop atTop :=
  (steps_tendsto zero_lt_one hε).comp PrimePhaseCycles.cutoff_finrank_tendsto

/-- All signed coefficient vectors except the zero vector. Opposite signs count separately. -/
def candidates (d : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d => ({-1, 0, 1} : Finset ℤ)).erase 0

/-- Membership means exactly a nonzero vector with three allowed coefficient values. -/
theorem mem_candidates {d : ℕ} {k : Fin d → ℤ} :
    k ∈ candidates d ↔ k ≠ 0 ∧ ∀ i, k i = -1 ∨ k i = 0 ∨ k i = 1 := by
  simp [candidates, Fintype.mem_piFinset]

/-- There are exactly `3^d - 1` candidate vectors. -/
theorem card_candidates (d : ℕ) : (candidates d).card = 3 ^ d - 1 := by
  unfold candidates
  rw [Finset.card_erase_of_mem (by simp [Fintype.mem_piFinset]), Fintype.card_piFinset]
  simp [show ({-1, 0, 1} : Finset ℤ).card = 3 by decide]

/-- One update adds the frequency in turns, converted to radians, to each phase. -/
noncomputable def update {d : ℕ} (f θ : Fin d → ℝ) (i : Fin d) : ℝ :=
  θ i + 2 * Real.pi * f i

/-- Signed collective displacement after `n` iterations from the phase vector `θ`. -/
noncomputable def phaseChange {d : ℕ} (k : Fin d → ℤ) (f θ : Fin d → ℝ) (n : ℕ) : ℝ :=
  ∑ i, (k i : ℝ) * ((update f)^[n] θ i - θ i)

/-- Initial phases cancel from the displacement of the iterated update. -/
theorem phaseChange_eq {d : ℕ} (k : Fin d → ℤ) (f θ : Fin d → ℝ) (n : ℕ) :
    phaseChange k f θ n = ∑ i, (k i : ℝ) * (2 * Real.pi * n * f i) := by
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', update, Nat.cast_succ]
    linear_combination ih

/-- For bounded frequencies one candidate works from every initial phase vector
throughout the guaranteed count, even for unwrapped phases. -/
theorem exists_slow_steps {d : ℕ} (hd : 0 < d) {F ε : ℝ} (hF : 0 < F) (hε : 0 < ε)
    (f : Fin d → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ F) :
    ∃ k ∈ candidates d, ∀ θ, ∀ n ≤ steps d F ε, |phaseChange k f θ n| ≤ ε := by
  obtain ⟨k, hk, hc, hmove⟩ := exists_slow_collective_horizon hd hF hε f 0 hf
  refine ⟨k, mem_candidates.mpr ⟨hk, hc⟩, fun θ n hn => ?_⟩
  have hn' : (n : ℝ) ≤ horizon d F ε :=
    (Nat.cast_le.mpr hn).trans (Nat.floor_le (horizon_pos hd hF hε).le)
  rw [phaseChange_eq]
  simpa [collectivePhase, SlowCombinations.freePhase] using hmove n (by positivity) hn'

/-- One candidate stays within `ε` radians of its starting phase modulo whole turns
at every step through `N`, from every initial phase vector. -/
def Coherent {d : ℕ} (f : Fin d → ℝ) (ε : ℝ) (N : ℕ) : Prop :=
  ∃ k ∈ candidates d, ∀ θ, ∀ n ≤ N, ∃ z : ℤ, |phaseChange k f θ n - 2 * Real.pi * z| ≤ ε

/-- Arbitrary real frequencies give the unit-bound count on the circle.
At step `n` the discarded whole turns contribute an integer to the signed sum. -/
theorem coherent_steps {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (f : Fin d → ℝ) :
    Coherent f ε (steps d 1 ε) := by
  obtain ⟨k, hk, hmove⟩ := exists_slow_steps hd zero_lt_one hε (Int.fract ∘ f)
    (fun i => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  refine ⟨k, hk, fun θ n hn => ⟨∑ i, k i * n * ⌊f i⌋, ?_⟩⟩
  have hdiff : phaseChange k f θ n - 2 * Real.pi * (↑(∑ i, k i * n * ⌊f i⌋) : ℝ) =
      phaseChange k (Int.fract ∘ f) θ n := by
    rw [phaseChange_eq, phaseChange_eq, Int.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Function.comp_apply, Int.fract, Int.cast_mul, Int.cast_natCast]
    ring
  rw [hdiff]
  exact hmove θ n hn

/-- The first `cutoff B 1 ε` indices of any sequence already suffice to exceed `B` steps. -/
theorem prefix_exceeds (ω : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) (B : ℕ) :
    let d := cutoff B 1 ε
    B < steps d 1 ε ∧ Coherent (fun i : Fin d => ω i) ε (steps d 1 ε) :=
  ⟨steps_gt zero_lt_one hε B le_rfl, coherent_steps (Nat.succ_pos _) hε _⟩

/-- The supremum of coherent step counts over all finite selections of distinct indices. -/
noncomputable def familyHorizon (ω : ℕ → ℝ) (ε : ℝ) : ℕ∞ :=
  ⨆ (d : ℕ) (ι : Fin d ↪ ℕ) (N : ℕ) (_ : Coherent (ω ∘ ι) ε N), (N : ℕ∞)

/-- No finite bound covers the coherent step counts of all finite subfamilies. -/
theorem familyHorizon_eq_top (ω : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    familyHorizon ω ε = ⊤ := by
  apply ENat.eq_top_iff_forall_ge.mpr
  intro B
  obtain ⟨hB, hc⟩ := prefix_exceeds ω hε B
  exact le_iSup_of_le (cutoff B 1 ε) (le_iSup_of_le Fin.valEmbedding
    (le_iSup_of_le _ (le_iSup_of_le hc (ENat.natCast_le_natCast.mpr hB.le))))

/-- The exponential lower bound, explicit cutoff and divergent whole-step count
hold together with the finite candidate count and the phase guarantees. Every
sequence has prefixes exceeding each finite target modulo whole turns. -/
theorem horizon_limit {F ε : ℝ} (hF : 0 < F) (hε : 0 < ε) (ω : ℕ → ℝ) :
    Tendsto (fun d => horizon d F ε) atTop atTop ∧
    (∀ d ≥ 1, (4 / 3 : ℝ) ^ (d - 1) * singleHorizon F ε ≤ horizon d F ε) ∧
    (∀ B : ℝ, ∀ d ≥ cutoff B F ε, B < horizon d F ε) ∧
    Tendsto (fun d => steps d F ε) atTop atTop ∧
    (∀ B : ℕ, ∀ d ≥ cutoff B F ε, B < steps d F ε) ∧
    (∀ d, (candidates d).card = 3 ^ d - 1) ∧
    (∀ d > 0, ∀ f : Fin d → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ F) →
      ∃ k ∈ candidates d, ∀ θ, ∀ n ≤ steps d F ε, |phaseChange k f θ n| ≤ ε) ∧
    (∀ d > 0, ∀ f : Fin d → ℝ, Coherent f ε (steps d 1 ε)) ∧
    (∀ B : ℕ, ∃ d, B < steps d 1 ε ∧ Coherent (fun i : Fin d => ω i) ε (steps d 1 ε)) ∧
    familyHorizon ω ε = ⊤ := by
  exact ⟨horizon_tendsto_atTop hF hε, fun _ hd => horizon_ge_singleHorizon_exp hd hF hε,
    fun B _ hd => lt_of_lt_of_le (lt_add_one B) (horizon_ge_bound_add_one hF hε B hd),
    steps_tendsto hF hε, fun B _ hd => steps_gt hF hε B hd, card_candidates,
    fun _ hd => exists_slow_steps hd hF hε, fun _ hd => coherent_steps hd hε,
    fun B => ⟨cutoff B 1 ε, prefix_exceeds ω hε B⟩, familyHorizon_eq_top ω hε⟩

end Unification.HorizonLimit
