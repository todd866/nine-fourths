import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Unification.DimensionEstimateLimit

/-!
# Target 4: The Measurability Horizon

Formal companion to Paper 123 (*Bit from It: Proofs, Ideas, and Machine-Checked
Mathematics*), Sections 3.1, 3.2, and 3.3, together with the physical resource
horizon (Lloyd 2002; Eckmann–Ruelle 1992).

## What is proved here

1. **Relative volume decay (`relVolume_tendsto_zero`, `relVolume_strictAnti`).**
   Paper Section 3.1: fixing a tolerance fraction `ε ∈ (0, 1)` across `d`
   independent respects leaves relative volume `ε^d`, which decays strictly to `0`
   as `d → ∞`.
2. **Exact covering-number lower bound (`covering_card_ge_inv_eps_pow`,
   `closedBall_covering_card_ge`).**
   Paper Section 3.2 (Kolmogorov 1959 `ε`-entropy): any finite cover of the
   `d`-dimensional unit hypercube `[0, 1]^d` by sets of `L^∞`-diameter at most
   `ε > 0` has cardinality at least `(1 / ε)^d` (and any cover by `L^∞`-balls of
   radius `r > 0` has cardinality at least `(1 / (2r))^d`).
3. **Resolvable dimension bound (`resolvable_dim_le`, `covering_diverges_with_dim`).**
   From `(1 / ε)^d ≤ N` with `0 < ε < 1`, the resolvable dimension obeys
   `d ≤ log N / log (1 / ε)` (`O(log N / log (1 / ε))`).
4. **Physical resource horizon as a named hypothesis (`LloydResourceBound`,
   `lloyd_covering_dim_decade`, `lloyd_covering_dim_bit`,
   `lloyd_eckmann_ruelle_bound`).**
   Taking Lloyd's (2002) cosmological operation cap `N ≤ 10^120` strictly as a
   named hypothesis (never a Lean postulate), the covering bound yields `d ≤ 120`
   at one decimal digit per axis (`ε = 1/10`) and `d ≤ 398` at one bit per axis
   (`ε = 1/2`), while `Unification.DimensionEstimateLimit.logLogSlope_le_decade`
   (Eckmann–Ruelle 1992) caps the correlation-sum log-log slope over a decade at `240`.
5. **Coordinate dependence of differential entropy (`differential_entropy_scaling_surjective`).**
   Paper Section 3.2: under `x ↦ c • x` on `ℝ^d` (`d ≥ 1`), the Jacobian shift
   `h₀ + d * log c` attains every real value (positive, zero, or negative).
-/

namespace Unification.BitFromIt.MeasurabilityHorizon

open Filter MeasureTheory Set
open scoped BigOperators Topology

/-! ### 1. Relative volume decay (Paper Section 3.1) -/

/-- Relative volume `ε^d` of an `ε`-tolerance box across `d` independent respects. -/
def relVolume (ε : ℝ) (d : ℕ) : ℝ := ε ^ d

/-- Paper Section 3.1: for any tolerance `0 ≤ ε < 1`, the relative volume `ε^d`
tends to `0` as the number of independent respects `d` grows without bound. -/
theorem relVolume_tendsto_zero {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) :
    Tendsto (fun d : ℕ => relVolume ε d) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1

/-- For `0 < ε < 1`, relative volume strictly decreases with every added respect. -/
theorem relVolume_strictAnti {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    StrictAnti (fun d : ℕ => relVolume ε d) :=
  pow_right_strictAnti₀ h0 h1

/-! ### 2. Exact covering-number lower bound on `[0, 1]^d` (Paper Section 3.2) -/

/-- The `d`-dimensional unit hypercube `[0, 1]^d` inside `Fin d → ℝ`. -/
def unitCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi (fun _ : Fin d => Set.Icc (0 : ℝ) 1)

/-- The `d`-dimensional unit hypercube has Lebesgue measure `1`. -/
theorem volume_unitCube (d : ℕ) :
    (volume : Measure (Fin d → ℝ)) (unitCube d) = 1 := by
  unfold unitCube
  rw [volume_pi_pi]
  simp [Real.volume_Icc]

/-- Any set `S ⊆ Fin d → ℝ` whose points pairwise lie within `L^∞`-distance `ε ≥ 0`
has outer Lebesgue measure at most `ε^d`. No measurability hypothesis on `S` is needed. -/
theorem volume_le_of_dist_le {d : ℕ} {S : Set (Fin d → ℝ)} {ε : ℝ} (hε : 0 ≤ ε)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ ε) :
    (volume : Measure (Fin d → ℝ)) S ≤ ENNReal.ofReal (ε ^ d) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · let a : Fin d → ℝ := fun i => sInf ((fun x : Fin d → ℝ => x i) '' S)
    have hsub : S ⊆ Set.univ.pi (fun i : Fin d => Set.Icc (a i) (a i + ε)) := by
      intro y hy i _
      have hne : ((fun x : Fin d → ℝ => x i) '' S).Nonempty := ⟨x₀ i, x₀, hx₀, rfl⟩
      have hbdd : BddBelow ((fun x : Fin d → ℝ => x i) '' S) := by
        refine ⟨x₀ i - ε, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        have hdz : dist (z i) (x₀ i) ≤ ε :=
          (dist_le_pi_dist z x₀ i).trans (hdiam z hz x₀ hx₀)
        rw [Real.dist_eq, abs_le] at hdz
        linarith
      refine ⟨csInf_le hbdd ⟨y, hy, rfl⟩, ?_⟩
      have hle : y i - ε ≤ a i := by
        apply le_csInf hne
        rintro _ ⟨z, hz, rfl⟩
        have hdz : dist (y i) (z i) ≤ ε :=
          (dist_le_pi_dist y z i).trans (hdiam y hy z hz)
        rw [Real.dist_eq, abs_le] at hdz
        linarith
      linarith
    calc
      (volume : Measure (Fin d → ℝ)) S
        ≤ volume (Set.univ.pi (fun i : Fin d => Set.Icc (a i) (a i + ε))) :=
            measure_mono hsub
      _ = ∏ i : Fin d, ENNReal.ofReal ((a i + ε) - a i) := by
            rw [volume_pi_pi]
            simp [Real.volume_Icc]
      _ = ENNReal.ofReal ε ^ d := by
            simp [Finset.prod_const]
      _ = ENNReal.ofReal (ε ^ d) := (ENNReal.ofReal_pow hε d).symm

/-- **Covering-number lower bound (Paper Section 3.2; Kolmogorov 1959).**
Any finite cover of the `d`-dimensional unit cube `[0, 1]^d` by sets of
`L^∞`-diameter at most `ε > 0` requires at least `(1 / ε)^d` sets. -/
theorem covering_card_ge_inv_eps_pow {ι : Type*} {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (F : Finset ι) (cover : ι → Set (Fin d → ℝ))
    (hcover : unitCube d ⊆ ⋃ j ∈ F, cover j)
    (hdiam : ∀ j ∈ F, ∀ x ∈ cover j, ∀ y ∈ cover j, dist x y ≤ ε) :
    (1 / ε) ^ d ≤ (F.card : ℝ) := by
  have hvol : (1 : ENNReal) ≤ ENNReal.ofReal ((F.card : ℝ) * ε ^ d) := by
    calc
      (1 : ENNReal) = volume (unitCube d) := (volume_unitCube d).symm
      _ ≤ volume (⋃ j ∈ F, cover j) := measure_mono hcover
      _ ≤ ∑ j ∈ F, volume (cover j) := measure_biUnion_finset_le F cover
      _ ≤ ∑ _j ∈ F, ENNReal.ofReal (ε ^ d) :=
            Finset.sum_le_sum fun j hj => volume_le_of_dist_le hε.le (hdiam j hj)
      _ = (F.card : ENNReal) * ENNReal.ofReal (ε ^ d) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal (F.card : ℝ) * ENNReal.ofReal (ε ^ d) := by
            rw [ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal ((F.card : ℝ) * ε ^ d) :=
            (ENNReal.ofReal_mul (Nat.cast_nonneg F.card)).symm
  have h1 : (1 : ℝ) ≤ (F.card : ℝ) * ε ^ d := by
    have h1' : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal ((F.card : ℝ) * ε ^ d) := by
      simpa using hvol
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg F.card) (pow_nonneg hε.le d))).mp h1'
  have hpow : 0 < ε ^ d := pow_pos hε d
  rw [one_div, inv_pow]
  exact (inv_le_iff_one_le_mul₀' hpow).mpr (by linarith)

/-- Closed-ball specialisation: covering `[0, 1]^d` by closed `L^∞`-balls of
radius `r > 0` requires at least `(1 / (2r))^d` balls. -/
theorem closedBall_covering_card_ge {ι : Type*} {d : ℕ} {r : ℝ} (hr : 0 < r)
    (F : Finset ι) (center : ι → (Fin d → ℝ))
    (hcover : unitCube d ⊆ ⋃ j ∈ F, Metric.closedBall (center j) r) :
    (1 / (2 * r)) ^ d ≤ (F.card : ℝ) := by
  refine covering_card_ge_inv_eps_pow (by positivity) F (fun j => Metric.closedBall (center j) r)
    hcover ?_
  intro j _ x hx y hy
  have hx' : dist x (center j) ≤ r := Metric.mem_closedBall.mp hx
  have hy' : dist (center j) y ≤ r := by rw [dist_comm]; exact Metric.mem_closedBall.mp hy
  calc
    dist x y ≤ dist x (center j) + dist (center j) y := dist_triangle x (center j) y
    _ ≤ r + r := add_le_add hx' hy'
    _ = 2 * r := by ring

/-! ### 3. The measurability horizon: resolvable dimension `d ≤ log N / log (1 / ε)` -/

/-- **Resolvable dimension ceiling (`O(log N / log (1 / ε))`).**
If `N` data/cover cells suffice to resolve `[0, 1]^d` at precision `ε ∈ (0, 1)`,
then `d ≤ log N / log (1 / ε)`. -/
theorem resolvable_dim_le {d : ℕ} {ε N : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hcov : (1 / ε) ^ d ≤ N) :
    (d : ℝ) ≤ Real.log N / Real.log (1 / ε) := by
  have hinv_gt : 1 < 1 / ε := (one_lt_div hε0).mpr hε1
  have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos hinv_gt
  have hpow_pos : 0 < (1 / ε) ^ d := pow_pos (by positivity) d
  have hlog_le : Real.log ((1 / ε) ^ d) ≤ Real.log N :=
    Real.log_le_log hpow_pos hcov
  rw [Real.log_pow] at hlog_le
  exact (le_div_iff₀ hlog_pos).mpr hlog_le

/-- Combined covering-to-dimension theorem for any finite cover of `[0, 1]^d`. -/
theorem cover_resolvable_dim_le {ι : Type*} {d : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (F : Finset ι) (cover : ι → Set (Fin d → ℝ))
    (hcover : unitCube d ⊆ ⋃ j ∈ F, cover j)
    (hdiam : ∀ j ∈ F, ∀ x ∈ cover j, ∀ y ∈ cover j, dist x y ≤ ε) :
    (d : ℝ) ≤ Real.log (F.card : ℝ) / Real.log (1 / ε) :=
  resolvable_dim_le hε0 hε1 (covering_card_ge_inv_eps_pow hε0 F cover hcover hdiam)

/-- Paper Section 3.2: at any fixed precision `ε ∈ (0, 1)`, the covering lower bound
`(1 / ε)^d` diverges to `+∞` as dimension `d → ∞`. -/
theorem covering_diverges_with_dim {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun d : ℕ => (1 / ε) ^ d) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hε0).mpr hε1)

/-! ### 4. Physical resource horizon (Lloyd 2002; Eckmann–Ruelle 1992) -/

/-- Named physical resource hypothesis (Lloyd 2002, *Computational capacity of the universe*,
PRL 88, 237901): the total number of elementary operations/samples available in the
observable universe is bounded by `10^120`. Entered strictly as a named hypothesis. -/
structure LloydResourceBound where
  /-- Available sample/operation budget `N`. -/
  budget : ℝ
  /-- Positivity of the budget. -/
  budget_pos : 0 < budget
  /-- Cosmological cap `N ≤ 10^120` (Lloyd 2002). -/
  budget_le : budget ≤ (10 : ℝ) ^ (120 : ℕ)

/-- Numeric corollary under `LloydResourceBound` at decimal precision (`ε = 1/10`):
resolving `[0, 1]^d` with `N ≤ 10^120` sets of diameter `≤ 1/10` caps dimension at `d ≤ 120`. -/
theorem lloyd_covering_dim_decade (L : LloydResourceBound) {ι : Type*} {d : ℕ}
    (F : Finset ι) (cover : ι → Set (Fin d → ℝ))
    (hcover : unitCube d ⊆ ⋃ j ∈ F, cover j)
    (hdiam : ∀ j ∈ F, ∀ x ∈ cover j, ∀ y ∈ cover j, dist x y ≤ (1 / 10 : ℝ))
    (hbudget : (F.card : ℝ) ≤ L.budget) :
    d ≤ 120 := by
  have hcov := covering_card_ge_inv_eps_pow (by norm_num : (0 : ℝ) < 1 / 10) F cover hcover hdiam
  have h10 : (10 : ℝ) ^ d ≤ (10 : ℝ) ^ (120 : ℕ) := by
    have hinv : (1 / (1 / 10 : ℝ)) = 10 := by norm_num
    rw [hinv] at hcov
    exact hcov.trans (hbudget.trans L.budget_le)
  have hnat : 10 ^ d ≤ 10 ^ 120 := by exact_mod_cast h10
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 10)).mp hnat

/-- Numeric corollary under `LloydResourceBound` at one-bit precision (`ε = 1/2`):
resolving `[0, 1]^d` with `N ≤ 10^120` sets of diameter `≤ 1/2` caps dimension at `d ≤ 398`
(since `10^120 < 2^399`). -/
theorem lloyd_covering_dim_bit (L : LloydResourceBound) {ι : Type*} {d : ℕ}
    (F : Finset ι) (cover : ι → Set (Fin d → ℝ))
    (hcover : unitCube d ⊆ ⋃ j ∈ F, cover j)
    (hdiam : ∀ j ∈ F, ∀ x ∈ cover j, ∀ y ∈ cover j, dist x y ≤ (1 / 2 : ℝ))
    (hbudget : (F.card : ℝ) ≤ L.budget) :
    d ≤ 398 := by
  have hcov := covering_card_ge_inv_eps_pow (by norm_num : (0 : ℝ) < 1 / 2) F cover hcover hdiam
  have h2 : (2 : ℝ) ^ d ≤ (10 : ℝ) ^ (120 : ℕ) := by
    have hinv : (1 / (1 / 2 : ℝ)) = 2 := by norm_num
    rw [hinv] at hcov
    exact hcov.trans (hbudget.trans L.budget_le)
  have hnat : 2 ^ d ≤ 10 ^ 120 := by exact_mod_cast h2
  have hbase : 10 ^ 40 < 2 ^ 133 := by norm_num
  have hlt : 10 ^ 120 < 2 ^ 399 := by
    calc
      10 ^ 120 = (10 ^ 40) ^ 3 := by rw [← pow_mul]
      _ < (2 ^ 133) ^ 3 := Nat.pow_lt_pow_left hbase (by norm_num)
      _ = 2 ^ 399 := by rw [← pow_mul]
  have hdlt : d < 399 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (lt_of_le_of_lt hnat hlt)
  omega

/-- Numeric corollary linking `LloydResourceBound` (Lloyd 2002) with the library's
Eckmann–Ruelle theorem (`Unification.DimensionEstimateLimit.logLogSlope_le_decade`,
Eckmann & Ruelle 1992): any finite sample of at most `10^120` points in any metric space
has Grassberger–Procaccia log-log slope at most `240` across any decade of radius. -/
theorem lloyd_eckmann_ruelle_bound (L : LloydResourceBound)
    {X : Type*} [MetricSpace X] (s : Finset X)
    {r₁ r₂ : ℝ} (hN : 2 ≤ s.card) (hr₁ : 0 < r₁) (hr₂ : r₁ ≤ r₂)
    (hratio : 10 * r₁ ≤ r₂)
    (hpos : 0 < Unification.DimensionEstimateLimit.correlationSum s r₁)
    (hbudget : (s.card : ℝ) ≤ L.budget) :
    Unification.DimensionEstimateLimit.logLogSlope
      (Unification.DimensionEstimateLimit.correlationSum s) r₁ r₂ ≤ 240 := by
  have hER := Unification.DimensionEstimateLimit.logLogSlope_le_decade s hN hr₁ hr₂ hratio hpos
  have hs_pos : (0 : ℝ) < (s.card : ℝ) := by
    have : 0 < s.card := by omega
    exact_mod_cast this
  have hlog_le : Real.log (s.card : ℝ) ≤ Real.log ((10 : ℝ) ^ (120 : ℕ)) :=
    Real.log_le_log hs_pos (hbudget.trans L.budget_le)
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hlog_pow : Real.log ((10 : ℝ) ^ (120 : ℕ)) = 120 * Real.log 10 := by
    rw [Real.log_pow]
    norm_num
  calc
    Unification.DimensionEstimateLimit.logLogSlope
        (Unification.DimensionEstimateLimit.correlationSum s) r₁ r₂
      ≤ 2 * Real.log (s.card : ℝ) / Real.log 10 := hER
    _ ≤ 2 * (120 * Real.log 10) / Real.log 10 := by
        rw [hlog_pow] at hlog_le
        exact div_le_div_of_nonneg_right (by linarith) hlog10.le
    _ = 240 := by
        field_simp [hlog10.ne']
        norm_num

/-! ### 5. Coordinate dependence of differential entropy (Paper Section 3.2) -/

/-- Paper Section 3.2: under a positive linear rescaling `x ↦ c • x` on `ℝ^d` (`d ≥ 1`),
the Jacobian shift `h₀ + d * log c` can be moved to any desired real value `target`
(including negative values or zero), showing differential entropy belongs to the
coordinate readout rather than to the system alone. -/
theorem differential_entropy_scaling_surjective {d : ℕ} (hd : 1 ≤ d) (h₀ target : ℝ) :
    ∃ c : ℝ, 0 < c ∧ h₀ + (d : ℝ) * Real.log c = target := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  refine ⟨Real.exp ((target - h₀) / (d : ℝ)), Real.exp_pos _, ?_⟩
  rw [Real.log_exp]
  field_simp [hd_pos.ne']
  ring

end Unification.BitFromIt.MeasurabilityHorizon

#print axioms Unification.BitFromIt.MeasurabilityHorizon.relVolume_tendsto_zero
#print axioms Unification.BitFromIt.MeasurabilityHorizon.relVolume_strictAnti
#print axioms Unification.BitFromIt.MeasurabilityHorizon.volume_unitCube
#print axioms Unification.BitFromIt.MeasurabilityHorizon.volume_le_of_dist_le
#print axioms Unification.BitFromIt.MeasurabilityHorizon.covering_card_ge_inv_eps_pow
#print axioms Unification.BitFromIt.MeasurabilityHorizon.closedBall_covering_card_ge
#print axioms Unification.BitFromIt.MeasurabilityHorizon.resolvable_dim_le
#print axioms Unification.BitFromIt.MeasurabilityHorizon.cover_resolvable_dim_le
#print axioms Unification.BitFromIt.MeasurabilityHorizon.covering_diverges_with_dim
#print axioms Unification.BitFromIt.MeasurabilityHorizon.lloyd_covering_dim_decade
#print axioms Unification.BitFromIt.MeasurabilityHorizon.lloyd_covering_dim_bit
#print axioms Unification.BitFromIt.MeasurabilityHorizon.lloyd_eckmann_ruelle_bound
#print axioms Unification.BitFromIt.MeasurabilityHorizon.differential_entropy_scaling_surjective
