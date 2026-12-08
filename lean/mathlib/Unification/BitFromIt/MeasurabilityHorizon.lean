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

Formal companion to the paper (*Bit from It: Proofs, Ideas, and Machine-Checked
Mathematics*), Sections 3.1, 3.2, and 3.3, together with the physical resource
horizon (Lloyd 2002; Eckmann–Ruelle 1992).

## What is proved here

1. **Relative volume decay (`relVolume_tendsto_zero`, `relVolume_strictAnti`).**
   Paper Section 3.1: `relVolume ε d` is *defined* as `ε^d` (the relative volume of
   a product tolerance box, by definition rather than by theorem); for `0 ≤ ε < 1`
   it tends to `0` as `d → ∞`, strictly decreasing for `0 < ε < 1`. PROVED-WEAKER.
2. **Exact covering-number lower bounds (`covering_card_ge_inv_eps_pow`,
   `closedBall_covering_card_ge`, `unitBall_covering_card_ge_diam`,
   `unitBall_closedBall_covering_card_ge`).**
   Paper Section 3.2 (Kolmogorov 1959 `ε`-entropy):
   - on the unit hypercube `[0, 1]^d`, any finite cover by sets of `L^∞`-diameter
     `≤ ε` has cardinality `≥ (1 / ε)^d`, and any cover by `L^∞`-balls of radius
     `r` has cardinality `≥ (1 / (2r))^d`;
   - on the unit `L^∞`-ball `Metric.closedBall 0 1 = [-1, 1]^d`, any finite cover
     by sets of `L^∞`-diameter `≤ 2ε` — and in particular by `L^∞`-balls of
     radius `ε` — has cardinality `≥ (1 / ε)^d`.
3. **Resolvable dimension bound (`resolvable_dim_le`, `cover_resolvable_dim_le`,
   `covering_diverges_with_dim`).**
   From `(1 / ε)^d ≤ N` with `0 < ε < 1`, the resolvable dimension obeys
   `d ≤ log N / log (1 / ε)`.
4. **Physical resource horizon as a named hypothesis (`LloydResourceBound`,
   `lloyd_ops_covering_dim_decade`, `lloyd_ops_covering_dim_bit`,
   `lloyd_ops_eckmann_ruelle_bound`, `lloyd_bits_covering_dim_decade`,
   `lloyd_bits_covering_dim_bit`, `lloyd_bits_eckmann_ruelle_bound`).**
   Lloyd (2002, PRL 88, 237901) gives two distinct cosmological caps:
   `ops ≤ 10^120` elementary logical operations and `bits ≤ 10^90` storable
   non-gravitational memory bits. Both enter strictly as named fields of
   `LloydResourceBound` (never a Lean postulate), and each corollary states
   explicitly whether it bridges cardinality to `L.ops` (`d ≤ 120`, `d ≤ 398`,
   Eckmann–Ruelle slope `≤ 240`) or to `L.bits` (`d ≤ 90`, `d ≤ 298`,
   Eckmann–Ruelle slope `≤ 180`).
5. **Affine log-scaling shift (`differential_entropy_scaling_surjective`).**
   Proves surjectivity of the scaling shift `c ↦ h₀ + d * Real.log c` on `(0, ∞)`
   for `d ≥ 1` (the probability-density integral definition of differential entropy
   and its change-of-variables law `h(cX) = h(X) + d log c` are not formalised here).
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

/-- Closed-ball specialisation on `[0, 1]^d`: covering `[0, 1]^d` by closed `L^∞`-balls
of radius `r > 0` requires at least `(1 / (2r))^d` balls. -/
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

/-- The `d`-dimensional closed unit `L^∞`-ball `Metric.closedBall 0 1 = [-1, 1]^d` in `Fin d → ℝ`. -/
def unitBall (d : ℕ) : Set (Fin d → ℝ) :=
  Metric.closedBall 0 1

/-- The closed unit `L^∞`-ball in `Fin d → ℝ` is the product cube `[-1, 1]^d`. -/
theorem unitBall_eq_pi (d : ℕ) :
    unitBall d = Set.univ.pi (fun _ : Fin d => Set.Icc (-1 : ℝ) 1) := by
  ext x
  simp only [unitBall, Metric.mem_closedBall, dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1),
    Pi.zero_apply, Real.dist_eq, sub_zero, abs_le, Set.mem_pi, Set.mem_univ,
    Set.mem_Icc, true_implies]

/-- The closed unit `L^∞`-ball `[-1, 1]^d` has Lebesgue measure `2^d`. -/
theorem volume_unitBall (d : ℕ) :
    (volume : Measure (Fin d → ℝ)) (unitBall d) = ENNReal.ofReal (2 ^ d) := by
  rw [unitBall_eq_pi, volume_pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add]
  have h2 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]

/-- **Covering-number lower bound on the unit `L^∞`-ball (Paper Section 3.2):**
any finite cover of `unitBall d` (`Metric.closedBall (0 : Fin d → ℝ) 1`) by sets of
`L^∞`-diameter at most `2 * ε` (`ε > 0`) requires at least `(1 / ε)^d` sets. -/
theorem unitBall_covering_card_ge_diam {ι : Type*} {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (F : Finset ι) (cover : ι → Set (Fin d → ℝ))
    (hcover : unitBall d ⊆ ⋃ j ∈ F, cover j)
    (hdiam : ∀ j ∈ F, ∀ x ∈ cover j, ∀ y ∈ cover j, dist x y ≤ 2 * ε) :
    (1 / ε) ^ d ≤ (F.card : ℝ) := by
  have hvol : ENNReal.ofReal (2 ^ d) ≤ ENNReal.ofReal ((F.card : ℝ) * (2 * ε) ^ d) := by
    calc
      ENNReal.ofReal (2 ^ d) = volume (unitBall d) := (volume_unitBall d).symm
      _ ≤ volume (⋃ j ∈ F, cover j) := measure_mono hcover
      _ ≤ ∑ j ∈ F, volume (cover j) := measure_biUnion_finset_le F cover
      _ ≤ ∑ _j ∈ F, ENNReal.ofReal ((2 * ε) ^ d) :=
            Finset.sum_le_sum fun j hj => volume_le_of_dist_le (by positivity) (hdiam j hj)
      _ = (F.card : ENNReal) * ENNReal.ofReal ((2 * ε) ^ d) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal (F.card : ℝ) * ENNReal.ofReal ((2 * ε) ^ d) := by
            rw [ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal ((F.card : ℝ) * (2 * ε) ^ d) :=
            (ENNReal.ofReal_mul (Nat.cast_nonneg F.card)).symm
  have h2le : (2 : ℝ) ^ d ≤ (F.card : ℝ) * (2 * ε) ^ d :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg F.card)
      (pow_nonneg (by positivity) d))).mp hvol
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have h1 : (1 : ℝ) ≤ (F.card : ℝ) * ε ^ d := by
    rw [mul_pow] at h2le
    have hmul : (2 : ℝ) ^ d * 1 ≤ (2 : ℝ) ^ d * ((F.card : ℝ) * ε ^ d) := by linarith
    exact le_of_mul_le_mul_left hmul h2pos
  have hpow : 0 < ε ^ d := pow_pos hε d
  rw [one_div, inv_pow]
  exact (inv_le_iff_one_le_mul₀' hpow).mpr (by linarith)

/-- **Closed `ε`-ball cover of the unit `L^∞`-ball (Paper Section 3.2):**
covering `Metric.closedBall (0 : Fin d → ℝ) 1` by closed `L^∞`-balls of radius `ε > 0`
requires at least `(1 / ε)^d` balls. -/
theorem unitBall_closedBall_covering_card_ge {ι : Type*} {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (F : Finset ι) (center : ι → (Fin d → ℝ))
    (hcover : unitBall d ⊆ ⋃ j ∈ F, Metric.closedBall (center j) ε) :
    (1 / ε) ^ d ≤ (F.card : ℝ) := by
  refine unitBall_covering_card_ge_diam hε F (fun j => Metric.closedBall (center j) ε)
    hcover ?_
  intro j _ x hx y hy
  have hx' : dist x (center j) ≤ ε := Metric.mem_closedBall.mp hx
  have hy' : dist (center j) y ≤ ε := by rw [dist_comm]; exact Metric.mem_closedBall.mp hy
  calc
    dist x y ≤ dist x (center j) + dist (center j) y := dist_triangle x (center j) y
    _ ≤ ε + ε := add_le_add hx' hy'
    _ = 2 * ε := by ring

/-! ### 3. The measurability horizon: resolvable dimension `d ≤ log N / log (1 / ε)` -/

/-- **Resolvable dimension ceiling (`O(log N / log (1 / ε))`).**
If `(1 / ε)^d ≤ N` with `ε ∈ (0, 1)`, then `d ≤ log N / log (1 / ε)` (the log
inversion). The covering statement, that `N` cells resolving `[0, 1]^d` at precision
`ε` force this bound, is `cover_resolvable_dim_le`. -/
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

/-- Named physical resource hypothesis (Lloyd 2002, *Computational capacity of the
universe*, PRL 88, 237901), keeping Lloyd's two distinct cosmological bounds
strictly separate:
- `ops ≤ 10^120`: elementary logical operations since the Big Bang;
- `bits ≤ 10^90`: non-gravitational memory bits storable in the observable universe.

Entered strictly as a named hypothesis (never a Lean postulate). Linking the
cardinality of a cover or finite sample (`F.card` or `s.card`) to `ops` (≥ 1
operation per visited cell/sample) or to `bits` (≥ 1 bit per simultaneously stored
cell/sample) is supplied explicitly as a separate hypothesis in each corollary. -/
structure LloydResourceBound where
  /-- Elementary logical operations in the observable universe (`≤ 10^120`). -/
  ops : ℝ
  /-- Positivity of the operation budget. -/
  ops_pos : 0 < ops
  /-- Cosmological operation cap `ops ≤ 10^120` (Lloyd 2002). -/
  ops_le : ops ≤ (10 : ℝ) ^ (120 : ℕ)
  /-- Storable non-gravitational memory bits in the observable universe (`≤ 10^90`). -/
  bits : ℝ
  /-- Positivity of the bit storage budget. -/
  bits_pos : 0 < bits
  /-- Cosmological storage cap `bits ≤ 10^90` (Lloyd 2002). -/
  bits_le : bits ≤ (10 : ℝ) ^ (90 : ℕ)

/-- Operations-capped corollary (`L.ops ≤ 10^120`, assuming `(F.card : ℝ) ≤ L.ops`,
i.e. at least one elementary operation per visited cover cell) at decimal precision
(`ε = 1/10`): resolving `[0, 1]^d` caps dimension at `d ≤ 120`. -/
theorem lloyd_ops_covering_dim_decade (L : LloydResourceBound) {ι : Type*} {d : ℕ}
    (F : Finset ι) (cover : ι → Set (Fin d → ℝ))
    (hcover : unitCube d ⊆ ⋃ j ∈ F, cover j)
    (hdiam : ∀ j ∈ F, ∀ x ∈ cover j, ∀ y ∈ cover j, dist x y ≤ (1 / 10 : ℝ))
    (hops : (F.card : ℝ) ≤ L.ops) :
    d ≤ 120 := by
  have hcov := covering_card_ge_inv_eps_pow (by norm_num : (0 : ℝ) < 1 / 10) F cover hcover hdiam
  have h10 : (10 : ℝ) ^ d ≤ (10 : ℝ) ^ (120 : ℕ) := by
    have hinv : (1 / (1 / 10 : ℝ)) = 10 := by norm_num
    rw [hinv] at hcov
    exact hcov.trans (hops.trans L.ops_le)
  have hnat : 10 ^ d ≤ 10 ^ 120 := by exact_mod_cast h10
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 10)).mp hnat

/-- Operations-capped corollary (`L.ops ≤ 10^120`, assuming `(F.card : ℝ) ≤ L.ops`)
at one-bit precision (`ε = 1/2`): resolving `[0, 1]^d` caps dimension at `d ≤ 398`
(since `10^120 < 2^399`). -/
theorem lloyd_ops_covering_dim_bit (L : LloydResourceBound) {ι : Type*} {d : ℕ}
    (F : Finset ι) (cover : ι → Set (Fin d → ℝ))
    (hcover : unitCube d ⊆ ⋃ j ∈ F, cover j)
    (hdiam : ∀ j ∈ F, ∀ x ∈ cover j, ∀ y ∈ cover j, dist x y ≤ (1 / 2 : ℝ))
    (hops : (F.card : ℝ) ≤ L.ops) :
    d ≤ 398 := by
  have hcov := covering_card_ge_inv_eps_pow (by norm_num : (0 : ℝ) < 1 / 2) F cover hcover hdiam
  have h2 : (2 : ℝ) ^ d ≤ (10 : ℝ) ^ (120 : ℕ) := by
    have hinv : (1 / (1 / 2 : ℝ)) = 2 := by norm_num
    rw [hinv] at hcov
    exact hcov.trans (hops.trans L.ops_le)
  have hnat : 2 ^ d ≤ 10 ^ 120 := by exact_mod_cast h2
  have hbase : 10 ^ 40 < 2 ^ 133 := by norm_num
  have hlt : 10 ^ 120 < 2 ^ 399 := by
    calc
      10 ^ 120 = (10 ^ 40) ^ 3 := by rw [← pow_mul]
      _ < (2 ^ 133) ^ 3 := Nat.pow_lt_pow_left hbase (by norm_num)
      _ = 2 ^ 399 := by rw [← pow_mul]
  have hdlt : d < 399 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (lt_of_le_of_lt hnat hlt)
  omega

/-- Operations-capped Eckmann–Ruelle corollary (`L.ops ≤ 10^120`, assuming
`(s.card : ℝ) ≤ L.ops`, i.e. at least one elementary operation per collected sample
point): via `Unification.DimensionEstimateLimit.logLogSlope_le_decade`, the
Grassberger–Procaccia log-log slope across a decade of radius is at most `240`. -/
theorem lloyd_ops_eckmann_ruelle_bound (L : LloydResourceBound)
    {X : Type*} [MetricSpace X] (s : Finset X)
    {r₁ r₂ : ℝ} (hN : 2 ≤ s.card) (hr₁ : 0 < r₁) (hr₂ : r₁ ≤ r₂)
    (hratio : 10 * r₁ ≤ r₂)
    (hpos : 0 < Unification.DimensionEstimateLimit.correlationSum s r₁)
    (hops : (s.card : ℝ) ≤ L.ops) :
    Unification.DimensionEstimateLimit.logLogSlope
      (Unification.DimensionEstimateLimit.correlationSum s) r₁ r₂ ≤ 240 := by
  have hER := Unification.DimensionEstimateLimit.logLogSlope_le_decade s hN hr₁ hr₂ hratio hpos
  have hs_pos : (0 : ℝ) < (s.card : ℝ) := by
    have : 0 < s.card := by omega
    exact_mod_cast this
  have hlog_le : Real.log (s.card : ℝ) ≤ Real.log ((10 : ℝ) ^ (120 : ℕ)) :=
    Real.log_le_log hs_pos (hops.trans L.ops_le)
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

/-- Storage/bits-capped corollary (`L.bits ≤ 10^90`, assuming `(F.card : ℝ) ≤ L.bits`,
i.e. at least one stored bit per simultaneously held cover cell) at decimal precision
(`ε = 1/10`): resolving `[0, 1]^d` caps dimension at `d ≤ 90`. -/
theorem lloyd_bits_covering_dim_decade (L : LloydResourceBound) {ι : Type*} {d : ℕ}
    (F : Finset ι) (cover : ι → Set (Fin d → ℝ))
    (hcover : unitCube d ⊆ ⋃ j ∈ F, cover j)
    (hdiam : ∀ j ∈ F, ∀ x ∈ cover j, ∀ y ∈ cover j, dist x y ≤ (1 / 10 : ℝ))
    (hbits : (F.card : ℝ) ≤ L.bits) :
    d ≤ 90 := by
  have hcov := covering_card_ge_inv_eps_pow (by norm_num : (0 : ℝ) < 1 / 10) F cover hcover hdiam
  have h10 : (10 : ℝ) ^ d ≤ (10 : ℝ) ^ (90 : ℕ) := by
    have hinv : (1 / (1 / 10 : ℝ)) = 10 := by norm_num
    rw [hinv] at hcov
    exact hcov.trans (hbits.trans L.bits_le)
  have hnat : 10 ^ d ≤ 10 ^ 90 := by exact_mod_cast h10
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 10)).mp hnat

/-- Storage/bits-capped corollary (`L.bits ≤ 10^90`, assuming `(F.card : ℝ) ≤ L.bits`)
at one-bit precision (`ε = 1/2`): resolving `[0, 1]^d` caps dimension at `d ≤ 298`
(since `10^90 < 2^299`). -/
theorem lloyd_bits_covering_dim_bit (L : LloydResourceBound) {ι : Type*} {d : ℕ}
    (F : Finset ι) (cover : ι → Set (Fin d → ℝ))
    (hcover : unitCube d ⊆ ⋃ j ∈ F, cover j)
    (hdiam : ∀ j ∈ F, ∀ x ∈ cover j, ∀ y ∈ cover j, dist x y ≤ (1 / 2 : ℝ))
    (hbits : (F.card : ℝ) ≤ L.bits) :
    d ≤ 298 := by
  have hcov := covering_card_ge_inv_eps_pow (by norm_num : (0 : ℝ) < 1 / 2) F cover hcover hdiam
  have h2 : (2 : ℝ) ^ d ≤ (10 : ℝ) ^ (90 : ℕ) := by
    have hinv : (1 / (1 / 2 : ℝ)) = 2 := by norm_num
    rw [hinv] at hcov
    exact hcov.trans (hbits.trans L.bits_le)
  have hnat : 2 ^ d ≤ 10 ^ 90 := by exact_mod_cast h2
  have h1 : 10 ^ 59 < 2 ^ 196 := by norm_num
  have h2' : 10 ^ 31 < 2 ^ 103 := by norm_num
  have hlt : 10 ^ 90 < 2 ^ 299 := by
    calc
      10 ^ 90 = 10 ^ 59 * 10 ^ 31 := by rw [← pow_add]
      _ < 2 ^ 196 * 2 ^ 103 := Nat.mul_lt_mul'' h1 h2'
      _ = 2 ^ 299 := by rw [← pow_add]
  have hdlt : d < 299 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (lt_of_le_of_lt hnat hlt)
  omega

/-- Storage/bits-capped Eckmann–Ruelle corollary (`L.bits ≤ 10^90`, assuming
`(s.card : ℝ) ≤ L.bits`, i.e. at least one stored bit per simultaneously held sample
point): via `Unification.DimensionEstimateLimit.logLogSlope_le_decade`, the
Grassberger–Procaccia log-log slope across a decade of radius is at most `180`. -/
theorem lloyd_bits_eckmann_ruelle_bound (L : LloydResourceBound)
    {X : Type*} [MetricSpace X] (s : Finset X)
    {r₁ r₂ : ℝ} (hN : 2 ≤ s.card) (hr₁ : 0 < r₁) (hr₂ : r₁ ≤ r₂)
    (hratio : 10 * r₁ ≤ r₂)
    (hpos : 0 < Unification.DimensionEstimateLimit.correlationSum s r₁)
    (hbits : (s.card : ℝ) ≤ L.bits) :
    Unification.DimensionEstimateLimit.logLogSlope
      (Unification.DimensionEstimateLimit.correlationSum s) r₁ r₂ ≤ 180 := by
  have hER := Unification.DimensionEstimateLimit.logLogSlope_le_decade s hN hr₁ hr₂ hratio hpos
  have hs_pos : (0 : ℝ) < (s.card : ℝ) := by
    have : 0 < s.card := by omega
    exact_mod_cast this
  have hlog_le : Real.log (s.card : ℝ) ≤ Real.log ((10 : ℝ) ^ (90 : ℕ)) :=
    Real.log_le_log hs_pos (hbits.trans L.bits_le)
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hlog_pow : Real.log ((10 : ℝ) ^ (90 : ℕ)) = 90 * Real.log 10 := by
    rw [Real.log_pow]
    norm_num
  calc
    Unification.DimensionEstimateLimit.logLogSlope
        (Unification.DimensionEstimateLimit.correlationSum s) r₁ r₂
      ≤ 2 * Real.log (s.card : ℝ) / Real.log 10 := hER
    _ ≤ 2 * (90 * Real.log 10) / Real.log 10 := by
        rw [hlog_pow] at hlog_le
        exact div_le_div_of_nonneg_right (by linarith) hlog10.le
    _ = 180 := by
        field_simp [hlog10.ne']
        norm_num

/-! ### 5. Affine log-scaling shift (Paper Section 3.2) -/

/-- Surjectivity of the affine log-scaling shift `c ↦ h₀ + d * Real.log c` on `(0, ∞)`
for `d ≥ 1`: every real value `target` (positive, zero, or negative) is attained.
Note: this proves the algebraic surjectivity of the scaling shift only; the integral
definition of differential entropy and the change-of-variables identity
`h(cX) = h(X) + d * log c` for probability densities are not formalised here. -/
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
#print axioms Unification.BitFromIt.MeasurabilityHorizon.unitBall_eq_pi
#print axioms Unification.BitFromIt.MeasurabilityHorizon.volume_unitBall
#print axioms Unification.BitFromIt.MeasurabilityHorizon.unitBall_covering_card_ge_diam
#print axioms Unification.BitFromIt.MeasurabilityHorizon.unitBall_closedBall_covering_card_ge
#print axioms Unification.BitFromIt.MeasurabilityHorizon.resolvable_dim_le
#print axioms Unification.BitFromIt.MeasurabilityHorizon.cover_resolvable_dim_le
#print axioms Unification.BitFromIt.MeasurabilityHorizon.covering_diverges_with_dim
#print axioms Unification.BitFromIt.MeasurabilityHorizon.lloyd_ops_covering_dim_decade
#print axioms Unification.BitFromIt.MeasurabilityHorizon.lloyd_ops_covering_dim_bit
#print axioms Unification.BitFromIt.MeasurabilityHorizon.lloyd_ops_eckmann_ruelle_bound
#print axioms Unification.BitFromIt.MeasurabilityHorizon.lloyd_bits_covering_dim_decade
#print axioms Unification.BitFromIt.MeasurabilityHorizon.lloyd_bits_covering_dim_bit
#print axioms Unification.BitFromIt.MeasurabilityHorizon.lloyd_bits_eckmann_ruelle_bound
#print axioms Unification.BitFromIt.MeasurabilityHorizon.differential_entropy_scaling_surjective
