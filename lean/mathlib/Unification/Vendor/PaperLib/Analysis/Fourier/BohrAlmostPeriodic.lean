/-
Vendored from google-deepmind/formal-papers (PaperLib), Apache License 2.0,
path `PaperLib/Analysis/Fourier/BohrAlmostPeriodic.lean`, retrieved 2026-12-10.
One change: a final `end` closes an anonymous section the file opens; otherwise unchanged.
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.NumberTheory.Real.Irrational

/-!
# Multivariate Bohr Almost Periodic Functions and Bochner's Theorem

This module develops the general theory of **Bohr almost periodic functions** on seminormed
additive commutative groups $E$ with values in a seminormed additive commutative group $F$,
together with **Bochner's precompactness characterization**, the **simultaneous almost-period
theorem** for finite families, algebraic closure, exponential characters, trigonometric
polynomials, absolutely summable exponential series, and concrete positive and negative witnesses.

## Main declarations

* **Relative density** (`Fourier.IsRelativelyDense`):
  `Fourier.IsRelativelyDense`, `Fourier.isRelativelyDense_def`, `Fourier.isRelativelyDense_iff`,
  `Fourier.isRelativelyDense_iff_exists_pos`, `Fourier.isRelativelyDense_iff_closedBall`,
  `Fourier.IsRelativelyDense.exists_pos`, `Fourier.IsRelativelyDense.nonempty`,
  `Fourier.IsRelativelyDense.mono`, `Fourier.isRelativelyDense_univ`,
  `Fourier.not_isRelativelyDense_empty`, `Fourier.isRelativelyDense_iff_norm`,
  `Fourier.IsRelativelyDense.neg`, `Fourier.IsRelativelyDense.image_add_right`,
  `Fourier.IsRelativelyDense.of_add_right`, `Fourier.isRelativelyDense_image_add_right_iff`,
  `Fourier.isRelativelyDense_preimage_add_right_iff`, `Fourier.isRelativelyDense_vadd_iff`.
* **Bohr almost periodic functions** (`Fourier.IsBohrAlmostPeriodic`):
  `Fourier.IsBohrAlmostPeriodic`, `Fourier.isBohrAlmostPeriodic_def`,
  `Fourier.isBohrAlmostPeriodic_iff`, `Fourier.isBohrAlmostPeriodic_iff_le`,
  `Fourier.IsBohrAlmostPeriodic.continuous`, `Fourier.IsBohrAlmostPeriodic.congr`,
  `Fourier.isBohrAlmostPeriodic_const`, `Fourier.IsBohrAlmostPeriodic.isBounded_range`,
  `Fourier.IsBohrAlmostPeriodic.exists_bound`, `Fourier.IsBohrAlmostPeriodic.uniformContinuous`,
  `Fourier.isBohrAlmostPeriodic_of_tendstoUniformly`,
  `Fourier.IsBohrAlmostPeriodic.toBoundedContinuousFunction`,
  `Fourier.translateMap`, `Fourier.translateMap_def`, `Fourier.translateMap_apply`,
  `Fourier.translateMap_zero`, `Fourier.translateMap_add`.
* **Bochner's theorem**:
  `Fourier.IsBohrAlmostPeriodic.totallyBounded_translates`,
  `Fourier.isBohrAlmostPeriodic_of_totallyBounded_translates`,
  `Fourier.isBohrAlmostPeriodic_iff_totallyBounded_translates`,
  `Fourier.isBohrAlmostPeriodic_iff_isCompact_closure_translates`.
* **Simultaneous almost periods, algebraic closure, characters, and exponential series**:
  `Fourier.isBohrAlmostPeriodic_pi`, `Fourier.isBohrAlmostPeriodic_prod`,
  `Fourier.isRelativelyDense_iInter_almostPeriods`,
  `Fourier.isRelativelyDense_finset_almostPeriods`,
  `Fourier.isRelativelyDense_pair_almostPeriods`,
  `Fourier.IsBohrAlmostPeriodic.comp_uniformContinuous`,
  `Fourier.IsBohrAlmostPeriodic.comp_continuous`,
  `Fourier.IsBohrAlmostPeriodic.comp_add_right`, `Fourier.IsBohrAlmostPeriodic.comp_neg`,
  `Fourier.IsBohrAlmostPeriodic.neg`, `Fourier.IsBohrAlmostPeriodic.smul`,
  `Fourier.IsBohrAlmostPeriodic.norm`, `Fourier.IsBohrAlmostPeriodic.re`,
  `Fourier.IsBohrAlmostPeriodic.im`, `Fourier.IsBohrAlmostPeriodic.conj`,
  `Fourier.IsBohrAlmostPeriodic.add`, `Fourier.IsBohrAlmostPeriodic.sub`,
  `Fourier.IsBohrAlmostPeriodic.mul`, `Fourier.IsBohrAlmostPeriodic.finset_sum`,
  `Fourier.IsBohrAlmostPeriodic.finset_prod`,
  `Fourier.IsBohrAlmostPeriodic.tsum_of_summable_norm`,
  `Fourier.isBohrAlmostPeriodic_of_periodic`,
  `Fourier.isBohrAlmostPeriodic_addChar`, `Fourier.isBohrAlmostPeriodic_fourierChar_comp`,
  `Fourier.isBohrAlmostPeriodic_fourierChar_inner`, `Fourier.isBohrAlmostPeriodic_cexp_inner`,
  `Fourier.isBohrAlmostPeriodic_cos_inner`, `Fourier.isBohrAlmostPeriodic_sin_inner`,
  `Fourier.isBohrAlmostPeriodic_cos_mul`, `Fourier.isBohrAlmostPeriodic_sin_mul`,
  `Fourier.isBohrAlmostPeriodic_finset_sum_fourierChar`,
  `Fourier.isBohrAlmostPeriodic_finset_sum_cexp`,
  `Fourier.isBohrAlmostPeriodic_tsum_fourierChar`,
  `Fourier.isBohrAlmostPeriodic_tsum_cexp`,
  `Fourier.eq_zero_of_isBohrAlmostPeriodic_of_tendsto_cocompact`.
* **Concrete nontrivial positive and negative witnesses**:
  `Fourier.isBohrAlmostPeriodic_cos_add_cos_sqrt_two`,
  `Fourier.not_periodic_cos_add_cos_sqrt_two`,
  `Fourier.isBohrAlmostPeriodic_euclidean_two_modes`,
  `Fourier.not_isBohrAlmostPeriodic_id`,
  `Fourier.not_isBohrAlmostPeriodic_exp_neg_sq`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped BigOperators BoundedContinuousFunction Pointwise RealInnerProductSpace

namespace Fourier

/-! ### 1. Relative density in pseudometric and seminormed additive groups -/

section RelativelyDense

variable {E : Type*}

/-- A subset `S` of a pseudometric space `E` is *relatively dense* if there exists a radius
`R : ℝ` such that every open ball `Metric.ball b R` meets `S`. -/
def IsRelativelyDense [PseudoMetricSpace E] (S : Set E) : Prop :=
  ∃ R : ℝ, ∀ b : E, (S ∩ Metric.ball b R).Nonempty

/-- Definitional unfolding of `Fourier.IsRelativelyDense`. -/
theorem isRelativelyDense_def [PseudoMetricSpace E] (S : Set E) :
    IsRelativelyDense S = ∃ R : ℝ, ∀ b : E, (S ∩ Metric.ball b R).Nonempty := rfl

/-- Characterization of `Fourier.IsRelativelyDense`. -/
@[grind =]
theorem isRelativelyDense_iff [PseudoMetricSpace E] {S : Set E} :
    IsRelativelyDense S ↔ ∃ R : ℝ, ∀ b : E, (S ∩ Metric.ball b R).Nonempty := Iff.rfl

/-- A relatively dense set admits a strictly positive covering radius. -/
theorem IsRelativelyDense.exists_pos [PseudoMetricSpace E] {S : Set E}
    (hS : IsRelativelyDense S) :
    ∃ R > 0, ∀ b : E, (S ∩ Metric.ball b R).Nonempty := by
  obtain ⟨R, hR⟩ := hS
  exact ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right R 1), fun b ↦
    (hR b).mono (inter_subset_inter_right S (Metric.ball_subset_ball (le_max_left R 1)))⟩

theorem isRelativelyDense_iff_exists_pos [PseudoMetricSpace E] {S : Set E} :
    IsRelativelyDense S ↔ ∃ R > 0, ∀ b : E, (S ∩ Metric.ball b R).Nonempty :=
  ⟨IsRelativelyDense.exists_pos, fun ⟨R, _, hR⟩ ↦ ⟨R, hR⟩⟩

/-- Relative density is equivalently formulated with closed balls. -/
theorem isRelativelyDense_iff_closedBall [PseudoMetricSpace E] {S : Set E} :
    IsRelativelyDense S ↔ ∃ R : ℝ, ∀ b : E, (S ∩ Metric.closedBall b R).Nonempty :=
  ⟨fun ⟨R, hR⟩ ↦ ⟨R, fun b ↦
      (hR b).mono (inter_subset_inter_right S Metric.ball_subset_closedBall)⟩,
   fun ⟨R, hR⟩ ↦ ⟨R + 1, fun b ↦
      (hR b).mono (inter_subset_inter_right S (Metric.closedBall_subset_ball (by linarith)))⟩⟩

/-- Every relatively dense subset of a nonempty pseudometric space is nonempty. -/
theorem IsRelativelyDense.nonempty [PseudoMetricSpace E] [Nonempty E] {S : Set E}
    (hS : IsRelativelyDense S) : S.Nonempty := by
  obtain ⟨b⟩ := ‹Nonempty E›
  obtain ⟨R, hR⟩ := hS
  obtain ⟨x, hxS, -⟩ := hR b
  exact ⟨x, hxS⟩

/-- Relative density is upward closed under set inclusion. -/
theorem IsRelativelyDense.mono [PseudoMetricSpace E] {S T : Set E}
    (hS : IsRelativelyDense S) (hST : S ⊆ T) : IsRelativelyDense T := by
  obtain ⟨R, hR⟩ := hS
  exact ⟨R, fun b ↦ (hR b).mono (inter_subset_inter_left _ hST)⟩

@[simp]
theorem isRelativelyDense_univ [PseudoMetricSpace E] :
    IsRelativelyDense (Set.univ : Set E) :=
  ⟨1, fun b ↦ ⟨b, trivial, Metric.mem_ball_self zero_lt_one⟩⟩

@[simp]
theorem not_isRelativelyDense_empty [PseudoMetricSpace E] [Nonempty E] :
    ¬ IsRelativelyDense (∅ : Set E) :=
  fun h ↦ by simpa using h.nonempty

/-- Norm characterization of relative density in a seminormed additive commutative group. -/
theorem isRelativelyDense_iff_norm [SeminormedAddCommGroup E] {S : Set E} :
    IsRelativelyDense S ↔ ∃ R > 0, ∀ b : E, ∃ τ ∈ S, ‖τ - b‖ < R := by
  rw [isRelativelyDense_iff_exists_pos]
  simp only [Set.Nonempty, mem_inter_iff, Metric.mem_ball, dist_eq_norm]

/-- Relative density is preserved under negation in a seminormed additive commutative group. -/
theorem IsRelativelyDense.neg [SeminormedAddCommGroup E] {S : Set E}
    (hS : IsRelativelyDense S) : IsRelativelyDense (-S) := by
  obtain ⟨R, hR⟩ := hS
  refine ⟨R, fun b ↦ ?_⟩
  obtain ⟨τ, hτS, hτB⟩ := hR (-b)
  refine ⟨-τ, by simpa using hτS, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hτB ⊢
  have hnorm : ‖-τ - b‖ = ‖τ - (-b)‖ := by rw [← norm_neg]; congr 1; abel
  rwa [hnorm]

/-- Right-translation preserves relative density. -/
theorem IsRelativelyDense.image_add_right [SeminormedAddCommGroup E] {S : Set E}
    (hS : IsRelativelyDense S) (a : E) : IsRelativelyDense ((· + a) '' S) := by
  obtain ⟨R, hR⟩ := hS
  refine ⟨R, fun b ↦ ?_⟩
  obtain ⟨τ, hτS, hτB⟩ := hR (b - a)
  refine ⟨τ + a, ⟨τ, hτS, rfl⟩, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hτB ⊢
  rwa [show τ + a - b = τ - (b - a) by abel]

/-- Relative density is reflected by right-translation. -/
theorem IsRelativelyDense.of_add_right [SeminormedAddCommGroup E] {S : Set E} {a : E}
    (hS : IsRelativelyDense ((· + a) '' S)) : IsRelativelyDense S := by
  have h := hS.image_add_right (-a)
  have hset : (· + -a) '' ((· + a) '' S) = S := by
    ext x; simp only [mem_image, exists_exists_and_eq_and, add_neg_cancel_right, exists_eq_right]
  rwa [hset] at h

/-- Right-translation invariance of relative density (image form). -/
theorem isRelativelyDense_image_add_right_iff [SeminormedAddCommGroup E] (S : Set E) (a : E) :
    IsRelativelyDense ((· + a) '' S) ↔ IsRelativelyDense S :=
  ⟨IsRelativelyDense.of_add_right, fun h ↦ h.image_add_right a⟩

/-- Right-translation invariance of relative density (preimage form). -/
theorem isRelativelyDense_preimage_add_right_iff [SeminormedAddCommGroup E] (S : Set E) (a : E) :
    IsRelativelyDense ((· + a) ⁻¹' S) ↔ IsRelativelyDense S := by
  have hset : (· + a) ⁻¹' S = (· + (-a)) '' S := by
    ext x
    exact ⟨fun hx ↦ ⟨x + a, hx, by simp [add_assoc]⟩,
      fun ⟨y, hy, h⟩ ↦ by subst h; simpa [add_assoc] using hy⟩
  rw [hset, isRelativelyDense_image_add_right_iff]

/-- Pointwise translation invariance of relative density (`a +ᵥ S`). -/
theorem isRelativelyDense_vadd_iff [SeminormedAddCommGroup E] (a : E) (S : Set E) :
    IsRelativelyDense (a +ᵥ S) ↔ IsRelativelyDense S := by
  have hset : a +ᵥ S = (· + a) '' S := by
    ext x; simp only [Set.mem_vadd_set, mem_image, vadd_eq_add, add_comm]
  rw [hset, isRelativelyDense_image_add_right_iff]

end RelativelyDense

/-! ### 2. Bohr almost periodic functions and fundamental properties -/

section Basic

variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

/-- A function `f : E → F` is *Bohr almost periodic* if it is continuous and, for every `ε > 0`,
its set of `ε`-almost periods `{τ : E | ∀ x : E, ‖f (x + τ) - f x‖ < ε}` is relatively dense
in `E`. -/
def IsBohrAlmostPeriodic (f : E → F) : Prop :=
  Continuous f ∧ ∀ ε > 0, IsRelativelyDense {τ : E | ∀ x : E, ‖f (x + τ) - f x‖ < ε}

/-- Definitional unfolding of `Fourier.IsBohrAlmostPeriodic`. -/
theorem isBohrAlmostPeriodic_def (f : E → F) :
    IsBohrAlmostPeriodic f =
      (Continuous f ∧ ∀ ε > 0, IsRelativelyDense {τ : E | ∀ x : E, ‖f (x + τ) - f x‖ < ε}) := rfl

/-- Characterization of `Fourier.IsBohrAlmostPeriodic`. -/
@[grind =]
theorem isBohrAlmostPeriodic_iff {f : E → F} :
    IsBohrAlmostPeriodic f ↔
      Continuous f ∧ ∀ ε > 0, IsRelativelyDense {τ : E | ∀ x : E, ‖f (x + τ) - f x‖ < ε} :=
  Iff.rfl

/-- Equivalent non-strict (`≤ ε`) characterization of Bohr almost periodicity. -/
theorem isBohrAlmostPeriodic_iff_le {f : E → F} :
    IsBohrAlmostPeriodic f ↔
      Continuous f ∧ ∀ ε > 0, IsRelativelyDense {τ : E | ∀ x : E, ‖f (x + τ) - f x‖ ≤ ε} :=
  ⟨fun ⟨hc, hp⟩ ↦ ⟨hc, fun ε hε ↦ (hp ε hε).mono fun _ hτ x ↦ (hτ x).le⟩,
   fun ⟨hc, hp⟩ ↦ ⟨hc, fun ε hε ↦
      (hp (ε / 2) (half_pos hε)).mono fun _ hτ x ↦ lt_of_le_of_lt (hτ x) (half_lt_self hε)⟩⟩

/-- Every Bohr almost periodic function is continuous. -/
theorem IsBohrAlmostPeriodic.continuous {f : E → F} (hf : IsBohrAlmostPeriodic f) :
    Continuous f := hf.1

/-- Bohr almost periodicity transfers along pointwise equality. -/
theorem IsBohrAlmostPeriodic.congr {f g : E → F} (hf : IsBohrAlmostPeriodic f)
    (h : ∀ x : E, f x = g x) : IsBohrAlmostPeriodic g :=
  (funext h) ▸ hf

/-- Constant functions are Bohr almost periodic. -/
@[simp]
theorem isBohrAlmostPeriodic_const (c : F) : IsBohrAlmostPeriodic (fun _ : E ↦ c) :=
  ⟨continuous_const, fun _ hε ↦ by simp [hε]⟩

/-- Every Bohr almost periodic function on a proper space has bounded range. -/
theorem IsBohrAlmostPeriodic.isBounded_range [ProperSpace E] {f : E → F}
    (hf : IsBohrAlmostPeriodic f) : Bornology.IsBounded (range f) := by
  obtain ⟨R, _, hR⟩ := (hf.2 1 zero_lt_one).exists_pos
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
    ((isCompact_closedBall (0 : E) R).image hf.continuous).isBounded
  refine isBounded_iff_forall_norm_le.mpr ⟨M + 1, ?_⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨τ, hτper, hτB⟩ := hR (-x)
  have hxτ : x + τ ∈ Metric.closedBall (0 : E) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at hτB
    rw [show x + τ = τ - (-x) by abel]
    exact hτB.le
  have hfxτ : ‖f (x + τ)‖ ≤ M := hM (f (x + τ)) ⟨x + τ, hxτ, rfl⟩
  have htri : ‖f x‖ ≤ ‖f (x + τ)‖ + ‖f (x + τ) - f x‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le (f (x + τ)) (f (x + τ) - f x)
  exact htri.trans (add_le_add hfxτ (hτper x).le)

/-- Every Bohr almost periodic function on a proper space is uniformly continuous. -/
theorem IsBohrAlmostPeriodic.uniformContinuous [ProperSpace E] {f : E → F}
    (hf : IsBohrAlmostPeriodic f) : UniformContinuous f := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨R, _, hR⟩ := (hf.2 (ε / 3) (by positivity)).exists_pos
  have huc : UniformContinuousOn f (Metric.closedBall (0 : E) (R + 1)) :=
    (isCompact_closedBall (0 : E) (R + 1)).uniformContinuousOn_of_continuous
      hf.continuous.continuousOn
  obtain ⟨δ₀, hδ₀pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 3) (by positivity)
  refine ⟨min δ₀ 1, lt_min hδ₀pos zero_lt_one, fun {x y} hxy ↦ ?_⟩
  have hxyδ : dist x y < δ₀ := lt_of_lt_of_le hxy (min_le_left _ _)
  have hxy1 : dist x y < 1 := lt_of_lt_of_le hxy (min_le_right _ _)
  obtain ⟨τ, hτper, hτB⟩ := hR (-x)
  have hτ_dist : dist (x + τ) 0 < R := by
    rw [dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at hτB
    rwa [show x + τ = τ - (-x) by abel]
  have hxτ_mem : x + τ ∈ Metric.closedBall (0 : E) (R + 1) := by
    rw [Metric.mem_closedBall]; linarith
  have hyτ_mem : y + τ ∈ Metric.closedBall (0 : E) (R + 1) := by
    rw [Metric.mem_closedBall]
    have hstep : dist (y + τ) (x + τ) = dist x y := by
      rw [dist_comm, dist_eq_norm, dist_eq_norm]; congr 1; abel
    linarith [dist_triangle (y + τ) (x + τ) 0]
  have hshift : dist (x + τ) (y + τ) < δ₀ := by
    rwa [show dist (x + τ) (y + τ) = dist x y by rw [dist_eq_norm, dist_eq_norm]; congr 1; abel]
  have hmid : dist (f (x + τ)) (f (y + τ)) < ε / 3 := hδ₀ (x + τ) hxτ_mem (y + τ) hyτ_mem hshift
  have h1 : dist (f x) (f (x + τ)) < ε / 3 := by rw [dist_comm, dist_eq_norm]; exact hτper x
  have h2 : dist (f (y + τ)) (f y) < ε / 3 := by rw [dist_eq_norm]; exact hτper y
  linarith [dist_triangle (f x) (f (x + τ)) (f (y + τ)), dist_triangle (f x) (f (y + τ)) (f y)]

/-- A uniform limit of Bohr almost periodic functions is Bohr almost periodic. -/
theorem isBohrAlmostPeriodic_of_tendstoUniformly {ι : Type*} {l : Filter ι} [l.NeBot]
    {g : ι → E → F} {f : E → F} (hlim : TendstoUniformly g f l)
    (hg : ∀ᶠ n in l, IsBohrAlmostPeriodic (g n)) : IsBohrAlmostPeriodic f := by
  refine ⟨hlim.continuous (hg.mono fun _ h ↦ h.continuous).frequently, fun ε hε ↦ ?_⟩
  obtain ⟨n, hgn, hdist⟩ :=
    (hg.and (Metric.tendstoUniformly_iff.mp hlim (ε / 3) (by positivity))).exists
  refine (hgn.2 (ε / 3) (by positivity)).mono fun τ hτ x ↦ ?_
  have h1 : dist (f (x + τ)) (g n (x + τ)) < ε / 3 := hdist (x + τ)
  have h2 : dist (g n (x + τ)) (g n x) < ε / 3 := by rw [dist_eq_norm]; exact hτ x
  have h3 : dist (g n x) (f x) < ε / 3 := by rw [dist_comm]; exact hdist x
  rw [← dist_eq_norm]
  linarith [dist_triangle (f (x + τ)) (g n (x + τ)) (g n x),
    dist_triangle (f (x + τ)) (g n x) (f x)]

/-- Canonical promotion of a Bohr almost periodic function on a proper space to a bounded
continuous function `E →ᵇ F`. -/
def IsBohrAlmostPeriodic.toBoundedContinuousFunction [ProperSpace E] {f : E → F}
    (hf : IsBohrAlmostPeriodic f) : E →ᵇ F :=
  ⟨⟨f, hf.continuous⟩, Metric.isBounded_range_iff.mp hf.isBounded_range⟩

@[simp, grind =]
theorem IsBohrAlmostPeriodic.coe_toBoundedContinuousFunction [ProperSpace E] {f : E → F}
    (hf : IsBohrAlmostPeriodic f) :
    (hf.toBoundedContinuousFunction : E → F) = f := rfl

/-- Every Bohr almost periodic function on a proper space satisfies a uniform nonnegative norm
bound `‖f x‖ ≤ M`. -/
theorem IsBohrAlmostPeriodic.exists_bound [ProperSpace E] {f : E → F}
    (hf : IsBohrAlmostPeriodic f) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : E, ‖f x‖ ≤ M :=
  ⟨‖hf.toBoundedContinuousFunction‖, norm_nonneg _,
    fun x ↦ hf.toBoundedContinuousFunction.norm_coe_le_norm x⟩

end Basic

/-! ### 3. Translation operator and Bochner's precompactness theorem -/

section Bochner

/-- Right-translation map `τ ↦ (x ↦ f (x + τ))` sending `E` into the bounded continuous function
space `E →ᵇ F`. -/
def translateMap {E F : Type*} [TopologicalSpace E] [Add E] [ContinuousAdd E]
    [PseudoMetricSpace F] (f : E →ᵇ F) (τ : E) : E →ᵇ F :=
  f.compContinuous ⟨(· + τ), continuous_id.add continuous_const⟩

/-- Definitional unfolding of `Fourier.translateMap`. -/
theorem translateMap_def {E F : Type*} [TopologicalSpace E] [Add E] [ContinuousAdd E]
    [PseudoMetricSpace F] (f : E →ᵇ F) (τ : E) :
    translateMap f τ = f.compContinuous ⟨(· + τ), continuous_id.add continuous_const⟩ := rfl

@[simp, grind =]
theorem translateMap_apply {E F : Type*} [TopologicalSpace E] [Add E] [ContinuousAdd E]
    [PseudoMetricSpace F] (f : E →ᵇ F) (τ x : E) :
    translateMap f τ x = f (x + τ) := rfl

@[simp]
theorem translateMap_zero {E F : Type*} [TopologicalSpace E] [AddMonoid E] [ContinuousAdd E]
    [PseudoMetricSpace F] (f : E →ᵇ F) :
    translateMap f 0 = f := by
  ext x; simp [translateMap_apply]

theorem translateMap_add {E F : Type*} [TopologicalSpace E] [AddSemigroup E] [ContinuousAdd E]
    [PseudoMetricSpace F] (f : E →ᵇ F) (τ₁ τ₂ : E) :
    translateMap f (τ₁ + τ₂) = translateMap (translateMap f τ₂) τ₁ := by
  ext x; simp [translateMap_apply, add_assoc]

variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

/-- **Bochner's theorem (forward direction).** If `f : E →ᵇ F` is Bohr almost periodic on a proper
space `E`, then the set of its translates `Set.range (translateMap f)` is totally bounded in
`E →ᵇ F`. -/
theorem IsBohrAlmostPeriodic.totallyBounded_translates [ProperSpace E] {f : E →ᵇ F}
    (hf : IsBohrAlmostPeriodic (f : E → F)) :
    TotallyBounded (range (translateMap f)) := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.mp hf.uniformContinuous (ε / 3)
    (by positivity)
  obtain ⟨R, _, hR⟩ := (hf.2 (ε / 3) (by positivity)).exists_pos
  obtain ⟨C, hCfin, hCcov⟩ :=
    Metric.totallyBounded_iff.mp (isCompact_closedBall (0 : E) R).totallyBounded δ hδpos
  refine ⟨translateMap f '' C, hCfin.image _, ?_⟩
  rintro _ ⟨t, rfl⟩
  obtain ⟨τ, hτper, hτB⟩ := hR (-t)
  have htτ_mem : t + τ ∈ Metric.closedBall (0 : E) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at hτB
    rw [show t + τ = τ - (-t) by abel]
    exact hτB.le
  have hcov := hCcov htτ_mem
  simp only [mem_iUnion, Metric.mem_ball] at hcov ⊢
  obtain ⟨c, hcC, hct⟩ := hcov
  refine ⟨translateMap f c, ⟨c, hcC, rfl⟩, ?_⟩
  have hle : dist (translateMap f t) (translateMap f c) ≤ 2 * ε / 3 := by
    refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun x ↦ ?_
    change dist (f (x + t)) (f (x + c)) ≤ 2 * ε / 3
    have h1 : dist (f (x + t)) (f (x + t + τ)) < ε / 3 := by
      rw [dist_comm, dist_eq_norm]; exact hτper (x + t)
    have h2 : dist (f (x + t + τ)) (f (x + c)) < ε / 3 := hδ <| by
      rwa [show dist (x + t + τ) (x + c) = dist (t + τ) c by
        rw [dist_eq_norm, dist_eq_norm]; congr 1; abel]
    linarith [dist_triangle (f (x + t)) (f (x + t + τ)) (f (x + c))]
  linarith

/-- **Bochner's theorem (converse direction).** If `f : E →ᵇ F` has a totally bounded set of
translates in `E →ᵇ F`, then `f` is Bohr almost periodic. -/
theorem isBohrAlmostPeriodic_of_totallyBounded_translates {f : E →ᵇ F}
    (h : TotallyBounded (range (translateMap f))) :
    IsBohrAlmostPeriodic (f : E → F) := by
  refine ⟨f.continuous, fun ε hε ↦ ?_⟩
  obtain ⟨T, hTsub, hTfin, hTcov⟩ := Metric.finite_approx_of_totallyBounded h ε hε
  classical
  let pick : (E →ᵇ F) → E := fun g ↦
    if hg : g ∈ range (translateMap f) then Classical.choose hg else 0
  have hpick : ∀ g ∈ T, translateMap f (pick g) = g := fun g hg ↦ by
    have hmem : g ∈ range (translateMap f) := hTsub hg
    simp only [pick, hmem, ↓reduceDIte]
    exact Classical.choose_spec hmem
  obtain ⟨M, hM⟩ := (hTfin.image (fun g ↦ ‖pick g‖)).bddAbove
  refine ⟨M + 1, fun b ↦ ?_⟩
  have hmem : translateMap f (-b) ∈ ⋃ g ∈ T, Metric.ball g ε := hTcov ⟨-b, rfl⟩
  simp only [mem_iUnion, Metric.mem_ball] at hmem
  obtain ⟨g, hgT, hgb⟩ := hmem
  refine ⟨b + pick g, fun x ↦ ?_, ?_⟩
  · have hdist : dist (translateMap f (pick g)) (translateMap f (-b)) < ε := by
      rw [hpick g hgT, dist_comm]; exact hgb
    have hpt := (BoundedContinuousFunction.dist_coe_le_dist (x + b)).trans_lt hdist
    have h1 : translateMap f (pick g) (x + b) = f (x + (b + pick g)) := by
      simp [translateMap_apply, add_assoc]
    have h2 : translateMap f (-b) (x + b) = f x := by simp [translateMap_apply]
    rwa [h1, h2, dist_eq_norm] at hpt
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    linarith [show ‖pick g‖ ≤ M from hM ⟨g, hgT, rfl⟩]

/-- **Bochner's theorem (total-boundedness form).** On a proper space `E`, a bounded continuous
function `f : E →ᵇ F` is Bohr almost periodic if and only if its set of translates
`Set.range (translateMap f)` is totally bounded in `E →ᵇ F`. -/
theorem isBohrAlmostPeriodic_iff_totallyBounded_translates [ProperSpace E] (f : E →ᵇ F) :
    IsBohrAlmostPeriodic (f : E → F) ↔ TotallyBounded (range (translateMap f)) :=
  ⟨IsBohrAlmostPeriodic.totallyBounded_translates,
    isBohrAlmostPeriodic_of_totallyBounded_translates⟩

/-- **Bochner's theorem (precompactness form).** On a proper space `E` with complete codomain `F`,
a bounded continuous function `f : E →ᵇ F` is Bohr almost periodic if and only if the closure of
its set of translates is compact in `E →ᵇ F`. -/
theorem isBohrAlmostPeriodic_iff_isCompact_closure_translates [ProperSpace E] [CompleteSpace F]
    (f : E →ᵇ F) :
    IsBohrAlmostPeriodic (f : E → F) ↔ IsCompact (closure (range (translateMap f))) := by
  rw [isBohrAlmostPeriodic_iff_totallyBounded_translates]
  exact ⟨fun h ↦ h.closure.isCompact_of_isClosed isClosed_closure,
    fun h ↦ totallyBounded_closure.mp h.totallyBounded⟩

end Bochner

/-! ### 4. Simultaneous almost periods and algebraic closure -/

section Closure

variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

private def bcfPiMap {ι : Type*} [Fintype ι] (h : E →ᵇ (ι → F)) (i : ι) : E →ᵇ F :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ h x i)
    ((continuous_apply i).comp h.continuous) ‖h‖
    (fun x ↦ (norm_le_pi_norm (h x) i).trans (h.norm_coe_le_norm x))

private lemma isometry_bcfPiMap {ι : Type*} [Fintype ι] :
    Isometry (bcfPiMap (E := E) (F := F) (ι := ι)) := by
  refine Isometry.of_dist_eq fun h₁ h₂ ↦ le_antisymm ?_ ?_
  · refine (dist_pi_le_iff dist_nonneg).mpr fun i ↦
      (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun x ↦ ?_
    exact (dist_le_pi_dist (h₁ x) (h₂ x) i).trans (BoundedContinuousFunction.dist_coe_le_dist x)
  · refine (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun x ↦
      (dist_pi_le_iff dist_nonneg).mpr fun i ↦ ?_
    exact (BoundedContinuousFunction.dist_coe_le_dist (f := bcfPiMap h₁ i)
      (g := bcfPiMap h₂ i) x).trans (dist_le_pi_dist (bcfPiMap h₁) (bcfPiMap h₂) i)

private lemma totallyBounded_set_pi_univ {ι α : Type*} [Finite ι] [PseudoMetricSpace α]
    {S : ι → Set α} (hS : ∀ i, TotallyBounded (S i)) :
    TotallyBounded (Set.univ.pi S) := by
  have := Fintype.ofFinite ι
  rw [Metric.totallyBounded_iff]
  intro ε hε
  choose T hTfin hTcov using fun i ↦ Metric.totallyBounded_iff.mp (hS i) ε hε
  refine ⟨{u : ι → α | ∀ i, u i ∈ T i}, Set.Finite.pi' hTfin, fun v hv ↦ ?_⟩
  have hpick : ∀ i, ∃ y ∈ T i, dist (v i) y < ε := fun i ↦ by
    simpa only [mem_iUnion, Metric.mem_ball, exists_prop] using hTcov i (hv i trivial)
  choose u huT hudist using hpick
  simp only [mem_iUnion, Metric.mem_ball, exists_prop]
  exact ⟨u, huT, (dist_pi_lt_iff hε).mpr hudist⟩

/-- Bundling a finite family of Bohr almost periodic functions yields a Bohr almost periodic
function into the finite product space `ι → F`. -/
theorem isBohrAlmostPeriodic_pi [ProperSpace E] {ι : Type*} [Fintype ι]
    {f : ι → E → F} (hf : ∀ i, IsBohrAlmostPeriodic (f i)) :
    IsBohrAlmostPeriodic (fun x i ↦ f i x) := by
  let g : ι → (E →ᵇ F) := fun i ↦ (hf i).toBoundedContinuousFunction
  have htb : ∀ i, TotallyBounded (range (translateMap (g i))) := fun i ↦
    IsBohrAlmostPeriodic.totallyBounded_translates (f := g i) (hf i)
  let G : E →ᵇ (ι → F) :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x i ↦ f i x)
      (continuous_pi fun i ↦ (hf i).continuous) (∑ i : ι, ‖g i‖) fun x ↦
        (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)).mpr fun i ↦
          ((g i).norm_coe_le_norm x).trans
            (Finset.single_le_sum (fun j _ ↦ norm_nonneg (g j)) (Finset.mem_univ i))
  have hsub : range (translateMap G) ⊆
      bcfPiMap ⁻¹' (Set.univ.pi fun i ↦ range (translateMap (g i))) := by
    rintro _ ⟨τ, rfl⟩ i _
    exact ⟨τ, by ext x; rfl⟩
  exact isBohrAlmostPeriodic_of_totallyBounded_translates
    ((totallyBounded_preimage isometry_bcfPiMap.isUniformInducing
      (totallyBounded_set_pi_univ htb)).subset hsub)

/-- **Simultaneous almost-period theorem (finite index type).** Any finite family of Bohr almost
periodic functions on a proper space `E` shares a relatively dense set of simultaneous `ε`-almost
periods for every `ε > 0`. -/
theorem isRelativelyDense_iInter_almostPeriods [ProperSpace E] {ι : Type*} [Finite ι]
    {f : ι → E → F} (hf : ∀ i, IsBohrAlmostPeriodic (f i)) {ε : ℝ} (hε : 0 < ε) :
    IsRelativelyDense {τ : E | ∀ i : ι, ∀ x : E, ‖f i (x + τ) - f i x‖ < ε} := by
  have := Fintype.ofFinite ι
  refine ((isBohrAlmostPeriodic_pi hf).2 ε hε).mono fun τ hτ i x ↦ ?_
  simpa using (pi_norm_lt_iff hε).mp (hτ x) i

/-- **Simultaneous almost-period theorem (`Finset` form).** Any `Finset`-indexed family of Bohr
almost periodic functions on a proper space `E` shares a relatively dense set of simultaneous
`ε`-almost periods for every `ε > 0`. -/
theorem isRelativelyDense_finset_almostPeriods [ProperSpace E] {ι : Type*}
    (s : Finset ι) {f : ι → E → F} (hf : ∀ i ∈ s, IsBohrAlmostPeriodic (f i))
    {ε : ℝ} (hε : 0 < ε) :
    IsRelativelyDense {τ : E | ∀ i ∈ s, ∀ x : E, ‖f i (x + τ) - f i x‖ < ε} :=
  (isRelativelyDense_iInter_almostPeriods (f := fun i : s ↦ f i.1) (fun i ↦ hf i.1 i.2) hε).mono
    fun _ hτ i hi x ↦ hτ ⟨i, hi⟩ x

private def bcfProdMap {F₁ F₂ : Type*} [SeminormedAddCommGroup F₁] [SeminormedAddCommGroup F₂]
    (h : E →ᵇ (F₁ × F₂)) : (E →ᵇ F₁) × (E →ᵇ F₂) :=
  (BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ (h x).1)
      (continuous_fst.comp h.continuous) ‖h‖
      (fun x ↦ (le_max_left _ _).trans (h.norm_coe_le_norm x)),
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ (h x).2)
      (continuous_snd.comp h.continuous) ‖h‖
      (fun x ↦ (le_max_right _ _).trans (h.norm_coe_le_norm x)))

private lemma isometry_bcfProdMap {F₁ F₂ : Type*}
    [SeminormedAddCommGroup F₁] [SeminormedAddCommGroup F₂] :
    Isometry (bcfProdMap (E := E) (F₁ := F₁) (F₂ := F₂)) := by
  refine Isometry.of_dist_eq fun h₁ h₂ ↦ le_antisymm ?_ ?_
  · rw [Prod.dist_eq]
    refine max_le ?_ ?_
    · refine (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun x ↦ ?_
      have hx : dist (h₁ x) (h₂ x) ≤ dist h₁ h₂ := BoundedContinuousFunction.dist_coe_le_dist x
      rw [Prod.dist_eq] at hx; exact (le_max_left _ _).trans hx
    · refine (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun x ↦ ?_
      have hx : dist (h₁ x) (h₂ x) ≤ dist h₁ h₂ := BoundedContinuousFunction.dist_coe_le_dist x
      rw [Prod.dist_eq] at hx; exact (le_max_right _ _).trans hx
  · refine (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun x ↦ ?_
    change dist (h₁ x) (h₂ x) ≤ dist (bcfProdMap h₁) (bcfProdMap h₂)
    rw [Prod.dist_eq, Prod.dist_eq]
    exact max_le
      ((BoundedContinuousFunction.dist_coe_le_dist (f := (bcfProdMap h₁).1)
        (g := (bcfProdMap h₂).1) x).trans (le_max_left _ _))
      ((BoundedContinuousFunction.dist_coe_le_dist (f := (bcfProdMap h₁).2)
        (g := (bcfProdMap h₂).2) x).trans (le_max_right _ _))

private lemma totallyBounded_prod_set {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {s : Set α} {t : Set β} (hs : TotallyBounded s) (ht : TotallyBounded t) :
    TotallyBounded (s ×ˢ t) := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨u, hufin, hucov⟩ := Metric.totallyBounded_iff.mp hs ε hε
  obtain ⟨v, hvfin, hvcov⟩ := Metric.totallyBounded_iff.mp ht ε hε
  refine ⟨u ×ˢ v, hufin.prod hvfin, fun p hp ↦ ?_⟩
  have h1 := hucov hp.1
  have h2 := hvcov hp.2
  simp only [mem_iUnion, Metric.mem_ball] at h1 h2 ⊢
  obtain ⟨a, hau, ha⟩ := h1
  obtain ⟨b, hbv, hb⟩ := h2
  exact ⟨(a, b), ⟨hau, hbv⟩, max_lt ha hb⟩

/-- Pairing two Bohr almost periodic functions (possibly into different codomains `F₁` and `F₂`)
yields a Bohr almost periodic function into `F₁ × F₂`. -/
theorem isBohrAlmostPeriodic_prod [ProperSpace E]
    {F₁ F₂ : Type*} [SeminormedAddCommGroup F₁] [SeminormedAddCommGroup F₂]
    {f : E → F₁} {g : E → F₂}
    (hf : IsBohrAlmostPeriodic f) (hg : IsBohrAlmostPeriodic g) :
    IsBohrAlmostPeriodic (fun x ↦ (f x, g x)) := by
  let f₀ : E →ᵇ F₁ := hf.toBoundedContinuousFunction
  let g₀ : E →ᵇ F₂ := hg.toBoundedContinuousFunction
  let H : E →ᵇ (F₁ × F₂) :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ (f x, g x))
      (hf.continuous.prodMk hg.continuous) (max ‖f₀‖ ‖g₀‖)
      (fun x ↦ max_le_max (f₀.norm_coe_le_norm x) (g₀.norm_coe_le_norm x))
  have hsub : range (translateMap H) ⊆
      bcfProdMap ⁻¹' (range (translateMap f₀) ×ˢ range (translateMap g₀)) := by
    rintro _ ⟨τ, rfl⟩
    exact ⟨⟨τ, by ext x; rfl⟩, ⟨τ, by ext x; rfl⟩⟩
  exact isBohrAlmostPeriodic_of_totallyBounded_translates
    ((totallyBounded_preimage isometry_bcfProdMap.isUniformInducing
      (totallyBounded_prod_set
        (IsBohrAlmostPeriodic.totallyBounded_translates (f := f₀) hf)
        (IsBohrAlmostPeriodic.totallyBounded_translates (f := g₀) hg))).subset hsub)

/-- Simultaneous almost periods for a pair of Bohr almost periodic functions (possibly into
different codomains). -/
theorem isRelativelyDense_pair_almostPeriods [ProperSpace E]
    {F₁ F₂ : Type*} [SeminormedAddCommGroup F₁] [SeminormedAddCommGroup F₂]
    {f : E → F₁} {g : E → F₂}
    (hf : IsBohrAlmostPeriodic f) (hg : IsBohrAlmostPeriodic g) {ε : ℝ} (hε : 0 < ε) :
    IsRelativelyDense
      {τ : E | (∀ x : E, ‖f (x + τ) - f x‖ < ε) ∧ (∀ x : E, ‖g (x + τ) - g x‖ < ε)} :=
  ((isBohrAlmostPeriodic_prod hf hg).2 ε hε).mono fun _ hτ ↦
    ⟨fun x ↦ lt_of_le_of_lt (le_max_left _ _) (hτ x),
     fun x ↦ lt_of_le_of_lt (le_max_right _ _) (hτ x)⟩

/-- Post-composition with a uniformly continuous map preserves Bohr almost periodicity. -/
theorem IsBohrAlmostPeriodic.comp_uniformContinuous {G : Type*} [SeminormedAddCommGroup G]
    {f : E → F} {φ : F → G} (hf : IsBohrAlmostPeriodic f) (hφ : UniformContinuous φ) :
    IsBohrAlmostPeriodic (φ ∘ f) := by
  refine ⟨hφ.continuous.comp hf.continuous, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.mp hφ ε hε
  refine (hf.2 δ hδpos).mono fun τ hτ x ↦ ?_
  rw [Function.comp_apply, Function.comp_apply, ← dist_eq_norm]
  exact hδ (by rw [dist_eq_norm]; exact hτ x)

/-- Post-composition with any continuous map preserves Bohr almost periodicity when both domain
`E` and intermediate codomain `F` are proper spaces. -/
theorem IsBohrAlmostPeriodic.comp_continuous [ProperSpace E] [ProperSpace F]
    {G : Type*} [SeminormedAddCommGroup G] {f : E → F} {φ : F → G}
    (hf : IsBohrAlmostPeriodic f) (hφ : Continuous φ) :
    IsBohrAlmostPeriodic (φ ∘ f) := by
  refine ⟨hφ.comp hf.continuous, fun ε hε ↦ ?_⟩
  have hK : IsCompact (closure (range f)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hf.isBounded_range.closure
  have huc : UniformContinuousOn φ (closure (range f)) :=
    hK.uniformContinuousOn_of_continuous hφ.continuousOn
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  refine (hf.2 δ hδpos).mono fun τ hτ x ↦ ?_
  rw [Function.comp_apply, Function.comp_apply, ← dist_eq_norm]
  exact hδ (f (x + τ)) (subset_closure ⟨x + τ, rfl⟩) (f x) (subset_closure ⟨x, rfl⟩)
    (by rw [dist_eq_norm]; exact hτ x)

/-- Right-translation of the argument preserves Bohr almost periodicity. -/
theorem IsBohrAlmostPeriodic.comp_add_right {f : E → F} (hf : IsBohrAlmostPeriodic f) (a : E) :
    IsBohrAlmostPeriodic (fun x ↦ f (x + a)) := by
  refine ⟨hf.continuous.comp (continuous_id.add continuous_const), fun ε hε ↦ ?_⟩
  refine (hf.2 ε hε).mono fun τ hτ x ↦ ?_
  dsimp only
  rw [show x + τ + a = (x + a) + τ by abel]
  exact hτ (x + a)

/-- Negating the argument preserves Bohr almost periodicity. -/
theorem IsBohrAlmostPeriodic.comp_neg {f : E → F} (hf : IsBohrAlmostPeriodic f) :
    IsBohrAlmostPeriodic (fun x ↦ f (-x)) := by
  refine ⟨hf.continuous.comp continuous_neg, fun ε hε ↦ ?_⟩
  refine (hf.2 ε hε).neg.mono fun τ hτ x ↦ ?_
  dsimp only
  have hneg : ∀ y : E, ‖f (y + (-τ)) - f y‖ < ε := by simpa using hτ
  rw [show -(x + τ) = (-x) + (-τ) by abel]
  exact hneg (-x)

/-- Pointwise negation preserves Bohr almost periodicity. -/
theorem IsBohrAlmostPeriodic.neg {f : E → F} (hf : IsBohrAlmostPeriodic f) :
    IsBohrAlmostPeriodic (-f) :=
  hf.comp_uniformContinuous uniformContinuous_neg

/-- Pointwise scalar multiplication preserves Bohr almost periodicity. -/
theorem IsBohrAlmostPeriodic.smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]
    {f : E → F} (hf : IsBohrAlmostPeriodic f) (c : 𝕜) :
    IsBohrAlmostPeriodic (fun x ↦ c • f x) := by
  refine ⟨continuous_const.smul hf.continuous, fun ε hε ↦ ?_⟩
  refine (hf.2 (ε / (‖c‖ + 1)) (by positivity)).mono fun τ hτ x ↦ ?_
  rw [← smul_sub]
  calc ‖c • (f (x + τ) - f x)‖
      ≤ ‖c‖ * ‖f (x + τ) - f x‖ := norm_smul_le c _
    _ ≤ ‖c‖ * (ε / (‖c‖ + 1)) := mul_le_mul_of_nonneg_left (hτ x).le (norm_nonneg c)
    _ < (‖c‖ + 1) * (ε / (‖c‖ + 1)) := by
        have : 0 < ε / (‖c‖ + 1) := by positivity
        linarith
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Pointwise norm preserves Bohr almost periodicity. -/
theorem IsBohrAlmostPeriodic.norm {f : E → F} (hf : IsBohrAlmostPeriodic f) :
    IsBohrAlmostPeriodic (fun x ↦ ‖f x‖) :=
  hf.comp_uniformContinuous uniformContinuous_norm

/-- Real part of a complex-valued Bohr almost periodic function is Bohr almost periodic. -/
theorem IsBohrAlmostPeriodic.re {f : E → ℂ} (hf : IsBohrAlmostPeriodic f) :
    IsBohrAlmostPeriodic (fun x ↦ (f x).re) :=
  hf.comp_uniformContinuous Complex.reCLM.uniformContinuous

/-- Imaginary part of a complex-valued Bohr almost periodic function is Bohr almost periodic. -/
theorem IsBohrAlmostPeriodic.im {f : E → ℂ} (hf : IsBohrAlmostPeriodic f) :
    IsBohrAlmostPeriodic (fun x ↦ (f x).im) :=
  hf.comp_uniformContinuous Complex.imCLM.uniformContinuous

/-- Complex conjugation preserves Bohr almost periodicity. -/
theorem IsBohrAlmostPeriodic.conj {f : E → ℂ} (hf : IsBohrAlmostPeriodic f) :
    IsBohrAlmostPeriodic (fun x ↦ starRingEnd ℂ (f x)) :=
  hf.comp_uniformContinuous Complex.conjCLE.toContinuousLinearMap.uniformContinuous

/-- Pointwise sum of two Bohr almost periodic functions on a proper space is Bohr almost
periodic. -/
theorem IsBohrAlmostPeriodic.add [ProperSpace E] {f g : E → F}
    (hf : IsBohrAlmostPeriodic f) (hg : IsBohrAlmostPeriodic g) :
    IsBohrAlmostPeriodic (fun x ↦ f x + g x) := by
  refine ⟨hf.continuous.add hg.continuous, fun ε hε ↦ ?_⟩
  refine (isRelativelyDense_pair_almostPeriods hf hg (half_pos hε)).mono fun τ ⟨h1, h2⟩ x ↦ ?_
  rw [show f (x + τ) + g (x + τ) - (f x + g x) = (f (x + τ) - f x) + (g (x + τ) - g x) by abel]
  exact (norm_add_le _ _).trans_lt (by linarith [h1 x, h2 x])

/-- Pointwise difference of two Bohr almost periodic functions on a proper space is Bohr almost
periodic. -/
theorem IsBohrAlmostPeriodic.sub [ProperSpace E] {f g : E → F}
    (hf : IsBohrAlmostPeriodic f) (hg : IsBohrAlmostPeriodic g) :
    IsBohrAlmostPeriodic (fun x ↦ f x - g x) := by
  simpa only [Pi.neg_apply, sub_eq_add_neg] using hf.add hg.neg

/-- Pointwise product of two Bohr almost periodic functions valued in a seminormed ring is Bohr
almost periodic on a proper space. -/
theorem IsBohrAlmostPeriodic.mul [ProperSpace E] {R : Type*} [SeminormedRing R]
    {f g : E → R} (hf : IsBohrAlmostPeriodic f) (hg : IsBohrAlmostPeriodic g) :
    IsBohrAlmostPeriodic (fun x ↦ f x * g x) := by
  refine ⟨hf.continuous.mul hg.continuous, fun ε hε ↦ ?_⟩
  let Mf : ℝ := ‖hf.toBoundedContinuousFunction‖
  let Mg : ℝ := ‖hg.toBoundedContinuousFunction‖
  have hMf : ∀ x, ‖f x‖ ≤ Mf := fun x ↦ hf.toBoundedContinuousFunction.norm_coe_le_norm x
  have hMg : ∀ x, ‖g x‖ ≤ Mg := fun x ↦ hg.toBoundedContinuousFunction.norm_coe_le_norm x
  have hMf0 : 0 ≤ Mf := norm_nonneg _
  have hMg0 : 0 ≤ Mg := norm_nonneg _
  let δ : ℝ := ε / (Mf + Mg + 1)
  have hδ : 0 < δ := by positivity
  refine (isRelativelyDense_pair_almostPeriods hf hg hδ).mono fun τ ⟨h1, h2⟩ x ↦ ?_
  rw [show f (x + τ) * g (x + τ) - f x * g x =
      f (x + τ) * (g (x + τ) - g x) + (f (x + τ) - f x) * g x by simp [mul_sub, sub_mul]]
  calc ‖f (x + τ) * (g (x + τ) - g x) + (f (x + τ) - f x) * g x‖
      ≤ ‖f (x + τ) * (g (x + τ) - g x)‖ + ‖(f (x + τ) - f x) * g x‖ := norm_add_le _ _
    _ ≤ ‖f (x + τ)‖ * ‖g (x + τ) - g x‖ + ‖f (x + τ) - f x‖ * ‖g x‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ Mf * δ + δ * Mg :=
        add_le_add (mul_le_mul (hMf _) (h2 x).le (norm_nonneg _) hMf0)
          (mul_le_mul (h1 x).le (hMg _) (norm_nonneg _) hδ.le)
    _ = (Mf + Mg) * δ := by ring
    _ < (Mf + Mg + 1) * δ := by nlinarith
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Any finite sum of Bohr almost periodic functions on a proper space is Bohr almost periodic. -/
theorem IsBohrAlmostPeriodic.finset_sum [ProperSpace E] {ι : Type*}
    (s : Finset ι) {f : ι → E → F} (hf : ∀ i ∈ s, IsBohrAlmostPeriodic (f i)) :
    IsBohrAlmostPeriodic (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = (fun x ↦ f a x + ∑ i ∈ s, f i x) := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Any finite product of Bohr almost periodic functions into a seminormed commutative ring is
Bohr almost periodic on a proper space. -/
theorem IsBohrAlmostPeriodic.finset_prod [ProperSpace E] {R : Type*} [SeminormedCommRing R]
    {ι : Type*} (s : Finset ι) {f : ι → E → R} (hf : ∀ i ∈ s, IsBohrAlmostPeriodic (f i)) :
    IsBohrAlmostPeriodic (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∏ i ∈ insert a s, f i x) = (fun x ↦ f a x * ∏ i ∈ s, f i x) := by
      ext x; exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Weierstrass M-test for Bohr almost periodic series.** If each `f i : E → G` is Bohr almost
periodic on a proper space `E` into a complete normed space `G`, and `‖f i x‖ ≤ u i` uniformly
with `Summable u`, then `x ↦ ∑' i, f i x` is Bohr almost periodic. -/
theorem IsBohrAlmostPeriodic.tsum_of_summable_norm [ProperSpace E]
    {G : Type*} [NormedAddCommGroup G] [CompleteSpace G]
    {ι : Type*} {f : ι → E → G} {u : ι → ℝ}
    (hf : ∀ i, IsBohrAlmostPeriodic (f i)) (hu : Summable u)
    (hbound : ∀ i x, ‖f i x‖ ≤ u i) :
    IsBohrAlmostPeriodic (fun x ↦ ∑' i : ι, f i x) :=
  isBohrAlmostPeriodic_of_tendstoUniformly (tendstoUniformly_tsum hu hbound)
    (Eventually.of_forall fun s ↦ IsBohrAlmostPeriodic.finset_sum s fun i _ ↦ hf i)

end Closure

/-! ### 5. Periodic functions, exponential characters, trigonometric polynomials, and $C_0$ -/

section CharactersAndSeries

/-- Every continuous periodic function on `ℝ` with nonzero period is Bohr almost periodic. -/
theorem isBohrAlmostPeriodic_of_periodic {F : Type*} [SeminormedAddCommGroup F]
    {f : ℝ → F} {T : ℝ} (hT : T ≠ 0) (hf_cont : Continuous f) (hf_per : Function.Periodic f T) :
    IsBohrAlmostPeriodic f := by
  refine ⟨hf_cont, fun ε hε ↦ ⟨|T| + 1, fun b ↦ ?_⟩⟩
  let k : ℤ := ⌊b / T⌋
  refine ⟨(k : ℝ) * T, fun x ↦ by simpa [hf_per.int_mul k x] using hε, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs]
  have habs : |(k : ℝ) - b / T| ≤ 1 :=
    abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (b / T)], by linarith [Int.floor_le (b / T)]⟩
  rw [show (k : ℝ) * T - b = ((k : ℝ) - b / T) * T by field_simp [hT], abs_mul]
  linarith [mul_le_mul_of_nonneg_right habs (abs_nonneg T)]

/-- Every continuous circle-valued additive character on a seminormed additive commutative group
is Bohr almost periodic (proved directly via compactness of `Circle` and Bochner's theorem). -/
theorem isBohrAlmostPeriodic_addChar {E : Type*} [SeminormedAddCommGroup E]
    (χ : AddChar E Circle) (hχ : Continuous χ) :
    IsBohrAlmostPeriodic (fun x : E ↦ (χ x : ℂ)) := by
  let g : E →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ (χ x : ℂ))
    (continuous_subtype_val.comp hχ) 1 (fun x ↦ by simp)
  let ψ : Circle → (E →ᵇ ℂ) := fun u ↦ (u : ℂ) • g
  have hsub : range (translateMap g) ⊆ range ψ := by
    rintro _ ⟨τ, rfl⟩
    refine ⟨χ τ, ?_⟩
    ext x
    change ((χ τ : ℂ) * (χ x : ℂ)) = (χ (x + τ) : ℂ)
    rw [AddChar.map_add_eq_mul, Circle.coe_mul, mul_comm]
  have hψ : Continuous ψ := continuous_subtype_val.smul continuous_const
  exact isBohrAlmostPeriodic_of_totallyBounded_translates
    ((isCompact_range hψ).totallyBounded.subset hsub)

/-- Composition of `Real.fourierChar` with any continuous additive homomorphism `φ : E →+ ℝ`
is Bohr almost periodic. -/
theorem isBohrAlmostPeriodic_fourierChar_comp {E : Type*} [SeminormedAddCommGroup E]
    (φ : E →+ ℝ) (hφ : Continuous φ) :
    IsBohrAlmostPeriodic (fun x : E ↦ (Real.fourierChar (φ x) : ℂ)) :=
  isBohrAlmostPeriodic_addChar (Real.fourierChar.compAddMonoidHom φ)
    (Real.continuous_fourierChar.comp hφ)

private lemma cexp_two_pi_I_eq_fourierChar (t : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * t) = (Real.fourierChar t : ℂ) := by
  rw [Real.fourierChar_apply]; push_cast; ring_nf

private lemma isBohrAlmostPeriodic_probChar_inner {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ξ : E) :
    IsBohrAlmostPeriodic (fun x : E ↦ (Real.probChar ⟪x, ξ⟫ : ℂ)) :=
  isBohrAlmostPeriodic_addChar
    (Real.probChar.compAddMonoidHom
      { toFun := fun x ↦ ⟪x, ξ⟫
        map_zero' := inner_zero_left ξ
        map_add' := fun x y ↦ inner_add_left x y ξ })
    (Real.continuous_probChar.comp (continuous_id.inner continuous_const))

/-- Exponential character `x ↦ Real.fourierChar ⟪x, ξ⟫` on a real inner product space is Bohr
almost periodic. -/
theorem isBohrAlmostPeriodic_fourierChar_inner {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ξ : E) :
    IsBohrAlmostPeriodic (fun x : E ↦ (Real.fourierChar ⟪x, ξ⟫ : ℂ)) :=
  isBohrAlmostPeriodic_fourierChar_comp
    { toFun := fun x ↦ ⟪x, ξ⟫
      map_zero' := inner_zero_left ξ
      map_add' := fun x y ↦ inner_add_left x y ξ }
    (continuous_id.inner continuous_const)

/-- Exponential character `x ↦ Complex.exp (2 * π * I * ⟪x, ξ⟫)` on a real inner product space
is Bohr almost periodic. -/
theorem isBohrAlmostPeriodic_cexp_inner {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ξ : E) :
    IsBohrAlmostPeriodic (fun x : E ↦ Complex.exp (2 * Real.pi * Complex.I * ⟪x, ξ⟫)) := by
  simpa only [cexp_two_pi_I_eq_fourierChar] using isBohrAlmostPeriodic_fourierChar_inner ξ

/-- Real cosine plane wave `x ↦ Real.cos ⟪x, ξ⟫` on a real inner product space is Bohr almost
periodic. -/
theorem isBohrAlmostPeriodic_cos_inner {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ξ : E) :
    IsBohrAlmostPeriodic (fun x : E ↦ Real.cos ⟪x, ξ⟫) := by
  have heq : (fun x : E ↦ Real.cos ⟪x, ξ⟫) = (fun x : E ↦ ((Real.probChar ⟪x, ξ⟫ : ℂ)).re) := by
    ext x; rw [Real.probChar_apply, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  rw [heq]; exact (isBohrAlmostPeriodic_probChar_inner ξ).re

/-- Real sine plane wave `x ↦ Real.sin ⟪x, ξ⟫` on a real inner product space is Bohr almost
periodic. -/
theorem isBohrAlmostPeriodic_sin_inner {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ξ : E) :
    IsBohrAlmostPeriodic (fun x : E ↦ Real.sin ⟪x, ξ⟫) := by
  have heq : (fun x : E ↦ Real.sin ⟪x, ξ⟫) = (fun x : E ↦ ((Real.probChar ⟪x, ξ⟫ : ℂ)).im) := by
    ext x; rw [Real.probChar_apply, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  rw [heq]; exact (isBohrAlmostPeriodic_probChar_inner ξ).im

/-- One-dimensional cosine wave `x ↦ Real.cos (ω * x)` is Bohr almost periodic. -/
theorem isBohrAlmostPeriodic_cos_mul (ω : ℝ) :
    IsBohrAlmostPeriodic (fun x : ℝ ↦ Real.cos (ω * x)) := by
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
    isBohrAlmostPeriodic_cos_inner (E := ℝ) ω

/-- One-dimensional sine wave `x ↦ Real.sin (ω * x)` is Bohr almost periodic. -/
theorem isBohrAlmostPeriodic_sin_mul (ω : ℝ) :
    IsBohrAlmostPeriodic (fun x : ℝ ↦ Real.sin (ω * x)) := by
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
    isBohrAlmostPeriodic_sin_inner (E := ℝ) ω

/-- Every finite trigonometric polynomial `x ↦ ∑ γ ∈ s, c γ * Real.fourierChar ⟪x, ξ γ⟫` on a
proper real inner product space is Bohr almost periodic. -/
theorem isBohrAlmostPeriodic_finset_sum_fourierChar {E ι : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] (s : Finset ι) (c : ι → ℂ) (ξ : ι → E) :
    IsBohrAlmostPeriodic (fun x : E ↦ ∑ γ ∈ s, c γ * (Real.fourierChar ⟪x, ξ γ⟫ : ℂ)) :=
  IsBohrAlmostPeriodic.finset_sum s fun γ _ ↦
    (isBohrAlmostPeriodic_fourierChar_inner (ξ γ)).smul (c γ)

/-- Every finite trigonometric polynomial
`x ↦ ∑ γ ∈ s, c γ * Complex.exp (2 * π * I * ⟪x, ξ γ⟫)` on a proper real inner product space
is Bohr almost periodic. -/
theorem isBohrAlmostPeriodic_finset_sum_cexp {E ι : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] (s : Finset ι) (c : ι → ℂ) (ξ : ι → E) :
    IsBohrAlmostPeriodic
      (fun x : E ↦ ∑ γ ∈ s, c γ * Complex.exp (2 * Real.pi * Complex.I * ⟪x, ξ γ⟫)) :=
  IsBohrAlmostPeriodic.finset_sum s fun γ _ ↦
    (isBohrAlmostPeriodic_cexp_inner (ξ γ)).smul (c γ)

/-- Every absolutely summable exponential series
`x ↦ ∑' γ, c γ * Real.fourierChar ⟪x, ξ γ⟫` on a proper real inner product space is Bohr almost
periodic. -/
theorem isBohrAlmostPeriodic_tsum_fourierChar {E ι : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] {c : ι → ℂ} (hc : Summable fun γ ↦ ‖c γ‖)
    (ξ : ι → E) :
    IsBohrAlmostPeriodic (fun x : E ↦ ∑' γ : ι, c γ * (Real.fourierChar ⟪x, ξ γ⟫ : ℂ)) :=
  IsBohrAlmostPeriodic.tsum_of_summable_norm
    (fun γ ↦ (isBohrAlmostPeriodic_fourierChar_inner (ξ γ)).smul (c γ)) hc
    (fun _ _ ↦ by simp)

/-- Every absolutely summable exponential series
`x ↦ ∑' γ, c γ * Complex.exp (2 * π * I * ⟪x, ξ γ⟫)` on a proper real inner product space is
Bohr almost periodic. -/
theorem isBohrAlmostPeriodic_tsum_cexp {E ι : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] {c : ι → ℂ} (hc : Summable fun γ ↦ ‖c γ‖)
    (ξ : ι → E) :
    IsBohrAlmostPeriodic
      (fun x : E ↦ ∑' γ : ι, c γ * Complex.exp (2 * Real.pi * Complex.I * ⟪x, ξ γ⟫)) :=
  IsBohrAlmostPeriodic.tsum_of_summable_norm
    (fun γ ↦ (isBohrAlmostPeriodic_cexp_inner (ξ γ)).smul (c γ)) hc
    (fun γ x ↦ by rw [cexp_two_pi_I_eq_fourierChar]; simp)

/-- The only Bohr almost periodic function vanishing at infinity on a nontrivial real normed space
is the identically zero function ($AP(E, F) \cap C_0(E, F) = \{0\}$). -/
theorem eq_zero_of_isBohrAlmostPeriodic_of_tendsto_cocompact {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] [NormedAddCommGroup F]
    {f : E → F} (hf : IsBohrAlmostPeriodic f) (hlim : Tendsto f (cocompact E) (𝓝 0)) :
    f = 0 := by
  ext x₀
  by_contra hne
  have hpos : 0 < ‖f x₀‖ := norm_pos_iff.mpr hne
  let ε : ℝ := ‖f x₀‖ / 2
  have hε : 0 < ε := half_pos hpos
  obtain ⟨K, hKcpt, hKsub⟩ := Filter.mem_cocompact.mp (hlim (Metric.ball_mem_nhds 0 hε))
  obtain ⟨M, hM⟩ := hKcpt.isBounded.subset_closedBall (0 : E)
  obtain ⟨R, hRpos, hR⟩ := (hf.2 ε hε).exists_pos
  obtain ⟨v, hv0⟩ := exists_ne (0 : E)
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let s : ℝ := max M 0 + R + ‖x₀‖ + 1
  have hs0 : 0 < s := by positivity
  let b : E := (s / ‖v‖) • v
  have hbnorm : ‖b‖ = s := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hs0.le hvpos.le), div_mul_cancel₀ _ hvpos.ne']
  obtain ⟨τ, hτper, hτB⟩ := hR b
  rw [Metric.mem_ball, dist_eq_norm] at hτB
  have hnorm_gt : M < ‖x₀ + τ‖ := by
    have ha : b = (x₀ + τ) - (τ - b) - x₀ := by abel
    have hsub1 : ‖(x₀ + τ) - (τ - b) - x₀‖ ≤ ‖(x₀ + τ) - (τ - b)‖ + ‖x₀‖ := norm_sub_le _ _
    have hsub2 : ‖(x₀ + τ) - (τ - b)‖ ≤ ‖x₀ + τ‖ + ‖τ - b‖ := norm_sub_le _ _
    have hsdef : s = max M 0 + R + ‖x₀‖ + 1 := rfl
    linarith [congrArg norm ha, le_max_left M 0]
  have hnotK : x₀ + τ ∉ K := fun hmemK ↦ by
    have hle : ‖x₀ + τ‖ ≤ M := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hM hmemK
    linarith
  have hsmall : ‖f (x₀ + τ)‖ < ε := by
    simpa only [mem_preimage, Metric.mem_ball, dist_zero_right] using hKsub hnotK
  have htri : ‖f x₀‖ ≤ ‖f (x₀ + τ)‖ + ‖f (x₀ + τ) - f x₀‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le (f (x₀ + τ)) (f (x₀ + τ) - f x₀)
  have hεdef : ε = ‖f x₀‖ / 2 := rfl
  linarith [hτper x₀]

end CharactersAndSeries

/-! ### 6. Concrete nontrivial positive and negative witnesses -/

section Witnesses

/-- Positive non-periodic witness on `ℝ`: `x ↦ cos x + cos (√2 · x)` is Bohr almost periodic. -/
theorem isBohrAlmostPeriodic_cos_add_cos_sqrt_two :
    IsBohrAlmostPeriodic (fun x : ℝ ↦ Real.cos x + Real.cos (Real.sqrt 2 * x)) := by
  have h1 : IsBohrAlmostPeriodic (fun x : ℝ ↦ Real.cos x) := by
    simpa only [one_mul] using isBohrAlmostPeriodic_cos_mul 1
  exact h1.add (isBohrAlmostPeriodic_cos_mul (Real.sqrt 2))

/-- The Bohr almost periodic function `x ↦ cos x + cos (√2 · x)` has no nonzero period. -/
theorem not_periodic_cos_add_cos_sqrt_two {T : ℝ} (hT : T ≠ 0) :
    ¬ Function.Periodic (fun x : ℝ ↦ Real.cos x + Real.cos (Real.sqrt 2 * x)) T := by
  intro hper
  have h0 := hper 0
  simp only [zero_add, Real.cos_zero, mul_zero] at h0
  have hcosT : Real.cos T = 1 := by
    linarith [Real.cos_le_one T, Real.cos_le_one (Real.sqrt 2 * T)]
  have hcosS : Real.cos (Real.sqrt 2 * T) = 1 := by
    linarith [Real.cos_le_one T, Real.cos_le_one (Real.sqrt 2 * T)]
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff T).mp hcosT
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff (Real.sqrt 2 * T)).mp hcosS
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hk0 : (k : ℝ) ≠ 0 := fun hk_zero ↦ by rw [hk_zero, zero_mul] at hk; exact hT hk.symm
  have hrat : ((((m : ℚ) / (k : ℚ)) : ℚ) : ℝ) = Real.sqrt 2 := by
    push_cast; rw [div_eq_iff hk0]
    rw [← hk] at hm
    exact mul_right_cancel₀ h2pi (by linarith)
  exact irrational_sqrt_two ⟨(m : ℚ) / (k : ℚ), hrat⟩

/-- Positive multivariate witness on `EuclideanSpace ℝ (Fin 2)`: a two-frequency exponential sum
with incommensurable coordinate frequencies is Bohr almost periodic. -/
theorem isBohrAlmostPeriodic_euclidean_two_modes :
    IsBohrAlmostPeriodic (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (Real.fourierChar ⟪x, EuclideanSpace.single 0 1⟫ : ℂ) +
        (Real.fourierChar ⟪x, EuclideanSpace.single 1 (Real.sqrt 2)⟫ : ℂ)) :=
  (isBohrAlmostPeriodic_fourierChar_inner (EuclideanSpace.single 0 1)).add
    (isBohrAlmostPeriodic_fourierChar_inner (EuclideanSpace.single 1 (Real.sqrt 2)))

/-- Negative witness (unbounded continuous function): `id : ℝ → ℝ` is not Bohr almost periodic. -/
theorem not_isBohrAlmostPeriodic_id : ¬ IsBohrAlmostPeriodic (id : ℝ → ℝ) := by
  intro h
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp h.isBounded_range
  have hle : ‖(max M 0 + 1 : ℝ)‖ ≤ M := hM (max M 0 + 1) ⟨max M 0 + 1, rfl⟩
  rw [Real.norm_of_nonneg (by positivity)] at hle
  linarith [le_max_left M 0]

/-- Negative witness (bounded uniformly continuous function in $C_0(\mathbb{R})$): the Gaussian
`x ↦ exp (-x ^ 2)` is not Bohr almost periodic. -/
theorem not_isBohrAlmostPeriodic_exp_neg_sq :
    ¬ IsBohrAlmostPeriodic (fun x : ℝ ↦ Real.exp (-(x ^ 2))) := by
  intro h
  obtain ⟨R, hRpos, hR⟩ := (h.2 (1 / 2) (by positivity)).exists_pos
  obtain ⟨τ, hτper, hτB⟩ := hR (R + 1)
  rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs, abs_lt] at hτB
  have hsq : 1 < τ ^ 2 := by nlinarith
  have hexp_lt : Real.exp (-(τ ^ 2)) < 1 / 2 := by
    have h1 : Real.exp (-(τ ^ 2)) < Real.exp (-1) := Real.exp_lt_exp.mpr (by linarith)
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]
    have h3 : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]; exact one_div_lt_one_div_of_lt two_pos h2
    linarith
  have hper0 := hτper 0
  simp only [zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
    Real.exp_zero, Real.norm_eq_abs] at hper0
  rw [abs_of_neg (by linarith)] at hper0
  linarith

end Witnesses

end Fourier

end
