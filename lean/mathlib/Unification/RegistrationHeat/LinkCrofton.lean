import Mathlib
import Unification.RegistrationHeat.AreaMetric

/-!
# Areas counted in exchange links: which direction distributions give a metric

Section W, step 2. Premise 18: space is exchange that leaves no record, and a horizon measures it
as an area. Section R counted the area of a surface as the exchange links through it. At a point,
the exchange has a distribution `μ` over link directions `n` (a measure on `ℝ³`; the length of `n`
weights the link). The number of links through a flat parallelogram with bivector `x = u × v` is
the Crofton count

  `N(x) = ∫ |n · x| dμ(n)`.

`AreaMetric.areas_exist_iff` says the spatial metric whose areas are these counts exists exactly
when `N²` is a positive-definite quadratic form in `x`. This module decides that for the two kinds
of exchange.

**Finitely many link directions: never a metric.**
* `linkCount_atoms` (THEOREM): for `μ = Σᵢ wᵢ δ_{nᵢ}`, `N(x) = Σᵢ wᵢ |nᵢ · x|`, a piecewise
  linear function (the support function of a zonotope).
* `atomCount_cubic` (THEOREM): the cubic lattice (unit links along `e₀, e₁, e₂`) gives
  `|x₀| + |x₁| + |x₂|`, section R's `cubicLinkArea`.
* `atomCount_not_quadratic` (THEOREM): for any finite family with one positive weight on a nonzero
  direction, `N²` is not a positive-definite quadratic form. Along a direction `b` across the plane
  `n₀ · x = 0`, `N(x₀ + εb) + N(x₀ − εb) − 2N(x₀) ≥ 2 w₀ (n₀ · b) ε` (a kink of first order in
  `ε`), while for `N² = q` the same second difference is of order `ε²` (the parallelogram law for
  `q`).
* `finite_links_not_metric`, `finite_measure_links_not_metric` (THEOREMS): so no metric has these
  areas. **A metric exists only if the exchange runs in infinitely many directions.**

**A continuum of directions.**
* `reflect`, `Isotropic`: `μ` is invariant under every reflection `n ↦ n − 2 (n·v)/(v·v) v`
  (equivalently, by Cartan–Dieudonné, under every orthogonal map; not used).
* `linkCount_isotropic` (THEOREM): for isotropic `μ`, `N(x) = N(e₀) |x|`. No integral is
  evaluated: invariance and homogeneity are enough.
* `isotropic_links_metric` (THEOREM): isotropic `μ` with `N(e₀) > 0` gives a metric: the
  Euclidean one scaled by `N(e₀)`.
* `linkCount_map`, `linear_image_links_metric` (THEOREMS): for `μ = A_* μ₀` (`A` invertible,
  `μ₀` isotropic), `N(x) = N₀(e₀) |Aᵀ x|`, and the metric exists, with squared area the form
  `N₀(e₀)² A Aᵀ` in the bivector. This is the sufficient direction of the exact condition.
* `ballDirections_isotropic`, `ballDirections_count_pos`, `ballDirections_metric` (THEOREMS, the
  hypotheses are inhabited): the uniform distribution of link directions and weights in the unit
  ball (Lebesgue measure on `{n · n ≤ 1}`) is isotropic (a reflection has `|det| = 1`), has
  `N(e₀) > 0`, and so gives a metric.

COMPARISON (standard, not formalised): for `μ₀` uniform on the unit sphere the Crofton constant is
`N₀(e₀) = ∫ |n₀| dσ = 2π` (`1/2` for the normalised measure). The necessary direction, that
`N` the norm of an ellipsoid forces the even part of `μ`'s angular distribution (weighted by
`|n|`) to be the linear image of the uniform one, is the uniqueness of the generating measure of a
zonoid (Alexandrov; Petty; Schneider, *Convex Bodies*, §3.5); it is NOT SHOWN here.
-/

namespace Unification.RegistrationCore.LinkCrofton

open Matrix MeasureTheory
open Unification.RegistrationCore.AreaMetric (gram areas_exist_iff cubicLinkArea)

/-- The link count of the direction distribution `μ` through a flat parallelogram with bivector
`x`: `∫ |n · x| dμ(n)`. -/
noncomputable def linkCount (μ : Measure (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : ℝ := ∫ n, |n ⬝ᵥ x| ∂μ

/-- The link count of finitely many link directions `nᵢ` with weights `wᵢ`. -/
def atomCount {ι : Type*} [Fintype ι] (n : ι → Fin 3 → ℝ) (w : ι → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i, w i * |n i ⬝ᵥ x|

/-- **THEOREM**. A finite sum of point masses gives the finite count. -/
theorem linkCount_atoms {ι : Type*} [Fintype ι] (n : ι → Fin 3 → ℝ) (w : ι → NNReal)
    (x : Fin 3 → ℝ) :
    linkCount (Measure.sum fun i => (w i : ENNReal) • Measure.dirac (n i)) x =
      atomCount n (fun i => (w i : ℝ)) x := by
  unfold linkCount atomCount
  rw [integral_sum_dirac (fun i => ENNReal.coe_ne_top), tsum_fintype]
  simp

/-- **THEOREM** (the cubic lattice recovered). Unit links along `e₀, e₁, e₂`. -/
theorem atomCount_cubic (x : Fin 3 → ℝ) :
    atomCount (fun i : Fin 3 => (Pi.single i 1 : Fin 3 → ℝ)) (fun _ => 1) x = cubicLinkArea x := by
  simp [atomCount, cubicLinkArea, Fin.sum_univ_three]

/-- **THEOREM**. Every vector has a nonzero vector orthogonal to it. -/
theorem exists_orth (m : Fin 3 → ℝ) : ∃ x : Fin 3 → ℝ, x ≠ 0 ∧ m ⬝ᵥ x = 0 := by
  by_cases h : m 0 = 0 ∧ m 1 = 0
  · refine ⟨![1, 0, 0], fun h' => by simpa using congrFun h' 0, ?_⟩
    simp [dotProduct, Fin.sum_univ_three, h.1]
  · refine ⟨![-m 1, m 0, 0], fun h' => h ?_, ?_⟩
    · have a := congrFun h' 0; have b := congrFun h' 1
      simp at a b; exact ⟨b, a⟩
    · simp [dotProduct, Fin.sum_univ_three]; ring

theorem dot_self_nonneg (x : Fin 3 → ℝ) : 0 ≤ x ⬝ᵥ x := by
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2)]

theorem cross_cross_self (u x : Fin 3 → ℝ) :
    u ⨯₃ (x ⨯₃ u) = (u ⬝ᵥ u) • x - (u ⬝ᵥ x) • u := by
  ext i; fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- **THEOREM**. Every vector of `ℝ³` is a cross product: every bivector is a parallelogram's. -/
theorem cross_surj (x : Fin 3 → ℝ) : ∃ u v : Fin 3 → ℝ, u ⨯₃ v = x := by
  obtain ⟨u, hu, hxu⟩ := exists_orth x
  have hpos : 0 < u ⬝ᵥ u := by
    have : u ⬝ᵥ u ≠ 0 := fun h => hu (dotProduct_self_eq_zero.1 h)
    exact lt_of_le_of_ne (dot_self_nonneg u) (Ne.symm this)
  refine ⟨u, (1 / (u ⬝ᵥ u)) • (x ⨯₃ u), ?_⟩
  rw [LinearMap.map_smul, cross_cross_self, dotProduct_comm u x, hxu, zero_smul, sub_zero,
    smul_smul, one_div, inv_mul_cancel₀ hpos.ne', one_smul]

theorem qform_parallelogram (h : Matrix (Fin 3) (Fin 3) ℝ) (x y : Fin 3 → ℝ) :
    (x + y) ⬝ᵥ h *ᵥ (x + y) + (x - y) ⬝ᵥ h *ᵥ (x - y) =
      2 * (x ⬝ᵥ h *ᵥ x) + 2 * (y ⬝ᵥ h *ᵥ y) := by
  simp only [mulVec_add, mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct,
    sub_dotProduct]
  ring

theorem qform_smul (h : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) (y : Fin 3 → ℝ) :
    (c • y) ⬝ᵥ h *ᵥ (c • y) = c ^ 2 * (y ⬝ᵥ h *ᵥ y) := by
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring

/-- **THEOREM** (finitely many link directions: the squared count is never a positive-definite
quadratic form). -/
theorem atomCount_not_quadratic {ι : Type*} [Fintype ι] (n : ι → Fin 3 → ℝ) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (i₀ : ι) (hw0 : 0 < w i₀) (hn0 : n i₀ ≠ 0) :
    ¬ ∃ h : Matrix (Fin 3) (Fin 3) ℝ, h.PosDef ∧ ∀ x, atomCount n w x ^ 2 = x ⬝ᵥ h *ᵥ x := by
  rintro ⟨h, hh, hq⟩
  set N := atomCount n w with hN
  obtain ⟨x₀, hx0, horth⟩ := exists_orth (n i₀)
  set b := n i₀
  have hbb : 0 < b ⬝ᵥ b := by
    have : b ⬝ᵥ b ≠ 0 := fun h => hn0 (dotProduct_self_eq_zero.1 h)
    exact lt_of_le_of_ne (dot_self_nonneg b) (Ne.symm this)
  have Nnn : ∀ x, 0 ≤ N x := fun x =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (abs_nonneg _)
  have qpos : 0 < x₀ ⬝ᵥ h *ᵥ x₀ := by simpa using hh.dotProduct_mulVec_pos hx0
  have Cpos : 0 < N x₀ := by
    rcases (Nnn x₀).lt_or_eq with h' | h'
    · exact h'
    · have := hq x₀; rw [← h'] at this; linarith
  set K := w i₀ * (b ⬝ᵥ b)
  have hK : 0 < K := mul_pos hw0 hbb
  -- the first-order kink
  have kink : ∀ ε : ℝ, 0 < ε → 2 * N x₀ + 2 * K * ε ≤ N (x₀ + ε • b) + N (x₀ - ε • b) := by
    intro ε hε
    have term : ∀ i, 0 ≤ w i * (|n i ⬝ᵥ x₀ + ε * (n i ⬝ᵥ b)| + |n i ⬝ᵥ x₀ - ε * (n i ⬝ᵥ b)| -
        2 * |n i ⬝ᵥ x₀|) := fun i => by
      apply mul_nonneg (hw i)
      have := abs_add_le (n i ⬝ᵥ x₀ + ε * (n i ⬝ᵥ b)) (n i ⬝ᵥ x₀ - ε * (n i ⬝ᵥ b))
      rw [show n i ⬝ᵥ x₀ + ε * (n i ⬝ᵥ b) + (n i ⬝ᵥ x₀ - ε * (n i ⬝ᵥ b)) = 2 * (n i ⬝ᵥ x₀)
        by ring, abs_mul, abs_two] at this
      linarith
    have hsum : N (x₀ + ε • b) + N (x₀ - ε • b) - 2 * N x₀ =
        ∑ i, w i * (|n i ⬝ᵥ x₀ + ε * (n i ⬝ᵥ b)| + |n i ⬝ᵥ x₀ - ε * (n i ⬝ᵥ b)| -
          2 * |n i ⬝ᵥ x₀|) := by
      simp only [hN, atomCount, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have single := Finset.single_le_sum (fun i _ => term i) (Finset.mem_univ i₀)
    have e0 : n i₀ ⬝ᵥ x₀ = 0 := horth
    simp only [e0, zero_add, zero_sub, abs_neg, abs_zero, mul_zero, sub_zero] at single
    rw [abs_of_pos (mul_pos hε hbb)] at single
    have : w i₀ * (ε * (b ⬝ᵥ b) + ε * (b ⬝ᵥ b)) = 2 * K * ε := by ring
    linarith
  -- the parallelogram law for the quadratic form
  set γ := b ⬝ᵥ h *ᵥ b
  set C := N x₀
  set ε := C * K / (|γ| + 1)
  have hε : 0 < ε := by positivity
  have par : N (x₀ + ε • b) ^ 2 + N (x₀ - ε • b) ^ 2 = 2 * C ^ 2 + 2 * ε ^ 2 * γ := by
    rw [hq, hq, hq, qform_parallelogram, qform_smul]; ring
  have k := kink ε hε
  set A := N (x₀ + ε • b)
  set B := N (x₀ - ε • b)
  have hAB : (2 * C + 2 * K * ε) ^ 2 ≤ (A + B) ^ 2 := by
    have : 0 ≤ 2 * C + 2 * K * ε := by positivity
    nlinarith
  have hsq : (A + B) ^ 2 ≤ 2 * (A ^ 2 + B ^ 2) := by nlinarith [sq_nonneg (A - B)]
  have h8 : 8 * C * K * ε + 4 * K ^ 2 * ε ^ 2 ≤ 4 * ε ^ 2 * γ := by nlinarith
  have key : 2 * C * K ≤ ε * γ := by
    have : ε * (2 * C * K) ≤ ε * (ε * γ) := by nlinarith [mul_nonneg (sq_nonneg K) (sq_nonneg ε)]
    exact le_of_mul_le_mul_left this hε
  have hγ : ε * γ ≤ ε * |γ| := mul_le_mul_of_nonneg_left (le_abs_self γ) hε.le
  have hlt : ε * |γ| < C * K := by
    have h1 : 0 < |γ| + 1 := by positivity
    have : ε * (|γ| + 1) = C * K := by
      simp only [ε]; field_simp
    nlinarith [abs_nonneg γ]
  nlinarith [mul_pos Cpos hK]

/-- **THEOREM** (finitely many link directions give no metric). No positive-definite form has as
the area of every parallelogram the link count of finitely many directions. -/
theorem finite_links_not_metric {ι : Type*} [Fintype ι] (n : ι → Fin 3 → ℝ) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (i₀ : ι) (hw0 : 0 < w i₀) (hn0 : n i₀ ≠ 0) :
    ¬ ∃ g : Matrix (Fin 3) (Fin 3) ℝ, g.PosDef ∧
      ∀ u v, gram g u v = atomCount n w (u ⨯₃ v) ^ 2 := by
  intro hex
  obtain ⟨h, hh, hA⟩ := (areas_exist_iff fun u v => atomCount n w (u ⨯₃ v) ^ 2).1
    (by obtain ⟨g, hg, H⟩ := hex; exact ⟨g, hg, fun u v => (H u v).symm⟩)
  refine atomCount_not_quadratic n w hw i₀ hw0 hn0 ⟨h, hh, fun x => ?_⟩
  obtain ⟨u, v, rfl⟩ := cross_surj x
  exact hA u v

/-- **THEOREM** (the same for a measure with finitely many atoms). -/
theorem finite_measure_links_not_metric {ι : Type*} [Fintype ι] (n : ι → Fin 3 → ℝ)
    (w : ι → NNReal) (i₀ : ι) (hw0 : 0 < w i₀) (hn0 : n i₀ ≠ 0) :
    ¬ ∃ g : Matrix (Fin 3) (Fin 3) ℝ, g.PosDef ∧ ∀ u v, gram g u v =
      linkCount (Measure.sum fun i => (w i : ENNReal) • Measure.dirac (n i)) (u ⨯₃ v) ^ 2 := by
  simp only [linkCount_atoms]
  exact finite_links_not_metric n _ (fun i => (w i).2) i₀ (by exact_mod_cast hw0) hn0

/-! ## A continuum of directions -/

/-- The reflection in the plane orthogonal to `v`. -/
noncomputable def reflect (v m : Fin 3 → ℝ) : Fin 3 → ℝ := m - (2 * (m ⬝ᵥ v) / (v ⬝ᵥ v)) • v

/-- An isotropic direction distribution: invariant under every reflection. -/
def Isotropic (μ : Measure (Fin 3 → ℝ)) : Prop :=
  ∀ v : Fin 3 → ℝ, v ≠ 0 → μ.map (reflect v) = μ

theorem reflect_dot (v m x : Fin 3 → ℝ) : reflect v m ⬝ᵥ x = m ⬝ᵥ reflect v x := by
  simp only [reflect, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm x v, dotProduct_comm v m]
  ring

theorem reflect_continuous (v : Fin 3 → ℝ) : Continuous (reflect v) := by
  unfold reflect
  simp only [dotProduct]
  fun_prop

/-- **THEOREM**. The link count of an isotropic distribution is reflection invariant. -/
theorem linkCount_reflect {μ : Measure (Fin 3 → ℝ)} (hμ : Isotropic μ) {v : Fin 3 → ℝ}
    (hv : v ≠ 0) (x : Fin 3 → ℝ) : linkCount μ (reflect v x) = linkCount μ x := by
  unfold linkCount
  have hm : Measurable (reflect v) := (reflect_continuous v).measurable
  calc ∫ n, |n ⬝ᵥ reflect v x| ∂μ = ∫ n, |reflect v n ⬝ᵥ x| ∂μ := by simp only [reflect_dot]
    _ = ∫ n, |n ⬝ᵥ x| ∂(μ.map (reflect v)) := by
        have hf : Continuous fun n : Fin 3 → ℝ => |n ⬝ᵥ x| := by unfold dotProduct; fun_prop
        rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]
    _ = ∫ n, |n ⬝ᵥ x| ∂μ := by rw [hμ v hv]

/-- The first coordinate vector. -/
abbrev e₀ : Fin 3 → ℝ := Pi.single 0 1

theorem linkCount_smul_e₀ (μ : Measure (Fin 3 → ℝ)) {r : ℝ} (hr : 0 ≤ r) :
    linkCount μ (r • e₀) = r * linkCount μ e₀ := by
  unfold linkCount
  rw [← integral_const_mul]
  congr 1; ext n
  rw [dotProduct_smul, smul_eq_mul, abs_mul, abs_of_nonneg hr]

/-- **THEOREM** (isotropic exchange counts the Euclidean area). For isotropic `μ`,
`N(x) = N(e₀) |x|`. -/
theorem linkCount_isotropic {μ : Measure (Fin 3 → ℝ)} (hμ : Isotropic μ) (x : Fin 3 → ℝ) :
    linkCount μ x = linkCount μ e₀ * Real.sqrt (x ⬝ᵥ x) := by
  set r := Real.sqrt (x ⬝ᵥ x)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = x ⬝ᵥ x := Real.sq_sqrt (dot_self_nonneg x)
  set m := r • e₀
  set v := m - x
  have hmm : m ⬝ᵥ m = r ^ 2 := by simp [m, dotProduct_smul, smul_dotProduct]; ring
  by_cases hv : v = 0
  · have : x = m := (sub_eq_zero.1 hv).symm
    rw [this, linkCount_smul_e₀ μ hr]; ring
  · have hvv : v ⬝ᵥ v = 2 * (m ⬝ᵥ v) := by
      simp only [v, dotProduct_sub, sub_dotProduct, dotProduct_comm x m, hmm, ← hr2]; ring
    have hvv0 : v ⬝ᵥ v ≠ 0 := fun h => hv (dotProduct_self_eq_zero.1 h)
    have hx : reflect v m = x := by
      have : 2 * (m ⬝ᵥ v) / (v ⬝ᵥ v) = 1 := by rw [← hvv]; exact div_self hvv0
      simp only [reflect, this, one_smul, v, sub_sub_cancel]
    rw [← hx, linkCount_reflect hμ hv, linkCount_smul_e₀ μ hr]; ring

theorem cross_self_dot (u v : Fin 3 → ℝ) :
    (u ⨯₃ v) ⬝ᵥ (u ⨯₃ v) = (u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2 := by
  rw [cross_dot_cross, dotProduct_comm v u]; ring

/-- **THEOREM** (isotropic exchange gives a metric). If `μ` is isotropic with `N(e₀) > 0`, the
form `N(e₀)·1` has as the squared area of every parallelogram its squared link count. -/
theorem isotropic_links_metric {μ : Measure (Fin 3 → ℝ)} (hμ : Isotropic μ)
    (hc : 0 < linkCount μ e₀) :
    ∃ g : Matrix (Fin 3) (Fin 3) ℝ, g.PosDef ∧ ∀ u v, gram g u v = linkCount μ (u ⨯₃ v) ^ 2 := by
  refine ⟨linkCount μ e₀ • 1, PosDef.one.smul hc, fun u v => ?_⟩
  rw [linkCount_isotropic hμ (u ⨯₃ v), mul_pow, Real.sq_sqrt (dot_self_nonneg _), cross_self_dot]
  simp only [AreaMetric.gram, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  ring

/-- **THEOREM** (a linear image). `N_{A_* μ}(x) = N_μ(Aᵀ x)`. -/
theorem linkCount_map (A : Matrix (Fin 3) (Fin 3) ℝ) (μ : Measure (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    linkCount (μ.map (A *ᵥ ·)) x = linkCount μ (Aᵀ *ᵥ x) := by
  unfold linkCount
  have hm : Continuous (A *ᵥ · : (Fin 3 → ℝ) → Fin 3 → ℝ) :=
    (Matrix.mulVecLin A).continuous_of_finiteDimensional
  have hf : Continuous fun n : Fin 3 → ℝ => |n ⬝ᵥ x| := by unfold dotProduct; fun_prop
  rw [integral_map hm.measurable.aemeasurable hf.aestronglyMeasurable]
  congr 1; ext n
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

/-- **THEOREM** (the sufficient condition). If `μ = A_* μ₀` with `A` invertible and `μ₀`
isotropic with `N₀(e₀) > 0`, a positive-definite form has as the squared area of every
parallelogram its squared link count; in the bivector it is `N₀(e₀)² A Aᵀ`. -/
theorem linear_image_links_metric {μ₀ : Measure (Fin 3 → ℝ)} (hμ : Isotropic μ₀)
    (hc : 0 < linkCount μ₀ e₀) {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsUnit A.det) :
    ∃ g : Matrix (Fin 3) (Fin 3) ℝ, g.PosDef ∧
      ∀ u v, gram g u v = linkCount (μ₀.map (A *ᵥ ·)) (u ⨯₃ v) ^ 2 := by
  set c := linkCount μ₀ e₀
  have hinj : Function.Injective A.vecMul :=
    Matrix.vecMul_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det A).2 hA)
  have hPD : (A * Aᵀ).PosDef := by
    have := PosDef.mul_conjTranspose_self A hinj
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hq : ∀ x, linkCount (μ₀.map (A *ᵥ ·)) x ^ 2 = x ⬝ᵥ (c ^ 2 • (A * Aᵀ)) *ᵥ x := by
    intro x
    rw [linkCount_map, linkCount_isotropic hμ (Aᵀ *ᵥ x), mul_pow, Real.sq_sqrt (dot_self_nonneg _)]
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, dotProduct_mulVec x A,
      ← mulVec_transpose]
  obtain ⟨g, hg, H⟩ := (areas_exist_iff fun u v => linkCount (μ₀.map (A *ᵥ ·)) (u ⨯₃ v) ^ 2).2
    ⟨c ^ 2 • (A * Aᵀ), hPD.smul (by positivity), fun u v => hq _⟩
  exact ⟨g, hg, fun u v => (H u v).symm⟩

/-! ## A witness: the uniform distribution of directions in a ball -/

theorem reflect_reflect {v : Fin 3 → ℝ} (hv : v ≠ 0) (m : Fin 3 → ℝ) :
    reflect v (reflect v m) = m := by
  have hvv : v ⬝ᵥ v ≠ 0 := fun h => hv (dotProduct_self_eq_zero.1 h)
  have hr : reflect v m ⬝ᵥ v = -(m ⬝ᵥ v) := by
    simp only [reflect, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    field_simp; ring
  rw [reflect, hr]
  simp only [reflect]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp; ring

theorem reflect_dot_self {v : Fin 3 → ℝ} (hv : v ≠ 0) (m : Fin 3 → ℝ) :
    reflect v m ⬝ᵥ reflect v m = m ⬝ᵥ m := by
  rw [reflect_dot, reflect_reflect hv]

/-- The matrix of `reflect v`. -/
noncomputable def reflectMat (v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 - (2 / (v ⬝ᵥ v)) • vecMulVec v v

theorem reflect_eq_toLin (v : Fin 3 → ℝ) : reflect v = ⇑(toLin' (reflectMat v)) := by
  funext m
  ext i
  simp only [reflect, reflectMat, toLin'_apply, sub_mulVec, one_mulVec, smul_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  simp only [mulVec, vecMulVec, dotProduct, of_apply, Fin.sum_univ_three]
  ring

theorem reflectMat_sq {v : Fin 3 → ℝ} (hv : v ≠ 0) : reflectMat v * reflectMat v = 1 := by
  apply (toLin' (R := ℝ) (m := Fin 3) (n := Fin 3)).injective
  apply LinearMap.ext; intro m
  rw [toLin'_mul, LinearMap.comp_apply, ← reflect_eq_toLin, reflect_reflect hv, toLin'_one]
  rfl

theorem reflect_volume {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    (volume : Measure (Fin 3 → ℝ)).map (reflect v) = volume := by
  have hdet : (reflectMat v).det ^ 2 = 1 := by
    rw [sq, ← det_mul, reflectMat_sq hv, det_one]
  have habs : |(reflectMat v).det| = 1 := by
    have := sq_abs (reflectMat v).det
    nlinarith [abs_nonneg (reflectMat v).det]
  have hne : (reflectMat v).det ≠ 0 := by intro h; rw [h] at habs; simp at habs
  rw [reflect_eq_toLin, Real.map_matrix_volume_pi_eq_smul_volume_pi hne, abs_inv, habs]
  simp

/-- The unit ball of link directions. -/
def ball3 : Set (Fin 3 → ℝ) := {n | n ⬝ᵥ n ≤ 1}

/-- The uniform distribution of link directions and weights in the unit ball. -/
noncomputable def ballDirections : Measure (Fin 3 → ℝ) := volume.restrict ball3

theorem dot_continuous : Continuous fun n : Fin 3 → ℝ => n ⬝ᵥ n := by
  unfold dotProduct; fun_prop

theorem ball3_measurable : MeasurableSet ball3 :=
  measurableSet_le dot_continuous.measurable measurable_const

/-- **THEOREM** (an isotropic distribution exists). -/
theorem ballDirections_isotropic : Isotropic ballDirections := by
  intro v hv
  have hm : Measurable (reflect v) := (reflect_continuous v).measurable
  have hpre : reflect v ⁻¹' ball3 = ball3 := by
    ext n; simp [ball3, reflect_dot_self hv]
  unfold ballDirections
  calc (volume.restrict ball3).map (reflect v)
      = (volume.restrict (reflect v ⁻¹' ball3)).map (reflect v) := by rw [hpre]
    _ = (volume.map (reflect v)).restrict ball3 :=
        (Measure.restrict_map hm ball3_measurable).symm
    _ = volume.restrict ball3 := by rw [reflect_volume hv]

/-- **THEOREM** (its count is positive). `N(e₀) = ∫_{|n| ≤ 1} |n₀| dn > 0`. -/
theorem ballDirections_count_pos : 0 < linkCount ballDirections e₀ := by
  unfold linkCount ballDirections
  have hcompact : IsCompact ball3 := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact isClosed_le dot_continuous continuous_const
    · refine (Metric.isBounded_closedBall (x := (0 : Fin 3 → ℝ)) (r := 1)).subset fun n hn => ?_
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have hn' : n ⬝ᵥ n ≤ 1 := hn
      simp only [dotProduct, Fin.sum_univ_three] at hn'
      rw [Real.norm_eq_abs, abs_le]
      fin_cases i <;> simp <;> constructor <;>
        nlinarith [mul_self_nonneg (n 0), mul_self_nonneg (n 1), mul_self_nonneg (n 2)]
  have hf : Continuous fun n : Fin 3 → ℝ => |n ⬝ᵥ e₀| := by unfold dotProduct; fun_prop
  have hint : Integrable (fun n : Fin 3 → ℝ => |n ⬝ᵥ e₀|) (volume.restrict ball3) :=
    hf.continuousOn.integrableOn_compact hcompact
  rw [integral_pos_iff_support_of_nonneg (fun n => abs_nonneg _) hint]
  set lo : Fin 3 → ℝ := ![1 / 4, 0, 0]
  set hi : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
  set box : Set (Fin 3 → ℝ) := Set.pi Set.univ fun i => Set.Ioo (lo i) (hi i)
  have hbox : box ⊆ Function.support (fun n : Fin 3 → ℝ => |n ⬝ᵥ e₀|) ∩ ball3 := by
    intro n hn
    simp only [box, Set.mem_pi, Set.mem_univ, true_implies] at hn
    have h0 := hn 0; have h1 := hn 1; have h2 := hn 2
    simp [lo, hi] at h0 h1 h2
    refine ⟨?_, ?_⟩
    · simp [e₀]; linarith [h0.1]
    · show n ⬝ᵥ n ≤ 1
      simp only [dotProduct, Fin.sum_univ_three]
      nlinarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
  rw [Measure.restrict_apply' ball3_measurable]
  refine lt_of_lt_of_le ?_ (measure_mono hbox)
  rw [Real.volume_pi_Ioo]
  simp [Fin.prod_univ_three, lo, hi]
  norm_num

/-- **THEOREM** (the witness gives a metric). The uniform distribution of link directions in a
ball counts the Euclidean area, scaled by its Crofton constant. -/
theorem ballDirections_metric :
    ∃ g : Matrix (Fin 3) (Fin 3) ℝ, g.PosDef ∧
      ∀ u v, gram g u v = linkCount ballDirections (u ⨯₃ v) ^ 2 :=
  isotropic_links_metric ballDirections_isotropic ballDirections_count_pos

end Unification.RegistrationCore.LinkCrofton

#print axioms Unification.RegistrationCore.LinkCrofton.linkCount_atoms
#print axioms Unification.RegistrationCore.LinkCrofton.atomCount_cubic
#print axioms Unification.RegistrationCore.LinkCrofton.exists_orth
#print axioms Unification.RegistrationCore.LinkCrofton.dot_self_nonneg
#print axioms Unification.RegistrationCore.LinkCrofton.cross_cross_self
#print axioms Unification.RegistrationCore.LinkCrofton.cross_surj
#print axioms Unification.RegistrationCore.LinkCrofton.qform_parallelogram
#print axioms Unification.RegistrationCore.LinkCrofton.qform_smul
#print axioms Unification.RegistrationCore.LinkCrofton.atomCount_not_quadratic
#print axioms Unification.RegistrationCore.LinkCrofton.finite_links_not_metric
#print axioms Unification.RegistrationCore.LinkCrofton.finite_measure_links_not_metric
#print axioms Unification.RegistrationCore.LinkCrofton.reflect_dot
#print axioms Unification.RegistrationCore.LinkCrofton.reflect_continuous
#print axioms Unification.RegistrationCore.LinkCrofton.linkCount_reflect
#print axioms Unification.RegistrationCore.LinkCrofton.linkCount_smul_e₀
#print axioms Unification.RegistrationCore.LinkCrofton.linkCount_isotropic
#print axioms Unification.RegistrationCore.LinkCrofton.cross_self_dot
#print axioms Unification.RegistrationCore.LinkCrofton.isotropic_links_metric
#print axioms Unification.RegistrationCore.LinkCrofton.linkCount_map
#print axioms Unification.RegistrationCore.LinkCrofton.linear_image_links_metric
#print axioms Unification.RegistrationCore.LinkCrofton.reflect_reflect
#print axioms Unification.RegistrationCore.LinkCrofton.reflect_dot_self
#print axioms Unification.RegistrationCore.LinkCrofton.reflect_eq_toLin
#print axioms Unification.RegistrationCore.LinkCrofton.reflectMat_sq
#print axioms Unification.RegistrationCore.LinkCrofton.reflect_volume
#print axioms Unification.RegistrationCore.LinkCrofton.dot_continuous
#print axioms Unification.RegistrationCore.LinkCrofton.ball3_measurable
#print axioms Unification.RegistrationCore.LinkCrofton.ballDirections_isotropic
#print axioms Unification.RegistrationCore.LinkCrofton.ballDirections_count_pos
#print axioms Unification.RegistrationCore.LinkCrofton.ballDirections_metric
