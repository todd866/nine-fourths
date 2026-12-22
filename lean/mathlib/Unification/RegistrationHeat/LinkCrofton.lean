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

**A link direction with weight of its own: never a metric.**
* `atom_kink` (THEOREM): if `μ` gives weight `a = μ{b}` to one link direction `b` and every count
  is integrable, then for `b · x₀ = 0` and `t ≥ 0`,
  `N(x₀ + tb) + N(x₀ − tb) − 2N(x₀) ≥ 2a (b · b) t`: a kink of first order in `t` across the plane
  `b · x = 0`.
* `kink_not_quadratic` (THEOREM): for `N² = q` positive definite the same second difference is of
  order `t²` (the parallelogram law for `q`), so such a kink at `x₀ ≠ 0` is no ellipsoid norm's.
* `atom_not_quadratic`, `atom_links_not_metric`, `metric_links_no_atom` (THEOREMS): if `μ{b} ≠ 0`
  for some `b ≠ 0`, `N²` is not a positive-definite quadratic form and no metric has these areas.
  No moment hypothesis is needed: if `N²` is a positive-definite quadratic form, every count is
  finite and positive off zero, so every count is integrable and the atom finite. **A metric exists
  only if no nonzero link direction carries weight of its own** (`metric_links_no_atom`). READING:
  a metric's exchange gives no single link vector `b ≠ 0` weight of its own.
* `quadratic_of_metric` (THEOREM): if a positive-definite metric has the areas `N(u × v)`, then
  `N²` is a positive-definite quadratic form in the bivector (`areas_exist_iff` with `cross_surj`).
* `linkCount_atoms`, `atomCount_cubic` (THEOREMS): for `μ = Σᵢ wᵢ δ_{nᵢ}`, `N(x) = Σᵢ wᵢ |nᵢ · x|`
  (the support function of a zonotope); unit links along `e₀, e₁, e₂` give section R's
  `cubicLinkArea`, `|x₀| + |x₁| + |x₂|`.
* `atomCount_not_quadratic`, `finite_links_not_metric`, `finite_measure_links_not_metric`
  (THEOREMS): the finite case.

**Near a metric.**
* `parallelogram_defect_le` (THEOREM): a count within relative error `ε` of `‖x‖_H = √(xᵀHx)`
  misses the parallelogram law by at most `4(2ε + ε²)(‖x‖_H² + ‖y‖_H²)`.
* `sixDir`, `sixAxes`; `sixAxes_mean`, `sixAxes_covariance`, `linkCount_sixAxes`,
  `sixAxes_not_metric` (THEOREMS):
  `sixAxes`, the six links `±eᵢ` with weight `1/6` each, has mean zero and covariance `(u · v)/3`,
  yet counts `cubicLinkArea / 3`, which is no metric's area. A covariance proportional to the
  identity does not give a metric.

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
zonoid (Alexandrov; Petty; Schneider, *Convex Bodies*, §3.5); it is NOT SHOWN here beyond its
consequence `metric_links_no_atom`.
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

/-! ## A link direction with weight of its own -/

variable {μ : Measure (Fin 3 → ℝ)}

/-- **THEOREM** (an atom gives a first-order kink). If every count is integrable and `b · x₀ = 0`,
the symmetric second difference of the count along `b` at step `t ≥ 0` is at least
`2 μ{b} (b · b) t`. -/
theorem atom_kink (hI : ∀ x, Integrable (fun m : Fin 3 → ℝ => |m ⬝ᵥ x|) μ) {b x₀ : Fin 3 → ℝ}
    (horth : b ⬝ᵥ x₀ = 0) {t : ℝ} (ht : 0 ≤ t) :
    2 * linkCount μ x₀ + 2 * (μ.real {b} * (b ⬝ᵥ b)) * t ≤
      linkCount μ (x₀ + t • b) + linkCount μ (x₀ - t • b) := by
  have hD : ∀ m : Fin 3 → ℝ, 0 ≤ |m ⬝ᵥ (x₀ + t • b)| + |m ⬝ᵥ (x₀ - t • b)| - 2 * |m ⬝ᵥ x₀| := by
    intro m
    have := abs_add_le (m ⬝ᵥ (x₀ + t • b)) (m ⬝ᵥ (x₀ - t • b))
    rw [show m ⬝ᵥ (x₀ + t • b) + m ⬝ᵥ (x₀ - t • b) = 2 * (m ⬝ᵥ x₀) by
      simp only [dotProduct_add, dotProduct_sub]; ring, abs_mul, abs_two] at this
    linarith
  have hb : |b ⬝ᵥ (x₀ + t • b)| + |b ⬝ᵥ (x₀ - t • b)| - 2 * |b ⬝ᵥ x₀| = 2 * t * (b ⬝ᵥ b) := by
    simp [dotProduct_add, dotProduct_sub, dotProduct_smul, horth, abs_of_nonneg ht,
      abs_of_nonneg (dot_self_nonneg b)]; ring
  have h := setIntegral_le_integral (s := {b}) (((hI _).fun_add (hI _)).sub' ((hI _).const_mul 2))
    (Filter.Eventually.of_forall hD)
  rw [integral_singleton, hb, integral_sub ((hI _).fun_add (hI _)) ((hI _).const_mul 2),
    integral_add (hI _) (hI _), integral_const_mul, smul_eq_mul] at h
  unfold linkCount; linarith

/-- **THEOREM** (a first-order kink is no ellipsoid norm's). If `N(x₀) ≥ 0` at `x₀ ≠ 0` and the
symmetric second difference of `N` at `x₀` along `b` is at least `2Kt` for every `t > 0`, with
`K > 0`, then `N²` is not a positive-definite quadratic form: for `N² = q` the same difference is
of order `t²`. -/
theorem kink_not_quadratic {N : (Fin 3 → ℝ) → ℝ} {x₀ b : Fin 3 → ℝ} (hx₀ : x₀ ≠ 0)
    (hN₀ : 0 ≤ N x₀) {K : ℝ} (hK : 0 < K)
    (kink : ∀ t : ℝ, 0 < t → 2 * N x₀ + 2 * K * t ≤ N (x₀ + t • b) + N (x₀ - t • b)) :
    ¬ ∃ h : Matrix (Fin 3) (Fin 3) ℝ, h.PosDef ∧ ∀ x, N x ^ 2 = x ⬝ᵥ h *ᵥ x := by
  rintro ⟨h, hh, hq⟩
  have hC : 0 < N x₀ := hN₀.lt_of_ne fun e => by
    simpa [← hq, ← e] using hh.dotProduct_mulVec_pos hx₀
  obtain ⟨t, ht, hlt⟩ := exists_pos_mul_lt (mul_pos hC hK) |b ⬝ᵥ h *ᵥ b|
  have par : N (x₀ + t • b) ^ 2 + N (x₀ - t • b) ^ 2 =
      2 * N x₀ ^ 2 + 2 * t ^ 2 * (b ⬝ᵥ h *ᵥ b) := by
    rw [hq, hq, hq, qform_parallelogram, qform_smul]; ring
  nlinarith [pow_le_pow_left₀ (by positivity) (kink t ht) 2, mul_lt_mul_of_pos_left hlt ht,
    sq_nonneg (N (x₀ + t • b) - N (x₀ - t • b)), mul_pos (mul_pos hC hK) ht, sq_nonneg (K * t),
    mul_le_mul_of_nonneg_left (le_abs_self (b ⬝ᵥ h *ᵥ b)) (sq_nonneg t)]

/-- **THEOREM** (an atom obstructs an ellipsoid). If `μ{b} ≠ 0` for some `b ≠ 0`, `N²` is not a
positive-definite quadratic form. No moment hypothesis is needed: if `N²` is a positive-definite
quadratic form, every count is finite and positive off zero, so every count is integrable and the
atom finite. -/
theorem atom_not_quadratic {b : Fin 3 → ℝ} (hb : b ≠ 0) (ha : μ {b} ≠ 0) :
    ¬ ∃ h : Matrix (Fin 3) (Fin 3) ℝ, h.PosDef ∧ ∀ x, linkCount μ x ^ 2 = x ⬝ᵥ h *ᵥ x := by
  rintro ⟨h, hh, hq⟩
  have hI : ∀ x, Integrable (fun m : Fin 3 → ℝ => |m ⬝ᵥ x|) μ := fun x => by
    by_contra hx
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    simpa [← hq, linkCount, integral_undef hx] using hh.dotProduct_mulVec_pos hx0
  have hbb : 0 < b ⬝ᵥ b :=
    (dot_self_nonneg b).lt_of_ne fun e => hb (dotProduct_self_eq_zero.1 e.symm)
  have hfin : μ {b} < ⊤ :=
    (measure_mono (Set.singleton_subset_iff.2 (by simp [le_abs_self]))).trans_lt
      ((hI b).measure_norm_ge_lt_top hbb)
  obtain ⟨x₀, hx₀, horth⟩ := exists_orth b
  exact kink_not_quadratic (N := linkCount μ) hx₀ (integral_nonneg fun _ => abs_nonneg _)
    (mul_pos (ENNReal.toReal_pos ha hfin.ne) hbb) (fun t ht => atom_kink hI horth ht.le) ⟨h, hh, hq⟩

/-- **THEOREM**. If a metric has the areas `N(u × v)`, then `N²` is a positive-definite quadratic
form in the bivector. -/
theorem quadratic_of_metric {N : (Fin 3 → ℝ) → ℝ}
    (hm : ∃ g : Matrix (Fin 3) (Fin 3) ℝ, g.PosDef ∧ ∀ u v, gram g u v = N (u ⨯₃ v) ^ 2) :
    ∃ h : Matrix (Fin 3) (Fin 3) ℝ, h.PosDef ∧ ∀ x, N x ^ 2 = x ⬝ᵥ h *ᵥ x := by
  obtain ⟨g, hg, H⟩ := hm
  obtain ⟨h, hh, hA⟩ :=
    (areas_exist_iff fun u v => N (u ⨯₃ v) ^ 2).1 ⟨g, hg, fun u v => (H u v).symm⟩
  refine ⟨h, hh, fun x => ?_⟩
  obtain ⟨u, v, rfl⟩ := cross_surj x
  exact hA u v

/-- **THEOREM** (an exchange with an atom gives no metric). If `μ{b} ≠ 0` for some `b ≠ 0`, no
metric has the link counts as its areas. -/
theorem atom_links_not_metric {b : Fin 3 → ℝ} (hb : b ≠ 0) (ha : μ {b} ≠ 0) :
    ¬ ∃ g : Matrix (Fin 3) (Fin 3) ℝ, g.PosDef ∧ ∀ u v, gram g u v = linkCount μ (u ⨯₃ v) ^ 2 :=
  fun hm => atom_not_quadratic hb ha (quadratic_of_metric hm)

/-- **THEOREM** (a metric's exchange has no atom off the origin). -/
theorem metric_links_no_atom
    (hm : ∃ g : Matrix (Fin 3) (Fin 3) ℝ, g.PosDef ∧ ∀ u v, gram g u v = linkCount μ (u ⨯₃ v) ^ 2)
    {b : Fin 3 → ℝ} (hb : b ≠ 0) : μ {b} = 0 :=
  of_not_not fun ha => atom_links_not_metric hb ha hm

/-- **THEOREM** (finitely many link directions: the squared count is never a positive-definite
quadratic form). The finite case of `atom_not_quadratic`. -/
theorem atomCount_not_quadratic {ι : Type*} [Fintype ι] (n : ι → Fin 3 → ℝ) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (i₀ : ι) (hw0 : 0 < w i₀) (hn0 : n i₀ ≠ 0) :
    ¬ ∃ h : Matrix (Fin 3) (Fin 3) ℝ, h.PosDef ∧ ∀ x, atomCount n w x ^ 2 = x ⬝ᵥ h *ᵥ x := by
  have e : atomCount n w =
      linkCount (Measure.sum fun i => ((w i).toNNReal : ENNReal) • Measure.dirac (n i)) := by
    funext x; rw [linkCount_atoms]; congr; funext i; exact (Real.coe_toNNReal _ (hw i)).symm
  rw [e]
  refine atom_not_quadratic hn0 fun h0 => (not_le.2 hw0) ?_
  rw [Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_zero_iff] at h0
  simpa using h0 i₀

/-- **THEOREM** (finitely many link directions give no metric). No positive-definite form has as
the area of every parallelogram the link count of finitely many directions. -/
theorem finite_links_not_metric {ι : Type*} [Fintype ι] (n : ι → Fin 3 → ℝ) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (i₀ : ι) (hw0 : 0 < w i₀) (hn0 : n i₀ ≠ 0) :
    ¬ ∃ g : Matrix (Fin 3) (Fin 3) ℝ, g.PosDef ∧
      ∀ u v, gram g u v = atomCount n w (u ⨯₃ v) ^ 2 :=
  fun hm => atomCount_not_quadratic n w hw i₀ hw0 hn0 (quadratic_of_metric hm)

/-- **THEOREM** (the same for a measure with finitely many atoms). -/
theorem finite_measure_links_not_metric {ι : Type*} [Fintype ι] (n : ι → Fin 3 → ℝ)
    (w : ι → NNReal) (i₀ : ι) (hw0 : 0 < w i₀) (hn0 : n i₀ ≠ 0) :
    ¬ ∃ g : Matrix (Fin 3) (Fin 3) ℝ, g.PosDef ∧ ∀ u v, gram g u v =
      linkCount (Measure.sum fun i => (w i : ENNReal) • Measure.dirac (n i)) (u ⨯₃ v) ^ 2 := by
  simp only [linkCount_atoms]
  exact finite_links_not_metric n _ (fun i => (w i).2) i₀ (by exact_mod_cast hw0) hn0

/-- **THEOREM** (a near-metric count nearly obeys the parallelogram law). If `H` is positive
semidefinite and `|N x − ‖x‖_H| ≤ ε ‖x‖_H` for every `x`, where `‖x‖_H = √(xᵀHx)`, then
`|N(x + y)² + N(x − y)² − 2N(x)² − 2N(y)²| ≤ 4(2ε + ε²)(‖x‖_H² + ‖y‖_H²)`. No sign condition on
`ε` is needed (for `ε < 0` the hypothesis forces `N = 0` and `xᵀHx = 0`). -/
theorem parallelogram_defect_le {n : ℕ} {N : (Fin n → ℝ) → ℝ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) {ε : ℝ}
    (hN : ∀ x, |N x - Real.sqrt (x ⬝ᵥ H *ᵥ x)| ≤ ε * Real.sqrt (x ⬝ᵥ H *ᵥ x))
    (x y : Fin n → ℝ) :
    |N (x + y) ^ 2 + N (x - y) ^ 2 - 2 * N x ^ 2 - 2 * N y ^ 2| ≤
      4 * (2 * ε + ε ^ 2) * (x ⬝ᵥ H *ᵥ x + y ⬝ᵥ H *ᵥ y) := by
  have key : ∀ a s : ℝ, 0 ≤ s → |a - s| ≤ ε * s → |a ^ 2 - s ^ 2| ≤ (2 * ε + ε ^ 2) * s ^ 2 := by
    intro a s hs h
    obtain ⟨h1, h2⟩ := abs_le.1 h
    have h1' := neg_le_iff_add_nonneg.1 h1
    have h2' := sub_nonneg.2 h2
    rw [abs_le]; constructor <;> nlinarith [mul_nonneg hs h1', mul_nonneg hs h2',
      mul_nonneg h1' h2', sq_nonneg (a - s)]
  have pt : ∀ z, |N z ^ 2 - z ⬝ᵥ H *ᵥ z| ≤ (2 * ε + ε ^ 2) * (z ⬝ᵥ H *ᵥ z) := fun z => by
    have hq : 0 ≤ z ⬝ᵥ H *ᵥ z := by simpa using hH.dotProduct_mulVec_nonneg z
    simpa [Real.sq_sqrt hq] using key _ _ (Real.sqrt_nonneg _) (hN z)
  have par : (x + y) ⬝ᵥ H *ᵥ (x + y) + (x - y) ⬝ᵥ H *ᵥ (x - y) =
      2 * (x ⬝ᵥ H *ᵥ x) + 2 * (y ⬝ᵥ H *ᵥ y) := by
    simp only [mulVec_add, mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct,
      sub_dotProduct]; ring
  have := congrArg (HMul.hMul (2 * ε + ε ^ 2)) par
  obtain ⟨a1, a2⟩ := abs_le.1 (pt (x + y)); obtain ⟨b1, b2⟩ := abs_le.1 (pt (x - y))
  obtain ⟨c1, c2⟩ := abs_le.1 (pt x); obtain ⟨d1, d2⟩ := abs_le.1 (pt y)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The six cubic link directions `±eᵢ`. -/
def sixDir : Fin 6 → Fin 3 → ℝ :=
  ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1, -Pi.single 0 1, -Pi.single 1 1, -Pi.single 2 1]

/-- The six cubic link directions, each with weight `1/6`. -/
noncomputable def sixAxes : Measure (Fin 3 → ℝ) :=
  Measure.sum fun i : Fin 6 => ((1 / 6 : NNReal) : ENNReal) • Measure.dirac (sixDir i)

/-- **THEOREM**. The six directions have mean zero. -/
theorem sixAxes_mean (u : Fin 3 → ℝ) : ∫ n, n ⬝ᵥ u ∂sixAxes = 0 := by
  rw [sixAxes, integral_sum_dirac fun _ => ENNReal.coe_ne_top, tsum_fintype]
  simp [Fin.sum_univ_succ, sixDir]; ring

/-- **THEOREM** (covariance proportional to the identity). `∫ (n · u)(n · v) = (u · v)/3`. -/
theorem sixAxes_covariance (u v : Fin 3 → ℝ) :
    ∫ n, (n ⬝ᵥ u) * (n ⬝ᵥ v) ∂sixAxes = (u ⬝ᵥ v) / 3 := by
  rw [sixAxes, integral_sum_dirac fun _ => ENNReal.coe_ne_top, tsum_fintype]
  simp [Fin.sum_univ_succ, sixDir, dotProduct]; ring

/-- **THEOREM**. The six directions count the cubic link area, `N(x) = cubicLinkArea x / 3`. -/
theorem linkCount_sixAxes (x : Fin 3 → ℝ) : linkCount sixAxes x = cubicLinkArea x / 3 := by
  rw [sixAxes, linkCount_atoms]
  simp [atomCount, sixDir, cubicLinkArea, Fin.sum_univ_succ]; ring

/-- **THEOREM** (a covariance proportional to the identity does not give a metric). `sixAxes`
has mean zero and covariance `(u · v)/3` (`sixAxes_mean`, `sixAxes_covariance`), yet no metric has its counts as areas. -/
theorem sixAxes_not_metric :
    ¬ ∃ g : Matrix (Fin 3) (Fin 3) ℝ, g.PosDef ∧
      ∀ u v, gram g u v = linkCount sixAxes (u ⨯₃ v) ^ 2 :=
  finite_measure_links_not_metric sixDir (fun _ => 1 / 6) 0 (by norm_num) (by simp [sixDir])

/-! ## A continuum of directions -/

/-- The reflection in the plane orthogonal to `v`. -/
noncomputable def reflect (v m : Fin 3 → ℝ) : Fin 3 → ℝ := m - (2 * (m ⬝ᵥ v) / (v ⬝ᵥ v)) • v

/-- An isotropic direction distribution: invariant under every reflection. -/
def Isotropic (μ : Measure (Fin 3 → ℝ)) : Prop :=
  ∀ v : Fin 3 → ℝ, v ≠ 0 → μ.map (reflect v) = μ

theorem reflect_dot (v m x : Fin 3 → ℝ) : reflect v m ⬝ᵥ x = m ⬝ᵥ reflect v x := by
  simp only [reflect, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm x v]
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
  have hmm : m ⬝ᵥ m = r ^ 2 := by simp [m, dotProduct_smul]; ring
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
#print axioms Unification.RegistrationCore.LinkCrofton.atom_kink
#print axioms Unification.RegistrationCore.LinkCrofton.kink_not_quadratic
#print axioms Unification.RegistrationCore.LinkCrofton.atom_not_quadratic
#print axioms Unification.RegistrationCore.LinkCrofton.quadratic_of_metric
#print axioms Unification.RegistrationCore.LinkCrofton.atom_links_not_metric
#print axioms Unification.RegistrationCore.LinkCrofton.metric_links_no_atom
#print axioms Unification.RegistrationCore.LinkCrofton.atomCount_not_quadratic
#print axioms Unification.RegistrationCore.LinkCrofton.finite_links_not_metric
#print axioms Unification.RegistrationCore.LinkCrofton.finite_measure_links_not_metric
#print axioms Unification.RegistrationCore.LinkCrofton.parallelogram_defect_le
#print axioms Unification.RegistrationCore.LinkCrofton.sixAxes_mean
#print axioms Unification.RegistrationCore.LinkCrofton.sixAxes_covariance
#print axioms Unification.RegistrationCore.LinkCrofton.linkCount_sixAxes
#print axioms Unification.RegistrationCore.LinkCrofton.sixAxes_not_metric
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
