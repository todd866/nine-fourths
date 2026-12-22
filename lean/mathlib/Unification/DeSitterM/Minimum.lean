import Mathlib

/-!
# A minimum from energy comparisons: the stability arguments of the frontier de Sitter model

Section 5 of De Luca, Silverstein and Torroba (arXiv:2612.30255; census `docs/DESITTER_M_CENSUS.md`, PDF pages below)
argues twice that the minimum of the reference potential survives when every field may move. Both arguments are general
statements about a continuous function on a compact region, proved here with the numbers left as inputs.

1. **Boundary competitors (Section 1).** If every boundary point of a compact region has a point of the region with lower
   energy, the minimum over the region is interior and is a local minimum (`exists_isLocalMin_of_competitor`). With an
   energy known only to within a band `|V - V₀| ≤ ε`, the two tests of (5.31), p. 51, give an interior local minimum of
   positive energy, bracketed by `V₀ - ε` below and by any trial value `V₀ + ε` above (`two_step`).
2. **The valley floor (Section 2).** Sec. 5.2, pp. 49–50: a minimum along the floor `χ*(φ)` of a valley is a minimum in
   both fields together (`valley_min`). The valley must have one radius for all nearby `φ`, and `χ*` must be continuous
   at the floor's minimum. The paper uses both without stating them.
3. **Forces against curvature (Section 3).** Sec. 5.1, (5.25)–(5.29), pp. 47–48. `Comparison` records, for a function `V`
   on two groups of fields, a box `‖ξ‖ ≤ R₁`, `‖η‖ ≤ R₂`, the forces `j`, and a comparison matrix
   `M = [[M₁₁, -m], [-m, M₂₂]]`, as two INPUTs: the energy is at least `E₀ - j·r + ½ rᵀ M r` on the box (`lower`), and at
   each face the outward derivative is at least `Rᵢ (M r - j)ᵢ` (`face₁`, `face₂`, the paper's footnote 20). If `M` is
   positive definite and `(M R - j)ᵢ > 0`, there is a local minimum inside the box, with energy at least
   `E₀ - ½ jᵀ M⁻¹ j` (`Comparison.exists_min`). This is the lower half of (5.29); the location `r ≤ M⁻¹ j` is not proved. The paper proves the existence by Brouwer's theorem for the saddle of
   `E(v, p)` (minimum in `v`, maximum in the warp modes `p`); here `V` is one function, the energy after the warp
   constraint is solved, so the inputs are bounds on that function. They are not the paper's bounds on `(E_v, -E_p)` at
   the origin: eliminating `p` adds `m j_p / M_pp` to the force on the fields it mixes with, which in a two-mode quadratic
   with the numbers of (5.25), all of `j₂` on a warp mode, is about nine times `j₁`. Larger forces or a weaker matrix keep the inputs true
   (`Comparison.weaken`).
4. **Hessians (Section 4).** A form bounded below by `μ ‖x‖²` and perturbed by at most `ε ‖x‖²` is bounded below by
   `(μ - ε) ‖x‖²` (`posDef_of_perturb`). A form bounded below by `M` on the two group norms is positive away from zero when
   `M₁₁ > 0` and `m² < M₁₁ M₂₂` (`block_pos`, (5.27): "the mixing is too weak"). Solving the warp constraint, `E_pp ≤ 0`, cannot lower
   the quadratic energy below its value at `p = 0` (`warp_raises`, (5.28)).
-/

noncomputable section

namespace Unification.DeSitterM

open Filter Topology Set Metric

/-! ## Section 1: boundary competitors -/

/-- **A compact region whose boundary points all have lower competitors has an interior minimum.** -/
theorem exists_isLocalMin_of_competitor {X : Type*} [TopologicalSpace X] {K U : Set X} {V : X → ℝ}
    (hK : IsCompact K) (hne : K.Nonempty) (hU : IsOpen U) (hUK : U ⊆ K) (hV : ContinuousOn V K)
    (hb : ∀ z ∈ K \ U, ∃ z' ∈ K, V z' < V z) :
    ∃ z ∈ U, IsLocalMin V z ∧ ∀ y ∈ K, V z ≤ V y := by
  obtain ⟨z, hzK, hmin⟩ := hK.exists_isMinOn hne hV
  rw [isMinOn_iff] at hmin
  have hzU : z ∈ U := by
    by_contra h
    obtain ⟨z', hz', hlt⟩ := hb z ⟨hzK, h⟩
    exact absurd hlt (not_lt.mpr (hmin z' hz'))
  exact ⟨z, hzU, Filter.mem_of_superset (hU.mem_nhds hzU) fun y hy => hmin y (hUK hy), hmin⟩

/-- **(5.31).** INPUT `band`: the relaxed energy `V` lies within `ε` of the homogeneous potential `V₀` on the region. If
`V₀ - ε > 0` throughout, and every boundary point has a trial with `V₀ + ε` below its `V₀ - ε`, then `V` has an
interior local minimum, it is the minimum over the region, its energy is positive, and it lies between `V₀ - ε` there and
`V₀ + ε` at every point of the region. -/
theorem two_step {X : Type*} [TopologicalSpace X] {K U : Set X} {V V₀ ε : X → ℝ}
    (hK : IsCompact K) (hne : K.Nonempty) (hU : IsOpen U) (hUK : U ⊆ K) (hV : ContinuousOn V K)
    (band : ∀ z ∈ K, |V z - V₀ z| ≤ ε z) (pos : ∀ z ∈ K, ε z < V₀ z)
    (edge : ∀ z ∈ K \ U, ∃ t ∈ K, V₀ t + ε t < V₀ z - ε z) :
    ∃ z ∈ U, IsLocalMin V z ∧ 0 < V z ∧ (∀ y ∈ K, V z ≤ V y) ∧ V₀ z - ε z ≤ V z ∧
      ∀ t ∈ K, V z ≤ V₀ t + ε t := by
  have hb : ∀ z ∈ K \ U, ∃ z' ∈ K, V z' < V z := fun z hz => by
    obtain ⟨t, ht, hlt⟩ := edge z hz
    have h1 := abs_le.mp (band z hz.1)
    have h2 := abs_le.mp (band t ht)
    exact ⟨t, ht, by linarith [h1.1, h2.2]⟩
  obtain ⟨z, hzU, hloc, hmin⟩ := exists_isLocalMin_of_competitor hK hne hU hUK hV hb
  have hz := abs_le.mp (band z (hUK hzU))
  refine ⟨z, hzU, hloc, by linarith [pos z (hUK hzU), hz.1], hmin, by linarith [hz.1], fun t ht => ?_⟩
  linarith [hmin t ht, (abs_le.mp (band t ht)).2]

/-! ## Section 2: the valley floor -/

/-- **Sec. 5.2: a minimum along the valley floor is a minimum in both fields.** INPUT `valley`: for every `φ'` within
`r` of `φ`, the profile `χ φ'` minimises the energy over profiles within `r` of it. If `χ` is continuous at `φ` and the
floor `φ' ↦ f (φ', χ φ')` has a local minimum at `φ`, then `f` has a local minimum at `(φ, χ φ)`. -/
theorem valley_min {P Q : Type*} [PseudoMetricSpace P] [PseudoMetricSpace Q] {f : P × Q → ℝ} {χ : P → Q} {φ : P}
    {r : ℝ} (hr : 0 < r) (valley : ∀ p, dist p φ < r → ∀ q, dist q (χ p) < r → f (p, χ p) ≤ f (p, q))
    (hχ : ContinuousAt χ φ) (floor : IsLocalMin (fun p => f (p, χ p)) φ) : IsLocalMin f (φ, χ φ) := by
  have hr2 : 0 < r / 2 := by positivity
  have e1 : ∀ᶠ p in 𝓝 φ, dist p φ < r := Metric.eventually_nhds_iff.mpr ⟨r, hr, fun _ h => h⟩
  have e3 : ∀ᶠ q in 𝓝 (χ φ), dist q (χ φ) < r / 2 := Metric.eventually_nhds_iff.mpr ⟨r / 2, hr2, fun _ h => h⟩
  have e2 : ∀ᶠ p in 𝓝 φ, dist (χ p) (χ φ) < r / 2 := hχ.tendsto.eventually e3
  have e4 : ∀ᶠ p in 𝓝 φ, f (φ, χ φ) ≤ f (p, χ p) := floor
  have h := (Filter.Tendsto.eventually (continuousAt_fst (p := (φ, χ φ))) (e1.and (e2.and e4))).and
    (Filter.Tendsto.eventually (continuousAt_snd (p := (φ, χ φ))) e3)
  show ∀ᶠ z in 𝓝 (φ, χ φ), f (φ, χ φ) ≤ f z
  filter_upwards [h] with z hz
  obtain ⟨⟨h1, h2, h4⟩, h3⟩ := hz
  refine h4.trans (valley z.1 h1 z.2 ?_)
  calc dist z.2 (χ z.1) ≤ dist z.2 (χ φ) + dist (χ φ) (χ z.1) := dist_triangle _ _ _
    _ < r := by rw [dist_comm (χ φ)]; linarith

/-! ## Section 3: forces against curvature -/

/-- A function whose derivative at `1` is positive is lower somewhere in `(0, 1)`. -/
theorem exists_lt_of_hasDerivAt_pos {g : ℝ → ℝ} {c : ℝ} (h : HasDerivAt g c 1) (hc : 0 < c) :
    ∃ t, 0 < t ∧ t < 1 ∧ g t < g 1 := by
  have hs : Tendsto (slope g 1) (𝓝[<] (1 : ℝ)) (𝓝 c) :=
    (hasDerivAt_iff_tendsto_slope.mp h).mono_left
      (nhdsWithin_mono _ fun x (hx : x < 1) => Set.mem_compl_singleton_iff.mpr (ne_of_lt hx))
  have e1 : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 < slope g 1 t := Filter.Tendsto.eventually hs (lt_mem_nhds hc)
  have e2 : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 < t :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have e3 : ∀ᶠ t in 𝓝[<] (1 : ℝ), t < 1 := self_mem_nhdsWithin
  obtain ⟨t, h1, h2, h3⟩ := (e1.and (e2.and e3)).exists
  refine ⟨t, h2, h3, ?_⟩
  rw [slope_def_field] at h1
  rcases div_pos_iff.mp h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith

/-- **Completing the square, (5.29).** For `M = [[M₁₁, -m], [-m, M₂₂]]` positive definite and every real `r`,
`jᵀ r - ½ rᵀ M r ≤ ½ jᵀ M⁻¹ j`. -/
theorem quad_le (j₁ j₂ M₁₁ M₂₂ m r₁ r₂ : ℝ) (hM₂ : 0 < M₂₂) (hdet : 0 < M₁₁ * M₂₂ - m ^ 2) :
    j₁ * r₁ + j₂ * r₂ - (M₁₁ * r₁ ^ 2 - 2 * m * r₁ * r₂ + M₂₂ * r₂ ^ 2) / 2 ≤
      (M₂₂ * j₁ ^ 2 + 2 * m * j₁ * j₂ + M₁₁ * j₂ ^ 2) / (2 * (M₁₁ * M₂₂ - m ^ 2)) := by
  have key : M₂₂ * (2 * (M₁₁ * M₂₂ - m ^ 2)) *
      ((M₂₂ * j₁ ^ 2 + 2 * m * j₁ * j₂ + M₁₁ * j₂ ^ 2) / (2 * (M₁₁ * M₂₂ - m ^ 2)) -
        (j₁ * r₁ + j₂ * r₂ - (M₁₁ * r₁ ^ 2 - 2 * m * r₁ * r₂ + M₂₂ * r₂ ^ 2) / 2)) =
      (M₂₂ * (M₁₁ * r₁ - m * r₂ - j₁) + m * (M₂₂ * r₂ - m * r₁ - j₂)) ^ 2 +
        (M₁₁ * M₂₂ - m ^ 2) * (M₂₂ * r₂ - m * r₁ - j₂) ^ 2 := by
    have hS : (M₂₂ * j₁ ^ 2 + 2 * m * j₁ * j₂ + M₁₁ * j₂ ^ 2) / (2 * (M₁₁ * M₂₂ - m ^ 2)) *
        (2 * (M₁₁ * M₂₂ - m ^ 2)) = M₂₂ * j₁ ^ 2 + 2 * m * j₁ * j₂ + M₁₁ * j₂ ^ 2 :=
      div_mul_cancel₀ _ (by positivity)
    linear_combination M₂₂ * hS
  have h0 : 0 ≤ (M₂₂ * (M₁₁ * r₁ - m * r₂ - j₁) + m * (M₂₂ * r₂ - m * r₁ - j₂)) ^ 2 +
      (M₁₁ * M₂₂ - m ^ 2) * (M₂₂ * r₂ - m * r₁ - j₂) ^ 2 := by positivity
  rw [← key] at h0
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (by positivity)).mp h0)

/-- The box `‖ξ‖ ≤ R₁`, `‖η‖ ≤ R₂` of (5.25). -/
def box {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] (R₁ R₂ : ℝ) : Set (E₁ × E₂) :=
  closedBall 0 R₁ ×ˢ closedBall 0 R₂

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- **The INPUTs of Sec. 5.1.** An energy `V` on two groups of fields, a trial energy `E₀`, forces `j₁, j₂`, a comparison
matrix `[[M₁₁, -m], [-m, M₂₂]]` with `m ≥ 0`, and a box on which the bounds hold. -/
structure Comparison (E₁ E₂ : Type*) [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] where
  V : E₁ × E₂ → ℝ
  E₀ : ℝ
  j₁ : ℝ
  j₂ : ℝ
  M₁₁ : ℝ
  M₂₂ : ℝ
  m : ℝ
  R₁ : ℝ
  R₂ : ℝ
  m_nonneg : 0 ≤ m
  R₁_pos : 0 < R₁
  R₂_pos : 0 < R₂
  cont : ContinuousOn V (box R₁ R₂)
  /-- INPUT: the Hessian bounds integrated twice from the trial point. -/
  lower : ∀ z ∈ box R₁ R₂, E₀ - j₁ * ‖z.1‖ - j₂ * ‖z.2‖ +
    (M₁₁ * ‖z.1‖ ^ 2 - 2 * m * ‖z.1‖ * ‖z.2‖ + M₂₂ * ‖z.2‖ ^ 2) / 2 ≤ V z
  /-- INPUT: on the face `‖ξ‖ = R₁` the outward derivative is at least `R₁ (M r - j)₁`. -/
  face₁ : ∀ z ∈ box R₁ R₂, ‖z.1‖ = R₁ → ∃ c, HasDerivAt (fun t : ℝ => V (t • z.1, z.2)) c 1 ∧
    R₁ * (M₁₁ * R₁ - m * ‖z.2‖ - j₁) ≤ c
  /-- INPUT: on the face `‖η‖ = R₂` the outward derivative is at least `R₂ (M r - j)₂`. -/
  face₂ : ∀ z ∈ box R₁ R₂, ‖z.2‖ = R₂ → ∃ c, HasDerivAt (fun t : ℝ => V (z.1, t • z.2)) c 1 ∧
    R₂ * (M₂₂ * R₂ - m * ‖z.1‖ - j₂) ≤ c

namespace Comparison

/-- `½ jᵀ M⁻¹ j`, the largest energy the forces can release, (5.29). -/
def shift (c : Comparison E₁ E₂) : ℝ :=
  (c.M₂₂ * c.j₁ ^ 2 + 2 * c.m * c.j₁ * c.j₂ + c.M₁₁ * c.j₂ ^ 2) / (2 * (c.M₁₁ * c.M₂₂ - c.m ^ 2))

/-- Larger forces, a smaller matrix or stronger mixing keep the inputs true. -/
def weaken (c : Comparison E₁ E₂) (j₁ j₂ M₁₁ M₂₂ m : ℝ) (h₁ : c.j₁ ≤ j₁) (h₂ : c.j₂ ≤ j₂) (h₃ : M₁₁ ≤ c.M₁₁)
    (h₄ : M₂₂ ≤ c.M₂₂) (h₅ : c.m ≤ m) : Comparison E₁ E₂ where
  V := c.V
  E₀ := c.E₀
  j₁ := j₁
  j₂ := j₂
  M₁₁ := M₁₁
  M₂₂ := M₂₂
  m := m
  R₁ := c.R₁
  R₂ := c.R₂
  m_nonneg := c.m_nonneg.trans h₅
  R₁_pos := c.R₁_pos
  R₂_pos := c.R₂_pos
  cont := c.cont
  lower z hz := by
    have := c.lower z hz
    have a := norm_nonneg z.1
    have b := norm_nonneg z.2
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) a, mul_nonneg (sub_nonneg.mpr h₂) b,
      mul_nonneg (sub_nonneg.mpr h₃) (sq_nonneg ‖z.1‖), mul_nonneg (sub_nonneg.mpr h₄) (sq_nonneg ‖z.2‖),
      mul_nonneg (sub_nonneg.mpr h₅) (mul_nonneg a b)]
  face₁ z hz h := by
    obtain ⟨d, hd, hdc⟩ := c.face₁ z hz h
    refine ⟨d, hd, le_trans (mul_le_mul_of_nonneg_left ?_ c.R₁_pos.le) hdc⟩
    nlinarith [mul_le_mul_of_nonneg_right h₃ c.R₁_pos.le, mul_le_mul_of_nonneg_right h₅ (norm_nonneg z.2)]
  face₂ z hz h := by
    obtain ⟨d, hd, hdc⟩ := c.face₂ z hz h
    refine ⟨d, hd, le_trans (mul_le_mul_of_nonneg_left ?_ c.R₂_pos.le) hdc⟩
    nlinarith [mul_le_mul_of_nonneg_right h₄ c.R₂_pos.le, mul_le_mul_of_nonneg_right h₅ (norm_nonneg z.1)]

/-- **Footnote 20 and the lower half of (5.29): a local minimum inside the box.** For finite-dimensional (proper) field
spaces, if `M` is positive definite and the radial force at each face points outward, `(M R - j)ᵢ > 0`, then `V` has a
local minimum strictly inside the box, `‖ξ‖ < R₁`, `‖η‖ < R₂`. It is the minimum over the box, and its energy is at least
`E₀ - ½ jᵀ M⁻¹ j`. The finer location `r ≤ M⁻¹ j` of (5.26)–(5.27) and the upper half of (5.29) are not proved. -/
theorem exists_min [ProperSpace E₁] [ProperSpace E₂] (c : Comparison E₁ E₂) (hM₂ : 0 < c.M₂₂)
    (hdet : c.m ^ 2 < c.M₁₁ * c.M₂₂) (h₁ : c.j₁ < c.M₁₁ * c.R₁ - c.m * c.R₂)
    (h₂ : c.j₂ < c.M₂₂ * c.R₂ - c.m * c.R₁) :
    ∃ z : E₁ × E₂, ‖z.1‖ < c.R₁ ∧ ‖z.2‖ < c.R₂ ∧ IsLocalMin c.V z ∧ (∀ y ∈ box c.R₁ c.R₂, c.V z ≤ c.V y) ∧
      c.E₀ - c.shift ≤ c.V z := by
  have hK : IsCompact (box (E₁ := E₁) (E₂ := E₂) c.R₁ c.R₂) :=
    (isCompact_closedBall 0 _).prod (isCompact_closedBall 0 _)
  have hne : (box c.R₁ c.R₂ : Set (E₁ × E₂)).Nonempty :=
    ⟨0, by simp [box, c.R₁_pos.le, c.R₂_pos.le]⟩
  have hU : IsOpen (ball (0 : E₁) c.R₁ ×ˢ ball (0 : E₂) c.R₂) := isOpen_ball.prod isOpen_ball
  have hUK : ball (0 : E₁) c.R₁ ×ˢ ball (0 : E₂) c.R₂ ⊆ box c.R₁ c.R₂ :=
    Set.prod_mono ball_subset_closedBall ball_subset_closedBall
  have hb : ∀ z ∈ box c.R₁ c.R₂ \ ball (0 : E₁) c.R₁ ×ˢ ball (0 : E₂) c.R₂,
      ∃ z' ∈ box c.R₁ c.R₂, c.V z' < c.V z := by
    rintro z ⟨hzK, hzU⟩
    have hz1 : ‖z.1‖ ≤ c.R₁ := mem_closedBall_zero_iff.mp hzK.1
    have hz2 : ‖z.2‖ ≤ c.R₂ := mem_closedBall_zero_iff.mp hzK.2
    by_cases h1 : ‖z.1‖ < c.R₁
    · have h2 : ‖z.2‖ = c.R₂ := by
        by_contra h
        exact hzU ⟨mem_ball_zero_iff.mpr h1, mem_ball_zero_iff.mpr (lt_of_le_of_ne hz2 h)⟩
      obtain ⟨d, hd, hdc⟩ := c.face₂ z hzK h2
      have hm := mul_le_mul_of_nonneg_left hz1 c.m_nonneg
      have hdpos : 0 < d := lt_of_lt_of_le (mul_pos c.R₂_pos (by linarith)) hdc
      obtain ⟨t, ht0, ht1, hlt⟩ := exists_lt_of_hasDerivAt_pos hd hdpos
      refine ⟨(z.1, t • z.2), ⟨hzK.1, ?_⟩, by simpa using hlt⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, h2]
      nlinarith [c.R₂_pos]
    · have h1' : ‖z.1‖ = c.R₁ := le_antisymm hz1 (not_lt.mp h1)
      obtain ⟨d, hd, hdc⟩ := c.face₁ z hzK h1'
      have hm := mul_le_mul_of_nonneg_left hz2 c.m_nonneg
      have hdpos : 0 < d := lt_of_lt_of_le (mul_pos c.R₁_pos (by linarith)) hdc
      obtain ⟨t, ht0, ht1, hlt⟩ := exists_lt_of_hasDerivAt_pos hd hdpos
      refine ⟨(t • z.1, z.2), ⟨?_, hzK.2⟩, by simpa using hlt⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, h1']
      nlinarith [c.R₁_pos]
  obtain ⟨z, hzU, hloc, hmin⟩ := exists_isLocalMin_of_competitor hK hne hU hUK c.cont hb
  refine ⟨z, mem_ball_zero_iff.mp hzU.1, mem_ball_zero_iff.mp hzU.2, hloc, hmin, ?_⟩
  have hl := c.lower z (hUK hzU)
  have hq := quad_le c.j₁ c.j₂ c.M₁₁ c.M₂₂ c.m ‖z.1‖ ‖z.2‖ hM₂ (by linarith)
  unfold shift
  linarith

end Comparison

/-! ## Section 4: Hessians -/

/-- **A positive-definite form stays so under a smaller perturbation.** If `H ≥ μ ‖x‖²` and `|P| ≤ ε ‖x‖²`, then
`H + P ≥ (μ - ε) ‖x‖²`. -/
theorem posDef_of_perturb {E : Type*} [NormedAddCommGroup E] (H P : E → ℝ) {μ ε : ℝ}
    (hH : ∀ x, μ * ‖x‖ ^ 2 ≤ H x) (hP : ∀ x, |P x| ≤ ε * ‖x‖ ^ 2) (x : E) :
    (μ - ε) * ‖x‖ ^ 2 ≤ H x + P x := by
  have := hH x
  have := neg_abs_le (P x)
  have := hP x
  nlinarith

/-- **(5.27): the mixing is too weak to overturn either curvature.** A form bounded below by
`M₁₁ ‖x₁‖² - 2m ‖x₁‖ ‖x₂‖ + M₂₂ ‖x₂‖²` is positive away from zero when `m² < M₁₁ M₂₂` and `M₁₁ > 0`. -/
theorem block_pos {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedAddCommGroup F₂] (Q : F₁ × F₂ → ℝ)
    {M₁₁ M₂₂ m : ℝ} (hM₁ : 0 < M₁₁) (hdet : m ^ 2 < M₁₁ * M₂₂)
    (hQ : ∀ x : F₁ × F₂, M₁₁ * ‖x.1‖ ^ 2 - 2 * m * ‖x.1‖ * ‖x.2‖ + M₂₂ * ‖x.2‖ ^ 2 ≤ Q x) {x : F₁ × F₂}
    (hx : x ≠ 0) : 0 < Q x := by
  refine lt_of_lt_of_le ?_ (hQ x)
  have key : M₁₁ * (M₁₁ * ‖x.1‖ ^ 2 - 2 * m * ‖x.1‖ * ‖x.2‖ + M₂₂ * ‖x.2‖ ^ 2) =
      (M₁₁ * ‖x.1‖ - m * ‖x.2‖) ^ 2 + (M₁₁ * M₂₂ - m ^ 2) * ‖x.2‖ ^ 2 := by ring
  have hpos : 0 < (M₁₁ * ‖x.1‖ - m * ‖x.2‖) ^ 2 + (M₁₁ * M₂₂ - m ^ 2) * ‖x.2‖ ^ 2 := by
    by_cases h2 : x.2 = 0
    · have h1 : x.1 ≠ 0 := fun h1 => hx (Prod.ext h1 h2)
      have : 0 < ‖x.1‖ := norm_pos_iff.mpr h1
      rw [h2, norm_zero]
      have : 0 < (M₁₁ * ‖x.1‖) ^ 2 := pow_pos (mul_pos hM₁ this) 2
      simpa using this
    · have : 0 < ‖x.2‖ := norm_pos_iff.mpr h2
      have : 0 < (M₁₁ * M₂₂ - m ^ 2) * ‖x.2‖ ^ 2 := mul_pos (by linarith) (pow_pos this 2)
      have := sq_nonneg (M₁₁ * ‖x.1‖ - m * ‖x.2‖)
      linarith
  rw [← key] at hpos
  exact pos_of_mul_pos_right hpos hM₁.le

open Matrix in
/-- **(5.28): the warp constraint can only raise the energy.** For the quadratic energy
`vᵀ A v + 2 vᵀ B p + pᵀ C p` with `C ≤ 0` (the warp modes), at a warp-stationary `p`, `C p = -Bᵀ v`, the energy is at
least `vᵀ A v`. -/
theorem warp_raises {n k : Type*} [Fintype n] [Fintype k] (A : Matrix n n ℝ) (B : Matrix n k ℝ) (C : Matrix k k ℝ)
    (hC : ∀ y, y ⬝ᵥ (C *ᵥ y) ≤ 0) (v : n → ℝ) (p : k → ℝ) (hp : C *ᵥ p = -(Bᵀ *ᵥ v)) :
    v ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) + 2 * (v ⬝ᵥ (B *ᵥ p)) + p ⬝ᵥ (C *ᵥ p) := by
  have e : v ⬝ᵥ (B *ᵥ p) = -(p ⬝ᵥ (C *ᵥ p)) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← neg_neg (Bᵀ *ᵥ v), ← hp, neg_dotProduct,
      dotProduct_comm]
  rw [e]
  linarith [hC p]

end Unification.DeSitterM

#print axioms Unification.DeSitterM.exists_isLocalMin_of_competitor
#print axioms Unification.DeSitterM.two_step
#print axioms Unification.DeSitterM.valley_min
#print axioms Unification.DeSitterM.exists_lt_of_hasDerivAt_pos
#print axioms Unification.DeSitterM.quad_le
#print axioms Unification.DeSitterM.Comparison.weaken
#print axioms Unification.DeSitterM.Comparison.exists_min
#print axioms Unification.DeSitterM.posDef_of_perturb
#print axioms Unification.DeSitterM.block_pos
#print axioms Unification.DeSitterM.warp_raises
