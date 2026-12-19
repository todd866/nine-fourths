import Mathlib
import Unification.Jacobson

/-!
# Areas of 2-planes and the metric they come from: the Lorentzian algebra at a point

Section W, step 1. `AreaMetric` (section R) proved, in three dimensions with a positive-definite
form, that a metric is fixed by its parallelogram areas and exists exactly when the squared area
is a positive-definite quadratic form in the bivector. Here the same questions are answered in
every dimension `d ≥ 3` and for every signature, Lorentzian included, and in `d = 4` the algebraic
condition for an area form to come from a metric is stated and its necessary half proved.

Known mathematics, formalised here: area metrics (Schuller and Wohlfarth 2006), the Plücker
relation, and the closure relation of premetric electrodynamics (Toupin; Schönberg 1971; Obukhov
and Hehl 1999, arXiv:gr-qc/9904067).

**§1 Every dimension.**
* `gram g u v = g(u,u) g(v,v) − g(u,v)²`, the squared area of the parallelogram on `u, v` (negative
  on timelike 2-planes, zero on null ones, positive on spacelike ones for a Lorentzian `g`).
* `gram_eq_wedge` (THEOREM, (a)): for symmetric `g`, `gram g u v = ½ Σ b_{ij} b_{kl} g_{ik} g_{jl}`
  with `b = u ∧ v`: the squared area is a quadratic form in the bivector.
* `gram_congr`, `gram_smul` (THEOREMS): `gram (Pᵀ g P) u v = gram g (Pu) (Pv)`;
  `gram (c g) = c² gram g`, so `g` and `−g` give the same areas.
* `eq_of_gram_diagonal`, `gram_unique` (THEOREMS, (b), uniqueness): in `d ≥ 3`, if a symmetric `h`
  gives every parallelogram the same squared area as `g = Pᵀ D P` (`P` invertible, `D` diagonal
  with nonzero entries: any signature), then `h = g` or `h = −g`. `lorentz_unique` is the case
  `D = η`.
* `two_dim_not_unique` (THEOREM): in `d = 2` uniqueness fails: one number per 2-plane fixes only
  the determinant of the 2-metric. This is what one horizon cross-section element gives: its area
  element, one number, not its 2-metric.
* `gram_unique_of_open`, `spacelike_counts_fix_metric` (THEOREMS): agreement on any nonempty open
  set of pairs `(u, v)` is enough (the squared area is a polynomial, hence analytic). For a
  Lorentzian `g` in `d ≥ 3` the spacelike 2-planes form such a set: the areas of all spacelike
  2-planes through a point, i.e. of all local horizon cross-sections through it in every frame,
  fix the metric up to its overall sign.
* `null_plane_zero`, `null_planes_conformal` (THEOREMS): null 2-planes have zero area, and
  `c g` (`c ≠ 0`) has the same null 2-planes; areas of null 2-planes alone fix nothing beyond
  the null planes themselves.

**§2 Dimension 4: the 21 = 20 + 1 count and the closure relation.** Bivector coordinates
`b = (b₀₁, b₀₂, b₀₃, b₂₃, b₃₁, b₁₂)`; an area form is a symmetric `6 × 6` matrix `Q`
(21 components) read on simple bivectors `b = u ∧ v`.
* `gram_eq_compound` (THEOREM): `gram g u v = bᵀ C(g) b`, `C(g)` the matrix of 2 × 2 minors.
* `plucker_biv` (THEOREM): every simple bivector satisfies `bᵀ E b = 0`,
  `E = [[0, 1], [1, 0]]` (the Plücker relation). `quad_zero_on_simple` (THEOREM): a symmetric
  `Q` with `bᵀ Q b = 0` on every simple bivector is a multiple of `E`. So the areas of 2-planes
  see 20 of the 21 components; the one they miss is the Plücker direction.
* `closure` (THEOREM): `(E C(g))² = det g · 1` for every symmetric `g`; `trace_plE_compound`:
  `tr(E C(g)) = 0`.
* `closure_of_metric_areas` (THEOREM, the necessary condition): if an area form `Q` gives every
  2-plane the squared area of a symmetric `g`, then its Plücker-free part
  `Q₀ = Q − (tr(EQ)/6) E` satisfies `(E Q₀)² = det g · 1`; for Lorentzian `g`, `det g < 0`
  (`lorentz_det_neg`). The condition is on the areas alone.
* `nonmetric_example` (THEOREM): `Q = diag(−1, −1, −1, 2, 1, 1)` (timelike planes `−1`, the
  `23`-plane `2`, the other spacelike planes `1`) is the area form of no symmetric `g`.
  COMPARISON (published, not formalised here): the converse, that a symmetric, Plücker-free form
  satisfying closure with a negative constant is induced by a Lorentzian metric determined up to
  a conformal factor, is the Toupin–Schönberg result (Obukhov and Hehl 1999,
  arXiv:gr-qc/9904067); the factor is then fixed by the scale of the areas (`gram_smul`).

**§3 The time direction.**
* `static_links_no_lapse` (THEOREM): if the area of every 2-plane is the area of its projection
  on the slice `x⁰ = 0` under a 3-metric (zero time row and column), no symmetric `h` with those
  areas has a time component: `h₀ᵢ = 0` for every `i`, so `det h = 0` and `h` is not Lorentzian
  (`static_links_not_lorentzian`).
* `slice_areas_miss_lapse` (THEOREM): `η` and `diag(−4, 1, 1, 1)` give every 2-plane inside the
  slice `x⁰ = 0` the same area, and give different areas to a 2-plane tilted in `x⁰` that both
  call spacelike. Areas within one slice do not fix the lapse; areas of tilted spacelike planes
  do (`spacelike_counts_fix_metric`).
-/

namespace Unification.RegistrationCore.AreaMetricLorentz

open Matrix Unification.Jacobson

/-! ## §1 Every dimension -/

section General

variable {d : ℕ}

/-- The squared area of the parallelogram on `u, v` for the form `g`: `g(u,u) g(v,v) − g(u,v)²`. -/
def gram (g : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) : ℝ :=
  (u ⬝ᵥ g *ᵥ u) * (v ⬝ᵥ g *ᵥ v) - (u ⬝ᵥ g *ᵥ v) ^ 2

/-- The bivector `u ∧ v`, as the antisymmetric matrix `b_{ij} = u_i v_j − u_j v_i`. -/
def wedge (u v : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ := fun i j => u i * v j - u j * v i

/-- **THEOREM**. A symmetric form is symmetric as a bilinear form. -/
theorem form_symm {g : Matrix (Fin d) (Fin d) ℝ} (hg : g.IsSymm) (u v : Fin d → ℝ) :
    u ⬝ᵥ g *ᵥ v = v ⬝ᵥ g *ᵥ u := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hg.eq, dotProduct_comm]

theorem sum4_eq (g : Matrix (Fin d) (Fin d) ℝ) (a b c e : Fin d → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, a i * b j * c k * e l * (g i k * g j l) =
      (a ⬝ᵥ g *ᵥ c) * (b ⬝ᵥ g *ᵥ e) := by
  have hc : ∀ (x y : Fin d → ℝ), x ⬝ᵥ g *ᵥ y = ∑ i, ∑ k, x i * y k * g i k := by
    intro x y
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  rw [hc, hc, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- **THEOREM** ((a): the squared area is a quadratic form in the bivector). For symmetric `g`,
`gram g u v = ½ Σ_{ijkl} b_{ij} b_{kl} g_{ik} g_{jl}` with `b = u ∧ v`. -/
theorem gram_eq_wedge {g : Matrix (Fin d) (Fin d) ℝ} (hg : g.IsSymm) (u v : Fin d → ℝ) :
    gram g u v = (1 / 2) * ∑ i, ∑ j, ∑ k, ∑ l,
      wedge u v i j * wedge u v k l * (g i k * g j l) := by
  have e : ∀ i j k l, wedge u v i j * wedge u v k l * (g i k * g j l) =
      u i * v j * u k * v l * (g i k * g j l) - u i * v j * v k * u l * (g i k * g j l) -
        v i * u j * u k * v l * (g i k * g j l) + v i * u j * v k * u l * (g i k * g j l) := by
    intro i j k l; simp only [wedge]; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum4_eq]
  rw [form_symm hg v u, gram]
  ring

/-- **THEOREM**. `gram (Pᵀ g P) u v = gram g (P u) (P v)`. -/
theorem form_congr (g P : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) :
    u ⬝ᵥ (Pᵀ * g * P) *ᵥ v = (P *ᵥ u) ⬝ᵥ g *ᵥ (P *ᵥ v) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem gram_congr (g P : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) :
    gram (Pᵀ * g * P) u v = gram g (P *ᵥ u) (P *ᵥ v) := by
  simp only [gram, form_congr]

/-- **THEOREM**. `gram (c g) = c² gram g`; in particular `g` and `−g` give the same areas. -/
theorem gram_smul (c : ℝ) (g : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) :
    gram (c • g) u v = c ^ 2 * gram g u v := by
  simp only [gram, smul_mulVec, dotProduct_smul, smul_eq_mul]; ring

theorem gram_neg (g : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) :
    gram (-g) u v = gram g u v := by
  rw [show -g = (-1 : ℝ) • g by simp, gram_smul]; ring

/-- The `i`-th coordinate vector. -/
abbrev e (i : Fin d) : Fin d → ℝ := Pi.single i 1

theorem form_e (g : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) : e i ⬝ᵥ g *ᵥ e j = g i j := by
  simp [e, mulVec_single]

/-- **THEOREM** (the areas fix the `2 × 2` minors through one index). If `h` and `g` give every
parallelogram the same squared area, then `h_ii h_jj − h_ij² = g_ii g_jj − g_ij²` and
`h_ii h_jl − h_ij h_il = g_ii g_jl − g_ij g_il`. -/
theorem minor_diag {g h : Matrix (Fin d) (Fin d) ℝ} (H : ∀ u v, gram h u v = gram g u v)
    (i j : Fin d) : h i i * h j j - h i j ^ 2 = g i i * g j j - g i j ^ 2 := by
  have := H (e i) (e j); simpa [gram, form_e] using this

theorem minor_mixed {g h : Matrix (Fin d) (Fin d) ℝ} (hg : g.IsSymm) (hh : h.IsSymm)
    (H : ∀ u v, gram h u v = gram g u v) (i j l : Fin d) :
    h i i * h j l - h i j * h i l = g i i * g j l - g i j * g i l := by
  have h1 := H (e i) (e j + e l)
  have h2 := H (e i) (e j)
  have h3 := H (e i) (e l)
  simp only [gram, mulVec_add, dotProduct_add, add_dotProduct, form_e] at h1 h2 h3
  have s1 : h l j = h j l := by simpa using congrFun (congrFun hh j) l
  have s2 : g l j = g j l := by simpa using congrFun (congrFun hg j) l
  rw [s1] at h1; rw [s2] at h1
  nlinarith

theorem exists_third (hd : 3 ≤ d) (j l : Fin d) : ∃ i : Fin d, i ≠ j ∧ i ≠ l := by
  by_contra hc
  push Not at hc
  have hsub : (Finset.univ : Finset (Fin d)) ⊆ {j, l} := fun i _ => by
    by_cases hij : i = j
    · simp [hij]
    · simp [hc i hij]
  have := Finset.card_le_card hsub
  simp only [Finset.card_univ, Fintype.card_fin] at this
  have := Finset.card_le_two (a := j) (b := l)
  omega

/-- **THEOREM** ((b) at a diagonal form). In `d ≥ 3`, a symmetric `h` with the same squared areas
as a diagonal `D` with nonzero entries is `D` or `−D`. -/
theorem eq_of_gram_diagonal (hd : 3 ≤ d) {δ : Fin d → ℝ} (hδ : ∀ i, δ i ≠ 0)
    {h : Matrix (Fin d) (Fin d) ℝ} (hh : h.IsSymm)
    (H : ∀ u v, gram h u v = gram (diagonal δ) u v) : h = diagonal δ ∨ h = -diagonal δ := by
  have hD : (diagonal δ).IsSymm := by simp [IsSymm]
  have sym : ∀ i j, h j i = h i j := fun i j => by simpa using congrFun (congrFun hh i) j
  -- off-diagonal entries vanish
  have off : ∀ j l, j ≠ l → h j l = 0 := by
    intro j l hjl
    obtain ⟨i, hij, hil⟩ := exists_third hd j l
    have A := minor_mixed hD hh H i j l
    have B := minor_mixed hD hh H j i l
    have C := minor_mixed hD hh H l i j
    have Dij := minor_diag H i j
    simp [diagonal_apply, hij, hil, hjl, hij.symm, hil.symm, hjl.symm] at A B C Dij
    rw [sym i j] at B; rw [sym i l, sym j l] at C
    by_contra hx
    have e1 : h j l * h i l * (h i i * h j j - h i j ^ 2) = 0 := by
      linear_combination (h j j * h i l) * A + (h i j * h i l) * B
    have e2 : h j l * h i j * (h i i * h l l - h i l ^ 2) = 0 := by
      linear_combination (h l l * h i j) * A + (h i l * h i j) * C
    have p1 : δ i * δ j ≠ 0 := mul_ne_zero (hδ i) (hδ j)
    have hy : h i l = 0 := by
      rcases mul_eq_zero.1 e1 with h' | h'
      · rcases mul_eq_zero.1 h' with h'' | h''
        · exact absurd h'' hx
        · exact h''
      · exact absurd (Dij ▸ h') p1
    have hz : h i j = 0 := by
      rcases mul_eq_zero.1 e2 with h' | h'
      · rcases mul_eq_zero.1 h' with h'' | h''
        · exact absurd h'' hx
        · exact h''
      · have Dil := minor_diag H i l
        simp [diagonal_apply, hil] at Dil
        exact absurd (Dil ▸ h') (mul_ne_zero (hδ i) (hδ l))
    rw [hy, hz] at A
    have ha : h i i = 0 := by
      rcases mul_eq_zero.1 (show h i i * h j l = 0 by linarith) with h' | h'
      · exact h'
      · exact absurd h' hx
    rw [ha, hz] at Dij
    exact p1 (by linarith)
  -- diagonal entries
  have dg : ∀ i j, i ≠ j → h i i * h j j = δ i * δ j := by
    intro i j hij
    have := minor_diag H i j
    simp [diagonal_apply, hij, off i j hij] at this
    linarith
  have i0 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have i1 : (⟨0, by omega⟩ : Fin d) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  have i2 : (⟨1, by omega⟩ : Fin d) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  set a : Fin d := ⟨0, by omega⟩
  set b : Fin d := ⟨1, by omega⟩
  set c : Fin d := ⟨2, by omega⟩
  have hab := dg a b i0
  have hac := dg a c i1
  have hbc := dg b c i2
  have hsq : h a a ^ 2 = δ a ^ 2 := by
    have : h a a ^ 2 * (δ b * δ c) = δ a ^ 2 * (δ b * δ c) := by
      have e3 : h a a ^ 2 * (h b b * h c c) = (h a a * h b b) * (h a a * h c c) := by ring
      rw [hbc] at e3; rw [e3, hab, hac]; ring
    exact mul_right_cancel₀ (mul_ne_zero (hδ b) (hδ c)) this
  have haa : h a a ≠ 0 := by
    intro h0; rw [h0] at hsq; exact hδ a (by nlinarith [sq_nonneg (δ a)])
  have each : ∀ s : ℝ, h a a = s * δ a → ∀ i, h i i = s * δ i := by
    intro s hs i
    by_cases hi : i = a
    · rw [hi, hs]
    · have := dg a i (Ne.symm hi)
      rw [hs] at this
      have hs1 : s * s = 1 := by
        have : (s * δ a) ^ 2 = δ a ^ 2 := hs ▸ hsq
        have h2 : (s ^ 2 - 1) * δ a ^ 2 = 0 := by linarith
        rcases mul_eq_zero.1 h2 with h' | h'
        · nlinarith
        · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h') (hδ a)
      have : δ a * (s * h i i) = δ a * δ i := by linarith
      have := mul_left_cancel₀ (hδ a) this
      calc h i i = (s * s) * h i i := by rw [hs1, one_mul]
        _ = s * δ i := by rw [mul_assoc, this]
  have full : ∀ s : ℝ, h a a = s * δ a → h = s • diagonal δ := by
    intro s hs
    ext i j
    by_cases hij : i = j
    · subst hij; simp [each s hs i]
    · simp [off i j hij, diagonal_apply, hij]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h' | h'
  · left; rw [full 1 (by rw [h']; ring), one_smul]
  · right; rw [full (-1) (by rw [h']; ring)]; simp

/-- A form of signature `δ`: congruent to `diagonal δ` by an invertible matrix (Sylvester). -/
def HasSignature (δ : Fin d → ℝ) (g : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ P : Matrix (Fin d) (Fin d) ℝ, IsUnit P.det ∧ g = Pᵀ * diagonal δ * P

/-- A Lorentzian form: signature `(−, +, …, +)`, i.e. congruent to `η = minkowskiMatrix d`. -/
def IsLorentzian (g : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ P : Matrix (Fin d) (Fin d) ℝ, IsUnit P.det ∧ g = Pᵀ * minkowskiMatrix d * P

theorem minkowski_ne (i : Fin d) : (if i.val = 0 then (-1 : ℝ) else 1) ≠ 0 := by
  split_ifs <;> norm_num

theorem isLorentzian_iff (g : Matrix (Fin d) (Fin d) ℝ) :
    IsLorentzian g ↔ HasSignature (fun i : Fin d => if i.val = 0 then (-1 : ℝ) else 1) g :=
  Iff.rfl

/-- **THEOREM** ((b), uniqueness, every signature). In `d ≥ 3`, a symmetric `h` that gives every
parallelogram the same squared area as a nondegenerate `g` of any signature is `g` or `−g`. -/
theorem gram_unique (hd : 3 ≤ d) {δ : Fin d → ℝ} (hδ : ∀ i, δ i ≠ 0)
    {g h : Matrix (Fin d) (Fin d) ℝ} (hg : HasSignature δ g) (hh : h.IsSymm)
    (H : ∀ u v, gram h u v = gram g u v) : h = g ∨ h = -g := by
  obtain ⟨P, hP, rfl⟩ := hg
  set Q := P⁻¹
  have hQP : Q * P = 1 := nonsing_inv_mul P hP
  have hPQ : P * Q = 1 := mul_nonsing_inv P hP
  have hh' : (Qᵀ * h * Q).IsSymm := by
    unfold IsSymm; rw [transpose_mul, transpose_mul, transpose_transpose, hh.eq, mul_assoc]
  have H' : ∀ x y, gram (Qᵀ * h * Q) x y = gram (diagonal δ) x y := by
    intro x y
    rw [gram_congr, H, gram_congr, mulVec_mulVec, mulVec_mulVec, hPQ, one_mulVec, one_mulVec]
  have back : Pᵀ * (Qᵀ * h * Q) * P = h := by
    have : Pᵀ * Qᵀ = 1 := by rw [← transpose_mul, hQP, transpose_one]
    calc Pᵀ * (Qᵀ * h * Q) * P = (Pᵀ * Qᵀ) * h * (Q * P) := by simp only [Matrix.mul_assoc]
      _ = h := by rw [this, hQP, one_mul, mul_one]
  rcases eq_of_gram_diagonal hd hδ hh' H' with h' | h'
  · left; rw [← back, h']
  · right; rw [← back, h', Matrix.mul_neg, Matrix.neg_mul]

/-- **THEOREM** ((b), Lorentzian). -/
theorem lorentz_unique (hd : 3 ≤ d) {g h : Matrix (Fin d) (Fin d) ℝ} (hg : IsLorentzian g)
    (hh : h.IsSymm) (H : ∀ u v, gram h u v = gram g u v) : h = g ∨ h = -g :=
  gram_unique hd minkowski_ne hg hh H

/-- **THEOREM** (uniqueness fails in `d = 2`). `1` and `diag(2, ½)` give every parallelogram in the
plane the same area: one number per 2-plane fixes only the determinant of the 2-metric. -/
theorem two_dim_not_unique :
    (∀ u v : Fin 2 → ℝ, gram (diagonal ![2, 1 / 2]) u v = gram (1 : Matrix (Fin 2) (Fin 2) ℝ) u v)
      ∧ diagonal ![(2 : ℝ), 1 / 2] ≠ 1 ∧ diagonal ![(2 : ℝ), 1 / 2] ≠ -1 := by
  refine ⟨fun u v => ?_, fun h => ?_, fun h => ?_⟩
  · simp [gram, dotProduct, mulVec, Fin.sum_univ_two, diagonal_apply]
    ring
  · have := congrFun (congrFun h 0) 0; norm_num at this
  · have := congrFun (congrFun h 0) 0; norm_num at this

theorem gram_analytic (h : Matrix (Fin d) (Fin d) ℝ) :
    AnalyticOnNhd ℝ (fun p : (Fin d → ℝ) × (Fin d → ℝ) => gram h p.1 p.2) Set.univ := by
  intro p _
  have h1 : ∀ n, AnalyticAt ℝ (fun p : (Fin d → ℝ) × (Fin d → ℝ) => p.1 n) p := fun n =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) n).comp
      (ContinuousLinearMap.fst ℝ _ (Fin d → ℝ))).analyticAt p
  have h2 : ∀ n, AnalyticAt ℝ (fun p : (Fin d → ℝ) × (Fin d → ℝ) => p.2 n) p := fun n =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) n).comp
      (ContinuousLinearMap.snd ℝ (Fin d → ℝ) _)).analyticAt p
  simp only [gram, dotProduct, mulVec]
  fun_prop

theorem gram_continuous (h : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => gram h p.1 p.2) := by
  simp only [gram, dotProduct, mulVec]
  fun_prop

/-- **THEOREM** (agreement on an open set suffices). If `h` and `g` give the same squared area to
every pair in a nonempty open set of pairs, they give the same squared area to every pair. -/
theorem gram_eq_of_open {g h : Matrix (Fin d) (Fin d) ℝ} {U : Set ((Fin d → ℝ) × (Fin d → ℝ))}
    (hU : IsOpen U) {p₀ : (Fin d → ℝ) × (Fin d → ℝ)} (hp₀ : p₀ ∈ U)
    (H : ∀ p ∈ U, gram h p.1 p.2 = gram g p.1 p.2) : ∀ u v, gram h u v = gram g u v := by
  have hf : AnalyticOnNhd ℝ (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
      gram h p.1 p.2 - gram g p.1 p.2) Set.univ := fun p _ =>
    (gram_analytic h p trivial).sub (gram_analytic g p trivial)
  have hz : (fun p : (Fin d → ℝ) × (Fin d → ℝ) => gram h p.1 p.2 - gram g p.1 p.2) =ᶠ[nhds p₀] 0 :=
    Filter.eventually_of_mem (hU.mem_nhds hp₀) fun p hp => by simp [H p hp]
  have := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial hz
  intro u v
  have := this (Set.mem_univ (u, v))
  simpa [sub_eq_zero] using this

/-- **THEOREM** (uniqueness from an open set of 2-planes, every signature). -/
theorem gram_unique_of_open (hd : 3 ≤ d) {δ : Fin d → ℝ} (hδ : ∀ i, δ i ≠ 0)
    {g h : Matrix (Fin d) (Fin d) ℝ} (hg : HasSignature δ g) (hh : h.IsSymm)
    {U : Set ((Fin d → ℝ) × (Fin d → ℝ))} (hU : IsOpen U) {p₀} (hp₀ : p₀ ∈ U)
    (H : ∀ p ∈ U, gram h p.1 p.2 = gram g p.1 p.2) : h = g ∨ h = -g :=
  gram_unique hd hδ hg hh (gram_eq_of_open hU hp₀ H)

/-- **THEOREM** (the areas of spacelike 2-planes fix a Lorentzian metric up to sign). In `d ≥ 3`,
if a symmetric `h` gives every 2-plane that `g` calls spacelike (`gram g u v > 0`) the same squared
area as `g`, then `h = g` or `h = −g`. -/
theorem spacelike_counts_fix_metric (hd : 3 ≤ d) {g h : Matrix (Fin d) (Fin d) ℝ}
    (hg : IsLorentzian g) (hh : h.IsSymm)
    (H : ∀ u v, 0 < gram g u v → gram h u v = gram g u v) : h = g ∨ h = -g := by
  have hU : IsOpen {p : (Fin d → ℝ) × (Fin d → ℝ) | 0 < gram g p.1 p.2} :=
    isOpen_lt continuous_const (gram_continuous g)
  obtain ⟨P, hP, hgP⟩ := hg
  set b : Fin d := ⟨1, by omega⟩
  set c : Fin d := ⟨2, by omega⟩
  have hbc : b ≠ c := by simp [b, c, Fin.ext_iff]
  have hmem : (P⁻¹ *ᵥ e b, P⁻¹ *ᵥ e c) ∈ {p : (Fin d → ℝ) × (Fin d → ℝ) | 0 < gram g p.1 p.2} := by
    show 0 < gram g _ _
    rw [hgP, gram_congr, mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv P hP, one_mulVec,
      one_mulVec]
    simp [gram, form_e, minkowskiMatrix, diagonal_apply, hbc, b, c]
  exact gram_unique_of_open hd minkowski_ne ⟨P, hP, hgP⟩ hh hU hmem fun p hp => H p.1 p.2 hp

/-- **THEOREM**. A 2-plane spanned by a null `k` and a `u` orthogonal to it has zero area. -/
theorem null_plane_zero {g : Matrix (Fin d) (Fin d) ℝ} {k u : Fin d → ℝ}
    (hk : k ⬝ᵥ g *ᵥ k = 0) (hku : k ⬝ᵥ g *ᵥ u = 0) : gram g k u = 0 := by
  simp [gram, hk, hku]

/-- **THEOREM** (null planes see only the conformal class). For `c ≠ 0`, `c g` and `g` have the
same null 2-planes. -/
theorem null_planes_conformal {c : ℝ} (hc : c ≠ 0) (g : Matrix (Fin d) (Fin d) ℝ)
    (u v : Fin d → ℝ) : gram (c • g) u v = 0 ↔ gram g u v = 0 := by
  rw [gram_smul]; simp [hc]

end General

/-! ## §2 Dimension 4 -/

section Four

/-- The bivector `u ∧ v` in coordinates `(b₀₁, b₀₂, b₀₃, b₂₃, b₃₁, b₁₂)`. -/
def biv (u v : Fin 4 → ℝ) : Fin 6 → ℝ :=
  ![u 0 * v 1 - u 1 * v 0, u 0 * v 2 - u 2 * v 0, u 0 * v 3 - u 3 * v 0,
    u 2 * v 3 - u 3 * v 2, u 3 * v 1 - u 1 * v 3, u 1 * v 2 - u 2 * v 1]

/-- The index pairs of the bivector coordinates. -/
def pairs : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (2, 3), (3, 1), (1, 2)]

/-- The area form induced by `g`: the matrix of `2 × 2` minors (second compound matrix). -/
def compound (g : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 6) (Fin 6) ℝ := fun A B =>
  g (pairs A).1 (pairs B).1 * g (pairs A).2 (pairs B).2 -
    g (pairs A).1 (pairs B).2 * g (pairs A).2 (pairs B).1

/-- The Plücker form `E = [[0, 1], [1, 0]]`: `bᵀ E b = 2 (b₀₁ b₂₃ + b₀₂ b₃₁ + b₀₃ b₁₂)`. -/
def plE : Matrix (Fin 6) (Fin 6) ℝ := fun A B => if B.val = (A.val + 3) % 6 then 1 else 0

/-- The quadratic form of a `6 × 6` matrix, written out. -/
theorem qform6 (Q : Matrix (Fin 6) (Fin 6) ℝ) (b : Fin 6 → ℝ) :
    b ⬝ᵥ Q *ᵥ b = ∑ A, ∑ B, b A * Q A B * b B := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by ring

theorem symm4 {g : Matrix (Fin 4) (Fin 4) ℝ} (hg : g.IsSymm) (i j : Fin 4) : g j i = g i j := by
  simpa using congrFun (congrFun hg i) j

/-- **THEOREM** (the induced area form). For symmetric `g` on a 4-dimensional space,
`gram g u v = bᵀ C(g) b` with `b = u ∧ v`. -/
theorem gram_eq_compound {g : Matrix (Fin 4) (Fin 4) ℝ} (hg : g.IsSymm) (u v : Fin 4 → ℝ) :
    gram g u v = biv u v ⬝ᵥ compound g *ᵥ biv u v := by
  have s := symm4 hg
  rw [qform6]
  simp only [gram, dotProduct, mulVec, Fin.sum_univ_succ, Fin.sum_univ_zero, biv, compound,
    pairs]
  simp [s 0 1, s 0 2, s 0 3, s 1 2, s 1 3, s 2 3]
  ring

/-- **THEOREM** (the Plücker relation). Every simple bivector has `bᵀ E b = 0`. -/
theorem plucker_biv (u v : Fin 4 → ℝ) : biv u v ⬝ᵥ plE *ᵥ biv u v = 0 := by
  rw [qform6]
  simp [Fin.sum_univ_succ, biv, plE]
  ring

theorem compound_symm {g : Matrix (Fin 4) (Fin 4) ℝ} (hg : g.IsSymm) : (compound g).IsSymm := by
  have s := symm4 hg
  ext A B
  fin_cases A <;> fin_cases B <;> simp [compound, pairs, s 0 1, s 0 2, s 0 3, s 1 2, s 1 3, s 2 3]
    <;> ring

theorem plE_symm : plE.IsSymm := by
  ext A B; fin_cases A <;> fin_cases B <;> simp [plE]

/-- **THEOREM** (an area form is seen by the areas up to the Plücker direction only). A symmetric
`Q` whose quadratic form vanishes on every simple bivector is a multiple of `E`. -/
theorem quad_zero_on_simple {Q : Matrix (Fin 6) (Fin 6) ℝ} (hQ : Q.IsSymm)
    (H : ∀ u v, biv u v ⬝ᵥ Q *ᵥ biv u v = 0) : Q = Q 0 3 • plE := by
  have s : ∀ A B, Q B A = Q A B := fun A B => by simpa using congrFun (congrFun hQ A) B
  have ev : ∀ u v : Fin 4 → ℝ, biv u v ⬝ᵥ Q *ᵥ biv u v = 0 := H
  have P : ∀ u v : Fin 4 → ℝ, ∑ A, ∑ B, biv u v A * Q A B * biv u v B = 0 := fun u v => by
    rw [← qform6]; exact ev u v
  have p := fun a b c dd a' b' c' d' => P ![a, b, c, dd] ![a', b', c', d']
  have q01 := p 1 0 0 0 0 1 0 0
  have q02 := p 1 0 0 0 0 0 1 0
  have q03 := p 1 0 0 0 0 0 0 1
  have q23 := p 0 0 1 0 0 0 0 1
  have q31 := p 0 0 0 1 0 1 0 0
  have q12 := p 0 1 0 0 0 0 1 0
  -- pairs sharing an index: e_i ∧ (e_j + e_l)
  have r0a := p 1 0 0 0 0 1 1 0
  have r0b := p 1 0 0 0 0 1 0 1
  have r0c := p 1 0 0 0 0 0 1 1
  have r1a := p 0 1 0 0 1 0 1 0
  have r1b := p 0 1 0 0 1 0 0 1
  have r1c := p 0 1 0 0 0 0 1 1
  have r2a := p 0 0 1 0 1 1 0 0
  have r2b := p 0 0 1 0 1 0 0 1
  have r2c := p 0 0 1 0 0 1 0 1
  have r3a := p 0 0 0 1 1 1 0 0
  have r3b := p 0 0 0 1 1 0 1 0
  have r3c := p 0 0 0 1 0 1 1 0
  -- complementary pairs
  have c1 := p 1 0 1 0 0 1 0 1
  have c2 := p 1 1 0 0 0 0 1 1
  simp [Fin.sum_univ_succ, biv] at q01 q02 q03 q23 q31 q12 r0a r0b r0c
  simp [Fin.sum_univ_succ, biv] at r1a r1b r1c r2a r2b r2c
  simp [Fin.sum_univ_succ, biv] at r3a r3b r3c c1 c2
  simp only [s 1 0, s 2 0, s 3 0, s 4 0, s 5 0, s 2 1, s 3 1, s 4 1, s 5 1, s 3 2, s 4 2, s 5 2,
    s 4 3, s 5 3, s 5 4] at r0a r0b r0c r1a r1b r1c r2a r2b r2c r3a r3b r3c c1 c2
  ext A B
  fin_cases A <;> fin_cases B <;> simp [plE, s 1 0, s 2 0, s 3 0, s 4 0, s 5 0, s 2 1, s 3 1,
    s 4 1, s 5 1, s 3 2, s 4 2, s 5 2, s 4 3, s 5 3, s 5 4] <;> linarith


theorem det4 (g : Matrix (Fin 4) (Fin 4) ℝ) : g.det =
    g 0 0 * (g 1 1 * (g 2 2 * g 3 3 - g 2 3 * g 3 2) - g 1 2 * (g 2 1 * g 3 3 - g 2 3 * g 3 1) +
      g 1 3 * (g 2 1 * g 3 2 - g 2 2 * g 3 1)) -
    g 0 1 * (g 1 0 * (g 2 2 * g 3 3 - g 2 3 * g 3 2) - g 1 2 * (g 2 0 * g 3 3 - g 2 3 * g 3 0) +
      g 1 3 * (g 2 0 * g 3 2 - g 2 2 * g 3 0)) +
    g 0 2 * (g 1 0 * (g 2 1 * g 3 3 - g 2 3 * g 3 1) - g 1 1 * (g 2 0 * g 3 3 - g 2 3 * g 3 0) +
      g 1 3 * (g 2 0 * g 3 1 - g 2 1 * g 3 0)) -
    g 0 3 * (g 1 0 * (g 2 1 * g 3 2 - g 2 2 * g 3 1) - g 1 1 * (g 2 0 * g 3 2 - g 2 2 * g 3 0) +
      g 1 2 * (g 2 0 * g 3 1 - g 2 1 * g 3 0)) := by
  rw [det_succ_row_zero]
  simp only [Fin.sum_univ_four, det_fin_three]
  simp [Fin.succAbove, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE]
  ring

theorem plE_mul_apply (M : Matrix (Fin 6) (Fin 6) ℝ) (A B : Fin 6) :
    (plE * M) A B = M ⟨(A.val + 3) % 6, Nat.mod_lt _ (by norm_num)⟩ B := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single ⟨(A.val + 3) % 6, Nat.mod_lt _ (by norm_num)⟩]
  · simp [plE]
  · intro K _ hK
    have : ¬ K.val = (A.val + 3) % 6 := fun h => hK (Fin.ext h)
    simp [plE, this]
  · simp

/-- **THEOREM** (the closure relation). For every symmetric `g` on a 4-dimensional space,
`(E C(g))² = det g · 1`. -/
theorem closure {g : Matrix (Fin 4) (Fin 4) ℝ} (hg : g.IsSymm) :
    (plE * compound g) * (plE * compound g) = g.det • 1 := by
  have s := symm4 hg
  rw [det4]
  ext A B
  rw [Matrix.mul_apply]
  simp only [plE_mul_apply]
  fin_cases A <;> fin_cases B <;>
    simp [Fin.sum_univ_succ, compound, pairs, s 0 1, s 0 2, s 0 3, s 1 2, s 1 3, s 2 3] <;> ring

/-- **THEOREM**. The induced area form has no Plücker part: `tr(E C(g)) = 0`. -/
theorem trace_plE_compound {g : Matrix (Fin 4) (Fin 4) ℝ} (hg : g.IsSymm) :
    trace (plE * compound g) = 0 := by
  have s := symm4 hg
  simp [trace, Matrix.mul_apply, Fin.sum_univ_succ, plE, compound, pairs, s 0 1, s 0 2, s 0 3,
    s 1 2, s 1 3, s 2 3]
  ring

theorem trace_plE_plE : trace (plE * plE) = 6 := by
  simp [trace, Matrix.mul_apply, Fin.sum_univ_succ, plE]; norm_num

/-- The Plücker-free part of an area form: `Q₀ = Q − (tr(EQ)/6) E`. -/
noncomputable def axionFree (Q : Matrix (Fin 6) (Fin 6) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Q - (trace (plE * Q) / 6) • plE

/-- **THEOREM** (an area form that gives every 2-plane a metric's squared area is that metric's
up to the Plücker direction). -/
theorem areaForm_eq {Q : Matrix (Fin 6) (Fin 6) ℝ} {g : Matrix (Fin 4) (Fin 4) ℝ}
    (hQ : Q.IsSymm) (hg : g.IsSymm) (H : ∀ u v, biv u v ⬝ᵥ Q *ᵥ biv u v = gram g u v) :
    Q = compound g + (Q - compound g) 0 3 • plE := by
  have hR : (Q - compound g).IsSymm := by
    unfold IsSymm; rw [transpose_sub, hQ.eq, (compound_symm hg).eq]
  have H' : ∀ u v, biv u v ⬝ᵥ (Q - compound g) *ᵥ biv u v = 0 := fun u v => by
    rw [sub_mulVec, dotProduct_sub, H, gram_eq_compound hg, sub_self]
  have := quad_zero_on_simple hR H'
  rw [← this]; abel

/-- **THEOREM** (the necessary condition, on the areas alone). If an area form `Q` gives every
2-plane the squared area of a symmetric `g`, its Plücker-free part is `C(g)`, and
`(E Q₀)² = det g · 1`. -/
theorem axionFree_eq_compound {Q : Matrix (Fin 6) (Fin 6) ℝ} {g : Matrix (Fin 4) (Fin 4) ℝ}
    (hQ : Q.IsSymm) (hg : g.IsSymm) (H : ∀ u v, biv u v ⬝ᵥ Q *ᵥ biv u v = gram g u v) :
    axionFree Q = compound g := by
  have hE := areaForm_eq hQ hg H
  set c := (Q - compound g) 0 3
  have ht : trace (plE * Q) = 6 * c := by
    rw [hE, Matrix.mul_add, trace_add, trace_plE_compound hg, Matrix.mul_smul, trace_smul,
      trace_plE_plE, smul_eq_mul]; ring
  unfold axionFree
  rw [ht, show 6 * c / 6 = c by ring]
  conv_lhs => rw [hE]
  abel

theorem closure_of_metric_areas {Q : Matrix (Fin 6) (Fin 6) ℝ} {g : Matrix (Fin 4) (Fin 4) ℝ}
    (hQ : Q.IsSymm) (hg : g.IsSymm) (H : ∀ u v, biv u v ⬝ᵥ Q *ᵥ biv u v = gram g u v) :
    (plE * axionFree Q) * (plE * axionFree Q) = g.det • 1 := by
  rw [axionFree_eq_compound hQ hg H, closure hg]

theorem det_minkowski4 : (minkowskiMatrix 4).det = -1 := by
  simp [minkowskiMatrix, det_diagonal, Fin.prod_univ_four]

/-- **THEOREM**. A Lorentzian form on a 4-dimensional space has negative determinant, so its
area form closes with a negative constant. -/
theorem lorentz_det_neg {g : Matrix (Fin 4) (Fin 4) ℝ} (hg : IsLorentzian g) : g.det < 0 := by
  obtain ⟨P, hP, rfl⟩ := hg
  rw [det_mul, det_mul, det_transpose, det_minkowski4]
  have : P.det ≠ 0 := hP.ne_zero
  have : 0 < P.det * P.det := mul_self_pos.2 this
  nlinarith

/-- The non-metric example: `Q = diag(−1, −1, −1, 2, 1, 1)`. -/
def nonmetricQ : Matrix (Fin 6) (Fin 6) ℝ := diagonal ![-1, -1, -1, 2, 1, 1]

/-- **THEOREM** (an area form in `d = 4` that comes from no metric). No symmetric `g` gives every
2-plane the squared area `−b₀₁² − b₀₂² − b₀₃² + 2 b₂₃² + b₃₁² + b₁₂²`. Timelike-type planes
are negative and spacelike-type planes positive, as for `η`; only the `23`-plane is doubled. -/
theorem nonmetric_example :
    ¬ ∃ g : Matrix (Fin 4) (Fin 4) ℝ, g.IsSymm ∧
      ∀ u v, gram g u v = biv u v ⬝ᵥ nonmetricQ *ᵥ biv u v := by
  rintro ⟨g, hg, H⟩
  have hQ : nonmetricQ.IsSymm := by simp [nonmetricQ, IsSymm]
  have hc := closure_of_metric_areas hQ hg fun u v => (H u v).symm
  have h00 := congrFun (congrFun hc 0) 0
  have h11 := congrFun (congrFun hc 1) 1
  simp [axionFree, nonmetricQ, trace, Matrix.mul_apply, Fin.sum_univ_succ, plE,
    diagonal_apply] at h00 h11
  linarith

end Four

/-! ## §3 The time direction -/

section Time

/-- **THEOREM** (areas of projections on one slice give no lapse). If every 2-plane has the
squared area of its projection on the slice `x⁰ = 0` under a 3-metric (a symmetric `γ` with zero
time row, nonzero area on the `12`-plane), every symmetric `h` with those areas has `h₀ᵢ = 0`. -/
theorem static_links_no_lapse {γ h : Matrix (Fin 4) (Fin 4) ℝ} (hγ : γ.IsSymm)
    (hγ0 : ∀ i, γ 0 i = 0) (hγ12 : γ 1 1 * γ 2 2 - γ 1 2 ^ 2 ≠ 0) (hh : h.IsSymm)
    (H : ∀ u v, gram h u v = gram γ u v) : ∀ i, h 0 i = 0 := by
  have d0 : ∀ j, h 0 0 * h j j - h 0 j ^ 2 = 0 := fun j => by
    have := minor_diag H 0 j; rw [this, hγ0 0, hγ0 j]; ring
  have m := minor_mixed hγ hh H 0 1 2
  rw [hγ0 0, hγ0 1, hγ0 2] at m
  have a12 := minor_diag H 1 2
  have h00 : h 0 0 = 0 := by
    by_contra hne
    have : h 0 0 ^ 2 * (h 1 1 * h 2 2 - h 1 2 ^ 2) = 0 := by
      linear_combination (h 0 0 * h 2 2) * d0 1 + (h 0 1 ^ 2) * d0 2 -
        (h 0 0 * h 1 2 + h 0 1 * h 0 2) * m
    rcases mul_eq_zero.1 this with h' | h'
    · exact hne (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h')
    · exact hγ12 (a12 ▸ h')
  intro i
  have := d0 i
  rw [h00] at this
  nlinarith [sq_nonneg (h 0 i)]

/-- **THEOREM**. Such areas come from no Lorentzian form. -/
theorem static_links_not_lorentzian {γ h : Matrix (Fin 4) (Fin 4) ℝ} (hγ : γ.IsSymm)
    (hγ0 : ∀ i, γ 0 i = 0) (hγ12 : γ 1 1 * γ 2 2 - γ 1 2 ^ 2 ≠ 0) (hL : IsLorentzian h)
    (H : ∀ u v, gram h u v = gram γ u v) : False := by
  have hs : h.IsSymm := by
    obtain ⟨P, _, rfl⟩ := hL
    unfold IsSymm
    rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    simp [minkowskiMatrix, Matrix.mul_assoc]
  have h0 := static_links_no_lapse hγ hγ0 hγ12 hs H
  have := lorentz_det_neg hL
  rw [det_eq_zero_of_row_eq_zero 0 h0] at this
  exact lt_irrefl 0 this

/-- `diag(−4, 1, 1, 1)`: `η` with lapse `2`. -/
def lapse2 : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![-4, 1, 1, 1]

theorem lapse2_lorentzian : IsLorentzian lapse2 := by
  refine ⟨diagonal ![2, 1, 1, 1], ?_, ?_⟩
  · simp [det_diagonal, Fin.prod_univ_four]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [lapse2, minkowskiMatrix, diagonal_apply] <;> norm_num

/-- **THEOREM** (areas within one slice miss the lapse; tilted areas see it). `η` and
`diag(−4, 1, 1, 1)` give every 2-plane inside `x⁰ = 0` the same area, and give the 2-plane on
`e₁` and `(¼, 0, 1, 0)`, spacelike for both, the different areas `15/16` and `3/4`. -/
theorem slice_areas_miss_lapse :
    (∀ u v : Fin 4 → ℝ, u 0 = 0 → v 0 = 0 → gram (minkowskiMatrix 4) u v = gram lapse2 u v) ∧
      gram (minkowskiMatrix 4) (e 1) ![1 / 4, 0, 1, 0] = 15 / 16 ∧
      gram lapse2 (e 1) ![1 / 4, 0, 1, 0] = 3 / 4 := by
  refine ⟨fun u v hu hv => ?_, ?_, ?_⟩
  · simp [gram, dotProduct, mulVec, Fin.sum_univ_succ, minkowskiMatrix, lapse2, diagonal_apply,
      hu, hv]
  · simp [gram, dotProduct, mulVec, Fin.sum_univ_succ, minkowskiMatrix, diagonal_apply]; norm_num
  · simp [gram, dotProduct, mulVec, Fin.sum_univ_succ, lapse2, diagonal_apply]; norm_num

end Time

end Unification.RegistrationCore.AreaMetricLorentz

#print axioms Unification.RegistrationCore.AreaMetricLorentz.form_symm
#print axioms Unification.RegistrationCore.AreaMetricLorentz.sum4_eq
#print axioms Unification.RegistrationCore.AreaMetricLorentz.gram_eq_wedge
#print axioms Unification.RegistrationCore.AreaMetricLorentz.form_congr
#print axioms Unification.RegistrationCore.AreaMetricLorentz.gram_congr
#print axioms Unification.RegistrationCore.AreaMetricLorentz.gram_smul
#print axioms Unification.RegistrationCore.AreaMetricLorentz.gram_neg
#print axioms Unification.RegistrationCore.AreaMetricLorentz.form_e
#print axioms Unification.RegistrationCore.AreaMetricLorentz.minor_diag
#print axioms Unification.RegistrationCore.AreaMetricLorentz.minor_mixed
#print axioms Unification.RegistrationCore.AreaMetricLorentz.exists_third
#print axioms Unification.RegistrationCore.AreaMetricLorentz.eq_of_gram_diagonal
#print axioms Unification.RegistrationCore.AreaMetricLorentz.minkowski_ne
#print axioms Unification.RegistrationCore.AreaMetricLorentz.isLorentzian_iff
#print axioms Unification.RegistrationCore.AreaMetricLorentz.gram_unique
#print axioms Unification.RegistrationCore.AreaMetricLorentz.lorentz_unique
#print axioms Unification.RegistrationCore.AreaMetricLorentz.two_dim_not_unique
#print axioms Unification.RegistrationCore.AreaMetricLorentz.gram_analytic
#print axioms Unification.RegistrationCore.AreaMetricLorentz.gram_continuous
#print axioms Unification.RegistrationCore.AreaMetricLorentz.gram_eq_of_open
#print axioms Unification.RegistrationCore.AreaMetricLorentz.gram_unique_of_open
#print axioms Unification.RegistrationCore.AreaMetricLorentz.spacelike_counts_fix_metric
#print axioms Unification.RegistrationCore.AreaMetricLorentz.null_plane_zero
#print axioms Unification.RegistrationCore.AreaMetricLorentz.null_planes_conformal
#print axioms Unification.RegistrationCore.AreaMetricLorentz.qform6
#print axioms Unification.RegistrationCore.AreaMetricLorentz.symm4
#print axioms Unification.RegistrationCore.AreaMetricLorentz.gram_eq_compound
#print axioms Unification.RegistrationCore.AreaMetricLorentz.plucker_biv
#print axioms Unification.RegistrationCore.AreaMetricLorentz.compound_symm
#print axioms Unification.RegistrationCore.AreaMetricLorentz.plE_symm
#print axioms Unification.RegistrationCore.AreaMetricLorentz.quad_zero_on_simple
#print axioms Unification.RegistrationCore.AreaMetricLorentz.det4
#print axioms Unification.RegistrationCore.AreaMetricLorentz.plE_mul_apply
#print axioms Unification.RegistrationCore.AreaMetricLorentz.closure
#print axioms Unification.RegistrationCore.AreaMetricLorentz.trace_plE_compound
#print axioms Unification.RegistrationCore.AreaMetricLorentz.trace_plE_plE
#print axioms Unification.RegistrationCore.AreaMetricLorentz.areaForm_eq
#print axioms Unification.RegistrationCore.AreaMetricLorentz.axionFree_eq_compound
#print axioms Unification.RegistrationCore.AreaMetricLorentz.closure_of_metric_areas
#print axioms Unification.RegistrationCore.AreaMetricLorentz.det_minkowski4
#print axioms Unification.RegistrationCore.AreaMetricLorentz.lorentz_det_neg
#print axioms Unification.RegistrationCore.AreaMetricLorentz.nonmetric_example
#print axioms Unification.RegistrationCore.AreaMetricLorentz.static_links_no_lapse
#print axioms Unification.RegistrationCore.AreaMetricLorentz.static_links_not_lorentzian
#print axioms Unification.RegistrationCore.AreaMetricLorentz.lapse2_lorentzian
#print axioms Unification.RegistrationCore.AreaMetricLorentz.slice_areas_miss_lapse
