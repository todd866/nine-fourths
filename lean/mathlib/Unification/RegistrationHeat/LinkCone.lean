import Unification.RegistrationHeat.LinkMetricField

/-!
# The cone from two clocks

**Given.** At one point of a four-dimensional chart, the entanglement `c b` that the links carry through each surface
element `b`.

**Assumed.** The count adds over the pieces of an element, changes continuously with it, and is positive for some element.
A view is that of a registering system that could be there (premise 6): the direction its clock would run in, and three
directions of its space. There are two views with different clocks (premise 1) of which the links record nothing. That is a
reading of premise 18, not its words. It says two things (`Unrecorded`): no turn of the view's space changes a count, and no
link crosses an element that runs along the view's clock.

**Proved.** `lorentzian_of_two_clocks`: the count is `η` times the area of one Lorentzian form, and zero on every element
that the form does not call spacelike. Nothing is assumed of how the counts of the two views compare: two systems share time
only to the extent that they register each other (premise 6). That links keep no rest of their own comes out. So does the
speed that sets the cone: it is the tilt towards the clock at which the count of an element runs out.

**What this is worth.** The converse holds too (`LinkField.metric_iff` in `LinkMetric.lean`), so the clauses say no more than
the conclusion and no less. They name no cone, and each can be checked by itself.

**Put in.** Each clock's own space is Euclidean at a point, because a turn is one that keeps sums of squares in the view's own
directions. Four dimensions, and surfaces of two, are put in as well.

**Known.** Relativity, homogeneity and isotropy fix the changes of frame up to one number (von Ignatowsky 1910), and its sign
separates Lorentz, Galilei and Euclid. This is that argument for areas in place of motions. Here two clocks are enough, and
that they agree is not assumed.
-/

namespace Unification.RegistrationCore.LinkCone

open Matrix Filter Topology
open Unification.Jacobson (minkowskiMatrix minkowskiMatrix_isSymm symm_eq_smul_minkowski_of_null_vanish)
open AreaMetricLorentz

local notation "η₄" => (minkowskiMatrix 4 : Matrix (Fin 4) (Fin 4) ℝ)

/-! ## The two parts of an element -/

/-- The part of an element that runs along a view's clock, squared. -/
abbrev clockPart (b : Fin 6 → ℝ) : ℝ := b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2

/-- The part of an element that lies in the clock's space, squared. -/
abbrev spacePart (b : Fin 6 → ℝ) : ℝ := b 3 ^ 2 + b 4 ^ 2 + b 5 ^ 2

theorem biv_mulVec (L : Matrix (Fin 4) (Fin 4) ℝ) (u v : Fin 4 → ℝ) :
    biv (L *ᵥ u) (L *ᵥ v) = compound L *ᵥ biv u v := by
  ext I
  fin_cases I <;> simp [biv, compound, pairs, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem onto {R : Matrix (Fin 4) (Fin 4) ℝ} (hR : IsUnit R.det) (v : Fin 4 → ℝ) : R *ᵥ (R⁻¹ *ᵥ v) = v := by
  rw [mulVec_mulVec, mul_nonsing_inv _ hR, one_mulVec]

theorem form4 (x y : Fin 4 → ℝ) : x ⬝ᵥ η₄ *ᵥ y = -(x 0 * y 0) + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  simp [minkowskiMatrix, dotProduct, mulVec_diagonal, Fin.sum_univ_succ]; ring

theorem gram_eta (x y : Fin 4 → ℝ) :
    AreaMetricLorentz.gram (minkowskiMatrix 4) x y = spacePart (biv x y) - clockPart (biv x y) := by
  simp only [AreaMetricLorentz.gram, form4, clockPart, spacePart, biv, Matrix.cons_val]; ring

/-- A continuous count that adds over pieces is proportional to the size of the piece. -/
theorem additive_eq_mul {f : ℝ → ℝ} (hf : Continuous f) (hadd : ∀ s t, 0 < s → 0 < t → f (s + t) = f s + f t)
    {t : ℝ} (ht : 0 < t) : f t = t * f 1 := by
  let F : ℝ →+ ℝ := AddMonoidHom.mk' (fun x => f (x + |x| + 1) - f (|x| + 1)) fun x y => by
    have p : ∀ x : ℝ, 0 < x + |x| + 1 ∧ 0 < |x| + 1 := fun x => ⟨by linarith [neg_abs_le x], by positivity⟩
    have h1 := hadd _ _ (add_pos (p (x + y)).1 (p x).2) (p y).2
    have h2 := hadd _ _ (add_pos (p x).1 (p y).1) (p (x + y)).2
    rw [hadd _ _ (p (x + y)).1 (p x).2] at h1
    rw [hadd _ _ (p x).1 (p y).1, show x + |x| + 1 + (y + |y| + 1) + (|x + y| + 1) =
      x + y + |x + y| + 1 + (|x| + 1) + (|y| + 1) by ring, h1] at h2
    linarith
  have h := map_real_smul F (by simp only [F, AddMonoidHom.mk'_apply]; fun_prop) t 1
  simp only [F, AddMonoidHom.mk'_apply, smul_eq_mul, mul_one, abs_of_pos ht, abs_one] at h
  rw [add_assoc, hadd t (t + 1) ht (by positivity), show (1 + 1 + 1 : ℝ) = 1 + (1 + 1) by ring,
    hadd 1 (1 + 1) one_pos (by norm_num)] at h
  linarith

/-- An element that holds a direction along a clock is not in space. -/
theorem out_of_space {x y : Fin 4 → ℝ} (h : x ⬝ᵥ η₄ *ᵥ x ≤ 0) : spacePart (biv x y) ≤ clockPart (biv x y) := by
  rw [form4] at h
  simp only [clockPart, spacePart, biv, Matrix.cons_val]
  set X := x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 with hX
  have h1 : X ≤ x 0 ^ 2 := by rw [hX]; linarith
  rcases (show 0 ≤ X by positivity).eq_or_lt with h2 | h2
  · have : x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 := by
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    rw [this.1, this.2.1, this.2.2]; nlinarith [sq_nonneg (x 0 * y 1), sq_nonneg (x 0 * y 2), sq_nonneg (x 0 * y 3)]
  · refine le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans (sub_nonneg.1 ?_)) h2
    rw [show X * ((x 0 * y 1 - x 1 * y 0) ^ 2 + (x 0 * y 2 - x 2 * y 0) ^ 2 + (x 0 * y 3 - x 3 * y 0) ^ 2) -
      x 0 ^ 2 * ((x 2 * y 3 - x 3 * y 2) ^ 2 + (x 3 * y 1 - x 1 * y 3) ^ 2 + (x 1 * y 2 - x 2 * y 1) ^ 2) =
        (y 0 * X - x 0 * (x 1 * y 1 + x 2 * y 2 + x 3 * y 3)) ^ 2 by rw [hX]; ring]
    positivity

/-- A unit direction of space across a given one. -/
theorem across (a b c : ℝ) : ∃ x y z : ℝ, a * x + b * y + c * z = 0 ∧ x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
  rcases (add_nonneg (sq_nonneg a) (sq_nonneg b)).eq_or_lt with h | h
  · exact ⟨1, 0, 0, by nlinarith [sq_nonneg a, sq_nonneg b], by norm_num⟩
  · refine ⟨-b / √(a ^ 2 + b ^ 2), a / √(a ^ 2 + b ^ 2), 0, by ring, ?_⟩
    rw [div_pow, div_pow, Real.sq_sqrt h.le]; field_simp; ring

/-- The elements that hold a given direction reach every tilt from that direction's own upwards. -/
theorem reach (x : Fin 4 → ℝ) {X s : ℝ} (hX : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = X) (h : 0 < X) (hs : x 0 ^ 2 / X ≤ s) :
    ∃ y, clockPart (biv x y) = X * s ∧ spacePart (biv x y) = X * 1 := by
  obtain ⟨v1, v2, v3, hv, hv1⟩ := across (x 1) (x 2) (x 3)
  have hq := Real.sq_sqrt (sub_nonneg.2 hs)
  refine ⟨![√(s - x 0 ^ 2 / X), v1, v2, v3], ?_, ?_⟩ <;> generalize √(s - x 0 ^ 2 / X) = q at hq
  · have hq : q ^ 2 * X = s * X - x 0 ^ 2 := by rw [hq]; field_simp
    simp only [clockPart, biv, Matrix.cons_val]
    linear_combination (x 0 ^ 2) * hv1 - 2 * x 0 * q * hv + hq + q ^ 2 * hX
  · simp only [spacePart, biv, Matrix.cons_val]
    linear_combination X * hv1 - (x 1 * v1 + x 2 * v2 + x 3 * v3) * hv + (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) * hX

/-! ## One change of clock -/

/-- A rule that grows with the size of the element, and that links cross up to the tilt `1` and not beyond. -/
def Runs (F : ℝ → ℝ → ℝ) : Prop := (∀ s a b, 0 ≤ s → 0 ≤ a → 0 ≤ b → F (s * a) (s * b) = √s * F a b) ∧
  (∀ a b, 0 ≤ b → b ≤ a → F a b = 0) ∧ ∀ t, 0 ≤ t → t < 1 → ∃ s, t < s ∧ F s 1 ≠ 0

section Change

variable {F G : ℝ → ℝ → ℝ} (hF : Runs F) (hG : Runs G) {L : Matrix (Fin 4) (Fin 4) ℝ} (hL : IsUnit L.det)
  (h : ∀ x y, F (clockPart (biv (L *ᵥ x) (L *ᵥ y))) (spacePart (biv (L *ᵥ x) (L *ᵥ y))) =
    G (clockPart (biv x y)) (spacePart (biv x y)))

include hF in
/-- A direction runs along a clock, or along light, when no link crosses an element that holds it. -/
theorem clock_iff (x : Fin 4 → ℝ) :
    x ⬝ᵥ η₄ *ᵥ x ≤ 0 ↔ ∀ y, F (clockPart (biv x y)) (spacePart (biv x y)) = 0 := by
  refine ⟨fun h y => hF.2.1 _ _ (by positivity) (out_of_space h), fun h => ?_⟩
  by_contra hx
  rw [form4, not_le] at hx
  have hx : x 0 ^ 2 < x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by linarith
  have hX := (sq_nonneg _).trans_lt hx
  obtain ⟨s, hs, hne⟩ := hF.2.2 _ (by positivity) ((div_lt_one hX).2 hx)
  obtain ⟨y, h1, h2⟩ := reach x rfl hX hs.le
  have := h y
  rw [h1, h2, hF.1 _ _ _ hX.le (le_trans (by positivity) hs.le) zero_le_one] at this
  exact mul_ne_zero (Real.sqrt_ne_zero'.2 hX) hne this

/-- Two forms with one cone are proportional. -/
theorem same_cone {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : A.IsSymm)
    (cone : ∀ x : Fin 4 → ℝ, x ⬝ᵥ η₄ *ᵥ x ≤ 0 ↔ x ⬝ᵥ A *ᵥ x ≤ 0) : ∃ μ : ℝ, 0 < μ ∧ A = μ • η₄ := by
  obtain ⟨μ, hμ⟩ := (symm_eq_smul_minkowski_of_null_vanish (by norm_num) A hA fun k ⟨hk0, hk1⟩ => by
    have hk0 : k ⬝ᵥ η₄ *ᵥ k = 0 := hk0
    -- a direction along light is a limit of directions of space
    have hc : Continuous fun ε : ℝ => (k - (ε * k 0) • e 0) ⬝ᵥ A *ᵥ (k - (ε * k 0) • e 0) := by fun_prop
    have hl := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [zero_mul, zero_smul, sub_zero] at hl
    refine le_antisymm ((cone k).1 hk0.le) (ge_of_tendsto hl ?_)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 by norm_num)] with ε hε
    refine (not_le.1 ((cone _).not.1 (not_le.2 ?_))).le
    rw [form4] at hk0 ⊢
    have h00 : 0 < k 0 ^ 2 := lt_of_le_of_ne (sq_nonneg _) fun h' => hk1 (by
      ext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (k 0), sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 3)])
    simp
    nlinarith [mul_pos (mul_pos hε.1 (sub_pos.2 hε.2)) h00]).exists
  have h1 := (cone (e 1)).not.1 (by rw [form4]; simp)
  rw [hμ, smul_mulVec, dotProduct_smul, form4] at h1
  exact ⟨μ, by simpa using h1, hμ⟩

include hF hG hL h in
/-- So a change of view keeps the cone, and with it the form up to a factor. -/
theorem cone_kept : ∃ μ : ℝ, 0 < μ ∧ ∀ x y : Fin 4 → ℝ, (L *ᵥ x) ⬝ᵥ η₄ *ᵥ (L *ᵥ y) = μ * (x ⬝ᵥ η₄ *ᵥ y) := by
  obtain ⟨μ, hμ, h'⟩ := same_cone (A := Lᵀ * η₄ * L) (by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, (minkowskiMatrix_isSymm 4).eq, Matrix.mul_assoc])
    fun x => by
      rw [form_congr, clock_iff hG, clock_iff hF]
      exact ⟨fun h' y => by rw [← onto hL y, h, h'], fun h' y => by rw [← h, h']⟩
  exact ⟨μ, hμ, fun x y => by rw [← form_congr, h', smul_mulVec, dotProduct_smul, smul_eq_mul]⟩

include hG hL h in
/-- **One element in two views.** Its tilt is `r` in one and `r₁` in the other, for every pair that the tilt `k` of the
moved clock allows. -/
theorem two_readings {μ : ℝ} (hμ : 0 < μ) (pair : ∀ x y : Fin 4 → ℝ, (L *ᵥ x) ⬝ᵥ η₄ *ᵥ (L *ᵥ y) = μ * (x ⬝ᵥ η₄ *ᵥ y))
    {k : Fin 4 → ℝ} (hk : L *ᵥ e 0 = k) {K : ℝ} (hK : k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 = K) (hK0 : 0 < K) {r r₁ : ℝ}
    (hr : (k 0 * r - √μ * r₁) ^ 2 ≤ K * (1 + r ^ 2)) : F (r ^ 2) (1 + r ^ 2) = μ⁻¹ * G (r₁ ^ 2) (1 + r₁ ^ 2) := by
  obtain ⟨w1, w2, w3, hw, hw1⟩ := across (k 1) (k 2) (k 3)
  set q := k 0 * r - √μ * r₁ with hq
  have hp : √((K * (1 + r ^ 2) - q ^ 2) / K ^ 2) ^ 2 * K ^ 2 = K * (1 + r ^ 2) - q ^ 2 := by
    rw [Real.sq_sqrt (div_nonneg (sub_nonneg.2 hr) (sq_nonneg _)), div_mul_cancel₀ _ (pow_pos hK0 2).ne']
  generalize √((K * (1 + r ^ 2) - q ^ 2) / K ^ 2) = t at hp
  -- the element in the first view, and in the second
  obtain ⟨x, hx⟩ : ∃ x : Fin 4 → ℝ, x = ![0, w1, w2, w3] := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin 4 → ℝ, y = ![r, q / K * k 1 + t * (w2 * k 3 - w3 * k 2),
    q / K * k 2 + t * (w3 * k 1 - w1 * k 3), q / K * k 3 + t * (w1 * k 2 - w2 * k 1)] := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, L *ᵥ u = x := ⟨_, onto hL x⟩
  obtain ⟨v, hv⟩ : ∃ v, L *ᵥ v = y := ⟨_, onto hL y⟩
  have hm : √μ ^ 2 = μ := Real.sq_sqrt hμ.le
  have e1 : (q / K) ^ 2 * K ^ 2 = q ^ 2 := by rw [← mul_pow, div_mul_cancel₀ _ hK0.ne']
  have xx : x ⬝ᵥ η₄ *ᵥ x = 1 := by rw [form4, hx]; simp only [Matrix.cons_val]; linarith
  have xy : x ⬝ᵥ η₄ *ᵥ y = 0 := by rw [form4, hx, hy]; simp only [Matrix.cons_val]; linear_combination (q / K) * hw
  have yy : y ⬝ᵥ η₄ *ᵥ y = 1 := by
    rw [form4, hy]; simp only [Matrix.cons_val]
    refine mul_left_cancel₀ hK0.ne' ?_
    linear_combination e1 + hp + (t ^ 2 * K * (k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2)) * hw1 -
      t ^ 2 * K * (k 1 * w1 + k 2 * w2 + k 3 * w3) * hw + ((q / K) ^ 2 * K + t ^ 2 * K) * hK
  have e0 : ∀ w : Fin 4 → ℝ, (e 0 : Fin 4 → ℝ) ⬝ᵥ η₄ *ᵥ w = -w 0 := fun w => by rw [form4]; simp
  have u0 : u 0 = 0 := by
    have := pair (e 0) u; rw [hu, hk, e0, form4, hx] at this; simp only [Matrix.cons_val] at this
    exact (mul_eq_zero.1 (show μ * u 0 = 0 by linarith)).resolve_left hμ.ne'
  have v0 : μ * v 0 = √μ * r₁ := by
    have := pair (e 0) v; rw [hv, hk, e0, form4, hy] at this; simp only [Matrix.cons_val] at this
    linear_combination this - (q / K) * hK - div_mul_cancel₀ q hK0.ne' - hq
  have uu := pair u u
  have vv := pair v v
  have uv := pair u v
  rw [hu, xx] at uu; rw [hv, yy] at vv; rw [hu, hv, xy] at uv
  have uu' : μ * (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) = 1 := by rw [form4, u0] at uu; linarith
  have g1 : μ ^ 2 * (spacePart (biv u v) - clockPart (biv u v)) = 1 := by
    rw [← gram_eta, AreaMetricLorentz.gram]
    linear_combination -uu - μ * (u ⬝ᵥ η₄ *ᵥ u) * vv + μ * (u ⬝ᵥ η₄ *ᵥ v) * uv
  have g2 : μ ^ 2 * clockPart (biv u v) = r₁ ^ 2 := by
    simp only [clockPart, biv, Matrix.cons_val, u0]
    linear_combination ((u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) * (μ * v 0 + √μ * r₁)) * v0 +
      ((u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) * r₁ ^ 2) * hm + r₁ ^ 2 * uu'
  have c1 : clockPart (biv x y) = r ^ 2 := by
    simp only [clockPart, biv, hx, hy, Matrix.cons_val]; linear_combination r ^ 2 * hw1
  have c2 : spacePart (biv x y) = 1 + r ^ 2 := by
    have := gram_eta x y; rw [AreaMetricLorentz.gram, xx, yy, xy, c1] at this; linarith
  have c3 : clockPart (biv u v) = μ⁻¹ ^ 2 * r₁ ^ 2 := by rw [← g2]; field_simp
  have c4 : spacePart (biv u v) = μ⁻¹ ^ 2 * (1 + r₁ ^ 2) := by
    rw [show 1 + r₁ ^ 2 = μ ^ 2 * spacePart (biv u v) by linear_combination -g1 - g2]; field_simp
  have := h u v
  rwa [hu, hv, c1, c2, c3, c4, hG.1 _ _ _ (sq_nonneg _) (sq_nonneg _) (by positivity),
    Real.sqrt_sq (inv_pos.2 hμ).le] at this

include hF hG hL h in
/-- **Two clocks fix the rule.** Elements of nearby tilts in one view can have one and the same tilt in the other. So the
count does not change with the tilt, once the area is counted by the common form. -/
theorem rule_of_change (hk : ∀ r : ℝ, L *ᵥ e 0 ≠ r • e 0) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    F a b = F 0 1 * √(max (b - a) 0) := by
  obtain ⟨μ, hμ, pair⟩ := cone_kept hF hG hL h
  obtain ⟨k, hkd⟩ : ∃ k, L *ᵥ e 0 = k := ⟨_, rfl⟩
  rw [hkd] at hk
  have hK : 0 < k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 := lt_of_le_of_ne (by positivity) fun h' => hk (k 0) (by
    ext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 3)])
  have loc : IsLocallyConstant fun r : ℝ => F (r ^ 2) (1 + r ^ 2) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun r => ?_
    have near : ∀ᶠ r' in 𝓝 r, (k 0 * r' - k 0 * r) ^ 2 < k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 :=
      ((by fun_prop : Continuous fun r' : ℝ => (k 0 * r' - k 0 * r) ^ 2).tendsto r).eventually_lt_const (by simpa using hK)
    have hr₁ : √μ * (k 0 * r / √μ) = k 0 * r := mul_div_cancel₀ _ (Real.sqrt_pos.2 hμ).ne'
    filter_upwards [near] with r' hr'
    rw [two_readings hG hL h hμ pair hkd rfl hK (r := r') (r₁ := k 0 * r / √μ)
        (by rw [hr₁]; nlinarith [mul_nonneg hK.le (sq_nonneg r')]),
      two_readings hG hL h hμ pair hkd rfl hK (r := r) (r₁ := k 0 * r / √μ)
        (by rw [hr₁]; nlinarith [mul_nonneg hK.le (sq_nonneg r)])]
  rcases le_or_gt b a with hab | hab
  · rw [hF.2.1 a b hb hab, max_eq_right (by linarith), Real.sqrt_zero, mul_zero]
  · have hd : 0 < b - a := sub_pos.2 hab
    have h2 := loc.apply_eq_of_preconnectedSpace √(a / (b - a)) 0
    simp only [Real.sq_sqrt (div_nonneg ha hd.le)] at h2
    have h3 := hF.1 (b - a) (a / (b - a)) (1 + a / (b - a)) hd.le (by positivity) (by positivity)
    rw [h2, mul_div_cancel₀ _ hd.ne', show (b - a) * (1 + a / (b - a)) = b by field_simp; ring] at h3
    rw [h3, max_eq_left hd.le, mul_comm]; norm_num

end Change

/-! ## The cone -/

/-- A continuous count of the tilt that is zero from some tilt on, and not everywhere, runs out at one tilt. -/
theorem runs_out {φ : ℝ → ℝ} (hφ : Continuous φ) {r₀ B : ℝ} (h0 : 0 ≤ r₀) (h1 : φ r₀ ≠ 0) (hB : ∀ r, B < r → φ r = 0) :
    ∃ R, 0 < R ∧ (∀ r, R ≤ r → φ r = 0) ∧ ∀ r, r < R → ∃ r', r < r' ∧ φ r' ≠ 0 := by
  have hA : BddAbove {r | φ r ≠ 0} := ⟨B, fun r hr => not_lt.1 fun h => hr (hB r h)⟩
  have past : ∀ r, sSup {r | φ r ≠ 0} < r → φ r = 0 := fun r hr => not_not.1 (notMem_of_csSup_lt hr hA)
  have hR : φ (sSup {r | φ r ≠ 0}) = 0 := by
    by_contra h
    obtain ⟨r, hr, hr'⟩ := (((hφ.continuousAt.eventually_ne h).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi (sSup {r | φ r ≠ 0})))).exists
    exact hr (past r hr')
  exact ⟨_, h0.trans_lt (lt_of_le_of_ne (le_csSup hA h1) fun h => h1 (by rw [h, hR])),
    fun r hr => hr.eq_or_lt.elim (fun h => h ▸ hR) (past r), fun r hr =>
      let ⟨r', h, h'⟩ := exists_lt_of_lt_csSup ⟨r₀, h1⟩ hr; ⟨r', h', h⟩⟩

/-- The Lorentzian form that a matrix makes standard, in other units of area. -/
theorem exists_lorentzian {N : Matrix (Fin 4) (Fin 4) ℝ} (hN : IsUnit N.det) {a : ℝ} (ha : 0 < a) :
    ∃ g, IsLorentzian g ∧ ∀ u v, √(max (AreaMetricLorentz.gram g u v) 0) =
      a * √(max (AreaMetricLorentz.gram (minkowskiMatrix 4) (N *ᵥ u) (N *ᵥ v)) 0) := by
  refine ⟨(√a • N)ᵀ * η₄ * (√a • N), ⟨_, by rw [det_smul]; exact ((Real.sqrt_pos.2 ha).ne'.isUnit.pow _).mul hN, rfl⟩,
    fun u v => ?_⟩
  have h := Real.sq_sqrt ha.le
  rw [gram_congr, show AreaMetricLorentz.gram η₄ ((√a • N) *ᵥ u) ((√a • N) *ᵥ v) =
      a ^ 2 * AreaMetricLorentz.gram η₄ (N *ᵥ u) (N *ᵥ v) by
    simp only [AreaMetricLorentz.gram, smul_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    generalize √a = r at h
    subst h; ring, ← mul_zero (a ^ 2), ← mul_max_of_nonneg _ _ (sq_nonneg a), Real.sqrt_mul (sq_nonneg a),
    Real.sqrt_sq ha.le, mul_zero]

theorem biv_smul (s : ℝ) (u v : Fin 4 → ℝ) : biv u (s • v) = s • biv u v := by
  ext i; fin_cases i <;> simp [biv] <;> ring

/-! ## A view that the links do not record -/

/-- A turn of a view's space: it keeps the clock, all lengths and the handedness. -/
def IsTurn (R : Matrix (Fin 4) (Fin 4) ℝ) : Prop := R *ᵥ e 0 = e 0 ∧ Rᵀ * R = 1 ∧ R.det = 1

/-- **The links record nothing of the view `P`.** A view is a clock and three directions of its space: the columns of an
invertible matrix. No turn of the space changes a count, and no link crosses an element that runs along the clock. -/
def Unrecorded (c : (Fin 6 → ℝ) → ℝ) (P : Matrix (Fin 4) (Fin 4) ℝ) : Prop := IsUnit P.det ∧
  (∀ R, IsTurn R → ∀ x y, c (biv (P *ᵥ (R *ᵥ x)) (P *ᵥ (R *ᵥ y))) = c (biv (P *ᵥ x) (P *ᵥ y))) ∧
  ∀ v, c (biv (P *ᵥ e 0) v) = 0

/-- A unit direction along `(a, b, c)`, and across a direction that is across it. -/
theorem along {a b c x y z : ℝ} (h : a * x + b * y + c * z = 0) : ∃ n1 n2 n3 : ℝ, n1 ^ 2 + n2 ^ 2 + n3 ^ 2 = 1 ∧
    n1 * x + n2 * y + n3 * z = 0 ∧ a = √(a ^ 2 + b ^ 2 + c ^ 2) * n1 ∧ b = √(a ^ 2 + b ^ 2 + c ^ 2) * n2 ∧
      c = √(a ^ 2 + b ^ 2 + c ^ 2) * n3 := by
  rcases (show 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 by positivity).eq_or_lt with h0 | h0
  · obtain ⟨n1, n2, n3, h1, h2⟩ := across x y z
    refine ⟨n1, n2, n3, h2, by linarith, ?_, ?_, ?_⟩ <;> rw [← h0, Real.sqrt_zero, zero_mul] <;>
      nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  · have hq := Real.sq_sqrt h0.le
    have hr := (Real.sqrt_pos.2 h0).ne'
    generalize √(a ^ 2 + b ^ 2 + c ^ 2) = r at hq hr
    exact ⟨a / r, b / r, c / r, by field_simp; linarith, by field_simp; linarith, by field_simp, by field_simp,
      by field_simp⟩

/-- Some turn brings an element to a standard place that depends on its two parts alone: the two are always across each
other. -/
theorem turn_to (x y : Fin 4 → ℝ) : ∃ R, IsTurn R ∧ biv (R *ᵥ x) (R *ᵥ y) =
    biv (√(clockPart (biv x y)) • e 0 + √(spacePart (biv x y)) • e 3) (e 1) := by
  obtain ⟨n1, n2, n3, hn, hB, e1, e2, e3⟩ := along (a := biv x y 0) (b := biv x y 1) (c := biv x y 2) (x := biv x y 3)
    (y := biv x y 4) (z := biv x y 5) (by simp only [biv, Matrix.cons_val]; ring)
  obtain ⟨m1, m2, m3, hm, hmn, f1, f2, f3⟩ := along (a := biv x y 3) (b := biv x y 4) (c := biv x y 5) (x := n1) (y := n2)
    (z := n3) (by linarith)
  rw [clockPart, spacePart]
  generalize √(biv x y 0 ^ 2 + biv x y 1 ^ 2 + biv x y 2 ^ 2) = a at *
  generalize √(biv x y 3 ^ 2 + biv x y 4 ^ 2 + biv x y 5 ^ 2) = b at *
  simp only [biv, Matrix.cons_val] at hB e1 e2 e3 f1 f2 f3
  refine ⟨!![1, 0, 0, 0; 0, n1, n2, n3; 0, m1, m2, m3; 0, n2 * m3 - n3 * m2, n3 * m1 - n1 * m3, n1 * m2 - n2 * m1],
    ⟨?_, mul_eq_one_comm.1 ?_, ?_⟩, ?_⟩
  · ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;>
      first
      | linear_combination hn
      | linear_combination hm
      | linear_combination hmn
      | linear_combination (m1 ^ 2 + m2 ^ 2 + m3 ^ 2) * hn + hm - (m1 * n1 + m2 * n2 + m3 * n3) * hmn
      | ring
  · rw [det4]; simp
    linear_combination (m1 ^ 2 + m2 ^ 2 + m3 ^ 2) * hn + hm - (m1 * n1 + m2 * n2 + m3 * n3) * hmn
  · ext i
    fin_cases i <;> simp [biv, mulVec, dotProduct, Fin.sum_univ_succ]
    · linear_combination n1 * e1 + n2 * e2 + n3 * e3 + a * hn
    · linear_combination m1 * e1 + m2 * e2 + m3 * e3 + a * hmn
    · linear_combination (n2 * m3 - n3 * m2) * e1 + (n3 * m1 - n1 * m3) * e2 + (n1 * m2 - n2 * m1) * e3
    · linear_combination (n1 * (x 2 * y 3 - x 3 * y 2) + n2 * (x 3 * y 1 - x 1 * y 3) + n3 * (x 1 * y 2 - x 2 * y 1)) * hm -
        (m1 * (x 2 * y 3 - x 3 * y 2) + m2 * (x 3 * y 1 - x 1 * y 3) + m3 * (x 1 * y 2 - x 2 * y 1)) * hmn + hB
    · linear_combination (m1 * (x 2 * y 3 - x 3 * y 2) + m2 * (x 3 * y 1 - x 1 * y 3) + m3 * (x 1 * y 2 - x 2 * y 1)) * hn -
        (n1 * (x 2 * y 3 - x 3 * y 2) + n2 * (x 3 * y 1 - x 1 * y 3) + n3 * (x 1 * y 2 - x 2 * y 1)) * hmn +
          m1 * f1 + m2 * f2 + m3 * f3 + b * hm
    · linear_combination (n2 * m3 - n3 * m2) * f1 + (n3 * m1 - n1 * m3) * f2 + (n1 * m2 - n2 * m1) * f3

/-- If no turn of the space changes a count, the count depends only on how much of an element runs along the clock and how
much lies in the clock's space. -/
theorem rule_of_turns {c : (Fin 6 → ℝ) → ℝ} {P : Matrix (Fin 4) (Fin 4) ℝ}
    (h : ∀ R, IsTurn R → ∀ x y, c (biv (P *ᵥ (R *ᵥ x)) (P *ᵥ (R *ᵥ y))) = c (biv (P *ᵥ x) (P *ᵥ y))) :
    ∃ f : ℝ → ℝ → ℝ, ∀ x y, c (biv (P *ᵥ x) (P *ᵥ y)) = f (clockPart (biv x y)) (spacePart (biv x y)) := by
  refine ⟨fun a b => c (biv (P *ᵥ (√a • e 0 + √b • e 3)) (P *ᵥ e 1)), fun x y => ?_⟩
  obtain ⟨R, hR, hxy⟩ := turn_to x y
  rw [← h R hR, biv_mulVec, hxy, ← biv_mulVec]

section Count

variable {c : (Fin 6 → ℝ) → ℝ}
  (hadd : ∀ u v, ∀ a b : ℝ, 0 < a → 0 < b → c ((a + b) • biv u v) = c (a • biv u v) + c (b • biv u v))
  (hcont : Continuous fun q : (Fin 4 → ℝ) × (Fin 4 → ℝ) => c (biv q.1 q.2))

include hadd hcont in
theorem scale {s : ℝ} (hs : 0 ≤ s) (u v : Fin 4 → ℝ) : c (s • biv u v) = s * c (biv u v) := by
  rcases hs.eq_or_lt with rfl | hs
  · have := hadd u (0 : Fin 4 → ℝ) 1 1 one_pos one_pos
    rw [show biv u (0 : Fin 4 → ℝ) = 0 by simpa using biv_smul 0 u 0] at this
    simp only [smul_zero] at this
    rw [zero_smul, zero_mul]; linarith
  · have hc : Continuous fun t : ℝ => c (t • biv u v) := by
      simp only [← biv_smul]
      exact hcont.comp (g := fun q : (Fin 4 → ℝ) × (Fin 4 → ℝ) => c (biv q.1 q.2)) (f := fun t : ℝ => (u, t • v))
        (by fun_prop)
    simpa using additive_eq_mul hc (hadd u v) hs

include hadd hcont in
/-- Take a view that the links do not record, and another clock that no link crosses along. Then the count runs out at
one tilt, and in the unit of time where that tilt is `1` the rule is one that `Runs`. -/
theorem exists_unit (hsome : ∃ u v, 0 < c (biv u v)) {P : Matrix (Fin 4) (Fin 4) ℝ} (h : Unrecorded c P)
    {w : Fin 4 → ℝ} (hw : ∀ v, c (biv w v) = 0) (hPw : ∀ r : ℝ, w ≠ r • (P *ᵥ e 0)) :
    ∃ (N : Matrix (Fin 4) (Fin 4) ℝ) (F : ℝ → ℝ → ℝ) (R : ℝ), 0 < R ∧ N *ᵥ e 0 = R • (P *ᵥ e 0) ∧ IsUnit N.det ∧
      Runs F ∧ ∀ x y, c (biv (N *ᵥ x) (N *ᵥ y)) = F (clockPart (biv x y)) (spacePart (biv x y)) := by
  obtain ⟨hP, hturn, hclock⟩ := h
  obtain ⟨f, hf⟩ := rule_of_turns hturn
  -- every pair of parts is read on some element
  have read : ∀ a b : ℝ, f (a ^ 2) (b ^ 2) = c (biv (P *ᵥ e 2) (P *ᵥ (b • e 3 + a • e 0))) := fun a b => by
    rw [hf]; congr 1 <;> simp [clockPart, spacePart, biv]
  have hom : ∀ s a b, 0 ≤ s → 0 ≤ a → 0 ≤ b → f (s * a) (s * b) = √s * f a b := fun s a b hs ha hb => by
    have := read (√s * √a) (√s * √b)
    rwa [mul_pow, mul_pow, Real.sq_sqrt hs, Real.sq_sqrt ha, Real.sq_sqrt hb, mul_smul, mul_smul, ← smul_add,
      mulVec_smul, biv_smul, scale hadd hcont (Real.sqrt_nonneg s), ← read, Real.sq_sqrt ha, Real.sq_sqrt hb] at this
  have ax : ∀ a, 0 ≤ a → f a 0 = 0 := fun a ha => by
    have := hf (e 0) (√a • e 2)
    rw [hclock, show clockPart (biv (e 0) (√a • e 2)) = a by simp [clockPart, biv, Real.sq_sqrt ha],
      show spacePart (biv (e 0) (√a • e 2)) = 0 by simp [spacePart, biv]] at this
    exact this.symm
  have norm : ∀ a b, 0 ≤ a → 0 < b → f a b = √b * f (√(a / b) ^ 2) 1 := fun a b ha hb => by
    rw [Real.sq_sqrt (by positivity), ← hom b _ _ hb.le (by positivity) zero_le_one, mul_div_cancel₀ _ hb.ne', mul_one]
  -- the tilts that links cross are bounded, because the elements that hold `w` reach every greater one
  obtain ⟨B, hB⟩ : ∃ B, ∀ r, B < r → f (r ^ 2) 1 = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, P *ᵥ k = w := ⟨_, onto hP _⟩
    have hK : 0 < k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 := lt_of_le_of_ne (by positivity) fun h' => hPw (k 0) (by
      rw [← hk, ← mulVec_smul]; congr 1
      ext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 3)])
    refine ⟨√(k 0 ^ 2 / (k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2)), fun r hr => ?_⟩
    obtain ⟨y, h1, h2⟩ := reach k rfl hK (Real.lt_sq_of_sqrt_lt hr).le
    have h3 := hf k y
    rw [h1, h2, hom _ _ _ hK.le (sq_nonneg r) zero_le_one, hk, hw] at h3
    exact (mul_eq_zero.1 h3.symm).resolve_left (Real.sqrt_ne_zero'.2 hK)
  -- and some tilt is crossed
  obtain ⟨r₀, hr0, hr1⟩ : ∃ r, 0 ≤ r ∧ f (r ^ 2) 1 ≠ 0 := by
    obtain ⟨u, v, huv⟩ := hsome
    rw [← onto hP u, ← onto hP v, hf] at huv
    have hb : 0 < spacePart (biv (P⁻¹ *ᵥ u) (P⁻¹ *ᵥ v)) := lt_of_le_of_ne (by positivity) fun h => by
      rw [← h, ax _ (by positivity)] at huv; exact lt_irrefl _ huv
    rw [norm _ _ (by positivity) hb] at huv
    exact ⟨_, Real.sqrt_nonneg _, right_ne_zero_of_mul huv.ne'⟩
  have hφ : Continuous fun r : ℝ => f (r ^ 2) 1 := by
    have := fun r : ℝ => read r 1
    simp only [one_pow] at this
    simp only [this]
    exact hcont.comp (g := fun q : (Fin 4 → ℝ) × (Fin 4 → ℝ) => c (biv q.1 q.2))
      (f := fun r : ℝ => (P *ᵥ e 2, P *ᵥ ((1 : ℝ) • e 3 + r • e 0))) (by fun_prop)
  obtain ⟨R, hR, out, live⟩ := runs_out hφ hr0 hr1 hB
  refine ⟨P * diagonal ![R, 1, 1, 1], fun a b => f (R ^ 2 * a) b, R, hR, ?_, ?_, ⟨fun s a b hs ha hb => ?_,
    fun a b hb hab => ?_, fun t ht ht1 => ?_⟩, fun x y => ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_smul]; congr 1; ext i; fin_cases i <;> simp [mulVec_diagonal]
  · rw [det_mul, det_diagonal, Fin.prod_univ_four]; exact hP.mul (by simpa using hR.ne')
  · simpa only [mul_left_comm] using hom s (R ^ 2 * a) b hs (by positivity) hb
  · rcases hb.eq_or_lt with rfl | hb
    · exact ax _ (by positivity)
    · show f (R ^ 2 * a) b = 0
      rw [norm _ _ (by nlinarith [sq_nonneg R]) hb, out _ (Real.le_sqrt_of_sq_le ((le_div_iff₀ hb).2 (by gcongr))),
        mul_zero]
  · obtain ⟨r, h, hne⟩ := live (√t * R) (mul_lt_of_lt_one_left hR ((Real.sqrt_lt' one_pos).2 (by simpa using ht1)))
    refine ⟨r ^ 2 / R ^ 2, (lt_div_iff₀ (by positivity)).2 ?_, by
      show f (R ^ 2 * (r ^ 2 / R ^ 2)) 1 ≠ 0
      rwa [mul_div_cancel₀ _ (by positivity)]⟩
    calc t * R ^ 2 = (√t * R) ^ 2 := by rw [mul_pow, Real.sq_sqrt ht]
      _ < r ^ 2 := by gcongr
  · rw [← mulVec_mulVec, ← mulVec_mulVec, hf]; congr 1 <;> simp [clockPart, spacePart, biv, mulVec_diagonal]; ring

/-- **The cone comes out.** Let a count add over pieces, be continuous, cross some element, and record nothing of two
views with different clocks. Then it is `η` times the area of one Lorentzian form, and zero through every element that
the form does not call spacelike. Nothing is assumed of how the two views' counts compare: that they agree, each in its
own units, comes out. -/
theorem lorentzian_of_two_clocks
    (hadd : ∀ u v, ∀ a b : ℝ, 0 < a → 0 < b → c ((a + b) • biv u v) = c (a • biv u v) + c (b • biv u v))
    (hcont : Continuous fun q : (Fin 4 → ℝ) × (Fin 4 → ℝ) => c (biv q.1 q.2)) (hsome : ∃ u v, 0 < c (biv u v))
    (htwo : ∃ P Q, Unrecorded c P ∧ Unrecorded c Q ∧ biv (P *ᵥ e 0) (Q *ᵥ e 0) ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∃ g, IsLorentzian g ∧ ∀ u v, c (biv u v) = η * √(max (AreaMetricLorentz.gram g u v) 0) := by
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := htwo
  have self : ∀ u : Fin 4 → ℝ, biv u u = 0 := fun u => by ext i; fin_cases i <;> simp [biv] <;> ring
  obtain ⟨P', F, R, hR, hPe, hP', hF, hPf⟩ := exists_unit hadd hcont hsome hP hQ.2.2 fun r hr => hPQ (by
    rw [hr, biv_smul, self, smul_zero])
  obtain ⟨Q', G, R', hR', hQe, hQ', hG, hQf⟩ := exists_unit hadd hcont hsome hQ hP.2.2 fun r hr => hPQ (by
    rw [hr]; ext i; fin_cases i <;> simp [biv] <;> ring)
  have back : ∀ x, P' *ᵥ ((P'⁻¹ * Q') *ᵥ x) = Q' *ᵥ x := fun x => by
    rw [mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hP', Matrix.one_mul]
  -- the count is the area of the form that `P'` makes standard, up to the unit of area
  have key : ∀ u v, c (biv u v) = F 0 1 * √(max (AreaMetricLorentz.gram η₄ (P'⁻¹ *ᵥ u) (P'⁻¹ *ᵥ v)) 0) := fun u v => by
    conv_lhs => rw [← onto hP' u, ← onto hP' v]
    rw [hPf, gram_eta]
    refine rule_of_change hF hG (L := P'⁻¹ * Q') (by rw [det_mul]; exact (isUnit_nonsing_inv_det _ hP').mul hQ')
      (fun x y => by rw [← hPf, ← hQf, back, back]) (fun r hr => hPQ ?_) (by positivity) (by positivity)
    have h1 := back (e 0)
    rw [hr, mulVec_smul, hPe, hQe] at h1
    refine (smul_eq_zero.1 (?_ : R' • biv (P *ᵥ e 0) (Q *ᵥ e 0) = 0)).resolve_left hR'.ne'
    rw [← biv_smul, ← h1, biv_smul, biv_smul, self, smul_zero, smul_zero]
  obtain ⟨u, v, huv⟩ := hsome
  have hA : 0 < F 0 1 / η := div_pos (pos_of_mul_pos_left (key u v ▸ huv) (Real.sqrt_nonneg _)) hη
  obtain ⟨g, hg, h⟩ := exists_lorentzian (isUnit_nonsing_inv_det _ hP') hA
  exact ⟨g, hg, fun u v => by rw [h, key, ← mul_assoc, mul_div_cancel₀ _ hη.ne']⟩

end Count

end Unification.RegistrationCore.LinkCone

#print axioms Unification.RegistrationCore.LinkCone.lorentzian_of_two_clocks
