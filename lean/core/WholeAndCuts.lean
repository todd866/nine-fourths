/-!
  The whole versus its cuts: core Lean 4 scaffolding (stdlib only, no Mathlib,
  no unproved placeholders, no user-declared axioms).

  Sections:
  A. Tripod arithmetic over `Rat` (arithmetic-harmonic mean bound, equality, 3/8 and unit arms).
  B. The rectangular law over `Rat` (threshold, reciprocal form, comparison with `(3/4)(x+y+z)`).
  C. Cuts do not fix the whole (`T_2` vs `D_4`: equal flattening ranks, slice-rank separation,
     and `rank(T_2) > 4`, ruling out restriction equivalence).
  D. The commutator contains matrix multiplication (general size `m`, plus explicit `m = 1, 2`).
  F. The conditional syllogism (monotonicity of exact cost under bilinear restriction).
-/

namespace WholeAndCuts

/-! ## Helper lemmas for exact rational arithmetic -/

/-- The square of any rational number equals `x * x`. -/
private theorem rat_sq_eq_mul (x : Rat) : x ^ 2 = x * x := by
  grind

/-- The square of any rational number is nonnegative. -/
private theorem rat_sq_nonneg (x : Rat) : (0 : Rat) ≤ x ^ 2 := by
  rw [rat_sq_eq_mul]
  by_cases hx : (0 : Rat) ≤ x
  · exact Rat.mul_nonneg hx hx
  · have hneg : (0 : Rat) ≤ -x := by grind
    have hmul := Rat.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by grind
    rw [heq] at hmul
    exact hmul

/-- A rational square vanishes if and only if its base is zero. -/
private theorem rat_sq_eq_zero_iff (x : Rat) : x ^ 2 = 0 ↔ x = 0 := by
  rw [rat_sq_eq_mul]
  constructor
  · intro h
    rcases Rat.mul_eq_zero.mp h with h1 | h1 <;> exact h1
  · intro h
    rw [h]
    grind

/-- Dividing two positive rationals yields a positive rational. -/
private theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

/-- To prove `a = b / c` with `c ≠ 0`, it suffices to prove `a * c = b`. -/
private theorem rat_eq_div_of_mul_eq {a b c : Rat} (hc : c ≠ 0) (h : a * c = b) : a = b / c := by
  rw [Rat.div_def, ← h]
  grind

/-- Dividing a nonnegative rational by a positive rational yields a nonnegative rational. -/
private theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))

/-- A fraction with positive denominator vanishes if and only if its numerator vanishes. -/
private theorem rat_div_eq_zero_iff {a b : Rat} (hb : 0 < b) : a / b = 0 ↔ a = 0 := by
  have hinv_ne : b⁻¹ ≠ 0 := Rat.ne_of_gt (Rat.inv_pos.mpr hb)
  rw [Rat.div_def]
  constructor
  · intro h
    rcases Rat.mul_eq_zero.mp h with ha | hbi
    · exact ha
    · exact absurd hbi hinv_ne
  · intro ha
    rw [ha]
    simp

/-- A positive rational multiplied by a positive rational is positive. -/
private theorem rat_mul_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Rat.mul_pos ha hb

/-- `max a b = b` when `a ≤ b` on `Rat`. -/
private theorem rat_max_eq_right {a b : Rat} (h : a ≤ b) : max a b = b := by
  change (if a ≤ b then b else a) = b
  rw [ite_eq_left h]

/-- `max a b = a` when `b ≤ a` on `Rat`. -/
private theorem rat_max_eq_left {a b : Rat} (h : b ≤ a) : max a b = a := by
  change (if a ≤ b then b else a) = a
  by_cases hab : a ≤ b
  · rw [ite_eq_left hab]; grind
  · rw [ite_eq_right hab]

/-! ## A. Tripod arithmetic over the rationals -/

/-- The tripod price `D(a, b, c) = (a + b + c) - (1/a + 1/b + 1/c)^(-1)` over `Rat`. -/
def tripodPrice (a b c : Rat) : Rat :=
  (a + b + c) - (1 / a + 1 / b + 1 / c)⁻¹

/-- Sum of pairwise products `ab + bc + ca` is positive for positive arms. -/
private theorem pairs_pos {a b c : Rat} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < a * b + b * c + c * a := by
  have h1 := rat_mul_pos ha hb
  have h2 := rat_mul_pos hb hc
  have h3 := rat_mul_pos hc ha
  grind

/-- The reciprocal sum `1/a + 1/b + 1/c` equals `(ab + bc + ca) / (abc)` for positive arms. -/
private theorem recip_sum_eq {a b c : Rat} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    1 / a + 1 / b + 1 / c = (a * b + b * c + c * a) / (a * b * c) := by
  have ha0 : a ≠ 0 := Rat.ne_of_gt ha
  have hb0 : b ≠ 0 := Rat.ne_of_gt hb
  have hc0 : c ≠ 0 := Rat.ne_of_gt hc
  have habc0 : a * b * c ≠ 0 := Rat.ne_of_gt (rat_mul_pos (rat_mul_pos ha hb) hc)
  grind

/-- A1 (identity): the gap between the tripod price and `(8/9)(a+b+c)` is a weighted sum of squares. -/
theorem tripod_amhm_gap_identity (a b c : Rat) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    tripodPrice a b c - (8 / 9 : Rat) * (a + b + c) =
      (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) / (9 * (a * b + b * c + c * a)) := by
  have hq : 0 < a * b + b * c + c * a := pairs_pos ha hb hc
  have habc : 0 < a * b * c := rat_mul_pos (rat_mul_pos ha hb) hc
  have hq0 : a * b + b * c + c * a ≠ 0 := Rat.ne_of_gt hq
  have habc0 : a * b * c ≠ 0 := Rat.ne_of_gt habc
  have hrec := recip_sum_eq ha hb hc
  unfold tripodPrice
  rw [hrec]
  have hinv : ((a * b + b * c + c * a) / (a * b * c))⁻¹ = (a * b * c) / (a * b + b * c + c * a) := by
    have hmul1 : ((a * b + b * c + c * a) / (a * b * c)) * ((a * b * c) / (a * b + b * c + c * a)) = 1 := by
      grind
    have hne : (a * b + b * c + c * a) / (a * b * c) ≠ 0 := Rat.ne_of_gt (rat_div_pos hq habc)
    grind
  rw [hinv]
  have hden0 : 9 * (a * b + b * c + c * a) ≠ 0 :=
    Rat.ne_of_gt (rat_mul_pos (by decide) hq)
  apply rat_eq_div_of_mul_eq hden0
  have hcancel : (a * b * c / (a * b + b * c + c * a)) * (9 * (a * b + b * c + c * a)) = 9 * (a * b * c) := by
    grind
  grind

/-- A1 (inequality): for positive rational arms, the tripod price is at least `(8/9)` of the arm sum. -/
theorem tripod_amhm_ge (a b c : Rat) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (8 / 9 : Rat) * (a + b + c) ≤ tripodPrice a b c := by
  have hgap := tripod_amhm_gap_identity a b c ha hb hc
  have h1 : 0 ≤ a * (b - c) ^ 2 := Rat.mul_nonneg (Rat.le_of_lt ha) (rat_sq_nonneg (b - c))
  have h2 : 0 ≤ b * (c - a) ^ 2 := Rat.mul_nonneg (Rat.le_of_lt hb) (rat_sq_nonneg (c - a))
  have h3 : 0 ≤ c * (a - b) ^ 2 := Rat.mul_nonneg (Rat.le_of_lt hc) (rat_sq_nonneg (a - b))
  have hnum : 0 ≤ a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2 := by grind
  have hden : 0 < 9 * (a * b + b * c + c * a) := rat_mul_pos (by decide) (pairs_pos ha hb hc)
  have hnonneg : 0 ≤ tripodPrice a b c - (8 / 9 : Rat) * (a + b + c) := by
    rw [hgap]
    exact rat_div_nonneg hnum hden
  grind

/-- A1 (equality case): for positive rational arms, equality holds if and only if all three arms agree. -/
theorem tripod_amhm_eq_iff (a b c : Rat) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    tripodPrice a b c = (8 / 9 : Rat) * (a + b + c) ↔ a = b ∧ b = c := by
  have hgap := tripod_amhm_gap_identity a b c ha hb hc
  have hden : 0 < 9 * (a * b + b * c + c * a) := rat_mul_pos (by decide) (pairs_pos ha hb hc)
  have h1 : 0 ≤ a * (b - c) ^ 2 := Rat.mul_nonneg (Rat.le_of_lt ha) (rat_sq_nonneg (b - c))
  have h2 : 0 ≤ b * (c - a) ^ 2 := Rat.mul_nonneg (Rat.le_of_lt hb) (rat_sq_nonneg (c - a))
  have h3 : 0 ≤ c * (a - b) ^ 2 := Rat.mul_nonneg (Rat.le_of_lt hc) (rat_sq_nonneg (a - b))
  constructor
  · intro heq
    have hzero : tripodPrice a b c - (8 / 9 : Rat) * (a + b + c) = 0 := by grind
    rw [hgap, rat_div_eq_zero_iff hden] at hzero
    have hz1 : a * (b - c) ^ 2 = 0 := by grind
    have hz3 : c * (a - b) ^ 2 = 0 := by grind
    have hbc2 : (b - c) ^ 2 = 0 := by
      rcases Rat.mul_eq_zero.mp hz1 with h | h
      · exact absurd h (Rat.ne_of_gt ha)
      · exact h
    have hab2 : (a - b) ^ 2 = 0 := by
      rcases Rat.mul_eq_zero.mp hz3 with h | h
      · exact absurd h (Rat.ne_of_gt hc)
      · exact h
    have hbc : b - c = 0 := (rat_sq_eq_zero_iff (b - c)).mp hbc2
    have hab : a - b = 0 := (rat_sq_eq_zero_iff (a - b)).mp hab2
    exact ⟨by grind, by grind⟩
  · rintro ⟨rfl, rfl⟩
    have hnum0 : a * (a - a) ^ 2 + a * (a - a) ^ 2 + a * (a - a) ^ 2 = 0 := by grind
    rw [hnum0] at hgap
    have hzero : tripodPrice a a a - (8 / 9 : Rat) * (a + a + a) = 0 := by
      rw [hgap]
      grind
    grind

/-- A1 (instance): equal arms of length `3/8` have tripod price `1`. -/
theorem tripod_price_three_eighths : tripodPrice (3 / 8) (3 / 8) (3 / 8) = 1 := by
  unfold tripodPrice
  grind

/-- A2 (wires): arms `3/8` give wires `3/4`, and three wires sum to `9/4`. -/
theorem tripod_three_eighths_wires :
    let a : Rat := 3 / 8
    (a + a = 3 / 4) ∧ ((a + a) + (a + a) + (a + a) = 9 / 4) := by
  grind

/-- A2 (unit-arm price): the unit-arm tripod has price `D(1, 1, 1) = 3 - 1/3 = 8/3`. -/
theorem tripod_unit_price :
    tripodPrice 1 1 1 = 3 - (1 / 3 : Rat) ∧ tripodPrice 1 1 1 = 8 / 3 := by
  unfold tripodPrice
  grind

/-- A2 (unit-arm ratio): three unit arms have total wire length `6` and ratio `6 / (8/3) = 9/4`. -/
theorem tripod_unit_ratio :
    ((1 : Rat) + 1) + (1 + 1) + (1 + 1) = 6 ∧
    (6 : Rat) / tripodPrice 1 1 1 = 9 / 4 := by
  unfold tripodPrice
  grind

/-! ## B. The rectangular law over the rationals -/

/-- The rectangular excess `max(0, (x+y)z - xy)^2 / (4xyz)` over `Rat`. -/
def rectExcess (x y z : Rat) : Rat :=
  (max 0 ((x + y) * z - x * y)) ^ 2 / (4 * x * y * z)

/-- The rectangular exponent `x + y + excess(x, y, z)` over `Rat`. -/
def rectExponent (x y z : Rat) : Rat :=
  x + y + rectExcess x y z

/-- The extremal-price (volume-law) benchmark `(3/4)(x + y + z)` over `Rat`. -/
def extremalPrice (x y z : Rat) : Rat :=
  (3 / 4 : Rat) * (x + y + z)

/-- B1 (threshold): for positive `x, y, z`, the excess vanishes iff `z ≤ xy/(x+y)`. -/
theorem rectExcess_eq_zero_iff (x y z : Rat) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    rectExcess x y z = 0 ↔ z ≤ (x * y) / (x + y) := by
  have hden : 0 < 4 * x * y * z :=
    rat_mul_pos (rat_mul_pos (rat_mul_pos (by decide) hx) hy) hz
  have hxy_pos : 0 < x + y := by grind
  unfold rectExcess
  rw [rat_div_eq_zero_iff hden, rat_sq_eq_zero_iff]
  have hmax : max (0 : Rat) ((x + y) * z - x * y) = 0 ↔ (x + y) * z - x * y ≤ 0 := by
    by_cases h : (0 : Rat) ≤ (x + y) * z - x * y
    · rw [rat_max_eq_right h]
      grind
    · rw [rat_max_eq_left (Rat.le_of_lt (by grind))]
      grind
  rw [hmax]
  constructor
  · intro h
    have hmul : (x + y) * z ≤ x * y := by grind
    have hinv : 0 < (x + y)⁻¹ := Rat.inv_pos.mpr hxy_pos
    have hle := Rat.mul_le_mul_of_nonneg_left hmul (Rat.le_of_lt hinv)
    have hne : x + y ≠ 0 := Rat.ne_of_gt hxy_pos
    have hl : (x + y)⁻¹ * ((x + y) * z) = z := by grind
    have hr : (x + y)⁻¹ * (x * y) = (x * y) / (x + y) := by
      rw [Rat.div_def, Rat.mul_comm]
    rw [hl, hr] at hle
    exact hle
  · intro h
    have hle := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt hxy_pos)
    have hne : x + y ≠ 0 := Rat.ne_of_gt hxy_pos
    have hr : (x + y) * ((x * y) / (x + y)) = x * y := by grind
    rw [hr] at hle
    grind

/-- B1 (cube): at `(1, 1, 1)`, the rectangular excess is `1/4`. -/
theorem rectExcess_cube : rectExcess 1 1 1 = 1 / 4 := by
  unfold rectExcess
  rw [rat_max_eq_right (by grind)]
  grind

/-- B1 (square base): for `1/2 ≤ t ≤ 1`, `excess(1, 1, t) = (2t - 1)^2 / (4t)`. -/
theorem rectExcess_square_base (t : Rat) (hlo : (1 / 2 : Rat) ≤ t) (_hhi : t ≤ 1) :
    rectExcess 1 1 t = (2 * t - 1) ^ 2 / (4 * t) := by
  unfold rectExcess
  have hpos : (0 : Rat) ≤ (1 + 1) * t - 1 * 1 := by grind
  rw [rat_max_eq_right hpos]
  grind

/-- B1 (dual threshold): at `(1, 1, 1/2)`, the rectangular excess vanishes. -/
theorem rectExcess_half_threshold : rectExcess 1 1 (1 / 2) = 0 := by
  unfold rectExcess
  rw [rat_max_eq_right (by grind)]
  grind

/-- B2 (reciprocal identity): in the active regime `(x+y)z ≥ xy`, `excess = (xyz/4)(1/x + 1/y - 1/z)^2`. -/
theorem rectExcess_reciprocal_form (x y z : Rat) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hact : x * y ≤ (x + y) * z) :
    rectExcess x y z = (x * y * z / 4) * (1 / x + 1 / y - 1 / z) ^ 2 := by
  unfold rectExcess
  have hge : (0 : Rat) ≤ (x + y) * z - x * y := by grind
  rw [rat_max_eq_right hge]
  have hx0 : x ≠ 0 := Rat.ne_of_gt hx
  have hy0 : y ≠ 0 := Rat.ne_of_gt hy
  have hz0 : z ≠ 0 := Rat.ne_of_gt hz
  have hxyz0 : x * y * z ≠ 0 := Rat.ne_of_gt (rat_mul_pos (rat_mul_pos hx hy) hz)
  have h1 : 1 / x + 1 / y - 1 / z = ((x + y) * z - x * y) / (x * y * z) := by
    apply rat_eq_div_of_mul_eq hxyz0
    grind
  rw [h1]
  have h4xyz0 : 4 * x * y * z ≠ 0 := Rat.ne_of_gt (rat_mul_pos (rat_mul_pos (rat_mul_pos (by decide) hx) hy) hz)
  apply Eq.symm
  apply rat_eq_div_of_mul_eq h4xyz0
  have hsq : (((x + y) * z - x * y) / (x * y * z)) ^ 2 = ((x + y) * z - x * y) ^ 2 / (x * y * z) ^ 2 := by
    rw [rat_sq_eq_mul, rat_sq_eq_mul, rat_sq_eq_mul]
    have hsq0 : x * y * z * (x * y * z) ≠ 0 := Rat.ne_of_gt (rat_mul_pos (rat_mul_pos (rat_mul_pos hx hy) hz) (rat_mul_pos (rat_mul_pos hx hy) hz))
    apply rat_eq_div_of_mul_eq hsq0
    grind
  rw [hsq]
  grind

/-- B3 (active identity): in the active regime, the gap over `(3/4)(x+y+z)` is a sum of squares. -/
private theorem rectExponent_active_gap (x y z : Rat) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hact : x * y ≤ (x + y) * z) :
    rectExponent x y z - extremalPrice x y z =
      (x ^ 2 * (y - z) ^ 2 + y ^ 2 * (z - x) ^ 2 + z ^ 2 * (x - y) ^ 2) / (8 * x * y * z) := by
  unfold rectExponent rectExcess extremalPrice
  have hge : (0 : Rat) ≤ (x + y) * z - x * y := by grind
  rw [rat_max_eq_right hge]
  have hx0 : x ≠ 0 := Rat.ne_of_gt hx
  have hy0 : y ≠ 0 := Rat.ne_of_gt hy
  have hz0 : z ≠ 0 := Rat.ne_of_gt hz
  have h8xyz0 : 8 * x * y * z ≠ 0 :=
    Rat.ne_of_gt (rat_mul_pos (rat_mul_pos (rat_mul_pos (by decide) hx) hy) hz)
  apply rat_eq_div_of_mul_eq h8xyz0
  have hcancel : (((x + y) * z - x * y) ^ 2 / (4 * x * y * z)) * (8 * x * y * z) =
      2 * ((x + y) * z - x * y) ^ 2 := by
    have h4xyz0 : 4 * x * y * z ≠ 0 :=
      Rat.ne_of_gt (rat_mul_pos (rat_mul_pos (rat_mul_pos (by decide) hx) hy) hz)
    grind
  grind

/-- B3 (flat gap): in the flat regime `(x+y)z ≤ xy`, `x + y` strictly exceeds `(3/4)(x + y + z)`. -/
private theorem rectExponent_flat_strict (x y z : Rat) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hflat : (x + y) * z ≤ x * y) :
    extremalPrice x y z < x + y := by
  have hxy : 0 < x + y := by grind
  have hsq : 0 ≤ (x - y) ^ 2 := rat_sq_nonneg (x - y)
  have hprod : 0 ≤ (x + y) * (x + y - 4 * z) := by
    have hid : (x + y) * (x + y - 4 * z) = (x - y) ^ 2 + 4 * (x * y - (x + y) * z) := by grind
    rw [hid]
    grind
  have h4z : 0 ≤ x + y - 4 * z := by
    have hinv : 0 < (x + y)⁻¹ := Rat.inv_pos.mpr hxy
    have hle := Rat.mul_nonneg (Rat.le_of_lt hinv) hprod
    have hne : x + y ≠ 0 := Rat.ne_of_gt hxy
    have heq : (x + y)⁻¹ * ((x + y) * (x + y - 4 * z)) = x + y - 4 * z := by grind
    rw [heq] at hle
    exact hle
  have _ : 0 < z := hz
  unfold extremalPrice
  grind

/-- B3 (inequality): for all positive `x, y, z` (in particular sorted `x ≥ y ≥ z > 0`), `x + y + excess(x,y,z) ≥ (3/4)(x+y+z)`. -/
theorem rectExponent_ge_extremal (x y z : Rat) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    extremalPrice x y z ≤ rectExponent x y z := by
  by_cases hact : x * y ≤ (x + y) * z
  · have hgap := rectExponent_active_gap x y z hx hy hz hact
    have h1 := Rat.mul_nonneg (rat_sq_nonneg x) (rat_sq_nonneg (y - z))
    have h2 := Rat.mul_nonneg (rat_sq_nonneg y) (rat_sq_nonneg (z - x))
    have h3 := Rat.mul_nonneg (rat_sq_nonneg z) (rat_sq_nonneg (x - y))
    have hnum : 0 ≤ x ^ 2 * (y - z) ^ 2 + y ^ 2 * (z - x) ^ 2 + z ^ 2 * (x - y) ^ 2 := by grind
    have hden : 0 < 8 * x * y * z :=
      rat_mul_pos (rat_mul_pos (rat_mul_pos (by decide) hx) hy) hz
    have hnn : 0 ≤ rectExponent x y z - extremalPrice x y z := by
      rw [hgap]
      exact rat_div_nonneg hnum hden
    grind
  · have hflat : (x + y) * z ≤ x * y := by grind
    have hex0 : rectExcess x y z = 0 := by
      unfold rectExcess
      have hle : (x + y) * z - x * y ≤ 0 := by grind
      rw [rat_max_eq_left hle]
      grind
    have hlt := rectExponent_flat_strict x y z hx hy hz hflat
    unfold rectExponent
    rw [hex0]
    grind

/-- B3 (equality case): for positive `x, y, z`, `x + y + excess(x,y,z) = (3/4)(x+y+z)` iff `x = y = z`. -/
theorem rectExponent_eq_extremal_iff (x y z : Rat) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    rectExponent x y z = extremalPrice x y z ↔ x = y ∧ y = z := by
  constructor
  · intro heq
    by_cases hact : x * y ≤ (x + y) * z
    · have hgap := rectExponent_active_gap x y z hx hy hz hact
      have hden : 0 < 8 * x * y * z :=
        rat_mul_pos (rat_mul_pos (rat_mul_pos (by decide) hx) hy) hz
      have h1 := Rat.mul_nonneg (rat_sq_nonneg x) (rat_sq_nonneg (y - z))
      have h2 := Rat.mul_nonneg (rat_sq_nonneg y) (rat_sq_nonneg (z - x))
      have h3 := Rat.mul_nonneg (rat_sq_nonneg z) (rat_sq_nonneg (x - y))
      have hz0 : rectExponent x y z - extremalPrice x y z = 0 := by grind
      rw [hgap, rat_div_eq_zero_iff hden] at hz0
      have e1 : x ^ 2 * (y - z) ^ 2 = 0 := by grind
      have e3 : z ^ 2 * (x - y) ^ 2 = 0 := by grind
      have hx2 : x ^ 2 ≠ 0 := by
        intro h; exact Rat.ne_of_gt hx ((rat_sq_eq_zero_iff x).mp h)
      have hz2 : z ^ 2 ≠ 0 := by
        intro h; exact Rat.ne_of_gt hz ((rat_sq_eq_zero_iff z).mp h)
      have hyz : y - z = 0 := by
        rcases Rat.mul_eq_zero.mp e1 with h | h
        · exact absurd h hx2
        · exact (rat_sq_eq_zero_iff _).mp h
      have hxy : x - y = 0 := by
        rcases Rat.mul_eq_zero.mp e3 with h | h
        · exact absurd h hz2
        · exact (rat_sq_eq_zero_iff _).mp h
      exact ⟨by grind, by grind⟩
    · exfalso
      have hflat : (x + y) * z ≤ x * y := by grind
      have hex0 : rectExcess x y z = 0 := by
        unfold rectExcess
        have hle : (x + y) * z - x * y ≤ 0 := by grind
        rw [rat_max_eq_left hle]
        grind
      have hlt := rectExponent_flat_strict x y z hx hy hz hflat
      unfold rectExponent at heq
      rw [hex0] at heq
      grind
  · rintro ⟨rfl, rfl⟩
    have hact : x * x ≤ (x + x) * x := by
      have hsq : 0 ≤ x * x := Rat.mul_nonneg (Rat.le_of_lt hx) (Rat.le_of_lt hx)
      grind
    have hgap := rectExponent_active_gap x x x hx hx hx hact
    have hnum0 : x ^ 2 * (x - x) ^ 2 + x ^ 2 * (x - x) ^ 2 + x ^ 2 * (x - x) ^ 2 = 0 := by grind
    rw [hnum0] at hgap
    have hz0 : rectExponent x x x - extremalPrice x x x = 0 := by
      rw [hgap]
      grind
    grind

/-! ## Finite sums over `Int` and `Rat` -/

/-- Finite sum of an `Int`-valued function over `Fin n`. -/
def finSumZ : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f 0 + finSumZ n (fun j => f j.succ)

/-- Finite sum of a `Rat`-valued function over `Fin n`. -/
def finSumQ : (n : Nat) → (Fin n → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => f 0 + finSumQ n (fun j => f j.succ)

/-- Congruence for `finSumZ`. -/
private theorem finSumZ_congr (n : Nat) (f g : Fin n → Int) (h : ∀ j, f j = g j) :
    finSumZ n f = finSumZ n g := by
  have hfg : f = g := funext h
  rw [hfg]

/-- If every summand of `finSumZ` is zero, the sum is zero. -/
private theorem finSumZ_eq_zero (n : Nat) (f : Fin n → Int) (h : ∀ j, f j = 0) :
    finSumZ n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finSumZ, ih _ (fun j => h j.succ), h 0, Int.add_zero]

/-- Congruence for `finSumQ`. -/
private theorem finSumQ_congr (n : Nat) (f g : Fin n → Rat) (h : ∀ j, f j = g j) :
    finSumQ n f = finSumQ n g := by
  have hfg : f = g := funext h
  rw [hfg]

/-- If every summand of `finSumQ` is zero, the sum is zero. -/
private theorem finSumQ_eq_zero (n : Nat) (f : Fin n → Rat) (h : ∀ j, f j = 0) :
    finSumQ n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finSumQ, ih _ (fun j => h j.succ), h 0, Rat.add_zero]

/-- `finSumQ` distributes over pointwise addition. -/
private theorem finSumQ_add (n : Nat) (f g : Fin n → Rat) :
    finSumQ n (fun j => f j + g j) = finSumQ n f + finSumQ n g := by
  induction n with
  | zero => simp only [finSumQ]; grind
  | succ n ih =>
    rw [finSumQ, finSumQ, finSumQ, ih]
    grind

/-- Factoring a left scalar out of `finSumQ`. -/
private theorem finSumQ_mul_left (n : Nat) (c : Rat) (f : Fin n → Rat) :
    finSumQ n (fun j => c * f j) = c * finSumQ n f := by
  induction n with
  | zero => simp [finSumQ]
  | succ n ih =>
    rw [finSumQ, finSumQ, ih]
    grind

/-- Factoring a right scalar out of `finSumQ`. -/
private theorem finSumQ_mul_right (n : Nat) (f : Fin n → Rat) (c : Rat) :
    finSumQ n (fun j => f j * c) = finSumQ n f * c := by
  induction n with
  | zero => simp [finSumQ]
  | succ n ih =>
    rw [finSumQ, finSumQ, ih]
    grind

/-- Swapping two nested finite sums over `Rat`. -/
private theorem finSumQ_swap (m n : Nat) (f : Fin m → Fin n → Rat) :
    finSumQ m (fun i => finSumQ n (fun j => f i j)) =
      finSumQ n (fun j => finSumQ m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSumQ]
    exact (finSumQ_eq_zero n _ (fun _ => rfl)).symm
  | succ m ih =>
    simp only [finSumQ]
    rw [ih (fun i j => f i.succ j), ← finSumQ_add]

/-- A finite sum of a function supported at a single index equals its value there. -/
private theorem finSumQ_single {n : Nat} (k : Fin n) (f : Fin n → Rat)
    (h : ∀ j : Fin n, j ≠ k → f j = 0) :
    finSumQ n f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    cases k using Fin.cases with
    | zero =>
      rw [finSumQ]
      have htail : finSumQ n (fun j => f j.succ) = 0 :=
        finSumQ_eq_zero n _ (fun j => h j.succ (Fin.succ_ne_zero j))
      rw [htail, Rat.add_zero]
    | succ k' =>
      rw [finSumQ]
      have h0 : f 0 = 0 := h 0 (Fin.succ_ne_zero k').symm
      rw [h0, Rat.zero_add]
      exact ih k' (fun j => f j.succ) (fun j hj => h j.succ (fun heq => hj (Fin.succ_inj.mp heq)))

/-- Casting an integer finite sum into `Rat` commutes with `finSumZ` / `finSumQ`. -/
private theorem finSumZ_cast_rat (n : Nat) (f : Fin n → Int) :
    (finSumZ n f : Rat) = finSumQ n (fun j => (f j : Rat)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finSumZ, finSumQ, ← ih]
    simp

/-! ## C. Cuts do not fix the whole (finite, decidable, and general separation) -/

/-- A three-leg tensor of side `d` over scalar type `R`. -/
abbrev Tensor3 (d : Nat) (R : Type) := Fin d → Fin d → Fin d → R

/-- The `n × n` matrix multiplication tensor `T_n` as a 0/1 `Int` array on `(Fin (n*n))^3`. -/
def mulTensorZ (n : Nat) : Tensor3 (n * n) Int :=
  fun a b c =>
    if a.val % n = b.val / n ∧ b.val % n = c.val / n ∧ c.val % n = a.val / n then 1 else 0

/-- The `n × n` matrix multiplication tensor `T_n` over `Rat`. -/
def mulTensorQ (n : Nat) : Tensor3 (n * n) Rat :=
  fun a b c => (mulTensorZ n a b c : Rat)

/-- The diagonal (shared-label) tensor `D_d` as a 0/1 `Int` array on `(Fin d)^3`. -/
def diagTensorZ (d : Nat) : Tensor3 d Int :=
  fun a b c => if a = b ∧ b = c then 1 else 0

/-- The diagonal (shared-label) tensor `D_d` over `Rat`. -/
def diagTensorQ (d : Nat) : Tensor3 d Rat :=
  fun a b c => (diagTensorZ d a b c : Rat)

/-- Mode-1 flattening of a `d × d × d` tensor into a `d × d^2` matrix. -/
def flatten1 {d : Nat} {R : Type} (T : Tensor3 d R) : Fin d → Fin (d * d) → R :=
  fun a col =>
    if hd : 0 < d then
      let b : Fin d := ⟨col.val / d, Nat.div_lt_of_lt_mul col.isLt⟩
      let c : Fin d := ⟨col.val % d, Nat.mod_lt col.val hd⟩
      T a b c
    else
      Fin.elim0 (Nat.eq_zero_of_not_pos hd ▸ a)

/-- Mode-2 flattening of a `d × d × d` tensor into a `d × d^2` matrix. -/
def flatten2 {d : Nat} {R : Type} (T : Tensor3 d R) : Fin d → Fin (d * d) → R :=
  fun b col =>
    if hd : 0 < d then
      let c : Fin d := ⟨col.val / d, Nat.div_lt_of_lt_mul col.isLt⟩
      let a : Fin d := ⟨col.val % d, Nat.mod_lt col.val hd⟩
      T a b c
    else
      Fin.elim0 (Nat.eq_zero_of_not_pos hd ▸ b)

/-- Mode-3 flattening of a `d × d × d` tensor into a `d × d^2` matrix. -/
def flatten3 {d : Nat} {R : Type} (T : Tensor3 d R) : Fin d → Fin (d * d) → R :=
  fun c col =>
    if hd : 0 < d then
      let a : Fin d := ⟨col.val / d, Nat.div_lt_of_lt_mul col.isLt⟩
      let b : Fin d := ⟨col.val % d, Nat.mod_lt col.val hd⟩
      T a b c
    else
      Fin.elim0 (Nat.eq_zero_of_not_pos hd ▸ c)

/-- Rectangular matrix product over `Int`. -/
def rectMulZ {r k c : Nat} (M : Fin r → Fin k → Int) (N : Fin k → Fin c → Int) :
    Fin r → Fin c → Int :=
  fun i j => finSumZ k (fun t => M i t * N t j)

/-- Rectangular matrix product over `Rat`. -/
def rectMulQ {r k c : Nat} (M : Fin r → Fin k → Rat) (N : Fin k → Fin c → Rat) :
    Fin r → Fin c → Rat :=
  fun i j => finSumQ k (fun t => M i t * N t j)

/-- Lifting an integer matrix right-inverse equation `M * N = I` to `Rat`. -/
private theorem rectMulZ_lift_rat {r k : Nat} (M : Fin r → Fin k → Int) (N : Fin k → Fin r → Int)
    (h : ∀ i j : Fin r, rectMulZ M N i j = if i = j then 1 else 0) :
    ∀ i j : Fin r, rectMulQ (fun a b => (M a b : Rat)) (fun a b => (N a b : Rat)) i j =
      if i = j then 1 else 0 := by
  intro i j
  have hi := congrArg (fun z : Int => (z : Rat)) (h i j)
  unfold rectMulZ at hi
  rw [finSumZ_cast_rat] at hi
  unfold rectMulQ
  have hcast : finSumQ k (fun t => ((M i t * N t j : Int) : Rat)) =
      finSumQ k (fun t => (M i t : Rat) * (N t j : Rat)) := by
    apply finSumQ_congr; intro t; simp
  rw [← hcast, hi]
  by_cases hij : i = j
  · rw [ite_eq_left hij, ite_eq_left hij]; rfl
  · rw [ite_eq_right hij, ite_eq_right hij]; rfl

/-- Explicit 0/1 right inverse for all three `4 × 16` flattenings of `T_2` (cyclic symmetry). -/
def T2RightInv : Fin 16 → Fin 4 → Int :=
  fun col row =>
    let b := col.val / 4
    let c := col.val % 4
    if b = (row.val % 2) * 2 ∧ c = row.val / 2 then 1 else 0

/-- Explicit 0/1 right inverse for all three `4 × 16` flattenings of `D_4`. -/
def D4RightInv : Fin 16 → Fin 4 → Int :=
  fun col row =>
    if col.val = row.val * 4 + row.val then 1 else 0

/-- C1 (`T_2`, decidable): all three `4 × 16` flattenings of `T_2` have exact right inverses, hence full row rank 4. -/
theorem T2_flattenings_full_rank_dec :
    (∀ i j : Fin 4, rectMulZ (flatten1 (mulTensorZ 2)) T2RightInv i j = if i = j then 1 else 0) ∧
    (∀ i j : Fin 4, rectMulZ (flatten2 (mulTensorZ 2)) T2RightInv i j = if i = j then 1 else 0) ∧
    (∀ i j : Fin 4, rectMulZ (flatten3 (mulTensorZ 2)) T2RightInv i j = if i = j then 1 else 0) := by
  decide

/-- C1 (`D_4`, decidable): all three `4 × 16` flattenings of `D_4` have exact right inverses, hence full row rank 4. -/
theorem D4_flattenings_full_rank_dec :
    (∀ i j : Fin 4, rectMulZ (flatten1 (diagTensorZ 4)) D4RightInv i j = if i = j then 1 else 0) ∧
    (∀ i j : Fin 4, rectMulZ (flatten2 (diagTensorZ 4)) D4RightInv i j = if i = j then 1 else 0) ∧
    (∀ i j : Fin 4, rectMulZ (flatten3 (diagTensorZ 4)) D4RightInv i j = if i = j then 1 else 0) := by
  decide

/-- Any rational matrix with a right inverse has linearly independent rows over `Rat` (exact full row rank). -/
theorem right_inv_rows_independent {r c : Nat} (M : Fin r → Fin c → Rat) (R : Fin c → Fin r → Rat)
    (hMR : ∀ i j : Fin r, rectMulQ M R i j = if i = j then 1 else 0) :
    ∀ v : Fin r → Rat, (∀ k : Fin c, finSumQ r (fun i => v i * M i k) = 0) → ∀ j : Fin r, v j = 0 := by
  intro v hv j
  have hzero : finSumQ c (fun k => finSumQ r (fun i => v i * M i k) * R k j) = 0 := by
    apply finSumQ_eq_zero
    intro k
    rw [hv k]
    simp
  have hswap : finSumQ c (fun k => finSumQ r (fun i => v i * M i k) * R k j) =
      finSumQ r (fun i => v i * rectMulQ M R i j) := by
    calc
      finSumQ c (fun k => finSumQ r (fun i => v i * M i k) * R k j)
          = finSumQ c (fun k => finSumQ r (fun i => v i * M i k * R k j)) := by
            apply finSumQ_congr; intro k; rw [← finSumQ_mul_right]
      _ = finSumQ r (fun i => finSumQ c (fun k => v i * M i k * R k j)) := finSumQ_swap c r _
      _ = finSumQ r (fun i => v i * finSumQ c (fun k => M i k * R k j)) := by
            apply finSumQ_congr; intro i
            rw [← finSumQ_mul_left]
            apply finSumQ_congr; intro k; grind
  rw [hswap] at hzero
  have hsingle : finSumQ r (fun i => v i * rectMulQ M R i j) = v j := by
    rw [finSumQ_single j]
    · rw [hMR j j]; simp
    · intro i hij; rw [hMR i j, ite_eq_right hij]; simp
  rw [hsingle] at hzero
  exact hzero

/-- Rational lift of `T2RightInv`. -/
def T2RightInvQ : Fin 16 → Fin 4 → Rat := fun col row => (T2RightInv col row : Rat)

/-- Rational lift of `D4RightInv`. -/
def D4RightInvQ : Fin 16 → Fin 4 → Rat := fun col row => (D4RightInv col row : Rat)

/-- C1 (equal cut ranks over `Rat`): all three flattenings of `T_2` and `D_4` have linearly independent rows (rank 4). -/
theorem T2_and_D4_equal_cut_ranks :
    (∀ v : Fin 4 → Rat, (∀ k, finSumQ 4 (fun i => v i * flatten1 (mulTensorQ 2) i k) = 0) → ∀ j, v j = 0) ∧
    (∀ v : Fin 4 → Rat, (∀ k, finSumQ 4 (fun i => v i * flatten2 (mulTensorQ 2) i k) = 0) → ∀ j, v j = 0) ∧
    (∀ v : Fin 4 → Rat, (∀ k, finSumQ 4 (fun i => v i * flatten3 (mulTensorQ 2) i k) = 0) → ∀ j, v j = 0) ∧
    (∀ v : Fin 4 → Rat, (∀ k, finSumQ 4 (fun i => v i * flatten1 (diagTensorQ 4) i k) = 0) → ∀ j, v j = 0) ∧
    (∀ v : Fin 4 → Rat, (∀ k, finSumQ 4 (fun i => v i * flatten2 (diagTensorQ 4) i k) = 0) → ∀ j, v j = 0) ∧
    (∀ v : Fin 4 → Rat, (∀ k, finSumQ 4 (fun i => v i * flatten3 (diagTensorQ 4) i k) = 0) → ∀ j, v j = 0) := by
  have hT := T2_flattenings_full_rank_dec
  have hD := D4_flattenings_full_rank_dec
  have hf1T : flatten1 (mulTensorQ 2) = fun a b => ((flatten1 (mulTensorZ 2) a b : Int) : Rat) := by
    funext a b; simp [flatten1, mulTensorQ]
  have hf2T : flatten2 (mulTensorQ 2) = fun a b => ((flatten2 (mulTensorZ 2) a b : Int) : Rat) := by
    funext a b; simp [flatten2, mulTensorQ]
  have hf3T : flatten3 (mulTensorQ 2) = fun a b => ((flatten3 (mulTensorZ 2) a b : Int) : Rat) := by
    funext a b; simp [flatten3, mulTensorQ]
  have hf1D : flatten1 (diagTensorQ 4) = fun a b => ((flatten1 (diagTensorZ 4) a b : Int) : Rat) := by
    funext a b; simp [flatten1, diagTensorQ]
  have hf2D : flatten2 (diagTensorQ 4) = fun a b => ((flatten2 (diagTensorZ 4) a b : Int) : Rat) := by
    funext a b; simp [flatten2, diagTensorQ]
  have hf3D : flatten3 (diagTensorQ 4) = fun a b => ((flatten3 (diagTensorZ 4) a b : Int) : Rat) := by
    funext a b; simp [flatten3, diagTensorQ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf1T]; exact right_inv_rows_independent _ T2RightInvQ (rectMulZ_lift_rat (flatten1 (mulTensorZ 2)) T2RightInv hT.1)
  · rw [hf2T]; exact right_inv_rows_independent _ T2RightInvQ (rectMulZ_lift_rat (flatten2 (mulTensorZ 2)) T2RightInv hT.2.1)
  · rw [hf3T]; exact right_inv_rows_independent _ T2RightInvQ (rectMulZ_lift_rat (flatten3 (mulTensorZ 2)) T2RightInv hT.2.2)
  · rw [hf1D]; exact right_inv_rows_independent _ D4RightInvQ (rectMulZ_lift_rat (flatten1 (diagTensorZ 4)) D4RightInv hD.1)
  · rw [hf2D]; exact right_inv_rows_independent _ D4RightInvQ (rectMulZ_lift_rat (flatten2 (diagTensorZ 4)) D4RightInv hD.2.1)
  · rw [hf3D]; exact right_inv_rows_independent _ D4RightInvQ (rectMulZ_lift_rat (flatten3 (diagTensorZ 4)) D4RightInv hD.2.2)

/-- Mode-1 slice of a 3-tensor along linear form `α`. -/
def slice1 {d : Nat} (T : Tensor3 d Rat) (α : Fin d → Rat) : Fin d → Fin d → Rat :=
  fun b c => finSumQ d (fun a => α a * T a b c)

/-- Mode-2 slice of a 3-tensor along linear form `β`. -/
def slice2 {d : Nat} (T : Tensor3 d Rat) (β : Fin d → Rat) : Fin d → Fin d → Rat :=
  fun c a => finSumQ d (fun b => β b * T a b c)

/-- Mode-3 slice of a 3-tensor along linear form `γ`. -/
def slice3 {d : Nat} (T : Tensor3 d Rat) (γ : Fin d → Rat) : Fin d → Fin d → Rat :=
  fun a b => finSumQ d (fun c => γ c * T a b c)

/-- A rational matrix has rank at most `1` if it factors as an outer product `u ⊗ v`. -/
def IsRankLeOne {r c : Nat} (M : Fin r → Fin c → Rat) : Prop :=
  ∃ (u : Fin r → Rat) (v : Fin c → Rat), ∀ i j, M i j = u i * v j

/-- Every `2 × 2` minor of a rank-at-most-1 matrix vanishes. -/
theorem rank_le_one_minor_zero {r c : Nat} (M : Fin r → Fin c → Rat) (h : IsRankLeOne M)
    (i1 i2 : Fin r) (j1 j2 : Fin c) :
    M i1 j1 * M i2 j2 - M i1 j2 * M i2 j1 = 0 := by
  rcases h with ⟨u, v, huv⟩
  rw [huv i1 j1, huv i2 j2, huv i1 j2, huv i2 j1]
  grind

/-- C2 (`D_4` slices): `D_4` has a nonzero rank-1 slice in every mode (modes 1, 2, and 3). -/
theorem D4_has_rank_one_slices :
    (∃ α : Fin 4 → Rat, (∃ b c, slice1 (diagTensorQ 4) α b c ≠ 0) ∧ IsRankLeOne (slice1 (diagTensorQ 4) α)) ∧
    (∃ β : Fin 4 → Rat, (∃ c a, slice2 (diagTensorQ 4) β c a ≠ 0) ∧ IsRankLeOne (slice2 (diagTensorQ 4) β)) ∧
    (∃ γ : Fin 4 → Rat, (∃ a b, slice3 (diagTensorQ 4) γ a b ≠ 0) ∧ IsRankLeOne (slice3 (diagTensorQ 4) γ)) := by
  let e0 : Fin 4 → Rat := fun i => if i = 0 then 1 else 0
  have h1 : ∀ b c : Fin 4, slice1 (diagTensorQ 4) e0 b c = e0 b * e0 c := by
    intro b c
    unfold slice1
    rw [finSumQ_single (0 : Fin 4)]
    · unfold diagTensorQ diagTensorZ e0
      by_cases hb : b = 0
      · by_cases hc : c = 0
        · rw [hb, hc]; simp
        · rw [hb, ite_eq_left rfl, ite_eq_right hc]; simp [Ne.symm hc]
      · rw [ite_eq_right hb]; simp [Ne.symm hb]
    · intro a ha; simp [e0, ha]
  have h2 : ∀ c a : Fin 4, slice2 (diagTensorQ 4) e0 c a = e0 c * e0 a := by
    intro c a
    unfold slice2
    rw [finSumQ_single (0 : Fin 4)]
    · unfold diagTensorQ diagTensorZ e0
      by_cases hc : c = 0
      · by_cases ha : a = 0
        · rw [hc, ha]; simp
        · rw [hc, ite_eq_left rfl, ite_eq_right ha]; simp [ha]
      · rw [ite_eq_right hc]; simp [Ne.symm hc]
    · intro b hb; simp [e0, hb]
  have h3 : ∀ a b : Fin 4, slice3 (diagTensorQ 4) e0 a b = e0 a * e0 b := by
    intro a b
    unfold slice3
    rw [finSumQ_single (0 : Fin 4)]
    · unfold diagTensorQ diagTensorZ e0
      by_cases ha : a = 0
      · by_cases hb : b = 0
        · rw [ha, hb]; simp
        · rw [ha, ite_eq_left rfl, ite_eq_right hb]; simp [Ne.symm hb]
      · rw [ite_eq_right ha]
        by_cases hb : b = 0
        · rw [hb]; simp [ha]
        · simp [hb]
    · intro c hc; simp [e0, hc]
  have hnz : e0 0 * e0 0 ≠ 0 := by simp [e0]
  refine ⟨⟨e0, ⟨0, 0, by rw [h1]; exact hnz⟩, ⟨e0, e0, h1⟩⟩,
          ⟨e0, ⟨0, 0, by rw [h2]; exact hnz⟩, ⟨e0, e0, h2⟩⟩,
          ⟨e0, ⟨0, 0, by rw [h3]; exact hnz⟩, ⟨e0, e0, h3⟩⟩⟩

/-- Explicit closed form of a mode-1 slice of `T_n`: `slice1(T_n, α)[(j,k), (k',i)] = δ_{k,k'} α(i,j)`. -/
private theorem mulTensorQ_slice1_entry (n : Nat) (hn : 0 < n) (α : Fin (n * n) → Rat)
    (j k k' i : Fin n) :
    let b : Fin (n * n) := ⟨j.val * n + k.val, by
      have hj : j.val + 1 ≤ n := j.isLt
      have hk : k.val < n := k.isLt
      calc j.val * n + k.val < j.val * n + n := Nat.add_lt_add_left hk _
        _ = (j.val + 1) * n := by rw [Nat.succ_mul]
        _ ≤ n * n := Nat.mul_le_mul_right n hj⟩
    let c : Fin (n * n) := ⟨k'.val * n + i.val, by
      have hk' : k'.val + 1 ≤ n := k'.isLt
      have hi : i.val < n := i.isLt
      calc k'.val * n + i.val < k'.val * n + n := Nat.add_lt_add_left hi _
        _ = (k'.val + 1) * n := by rw [Nat.succ_mul]
        _ ≤ n * n := Nat.mul_le_mul_right n hk'⟩
    let a0 : Fin (n * n) := ⟨i.val * n + j.val, by
      have hi : i.val + 1 ≤ n := i.isLt
      have hj : j.val < n := j.isLt
      calc i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left hj _
        _ = (i.val + 1) * n := by rw [Nat.succ_mul]
        _ ≤ n * n := Nat.mul_le_mul_right n hi⟩
    slice1 (mulTensorQ n) α b c = if k = k' then α a0 else 0 := by
  intro b c a0
  have hb_div : b.val / n = j.val := by
    change (j.val * n + k.val) / n = j.val
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt k.isLt, Nat.add_zero]
  have hb_mod : b.val % n = k.val := by
    change (j.val * n + k.val) % n = k.val
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
  have hc_div : c.val / n = k'.val := by
    change (k'.val * n + i.val) / n = k'.val
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
  have hc_mod : c.val % n = i.val := by
    change (k'.val * n + i.val) % n = i.val
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  have ha0_div : a0.val / n = i.val := by
    change (i.val * n + j.val) / n = i.val
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have ha0_mod : a0.val % n = j.val := by
    change (i.val * n + j.val) % n = j.val
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  unfold slice1
  by_cases hkk : k = k'
  · rw [ite_eq_left hkk]
    rw [finSumQ_single a0]
    · unfold mulTensorQ mulTensorZ
      rw [ha0_mod, hb_div, hb_mod, hc_div, hc_mod, ha0_div, hkk]
      simp
    · intro a ha
      unfold mulTensorQ mulTensorZ
      have hcond : ¬ (a.val % n = b.val / n ∧ b.val % n = c.val / n ∧ c.val % n = a.val / n) := by
        rintro ⟨h1, _, h3⟩
        apply ha
        apply Fin.ext
        have hdiv : a.val / n = i.val := by rw [← h3, hc_mod]
        have hmod : a.val % n = j.val := by rw [h1, hb_div]
        have hdecomp := Nat.div_add_mod a.val n
        change a.val = i.val * n + j.val
        rw [hdiv, hmod, Nat.mul_comm] at hdecomp
        exact hdecomp.symm
      rw [ite_eq_right hcond]
      simp
  · rw [ite_eq_right hkk]
    apply finSumQ_eq_zero
    intro a
    unfold mulTensorQ mulTensorZ
    have hcond : ¬ (a.val % n = b.val / n ∧ b.val % n = c.val / n ∧ c.val % n = a.val / n) := by
      rintro ⟨_, h2, _⟩
      rw [hb_mod, hc_div] at h2
      exact hkk (Fin.ext h2)
    rw [ite_eq_right hcond]
    simp

/-- C2 (general `T_n` slice rank lower bound): every nonzero mode-1 slice of `T_n` has `n` linearly independent rows (matrix rank `≥ n`). -/
theorem mulTensor_nonzero_slice_rank_ge_n (n : Nat) (hn : 0 < n) (α : Fin (n * n) → Rat)
    (hα : ∃ a, α a ≠ 0) :
    ∃ (rows cols : Fin n → Fin (n * n)),
      ∀ v : Fin n → Rat,
        (∀ k' : Fin n, finSumQ n (fun k => v k * slice1 (mulTensorQ n) α (rows k) (cols k')) = 0) →
          ∀ k : Fin n, v k = 0 := by
  rcases hα with ⟨a0, ha0⟩
  let i0 : Fin n := ⟨a0.val / n, Nat.div_lt_of_lt_mul a0.isLt⟩
  let j0 : Fin n := ⟨a0.val % n, Nat.mod_lt a0.val hn⟩
  have ha0_eq : (⟨i0.val * n + j0.val, by
      have hi : i0.val + 1 ≤ n := i0.isLt
      have hj : j0.val < n := j0.isLt
      calc i0.val * n + j0.val < i0.val * n + n := Nat.add_lt_add_left hj _
        _ = (i0.val + 1) * n := by rw [Nat.succ_mul]
        _ ≤ n * n := Nat.mul_le_mul_right n hi⟩ : Fin (n * n)) = a0 := by
    apply Fin.ext
    change (a0.val / n) * n + a0.val % n = a0.val
    rw [Nat.mul_comm]
    exact Nat.div_add_mod a0.val n
  let rows : Fin n → Fin (n * n) := fun k => ⟨j0.val * n + k.val, by
    have hj : j0.val + 1 ≤ n := j0.isLt
    have hk : k.val < n := k.isLt
    calc j0.val * n + k.val < j0.val * n + n := Nat.add_lt_add_left hk _
      _ = (j0.val + 1) * n := by rw [Nat.succ_mul]
      _ ≤ n * n := Nat.mul_le_mul_right n hj⟩
  let cols : Fin n → Fin (n * n) := fun k' => ⟨k'.val * n + i0.val, by
    have hk' : k'.val + 1 ≤ n := k'.isLt
    have hi : i0.val < n := i0.isLt
    calc k'.val * n + i0.val < k'.val * n + n := Nat.add_lt_add_left hi _
      _ = (k'.val + 1) * n := by rw [Nat.succ_mul]
      _ ≤ n * n := Nat.mul_le_mul_right n hk'⟩
  refine ⟨rows, cols, ?_⟩
  intro v hv k'
  have hk' := hv k'
  have hsingle : finSumQ n (fun k => v k * slice1 (mulTensorQ n) α (rows k) (cols k')) =
      v k' * α a0 := by
    rw [finSumQ_single k']
    · have hentry := mulTensorQ_slice1_entry n hn α j0 k' k' i0
      dsimp only at hentry
      rw [ha0_eq, ite_eq_left rfl] at hentry
      change v k' * slice1 (mulTensorQ n) α (rows k') (cols k') = v k' * α a0
      rw [hentry]
    · intro k hne
      have hentry := mulTensorQ_slice1_entry n hn α j0 k k' i0
      dsimp only at hentry
      rw [ite_eq_right hne] at hentry
      change v k * slice1 (mulTensorQ n) α (rows k) (cols k') = 0
      rw [hentry]
      simp
  rw [hsingle] at hk'
  rcases Rat.mul_eq_zero.mp hk' with hv0 | hα0
  · exact hv0
  · exact absurd hα0 ha0

/-- C2 (`T_2` lacks rank-1 slices): no nonzero mode-1 slice of `T_2` has rank at most 1. -/
theorem T2_no_rank_one_slice1 (α : Fin 4 → Rat) (hα : ∃ a, α a ≠ 0) :
    ¬ IsRankLeOne (slice1 (mulTensorQ 2) α) := by
  intro hr1
  rcases hα with ⟨a0, ha0⟩
  let i0 : Fin 2 := ⟨a0.val / 2, Nat.div_lt_of_lt_mul a0.isLt⟩
  let j0 : Fin 2 := ⟨a0.val % 2, Nat.mod_lt a0.val (by decide)⟩
  have ha0_eq : (⟨i0.val * 2 + j0.val, by omega⟩ : Fin 4) = a0 := by
    apply Fin.ext; change (a0.val / 2) * 2 + a0.val % 2 = a0.val; omega
  let r0 : Fin 4 := ⟨j0.val * 2 + 0, by omega⟩
  let r1 : Fin 4 := ⟨j0.val * 2 + 1, by omega⟩
  let c0 : Fin 4 := ⟨0 * 2 + i0.val, by omega⟩
  let c1 : Fin 4 := ⟨1 * 2 + i0.val, by omega⟩
  have h00 : slice1 (mulTensorQ 2) α r0 c0 = α a0 := by
    have h := mulTensorQ_slice1_entry 2 (by decide) α j0 0 0 i0
    dsimp only at h
    rw [ite_eq_left rfl, ha0_eq] at h
    exact h
  have h11 : slice1 (mulTensorQ 2) α r1 c1 = α a0 := by
    have h := mulTensorQ_slice1_entry 2 (by decide) α j0 1 1 i0
    dsimp only at h
    rw [ite_eq_left rfl, ha0_eq] at h
    exact h
  have h01 : slice1 (mulTensorQ 2) α r0 c1 = 0 := by
    have h := mulTensorQ_slice1_entry 2 (by decide) α j0 0 1 i0
    dsimp only at h
    rw [ite_eq_right (by decide)] at h
    exact h
  have h10 : slice1 (mulTensorQ 2) α r1 c0 = 0 := by
    have h := mulTensorQ_slice1_entry 2 (by decide) α j0 1 0 i0
    dsimp only at h
    rw [ite_eq_right (by decide)] at h
    exact h
  have hmin := rank_le_one_minor_zero (slice1 (mulTensorQ 2) α) hr1 r0 r1 c0 c1
  rw [h00, h11, h01, h10] at hmin
  have hsq : α a0 * α a0 = 0 := by grind
  rcases Rat.mul_eq_zero.mp hsq with h | h <;> exact ha0 h

/-- Cyclic symmetry of `mulTensorQ n`: shifting legs cyclically preserves every entry. -/
private theorem mulTensorQ_cyclic (n : Nat) (a b c : Fin (n * n)) :
    mulTensorQ n a b c = mulTensorQ n b c a := by
  unfold mulTensorQ mulTensorZ
  by_cases h : a.val % n = b.val / n ∧ b.val % n = c.val / n ∧ c.val % n = a.val / n
  · rw [ite_eq_left h, ite_eq_left ⟨h.2.1, h.2.2, h.1⟩]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.2.2, h'.1, h'.2.1⟩)]

/-- C2 (`T_2` lacks rank-1 slices in all three modes): no nonzero slice in mode 1, 2, or 3 has rank at most 1. -/
theorem T2_no_rank_one_slice_any_mode (α : Fin 4 → Rat) (hα : ∃ a, α a ≠ 0) :
    ¬ IsRankLeOne (slice1 (mulTensorQ 2) α) ∧
    ¬ IsRankLeOne (slice2 (mulTensorQ 2) α) ∧
    ¬ IsRankLeOne (slice3 (mulTensorQ 2) α) := by
  have h1 := T2_no_rank_one_slice1 α hα
  have h2 : slice2 (mulTensorQ 2) α = slice1 (mulTensorQ 2) α := by
    funext c a
    unfold slice2 slice1
    apply finSumQ_congr
    intro b
    rw [mulTensorQ_cyclic 2 a b c]
  have h3 : slice3 (mulTensorQ 2) α = slice1 (mulTensorQ 2) α := by
    funext a b
    unfold slice3 slice1
    apply finSumQ_congr
    intro c
    rw [mulTensorQ_cyclic 2 a b c, mulTensorQ_cyclic 2 b c a]
  exact ⟨h1, by rw [h2]; exact h1, by rw [h3]; exact h1⟩

/-- Order-preserving injection `Fin m → Fin (m + 1)` omitting index `p`. -/
def skipIdx {m : Nat} (p : Fin (m + 1)) (j : Fin m) : Fin (m + 1) :=
  if j.val < p.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩

/-- Splitting `finSumQ (m + 1)` into the term at `p` plus the sum over `skipIdx p`. -/
private theorem finSumQ_skip_split : ∀ (m : Nat) (p : Fin (m + 1)) (f : Fin (m + 1) → Rat),
    finSumQ (m + 1) f = f p + finSumQ m (fun j => f (skipIdx p j)) := by
  intro m
  induction m with
  | zero =>
    intro p f
    have hp : p = 0 := Fin.ext (by omega)
    rw [hp]; simp [finSumQ]
  | succ m ihm =>
    intro p f
    cases p using Fin.cases with
    | zero =>
      rw [finSumQ]
      congr 1
    | succ p' =>
      rw [finSumQ, ihm p' (fun j => f j.succ), finSumQ]
      have h0 : skipIdx p'.succ (0 : Fin (m + 1)) = 0 := by
        apply Fin.ext; simp [skipIdx]
      have hsucc : ∀ j : Fin m, skipIdx p'.succ j.succ = (skipIdx p' j).succ := by
        intro j
        apply Fin.ext
        simp only [skipIdx, Fin.val_succ]
        split <;> split <;> simp_all
      rw [h0]
      have htail : finSumQ m (fun j => f (skipIdx p'.succ j.succ)) =
          finSumQ m (fun j => f (skipIdx p' j).succ) := by
        apply finSumQ_congr; intro j; rw [hsucc j]
      rw [htail]
      grind

/-- Every homogeneous system of `k` linear equations in `k + 1` rational unknowns has a nonzero solution. -/
theorem homog_system_nontrivial :
    ∀ (k : Nat) (A : Fin k → Fin (k + 1) → Rat),
      ∃ v : Fin (k + 1) → Rat, (∃ j, v j ≠ 0) ∧ ∀ i : Fin k, finSumQ (k + 1) (fun j => A i j * v j) = 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun _ => 1, ⟨0, by decide⟩, fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro A
    by_cases hall0 : ∀ j : Fin (k + 2), A 0 j = 0
    · let A' : Fin k → Fin (k + 1) → Rat := fun i j => A i.succ (skipIdx (Fin.last (k + 1)) j)
      obtain ⟨v', ⟨j0, hj0⟩, hv'⟩ := ih A'
      let v : Fin (k + 2) → Rat := fun x =>
        if h : x.val < k + 1 then v' ⟨x.val, h⟩ else 0
      have hv_last : v (Fin.last (k + 1)) = 0 := by
        dsimp only [v, Fin.last]
        have hnot : ¬ (k + 1 < k + 1) := Nat.lt_irrefl _
        rw [dite_eq_right hnot]
      have hv_skip : ∀ j : Fin (k + 1), v (skipIdx (Fin.last (k + 1)) j) = v' j := by
        intro j
        have hlt : j.val < (Fin.last (k + 1)).val := j.isLt
        have hsk : skipIdx (Fin.last (k + 1)) j = ⟨j.val, by omega⟩ := by
          simp [skipIdx]
        rw [hsk]
        dsimp only [v]
        rw [dite_eq_left j.isLt]
      refine ⟨v, ⟨skipIdx (Fin.last (k + 1)) j0, by rw [hv_skip]; exact hj0⟩, ?_⟩
      intro i
      cases i using Fin.cases with
      | zero =>
        apply finSumQ_eq_zero; intro j; rw [hall0 j]; simp
      | succ i' =>
        rw [finSumQ_skip_split (k + 1) (Fin.last (k + 1))]
        rw [hv_last, Rat.mul_zero, Rat.zero_add]
        have heq : finSumQ (k + 1) (fun j => A i'.succ (skipIdx (Fin.last (k + 1)) j) *
            v (skipIdx (Fin.last (k + 1)) j)) =
            finSumQ (k + 1) (fun j => A' i' j * v' j) := by
          apply finSumQ_congr; intro j; rw [hv_skip]
        rw [heq, hv' i']
    · have hex : ∃ p : Fin (k + 2), A 0 p ≠ 0 := by
        apply Classical.byContradiction
        intro hne
        exact hall0 (fun j => Classical.byContradiction (fun h => hne ⟨j, h⟩))
      obtain ⟨p, hp⟩ := hex
      let A' : Fin k → Fin (k + 1) → Rat := fun i j =>
        A i.succ (skipIdx p j) - (A i.succ p / A 0 p) * A 0 (skipIdx p j)
      obtain ⟨w, ⟨j0, hj0⟩, hw⟩ := ih A'
      let vp : Rat := -(finSumQ (k + 1) (fun j => A 0 (skipIdx p j) * w j)) / A 0 p
      let v : Fin (k + 2) → Rat := fun x =>
        if hlt : x.val < p.val then w ⟨x.val, by omega⟩
        else if hgt : p.val < x.val then w ⟨x.val - 1, by omega⟩
        else vp
      have hv_skip : ∀ j : Fin (k + 1), v (skipIdx p j) = w j := by
        intro j
        by_cases hlt : j.val < p.val
        · have hsk : skipIdx p j = ⟨j.val, by omega⟩ := by simp [skipIdx, hlt]
          rw [hsk]
          dsimp only [v]
          rw [dite_eq_left hlt]
        · have hsk : skipIdx p j = ⟨j.val + 1, by omega⟩ := by simp [skipIdx, hlt]
          rw [hsk]
          dsimp only [v]
          have h1 : ¬ (j.val + 1 < p.val) := by omega
          have h2 : p.val < j.val + 1 := by omega
          rw [dite_eq_right h1, dite_eq_left h2]
          congr 1
      have hv_p : v p = vp := by
        dsimp only [v]
        have h1 : ¬ (p.val < p.val) := Nat.lt_irrefl _
        rw [dite_eq_right h1, dite_eq_right h1]
      refine ⟨v, ⟨skipIdx p j0, by rw [hv_skip]; exact hj0⟩, ?_⟩
      intro i
      rw [finSumQ_skip_split (k + 1) p]
      have htail : finSumQ (k + 1) (fun j => A i (skipIdx p j) * v (skipIdx p j)) =
          finSumQ (k + 1) (fun j => A i (skipIdx p j) * w j) := by
        apply finSumQ_congr; intro j; rw [hv_skip]
      rw [hv_p, htail]
      cases i using Fin.cases with
      | zero =>
        dsimp only [vp]
        have hcancel : A 0 p * (-(finSumQ (k + 1) (fun j => A 0 (skipIdx p j) * w j)) / A 0 p) =
            -(finSumQ (k + 1) (fun j => A 0 (skipIdx p j) * w j)) := by grind
        rw [hcancel]
        grind
      | succ i' =>
        have hwi := hw i'
        have hexpand : finSumQ (k + 1) (fun j => A' i' j * w j) =
            finSumQ (k + 1) (fun j => A i'.succ (skipIdx p j) * w j) +
            (-(A i'.succ p / A 0 p)) * finSumQ (k + 1) (fun j => A 0 (skipIdx p j) * w j) := by
          rw [← finSumQ_mul_left, ← finSumQ_add]
          apply finSumQ_congr
          intro j
          dsimp only [A']
          grind
        rw [hexpand] at hwi
        dsimp only [vp]
        have hrearr : A i'.succ p * (-(finSumQ (k + 1) (fun j => A 0 (skipIdx p j) * w j)) / A 0 p) =
            (-(A i'.succ p / A 0 p)) * finSumQ (k + 1) (fun j => A 0 (skipIdx p j) * w j) := by grind
        rw [hrearr]
        grind

/-- A 3-tensor has tensor rank at most `r` over `Rat` (equivalently, restricts from `D_r`). -/
def TensorRankLe {d : Nat} (T : Tensor3 d Rat) (r : Nat) : Prop :=
  ∃ (A B C : Fin d → Fin r → Rat),
    ∀ x y z : Fin d, T x y z = finSumQ r (fun t => A x t * B y t * C z t)

/-- `D_4` trivially has tensor rank at most 4. -/
theorem D4_rank_le_four : TensorRankLe (diagTensorQ 4) 4 := by
  let I : Fin 4 → Fin 4 → Rat := fun x t => if x = t then 1 else 0
  refine ⟨I, I, I, ?_⟩
  intro x y z
  rw [finSumQ_single x]
  · unfold diagTensorQ diagTensorZ I
    by_cases hxy : x = y
    · by_cases hyz : y = z
      · rw [hxy, hyz]; simp
      · rw [hxy]; simp [hyz, Ne.symm hyz]
    · simp [hxy, Ne.symm hxy]
  · intro t ht; simp [I, Ne.symm ht]

/-- C3 (whole vs. cuts): `T_2` has no rank-4 decomposition over `Rat` (`rank(T_2) > 4`). -/
theorem T2_not_rank_le_four : ¬ TensorRankLe (mulTensorQ 2) 4 := by
  rintro ⟨A, B, C, hT⟩
  let M : Fin 3 → Fin 4 → Rat := fun r x => A x r.succ
  obtain ⟨α, hα_nz, hα_orth⟩ := homog_system_nontrivial 3 M
  apply T2_no_rank_one_slice1 α hα_nz
  let s0 : Rat := finSumQ 4 (fun x => α x * A x 0)
  refine ⟨fun y => s0 * B y 0, fun z => C z 0, ?_⟩
  intro y z
  unfold slice1
  calc
    finSumQ 4 (fun x => α x * mulTensorQ 2 x y z)
        = finSumQ 4 (fun x => α x * finSumQ 4 (fun t => A x t * B y t * C z t)) := by
          apply finSumQ_congr; intro x; rw [hT x y z]
    _ = finSumQ 4 (fun x => finSumQ 4 (fun t => (α x * A x t) * (B y t * C z t))) := by
          apply finSumQ_congr; intro x
          rw [← finSumQ_mul_left]
          apply finSumQ_congr; intro t; grind
    _ = finSumQ 4 (fun t => finSumQ 4 (fun x => (α x * A x t) * (B y t * C z t))) :=
          finSumQ_swap 4 4 _
    _ = finSumQ 4 (fun t => finSumQ 4 (fun x => α x * A x t) * (B y t * C z t)) := by
          apply finSumQ_congr; intro t; rw [finSumQ_mul_right]
    _ = s0 * (B y 0 * C z 0) := by
          rw [finSumQ_single (0 : Fin 4)]
          · intro t ht
            cases t using Fin.cases with
            | zero => exact absurd rfl ht
            | succ r =>
              have hr := hα_orth r
              have hcomm : finSumQ 4 (fun x => α x * A x r.succ) =
                  finSumQ 4 (fun x => M r x * α x) := by
                apply finSumQ_congr; intro x; dsimp only [M]; grind
              rw [hcomm, hr]
              simp
    _ = (s0 * B y 0) * C z 0 := by grind

/-- Tensor restriction `T ≤ U` over `Rat`: linear maps on the three legs pull `U` back to `T`. -/
def TensorRestricts {d1 d2 : Nat} (T : Tensor3 d1 Rat) (U : Tensor3 d2 Rat) : Prop :=
  ∃ (A B C : Fin d1 → Fin d2 → Rat),
    ∀ x y z : Fin d1,
      T x y z = finSumQ d2 (fun a => finSumQ d2 (fun b => finSumQ d2 (fun c =>
        A x a * B y b * C z c * U a b c)))

/-- Two tensors are restriction-equivalent if each restricts from the other. -/
def TensorRestrictionEquiv {d : Nat} (T U : Tensor3 d Rat) : Prop :=
  TensorRestricts T U ∧ TensorRestricts U T

/-- Restricting from the diagonal tensor `D_r` is equivalent to having tensor rank at most `r`. -/
private theorem restricts_diag_implies_rank_le {d r : Nat} (T : Tensor3 d Rat)
    (h : TensorRestricts T (diagTensorQ r)) : TensorRankLe T r := by
  rcases h with ⟨A, B, C, hT⟩
  refine ⟨A, B, C, ?_⟩
  intro x y z
  rw [hT x y z]
  apply finSumQ_congr
  intro a
  rw [finSumQ_single a]
  · rw [finSumQ_single a]
    · unfold diagTensorQ diagTensorZ; simp
    · intro c hca; unfold diagTensorQ diagTensorZ; rw [ite_eq_right (fun h => hca h.2.symm)]; simp
  · intro b hba
    apply finSumQ_eq_zero
    intro c
    unfold diagTensorQ diagTensorZ
    rw [ite_eq_right (fun h => hba h.1.symm)]
    simp

/-- C3 (main separation): `T_2` does not restrict from `D_4` and is not restriction-equivalent to `D_4`. -/
theorem T2_not_restriction_equiv_D4 :
    ¬ TensorRestricts (mulTensorQ 2) (diagTensorQ 4) ∧
    ¬ TensorRestrictionEquiv (mulTensorQ 2) (diagTensorQ 4) := by
  have hnr : ¬ TensorRestricts (mulTensorQ 2) (diagTensorQ 4) :=
    fun h => T2_not_rank_le_four (restricts_diag_implies_rank_le (mulTensorQ 2) h)
  exact ⟨hnr, fun h => hnr h.1⟩

/-! ## D. The commutator contains matrix multiplication -/

/-- Square `n × n` integer matrices as functions `Fin n → Fin n → Int`. -/
abbrev IntMat (n : Nat) := Fin n → Fin n → Int

namespace IntMat

/-- Matrix multiplication over `Int`. -/
def mul {n : Nat} (A B : IntMat n) : IntMat n :=
  fun i k => finSumZ n (fun j => A i j * B j k)

/-- Matrix commutator `[A, B] = AB - BA` over `Int`. -/
def comm {n : Nat} (A B : IntMat n) : IntMat n :=
  fun i k => A.mul B i k - B.mul A i k

/-- General bilinear combination `α AB + β BA` over `Int`. -/
def bilinCombo {n : Nat} (α β : Int) (A B : IntMat n) : IntMat n :=
  fun i k => α * A.mul B i k + β * B.mul A i k

end IntMat

/-- Embed an `m × m` block `A` into block `(1, 2)` (0-based `(0, 1)`) of a `3m × 3m` matrix. -/
def block12 {m : Nat} (A : IntMat m) : IntMat (3 * m) :=
  fun r c =>
    if hr : r.val < m then
      if hc : m ≤ c.val ∧ c.val < 2 * m then
        A ⟨r.val, hr⟩ ⟨c.val - m, by omega⟩
      else 0
    else 0

/-- Embed an `m × m` block `B` into block `(2, 3)` (0-based `(1, 2)`) of a `3m × 3m` matrix. -/
def block23 {m : Nat} (B : IntMat m) : IntMat (3 * m) :=
  fun r c =>
    if hr : m ≤ r.val ∧ r.val < 2 * m then
      if hc : 2 * m ≤ c.val ∧ c.val < 3 * m then
        B ⟨r.val - m, by omega⟩ ⟨c.val - 2 * m, by omega⟩
      else 0
    else 0

/-- Read block `(1, 3)` (0-based `(0, 2)`) out of a `3m × 3m` matrix. -/
def readBlock13 {m : Nat} (M : IntMat (3 * m)) : IntMat m :=
  fun i k => M ⟨i.val, by omega⟩ ⟨2 * m + k.val, by omega⟩

/-- Sum of `f (start + 0) + ... + f (start + len - 1)` over `Nat`. -/
private def natSumZ (start : Nat) : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | len + 1, f => f start + natSumZ (start + 1) len f

/-- `natSumZ` splits additively across concatenated intervals. -/
private theorem natSumZ_add (start a b : Nat) (f : Nat → Int) :
    natSumZ start (a + b) f = natSumZ start a f + natSumZ (start + a) b f := by
  induction a generalizing start with
  | zero => simp [natSumZ]
  | succ a ih =>
    have hsucc : a + 1 + b = (a + b) + 1 := by omega
    rw [hsucc, natSumZ, ih (start + 1), natSumZ]
    have hst : start + 1 + a = start + (a + 1) := by omega
    rw [hst]
    omega

/-- Relating `finSumZ` to `natSumZ` with offset `start`. -/
private theorem finSumZ_eq_natSumZ (start n : Nat) (f : Fin n → Int) (g : Nat → Int)
    (h : ∀ j : Fin n, f j = g (start + j.val)) :
    finSumZ n f = natSumZ start n g := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    have h0 : f 0 = g start := by simpa using h 0
    rw [finSumZ, natSumZ, h0]
    congr 1
    exact ih (start + 1) (fun j => f j.succ) (fun j => by
      have hj := h j.succ
      have hst : start + 1 + j.val = start + (j.val + 1) := by omega
      rw [hst]
      exact hj)

/-- Splitting a `finSumZ` over `3 * m` into three blocks of size `m`. -/
private theorem finSumZ_three_blocks (m : Nat) (f : Fin (3 * m) → Int) :
    finSumZ (3 * m) f =
      finSumZ m (fun j => f ⟨j.val, by omega⟩) +
      finSumZ m (fun j => f ⟨m + j.val, by omega⟩) +
      finSumZ m (fun j => f ⟨2 * m + j.val, by omega⟩) := by
  let g : Nat → Int := fun t => if h : t < 3 * m then f ⟨t, h⟩ else 0
  have hfull : finSumZ (3 * m) f = natSumZ 0 (3 * m) g :=
    finSumZ_eq_natSumZ 0 (3 * m) f g (fun j => by simp [g, j.isLt])
  have h1 : finSumZ m (fun j => f ⟨j.val, by omega⟩) = natSumZ 0 m g :=
    finSumZ_eq_natSumZ 0 m _ g (fun j => by
      have hlt : j.val < 3 * m := by omega
      simp [g, hlt])
  have h2 : finSumZ m (fun j => f ⟨m + j.val, by omega⟩) = natSumZ m m g :=
    finSumZ_eq_natSumZ m m _ g (fun j => by
      have hlt : m + j.val < 3 * m := by omega
      simp [g, hlt])
  have h3 : finSumZ m (fun j => f ⟨2 * m + j.val, by omega⟩) = natSumZ (2 * m) m g :=
    finSumZ_eq_natSumZ (2 * m) m _ g (fun j => by
      have hlt : 2 * m + j.val < 3 * m := by omega
      simp [g, hlt])
  rw [hfull, h1, h2, h3]
  have h3m : 3 * m = (m + m) + m := by omega
  rw [h3m, natSumZ_add 0 (m + m) m g, natSumZ_add 0 m m g]
  have h2m : 0 + (m + m) = 2 * m := by omega
  have hm0 : 0 + m = m := by omega
  rw [h2m, hm0]

/-- D1 (forward product): block `(1, 3)` of `block12(A) * block23(B)` equals `A * B` for any block size `m`. -/
theorem block_mul_12_23 {m : Nat} (A B : IntMat m) (i k : Fin m) :
    readBlock13 ((block12 A).mul (block23 B)) i k = A.mul B i k := by
  unfold readBlock13 IntMat.mul
  rw [finSumZ_three_blocks m]
  have h1 : finSumZ m (fun j => block12 A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ *
      block23 B ⟨j.val, by omega⟩ ⟨2 * m + k.val, by omega⟩) = 0 := by
    apply finSumZ_eq_zero; intro j
    have hnot : ¬ (m ≤ j.val ∧ j.val < 2 * m) := by omega
    simp [block12, hnot]
  have h3 : finSumZ m (fun j => block12 A ⟨i.val, by omega⟩ ⟨2 * m + j.val, by omega⟩ *
      block23 B ⟨2 * m + j.val, by omega⟩ ⟨2 * m + k.val, by omega⟩) = 0 := by
    apply finSumZ_eq_zero; intro j
    have hnot : ¬ (m ≤ 2 * m + j.val ∧ 2 * m + j.val < 2 * m) := by omega
    simp [block12, hnot]
  have h2 : finSumZ m (fun j => block12 A ⟨i.val, by omega⟩ ⟨m + j.val, by omega⟩ *
      block23 B ⟨m + j.val, by omega⟩ ⟨2 * m + k.val, by omega⟩) =
      finSumZ m (fun j => A i j * B j k) := by
    apply finSumZ_congr; intro j
    have hi : i.val < m := i.isLt
    have hj : m ≤ m + j.val ∧ m + j.val < 2 * m := by omega
    have hk : 2 * m ≤ 2 * m + k.val ∧ 2 * m + k.val < 3 * m := by omega
    simp only [block12, block23, hi, hj, hk, and_self, dite_true]
    have e1 : (⟨m + j.val - m, by omega⟩ : Fin m) = j := Fin.ext (by simp)
    have e2 : (⟨2 * m + k.val - 2 * m, by omega⟩ : Fin m) = k := Fin.ext (by simp)
    have e0 : (⟨i.val, hi⟩ : Fin m) = i := Fin.ext rfl
    rw [e0, e1, e2]
  rw [h1, h2, h3]
  omega

/-- D1 (reverse product): `block23(B) * block12(A)` vanishes identically for any block size `m`. -/
theorem block_mul_23_12_zero {m : Nat} (A B : IntMat m) (r s : Fin (3 * m)) :
    (block23 B).mul (block12 A) r s = 0 := by
  unfold IntMat.mul
  apply finSumZ_eq_zero
  intro j
  by_cases hj : j.val < m
  · have hnot : ¬ (2 * m ≤ j.val) := by omega
    simp [block23, hnot]
  · simp [block12, hj]

/-- D1 (general commutator): block `(1, 3)` of `[block12 A, block23 B]` equals `A * B` for every size `m`. -/
theorem block_comm_12_23 {m : Nat} (A B : IntMat m) (i k : Fin m) :
    readBlock13 ((block12 A).comm (block23 B)) i k = A.mul B i k := by
  unfold readBlock13 IntMat.comm
  have h1 := block_mul_12_23 A B i k
  unfold readBlock13 at h1
  rw [h1, block_mul_23_12_zero A B]
  omega

/-- D1 (general reversed commutator): reversing `[block23 B, block12 A]` isolates `-(A * B)` in block `(1, 3)`. -/
theorem block_comm_reversed {m : Nat} (A B : IntMat m) (i k : Fin m) :
    readBlock13 ((block23 B).comm (block12 A)) i k = -(A.mul B i k) := by
  unfold readBlock13 IntMat.comm
  have h1 := block_mul_12_23 A B i k
  unfold readBlock13 at h1
  rw [block_mul_23_12_zero A B, h1]
  omega

/-- D1 (general bilinear combination): `α AB + β BA` isolates `α(AB)` on `(block12 A, block23 B)` and `β(AB)` when reversed. -/
theorem block_bilinCombo_isolates_both {m : Nat} (α β : Int) (A B : IntMat m) (i k : Fin m) :
    readBlock13 (IntMat.bilinCombo α β (block12 A) (block23 B)) i k = α * A.mul B i k ∧
    readBlock13 (IntMat.bilinCombo α β (block23 B) (block12 A)) i k = β * A.mul B i k := by
  unfold readBlock13 IntMat.bilinCombo
  have h1 := block_mul_12_23 A B i k
  unfold readBlock13 at h1
  rw [h1, block_mul_23_12_zero A B]
  exact ⟨by grind, by grind⟩

/-- Explicit `1 × 1` integer matrix wrapper for block-size-1 verification. -/
def mat1 (a : Int) : IntMat 1 := fun _ _ => a

/-- Explicit `2 × 2` integer matrix wrapper for block-size-2 verification. -/
def mat2 (a00 a01 a10 a11 : Int) : IntMat 2 := fun i j =>
  match i.val, j.val with
  | 0, 0 => a00
  | 0, 1 => a01
  | 1, 0 => a10
  | _, _ => a11

/-- D2 (block size 1): in `3 × 3` integer matrices, block `(1, 3)` of `[block12 a, block23 b]` is `a * b` and reversed is `-(a * b)`. -/
theorem block_comm_size1 (a b : Int) :
    readBlock13 ((block12 (mat1 a)).comm (block23 (mat1 b))) 0 0 = a * b ∧
    readBlock13 ((block23 (mat1 b)).comm (block12 (mat1 a))) 0 0 = -(a * b) := by
  have h1 := block_comm_12_23 (mat1 a) (mat1 b) 0 0
  have h2 := block_comm_reversed (mat1 a) (mat1 b) 0 0
  have hmul : (mat1 a).mul (mat1 b) 0 0 = a * b := by
    simp [IntMat.mul, finSumZ, mat1]
  rw [hmul] at h1 h2
  exact ⟨h1, h2⟩

/-- D2 (block size 2): in `6 × 6` integer matrices, block `(1, 3)` of `[block12 A, block23 B]` equals the explicit `2 × 2` product `A * B`, and reversed equals `-(A * B)`. -/
theorem block_comm_size2 (a00 a01 a10 a11 b00 b01 b10 b11 : Int) :
    let A := mat2 a00 a01 a10 a11
    let B := mat2 b00 b01 b10 b11
    let C := readBlock13 ((block12 A).comm (block23 B))
    let Cr := readBlock13 ((block23 B).comm (block12 A))
    C 0 0 = a00 * b00 + a01 * b10 ∧
    C 0 1 = a00 * b01 + a01 * b11 ∧
    C 1 0 = a10 * b00 + a11 * b10 ∧
    C 1 1 = a10 * b01 + a11 * b11 ∧
    Cr 0 0 = -(a00 * b00 + a01 * b10) ∧
    Cr 0 1 = -(a00 * b01 + a01 * b11) ∧
    Cr 1 0 = -(a10 * b00 + a11 * b10) ∧
    Cr 1 1 = -(a10 * b01 + a11 * b11) := by
  intro A B C Cr
  have hmul (i k : Fin 2) : A.mul B i k = A i 0 * B 0 k + A i 1 * B 1 k := by
    simp only [IntMat.mul, finSumZ]
    change A i 0 * B 0 k + (A i 1 * B 1 k + 0) = _
    omega
  dsimp only [C, Cr]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [block_comm_12_23, hmul]; rfl
  · rw [block_comm_12_23, hmul]; rfl
  · rw [block_comm_12_23, hmul]; rfl
  · rw [block_comm_12_23, hmul]; rfl
  · rw [block_comm_reversed, hmul]; rfl
  · rw [block_comm_reversed, hmul]; rfl
  · rw [block_comm_reversed, hmul]; rfl
  · rw [block_comm_reversed, hmul]; rfl

/-! ## F. The syllogism as a conditional Lean statement -/

/-- A bilinear law specified by its two input types, its output type, and its evaluation map. -/
structure BilinearLaw where
  A : Type
  B : Type
  C : Type
  eval : A → B → C

/-- The `m × m` integer matrix multiplication law. -/
def matMulLaw (m : Nat) : BilinearLaw :=
  ⟨IntMat m, IntMat m, IntMat m, IntMat.mul⟩

/-- The `n × n` integer matrix commutator law. -/
def commLaw (n : Nat) : BilinearLaw :=
  ⟨IntMat n, IntMat n, IntMat n, IntMat.comm⟩

/-- A restriction witnessing that `law` contains `sub`: encoding inputs and decoding output recovers `sub.eval`. -/
structure Contains (law sub : BilinearLaw) where
  encA : sub.A → law.A
  encB : sub.B → law.B
  decC : law.C → sub.C
  sound : ∀ a b, decC (law.eval (encA a) (encB b)) = sub.eval a b

/-- Composing two restriction witnesses along a chain `L ≥ M ≥ K`. -/
def containsComp {L M K : BilinearLaw} (r1 : Contains L M) (r2 : Contains M K) :
    Contains L K :=
  { encA := fun a => r1.encA (r2.encA a)
    encB := fun b => r1.encB (r2.encB b)
    decC := fun c => r2.decC (r1.decC c)
    sound := fun a b => by rw [r1.sound, r2.sound] }

/-- Predicate: a bilinear law contains matrix multiplication of side `m`. -/
def ContainsMatMul (law : BilinearLaw) (m : Nat) : Prop :=
  Nonempty (Contains law (matMulLaw m))

/-- An exact cost model assigning to each bilinear law a type of exact methods and a cost function
    that is monotone under restriction. -/
structure ExactCostModel where
  Method : BilinearLaw → Type
  cost : {law : BilinearLaw} → Method law → Nat
  restrict : {law sub : BilinearLaw} → Contains law sub → Method law → Method sub
  cost_restrict_le : ∀ {law sub : BilinearLaw} (r : Contains law sub) (p : Method law),
    cost (restrict r p) ≤ cost p

/-- F1 (transitivity): if `L` contains `M` and `M` contains `m × m` multiplication, then `L` contains it too. -/
theorem contains_trans {L M : BilinearLaw} {m : Nat}
    (h1 : Nonempty (Contains L M)) (h2 : ContainsMatMul M m) :
    ContainsMatMul L m := by
  rcases h1 with ⟨r1⟩
  rcases h2 with ⟨r2⟩
  exact ⟨containsComp r1 r2⟩

/-- F2 (the conditional syllogism): if `law` contains matrix multiplication of side `m` and every
    exact method for multiplication of side `m` costs at least `L m`, then every exact method for
    `law` costs at least `L m`. -/
theorem syllogism_lower_bound (cm : ExactCostModel) (law : BilinearLaw) (m : Nat)
    (L : Nat → Nat)
    (hContains : ContainsMatMul law m)
    (hLower : ∀ q : cm.Method (matMulLaw m), L m ≤ cm.cost q) :
    ∀ p : cm.Method law, L m ≤ cm.cost p := by
  intro p
  rcases hContains with ⟨r⟩
  have hq := hLower (cm.restrict r p)
  have hle := cm.cost_restrict_le r p
  exact Nat.le_trans hq hle

/-- F3 (concrete witness from Section D): the `(3m) × (3m)` integer matrix commutator contains `m × m` matrix multiplication. -/
theorem commLaw_contains_matMul (m : Nat) : ContainsMatMul (commLaw (3 * m)) m := by
  refine ⟨⟨block12, block23, readBlock13, ?_⟩⟩
  intro A B
  funext i k
  exact block_comm_12_23 A B i k

/-- F4 (concrete corollary): any lower bound `L m` on exact methods for `m × m` multiplication transfers to the `(3m) × (3m)` commutator. -/
theorem commLaw_lower_bound (cm : ExactCostModel) (m : Nat) (L : Nat → Nat)
    (hLower : ∀ q : cm.Method (matMulLaw m), L m ≤ cm.cost q) :
    ∀ p : cm.Method (commLaw (3 * m)), L m ≤ cm.cost p :=
  syllogism_lower_bound cm (commLaw (3 * m)) m L (commLaw_contains_matMul m) hLower

/-- Concrete realization of bilinear tensor rank over `Int` on finite-dimensional coordinate spaces,
    witnessing that the `ExactCostModel` restriction monotonicity holds constructively. -/
structure CoordBilinearLaw where
  dA : Nat
  dB : Nat
  dC : Nat
  eval : (Fin dA → Int) → (Fin dB → Int) → (Fin dC → Int)

/-- A rank-1 bilinear term `(u, v, w)` sending `(a, b)` to `⟨u, a⟩ · ⟨v, b⟩ · w`. -/
structure RankOneTerm (dA dB dC : Nat) where
  u : Fin dA → Int
  v : Fin dB → Int
  w : Fin dC → Int

/-- Evaluate a list of rank-1 bilinear terms at `(a, b)` and output coordinate `k`. -/
def evalRankDecomp {dA dB dC : Nat} (terms : List (RankOneTerm dA dB dC))
    (a : Fin dA → Int) (b : Fin dB → Int) (k : Fin dC) : Int :=
  terms.foldr (fun t acc =>
    finSumZ dA (fun i => t.u i * a i) * finSumZ dB (fun j => t.v j * b j) * t.w k + acc) 0

/-- A linear restriction between coordinate bilinear laws. -/
structure LinearContains (law sub : CoordBilinearLaw) where
  encA : Fin law.dA → Fin sub.dA → Int
  encB : Fin law.dB → Fin sub.dB → Int
  decC : Fin sub.dC → Fin law.dC → Int
  sound : ∀ (a : Fin sub.dA → Int) (b : Fin sub.dB → Int) (k : Fin sub.dC),
    finSumZ law.dC (fun l => decC k l *
      law.eval (fun i => finSumZ sub.dA (fun p => encA i p * a p))
               (fun j => finSumZ sub.dB (fun q => encB j q * b q)) l) =
      sub.eval a b k

/-- Linear helper: finite sums over `Int` distribute over addition. -/
private theorem finSumZ_add (n : Nat) (f g : Fin n → Int) :
    finSumZ n (fun j => f j + g j) = finSumZ n f + finSumZ n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finSumZ, finSumZ, finSumZ, ih]; omega

/-- Linear helper: factoring a left scalar out of `finSumZ`. -/
private theorem finSumZ_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    finSumZ n (fun j => c * f j) = c * finSumZ n f := by
  induction n with
  | zero => simp [finSumZ]
  | succ n ih => rw [finSumZ, finSumZ, ih]; grind

/-- Linear helper: factoring a right scalar out of `finSumZ`. -/
private theorem finSumZ_mul_right (n : Nat) (f : Fin n → Int) (c : Int) :
    finSumZ n (fun j => f j * c) = finSumZ n f * c := by
  induction n with
  | zero => simp [finSumZ]
  | succ n ih => rw [finSumZ, finSumZ, ih]; grind

/-- Linear helper: swapping two nested finite sums over `Int`. -/
private theorem finSumZ_swap (m n : Nat) (f : Fin m → Fin n → Int) :
    finSumZ m (fun i => finSumZ n (fun j => f i j)) =
      finSumZ n (fun j => finSumZ m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSumZ]
    exact (finSumZ_eq_zero n _ (fun _ => rfl)).symm
  | succ m ih =>
    simp only [finSumZ]
    rw [ih (fun i j => f i.succ j), ← finSumZ_add]

/-- Pull back a rank-1 bilinear term along linear maps `(encA, encB, decC)`. -/
def pullBackTerm {law sub : CoordBilinearLaw} (r : LinearContains law sub)
    (t : RankOneTerm law.dA law.dB law.dC) : RankOneTerm sub.dA sub.dB sub.dC :=
  { u := fun p => finSumZ law.dA (fun i => t.u i * r.encA i p)
    v := fun q => finSumZ law.dB (fun j => t.v j * r.encB j q)
    w := fun k => finSumZ law.dC (fun l => r.decC k l * t.w l) }

/-- F5 (constructive pullback of bilinear rank): pulling back an exact rank-`r` decomposition along
    a linear restriction yields an exact decomposition of the sub-law with the exact same term count. -/
theorem rankDecomp_pullback_exact {law sub : CoordBilinearLaw} (r : LinearContains law sub)
    (terms : List (RankOneTerm law.dA law.dB law.dC))
    (hexact : ∀ a b l, evalRankDecomp terms a b l = law.eval a b l) :
    let pulled := terms.map (pullBackTerm r)
    pulled.length ≤ terms.length ∧
    ∀ a b k, evalRankDecomp pulled a b k = sub.eval a b k := by
  intro pulled
  refine ⟨by simp [pulled], ?_⟩
  intro a b k
  let a' : Fin law.dA → Int := fun i => finSumZ sub.dA (fun p => r.encA i p * a p)
  let b' : Fin law.dB → Int := fun j => finSumZ sub.dB (fun q => r.encB j q * b q)
  rw [← r.sound a b k]
  have hstep : ∀ ts : List (RankOneTerm law.dA law.dB law.dC),
      evalRankDecomp (ts.map (pullBackTerm r)) a b k =
        finSumZ law.dC (fun l => r.decC k l * evalRankDecomp ts a' b' l) := by
    intro ts
    induction ts with
    | nil =>
      simp only [List.map_nil, evalRankDecomp, List.foldr_nil]
      exact (finSumZ_eq_zero law.dC _ (fun l => by simp)).symm
    | cons t ts ih =>
      simp only [List.map_cons, evalRankDecomp, List.foldr_cons] at ih ⊢
      rw [ih]
      have hu : finSumZ sub.dA (fun p => (pullBackTerm r t).u p * a p) =
          finSumZ law.dA (fun i => t.u i * a' i) := by
        calc
          finSumZ sub.dA (fun p => finSumZ law.dA (fun i => t.u i * r.encA i p) * a p)
              = finSumZ sub.dA (fun p => finSumZ law.dA (fun i => t.u i * r.encA i p * a p)) := by
                apply finSumZ_congr; intro p; rw [← finSumZ_mul_right]
          _ = finSumZ law.dA (fun i => finSumZ sub.dA (fun p => t.u i * r.encA i p * a p)) :=
                finSumZ_swap sub.dA law.dA _
          _ = finSumZ law.dA (fun i => t.u i * finSumZ sub.dA (fun p => r.encA i p * a p)) := by
                apply finSumZ_congr; intro i
                rw [← finSumZ_mul_left]
                apply finSumZ_congr; intro p; grind
      have hv : finSumZ sub.dB (fun q => (pullBackTerm r t).v q * b q) =
          finSumZ law.dB (fun j => t.v j * b' j) := by
        calc
          finSumZ sub.dB (fun q => finSumZ law.dB (fun j => t.v j * r.encB j q) * b q)
              = finSumZ sub.dB (fun q => finSumZ law.dB (fun j => t.v j * r.encB j q * b q)) := by
                apply finSumZ_congr; intro q; rw [← finSumZ_mul_right]
          _ = finSumZ law.dB (fun j => finSumZ sub.dB (fun q => t.v j * r.encB j q * b q)) :=
                finSumZ_swap sub.dB law.dB _
          _ = finSumZ law.dB (fun j => t.v j * finSumZ sub.dB (fun q => r.encB j q * b q)) := by
                apply finSumZ_congr; intro j
                rw [← finSumZ_mul_left]
                apply finSumZ_congr; intro q; grind
      rw [hu, hv]
      have hterm :
          finSumZ law.dA (fun i => t.u i * a' i) * finSumZ law.dB (fun j => t.v j * b' j) *
            (pullBackTerm r t).w k =
          finSumZ law.dC (fun l => r.decC k l *
            (finSumZ law.dA (fun i => t.u i * a' i) * finSumZ law.dB (fun j => t.v j * b' j) * t.w l)) := by
        dsimp only [pullBackTerm]
        rw [← finSumZ_mul_left]
        apply finSumZ_congr; intro l; grind
      change _ + finSumZ law.dC (fun l => r.decC k l * evalRankDecomp ts a' b' l) = _
      rw [hterm, ← finSumZ_add]
      apply finSumZ_congr; intro l
      change _ = r.decC k l * (_ + evalRankDecomp ts a' b' l)
      grind
  rw [hstep terms]
  apply finSumZ_congr; intro l
  rw [hexact a' b' l]

/-! ## G. Linear restriction on coordinate bilinear laws and the dimension obstruction -/

/-- A sum over `Fin n` where every term except at index `p` is zero equals the term at `p`. -/
private theorem finSumZ_single : ∀ {n : Nat} (p : Fin n) (f : Fin n → Int),
    (∀ j, j ≠ p → f j = 0) → finSumZ n f = f p
  | 0, p, _, _ => p.elim0
  | n + 1, p, f, h => by
    cases p using Fin.cases with
    | zero =>
      rw [finSumZ, finSumZ_eq_zero n _ (fun j => h j.succ (Fin.succ_ne_zero j)), Int.add_zero]
    | succ p' =>
      rw [finSumZ, h 0 (Fin.succ_ne_zero p').symm, Int.zero_add]
      exact finSumZ_single p' (fun j => f j.succ) fun j hj =>
        h j.succ fun hEq => hj (Fin.succ_inj.mp hEq)

/-- Encode matrix coordinates `(i, j)` in `Fin n × Fin n` as a flat index in `Fin (n * n)`. -/
def encodeIdx {n : Nat} (i j : Fin n) : Fin (n * n) :=
  ⟨i.val * n + j.val, by
    have hi : i.val + 1 ≤ n := i.isLt
    have hmul : (i.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n hi
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega⟩

/-- Row index of a flat matrix index in `Fin (n * n)`. -/
def decodeRow {n : Nat} (k : Fin (n * n)) : Fin n :=
  ⟨k.val / n, by
    have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by
      subst h0
      exact Nat.not_lt_zero _ k.isLt
    exact (Nat.div_lt_iff_lt_mul hn).mpr k.isLt⟩

/-- Column index of a flat matrix index in `Fin (n * n)`. -/
def decodeCol {n : Nat} (k : Fin (n * n)) : Fin n :=
  ⟨k.val % n, by
    have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by
      subst h0
      exact Nat.not_lt_zero _ k.isLt
    exact Nat.mod_lt k.val hn⟩

theorem decodeRow_encodeIdx {n : Nat} (i j : Fin n) : decodeRow (encodeIdx i j) = i := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  apply Fin.ext
  change (i.val * n + j.val) / n = i.val
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt j.isLt, Nat.zero_add]

theorem decodeCol_encodeIdx {n : Nat} (i j : Fin n) : decodeCol (encodeIdx i j) = j := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  apply Fin.ext
  change (i.val * n + j.val) % n = j.val
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]

theorem encodeIdx_decode {n : Nat} (k : Fin (n * n)) :
    encodeIdx (decodeRow k) (decodeCol k) = k := by
  apply Fin.ext
  change (k.val / n) * n + k.val % n = k.val
  rw [Nat.mul_comm, Nat.div_add_mod]

/-- Unflatten a vector of length `n * n` into an `n × n` integer matrix. -/
def matOfVec (n : Nat) (v : Fin (n * n) → Int) : IntMat n :=
  fun i j => v (encodeIdx i j)

/-- Flatten an `n × n` integer matrix into a vector of length `n * n`. -/
def vecOfMat (n : Nat) (A : IntMat n) : Fin (n * n) → Int :=
  fun k => A (decodeRow k) (decodeCol k)

theorem matOfVec_vecOfMat (n : Nat) (A : IntMat n) : matOfVec n (vecOfMat n A) = A := by
  funext i j
  simp only [matOfVec, vecOfMat, decodeRow_encodeIdx, decodeCol_encodeIdx]

theorem vecOfMat_matOfVec (n : Nat) (v : Fin (n * n) → Int) : vecOfMat n (matOfVec n v) = v := by
  funext k
  simp only [vecOfMat, matOfVec, encodeIdx_decode]

/-- The `m × m` integer matrix multiplication law on coordinate space `Fin (m * m) → Int`. -/
def coordMatMulLaw (m : Nat) : CoordBilinearLaw :=
  ⟨m * m, m * m, m * m, fun a b => vecOfMat m (IntMat.mul (matOfVec m a) (matOfVec m b))⟩

/-- The `n × n` integer matrix commutator law on coordinate space `Fin (n * n) → Int`. -/
def coordCommLaw (n : Nat) : CoordBilinearLaw :=
  ⟨n * n, n * n, n * n, fun a b => vecOfMat n (IntMat.comm (matOfVec n a) (matOfVec n b))⟩

/-- Composing two linear restriction witnesses along a chain `L ≥ M ≥ K`. -/
def linearContainsComp {L M K : CoordBilinearLaw} (r1 : LinearContains L M)
    (r2 : LinearContains M K) : LinearContains L K where
  encA i p := finSumZ M.dA (fun x => r1.encA i x * r2.encA x p)
  encB j q := finSumZ M.dB (fun y => r1.encB j y * r2.encB y q)
  decC k l := finSumZ M.dC (fun z => r2.decC k z * r1.decC z l)
  sound a b k := by
    let a' : Fin M.dA → Int := fun x => finSumZ K.dA (fun p => r2.encA x p * a p)
    let b' : Fin M.dB → Int := fun y => finSumZ K.dB (fun q => r2.encB y q * b q)
    have hA : ∀ i, finSumZ K.dA (fun p => finSumZ M.dA (fun x => r1.encA i x * r2.encA x p) * a p) =
        finSumZ M.dA (fun x => r1.encA i x * a' x) := by
      intro i
      calc
        finSumZ K.dA (fun p => finSumZ M.dA (fun x => r1.encA i x * r2.encA x p) * a p)
            = finSumZ K.dA (fun p => finSumZ M.dA (fun x => r1.encA i x * r2.encA x p * a p)) := by
              apply finSumZ_congr; intro p; rw [← finSumZ_mul_right]
        _ = finSumZ M.dA (fun x => finSumZ K.dA (fun p => r1.encA i x * r2.encA x p * a p)) :=
              finSumZ_swap K.dA M.dA _
        _ = finSumZ M.dA (fun x => r1.encA i x * a' x) := by
              apply finSumZ_congr; intro x
              dsimp only [a']
              rw [← finSumZ_mul_left]
              apply finSumZ_congr; intro p; grind
    have hB : ∀ j, finSumZ K.dB (fun q => finSumZ M.dB (fun y => r1.encB j y * r2.encB y q) * b q) =
        finSumZ M.dB (fun y => r1.encB j y * b' y) := by
      intro j
      calc
        finSumZ K.dB (fun q => finSumZ M.dB (fun y => r1.encB j y * r2.encB y q) * b q)
            = finSumZ K.dB (fun q => finSumZ M.dB (fun y => r1.encB j y * r2.encB y q * b q)) := by
              apply finSumZ_congr; intro q; rw [← finSumZ_mul_right]
        _ = finSumZ M.dB (fun y => finSumZ K.dB (fun q => r1.encB j y * r2.encB y q * b q)) :=
              finSumZ_swap K.dB M.dB _
        _ = finSumZ M.dB (fun y => r1.encB j y * b' y) := by
              apply finSumZ_congr; intro y
              dsimp only [b']
              rw [← finSumZ_mul_left]
              apply finSumZ_congr; intro q; grind
    have hEv : (fun i => finSumZ K.dA (fun p => finSumZ M.dA (fun x => r1.encA i x * r2.encA x p) * a p)) =
        (fun i => finSumZ M.dA (fun x => r1.encA i x * a' x)) := funext hA
    have hEvB : (fun j => finSumZ K.dB (fun q => finSumZ M.dB (fun y => r1.encB j y * r2.encB y q) * b q)) =
        (fun j => finSumZ M.dB (fun y => r1.encB j y * b' y)) := funext hB
    rw [hEv, hEvB]
    let out : Fin L.dC → Int :=
      L.eval (fun i => finSumZ M.dA (fun x => r1.encA i x * a' x))
             (fun j => finSumZ M.dB (fun y => r1.encB j y * b' y))
    calc
      finSumZ L.dC (fun l => finSumZ M.dC (fun z => r2.decC k z * r1.decC z l) * out l)
          = finSumZ L.dC (fun l => finSumZ M.dC (fun z => r2.decC k z * r1.decC z l * out l)) := by
            apply finSumZ_congr; intro l; rw [← finSumZ_mul_right]
      _ = finSumZ M.dC (fun z => finSumZ L.dC (fun l => r2.decC k z * r1.decC z l * out l)) :=
            finSumZ_swap L.dC M.dC _
      _ = finSumZ M.dC (fun z => r2.decC k z * finSumZ L.dC (fun l => r1.decC z l * out l)) := by
            apply finSumZ_congr; intro z
            rw [← finSumZ_mul_left]
            apply finSumZ_congr; intro l; grind
      _ = finSumZ M.dC (fun z => r2.decC k z * M.eval a' b' z) := by
            apply finSumZ_congr; intro z; rw [r1.sound a' b' z]
      _ = K.eval a b k := r2.sound a b k

/-- Every coordinate bilinear law linearly contains itself. -/
def linearContainsRefl (law : CoordBilinearLaw) : LinearContains law law where
  encA i p := if i = p then 1 else 0
  encB j q := if j = q then 1 else 0
  decC k l := if k = l then 1 else 0
  sound a b k := by
    have hA : (fun i => finSumZ law.dA (fun p => (if i = p then (1 : Int) else 0) * a p)) = a := by
      funext i
      rw [finSumZ_single i _ fun p hp => by simp [hp.symm]]
      simp
    have hB : (fun j => finSumZ law.dB (fun q => (if j = q then (1 : Int) else 0) * b q)) = b := by
      funext j
      rw [finSumZ_single j _ fun q hq => by simp [hq.symm]]
      simp
    rw [hA, hB]
    rw [finSumZ_single k _ fun l hl => by simp [hl.symm]]
    simp

/-- Predicate: a coordinate bilinear law linearly contains `m × m` matrix multiplication. -/
def LinearContainsMatMul (law : CoordBilinearLaw) (m : Nat) : Prop :=
  Nonempty (LinearContains law (coordMatMulLaw m))

/-- An exact cost model on coordinate bilinear laws with monotonicity under linear restriction. -/
structure LinearExactCostModel where
  Method : CoordBilinearLaw → Type
  cost : {law : CoordBilinearLaw} → Method law → Nat
  restrict : {law sub : CoordBilinearLaw} → LinearContains law sub → Method law → Method sub
  cost_restrict_le : ∀ {law sub : CoordBilinearLaw} (r : LinearContains law sub) (p : Method law),
    cost (restrict r p) ≤ cost p

/-- Transitivity of linear containment. -/
theorem linear_contains_trans {L M : CoordBilinearLaw} {m : Nat}
    (h1 : Nonempty (LinearContains L M)) (h2 : LinearContainsMatMul M m) :
    LinearContainsMatMul L m := by
  rcases h1 with ⟨r1⟩
  rcases h2 with ⟨r2⟩
  exact ⟨linearContainsComp r1 r2⟩

/-- Conditional lower-bound syllogism under linear containment. -/
theorem linear_syllogism_lower_bound (cm : LinearExactCostModel) (law : CoordBilinearLaw)
    (m : Nat) (L : Nat → Nat)
    (hContains : LinearContainsMatMul law m)
    (hLower : ∀ q : cm.Method (coordMatMulLaw m), L m ≤ cm.cost q) :
    ∀ p : cm.Method law, L m ≤ cm.cost p := by
  intro p
  rcases hContains with ⟨r⟩
  exact Nat.le_trans (hLower (cm.restrict r p)) (cm.cost_restrict_le r p)

/-- Concrete linear containment witness: the `(3m) × (3m)` commutator linearly contains `m × m` matrix multiplication. -/
theorem coordCommLaw_linearContains_matMul (m : Nat) :
    LinearContainsMatMul (coordCommLaw (3 * m)) m := by
  let encA : Fin ((3 * m) * (3 * m)) → Fin (m * m) → Int := fun i p =>
    let r := decodeRow i
    let c := decodeCol i
    if h : r.val < m ∧ m ≤ c.val ∧ c.val < 2 * m then
      if encodeIdx ⟨r.val, h.1⟩ ⟨c.val - m, by omega⟩ = p then 1 else 0
    else 0
  let encB : Fin ((3 * m) * (3 * m)) → Fin (m * m) → Int := fun j q =>
    let r := decodeRow j
    let c := decodeCol j
    if h : m ≤ r.val ∧ r.val < 2 * m ∧ 2 * m ≤ c.val then
      if encodeIdx ⟨r.val - m, by omega⟩ ⟨c.val - 2 * m, by omega⟩ = q then 1 else 0
    else 0
  let decC : Fin (m * m) → Fin ((3 * m) * (3 * m)) → Int := fun k l =>
    let kr := decodeRow k
    let kc := decodeCol k
    if encodeIdx ⟨kr.val, by omega⟩ ⟨2 * m + kc.val, by omega⟩ = l then 1 else 0
  refine ⟨⟨encA, encB, decC, fun a b k => ?_⟩⟩
  have hA : (fun i => finSumZ (m * m) (fun p => encA i p * a p)) =
      vecOfMat (3 * m) (block12 (matOfVec m a)) := by
    funext i
    dsimp only [encA, vecOfMat]
    split
    · next h =>
      let p₀ : Fin (m * m) := encodeIdx ⟨(decodeRow i).val, h.1⟩ ⟨(decodeCol i).val - m, by omega⟩
      rw [finSumZ_single p₀ _ fun p hp => by simp [p₀, hp.symm]]
      simp only [dite_true, p₀, ite_true, Int.one_mul, block12, h.1, h.2.1, h.2.2, and_self, matOfVec]
    · next h =>
      rw [finSumZ_eq_zero (m * m) _ fun p => by simp]
      simp only [block12]
      by_cases hr : (decodeRow i).val < m
      · have hc : ¬ (m ≤ (decodeCol i).val ∧ (decodeCol i).val < 2 * m) := fun hc => h ⟨hr, hc⟩
        simp [hr, hc]
      · simp [hr]
  have hB : (fun j => finSumZ (m * m) (fun q => encB j q * b q)) =
      vecOfMat (3 * m) (block23 (matOfVec m b)) := by
    funext j
    dsimp only [encB, vecOfMat]
    split
    · next h =>
      let q₀ : Fin (m * m) :=
        encodeIdx ⟨(decodeRow j).val - m, by omega⟩ ⟨(decodeCol j).val - 2 * m, by omega⟩
      rw [finSumZ_single q₀ _ fun q hq => by simp [q₀, hq.symm]]
      have hcol : (decodeCol j).val < 3 * m := (decodeCol j).isLt
      simp only [dite_true, q₀, ite_true, Int.one_mul, block23, h.1, h.2.1, h.2.2, hcol, and_self, matOfVec]
    · next h =>
      rw [finSumZ_eq_zero (m * m) _ fun q => by simp]
      simp only [block23]
      by_cases hr : m ≤ (decodeRow j).val ∧ (decodeRow j).val < 2 * m
      · have hc : ¬ (2 * m ≤ (decodeCol j).val ∧ (decodeCol j).val < 3 * m) := fun hc => h ⟨hr.1, hr.2, hc.1⟩
        rw [dite_eq_left hr, dite_eq_right hc]
      · rw [dite_eq_right hr]
  change finSumZ ((3 * m) * (3 * m))
    (fun l => decC k l * vecOfMat (3 * m)
      (IntMat.comm (matOfVec (3 * m) (fun i => finSumZ (m * m) (fun p => encA i p * a p)))
                   (matOfVec (3 * m) (fun j => finSumZ (m * m) (fun q => encB j q * b q)))) l) =
    vecOfMat m (IntMat.mul (matOfVec m a) (matOfVec m b)) k
  rw [hA, hB, matOfVec_vecOfMat, matOfVec_vecOfMat]
  let kr := decodeRow k
  let kc := decodeCol k
  let l₀ : Fin ((3 * m) * (3 * m)) :=
    encodeIdx ⟨kr.val, by omega⟩ ⟨2 * m + kc.val, by omega⟩
  rw [finSumZ_single l₀ _ fun l hl => by dsimp only [decC]; simp [kr, kc, l₀, hl.symm]]
  have hdec : decC k l₀ = 1 := by dsimp only [decC]; simp [kr, kc, l₀]
  rw [hdec, Int.one_mul]
  change vecOfMat (3 * m) (IntMat.comm (block12 (matOfVec m a)) (block23 (matOfVec m b))) l₀ = _
  simp only [vecOfMat, l₀, decodeRow_encodeIdx, decodeCol_encodeIdx]
  exact block_comm_12_23 (matOfVec m a) (matOfVec m b) kr kc

/-- Product of the denominators of a finite vector of rationals (always strictly positive). -/
private def ratDenProd : (k : Nat) → (Fin k → Rat) → Nat
  | 0, _ => 1
  | k + 1, f => (f 0).den * ratDenProd k (fun j => f j.succ)

private theorem ratDenProd_pos : ∀ (k : Nat) (f : Fin k → Rat), 0 < ratDenProd k f
  | 0, _ => Nat.zero_lt_one
  | k + 1, f => Nat.mul_pos (f 0).den_pos (ratDenProd_pos k (fun j => f j.succ))

private theorem dvd_ratDenProd : ∀ (k : Nat) (f : Fin k → Rat) (j : Fin k),
    (f j).den ∣ ratDenProd k f
  | 0, _, j => j.elim0
  | k + 1, f, j => by
    cases j using Fin.cases with
    | zero => exact Nat.dvd_mul_right _ _
    | succ j' => exact Nat.dvd_trans (dvd_ratDenProd k (fun x => f x.succ) j') (Nat.dvd_mul_left _ _)

private theorem rat_cast_clearDen (D : Nat) (q : Rat) (hdvd : q.den ∣ D) :
    ((q.num * ((D / q.den : Nat) : Int) : Int) : Rat) = (D : Rat) * q := by
  obtain ⟨t, ht⟩ := hdvd
  have hD : D / q.den = t := by
    rw [ht, Nat.mul_div_cancel_left t q.den_pos]
  rw [hD, ht]
  have hqd : (q.den : Rat) ≠ 0 := by
    exact_mod_cast q.den_nz
  have hmul : q * (q.den : Rat) = (q.num : Rat) := by
    have hqeq : q = (q.num : Rat) / ((q.den : Int) : Rat) := by
      calc q = mkRat q.num q.den := (Rat.mkRat_self q).symm
        _ = Rat.divInt q.num (q.den : Int) := (Rat.divInt_ofNat q.num q.den).symm
        _ = (q.num : Rat) / ((q.den : Int) : Rat) := Rat.divInt_eq_div q.num (q.den : Int)
    have hstep : q * (q.den : Rat) = ((q.num : Rat) / ((q.den : Int) : Rat)) * (q.den : Rat) :=
      congrArg (· * (q.den : Rat)) hqeq
    rw [hstep]
    have hden : ((q.den : Int) : Rat) = (q.den : Rat) := rfl
    rw [hden, Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hqd, Rat.mul_one]
  have hcast_nat : ((q.den * t : Nat) : Rat) = (q.den : Rat) * (t : Rat) := by
    simp [Rat.mul_def]
  calc
    ((q.num * (t : Int) : Int) : Rat) = (q.num : Rat) * ((t : Int) : Rat) := Rat.intCast_mul _ _
    _ = (q * (q.den : Rat)) * (t : Rat) := by rw [hmul]; rfl
    _ = ((q.den * t : Nat) : Rat) * q := by
        rw [hcast_nat]
        grind

private theorem finSumZ_prefix_zero : ∀ {N : Nat} (k : Nat) (hk : k ≤ N) (f : Fin N → Int),
    (∀ p : Fin N, k ≤ p.val → f p = 0) →
    finSumZ N f = finSumZ k (fun j => f ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)
  | N, 0, _, f, hzero => by
    rw [finSumZ]
    exact finSumZ_eq_zero N f fun p => hzero p (Nat.zero_le _)
  | 0, k + 1, hk, _, _ => by omega
  | N + 1, k + 1, hk, f, hzero => by
    rw [finSumZ, finSumZ]
    congr 1
    exact finSumZ_prefix_zero k (by omega) (fun j => f j.succ) fun p hp =>
      hzero p.succ (by simp; omega)

/-- **Dimension obstruction for linear containment**: if `law` linearly contains `coordMatMulLaw m`,
    then `law.dA` must be at least `m * m`. Linear encoders cannot pack an `m × m` matrix into fewer
    coordinates without creating a nontrivial kernel element. -/
theorem linearContains_matMul_le_dim {law : CoordBilinearLaw} {m : Nat}
    (r : LinearContains law (coordMatMulLaw m)) : m * m ≤ law.dA := by
  apply Classical.byContradiction
  intro hlt
  have hle : law.dA + 1 ≤ m * m := by omega
  let A_sys : Fin law.dA → Fin (law.dA + 1) → Rat :=
    fun i j => (r.encA i ⟨j.val, Nat.lt_of_lt_of_le j.isLt hle⟩ : Rat)
  obtain ⟨v, ⟨j0, hj0⟩, hv⟩ := homog_system_nontrivial law.dA A_sys
  let D : Nat := ratDenProd (law.dA + 1) v
  have hDpos : 0 < D := ratDenProd_pos (law.dA + 1) v
  let a : Fin (m * m) → Int := fun p =>
    if hp : p.val < law.dA + 1 then
      let j : Fin (law.dA + 1) := ⟨p.val, hp⟩
      (v j).num * ((D / (v j).den : Nat) : Int)
    else 0
  let p0 : Fin (m * m) := ⟨j0.val, Nat.lt_of_lt_of_le j0.isLt hle⟩
  have ha0 : a p0 ≠ 0 := by
    intro heq
    have hcast : ((a p0 : Int) : Rat) = 0 := by rw [heq]; rfl
    have hcl : ((a p0 : Int) : Rat) = (D : Rat) * v j0 := by
      dsimp only [a, p0]
      rw [dite_eq_left j0.isLt]
      exact rat_cast_clearDen D (v j0) (dvd_ratDenProd (law.dA + 1) v j0)
    rw [hcl] at hcast
    have hDne : (D : Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hDpos)
    have hmul0 := Rat.mul_eq_zero.mp hcast
    rcases hmul0 with hD0 | hv0
    · exact hDne hD0
    · exact hj0 hv0
  have henc0 : ∀ i : Fin law.dA, finSumZ (m * m) (fun p => r.encA i p * a p) = 0 := by
    intro i
    have hpref : finSumZ (m * m) (fun p => r.encA i p * a p) =
        finSumZ (law.dA + 1) (fun j => r.encA i ⟨j.val, Nat.lt_of_lt_of_le j.isLt hle⟩ *
          a ⟨j.val, Nat.lt_of_lt_of_le j.isLt hle⟩) :=
      finSumZ_prefix_zero (law.dA + 1) hle _ fun p hp => by
        have hnot : ¬ (p.val < law.dA + 1) := by omega
        dsimp only [a]
        rw [dite_eq_right hnot, Int.mul_zero]
    have hq : ((finSumZ (m * m) (fun p => r.encA i p * a p) : Int) : Rat) = 0 := by
      rw [hpref, finSumZ_cast_rat]
      have hsum : finSumQ (law.dA + 1) (fun j =>
          ((r.encA i ⟨j.val, Nat.lt_of_lt_of_le j.isLt hle⟩ *
            a ⟨j.val, Nat.lt_of_lt_of_le j.isLt hle⟩ : Int) : Rat)) =
          (D : Rat) * finSumQ (law.dA + 1) (fun j => A_sys i j * v j) := by
        rw [← finSumQ_mul_left]
        apply finSumQ_congr
        intro j
        have ha_j : ((a ⟨j.val, Nat.lt_of_lt_of_le j.isLt hle⟩ : Int) : Rat) = (D : Rat) * v j := by
          dsimp only [a]
          rw [dite_eq_left j.isLt]
          exact rat_cast_clearDen D (v j) (dvd_ratDenProd (law.dA + 1) v j)
        rw [Rat.intCast_mul, ha_j]
        dsimp only [A_sys]
        grind
      rw [hsum, hv i, Rat.mul_zero]
    exact Rat.intCast_inj.mp hq
  let idMat : IntMat m := fun i j => if i = j then 1 else 0
  let idVec : Fin (m * m) → Int := vecOfMat m idMat
  have heval_a : (coordMatMulLaw m).eval a idVec p0 = a p0 := by
    change vecOfMat m (IntMat.mul (matOfVec m a) (matOfVec m (vecOfMat m idMat))) p0 = a p0
    rw [matOfVec_vecOfMat]
    dsimp only [vecOfMat, IntMat.mul]
    rw [finSumZ_single (decodeCol p0) _ fun j hj => by
      dsimp only [idMat]; simp [hj]]
    dsimp only [idMat]
    simp only [ite_true, Int.mul_one]
    dsimp only [matOfVec]
    rw [encodeIdx_decode]
  have heval_zero : (coordMatMulLaw m).eval (fun _ => 0) idVec p0 = 0 := by
    change vecOfMat m (IntMat.mul (matOfVec m (fun _ => 0)) (matOfVec m (vecOfMat m idMat))) p0 = 0
    dsimp only [vecOfMat, IntMat.mul, matOfVec]
    exact finSumZ_eq_zero m _ fun j => Int.zero_mul _
  have hsame : (coordMatMulLaw m).eval a idVec p0 = (coordMatMulLaw m).eval (fun _ => 0) idVec p0 := by
    rw [← r.sound a idVec p0, ← r.sound (fun _ => 0) idVec p0]
    dsimp only [coordMatMulLaw]
    have harg : (fun i => finSumZ (m * m) (fun p => r.encA i p * a p)) =
        (fun i => finSumZ (m * m) (fun p => r.encA i p * (0 : Int))) := by
      funext i
      rw [henc0 i]
      exact (finSumZ_eq_zero (m * m) _ fun p => Int.mul_zero _).symm
    rw [harg]
  rw [heval_a, heval_zero] at hsame
  exact ha0 hsame

end WholeAndCuts

#print axioms WholeAndCuts.tripod_amhm_gap_identity
#print axioms WholeAndCuts.tripod_amhm_ge
#print axioms WholeAndCuts.tripod_amhm_eq_iff
#print axioms WholeAndCuts.tripod_price_three_eighths
#print axioms WholeAndCuts.tripod_three_eighths_wires
#print axioms WholeAndCuts.tripod_unit_price
#print axioms WholeAndCuts.tripod_unit_ratio
#print axioms WholeAndCuts.rectExcess_eq_zero_iff
#print axioms WholeAndCuts.rectExcess_cube
#print axioms WholeAndCuts.rectExcess_square_base
#print axioms WholeAndCuts.rectExcess_half_threshold
#print axioms WholeAndCuts.rectExcess_reciprocal_form
#print axioms WholeAndCuts.rectExponent_ge_extremal
#print axioms WholeAndCuts.rectExponent_eq_extremal_iff
#print axioms WholeAndCuts.T2_flattenings_full_rank_dec
#print axioms WholeAndCuts.D4_flattenings_full_rank_dec
#print axioms WholeAndCuts.right_inv_rows_independent
#print axioms WholeAndCuts.T2_and_D4_equal_cut_ranks
#print axioms WholeAndCuts.rank_le_one_minor_zero
#print axioms WholeAndCuts.D4_has_rank_one_slices
#print axioms WholeAndCuts.mulTensor_nonzero_slice_rank_ge_n
#print axioms WholeAndCuts.T2_no_rank_one_slice1
#print axioms WholeAndCuts.T2_no_rank_one_slice_any_mode
#print axioms WholeAndCuts.homog_system_nontrivial
#print axioms WholeAndCuts.D4_rank_le_four
#print axioms WholeAndCuts.T2_not_rank_le_four
#print axioms WholeAndCuts.T2_not_restriction_equiv_D4
#print axioms WholeAndCuts.block_mul_12_23
#print axioms WholeAndCuts.block_mul_23_12_zero
#print axioms WholeAndCuts.block_comm_12_23
#print axioms WholeAndCuts.block_comm_reversed
#print axioms WholeAndCuts.block_bilinCombo_isolates_both
#print axioms WholeAndCuts.block_comm_size1
#print axioms WholeAndCuts.block_comm_size2
#print axioms WholeAndCuts.contains_trans
#print axioms WholeAndCuts.syllogism_lower_bound
#print axioms WholeAndCuts.commLaw_contains_matMul
#print axioms WholeAndCuts.commLaw_lower_bound
#print axioms WholeAndCuts.rankDecomp_pullback_exact
#print axioms WholeAndCuts.decodeRow_encodeIdx
#print axioms WholeAndCuts.decodeCol_encodeIdx
#print axioms WholeAndCuts.encodeIdx_decode
#print axioms WholeAndCuts.matOfVec_vecOfMat
#print axioms WholeAndCuts.vecOfMat_matOfVec
#print axioms WholeAndCuts.linear_contains_trans
#print axioms WholeAndCuts.linear_syllogism_lower_bound
#print axioms WholeAndCuts.coordCommLaw_linearContains_matMul
#print axioms WholeAndCuts.linearContains_matMul_le_dim
