/-! Integer identities and matrix multiplication in a commutator, in core Lean. -/

namespace NineFourths

/-- The excess over the volume law is the sum of three weighted squared differences. -/
theorem penalty_identity (x y z : Int) :
    8*x*y*z*(x+y) + 2*((x+y)*z - x*y)^2 - 6*x*y*z*(x+y+z)
      = x^2*(y-z)^2 + y^2*(z-x)^2 + z^2*(x-y)^2 := by grind

/-- The numerator of the rectangular exponent is a symmetric square. -/
theorem square_form (x y z : Int) :
    4*x*y*z*(x+y) + ((x+y)*z - x*y)^2 = (x*y + y*z + z*x)^2 := by grind

/-- Clearing the denominator of the tripod price gives the product of the pair sums. -/
theorem tripod_price (a b c : Int) :
    (a+b+c)*(a*b+b*c+c*a) - a*b*c = (a+b)*(b+c)*(c+a) := by grind

/-- The arithmetic–harmonic mean gap is a sum of weighted squared differences. -/
theorem tripod_amhm (a b c : Int) :
    (a+b+c)*(a*b+b*c+c*a) - 9*a*b*c = a*(b-c)^2 + b*(c-a)^2 + c*(a-b)^2 := by grind

/-- The matrix tensor on the attaining arms has price twice the sum of the pair products. -/
theorem attain_numerator (a b c : Int) :
    let p := a+b
    let q := b+c
    let r := c+a
    let s := a*b+b*c+c*a
    let X := 2*a*b*q*r
    let Y := 2*b*c*p*r
    let Z := 2*c*a*p*q
    X*p + Y*q + Z*r = 2*s*(p*q*r) := by
  dsimp
  grind

/-- The attaining tripod ratio equals the rectangular exponent after clearing denominators. -/
theorem attain (a b c : Int) :
    let p := a+b
    let q := b+c
    let r := c+a
    let s := a*b+b*c+c*a
    let X := 2*a*b*q*r
    let Y := 2*b*c*p*r
    let Z := 2*c*a*p*q
    (X*Y + Y*Z + Z*X)^2 = 8*s^2*(X*Y*Z) := by
  dsimp
  grind

/-- The reciprocal of the first arm is the sum of its two incident reciprocal exponents minus the third. -/
theorem arms_a (a b c : Int) :
    let p := a+b
    let q := b+c
    let r := c+a
    let X := 2*a*b*q*r
    let Y := 2*b*c*p*r
    let Z := 2*c*a*p*q
    X*Y*Z = a*(p*q*r)*(Y*Z + X*Y - X*Z) := by
  dsimp
  grind

/-- The reciprocal formula for the second arm, with denominators cleared. -/
theorem arms_b (a b c : Int) :
    let p := a+b
    let q := b+c
    let r := c+a
    let X := 2*a*b*q*r
    let Y := 2*b*c*p*r
    let Z := 2*c*a*p*q
    X*Y*Z = b*(p*q*r)*(X*Z + Y*Z - X*Y) := by
  dsimp
  grind

/-- The reciprocal formula for the third arm, with denominators cleared. -/
theorem arms_c (a b c : Int) :
    let p := a+b
    let q := b+c
    let r := c+a
    let X := 2*a*b*q*r
    let Y := 2*b*c*p*r
    let Z := 2*c*a*p*q
    X*Y*Z = c*(p*q*r)*(X*Y + X*Z - Y*Z) := by
  dsimp
  grind

/-- Every integer square is nonnegative. -/
private theorem sq_nonneg (x : Int) : 0 ≤ x^2 :=
  Int.pow_nonneg_of_even (by decide)

/-- Nonnegative arms have a nonnegative arithmetic–harmonic mean gap. -/
theorem amhm_three (a b c : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    9*a*b*c ≤ (a+b+c)*(a*b+b*c+c*a) := by
  have h := tripod_amhm a b c
  have h₁ := Int.mul_nonneg ha (sq_nonneg (b-c))
  have h₂ := Int.mul_nonneg hb (sq_nonneg (c-a))
  have h₃ := Int.mul_nonneg hc (sq_nonneg (a-b))
  omega

/-- For the square format the tripod ratio is at most nine fourths. -/
theorem square_tripod_bound (a b c : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    8*(a+b+c)*(a*b+b*c+c*a) ≤ 9*((a+b)*(b+c)*(c+a)) := by
  have h := tripod_price a b c
  have h' := amhm_three a b c ha hb hc
  grind

/-- For positive arms the square-format bound is attained exactly at equal arms. -/
theorem square_tripod_eq (a b c : Int) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (8*(a+b+c)*(a*b+b*c+c*a) = 9*((a+b)*(b+c)*(c+a))) ↔ a = b ∧ b = c := by
  have h := tripod_price a b c
  have h' : (a+b+c)*(a*b+b*c+c*a) - 9*(a*b*c) =
      a*(b-c)^2 + b*(c-a)^2 + c*(a-b)^2 := by
    simpa only [← Int.mul_assoc] using tripod_amhm a b c
  have h₁ := Int.mul_nonneg (Int.le_of_lt ha) (sq_nonneg (b-c))
  have h₂ := Int.mul_nonneg (Int.le_of_lt hb) (sq_nonneg (c-a))
  have h₃ := Int.mul_nonneg (Int.le_of_lt hc) (sq_nonneg (a-b))
  constructor
  · intro he
    rw [← h, Int.mul_assoc] at he
    have e₁ : a*(b-c)^2 = 0 := by omega
    have e₃ : c*(a-b)^2 = 0 := by omega
    simp [Int.pow_succ, Int.mul_eq_zero, Int.ne_of_gt ha, Int.ne_of_gt hc] at e₁ e₃
    exact ⟨Int.eq_of_sub_eq_zero e₃, Int.eq_of_sub_eq_zero e₁⟩
  · rintro ⟨rfl, rfl⟩
    grind

/-- Each term of the rectangular penalty is nonnegative. -/
theorem penalty_nonneg (x y z : Int) :
    0 ≤ x^2*(y-z)^2 + y^2*(z-x)^2 + z^2*(x-y)^2 := by
  have h₁ := Int.mul_nonneg (sq_nonneg x) (sq_nonneg (y-z))
  have h₂ := Int.mul_nonneg (sq_nonneg y) (sq_nonneg (z-x))
  have h₃ := Int.mul_nonneg (sq_nonneg z) (sq_nonneg (x-y))
  omega

/-- For positive exponents the rectangular penalty vanishes exactly at the cube. -/
theorem penalty_eq_zero_iff (x y z : Int) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (x^2*(y-z)^2 + y^2*(z-x)^2 + z^2*(x-y)^2 = 0) ↔ x = y ∧ y = z := by
  have h₁ := Int.mul_nonneg (sq_nonneg x) (sq_nonneg (y-z))
  have h₂ := Int.mul_nonneg (sq_nonneg y) (sq_nonneg (z-x))
  have h₃ := Int.mul_nonneg (sq_nonneg z) (sq_nonneg (x-y))
  constructor
  · intro he
    have e₁ : x^2*(y-z)^2 = 0 := by omega
    have e₃ : z^2*(x-y)^2 = 0 := by omega
    simp [Int.pow_succ, Int.mul_eq_zero, Int.ne_of_gt hx, Int.ne_of_gt hz] at e₁ e₃
    exact ⟨Int.eq_of_sub_eq_zero e₃, Int.eq_of_sub_eq_zero e₁⟩
  · rintro ⟨rfl, rfl⟩
    grind

/-! ## Rectangular tripod optimum -/

/-- The active gap is a sum of squares weighted by the tripod arms. -/
theorem active_gap (a b c x y z : Int) :
    (x*y + y*z + z*x)^2 * (a+b)*(b+c)*(c+a)
      - 4*x*y*z * (a*b + b*c + c*a)
        * (x*(a+b) + y*(b+c) + z*(c+a))
    = c * (a*(x*y + y*z - z*x) - b*(y*z + z*x - x*y))^2
      + a * (b*(y*z + z*x - x*y) - c*(z*x + x*y - y*z))^2
      + b * (c*(z*x + x*y - y*z) - a*(x*y + y*z - z*x))^2 := by
  grind

/-- The flat gap splits into nonnegative terms when the flat threshold holds. -/
theorem flat_gap (a b c x y z : Int) :
    (x+y) * ((x+y)*(a+b)*(b+c)*(c+a)
      - (a*b + b*c + c*a) * (x*(a+b) + y*(b+c) + z*(c+a)))
    = a^2*c*y^2 + a*c^2*x^2 + b*(a*y-c*x)^2
      + (x*y-(x+y)*z)*(a+c)*(a*b + b*c + c*a) := by
  grind

/-- With denominators cleared, the active exponent bounds every nonnegative tripod. -/
theorem tripod_le_active (a b c x y z : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    4*x*y*z * (a*b + b*c + c*a) * (x*(a+b) + y*(b+c) + z*(c+a))
      ≤ (x*y + y*z + z*x)^2 * (a+b)*(b+c)*(c+a) := by
  have h := active_gap a b c x y z
  have h₁ := Int.mul_nonneg hc (sq_nonneg (a*(x*y + y*z - z*x) - b*(y*z + z*x - x*y)))
  have h₂ := Int.mul_nonneg ha (sq_nonneg (b*(y*z + z*x - x*y) - c*(z*x + x*y - y*z)))
  have h₃ := Int.mul_nonneg hb (sq_nonneg (c*(z*x + x*y - y*z) - a*(x*y + y*z - z*x)))
  omega

/-- Positive arms attain the active bound exactly when their three weighted values agree. -/
theorem tripod_eq_active_iff (a b c x y z : Int) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (4*x*y*z * (a*b + b*c + c*a) * (x*(a+b) + y*(b+c) + z*(c+a))
      = (x*y + y*z + z*x)^2 * (a+b)*(b+c)*(c+a)) ↔
    a*(x*y + y*z - z*x) = b*(y*z + z*x - x*y) ∧
    b*(y*z + z*x - x*y) = c*(z*x + x*y - y*z) := by
  have h := active_gap a b c x y z
  generalize hA : a*(x*y + y*z - z*x) = A at h ⊢
  generalize hB : b*(y*z + z*x - x*y) = B at h ⊢
  generalize hC : c*(z*x + x*y - y*z) = C at h ⊢
  have h₁ := Int.mul_nonneg (Int.le_of_lt hc) (sq_nonneg (A-B))
  have h₂ := Int.mul_nonneg (Int.le_of_lt ha) (sq_nonneg (B-C))
  have h₃ := Int.mul_nonneg (Int.le_of_lt hb) (sq_nonneg (C-A))
  constructor
  · intro he
    have e₁ : c*(A-B)^2 = 0 := by omega
    have e₂ : a*(B-C)^2 = 0 := by omega
    simp [Int.pow_succ, Int.mul_eq_zero, Int.ne_of_gt hc, Int.ne_of_gt ha] at e₁ e₂
    exact ⟨Int.eq_of_sub_eq_zero e₁, Int.eq_of_sub_eq_zero e₂⟩
  · rintro ⟨rfl, rfl⟩
    simp at h
    omega

/-- The reciprocal-slack ray attains the active bound as a polynomial identity. -/
theorem tripod_attained (x y z : Int) :
    let U := x*y + y*z - z*x
    let V := y*z + z*x - x*y
    let W := z*x + x*y - y*z
    let a := V*W
    let b := W*U
    let c := U*V
    4*x*y*z * (a*b + b*c + c*a) * (x*(a+b) + y*(b+c) + z*(c+a))
      = (x*y + y*z + z*x)^2 * (a+b)*(b+c)*(c+a) := by
  intro U V W a b c
  have e₁ : a*U = b*V := by dsimp only [a, b]; grind
  have e₂ : b*V = c*W := by dsimp only [b, c]; grind
  have h := active_gap a b c x y z
  change _ = c*(a*U-b*V)^2 + a*(b*V-c*W)^2 + b*(c*W-a*U)^2 at h
  rw [e₁, e₂] at h
  simp at h
  omega

/-- Positive tripods stay strictly below the flat exponent, even at its threshold. -/
theorem tripod_lt_flat (a b c x y z : Int) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (hz : (x+y)*z ≤ x*y) :
    (a*b + b*c + c*a) * (x*(a+b) + y*(b+c) + z*(c+a))
      < (x+y)*(a+b)*(b+c)*(c+a) := by
  have h := flat_gap a b c x y z
  have ha' := Int.le_of_lt ha
  have hb' := Int.le_of_lt hb
  have hc' := Int.le_of_lt hc
  have h₁ : 0 < a^2*c*y^2 :=
    Int.mul_pos (Int.mul_pos (Int.pow_pos ha) hc) (Int.pow_pos hy)
  have h₂ := Int.mul_nonneg (Int.mul_nonneg ha' (sq_nonneg c)) (sq_nonneg x)
  have h₃ := Int.mul_nonneg hb' (sq_nonneg (a*y-c*x))
  have hQ := Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg ha' hb') (Int.mul_nonneg hb' hc'))
    (Int.mul_nonneg hc' ha')
  have h₄ := Int.mul_nonneg (Int.mul_nonneg (Int.sub_nonneg.mpr hz) (Int.add_nonneg ha' hc')) hQ
  have hpos : 0 < (x+y) * ((x+y)*(a+b)*(b+c)*(c+a)
      - (a*b + b*c + c*a) * (x*(a+b) + y*(b+c) + z*(c+a))) := by omega
  apply Int.lt_of_not_ge
  intro hge
  exact (Int.not_le_of_gt hpos) (Int.mul_nonpos_of_nonneg_of_nonpos
    (Int.le_of_lt (Int.add_pos hx hy)) (by omega))

/-- The three slack sums multiply to the normalising factor for the arms. -/
theorem tripod_slack_product (x y z : Int) :
    let U := x*y + y*z - z*x
    let V := y*z + z*x - x*y
    let W := z*x + x*y - y*z
    (U+V)*(V+W)*(W+U) = 8*x^2*y^2*z^2 := by
  dsimp
  grind

/-- Dividing these wire numerators by eight times the squared exponent product gives the optimal
rates S*W/(4*K*x), S*U/(4*K*y), S*V/(4*K*z). At the cube all three rates are 3/4. -/
theorem tripod_optimal_wires (x y z : Int) :
    let S := x*y + y*z + z*x
    let U := x*y + y*z - z*x
    let V := y*z + z*x - x*y
    let W := z*x + x*y - y*z
    let A := S*V*W
    let B := S*W*U
    let C := S*U*V
    A+B = 2*y*z*S*W ∧ B+C = 2*z*x*S*U ∧ C+A = 2*x*y*S*V := by
  dsimp
  grind

/-- The optimal arms have price one after division by the normalising factor. -/
theorem tripod_optimal_price (x y z : Int) :
    let S := x*y + y*z + z*x
    let U := x*y + y*z - z*x
    let V := y*z + z*x - x*y
    let W := z*x + x*y - y*z
    let A := S*V*W
    let B := S*W*U
    let C := S*U*V
    let M := 8*(x*y*z)^2
    (A+B)*(B+C)*(C+A) = M*(A*B + B*C + C*A) := by
  intro S U V W A B C M
  have factor (s u v w : Int) (hs : u+v+w = s) :
      (s*v*w+s*w*u)*(s*w*u+s*u*v)*(s*u*v+s*v*w)
        = (u+v)*(v+w)*(w+u)*((s*v*w)*(s*w*u)+(s*w*u)*(s*u*v)+(s*u*v)*(s*v*w)) := by
    calc
      _ = (u+v)*(v+w)*(w+u)*(s^2*u*v*w*s) := by grind
      _ = (u+v)*(v+w)*(w+u)*(s^2*u*v*w*(u+v+w)) := by rw [hs]
      _ = _ := by grind
  have hS : U+V+W = S := by dsimp only [U, V, W, S]; omega
  have hm := tripod_slack_product x y z
  change (U+V)*(V+W)*(W+U) = _ at hm
  have hM : 8*x^2*y^2*z^2 = M := by dsimp only [M]; grind
  calc
    (A+B)*(B+C)*(C+A) = (U+V)*(V+W)*(W+U)*(A*B + B*C + C*A) := factor S U V W hS
    _ = M*(A*B + B*C + C*A) := by rw [hm, hM]

/-- At the flat threshold the middle arm takes the entire normalised price,
so the optimal wire rates tend to 1, 1, 0. -/
theorem tripod_threshold_arms (x y z : Int) :
    let S := x*y + y*z + z*x
    let U := x*y + y*z - z*x
    let V := y*z + z*x - x*y
    let W := z*x + x*y - y*z
    let A := S*V*W
    let B := S*W*U
    let C := S*U*V
    let M := 8*(x*y*z)^2
    V = 0 → A = 0 ∧ C = 0 ∧ B = M := by
  intro S U V W A B C M h
  have hu : U = 2*(y*z) := by dsimp only [U, V] at *; omega
  have hw : W = 2*(z*x) := by dsimp only [W, V] at *; omega
  have hs : S = 2*(x*y) := by dsimp only [S, V] at *; omega
  dsimp only [A, B, C, M]
  rw [h, hu, hw, hs]
  grind

/-- The flat-regime slack and the squared exponent difference determine the sign of the flat gap factor. -/
theorem flat_sign (x y z : Int) :
    (x+y)*((x+y) - 4*z) = (x-y)^2 + 4*(x*y - (x+y)*z) := by
  grind

/-! ## Products in commutators -/

structure BlockTwo (R : Type u) where
  a11 : R
  a12 : R
  a21 : R
  a22 : R

namespace BlockTwo

variable {R : Type u} [Lean.Grind.Ring R]

def mul (P B : BlockTwo R) : BlockTwo R :=
  ⟨P.a11 * B.a11 + P.a12 * B.a21, P.a11 * B.a12 + P.a12 * B.a22,
   P.a21 * B.a11 + P.a22 * B.a21, P.a21 * B.a12 + P.a22 * B.a22⟩

def sub (P B : BlockTwo R) : BlockTwo R :=
  ⟨P.a11 - B.a11, P.a12 - B.a12, P.a21 - B.a21, P.a22 - B.a22⟩

def comm (P B : BlockTwo R) : BlockTwo R := (P.mul B).sub (B.mul P)

end BlockTwo

structure BlockThree (R : Type u) where
  a11 : R
  a12 : R
  a13 : R
  a21 : R
  a22 : R
  a23 : R
  a31 : R
  a32 : R
  a33 : R

namespace BlockThree

variable {R : Type u} [Lean.Grind.Ring R]

def mul (P B : BlockThree R) : BlockThree R :=
  ⟨P.a11 * B.a11 + P.a12 * B.a21 + P.a13 * B.a31,
   P.a11 * B.a12 + P.a12 * B.a22 + P.a13 * B.a32,
   P.a11 * B.a13 + P.a12 * B.a23 + P.a13 * B.a33,
   P.a21 * B.a11 + P.a22 * B.a21 + P.a23 * B.a31,
   P.a21 * B.a12 + P.a22 * B.a22 + P.a23 * B.a32,
   P.a21 * B.a13 + P.a22 * B.a23 + P.a23 * B.a33,
   P.a31 * B.a11 + P.a32 * B.a21 + P.a33 * B.a31,
   P.a31 * B.a12 + P.a32 * B.a22 + P.a33 * B.a32,
   P.a31 * B.a13 + P.a32 * B.a23 + P.a33 * B.a33⟩

def sub (P B : BlockThree R) : BlockThree R :=
  ⟨P.a11 - B.a11, P.a12 - B.a12, P.a13 - B.a13,
   P.a21 - B.a21, P.a22 - B.a22, P.a23 - B.a23,
   P.a31 - B.a31, P.a32 - B.a32, P.a33 - B.a33⟩

def comm (P B : BlockThree R) : BlockThree R := (P.mul B).sub (B.mul P)

end BlockThree

/-- The one-way two-block swirl state isolates the product in its top-left block. -/
theorem swirl_block_two {R : Type u} [Lean.Grind.Ring R] (A A' C : R) :
    (BlockTwo.comm ⟨0, A, A', 0⟩ ⟨0, 0, C, 0⟩).a11 = A*C := by
  dsimp [BlockTwo.comm, BlockTwo.mul, BlockTwo.sub]
  grind

/-- A reverse swirl block adds a second product to the top-left block. -/
theorem swirl_block_two_mixes {R : Type u} [Lean.Grind.Ring R] (A A' C C' : R) :
    (BlockTwo.comm ⟨0, A, A', 0⟩ ⟨0, C', C, 0⟩).a11 = A*C - C'*A' := by
  dsimp [BlockTwo.comm, BlockTwo.mul, BlockTwo.sub]
  grind

/-- Three blocks isolate the product in position (1,3), even with skew partners. -/
theorem swirl_block_three {R : Type u} [Lean.Grind.Ring R] (A A' C C' : R) :
    (BlockThree.comm ⟨0, A, 0, A', 0, 0, 0, 0, 0⟩
      ⟨0, 0, 0, 0, 0, C, 0, C', 0⟩).a13 = A*C := by
  dsimp [BlockThree.comm, BlockThree.mul, BlockThree.sub]
  grind

def finSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n+1, f => f 0 + finSum n (fun j => f j.succ)

/-- If every summand vanishes, their finite sum vanishes. -/
theorem finSum_eq_zero (n : Nat) (f : Fin n → Int) (h : ∀ j, f j = 0) :
    finSum n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finSum, ih (fun j => f j.succ) (fun j => h j.succ), h 0, Int.add_zero]

abbrev Matrix (n : Nat) := Fin n → Fin n → Int

namespace Matrix

def mul {n : Nat} (P B : Matrix n) : Matrix n :=
  fun i k => finSum n (fun j => P i j * B j k)

def comm {n : Nat} (P B : Matrix n) : Matrix n :=
  fun i k => P.mul B i k - B.mul P i k

end Matrix

/-- Between disjoint outer blocks, the reverse product vanishes entry by entry. -/
theorem swirl_entrywise {n : Nat} (I J K : Fin n → Prop) (P B : Matrix n)
    (hIJ : ∀ t, I t → ¬ J t) (hIK : ∀ t, I t → ¬ K t) (hJK : ∀ t, J t → ¬ K t)
    (hP : ∀ i j, P i j ≠ 0 → (I i ∧ J j) ∨ (J i ∧ I j))
    (hB : ∀ i j, B i j ≠ 0 → (J i ∧ K j) ∨ (K i ∧ J j))
    (i k : Fin n) (hi : I i) (hk : K k) :
    P.comm B i k = finSum n (fun j => P i j * B j k) := by
  have hzero : B.mul P i k = 0 := by
    apply finSum_eq_zero
    intro j
    by_cases hj : J j
    · have hb : B i j = 0 := by
        apply Classical.byContradiction
        intro hn
        rcases hB i j hn with ⟨hji, _⟩ | ⟨hki, _⟩
        · exact hIJ i hi hji
        · exact hIK i hi hki
      simp [hb]
    · have hp : P j k = 0 := by
        apply Classical.byContradiction
        intro hn
        rcases hP j k hn with ⟨_, hjk⟩ | ⟨hjj, _⟩
        · exact hJK k hjk hk
        · exact hj hjj
      simp [hp]
  simp only [Matrix.comm, hzero, Int.sub_zero]
  rfl

/-! ## The lifting step (note, proposition "Side about N/2")

`LA`, `LC`, `LS` stand for the Laplacians of `A`, `C`, `S`. They are arbitrary matrices here:
the step uses nothing about the operator. It uses only that the rows of `A` on `I` and its
columns on `J` vanish, that `C` lives on `J × J`, and that `I` and `J` are disjoint. -/

theorem finSum_congr (n : Nat) (f g : Fin n → Int) (h : ∀ j, f j = g j) :
    finSum n f = finSum n g := by
  have hfg : f = g := funext h
  rw [hfg]

/-- On `I × J`, three of the four terms of `A·LC − LC·A − LA·C + C·LA` vanish. -/
theorem lift_block {n : Nat} (I J : Fin n → Prop) (A C LA LC : Matrix n)
    (hIJ : ∀ t, I t → ¬ J t)
    (hArow : ∀ i k, I i → A i k = 0)
    (hAcol : ∀ k j, J j → A k j = 0)
    (hC : ∀ k l, C k l ≠ 0 → J k ∧ J l)
    (i j : Fin n) (hi : I i) (hj : J j) :
    A.mul LC i j - LC.mul A i j - LA.mul C i j + C.mul LA i j = - LA.mul C i j := by
  have h1 : A.mul LC i j = 0 := by
    apply finSum_eq_zero
    intro k
    simp [hArow i k hi]
  have h2 : LC.mul A i j = 0 := by
    apply finSum_eq_zero
    intro k
    simp [hAcol k j hj]
  have h4 : C.mul LA i j = 0 := by
    apply finSum_eq_zero
    intro k
    have hc : C i k = 0 := by
      apply Classical.byContradiction
      intro hn
      exact hIJ i hi (hC i k hn).1
    simp [hc]
  rw [h1, h2, h4]
  omega

/-- If moreover the `(I, J)` block of `LA` is `X`, the surviving term is the product `X·C`:
the polar form returns minus the matrix product. -/
theorem lift_product {n : Nat} (I J : Fin n → Prop) (A C LA LC X : Matrix n)
    (hIJ : ∀ t, I t → ¬ J t)
    (hArow : ∀ i k, I i → A i k = 0)
    (hAcol : ∀ k j, J j → A k j = 0)
    (hC : ∀ k l, C k l ≠ 0 → J k ∧ J l)
    (hX : ∀ i k, I i → J k → LA i k = X i k)
    (i j : Fin n) (hi : I i) (hj : J j) :
    A.mul LC i j - LC.mul A i j - LA.mul C i j + C.mul LA i j = - X.mul C i j := by
  have hmul : LA.mul C i j = X.mul C i j := by
    apply finSum_congr
    intro k
    by_cases hk : J k
    · rw [hX i k hi hk]
    · have hc : C k j = 0 := by
        apply Classical.byContradiction
        intro hn
        exact hk (hC k j hn).1
      simp [hc]
  rw [lift_block I J A C LA LC hIJ hArow hAcol hC i j hi hj, hmul]

/-- One evaluation. If the rows of `S` on `I` vanish, its columns on `J` are those of `C`, and
the `(I, J)` block of `LS` is `X`, then the `(I, J)` block of the commutator `[S, LS]` is minus
the product `X·C`. No polar form is needed. -/
theorem lift_one_evaluation {n : Nat} (I J : Fin n → Prop) (S C LS X : Matrix n)
    (hSrow : ∀ i k, I i → S i k = 0)
    (hScol : ∀ k j, J j → S k j = C k j)
    (hC : ∀ k l, C k l ≠ 0 → J k ∧ J l)
    (hX : ∀ i k, I i → J k → LS i k = X i k)
    (i j : Fin n) (hi : I i) (hj : J j) :
    S.comm LS i j = - X.mul C i j := by
  have h1 : S.mul LS i j = 0 := by
    apply finSum_eq_zero
    intro k
    simp [hSrow i k hi]
  have h2 : LS.mul S i j = X.mul C i j := by
    apply finSum_congr
    intro k
    rw [hScol k j hj]
    by_cases hk : J k
    · rw [hX i k hi hk]
    · have hc : C k j = 0 := by
        apply Classical.byContradiction
        intro hn
        exact hk (hC k j hn).1
      simp [hc]
  simp only [Matrix.comm, h1, h2]
  omega

/-! ## Collisions -/

/-- Sum the squares of the cell occupancies. -/
def sumSq : List Int → Int
  | [] => 0
  | m :: ms => m^2 + sumSq ms

/-- The squared deviations from a common occupancy expand into its first and second moments. -/
theorem sum_sq_shift (l : List Int) (s : Int) :
    sumSq (l.map (fun m => m - s)) = sumSq l - 2*s*l.sum + (l.length : Int)*s^2 := by
  induction l with
  | nil => simp [sumSq]
  | cons m ms ih =>
    simp only [List.map_cons, sumSq, List.sum_cons, List.length_cons, Int.natCast_succ, ih]
    grind

/-- A sum of squares is nonnegative. -/
private theorem sumSq_nonneg (l : List Int) : 0 ≤ sumSq l := by
  induction l with
  | nil => decide
  | cons m ms ih => exact Int.add_nonneg (sq_nonneg m) ih

/-- A sum of squares vanishes exactly when every entry is zero. -/
private theorem sumSq_eq_zero_iff (l : List Int) :
    sumSq l = 0 ↔ ∀ m, m ∈ l → m = 0 := by
  induction l with
  | nil => simp [sumSq]
  | cons m ms ih =>
    rw [sumSq, List.forall_mem_cons, ← ih]
    have hm := sq_nonneg m
    have hms := sumSq_nonneg ms
    constructor
    · intro h
      have hm0 : m^2 = 0 := by omega
      simp [Int.pow_succ, Int.mul_eq_zero] at hm0
      exact ⟨hm0, by omega⟩
    · rintro ⟨rfl, hms0⟩
      simp [hms0]

/-- With the total number of histories fixed, net collisions are nonnegative. -/
theorem sum_sq_ge (l : List Int) (s : Int) (h : l.sum = (l.length : Int)*s) :
    (l.length : Int)*s^2 ≤ sumSq l := by
  have shift := sum_sq_shift l s
  rw [h] at shift
  have hnonneg := sumSq_nonneg (l.map (fun m => m - s))
  have cancel (k : Int) : 2*s*(k*s) = 2*(k*s^2) := by grind
  rw [cancel] at shift
  omega

/-- Net collisions vanish exactly when each cell retains its original occupancy. -/
theorem sum_sq_eq_iff (l : List Int) (s : Int) (h : l.sum = (l.length : Int)*s) :
    sumSq l = (l.length : Int)*s^2 ↔ ∀ m, m ∈ l → m = s := by
  have shift := sum_sq_shift l s
  rw [h] at shift
  have cancel (k : Int) : 2*s*(k*s) = 2*(k*s^2) := by grind
  rw [cancel] at shift
  have hzero : sumSq l = (l.length : Int)*s^2 ↔ sumSq (l.map (fun m => m - s)) = 0 := by
    omega
  rw [hzero, sumSq_eq_zero_iff]
  simp only [List.forall_mem_map, Int.sub_eq_zero]

-- Closure of a description, defined locally so this file stands alone.
def Closes {X : Type u} {C : Type v} {F : Type w} (d : X → C) (fut : X → F) : Prop :=
  ∀ x y, d x = d y → fut x = fut y

def Collides {X : Type u} {C : Type v} (d : X → C) (x y : X) : Prop :=
  x ≠ y ∧ d x = d y

/-- Closure holds exactly when every collision preserves the future. -/
theorem closes_iff_collisions {X : Type u} {C : Type v} {F : Type w}
    (d : X → C) (fut : X → F) : Closes d fut ↔ ∀ x y, Collides d x y → fut x = fut y := by
  constructor
  · exact fun h x y hxy => h x y hxy.2
  · intro h x y hd
    by_cases he : x = y
    · exact congrArg fut he
    · exact h x y ⟨he, hd⟩

/-- A description preserves the complete history exactly when it is injective. -/
theorem collisionFree_iff_closes_id {X : Type u} {C : Type v} (d : X → C) :
    (∀ x y, d x = d y → x = y) ↔ Closes d id := Iff.rfl

/-- Mapping more histories to fewer states forces a collision. -/
theorem pigeonhole_collides {n : Nat} (d : Fin (n+1) → Fin n) :
    ∃ x y, Collides d x y := by
  classical
  apply Classical.byContradiction
  intro h
  have hinj : ∀ x y, d x = d y → x = y := by
    intro x y he
    apply Classical.byContradiction
    intro hn
    exact h ⟨x, y, hn, he⟩
  -- Bound the length of the duplicate-free image list.
  have hnd : ((List.finRange (n+1)).map d).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact (List.nodup_finRange (n+1)).imp (fun hxy he => hxy (hinj _ _ he))
  have hsub : (List.finRange (n+1)).map d ⊆ List.finRange n := fun a _ => List.mem_finRange a
  have hle := hnd.length_le_of_subset hsub
  simp at hle
  omega

/-- The legal support of the matrix multiplication tensor. -/
def Legal {I J K : Type} (a : I × J) (b : J × K) (c : K × I) : Prop :=
  a.2 = b.1 ∧ b.2 = c.1 ∧ c.2 = a.1

/-- A box contained in the legal support has at most one point. -/
theorem legal_box_singleton {I J K : Type}
    (A : I × J → Prop) (B : J × K → Prop) (C : K × I → Prop)
    (h : ∀ a b c, A a → B b → C c → Legal a b c) :
    ∀ a a' b b' c c', A a → A a' → B b → B b' → C c → C c' →
      a = a' ∧ b = b' ∧ c = c' := by
  intro a a' b b' c c' ha ha' hb hb' hc hc'
  have base := h a b c ha hb hc
  have swapA := h a' b c ha' hb hc
  have swapB := h a b' c ha hb' hc
  have swapC := h a b c' ha hb hc'
  exact ⟨Prod.ext (base.2.2.symm.trans swapA.2.2) (base.1.trans swapA.1.symm),
    Prod.ext (base.1.symm.trans swapB.1) (base.2.1.trans swapB.2.1.symm),
    Prod.ext (base.2.1.symm.trans swapC.2.1) (base.2.2.trans swapC.2.2.symm)⟩

/-- A collision of address sums would give a zero-sum triad. -/
theorem routing_injective (α β γ : Nat → Int)
    (h : ∀ i i' j j' k k',
      (α i - β j') + (β j - γ k') + (γ k - α i') = 0 →
        i = i' ∧ j = j' ∧ k = k') :
    ∀ i i' j j' k k', α i + β j + γ k = α i' + β j' + γ k' →
      i = i' ∧ j = j' ∧ k = k' := by
  intro i i' j j' k k' heq
  apply h i i' j j' k k'
  omega

/-- The legal triangles force all three families of addresses to be differences. -/
theorem routing_difference_form (p q r : Nat → Nat → Int) (k0 : Nat)
    (h : ∀ i j k, p i j + q j k + r k i = 0) :
    let α := fun i => -r k0 i
    let β := fun j => q j k0
    ∃ γ : Nat → Int, ∀ i j k,
      p i j = α i - β j ∧ q j k = β j - γ k ∧ r k i = γ k - α i := by
  dsimp
  refine ⟨fun k => q 0 k0 - q 0 k, ?_⟩
  intro i j k
  dsimp only
  have anchor := h i j k0
  have column := h i 0 k0
  have triangle := h i 0 k
  have target := h i j k
  exact ⟨by omega, by omega, by omega⟩

/-- Adding the skew and symmetric parts recovers twice the original entry. -/
theorem phase_decode (m mt : Int) : (m - mt) + (m + mt) = 2 * m := by
  omega

/-- With P₂₁ = -a', the reverse product contributes +b₁₂ * a' to the commutator. -/
theorem phase_comm_block (a a' b12 b21 : Int) :
    (BlockTwo.comm ⟨0, a, -a', 0⟩ ⟨0, b12, b21, 0⟩).a11 =
      a * b21 + b12 * a' := by
  dsimp [BlockTwo.comm, BlockTwo.mul, BlockTwo.sub]
  grind

/-! ## The commutator identity (note, Proposition 16) -/

/-- Index `0` in `Fin m` for `0 < m`. -/
def z0 {m : Nat} (hm : 0 < m) : Fin m := ⟨0, hm⟩

/-- The symmetric integer matrix `y eᵀ + e yᵀ - (eᵀ y) e eᵀ` with `e` the first basis vector. -/
def Bmat {m : Nat} (hm : 0 < m) (y : Fin m → Int) : Matrix m :=
  fun i j =>
    (if j = z0 hm then y i else 0) +
    (if i = z0 hm then y j else 0) -
    (if i = z0 hm ∧ j = z0 hm then y (z0 hm) else 0)

/-- Integer dot product of two vectors indexed by `Fin m`. -/
def dot {m : Nat} (y z : Fin m → Int) : Int :=
  finSum m (fun k => y k * z k)

/-- A finite sum of a function supported only at index `0` equals its value at `0`. -/
theorem finSum_single_zero {m : Nat} (hm : 0 < m) (f : Fin m → Int)
    (h : ∀ k : Fin m, k ≠ z0 hm → f k = 0) :
    finSum m f = f (z0 hm) := by
  cases m with
  | zero => omega
  | succ n =>
    rw [finSum]
    have htail : finSum n (fun j => f j.succ) = 0 := by
      apply finSum_eq_zero
      intro j
      exact h j.succ (fun he => Nat.succ_ne_zero j.val (congrArg Fin.val he))
    rw [htail, Int.add_zero]
    have h0 : (0 : Fin (n + 1)) = z0 hm := Fin.ext (by simp [z0])
    rw [h0]

/-- The dot product is symmetric. -/
theorem dot_comm {m : Nat} (y z : Fin m → Int) : dot y z = dot z y := by
  apply finSum_congr
  intro k
  exact Int.mul_comm (y k) (z k)

/-- B2: explicit entrywise product of two `Bmat` matrices. -/
theorem Bmat_mul {m : Nat} (hm : 0 < m) (y z : Fin m → Int) (i j : Fin m) :
    (Bmat hm y).mul (Bmat hm z) i j =
      y i * z j + (if i = z0 hm ∧ j = z0 hm then dot y z - y (z0 hm) * z (z0 hm) else 0) := by
  have hrow0 : ∀ (v : Fin m → Int) (k : Fin m), Bmat hm v (z0 hm) k = v k := by
    intro v k
    unfold Bmat
    by_cases hk : k = z0 hm <;> simp [hk] <;> omega
  have hcol0 : ∀ (v : Fin m → Int) (k : Fin m), Bmat hm v k (z0 hm) = v k := by
    intro v k
    unfold Bmat
    by_cases hk : k = z0 hm <;> simp [hk] <;> omega
  by_cases hij : i = z0 hm ∧ j = z0 hm
  · rw [ite_eq_left hij]
    rcases hij with ⟨rfl, rfl⟩
    have hsum : (Bmat hm y).mul (Bmat hm z) (z0 hm) (z0 hm) = dot y z := by
      unfold Matrix.mul dot
      apply finSum_congr
      intro k
      rw [hrow0 y k, hcol0 z k]
    rw [hsum]
    omega
  · rw [ite_eq_right hij, Int.add_zero]
    unfold Matrix.mul
    rw [finSum_single_zero hm]
    · rw [hcol0 y i, hrow0 z j]
    · intro k hk
      by_cases hi : i = z0 hm
      · have hj : j ≠ z0 hm := fun hj => hij ⟨hi, hj⟩
        have hz : Bmat hm z k j = 0 := by
          unfold Bmat
          simp [hk, hj]
        simp [hz]
      · have hy : Bmat hm y i k = 0 := by
          unfold Bmat
          simp [hi, hk]
        simp [hy]

/-- B1: the commutator of `Bmat y` and `Bmat z` is the skew matrix `y zᵀ - z yᵀ`. -/
theorem Bmat_comm {m : Nat} (hm : 0 < m) (y z : Fin m → Int) (i j : Fin m) :
    (Bmat hm y).comm (Bmat hm z) i j = y i * z j - z i * y j := by
  unfold Matrix.comm
  rw [Bmat_mul hm y z i j, Bmat_mul hm z y i j, dot_comm z y]
  by_cases hij : i = z0 hm ∧ j = z0 hm
  · rw [ite_eq_left hij, ite_eq_left hij, Int.mul_comm (z (z0 hm)) (y (z0 hm))]
    omega
  · rw [ite_eq_right hij, ite_eq_right hij, Int.add_zero, Int.add_zero]

/-! ## Quadratic expansion and the 3 × 3 sphere polar product -/

/-- Entrywise sum of two `n × n` integer matrices. -/
def Matrix.add {n : Nat} (A B : Matrix n) : Matrix n :=
  fun i j => A i j + B i j

/-- Entrywise scalar multiple of an `n × n` integer matrix. -/
def Matrix.smul {n : Nat} (c : Int) (A : Matrix n) : Matrix n :=
  fun i j => c * A i j

/-- Finite sums distribute over pointwise addition. -/
theorem finSum_add (n : Nat) (f g : Fin n → Int) :
    finSum n (fun j => f j + g j) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finSum, finSum, finSum, ih (fun j => f j.succ) (fun j => g j.succ)]
    omega

/-- For an additive matrix operator `L`, the quadratic map `W ↦ [L W, W]` expands as its values at `W` and `V` plus the polar cross term `[L W, V] + [L V, W]`. -/
theorem quad_expand {n : Nat} (L : Matrix n → Matrix n)
    (hL : ∀ (A B : Matrix n) (i j : Fin n), L (A.add B) i j = L A i j + L B i j)
    (W V : Matrix n) (i j : Fin n) :
    (L (W.add V)).comm (W.add V) i j =
      (L W).comm W i j + ((L W).comm V i j + (L V).comm W i j) + (L V).comm V i j := by
  have h1 : (L (W.add V)).mul (W.add V) i j =
      ((L W).mul W i j + (L W).mul V i j) + ((L V).mul W i j + (L V).mul V i j) := by
    unfold Matrix.mul
    calc
      finSum n (fun k => L (W.add V) i k * (W.add V) k j)
          = finSum n (fun k =>
              (L W i k * W k j + L W i k * V k j) + (L V i k * W k j + L V i k * V k j)) := by
            apply finSum_congr
            intro k
            rw [hL W V i k]
            dsimp only [Matrix.add]
            grind
      _ = finSum n (fun k => L W i k * W k j + L W i k * V k j) +
            finSum n (fun k => L V i k * W k j + L V i k * V k j) := finSum_add n _ _
      _ = (finSum n (fun k => L W i k * W k j) + finSum n (fun k => L W i k * V k j)) +
            (finSum n (fun k => L V i k * W k j) + finSum n (fun k => L V i k * V k j)) := by
            rw [finSum_add, finSum_add]
  have h2 : (W.add V).mul (L (W.add V)) i j =
      (W.mul (L W) i j + W.mul (L V) i j) + (V.mul (L W) i j + V.mul (L V) i j) := by
    unfold Matrix.mul
    calc
      finSum n (fun k => (W.add V) i k * L (W.add V) k j)
          = finSum n (fun k =>
              (W i k * L W k j + W i k * L V k j) + (V i k * L W k j + V i k * L V k j)) := by
            apply finSum_congr
            intro k
            rw [hL W V k j]
            dsimp only [Matrix.add]
            grind
      _ = finSum n (fun k => W i k * L W k j + W i k * L V k j) +
            finSum n (fun k => V i k * L W k j + V i k * L V k j) := finSum_add n _ _
      _ = (finSum n (fun k => W i k * L W k j) + finSum n (fun k => W i k * L V k j)) +
            (finSum n (fun k => V i k * L W k j) + finSum n (fun k => V i k * L V k j)) := by
            rw [finSum_add, finSum_add]
  unfold Matrix.comm
  rw [h1, h2]
  omega

/-- Any scalar multiple of a matrix commutes with it entry by entry. -/
theorem comm_scalar_multiple {n : Nat} (P W : Matrix n) (c : Int)
    (h : ∀ i j, P i j = c * W i j) (i j : Fin n) :
    P.comm W i j = 0 := by
  unfold Matrix.comm Matrix.mul
  have hmul : finSum n (fun k => P i k * W k j) = finSum n (fun k => W i k * P k j) := by
    apply finSum_congr
    intro k
    rw [h i k, h k j]
    grind
  rw [hmul]
  omega

/-- Spin-1 raising matrix `S₊` in `Matrix 3`. -/
def Sp3 : Matrix 3 := fun i j =>
  match i.val, j.val with
  | 0, 1 => 2
  | 1, 2 => 2
  | _, _ => 0

/-- Spin-1 lowering matrix `S₋` in `Matrix 3`. -/
def Sm3 : Matrix 3 := fun i j =>
  match i.val, j.val with
  | 1, 0 => 1
  | 2, 1 => 1
  | _, _ => 0

/-- Spin-1 diagonal matrix `S_z` in `Matrix 3`. -/
def Sz3 : Matrix 3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1
  | 2, 2 => -1
  | _, _ => 0

/-- Dipole (`ℓ = 1`) matrix `sig a1 a2` in `Matrix 3`. -/
def sig (a1 a2 : Int) : Matrix 3 := fun i j =>
  match i.val, j.val with
  | 0, 1 => 2 * a1
  | 1, 2 => 2 * a1
  | 1, 0 => a2
  | 2, 1 => a2
  | _, _ => 0

/-- Plus-branch quadrupole (`ℓ = 2`) matrix `Tpl b1 b2` in `Matrix 3`. -/
def Tpl (b1 b2 : Int) : Matrix 3 := fun i j =>
  match i.val, j.val with
  | 0, 1 => -6 * b1
  | 1, 2 => 6 * b1
  | 0, 2 => 24 * b1
  | 1, 0 => 3 * b2
  | 2, 1 => -3 * b2
  | 0, 0 => -4 * b2
  | 1, 1 => 8 * b2
  | 2, 2 => -4 * b2
  | _, _ => 0

/-- Minus-branch quadrupole (`ℓ = 2`) matrix `Tmi b1 b2` in `Matrix 3`. -/
def Tmi (b1 b2 : Int) : Matrix 3 := fun i j =>
  match i.val, j.val with
  | 0, 1 => -6 * b1
  | 1, 2 => 6 * b1
  | 0, 2 => -24 * b1
  | 1, 0 => 3 * b2
  | 2, 1 => -3 * b2
  | 0, 0 => 4 * b2
  | 1, 1 => -8 * b2
  | 2, 2 => 4 * b2
  | _, _ => 0

/-- Twice the spin-1 matrix Laplacian `M ↦ Σ_a [S_a, [S_a, M]]` on `Matrix 3`. -/
def lap2 (M : Matrix 3) : Matrix 3 :=
  fun i j =>
    2 * (Sz3.comm (Sz3.comm M)) i j +
    (Sp3.comm (Sm3.comm M)) i j +
    (Sm3.comm (Sp3.comm M)) i j

/-- Top-left decoder for the `3 × 3` sphere polar product. -/
def d11 (M : Matrix 3) : Int :=
  12 * M 0 2

/-- Top-right decoder for the `3 × 3` sphere polar product. -/
def d12 (M : Matrix 3) : Int :=
  -3 * (M 1 2 - M 0 1) + 4 * (M 0 0 - 2 * M 1 1 + M 2 2)

/-- Bottom-left decoder for the `3 × 3` sphere polar product. -/
def d21 (M : Matrix 3) : Int :=
  3 * (M 1 2 - M 0 1) + 4 * (M 0 0 - 2 * M 1 1 + M 2 2)

/-- Bottom-right decoder for the `3 × 3` sphere polar product. -/
def d22 (M : Matrix 3) : Int :=
  48 * M 2 0

/-- A three-term finite sum equals the sum of its values at `0`, `1`, and `2`. -/
theorem finSum_three (f : Fin 3 → Int) : finSum 3 f = f 0 + f 1 + f 2 := by
  simp only [finSum]
  change f 0 + (f 1 + (f 2 + 0)) = f 0 + f 1 + f 2
  omega

/-- The `3 × 3` spin-1 matrices satisfy the `sl₂` commutation relations entrywise. -/
theorem spin1_relations (i j : Fin 3) :
    Sp3.comm Sm3 i j = 2 * Sz3 i j ∧
    Sz3.comm Sp3 i j = Sp3 i j ∧
    Sz3.comm Sm3 i j = -Sm3 i j := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
    simp [Matrix.comm, Matrix.mul, finSum_three, Sp3, Sm3, Sz3]
  | _ + 3, _ | _, _ + 3 => omega

/-- The dipole matrix `sig a1 a2` is an eigenmatrix of `lap2` with eigenvalue `4`. -/
theorem lap2_sig (a1 a2 : Int) (i j : Fin 3) :
    lap2 (sig a1 a2) i j = 4 * sig a1 a2 i j := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
    simp [lap2, Matrix.comm, Matrix.mul, finSum_three, Sp3, Sm3, Sz3, sig]
    try omega
  | _ + 3, _ | _, _ + 3 => omega

/-- The plus-branch quadrupole matrix `Tpl b1 b2` is an eigenmatrix of `lap2` with eigenvalue `12`. -/
theorem lap2_Tpl (b1 b2 : Int) (i j : Fin 3) :
    lap2 (Tpl b1 b2) i j = 12 * Tpl b1 b2 i j := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
    simp [lap2, Matrix.comm, Matrix.mul, finSum_three, Sp3, Sm3, Sz3, Tpl]
    try omega
  | _ + 3, _ | _, _ + 3 => omega

/-- The minus-branch quadrupole matrix `Tmi b1 b2` is an eigenmatrix of `lap2` with eigenvalue `12`. -/
theorem lap2_Tmi (b1 b2 : Int) (i j : Fin 3) :
    lap2 (Tmi b1 b2) i j = 12 * Tmi b1 b2 i j := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
    simp [lap2, Matrix.comm, Matrix.mul, finSum_three, Sp3, Sm3, Sz3, Tmi]
    try omega
  | _ + 3, _ | _, _ + 3 => omega

/-- Decoding the bracket `[sig a1 a2, Tpl b1 b2]` gives `288` times the outer product of `(a1, a2)` and `(b1, b2)`. -/
theorem sphere3_bracket_plus (a1 a2 b1 b2 : Int) :
    let M := (sig a1 a2).comm (Tpl b1 b2)
    d11 M = 288 * (a1 * b1) ∧
    d12 M = 288 * (a1 * b2) ∧
    d21 M = 288 * (a2 * b1) ∧
    d22 M = 288 * (a2 * b2) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [d11, Matrix.comm, Matrix.mul, finSum_three, sig, Tpl]; grind
  · simp [d12, Matrix.comm, Matrix.mul, finSum_three, sig, Tpl]; grind
  · simp [d21, Matrix.comm, Matrix.mul, finSum_three, sig, Tpl]; grind
  · simp [d22, Matrix.comm, Matrix.mul, finSum_three, sig, Tpl]; grind

/-- Decoding the bracket `[sig a1 a2, Tmi b1 b2]` gives `288` times the outer product of `(b1, b2)` and `(a1, a2)`. -/
theorem sphere3_bracket_minus (a1 a2 b1 b2 : Int) :
    let M := (sig a1 a2).comm (Tmi b1 b2)
    d11 M = 288 * (b1 * a1) ∧
    d12 M = 288 * (b1 * a2) ∧
    d21 M = 288 * (b2 * a1) ∧
    d22 M = 288 * (b2 * a2) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [d11, Matrix.comm, Matrix.mul, finSum_three, sig, Tmi]; grind
  · simp [d12, Matrix.comm, Matrix.mul, finSum_three, sig, Tmi]; grind
  · simp [d21, Matrix.comm, Matrix.mul, finSum_three, sig, Tmi]; grind
  · simp [d22, Matrix.comm, Matrix.mul, finSum_three, sig, Tmi]; grind

/-- Scaling the dipole part by `3` certifies `invX` as `12` times the `lap2`-inverse of `encX`, for both the minus and plus quadrupole branches. -/
theorem sphere3_inverse_certificate (x1 x2 u1 u2 : Int) (i j : Fin 3) :
    let encX := (sig x1 x2).add (Tmi u1 u2)
    let invX := (Matrix.smul 3 (sig x1 x2)).add (Tmi u1 u2)
    let encY := (sig x1 x2).add (Tpl u1 u2)
    let invY := (Matrix.smul 3 (sig x1 x2)).add (Tpl u1 u2)
    lap2 invX i j = 12 * encX i j ∧ lap2 invY i j = 12 * encY i j := by
  have hcomm_add (X A B : Matrix 3) (r s : Fin 3) :
      X.comm (A.add B) r s = X.comm A r s + X.comm B r s := by
    simp only [Matrix.comm, Matrix.mul, finSum_three, Matrix.add]
    grind
  have hcomm_smul (X A : Matrix 3) (c : Int) (r s : Fin 3) :
      X.comm (Matrix.smul c A) r s = c * X.comm A r s := by
    simp only [Matrix.comm, Matrix.mul, finSum_three, Matrix.smul]
    grind
  have hlin (A B : Matrix 3) (r s : Fin 3) :
      lap2 ((Matrix.smul 3 A).add B) r s = 3 * lap2 A r s + lap2 B r s := by
    have hstep (X Y : Matrix 3) :
        X.comm (Y.comm ((Matrix.smul 3 A).add B)) r s =
          3 * X.comm (Y.comm A) r s + X.comm (Y.comm B) r s := by
      have hinner : Y.comm ((Matrix.smul 3 A).add B) =
          (Matrix.smul 3 (Y.comm A)).add (Y.comm B) := by
        funext p q
        dsimp only [Matrix.add, Matrix.smul]
        rw [hcomm_add, hcomm_smul]
      rw [hinner, hcomm_add, hcomm_smul]
    dsimp only [lap2]
    rw [hstep Sz3 Sz3, hstep Sp3 Sm3, hstep Sm3 Sp3]
    omega
  dsimp only
  constructor
  · rw [hlin, lap2_sig, lap2_Tmi]
    dsimp only [Matrix.add]
    omega
  · rw [hlin, lap2_sig, lap2_Tpl]
    dsimp only [Matrix.add]
    omega

/-- Decoding the `3 × 3` sphere polar form `[invX, encY] + [invY, encX]` recovers `576` times the `2 × 2` matrix product `[[x1, u1], [x2, u2]] · [[y1, y2], [v1, v2]]`. -/
theorem sphere3_polar_product (x1 x2 u1 u2 v1 v2 y1 y2 : Int) :
    let encX := (sig x1 x2).add (Tmi u1 u2)
    let invX := (Matrix.smul 3 (sig x1 x2)).add (Tmi u1 u2)
    let encY := (sig v1 v2).add (Tpl y1 y2)
    let invY := (Matrix.smul 3 (sig v1 v2)).add (Tpl y1 y2)
    let M : Matrix 3 := fun i j => invX.comm encY i j + invY.comm encX i j
    d11 M = 576 * (x1 * y1 + u1 * v1) ∧
    d12 M = 576 * (x1 * y2 + u1 * v2) ∧
    d21 M = 576 * (x2 * y1 + u2 * v1) ∧
    d22 M = 576 * (x2 * y2 + u2 * v2) := by
  intro encX invX encY invY M
  have hM (i j : Fin 3) :
      M i j = 2 * ((sig x1 x2).comm (Tpl y1 y2) i j + (sig v1 v2).comm (Tmi u1 u2) i j) := by
    have hterm (k : Fin 3) :
        (invX i k * encY k j - encY i k * invX k j) +
        (invY i k * encX k j - encX i k * invY k j) =
        2 * ((sig x1 x2 i k * Tpl y1 y2 k j - Tpl y1 y2 i k * sig x1 x2 k j) +
             (sig v1 v2 i k * Tmi u1 u2 k j - Tmi u1 u2 i k * sig v1 v2 k j)) := by
      dsimp only [encX, invX, encY, invY, Matrix.add, Matrix.smul]
      grind
    have h0 := hterm 0
    have h1 := hterm 1
    have h2 := hterm 2
    dsimp only [M, Matrix.comm, Matrix.mul]
    rw [finSum_three, finSum_three, finSum_three, finSum_three,
        finSum_three, finSum_three, finSum_three, finSum_three]
    omega
  have hp := sphere3_bracket_plus x1 x2 y1 y2
  have hm := sphere3_bracket_minus v1 v2 u1 u2
  rcases hp with ⟨hp11, hp12, hp21, hp22⟩
  rcases hm with ⟨hm11, hm12, hm21, hm22⟩
  dsimp only [d11, d12, d21, d22] at hp11 hp12 hp21 hp22 hm11 hm12 hm21 hm22 ⊢
  rw [hM, hM, hM, hM, hM, hM, hM]
  refine ⟨by omega, by omega, by omega, by omega⟩

end NineFourths

#print axioms NineFourths.penalty_identity
#print axioms NineFourths.square_form
#print axioms NineFourths.tripod_price
#print axioms NineFourths.tripod_amhm
#print axioms NineFourths.attain_numerator
#print axioms NineFourths.attain
#print axioms NineFourths.arms_a
#print axioms NineFourths.arms_b
#print axioms NineFourths.arms_c
#print axioms NineFourths.sq_nonneg
#print axioms NineFourths.amhm_three
#print axioms NineFourths.square_tripod_bound
#print axioms NineFourths.square_tripod_eq
#print axioms NineFourths.penalty_nonneg
#print axioms NineFourths.penalty_eq_zero_iff
#print axioms NineFourths.swirl_block_two
#print axioms NineFourths.swirl_block_two_mixes
#print axioms NineFourths.swirl_block_three
#print axioms NineFourths.finSum_eq_zero
#print axioms NineFourths.swirl_entrywise
#print axioms NineFourths.finSum_congr
#print axioms NineFourths.lift_block
#print axioms NineFourths.lift_product
#print axioms NineFourths.lift_one_evaluation
#print axioms NineFourths.closes_iff_collisions
#print axioms NineFourths.collisionFree_iff_closes_id
#print axioms NineFourths.pigeonhole_collides
#print axioms NineFourths.active_gap
#print axioms NineFourths.flat_gap
#print axioms NineFourths.tripod_le_active
#print axioms NineFourths.tripod_eq_active_iff
#print axioms NineFourths.tripod_attained
#print axioms NineFourths.tripod_lt_flat
#print axioms NineFourths.tripod_slack_product
#print axioms NineFourths.tripod_optimal_wires
#print axioms NineFourths.tripod_optimal_price
#print axioms NineFourths.tripod_threshold_arms
#print axioms NineFourths.flat_sign
#print axioms NineFourths.sum_sq_shift
#print axioms NineFourths.sumSq_nonneg
#print axioms NineFourths.sumSq_eq_zero_iff
#print axioms NineFourths.sum_sq_ge
#print axioms NineFourths.sum_sq_eq_iff
#print axioms NineFourths.legal_box_singleton
#print axioms NineFourths.routing_injective
#print axioms NineFourths.routing_difference_form
#print axioms NineFourths.phase_decode
#print axioms NineFourths.phase_comm_block
#print axioms NineFourths.finSum_single_zero
#print axioms NineFourths.dot_comm
#print axioms NineFourths.Bmat_mul
#print axioms NineFourths.Bmat_comm
#print axioms NineFourths.finSum_add
#print axioms NineFourths.quad_expand
#print axioms NineFourths.comm_scalar_multiple
#print axioms NineFourths.finSum_three
#print axioms NineFourths.spin1_relations
#print axioms NineFourths.lap2_sig
#print axioms NineFourths.lap2_Tpl
#print axioms NineFourths.lap2_Tmi
#print axioms NineFourths.sphere3_bracket_plus
#print axioms NineFourths.sphere3_bracket_minus
#print axioms NineFourths.sphere3_inverse_certificate
#print axioms NineFourths.sphere3_polar_product
