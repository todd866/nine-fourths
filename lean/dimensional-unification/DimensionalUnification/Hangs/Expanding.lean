import DimensionalUnification.Hangs.Together

/-!
# An expanding universe whose horizons are all crossed reversibly

The theorems of `Hangs/Einstein.lean` and `Hangs/Matter.lean` are about any smooth metric. This file gives one, in every
dimension `d ≥ 3`, that is curved, expands, has matter everywhere and obeys Einstein's equation.

The metric is `e^{2x⁰} η` on all of `ℝᵈ`. A clock at rest in it reads `t = e^{x⁰}`, and distances grow in proportion to `t`. The
matter is a scalar field `φ = a x⁰` with the potential `½(d-2) a² e^{-2φ/a}`, where `8πG a² = d - 2`.

* `ricci_eq`: the Ricci tensor is `(d-2)(η_ab + δ_a0 δ_b0)`, computed from the metric.
* `expanding`: the field obeys its wave equation, so this is a `ScalarField`.
* `einstein`: Einstein's equation holds, with `Λ = 0`.
* `every_crossing_reversible`: so every null crossing at every point is a limit of finite reversible exchanges.
* `heat_pos`: and the heat that crosses is positive every time, so none of this is `0 = 0`.
* `gravity_holds`: every record with two directions or more reads it, synchronised or not. All that `Together.Gravity.einstein`
  starts from holds at once, and so do both of its sides.
* `primes_hold`: one such record is that of a registration between the prime modes `2` and `3`, so the premises of
  `Together.Premises.einstein_of_primes` hold at once too.

The metric and its curvature are taken from `todd866/nine-fourths` (`Unification/Geometry/ConformalFRW.lean`). The scalar field
is new.
-/

namespace DimensionalUnification.Geometry.Expanding

open Matrix DimensionalUnification.S6
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## 1. The metric -/

/-- The signature `η_aa`. -/
def eta (a : Fin d) : ℝ := if a.val = 0 then -1 else 1

theorem eta_sq (a : Fin d) : eta a * eta a = 1 := by unfold eta; split <;> norm_num

theorem eta_zero [NeZero d] : eta (0 : Fin d) = -1 := by simp [eta]

theorem η_apply (a b : Fin d) : minkowskiMatrix d a b = δ a b * eta a := by
  unfold minkowskiMatrix δ eta
  rw [Matrix.diagonal_apply]
  split_ifs <;> simp_all

@[simp] theorem δ_self (a : Fin d) : δ a a = 1 := by simp [δ]

theorem δ_ne {a b : Fin d} (h : a ≠ b) : δ a b = 0 := by simp [δ, h]

theorem eta_mul_δ_zero [NeZero d] (a : Fin d) : eta a * δ a 0 = -δ a 0 := by
  by_cases h : a = 0
  · subst h; simp [δ, eta_zero]
  · simp [δ, h]

variable [NeZero d]

/-- `e^{c x⁰}` as a smooth scalar. -/
def expS (c : ℝ) : Scalar d :=
  ⟨fun x => Real.exp (c * x 0), Real.contDiff_exp.comp
    (contDiff_const.mul (show ContDiff ℝ ∞ (coord (d := d) 0).val from (coord (d := d) 0).property))⟩

theorem ev_expS (c : ℝ) (x : Vec d) : ev x (expS c) = Real.exp (c * x 0) := rfl

theorem expS_mul (b c : ℝ) : expS (d := d) b * expS c = expS (b + c) := by
  apply Subtype.ext; funext x
  change Real.exp (b * x 0) * Real.exp (c * x 0) = Real.exp ((b + c) * x 0)
  rw [← Real.exp_add]; ring_nf

theorem expS_cancel : expS (d := d) (-2) * expS 2 = 1 := by
  rw [expS_mul]
  apply Subtype.ext; funext x
  change Real.exp ((-2 + 2) * x 0) = 1
  simp

theorem D_expS (c : ℝ) (i : Fin d) : D i (expS c) = C (c * δ i 0) * expS c := by
  have h : expS (d := d) c = after (fun y => Real.exp (c * y)) (by fun_prop) (coord 0) := rfl
  rw [h, D_after, D_coord]
  apply Subtype.ext; funext x
  change deriv (fun y => Real.exp (c * y)) (x 0) * δ 0 i = c * δ i 0 * Real.exp (c * x 0)
  have hd : deriv (fun y : ℝ => Real.exp (c * y)) (x 0) = Real.exp (c * x 0) * c := by
    simpa using (((hasDerivAt_id (x 0)).const_mul c).exp).deriv
  rw [hd, show δ (0 : Fin d) i = δ i 0 by simp [δ, eq_comm]]
  ring

/-- The metric `e^{2x⁰} η`, with inverse `e^{-2x⁰} η`. -/
def metric (d : ℕ) [NeZero d] : Metric d where
  g a b := expS 2 * C (minkowskiMatrix d a b)
  inv a b := expS (-2) * C (minkowskiMatrix d a b)
  symm a b := by rw [(minkowskiMatrix_isSymm d).apply b a]
  invSymm a b := by rw [(minkowskiMatrix_isSymm d).apply b a]
  inverse := by
    ext1 a b
    apply Subtype.ext; funext p
    change ev p (∑ x, expS 2 * C (minkowskiMatrix d a x) * (expS (-2) * C (minkowskiMatrix d x b))) =
      ev p ((1 : Tensor d) a b)
    have h : ∀ x : Fin d, ev p (expS 2 * C (minkowskiMatrix d a x) * (expS (-2) * C (minkowskiMatrix d x b))) =
        minkowskiMatrix d a x * minkowskiMatrix d x b := fun x => by
      have h1 := congrArg (ev p) (expS_cancel (d := d))
      rw [map_mul, map_one] at h1
      simp only [map_mul, ev_C]
      linear_combination (minkowskiMatrix d a x * minkowskiMatrix d x b) * h1
    rw [map_sum, Finset.sum_congr rfl fun x _ => h x, ← Matrix.mul_apply, minkowskiMatrix_mul_self]
    by_cases hab : a = b <;> simp [Matrix.one_apply, hab]

theorem D_g (i a c : Fin d) : D i ((metric d).g a c) = C (2 * δ i 0) * expS 2 * C (minkowskiMatrix d a c) := by
  change D i (expS 2 * C (minkowskiMatrix d a c)) = _
  rw [D_mul, D_expS, D_const, mul_zero, add_zero]

/-! ## 2. Its curvature -/

/-- The Christoffel symbols, which are constant. -/
def γ (a b c : Fin d) : ℝ := δ b 0 * δ a c + δ c 0 * δ a b + δ a 0 * minkowskiMatrix d b c

theorem gamma_eq (a b c : Fin d) : gamma (metric d) a b c = C (γ a b c) := by
  apply Subtype.ext; funext p
  change ev p (gamma (metric d) a b c) = γ a b c
  simp only [gamma, firstKind, D_g, map_sum, map_mul, map_add, map_sub, ev_C, ev_expS]
  change ∑ e, Real.exp (-2 * p 0) * minkowskiMatrix d a e * _ = _
  rw [Finset.sum_eq_single a]
  · have hx : Real.exp (-2 * p 0) * Real.exp (2 * p 0) = 1 := by rw [← Real.exp_add]; simp
    simp only [η_apply, δ_self, one_mul]
    unfold γ
    rw [η_apply]
    have h1 := eta_sq a
    have h2 := eta_mul_δ_zero a
    linear_combination
      (eta a * eta a * (δ b 0 * δ a c + δ c 0 * δ a b) - eta a * δ a 0 * δ b c * eta b) * hx +
      (δ b 0 * δ a c + δ c 0 * δ a b) * h1 - (δ b c * eta b) * h2
  · intro e _ he
    simp [η_apply, δ_ne (Ne.symm he)]
  · simp

theorem sum_γ_trace (e : Fin d) : ∑ a, γ a a e = d * δ e 0 := by
  simp [γ, δ, η_apply, Finset.sum_add_distrib, ite_mul, mul_ite, Finset.sum_ite_eq']
  split_ifs with h
  · subst h; rw [eta_zero]; ring
  · simp

theorem sum_γ_γ (t b : Fin d) :
    ∑ a, ∑ e, γ a t e * γ e a b = (d + 2) * δ t 0 * δ b 0 + 2 * minkowskiMatrix d t b := by
  simp [γ, δ, η_apply, Finset.sum_add_distrib, mul_add, add_mul, ite_mul, mul_ite, Finset.sum_ite_eq']
  by_cases hb : b = 0 <;> by_cases ht : t = 0
  · subst hb; subst ht; simp [eta_zero]
  · subst hb; simp [ht, Ne.symm ht]
  · subst ht; simp [hb, Ne.symm hb]
  · simp [hb, ht, Ne.symm hb, Ne.symm ht]
    by_cases htb : t = b
    · subst htb; simp; ring
    · simp [htb, Ne.symm htb]

theorem sum_trace_γ (t b : Fin d) :
    ∑ a, ∑ e, γ a a e * γ e t b = d * (2 * δ t 0 * δ b 0 + minkowskiMatrix d t b) := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_γ_trace]
  rw [Finset.sum_eq_single 0]
  · simp only [δ_self, mul_one, γ]
    rw [show δ (0 : Fin d) t = δ t 0 by simp [δ, eq_comm], show δ (0 : Fin d) b = δ b 0 by simp [δ, eq_comm]]
    ring
  · intro e _ he; simp [δ_ne he]
  · simp

/-- **The Ricci tensor of this metric**, computed from its derivatives. -/
theorem ricci_eq (b t : Fin d) :
    ricci (metric d) b t = C (((d : ℝ) - 2) * (minkowskiMatrix d b t + δ b 0 * δ t 0)) := by
  apply Subtype.ext; funext p
  change ev p (ricci (metric d) b t) = ((d : ℝ) - 2) * (minkowskiMatrix d b t + δ b 0 * δ t 0)
  simp only [ricci, riemann, gamma_eq, D_const, map_sum, map_sub, map_mul, ev_C, sub_self, zero_add, Finset.sum_sub_distrib]
  rw [sum_trace_γ, sum_γ_γ, (minkowskiMatrix_isSymm d).apply t b]
  ring

/-- `η^{ab} (r η_ab + s δ_a0 δ_b0) = r d - s`. -/
theorem trace_form (r s : ℝ) :
    ∑ a : Fin d, ∑ b, minkowskiMatrix d a b * (r * minkowskiMatrix d a b + s * (δ a 0 * δ b 0)) = r * d - s := by
  have h : ∀ a : Fin d, ∑ b, minkowskiMatrix d a b * (r * minkowskiMatrix d a b + s * (δ a 0 * δ b 0)) =
      r + s * (eta a * δ a 0) := fun a => by
    rw [Finset.sum_eq_single a]
    · rw [η_apply, δ_self]
      have h1 := eta_sq a
      have h2 : δ a 0 * δ a 0 = δ a 0 := by unfold δ; split_ifs <;> simp
      linear_combination r * h1 + eta a * s * h2
    · intro b _ hb; simp [η_apply, δ_ne (Ne.symm hb)]
    · simp
  rw [Finset.sum_congr rfl fun a _ => h a, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_eq_single (s := Finset.univ) (f := fun a : Fin d => eta a * δ a 0) 0]
  · simp [eta_zero]; ring
  · intro b _ hb; simp [δ_ne hb]
  · simp

theorem scalar_eq : scalarCurvature (metric d) = C (((d : ℝ) - 1) * ((d : ℝ) - 2)) * expS (-2) := by
  apply Subtype.ext; funext p
  change ev p (∑ a, ∑ b, expS (-2) * C (minkowskiMatrix d a b) * ricci (metric d) a b) =
    ((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.exp (-2 * p 0)
  have h := trace_form (d := d) ((d : ℝ) - 2) ((d : ℝ) - 2)
  simp only [ricci_eq, map_sum, map_mul, ev_C, ev_expS]
  have h2 : ∀ a b : Fin d, Real.exp (-2 * p 0) * minkowskiMatrix d a b *
      (((d : ℝ) - 2) * (minkowskiMatrix d a b + δ a 0 * δ b 0)) =
      Real.exp (-2 * p 0) * (minkowskiMatrix d a b *
        (((d : ℝ) - 2) * minkowskiMatrix d a b + ((d : ℝ) - 2) * (δ a 0 * δ b 0))) := fun a b => by ring
  simp only [h2, ← Finset.mul_sum, h]
  ring

/-! ## 3. The matter -/

/-- The field `φ = a x⁰`. -/
def field (a : ℝ) : Scalar d := C a * coord 0

theorem D_field (a : ℝ) (b : Fin d) : D b (field (d := d) a) = C (a * δ b 0) := by
  rw [field, D_mul, D_const, D_coord, zero_mul, zero_add]
  apply Subtype.ext; funext x
  change a * δ 0 b = a * δ b 0
  simp [δ, eq_comm]

/-- The potential `½(d-2) a² e^{-2φ/a}`. -/
def potential (d : ℕ) (a : ℝ) (y : ℝ) : ℝ := ((d : ℝ) - 2) / 2 * a ^ 2 * Real.exp (-2 / a * y)

theorem smooth_potential (d : ℕ) (a : ℝ) : ContDiff ℝ ∞ (potential d a) := by
  unfold potential
  fun_prop

theorem deriv_potential (d : ℕ) {a : ℝ} (ha : a ≠ 0) (y : ℝ) :
    deriv (potential d a) y = -(((d : ℝ) - 2) * a) * Real.exp (-2 / a * y) := by
  have h : HasDerivAt (potential d a) (((d : ℝ) - 2) / 2 * a ^ 2 * (Real.exp (-2 / a * y) * (-2 / a))) y := by
    have h1 : HasDerivAt (fun y : ℝ => -2 / a * y) (-2 / a) y := by simpa using (hasDerivAt_id y).const_mul (-2 / a)
    exact h1.exp.const_mul _
  rw [h.deriv]
  field_simp

theorem exp_field {a : ℝ} (ha : a ≠ 0) (x : Vec d) : Real.exp (-2 / a * (field (d := d) a).val x) = Real.exp (-2 * x 0) := by
  change Real.exp (-2 / a * (a * x 0)) = _
  congr 1
  field_simp

/-- The field obeys its wave equation. -/
theorem wave_field {a : ℝ} (ha : a ≠ 0) :
    wave (metric d) (field a) = after (deriv (potential d a)) (smooth_deriv (smooth_potential d a)) (field a) := by
  apply Subtype.ext; funext p
  change ev p (∑ i, ∑ b, expS (-2) * C (minkowskiMatrix d i b) * hessian (metric d) (field a) i b) =
    deriv (potential d a) ((field (d := d) a).val p)
  rw [deriv_potential d ha, exp_field ha]
  have h1 : ∀ i b : Fin d, ev p (hessian (metric d) (field a) i b) =
      -a * (minkowskiMatrix d i b + 2 * (δ i 0 * δ b 0)) := fun i b => by
    simp only [hessian, D_field, D_const, gamma_eq, zero_sub, map_neg, map_sum, map_mul, ev_C]
    rw [Finset.sum_eq_single 0]
    · simp only [γ, δ_self, mul_one]
      rw [show δ (0 : Fin d) i = δ i 0 by simp [δ, eq_comm], show δ (0 : Fin d) b = δ b 0 by simp [δ, eq_comm]]
      ring
    · intro e _ he; simp [δ_ne he]
    · simp
  have h2 := trace_form (d := d) (-a) (-(2 * a))
  simp only [map_sum, map_mul, h1, ev_expS, ev_C]
  have h3 : ∀ i b : Fin d, Real.exp (-2 * p 0) * minkowskiMatrix d i b *
      (-a * (minkowskiMatrix d i b + 2 * (δ i 0 * δ b 0))) =
      Real.exp (-2 * p 0) * (minkowskiMatrix d i b * (-a * minkowskiMatrix d i b + -(2 * a) * (δ i 0 * δ b 0))) :=
    fun i b => by ring
  simp only [h3, ← Finset.mul_sum, h2]
  ring

/-- At each point, the coordinate axes shrunk by `e^{-x⁰}` are an orthonormal frame. -/
def frame (p : Vec d) : PointFrame (metric d) p where
  E := Real.exp (-p 0) • 1
  orthonormal := by
    have h : atPoint p (metric d).g = Real.exp (2 * p 0) • minkowskiMatrix d := rfl
    rw [h, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
      smul_smul, smul_smul]
    convert one_smul ℝ (minkowskiMatrix d) using 2
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff]
    ring

/-- **The expanding universe**, with a scalar field that obeys its wave equation. -/
def expanding (d : ℕ) [NeZero d] {a : ℝ} (ha : a ≠ 0) : ScalarField d where
  metric := metric d
  frame := frame
  φ := field a
  U := potential d a
  smooth := smooth_potential d a
  obeys := wave_field ha

theorem stress_eq {a : ℝ} (ha : a ≠ 0) (b c : Fin d) :
    (expanding d ha).spacetime.T b c = C (a ^ 2 * (δ b 0 * δ c 0 - ((d : ℝ) - 3) / 2 * minkowskiMatrix d b c)) := by
  apply Subtype.ext; funext p
  change ev p (D b (field a) * D c (field a) + (-(C (1 / 2) * gradSquare (metric d) (field a) +
    after (potential d a) (smooth_potential d a) (field a))) * (expS 2 * C (minkowskiMatrix d b c))) = _
  have hg : ev p (gradSquare (metric d) (field a)) = -(a ^ 2) * Real.exp (-2 * p 0) := by
    change ev p (∑ i, ∑ j, expS (-2) * C (minkowskiMatrix d i j) * (D i (field a) * D j (field a))) = _
    have h := trace_form (d := d) 0 (a ^ 2)
    simp only [D_field, map_sum, map_mul, ev_C, ev_expS]
    have h3 : ∀ i j : Fin d, Real.exp (-2 * p 0) * minkowskiMatrix d i j * (a * δ i 0 * (a * δ j 0)) =
        Real.exp (-2 * p 0) * (minkowskiMatrix d i j * (0 * minkowskiMatrix d i j + a ^ 2 * (δ i 0 * δ j 0))) :=
      fun i j => by ring
    simp only [h3, ← Finset.mul_sum, h]
    ring
  have hV : ev p (after (potential d a) (smooth_potential d a) (field a)) =
      ((d : ℝ) - 2) / 2 * a ^ 2 * Real.exp (-2 * p 0) := by
    change ((d : ℝ) - 2) / 2 * a ^ 2 * Real.exp (-2 / a * (field (d := d) a).val p) = _
    rw [exp_field ha]
  have hx : Real.exp (-2 * p 0) * Real.exp (2 * p 0) = 1 := by rw [← Real.exp_add]; simp
  simp only [map_add, map_mul, map_neg, D_field, ev_C, hg, hV, ev_expS]
  change _ = a ^ 2 * (δ b 0 * δ c 0 - ((d : ℝ) - 3) / 2 * minkowskiMatrix d b c)
  linear_combination (-(((d : ℝ) - 3) / 2 * a ^ 2 * minkowskiMatrix d b c)) * hx

/-- **Einstein's equation holds in it**, with `Λ = 0`, when `8πG a² = d - 2`. -/
theorem einstein {a : ℝ} (ha : a ≠ 0) {G : ℝ} (hG : 8 * Real.pi * G * a ^ 2 = (d : ℝ) - 2) (b c : Fin d) :
    einsteinTensor (metric d) b c + C 0 * (metric d).g b c = C (8 * Real.pi * G) * (expanding d ha).spacetime.T b c := by
  apply Subtype.ext; funext p
  have hx : Real.exp (-2 * p 0) * Real.exp (2 * p 0) = 1 := by rw [← Real.exp_add]; simp
  change ev p (ricci (metric d) b c - C (1 / 2) * scalarCurvature (metric d) * (expS 2 * C (minkowskiMatrix d b c)) +
    C 0 * (metric d).g b c) = ev p (C (8 * Real.pi * G) * (expanding d ha).spacetime.T b c)
  rw [stress_eq, ricci_eq, scalar_eq]
  simp only [map_add, map_sub, map_mul, ev_C, ev_expS, zero_mul, add_zero]
  linear_combination (-(1 / 2 * (((d : ℝ) - 1) * ((d : ℝ) - 2)) * minkowskiMatrix d b c)) * hx -
    (δ b 0 * δ c 0 - ((d : ℝ) - 3) / 2 * minkowskiMatrix d b c) * hG

/-! ## 4. Its horizons -/

variable (K : Scales d)

/-- The strength of the field, `a = √((d-2)/8πG)`. -/
def strength : ℝ := √(((d : ℝ) - 2) / (8 * Real.pi * newtonG K.ħ K.η))

omit [NeZero d] in
theorem coupling_pos : 0 < 8 * Real.pi * newtonG K.ħ K.η := by
  have := K.ħ_pos
  have := K.η_pos
  have := Real.pi_pos
  unfold newtonG
  positivity

omit [NeZero d] in
theorem strength_pos (hd : 3 ≤ d) : 0 < strength K := by
  have : (3 : ℝ) ≤ d := by exact_mod_cast hd
  exact Real.sqrt_pos.mpr (div_pos (by linarith) (coupling_pos K))

omit [NeZero d] in
theorem strength_sq (hd : 3 ≤ d) : 8 * Real.pi * newtonG K.ħ K.η * strength K ^ 2 = (d : ℝ) - 2 := by
  have : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rw [strength, Real.sq_sqrt (div_nonneg (by linarith) (coupling_pos K).le), mul_div_cancel₀ _ (coupling_pos K).ne']

/-- **Every horizon of this universe is crossed reversibly.** -/
theorem every_crossing_reversible (hd : 3 ≤ d) (p k : Vec d) (hk : IsNull k) :
    (expanding d (strength_pos K hd).ne').spacetime.Reversible K p k :=
  ((expanding d (strength_pos K hd).ne').einstein_iff_reversible K hd).mpr
    ⟨0, einstein (strength_pos K hd).ne' (strength_sq K hd)⟩ p k hk

/-- **Heat crosses every one of them.** -/
theorem heat_pos (hd : 3 ≤ d) (p k : Vec d) (hk : IsNull k) :
    0 < (expanding d (strength_pos K hd).ne').spacetime.heatAcross K p k := by
  change 0 < (K.κ p * K.c) * (k ⬝ᵥ ((expanding d (strength_pos K hd).ne').spacetime.That p *ᵥ k))
  rw [ScalarField.energy_eq _ p hk]
  refine mul_pos (mul_pos (K.κ_pos p) K.c_pos) (sq_pos_of_ne_zero ?_)
  -- a null direction always has a time component
  have hk0 : k 0 ≠ 0 := fun h0 => hk.2 <| by
    have hsum : ∑ i, eta i * k i ^ 2 = 0 := by
      rw [← hk.1, minkowskiForm]
      simp only [dotProduct, Matrix.mulVec, η_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · rw [δ_self]; ring
      · intro j _ hj; simp [δ_ne (Ne.symm hj)]
      · simp
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ eta i * k i ^ 2 := fun i _ => by
      by_cases hi : i = 0
      · subst hi; rw [h0]; simp
      · have : i.val ≠ 0 := fun h' => hi (Fin.ext (by simpa using h'))
        simp only [eta, this, ite_false, one_mul]; positivity
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi with h | h
    · have := eta_sq i; rw [h] at this; norm_num at this
    · exact pow_eq_zero_iff two_ne_zero |>.mp h
  have hval : (((expanding d (strength_pos K hd).ne').frame p).E *ᵥ k ⬝ᵥ fun a =>
      ev p (D a (expanding d (strength_pos K hd).ne').φ)) = Real.exp (-p 0) * k 0 * strength K := by
    change ((Real.exp (-p 0) • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ k ⬝ᵥ fun a => ev p (D a (field (strength K)))) = _
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct]
    simp only [D_field, ev_C, dotProduct]
    rw [Finset.sum_eq_single 0]
    · simp; ring
    · intro b _ hb; simp [δ_ne hb]
    · simp
  rw [hval]
  exact mul_ne_zero (mul_ne_zero (Real.exp_pos _).ne' hk0) (strength_pos K hd).ne'

/-! ## 5. A record reads it -/

section Record

variable {m : ℕ} {T : ℝ} {L : Fin m → ℝ} (pos : 0 < T ∧ ∀ X, 0 < L X)

/-- Every record reads this universe, synchronised or not. Its axes are the frame above. -/
def readBy : Together.ReadBy T L fun p => Real.exp (2 * p 0) • minkowskiMatrix (m + 1) :=
  .ofFrame pos (fun a b => ((metric (m + 1)).g a b).property) (fun p => (frame p).E) fun p => (frame p).orthonormal

theorem readBy_metric : (readBy pos).metric pos = metric (m + 1) :=
  Metric.ext_g (Matrix.ext fun _ _ => Subtype.ext (funext fun _ => rfl))

end Record

open MeasureTheory in
/-- The limit `η` times area on each patch. -/
def limit {η : ℝ} (hη : 0 < η) (n : ℕ) : Capacity n where
  most := ENNReal.ofReal η • volume
  finite := IsFiniteMeasureOnCompacts.smul _ ENNReal.ofReal_ne_top
  even := inferInstance
  something h := by
    have h1 := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin n)) => μ (Metric.ball 0 1)) h
    simp only [smul_apply, smul_eq_mul, FunLike.coe_zero, Pi.zero_apply, mul_eq_zero] at h1
    exact h1.elim (fun h2 => (ENNReal.ofReal_pos.mpr hη).ne' h2) (Metric.measure_ball_pos volume 0 one_pos).ne'

variable {m : ℕ} {T : ℝ} {L : Fin m → ℝ} (pos : 0 < T ∧ ∀ X, 0 < L X) (hm : 2 ≤ m) (K : Scales (m + 1))

/-- **What `Together.Gravity.einstein` starts from holds together**, for every record, synchronised or not. It reads this universe.
The scalar field obeys its wave equation, the correlations are `1/σ`, each bath has its horizon's temperature, and the limit
on a view is `η` times area. -/
def gravity : Together.Gravity T L pos where
  g p := Real.exp (2 * p 0) • minkowskiMatrix (m + 1)
  reads := readBy pos
  φ := field (strength K)
  U := potential (m + 1) (strength K)
  smooth := smooth_potential (m + 1) (strength K)
  obeys := by
    rw [readBy_metric pos]
    exact wave_field (strength_pos K (by omega)).ne'
  ħ := K.ħ
  ħ_pos := K.ħ_pos
  κ := K.κ
  κ_pos := K.κ_pos
  W w := w⁻¹
  vacuum := Unruh.isVacuum_inv
  bath := (expanding (m + 1) (strength_pos K (by omega)).ne').spacetime.bath K
  thermal p := (Unruh.bath_unique _ K p one_pos Unruh.isVacuum_inv _).mpr rfl
  limit := limit K.η_pos (m - 1)

/-- The metric that the record reads is the one above. -/
theorem gravity_metric : (gravity pos hm K).spacetime.metric = metric (m + 1) :=
  Metric.ext_g (Matrix.ext fun _ _ => Subtype.ext (funext fun _ => rfl))

/-- Einstein's equation holds for it, with `Λ = 0`: one side of `Together.Gravity.einstein`. -/
theorem gravity_einstein (a b : Fin (m + 1)) :
    einsteinTensor (gravity pos hm K).spacetime.metric a b + C 0 * (gravity pos hm K).spacetime.metric.g a b =
      C (8 * Real.pi * newtonG (gravity pos hm K).ħ K.η) * (gravity pos hm K).spacetime.T a b := by
  have hT : (gravity pos hm K).spacetime.T = scalarStress (gravity pos hm K).spacetime.metric (field (strength K))
    (after (potential (m + 1) (strength K)) (smooth_potential (m + 1) (strength K)) (field (strength K))) := rfl
  rw [hT, gravity_metric pos hm K]
  exact einstein (strength_pos K (by omega)).ne' (strength_sq K (by omega)) a b

/-- So the other side holds too, and heat crosses every horizon. The vacuum leaves the least room under
the limit there. -/
theorem gravity_holds (p k : Vec (m + 1)) (hk : IsNull k) :
    Cut.Holds ((gravity pos hm K).bath p) ((gravity pos hm K).heat p k) (K.η * (gravity pos hm K).area p k) ∧
      0 < (gravity pos hm K).heat p k := by
  have hd : 3 ≤ m + 1 := by omega
  constructor
  · obtain ⟨η, -, hcount, hiff⟩ := (gravity pos hm K).einstein hm
    obtain rfl : η = K.η := by
      have hb := hcount (Metric.ball 0 1)
      have hpos : 0 < (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1)).toReal :=
        ENNReal.toReal_pos (Metric.measure_ball_pos _ 0 one_pos).ne' MeasureTheory.measure_ball_lt_top.ne
      have hl : ((gravity pos hm K).limit.most (Metric.ball 0 1)).toReal =
          K.η * (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1)).toReal := by
        change ((ENNReal.ofReal K.η • MeasureTheory.volume) (Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1)).toReal = _
        simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal K.η_pos.le]
      exact mul_right_cancel₀ hpos.ne' (hb.symm.trans hl)
    exact hiff.mpr ⟨0, gravity_einstein pos hm K⟩ p k hk
  · have h := heat_pos K hd p k hk
    have e1 := (expanding (m + 1) (strength_pos K hd).ne').energy_eq p hk
    have e2 := (gravity pos hm K).matter.energy_eq p hk
    change 0 < K.κ p * (k ⬝ᵥ ((gravity pos hm K).spacetime.That p *ᵥ k))
    change 0 < K.κ p * K.c * (k ⬝ᵥ ((expanding (m + 1) (strength_pos K hd).ne').spacetime.That p *ᵥ k)) at h
    have hE : ((gravity pos hm K).matter.frame p).E = ((expanding (m + 1) (strength_pos K hd).ne').frame p).E :=
      Together.ReadBy.axes_ofFrame pos _ _ (fun q => (frame q).orthonormal) p
    rw [e1] at h
    rw [e2, hE]
    exact mul_pos (K.κ_pos p) (pos_of_mul_pos_right h (mul_pos (K.κ_pos p) K.c_pos).le)

/-- **Two prime modes, and the universe that their record reads.** The holders are the modes `2` and `3`, and the record is that of
their registration, as `PrimePairs.witness` gives it. Every premise of `Together.Premises.einstein_of_primes` holds at once. The
metric is the expanding one, both sides of the equivalence are true, and heat crosses every horizon. -/
theorem primes_hold {s : ℕ} [NeZero s] (hs : 2 ≤ s) (K : Scales 4) :
    ∃ (S : Together.Premises 3) (J : PrimePairs.PrimeRegistration Bool (Fin 3) S.n), Finset.univ.image J.mode = {2, 3} ∧
      (∀ x y, S.record x = S.record y ↔ J.toRegistration.record x = J.toRegistration.record y) ∧
      S.spacetime.metric = metric 4 ∧
      (∀ a b, einsteinTensor S.spacetime.metric a b + C 0 * S.spacetime.metric.g a b =
        C (8 * Real.pi * newtonG S.ħ K.η) * S.spacetime.T a b) ∧
      ∀ p k, IsNull k → Cut.Holds (S.bath p) (S.heat p k) (K.η * S.area p k) ∧ 0 < S.heat p k := by
  have hm : 2 ≤ 3 := by norm_num
  obtain ⟨R, J, modes, same⟩ : ∃ (R : Together.SyncRecord 3) (J : PrimePairs.PrimeRegistration Bool (Fin 3) R.n),
      Finset.univ.image J.mode = {2, 3} ∧
        ∀ x y, R.record x = R.record y ↔ J.toRegistration.record x = J.toRegistration.record y := by
    obtain ⟨J, φ, modes, same, sync, r, written, shared⟩ := PrimePairs.witness hs
    exact ⟨{
      n := s ^ 4
      many := Nat.one_lt_pow (by norm_num) (by omega)
      L := fun _ => s ^ 3
      record := φ
      ζ := fun _ => Complex.exp (2 * Real.pi * Complex.I / (s ^ 3 : ℕ))
      root := fun _ => Complex.isPrimitiveRoot_exp _ (NeZero.ne _)
      sync := sync
      r := r
      written := written
      shared := shared }, J, modes, same⟩
  obtain ⟨S, rfl, e⟩ : ∃ S : Together.Premises 3, S.toSyncRecord = R ∧ S.toGravity = gravity S.positive hm K :=
    ⟨⟨R, gravity R.positive hm K⟩, rfl, rfl⟩
  refine ⟨S, J, modes, same, ?_⟩
  rw [e]
  exact ⟨gravity_metric S.positive hm K, gravity_einstein S.positive hm K, gravity_holds S.positive hm K⟩

end

end DimensionalUnification.Geometry.Expanding

#print axioms DimensionalUnification.Geometry.Expanding.einstein
#print axioms DimensionalUnification.Geometry.Expanding.every_crossing_reversible
#print axioms DimensionalUnification.Geometry.Expanding.heat_pos
#print axioms DimensionalUnification.Geometry.Expanding.gravity_holds
#print axioms DimensionalUnification.Geometry.Expanding.primes_hold
