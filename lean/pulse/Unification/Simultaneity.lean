import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relativity of Simultaneity and the Absence of a Free Central Clock

Formalization of Einstein's relativity of simultaneity from the Lorentz transformation
(Einstein 1905, *Zur Elektrodynamik bewegter Körper*, Annalen der Physik 322:891–921),
in 1+1 Minkowski space `ℝ²` (`c = 1`, signature `(-, +)`) and its 1+3 extension `Fin 4 → ℝ`
(signature `(-, +, +, +)` matching `Unification.Jacobson`), together with the nonexistence
of a frame-independent global central clock and the formulation of Einstein's light-signal
synchronisation as a supplied structure.

## Structure of the module
- **Setting**: 1+1 Minkowski events `Event := ℝ × ℝ`, subluminal velocities `Velocity`
  (`|v| < 1`), Lorentz factor `γ(v) = 1 / √(1 - v²)`, and Lorentz boosts
  `boost v (t, x) = (γ (t - v x), γ (x - v t))`.
- **Einstein 1905 derivation (`EinsteinBoostPostulates`)**: interval invariance, origin
  velocity `v`, and orientation postulates (Einstein 1905, §§2–3, Annalen der Physik 322:891)
  uniquely force the coordinate transformation to be `boost v`.
- **(F1) Interval invariance**: `boost v` preserves `-t² + x²`, the Minkowski inner product,
  and the separation interval between any two events.
- **(F2) Collinear boost group in 1+1**: the boosts along the single spatial axis
  form an abelian group under `u ⊕ v = (u + v) / (1 + u v)`, with identity
  `boost 0` and inverse `boost (-v)`.
- **(F3) Relativity of simultaneity**: any two events with `Δt = 0` and `Δx ≠ 0` satisfy
  `Δt' = -γ v Δx ≠ 0` for every `v ≠ 0`, their temporal order reverses across opposite boost
  signs, and no two distinct events are simultaneous in all inertial frames.
- **(F4) No central clock for free (`GlobalCentralClock`)**: there is no function
  `τ : ℝ × ℝ → ℝ` that is simultaneously boost-invariant and strictly increasing in `t` at
  fixed `x` (in fact, strict monotonicity fails along every single nonzero spatial line
  `x ≠ 0`).
- **(F5) Synchronisation as a supplied structure (`LightRoundTrip`, `SuppliedCentralClock`)**:
  Einstein's light-signal convention `t_B = t_A + (t_return - t_A) / 2` (Einstein 1905, §1,
  Annalen der Physik 322:891) reproduces `Δt = 0` in the chosen rest frame and fails by
  `-γ v Δx ≠ 0` in every boosted frame `v ≠ 0`. A central clock is a choice of frame plus a
  synchronising process.
- **1+3 Minkowski extension**: `boostX` acts along the fixed `x`-axis of
  `Event4 := Fin 4 → ℝ`. The results cover interval invariance, composition and
  inversion of those boosts, relativity of simultaneity for nonzero `Δx`, and
  the obstruction to a global central clock invariant under the `x`-boosts.
-/

namespace Unification.Simultaneity

/-! ### Setting: 1+1 Minkowski space, subluminal velocities, and Lorentz boosts -/

/-- An event `(t, x)` in 1+1 Minkowski space `ℝ²` with `c = 1`. -/
abbrev Event := ℝ × ℝ

/-- The 1+1 Minkowski quadratic interval `-t² + x²` (signature `(-, +)`, `c = 1`). -/
def interval (e : Event) : ℝ :=
  -(e.1 ^ 2) + e.2 ^ 2

/-- The 1+1 Minkowski bilinear form `-t₁ t₂ + x₁ x₂`. -/
def minkowskiInner (e₁ e₂ : Event) : ℝ :=
  -(e₁.1 * e₂.1) + e₁.2 * e₂.2

/-- The 1+1 Minkowski separation interval `-(t₂ - t₁)² + (x₂ - x₁)²` between two events. -/
def intervalDiff (e₁ e₂ : Event) : ℝ :=
  interval (e₂.1 - e₁.1, e₂.2 - e₁.2)

theorem interval_eq_inner (e : Event) : interval e = minkowskiInner e e := by
  unfold interval minkowskiInner
  ring

/-- A subluminal inertial boost velocity `v ∈ (-1, 1)` in units where `c = 1`
    (Einstein 1905, Annalen der Physik 322:891). -/
@[ext]
structure Velocity where
  /-- Coordinate velocity `v` in units of `c = 1`. -/
  val : ℝ
  /-- Subluminality condition `|v| < 1`. -/
  abs_lt_one : |val| < 1

namespace Velocity

theorem sq_lt_one (v : Velocity) : v.val ^ 2 < 1 := by
  have h := abs_lt.mp v.abs_lt_one
  nlinarith

theorem one_sub_sq_pos (v : Velocity) : 0 < 1 - v.val ^ 2 := by
  linarith [v.sq_lt_one]

theorem one_add_mul_pos (u v : Velocity) : 0 < 1 + u.val * v.val := by
  have hu := abs_lt.mp u.abs_lt_one
  have hv := abs_lt.mp v.abs_lt_one
  nlinarith

/-- Zero boost velocity (`v = 0`). -/
def zero : Velocity :=
  ⟨0, by norm_num⟩

/-- Opposite boost velocity (`-v`). -/
def neg (v : Velocity) : Velocity :=
  ⟨-v.val, by simpa [abs_neg] using v.abs_lt_one⟩

/-- Relativistic velocity addition `u ⊕ v = (u + v) / (1 + u v)`
    (Einstein 1905, §5, Annalen der Physik 322:891). -/
noncomputable def add (u v : Velocity) : Velocity where
  val := (u.val + v.val) / (1 + u.val * v.val)
  abs_lt_one := by
    have hden : 0 < 1 + u.val * v.val := one_add_mul_pos u v
    rw [abs_div, abs_of_pos hden, div_lt_one hden]
    have hdiff : 0 < (1 + u.val * v.val) ^ 2 - (u.val + v.val) ^ 2 := by
      have hfactor :
          (1 + u.val * v.val) ^ 2 - (u.val + v.val) ^ 2 =
            (1 - u.val ^ 2) * (1 - v.val ^ 2) := by ring
      rw [hfactor]
      exact mul_pos u.one_sub_sq_pos v.one_sub_sq_pos
    rw [abs_lt]
    constructor <;> nlinarith

@[simp] theorem zero_val : zero.val = 0 := rfl
@[simp] theorem neg_val (v : Velocity) : v.neg.val = -v.val := rfl
@[simp] theorem add_val (u v : Velocity) :
    (add u v).val = (u.val + v.val) / (1 + u.val * v.val) := rfl

theorem add_zero (v : Velocity) : add v zero = v := by
  ext
  simp

theorem zero_add (v : Velocity) : add zero v = v := by
  ext
  simp

theorem neg_neg (v : Velocity) : v.neg.neg = v := by
  ext
  simp

theorem add_neg_cancel (v : Velocity) : add v v.neg = zero := by
  ext
  simp

theorem neg_add_cancel (v : Velocity) : add v.neg v = zero := by
  ext
  simp

theorem add_comm (u v : Velocity) : add u v = add v u := by
  ext
  simp only [add_val]
  rw [_root_.add_comm u.val v.val, _root_.mul_comm u.val v.val]

theorem add_assoc (u v w : Velocity) : add (add u v) w = add u (add v w) := by
  ext
  simp only [add_val]
  have huv : 1 + u.val * v.val ≠ 0 := (one_add_mul_pos u v).ne'
  have hvw : 1 + v.val * w.val ≠ 0 := (one_add_mul_pos v w).ne'
  have huvw : 1 + u.val * v.val + (u.val + v.val) * w.val ≠ 0 := by
    have h1 := one_add_mul_pos (add u v) w
    simp only [add_val] at h1
    have h2 :
        (1 + (u.val + v.val) / (1 + u.val * v.val) * w.val) * (1 + u.val * v.val) =
          1 + u.val * v.val + (u.val + v.val) * w.val := by
      field_simp [huv]
    nlinarith [mul_pos h1 (one_add_mul_pos u v)]
  have huvw' : 1 + v.val * w.val + u.val * (v.val + w.val) ≠ 0 := by
    have heq :
        1 + v.val * w.val + u.val * (v.val + w.val) =
          1 + u.val * v.val + (u.val + v.val) * w.val := by ring
    rw [heq]
    exact huvw
  field_simp [huv, hvw, huvw, huvw']
  ring

end Velocity

/-- The Lorentz factor `γ(v) = 1 / √(1 - v²)` (Einstein 1905, §3, Annalen der Physik 322:891). -/
noncomputable def gamma (v : Velocity) : ℝ :=
  1 / Real.sqrt (1 - v.val ^ 2)

theorem gamma_pos (v : Velocity) : 0 < gamma v := by
  unfold gamma
  exact one_div_pos.mpr (Real.sqrt_pos.mpr v.one_sub_sq_pos)

theorem gamma_ne_zero (v : Velocity) : gamma v ≠ 0 :=
  (gamma_pos v).ne'

theorem gamma_ge_one (v : Velocity) : 1 ≤ gamma v := by
  unfold gamma
  have hpos : 0 < Real.sqrt (1 - v.val ^ 2) := Real.sqrt_pos.mpr v.one_sub_sq_pos
  have hle : Real.sqrt (1 - v.val ^ 2) ≤ 1 := by
    calc
      Real.sqrt (1 - v.val ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 := Real.sqrt_one
  exact (one_le_div hpos).mpr hle

theorem gamma_sq (v : Velocity) : gamma v ^ 2 = 1 / (1 - v.val ^ 2) := by
  unfold gamma
  rw [div_pow, one_pow, Real.sq_sqrt v.one_sub_sq_pos.le]

theorem gamma_sq_mul (v : Velocity) : gamma v ^ 2 * (1 - v.val ^ 2) = 1 := by
  rw [gamma_sq]
  have hne : 1 - v.val ^ 2 ≠ 0 := v.one_sub_sq_pos.ne'
  field_simp [hne]

theorem gamma_zero : gamma Velocity.zero = 1 := by
  unfold gamma
  simp

theorem gamma_neg (v : Velocity) : gamma v.neg = gamma v := by
  unfold gamma
  simp

/-- Lorentz factor composition identity under relativistic velocity addition:
    `γ(u ⊕ v) = γ(u) γ(v) (1 + u v)` (Einstein 1905, §5, Annalen der Physik 322:891). -/
theorem gamma_add (u v : Velocity) :
    gamma (Velocity.add u v) = gamma u * gamma v * (1 + u.val * v.val) := by
  have hden : 0 < 1 + u.val * v.val := Velocity.one_add_mul_pos u v
  have hu : 0 < 1 - u.val ^ 2 := u.one_sub_sq_pos
  have hv : 0 < 1 - v.val ^ 2 := v.one_sub_sq_pos
  have h1 :
      1 - (Velocity.add u v).val ^ 2 =
        ((1 - u.val ^ 2) * (1 - v.val ^ 2)) / (1 + u.val * v.val) ^ 2 := by
    simp only [Velocity.add_val]
    have hne : 1 + u.val * v.val ≠ 0 := hden.ne'
    field_simp [hne]
    ring
  unfold gamma
  rw [h1, Real.sqrt_div (mul_pos hu hv).le, Real.sqrt_mul hu.le, Real.sqrt_sq hden.le]
  have hsu : Real.sqrt (1 - u.val ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  have hsv : Real.sqrt (1 - v.val ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  field_simp [hsu, hsv, hden.ne']

/-- 1+1 Lorentz boost with velocity `v` (`|v| < 1`, `c = 1`):
    `t' = γ (t - v x)`, `x' = γ (x - v t)`
    (Einstein 1905, §3, Annalen der Physik 322:891). -/
noncomputable def boost (v : Velocity) (e : Event) : Event :=
  (gamma v * (e.1 - v.val * e.2), gamma v * (e.2 - v.val * e.1))

/-! ### Derivation of the Lorentz boost from Einstein's 1905 postulates -/

/-- Einstein's 1905 postulates for a linear coordinate transformation between two inertial
    frames in 1+1 Minkowski space moving at relative velocity `v`
    (Einstein 1905, §§2–3, Annalen der Physik 322:891). -/
structure EinsteinBoostPostulates (v : Velocity) where
  /-- Matrix entries of the linear frame transformation `(t, x) ↦ (a t + b x, c t + d x)`. -/
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  /-- Principle of relativity and constancy of the speed of light (`c = 1`):
      the spacetime interval `-t² + x²` is preserved between inertial frames
      (Einstein 1905, §§2–3, Annalen der Physik 322:891). -/
  interval_invariance :
    ∀ t x : ℝ, -((a * t + b * x) ^ 2) + (c * t + d * x) ^ 2 = -(t ^ 2) + x ^ 2
  /-- Relative frame velocity `v`: the primed spatial origin `x' = 0` moves along `x = v t`
      in the unprimed frame (Einstein 1905, §3, Annalen der Physik 322:891). -/
  origin_velocity : ∀ t : ℝ, c * t + d * (v.val * t) = 0
  /-- Orthochronous time orientation (`∂t'/∂t > 0`). -/
  orthochronous : 0 < a
  /-- Preserved spatial orientation (`∂x'/∂x > 0`). -/
  space_oriented : 0 < d

/-- Apply the linear transformation packaged in `EinsteinBoostPostulates`. -/
def EinsteinBoostPostulates.apply {v : Velocity} (P : EinsteinBoostPostulates v) (e : Event) :
    Event :=
  (P.a * e.1 + P.b * e.2, P.c * e.1 + P.d * e.2)

/-- Genuine derivation from Einstein's 1905 postulates: any linear orthochronous,
    space-oriented transformation preserving `-t² + x²` whose spatial origin moves at
    velocity `v` must be the exact Lorentz boost `boost v`
    (Einstein 1905, §3, Annalen der Physik 322:891). -/
theorem einstein_postulates_force_lorentz_boost (v : Velocity) (P : EinsteinBoostPostulates v)
    (e : Event) : P.apply e = boost v e := by
  have h10 := P.interval_invariance 1 0
  have h01 := P.interval_invariance 0 1
  have h11 := P.interval_invariance 1 1
  have horig := P.origin_velocity 1
  have hac : P.a ^ 2 - P.c ^ 2 = 1 := by linarith
  have hdb : P.d ^ 2 - P.b ^ 2 = 1 := by linarith
  have hcross : P.a * P.b = P.c * P.d := by nlinarith
  have hc_eq : P.c = -P.d * v.val := by linarith
  have hdsq : P.d ^ 2 = P.a ^ 2 := by
    calc
      P.d ^ 2 = P.d ^ 2 * (P.a ^ 2 - P.c ^ 2) := by rw [hac, mul_one]
      _ = P.a ^ 2 * P.d ^ 2 - (P.c * P.d) ^ 2 := by ring
      _ = P.a ^ 2 * P.d ^ 2 - (P.a * P.b) ^ 2 := by rw [hcross]
      _ = P.a ^ 2 * (P.d ^ 2 - P.b ^ 2) := by ring
      _ = P.a ^ 2 := by rw [hdb, mul_one]
  have hd_eq_a : P.d = P.a := by
    have hsq : (P.d - P.a) * (P.d + P.a) = 0 := by nlinarith
    rcases mul_eq_zero.mp hsq with h | h
    · linarith
    · linarith [P.orthochronous, P.space_oriented]
  have ha_sq : P.a ^ 2 * (1 - v.val ^ 2) = 1 := by
    have hc' : P.c = -P.a * v.val := by rw [hc_eq, hd_eq_a]
    calc
      P.a ^ 2 * (1 - v.val ^ 2) = P.a ^ 2 - (-P.a * v.val) ^ 2 := by ring
      _ = P.a ^ 2 - P.c ^ 2 := by rw [hc']
      _ = 1 := hac
  have ha_eq_gamma : P.a = gamma v := by
    have hsq_eq : P.a ^ 2 = gamma v ^ 2 := by
      have hne : 1 - v.val ^ 2 ≠ 0 := v.one_sub_sq_pos.ne'
      have hg := gamma_sq_mul v
      apply mul_right_cancel₀ hne
      linarith
    have hdiff : (P.a - gamma v) * (P.a + gamma v) = 0 := by nlinarith
    rcases mul_eq_zero.mp hdiff with h | h
    · linarith
    · linarith [P.orthochronous, gamma_pos v]
  have hd_eq_gamma : P.d = gamma v := by rw [hd_eq_a, ha_eq_gamma]
  have hc_eq_gamma : P.c = -(gamma v * v.val) := by
    rw [hc_eq, hd_eq_gamma]
    ring
  have hb_eq_gamma : P.b = -(gamma v * v.val) := by
    apply mul_left_cancel₀ (gamma_ne_zero v)
    calc
      gamma v * P.b = P.a * P.b := by rw [ha_eq_gamma]
      _ = P.c * P.d := hcross
      _ = -(gamma v * v.val) * gamma v := by rw [hc_eq_gamma, hd_eq_gamma]
      _ = gamma v * -(gamma v * v.val) := by ring
  ext
  · simp only [EinsteinBoostPostulates.apply, boost, ha_eq_gamma, hb_eq_gamma]
    ring
  · simp only [EinsteinBoostPostulates.apply, boost, hc_eq_gamma, hd_eq_gamma]
    ring

/-! ### (F1) Boosts preserve the Minkowski interval -/

/-- (F1) Lorentz boosts preserve the 1+1 Minkowski interval `-t'² + x'² = -t² + x²`
    (Einstein 1905, §3, Annalen der Physik 322:891). -/
theorem boost_preserves_interval (v : Velocity) (e : Event) :
    interval (boost v e) = interval e := by
  unfold interval boost
  have hg := gamma_sq_mul v
  calc
    -((gamma v * (e.1 - v.val * e.2)) ^ 2) + (gamma v * (e.2 - v.val * e.1)) ^ 2
      = (gamma v ^ 2 * (1 - v.val ^ 2)) * (-(e.1 ^ 2) + e.2 ^ 2) := by ring
    _ = 1 * (-(e.1 ^ 2) + e.2 ^ 2) := by rw [hg]
    _ = -(e.1 ^ 2) + e.2 ^ 2 := one_mul _

/-- (F1, explicit coordinate form) `-t'² + x'² = -t² + x²` for `(t', x') = boost v (t, x)`. -/
theorem boost_preserves_interval_coords (v : Velocity) (t x : ℝ) :
    -((boost v (t, x)).1 ^ 2) + (boost v (t, x)).2 ^ 2 = -(t ^ 2) + x ^ 2 :=
  boost_preserves_interval v (t, x)

/-- (F1, bilinear form) Lorentz boosts preserve the 1+1 Minkowski inner product. -/
theorem boost_preserves_inner (v : Velocity) (e₁ e₂ : Event) :
    minkowskiInner (boost v e₁) (boost v e₂) = minkowskiInner e₁ e₂ := by
  unfold minkowskiInner boost
  have hg := gamma_sq_mul v
  calc
    -(gamma v * (e₁.1 - v.val * e₁.2) * (gamma v * (e₂.1 - v.val * e₂.2))) +
        gamma v * (e₁.2 - v.val * e₁.1) * (gamma v * (e₂.2 - v.val * e₂.1))
      = (gamma v ^ 2 * (1 - v.val ^ 2)) * (-(e₁.1 * e₂.1) + e₁.2 * e₂.2) := by ring
    _ = 1 * (-(e₁.1 * e₂.1) + e₁.2 * e₂.2) := by rw [hg]
    _ = -(e₁.1 * e₂.1) + e₁.2 * e₂.2 := one_mul _

/-- (F1, separation form) Lorentz boosts preserve the separation interval between any two events. -/
theorem boost_preserves_intervalDiff (v : Velocity) (e₁ e₂ : Event) :
    intervalDiff (boost v e₁) (boost v e₂) = intervalDiff e₁ e₂ := by
  unfold intervalDiff interval boost
  have hg := gamma_sq_mul v
  calc
    -((gamma v * (e₂.1 - v.val * e₂.2) - gamma v * (e₁.1 - v.val * e₁.2)) ^ 2) +
        (gamma v * (e₂.2 - v.val * e₂.1) - gamma v * (e₁.2 - v.val * e₁.1)) ^ 2
      = (gamma v ^ 2 * (1 - v.val ^ 2)) *
          (-((e₂.1 - e₁.1) ^ 2) + (e₂.2 - e₁.2) ^ 2) := by ring
    _ = 1 * (-((e₂.1 - e₁.1) ^ 2) + (e₂.2 - e₁.2) ^ 2) := by rw [hg]
    _ = -((e₂.1 - e₁.1) ^ 2) + (e₂.2 - e₁.2) ^ 2 := one_mul _

/-! ### (F2) Group structure of 1+1 Lorentz boosts -/

/-- (F2, identity) The zero-velocity boost is the identity map. -/
theorem boost_zero (e : Event) : boost Velocity.zero e = e := by
  ext <;> simp [boost, gamma_zero]

/-- (F2, composition & relativistic velocity addition) Composing `boost u` after `boost v`
    yields `boost (Velocity.add u v)` where `(Velocity.add u v).val = (u + v) / (1 + u v)`
    (Einstein 1905, §5, Annalen der Physik 322:891). -/
theorem boost_comp (u v : Velocity) (e : Event) :
    boost u (boost v e) = boost (Velocity.add u v) e := by
  have hg := gamma_add u v
  have hden : 1 + u.val * v.val ≠ 0 := (Velocity.one_add_mul_pos u v).ne'
  have hmul : (1 + u.val * v.val) * (Velocity.add u v).val = u.val + v.val := by
    simp only [Velocity.add_val]
    exact mul_div_cancel₀ (u.val + v.val) hden
  ext
  · simp only [boost]
    rw [hg]
    calc
      gamma u * (gamma v * (e.1 - v.val * e.2) - u.val * (gamma v * (e.2 - v.val * e.1)))
        = gamma u * gamma v * ((1 + u.val * v.val) * e.1 - (u.val + v.val) * e.2) := by ring
      _ = gamma u * gamma v *
            ((1 + u.val * v.val) * e.1 - ((1 + u.val * v.val) * (Velocity.add u v).val) * e.2) := by
            rw [hmul]
      _ = gamma u * gamma v * (1 + u.val * v.val) * (e.1 - (Velocity.add u v).val * e.2) := by ring
  · simp only [boost]
    rw [hg]
    calc
      gamma u * (gamma v * (e.2 - v.val * e.1) - u.val * (gamma v * (e.1 - v.val * e.2)))
        = gamma u * gamma v * ((1 + u.val * v.val) * e.2 - (u.val + v.val) * e.1) := by ring
      _ = gamma u * gamma v *
            ((1 + u.val * v.val) * e.2 - ((1 + u.val * v.val) * (Velocity.add u v).val) * e.1) := by
            rw [hmul]
      _ = gamma u * gamma v * (1 + u.val * v.val) * (e.2 - (Velocity.add u v).val * e.1) := by ring

/-- (F2, left inverse) Boosting by `v` and then by `-v` recovers the original event. -/
theorem boost_inv_left (v : Velocity) (e : Event) :
    boost v.neg (boost v e) = e := by
  rw [boost_comp, Velocity.neg_add_cancel, boost_zero]

/-- (F2, right inverse) Boosting by `-v` and then by `v` recovers the original event. -/
theorem boost_inv_right (v : Velocity) (e : Event) :
    boost v (boost v.neg e) = e := by
  rw [boost_comp, Velocity.add_neg_cancel, boost_zero]

/-- (F2, commutativity) Collinear 1+1 Lorentz boosts commute. -/
theorem boost_comm (u v : Velocity) (e : Event) :
    boost u (boost v e) = boost v (boost u e) := by
  rw [boost_comp, Velocity.add_comm, ← boost_comp]

/-- (F2, bijectivity) Every Lorentz boost is a bijection on 1+1 Minkowski space. -/
theorem boost_bijective (v : Velocity) : Function.Bijective (boost v) := by
  refine ⟨fun e₁ e₂ h => ?_, fun e => ⟨boost v.neg e, boost_inv_right v e⟩⟩
  have h' := congrArg (boost v.neg) h
  simpa [boost_inv_left] using h'

/-! ### (F3) Relativity of simultaneity -/

/-- Exact coordinate time separation between two events after a Lorentz boost of velocity `v`. -/
theorem boost_time_diff (v : Velocity) (e₁ e₂ : Event) :
    (boost v e₂).1 - (boost v e₁).1 =
      gamma v * ((e₂.1 - e₁.1) - v.val * (e₂.2 - e₁.2)) := by
  simp only [boost]
  ring

/-- (F3, quantitative formula) If two events are simultaneous in the rest frame (`Δt = 0`),
    their time separation in the frame boosted by `v` is `Δt' = -γ(v) v Δx`
    (Einstein 1905, §2–§3, Annalen der Physik 322:891). -/
theorem relativity_of_simultaneity_eq (v : Velocity) {e₁ e₂ : Event}
    (hdt : e₂.1 - e₁.1 = 0) :
    (boost v e₂).1 - (boost v e₁).1 = -(gamma v) * v.val * (e₂.2 - e₁.2) := by
  rw [boost_time_diff, hdt]
  ring

/-- (F3, non-simultaneity) Two events simultaneous in the rest frame (`Δt = 0`) and spatially
    separated (`Δx ≠ 0`) have nonzero time separation `Δt' ≠ 0` in every boosted frame
    `v ≠ 0` (Einstein 1905, §2–§3, Annalen der Physik 322:891). -/
theorem relativity_of_simultaneity (v : Velocity) (hv : v.val ≠ 0) {e₁ e₂ : Event}
    (hdt : e₂.1 - e₁.1 = 0) (hdx : e₂.2 - e₁.2 ≠ 0) :
    (boost v e₂).1 - (boost v e₁).1 ≠ 0 := by
  rw [relativity_of_simultaneity_eq v hdt]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (gamma_ne_zero v)) hv) hdx

/-- (F3, order reversal) For any two rest-frame simultaneous events with `x₁ < x₂`, there
    exists a boost in which `e₂` precedes `e₁` and a boost in which `e₁` precedes `e₂`
    (Einstein 1905, Annalen der Physik 322:891). -/
theorem simultaneous_order_flips {e₁ e₂ : Event} (hdt : e₁.1 = e₂.1) (hdx : e₁.2 < e₂.2) :
    (∃ v : Velocity, (boost v e₂).1 < (boost v e₁).1) ∧
    (∃ v : Velocity, (boost v e₁).1 < (boost v e₂).1) := by
  have hdt0 : e₂.1 - e₁.1 = 0 := sub_eq_zero.mpr hdt.symm
  have hdxpos : 0 < e₂.2 - e₁.2 := sub_pos.mpr hdx
  let vpos : Velocity := ⟨1 / 2, by norm_num⟩
  let vneg : Velocity := ⟨-(1 / 2), by norm_num⟩
  constructor
  · refine ⟨vpos, ?_⟩
    have hdiff := relativity_of_simultaneity_eq vpos hdt0
    have hg : 0 < gamma vpos := gamma_pos vpos
    have hv : (0 : ℝ) < vpos.val := by norm_num [vpos]
    have hlt : (boost vpos e₂).1 - (boost vpos e₁).1 < 0 := by
      rw [hdiff]
      nlinarith [mul_pos hg hv]
    linarith
  · refine ⟨vneg, ?_⟩
    have hdiff := relativity_of_simultaneity_eq vneg hdt0
    have hg : 0 < gamma vneg := gamma_pos vneg
    have hv : vneg.val < 0 := by norm_num [vneg]
    have hgt : 0 < (boost vneg e₂).1 - (boost vneg e₁).1 := by
      rw [hdiff]
      nlinarith [mul_neg_of_pos_of_neg hg hv]
    linarith

/-- (F3, frame-independent simultaneity collapses to event identity) Two events are
    simultaneous in every inertial frame if and only if they are the very same event
    (Einstein 1905, Annalen der Physik 322:891). -/
theorem simultaneous_all_frames_iff_eq (e₁ e₂ : Event) :
    (∀ v : Velocity, (boost v e₁).1 = (boost v e₂).1) ↔ e₁ = e₂ := by
  constructor
  · intro hall
    have h0 : e₁.1 = e₂.1 := by
      simpa [boost_zero] using hall Velocity.zero
    have hdt0 : e₂.1 - e₁.1 = 0 := sub_eq_zero.mpr h0.symm
    let vhalf : Velocity := ⟨1 / 2, by norm_num⟩
    have hhalf : (boost vhalf e₂).1 - (boost vhalf e₁).1 = 0 :=
      sub_eq_zero.mpr (hall vhalf).symm
    have hdx : e₂.2 - e₁.2 = 0 := by
      by_contra hne
      exact relativity_of_simultaneity vhalf (by norm_num [vhalf]) hdt0 hne hhalf
    ext
    · exact h0
    · linarith
  · rintro rfl v
    rfl

/-- (F3, corollary) Spatially separated events (`Δx ≠ 0`) cannot be simultaneous in every
    inertial frame (Einstein 1905, Annalen der Physik 322:891). -/
theorem no_universal_simultaneity {e₁ e₂ : Event} (hdx : e₂.2 - e₁.2 ≠ 0) :
    ¬ (∀ v : Velocity, (boost v e₂).1 - (boost v e₁).1 = 0) := by
  intro hall
  have hsame : ∀ v : Velocity, (boost v e₁).1 = (boost v e₂).1 := fun v =>
    (sub_eq_zero.mp (hall v)).symm
  have heq : e₁ = e₂ := (simultaneous_all_frames_iff_eq e₁ e₂).mp hsame
  exact hdx (by simp [heq])

/-! ### (F4) No central clock for free -/

/-- A hypothetical frame-independent global central clock `τ : ℝ² → ℝ`:
    (a) invariant under every Lorentz boost, and
    (b) strictly increasing in coordinate time `t` at fixed spatial position `x`
    (cf. Einstein 1905, §§1–3, Annalen der Physik 322:891; connects to the Clock Theorem
    thesis that a global clock is never free under independent frame symmetries). -/
structure GlobalCentralClock where
  /-- The candidate global clock readout on events `(t, x) ∈ ℝ²`. -/
  time : Event → ℝ
  /-- (a) Boost invariance: `τ ∘ boost v = τ` for every subluminal velocity `v`. -/
  boost_invariant : ∀ v : Velocity, ∀ e : Event, time (boost v e) = time e
  /-- (b) Temporal ordering within the frame: strictly increasing in `t` at fixed `x`. -/
  time_orders_frame : ∀ x t₁ t₂ : ℝ, t₁ < t₂ → time (t₁, x) < time (t₂, x)

/-- Concrete Pythagorean boost `v = 3/5`, giving exact rational Lorentz factor `γ = 5/4`. -/
private noncomputable def vThreeFifths : Velocity :=
  ⟨3 / 5, by norm_num⟩

private theorem gamma_vThreeFifths : gamma vThreeFifths = 5 / 4 := by
  unfold gamma vThreeFifths
  have h1 : (1 : ℝ) - (3 / 5 : ℝ) ^ 2 = (4 / 5 : ℝ) ^ 2 := by norm_num
  rw [h1, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 5)]
  norm_num

private theorem boost_vThreeFifths_on_axis (s : ℝ) :
    boost vThreeFifths (0, 4 / 5 * s) = (-(3 / 5) * s, s) := by
  rw [boost, gamma_vThreeFifths]
  ext <;> simp only [vThreeFifths] <;> ring

private theorem boost_neg_vThreeFifths_on_axis (s : ℝ) :
    boost vThreeFifths.neg (0, 4 / 5 * s) = (3 / 5 * s, s) := by
  rw [boost, gamma_neg, gamma_vThreeFifths, Velocity.neg_val]
  ext <;> simp only [vThreeFifths] <;> ring

/-- (F4, sharp localized form) No boost-invariant function `τ : ℝ² → ℝ` can even be strictly
    increasing in `t` along a single nonzero spatial line `x ≠ 0`. Geometrically, the
    spacelike hyperbola `-t² + x² = (4/5 x)²` intersects the vertical line at `x` in both
    `(-3/5 |x|, x)` and `(+3/5 |x|, x)`, which lie in the same boost orbit
    (Einstein 1905, Annalen der Physik 322:891). -/
theorem no_central_clock_at_nonzero_x {τ : Event → ℝ}
    (hinv : ∀ v : Velocity, ∀ e : Event, τ (boost v e) = τ e)
    {x : ℝ} (hx : x ≠ 0) :
    ¬ (∀ t₁ t₂ : ℝ, t₁ < t₂ → τ (t₁, x) < τ (t₂, x)) := by
  intro hmono
  have heq : τ (-(3 / 5) * x, x) = τ (3 / 5 * x, x) := by
    calc
      τ (-(3 / 5) * x, x) = τ (boost vThreeFifths (0, 4 / 5 * x)) := by
        rw [boost_vThreeFifths_on_axis]
      _ = τ (0, 4 / 5 * x) := hinv vThreeFifths (0, 4 / 5 * x)
      _ = τ (boost vThreeFifths.neg (0, 4 / 5 * x)) := (hinv vThreeFifths.neg (0, 4 / 5 * x)).symm
      _ = τ (3 / 5 * x, x) := by rw [boost_neg_vThreeFifths_on_axis]
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hlt : 3 / 5 * x < -(3 / 5) * x := by linarith
    exact (ne_of_lt (hmono _ _ hlt)) heq.symm
  · have hlt : -(3 / 5) * x < 3 / 5 * x := by linarith
    exact (ne_of_lt (hmono _ _ hlt)) heq

/-- (F4) No central clock for free: there is no function `τ : ℝ × ℝ → ℝ` that is
    (a) invariant under every Lorentz boost and (b) strictly increasing in `t` at fixed `x`
    (Einstein 1905, Annalen der Physik 322:891). -/
theorem not_exists_central_clock :
    ¬ ∃ τ : Event → ℝ,
        (∀ v : Velocity, ∀ e : Event, τ (boost v e) = τ e) ∧
        (∀ x t₁ t₂ : ℝ, t₁ < t₂ → τ (t₁, x) < τ (t₂, x)) := by
  rintro ⟨τ, hinv, hmono⟩
  exact no_central_clock_at_nonzero_x hinv (one_ne_zero : (1 : ℝ) ≠ 0) (hmono 1)

/-- (F4, structure form) `GlobalCentralClock` is empty: Lorentz invariance precludes a free
    frame-independent central clock. -/
theorem no_central_clock : IsEmpty GlobalCentralClock :=
  ⟨fun C => not_exists_central_clock ⟨C.time, C.boost_invariant, C.time_orders_frame⟩⟩

/-! ### (F5) Synchronisation as a supplied structure (Einstein 1905 §1) -/

/-- Einstein's light-signal midpoint time `t_A + (t_return - t_A) / 2` assigned to the
    reflection event at clock `B` (Einstein 1905, §1, Annalen der Physik 322:891). -/
noncomputable def einsteinSyncTime (t_A t_return : ℝ) : ℝ :=
  t_A + (t_return - t_A) / 2

/-- A light-signal round trip between two clocks stationary at `x_A` and `x_B` in a chosen
    inertial frame, satisfying the constancy of the speed of light (`c = 1`) along both
    legs (Einstein 1905, §§1–2, Annalen der Physik 322:891). -/
structure LightRoundTrip where
  /-- Spatial position of clock `A` in the chosen inertial frame. -/
  x_A : ℝ
  /-- Spatial position of clock `B` in the chosen inertial frame. -/
  x_B : ℝ
  /-- Coordinate time of light emission from `A`. -/
  t_A : ℝ
  /-- Coordinate time of reflection at `B`. -/
  t_reflect : ℝ
  /-- Coordinate time of light return to `A`. -/
  t_return : ℝ
  /-- Constancy of the speed of light (`c = 1`, Einstein 1905, §2, Annalen der Physik 322:891):
      the outbound light ray from `(t_A, x_A)` to `(t_reflect, x_B)` is null. -/
  outbound_null : intervalDiff (t_A, x_A) (t_reflect, x_B) = 0
  /-- Causal (future-directed) propagation of the outbound signal. -/
  outbound_future : t_A ≤ t_reflect
  /-- Constancy of the speed of light (`c = 1`, Einstein 1905, §2, Annalen der Physik 322:891):
      the reflected light ray from `(t_reflect, x_B)` back to `(t_return, x_A)` is null. -/
  inbound_null : intervalDiff (t_reflect, x_B) (t_return, x_A) = 0
  /-- Causal (future-directed) propagation of the return signal. -/
  inbound_future : t_reflect ≤ t_return

namespace LightRoundTrip

/-- Emission event at clock `A`. -/
def emitEvent (rt : LightRoundTrip) : Event :=
  (rt.t_A, rt.x_A)

/-- Reflection event at clock `B`. -/
def reflectEvent (rt : LightRoundTrip) : Event :=
  (rt.t_reflect, rt.x_B)

/-- Return event at clock `A`. -/
def returnEvent (rt : LightRoundTrip) : Event :=
  (rt.t_return, rt.x_A)

/-- Event on clock `A`'s worldline at the Einstein-synchronised midpoint time
    `t_A + (t_return - t_A) / 2` (Einstein 1905, §1, Annalen der Physik 322:891). -/
noncomputable def syncEventA (rt : LightRoundTrip) : Event :=
  (einsteinSyncTime rt.t_A rt.t_return, rt.x_A)

/-- From null propagation and future-directedness, the outbound leg takes time `|x_B - x_A|`. -/
theorem outbound_duration (rt : LightRoundTrip) :
    rt.t_reflect - rt.t_A = |rt.x_B - rt.x_A| := by
  have hnull : -((rt.t_reflect - rt.t_A) ^ 2) + (rt.x_B - rt.x_A) ^ 2 = 0 := rt.outbound_null
  have hsq : (rt.t_reflect - rt.t_A) ^ 2 = |rt.x_B - rt.x_A| ^ 2 := by
    rw [sq_abs]
    linarith
  have hnonneg : 0 ≤ rt.t_reflect - rt.t_A := sub_nonneg.mpr rt.outbound_future
  have habs_nonneg : 0 ≤ |rt.x_B - rt.x_A| := abs_nonneg _
  have hfac :
      (rt.t_reflect - rt.t_A - |rt.x_B - rt.x_A|) *
        (rt.t_reflect - rt.t_A + |rt.x_B - rt.x_A|) = 0 := by nlinarith
  rcases mul_eq_zero.mp hfac with h | h <;> linarith

/-- From null propagation and future-directedness, the return leg takes time `|x_B - x_A|`. -/
theorem inbound_duration (rt : LightRoundTrip) :
    rt.t_return - rt.t_reflect = |rt.x_B - rt.x_A| := by
  have hnull : -((rt.t_return - rt.t_reflect) ^ 2) + (rt.x_A - rt.x_B) ^ 2 = 0 := rt.inbound_null
  have hsq : (rt.t_return - rt.t_reflect) ^ 2 = |rt.x_B - rt.x_A| ^ 2 := by
    rw [sq_abs]
    linarith [show (rt.x_A - rt.x_B) ^ 2 = (rt.x_B - rt.x_A) ^ 2 by ring]
  have hnonneg : 0 ≤ rt.t_return - rt.t_reflect := sub_nonneg.mpr rt.inbound_future
  have habs_nonneg : 0 ≤ |rt.x_B - rt.x_A| := abs_nonneg _
  have hfac :
      (rt.t_return - rt.t_reflect - |rt.x_B - rt.x_A|) *
        (rt.t_return - rt.t_reflect + |rt.x_B - rt.x_A|) = 0 := by nlinarith
  rcases mul_eq_zero.mp hfac with h | h <;> linarith

/-- (F5, chosen frame) Einstein's light-signal convention `t_B = t_A + (t_return - t_A) / 2`
    reproduces coordinate simultaneity `Δt = 0` in the chosen inertial frame
    (Einstein 1905, §1, Annalen der Physik 322:891). -/
theorem einsteinSync_reproduces_dt_zero (rt : LightRoundTrip) :
    rt.reflectEvent.1 - rt.syncEventA.1 = 0 := by
  simp only [reflectEvent, syncEventA, einsteinSyncTime]
  linarith [rt.outbound_duration, rt.inbound_duration]

/-- (F5, boosted frame via F3) For spatially separated clocks (`x_B ≠ x_A`), the pair of
    events synchronised by Einstein's light-signal convention in the chosen frame is NOT
    simultaneous (`Δt' ≠ 0`) in any boosted frame `v ≠ 0`
    (Einstein 1905, §§1–3, Annalen der Physik 322:891). -/
theorem einsteinSync_fails_in_boosted_frame (rt : LightRoundTrip)
    (v : Velocity) (hv : v.val ≠ 0) (hsep : rt.x_B ≠ rt.x_A) :
    (boost v rt.reflectEvent).1 - (boost v rt.syncEventA).1 ≠ 0 := by
  have hdt : rt.reflectEvent.1 - rt.syncEventA.1 = 0 := rt.einsteinSync_reproduces_dt_zero
  have hdx : rt.reflectEvent.2 - rt.syncEventA.2 ≠ 0 := sub_ne_zero.mpr hsep
  exact relativity_of_simultaneity v hv hdt hdx

/-- (F5, moving-rod / midpoint discrepancy in a boosted frame) Even though the boosted light
    signals remain null (by F1), the reflection time `t'_reflect` in the boosted frame
    differs from the boosted emission/return midpoint `(t'_A + t'_return) / 2` by exactly
    `-γ(v) v (x_B - x_A)` (Einstein 1905, §2, Annalen der Physik 322:891). -/
theorem boosted_midpoint_mismatch (rt : LightRoundTrip) (v : Velocity) :
    (boost v rt.reflectEvent).1 -
        einsteinSyncTime (boost v rt.emitEvent).1 (boost v rt.returnEvent).1 =
      -(gamma v) * v.val * (rt.x_B - rt.x_A) := by
  have hmid : rt.t_reflect = einsteinSyncTime rt.t_A rt.t_return :=
    sub_eq_zero.mp rt.einsteinSync_reproduces_dt_zero
  simp only [reflectEvent, emitEvent, returnEvent, boost, einsteinSyncTime] at hmid ⊢
  rw [hmid]
  ring

/-- The boosted outbound and return light legs remain null in every inertial frame (by F1). -/
theorem boosted_legs_remain_null (rt : LightRoundTrip) (v : Velocity) :
    intervalDiff (boost v rt.emitEvent) (boost v rt.reflectEvent) = 0 ∧
    intervalDiff (boost v rt.reflectEvent) (boost v rt.returnEvent) = 0 := by
  constructor
  · rw [boost_preserves_intervalDiff]
    exact rt.outbound_null
  · rw [boost_preserves_intervalDiff]
    exact rt.inbound_null

end LightRoundTrip

/-- A central clock is a choice of frame plus a synchronising process
    (Einstein 1905, Annalen der Physik 322:891).

    By (F4) (`no_central_clock`), no Lorentz-invariant global clock exists for free;
    supplying a central clock therefore requires breaking boost symmetry by choosing a
    distinguished inertial frame `frame : Velocity` together with a clock zero-point
    `originOffset` synced across space by Einstein's light-signal convention in that frame. -/
structure SuppliedCentralClock where
  /-- The chosen inertial rest frame of the central clock, specified by its boost velocity
      relative to the reference coordinates. -/
  frame : Velocity
  /-- Synchronised clock zero-point offset in the chosen frame. -/
  originOffset : ℝ := 0

namespace SuppliedCentralClock

/-- Clock reading assigned to an event `e` by the supplied central clock `C`:
    the Einstein-synchronised coordinate time in frame `C.frame`, shifted by `C.originOffset`. -/
noncomputable def time (C : SuppliedCentralClock) (e : Event) : ℝ :=
  (boost C.frame e).1 + C.originOffset

/-- A supplied central clock strictly orders time along every stationary worldline in its
    own chosen frame `C.frame`. -/
theorem time_orders_own_frame (C : SuppliedCentralClock) (x' t₁' t₂' : ℝ) (hlt : t₁' < t₂') :
    C.time (boost C.frame.neg (t₁', x')) < C.time (boost C.frame.neg (t₂', x')) := by
  unfold time
  rw [boost_inv_right, boost_inv_right]
  linarith

/-- A supplied central clock agrees with Einstein's light-signal synchronisation for every
    light round trip conducted by clocks stationary in its chosen frame `C.frame`. -/
theorem agrees_with_einsteinSync (C : SuppliedCentralClock) (rt : LightRoundTrip) :
    C.time (boost C.frame.neg rt.reflectEvent) = C.time (boost C.frame.neg rt.syncEventA) := by
  unfold time
  rw [boost_inv_right, boost_inv_right]
  have hdt := rt.einsteinSync_reproduces_dt_zero
  linarith

/-- No supplied central clock is boost-invariant: every nonzero boost `v ≠ 0` changes its
    time assignment on some event (reflecting (F4): supplying a clock breaks boost symmetry). -/
theorem not_boost_invariant (C : SuppliedCentralClock) (v : Velocity) (hv : v.val ≠ 0) :
    ∃ e : Event, C.time (boost v e) ≠ C.time e := by
  refine ⟨boost C.frame.neg (0, 1), ?_⟩
  unfold time
  intro heq
  have h1 : (boost C.frame (boost v (boost C.frame.neg (0, 1)))).1 =
      (boost C.frame (boost C.frame.neg (0, 1))).1 := by linarith
  rw [boost_inv_right, boost_comm C.frame v, boost_inv_right] at h1
  have h2 : (boost v (0, 1)).1 = -(gamma v) * v.val := by
    simp only [boost]
    ring
  rw [h2] at h1
  exact mul_ne_zero (neg_ne_zero.mpr (gamma_ne_zero v)) hv h1

/-- Two supplied central clocks associated with distinct inertial frames (`C₁.frame ≠ C₂.frame`)
    necessarily disagree on simultaneity: there exist events simultaneous for `C₁` that are
    not simultaneous for `C₂` (Einstein 1905, Annalen der Physik 322:891). -/
theorem disagree_on_simultaneity (C₁ C₂ : SuppliedCentralClock) (hne : C₁.frame ≠ C₂.frame) :
    ∃ e₁ e₂ : Event, C₁.time e₁ = C₁.time e₂ ∧ C₂.time e₁ ≠ C₂.time e₂ := by
  refine ⟨boost C₁.frame.neg (0, 0), boost C₁.frame.neg (0, 1), ?_, ?_⟩
  · unfold time
    rw [boost_inv_right, boost_inv_right]
  · unfold time
    intro heq
    have h1 :
        (boost C₂.frame (boost C₁.frame.neg (0, 1))).1 -
          (boost C₂.frame (boost C₁.frame.neg (0, 0))).1 = 0 := by linarith
    rw [boost_comp, boost_comp] at h1
    have hrel_ne : (Velocity.add C₂.frame C₁.frame.neg).val ≠ 0 := by
      intro hzero
      have hden : 1 + C₂.frame.val * (-C₁.frame.val) ≠ 0 :=
        (Velocity.one_add_mul_pos C₂.frame C₁.frame.neg).ne'
      simp only [Velocity.add_val, Velocity.neg_val] at hzero
      have hnum : C₂.frame.val + -C₁.frame.val = 0 := (div_eq_zero_iff.mp hzero).resolve_right hden
      exact hne (Velocity.ext (by linarith))
    exact relativity_of_simultaneity (Velocity.add C₂.frame C₁.frame.neg) hrel_ne
      (by norm_num : (0 : ℝ) - 0 = 0) (by norm_num : (1 : ℝ) - 0 ≠ 0) h1

end SuppliedCentralClock

/-! ### Extension to 1+3 Minkowski space (`Fin 4 → ℝ`) -/

/-- An event `(t, x, y, z)` in 1+3 Minkowski space `Fin 4 → ℝ` (`c = 1`, signature `(-,+,+,+)`). -/
abbrev Event4 := Fin 4 → ℝ

/-- The 1+3 Minkowski quadratic interval `-t² + x² + y² + z²`, matching the
    `(-, +, +, +)` signature of `Unification.Jacobson`. -/
def interval4 (e : Event4) : ℝ :=
  -(e 0 ^ 2) + e 1 ^ 2 + e 2 ^ 2 + e 3 ^ 2

/-- 1+3 Lorentz boost along the `x`-axis with velocity `v` (`|v| < 1`, `c = 1`),
    leaving transverse coordinates `(y, z)` invariant
    (Einstein 1905, §3, Annalen der Physik 322:891). -/
noncomputable def boostX (v : Velocity) (e : Event4) : Event4 :=
  ![gamma v * (e 0 - v.val * e 1), gamma v * (e 1 - v.val * e 0), e 2, e 3]

/-- (F1, 1+3) Boosts along `x` preserve the 1+3 Minkowski interval `-t² + x² + y² + z²`. -/
theorem boostX_preserves_interval4 (v : Velocity) (e : Event4) :
    interval4 (boostX v e) = interval4 e := by
  unfold interval4 boostX
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h11 := boost_preserves_interval v (e 0, e 1)
  unfold interval boost at h11
  linarith

/-- (F2, 1+3 identity) The zero-velocity boost in 1+3 is the identity map. -/
theorem boostX_zero (e : Event4) : boostX Velocity.zero e = e := by
  ext i
  fin_cases i <;> simp [boostX, gamma_zero]

/-- (F2, 1+3 composition) Boosts along the fixed `x`-axis compose via relativistic
velocity addition. -/
theorem boostX_comp (u v : Velocity) (e : Event4) :
    boostX u (boostX v e) = boostX (Velocity.add u v) e := by
  have h11 := boost_comp u v (e 0, e 1)
  have ht : (boost u (boost v (e 0, e 1))).1 = (boost (Velocity.add u v) (e 0, e 1)).1 :=
    congrArg Prod.fst h11
  have hx : (boost u (boost v (e 0, e 1))).2 = (boost (Velocity.add u v) (e 0, e 1)).2 :=
    congrArg Prod.snd h11
  ext i
  fin_cases i
  · simpa [boostX, boost] using ht
  · simpa [boostX, boost] using hx
  · simp [boostX]
  · simp [boostX]

/-- (F2, 1+3 left inverse) `boostX (-v) ∘ boostX v = id`. -/
theorem boostX_inv_left (v : Velocity) (e : Event4) :
    boostX v.neg (boostX v e) = e := by
  rw [boostX_comp, Velocity.neg_add_cancel, boostX_zero]

/-- (F2, 1+3 right inverse) `boostX v ∘ boostX (-v) = id`. -/
theorem boostX_inv_right (v : Velocity) (e : Event4) :
    boostX v (boostX v.neg e) = e := by
  rw [boostX_comp, Velocity.add_neg_cancel, boostX_zero]

/-- (F3, 1+3) Relativity of simultaneity in 1+3 Minkowski space: two rest-frame simultaneous
    events (`Δt = 0`) separated along `x` (`Δx ≠ 0`) have `Δt' ≠ 0` under every `boostX v`
    with `v ≠ 0` (Einstein 1905, §3, Annalen der Physik 322:891). -/
theorem relativity_of_simultaneity_4d (v : Velocity) (hv : v.val ≠ 0) {e₁ e₂ : Event4}
    (hdt : e₂ 0 - e₁ 0 = 0) (hdx : e₂ 1 - e₁ 1 ≠ 0) :
    (boostX v e₂) 0 - (boostX v e₁) 0 ≠ 0 := by
  simpa [boostX, boost] using
    relativity_of_simultaneity v hv (e₁ := (e₁ 0, e₁ 1)) (e₂ := (e₂ 0, e₂ 1)) hdt hdx

/-- (F4, 1+3) No central clock for free in 1+3 Minkowski space: no `τ : Event4 → ℝ` is both
    invariant under `x`-boosts and strictly increasing in `t` at fixed `(x, y, z)`
    (Einstein 1905, Annalen der Physik 322:891). -/
theorem not_exists_central_clock_4d :
    ¬ ∃ τ : Event4 → ℝ,
        (∀ v : Velocity, ∀ e : Event4, τ (boostX v e) = τ e) ∧
        (∀ x y z t₁ t₂ : ℝ, t₁ < t₂ → τ ![t₁, x, y, z] < τ ![t₂, x, y, z]) := by
  rintro ⟨τ, hinv, hmono⟩
  let τ2 : Event → ℝ := fun e => τ ![e.1, e.2, 0, 0]
  have hinv2 : ∀ v : Velocity, ∀ e : Event, τ2 (boost v e) = τ2 e := by
    intro v e
    have h := hinv v ![e.1, e.2, 0, 0]
    simpa [τ2, boostX, boost] using h
  have hmono2 : ∀ x t₁ t₂ : ℝ, t₁ < t₂ → τ2 (t₁, x) < τ2 (t₂, x) :=
    fun x t₁ t₂ hlt => hmono x 0 0 t₁ t₂ hlt
  exact not_exists_central_clock ⟨τ2, hinv2, hmono2⟩

end Unification.Simultaneity

#print axioms Unification.Simultaneity.interval_eq_inner
#print axioms Unification.Simultaneity.Velocity.sq_lt_one
#print axioms Unification.Simultaneity.Velocity.one_sub_sq_pos
#print axioms Unification.Simultaneity.Velocity.one_add_mul_pos
#print axioms Unification.Simultaneity.Velocity.zero_val
#print axioms Unification.Simultaneity.Velocity.neg_val
#print axioms Unification.Simultaneity.Velocity.add_val
#print axioms Unification.Simultaneity.Velocity.add_zero
#print axioms Unification.Simultaneity.Velocity.zero_add
#print axioms Unification.Simultaneity.Velocity.neg_neg
#print axioms Unification.Simultaneity.Velocity.add_neg_cancel
#print axioms Unification.Simultaneity.Velocity.neg_add_cancel
#print axioms Unification.Simultaneity.Velocity.add_comm
#print axioms Unification.Simultaneity.Velocity.add_assoc
#print axioms Unification.Simultaneity.gamma_pos
#print axioms Unification.Simultaneity.gamma_ne_zero
#print axioms Unification.Simultaneity.gamma_ge_one
#print axioms Unification.Simultaneity.gamma_sq
#print axioms Unification.Simultaneity.gamma_sq_mul
#print axioms Unification.Simultaneity.gamma_zero
#print axioms Unification.Simultaneity.gamma_neg
#print axioms Unification.Simultaneity.gamma_add
#print axioms Unification.Simultaneity.einstein_postulates_force_lorentz_boost
#print axioms Unification.Simultaneity.boost_preserves_interval
#print axioms Unification.Simultaneity.boost_preserves_interval_coords
#print axioms Unification.Simultaneity.boost_preserves_inner
#print axioms Unification.Simultaneity.boost_preserves_intervalDiff
#print axioms Unification.Simultaneity.boost_zero
#print axioms Unification.Simultaneity.boost_comp
#print axioms Unification.Simultaneity.boost_inv_left
#print axioms Unification.Simultaneity.boost_inv_right
#print axioms Unification.Simultaneity.boost_comm
#print axioms Unification.Simultaneity.boost_bijective
#print axioms Unification.Simultaneity.boost_time_diff
#print axioms Unification.Simultaneity.relativity_of_simultaneity_eq
#print axioms Unification.Simultaneity.relativity_of_simultaneity
#print axioms Unification.Simultaneity.simultaneous_order_flips
#print axioms Unification.Simultaneity.simultaneous_all_frames_iff_eq
#print axioms Unification.Simultaneity.no_universal_simultaneity
#print axioms Unification.Simultaneity.no_central_clock_at_nonzero_x
#print axioms Unification.Simultaneity.not_exists_central_clock
#print axioms Unification.Simultaneity.no_central_clock
#print axioms Unification.Simultaneity.LightRoundTrip.outbound_duration
#print axioms Unification.Simultaneity.LightRoundTrip.inbound_duration
#print axioms Unification.Simultaneity.LightRoundTrip.einsteinSync_reproduces_dt_zero
#print axioms Unification.Simultaneity.LightRoundTrip.einsteinSync_fails_in_boosted_frame
#print axioms Unification.Simultaneity.LightRoundTrip.boosted_midpoint_mismatch
#print axioms Unification.Simultaneity.LightRoundTrip.boosted_legs_remain_null
#print axioms Unification.Simultaneity.SuppliedCentralClock.time_orders_own_frame
#print axioms Unification.Simultaneity.SuppliedCentralClock.agrees_with_einsteinSync
#print axioms Unification.Simultaneity.SuppliedCentralClock.not_boost_invariant
#print axioms Unification.Simultaneity.SuppliedCentralClock.disagree_on_simultaneity
#print axioms Unification.Simultaneity.boostX_preserves_interval4
#print axioms Unification.Simultaneity.boostX_zero
#print axioms Unification.Simultaneity.boostX_comp
#print axioms Unification.Simultaneity.boostX_inv_left
#print axioms Unification.Simultaneity.boostX_inv_right
#print axioms Unification.Simultaneity.relativity_of_simultaneity_4d
#print axioms Unification.Simultaneity.not_exists_central_clock_4d
#print axioms Unification.Simultaneity.gamma_vThreeFifths
#print axioms Unification.Simultaneity.boost_vThreeFifths_on_axis
#print axioms Unification.Simultaneity.boost_neg_vThreeFifths_on_axis
