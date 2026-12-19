import Unification.Geometry.SingleRicci
import Unification.RegistrationHeat.GrowingRecord

/-!
# The metric the growing record's counts define, and whether its area is the count

D¹⁶ (`GrowingRecord`) left one statement assumed for Einstein's equation, `AreaIsCount`: the
geometry's `σ δA` on a horizon pencil is the growing record's count gain. There the geometry was
given separately. Here it is an output of the record's counts, its light-ray `δA` is computed with
the library, and the two sides are compared.

**§1 What the lattice counts fix.** Both counts of D¹⁶ are counts of signal steps. The old-link
clock's one-way count `1 + g j` (`clock_period`) is the number of cells on its arm
(`old_clock_eq_cells`), and a clock whose arm is one cell has period `2` wherever and whatever was
absorbed (`cell_clock_period`). So the counts fix the signal's cone (steps per old unit of length,
`chain_steps`), not a clock rate separate from a length. Taking the clock rate from the old-link
clock (`N = 1/(1 + ρ)`) and the length from the steps (`h = 1 + ρ`) gives the wrong cone
(`naive_cone_mismatch`).

**§2 The count metric (DEFINITION of the smooth model).** The lattice sums over old cells are
replaced by a smooth density `ρ ≥ 0` of absorbed cells per old unit of length along the growth
axis `x¹`: this is the definition of the smooth model, not a limit theorem. Lengths are counted in
cells and the label `x⁰` in signal steps, the record's own units (a one-cell clock has the same
period everywhere, `cell_clock_period`), so `g₀₀ = −1` is part of the definition. Along the axis `1 + ρ` cells per old unit (`chain_steps`, `fibre_steps`); across it the
cells are unchanged (`normal_cut_card`). The metric is
`countMetric ρ = −(dx⁰)² + (1 + ρ)² (dx¹)² + |dy|²` (`metricForm_eq`; its axial cone is the
continuum `chain_steps`, `axial_null_iff`).

**§3 Curvature.** For a fibre-grown record (`ρ` independent of `x⁰` and `x¹`, varying across the
bundle as in `fibre_reached_card`): `ricci_form`,
`R(k, k) = −(1 + ρ) (Δ_y ρ) (k¹)² − (k_y · ∂²_y ρ · k_y)/(1 + ρ)`, from `SingleRicci.ricci_eq`.
For uniform layer growth (`ρ` a function of `x¹` alone): `Ric = 0` (`layer_nullCount_iff`).

**§4 The test.** `AreaIsCountAt`: at every nonzero null `k`, `σ δA` along the count metric's
first-order light-ray congruence (`jetCongruence`, `δA = −c dθ/dλ`) equals the count gain
`(2π c/ħ ln 2) T(k, k)` with `T(k, k) = m (k⁰)²`, the record's matter (its absorbed cells) at rest
in the step count (`dust`). `areaIsCountAt_iff`: this is `NullCount (μ/σ)`,
`R(k, k) = κ m (k⁰)²` on the cone. THEOREMS:
* `nullCount_iff`: `NullCount κ m x` ⇔ `∂_a∂_b ρ = −κ m (1 + ρ) δ_ab` and `(n − 1) κ m = 0`.
* `no_matter`: for `d = n + 2 ≥ 4` and `κ ≠ 0`, `AreaIsCount` at `x` forces `m(x) = 0`.
* `einstein_forces_no_matter`: for `d ≥ 4`, Einstein's equation for the count metric with the
  record's matter as dust forces `m = 0` everywhere.
* `field_equation_d3`: for `d = 3`, `AreaIsCount` at `x` ⇔ `∂_y² ρ = −κ m (1 + ρ)`.
* `layer_nullCount_iff`: uniform layer growth: `AreaIsCount` at `x` ⇔ `κ m(x) = 0`.
* `unit_hessian_defocuses`, `rho0_not_nullCount`: for `ρ₀ = ½ |y|²` every quantity is explicit,
  `R(k, k) = −n (1 + ρ₀) (k¹)² − |k_y|²/(1 + ρ₀) ≤ −(k⁰)²/(1 + ρ₀)` on the cone, and `AreaIsCount`
  fails at every point for every `κ m ≥ 0`.

So the record's own geometry does not satisfy `AreaIsCount`: the count form `κ m (k⁰)²` weighs every
null direction alike, while the count metric's focusing along the fibres equals the sum of its
transverse focusings (`ricci_form`); the two agree only without matter (`d ≥ 4`).

**NAMED identification (not a structure, a definition of the count side).** The record's matter is
its absorbed cells at rest in the step count: `T = m δ_{a0} δ_{b0}` (`dust`). Any `m ≥ 0` is allowed;
the theorems do not use a relation between `m` and `ρ`.
-/

namespace Unification.RegistrationCore.CountMetric
open Matrix Finset
open Unification.Geometry
open Unification.Geometry.SingleRicci
open Unification.Geometry.ConformallyFlat (eφ ev_eφ D_eφ)
open Unification.Geometry.ConformalFRW (δ δ_self δ_ne η_apply eta eta_of_zero eta_of_ne ev_C eta_sq)
open scoped ContDiff
noncomputable section

variable {n : ℕ}

/-! ## §1 What the lattice counts fix -/

section Lattice

open GrowingRecord

/-- **THEOREM** (a clock of one cell runs the same everywhere). In any grown chain, a signal needs
exactly one step from a cell to the next and one step back: a clock whose arm is one cell has period
`2`, whatever was absorbed anywhere. -/
theorem cell_clock_period (x : ℤ) :
    IsLeast {k : ℕ | Reach x (x + 1) k} 1 ∧ IsLeast {k : ℕ | Reach (x + 1) x k} 1 := by
  have h1 := steps_isLeast x (x + 1)
  have h2 := steps_isLeast (x + 1) x
  rw [show (x + 1 - x).natAbs = 1 by omega] at h1
  rw [show (x - (x + 1)).natAbs = 1 by omega] at h2
  exact ⟨h1, h2⟩

/-- **THEOREM** (the old-link clock counts its arm). The one-way count `1 + g j` of the clock at old
link `j` (`clock_period`) is the number of cells between old cells `j` and `j + 1`
(`pos g (j + 1) − pos g j`): its period is that many one-cell periods. -/
theorem old_clock_eq_cells (g : ℕ → ℕ) (j : ℕ) : 1 + g j = pos g (j + 1) - pos g j := by
  rw [pos_succ]; omega

/-- **THEOREM** (the naive split has the wrong light cone). Take `N = 1/(1 + r)` from the old-link
clock and `h = 1 + r` from the step length. A direction along the growth axis that is null for
`−N² (dk⁰)² + h² (dk¹)²` and also obeys the lattice's count, `|k⁰| = (1 + r) |k¹|` (`chain_steps`:
`1 + r` steps per old unit), exists only for `r = 0`. -/
theorem naive_cone_mismatch {r k0 k1 : ℝ} (hr : 0 ≤ r) (hk1 : k1 ≠ 0)
    (hnull : -(k0 * k0) / (1 + r) ^ 2 + (1 + r) ^ 2 * (k1 * k1) = 0)
    (hcount : k0 * k0 = (1 + r) ^ 2 * (k1 * k1)) : r = 0 := by
  have hW : 0 < 1 + r := by linarith
  rw [hcount] at hnull
  have hk : 0 < k1 * k1 := mul_self_pos.2 hk1
  field_simp at hnull
  have : (1 + r) ^ 2 * (k1 * k1) * ((1 + r) ^ 2 - 1) = 0 := by nlinarith [hnull]
  rcases mul_eq_zero.1 this with h | h
  · nlinarith [mul_pos (pow_pos hW 2) hk]
  · nlinarith [h]

end Lattice


/-- `log (1 + ρ)` as a smooth function, for a smooth `ρ ≥ 0`. -/
def logW (ρ : Scalar (n + 2)) (hρ : ∀ x, 0 ≤ ev x ρ) : Scalar (n + 2) :=
  ⟨fun x => Real.log (1 + ρ.val x), by
    have h : ContDiff ℝ ∞ (fun x => 1 + ρ.val x) := contDiff_const.add (show ContDiff ℝ ∞ ρ.val from ρ.2)
    exact h.log fun x => by have := hρ x; change 0 ≤ ρ.val x at this; positivity⟩

variable (ρ : Scalar (n + 2)) (hρ : ∀ x, 0 ≤ ev x ρ)

/-- **THEOREM**. -/
theorem ev_logW (x : Vec (n + 2)) : ev x (logW ρ hρ) = Real.log (1 + ev x ρ) := rfl

/-- **THEOREM**. `e^{log (1 + ρ)} = 1 + ρ`. -/
theorem exp_logW (x : Vec (n + 2)) : Real.exp (ev x (logW ρ hρ)) = 1 + ev x ρ := by
  rw [ev_logW, Real.exp_log]; linarith [hρ x]

/-- **THEOREM**. `e^{V} = 1 + ρ` as smooth functions, `V = log (1 + ρ)`. -/
theorem eφ_logW : eφ (logW ρ hρ) 1 = C 1 + ρ := by
  apply Subtype.ext; funext x
  change Real.exp (1 * ev x (logW ρ hρ)) = 1 + ev x ρ
  rw [one_mul, exp_logW]

/-- **THEOREM**. `∂_i ρ = e^V ∂_i V`. -/
theorem D_rho (i : Fin (n + 2)) : D i ρ = eφ (logW ρ hρ) 1 * D i (logW ρ hρ) := by
  have h := congrArg (D i) (eφ_logW ρ hρ)
  rw [D_eφ, map_add, D_const, zero_add] at h
  rw [← h, show (C 1 : Scalar (n + 2)) = 1 from rfl, one_mul]

/-- **THEOREM**. `∂_i∂_k ρ = e^V (∂_i∂_k V + ∂_i V ∂_k V)`. -/
theorem DD_rho (i k : Fin (n + 2)) : D i (D k ρ) =
    eφ (logW ρ hρ) 1 * (D i (D k (logW ρ hρ)) + D i (logW ρ hρ) * D k (logW ρ hρ)) := by
  rw [D_rho ρ hρ k, D_mul, D_eφ, show (C 1 : Scalar (n + 2)) = 1 from rfl, one_mul]; ring

/-- **THEOREM**. If `∂_i ρ = 0` then `∂_i V = 0`. -/
theorem logW_D_zero {i : Fin (n + 2)} (h : D i ρ = 0) : D i (logW ρ hρ) = 0 := by
  apply Subtype.ext; funext x
  have h1 := congrArg (ev x) (D_rho ρ hρ i)
  rw [h, map_zero, map_mul, ev_eφ, one_mul, exp_logW] at h1
  change ev x (D i (logW ρ hρ)) = 0
  have : (0 : ℝ) < 1 + ev x ρ := by linarith [hρ x]
  nlinarith [h1]


/-- **THEOREM** (which forms on the null cone are a multiple of `(k⁰)²`). -/
theorem cone_iff (E : ℝ) (hE : 0 < E) (Q : Fin n → Fin n → ℝ) (hQ : ∀ a b, Q a b = Q b a)
    (c : ℝ) :
    (∀ (k0 k1 : ℝ) (w : Fin n → ℝ), -(k0 * k0) + E * (k1 * k1) + ∑ a, w a * w a = 0 →
      -(E * (∑ a, Q a a) * (k1 * k1)) - ∑ a, ∑ b, w a * Q a b * w b = c * (k0 * k0)) ↔
    (∀ a b, Q a b = -c * δ a b) ∧ ((n : ℝ) - 1) * c = 0 := by
  constructor
  · intro h
    have diag : ∀ a, Q a a = -c := fun a => by
      have := h 1 0 (Pi.single a 1) (by simp [Pi.single_apply])
      simp [Pi.single_apply] at this
      linarith
    have off : ∀ a b, a ≠ b → Q a b = 0 := fun a b hab => by
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have := h (Real.sqrt 2) 0 (Pi.single a 1 + Pi.single b 1) (by
        simp [Pi.single_apply, Finset.sum_add_distrib, mul_add, hab, Ne.symm hab, h2]
        norm_num)
      simp [Pi.single_apply, Finset.sum_add_distrib, add_mul, mul_add, h2] at this
      linarith [diag a, diag b, hQ a b]
    have ax := h (Real.sqrt E) 1 0 (by simp [Real.mul_self_sqrt hE.le])
    simp only [Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, sub_zero, mul_one,
      Real.mul_self_sqrt hE.le, diag, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at ax
    refine ⟨fun a b => ?_, ?_⟩
    · rcases eq_or_ne a b with rfl | hab
      · rw [diag, δ_self]; ring
      · rw [off a b hab, δ_ne hab]; ring
    · nlinarith [ax, hE]
  · rintro ⟨hq, hn⟩ k0 k1 w hnull
    have hsum : ∀ a, ∑ b, w a * Q a b * w b = -c * (w a * w a) := fun a => by
      rw [Finset.sum_eq_single a]
      · rw [hq, δ_self]; ring
      · intro b _ hb; rw [hq, δ_ne (Ne.symm hb)]; ring
      · simp
    have htr : ∑ a, Q a a = -(n : ℝ) * c := by
      simp only [hq, δ_self, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; ring
    simp only [hsum, htr, ← Finset.mul_sum]
    have hk0 : k0 * k0 = E * (k1 * k1) + ∑ a, w a * w a := by linarith
    rw [hk0]
    have : (n : ℝ) * c = c := by linarith
    linear_combination (E * (k1 * k1)) * this

/-- **The count metric** (definition of the smooth model). On `ℝ^{n+2}` with coordinates
`(x⁰, x¹, y)`, `y ∈ ℝⁿ`: `g = −(dx⁰)² + (1 + ρ)² (dx¹)² + |dy|²`. -/
def countMetric : Metric (n + 2) := singleMetric 1 (logW ρ hρ)

/-- **THEOREM**. Splitting a sum over `Fin (n + 2)` into `0`, `1` and the transverse indices. -/
theorem sum_two (F : Fin (n + 2) → ℝ) : ∑ i, F i = F 0 + F 1 + ∑ a : Fin n, F a.succ.succ := by
  simp only [Fin.sum_univ_succ, Fin.succ_zero_eq_one]; ring

/-- **THEOREM**. The components of the count metric. -/
theorem ev_g (x : Vec (n + 2)) (a b : Fin (n + 2)) :
    ev x ((countMetric ρ hρ).g a b) =
      Real.exp (2 * (δ a 1 * ev x (logW ρ hρ))) * (δ a b * eta a) := by
  rw [countMetric, singleMetric, FrameGramSchmidt.ev_diag_g, map_mul, ev_C, η_apply]

/-- **THEOREM**. -/
theorem one_ne_zero' : (1 : Fin (n + 2)) ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp at this

/-- **THEOREM**. -/
theorem succ_succ_ne_one (a : Fin n) : (a.succ.succ : Fin (n + 2)) ≠ 1 := by
  intro h; have := congrArg Fin.val h; simp at this

/-- **THEOREM**. -/
theorem succ_succ_ne_zero (a : Fin n) : (a.succ.succ : Fin (n + 2)) ≠ 0 := Fin.succ_ne_zero _

/-- **THEOREM** (the line element). `g(k, k) = −(k⁰)² + (1 + ρ)² (k¹)² + ∑_a (k^{y_a})²`. -/
theorem metricForm_eq (x k : Vec (n + 2)) :
    metricForm (countMetric ρ hρ) x k k =
      -(k 0 * k 0) + (1 + ev x ρ) ^ 2 * (k 1 * k 1) + ∑ a : Fin n, k a.succ.succ * k a.succ.succ := by
  have hE : Real.exp (2 * ev x (logW ρ hρ)) = (1 + ev x ρ) ^ 2 := by
    rw [show 2 * ev x (logW ρ hρ) = ev x (logW ρ hρ) + ev x (logW ρ hρ) by ring, Real.exp_add,
      exp_logW]; ring
  have row : ∀ a, ∑ b, ev x ((countMetric ρ hρ).g a b) * k b =
      Real.exp (2 * (δ a 1 * ev x (logW ρ hρ))) * eta a * k a := by
    intro a
    rw [Finset.sum_eq_single a]
    · rw [ev_g, δ_self]; ring
    · intro b _ hb; rw [ev_g, δ_ne (Ne.symm hb)]; ring
    · simp
  simp only [metricForm, dotProduct, Matrix.mulVec, atPoint]
  simp only [row, sum_two, δ_self, δ_ne one_ne_zero'.symm, δ_ne (succ_succ_ne_one _), eta_of_zero,
    eta_of_ne one_ne_zero', eta_of_ne (succ_succ_ne_zero _)]
  simp only [mul_zero, zero_mul, Real.exp_zero, mul_one, one_mul]
  rw [hE]; ring


/-- **THEOREM** (the continuum `chain_steps`). A direction along the fibres, `k = (k⁰, k¹, 0)`, is
null exactly when `(k⁰)² = (1 + ρ)² (k¹)²`: `1 + ρ` steps per old unit of length. -/
theorem axial_null_iff (x k : Vec (n + 2)) (hk : ∀ a : Fin n, k a.succ.succ = 0) :
    metricForm (countMetric ρ hρ) x k k = 0 ↔ k 0 * k 0 = (1 + ev x ρ) ^ 2 * (k 1 * k 1) := by
  rw [metricForm_eq]; simp only [hk, mul_zero, Finset.sum_const_zero, add_zero]
  constructor <;> intro h <;> linarith

/-- The transverse Hessian of `ρ` at `x`: `∂_{y_a} ∂_{y_b} ρ (x)`. -/
def hess (x : Vec (n + 2)) (a b : Fin n) : ℝ := ev x (D a.succ.succ (D b.succ.succ ρ))

variable (h0 : D 0 ρ = 0) (h1 : D 1 ρ = 0)
include h0 h1

/-- **THEOREM** (the count metric's focusing form, exactly). For a density that does not depend
on the step label `x⁰` or on the position `x¹` along the fibres, at every point and for every `k`:
`R(k, k) = −(1 + ρ) (Δ_y ρ) (k¹)² − (k_y · ∂²_y ρ · k_y) / (1 + ρ)`. -/
theorem ricci_form (x k : Vec (n + 2)) :
    k ⬝ᵥ (atPoint x (ricci (countMetric ρ hρ)) *ᵥ k) =
      -((1 + ev x ρ) * (∑ a : Fin n, hess ρ x a a) * (k 1 * k 1)) -
        (∑ a : Fin n, ∑ b : Fin n, k a.succ.succ * hess ρ x a b * k b.succ.succ) / (1 + ev x ρ) := by
  set V := logW ρ hρ
  have hV0 : D 0 V = 0 := logW_D_zero ρ hρ h0
  have hV1 : D 1 V = 0 := logW_D_zero ρ hρ h1
  have W_pos : 0 < 1 + ev x ρ := by linarith [hρ x]
  have hW : Real.exp (ev x V) = 1 + ev x ρ := exp_logW ρ hρ x
  have hE : Real.exp (2 * ev x V) = (1 + ev x ρ) ^ 2 := by
    rw [show 2 * ev x V = ev x V + ev x V by ring, Real.exp_add, hW]; ring
  have v0 : ev x (D 0 V) = 0 := by rw [hV0, map_zero]
  have v1 : ev x (D 1 V) = 0 := by rw [hV1, map_zero]
  have H0 : ∀ i, ev x (D i (D 0 V)) = 0 := fun i => by rw [hV0, map_zero, map_zero]
  have H1 : ∀ i, ev x (D i (D 1 V)) = 0 := fun i => by rw [hV1, map_zero, map_zero]
  have H0' : ∀ i, ev x (D 0 (D i V)) = 0 := fun i => by rw [D_comm, H0]
  have H1' : ∀ i, ev x (D 1 (D i V)) = 0 := fun i => by rw [D_comm, H1]
  have hh : ∀ a b : Fin n, hess ρ x a b = (1 + ev x ρ) * (ev x (D a.succ.succ (D b.succ.succ V)) +
      ev x (D a.succ.succ V) * ev x (D b.succ.succ V)) := fun a b => by
    rw [hess, DD_rho ρ hρ, map_mul, ev_eφ, one_mul, hW, map_add, map_mul]
  simp only [hh]
  rw [show countMetric ρ hρ = singleMetric 1 V from rfl]
  have hR := fun b t => ricci_eq (n := n + 1) 1 V hV1 x b t
  simp only [dotProduct, Matrix.mulVec, atPoint, hR]
  simp only [sum_two, δ_self, δ_ne one_ne_zero', δ_ne one_ne_zero'.symm, δ_ne (succ_succ_ne_one _),
    eta_of_zero, eta_of_ne one_ne_zero', eta_of_ne (succ_succ_ne_zero _), v0, v1, H0, H1, H0', H1',
    hE]
  simp only [mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, neg_zero,
    Finset.sum_const_zero, eta_of_ne (succ_succ_ne_zero _)]
  set W := 1 + ev x ρ
  have hS : ∀ f : Fin n → ℝ, ∑ a, W * f a = W * ∑ a, f a := fun f => (Finset.mul_sum _ _ _).symm
  have hQ : ∀ f : Fin n → Fin n → ℝ, ∑ a, ∑ b, k a.succ.succ * (W * f a b) * k b.succ.succ =
      W * ∑ a, ∑ b, k a.succ.succ * f a b * k b.succ.succ := fun f => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hS, hQ, mul_div_cancel_left₀ _ W_pos.ne']
  have e : ∀ a : Fin n, k a.succ.succ * ∑ b : Fin n, (-ev x (D a.succ.succ (D b.succ.succ V)) -
      ev x (D a.succ.succ V) * ev x (D b.succ.succ V)) * k b.succ.succ =
      -∑ b : Fin n, k a.succ.succ * (ev x (D a.succ.succ (D b.succ.succ V)) +
        ev x (D a.succ.succ V) * ev x (D b.succ.succ V)) * k b.succ.succ := fun a => by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  simp only [e, Finset.sum_neg_distrib]
  ring


omit h0 h1 in
/-- **The test, at one point** (`AreaIsCount` in its pointwise form, for the count metric). On
every null `k` at `x`, `R(k, k)` equals `κ m(x) (k⁰)²`: the count form of the record's matter (its
absorbed cells, at rest in the step count, density `m`). -/
def NullCount (κ : ℝ) (m : Scalar (n + 2)) (x : Vec (n + 2)) : Prop :=
  ∀ k, metricForm (countMetric ρ hρ) x k k = 0 →
    k ⬝ᵥ (atPoint x (ricci (countMetric ρ hρ)) *ᵥ k) = κ * ev x m * (k 0 * k 0)

omit h0 h1 in
/-- **THEOREM**. Components of `(k⁰, k¹, k_y)`. -/
theorem vec_eval (k0 k1 : ℝ) (w : Fin n → ℝ) :
    (Fin.cons k0 (Fin.cons k1 w : Fin (n + 1) → ℝ) : Vec (n + 2)) 0 = k0 ∧
    (Fin.cons k0 (Fin.cons k1 w : Fin (n + 1) → ℝ) : Vec (n + 2)) 1 = k1 ∧
    ∀ a : Fin n, (Fin.cons k0 (Fin.cons k1 w : Fin (n + 1) → ℝ) : Vec (n + 2)) a.succ.succ = w a :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- **THEOREM** (the test decided). For the count metric of a fibre-grown record, `AreaIsCount`
at `x` (in its pointwise form) holds exactly when the transverse Hessian of the absorbed density is
`∂_a∂_b ρ = −κ m (1 + ρ) δ_ab` and `(n − 1) κ m = 0`. -/
theorem nullCount_iff (κ : ℝ) (m : Scalar (n + 2)) (x : Vec (n + 2)) :
    NullCount ρ hρ κ m x ↔
      (∀ a b, hess ρ x a b = -(κ * ev x m) * (1 + ev x ρ) * δ a b) ∧
        ((n : ℝ) - 1) * (κ * ev x m) = 0 := by
  have W_pos : 0 < 1 + ev x ρ := by linarith [hρ x]
  set W := 1 + ev x ρ with hWdef
  set Q : Fin n → Fin n → ℝ := fun a b => hess ρ x a b / W
  have hQs : ∀ a b, Q a b = Q b a := fun a b => by
    simp only [Q, hess, D_comm (a.succ.succ) (b.succ.succ)]
  have form : ∀ k : Vec (n + 2), k ⬝ᵥ (atPoint x (ricci (countMetric ρ hρ)) *ᵥ k) =
      -(W ^ 2 * (∑ a, Q a a) * (k 1 * k 1)) -
        ∑ a, ∑ b, k a.succ.succ * Q a b * k b.succ.succ := fun k => by
    rw [ricci_form ρ hρ h0 h1]
    simp only [Q, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
    congr 1
    · congr 1; refine Finset.sum_congr rfl fun a _ => ?_; rw [hWdef]; field_simp
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_; ring
  have step : NullCount ρ hρ κ m x ↔ ∀ (k0 k1 : ℝ) (w : Fin n → ℝ),
      -(k0 * k0) + W ^ 2 * (k1 * k1) + ∑ a, w a * w a = 0 →
        -(W ^ 2 * (∑ a, Q a a) * (k1 * k1)) - ∑ a, ∑ b, w a * Q a b * w b =
          (κ * ev x m) * (k0 * k0) := by
    constructor
    · intro h k0 k1 w hn
      have := h (Fin.cons k0 (Fin.cons k1 w : Fin (n + 1) → ℝ))
      rw [metricForm_eq, form] at this
      obtain ⟨e0, e1, e2⟩ := vec_eval k0 k1 w
      simp only [e0, e1, e2] at this
      exact this hn
    · intro h k hn
      rw [metricForm_eq] at hn
      rw [form]
      exact h (k 0) (k 1) (fun a => k a.succ.succ) hn
  rw [step, cone_iff (W ^ 2) (by positivity) Q hQs]
  constructor
  · rintro ⟨hq, hn⟩
    refine ⟨fun a b => ?_, hn⟩
    have := hq a b
    simp only [Q] at this
    rw [div_eq_iff W_pos.ne'] at this
    linarith
  · rintro ⟨hq, hn⟩
    refine ⟨fun a b => ?_, hn⟩
    simp only [Q]
    rw [hq, div_eq_iff W_pos.ne']; ring

/-- **THEOREM** (no matter where the area is the count, `d ≥ 4`). With at least two transverse
directions (`d = n + 2 ≥ 4`) and `κ ≠ 0`, `AreaIsCount` at `x` forces `m(x) = 0`: at every point
where the count metric's area is the count, the record holds no matter. -/
theorem no_matter (hn : 2 ≤ n) {κ : ℝ} (hκ : κ ≠ 0) (m : Scalar (n + 2)) (x : Vec (n + 2))
    (h : NullCount ρ hρ κ m x) : ev x m = 0 := by
  have := ((nullCount_iff ρ hρ h0 h1 κ m x).1 h).2
  have hn' : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rcases mul_eq_zero.1 this with h' | h'
  · exact absurd h' hn'
  · exact (mul_eq_zero.1 h').resolve_left hκ

omit h0 h1 in
/-- **THEOREM** (`d = 3`: a field equation). With one transverse direction, `AreaIsCount` at `x`
holds exactly when `∂_y² ρ = −κ m (1 + ρ)` there. -/
theorem field_equation_d3 (r : Scalar (1 + 2)) (hr : ∀ x, 0 ≤ ev x r) (hr0 : D 0 r = 0)
    (hr1 : D 1 r = 0) (κ : ℝ) (m : Scalar (1 + 2)) (x : Vec (1 + 2)) :
    NullCount r hr κ m x ↔ hess r x 0 0 = -(κ * ev x m) * (1 + ev x r) := by
  rw [nullCount_iff r hr hr0 hr1]
  constructor
  · rintro ⟨h, _⟩; simpa using h 0 0
  · intro h
    refine ⟨fun a b => ?_, by norm_num⟩
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0, δ_self, mul_one]; exact h


omit h0 h1 in
/-- **`AreaIsCount` for the count metric, with `δA` from its null congruences.** At every nonzero null
`k` at `x`, `σ δA` along the first-order equilibrium congruence `jetCongruence` of the count metric
(`δA = −c dθ/dλ`) equals the count gain `(2π c/ħ ln 2) T(k, k)` written as `μ c m (k⁰)²`, with
`T(k, k) = m (k⁰)²` the record's matter at rest in the step count. -/
def AreaIsCountAt (σ c μ : ℝ) (m : Scalar (n + 2)) (x : Vec (n + 2)) : Prop :=
  ∀ k (hn : metricForm (countMetric ρ hρ) x k k = 0) (hk : k ≠ 0),
    σ * (-c * ev x (along (jetCongruence (countMetric ρ hρ) x k hn hk).k
      (expansion (countMetric ρ hρ) (jetCongruence (countMetric ρ hρ) x k hn hk).k))) =
      μ * c * ev x m * (k 0 * k 0)

omit h0 h1 in
/-- **THEOREM**. `AreaIsCountAt σ c μ` is `NullCount (μ/σ)`: the area side is `σ c R(k, k)`
(`raychaudhuri_focusing_jet`), so the test is the pointwise identity `R(k, k) = (μ/σ) m (k⁰)²`. -/
theorem areaIsCountAt_iff {σ c μ : ℝ} (hσ : 0 < σ) (hc : 0 < c) (m : Scalar (n + 2))
    (x : Vec (n + 2)) : AreaIsCountAt ρ hρ σ c μ m x ↔ NullCount ρ hρ (μ / σ) m x := by
  constructor
  · intro h k hn
    by_cases hk : k = 0
    · subst hk; simp
    · have := h k hn hk
      rw [raychaudhuri_focusing_jet] at this
      field_simp at this ⊢
      nlinarith [this, hc, hσ]
  · intro h k hn hk
    rw [raychaudhuri_focusing_jet, h k hn]
    field_simp

/-- The record's matter as a tensor: dust of density `m` at rest in the step count,
`T_ab = m δ_a0 δ_b0`, so `T(k, k) = m (k⁰)²`. -/
def dust (m : Scalar (n + 2)) : Tensor (n + 2) := fun a b => C (δ a 0 * δ b 0) * m

omit h0 h1 in
/-- **THEOREM**. `T(k, k) = m (k⁰)²` for `dust m`. -/
theorem dust_form (m : Scalar (n + 2)) (x k : Vec (n + 2)) :
    k ⬝ᵥ (atPoint x (dust m) *ᵥ k) = ev x m * (k 0 * k 0) := by
  have row : ∀ a, ∑ b, atPoint x (dust m) a b * k b = δ a 0 * ev x m * k 0 := fun a => by
    rw [Finset.sum_eq_single 0]
    · simp [atPoint, dust, δ_self]
    · intro b _ hb; simp [atPoint, dust, δ_ne hb]
    · simp
  simp only [dotProduct, Matrix.mulVec, row]
  rw [Finset.sum_eq_single 0]
  · rw [δ_self]; ring
  · intro b _ hb; rw [δ_ne hb]; ring
  · simp

/-- **THEOREM** (Einstein's equation fails in the count metric, `d ≥ 4`). If the count metric of a
fibre-grown record satisfied `Ric − ½ R g + Λ g = κ T` for some `Λ`, with `T` the record's matter
as dust at rest and `κ ≠ 0`, the matter density would vanish everywhere. -/
theorem einstein_forces_no_matter (hn : 2 ≤ n) {κ : ℝ} (hκ : κ ≠ 0) (m : Scalar (n + 2))
    (hE : ∃ Λ : ℝ, ∀ x, atPoint x (ricci (countMetric ρ hρ)) -
      ((1 / 2 : ℝ) * ev x (scalarCurvature (countMetric ρ hρ))) • atPoint x (countMetric ρ hρ).g +
        Λ • atPoint x (countMetric ρ hρ).g = κ • atPoint x (dust m)) :
    ∀ x, ev x m = 0 := by
  obtain ⟨Λ, hΛ⟩ := hE
  intro x
  refine no_matter ρ hρ h0 h1 hn hκ m x fun k hk => ?_
  have h := congrArg (fun A => k ⬝ᵥ (A *ᵥ k)) (hΛ x)
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, dust_form] at h
  have hg : k ⬝ᵥ (atPoint x (countMetric ρ hρ).g *ᵥ k) = 0 := hk
  rw [hg] at h
  linarith

omit h0 h1 in
/-- **THEOREM** (uniform layer growth: the count metric is flat). If `ρ` depends on the axis
position `x¹` alone (growth uniform across the slab, `card_layerCells`), `Ric = 0` at every point,
so `AreaIsCount` at `x` holds exactly when `κ m(x) = 0`. COMPARISON (lattice): uniform layer growth
delays and never focuses (`slab_reached_iff`). -/
theorem layer_nullCount_iff (hL : ∀ a : Fin (n + 2), a ≠ 1 → D a ρ = 0) (κ : ℝ)
    (m : Scalar (n + 2)) (x : Vec (n + 2)) :
    (∀ b t, ev x (ricci (countMetric ρ hρ) b t) = 0) ∧
      (NullCount ρ hρ κ m x ↔ κ * ev x m = 0) := by
  have hV : ∀ a, a ≠ 1 → D a (logW ρ hρ) = 0 := fun a ha => logW_D_zero ρ hρ (hL a ha)
  have hR : ∀ b t, ev x (ricci (countMetric ρ hρ) b t) = 0 :=
    ricci_layer (n := n + 1) 1 (logW ρ hρ) hV x
  have hform : ∀ k : Vec (n + 2), k ⬝ᵥ (atPoint x (ricci (countMetric ρ hρ)) *ᵥ k) = 0 := fun k => by
    simp [dotProduct, Matrix.mulVec, atPoint, hR]
  refine ⟨hR, ⟨fun h => ?_, fun h k _ => by rw [hform, h, zero_mul]⟩⟩
  have W_pos : 0 < 1 + ev x ρ := by linarith [hρ x]
  set k : Vec (n + 2) := Fin.cons (1 + ev x ρ) (Fin.cons 1 (0 : Fin n → ℝ) : Fin (n + 1) → ℝ)
  have hk : metricForm (countMetric ρ hρ) x k k = 0 := by
    rw [axial_null_iff ρ hρ x k (fun _ => rfl)]
    show (1 + ev x ρ) * (1 + ev x ρ) = (1 + ev x ρ) ^ 2 * (1 * 1); ring
  have := h k hk
  rw [hform] at this
  have hk0 : k 0 * k 0 ≠ 0 := by
    show (1 + ev x ρ) * (1 + ev x ρ) ≠ 0; positivity
  exact (mul_eq_zero.1 this.symm).resolve_right hk0

/-! ### The worked instance: `ρ = ½ |y|²` -/

/-- **THEOREM** (every quantity of one instance). Suppose the transverse Hessian of `ρ` is `δ_ab` at
`x` (for example `ρ = ½ |y|²`, absorbed density growing away from the axis `y = 0`). Then
`R(k, k) = −n (1 + ρ) (k¹)² − |k_y|² / (1 + ρ)`, and on the null cone
`R(k, k) ≤ −(k⁰)² / (1 + ρ)` for `n ≥ 1`: every null direction is defocused. -/
theorem unit_hessian_defocuses (hn : 1 ≤ n) (x : Vec (n + 2)) (hH : ∀ a b, hess ρ x a b = δ a b)
    (k : Vec (n + 2)) (hk : metricForm (countMetric ρ hρ) x k k = 0) :
    k ⬝ᵥ (atPoint x (ricci (countMetric ρ hρ)) *ᵥ k) =
      -((n : ℝ) * (1 + ev x ρ) * (k 1 * k 1)) -
        (∑ a : Fin n, k a.succ.succ * k a.succ.succ) / (1 + ev x ρ) ∧
    k ⬝ᵥ (atPoint x (ricci (countMetric ρ hρ)) *ᵥ k) ≤ -(k 0 * k 0) / (1 + ev x ρ) := by
  have W_pos : 0 < 1 + ev x ρ := by linarith [hρ x]
  have hsum : ∀ a : Fin n, ∑ b : Fin n, k a.succ.succ * hess ρ x a b * k b.succ.succ =
      k a.succ.succ * k a.succ.succ := fun a => by
    rw [Finset.sum_eq_single a]
    · rw [hH, δ_self]; ring
    · intro b _ hb; rw [hH, δ_ne (Ne.symm hb)]; ring
    · simp
  have htr : ∑ a : Fin n, hess ρ x a a = n := by simp [hH, δ_self]
  have e : k ⬝ᵥ (atPoint x (ricci (countMetric ρ hρ)) *ᵥ k) =
      -((n : ℝ) * (1 + ev x ρ) * (k 1 * k 1)) -
        (∑ a : Fin n, k a.succ.succ * k a.succ.succ) / (1 + ev x ρ) := by
    rw [ricci_form ρ hρ h0 h1, htr]; simp only [hsum]; ring
  refine ⟨e, ?_⟩
  rw [e]
  rw [metricForm_eq] at hk
  have hk0 : k 0 * k 0 = (1 + ev x ρ) ^ 2 * (k 1 * k 1) +
      ∑ a : Fin n, k a.succ.succ * k a.succ.succ := by linarith
  rw [hk0]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk1 : 0 ≤ k 1 * k 1 := mul_self_nonneg _
  rw [neg_div, add_div, div_eq_mul_inv ((1 + ev x ρ) ^ 2 * _), show (1 + ev x ρ) ^ 2 * (k 1 * k 1) *
    (1 + ev x ρ)⁻¹ = (1 + ev x ρ) * (k 1 * k 1) by field_simp]
  nlinarith [mul_nonneg W_pos.le hk1]


end

section Instance

open Unification.Geometry.ConformalCongruence (coord ev_coord D_coord)

/-- `ρ₀ = ½ |y|²`: absorbed density growing quadratically away from the axis `y = 0`. -/
noncomputable def rho0 : Scalar (n + 2) := C (1 / 2) * ∑ a : Fin n, coord a.succ.succ * coord a.succ.succ

/-- **THEOREM**. `ρ₀ = ½ ∑ (y_a)²`. -/
theorem ev_rho0 (x : Vec (n + 2)) : ev x (rho0 (n := n)) = (1 / 2) * ∑ a : Fin n, x a.succ.succ ^ 2 := by
  simp [rho0, map_sum, ev_coord, sq]

/-- **THEOREM**. `ρ₀ ≥ 0`. -/
theorem rho0_nonneg (x : Vec (n + 2)) : 0 ≤ ev x (rho0 (n := n)) := by
  rw [ev_rho0]; positivity

/-- **THEOREM**. `∂_i ρ₀ = ∑_a δ_{a i} y_a`. -/
theorem D_rho0 (i : Fin (n + 2)) :
    D i (rho0 (n := n)) = ∑ a : Fin n, C (δ a.succ.succ i) * coord a.succ.succ := by
  apply Subtype.ext; funext p
  change ev p (D i rho0) = ev p (∑ a : Fin n, C (δ a.succ.succ i) * coord a.succ.succ)
  simp only [rho0, D_mul, D_const, map_sum, D_coord, zero_mul, zero_add, map_add, map_mul, ev_C,
    ev_coord, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **THEOREM**. The second derivatives of `ρ₀`. -/
theorem DD_rho0 (i j : Fin (n + 2)) :
    D i (D j (rho0 (n := n))) = ∑ a : Fin n, C (δ a.succ.succ j) * C (δ a.succ.succ i) := by
  rw [D_rho0, map_sum]
  simp only [D_mul, D_const, D_coord, zero_mul, zero_add]

/-- **THEOREM**. `∂₀ ρ₀ = 0`. -/
theorem rho0_static : D 0 (rho0 (n := n)) = 0 := by
  rw [D_rho0]; simp [δ_ne (succ_succ_ne_zero _), FrameGramSchmidt.C_zero]

/-- **THEOREM**. `∂₁ ρ₀ = 0`. -/
theorem rho0_along : D 1 (rho0 (n := n)) = 0 := by
  rw [D_rho0]; simp [δ_ne (succ_succ_ne_one _), FrameGramSchmidt.C_zero]

/-- **THEOREM**. The transverse Hessian of `ρ₀` is `δ_ab`. -/
theorem hess_rho0 (x : Vec (n + 2)) (a b : Fin n) : hess (rho0 (n := n)) x a b = δ a b := by
  rw [hess, DD_rho0, map_sum, Finset.sum_eq_single b]
  · rw [map_mul, ev_C, ev_C, δ_self, one_mul]
    rcases eq_or_ne a b with rfl | hab
    · rw [δ_self, δ_self]
    · rw [δ_ne (fun e => hab (Fin.succ_injective _ (Fin.succ_injective _ e)).symm), δ_ne hab]
  · intro c _ hc
    rw [map_mul, ev_C, δ_ne (fun e => hc (Fin.succ_injective _ (Fin.succ_injective _ e))), zero_mul]
  · simp

/-- **THEOREM** (the worked instance fails the test everywhere). For `ρ₀ = ½ |y|²` with `n ≥ 1`,
at every point `x`, for every `κ` and every matter density `m` with `κ m(x) ≥ 0`, `AreaIsCount`
fails at `x`: on the null vector `k = (1, 0, e₁)`, `R(k, k) ≤ −1/(1 + ρ₀) < 0 ≤ κ m (k⁰)²`. -/
theorem rho0_not_nullCount (hn : 1 ≤ n) (κ : ℝ) (m : Scalar (n + 2)) (x : Vec (n + 2))
    (hm : 0 ≤ κ * ev x m) : ¬ NullCount (rho0 (n := n)) rho0_nonneg κ m x := by
  intro h
  obtain ⟨a⟩ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set k : Vec (n + 2) := Fin.cons 1 (Fin.cons 0 (Pi.single a (1 : ℝ) : Fin n → ℝ) : Fin (n + 1) → ℝ)
  have k0 : k 0 = 1 := rfl
  have k1 : k 1 = 0 := rfl
  have kss : ∀ b : Fin n, k b.succ.succ = (Pi.single a (1 : ℝ) : Fin n → ℝ) b := fun _ => rfl
  have hk : metricForm (countMetric rho0 rho0_nonneg) x k k = 0 := by
    rw [metricForm_eq, k0, k1]; simp only [kss, Pi.single_apply]; simp
  have hle := (unit_hessian_defocuses rho0 rho0_nonneg rho0_static rho0_along hn x
    (hess_rho0 x) k hk).2
  rw [h k hk, k0] at hle
  have W_pos : 0 < 1 + ev x (rho0 (n := n)) := by linarith [rho0_nonneg (n := n) x]
  have : -(1 * 1) / (1 + ev x (rho0 (n := n))) < 0 := by
    apply div_neg_of_neg_of_pos <;> linarith
  linarith

end Instance

end Unification.RegistrationCore.CountMetric

#print axioms Unification.RegistrationCore.CountMetric.cell_clock_period
#print axioms Unification.RegistrationCore.CountMetric.old_clock_eq_cells
#print axioms Unification.RegistrationCore.CountMetric.naive_cone_mismatch
#print axioms Unification.RegistrationCore.CountMetric.logW
#print axioms Unification.RegistrationCore.CountMetric.ev_logW
#print axioms Unification.RegistrationCore.CountMetric.exp_logW
#print axioms Unification.RegistrationCore.CountMetric.eφ_logW
#print axioms Unification.RegistrationCore.CountMetric.D_rho
#print axioms Unification.RegistrationCore.CountMetric.DD_rho
#print axioms Unification.RegistrationCore.CountMetric.logW_D_zero
#print axioms Unification.RegistrationCore.CountMetric.cone_iff
#print axioms Unification.RegistrationCore.CountMetric.countMetric
#print axioms Unification.RegistrationCore.CountMetric.sum_two
#print axioms Unification.RegistrationCore.CountMetric.ev_g
#print axioms Unification.RegistrationCore.CountMetric.one_ne_zero'
#print axioms Unification.RegistrationCore.CountMetric.succ_succ_ne_one
#print axioms Unification.RegistrationCore.CountMetric.succ_succ_ne_zero
#print axioms Unification.RegistrationCore.CountMetric.metricForm_eq
#print axioms Unification.RegistrationCore.CountMetric.axial_null_iff
#print axioms Unification.RegistrationCore.CountMetric.hess
#print axioms Unification.RegistrationCore.CountMetric.ricci_form
#print axioms Unification.RegistrationCore.CountMetric.NullCount
#print axioms Unification.RegistrationCore.CountMetric.vec_eval
#print axioms Unification.RegistrationCore.CountMetric.nullCount_iff
#print axioms Unification.RegistrationCore.CountMetric.no_matter
#print axioms Unification.RegistrationCore.CountMetric.field_equation_d3
#print axioms Unification.RegistrationCore.CountMetric.AreaIsCountAt
#print axioms Unification.RegistrationCore.CountMetric.areaIsCountAt_iff
#print axioms Unification.RegistrationCore.CountMetric.dust
#print axioms Unification.RegistrationCore.CountMetric.dust_form
#print axioms Unification.RegistrationCore.CountMetric.einstein_forces_no_matter
#print axioms Unification.RegistrationCore.CountMetric.layer_nullCount_iff
#print axioms Unification.RegistrationCore.CountMetric.unit_hessian_defocuses
#print axioms Unification.RegistrationCore.CountMetric.rho0
#print axioms Unification.RegistrationCore.CountMetric.ev_rho0
#print axioms Unification.RegistrationCore.CountMetric.rho0_nonneg
#print axioms Unification.RegistrationCore.CountMetric.D_rho0
#print axioms Unification.RegistrationCore.CountMetric.DD_rho0
#print axioms Unification.RegistrationCore.CountMetric.rho0_static
#print axioms Unification.RegistrationCore.CountMetric.rho0_along
#print axioms Unification.RegistrationCore.CountMetric.hess_rho0
#print axioms Unification.RegistrationCore.CountMetric.rho0_not_nullCount
