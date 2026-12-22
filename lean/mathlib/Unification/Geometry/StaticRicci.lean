import Unification.Geometry.FrameGramSchmidt

/-!
# The Ricci tensor of an `x⁰`-independent diagonal metric, and strict null convergence for one that is not `e^{2φ} η`

For every smooth `U` on `ℝ^{n+1}`, `staticOf U` is the metric
`g = −e^{2U} (dx⁰)² + ∑_{i ≥ 1} (dx^i)²` (`FrameGramSchmidt.diagMetric` with `f = (U, 0, …, 0)`).
The formulas below assume `∂₀U = 0` (the components do not depend on the label `x⁰`).

**THEOREMS** (all computed from `Geometry.gamma` and `Geometry.ricci`, nothing supplied).
* `ev_gamma`, `gamma_eq`: `Γ^a_{bc} = δ_{a0} δ_{b0} ∂_c U + δ_{a0} δ_{c0} ∂_b U + δ_{b0} δ_{c0} e^{2U} ∂_a U`.
* `ricci_eq`: `R_{bt} = δ_{b0} δ_{t0} e^{2U} (ΔU + |∇U|²) − ∂_b∂_t U − ∂_b U ∂_t U`, with `Δ` and `|∇·|`
  the flat spatial ones. (With `N = e^U` this is `R₀₀ = N ΔN`, `R_{ij} = −∂_i∂_j N / N`.)
* For `U = ½ |x|²` (`FrameGramSchmidt.staticMetric`, `staticMetric_eq`):
  `static_form`: `g(v, v) = −e^{|x|²} (v⁰)² + |v_s|²`;
  `static_ricci_null`: on the null cone `Ric(v, v) ≥ (n − 1) |v_s|²` (Cauchy–Schwarz for the
  `−(v_s·x)²` term);
  `static_null_pos`: for `n ≥ 2`, `Ric(v, v) > 0` for every nonzero null `v` at every point.

So for `n ≥ 2` (`d ≥ 3`), `−e^{|x|²} (dx⁰)² + |dx|²` is a metric in `TimeSplit`, not of the form `e^{2φ} η` in the chart
(`FrameGramSchmidt.static_not_conformal`), with strict null convergence.
-/

namespace Unification.Geometry.StaticRicci

open Matrix Jacobson FrameGramSchmidt
open ConformallyFlat (eφ ev_eφ D_eφ)
open ConformalFRW (δ δ_self δ_ne η_apply eta_of_zero eta_of_ne ev_C)
open ConformalCongruence (coord ev_coord D_coord)
open scoped ContDiff

noncomputable section

variable {n : ℕ}

/-- The static metric `−e^{2U} (dx⁰)² + ∑ (dx^i)²`, as the diagonal metric with `f = (U, 0, …, 0)`. -/
def staticOf (U : Scalar (n + 1)) : Metric (n + 1) := diagMetric (Pi.single 0 U)

theorem staticMetric_eq : staticMetric (n := n) = staticOf halfRadiusSq := rfl

variable (U : Scalar (n + 1))

theorem ev_g (p : Vec (n + 1)) (a b : Fin (n + 1)) :
    ev p ((staticOf U).g a b) = δ a 0 * δ b 0 * (-Real.exp (2 * ev p U)) +
      (1 - δ a 0) * δ a b := by
  rw [staticOf, ev_diag_g, η_apply]
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a, rfl⟩
  · simp only [Pi.single_eq_same, δ_self, eta_of_zero]
    by_cases hb : b = 0
    · subst hb; simp
    · simp [δ_ne (Ne.symm hb), δ_ne hb]
  · simp [Fin.succ_ne_zero, δ_ne (Fin.succ_ne_zero a), eta_of_ne (Fin.succ_ne_zero a)]

theorem ev_diag_inv (f : Fin (n + 1) → Scalar (n + 1)) (x : Vec (n + 1)) (a b : Fin (n + 1)) :
    ev x ((diagMetric f).inv a b) = Real.exp (-2 * ev x (f a)) * minkowskiMatrix (n + 1) a b := rfl

theorem ev_inv (p : Vec (n + 1)) (a b : Fin (n + 1)) :
    ev p ((staticOf U).inv a b) = δ a 0 * δ b 0 * (-Real.exp (-2 * ev p U)) +
      (1 - δ a 0) * δ a b := by
  rw [staticOf, ev_diag_inv, η_apply]
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a, rfl⟩
  · simp only [Pi.single_eq_same, δ_self, eta_of_zero]
    by_cases hb : b = 0
    · subst hb; simp
    · simp [δ_ne (Ne.symm hb), δ_ne hb]
  · simp [Fin.succ_ne_zero, δ_ne (Fin.succ_ne_zero a), eta_of_ne (Fin.succ_ne_zero a)]

theorem g_eq (a b : Fin (n + 1)) :
    (staticOf U).g a b = C (δ a 0 * δ b 0) * (-eφ U 2) + C ((1 - δ a 0) * δ a b) := by
  apply Subtype.ext; funext p
  change ev p ((staticOf U).g a b) = ev p (C (δ a 0 * δ b 0) * (-eφ U 2) + C ((1 - δ a 0) * δ a b))
  rw [ev_g]; simp [ev_eφ]

theorem D_g (i a b : Fin (n + 1)) :
    D i ((staticOf U).g a b) = C (δ a 0 * δ b 0) * -(C 2 * eφ U 2 * D i U) := by
  rw [g_eq, map_add, D_mul, D_const, D_const, map_neg, D_eφ]; ring

theorem ev_D0 (hU0 : D 0 U = 0) (p : Vec (n + 1)) : ev p (D 0 U) = 0 := by rw [hU0, map_zero]

theorem ev_gamma (hU0 : D 0 U = 0) (p : Vec (n + 1)) (a b c : Fin (n + 1)) :
    ev p (gamma (staticOf U) a b c) = δ a 0 * δ b 0 * ev p (D c U) +
      δ a 0 * δ c 0 * ev p (D b U) + δ b 0 * δ c 0 * Real.exp (2 * ev p U) * ev p (D a U) := by
  have h0 := ev_D0 U hU0 p
  simp only [gamma, firstKind, map_sum, map_mul, map_add, map_sub, D_g, ev_C, ev_eφ, map_neg,
    ev_inv]
  rw [Finset.sum_eq_single a]
  · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨c, rfl⟩ <;>
    simp [δ_ne (Fin.succ_ne_zero _), h0, neg_mul, Real.exp_neg] <;>
    field_simp
  · intro e _ he
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a, rfl⟩
    · simp [δ_ne he]
    · simp [δ_ne (Fin.succ_ne_zero _), δ_ne (Ne.symm he)]
  · simp

theorem gamma_eq (hU0 : D 0 U = 0) (a b c : Fin (n + 1)) :
    gamma (staticOf U) a b c = C (δ a 0 * δ b 0) * D c U + C (δ a 0 * δ c 0) * D b U +
      C (δ b 0 * δ c 0) * eφ U 2 * D a U := by
  apply Subtype.ext; funext p
  change ev p (gamma (staticOf U) a b c) = ev p (C (δ a 0 * δ b 0) * D c U +
    C (δ a 0 * δ c 0) * D b U + C (δ b 0 * δ c 0) * eφ U 2 * D a U)
  rw [ev_gamma U hU0]; simp [ev_eφ]

theorem D_gamma (hU0 : D 0 U = 0) (i a b c : Fin (n + 1)) :
    D i (gamma (staticOf U) a b c) = C (δ a 0 * δ b 0) * D i (D c U) +
      C (δ a 0 * δ c 0) * D i (D b U) +
      C (δ b 0 * δ c 0) * (C 2 * eφ U 2 * D i U * D a U + eφ U 2 * D i (D a U)) := by
  rw [gamma_eq U hU0]
  simp only [map_add, D_mul, D_const, D_eφ]; ring

theorem ricci_eq (hU0 : D 0 U = 0) (p : Vec (n + 1)) (b t : Fin (n + 1)) :
    ev p (ricci (staticOf U) b t) = δ b 0 * δ t 0 * Real.exp (2 * ev p U) *
        (∑ i, ev p (D i (D i U)) + ∑ i, ev p (D i U) * ev p (D i U)) -
      ev p (D b (D t U)) - ev p (D b U) * ev p (D t U) := by
  have h0 := ev_D0 U hU0 p
  have hw0 : ∀ i, ev p (D i (D 0 U)) = 0 := fun i => by rw [hU0, map_zero, map_zero]
  have h0w : ∀ i, ev p (D 0 (D i U)) = 0 := fun i => by rw [D_comm, hw0]
  simp only [ricci, riemann, D_gamma U hU0, map_sum, map_add, map_sub, map_mul, ev_C, ev_eφ,
    ev_gamma U hU0]
  simp only [Fin.sum_univ_succ, δ_self, δ_ne (Fin.succ_ne_zero _), h0, hw0, h0w]
  simp only [zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_zero, zero_sub,
    Finset.sum_const_zero, D_comm t b]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_neg_distrib]
  set E := Real.exp (2 * ev p U)
  set S := ∑ x : Fin n, ev p (D x.succ U) * ev p (D x.succ U)
  have sum_c : ∀ c : ℝ, ∀ f : Fin n → ℝ, (∀ x, f x = c * (ev p (D x.succ U) * ev p (D x.succ U))) →
      ∑ x, f x = c * S := fun c f hf => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => hf x
  rw [sum_c (δ t 0 * δ b 0 * E)
      (fun x => ev p (D x.succ U) * (δ t 0 * δ b 0 * E * ev p (D x.succ U))) (fun x => by ring),
    sum_c (δ t 0 * δ b 0 * E)
      (fun x => δ t 0 * ev p (D x.succ U) * (δ b 0 * E * ev p (D x.succ U))) (fun x => by ring),
    sum_c (2 * E) (fun x => 2 * E * ev p (D x.succ U) * ev p (D x.succ U)) (fun x => by ring),
    sum_c (δ t 0 * δ b 0 * E)
      (fun x => δ t 0 * E * ev p (D x.succ U) * (δ b 0 * ev p (D x.succ U))) (fun x => by ring)]
  ring

/-! ## The example `U = ½ |x|²` -/

theorem U_eq : halfRadiusSq (n := n) = C (1 / 2) * ∑ k : Fin n, coord k.succ * coord k.succ := by
  apply Subtype.ext; funext p
  change (1 / 2 : ℝ) * ∑ i : Fin n, p i.succ * p i.succ =
    ev p (C (1 / 2) * ∑ k : Fin n, coord k.succ * coord k.succ)
  simp [map_sum, ev_coord]

theorem D_U (i : Fin (n + 1)) :
    D i (halfRadiusSq (n := n)) = ∑ k : Fin n, C (δ k.succ i) * coord k.succ := by
  apply Subtype.ext; funext p
  change ev p (D i halfRadiusSq) = ev p (∑ k : Fin n, C (δ k.succ i) * coord k.succ)
  rw [U_eq]
  simp only [D_mul, D_const, map_sum, D_coord, zero_mul, zero_add, map_add, map_mul, ev_C,
    ev_coord, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem DD_U (i j : Fin (n + 1)) :
    D i (D j (halfRadiusSq (n := n))) = ∑ k : Fin n, C (δ k.succ j) * C (δ k.succ i) := by
  rw [D_U, map_sum]
  simp only [D_mul, D_const, D_coord, zero_mul, zero_add]

theorem D0_U : D 0 (halfRadiusSq (n := n)) = 0 := by
  rw [D_U]; simp [δ_ne (Fin.succ_ne_zero _), C_zero]

theorem ev_D_U_succ (p : Vec (n + 1)) (j : Fin n) : ev p (D j.succ (halfRadiusSq (n := n))) = p j.succ := by
  rw [D_U, map_sum, Finset.sum_eq_single j]
  · simp [ev_coord]
  · intro k _ hk; simp [δ_ne (fun e => hk (Fin.succ_inj.mp e))]
  · simp

theorem ev_DD_U_succ (p : Vec (n + 1)) (i j : Fin n) :
    ev p (D i.succ (D j.succ (halfRadiusSq (n := n)))) = δ i j := by
  rw [DD_U, map_sum, Finset.sum_eq_single j]
  · by_cases h : i = j
    · subst h; simp
    · simp [δ_ne (fun e => h (Fin.succ_inj.mp e).symm), δ_ne h]
  · intro k _ hk; simp [δ_ne (fun e => hk (Fin.succ_inj.mp e))]
  · simp

theorem quad_eq (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (v : Vec (n + 1)) :
    v ⬝ᵥ (A *ᵥ v) = ∑ a, ∑ b, v a * A a b * v b := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **THEOREM**. The metric form of `−e^{|x|²} (dx⁰)² + |dx|²`: `g(v, v) = −e^{|x|²} (v⁰)² + ∑ (v^k)²`. -/
theorem static_form (x v : Vec (n + 1)) :
    metricForm (staticOf (halfRadiusSq (n := n))) x v v =
      -(Real.exp (2 * ev x halfRadiusSq) * (v 0 * v 0)) + ∑ k : Fin n, v k.succ * v k.succ := by
  unfold metricForm
  rw [quad_eq]
  simp only [atPoint, ev_g, Fin.sum_univ_succ, δ_self, δ_ne (Fin.succ_ne_zero _), zero_mul,
    mul_zero, sub_zero, one_mul, mul_one, add_zero, zero_add, sub_self, Finset.sum_const_zero]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · rw [δ_self]; ring
    · intro l _ hl; rw [δ_ne (fun e => hl (Fin.succ_inj.mp e).symm)]; ring
    · simp

/-- **THEOREM** (strict null convergence of the static metric, with a bound). For
`g = −e^{|x|²} (dx⁰)² + |dx|²` on `ℝ^{n+1}`, every `g`-null `v` has
`Ric(v, v) ≥ (n − 1) ∑_k (v^k)²` (strictness for `n ≥ 2` is `static_null_pos`). -/
theorem static_ricci_null (x v : Vec (n + 1))
    (hn : metricForm (staticOf (halfRadiusSq (n := n))) x v v = 0) :
    ((n : ℝ) - 1) * ∑ k : Fin n, v k.succ * v k.succ ≤
      v ⬝ᵥ (atPoint x (ricci (staticOf (halfRadiusSq (n := n)))) *ᵥ v) := by
  have h0 := ev_D0 _ D0_U x
  have hw0 : ∀ i, ev x (D i (D 0 (halfRadiusSq (n := n)))) = 0 := fun i => by
    rw [D0_U, map_zero, map_zero]
  have h0w : ∀ i, ev x (D 0 (D i (halfRadiusSq (n := n)))) = 0 := fun i => by rw [D_comm, hw0]
  rw [quad_eq]
  simp only [atPoint, ricci_eq _ D0_U]
  simp only [Fin.sum_univ_succ, δ_self, δ_ne (Fin.succ_ne_zero _), h0, hw0, h0w, ev_D_U_succ,
    ev_DD_U_succ, zero_mul, mul_zero, sub_zero, one_mul, mul_one, zero_add, zero_sub]
  rw [static_form] at hn
  set E := Real.exp (2 * ev x (halfRadiusSq (n := n)))
  set V := ∑ k : Fin n, v k.succ * v k.succ
  set X := ∑ k : Fin n, x k.succ * x k.succ
  set P := ∑ k : Fin n, v k.succ * x k.succ
  have hδ : ∑ i : Fin n, δ i i = n := by simp
  have hrow : ∀ k : Fin n, ∑ l : Fin n, v k.succ * (-δ k l - x k.succ * x l.succ) * v l.succ =
      -(v k.succ * v k.succ) - v k.succ * x k.succ * P := fun k => by
    have e : ∀ l : Fin n, v k.succ * (-δ k l - x k.succ * x l.succ) * v l.succ =
        -(δ k l * (v k.succ * v l.succ)) + -(v k.succ * x k.succ) * (v l.succ * x l.succ) :=
      fun l => by ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_eq_single k]
    · rw [δ_self]; ring
    · intro l _ hl; rw [δ_ne (Ne.symm hl)]; ring
    · simp
  simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    neg_zero, mul_zero, zero_mul, add_zero, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, ← Finset.sum_mul]
  have hcs : P * P ≤ V * X := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k : Fin n => v k.succ)
      (fun k => x k.succ)
    simp only [sq] at this
    exact this
  have hE : E * (v 0 * v 0) = V := by linarith
  have hV : ∑ k : Fin n, v k.succ * v k.succ = V := rfl
  have hP : ∑ k : Fin n, v k.succ * x k.succ = P := rfl
  have h1 : v 0 * (E * ((n : ℝ) + X)) * v 0 = ((n : ℝ) + X) * V := by rw [← hE]; ring
  rw [hV, hP, h1]
  nlinarith [hcs]

/-- **THEOREM** (strict null convergence of the static metric). For `n ≥ 2` (`d = n + 1 ≥ 3`):
`Ric(v, v) > 0` for every nonzero `g`-null `v` at every point of `ℝ^{n+1}`. -/
theorem static_null_pos (hn2 : 2 ≤ n) (x v : Vec (n + 1)) (hv : v ≠ 0)
    (hn : metricForm (staticOf (halfRadiusSq (n := n))) x v v = 0) :
    0 < v ⬝ᵥ (atPoint x (ricci (staticOf (halfRadiusSq (n := n)))) *ᵥ v) := by
  refine lt_of_lt_of_le ?_ (static_ricci_null x v hn)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  refine mul_pos hn1 ?_
  rw [static_form] at hn
  by_contra hV
  push Not at hV
  have hV0 : ∑ k : Fin n, v k.succ * v k.succ = 0 :=
    le_antisymm hV (Finset.sum_nonneg fun k _ => mul_self_nonneg _)
  have hk : ∀ k : Fin n, v k.succ = 0 := fun k => by
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (v k.succ))).mp hV0 k
      (Finset.mem_univ _)
    exact mul_self_eq_zero.mp this
  have h00 : v 0 * v 0 = 0 := by
    have hE := Real.exp_pos (2 * ev x (halfRadiusSq (n := n)))
    rw [hV0, add_zero, neg_eq_zero] at hn
    rcases mul_eq_zero.mp hn with h | h
    · exact absurd h hE.ne'
    · exact h
  apply hv
  funext a
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a, rfl⟩
  · exact mul_self_eq_zero.mp h00
  · exact hk a

end

end Unification.Geometry.StaticRicci

#print axioms Unification.Geometry.StaticRicci.staticOf
#print axioms Unification.Geometry.StaticRicci.staticMetric_eq
#print axioms Unification.Geometry.StaticRicci.ev_g
#print axioms Unification.Geometry.StaticRicci.ev_diag_inv
#print axioms Unification.Geometry.StaticRicci.ev_inv
#print axioms Unification.Geometry.StaticRicci.g_eq
#print axioms Unification.Geometry.StaticRicci.D_g
#print axioms Unification.Geometry.StaticRicci.ev_D0
#print axioms Unification.Geometry.StaticRicci.ev_gamma
#print axioms Unification.Geometry.StaticRicci.gamma_eq
#print axioms Unification.Geometry.StaticRicci.D_gamma
#print axioms Unification.Geometry.StaticRicci.ricci_eq
#print axioms Unification.Geometry.StaticRicci.U_eq
#print axioms Unification.Geometry.StaticRicci.D_U
#print axioms Unification.Geometry.StaticRicci.DD_U
#print axioms Unification.Geometry.StaticRicci.D0_U
#print axioms Unification.Geometry.StaticRicci.ev_D_U_succ
#print axioms Unification.Geometry.StaticRicci.ev_DD_U_succ
#print axioms Unification.Geometry.StaticRicci.quad_eq
#print axioms Unification.Geometry.StaticRicci.static_form
#print axioms Unification.Geometry.StaticRicci.static_ricci_null
#print axioms Unification.Geometry.StaticRicci.static_null_pos
