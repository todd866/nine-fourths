import Unification.Geometry
import Unification.Geometry.FieldRegion

/-!
# A curved metric whose Ricci tensor is computed: `g = e^{2x⁰} η` on ℝᵈ

The metric `g_{ab}(x) = e^{2x⁰} η_{ab}`, `η = diag(−1, 1, …, 1)`, as a `Geometry.Metric d` on all of
`ℝᵈ`, with inverse `e^{−2x⁰} η`. It is the spatially flat Friedmann–Robertson–Walker metric in
conformal time `x⁰` with scale factor `a = e^{x⁰}` (COMPARISON: in proper time `t = e^{x⁰}`
this is `a ∝ t`). Everything below is computed from the repository's definitions
(`Geometry.gamma`, `Geometry.riemann`, `Geometry.ricci`, `Geometry.scalarCurvature`), whose
derivative `Geometry.D` is the Fréchet derivative of smooth functions.

**THEOREMS.**
* `D_w`: `∂_i e^{2x⁰} = 2 δ_{i0} e^{2x⁰}`.
* `gamma_eq`: the Christoffel symbols are the constants
  `Γ^a_{bc} = δ_{b0} δ_{ac} + δ_{c0} δ_{ab} + δ_{a0} η_{bc}`.
* `ricci_eq`: `R_{bt} = (d − 2)(η_{bt} + δ_{b0} δ_{t0})` in the coordinate basis.
* `scalar_eq`: the scalar curvature is `(d − 1)(d − 2) e^{−2x⁰}`.
-/

namespace Unification.Geometry.ConformalFRW

open Matrix Jacobson
open scoped ContDiff Topology

noncomputable section

variable {d : ℕ}

/-- Kronecker delta. -/
def δ (i j : Fin d) : ℝ := if i = j then 1 else 0

/-- The signature `η_{aa}`. -/
def eta (a : Fin d) : ℝ := if a.val = 0 then -1 else 1

theorem eta_sq (a : Fin d) : eta a * eta a = 1 := by unfold eta; split <;> norm_num

theorem eta_of_zero [NeZero d] : eta (0 : Fin d) = -1 := by simp [eta]

theorem eta_of_ne [NeZero d] {a : Fin d} (h : a ≠ 0) : eta a = 1 := by
  have : a.val ≠ 0 := fun h' => h (Fin.ext (by simpa using h'))
  simp [eta, this]

theorem η_apply (a b : Fin d) : minkowskiMatrix d a b = δ a b * eta a := by
  unfold minkowskiMatrix δ eta
  rw [Matrix.diagonal_apply]
  split_ifs <;> simp_all

/-- The time coordinate `x⁰` as a linear map. -/
def p0 [NeZero d] : (Fin d → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) 0

/-- `e^{c x⁰}` as a smooth scalar. -/
def expS [NeZero d] (c : ℝ) : Scalar d :=
  ⟨fun x => Real.exp (c * x 0),
    (show ContDiff ℝ ∞ (fun x : Vec d => Real.exp (c * x 0)) from
      Real.contDiff_exp.comp (contDiff_const.mul (p0 (d := d)).contDiff))⟩

theorem ev_expS [NeZero d] (c : ℝ) (x : Vec d) : ev x (expS c) = Real.exp (c * x 0) := rfl

theorem expS_mul [NeZero d] (c c' : ℝ) : expS (d := d) c * expS c' = expS (c + c') := by
  apply Subtype.ext; funext x
  change Real.exp (c * x 0) * Real.exp (c' * x 0) = Real.exp ((c + c') * x 0)
  rw [← Real.exp_add]; ring_nf

theorem expS_zero [NeZero d] : expS (d := d) 0 = 1 := by
  apply Subtype.ext; funext x
  change Real.exp (0 * x 0) = 1
  simp

theorem hasFDerivAt_expS [NeZero d] (c : ℝ) (x : Vec d) :
    HasFDerivAt (fun y : Vec d => Real.exp (c * y 0))
      (Real.exp (c * x 0) • (c • (p0 (d := d)))) x := by
  have h1 : HasFDerivAt (fun y : Vec d => c * p0 y) (c • (p0 (d := d))) x :=
    (p0 (d := d)).hasFDerivAt.const_mul c
  exact (Real.hasDerivAt_exp (c * x 0)).comp_hasFDerivAt x h1

/-- **THEOREM**. `∂_i e^{c x⁰} = c δ_{i0} e^{c x⁰}`. -/
theorem D_expS [NeZero d] (c : ℝ) (i : Fin d) :
    D i (expS c) = C (c * δ i 0) * expS c := by
  apply Subtype.ext; funext x
  change fderiv ℝ (fun y : Vec d => Real.exp (c * y 0)) x (Pi.single i 1) =
    c * δ i 0 * Real.exp (c * x 0)
  rw [(hasFDerivAt_expS c x).fderiv]
  by_cases h : i = 0
  · subst h; simp [p0, δ]; ring
  · simp [p0, δ, Pi.single_apply, h, Ne.symm h]

/-- **CONSTRUCTION**. The metric `e^{2x⁰} η` with inverse `e^{−2x⁰} η`. -/
def metric (d : ℕ) [NeZero d] : Metric d where
  g a b := expS 2 * C (minkowskiMatrix d a b)
  inv a b := expS (-2) * C (minkowskiMatrix d a b)
  symm a b := by rw [(minkowskiMatrix_isSymm d).apply b a]
  invSymm a b := by rw [(minkowskiMatrix_isSymm d).apply b a]
  inverse := by
    apply Matrix.ext; intro a b
    apply Subtype.ext; funext p
    let A : Tensor d := fun a b => expS 2 * C (minkowskiMatrix d a b)
    let B : Tensor d := fun a b => expS (-2) * C (minkowskiMatrix d a b)
    change ev p ((A * B) a b) = ev p ((1 : Tensor d) a b)
    rw [Matrix.mul_apply, map_sum]
    simp only [A, B, map_mul, ev_expS]
    have h : ∀ x : Fin d, Real.exp (2 * p 0) * ev p (C (minkowskiMatrix d a x)) *
        (Real.exp (-2 * p 0) * ev p (C (minkowskiMatrix d x b))) =
        minkowskiMatrix d a x * minkowskiMatrix d x b := fun x => by
      change Real.exp (2 * p 0) * minkowskiMatrix d a x *
        (Real.exp (-2 * p 0) * minkowskiMatrix d x b) = _
      have : Real.exp (2 * p 0) * Real.exp (-2 * p 0) = 1 := by
        rw [← Real.exp_add]; simp
      linear_combination (minkowskiMatrix d a x * minkowskiMatrix d x b) * this
    rw [Finset.sum_congr rfl fun x _ => h x, ← Matrix.mul_apply, minkowskiMatrix_mul_self]
    by_cases hab : a = b <;> simp [Matrix.one_apply, hab]

@[simp] theorem ev_C (p : Vec d) (r : ℝ) : ev p (C r) = r := rfl

theorem D_g [NeZero d] (i a c : Fin d) :
    D i ((metric d).g a c) = C (2 * δ i 0) * expS 2 * C (minkowskiMatrix d a c) := by
  change D i (expS 2 * C (minkowskiMatrix d a c)) = _
  rw [D_mul, D_expS, D_const, mul_zero, add_zero]

/-- The Christoffel symbols, as real numbers. -/
def γr [NeZero d] (a b c : Fin d) : ℝ := δ b 0 * δ a c + δ c 0 * δ a b + δ a 0 * minkowskiMatrix d b c

@[simp] theorem δ_self (a : Fin d) : δ a a = 1 := by simp [δ]

theorem δ_ne {a b : Fin d} (h : a ≠ b) : δ a b = 0 := by simp [δ, h]

theorem eta_mul_δ_zero [NeZero d] (a : Fin d) : eta a * δ a 0 = -δ a 0 := by
  by_cases h : a = 0
  · subst h; simp [δ, eta_of_zero]
  · simp [δ, h]

/-- **THEOREM** (the Christoffel symbols are constant). `Γ^a_{bc} = δ_{b0} δ_{ac} + δ_{c0} δ_{ab} +
δ_{a0} η_{bc}`. -/
theorem gamma_eq [NeZero d] (a b c : Fin d) : gamma (metric d) a b c = C (γr a b c) := by
  apply Subtype.ext; funext p
  change ev p (gamma (metric d) a b c) = γr a b c
  simp only [gamma, firstKind, D_g, map_sum, map_mul, map_add, map_sub, ev_C, ev_expS]
  change ∑ e, Real.exp (-2 * p 0) * minkowskiMatrix d a e * _ = _
  rw [Finset.sum_eq_single a]
  · have hx : Real.exp (-2 * p 0) * Real.exp (2 * p 0) = 1 := by rw [← Real.exp_add]; simp
    simp only [η_apply, δ_self, one_mul]
    unfold γr
    rw [η_apply]
    have h1 := eta_sq a
    have h2 := eta_mul_δ_zero a
    linear_combination
      (eta a * eta a * (δ b 0 * δ a c + δ c 0 * δ a b) - eta a * δ a 0 * δ b c * eta b) * hx +
      (δ b 0 * δ a c + δ c 0 * δ a b) * h1 - (δ b c * eta b) * h2
  · intro e _ he
    simp [η_apply, δ_ne (Ne.symm he)]
  · simp

theorem sum_γr_trace [NeZero d] (e : Fin d) : ∑ a, γr a a e = d * δ e 0 := by
  simp [γr, δ, η_apply, Finset.sum_add_distrib, mul_add, ite_mul, mul_ite, Finset.sum_ite_eq']
  split_ifs with h
  · subst h; rw [eta_of_zero]; ring
  · simp

theorem sum_γr_γr [NeZero d] (t b : Fin d) :
    ∑ a, ∑ e, γr a t e * γr e a b = (d + 2) * δ t 0 * δ b 0 + 2 * minkowskiMatrix d t b := by
  simp [γr, δ, η_apply, Finset.sum_add_distrib, mul_add, add_mul, ite_mul, mul_ite,
    Finset.sum_ite_eq']
  by_cases hb : b = 0 <;> by_cases ht : t = 0
  · subst hb; subst ht; simp [eta_of_zero]
  · subst hb; simp [ht, Ne.symm ht]
  · subst ht; simp [hb, Ne.symm hb]
  · simp [hb, ht, Ne.symm hb, Ne.symm ht]
    by_cases htb : t = b
    · subst htb; simp; ring
    · simp [htb, Ne.symm htb]

theorem sum_trace_γr [NeZero d] (t b : Fin d) :
    ∑ a, ∑ e, γr a a e * γr e t b = d * (2 * δ t 0 * δ b 0 + minkowskiMatrix d t b) := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_γr_trace]
  rw [Finset.sum_eq_single 0]
  · simp only [δ_self, mul_one, γr]
    rw [show δ (0 : Fin d) t = δ t 0 by simp [δ, eq_comm], show δ (0 : Fin d) b = δ b 0 by
      simp [δ, eq_comm]]
    ring
  · intro e _ he; simp [δ_ne he]
  · simp

/-- **THEOREM** (the Ricci tensor of the metric). `R_{bt} = (d − 2)(η_{bt} + δ_{b0} δ_{t0})` in the
coordinate basis, computed from `Geometry.ricci`. -/
theorem ricci_eq [NeZero d] (b t : Fin d) :
    ricci (metric d) b t = C (((d : ℝ) - 2) * (minkowskiMatrix d b t + δ b 0 * δ t 0)) := by
  apply Subtype.ext; funext p
  change ev p (ricci (metric d) b t) = ((d : ℝ) - 2) * (minkowskiMatrix d b t + δ b 0 * δ t 0)
  simp only [ricci, riemann, gamma_eq, D_const, map_sum, map_add, map_sub, map_mul, ev_C,
    map_zero, sub_self, zero_add, Finset.sum_sub_distrib]
  rw [sum_trace_γr, sum_γr_γr, (minkowskiMatrix_isSymm d).apply t b]
  ring

/-- **THEOREM** (the scalar curvature). `g^{ab} R_{ab} = (d − 1)(d − 2) e^{−2x⁰}`. -/
theorem scalar_eq [NeZero d] (p : Vec d) :
    ev p (scalarCurvature (metric d)) = ((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.exp (-2 * p 0) := by
  simp only [scalarCurvature, ricci_eq, map_sum, map_mul, ev_C]
  change ∑ a, ∑ b, Real.exp (-2 * p 0) * minkowskiMatrix d a b *
    (((d : ℝ) - 2) * (minkowskiMatrix d a b + δ a 0 * δ b 0)) = _
  have h : ∀ a, ∑ b, Real.exp (-2 * p 0) * minkowskiMatrix d a b *
      (((d : ℝ) - 2) * (minkowskiMatrix d a b + δ a 0 * δ b 0)) =
      Real.exp (-2 * p 0) * ((d : ℝ) - 2) * (1 + eta a * δ a 0) := fun a => by
    rw [Finset.sum_eq_single a]
    · rw [η_apply, δ_self]
      have := eta_sq a
      have hsq : δ a 0 * δ a 0 = δ a 0 := by unfold δ; split_ifs <;> simp
      linear_combination Real.exp (-2 * p 0) * ((d : ℝ) - 2) * this +
        Real.exp (-2 * p 0) * eta a * ((d : ℝ) - 2) * hsq
    · intro b _ hb; simp [η_apply, δ_ne (Ne.symm hb)]
    · simp
  rw [Finset.sum_congr rfl fun a _ => h a, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_eq_single (s := Finset.univ) (f := fun a => eta a * δ a 0) 0]
  · simp [eta_of_zero]; ring
  · intro b _ hb; simp [δ_ne hb]
  · simp

end

end Unification.Geometry.ConformalFRW
