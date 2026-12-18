import Unification.Geometry
import Unification.Geometry.FieldRegion
import Unification.Geometry.SmoothRegion

/-!
# A curved metric whose Ricci tensor is computed: `g = e^{2x⁰} η` on ℝᵈ

The metric `g_{ab}(x) = e^{2x⁰} η_{ab}`, `η = diag(−1, 1, …, 1)`, as a `Geometry.Metric d` on all of
`ℝᵈ`, with inverse `e^{−2x⁰} η`. `x⁰` is a chart label. COMPARISON (textbook FRW): this is the
spatially flat Friedmann–Robertson–Walker metric with scale factor `a = e^{x⁰}`, `x⁰` read as
conformal time; the comoving observers' clocks count `t = e^{x⁰}`, so `a ∝ t` on those clocks.
Everything below is computed from the repository's definitions (`Geometry.gamma`,
`Geometry.riemann`, `Geometry.ricci`, `Geometry.scalarCurvature`), whose derivative `Geometry.D`
is the Fréchet derivative of smooth functions.

**THEOREMS (the metric).**
* `D_expS`, `D_g`: `∂_i e^{c x⁰} = c δ_{i0} e^{c x⁰}`, hence the derivative of `g`.
* `gamma_eq`: the Christoffel symbols are the constants
  `Γ^a_{bc} = δ_{b0} δ_{ac} + δ_{c0} δ_{ab} + δ_{a0} η_{bc}`.
* `ricci_eq`: `R_{bt} = (d − 2)(η_{bt} + δ_{b0} δ_{t0})` in the coordinate basis.
* `scalar_eq`: the scalar curvature is `(d − 1)(d − 2) e^{−2x⁰}`.

**THEOREMS (the frame region).** In the orthonormal frame `ê_a = e^{−x⁰} ∂_a`
(`frame_orthonormal`), smooth fields form the submodules `smoothScalars`, `smoothTensors`; the
operators are `extDerivF` (`e^{−x⁰} ∂_b`) and `divF` (frame components of the Levi-Civita
divergence `Geometry.divTensor`).
* `lift_Rhat`, `trace_Rhat`: `R̂ = e^{−2x⁰} R` is the metric's Ricci tensor in the frame; its
  trace is the scalar curvature. `Rhat_apply`: `R̂ = (d − 2) e^{−2x⁰}(η + ê₀ê₀)`.
* `bianchi`: `div R̂ = ½ extDeriv (tr R̂)`, from `Geometry.contracted_bianchi_chart`.
* `metric_compat` (from `Geometry.div_scalar_metric`) and `connected` (mean-value theorem).
* `extDeriv_trace_ne_zero`, `div_Rhat_ne_zero`, `Rhat_ne_time`: none of this is `0 = 0`.
* `quad_Rhat`, `quad_Rhat_pos`: `k·R̂ k = (d − 2) e^{−2x⁰}(k·η k + k₀²)`, strictly positive on
  the null cone when `d ≥ 3`.

**THEOREMS (the matter).** `fluidT`: a perfect fluid at rest in the frame with
`ρ = (d − 1)(d − 2) e^{−2x⁰}/(2α)` and `p = −(d − 2)(d − 3) e^{−2x⁰}/(2α)`.
* `einstein_eq`: `α T̂ = R̂ − ½ (tr R̂) η` exactly, at every point, `Λ = 0`.
* `conservation`: `div T̂ = 0`, derived from `einstein_eq`, `bianchi` and `metric_compat`
  (`Jacobson.field_conservation_of_einstein`).
* `geom`: the `FieldDiffGeom` on `ℝᵈ` assembled from these; every field is a theorem about the
  metric except `T`, which is the fluid fixed by `einstein_eq`.
* `quad_Rhat_null`: on the null cone `k·R̂ k = α k·T̂ k`.

**NOT SHOWN.** That the fluid is produced by anything upstream of the field equation: `ρ` and
`p` are read off from the computed curvature (COMPARISON: these are the Friedmann equations, with
`w = p/ρ = −1/3` in `d = 4`).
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

/-- The coordinate `x⁰` as a linear map. -/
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

/-! ## The orthonormal frame and the frame region -/

/-- **THEOREM** (the frame `ê_a = e^{−x⁰} ∂_a` is orthonormal). `g(ê_a, ê_b) = e^{−2x⁰} g_{ab} = η_{ab}`. -/
theorem frame_orthonormal [NeZero d] (x : Vec d) (a b : Fin d) :
    ev x (expS (-2) * (metric d).g a b) = minkowskiMatrix d a b := by
  change Real.exp (-2 * x 0) * (Real.exp (2 * x 0) * minkowskiMatrix d a b) = _
  rw [← mul_assoc, ← Real.exp_add]; simp

theorem divTensor_add (m : Metric d) (A B : Tensor d) (b : Fin d) :
    divTensor m (A + B) b = divTensor m A b + divTensor m B b := by
  unfold divTensor
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.add_apply, map_add]
  have h : (∑ e, (gamma m e i a * (A e b + B e b) + gamma m e i b * (A a e + B a e))) =
      (∑ e, (gamma m e i a * A e b + gamma m e i b * A a e)) +
        ∑ e, (gamma m e i a * B e b + gamma m e i b * B a e) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun e _ => by ring
  rw [h]; ring

theorem divTensor_mulC (m : Metric d) (r : ℝ) (A : Tensor d) (b : Fin d) :
    divTensor m (fun a c => C r * A a c) b = C r * divTensor m A b := by
  unfold divTensor
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [D_mul, D_const, zero_mul, zero_add]
  have h : (∑ e, (gamma m e i a * (C r * A e b) + gamma m e i b * (C r * A a e))) =
      C r * ∑ e, (gamma m e i a * A e b + gamma m e i b * A a e) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
  rw [h]; ring

section Region

variable [NeZero d]

/-- Smooth scalar fields on `ℝᵈ`. -/
def smoothScalars (d : ℕ) : Submodule ℝ (Vec d → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  zero_mem' := (contDiff_const : ContDiff ℝ ∞ (fun _ : Vec d => (0 : ℝ)))
  add_mem' := fun {f g} hf hg => (show ContDiff ℝ ∞ f from hf).add (show ContDiff ℝ ∞ g from hg)
  smul_mem' := fun c f hf => (show ContDiff ℝ ∞ f from hf).const_smul c

/-- Smooth tensor fields on `ℝᵈ` (frame components). -/
def smoothTensors (d : ℕ) : Submodule ℝ (Vec d → Matrix (Fin d) (Fin d) ℝ) where
  carrier := {A | ∀ a b, (fun x => A x a b) ∈ smoothScalars d}
  zero_mem' := fun _ _ => (smoothScalars d).zero_mem
  add_mem' := fun {A B} hA hB a b => (smoothScalars d).add_mem (hA a b) (hB a b)
  smul_mem' := fun c A hA a b => (smoothScalars d).smul_mem c (hA a b)

/-- A smooth field as an element of `Geometry.Scalar d`. -/
def toS (f : smoothScalars d) : Scalar d := ⟨f.1, f.2⟩

/-- The coordinate components `A_{ab} = e^{2x⁰} Â_{ab}` of a tensor with frame components `Â`. -/
def lift (A : smoothTensors d) : Tensor d := fun a b => expS 2 * ⟨fun x => A.1 x a b, A.2 a b⟩

theorem minkowskiTrace_eq_sum' (A : Matrix (Fin d) (Fin d) ℝ) :
    minkowskiTrace A = ∑ a, eta a * A a a :=
  SmoothRegion.minkowskiTrace_eq_sum A

theorem trace_mem (A : Vec d → Matrix (Fin d) (Fin d) ℝ) (hA : A ∈ smoothTensors d) :
    (fun x => minkowskiTrace (A x)) ∈ smoothScalars d := by
  have : (fun x => minkowskiTrace (A x)) = ∑ a, eta a • (fun x => A x a a) := by
    funext x; rw [minkowskiTrace_eq_sum', Finset.sum_apply]; rfl
  rw [this]
  exact Submodule.sum_mem _ fun a _ => (smoothScalars d).smul_mem _ (hA a a)

theorem metric_mem (f : Vec d → ℝ) (hf : f ∈ smoothScalars d) :
    scalarMetricField d f ∈ smoothTensors d := by
  intro a b
  have : (fun x => scalarMetricField d f x a b) = minkowskiMatrix d a b • f := by
    funext x; simp [scalarMetricField, mul_comm]
  rw [this]; exact (smoothScalars d).smul_mem _ hf

/-- **DEFINITION**. The frame differential `(ê_b f) = e^{−x⁰} ∂_b f`, with `∂_b` the Fréchet
derivative (`Geometry.D`). -/
def extDerivF : smoothScalars d →ₗ[ℝ] (Vec d → Vec d) where
  toFun f x b := ev x (expS (-1) * D b (toS f))
  map_add' f g := by
    funext x b
    change ev x (expS (-1) * D b (toS f + toS g)) = _
    rw [map_add, mul_add, map_add]; rfl
  map_smul' c f := by
    funext x b
    have h : toS (c • f) = C c * toS f := rfl
    change ev x (expS (-1) * D b (toS (c • f))) = c * ev x (expS (-1) * D b (toS f))
    rw [h, D_mul, D_const, zero_mul, zero_add]
    simp only [map_mul, ev_C]; ring

/-- **DEFINITION**. The frame divergence: the frame components `e^{−x⁰} ∇^a A_{ab}` of the
Levi-Civita divergence (`Geometry.divTensor`) of the tensor whose frame components are `Â`. -/
def divF : smoothTensors d →ₗ[ℝ] (Vec d → Vec d) where
  toFun A x b := ev x (expS (-1) * divTensor (metric d) (lift A) b)
  map_add' A B := by
    funext x b
    have h : lift (A + B) = lift A + lift B := by
      refine Matrix.ext fun a c => ?_
      change expS 2 * _ = expS 2 * _ + expS 2 * _
      rw [← mul_add]; rfl
    change ev x (expS (-1) * divTensor (metric d) (lift (A + B)) b) = _
    rw [h, divTensor_add, mul_add, map_add]; rfl
  map_smul' c A := by
    funext x b
    have h : lift (c • A) = fun a e => C c * lift A a e := by
      funext a e; change expS 2 * _ = C c * (expS 2 * _)
      rw [mul_left_comm]; rfl
    change ev x (expS (-1) * divTensor (metric d) (lift (c • A)) b) =
      c * ev x (expS (-1) * divTensor (metric d) (lift A) b)
    rw [h, divTensor_mulC]
    simp only [map_mul, ev_C]; ring

/-- **THEOREM** (metric compatibility, from the metric). `div (f η) = extDeriv f`: the coordinate
form is `Geometry.div_scalar_metric`. -/
theorem metric_compat (f : Vec d → ℝ) (hf : f ∈ smoothScalars d) :
    divF ⟨scalarMetricField d f, metric_mem f hf⟩ = extDerivF ⟨f, hf⟩ := by
  funext x b
  have h : lift ⟨scalarMetricField d f, metric_mem f hf⟩ = toS ⟨f, hf⟩ • (metric d).g := by
    refine Matrix.ext fun a c => ?_
    apply Subtype.ext; funext y
    change Real.exp (2 * y 0) * (f y * minkowskiMatrix d a c) =
      f y * (Real.exp (2 * y 0) * minkowskiMatrix d a c)
    ring
  change ev x (expS (-1) * divTensor (metric d) (lift _) b) = ev x (expS (-1) * D b (toS _))
  rw [h, div_scalar_metric]

/-- **THEOREM** (connectedness, with real derivatives). A smooth field on `ℝᵈ` whose frame
differential vanishes is constant. -/
theorem connected (f : Vec d → ℝ) (hf : f ∈ smoothScalars d) (h0 : extDerivF ⟨f, hf⟩ = 0) :
    ∃ c : ℝ, ∀ x, f x = c := by
  have hdiff : Differentiable ℝ f := (show ContDiff ℝ ∞ f from hf).differentiable (by simp)
  have hz : ∀ x, fderiv ℝ f x = 0 := fun x => by
    apply SmoothRegion.clm_eq_zero_of_single
    intro b
    have h := congrFun (congrFun h0 x) b
    change ev x (expS (-1)) * ev x (D b (toS ⟨f, hf⟩)) = 0 at h
    rw [ev_expS] at h
    exact (mul_eq_zero.1 h).resolve_left (Real.exp_pos _).ne'
  exact ⟨f 0, fun x => is_const_of_fderiv_eq_zero hdiff hz x 0⟩

/-! ### The curvature: frame components of the metric's Ricci tensor -/

/-- The Ricci tensor in the orthonormal frame: `R̂_{ab} = e^{−2x⁰} R_{ab}`. -/
def Rhat (x : Vec d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b => ev x (expS (-2) * ricci (metric d) a b)

theorem Rhat_mem : Rhat ∈ smoothTensors d := fun a b => (expS (-2) * ricci (metric d) a b).2

/-- **THEOREM**. The coordinate tensor with frame components `R̂` is the metric's Ricci tensor. -/
theorem lift_Rhat : lift ⟨Rhat, Rhat_mem⟩ = ricci (metric d) := by
  refine Matrix.ext fun a b => ?_
  change expS 2 * (expS (-2) * ricci (metric d) a b) = _
  rw [← mul_assoc, expS_mul, show (2 : ℝ) + -2 = 0 by norm_num, expS_zero, one_mul]

/-- **THEOREM**. `tr_η R̂ = g^{ab} R_{ab}`: the frame trace is the scalar curvature. -/
theorem trace_Rhat (x : Vec d) : minkowskiTrace (Rhat x) = ev x (scalarCurvature (metric d)) := by
  rw [minkowskiTrace_eq_sum']
  simp only [scalarCurvature, map_sum, map_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · change eta a * (Real.exp (-2 * x 0) * ev x (ricci (metric d) a a)) =
      Real.exp (-2 * x 0) * minkowskiMatrix d a a * ev x (ricci (metric d) a a)
    rw [η_apply, δ_self]; ring
  · intro b _ hb
    change Real.exp (-2 * x 0) * minkowskiMatrix d a b * _ = 0
    rw [η_apply, δ_ne (Ne.symm hb)]; ring
  · simp

theorem traceRhat_mem : (fun x => minkowskiTrace (Rhat x)) ∈ smoothScalars d :=
  trace_mem _ Rhat_mem

theorem toS_traceRhat : toS ⟨_, traceRhat_mem⟩ = scalarCurvature (metric d) := by
  apply Subtype.ext; funext x; exact trace_Rhat x

/-- **THEOREM** (the contracted Bianchi identity, from the metric). `div R̂ = ½ extDeriv (tr_η R̂)`.
The proof is `Geometry.contracted_bianchi_chart` for the metric's own Ricci tensor; nothing is
chosen. -/
theorem bianchi :
    divF ⟨Rhat, Rhat_mem⟩ = (1 / 2 : ℝ) • extDerivF ⟨_, traceRhat_mem (d := d)⟩ := by
  funext x b
  change ev x (expS (-1) * divTensor (metric d) (lift _) b) =
    (1 / 2 : ℝ) * ev x (expS (-1) * D b (toS ⟨_, traceRhat_mem⟩))
  rw [lift_Rhat, contracted_bianchi_chart, toS_traceRhat]
  simp only [map_mul, ev_C]; ring

/-- **THEOREM**. In the frame, `R̂_{ab} = (d − 2) e^{−2x⁰} (η_{ab} + δ_{a0} δ_{b0})`. -/
theorem Rhat_apply (x : Vec d) (a b : Fin d) :
    Rhat x a b = ((d : ℝ) - 2) * Real.exp (-2 * x 0) * (minkowskiMatrix d a b + δ a 0 * δ b 0) := by
  change ev x (expS (-2) * ricci (metric d) a b) = _
  rw [ricci_eq, map_mul, ev_C, ev_expS]; ring

/-- **THEOREM**. `tr_η R̂ = (d − 1)(d − 2) e^{−2x⁰}`. -/
theorem trace_Rhat_eq (x : Vec d) :
    minkowskiTrace (Rhat x) = ((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.exp (-2 * x 0) := by
  rw [trace_Rhat, scalar_eq]

end Region

/-! ## The matter: a perfect fluid, and the field equation -/

section Fluid

variable [NeZero d] (α : ℝ)

/-- The fluid's energy density in the frame: `ρ = (d − 1)(d − 2) e^{−2x⁰} / (2α)`. -/
def ρ (x : Vec d) : ℝ := ((d : ℝ) - 1) * ((d : ℝ) - 2) / (2 * α) * Real.exp (-2 * x 0)

/-- The fluid's pressure in the frame: `p = −(d − 2)(d − 3) e^{−2x⁰} / (2α)`. -/
def pr (x : Vec d) : ℝ := -(((d : ℝ) - 2) * ((d : ℝ) - 3)) / (2 * α) * Real.exp (-2 * x 0)

/-- A perfect fluid at rest in the frame: `T̂ = (ρ + p) u u + p η`, `u = ê₀`. -/
def fluidT (x : Vec d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b => (ρ α x + pr α x) * (δ a 0 * δ b 0) + pr α x * minkowskiMatrix d a b

theorem fluidT_mem : fluidT α ∈ smoothTensors d := by
  intro a b
  have h : (fun x => fluidT α x a b) =
      ((((d : ℝ) - 1) * ((d : ℝ) - 2) / (2 * α) - ((d : ℝ) - 2) * ((d : ℝ) - 3) / (2 * α)) *
          (δ a 0 * δ b 0) -
        ((d : ℝ) - 2) * ((d : ℝ) - 3) / (2 * α) * minkowskiMatrix d a b) •
        (fun x : Vec d => Real.exp (-2 * x 0)) := by
    funext x
    simp only [fluidT, ρ, pr, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h]
  exact (smoothScalars d).smul_mem _ (expS (-2)).2

/-- **THEOREM** (the field equation holds). With the Ricci tensor computed from the metric,
`α T̂ = R̂ − ½ (tr_η R̂) η` at every point (`Λ = 0`). -/
theorem einstein_eq (hα : α ≠ 0) (x : Vec d) :
    α • fluidT α x = Rhat x - ((1 / 2 : ℝ) * minkowskiTrace (Rhat x)) • minkowskiMatrix d := by
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, fluidT, Matrix.of_apply, ρ, pr,
    Rhat_apply, trace_Rhat_eq]
  field_simp
  ring

/-- **THEOREM** (conservation, derived). `div T̂ = 0` follows from the field equation, the
metric's contracted Bianchi identity (`bianchi`) and metric compatibility. -/
theorem conservation (hα : α ≠ 0) : divF ⟨fluidT (d := d) α, fluidT_mem α⟩ = 0 :=
  field_conservation_of_einstein (smoothScalars d) (smoothTensors d) trace_mem metric_mem divF
    extDerivF metric_compat Rhat Rhat_mem bianchi (fluidT α) (fluidT_mem α) hα (einstein_eq α hα)

/-- **CONSTRUCTION** (the metric region). `ℝᵈ` with the frame operators of the metric
`e^{2x⁰} η`, the fluid `T̂` and the metric's Ricci tensor `R̂`. Conservation is derived from the
field equation and the Bianchi identity; the Bianchi identity, metric compatibility and
connectedness are proved from the metric and real derivatives. -/
def geom (hα : α ≠ 0) : FieldDiffGeom (Vec d) d where
  T := fluidT α
  R := Rhat
  scalars := smoothScalars d
  tensors := smoothTensors d
  T_mem := fluidT_mem α
  R_mem := Rhat_mem
  trace_mem := trace_mem
  metric_mem := metric_mem
  div := divF
  extDeriv := extDerivF
  div_T_eq_zero := conservation α hα
  contracted_bianchi := bianchi
  div_scalar_metric := metric_compat
  connected_const := connected

/-! ### The fields and the identities are not trivial -/

theorem fluidT_zero_zero (x : Vec d) : fluidT α x 0 0 = ρ α x := by
  simp only [fluidT, Matrix.of_apply, δ_self, η_apply, eta_of_zero]; ring

omit [NeZero d] in
theorem d_sub_two_pos (hd : 3 ≤ d) : (0 : ℝ) < (d : ℝ) - 2 := by
  have : (3 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

omit [NeZero d] in
theorem d_sub_one_pos (hd : 3 ≤ d) : (0 : ℝ) < (d : ℝ) - 1 := by
  have : (3 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

/-- **THEOREM**. The fluid's density changes along `x⁰`: `T̂` is not constant. -/
theorem fluidT_ne_time (hd : 3 ≤ d) (hα : 0 < α) :
    fluidT (d := d) α 0 ≠ fluidT α (Pi.single 0 1) := by
  intro h
  have := congrFun (congrFun h 0) 0
  rw [fluidT_zero_zero, fluidT_zero_zero] at this
  simp only [ρ, Pi.zero_apply, Pi.single_eq_same, mul_zero, Real.exp_zero, mul_one] at this
  have h1 := d_sub_two_pos hd; have h2 := d_sub_one_pos hd
  have hK : 0 < ((d : ℝ) - 1) * ((d : ℝ) - 2) / (2 * α) := by positivity
  have h3 : Real.exp (-2) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  nlinarith [mul_pos hK (sub_pos.2 h3)]

/-- **THEOREM**. The curvature changes along `x⁰`: `R̂` is not constant. -/
theorem Rhat_ne_time (hd : 3 ≤ d) : Rhat (0 : Vec d) ≠ Rhat (Pi.single 0 1) := by
  intro h
  have := congrArg minkowskiTrace h
  rw [trace_Rhat_eq, trace_Rhat_eq] at this
  simp only [Pi.zero_apply, Pi.single_eq_same, mul_zero, Real.exp_zero, mul_one] at this
  have h1 := d_sub_two_pos hd; have h2 := d_sub_one_pos hd
  have hK : 0 < ((d : ℝ) - 1) * ((d : ℝ) - 2) := by positivity
  have h3 : Real.exp (-2) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  nlinarith [mul_pos hK (sub_pos.2 h3)]

theorem scalarCurvature_eq_S :
    scalarCurvature (metric d) = C (((d : ℝ) - 1) * ((d : ℝ) - 2)) * expS (-2) := by
  apply Subtype.ext; funext x
  exact scalar_eq x

/-- **THEOREM**. `ê₀ (tr_η R̂) = −2 (d − 1)(d − 2) e^{−3x⁰}`. -/
theorem extDeriv_trace_zero (x : Vec d) :
    extDerivF ⟨_, traceRhat_mem (d := d)⟩ x 0 =
      -2 * (((d : ℝ) - 1) * ((d : ℝ) - 2)) * Real.exp (-x 0) * Real.exp (-2 * x 0) := by
  change ev x (expS (-1) * D 0 (toS ⟨_, traceRhat_mem⟩)) = _
  rw [toS_traceRhat, scalarCurvature_eq_S, D_mul, D_const, zero_mul, zero_add, D_expS]
  simp only [map_mul, ev_C, ev_expS, δ_self]
  ring_nf

/-- **THEOREM** (Bianchi is not `0 = 0`). The differential of `tr_η R̂` is nowhere zero. -/
theorem extDeriv_trace_ne_zero (hd : 3 ≤ d) : extDerivF ⟨_, traceRhat_mem (d := d)⟩ ≠ 0 := by
  intro h
  have h' := congrFun (congrFun h 0) 0
  rw [extDeriv_trace_zero] at h'
  simp only [Pi.zero_apply, neg_zero, mul_zero, Real.exp_zero, mul_one] at h'
  have h1 := d_sub_two_pos hd; have h2 := d_sub_one_pos hd
  have hK : 0 < ((d : ℝ) - 1) * ((d : ℝ) - 2) := by positivity
  linarith

/-- **THEOREM**. `div R̂ ≠ 0`. -/
theorem div_Rhat_ne_zero (hd : 3 ≤ d) : divF ⟨Rhat, Rhat_mem (d := d)⟩ ≠ 0 := by
  rw [bianchi]
  intro h
  apply extDeriv_trace_ne_zero hd
  have := congrArg (fun v => (2 : ℝ) • v) h
  simpa [smul_smul] using this

/-! ### Null convergence -/

theorem quad_Rhat (x : Vec d) (k : Vec d) :
    k ⬝ᵥ (Rhat x *ᵥ k) =
      ((d : ℝ) - 2) * Real.exp (-2 * x 0) * (minkowskiForm k k + k 0 ^ 2) := by
  have h : Rhat x = (((d : ℝ) - 2) * Real.exp (-2 * x 0)) •
      (minkowskiMatrix d + vecMulVec (Pi.single 0 1) (Pi.single 0 1)) := by
    refine Matrix.ext fun a b => ?_
    rw [Rhat_apply, Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, smul_eq_mul]
    simp only [Pi.single_apply, δ]
  rw [h, Matrix.smul_mulVec, dotProduct_smul, Matrix.add_mulVec, dotProduct_add, smul_eq_mul]
  congr 1
  have hv : k ⬝ᵥ (vecMulVec (Pi.single (0 : Fin d) (1 : ℝ)) (Pi.single 0 1) *ᵥ k) = k 0 ^ 2 := by
    simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.single_apply]
    simp [sq]
  rw [hv]
  rfl

theorem form_add_sq_nonneg (k : Vec d) : 0 ≤ minkowskiForm k k + k 0 ^ 2 := by
  rw [minkowskiForm_eq]
  have : 0 ≤ ∑ i ∈ Finset.univ.erase (0 : Fin d), k i * k i :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  nlinarith

/-- **THEOREM** (strict null convergence). `k·R̂ k > 0` for every null `k`. -/
theorem quad_Rhat_pos (hd : 3 ≤ d) (x : Vec d) {k : Vec d} (hk : IsNull k) :
    0 < k ⬝ᵥ (Rhat x *ᵥ k) := by
  rw [quad_Rhat, hk.1, zero_add]
  have h0 : k 0 ≠ 0 := by
    intro h0
    apply hk.2
    have hf := hk.1
    rw [minkowskiForm_eq, h0] at hf
    simp only [mul_zero, neg_zero, zero_add] at hf
    have hsq : ∀ i ∈ Finset.univ.erase (0 : Fin d), k i * k i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (k i)).1 hf
    funext i
    by_cases hi : i = 0
    · subst hi; exact h0
    · exact mul_self_eq_zero.1 (hsq i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩))
  have := d_sub_two_pos hd
  have : 0 < k 0 ^ 2 := by positivity
  positivity

theorem quad_Rhat_nonneg (hd : 3 ≤ d) (x : Vec d) (k : Vec d) : 0 ≤ k ⬝ᵥ (Rhat x *ᵥ k) := by
  rw [quad_Rhat]
  have := d_sub_two_pos hd
  have := form_add_sq_nonneg k
  positivity

theorem Rhat_symm (x : Vec d) : (Rhat x).IsSymm := by
  refine Matrix.IsSymm.ext fun a b => ?_
  rw [Rhat_apply, Rhat_apply, (minkowskiMatrix_isSymm d).apply a b, mul_comm (δ b 0)]

theorem fluidT_symm (x : Vec d) : (fluidT α x).IsSymm := by
  refine Matrix.IsSymm.ext fun a b => ?_
  simp only [fluidT, Matrix.of_apply, (minkowskiMatrix_isSymm d).apply a b, mul_comm (δ b 0)]

/-- **THEOREM**. On the null cone, `k·R̂ k = α k·T̂ k`. -/
theorem quad_Rhat_null (hα : α ≠ 0) (x : Vec d) {k : Vec d} (hk : IsNull k) :
    k ⬝ᵥ (Rhat x *ᵥ k) = α * (k ⬝ᵥ (fluidT α x *ᵥ k)) := by
  have h := einstein_eq α hα x
  have h0 : k ⬝ᵥ (minkowskiMatrix d *ᵥ k) = 0 := hk.1
  rw [← smul_eq_mul, ← dotProduct_smul, ← Matrix.smul_mulVec, h, Matrix.sub_mulVec,
    dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, h0, smul_zero, sub_zero]

end Fluid

end

end Unification.Geometry.ConformalFRW

#print axioms Unification.Geometry.ConformalFRW.eta_sq
#print axioms Unification.Geometry.ConformalFRW.eta_of_zero
#print axioms Unification.Geometry.ConformalFRW.eta_of_ne
#print axioms Unification.Geometry.ConformalFRW.η_apply
#print axioms Unification.Geometry.ConformalFRW.ev_expS
#print axioms Unification.Geometry.ConformalFRW.expS_mul
#print axioms Unification.Geometry.ConformalFRW.expS_zero
#print axioms Unification.Geometry.ConformalFRW.hasFDerivAt_expS
#print axioms Unification.Geometry.ConformalFRW.D_expS
#print axioms Unification.Geometry.ConformalFRW.ev_C
#print axioms Unification.Geometry.ConformalFRW.D_g
#print axioms Unification.Geometry.ConformalFRW.δ_self
#print axioms Unification.Geometry.ConformalFRW.δ_ne
#print axioms Unification.Geometry.ConformalFRW.eta_mul_δ_zero
#print axioms Unification.Geometry.ConformalFRW.gamma_eq
#print axioms Unification.Geometry.ConformalFRW.sum_γr_trace
#print axioms Unification.Geometry.ConformalFRW.sum_γr_γr
#print axioms Unification.Geometry.ConformalFRW.sum_trace_γr
#print axioms Unification.Geometry.ConformalFRW.ricci_eq
#print axioms Unification.Geometry.ConformalFRW.scalar_eq
#print axioms Unification.Geometry.ConformalFRW.frame_orthonormal
#print axioms Unification.Geometry.ConformalFRW.divTensor_add
#print axioms Unification.Geometry.ConformalFRW.divTensor_mulC
#print axioms Unification.Geometry.ConformalFRW.minkowskiTrace_eq_sum'
#print axioms Unification.Geometry.ConformalFRW.trace_mem
#print axioms Unification.Geometry.ConformalFRW.metric_mem
#print axioms Unification.Geometry.ConformalFRW.metric_compat
#print axioms Unification.Geometry.ConformalFRW.connected
#print axioms Unification.Geometry.ConformalFRW.Rhat_mem
#print axioms Unification.Geometry.ConformalFRW.lift_Rhat
#print axioms Unification.Geometry.ConformalFRW.trace_Rhat
#print axioms Unification.Geometry.ConformalFRW.traceRhat_mem
#print axioms Unification.Geometry.ConformalFRW.toS_traceRhat
#print axioms Unification.Geometry.ConformalFRW.bianchi
#print axioms Unification.Geometry.ConformalFRW.Rhat_apply
#print axioms Unification.Geometry.ConformalFRW.trace_Rhat_eq
#print axioms Unification.Geometry.ConformalFRW.fluidT_mem
#print axioms Unification.Geometry.ConformalFRW.einstein_eq
#print axioms Unification.Geometry.ConformalFRW.conservation
#print axioms Unification.Geometry.ConformalFRW.fluidT_zero_zero
#print axioms Unification.Geometry.ConformalFRW.d_sub_two_pos
#print axioms Unification.Geometry.ConformalFRW.d_sub_one_pos
#print axioms Unification.Geometry.ConformalFRW.fluidT_ne_time
#print axioms Unification.Geometry.ConformalFRW.Rhat_ne_time
#print axioms Unification.Geometry.ConformalFRW.scalarCurvature_eq_S
#print axioms Unification.Geometry.ConformalFRW.extDeriv_trace_zero
#print axioms Unification.Geometry.ConformalFRW.extDeriv_trace_ne_zero
#print axioms Unification.Geometry.ConformalFRW.div_Rhat_ne_zero
#print axioms Unification.Geometry.ConformalFRW.quad_Rhat
#print axioms Unification.Geometry.ConformalFRW.form_add_sq_nonneg
#print axioms Unification.Geometry.ConformalFRW.quad_Rhat_pos
#print axioms Unification.Geometry.ConformalFRW.quad_Rhat_nonneg
#print axioms Unification.Geometry.ConformalFRW.Rhat_symm
#print axioms Unification.Geometry.ConformalFRW.fluidT_symm
#print axioms Unification.Geometry.ConformalFRW.quad_Rhat_null
