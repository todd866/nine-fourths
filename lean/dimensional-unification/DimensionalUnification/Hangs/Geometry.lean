import Mathlib

/-!
# Curvature of a smooth metric, and the Bianchi identity

`S6.SpacetimeHorizonField` takes its tensor `R` and the identities that `R` obeys as given. This file supplies them.
`Metric d` is any smooth symmetric invertible matrix field on `ℝᵈ`, in any signature. `ricci` is built from its first and
second derivatives through the Christoffel symbols, and the identities are theorems about it:

* `ricci_symmetric`: the Ricci tensor is symmetric.
* `div_scalar_metric`: the divergence of `f g` is the gradient of `f` (the connection preserves the metric).
* `contracted_bianchi_chart`: the divergence of the Ricci tensor is half the gradient of the scalar curvature.

Every identity holds at every point of the chart. No point is special and no coordinate condition is used.

Taken from `todd866/nine-fourths` (`Unification/Geometry.lean`); only what `Hangs/Curvature.lean` needs is here.
-/

namespace DimensionalUnification.Geometry

open Matrix
open scoped ContDiff Topology
noncomputable section

abbrev Vec (d : ℕ) := Fin d → ℝ

/-- The ring of smooth real functions on a coordinate domain ℝᵈ. -/
def smoothRing (d : ℕ) : Subring (Vec d → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  zero_mem' := (contDiff_const : ContDiff ℝ ∞ (fun _ : Vec d => (0 : ℝ)))
  one_mem' := (contDiff_const : ContDiff ℝ ∞ (fun _ : Vec d => (1 : ℝ)))
  add_mem' := fun {a b} ha hb => (show ContDiff ℝ ∞ a from ha).add (show ContDiff ℝ ∞ b from hb)
  neg_mem' := fun {a} ha => (show ContDiff ℝ ∞ a from ha).neg
  mul_mem' := fun {a b} ha hb => (show ContDiff ℝ ∞ a from ha).mul (show ContDiff ℝ ∞ b from hb)

abbrev Scalar (d : ℕ) := ↥(smoothRing d)

abbrev Tensor (d : ℕ) := Matrix (Fin d) (Fin d) (Scalar d)

variable {d : ℕ}

def ev (p : Vec d) : Scalar d →+* ℝ :=
  (Pi.evalRingHom _ p).comp (smoothRing d).subtype

def C (r : ℝ) : Scalar d := ⟨fun _ => r, (contDiff_const : ContDiff ℝ ∞ (fun _ : Vec d => r))⟩

/-- Coordinate partial derivative, evaluated on the constant coordinate basis vector. -/
def D (i : Fin d) : Scalar d →+ Scalar d where
  toFun f := ⟨fun x => fderiv ℝ f.val x (Pi.single i 1),
    ((show ContDiff ℝ ∞ f.val from f.property).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiff_const⟩
  map_zero' := by
    apply Subtype.ext
    funext x
    change fderiv ℝ (fun _ : Vec d => (0 : ℝ)) x _ = 0
    simp
  map_add' f g := by
    apply Subtype.ext
    funext x
    change fderiv ℝ (f.val + g.val) x _ = _ + _
    rw [fderiv_add ((show ContDiff ℝ ∞ _ from f.property).differentiable (by simp) x)
      ((show ContDiff ℝ ∞ _ from g.property).differentiable (by simp) x)]
    rfl

@[simp] theorem D_const (i : Fin d) (r : ℝ) : D i (C r) = 0 := by
  apply Subtype.ext
  funext x
  change fderiv ℝ (fun _ : Vec d => r) x _ = 0
  simp

@[simp] theorem D_mul (i : Fin d) (f g : Scalar d) :
    D i (f * g) = D i f * g + f * D i g := by
  apply Subtype.ext
  funext x
  change fderiv ℝ (f.val * g.val) x _ = _ * _ + _ * _
  rw [fderiv_mul ((show ContDiff ℝ ∞ _ from f.property).differentiable (by simp) x)
    ((show ContDiff ℝ ∞ _ from g.property).differentiable (by simp) x)]
  simp [D, mul_comm, add_comm, smul_eq_mul]

theorem D_comm (i j : Fin d) (f : Scalar d) : D i (D j f) = D j (D i f) := by
  apply Subtype.ext
  funext x
  have hf : ContDiff ℝ ∞ f.val := f.property
  have hdiff := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  change fderiv ℝ (fun y => (fderiv ℝ f.val y) (Pi.single j 1)) x _ =
    fderiv ℝ (fun y => (fderiv ℝ f.val y) (Pi.single i 1)) x _
  simp [fderiv_clm_apply hdiff (differentiableAt_const _)]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) _ _

/-- A smooth symmetric metric and its smooth inverse in one coordinate chart. -/
structure Metric (d : ℕ) where
  g : Tensor d
  inv : Tensor d
  symm : ∀ i j, g i j = g j i
  invSymm : ∀ i j, inv i j = inv j i
  inverse : g * inv = 1

/-- A metric has one inverse. -/
theorem Metric.ext_g {m m' : Metric d} (h : m.g = m'.g) : m = m' := by
  have hi : m.inv = m'.inv := by
    have h2 : m.g * m'.inv = 1 := h ▸ m'.inverse
    calc m.inv = m.inv * (m.g * m'.inv) := by rw [h2, mul_one]
      _ = m'.inv := by rw [← mul_assoc, mul_eq_one_comm.mp m.inverse, one_mul]
  cases m; cases m'
  simp only at h hi
  subst h hi
  rfl

/-- Construct the smooth inverse inside the ring of smooth functions. Pointwise
nondegeneracy makes the determinant a unit with smooth reciprocal. -/
def Metric.ofComponents (g : Vec d → Matrix (Fin d) (Fin d) ℝ)
    (smooth : ∀ a b, ContDiff ℝ ∞ (fun p => g p a b)) (symmetric : ∀ p, (g p).IsSymm)
    (nondegenerate : ∀ p, (g p).det ≠ 0) : Metric d := by
  let A : Tensor d := fun a b => ⟨fun p => g p a b, smooth a b⟩
  have nz (p : Vec d) : A.det.val p ≠ 0 := by
    change ev p A.det ≠ 0
    rw [RingHom.map_det]
    exact nondegenerate p
  have detSmooth : ContDiff ℝ ∞ A.det.val := A.det.property
  have unit : IsUnit A.det := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨⟨fun p => (A.det.val p)⁻¹, detSmooth.inv nz⟩, ?_⟩
    apply Subtype.ext
    funext p
    exact mul_inv_cancel₀ (nz p)
  have hA : A.IsSymm := by
    apply Matrix.ext
    intro a b
    apply Subtype.ext
    funext p
    exact congrFun (congrFun (symmetric p).eq a) b
  have hInv : A⁻¹.IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hA.eq]
  exact { g := A, inv := A⁻¹, symm := fun i j => congrFun (congrFun hA.eq j) i,
          invSymm := fun i j => congrFun (congrFun hInv.eq j) i, inverse := A.mul_nonsing_inv unit }

variable (m : Metric d)

def firstKind (a b c : Fin d) : Scalar d :=
  C (1/2) * (D b (m.g a c) + D c (m.g a b) - D a (m.g b c))

def gamma (a b c : Fin d) : Scalar d := ∑ e, m.inv a e * firstKind m e b c

def riemann (a b c t : Fin d) : Scalar d :=
  D c (gamma m a t b) - D t (gamma m a c b) +
    ∑ e, (gamma m a c e * gamma m e t b - gamma m a t e * gamma m e c b)

def ricci : Tensor d := fun b t => ∑ a, riemann m a b a t

def scalarCurvature : Scalar d := ∑ a, ∑ b, m.inv a b * ricci m a b

theorem gamma_symm (a b c : Fin d) : gamma m a b c = gamma m a c b := by
  simp only [gamma, firstKind, m.symm b c, add_comm (D b _) (D c _)]

theorem riemann_skew (a b c t : Fin d) : riemann m a b c t = -riemann m a b t c := by
  simp only [riemann, Finset.sum_sub_distrib]
  ring

theorem first_bianchi (a b c t : Fin d) :
    riemann m a b c t + riemann m a c t b + riemann m a t b c = 0 := by
  simp only [riemann, Finset.sum_sub_distrib, gamma_symm]
  ring

/-- Apply a coordinate partial derivative to every matrix entry. -/
def DM (i : Fin d) (A : Tensor d) : Tensor d := fun a b => D i (A a b)

theorem DM_mul (i : Fin d) (A B : Tensor d) :
    DM i (A * B) = DM i A * B + A * DM i B := by
  ext1 a b
  simp [DM, Matrix.mul_apply, Finset.sum_add_distrib]

theorem inverse_derivative (i : Fin d) :
    DM i m.inv = -(m.inv * DM i m.g * m.inv) := by
  have leftInv : m.inv * m.g = 1 := by
    have hg : m.g.transpose = m.g := Matrix.ext (fun a b => m.symm b a)
    have hh : m.inv.transpose = m.inv := Matrix.ext (fun a b => m.invSymm b a)
    simpa [Matrix.transpose_mul, hg, hh] using congrArg Matrix.transpose m.inverse
  have hz : DM i (1 : Tensor d) = 0 := by
    ext1 a b
    by_cases h : a = b
    · subst b
      change D i ((1 : Tensor d) a a) = 0
      simpa only [Matrix.one_apply_eq] using (show D i (1 : Scalar d) = 0 from D_const i 1)
    · simp [DM, Matrix.one_apply_ne h]
  have he := congrArg (fun A => m.inv * A) (DM_mul i m.g m.inv)
  rw [m.inverse, hz, Matrix.mul_zero, Matrix.mul_add, ← Matrix.mul_assoc m.inv m.g,
    leftInv, Matrix.one_mul, ← Matrix.mul_assoc] at he
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact he.symm)

/-- Trace of the connection one-form in the coordinate basis. -/
def traceGamma (i : Fin d) : Scalar d := ∑ a, gamma m a i a

theorem traceGamma_eq (i : Fin d) :
    traceGamma m i = C (1/2) * (m.inv * DM i m.g).trace := by
  have cancel : (∑ a, ∑ e, m.inv a e * D a (m.g e i)) =
      ∑ a, ∑ e, m.inv a e * D e (m.g i a) := by
    rw [Finset.sum_comm]
    simp only [m.invSymm, m.symm]
  simp only [traceGamma, gamma, firstKind, Matrix.trace, Matrix.diag, Matrix.mul_apply, DM]
  simp_rw [show ∀ h x y z : Scalar d, h * (C (1/2) * (x + y - z)) =
      C (1/2) * (h*x + h*y - h*z) by intros; ring]
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, cancel,
    add_sub_cancel_right]

theorem traceGamma_closed (i j : Fin d) :
    D i (traceGamma m j) = D j (traceGamma m i) := by
  have trD (k : Fin d) (A : Tensor d) : D k A.trace = (DM k A).trace := by
    simp [Matrix.trace, Matrix.diag, DM]
  have commute : DM i (DM j m.g) = DM j (DM i m.g) :=
    Matrix.ext (fun a b => D_comm i j (m.g a b))
  simp only [traceGamma_eq, D_mul, D_const, zero_mul, zero_add, trD, DM_mul,
    Matrix.trace_add, commute, inverse_derivative, Matrix.neg_mul, Matrix.trace_neg]
  rw [Matrix.mul_assoc (m.inv * DM i m.g), Matrix.mul_assoc (m.inv * DM j m.g),
    Matrix.trace_mul_comm (m.inv * DM i m.g)]

theorem curvature_trace_zero (i j : Fin d) : ∑ a, riemann m a a i j = 0 := by
  have cancel : (∑ a, ∑ e, gamma m a i e * gamma m e j a) =
      ∑ a, ∑ e, gamma m a j e * gamma m e i a := by
    rw [Finset.sum_comm]
    simp only [mul_comm]
  simp only [riemann, Finset.sum_add_distrib, Finset.sum_sub_distrib, cancel, sub_self, add_zero,
    ← map_sum]
  exact sub_eq_zero.mpr (traceGamma_closed m i j)

theorem ricci_symmetric : (ricci m).IsSymm := by
  apply Matrix.ext
  intro b t
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun a _ => first_bianchi m a t a b)
  simp only [Finset.sum_add_distrib, Finset.sum_const_zero, curvature_trace_zero, add_zero] at h
  have skew : (∑ a, riemann m a b t a) = -(∑ a, riemann m a b a t) := by
    simp only [riemann_skew m _ b t _, Finset.sum_neg_distrib]
  change (∑ a, riemann m a t a b) = ∑ a, riemann m a b a t
  rw [skew, ← sub_eq_add_neg] at h
  exact sub_eq_zero.mp h

/-- Component b of the Levi-Civita divergence of a covariant two-tensor. -/
def divTensor (m : Metric d) (A : Tensor d) (b : Fin d) : Scalar d :=
  ∑ i, ∑ a, m.inv i a * (D i (A a b) -
    ∑ e, (gamma m e i a * A e b + gamma m e i b * A a e))

/-- The Einstein tensor as a covariant coordinate field. -/
def einsteinTensor (m : Metric d) : Tensor d :=
  fun a b => ricci m a b - C (1/2) * scalarCurvature m * m.g a b

/-- The `(0,4)` covariant Riemann curvature tensor `R_{abct} = ∑_e g_{ae} R^e_{bct}`.
Matches Physlib #2259's `covariantRiemannComp` index order `(ρ, σ, μ, ν) = (a, b, c, t)`
when the metric components agree; flipping signature from mostly-plus to mostly-minus
leaves `riemann` unchanged and negates `covariantRiemann`. -/
def covariantRiemann (m : Metric d) (a b c t : Fin d) : Scalar d :=
  ∑ e, m.g a e * riemann m e b c t

/-- Metric compatibility of the Christoffel symbols of the first kind:
`Γ_{a,cb} + Γ_{b,ca} = ∂_c g_{ab}`. -/
theorem firstKind_add_swap (m : Metric d) (a b c : Fin d) :
    firstKind m a c b + firstKind m b c a = D c (m.g a b) := by
  simp only [firstKind, m.symm b a, m.symm b c, m.symm c a]
  have hhalf : C (1/2 : ℝ) + C (1/2 : ℝ) = (1 : Scalar d) := by
    apply Subtype.ext; funext _; change (1/2 : ℝ) + 1/2 = 1; norm_num
  linear_combination (D c (m.g a b)) * hhalf

/-- Lowering the upper index of `gamma` recovers `firstKind`. -/
theorem g_mul_gamma (m : Metric d) (a b c : Fin d) :
    ∑ e, m.g a e * gamma m e b c = firstKind m a b c := by
  simp only [gamma, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hmul (f : Fin d) :
      ∑ e, m.g a e * (m.inv e f * firstKind m f b c) =
        (m.g * m.inv) a f * firstKind m f b c := by
    simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
  simp_rw [hmul, m.inverse, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Metric compatibility reduces `∇^a (f g_{ab})` to `∂_b f` across the entire chart.
The connection terms cancel `f ∂_i g_{ab}`, and the inverse metric contracts the other term. -/
theorem div_scalar_metric (m : Metric d) (f : Scalar d) (b : Fin d) :
    divTensor m (f • m.g) b = D b f := by
  have metric_compatible (i a : Fin d) :
      (∑ e, (gamma m e i a * m.g e b + gamma m e i b * m.g a e)) = D i (m.g a b) := by
    calc
      _ = (∑ e, m.g a e * gamma m e i b) + (∑ e, m.g b e * gamma m e i a) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [m.symm e b]
        ring
      _ = _ := by rw [g_mul_gamma, g_mul_gamma, firstKind_add_swap]
  calc
    _ = ∑ i, ∑ a, m.inv i a * (D i f * m.g a b) := by
      unfold divTensor
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
      simp only [Matrix.smul_apply, smul_eq_mul, D_mul]
      have h : (∑ e, (gamma m e i a * (f * m.g e b) + gamma m e i b * (f * m.g a e))) =
          f * (∑ e, (gamma m e i a * m.g e b + gamma m e i b * m.g a e)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ => by ring
      rw [h, metric_compatible, add_sub_cancel_right]
    _ = ∑ i, D i f * (m.g * m.inv) b i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [m.symm a b, m.invSymm i a]
      ring
    _ = _ := by rw [m.inverse]; simp [Matrix.one_apply, mul_ite]

/-- Express the covariant Riemann tensor purely in terms of `firstKind` and `m.inv`. -/
theorem covariantRiemann_eq_firstKind (m : Metric d) (a b c t : Fin d) :
    covariantRiemann m a b c t =
      (D c (firstKind m a t b) - D t (firstKind m a c b)) -
        ∑ e, ∑ f, m.inv e f *
          (firstKind m e c a * firstKind m f t b - firstKind m e t a * firstKind m f c b) := by
  have half (u v : Fin d) :
      (∑ e, m.g a e * D u (gamma m e v b)) +
        ∑ e, m.g a e * ∑ f, gamma m e u f * gamma m f v b =
        D u (firstKind m a v b) -
          ∑ e, ∑ f, m.inv e f * (firstKind m e u a * firstKind m f v b) := by
    have hD : D u (firstKind m a v b) =
        ∑ e, (D u (m.g a e) * gamma m e v b + m.g a e * D u (gamma m e v b)) := by
      rw [← g_mul_gamma m a v b, map_sum]
      exact Finset.sum_congr rfl fun e _ => D_mul u (m.g a e) (gamma m e v b)
    have hquad :
        (∑ e, m.g a e * ∑ f, gamma m e u f * gamma m f v b) =
          ∑ f, firstKind m a u f * gamma m f v b := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      simp_rw [← mul_assoc, ← Finset.sum_mul, g_mul_gamma]
    have hsub :
        (∑ e, D u (m.g a e) * gamma m e v b) - ∑ f, firstKind m a u f * gamma m f v b =
          ∑ e, ∑ f, m.inv e f * (firstKind m e u a * firstKind m f v b) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← firstKind_add_swap m a e u]
      have h1 : (firstKind m a u e + firstKind m e u a) * gamma m e v b -
          firstKind m a u e * gamma m e v b = firstKind m e u a * gamma m e v b := by ring
      rw [h1, gamma, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => by ring
    rw [Finset.sum_add_distrib] at hD
    rw [hquad]
    linear_combination -hD - hsub
  have hc := half c t
  have ht := half t c
  have hexp : covariantRiemann m a b c t =
      ((∑ e, m.g a e * D c (gamma m e t b)) +
          ∑ e, m.g a e * ∑ f, gamma m e c f * gamma m f t b) -
      ((∑ e, m.g a e * D t (gamma m e c b)) +
          ∑ e, m.g a e * ∑ f, gamma m e t f * gamma m f c b) := by
    simp only [covariantRiemann, riemann, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    ring
  rw [hexp, hc, ht]
  have hsum :
      (∑ e, ∑ f, m.inv e f * (firstKind m e c a * firstKind m f t b -
          firstKind m e t a * firstKind m f c b)) =
      (∑ e, ∑ f, m.inv e f * (firstKind m e c a * firstKind m f t b)) -
      (∑ e, ∑ f, m.inv e f * (firstKind m e t a * firstKind m f c b)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hsum]
  ring

/-- Antisymmetry of the covariant Riemann tensor in its first pair of indices,
holding at every point of the chart. -/
theorem covariantRiemann_skew_first (m : Metric d) (a b c t : Fin d) :
    covariantRiemann m a b c t = -covariantRiemann m b a c t := by
  apply eq_neg_of_add_eq_zero_left
  rw [covariantRiemann_eq_firstKind m a b c t, covariantRiemann_eq_firstKind m b a c t]
  have hlin :
      (D c (firstKind m a t b) - D t (firstKind m a c b)) +
      (D c (firstKind m b t a) - D t (firstKind m b c a)) = 0 := by
    simp only [firstKind, map_add, map_sub, D_mul, D_const, zero_mul, zero_add]
    rw [m.symm b a, m.symm b t, m.symm b c, m.symm t a, m.symm c a, m.symm c b, m.symm t b,
      D_comm t c (m.g a b), D_comm t b (m.g a c), D_comm c b (m.g a t)]
    ring
  have hquad :
      (∑ e, ∑ f, m.inv e f *
          (firstKind m e c a * firstKind m f t b - firstKind m e t a * firstKind m f c b)) +
      (∑ e, ∑ f, m.inv e f *
          (firstKind m e c b * firstKind m f t a - firstKind m e t b * firstKind m f c a)) = 0 := by
    have hswap :
        (∑ e, ∑ f, m.inv e f *
          (firstKind m e c b * firstKind m f t a - firstKind m e t b * firstKind m f c a)) =
        -(∑ e, ∑ f, m.inv e f *
          (firstKind m e c a * firstKind m f t b - firstKind m e t a * firstKind m f c b)) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [m.invSymm f e]
      ring
    rw [hswap, add_neg_cancel]
  linear_combination hlin - hquad

theorem inv_mul_g (m : Metric d) : m.inv * m.g = 1 := by
  have hg : m.g.transpose = m.g := Matrix.ext fun a b => m.symm b a
  have hh : m.inv.transpose = m.inv := Matrix.ext fun a b => m.invSymm b a
  simpa [Matrix.transpose_mul, hg, hh] using congrArg Matrix.transpose m.inverse

/-- Coordinate partial of the inverse metric expressed through the Christoffel symbols
(metric compatibility of `m.inv`): `∂_u g^{bt} = -∑_e (Γ^b_{ue} g^{et} + Γ^t_{ue} g^{be})`. -/
theorem D_inv_eq (m : Metric d) (u b t : Fin d) :
    D u (m.inv b t) = -∑ e, (gamma m b u e * m.inv e t + gamma m t u e * m.inv b e) := by
  have h := congrFun (congrFun (inverse_derivative m u) b) t
  change D u (m.inv b t) = -((m.inv * DM u m.g * m.inv) b t) at h
  rw [h]
  congr 1
  simp only [Matrix.mul_apply, DM]
  have hexp :
      (∑ q, (∑ p, m.inv b p * D u (m.g p q)) * m.inv q t) =
      (∑ q, (∑ p, m.inv b p * firstKind m p u q) * m.inv q t) +
      (∑ p, (∑ q, m.inv t q * firstKind m q u p) * m.inv b p) := by
    have hsplit (q : Fin d) :
        (∑ p, m.inv b p * D u (m.g p q)) * m.inv q t =
        (∑ p, m.inv b p * firstKind m p u q) * m.inv q t +
        (∑ p, m.inv b p * firstKind m q u p * m.inv q t) := by
      simp_rw [← firstKind_add_swap m _ q u, mul_add, Finset.sum_add_distrib, add_mul]
      rw [Finset.sum_mul (s := Finset.univ) (f := fun p => m.inv b p * firstKind m q u p)]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [m.invSymm q t]
    ring
  rw [hexp, Finset.sum_add_distrib]
  simp only [gamma]

/-- Covariant derivative `(∇_u R)^a_{bct}` of the `(1,3)` Riemann curvature tensor on the chart. -/
def covDerivRiemann (m : Metric d) (u a b c t : Fin d) : Scalar d :=
  D u (riemann m a b c t) +
    ∑ e, gamma m a u e * riemann m e b c t -
    ∑ e, gamma m e u b * riemann m a e c t -
    ∑ e, gamma m e u c * riemann m a b e t -
    ∑ e, gamma m e u t * riemann m a b c e

/-- Covariant derivative `(∇_u Ric)_{bt}` of the Ricci tensor on the chart. -/
def covDerivRicci (m : Metric d) (u b t : Fin d) : Scalar d :=
  D u (ricci m b t) -
    ∑ e, gamma m e u b * ricci m e t -
    ∑ e, gamma m e u t * ricci m b e

/-- **Full-chart second Bianchi identity** (no `NormalAt` hypothesis):
`(∇_u R)^a_{bct} + (∇_c R)^a_{btu} + (∇_t R)^a_{buc} = 0` identically in `Scalar d`. -/
theorem second_bianchi (m : Metric d) (u a b c t : Fin d) :
    covDerivRiemann m u a b c t + covDerivRiemann m c a b t u +
      covDerivRiemann m t a b u c = 0 := by
  let core (p q r : Fin d) : Scalar d :=
    D p (riemann m a b q r) +
      ∑ e, gamma m a p e * riemann m e b q r -
      ∑ e, gamma m e p b * riemann m a e q r
  have htail :
      (-(∑ e, gamma m e u c * riemann m a b e t) - ∑ e, gamma m e u t * riemann m a b c e) +
      (-(∑ e, gamma m e c t * riemann m a b e u) - ∑ e, gamma m e c u * riemann m a b t e) +
      (-(∑ e, gamma m e t u * riemann m a b e c) - ∑ e, gamma m e t c * riemann m a b u e) = 0 := by
    have hp (x y z : Fin d) :
        (∑ e, gamma m e x y * riemann m a b e z) +
        (∑ e, gamma m e y x * riemann m a b z e) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [gamma_symm m e y x, riemann_skew m a b z e]
      ring
    linear_combination -(hp u c t) - (hp c t u) - (hp t u c)
  have hcore_exp (p q r : Fin d) :
      core p q r =
        (D p (D q (gamma m a r b)) - D p (D r (gamma m a q b))) +
        ∑ e, (D p (gamma m a q e) * gamma m e r b + gamma m a q e * D p (gamma m e r b) -
              D p (gamma m a r e) * gamma m e q b - gamma m a r e * D p (gamma m e q b) +
              gamma m a p e * D q (gamma m e r b) - gamma m a p e * D r (gamma m e q b) -
              gamma m e p b * D q (gamma m a r e) + gamma m e p b * D r (gamma m a q e)) +
        ∑ e, ∑ f, (gamma m a p e * gamma m e q f * gamma m f r b -
                   gamma m a p e * gamma m e r f * gamma m f q b -
                   gamma m a q e * gamma m e r f * gamma m f p b +
                   gamma m a r e * gamma m e q f * gamma m f p b) := by
    have hD : D p (riemann m a b q r) =
        (D p (D q (gamma m a r b)) - D p (D r (gamma m a q b))) +
        ∑ e, (D p (gamma m a q e) * gamma m e r b + gamma m a q e * D p (gamma m e r b) -
              D p (gamma m a r e) * gamma m e q b - gamma m a r e * D p (gamma m e q b)) := by
      simp only [riemann, map_add, map_sub, map_sum, D_mul]
      congr 1
      refine Finset.sum_congr rfl fun e _ => by ring
    have hL : (∑ e, gamma m a p e * riemann m e b q r) =
        (∑ e, (gamma m a p e * D q (gamma m e r b) - gamma m a p e * D r (gamma m e q b))) +
        ∑ e, ∑ f, (gamma m a p e * gamma m e q f * gamma m f r b -
                   gamma m a p e * gamma m e r f * gamma m f q b) := by
      simp only [riemann, mul_add, mul_sub, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
    have hR : (∑ e, gamma m e p b * riemann m a e q r) =
        (∑ e, (gamma m e p b * D q (gamma m a r e) - gamma m e p b * D r (gamma m a q e))) +
        ∑ e, ∑ f, (gamma m a q e * gamma m e r f * gamma m f p b -
                   gamma m a r e * gamma m e q f * gamma m f p b) := by
      simp only [riemann, mul_add, mul_sub, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
    dsimp only [core]
    rw [hD, hL, hR]
    have hlin :
        (∑ e, (D p (gamma m a q e) * gamma m e r b + gamma m a q e * D p (gamma m e r b) -
              D p (gamma m a r e) * gamma m e q b - gamma m a r e * D p (gamma m e q b))) +
        (∑ e, (gamma m a p e * D q (gamma m e r b) - gamma m a p e * D r (gamma m e q b))) -
        (∑ e, (gamma m e p b * D q (gamma m a r e) - gamma m e p b * D r (gamma m a q e))) =
        ∑ e, (D p (gamma m a q e) * gamma m e r b + gamma m a q e * D p (gamma m e r b) -
              D p (gamma m a r e) * gamma m e q b - gamma m a r e * D p (gamma m e q b) +
              gamma m a p e * D q (gamma m e r b) - gamma m a p e * D r (gamma m e q b) -
              gamma m e p b * D q (gamma m a r e) + gamma m e p b * D r (gamma m a q e)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => by ring
    have hcub :
        (∑ e, ∑ f, (gamma m a p e * gamma m e q f * gamma m f r b -
                   gamma m a p e * gamma m e r f * gamma m f q b)) -
        (∑ e, ∑ f, (gamma m a q e * gamma m e r f * gamma m f p b -
                   gamma m a r e * gamma m e q f * gamma m f p b)) =
        ∑ e, ∑ f, (gamma m a p e * gamma m e q f * gamma m f r b -
                   gamma m a p e * gamma m e r f * gamma m f q b -
                   gamma m a q e * gamma m e r f * gamma m f p b +
                   gamma m a r e * gamma m e q f * gamma m f p b) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun f _ => by ring
    linear_combination hlin + hcub
  have hcore : core u c t + core c t u + core t u c = 0 := by
    let A (p q r : Fin d) : Scalar d :=
      D p (D q (gamma m a r b)) - D p (D r (gamma m a q b))
    let B (p q r : Fin d) : Scalar d :=
      ∑ e, (D p (gamma m a q e) * gamma m e r b + gamma m a q e * D p (gamma m e r b) -
            D p (gamma m a r e) * gamma m e q b - gamma m a r e * D p (gamma m e q b) +
            gamma m a p e * D q (gamma m e r b) - gamma m a p e * D r (gamma m e q b) -
            gamma m e p b * D q (gamma m a r e) + gamma m e p b * D r (gamma m a q e))
    let K (p q r : Fin d) : Scalar d :=
      ∑ e, ∑ f, (gamma m a p e * gamma m e q f * gamma m f r b -
                 gamma m a p e * gamma m e r f * gamma m f q b -
                 gamma m a q e * gamma m e r f * gamma m f p b +
                 gamma m a r e * gamma m e q f * gamma m f p b)
    have h1 : A u c t + A c t u + A t u c = 0 := by
      dsimp only [A]
      rw [D_comm c u (gamma m a t b), D_comm t u (gamma m a c b), D_comm t c (gamma m a u b)]
      ring
    have h2 : B u c t + B c t u + B t u c = 0 := by
      dsimp only [B]
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun e _ => by ring
    have h3 : K u c t + K c t u + K t u c = 0 := by
      dsimp only [K]
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun f _ => by ring
    have hcore_abk (p q r : Fin d) : core p q r = A p q r + B p q r + K p q r := hcore_exp p q r
    calc
      core u c t + core c t u + core t u c
          = (A u c t + B u c t + K u c t) + (A c t u + B c t u + K c t u) +
              (A t u c + B t u c + K t u c) := by
            rw [hcore_abk u c t, hcore_abk c t u, hcore_abk t u c]
      _ = (A u c t + A c t u + A t u c) + (B u c t + B c t u + B t u c) +
            (K u c t + K c t u + K t u c) := by ring
      _ = 0 := by rw [h1, h2, h3]; ring
  have hdef :
      covDerivRiemann m u a b c t + covDerivRiemann m c a b t u + covDerivRiemann m t a b u c =
        (core u c t + core c t u + core t u c) +
        ((-(∑ e, gamma m e u c * riemann m a b e t) - ∑ e, gamma m e u t * riemann m a b c e) +
         (-(∑ e, gamma m e c t * riemann m a b e u) - ∑ e, gamma m e c u * riemann m a b t e) +
         (-(∑ e, gamma m e t u * riemann m a b e c) - ∑ e, gamma m e t c * riemann m a b u e)) := by
    dsimp only [covDerivRiemann, core]
    ring
  rw [hdef, hcore, htail, add_zero]

/-- Once-contracted full-chart second Bianchi identity:
`(∇_u Ric)_{bt} - (∇_t Ric)_{bu} + ∑_a (∇_a R)^a_{btu} = 0`. -/
theorem once_contracted_bianchi (m : Metric d) (u b t : Fin d) :
    covDerivRicci m u b t - covDerivRicci m t b u +
      ∑ a, covDerivRiemann m a a b t u = 0 := by
  have hsum : ∑ a : Fin d,
      (covDerivRiemann m u a b a t + covDerivRiemann m a a b t u +
        covDerivRiemann m t a b u a) = 0 :=
    Finset.sum_eq_zero fun a _ => second_bianchi m u a b a t
  have h1 : ∑ a, covDerivRiemann m u a b a t =
      covDerivRicci m u b t +
        (∑ a, ∑ e, gamma m a u e * riemann m e b a t) -
        (∑ a, ∑ e, gamma m e u a * riemann m a b e t) := by
    simp only [covDerivRiemann, covDerivRicci, ricci, map_sum, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun a e => gamma m e u b * riemann m a e a t),
        Finset.sum_comm (f := fun a e => gamma m e u t * riemann m a b a e)]
    ring
  have h3 : ∑ a, covDerivRiemann m t a b u a =
      -covDerivRicci m t b u -
        (∑ a, ∑ e, gamma m a t e * riemann m e b a u) +
        (∑ a, ∑ e, gamma m e t a * riemann m a b e u) := by
    have hskew (a : Fin d) :
        covDerivRiemann m t a b u a =
          -D t (riemann m a b a u) -
          (∑ e, gamma m a t e * riemann m e b a u) +
          (∑ e, gamma m e t b * riemann m a e a u) +
          (∑ e, gamma m e t u * riemann m a b a e) +
          (∑ e, gamma m e t a * riemann m a b e u) := by
      dsimp only [covDerivRiemann]
      rw [riemann_skew m a b u a, map_neg]
      have s1 : (∑ e, gamma m a t e * riemann m e b u a) =
          -∑ e, gamma m a t e * riemann m e b a u := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun e _ => by rw [riemann_skew m e b u a]; ring
      have s2 : (∑ e, gamma m e t b * riemann m a e u a) =
          -∑ e, gamma m e t b * riemann m a e a u := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun e _ => by rw [riemann_skew m a e u a]; ring
      have s3 : (∑ e, gamma m e t u * riemann m a b e a) =
          -∑ e, gamma m e t u * riemann m a b a e := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun e _ => by rw [riemann_skew m a b e a]; ring
      have s4 : (∑ e, gamma m e t a * riemann m a b u e) =
          -∑ e, gamma m e t a * riemann m a b e u := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun e _ => by rw [riemann_skew m a b u e]; ring
      rw [s1, s2, s3, s4]
      ring
    simp_rw [hskew]
    simp only [covDerivRicci, ricci, map_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun a e => gamma m e t b * riemann m a e a u),
        Finset.sum_comm (f := fun a e => gamma m e t u * riemann m a b a e)]
    ring
  have hc1 : (∑ a, ∑ e, gamma m a u e * riemann m e b a t) =
      ∑ a, ∑ e, gamma m e u a * riemann m a b e t := by
    exact Finset.sum_comm
  have hc2 : (∑ a, ∑ e, gamma m a t e * riemann m e b a u) =
      ∑ a, ∑ e, gamma m e t a * riemann m a b e u := by
    exact Finset.sum_comm
  simp only [Finset.sum_add_distrib] at hsum
  rw [h1, h3, hc1, hc2] at hsum
  linear_combination hsum

/-- Coordinate partial of scalar curvature equals the `m.inv`-trace of `covDerivRicci`. -/
theorem D_scalarCurvature (m : Metric d) (u : Fin d) :
    D u (scalarCurvature m) = ∑ b, ∑ t, m.inv b t * covDerivRicci m u b t := by
  simp only [scalarCurvature, map_sum, D_mul, D_inv_eq, covDerivRicci, mul_sub, neg_mul, add_mul,
    neg_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    Finset.mul_sum, Finset.sum_mul]
  have s1 : (∑ b, ∑ t, ∑ e, gamma m b u e * m.inv e t * ricci m b t) =
      ∑ b, ∑ t, ∑ e, m.inv b t * (gamma m e u b * ricci m e t) := by
    conv_lhs =>
      arg 2; ext b
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun e _ => by ring
  have s2 : (∑ b, ∑ t, ∑ e, gamma m t u e * m.inv b e * ricci m b t) =
      ∑ b, ∑ t, ∑ e, m.inv b t * (gamma m e u t * ricci m b e) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun e _ => by ring
  rw [s1, s2]
  ring

/-- Index contraction of the `(1,3)` Riemann tensor with `m.inv`:
`∑_{b,t} g^{bt} R^a_{btu} = -∑_p g^{ap} Ric_{pu}`. -/
theorem sum_inv_riemann (m : Metric d) (a u : Fin d) :
    ∑ b, ∑ t, m.inv b t * riemann m a b t u = -∑ p, m.inv a p * ricci m p u := by
  have hraise (b t : Fin d) :
      riemann m a b t u = ∑ p, m.inv a p * covariantRiemann m p b t u := by
    simp only [covariantRiemann, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hmul (e : Fin d) :
        ∑ p, m.inv a p * (m.g p e * riemann m e b t u) =
          (m.inv * m.g) a e * riemann m e b t u := by
      simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    simp_rw [hmul, inv_mul_g, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hstep :
      (∑ b, ∑ t, m.inv b t * riemann m a b t u) =
      -∑ p, m.inv a p * ∑ t, ∑ b, m.inv t b * covariantRiemann m b p t u := by
    simp_rw [hraise, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun b t => ∑ p, m.inv b t * (m.inv a p * covariantRiemann m p b t u))]
    conv_lhs =>
      arg 2; ext t
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [covariantRiemann_skew_first m p b t u, m.invSymm t b]
    ring
  rw [hstep]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  unfold ricci
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [covariantRiemann, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hmul (e : Fin d) :
      ∑ b, m.inv t b * (m.g b e * riemann m e p t u) =
        (m.inv * m.g) t e * riemann m e p t u := by
    simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
  simp_rw [hmul, inv_mul_g, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **Full-chart contracted Bianchi identity** (no `NormalAt` hypothesis):
`∇^a Ric_{au} = (1/2) ∂_u R` identically across the entire coordinate chart. -/
theorem contracted_bianchi_chart (m : Metric d) (u : Fin d) :
    divTensor m (ricci m) u = C (1/2) * D u (scalarCurvature m) := by
  have hdiv_eq : divTensor m (ricci m) u = ∑ b, ∑ t, m.inv b t * covDerivRicci m t b u := by
    simp only [divTensor, covDerivRicci]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t _ => ?_
    rw [m.invSymm t b]
    simp only [Finset.sum_add_distrib]
    ring
  have hthird :
      (∑ a, ∑ b, ∑ t, m.inv b t * covDerivRiemann m a a b t u) = -divTensor m (ricci m) u := by
    have hper (a : Fin d) :
        (∑ b, ∑ t, m.inv b t * covDerivRiemann m a a b t u) =
        -(∑ p, m.inv a p * (D a (ricci m p u) -
          ∑ e, (gamma m e a p * ricci m e u + gamma m e a u * ricci m p e))) := by
      have hD := congrArg (D a) (sum_inv_riemann m a u)
      simp only [map_sum, map_neg, D_mul, D_inv_eq, neg_mul, add_mul, neg_add,
        Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_mul] at hD
      have hL1 : (∑ b, ∑ t, ∑ e, gamma m b a e * m.inv e t * riemann m a b t u) =
          ∑ b, ∑ t, m.inv b t * ∑ e, gamma m e a b * riemann m a e t u := by
        conv_lhs =>
          arg 2; ext b
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => by ring
      have hL2 : (∑ b, ∑ t, ∑ e, gamma m t a e * m.inv b e * riemann m a b t u) =
          ∑ b, ∑ t, m.inv b t * ∑ e, gamma m e a t * riemann m a b e u := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => by ring
      have hC1 : (∑ b, ∑ t, m.inv b t * ∑ e, gamma m a a e * riemann m e b t u) =
          -∑ e, ∑ p, gamma m a a e * m.inv e p * ricci m p u := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm (f := fun b t => ∑ e, m.inv b t * (gamma m a a e * riemann m e b t u))]
        conv_lhs =>
          arg 2; ext t
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        have hpull : (∑ t, ∑ b, m.inv b t * (gamma m a a e * riemann m e b t u)) =
            gamma m a a e * ∑ b, ∑ t, m.inv b t * riemann m e b t u := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by ring
        rw [hpull, sum_inv_riemann, mul_neg, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun p _ => by ring
      have hC2 : (∑ b, ∑ t, m.inv b t * ∑ e, gamma m e a u * riemann m a b t e) =
          -∑ p, ∑ e, m.inv a p * (gamma m e a u * ricci m p e) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm (f := fun b t => ∑ e, m.inv b t * (gamma m e a u * riemann m a b t e))]
        conv_lhs =>
          arg 2; ext t
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        rw [Finset.sum_comm (f := fun p e => m.inv a p * (gamma m e a u * ricci m p e)),
            ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        have hpull : (∑ t, ∑ b, m.inv b t * (gamma m e a u * riemann m a b t e)) =
            gamma m e a u * ∑ b, ∑ t, m.inv b t * riemann m a b t e := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by ring
        rw [hpull, sum_inv_riemann, mul_neg, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun p _ => by ring
      have hR1 : (∑ p, ∑ e, gamma m a a e * m.inv e p * ricci m p u) =
          ∑ e, ∑ p, gamma m a a e * m.inv e p * ricci m p u := Finset.sum_comm
      have hR2 : (∑ p, ∑ e, gamma m p a e * m.inv a e * ricci m p u) =
          ∑ p, ∑ e, m.inv a p * (gamma m e a p * ricci m e u) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun e _ => by ring
      have hLHS :
          (∑ b, ∑ t, m.inv b t * covDerivRiemann m a a b t u) =
          (∑ b, ∑ t, m.inv b t * D a (riemann m a b t u)) +
          (∑ b, ∑ t, m.inv b t * ∑ e, gamma m a a e * riemann m e b t u) -
          (∑ b, ∑ t, m.inv b t * ∑ e, gamma m e a b * riemann m a e t u) -
          (∑ b, ∑ t, m.inv b t * ∑ e, gamma m e a t * riemann m a b e u) -
          (∑ b, ∑ t, m.inv b t * ∑ e, gamma m e a u * riemann m a b t e) := by
        simp only [covDerivRiemann, mul_add, mul_sub, Finset.sum_add_distrib,
          Finset.sum_sub_distrib]
      have hRHS :
          -(∑ p, m.inv a p * (D a (ricci m p u) -
            ∑ e, (gamma m e a p * ricci m e u + gamma m e a u * ricci m p e))) =
          -(∑ p, m.inv a p * D a (ricci m p u)) +
          (∑ p, ∑ e, m.inv a p * (gamma m e a p * ricci m e u)) +
          (∑ p, ∑ e, m.inv a p * (gamma m e a u * ricci m p e)) := by
        simp only [mul_sub, Finset.mul_sum, mul_add, Finset.sum_sub_distrib,
          Finset.sum_add_distrib]
        ring
      rw [hLHS, hRHS]
      rw [hL1, hL2, hR1, hR2] at hD
      rw [hC1, hC2]
      linear_combination hD
    simp_rw [hper, Finset.sum_neg_distrib]
    rfl
  have hsum : ∑ b, ∑ t, m.inv b t *
      (covDerivRicci m u b t - covDerivRicci m t b u +
        ∑ a, covDerivRiemann m a a b t u) = 0 :=
    Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun t _ => by
      rw [once_contracted_bianchi m u b t, mul_zero]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.mul_sum] at hsum
  have hswap :
      (∑ b, ∑ t, ∑ a, m.inv b t * covDerivRiemann m a a b t u) =
      ∑ a, ∑ b, ∑ t, m.inv b t * covDerivRiemann m a a b t u := by
    conv_lhs =>
      arg 2; ext b
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hswap, ← D_scalarCurvature, ← hdiv_eq, hthird] at hsum
  have htwo : C (1/2 : ℝ) * (2 : Scalar d) = 1 := by
    apply Subtype.ext; funext _; change (1/2 : ℝ) * 2 = 1; norm_num
  linear_combination -(divTensor m (ricci m) u) * htwo - C (1/2) * hsum

end

end DimensionalUnification.Geometry

#print axioms DimensionalUnification.Geometry.ricci_symmetric
#print axioms DimensionalUnification.Geometry.div_scalar_metric
#print axioms DimensionalUnification.Geometry.contracted_bianchi_chart
