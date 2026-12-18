import Unification.Jacobson
import Unification.Unruh
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Curvature and local horizon focusing in coordinates

A Lean formalization of the logical structure of Jacobson's 1995 argument.
The null-cone algebra in `Unification.Jacobson`, the pointwise contracted
Bianchi identity in normal coordinates, and Raychaudhuri focusing at equilibrium
pencils are proved mathematically. Equilibrium means zero expansion, shear and
twist on the screen. The thermodynamic relations and chart-to-global interface
are structure fields, matching the thermodynamic and geometric inputs to Jacobson's
argument.

Indices range over a finite real coordinate chart on all of ℝᵈ. Matrices of
smooth scalar functions let the same Christoffel symbols be differentiated,
contracted and evaluated at a point. `Metric.ofComponents` constructs the
smooth inverse from the nowhere-zero determinant. The algebraic curvature
identities hold in every signature. The contracted identity and focusing use
a Lorentz frame with g(p) = η and ∂g(p) = 0.
-/

namespace Unification.Geometry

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

/-! ## Contracted Bianchi at a normal Lorentz frame -/

def sign (a : Fin d) : ℝ := if a.val = 0 then -1 else 1

/-- The metric is diagonal Minkowski and all first metric partials
vanish at this point. Different points may use different coordinate charts. -/
structure NormalAt (m : Metric d) (p : Vec d) : Prop where
  metric_at : ∀ a e, ev p (m.g a e) = if a = e then sign a else 0
  dg_zero : ∀ i a b, ev p (D i (m.g a b)) = 0

variable {m} {p : Vec d} (n : NormalAt m p)

theorem NormalAt.inverse_at (n : NormalAt m p) (a e : Fin d) :
    ev p (m.inv a e) = if e = a then sign a else 0 := by
  have h := congrArg (fun A : Tensor d => ev p (A a e)) m.inverse
  simp only [Matrix.mul_apply, map_sum, map_mul, n.metric_at, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  by_cases eq : e = a
  · subst e
    simp only [Matrix.one_apply_eq, map_one] at h
    simp only [ite_true]
    unfold sign at h ⊢
    split at h <;> simp_all
    linarith
  · simp only [Matrix.one_apply_ne (Ne.symm eq), map_zero] at h
    have hs : sign a ≠ 0 := by unfold sign; split <;> norm_num
    simpa [eq] using (mul_eq_zero.mp h).resolve_left hs

include n in
theorem inverse_partial_zero (i a b : Fin d) : ev p (D i (m.inv a b)) = 0 := by
  have h := congrArg (fun A : Tensor d => ev p (A a b)) (inverse_derivative m i)
  simpa [DM, Matrix.mul_apply, n.dg_zero] using h

include n in
theorem firstKind_zero (a b c : Fin d) : ev p (firstKind m a b c) = 0 := by
  simp [firstKind, n.dg_zero]

include n in
theorem gamma_zero (a b c : Fin d) : ev p (gamma m a b c) = 0 := by
  simp [gamma, firstKind_zero n]

include n in
theorem gamma_second_partial (i j a b c : Fin d) :
    ev p (D i (D j (gamma m a b c))) = sign a * ev p (D i (D j (firstKind m a b c))) := by
  simp [gamma, n.inverse_at, inverse_partial_zero n, firstKind_zero n, ite_mul]

/-- Contribution of the contracted index r to a Ricci partial in a normal chart,
before multiplication by the diagonal inverse metric. -/
def ricciJetTerm (m : Metric d) (i r a b : Fin d) : Scalar d :=
  D i (D r (firstKind m r b a)) - D i (D b (firstKind m r r a))

include n in
theorem ricci_partial_normal (i a b : Fin d) :
    ev p (D i (ricci m a b)) = ∑ r, sign r * ev p (ricciJetTerm m i r a b) := by
  simp [ricci, riemann, ricciJetTerm, gamma_zero n, gamma_second_partial n, mul_sub]

/-- The third derivatives cancel in pairs after exchanging the two contracted
indices. Both the derivative and metric symmetries hold as function equalities. -/
theorem jet_cancellation (m : Metric d) (a r b : Fin d) :
    2 * (ricciJetTerm m a r a b + ricciJetTerm m r a r b) =
      ricciJetTerm m b r a a + ricciJetTerm m b a r r := by
  simp only [ricciJetTerm, firstKind, map_add, map_sub, D_mul, D_const, zero_mul,
    zero_add, D_comm, m.symm]
  ring

/-- Component b of the Levi-Civita divergence of a covariant two-tensor. -/
def divTensor (m : Metric d) (A : Tensor d) (b : Fin d) : Scalar d :=
  ∑ i, ∑ a, m.inv i a * (D i (A a b) -
    ∑ e, (gamma m e i a * A e b + gamma m e i b * A a e))

include n in
theorem div_normal (A : Tensor d) (b : Fin d) :
    ev p (divTensor m A b) = ∑ a, sign a * ev p (D a (A a b)) := by
  simp [divTensor, n.inverse_at, gamma_zero n, ite_mul]

include n in
theorem scalar_partial_normal (b : Fin d) : ev p (D b (scalarCurvature m)) =
    ∑ a, sign a * ev p (D b (ricci m a a)) := by
  simp [scalarCurvature, inverse_partial_zero n, n.inverse_at, ite_mul]

include n in
theorem contracted_bianchi_normal (b : Fin d) :
    ev p (divTensor m (ricci m) b) = (1/2 : ℝ) * ev p (D b (scalarCurvature m)) := by
  let X (a r : Fin d) := sign a * (sign r * ev p (ricciJetTerm m a r a b))
  let Y (a r : Fin d) := sign a * (sign r * ev p (ricciJetTerm m b r a a))
  have pair (a r : Fin d) : 2 * (X a r + X r a) = Y a r + Y r a := by
    have h := congrArg (ev p) (jet_cancellation m a r b)
    simp only [map_mul, map_add, map_ofNat] at h
    dsimp [X, Y]
    linear_combination sign a * sign r * h
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun a _ =>
    Finset.sum_congr (s₁ := Finset.univ) rfl (fun r _ => pair a r))
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at h
  rw [Finset.sum_comm (f := fun a r => X r a), Finset.sum_comm (f := fun a r => Y r a)] at h
  calc
    _ = ∑ a, ∑ r, X a r := by simp [div_normal n, ricci_partial_normal n, Finset.mul_sum, X]
    _ = 1 / 2 * ∑ a, ∑ r, Y a r := by linarith
    _ = _ := by rw [scalar_partial_normal n]; simp [Y, ricci_partial_normal n, Finset.mul_sum]

/-- The Einstein tensor as a covariant coordinate field. -/
def einsteinTensor (m : Metric d) : Tensor d :=
  fun a b => ricci m a b - C (1/2) * scalarCurvature m * m.g a b


include n in
theorem einstein_divergence_zero (b : Fin d) : ev p (divTensor m (einsteinTensor m) b) = 0 := by
  have h := contracted_bianchi_normal n b
  rw [div_normal n] at h ⊢
  have hs : sign b * sign b = 1 := by unfold sign; split <;> norm_num
  have hc : ev p (C (1/2)) = 1/2 := rfl
  simp only [einsteinTensor, map_sub, D_mul, D_const, zero_mul, zero_add, map_add, map_mul,
    n.dg_zero, mul_zero, add_zero, n.metric_at, hc, mul_sub, Finset.sum_sub_distrib]
  rw [h]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  linear_combination -(1/2 : ℝ) * ev p (D b (scalarCurvature m)) * hs

/-! ## Covariant Riemann tensor and second Bianchi at a normal point (Stage 1) -/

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

theorem covariantRiemann_skew_last (m : Metric d) (a b c t : Fin d) :
    covariantRiemann m a b c t = -covariantRiemann m a b t c := by
  simp only [covariantRiemann, riemann_skew m _ b c t, mul_neg, Finset.sum_neg_distrib]

theorem covariantRiemann_first_bianchi (m : Metric d) (a b c t : Fin d) :
    covariantRiemann m a b c t + covariantRiemann m a c t b + covariantRiemann m a t b c = 0 := by
  simp only [covariantRiemann, ← Finset.sum_add_distrib, ← mul_add, first_bianchi, mul_zero,
    Finset.sum_const_zero]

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

/-- Pair exchange symmetry `R_{abct} = R_{ctab}` of the covariant Riemann tensor. -/
theorem covariantRiemann_pair_symm (m : Metric d) (a b c t : Fin d) :
    covariantRiemann m a b c t = covariantRiemann m c t a b := by
  apply Subtype.ext
  funext x
  let R (p q r s : Fin d) : ℝ := ev x (covariantRiemann m p q r s)
  have b1 : R a b c t + R a c t b + R a t b c = 0 := by
    simpa [R] using congrArg (ev x) (covariantRiemann_first_bianchi m a b c t)
  have b2 : R b c t a + R b t a c + R b a c t = 0 := by
    simpa [R] using congrArg (ev x) (covariantRiemann_first_bianchi m b c t a)
  have b3 : R c t a b + R c a b t + R c b t a = 0 := by
    simpa [R] using congrArg (ev x) (covariantRiemann_first_bianchi m c t a b)
  have b4 : R t a b c + R t b c a + R t c a b = 0 := by
    simpa [R] using congrArg (ev x) (covariantRiemann_first_bianchi m t a b c)
  have sf : ∀ p q r s, R p q r s = -R q p r s := fun p q r s => by
    simpa [R] using congrArg (ev x) (covariantRiemann_skew_first m p q r s)
  have sl : ∀ p q r s, R p q r s = -R p q s r := fun p q r s => by
    simpa [R] using congrArg (ev x) (covariantRiemann_skew_last m p q r s)
  have h1 := sf b a c t
  have h2 := sf c a b t
  have h3 := sl a c b t
  have h4 := sf t a b c
  have h5 := sf b c t a
  have h6 := sl c b a t
  have h7 := sf t b c a
  have h8 := sl b t c a
  have h9 := sf t c a b
  have h10 := sl c t b a
  change R a b c t = R c t a b
  linarith

include n in
/-- First partial derivative of the `(1,3)` Riemann tensor at a normal point. -/
theorem riemann_partial_normal (u a b c t : Fin d) :
    ev p (D u (riemann m a b c t)) =
      ev p (D u (D c (gamma m a t b))) - ev p (D u (D t (gamma m a c b))) := by
  simp [riemann, gamma_zero n]

include n in
/-- First partial derivative of the `(0,4)` covariant Riemann tensor at a normal point. -/
theorem covariantRiemann_partial_normal (u a b c t : Fin d) :
    ev p (D u (covariantRiemann m a b c t)) =
      sign a * ev p (D u (riemann m a b c t)) := by
  simp [covariantRiemann, n.metric_at, n.dg_zero, ite_mul]

include n in
/-- **Stage 1 (Second Bianchi identity at a normal point).**
At a normal point `p`, the Christoffel symbols vanish so the covariant derivative of the
Riemann tensor reduces to its coordinate partial, and the cyclic sum of partials in
`(u, c, t)` vanishes by Schwarz symmetry of mixed second derivatives. -/
theorem second_bianchi_normal (u a b c t : Fin d) :
    ev p (D u (riemann m a b c t) + D c (riemann m a b t u) + D t (riemann m a b u c)) = 0 := by
  simp only [map_add, riemann_partial_normal n]
  rw [D_comm c u (gamma m a t b), D_comm t u (gamma m a c b), D_comm t c (gamma m a u b)]
  ring

include n in
/-- Covariant `(0,4)` form of the second Bianchi identity at a normal point. -/
theorem covariant_second_bianchi_normal (u a b c t : Fin d) :
    ev p (D u (covariantRiemann m a b c t) + D c (covariantRiemann m a b t u) +
      D t (covariantRiemann m a b u c)) = 0 := by
  simp only [map_add, covariantRiemann_partial_normal n, ← mul_add]
  have h := second_bianchi_normal n u a b c t
  simp only [map_add] at h
  rw [h, mul_zero]

/-! ## Contracted Bianchi from second Bianchi at a normal point (Stage 2) -/

theorem sign_mul_self (a : Fin d) : sign a * sign a = 1 := by
  unfold sign; split <;> norm_num

include n in
/-- Differentiating first-pair skew of `covariantRiemann` at a normal point relates
partials of `R^a_{bct}` and `R^b_{act}` via `sign`. -/
theorem riemann_partial_skew_first_normal (u a b c t : Fin d) :
    sign a * ev p (D u (riemann m a b c t)) = -(sign b * ev p (D u (riemann m b a c t))) := by
  have h := congrArg (fun f => ev p (D u f)) (covariantRiemann_skew_first m a b c t)
  simp only [map_neg, covariantRiemann_partial_normal n] at h
  exact h

/-- Once-contracted second Bianchi identity at a point `p`, derived purely from an
assumed cyclic derivative identity (`second_bianchi_normal`) and `riemann_skew`. -/
theorem once_contracted_bianchi_of_second_bianchi
    (hBianchi : ∀ u a b c t,
      ev p (D u (riemann m a b c t) + D c (riemann m a b t u) + D t (riemann m a b u c)) = 0)
    (u b t : Fin d) :
    ev p (D u (ricci m b t)) - ev p (D t (ricci m b u)) +
      ∑ a, ev p (D a (riemann m a b t u)) = 0 := by
  have hsum : ∑ a : Fin d,
      ev p (D u (riemann m a b a t) + D a (riemann m a b t u) + D t (riemann m a b u a)) = 0 :=
    Finset.sum_eq_zero fun a _ => hBianchi u a b a t
  have h1 : (∑ a : Fin d, ev p (D u (riemann m a b a t))) = ev p (D u (ricci m b t)) := by
    simp only [ricci, map_sum]
  have h3 : (∑ a : Fin d, ev p (D t (riemann m a b u a))) = -ev p (D t (ricci m b u)) := by
    simp only [ricci, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [riemann_skew m a b u a, map_neg, map_neg]
  simp only [map_add, Finset.sum_add_distrib] at hsum
  rw [h1, h3] at hsum
  linarith

include n in
/-- Twice-contracted Bianchi identity `∇^a R_{au} = (1/2) ∂_u R` at a normal point,
routed through `second_bianchi_normal` rather than `jet_cancellation`. -/
theorem contracted_bianchi_of_second_bianchi
    (hBianchi : ∀ u a b c t,
      ev p (D u (riemann m a b c t) + D c (riemann m a b t u) + D t (riemann m a b u c)) = 0)
    (u : Fin d) :
    ev p (divTensor m (ricci m) u) = (1/2 : ℝ) * ev p (D u (scalarCurvature m)) := by
  have hsum : ∑ b : Fin d, sign b * (ev p (D u (ricci m b b)) - ev p (D b (ricci m b u)) +
      ∑ a, ev p (D a (riemann m a b b u))) = 0 :=
    Finset.sum_eq_zero fun b _ => by
      rw [once_contracted_bianchi_of_second_bianchi hBianchi u b b, mul_zero]
  have hthird : (∑ b : Fin d, sign b * ∑ a : Fin d, ev p (D a (riemann m a b b u))) =
      -ev p (divTensor m (ricci m) u) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, div_normal n, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hinner : (∑ b : Fin d, sign b * ev p (D a (riemann m a b b u))) =
        -(sign a * ∑ b : Fin d, ev p (D a (riemann m b a b u))) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hskew := riemann_partial_skew_first_normal n a a b b u
      have hsa := sign_mul_self a
      have hsb := sign_mul_self b
      linear_combination sign a * sign b * hskew
        - (sign b * ev p (D a (riemann m a b b u))) * hsa
        - (sign a * ev p (D a (riemann m b a b u))) * hsb
    rw [hinner]
    simp only [ricci, map_sum]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  rw [← scalar_partial_normal n u, ← div_normal n (ricci m) u, hthird] at hsum
  linarith

include n in
/-- **Stage 2 (Contracted Bianchi / divergence-free Einstein tensor from second Bianchi).**
Given `NormalAt m p` and the normal-point second Bianchi identity, the coordinate
divergence of `einsteinTensor m` vanishes at `p`. -/
theorem einstein_divergence_zero_of_second_bianchi
    (hBianchi : ∀ u a b c t,
      ev p (D u (riemann m a b c t) + D c (riemann m a b t u) + D t (riemann m a b u c)) = 0)
    (b : Fin d) :
    ev p (divTensor m (einsteinTensor m) b) = 0 := by
  have h := contracted_bianchi_of_second_bianchi n hBianchi b
  rw [div_normal n] at h ⊢
  have hs := sign_mul_self b
  have hc : ev p (C (1/2)) = 1/2 := rfl
  simp only [einsteinTensor, map_sub, D_mul, D_const, zero_mul, zero_add, map_add, map_mul,
    n.dg_zero, mul_zero, add_zero, n.metric_at, hc, mul_sub, Finset.sum_sub_distrib]
  rw [h]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  linear_combination -(1/2 : ℝ) * ev p (D b (scalarCurvature m)) * hs

@[deprecated einstein_divergence_zero (since := "2026-12-13")]
alias einstein_divergence_zero_via_second_bianchi := einstein_divergence_zero

/-! ## Full-chart second Bianchi, contracted Bianchi, and divergence-free Einstein tensor -/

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

/-- **Full-chart divergence-free Einstein tensor** (no `NormalAt` hypothesis):
`∇^a G_{ab} = 0` identically in `Scalar d`, combining `contracted_bianchi_chart` and
`div_scalar_metric`. -/
theorem einstein_divergence_zero_chart (m : Metric d) (b : Fin d) :
    divTensor m (einsteinTensor m) b = 0 := by
  have hsub (A B : Tensor d) :
      divTensor m (A - B) b = divTensor m A b - divTensor m B b := by
    unfold divTensor
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.sub_apply, map_sub]
    have he :
        (∑ e, (gamma m e i a * (A e b - B e b) + gamma m e i b * (A a e - B a e))) =
        (∑ e, (gamma m e i a * A e b + gamma m e i b * A a e)) -
        (∑ e, (gamma m e i a * B e b + gamma m e i b * B a e)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e _ => by ring
    rw [he]
    ring
  have hE : einsteinTensor m = ricci m - (C (1/2) * scalarCurvature m) • m.g := by
    ext a c
    simp [einsteinTensor, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hE, hsub, contracted_bianchi_chart, div_scalar_metric, D_mul, D_const, zero_mul, zero_add,
    sub_self]

/-! ## Expansion of an affinely parametrized congruence -/

abbrev Velocity (d : ℕ) := Fin d → Scalar d

def value (p : Vec d) (k : Velocity d) : Vec d := fun a => ev p (k a)

/-- Covariant velocity gradient, with vector index first. -/
def deformation (m : Metric d) (k : Velocity d) : Tensor d :=
  fun a i => D i (k a) + ∑ b, gamma m a i b * k b

def acceleration (m : Metric d) (k : Velocity d) (a : Fin d) : Scalar d :=
  ∑ i, k i * deformation m k a i

def expansion (m : Metric d) (k : Velocity d) : Scalar d := (deformation m k).trace

def along (k : Velocity d) (f : Scalar d) : Scalar d := ∑ i, k i * D i f

def atPoint (p : Vec d) (A : Tensor d) : Matrix (Fin d) (Fin d) ℝ :=
  fun a b => ev p (A a b)

include n in
theorem deformation_normal (k : Velocity d) (a i : Fin d) :
    ev p (deformation m k a i) = ev p (D i (k a)) := by
  simp [deformation, gamma_zero n]

include n in
/-- Commuting coordinate partials of k leaves the curvature acting on k. -/
theorem deformation_commutator (k : Velocity d) (a i : Fin d) :
    ev p (D a (deformation m k a i)) - ev p (D i (deformation m k a a)) =
      ∑ b, ev p (riemann m a b a i) * ev p (k b) := by
  simp [deformation, riemann, gamma_zero n, D_comm i a, sub_mul, Finset.sum_sub_distrib]

include n in
/-- Trace of the differentiated geodesic equation before enforcing equilibrium. -/
theorem expansion_transport (k : Velocity d) :
    (∑ a, ev p (D a (acceleration m k a))) =
      ev p (along k (expansion m k)) +
      ((atPoint p (deformation m k)) * (atPoint p (deformation m k))).trace +
      value p k ⬝ᵥ (atPoint p (ricci m) *ᵥ value p k) := by
  let B := atPoint p (deformation m k)
  let u := value p k
  have term (a i : Fin d) :
      ev p (D a (k i * deformation m k a i)) =
        u i * ev p (D i (deformation m k a a)) + B a i * B i a +
        u i * ∑ b, ev p (riemann m a b a i) * u b := by
    have h := deformation_commutator n k a i
    simp only [D_mul, map_add, map_mul]
    change _ = ev p (k i) * _ + ev p (deformation m k a i) * ev p (deformation m k i a) +
      ev p (k i) * ∑ b, ev p (riemann m a b a i) * ev p (k b)
    rw [deformation_normal n k i a]
    linear_combination ev p (k i) * h
  have curvature : (∑ a, ∑ i, u i * ∑ b, ev p (riemann m a b a i) * u b) =
      u ⬝ᵥ (atPoint p (ricci m) *ᵥ u) := by
    rw [Finset.sum_comm]
    unfold dotProduct Matrix.mulVec
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    rw [← Finset.sum_mul]
    have sym := congrFun (congrFun (ricci_symmetric m).eq i) b
    change ricci m b i = ricci m i b at sym
    change _ = ev p (ricci m i b) * u b
    rw [← sym]
    simp [ricci]
  simp only [acceleration, map_sum, term, Finset.sum_add_distrib, curvature]
  congr 2
  · rw [Finset.sum_comm]
    simp [along, expansion, Matrix.trace, Matrix.diag, Finset.mul_sum, u, value]

open Unification.Jacobson

/-- Metric square of the tangent field in the varying chart metric. -/
def tangentSquare (m : Metric d) (k : Velocity d) : Scalar d :=
  ∑ a, ∑ b, m.g a b * k a * k b

/-- A local field equation can be differentiated at the centre of its germ. -/
theorem partial_zero_of_germ {f : Scalar d} (h : f.val =ᶠ[𝓝 p] 0) (i : Fin d) :
    ev p (D i f) = 0 := by
  change fderiv ℝ f.val p _ = 0
  rw [h.fderiv_eq]
  simp

/-- Local congruence data at equilibrium in the sense of Jacobson (1995).
The screen is k⊥/⟨k⟩. Vanishing of its induced optical map states zero
expansion, shear and twist together. -/
structure Equilibrium (m : Metric d) (p : Vec d) (u : Vec d) where
  k : Velocity d
  tangent : value p k = u
  /-- Nonzero horizon generator (Jacobson 1995). -/
  nonzero : u ≠ 0
  /-- The congruence is null near the cross section (Jacobson 1995, Eq. 3). -/
  null_near : (tangentSquare m k).val =ᶠ[𝓝 p] 0
  /-- Affine geodesic equation on a neighbourhood of the point (Jacobson 1995). -/
  geodesic : ∀ a, (acceleration m k a).val =ᶠ[𝓝 p] 0
  /-- Zero optical tensor on the screen at the equilibrium cross section (Jacobson 1995,
  Eq. 5, with hypersurface orthogonality supplying zero twist). -/
  screen_zero : ∀ v, minkowskiForm u v = 0 →
    ∃ t : ℝ, atPoint p (deformation m k) *ᵥ v = t • u

include n in
/-- Differentiating nullity puts the image of the velocity gradient in k⊥. -/
theorem deformation_perpendicular {u : Vec d} (q : Equilibrium m p u) (v : Vec d) :
    minkowskiForm u (atPoint p (deformation m q.k) *ᵥ v) = 0 := by
  have col (i : Fin d) : ∑ a, ev p (q.k a) * (sign a * ev p (D i (q.k a))) = 0 := by
    have h := partial_zero_of_germ q.null_near i
    simp [tangentSquare, n.dg_zero, n.metric_at, ite_mul, mul_comm, mul_left_comm, mul_assoc,
      mul_add, Finset.sum_add_distrib] at h
    simp only [mul_left_comm]
    linarith
  conv_lhs => arg 1; rw [← q.tangent]
  unfold minkowskiForm minkowskiMatrix
  simp only [dotProduct, Matrix.mulVec_diagonal]
  simp only [dotProduct, Matrix.mulVec, value, atPoint,
    deformation_normal n, Finset.mul_sum]
  change (∑ a, ∑ i, ev p (q.k a) * (sign a * (ev p (D i (q.k a)) * v i))) = 0
  simp_rw [← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, mul_assoc _ (sign _) _, col, zero_mul, Finset.sum_const_zero]

include n in
/-- The optical endomorphism can have nonzero longitudinal components even at
equilibrium. Its cube vanishes along the flag V → k⊥ → ⟨k⟩ → 0. -/
theorem optical_cube_zero {u : Vec d} (q : Equilibrium m p u) :
    (atPoint p (deformation m q.k)) ^ 3 = 0 := by
  let B := atPoint p (deformation m q.k)
  have hBu : B *ᵥ u = 0 := by
    rw [← q.tangent]
    funext a
    have h := (q.geodesic a).self_of_nhds
    change ev p (acceleration m q.k a) = 0 at h
    simpa [B, acceleration, atPoint, value, Matrix.mulVec, dotProduct, mul_comm] using h
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  obtain ⟨t, ht⟩ := q.screen_zero (B *ᵥ v) (deformation_perpendicular n q v)
  change B ^ 3 *ᵥ v = (0 : Matrix _ _ ℝ) *ᵥ v
  rw [pow_succ, pow_two, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ht,
    Matrix.mulVec_smul, hBu, smul_zero, Matrix.zero_mulVec]

include n in
theorem expansion_zero {u : Vec d} (q : Equilibrium m p u) : ev p (expansion m q.k) = 0 := by
  have h := (Matrix.isNilpotent_trace_of_isNilpotent ⟨3, optical_cube_zero n q⟩).eq_zero
  simpa [expansion, Matrix.trace, Matrix.diag, atPoint] using h

include n in
theorem raychaudhuri_focusing {u : Vec d} (q : Equilibrium m p u) :
    ev p (along q.k (expansion m q.k)) = -(u ⬝ᵥ (atPoint p (ricci m) *ᵥ u)) := by
  let B := atPoint p (deformation m q.k)
  have nil : IsNilpotent (B * B) := by
    refine ⟨3, ?_⟩
    rw [← pow_two, ← pow_mul, Nat.mul_comm 2 3, pow_mul, show B^3 = 0 from optical_cube_zero n q,
      zero_pow (by decide : 2 ≠ 0)]
  have ht : (B * B).trace = 0 :=
    (Matrix.isNilpotent_trace_of_isNilpotent nil).eq_zero
  have h := expansion_transport n q.k
  rw [q.tangent, ht] at h
  simp only [fun a => partial_zero_of_germ (q.geodesic a) a, Finset.sum_const_zero, add_zero] at h
  linarith

theorem along_eq_fderiv (p : Vec d) (k : Velocity d) (f : Scalar d) :
    ev p (along k f) = fderiv ℝ f.val p (value p k) := by
  nth_rw 1 [pi_eq_sum_univ' (value p k)]
  simp [along, D, ev, value, smul_eq_mul]

include n in
/-- The ordinary affine-parameter derivative along a curve through the point
with the specified generator as its velocity. -/
theorem affine_expansion_derivative {u : Vec d} (q : Equilibrium m p u)
    {curve : ℝ → Vec d} {t : ℝ} (hp : curve t = p) (hc : HasDerivAt curve u t) :
    HasDerivAt ((expansion m q.k).val ∘ curve) (-(u ⬝ᵥ (atPoint p (ricci m) *ᵥ u))) t := by
  have hf : ContDiff ℝ ∞ (expansion m q.k).val := (expansion m q.k).property
  have h := ((hf.differentiable (by simp) (curve t)).hasFDerivAt.comp_hasDerivAt t hc)
  have slope := raychaudhuri_focusing n q
  rw [along_eq_fderiv, q.tangent] at slope
  rwa [hp, slope] at h

include n in
/-- For a transverse area element satisfying A′ = θ A near equilibrium, its
ordinary second derivative is −Ric(k,k) A. This also covers nonlinear pencils. -/
theorem area_second_derivative {u : Vec d} (q : Equilibrium m p u)
    {curve : ℝ → Vec d} {t : ℝ} (hp : curve t = p) (hc : HasDerivAt curve u t)
    (area : ℝ → ℝ) (area_rate : ∀ᶠ s in 𝓝 t,
      HasDerivAt area ((expansion m q.k).val (curve s) * area s) s) :
    HasDerivAt (deriv area) (-(u ⬝ᵥ (atPoint p (ricci m) *ᵥ u)) * area t) t := by
  have ht := affine_expansion_derivative n q hp hc
  have ha := area_rate.self_of_nhds
  have prod := ht.mul ha
  have hz : ((expansion m q.k).val ∘ curve) t = 0 := by
    rw [Function.comp_apply, hp]
    exact expansion_zero n q
  rw [hz, zero_mul, add_zero] at prod
  apply prod.congr_of_eventuallyEq
  exact area_rate.mono (fun s hs => hs.deriv)

/-! ## Jacobson interfaces

A normal frame at each point supplies local curvature and its first derivative.
The field-level contracted Bianchi identity uses `div_in_frame` and
`dtrace_in_frame` to read the proved pointwise identity `contracted_bianchi_normal`.
The chart-to-global interface also assumes `div_scalar_metric`. Stress-energy
conservation (`conserved`) and connected-region integration (`connected_const`)
are separate assumptions.
-/

structure Frames (M : Type*) (d : ℕ) where
  metric : M → Metric d
  origin : M → Vec d
  normal : ∀ x, NormalAt (metric x) (origin x)

def Frames.R {M : Type*} (f : Frames M d) (x : M) :=
  atPoint (f.origin x) (ricci (f.metric x))

theorem ricci_at_symmetric (m : Metric d) (p : Vec d) :
    (atPoint p (ricci m)).IsSymm := by
  apply Matrix.ext
  intro i j
  exact congrArg (ev p) (congrFun (congrFun (ricci_symmetric m).eq i) j)

include n in
theorem scalar_eq_frame_trace :
    ev p (scalarCurvature m) = minkowskiTrace (atPoint p (ricci m)) := by
  simp [scalarCurvature, n.inverse_at, ite_mul, minkowskiTrace, minkowskiMatrix, Matrix.trace,
    Matrix.diag, Matrix.diagonal_mul, atPoint, sign]

include n in
/-- At a normal point, `einsteinTensor` agrees with the frame Einstein matrix formed
from `minkowskiTrace` via `scalar_eq_frame_trace`. -/
theorem einsteinTensor_atPoint_eq :
    atPoint p (einsteinTensor m) =
      atPoint p (ricci m) -
        ((1/2 : ℝ) * minkowskiTrace (atPoint p (ricci m))) • minkowskiMatrix d := by
  ext a b
  have hs := scalar_eq_frame_trace n
  have hc : ev p (C (1/2)) = 1/2 := rfl
  simp only [atPoint, einsteinTensor, map_sub, map_mul, hc, hs, n.metric_at,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, minkowskiMatrix, Matrix.diagonal_apply, sign]

structure Region (M : Type*) (d : ℕ) extends Frames M d where
  T : M → Matrix (Fin d) (Fin d) ℝ
  div : (M → Matrix (Fin d) (Fin d) ℝ) →ₗ[ℝ] (M → Vec d)
  extDeriv : (M → ℝ) →ₗ[ℝ] (M → Vec d)
  /-- Components of the global Ricci divergence in the chosen local chart. -/
  div_in_frame : ∀ x b, div toFrames.R x b = ev (origin x) (divTensor (metric x) (ricci (metric x)) b)
  /-- Components of the global scalar differential in the same chart. -/
  dtrace_in_frame : ∀ x b, extDeriv (fun y => minkowskiTrace (toFrames.R y)) x b =
    ev (origin x) (D b (scalarCurvature (metric x)))
  /-- Local stress-energy conservation (Einstein 1915, Jacobson 1995). -/
  conserved : div T = 0
  /-- Action of the field divergence on scalar metric multiples. -/
  div_scalar_metric : ∀ f, div (scalarMetricField d f) = extDeriv f
  /-- Connected-region integration principle from the Jacobson field interface. -/
  connected_const : ∀ f, extDeriv f = 0 → ∃ c : ℝ, ∀ x, f x = c

variable {M : Type*}

theorem region_contracted_bianchi (s : Region M d) :
    s.div s.R = (1/2 : ℝ) • s.extDeriv (fun x => minkowskiTrace (s.R x)) := by
  funext x b
  change s.div s.R x b = (1/2 : ℝ) * s.extDeriv _ x b
  rw [s.div_in_frame, s.dtrace_in_frame]
  exact contracted_bianchi_normal (s.normal x) b

def Region.toDiffGeom (s : Region M d) : SpacetimeDiffGeom M d where
  T := s.T
  R := s.R
  div := s.div
  extDeriv := s.extDeriv
  div_T_eq_zero := s.conserved
  contracted_bianchi := region_contracted_bianchi s
  div_scalar_metric := s.div_scalar_metric
  connected_const := s.connected_const

/-- Smart constructor for `Region` from a normal frame field `Frames M d` and
chart-to-global compatibility of `div` and `extDeriv`. Discharges `Region.div_scalar_metric`
from the proved coordinate metric-compatibility theorem `Geometry.div_scalar_metric`
instead of assuming `div (f • G) = extDeriv f` directly. -/
def Region.ofNormalAt (frames : Frames M d)
    (T : M → Matrix (Fin d) (Fin d) ℝ)
    (div : (M → Matrix (Fin d) (Fin d) ℝ) →ₗ[ℝ] (M → Vec d))
    (extDeriv : (M → ℝ) →ₗ[ℝ] (M → Vec d))
    (div_in_frame : ∀ x b, div frames.R x b =
      ev (frames.origin x) (divTensor (frames.metric x) (ricci (frames.metric x)) b))
    (dtrace_in_frame : ∀ x b, extDeriv (fun y => minkowskiTrace (frames.R y)) x b =
      ev (frames.origin x) (D b (scalarCurvature (frames.metric x))))
    (scalar_in_frame : ∀ (f : M → ℝ) (x : M), ∃ fChart : Scalar d,
      (∀ b, div (scalarMetricField d f) x b =
        ev (frames.origin x) (divTensor (frames.metric x) (fChart • (frames.metric x).g) b)) ∧
      (∀ b, extDeriv f x b = ev (frames.origin x) (D b fChart)))
    (conserved : div T = 0)
    (connected_const : ∀ f, extDeriv f = 0 → ∃ c : ℝ, ∀ x, f x = c) :
    Region M d where
  toFrames := frames
  T := T
  div := div
  extDeriv := extDeriv
  div_in_frame := div_in_frame
  dtrace_in_frame := dtrace_in_frame
  conserved := conserved
  div_scalar_metric := fun f => by
    funext x b
    obtain ⟨fChart, hdiv, hd⟩ := scalar_in_frame f x
    rw [hdiv b, hd b, Unification.Geometry.div_scalar_metric]
  connected_const := connected_const

/-- Past-horizon area *coefficient* obtained by integrating the linear term
λ θ′(0) with positive pencil normalization c (Jacobson 1995, Eqs. 3, 6).
The Jacobson interface only observes this function on null directions. -/
def areaCoefficient (m : Metric d) (p : Vec d) (c : ℝ)
    (generators : ∀ u, IsNull u → Equilibrium m p u) (u : Vec d) : ℝ := by
  classical
  exact if hu : IsNull u then
    -c * ev p (along (generators u hu).k (expansion m (generators u hu).k)) else 0

include n in
theorem raychaudhuri_area (c : ℝ) (generators : ∀ u, IsNull u → Equilibrium m p u)
    (u : Vec d) (hu : IsNull u) :
    areaCoefficient m p c generators u = c * (u ⬝ᵥ (atPoint p (ricci m) *ᵥ u)) := by
  simp [areaCoefficient, hu, raychaudhuri_focusing n]

include n in
/-- For a unit transverse area and affine interval [-L,0], integration of the
first-order Taylor polynomial of the expansion gives the weight L²/2. -/
theorem integrated_linearized_area (generators : ∀ u, IsNull u → Equilibrium m p u)
    (u : Vec d) (hu : IsNull u) (L : ℝ) :
    (∫ t in (-L)..0, ev p (expansion m (generators u hu).k) +
      t * ev p (along (generators u hu).k (expansion m (generators u hu).k))) =
      areaCoefficient m p (L^2/2) generators u := by
  simp only [expansion_zero n, zero_add, areaCoefficient, dite_eq_left hu,
    intervalIntegral.integral_mul_const, integral_id]
  ring

/-- Horizon measurements and physical inputs for Jacobson (1995). Entropy density,
heat flux and Unruh temperature are stipulated here. `Clausius.balance` supplies the
thermodynamic balance separately. Both heat and first-order area use the same
positive pencil weight `c`. -/
structure Pencils (s : Region M d) where
  /-- Universal entropy density per unit area (Jacobson 1995). -/
  η : ℝ
  /-- Positive area entropy density (Jacobson 1995). -/
  η_pos : 0 < η
  /-- Reduced Planck constant in the Unruh law (Jacobson 1995). -/
  ħ : ℝ
  /-- Positivity of the reduced Planck constant (Jacobson 1995). -/
  ħ_pos : 0 < ħ
  /-- Shared affine-area weight of the past-horizon pencil (Jacobson 1995). -/
  c : ℝ
  /-- Positive affine-area weight on the past horizon (Jacobson 1995). -/
  c_pos : 0 < c
  /-- Local boost acceleration (Jacobson 1995). -/
  κ : M → ℝ
  /-- Positive acceleration fixes the boost orientation (Jacobson 1995). -/
  κ_pos : ∀ x, 0 < κ x
  TU : M → ℝ
  deltaQ : M → Vec d → ℝ
  /-- Symmetry of the stress-energy tensor (Einstein 1915, Jacobson 1995). -/
  T_symm : ∀ x, (s.T x).IsSymm
  /-- Local equilibrium pencil for each null generator (Jacobson 1995). -/
  generators : ∀ x u, IsNull u → Equilibrium (s.metric x) (s.origin x) u
  /-- First-order boost energy flux with the shared pencil weight (Jacobson 1995, Eq. 3). -/
  heat_flux : ∀ x u, IsNull u → deltaQ x u = (κ x * c) * (u ⬝ᵥ (s.T x *ᵥ u))
  /-- Unruh temperature of the boost observer (Unruh 1976, Jacobson 1995). -/
  unruh_temp : ∀ x, TU x = ħ * κ x / (2 * Real.pi)

/-- Smart constructor for `Pencils` that sets `TU x := Unruh.unruhTemperature ħ (κ x)`
and discharges `unruh_temp` automatically (matching `Jacobson.HorizonThermo.ofUnruh`). -/
def Pencils.ofUnruh {s : Region M d}
    (η : ℝ) (η_pos : 0 < η)
    (ħ : ℝ) (ħ_pos : 0 < ħ)
    (c : ℝ) (c_pos : 0 < c)
    (κ : M → ℝ) (κ_pos : ∀ x, 0 < κ x)
    (deltaQ : M → Vec d → ℝ)
    (T_symm : ∀ x, (s.T x).IsSymm)
    (generators : ∀ x u, IsNull u → Equilibrium (s.metric x) (s.origin x) u)
    (heat_flux : ∀ x u, IsNull u → deltaQ x u = (κ x * c) * (u ⬝ᵥ (s.T x *ᵥ u))) :
    Pencils s where
  η := η
  η_pos := η_pos
  ħ := ħ
  ħ_pos := ħ_pos
  c := c
  c_pos := c_pos
  κ := κ
  κ_pos := κ_pos
  TU x := Unruh.unruhTemperature ħ (κ x)
  deltaQ := deltaQ
  T_symm := T_symm
  generators := generators
  heat_flux := heat_flux
  unruh_temp _ := rfl

/-- `Pencils.ofUnruh` sets `TU x` to `Unruh.unruhTemperature ħ (κ x)`. Under a
`RindlerModeReading` at `x`, the squared mode amplitudes equal the Gibbs weights at
inverse temperature `1 / TU x`. -/
theorem Pencils.ofUnruh_temperature {s : Region M d}
    (η : ℝ) (η_pos : 0 < η)
    (ħ : ℝ) (ħ_pos : 0 < ħ)
    (c : ℝ) (c_pos : 0 < c)
    (κ : M → ℝ) (κ_pos : ∀ x, 0 < κ x)
    (deltaQ : M → Vec d → ℝ)
    (T_symm : ∀ x, (s.T x).IsSymm)
    (generators : ∀ x u, IsNull u → Equilibrium (s.metric x) (s.origin x) u)
    (heat_flux : ∀ x u, IsNull u → deltaQ x u = (κ x * c) * (u ⬝ᵥ (s.T x *ᵥ u)))
    (x : M) {freq : ℝ} (reading : Unruh.RindlerModeReading freq (κ x)) :
    (Pencils.ofUnruh η η_pos ħ ħ_pos c c_pos κ κ_pos deltaQ T_symm generators heat_flux).TU x =
      Unruh.unruhTemperature ħ (κ x) ∧
    ∀ n : ℕ, reading.reducedAmplitude n ^ 2 =
      Unruh.gibbsWeight (1 / Unruh.unruhTemperature ħ (κ x)) ħ freq n :=
  ⟨rfl, Unruh.one_temperature (κ x) ħ ħ_pos reading⟩

def Pencils.horizon {s : Region M d} (l : Pencils s) (x : M) : HorizonGeometry d where
  T := s.T x
  R := s.R x
  T_symm := l.T_symm x
  R_symm := ricci_at_symmetric _ _
  η := l.η
  η_pos := l.η_pos
  ħ := l.ħ
  ħ_pos := l.ħ_pos
  κ := l.κ x
  κ_pos := l.κ_pos x
  c := l.c
  c_pos := l.c_pos
  deltaQ := l.deltaQ x
  deltaA := areaCoefficient _ _ l.c (l.generators x)
  TU := l.TU x
  heat_flux := l.heat_flux x
  unruh_temp := l.unruh_temp x
  raychaudhuri_area := raychaudhuri_area (s.normal x) l.c (l.generators x)

def Pencils.toHorizonField {s : Region M d} (l : Pencils s) : SpacetimeHorizonField M d where
  toSpacetimeDiffGeom := s.toDiffGeom
  η := l.η
  η_pos := l.η_pos
  ħ := l.ħ
  ħ_pos := l.ħ_pos
  c := l.c
  c_pos := l.c_pos
  horizon := l.horizon
  horizon_T _ := rfl
  horizon_R _ := rfl
  horizon_η _ := rfl
  horizon_ħ _ := rfl
  horizon_c _ := rfl

structure Clausius {s : Region M d} (l : Pencils s) : Prop where
  /-- Horizon equilibrium heat balance δQ = T_U η δA (Jacobson 1995, Eq. 1). -/
  balance : ∀ x u, IsNull u → l.deltaQ x u =
    l.TU x * l.η * areaCoefficient _ _ l.c (l.generators x) u

/-- Jacobson's field equation from Clausius balance at every equilibrium pencil.
The chart-to-global interface lifts pointwise Bianchi, and the shared positive
pencil weight cancels from the coupling. -/
theorem einstein_of_coordinate_pencils (hd : 3 ≤ d) (s : Region M d) (l : Pencils s)
    (clausius : Clausius l) :
    ∃ Λ : ℝ, ∀ x, s.R x - ((1/2 : ℝ) * minkowskiTrace (s.R x)) • minkowskiMatrix d +
      Λ • minkowskiMatrix d = couplingConstant l.ħ l.η • s.T x :=
  jacobson_einstein_equation hd l.toHorizonField clausius.balance

/-- Einstein-equation corollary with `Pencils.unruh_temp` discharged via `Pencils.ofUnruh`. -/
theorem einstein_of_coordinate_pencils_ofUnruh (hd : 3 ≤ d) (s : Region M d)
    (η : ℝ) (η_pos : 0 < η)
    (ħ : ℝ) (ħ_pos : 0 < ħ)
    (c : ℝ) (c_pos : 0 < c)
    (κ : M → ℝ) (κ_pos : ∀ x, 0 < κ x)
    (deltaQ : M → Vec d → ℝ)
    (T_symm : ∀ x, (s.T x).IsSymm)
    (generators : ∀ x u, IsNull u → Equilibrium (s.metric x) (s.origin x) u)
    (heat_flux : ∀ x u, IsNull u → deltaQ x u = (κ x * c) * (u ⬝ᵥ (s.T x *ᵥ u)))
    (balance : ∀ x u, IsNull u → deltaQ x u =
      Unruh.unruhTemperature ħ (κ x) * η * areaCoefficient _ _ c (generators x) u) :
    ∃ Λ : ℝ, ∀ x, s.R x - ((1/2 : ℝ) * minkowskiTrace (s.R x)) • minkowskiMatrix d +
      Λ • minkowskiMatrix d = couplingConstant ħ η • s.T x :=
  einstein_of_coordinate_pencils hd s
    (Pencils.ofUnruh η η_pos ħ ħ_pos c c_pos κ κ_pos deltaQ T_symm generators heat_flux)
    ⟨balance⟩

/-- Einstein-equation corollary discharging `Region.div_scalar_metric` via `Region.ofNormalAt`,
`contracted_bianchi` via `contracted_bianchi_normal`, and `Pencils.unruh_temp` via
`Pencils.ofUnruh`. -/
theorem einstein_of_normal_pencils_ofUnruh (hd : 3 ≤ d)
    (frames : Frames M d)
    (T : M → Matrix (Fin d) (Fin d) ℝ)
    (div : (M → Matrix (Fin d) (Fin d) ℝ) →ₗ[ℝ] (M → Vec d))
    (extDeriv : (M → ℝ) →ₗ[ℝ] (M → Vec d))
    (div_in_frame : ∀ x b, div frames.R x b =
      ev (frames.origin x) (divTensor (frames.metric x) (ricci (frames.metric x)) b))
    (dtrace_in_frame : ∀ x b, extDeriv (fun y => minkowskiTrace (frames.R y)) x b =
      ev (frames.origin x) (D b (scalarCurvature (frames.metric x))))
    (scalar_in_frame : ∀ (f : M → ℝ) (x : M), ∃ fChart : Scalar d,
      (∀ b, div (scalarMetricField d f) x b =
        ev (frames.origin x) (divTensor (frames.metric x) (fChart • (frames.metric x).g) b)) ∧
      (∀ b, extDeriv f x b = ev (frames.origin x) (D b fChart)))
    (conserved : div T = 0)
    (connected_const : ∀ f, extDeriv f = 0 → ∃ c : ℝ, ∀ x, f x = c)
    (η : ℝ) (η_pos : 0 < η)
    (ħ : ℝ) (ħ_pos : 0 < ħ)
    (c : ℝ) (c_pos : 0 < c)
    (κ : M → ℝ) (κ_pos : ∀ x, 0 < κ x)
    (deltaQ : M → Vec d → ℝ)
    (T_symm : ∀ x, (T x).IsSymm)
    (generators : ∀ x u, IsNull u → Equilibrium (frames.metric x) (frames.origin x) u)
    (heat_flux : ∀ x u, IsNull u → deltaQ x u = (κ x * c) * (u ⬝ᵥ (T x *ᵥ u)))
    (balance : ∀ x u, IsNull u → deltaQ x u =
      Unruh.unruhTemperature ħ (κ x) * η * areaCoefficient _ _ c (generators x) u) :
    ∃ Λ : ℝ, ∀ x, frames.R x - ((1/2 : ℝ) * minkowskiTrace (frames.R x)) • minkowskiMatrix d +
      Λ • minkowskiMatrix d = couplingConstant ħ η • T x :=
  einstein_of_coordinate_pencils_ofUnruh hd
    (Region.ofNormalAt frames T div extDeriv div_in_frame dtrace_in_frame scalar_in_frame
      conserved connected_const)
    η η_pos ħ ħ_pos c c_pos κ κ_pos deltaQ T_symm generators heat_flux balance

/-! ## Flat Minkowski witnesses -/

/-- The constant Minkowski metric on all of `ℝᵈ`, with the same matrix as its inverse. -/
def flatMetric (d : ℕ) : Metric d where
  g a b := C (minkowskiMatrix d a b)
  inv a b := C (minkowskiMatrix d a b)
  symm a b := congrArg C ((minkowskiMatrix_isSymm d).apply b a)
  invSymm a b := congrArg C ((minkowskiMatrix_isSymm d).apply b a)
  inverse := by
    apply Matrix.ext
    intro a b
    apply Subtype.ext
    funext p
    let A : Tensor d := fun i j => C (minkowskiMatrix d i j)
    change ev p ((A * A) a b) = ev p ((1 : Tensor d) a b)
    rw [Matrix.mul_apply, map_sum]
    simp only [map_mul]
    change (minkowskiMatrix d * minkowskiMatrix d) a b = ev p ((1 : Tensor d) a b)
    rw [minkowskiMatrix_mul_self]
    by_cases hab : a = b <;> simp [Matrix.one_apply, hab]

/-- The constant Minkowski chart is normal at every point. -/
theorem flat_normal (p : Vec d) : NormalAt (flatMetric d) p where
  metric_at a b := by
    change minkowskiMatrix d a b = _
    by_cases hab : a = b <;> simp [minkowskiMatrix, sign, hab]
  dg_zero _ _ _ := by simp [flatMetric]

/-- The constant Minkowski metric has zero Christoffel symbols. -/
@[simp] theorem flat_gamma (a b c : Fin d) : gamma (flatMetric d) a b c = 0 := by
  simp [gamma, firstKind, flatMetric]

/-- The constant Minkowski metric has zero Ricci curvature. -/
@[simp] theorem flat_ricci : ricci (flatMetric d) = 0 := by
  ext a b
  simp [ricci, riemann]

/-- A constant null velocity field gives an affine equilibrium congruence in Minkowski space. -/
def flatEquilibrium (p u : Vec d) (hu : IsNull u) : Equilibrium (flatMetric d) p u where
  k a := C (u a)
  tangent := rfl
  nonzero := hu.2
  null_near := Filter.Eventually.of_forall fun x => by
    change ev x (tangentSquare (flatMetric d) (fun a => C (u a))) = 0
    simpa [tangentSquare, flatMetric, ev, C, minkowskiForm, dotProduct, Matrix.mulVec,
      Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm] using hu.1
  geodesic a := by
    have h : acceleration (flatMetric d) (fun a => C (u a)) a = 0 := by
      simp [acceleration, deformation]
    rw [h]
    exact Filter.Eventually.of_forall fun _ => rfl
  screen_zero v _ := by
    refine ⟨0, ?_⟩
    have h : deformation (flatMetric d) (fun a => C (u a)) = 0 := by
      ext a b
      simp [deformation]
    have hpoint : atPoint p (0 : Tensor d) = 0 := by
      ext a b
      simp [atPoint]
    simp [h, hpoint]

/-- Use a single global Minkowski chart, centred at each evaluation point. -/
def flatFrames (d : ℕ) : Frames (Vec d) d where
  metric _ := flatMetric d
  origin x := x
  normal := flat_normal

/-- Ricci components vanish at each point of the flat frame field. -/
@[simp] theorem flat_frames_R (x : Vec d) : (flatFrames d).R x = 0 := by
  ext a b
  simp [Frames.R, flatFrames, atPoint]

/-- Base-point differences give a linear operator with exactly the constant fields in its
kernel when `d > 0`. This realizes the abstract region interface on all functions. -/
def flatFieldDifference (d : ℕ) : (Vec d → ℝ) →ₗ[ℝ] (Vec d → Vec d) where
  toFun f x _ := f x - f 0
  map_add' f g := by
    funext x b
    change (f x + g x) - (f 0 + g 0) = (f x - f 0) + (g x - g 0)
    ring
  map_smul' r f := by
    funext x b
    change r * f x - r * f 0 = r * (f x - f 0)
    ring

/-- A Minkowski region with constant metric-proportional stress-energy, including vacuum
when `stress = 0`. The interface is realized by base-point differences of scalars and of
normalized tensor traces. The chart equalities follow because Ricci and its trace vanish. -/
def flatRegion (hd : 3 ≤ d) (stress : ℝ) : Region (Vec d) d where
  toFrames := flatFrames d
  T := scalarMetricField d (fun _ => stress)
  div :=
    { toFun := fun A => flatFieldDifference d (fun x => minkowskiTrace (A x) / d)
      map_add' := fun A B => by
        rw [← map_add]
        congr 1
        funext x
        simp [minkowskiTrace, Matrix.mul_add, Matrix.trace_add, add_div]
      map_smul' := fun r A => by
        rw [← map_smul]
        congr 1
        funext x
        simp [minkowskiTrace, Matrix.trace_smul, mul_div_assoc] }
  extDeriv := flatFieldDifference d
  div_in_frame := by
    intro x b
    change minkowskiTrace ((flatFrames d).R x) / d -
      minkowskiTrace ((flatFrames d).R 0) / d = ev x (divTensor (flatMetric d) (ricci (flatMetric d)) b)
    simp [divTensor, minkowskiTrace]
  dtrace_in_frame := by
    intro x b
    change minkowskiTrace ((flatFrames d).R x) - minkowskiTrace ((flatFrames d).R 0) =
      ev x (D b (scalarCurvature (flatMetric d)))
    simp [scalarCurvature, minkowskiTrace]
  conserved := by
    funext x b
    change minkowskiTrace (stress • minkowskiMatrix d) / d -
      minkowskiTrace (stress • minkowskiMatrix d) / d = 0
    exact sub_self _
  div_scalar_metric := by
    intro f
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have htrace (x : Vec d) : minkowskiTrace (scalarMetricField d f x) / d = f x := by
      have hmul : minkowskiTrace (f x • minkowskiMatrix d) =
          f x * minkowskiTrace (minkowskiMatrix d) := by
        simp [minkowskiTrace, Matrix.trace_smul]
      change minkowskiTrace (f x • minkowskiMatrix d) / d = f x
      rw [hmul, minkowskiTrace_minkowskiMatrix, mul_div_cancel_right₀ _ hd0]
    funext x b
    change minkowskiTrace (scalarMetricField d f x) / d -
      minkowskiTrace (scalarMetricField d f 0) / d = f x - f 0
    rw [htrace, htrace]
  connected_const := by
    intro f hf
    refine ⟨f 0, fun x => sub_eq_zero.mp ?_⟩
    exact congrFun (congrFun hf x) ⟨0, by omega⟩

/-- The zero-stress Minkowski region has the vacuum stress-energy field. -/
theorem flat_vacuum_stress (hd : 3 ≤ d) : (flatRegion hd 0).T = 0 := by
  funext x
  change (0 : ℝ) • minkowskiMatrix d = 0
  exact zero_smul ℝ _

/-- Equilibrium pencils for the flat region, at unit `ħ`, entropy density and boost
acceleration, with arbitrary positive pencil weight. Null heat flux vanishes even
for metric-proportional stress-energy. -/
def flatPencils (hd : 3 ≤ d) (stress c : ℝ) (hc : 0 < c) : Pencils (flatRegion hd stress) where
  η := 1
  η_pos := one_pos
  ħ := 1
  ħ_pos := one_pos
  c := c
  c_pos := hc
  κ _ := 1
  κ_pos _ := one_pos
  TU _ := 1 / (2 * Real.pi)
  deltaQ _ _ := 0
  T_symm _ := (minkowskiMatrix_isSymm d).smul stress
  generators := flatEquilibrium
  heat_flux := by
    intro x u hu
    have hnull : u ⬝ᵥ (minkowskiMatrix d *ᵥ u) = 0 := hu.1
    simp [flatRegion, scalarMetricField, Matrix.smul_mulVec, dotProduct_smul, hnull]
  unruh_temp _ := by rw [mul_one]

/-- Each flat pencil satisfies Clausius balance: its null heat flux and area variation vanish. -/
theorem flat_clausius (hd : 3 ≤ d) (stress c : ℝ) (hc : 0 < c) :
    Clausius (flatPencils hd stress c hc) where
  balance x u hu := by
    change 0 = (1 / (2 * Real.pi)) * 1 *
      areaCoefficient (flatMetric d) x c (flatEquilibrium x) u
    rw [raychaudhuri_area (flat_normal x) c (flatEquilibrium x) u hu]
    change 0 = (1 / (2 * Real.pi)) * 1 * (c * (u ⬝ᵥ ((flatFrames d).R x *ᵥ u)))
    simp

/-- Flat Minkowski space realizes the coordinate equation with `Λ = (2π) * stress`.
Vacuum has `stress = 0` and `Λ = 0`. A nonzero `Λ` is balanced by constant
metric-proportional stress-energy. -/
theorem flat_einstein (hd : 3 ≤ d) (stress : ℝ) (x : Vec d) :
    (flatRegion hd stress).R x -
        ((1/2 : ℝ) * minkowskiTrace ((flatRegion hd stress).R x)) • minkowskiMatrix d +
        (couplingConstant 1 1 * stress) • minkowskiMatrix d =
      couplingConstant 1 1 • (flatRegion hd stress).T x := by
  change (flatFrames d).R x -
    ((1/2 : ℝ) * minkowskiTrace ((flatFrames d).R x)) • minkowskiMatrix d +
    (couplingConstant 1 1 * stress) • minkowskiMatrix d =
      couplingConstant 1 1 • (stress • minkowskiMatrix d)
  simp [minkowskiTrace, smul_smul]

end
end Unification.Geometry

namespace Unification.Jacobson

/-- Smart constructor for `Jacobson.SpacetimeDiffGeom` from a normal frame field
`Geometry.Frames M d` and chart-to-global compatibility of `div` and `extDeriv`.
Discharges both `contracted_bianchi` (via `Geometry.contracted_bianchi_normal`) and
`div_scalar_metric` (via `Geometry.div_scalar_metric`). -/
noncomputable def SpacetimeDiffGeom.ofNormalAt {M : Type*} {d : ℕ}
    (frames : Geometry.Frames M d)
    (T : M → Matrix (Fin d) (Fin d) ℝ)
    (div : (M → Matrix (Fin d) (Fin d) ℝ) →ₗ[ℝ] (M → Fin d → ℝ))
    (extDeriv : (M → ℝ) →ₗ[ℝ] (M → Fin d → ℝ))
    (div_in_frame : ∀ x b, div frames.R x b =
      Geometry.ev (frames.origin x)
        (Geometry.divTensor (frames.metric x) (Geometry.ricci (frames.metric x)) b))
    (dtrace_in_frame : ∀ x b, extDeriv (fun y => minkowskiTrace (frames.R y)) x b =
      Geometry.ev (frames.origin x)
        (Geometry.D b (Geometry.scalarCurvature (frames.metric x))))
    (scalar_in_frame : ∀ (f : M → ℝ) (x : M), ∃ fChart : Geometry.Scalar d,
      (∀ b, div (scalarMetricField d f) x b =
        Geometry.ev (frames.origin x)
          (Geometry.divTensor (frames.metric x) (fChart • (frames.metric x).g) b)) ∧
      (∀ b, extDeriv f x b = Geometry.ev (frames.origin x) (Geometry.D b fChart)))
    (div_T_eq_zero : div T = 0)
    (connected_const : ∀ f : M → ℝ, extDeriv f = 0 → ∃ c : ℝ, ∀ x : M, f x = c) :
    SpacetimeDiffGeom M d :=
  (Geometry.Region.ofNormalAt frames T div extDeriv div_in_frame dtrace_in_frame
    scalar_in_frame div_T_eq_zero connected_const).toDiffGeom

/-- Einstein-equation corollary from pointwise proportionality `α • T(x) = R(x) + f(x) • G`
with `contracted_bianchi` and `div_scalar_metric` discharged via `SpacetimeDiffGeom.ofNormalAt`. -/
theorem einstein_of_proportional_and_normal {M : Type*} {d : ℕ}
    (frames : Geometry.Frames M d)
    (T : M → Matrix (Fin d) (Fin d) ℝ)
    (div : (M → Matrix (Fin d) (Fin d) ℝ) →ₗ[ℝ] (M → Fin d → ℝ))
    (extDeriv : (M → ℝ) →ₗ[ℝ] (M → Fin d → ℝ))
    (div_in_frame : ∀ x b, div frames.R x b =
      Geometry.ev (frames.origin x)
        (Geometry.divTensor (frames.metric x) (Geometry.ricci (frames.metric x)) b))
    (dtrace_in_frame : ∀ x b, extDeriv (fun y => minkowskiTrace (frames.R y)) x b =
      Geometry.ev (frames.origin x)
        (Geometry.D b (Geometry.scalarCurvature (frames.metric x))))
    (scalar_in_frame : ∀ (f : M → ℝ) (x : M), ∃ fChart : Geometry.Scalar d,
      (∀ b, div (scalarMetricField d f) x b =
        Geometry.ev (frames.origin x)
          (Geometry.divTensor (frames.metric x) (fChart • (frames.metric x).g) b)) ∧
      (∀ b, extDeriv f x b = Geometry.ev (frames.origin x) (Geometry.D b fChart)))
    (div_T_eq_zero : div T = 0)
    (connected_const : ∀ f : M → ℝ, extDeriv f = 0 → ∃ c : ℝ, ∀ x : M, f x = c)
    (α : ℝ) (f : M → ℝ)
    (hEq : ∀ x : M, α • T x = frames.R x + f x • minkowskiMatrix d) :
    ∃ Λ : ℝ, ∀ x : M,
      frames.R x - ((1 / 2 : ℝ) * minkowskiTrace (frames.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = α • T x :=
  einstein_of_proportional_and_bianchi
    (SpacetimeDiffGeom.ofNormalAt frames T div extDeriv div_in_frame dtrace_in_frame
      scalar_in_frame div_T_eq_zero connected_const)
    α f hEq

end Unification.Jacobson

#print axioms Unification.Geometry.D_const
#print axioms Unification.Geometry.D_mul
#print axioms Unification.Geometry.D_comm
#print axioms Unification.Geometry.gamma_symm
#print axioms Unification.Geometry.riemann_skew
#print axioms Unification.Geometry.first_bianchi
#print axioms Unification.Geometry.DM_mul
#print axioms Unification.Geometry.inverse_derivative
#print axioms Unification.Geometry.traceGamma_eq
#print axioms Unification.Geometry.traceGamma_closed
#print axioms Unification.Geometry.curvature_trace_zero
#print axioms Unification.Geometry.ricci_symmetric
#print axioms Unification.Geometry.NormalAt.inverse_at
#print axioms Unification.Geometry.inverse_partial_zero
#print axioms Unification.Geometry.firstKind_zero
#print axioms Unification.Geometry.gamma_zero
#print axioms Unification.Geometry.gamma_second_partial
#print axioms Unification.Geometry.ricci_partial_normal
#print axioms Unification.Geometry.jet_cancellation
#print axioms Unification.Geometry.div_normal
#print axioms Unification.Geometry.scalar_partial_normal
#print axioms Unification.Geometry.contracted_bianchi_normal
#print axioms Unification.Geometry.einstein_divergence_zero
#print axioms Unification.Geometry.firstKind_add_swap
#print axioms Unification.Geometry.g_mul_gamma
#print axioms Unification.Geometry.div_scalar_metric
#print axioms Unification.Geometry.covariantRiemann_eq_firstKind
#print axioms Unification.Geometry.covariantRiemann_skew_last
#print axioms Unification.Geometry.covariantRiemann_first_bianchi
#print axioms Unification.Geometry.covariantRiemann_skew_first
#print axioms Unification.Geometry.covariantRiemann_pair_symm
#print axioms Unification.Geometry.riemann_partial_normal
#print axioms Unification.Geometry.covariantRiemann_partial_normal
#print axioms Unification.Geometry.second_bianchi_normal
#print axioms Unification.Geometry.covariant_second_bianchi_normal
#print axioms Unification.Geometry.riemann_partial_skew_first_normal
#print axioms Unification.Geometry.once_contracted_bianchi_of_second_bianchi
#print axioms Unification.Geometry.contracted_bianchi_of_second_bianchi
#print axioms Unification.Geometry.einstein_divergence_zero_of_second_bianchi
#print axioms Unification.Geometry.inv_mul_g
#print axioms Unification.Geometry.D_inv_eq
#print axioms Unification.Geometry.second_bianchi
#print axioms Unification.Geometry.once_contracted_bianchi
#print axioms Unification.Geometry.D_scalarCurvature
#print axioms Unification.Geometry.sum_inv_riemann
#print axioms Unification.Geometry.contracted_bianchi_chart
#print axioms Unification.Geometry.einstein_divergence_zero_chart
#print axioms Unification.Geometry.einsteinTensor_atPoint_eq
#print axioms Unification.Geometry.deformation_normal
#print axioms Unification.Geometry.deformation_commutator
#print axioms Unification.Geometry.expansion_transport
#print axioms Unification.Geometry.partial_zero_of_germ
#print axioms Unification.Geometry.deformation_perpendicular
#print axioms Unification.Geometry.optical_cube_zero
#print axioms Unification.Geometry.expansion_zero
#print axioms Unification.Geometry.raychaudhuri_focusing
#print axioms Unification.Geometry.along_eq_fderiv
#print axioms Unification.Geometry.affine_expansion_derivative
#print axioms Unification.Geometry.area_second_derivative
#print axioms Unification.Geometry.ricci_at_symmetric
#print axioms Unification.Geometry.scalar_eq_frame_trace
#print axioms Unification.Geometry.region_contracted_bianchi
#print axioms Unification.Geometry.raychaudhuri_area
#print axioms Unification.Geometry.integrated_linearized_area
#print axioms Unification.Geometry.Pencils.ofUnruh_temperature
#print axioms Unification.Geometry.einstein_of_coordinate_pencils
#print axioms Unification.Geometry.einstein_of_coordinate_pencils_ofUnruh
#print axioms Unification.Geometry.einstein_of_normal_pencils_ofUnruh
#print axioms Unification.Jacobson.einstein_of_proportional_and_normal

#print axioms Unification.Geometry.flat_normal
#print axioms Unification.Geometry.flat_gamma
#print axioms Unification.Geometry.flat_ricci
#print axioms Unification.Geometry.flat_frames_R
#print axioms Unification.Geometry.flat_vacuum_stress
#print axioms Unification.Geometry.flat_clausius
#print axioms Unification.Geometry.flat_einstein
