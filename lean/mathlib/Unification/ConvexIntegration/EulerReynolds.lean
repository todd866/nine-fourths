/-
CI6 `EulerReynolds.lean`: the Euler–Reynolds system in weak form on `T^d × [0, T]`,
and the passage to the limit that turns a convergent sequence of Euler–Reynolds
solutions into a weak Euler solution.

Bridges (blueprint `turbulence-ninefourths/docs/CONVEX_INTEGRATION_BLUEPRINT.md`):
De Lellis–Székelyhidi (2013), "Dissipative continuous Euler flows", Invent. Math. 193,
377–407 (the weak Euler–Reynolds relation and its limit); Isett arXiv:1608.08301;
Buckmaster–De Lellis–Székelyhidi–Vicol arXiv:1701.08678; Bruè–De Lellis arXiv:2207.06301.

What is proved here, in words.

* A test function is a vector field `φ` on `T^d × ℝ` that is differentiable in time and
  along every coordinate circle of the torus, with bounded measurable partials, and that vanishes
  outside the open time interval `(0, T)`.  No chart is used: the spatial derivative
  `dx (x, t) i j` is the derivative of `s ↦ φ (x + s e_i, t) j` at `s = 0`, i.e. the
  `i`-th partial derivative of `φ (·, t) j` at the point `x` itself.
* A scalar test function `ψ` is a real function differentiable along every coordinate
  circle, with bounded measurable derivative `dψ` (same convention: derivative at
  `s = 0`); no support condition.
* `WeakEulerReynolds v p R`: `v, p, R` are integrable on the closed cylinder, for
  every test function `φ`,
  `∫ (v · ∂_t φ + (v ⊗ v) : ∇φ + p div φ − R : ∇φ) = 0`, the weak form of
  `∂_t v + div(v ⊗ v) + ∇p = div R`. The velocity is weakly
  divergence-free: `∫ ∑_i v_i ∂_i ψ = 0` over the cylinder for every scalar test
  function `ψ`.
* `eulerReynolds_limit`: if `(v q, p q, R q)` are weak Euler–Reynolds solutions,
  `v q → v` uniformly on the cylinder, `p q → p` in `L¹` on the cylinder, both limits
  are globally measurable, and `R q → 0` uniformly on the whole domain, then
  `(v, p, 0)` is a weak Euler–Reynolds solution, i.e. a weak Euler solution.  The
  incompressibility passes to the limit as well (it is linear in `v`).
* The definition is not vacuous: zero data solve the system; the class of test
  functions contains a function whose time derivative is nonzero
  (`exists_testFun_time`) and one whose spatial derivative is nonzero at some point
  (`exists_testFun_space`).

No symmetry or tracelessness of `R` is used in the passage to the limit; it is not assumed.
-/
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

namespace Unification.ConvexIntegration.EulerReynolds

open MeasureTheory Set Topology Filter
open scoped ENNReal

noncomputable section

variable {d : ℕ} {T : ℝ}

/-! ### Sizes -/

/-- `ℓ¹` size of a vector of `ℝ^d`. -/
def n1 {d : ℕ} (w : Fin d → ℝ) : ℝ := ∑ i, |w i|

/-- `ℓ¹` size of a `d × d` matrix. -/
def m1 {d : ℕ} (S : Fin d → Fin d → ℝ) : ℝ := ∑ i, ∑ j, |S i j|

lemma n1_nonneg (w : Fin d → ℝ) : 0 ≤ n1 w := Finset.sum_nonneg fun i _ => abs_nonneg _

lemma n1_component_le (w : Fin d → ℝ) (i : Fin d) : |w i| ≤ n1 w :=
  Finset.single_le_sum (f := fun j => |w j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)

lemma m1_component_le (S : Fin d → Fin d → ℝ) (i j : Fin d) : |S i j| ≤ m1 S :=
  (Finset.single_le_sum (f := fun j => |S i j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, |S i j|)
      (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i))

lemma n1_le_of_le {w : Fin d → ℝ} {c : ℝ} (h : ∀ i, |w i| ≤ c) : n1 w ≤ (d : ℝ) * c := by
  calc n1 w ≤ ∑ _i : Fin d, c := Finset.sum_le_sum fun i _ => h i
    _ = (d : ℝ) * c := by simp [Finset.sum_const]

lemma m1_le_of_le {S : Fin d → Fin d → ℝ} {c : ℝ} (h : ∀ i j, |S i j| ≤ c) :
    m1 S ≤ (d : ℝ) ^ 2 * c := by
  calc m1 S ≤ ∑ _i : Fin d, ∑ _j : Fin d, c := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = (d : ℝ) ^ 2 * c := by simp [Finset.sum_const, sq]; ring

lemma n1_sub_comm (a b : Fin d → ℝ) : n1 (a - b) = n1 (b - a) := by
  simp only [n1, Pi.sub_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [show a i - b i = -(b i - a i) by ring, abs_neg]

/-- Triangle inequality in the form used for the limit. -/
lemma n1_triangle (a b : Fin d → ℝ) : n1 a ≤ n1 b + n1 (a - b) := by
  simp only [n1, Pi.sub_apply]
  calc ∑ i, |a i| = ∑ i, |b i + (a i - b i)| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1; ring
    _ ≤ ∑ i, (|b i| + |a i - b i|) := Finset.sum_le_sum fun i _ => abs_add_le _ _
    _ = (∑ i, |b i|) + ∑ i, |a i - b i| := by rw [Finset.sum_add_distrib]

/-- `|div φ| ≤ d K` for a vector of components bounded by `K`. -/
lemma div_le {g : Fin d → ℝ} {K : ℝ} (hK : ∀ i, |g i| ≤ K) : |∑ i, g i| ≤ (d : ℝ) * K := by
  calc |∑ i, g i| ≤ ∑ i, |g i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, K := Finset.sum_le_sum fun i _ => hK i
    _ = (d : ℝ) * K := by simp [Finset.sum_const]

lemma pair_le {a g : Fin d → ℝ} {K : ℝ} (hK : ∀ i, |g i| ≤ K) :
    |∑ i, a i * g i| ≤ K * n1 a := by
  calc |∑ i, a i * g i| ≤ ∑ i, |a i| * K := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hK i) (abs_nonneg (a i))
    _ = K * n1 a := by
        rw [n1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_comm (|a i|) K

/-- Pointwise bound for the quadratic difference, written as
`(a_i − b_i) a_j + b_i (a_j − b_j)`. -/
lemma quad_le {a b : Fin d → ℝ} {g : Fin d → Fin d → ℝ} {K ε : ℝ} (hε0 : 0 ≤ ε)
    (hK : ∀ i j, |g i j| ≤ K) (hε : n1 (a - b) ≤ ε) :
    |∑ i, ∑ j, ((a i - b i) * a j + b i * (a j - b j)) * g i j| ≤
      (d : ℝ) ^ 2 * (K * ε) * (n1 a + n1 b) := by
  have hi (i : Fin d) : |a i - b i| ≤ ε := (n1_component_le (a - b) i).trans hε
  calc |∑ i, ∑ j, ((a i - b i) * a j + b i * (a j - b j)) * g i j|
      ≤ ∑ i, ∑ j, K * (ε * (n1 a + n1 b)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        calc |(a i - b i) * a j + b i * (a j - b j)| * |g i j|
            ≤ (ε * (n1 a + n1 b)) * |g i j| := by
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              calc |(a i - b i) * a j + b i * (a j - b j)|
                  ≤ |(a i - b i) * a j| + |b i * (a j - b j)| := abs_add_le _ _
                _ ≤ ε * n1 a + n1 b * ε := by
                  refine add_le_add ?_ ?_
                  · rw [abs_mul]
                    exact mul_le_mul (hi i) (n1_component_le a j) (abs_nonneg (a j)) hε0
                  · rw [abs_mul]
                    exact mul_le_mul (n1_component_le b i) (hi j) (abs_nonneg (a j - b j))
                      (n1_nonneg b)
                _ = ε * (n1 a + n1 b) := by ring
          _ ≤ (ε * (n1 a + n1 b)) * K :=
            mul_le_mul_of_nonneg_left (hK i j) (mul_nonneg hε0 (add_nonneg (n1_nonneg a) (n1_nonneg b)))
          _ = K * (ε * (n1 a + n1 b)) := by ring
    _ = (d : ℝ) ^ 2 * (K * ε) * (n1 a + n1 b) := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      ring

/-- Pointwise bound for `R : ∇φ` when `|R| ≤ ε` and `|∇φ| ≤ K`. -/
lemma mat_le {R g : Fin d → Fin d → ℝ} {K ε : ℝ} (hε0 : 0 ≤ ε) (hK : ∀ i j, |g i j| ≤ K)
    (hε : ∀ i j, |R i j| ≤ ε) : |∑ i, ∑ j, R i j * g i j| ≤ (d : ℝ) ^ 2 * (K * ε) := by
  calc |∑ i, ∑ j, R i j * g i j| ≤ ∑ i, ∑ j, K * ε := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        calc |R i j| * |g i j| ≤ ε * |g i j| :=
              mul_le_mul_of_nonneg_right (hε i j) (abs_nonneg _)
          _ ≤ ε * K := mul_le_mul_of_nonneg_left (hK i j) hε0
          _ = K * ε := mul_comm ε K
    _ = (d : ℝ) ^ 2 * (K * ε) := by simp [Finset.sum_const, sq]; ring

/-! ### The cylinder and the test functions -/

/-- The spatial torus `T^d = (ℝ / ℤ)^d`. -/
abbrev Space (d : ℕ) := Fin d → AddCircle (1 : ℝ)

/-- The space-time cylinder `T^d × [0, T]`, inside `T^d × ℝ` with Lebesgue measure. -/
def Cylinder (d : ℕ) (T : ℝ) : Set (Space d × ℝ) := (univ : Set (Space d)) ×ˢ Icc 0 T

lemma isCompact_cylinder : IsCompact (Cylinder d T) := by
  have h : (univ.pi fun _ : Fin d => (univ : Set (AddCircle (1 : ℝ)))) = (univ : Set (Space d)) := by
    ext x; simp
  rw [Cylinder, ← h]
  exact IsCompact.prod (isCompact_univ_pi fun _ => isCompact_univ) isCompact_Icc

/-- Lebesgue measure of the cylinder is finite. -/
lemma measure_cylinder_ne_top : volume (Cylinder d T) ≠ ⊤ :=
  isCompact_cylinder.measure_ne_top

/-- A vector test function on `T^d × ℝ`, differentiable in time and along every spatial
coordinate, with bounded measurable partials and vanishing outside `(0, T)` in time.
`dx (x, t) i j` is the derivative of `s ↦ f (x + s e_i, t) j` at `s = 0`: the `i`-th
partial derivative of the `j`-th component at the point `(x, t)` (this is what
`dx_deriv` states). Stress contracts against this direction-first gradient, so
`R : ∇φ = ∑ i, ∑ j, Rᵢⱼ ∂ᵢφⱼ` corresponds to `(div R)ⱼ = ∑ i, ∂ᵢ Rᵢⱼ`. -/
structure TestFun (d : ℕ) (T : ℝ) where
  f : Space d × ℝ → Fin d → ℝ
  dt : Space d × ℝ → Fin d → ℝ
  dx : Space d × ℝ → Fin d → Fin d → ℝ
  dt_deriv : ∀ (x : Space d) (t : ℝ),
      DifferentiableAt ℝ (fun s => f (x, s)) t ∧ deriv (fun s => f (x, s)) t = dt (x, t)
  dx_deriv : ∀ (i : Fin d) (x : Space d) (t : ℝ),
      DifferentiableAt ℝ (fun s => f (x + Pi.single i (QuotientAddGroup.mk s), t)) 0 ∧
        deriv (fun s => f (x + Pi.single i (QuotientAddGroup.mk s), t)) 0 = dx (x, t) i
  dt_measurable : Measurable dt
  dx_measurable : ∀ i, Measurable fun z => dx z i
  K : ℝ
  K_nonneg : 0 ≤ K
  dt_bound : ∀ z i, |dt z i| ≤ K
  dx_bound : ∀ z i j, |dx z i j| ≤ K
  time_support : ∀ (x : Space d) (t : ℝ), t ∉ Ioo 0 T → f (x, t) = 0

/-- A scalar test function on `T^d × ℝ`: differentiable along every coordinate
circle of the torus, with bounded measurable derivative.  `df (x, t) i` is the
derivative of `s ↦ f (x + s e_i, t)` at `s = 0`.  No support condition is imposed. -/
structure ScalarTestFun (d : ℕ) where
  f : Space d × ℝ → ℝ
  df : Space d × ℝ → Fin d → ℝ
  df_deriv : ∀ (i : Fin d) (x : Space d) (t : ℝ),
      DifferentiableAt ℝ (fun s => f (x + Pi.single i (QuotientAddGroup.mk s), t)) 0 ∧
        deriv (fun s => f (x + Pi.single i (QuotientAddGroup.mk s), t)) 0 = df (x, t) i
  df_measurable : ∀ i, Measurable fun z => df z i
  K : ℝ
  K_nonneg : 0 ≤ K
  df_bound : ∀ z i, |df z i| ≤ K

/-- The weak divergence integrand `v · ∇ψ = ∑_i v_i ∂_i ψ`. -/
def divIntegrand (v : Space d × ℝ → Fin d → ℝ) (ψ : ScalarTestFun d)
    (z : Space d × ℝ) : ℝ := ∑ i, v z i * ψ.df z i

/-- The weak Euler–Reynolds integrand:
`v · ∂_t φ + (v ⊗ v) : ∇φ + p div φ − R : ∇φ`. -/
def erIntegrand (v : Space d × ℝ → Fin d → ℝ) (p : Space d × ℝ → ℝ)
    (R : Space d × ℝ → Fin d → Fin d → ℝ) (φ : TestFun d T) (z : Space d × ℝ) : ℝ :=
  (∑ i, v z i * φ.dt z i) + (∑ i, ∑ j, v z i * v z j * φ.dx z i j)
    + p z * (∑ i, φ.dx z i i) - ∑ i, ∑ j, R z i j * φ.dx z i j

/-- Weak Euler–Reynolds solution on the cylinder `T^d × [0, T]`: the weak
Euler–Reynolds relation for every vector test function, and weak incompressibility
`∫ ∑_i v_i ∂_i ψ = 0` over the cylinder for every scalar test function. -/
structure WeakEulerReynolds (d : ℕ) (T : ℝ) (v : Space d × ℝ → Fin d → ℝ)
    (p : Space d × ℝ → ℝ) (R : Space d × ℝ → Fin d → Fin d → ℝ) : Prop where
  v_integrable : IntegrableOn v (Cylinder d T) volume
  p_integrable : IntegrableOn p (Cylinder d T) volume
  R_integrable : IntegrableOn R (Cylinder d T) volume
  integral : ∀ φ : TestFun d T,
      IntegrableOn (erIntegrand v p R φ) (Cylinder d T) volume ∧
        ∫ z in Cylinder d T, erIntegrand v p R φ z ∂volume = 0
  div_free : ∀ ψ : ScalarTestFun d,
      IntegrableOn (divIntegrand v ψ) (Cylinder d T) volume ∧
        ∫ z in Cylinder d T, divIntegrand v ψ z ∂volume = 0

/-- Weak Euler solution: a weak Euler–Reynolds solution with zero Reynolds stress. -/
def WeakEulerSolution (d : ℕ) (T : ℝ) (v : Space d × ℝ → Fin d → ℝ) (p : Space d × ℝ → ℝ) :
    Prop := WeakEulerReynolds d T v p 0

/-- The four terms of `erIntegrand v p R − erIntegrand vlim plim 0`: the linear term. -/
def linDiff (v vlim : Space d × ℝ → Fin d → ℝ) (φ : TestFun d T) (z : Space d × ℝ) : ℝ :=
  ∑ i, (v z i - vlim z i) * φ.dt z i

/-- The quadratic term `(v⊗v − vlim⊗vlim) : ∇φ`. -/
def quadDiff (v vlim : Space d × ℝ → Fin d → ℝ) (φ : TestFun d T) (z : Space d × ℝ) : ℝ :=
  ∑ i, ∑ j, ((v z i - vlim z i) * v z j + vlim z i * (v z j - vlim z j)) * φ.dx z i j

/-- The pressure term `(p − plim) div φ`. -/
def pressDiff (p plim : Space d × ℝ → ℝ) (φ : TestFun d T) (z : Space d × ℝ) : ℝ :=
  (p z - plim z) * ∑ i, φ.dx z i i

/-- The Reynolds term `R : ∇φ`. -/
def stressDiff (R : Space d × ℝ → Fin d → Fin d → ℝ) (φ : TestFun d T) (z : Space d × ℝ) : ℝ :=
  ∑ i, ∑ j, R z i j * φ.dx z i j

lemma erIntegrand_eq (v : Space d × ℝ → Fin d → ℝ) (p : Space d × ℝ → ℝ)
    (R : Space d × ℝ → Fin d → Fin d → ℝ) (vlim : Space d × ℝ → Fin d → ℝ)
    (plim : Space d × ℝ → ℝ) (φ : TestFun d T) (z : Space d × ℝ) :
    erIntegrand v p R φ z = erIntegrand vlim plim 0 φ z
      + (linDiff v vlim φ z + (quadDiff v vlim φ z + (pressDiff p plim φ z - stressDiff R φ z))) := by
  have h1 : (∑ i, v z i * φ.dt z i) - ∑ i, vlim z i * φ.dt z i = linDiff v vlim φ z := by
    rw [← Finset.sum_sub_distrib]
    simp only [linDiff, sub_mul]
  have h2 : (∑ i, ∑ j, v z i * v z j * φ.dx z i j)
      - ∑ i, ∑ j, vlim z i * vlim z j * φ.dx z i j = quadDiff v vlim φ z := by
    rw [← Finset.sum_sub_distrib]
    simp only [quadDiff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [erIntegrand, stressDiff, pressDiff, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    ← h1, ← h2]
  ring

/-! ### Estimates on a finite measure space -/

section General

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- The restriction of Lebesgue measure to the cylinder is finite. -/
instance cylinderFinite (d : ℕ) (T : ℝ) : IsFiniteMeasure (volume.restrict (Cylinder d T)) :=
  isFiniteMeasure_restrict.2 measure_cylinder_ne_top

omit [IsFiniteMeasure μ] in
/-- A property that holds on a measurable set holds almost everywhere for the restriction to it. -/
lemma aeC {s : Set X} (hs : MeasurableSet s) {P : X → Prop} (h : ∀ x ∈ s, P x) :
    Filter.Eventually P (MeasureTheory.ae (μ.restrict s)) :=
  (MeasureTheory.ae_restrict_iff'₀ hs.nullMeasurableSet).2 (Filter.Eventually.of_forall h)

omit [IsFiniteMeasure μ] in
lemma aestrongly_of_measurable {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [SecondCountableTopology E]
    [BorelSpace E]
    {w : X → E} (hw : Measurable w) : AEStronglyMeasurable w μ := hw.aestronglyMeasurable

omit [IsFiniteMeasure μ] in
lemma aestrongly_component {E : Type*} [TopologicalSpace E] {v : X → Fin d → E}
    (hv : AEStronglyMeasurable v μ) (i : Fin d) :
    AEStronglyMeasurable (fun x => v x i) μ :=
  Continuous.comp_aestronglyMeasurable (continuous_apply i) hv

omit [IsFiniteMeasure μ] in
lemma aestrongly_n1 {v : X → Fin d → ℝ} (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun x => n1 (v x)) μ :=
  Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ => (aestrongly_component hv i).norm

lemma component_le_norm (w : Fin d → ℝ) (i : Fin d) : |w i| ≤ ‖w‖ := by
  simpa using norm_le_pi_norm w i

lemma norm_le_n1 (w : Fin d → ℝ) : ‖w‖ ≤ n1 w := by
  simpa using pi_norm_le_iff_of_nonneg (n1_nonneg w) |>.2 fun i => n1_component_le w i

omit [IsFiniteMeasure μ] in
/-- A component of an integrable vector field is integrable. -/
lemma integrable_component {v : X → Fin d → ℝ} (hv : Integrable v μ) (i : Fin d) :
    Integrable (fun x => v x i) μ :=
  hv.mono (aestrongly_component hv.aestronglyMeasurable i)
    (ae_of_all _ fun x => by simpa using component_le_norm (v x) i)

omit [IsFiniteMeasure μ] in
/-- `v ∈ L¹` implies `‖v‖₁ ∈ L¹`. -/
lemma integrable_n1 {v : X → Fin d → ℝ} (hv : Integrable v μ) :
    Integrable (fun x => n1 (v x)) μ :=
  integrable_finsetSum Finset.univ (fun i _ => (integrable_component hv i).abs)

omit [IsFiniteMeasure μ] in
/-- A function dominated by an integrable one is integrable. -/
lemma integrable_le {f g : X → ℝ} (hg : Integrable g μ) (hf : AEStronglyMeasurable f μ)
    (h : ∀ᵐ x ∂μ, |f x| ≤ g x) : Integrable f μ :=
  hg.mono' hf (h.mono fun x hx => by simpa using hx)

omit [IsFiniteMeasure μ] in
lemma integral_le_integral {f g : X → ℝ} (hg : Integrable g μ) (hf : Integrable f μ)
    (h : ∀ᵐ x ∂μ, f x ≤ g x) : ∫ x, f x ∂μ ≤ ∫ x, g x ∂μ := by
  refine sub_nonneg.1 ?_
  rw [← integral_sub hg hf, integral_congr_ae
    (h.mono fun x hx => (abs_of_nonneg (sub_nonneg.2 hx)).symm)]
  exact integral_nonneg fun x => abs_nonneg (g x - f x)

/-- A bounded measurable real function is integrable and its integral is bounded. -/
lemma integrable_abs_le {f : X → ℝ} {c : ℝ} (hf : AEStronglyMeasurable f μ)
    (hc : ∀ᵐ x ∂μ, |f x| ≤ c) : Integrable f μ ∧ |∫ x, f x ∂μ| ≤ c * μ.real univ := by
  refine ⟨Integrable.of_mem_Icc (-c) c hf.aemeasurable (hc.mono fun x hx => abs_le.1 hx), ?_⟩
  simpa using norm_integral_le_of_norm_le_const (f := f) (hc.mono fun x hx => by simpa using hx)

/-- The linear term `∑ a_i g_i` with `|g| ≤ K` and `n1 a ≤ ε`. -/
lemma integral_pair {a : X → Fin d → ℝ} {g : X → Fin d → ℝ} {K ε : ℝ} (hK0 : 0 ≤ K)
    (ha : AEStronglyMeasurable a μ) (hg : Measurable g) (hK : ∀ x i, |g x i| ≤ K)
    (hε : ∀ᵐ x ∂μ, n1 (a x) ≤ ε) :
    Integrable (fun x => ∑ i, a x i * g x i) μ ∧
      |∫ x, ∑ i, a x i * g x i ∂μ| ≤ K * ε * μ.real univ := by
  have hcomp (i : Fin d) : Integrable (fun x => a x i) μ :=
    Integrable.of_mem_Icc (-ε) ε (aestrongly_component ha i).aemeasurable
      (hε.mono fun x hx => abs_le.1 ((n1_component_le (a x) i).trans hx))
  have haes : AEStronglyMeasurable (fun x => ∑ i, a x i * g x i) μ :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
      (aestrongly_component ha i).mul ((hg.eval (a := i)).aestronglyMeasurable)
  refine ⟨integrable_finsetSum Finset.univ fun i _ =>
    (hcomp i).mul_bdd ((hg.eval (a := i)).aestronglyMeasurable)
      (ae_of_all _ fun x => by simpa using hK x i), ?_⟩
  calc |∫ x, ∑ i, a x i * g x i ∂μ| ≤ (K * ε) * μ.real univ :=
      (integrable_abs_le haes (hε.mono fun x hx => (pair_le fun i => hK x i).trans
        (mul_le_mul_of_nonneg_left hx hK0))).2
    _ = K * ε * μ.real univ := by ring

omit [IsFiniteMeasure μ] in
/-- The linear pairing `∑ a_i g_i` for `a ∈ L¹` and `g` bounded measurable: integrable,
and bounded by `K ∫ n1 a`. -/
lemma integral_pair_integrable {a : X → Fin d → ℝ} {g : X → Fin d → ℝ} {K : ℝ}
    (ha : Integrable a μ) (hg : ∀ i, Measurable fun x => g x i) (hK0 : 0 ≤ K)
    (hK : ∀ x i, |g x i| ≤ K) :
    Integrable (fun x => ∑ i, a x i * g x i) μ ∧
      |∫ x, ∑ i, a x i * g x i ∂μ| ≤ K * ∫ x, n1 (a x) ∂μ := by
  refine ⟨integrable_finsetSum Finset.univ fun i _ =>
    (integrable_component ha i).mul_bdd (hg i).aestronglyMeasurable
      (ae_of_all _ fun x => by simpa using hK x i), ?_⟩
  have hb : ∀ x, ‖∑ i, a x i * g x i‖ ≤ K * n1 (a x) := by
    intro x
    rw [Real.norm_eq_abs]
    exact pair_le fun i => hK x i
  have h1 := norm_integral_le_of_norm_le ((integrable_n1 ha).const_mul K) (ae_of_all _ hb)
  rw [Real.norm_eq_abs] at h1
  exact h1.trans_eq (integral_const_mul ..)

omit [IsFiniteMeasure μ] in
/-- The quadratic difference is integrable. -/
lemma integrable_quad {a b : X → Fin d → ℝ} {g : X → Fin d → Fin d → ℝ} {K ε : ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ) (hg : ∀ i j, Measurable fun x => g x i j)
    (hK : ∀ x i j, |g x i j| ≤ K) (hε : ∀ᵐ x ∂μ, n1 (a x - b x) ≤ ε) :
    Integrable (fun x => ∑ i, ∑ j,
      ((a x i - b x i) * a x j + b x i * (a x j - b x j)) * g x i j) μ := by
  have hd (i : Fin d) : AEStronglyMeasurable (fun x => a x i - b x i) μ :=
    (aestrongly_component ha.aestronglyMeasurable i).sub (aestrongly_component hb.aestronglyMeasurable i)
  have hdb (i : Fin d) : ∀ᵐ x ∂μ, |a x i - b x i| ≤ ε := by
    filter_upwards [hε] with x hx
    simpa only [Pi.sub_apply] using (n1_component_le (a x - b x) i).trans hx
  have hfirst (i j : Fin d) : Integrable (fun x => (a x i - b x i) * a x j) μ :=
    (integrable_component ha j).bdd_mul (hd i) (hdb i)
  have hsecond (i j : Fin d) : Integrable (fun x => b x i * (a x j - b x j)) μ :=
    (integrable_component hb i).mul_bdd (hd j) (hdb j)
  exact integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ =>
    ((hfirst i j).add (hsecond i j)).mul_bdd ((hg i j).aestronglyMeasurable)
      (ae_of_all _ fun x => by simpa using hK x i j)

omit [IsFiniteMeasure μ] in
/-- Bound for the integral of the quadratic difference. -/
lemma integral_quad_le {a b : X → Fin d → ℝ} {g : X → Fin d → Fin d → ℝ} {K ε : ℝ}
    (hε0 : 0 ≤ ε) (ha : Integrable a μ) (hb : Integrable b μ) (hK : ∀ x i j, |g x i j| ≤ K)
    (hε : ∀ᵐ x ∂μ, n1 (a x - b x) ≤ ε) :
    |∫ x, ∑ i, ∑ j,
        ((a x i - b x i) * a x j + b x i * (a x j - b x j)) * g x i j ∂μ| ≤
      (d : ℝ) ^ 2 * (K * ε) * (∫ x, n1 (a x) ∂μ + ∫ x, n1 (b x) ∂μ) := by
  have hbound : Integrable (fun x => (d : ℝ) ^ 2 * (K * ε) * (n1 (a x) + n1 (b x))) μ :=
    ((integrable_n1 ha).add (integrable_n1 hb)).const_mul _
  have h1 : ‖∫ x, (∑ i, ∑ j,
      ((a x i - b x i) * a x j + b x i * (a x j - b x j)) * g x i j) ∂μ‖ ≤
      ∫ x, (d : ℝ) ^ 2 * (K * ε) * (n1 (a x) + n1 (b x)) ∂μ :=
    norm_integral_le_of_norm_le hbound
      (hε.mono fun x hx => by
        simpa only [Real.norm_eq_abs] using quad_le hε0 (fun i j => hK x i j) hx)
  rw [Real.norm_eq_abs] at h1
  refine h1.trans_eq ?_
  rw [integral_const_mul, integral_add (integrable_n1 ha) (integrable_n1 hb)]

/-- The Reynolds term `R : ∇φ`. -/
lemma integral_mat {R : X → Fin d → Fin d → ℝ} {g : X → Fin d → Fin d → ℝ} {K ε : ℝ}
    (hε0 : 0 ≤ ε) (hR : AEStronglyMeasurable R μ) (hg : ∀ i j, Measurable fun x => g x i j)
    (hK : ∀ x i j, |g x i j| ≤ K) (hε : ∀ᵐ x ∂μ, m1 (R x) ≤ ε) :
    Integrable (fun x => ∑ i, ∑ j, R x i j * g x i j) μ ∧
      |∫ x, ∑ i, ∑ j, R x i j * g x i j ∂μ| ≤ (d : ℝ) ^ 2 * (K * ε) * μ.real univ := by
  have hcomp (i j : Fin d) : Integrable (fun x => R x i j) μ :=
    Integrable.of_mem_Icc (-ε) ε
      (aestrongly_component (aestrongly_component hR i) j).aemeasurable
      (hε.mono fun x hx => abs_le.1 ((m1_component_le (R x) i j).trans hx))
  have haes : AEStronglyMeasurable (fun x => ∑ i, ∑ j, R x i j * g x i j) μ :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ =>
        (aestrongly_component (aestrongly_component hR i) j).mul ((hg i j).aestronglyMeasurable)
  refine ⟨integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ =>
    (hcomp i j).mul_bdd ((hg i j).aestronglyMeasurable)
      (ae_of_all _ fun x => by simpa using hK x i j), ?_⟩
  calc |∫ x, ∑ i, ∑ j, R x i j * g x i j ∂μ| ≤ ((d : ℝ) ^ 2 * (K * ε)) * μ.real univ :=
      (integrable_abs_le haes (hε.mono fun x hx => (mat_le hε0
        (fun i j => hK x i j) fun i j => (m1_component_le (R x) i j).trans hx))).2
    _ = (d : ℝ) ^ 2 * (K * ε) * μ.real univ := by ring

omit [IsFiniteMeasure μ] in
/-- A product of an integrable function and a bounded one. -/
lemma integral_mul {f g : X → ℝ} {K : ℝ} (hf : Integrable f μ) (hg : AEStronglyMeasurable g μ)
    (hK : ∀ x, |g x| ≤ K) : Integrable (fun x => f x * g x) μ ∧
      |∫ x, f x * g x ∂μ| ≤ K * ∫ x, |f x| ∂μ := by
  have hbound : ∀ᵐ x ∂μ, ‖(f x * g x)‖ ≤ K * |f x| := by
    filter_upwards [] with x
    rw [Real.norm_eq_abs]
    calc |f x * g x| = |f x| * |g x| := abs_mul _ _
      _ ≤ |f x| * K := mul_le_mul_of_nonneg_left (hK x) (abs_nonneg _)
      _ = K * |f x| := mul_comm _ _
  refine ⟨hf.mul_bdd hg (by
    filter_upwards [] with x
    simpa only [Real.norm_eq_abs] using hK x), ?_⟩
  have h1 : ‖∫ x, f x * g x ∂μ‖ ≤ ∫ x, K * |f x| ∂μ :=
    norm_integral_le_of_norm_le (hf.abs.const_mul K) hbound
  rw [Real.norm_eq_abs] at h1
  refine h1.trans_eq ?_
  exact integral_const_mul ..

end General

/-! ### Two convergence lemmas -/

/-- Rearranging a product: `x (y (z e)) m = x (y (z m)) e`. -/
lemma mul_swap_deep (x y z e m : ℝ) : x * (y * (z * e)) * m = x * (y * (z * m)) * e := by ring

/-- Rearranging a product: `x (k e) (a + m) = x (k (a + m)) e`. -/
lemma mul_shuffle2 (x k a e m : ℝ) : x * (k * e) * (a + m) = x * (k * (a + m)) * e := by ring

/-- If `|f q| ≤ Ψ ε` eventually for every small `ε`, and `Ψ ε ≤ C ε`, then `f q → 0`. -/
lemma tendsto_zero_of_eventually_le {f : ℕ → ℝ} {Ψ : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ᶠ q in atTop, |f q| ≤ Ψ ε)
    (hΨ : ∀ ε ∈ Ioo (0 : ℝ) 1, Ψ ε ≤ C * ε) : Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hC1 : 0 < C + 1 := by linarith
  obtain ⟨ε, hε0, hε1, hbound⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ C * ε < δ :=
    ⟨min (δ / (C + 1)) (1 / 2), lt_min (div_pos hδ hC1) (by norm_num),
      lt_of_le_of_lt (min_le_right _ _) (by norm_num), by
        refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_left _ _) hC) ?_
        rw [show C * (δ / (C + 1)) = C * δ / (C + 1) by ring, div_lt_iff₀ hC1]
        nlinarith⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h ε ⟨hε0, hε1⟩)
  refine ⟨N, fun q hq => ?_⟩
  rw [Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt ((hN q hq).trans (hΨ ε ⟨hε0, hε1⟩)) hbound

/-- If `|f q| ≤ g q` and `g q → 0`, then `f q → 0`. -/
lemma tendsto_zero_of_le {f g : ℕ → ℝ} (hg : Tendsto g atTop (𝓝 0)) (h : ∀ q, |f q| ≤ g q) :
    Tendsto f atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
    (fun q => abs_nonneg (f q)) h

/-! ### The passage to the limit -/

/-- **Passage to the limit.**  Let `(v q, p q, R q)` be weak Euler–Reynolds solutions on
`T^d × [0, T]`. If `v q → v` uniformly on the cylinder, `p q → p` in `L¹` on the
cylinder (with integrable absolute differences), `v` and `p` are globally measurable, and
`R q → 0` uniformly on the whole domain, then `(v, p, 0)` is a weak
Euler–Reynolds solution, i.e. `v, p` is a weak Euler solution.  This includes weak
incompressibility of `v`. -/
theorem eulerReynolds_limit
    (v : ℕ → Space d × ℝ → Fin d → ℝ) (p : ℕ → Space d × ℝ → ℝ)
    (R : ℕ → Space d × ℝ → Fin d → Fin d → ℝ) (vlim : Space d × ℝ → Fin d → ℝ)
    (plim : Space d × ℝ → ℝ)
    (hsol : ∀ q, WeakEulerReynolds d T (v q) (p q) (R q))
    (hv : ∀ ε > 0, ∀ᶠ q in atTop, ∀ z ∈ Cylinder d T, n1 (v q z - vlim z) ≤ ε)
    (hvlim : Measurable vlim) (hplim : Measurable plim)
    (hpint : ∀ q, IntegrableOn (fun z => |p q z - plim z|) (Cylinder d T) volume)
    (hp : Tendsto (fun q => ∫ z in Cylinder d T, |p q z - plim z| ∂volume) atTop (𝓝 0))
    (hR : ∀ ε > 0, ∀ᶠ q in atTop, ∀ z i j, |R q z i j| ≤ ε) :
    WeakEulerReynolds d T vlim plim 0 := by
  have hgood : ∀ᶠ q in atTop, ∀ z ∈ Cylinder d T, n1 (v q z - vlim z) ≤ 1 := hv 1 one_pos
  have hgoodR : ∀ᶠ q in atTop, ∀ z i j, |R q z i j| ≤ 1 := hR 1 one_pos
  obtain ⟨N, hN⟩ := eventually_atTop.1 hgood
  have hmeas : MeasurableSet (Cylinder d T) := isCompact_cylinder.measurableSet
  have aeCyl {P : Space d × ℝ → Prop} (h : ∀ x ∈ Cylinder d T, P x) :
      Filter.Eventually P (MeasureTheory.ae (volume.restrict (Cylinder d T))) :=
    (MeasureTheory.ae_restrict_iff'₀ hmeas.nullMeasurableSet).2 (Filter.Eventually.of_forall h)
  have hvlim' : AEStronglyMeasurable vlim (volume.restrict (Cylinder d T)) :=
    aestrongly_of_measurable hvlim
  have hplim' : AEStronglyMeasurable plim (volume.restrict (Cylinder d T)) :=
    aestrongly_of_measurable hplim
  -- the limit fields are integrable
  have hvlimn1 : Integrable (fun z => n1 (vlim z)) (volume.restrict (Cylinder d T)) :=
    integrable_le ((integrable_n1 (hsol N).v_integrable).add (integrable_const (1 : ℝ)))
      (aestrongly_n1 hvlim')
      (aeCyl fun z hz => by
        calc |n1 (vlim z)| = n1 (vlim z) := abs_of_nonneg (n1_nonneg _)
          _ ≤ n1 (v N z) + n1 (vlim z - v N z) := n1_triangle _ _
          _ = n1 (v N z) + n1 (v N z - vlim z) := by rw [n1_sub_comm]
          _ ≤ n1 (v N z) + 1 := add_le_add_right (hN N le_rfl z hz) _)
  have hvlimint : Integrable vlim (volume.restrict (Cylinder d T)) :=
    ⟨hvlim', hvlimn1.2.mono' (ae_of_all _ fun z => norm_le_n1 (vlim z))⟩
  have hplimint : Integrable plim (volume.restrict (Cylinder d T)) :=
    integrable_le ((hsol 0).p_integrable.abs.add (hpint 0)) hplim'
      (ae_of_all _ fun z => by
        calc |plim z| = |(plim z - p 0 z) + p 0 z| := by congr 1; ring
          _ ≤ |plim z - p 0 z| + |p 0 z| := abs_add_le _ _
          _ = |p 0 z - plim z| + |p 0 z| := by rw [abs_sub_comm]
          _ ≤ |p 0 z| + |p 0 z - plim z| := le_of_eq (add_comm _ _))
  -- incompressibility: linear in `v`, so it passes to the limit under uniform convergence
  have hdivlim : ∀ ψ : ScalarTestFun d,
      IntegrableOn (divIntegrand vlim ψ) (Cylinder d T) volume ∧
        ∫ z in Cylinder d T, divIntegrand vlim ψ z ∂volume = 0 := by
    intro ψ
    have hCint : Integrable (fun z => divIntegrand vlim ψ z) (volume.restrict (Cylinder d T)) :=
      (integral_pair_integrable hvlimint (fun i => ψ.df_measurable i) ψ.K_nonneg
        (fun z i => ψ.df_bound z i)).1
    -- `∫ vlim · ∇ψ = − ∫ (v q − vlim) · ∇ψ` for every `q`
    have hsplit (q : ℕ) : (∫ z in Cylinder d T, divIntegrand vlim ψ z ∂volume)
        + ∫ z in Cylinder d T, ∑ i, (v q z i - vlim z i) * ψ.df z i ∂volume = 0 := by
      have hBint : Integrable (fun z => ∑ i, (v q z i - vlim z i) * ψ.df z i)
          (volume.restrict (Cylinder d T)) :=
        integrable_finsetSum Finset.univ fun i _ =>
          ((integrable_component (hsol q).v_integrable i).sub (integrable_component hvlimint i)).mul_bdd
            ((ψ.df_measurable i).aestronglyMeasurable)
            (ae_of_all _ fun z => by simpa using ψ.df_bound z i)
      have h0 := (hsol q).div_free ψ
      rw [← h0.2, ← integral_add hCint hBint]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z => by
        simp only [divIntegrand, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring)
    -- the difference tends to zero
    have tdiv : Tendsto (fun q => ∫ z in Cylinder d T,
        ∑ i, (v q z i - vlim z i) * ψ.df z i ∂volume) atTop (𝓝 0) := by
      refine tendsto_zero_of_eventually_le
        (Ψ := fun ε => ψ.K * (volume.restrict (Cylinder d T)).real univ * ε)
        (C := ψ.K * (volume.restrict (Cylinder d T)).real univ)
        (mul_nonneg ψ.K_nonneg ENNReal.toReal_nonneg) ?_ (fun _ _ => le_rfl)
      intro ε hε
      refine (hv ε hε.1).mono fun q hq => ?_
      exact le_trans (integral_pair (a := fun z => v q z - vlim z) (g := ψ.df) (K := ψ.K)
        (ε := ε) ψ.K_nonneg ((hsol q).v_integrable.1.sub hvlim')
        (Measurable.of_eval fun i => ψ.df_measurable i)
        (fun z i => ψ.df_bound z i) (aeCyl hq)).2 (le_of_eq (mul_right_comm ψ.K ε _))
    refine ⟨hCint, ?_⟩
    have hlim : Tendsto (fun _ : ℕ => ∫ z in Cylinder d T, divIntegrand vlim ψ z ∂volume)
        atTop (𝓝 (-0 : ℝ)) :=
      tdiv.neg.congr' (eventually_atTop.2 ⟨0, fun q _ => by linarith [hsplit q]⟩)
    have h0 := tendsto_nhds_unique hlim
      (tendsto_const_nhds (x := ∫ z in Cylinder d T, divIntegrand vlim ψ z ∂volume))
    rw [neg_zero] at h0
    exact h0.symm
  refine ⟨hvlimint, hplimint, integrable_const _, fun φ => ?_, hdivlim⟩
  -- data of the test function
  have hdxaes (i j : Fin d) :
      AEStronglyMeasurable (fun z => φ.dx z i j) (volume.restrict (Cylinder d T)) :=
    ((φ.dx_measurable i).eval (a := j)).aestronglyMeasurable
  have hdxmeas (i j : Fin d) : Measurable fun z => φ.dx z i j :=
    (φ.dx_measurable i).eval (a := j)
  have hdiv (z : Space d × ℝ) : |∑ i, φ.dx z i i| ≤ (d : ℝ) * φ.K :=
    div_le fun i => φ.dx_bound z i i
  -- the linear term
  have hA (q : ℕ) (ε : ℝ) (hq : ∀ z ∈ Cylinder d T, n1 (v q z - vlim z) ≤ ε) :
      Integrable (fun z => linDiff (v q) vlim φ z) (volume.restrict (Cylinder d T)) ∧
        |∫ z in Cylinder d T, linDiff (v q) vlim φ z ∂volume| ≤
          φ.K * ε * (volume.restrict (Cylinder d T)).real univ := by
    have h := integral_pair (a := fun z => v q z - vlim z) (g := φ.dt) (K := φ.K) (ε := ε) φ.K_nonneg
      ((hsol q).v_integrable.1.sub hvlim') φ.dt_measurable (fun z i => φ.dt_bound z i)
      (aeCyl hq)
    exact ⟨h.1, h.2⟩
  -- the quadratic term
  have hB (q : ℕ) (hq : ∀ z ∈ Cylinder d T, n1 (v q z - vlim z) ≤ 1) :
      Integrable (fun z => quadDiff (v q) vlim φ z) (volume.restrict (Cylinder d T)) ∧
        |∫ z in Cylinder d T, quadDiff (v q) vlim φ z ∂volume| ≤
          (d : ℝ) ^ 2 * (φ.K * 1) *
            ((∫ z in Cylinder d T, n1 (v q z) ∂volume)
              + ∫ z in Cylinder d T, n1 (vlim z) ∂volume) := by
    have h1 := integrable_quad (a := v q) (b := vlim) (g := φ.dx) (K := φ.K) (ε := (1 : ℝ))
      (hsol q).v_integrable hvlimint hdxmeas φ.dx_bound (aeCyl hq)
    have h2 := (integral_quad_le (a := v q) (b := vlim) (g := φ.dx) (K := φ.K) (ε := (1 : ℝ))
      zero_le_one
      (hsol q).v_integrable hvlimint φ.dx_bound (aeCyl hq))
    exact ⟨h1, h2⟩
  -- the pressure term
  have hC (q : ℕ) :
      Integrable (fun z => pressDiff (p q) plim φ z) (volume.restrict (Cylinder d T)) ∧
        |∫ z in Cylinder d T, pressDiff (p q) plim φ z ∂volume| ≤
          ((d : ℝ) * φ.K) * ∫ z in Cylinder d T, |p q z - plim z| ∂volume := by
    have h := integral_mul (f := fun z => p q z - plim z) (g := fun z => ∑ i, φ.dx z i i)
      (K := (d : ℝ) * φ.K) ((hsol q).p_integrable.sub hplimint)
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ => hdxaes i i) hdiv
    exact ⟨h.1, h.2⟩
  -- the Reynolds term
  have hD (q : ℕ) (hq : ∀ z i j, |R q z i j| ≤ 1) :
      Integrable (fun z => stressDiff (R q) φ z) (volume.restrict (Cylinder d T)) ∧
        |∫ z in Cylinder d T, stressDiff (R q) φ z ∂volume| ≤
          (d : ℝ) ^ 2 * (φ.K * ((d : ℝ) ^ 2 * 1)) *
            (volume.restrict (Cylinder d T)).real univ := by
    have h := integral_mat (R := R q) (g := φ.dx) (K := φ.K) (ε := (d : ℝ) ^ 2 * 1)
      (mul_nonneg (sq_nonneg (d : ℝ)) zero_le_one)
      ((hsol q).R_integrable.1) hdxmeas φ.dx_bound
      (aeCyl fun z _ => m1_le_of_le fun i j => hq z i j)
    exact ⟨h.1, h.2⟩
  -- the decomposition of the integrand
  have hdiff (q : ℕ) (hqv : ∀ z ∈ Cylinder d T, n1 (v q z - vlim z) ≤ 1)
      (hqR : ∀ z i j, |R q z i j| ≤ 1) :
      Integrable (fun z => linDiff (v q) vlim φ z
        + (quadDiff (v q) vlim φ z + (pressDiff (p q) plim φ z - stressDiff (R q) φ z)))
        (volume.restrict (Cylinder d T)) :=
    ((hA q 1 hqv).1).add ((hB q hqv).1 |>.add ((hC q).1.sub (hD q hqR).1))
  have main (q : ℕ) (hqv : ∀ z ∈ Cylinder d T, n1 (v q z - vlim z) ≤ 1)
      (hqR : ∀ z i j, |R q z i j| ≤ 1) :
      Integrable (fun z => erIntegrand vlim plim 0 φ z) (volume.restrict (Cylinder d T)) ∧
        (∫ z in Cylinder d T, erIntegrand vlim plim 0 φ z ∂volume)
          + ((∫ z in Cylinder d T, linDiff (v q) vlim φ z ∂volume)
            + ((∫ z in Cylinder d T, quadDiff (v q) vlim φ z ∂volume)
              + ((∫ z in Cylinder d T, pressDiff (p q) plim φ z ∂volume)
                - ∫ z in Cylinder d T, stressDiff (R q) φ z ∂volume))) = 0 := by
    have hIint : Integrable (fun z => erIntegrand vlim plim 0 φ z) (volume.restrict (Cylinder d T)) :=
      (((hsol q).integral φ).1.sub (hdiff q hqv hqR)).congr (Filter.Eventually.of_forall fun z => by
        show erIntegrand (v q) (p q) (R q) φ z
          - (linDiff (v q) vlim φ z + (quadDiff (v q) vlim φ z
            + (pressDiff (p q) plim φ z - stressDiff (R q) φ z))) = erIntegrand vlim plim 0 φ z
        rw [erIntegrand_eq (v q) (p q) (R q) vlim plim φ z]
        ring)
    refine ⟨hIint, ?_⟩
    have h0 := ((hsol q).integral φ).2
    simp only [erIntegrand_eq (v q) (p q) (R q) vlim plim φ] at h0
    have hS1 : Integrable (fun z => pressDiff (p q) plim φ z - stressDiff (R q) φ z)
        (volume.restrict (Cylinder d T)) := (hC q).1.sub (hD q hqR).1
    have hS2 : Integrable (fun z => quadDiff (v q) vlim φ z
        + (pressDiff (p q) plim φ z - stressDiff (R q) φ z))
        (volume.restrict (Cylinder d T)) := (hB q hqv).1.add hS1
    rw [integral_add hIint (hdiff q hqv hqR),
      integral_add (hA q 1 hqv).1 hS2, integral_add (hB q hqv).1 hS1,
      integral_sub (hC q).1 (hD q hqR).1] at h0
    exact h0
  -- each term tends to zero
  have tA : Tendsto (fun q => ∫ z in Cylinder d T, linDiff (v q) vlim φ z ∂volume)
      atTop (𝓝 0) := by
    refine tendsto_zero_of_eventually_le
      (Ψ := fun ε => (φ.K * (volume.restrict (Cylinder d T)).real univ) * ε)
      (C := φ.K * (volume.restrict (Cylinder d T)).real univ)
      (mul_nonneg φ.K_nonneg ENNReal.toReal_nonneg) ?_ (fun _ _ => le_rfl)
    intro ε hε
    refine (hv ε hε.1).mono fun q hq => ?_
    exact le_trans (integral_pair (a := fun z => v q z - vlim z) (g := φ.dt) (K := φ.K) (ε := ε)
      φ.K_nonneg ((hsol q).v_integrable.1.sub hvlim') φ.dt_measurable
      (fun z i => φ.dt_bound z i) (aeCyl hq)).2 (le_of_eq (mul_right_comm φ.K ε _))
  have tD : Tendsto (fun q => ∫ z in Cylinder d T, stressDiff (R q) φ z ∂volume)
      atTop (𝓝 0) := by
    refine tendsto_zero_of_eventually_le
      (Ψ := fun ε => ((d : ℝ) ^ 2 * (φ.K * ((d : ℝ) ^ 2 *
        (volume.restrict (Cylinder d T)).real univ))) * ε)
      (C := (d : ℝ) ^ 2 * (φ.K * ((d : ℝ) ^ 2 * (volume.restrict (Cylinder d T)).real univ)))
      (mul_nonneg (sq_nonneg _) (mul_nonneg φ.K_nonneg
        (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg))) ?_ (fun _ _ => le_rfl)
    intro ε hε
    refine (hR ε hε.1).mono fun q hq => ?_
    exact le_trans (integral_mat (R := R q) (g := φ.dx) (K := φ.K) (ε := (d : ℝ) ^ 2 * ε)
      (mul_nonneg (sq_nonneg (d : ℝ)) hε.1.le)
      ((hsol q).R_integrable.1) hdxmeas φ.dx_bound
      (aeCyl fun z _ => m1_le_of_le fun i j => hq z i j)).2 (le_of_eq (mul_swap_deep _ _ _ ε _))
  have tC : Tendsto (fun q => ∫ z in Cylinder d T, pressDiff (p q) plim φ z ∂volume)
      atTop (𝓝 0) := by
    have hcm := hp.const_mul ((d : ℝ) * φ.K)
    rw [mul_zero] at hcm
    exact tendsto_zero_of_le hcm (fun q => (hC q).2)
  have tB : Tendsto (fun q => ∫ z in Cylinder d T, quadDiff (v q) vlim φ z ∂volume)
      atTop (𝓝 0) := by
    have hA0 : 0 ≤ ∫ z in Cylinder d T, n1 (vlim z) ∂volume :=
      integral_nonneg fun z => n1_nonneg _
    have hM0 := ENNReal.toReal_nonneg (a := (volume.restrict (Cylinder d T)) univ)
    refine tendsto_zero_of_eventually_le
      (Ψ := fun ε => ((d : ℝ) ^ 2 * (φ.K * (2 * (∫ z in Cylinder d T, n1 (vlim z) ∂volume)
        + (volume.restrict (Cylinder d T)).real univ))) * ε)
      (C := (d : ℝ) ^ 2 * (φ.K * (2 * (∫ z in Cylinder d T, n1 (vlim z) ∂volume)
        + (volume.restrict (Cylinder d T)).real univ)))
      (mul_nonneg (sq_nonneg _) (mul_nonneg φ.K_nonneg
        (add_nonneg (mul_nonneg (by norm_num) hA0) hM0))) ?_ (fun _ _ => le_rfl)
    · intro ε hε
      refine (hv ε hε.1).mono fun q hq => ?_
      have hint : (∫ z in Cylinder d T, n1 (v q z) ∂volume)
          ≤ (∫ z in Cylinder d T, n1 (vlim z) ∂volume)
            + (volume.restrict (Cylinder d T)).real univ * ε := by
        calc (∫ z in Cylinder d T, n1 (v q z) ∂volume)
            ≤ ∫ z in Cylinder d T, (n1 (vlim z) + ε) ∂volume :=
              integral_le_integral ((hvlimn1).add (integrable_const ε))
                (integrable_n1 (hsol q).v_integrable)
                (aeCyl fun z hz =>
                  (n1_triangle (v q z) (vlim z)).trans (add_le_add_right (hq z hz) _))
          _ = _ := by
              rw [integral_add hvlimn1 (integrable_const ε)]
              simp only [integral_const, smul_eq_mul]
      calc |∫ z in Cylinder d T, quadDiff (v q) vlim φ z ∂volume|
          ≤ (d : ℝ) ^ 2 * (φ.K * ε) *
            ((∫ z in Cylinder d T, n1 (v q z) ∂volume)
              + ∫ z in Cylinder d T, n1 (vlim z) ∂volume) :=
            integral_quad_le (a := v q) (b := vlim) (g := φ.dx) (K := φ.K) (ε := ε)
              hε.1.le (hsol q).v_integrable hvlimint φ.dx_bound (aeCyl hq)
        _ ≤ (d : ℝ) ^ 2 * (φ.K * ε) *
            (2 * (∫ z in Cylinder d T, n1 (vlim z) ∂volume)
              + (volume.restrict (Cylinder d T)).real univ * ε) := by
              refine mul_le_mul_of_nonneg_left ?_
                (mul_nonneg (sq_nonneg (d : ℝ)) (mul_nonneg φ.K_nonneg hε.1.le))
              linarith
        _ ≤ (d : ℝ) ^ 2 * (φ.K * ε) *
            (2 * (∫ z in Cylinder d T, n1 (vlim z) ∂volume)
              + (volume.restrict (Cylinder d T)).real univ) := by
              have h1 : (volume.restrict (Cylinder d T)).real univ * ε
                  ≤ (volume.restrict (Cylinder d T)).real univ :=
                mul_le_of_le_one_right ENNReal.toReal_nonneg hε.2.le
              exact mul_le_mul_of_nonneg_left (add_le_add_right h1 _)
                (mul_nonneg (sq_nonneg (d : ℝ)) (mul_nonneg φ.K_nonneg hε.1.le))
        _ = (d : ℝ) ^ 2 * (φ.K * (2 * (∫ z in Cylinder d T, n1 (vlim z) ∂volume)
              + (volume.restrict (Cylinder d T)).real univ)) * ε :=
          mul_shuffle2 _ _ _ ε _
  have tS : Tendsto (fun q => (∫ z in Cylinder d T, linDiff (v q) vlim φ z ∂volume)
      + ((∫ z in Cylinder d T, quadDiff (v q) vlim φ z ∂volume)
        + ((∫ z in Cylinder d T, pressDiff (p q) plim φ z ∂volume)
          - ∫ z in Cylinder d T, stressDiff (R q) φ z ∂volume))) atTop (𝓝 0) := by
    simpa using tA.add (tB.add (tC.sub tD))
  -- combine
  have hboth := hgood.and hgoodR
  obtain ⟨M, hM⟩ := eventually_atTop.1 hboth
  obtain ⟨hIint, _⟩ := main M (hM M le_rfl).1 (hM M le_rfl).2
  refine ⟨hIint, ?_⟩
  have hlim : Tendsto (fun _ : ℕ => ∫ z in Cylinder d T, erIntegrand vlim plim 0 φ z ∂volume)
      atTop (𝓝 (-0 : ℝ)) :=
    tS.neg.congr' (hboth.mono fun q hq => by linarith [(main q hq.1 hq.2).2])
  have hz := tendsto_nhds_unique hlim
    (tendsto_const_nhds (x := ∫ z in Cylinder d T, erIntegrand vlim plim 0 φ z ∂volume))
  linarith

/-! ### The definition is not vacuous -/

/-- Zero data solve the weak Euler–Reynolds system, including incompressibility. -/
lemma weakEulerReynolds_zero : WeakEulerReynolds d T 0 0 0 := by
  refine ⟨integrable_const _, integrable_const _, integrable_const _, fun φ => ?_, fun ψ => ?_⟩
  · have hz : (fun z => erIntegrand 0 0 0 φ z) = fun _ => (0 : ℝ) := by
      funext z; simp [erIntegrand]
    exact ⟨(integrable_const (0 : ℝ)).congr
      (Filter.Eventually.of_forall fun z => (congrFun hz z).symm), by simp [hz]⟩
  · have hz : (fun z => divIntegrand 0 ψ z) = fun _ => (0 : ℝ) := by
      funext z; simp [divIntegrand]
    exact ⟨(integrable_const (0 : ℝ)).congr
      (Filter.Eventually.of_forall fun z => (congrFun hz z).symm), by simp [hz]⟩

/-- `γ(s) = (max s 0)²`: `s²` for `s ≥ 0` and `0` for `s ≤ 0`; a `C¹` function on `ℝ`. -/
def gamma (s : ℝ) : ℝ := max s 0 ^ 2

/-- The derivative of `gamma`. -/
def gammaDer (s : ℝ) : ℝ := 2 * max s 0

lemma gamma_eq {s : ℝ} (hs : 0 ≤ s) : gamma s = s ^ 2 := by simp [gamma, max_eq_left hs]

lemma gamma_eq_zero {s : ℝ} (hs : s ≤ 0) : gamma s = 0 := by simp [gamma, max_eq_right hs]

lemma gammaDer_eq {s : ℝ} (hs : 0 ≤ s) : gammaDer s = 2 * s := by simp [gammaDer, max_eq_left hs]

lemma gammaDer_eq_zero {s : ℝ} (hs : s ≤ 0) : gammaDer s = 0 := by
  simp [gammaDer, max_eq_right hs]

lemma continuous_gamma : Continuous gamma := by
  show Continuous (fun s : ℝ => max s 0 ^ 2); fun_prop

lemma continuous_gammaDer : Continuous gammaDer := by
  show Continuous (fun s : ℝ => 2 * max s 0); fun_prop

lemma hasDerivAt_sq (s : ℝ) : HasDerivAt (fun s : ℝ => s ^ 2) (2 * s) s :=
  ((hasDerivAt_id s).pow 2).congr_deriv (by simp)

lemma hasDerivAt_gamma (s : ℝ) : HasDerivAt gamma (gammaDer s) s := by
  by_cases hs : s = 0
  · subst hs
    have e1 : gamma =ᶠ[𝓝[Ici (0 : ℝ)] 0] fun s => s ^ 2 :=
      Filter.eventually_of_mem (self_mem_nhdsWithin) fun x hx => by
        simp [gamma, max_eq_left (Set.mem_Ici.1 hx)]
    have e0 : gamma =ᶠ[𝓝[Iic (0 : ℝ)] 0] fun _ : ℝ => 0 :=
      Filter.eventually_of_mem (self_mem_nhdsWithin) fun x hx => by
        simp [gamma, max_eq_right (Set.mem_Iic.1 hx)]
    have h0 : HasDerivAt (fun s : ℝ => s ^ 2) 0 0 :=
      ((hasDerivAt_id (0 : ℝ)).pow 2).congr_deriv (by simp)
    have h := ((e1.hasDerivWithinAt_iff (by simp [gamma])).2 h0.hasDerivWithinAt).union
      ((e0.hasDerivWithinAt_iff (by simp [gamma])).2
        (hasDerivAt_const (c := (0 : ℝ)) (x := (0 : ℝ))).hasDerivWithinAt)
    rw [show (Ici (0 : ℝ) ∪ Iic (0 : ℝ)) = (univ : Set ℝ) by ext x; simp] at h
    have hg0 : gammaDer 0 = 0 := by simp [gammaDer]
    rw [hg0]
    rwa [hasDerivWithinAt_univ] at h
  · by_cases hpos : 0 < s
    · have e1 : gamma =ᶠ[𝓝 s] fun s => s ^ 2 :=
        Filter.eventually_of_mem (Ioi_mem_nhds hpos) fun x hx => by
          simp [gamma, max_eq_left (Set.mem_Ioi.1 hx).le]
      have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (gammaDer s) s := by
        rw [gammaDer_eq hpos.le]; exact hasDerivAt_sq s
      exact h1.congr_of_eventuallyEq e1
    · have hn : s < 0 := lt_of_le_of_ne (not_lt.1 hpos) hs
      have e0 : gamma =ᶠ[𝓝 s] fun _ : ℝ => 0 :=
        Filter.eventually_of_mem (Iio_mem_nhds hn) fun x hx => by
          simp [gamma, max_eq_right (Set.mem_Iio.1 hx).le]
      have h1 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (gammaDer s) s := by
        rw [gammaDer_eq_zero hn.le]
        exact hasDerivAt_const (c := (0 : ℝ)) (x := s)
      exact h1.congr_of_eventuallyEq e0

/-- The time profile `χ(t) = γ(t) γ(T − t)`: `t² (T − t)²` on `[0, T]`, zero outside. -/
def chi (T : ℝ) (t : ℝ) : ℝ := gamma t * gamma (T - t)

/-- The derivative of `chi T`. -/
def chiDer (T : ℝ) (t : ℝ) : ℝ := gammaDer t * gamma (T - t) - gamma t * gammaDer (T - t)

lemma deriv_gamma (s : ℝ) : deriv gamma s = gammaDer s := (hasDerivAt_gamma s).deriv

lemma differentiable_gamma : Differentiable ℝ gamma := fun s => (hasDerivAt_gamma s).differentiableAt

lemma continuous_chi (T : ℝ) : Continuous (chi T) :=
  continuous_gamma.mul (continuous_gamma.comp ((continuous_const (y := T)).sub continuous_id))

lemma continuous_chiDer (T : ℝ) : Continuous (chiDer T) :=
  ((continuous_gammaDer.comp continuous_id).mul
    (continuous_gamma.comp ((continuous_const (y := T)).sub continuous_id))).sub
    ((continuous_gamma.comp continuous_id).mul
      (continuous_gammaDer.comp ((continuous_const (y := T)).sub continuous_id)))

lemma hasDerivAt_chi (T : ℝ) (t : ℝ) : HasDerivAt (chi T) (chiDer T t) t := by
  have h := (hasDerivAt_gamma t).mul
    ((hasDerivAt_gamma (T - t)).comp t
      ((hasDerivAt_const (c := T) (x := t)).sub (hasDerivAt_id t)))
  refine h.congr_deriv ?_
  rw [Function.comp_apply]
  simp only [chiDer]
  ring

lemma chi_eq_zero_of_nonpos {T : ℝ} {t : ℝ} (ht : t ≤ 0) : chi T t = 0 := by
  rw [chi, gamma_eq_zero ht, zero_mul]

lemma chi_eq_zero_of_ge {T : ℝ} {t : ℝ} (ht : T ≤ t) : chi T t = 0 := by
  rw [chi, gamma_eq_zero (sub_nonpos.2 ht), mul_zero]

lemma chi_eq_zero {T : ℝ} {t : ℝ} (ht : t ∉ Ioo 0 T) : chi T t = 0 := by
  rcases le_or_gt 0 t with h | h
  · by_cases ht0 : t = 0
    · subst ht0; rw [chi, gamma_eq_zero le_rfl, zero_mul]
    · exact chi_eq_zero_of_ge (not_lt.1 fun hlt => ht ⟨lt_of_le_of_ne h (Ne.symm ht0), hlt⟩)
  · exact chi_eq_zero_of_nonpos h.le

lemma chi_pos {T : ℝ} {t : ℝ} (ht : t ∈ Ioo 0 T) : 0 < chi T t := by
  obtain ⟨ht1, ht2⟩ := ht
  rw [chi, gamma_eq ht1.le, gamma_eq (show 0 ≤ T - t by linarith)]
  positivity

lemma chiDer_value {T : ℝ} {t : ℝ} (ht : t ∈ Ioo 0 T) :
    chiDer T t = 2 * t * (T - t) ^ 2 - t ^ 2 * (2 * (T - t)) := by
  obtain ⟨ht1, ht2⟩ := ht
  rw [chiDer, gammaDer_eq ht1.le, gamma_eq (show 0 ≤ T - t by linarith), gamma_eq ht1.le,
    gammaDer_eq (show 0 ≤ T - t by linarith)]

lemma chi_bound {T : ℝ} (hT : 0 < T) (t : ℝ) :
    |chi T t| ≤ T ^ 4 ∧ |chiDer T t| ≤ 4 * T ^ 3 := by
  by_cases h1 : t ≤ 0
  · have hz1 : chi T t = 0 := chi_eq_zero_of_nonpos h1
    have hz2 : chiDer T t = 0 := by simp [chiDer, gamma_eq_zero h1, gammaDer_eq_zero h1]
    rw [hz1, hz2]; simp only [abs_zero]; exact ⟨le_of_lt (by positivity), le_of_lt (by positivity)⟩
  · by_cases h2 : T ≤ t
    · have hz1 : chi T t = 0 := chi_eq_zero_of_ge h2
      have hz2 : chiDer T t = 0 := by
        simp [chiDer, gamma_eq_zero (show T - t ≤ 0 by linarith),
          gammaDer_eq_zero (show T - t ≤ 0 by linarith)]
      rw [hz1, hz2]; simp only [abs_zero]; exact ⟨le_of_lt (by positivity), le_of_lt (by positivity)⟩
    · have ht0 : 0 < t := lt_of_not_ge h1
      have htT : t < T := lt_of_not_ge h2
      have hTt : 0 ≤ T - t := by linarith
      have hv : chi T t = t ^ 2 * (T - t) ^ 2 := by rw [chi, gamma_eq ht0.le, gamma_eq hTt]
      have hd : chiDer T t = 2 * t * (T - t) ^ 2 - t ^ 2 * (2 * (T - t)) :=
        chiDer_value ⟨ht0, htT⟩
      rw [hv, hd]
      refine ⟨?_, ?_⟩
      · rw [abs_of_nonneg (by positivity)]
        calc t ^ 2 * (T - t) ^ 2 ≤ T ^ 2 * T ^ 2 :=
              mul_le_mul (pow_le_pow_left₀ ht0.le htT.le 2)
                (pow_le_pow_left₀ hTt (by linarith) 2) (sq_nonneg _) (sq_nonneg _)
          _ = T ^ 4 := by ring
      · calc |2 * t * (T - t) ^ 2 - t ^ 2 * (2 * (T - t))|
            ≤ |2 * t * (T - t) ^ 2| + |t ^ 2 * (2 * (T - t))| := abs_sub _ _
          _ = 2 * t * (T - t) ^ 2 + t ^ 2 * (2 * (T - t)) := by
              rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          _ ≤ 2 * T * T ^ 2 + T ^ 2 * (2 * T) := by
              have e1 : t ≤ T := htT.le
              have e2 : T - t ≤ T := by linarith
              have e3 : (T - t) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hTt e2 2
              have e4 : t ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ ht0.le e1 2
              gcongr
          _ = 4 * T ^ 3 := by ring

/-- A test function constant in space: `φ(x, t) = c χ(t)`, for a `C¹` time profile
vanishing off `(0, T)`. -/
def testFunOfProfile (c : Fin d → ℝ) (χ χ' : ℝ → ℝ) (K : ℝ)
    (hχ : ∀ t, HasDerivAt χ (χ' t) t) (hχ'm : Measurable χ') (hK : 0 ≤ K)
    (hb : ∀ t i, |c i * χ' t| ≤ K) (hs : ∀ t, t ∉ Ioo 0 T → χ t = 0) : TestFun d T :=
  let f : Space d × ℝ → Fin d → ℝ := fun z k => c k * χ z.2
  let dt : Space d × ℝ → Fin d → ℝ := fun z k => c k * χ' z.2
  have hd (k : Fin d) (t : ℝ) : DifferentiableAt ℝ (fun s => c k * χ s) t :=
    (hχ t).differentiableAt.const_mul (c k)
  have hderiv (k : Fin d) (t : ℝ) : deriv (fun s => c k * χ s) t = c k * χ' t := by
    rw [deriv_const_mul (c k) (hχ t).differentiableAt, (hχ t).deriv]
  { f, dt, dx := fun _ _ _ => (0 : ℝ)
    dt_deriv := by
      intro x t
      show DifferentiableAt ℝ (fun s => fun k => c k * χ s) t ∧
        deriv (fun s => fun k => c k * χ s) t = fun k => c k * χ' t
      refine ⟨differentiableAt_pi.2 fun k => hd k t, ?_⟩
      rw [deriv_pi fun k => hd k t]
      exact funext fun k => hderiv k t
    dx_deriv := by
      intro i x t
      show DifferentiableAt ℝ (fun _ : ℝ => fun k => c k * χ t) 0 ∧
        deriv (fun _ : ℝ => fun k => c k * χ t) 0 = (0 : Fin d → ℝ)
      refine ⟨differentiableAt_pi.2 fun _ => differentiableAt_const _, ?_⟩
      show deriv (fun _ : ℝ => (fun k => c k * χ t)) 0 = (0 : Fin d → ℝ)
      have hpi := deriv_pi (x := (0 : ℝ))
        (fun i : Fin d => differentiableAt_const (c := c i * χ t) (x := (0 : ℝ)))
      simpa [deriv_const] using hpi
    dt_measurable := Measurable.of_eval fun k => (measurable_const).mul (hχ'm.comp measurable_snd)
    dx_measurable := fun _ => measurable_const
    K := K
    K_nonneg := hK
    dt_bound := by
      intro z i
      show |c i * χ' z.2| ≤ K
      exact hb z.2 i
    dx_bound := by intro z i j; simp only [abs_zero]; exact hK
    time_support := by
      intro x t ht
      funext k
      show c k * χ t = (0 : Fin d → ℝ) k
      rw [hs t ht, mul_zero, Pi.zero_apply] }

/-- For `0 < T` there is a test function that is nonzero at time `T/2` and whose time
derivative at time `T/4` is nonzero. -/
lemma exists_testFun_time (hT : 0 < T) (i₀ : Fin d) :
    ∃ φ : TestFun d T, (∀ x : Space d, 0 < φ.f (x, T / 2) i₀) ∧
      φ.dt (fun _ => (0 : AddCircle (1 : ℝ)), T / 4) i₀ ≠ 0 := by
  refine ⟨testFunOfProfile (Pi.single i₀ 1) (chi T) (chiDer T) (4 * T ^ 3) (hasDerivAt_chi T)
    (continuous_chiDer T).measurable (by positivity) ?_
    (fun t ht => chi_eq_zero ht), ⟨fun x => ?_, ?_⟩⟩
  · intro t i
    rw [Pi.single_apply]
    by_cases h : i = i₀
    · simp only [h, ite_true, one_mul]
      exact (chi_bound hT t).2
    · simp [h]
      positivity
  · show (0 : ℝ) < (Pi.single i₀ (1 : ℝ) : Fin d → ℝ) i₀ * chi T (T / 2)
    rw [Pi.single_eq_same, one_mul]
    exact chi_pos ⟨by linarith, by linarith⟩
  · show (Pi.single i₀ (1 : ℝ) : Fin d → ℝ) i₀ * chiDer T (T / 4) ≠ 0
    have hd : chiDer T (T / 4) = 3 * T ^ 3 / 16 := by
      rw [chiDer_value ⟨by linarith, by linarith⟩]; ring
    rw [Pi.single_eq_same, one_mul, hd]
    positivity

/-- A test function with one spatially varying component:
`φ(x, t) k = c k · χ(t) · g(x j)`, for a measurable `C¹` time profile `χ` vanishing off
`(0, T)` with measurable derivative `χ'`, and a function `g` on the coordinate circle whose
derivative `g'` is given in the form used by `TestFun`.  Its spatial derivative is
`dx (x, t) i k = c k χ(t) g' (x j)` when the direction `i` equals `j`, and `0` otherwise. -/
def testFunOfProfileCircle (c : Fin d → ℝ) (j : Fin d) (χ χ' : ℝ → ℝ)
    (g g' : AddCircle (1 : ℝ) → ℝ) (K : ℝ)
    (hχ : ∀ t, HasDerivAt χ (χ' t) t) (hχm : Measurable χ) (hχ'm : Measurable χ')
    (hgm : Measurable g)
    (hg : ∀ x, HasDerivAt (fun s => g (x + QuotientAddGroup.mk s)) (g' x) 0)
    (hg'm : Measurable g') (hK : 0 ≤ K)
    (hb : ∀ (t : ℝ) (x : Space d) (i : Fin d), |c i * χ' t * g (x j)| ≤ K)
    (hb' : ∀ (t : ℝ) (x : Space d) (i : Fin d), |c i * χ t * g' (x j)| ≤ K)
    (hs : ∀ t, t ∉ Ioo 0 T → χ t = 0) : TestFun d T :=
  let f : Space d × ℝ → Fin d → ℝ := fun z k => c k * χ z.2 * g (z.1 j)
  let dt : Space d × ℝ → Fin d → ℝ := fun z k => c k * χ' z.2 * g (z.1 j)
  let dx : Space d × ℝ → Fin d → Fin d → ℝ :=
    fun z i k => if i = j then c k * χ z.2 * g' (z.1 j) else 0
  have hdt (k : Fin d) (t : ℝ) (a : ℝ) :
      HasDerivAt (fun s : ℝ => c k * χ s * a) (c k * χ' t * a) t :=
    ((hχ t).const_mul (c k)).mul_const a
  have hgmF : Measurable fun z : Space d × ℝ => g (z.1 j) := by fun_prop
  { f := f
    dt := dt
    dx := dx
    dt_deriv := by
      intro x t
      show DifferentiableAt ℝ (fun s => fun k => c k * χ s * g (x j)) t ∧
        deriv (fun s => fun k => c k * χ s * g (x j)) t = fun k => c k * χ' t * g (x j)
      refine ⟨differentiableAt_pi.2 fun k => (hdt k t (g (x j))).differentiableAt, ?_⟩
      rw [deriv_pi fun k => (hdt k t (g (x j))).differentiableAt]
      exact funext fun k => (hdt k t (g (x j))).deriv
    dx_deriv := by
      intro i x t
      by_cases hij : i = j
      · rw [hij]
        -- every component of `f` depends on `x` through the single coordinate `j`
        have hd (k : Fin d) :
            DifferentiableAt ℝ
              (fun (s : ℝ) => f (x + (Pi.single j (QuotientAddGroup.mk s) : Space d), t) k) 0 ∧
              deriv (fun (s : ℝ) => f (x + (Pi.single j (QuotientAddGroup.mk s) : Space d), t) k) 0
                = c k * χ t * g' (x j) := by
          have h1 : (fun (s : ℝ) => f (x + (Pi.single j (QuotientAddGroup.mk s) : Space d), t) k) =
              fun (s : ℝ) => c k * χ t * g (x j + QuotientAddGroup.mk s) := by
            funext s
            exact congrArg (fun y => c k * χ t * g y) (by simp [Pi.add_apply])
          rw [h1]
          exact ⟨((hg (x j)).const_mul (c k * χ t)).differentiableAt,
            ((hg (x j)).const_mul (c k * χ t)).deriv⟩
        refine ⟨differentiableAt_pi.2 fun k => (hd k).1, ?_⟩
        rw [deriv_pi fun k => (hd k).1]
        show (fun k => deriv (fun (s : ℝ) => f (x + (Pi.single j (QuotientAddGroup.mk s) : Space d), t) k) 0)
            = (fun z i k => if i = j then c k * χ z.2 * g' (z.1 j) else 0) (x, t) j
        simp only [ite_true]
        exact funext fun k => (hd k).2
      · have h1 : (fun (s : ℝ) => f (x + (Pi.single i (QuotientAddGroup.mk s) : Space d), t)) =
            fun (_ : ℝ) => f (x, t) := by
          funext s
          funext k
          exact congrArg (fun y => c k * χ t * g y)
            (by simp [Pi.add_apply, Ne.symm hij])
        rw [h1]
        refine ⟨differentiableAt_const _, ?_⟩
        show deriv (fun _ : ℝ => f (x, t)) 0
            = (fun z i k => if i = j then c k * χ z.2 * g' (z.1 j) else 0) (x, t) i
        simp only [hij, ite_false, deriv_const, Pi.zero_def]
    dt_measurable := Measurable.of_eval fun k =>
      ((measurable_const).mul (hχ'm.comp measurable_snd)).mul hgmF
    dx_measurable := fun i => by
      have hg'j : Measurable fun z : Space d × ℝ => g' (z.1 j) := by fun_prop
      have h : Measurable (fun (z : Space d × ℝ) (k : Fin d) => c k * χ z.2 * g' (z.1 j)) :=
        Measurable.of_eval (f := fun (z : Space d × ℝ) (k : Fin d) => c k * χ z.2 * g' (z.1 j))
          fun k => ((measurable_const (β := Space d × ℝ) (a := c k)).mul (hχm.comp measurable_snd)).mul
            hg'j
      by_cases hij : i = j
      · show Measurable fun (z : Space d × ℝ) (k : Fin d) =>
          if i = j then c k * χ z.2 * g' (z.1 j) else 0
        simp only [hij, ite_true]
        exact h
      · show Measurable fun (z : Space d × ℝ) (k : Fin d) =>
          if i = j then c k * χ z.2 * g' (z.1 j) else 0
        simp only [hij, ite_false]
        exact measurable_const
    K := K
    K_nonneg := hK
    dt_bound := by
      intro z i
      exact hb z.2 z.1 i
    dx_bound := by
      intro z i k
      show |(fun z i k => if i = j then c k * χ z.2 * g' (z.1 j) else 0) z i k| ≤ K
      by_cases hij : i = j
      · simp only [hij, ite_true]; exact hb' z.2 z.1 k
      · simp only [hij, ite_false]; simpa using hK
    time_support := by
      intro x t ht
      funext k
      show c k * χ t * g (x j) = (0 : Fin d → ℝ) k
      rw [hs t ht, mul_zero, zero_mul, Pi.zero_apply] }

/-- `cos (2πx)` on the circle `ℝ / ℤ`: the real part of the first Fourier monomial. -/
def cosCircle (x : AddCircle (1 : ℝ)) : ℝ := (fourier 1 x).re

/-- The derivative of `cosCircle` along the circle: `−2π sin (2πx)`. -/
def cosCircleDer (x : AddCircle (1 : ℝ)) : ℝ := -(2 * Real.pi) * (fourier 1 x).im

/-- The first Fourier monomial along a coordinate line: a phase factor times `exp (2πi s)`. -/
lemma fourier_one_add_mk (x : AddCircle (1 : ℝ)) (s : ℝ) :
    fourier 1 (x + QuotientAddGroup.mk s) = fourier 1 x * Complex.exp ((s : ℂ) * (2 * Real.pi * Complex.I)) := by
  have e : ((2 * Real.pi / (1 : ℝ) * s : ℝ) : ℂ) * Complex.I = (s : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [show (2 * Real.pi / (1 : ℝ) * s) = 2 * Real.pi * s from by ring]
    norm_num
    ring
  simp only [fourier_apply, one_zsmul, AddCircle.toCircle_add, AddCircle.toCircle_apply_mk,
    Circle.coe_exp, Circle.coe_mul, e]

lemma norm_fourier_one (x : AddCircle (1 : ℝ)) : ‖fourier 1 x‖ = 1 := by
  have h1 : fourier 1 x = AddCircle.toCircle x := by rw [fourier_apply, one_zsmul]
  rw [h1]
  exact (AddCircle.toCircle x).norm_coe

lemma deriv_fourier_one_re (z : ℂ) : (z * (2 * Real.pi * Complex.I)).re = -(2 * Real.pi) * z.im := by
  have h : z * (2 * Real.pi * Complex.I) = ((2 * Real.pi : ℝ) : ℂ) * (z * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.re_ofReal_mul, Complex.mul_I_re]
  ring

/-- Derivative of `s ↦ exp (s c)` on the complex line. -/
lemma hasDerivAt_exp_line (c s : ℂ) :
    HasDerivAt (fun s : ℂ => Complex.exp (s * c)) (Complex.exp (s * c) * c) s := by
  have h : HasDerivAt (fun z : ℂ => z * c) c s := by
    simpa only [id_eq, one_mul] using (hasDerivAt_id s).mul_const c
  exact (Complex.hasDerivAt_exp (s * c)).comp s h

lemma hasDerivAt_cosCircle (x : AddCircle (1 : ℝ)) :
    HasDerivAt (fun s : ℝ => cosCircle (x + QuotientAddGroup.mk s)) (cosCircleDer x) 0 := by
  have h : HasDerivAt (fun s : ℂ => fourier 1 x * Complex.exp (s * (2 * Real.pi * Complex.I)))
      (fourier 1 x * (2 * Real.pi * Complex.I)) ((0 : ℝ) : ℂ) := by
    refine (hasDerivAt_exp_line (2 * Real.pi * Complex.I) ((0 : ℝ) : ℂ)).const_mul (fourier 1 x) |>.congr_deriv ?_
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
  have e : (fun s : ℝ => cosCircle (x + QuotientAddGroup.mk s)) =
      fun (s : ℝ) => (fourier 1 x * Complex.exp ((s : ℂ) * (2 * Real.pi * Complex.I))).re := by
    funext s
    rw [cosCircle, fourier_one_add_mk]
  rw [e]
  have h2 := h.real_of_complex
  rw [deriv_fourier_one_re] at h2
  exact h2

lemma continuous_cosCircle : Continuous cosCircle := by
  unfold cosCircle
  fun_prop

lemma continuous_cosCircleDer : Continuous cosCircleDer := by
  unfold cosCircleDer
  fun_prop

lemma cosCircle_bound (x : AddCircle (1 : ℝ)) : |cosCircle x| ≤ 1 :=
  (RCLike.abs_re_le_norm (fourier 1 x)).trans (norm_fourier_one x).le

lemma cosCircleDer_bound (x : AddCircle (1 : ℝ)) : |cosCircleDer x| ≤ 2 * Real.pi := by
  rw [cosCircleDer, abs_mul, abs_neg, abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left
    ((RCLike.abs_im_le_norm (fourier 1 x)).trans (norm_fourier_one x).le)
    (by positivity : 0 < 2 * Real.pi).le).trans_eq (mul_one _)

lemma cosCircle_zero : cosCircle (0 : AddCircle (1 : ℝ)) = 1 := by
  simp [cosCircle]

/-- The same point written as a quotient: `cosCircle ⟦0⟧ = 1`. -/
lemma cosCircle_mk_zero : cosCircle (QuotientAddGroup.mk (0 : ℝ) : AddCircle (1 : ℝ)) = 1 :=
  cosCircle_zero

lemma cosCircleDer_quarter :
    cosCircleDer (QuotientAddGroup.mk (1 / 4 : ℝ) : AddCircle (1 : ℝ)) = -(2 * Real.pi) := by
  rw [cosCircleDer]
  have h1 : (fourier 1 (QuotientAddGroup.mk (1 / 4 : ℝ) : AddCircle (1 : ℝ))).im = 1 := by
    rw [fourier_apply, one_zsmul, AddCircle.toCircle_apply_mk, Circle.coe_exp]
    rw [show (2 * Real.pi / (1 : ℝ) * (1 / 4)) = Real.pi / 2 from by ring]
    rw [Complex.exp_ofReal_mul_I]
    simp [Real.sin_pi_div_two]
  rw [h1]
  ring

lemma pi_single_one_le {d : ℕ} (i₀ i : Fin d) : |(Pi.single i₀ (1 : ℝ) : Fin d → ℝ) i| ≤ 1 := by
  rw [Pi.single_apply]
  split <;> simp

/-- For `0 < T` and any indices `i₀, j₀` there is a test function that is nonzero at
`(0, T/2)` in component `i₀` and whose spatial derivative `dx · j₀ i₀` (the `j₀`-th partial
derivative of component `i₀`) is nonzero at `t = T/2`, `x = (1/4, …, 1/4)`.  The corrected
convention for `dx` (derivative at `s = 0`) is witnessed by a genuinely spatially varying
test function. -/
lemma exists_testFun_space (hT : 0 < T) (i₀ j₀ : Fin d) :
    ∃ φ : TestFun d T, φ.f (fun _ => (0 : AddCircle (1 : ℝ)), T / 2) i₀ ≠ 0 ∧
      φ.dx (fun _ => (QuotientAddGroup.mk (1 / 4 : ℝ) : AddCircle (1 : ℝ)), T / 2) j₀ i₀ ≠ 0 := by
  have hnonneg : (0 : ℝ) ≤ max (4 * T ^ 3) (2 * Real.pi * T ^ 4) :=
    (by positivity : 0 ≤ 4 * T ^ 3).trans (le_max_left _ _)
  refine ⟨testFunOfProfileCircle (Pi.single i₀ (1 : ℝ)) j₀ (chi T) (chiDer T) cosCircle cosCircleDer
    (max (4 * T ^ 3) (2 * Real.pi * T ^ 4)) (hasDerivAt_chi T) (continuous_chi T).measurable
    (continuous_chiDer T).measurable
    continuous_cosCircle.measurable hasDerivAt_cosCircle continuous_cosCircleDer.measurable
    hnonneg ?_ ?_ (fun t ht => chi_eq_zero ht), ?_, ?_⟩
  · intro t x i
    show |(Pi.single i₀ (1 : ℝ) : Fin d → ℝ) i * chiDer T t * cosCircle (x j₀)| ≤ _
    rw [abs_mul, abs_mul]
    calc |(Pi.single i₀ (1 : ℝ) : Fin d → ℝ) i| * |chiDer T t| * |cosCircle (x j₀)|
        ≤ 1 * (4 * T ^ 3) * 1 :=
          mul_le_mul (mul_le_mul (pi_single_one_le i₀ i) (chi_bound hT t).2 (abs_nonneg _)
            (by norm_num)) (cosCircle_bound (x j₀)) (abs_nonneg _) (by positivity)
      _ ≤ max (4 * T ^ 3) (2 * Real.pi * T ^ 4) := by rw [mul_one, one_mul]; exact le_max_left _ _
  · intro t x i
    show |(Pi.single i₀ (1 : ℝ) : Fin d → ℝ) i * chi T t * cosCircleDer (x j₀)| ≤ _
    rw [abs_mul, abs_mul]
    calc |(Pi.single i₀ (1 : ℝ) : Fin d → ℝ) i| * |chi T t| * |cosCircleDer (x j₀)|
        ≤ 1 * T ^ 4 * (2 * Real.pi) :=
          mul_le_mul (mul_le_mul (pi_single_one_le i₀ i) (chi_bound hT t).1 (abs_nonneg _)
            (by norm_num)) (cosCircleDer_bound (x j₀)) (abs_nonneg _) (by positivity)
      _ ≤ max (4 * T ^ 3) (2 * Real.pi * T ^ 4) := by
          rw [show 1 * T ^ 4 * (2 * Real.pi) = 2 * Real.pi * T ^ 4 from by ring]
          exact le_max_right _ _
  · show (Pi.single i₀ (1 : ℝ) : Fin d → ℝ) i₀ * chi T (T / 2) *
      cosCircle (QuotientAddGroup.mk 0 : AddCircle (1 : ℝ)) ≠ 0
    rw [Pi.single_eq_same, one_mul, cosCircle_mk_zero, mul_one]
    exact ne_of_gt (chi_pos ⟨by linarith, by linarith⟩)
  · dsimp only [testFunOfProfileCircle]
    simp only [ite_true, Pi.single_eq_same, one_mul, cosCircleDer_quarter]
    exact mul_ne_zero (ne_of_gt (chi_pos (T := T) (t := T / 2) ⟨by linarith, by linarith⟩))
      (neg_ne_zero.mpr (by positivity))

end

#print axioms eulerReynolds_limit
#print axioms weakEulerReynolds_zero
#print axioms exists_testFun_time
#print axioms exists_testFun_space
