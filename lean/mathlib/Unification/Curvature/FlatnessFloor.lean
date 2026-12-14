import Unification.Curvature
import Unification.EntanglementEquilibrium
import Unification.MeasuredSpacetime
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Finite-resolution flatness bounds and entanglement equilibrium with remainder

Final stage accompanying Stages 1–4 of `Bridges/LORENTZ_CURVATURE_PLAN.md` and
`turbulence-ninefourths/docs/FLATNESS_FLOOR.md`.

In the measurer's Unruh bath, erasing a uniform bit to a point mass has a Landauer
lower bound scaling as `ħ c / ℓ` (`Unification.MeasuredSpacetime.bit_cost_ge`).
This bound diverges as `ℓ → 0⁺` (`Unification.MeasuredSpacetime.bit_cost_tendsto_atTop`).
This file establishes three finite-resolution results in coordinates.

1. **Part (a) — Normal-coordinate metric remainder bounds.**
   - `RiemannNormalAt` extends `Geometry.NormalAt` with the second-order geodesic-ray
     condition `∂_{(k} Γ^a_{ij)}(p) = 0`.
   - `rnc_second_partial_metric` proves the exact normal-coordinate identity
     `∂_i ∂_j g_{ab}(p) = -(1/3) (R_{aibj}(p) + R_{ajbi}(p))`.
   - `rnc_metric_taylor_remainder` and `rnc_metric_dev_le_riemann_sq` prove explicit
     bounds on `|g_{ab}(x) - η_{ab}|` on a coordinate ball `‖x - p‖_∞ ≤ ℓ`, with all
     derivative hypotheses (`C²` Hessian bound or `C³` third-partial bound on the ball)
     stated explicitly.
   - `normalAt_alone_not_rnc_bound` gives a 1D flat counterexample (`riemann = 0`)
     showing that `NormalAt` alone is insufficient for `|g(x) - η| ≤ C |Riem| ℓ²`.

2. **Part (b) — Finite-resolution entanglement equilibrium with remainder kept.**
   - `symm_entry_bound_of_restFrame_bound` is a quantitative timelike lemma: if
     `|uᵀ M u| ≤ ε` on all future unit timelike rest frames (`d ≥ 2`), then every matrix
     entry satisfies `|M_{ab}| ≤ (1333 / 180) ε`.
   - `FiniteBallVariation` keeps explicit area and modular remainders `areaRemainder` and
     `modularRemainder` at fixed finite ball radius `ℓ > 0` without taking `ℓ → 0`.
   - `finite_ball_equilibrium_residual` and `finite_ball_einstein_entry_bound` keep those
     remainders on the right-hand side of the Einstein relation instead of dropping them.

3. **Part (c) — Energy-budget resolution floor and named trade-off input.**
   - `resolution_lower_bound_of_landauer_budget` bounds the resolution length `ℓ` from
     below by `ħ c ln 2 / (2π E_max) > 0` when the Landauer heat bound is within `E_max`.
   - `FlatnessTradeoffInput` assumes both the curvature error law `c₁ (ℓ / L)²`
     and the probe error law `c₂ (ℓ_P / ℓ)²`. Under these laws, the total modeled error
     has strictly positive global minimum
     `2 √(c₁ c₂) (ℓ_P / L)` attained at `ℓ_* = (c₂ / c₁)^(1/4) √(ℓ_P L)`.
-/

namespace Unification.Curvature.FlatnessFloor

open Unification.Geometry
open Unification.Jacobson (minkowskiMatrix minkowskiMatrix_isSymm basisVec
  symm_quad_two symm_quad_three basisVec_dotProduct_mulVec)
open Unification.EntanglementEquilibrium (IsRestFrame isRestFrame_time isRestFrame_boost
  isRestFrame_two_space areaDeficitCoefficient areaDeficitCoefficient_pos
  couplingConstant newtonG couplingConstant_eq_eight_pi_newtonG)
open Matrix Set
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## Section 1: Elementary 1D derivative and Taylor remainder bounds -/

/-- If `g 0 = 0`, `b 0 = 0`, and `|g' t| ≤ b' t` on `[0, 1]`, then `|g t| ≤ b t` on `[0, 1]`. -/
lemma abs_le_of_hasDerivAt_bound {g g' b b' : ℝ → ℝ}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt b (b' t) t)
    (hg0 : g 0 = 0) (hb0 : b 0 = 0)
    (hle : ∀ t ∈ Icc (0 : ℝ) 1, |g' t| ≤ b' t) :
    ∀ t ∈ Icc (0 : ℝ) 1, |g t| ≤ b t := by
  have hcont_g : ContinuousOn g (Icc 0 1) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hcont_b : ContinuousOn b (Icc 0 1) := fun t ht => (hb t ht).continuousAt.continuousWithinAt
  have hmono_u : MonotoneOn (fun t => b t - g t) (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => b' t - g' t) (convex_Icc 0 1)
      (hcont_b.sub hcont_g) ?_ ?_
    · intro t ht
      have hmem : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (by simpa [interior_Icc] using ht)
      exact ((hb t hmem).sub (hg t hmem)).hasDerivWithinAt
    · intro t ht
      have hmem : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (by simpa [interior_Icc] using ht)
      have h := hle t hmem
      linarith [(abs_le.mp h).2]
  have hmono_l : MonotoneOn (fun t => g t + b t) (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => g' t + b' t) (convex_Icc 0 1)
      (hcont_g.add hcont_b) ?_ ?_
    · intro t ht
      have hmem : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (by simpa [interior_Icc] using ht)
      exact ((hg t hmem).add (hb t hmem)).hasDerivWithinAt
    · intro t ht
      have hmem : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (by simpa [interior_Icc] using ht)
      have h := hle t hmem
      linarith [(abs_le.mp h).1]
  intro t ht
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hu := hmono_u h0mem ht ht.1
  have hl := hmono_l h0mem ht ht.1
  dsimp only at hu hl
  rw [hb0, hg0, sub_self] at hu
  rw [hg0, hb0, add_zero] at hl
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Second-order Taylor bound on `[0, 1]`: if `f' 0 = 0` and `|f'' t| ≤ M` on `[0, 1]`,
then `|f 1 - f 0| ≤ M / 2`. -/
lemma taylor_second_bound {f f' f'' : ℝ → ℝ} {M : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f' (f'' t) t)
    (h0 : f' 0 = 0)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, |f'' t| ≤ M) :
    |f 1 - f 0| ≤ M / 2 := by
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, |f' t| ≤ M * t := by
    refine abs_le_of_hasDerivAt_bound hf'
      (fun t _ => by
        simpa [mul_one] using (hasDerivAt_id t).const_mul M)
      h0 (by ring) hbound
  have h2 : ∀ t ∈ Icc (0 : ℝ) 1, |f t - f 0| ≤ (M / 2) * t ^ 2 := by
    refine abs_le_of_hasDerivAt_bound
      (fun t ht => by simpa using (hf t ht).sub_const (f 0))
      (fun t _ => by
        have hp : HasDerivAt (fun s : ℝ => (M / 2) * s ^ 2) ((M / 2) * (2 * t ^ (2 - 1))) t :=
          (hasDerivAt_pow 2 t).const_mul (M / 2)
        convert hp using 1
        ring)
      (by ring) (by ring) h1
  simpa using h2 1 ⟨zero_le_one, le_rfl⟩

/-- Third-order Taylor bound on `[0, 1]`: if `f' 0 = 0` and `|f''' t| ≤ M` on `[0, 1]`,
then `|f 1 - f 0 - (1 / 2) * f'' 0| ≤ M / 6`. -/
lemma taylor_third_bound {f f' f'' f''' : ℝ → ℝ} {M : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f' (f'' t) t)
    (hf'' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f'' (f''' t) t)
    (h0 : f' 0 = 0)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, |f''' t| ≤ M) :
    |f 1 - f 0 - (1 / 2 : ℝ) * f'' 0| ≤ M / 6 := by
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, |f'' t - f'' 0| ≤ M * t := by
    refine abs_le_of_hasDerivAt_bound
      (fun t ht => by simpa using (hf'' t ht).sub_const (f'' 0))
      (fun t _ => by simpa [mul_one] using (hasDerivAt_id t).const_mul M)
      (by ring) (by ring) hbound
  have h2 : ∀ t ∈ Icc (0 : ℝ) 1, |f' t - f'' 0 * t| ≤ (M / 2) * t ^ 2 := by
    refine abs_le_of_hasDerivAt_bound
      (fun t ht => by
        have hlin : HasDerivAt (fun s : ℝ => f'' 0 * s) (f'' 0) t := by
          simpa [mul_one] using (hasDerivAt_id t).const_mul (f'' 0)
        exact (hf' t ht).sub hlin)
      (fun t _ => by
        have hp : HasDerivAt (fun s : ℝ => (M / 2) * s ^ 2) ((M / 2) * (2 * t ^ (2 - 1))) t :=
          (hasDerivAt_pow 2 t).const_mul (M / 2)
        convert hp using 1
        ring)
      (by rw [h0]; ring) (by ring) h1
  have h3 : ∀ t ∈ Icc (0 : ℝ) 1, |f t - f 0 - (1 / 2 : ℝ) * f'' 0 * t ^ 2| ≤ (M / 6) * t ^ 3 := by
    refine abs_le_of_hasDerivAt_bound
      (fun t ht => by
        have hq : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * f'' 0 * s ^ 2) (f'' 0 * t) t := by
          have hp := (hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * f'' 0)
          convert hp using 1
          ring
        exact ((hf t ht).sub_const (f 0)).sub hq)
      (fun t _ => by
        have hp : HasDerivAt (fun s : ℝ => (M / 6) * s ^ 3) ((M / 6) * (3 * t ^ (3 - 1))) t :=
          (hasDerivAt_pow 3 t).const_mul (M / 6)
        convert hp using 1
        ring)
      (by ring) (by ring) h2
  simpa using h3 1 ⟨zero_le_one, le_rfl⟩

/-! ## Section 2: Smooth scalars restricted to coordinate rays -/

/-- Directional derivative of a smooth `Scalar d` along a coordinate ray `s ↦ p + s • v`. -/
lemma scalar_ray_hasDerivAt (f : Scalar d) (p v : Vec d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ev (p + s • v) f) (∑ i, v i * ev (p + t • v) (D i f)) t := by
  have hray : HasDerivAt (fun s : ℝ => p + s • v) v t := by
    have hsmul : HasDerivAt (fun s : ℝ => s • v) ((1 : ℝ) • v) t :=
      (hasDerivAt_id t).smul_const v
    simpa [one_smul] using hsmul.const_add p
  have hf : ContDiff ℝ ∞ f.val := f.property
  have hcomp := (hf.differentiable (by simp) (p + t • v)).hasFDerivAt.comp_hasDerivAt t hray
  have hval : (fderiv ℝ f.val (p + t • v)) v = ∑ i, v i * ev (p + t • v) (D i f) := by
    nth_rw 2 [pi_eq_sum_univ' v]
    simp [ev, D, smul_eq_mul]
  simpa [Function.comp_def, ev, hval] using hcomp

/-- Second derivative along a coordinate ray. -/
lemma scalar_ray_second_hasDerivAt (f : Scalar d) (p v : Vec d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∑ i, v i * ev (p + s • v) (D i f))
      (∑ i, ∑ j, v i * v j * ev (p + t • v) (D j (D i f))) t := by
  have hsum : HasDerivAt (fun s : ℝ => ∑ i : Fin d, v i * ev (p + s • v) (D i f))
      (∑ i : Fin d, v i * ∑ j : Fin d, v j * ev (p + t • v) (D j (D i f))) t :=
    HasDerivAt.fun_sum fun i _ => (scalar_ray_hasDerivAt (D i f) p v t).const_mul (v i)
  convert hsum using 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Third derivative along a coordinate ray. -/
lemma scalar_ray_third_hasDerivAt (f : Scalar d) (p v : Vec d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∑ i, ∑ j, v i * v j * ev (p + s • v) (D j (D i f)))
      (∑ i, ∑ j, ∑ k, v i * v j * v k * ev (p + t • v) (D k (D j (D i f)))) t := by
  have hsum : HasDerivAt
      (fun s : ℝ => ∑ i : Fin d, ∑ j : Fin d, v i * v j * ev (p + s • v) (D j (D i f)))
      (∑ i : Fin d, ∑ j : Fin d,
        (v i * v j) * ∑ k : Fin d, v k * ev (p + t • v) (D k (D j (D i f)))) t :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      (scalar_ray_hasDerivAt (D j (D i f)) p v t).const_mul (v i * v j)
  convert hsum using 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

/-! ## Section 3: Part (a) — Riemann normal coordinates and metric remainder bounds -/

/-- Second-order Riemann normal coordinates at `p`: extends `NormalAt` (`g(p) = η`,
`∂g(p) = 0`) with the radial-geodesic gauge condition `∂_{(k} Γ^a_{ij)}(p) = 0`. -/
structure RiemannNormalAt (m : Metric d) (p : Vec d) : Prop extends NormalAt m p where
  rnc_symm : ∀ a i j k,
    ev p (D k (gamma m a i j) + D i (gamma m a j k) + D j (gamma m a k i)) = 0

lemma firstKind_symm (m : Metric d) (a i j : Fin d) :
    firstKind m a i j = firstKind m a j i := by
  simp only [firstKind, m.symm i j, add_comm (D i _) (D j _)]

lemma firstKind_partial_normal {m : Metric d} {p : Vec d} (n : NormalAt m p) (k a i j : Fin d) :
    ev p (D k (firstKind m a i j)) = sign a * ev p (D k (gamma m a i j)) := by
  have h := congrArg (fun f => ev p (D k f)) (g_mul_gamma m a i j)
  simp only [map_sum, D_mul, map_add, map_mul, n.metric_at, n.dg_zero, gamma_zero n,
    zero_mul, mul_zero, zero_add, ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  exact h.symm

lemma covariantRiemann_at_normal {m : Metric d} {p : Vec d} (n : NormalAt m p) (a b c t : Fin d) :
    ev p (covariantRiemann m a b c t) =
      ev p (D c (firstKind m a t b)) - ev p (D t (firstKind m a c b)) := by
  have h := congrArg (ev p) (covariantRiemann_eq_firstKind m a b c t)
  simp only [map_sub, map_sum, map_mul, firstKind_zero n, sub_zero,
    mul_zero, Finset.sum_const_zero] at h
  exact h

/-- **Exact second partial derivative of the metric in Riemann normal coordinates.**
`∂_i ∂_j g_{ab}(p) = -(1/3) (R_{aibj}(p) + R_{ajbi}(p))`. -/
theorem rnc_second_partial_metric {m : Metric d} {p : Vec d} (rn : RiemannNormalAt m p)
    (a b i j : Fin d) :
    ev p (D i (D j (m.g a b))) =
      -(1 / 3 : ℝ) * (ev p (covariantRiemann m a i b j) + ev p (covariantRiemann m a j b i)) := by
  have hcyc : ∀ c u v w,
      ev p (D w (firstKind m c u v)) + ev p (D u (firstKind m c v w)) +
        ev p (D v (firstKind m c w u)) = 0 := by
    intro c u v w
    have h := rn.rnc_symm c u v w
    simp only [map_add] at h
    have h1 := firstKind_partial_normal rn.toNormalAt w c u v
    have h2 := firstKind_partial_normal rn.toNormalAt u c v w
    have h3 := firstKind_partial_normal rn.toNormalAt v c w u
    linear_combination sign c * h + h1 + h2 + h3
  have hriem (c u v w : Fin d) :
      ev p (covariantRiemann m c u w v) + ev p (covariantRiemann m c v w u) =
        3 * ev p (D w (firstKind m c u v)) := by
    rw [covariantRiemann_at_normal rn.toNormalAt c u w v,
        covariantRiemann_at_normal rn.toNormalAt c v w u,
        firstKind_symm m c v u, firstKind_symm m c w u, firstKind_symm m c w v]
    have hc := hcyc c u v w
    rw [firstKind_symm m c w u] at hc
    linarith
  have hR1 := hriem a i j b
  have hR2 := hriem b i j a
  have hsym1 : covariantRiemann m b i a j = covariantRiemann m a j b i := by
    calc covariantRiemann m b i a j
        = -covariantRiemann m i b a j := covariantRiemann_skew_first m b i a j
      _ = covariantRiemann m i b j a := by rw [covariantRiemann_skew_last m i b a j, neg_neg]
      _ = covariantRiemann m j a i b := covariantRiemann_pair_symm m i b j a
      _ = -covariantRiemann m a j i b := covariantRiemann_skew_first m j a i b
      _ = covariantRiemann m a j b i := by rw [covariantRiemann_skew_last m a j i b, neg_neg]
  have hsym2 : covariantRiemann m b j a i = covariantRiemann m a i b j := by
    calc covariantRiemann m b j a i
        = -covariantRiemann m j b a i := covariantRiemann_skew_first m b j a i
      _ = covariantRiemann m j b i a := by rw [covariantRiemann_skew_last m j b a i, neg_neg]
      _ = covariantRiemann m i a j b := covariantRiemann_pair_symm m j b i a
      _ = -covariantRiemann m a i j b := covariantRiemann_skew_first m i a j b
      _ = covariantRiemann m a i b j := by rw [covariantRiemann_skew_last m a i j b, neg_neg]
  rw [hsym1, hsym2] at hR2
  have hdg_ij : ev p (D i (D j (m.g a b))) =
      ev p (D i (firstKind m a j b)) + ev p (D i (firstKind m b j a)) := by
    rw [← firstKind_add_swap m a b j, map_add, map_add]
  have hdg_ji : ev p (D j (D i (m.g a b))) =
      ev p (D j (firstKind m a i b)) + ev p (D j (firstKind m b i a)) := by
    rw [← firstKind_add_swap m a b i, map_add, map_add]
  have hcomm : ev p (D i (D j (m.g a b))) = ev p (D j (D i (m.g a b))) := by
    rw [D_comm i j (m.g a b)]
  have hca := hcyc a i j b
  have hcb := hcyc b i j a
  rw [firstKind_symm m a b i] at hca
  rw [firstKind_symm m b a i] at hcb
  linarith

/-- **Part (a), `C²` form.** Under `NormalAt m p` and a uniform bound `M₂` on the
second partial derivatives `∂_j ∂_i g_{ab}` along the segment from `p` to `x`
with `‖x - p‖_∞ ≤ ℓ`, the metric deviates from Minkowski by at most `(d² / 2) M₂ ℓ²`. -/
theorem metric_dev_le_of_normalAt_hessian {m : Metric d} {p x : Vec d}
    (n : NormalAt m p) (a b : Fin d) {ℓ M₂ : ℝ} (hℓ : 0 ≤ ℓ)
    (hx : ∀ i, |x i - p i| ≤ ℓ)
    (hhess : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j,
      |ev (p + t • (x - p)) (D j (D i (m.g a b)))| ≤ M₂) :
    |ev x (m.g a b) - minkowskiMatrix d a b| ≤ ((d : ℝ) ^ 2 / 2) * M₂ * ℓ ^ 2 := by
  let v : Vec d := x - p
  have hpv : p + (1 : ℝ) • v = x := by simp [v]
  have h0 : p + (0 : ℝ) • v = p := by simp
  have hmeta : ev p (m.g a b) = minkowskiMatrix d a b := by
    rw [n.metric_at a b]
    by_cases hab : a = b <;> simp [minkowskiMatrix, sign, hab]
  have hf1 : (∑ i : Fin d, v i * ev (p + (0 : ℝ) • v) (D i (m.g a b))) = 0 := by
    simp [n.dg_zero]
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      |∑ i : Fin d, ∑ j : Fin d, v i * v j * ev (p + t • v) (D j (D i (m.g a b)))| ≤
        (d : ℝ) ^ 2 * M₂ * ℓ ^ 2 := by
    intro t ht
    calc |∑ i : Fin d, ∑ j : Fin d, v i * v j * ev (p + t • v) (D j (D i (m.g a b)))|
        ≤ ∑ i : Fin d, |∑ j : Fin d, v i * v j * ev (p + t • v) (D j (D i (m.g a b)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, |v i * v j * ev (p + t • v) (D j (D i (m.g a b)))| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, M₂ * ℓ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul]
          have hi : |v i| ≤ ℓ := hx i
          have hj : |v j| ≤ ℓ := hx j
          have hh : |ev (p + t • v) (D j (D i (m.g a b)))| ≤ M₂ := hhess t ht i j
          have hprod : |v i| * |v j| ≤ ℓ * ℓ :=
            mul_le_mul hi hj (abs_nonneg _) hℓ
          calc |v i| * |v j| * |ev (p + t • v) (D j (D i (m.g a b)))|
              ≤ (ℓ * ℓ) * M₂ := mul_le_mul hprod hh (abs_nonneg _) (mul_nonneg hℓ hℓ)
            _ = M₂ * ℓ ^ 2 := by ring
      _ = (d : ℝ) ^ 2 * M₂ * ℓ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have ht := taylor_second_bound
    (f := fun s => ev (p + s • v) (m.g a b))
    (f' := fun s => ∑ i, v i * ev (p + s • v) (D i (m.g a b)))
    (f'' := fun s => ∑ i, ∑ j, v i * v j * ev (p + s • v) (D j (D i (m.g a b))))
    (M := (d : ℝ) ^ 2 * M₂ * ℓ ^ 2)
    (fun t _ => scalar_ray_hasDerivAt (m.g a b) p v t)
    (fun t _ => scalar_ray_second_hasDerivAt (m.g a b) p v t)
    hf1 hbound
  rw [hpv, h0, hmeta] at ht
  linarith

/-- **Part (a), exact quadratic RNC expansion with `O(ℓ³)` remainder.**
In Riemann normal coordinates at `p`, with third partial derivatives of `g_{ab}` bounded
by `M₃` on the segment `[p, x]` (`‖x - p‖_∞ ≤ ℓ`):
`|g_{ab}(x) - η_{ab} + (1/3) ∑_{i,j} R_{aibj}(p) (x_i - p_i)(x_j - p_j)| ≤ (d³ / 6) M₃ ℓ³`. -/
theorem rnc_metric_taylor_remainder {m : Metric d} {p x : Vec d}
    (rn : RiemannNormalAt m p) (a b : Fin d) {ℓ M₃ : ℝ} (hℓ : 0 ≤ ℓ)
    (hx : ∀ i, |x i - p i| ≤ ℓ)
    (hthird : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j k,
      |ev (p + t • (x - p)) (D k (D j (D i (m.g a b))))| ≤ M₃) :
    |ev x (m.g a b) - minkowskiMatrix d a b +
      (1 / 3 : ℝ) * ∑ i, ∑ j, ev p (covariantRiemann m a i b j) * (x i - p i) * (x j - p j)| ≤
      ((d : ℝ) ^ 3 / 6) * M₃ * ℓ ^ 3 := by
  let v : Vec d := x - p
  have hpv : p + (1 : ℝ) • v = x := by simp [v]
  have h0 : p + (0 : ℝ) • v = p := by simp
  have hmeta : ev p (m.g a b) = minkowskiMatrix d a b := by
    rw [rn.metric_at a b]
    by_cases hab : a = b <;> simp [minkowskiMatrix, sign, hab]
  have hf1 : (∑ i : Fin d, v i * ev (p + (0 : ℝ) • v) (D i (m.g a b))) = 0 := by
    simp [rn.dg_zero]
  have hf2 :
      (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
        v i * v j * ev p (D j (D i (m.g a b)))) =
      -(1 / 3 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        ev p (covariantRiemann m a i b j) * v i * v j := by
    have hrew :
        (∑ i : Fin d, ∑ j : Fin d, v i * v j * ev p (D j (D i (m.g a b)))) =
        -(1 / 3 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
          v i * v j * ev p (covariantRiemann m a j b i)) +
        -(1 / 3 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
          v i * v j * ev p (covariantRiemann m a i b j)) := by
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [rnc_second_partial_metric rn a b j i]
      ring
    have hswap :
        (∑ i : Fin d, ∑ j : Fin d, v i * v j * ev p (covariantRiemann m a j b i)) =
        ∑ i : Fin d, ∑ j : Fin d, v i * v j * ev p (covariantRiemann m a i b j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hrew, hswap]
    have hord :
        (∑ i : Fin d, ∑ j : Fin d, v i * v j * ev p (covariantRiemann m a i b j)) =
        ∑ i : Fin d, ∑ j : Fin d, ev p (covariantRiemann m a i b j) * v i * v j := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hord]
    ring
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      |∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
        v i * v j * v k * ev (p + t • v) (D k (D j (D i (m.g a b))))| ≤
        (d : ℝ) ^ 3 * M₃ * ℓ ^ 3 := by
    intro t ht
    calc |∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
            v i * v j * v k * ev (p + t • v) (D k (D j (D i (m.g a b))))|
        ≤ ∑ i : Fin d, |∑ j : Fin d, ∑ k : Fin d,
            v i * v j * v k * ev (p + t • v) (D k (D j (D i (m.g a b))))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, |∑ k : Fin d,
            v i * v j * v k * ev (p + t • v) (D k (D j (D i (m.g a b))))| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
            |v i * v j * v k * ev (p + t • v) (D k (D j (D i (m.g a b))))| :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, ∑ _k : Fin d, M₃ * ℓ ^ 3 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_mul, abs_mul]
          have hi : |v i| ≤ ℓ := hx i
          have hj : |v j| ≤ ℓ := hx j
          have hk : |v k| ≤ ℓ := hx k
          have hh := hthird t ht i j k
          have h12 : |v i| * |v j| ≤ ℓ * ℓ := mul_le_mul hi hj (abs_nonneg _) hℓ
          have h123 : |v i| * |v j| * |v k| ≤ ℓ * ℓ * ℓ :=
            mul_le_mul h12 hk (abs_nonneg _) (mul_nonneg hℓ hℓ)
          calc |v i| * |v j| * |v k| * |ev (p + t • v) (D k (D j (D i (m.g a b))))|
              ≤ (ℓ * ℓ * ℓ) * M₃ :=
                mul_le_mul h123 hh (abs_nonneg _) (mul_nonneg (mul_nonneg hℓ hℓ) hℓ)
            _ = M₃ * ℓ ^ 3 := by ring
      _ = (d : ℝ) ^ 3 * M₃ * ℓ ^ 3 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have ht := taylor_third_bound
    (f := fun s => ev (p + s • v) (m.g a b))
    (f' := fun s => ∑ i, v i * ev (p + s • v) (D i (m.g a b)))
    (f'' := fun s => ∑ i, ∑ j, v i * v j * ev (p + s • v) (D j (D i (m.g a b))))
    (f''' := fun s => ∑ i, ∑ j, ∑ k, v i * v j * v k * ev (p + s • v) (D k (D j (D i (m.g a b)))))
    (M := (d : ℝ) ^ 3 * M₃ * ℓ ^ 3)
    (fun t _ => scalar_ray_hasDerivAt (m.g a b) p v t)
    (fun t _ => scalar_ray_second_hasDerivAt (m.g a b) p v t)
    (fun t _ => scalar_ray_third_hasDerivAt (m.g a b) p v t)
    hf1 hbound
  rw [hpv, h0, hmeta, hf2] at ht
  have heq :
      ev x (m.g a b) - minkowskiMatrix d a b -
        -(1 / 3 : ℝ) * ∑ i, ∑ j, ev p (covariantRiemann m a i b j) * v i * v j =
      ev x (m.g a b) - minkowskiMatrix d a b +
        (1 / 3 : ℝ) * ∑ i, ∑ j, ev p (covariantRiemann m a i b j) * (x i - p i) * (x j - p j) := by
    simp [v]
  rw [heq] at ht
  linarith

/-- **Part (a), main curvature remainder bound.**
In Riemann normal coordinates at `p`, with pointwise curvature bound `|R_{aibj}(p)| ≤ R_max`
and third-partial bound `|∂_k ∂_j ∂_i g_{ab}| ≤ M₃` along the segment `[p, x]` (`‖x - p‖_∞ ≤ ℓ`):
`|g_{ab}(x) - η_{ab}| ≤ (d² / 3) R_max ℓ² + (d³ / 6) M₃ ℓ³`. -/
theorem rnc_metric_dev_le_riemann_add_cubic {m : Metric d} {p x : Vec d}
    (rn : RiemannNormalAt m p) (a b : Fin d) {ℓ R_max M₃ : ℝ}
    (hℓ : 0 ≤ ℓ) (hR : 0 ≤ R_max)
    (hx : ∀ i, |x i - p i| ≤ ℓ)
    (hriem : ∀ i j, |ev p (covariantRiemann m a i b j)| ≤ R_max)
    (hthird : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j k,
      |ev (p + t • (x - p)) (D k (D j (D i (m.g a b))))| ≤ M₃) :
    |ev x (m.g a b) - minkowskiMatrix d a b| ≤
      ((d : ℝ) ^ 2 / 3) * R_max * ℓ ^ 2 + ((d : ℝ) ^ 3 / 6) * M₃ * ℓ ^ 3 := by
  have hrem := rnc_metric_taylor_remainder rn a b hℓ hx hthird
  set Q : ℝ := (1 / 3 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
    ev p (covariantRiemann m a i b j) * (x i - p i) * (x j - p j)
  have hQ : |Q| ≤ ((d : ℝ) ^ 2 / 3) * R_max * ℓ ^ 2 := by
    unfold Q
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    have hsum :
        |∑ i : Fin d, ∑ j : Fin d,
          ev p (covariantRiemann m a i b j) * (x i - p i) * (x j - p j)| ≤
        (d : ℝ) ^ 2 * R_max * ℓ ^ 2 := by
      calc |∑ i : Fin d, ∑ j : Fin d,
              ev p (covariantRiemann m a i b j) * (x i - p i) * (x j - p j)|
          ≤ ∑ i : Fin d, |∑ j : Fin d,
              ev p (covariantRiemann m a i b j) * (x i - p i) * (x j - p j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin d, ∑ j : Fin d,
              |ev p (covariantRiemann m a i b j) * (x i - p i) * (x j - p j)| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, R_max * ℓ ^ 2 := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_mul]
            have h1 := mul_le_mul (hriem i j) (hx i) (abs_nonneg _) hR
            have h2 := mul_le_mul h1 (hx j) (abs_nonneg _) (mul_nonneg hR hℓ)
            linarith [show R_max * ℓ * ℓ = R_max * ℓ ^ 2 by ring]
        _ = (d : ℝ) ^ 2 * R_max * ℓ ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    linarith
  have htri : |ev x (m.g a b) - minkowskiMatrix d a b| ≤
      |ev x (m.g a b) - minkowskiMatrix d a b + Q| + |Q| := by
    have h := abs_add_le (ev x (m.g a b) - minkowskiMatrix d a b + Q) (-Q)
    simpa [abs_neg] using h
  linarith

/-- **Part (a), pure `C · |Riem| · ℓ²` bound inside the curvature-variation radius.**
When the third-derivative variation across the ball is controlled by the curvature scale
(`d · M₃ · ℓ ≤ α · R_max`), the metric deviates from Minkowski by at most
`(d² (2 + α) / 6) · R_max · ℓ²`. -/
theorem rnc_metric_dev_le_riemann_sq {m : Metric d} {p x : Vec d}
    (rn : RiemannNormalAt m p) (a b : Fin d) {ℓ R_max M₃ α : ℝ}
    (hℓ : 0 ≤ ℓ) (hR : 0 ≤ R_max)
    (hx : ∀ i, |x i - p i| ≤ ℓ)
    (hriem : ∀ i j, |ev p (covariantRiemann m a i b j)| ≤ R_max)
    (hthird : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j k,
      |ev (p + t • (x - p)) (D k (D j (D i (m.g a b))))| ≤ M₃)
    (hscale : (d : ℝ) * M₃ * ℓ ≤ α * R_max) :
    |ev x (m.g a b) - minkowskiMatrix d a b| ≤
      ((d : ℝ) ^ 2 * (2 + α) / 6) * R_max * ℓ ^ 2 := by
  have hbase := rnc_metric_dev_le_riemann_add_cubic rn a b hℓ hR hx hriem hthird
  have hmul : ((d : ℝ) ^ 2 / 6 * ℓ ^ 2) * ((d : ℝ) * M₃ * ℓ) ≤
      ((d : ℝ) ^ 2 / 6 * ℓ ^ 2) * (α * R_max) :=
    mul_le_mul_of_nonneg_left hscale (by positivity)
  linarith

/-- **Counterexample: `NormalAt` alone does NOT imply `|g(x) - η| ≤ C |Riem| ℓ²`.**
In 1D, the warped flat metric `g₀₀(x) = -(1 + x²)` is smooth, nondegenerate, satisfies
`NormalAt` at `0`, and has identically vanishing Riemann tensor (`R = 0`), yet deviates
from Minkowski by `ℓ² > 0` at `x = ℓ`. -/
theorem normalAt_alone_not_rnc_bound :
    ∃ (m : Metric 1), NormalAt m 0 ∧
      (∀ a b c t, riemann m a b c t = 0) ∧
      ∀ ℓ : ℝ, 0 < ℓ →
        |ev (fun _ => ℓ) (m.g 0 0) - minkowskiMatrix 1 0 0| = ℓ ^ 2 := by
  let gfn : Vec 1 → Matrix (Fin 1) (Fin 1) ℝ :=
    fun p _ _ => -(1 + (p 0) ^ 2)
  have hsmooth : ∀ a b : Fin 1, ContDiff ℝ ∞ (fun p : Vec 1 => gfn p a b) := by
    intro a b
    have hcoord : ContDiff ℝ ∞ (fun p : Vec 1 => p 0) :=
      contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0
    exact (contDiff_const.add (hcoord.pow 2)).neg
  have hsymm : ∀ p : Vec 1, (gfn p).IsSymm := fun p => by
    ext i j
    fin_cases i; fin_cases j; rfl
  have hdet : ∀ p : Vec 1, (gfn p).det ≠ 0 := by
    intro p
    rw [Matrix.det_fin_one]
    dsimp only [gfn]
    have hpos : (0 : ℝ) < 1 + (p 0) ^ 2 := by positivity
    linarith
  let m : Metric 1 := Metric.ofComponents gfn hsmooth hsymm hdet
  refine ⟨m, ?_, ?_, ?_⟩
  · constructor
    · intro a e
      fin_cases a; fin_cases e
      change -(1 + ((0 : Vec 1) 0) ^ 2) = if (0 : Fin 1) = 0 then sign (0 : Fin 1) else 0
      simp [sign]
    · intro i a b
      fin_cases i; fin_cases a; fin_cases b
      have hproj : HasFDerivAt (fun p : Vec 1 => p 0)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) (0 : Fin 1))
          (0 : Vec 1) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) (0 : Fin 1)).hasFDerivAt
      have h1d : HasDerivAt (fun s : ℝ => -(1 + s ^ 2)) 0 0 := by
        simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_add (1 : ℝ)).fun_neg
      have hcomp := h1d.comp_hasFDerivAt (0 : Vec 1) hproj
      have hderiv : HasFDerivAt (fun p : Vec 1 => -(1 + (p 0) ^ 2))
          (0 : Vec 1 →L[ℝ] ℝ) (0 : Vec 1) := by
        simpa [Function.comp_def] using hcomp
      change fderiv ℝ (fun p : Vec 1 => -(1 + (p 0) ^ 2)) 0 (Pi.single 0 1) = 0
      rw [hderiv.fderiv]
      simp
  · intro a b c t
    fin_cases a; fin_cases b; fin_cases c; fin_cases t
    have hskew := riemann_skew m 0 0 0 0
    apply Subtype.ext
    funext p
    have hp := congrArg (ev p) hskew
    simp only [map_neg] at hp
    change ev p (riemann m 0 0 0 0) = 0
    linarith
  · intro ℓ hℓ
    have hmink : minkowskiMatrix 1 0 0 = -1 := by simp [minkowskiMatrix]
    change |-(1 + ℓ ^ 2) - minkowskiMatrix 1 0 0| = ℓ ^ 2
    rw [hmink]
    have hval : -(1 + ℓ ^ 2) - (-1) = -(ℓ ^ 2) := by ring
    rw [hval, abs_neg, abs_of_nonneg (by positivity)]

/-! ## Section 4: Part (b) — Quantitative timelike lemma and finite-resolution equilibrium -/

/-- **Quantitative timelike lemma.**
If a symmetric `d × d` matrix `M` (`d ≥ 2`) satisfies `|uᵀ M u| ≤ ε` for every future
unit timelike rest frame `u`, then every matrix entry satisfies `|M_{ij}| ≤ (1333 / 180) ε`.
Uses the same rational probes (`e₀`, `(5/4) e₀ ± (3/4) eᵢ`, `3 e₀ + 2 eᵢ + 2 eⱼ`) as
`Unification.EntanglementEquilibrium.symm_eq_zero_of_restFrame_vanish`. -/
theorem symm_entry_bound_of_restFrame_bound {d : ℕ} (hd : 2 ≤ d)
    (M : Matrix (Fin d) (Fin d) ℝ) (hSymm : M.IsSymm) {ε : ℝ} (hε : 0 ≤ ε)
    (hRest : ∀ u : Fin d → ℝ, IsRestFrame u → |u ⬝ᵥ (M *ᵥ u)| ≤ ε) :
    ∀ i j : Fin d, |M i j| ≤ (1333 / 180 : ℝ) * ε := by
  let z : Fin d := ⟨0, by omega⟩
  have hMzz : |M z z| ≤ ε := by
    have h0 := hRest _ (isRestFrame_time hd)
    rw [basisVec_dotProduct_mulVec] at h0
    simpa [z] using h0
  have hdiag : ∀ i : Fin d, i.val ≠ 0 →
      |M i i| ≤ (41 / 9 : ℝ) * ε ∧ |M z i| ≤ (8 / 15 : ℝ) * ε := by
    intro i hi
    have hpos := hRest _ (isRestFrame_boost hd i hi ((3 : ℝ) / 4) (by ring))
    have hneg := hRest _ (isRestFrame_boost hd i hi (-((3 : ℝ) / 4)) (by ring))
    rw [symm_quad_two hSymm ((5 : ℝ) / 4) ((3 : ℝ) / 4) z i] at hpos
    rw [symm_quad_two hSymm ((5 : ℝ) / 4) (-((3 : ℝ) / 4)) z i] at hneg
    have ⟨hp1, hp2⟩ := abs_le.mp hpos
    have ⟨hn1, hn2⟩ := abs_le.mp hneg
    have ⟨hz1, hz2⟩ := abs_le.mp hMzz
    constructor
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hspatial_off : ∀ i j : Fin d, i.val ≠ 0 → j.val ≠ 0 → i ≠ j →
      |M i j| ≤ (1333 / 180 : ℝ) * ε := by
    intro i j hi hj hij
    have hpy := hRest _ (isRestFrame_two_space hd i j hi hj hij)
    rw [symm_quad_three hSymm 3 2 2 z i j] at hpy
    have ⟨hpy1, hpy2⟩ := abs_le.mp hpy
    have ⟨hz1, hz2⟩ := abs_le.mp hMzz
    have ⟨hii1, hii2⟩ := abs_le.mp (hdiag i hi).1
    have ⟨hzi1, hzi2⟩ := abs_le.mp (hdiag i hi).2
    have ⟨hjj1, hjj2⟩ := abs_le.mp (hdiag j hj).1
    have ⟨hzj1, hzj2⟩ := abs_le.mp (hdiag j hj).2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  intro i j
  by_cases hi : i.val = 0
  · have hiz : i = z := Fin.ext hi
    subst hiz
    by_cases hj : j.val = 0
    · have hjz : j = z := Fin.ext hj
      subst hjz
      linarith
    · linarith [(hdiag j hj).2]
  · by_cases hj : j.val = 0
    · have hjz : j = z := Fin.ext hj
      subst hjz
      have hsym : M i z = M z i := congrFun (congrFun hSymm.eq z) i
      rw [hsym]
      linarith [(hdiag i hi).2]
    · by_cases hij : i = j
      · subst hij
        linarith [(hdiag i hi).1]
      · exact hspatial_off i j hi hj hij

/-- Entanglement variation of a small geodesic ball at **fixed finite radius `ℓ > 0`**,
retaining explicit finite-scale remainders `areaRemainder` and `modularRemainder`
instead of dropping them in an `ℓ → 0` limit. -/
structure FiniteBallVariation (d : ℕ) where
  einstein : Matrix (Fin d) (Fin d) ℝ
  stress : Matrix (Fin d) (Fin d) ℝ
  einstein_symm : einstein.IsSymm
  stress_symm : stress.IsSymm
  η : ℝ
  η_pos : 0 < η
  ħ : ℝ
  ħ_pos : 0 < ħ
  ℓ : ℝ
  ℓ_pos : 0 < ℓ
  referenceCurvature : ℝ
  X : ℝ
  /-- Finite-ball geometric remainder `ρ_A(ℓ, u)` in the area deficit (kept, not dropped). -/
  areaRemainder : (Fin d → ℝ) → ℝ
  /-- Finite-ball matter/modular/probe remainder `ρ_K(ℓ, u)` in `δ⟨K⟩` (kept, not dropped). -/
  modularRemainder : (Fin d → ℝ) → ℝ
  deltaA : (Fin d → ℝ) → ℝ
  deltaS_area : (Fin d → ℝ) → ℝ
  deltaK : (Fin d → ℝ) → ℝ
  deltaS_matter : (Fin d → ℝ) → ℝ
  area_entropy : ∀ u, IsRestFrame u → deltaS_area u = η * deltaA u
  /-- Area deficit at radius `ℓ` with remainder `areaRemainder` kept. -/
  area_deficit : ∀ u, IsRestFrame u →
    deltaA u = -areaDeficitCoefficient d ℓ *
      (u ⬝ᵥ ((einstein + referenceCurvature • minkowskiMatrix d) *ᵥ u) + areaRemainder u)
  /-- Modular Hamiltonian at radius `ℓ` with remainder `modularRemainder` kept. -/
  modular_hamiltonian : ∀ u, IsRestFrame u →
    deltaK u = areaDeficitCoefficient d ℓ *
      (u ⬝ᵥ (stress *ᵥ u) + X + modularRemainder u)
  matter_entropy : ∀ u, IsRestFrame u →
    deltaS_matter u = (2 * Real.pi / ħ) * deltaK u

/-- The Einstein residual tensor `G + (λ + 8π G_N X) η - 8π G_N T` for a finite-radius ball. -/
def FiniteBallVariation.einsteinResidual (B : FiniteBallVariation d) : Matrix (Fin d) (Fin d) ℝ :=
  B.einstein +
    (B.referenceCurvature + 8 * Real.pi * newtonG B.ħ B.η * B.X) • minkowskiMatrix d -
    (8 * Real.pi * newtonG B.ħ B.η) • B.stress

theorem FiniteBallVariation.einsteinResidual_isSymm (B : FiniteBallVariation d) :
    B.einsteinResidual.IsSymm := by
  unfold einsteinResidual
  rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_smul, B.einstein_symm.eq, (minkowskiMatrix_isSymm d).eq, B.stress_symm.eq]

/-- **Part (b), exact finite-scale equilibrium relation with remainder kept.**
At fixed finite radius `ℓ > 0`, `δS_area + δS_matter = 0` in rest frame `u` holds if and
only if the Einstein residual quadratic form equals the net finite-scale remainder
`8π G_N · areaRemainder_K - areaRemainder_A`. No `ℓ → 0` limit is taken. -/
theorem finite_ball_equilibrium_residual (hd : 2 ≤ d) (B : FiniteBallVariation d)
    (u : Fin d → ℝ) (hu : IsRestFrame u) :
    (B.deltaS_area u + B.deltaS_matter u = 0) ↔
      u ⬝ᵥ (B.einsteinResidual *ᵥ u) =
        (8 * Real.pi * newtonG B.ħ B.η) * B.modularRemainder u - B.areaRemainder u := by
  rw [B.area_entropy u hu, B.matter_entropy u hu, B.area_deficit u hu, B.modular_hamiltonian u hu]
  set P := areaDeficitCoefficient d B.ℓ
  have hP : P ≠ 0 := (areaDeficitCoefficient_pos hd B.ℓ_pos).ne'
  have hη : B.η ≠ 0 := ne_of_gt B.η_pos
  have hħ : B.ħ ≠ 0 := ne_of_gt B.ħ_pos
  set β : ℝ := 8 * Real.pi * newtonG B.ħ B.η
  have hβ : B.η * β = 2 * Real.pi / B.ħ := by
    have h1 : β = Unification.Jacobson.couplingConstant B.ħ B.η :=
      (couplingConstant_eq_eight_pi_newtonG B.ħ B.η).symm
    rw [h1]
    unfold Unification.Jacobson.couplingConstant
    field_simp [hη, hħ]
  have hquad :
      u ⬝ᵥ (B.einsteinResidual *ᵥ u) =
        u ⬝ᵥ ((B.einstein + B.referenceCurvature • minkowskiMatrix d) *ᵥ u) -
          β * (u ⬝ᵥ (B.stress *ᵥ u) + B.X) := by
    unfold FiniteBallVariation.einsteinResidual
    have hG : u ⬝ᵥ (minkowskiMatrix d *ᵥ u) = -1 := hu.1
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_add, dotProduct_smul, smul_eq_mul, hG]
    ring
  rw [hquad]
  set Guu := u ⬝ᵥ ((B.einstein + B.referenceCurvature • minkowskiMatrix d) *ᵥ u)
  set Tuu := u ⬝ᵥ (B.stress *ᵥ u)
  constructor
  · intro hsum
    have hfac :
        (P * B.η) * (-(Guu + B.areaRemainder u) + β * (Tuu + B.X + B.modularRemainder u)) = 0 := by
      have hring :
          (P * B.η) * (-(Guu + B.areaRemainder u) + β * (Tuu + B.X + B.modularRemainder u)) =
            B.η * (-P * (Guu + B.areaRemainder u)) +
              (B.η * β) * (P * (Tuu + B.X + B.modularRemainder u)) := by ring
      rw [hring, hβ]
      exact hsum
    have hzero := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hP hη)
    linarith
  · intro hres
    have hring :
        B.η * (-P * (Guu + B.areaRemainder u)) +
          (2 * Real.pi / B.ħ) * (P * (Tuu + B.X + B.modularRemainder u)) =
          (P * B.η) * (-(Guu + B.areaRemainder u) + β * (Tuu + B.X + B.modularRemainder u)) := by
      rw [← hβ]
      ring
    rw [hring]
    have hzero : -(Guu + B.areaRemainder u) + β * (Tuu + B.X + B.modularRemainder u) = 0 := by
      linarith
    rw [hzero, mul_zero]

/-- **Part (b), componentwise Einstein equation at finite resolution `ℓ`.**
If entanglement equilibrium holds at radius `ℓ` across all rest frames and the net
finite-scale remainder is bounded by `ε`, every component of the Einstein residual
`G + (λ + 8π G_N X) η - 8π G_N T` is bounded by `(1333 / 180) ε`. -/
theorem finite_ball_einstein_entry_bound (hd : 2 ≤ d) (B : FiniteBallVariation d)
    (hEq : ∀ u, IsRestFrame u → B.deltaS_area u + B.deltaS_matter u = 0)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hrem : ∀ u, IsRestFrame u →
      |(8 * Real.pi * newtonG B.ħ B.η) * B.modularRemainder u - B.areaRemainder u| ≤ ε) :
    ∀ a b : Fin d, |B.einsteinResidual a b| ≤ (1333 / 180 : ℝ) * ε := by
  refine symm_entry_bound_of_restFrame_bound hd B.einsteinResidual B.einsteinResidual_isSymm hε ?_
  intro u hu
  rw [(finite_ball_equilibrium_residual hd B u hu).mp (hEq u hu)]
  exact hrem u hu

/-- Stationarity in every rest frame and vanishing remainders give the exact Einstein equation. -/
theorem finite_ball_zero_remainder_recovers_exact (hd : 2 ≤ d) (B : FiniteBallVariation d)
    (hEq : ∀ u, IsRestFrame u → B.deltaS_area u + B.deltaS_matter u = 0)
    (hA : ∀ u, IsRestFrame u → B.areaRemainder u = 0)
    (hK : ∀ u, IsRestFrame u → B.modularRemainder u = 0) :
    B.einstein +
        (B.referenceCurvature + 8 * Real.pi * newtonG B.ħ B.η * B.X) • minkowskiMatrix d =
      (8 * Real.pi * newtonG B.ħ B.η) • B.stress := by
  have hbound := finite_ball_einstein_entry_bound hd B hEq le_rfl fun u hu => by
    simp [hA u hu, hK u hu]
  have hzero : B.einsteinResidual = 0 := by
    ext a b
    have h := hbound a b
    simp only [mul_zero, abs_nonpos_iff] at h
    exact h
  exact sub_eq_zero.mp hzero

/-! ## Section 5: Part (c) — Energy-budget floor and explicit named trade-off input -/

/-- If a positive budget `E_max` covers the Landauer heat bound `ħ c ln 2 / (2π ℓ)`,
the resolution length satisfies `ℓ ≥ ħ c ln 2 / (2π E_max) > 0`.
`Unification.MeasuredSpacetime.bit_cost_ge` supplies the heat bound for erasure of a
uniform bit to a point mass in the measurer's bath. -/
theorem resolution_lower_bound_of_landauer_budget {c ħ ℓ E_max : ℝ}
    (hc : 0 < c) (hħ : 0 < ħ) (hℓ : 0 < ℓ) (hE : 0 < E_max)
    (hbudget : ħ * c * Real.log 2 / (2 * Real.pi * ℓ) ≤ E_max) :
    ħ * c * Real.log 2 / (2 * Real.pi * E_max) ≤ ℓ ∧
      0 < ħ * c * Real.log 2 / (2 * Real.pi * E_max) := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden1 : 0 < 2 * Real.pi * ℓ := by positivity
  have hden2 : 0 < 2 * Real.pi * E_max := by positivity
  have hmul : ħ * c * Real.log 2 ≤ E_max * (2 * Real.pi * ℓ) :=
    (div_le_iff₀ hden1).mp hbudget
  constructor
  · rw [div_le_iff₀ hden2]
    linarith
  · positivity

/-- **Input for the modeled flatness trade-off.**
The curvature and probe error laws are both model assumptions. The RNC theorem
`rnc_metric_dev_le_riemann_sq` gives an upper bound on the metric deviation.
See `turbulence-ninefourths/docs/FLATNESS_FLOOR.md` for the physical motivation. -/
structure FlatnessTradeoffInput where
  /-- Background curvature length scale `L > 0` (`L⁻² ~ |Riem|`). -/
  L : ℝ
  L_pos : 0 < L
  /-- Named UV/Planck length input `ℓ_P > 0`. -/
  ℓ_P : ℝ
  ℓ_P_pos : 0 < ℓ_P
  /-- Dimensionless coefficient of the assumed curvature error law `c₁ (ℓ / L)²`. -/
  c₁ : ℝ
  c₁_pos : 0 < c₁
  /-- Dimensionless coefficient of the named UV/probe input `c₂ (ℓ_P / ℓ)²`. -/
  c₂ : ℝ
  c₂_pos : 0 < c₂
  /-- Modeled curvature error at scale `ℓ`. -/
  curvError : ℝ → ℝ
  curvError_eq : ∀ ℓ, 0 < ℓ → curvError ℓ = c₁ * (ℓ / L) ^ 2
  /-- Modeled probe back-reaction error at scale `ℓ`. -/
  probeError : ℝ → ℝ
  probeError_eq : ∀ ℓ, 0 < ℓ → probeError ℓ = c₂ * (ℓ_P / ℓ) ^ 2

/-- Total flatness error `curvError ℓ + probeError ℓ` at resolution `ℓ`. -/
def FlatnessTradeoffInput.totalError (F : FlatnessTradeoffInput) (ℓ : ℝ) : ℝ :=
  F.curvError ℓ + F.probeError ℓ

/-- Optimal resolution scale `ℓ_* = (c₂ / c₁)^(1/4) √(ℓ_P L)` for the two assumed error laws. -/
def FlatnessTradeoffInput.optimalScale (F : FlatnessTradeoffInput) : ℝ :=
  Real.sqrt (Real.sqrt (F.c₂ / F.c₁)) * Real.sqrt (F.ℓ_P * F.L)

theorem FlatnessTradeoffInput.optimalScale_pos (F : FlatnessTradeoffInput) :
    0 < F.optimalScale := by
  unfold optimalScale
  have h1 : 0 < F.c₂ / F.c₁ := div_pos F.c₂_pos F.c₁_pos
  have h2 : 0 < F.ℓ_P * F.L := mul_pos F.ℓ_P_pos F.L_pos
  exact mul_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h1)) (Real.sqrt_pos.mpr h2)

/-- For every `ℓ > 0`, the total error under the two assumed error laws is bounded below by
the strictly positive floor `2 √(c₁ c₂) (ℓ_P / L)`. -/
theorem FlatnessTradeoffInput.tradeoff_lower_bound (F : FlatnessTradeoffInput)
    {ℓ : ℝ} (hℓ : 0 < ℓ) :
    2 * Real.sqrt (F.c₁ * F.c₂) * (F.ℓ_P / F.L) ≤ F.totalError ℓ ∧
      0 < 2 * Real.sqrt (F.c₁ * F.c₂) * (F.ℓ_P / F.L) := by
  have htot : F.totalError ℓ = F.c₁ * (ℓ / F.L) ^ 2 + F.c₂ * (F.ℓ_P / ℓ) ^ 2 := by
    rw [totalError, F.curvError_eq ℓ hℓ, F.probeError_eq ℓ hℓ]
  rw [htot]
  have ha : 0 ≤ F.c₁ := le_of_lt F.c₁_pos
  have hb : 0 ≤ F.c₂ := le_of_lt F.c₂_pos
  have hsq : 0 ≤ (Real.sqrt F.c₁ * (ℓ / F.L) - Real.sqrt F.c₂ * (F.ℓ_P / ℓ)) ^ 2 :=
    sq_nonneg _
  have hexp :
      (Real.sqrt F.c₁ * (ℓ / F.L) - Real.sqrt F.c₂ * (F.ℓ_P / ℓ)) ^ 2 =
        F.c₁ * (ℓ / F.L) ^ 2 + F.c₂ * (F.ℓ_P / ℓ) ^ 2 -
          2 * Real.sqrt (F.c₁ * F.c₂) * (F.ℓ_P / F.L) := by
    have hmul : Real.sqrt F.c₁ * Real.sqrt F.c₂ = Real.sqrt (F.c₁ * F.c₂) :=
      (Real.sqrt_mul ha F.c₂).symm
    have h1 : (Real.sqrt F.c₁) ^ 2 = F.c₁ := Real.sq_sqrt ha
    have h2 : (Real.sqrt F.c₂) ^ 2 = F.c₂ := Real.sq_sqrt hb
    have hcancel : (ℓ / F.L) * (F.ℓ_P / ℓ) = F.ℓ_P / F.L := by
      field_simp [hℓ.ne', F.L_pos.ne']
    calc (Real.sqrt F.c₁ * (ℓ / F.L) - Real.sqrt F.c₂ * (F.ℓ_P / ℓ)) ^ 2
        = (Real.sqrt F.c₁) ^ 2 * (ℓ / F.L) ^ 2 + (Real.sqrt F.c₂) ^ 2 * (F.ℓ_P / ℓ) ^ 2 -
            2 * (Real.sqrt F.c₁ * Real.sqrt F.c₂) * ((ℓ / F.L) * (F.ℓ_P / ℓ)) := by ring
      _ = F.c₁ * (ℓ / F.L) ^ 2 + F.c₂ * (F.ℓ_P / ℓ) ^ 2 -
            2 * Real.sqrt (F.c₁ * F.c₂) * (F.ℓ_P / F.L) := by rw [h1, h2, hmul, hcancel]
  constructor
  · linarith
  · have hpos : 0 < Real.sqrt (F.c₁ * F.c₂) := Real.sqrt_pos.mpr (mul_pos F.c₁_pos F.c₂_pos)
    have hrat : 0 < F.ℓ_P / F.L := div_pos F.ℓ_P_pos F.L_pos
    positivity

/-- **Attainment at the geometric-mean scale.** The minimum `2 √(c₁ c₂) (ℓ_P / L)` is
attained at `ℓ_* = (c₂ / c₁)^(1/4) √(ℓ_P L)`. -/
theorem FlatnessTradeoffInput.tradeoff_attained (F : FlatnessTradeoffInput) :
    F.totalError F.optimalScale = 2 * Real.sqrt (F.c₁ * F.c₂) * (F.ℓ_P / F.L) := by
  have hℓ : 0 < F.optimalScale := F.optimalScale_pos
  rw [totalError, F.curvError_eq F.optimalScale hℓ, F.probeError_eq F.optimalScale hℓ]
  have hsq_opt : F.optimalScale ^ 2 = Real.sqrt (F.c₂ / F.c₁) * (F.ℓ_P * F.L) := by
    unfold optimalScale
    rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (le_of_lt (mul_pos F.ℓ_P_pos F.L_pos))]
  have hterm1 : F.c₁ * (F.optimalScale / F.L) ^ 2 = Real.sqrt (F.c₁ * F.c₂) * (F.ℓ_P / F.L) := by
    rw [div_pow, hsq_opt]
    have hsqrt : F.c₁ * Real.sqrt (F.c₂ / F.c₁) = Real.sqrt (F.c₁ * F.c₂) := by
      rw [Real.sqrt_div (le_of_lt F.c₂_pos)]
      have hc1 : Real.sqrt F.c₁ ≠ 0 := (Real.sqrt_pos.mpr F.c₁_pos).ne'
      have hsq1 : Real.sqrt F.c₁ ^ 2 = F.c₁ := Real.sq_sqrt (le_of_lt F.c₁_pos)
      rw [Real.sqrt_mul (le_of_lt F.c₁_pos)]
      field_simp [hc1]
      rw [hsq1]
      ring
    have hL : F.L ≠ 0 := F.L_pos.ne'
    calc F.c₁ * (Real.sqrt (F.c₂ / F.c₁) * (F.ℓ_P * F.L) / F.L ^ 2)
        = (F.c₁ * Real.sqrt (F.c₂ / F.c₁)) * (F.ℓ_P / F.L) := by field_simp [hL]
      _ = Real.sqrt (F.c₁ * F.c₂) * (F.ℓ_P / F.L) := by rw [hsqrt]
  have hterm2 : F.c₂ * (F.ℓ_P / F.optimalScale) ^ 2 = Real.sqrt (F.c₁ * F.c₂) * (F.ℓ_P / F.L) := by
    rw [div_pow, hsq_opt]
    have hsqrt : F.c₂ / Real.sqrt (F.c₂ / F.c₁) = Real.sqrt (F.c₁ * F.c₂) := by
      rw [Real.sqrt_div (le_of_lt F.c₂_pos)]
      have hc1 : Real.sqrt F.c₁ ≠ 0 := (Real.sqrt_pos.mpr F.c₁_pos).ne'
      have hc2 : Real.sqrt F.c₂ ≠ 0 := (Real.sqrt_pos.mpr F.c₂_pos).ne'
      have hsq2 : Real.sqrt F.c₂ ^ 2 = F.c₂ := Real.sq_sqrt (le_of_lt F.c₂_pos)
      rw [Real.sqrt_mul (le_of_lt F.c₁_pos)]
      field_simp [hc1, hc2]
      rw [hsq2]
    have hL : F.L ≠ 0 := F.L_pos.ne'
    have hP : F.ℓ_P ≠ 0 := F.ℓ_P_pos.ne'
    have hsr : Real.sqrt (F.c₂ / F.c₁) ≠ 0 :=
      (Real.sqrt_pos.mpr (div_pos F.c₂_pos F.c₁_pos)).ne'
    calc F.c₂ * (F.ℓ_P ^ 2 / (Real.sqrt (F.c₂ / F.c₁) * (F.ℓ_P * F.L)))
        = (F.c₂ / Real.sqrt (F.c₂ / F.c₁)) * (F.ℓ_P / F.L) := by field_simp [hL, hP, hsr]
      _ = Real.sqrt (F.c₁ * F.c₂) * (F.ℓ_P / F.L) := by rw [hsqrt]
  rw [hterm1, hterm2]
  ring

/-- Unit-coefficient specialization (`c₁ = c₂ = 1`): `(ℓ / L)² + (ℓ_P / ℓ)²` is minimised
at the geometric mean `ℓ_* = √(ℓ_P L)` with minimum value `2 ℓ_P / L`. -/
theorem tradeoff_unit_optimal (F : FlatnessTradeoffInput) (h1 : F.c₁ = 1) (h2 : F.c₂ = 1) :
    F.optimalScale = Real.sqrt (F.ℓ_P * F.L) ∧
      F.totalError (Real.sqrt (F.ℓ_P * F.L)) = 2 * (F.ℓ_P / F.L) := by
  have hopt : F.optimalScale = Real.sqrt (F.ℓ_P * F.L) := by
    simp [FlatnessTradeoffInput.optimalScale, h1, h2]
  refine ⟨hopt, ?_⟩
  rw [← hopt, F.tradeoff_attained, h1, h2]
  simp

end
end Unification.Curvature.FlatnessFloor

#print axioms Unification.Curvature.FlatnessFloor.rnc_second_partial_metric
#print axioms Unification.Curvature.FlatnessFloor.metric_dev_le_of_normalAt_hessian
#print axioms Unification.Curvature.FlatnessFloor.rnc_metric_taylor_remainder
#print axioms Unification.Curvature.FlatnessFloor.rnc_metric_dev_le_riemann_add_cubic
#print axioms Unification.Curvature.FlatnessFloor.rnc_metric_dev_le_riemann_sq
#print axioms Unification.Curvature.FlatnessFloor.normalAt_alone_not_rnc_bound
#print axioms Unification.Curvature.FlatnessFloor.symm_entry_bound_of_restFrame_bound
#print axioms Unification.Curvature.FlatnessFloor.finite_ball_equilibrium_residual
#print axioms Unification.Curvature.FlatnessFloor.finite_ball_einstein_entry_bound
#print axioms Unification.Curvature.FlatnessFloor.finite_ball_zero_remainder_recovers_exact
#print axioms Unification.Curvature.FlatnessFloor.resolution_lower_bound_of_landauer_budget
#print axioms Unification.Curvature.FlatnessFloor.FlatnessTradeoffInput.tradeoff_lower_bound
#print axioms Unification.Curvature.FlatnessFloor.FlatnessTradeoffInput.tradeoff_attained
#print axioms Unification.Curvature.FlatnessFloor.tradeoff_unit_optimal
