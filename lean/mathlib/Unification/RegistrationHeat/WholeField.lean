import Unification.RegistrationHeat.Whole
import Unification.RegistrationHeat.LinkMetric
import Unification.RegistrationHeat.LinkCrofton
import Unification.Geometry.NormalJet

/-!
# The field equation, from the links' own count and the heat

**Given.** The links' count through each surface element over a four-dimensional chart (`LinkField`). It defines the metric. At
each point of a region there is a whole (`Whole`), a sequence of small balls, read in a view in whose units the links read the
standard count.

**Assumed** of each whole, in the limit of its cuts.
* `Whole.Links`: what leaves the links no longer crosses the ball's sphere.
* `Whole.Spent`: nothing is wasted. The heat the matter takes is what leaves the links, up to a vanishing share.

**Proved.** `field_equation_of_links`: the heat reads exactly one symmetric tensor field on the region, that field is conserved,
and `G + Λ g = 8πG T` with Newton's constant `1/(4ħη)`. No energy tensor is assumed. That there is one, which one it is, and
that it is conserved all come out. `T` is the energy the matter takes, frame by frame, as its own flow counts it.
`Whole.field_equation` is the same in any dimension from two up, with the metric and `Whole.Area` given.

**What the assumptions are worth.** None of them is weaker than what it replaces, except `Spent`, which is
weaker than a balance of heats (`Spent.spent_and_links_not_balanced`).
* `LinkField.metric_iff`: the links' count is a smooth Lorentzian metric in other words.
* `Whole.links_iff_area`: for that count, `Links` is `Whole.Area` in other words. What is gained is one object in place of two:
  the links that lose entanglement are the links whose count is the metric.
* `Whole.one_lambda_iff`: that one number `Λ` serves every point says exactly that what the heat reads is one symmetric and
  conserved field.
* `Slice.equal_radius`: that the ball has the same volume in every rest frame sets the number in Newton's constant and nothing
  else.

**Not shown.** That a sphere carries less by what the links lost, that nothing is wasted, and that one `Λ` serves every
point. Four dimensions and surfaces of two are put in. So this does not derive gravity: it says which few statements about
links and heat are the field equation.
-/

namespace Unification.Geometry.NormalJet.Slice

open MeasureTheory Filter Topology Matrix
open Unification.EntanglementEquilibrium (areaDeficitCoefficient)
open Unification.RegistrationCore Unification.RegistrationCore.LinkCone
open AreaMetricLorentz (biv)

noncomputable section

local notation "π" => Real.pi
local notation "η₄" => (Unification.Jacobson.minkowskiMatrix 4 : Matrix (Fin 4) (Fin 4) ℝ)

/-! ## The links through a small sphere -/

variable (X : Slice)

/-- The six components of the surface element at `x` with area vector `s`. If `u` and `v` span the element, then
`s = u × v` (`element_cross`). -/
def element (x : E3) (s : Fin 3 → ℝ) : Fin 6 → ℝ := ∑ i, s i • biv ((X.F x)ᵀ (i + 1)) ((X.F x)ᵀ (i + 2))

theorem element_cross (x : E3) (u v : Fin 3 → ℝ) : X.element x (u ⨯₃ v) = biv (X.F x *ᵥ u) (X.F x *ᵥ v) := by
  ext i
  fin_cases i <;> simp [element, biv, cross_apply, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- The entanglement through the sphere of radius `r`: the count `c`, added over its elements, `r² ω` in the direction `ω`. One
`c` serves the whole sphere, because in a unit view the links' count is the same everywhere (`LinkField.counts_area`). -/
def through (c : (Fin 6 → ℝ) → ℝ) (r : ℝ) : ℝ := ∫ ω, c (X.element (r • ω.1) (r ^ 2 • (ω.1 : Fin 3 → ℝ))) ∂dS

theorem gram_F (x : E3) (u v : Fin 3 → ℝ) :
    AreaMetricLorentz.gram η₄ (X.F x *ᵥ u) (X.F x *ᵥ v) = AreaMetric.gram (X.g x) u v := by
  have e : ∀ a b : Fin 3 → ℝ, (X.F x *ᵥ a) ⬝ᵥ η₄ *ᵥ (X.F x *ᵥ b) = a ⬝ᵥ X.g x *ᵥ b := fun a b => by
    rw [g, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]
  simp only [AreaMetricLorentz.gram, AreaMetric.gram, e]

/-- **The count gives `η` times the area**, on each element of a small sphere. `r² √(det g)` is the area of the element for
each unit of solid angle. -/
theorem count {η : ℝ} {c : (Fin 6 → ℝ) → ℝ} (hc : CountsArea η c) {r : ℝ} (hr : 0 < r) {ω : E3} (hω : ‖ω‖ = 1)
    (hd : 0 < (X.g (r • ω)).det) :
    c (X.element (r • ω) (r ^ 2 • (ω : Fin 3 → ℝ))) = η * (r ^ 2 * √(X.g (r • ω)).det) := by
  have hg : X.g (r • ω) *ᵥ (ω : Fin 3 → ℝ) = ω := by
    have := X.radial (r • ω)
    change X.g (r • ω) *ᵥ (r • (ω : Fin 3 → ℝ)) = r • (ω : Fin 3 → ℝ) at this
    rw [mulVec_smul] at this
    exact smul_right_injective _ hr.ne' this
  have h1 : (ω : Fin 3 → ℝ) ⬝ᵥ ω = 1 := by
    have := EuclideanSpace.real_norm_sq_eq ω
    rw [hω] at this
    simpa [dotProduct, sq] using this.symm
  obtain ⟨u, v, huv⟩ := LinkCrofton.cross_surj (r ^ 2 • (ω : Fin 3 → ℝ))
  have e : AreaMetricLorentz.gram η₄ (X.F (r • ω) *ᵥ u) (X.F (r • ω) *ᵥ v) = (r ^ 2) ^ 2 * (X.g (r • ω)).det := by
    have ha : adjugate (X.g (r • ω)) *ᵥ (ω : Fin 3 → ℝ) = (X.g (r • ω)).det • (ω : Fin 3 → ℝ) := by
      conv_lhs => rw [← hg, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
    rw [gram_F, AreaMetric.gram_eq_adjugate (X.g_symm _), huv, mulVec_smul, ha, smul_dotProduct, dotProduct_smul,
      dotProduct_smul, h1]
    simp only [smul_eq_mul]; ring
  rw [← huv, element_cross, hc, ← gram_eta, e, max_eq_left (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]

/-- What a small sphere carries is `η` times its area. -/
theorem through_eq {η : ℝ} {c : (Fin 6 → ℝ) → ℝ} (hc : CountsArea η c) :
    ∀ᶠ r in 𝓝[>] 0, X.through c r = η * (4 * π * r ^ 2 * X.mean r) := by
  obtain ⟨δ, hδ, hpos⟩ := Metric.eventually_nhds_iff.mp X.det_pos
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hδ)] with r h hn
  have h : 0 < r := h
  have e : X.through c r = η * (r ^ 2 * ∫ ω, √(X.g (r • ω.1)).det ∂dS) := by
    rw [through, ← integral_const_mul, ← integral_const_mul]
    refine congrArg _ (funext fun ω => X.count hc h (norm_eq_of_mem_sphere ω) (hpos ?_))
    rwa [dist_zero_right, norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg h.le]
  have := Real.pi_ne_zero
  rw [e, mean]; field_simp

/-- **The shortfall of a small sphere.** At equal volume the sphere carries less than the flat one, by `η` times half the
slice's scalar curvature for each unit of weight. -/
theorem shortfall {η : ℝ} {c : (Fin 6 → ℝ) → ℝ} (hc : CountsArea η c) {r ℓ : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[>] 0))
    (hℓ : ∀ n, 0 < ℓ n) (hV : ∀ᶠ n in atTop, X.vol (r n) = 4 * π * ℓ n ^ 3 / 3) :
    Tendsto (fun n => (η * (4 * π * ℓ n ^ 2) - X.through c (r n)) / areaDeficitCoefficient 4 (ℓ n)) atTop
      (𝓝 (η * (X.K.scal / 2))) := by
  have hπ := Real.pi_ne_zero
  refine ((equal_volume X.mean_lims.1 X.mean_lims.2 hr hℓ ?_).const_mul η).congr' ?_
  · filter_upwards [hr.eventually self_mem_nhdsWithin, hV] with n h hv
    rw [X.vol_eq h] at hv
    field_simp at hv; linarith
  · filter_upwards [hr.eventually (X.through_eq hc)] with n h
    rw [h]; ring

/-- **What equal volume is worth.** At equal radius the shortfall has the same form and is `5/3` times as large. So the choice
sets the number in Newton's constant and nothing else. -/
theorem equal_radius {η : ℝ} {c : (Fin 6 → ℝ) → ℝ} (hc : CountsArea η c) :
    Tendsto (fun r => (η * (4 * π * r ^ 2) - X.through c r) / areaDeficitCoefficient 4 r) (𝓝[>] 0)
      (𝓝 (5 / 3 * (η * (X.K.scal / 2)))) := by
  refine ((X.mean_lims.1.const_mul (-15 * η)).congr' ?_).trans_eq (by ring_nf)
  filter_upwards [X.through_eq hc, self_mem_nhdsWithin] with r h hr
  have : r ≠ 0 := ne_of_gt hr
  have := Real.pi_ne_zero
  rw [h, Unification.Geometry.SmallBall.areaDeficitCoefficient_four]
  field_simp
  ring

end

end Unification.Geometry.NormalJet.Slice

namespace Unification.RegistrationCore

open Filter Topology Matrix
open Unification.Geometry
open Unification.Geometry.NormalJet (Slice)
open Unification.Jacobson (minkowskiMatrix minkowskiMatrix_isSymm)
open Unification.EntanglementEquilibrium
open LinkCone (LinkField CountsArea)

noncomputable section

local notation "π" => Real.pi

namespace Whole

/-! ## One metric for every point -/

section Field

variable {d : ℕ} {s : Set (Vec d)} {m : Metric d} {ħ η : ℝ}
  {A M : Vec d → ℕ → Type*} [∀ p n, Fintype (A p n)] [∀ p n, DecidableEq (A p n)] [∀ p n, Fintype (M p n)]
  [∀ p n, DecidableEq (M p n)] {W : ∀ p, Whole d (A p) (M p)} {F : Vec d → Matrix (Fin d) (Fin d) ℝ}

theorem frame_symm {T : Tensor d} (hT : T.IsSymm) (p : Vec d) (P : Matrix (Fin d) (Fin d) ℝ) :
    (Pᵀ * atPoint p T * P).IsSymm := by
  have : (atPoint p T).IsSymm := Matrix.IsSymm.ext fun a b => congrArg (ev p) (hT.apply a b)
  rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, this.eq, Matrix.mul_assoc]

theorem einsteinTrace_symm (m : Metric d) : (Curvature.einsteinTrace m).IsSymm := Matrix.IsSymm.ext fun a b => by
  simp only [Curvature.einsteinTrace_eq, Unification.Geometry.einsteinTensor, (ricci_symmetric m).apply a b, m.symm b a]

/-- **The field equation, with no energy tensor assumed.** The heat reads one symmetric tensor field on `s` and no other,
that field is conserved, and `G + Λ g` is `8πG` times it. -/
theorem field_equation (hd : 2 ≤ d) (hħ : 0 < ħ) (hη : 0 < η) {Λ : ℝ}
    (hF : ∀ p ∈ s, (F p)ᵀ * atPoint p m.g * F p = minkowskiMatrix d)
    (area : ∀ p ∈ s, (W p).Area η ((F p)ᵀ * atPoint p (Curvature.einsteinTrace m) * F p) Λ)
    (spent : ∀ p ∈ s, (W p).Spent) :
    ∃ T : Tensor d, T.IsSymm ∧ (∀ b, divTensor m T b = 0) ∧
      (∀ p ∈ s, ∀ t, (W p).Reads ħ t ↔ t = (F p)ᵀ * atPoint p T * F p) ∧
      ∀ p ∈ s, ∀ a b, ev p (Curvature.einsteinTrace m a b) + Λ * ev p (m.g a b) = α ħ η * ev p (T a b) := by
  have hα := (α_pos hħ hη).ne'
  have hdiv : ∀ b, divTensor m (C (d := d) (α ħ η)⁻¹ • (Curvature.einsteinTrace m + C (d := d) Λ • m.g)) b = 0 := fun b => by
    have h := ConformalFRW.divTensor_mulC m (α ħ η)⁻¹ (Curvature.einsteinTrace m + C (d := d) Λ • m.g) b
    rw [ConformalFRW.divTensor_add, Curvature.einsteinTrace_divergence_zero, Unification.Geometry.div_scalar_metric,
      D_const, add_zero, mul_zero] at h
    exact h
  have hsymm : (Curvature.einsteinTrace m + C (d := d) Λ • m.g).IsSymm :=
    (einsteinTrace_symm m).add (Matrix.IsSymm.ext fun a b => by simp only [Matrix.smul_apply, m.symm b a])
  refine ⟨_, hsymm.smul _, hdiv, fun p hp t => ?_, fun p _ a b => ?_⟩
  · have e : atPoint p (C (d := d) (α ħ η)⁻¹ • (Curvature.einsteinTrace m + C (d := d) Λ • m.g)) =
        (α ħ η)⁻¹ • (atPoint p (Curvature.einsteinTrace m) + Λ • atPoint p m.g) := by
      ext a b
      simp only [atPoint, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, map_mul, map_add]; rfl
    rw [reads_iff hd hħ hη (frame_symm (einsteinTrace_symm m) p (F p)) (area p hp) (spent p hp), e,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hF p hp]
    exact ⟨fun h => by rw [h, inv_smul_smul₀ hα], fun h => by rw [h, smul_inv_smul₀ hα]⟩
  · simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, map_mul, map_add]
    change _ = α ħ η * ((α ħ η)⁻¹ * (_ + Λ * _))
    field_simp

/-- **What one `Λ` is worth.** Give each point its own number `Λ p`. On a connected open region the numbers agree exactly when
what the heat reads is one symmetric and conserved tensor field. So the one number stands for what would otherwise be assumed
of the matter's energy: that a tensor field gives it, and that this field is conserved. -/
theorem one_lambda_iff (hd : 2 ≤ d) (hħ : 0 < ħ) (hη : 0 < η) (hs : IsOpen s) (hconn : IsPreconnected s) {Λ : Vec d → ℝ}
    (hF : ∀ p ∈ s, IsUnit (F p) ∧ (F p)ᵀ * atPoint p m.g * F p = minkowskiMatrix d)
    (area : ∀ p ∈ s, (W p).Area η ((F p)ᵀ * atPoint p (Curvature.einsteinTrace m) * F p) (Λ p))
    (spent : ∀ p ∈ s, (W p).Spent) :
    (∃ T : Tensor d, T.IsSymm ∧ (∀ p ∈ s, (W p).Reads ħ ((F p)ᵀ * atPoint p T * F p)) ∧
      ∀ p ∈ s, ∀ b, ev p (divTensor m T b) = 0) ↔ ∃ Λ₀, ∀ p ∈ s, Λ p = Λ₀ := by
  refine ⟨fun ⟨T, hT, reads, hcons⟩ => ?_, fun ⟨Λ₀, h⟩ => ?_⟩
  · refine cosmologicalTerm_constant_on_chart_of_small_ball_limit_ofSecondBianchi hd hs hconn
      (m := m) (T := T) (α := α ħ η) (L := Λ) ⟨hT, fun p hp => ?_⟩ hcons
    have h := (reads_iff hd hħ hη (frame_symm (einsteinTrace_symm m) p (F p)) (area p hp) (spent p hp)).mp
      (reads p hp)
    refine ⟨F p, fun _ _ => Λ p, (hF p hp).1, (hF p hp).2, fun _ _ => tendsto_const_nhds, fun u hu => ?_⟩
    have e : (F p)ᵀ * atPoint p (Curvature.einsteinTrace m - C (d := d) (α ħ η) • T) * F p =
        (F p)ᵀ * atPoint p (Curvature.einsteinTrace m) * F p - α ħ η • ((F p)ᵀ * atPoint p T * F p) := by
      rw [show atPoint p (Curvature.einsteinTrace m - C (d := d) (α ħ η) • T) =
        atPoint p (Curvature.einsteinTrace m) - α ħ η • atPoint p T by ext a b; simp [atPoint],
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    simp only [e, quad_of_eq h hu, sub_self]
    exact tendsto_const_nhds
  · obtain ⟨T, hT, hdiv, hr, -⟩ := field_equation (W := W) hd hħ hη (fun p hp => (hF p hp).2)
      (fun p hp => h p hp ▸ area p hp) spent
    exact ⟨T, hT, fun p hp => (hr p hp _).mpr rfl, fun p _ b => by rw [hdiv b, map_zero]⟩

end Field

/-! ## What leaves the links no longer crosses the sphere -/

section Links

variable {A M : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)] [∀ n, Fintype (M n)]
  [∀ n, DecidableEq (M n)] (W : Whole 4 A M) {η Λ : ℝ} {G : Matrix (Fin 4) (Fin 4) ℝ} {c : (Fin 6 → ℝ) → ℝ}

/-- **Assumption 1, for the links' own count.** What leaves the links no longer crosses the ball's sphere. In the rest frame
`u`, `X` is a slice of space through the centre. Gauss's equation gives its scalar curvature there (`GaussPoint.gauss_scalar`),
and nothing else about it enters (`Slice.shortfall`). Cut `n` is its ball of volume `4πℓ³/3`, the same in every frame. What the
links lost, and what the count `c` gives for the ball's sphere, add up to what crosses the sphere of that volume where there is
no matter and the geometry has the one number `Λ`, to within an error that is small against the ball's weight. -/
def Links (η : ℝ) (G : Matrix (Fin 4) (Fin 4) ℝ) (c : (Fin 6 → ℝ) → ℝ) (Λ : ℝ) : Prop :=
  ∀ u, IsRestFrame u → ∃ (X : Slice) (r : ℕ → ℝ),
    X.K.scal = 2 * (u ⬝ᵥ (G *ᵥ u)) ∧ Tendsto r atTop (𝓝[>] 0) ∧ (∀ᶠ n in atTop, X.vol (r n) = 4 * π * (W n).ℓ ^ 3 / 3) ∧
      Tendsto (fun n => ((W n).linksLost u + X.through c (r n) - η * (4 * π * (W n).ℓ ^ 2 - Λ * W.w n)) / W.w n) atTop (𝓝 0)

variable {W}

/-- The errors of `Links` and of `Area` go to zero together, in one frame and for one choice of slice and radii. -/
theorem err_iff (hη : 0 < η) (hc : CountsArea η c) {X : Slice} {r : ℕ → ℝ} {u : Fin 4 → ℝ}
    (gauss : X.K.scal = 2 * (u ⬝ᵥ (G *ᵥ u))) (hr : Tendsto r atTop (𝓝[>] 0))
    (hV : ∀ᶠ n in atTop, X.vol (r n) = 4 * π * (W n).ℓ ^ 3 / 3) :
    Tendsto (fun n => ((W n).linksLost u + X.through c (r n) - η * (4 * π * (W n).ℓ ^ 2 - Λ * W.w n)) / W.w n) atTop (𝓝 0) ↔
      Tendsto (fun n => W.areaErr η G Λ n u) atTop (𝓝 0) := by
  have hη0 := hη.ne'
  have h1 := (X.shortfall hc hr (fun n => (W n).ℓ_pos) hV).sub_const (η * (u ⬝ᵥ (G *ᵥ u)))
  rw [gauss, mul_div_cancel_left₀ _ two_ne_zero, sub_self] at h1
  have e : ∀ n, ((W n).linksLost u + X.through c (r n) - η * (4 * π * (W n).ℓ ^ 2 - Λ * W.w n)) / W.w n =
      -η * W.areaErr η G Λ n u - ((η * (4 * π * (W n).ℓ ^ 2) - X.through c (r n)) /
        areaDeficitCoefficient 4 (W n).ℓ - η * (u ⬝ᵥ (G *ᵥ u))) := fun n => by
    have hw := (W.w_pos (by norm_num) n).ne'
    rw [areaErr, show areaDeficitCoefficient 4 (W n).ℓ = W.w n from rfl]
    field_simp
    ring
  simp only [e]
  refine ⟨fun h => ?_, fun h => by simpa using (h.const_mul (-η)).sub h1⟩
  simpa [hη0] using (h.add h1).const_mul (-η)⁻¹

/-- **The links' own count gives the area assumption.** -/
theorem area_of_links (hη : 0 < η) (hc : CountsArea η c) (links : W.Links η G c Λ) : W.Area η G Λ := fun u hu => by
  obtain ⟨X, r, gauss, hr, hV, h⟩ := links u hu
  exact (err_iff hη hc gauss hr hV).mp h

/-- **For the links' own count, `Links` is `Area` in other words**, once the balls shrink. -/
theorem links_iff_area (hη : 0 < η) (hc : CountsArea η c) (hℓ : Tendsto (fun n => (W n).ℓ) atTop (𝓝 0)) :
    W.Links η G c Λ ↔ W.Area η G Λ := by
  refine ⟨area_of_links hη hc, fun area u hu => ?_⟩
  have gauss : (Slice.round (u ⬝ᵥ (G *ᵥ u) / 3)).K.scal = 2 * (u ⬝ᵥ (G *ᵥ u)) :=
    (NormalJet.scal_constCurv _).trans (by ring)
  obtain ⟨r, hr, hV⟩ := (Slice.round (u ⬝ᵥ (G *ᵥ u) / 3)).exists_radii (fun n => (W n).ℓ_pos) hℓ
  exact ⟨_, r, gauss, hr, hV, (err_iff hη hc gauss hr hV).mpr (area u hu)⟩

end Links

end Whole

/-- **The field equation from the links' count and the heat.** The hypotheses, each with the numbered premise it states:

* `S`, the links' count through each surface element over a four-dimensional chart. Its clauses: links cross some element at
  every point (18); two views with different clocks (1, 6) leave no record in the count (a reading of 18); the count adds over
  the pieces of an element (no premise; a theorem for independent links, `CutEntropy.cut_entropy`); it varies smoothly (no
  premise).
* `links`: what leaves the links no longer crosses the ball's sphere. This extends 18 from a horizon to any small sphere. Two
  things in it are stated by no premise: the ball has the same volume in every rest frame, and one number `Λ` serves every
  point.
* `spent`: in the limit nothing is wasted: the heat the matter takes, less what leaves the links, is a vanishing share of the
  ball's weight (Landauer's floor reached; an asymptotic reading of 13). This is weaker than `Whole.Balanced`, which adds that
  the links stay near their own state (`Spent.balanced_iff_spent_and_linksNear`), and strictly so
  (`Spent.spent_and_links_not_balanced`).

Each whole is a sequence of balls (`Ball`): in each rest frame one reversible exchange between links and matter (0, 4, 13),
which start uncorrelated and in faithful states (no premise). They are finite because they are cuts (17). `view` is a choice
and not an assumption: every point has such a view (`LinkField.exists_frame`). `ħ` and `η` are units.

What comes out: the heat reads one symmetric tensor field and no other, that field is conserved, and it is the source of the
field equation of the metric that the links define. -/
theorem field_equation_of_links {U : Set (Vec 4)} (S : LinkField) {ħ η Λ : ℝ} (hħ : 0 < ħ) (hη : 0 < η)
    {A M : Vec 4 → ℕ → Type*} [∀ p n, Fintype (A p n)] [∀ p n, DecidableEq (A p n)] [∀ p n, Fintype (M p n)]
    [∀ p n, DecidableEq (M p n)] (W : ∀ p, Whole 4 (A p) (M p)) (F : Vec 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (view : ∀ p ∈ U, S.Frame η p (F p))
    (links : ∀ p ∈ U, (W p).Links η ((F p)ᵀ * atPoint p (Curvature.einsteinTrace (S.metric hη)) * F p)
      (S.ruleAt p (F p)) Λ)
    (spent : ∀ p ∈ U, (W p).Spent) :
    ∃ T : Tensor 4, T.IsSymm ∧ (∀ b, divTensor (S.metric hη) T b = 0) ∧
      (∀ p ∈ U, ∀ t, (W p).Reads ħ t ↔ t = (F p)ᵀ * atPoint p T * F p) ∧
      ∀ p ∈ U, ∀ a b, ev p (Curvature.einsteinTrace (S.metric hη) a b) + Λ * ev p ((S.metric hη).g a b) =
        8 * π * Unification.Jacobson.newtonG ħ η * ev p (T a b) :=
  Whole.field_equation (by norm_num) hħ hη (fun p hp => S.unit_frame hη (view p hp))
    (fun p hp => Whole.area_of_links hη (LinkField.counts_area (view p hp)) (links p hp)) spent

end

end Unification.RegistrationCore

#print axioms Unification.Geometry.NormalJet.Slice.shortfall
#print axioms Unification.Geometry.NormalJet.Slice.equal_radius
#print axioms Unification.RegistrationCore.Whole.field_equation
#print axioms Unification.RegistrationCore.Whole.one_lambda_iff
#print axioms Unification.RegistrationCore.Whole.links_iff_area
#print axioms Unification.RegistrationCore.field_equation_of_links
