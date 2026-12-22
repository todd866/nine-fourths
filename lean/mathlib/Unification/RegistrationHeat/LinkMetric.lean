import Unification.RegistrationHeat.LinkCone

/-!
# The metric the links define

**Given.** At each point of a chart, the entanglement that the links carry through each surface element (`LinkField`).
No metric, no cone and no set of views.

**Assumed** of the links: the five clauses of `LinkField`. At each point the count adds over pieces, is continuous, is
positive for some element, and records nothing of two views with different clocks. Where links cross an element, the count
changes smoothly from point to point. It adds because the entanglement through a cut is a sum over the links that are cut,
if the links are independent (`CutEntropy.cut_entropy`). Links along finitely many directions have no such count
(`LinkCrofton.finite_measure_links_not_metric`), so `s` is a limit of cuts.

**Proved.** `LinkField.exists_metric`, `LinkField.metric_unique`: exactly one smooth Lorentzian metric has areas that
the links count, `η` for each unit of area. So `η` is a choice of the unit of area, and the links carry the same
entanglement per area at every point by definition.

**What this is worth.** `LinkField.metric_iff`: any Lorentzian metric is the metric of some links. So "links with the five
clauses" and "a Lorentzian metric" are one assumption in two languages, and the links put no condition on the metric. It is
of use only where the links counted here are the ones that a whole counts through its spheres: `field_equation_of_links` in
`WholeField.lean`.

**Not shown.** Why links record nothing of a view. Four dimensions, and surfaces of two, are put in, and the chart is all
of `ℝ⁴`, as for every metric in this library.
-/

namespace Unification.RegistrationCore.LinkCone

open Matrix Filter Topology
open scoped ContDiff
open Unification.Jacobson (minkowskiMatrix)
open Unification.Geometry
open AreaMetricLorentz LinkMetricField

noncomputable section

/-! ## Smooth areas make a smooth metric -/

/-- For a Lorentzian form a vector in a spacelike element is spacelike. -/
theorem pos_of_spacelike {g : Matrix (Fin 4) (Fin 4) ℝ} (hg : IsLorentzian g) {u v : Fin 4 → ℝ}
    (h : 0 < AreaMetricLorentz.gram g u v) : 0 < u ⬝ᵥ g *ᵥ u := by
  obtain ⟨P, -, rfl⟩ := hg
  rw [gram_congr, gram_eta] at h
  rw [form_congr]
  exact not_le.1 fun h' => by linarith [out_of_space (y := P *ᵥ v) h']

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → Matrix (Fin 4) (Fin 4) ℝ} {p : E}

/-- A form that varies smoothly at every vector near one varies smoothly at all. -/
theorem smooth_quad (hG : ∀ q, (G q).IsSymm) {a : Fin 4 → ℝ} (h : ∀ᶠ v in 𝓝 a, ContDiffAt ℝ ∞ (fun q => v ⬝ᵥ G q *ᵥ v) p)
    (v w : Fin 4 → ℝ) : ContDiffAt ℝ ∞ (fun q => v ⬝ᵥ G q *ᵥ w) p := by
  have diag : ∀ w, ContDiffAt ℝ ∞ (fun q => w ⬝ᵥ G q *ᵥ w) p := fun w => by
    have ht : ∀ σ : ℝ, Tendsto (fun ε : ℝ => a + (σ * ε) • w) (𝓝[≠] 0) (𝓝 a) := fun σ => by
      have : Continuous fun ε : ℝ => a + (σ * ε) • w := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨ε, ⟨h1, h2⟩, h0⟩ := ((((ht 1).eventually h).and ((ht (-1)).eventually h)).and self_mem_nhdsWithin).exists
    have h0 : ε ≠ 0 := h0
    refine (((h1.add h2).sub (h.self_of_nhds.const_smul (2 : ℝ))).div_const (2 * ε ^ 2)).congr_of_eventuallyEq
      (.of_forall fun q => ?_)
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      form_symm (hG q) w a]
    field_simp; ring
  refine (((diag (v + w)).sub (diag (v - w))).div_const 4).congr_of_eventuallyEq (.of_forall fun q => ?_)
  simp only [mulVec_add, mulVec_sub, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct, form_symm (hG q) w v]
  ring

/-- **The areas fix the metric smoothly.** -/
theorem smooth_of_areas (hG : ∀ q, IsLorentzian (G q))
    (hs : ∀ u v, 0 < AreaMetricLorentz.gram (G p) u v → ContDiffAt ℝ ∞ (fun q => AreaMetricLorentz.gram (G q) u v) p)
    (v w : Fin 4 → ℝ) : ContDiffAt ℝ ∞ (fun q => v ⬝ᵥ G q *ᵥ w) p := by
  have symm : ∀ q u v, v ⬝ᵥ G q *ᵥ u = u ⬝ᵥ G q *ᵥ v := fun q u v => form_symm (lorentz_symm (hG q)) v u
  -- the squared areas through `a` are a form in the other side
  have mix : ∀ a b, 0 < AreaMetricLorentz.gram (G p) a b → ∀ v w, ContDiffAt ℝ ∞ (fun q =>
      a ⬝ᵥ G q *ᵥ a * (v ⬝ᵥ G q *ᵥ w) - a ⬝ᵥ G q *ᵥ v * (a ⬝ᵥ G q *ᵥ w)) p := fun a b hab v w => by
    have e : ∀ q v w, v ⬝ᵥ ((a ⬝ᵥ G q *ᵥ a) • G q - vecMulVec (G q *ᵥ a) (G q *ᵥ a)) *ᵥ w =
        a ⬝ᵥ G q *ᵥ a * (v ⬝ᵥ G q *ᵥ w) - a ⬝ᵥ G q *ᵥ v * (a ⬝ᵥ G q *ᵥ w) := fun q v w => by
      rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul, vecMulVec_mulVec, dotProduct_smul,
        dotProduct_comm (G q *ᵥ a) w, symm q a w, symm q a v]
      simp
    simp only [← e]
    refine smooth_quad (fun q => ?_) (a := b) ?_ v w
    · rw [IsSymm, transpose_sub, transpose_smul, (lorentz_symm (hG q)).eq, transpose_vecMulVec]
    · filter_upwards [(((gram_continuous (G p)).comp (f := fun v => (a, v)) (by fun_prop)).tendsto b).eventually
        (lt_mem_nhds hab)] with v hv
      refine (hs a v hv).congr_of_eventuallyEq (.of_forall fun q => ?_)
      simp only [e, AreaMetricLorentz.gram]; ring
  obtain ⟨P, hP, hGp⟩ := hG p
  refine smooth_quad (fun q => lorentz_symm (hG q)) (a := P⁻¹ *ᵥ e 1) ?_ v w
  have near : ∀ᶠ a in 𝓝 (P⁻¹ *ᵥ e 1), 0 < a ⬝ᵥ G p *ᵥ a := by
    refine ((by fun_prop : Continuous fun a : Fin 4 → ℝ => a ⬝ᵥ G p *ᵥ a).tendsto _).eventually (lt_mem_nhds ?_)
    rw [hGp, form_congr, onto hP, form4]; simp
  filter_upwards [near] with a ha
  -- two more directions of a space that holds `a`
  obtain ⟨b, c, hb, hc, ab, ac, bc⟩ : ∃ b c : Fin 4 → ℝ, 0 < b ⬝ᵥ G p *ᵥ b ∧ 0 < c ⬝ᵥ G p *ᵥ c ∧ a ⬝ᵥ G p *ᵥ b = 0 ∧
      a ⬝ᵥ G p *ᵥ c = 0 ∧ b ⬝ᵥ G p *ᵥ c = 0 := by
    rw [hGp, form_congr, form4] at ha
    set x := P *ᵥ a
    obtain ⟨w1, w2, w3, hw, hw1⟩ := across (x 1) (x 2) (x 3)
    refine ⟨P⁻¹ *ᵥ ![0, w1, w2, w3], P⁻¹ *ᵥ ![0, w2 * x 3 - w3 * x 2, w3 * x 1 - w1 * x 3, w1 * x 2 - w2 * x 1], ?_⟩
    simp only [hGp, form_congr, onto hP, form4, Matrix.cons_val]
    refine ⟨by linarith, ?_, by linarith, by ring, by ring⟩
    nlinarith [sq_nonneg (x 0), congrArg (· ^ 2) hw, mul_self_nonneg (x 1 * w1 + x 2 * w2 + x 3 * w3)]
  have h1 := mix a b (by rw [AreaMetricLorentz.gram, ab]; nlinarith [mul_pos ha hb])
  have h2 := mix b a (by rw [AreaMetricLorentz.gram, symm p a b, ab]; nlinarith [mul_pos ha hb])
  have h3 := mix c a (by rw [AreaMetricLorentz.gram, symm p a c, ac]; nlinarith [mul_pos ha hc])
  have pos : ∀ q, 0 < a ⬝ᵥ G q *ᵥ a * (b ⬝ᵥ G q *ᵥ b) - a ⬝ᵥ G q *ᵥ b * (a ⬝ᵥ G q *ᵥ b) → 0 < a ⬝ᵥ G q *ᵥ a :=
    fun q h => pos_of_spacelike (hG q) (v := b) (by rwa [AreaMetricLorentz.gram, sq])
  obtain ⟨B, hB⟩ : ∃ B : E → (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ, ∀ q u v, u ⬝ᵥ G q *ᵥ v = B q u v := ⟨_, fun _ _ _ => rfl⟩
  simp only [hB] at ha hb hc ab ac bc h1 h2 h3 pos symm ⊢
  -- `U`, `V` and `W` are the entries `aa`, `bb` and `ab` times the volume of `a`, `b`, `c`
  have hU := ((h1 b b).mul (h1 c c)).sub ((h1 b c).pow 2)
  have hV := ((h2 a a).mul (h2 c c)).sub ((h2 a c).pow 2)
  have hW := ((h2 a c).mul (h1 b c)).add ((h3 a b).mul (h1 b b))
  obtain ⟨X, D, hX, hD, hX0, hD0, h⟩ : ∃ X D : E → ℝ, ContDiffAt ℝ ∞ X p ∧ ContDiffAt ℝ ∞ D p ∧ X p ≠ 0 ∧ D p ≠ 0 ∧
      ∀ q, B q a a ^ 2 * D q = X q := by
    refine ⟨_, _, (hU.pow 2).mul (h1 b b), (hU.mul hV).sub (hW.pow 2), ?_, ?_, fun q => ?_⟩
    · simp [ab, ac, bc, ha.ne', hb.ne', hc.ne']
    · simp [symm p a b, symm p a c, ab, ac, bc, ha.ne', hb.ne', hc.ne']
    · simp only [symm q a b, symm q a c, symm q b c]; ring
  refine ((hX.div hD hD0).sqrt (div_ne_zero hX0 hD0)).congr_of_eventuallyEq ?_
  filter_upwards [(h1 b b).continuousAt.eventually (lt_mem_nhds (show (0 : ℝ) < _ by simp [ab, ha, hb])),
    hD.continuousAt.eventually_ne hD0] with q hq hq'
  rw [Pi.div_apply, ← h q, mul_div_cancel_right₀ _ hq', Real.sqrt_sq (pos q hq).le]

end Smooth

/-! ## The links over a chart -/

/-- **The count in a unit view**: `η` for each unit of area of an element that lies in space, and nothing through any other.
For the links' own count this is a theorem (`LinkField.counts_area`). -/
def CountsArea (η : ℝ) (c : (Fin 6 → ℝ) → ℝ) : Prop :=
  ∀ x y, c (biv x y) = η * √(max (spacePart (biv x y) - clockPart (biv x y)) 0)

/-- **The links over a chart.** `s p b` is the entanglement they carry through the surface element `b` at the point `p`.
No metric, no cone, no speed and no set of views is given. -/
structure LinkField where
  s : Vec 4 → (Fin 6 → ℝ) → ℝ
  /-- The count adds over the pieces of an element. No numbered premise; a theorem for independent links. -/
  adds : ∀ p u v, ∀ a b : ℝ, 0 < a → 0 < b → s p ((a + b) • biv u v) = s p (a • biv u v) + s p (b • biv u v)
  /-- It changes continuously with the element. No numbered premise. -/
  cont : ∀ p, Continuous fun q : (Fin 4 → ℝ) × (Fin 4 → ℝ) => s p (biv q.1 q.2)
  /-- Where links cross, it changes smoothly with the point. No numbered premise. -/
  smooth : ∀ p u v, 0 < s p (biv u v) → ContDiffAt ℝ ∞ (fun q => s q (biv u v)) p
  /-- Links cross some element: premise 18, space is exchange. -/
  some : ∀ p, ∃ u v, 0 < s p (biv u v)
  /-- They record nothing of two views with different clocks: premises 1 and 6, and a reading of 18. -/
  two : ∀ p, ∃ P Q, Unrecorded (s p) P ∧ Unrecorded (s p) Q ∧ biv (P *ᵥ e 0) (Q *ᵥ e 0) ≠ 0

namespace LinkField

variable (S : LinkField) {η : ℝ}

/-- The links count the areas of `m`: `η` for each unit of area of a spacelike element, and nothing through any
other. -/
def Counts (η : ℝ) (m : Metric 4) : Prop :=
  ∀ p, IsLorentzian (gAt m p) ∧ ∀ u v, S.s p (biv u v) = η * √(max (AreaMetricLorentz.gram (gAt m p) u v) 0)

/-- **The links define a metric.** -/
theorem exists_metric (hη : 0 < η) : ∃ m, S.Counts η m := by
  choose g hg hs using fun p => lorentzian_of_two_clocks (S.adds p) (S.cont p) (S.some p) (S.two p) hη
  have smooth : ∀ a b, ContDiff ℝ ∞ fun p => g p a b := fun a b => contDiff_iff_contDiffAt.2 fun p => by
    simp only [← form_e]
    refine smooth_of_areas hg (fun u v huv => ?_) (e a) (e b)
    have h0 : 0 < S.s p (biv u v) := by rw [hs, max_eq_left huv.le]; positivity
    have h1 := S.smooth p u v h0
    refine ((h1.div_const η).pow 2).congr_of_eventuallyEq ?_
    filter_upwards [h1.continuousAt.eventually (lt_mem_nhds h0)] with q hq
    rw [hs] at hq ⊢
    have h2 : 0 < AreaMetricLorentz.gram (g q) u v := not_le.1 fun hle => by
      rw [max_eq_right hle, Real.sqrt_zero, mul_zero] at hq; exact lt_irrefl _ hq
    rw [mul_div_cancel_left₀ _ hη.ne', max_eq_left h2.le, Real.sq_sqrt h2.le]
  exact ⟨Metric.ofComponents g smooth (fun p => lorentz_symm (hg p)) (fun p => (lorentz_det_neg (hg p)).ne),
    fun p => ⟨hg p, hs p⟩⟩

/-- There is only one. -/
theorem metric_unique (hη : 0 < η) {m m' : Metric 4} (h : S.Counts η m) (h' : S.Counts η m') : m'.g = m.g := by
  have key : ∀ {m}, S.Counts η m → LinkMetricField (fun p u v => S.s p (biv u v) / η) m := fun h p => by
    refine ⟨(h p).1, ?_⟩
    simp only [(h p).2, mul_div_cancel_left₀ _ hη.ne']
    exact areasCountLinks_self _
  exact linkMetricField_unique (by norm_num) (key h) (key h')

/-- **The metric that the links define**, in the unit of area that carries entanglement `η`. -/
def metric (hη : 0 < η) : Metric 4 := (S.exists_metric hη).choose

theorem metric_counts (hη : 0 < η) : S.Counts η (S.metric hη) := (S.exists_metric hη).choose_spec

/-- A view in whose units the links read the standard count. In terms of the metric that the links define it is a unit
frame, no more and no less (`frame_iff`). -/
def Frame (η : ℝ) (p : Vec 4) (F : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  IsUnit F.det ∧ ∀ x y, S.s p (biv (F *ᵥ x) (F *ᵥ y)) = η * √(max (spacePart (biv x y) - clockPart (biv x y)) 0)

/-- The links' count at `p`, read in the view `F`. -/
def ruleAt (p : Vec 4) (F : Matrix (Fin 4) (Fin 4) ℝ) (b : Fin 6 → ℝ) : ℝ := S.s p (compound F *ᵥ b)

theorem frame_iff (hη : 0 < η) {p : Vec 4} {F : Matrix (Fin 4) (Fin 4) ℝ} :
    S.Frame η p F ↔ IsUnit F.det ∧ Fᵀ * atPoint p (S.metric hη).g * F = minkowskiMatrix 4 := by
  obtain ⟨⟨P, hP, hg⟩, hs⟩ := S.metric_counts hη p
  have hg : atPoint p (S.metric hη).g = Pᵀ * minkowskiMatrix 4 * P := hg
  refine and_congr_right fun hF => ⟨fun h => ?_, fun h x y => ?_⟩
  · refine lorentz_unique_exact (by norm_num) ⟨1, by simp, by simp⟩ ⟨P * F, by rw [det_mul]; exact hP.mul hF, by
      rw [hg, transpose_mul]; simp only [Matrix.mul_assoc]⟩ fun x y hxy => ?_
    have h1 := mul_left_cancel₀ hη.ne' ((hs (F *ᵥ x) (F *ᵥ y)).symm.trans (h x y))
    rw [← gram_eta, max_eq_left hxy.le] at h1
    have h2 := Real.sqrt_pos.1 (h1 ▸ Real.sqrt_pos.2 hxy)
    rw [gram_congr, ← (Real.sqrt_inj h2.le hxy.le).1 h1, max_eq_left ((lt_max_iff.1 h2).resolve_right (lt_irrefl 0)).le]
    rfl
  · rw [hs, ← gram_congr, ← gram_eta]; exact congrArg (fun g => η * √(max (AreaMetricLorentz.gram g x y) 0)) h

theorem unit_frame (hη : 0 < η) {p : Vec 4} {F : Matrix (Fin 4) (Fin 4) ℝ} (hF : S.Frame η p F) :
    Fᵀ * atPoint p (S.metric hη).g * F = minkowskiMatrix 4 := ((S.frame_iff hη).1 hF).2

variable {S} in
theorem counts_area {p : Vec 4} {F : Matrix (Fin 4) (Fin 4) ℝ} (h : S.Frame η p F) : CountsArea η (S.ruleAt p F) :=
  fun x y => by rw [ruleAt, ← biv_mulVec, h.2]

/-- Every point has one. -/
theorem exists_frame (hη : 0 < η) (p : Vec 4) : ∃ F, S.Frame η p F := by
  obtain ⟨⟨P, hP, hg⟩, -⟩ := S.metric_counts hη p
  refine ⟨P⁻¹, (S.frame_iff hη).2 ⟨isUnit_nonsing_inv_det P hP, ?_⟩⟩
  rw [show atPoint p (S.metric hη).g = _ from hg]
  calc _ = (P * P⁻¹)ᵀ * minkowskiMatrix 4 * (P * P⁻¹) := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = _ := by rw [mul_nonsing_inv P hP, transpose_one, Matrix.one_mul, Matrix.mul_one]

end LinkField

/-! ## The links of a metric -/

/-- The count of a form: `η` for each unit of its spacelike area. -/
def areaCount (η : ℝ) (g : Matrix (Fin 4) (Fin 4) ℝ) (b : Fin 6 → ℝ) : ℝ := η * √(max (b ⬝ᵥ compound g *ᵥ b) 0)

theorem areaCount_biv (η : ℝ) {g : Matrix (Fin 4) (Fin 4) ℝ} (hg : IsLorentzian g) (u v : Fin 4 → ℝ) :
    areaCount η g (biv u v) = η * √(max (AreaMetricLorentz.gram g u v) 0) := by
  rw [areaCount, gram_eq_compound (lorentz_symm hg)]

/-- A turn of space changes no area. -/
theorem gram_turn {R : Matrix (Fin 4) (Fin 4) ℝ} (hR : IsTurn R) (x y : Fin 4 → ℝ) :
    AreaMetricLorentz.gram (minkowskiMatrix 4) (R *ᵥ x) (R *ᵥ y) = AreaMetricLorentz.gram (minkowskiMatrix 4) x y := by
  have dot : ∀ x y : Fin 4 → ℝ, (R *ᵥ x) ⬝ᵥ (R *ᵥ y) = x ⬝ᵥ y := fun x y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hR.2.1, one_mulVec]
  have zero : ∀ x : Fin 4 → ℝ, (R *ᵥ x) 0 = x 0 := fun x => by
    have := dot (e 0) x
    rw [hR.1] at this; simpa using this
  have form : ∀ x y : Fin 4 → ℝ, x ⬝ᵥ minkowskiMatrix 4 *ᵥ y = x ⬝ᵥ y - 2 * (x 0 * y 0) := fun x y => by
    rw [form4]; simp [dotProduct, Fin.sum_univ_succ]; ring
  simp only [AreaMetricLorentz.gram, form, dot, zero]

/-- **The areas of a Lorentzian form record nothing of its unit frames.** -/
theorem unrecorded_of_frame (η : ℝ) {g Q : Matrix (Fin 4) (Fin 4) ℝ} (hg : IsLorentzian g)
    (hQ : Qᵀ * g * Q = minkowskiMatrix 4) : Unrecorded (areaCount η g) Q := by
  have rule : ∀ x y, areaCount η g (biv (Q *ᵥ x) (Q *ᵥ y)) =
      η * √(max (AreaMetricLorentz.gram (minkowskiMatrix 4) x y) 0) := fun x y => by
    rw [areaCount_biv η hg, ← gram_congr, hQ]
  have unit : IsUnit Q.det := isUnit_iff_ne_zero.2 fun h' => by
    have h := congrArg det hQ
    rw [det_mul, det_mul, h', mul_zero, det_minkowski4] at h; norm_num at h
  refine ⟨unit, fun R hR x y => by rw [rule, rule, gram_turn hR], fun v => ?_⟩
  rw [← onto unit v, rule, gram_eta, max_eq_right, Real.sqrt_zero, mul_zero]
  rw [show spacePart (biv (e 0) (Q⁻¹ *ᵥ v)) = 0 by simp [spacePart, biv]]
  linarith [show 0 ≤ clockPart (biv (e 0) (Q⁻¹ *ᵥ v)) by positivity]

/-- A change to a moving clock. -/
def boost : Matrix (Fin 4) (Fin 4) ℝ := !![5/4, 3/4, 0, 0; 3/4, 5/4, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

theorem two_of_lorentzian {η : ℝ} {g : Matrix (Fin 4) (Fin 4) ℝ} (hg : IsLorentzian g) :
    ∃ P Q, Unrecorded (areaCount η g) P ∧ Unrecorded (areaCount η g) Q ∧ biv (P *ᵥ e 0) (Q *ᵥ e 0) ≠ 0 := by
  obtain ⟨P, hP, hgP⟩ := id hg
  have frame : ∀ B, Bᵀ * minkowskiMatrix 4 * B = minkowskiMatrix 4 → (P⁻¹ * B)ᵀ * g * (P⁻¹ * B) = minkowskiMatrix 4 :=
    fun B hB => by
      rw [hgP, transpose_mul]
      calc _ = Bᵀ * ((P * P⁻¹)ᵀ * minkowskiMatrix 4 * (P * P⁻¹)) * B := by simp only [transpose_mul, Matrix.mul_assoc]
        _ = _ := by rw [mul_nonsing_inv P hP, transpose_one, Matrix.one_mul, Matrix.mul_one, hB]
  refine ⟨P⁻¹ * 1, P⁻¹ * boost, unrecorded_of_frame η hg (frame _ (by simp)), unrecorded_of_frame η hg (frame _ ?_),
    fun h => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [boost, minkowskiMatrix, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num
  · have h1 := congrArg (compound P *ᵥ ·) h
    simp only [← mulVec_mulVec, ← biv_mulVec, onto hP, mulVec_zero] at h1
    simpa [boost, biv] using congrFun h1 0

theorem areaCount_adds (η : ℝ) (g : Matrix (Fin 4) (Fin 4) ℝ) (b : Fin 6 → ℝ) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    areaCount η g ((s + t) • b) = areaCount η g (s • b) + areaCount η g (t • b) := by
  have h : ∀ s : ℝ, 0 < s → areaCount η g (s • b) = s * areaCount η g b := fun s hs => by
    simp only [areaCount, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [← mul_assoc, ← mul_zero (s * s), ← mul_max_of_nonneg _ _ (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul_self hs.le, mul_zero]; ring
  rw [h _ (add_pos hs ht), h _ hs, h _ ht]; ring

theorem areaCount_cont (η : ℝ) {g : Matrix (Fin 4) (Fin 4) ℝ} (hg : IsLorentzian g) :
    Continuous fun q : (Fin 4 → ℝ) × (Fin 4 → ℝ) => areaCount η g (biv q.1 q.2) := by
  simp only [areaCount_biv η hg]
  exact continuous_const.mul ((gram_continuous _).max continuous_const).sqrt

theorem areaCount_some {η : ℝ} (hη : 0 < η) {g : Matrix (Fin 4) (Fin 4) ℝ} (hg : IsLorentzian g) :
    ∃ u v, 0 < areaCount η g (biv u v) := by
  obtain ⟨P, hP, hgP⟩ := id hg
  refine ⟨P⁻¹ *ᵥ e 2, P⁻¹ *ᵥ e 3, ?_⟩
  rw [areaCount_biv η hg, hgP, gram_congr, onto hP, onto hP, gram_eta]
  norm_num [clockPart, spacePart, biv]; exact hη

/-- **The links of a metric.** Any Lorentzian metric over a chart is the metric of some links. -/
def LinkField.ofMetric (m : Metric 4) (hm : ∀ p, IsLorentzian (gAt m p)) {η : ℝ} (hη : 0 < η) : LinkField where
  s p := areaCount η (gAt m p)
  adds p u v := areaCount_adds η _ _
  cont p := areaCount_cont η (hm p)
  smooth p u v h := by
    simp only [areaCount_biv η (hm _)] at h ⊢
    have h1 := (lt_max_iff.1 (Real.sqrt_pos.1 ((mul_pos_iff_of_pos_left hη).1 h))).resolve_right (lt_irrefl 0)
    have h2 : ContDiff ℝ ∞ fun q => AreaMetricLorentz.gram (gAt m q) u v := by
      have hg : ∀ i j, ContDiff ℝ ∞ fun q => gAt m q i j := fun i j => (m.g i j).property
      simp only [AreaMetricLorentz.gram, dotProduct, mulVec]
      fun_prop
    refine contDiffAt_const.mul ((h2.contDiffAt.sqrt h1.ne').congr_of_eventuallyEq ?_)
    filter_upwards [h2.continuous.continuousAt.eventually (lt_mem_nhds h1)] with q hq
    rw [max_eq_left hq.le]
  some p := areaCount_some hη (hm p)
  two p := two_of_lorentzian (hm p)

theorem LinkField.ofMetric_counts (m : Metric 4) (hm : ∀ p, IsLorentzian (gAt m p)) {η : ℝ} (hη : 0 < η) :
    (ofMetric m hm hη).Counts η m := fun p => ⟨hm p, areaCount_biv η (hm p)⟩

theorem metric_ext {m m' : Metric 4} (h : m'.g = m.g) : m' = m := by
  have h2 := inv_unique h
  cases m; cases m'
  simp only at h h2
  subst h h2; rfl

/-- **One assumption in two languages.** -/
theorem LinkField.metric_iff {η : ℝ} (hη : 0 < η) (m : Metric 4) :
    (∀ p, IsLorentzian (gAt m p)) ↔ ∃ S : LinkField, S.metric hη = m :=
  ⟨fun hm => ⟨ofMetric m hm hη, metric_ext ((ofMetric m hm hη).metric_unique hη (ofMetric_counts m hm hη)
    ((ofMetric m hm hη).metric_counts hη))⟩, fun ⟨S, hS⟩ p => hS ▸ (S.metric_counts hη p).1⟩

end

end Unification.RegistrationCore.LinkCone

#print axioms Unification.RegistrationCore.LinkCone.LinkField.exists_metric
#print axioms Unification.RegistrationCore.LinkCone.LinkField.metric_unique
#print axioms Unification.RegistrationCore.LinkCone.LinkField.exists_frame
#print axioms Unification.RegistrationCore.LinkCone.LinkField.metric_iff
