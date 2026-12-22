import Unification.RegistrationHeat.Ball

/-!
# The whole, given by its cuts, and what follows from two limits at one point

**Given.** A sequence of balls (`Ball`), cuts of one whole. A symmetric matrix `G`, the Einstein tensor at the balls' common
centre, and a number `Λ`. `η` is entanglement per area, and Newton's constant is `1/(4ħη)`.

**Assumed** of the limit, in every rest frame and for each unit of the ball's weight `w n`.
* `Whole.Area`: what the links lose is the area that a small sphere lacks (premise 18, extended from a horizon to any small
  sphere). In four dimensions `WholeField.lean` gets this from the links' own count.
* `Whole.Balanced`: the heats of links and matter, each over its own temperature, balance. No numbered premise says so.

**Proved.** `Whole.identity` needs no assumption. From it `Whole.third_iff`: given any two of `Area`, `Reads` and `Spent`, the
third is Einstein's equation. `Whole.reads_iff`: so the heat reads exactly one symmetric tensor, and that tensor is
`(G + Λ g)/α`. What the energy density is, and that the heat gives it, is a result here. `Whole.consequences`: what the two
assumptions give together.

**What they are worth.** `Whole.balanced_iff`: next to `Area`, and with `T` the tensor that the heat reads, `Balanced` says
Einstein's equation and one thing more, that the links end near their start. `Whole.balanced_of_ratio`: it is less than asking
that each exchange conserves energy and that the two temperatures meet. `Whole.whole_iff` (`WholePrime.lean`): at a single point
a whole can always be found once Einstein's equation holds and no frame sees negative energy. So the theorem at a point is a
reading of the equation. The content is in `field_equation_of_links`, where the links of one chart serve every point.

**Not shown.** Why links and matter balance. No relation between one cut and the next is used.
-/

namespace Unification.RegistrationCore

open Matrix Filter Topology
open Unification.Jacobson (minkowskiMatrix minkowskiMatrix_isSymm minkowskiForm minkowskiTrace basisVec IsNull)
open Unification.EntanglementEquilibrium
open CutEquilibrium (symm_eq_smul_of_restFrame_bounded z0)
open EntropyFirstLaw (modEnergy relEnt_nonneg)

noncomputable section

/-- **The whole, known only through its cuts**: a sequence of balls. -/
abbrev Whole (d : ℕ) (A M : ℕ → Type*) [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)] [∀ n, Fintype (M n)]
    [∀ n, DecidableEq (M n)] := ∀ n, Ball d (A n) (M n)

namespace Whole

/-- An error that goes to zero along the cuts, in each rest frame. -/
def Vanishes {d : ℕ} (f : ℕ → (Fin d → ℝ) → ℝ) : Prop :=
  ∀ u, IsRestFrame u → Tendsto (fun n => f n u) atTop (𝓝 0)

/-- `8πG`, with Newton's constant `G = 1/(4ħη)`. -/
def α (ħ η : ℝ) : ℝ := 8 * Real.pi * Unification.Jacobson.newtonG ħ η

variable {d : ℕ} {A M : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)] [∀ n, Fintype (M n)]
  [∀ n, DecidableEq (M n)] (W : Whole d A M) (ħ η : ℝ) (G T : Matrix (Fin d) (Fin d) ℝ) (Λ : ℝ)

/-- The weight of ball `n`: the area a small sphere lacks for each unit of curvature. -/
def w (n : ℕ) : ℝ := areaDeficitCoefficient d (W n).ℓ

/-- The curvature a frame sees, less `Λ` and less what the links lost. -/
def areaErr (n : ℕ) (u : Fin d → ℝ) : ℝ := u ⬝ᵥ (G *ᵥ u) - Λ - (W n).linksLost u / (η * W.w n)

/-- The heat taken, less the energy density that `T` gives. -/
def heatErr (n : ℕ) (u : Fin d → ℝ) : ℝ := ħ / (2 * Real.pi) * (W n).heat u / W.w n - u ⬝ᵥ (T *ᵥ u)

/-- The waste for each unit of weight. -/
def wasted (n : ℕ) (u : Fin d → ℝ) : ℝ := (W n).waste u / W.w n

/-- **Assumption 1.** What the links lose is the area a small sphere lacks: the curvature each frame sees, less `Λ`. -/
def Area : Prop := Vanishes (W.areaErr η G Λ)

/-- **Assumption 2.** In the limit links and matter balance: for each unit of weight, what the matter takes over its temperature
is what the links give over theirs. Nothing exact is asked of a single cut. See `balanced_of_ratio` and `balanced_iff`. -/
def Balanced : Prop := Vanishes fun n u => (W n).unbalanced u / W.w n

/-- The heat the matter takes is what the symmetric tensor `T` gives in each frame. So `T` is the density of the energy that
the matter takes, as the matter's own flow counts it. -/
def Reads : Prop := T.IsSymm ∧ Vanishes (W.heatErr ħ T)

/-- The waste goes to zero for each unit of weight. -/
def Spent : Prop := Vanishes W.wasted

/-- The links are the hotter side in every cut, and no energy comes from elsewhere. -/
def LinksHotter : Prop := ∃ r : ℕ → ℝ, (∀ n, r n < 1) ∧ ∀ n u, (W n).linkHeat u + r n * (W n).heat u ≤ 0

variable {W ħ η G T Λ}

variable (W) in
theorem w_pos (hd : 2 ≤ d) (n : ℕ) : 0 < W.w n := areaDeficitCoefficient_pos hd (W n).ℓ_pos

theorem α_pos (hħ : 0 < ħ) (hη : 0 < η) : 0 < α ħ η := by
  have := Real.pi_pos; unfold α Unification.Jacobson.newtonG; positivity

/-! ## One identity, and Einstein's equation -/

/-- **One identity for every cut and frame. Nothing is assumed.** -/
theorem identity (hd : 2 ≤ d) (hħ : 0 < ħ) (hη : 0 < η) (n : ℕ) (u : Fin d → ℝ) :
    Λ - u ⬝ᵥ ((G - α ħ η • T) *ᵥ u) =
      -W.areaErr η G Λ n u + η⁻¹ * W.wasted n u - α ħ η * W.heatErr ħ T n u := by
  have := (W.w_pos hd n).ne'; have := hη.ne'; have := hħ.ne'; have := Real.pi_ne_zero
  rw [areaErr, wasted, heatErr, (W n).books u, α, Unification.Jacobson.newtonG, Matrix.sub_mulVec, dotProduct_sub,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  field_simp
  ring

theorem quad_of_eq (h : G + Λ • minkowskiMatrix d = α ħ η • T) {u : Fin d → ℝ} (hu : IsRestFrame u) :
    u ⬝ᵥ ((G - α ħ η • T) *ᵥ u) = Λ := by
  rw [← h, sub_add_cancel_left, Matrix.neg_mulVec, dotProduct_neg, Matrix.smul_mulVec, dotProduct_smul,
    show u ⬝ᵥ (minkowskiMatrix d *ᵥ u) = -1 from hu.1, smul_eq_mul]; ring

/-- **Einstein's equation says exactly that the three errors cancel.** -/
theorem einstein_iff (hd : 2 ≤ d) (hħ : 0 < ħ) (hη : 0 < η) (hG : G.IsSymm) (hT : T.IsSymm) :
    G + Λ • minkowskiMatrix d = α ħ η • T ↔ Vanishes fun n u =>
      -W.areaErr η G Λ n u + η⁻¹ * W.wasted n u - α ħ η * W.heatErr ħ T n u := by
  simp only [Vanishes, ← W.identity hd hħ hη, tendsto_const_nhds_iff, sub_eq_zero]
  refine ⟨fun h u hu => (quad_of_eq h hu).symm, fun h => ?_⟩
  have := einstein_of_restFrame_contractions hd (hG.sub (hT.smul (α ħ η))) Λ fun u hu => (h u hu).symm
  rwa [sub_add_eq_add_sub, sub_eq_zero] at this

theorem vanishes_add_iff {f g : ℕ → (Fin d → ℝ) → ℝ} {c : ℝ} (hc : c ≠ 0) (hg : Vanishes g) :
    Vanishes (fun n u => c * f n u + g n u) ↔ Vanishes f := by
  refine forall₂_congr fun u hu => ⟨fun h => ?_, fun h => by simpa using (h.const_mul c).add (hg u hu)⟩
  simpa [hc] using (h.sub (hg u hu)).const_mul c⁻¹

/-- **Given any two of `Area`, `Reads` and `Spent`, the third is Einstein's equation.** -/
theorem third_iff (hd : 2 ≤ d) (hħ : 0 < ħ) (hη : 0 < η) (hG : G.IsSymm) (hT : T.IsSymm) :
    (W.Reads ħ T → W.Spent → (W.Area η G Λ ↔ G + Λ • minkowskiMatrix d = α ħ η • T)) ∧
      (W.Area η G Λ → W.Spent → (W.Reads ħ T ↔ G + Λ • minkowskiMatrix d = α ħ η • T)) ∧
      (W.Area η G Λ → W.Reads ħ T → (W.Spent ↔ G + Λ • minkowskiMatrix d = α ħ η • T)) := by
  have add : ∀ {f g : ℕ → (Fin d → ℝ) → ℝ} (a b : ℝ), Vanishes f → Vanishes g →
      Vanishes fun n u => a * f n u + b * g n u := fun a b hf hg u hu => by
    simpa using ((hf u hu).const_mul a).add ((hg u hu).const_mul b)
  rw [W.einstein_iff hd hħ hη hG hT, Reads, and_iff_right hT]
  refine ⟨fun c s => ?_, fun a s => ?_, fun a c => ?_⟩
  · rw [Area, ← vanishes_add_iff (c := -1) (by norm_num) (add η⁻¹ (-α ħ η) s c)]
    exact iff_of_eq (congrArg _ (by ext; ring))
  · rw [← vanishes_add_iff (neg_ne_zero.mpr (α_pos hħ hη).ne') (add (-1) η⁻¹ a s)]
    exact iff_of_eq (congrArg _ (by ext; ring))
  · rw [Spent, ← vanishes_add_iff (inv_ne_zero hη.ne') (add (-1) (-α ħ η) a c)]
    exact iff_of_eq (congrArg _ (by ext; ring))

/-- **The heat reads exactly one symmetric tensor**, `(G + Λ g)/α`. No energy tensor is assumed. -/
theorem reads_iff (hd : 2 ≤ d) (hħ : 0 < ħ) (hη : 0 < η) (hG : G.IsSymm) (area : W.Area η G Λ) (spent : W.Spent) :
    W.Reads ħ T ↔ G + Λ • minkowskiMatrix d = α ħ η • T := by
  refine ⟨fun h => ((third_iff hd hħ hη hG h.1).2.1 area spent).mp h, fun h => ?_⟩
  have hT : T.IsSymm := by
    rw [← inv_smul_smul₀ (α_pos hħ hη).ne' T, ← h]
    exact (hG.add ((minkowskiMatrix_isSymm d).smul _)).smul _
  exact ((third_iff hd hħ hη hG hT).2.1 area spent).mpr h

/-! ## One temperature in the limit -/

/-- **If the two heats balance, nothing is wasted.** -/
theorem Balanced.spent (h : W.Balanced) (hd : 2 ≤ d) : W.Spent := fun u hu =>
  squeeze_zero (fun n => div_nonneg ((W n).waste_nonneg u) (W.w_pos hd n).le)
    (fun n => div_le_div_of_nonneg_right ((W n).waste_le_unbalanced u) (W.w_pos hd n).le) (h u hu)

/-- Cuts that conserve energy, and whose two temperatures meet, are balanced in the limit, if the heat for each unit of weight
stays bounded as `Reads` says. -/
theorem balanced_of_ratio (hħ : 0 < ħ) (reads : W.Reads ħ T) {r : ℕ → ℝ} (h : ∀ n, (W n).Conserves (r n))
    (hr : Tendsto r atTop (𝓝 1)) : W.Balanced := fun u hu => by
  have h1 := ((tendsto_sub_nhds_zero_iff.mp (reads.2 u hu)).const_mul (2 * Real.pi / ħ)).mul (hr.const_sub 1)
  rw [sub_self, mul_zero] at h1
  refine h1.congr fun n => ?_
  have := hħ.ne'; have := Real.pi_ne_zero
  show _ = (W n).unbalanced u / W.w n
  rw [Ball.unbalanced_of_conserves u (h n)]
  field_simp

/-- **What `Balanced` is worth next to the rest**: Einstein's equation, and that the links end near their start. -/
theorem balanced_iff (hd : 2 ≤ d) (hħ : 0 < ħ) (hη : 0 < η) (hG : G.IsSymm) (area : W.Area η G Λ) (reads : W.Reads ħ T) :
    W.Balanced ↔ G + Λ • minkowskiMatrix d = α ħ η • T ∧
      Vanishes fun n u => MeasurementAsErasure.quantumRelEnt ((W n).links u) (W n).ρL / W.w n := by
  rw [← (third_iff hd hħ hη hG reads.1).2.2 area reads]
  have h0 : ∀ n u, 0 ≤ MeasurementAsErasure.quantumRelEnt ((W n).links u) (W n).ρL / W.w n := fun n u =>
    div_nonneg (relEnt_nonneg (W n).ρL_faithful _) (W.w_pos hd n).le
  have e : ∀ n u, (W n).unbalanced u / W.w n =
      W.wasted n u + MeasurementAsErasure.quantumRelEnt ((W n).links u) (W n).ρL / W.w n := fun n u => by
    rw [(W n).unbalanced_eq, add_div, wasted]
  refine ⟨fun h => ⟨h.spent hd, fun u hu => squeeze_zero (h0 · u) (fun n => ?_) (h u hu)⟩, fun ⟨a, b⟩ u hu => by
    simpa [e] using (a u hu).add (b u hu)⟩
  exact (le_add_of_nonneg_left (div_nonneg ((W n).waste_nonneg u) (W.w_pos hd n).le)).trans_eq (e n u).symm

/-! ## What else the two give -/

/-- The time-time component of Einstein's equation with the trace moved across: it fixes the rate of time. -/
theorem order_face (hd : 2 ≤ d) (h : G + Λ • minkowskiMatrix d = α ħ η • T) :
    ((d : ℝ) - 2) * G (z0 hd) (z0 hd) + minkowskiTrace G =
      α ħ η * (((d : ℝ) - 2) * T (z0 hd) (z0 hd) + minkowskiTrace T) - 2 * Λ := by
  have h1 := congrFun (congrFun h (z0 hd)) (z0 hd)
  have h2 := congrArg minkowskiTrace h
  have h3 := Unification.Jacobson.minkowskiTrace_minkowskiMatrix d
  simp only [minkowskiTrace, Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul] at h2 h3 ⊢
  simp only [Matrix.add_apply, Matrix.smul_apply, minkowskiMatrix, diagonal_apply_eq, smul_eq_mul] at h1
  rw [h3] at h2
  simp only [ite_true] at h1
  linear_combination ((d : ℝ) - 2) * h1 + h2

/-- If the links are the hotter side, the matter only takes heat, and its energy density is not negative in any rest
frame. -/
theorem LinksHotter.energy_nonneg (h : W.LinksHotter) (hd : 2 ≤ d) (hħ : 0 < ħ) (reads : W.Reads ħ T) {u : Fin d → ℝ}
    (hu : IsRestFrame u) : 0 ≤ u ⬝ᵥ (T *ᵥ u) := by
  obtain ⟨r, hr, own⟩ := h
  refine ge_of_tendsto' (tendsto_sub_nhds_zero_iff.mp (reads.2 u hu)) fun n => ?_
  have h1 := ((W n).waste_nonneg u).trans ((W n).waste_le_unbalanced u)
  have : 0 ≤ (W n).heat u := nonneg_of_mul_nonneg_right (a := 1 - r n)
    (by unfold Ball.unbalanced at h1; linarith [own n u]) (sub_pos.mpr (hr n))
  have := W.w_pos hd n; have := Real.pi_pos
  positivity

/-- A form that is not negative on any rest frame is not negative on any null vector: lean the vector slightly
towards rest and let the lean go to zero. -/
theorem nonneg_on_null (hd : 2 ≤ d) (h : ∀ u, IsRestFrame u → 0 ≤ u ⬝ᵥ (T *ᵥ u)) {k : Fin d → ℝ}
    (hk : minkowskiForm k k = 0) : 0 ≤ k ⬝ᵥ (T *ᵥ k) := by
  wlog hk0 : 0 ≤ k (z0 hd) generalizing k
  · have := this (k := -k) (by simpa [minkowskiForm, mulVec_neg] using hk)
      (by simpa using (not_le.mp hk0).le)
    simpa [mulVec_neg] using this
  set e : Fin d → ℝ := basisVec (z0 hd) with he
  have quad : ∀ (Q : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ), (k + ε • e) ⬝ᵥ (Q *ᵥ (k + ε • e)) =
      k ⬝ᵥ (Q *ᵥ k) + ε * (k ⬝ᵥ (Q *ᵥ e) + e ⬝ᵥ (Q *ᵥ k)) + ε ^ 2 * (e ⬝ᵥ (Q *ᵥ e)) := fun Q ε => by
    simp only [mulVec_smul, mulVec_add, dotProduct_smul, smul_dotProduct, dotProduct_add, add_dotProduct,
      smul_eq_mul]
    ring
  have lim : Tendsto (fun ε : ℝ => (k + ε • e) ⬝ᵥ (T *ᵥ (k + ε • e))) (𝓝[>] 0) (𝓝 (k ⬝ᵥ (T *ᵥ k))) := by
    simp_rw [quad T]
    have hc : Continuous fun ε : ℝ => k ⬝ᵥ (T *ᵥ k) + ε * (k ⬝ᵥ (T *ᵥ e) + e ⬝ᵥ (T *ᵥ k)) +
      ε ^ 2 * (e ⬝ᵥ (T *ᵥ e)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε : 0 < ε := hε
  have hr : 0 < 2 * ε * k (z0 hd) + ε ^ 2 := by positivity
  set r := 2 * ε * k (z0 hd) + ε ^ 2 with hrdef
  have hg : (k + ε • e) ⬝ᵥ (minkowskiMatrix d *ᵥ (k + ε • e)) = -r := by
    rw [quad, show k ⬝ᵥ (minkowskiMatrix d *ᵥ k) = 0 from hk]
    simp [he, basisVec, minkowskiMatrix, mulVec_diagonal, hrdef]; ring
  have hs : (Real.sqrt r)⁻¹ * ((Real.sqrt r)⁻¹ * r) = 1 := by
    have := Real.sqrt_pos.mpr hr
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hr.le, inv_mul_cancel₀ hr.ne']
  have hrest : IsRestFrame ((Real.sqrt r)⁻¹ • (k + ε • e)) := by
    constructor
    · show _ ⬝ᵥ (minkowskiMatrix d *ᵥ _) = -1
      rw [mulVec_smul, dotProduct_smul, smul_dotProduct, hg, smul_eq_mul, smul_eq_mul]; linarith
    · have : 0 < (Real.sqrt r)⁻¹ * (k (z0 hd) + ε) := by positivity
      simpa [timeCoord, he, basisVec, show 0 < d by omega] using this
  have := h _ hrest
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at this
  have hp : 0 < (Real.sqrt r)⁻¹ := by positivity
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right this hp) hp

/-- A form that is not a multiple of the metric is unbounded on the rest frames. -/
theorem unbounded_of_not_smul (hd : 2 ≤ d) (hG : G.IsSymm) (hnot : ¬ ∃ c : ℝ, G = c • minkowskiMatrix d) (K : ℝ) :
    ∃ u, IsRestFrame u ∧ K < |u ⬝ᵥ (G *ᵥ u)| := by
  by_contra h
  push Not at h
  exact hnot ⟨_, symm_eq_smul_of_restFrame_bounded hd G hG K h⟩

/-- **No single cut is enough.** If the heat reads a tensor that is not a multiple of the metric, every cut's own error passes
any bound in some rest frame. -/
theorem no_cut_heat (hd : 2 ≤ d) (hħ : 0 < ħ) (hT : T.IsSymm) (hnot : ¬ ∃ c : ℝ, T = c • minkowskiMatrix d) (n : ℕ)
    (C : ℝ) : ∃ u, IsRestFrame u ∧ C < |W.heatErr ħ T n u| := by
  obtain ⟨K, hK⟩ := (W n).heat_bounded
  have hw := W.w_pos hd n; have hπ := Real.pi_pos
  obtain ⟨u, hu, h⟩ := unbounded_of_not_smul hd hT hnot (C + ħ / (2 * Real.pi) * K / W.w n)
  refine ⟨u, hu, ?_⟩
  have h1 : |ħ / (2 * Real.pi) * (W n).heat u / W.w n| ≤ ħ / (2 * Real.pi) * K / W.w n := by
    rw [abs_div, abs_mul, abs_of_pos hw, abs_of_pos (show 0 < ħ / (2 * Real.pi) by positivity)]
    have := hK u; gcongr
  have h2 := abs_sub_abs_le_abs_sub (u ⬝ᵥ (T *ᵥ u)) (ħ / (2 * Real.pi) * (W n).heat u / W.w n)
  rw [heatErr, abs_sub_comm]
  linarith

/-- **The cuts must have room.** With curvature that is not a multiple of the metric, the links' whole room `ln |A n|`
passes any multiple of the ball's weight. -/
theorem capacity_tendsto (hd : 2 ≤ d) (hη : 0 < η) (hG : G.IsSymm) (hnot : ¬ ∃ c : ℝ, G = c • minkowskiMatrix d)
    (area : W.Area η G Λ) : Tendsto (fun n => Real.log (Fintype.card (A n)) / W.w n) atTop atTop := by
  rw [tendsto_atTop]
  intro K
  obtain ⟨u, hu, hbig⟩ := unbounded_of_not_smul hd hG hnot (1 + |Λ| + |K| / η)
  filter_upwards [(area u hu).eventually (Metric.ball_mem_nhds 0 one_pos)] with n h
  rw [Real.dist_eq, sub_zero, areaErr] at h
  have hw := W.w_pos hd n
  have h1 : |(W n).linksLost u / (η * W.w n)| ≤ Real.log (Fintype.card (A n)) / W.w n / η := by
    rw [abs_div, abs_of_pos (mul_pos hη hw), div_div, mul_comm (W.w n)]
    exact div_le_div_of_nonneg_right ((W n).abs_linksLost_le u) (by positivity)
  have h2 := abs_add_three (u ⬝ᵥ (G *ᵥ u) - Λ - (W n).linksLost u / (η * W.w n)) Λ ((W n).linksLost u / (η * W.w n))
  rw [show u ⬝ᵥ (G *ᵥ u) - Λ - (W n).linksLost u / (η * W.w n) + Λ + (W n).linksLost u / (η * W.w n) =
    u ⬝ᵥ (G *ᵥ u) by ring] at h2
  have h3 : |K| / η < Real.log (Fintype.card (A n)) / W.w n / η := by linarith
  exact (le_abs_self K).trans ((div_lt_div_iff_of_pos_right hη).mp h3).le

/-- **The ball's whole entanglement is not what area counts.** It never changes in a reversible exchange, so if area
followed it, to within any `τ`, the curvature would be a multiple of the metric whatever the matter does. -/
theorem readingB_no_gravity (hd : 2 ≤ d) (hG : G.IsSymm) (n : ℕ) {τ : ℝ} (h : ∀ u, IsRestFrame u →
    |((MeasurementAsErasure.vonNeumannEntropy ((W n).after u) - MeasurementAsErasure.vonNeumannEntropy
      (CutStationarity.kronDensity (W n).ρL (W n).ρ)) / η + W.w n * (u ⬝ᵥ (G *ᵥ u) - Λ))| ≤ τ) :
    ∃ c : ℝ, G = c • minkowskiMatrix d := by
  refine ⟨_, symm_eq_smul_of_restFrame_bounded hd G hG (τ / W.w n + |Λ|) fun u hu => ?_⟩
  have h1 := h u hu
  rw [(W n).entropy_after, sub_self, zero_div, zero_add, abs_mul, abs_of_pos (W.w_pos hd n), mul_comm,
    ← le_div_iff₀ (W.w_pos hd n)] at h1
  linarith [abs_sub_abs_le_abs_sub (u ⬝ᵥ (G *ᵥ u)) Λ]

/-! ## What the two assumptions give together -/

/-- **At one point, in any dimension from two up.** Nothing is assumed of the matter's energy: that a tensor gives it, and
which tensor, is the first thing that comes out. -/
theorem consequences (hd : 2 ≤ d) (hħ : 0 < ħ) (hη : 0 < η) (hG : G.IsSymm) (area : W.Area η G Λ)
    (balanced : W.Balanced) : ∃ T : Matrix (Fin d) (Fin d) ℝ,
    -- the heat reads exactly one tensor; gravity; the rate of time
    ((∀ t, W.Reads ħ t ↔ t = T) ∧ G + Λ • minkowskiMatrix d = α ħ η • T ∧
      ((d : ℝ) - 2) * G (z0 hd) (z0 hd) + minkowskiTrace G =
        α ħ η * (((d : ℝ) - 2) * T (z0 hd) (z0 hd) + minkowskiTrace T) - 2 * Λ) ∧
    -- heat: Landauer's floor in every cut, met in the limit
    ((∀ n u, (W n).linksLost u ≤ (W n).gained u ∧ (W n).gained u ≤ (W n).heat u) ∧
      Vanishes fun n u => ((W n).heat u - (W n).linksLost u) / W.w n) ∧
    -- in the limit the links keep no record of the matter
    Vanishes (fun n u => CutStationarity.mutualInfo ((W n).after u) / W.w n) ∧
    -- measurement: the blind reading is unique, leaves the heat alone, costs at most the waste, is free in the limit
    ((∀ n u, (∀ read, Ball.Blind (W n).ρ read → read ((W n).matter u).mat = ((W n).seen u).mat) ∧
      modEnergy (W n).ρ ((W n).seen u) - modEnergy (W n).ρ (W n).ρ = (W n).heat u ∧
      0 ≤ (W n).readCost u ∧ (W n).readCost u ≤ (W n).waste u) ∧
      Vanishes fun n u => (W n).readCost u / W.w n) ∧
    -- the matter's energy is not negative, if the links are the hotter side
    (W.LinksHotter → (∀ u, IsRestFrame u → 0 ≤ u ⬝ᵥ (T *ᵥ u)) ∧ ∀ k, IsNull k → 0 ≤ k ⬝ᵥ (T *ᵥ k)) ∧
    -- no single cut is enough once there is matter
    ((¬ ∃ c : ℝ, T = c • minkowskiMatrix d) → ∀ n C, ∃ u, IsRestFrame u ∧ C < |W.heatErr ħ T n u|) := by
  have spent := balanced.spent hd
  have hα := (α_pos hħ hη).ne'
  have hT := (smul_inv_smul₀ hα (G + Λ • minkowskiMatrix d)).symm
  have reads := (reads_iff hd hħ hη hG area spent).mpr hT
  have small : ∀ {f : ℕ → (Fin d → ℝ) → ℝ}, (∀ n u, 0 ≤ f n u ∧ f n u ≤ (W n).waste u) →
      Vanishes fun n u => f n u / W.w n := fun h u hu =>
    squeeze_zero (fun n => div_nonneg (h n u).1 (W.w_pos hd n).le)
      (fun n => div_le_div_of_nonneg_right (h n u).2 (W.w_pos hd n).le) (spent u hu)
  have read := fun n => (W n).blind_reading
  refine ⟨_, ⟨fun t => (reads_iff hd hħ hη hG area spent).trans ⟨fun h => by rw [h, inv_smul_smul₀ hα],
    fun h => h ▸ hT⟩, hT, order_face hd hT⟩, ⟨fun n u => (W n).gained_bounds u, small fun n u => ?_⟩,
    small fun n u => ⟨Ball.mutualInfo_nonneg _, le_add_of_nonneg_left (relEnt_nonneg (W n).faithful _)⟩,
    ⟨read, small fun n u => (read n u).2.2⟩, fun hot => ?_, no_cut_heat hd hħ reads.1⟩
  · rw [(W n).books u, sub_sub_cancel]; exact ⟨(W n).waste_nonneg u, le_rfl⟩
  · have h := fun u (hu : IsRestFrame u) => hot.energy_nonneg hd hħ reads hu
    exact ⟨h, fun k hk => nonneg_on_null hd h hk.1⟩

end Whole

end

end Unification.RegistrationCore

#print axioms Unification.RegistrationCore.Whole.identity
#print axioms Unification.RegistrationCore.Whole.third_iff
#print axioms Unification.RegistrationCore.Whole.balanced_iff
#print axioms Unification.RegistrationCore.Whole.capacity_tendsto
#print axioms Unification.RegistrationCore.Whole.readingB_no_gravity
#print axioms Unification.RegistrationCore.Whole.consequences
