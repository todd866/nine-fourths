import Unification.RegistrationHeat.Ball
import Unification.Geometry.GaussPoint
import Unification.Geometry.NormalJet
import Unification.Geometry.StaticEinstein

/-!
# The whole, given by its cuts, and what follows from three limits

**Given.** A sequence of balls (`Ball`), cuts of one whole, and two symmetric matrices: `G`, the Einstein tensor at the
balls' common centre, and `T`, the energy density there. `lam n` is the curvature of the geometry that cut `n` is
compared with. `η` is entanglement per area, and Newton's constant is `1/(4ħη)`.

**Assumed** of the limit. The first two are read in every rest frame, for each unit of the ball's weight `w n`.
* `Whole.Area`: what the links lose is the area that a small sphere lacks (premise 18).
* `Whole.Charge`: the heat the matter takes is the energy density seen in that frame (premise 22).
* `Whole.OneTemperature`: exchanges conserve energy, and links and matter come to one temperature.

**Proved.** `Whole.spent_of_oneTemperature`: the waste goes to zero (`Whole.Spent`). `Whole.identity` needs no
assumption, and from it `Whole.third_iff`: given any two of `Area`, `Charge` and `Spent`, the third is Einstein's
equation. `Whole.consequences`: what the three assumptions give together. `Whole.area_of_slices`: in four dimensions the
geometry in `Area` is a theorem, and what stays assumed is that links count area (`Whole.LossIsArea`).

**Not shown.** At a single point a whole can always be found once Einstein's equation holds and no frame sees negative
energy (`Whole.whole_iff`), so the theorem at a point is a reading of the equation. The content is in
`Whole.field_equation`, where one metric serves every point. That metric is given, not built from the cuts. No relation
between one cut and the next is used. That the balls shrink is asked only where it is needed. That links and matter come
to one temperature is a reading (see `Ball.lean`), not a result.
-/

namespace Unification.RegistrationCore

open Matrix Filter Topology
open Unification.Jacobson (minkowskiMatrix minkowskiMatrix_isSymm minkowskiForm minkowskiTrace basisVec IsNull)
open Unification.EntanglementEquilibrium
open CutEquilibrium (symm_eq_smul_of_restFrame_bounded z0)
open EntropyFirstLaw (modEnergy)

noncomputable section

/-- The whole, given by its cuts. -/
structure Whole (d : ℕ) (A M : ℕ → Type*) [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)] [∀ n, Fintype (M n)]
    [∀ n, DecidableEq (M n)] where
  ball : ∀ n, Ball d (A n) (M n)
  /-- the curvature of the geometry that cut `n` is compared with -/
  lam : ℕ → ℝ
  G : Matrix (Fin d) (Fin d) ℝ
  T : Matrix (Fin d) (Fin d) ℝ
  G_symm : G.IsSymm
  T_symm : T.IsSymm
  ħ : ℝ
  ħ_pos : 0 < ħ
  η : ℝ
  η_pos : 0 < η

namespace Whole

/-- An error that goes to zero along the cuts, in each rest frame. -/
def Vanishes {d : ℕ} (f : ℕ → (Fin d → ℝ) → ℝ) : Prop :=
  ∀ u, IsRestFrame u → Tendsto (fun n => f n u) atTop (𝓝 0)

variable {d : ℕ} {A M : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)] [∀ n, Fintype (M n)]
  [∀ n, DecidableEq (M n)] (W : Whole d A M)

/-- `8πG`, with `G = 1/(4ħη)`. -/
def α : ℝ := 8 * Real.pi * Unification.Jacobson.newtonG W.ħ W.η

/-- The weight of ball `n`: the area a small sphere lacks for each unit of curvature. -/
def w (n : ℕ) : ℝ := areaDeficitCoefficient d (W.ball n).ℓ

/-- Curvature less what the links lost. -/
def areaErr (n : ℕ) (u : Fin d → ℝ) : ℝ :=
  u ⬝ᵥ (W.G *ᵥ u) - W.lam n - (W.ball n).linksLost u / (W.η * W.w n)

/-- Heat taken less the energy density. -/
def chargeErr (n : ℕ) (u : Fin d → ℝ) : ℝ :=
  W.ħ / (2 * Real.pi) * (W.ball n).heat u / W.w n - u ⬝ᵥ (W.T *ᵥ u)

/-- The waste for each unit of weight. -/
def wasted (n : ℕ) (u : Fin d → ℝ) : ℝ := (W.ball n).waste u / W.w n

/-- **Assumption 1.** What the links lose is the area a small sphere lacks. -/
def Area : Prop := Vanishes W.areaErr

/-- **Assumption 2.** The heat the matter takes is the energy density seen in that frame. -/
def Charge : Prop := Vanishes W.chargeErr

/-- **Assumption 3.** Every exchange conserves energy, and the matter's temperature over the links' goes to one from
below along the cuts. -/
def OneTemperature : Prop := ∃ r : ℕ → ℝ, (∀ n, (W.ball n).Conserves (r n)) ∧ (∀ n, r n < 1) ∧ Tendsto r atTop (𝓝 1)

/-- The waste goes to zero for each unit of weight. This follows from assumptions 2 and 3. -/
def Spent : Prop := Vanishes W.wasted

/-- Einstein's equation, with the cuts' own values of the cosmological term tending to `Λ`. -/
def Einstein : Prop := ∃ Λ : ℝ, Tendsto W.lam atTop (𝓝 Λ) ∧ W.G + Λ • minkowskiMatrix d = W.α • W.T

theorem w_pos (hd : 2 ≤ d) (n : ℕ) : 0 < W.w n := areaDeficitCoefficient_pos hd (W.ball n).ℓ_pos

theorem α_pos : 0 < W.α := by
  have := W.η_pos; have := W.ħ_pos; have := Real.pi_pos
  unfold α Unification.Jacobson.newtonG; positivity

/-! ## One identity, and Einstein's equation -/

/-- **One identity for every cut and frame. Nothing is assumed.** -/
theorem identity (hd : 2 ≤ d) (n : ℕ) (u : Fin d → ℝ) :
    W.lam n - u ⬝ᵥ ((W.G - W.α • W.T) *ᵥ u) =
      -W.areaErr n u + W.η⁻¹ * W.wasted n u - W.α * W.chargeErr n u := by
  have := (W.w_pos hd n).ne'; have := W.η_pos.ne'; have := W.ħ_pos.ne'; have := Real.pi_ne_zero
  rw [areaErr, wasted, chargeErr, (W.ball n).books u, α, Unification.Jacobson.newtonG, Matrix.sub_mulVec,
    dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  field_simp
  ring

theorem quad_of_eq {Λ : ℝ} (h : W.G + Λ • minkowskiMatrix d = W.α • W.T) {u : Fin d → ℝ} (hu : IsRestFrame u) :
    u ⬝ᵥ ((W.G - W.α • W.T) *ᵥ u) = Λ := by
  rw [← h, sub_add_cancel_left, Matrix.neg_mulVec, dotProduct_neg, Matrix.smul_mulVec, dotProduct_smul,
    show u ⬝ᵥ (minkowskiMatrix d *ᵥ u) = -1 from hu.1, smul_eq_mul]; ring

/-- **Einstein's equation says exactly that the three errors cancel.** -/
theorem einstein_iff (hd : 2 ≤ d) : W.Einstein ↔
    Vanishes fun n u => -W.areaErr n u + W.η⁻¹ * W.wasted n u - W.α * W.chargeErr n u := by
  simp only [Vanishes, ← W.identity hd, tendsto_sub_nhds_zero_iff]
  refine ⟨fun ⟨Λ, hl, h⟩ u hu => by rwa [W.quad_of_eq h hu], fun h => ⟨_, h _ (isRestFrame_time hd), ?_⟩⟩
  have hs : (W.G - W.α • W.T).IsSymm := W.G_symm.sub (W.T_symm.smul _)
  have := einstein_of_restFrame_contractions hd hs _ fun u hu =>
    tendsto_nhds_unique (h u hu) (h _ (isRestFrame_time hd))
  rwa [sub_add_eq_add_sub, sub_eq_zero] at this

theorem vanishes_add_iff {f g : ℕ → (Fin d → ℝ) → ℝ} {c : ℝ} (hc : c ≠ 0) (hg : Vanishes g) :
    Vanishes (fun n u => c * f n u + g n u) ↔ Vanishes f := by
  refine forall₂_congr fun u hu => ⟨fun h => ?_, fun h => by simpa using (h.const_mul c).add (hg u hu)⟩
  simpa [hc] using (h.sub (hg u hu)).const_mul c⁻¹

/-- **Given any two of `Area`, `Charge` and `Spent`, the third is Einstein's equation.** -/
theorem third_iff (hd : 2 ≤ d) :
    (W.Charge → W.Spent → (W.Area ↔ W.Einstein)) ∧ (W.Area → W.Spent → (W.Charge ↔ W.Einstein)) ∧
      (W.Area → W.Charge → (W.Spent ↔ W.Einstein)) := by
  have add : ∀ {f g : ℕ → (Fin d → ℝ) → ℝ} (a b : ℝ), Vanishes f → Vanishes g →
      Vanishes fun n u => a * f n u + b * g n u := fun a b hf hg u hu => by
    simpa using ((hf u hu).const_mul a).add ((hg u hu).const_mul b)
  rw [W.einstein_iff hd]
  refine ⟨fun c s => ?_, fun a s => ?_, fun a c => ?_⟩
  · rw [Area, ← vanishes_add_iff (c := -1) (by norm_num) (add W.η⁻¹ (-W.α) s c)]
    exact iff_of_eq (congrArg _ (by ext; ring))
  · rw [Charge, ← vanishes_add_iff (neg_ne_zero.mpr W.α_pos.ne') (add (-1) W.η⁻¹ a s)]
    exact iff_of_eq (congrArg _ (by ext; ring))
  · rw [Spent, ← vanishes_add_iff (inv_ne_zero W.η_pos.ne') (add (-1) (-W.α) a c)]
    exact iff_of_eq (congrArg _ (by ext; ring))

/-- Einstein's equation, with `lam n` tending to `Λ`. -/
theorem einstein (hd : 2 ≤ d) (area : W.Area) (charge : W.Charge) (spent : W.Spent) : W.Einstein :=
  ((W.third_iff hd).1 charge spent).mp area

/-! ## What else the three give -/

/-- Every cut's own value lies above `Λ`, up to its two reading errors: waste pushes one way only. -/
theorem one_side (hd : 2 ≤ d) {Λ : ℝ} (h : W.G + Λ • minkowskiMatrix d = W.α • W.T) (n : ℕ) {u : Fin d → ℝ}
    (hu : IsRestFrame u) : Λ - W.areaErr n u - W.α * W.chargeErr n u ≤ W.lam n := by
  have h1 := W.identity hd n u
  rw [W.quad_of_eq h hu] at h1
  have h2 : 0 ≤ W.η⁻¹ * W.wasted n u := mul_nonneg (inv_nonneg.mpr W.η_pos.le)
    (div_nonneg ((W.ball n).waste_nonneg u) (W.w_pos hd n).le)
  linarith

/-- The time-time component of Einstein's equation with the trace moved across: it fixes the rate of time. -/
theorem order_face (hd : 2 ≤ d) {Λ : ℝ} (h : W.G + Λ • minkowskiMatrix d = W.α • W.T) :
    ((d : ℝ) - 2) * W.G (z0 hd) (z0 hd) + minkowskiTrace W.G =
      W.α * (((d : ℝ) - 2) * W.T (z0 hd) (z0 hd) + minkowskiTrace W.T) - 2 * Λ := by
  have h1 := congrFun (congrFun h (z0 hd)) (z0 hd)
  have h2 := congrArg minkowskiTrace h
  have h3 := Unification.Jacobson.minkowskiTrace_minkowskiMatrix d
  simp only [minkowskiTrace, Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul] at h2 h3 ⊢
  simp only [Matrix.add_apply, Matrix.smul_apply, minkowskiMatrix, diagonal_apply_eq, smul_eq_mul] at h1
  rw [h3] at h2
  simp only [ite_true] at h1
  linear_combination ((d : ℝ) - 2) * h1 + h2

/-- **At one temperature nothing is wasted, in the limit.** By Carnot's bound at most the share `1 - r n` of the heat is
wasted, and `Charge` keeps the heat for each unit of weight bounded. -/
theorem spent_of_oneTemperature (hd : 2 ≤ d) (charge : W.Charge) (one : W.OneTemperature) : W.Spent := fun u hu => by
  obtain ⟨r, hc, -, hr⟩ := one
  have h1 := ((tendsto_sub_nhds_zero_iff.mp (charge u hu)).const_mul (2 * Real.pi / W.ħ)).mul (hr.const_sub 1)
  rw [sub_self, mul_zero] at h1
  refine squeeze_zero (fun n => div_nonneg ((W.ball n).waste_nonneg u) (W.w_pos hd n).le) (fun n => ?_) h1
  have := (W.w_pos hd n).ne'; have := W.ħ_pos.ne'; have := Real.pi_ne_zero
  calc W.wasted n u ≤ (1 - r n) * (W.ball n).heat u / W.w n :=
        div_le_div_of_nonneg_right (Ball.waste_le u (hc n)) (W.w_pos hd n).le
    _ = _ := by field_simp

/-- The links are the hotter side, so the matter only takes heat, and its energy density is not negative in any rest
frame. -/
theorem energy_nonneg (hd : 2 ≤ d) (charge : W.Charge) (one : W.OneTemperature) {u : Fin d → ℝ} (hu : IsRestFrame u) :
    0 ≤ u ⬝ᵥ (W.T *ᵥ u) := by
  obtain ⟨r, hc, h1, -⟩ := one
  refine ge_of_tendsto' (tendsto_sub_nhds_zero_iff.mp (charge u hu)) fun n => ?_
  have := Ball.heat_nonneg u (hc n) (h1 n); have := W.w_pos hd n; have := W.ħ_pos; have := Real.pi_pos
  positivity

/-- A form that is not negative on any rest frame is not negative on any null vector: lean the vector slightly
towards rest and let the lean go to zero. -/
theorem nonneg_on_null (hd : 2 ≤ d) {T : Matrix (Fin d) (Fin d) ℝ} (h : ∀ u, IsRestFrame u → 0 ≤ u ⬝ᵥ (T *ᵥ u))
    {k : Fin d → ℝ} (hk : minkowskiForm k k = 0) : 0 ≤ k ⬝ᵥ (T *ᵥ k) := by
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
theorem unbounded_of_not_smul (hd : 2 ≤ d) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm)
    (hnot : ¬ ∃ c : ℝ, Q = c • minkowskiMatrix d) (K : ℝ) : ∃ u, IsRestFrame u ∧ K < |u ⬝ᵥ (Q *ᵥ u)| := by
  by_contra h
  push Not at h
  exact hnot ⟨_, symm_eq_smul_of_restFrame_bounded hd Q hQ K h⟩

/-- **No single cut is enough.** With matter that is not a multiple of the metric, every cut's charge error passes any
bound in some rest frame. -/
theorem no_cut_charge (hd : 2 ≤ d) (hT : ¬ ∃ c : ℝ, W.T = c • minkowskiMatrix d) (n : ℕ) (C : ℝ) :
    ∃ u, IsRestFrame u ∧ C < |W.chargeErr n u| := by
  obtain ⟨K, hK⟩ := (W.ball n).heat_bounded
  have hw := W.w_pos hd n; have hħ := W.ħ_pos; have hπ := Real.pi_pos
  obtain ⟨u, hu, h⟩ := unbounded_of_not_smul hd W.T_symm hT (C + W.ħ / (2 * Real.pi) * K / W.w n)
  refine ⟨u, hu, ?_⟩
  have h1 : |W.ħ / (2 * Real.pi) * (W.ball n).heat u / W.w n| ≤ W.ħ / (2 * Real.pi) * K / W.w n := by
    rw [abs_div, abs_mul, abs_of_pos hw, abs_of_pos (show 0 < W.ħ / (2 * Real.pi) by positivity)]
    have := hK u; gcongr
  have h2 := abs_sub_abs_le_abs_sub (u ⬝ᵥ (W.T *ᵥ u)) (W.ħ / (2 * Real.pi) * (W.ball n).heat u / W.w n)
  rw [chargeErr, abs_sub_comm]
  linarith

/-- The same for the area error, with curvature that is not a multiple of the metric. -/
theorem no_cut_area (hd : 2 ≤ d) (hG : ¬ ∃ c : ℝ, W.G = c • minkowskiMatrix d) (n : ℕ) (C : ℝ) :
    ∃ u, IsRestFrame u ∧ C < |W.areaErr n u| := by
  have hc : 0 < W.η * W.w n := mul_pos W.η_pos (W.w_pos hd n)
  obtain ⟨u, hu, h⟩ := unbounded_of_not_smul hd W.G_symm hG
    (C + |W.lam n| + Real.log (Fintype.card (A n)) / (W.η * W.w n))
  refine ⟨u, hu, ?_⟩
  have h1 := div_le_div_of_nonneg_right ((W.ball n).abs_linksLost_le u) hc.le
  rw [← abs_of_pos hc, ← abs_div, abs_of_pos hc] at h1
  have h2 := abs_sub_abs_le_abs_sub (u ⬝ᵥ (W.G *ᵥ u)) (W.lam n + (W.ball n).linksLost u / (W.η * W.w n))
  have h3 := abs_add_le (W.lam n) ((W.ball n).linksLost u / (W.η * W.w n))
  rw [areaErr, sub_sub]
  linarith

/-- **The cuts must have room.** With curvature that is not a multiple of the metric, the links' whole room `ln |A n|`
passes any multiple of the ball's weight. -/
theorem capacity_tendsto (hd : 2 ≤ d) (hG : ¬ ∃ c : ℝ, W.G = c • minkowskiMatrix d) (area : W.Area) :
    Tendsto (fun n => Real.log (Fintype.card (A n)) / W.w n) atTop atTop := by
  rw [tendsto_atTop]
  intro K
  set e := basisVec (z0 hd)
  obtain ⟨u, hu, hbig⟩ := unbounded_of_not_smul hd W.G_symm hG (2 + |e ⬝ᵥ (W.G *ᵥ e)| + 2 * |K| / W.η)
  have hη := W.η_pos
  filter_upwards [(area u hu).eventually (Metric.ball_mem_nhds 0 one_pos),
    (area e (isRestFrame_time hd)).eventually (Metric.ball_mem_nhds 0 one_pos)] with n h1 h0
  rw [Real.dist_eq, sub_zero, areaErr] at h1 h0
  have hw := W.w_pos hd n
  have hL : ∀ v, |(W.ball n).linksLost v / (W.η * W.w n)| ≤ Real.log (Fintype.card (A n)) / W.w n / W.η := fun v => by
    rw [abs_div, abs_of_pos (mul_pos hη hw), div_div, mul_comm (W.w n)]
    exact div_le_div_of_nonneg_right ((W.ball n).abs_linksLost_le v) (by positivity)
  have : 2 * |K| / W.η < 2 * (Real.log (Fintype.card (A n)) / W.w n / W.η) := by
    have a := hL u; have b := hL e
    rw [abs_lt] at h1 h0
    rw [abs_le] at a b
    have g1 := le_abs_self (e ⬝ᵥ (W.G *ᵥ e)); have g2 := neg_abs_le (e ⬝ᵥ (W.G *ᵥ e))
    rcases abs_cases (u ⬝ᵥ (W.G *ᵥ u)) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hbig <;>
      linarith [h1.1, h1.2, h0.1, h0.2, a.1, a.2, b.1, b.2]
  rw [mul_div_assoc, mul_lt_mul_iff_right₀ two_pos, div_lt_div_iff_of_pos_right hη] at this
  exact (le_abs_self K).trans this.le

/-- **The ball's whole entanglement is not what area counts.** It never changes in a reversible exchange, so if area
followed it, to within any `τ`, the curvature would be a multiple of the metric whatever the matter does. -/
theorem readingB_no_gravity (hd : 2 ≤ d) (n : ℕ) {τ : ℝ} (h : ∀ u, IsRestFrame u →
    |((MeasurementAsErasure.vonNeumannEntropy ((W.ball n).after u) - MeasurementAsErasure.vonNeumannEntropy
      (CutStationarity.kronDensity (W.ball n).ρL (W.ball n).ρ)) / W.η +
        W.w n * (u ⬝ᵥ (W.G *ᵥ u) - W.lam n))| ≤ τ) : ∃ c : ℝ, W.G = c • minkowskiMatrix d := by
  refine ⟨_, symm_eq_smul_of_restFrame_bounded hd W.G W.G_symm (τ / W.w n + |W.lam n|) fun u hu => ?_⟩
  have h1 := h u hu
  rw [(W.ball n).entropy_after, sub_self, zero_div, zero_add, abs_mul, abs_of_pos (W.w_pos hd n), mul_comm,
    ← le_div_iff₀ (W.w_pos hd n)] at h1
  linarith [abs_sub_abs_le_abs_sub (u ⬝ᵥ (W.G *ᵥ u)) (W.lam n)]

/-! ## The one theorem -/

/-- **What the three assumptions give together.** -/
theorem consequences (hd : 2 ≤ d) (area : W.Area) (charge : W.Charge) (one : W.OneTemperature) :
    -- gravity and the rate of time, and the side on which every cut lies
    (∃ Λ : ℝ, Tendsto W.lam atTop (𝓝 Λ) ∧ W.G + Λ • minkowskiMatrix d = W.α • W.T ∧
      ((d : ℝ) - 2) * W.G (z0 hd) (z0 hd) + minkowskiTrace W.G =
        W.α * (((d : ℝ) - 2) * W.T (z0 hd) (z0 hd) + minkowskiTrace W.T) - 2 * Λ ∧
      ∀ n u, IsRestFrame u → Λ - W.areaErr n u - W.α * W.chargeErr n u ≤ W.lam n) ∧
    -- heat: Landauer's floor in every cut, met in the limit
    (∀ n u, (W.ball n).linksLost u ≤ (W.ball n).heat u) ∧
    Vanishes (fun n u => ((W.ball n).heat u - (W.ball n).linksLost u) / W.w n) ∧
    -- measurement: the blind reading is unique, leaves the heat alone, costs at most the waste, is free in the limit
    (∀ n u, (∀ read, Ball.Blind (W.ball n).ρ read → read ((W.ball n).matter u).mat = ((W.ball n).seen u).mat) ∧
      modEnergy (W.ball n).ρ ((W.ball n).seen u) - modEnergy (W.ball n).ρ (W.ball n).ρ = (W.ball n).heat u ∧
      0 ≤ (W.ball n).readCost u ∧ (W.ball n).readCost u ≤ (W.ball n).waste u) ∧
    Vanishes (fun n u => (W.ball n).readCost u / W.w n) ∧
    -- the matter's energy is not negative
    (∀ u, IsRestFrame u → 0 ≤ u ⬝ᵥ (W.T *ᵥ u)) ∧ (∀ k, IsNull k → 0 ≤ k ⬝ᵥ (W.T *ᵥ k)) ∧
    -- no single cut is enough once there is matter
    ((¬ ∃ c : ℝ, W.T = c • minkowskiMatrix d) → ∀ n C, ∃ u, IsRestFrame u ∧ C < |W.chargeErr n u|) := by
  have spent := W.spent_of_oneTemperature hd charge one
  obtain ⟨Λ, hl, h⟩ := W.einstein hd area charge spent
  have hT := fun u (hu : IsRestFrame u) => W.energy_nonneg hd charge one hu
  have read := fun n => (W.ball n).blind_reading
  refine ⟨⟨Λ, hl, h, W.order_face hd h, fun n u hu => W.one_side hd h n hu⟩, fun n u => ?_,
    fun u hu => (spent u hu).congr fun n => ?_, read, fun u hu => ?_, hT, fun k hk => nonneg_on_null hd hT hk.1,
    W.no_cut_charge hd⟩
  · linarith [(W.ball n).books u, (W.ball n).waste_nonneg u]
  · show _ = ((W.ball n).heat u - (W.ball n).linksLost u) / W.w n
    rw [(W.ball n).books u, sub_sub_cancel, wasted]
  · exact squeeze_zero (fun n => div_nonneg (read n u).2.2.1 (W.w_pos hd n).le)
      (fun n => div_le_div_of_nonneg_right (read n u).2.2.2 (W.w_pos hd n).le) (spent u hu)

/-! ## Four dimensions: `Area` from links that count area -/

section Slices

open Unification.Geometry.GaussPoint Unification.Geometry.NormalJet

variable {A M : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)] [∀ n, Fintype (M n)]
  [∀ n, DecidableEq (M n)] (W : Whole 4 A M)

/-- **Links count area**, for cut `n` in one frame. What the links lose, over `η`, is the area by which the sphere in
a slice of scalar curvature `R` falls short of the sphere of equal volume at curvature `K'`, to within `τ`. -/
def LossIsArea (n : ℕ) (R K' τ : ℝ) (u : Fin 4 → ℝ) : Prop :=
  ∃ r r', 0 ≤ r ∧ r ≤ 2 * (W.ball n).ℓ ∧ polyVolume (R / 6) r = polyVolume 0 (W.ball n).ℓ ∧
    0 ≤ r' ∧ r' ≤ 2 * (W.ball n).ℓ ∧ polyVolume K' r' = polyVolume 0 (W.ball n).ℓ ∧
    |polyArea K' r' - polyArea (R / 6) r - (W.ball n).linksLost u / W.η| ≤ τ

/-- One cut, one frame: links that count area read off half the scalar curvature of the frame's slice. -/
theorem curvature_of_loss {n : ℕ} {R K' τ : ℝ} (hK : 16 * |R / 6| * (W.ball n).ℓ ^ 2 ≤ 1)
    (hK' : 16 * |K'| * (W.ball n).ℓ ^ 2 ≤ 1) {u : Fin 4 → ℝ} (h : W.LossIsArea n R K' τ u) :
    |R / 2 - 3 * K' - (W.ball n).linksLost u / (W.η * W.w n)| ≤
      τ / W.w n + 9 / 2 * (((R / 6) ^ 2 + K' ^ 2) * (W.ball n).ℓ ^ 2) := by
  obtain ⟨r, r', h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hc := W.w_pos (by norm_num) n
  have g1 := poly_deficit_bound (W.ball n).ℓ_pos hK h1 h2 h3
  have g2 := poly_deficit_bound (W.ball n).ℓ_pos hK' h4 h5 h6
  have e : 9 / 2 * (((R / 6) ^ 2 + K' ^ 2) * (W.ball n).ℓ ^ 2) * W.w n =
      6 * Real.pi / 5 * ((R / 6) ^ 2 * (W.ball n).ℓ ^ 6) + 6 * Real.pi / 5 * (K' ^ 2 * (W.ball n).ℓ ^ 6) := by
    rw [w, Unification.Geometry.SmallBall.areaDeficitCoefficient_four]; ring
  change |_ + W.w n * _| ≤ _ at g1 g2
  rw [← mul_le_mul_iff_left₀ hc, ← abs_of_pos hc, ← abs_mul, abs_of_pos hc, sub_mul, add_mul,
    div_mul_cancel₀ _ hc.ne', e, ← div_div, div_mul_cancel₀ _ hc.ne']
  rw [abs_le] at *
  constructor <;> linarith [g1.1, g1.2, g2.1, g2.2, h7.1, h7.2]

/-- **`Area` for a curvature.** The balls shrink to the point, `G` is the Einstein tensor of a curvature `P`, and in
each frame the links count area in that frame's own slice, to within an error small against the ball's weight. -/
theorem area_of_slices (P : PointCurvature 4) (hG : W.G = P.einstein) {K' : ℝ} (hlam : ∀ n, W.lam n = 3 * K')
    (hℓ : Tendsto (fun n => (W.ball n).ℓ) atTop (𝓝 0)) {τ : ℕ → (Fin 4 → ℝ) → ℝ}
    (hτ : Vanishes fun n u => τ n u / W.w n)
    (h : ∀ u, IsRestFrame u → ∀ᶠ n in atTop, W.LossIsArea n (sliceScalar P u) K' (τ n u) u) : W.Area := fun u hu => by
  have hsq : Tendsto (fun n => (W.ball n).ℓ ^ 2) atTop (𝓝 0) := by simpa using hℓ.pow 2
  have hwin : ∀ c : ℝ, ∀ᶠ n in atTop, 16 * |c| * (W.ball n).ℓ ^ 2 ≤ 1 := fun c => by
    have : Tendsto (fun n => 16 * |c| * (W.ball n).ℓ ^ 2) atTop (𝓝 0) := by simpa using hsq.const_mul (16 * |c|)
    exact this.eventually (ge_mem_nhds (by norm_num))
  refine squeeze_zero_norm' ?_ (show Tendsto (fun n => τ n u / W.w n +
    9 / 2 * (((sliceScalar P u / 6) ^ 2 + K' ^ 2) * (W.ball n).ℓ ^ 2)) atTop (𝓝 0) by
      simpa using (hτ u hu).add ((hsq.const_mul ((sliceScalar P u / 6) ^ 2 + K' ^ 2)).const_mul (9 / 2)))
  filter_upwards [hwin _, hwin K', h u hu] with n hK hK' hn
  rw [Real.norm_eq_abs, areaErr, hlam, hG, ← mul_div_cancel_left₀ (u ⬝ᵥ (P.einstein *ᵥ u)) two_ne_zero,
    ← gauss_scalar P hu.1]
  exact W.curvature_of_loss hK hK' hn

end Slices

/-! ## A static metric: the rate of time -/

section Static

open Unification.Geometry Unification.Geometry.StaticEinstein
open Unification.Geometry.StaticRicci (staticOf ev_g)

variable {n : ℕ}

/-- The frame of a clock at rest in `staticOf U`: `diag(N, 1, …, 1)`. -/
def frameScale (N : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := diagonal (Fin.cons N fun _ => 1)

theorem g_frame (U : Scalar (n + 1)) (p : Vec (n + 1)) : atPoint p (staticOf U).g =
    frameScale (ev p (lapse U)) * minkowskiMatrix (n + 1) * frameScale (ev p (lapse U)) := by
  have hN := exp_two (U := U) p
  ext a b
  rw [frameScale, minkowskiMatrix, diagonal_mul_diagonal, diagonal_mul_diagonal]
  show ev p ((staticOf U).g a b) = _
  rw [ev_g]
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;> rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
  · simp [ConformalFRW.δ, hN]; ring
  · simp [ConformalFRW.δ, Fin.succ_ne_zero, (Fin.succ_ne_zero j).symm]
  · simp [ConformalFRW.δ, Fin.succ_ne_zero]
  · by_cases hij : i = j
    · subst hij; simp [ConformalFRW.δ, Fin.succ_ne_zero]
    · simp [ConformalFRW.δ, Fin.succ_ne_zero, hij]

/-- **The rate of time.** If `G` and `T` are the curvature and the stress of a static metric with flat links, read by
a clock at rest at `p`, then that clock's rate obeys the lapse equation, with the cuts' own `Λ`. -/
theorem static_order_face {A M : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)] [∀ n, Fintype (M n)]
    [∀ n, DecidableEq (M n)] (W : Whole (n + 1) A M) (h : W.Einstein) {U : Scalar (n + 1)}
    (hU0 : D 0 U = 0) (p : Vec (n + 1)) (Tc : Tensor (n + 1))
    (hG : atPoint p (ricci (staticOf U)) -
        ((1 / 2 : ℝ) * ev p (scalarCurvature (staticOf U))) • atPoint p (staticOf U).g =
          frameScale (ev p (lapse U)) * W.G * frameScale (ev p (lapse U)))
    (hT : atPoint p Tc = frameScale (ev p (lapse U)) * W.T * frameScale (ev p (lapse U))) :
    ∃ Λ : ℝ, Tendsto W.lam atTop (𝓝 Λ) ∧ ((n : ℝ) - 1) * lap (lapse U) p = ev p (lapse U) *
      (W.α * (((n : ℝ) - 2) * (ev p (Tc 0 0) / ev p (lapse U) ^ 2) + ∑ i : Fin n, ev p (Tc i.succ i.succ)) -
        2 * Λ) := by
  obtain ⟨Λ, hl, hE⟩ := h
  refine ⟨Λ, hl, lapse_equation hU0 ?_⟩
  rw [hG, g_frame U p, hT, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add, hE,
    Matrix.mul_smul, Matrix.smul_mul]

end Static

end Whole

end

end Unification.RegistrationCore
