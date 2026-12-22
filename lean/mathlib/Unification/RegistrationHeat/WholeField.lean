import Unification.RegistrationHeat.Whole
import Unification.RegistrationHeat.LapseRate
import Unification.RegistrationHeat.LinkGaussian

/-!
# One metric for every point: the field equation with one `Λ`

**Given.** One metric `m` and one stress `T` on a connected open chart. At each point `p` a whole (`Whole`), whose `G`
is the Einstein tensor of `m` and whose `T` is the stress, both read in a Lorentz frame `F p`, with one coupling `α`.

**Assumed.** `Whole.Area`, `Whole.Charge` and `Whole.OneTemperature` at every point, and that the stress is conserved.

**Proved.** `Whole.field_equation`: `G + Λ g = α T` on the chart with one number `Λ`, and at every point the cuts' own
values of the cosmological term tend to it.

**The metric from the exchange.** `exchangeMetric S U` is the zero-shift metric `−e^{2U} (dx⁰)² + gaussMetric S`.
INPUT: a field `S` of positive-definite 3×3 covariances at every point of `ℝ⁴` (six smooth functions), the Gaussian law of
the link direction, a smooth `U`, and zero shift. READING: `S` is the exchange that leaves no record (premise 18) and
`e^U` the clock rate (premise 1). Every positive-definite 3-metric `h` is `gaussMetric ((π/2) adj h)`, so the spatial
metric is the covariance re-expressed as areas. `exchangeMetric`: smooth, since `adj S` is polynomial and `det S > 0`.
`exchange_links`: Lorentzian at each point, with the squared areas of planes in `dx⁰ = 0` the squared link counts of the
Gaussian exchange `S p`, uniquely among positive-definite 3×3 forms. `exchangeMetric_unique`: the only zero-shift metric
with lapse `e^U` and these counts. `field_equation_of_exchange`: `field_equation` at this metric, with the slice counts.
`exchangeMetric_iso`: the isotropic exchange `(π/2) 1` gives `staticOf U` (`static_order_face` applies when `U` does not
depend on `x⁰` and its hypotheses hold); `exchangeMetric_flat`: with `U = 0`, the Minkowski metric.

**Not shown.** The lapse equation for curved links, any tie from `S` to the cuts' `Area`, or three dimensions of space.
-/

namespace Unification.RegistrationCore.Whole

open Matrix Filter Topology
open Unification.Jacobson (minkowskiMatrix)
open Unification.EntanglementEquilibrium Unification.Geometry

/-- **The field equation.** -/
theorem field_equation {d : ℕ} (hd : 2 ≤ d) {s : Set (Vec d)} (hs : IsOpen s) (hconn : IsPreconnected s)
    {m : Metric d} {T : Tensor d} (hT : T.IsSymm) {α : ℝ}
    {A M : Vec d → ℕ → Type*} [∀ p n, Fintype (A p n)] [∀ p n, DecidableEq (A p n)] [∀ p n, Fintype (M p n)]
    [∀ p n, DecidableEq (M p n)] (W : ∀ p, Whole d (A p) (M p))
    (F : Vec d → Matrix (Fin d) (Fin d) ℝ)
    (hF : ∀ p ∈ s, IsUnit (F p) ∧ (F p)ᵀ * atPoint p m.g * F p = minkowskiMatrix d)
    (hWG : ∀ p ∈ s, (W p).G = (F p)ᵀ * atPoint p (Curvature.einsteinTrace m) * F p)
    (hWT : ∀ p ∈ s, (W p).T = (F p)ᵀ * atPoint p T * F p) (hα : ∀ p ∈ s, (W p).α = α)
    (area : ∀ p ∈ s, (W p).Area) (charge : ∀ p ∈ s, (W p).Charge) (one : ∀ p ∈ s, (W p).OneTemperature)
    (hcons : ∀ p ∈ s, ∀ b, ev p (divTensor m T b) = 0) :
    ∃ Λ : ℝ, (∀ p ∈ s, Tendsto (W p).lam atTop (𝓝 Λ)) ∧ ∀ p ∈ s, ∀ a b,
      ev p (Curvature.einsteinTrace m a b) + Λ * ev p (m.g a b) = α * ev p (T a b) := by
  have hE := fun p (hp : p ∈ s) => (W p).einstein hd (area p hp) (charge p hp)
    ((W p).spent_of_oneTemperature hd (charge p hp) (one p hp))
  choose! L hL using hE
  have hB : SmallBallStationarityOn s m T α L := ⟨hT, fun p hp => by
    refine ⟨F p, fun _ _ => L p, (hF p hp).1, (hF p hp).2, fun _ _ => tendsto_const_nhds, fun u hu => ?_⟩
    have e : (F p)ᵀ * atPoint p (Curvature.einsteinTrace m - C (d := d) α • T) * F p =
        (W p).G - (W p).α • (W p).T := by
      rw [show atPoint p (Curvature.einsteinTrace m - C (d := d) α • T) =
        atPoint p (Curvature.einsteinTrace m) - α • atPoint p T by ext a b; simp [atPoint],
        hWG p hp, hWT p hp, hα p hp, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    simp only [e, (W p).quad_of_eq (hL p hp).2 hu, sub_self]
    exact tendsto_const_nhds⟩
  obtain ⟨f, hf, hEq⟩ := chart_equation_of_small_ball_limit hd hB
  obtain ⟨Λ, hΛ⟩ := cosmologicalTerm_constant_on_chart_of_small_ball_limit_ofSecondBianchi hd hs hconn hB hcons
  refine ⟨Λ, fun p hp => hΛ p hp ▸ (hL p hp).1, fun p hp a b => ?_⟩
  have h := hEq p hp a b
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, hf p hp, hΛ p hp] at h
  simpa using h

/-! ## The metric built from the exchange -/

noncomputable section Exchange

open MeasureTheory ProbabilityTheory
open scoped Real ContDiff
open StaticEinstein (lapse ev_lapse lapse_pos)
open StaticRicci (staticOf ev_g)
open LinkCrofton (linkCount)
open LinkGaussian (gaussMetric gaussMetric_posDef gaussLinks_metric)
open LapseRate (assemble)
open AreaMetricLorentz (IsLorentzian)

variable (S : Matrix (Fin 3) (Fin 3) (Scalar 4)) (U : Scalar 4) (hS : ∀ p, (S.map (ev p)).PosDef)

/-- INPUT: the Gaussian law of the link direction at `p`; its covariance is `S p` when that is positive semidefinite. -/
def exchangeLinks (p : Vec 4) : Measure (Fin 3 → ℝ) := (multivariateGaussian 0 (S.map (ev p))).map WithLp.ofLp

theorem ev_det (p : Vec 4) : ev p S.det = (S.map (ev p)).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply]

/-- `√(2/π) / √det S`, smooth because `det S > 0`. -/
def gaussScale : Scalar 4 :=
  ⟨fun p => √(2 / π) / √(ev p S.det), by
    have hd p : 0 < ev p S.det := by rw [ev_det]; exact (hS p).det_pos
    exact contDiff_const.div ((show ContDiff ℝ ∞ fun p => ev p S.det from S.det.property).sqrt
      fun p => (hd p).ne') fun p => (Real.sqrt_pos.2 (hd p)).ne'⟩

theorem gaussMetric_ev (p : Vec 4) (a b : Fin 3) :
    gaussMetric (S.map (ev p)) a b = ev p (gaussScale S hS * S.adjugate a b) := by
  have e : (S.map (ev p)).adjugate a b = ev p (S.adjugate a b) := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]; rfl
  rw [map_mul, LinkGaussian.gaussMetric, Matrix.smul_apply, smul_eq_mul, e, ← ev_det]; rfl

/-- `−N² dt² + gaussMetric (S p)` at `p`, with `N = e^U`. -/
def exchangeG (p : Vec 4) : Matrix (Fin 4) (Fin 4) ℝ := assemble (ev p (lapse U)) (gaussMetric (S.map (ev p)))

include hS in
theorem exchangeG_lorentz (p : Vec 4) : IsLorentzian (exchangeG S U p) :=
  LapseRate.isLorentzian_assemble (lapse_pos U p).ne' (gaussMetric_posDef (hS p))

/-- The zero-shift metric of the exchange `S` (positive definite at every point, `hS`) and the clock rate `e^U`. -/
def exchangeMetric : Metric 4 :=
  Metric.ofComponents (exchangeG S U)
    (fun a b => by
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b, rfl⟩
      · simp only [exchangeG, LapseRate.assemble_00]
        exact ((show ContDiff ℝ ∞ fun p => ev p (lapse U) from (lapse U).property).pow 2).neg
      · simp only [exchangeG, LapseRate.assemble_0s]; exact contDiff_const
      · simp only [exchangeG, LapseRate.assemble_s0]; exact contDiff_const
      · simp only [exchangeG, LapseRate.assemble_ss, gaussMetric_ev S hS]
        exact (gaussScale S hS * S.adjugate a b).property)
    (fun p => LapseRate.assemble_symm (by simpa [IsSymm, IsHermitian] using (gaussMetric_posDef (hS p)).1))
    (fun p => by
      obtain ⟨P, hP, e⟩ := exchangeG_lorentz S U hS p
      have hη : (minkowskiMatrix 4).det ≠ 0 := by
        unfold minkowskiMatrix
        rw [det_diagonal]
        exact Finset.prod_ne_zero_iff.2 fun i _ => by split_ifs <;> norm_num
      rw [e, det_mul, det_mul, det_transpose]
      exact mul_ne_zero (mul_ne_zero hP.ne_zero hη) hP.ne_zero)

theorem atPoint_exchangeMetric (p : Vec 4) : atPoint p (exchangeMetric S U hS).g = exchangeG S U p := rfl

/-- **THEOREM** (the metric of the exchange). At each point `exchangeMetric S U` is Lorentzian; every 2-plane in
`dx⁰ = 0` has squared area equal to the squared link count of the Gaussian exchange `S p` through it, and among
positive-definite 3×3 forms only `gaussMetric (S p)` has these; `−g₀₀ = (e^U)²` (by construction); and a Lorentz frame
exists, which meets `hF` of `field_equation` (not `hWG`, `hWT`). READING: the clock at rest runs at `e^U`. -/
theorem exchange_links (p : Vec 4) :
    IsLorentzian (atPoint p (exchangeMetric S U hS).g) ∧
      (∀ u w, AreaMetricLorentz.gram (atPoint p (exchangeMetric S U hS).g) (Fin.cons 0 u) (Fin.cons 0 w) =
        linkCount (exchangeLinks S p) (u ⨯₃ w) ^ 2) ∧
      (∀ h : Matrix (Fin 3) (Fin 3) ℝ, h.PosDef →
        (∀ u w, AreaMetric.gram h u w = linkCount (exchangeLinks S p) (u ⨯₃ w) ^ 2) → h = gaussMetric (S.map (ev p))) ∧
      -((Fin.cons 1 0 : Fin 4 → ℝ) ⬝ᵥ atPoint p (exchangeMetric S U hS).g *ᵥ (Fin.cons 1 0 : Fin 4 → ℝ)) =
        Real.exp (ev p U) ^ 2 ∧
      ∃ F : Matrix (Fin 4) (Fin 4) ℝ, IsUnit F ∧ Fᵀ * atPoint p (exchangeMetric S U hS).g * F = minkowskiMatrix 4 := by
  obtain ⟨P, hP, e⟩ := exchangeG_lorentz S U hS p
  refine ⟨exchangeG_lorentz S U hS p, fun u w => ?_, (gaussLinks_metric (hS p)).2, ?_, P⁻¹,
    (isUnit_iff_isUnit_det _).2 ((isUnit_nonsing_inv_det_iff).2 hP), ?_⟩
  · rw [atPoint_exchangeMetric, exchangeG, LapseRate.slice_gram]; exact (gaussLinks_metric (hS p)).1 u w
  · rw [atPoint_exchangeMetric, exchangeG, LapseRate.static_rate_sq, ev_lapse]
  · have hi : P * P⁻¹ = 1 := mul_nonsing_inv _ hP
    rw [atPoint_exchangeMetric, e, transpose_nonsing_inv]
    calc (Pᵀ)⁻¹ * (Pᵀ * minkowskiMatrix 4 * P) * P⁻¹ = ((Pᵀ)⁻¹ * Pᵀ) * minkowskiMatrix 4 * (P * P⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = minkowskiMatrix 4 := by
          rw [nonsing_inv_mul _ (by rwa [det_transpose]), hi, Matrix.one_mul, Matrix.mul_one]

/-- Two metrics with the same components are equal (the inverse is fixed). -/
theorem metric_ext {d : ℕ} {m m' : Metric d} (h : m.g = m'.g) : m = m' := by
  have hi : m.inv = m'.inv := by
    rw [← inv_eq_right_inv m.inverse, ← inv_eq_right_inv m'.inverse, h]
  cases m; cases m'; cases h; cases hi; rfl

/-- **THEOREM** (and no other). A zero-shift metric with lapse `e^U` and, at every point, a positive-definite slice whose
squared areas are the squared link counts of the exchange `S` (with `hS`) is `exchangeMetric S U`. -/
theorem exchangeMetric_unique {m : Metric 4} {h : Vec 4 → Matrix (Fin 3) (Fin 3) ℝ} (hpd : ∀ p, (h p).PosDef)
    (hm : ∀ p, atPoint p m.g = assemble (Real.exp (ev p U)) (h p))
    (hl : ∀ p u w, AreaMetric.gram (h p) u w = linkCount (exchangeLinks S p) (u ⨯₃ w) ^ 2) : m = exchangeMetric S U hS :=
  metric_ext <| Matrix.ext fun a b => Subtype.ext <| funext fun p => by
    change atPoint p m.g a b = exchangeG S U p a b
    rw [hm p, exchangeG, ev_lapse, (gaussLinks_metric (hS p)).2 _ (hpd p) (hl p)]

/-- **The field equation for the metric of the exchange.** Two conjuncts: squared slice areas = squared link counts at
every point, and `field_equation` at `exchangeMetric S U`. Nothing ties `S` to the cuts' `Area`; `s` is nonempty. -/
theorem field_equation_of_exchange {s : Set (Vec 4)} (hs : IsOpen s) (hconn : IsConnected s)
    {T : Tensor 4} (hT : T.IsSymm) {α : ℝ}
    {A M : Vec 4 → ℕ → Type*} [∀ p n, Fintype (A p n)] [∀ p n, DecidableEq (A p n)] [∀ p n, Fintype (M p n)]
    [∀ p n, DecidableEq (M p n)] (W : ∀ p, Whole 4 (A p) (M p))
    (F : Vec 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hF : ∀ p ∈ s, IsUnit (F p) ∧ (F p)ᵀ * atPoint p (exchangeMetric S U hS).g * F p = minkowskiMatrix 4)
    (hWG : ∀ p ∈ s, (W p).G = (F p)ᵀ * atPoint p (Curvature.einsteinTrace (exchangeMetric S U hS)) * F p)
    (hWT : ∀ p ∈ s, (W p).T = (F p)ᵀ * atPoint p T * F p) (hα : ∀ p ∈ s, (W p).α = α)
    (area : ∀ p ∈ s, (W p).Area) (charge : ∀ p ∈ s, (W p).Charge) (one : ∀ p ∈ s, (W p).OneTemperature)
    (hcons : ∀ p ∈ s, ∀ b, ev p (divTensor (exchangeMetric S U hS) T b) = 0) :
    (∀ p u w, AreaMetricLorentz.gram (atPoint p (exchangeMetric S U hS).g) (Fin.cons 0 u) (Fin.cons 0 w) =
        linkCount (exchangeLinks S p) (u ⨯₃ w) ^ 2) ∧
      ∃ Λ : ℝ, (∀ p ∈ s, Tendsto (W p).lam atTop (𝓝 Λ)) ∧ ∀ p ∈ s, ∀ a b,
        ev p (Curvature.einsteinTrace (exchangeMetric S U hS) a b) + Λ * ev p ((exchangeMetric S U hS).g a b) =
          α * ev p (T a b) :=
  ⟨fun p => (exchange_links S U hS p).2.1,
    field_equation (by norm_num) hs hconn.isPreconnected hT W F hF hWG hWT hα area charge one hcons⟩

/-- The isotropic exchange `(π/2) 1` at every point. -/
def isoExchange : Matrix (Fin 3) (Fin 3) (Scalar 4) := diagonal fun _ => C (π / 2)

theorem isoExchange_ev (p : Vec 4) : isoExchange.map (ev p) = (π / 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  rw [Matrix.map_apply, isoExchange, Matrix.smul_apply, diagonal_apply, Matrix.one_apply]
  split_ifs <;> simp [ConformalFRW.ev_C]

theorem isoExchange_posDef (p : Vec 4) : (isoExchange.map (ev p)).PosDef := by
  rw [isoExchange_ev]; exact PosDef.one.smul (by positivity)

theorem gaussMetric_iso : gaussMetric ((π / 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 1 := by
  obtain ⟨c, hc, hπ⟩ : ∃ c : ℝ, 0 < c ∧ π / 2 = c ^ 2 :=
    ⟨√(π / 2), by positivity, (Real.sq_sqrt (by positivity)).symm⟩
  have h2 : 2 / π = (c ^ 2)⁻¹ := by rw [← hπ, inv_div]
  rw [LinkGaussian.gaussMetric, adjugate_smul, adjugate_one, det_smul, det_one, Fintype.card_fin, smul_smul, h2, hπ,
    Real.sqrt_inv, Real.sqrt_sq hc.le, show (c ^ 2) ^ 3 * 1 = (c ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  convert one_smul ℝ (1 : Matrix (Fin 3) (Fin 3) ℝ) using 2
  field_simp
  ring

/-- **THEOREM** (inhabited). The isotropic exchange `(π/2) 1` with clock rate `e^U` gives `staticOf U`; when `U` does not
depend on `x⁰` and its hypotheses hold, `static_order_face` applies to it. -/
theorem exchangeMetric_iso : exchangeMetric isoExchange U isoExchange_posDef = staticOf U :=
  metric_ext <| Matrix.ext fun a b => Subtype.ext <| funext fun p => by
    change exchangeG isoExchange U p a b = ev p ((staticOf U).g a b)
    rw [ev_g, exchangeG, isoExchange_ev, gaussMetric_iso, StaticEinstein.exp_two]
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a, rfl⟩ <;> rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b, rfl⟩
    · simp [ConformalFRW.δ]
    · simp [ConformalFRW.δ, Fin.succ_ne_zero b, (Fin.succ_ne_zero b).symm]
    · simp [ConformalFRW.δ, Fin.succ_ne_zero a]
    · simp [ConformalFRW.δ, Fin.succ_ne_zero a, Matrix.one_apply, Fin.succ_inj]

/-- **THEOREM**. With `U = 0` the isotropic exchange gives the Minkowski metric. READING: one clock rate everywhere. -/
theorem exchangeMetric_flat (p : Vec 4) : atPoint p (exchangeMetric isoExchange 0 isoExchange_posDef).g =
    minkowskiMatrix 4 := by
  ext a b
  rw [atPoint_exchangeMetric, exchangeG, isoExchange_ev, gaussMetric_iso, ev_lapse, map_zero, Real.exp_zero,
    minkowskiMatrix]
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a, rfl⟩ <;> rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b, rfl⟩
  · simp
  · simp [(Fin.succ_ne_zero b).symm]
  · simp [Fin.succ_ne_zero a]
  · simp [Matrix.one_apply, diagonal_apply, Fin.succ_inj]

end Exchange

end Unification.RegistrationCore.Whole

#print axioms Unification.RegistrationCore.Whole.exchange_links
#print axioms Unification.RegistrationCore.Whole.exchangeMetric_unique
#print axioms Unification.RegistrationCore.Whole.field_equation_of_exchange
#print axioms Unification.RegistrationCore.Whole.exchangeMetric_iso
#print axioms Unification.RegistrationCore.Whole.exchangeMetric_flat
