import Unification.BlackHole
import Unification.RegistrationSpine.Access

/-!
# A finite remaining budget during infall versus static time dilation

The radius and both notions of time belong to the Schwarzschild model.
No geometry is inferred from the registration bound.
-/

namespace Unification.RegistrationSpine.Access
open BlackHole Filter Set
open scoped Topology

/-- At every fixed exterior radius any positive proper duration is attained.
This says nothing about whether the registrar actually writes. -/
theorem static_duration {rs r : ℝ} (hrs : 0 < rs) (hr : rs < r)
    (S : StaticRegistrar rs r) (a : ℝ) {ε : ℝ} (pos : 0 < ε) :
    ∃ b, a < b ∧ S.clock.ownTime b - S.clock.ownTime a = ε := by
  have hp := redshift_pos hrs hr
  refine ⟨a + ε / redshift rs r,lt_add_of_pos_right _ (div_pos pos hp),?_⟩
  rw [S.static_proper_time, add_sub_cancel_left, mul_div_cancel₀ _ hp.ne']

/-- At the very same exterior point on an infall, coordinate duration
from r₁ can exceed any demand while remaining proper time to crossing is
positive and below any chosen resolution. -/
theorem infall_window (pc : PhysicalConstants) {M r₁ r₀ : ℝ}
    (hM : 0 < M) (hr₁ : schwarzschildRadius pc M < r₁) (hr₁₀ : r₁ < r₀)
    (L : ℝ) {ε : ℝ} (pos : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < horizonCycloidAngle (schwarzschildRadius pc M) r₀ ∧
      infallRadius r₀ η ∈ Ioo (schwarzschildRadius pc M) r₁ ∧
      L < (∫ u in infallRadius r₀ η..r₁, infallCoordTimeIntegrand pc M r₀ u) ∧
      horizonProperTime pc M r₀ - infallProperTime pc M r₀ η ∈ Ioo 0 ε := by
  let rs := schwarzschildRadius pc M
  let z := horizonCycloidAngle rs r₀
  have hrs : 0 < rs := schwarzschildRadius_pos pc hM
  have hr : rs < r₀ := hr₁.trans hr₁₀
  have h0 := hrs.trans hr
  have hz : z ∈ Ioo 0 Real.pi := horizonCycloidAngle_mem_Ioo hrs hr
  have rad : Tendsto (infallRadius r₀) (𝓝[<] z) (𝓝 rs) := by
    have c : Continuous (infallRadius r₀) := by unfold infallRadius; fun_prop
    have t := (c.tendsto z).mono_left (nhdsWithin_le_nhds (s := Iio z))
    rw [show infallRadius r₀ z = rs from infallRadius_horizon hrs hr] at t
    exact t
  have ang : ∀ᶠ η in 𝓝[<] z, η ∈ Ioo 0 z :=
    (eventually_gt_nhds hz.1).filter_mono (nhdsWithin_le_nhds (s := Iio z)) |>.and self_mem_nhdsWithin
  have out : ∀ᶠ η in 𝓝[<] z, rs < infallRadius r₀ η := by
    filter_upwards [ang] with η he
    exact (infallRadius_horizon hrs hr).symm.trans_lt
      (infallRadius_strictAntiOn h0 ⟨he.1.le,(he.2.trans hz.2).le⟩ ⟨hz.1.le,hz.2.le⟩ he.2)
  have right : Tendsto (infallRadius r₀) (𝓝[<] z) (𝓝[>] rs) :=
    tendsto_nhdsWithin_iff.mpr ⟨rad,out⟩
  have large := ((infall_coord_time_tendsto_atTop pc hM hr₁ hr₁₀).comp right).eventually
    (eventually_gt_atTop L)
  have c : Continuous (infallProperTime pc M r₀) := by unfold infallProperTime; fun_prop
  have near := ((c.tendsto z).mono_left (nhdsWithin_le_nhds (s := Iio z))).eventually
    (eventually_gt_nhds (sub_lt_self _ pos))
  obtain ⟨η,he,ho,hu,hl,hn⟩ :=
    (ang.and (out.and ((rad.eventually (eventually_lt_nhds hr₁)).and (large.and near)))).exists
  refine ⟨η,he.1,he.2,⟨ho,hu⟩,hl,sub_pos.mpr ?_,?_⟩
  · exact infallProperTime_strictMonoOn pc hM h0 ⟨he.1.le,(he.2.trans hz.2).le⟩
      ⟨hz.1.le,hz.2.le⟩ he.2
  · exact sub_lt_comm.mp hn

end Unification.RegistrationSpine.Access
#print axioms Unification.RegistrationSpine.Access.static_duration
#print axioms Unification.RegistrationSpine.Access.infall_window
