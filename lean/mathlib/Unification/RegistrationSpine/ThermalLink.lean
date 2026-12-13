import Unification.RegistrationSpine.ThermalPeak

/-!
# When do thermal and phase responses agree?

The dimension test tolerates a bounded multiplicative mismatch.
An explicit two-mode model realizes the calibration on all complete
records. A fixed quadratic trap allows the comparison on the boundary.
-/
namespace Unification.RegistrationSpine.ThermalLink
open ThermalSelection ThermalInterval ThermalBackground DetectorSelection
open DetectorCone RecordCone PhaseArray MeasureTheory Real Module
noncomputable section

section Ratio
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem ratio (w : ℝ → ℝ) {r : E → ℝ} (h : Built r)
    {F : (E → ℝ) → ℝ} (gain : F (copies r) = 16 * F r) (live : F r * mass μ w r ≠ 0) :
    F (copies r) * mass μ w (copies r) / (F r * mass μ w r) =
      16 / (2:ℝ)^finrank ℝ E := by
  rw [gain,mass_repeat μ w h]
  have a := left_ne_zero_of_mul live
  have b := right_ne_zero_of_mul live
  field_simp

/-- Both real and imaginary parts count. Adjacent complex dimensions
multiply the calibration ratio by four, giving sharp open thresholds. -/
theorem tolerance (w : ℝ → ℝ) {r : E → ℝ} (h : Built r)
    {F : (E → ℝ) → ℝ} (gain : F (copies r) = 16 * F r) (live : F r * mass μ w r ≠ 0) :
    F (copies r) * mass μ w (copies r) / (F r * mass μ w r) ∈ Set.Ioo (1/4:ℝ) 4 ↔
      finrank ℂ E = 2 := by
  rw [ratio μ w h gain live,finrank_real_of_complex,pow_mul]
  let d := finrank ℂ E
  change (16:ℝ)/(2^2)^d ∈ Set.Ioo _ _ ↔ d = 2
  constructor
  · rintro ⟨l,u⟩
    rw [lt_div_iff₀ (by positivity)] at l
    rw [div_lt_iff₀ (by positivity)] at u
    have mono := pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2^2)
    have a : 1 < d := by
      by_contra! bad
      have e : ((2:ℝ)^2)^d ≤ (2^2)^1 := mono.monotone bad
      linarith
    have b : d < 3 := by
      by_contra! bad
      have e : ((2:ℝ)^2)^3 ≤ (2^2)^d := mono.monotone bad
      norm_num at e l
      linarith only [l,e]
    omega
  intro eq
  rw [eq]
  norm_num [Set.mem_Ioo]

end Ratio

def profile (β t : ℝ) := exp (-β*t)
def phase := signal (extract frame) FiniteProbe.prepared
abbrev cells := (volume : Measure ℂ).prod (volume : Measure ℂ)

theorem phase_value (v : V) : phase (energy v) = gap v := by
  have e : phase (energy v) = SmallSignal.diagonal FiniteProbe.prepared v := by
    simp only [phase,signal,energy,recover,output,tsum_fintype,term,
      SmallSignal.diagonal,SmallSignal.tangent]
  rw [e,PhaseBalance.diagonal_gap FiniteProbe.prepared_star]
  simp [FiniteProbe.prepared]

/-- Check the coupling on every live attainable record. -/
theorem on_live {β : ℝ} (hb : 0 < β) {r : Plane → ℝ} (hr : Built r)
    (live : phase r ≠ 0) :
    Integrable (fun x => profile β (r x)) cells ∧
      phase r * mass cells (profile β) r = (4*π^2)/β^2 := by
  obtain ⟨v,hv,eq⟩ := represents frame hr
  change energy v = r at eq
  subst r
  rw [phase_value] at live ⊢
  have g := lt_of_le_of_ne (forward hv).2 (Ne.symm live)
  obtain ⟨i,p⟩ := partition hv g hb
  refine ⟨i,?_⟩
  change gap v * Z β v = _
  rw [p]
  field_simp

theorem realized {β : ℝ} (hb : 0 < β) : Agreement cells (profile β) phase := by
  constructor
  · let r := energy (balanced 1)
    have h : Built r := builds frame (balanced_trap (by norm_num : (0:ℝ) < 1)).feasible
    have e : phase r = 1 := by simp [r,phase_value,gap,balanced]
    have n : phase r ≠ 0 := by rw [e]; norm_num
    have m : phase (copies r) ≠ 0 := by
      rw [phase,array_repeat]
      change 16 * phase r ≠ 0
      rw [e]; norm_num
    refine ⟨r,h,?_,?_⟩
    · rw [(on_live hb h n).2]
      positivity
    rw [(on_live (r := copies r) hb (.add (.add h h) (.add h h)) m).2,(on_live hb h n).2]
  exact fun _ h n => (on_live hb h n).1

theorem all_records {β : ℝ} (hb : 0 < β) {b : V} (t : Trap b)
    {r : Plane → ℝ} (hr : Built r) :
    calibrated β b (extract frame r) = phase r := by
  obtain ⟨v,hv,eq⟩ := represents frame hr
  subst r
  rw [recover,calibrated_gap hb t hv]
  exact (phase_value v).symm

end
end Unification.RegistrationSpine.ThermalLink
#print axioms Unification.RegistrationSpine.ThermalLink.ratio
#print axioms Unification.RegistrationSpine.ThermalLink.tolerance
#print axioms Unification.RegistrationSpine.ThermalLink.phase_value
#print axioms Unification.RegistrationSpine.ThermalLink.on_live
#print axioms Unification.RegistrationSpine.ThermalLink.realized
#print axioms Unification.RegistrationSpine.ThermalLink.all_records
