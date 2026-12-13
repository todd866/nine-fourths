import Unification.RegistrationSpine.ThermalSelection
import Unification.Landauer

/-!
# Free energy of repeat confinement and the cost of a separate reset

Compare two equilibrium free energies at fixed temperature and the
same reference volume. An isothermal fourfold increase in the quadratic
penalty halves each fluctuation scale. The resulting change can be
compared with the Landauer bound for a specified memory transition.
No such memory transition follows from the partition ratio alone.
-/
namespace Unification.RegistrationSpine.ThermalWork
open ThermalSelection DetectorSelection MeasureTheory Real Module Landauer
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

def profile (bath : ThermalBath) (t : ℝ) := exp (-bath.kT⁻¹ * t)

def free (bath : ThermalBath) (r : E → ℝ) :=
  -bath.kT * log (mass μ (profile bath) r)

theorem repeat_cost (bath : ThermalBath) {r : E → ℝ} (h : Built r)
    (z : 0 < mass μ (profile bath) r) :
    free μ bath (copies r) - free μ bath r =
      (finrank ℝ E : ℝ) * (bath.kT * log 2) := by
  rw [free,free,mass_repeat μ _ h,log_mul (by positivity) z.ne',log_inv,log_pow]
  ring

/-- A second-law bound on a separate uniform-bit reset. The number
of bits is part of the hypothesis, not inferred from the probe. -/
theorem reset_comparison (bath : ThermalBath) {r : E → ℝ} (h : Built r)
    (z : 0 < mass μ (profile bath) r) {m : ℕ} (count : finrank ℝ E = m)
    (x : Fin m → Bool) (proc : ThermodynamicProcess (Ω := Fin m → Bool) bath)
    (start : proc.initial = ProbDist.uniformBits m)
    (finish : proc.final = ProbDist.pointMass x) :
    free μ bath (copies r) - free μ bath r ≤ proc.heat := by
  rw [repeat_cost μ bath h z,count]
  exact landauer_m_bit_erasure m x proc start finish

/- Returning to the same energy function cancels the change in state
function. This says nothing about work losses on a real return path. -/
omit [μ.IsAddHaarMeasure] [BorelSpace E] [FiniteDimensional ℂ E] [NormedSpace ℂ E]
    [NormedAddCommGroup E] in
theorem return_difference (bath : ThermalBath) (r s : E → ℝ) :
    (free μ bath s - free μ bath r) + (free μ bath r - free μ bath s) = 0 := by ring

end
end Unification.RegistrationSpine.ThermalWork
#print axioms Unification.RegistrationSpine.ThermalWork.repeat_cost
#print axioms Unification.RegistrationSpine.ThermalWork.reset_comparison
#print axioms Unification.RegistrationSpine.ThermalWork.return_difference
