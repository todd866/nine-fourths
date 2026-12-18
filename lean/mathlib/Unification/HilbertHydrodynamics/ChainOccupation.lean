import Unification.HilbertHydrodynamics.ChainStep
import Unification.HilbertHydrodynamics.ChainEstimate
import Unification.HilbertHydrodynamics.ChainInterference
import Unification.HilbertHydrodynamics.BandMoments

/-!
# All occupation levels from two onwards

Choose one tick of prime two. Place the cavity at label 2, the
outward stream at labels 3,5,... and the inward stream at 4,6,...
The coordinates in Ports are amplitudes in units of square-root energy.
-/

noncomputable section
namespace HilbertSpine.Chain
open Scattering Observation Bath Unification.Primes Filter Topology

def two : Nat.Primes := ⟨2, Nat.prime_two⟩
def three : Nat.Primes := ⟨3, Nat.prime_three⟩

def level (k : ℕ) := Band.level two 0 k

theorem level_log (k : ℕ) : level k = Real.log ((k : ℝ) + 2) := by
  rw [level, Band.level_eq, Band.size, pow_zero]
  congr 1
  ring

theorem level_pos (k : ℕ) : 0 < level k := Band.level_pos two 0 k

theorem high_levels : Tendsto level atTop atTop := by
  simp_rw [funext level_log]
  exact Real.tendsto_log_atTop.comp
    (tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ))
      (fun _ => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)) tendsto_natCast_atTop_atTop)

def phase (k : ℕ) := rotor (period two) (level k)

theorem phase_unit (k : ℕ) : ‖phase k‖ = 1 := rotor_norm _ _

theorem phase_two : phase 0 = 1 := by
  have h : level 0 = modeEnergy two := by norm_num [level_log, modeEnergy, two]
  rw [phase, h]
  exact reference two

theorem phase_three : phase 1 ≠ 1 := by
  have h : level 1 = modeEnergy three := by norm_num [level_log, modeEnergy, three]
  have neq : three ≠ two := by decide
  rw [phase, h]
  intro he
  exact neq ((separated two) (he.trans (show node two two = 1 from reference two).symm))

theorem phase_four : phase 2 = 1 := by
  have e : level 2 = Real.log ((two.val : ℝ)^2) := by norm_num [level_log, two]
  rw [phase, e]
  exact Band.wave_scale two 2

def medium : Medium where
  u j := phase (2*j+1)
  v j := phase (2*j+2)
  h j := (gap j / 12 : ℝ)
  unitU _ := phase_unit _
  unitV _ := phase_unit _

def flat : Medium where
  u _ := 1
  v _ := 1
  h := medium.h
  unitU _ := norm_one
  unitV _ := norm_one

theorem reflection_size (j : ℕ) : ‖medium.h j‖ = gap j / 12 := by
  change ‖((gap j / 12 : ℝ) : ℂ)‖ = _
  rw [Complex.norm_real, Real.norm_of_nonneg (div_pos (gap_pos j) (by norm_num)).le]

theorem all_reflect (j : ℕ) : medium.h j ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [reflection_size]; exact (div_pos (gap_pos j) (by norm_num)).ne')

def physical (k : ℕ) (x : ℂ) : ℂ := x / (Real.sqrt (level k) : ℂ)

theorem physical_sq (k : ℕ) (x : ℂ) :
    ‖physical k x‖ ^ 2 = (level k)⁻¹ * ‖x‖ ^ 2 := by
  rw [physical, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_pow, Real.sq_sqrt (level_pos k).le, inv_mul_eq_div]

theorem energy_unit (k : ℕ) (x : ℂ) : level k * ‖physical k x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [physical_sq, ← mul_assoc, mul_inv_cancel₀ (level_pos k).ne', one_mul]

def energy (P : Ports) :=
  level 0 * ‖physical 0 P.cavity‖ ^ 2 +
    (∑' j, level (2*j+2) * ‖physical (2*j+2) (P.incoming j)‖ ^ 2) +
    ∑' j, level (2*j+1) * ‖physical (2*j+1) (P.outgoing j)‖ ^ 2

theorem energy_eq (P : Ports) : energy P = mass P := by simp only [energy, energy_unit, mass]

def loaded : Ports := ⟨1, fun _ => 0, fun _ => 0⟩

theorem loaded_ok : Admissible loaded ∧ energy loaded = 1 := by
  simp [Admissible, FiniteStream, energy_eq, mass, loaded]

theorem first_return (D : Medium) (z : ℂ) (hv : D.v 0 = 1) :
    (tick D z (tick D z (tick D z loaded))).cavity = third z (D.h 0) (D.u 0) := by
  have h₁ (P : Ports) := (boundary D z P).1
  have h₂ (P : Ports) := (boundary D z P).2
  have h₃ (P : Ports) (j : ℕ) := (interior D z P j).2
  have blank (u : ℂ) : (mix u (0, 0)).2 = 0 := by simp [mix]
  simp only [h₁, h₂, h₃, hv, one_mul, loaded, blank, mul_zero, third]

/-- Holding the reflectors and cavity control fixed while changing
only the propagation phases changes the first observable echo. -/
theorem first_echo_strict {z : ℂ} (hz : z ≠ 0) :
    ‖(tick flat z (tick flat z (tick flat z loaded))).cavity‖ ^ 2 <
    ‖(tick medium z (tick medium z (tick medium z loaded))).cavity‖ ^ 2 := by
  rw [first_return flat z rfl, first_return medium z phase_four]
  exact third_strict hz (div_pos (gap_pos 0) (by norm_num) : 0 < gap 0 / 12)
    (phase_unit 1) phase_three

end HilbertSpine.Chain

#print axioms HilbertSpine.Chain.level_log
#print axioms HilbertSpine.Chain.level_pos
#print axioms HilbertSpine.Chain.high_levels
#print axioms HilbertSpine.Chain.phase_unit
#print axioms HilbertSpine.Chain.phase_two
#print axioms HilbertSpine.Chain.phase_three
#print axioms HilbertSpine.Chain.phase_four
#print axioms HilbertSpine.Chain.reflection_size
#print axioms HilbertSpine.Chain.all_reflect
#print axioms HilbertSpine.Chain.physical_sq
#print axioms HilbertSpine.Chain.energy_unit
#print axioms HilbertSpine.Chain.energy_eq
#print axioms HilbertSpine.Chain.loaded_ok
#print axioms HilbertSpine.Chain.first_return
#print axioms HilbertSpine.Chain.first_echo_strict
