import Unification.PrimeSphere
import Unification.PrimeGauge
import Unification.CubeDynamics

/-!
# A compact family in the same prime Hilbert space

A d-channel bilateral sequence supplies one quarter-circle phase for
each prime. The square norm in every bin is that of the prescribed
von Mangoldt preparation. Nonprime entries remain fixed. The choice of
which prime carries which coordinate is part of the construction.
-/

noncomputable section
namespace Unification.PrimeTransport

open PrimeOrbitStates ChannelBound

variable {d : ℕ} [NeZero d]

def phase (a : ℝ) (x : CubeRecord d) (n : ℕ) : ℂ :=
  if hp : n.Prime then
    let ji := (slots d).symm ⟨n,hp⟩
    gauge a ji.1 ji.2 * turn (x ji.1 ji.2)
  else 1

theorem phase_unit (a : ℝ) (x : CubeRecord d) (n : ℕ) : ‖phase a x n‖ = 1 := by
  by_cases hp : n.Prime
  · simp only [phase, dite_eq_left hp, norm_mul, gauge_unit, turn_unit, one_mul]
  · simp only [phase, dite_eq_right hp, norm_one]

theorem phase_continuous (a : ℝ) (n : ℕ) :
    Continuous (fun x : CubeRecord d => phase a x n) := by
  by_cases hp : n.Prime
  · simp only [phase, dite_eq_left hp]
    exact continuous_const.mul
      (turn_continuous.comp ((continuous_apply _).comp (continuous_apply _)))
  · simp only [phase, dite_eq_right hp]
    exact continuous_const

variable (σ : ℝ) (h : 1 < σ) (a : ℝ)

/-- Each coordinate rotates a fixed square-summable reference amplitude. -/
def encode (x : CubeRecord d) : State :=
  ⟨fun n => prepared σ h n * phase a x n, by
    apply memℓp_gen
    simpa only [norm_mul, phase_unit, mul_one] using
      (lp.hasSum_norm (p := 2) (by norm_num) (prepared σ h)).summable⟩

theorem encode_entry (x : CubeRecord d) (j : ℤ) (i : Fin d) :
    encode σ h a x (slots d (j,i)).val =
      prepared σ h (slots d (j,i)).val * (gauge a j i * turn (x j i)) := by
  change _ * phase a x (slots d (j,i)).val = _
  have hs : (slots d).symm ⟨(slots d (j,i)).val, (slots d (j,i)).property⟩ = (j,i) :=
    (slots d).symm_apply_apply _
  simp only [phase, dite_eq_left (slots d (j,i)).property, hs]

theorem encode_magnitude (x : CubeRecord d) (n : ℕ) :
    ‖encode σ h a x n‖ = ‖prepared σ h n‖ := by
  change ‖prepared σ h n * phase a x n‖ = _
  rw [norm_mul, phase_unit, mul_one]

theorem encode_norm (x : CubeRecord d) : ‖encode σ h a x‖ = ‖prepared σ h‖ :=
  sphere_norm _ _ (encode_magnitude σ h a x)

theorem encode_continuous : Continuous (encode (d := d) σ h a) := by
  apply sphere_continuous (prepared σ h) _ _ (encode_magnitude σ h a)
  intro n
  exact continuous_const.mul (phase_continuous a n)

theorem encode_injective : Function.Injective (encode (d := d) σ h a) := by
  intro x y he
  funext j i
  have hs := congrArg (fun z : State => z (slots d (j,i)).val) he
  dsimp only at hs
  rw [encode_entry, encode_entry] at hs
  have hg : gauge a j i ≠ 0 := norm_ne_zero_iff.mp (by rw [gauge_unit]; exact one_ne_zero)
  exact turn_injective (mul_left_cancel₀ hg
    (mul_left_cancel₀ (prepared_prime_ne_zero σ h _) hs))

/-- The strong Hilbert topology on the image, with its inherited metric. -/
def carrier (d : ℕ) [NeZero d] : Set State := Set.range (encode (d := d) σ h a)

theorem carrier_compact (d : ℕ) [NeZero d] : IsCompact (carrier σ h a d) :=
  isCompact_range (encode_continuous σ h a)

def chart (d : ℕ) [NeZero d] : CubeRecord d ≃ₜ ↥(carrier σ h a d) :=
  ((encode_continuous σ h a).isClosedEmbedding (encode_injective σ h a)).isEmbedding.toHomeomorph

theorem chart_apply (x : CubeRecord d) : (chart σ h a d x).val = encode σ h a x := rfl

end Unification.PrimeTransport

#print axioms Unification.PrimeTransport.phase_unit
#print axioms Unification.PrimeTransport.phase_continuous
#print axioms Unification.PrimeTransport.encode_entry
#print axioms Unification.PrimeTransport.encode_magnitude
#print axioms Unification.PrimeTransport.encode_norm
#print axioms Unification.PrimeTransport.encode_continuous
#print axioms Unification.PrimeTransport.encode_injective
#print axioms Unification.PrimeTransport.carrier_compact
#print axioms Unification.PrimeTransport.chart_apply
