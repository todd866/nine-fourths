import Unification.PrimePulse
import Unification.PrimeExchangeUnique
import Unification.PrimeTransportSpine

/-!
# From the local equations to one sampled step

The first matching is active for π time units, then the complementary
matching is active for π more. The preparation, choice of neighbours
and switching times are prescribed. The second matching takes as input
the angles left by the first. The update at the end is evaluated in
Hilbert space before it is identified with the shift.
-/

noncomputable section
namespace Unification.PrimeTransport.Exchange

open PrimeOrbitStates ChannelBound Real MeanDimension
open scoped ENNReal

variable {d : ℕ} [NeZero d] (σ : ℝ) (h : 1 < σ) (a : ℝ)

/-- Any solution on one active prime edge gives this same complex value,
with the mean angle held fixed and the prepared action as baseline. -/
theorem component_forced (x : CubeRecord d) (f : ℤ → ℤ) (j : ℤ) (i : Fin d)
    (q J : ℝ → ℝ) (t : ℝ) :
    let n := (slots d (j,i)).val
    let m := partner d f n
    let c := stiffness σ n m
    let θ := liftPhase x n
    let φ := liftPhase x m
    q 0 = θ - φ → J 0 = 0 →
    (∀ s, HasDerivAt q (J s / c) s) → (∀ s, HasDerivAt J (-c * q s) s) →
    (√(weight σ n + J t) : ℂ) * (frame d a n *
      Complex.exp ((((θ+φ)/2 + q t / 2 : ℝ) : ℂ) * Complex.I)) =
      pulse σ h a f x t n := by
  intro n m c θ φ hq0 hJ0 hq hJ
  have hc : 0 < c := by
    unfold c m n
    rw [partner_slot]
    exact stiffness_pos σ j (f j) i
  obtain ⟨e₁,e₂⟩ := exchange_unique c θ φ hc q J hq0 hJ0 hq hJ
  rw [e₁,e₂]
  rfl

def cycle (x : CubeRecord d) (t : ℝ) : State :=
  if t ≤ π then pulse σ h a firstPair x t
  else pulse σ h a secondPair (reindex firstPair x) (t-π)

theorem cycle_continuous (d : ℕ) [NeZero d] :
    Continuous (fun y : CubeRecord d × ℝ => cycle σ h a y.1 y.2) := by
  have hp : Continuous (fun y : CubeRecord d × ℝ => (reindex firstPair y.1, y.2-π)) :=
    ((reindex_continuous (d := d) firstPair).comp continuous_fst).prodMk
      (continuous_snd.sub continuous_const)
  have hc := (pulse_continuous σ h a secondPair d).comp hp
  unfold Function.comp at hc
  unfold cycle
  refine (pulse_continuous σ h a firstPair d).if_le hc continuous_snd
    (continuous_const (y := π)) ?_
  intro y hy
  change y.2 = π at hy
  rw [hy, sub_self, pulse_pi, pulse_zero]

theorem cycle_norm (x : CubeRecord d) (t : ℝ) :
    ‖cycle σ h a x t‖ ^ 2 = ∑' n, weight σ n := by
  unfold cycle
  split
  · exact pulse_norm σ h a firstPair firstPair_involutive _ _
  · exact pulse_norm σ h a secondPair secondPair_involutive _ _

theorem cycle_start (x : CubeRecord d) : cycle σ h a x 0 = encode σ h a x := by
  rw [cycle, ite_eq_left pi_pos.le, pulse_zero]

theorem cycle_switch (x : CubeRecord d) :
    cycle σ h a x π = encode σ h a (reindex firstPair x) := by
  rw [cycle, ite_eq_left le_rfl, pulse_pi]

theorem cycle_end (x : CubeRecord d) :
    cycle σ h a x (2*π) = encode σ h a (cubeShift d x) := by
  rw [cycle, ite_eq_right (by linarith [pi_pos] : ¬2*π ≤ π), show 2*π-π = π by ring,
    pulse_pi, reindex_layers]

def sampled (z : ↥(carrier σ h a d)) : ↥(carrier σ h a d) :=
  ⟨cycle σ h a ((chart σ h a d).symm z) (2*π),
    ⟨_, (cycle_end σ h a ((chart σ h a d).symm z)).symm⟩⟩

theorem sampled_eq (d : ℕ) [NeZero d] :
    sampled σ h a (d := d) = (step σ h a d : ↥(carrier σ h a d) → ↥(carrier σ h a d)) := by
  funext z
  obtain ⟨x,rfl⟩ := (chart σ h a d).surjective z
  apply Subtype.ext
  simp only [sampled, Homeomorph.symm_apply_apply, cycle_end, step_chart, chart_apply]

theorem sampled_rate (d : ℕ) [NeZero d] :
    mdim (sampled σ h a (d := d)) = (d : ℝ≥0∞) := by
  rw [sampled_eq, step_rate]

theorem sampled_reversible (d : ℕ) [NeZero d] :
    Function.LeftInverse (step σ h a d).symm (sampled σ h a) ∧
    Function.RightInverse (step σ h a d).symm (sampled σ h a) := by
  rw [sampled_eq]
  exact ⟨(step σ h a d).symm_apply_apply, (step σ h a d).apply_symm_apply⟩

end Unification.PrimeTransport.Exchange

#print axioms Unification.PrimeTransport.Exchange.component_forced
#print axioms Unification.PrimeTransport.Exchange.cycle_continuous
#print axioms Unification.PrimeTransport.Exchange.cycle_norm
#print axioms Unification.PrimeTransport.Exchange.cycle_start
#print axioms Unification.PrimeTransport.Exchange.cycle_switch
#print axioms Unification.PrimeTransport.Exchange.cycle_end
#print axioms Unification.PrimeTransport.Exchange.sampled_eq
#print axioms Unification.PrimeTransport.Exchange.sampled_rate
#print axioms Unification.PrimeTransport.Exchange.sampled_reversible
