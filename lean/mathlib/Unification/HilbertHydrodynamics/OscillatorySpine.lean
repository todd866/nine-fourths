import Unification.HilbertHydrodynamics.ArrowTransfer
import Unification.HilbertHydrodynamics.BandTransport
import Unification.HilbertHydrodynamics.ClockOctaves
import Unification.HilbertHydrodynamics.ClockSpine
import Unification.HilbertHydrodynamics.CycleVariation
import Unification.HilbertHydrodynamics.DelayReadout
import Unification.HilbertHydrodynamics.Encounter
import Unification.HilbertHydrodynamics.Hidden
import Unification.HilbertHydrodynamics.ObserverResonance
import Unification.HilbertHydrodynamics.OrbitReadout
import Unification.HilbertHydrodynamics.PrimeOrbitWidth
import Unification.HilbertHydrodynamics.PrimeSpine
import Unification.HilbertHydrodynamics.ReflectingChain
import Unification.HilbertHydrodynamics.ShadowReadout
import Unification.HilbertHydrodynamics.TriadNetwork
import Unification.PrimeAutonomousCascade

/-!
# Oscillatory dynamics, Fourier records and a calibrated clock

This entry connects Hilbert hydrodynamics to the record and exchange
proofs. See PrimeTransport.Exchange.positive_requires_excursion for the
two-port energy constraint and PrimeTransport.Exchange.sharp_error for
the optimal noisy forecast conditional on an entire recorded past.
The two results below compare the spatial cutoff in the detector model
with the existing cubic storage protocol. That protocol counts all
component slots including redundancy. It gives no lower bound on the
information needed for a particular inference.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Filter Set
open scoped Topology

variable (σ : ℝ) (h : 1 < σ) (b g ω γ : ℝ)

/-- Radius 10 is the first even radius with a separating trace. In
the specified storage protocol its full cube has 3 · 21³ slots. -/
theorem clock_protocol_iff (hb : b ≠ 0) (hg : g ≠ 0) (n : ℕ) {T : ℝ} (hT : 0 < T) :
    Function.Injective (fun s : ℝ => fun t : ↥(Ioo 0 T) =>
      (approximation b g ω γ (primeBand σ h s,0,0) n t).2.1) ↔
      27783 ≤ HilbertSpine.count (2*n) := by
  rw [clock_cutoff_iff σ h b g ω γ hb hg n hT, count_eq]
  constructor
  · intro hn
    change (21 : ℕ) ^ 3 * 3 ≤ _
    exact Nat.mul_le_mul_right 3 (Nat.pow_le_pow_left (by omega) 3)
  · intro hc
    by_contra hn
    have hu := Nat.mul_le_mul_right 3
      (Nat.pow_le_pow_left (show 2 * (2 * n) + 1 ≤ 17 by omega) 3)
    omega

/-- Under the stated rate and balance laws the full storage count has
the K41 scaling, while the clock in the largest even subcube eventually
separates all exact preparation times. The laws concern the prescribed
cutoff, independently of the dynamics of the shear. -/
theorem clock_at_record_scale (hb : b ≠ 0) (hg : g ≠ 0) {T : ℝ} (hT : 0 < T)
    (K : ℝ → ℝ) (rateLaw : ℝ → ℝ → ℝ)
    (hbal : ∀ᶠ z in atTop, 0 < K z ∧
      rateLaw z (K z) = z * (K z) ^ (2 / 3 : ℝ) ∧ rateLaw z (K z) = (K z) ^ 2) :
    Tendsto (fun z => (HilbertSpine.count ⌊K z⌋₊ : ℝ) / z ^ (9 / 4 : ℝ)) atTop (𝓝 24) ∧
    ∀ᶠ z in atTop, Function.Injective (fun s : ℝ => fun t : ↥(Ioo 0 T) =>
      (approximation b g ω γ (primeBand σ h s,0,0) (⌊K z⌋₊ / 2) t).2.1) := by
  obtain ⟨hcut,hcount⟩ := record_scaling K rateLaw hbal
  refine ⟨hcount, ?_⟩
  filter_upwards [hcut.eventually (eventually_ge_atTop 10)] with z hz
  apply (clock_cutoff_iff σ h b g ω γ hb hg _ hT).mpr
  change 10 ≤ ⌊K z⌋₊ at hz
  omega

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.clock_protocol_iff
#print axioms HilbertSpine.ShearSector.clock_at_record_scale
