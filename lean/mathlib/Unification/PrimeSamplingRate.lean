import Unification.PrimeTransport
import Unification.BlockSampling

/-!
# The exact channel threshold for the prime transport model

One block contains k successive ticks of the d-channel detector. At
k d real coordinates per block its full two-sided history recovers the
state. Below that threshold every continuous compatible record has an
uncountable fibre. Both assertions concern exact observations on this
carrier, with its prescribed transport law.
-/

noncomputable section
namespace Unification.PrimeTransport

open ChannelBound
open scoped ENNReal

variable (σ : ℝ) (h : 1 < σ) (a : ℝ) {d : ℕ} [NeZero d]

theorem sampled_below_rate {k m : ℕ} (hk : 0 < k) (hm : m < k*d)
    {R : ℤ → ↥(carrier σ h a d) → Fin m → ℝ} (hR : ∀ j, Continuous (R j))
    (he : ∀ j z, R j ((step σ h a d)^[k] z) = R (j+1) z) :
    ∃ z, ¬ {w | ∀ j, R j z = R j w}.Countable := by
  let _ : CompactSpace ↥(carrier σ h a d) := isCompact_iff_compactSpace.mp (carrier_compact σ h a d)
  refine sampled_uncountable (step σ h a d).continuous hk hR he ?_
  rw [step_rate, ← Nat.cast_mul]
  exact Nat.cast_lt.mpr hm

def sampleRead (k : ℕ) (j : ℤ) (z : ↥(carrier σ h a d)) : Fin (k*d) → ℝ :=
  blockRead k d j ((chart σ h a d).symm z)

theorem sampleRead_continuous (k : ℕ) (j : ℤ) :
    Continuous (sampleRead σ h a (d := d) k j) :=
  (blockRead_continuous k d j).comp (chart σ h a d).symm.continuous

theorem sampleRead_step (k : ℕ) (j : ℤ) (z : ↥(carrier σ h a d)) :
    sampleRead σ h a k j ((step σ h a d)^[k] z) = sampleRead σ h a k (j+1) z := by
  obtain ⟨x,rfl⟩ := (chart σ h a d).surjective z
  simp only [sampleRead, step_iterate, Homeomorph.symm_apply_apply, blockRead_step]

/-- The first block records the original detector at ticks zero through k−1. -/
theorem sampleRead_origin (k : ℕ) (z : ↥(carrier σ h a d)) (r : Fin k) (i : Fin d) :
    sampleRead σ h a k 0 z (finProdFinEquiv (r, i)) =
      detector σ h a ((step σ h a d)^[r.val] z) i := by
  obtain ⟨x,rfl⟩ := (chart σ h a d).surjective z
  simp only [sampleRead, Homeomorph.symm_apply_apply, blockRead_pair, zero_mul, zero_add,
    step_iterate, detector_chart]
  let R (t : ℤ) (v : CubeRecord d) (u : Fin d) := (v t u).val
  have ht := reading_iterate (T := cubeShift d) (R := R) (fun _ _ => rfl) 0 r.val x
  simpa only [R, zero_add] using (congrFun ht i).symm

theorem sampleRead_faithful {k : ℕ} (hk : 0 < k) {z w : ↥(carrier σ h a d)}
    (he : ∀ j, sampleRead σ h a k j z = sampleRead σ h a k j w) : z = w :=
  (chart σ h a d).symm.injective (blockRead_faithful hk he)

theorem sampled_at_rate (d : ℕ) [NeZero d] {k : ℕ} (hk : 0 < k) :
    ∃ R : ℤ → ↥(carrier σ h a d) → Fin (k*d) → ℝ,
      (∀ j, Continuous (R j)) ∧
      (∀ j z, R j ((step σ h a d)^[k] z) = R (j+1) z) ∧
      Function.Injective (fun z j => R j z) := by
  refine ⟨sampleRead σ h a k, sampleRead_continuous σ h a k, sampleRead_step σ h a k, ?_⟩
  intro z w he
  exact sampleRead_faithful σ h a hk (fun j => congrFun he j)

end Unification.PrimeTransport

#print axioms Unification.PrimeTransport.sampled_below_rate
#print axioms Unification.PrimeTransport.sampleRead_continuous
#print axioms Unification.PrimeTransport.sampleRead_step
#print axioms Unification.PrimeTransport.sampleRead_origin
#print axioms Unification.PrimeTransport.sampleRead_faithful
#print axioms Unification.PrimeTransport.sampled_at_rate
