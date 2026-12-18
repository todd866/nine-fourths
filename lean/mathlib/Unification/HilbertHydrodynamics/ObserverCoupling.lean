import Unification.HilbertHydrodynamics.ContinuousReadout
import Unification.HilbertHydrodynamics.ContinuousFront

/-!
# Direct coupling of two full ladders

The two entries are the system and its partner. Both are in the same
real Hilbert space. Hold the mean fixed in the rotating frame and let
the calibrated interaction act on the signed half-difference. The
update has no detector, register, projection or decision variable.
-/

noncomputable section
namespace HilbertSpine.Harmonic
open Unification.BitFromIt.FiniteLifts Filter Topology
open scoped RealInnerProductSpace

def mixPair (m d : l2) : l2 × l2 := (m+d, m-d)

def splitPair : (l2 × l2) ≃ (l2 × l2) where
  toFun w := ((1/2:ℝ) • (w.1+w.2), (1/2:ℝ) • (w.1-w.2))
  invFun w := mixPair w.1 w.2
  left_inv w := by
    apply Prod.ext <;> apply lp.ext <;> funext i <;>
      simp only [mixPair, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> ring
  right_inv w := by
    apply Prod.ext <;> apply lp.ext <;> funext i <;>
      simp only [mixPair, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> ring

theorem split_mix (m d : l2) : splitPair (mixPair m d) = (m,d) :=
  splitPair.apply_symm_apply (m,d)

def coupled (t : ℝ) : (l2 × l2) ≃ (l2 × l2) :=
  splitPair.trans ((Equiv.prodCongr (Equiv.refl l2) (simultaneous t)).trans splitPair.symm)

theorem coupled_mix (m d : l2) (t : ℝ) :
    coupled t (mixPair m d) = mixPair m (stream d t) := by
  change splitPair.symm ((splitPair (mixPair m d)).1, stream (splitPair (mixPair m d)).2 t) = _
  rw [split_mix]
  rfl

theorem coupled_add (w : l2 × l2) (s t : ℝ) :
    coupled t (coupled s w) = coupled (s+t) w := by
  obtain ⟨⟨m,d⟩, rfl⟩ := splitPair.symm.surjective w
  change coupled t (coupled s (mixPair m d)) = coupled (s+t) (mixPair m d)
  rw [coupled_mix, coupled_mix, coupled_mix, stream_add]

theorem coupled_zero (w : l2 × l2) : coupled 0 w = w := by
  obtain ⟨⟨m,d⟩, rfl⟩ := splitPair.symm.surjective w
  change coupled 0 (mixPair m d) = mixPair m d
  rw [coupled_mix, stream_zero]

theorem coupled_inverse (w : l2 × l2) (t : ℝ) : coupled (-t) (coupled t w) = w := by
  rw [coupled_add, add_neg_cancel, coupled_zero]

def jointEnergy (w : l2 × l2) := ‖w.1‖^2 + ‖w.2‖^2

theorem mixed_energy (m d : l2) : jointEnergy (mixPair m d) = 2*(‖m‖^2 + ‖d‖^2) := by
  change ‖m+d‖^2 + ‖m-d‖^2 = _
  rw [norm_add_sq_real, norm_sub_sq_real]
  ring

theorem coupled_energy (w : l2 × l2) (t : ℝ) : jointEnergy (coupled t w) = jointEnergy w := by
  obtain ⟨⟨m,d⟩, rfl⟩ := splitPair.symm.surjective w
  change jointEnergy (coupled t (mixPair m d)) = jointEnergy (mixPair m d)
  rw [coupled_mix, mixed_energy, mixed_energy, stream_norm]

theorem mixed_difference (m d : l2) : (mixPair m d).1 - (mixPair m d).2 = (2:ℝ) • d := by
  change m + d - (m - d) = _
  rw [two_smul]
  abel

theorem coupled_distance (w : l2 × l2) (t : ℝ) :
    dist (coupled t w).1 (coupled t w).2 = dist w.1 w.2 := by
  obtain ⟨⟨m,d⟩, rfl⟩ := splitPair.symm.surjective w
  change dist (coupled t (mixPair m d)).1 (coupled t (mixPair m d)).2 =
    dist (mixPair m d).1 (mixPair m d).2
  rw [coupled_mix, dist_eq_norm, dist_eq_norm, mixed_difference, mixed_difference,
    norm_smul, norm_smul, stream_norm]

theorem coupled_rate (m d : l2) (t : ℝ) :
    HasDerivAt (fun s => (coupled s (mixPair m d)).1) (velocity (stream d t)) t ∧
    HasDerivAt (fun s => (coupled s (mixPair m d)).2) (-velocity (stream d t)) t := by
  simp only [coupled_mix]
  simp only [mixPair]
  exact ⟨((stream_evolves d) t).const_add m, ((stream_evolves d) t).const_sub m⟩

theorem partner_gain {d : l2} (ha : ∀ i, 0 ≤ d i) :
    Tendsto (fun t => ‖(coupled t (mixPair d d)).2‖ ^ 2) atTop (𝓝 (2 * ‖d‖ ^ 2)) := by
  simp only [coupled_mix]
  simpa only [dist_eq_norm, mixPair] using stream_gap ha

theorem mixed_swap (m d : l2) : (mixPair m d).swap = mixPair m (-d) := by
  simp [mixPair, sub_eq_add_neg]

theorem coupled_swap (w : l2 × l2) (t : ℝ) :
    coupled t w.swap = (coupled (-t) w).swap := by
  obtain ⟨⟨m,d⟩, rfl⟩ := splitPair.symm.surjective w
  change coupled t (mixPair m d).swap = (coupled (-t) (mixPair m d)).swap
  rw [mixed_swap, coupled_mix, coupled_mix, mixed_swap, stream_mirror]

theorem local_agreement (m : l2) {d : l2} (ha : ∀ i, 0 ≤ d i) (i : ℕ) :
    Tendsto (fun t => (coupled t (mixPair m d)).1 i) atTop (𝓝 (m i)) ∧
    Tendsto (fun t => (coupled t (mixPair m d)).2 i) atTop (𝓝 (m i)) := by
  have h : Tendsto (fun t => stream d t i) atTop (𝓝 0) := by
    simpa [stdBasis, lp.inner_single_left] using stream_weak ha (stdBasis i)
  simp only [coupled_mix]
  simp only [mixPair, lp.coeFn_add, lp.coeFn_sub, Pi.add_apply, Pi.sub_apply]
  exact ⟨by simpa only [add_zero] using h.const_add (m i),
    by simpa only [sub_zero] using h.const_sub (m i)⟩

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.split_mix
#print axioms HilbertSpine.Harmonic.coupled_mix
#print axioms HilbertSpine.Harmonic.coupled_add
#print axioms HilbertSpine.Harmonic.coupled_zero
#print axioms HilbertSpine.Harmonic.coupled_inverse
#print axioms HilbertSpine.Harmonic.mixed_energy
#print axioms HilbertSpine.Harmonic.coupled_energy
#print axioms HilbertSpine.Harmonic.mixed_difference
#print axioms HilbertSpine.Harmonic.coupled_distance
#print axioms HilbertSpine.Harmonic.coupled_rate
#print axioms HilbertSpine.Harmonic.partner_gain
#print axioms HilbertSpine.Harmonic.mixed_swap
#print axioms HilbertSpine.Harmonic.coupled_swap
#print axioms HilbertSpine.Harmonic.local_agreement
