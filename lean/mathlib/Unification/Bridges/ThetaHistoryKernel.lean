import Unification.ShadowClosure
import Unification.ThetaRecordQuotient

/-!
# Centered filtering of finite histories

For a complex-linear isometric automorphism of a finite-dimensional complex inner-product
space and a real weight `|c| > 2`, centered filtering preserves the stabilized history
kernel of every complex-linear readout. Thus the first `finrank ℂ E` filtered samples
distinguish exactly the same pairs of initial states as the unfiltered samples.
-/

namespace Unification.Bridges.ThetaHistoryKernel

open ShadowClosure ThetaRecordQuotient

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [AddCommGroup W] [Module ℂ W]

/-- The state operator obtained by adding the forward and backward shifts to `c` times
the identity. -/
noncomputable def centeredFilter (U : E ≃ₗᵢ[ℂ] E) (c : ℝ) : E →ₗ[ℂ] E :=
  (c : ℂ) • 1 + U.toLinearEquiv.toLinearMap + U.symm.toLinearEquiv.toLinearMap

/-- At each integer time the centered orbit record equals the orbit of the filtered state. -/
theorem centeredFilter_orbit (U : E ≃ₗᵢ[ℂ] E) (c : ℝ) (x : E) (k : ℤ) :
    centered c (fun j : ℤ ↦ (U ^ j) x) k = (U ^ k) (centeredFilter U c x) := by
  simpa [centeredFilter, add_right_comm] using centered_orbit U x c k

/-- The norm of the filtered state is at least `(|c| - 2) * ‖x‖`. -/
theorem centeredFilter_norm_lower (U : E ≃ₗᵢ[ℂ] E) (c : ℝ) (x : E) :
    (|c| - 2) * ‖x‖ ≤ ‖centeredFilter U c x‖ := by
  have decomp : (c : ℂ) • x = centeredFilter U c x - (U x + U.symm x) := by
    change _ = (c : ℂ) • x + U x + U.symm x - (U x + U.symm x)
    abel
  have bound := norm_sub_le (centeredFilter U c x) (U x + U.symm x)
  rw [← decomp, norm_smul, Complex.norm_real, Real.norm_eq_abs] at bound
  have shifts := norm_add_le (U x) (U.symm x)
  rw [U.norm_map, U.symm.norm_map] at shifts
  linarith

/-- At any history length, the kernel for a filtered readout is the preimage of the
original history kernel under the state filter. -/
theorem historyKernel_centeredFilter_comap (C : E →ₗ[ℂ] W) (U : E ≃ₗᵢ[ℂ] E) (c : ℝ) (m : ℕ) :
    let T := U.toLinearEquiv.toLinearMap
    let B := centeredFilter U c
    historyKernel (C.comp B) T m = (historyKernel C T m).comap B := by
  intro T B
  have comm : Commute B T := by
    ext x
    calc
      B (T x) = centered c (fun j : ℤ ↦ (U ^ j) x) 1 := by
        simp [B, T, centeredFilter, centered, pow_two, LinearIsometryEquiv.coe_mul, add_right_comm]
      _ = T (B x) := by simpa [T, B] using centeredFilter_orbit U c x 1
  ext x
  simp only [Submodule.mem_comap, historyKernel, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.comp_apply]
  apply forall_congr'
  intro j
  rw [show B ((T ^ (j : ℕ)) x) = (T ^ (j : ℕ)) (B x) from
    congrArg (fun f : E →ₗ[ℂ] E ↦ f x) (comm.pow_right (j : ℕ)).eq]

private theorem mem_iff_of_invariant_injective [FiniteDimensional ℂ E]
    (S : Submodule ℂ E) (f : E →ₗ[ℂ] E) (hinj : Function.Injective f)
    (hinv : ∀ x ∈ S, f x ∈ S) (x : E) : f x ∈ S ↔ x ∈ S := by
  refine ⟨fun hx ↦ ?_, hinv x⟩
  have inj : Function.Injective (f.restrict hinv) :=
    fun a b h ↦ Subtype.ext (hinj (congrArg Subtype.val h))
  obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective inj ⟨f x, hx⟩
  exact hinj (congrArg Subtype.val hy) ▸ y.property

/-- For `2 < |c|`, composing any complex-linear readout with the centered filter preserves
its history kernel at the complex dimension of the state space. -/
theorem historyKernel_centeredFilter [FiniteDimensional ℂ E] (C : E →ₗ[ℂ] W)
    (U : E ≃ₗᵢ[ℂ] E) {c : ℝ} (hc : 2 < |c|) :
    let T := U.toLinearEquiv.toLinearMap
    let d := Module.finrank ℂ E
    historyKernel (C.comp (centeredFilter U c)) T d = historyKernel C T d := by
  intro T d
  let B := centeredFilter U c
  let H := historyKernel C T d
  have hT : ∀ x ∈ H, T x ∈ H := (finite_history_closes C T).1
  have hB (x : E) (hx : x ∈ H) : B x ∈ H := by
    have hback : U.symm x ∈ H := (mem_iff_of_invariant_injective H T U.injective hT _).mp
      (by simpa [T] using hx)
    exact H.add_mem (H.add_mem (H.smul_mem (c : ℂ) hx) (hT x hx)) hback
  have hinj : Function.Injective B := by
    apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro x hx
    have h := centeredFilter_norm_lower U c x
    change centeredFilter U c x = 0 at hx
    rw [hx, norm_zero] at h
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h (sub_pos.mpr hc))
      (norm_nonneg x))
  rw [historyKernel_centeredFilter_comap]
  ext x
  exact mem_iff_of_invariant_injective H B hinj hB x

#print axioms centeredFilter_orbit
#print axioms centeredFilter_norm_lower
#print axioms historyKernel_centeredFilter_comap
#print axioms mem_iff_of_invariant_injective
#print axioms historyKernel_centeredFilter

end Unification.Bridges.ThetaHistoryKernel
