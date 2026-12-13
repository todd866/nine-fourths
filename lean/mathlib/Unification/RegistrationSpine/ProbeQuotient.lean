import Unification.RegistrationSpine.DetectorInterval
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# An infinite substrate and the quotient available to one measurement

A blind direction at the interface must be visible to some allowed
pulse. Directions invisible to the entire interface are first removed
by a quotient. This distinction changes the selection statement.
-/
namespace Unification.RegistrationSpine.ProbeQuotient
open DetectorSelection DetectorInterval
noncomputable section

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- The condition on the quotient is equivalent to a readout with
exactly the specified kernel. No finite dimension is assumed for H. -/
theorem quotient_iff (K : Submodule ℂ H) :
    (∃ F : ((H ⧸ K) → ℝ) → ℝ, Admissible F) ↔
    ∃ L : H →ₗ[ℂ] ℂ × ℂ, Function.Surjective L ∧ LinearMap.ker L = K := by
  rw [selection_iff]
  constructor
  · rintro ⟨e⟩
    refine ⟨e.toLinearMap.comp K.mkQ,e.surjective.comp K.mkQ_surjective,?_⟩
    ext z
    change e (K.mkQ z) = 0 ↔ z ∈ K
    rw [map_eq_zero_iff e e.injective]
    exact Submodule.Quotient.mk_eq_zero K
  rintro ⟨L,s,rfl⟩
  exact ⟨L.quotKerEquivOfSurjective s⟩

abbrev Whole := ℕ → ℂ

/-- Labels carry no temporal or spatial interpretation. -/
def window (n : ℕ) : Whole →ₗ[ℂ] ℂ × ℂ where
  toFun x := (x 0,x (n+1))
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem onto (n : ℕ) : Function.Surjective (window n) := by
  rintro ⟨a,b⟩
  exact ⟨fun i => if i = 0 then a else b,by simp [window]⟩

theorem local_response (n : ℕ) :
    ∃ F : ((Whole ⧸ LinearMap.ker (window n)) → ℝ) → ℝ, Admissible F :=
  (quotient_iff _).mpr ⟨_,onto n,rfl⟩

/-- A background with arbitrarily many independent coordinates, all
invisible to one chosen interface. -/
def hidden (n d : ℕ) : (Fin d → ℂ) →ₗ[ℂ] LinearMap.ker (window n) where
  toFun v := ⟨fun i => if h : n+2 ≤ i ∧ i < n+2+d then v ⟨i-(n+2),by omega⟩ else 0,
    by
      rw [LinearMap.mem_ker]
      simp [window]⟩
  map_add' := by
    intro x y
    apply Subtype.ext
    funext i
    simp only [Submodule.coe_add,Pi.add_apply]
    split <;> simp
  map_smul' := by
    intro c x
    apply Subtype.ext
    funext i
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,RingHom.id_apply]
    split <;> simp

theorem hidden_injective (n d : ℕ) : Function.Injective (hidden n d) := by
  intro x y eq
  funext i
  have h := congrArg (fun z : LinearMap.ker (window n) => z.val (n+2+i.val)) eq
  simpa [hidden,i.isLt] using h

theorem infinite_kernel (n : ℕ) : ¬ Module.Finite ℂ (LinearMap.ker (window n)) := by
  intro h
  let d := Module.finrank ℂ (LinearMap.ker (window n))
  have le := LinearMap.finrank_le_finrank_of_injective (hidden_injective n (d+1))
  simp [d] at le

theorem unrestricted_impossible : ¬ ∃ F : (Whole → ℝ) → ℝ, Admissible F := by
  rintro ⟨_,h⟩
  obtain ⟨e⟩ := two_modes h
  have : Module.Finite ℂ Whole := Module.Finite.of_injective e.toLinearMap e.injective
  exact infinite_kernel 0 (by infer_instance)

end
end Unification.RegistrationSpine.ProbeQuotient
#print axioms Unification.RegistrationSpine.ProbeQuotient.quotient_iff
#print axioms Unification.RegistrationSpine.ProbeQuotient.onto
#print axioms Unification.RegistrationSpine.ProbeQuotient.local_response
#print axioms Unification.RegistrationSpine.ProbeQuotient.hidden_injective
#print axioms Unification.RegistrationSpine.ProbeQuotient.infinite_kernel
#print axioms Unification.RegistrationSpine.ProbeQuotient.unrestricted_impossible
