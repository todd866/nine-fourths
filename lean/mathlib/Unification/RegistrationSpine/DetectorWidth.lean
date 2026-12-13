import Unification.RegistrationSpine.DetectorCone
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Minimal continuous additive storage for intensity records

Only require addition and continuity on physically buildable tables.
The decoder is unrestricted. Extension to signed differences gives
the lower bound without assuming a linear storage scheme.
-/
namespace Unification.RegistrationSpine.DetectorWidth
open RecordCone DetectorSelection DetectorCone Real
noncomputable section
variable {E : Type*} [AddCommGroup E] [Module ℂ E]
variable (e : E ≃ₗ[ℂ] ℂ × ℂ)

def upper (v : V) := balanced (max 0 (v 0 + spread v))

theorem upper_ok (x : V) : Generated (upper x) := by
  unfold upper
  rw [balanced_realized (le_max_left _ _)]
  exact .add (.one _ _ _) (.one _ _ _)

theorem lower_ok (x : V) : Generated (upper x - x) :=
  ((bracket_values x).2 _).mpr (le_max_right _ _)

theorem upper_continuous : Continuous upper := by
  have k : Continuous (fun x : V => max 0 (x 0 + spread x)) := by
    unfold spread
    fun_prop
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact k
  all_goals exact continuous_const

theorem continuous_table : Continuous (table e) := by
  rw [continuous_pi_iff]
  intro z
  change Continuous (fun x => DetectorCone.read x (e z).1 (e z).2)
  unfold DetectorCone.read
  fun_prop

theorem four_suffice : Set.InjOn (extract e) {r | Built r} := by
  intro r hr s hs eq
  exact (reconstruction e hr).symm.trans ((congrArg (table e) eq).trans (reconstruction e hs))

theorem continuous_extract : Continuous (extract e) := by
  rw [continuous_pi_iff]
  intro i
  fin_cases i <;> simp [extract] <;> fun_prop

/-- An additive storage rule on records has a continuous additive
extension to the whole space of differences. -/
theorem storage_bound {n : ℕ} (f : V → Fin n → ℝ)
    (c : ContinuousOn f {r | Generated r})
    (add : ∀ x y, Generated x → Generated y → f (x+y) = f x + f y)
    (faithful : Set.InjOn f {r | Generated r}) : 4 ≤ n := by
  let u := upper
  let v := fun x => upper x - x
  have hu : ∀ x, Generated (u x) := upper_ok
  have hv : ∀ x, Generated (v x) := lower_ok
  let g := fun x => f (u x) - f (v x)
  have cg : Continuous g :=
    (c.comp_continuous upper_continuous hu).sub
      (c.comp_continuous (upper_continuous.sub continuous_id) hv)
  have ag : ∀ x y, g (x+y) = g x + g y := by
    intro x y
    have id : u (x+y) + (v x + v y) = v (x+y) + (u x + u y) := by
      dsimp [u,v]
      abel
    have l := congrArg f id
    rw [add _ _ (hu _) (.add (hv _) (hv _)), add _ _ (hv _) (hv _),
      add _ _ (hv _) (.add (hu _) (hu _)),add _ _ (hu _) (hu _)] at l
    unfold g
    rw [sub_add_sub_comm,sub_eq_sub_iff_add_eq_add]
    exact l.trans (add_comm _ _)
  let T : V →L[ℝ] (Fin n → ℝ) := (AddMonoidHom.mk' g ag).toRealLinearMap cg
  have inj : Function.Injective T.toLinearMap := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x eq
    change f (u x) - f (v x) = 0 at eq
    have eq' := faithful (hu x) (hv x) (sub_eq_zero.mp eq)
    simpa [u,v] using congrArg (fun z => u x - z) eq'.symm
  simpa [V,Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective inj

include e in
/-- Equality on physical tables is all that is needed of a decoder. -/
theorem minimal {n : ℕ} (f : (E → ℝ) → Fin n → ℝ)
    (c : ContinuousOn f {r | Built r})
    (add : ∀ x y, Built x → Built y → f (x+y) = f x + f y)
    (inj : Set.InjOn f {r | Built r}) : 4 ≤ n := by
  apply storage_bound (f ∘ table e)
  · exact c.comp (continuous_table e).continuousOn (fun _ h => builds e h)
  · intro x y hx hy
    simp only [Function.comp_apply,map_add,add _ _ (builds e hx) (builds e hy)]
  · intro x hx y hy eq
    exact faithful e (inj (builds e hx) (builds e hy) eq)

end
end Unification.RegistrationSpine.DetectorWidth
#print axioms Unification.RegistrationSpine.DetectorWidth.upper_ok
#print axioms Unification.RegistrationSpine.DetectorWidth.lower_ok
#print axioms Unification.RegistrationSpine.DetectorWidth.upper_continuous
#print axioms Unification.RegistrationSpine.DetectorWidth.continuous_table
#print axioms Unification.RegistrationSpine.DetectorWidth.four_suffice
#print axioms Unification.RegistrationSpine.DetectorWidth.continuous_extract
#print axioms Unification.RegistrationSpine.DetectorWidth.storage_bound
#print axioms Unification.RegistrationSpine.DetectorWidth.minimal
