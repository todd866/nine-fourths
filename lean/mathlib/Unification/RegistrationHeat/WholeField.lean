import Unification.RegistrationHeat.Whole

/-!
# One metric for every point: the field equation with one `Λ`

**Given.** One metric `m` and one stress `T` on a connected open chart. At each point `p` a whole (`Whole`), whose `G`
is the Einstein tensor of `m` and whose `T` is the stress, both read in a Lorentz frame `F p`, with one coupling `α`.

**Assumed.** `Whole.Area`, `Whole.Charge` and `Whole.OneTemperature` at every point, and that the stress is conserved.

**Proved.** `Whole.field_equation`: `G + Λ g = α T` on the chart with one number `Λ`, and at every point the cuts' own
values of the cosmological term tend to it.

**Not shown.** The metric is given. Nothing here builds it from the cuts, and nothing derives three dimensions of space.
-/

namespace Unification.RegistrationCore.Whole

open Matrix Filter Topology
open Unification.Jacobson (minkowskiMatrix)
open Unification.EntanglementEquilibrium Unification.Geometry

/-- **The field equation.** -/
theorem field_equation {d : ℕ} (hd : 2 ≤ d) {s : Set (Vec d)} (hs : IsOpen s) (hconn : IsPreconnected s)
    {m : Metric d} {T : Tensor d} (hT : T.IsSymm) {α : ℝ}
    {A M : Vec d → ℕ → Type*} [∀ p n, Fintype (A p n)] [∀ p n, DecidableEq (A p n)] [∀ p n, Fintype (M p n)]
    [∀ p n, DecidableEq (M p n)] (W : ∀ p, Whole d (A p) (M p))
    (F : Vec d → Matrix (Fin d) (Fin d) ℝ)
    (hF : ∀ p ∈ s, IsUnit (F p) ∧ (F p)ᵀ * atPoint p m.g * F p = minkowskiMatrix d)
    (hWG : ∀ p ∈ s, (W p).G = (F p)ᵀ * atPoint p (Curvature.einsteinTrace m) * F p)
    (hWT : ∀ p ∈ s, (W p).T = (F p)ᵀ * atPoint p T * F p) (hα : ∀ p ∈ s, (W p).α = α)
    (area : ∀ p ∈ s, (W p).Area) (charge : ∀ p ∈ s, (W p).Charge) (one : ∀ p ∈ s, (W p).OneTemperature)
    (hcons : ∀ p ∈ s, ∀ b, ev p (divTensor m T b) = 0) :
    ∃ Λ : ℝ, (∀ p ∈ s, Tendsto (W p).lam atTop (𝓝 Λ)) ∧ ∀ p ∈ s, ∀ a b,
      ev p (Curvature.einsteinTrace m a b) + Λ * ev p (m.g a b) = α * ev p (T a b) := by
  have hE := fun p (hp : p ∈ s) => (W p).einstein hd (area p hp) (charge p hp)
    ((W p).spent_of_oneTemperature hd (charge p hp) (one p hp))
  choose! L hL using hE
  have hB : SmallBallStationarityOn s m T α L := ⟨hT, fun p hp => by
    refine ⟨F p, fun _ _ => L p, (hF p hp).1, (hF p hp).2, fun _ _ => tendsto_const_nhds, fun u hu => ?_⟩
    have e : (F p)ᵀ * atPoint p (Curvature.einsteinTrace m - C (d := d) α • T) * F p =
        (W p).G - (W p).α • (W p).T := by
      rw [show atPoint p (Curvature.einsteinTrace m - C (d := d) α • T) =
        atPoint p (Curvature.einsteinTrace m) - α • atPoint p T by ext a b; simp [atPoint],
        hWG p hp, hWT p hp, hα p hp, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    simp only [e, (W p).quad_of_eq (hL p hp).2 hu, sub_self]
    exact tendsto_const_nhds⟩
  obtain ⟨f, hf, hEq⟩ := chart_equation_of_small_ball_limit hd hB
  obtain ⟨Λ, hΛ⟩ := cosmologicalTerm_constant_on_chart_of_small_ball_limit_ofSecondBianchi hd hs hconn hB hcons
  refine ⟨Λ, fun p hp => hΛ p hp ▸ (hL p hp).1, fun p hp a b => ?_⟩
  have h := hEq p hp a b
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, hf p hp, hΛ p hp] at h
  simpa using h

end Unification.RegistrationCore.Whole
