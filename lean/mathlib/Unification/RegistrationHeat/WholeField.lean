import Unification.RegistrationHeat.Whole

/-!
# One metric for every point: the field equation and a single `Λ`

**Given.** One metric `m` and one stress `T` on a connected open chart, and at each point a whole
(`Whole.Cuts`). Read in a Lorentz frame at the point, the whole's `G` is the Einstein tensor of `m`
and its `T` is the stress. The coupling `α` is the same at every point.

**Assumed.** `area`, `charge` and `spent` at every point, and that the stress is conserved.

**Proved.** `field_equation`: `G_ab + Λ g_ab = α T_ab` on the whole chart, with one number `Λ` that
the cuts' own values tend to at every point. `Λ` cannot vary because the Einstein tensor of a metric
is divergence-free (`Curvature.einsteinTrace_divergence_zero`).

**NOT SHOWN.** The metric is given; nothing here builds it from the cuts. At each single point,
given any two of the three assumptions, the third is equivalent to the equation there (see
`Whole.lean`). What this file adds is that one metric serves every point, with one `Λ`.
-/

namespace Unification.RegistrationCore.Whole
open Matrix Filter Topology
open Unification.Jacobson (minkowskiMatrix)
open Unification.EntanglementEquilibrium Unification.Geometry
noncomputable section

/-- **The field equation.** One metric `m` and one stress `T` on a connected open chart. At each
point there is a whole whose `G` is `m`'s Einstein tensor and whose `T` is the stress, both read in
a Lorentz frame at the point, with one coupling `α`. If `area`, `charge` and `spent` hold at every
point and the stress is conserved, then `G_ab + Λ g_ab = α T_ab` on the chart with one number `Λ`,
and at every point the cuts' own values tend to it. -/
theorem field_equation {d : ℕ} (hd : 2 ≤ d) {s : Set (Vec d)} (hs : IsOpen s)
    (hconn : IsPreconnected s) {m : Metric d} {T : Tensor d} (hT : T.IsSymm) {α : ℝ}
    {A M : Vec d → ℕ → Type*} [∀ p n, Fintype (A p n)] [∀ p n, DecidableEq (A p n)]
    [∀ p n, Nonempty (A p n)] [∀ p n, Fintype (M p n)] [∀ p n, DecidableEq (M p n)]
    (W : ∀ p, Cuts d (A p) (M p)) (F : Vec d → Matrix (Fin d) (Fin d) ℝ)
    (hF : ∀ p ∈ s, IsUnit (F p) ∧ (F p)ᵀ * atPoint p m.g * F p = minkowskiMatrix d)
    (hWG : ∀ p ∈ s, (W p).G = (F p)ᵀ * atPoint p (Curvature.einsteinTrace m) * F p)
    (hWT : ∀ p ∈ s, (W p).T = (F p)ᵀ * atPoint p T * F p) (hα : ∀ p ∈ s, (W p).α = α)
    (area : ∀ p ∈ s, Cuts.Vanishes (W p).areaErr) (charge : ∀ p ∈ s, Cuts.Vanishes (W p).chargeErr)
    (spent : ∀ p ∈ s, Cuts.Vanishes (W p).waste)
    (hcons : ∀ p ∈ s, ∀ b, ev p (divTensor m T b) = 0) :
    ∃ Λ : ℝ, (∀ p ∈ s, Tendsto (W p).lam atTop (𝓝 Λ)) ∧ ∀ p ∈ s, ∀ a b,
      ev p (Curvature.einsteinTrace m a b) + Λ * ev p (m.g a b) = α * ev p (T a b) := by
  classical
  have hE := fun p (hp : p ∈ s) => (W p).einstein hd (area p hp) (charge p hp) (spent p hp)
  let L : Vec d → ℝ := fun p => if hp : p ∈ s then (hE p hp).choose else 0
  have hL : ∀ p (_ : p ∈ s), Tendsto (W p).lam atTop (𝓝 (L p)) ∧
      (W p).G + L p • minkowskiMatrix d = (W p).α • (W p).T := fun p hp => by
    simp only [L, dif_pos hp]; exact (hE p hp).choose_spec
  have hB : SmallBallStationarityOn s m T α L := ⟨hT, fun p hp => by
    refine ⟨F p, fun _ _ => L p, (hF p hp).1, (hF p hp).2, fun _ _ => tendsto_const_nhds,
      fun u hu => ?_⟩
    have hq := (W p).quad_of_eq (hL p hp).2 hu
    have e : (F p)ᵀ * atPoint p (Curvature.einsteinTrace m - C (d := d) α • T) * F p =
        (W p).G - (W p).α • (W p).T := by
      have h0 : atPoint p (Curvature.einsteinTrace m - C (d := d) α • T) =
          atPoint p (Curvature.einsteinTrace m) - α • atPoint p T := by
        ext a b; simp [atPoint]
      rw [h0, hWG p hp, hWT p hp, hα p hp, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul]
    simp only [e, hq, sub_self]
    exact tendsto_const_nhds⟩
  obtain ⟨f, hf, hEq⟩ := chart_equation_of_small_ball_limit hd hB
  obtain ⟨Λ, hΛ⟩ := cosmologicalTerm_constant_on_chart_of_small_ball_limit_ofSecondBianchi hd hs hconn
    hB hcons
  refine ⟨Λ, fun p hp => hΛ p hp ▸ (hL p hp).1, fun p hp a b => ?_⟩
  have h := hEq p hp a b
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, hf p hp, hΛ p hp] at h
  simpa using h

end
end Unification.RegistrationCore.Whole
#print axioms Unification.RegistrationCore.Whole.field_equation
