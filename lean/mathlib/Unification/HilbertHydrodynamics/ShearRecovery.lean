import Unification.HilbertHydrodynamics.ShearNoise
import Unification.HilbertHydrodynamics.ShearQuotient

/-!
# Identifiability and the cost of finite resolution

For nonzero shear and coupling, every nonempty open window identifies
the full band when the sensor position and adjacent coefficient are
available exactly. On a finite
schedule even a nonlinear decoder receiving velocity as well has worst
case error at least one on the unit sphere. The zero estimator attains
one. The same obstruction holds for arbitrary positive uniform error
on a compact time window.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Set

theorem ideal_readout {b g ω γ : ℝ} (hb : b ≠ 0) (hg : g ≠ 0)
    {J : Set ℝ} (ho : IsOpen J) (hn : J.Nonempty) :
    Function.Injective (fun u : Band => fun t : J => bandObservation b g ω γ t u) := by
  intro u v he
  obtain ⟨x,q,p,hx,hq,hp,h⟩ := band_exists b g ω γ u 0 0
  obtain ⟨y,r,w,hy,hr,hw,k⟩ := band_exists b g ω γ v 0 0
  subst u v
  have e (t : ℝ) (ht : t ∈ J) : (q t, p t, x t 2) = (r t, w t, y t 2) := by
    rw [← bandObservation_apply h hq hp, ← bandObservation_apply k hr hw]
    exact congrFun he ⟨t, ht⟩
  have a := two_traces h k hb hg ho hn
    (fun t ht => congrArg Prod.fst (e t ht)) (fun t ht => congrArg (fun z => z.2.2) (e t ht))
  exact congrFun a.1 0

theorem antipodal_error (v d : Band) (hv : ‖v‖ = 1) :
    1 ≤ ‖d - v‖ ∨ 1 ≤ ‖d - -v‖ := by
  have he := norm_sub_le (d - -v) (d - v)
  rw [show d - -v - (d - v) = v + v by abel, ← two_smul ℝ v, norm_smul,
    hv, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at he
  by_cases h : 1 ≤ ‖d - v‖
  · exact Or.inl h
  exact Or.inr (by linarith)

/-- For any estimate d at the all-zero record, some unit initial field
has exactly that finite record and is also arbitrarily close to it
throughout a compact window. The estimate misses by at least one. -/
theorem ambiguous_unit (b g ω γ : ℝ) (K : Set ℝ) (hK : IsCompact K) (S : Finset ℝ)
    {ε : ℝ} (hε : 0 < ε) (d : Band) :
    ∃ u : Band, ‖u‖ = 1 ∧ (∀ t ∈ S, bandObservation b g ω γ t u = 0) ∧
      (∀ t ∈ K, ‖bandObservation b g ω γ t u‖ < ε) ∧ 1 ≤ ‖d - u‖ := by
  obtain ⟨v,hv,hz,hs⟩ := compact_blind band_infinite _ (bandObservation_continuous b g ω γ)
    K hK S hε
  rcases antipodal_error v d hv with hd | hd
  · exact ⟨v,hv,hz,hs,hd⟩
  · refine ⟨-v, by rw [norm_neg,hv], ?_, ?_, hd⟩
    · intro t ht
      rw [map_neg, hz t ht, neg_zero]
    · intro t ht
      rw [map_neg,norm_neg]
      exact hs t ht

theorem finite_schedule (b g ω γ : ℝ) (S : Finset ℝ)
    (decode : (↥S → ℝ × ℝ × ℝ) → Band) :
    ∃ u : Band, ‖u‖ = 1 ∧
      1 ≤ ‖decode (fun t => bandObservation b g ω γ t u) - u‖ := by
  obtain ⟨u,hu,hz,_,he⟩ := ambiguous_unit b g ω γ ∅ isCompact_empty S
    (by norm_num : (0 : ℝ) < 1) (decode 0)
  have h : (fun t : ↥S => bandObservation b g ω γ t u) = 0 := funext fun t => hz t t.property
  exact ⟨u,hu,by rw [h]; exact he⟩

/-- An allowed perturbation can cancel all three channels pointwise.
The adversary need not change the initial fluid norm or the noise bound. -/
theorem noisy_window (b g ω γ : ℝ) (K : Set ℝ) (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) (decode : (↥K → ℝ × ℝ × ℝ) → Band) :
    ∃ (u : Band) (noise : ↥K → ℝ × ℝ × ℝ), ‖u‖ = 1 ∧
      (∀ t, ‖noise t‖ < ε) ∧
      1 ≤ ‖decode (fun t => bandObservation b g ω γ t u + noise t) - u‖ := by
  obtain ⟨u,hu,_,hs,he⟩ := ambiguous_unit b g ω γ K hK ∅ hε (decode 0)
  refine ⟨u,fun t => -bandObservation b g ω γ t u,hu,?_,?_⟩
  · intro t
    rw [norm_neg]
    exact hs t t.property
  · simp only [add_neg_cancel]
    exact he

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.ideal_readout
#print axioms HilbertSpine.ShearSector.antipodal_error
#print axioms HilbertSpine.ShearSector.ambiguous_unit
#print axioms HilbertSpine.ShearSector.finite_schedule
#print axioms HilbertSpine.ShearSector.noisy_window
