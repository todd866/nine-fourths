import Unification.HilbertHydrodynamics.ShearBandStencil
import Unification.HilbertHydrodynamics.ShearGlobal
import Unification.HilbertHydrodynamics.ShearVisibility

/-!
# Local consistency of the infinite band with forced Galerkin Euler

Restrict the global square-summable trajectory to any finite mask containing
the carrier. Each signed site obeys the full projected forced equation when
both of its neighbors are present. Every site off the two branches obeys
the same equation without a neighbor assumption. The detector drive is
the finite-field work pairing as soon as the pickup is retained.

These are identities of individual coefficients. The boundary of the mask
may omit active neighbors, so no finite evolution or norm convergence is
inferred for the whole restriction.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Unification Unification.Triads Unification.PrimeOrbitStates OrbitSector

theorem band_signed_value {k : Wave} {j : ℤ} (hk : k = R j ∨ k = -R j)
    (b : ℝ) (u : ℤ → ℝ) : W b u k = ![(u j : ℂ), 0, 0] := by
  rcases hk with rfl | rfl
  · exact band_velocity b u j
  · have hs : shear b (-R j) = 0 := shear_off b (Or.inr (by simp [R]))
    simp [W, hs, band_signal_neg, band_signal]

theorem band_feedback (T : Truncation) (h1 : R 1 ∈ T.K) (b : ℝ) (u : Band) :
    work T (pickup T) (bandField T b u) = 2 * u 1 := by
  rw [pickup_work T (show ray 2 ∈ T.K from h1) (band_real T b u)]
  change 2 * (W b u (R 1) 0).re = _
  rw [band_velocity]
  simp

variable {b g ω γ : ℝ} {x : ℝ → Band} {q p : ℝ → ℝ}

theorem band_acceleration (h : BandSolves b g ω γ x q p)
    (T : Truncation) (h1 : R 1 ∈ T.K) (t : ℝ) :
    HasDerivAt p (g * work T (pickup T) (bandField T b (x t)) - ω^2 * q t - γ * p t) t := by
  rw [band_feedback T h1]
  exact (h t).2.2.congr_deriv (by ring)

/-- A local hypothesis on the two branches leaves all other sites unrestricted. -/
theorem band_local (h : BandSolves b g ω γ x q p) (T : Truncation) (hc : carrier ∈ T.K)
    (k : T.K) (hmask : ∀ j : ℤ, k.val = R j ∨ k.val = -R j →
      R (j-1) ∈ T.K ∧ R (j+1) ∈ T.K) (t : ℝ) :
    HasDerivAt (fun s => bandField T b (x s) k)
      (-navierQuad T (bandField T b (x t)) (bandField T b (x t)) k -
        (g * p t) • pickup T k) t := by
  rw [band_closure T hc, ← band_pickup T]
  simp only [bandField]
  by_cases hk : ∃ j : ℤ, k.val = R j ∨ k.val = -R j
  · obtain ⟨j,hj⟩ := hk
    obtain ⟨hm,hp⟩ := hmask j hj
    simp_rw [band_signed_value hj]
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · refine (band_component h j t).ofReal_comp.congr_deriv ?_
      simp [bandDiff, bandMask, hm, hp, Complex.real_smul]
      split_ifs <;> simp <;> ring
    · simpa using hasDerivAt_const t (0 : ℂ)
    · simpa using hasDerivAt_const t (0 : ℂ)
  · have hp : k.val ∉ Set.range R := by
      rintro ⟨j,hj⟩
      exact hk ⟨j, Or.inl hj.symm⟩
    have hn : -k.val ∉ Set.range R := by
      rintro ⟨j,hj⟩
      exact hk ⟨j, Or.inr (by rw [hj, neg_neg])⟩
    have hz (u : ℤ → ℝ) : W 0 u k.val = 0 := by
      funext i
      fin_cases i <;> simp [W, band_signal_off u hp hn, shear]
    rw [hz, hz, smul_zero, neg_zero, sub_zero]
    simp_rw [W, band_signal_off _ hp hn]
    exact hasDerivAt_const _ _

/-- In particular the identity holds at every site with both shear translates
present, irrespective of the rest of the truncation. -/
theorem band_consistent (h : BandSolves b g ω γ x q p) (T : Truncation)
    (hc : carrier ∈ T.K) (k : T.K)
    (hm : k.val - carrier ∈ T.K) (hp : k.val + carrier ∈ T.K) (t : ℝ) :
    HasDerivAt (fun s => bandField T b (x s) k)
      (-navierQuad T (bandField T b (x t)) (bandField T b (x t)) k -
        (g * p t) • pickup T k) t := by
  apply band_local h T hc k _ t
  intro j hj
  rw [← band_backward, ← band_forward]
  rcases hj with hpos | hneg
  · rw [← hpos]
    exact ⟨hm,hp⟩
  · constructor
    · simpa only [hneg, neg_add, neg_neg, sub_eq_add_neg] using T.neg_mem hp
    · simpa only [hneg, neg_add, neg_neg, sub_eq_add_neg] using T.neg_mem hm

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.band_signed_value
#print axioms HilbertSpine.ShearSector.band_feedback
#print axioms HilbertSpine.ShearSector.band_acceleration
#print axioms HilbertSpine.ShearSector.band_local
#print axioms HilbertSpine.ShearSector.band_consistent
