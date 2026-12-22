import Unification.HilbertHydrodynamics.ClockPreparation
import Unification.HilbertHydrodynamics.ClockEarly

/-!
# The exact cutoff and derivative threshold for this preparation

The low indices give the same entire experiment for distinct preparation
times. Adding site 5 completes the separating triple 2, 3, 5.
Here the harmonic at four has twice the frequency at two.
-/

noncomputable section
namespace HilbertSpine.ShearSector

variable (σ : ℝ) (h : 1 < σ) (b g ω γ : ℝ)

def clockJet (s : ℝ) (k : ℕ) : ℝ :=
  clockRow b g ω γ k (primeBand σ h s, 0, 0)

theorem jet_on_orbit {x : ℝ → Band} {q p : ℝ → ℝ} {s : ℝ}
    (hx : BandSolves b g ω γ x q p) (h0 : x 0 = primeBand σ h s)
    (hq : q 0 = 0) (hp : p 0 = 0) (k : ℕ) :
    iteratedDeriv k q 0 = clockJet σ h b g ω γ s k := by
  rw [clockRow_deriv hx, h0, hq, hp]
  rfl

theorem jet_six (hb : b ≠ 0) (hg : g ≠ 0) {s t : ℝ}
    (hj : ∀ k : ℕ, k ≤ 6 → clockJet σ h b g ω γ s k = clockJet σ h b g ω γ t k) :
    s = t := by
  have he := (clockRow_iff b g ω γ hb hg _ _
    (primeBand_left σ h s) (primeBand_left σ h t) 5).mp hj
  exact primeBand_identifies σ h (he 2 (by decide) (by decide))
    (he 3 (by decide) (by decide)) (he 5 (by decide) (by decide))

theorem cube_jet_six (hb : b ≠ 0) (hg : g ≠ 0) {n : ℕ} (hn : 5 ≤ n)
    {s t : ℝ} (he : ∀ k : ℕ, k ≤ 6 →
      iteratedDeriv k (fun u => (approximation b g ω γ (primeBand σ h s, 0, 0) n u).2.1) 0 =
      iteratedDeriv k (fun u => (approximation b g ω γ (primeBand σ h t, 0, 0) n u).2.1) 0) :
    s = t := by
  apply jet_six σ h b g ω γ hb hg
  intro k hk
  have H := he k hk
  rw [approximation_clockRow _ _ _ _ _ _ _ (by omega),
      approximation_clockRow _ _ _ _ _ _ _ (by omega)] at H
  exact H

/-- The alias persists for all detector times at every lower cutoff.
Even without cutting the input the first five derivatives agree. -/
theorem low_alias (hb : b ≠ 0) (hg : g ≠ 0) (lower : ℝ) :
    ∃ s t : ℝ, lower < s ∧ s < t ∧ t-s = 2 * Real.pi / Real.log 2 ∧
      (∀ k : ℕ, k ≤ 5 → clockJet σ h b g ω γ s k = clockJet σ h b g ω γ t k) ∧
      clockJet σ h b g ω γ s 6 ≠ clockJet σ h b g ω γ t 6 ∧
      ∀ n : ℕ, n ≤ 4 → approximation b g ω γ (primeBand σ h s,0,0) n =
        approximation b g ω γ (primeBand σ h t,0,0) n := by
  obtain ⟨s,t,hs,ht,hgap,ha⟩ := log_sine_late_alias lower
  have eq (j : ℤ) (hj : j ≤ 4) : primeBand σ h s j = primeBand σ h t j := by
    by_cases hz : j ≤ 0
    · rw [primeBand_left σ h s j hz, primeBand_left σ h t j hz]
    have hc : (j.toNat : ℤ) = j := Int.toNat_of_nonneg (by omega)
    rw [← hc, primeBand_at, primeBand_at, ha _ (by omega)]
  have jets : ∀ k : ℕ, k ≤ 5 → clockJet σ h b g ω γ s k = clockJet σ h b g ω γ t k :=
    (clockRow_iff b g ω γ hb hg _ _ (primeBand_left σ h s) (primeBand_left σ h t) 4).mpr
      (fun j _ hj => eq j (by omega))
  refine ⟨s,t,hs,ht,hgap,jets,?_,?_⟩
  · intro h6
    apply ht.ne
    apply jet_six σ h b g ω γ hb hg
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hl
    · exact h6
    · exact jets k (by omega)
  intro n hn
  have same : bandCut n (primeBand σ h s) = bandCut n (primeBand σ h t) := by
    apply lp.ext
    funext j
    change bandCut _ _ j = bandCut _ _ j
    simp only [bandCut_apply, abs_le]
    split
    · exact eq j (by omega)
    · rfl
  funext u
  simp only [approximation, stateCut_apply, same]

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.jet_on_orbit
#print axioms HilbertSpine.ShearSector.jet_six
#print axioms HilbertSpine.ShearSector.cube_jet_six
#print axioms HilbertSpine.ShearSector.low_alias
