import Unification.HilbertHydrodynamics.ShearGlobal

/-!
# Exact observation of an infinite shear band

For nonzero shear and coupling, a sensor state trace and one adjacent
amplitude over any open time interval identify all the band
coefficients on that interval. The
argument uses exact derivatives at every step. It gives no stability
estimate for a finite sample rate or a noisy instrument.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Set Filter
open scoped Topology

variable {b g ω γ : ℝ} {x y : ℝ → Band} {q p r w : ℝ → ℝ} {J : Set ℝ}

theorem band_component (h : BandSolves b g ω γ x q p) (j : ℤ) (t : ℝ) :
    HasDerivAt (fun s => x s j)
      (b * (x t (j-1) - x t (j+1)) - g * p t * (if j = 1 then 1 else 0)) t := by
  have d := (bandRead j).hasFDerivAt.comp_hasDerivAt t (h t).1
  change HasDerivAt (fun s => x s j)
    ((b • (bandShift (-1) (x t) - bandShift 1 (x t)) - (g * p t) • tooth) j) t at d
  rw [← tooth_at, sub_eq_add_neg j 1]
  exact d

theorem same_derivative {f f' : ℝ → ℝ} {u v t : ℝ} (ho : IsOpen J) (ht : t ∈ J)
    (he : EqOn f f' J) (hd : HasDerivAt f u t) (hd' : HasDerivAt f' v t) : u = v := by
  have eq : f =ᶠ[𝓝 t] f' := by
    filter_upwards [ho.mem_nhds ht] with s hs
    exact he hs
  exact hd.unique (hd'.congr_of_eventuallyEq eq)

theorem pickup_visible (h : BandSolves b g ω γ x q p) (k : BandSolves b g ω γ y r w)
    (hg : g ≠ 0) (ho : IsOpen J) (hq : EqOn q r J) (hp : EqOn p w J) :
    EqOn (fun t => x t 1) (fun t => y t 1) J := by
  intro t ht
  have e := same_derivative ho ht hp (h t).2.2 (k t).2.2
  rw [hq ht, hp ht] at e
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hg)
    (sub_left_inj.mp (sub_left_inj.mp e))

theorem neighbors_visible (h : BandSolves b g ω γ x q p) (k : BandSolves b g ω γ y r w)
    (hb : b ≠ 0) (ho : IsOpen J) (hp : EqOn p w J) (j : ℤ)
    (hj : EqOn (fun t => x t j) (fun t => y t j) J) :
    EqOn (fun t => x t (j-1)) (fun t => y t (j-1)) J ↔
    EqOn (fun t => x t (j+1)) (fun t => y t (j+1)) J := by
  have d (t : ℝ) (ht : t ∈ J) :
      x t (j-1) - x t (j+1) = y t (j-1) - y t (j+1) := by
    have e := same_derivative ho ht hj (band_component h j t) (band_component k j t)
    rw [hp ht] at e
    exact mul_left_cancel₀ hb (sub_left_inj.mp e)
  constructor
  · intro he t ht
    have e := d t ht
    rw [show x t (j-1) = y t (j-1) from he ht] at e
    exact sub_right_inj.mp e
  · intro he t ht
    have e := d t ht
    rw [show x t (j+1) = y t (j+1) from he ht] at e
    exact sub_left_inj.mp e

/-- No spectral truncation is imposed. The drive and one neighbor give
the two consecutive coordinates needed by the recurrence. -/
theorem adjacent_visible (h : BandSolves b g ω γ x q p) (k : BandSolves b g ω γ y r w)
    (hb : b ≠ 0) (hg : g ≠ 0) (ho : IsOpen J) (hq : EqOn q r J) (hp : EqOn p w J)
    (ha : EqOn (fun t => x t 2) (fun t => y t 2) J) : EqOn x y J := by
  let P := fun j : ℤ => EqOn (fun t => x t j) (fun t => y t j) J
  have step (j : ℤ) (e : P j) : P (j-1) ↔ P (j+1) := neighbors_visible h k hb ho hp j e
  have h₁ : P 1 := pickup_visible h k hg ho hq hp
  have chain (j : ℤ) : P (1+j) ∧ P (1+j+1) := by
    induction j using Int.induction_on with
    | zero => exact ⟨h₁, ha⟩
    | succ n ih =>
      have next := (step (1+(n : ℤ)+1) ih.2).mp (by simpa using ih.1)
      rw [show (1 : ℤ) + (n + 1) = 1 + n + 1 by omega]
      exact ⟨ih.2, next⟩
    | pred n ih =>
      have prev := (step (1 + -(n : ℤ)) ih.1).mpr ih.2
      rw [show (1 : ℤ) + (-n - 1) = 1 + -n - 1 by omega, sub_add_cancel]
      exact ⟨prev, ih.1⟩
  intro t ht
  apply lp.ext
  funext j
  have e := (chain (j-1)).1
  rw [show (1 : ℤ) + (j-1) = j by omega] at e
  exact e ht

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.band_component
#print axioms HilbertSpine.ShearSector.same_derivative
#print axioms HilbertSpine.ShearSector.pickup_visible
#print axioms HilbertSpine.ShearSector.neighbors_visible
#print axioms HilbertSpine.ShearSector.adjacent_visible
