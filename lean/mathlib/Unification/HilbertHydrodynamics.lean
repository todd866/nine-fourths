import Unification.HilbertHydrodynamics.FluxStability
import Unification.HilbertHydrodynamics.ContinuityObstruction
import Unification.HilbertHydrodynamics.FilteredBalance
import Unification.HilbertHydrodynamics.ReferenceRecord
import Unification.HilbertHydrodynamics.PhaseObstruction
import Whole.K41RecordSide
import Mathlib.Data.Fintype.BigOperators

/-!
One field, one family of recorded Fourier coefficients. The cut, the flux
estimate and the storage count refer to exactly the same finite cube.
-/

noncomputable section
namespace HilbertSpine

open Filter Unification Unification.OnsagerFlux Unification.InfiniteWhole
open scoped Topology

/-- One two-channel matrix per complex component. This counts the chosen
protocol, including redundant coordinates, without a minimality claim. -/
def count (n : ℕ) := Fintype.card ((cubeFinset 3 n : Finset Wave) × Fin 3)

theorem count_eq (n : ℕ) : count n = (2 * n + 1) ^ 3 * 3 := by
  rw [count, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, cubeFinset,
    Fintype.card_piFinset_const, Int.card_Icc]
  have h : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
  rw [h]

/-- The prefactor comes from three recorded components and both signs
on each of three axes. The rate and dissipation balance are inputs. -/
theorem record_scaling (K : ℝ → ℝ) (γ : ℝ → ℝ → ℝ)
    (hbal : ∀ᶠ R in atTop, 0 < K R ∧
      γ R (K R) = R * (K R) ^ (2 / 3 : ℝ) ∧ γ R (K R) = (K R) ^ 2) :
    Tendsto (fun R => ⌊K R⌋₊) atTop atTop ∧
    Tendsto (fun R => (count ⌊K R⌋₊ : ℝ) / R ^ (9 / 4 : ℝ)) atTop (𝓝 24) := by
  have hg : Tendsto (fun R : ℝ => R ^ (3 / 4 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hc : Tendsto K atTop atTop := hg.congr' <| by
    filter_upwards [hbal] with R h
    exact (Whole.k41_balance_cutoff_eq h.1 h.2.1 h.2.2).symm
  refine ⟨tendsto_nat_floor_atTop.comp hc, ?_⟩
  have hh : Tendsto (fun R => (2 * (⌊K R⌋₊ : ℝ) + 1) / K R) atTop (𝓝 2) := by
    have h := ((tendsto_nat_floor_div_atTop.comp hc).const_mul 2).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hc)
    simpa only [Function.comp_def, add_div, mul_div_assoc, mul_one, add_zero] using h
  have hlim := (hh.pow 3).mul_const 3
  norm_num at hlim
  apply hlim.congr'
  filter_upwards [hbal, eventually_gt_atTop (0 : ℝ)] with R h hR
  have hp : K R ^ 3 = R ^ (9 / 4 : ℝ) := by
    rw [Whole.k41_balance_cutoff_eq h.1 h.2.1 h.2.2,
      show (9 / 4 : ℝ) = (3 / 4 : ℝ) * (3 : ℕ) by norm_num,
      Real.rpow_mul hR.le, Real.rpow_natCast]
  rw [count_eq, div_pow, hp]
  push_cast
  ring

/-- Conditional K41 scaling tied to a convergent reconstruction and a
convergent nonlinear output for one fixed state and one fixed test scale. -/
theorem nine_fourths {u : Field} (hu : physical u) {L : ℝ} (hL : 0 < L)
    (K : ℝ → ℝ) (γ : ℝ → ℝ → ℝ)
    (hbal : ∀ᶠ R in atTop, 0 < K R ∧
      γ R (K R) = R * (K R) ^ (2 / 3 : ℝ) ∧ γ R (K R) = (K R) ^ 2) :
    Tendsto (fun R => ((reconstruct ⌊K R⌋₊ (records u), observedFlux L ⌊K R⌋₊ (records u)),
      (count ⌊K R⌋₊ : ℝ) / R ^ (9 / 4 : ℝ))) atTop
      (𝓝 ((u, energyFluxInf L (coeff u)), 24)) := by
  obtain ⟨hg, hc⟩ := record_scaling K γ hbal
  exact ((simultaneous_limit hu hL).comp hg).prodMk_nhds hc

def six (v : Triads.ModeField Triads.witnessTrunc) : Field :=
  core (embedFullMode Triads.witnessTrunc v)

theorem six_neg (v : Triads.ModeField Triads.witnessTrunc) : six (-v) = -six v := by
  unfold six
  rw [← map_neg]
  apply congrArg core
  ext k j
  simp only [embedFullMode_apply, Finsupp.coe_neg, Pi.neg_apply]
  split <;> simp

def production (u : Field) : ℝ :=
  RecordAnomaly.enstrophyProduction Triads.witnessTrunc (fun k => coeff u k.val)

theorem six_production (v : Triads.ModeField Triads.witnessTrunc) :
    production (six v) = RecordAnomaly.enstrophyProduction Triads.witnessTrunc v := by
  unfold production six
  congr 1
  funext k
  rw [coeff_core]
  exact (embedFullMode_apply _ _ _).trans (dite_eq_left k.property)

/-- The same two physical vectors agree under every odd spinor followed by
an outer product. A coherent reference separates them, but discarding the
off-diagonal entries loses the distinction again. -/
theorem phase_test :
    ∃ u : Field, physical u ∧ physical (-u) ∧
      production u = 2 ∧ production (-u) = -2 ∧
      (∀ f : Field → ChannelVec, (∀ v, f (-v) = -f v) →
        dyad (f (-u)) = dyad (f u)) ∧
      records (-u) ≠ records u ∧
      ∀ k j, MeasurementAsErasure.pinch id (records (-u) k j) =
        MeasurementAsErasure.pinch id (records u k j) := by
  obtain ⟨v, hi, hr, hp, hn, hsame⟩ :=
    PhaseObstruction.witness_sign_obstruction Triads.witnessTrunc (by exact Finset.Subset.refl _)
  let w : Triads.SolenoidalRealSpace Triads.witnessTrunc := ⟨v, hi, hr⟩
  have hw : physical (six v) := sol_physical (embedFullSol _ w)
  have hm : physical (-six v) := by
    rw [← six_neg]
    exact sol_physical (embedFullSol _ (-w))
  have h1 : production (six v) = 2 := (six_production v).trans hp
  have h2 : production (-six v) = -2 := by rw [← six_neg, six_production, hn]
  refine ⟨six v, hw, hm, h1, h2, ?_, ?_, ?_⟩
  · intro f hf
    rw [← six_neg]
    exact hsame (fun x => f (six x)) (fun x => by rw [six_neg, hf])
  · intro eq
    rw [records_injective eq] at h2
    linarith
  · intro k j
    exact pinch_sign (coeff (six v) k j)

end HilbertSpine

#print axioms HilbertSpine.count_eq
#print axioms HilbertSpine.record_scaling
#print axioms HilbertSpine.nine_fourths
#print axioms HilbertSpine.six_neg
#print axioms HilbertSpine.six_production
#print axioms HilbertSpine.phase_test
