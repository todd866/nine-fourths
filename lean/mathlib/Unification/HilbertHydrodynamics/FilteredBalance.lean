import Unification.HilbertHydrodynamics.TriadReadout
import Unification.RecordAnomaly

/-!
The matrix sum is the signed transfer term in the time derivative of a
resolved energy. We use the sign convention of the Galerkin equation in
RecordAnomaly. One copy of the filter weight appears, not its square.
-/

noncomputable section
namespace HilbertSpine

open Filter Unification Unification.Triads Unification.OnsagerFlux
open Unification.PhaseCascade Unification.RecordAnomaly
open scoped Topology

def resolvedEnergy (T : Truncation) (K : ℝ) (u : ModeField T) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : T.K, lowPassWeight K k.val * modeNormSq (u k)

def resolvedDissipation (T : Truncation) (K : ℝ) (u : ModeField T) : ℝ :=
  ∑ k : T.K, lowPassWeight K k.val * (waveNormSq k.val : ℝ) * modeNormSq (u k)

/-- Instantaneous energy balance for a viscous Galerkin trajectory. -/
theorem resolved_balance (T : Truncation) (K ν : ℝ) {u : ℝ → ModeField T} {t : ℝ}
    (hi : IsIncomp T (u t)) (hr : IsReal T (u t))
    (eqn : HasDerivAt u (-navierQuad T (u t) (u t) + viscousTerm T ν (u t)) t) :
    HasDerivAt (fun s => resolvedEnergy T K (u s))
      (-fluxFromTriads T K (interference T (u t)) - ν * resolvedDissipation T K (u t)) t := by
  rw [triad_flux T K hi hr]
  have hk (k : T.K) : HasDerivAt (fun s => u s k)
      ((-navierQuad T (u t) (u t) + viscousTerm T ν (u t)) k) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T.K => Vec3C) k).hasFDerivAt.comp_hasDerivAt t eqn
  have hsum := (HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
    (modeNormSq_hasDerivAt (hk k)).const_mul (lowPassWeight K k.val))).const_mul (1 / 2 : ℝ)
  unfold resolvedEnergy
  convert hsum using 1
  unfold energyFlux3 triForm resolvedDissipation
  rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.add_apply, Pi.neg_apply, cDot_add_right, Complex.add_re]
  have hn : (cDot (vecConj (u t k)) (-navierQuad T (u t) (u t) k)).re =
      -(cDot (vecConj (u t k)) (navierQuad T (u t) (u t) k)).re := by
    rw [← neg_one_smul ℂ, cDot_smul_right]
    simp
  have hv : (cDot (vecConj (u t k)) (viscousTerm T ν (u t) k)).re =
      -ν * (waveNormSq k.val : ℝ) * modeNormSq (u t k) := by
    rw [viscousTerm_eq_complex, cDot_smul_right, cDot_vecConj_self]
    have hc : (-(ν : ℂ) * (waveNormSq k.val : ℂ)) * (modeNormSq (u t k) : ℂ) =
        ((-ν * (waveNormSq k.val : ℝ) * modeNormSq (u t k) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hc, Complex.ofReal_re]
  rw [hn, hv, vecConj_smul, cDot_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
  ring

/-- At a common snapshot of the projected Euler trajectories, the measured
energy derivatives tend to minus the infinite flux. No passage of a time
derivative through a limit of trajectories is needed or asserted. -/
theorem resolved_slope_limit {u : Field} (hu : physical u) {K : ℝ} (hK : 0 < K)
    (v : ∀ n, ℝ → ModeField (triCube n)) (t : ℝ)
    (snap : ∀ n, v n t = restrictCube n (coeff u))
    (eqn : ∀ n, HasDerivAt (v n) (-navierQuad (triCube n) (v n t) (v n t)) t) :
    Tendsto (fun n => deriv (fun s => resolvedEnergy (triCube n) K (v n s)) t)
      atTop (𝓝 (-energyFluxInf K (coeff u))) := by
  apply (invariant_limit hu hK).neg.congr'
  refine .of_forall fun n => ?_
  have hi : IsIncomp (triCube n) (v n t) := by
    rw [snap]
    exact restrictCube_isIncomp n hu.1
  have hr : IsReal (triCube n) (v n t) := by
    rw [snap]
    exact restrictCube_isReal n hu.2
  have hz : viscousTerm (triCube n) 0 (v n t) = 0 := by
    funext k
    simp [viscousTerm]
  have he := resolved_balance (triCube n) K 0 hi hr (u := v n) (t := t)
    (by rw [hz, add_zero]; exact eqn n)
  have hd := he.deriv
  rw [snap, zero_mul, sub_zero] at hd
  exact hd.symm

end HilbertSpine

#print axioms HilbertSpine.resolved_balance
#print axioms HilbertSpine.resolved_slope_limit
