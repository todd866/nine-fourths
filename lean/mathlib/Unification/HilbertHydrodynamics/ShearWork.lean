import Unification.HilbertHydrodynamics.ShearPrediction

/-!
# Power transferred by a force on a finite fluid

The coupling enters the velocity equation as `-c • e`. Its contribution to
the kinetic energy derivative is the negative of the power delivered to the
other system. Only the velocity and its derivative at the given time enter.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Unification.Triads Unification.PhaseCascade Unification.RecordAnomaly

/-- Real power pairing against a fixed Fourier field. -/
def work (T : Truncation) (e : ModeField T) : ModeField T →ₗ[ℝ] ℝ where
  toFun u := ∑ k : T.K, (cDot (vecConj (u k)) (e k)).re
  map_add' u v := by
    simp only [Pi.add_apply, vecConj_add, cDot_add_left, Complex.add_re, Finset.sum_add_distrib]
  map_smul' r u := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.smul_apply, vecConj_rsmul,
      show r • vecConj (u k) = (r : ℂ) • vecConj (u k) by
        funext j; simp [Complex.real_smul],
      cDot_smul_left]
    simp [Complex.mul_re]

theorem work_apply (T : Truncation) (e u : ModeField T) :
    work T e u = ∑ k : T.K, (cDot (vecConj (u k)) (e k)).re := rfl

theorem work_symm (T : Truncation) (e u : ModeField T) :
    work T e u = work T u e := by
  rw [work_apply, work_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold cDot vecConj
  rw [Complex.re_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re, mul_comm]

abbrev flowEnergy (T : Truncation) (u : ModeField T) := fieldEnergy T u

/-- The nonnegative coefficient of the viscosity in the power balance. -/
def flowDiss (T : Truncation) (u : ModeField T) : ℝ :=
  ∑ k : T.K, (waveNormSq k.1 : ℝ) * modeNormSq (u k)

theorem flowDiss_nonneg (T : Truncation) (u : ModeField T) : 0 ≤ flowDiss T u := by
  refine Finset.sum_nonneg fun k _ => mul_nonneg ?_ (modeNormSq_nonneg (u k))
  exact_mod_cast waveNormSq_nonneg k.1

theorem flowEnergy_hasDerivAt (T : Truncation) {u : ℝ → ModeField T} {v : ModeField T}
    {t : ℝ} (hd : HasDerivAt u v t) :
    HasDerivAt (fun s => flowEnergy T (u s)) (work T v (u t)) t := by
  have hk (k : T.K) : HasDerivAt (fun s => u s k) (v k) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T.K => Vec3C) k).hasFDerivAt.comp_hasDerivAt t hd
  have hs := (HasDerivAt.fun_sum (u := Finset.univ)
    (fun k _ => modeNormSq_hasDerivAt (hk k))).const_mul (1 / 2 : ℝ)
  convert hs using 1
  · rfl
  rw [work_apply, ← Finset.mul_sum]
  ring

theorem rhs_power (T : Truncation) (ν : ℝ) {u : ModeField T}
    (hi : IsIncomp T u) (hr : IsReal T u) :
    work T u (rhs T ν u) = -ν * flowDiss T u := by
  have hq : work T u (navierQuad T u u) = 0 := by
    rw [work_symm, work_apply, ← Complex.re_sum]
    change (triForm T u u u).re = 0
    rw [energy_conservation T hi hi hr, Complex.zero_re]
  rw [rhs, map_add, map_neg, hq, neg_zero, zero_add, work_symm, work_apply,
    flowDiss, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [viscousTerm_eq_complex, cDot_smul_right, cDot_vecConj_self]
  have hcast : (-(ν : ℂ) * (waveNormSq k.1 : ℂ)) * (modeNormSq (u k) : ℂ) =
      ((-ν * ((waveNormSq k.1 : ℝ) * modeNormSq (u k)) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.ofReal_re]

/-- Exact kinetic power balance for a real incompressible Galerkin field. -/
theorem fluid_power (T : Truncation) (ν c : ℝ) (e : ModeField T)
    {u : ℝ → ModeField T} {t : ℝ} (hi : IsIncomp T (u t)) (hr : IsReal T (u t))
    (hd : HasDerivAt u (rhs T ν (u t) - c • e) t) :
    HasDerivAt (fun s => flowEnergy T (u s))
      (-ν * flowDiss T (u t) - c * work T e (u t)) t := by
  have h := flowEnergy_hasDerivAt T hd
  rw [work_symm, map_sub, map_smul, smul_eq_mul, rhs_power T ν hi hr,
    work_symm T (u t) e] at h
  exact h

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.work_apply
#print axioms HilbertSpine.ShearSector.work_symm
#print axioms HilbertSpine.ShearSector.flowDiss_nonneg
#print axioms HilbertSpine.ShearSector.flowEnergy_hasDerivAt
#print axioms HilbertSpine.ShearSector.rhs_power
#print axioms HilbertSpine.ShearSector.fluid_power
