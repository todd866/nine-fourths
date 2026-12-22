import Unification.Geometry.StaticConformal

/-!
# Witnesses of the static system on conformally flat links

Section AF of `docs/archive/REGISTRATION_HEAT_LOG.md`, step 3.

* **The Einstein static universe** (`esuV`, `esu_einstein`): `h = W⁻² δ`, `W = 1 + |x|²/(4a²)`,
  the round `n`-sphere of radius `a` in stereographic form, with `N = 1`, dust of density `ρ₀` at
  rest and `Λ`. If `α ρ₀ = (n − 1)/a²` and `Λ = (n − 1)(n − 2)/(2a²)`, Einstein's equation holds at
  every point of `ℝ^{n+1}`. Its link curvature is `R[h] = n(n − 1)/a²` (`esu_scalarH`).
-/

namespace Unification.Geometry.StaticWitness

open Matrix
open ConformallyFlat (eφ ev_eφ D_eφ)
open ConformalFRW (δ δ_self δ_ne ev_C)
open ConformalCongruence (coord ev_coord D_coord spw spw_zero sqDist ev_sqDist D_sqDist sqDist_nonneg)
open StaticConformal
open scoped ContDiff Topology

noncomputable section

variable {n : ℕ}

/-! ## The Einstein static universe -/

/-- `W = 1 + |x|²/(4a²)`. -/
def esuW (a : ℝ) : Scalar (n + 1) := C 1 + C (1 / (4 * a ^ 2)) * sqDist 0

theorem ev_esuW (a : ℝ) (x : Vec (n + 1)) :
    ev x (esuW a) = 1 + 1 / (4 * a ^ 2) * ev x (sqDist (0 : Vec (n + 1))) := by
  simp [esuW]

theorem esuW_pos (a : ℝ) (x : Vec (n + 1)) : 0 < ev x (esuW a) := by
  rw [ev_esuW]
  have := sqDist_nonneg (0 : Vec (n + 1)) x
  positivity

/-- `V = −log W`: `h = e^{2V} δ = W⁻² δ`, the round sphere of radius `a`. -/
def esuV (a : ℝ) : Scalar (n + 1) :=
  ⟨fun x => -Real.log ((esuW a).val x), by
    have hW : ContDiff ℝ ∞ (esuW (n := n) a).val := (esuW a).property
    exact (hW.log fun x => (esuW_pos a x).ne').neg⟩

theorem ev_esuV (a : ℝ) (x : Vec (n + 1)) : ev x (esuV a) = -Real.log (ev x (esuW a)) := rfl

theorem esu_exp (a : ℝ) : eφ (esuV (n := n) a) (-1) = esuW a := by
  apply Subtype.ext; funext x
  change Real.exp (-1 * ev x (esuV a)) = ev x (esuW a)
  rw [ev_esuV, neg_one_mul, neg_neg, Real.exp_log (esuW_pos a x)]

theorem D_esuW (a : ℝ) (i : Fin (n + 1)) :
    D i (esuW (n := n) a) = C (1 / (4 * a ^ 2)) * (C (2 * spw i) * (coord i - C 0)) := by
  simp [esuW, D_sqDist]

theorem D0_esuV (a : ℝ) : D 0 (esuV (n := n) a) = 0 := by
  have h := congrArg (D 0) (esu_exp (n := n) a)
  rw [D_eφ, D_esuW, spw_zero] at h
  apply Subtype.ext; funext x
  have hx := congrArg (fun f : Scalar (n + 1) => ev x f) h
  simp only [map_mul, ev_C, ev_eφ, map_sub, ev_coord, mul_zero, zero_mul] at hx
  change ev x (D 0 (esuV a)) = 0
  have hp := Real.exp_pos (-1 * ev x (esuV a))
  have : -(Real.exp (-1 * ev x (esuV a)) * ev x (D 0 (esuV a))) = 0 := by linarith
  have := neg_eq_zero.1 this
  exact (mul_eq_zero.1 this).resolve_left hp.ne'

/-- **THEOREM** (first derivatives). `∂_i V = −spw_i x_i/(2a² W)`. -/
theorem esu_j1 {a : ℝ} (ha : a ≠ 0) (p : Vec (n + 1)) (i : Fin (n + 1)) :
    j1 (esuV a) p i = -(spw i * p i) / (2 * a ^ 2 * ev p (esuW a)) := by
  have h := congrArg (fun f : Scalar (n + 1) => ev p (D i f)) (esu_exp (n := n) a)
  simp only [D_eφ, D_esuW, map_mul, map_sub, ev_C, ev_eφ, ev_coord] at h
  rw [show Real.exp (-1 * ev p (esuV a)) = ev p (esuW a) by
    rw [← ev_eφ, esu_exp]] at h
  have hW := (esuW_pos a p).ne'
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  rw [j1, eq_div_iff (by positivity)]
  field_simp at h
  linear_combination (-1 / 2 : ℝ) * h

/-- **THEOREM** (second derivatives). `∂_j∂_i V = ∂_i V ∂_j V − spw_i δ_{ij}/(2a² W)`. -/
theorem esu_j2 {a : ℝ} (ha : a ≠ 0) (p : Vec (n + 1)) (i j : Fin (n + 1)) :
    j2 (esuV a) p j i = j1 (esuV a) p i * j1 (esuV a) p j -
      spw i * δ i j / (2 * a ^ 2 * ev p (esuW a)) := by
  have h := congrArg (fun f : Scalar (n + 1) => ev p (D j (D i f))) (esu_exp (n := n) a)
  simp only [D_eφ, D_esuW, D_mul, D_const, map_sub, D_coord, zero_mul, zero_add, sub_zero,
    map_mul, map_add, ev_C, ev_eφ, mul_zero, add_zero] at h
  rw [show Real.exp (-1 * ev p (esuV a)) = ev p (esuW a) by
    rw [← ev_eφ, esu_exp]] at h
  have hW := (esuW_pos a p).ne'
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  rw [j2, j1, j1]
  have hd : spw i * δ i j / (2 * a ^ 2 * ev p (esuW a)) =
      ev p (D i (esuV a)) * ev p (D j (esuV a)) - ev p (D j (D i (esuV a))) := by
    rw [div_eq_iff (by positivity)]
    field_simp at h
    linear_combination (-1 / 2 : ℝ) * h
  rw [hd]; ring

theorem sum_spw : ∑ a : Fin (n + 1), spw a = n := by
  rw [Fin.sum_univ_succ, spw_zero, zero_add]
  simp [spw, Fin.succ_ne_zero]

theorem spw_sq' (a : Fin (n + 1)) : spw a * spw a = spw a := ConformalCongruence.spw_sq a

/-- `|∇V|² = Q/(4a⁴W²)`, `Q = |x|²`. -/
theorem esu_sum_vv {a : ℝ} (ha : a ≠ 0) (p : Vec (n + 1)) :
    ∑ b, j1 (esuV a) p b * j1 (esuV a) p b =
      ev p (sqDist (0 : Vec (n + 1))) / (4 * a ^ 4 * ev p (esuW a) ^ 2) := by
  have hW := (esuW_pos a p).ne'
  simp only [esu_j1 ha, ev_sqDist, Finset.sum_div, Pi.zero_apply, sub_zero]
  refine Finset.sum_congr rfl fun b _ => ?_
  have := spw_sq' b
  field_simp
  linear_combination (4 * p b ^ 2) * this

/-- `ΔV = |∇V|² − n/(2a²W)`. -/
theorem esu_sum_Hv {a : ℝ} (ha : a ≠ 0) (p : Vec (n + 1)) :
    ∑ b, j2 (esuV a) p b b = ∑ b, j1 (esuV a) p b * j1 (esuV a) p b -
      n / (2 * a ^ 2 * ev p (esuW a)) := by
  simp only [esu_j2 ha, δ_self, mul_one, Finset.sum_sub_distrib, ← Finset.sum_div, sum_spw]

theorem esu_exp2 (a : ℝ) (p : Vec (n + 1)) : Real.exp (-2 * ev p (esuV a)) = ev p (esuW a) ^ 2 := by
  rw [ev_esuV, show -2 * -Real.log (ev p (esuW a)) = 2 * Real.log (ev p (esuW a)) by ring,
    StaticConformal.exp_split, Real.exp_log (esuW_pos a p)]

theorem esu_expV2 (a : ℝ) (p : Vec (n + 1)) :
    Real.exp (2 * ev p (esuV a)) = (ev p (esuW a) ^ 2)⁻¹ := by
  rw [show 2 * ev p (esuV a) = -(-2 * ev p (esuV a)) by ring, Real.exp_neg, esu_exp2]

/-- **THEOREM** (the link curvature of the Einstein static universe). `R[h] = n(n − 1)/a²`. -/
theorem esu_scalarH {a : ℝ} (ha : a ≠ 0) (p : Vec (n + 1)) :
    scalarH (esuV a) p = n * ((n : ℝ) - 1) / a ^ 2 := by
  have hW := (esuW_pos a p).ne'
  rw [scalarH, esu_exp2, esu_sum_Hv ha, esu_sum_vv ha]
  have hQ : ev p (sqDist (0 : Vec (n + 1))) = 4 * a ^ 2 * (ev p (esuW a) - 1) := by
    rw [ev_esuW]; field_simp; ring
  rw [hQ]
  field_simp
  ring

/-- **THEOREM** (the Einstein static universe). With `N = 1`, `h = W⁻² δ` (the round `n`-sphere of
radius `a`), dust at rest of density `ρ₀` with `α ρ₀ = (n − 1)/a²`, and
`Λ = (n − 1)(n − 2)/(2a²)`, Einstein's equation holds at every point. -/
theorem esu_einstein {a α ρ₀ : ℝ} (ha : a ≠ 0) (hρ : α * ρ₀ = ((n : ℝ) - 1) / a ^ 2)
    (p : Vec (n + 1)) :
    Einstein 0 (esuV a) (fluid 0 (esuV a) (C ρ₀) 0) (((n : ℝ) - 1) * ((n : ℝ) - 2) / (2 * a ^ 2)) α
      p := by
  have hW := (esuW_pos a p).ne'
  have hU : D 0 (0 : Scalar (n + 1)) = 0 := map_zero _
  rw [einstein_iff hU (D0_esuV a)]
  refine ⟨?_, fun j => ?_, fun i => ?_, fun i j => ?_⟩
  · rw [esu_scalarH ha, rho_fluid, ev_C]
    linear_combination (-2 : ℝ) * hρ
  · simp [fluid, δ_ne (Fin.succ_ne_zero j)]
  · simp [fluid, δ_ne (Fin.succ_ne_zero i)]
  · have hT : ev p (fluid 0 (esuV a) (C ρ₀) 0 i.succ j.succ) = 0 := by
      simp [fluid, δ_ne (Fin.succ_ne_zero i)]
    rw [hT, mul_zero, einC_ss, scalar_eq hU (D0_esuV a), ricci_eq hU (D0_esuV a),
      ricciJ, lapseA, esu_scalarH ha]
    simp only [StaticConformal.j1_zero, StaticConformal.j2_zero, δ_ne (Fin.succ_ne_zero _),
      StaticEinstein.δ_succ, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, sub_zero,
      zero_add, neg_zero, sub_self, mul_one, one_mul, zero_sub]
    rw [esu_sum_Hv ha, esu_sum_vv ha, esu_j2 ha, esu_expV2]
    have hQ : ev p (sqDist (0 : Vec (n + 1))) = 4 * a ^ 2 * (ev p (esuW a) - 1) := by
      rw [ev_esuW]; field_simp; ring
    rw [hQ]
    have hs : spw j.succ = 1 := by simp [spw, Fin.succ_ne_zero]
    rw [hs, StaticEinstein.δ_succ, ConformalFRW.δ, ConformalFRW.δ]
    by_cases hij : i = j
    · subst hij; simp only [ite_true]; field_simp; ring
    · simp only [hij, Ne.symm hij, ite_false]; ring

end

end Unification.Geometry.StaticWitness

#print axioms Unification.Geometry.StaticWitness.esuW
#print axioms Unification.Geometry.StaticWitness.ev_esuW
#print axioms Unification.Geometry.StaticWitness.esuW_pos
#print axioms Unification.Geometry.StaticWitness.esuV
#print axioms Unification.Geometry.StaticWitness.ev_esuV
#print axioms Unification.Geometry.StaticWitness.esu_exp
#print axioms Unification.Geometry.StaticWitness.D_esuW
#print axioms Unification.Geometry.StaticWitness.D0_esuV
#print axioms Unification.Geometry.StaticWitness.esu_j1
#print axioms Unification.Geometry.StaticWitness.esu_j2
#print axioms Unification.Geometry.StaticWitness.sum_spw
#print axioms Unification.Geometry.StaticWitness.spw_sq'
#print axioms Unification.Geometry.StaticWitness.esu_sum_vv
#print axioms Unification.Geometry.StaticWitness.esu_sum_Hv
#print axioms Unification.Geometry.StaticWitness.esu_exp2
#print axioms Unification.Geometry.StaticWitness.esu_expV2
#print axioms Unification.Geometry.StaticWitness.esu_scalarH
#print axioms Unification.Geometry.StaticWitness.esu_einstein
