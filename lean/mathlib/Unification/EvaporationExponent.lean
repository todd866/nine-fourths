module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Evaporation exponents and entropy–lifetime scaling

Given the Schwarzschild–Tangherlini mass–entropy law and the blackbody mass-loss law,
the lifetime follows from the ODE. Eliminating the initial mass gives the entropy–lifetime
exponent `(D−1)/(D−2)`. The accompanying note explains the physical inputs.

For physical dimensions the entropy–lifetime exponent agrees with the separate metatime
demand exponent `(D−1)/2` exactly at `D = 4`.
-/

@[expose] public section

namespace Unification.EvaporationExponent

open Set
open scoped Topology

/-! ### Tangherlini scaling exponents (inputs as functions of D) -/

/-- Mass–entropy scaling exponent a = (D−2)/(D−3). -/
noncomputable def massEntropyExponent (D : ℝ) : ℝ :=
  (D - 2) / (D - 3)

/-- Mass–lifetime scaling exponent b = (D−1)/(D−3). -/
noncomputable def evaporationTimeExponent (D : ℝ) : ℝ :=
  (D - 1) / (D - 3)

/-- ODE exponent p = 2/(D−3) in dM/dt = −k M^{−p}. -/
noncomputable def evaporationODEExponent (D : ℝ) : ℝ :=
  2 / (D - 3)

/-- Entropy–lifetime exponent b/a = (D−1)/(D−2) (when denominators are nonzero). -/
noncomputable def entropyEvaporationExponent (D : ℝ) : ℝ :=
  (D - 1) / (D - 2)

/-- Metatime blow-up exponent α = (D−1)/2 from the separate clock modules. -/
noncomputable def metatimeAlpha (D : ℝ) : ℝ :=
  (D - 1) / 2

theorem evaporationODEExponent_add_one {D : ℝ} (hD : D ≠ 3) :
    evaporationODEExponent D + 1 = evaporationTimeExponent D := by
  unfold evaporationODEExponent evaporationTimeExponent
  field_simp [hD]
  ring

theorem evaporation_time_over_entropy_exponent {D : ℝ} (hD₃ : D ≠ 3) (hD₂ : D ≠ 2) :
    evaporationTimeExponent D / massEntropyExponent D = entropyEvaporationExponent D := by
  unfold evaporationTimeExponent massEntropyExponent entropyEvaporationExponent
  field_simp [hD₃, hD₂]

/-! ### Part 1 — eliminating mass between entropy and lifetime -/

noncomputable def entropyFromMass (c₁ a M : ℝ) : ℝ :=
  c₁ * M ^ a

noncomputable def timeFromMass (c₂ b M : ℝ) : ℝ :=
  c₂ * M ^ b

/-- If `S(M) = c₁ M^a` and `t(M) = c₂ M^b` with positive constants and `M > 0`, then
`t = c₂ (S/c₁)^{b/a}` as an identity on power functions. -/
theorem time_from_entropy_elimination {c₁ c₂ a b M : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (ha : a ≠ 0) (hM : 0 < M) :
    timeFromMass c₂ b M = c₂ * (entropyFromMass c₁ a M / c₁) ^ (b / a) := by
  have hquot : entropyFromMass c₁ a M / c₁ = M ^ a := by
    unfold entropyFromMass
    rw [mul_comm, mul_div_cancel_right₀ _ hc₁.ne']
  have hab : a * (b / a) = b := by
    rw [mul_comm, div_mul_cancel₀ _ ha]
  rw [timeFromMass, hquot, ← Real.rpow_mul hM.le, hab]

/-- Ratio form: with the Tangherlini exponents at fixed `D`, the entropy–lifetime exponent
is `(D−1)/(D−2)`. -/
theorem time_proportional_to_entropy_power {c₁ c₂ D M : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hD₃ : D ≠ 3) (hD₂ : D ≠ 2) (hM : 0 < M) :
    timeFromMass c₂ (evaporationTimeExponent D) M =
      let S := entropyFromMass c₁ (massEntropyExponent D) M
      c₂ * (S / c₁) ^ (entropyEvaporationExponent D) := by
  have ha : massEntropyExponent D ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hD₂) (sub_ne_zero.mpr hD₃)
  simpa only [evaporation_time_over_entropy_exponent hD₃ hD₂]
    using
      time_from_entropy_elimination (c₁ := c₁) (c₂ := c₂)
        (a := massEntropyExponent D) (b := evaporationTimeExponent D) hc₁ hc₂ ha hM

/-! ### Part 2 — explicit evaporation ODE -/

noncomputable def evaporationMass (M₀ k p t : ℝ) : ℝ :=
  (M₀ ^ (p + 1) - (p + 1) * k * t) ^ (1 / (p + 1))

noncomputable def evaporationHorizonTime (M₀ k p : ℝ) : ℝ :=
  M₀ ^ (p + 1) / ((p + 1) * k)

lemma evaporation_inner_pos {M₀ k p t : ℝ} (hM₀ : 0 < M₀) (hk : 0 < k) (hp : 0 < p)
    (ht : t < evaporationHorizonTime M₀ k p) :
    0 < M₀ ^ (p + 1) - (p + 1) * k * t := by
  unfold evaporationHorizonTime at ht
  have hp1 : 0 < p + 1 := by linarith
  have hden : 0 < (p + 1) * k := mul_pos hp1 hk
  exact sub_pos.mpr (by simpa only [mul_comm _ t] using (lt_div_iff₀ hden).mp ht)

lemma evaporationMass_pos {M₀ k p t : ℝ} (hM₀ : 0 < M₀) (hk : 0 < k) (hp : 0 < p)
    (ht : t < evaporationHorizonTime M₀ k p) :
    0 < evaporationMass M₀ k p t := by
  unfold evaporationMass
  exact Real.rpow_pos_of_pos (evaporation_inner_pos hM₀ hk hp ht) _

theorem evaporationMass_zero_at_horizon {M₀ k p : ℝ} (hM₀ : 0 < M₀) (hk : 0 < k) (hp : 0 < p) :
    evaporationMass M₀ k p (evaporationHorizonTime M₀ k p) = 0 := by
  unfold evaporationMass evaporationHorizonTime
  have hp1 : 0 < p + 1 := by linarith
  have hden : 0 < (p + 1) * k := mul_pos hp1 hk
  rw [mul_comm ((p + 1) * k), div_mul_cancel₀ _ hden.ne', sub_self,
    Real.zero_rpow (one_div_ne_zero hp1.ne')]

theorem hasDerivAt_evaporationMass {M₀ k p t : ℝ} (hM₀ : 0 < M₀) (hk : 0 < k) (hp : 0 < p)
    (ht : t < evaporationHorizonTime M₀ k p) :
    HasDerivAt (evaporationMass M₀ k p) (-k * evaporationMass M₀ k p t ^ (-p)) t := by
  let u : ℝ → ℝ := fun s => M₀ ^ (p + 1) - (p + 1) * k * s
  have hp1 : 0 < p + 1 := by linarith
  have hu : 0 < u t := evaporation_inner_pos hM₀ hk hp ht
  have hd : HasDerivAt u (-((p + 1) * k)) t := by
    simpa only [u, zero_sub] using
      (hasDerivAt_const t (M₀ ^ (p + 1))).fun_sub (hasDerivAt_const_mul ((p + 1) * k))
  refine (hd.rpow_const (p := 1 / (p + 1)) (Or.inl hu.ne')).congr_deriv ?_
  change -((p + 1) * k) * (1 / (p + 1)) * u t ^ (1 / (p + 1) - 1) =
    -k * (u t ^ (1 / (p + 1))) ^ (-p)
  have hexp : 1 / (p + 1) * -p = 1 / (p + 1) - 1 := by
    field_simp [hp1.ne']
    ring
  have hcoeff : -((p + 1) * k) * (1 / (p + 1)) = -k := by
    field_simp [hp1.ne']
  rw [← Real.rpow_mul hu.le, hexp, hcoeff]

/-- The explicit mass trajectory solves `dM/dt = −k M^{−p}` on `[0, t_evap)`. -/
theorem evaporationMass_satisfies_ode {M₀ k p t : ℝ} (hM₀ : 0 < M₀) (hk : 0 < k) (hp : 0 < p)
    (ht₀ : 0 ≤ t) (ht : t < evaporationHorizonTime M₀ k p) :
    HasDerivAt (evaporationMass M₀ k p) (-k * evaporationMass M₀ k p t ^ (-p)) t ∧
      evaporationMass M₀ k p t > 0 := by
  exact ⟨hasDerivAt_evaporationMass hM₀ hk hp ht, evaporationMass_pos hM₀ hk hp ht⟩

theorem evaporationODEExponent_tangherlini {D : ℝ} (hD : D ≠ 3) (hD₄ : 4 ≤ D) :
    0 < evaporationODEExponent D ∧
      evaporationODEExponent D + 1 = evaporationTimeExponent D := by
  constructor
  · unfold evaporationODEExponent
    have hpos : 0 < D - 3 := by linarith
    positivity
  · exact evaporationODEExponent_add_one hD

theorem evaporationMass_initial {M₀ k p : ℝ} (hM₀ : 0 < M₀) (hp : 0 < p) :
    evaporationMass M₀ k p 0 = M₀ := by
  have hp1 : 0 < p + 1 := by linarith
  rw [evaporationMass, mul_zero, sub_zero, ← Real.rpow_mul hM₀.le,
    mul_one_div_cancel hp1.ne', Real.rpow_one]

theorem evaporationMass_continuous {M₀ k p : ℝ} (hp : 0 < p) :
    Continuous (evaporationMass M₀ k p) := by
  have hp1 : 0 < p + 1 := by linarith
  exact (continuous_const.sub ((continuous_const_mul _).comp continuous_id)).rpow_const
    (fun _ => Or.inr (by positivity))

theorem evaporationMass_tendsto_zero {M₀ k p : ℝ} (hM₀ : 0 < M₀) (hk : 0 < k) (hp : 0 < p) :
    Filter.Tendsto (evaporationMass M₀ k p) (𝓝[<] (evaporationHorizonTime M₀ k p)) (𝓝 0) := by
  rw [← evaporationMass_zero_at_horizon hM₀ hk hp]
  exact (evaporationMass_continuous hp).continuousAt.continuousWithinAt

/-- The mass-loss law forces the lifetime of any trajectory that stays positive until
its zero endpoint. The mean value theorem applies to `m^(p+1)`. -/
theorem evaporation_lifetime_of_ode {m : ℝ → ℝ} {M₀ k p T : ℝ}
    (hk : 0 < k) (hp : 0 < p) (hT : 0 < T)
    (hcont : ContinuousOn m (Icc 0 T)) (hinitial : m 0 = M₀) (hterminal : m T = 0)
    (hmpos : ∀ t ∈ Ioo 0 T, 0 < m t)
    (hode : ∀ t ∈ Ioo 0 T, HasDerivAt m (-k * m t ^ (-p)) t) :
    T = evaporationHorizonTime M₀ k p := by
  have hp1 : 0 < p + 1 := by linarith
  have hpow (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (fun s => m s ^ (p + 1)) (-((p + 1) * k)) t := by
    refine ((hode t ht).rpow_const (Or.inl (hmpos t ht).ne')).congr_deriv ?_
    rw [show p + 1 - 1 = p by ring]
    calc
      -k * m t ^ (-p) * (p + 1) * m t ^ p =
          -k * (p + 1) * (m t ^ (-p) * m t ^ p) := by ring
      _ = -((p + 1) * k) := by
        rw [← Real.rpow_add (hmpos t ht), neg_add_cancel, Real.rpow_zero]
        ring
  obtain ⟨_, _, hslope⟩ :=
    exists_hasDerivAt_eq_slope (fun s => m s ^ (p + 1)) (fun _ => -((p + 1) * k)) hT
      (hcont.rpow_const (fun _ _ => Or.inr hp1.le)) hpow
  rw [hterminal, hinitial, Real.zero_rpow hp1.ne', sub_zero, zero_sub,
    eq_div_iff hT.ne'] at hslope
  unfold evaporationHorizonTime
  rw [eq_div_iff (mul_pos hp1 hk).ne']
  linarith only [hslope]

/-- At fixed dimension and fixed mass-loss coefficient, the ODE lifetime is a power
of the initial entropy with exponent `(D−1)/(D−2)`. -/
theorem tangherlini_lifetime_from_entropy {m : ℝ → ℝ} {M₀ k D T c₁ : ℝ}
    (hD : 3 < D) (hM₀ : 0 < M₀) (hk : 0 < k) (hc₁ : 0 < c₁) (hT : 0 < T)
    (hcont : ContinuousOn m (Icc 0 T)) (hinitial : m 0 = M₀) (hterminal : m T = 0)
    (hmpos : ∀ t ∈ Ioo 0 T, 0 < m t)
    (hode : ∀ t ∈ Ioo 0 T, HasDerivAt m (-k * m t ^ (-evaporationODEExponent D)) t) :
    T = (1 / (evaporationTimeExponent D * k)) *
      (entropyFromMass c₁ (massEntropyExponent D) M₀ / c₁) ^
        (entropyEvaporationExponent D) := by
  have hp : 0 < evaporationODEExponent D := div_pos (by norm_num) (sub_pos.mpr hD)
  have hb : 0 < evaporationTimeExponent D := div_pos (by linarith) (sub_pos.mpr hD)
  have hD₂ : D ≠ 2 := by linarith
  rw [evaporation_lifetime_of_ode hk hp hT hcont hinitial hterminal hmpos hode,
    evaporationHorizonTime, evaporationODEExponent_add_one hD.ne']
  simpa only [timeFromMass, one_div_mul_eq_div] using
    (time_proportional_to_entropy_power (c₂ := 1 / (evaporationTimeExponent D * k))
      hc₁ (by positivity) hD.ne' hD₂ hM₀)

/-! ### Part 3 — entropy vs metatime exponent coincidence at D = 4 -/

theorem entropy_metatime_exponents_eq_iff_real {D : ℝ} (hD : 2 < D) (hD₁ : D ≠ 1) :
    entropyEvaporationExponent D = metatimeAlpha D ↔ D = 4 := by
  unfold entropyEvaporationExponent metatimeAlpha
  rw [div_eq_div_iff (sub_pos.mpr hD).ne' (by norm_num : (2 : ℝ) ≠ 0)]
  constructor
  · intro h
    have hfactor : (D - 1) * (D - 4) = 0 := by
      linear_combination -h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hD₁))
  · rintro rfl
    norm_num

theorem entropy_metatime_exponents_eq_iff {D : ℕ} (hD : 4 ≤ D) :
    entropyEvaporationExponent (D : ℝ) = metatimeAlpha (D : ℝ) ↔ D = 4 := by
  have hD' : (4 : ℝ) ≤ D := by exact_mod_cast hD
  rw [entropy_metatime_exponents_eq_iff_real (by linarith) (by linarith)]
  exact_mod_cast (Iff.rfl : D = 4 ↔ D = 4)

/-! ### Part 4 — explicit dimensions -/

theorem D4_scaling_exponents :
    massEntropyExponent 4 = 2 ∧
      evaporationTimeExponent 4 = 3 ∧
      entropyEvaporationExponent 4 = 3 / 2 ∧
      metatimeAlpha 4 = 3 / 2 ∧
      entropyEvaporationExponent 4 = metatimeAlpha 4 := by
  constructor <;> norm_num [massEntropyExponent, evaporationTimeExponent,
    entropyEvaporationExponent, metatimeAlpha]

theorem D5_scaling_exponents :
    massEntropyExponent 5 = 3 / 2 ∧
      evaporationTimeExponent 5 = 2 ∧
      entropyEvaporationExponent 5 = 4 / 3 ∧
      metatimeAlpha 5 = 2 ∧
      entropyEvaporationExponent 5 ≠ metatimeAlpha 5 := by
  constructor <;> norm_num [massEntropyExponent, evaporationTimeExponent,
    entropyEvaporationExponent, metatimeAlpha]

end Unification.EvaporationExponent
