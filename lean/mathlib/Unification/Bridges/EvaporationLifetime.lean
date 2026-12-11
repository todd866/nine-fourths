import Unification.BlackHole
import Unification.EvaporationExponent

/-!
# Evaporation lifetime from a radiation law

Under the assumed fourth-power radiation law, the time to zero mass scales as
the cube of the initial mass or the three-halves power of the initial entropy.
The area contributes two powers of mass and the fourth power of temperature
contributes minus four, giving the inverse-square mass loss in the evaporation ODE.
-/

namespace Unification.Bridges.EvaporationLifetime

open BlackHole EvaporationExponent Set

/-- Suppose a continuous mass trajectory on `[0,T]` starts at positive mass `M₀`,
stays positive on `(0,T)`, and ends at zero. If its energy derivative there is
`-κ` times the area times the fourth power of the temperature, its endpoint time
equals the dimension-four ODE horizon time. Equivalently, it is the initial
entropy in units of the entropy at mass one, raised to the power `3/2` and
divided by `3*k`, where `k` is the mass-loss coefficient at unit mass. -/
theorem lifetime_of_radiation_law (pc : PhysicalConstants) {κ M₀ T : ℝ} {m : ℝ → ℝ}
    (hκ : 0 < κ) (hM₀ : 0 < M₀) (hT : 0 < T)
    (hcont : ContinuousOn m (Icc 0 T)) (hinitial : m 0 = M₀) (hterminal : m T = 0)
    (hmpos : ∀ t ∈ Ioo 0 T, 0 < m t)
    (hrad : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => massEnergy pc (m s))
      (-κ * horizonArea pc (m t) * hawkingTemp pc (m t) ^ 4) t) :
    let k := κ * horizonArea pc 1 * hawkingTemp pc 1 ^ 4 / pc.c ^ 2
    T = evaporationHorizonTime M₀ k (evaporationODEExponent 4) ∧
      T = (bhEntropy pc M₀ / bhEntropy pc 1) ^ entropyEvaporationExponent 4 / (3 * k) := by
  intro k
  have hc : pc.c ^ 2 ≠ 0 := pow_ne_zero _ pc.hc.ne'
  have hk : 0 < k := div_pos
    (mul_pos (mul_pos hκ (horizonArea_pos pc zero_lt_one))
      (pow_pos (hawkingTemp_pos pc zero_lt_one) _)) (pow_pos pc.hc _)
  have hp : evaporationODEExponent 4 = 2 := by norm_num [evaporationODEExponent]
  have hode (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt m (-k * m t ^ (-evaporationODEExponent 4)) t := by
    have hm := hmpos t ht
    have harea : horizonArea pc (m t) = horizonArea pc 1 * m t ^ 2 := by
      simp only [horizonArea_eq, one_pow, mul_one]
      ring
    have htemp : hawkingTemp pc (m t) = hawkingTemp pc 1 / m t := by
      simp only [hawkingTemp, mul_one, div_div]
      ring
    have hd := (hrad t ht).div_const (pc.c ^ 2)
    simp only [massEnergy, mul_div_cancel_right₀ _ hc] at hd
    refine hd.congr_deriv ?_
    rw [harea, htemp, hp, Real.rpow_neg hm.le, Real.rpow_two]
    dsimp only [k]
    field_simp [hm.ne', hc]
  have htime := evaporation_lifetime_of_ode hk (by rw [hp]; norm_num) hT
    hcont hinitial hterminal hmpos hode
  refine ⟨htime, ?_⟩
  have hentropy : bhEntropy pc M₀ / bhEntropy pc 1 = M₀ ^ (2 : ℝ) := by
    rw [Real.rpow_two, div_eq_iff (bhEntropy_pos pc zero_lt_one).ne']
    simp only [bhEntropy, one_pow, mul_one]
    ring
  rw [htime, evaporationHorizonTime, hp, hentropy, ← Real.rpow_mul hM₀.le]
  norm_num [entropyEvaporationExponent]

#print axioms lifetime_of_radiation_law

end Unification.Bridges.EvaporationLifetime
