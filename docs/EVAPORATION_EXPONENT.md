# Evaporation exponent and the D = 4 coincidence

For a Schwarzschild–Tangherlini black hole in the fixed-coefficient blackbody model, the evaporation lifetime scales with the initial entropy as `t_evap ∝ S₀^((D−1)/(D−2))`. The Lean module derives this from the mass-loss equation and the initial entropy law. [Unification.EvaporationExponent](../lean/mathlib/Unification/EvaporationExponent.lean)

## Physical inputs

Fix the spacetime dimension `D ≥ 4` and use units with `c = ħ = k_B = 1`.

- The Schwarzschild–Tangherlini horizon radius satisfies `r^(D−3) ∝ M`, and the horizon area is proportional to `r^(D−2)`. [Tangherlini (1963)](https://link.springer.com/article/10.1007/BF02784569), [Emparan, Horowitz and Myers (2000), Eqs. 2.1–2.2 and 2.6](https://arxiv.org/pdf/hep-th/0003118)
- The entropy is proportional to the horizon area, so the initial entropy is `S₀ = c₁ M₀^a` with `a = (D−2)/(D−3)` and constant `c₁ > 0`. [Bekenstein (1973)](https://journals.aps.org/prd/abstract/10.1103/PhysRevD.7.2333), [Hawking (1975)](https://link.springer.com/article/10.1007/BF02345020)
- The surface gravity is `κ = (D−3)/(2r)`, so the Hawking temperature is `T_H = κ/(2π) = (D−3)/(4πr)`. [Hawking (1975)](https://link.springer.com/article/10.1007/BF02345020), [Emparan, Horowitz and Myers (2000), Eq. 2.4](https://arxiv.org/pdf/hep-th/0003118)
- The ideal bulk power is `P = σ_D A T_H^D ∝ r^(D−2) r^(−D) = r^(−2)`, taking the horizon area for `A` and unit greybody factors. Energy loss gives `dM/dt = −P = −k M^(−p)`, where `p = 2/(D−3)` and `k > 0` is fixed at fixed `D`. The temperature prefactor is included in `k`. Greybody corrections that leave the integrated emissivity mass-independent can rescale `k` without changing the exponent. [Emparan, Horowitz and Myers (2000), Eqs. 2.10–2.13 and Sec. 2](https://arxiv.org/pdf/hep-th/0003118)

## From the ODE to the lifetime

While `M > 0`, the chain rule gives `d(M^(p+1))/dt = −(p+1)k`. With initial mass `M₀` and a continuous zero-mass endpoint this fixes `t_evap = M₀^(p+1)/((p+1)k)`. The explicit trajectory reaches zero at that time as its first zero for `t ≥ 0`. The zero-mass endpoint is part of the idealised model.

Writing `b = p+1 = (D−1)/(D−3)` and substituting `S₀ = c₁ M₀^a` gives
`t_evap = (S₀/c₁)^(b/a)/(bk)` with `b/a = (D−1)/(D−2)`.

| Result | Lean declaration |
| --- | --- |
| Initial mass, positivity and the mass-loss equation before the endpoint | `evaporationMass_initial`, `evaporationMass_satisfies_ode` |
| Zero endpoint and convergence to it from below | `evaporationMass_zero_at_horizon`, `evaporationMass_tendsto_zero` |
| Lifetime forced by the mass-loss law and the endpoint conditions | `evaporation_lifetime_of_ode` |
| Entropy–lifetime scaling from the ODE and the initial entropy law | `tangherlini_lifetime_from_entropy` |
| Power-law elimination and evaluation of the exponent ratio | `time_from_entropy_elimination`, `evaporation_time_over_entropy_exponent` |

## Comparison with the metatime clock

The blow-up demand exponent is `d/2` for `d` spatial dimensions, so it is `(D−1)/2` here. Equating it to `(D−1)/(D−2)` and clearing denominators yields `(D−1)(D−4) = 0`. For physical dimensions `D ≥ 4`, the only root is `D = 4`, where both exponents are `3/2`. At `D = 5`, the mass–entropy exponent is `3/2`, the entropy–lifetime exponent is `4/3`, and the demand exponent is `2`. The coincidence is a numerical comparison between the evaporation and metatime models. [MetatimeBlowup.demandExponent](../lean/mathlib/Unification/MetatimeBlowup.lean)

Lean proves the equivalence in `entropy_metatime_exponents_eq_iff` for natural `D ≥ 4` and in `entropy_metatime_exponents_eq_iff_real` for real `D > 2`. The evaluations are `D4_scaling_exponents` and `D5_scaling_exponents`.

Ian Todd’s motivation for the comparison is a proposed registrar model in which a black hole measures down to the unit matrix and then to a `0×0` record. The proposal associates a deeper record with a longer return time. Its connection to the metatime clock remains conjectural.
