# Isostatic jamming

Maxwell's count for a frictionless packing, and the isostatic coordination `Z_iso = 2d`, as rank statements about the rigidity matrix. The module is `Unification.Jamming.Isostatic`.

A packing of `N` particles in `d` dimensions is represented by a linear map

```text
R : (Fin (d * N) → K) →ₗ[K] (Fin C → K)
```

from displacements to contact extensions. `C` is the number of contacts. When each particle has an integer coordination `Z` and `N * Z` is even, `C = N * Z / 2` exactly (`contactCount_exact`). The global motions have dimension `globalMotions d = d * (d + 1) / 2`, which is `d` translations plus `d * (d - 1) / 2` rotations (`globalMotions_eq_translations_add_rotations`). In the plane this is 3; in space it is 6.

Lean 4.36.0 / Mathlib v4.36.0. The proofs use rank-nullity and the dual annihilator.

## Statement register

| Claim | Lean declaration | Status | What the formal statement is |
| --- | --- | --- | --- |
| A frictionless packing with `Z` contacts per particle is rigid only if `N * Z / 2` is at least `d * N` minus the global motions | `maxwell_counting`, `maxwell_coordination`, `maxwell_three_dimensional` | **PROVED** | If `finrank (ker R) = globalMotions d`, then `d * N ≤ C + globalMotions d`. With codomain dimension `N * Z / 2`, this is `d * N ≤ N * Z / 2 + globalMotions d`. In three dimensions the same bound is `3 * N ≤ N * Z / 2 + 6`. cf. Maxwell 1864. `maxwell_coordination` and `maxwell_three_dimensional` do not assume `Even (N * Z)`. |
| `Z_iso = 2d` makes the contact count equal the number of degrees of freedom | `isoCoordination`, `iso_contactCount` | **DEFINITION** | `isoCoordination d = 2 * d` and `N * isoCoordination d / 2 = d * N`. |
| A square rigidity matrix is injective if and only if it is surjective | `isostatic_marginal` | **PROVED** | For `R : (Fin (d * N) → K) →ₗ (Fin (d * N) → K)`, injective if and only if surjective. The statement does not mention `Z`. |
| Deleting any one contact at `Z = 2d` leaves a zero mode | `isostatic_remove_contact_rank_deficit`, `isostatic_remove_contact_zero_mode` | **PROVED-WEAKER** | Missing: a coordination `Z`, a contact, and a deletion. Proved: if `0 < d * N`, every linear map into `Fin (d * N - 1)` has kernel dimension at least 1, so `ker ≠ ⊥`. |
| The excess `Z - Z_iso` determines the number of independent self-stress states | `self_stress_dim`, `self_stress_eq_excess` | **PROVED** | If `ker R = ⊥`, rank-nullity for `R` forces `rank R = d * N`, and `dim (range R) + dim (annihilator of the range) = dim (codomain)` gives `finrank (ker R.dualMap) = C - d * N`. When `C = N * Z / 2`, `Z ≥ 2d`, and `N * Z` is even, that dimension equals `N * (Z - Z_iso) / 2`. |
| A settlement network that is just rigid at isostaticity fails when one contact is lost, just as a species network does | — | **THESIS** | An interpretive reading of `isostatic_remove_contact_zero_mode`. It is not a Lean theorem and it does not identify a settlement or a species network with a rigidity matrix. |

## 1. Maxwell counting (`PROVED`)

`rigidityMatrix_rank_le_contacts` is the rank inequality: the rank of `R` is at most the number of contacts. `rigidityMatrix_rank_nullity` is rank-nullity: that rank plus the kernel dimension equals `d * N`.

Infinitesimal rigidity is the kernel hypothesis `finrank (ker R) = globalMotions d`: the kernel is exactly as large as the rigid motions, so there is no further zero mode. Substituting it yields `maxwell_counting`,

```text
d * N ≤ C + globalMotions d.
```

`maxwell_coordination` is the same bound with codomain dimension `N * Z / 2`. `maxwell_three_dimensional` is the three-dimensional case, cf. Maxwell 1864: a rigid spatial frame satisfies `3 * N ≤ N * Z / 2 + 6`. Exactness of `N * Z / 2` is the separate lemma `contactCount_exact`. These two theorems do not assume `Even (N * Z)`.

The inequality is necessary. Dependent contacts can make the rank strictly smaller than `C`, so a packing that meets the count can still have an extra zero mode.

## 2. The isostatic point (`DEFINITION`, `PROVED`, `PROVED-WEAKER`)

`isoCoordination d = 2 * d`. O'Hern, Silbert, Liu, and Nagel take this as the marginal coordination of a frictionless packing (cf. O'Hern, Silbert, Liu, and Nagel 2003). `iso_contactCount` unfolds that definition: the contact count equals the number of degrees of freedom,

```text
N * Z_iso / 2 = d * N.
```

`isostatic_marginal` is the square alternative: a map on `Fin (d * N)` is injective if and only if it is surjective. That statement does not mention `Z`.

`isostatic_remove_contact_rank_deficit` and `isostatic_remove_contact_zero_mode` do not delete a contact. If `0 < d * N`, every linear map from `Fin (d * N)` into `Fin (d * N - 1)` has kernel dimension at least

```text
d * N - (d * N - 1) = 1,
```

and therefore `ker ≠ ⊥`. That kernel fact is `LinearMap.ker_ne_bot_of_finrank_lt` specialised to a codomain one dimension smaller. A coordination, a contact, and a deletion are absent from both statements, and neither proof uses `iso_contactCount`. The packing sentence "deleting any one contact at `Z = 2d` leaves a zero mode" is **PROVED-WEAKER**.

This `Z_iso` does not subtract `globalMotions d`. Section 1 is the finite-frame count. The square count in this section is coordination `2d`.

## 3. Excess contacts (`PROVED`)

A self-stress is a vector in `ker R.dualMap`: a load on the contacts with no net force on any particle. `self_stress_dim` assumes `ker R = ⊥` and concludes

```text
finrank (ker R.dualMap) = C - d * N.
```

The proof is rank-nullity for `R`, which forces `rank R = d * N`, and the identity `dim (range) + dim (annihilator of the range) = dim (codomain)`. `self_stress_eq_excess` rewrites the contact excess, under `Z ≥ Z_iso` and even `N * Z`, as

```text
N * (Z - Z_iso) / 2.
```

That is the number of independent self-stress states. The factor `N / 2` is the same handshake that sends a per-particle coordination to a contact count.

## 4. TIES reading (`THESIS`)

A settlement network poised at isostaticity has no spare contact. Losing one contact leaves a zero mode, by the rank deficit in Section 2, and the network fails. The same counting applies to a species network: just rigid at `Z_iso`, it likewise fails when one contact is lost.

This is a reading of `isostatic_remove_contact_zero_mode`. It is **THESIS**. No settlement, species, or contact in either network is formalised here, and nothing in `Unification.Jamming.Isostatic` states it.

## References

- Maxwell, J. C. (1864). On the calculation of the equilibrium and stiffness of frames. *The London, Edinburgh, and Dublin Philosophical Magazine and Journal of Science* 27, 294–299. DOI `10.1080/14786446408643668` (resolved on Crossref).
- O'Hern, C. S., Silbert, L. E., Liu, A. J., and Nagel, S. R. (2003). Jamming at zero temperature and zero applied stress: The epitome of disorder. *Physical Review E* 68, 011306. DOI `10.1103/PhysRevE.68.011306` (resolved on Crossref).
