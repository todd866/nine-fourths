# Clock-invariant patterns and ingression

Michael Levin, “[Ingressing Minds](https://doi.org/10.3390/philosophies11050161),”
*Philosophies* 11(5), 161 (2026). The Lean module
[`Speculative.Platonic`](../lean/mathlib/Speculative/Platonic.lean)
models parts of the paper's three hypotheses.

| Levin hypothesis | Status | What Lean proves |
| --- | --- | --- |
| 1. The spectrum runs from static truths to active patterns. | **Proved in the model** | `mem_patternAlgebra_iff_loop_sum` identifies polynomial patterns with sums of closed-loop monomials. `continuous_orbit_with_constant_patterns` gives changing pair data with every pattern value fixed in metatime. `stationary_patterns_write_nothing` gives zero writes for a stationary history. `accumulated_threshold_ingression` gives positive registered time once accumulated change reaches the threshold. `threshold_change_drives_ingression` gives a completed write when sustained change also meets the bandwidth window. |
| 2. Mind relates to body as mathematical facts relate to physics. | **One conditional instance** | `whole_registration_heat_ge` combines a separated-product count growing at least as `C n^(9/4)` with Landauer's per-cell lower bound to constrain actual heat. `normalized_registration_heat_ge` gives coefficient one when `C ≥ 1`, as in the calibrated Kolmogorov Reynolds ladder. |
| 3. Living beings have no monopoly on ingression. | **Substrate-generic bound** | Both heat theorems quantify over every registrar satisfying the Landauer interface. The bound depends on the cell-count requirement and bath temperature. The registrar's material-specific cell costs can vary. |

**Ingression in the model.** A code reads selected loop-pattern values and updates a
separate record. `ingress_eq_of_sameOrbit` gives identical updates for representatives
of the same clock orbit. `ingress_cells_and_minHeat_le` bounds the number of independent
record directions by the shadow dimension `k` and prices their minimum Landauer budget
at at most `k k_B T ln 2`. Actual heat can exceed that budget. The model does not
specify a finite-precision bit encoding for the loop values.
`ingress_preserves_triangle` keeps the whole's separating test unchanged.

**Scope.** The model leaves open the existence of a non-physical pattern space, a
continuum of agency, the identity of the mind–body and mathematics–physics relations,
and whether living or engineered systems gain competencies from such patterns.
It treats the `9/4` whole-product law as a premise.
`Hinge.ReynoldsLadder.toWholeProductScaling` supplies `C = 1` for the turbulent
instance. The ladder's H1 field `record_resolves_kolmogorov` supplies the record-size
requirement. Polynomial separation applies to one label with nonzero entries.

## Can two planarians with the same anatomy respond differently?

A clock shift can change the underlying description while leaving a pattern and its record unchanged. A different response under the **same** readout would rule out that particular explanation. This suggests a question about the origin of a double-headed planarian.

In [Durant et al. (2017), Figs. 1C, 4F and 5](https://doi.org/10.1016/j.bpj.2017.04.011), 23% of a cryptic group developed two heads in water. In separate groups, 1% of cryptic animals and 66% of double-headed animals failed to return to stable wild type under the reset condition. The last two rates are complements of the reported reset rates.

What fraction of animals that became double-headed **through the cryptic route** would fail to reset? If the source cohorts are comparable and switching simply selects animals with unchanged susceptibility, even allocating all the direct failures to switchers gives at most 1/23 ≈ 4.35%. If all routes to two heads yield the reference response, the prediction is 66%. The published margins alone do not tell us which applies. The clock model is one possible representation of this distinction.

The [regenerative memory analysis](REGENERATION.md) and [Lean module](../lean/mathlib/Speculative/Regeneration.lean) turn this into a bound. If the reference prediction holds and only the registration update can change the response, a supported closed-loop product must change on at least 61.65% of the switching population at the printed rates. The bound is conditional on that reader model. The study did not measure loop products.

[The two-edge example](REGENERATION.md#what-survives-when-the-loop-returns-to-its-initial-value) attains the bound in a reversible model. The intermediate loop product changes the response on 1,418 of 10,000 equally weighted words. After the map runs backwards, both edges have their original values. Only the separate response bit can distinguish those histories at the endpoint. The transport rule is specified in the model. Whether local interactions can produce it is open.

[Can local timing protect a pattern?](LOCAL_RING.md) gives a second example with a fixed nearest-neighbour rule. Two 31-site rings have identical counts of adjacent input pairs. One produces a single active site, the other two. Using the timing of the local loop comparisons raises the guaranteed tolerance from two input errors to three when the clocks are aligned. A [relative-delay rule](LOCAL_RING.md#reading-relative-delays) retains all three corrections even with a different starting phase at each site. The result is specific to these constructed signals.

[Transient agreement in a reversible wave](WAVE_CLOCK.md) gives an example in which all displayed phases can agree while the prior differences remain recoverable. The display on a 31-site ring can require 149 further bits to identify the input. The same forward dynamics returns the full device at tick 961. A constant nonzero winding prevents agreement under the stated symmetries.
