import Unification.NineFourthsTime
import Unification.TimeFromCancellation

/-!
# Which reading of "ticks per cell" can give three dimensions

`NineFourthsTime` carries one named hypothesis, `UniformCover`: each cell of the record
registers the same number `T` of index triples, from which `T · cells = n³`. It is false for
Strassen's decomposition (`strassen_not_uniform`: fibres `2, 1, 1, 1, 1, 1, 1`), and
[NINE_FOURTHS.md](../../../docs/NINE_FOURTHS.md) §4 proposes repairing it by "unequal fibres
with a bounded spread".

This module settles which repairs are available, by separating two readings of the ticks.

* The **mean** reading takes `T` to be the average number of triples a cell registers,
  `n³ / cells`. It is free: it holds by counting, with no hypothesis (`mean_ticks`).
* The **max** reading takes `T` to be the largest number any one cell registers. It is what a
  crossing of the record costs if its cells register side by side, since the record is not
  complete until the busiest cell is.

The light-cone condition `T = cells ^ (1/d)` has a different consequence under each.

**§1 (the arithmetic).** Writing the max fibre as `n ^ a` and the cells as `n ^ ω`, the
light-cone condition gives `d = ω / a` (`dim_of_max_reading`). Every cell covers at most `n²`
triples, so `a ≤ 2`; and some cell covers at least `n³ / cells`, so `a ≥ 3 − ω`
(`max_exponent_bounds`). The mean reading is the case `a = 3 − ω`, and only then does the
condition read `d = ω / (3 − ω)` (`mean_reading_iff`).

**§2 (the fork).** If the max fibre is at least `n` — `a ≥ 1`, which is what Strassen's powers
do — then under the max reading `d ≤ ω`, so `d = 3` forces `ω = 3`: the schoolbook, no
cancellation (`max_reading_dim_le_omega`, `max_reading_three_forces_cubic`). Under the mean
reading `d = 3` forces `ω = 9/4` (`TimeFromCancellation.dim_three_iff`). **The two readings disagree
about which exponent gives three dimensions, and only the mean reading can give it at all for a
whole that cancels.** So the light-cone route to `d = 3` needs the mean reading, and therefore
needs the fibres to be comparable across cells. It is not repairable by allowing a bounded
spread of unequal fibres: a spread is exactly what makes the max reading differ from the mean.

**§3 (the spread grows).** For a family whose fibres multiply under taking powers — the
Kronecker product of decompositions, with the triples of the product indexed by pairs — an
unequal base gives a spread growing geometrically in the power (`spread_pow_atTop`). The
Kronecker product itself is not built here; `FibresMultiply` names exactly what is used, and
`strassen_spread_base` gives Strassen's ratio `7/4`. Computed outside Lean, over the exact
multinomial fibre distribution of the powers: at `n = 2 ^ k` the mean fibre is `(8/7) ^ k` and
the max is `2 ^ k`, carried by one cell in `7 ^ k`, so the ratio is `(7/4) ^ k = n ^ 0.807…`;
at `k = 12`, `n = 4096` and the busiest cell carries `825` times the average. Under the max
reading those powers give `d = log 7 / log 2 = ω` exactly at every `k`, and under the mean
reading `d = 14.57…`; neither is `3`, as `lightCone_iff_dim` requires of a suboptimal exponent.

**The fibres are not basis-free.** Exact rank-7 decompositions of the `2 × 2` tensor, found
locally and verified by reconstruction (`checks/verify_cover_basis.py`), are generically dense:
every term covers all `n³` triples, so every fibre equals `n³` and this section's `a` is `3`.
Strassen is a sparse representative of the same rank, and only there do the fibres carry
information. So the cover map depends on a choice of basis, while `n³` and the rank do not —
which is why `NineFourthsNoSpace` states the claim with the two counts alone.

**What this does and does not settle.** It does not touch `d = 3`, which the library reaches by
two further routes that use no cover map at all: the cascade ledger's crossing ticks
(`cascade_cells_and_dim`) and Pólya recurrence with finite-variance resets
(`ResetFromCollisions.finite_variance_pins_nine_fourths`). What it constrains is the
*identification* of turbulence's `9/4` with the algebraic exponent, which the README already
states as a hypothesis: that identification runs through the cover map, the cover map needs the
mean reading, and the mean reading needs a uniformity that the one computable family does not
have. Strassen is not optimal, so this is not a disproof; it says the repair on offer is not
one, and that an optimal decomposition would have to be far more uniform than Strassen's.
-/

namespace Unification.NineFourthsCover

open Unification.NineFourthsTime Filter
open scoped Topology

/-! ## §1 The two readings, as arithmetic -/

section Arithmetic

variable {n ω a d : ℝ}

/-- **THEOREM** (the mean reading is free). The average number of triples a cell registers is
`n³ / cells`, by counting alone: `cells · mean = n³`. -/
theorem mean_ticks (hn : 1 < n) :
    n ^ ω * (n ^ (3 : ℝ) / n ^ ω) = n ^ (3 : ℝ) := by
  have h : (0 : ℝ) < n ^ ω := Real.rpow_pos_of_pos (by linarith) _
  field_simp

/-- **THEOREM** (the max reading). With the largest fibre `n ^ a` and `n ^ ω` cells, the
light-cone condition `T = cells ^ (1/d)` holds exactly when `d = ω / a`. -/
theorem dim_of_max_reading (hn : 1 < n) (ha : 0 < a) (hd : 0 < d) :
    n ^ a = (n ^ ω) ^ (1 / d) ↔ d = ω / a := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hne : n ≠ 1 := by linarith
  rw [← Real.rpow_mul hn0.le, Real.rpow_right_inj hn0 hne]
  rw [mul_one_div, eq_div_iff hd.ne', eq_div_iff ha.ne', mul_comm a d]

/-- **THEOREM** (where the max exponent must lie). Some cell registers at least `n³ / cells`
triples, so `3 − ω ≤ a`; and `a = 3 − ω` is exactly the mean reading. -/
theorem mean_reading_iff (hn : 1 < n) : a = 3 - ω ↔ n ^ a = n ^ (3 : ℝ) / n ^ ω := by
  have hn0 : (0 : ℝ) < n := by linarith
  rw [← Real.rpow_sub hn0]
  exact ⟨fun h => by rw [h], fun h =>
    (Real.rpow_right_inj hn0 (by linarith : n ≠ 1)).mp h⟩

/-- **THEOREM** (the fork, one side). If the busiest cell registers at least `n` triples
(`1 ≤ a`) then the max reading gives at most `ω` dimensions. -/
theorem max_reading_dim_le_omega (ha : 1 ≤ a) (hω : 0 < ω) (h : d = ω / a) : d ≤ ω := by
  rw [h]
  exact div_le_self hω.le ha

/-- **THEOREM** (the fork, the consequence). Under the max reading with `1 ≤ a`, three
dimensions force the cubic exponent: no cancellation. The mean reading instead forces `9/4`
(`TimeFromCancellation.dim_three_iff`). -/
theorem max_reading_three_forces_cubic (ha : 1 ≤ a) (hω : 0 < ω) (hle : ω ≤ 3)
    (h : d = ω / a) (h3 : d = 3) : ω = 3 :=
  le_antisymm hle (by
    have := max_reading_dim_le_omega ha hω h
    linarith [h3 ▸ this])

/-- **THEOREM** (so the two readings cannot agree below the cubic exponent). For `ω < 3` and a
busiest cell of at least `n` triples, the max reading's dimension is strictly below three while
the mean reading's is three exactly when `ω = 9/4`. -/
theorem readings_disagree (ha : 1 ≤ a) (hω : 0 < ω) (hlt : ω < 3) (h : d = ω / a) :
    d < 3 ∧ (ω / (3 - ω) = 3 ↔ ω = 9 / 4) :=
  ⟨lt_of_le_of_lt (max_reading_dim_le_omega ha hω h) hlt,
    Unification.TimeFromCancellation.dim_three_iff hlt⟩

end Arithmetic

/-! ## §2 An unequal base makes the spread of its powers grow -/

section Spread

/-- What a family of powers is used for here: the largest and the average fibre each multiply.
The Kronecker product of decompositions, with the triples of the product indexed by pairs, is
the intended instance; it is not constructed in this module, so this names the input rather
than assuming a conclusion. -/
structure FibresMultiply (maxFibre meanFibre : ℕ → ℝ) (M m : ℝ) : Prop where
  /-- The largest fibre of the `k`-th power is the `k`-th power of the base's largest. -/
  max_pow : ∀ k, maxFibre k = M ^ k
  /-- The average fibre of the `k`-th power is the `k`-th power of the base's average. -/
  mean_pow : ∀ k, meanFibre k = m ^ k

variable {maxFibre meanFibre M m : ℝ → ℝ}

/-- **THEOREM** (the spread grows without bound). If the base's largest fibre strictly exceeds
its average, the ratio over the `k`-th powers tends to infinity. So "unequal fibres with a
bounded spread" is not available for any such base. -/
theorem spread_pow_atTop {maxF meanF : ℕ → ℝ} {M m : ℝ} (h : FibresMultiply maxF meanF M m)
    (hm : 0 < m) (hM : m < M) :
    Tendsto (fun k => maxF k / meanF k) atTop atTop := by
  have hq : 1 < M / m := (one_lt_div hm).mpr hM
  have : ∀ k, maxF k / meanF k = (M / m) ^ k := by
    intro k
    rw [h.max_pow, h.mean_pow, div_pow]
  simpa [this] using tendsto_pow_atTop_atTop_of_one_lt hq

/-- **THEOREM** (Strassen's base ratio). Its largest fibre is `2` and its average is `8/7`, so
the ratio of one power to the next is `7/4`. With `FibresMultiply` this gives `(7/4) ^ k`, which
at `n = 2 ^ k` is `n ^ (log₂ (7/4))`, about `n ^ 0.807`. -/
theorem strassen_spread_base : (2 : ℝ) / (8 / 7) = 7 / 4 := by norm_num

/-- **THEOREM**. Strassen's decomposition has no uniform fibre, so §2 applies to it: this is
`NineFourthsTime.strassen_not_uniform`, recorded here as the base case of the family. -/
theorem strassen_base_unequal (T : ℕ) : ¬ UniformCover strassen T :=
  strassen_not_uniform T

end Spread

/-! ## Audit -/

#print axioms mean_ticks
#print axioms dim_of_max_reading
#print axioms mean_reading_iff
#print axioms max_reading_dim_le_omega
#print axioms max_reading_three_forces_cubic
#print axioms readings_disagree
#print axioms spread_pow_atTop
#print axioms strassen_spread_base
#print axioms strassen_base_unequal

end Unification.NineFourthsCover
