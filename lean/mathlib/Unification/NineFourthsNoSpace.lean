import Unification.NineFourthsCover

/-!
# Nine fourths without space: the whole's work is the cube of the record's ticks

The library reaches `d = 3` from the exponents by a packing argument: the record is a
`d`-dimensional light cone of cells, each crossed at unit speed, and `T = V ^ (1/d)` holds
exactly when `d = ω / (3 − ω)` (`NineFourthsTime.lightCone_iff_dim`), which is `3` at `ω = 9/4`.
That argument is downstream. It speaks of cells with side lengths, of crossing, and — in the
reading where the ticks are the busiest cell's — of the moment a record is complete, which asks
for a clock shared by cells that premise 6 denies. Upstream there are no boxes to pack: space
is exchange that leaves no record (premise 18), and spacetime is where synchronisation bottoms
out (premise 25).

This module removes the geometry and keeps the content. Only two counts are used, each a count
of distinct things and neither comparing one cell with another:

* `V`, the whole's multiplications, which are the record's cells;
* `T = n³ / V`, the registrations each one costs, the mean over cells, free by counting
  (`NineFourthsCover.mean_ticks`).

**THEOREM (`cells_eq_ticks_cubed_iff`).** For `n > 1` and `V > 0`, `V = T³` holds exactly when
`V = n ^ (9/4)`, and `n ^ (9/4)` is the only solution. In exponent form
(`exponent_cube_iff`): `ω = 3 (3 − ω)` exactly when `ω = 9/4`.

So the nine-fourths claim, with no mesh, no side length, no crossing and no simultaneity, is:

> **the number of multiplications the whole makes is the cube of the registrations each one
> costs the record.**

The three is not a count of spatial directions. It is the number of index pairs of a bilinear
relation — `(i,k)`, `(k,j)`, `(i,j)` — which is what `NineFourthsTime.card_triples_le_rank`
counts to get `n³`, by a proof in which, as its docstring says, no coordinate, distance or mesh
appears. `cube_is_arity_not_dimension` records that the `3` in the cube and the `3` of
`card_triples_le_rank` are the same `3`.

**What this changes.** The named hypothesis `UniformCover` was introduced because `T` is a mean
and the cells' counts need not be equal. It is not needed here: `V` and `T` are aggregates, and
`V = T³` compares the two aggregates, never one cell with another. `NineFourthsCover` shows the
only reading of the ticks that needs uniformity is the one that also needs a shared clock. So
the geometric route carried a hypothesis that the mesh-free route does not, and the proposed
repair of that hypothesis was for a step the claim can do without.

**What it does not settle.** `V = T³` is the same arithmetic as `d = 3`; dropping the geometry
does not supply the exponent. What it does is state the claim in terms the ontology allows, so
that what remains to be shown is about the whole's exchange and not about packing. It also
leaves the identification of `V` with the record's cells where it was: a reading, and the one
`WholeRecord` names.
-/

namespace Unification.NineFourthsNoSpace

open Unification.NineFourthsTime

/-! ## The claim, with no geometry -/

section NoSpace

variable {n V ω : ℝ}

/-- The registrations each multiplication costs the record: the whole's `n³` registrations
shared over its `V` multiplications. A ratio of two counts; no cell is compared with another. -/
noncomputable def ticks (n V : ℝ) : ℝ := n ^ (3 : ℝ) / V

/-- **THEOREM** (nine fourths with no space). For `n > 1` and `V > 0`, the whole's work is the
cube of the record's ticks exactly when that work is `n ^ (9/4)`. -/
theorem cells_eq_ticks_cubed_iff (hn : 1 < n) (hV : 0 < V) :
    V = ticks n V ^ (3 : ℝ) ↔ V = n ^ ((9 : ℝ) / 4) := by
  have hn0 : (0 : ℝ) < n := by linarith
  have h3 : (0 : ℝ) < n ^ (3 : ℝ) := Real.rpow_pos_of_pos hn0 _
  have h94 : (0 : ℝ) < n ^ ((9 : ℝ) / 4) := Real.rpow_pos_of_pos hn0 _
  have hV3 : (0 : ℝ) < V ^ (3 : ℝ) := Real.rpow_pos_of_pos hV _
  rw [ticks, Real.div_rpow h3.le hV.le,
    show ((n : ℝ) ^ (3 : ℝ)) ^ (3 : ℝ) = n ^ (9 : ℝ) by
      rw [← Real.rpow_mul hn0.le]; norm_num,
    eq_div_iff hV3.ne',
    show V * V ^ (3 : ℝ) = V ^ (4 : ℝ) by
      have h := Real.rpow_add hV 1 3
      rw [Real.rpow_one] at h
      rw [← h]; norm_num]
  constructor
  · intro h
    have e : (V ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) = (n ^ (9 : ℝ)) ^ ((1 : ℝ) / 4) := by rw [h]
    rwa [← Real.rpow_mul hV.le, ← Real.rpow_mul hn0.le,
      show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one,
      show (9 : ℝ) * (1 / 4) = 9 / 4 by norm_num] at e
  · rintro rfl
    rw [← Real.rpow_mul hn0.le]
    norm_num

/-- **THEOREM** (the same, as exponents). The whole's exponent is three times the record's tick
exponent exactly at `9/4`. -/
theorem exponent_cube_iff : ω = 3 * (3 - ω) ↔ ω = 9 / 4 := by
  constructor <;> intro h <;> linarith

/-- **THEOREM** (the cube is the arity). The `3` in `V = T³` is the `3` of
`card_triples_le_rank`: the number of index pairs of a bilinear relation, counted with no
coordinate, distance or mesh. Over a carrier that cannot cancel, every decomposition of the
`n × n` matrix-multiplication tensor has at least `n ^ 3` terms, one per index triple. -/
theorem cube_is_arity_not_dimension {S : Type*} [Semiring S] [Nontrivial S] [NoZeroDivisors S]
    (hS : Unification.Dequantization.ZeroSumFree S) {n : ℕ} {ι : Type*} [Fintype ι] (D : Decomp S n ι) :
    n ^ 3 ≤ Fintype.card ι :=
  card_triples_le_rank hS D

/-- **THEOREM** (agreement with the geometric route). The mesh-free condition and the light-cone
condition at `d = 3` pick out the same exponent, so nothing is lost by dropping the packing. -/
theorem agrees_with_lightCone (hlt : ω < 3) :
    (ω = 3 * (3 - ω) ↔ ω = 9 / 4) ∧ (ω / (3 - ω) = 3 ↔ ω = 9 / 4) :=
  ⟨exponent_cube_iff, Unification.TimeFromCancellation.dim_three_iff hlt⟩

end NoSpace

/-! ## The two costs alone: the size variable drops out, and the dimension is an output -/

section Costs

variable {R V d : ℝ}

/-- **THEOREM** (`fourth_eq_cube_iff`). For positive costs, `V⁴ = R³` exactly when
`V = R^{3/4}`. -/
theorem fourth_eq_cube_iff (hR : 0 < R) (hV : 0 < V) :
    V ^ (4 : ℝ) = R ^ (3 : ℝ) ↔ V = R ^ ((3 : ℝ) / 4) := by
  constructor
  · intro h
    have e : (V ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) = (R ^ (3 : ℝ)) ^ ((1 : ℝ) / 4) := by rw [h]
    rwa [← Real.rpow_mul hV.le, ← Real.rpow_mul hR.le,
      show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one,
      show (3 : ℝ) * (1 / 4) = 3 / 4 by norm_num] at e
  · rintro rfl
    rw [← Real.rpow_mul hR.le]
    norm_num

/-- **THEOREM** (the claim with no size variable). Write `R` for what the record pays and `V`
for what the whole pays, so each multiplication costs the record `R / V` registrations. The
whole's cost is the cube of that ratio exactly when

  `V = R ^ (3/4)`:

**what the whole pays is the three-quarter power of what its record pays.** No size, no
dimension and no mesh appears. -/
theorem wholeCost_eq_threeQuarters (hR : 0 < R) (hV : 0 < V) :
    V = (R / V) ^ (3 : ℝ) ↔ V = R ^ ((3 : ℝ) / 4) := by
  have hV3 : (0 : ℝ) < V ^ (3 : ℝ) := Real.rpow_pos_of_pos hV _
  rw [Real.div_rpow hR.le hV.le, eq_div_iff hV3.ne',
    show V * V ^ (3 : ℝ) = V ^ (4 : ℝ) by
      have h := Real.rpow_add hV 1 3
      rw [Real.rpow_one] at h
      rw [← h]; norm_num]
  exact fourth_eq_cube_iff hR hV

/-- **THEOREM** (the dimension is an output). For a record of `d` dimensions the whole's cost is
`R ^ (d / (d + 1))`. The exponent `3/4` picks out `d = 3`, and only `3`. So the dimension is a
consequence of the ratio of the two costs, not an input to it: spacetime is downstream
(premise 3). -/
theorem dimension_from_cost_exponent (hd : 0 < d) : (3 : ℝ) / 4 = d / (d + 1) ↔ d = 3 := by
  have h1 : d + 1 ≠ 0 := by positivity
  rw [div_eq_div_iff (by norm_num) h1]
  constructor <;> intro h <;> linarith

/-- **THEOREM** (the chain, in the ontology's order). Suppose the record pays `n³`, one
registration per index triple of the bilinear relation (`card_triples_le_rank`, no mesh), and
the whole pays the three-quarter power of that. Then the whole pays `n^{9/4}`, each of its
multiplications costs the record `n^{3/4}` registrations — the cascade cutoff exponent — and the
record has three dimensions. Cost first; dimension after. -/
theorem chain_from_costs {n : ℝ} (hn : 1 < n)
    (hrecord : R = n ^ (3 : ℝ)) (hwhole : V = R ^ ((3 : ℝ) / 4)) :
    V = n ^ ((9 : ℝ) / 4) ∧ R / V = n ^ ((3 : ℝ) / 4) ∧
      ∀ d : ℝ, 0 < d → ((3 : ℝ) / 4 = d / (d + 1) ↔ d = 3) := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hVn : V = n ^ ((9 : ℝ) / 4) := by
    rw [hwhole, hrecord, ← Real.rpow_mul hn0.le]; norm_num
  refine ⟨hVn, ?_, fun d hd => dimension_from_cost_exponent hd⟩
  rw [hrecord, hVn, ← Real.rpow_sub hn0]
  norm_num

end Costs

/-! ## Audit -/

#print axioms cells_eq_ticks_cubed_iff
#print axioms exponent_cube_iff
#print axioms cube_is_arity_not_dimension
#print axioms agrees_with_lightCone
#print axioms fourth_eq_cube_iff
#print axioms wholeCost_eq_threeQuarters
#print axioms dimension_from_cost_exponent
#print axioms chain_from_costs

end Unification.NineFourthsNoSpace
