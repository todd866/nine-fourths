import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Prod

/-!
# The record as an order of registrations: Mirsky's bound in place of the packing

The library reaches `d = 3` by a packing argument (`MeshBridge`, `NineFourthsTime.lightCone_iff_dim`).
The record's work, `W = n ^ 3` registrations over a carrier that cannot cancel
(`NineFourthsTime.card_triples_le_rank`), is laid out as `V` cells each making `T` registrations, with

* `V · T = W`, and
* `T = V ^ (1/d)`, the light cone: a crossing at one cell per step.

At `d = 3` these give `V = n ^ (9/4)` cells and `T = n ^ (3/4)` steps. The whole's cost is a different
number, the algebraic rank exponent `ω` over a field; the record's exponent `3d/(d+1)` and `ω` meet
exactly when `d = ω / (3 − ω)` (`CancellationMeet.coincidence_iff_dim`), which at `ω = 9/4` is `3` and
only `3`. That meeting of two costs is the theorem; nothing here derives it.

The first relation asks more than counting. As an equation it needs every cell busy at every step and
all of them finishing together — a clock shared between cells, which premise 6 denies — and equal work
per cell, the hypothesis `UniformCover`. The second is a side length.

This module replaces the first and relocates the second. A record is an order of registrations: each
happens after what it waited for. Its *height* is a number of steps it can be laid out in — at least its
longest chain, a property of the order and not of any clock — and its *width* is the most registrations
any one step carries, registrations that constrain each other not at all (`level_isAntichain`).

* `card_le_height_mul_width` (the counting half of Mirsky's theorem): `W ≤ height · width` for every
  record. No equal shares, no shared clock, no mesh.
* `width_ge`, `height_ge`: if the width is the `d`-th power of the height — the one place a dimension
  still enters, now as the growth of an order rather than as a length — then `width ≥ W ^ (d/(d+1))`
  and `height ≥ W ^ (1/(d+1))`. At `d = 3` and `W = n ^ 3`: width at least `n ^ (9/4)`, height at least
  `n ^ (3/4)`.
* `packed_attains`: the packing's own record, `V` cells each registering in turn, attains Mirsky's bound,
  and with `V = T ^ 3` it has the shape and meets `width_ge` with equality. So the shape is inhabited, the
  bounds are sharp, and the packing law is the equality case of an inequality that holds for every record.

So the record side of the coincidence is a minimum over orders: `n ^ (9/4)` is the fewest registrations a
record of this shape can hold mutually unconstrained, whatever share of the work each one does.

**Not done here.** The shape `width = height ^ d` is assumed. Deriving it from registration is now the
open step on the record side; the mesh has moved into it, not gone.

**Dictionary.** `n ^ (3/4)` here is a height, a count of steps. In Kolmogorov's cascade
`Re ^ (3/4) = L/η` counts cells per side, and the number of small-eddy turnovers across the cascade is
`Re ^ (1/2)`. The first two are the same number only through the identification of steps with cells
crossed, which is the shape hypothesis.
-/

namespace Unification.NineFourthsOrder

section Order

variable {α : Type*} [Fintype α] [DecidableEq α] [Preorder α]

/-- **A record as an order of registrations.** `lvl` assigns each registration a step, strictly
later than the step of anything it had to wait for. Two registrations at the same step put no
constraint on each other — "at once" in the only sense a record has, needing no clock shared
between them, which premise 6 denies. `height` is how many steps the record takes (its ticks);
`width` is the most registrations any one step carries (its cells). Nothing here is a length. -/
structure RecordOrder (α : Type*) [Fintype α] [DecidableEq α] [Preorder α] where
  /-- The step at which each registration happens. -/
  lvl : α → ℕ
  /-- A registration happens strictly after anything it waited for. -/
  lvl_lt : ∀ {a b : α}, a < b → lvl a < lvl b
  /-- How many steps the record takes. -/
  height : ℕ
  /-- Every registration happens at some step of the record. -/
  lvl_lt_height : ∀ a, lvl a < height
  /-- The most registrations any one step carries. -/
  width : ℕ
  /-- No step carries more than that. -/
  card_level_le : ∀ i, (Finset.univ.filter (fun a => lvl a = i)).card ≤ width

namespace RecordOrder

/-- **THEOREM** (Mirsky's bound, and the shared clock is gone). The registrations a record
carries are at most its height times its width. The packing argument instead *equates* work with
cells times ticks, which asks that every cell be busy at every step and that all of them finish
together — a clock shared between cells. This asks neither: only that each registration happen
after what it waited for. -/
theorem card_le_height_mul_width (R : RecordOrder α) :
    Fintype.card α ≤ R.height * R.width := by
  classical
  have hcard : (Finset.univ : Finset α).card
      = ∑ i ∈ Finset.range R.height, (Finset.univ.filter (fun a => R.lvl a = i)).card :=
    Finset.card_eq_sum_card_fiberwise (fun a _ => Finset.mem_range.2 (R.lvl_lt_height a))
  calc Fintype.card α = ∑ i ∈ Finset.range R.height,
        (Finset.univ.filter (fun a => R.lvl a = i)).card := hcard
    _ ≤ ∑ _i ∈ Finset.range R.height, R.width :=
        Finset.sum_le_sum (fun i _ => R.card_level_le i)
    _ = R.height * R.width := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- **THEOREM** (a step carries no two comparable registrations). Each step of a record is an
antichain: if one registration waited for another they are at different steps. So "the width" is
the most that are mutually unconstrained, with no appeal to simultaneity. -/
theorem level_isAntichain (R : RecordOrder α) (i : ℕ) :
    ∀ a ∈ Finset.univ.filter (fun a => R.lvl a = i),
      ∀ b ∈ Finset.univ.filter (fun a => R.lvl a = i), ¬ a < b := by
  intro a ha b hb hab
  simp only [Finset.mem_filter] at ha hb
  exact absurd (R.lvl_lt hab) (by rw [ha.2, hb.2]; exact lt_irrefl i)

/-- Under the shape `width = height ^ d`, the registrations are at most `height ^ (d + 1)`. -/
theorem card_le_height_rpow (R : RecordOrder α) {d : ℝ} (hT : 0 < R.height)
    (hshape : (R.width : ℝ) = (R.height : ℝ) ^ d) :
    (Fintype.card α : ℝ) ≤ (R.height : ℝ) ^ (d + 1) := by
  have hT0 : (0 : ℝ) < (R.height : ℝ) := by exact_mod_cast hT
  have : (Fintype.card α : ℝ) ≤ (R.height : ℝ) * (R.width : ℝ) := by
    exact_mod_cast R.card_le_height_mul_width
  rw [hshape] at this
  rwa [Real.rpow_add_one hT0.ne' d, mul_comm]

/-- **THEOREM** (`width_ge`: the whole's count is bounded below, with no mesh). Suppose the
record's width is the `d`-th power of its height — the one place a dimension still enters, now
a statement about the shape of an order and not about a side length. Then a record carrying `W`
registrations has width at least `W ^ (d / (d + 1))`.

At `d = 3` and `W = n ^ 3` — one registration per index triple of the bilinear relation, which
`card_triples_le_rank` counts with no coordinate in sight — this reads `width ≥ n ^ (9/4)`.
The bound points the way a complexity claim needs: it says a record of this shape cannot carry
the job on fewer. -/
theorem width_ge (R : RecordOrder α) {d : ℝ} (hd : 0 < d) (hT : 0 < R.height)
    (hshape : (R.width : ℝ) = (R.height : ℝ) ^ d) :
    (Fintype.card α : ℝ) ^ (d / (d + 1)) ≤ (R.width : ℝ) := by
  have hd1 : (0 : ℝ) < d + 1 := by linarith
  have hT0 : (0 : ℝ) < (R.height : ℝ) := by exact_mod_cast hT
  have hW := R.card_le_height_rpow hT hshape
  calc (Fintype.card α : ℝ) ^ (d / (d + 1))
      ≤ ((R.height : ℝ) ^ (d + 1)) ^ (d / (d + 1)) :=
        Real.rpow_le_rpow (by positivity) hW (by positivity)
    _ = (R.width : ℝ) := by
        rw [← Real.rpow_mul hT0.le, mul_div_cancel₀ _ hd1.ne', hshape]

/-- **THEOREM** (`height_ge`). Under the same shape the record takes at least `W ^ (1 / (d + 1))`
steps: at `d = 3` and `W = n ^ 3`, at least `n ^ (3/4)`. This is a count of steps, and it is the
least height of any record of that shape, not the length of anything. -/
theorem height_ge (R : RecordOrder α) {d : ℝ} (hd : 0 < d) (hT : 0 < R.height)
    (hshape : (R.width : ℝ) = (R.height : ℝ) ^ d) :
    (Fintype.card α : ℝ) ^ (1 / (d + 1)) ≤ (R.height : ℝ) := by
  have hd1 : (0 : ℝ) < d + 1 := by linarith
  have hT0 : (0 : ℝ) < (R.height : ℝ) := by exact_mod_cast hT
  calc (Fintype.card α : ℝ) ^ (1 / (d + 1))
      ≤ ((R.height : ℝ) ^ (d + 1)) ^ (1 / (d + 1)) :=
        Real.rpow_le_rpow (by positivity) (R.card_le_height_rpow hT hshape) (by positivity)
    _ = (R.height : ℝ) := by
        rw [← Real.rpow_mul hT0.le, mul_one_div_cancel hd1.ne', Real.rpow_one]

end RecordOrder

/-- **The packing's record.** `V` cells, each making `T` registrations in turn: a registration
waits only for the earlier ones of its own cell. -/
def Packed (T V : ℕ) := Fin T × Fin V

instance (T V : ℕ) : Fintype (Packed T V) := inferInstanceAs (Fintype (Fin T × Fin V))
instance (T V : ℕ) : DecidableEq (Packed T V) := inferInstanceAs (DecidableEq (Fin T × Fin V))

instance (T V : ℕ) : Preorder (Packed T V) where
  le a b := a.2 = b.2 ∧ a.1 ≤ b.1
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ hab hbc := ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩

/-- The packing's record as a `RecordOrder`: its step is the registration's place in its own
cell's sequence; height `T`, width `V`. -/
def packedOrder (T V : ℕ) : RecordOrder (Packed T V) where
  lvl a := a.1.val
  lvl_lt {a b} h := by
    obtain ⟨⟨hc, hle⟩, hnot⟩ := h
    have : ¬ b.1 ≤ a.1 := fun h' => hnot ⟨hc.symm, h'⟩
    exact Fin.lt_def.1 (lt_of_not_ge this)
  height := T
  lvl_lt_height a := a.1.isLt
  width := V
  card_level_le i := by
    classical
    calc (Finset.univ.filter (fun a : Packed T V => a.1.val = i)).card
        ≤ (Finset.univ : Finset (Fin V)).card :=
          Finset.card_le_card_of_injOn (fun a => a.2) (fun _ _ => Finset.mem_univ _)
            (by
              intro a ha b hb hab
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
              exact Prod.ext (Fin.ext (ha.trans hb.symm)) hab)
      _ = V := by rw [Finset.card_univ, Fintype.card_fin]

/-- **THEOREM** (the packing is the equality case). The packing's record carries exactly height
times width registrations, so Mirsky's bound is attained, and with `V = T ^ 3` its width is the
cube of its height and `width_ge` holds with equality: `(T ^ 4) ^ (3/4) = T ^ 3`. So the shape
hypothesis is inhabited, the bound is sharp, and the packing argument is the one record on which
the inequality becomes the equation `V · T = W` it assumed. -/
theorem packed_attains (T : ℕ) :
    Fintype.card (Packed T (T ^ 3)) = (packedOrder T (T ^ 3)).height * (packedOrder T (T ^ 3)).width ∧
      ((packedOrder T (T ^ 3)).width : ℝ) = ((packedOrder T (T ^ 3)).height : ℝ) ^ (3 : ℝ) ∧
      (Fintype.card (Packed T (T ^ 3)) : ℝ) ^ ((3 : ℝ) / (3 + 1)) =
        ((packedOrder T (T ^ 3)).width : ℝ) := by
  have hcard : Fintype.card (Packed T (T ^ 3)) = T * T ^ 3 := by
    show Fintype.card (Fin T × Fin (T ^ 3)) = _
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  refine ⟨hcard, ?_, ?_⟩
  · show ((T ^ 3 : ℕ) : ℝ) = (T : ℝ) ^ (3 : ℝ)
    rw [Nat.cast_pow, ← Real.rpow_natCast]; norm_num
  · show ((Fintype.card (Packed T (T ^ 3)) : ℕ) : ℝ) ^ ((3 : ℝ) / (3 + 1)) = ((T ^ 3 : ℕ) : ℝ)
    rw [hcard, show T * T ^ 3 = T ^ 4 by ring, Nat.cast_pow, Nat.cast_pow,
      ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg T)]
    norm_num

end Order

/-! ## Audit -/

#print axioms RecordOrder.card_le_height_mul_width
#print axioms RecordOrder.level_isAntichain
#print axioms RecordOrder.card_le_height_rpow
#print axioms RecordOrder.width_ge
#print axioms RecordOrder.height_ge
#print axioms packed_attains

end Unification.NineFourthsOrder
