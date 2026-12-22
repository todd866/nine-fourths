import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Unification.CancellationMeet
import Unification.SharedEvent
import Unification.RegistrationCore

/-!
# The two nine-fourths: cells from the whole, ticks from not cancelling

The whole is reversible and cancels: its carrier is a field. The record cannot cancel: its
carrier is `ZeroSumFree`. This module states what each side pays for `n × n` matrix
multiplication. Three dimensions follow only when the record's ticks are read as one crossing
of its cells (`T = V ^ (1/d)`, `lightCone_iff_dim`); that reading is spacetime's form, put in.

## Status of each statement

* **THEOREM** (Lean, standard axioms only): everything stated with `theorem` below.
* **Named hypothesis**: `UniformCover` (§4), the one gap in the map from the whole's
  multiplications to record cells. It is a `structure` taken as an explicit argument.
* **READING**: the section *Readings* below. A reading interprets a theorem; it is neither a
  theorem nor an objection.
* **Proposed test**: the section *Proposed test* below. Not proved; checkable against data.

## Contents

1. *Three indices, no mesh.* In any bilinear decomposition of the matrix-multiplication tensor
   over a `ZeroSumFree` semiring without zero divisors, each term holds at most one index
   triple `(i, k, j)`, so the decomposition has at least `n ^ 3` terms
   (`card_triples_le_rank`). No coordinate, distance or mesh enters: `m = 3` is the count of
   the three indices of a bilinear map. Over `ℤ`, which cancels, two-by-two needs only `7 < 8`
   terms (`int_rank_seven`).
2. *Ticks from not cancelling.* With `V = n ^ w` cells and total work `W = n ^ m`, the ticks are
   `T = W / V = n ^ (m - w)`, at `(m, w) = (3, 9/4)` equal to `n ^ (3/4)`
   (`ticks_eq`, `ticks_nine_fourths`). The light-cone condition `T = V ^ (1/d)` holds iff
   `d = w / (m - w)` (`lightCone_iff_dim`), which is `3` (`lightCone_nine_fourths_iff`).
   For the cascade, the ledger's ticks `Re ^ (3/4)` are derived without space; cells
   `Re ^ 3 / T = Re ^ (9/4)` and `d = 3` follow (`cascade_cells_and_dim`).
   Each cell keeps its own count of the triples it covers (`cellCount`, a
   `RegistrationCore.TickCount ℕ`); the counts end, and their final values sum to at least
   `n ^ 3` (`sum_cellCount_final_ge`).
3. *Registration cost.* `n ^ (9/4) / n ^ (27/16) = n ^ (9/16)`, also in the cascade ledger's
   `Re` (`registration_cost_ratio`, `cascade_registration_cost`); the family of partly
   cancelling computations (`partial_family`) and how it differs from the intermittent family
   (`partial_vs_intermittent_ticks`).
4. *The map.* The cover relation is the map from the whole's multiplications to record cells
   (`exists_cover`, `cover_unique`); for the schoolbook decomposition it is a bijection
   (`schoolbook_cover_bijective`) and fills `T` layers of `V` cells one triple per slot
   (`schoolbook_layers`). Strassen's decomposition covers each triple once, and its first term
   holds two triples (`strassen_cover_once`, `strassen_first_term_two`). For a cancelling
   decomposition, equal fibres are the named hypothesis `UniformCover`, from which
   `T = n ^ 3 / r` follows (`UniformCover.ticks_mul_rank`).
5. *The subset ceiling.* `SharedEvent.subsetCeiling (k + 1) = k ^ 2 / (k + 1)`, the record
   exponent of `k`-index work in `k` dimensions (`subsetCeiling_succ_eq`); it meets the
   matrix-multiplication value only at `k = 3` (`subsetCeiling_succ_eq_cubic_iff`).

## Readings

* §2. The whole's work fills space: its `n ^ w` multiplications are the record's cells. The
  record cannot cancel, so what a cell does in one cancelling multiplication the record
  registers as `n ^ (m - w)` separate events. Time is the cost of not cancelling. Asking that
  this time be one crossing of the cells fixes the record's dimension at `w / (m - w) = 3`.
* §3. `n ^ (9/16)` is the price, in degrees of freedom, of registering instead of cancelling.
* §4. Strassen's saved multiplication is one cell holding two triples: one cell, two ticks.

## Proposed test

A cascade that cancels part of its work has a degrees-of-freedom exponent strictly between
`27/16` and `9/4` with crossing ticks `N ^ (1/3)`; an intermittent cascade with the same `N`
has ticks `Re ^ 3 / N` (`partial_vs_intermittent_ticks`). Measuring `N` and the crossing ticks
at several `Re` tells the two apart. See `docs/NINE_FOURTHS.md`.
-/

namespace Unification.NineFourthsTime

open Unification.Dequantization Unification.MeshBridge Unification.CancellationMeet
open Unification.RegistrationCore
open scoped BigOperators

/-! ## §1 Three indices, no mesh -/

section ThreeIndices

/-- The index pairs of an `n × n` matrix. -/
abbrev Idx (n : ℕ) := Fin n × Fin n

/-- The index triples `(i, k, j)` of `n × n` matrix multiplication: rows, summed index,
columns. There are `n ^ 3` of them (`card_triple`). -/
abbrev Triple (n : ℕ) := Fin n × Fin n × Fin n

theorem card_triple (n : ℕ) : Fintype.card (Triple n) = n ^ 3 := by
  simp [Fintype.card_prod]; ring

/-- The matrix-multiplication tensor: entry `1` at `((i, k), (k, j), (i, j))`, `0` elsewhere. -/
def matTensor (S : Type*) [Semiring S] (n : ℕ) (a b c : Idx n) : S :=
  if a.2 = b.1 ∧ a.1 = c.1 ∧ b.2 = c.2 then 1 else 0

/-- A bilinear (rank) decomposition of the matrix-multiplication tensor over `S`, with terms
indexed by a finite type `ι`; its size is `Fintype.card ι`, and the rank is the least size. -/
structure Decomp (S : Type*) [Semiring S] (n : ℕ) (ι : Type*) [Fintype ι] where
  /-- Coefficient of `A (i, k)` in term `t`. -/
  u : ι → Idx n → S
  /-- Coefficient of `B (k, j)` in term `t`. -/
  v : ι → Idx n → S
  /-- Coefficient of output `C (i, j)` in term `t`. -/
  w : ι → Idx n → S
  /-- The terms sum to the tensor. -/
  spec : ∀ a b c, ∑ t, u t a * v t b * w t c = matTensor S n a b c

variable {S : Type*} [Semiring S] {n : ℕ} {ι : Type*} [Fintype ι]

/-- Term `t` covers the triple `x = (i, k, j)` when its product at `((i, k), (k, j), (i, j))`
is nonzero. -/
def Covers (D : Decomp S n ι) (t : ι) (x : Triple n) : Prop :=
  D.u t (x.1, x.2.1) * D.v t (x.2.1, x.2.2) * D.w t (x.1, x.2.2) ≠ 0

/-- Every triple is covered by some term, over any nontrivial semiring (cancelling or not). -/
theorem exists_cover [Nontrivial S] (D : Decomp S n ι) (x : Triple n) : ∃ t, Covers D t x := by
  by_contra h
  simp only [not_exists] at h
  have hsum := D.spec (x.1, x.2.1) (x.2.1, x.2.2) (x.1, x.2.2)
  rw [Finset.sum_eq_zero (fun t _ => by simpa [Covers] using h t)] at hsum
  simp [matTensor] at hsum

/-- In a zero-sum-free carrier a finite sum with one nonzero summand is nonzero. -/
theorem sum_ne_zero_of_zeroSumFree {M : Type*} [AddCommMonoid M] (hM : ZeroSumFree M)
    {κ : Type*} (s : Finset κ) (f : κ → M) {t : κ} (ht : t ∈ s) (hf : f t ≠ 0) :
    ∑ i ∈ s, f i ≠ 0 := by
  classical
  intro h0
  rw [← Finset.add_sum_erase s f ht] at h0
  exact hf (hM _ _ h0).1

/-- **No cancellation: one term holds one triple.** Over a `ZeroSumFree` semiring without zero
divisors, a term that covers two triples covers the same triple twice. -/
theorem cover_unique [NoZeroDivisors S] (hS : ZeroSumFree S) (D : Decomp S n ι) {t : ι}
    {x y : Triple n} (hx : Covers D t x) (hy : Covers D t y) : x = y := by
  obtain ⟨i, k, j⟩ := x
  obtain ⟨i', k', j'⟩ := y
  simp only [Covers] at hx hy
  have hu : D.u t (i, k) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hx)
  have hv : D.v t (k, j) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
  have hv' : D.v t (k', j') ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hy)
  have hw' : D.w t (i', j') ≠ 0 := right_ne_zero_of_mul hy
  -- The mixed entry `((i, k), (k', j'), (i', j'))` is nonzero, so `k = k'` and `i = i'`.
  have h1 := D.spec (i, k) (k', j') (i', j')
  have h1ne := sum_ne_zero_of_zeroSumFree hS Finset.univ
    (fun s => D.u s (i, k) * D.v s (k', j') * D.w s (i', j')) (Finset.mem_univ t)
    (mul_ne_zero (mul_ne_zero hu hv') hw')
  rw [h1] at h1ne
  -- The mixed entry `((i, k), (k, j), (i', j'))` is nonzero, so `j = j'`.
  have h2 := D.spec (i, k) (k, j) (i', j')
  have h2ne := sum_ne_zero_of_zeroSumFree hS Finset.univ
    (fun s => D.u s (i, k) * D.v s (k, j) * D.w s (i', j')) (Finset.mem_univ t)
    (mul_ne_zero (mul_ne_zero hu hv) hw')
  rw [h2] at h2ne
  simp only [matTensor, ne_eq, ite_eq_right_iff, not_forall] at h1ne h2ne
  obtain ⟨⟨hk, hi, -⟩, -⟩ := h1ne
  obtain ⟨⟨-, -, hj⟩, -⟩ := h2ne
  subst hk hi hj
  rfl

/-- A choice of covering term for each triple. -/
noncomputable def coverMap [Nontrivial S] (D : Decomp S n ι) (x : Triple n) : ι :=
  (exists_cover D x).choose

theorem coverMap_covers [Nontrivial S] (D : Decomp S n ι) (x : Triple n) :
    Covers D (coverMap D x) x :=
  (exists_cover D x).choose_spec

theorem coverMap_injective [Nontrivial S] [NoZeroDivisors S] (hS : ZeroSumFree S)
    (D : Decomp S n ι) : Function.Injective (coverMap D) :=
  fun _ _ h => cover_unique hS D (coverMap_covers D _) (h ▸ coverMap_covers D _)

/-- **`m = 3` from the three indices.** Every bilinear decomposition of `n × n` matrix
multiplication over a nontrivial `ZeroSumFree` semiring without zero divisors (`ℕ`, `ℝ≥0`, the
Boolean and tropical semirings, a Boltzmann semiring) has at least `n ^ 3` terms. The proof
counts index triples; no mesh, coordinate or distance appears. -/
theorem card_triples_le_rank [Nontrivial S] [NoZeroDivisors S] (hS : ZeroSumFree S)
    (D : Decomp S n ι) : n ^ 3 ≤ Fintype.card ι := by
  rw [← card_triple n]
  exact Fintype.card_le_of_injective _ (coverMap_injective hS D)

/-- The schoolbook decomposition: one term per triple, over any semiring. -/
def schoolbook (S : Type*) [Semiring S] (n : ℕ) : Decomp S n (Triple n) where
  u x a := if a = (x.1, x.2.1) then 1 else 0
  v x b := if b = (x.2.1, x.2.2) then 1 else 0
  w x c := if c = (x.1, x.2.2) then 1 else 0
  spec := by
    rintro ⟨i, k⟩ ⟨k', j⟩ ⟨i', j'⟩
    rw [Finset.sum_eq_single (i, k, j)]
    · simp only [matTensor, Prod.mk.injEq, and_true]
      by_cases hk : k = k' <;> by_cases hi : i = i' <;> by_cases hj : j = j' <;>
        simp [hk, hi, hj, eq_comm]
    · rintro ⟨i₀, k₀, j₀⟩ _ hne
      by_cases h1 : (i, k) = (i₀, k₀)
      · by_cases h2 : (k', j) = (k₀, j₀)
        · simp only [Prod.mk.injEq] at h1 h2
          obtain ⟨rfl, rfl⟩ := h1
          obtain ⟨-, rfl⟩ := h2
          exact absurd rfl hne
        · simp [h2]
      · simp [h1]
    · simp

/-- Strassen's `A` coefficients, term by term, as `2 × 2` arrays. -/
def strassenU : Fin 7 → Fin 2 → Fin 2 → ℤ :=
  ![![![1, 0], ![0, 1]], ![![0, 0], ![1, 1]], ![![1, 0], ![0, 0]], ![![0, 0], ![0, 1]],
    ![![1, 1], ![0, 0]], ![![-1, 0], ![1, 0]], ![![0, 1], ![0, -1]]]

/-- Strassen's `B` coefficients. -/
def strassenV : Fin 7 → Fin 2 → Fin 2 → ℤ :=
  ![![![1, 0], ![0, 1]], ![![1, 0], ![0, 0]], ![![0, 1], ![0, -1]], ![![-1, 0], ![1, 0]],
    ![![0, 0], ![0, 1]], ![![1, 1], ![0, 0]], ![![0, 0], ![1, 1]]]

/-- Strassen's output coefficients. -/
def strassenW : Fin 7 → Fin 2 → Fin 2 → ℤ :=
  ![![![1, 0], ![0, 1]], ![![0, 0], ![1, -1]], ![![0, 1], ![0, 1]], ![![1, 0], ![1, 0]],
    ![![-1, 1], ![0, 0]], ![![0, 0], ![0, 1]], ![![1, 0], ![0, 0]]]

/-- Strassen's seven terms are a decomposition over `ℤ`. -/
def strassen : Decomp ℤ 2 (Fin 7) where
  u t a := strassenU t a.1 a.2
  v t b := strassenV t b.1 b.2
  w t c := strassenW t c.1 c.2
  spec := by decide

/-- Over `ℤ`, which cancels, two-by-two matrix multiplication has a decomposition with `7`
terms (Strassen), fewer than the `2 ^ 3 = 8` that `card_triples_le_rank` forces on a carrier
that cannot cancel. So the hypothesis `ZeroSumFree` cannot be dropped. -/
theorem int_rank_seven : Fintype.card (Fin 7) < 2 ^ 3 ∧ ¬ ZeroSumFree ℤ :=
  ⟨by decide, Dequantization.not_zeroSumFree_of_nontrivial_ring⟩

end ThreeIndices

/-! ## §2 Ticks from not cancelling -/

section Ticks

noncomputable section

/-- Cells of the record: the whole's work with cancellation, `V = n ^ w`. -/
def cells (n w : ℝ) : ℝ := n ^ w

/-- Total work without cancellation, `W = n ^ m`. -/
def work (n m : ℝ) : ℝ := n ^ m

/-- Ticks: the work each cell must register because the record cannot cancel, `T = W / V`. -/
def ticks (n m w : ℝ) : ℝ := work n m / cells n w

theorem ticks_eq {n m w : ℝ} (hn : 0 < n) : ticks n m w = n ^ (m - w) := by
  unfold ticks work cells
  rw [Real.rpow_sub hn]

theorem cells_mul_ticks {n m w : ℝ} (hn : 0 < n) : cells n w * ticks n m w = work n m := by
  have hV : cells n w ≠ 0 := (Real.rpow_pos_of_pos hn w).ne'
  unfold ticks
  field_simp

/-- At `m = 3` (three indices) and `w = 9/4` (the whole's exponent), `T = n ^ (3/4)`. -/
theorem ticks_nine_fourths {n : ℝ} (hn : 0 < n) : ticks n 3 (9 / 4) = n ^ ((3 : ℝ) / 4) := by
  rw [ticks_eq hn]
  norm_num

/-- **Light cone iff `d = w / (m - w)`.** For `n > 1` and `d, w > 0`, the ticks are one
unit-speed crossing of the cells in `d` dimensions, `T = V ^ (1 / d)`, exactly when
cancellation lowers the exponent and `d = matchingDim m w`. This is
`CancellationMeet.coincidence_iff_dim` read as a statement about ticks. -/
theorem lightCone_iff_dim {n m w d : ℝ} (hn : 1 < n) (hd : 0 < d) (hw : 0 < w) :
    ticks n m w = cells n w ^ (1 / d) ↔ w < m ∧ d = matchingDim m w := by
  have hn0 : 0 < n := by linarith
  rw [ticks_eq hn0, cells, ← Real.rpow_mul hn0.le]
  have hinj : n ^ (m - w) = n ^ (w * (1 / d)) ↔ m - w = w * (1 / d) :=
    ⟨fun h => le_antisymm ((Real.rpow_le_rpow_left_iff hn).1 h.le)
      ((Real.rpow_le_rpow_left_iff hn).1 h.ge), fun h => by rw [h]⟩
  have hmul : m - w = w * (1 / d) ↔ (m - w) * d = w := by
    rw [mul_one_div, eq_div_iff hd.ne']
  rw [hinj, hmul, ← coincidence_iff_mul hd, coincidence_iff_dim hd hw]

/-- The same statement as saturation of `MeshBridge`'s packing law: cells `n ^ w` and ticks
`n ^ (m - w)` saturate the `d`-dimensional law for work `n ^ m` iff `d = w / (m - w)`. -/
theorem saturates_iff_dim {n m w d : ℝ} (hn : 1 < n) (hd : 0 < d) (hw : 0 < w) :
    SaturatesPacking d (work n m) (cells n w) (ticks n m w) ↔ w < m ∧ d = matchingDim m w := by
  have hn0 : 0 < n := by linarith
  unfold SaturatesPacking
  rw [cells_mul_ticks hn0, ← lightCone_iff_dim hn hd hw]
  exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

/-- **The record has three dimensions.** With three-index work and the whole's `9/4`, the
light-cone condition holds in exactly one dimension, `d = 3`. Three is an output. -/
theorem lightCone_nine_fourths_iff {n d : ℝ} (hn : 1 < n) (hd : 0 < d) :
    ticks n 3 (9 / 4) = cells n (9 / 4) ^ (1 / d) ↔ d = 3 := by
  rw [lightCone_iff_dim hn hd (by norm_num), matchingDim]
  norm_num

end

/-! ### The cascade: ticks first, cells and dimension after -/

/-- The cascade ledger's crossing ticks, `(L / u_η) / τ_η = Re ^ (3/4)`, are derived in
`K41FromLedger` and `MeshBridge` from shell balance and quadratic coupling, with no spatial
dimension. They equal the ticks of not cancelling, `n ^ (m - w)` at `n = Re`, `m = 3`,
`w = 9/4`. -/
theorem cascade_ticks_eq_noncancel (CL : K41FromLedger.CascadeCutoffLedger) :
    kolmogorovCrossingTicks CL = ticks CL.reynolds 3 (9 / 4) := by
  rw [ticks_nine_fourths CL.reynolds_pos]
  exact (turbulence_is_optimal_3space_cubic_layout CL).2.2.2.1

/-- **Cells and dimension from the ticks.** Define the cascade's cells as work per tick,
`Re ^ 3 / T`, with no mesh. They are `Re ^ (9/4)`; they agree with the ledger's `(L / η) ^ 3`;
and for `Re > 1` the ticks are one light-cone crossing of them in `d` dimensions iff `d = 3`. -/
theorem cascade_cells_and_dim (CL : K41FromLedger.CascadeCutoffLedger)
    (hRe : 1 < CL.reynolds) {d : ℝ} (hd : 0 < d) :
    work CL.reynolds 3 / kolmogorovCrossingTicks CL = cells CL.reynolds (9 / 4) ∧
      cells CL.reynolds (9 / 4) = kolmogorovCells CL ∧
      (kolmogorovCrossingTicks CL =
          (work CL.reynolds 3 / kolmogorovCrossingTicks CL) ^ (1 / d) ↔ d = 3) := by
  have hRe0 := CL.reynolds_pos
  have hT : kolmogorovCrossingTicks CL = ticks CL.reynolds 3 (9 / 4) := cascade_ticks_eq_noncancel CL
  have hV : work CL.reynolds 3 / kolmogorovCrossingTicks CL = cells CL.reynolds (9 / 4) := by
    rw [hT, ← cells_mul_ticks (m := 3) (w := 9 / 4) hRe0]
    have : ticks CL.reynolds 3 (9 / 4) ≠ 0 := by
      rw [ticks_eq hRe0]; exact (Real.rpow_pos_of_pos hRe0 _).ne'
    field_simp
  refine ⟨hV, (kolmogorov_cells_eq CL).1.symm, ?_⟩
  rw [hV, hT]
  exact lightCone_nine_fourths_iff hRe hd

/-! ### Each cell keeps its own count -/

variable {S : Type*} [Semiring S] {n : ℕ} {ι : Type*} [Fintype ι]

open Classical in
/-- The triples term `t` covers. -/
noncomputable def covSet (D : Decomp S n ι) (t : ι) : Finset (Triple n) :=
  Finset.univ.filter (Covers D t)

open Classical in
/-- The count kept by cell `t`: the covered triples registered before label `k`, for a given
order of registration `order`. Each cell has its own count; the module defines no count
common to all cells. -/
noncomputable def cellCount (D : Decomp S n ι) (order : Triple n → ℕ) (t : ι) : TickCount ℕ where
  count k := ((covSet D t).filter (fun x => order x < k)).card
  mono a b hab := by
    simp only
    exact_mod_cast Finset.card_le_card (fun x hx => by
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, lt_of_lt_of_le hx.2 hab⟩)

theorem cellCount_le (D : Decomp S n ι) (order : Triple n → ℕ) (t : ι) (k : ℕ) :
    (cellCount D order t).count k ≤ (covSet D t).card := by
  simp only [cellCount]
  exact_mod_cast Finset.card_filter_le _ _

/-- Every cell's count ends. -/
theorem cellCount_ends (D : Decomp S n ι) (order : Triple n → ℕ) (t : ι) :
    (cellCount D order t).Ends :=
  ⟨(covSet D t).card, by rintro _ ⟨k, rfl⟩; exact cellCount_le D order t k⟩

/-- Once every triple has been registered, a cell's count is the number of triples it covers:
its ticks. -/
theorem cellCount_final (D : Decomp S n ι) (order : Triple n → ℕ) (t : ι) {k : ℕ}
    (hk : ∀ x, order x < k) : (cellCount D order t).count k = (covSet D t).card := by
  simp only [cellCount]
  congr 2
  exact Finset.filter_true_of_mem (fun x _ => hk x)

/-- Every triple is registered by some cell: the cells' ticks add up to at least `n ^ 3`. -/
theorem card_triples_le_sum_covSet [Nontrivial S] (D : Decomp S n ι) :
    n ^ 3 ≤ ∑ t, (covSet D t).card := by
  classical
  rw [← card_triple n, ← Finset.card_univ]
  calc (Finset.univ : Finset (Triple n)).card
      ≤ (Finset.univ.biUnion (covSet D)).card := by
        apply Finset.card_le_card
        intro x _
        obtain ⟨t, ht⟩ := exists_cover D x
        exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, by simp [covSet, ht]⟩
    _ ≤ ∑ t, (covSet D t).card := Finset.card_biUnion_le

theorem sum_cellCount_final_ge [Nontrivial S] (D : Decomp S n ι) (order : Triple n → ℕ) {k : ℕ}
    (hk : ∀ x, order x < k) : ((n ^ 3 : ℕ) : ℝ) ≤ ∑ t, (cellCount D order t).count k := by
  simp_rw [cellCount_final D order _ hk]
  exact_mod_cast card_triples_le_sum_covSet D

/-- Some cell registers at least `n ^ 3 / r` triples, `r` the number of cells. -/
theorem exists_cell_ticks_ge [Nontrivial S] [Nonempty ι] (D : Decomp S n ι) :
    ∃ t, n ^ 3 ≤ Fintype.card ι * (covSet D t).card := by
  by_contra h
  simp only [not_exists, not_le] at h
  have hlt : ∑ t, Fintype.card ι * (covSet D t).card < ∑ _t : ι, n ^ 3 :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun t _ => h t)
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
  have := Nat.lt_of_mul_lt_mul_left hlt
  exact absurd (card_triples_le_sum_covSet D) (not_le.mpr this)

/-- Without cancellation every cell registers at most one triple: no cell has more than one
tick. -/
theorem covSet_card_le_one [NoZeroDivisors S] (hS : ZeroSumFree S) (D : Decomp S n ι) (t : ι) :
    (covSet D t).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro x hx y hy
  simp only [covSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  exact cover_unique hS D hx hy

end Ticks

/-! ## §3 Registration cost in degrees of freedom -/

section RegistrationCost

/-- The record packs three-index work into `n ^ (9/4)` cells where packing the cancelling
algorithm would need `n ^ (27/16)`: the ratio is `n ^ (9/16)`. -/
theorem registration_cost_ratio {n : ℝ} (hn : 0 < n) :
    n ^ ((9 : ℝ) / 4) / n ^ ((27 : ℝ) / 16) = n ^ ((9 : ℝ) / 16) := by
  rw [← Real.rpow_sub hn]
  norm_num

/-- The exponents: `recordVolumeExp 3 3 = 9/4`, `recordVolumeExp (9/4) 3 = 27/16`, gap `9/16`;
in general the gap at `d = 3` is `3 (m - w) / 4`. -/
theorem registration_cost_exponents (m w : ℝ) :
    recordVolumeExp 3 3 = 9 / 4 ∧ recordVolumeExp (9 / 4) 3 = 27 / 16 ∧
      recordVolumeExp 3 3 - recordVolumeExp (9 / 4) 3 = 9 / 16 ∧
      recordVolumeExp m 3 - recordVolumeExp w 3 = 3 * (m - w) / 4 := by
  unfold recordVolumeExp
  refine ⟨by norm_num, by norm_num, by norm_num, by ring⟩

/-- The cascade form. For a K41 cascade ledger, whose cell count is `(L / η) ^ 3` with the
three dimensions that §2 derives, the cells are `Re ^ (9/4)`, and their ratio to `Re ^ (27/16)`
is `Re ^ (9/16)`. -/
theorem cascade_registration_cost (CL : K41FromLedger.CascadeCutoffLedger) :
    kolmogorovCells CL = CL.reynolds ^ ((9 : ℝ) / 4) ∧
      kolmogorovCells CL / CL.reynolds ^ ((27 : ℝ) / 16) = CL.reynolds ^ ((9 : ℝ) / 16) := by
  have h := (kolmogorov_cells_eq CL).1
  exact ⟨h, by rw [h]; exact registration_cost_ratio CL.reynolds_pos⟩

/-- **The partly cancelling family.** A computation that cancels part of its work has work
exponent `ω'` between `9/4` and `3`; packed in the record's three dimensions it needs
`n ^ (3 ω' / 4)` cells and `n ^ (ω' / 4)` ticks, with `T = V ^ (1/3)`. The cells exponent rises
strictly with `ω'` and lies strictly between `27/16` and `9/4`. -/
theorem partial_family {ω' : ℝ} (hlo : 9 / 4 < ω') (hhi : ω' < 3) :
    recordVolumeExp ω' 3 = 3 * ω' / 4 ∧ recordTimeExp ω' 3 = ω' / 4 ∧
      recordTimeExp ω' 3 = recordVolumeExp ω' 3 / 3 ∧
      (27 : ℝ) / 16 < recordVolumeExp ω' 3 ∧ recordVolumeExp ω' 3 < 9 / 4 := by
  unfold recordVolumeExp recordTimeExp
  refine ⟨by ring, by ring, by ring, by linarith, by linarith⟩

theorem partial_family_strictMono : StrictMono (fun ω' : ℝ => recordVolumeExp ω' 3) := by
  intro a b h
  unfold recordVolumeExp
  linarith

/-- **Partly cancelling against intermittent.** `MeshBridge` §4's intermittent cascade keeps
work `Re ^ 3` on an active set of dimension `D`: cells exponent `3 D / (D + 1)`, ticks exponent
`3 / (D + 1)`. Take a partly cancelling computation and an intermittent one with the same cells
exponent. Their ticks exponents agree iff `ω' = 3`, that is, only when nothing cancels and
`D = 3`. -/
theorem partial_vs_intermittent_ticks {ω' D : ℝ} (hD : 0 < D)
    (hcells : recordVolumeExp ω' 3 = recordVolumeExp 3 D) :
    (recordTimeExp ω' 3 = recordTimeExp 3 D ↔ ω' = 3) ∧
      recordVolumeExp 3 D + recordTimeExp 3 D = 3 ∧
      recordVolumeExp ω' 3 + recordTimeExp ω' 3 = ω' := by
  have hD1 : D + 1 ≠ 0 := by linarith
  refine ⟨?_, recordVolumeExp_add_recordTimeExp hD, recordVolumeExp_add_recordTimeExp (by norm_num)⟩
  unfold recordVolumeExp recordTimeExp at *
  have hω : ω' = 4 * D / (D + 1) := by
    field_simp at hcells ⊢
    linarith
  subst hω
  constructor
  · intro h
    field_simp at h
    have hD3 : D = 3 := by nlinarith
    subst hD3
    norm_num
  · intro h
    have hD3 : D = 3 := by
      field_simp at h
      linarith
    subst hD3
    norm_num

end RegistrationCost

/-! ## §4 The map from the whole's multiplications to record cells -/

section Map

variable {S : Type*} [Semiring S] {n : ℕ} {ι : Type*} [Fintype ι]

/-- In the schoolbook decomposition, term `t` covers exactly the triple `t`. -/
theorem schoolbook_covers_iff [Nontrivial S] (t x : Triple n) :
    Covers (schoolbook S n) t x ↔ t = x := by
  obtain ⟨i₀, k₀, j₀⟩ := t
  obtain ⟨i, k, j⟩ := x
  simp only [Covers, schoolbook, Prod.mk.injEq]
  constructor
  · intro h
    by_contra hne
    apply h
    by_cases h1 : i = i₀ ∧ k = k₀
    · by_cases h2 : k = k₀ ∧ j = j₀
      · exact absurd ⟨h1.1.symm, h1.2.symm, h2.2.symm⟩ hne
      · simp [h2]
    · simp [h1]
  · rintro ⟨rfl, rfl, rfl⟩
    simp

/-- The schoolbook cover map is a bijection from triples to terms, over every nontrivial
semiring: each term holds exactly one triple. -/
theorem schoolbook_cover_bijective [Nontrivial S] :
    Function.Bijective (coverMap (schoolbook S n)) := by
  have hc : ∀ x, coverMap (schoolbook S n) x = x := fun x =>
    (schoolbook_covers_iff _ x).1 (coverMap_covers _ x)
  have : coverMap (schoolbook S n) = id := funext hc
  rw [this]
  exact Function.bijective_id

/-- **The toy: `T` layers of `V` cells.** For `n = s ^ 4` the `n ^ 3 = s ^ 12` schoolbook terms
can be laid out as `T = s ^ 3 = n ^ (3/4)` layers of `V = s ^ 9 = n ^ (9/4)` cells, and each slot
(layer, cell) holds exactly one triple. -/
theorem schoolbook_layers [Nontrivial S] (s : ℕ) :
    ∃ e : Triple (s ^ 4) ≃ Fin (s ^ 3) × Fin (s ^ 9),
      ∀ slot, ∃! x, Covers (schoolbook S (s ^ 4)) (e.symm slot) x := by
  have hcard : Fintype.card (Triple (s ^ 4)) = Fintype.card (Fin (s ^ 3) × Fin (s ^ 9)) := by
    rw [card_triple]; simp [Fintype.card_prod]; ring
  refine ⟨Fintype.equivOfCardEq hcard, fun slot => ⟨_, (schoolbook_covers_iff _ _).2 rfl, ?_⟩⟩
  intro y hy
  exact ((schoolbook_covers_iff _ _).1 hy).symm

/-- **Named hypothesis (the gap).** A decomposition covers uniformly with `T` ticks per cell:
each triple is covered by exactly one term, and each term covers exactly `T` triples. It is the
statement that the whole's multiplications are the record's cells and that each cell's
registrations are its ticks. Strassen's `2 × 2` decomposition satisfies the first field
(`strassen_cover_once`) and not the second for any `T` (`strassen_not_uniform`: `8` triples,
`7` terms, fibres `2, 1, 1, 1, 1, 1, 1`). -/
structure UniformCover (D : Decomp S n ι) (T : ℕ) : Prop where
  /-- Each triple is registered in exactly one cell. -/
  once : ∀ x, ∃! t, Covers D t x
  /-- Each cell registers exactly `T` triples. -/
  fibre : ∀ t, (covSet D t).card = T

/-- Under `UniformCover`, ticks times cells is `n ^ 3`. -/
theorem UniformCover.ticks_mul_rank {D : Decomp S n ι} {T : ℕ} (h : UniformCover D T) :
    T * Fintype.card ι = n ^ 3 := by
  classical
  choose f hf huniq using h.once
  have hfib : ∀ t, Finset.univ.filter (fun x => f x = t) = covSet D t := by
    intro t
    ext x
    simp only [covSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx => hx ▸ hf x, fun hx => (huniq x t hx).symm⟩
  have key : (Finset.univ : Finset (Triple n)).card = ∑ t, (covSet D t).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    simp_rw [hfib]
  rw [← card_triple n, ← Finset.card_univ (α := Triple n), key]
  simp_rw [h.fibre]
  simp [mul_comm]

/-- Strassen's decomposition covers no uniform number of triples per term: `7 T = 8` has no
solution. -/
theorem strassen_not_uniform (T : ℕ) : ¬ UniformCover strassen T := by
  intro h
  have := h.ticks_mul_rank
  simp only [Fintype.card_fin] at this
  omega

/-- **Strassen as the map in its smallest case.** Strassen's seven terms cover each of the
eight triples exactly once, so the first half of `UniformCover` holds. -/
theorem strassen_cover_once :
    ∀ x : Triple 2, ∃ t, Covers strassen t x ∧ ∀ t', Covers strassen t' x → t' = t := by
  unfold Covers
  decide

/-- The term `(A₁₁ + A₂₂)(B₁₁ + B₂₂)` covers two triples, `(0, 0, 0)` and `(1, 1, 1)`
(one-based: `(1, 1, 1)` and `(2, 2, 2)`), and every
other term covers exactly one. The multiplication the whole saves is a cell holding two
triples. -/
theorem strassen_first_term_two :
    Covers strassen 0 (0, 0, 0) ∧ Covers strassen 0 (1, 1, 1) ∧
      ∀ t : Fin 7, t ≠ 0 → ∀ x y : Triple 2, Covers strassen t x → Covers strassen t y → x = y := by
  unfold Covers
  decide

/-- Under `UniformCover`, `n = s ^ 4` and `s ^ 9` cells, the ticks are `s ^ 3 = n ^ (3/4)`. -/
theorem UniformCover.ticks_nine_fourths {s : ℕ} (hs : 0 < s) {D : Decomp S (s ^ 4) ι} {T : ℕ}
    (h : UniformCover D T) (hr : Fintype.card ι = s ^ 9) : T = s ^ 3 := by
  have h1 := h.ticks_mul_rank
  rw [hr] at h1
  have h2 : T * s ^ 9 = s ^ 3 * s ^ 9 := by rw [h1]; ring
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hs 9) h2

/-- More than one tick per cell needs cancellation: over a `ZeroSumFree` carrier without zero
divisors, `UniformCover` forces `T ≤ 1`. -/
theorem UniformCover.le_one_of_zeroSumFree [NoZeroDivisors S] (hS : ZeroSumFree S)
    {D : Decomp S n ι} {T : ℕ} (h : UniformCover D T) [Nonempty ι] : T ≤ 1 := by
  obtain ⟨t⟩ := ‹Nonempty ι›
  rw [← h.fibre t]
  exact covSet_card_le_one hS D t

end Map

/-! ## §5 The subset ceiling -/

section SubsetCeiling

open Unification.SharedEvent Unification.OmegaBridge

/-- `subsetCeiling (k + 1) = k ^ 2 / (k + 1)`, the record volume exponent of `k`-index work in
`k` dimensions. -/
theorem subsetCeiling_succ_eq (k : ℕ) :
    subsetCeiling (k + 1) = recordVolumeExp k k ∧ recordVolumeExp k k = (k : ℝ) ^ 2 / (k + 1) := by
  unfold subsetCeiling recordVolumeExp
  push_cast
  constructor <;> ring

/-- For `k ≥ 2` it is the clique ratio `kCliqueRatio k` of `OmegaBridge`. -/
theorem subsetCeiling_succ_eq_kClique {k : ℕ} (hk : 2 ≤ k) :
    subsetCeiling (k + 1) = kCliqueRatio k := by
  rw [(subsetCeiling_succ_eq k).1, (subsetCeiling_succ_eq k).2,
    kCliqueRatio_eq (by exact_mod_cast hk)]

theorem subsetCeiling_two_four : subsetCeiling 2 = 1 / 2 ∧ subsetCeiling 4 = 9 / 4 := by
  unfold subsetCeiling
  norm_num

/-- It meets the matrix-multiplication record exponent `3 k / (k + 1)` only at `k = 3`. -/
theorem subsetCeiling_succ_eq_cubic_iff {k : ℕ} (hk : 0 < k) :
    subsetCeiling (k + 1) = recordVolumeExp 3 k ↔ k = 3 := by
  rw [(subsetCeiling_succ_eq k).1]
  unfold recordVolumeExp
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (k : ℝ) + 1 ≠ 0 := by linarith
  rw [div_left_inj₀ hk1]
  constructor
  · intro h
    have : (k : ℝ) = 3 := by
      have h' : (k : ℝ) * (k - 3) = 0 := by linarith
      rcases mul_eq_zero.mp h' with h0 | h0
      · linarith
      · linarith
    exact_mod_cast this
  · rintro rfl
    norm_num

/-- It meets the tripod exponent `2 k ^ 2 / (k ^ 2 - 1)` only at `k = 3`. -/
theorem subsetCeiling_succ_eq_tripod_iff {k : ℕ} (hk : 2 ≤ k) :
    subsetCeiling (k + 1) = kCycleRatio k ↔ k = 3 := by
  rw [subsetCeiling_succ_eq_kClique hk, eq_comm,
    kCycleRatio_eq_kCliqueRatio_iff (by exact_mod_cast hk)]
  exact_mod_cast Iff.rfl

end SubsetCeiling

end Unification.NineFourthsTime

#print axioms Unification.NineFourthsTime.card_triple
#print axioms Unification.NineFourthsTime.exists_cover
#print axioms Unification.NineFourthsTime.sum_ne_zero_of_zeroSumFree
#print axioms Unification.NineFourthsTime.cover_unique
#print axioms Unification.NineFourthsTime.coverMap_covers
#print axioms Unification.NineFourthsTime.coverMap_injective
#print axioms Unification.NineFourthsTime.card_triples_le_rank
#print axioms Unification.NineFourthsTime.int_rank_seven
#print axioms Unification.NineFourthsTime.ticks_eq
#print axioms Unification.NineFourthsTime.cells_mul_ticks
#print axioms Unification.NineFourthsTime.ticks_nine_fourths
#print axioms Unification.NineFourthsTime.lightCone_iff_dim
#print axioms Unification.NineFourthsTime.saturates_iff_dim
#print axioms Unification.NineFourthsTime.lightCone_nine_fourths_iff
#print axioms Unification.NineFourthsTime.cascade_ticks_eq_noncancel
#print axioms Unification.NineFourthsTime.cascade_cells_and_dim
#print axioms Unification.NineFourthsTime.cellCount_le
#print axioms Unification.NineFourthsTime.cellCount_ends
#print axioms Unification.NineFourthsTime.cellCount_final
#print axioms Unification.NineFourthsTime.card_triples_le_sum_covSet
#print axioms Unification.NineFourthsTime.sum_cellCount_final_ge
#print axioms Unification.NineFourthsTime.exists_cell_ticks_ge
#print axioms Unification.NineFourthsTime.covSet_card_le_one
#print axioms Unification.NineFourthsTime.registration_cost_ratio
#print axioms Unification.NineFourthsTime.registration_cost_exponents
#print axioms Unification.NineFourthsTime.cascade_registration_cost
#print axioms Unification.NineFourthsTime.partial_family
#print axioms Unification.NineFourthsTime.partial_family_strictMono
#print axioms Unification.NineFourthsTime.partial_vs_intermittent_ticks
#print axioms Unification.NineFourthsTime.schoolbook_covers_iff
#print axioms Unification.NineFourthsTime.schoolbook_cover_bijective
#print axioms Unification.NineFourthsTime.schoolbook_layers
#print axioms Unification.NineFourthsTime.UniformCover.ticks_mul_rank
#print axioms Unification.NineFourthsTime.strassen_not_uniform
#print axioms Unification.NineFourthsTime.strassen_cover_once
#print axioms Unification.NineFourthsTime.strassen_first_term_two
#print axioms Unification.NineFourthsTime.UniformCover.ticks_nine_fourths
#print axioms Unification.NineFourthsTime.UniformCover.le_one_of_zeroSumFree
#print axioms Unification.NineFourthsTime.subsetCeiling_succ_eq
#print axioms Unification.NineFourthsTime.subsetCeiling_succ_eq_kClique
#print axioms Unification.NineFourthsTime.subsetCeiling_two_four
#print axioms Unification.NineFourthsTime.subsetCeiling_succ_eq_cubic_iff
#print axioms Unification.NineFourthsTime.subsetCeiling_succ_eq_tripod_iff
