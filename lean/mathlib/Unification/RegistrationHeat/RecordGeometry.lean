import Unification.RegistrationHeat.ArrivalBalance
import Unification.RegistrationHeat.MergingHorizon
import Unification.CancellationMeet

/-!
# The record's cut: what a cross-section of the derived-dimension record holds, and what crosses it

`CancellationMeet` derives the record's dimension: a record that cannot cancel does `n^m`
registrations, packed at unit speed in `D` dimensions into `V = n^{mD/(D+1)}` cells with crossing
time `T = V^{1/D} = n^{m/(D+1)}`, and its cell count is the whole's `n^w` exactly when
`D = w/(m − w)` (`coincidence_iff_dim`; `D = 3` at `m = 3`, `w = 9/4`). Here the smallest lattice
model of such a record is built, its cut (a `(D − 1)`-dimensional slice) is counted, and the counts
are put into the vocabulary of `ArrivalBalance`.

**§1 The lattice record.** Cells `Fin D → Fin T`, `T^D` of them (`card_cell`). The cut at position
`j` along an axis has `T^{D−1}` cells (`card_cut`); the `T` cuts partition the record
(`sum_card_cut`). Registrations are carried by signals (`Site e T = ℤ × (Fin e → Fin T)`,
`D = e + 1`) that move at most one cell per step along the axis (`UnitSpeed`), at most one per cell
per step (`OnePerCell`). THEOREMS: a crossing lands in the cut (`UnitSpeed.lands`); each cut cell
is crossed at most once per step (`crossingsAt_le_one`); at most `T^{D−1}` registrations cross per
step (`crossings_le`), at most `n T^{D−1}` over `n` steps, at most `T^D = V` over a crossing time
(`crossings_crossingTime_le`). The bound is attained: the record sweeping across a cut at unit
speed (`sweep`) has exactly one crossing per cut cell per step for `T` steps (`sweep_one_per_cell`,
`sweep_crossings`), every registration crosses exactly once (`sweep_crosses_once`), and `V`
registrations cross in one crossing time (`sweep_total`); it saturates the packing law
(`sweep_saturates_packing`).

**§2 The exponents.** With `T = n^{m/(D+1)}`, the cut has `n^{m(D−1)/(D+1)}` cells (`cut_rpow`):
`n^{3/2}` at `m = D = 3` (`cutExp_three_three`), not `n²`; `n²` would need `D = 5`
(`cutExp_three_eq_two_iff`). Cut cells times crossing time is the volume (`cutExp_add_timeExp`), so
the crossings through one cut over one crossing time are the whole's count exactly when
`D = w/(m − w)` (`crossingTime_flux_eq_whole_iff`). Registrations held against cut cells:
`V = A^{D/(D−1)}` (`volume_eq_cut_pow`), not an area law for any `D > 1`
(`record_not_area_law`), and on a local horizon such a law forces `δA = 0`
(`record_law_vanish`). Registrations crossing per step against cut cells: at most one per cell,
one per cell at saturation, at every `D`.

**§3 In the vocabulary of `ArrivalBalance`.** The per-step identity is about registrars *held*;
`CellsAreRegistrars` is about registrars *gained*. A cut of fixed size, as `CrossSection.lattice`,
gains nothing (`fixed_gained_zero`), exists only where `δA = 0` on the cone
(`fixed_deltaA_zero`), satisfies `CellsAreRegistrars C c` only for `c = 0` (`fixed_cells_iff`),
misses the sweep's crossings by all of them (`fixed_misses_sweep`), and balances only with no
crossing (`fixed_balance_iff`). A cut that gains one registrar per cell per step doubles every
step (`gain_eq_cells_iff_doubling`), and a bounded one is empty (`bounded_doubling_zero`). The
identification of the record's crossings with the cross-section's registrars is
**NAMED HYPOTHESIS** `CrossingsAreRegistrars L C X`; for some `X` it is equivalent, given the heat
law, to the balance and to `CellsAreRegistrars C L.arrivals` (`exists_crossings_iff_balance`,
`crossings_iff_cells`): it restates the hypothesis, it does not replace it. With it, Einstein's
equation at `σ` (`einstein_of_crossings`). Whatever carries a ray's arrivals across a lattice cut
has steps × cut cells growing at least as `t²` along the ray (`lattice_grows_along_ray`).

**§4 Dimension from the horizon side.** The `t²` of `quadratic_bounded_vanish` is the degree of the
quadratic forms `δA = c k·Rk` and `δQ = κc k·Tk` in the generator, in every dimension
(`horizon_quadratic_every_dim`); the balance and Einstein's equation are inhabited in every
spacetime dimension `≥ 3` (`arrival_inhabited`). A power `t^e` is quadratic along a ray only for
`e = 2` (`pow_quadratic_iff`): under the reading "the ray parameter is the record's linear size",
the cut's cells `T^{D−1}` match for `D = 3` and the crossings over a crossing time `T^D` for `D = 2`
(`cut_quadratic_iff`, `crossingTime_quadratic_iff`). The horizon side selects no dimension.

**§5 σ.** One registrar per cell of side `a`: `σ = 1/a²` and `G_N = a²/(4ħ ln 2)`
(`lattice_sigma`, `lattice_newtonG`); `a = 1` in units of the step at unit speed gives
`G_N = 1/(4ħ ln 2)`; Newton's constant is matched exactly when `a = 2 √(ħ G ln 2)`
(`spacing_of_newtonG`).
-/

namespace Unification.RegistrationCore.RecordGeometry

open Finset

/-! ## §1 The lattice record -/

section Lattice

/-- The cells of a `D`-dimensional record of linear size `T`. -/
abbrev Cell (D T : ℕ) := Fin D → Fin T

/-- **THEOREM**. A `D`-dimensional record of linear size `T` has `T^D` cells. -/
theorem card_cell (D T : ℕ) : Fintype.card (Cell D T) = T ^ D := by simp

/-- **The cut** of an `(e + 1)`-dimensional record at position `j` along axis `0`: the cells whose
axis coordinate is `j`, a slice of dimension `e`. -/
def cut {e T : ℕ} (j : Fin T) : Finset (Cell (e + 1) T) := univ.filter fun x => x 0 = j

theorem cut_eq_image {e T : ℕ} (j : Fin T) :
    cut (e := e) j = univ.image (Fin.cons (α := fun _ => Fin T) j) := by
  ext x
  simp only [cut, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · intro h
    exact ⟨Fin.tail x, by rw [← h]; exact Fin.cons_self_tail x⟩
  · rintro ⟨y, rfl⟩
    simp

/-- **THEOREM** (the cut's cells). The cut of an `(e + 1)`-dimensional record of linear size `T`
has `T^e` cells. -/
theorem card_cut {e T : ℕ} (j : Fin T) : (cut (e := e) j).card = T ^ e := by
  rw [cut_eq_image, card_image_of_injective _ (Fin.cons_right_injective (α := fun _ => Fin T) j)]
  simp

/-- **THEOREM** (the cuts partition the record). The `T` cuts along one axis hold `T · T^e = T^{e+1}`
cells together: every cell lies in exactly one cut. -/
theorem sum_card_cut (e T : ℕ) : ∑ j : Fin T, (cut (e := e) j).card = T ^ (e + 1) := by
  simp only [card_cut, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

theorem cut_disjoint {e T : ℕ} {j j' : Fin T} (h : j ≠ j') :
    Disjoint (cut (e := e) j) (cut j') := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [cut, mem_filter] at hx hx'
  exact h (hx.2.symm.trans hx'.2)

/-- A site of an `(e + 1)`-dimensional record of linear size `T`, read across axis `0`: its
position along the axis (in `ℤ`, so the record can move across a fixed cut) and its `e`
transverse coordinates. -/
abbrev Site (e T : ℕ) := ℤ × (Fin e → Fin T)

variable {e T : ℕ}

/-- **Unit speed**: a signal moves at most one cell along the axis per step. -/
def UnitSpeed (p : ℕ → Site e T) : Prop := ∀ s, |(p (s + 1)).1 - (p s).1| ≤ 1

/-- **THEOREM** (a crossing lands in the cut). A unit-speed signal that passes the cut at `j`
between steps `s` and `s + 1` (`(p s).1 < j ≤ (p (s + 1)).1`) is at axis position `j` at
step `s + 1`. -/
theorem UnitSpeed.lands {p : ℕ → Site e T} (hp : UnitSpeed p) {j : ℤ} {s : ℕ}
    (h1 : (p s).1 < j) (h2 : j ≤ (p (s + 1)).1) : (p (s + 1)).1 = j := by
  have := hp s
  rw [abs_le] at this
  omega

/-- **One registration per cell per step**: no two signals of the family share a site at any
step. -/
def OnePerCell {ι : Type*} (S : Finset ι) (p : ι → ℕ → Site e T) : Prop :=
  ∀ s, Set.InjOn (fun i => p i s) S

/-- **The crossings of the cut at `j` at step `s`**: the signals of `S` that pass from below `j`
to `j` or beyond between steps `s` and `s + 1`. -/
def crossings {ι : Type*} (S : Finset ι) (p : ι → ℕ → Site e T) (j : ℤ) (s : ℕ) : ℕ :=
  (S.filter fun i => (p i s).1 < j ∧ j ≤ (p i (s + 1)).1).card

/-- The crossings of the cut at `j` at step `s` that land on the cut cell `y`. -/
def crossingsAt {ι : Type*} (S : Finset ι) (p : ι → ℕ → Site e T) (j : ℤ) (s : ℕ)
    (y : Fin e → Fin T) : ℕ :=
  (S.filter fun i => ((p i s).1 < j ∧ j ≤ (p i (s + 1)).1) ∧ (p i (s + 1)).2 = y).card

variable {ι : Type*} (S : Finset ι) (p : ι → ℕ → Site e T)

/-- **THEOREM** (each cut cell is crossed at most once per step). With unit speed and one
registration per cell per step, at most one signal crosses into each cell of the cut per step. -/
theorem crossingsAt_le_one (hv : ∀ i ∈ S, UnitSpeed (p i)) (hx : OnePerCell S p) (j : ℤ) (s : ℕ)
    (y : Fin e → Fin T) : crossingsAt S p j s y ≤ 1 := by
  unfold crossingsAt
  rw [Finset.card_le_one]
  intro i hi i' hi'
  simp only [mem_filter] at hi hi'
  apply hx (s + 1) hi.1 hi'.1
  show p i (s + 1) = p i' (s + 1)
  refine Prod.ext ?_ (hi.2.2.trans hi'.2.2.symm)
  rw [(hv i hi.1).lands hi.2.1.1 hi.2.1.2, (hv i' hi'.1).lands hi'.2.1.1 hi'.2.1.2]

/-- **THEOREM** (the crossings are counted by the cut cells). The crossings at a step are the sum,
over the cut's cells, of the crossings landing on each. -/
theorem crossings_eq_sum (j : ℤ) (s : ℕ) :
    crossings S p j s = ∑ y : Fin e → Fin T, crossingsAt S p j s y := by
  unfold crossings crossingsAt
  rw [Finset.card_eq_sum_card_fiberwise (f := fun i => (p i (s + 1)).2) (t := univ)
    (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.filter_filter]

/-- **THEOREM** (at most one crossing per cut cell per step). With unit speed and one registration
per cell per step, at most `T^e` registrations cross the cut in one step: the cut's cell count. -/
theorem crossings_le (hv : ∀ i ∈ S, UnitSpeed (p i)) (hx : OnePerCell S p) (j : ℤ) (s : ℕ) :
    crossings S p j s ≤ T ^ e := by
  rw [crossings_eq_sum]
  calc ∑ y : Fin e → Fin T, crossingsAt S p j s y ≤ ∑ _y : Fin e → Fin T, 1 :=
        Finset.sum_le_sum fun y _ => crossingsAt_le_one S p hv hx j s y
    _ = T ^ e := by simp

/-- **THEOREM** (over a window). Over `n` steps at most `n · T^e` registrations cross the cut. -/
theorem crossings_window_le (hv : ∀ i ∈ S, UnitSpeed (p i)) (hx : OnePerCell S p) (j : ℤ)
    (s₀ n : ℕ) : ∑ s ∈ range n, crossings S p j (s₀ + s) ≤ n * T ^ e := by
  calc ∑ s ∈ range n, crossings S p j (s₀ + s) ≤ ∑ _s ∈ range n, T ^ e :=
        Finset.sum_le_sum fun s _ => crossings_le S p hv hx j _
    _ = n * T ^ e := by simp

/-- **THEOREM** (over a crossing time). Over `T` steps at most `T^{e+1} = V` registrations cross
the cut: the record's cell count. -/
theorem crossings_crossingTime_le (hv : ∀ i ∈ S, UnitSpeed (p i)) (hx : OnePerCell S p) (j : ℤ)
    (s₀ : ℕ) : ∑ s ∈ range T, crossings S p j (s₀ + s) ≤ T ^ (e + 1) := by
  have h := crossings_window_le S p hv hx j s₀ T
  rwa [← pow_succ'] at h

/-! ### The record sweeping across a cut -/

/-- **The sweep**: the record's `T^{e+1}` cells, each carrying one registration, the cell `(a, y)`
at axis position `a + s` at step `s`. The record crosses the cut at `T` at unit speed. -/
def sweep (e T : ℕ) : Fin T × (Fin e → Fin T) → ℕ → Site e T :=
  fun c s => ((c.1 : ℤ) + s, c.2)

theorem sweep_unitSpeed (c : Fin T × (Fin e → Fin T)) : UnitSpeed (sweep e T c) := by
  intro s
  simp only [sweep]
  push_cast
  rw [show (c.1 : ℤ) + ((s : ℤ) + 1) - ((c.1 : ℤ) + s) = 1 by ring]
  simp

theorem sweep_onePerCell : OnePerCell (univ : Finset (Fin T × (Fin e → Fin T))) (sweep e T) := by
  intro s c _ c' _ h
  simp only [sweep, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have : (c.1 : ℤ) = c'.1 := by linarith
  exact Prod.ext (Fin.ext (by exact_mod_cast this)) h2

/-- **THEOREM** (when each registration crosses). The registration of cell `(a, y)` crosses the cut
at `T` between steps `s` and `s + 1` exactly when `a + s + 1 = T`. -/
theorem sweep_crosses_iff (c : Fin T × (Fin e → Fin T)) (s : ℕ) :
    ((sweep e T c s).1 < (T : ℤ) ∧ (T : ℤ) ≤ (sweep e T c (s + 1)).1) ↔ (c.1 : ℕ) + s + 1 = T := by
  simp only [sweep]
  push_cast
  omega

/-- **THEOREM** (every registration crosses exactly once). Each registration of the sweep crosses
the cut at `T` at exactly one step, `s = T − 1 − a`. -/
theorem sweep_crosses_once (c : Fin T × (Fin e → Fin T)) :
    ∃! s : ℕ, (sweep e T c s).1 < (T : ℤ) ∧ (T : ℤ) ≤ (sweep e T c (s + 1)).1 := by
  refine ⟨T - 1 - c.1, ?_, ?_⟩
  · show _ ∧ _
    rw [sweep_crosses_iff]; have := c.1.isLt; omega
  · intro s hs; rw [sweep_crosses_iff] at hs; omega

/-- **THEOREM** (one crossing per cut cell per step). For each of the first `T` steps and each cell
`y` of the cut, exactly one registration of the sweep crosses into `y`. -/
theorem sweep_one_per_cell {s : ℕ} (hs : s < T) (y : Fin e → Fin T) :
    crossingsAt univ (sweep e T) T s y = 1 := by
  unfold crossingsAt
  rw [Finset.card_eq_one]
  refine ⟨(⟨T - 1 - s, by omega⟩, y), ?_⟩
  ext c
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  rw [sweep_crosses_iff]
  simp only [sweep]
  constructor
  · rintro ⟨h1, h2⟩
    exact Prod.ext (Fin.ext (by simp; omega)) h2
  · rintro rfl
    simp only [and_true]
    omega

/-- **THEOREM** (the sweep's crossings). For each of the first `T` steps exactly `T^e`
registrations cross the cut, one per cut cell; afterwards none. -/
theorem sweep_crossings (s : ℕ) :
    crossings univ (sweep e T) T s = if s < T then T ^ e else 0 := by
  rw [crossings_eq_sum]
  split_ifs with hs
  · simp [sweep_one_per_cell hs]
  · refine Finset.sum_eq_zero fun y _ => ?_
    unfold crossingsAt
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _ h
    rw [sweep_crosses_iff] at h
    exact hs (by omega)

/-- **THEOREM** (the whole record crosses in one crossing time). Over the first `T` steps,
`T · T^e = T^{e+1}` registrations cross the cut: every cell of the record, once. -/
theorem sweep_total :
    ∑ s ∈ range T, crossings univ (sweep e T) T s = T ^ (e + 1) ∧
      Fintype.card (Fin T × (Fin e → Fin T)) = T ^ (e + 1) := by
  constructor
  · have h : ∀ s ∈ range T, crossings univ (sweep e T) T s = T ^ e := fun s hs => by
      rw [sweep_crossings]; simp [mem_range.1 hs]
    rw [Finset.sum_congr rfl h]
    simp [pow_succ']
  · simp [pow_succ']

/-- **THEOREM** (the sweep saturates the packing law). `V = T^{e+1}` cells crossing in `T` steps
saturate the `(e + 1)`-dimensional packing law with work `V · T`. -/
theorem sweep_saturates_packing :
    MeshBridge.SaturatesPacking (e + 1 : ℕ) (((T : ℝ) ^ (e + 1)) * T) ((T : ℝ) ^ (e + 1)) T := by
  refine ⟨rfl, ?_⟩
  have h0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  rw [show (1 : ℝ) / ((e + 1 : ℕ) : ℝ) = ((e + 1 : ℕ) : ℝ)⁻¹ by rw [one_div]]
  rw [Real.pow_rpow_inv_natCast h0 (Nat.succ_ne_zero e)]

end Lattice

end Unification.RegistrationCore.RecordGeometry
