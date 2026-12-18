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

/-- **THEOREM** (each cut cell over a crossing time). Over the first `T` steps each cell of the cut
is crossed exactly `T` times by the sweep: once per step. -/
theorem sweep_per_cell_total (y : Fin e → Fin T) :
    ∑ s ∈ range T, crossingsAt univ (sweep e T) T s y = T := by
  have h : ∀ s ∈ range T, crossingsAt univ (sweep e T) T s y = 1 := fun s hs =>
    sweep_one_per_cell (mem_range.1 hs) y
  rw [Finset.sum_congr rfl h]
  simp

end Lattice

/-! ## §2 The exponents of the cut -/

section Exponents

open CancellationMeet

/-- **The cut's exponent**: with crossing time `T = n^{m/(D+1)}`, the cut has `T^{D−1}` cells,
`n^{m(D−1)/(D+1)}`. -/
noncomputable def cutExp (m D : ℝ) : ℝ := m * (D - 1) / (D + 1)

theorem cutExp_eq (m D : ℝ) : cutExp m D = recordTimeExp m D * (D - 1) := by
  unfold cutExp recordTimeExp; ring

/-- **THEOREM** (the cut's cells from the packing law). `(n^{m/(D+1)})^{D−1} = n^{m(D−1)/(D+1)}`. -/
theorem cut_rpow {m D n : ℝ} (hn : 0 < n) :
    (n ^ recordTimeExp m D) ^ (D - 1) = n ^ cutExp m D := by
  rw [← Real.rpow_mul hn.le, cutExp_eq]

/-- **THEOREM** (at `m = D = 3`). The crossing time is `n^{3/4}` and the cut has `n^{3/2}` cells. -/
theorem cutExp_three_three : cutExp 3 3 = 3 / 2 ∧ recordTimeExp 3 3 = 3 / 4 := by
  unfold cutExp recordTimeExp; norm_num

/-- **THEOREM** (D⁵'s `n²` is a five-dimensional cut). With `m = 3`, the cut has `n²` cells exactly
when `D = 5`. -/
theorem cutExp_three_eq_two_iff {D : ℝ} (hD : 0 < D) : cutExp 3 D = 2 ↔ D = 5 := by
  unfold cutExp
  rw [div_eq_iff (by linarith)]
  constructor <;> intro h <;> linarith

/-- **THEOREM** (cut times crossing time is the volume). `m(D−1)/(D+1) + m/(D+1) = mD/(D+1)`:
the crossings through one cut over one crossing time, at one per cut cell per step, are the
record's cell count. -/
theorem cutExp_add_timeExp {m D : ℝ} (hD : 0 < D) :
    cutExp m D + recordTimeExp m D = recordVolumeExp m D := by
  have : D + 1 ≠ 0 := by linarith
  unfold cutExp recordTimeExp recordVolumeExp
  field_simp
  ring

/-- **THEOREM** (the flux of one crossing time is the whole's count exactly at the derived
dimension). For `D, w > 0`: the crossings through one cut over one crossing time, `n^{(cut) +
(time)}`, are `n^w` exactly when `w < m` and `D = w/(m − w)`. -/
theorem crossingTime_flux_eq_whole_iff {m D w : ℝ} (hD : 0 < D) (hw : 0 < w) :
    cutExp m D + recordTimeExp m D = w ↔ w < m ∧ D = matchingDim m w := by
  rw [cutExp_add_timeExp hD]
  exact coincidence_iff_dim hD hw

/-- **THEOREM** (held against cut cells). For `D > 1`, `mD/(D+1) = (m(D−1)/(D+1)) · D/(D−1)`. -/
theorem volume_eq_cut_pow {m D : ℝ} (hD : 1 < D) :
    recordVolumeExp m D = cutExp m D * (D / (D - 1)) := by
  have h1 : D - 1 ≠ 0 := by linarith
  have h2 : D + 1 ≠ 0 := by linarith
  unfold recordVolumeExp cutExp
  field_simp

/-- **THEOREM**. The record's cells are its cut's cells to the power `D/(D−1)`:
`n^{mD/(D+1)} = (n^{m(D−1)/(D+1)})^{D/(D−1)}`; `A^{3/2}` at `D = 3`. -/
theorem volume_rpow_cut {m D n : ℝ} (hn : 0 < n) (hD : 1 < D) :
    n ^ recordVolumeExp m D = (n ^ cutExp m D) ^ (D / (D - 1)) := by
  rw [← Real.rpow_mul hn.le, volume_eq_cut_pow hD]

theorem cut_exponent_ne_one {D : ℝ} (hD : 1 < D) : D / (D - 1) ≠ 1 := by
  rw [Ne, div_eq_one_iff_eq (by linarith)]
  linarith

/-- **THEOREM** (registrations held are not an area law, in any dimension). For every `D > 1`, no
`σ` makes `A^{D/(D−1)} = σ A` for all `A > 0`. -/
theorem record_not_area_law {D : ℝ} (hD : 1 < D) :
    ¬ ∃ σ : ℝ, ∀ A : ℝ, 0 < A → A ^ (D / (D - 1)) = σ * A :=
  HorizonPencil.not_area_law_of_exponent (cut_exponent_ne_one hD)

/-- **THEOREM** (obstruction on the horizon). With reversible emitters and the flux identification,
if the bits that cross every null pencil with `δA ≥ 0` are `b · gained^{D/(D−1)}` (`D > 1`), then
`δA = 0` on every such generator. -/
theorem record_law_vanish {d : ℕ} {H : Jacobson.HorizonGeometry d} {ι : Type*}
    (L : HorizonPencil.LostRegistrars H ι) (C : HorizonPencil.CrossSection H) (hR : L.Reversible)
    {b D : ℝ} (hb : 0 < b) (hD : 1 < D)
    (hpow : ∀ k, Jacobson.IsNull k → 0 ≤ H.deltaA k → L.bits k = b * C.gained k ^ (D / (D - 1))) :
    ∀ k, Jacobson.IsNull k → 0 ≤ H.deltaA k → H.deltaA k = 0 :=
  HorizonPencil.power_law_vanish L C hR hb (cut_exponent_ne_one hD) hpow

end Exponents

/-! ## §3 In the vocabulary of `ArrivalBalance` -/

section Vocabulary

open HorizonPencil Jacobson

variable {d : ℕ} {H : HorizonGeometry d} {ι : Type*}

/-- **THEOREM**. Two whole numbers within less than one of each other are equal. -/
theorem nat_within_one_iff {a b : ℕ} : |(a : ℝ) - b| < 1 ↔ a = b := by
  constructor
  · intro h
    rw [abs_lt] at h
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hl | hl
    · have : ((a + 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast hl
      push_cast at this; linarith [h.1]
    · have : ((b + 1 : ℕ) : ℝ) ≤ a := by exact_mod_cast hl
      push_cast at this; linarith [h.2]
  · rintro rfl; simp

/-! ### A cut of fixed size -/

/-- **The cut of a record of fixed linear size, as a lattice cross-section**: `A k` sites on the
pencil of `k` at every label, spacing `a`. Its `area_change` field is the hypothesis `hA`. -/
noncomputable def fixedCut {a : ℝ} (ha : 0 < a) (A : (Fin d → ℝ) → ℕ) (start stop : (Fin d → ℝ) → ℝ)
    (hA : ∀ k, IsNull k → a ^ 2 * (A k : ℝ) - a ^ 2 * (A k : ℝ) = H.deltaA k) : CrossSection H :=
  CrossSection.lattice ha (fun k _ => A k) start stop hA

variable {a : ℝ} (ha : 0 < a) (A : (Fin d → ℝ) → ℕ) (start stop : (Fin d → ℝ) → ℝ)
  (hA : ∀ k, IsNull k → a ^ 2 * (A k : ℝ) - a ^ 2 * (A k : ℝ) = H.deltaA k)

/-- **THEOREM**. A cut of fixed size gains no registrar on any pencil. -/
theorem fixed_gained_zero (k : Fin d → ℝ) : (fixedCut ha A start stop hA).gained k = 0 := by
  unfold fixedCut
  rw [CrossSection.lattice_gained]
  ring

/-- **THEOREM** (a fixed cut is a cross-section only where nothing focuses). The `area_change` field
of a cut of fixed size holds exactly when `δA = 0` on every null generator. -/
theorem fixed_area_change_iff :
    (∀ k, IsNull k → a ^ 2 * (A k : ℝ) - a ^ 2 * (A k : ℝ) = H.deltaA k) ↔
      ∀ k, IsNull k → H.deltaA k = 0 := by
  refine forall_congr' fun k => forall_congr' fun _ => ?_
  rw [sub_self]
  exact eq_comm

/-- **THEOREM**. Where a cut of fixed size is a cross-section, `δA = 0` on every null generator. -/
theorem fixed_deltaA_zero (A : (Fin d → ℝ) → ℕ)
    (hA : ∀ k, IsNull k → a ^ 2 * (A k : ℝ) - a ^ 2 * (A k : ℝ) = H.deltaA k) :
    ∀ k, IsNull k → H.deltaA k = 0 :=
  (fixed_area_change_iff A).1 hA

/-- **THEOREM**. A cut of fixed size satisfies `CellsAreRegistrars C c` exactly when `c` is zero on
every null generator. -/
theorem fixed_cells_iff (c : (Fin d → ℝ) → ℕ) :
    CellsAreRegistrars (fixedCut ha A start stop hA) c ↔ ∀ k, IsNull k → c k = 0 := by
  unfold CellsAreRegistrars
  refine forall_congr' fun k => forall_congr' fun _ => ?_
  rw [fixed_gained_zero, zero_sub, abs_neg, Nat.abs_cast, Nat.cast_lt_one]

/-- **THEOREM** (counterexample: the fixed cut against the record's crossings). On every null
generator, a cut of fixed size misses the sweep's crossings over one crossing time by all of them,
`T^{e+1}`; for `T ≥ 1` it is not within one registrar of them. -/
theorem fixed_misses_sweep {e T : ℕ} (hT : 0 < T) (k : Fin d → ℝ) :
    |(fixedCut ha A start stop hA).gained k -
        ((∑ s ∈ range T, crossings univ (sweep e T) T s : ℕ) : ℝ)| = (T : ℝ) ^ (e + 1) ∧
      ¬ |(fixedCut ha A start stop hA).gained k -
        ((∑ s ∈ range T, crossings univ (sweep e T) T s : ℕ) : ℝ)| < 1 := by
  rw [fixed_gained_zero, sweep_total.1, zero_sub, abs_neg]
  push_cast
  rw [abs_of_nonneg (by positivity)]
  refine ⟨rfl, ?_⟩
  have : (1 : ℝ) ≤ (T : ℝ) ^ (e + 1) := one_le_pow₀ (by exact_mod_cast hT)
  linarith

/-- **THEOREM**. Against a cut of fixed size the balance holds exactly when no bit crosses any null
pencil. -/
theorem fixed_balance_iff (L : LostRegistrars H ι) :
    RegistrationBalance L (fixedCut ha A start stop hA) ↔ ∀ k, IsNull k → L.bits k = 0 := by
  unfold RegistrationBalance
  simp only [fixed_gained_zero]

/-! ### A cut that gains one registrar per cell per step -/

/-- **THEOREM** (one registrar gained per cut cell per step is doubling). A cut of `A s` cells at
step `s` gains exactly as many registrars as it has cells at every step exactly when
`A s = 2^s A 0`. -/
theorem gain_eq_cells_iff_doubling (A : ℕ → ℕ) :
    (∀ s, (A (s + 1) : ℤ) - A s = A s) ↔ ∀ s, A s = 2 ^ s * A 0 := by
  constructor
  · intro h s
    induction s with
    | zero => simp
    | succ s ih =>
      have h1 : A (s + 1) = 2 * A s := by have := h s; omega
      rw [h1, ih, pow_succ]; ring
  · intro h s
    rw [h (s + 1), h s]
    push_cast; ring

/-- **THEOREM**. A bounded cut that doubles at every step is empty. -/
theorem bounded_doubling_zero (A : ℕ → ℕ) (h : ∀ s, A s = 2 ^ s * A 0)
    (hB : ∃ B, ∀ s, A s ≤ B) : ∀ s, A s = 0 := by
  obtain ⟨B, hB⟩ := hB
  have h0 : A 0 = 0 := by
    by_contra hne
    have h1 := hB B
    rw [h B] at h1
    have h2 : B < 2 ^ B := Nat.lt_two_pow_self
    have h3 : 2 ^ B ≤ 2 ^ B * A 0 := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne)
    omega
  intro s
  rw [h s, h0, mul_zero]

/-! ### The identification, named -/

/-- **NAMED HYPOTHESIS** (the record's crossings are the cross-section's registrars). For a whole
count `X k` of the registrations that cross the cut of the pencil's record over the pencil's
interval: the cross-section gains them to within one registrar (`CellsAreRegistrars C X`), and they
are the pencil's arrivals to within a bounded number along every null ray. -/
def CrossingsAreRegistrars (L : LostRegistrars H ι) (C : CrossSection H)
    (X : (Fin d → ℝ) → ℕ) : Prop :=
  CellsAreRegistrars C X ∧
    ∀ k, IsNull k → ∃ B : ℝ, ∀ t : ℝ, t ≠ 0 → |(L.arrivals (t • k) : ℝ) - X (t • k)| ≤ B

variable (L : LostRegistrars H ι) (C : CrossSection H)

/-- **THEOREM**. With reversible emitters and the flux identification, `CrossingsAreRegistrars`
gives the balance. -/
theorem balance_of_crossings (hR : L.Reversible) {X : (Fin d → ℝ) → ℕ}
    (h : CrossingsAreRegistrars L C X) : RegistrationBalance L C :=
  (balance_iff_bounded_mismatch L hR C X h.1).2 h.2

/-- **THEOREM**. The balance gives `CrossingsAreRegistrars` with the arrivals as the crossings. -/
theorem crossings_of_balance (hB : RegistrationBalance L C) :
    CrossingsAreRegistrars L C L.arrivals :=
  ⟨cells_of_balance L C hB, fun _ _ => ⟨0, fun _ _ => by simp⟩⟩

/-- **THEOREM** (the identification is the balance). With reversible emitters and the flux
identification, `CrossingsAreRegistrars L C X` holds for some count `X` exactly when the balance
holds. -/
theorem exists_crossings_iff_balance (hR : L.Reversible) :
    (∃ X, CrossingsAreRegistrars L C X) ↔ RegistrationBalance L C :=
  ⟨fun ⟨_, h⟩ => balance_of_crossings L C hR h, fun hB => ⟨_, crossings_of_balance L C hB⟩⟩

/-- **THEOREM** (equal in strength to `CellsAreRegistrars`). With reversible emitters and the flux
identification, `CrossingsAreRegistrars` for some count holds exactly when
`CellsAreRegistrars C L.arrivals` does. -/
theorem crossings_iff_cells (hR : L.Reversible) :
    (∃ X, CrossingsAreRegistrars L C X) ↔ CellsAreRegistrars C L.arrivals :=
  (exists_crossings_iff_balance L C hR).trans (cells_iff_balance L hR C).symm

/-- **THEOREM**. With the arrivals as the crossings the two hypotheses are the same statement. -/
theorem crossings_arrivals_iff_cells :
    CrossingsAreRegistrars L C L.arrivals ↔ CellsAreRegistrars C L.arrivals :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ _ => ⟨0, fun _ _ => by simp⟩⟩⟩

/-- **THEOREM** (what carries a ray's arrivals across a lattice cut grows as `t²`). With reversible
emitters and the flux identification, let the pencil of each `t k` (`k` null) have at most
`n t · A t` arrivals: for instance its arrivals are crossings of a unit-speed, one-per-cell record
with `A t` cut cells over `n t` steps (`crossings_window_le`). Then `n t · A t > t² bits k − 1`. -/
theorem lattice_grows_along_ray (hR : L.Reversible) {k : Fin d → ℝ} (hk : IsNull k)
    (n A : ℝ → ℕ) (hX : ∀ t : ℝ, t ≠ 0 → L.arrivals (t • k) ≤ n t * A t) {t : ℝ} (ht : t ≠ 0) :
    t ^ 2 * L.bits k - 1 < (n t : ℝ) * A t := by
  have h1 := L.arrivals_sub_lt (t • k)
  rw [L.bits_smul hR hk ht, abs_lt] at h1
  have h2 : (L.arrivals (t • k) : ℝ) ≤ (n t : ℝ) * A t := by exact_mod_cast hX t ht
  linarith [h1.2]

/-- **THEOREM** (the same with the lattice record built in). With reversible emitters and the flux
identification, let the pencil of each `t k` carry its arrivals as crossings of a cut of a
unit-speed, one-per-cell record of linear size `T t` over `n t` steps. Then
`n t · (T t)^e > t² bits k − 1`. -/
theorem lattice_record_grows_along_ray (hR : L.Reversible) {k : Fin d → ℝ} (hk : IsNull k)
    {e : ℕ} {κ : Type*} (T n : ℝ → ℕ) (S : ℝ → Finset κ)
    (p : ∀ t : ℝ, κ → ℕ → Site e (T t)) (j : ℝ → ℤ) (s₀ : ℝ → ℕ)
    (hv : ∀ t, ∀ i ∈ S t, UnitSpeed (p t i)) (hx : ∀ t, OnePerCell (S t) (p t))
    (hX : ∀ t : ℝ, t ≠ 0 →
      L.arrivals (t • k) ≤ ∑ s ∈ range (n t), crossings (S t) (p t) (j t) (s₀ t + s))
    {t : ℝ} (ht : t ≠ 0) :
    t ^ 2 * L.bits k - 1 < (n t : ℝ) * (T t : ℝ) ^ e := by
  have h := lattice_grows_along_ray L hR hk n (fun t => T t ^ e)
    (fun t ht => (hX t ht).trans (crossings_window_le (S t) (p t) (hv t) (hx t) (j t) (s₀ t) (n t)))
    ht
  push_cast at h
  exact h

/-- **THEOREM** (Einstein's equation from the named identification). `d ≥ 3`;
`SpacetimeHorizonField`; at every point reversible `LostRegistrars` (named `flux_is_lost_heat`) and
a `CrossSection` at one `σ`; at every point `CrossingsAreRegistrars` for some crossing count. Then
Einstein's equation holds with coupling `2π/(ħ σ ln 2)`. -/
theorem einstein_of_crossings {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (L : ∀ x, LostRegistrars (F.horizon x) ι) (C : ∀ x, CrossSection (F.horizon x)) {σ : ℝ}
    (hσ : 0 < σ) (hCσ : ∀ x, (C x).σ = σ) (hR : ∀ x, (L x).Reversible)
    (X : M → (Fin d → ℝ) → ℕ) (hc : ∀ x, CrossingsAreRegistrars (L x) (C x) (X x)) :
    ∃ Λ : ℝ, ∀ x : M,
      F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x :=
  (balance_iff_einstein hd F L C hσ hCσ hR).1 fun x =>
    balance_of_crossings (L x) (C x) (hR x) (hc x)

end Vocabulary

/-! ## §4 The dimension, from the horizon side -/

section HorizonDimension

open HorizonPencil Jacobson

/-- **THEOREM** (the `t²` is the degree of the quadratic forms, in every dimension). For every `d`,
along every null ray the lost bits, the cross-section's gain and `δA` all scale as `t²`. -/
theorem horizon_quadratic_every_dim {d : ℕ} {H : HorizonGeometry d} {ι : Type*}
    (L : LostRegistrars H ι) (hR : L.Reversible) (C : CrossSection H) {k : Fin d → ℝ}
    (hk : IsNull k) {t : ℝ} (ht : t ≠ 0) :
    L.bits (t • k) = t ^ 2 * L.bits k ∧ C.gained (t • k) = t ^ 2 * C.gained k ∧
      H.deltaA (t • k) = t ^ 2 * H.deltaA k :=
  ⟨L.bits_smul hR hk ht, C.gained_smul hk ht, (deltaA_smul H hk ht).2⟩

/-- **THEOREM** (a power is quadratic only at exponent two). For `b ≠ 0`, `b t^e = t² b` for all
`t > 0` exactly when `e = 2`. -/
theorem pow_quadratic_iff {b : ℝ} (hb : b ≠ 0) (e : ℕ) :
    (∀ t : ℝ, 0 < t → b * t ^ e = t ^ 2 * b) ↔ e = 2 := by
  constructor
  · intro h
    have h2 := h 2 two_pos
    rw [mul_comm] at h2
    have h3 : (2 : ℝ) ^ e = 2 ^ 2 := mul_right_cancel₀ hb h2
    have h4 : (2 : ℕ) ^ e = 2 ^ 2 := by exact_mod_cast h3
    exact Nat.pow_right_injective (le_refl 2) h4
  · rintro rfl t _
    ring

/-- **THEOREM** (reading: ray parameter = linear size; the cut's cells). If a count is `b T^{D−1}`
with `T` the ray parameter (`D ≥ 1`, `b ≠ 0`), it is quadratic along the ray exactly when `D = 3`. -/
theorem cut_quadratic_iff {b : ℝ} (hb : b ≠ 0) {D : ℕ} (hD : 1 ≤ D) :
    (∀ t : ℝ, 0 < t → b * t ^ (D - 1) = t ^ 2 * b) ↔ D = 3 := by
  rw [pow_quadratic_iff hb]
  omega

/-- **THEOREM** (reading: ray parameter = linear size; the crossings over a crossing time). If a
count is `b T^D`, it is quadratic along the ray exactly when `D = 2`. -/
theorem crossingTime_quadratic_iff {b : ℝ} (hb : b ≠ 0) (D : ℕ) :
    (∀ t : ℝ, 0 < t → b * t ^ D = t ^ 2 * b) ↔ D = 2 :=
  pow_quadratic_iff hb D

/-- **THEOREM** (the two readings disagree). No dimension makes both the cut's cells and the
crossings over a crossing time quadratic in the linear size. -/
theorem cut_and_crossingTime_not_both {b : ℝ} (hb : b ≠ 0) (D : ℕ) :
    ¬ ((∀ t : ℝ, 0 < t → b * t ^ (D - 1) = t ^ 2 * b) ∧
      ∀ t : ℝ, 0 < t → b * t ^ D = t ^ 2 * b) := by
  rintro ⟨h1, h2⟩
  have e1 := (pow_quadratic_iff hb _).1 h1
  have e2 := (pow_quadratic_iff hb _).1 h2
  omega

end HorizonDimension

/-! ## §5 σ -/

section Sigma

open HorizonPencil Jacobson

/-- **THEOREM**. One registrar per site of spacing `a`: `σ = 1/a²`. -/
theorem lattice_sigma {d : ℕ} {H : HorizonGeometry d} {a : ℝ} (ha : 0 < a)
    (sites : (Fin d → ℝ) → ℝ → ℕ) (start stop : (Fin d → ℝ) → ℝ) (hA) :
    (CrossSection.lattice (H := H) ha sites start stop hA).σ = 1 / a ^ 2 := rfl

/-- **THEOREM** (Newton's constant of a lattice of spacing `a`). `G_N = 1/(4ħσ ln 2)` with `σ = 1/a²`
is `a²/(4ħ ln 2)`. -/
theorem lattice_newtonG {ħ a : ℝ} (hħ : 0 < ħ) (ha : 0 < a) :
    newtonG ħ (1 / a ^ 2 * Real.log 2) = a ^ 2 / (4 * ħ * Real.log 2) := by
  unfold newtonG
  have := Real.log_pos one_lt_two
  field_simp

/-- **THEOREM** (cells of unit size in units of the step). At `a = 1`, `σ = 1` and
`G_N = 1/(4ħ ln 2)`. -/
theorem unit_newtonG (ħ : ℝ) : newtonG ħ (1 / (1 : ℝ) ^ 2 * Real.log 2) = 1 / (4 * ħ * Real.log 2) := by
  unfold newtonG; simp

/-- **THEOREM** (the length that must be supplied). A lattice of spacing `a > 0` gives Newton's
constant `G > 0` exactly when `a = 2 √(ħ G ln 2)`. -/
theorem spacing_of_newtonG {ħ a G : ℝ} (hħ : 0 < ħ) (ha : 0 < a) (hG : 0 < G) :
    newtonG ħ (1 / a ^ 2 * Real.log 2) = G ↔ a = 2 * Real.sqrt (ħ * G * Real.log 2) := by
  rw [lattice_newtonG hħ ha]
  have hl := Real.log_pos one_lt_two
  have hx : 0 ≤ ħ * G * Real.log 2 := by positivity
  have hden : 0 < 4 * ħ * Real.log 2 := by positivity
  rw [div_eq_iff hden.ne']
  constructor
  · intro h
    have h2 : a ^ 2 = (2 * Real.sqrt (ħ * G * Real.log 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hx, h]; ring
    have hs : 0 ≤ 2 * Real.sqrt (ħ * G * Real.log 2) := by positivity
    exact (pow_left_inj₀ ha.le hs two_ne_zero).1 h2
  · intro h
    rw [h, mul_pow, Real.sq_sqrt hx]; ring

end Sigma

end Unification.RegistrationCore.RecordGeometry

#print axioms Unification.RegistrationCore.RecordGeometry.card_cell
#print axioms Unification.RegistrationCore.RecordGeometry.cut_eq_image
#print axioms Unification.RegistrationCore.RecordGeometry.card_cut
#print axioms Unification.RegistrationCore.RecordGeometry.sum_card_cut
#print axioms Unification.RegistrationCore.RecordGeometry.cut_disjoint
#print axioms Unification.RegistrationCore.RecordGeometry.UnitSpeed.lands
#print axioms Unification.RegistrationCore.RecordGeometry.crossingsAt_le_one
#print axioms Unification.RegistrationCore.RecordGeometry.crossings_eq_sum
#print axioms Unification.RegistrationCore.RecordGeometry.crossings_le
#print axioms Unification.RegistrationCore.RecordGeometry.crossings_window_le
#print axioms Unification.RegistrationCore.RecordGeometry.crossings_crossingTime_le
#print axioms Unification.RegistrationCore.RecordGeometry.sweep_unitSpeed
#print axioms Unification.RegistrationCore.RecordGeometry.sweep_onePerCell
#print axioms Unification.RegistrationCore.RecordGeometry.sweep_crosses_iff
#print axioms Unification.RegistrationCore.RecordGeometry.sweep_crosses_once
#print axioms Unification.RegistrationCore.RecordGeometry.sweep_one_per_cell
#print axioms Unification.RegistrationCore.RecordGeometry.sweep_crossings
#print axioms Unification.RegistrationCore.RecordGeometry.sweep_total
#print axioms Unification.RegistrationCore.RecordGeometry.sweep_saturates_packing
#print axioms Unification.RegistrationCore.RecordGeometry.sweep_per_cell_total
#print axioms Unification.RegistrationCore.RecordGeometry.cutExp_eq
#print axioms Unification.RegistrationCore.RecordGeometry.cut_rpow
#print axioms Unification.RegistrationCore.RecordGeometry.cutExp_three_three
#print axioms Unification.RegistrationCore.RecordGeometry.cutExp_three_eq_two_iff
#print axioms Unification.RegistrationCore.RecordGeometry.cutExp_add_timeExp
#print axioms Unification.RegistrationCore.RecordGeometry.crossingTime_flux_eq_whole_iff
#print axioms Unification.RegistrationCore.RecordGeometry.volume_eq_cut_pow
#print axioms Unification.RegistrationCore.RecordGeometry.volume_rpow_cut
#print axioms Unification.RegistrationCore.RecordGeometry.cut_exponent_ne_one
#print axioms Unification.RegistrationCore.RecordGeometry.record_not_area_law
#print axioms Unification.RegistrationCore.RecordGeometry.record_law_vanish
#print axioms Unification.RegistrationCore.RecordGeometry.nat_within_one_iff
#print axioms Unification.RegistrationCore.RecordGeometry.fixed_gained_zero
#print axioms Unification.RegistrationCore.RecordGeometry.fixed_area_change_iff
#print axioms Unification.RegistrationCore.RecordGeometry.fixed_deltaA_zero
#print axioms Unification.RegistrationCore.RecordGeometry.fixed_cells_iff
#print axioms Unification.RegistrationCore.RecordGeometry.fixed_misses_sweep
#print axioms Unification.RegistrationCore.RecordGeometry.fixed_balance_iff
#print axioms Unification.RegistrationCore.RecordGeometry.gain_eq_cells_iff_doubling
#print axioms Unification.RegistrationCore.RecordGeometry.bounded_doubling_zero
#print axioms Unification.RegistrationCore.RecordGeometry.balance_of_crossings
#print axioms Unification.RegistrationCore.RecordGeometry.crossings_of_balance
#print axioms Unification.RegistrationCore.RecordGeometry.exists_crossings_iff_balance
#print axioms Unification.RegistrationCore.RecordGeometry.crossings_iff_cells
#print axioms Unification.RegistrationCore.RecordGeometry.crossings_arrivals_iff_cells
#print axioms Unification.RegistrationCore.RecordGeometry.lattice_grows_along_ray
#print axioms Unification.RegistrationCore.RecordGeometry.lattice_record_grows_along_ray
#print axioms Unification.RegistrationCore.RecordGeometry.einstein_of_crossings
#print axioms Unification.RegistrationCore.RecordGeometry.horizon_quadratic_every_dim
#print axioms Unification.RegistrationCore.RecordGeometry.pow_quadratic_iff
#print axioms Unification.RegistrationCore.RecordGeometry.cut_quadratic_iff
#print axioms Unification.RegistrationCore.RecordGeometry.crossingTime_quadratic_iff
#print axioms Unification.RegistrationCore.RecordGeometry.cut_and_crossingTime_not_both
#print axioms Unification.RegistrationCore.RecordGeometry.lattice_sigma
#print axioms Unification.RegistrationCore.RecordGeometry.lattice_newtonG
#print axioms Unification.RegistrationCore.RecordGeometry.unit_newtonG
#print axioms Unification.RegistrationCore.RecordGeometry.spacing_of_newtonG
