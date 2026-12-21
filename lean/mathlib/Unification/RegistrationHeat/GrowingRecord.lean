import Unification.RegistrationHeat.RecordGeometry

/-!
# A record that grows by what it absorbs, and the geometry its counts define

D¹⁵ (`RecordGeometry`) showed that a lattice record of fixed size does not give
`CellsAreRegistrars`: the crossings per step equal the cells a cut *holds*, and a fixed cut *gains*
nothing. Here the record grows. A registration that arrives and is absorbed (premises 15, 16:
absorbed amplitude becomes tied up in the record) writes a new cell next to where it was absorbed.
That is the model's rule, one new cell per absorbed registration; an unabsorbed crossing inserts
nothing. Distances, cut sizes and clock periods are defined by counting and nothing else.

**§1 The chain (a `1 + 1` record).** `pos g j`: where old cell `j` sits once `g i` cells have been
inserted after each old cell `i`. A signal moves at most one cell per step (`UnitSpeed`). THEOREMS:
the least number of steps from cell `x` to cell `y` is `|y − x|` (`steps_isLeast`); between old
cells `a ≤ b` of the grown chain it is `(b − a) + Σ_{a ≤ i < b} g i` (`chain_steps`), so the delay
is exactly the number of inserted cells on the path (`delay_eq_inserted`, with `card_newCells`).
The insertions are the absorbed events, one for one; unabsorbed events insert nothing
(`growth_insert_unabsorbed`, `sum_growth`). A clock that sends a signal to the next old cell and
back has period `2 (1 + g j)` (`clock_period`): it is slower exactly where more was absorbed
(`clock_slower_iff`). Every cut of a chain is one cell (`chain_cut_card`): in `1 + 1` absorption
lengthens paths and never changes a cut.

**§2 Slabs.** A `D = e + 1` dimensional slab grown by whole layers normal to the axis (uniform
growth across the slab). THEOREMS: a layer absorbs one registration per transverse cell
(`card_layerCells`); every transverse position is delayed by the same count (`slab_steps`), so the
bundle of parallel axis paths reaches the far cut all at once or not at all (`slab_reached_iff`):
uniform growth delays and never focuses. A cut normal to the growth direction keeps its `T^e`
cells (`normal_cut_card`); a cut containing the growth direction gains exactly the cells absorbed
on it (`parallel_cut_gain`). With growth that varies across the slab (a bundle of fibres, one per
transverse cell, fibre `z` grown by `g z`): the cut cells the bundle reaches after `L + m` steps
are the fibres with `g z ≤ m` (`fibre_reached_card`); summed over all steps the shortfall is the
absorbed count exactly (`sum_shortfall`), while the shortfall at any one step counts fibres, not
registrations (`shortfall_le_absorbed`). A fibre is a shortest crossing only if no neighbouring
fibre is shorter by more than the detour (`straight_least_iff`): shortest paths go round places
that absorbed much (`deflected`).

**§3 On the horizon.** `GrowingCut L`: on each null pencil the record's cut gains one cell per
absorbed arrival (`gain_eq`). THEOREMS: with the heat law and every arrival absorbed, the count
gain is within one cell of `(2π c / ħ ln 2) k·T k` on every null generator (`count_focusing`), and
that quadratic form is the only one within a bounded distance of the count along every null ray
(`count_form_unique`). An exact whole count as the area of a `CrossSection` forces `δA = 0`
(`exact_count_vanish`). The growth rule alone does not give the balance (`growth_rule_not_balance`,
a machine-checked counterexample). **NAMED HYPOTHESIS** `AreaIsCount G C`: the cross-section's
`σ δA` is the record's count gain to within a bounded number along every null ray. Given the heat
law and boundedly many unabsorbed arrivals, `AreaIsCount` ⇔ the balance ⇔
`CellsAreRegistrars C L.arrivals` (`area_is_count_iff_balance`, `cells_iff_area_is_count`), and
Einstein's equation follows (`einstein_of_growing_record`, `einstein_iff_area_is_count`).
-/

namespace Unification.RegistrationCore.GrowingRecord

open Finset

/-! ## §1 The chain -/

section Chain

/-- **Where old cell `j` sits in the grown chain**: `g i` new cells are inserted right after old
cell `i`, so old cell `j` has `j` old cells and `Σ_{i < j} g i` new cells before it. -/
def pos (g : ℕ → ℕ) (j : ℕ) : ℕ := j + ∑ i ∈ range j, g i

variable (g : ℕ → ℕ)

theorem pos_zero : pos g 0 = 0 := by simp [pos]

theorem pos_succ (j : ℕ) : pos g (j + 1) = pos g j + 1 + g j := by
  simp only [pos, sum_range_succ]; ring

/-- **THEOREM**. With nothing inserted, old cell `j` sits at `j`. -/
theorem pos_flat (j : ℕ) : pos (fun _ => 0) j = j := by simp [pos]

theorem pos_strictMono : StrictMono (pos g) :=
  strictMono_nat_of_lt_succ fun j => by rw [pos_succ]; omega

/-- **THEOREM** (cells between two old cells). Between old cells `a ≤ b` of the grown chain lie
`b − a` old links and `Σ_{a ≤ i < b} g i` inserted cells. -/
theorem pos_sub {a b : ℕ} (h : a ≤ b) : pos g b - pos g a = (b - a) + ∑ i ∈ Ico a b, g i := by
  have hs := sum_range_add_sum_Ico g h
  simp only [pos]
  omega

/-- **The inserted cells** between old cells `a` and `b`: the positions of the grown chain in
`[pos a, pos b)` that are not old cells. -/
def newCells (a b : ℕ) : Finset ℕ := Ico (pos g a) (pos g b) \ (Ico a b).image (pos g)

/-- **THEOREM** (the inserted cells are counted by `g`). Between old cells `a ≤ b` there are
exactly `Σ_{a ≤ i < b} g i` inserted cells. -/
theorem card_newCells {a b : ℕ} (h : a ≤ b) : (newCells g a b).card = ∑ i ∈ Ico a b, g i := by
  have hsub : (Ico a b).image (pos g) ⊆ Ico (pos g a) (pos g b) := by
    intro x hx
    simp only [mem_image, mem_Ico] at hx ⊢
    obtain ⟨j, ⟨h1, h2⟩, rfl⟩ := hx
    exact ⟨(pos_strictMono g).monotone h1, pos_strictMono g h2⟩
  rw [newCells, card_sdiff_of_subset hsub, card_image_of_injective _ (pos_strictMono g).injective,
    Nat.card_Ico, Nat.card_Ico, pos_sub g h]
  omega

/-- **Unit speed** on a chain: a signal moves at most one cell per step. A step is one cell passed;
it is the signal's own count, not a background time. -/
def UnitSpeed (p : ℕ → ℤ) : Prop := ∀ s, |p (s + 1) - p s| ≤ 1

/-- A signal can go from cell `x` to cell `y` in exactly `n` steps. -/
def Reach (x y : ℤ) (n : ℕ) : Prop := ∃ p : ℕ → ℤ, UnitSpeed p ∧ p 0 = x ∧ p n = y

theorem UnitSpeed.dist_le {p : ℕ → ℤ} (hp : UnitSpeed p) (n : ℕ) : |p n - p 0| ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := hp n
    have : |p (n + 1) - p 0| ≤ |p (n + 1) - p n| + |p n - p 0| := by
      have := abs_add_le (p (n + 1) - p n) (p n - p 0)
      rwa [sub_add_sub_cancel] at this
    push_cast
    linarith

/-- The straight signal from `x` to `y`: one cell per step towards `y`, then it stays. -/
def straight (x y : ℤ) (s : ℕ) : ℤ := if x ≤ y then min (x + s) y else max (x - s) y

theorem straight_unitSpeed (x y : ℤ) : UnitSpeed (straight x y) := by
  intro s
  unfold straight
  split_ifs with h
  · push_cast
    rw [abs_le]
    constructor
    · have := min_le_min_right y (show x + s ≤ x + (s + 1) by omega)
      have : min (x + s) y ≤ min (x + (s + 1)) y := this
      omega
    · rcases le_total (x + s) y with h1 | h1
      · rw [min_eq_left h1]; omega
      · rw [min_eq_right h1, min_eq_right (by omega)]; omega
  · push_cast
    rw [abs_le]
    constructor
    · rcases le_total (x - s) y with h1 | h1
      · rw [max_eq_right h1, max_eq_right (by omega)]; omega
      · rw [max_eq_left h1]; omega
    · have := max_le_max_right y (show x - (s + 1) ≤ x - s by omega)
      omega

theorem straight_zero (x y : ℤ) : straight x y 0 = x := by
  unfold straight; split_ifs with h
  · simp [h]
  · simp; omega

theorem straight_arrives (x y : ℤ) : straight x y (y - x).natAbs = y := by
  unfold straight; split_ifs with h
  · rw [min_eq_right]; omega
  · rw [max_eq_right]; omega

/-- **THEOREM** (graph distance on a chain). The least number of steps in which a unit-speed signal
goes from cell `x` to cell `y` is `|y − x|`. -/
theorem steps_isLeast (x y : ℤ) : IsLeast {n : ℕ | Reach x y n} (y - x).natAbs := by
  refine ⟨⟨straight x y, straight_unitSpeed x y, straight_zero x y, straight_arrives x y⟩, ?_⟩
  rintro n ⟨p, hp, h0, hn⟩
  have := hp.dist_le n
  rw [hn, h0] at this
  have h2 : ((y - x).natAbs : ℤ) = |y - x| := Int.natCast_natAbs _
  omega

/-- **THEOREM** (distance in the grown chain). Between old cells `a ≤ b` the least number of steps
is `(b − a) + Σ_{a ≤ i < b} g i`. -/
theorem chain_steps {a b : ℕ} (h : a ≤ b) :
    IsLeast {n : ℕ | Reach (pos g a) (pos g b) n} ((b - a) + ∑ i ∈ Ico a b, g i) := by
  have hle := (pos_strictMono g).monotone h
  have := steps_isLeast (pos g a : ℤ) (pos g b)
  have e : ((pos g b : ℤ) - pos g a).natAbs = (b - a) + ∑ i ∈ Ico a b, g i := by
    rw [← pos_sub g h]; omega
  rwa [e] at this

/-- **THEOREM** (the delay is the inserted cells). Between old cells `a ≤ b`, the least number of
steps in the grown chain exceeds the least number in the chain with nothing inserted by exactly
the number of cells inserted between them. COMPARISON (standard general relativity, not used): the
Shapiro delay of a signal passing near mass. -/
theorem delay_eq_inserted {a b : ℕ} (h : a ≤ b) :
    IsLeast {n : ℕ | Reach (pos g a) (pos g b) n} ((b - a) + (newCells g a b).card) ∧
      IsLeast {n : ℕ | Reach (pos (fun _ => 0) a) (pos (fun _ => 0) b) n} (b - a) := by
  rw [card_newCells g h]
  refine ⟨chain_steps g h, ?_⟩
  have := chain_steps (fun _ => 0) h
  simpa using this

/-! ### Absorption: one new cell per absorbed registration -/

variable {ι : Type*} (link : ι → ℕ) (absorbed : ι → Prop) [DecidablePred absorbed]

/-- **The growth rule** (the model's rule, stated as a definition). A family `E` of registrations
arrives, registration `i` at link `link i`; the cells inserted after old cell `j` are the
registrations absorbed there, one cell each. -/
def growth (E : Finset ι) (j : ℕ) : ℕ := (E.filter fun i => absorbed i ∧ link i = j).card

/-- **THEOREM** (an unabsorbed crossing inserts nothing). Adding a registration that is not
absorbed leaves the growth at every link unchanged. -/
theorem growth_insert_unabsorbed [DecidableEq ι] (E : Finset ι) {i : ι} (hi : ¬ absorbed i) :
    growth link absorbed (insert i E) = growth link absorbed E := by
  funext j
  unfold growth
  rw [filter_insert]
  simp [hi]

/-- **THEOREM** (an absorbed registration inserts one cell). Adding a new registration absorbed at
link `j` adds one cell after old cell `j` and none elsewhere. -/
theorem growth_insert_absorbed [DecidableEq ι] (E : Finset ι) {i : ι} (hiE : i ∉ E)
    (hi : absorbed i) (j : ℕ) :
    growth link absorbed (insert i E) j =
      growth link absorbed E j + if link i = j then 1 else 0 := by
  unfold growth
  rw [filter_insert]
  split_ifs with h1 h2 h2
  · rw [card_insert_of_notMem (fun h => hiE (mem_filter.1 h).1)]
  · exact absurd h1.2 h2
  · exact absurd ⟨hi, h2⟩ h1
  · rfl

/-- **THEOREM** (inserted cells = absorbed registrations). Over the links `j < n`, the grown chain
has exactly as many inserted cells as registrations absorbed there. -/
theorem sum_growth (E : Finset ι) (n : ℕ) :
    ∑ j ∈ range n, growth link absorbed E j =
      (E.filter fun i => absorbed i ∧ link i < n).card := by
  unfold growth
  rw [card_eq_sum_card_fiberwise (f := link) (t := range n)]
  · refine sum_congr rfl fun j hj => ?_
    rw [filter_filter]
    congr 1
    apply filter_congr
    intro i _
    simp only [mem_range] at hj
    constructor
    · rintro ⟨h1, rfl⟩; exact ⟨⟨h1, hj⟩, rfl⟩
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
  · intro i hi
    exact mem_range.2 (mem_filter.1 hi).2.2

/-! ### Clocks -/

/-- **THEOREM** (the clock at a place). A clock that sends a signal from old cell `j` to old cell
`j + 1` and back needs at least `1 + g j` steps each way, and that many suffice: its period is
`2 (1 + g j)` steps of the signal. -/
theorem clock_period (j : ℕ) :
    IsLeast {n : ℕ | Reach (pos g j) (pos g (j + 1)) n} (1 + g j) ∧
      IsLeast {n : ℕ | Reach (pos g (j + 1)) (pos g j) n} (1 + g j) := by
  have e1 : ((pos g (j + 1) : ℤ) - pos g j).natAbs = 1 + g j := by rw [pos_succ]; push_cast; omega
  have e2 : ((pos g j : ℤ) - pos g (j + 1)).natAbs = 1 + g j := by rw [pos_succ]; push_cast; omega
  have h1 := steps_isLeast (pos g j : ℤ) (pos g (j + 1))
  have h2 := steps_isLeast (pos g (j + 1) : ℤ) (pos g j)
  rw [e1] at h1; rw [e2] at h2
  exact ⟨h1, h2⟩

/-- **THEOREM** (clock rates depend on what was absorbed). Of two such clocks, the one at old link
`j` has the longer period (`clock_period`) exactly when more registrations were absorbed at `j`
than at `j'`. COMPARISON (standard
general relativity, not used): gravitational time dilation. -/
theorem clock_slower_iff (j j' : ℕ) : 2 * (1 + g j') < 2 * (1 + g j) ↔ g j' < g j := by omega

/-- **THEOREM**. In the same number of signal steps a clock where nothing was absorbed completes at
least as many round trips as a clock at any other place. -/
theorem clock_ticks_le (j : ℕ) (n : ℕ) : n / (2 * (1 + g j)) ≤ n / (2 * (1 + 0)) :=
  Nat.div_le_div_left (by omega) (by omega)

/-- **THEOREM** (in `1 + 1` a cut is one cell). Every cut of a chain of any length `T` holds one
cell. Absorption lengthens the chain and never changes a cut. -/
theorem chain_cut_card {T : ℕ} (j : Fin T) : (RecordGeometry.cut (e := 0) j).card = 1 := by
  rw [RecordGeometry.card_cut, pow_zero]

end Chain

/-! ## §2 Slabs -/

section Slab

variable (g : ℕ → ℕ) {e T : ℕ}

/-- **The cells inserted in a slab grown by whole layers**: `g j` layers of `T^e` cells each after
old axis position `j`; between old positions `a` and `b`. -/
def layerCells (a b : ℕ) : Finset (ℕ × (Fin e → Fin T)) := newCells g a b ×ˢ univ

/-- **THEOREM** (a layer absorbs one registration per cell). A slab of transverse size `T^e` grown
by whole layers between old positions `a ≤ b` has `(Σ_{a ≤ i < b} g i) · T^e` inserted cells, one
per absorbed registration. -/
theorem card_layerCells {a b : ℕ} (h : a ≤ b) :
    (layerCells (e := e) (T := T) g a b).card = (∑ i ∈ Ico a b, g i) * T ^ e := by
  rw [layerCells, card_product, card_newCells g h, card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]

/-- A signal in the slab can go from site `x` to site `y` in exactly `n` steps, moving at most one
cell per step along the axis (transverse moves unrestricted, as in `RecordGeometry.UnitSpeed`). -/
def SlabReach (x y : RecordGeometry.Site e T) (n : ℕ) : Prop :=
  ∃ p : ℕ → RecordGeometry.Site e T, RecordGeometry.UnitSpeed p ∧ p 0 = x ∧ p n = y

/-- **THEOREM** (uniform growth delays every transverse position alike). In a slab grown by whole
layers, for every transverse position `y`, the least number of steps from old axis position `a` to
old axis position `b ≥ a` is `(b − a) + Σ_{a ≤ i < b} g i`. -/
theorem slab_steps {a b : ℕ} (h : a ≤ b) (y : Fin e → Fin T) :
    IsLeast {n : ℕ | SlabReach ((pos g a : ℤ), y) ((pos g b : ℤ), y) n}
      ((b - a) + ∑ i ∈ Ico a b, g i) := by
  obtain ⟨⟨p, hp, h0, hn⟩, hl⟩ := chain_steps g h
  refine ⟨⟨fun s => (p s, y), fun s => hp s, by simp [h0], by simp [hn]⟩, ?_⟩
  rintro n ⟨q, hq, h0', hn'⟩
  exact hl ⟨fun s => (q s).1, fun s => hq s, by simp [h0'], by simp [hn']⟩

/-- A site is reached by step `s`: some unit-speed signal gets there in at most `s` steps. -/
def SlabReachedBy (x y : RecordGeometry.Site e T) (s : ℕ) : Prop := ∃ n ≤ s, SlabReach x y n

/-- **THEOREM** (uniform growth never focuses). The bundle of axis paths from the cut at old
position `a` reaches the cut at old position `b` at every transverse position by step `s` exactly
when `s ≥ (b − a) + Σ g`: at every step it has reached all `T^e` cells of the far cut or none. -/
theorem slab_reached_iff {a b : ℕ} (h : a ≤ b) (y : Fin e → Fin T) (s : ℕ) :
    SlabReachedBy ((pos g a : ℤ), y) ((pos g b : ℤ), y) s ↔ (b - a) + ∑ i ∈ Ico a b, g i ≤ s := by
  constructor
  · rintro ⟨n, hn, hr⟩
    exact ((slab_steps g h y).2 hr).trans hn
  · intro hs
    exact ⟨_, hs, (slab_steps g h y).1⟩

open Classical in
/-- **THEOREM** (the far cut reached by the bundle, counted). The number of far-cut cells reached
by step `s` is `T^e` if `s ≥ (b − a) + Σ g` and `0` otherwise. -/
theorem slab_reached_card {a b : ℕ} (h : a ≤ b) (s : ℕ) :
    (univ.filter fun y : Fin e → Fin T => SlabReachedBy ((pos g a : ℤ), y) ((pos g b : ℤ), y) s).card
      = if (b - a) + ∑ i ∈ Ico a b, g i ≤ s then T ^ e else 0 := by
  simp only [slab_reached_iff g h]
  split_ifs with hs <;> simp [hs]

/-- **THEOREM** (a cut normal to the growth keeps its cells). The cut of the grown slab at an old
axis position holds `T^e` cells whatever was absorbed. -/
theorem normal_cut_card (j : ℕ) :
    (({pos g j} : Finset ℕ) ×ˢ (univ : Finset (Fin e → Fin T))).card = T ^ e := by
  simp

/-- **THEOREM** (a cut containing the growth direction gains what is absorbed on it). Let the
transverse cells be `Fin (e + 1) → Fin T` and take the cut at transverse coordinate `c` along
transverse axis `0`, over old axis positions `[0, n)`. In the grown slab it holds
`pos g n · T^e` cells, in the slab with nothing inserted `n · T^e`; it gains
`(Σ_{i < n} g i) · T^e` cells, which is exactly the number of inserted cells lying on it. -/
theorem parallel_cut_gain (n : ℕ) (c : Fin T) :
    ((range (pos g n)) ×ˢ RecordGeometry.cut (e := e) c).card =
        (range n ×ˢ RecordGeometry.cut (e := e) c).card + (∑ i ∈ range n, g i) * T ^ e ∧
      ((newCells g 0 n) ×ˢ RecordGeometry.cut (e := e) c).card = (∑ i ∈ range n, g i) * T ^ e := by
  have hn := card_newCells g (Nat.zero_le n)
  rw [Nat.Ico_zero_eq_range] at hn
  simp only [card_product, card_range, RecordGeometry.card_cut, hn]
  simp only [pos, and_true]; ring

/-! ### Growth that varies across the slab: a bundle of fibres -/

variable {Y : Type*} [Fintype Y]

/-- **THEOREM** (a fibre's crossing time). Fibre `z` is a chain of `L` old links with `gz i` cells
inserted after old cell `i`; its two ends are at least, and at most, `L + Σ_{i < L} gz i` steps
apart. -/
theorem fibre_steps (gz : ℕ → ℕ) (L : ℕ) :
    IsLeast {n : ℕ | Reach (pos gz 0) (pos gz L) n} (L + ∑ i ∈ range L, gz i) := by
  have := chain_steps gz (Nat.zero_le L)
  simpa [Nat.Ico_zero_eq_range] using this

variable (L : ℕ) (gY : Y → ℕ)

open Classical in
/-- **The far-cut cells the bundle reaches by step `s`**: each transverse cell `z` carries a fibre
of `L + gY z` steps (`fibre_steps`, with `gY z = Σ_i gz i` the registrations absorbed on fibre
`z`), and the bundle's signals move along their own fibres. -/
noncomputable def reached (s : ℕ) : Finset Y := univ.filter fun z => L + gY z ≤ s

open Classical in
/-- **THEOREM** (what the bundle reaches). After `L + m` steps the bundle has reached exactly the
fibres on which at most `m` registrations were absorbed. -/
theorem fibre_reached_card (m : ℕ) :
    (reached L gY (L + m)).card = (univ.filter fun z => gY z ≤ m).card := by
  unfold reached
  congr 1
  apply filter_congr
  intro z _
  omega

open Classical in
/-- **THEOREM** (the shortfall at one step counts fibres). After `L + m` steps the bundle falls
short of the whole far cut by the number of fibres that absorbed more than `m` registrations. -/
theorem shortfall_eq (m : ℕ) :
    Fintype.card Y - (reached L gY (L + m)).card = (univ.filter fun z => m < gY z).card := by
  rw [fibre_reached_card, ← card_compl, compl_filter]
  congr 1
  apply filter_congr
  intro z _
  omega

open Classical in
/-- **THEOREM** (the shortfall summed over the steps is the absorbed count). Summed over the steps
`L, L + 1, …, L + M − 1`, the cells of the far cut not yet reached add up to
`Σ_z min(gY z, M)`; once `M` exceeds every fibre's count, to the number of registrations absorbed,
`Σ_z gY z`, exactly. -/
theorem sum_shortfall (M : ℕ) :
    ∑ m ∈ range M, (univ.filter fun z => m < gY z).card = ∑ z, min (gY z) M := by
  simp only [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_filter, ← card_eq_sum_ones]
  have : (range M).filter (fun m => m < gY z) = range (min (gY z) M) := by
    ext m; simp only [mem_filter, mem_range, lt_min_iff]; tauto
  rw [this, card_range]

open Classical in
theorem sum_shortfall_total {M : ℕ} (hM : ∀ z, gY z ≤ M) :
    ∑ m ∈ range M, (univ.filter fun z => m < gY z).card = ∑ z, gY z := by
  rw [sum_shortfall]
  exact sum_congr rfl fun z _ => min_eq_left (hM z)

open Classical in
/-- **THEOREM** (one step's shortfall is not the absorbed count). At the flat crossing time `L`
the bundle misses the fibres that absorbed anything; that is at most the number absorbed, with
equality exactly when no fibre absorbed more than one registration. -/
theorem shortfall_le_absorbed :
    (univ.filter fun z => 0 < gY z).card ≤ ∑ z, gY z ∧
      ((univ.filter fun z => 0 < gY z).card = ∑ z, gY z ↔ ∀ z, gY z ≤ 1) := by
  have key : ∀ z, (if 0 < gY z then 1 else 0) ≤ gY z := fun z => by split_ifs <;> omega
  have hc : (univ.filter fun z => 0 < gY z).card = ∑ z, (if 0 < gY z then 1 else 0) := by
    rw [card_eq_sum_ones, sum_filter]
  rw [hc]
  refine ⟨sum_le_sum fun z _ => key z, ?_⟩
  constructor
  · intro h z
    have := (sum_eq_sum_iff_of_le fun z _ => key z).1 h z (mem_univ z)
    split_ifs at this <;> omega
  · intro h
    exact sum_congr rfl fun z _ => by have := h z; split_ifs <;> omega

/-- **The cost of a crossing route**: from transverse cell `y` on the near cut, move across the
near cut to fibre `z` (`dY y z` steps), cross the slab along fibre `z` (`L + gY z` steps), and
move across the far cut to `y'`. -/
def routeCost (dY : Y → Y → ℕ) (y y' z : Y) : ℕ := dY y z + (L + gY z) + dY z y'

omit [Fintype Y] in
/-- **THEOREM** (when the straight fibre is a shortest crossing). With `dY y y = 0`, the route
along fibre `y` itself is a least-cost route from `y` to `y` exactly when no fibre `z` is shorter
than `y`'s by more than the detour `dY y z + dY z y`. -/
theorem straight_least_iff (dY : Y → Y → ℕ) (y : Y) (hy : dY y y = 0) :
    (∀ z, routeCost L gY dY y y y ≤ routeCost L gY dY y y z) ↔
      ∀ z, gY y ≤ dY y z + gY z + dY z y := by
  unfold routeCost
  rw [hy]
  refine forall_congr' fun z => ?_
  omega

omit [Fintype Y] in
/-- **THEOREM** (shortest paths go round what absorbed much). If fibre `y` absorbed more than fibre
`z` plus the detour to `z` and back, the straight crossing along `y` is not a shortest one: the
route through `z` is strictly shorter. COMPARISON (standard general relativity, not used): in
Fermat's principle for a gravitational lens, the least-time ray between two points does not run
straight through the mass once the delay there exceeds the geometric detour. -/
theorem deflected (dY : Y → Y → ℕ) {y z : Y} (hy : dY y y = 0)
    (h : dY y z + gY z + dY z y < gY y) : routeCost L gY dY y y z < routeCost L gY dY y y y := by
  unfold routeCost; rw [hy]; omega

end Slab

/-! ## §3 On the horizon -/

section Horizon

open HorizonPencil Jacobson Matrix

variable {d : ℕ} {H : HorizonGeometry d} {ι : Type*}

/-- **The growing record on a horizon's pencils.** For each generator `k`: the cells the pencil's
cut holds at the start of its interval, and the registrations absorbed on it over the interval,
no more than the pencil's arrivals. -/
structure GrowingCut (L : LostRegistrars H ι) where
  start : (Fin d → ℝ) → ℕ
  absorbed : (Fin d → ℝ) → ℕ
  absorbed_le : ∀ k, absorbed k ≤ L.arrivals k

namespace GrowingCut

variable {L : LostRegistrars H ι} (G : GrowingCut L)

/-- **The growth rule** (the model's rule, a definition): at the end of the interval the cut holds
its cells at the start plus one new cell per absorbed registration. Unabsorbed arrivals add
nothing. -/
def stop (k : Fin d → ℝ) : ℕ := G.start k + G.absorbed k

/-- The cells the cut gains over the pencil's interval. -/
def gain (k : Fin d → ℝ) : ℕ := G.stop k - G.start k

/-- **THEOREM** (the cut gains what it absorbs, exactly). By the growth rule. -/
theorem gain_eq (k : Fin d → ℝ) : G.gain k = G.absorbed k := by simp [gain, stop]

/-- The arrivals that cross the pencil unabsorbed. -/
noncomputable def unabsorbed (k : Fin d → ℝ) : ℕ := L.arrivals k - G.absorbed k

/-- **THEOREM**. Cells gained plus unabsorbed arrivals are the arrivals. -/
theorem gain_add_unabsorbed (k : Fin d → ℝ) : G.gain k + G.unabsorbed k = L.arrivals k := by
  rw [gain_eq, unabsorbed]; have := G.absorbed_le k; omega

/-- Every arrival on every null pencil is absorbed. -/
def AllAbsorbed : Prop := ∀ k, IsNull k → G.absorbed k = L.arrivals k

/-- **NAMED HYPOTHESIS** (light reaching the record is absorbed, up to a bounded number per ray).
Along every null ray the arrivals that cross unabsorbed are bounded. A reading of premise 15
("at that point it tends to be absorbed by matter"). -/
def BoundedUnabsorbed : Prop :=
  ∀ k, IsNull k → ∃ B : ℝ, ∀ t : ℝ, t ≠ 0 → (G.unabsorbed (t • k) : ℝ) ≤ B

/-- **THEOREM**. If every arrival is absorbed, the unabsorbed arrivals are bounded (by zero). -/
theorem AllAbsorbed.bounded {G : GrowingCut L} (h : G.AllAbsorbed) : G.BoundedUnabsorbed :=
  fun k hk => ⟨0, fun t ht => by
    rw [unabsorbed, h _ (deltaA_smul H hk ht).1, Nat.sub_self]; simp⟩

/-- **CONSTRUCTION**. The growing record that absorbs every arrival, from any starting count. -/
noncomputable def ofArrivals (L : LostRegistrars H ι) (s : (Fin d → ℝ) → ℕ) : GrowingCut L :=
  ⟨s, L.arrivals, fun _ => le_rfl⟩

theorem ofArrivals_allAbsorbed (L : LostRegistrars H ι) (s : (Fin d → ℝ) → ℕ) :
    (ofArrivals L s).AllAbsorbed := fun _ _ => rfl

end GrowingCut

/-- **The count's quadratic form**: `(2π c / ħ ln 2) k·T k`. -/
noncomputable def countForm (H : HorizonGeometry d) (k : Fin d → ℝ) : ℝ :=
  2 * Real.pi * H.c / (H.ħ * Real.log 2) * (k ⬝ᵥ (H.T *ᵥ k))

/-- **THEOREM** (the heat law as a count). With reversible emitters and the flux identification,
the bits lost across a null pencil are `countForm H k`. -/
theorem bits_eq_countForm (L : LostRegistrars H ι) (hR : L.Reversible) {k : Fin d → ℝ}
    (hk : IsNull k) : L.bits k = countForm H k := by
  have h := L.heat_law hR k hk
  rw [H.heat_flux k hk, H.unruh_temp] at h
  have hħ := H.ħ_pos; have hκ := H.κ_pos; have hl := Real.log_pos one_lt_two
  have hπ := Real.pi_pos
  unfold countForm
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  field_simp at h
  linarith

variable {L : LostRegistrars H ι}

/-- **THEOREM** (the discrete focusing law). With reversible emitters, the flux identification and
every arrival absorbed, the cells the record's cut gains on every null pencil are within less than
one cell of `(2π c / ħ ln 2) k·T k`. COMPARISON (standard general relativity, not used): the
Raychaudhuri focusing `δA = c k·R k` with `R(k, k) = (2π / ħ σ ln 2) T(k, k)` at `σ = 1`. -/
theorem count_focusing (hR : L.Reversible) (G : GrowingCut L) (hA : G.AllAbsorbed) {k : Fin d → ℝ}
    (hk : IsNull k) : |(G.gain k : ℝ) - countForm H k| < 1 := by
  rw [G.gain_eq, hA k hk, ← bits_eq_countForm L hR hk, abs_sub_comm]
  exact L.arrivals_sub_lt k

/-- **THEOREM** (the count is near its form along every ray). With reversible emitters, the flux
identification and boundedly many unabsorbed arrivals along every null ray, the count gain and
`countForm` differ by a bounded number along every null ray. -/
theorem count_form_near (hR : L.Reversible) (G : GrowingCut L) (hU : G.BoundedUnabsorbed)
    {k : Fin d → ℝ} (hk : IsNull k) :
    ∃ B : ℝ, ∀ t : ℝ, t ≠ 0 → |(G.gain (t • k) : ℝ) - countForm H (t • k)| ≤ B := by
  obtain ⟨B, hB⟩ := hU k hk
  refine ⟨B + 1, fun t ht => ?_⟩
  have htk := (deltaA_smul H hk ht).1
  have h1 := L.arrivals_sub_lt (t • k)
  rw [bits_eq_countForm L hR htk] at h1
  have h2 := hB t ht
  have h3 : (G.gain (t • k) : ℝ) = L.arrivals (t • k) - G.unabsorbed (t • k) := by
    have := G.gain_add_unabsorbed (t • k)
    rw [← this]; push_cast; ring
  rw [h3]
  have h0 : (0 : ℝ) ≤ G.unabsorbed (t • k) := Nat.cast_nonneg _
  rw [abs_lt] at h1
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2]

/-- **THEOREM** (the count fixes its form on the cone). Under the hypotheses of `count_form_near`,
every function quadratic along null rays and within a bounded distance of the count gain along
every null ray is `countForm` on the null cone. -/
theorem count_form_unique (hR : L.Reversible) (G : GrowingCut L) (hU : G.BoundedUnabsorbed)
    (f : (Fin d → ℝ) → ℝ) (hf : ∀ k, IsNull k → ∀ t : ℝ, t ≠ 0 → f (t • k) = t ^ 2 * f k)
    (hb : ∀ k, IsNull k → ∃ B : ℝ, ∀ t : ℝ, t ≠ 0 → |f (t • k) - G.gain (t • k)| ≤ B) :
    ∀ k, IsNull k → f k = countForm H k := by
  have hq : ∀ k, IsNull k → ∀ t : ℝ, t ≠ 0 → (f (t • k) - L.bits (t • k)) =
      t ^ 2 * (f k - L.bits k) := fun k hk t ht => by
    rw [hf k hk t ht, L.bits_smul hR hk ht]; ring
  have h0 := quadratic_bounded_vanish (fun k => f k - L.bits k) hq (fun k hk => by
    obtain ⟨B1, hB1⟩ := hb k hk
    obtain ⟨B2, hB2⟩ := count_form_near hR G hU hk
    refine ⟨B1 + B2, fun t ht => ?_⟩
    have htk := (deltaA_smul H hk ht).1
    have e := bits_eq_countForm L hR htk
    have h1 := hB1 t ht
    have h2 := hB2 t ht
    show |f (t • k) - L.bits (t • k)| ≤ B1 + B2
    rw [e]
    calc |f (t • k) - countForm H (t • k)|
        = |(f (t • k) - G.gain (t • k)) + ((G.gain (t • k) : ℝ) - countForm H (t • k))| := by ring_nf
      _ ≤ |f (t • k) - G.gain (t • k)| + |(G.gain (t • k) : ℝ) - countForm H (t • k)| :=
          abs_add_le _ _
      _ ≤ B1 + B2 := add_le_add h1 h2)
  intro k hk
  have := h0 k hk
  rw [← bits_eq_countForm L hR hk]
  linarith

/-! ### The count as the cross-section's area -/

/-- **THEOREM** (obstruction: the exact count is not the theorems' area). If a `CrossSection` gains
exactly the record's count on every null generator, then `δA = 0` and nothing is absorbed on every
null generator. -/
theorem exact_count_vanish (G : GrowingCut L) (C : CrossSection H)
    (hC : ∀ k, IsNull k → C.gained k = G.gain k) :
    ∀ k, IsNull k → H.deltaA k = 0 ∧ G.absorbed k = 0 := by
  have h := cellsExact_vanish C (cells := G.absorbed) fun k hk => by rw [hC k hk, G.gain_eq]
  intro k hk
  refine ⟨(h k hk).1, ?_⟩
  have h2 := (h k hk).2
  rw [hC k hk, G.gain_eq] at h2
  exact_mod_cast h2

/-- **THEOREM** (one registrar per cell: `σ = 1`). A lattice cross-section with cells of unit side
has `σ = 1`, and its gain is the change in its count of sites. -/
theorem unit_lattice_sigma (sites : (Fin d → ℝ) → ℝ → ℕ) (start stop : (Fin d → ℝ) → ℝ)
    (hA : ∀ k, IsNull k →
      (1 : ℝ) ^ 2 * (sites k (stop k) : ℝ) - 1 ^ 2 * (sites k (start k) : ℝ) = H.deltaA k)
    (k : Fin d → ℝ) :
    (CrossSection.lattice (H := H) one_pos sites start stop hA).σ = 1 ∧
      (CrossSection.lattice (H := H) one_pos sites start stop hA).gained k =
        (sites k (stop k) : ℝ) - sites k (start k) :=
  ⟨by simp [CrossSection.lattice], CrossSection.lattice_gained _ _ _ _ _ _⟩

/-- **THEOREM** (the record's cut as a unit lattice exists only where nothing focuses). A unit
lattice cross-section whose sites at the ends of each null pencil are the growing record's counts
forces `δA = 0` and no absorption on the cone. -/
theorem count_lattice_vanish (G : GrowingCut L) (sites : (Fin d → ℝ) → ℝ → ℕ)
    (start stop : (Fin d → ℝ) → ℝ)
    (hA : ∀ k, IsNull k →
      (1 : ℝ) ^ 2 * (sites k (stop k) : ℝ) - 1 ^ 2 * (sites k (start k) : ℝ) = H.deltaA k)
    (hs : ∀ k, IsNull k → sites k (start k) = G.start k ∧ sites k (stop k) = G.stop k) :
    ∀ k, IsNull k → H.deltaA k = 0 ∧ G.absorbed k = 0 :=
  exact_count_vanish G (CrossSection.lattice (H := H) one_pos sites start stop hA) fun k hk => by
    rw [CrossSection.lattice_gained, (hs k hk).1, (hs k hk).2, GrowingCut.gain, GrowingCut.stop,
      Nat.add_sub_cancel_left]
    push_cast; ring

/-- **THEOREM** (the area is the count exactly when the balance holds). With reversible emitters and
boundedly many unabsorbed arrivals along every null ray: the registrars gained and the cells the
growing record's cut gains stay within a bounded number of each other exactly when the balance
holds. -/
theorem area_is_count_iff_balance (hR : L.Reversible) (G : GrowingCut L)
    (hU : G.BoundedUnabsorbed) (C : CrossSection H) :
    (∀ k, IsNull k → ∃ B : ℝ, ∀ t : ℝ, t ≠ 0 → |C.gained (t • k) - G.gain (t • k)| ≤ B) ↔
      RegistrationBalance L C := by
  constructor
  · intro h k hk
    rw [count_form_unique hR G hU C.gained (fun k hk t ht => C.gained_smul hk ht) h k hk,
      bits_eq_countForm L hR hk]
  · intro hB k hk
    obtain ⟨B, hB'⟩ := count_form_near hR G hU hk
    refine ⟨B, fun t ht => ?_⟩
    have htk := (deltaA_smul H hk ht).1
    rw [← hB _ htk, bits_eq_countForm L hR htk, abs_sub_comm]
    exact hB' t ht

/-- `C` with every registrar counted `r` times: density `r σ`, same area. -/
noncomputable def scaleCross (C : CrossSection H) {r : ℝ} (hr : 0 < r) : CrossSection H where
  σ := r * C.σ
  σ_pos := mul_pos hr C.σ_pos
  start := C.start
  stop := C.stop
  area := C.area
  held k s := r * C.held k s
  density k s := by rw [C.density]; ring
  area_change := C.area_change

theorem scaleCross_gained (C : CrossSection H) {r : ℝ} (hr : 0 < r) (k : Fin d → ℝ) :
    (scaleCross C hr).gained k = r * C.gained k := by
  simp only [CrossSection.gained, scaleCross]; ring

/-- **THEOREM** (the growth rule alone does not give the balance). For every `d ≥ 3` some reversible
emitters with positive bits, some cross-section and a growing record that absorbs every arrival fail
the balance: the rule is about the record only and carries no geometry. -/
theorem growth_rule_not_balance (hd : 3 ≤ d) :
    ∃ (H : HorizonGeometry d) (L : LostRegistrars H Unit) (C : CrossSection H) (G : GrowingCut L),
      L.Reversible ∧ G.AllAbsorbed ∧ (∀ k, IsNull k → 0 < L.bits k) ∧ ¬ RegistrationBalance L C := by
  obtain ⟨F, L, C, -, -, -, -, hR, -, -, hB, hpos, -⟩ := capstone_inhabited hd
  refine ⟨F.horizon (), L (), scaleCross (C ()) two_pos, GrowingCut.ofArrivals (L ()) fun _ => 0,
    hR (), GrowingCut.ofArrivals_allAbsorbed _ _, hpos (), fun h => ?_⟩
  have hk := isNull_time_add_space hd ⟨1, by omega⟩ (by simp) 1 (by norm_num)
  have h1 := h _ hk
  rw [scaleCross_gained, ← hB () _ hk] at h1
  have := hpos () _ hk
  linarith

/-! ### Premise 13 and the rule -/

/-- **THEOREM** (fewer new cells than absorbed registrations is paid for). A record that writes
`J` absorbed fair ticks into `N` new cells exports no heat exactly when `J ≤ N`: least forced heat
(form H, D⁹) excludes fewer than one new cell per absorbed registration. It does not exclude more:
spare cells also cost nothing (`tick_mergeFree`). -/
theorem growth_heat_zero_iff {M₀ : Type} [Fintype M₀] [DecidableEq M₀] (N : ℕ)
    (μ₀ : Landauer.ProbDist M₀) (bath : Landauer.ThermalBath) (J : ℕ) :
    (tickRecord N μ₀ bath).heat 0 J = 0 ↔ J ≤ N := by
  rw [tick_heat]
  have hk := bath.kT_pos
  have hl := Real.log_pos one_lt_two
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h hk.ne'
    · rcases mul_eq_zero.1 h with h | h
      · have : J - min J N = 0 := by exact_mod_cast h
        omega
      · exact absurd h hl.ne'
  · intro h
    rw [min_eq_left h, Nat.sub_self]; simp

end Horizon

end Unification.RegistrationCore.GrowingRecord

#print axioms Unification.RegistrationCore.GrowingRecord.pos_zero
#print axioms Unification.RegistrationCore.GrowingRecord.pos_succ
#print axioms Unification.RegistrationCore.GrowingRecord.pos_flat
#print axioms Unification.RegistrationCore.GrowingRecord.pos_strictMono
#print axioms Unification.RegistrationCore.GrowingRecord.pos_sub
#print axioms Unification.RegistrationCore.GrowingRecord.card_newCells
#print axioms Unification.RegistrationCore.GrowingRecord.UnitSpeed.dist_le
#print axioms Unification.RegistrationCore.GrowingRecord.straight_unitSpeed
#print axioms Unification.RegistrationCore.GrowingRecord.straight_zero
#print axioms Unification.RegistrationCore.GrowingRecord.straight_arrives
#print axioms Unification.RegistrationCore.GrowingRecord.steps_isLeast
#print axioms Unification.RegistrationCore.GrowingRecord.chain_steps
#print axioms Unification.RegistrationCore.GrowingRecord.delay_eq_inserted
#print axioms Unification.RegistrationCore.GrowingRecord.growth_insert_unabsorbed
#print axioms Unification.RegistrationCore.GrowingRecord.growth_insert_absorbed
#print axioms Unification.RegistrationCore.GrowingRecord.sum_growth
#print axioms Unification.RegistrationCore.GrowingRecord.clock_period
#print axioms Unification.RegistrationCore.GrowingRecord.clock_slower_iff
#print axioms Unification.RegistrationCore.GrowingRecord.clock_ticks_le
#print axioms Unification.RegistrationCore.GrowingRecord.chain_cut_card
#print axioms Unification.RegistrationCore.GrowingRecord.card_layerCells
#print axioms Unification.RegistrationCore.GrowingRecord.slab_steps
#print axioms Unification.RegistrationCore.GrowingRecord.slab_reached_iff
#print axioms Unification.RegistrationCore.GrowingRecord.slab_reached_card
#print axioms Unification.RegistrationCore.GrowingRecord.normal_cut_card
#print axioms Unification.RegistrationCore.GrowingRecord.parallel_cut_gain
#print axioms Unification.RegistrationCore.GrowingRecord.fibre_steps
#print axioms Unification.RegistrationCore.GrowingRecord.fibre_reached_card
#print axioms Unification.RegistrationCore.GrowingRecord.shortfall_eq
#print axioms Unification.RegistrationCore.GrowingRecord.sum_shortfall
#print axioms Unification.RegistrationCore.GrowingRecord.sum_shortfall_total
#print axioms Unification.RegistrationCore.GrowingRecord.shortfall_le_absorbed
#print axioms Unification.RegistrationCore.GrowingRecord.straight_least_iff
#print axioms Unification.RegistrationCore.GrowingRecord.deflected
#print axioms Unification.RegistrationCore.GrowingRecord.GrowingCut.gain_eq
#print axioms Unification.RegistrationCore.GrowingRecord.GrowingCut.gain_add_unabsorbed
#print axioms Unification.RegistrationCore.GrowingRecord.GrowingCut.AllAbsorbed.bounded
#print axioms Unification.RegistrationCore.GrowingRecord.GrowingCut.ofArrivals_allAbsorbed
#print axioms Unification.RegistrationCore.GrowingRecord.bits_eq_countForm
#print axioms Unification.RegistrationCore.GrowingRecord.count_focusing
#print axioms Unification.RegistrationCore.GrowingRecord.count_form_near
#print axioms Unification.RegistrationCore.GrowingRecord.count_form_unique
#print axioms Unification.RegistrationCore.GrowingRecord.exact_count_vanish
#print axioms Unification.RegistrationCore.GrowingRecord.unit_lattice_sigma
#print axioms Unification.RegistrationCore.GrowingRecord.count_lattice_vanish
#print axioms Unification.RegistrationCore.GrowingRecord.scaleCross_gained
#print axioms Unification.RegistrationCore.GrowingRecord.growth_heat_zero_iff
