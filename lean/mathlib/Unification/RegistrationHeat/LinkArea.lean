import Unification.RegistrationHeat.BoundaryRecord

/-!
# Area as a count of exchange links, and what is left of the balance

Premise 18: a horizon measures the exchange, and the measurement is an area. Here the area of a
surface is the number of exchange links through it, times one conversion constant `a`, the area
per link (`σ = 1/a` registrations per unit area). No side length is given to a registration.
On each pencil of a local horizon the cross-section holds a boundary record (`BoundaryRecord`):
its links at the start, plus one link per unit that crossed one-way over the pencil's interval.

**§1 The boundary record on the pencils.** `BoundaryPencils L`: on each generator, `start k`
links, `crossed k` units, and the record at the end as a storage graph on the entries
`Fin (start k) ⊕ Fin (crossed k)` (this type is `EntryPerBit`) with **NAMED HYPOTHESIS**
`NoInterior`. THEOREM `linkGain_eq`: the links gained over the pencil are the units crossed.

**§2 The three remaining statements, each named.**
* (ii) `CrossedAreLost`: on every null generator the units that cross are the pencil's lost
  registrations, `L.arrivals` (their heat is `δQ` by `flux_is_lost_heat` with reversible emitters;
  section N: this is the saturated budget, `EnergyIsTickCost`).
* (iii) `LinkMetric B a`: on every null generator the area change of the horizon geometry,
  `δA = c k·R k` (Raychaudhuri for the metric whose Ricci tensor is `R`), equals `a ×` the links
  gained, to within one link's area. Read with step 3 (`AreaMetric`): the metric is the one whose
  areas count exchange links, and `δA` is that metric's focusing.
* `linkCross B a`: the `CrossSection` whose area is the metric area (`density`: `σ = 1/a`).

**§3 What follows.** THEOREMS:
* `cells_of_linkMetric`: `LinkMetric` ⇒ `CellsAreRegistrars (linkCross) linkGain`.
* `cells_arrivals_of_linkMetric`, `balance_of_linkMetric`, `areaIsCount_of_linkMetric`: with (ii),
  `CellsAreRegistrars (linkCross) L.arrivals`, the balance, and `AreaIsCount` for the growing
  record that absorbs every arrival.
* `linkMetric_iff_balance`: given (ii) and reversible emitters, `LinkMetric` ⇔ the balance. The
  balance is not derived; it is moved into `LinkMetric`.
* `einstein_of_boundary_record`: Einstein's equation, coupling `2π a/(ħ ln 2)`, from (ii), (iii)
  and `NoInterior`, through `einstein_of_arrival_cells`.
* `linkMetric_not_balance`, `crossed_not_balance` (machine-checked witnesses, `d ≥ 3`, positive
  bits): (iii) with `NoInterior` holds and the balance fails; (ii) with `NoInterior` holds and the
  balance fails. Each of (ii), (iii) is strictly weaker than the balance; together they give it.

**§4 Which cuts.**
* (a) Cut-relative. `boundary_inhabited`: at every point and every null direction at once,
  `NoInterior`, (ii) and (iii) hold together on the existing witness, with positive bits.
  `exact_linkMetric_vanish`: an exact `δA = a × links gained` on every null generator forces
  `δA = 0` (whole links cannot be an exact quadratic); the bounded mismatch of (iii) is what avoids
  the whole-emitter obstruction, as in D¹².
* (b) One event horizon. `first_law_links`: link gain = bits and `δQ = T ln 2 · bits` give
  `a · gain = a · δQ/(T ln 2)`. COMPARISON (standard): `dM = (κ/8πG) dA` with `T = ħκ/2π` gives
  `dA = 4 G ħ dM / T` (`standard_first_law_area`); the two agree for every `δQ` exactly when
  `a = 4 ln 2 · ħ G` (`area_per_link_iff`), the value `1/σ` of D¹⁵'s `σ` with
  `G = 1/(4 ħ σ ln 2)` (`area_per_link_sigma`).
-/

namespace Unification.RegistrationCore.LinkArea

open HorizonPencil Jacobson BoundaryRecord GrowingRecord

noncomputable section

variable {d : ℕ} {H : HorizonGeometry d} {ι : Type*}

/-! ## §1 The boundary record on the pencils -/

/-- **The boundary record on a horizon's pencils.** For each generator `k`: the links the
pencil's cross-section holds at the start, the units of content that cross it one-way over the
interval, and the record at the end as an exchange graph whose entries are the starting ones and
one per unit crossed (`EntryPerBit`, built into the entry type), on outside modes `O`, with
**NAMED HYPOTHESIS** `noInterior`. -/
structure BoundaryPencils (L : LostRegistrars H ι) where
  start : (Fin d → ℝ) → ℕ
  crossed : (Fin d → ℝ) → ℕ
  O : Type
  storage : ∀ k, Storage (Fin (start k) ⊕ Fin (crossed k)) O
  /-- **NAMED HYPOTHESIS** (`NoInterior`). -/
  noInterior : ∀ k, (storage k).NoInterior

namespace BoundaryPencils

variable {L : LostRegistrars H ι} (B : BoundaryPencils L)

/-- Links held at the end of the pencil of `k`. -/
def linksStop (k : Fin d → ℝ) : ℕ := (B.storage k).links

/-- Links gained over the pencil of `k`. -/
def linkGain (k : Fin d → ℝ) : ℕ := B.linksStop k - B.start k

/-- **THEOREM** (gain = crossed). The cross-section ends with its starting links plus one per unit
crossed, and gains exactly the units crossed. -/
theorem linksStop_eq (k : Fin d → ℝ) : B.linksStop k = B.start k + B.crossed k := by
  have h := links_eq_start_add_crossed (E₀ := Fin (B.start k) ⊕ Fin 0) (B.storage k)
    (B.noInterior k) (c := fun _ => B.crossed k) (t := 1)
    ⟨(Equiv.sumCongr (Equiv.refl _) (Equiv.uniqueSigma (fun _ : Fin 1 => Fin (B.crossed k))).symm)
      |>.trans (Equiv.sumCongr (Equiv.sumEmpty _ _).symm (Equiv.refl _))⟩
  simpa [linksStop] using h

theorem linkGain_eq (k : Fin d → ℝ) : B.linkGain k = B.crossed k := by
  simp [linkGain, B.linksStop_eq]

/-- **CONSTRUCTION**. The boundary record with given starting links and units crossed: each entry
keeps one link to the single outside mode and none behind. -/
def mk' (L : LostRegistrars H ι) (s c : (Fin d → ℝ) → ℕ) : BoundaryPencils L where
  start := s
  crossed := c
  O := Unit
  storage _ := ⟨fun _ => {()}, fun _ => ∅⟩
  noInterior _ _ := ⟨by simp, rfl⟩

@[simp] theorem mk'_crossed (L : LostRegistrars H ι) (s c : (Fin d → ℝ) → ℕ) :
    (mk' L s c).crossed = c := rfl

end BoundaryPencils

/-! ## §2 The remaining statements -/

/-- **NAMED HYPOTHESIS** (ii) (`CrossedAreLost`): on every null generator the units that cross the
pencil one-way are its lost registrations, the whole ticks of the emitters' lost count. With the
flux identification and reversible emitters their heat is `δQ` (the saturated budget of
section N). -/
def CrossedAreLost {L : LostRegistrars H ι} (B : BoundaryPencils L) : Prop :=
  ∀ k, IsNull k → B.crossed k = L.arrivals k

/-- **NAMED HYPOTHESIS** (iii) (`LinkMetric`): on every null generator the area change of the
horizon geometry, `δA = c k·R k`, is `a ×` the links the cross-section gains, to within one link's
area `a`. Read with `AreaMetric`: the metric is the one whose areas count exchange links, and
`δA` is its focusing along the pencil. -/
def LinkMetric {L : LostRegistrars H ι} (B : BoundaryPencils L) (a : ℝ) : Prop :=
  ∀ k, IsNull k → |H.deltaA k - a * B.linkGain k| < a

/-- **The cross-section of the link area.** Labels `0` to `1` along the pencil; the area is the
metric area, `a ×` the starting links at label `0` and that plus `δA` at label `1`; registrations
at `σ = 1/a` per unit area. Only `δA` enters; the links enter through `LinkMetric`. -/
def linkCross {L : LostRegistrars H ι} (B : BoundaryPencils L) {a : ℝ} (ha : 0 < a) :
    CrossSection H where
  σ := 1 / a
  σ_pos := by positivity
  start _ := 0
  stop _ := 1
  area k s := a * B.start k + s * H.deltaA k
  held k s := 1 / a * (a * B.start k + s * H.deltaA k)
  density _ _ := rfl
  area_change k _ := by ring

theorem linkCross_gained {L : LostRegistrars H ι} (B : BoundaryPencils L) {a : ℝ} (ha : 0 < a)
    (k : Fin d → ℝ) : (linkCross B ha).gained k = H.deltaA k / a := by
  simp only [CrossSection.gained, linkCross]; field_simp; ring

/-! ## §3 What follows -/

/-- **THEOREM**. `LinkMetric` is `CellsAreRegistrars` for the link cross-section with the links
gained as the cells. -/
theorem cells_of_linkMetric {L : LostRegistrars H ι} (B : BoundaryPencils L) {a : ℝ} (ha : 0 < a)
    (hM : LinkMetric B a) : CellsAreRegistrars (linkCross B ha) B.linkGain := by
  intro k hk
  rw [linkCross_gained]
  have h := hM k hk
  have : H.deltaA k / a - B.linkGain k = (H.deltaA k - a * B.linkGain k) / a := by
    field_simp
  rw [this, abs_div, abs_of_pos ha, div_lt_one ha]
  exact h

/-- **THEOREM**. With (ii), the link cross-section gains the pencil's arrivals to within one
registration. -/
theorem cells_arrivals_of_linkMetric {L : LostRegistrars H ι} (B : BoundaryPencils L) {a : ℝ}
    (ha : 0 < a) (hX : CrossedAreLost B) (hM : LinkMetric B a) :
    CellsAreRegistrars (linkCross B ha) L.arrivals := fun k hk => by
  have h := cells_of_linkMetric B ha hM k hk
  rwa [B.linkGain_eq, hX k hk] at h

/-- **THEOREM** (the balance from the boundary record). Reversible emitters, (ii), (iii). -/
theorem balance_of_linkMetric {L : LostRegistrars H ι} (hR : L.Reversible) (B : BoundaryPencils L)
    {a : ℝ} (ha : 0 < a) (hX : CrossedAreLost B) (hM : LinkMetric B a) :
    RegistrationBalance L (linkCross B ha) :=
  balance_of_cells L hR _ (cells_arrivals_of_linkMetric B ha hX hM)

/-- **THEOREM** (`AreaIsCount` for the boundary record). Under (ii) and (iii), the growing record
that absorbs every arrival from the boundary record's starting links has `AreaIsCount` against the
link cross-section. -/
theorem areaIsCount_of_linkMetric {L : LostRegistrars H ι} (B : BoundaryPencils L) {a : ℝ}
    (ha : 0 < a) (hX : CrossedAreLost B) (hM : LinkMetric B a) :
    AreaIsCount (GrowingCut.ofArrivals L B.start) (linkCross B ha) :=
  area_is_count_of_cells _ _ (cells_arrivals_of_linkMetric B ha hX hM)

/-- **THEOREM** (moved, not derived). Given reversible emitters and (ii), `LinkMetric` holds
exactly when the balance does. -/
theorem linkMetric_iff_balance {L : LostRegistrars H ι} (hR : L.Reversible)
    (B : BoundaryPencils L) {a : ℝ} (ha : 0 < a) (hX : CrossedAreLost B) :
    LinkMetric B a ↔ RegistrationBalance L (linkCross B ha) := by
  refine ⟨balance_of_linkMetric hR B ha hX, fun hB k hk => ?_⟩
  have h := cells_of_balance L _ hB k hk
  rw [linkCross_gained, ← hX k hk, ← B.linkGain_eq] at h
  have : H.deltaA k - a * B.linkGain k = a * (H.deltaA k / a - B.linkGain k) := by
    field_simp
  rw [this, abs_mul, abs_of_pos ha]
  nlinarith

/-- **THEOREM** (Einstein's equation from the boundary record). `d ≥ 3`; a region with
`SpacetimeHorizonField`; at every point reversible `LostRegistrars` (named `flux_is_lost_heat`)
and a boundary record on the pencils (named `NoInterior`), with (ii) `CrossedAreLost` and
(iii) `LinkMetric` at one area per link `a`. Then Einstein's equation holds with coupling
`2π/(ħ σ ln 2)`, `σ = 1/a`. -/
theorem einstein_of_boundary_record {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (L : ∀ x, LostRegistrars (F.horizon x) ι) (B : ∀ x, BoundaryPencils (L x)) {a : ℝ}
    (ha : 0 < a) (hR : ∀ x, (L x).Reversible) (hX : ∀ x, CrossedAreLost (B x))
    (hM : ∀ x, LinkMetric (B x) a) :
    ∃ Λ : ℝ, ∀ x : M,
      F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = couplingConstant F.ħ (1 / a * Real.log 2) • F.T x :=
  einstein_of_arrival_cells hd F L (fun x => linkCross (B x) ha) (by positivity) (fun _ => rfl) hR
    fun x => cells_arrivals_of_linkMetric (B x) ha (hX x) (hM x)

/-! ### Each remaining statement is strictly weaker than the balance -/

/-- **THEOREM**. For `d ≥ 3` there is a null vector. -/
theorem exists_null (hd : 3 ≤ d) : ∃ k : Fin d → ℝ, IsNull k :=
  ⟨_, isNull_time_add_space hd ⟨1, by omega⟩ (by simp) 1 (by norm_num)⟩

/-- **THEOREM** ((iii) does not give the balance). For every `d ≥ 3` there are a horizon geometry,
reversible emitters with positive bits on every null generator, and a boundary record (no
interior) satisfying `LinkMetric` for which the balance fails; (ii) then fails too. -/
theorem linkMetric_not_balance (hd : 3 ≤ d) :
    ∃ (H : HorizonGeometry d) (L : LostRegistrars H Unit) (B : BoundaryPencils L) (a : ℝ)
      (ha : 0 < a), L.Reversible ∧ (∀ k, IsNull k → 0 < L.bits k) ∧ LinkMetric B a ∧
        ¬ RegistrationBalance L (linkCross B ha) ∧ ¬ CrossedAreLost B := by
  obtain ⟨F, L, C, σ, hσ, hCσ, hR, hc, -, hpos⟩ := arrival_inhabited hd
  have hB := fun k hk => balance_of_cells (L ()) (hR ()) (C ()) (hc ()) k hk
  -- on null generators `σ δA = bits ≥ 0`
  have hδ : ∀ k, IsNull k → σ * (F.horizon ()).deltaA k = (L ()).bits k := fun k hk => by
    rw [hB k hk, (C ()).gained_eq hk, hCσ]
  let c : (Fin d → ℝ) → ℕ := fun k => ⌊2 * σ * (F.horizon ()).deltaA k⌋₊
  let B := BoundaryPencils.mk' (L ()) (fun _ => 0) c
  have ha : (0 : ℝ) < 1 / (2 * σ) := by positivity
  have hM : LinkMetric B (1 / (2 * σ)) := by
    intro k hk
    rw [B.linkGain_eq]
    have h0 : 0 ≤ 2 * σ * (F.horizon ()).deltaA k := by
      have := (L ()).bits_nonneg k; nlinarith [hδ k hk]
    have hf := Nat.floor_le h0
    have hl := Nat.lt_floor_add_one (2 * σ * (F.horizon ()).deltaA k)
    show |(F.horizon ()).deltaA k - 1 / (2 * σ) * (c k : ℝ)| < 1 / (2 * σ)
    have e : (F.horizon ()).deltaA k - 1 / (2 * σ) * (c k : ℝ) =
        (2 * σ * (F.horizon ()).deltaA k - c k) / (2 * σ) := by field_simp
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * σ), div_lt_div_iff_of_pos_right
      (by positivity), abs_of_nonneg (by linarith)]
    linarith
  have hnot : ¬ RegistrationBalance (L ()) (linkCross B ha) := by
    intro h
    obtain ⟨k, hk⟩ := exists_null hd
    have h1 := h k hk
    rw [linkCross_gained, div_div_eq_mul_div, div_one] at h1
    have := hpos () k hk
    nlinarith [hδ k hk]
  refine ⟨F.horizon (), L (), B, 1 / (2 * σ), ha, hR (), hpos (), hM, hnot, fun hX => hnot
    (balance_of_linkMetric (hR ()) B ha hX hM)⟩

/-- **THEOREM** ((ii) does not give the balance). For every `d ≥ 3` there are a horizon geometry,
reversible emitters with positive bits on every null generator, and a boundary record (no
interior) whose crossed units are the lost registrations, for which the balance fails at some area
per link; `LinkMetric` then fails too. -/
theorem crossed_not_balance (hd : 3 ≤ d) :
    ∃ (H : HorizonGeometry d) (L : LostRegistrars H Unit) (B : BoundaryPencils L) (a : ℝ)
      (ha : 0 < a), L.Reversible ∧ (∀ k, IsNull k → 0 < L.bits k) ∧ CrossedAreLost B ∧
        ¬ RegistrationBalance L (linkCross B ha) ∧ ¬ LinkMetric B a := by
  obtain ⟨F, L, C, σ, hσ, hCσ, hR, hc, -, hpos⟩ := arrival_inhabited hd
  have hB := fun k hk => balance_of_cells (L ()) (hR ()) (C ()) (hc ()) k hk
  have hδ : ∀ k, IsNull k → σ * (F.horizon ()).deltaA k = (L ()).bits k := fun k hk => by
    rw [hB k hk, (C ()).gained_eq hk, hCσ]
  let B := BoundaryPencils.mk' (L ()) (fun _ => 0) (L ()).arrivals
  have hX : CrossedAreLost B := fun _ _ => rfl
  have ha : (0 : ℝ) < 1 / (2 * σ) := by positivity
  have hnot : ¬ RegistrationBalance (L ()) (linkCross B ha) := by
    intro h
    obtain ⟨k, hk⟩ := exists_null hd
    have h1 := h k hk
    rw [linkCross_gained, div_div_eq_mul_div, div_one] at h1
    have := hpos () k hk
    nlinarith [hδ k hk]
  exact ⟨F.horizon (), L (), B, 1 / (2 * σ), ha, hR (), hpos (), hX, hnot,
    fun hM => hnot (balance_of_linkMetric (hR ()) B ha hX hM)⟩

/-! ## §4 Which cuts -/

/-- **THEOREM** (cut-relative: consistent at every point and in every null direction at once, on
the witness). For every `d ≥ 3` there are a region with `SpacetimeHorizonField`, reversible
emitters with positive bits on every null generator at every point, and at every point a boundary
record with no interior satisfying (ii) and (iii) at one area per link. -/
theorem boundary_inhabited (hd : 3 ≤ d) :
    ∃ (F : SpacetimeHorizonField Unit d) (L : ∀ x, LostRegistrars (F.horizon x) Unit)
      (B : ∀ x, BoundaryPencils (L x)) (a : ℝ), 0 < a ∧ (∀ x, (L x).Reversible) ∧
        (∀ x, CrossedAreLost (B x)) ∧ (∀ x, LinkMetric (B x) a) ∧
        (∀ x k, IsNull k → 0 < (L x).bits k) := by
  obtain ⟨F, L, C, σ, hσ, hCσ, hR, hc, -, hpos⟩ := arrival_inhabited hd
  refine ⟨F, L, fun x => BoundaryPencils.mk' (L x) (fun _ => 0) (L x).arrivals, 1 / σ,
    by positivity, hR, fun _ _ _ => rfl, fun x k hk => ?_, hpos⟩
  have h := hc x k hk
  rw [(C x).gained_eq hk, hCσ] at h
  rw [BoundaryPencils.linkGain_eq, BoundaryPencils.mk'_crossed]
  have e : (F.horizon x).deltaA k - 1 / σ * ((L x).arrivals k : ℝ) =
      (σ * (F.horizon x).deltaA k - (L x).arrivals k) / σ := by field_simp
  rw [e, abs_div, abs_of_pos hσ, div_lt_div_iff_of_pos_right hσ]
  exact h

/-- **THEOREM** (whole links are not an exact metric area on the cone). If `δA = a ×` the links
gained exactly on every null generator, then `δA = 0` on every null generator. -/
theorem exact_linkMetric_vanish {L : LostRegistrars H ι} (B : BoundaryPencils L) {a : ℝ}
    (ha : 0 < a) (h : ∀ k, IsNull k → H.deltaA k = a * B.linkGain k) :
    ∀ k, IsNull k → H.deltaA k = 0 := by
  have hc := cellsExact_vanish (linkCross B ha) (cells := B.linkGain) fun k hk => by
    rw [linkCross_gained, h k hk]; field_simp
  exact fun k hk => (hc k hk).1

/-- **THEOREM** (the first law of one horizon, from link counts). If the links gained are the
bits registered and the heat is `T ln 2` per bit, the link area gained is `a δQ / (T ln 2)`. -/
theorem first_law_links {a T δQ bits gain : ℝ} (hT : 0 < T) (hg : gain = bits)
    (hQ : δQ = T * Real.log 2 * bits) : a * gain = a * δQ / (T * Real.log 2) := by
  have hl := Real.log_pos one_lt_two
  rw [hg, hQ]; field_simp

/-- **THEOREM** (COMPARISON, standard first law). `dM = (κ / 8πG) dA` and `T = ħ κ / 2π` give
`dA = 4 G ħ dM / T`. -/
theorem standard_first_law_area {G ħ κ T dM dA : ℝ} (hG : 0 < G) (hħ : 0 < ħ) (hκ : 0 < κ)
    (hT : T = ħ * κ / (2 * Real.pi)) (h : dM = κ / (8 * Real.pi * G) * dA) :
    dA = 4 * G * ħ * dM / T := by
  have hpi := Real.pi_pos
  subst hT; rw [h]; field_simp; ring

/-- **THEOREM** (the area per link the standard first law requires). With `T > 0`, the link first
law `δA = a δQ / (T ln 2)` agrees with `δA = 4 G ħ δQ / T` for every `δQ` exactly when
`a = 4 ln 2 · ħ G`: four `ln 2` Planck areas. -/
theorem area_per_link_iff {a G ħ T : ℝ} (hT : 0 < T) :
    (∀ δQ : ℝ, a * δQ / (T * Real.log 2) = 4 * G * ħ * δQ / T) ↔
      a = 4 * Real.log 2 * (ħ * G) := by
  have hl := Real.log_pos one_lt_two
  constructor
  · intro h
    have h1 := h 1
    field_simp at h1
    linarith
  · intro h δQ; rw [h]; field_simp

/-- **THEOREM** (agreement with D¹⁵'s `σ`). If `G = 1/(4 ħ σ ln 2)` (`newtonG ħ (σ ln 2)`, the
coupling of `einstein_of_arrival_cells`), the area per link `1/σ` is `4 ln 2 · ħ G`. -/
theorem area_per_link_sigma {σ ħ : ℝ} (hσ : 0 < σ) (hħ : 0 < ħ) :
    1 / σ = 4 * Real.log 2 * (ħ * newtonG ħ (σ * Real.log 2)) := by
  have hl := Real.log_pos one_lt_two
  unfold newtonG; field_simp

end

end Unification.RegistrationCore.LinkArea

#print axioms Unification.RegistrationCore.LinkArea.BoundaryPencils.linksStop_eq
#print axioms Unification.RegistrationCore.LinkArea.BoundaryPencils.linkGain_eq
#print axioms Unification.RegistrationCore.LinkArea.linkCross_gained
#print axioms Unification.RegistrationCore.LinkArea.cells_of_linkMetric
#print axioms Unification.RegistrationCore.LinkArea.cells_arrivals_of_linkMetric
#print axioms Unification.RegistrationCore.LinkArea.balance_of_linkMetric
#print axioms Unification.RegistrationCore.LinkArea.areaIsCount_of_linkMetric
#print axioms Unification.RegistrationCore.LinkArea.linkMetric_iff_balance
#print axioms Unification.RegistrationCore.LinkArea.einstein_of_boundary_record
#print axioms Unification.RegistrationCore.LinkArea.linkMetric_not_balance
#print axioms Unification.RegistrationCore.LinkArea.crossed_not_balance
#print axioms Unification.RegistrationCore.LinkArea.boundary_inhabited
#print axioms Unification.RegistrationCore.LinkArea.exact_linkMetric_vanish
#print axioms Unification.RegistrationCore.LinkArea.first_law_links
#print axioms Unification.RegistrationCore.LinkArea.standard_first_law_area
#print axioms Unification.RegistrationCore.LinkArea.area_per_link_iff
#print axioms Unification.RegistrationCore.LinkArea.area_per_link_sigma
#print axioms Unification.RegistrationCore.LinkArea.exists_null
