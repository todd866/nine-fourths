import Unification.RegistrationHeat.ExchangeSpace
import Unification.RegistrationHeat.ArrivalBalance

/-!
# The horizon as the measurement of exchange

Premise 18 of `docs/ONTOLOGY.md`: bulk exchange leaves no record; at a black hole event horizon
it does, the exchange there is a dimensional collapse to a measurement, and the result is an area
in place of a three-dimensional volume. `ExchangeSpace` proved the first half. This module proves
what makes a cut different when the exchange crosses it, what the cut must register, and why the
size of that record is the number of exchange links that cross the cut. Records exist only at the
cut: the modes on either side hold states and exchange them; nothing in the bulk registers.

**1. One-way exchange is a registration.** (`ExchangeSpace.OneWay`, `Recoverable`.)
* `oneWay_kept_by_whole` (THEOREM): for an injective whole, two states a one-way step merges for
  the cut are still distinct in the whole: they differ only beyond the cut. Nothing is lost from
  the whole; the merge is in the cut's description (premise 0, `tick_iff_collapse`).
* `oneWay_registers` (THEOREM): for a whole whose step is onto, a one-way step makes the record
  of the cut's description tick at every step after the first, and on some realised branch every
  implementing process exports heat, at least `k_B T ln 2` per bit counted.
* `registers_iff_cannot_undo` (THEOREM): that record has count zero at every step exactly when
  the cut can undo the step from what it holds (`Recoverable`); otherwise it ticks at every step
  after the first.
* `LostForever`: two states the cut tells apart now and never again. `finite_whole_returns`
  (THEOREM): in a whole with finitely many states every state returns after a common period, so
  nothing is lost forever for any cut. A horizon needs a whole with infinitely many states.

**2. The bits, exactly.** Modes `ι` (any index type) with states `S`, a finite region `Q` held by
the cut, an exchange `σ`. `crossCount σ Q`: the exchange links that carry content out of `Q`.
* `mem_compat_exchange`, `card_compat_exchange` (THEOREMS): at each step after the first, the
  descriptions the record must merge are those that agree on every mode whose content stays in
  `Q`: `|S| ^ crossCount` of them.
* `stepMergedBits_exchange` (THEOREM): the record of `Q`'s description merges exactly
  `crossCount σ Q · log₂ |S|` bits at every step after the first: bits registered per step =
  crossing links × bits per link. `count_exchange`: the count up to step `t + 1` is `t` times that.
  `tick_iff_crossing`: with `|S| ≥ 2` it ticks exactly when some link carries content out.

**3. Why an area.** Sites `ℤ^D`, the cut's region the box `[0, N)^D`.
* `crossCount_le_boundary`, `crossCount_le_area` (THEOREMS): if the exchange is `Local` (it moves
  each site's content by at most one step in each direction), at most `N^D − (N − 2)^D ≤
  2 D N^(D−1)` links carry content out: only the boundary layer can.
* `crossCount_conveyor` (THEOREM): the conveyor (every content one step along `−e₀`) attains
  `N^(D−1)`, the face. `crossCount_jump` (THEOREM): a non-local jump by `N` sends every site's
  content out, `N^D`, the volume.
* `area_not_volume` (THEOREM): the bits per step for the box, all three cases. At `D = 3`: at
  most `6 N²`, exactly `N²` for the conveyor, `N³` for the jump (units of `log₂ |S|`). What gives
  the area is locality of the exchange; it is an input, and so is `D`.

**4. One-way forever forces a count; two-way does not.**
* `FreshInflow`, `KeepsLatest`; `forced_count_ge` (THEOREM): if what arrives at the cut is
  independent of what the record holds, any finite record that keeps its latest observation has
  count at least `Σ_{k<t} log₂ |obs_k| − log₂ |M|` by step `t`.
* `inflow` (layers `r ∈ ℤ`, content of layer `r + 1` moves to `r`; the cut reads layer `0`):
  `inflow_lostForever` (THEOREM): what crosses layer `0` never returns. `horizon_count_ge`,
  `horizon_unending` (THEOREMS): every finite record that reads the horizon layer and keeps its
  latest observation has count `≥ t · log₂ |L| − log₂ |M|` (for `L = Y → S`:
  `t · |Y| · log₂ |S| − log₂ |M|`, `horizon_links_count_ge`), unending. `horizon_desc_heat`:
  the layer's description record merges exactly `log₂ |L|` bits a step and pays at least
  `k_B T ln 2` per bit.
* `twoWay_buffer_count_zero`, `swap_dichotomy` (THEOREMS): when what left the cut returns at the
  next step (a swap of the cut's mode with a mode beyond it), the description-only record ticks
  every step, but a record with one more slot, which still keeps its latest observation, has
  count zero at every step. Two-way exchange need not be registered by a finite record; one-way
  exchange must be, by every finite record that keeps what the cut sees.

**5. In the vocabulary of the horizon theorems.**
* `conveyor_crossing_time` (THEOREM): over `N` steps the conveyor box registers its whole content,
  `N^D log₂ |S|`, by passing it through one face. `nine_fourths_reading`: with linear size
  `n^{3/4}`, face `n^{3/2}`, box `n^{9/4}` (D¹⁵'s arithmetic).
* `linear_near_quadratic`, `fixed_rate_not_gain` (THEOREMS): with the step count read as the
  parameter along a null generator, a horizon registering at a fixed rate per step stays within a
  bounded distance of a `CrossSection`'s gain only if that generator does not focus and the rate is
  zero. The model's horizon count is fixed by the links it holds; `CellsAreRegistrars` and
  `AreaIsCount` are statements about what the cross-section gains. They are not supplied here.

**INPUTS.** Premise 18 (space is exchange that leaves no record). Locality of the exchange and
the dimension `D` of its graph (the programme derives `d = 3` for the record,
`CancellationMeet.coincidence_iff_dim`; that the exchange graph has that dimension is not shown).
That a horizon is a cut across which content is lost forever (`LostForever`, `FreshInflow`) is the
model's statement of "one-way"; that a black hole event horizon, or an accelerated record's own
horizon, is such a cut in the substrate is not shown here (`RegistrationCoreSchwarzschild` and
`RegistrationCoreKinematics` prove the cut-off of the distant record from rays of a given metric).

**NOT SHOWN.** That a record which can hold returning content always avoids ticks (only period
two is proved); a construction of the exchange from the prime oscillators (by
`ExchangeSpace.no_exchange_of_injective` it must use copies of one frequency); the geometric
`δA = c k·R k` from the exchange; `CellsAreRegistrars` or `AreaIsCount` for the model's horizon.
-/

namespace Unification.RegistrationCore.HorizonCollapse

open TimeFromReversibleWhole LightSubstrate ExchangeSpace

noncomputable section

attribute [local instance 10] Classical.propDecidable

/-! ## 1. One-way exchange is a registration -/

section OneWay

variable {Omega R : Type*}

/-- **THEOREM** (nothing is lost from the whole). If the whole's step is injective, two states
that a one-way step merges for the cut are still distinct in the whole after it: they differ only
beyond the cut. -/
theorem oneWay_kept_by_whole {T : Omega → Omega} (hT : Function.Injective T) {π : Omega → R}
    {w w' : Omega} (hne : π w ≠ π w') (heq : π (T w) = π (T w')) :
    T w ≠ T w' ∧ π (T w) = π (T w') :=
  ⟨fun h => hne (by rw [hT h]), heq⟩

variable [Fintype R]

/-- **THEOREM** (one-way ⇒ registration ⇒ heat). For a whole whose step is onto and a step that is
one-way for the cut, at every step `k + 1` the record of the cut's description ticks, and there is
a realised branch on which every process that carries out the step exports heat: at least
`k_B T ln 2` per bit the count advances, and strictly more than zero. -/
theorem oneWay_registers [Nonempty Omega] (bath : Landauer.ThermalBath) (W : ForwardWhole Omega)
    (hs : Function.Surjective W.T) {π : Omega → R} (h : OneWay W.T π) (m₀ : R) (k : ℕ) :
    0 < (cutCount W (descRecord π) m₀).elapsed (k + 1) (k + 1 + 1) ∧
      (∃ o ∈ realizedObs W (descRecord π) (k + 1),
        ∀ proc : Landauer.ThermodynamicProcess (Ω := R) bath,
          Implements W (descRecord π) m₀ (k + 1) o proc → 0 < proc.heat) ∧
      ∃ o ∈ realizedObs W (descRecord π) (k + 1),
        ∀ proc : Landauer.ThermodynamicProcess (Ω := R) bath,
          Implements W (descRecord π) m₀ (k + 1) o proc →
            bath.kT * Real.log 2 * (cutCount W (descRecord π) m₀).elapsed (k + 1) (k + 1 + 1) ≤
              proc.heat := by
  classical
  have ht := (desc_tick_iff_oneWay W hs π m₀ k).2 h
  exact ⟨ht, (cut_tick_iff_heat bath W _ m₀ (k + 1)).1 ht, cut_step_heat_ge bath W _ m₀ (k + 1)⟩

/-- **THEOREM** (two-way ⇒ no record; one-way ⇒ record). For a whole whose step is onto, the
record of the cut's description has count zero at every step if and only if the cut can undo the
step from what it holds; otherwise it ticks at every step after the first. -/
theorem registers_iff_cannot_undo [Nonempty R] (W : ForwardWhole Omega)
    (hs : Function.Surjective W.T) (π : Omega → R) (m₀ : R) :
    ((∀ t, (cutCount W (descRecord π) m₀).count t = 0) ↔ Recoverable W.T π) ∧
      (¬ Recoverable W.T π → ∀ k,
        0 < (cutCount W (descRecord π) m₀).elapsed (k + 1) (k + 1 + 1)) := by
  rw [recoverable_iff_not_oneWay]
  refine ⟨desc_count_zero_iff W hs π m₀, fun h k => ?_⟩
  rw [not_not] at h
  exact (desc_tick_iff_oneWay W hs π m₀ k).2 h

/-- What the cut tells apart now and never again: two states it distinguishes whose descriptions
agree at every later step. The difference has gone beyond the cut and does not come back. -/
def LostForever (T : Omega → Omega) (π : Omega → R) : Prop :=
  ∃ w w', π w ≠ π w' ∧ ∀ n, 1 ≤ n → π (T^[n] w) = π (T^[n] w')

omit [Fintype R] in
/-- **THEOREM** (no horizon in a finite whole). In a whole with finitely many states and an
injective step, every step returns every state after a common period; so nothing the cut tells
apart is lost forever, for every cut. A horizon needs a whole with infinitely many states. -/
theorem finite_whole_returns [Finite Omega] {T : Omega → Omega} (hT : Function.Injective T) :
    (∃ p, 1 ≤ p ∧ ∀ w, T^[p] w = w) ∧ ∀ π : Omega → R, ¬ LostForever T π := by
  have hb : Function.Bijective T := Finite.injective_iff_bijective.1 hT
  let σ : Equiv.Perm Omega := Equiv.ofBijective T hb
  have hit : ∀ n w, T^[n] w = (σ ^ n) w := by
    intro n w
    rw [← Equiv.Perm.iterate_eq_pow]
    rfl
  have hp : ∃ p, 1 ≤ p ∧ ∀ w, T^[p] w = w := by
    refine ⟨orderOf σ, orderOf_pos σ, fun w => ?_⟩
    rw [hit, pow_orderOf_eq_one]; rfl
  refine ⟨hp, fun π ⟨w, w', hne, hall⟩ => ?_⟩
  obtain ⟨p, hp1, hpw⟩ := hp
  have := hall p hp1
  rw [hpw, hpw] at this
  exact hne this

end OneWay

/-! ## 2. The bits a cut merges when exchange crosses it -/

section Crossing

variable {ι S : Type*} [DecidableEq ι] [Fintype S] [DecidableEq S]

/-- The modes of the region `Q` whose content the exchange `σ` moves out of `Q`: the exchange
links that cross the region's boundary outward. -/
abbrev Crossing (σ : Equiv.Perm ι) (Q : Finset ι) : Type _ := {i : Q // σ i.1 ∉ Q}

/-- The number of exchange links that carry content out of `Q` at one step. -/
def crossCount (σ : Equiv.Perm ι) (Q : Finset ι) : ℕ := Fintype.card (Crossing σ Q)

/-- A description `m` of `Q` agrees with the description `o` one step later on every mode whose
content stays in `Q`. -/
def Agrees (σ : Equiv.Perm ι) (Q : Finset ι) (m o : Q → S) : Prop :=
  ∀ (i : Q) (h : σ i.1 ∈ Q), m i = o ⟨σ i.1, h⟩

omit [DecidableEq ι] [Fintype S] [DecidableEq S] in
theorem iterate_exchange_surjective (σ : Equiv.Perm ι) (k : ℕ) :
    Function.Surjective ((exchangeWhole (S := S) σ).toForwardWhole.T^[k]) :=
  (exchangeWhole_surjective σ).iterate k

omit [DecidableEq S] in
/-- **THEOREM** (the merged descriptions, exactly). The description record of `Q` under the
exchange, at step `k + 1` with observation `o`, holds as compatible states exactly the
descriptions that agree with `o` on every mode whose content stays in `Q`; the modes whose content
crossed out are free. -/
theorem mem_compat_exchange [Nonempty S] (σ : Equiv.Perm ι) (Q : Finset ι) (m₀ : Q → S) (k : ℕ)
    (o m : Q → S) :
    m ∈ compatibleMem (exchangeWhole (S := S) σ).toForwardWhole (descRecord (restrict Q)) m₀
      (k + 1) o ↔ Agrees σ Q m o := by
  rw [mem_compat_desc_succ]
  constructor
  · rintro ⟨w, rfl, hw⟩ i hi
    rw [Function.iterate_succ_apply'] at hw
    subst hw
    simp [restrict, exchangeWhole, ReversibleWhole.toForwardWhole, exchange_apply]
  · intro hag
    let v : ι → S := fun j => if hj : j ∈ Q then m ⟨j, hj⟩ else
      if hσ : σ j ∈ Q then o ⟨σ j, hσ⟩ else Classical.arbitrary S
    obtain ⟨w, hw⟩ := iterate_exchange_surjective (S := S) σ k v
    refine ⟨w, ?_, ?_⟩
    · rw [hw]; funext i; simp [v, restrict, i.2]
    · rw [Function.iterate_succ_apply', hw]
      funext q
      change v (σ.symm q.1) = o q
      by_cases hj : σ.symm q.1 ∈ Q
      · have h1 := hag ⟨σ.symm q.1, hj⟩ (by simp)
        simp only [v, hj, dite_true]
        rw [h1]; congr 1; ext; simp
      · have hq : σ (σ.symm q.1) ∈ Q := by simp
        simp only [v, hj, dite_false, hq, dite_true]
        congr 1; ext; simp

/-- The description built from the content `f` of the crossing modes and the agreed part `o`. -/
def extend (σ : Equiv.Perm ι) (Q : Finset ι) (o : Q → S) (f : Crossing σ Q → S) : Q → S :=
  fun i => if h : σ i.1 ∈ Q then o ⟨σ i.1, h⟩ else f ⟨i, h⟩

omit [Fintype S] [DecidableEq S] in
theorem extend_injective (σ : Equiv.Perm ι) (Q : Finset ι) (o : Q → S) :
    Function.Injective (extend σ Q o) := by
  intro f f' h
  funext c
  have := congrFun h c.1
  simpa [extend, c.2] using this

omit [Fintype S] [DecidableEq S] in
theorem agrees_iff_mem_range (σ : Equiv.Perm ι) (Q : Finset ι) (o m : Q → S) :
    Agrees σ Q m o ↔ m ∈ Set.range (extend σ Q o) := by
  constructor
  · intro hag
    refine ⟨fun c => m c.1, ?_⟩
    funext i
    by_cases h : σ i.1 ∈ Q
    · simp [extend, h, hag i h]
    · simp [extend, h]
  · rintro ⟨f, rfl⟩ i h
    simp [extend, h]

/-- **THEOREM** (the count of merged descriptions). At step `k + 1`, for every observation, the
description record of `Q` holds exactly `|S| ^ c` compatible states, `c` the number of exchange
links that carry content out of `Q`. -/
theorem card_compat_exchange [Nonempty S] (σ : Equiv.Perm ι) (Q : Finset ι) (m₀ : Q → S) (k : ℕ)
    (o : Q → S) :
    (compatibleMem (exchangeWhole (S := S) σ).toForwardWhole (descRecord (restrict Q)) m₀
      (k + 1) o).card = Fintype.card S ^ crossCount σ Q := by
  have hset : compatibleMem (exchangeWhole (S := S) σ).toForwardWhole (descRecord (restrict Q)) m₀
      (k + 1) o = (Finset.univ : Finset (Crossing σ Q → S)).image (extend σ Q o) := by
    ext m
    rw [mem_compat_exchange, agrees_iff_mem_range]
    simp
  rw [hset, Finset.card_image_of_injective _ (extend_injective σ Q o), Finset.card_univ,
    Fintype.card_fun, crossCount]

/-- **THEOREM** (bits registered per step = crossing links × bits per link). At every step after
the first, the record of the description of a finite region `Q` merges exactly
`c · log₂ |S|` bits, `c` the number of exchange links that carry content out of `Q`. -/
theorem stepMergedBits_exchange [Nonempty S] (σ : Equiv.Perm ι) (Q : Finset ι) (m₀ : Q → S)
    (k : ℕ) :
    stepMergedBits (exchangeWhole (S := S) σ).toForwardWhole (descRecord (restrict Q)) m₀ (k + 1) =
      crossCount σ Q * Real.logb 2 (Fintype.card S) := by
  set W := (exchangeWhole (S := S) σ).toForwardWhole
  have hat : ∀ o, stepMergedBitsAt W (descRecord (restrict Q)) m₀ (k + 1) o =
      crossCount σ Q * Real.logb 2 (Fintype.card S) := by
    intro o
    have hne : (compatibleMem W (descRecord (restrict Q)) m₀ (k + 1) o).Nonempty := by
      rw [← Finset.card_pos, card_compat_exchange]
      exact pow_pos Fintype.card_pos _
    have hpost : postUpdateMem W (descRecord (restrict Q)) m₀ (k + 1) o = {o} := by
      ext m
      rw [mem_postUpdateMem, Finset.mem_singleton]
      constructor
      · rintro ⟨_, _, rfl⟩; rfl
      · rintro rfl; obtain ⟨a, ha⟩ := hne; exact ⟨a, ha, rfl⟩
    unfold stepMergedBitsAt
    rw [hpost, card_compat_exchange, Finset.card_singleton]
    push_cast
    rw [Real.logb_pow, Real.logb_one, sub_zero]
  have hnn : 0 ≤ crossCount σ Q * Real.logb 2 (Fintype.card S) :=
    mul_nonneg (Nat.cast_nonneg _)
      (Real.logb_nonneg one_lt_two (by exact_mod_cast Fintype.card_pos))
  refine le_antisymm (stepMergedBits_le_of_forall _ _ _ _ hnn fun o _ => (hat o).le) ?_
  obtain ⟨x⟩ := (inferInstance : Nonempty (ι → S))
  rw [← hat (restrict Q (W.T^[k + 1] x))]
  exact stepMergedBitsAt_le_stepMergedBits _ _ _ _ ⟨x, rfl⟩

/-- **THEOREM** (the count of a region's description under exchange). The count up to step
`t + 1` is `t · c · log₂ |S|`. -/
theorem count_exchange [Nonempty S] (σ : Equiv.Perm ι) (Q : Finset ι) (m₀ : Q → S) (t : ℕ) :
    (cutCount (exchangeWhole (S := S) σ).toForwardWhole (descRecord (restrict Q)) m₀).count
      (t + 1) = t * (crossCount σ Q * Real.logb 2 (Fintype.card S)) := by
  induction t with
  | zero => simp [count_eq_sum, stepMergedBits_zero_eq_zero]
  | succ t ih =>
    rw [count_eq_sum, Finset.sum_range_succ, ← count_eq_sum, ih, stepMergedBits_exchange]
    push_cast; ring

/-- **THEOREM** (no crossing, no record; a crossing, a record). With at least two mode states, the
region's description record ticks at a step after the first exactly when some exchange link
carries content out of the region. -/
theorem tick_iff_crossing [Nonempty S] (hS : 2 ≤ Fintype.card S) (σ : Equiv.Perm ι)
    (Q : Finset ι) (m₀ : Q → S) (k : ℕ) :
    0 < (cutCount (exchangeWhole (S := S) σ).toForwardWhole (descRecord (restrict Q)) m₀).elapsed
      (k + 1) (k + 1 + 1) ↔ ∃ i ∈ Q, σ i ∉ Q := by
  rw [elapsed_succ, stepMergedBits_exchange]
  have hlog : 0 < Real.logb 2 (Fintype.card S) :=
    Real.logb_pos one_lt_two (by exact_mod_cast hS)
  rw [mul_pos_iff_of_pos_right hlog, Nat.cast_pos, crossCount, Fintype.card_pos_iff]
  constructor
  · rintro ⟨⟨i, hi⟩⟩; exact ⟨i.1, i.2, hi⟩
  · rintro ⟨i, hi, hσ⟩; exact ⟨⟨⟨i, hi⟩, hσ⟩⟩

end Crossing

/-! ## 3. Why an area: the crossing links of a box in a lattice of exchange -/

section Lattice

theorem crossCount_eq {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) (Q : Finset ι) :
    crossCount σ Q = (Q.filter fun x => σ x ∉ Q).card := by
  unfold crossCount
  rw [← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun c => ⟨c.1.1, Finset.mem_filter.2 ⟨c.1.2, c.2⟩⟩
      invFun := fun x => ⟨⟨x.1, (Finset.mem_filter.1 x.2).1⟩, (Finset.mem_filter.1 x.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The box `[0, N)^D` of sites of the lattice `ℤ^D`. -/
def box (D N : ℕ) : Finset (Fin D → ℤ) := Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) N

/-- The sites of the box all of whose neighbours lie in the box: `[1, N − 1)^D`. -/
def interior (D N : ℕ) : Finset (Fin D → ℤ) :=
  Fintype.piFinset fun _ => Finset.Ico (1 : ℤ) ((N : ℤ) - 1)

theorem card_box (D N : ℕ) : (box D N).card = N ^ D := by
  simp [box, Fintype.card_piFinset, Int.card_Ico]

theorem card_interior (D N : ℕ) : (interior D N).card = (N - 2) ^ D := by
  simp only [interior, Fintype.card_piFinset, Int.card_Ico, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1
  omega

theorem interior_subset (D N : ℕ) : interior D N ⊆ box D N := by
  intro x hx
  simp only [interior, box, Fintype.mem_piFinset, Finset.mem_Ico] at hx ⊢
  exact fun d => ⟨by linarith [(hx d).1], by linarith [(hx d).2]⟩

/-- The exchange is **local**: it moves the content of every site by at most one step in each
lattice direction. -/
def Local {D : ℕ} (σ : Equiv.Perm (Fin D → ℤ)) : Prop := ∀ x d, |σ x d - x d| ≤ 1

/-- **THEOREM**. A local exchange keeps the content of every interior site inside the box. -/
theorem local_interior_stays {D N : ℕ} {σ : Equiv.Perm (Fin D → ℤ)} (hσ : Local σ) {x : Fin D → ℤ}
    (hx : x ∈ interior D N) : σ x ∈ box D N := by
  simp only [interior, box, Fintype.mem_piFinset, Finset.mem_Ico] at hx ⊢
  intro d
  have h := abs_le.1 (hσ x d)
  exact ⟨by linarith [(hx d).1, h.1], by linarith [(hx d).2, h.2]⟩

/-- **THEOREM** (the boundary bound). For a local exchange, the links that carry content out of the
box `[0, N)^D` number at most `N^D − (N − 2)^D`: only the box's boundary layer can send content
out. -/
theorem crossCount_le_boundary {D N : ℕ} {σ : Equiv.Perm (Fin D → ℤ)} (hσ : Local σ) :
    crossCount σ (box D N) ≤ N ^ D - (N - 2) ^ D := by
  rw [crossCount_eq, ← card_box, ← card_interior,
    ← Finset.card_sdiff_of_subset (interior_subset D N)]
  refine Finset.card_le_card fun x hx => ?_
  obtain ⟨hxQ, hout⟩ := Finset.mem_filter.1 hx
  exact Finset.mem_sdiff.2 ⟨hxQ, fun hint => hout (local_interior_stays hσ hint)⟩

/-- The arithmetic of a boundary layer: `(b + c)^(d+1) ≤ b^(d+1) + (d+1)(b+c)^d c`. -/
theorem pow_succ_le_layer (b c d : ℕ) :
    (b + c) ^ (d + 1) ≤ b ^ (d + 1) + (d + 1) * (b + c) ^ d * c := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hb : b ^ (d + 1) ≤ (b + c) ^ (d + 1) := Nat.pow_le_pow_left (Nat.le_add_right b c) _
    calc (b + c) ^ (d + 1 + 1) = (b + c) * (b + c) ^ (d + 1) := by ring
      _ ≤ (b + c) * (b ^ (d + 1) + (d + 1) * (b + c) ^ d * c) := Nat.mul_le_mul_left _ ih
      _ = b ^ (d + 1 + 1) + c * b ^ (d + 1) + (d + 1) * (b + c) ^ (d + 1) * c := by ring
      _ ≤ b ^ (d + 1 + 1) + c * (b + c) ^ (d + 1) + (d + 1) * (b + c) ^ (d + 1) * c := by
          gcongr
      _ = b ^ (d + 1 + 1) + (d + 1 + 1) * (b + c) ^ (d + 1) * c := by ring

/-- **THEOREM** (an area). For a local exchange in `ℤ^(d+1)` and `N ≥ 2`, the links that carry
content out of the box `[0, N)^(d+1)` number at most `2 (d + 1) N^d`: the size of the box's
boundary, one dimension fewer than its `N^(d+1)` sites. -/
theorem crossCount_le_area {d N : ℕ} (hN : 2 ≤ N) {σ : Equiv.Perm (Fin (d + 1) → ℤ)}
    (hσ : Local σ) : crossCount σ (box (d + 1) N) ≤ 2 * (d + 1) * N ^ d := by
  have h := crossCount_le_boundary (N := N) hσ
  have hl := pow_succ_le_layer (N - 2) 2 d
  rw [show N - 2 + 2 = N by omega] at hl
  have : N ^ (d + 1) - (N - 2) ^ (d + 1) ≤ 2 * (d + 1) * N ^ d := by
    have := Nat.sub_le_of_le_add (by linarith [hl] : N ^ (d + 1) ≤ (d + 1) * N ^ d * 2 +
      (N - 2) ^ (d + 1))
    linarith
  exact h.trans this

/-- The unit step inward along the first lattice direction. -/
def e0 (d : ℕ) : Fin (d + 1) → ℤ := Pi.single 0 1

/-- **The conveyor**: the content of every site moves one step along `−e₀`. -/
def conveyor (d : ℕ) : Equiv.Perm (Fin (d + 1) → ℤ) := Equiv.addRight (-e0 d)

/-- **The jump**: the content of every site moves `N` steps along `−e₀`. Not local for `N ≥ 2`. -/
def jump (d N : ℕ) : Equiv.Perm (Fin (d + 1) → ℤ) := Equiv.addRight (-((N : ℤ) • e0 d))

theorem conveyor_local (d : ℕ) : Local (conveyor d) := by
  intro x j
  simp only [conveyor, Equiv.coe_addRight, Pi.add_apply, Pi.neg_apply, e0, add_sub_cancel_left,
    abs_neg]
  by_cases h : j = 0
  · subst h; simp
  · simp [h]

/-- The face of the box at `x₀ = 0`: `N^d` sites. -/
theorem card_face (d N : ℕ) (hN : 1 ≤ N) :
    ((box (d + 1) N).filter fun x => x 0 = 0).card = N ^ d := by
  have hset : ((box (d + 1) N).filter fun x => x 0 = 0) =
      Fintype.piFinset (Fin.cons ({0} : Finset ℤ) fun _ => Finset.Ico (0 : ℤ) N) := by
    ext x
    simp only [box, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Ico]
    constructor
    · rintro ⟨hx, h0⟩ j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [h0]
      · simp only [Fin.cons_succ, Finset.mem_Ico]; exact hx j.succ
    · intro hx
      have h0 : x 0 = 0 := by simpa using hx 0
      refine ⟨fun j => ?_, h0⟩
      refine Fin.cases ?_ (fun j => ?_) j
      · rw [h0]; exact ⟨le_rfl, by exact_mod_cast hN⟩
      · have := hx j.succ; simpa only [Fin.cons_succ, Finset.mem_Ico] using this
  rw [hset, Fintype.card_piFinset, Fin.prod_univ_succ]
  simp [Int.card_Ico]

/-- **THEOREM** (the area is attained). Under the conveyor the links that carry content out of the
box `[0, N)^(d+1)` are exactly those of its face `x₀ = 0`: `N^d` of them. -/
theorem crossCount_conveyor (d N : ℕ) (hN : 1 ≤ N) :
    crossCount (conveyor d) (box (d + 1) N) = N ^ d := by
  rw [crossCount_eq, ← card_face d N hN]
  congr 1
  ext x
  simp only [Finset.mem_filter, box, Fintype.mem_piFinset, Finset.mem_Ico, conveyor,
    Equiv.coe_addRight, Pi.add_apply, Pi.neg_apply, e0]
  constructor
  · rintro ⟨hx, hout⟩
    refine ⟨hx, ?_⟩
    by_contra h0
    apply hout
    intro j
    by_cases hj : j = 0
    · subst hj
      have := hx 0
      simp only [Pi.single_eq_same]
      constructor <;> omega
    · simp [hj, hx j]
  · rintro ⟨hx, h0⟩
    refine ⟨hx, fun h => ?_⟩
    have := (h 0).1
    simp only [Pi.single_eq_same, h0] at this
    omega

/-- **THEOREM** (a volume, without locality). Under the jump every site's content leaves the box:
the links that carry content out number `N^(d+1)`, the box's whole volume. -/
theorem crossCount_jump (d N : ℕ) : crossCount (jump d N) (box (d + 1) N) = N ^ (d + 1) := by
  rw [crossCount_eq, ← card_box]
  congr 1
  refine Finset.filter_true_of_mem fun x hx h => ?_
  simp only [box, Fintype.mem_piFinset, Finset.mem_Ico] at hx h
  have h1 := (h 0).1
  have h2 := (hx 0).2
  simp only [jump, Equiv.coe_addRight, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, e0,
    Pi.single_eq_same, smul_eq_mul, mul_one] at h1
  omega

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

/-- **THEOREM** (area, not volume: the count at the box). For a local exchange in `ℤ^(d+1)`, the
record of the description of the box `[0, N)^(d+1)` (`N ≥ 2`) merges at each step after the first
at most `2 (d + 1) N^d · log₂ |S|` bits; under the conveyor exactly `N^d · log₂ |S|`; under the
non-local jump `N^(d+1) · log₂ |S|`. At `d + 1 = 3`: at most `6 N²`, exactly `N²` for the
conveyor, `N³` for the jump (in units of `log₂ |S|`). -/
theorem area_not_volume {d N : ℕ} (hN : 2 ≤ N) (m₀ : box (d + 1) N → S) (k : ℕ) :
    (∀ σ : Equiv.Perm (Fin (d + 1) → ℤ), Local σ →
      stepMergedBits (exchangeWhole (S := S) σ).toForwardWhole
        (descRecord (restrict (box (d + 1) N))) m₀ (k + 1) ≤
          (2 * (d + 1) * N ^ d : ℕ) * Real.logb 2 (Fintype.card S)) ∧
    stepMergedBits (exchangeWhole (S := S) (conveyor d)).toForwardWhole
        (descRecord (restrict (box (d + 1) N))) m₀ (k + 1) =
      (N ^ d : ℕ) * Real.logb 2 (Fintype.card S) ∧
    stepMergedBits (exchangeWhole (S := S) (jump d N)).toForwardWhole
        (descRecord (restrict (box (d + 1) N))) m₀ (k + 1) =
      (N ^ (d + 1) : ℕ) * Real.logb 2 (Fintype.card S) := by
  have hlog : 0 ≤ Real.logb 2 (Fintype.card S) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast Fintype.card_pos)
  refine ⟨fun σ hσ => ?_, ?_, ?_⟩
  · rw [stepMergedBits_exchange]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast crossCount_le_area hN hσ) hlog
  · rw [stepMergedBits_exchange, crossCount_conveyor d N (by omega)]
  · rw [stepMergedBits_exchange, crossCount_jump]

end Lattice

/-! ## 4. One-way forever: every finite record must register; two-way: a finite record need not -/

section Forced

variable {Omega O M : Type*} [Fintype O] [Fintype M] [DecidableEq M]

/-- The memory states a record reaches at step `k`. -/
def reach (W : ForwardWhole Omega) (C : FiniteCut Omega O M) (m₀ : M) (k : ℕ) : Finset M :=
  Finset.univ.filter fun m => ∃ w, recordAtF W C m₀ k w = m

/-- The observations realised at step `k`. -/
def obsAt (W : ForwardWhole Omega) (C : FiniteCut Omega O M) (k : ℕ) : Finset O :=
  Finset.univ.filter fun o => ∃ w, C.obs (W.T^[k] w) = o

/-- **Fresh inflow**: at every step, every memory state the record can be in occurs together with
every observation the cut can make. What arrives at the cut is independent of what the record
holds: the record cannot predict it from its past, as for content that arrives from beyond and
leaves for good. -/
def FreshInflow (W : ForwardWhole Omega) (C : FiniteCut Omega O M) (m₀ : M) : Prop :=
  ∀ k w w', ∃ v, recordAtF W C m₀ k v = recordAtF W C m₀ k w ∧
    C.obs (W.T^[k] v) = C.obs (W.T^[k] w')

/-- The record **keeps its latest observation**: distinct observations never leave it in the same
state. It holds at least what the cut now sees (the description record does). -/
def KeepsLatest (C : FiniteCut Omega O M) : Prop := ∀ m m' o o', C.u m o = C.u m' o' → o = o'

omit [Fintype O] [DecidableEq M] in
theorem recordAtF_succ' (W : ForwardWhole Omega) (C : FiniteCut Omega O M) (m₀ : M) (k : ℕ)
    (w : Omega) : recordAtF W C m₀ (k + 1) w = C.u (recordAtF W C m₀ k w) (C.obs (W.T^[k] w)) :=
  rfl

omit [DecidableEq M] in
theorem compat_eq_reach {W : ForwardWhole Omega} {C : FiniteCut Omega O M} {m₀ : M}
    (hF : FreshInflow W C m₀) (k : ℕ) {o : O} (ho : o ∈ obsAt W C k) :
    compatibleMem W C m₀ k o = reach W C m₀ k := by
  ext m
  rw [mem_compatibleMem]
  simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, _⟩; exact ⟨w, hw⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨w', rfl⟩ := (Finset.mem_filter.1 ho).2
    obtain ⟨v, hv1, hv2⟩ := hF k w w'
    exact ⟨v, hv1, hv2⟩

/-- **THEOREM** (one step of the forced count). With fresh inflow and a record that keeps its
latest observation, `log₂` of the number of memory states reached grows at each step by at least
`log₂` of the number of observations, less the bits the step merges. -/
theorem logb_reach_succ_ge [Nonempty Omega] {W : ForwardWhole Omega} {C : FiniteCut Omega O M}
    {m₀ : M} (hF : FreshInflow W C m₀) (hK : KeepsLatest C) (k : ℕ) :
    Real.logb 2 (obsAt W C k).card + Real.logb 2 (reach W C m₀ k).card -
        stepMergedBits W C m₀ k ≤ Real.logb 2 (reach W C m₀ (k + 1)).card := by
  obtain ⟨x⟩ := (inferInstance : Nonempty Omega)
  have hobs_ne : (obsAt W C k).Nonempty :=
    ⟨C.obs (W.T^[k] x), Finset.mem_filter.2 ⟨Finset.mem_univ _, x, rfl⟩⟩
  have hreach_ne : (reach W C m₀ k).Nonempty :=
    ⟨recordAtF W C m₀ k x, Finset.mem_filter.2 ⟨Finset.mem_univ _, x, rfl⟩⟩
  -- the observation with the fewest post-update states
  obtain ⟨o, ho, hmin⟩ := Finset.exists_min_image (obsAt W C k)
    (fun o => (postUpdateMem W C m₀ k o).card) hobs_ne
  have hpost_ne : ∀ o', (postUpdateMem W C m₀ k o').card =
      ((compatibleMem W C m₀ k o').image fun m => C.u m o').card := fun o' => by
    rw [postUpdateMem_eq]
  -- the post-update sets are disjoint and lie in the next reach
  have hsub : (obsAt W C k).biUnion (fun o' => postUpdateMem W C m₀ k o') ⊆
      reach W C m₀ (k + 1) := by
    intro m hm
    obtain ⟨o', ho', hm'⟩ := Finset.mem_biUnion.1 hm
    obtain ⟨m', hm'c, rfl⟩ := (mem_postUpdateMem W C m₀ k o' m).1 hm'
    obtain ⟨w, hw1, hw2⟩ := (mem_compatibleMem W C m₀ k o' m').1 hm'c
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, w, ?_⟩
    rw [recordAtF_succ', hw1, hw2]
  have hdisj : (↑(obsAt W C k) : Set O).PairwiseDisjoint
      (fun o' => postUpdateMem W C m₀ k o') := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro m hma hmb
    obtain ⟨_, _, rfl⟩ := (mem_postUpdateMem W C m₀ k a m).1 hma
    obtain ⟨_, _, he⟩ := (mem_postUpdateMem W C m₀ k b _).1 hmb
    exact hab (hK _ _ _ _ he).symm
  have hcard : (obsAt W C k).card * (postUpdateMem W C m₀ k o).card ≤
      (reach W C m₀ (k + 1)).card := by
    calc (obsAt W C k).card * (postUpdateMem W C m₀ k o).card
        = ∑ _o' ∈ obsAt W C k, (postUpdateMem W C m₀ k o).card := by simp
      _ ≤ ∑ o' ∈ obsAt W C k, (postUpdateMem W C m₀ k o').card :=
          Finset.sum_le_sum fun o' ho' => hmin o' ho'
      _ = ((obsAt W C k).biUnion (fun o' => postUpdateMem W C m₀ k o')).card :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hcompat := compat_eq_reach hF k ho
  have hpne : (postUpdateMem W C m₀ k o).Nonempty := by
    rw [postUpdateMem_eq, hcompat]; exact hreach_ne.image _
  have hbits : Real.logb 2 (reach W C m₀ k).card - Real.logb 2 (postUpdateMem W C m₀ k o).card ≤
      stepMergedBits W C m₀ k := by
    have := stepMergedBitsAt_le_stepMergedBits W C m₀ k
      (o := o) (by obtain ⟨w, hw⟩ := (Finset.mem_filter.1 ho).2; exact ⟨w, hw⟩)
    unfold stepMergedBitsAt at this
    rwa [hcompat] at this
  have hpos1 : (0 : ℝ) < (obsAt W C k).card := by exact_mod_cast hobs_ne.card_pos
  have hpos2 : (0 : ℝ) < (postUpdateMem W C m₀ k o).card := by exact_mod_cast hpne.card_pos
  have hlog : Real.logb 2 ((obsAt W C k).card * (postUpdateMem W C m₀ k o).card : ℝ) ≤
      Real.logb 2 (reach W C m₀ (k + 1)).card :=
    Real.logb_le_logb_of_le one_lt_two (mul_pos hpos1 hpos2) (by exact_mod_cast hcard)
  rw [Real.logb_mul hpos1.ne' hpos2.ne'] at hlog
  linarith

/-- **THEOREM** (the forced count). With fresh inflow and a record that keeps its latest
observation, the record's count up to step `t` is at least the information that arrived,
`Σ_{k < t} log₂ |obs_k|`, less the record's capacity `log₂ |M|`. No finite record that keeps what
the cut now sees can avoid registering what passes through one way. -/
theorem forced_count_ge [Nonempty Omega] {W : ForwardWhole Omega} {C : FiniteCut Omega O M}
    {m₀ : M} (hF : FreshInflow W C m₀) (hK : KeepsLatest C) (t : ℕ) :
    ∑ k ∈ Finset.range t, Real.logb 2 (obsAt W C k).card - Real.logb 2 (Fintype.card M) ≤
      (cutCount W C m₀).count t := by
  have hP : ∀ t, ∑ k ∈ Finset.range t, Real.logb 2 (obsAt W C k).card -
      (cutCount W C m₀).count t ≤ Real.logb 2 (reach W C m₀ t).card := by
    intro t
    induction t with
    | zero =>
      have h0 : reach W C m₀ 0 = {m₀} := by
        ext m
        simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨_, hw⟩ => hw.symm, fun h => ⟨Classical.arbitrary Omega, h.symm⟩⟩
      simp [h0, count_eq_sum]
    | succ t ih =>
      have := logb_reach_succ_ge hF hK t
      rw [count_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ, ← count_eq_sum]
      linarith
  have hM : Real.logb 2 (reach W C m₀ t).card ≤ Real.logb 2 (Fintype.card M) := by
    obtain ⟨x⟩ := (inferInstance : Nonempty Omega)
    have hpos : (0 : ℝ) < (reach W C m₀ t).card := by
      have hne : (reach W C m₀ t).Nonempty :=
        ⟨recordAtF W C m₀ t x, Finset.mem_filter.2 ⟨Finset.mem_univ _, x, rfl⟩⟩
      exact_mod_cast hne.card_pos
    exact Real.logb_le_logb_of_le one_lt_two hpos (by exact_mod_cast Finset.card_le_univ _)
  linarith [hP t]

end Forced

/-! ### The horizon: content that arrives at the cut's last layer and crosses for good -/

section Horizon

variable {L : Type*} [Fintype L] [DecidableEq L] [Nonempty L]

/-- **The inflow whole**: layers indexed by `r ∈ ℤ`, each holding a state of `L` (for a horizon of
`|Y|` links with `S` states each, `L = Y → S`). At each step the content of layer `r + 1` moves to
layer `r`: what is at layer `0` crosses to layer `−1`, beyond the cut, and never returns. The
step is a bijection: nothing is lost from the whole. -/
def inflow : (ℤ → L) ≃ (ℤ → L) where
  toFun x r := x (r + 1)
  invFun x r := x (r - 1)
  left_inv x := by funext r; simp
  right_inv x := by funext r; simp

/-- The inflow whole as a forward whole. -/
def inflowWhole : ForwardWhole (ℤ → L) := ⟨inflow⟩

omit [Fintype L] [DecidableEq L] [Nonempty L] in
theorem inflow_iterate (k : ℕ) (x : ℤ → L) (r : ℤ) : (inflowWhole.T^[k] x) r = x (r + k) := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', show inflowWhole.T (inflowWhole.T^[k] x) r =
      (inflowWhole.T^[k] x) (r + 1) from rfl, ih]
    congr 1; push_cast; ring

omit [DecidableEq L] in
/-- **THEOREM** (what crosses never returns). Two states that differ only at layer `0` are told
apart by the horizon layer now and are never told apart by it again: the inflow is one-way forever
for the cut that reads layer `0`. -/
theorem inflow_lostForever (hL : 2 ≤ Fintype.card L) :
    LostForever (inflowWhole (L := L)).T (fun x => x 0) := by
  obtain ⟨a, hab⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card L)
    (Classical.arbitrary L)
  refine ⟨fun r => if r = 0 then a else Classical.arbitrary L, fun _ => Classical.arbitrary L,
    by simpa using hab, fun n hn => ?_⟩
  show (inflowWhole.T^[n] _) 0 = (inflowWhole.T^[n] _) 0
  rw [inflow_iterate, inflow_iterate]
  have hn0 : n ≠ 0 := by omega
  simp [hn0]

omit [Fintype L] [DecidableEq L] [Nonempty L] in
/-- **THEOREM**. Every record that reads the horizon layer has fresh inflow. -/
theorem inflow_fresh {O M : Type*} [Fintype M] (C : FiniteCut (ℤ → L) O M)
    (hobs : ∃ f : L → O, ∀ x, C.obs x = f (x 0)) (m₀ : M) : FreshInflow inflowWhole C m₀ := by
  obtain ⟨f, hf⟩ := hobs
  intro k w w'
  refine ⟨fun r => if r < k then w r else w' r, ?_, ?_⟩
  · unfold recordAtF
    congr 1
    funext i
    simp only [historyF, hf, inflow_iterate, zero_add]
    have : ((i : ℕ) : ℤ) < k := by exact_mod_cast i.2
    simp [this]
  · simp [hf, inflow_iterate]

omit [DecidableEq L] [Nonempty L] in
theorem obsAt_inflow {O M : Type*} [Fintype O] [DecidableEq O] [Fintype M]
    (C : FiniteCut (ℤ → L) O M) {f : L → O} (hf : ∀ x, C.obs x = f (x 0)) (k : ℕ) :
    obsAt inflowWhole C k = Finset.univ.image f := by
  ext o
  simp only [obsAt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hf,
    inflow_iterate, zero_add]
  constructor
  · rintro ⟨w, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨l, rfl⟩; exact ⟨fun _ => l, rfl⟩

/-- **THEOREM** (the horizon registers, for every finite record). Let a record of any finite memory
`M` read the horizon layer and keep its latest observation (it holds at least what the cut now
sees). Then its count up to step `t` is at least `t · log₂ |L| − log₂ |M|`. For a horizon of
`|Y|` links with `S` states each (`L = Y → S`) that is `t · |Y| · log₂ |S| − log₂ |M|`: bits per
step = links × bits per link, forced, whatever the record does. -/
theorem horizon_count_ge {M : Type*} [Fintype M] [DecidableEq M] (C : FiniteCut (ℤ → L) L M)
    (hobs : ∀ x, C.obs x = x 0) (hK : KeepsLatest C) (m₀ : M) (t : ℕ) :
    t * Real.logb 2 (Fintype.card L) - Real.logb 2 (Fintype.card M) ≤
      (cutCount inflowWhole C m₀).count t := by
  have h := forced_count_ge (inflow_fresh C ⟨id, hobs⟩ m₀) hK t
  simp only [obsAt_inflow C (f := id) hobs, Finset.image_id, Finset.card_univ,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  exact h

/-- **THEOREM** (links × bits per link). For a horizon of `|Y|` links, each in one of `|S|` states
(`L = Y → S`), every finite record that reads the horizon layer and keeps its latest observation
has count at least `t · |Y| · log₂ |S| − log₂ |M|` by step `t`. -/
theorem horizon_links_count_ge {Y S M : Type*} [Fintype Y] [DecidableEq Y] [Fintype S]
    [DecidableEq S] [Nonempty S] [Fintype M] [DecidableEq M] (C : FiniteCut (ℤ → (Y → S)) (Y → S) M)
    (hobs : ∀ x, C.obs x = x 0) (hK : KeepsLatest C) (m₀ : M) (t : ℕ) :
    t * (Fintype.card Y * Real.logb 2 (Fintype.card S)) - Real.logb 2 (Fintype.card M) ≤
      (cutCount inflowWhole C m₀).count t := by
  have h := horizon_count_ge C hobs hK m₀ t
  rwa [Fintype.card_fun, Nat.cast_pow, Real.logb_pow] at h

/-- **THEOREM** (an unending count at the horizon). With at least two layer states, every such
record's count is unending. -/
theorem horizon_unending {M : Type*} [Fintype M] [DecidableEq M] (hL : 2 ≤ Fintype.card L)
    (C : FiniteCut (ℤ → L) L M) (hobs : ∀ x, C.obs x = x 0) (hK : KeepsLatest C) (m₀ : M) :
    (cutCount inflowWhole C m₀).Unending := by
  intro K
  have hl : 0 < Real.logb 2 (Fintype.card L) := Real.logb_pos one_lt_two (by exact_mod_cast hL)
  obtain ⟨t, ht⟩ :=
    exists_nat_gt ((K + Real.logb 2 (Fintype.card M)) / Real.logb 2 (Fintype.card L))
  refine ⟨t, lt_of_lt_of_le ?_ (horizon_count_ge C hobs hK m₀ t)⟩
  rw [div_lt_iff₀ hl] at ht
  linarith

theorem keepsLatest_desc {Omega R : Type*} [Fintype R] (π : Omega → R) :
    KeepsLatest (descRecord π) := fun _ _ _ _ h => h

/-- **THEOREM** (with the heat). The horizon layer's own description record ticks at every step
after the first, `log₂ |L|` bits a step (`|Y| log₂ |S|` for `L = Y → S`), and at every such step
some realised branch makes every implementing process export at least `k_B T ln 2 · log₂ |L|`. -/
theorem horizon_desc_heat (bath : Landauer.ThermalBath) (m₀ : L) (k : ℕ) :
    stepMergedBits inflowWhole (descRecord (fun x : ℤ → L => x 0)) m₀ (k + 1) =
        Real.logb 2 (Fintype.card L) ∧
      ∃ o ∈ realizedObs inflowWhole (descRecord (fun x : ℤ → L => x 0)) (k + 1),
        ∀ proc : Landauer.ThermodynamicProcess (Ω := L) bath,
          Implements inflowWhole (descRecord (fun x : ℤ → L => x 0)) m₀ (k + 1) o proc →
            bath.kT * Real.log 2 * Real.logb 2 (Fintype.card L) ≤ proc.heat := by
  set π : (ℤ → L) → L := fun x => x 0
  have hcompat : ∀ o, compatibleMem inflowWhole (descRecord π) m₀ (k + 1) o = Finset.univ := by
    intro o
    ext m
    simp only [Finset.mem_univ, iff_true]
    rw [mem_compat_desc_succ]
    refine ⟨fun r => if r = k then m else o, ?_, ?_⟩
    · simp [π, inflow_iterate]
    · show (inflowWhole.T^[k + 1] _) 0 = o
      rw [inflow_iterate]
      have : (0 : ℤ) + ((k + 1 : ℕ) : ℤ) ≠ k := by push_cast; omega
      simp only [this, ite_false]
  have hat : ∀ o, stepMergedBitsAt inflowWhole (descRecord π) m₀ (k + 1) o =
      Real.logb 2 (Fintype.card L) := by
    intro o
    have hpost : postUpdateMem inflowWhole (descRecord π) m₀ (k + 1) o = {o} := by
      rw [postUpdateMem_eq, hcompat]
      ext m; simp [descRecord, eq_comm]
    unfold stepMergedBitsAt
    rw [hpost, hcompat, Finset.card_singleton, Finset.card_univ]
    simp
  have hbits : stepMergedBits inflowWhole (descRecord π) m₀ (k + 1) =
      Real.logb 2 (Fintype.card L) := by
    refine le_antisymm (stepMergedBits_le_of_forall _ _ _ _
      (Real.logb_nonneg one_lt_two (by exact_mod_cast Fintype.card_pos)) fun o _ => (hat o).le) ?_
    rw [← hat (π (inflowWhole.T^[k + 1] fun _ => Classical.arbitrary L))]
    exact stepMergedBitsAt_le_stepMergedBits _ _ _ _ ⟨_, rfl⟩
  refine ⟨hbits, ?_⟩
  obtain ⟨o, ho, h⟩ := cut_step_heat_ge bath inflowWhole (descRecord π) m₀ (k + 1)
  refine ⟨o, ho, fun proc himp => ?_⟩
  have := h proc himp
  rwa [elapsed_succ, hbits] at this

end Horizon

/-! ### Two-way exchange: a record with one slot more registers nothing -/

section TwoWay

variable {Omega L : Type*} [Fintype L] [DecidableEq L]

/-- The **buffer record**: it keeps the last two observations. -/
def buffer (obs : Omega → L) : FiniteCut Omega L (L × L) := ⟨obs, fun m o => (m.2, o)⟩

omit [DecidableEq L] in
theorem buffer_keepsLatest (obs : Omega → L) : KeepsLatest (buffer obs) := by
  intro m m' o o' h
  exact (Prod.mk.inj h).2

omit [DecidableEq L] in
theorem buffer_record_two (W : ForwardWhole Omega) (obs : Omega → L) (m₀ : L × L) (k : ℕ)
    (w : Omega) : recordAtF W (buffer obs) m₀ (k + 2) w = (obs (W.T^[k] w), obs (W.T^[k + 1] w)) :=
  rfl

omit [DecidableEq L] in
/-- **THEOREM** (two-way exchange leaves no record). On a whole in which every state returns after
two steps (what the cut lost at one step comes back at the next, as for a swap of a mode of the cut
with a mode beyond it), the buffer record, which keeps the cut's latest observation, has count zero
at every step. -/
theorem twoWay_buffer_count_zero (W : ForwardWhole Omega) (hW : ∀ w, W.T^[2] w = w)
    (obs : Omega → L) (m₀ : L × L) (t : ℕ) : (cutCount W (buffer obs) m₀).count t = 0 := by
  rw [count_eq_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  refine (stepMergedBits_eq_zero_iff W _ m₀ k).2 fun o _ => ?_
  intro a ha b hb hab
  rw [Finset.mem_coe, mem_compatibleMem] at ha hb
  obtain ⟨w, rfl, hw⟩ := ha
  obtain ⟨w', rfl, hw'⟩ := hb
  have h2 := (Prod.mk.inj hab).1
  match k with
  | 0 => rfl
  | 1 =>
    change (m₀.2, obs (W.T^[0] w)) = (m₀.2, obs (W.T^[0] w'))
    rw [Prod.mk.injEq]
    exact ⟨rfl, h2⟩
  | k + 2 =>
    rw [buffer_record_two, buffer_record_two] at h2 ⊢
    have hr : ∀ v, W.T^[k + 2] v = W.T^[k] v := fun v => by
      rw [Function.iterate_add_apply, hW]
    change obs (W.T^[k + 2] w) = o at hw
    change obs (W.T^[k + 2] w') = o at hw'
    rw [hr] at hw hw'
    rw [Prod.mk.injEq]
    exact ⟨hw.trans hw'.symm, h2⟩

/-- The swap of a mode of the cut (first) with a mode beyond it (second). -/
def swapWhole : ForwardWhole (L × L) := ⟨Prod.swap⟩

omit [DecidableEq L] in
/-- **THEOREM** (the dichotomy, witnessed). For the swap of the cut's mode with a mode beyond it
(two-way exchange across the cut), with at least two mode states:
1. the step is one-way for the cut at each step, so the record that holds the cut's description
   and nothing else ticks at every step after the first;
2. but a record that keeps one more slot (and still its latest observation) has count zero at every
   step: the cut can undo the exchange from what it holds, because what left comes back.
Compare `horizon_unending`: when what crosses never returns, no finite record that keeps its latest
observation avoids an unending count. -/
theorem swap_dichotomy (hL : 2 ≤ Fintype.card L) (m₀ : L) (m₁ : L × L) :
    (∀ k, 0 < (cutCount swapWhole (descRecord (Prod.fst : L × L → L)) m₀).elapsed
      (k + 1) (k + 1 + 1)) ∧
    ∀ t, (cutCount swapWhole (buffer (Prod.fst : L × L → L)) m₁).count t = 0 := by
  refine ⟨fun k => (desc_tick_iff_oneWay swapWhole
    (fun p => ⟨p.swap, Prod.swap_swap p⟩) Prod.fst m₀ k).2 ?_,
    twoWay_buffer_count_zero swapWhole (fun w => Prod.swap_swap w) _ m₁⟩
  obtain ⟨a, hab⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card L) m₀
  exact ⟨(a, m₀), (m₀, m₀), by simpa using hab, rfl⟩

end TwoWay

/-! ## 5. In the vocabulary of the horizon theorems -/

section Vocabulary

/-- **THEOREM** (the conveyor over a crossing time). Under the conveyor the description record of
the box `[0, N)^(d+1)` has registered, after `N + 1` steps, `N^(d+1) · log₂ |S|` bits: the box's
whole content, once, by passing it through the `N^d` links of one face, one layer a step. The
record at each step is an area; a volume's worth is registered only over a crossing time. -/
theorem conveyor_crossing_time {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] (d N : ℕ)
    (hN : 1 ≤ N) (m₀ : box (d + 1) N → S) :
    (cutCount (exchangeWhole (S := S) (conveyor d)).toForwardWhole
        (descRecord (restrict (box (d + 1) N))) m₀).count (N + 1) =
      (N ^ (d + 1) : ℕ) * Real.logb 2 (Fintype.card S) := by
  rw [count_exchange, crossCount_conveyor d N hN]
  push_cast; ring

/-- **THEOREM** (the nine-fourths arithmetic). With linear size `n^{3/4}` (D¹⁵'s reading of the
record cut), a face has `(n^{3/4})² = n^{3/2}` links and the box `(n^{3/4})³ = n^{9/4}` sites: the
horizon registers `n^{3/2}` per step and `n^{9/4}` over a crossing time of `n^{3/4}` steps. -/
theorem nine_fourths_reading {n : ℝ} (hn : 0 < n) :
    (n ^ (3 / 4 : ℝ)) ^ (2 : ℕ) = n ^ (3 / 2 : ℝ) ∧ (n ^ (3 / 4 : ℝ)) ^ (3 : ℕ) = n ^ (9 / 4 : ℝ) ∧
      n ^ (3 / 2 : ℝ) * n ^ (3 / 4 : ℝ) = n ^ (9 / 4 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; norm_num
  · rw [← Real.rpow_add hn]; norm_num

/-- A count that grows at a fixed rate per step stays within a bounded distance of a quadratic only
when both vanish. -/
theorem linear_near_quadratic {a c B : ℝ} (h : ∀ n : ℕ, 1 ≤ n → |(n : ℝ) ^ 2 * a - n * c| ≤ B) :
    a = 0 ∧ c = 0 := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (h 1 le_rfl)
  have key : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ 2 * |a| - n * |c| ≤ B := by
    intro n hn
    have h1 := abs_sub_abs_le_abs_sub ((n : ℝ) ^ 2 * a) (n * c)
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2),
      Nat.abs_cast] at h1
    linarith [h n hn]
  have ha : a = 0 := by
    by_contra ha
    have hpos : 0 < |a| := abs_pos.2 ha
    obtain ⟨n, hn⟩ := exists_nat_gt ((B + |c|) / |a| + 1)
    have hn1 : (1 : ℝ) ≤ n := by
      have : (0 : ℝ) ≤ (B + |c|) / |a| := div_nonneg (by positivity) hpos.le
      linarith
    have hna : B + |c| < n * |a| := by
      rw [div_add_one hpos.ne', div_lt_iff₀ hpos] at hn; nlinarith
    have := key n (by exact_mod_cast hn1)
    nlinarith [abs_nonneg c]
  refine ⟨ha, ?_⟩
  by_contra hc
  have hpos : 0 < |c| := abs_pos.2 hc
  obtain ⟨n, hn⟩ := exists_nat_gt (B / |c| + 1)
  have hn1 : (1 : ℝ) ≤ n := by
    have : (0 : ℝ) ≤ B / |c| := div_nonneg hB hpos.le
    linarith
  have := h n (by exact_mod_cast hn1)
  rw [ha, mul_zero, zero_sub, abs_neg, abs_mul, Nat.abs_cast] at this
  rw [div_add_one hpos.ne', div_lt_iff₀ hpos] at hn
  linarith

open HorizonPencil Jacobson in
/-- **THEOREM** (held, not gained: the exact gap to `AreaIsCount`). Read the step count of the
horizon record as the parameter along a null generator `k` (the reading of D¹⁵ and D¹⁶). A
horizon that registers at a fixed rate `c` per step (the conveyor's `|Y| log₂ |S|`,
`horizon_desc_heat`) stays within a bounded distance of the registrars a `CrossSection` gains along
that generator only if the generator does not focus (`δA(k) = 0`) and the rate is zero. The rate
of the model's horizon count is fixed by the links it holds; `CellsAreRegistrars` and `AreaIsCount`
are statements about what the cross-section gains. -/
theorem fixed_rate_not_gain {d : ℕ} {H : HorizonGeometry d} (C : CrossSection H)
    {k : Fin d → ℝ} (hk : IsNull k) {c B : ℝ}
    (hB : ∀ n : ℕ, 1 ≤ n → |C.gained ((n : ℝ) • k) - n * c| ≤ B) : H.deltaA k = 0 ∧ c = 0 := by
  have h : ∀ n : ℕ, 1 ≤ n → |(n : ℝ) ^ 2 * C.gained k - n * c| ≤ B := by
    intro n hn
    rw [← C.gained_smul hk (by positivity : (n : ℝ) ≠ 0)]
    exact hB n hn
  obtain ⟨ha, hc⟩ := linear_near_quadratic h
  rw [C.gained_eq hk] at ha
  exact ⟨(mul_eq_zero.1 ha).resolve_left C.σ_pos.ne', hc⟩

end Vocabulary

end

end Unification.RegistrationCore.HorizonCollapse

#print axioms Unification.RegistrationCore.HorizonCollapse.oneWay_kept_by_whole
#print axioms Unification.RegistrationCore.HorizonCollapse.oneWay_registers
#print axioms Unification.RegistrationCore.HorizonCollapse.registers_iff_cannot_undo
#print axioms Unification.RegistrationCore.HorizonCollapse.finite_whole_returns
#print axioms Unification.RegistrationCore.HorizonCollapse.mem_compat_exchange
#print axioms Unification.RegistrationCore.HorizonCollapse.card_compat_exchange
#print axioms Unification.RegistrationCore.HorizonCollapse.stepMergedBits_exchange
#print axioms Unification.RegistrationCore.HorizonCollapse.count_exchange
#print axioms Unification.RegistrationCore.HorizonCollapse.tick_iff_crossing
#print axioms Unification.RegistrationCore.HorizonCollapse.crossCount_le_boundary
#print axioms Unification.RegistrationCore.HorizonCollapse.crossCount_le_area
#print axioms Unification.RegistrationCore.HorizonCollapse.crossCount_conveyor
#print axioms Unification.RegistrationCore.HorizonCollapse.crossCount_jump
#print axioms Unification.RegistrationCore.HorizonCollapse.area_not_volume
#print axioms Unification.RegistrationCore.HorizonCollapse.logb_reach_succ_ge
#print axioms Unification.RegistrationCore.HorizonCollapse.forced_count_ge
#print axioms Unification.RegistrationCore.HorizonCollapse.inflow_lostForever
#print axioms Unification.RegistrationCore.HorizonCollapse.inflow_fresh
#print axioms Unification.RegistrationCore.HorizonCollapse.horizon_count_ge
#print axioms Unification.RegistrationCore.HorizonCollapse.horizon_links_count_ge
#print axioms Unification.RegistrationCore.HorizonCollapse.horizon_unending
#print axioms Unification.RegistrationCore.HorizonCollapse.horizon_desc_heat
#print axioms Unification.RegistrationCore.HorizonCollapse.twoWay_buffer_count_zero
#print axioms Unification.RegistrationCore.HorizonCollapse.swap_dichotomy
#print axioms Unification.RegistrationCore.HorizonCollapse.conveyor_crossing_time
#print axioms Unification.RegistrationCore.HorizonCollapse.nine_fourths_reading
#print axioms Unification.RegistrationCore.HorizonCollapse.linear_near_quadratic
#print axioms Unification.RegistrationCore.HorizonCollapse.fixed_rate_not_gain
