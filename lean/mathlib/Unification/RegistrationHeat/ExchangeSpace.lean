import Unification.RegistrationHeat.LightSubstrate

/-!
# Space as exchange that leaves no record

Premise 18 of `docs/ONTOLOGY.md`: the spatial portion of spacetime is energy swapped around in a
mode of oscillation that leaves no record. This module models the swap in the substrate and proves
when it leaves no record, with the exact condition. No positions, metric or lattice of record cells
are used: the modes are an arbitrary index type `ι` (finite or infinite; the prime oscillators'
`Nat.Primes` is one instance), each holding one of finitely many states `S`.

**1. A cut, its description, and the record of it.** A cut sees the whole through a map
`π : Ω → R` onto a finite type: its description. `descRecord π` is the record that holds the cut's
current description and nothing else (memory `R`, update: the new description).
* `Recoverable T π`: the cut's description before the step `T` is a function of its description
  after it: the cut can undo the step from what it holds. `OneWay T π`: two states the cut tells
  apart are no longer told apart after the step. `recoverable_iff_not_oneWay` (THEOREM).
* `recoverable_of_closed` (THEOREM): if the cut's description is closed (`LightSubstrate.Closed`)
  and its own law `TR` is injective, the step is recoverable.
* `stepMergedBits_zero_eq_zero` (THEOREM): no record merges anything at step `0`.
* `desc_tick_iff` (THEOREM): the description record's count advances at step `k + 1` exactly when
  two histories that the cut told apart at step `k` are no longer told apart at step `k + 1`.
  `desc_tick_iff_oneWay`: for a whole that is onto (in particular a reversible whole), exactly
  when the step is `OneWay` for the cut. `desc_count_zero_iff`: the count is zero at every step
  exactly when the step is not one-way, i.e. (`recoverable_iff_not_oneWay`) exactly when the cut
  can undo it.

**2. Exchange.** `exchange σ`, for a permutation `σ` of the modes, moves the content of mode `j`
to mode `σ j`. It is a bijection of the whole (`exchangeWhole`), a swap of two modes is its own
inverse (`swap_involutive`), and for one energy function shared by all modes the total energy is
conserved (`energy_conserved`; in a region the exchange maps onto itself,
`region_energy_conserved`).
* `exchange_conserves_iff` (THEOREM): when each mode has its own energy function (ground state at
  zero), the exchange conserves the energy of every configuration exactly when it moves content
  only between modes with the same energy function. `no_exchange_of_injective`: if no two modes
  share an energy function, the identity is the only energy-conserving exchange. In the prime
  oscillators every character has its own frequency (`PrimeDuality.frequency_injective`), and
  section M's `tied_conserved` is the same fact for unitaries: exchange in the sense of premise 18
  moves energy among copies of one frequency, never between distinct prime characters. A cut that
  keeps a set of primes registers every copy of a character or none, so no exchange ever crosses
  it; the cut that a horizon makes must divide the copies.
* `region_closed`, `region_recoverable` (THEOREMS): if the exchange maps a finite region `Q` onto
  itself, the region's description is closed under it with an injective law, so the step is
  recoverable for the region.
* `region_count_zero` (THEOREM, "the spatial portion leaves no record"): for every permutation that
  maps `Q` onto itself, however many modes it moves and whatever energies it carries between them,
  the record of the region's description has count zero at every step, and its Landauer ledger
  exports no heat over any stretch (`region_heat_zero`).
* `outside_closed`, `outside_adds_no_ticks`, `outside_blind` (THEOREMS): for a cut whose modes the
  exchange does not touch, every record that reads the cut (any finite memory, any update) has the
  count it would have if nothing moved, and two states that differ only off the cut give every
  such record the same history (`LightSubstrate.record_blind_iff`, `closed_blind`).

The exact condition, in words: for the record of a cut's description, an exchange keeps no count
exactly when the cut can undo it from what it holds (`desc_count_zero_iff`); this holds when both
partners of every exchange the cut reads lie in the cut (`region_count_zero`) or neither does
(`outside_adds_no_ticks`). What happens when one partner lies in the cut and the other beyond it
is `HorizonCollapse`.

**INPUT.** That the spatial portion of spacetime is exchange of this kind is premise 18; it is not
derived here. A permutation of mode contents is the simplest energy-conserving reversible
exchange; it is the model, not a theorem about a given physical field.
-/

namespace Unification.RegistrationCore.ExchangeSpace

open TimeFromReversibleWhole Finset LightSubstrate

noncomputable section

/-! ## 1. A cut, its description, and the record of it -/

section Description

variable {Omega R : Type*}

/-- The record that holds the cut's current description and nothing else: memory `R`, and each
step writes the description it now observes. -/
def descRecord [Fintype R] (π : Omega → R) : FiniteCut Omega R R := ⟨π, fun _ o => o⟩

/-- The step `T` is **recoverable** for the cut `π`: the cut's description before the step is a
function of its description after it. The cut can undo the step from what it holds. -/
def Recoverable (T : Omega → Omega) (π : Omega → R) : Prop :=
  ∃ g : R → R, ∀ w, g (π (T w)) = π w

/-- The step `T` is **one-way** for the cut `π`: two states the cut tells apart are no longer told
apart by the cut after the step. -/
def OneWay (T : Omega → Omega) (π : Omega → R) : Prop :=
  ∃ w w', π w ≠ π w' ∧ π (T w) = π (T w')

/-- **THEOREM**. A step is recoverable for a cut exactly when it is not one-way for it. -/
theorem recoverable_iff_not_oneWay [Nonempty R] (T : Omega → Omega) (π : Omega → R) :
    Recoverable T π ↔ ¬ OneWay T π := by
  classical
  constructor
  · rintro ⟨g, hg⟩ ⟨w, w', hne, heq⟩
    exact hne (by rw [← hg w, ← hg w', heq])
  · intro h
    refine ⟨fun r => if hr : ∃ v, π (T v) = r then π hr.choose else Classical.arbitrary R,
      fun w => ?_⟩
    have hr : ∃ v, π (T v) = π (T w) := ⟨w, rfl⟩
    simp only [hr, dite_true]
    by_contra hne
    exact h ⟨_, _, hne, hr.choose_spec⟩

/-- **THEOREM**. If the cut's description is closed under the whole with an injective law, the
step is recoverable for the cut. -/
theorem recoverable_of_closed [Nonempty R] {W : ForwardWhole Omega} {π : Omega → R} {TR : R → R}
    (h : Closed W π TR) (hTR : Function.Injective TR) : Recoverable W.T π :=
  ⟨Function.invFun TR, fun w => by rw [h w, Function.leftInverse_invFun hTR]⟩

theorem elapsed_succ {O M : Type*} [Fintype M] (W : ForwardWhole Omega) (C : FiniteCut Omega O M)
    (m₀ : M) (k : ℕ) : (cutCount W C m₀).elapsed k (k + 1) = stepMergedBits W C m₀ k := by
  simp [TickCount.elapsed, cutCount, updateCutTime_succ]

theorem count_eq_sum {O M : Type*} [Fintype M] (W : ForwardWhole Omega) (C : FiniteCut Omega O M)
    (m₀ : M) (t : ℕ) : (cutCount W C m₀).count t = ∑ k ∈ range t, stepMergedBits W C m₀ k := rfl

/-- **THEOREM**. No record merges anything at step `0`: its memory is the initial state. -/
theorem stepMergedBits_zero_eq_zero {O M : Type*} [Fintype M] (W : ForwardWhole Omega)
    (C : FiniteCut Omega O M) (m₀ : M) : stepMergedBits W C m₀ 0 = 0 := by
  refine (stepMergedBits_eq_zero_iff W C m₀ 0).2 fun o _ => ?_
  intro a ha b hb _
  rw [Finset.mem_coe, mem_compatibleMem] at ha hb
  obtain ⟨_, rfl, _⟩ := ha
  obtain ⟨_, rfl, _⟩ := hb
  rfl

variable [Fintype R]

theorem desc_record_succ (W : ForwardWhole Omega) (π : Omega → R) (m₀ : R) (k : ℕ) (w : Omega) :
    recordAtF W (descRecord π) m₀ (k + 1) w = π (W.T^[k] w) :=
  recordAtF_overwrite (descRecord π) (fun _ _ => rfl) m₀ k w

/-- The compatible memory states of the description record at step `k + 1`: the cut's
descriptions at step `k` of the histories whose description at step `k + 1` is `o`. -/
theorem mem_compat_desc_succ (W : ForwardWhole Omega) (π : Omega → R) (m₀ : R) (k : ℕ)
    (o m : R) : m ∈ compatibleMem W (descRecord π) m₀ (k + 1) o ↔
      ∃ w, π (W.T^[k] w) = m ∧ π (W.T^[k + 1] w) = o := by
  rw [mem_compatibleMem]
  simp only [desc_record_succ]
  rfl

/-- **THEOREM** (a tick of the description record). The record of the cut's description merges
at step `k + 1` exactly when two histories the cut told apart at step `k` are no longer told apart
at step `k + 1`. -/
theorem desc_tick_iff (W : ForwardWhole Omega) (π : Omega → R) (m₀ : R) (k : ℕ) :
    0 < (cutCount W (descRecord π) m₀).elapsed (k + 1) (k + 1 + 1) ↔
      ∃ w w', π (W.T^[k] w) ≠ π (W.T^[k] w') ∧ π (W.T^[k + 1] w) = π (W.T^[k + 1] w') := by
  rw [tick_iff_collapse]
  constructor
  · rintro ⟨o, _, hnot⟩
    by_contra hall
    apply hnot
    intro a ha b hb _
    rw [Finset.mem_coe, mem_compat_desc_succ] at ha hb
    obtain ⟨w, rfl, hw⟩ := ha
    obtain ⟨w', rfl, hw'⟩ := hb
    by_contra hne
    exact hall ⟨w, w', hne, hw.trans hw'.symm⟩
  · rintro ⟨w, w', hne, heq⟩
    refine ⟨π (W.T^[k + 1] w), ⟨w, rfl⟩, fun hinj => hne ?_⟩
    exact hinj (by rw [Finset.mem_coe, mem_compat_desc_succ]; exact ⟨w, rfl, rfl⟩)
      (by rw [Finset.mem_coe, mem_compat_desc_succ]; exact ⟨w', rfl, heq.symm⟩) rfl

/-- **THEOREM** (one-way ⇔ registration, for the cut's description). For a whole whose step is
onto (in particular every reversible whole), the description record's count advances at step
`k + 1` exactly when the step is one-way for the cut. -/
theorem desc_tick_iff_oneWay (W : ForwardWhole Omega) (hs : Function.Surjective W.T)
    (π : Omega → R) (m₀ : R) (k : ℕ) :
    0 < (cutCount W (descRecord π) m₀).elapsed (k + 1) (k + 1 + 1) ↔ OneWay W.T π := by
  rw [desc_tick_iff]
  constructor
  · rintro ⟨w, w', hne, heq⟩
    refine ⟨_, _, hne, ?_⟩
    rwa [Function.iterate_succ_apply', Function.iterate_succ_apply'] at heq
  · rintro ⟨v, v', hne, heq⟩
    obtain ⟨w, rfl⟩ := hs.iterate k v
    obtain ⟨w', rfl⟩ := hs.iterate k v'
    refine ⟨w, w', hne, ?_⟩
    rwa [Function.iterate_succ_apply', Function.iterate_succ_apply']

/-- **THEOREM** (the exact condition). For a whole whose step is onto, the description record's
count is zero at every step exactly when the step is not one-way for the cut. -/
theorem desc_count_zero_iff (W : ForwardWhole Omega) (hs : Function.Surjective W.T)
    (π : Omega → R) (m₀ : R) :
    (∀ t, (cutCount W (descRecord π) m₀).count t = 0) ↔ ¬ OneWay W.T π := by
  constructor
  · intro h hw
    have h1 := (desc_tick_iff_oneWay W hs π m₀ 0).2 hw
    simp [TickCount.elapsed, h] at h1
  · intro hno t
    rw [count_eq_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    cases k with
    | zero => exact stepMergedBits_zero_eq_zero W _ m₀
    | succ k =>
      have hnn := stepMergedBits_nonneg W (descRecord π) m₀ (k + 1)
      rcases hnn.lt_or_eq with hlt | heq
      · rw [← elapsed_succ] at hlt
        exact absurd ((desc_tick_iff_oneWay W hs π m₀ k).1 hlt) hno
      · exact heq.symm

/-- **THEOREM**. For a whole whose step is onto, a recoverable step leaves the description
record's count at zero at every step. -/
theorem desc_count_zero_of_recoverable [Nonempty R] (W : ForwardWhole Omega)
    (hs : Function.Surjective W.T) {π : Omega → R} (h : Recoverable W.T π) (m₀ : R) (t : ℕ) :
    (cutCount W (descRecord π) m₀).count t = 0 :=
  (desc_count_zero_iff W hs π m₀).2 ((recoverable_iff_not_oneWay W.T π).1 h) t

end Description

/-! ## 2. Exchange: energy moved between modes by a permutation -/

section Exchange

variable {ι S : Type*}

/-- **The exchange** by a permutation `σ` of the modes: the content of mode `j` moves to mode
`σ j`. -/
def exchange (σ : Equiv.Perm ι) : (ι → S) ≃ (ι → S) where
  toFun x := fun i => x (σ.symm i)
  invFun x := fun i => x (σ i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

theorem exchange_apply (σ : Equiv.Perm ι) (x : ι → S) (i : ι) : exchange σ x i = x (σ.symm i) :=
  rfl

/-- The exchange as a reversible whole. -/
def exchangeWhole (σ : Equiv.Perm ι) : ReversibleWhole (ι → S) := ⟨exchange σ⟩

theorem exchangeWhole_surjective (σ : Equiv.Perm ι) :
    Function.Surjective (exchangeWhole (S := S) σ).toForwardWhole.T :=
  (exchange σ).surjective

/-- **THEOREM**. A swap of two modes is its own inverse: nothing is lost, and doing it twice
restores every mode. -/
theorem swap_involutive [DecidableEq ι] (i j : ι) :
    Function.Involutive (exchange (S := S) (Equiv.swap i j)) := by
  intro x; funext k; simp [exchange_apply]

/-- **THEOREM**. The swap moves the content of each of the two modes to the other. -/
theorem swap_moves [DecidableEq ι] (i j : ι) (x : ι → S) :
    exchange (Equiv.swap i j) x i = x j ∧ exchange (Equiv.swap i j) x j = x i := by
  simp [exchange_apply]

/-- **THEOREM** (energy is conserved). For any energy `e` of a mode state, the exchange keeps the
total energy of a finite set of modes. -/
theorem energy_conserved [Fintype ι] (σ : Equiv.Perm ι) (e : S → ℝ) (x : ι → S) :
    ∑ i, e (exchange σ x i) = ∑ i, e (x i) :=
  Equiv.sum_comp σ.symm (fun i => e (x i))

/-- **THEOREM** (which modes can exchange). Let each mode `i` have its own energy `e i` of its
state, with a common ground state `s₀` of energy zero. The exchange by `σ` conserves the total
energy of every configuration exactly when it only moves content between modes with the same
energy function: `e (σ j) = e j` for every `j`. -/
theorem exchange_conserves_iff [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) (e : ι → S → ℝ)
    (s₀ : S) (h₀ : ∀ i, e i s₀ = 0) :
    (∀ x : ι → S, ∑ i, e i (exchange σ x i) = ∑ i, e i (x i)) ↔ ∀ j, e (σ j) = e j := by
  constructor
  · intro h j
    funext s
    let x : ι → S := Function.update (fun _ => s₀) j s
    have hx := h x
    have hL : ∑ i, e i (exchange σ x i) = e (σ j) s := by
      rw [← Equiv.sum_comp σ]
      simp only [exchange_apply, Equiv.symm_apply_apply]
      rw [Finset.sum_eq_single j]
      · simp [x]
      · intro b _ hb; simp [x, hb, h₀]
      · simp
    have hR : ∑ i, e i (x i) = e j s := by
      rw [Finset.sum_eq_single j]
      · simp [x]
      · intro b _ hb; simp [x, hb, h₀]
      · simp
    rw [hL, hR] at hx
    exact hx
  · intro h x
    rw [← Equiv.sum_comp σ]
    simp only [exchange_apply, Equiv.symm_apply_apply, h]

/-- **THEOREM** (no exchange among modes of distinct frequencies). If no two modes have the same
energy function (in the prime oscillators every mode has its own frequency,
`PrimeDuality.frequency_injective`), the only exchange that conserves the energy of every
configuration is the identity. Exchange needs modes of equal frequency: copies of one mode. -/
theorem no_exchange_of_injective [Fintype ι] [DecidableEq ι] {σ : Equiv.Perm ι} {e : ι → S → ℝ}
    (he : Function.Injective e) (s₀ : S) (h₀ : ∀ i, e i s₀ = 0)
    (h : ∀ x : ι → S, ∑ i, e i (exchange σ x i) = ∑ i, e i (x i)) : σ = 1 := by
  ext j
  exact he ((exchange_conserves_iff σ e s₀ h₀).1 h j)

/-- The exchange maps the region `Q` onto itself. -/
def Preserves (σ : Equiv.Perm ι) (Q : Finset ι) : Prop := ∀ i, σ i ∈ Q ↔ i ∈ Q

theorem Preserves.symm_mem {σ : Equiv.Perm ι} {Q : Finset ι} (h : Preserves σ Q) (i : ι) :
    σ.symm i ∈ Q ↔ i ∈ Q := by
  have := h (σ.symm i); simp only [Equiv.apply_symm_apply] at this; exact this.symm

/-- **THEOREM**. In a region the exchange maps onto itself, the energy of the region is conserved,
for any number of modes outside it (the whole may be infinite). -/
theorem region_energy_conserved {σ : Equiv.Perm ι} {Q : Finset ι} (h : Preserves σ Q)
    (e : S → ℝ) (x : ι → S) : ∑ i ∈ Q, e (exchange σ x i) = ∑ i ∈ Q, e (x i) := by
  refine Finset.sum_nbij' σ.symm σ (fun i hi => (h.symm_mem i).2 hi) (fun i hi => (h i).2 hi)
    (fun i _ => by simp) (fun i _ => by simp) (fun i _ => rfl)

/-- The description of the region `Q`: the states of its modes. -/
def restrict (Q : Finset ι) (x : ι → S) : Q → S := fun i => x i

/-- The region's own law under an exchange that maps it onto itself. -/
def regionLaw {σ : Equiv.Perm ι} {Q : Finset ι} (h : Preserves σ Q) (m : Q → S) : Q → S :=
  fun i => m ⟨σ.symm i, (h.symm_mem i).2 i.2⟩

/-- **THEOREM**. The region's description is closed under an exchange that maps it onto itself. -/
theorem region_closed {σ : Equiv.Perm ι} {Q : Finset ι} (h : Preserves σ Q) :
    Closed (exchangeWhole (S := S) σ).toForwardWhole (restrict Q) (regionLaw h) :=
  fun _ => rfl

theorem regionLaw_injective {σ : Equiv.Perm ι} {Q : Finset ι} (h : Preserves σ Q) :
    Function.Injective (regionLaw (S := S) h) := by
  intro m m' hm
  funext i
  have := congrFun hm ⟨σ i, (h i).2 i.2⟩
  simpa [regionLaw] using this

/-- **THEOREM**. An exchange that maps the region onto itself is recoverable for the region. -/
theorem region_recoverable [Nonempty S] {σ : Equiv.Perm ι} {Q : Finset ι} (h : Preserves σ Q) :
    Recoverable (exchangeWhole (S := S) σ).toForwardWhole.T (restrict Q) :=
  recoverable_of_closed (region_closed h) (regionLaw_injective h)

/-- **THEOREM** (the spatial portion leaves no record). For every permutation of the modes that
maps the finite region `Q` onto itself (however many modes it moves, whatever energies it carries
between them), the record of the region's description has count zero at every step. -/
theorem region_count_zero [Fintype S] [DecidableEq ι] [Nonempty S] {σ : Equiv.Perm ι}
    {Q : Finset ι} (h : Preserves σ Q) (m₀ : Q → S) (t : ℕ) :
    (cutCount (exchangeWhole (S := S) σ).toForwardWhole (descRecord (restrict Q)) m₀).count t = 0 :=
  desc_count_zero_of_recoverable _ (exchangeWhole_surjective σ) (region_recoverable h) m₀ t

/-- **THEOREM** (and pays nothing). The same record's Landauer ledger exports no heat over any
stretch. -/
theorem region_heat_zero [Fintype S] [DecidableEq ι] [Nonempty S] [DecidableEq S]
    (bath : Landauer.ThermalBath) {ħ : ℝ} (hħ : 0 < ħ) {σ : Equiv.Perm ι} {Q : Finset ι}
    (h : Preserves σ Q) (m₀ : Q → S) {p q : ℕ} (hpq : p ≤ q) :
    (cutHeat bath hħ (exchangeWhole (S := S) σ).toForwardWhole
        (descRecord (restrict Q)) m₀).heat q -
      (cutHeat bath hħ (exchangeWhole (S := S) σ).toForwardWhole
        (descRecord (restrict Q)) m₀).heat p = 0 :=
  (cutHeat bath hħ _ _ m₀).paid_only_registered p q hpq (by
    show (cutCount _ (descRecord (restrict Q)) m₀).elapsed p q = 0
    simp [TickCount.elapsed, region_count_zero h m₀])

/-- **THEOREM**. A cut whose modes the exchange does not move has a description closed under the
exchange with the identity law. -/
theorem outside_closed {σ : Equiv.Perm ι} {P : Finset ι} (hfix : ∀ i ∈ P, σ i = i) :
    Closed (exchangeWhole (S := S) σ).toForwardWhole (restrict P) id := by
  intro x
  funext i
  have h1 : σ.symm i = i := by
    have := hfix i i.2
    rw [Equiv.symm_apply_eq]; exact this.symm
  simp [exchangeWhole, ReversibleWhole.toForwardWhole, restrict, exchange_apply, h1]

theorem restrict_surjective [Nonempty S] (P : Finset ι) :
    Function.Surjective (restrict (S := S) P) := by
  classical
  intro m
  refine ⟨fun i => if hi : i ∈ P then m ⟨i, hi⟩ else Classical.arbitrary S, ?_⟩
  funext i
  simp [restrict, i.2]

/-- **THEOREM** (the exchange adds no tick to a cut that does not read it). For a cut whose modes
the exchange does not move, every record that reads the cut (any finite memory, any update) keeps
on the exchanging whole the count it keeps on a whole in which nothing moves. -/
theorem outside_adds_no_ticks [Nonempty S] {O M : Type*} [Fintype M] {σ : Equiv.Perm ι}
    {P : Finset ι} (hfix : ∀ i ∈ P, σ i = i) (C : FiniteCut (P → S) O M) (m₀ : M) :
    cutCount (exchangeWhole (S := S) σ).toForwardWhole (pull C (restrict P)) m₀ =
      cutCount ⟨id⟩ C m₀ :=
  light_adds_no_ticks (outside_closed hfix) (restrict_surjective P) C m₀

/-- **THEOREM** (blind to what is moved). For a cut whose modes the exchange does not move, two
states of the whole that agree on the cut give every record that reads the cut the same history
at every step, however they differ elsewhere and whatever the exchange moves there. -/
theorem outside_blind {σ : Equiv.Perm ι} {P : Finset ι} (hfix : ∀ i ∈ P, σ i = i)
    {x x' : ι → S} (hx : restrict P x = restrict P x') :
    ∀ (O M : Type) [Fintype M] (C : FiniteCut (P → S) O M) (m₀ : M) (t : ℕ),
      recordAtF (exchangeWhole σ).toForwardWhole (pull C (restrict P)) m₀ t x =
        recordAtF (exchangeWhole σ).toForwardWhole (pull C (restrict P)) m₀ t x' := by
  have hk := closed_blind (outside_closed (S := S) hfix) hx
  exact ((record_blind_iff _ (restrict P) x x').1.2 ((record_blind_iff _ _ x x').2.2 hk))

end Exchange

end

end Unification.RegistrationCore.ExchangeSpace

#print axioms Unification.RegistrationCore.ExchangeSpace.recoverable_iff_not_oneWay
#print axioms Unification.RegistrationCore.ExchangeSpace.recoverable_of_closed
#print axioms Unification.RegistrationCore.ExchangeSpace.stepMergedBits_zero_eq_zero
#print axioms Unification.RegistrationCore.ExchangeSpace.desc_tick_iff
#print axioms Unification.RegistrationCore.ExchangeSpace.desc_tick_iff_oneWay
#print axioms Unification.RegistrationCore.ExchangeSpace.desc_count_zero_iff
#print axioms Unification.RegistrationCore.ExchangeSpace.desc_count_zero_of_recoverable
#print axioms Unification.RegistrationCore.ExchangeSpace.swap_involutive
#print axioms Unification.RegistrationCore.ExchangeSpace.swap_moves
#print axioms Unification.RegistrationCore.ExchangeSpace.energy_conserved
#print axioms Unification.RegistrationCore.ExchangeSpace.exchange_conserves_iff
#print axioms Unification.RegistrationCore.ExchangeSpace.no_exchange_of_injective
#print axioms Unification.RegistrationCore.ExchangeSpace.region_energy_conserved
#print axioms Unification.RegistrationCore.ExchangeSpace.region_closed
#print axioms Unification.RegistrationCore.ExchangeSpace.region_recoverable
#print axioms Unification.RegistrationCore.ExchangeSpace.region_count_zero
#print axioms Unification.RegistrationCore.ExchangeSpace.region_heat_zero
#print axioms Unification.RegistrationCore.ExchangeSpace.outside_adds_no_ticks
#print axioms Unification.RegistrationCore.ExchangeSpace.outside_blind
