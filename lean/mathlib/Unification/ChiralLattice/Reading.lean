import Unification.ChiralLattice.PairedLattice
import Unification.ChiralLattice.Spectrum
import Unification.RegistrationCore

/-!
# Craig's chiral lattice read with the ontology

`docs/ONTOLOGY.md`, premises 0, 1, 2, 5, 6 and the stock-picture rows on clocks and cells.
`docs/CHIRAL_LATTICE_CENSUS.md` §5.

**Proved.**

1. **A registered pairing direction lies above the mirror threshold (`read_above_threshold`,
   `read_above_threshold_paper`).** Read the pairing direction at any nonempty set of sites of the
   paired vacuum, each with at least two directions. The energy rises by
   `δ ∑_{j ∈ S} (1 - 1/|N j|) ≥ δ/2`. Whenever `b √v / u₊ < 1/2` this exceeds the mirror threshold
   `δ b √v / u₊` of Eq. (7), whatever the fermion Hamiltonian `D₀` is; at the paper's numbers
   `b₀ √v / u₊ < 0.1598`.
2. **The Hamiltonian's parameter is not a reader's time (`labelCount_unending`, `readCount_ends`,
   `label_not_read_time`).** Any schedule of reads of the lattice's pairing directions, indexed by
   the Hamiltonian's parameter, gives a `RegistrationCore.TickCount`: the bits registered so far.
   That count ends, at `∑ⱼ log₂ |N j|`. The parameter itself, read as a count, is unending. By
   `RegistrationCore.no_shared_clock` the two share no clock.
3. **A tick is a newly read site (`read_tick_iff`).** Between two parameter values the reader's count
   advances exactly when a site with at least two directions is read for the first time.

**READING.** Each is stated once.

* *Continuous time on a spatial lattice* (premises 0, 1, 6). The `t` of `e^{-itH}` and the `t` of
  reflection positivity (`Gauge.reflection_positive`, which holds for any symmetric semigroup and
  needs no time reversal) are labels of a reversible family. What counts is registration, and each
  register keeps its own count: one per read site, additive over sites (`PairedLattice.read_energy`,
  item 3). No reader of the lattice shares a clock with the label (item 2).
* *Sites are degrees of freedom, not cells* (premise 2, the stock-picture rows on cells). Every
  theorem here and in `Gauge` holds for an arbitrary set of sites and arbitrary links, with no
  distance anywhere. The record of a full read is `∑ⱼ log₂ |N j|` bits
  (`PairedLattice.recordBits_all`): a count of degrees of freedom.
* *Chirality lives on what is not registered* (premises 5 and 6). The free lattice carries no net
  chirality (`Spectrum.net_chirality_zero`): a finite periodic record cannot hold a single
  handedness. The paper's chiral spectrum below the mirror threshold is carried by the paired
  vacuum, whose pairing directions are unread. Registering any of them takes the paired vacuum above
  the threshold (item 1). So the band where the record sees one handedness is the band where the
  pairing directions stay unregistered: the chirality the record sees is held up by
  high-dimensional content the record does not hold.
-/

noncomputable section

namespace Unification.ChiralLattice.Reading

open Matrix Finset
open Unification.MeasurementAsErasure Unification.PairingRead Unification.RegistrationCore
open Unification.ChiralLattice.PairedLattice Unification.ChiralLattice.Spectrum

variable {J : Type*} [Fintype J] [DecidableEq J] {N : J → Type*} [∀ j, Fintype (N j)]
  [∀ j, DecidableEq (N j)] [∀ j, Nonempty (N j)] {F : Type*} [Fintype F] [DecidableEq F]

omit [Fintype J] [DecidableEq J] [∀ j, DecidableEq (N j)] [∀ j, Nonempty (N j)] in
/-- A read site with at least two directions costs at least half the rotor gap. -/
theorem half_le_site {j : J} (h : 2 ≤ Fintype.card (N j)) :
    (1 : ℝ) / 2 ≤ 1 - 1 / (Fintype.card (N j) : ℝ) := by
  have h2 : (2 : ℝ) ≤ Fintype.card (N j) := by exact_mod_cast h
  have : 1 / (Fintype.card (N j) : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
  linarith

/-- **A registered pairing direction lies above the mirror threshold.** -/
theorem read_above_threshold {V : (∀ j, N j) → Matrix F F ℂ} (hV : ∀ X, (V X)ᴴ * V X = 1)
    {D₀ : Matrix F F ℂ} {Ω₀ : F → ℂ} {E₀ : ℝ} (hD : D₀ *ᵥ Ω₀ = (E₀ : ℂ) • Ω₀)
    (hΩ : star Ω₀ ⬝ᵥ Ω₀ = 1) {δ : ℝ} (hδ : 0 < δ) {b v : ℝ} (hγ : gammaOf b v < 1 / 2)
    {β : Type*} [Fintype β] [DecidableEq β] (blk : (∀ j, N j) × F → β) (S : Finset J)
    (hS : S.Nonempty) (hblk : ∀ p q, blk p = blk q ↔ ∀ k ∈ S, p.1 k = q.1 k)
    (hN : ∀ j ∈ S, 2 ≤ Fintype.card (N j)) :
    E₀ + δ * gammaOf b v < idealEnergy V D₀ δ (pinch blk (vacuumState hV hΩ).mat) := by
  rw [read_energy hV hD hΩ δ blk S hblk]
  obtain ⟨j₀, hj₀⟩ := hS
  have hnn : ∀ j ∈ S, (0 : ℝ) ≤ 1 - 1 / (Fintype.card (N j) : ℝ) :=
    fun j hj => le_trans (by norm_num) (half_le_site (hN j hj))
  have hsum : (1 : ℝ) / 2 ≤ ∑ j ∈ S, (1 - 1 / (Fintype.card (N j) : ℝ)) :=
    (half_le_site (hN j₀ hj₀)).trans (Finset.single_le_sum hnn hj₀)
  have : δ * gammaOf b v < δ * (1 / 2) := mul_lt_mul_of_pos_left hγ hδ
  nlinarith

/-- At the paper's numbers (`b₀ = 0.218`, `v = 0.19`, Eq. (S32)). -/
theorem read_above_threshold_paper {V : (∀ j, N j) → Matrix F F ℂ} (hV : ∀ X, (V X)ᴴ * V X = 1)
    {D₀ : Matrix F F ℂ} {Ω₀ : F → ℂ} {E₀ : ℝ} (hD : D₀ *ᵥ Ω₀ = (E₀ : ℂ) • Ω₀)
    (hΩ : star Ω₀ ⬝ᵥ Ω₀ = 1) {δ : ℝ} (hδ : 0 < δ)
    {β : Type*} [Fintype β] [DecidableEq β] (blk : (∀ j, N j) × F → β) (S : Finset J)
    (hS : S.Nonempty) (hblk : ∀ p q, blk p = blk q ↔ ∀ k ∈ S, p.1 k = q.1 k)
    (hN : ∀ j ∈ S, 2 ≤ Fintype.card (N j)) :
    E₀ + δ * gammaOf 0.218 0.19 < idealEnergy V D₀ δ (pinch blk (vacuumState hV hΩ).mat) :=
  read_above_threshold hV hD hΩ hδ gamma_lt_half blk S hS hblk hN

/-! ## The parameter and the reader's count -/

omit [DecidableEq J] [∀ j, DecidableEq (N j)] in
theorem logb_card_nonneg (j : J) : 0 ≤ Real.logb 2 (Fintype.card (N j)) :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos)

omit [DecidableEq J] [∀ j, DecidableEq (N j)] in
/-- The bits registered by a schedule of reads `S t`, nondecreasing in the Hamiltonian's parameter
`t`. -/
def readCount (S : ℝ → Finset J) (hS : Monotone S) : TickCount ℝ where
  count t := ∑ j ∈ S t, Real.logb 2 (Fintype.card (N j))
  mono := fun _ _ hst =>
    Finset.sum_le_sum_of_subset_of_nonneg (hS hst) fun j _ _ => logb_card_nonneg j

/-- The parameter read as a count. -/
def labelCount : TickCount ℝ := ⟨id, monotone_id⟩

theorem labelCount_unending : labelCount.Unending := fun K => ⟨K + 1, by simp [labelCount]⟩

omit [DecidableEq J] [∀ j, DecidableEq (N j)] in
/-- **Every reader's count ends**, at `∑ⱼ log₂ |N j|`. -/
theorem readCount_ends (S : ℝ → Finset J) (hS : Monotone S) : (readCount (N := N) S hS).Ends := by
  refine ⟨∑ j, Real.logb 2 (Fintype.card (N j)), ?_⟩
  rintro _ ⟨t, rfl⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => logb_card_nonneg j

omit [DecidableEq J] [∀ j, DecidableEq (N j)] in
/-- **The Hamiltonian's parameter is not a reader's time**: it shares no clock with any count of
registered pairing directions. -/
theorem label_not_read_time (S : ℝ → Finset J) (hS : Monotone S) :
    ¬ labelCount.SharedClock (readCount (N := N) S hS) :=
  no_shared_clock labelCount_unending (readCount_ends S hS)

omit [∀ j, DecidableEq (N j)] in
/-- **A tick is a newly read site** with at least two directions. -/
theorem read_tick_iff (S : ℝ → Finset J) (hS : Monotone S) {p q : ℝ} (hpq : p ≤ q) :
    0 < (readCount (N := N) S hS).elapsed p q ↔ ∃ j ∈ S q \ S p, 2 ≤ Fintype.card (N j) := by
  have hsplit : (readCount (N := N) S hS).elapsed p q =
      ∑ j ∈ S q \ S p, Real.logb 2 (Fintype.card (N j)) := by
    simp only [TickCount.elapsed, readCount]
    rw [← Finset.sum_sdiff (hS hpq)]
    ring
  rw [hsplit]
  have hpos : ∀ j : J, 0 < Real.logb 2 (Fintype.card (N j)) ↔ 2 ≤ Fintype.card (N j) := by
    intro j
    rw [Real.logb_pos_iff (by norm_num) (by exact_mod_cast Fintype.card_pos)]
    constructor
    · intro h; exact_mod_cast h
    · intro h; exact_mod_cast h
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have : ∑ j ∈ S q \ S p, Real.logb 2 (Fintype.card (N j)) ≤ 0 :=
      Finset.sum_nonpos fun j hj => le_of_not_gt fun hlt => absurd ((hpos j).mp hlt) (not_le.mpr (hc j hj))
    linarith
  · rintro ⟨j, hj, h2⟩
    exact Finset.sum_pos' (fun k _ => logb_card_nonneg k) ⟨j, hj, (hpos j).mpr h2⟩

end Unification.ChiralLattice.Reading

end

#print axioms Unification.ChiralLattice.Reading.half_le_site
#print axioms Unification.ChiralLattice.Reading.read_above_threshold
#print axioms Unification.ChiralLattice.Reading.read_above_threshold_paper
#print axioms Unification.ChiralLattice.Reading.logb_card_nonneg
#print axioms Unification.ChiralLattice.Reading.labelCount_unending
#print axioms Unification.ChiralLattice.Reading.readCount_ends
#print axioms Unification.ChiralLattice.Reading.label_not_read_time
#print axioms Unification.ChiralLattice.Reading.read_tick_iff
