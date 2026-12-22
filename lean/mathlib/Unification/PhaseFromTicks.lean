import Unification.IsotropyFromSync
import Unification.MergingRecord

/-!
# Phase-distinct registrations from ticks

Premises (`docs/ONTOLOGY.md`): 0 (a registration is a collapse: histories it cannot tell apart
are one entry), 6 (two registrations share time only as far as they register each other), 17 (no
separate parts), 25 (upstream there are only phases and frequency ratios). Nothing here has a
position, a side length, a metric or a global step.

`IsotropyFromSync` leaves one NAMED HYPOTHESIS, `PhaseDistinct`: the registrations correspond one
to one with the combinations of phases along the `d` directions. This module splits it.

**Injective half: a definition, not a hypothesis.** The record's readout `φ` sends each history to
its phase combination. A registration is a value the readout writes (`MergingRecord.written`), so
two histories with the same phase in every direction are one registration, and two distinct
registrations differ in some phase. Identifying distinct histories is a tick
(`MergingRecord.readout_tick_of_merge`, from `RegistrationCore.tick_iff_collapse`). The map from
registrations to phase combinations is the inclusion, injective by construction.

**Surjective half: the remaining registration condition.** `TickClosed`: for every registration
and every direction, the phase one tick further along that direction is also a registration.
READING: along a direction the phases are the orbit of one tick (`IsotropyFromSync`); the next
phase of the orbit is reached by a registration's own tick, and premise 6 makes it a registration
of the record only if the record registers it. THEOREM `phaseDistinct_iff_tickClosed`:
`PhaseDistinct` holds iff `TickClosed` (for a record with at least one history). So
`PhaseDistinct` is exactly this local condition: one neighbour per registration per direction,
`d` conditions per registration, no count of the whole record.

**Independence of directions is what carries it.** THEOREM `eq_univ_of_closure`: a nonempty set
of phase combinations closed under ticks `v X` is everything when the ticks generate the phase
group. Axis ticks (each direction's tick moves only its own phase) generate it (`axis_closure`).
THEOREM `locked`: two directions whose ticks are locked (one tick moves both phases) leave a
nonempty closed record, the diagonal, that is not every combination: `PhaseDistinct` fails. A
lock is a rational relation among the directions' frequencies; fewer locks give more dimensions
(`ClockCost.fewer_locks_more_dimension`). So the condition is: `d` unlocked ticks, frequency rank
`d` in the phase group.

**With synchronisation.** THEOREM `isotropy_of_ticks`: if each registration's own count is its
class (the histories it merges, `MergingRecord.fibre`), the record is synchronised, and
`TickClosed`, then `V = T^d` and `T^(d+1)` is the number of histories, with no `PhaseDistinct`
hypothesis.

**Witness on the job's histories, every scale.** THEOREM `witness`: for every `s > 0`, the
`n³` triples of the `n × n` job at `n = s⁴`, read out by each slot's index modulo `L = s³`: the
readout is `TickClosed`, every registration merges `s³` triples (equal classes from the readout
being additive, no `UniformCover` hypothesis), the record is synchronised, `V = s⁹ = T³`,
`V T = n³`. COMPARISON: this readout is a cover of the triples, not a bilinear decomposition of
rank `s⁹`; a decomposition with this cover at any `n` would give the matrix-multiplication
exponent `ω ≤ 9/4`, which is not known.
-/

namespace Unification.PhaseFromTicks

open Finset Unification.IsotropyFromSync Unification.MergingRecord
open scoped Pointwise

variable {d : ℕ} {L : Fin d → ℕ} [∀ X, NeZero (L X)]

/-- Phase combinations along the `d` directions: the phase along `X` is a power of one tick of
order `L X`. -/
abbrev Phase (L : Fin d → ℕ) := (X : Fin d) → ZMod (L X)

/-- `S` is closed under the ticks `v`: from any combination in `S`, one tick `v X` stays in `S`. -/
def TickClosedBy (v : Fin d → Phase L) (S : Set (Phase L)) : Prop :=
  ∀ c ∈ S, ∀ X, c + v X ∈ S

/-- The axis tick along `X`: it advances the phase along `X` by one and no other. -/
def axis (L : Fin d → ℕ) (X : Fin d) : Phase L := Pi.single X 1

/-- **Registration condition**. Every registration's neighbour one tick along every direction is
a registration. -/
def TickClosed (S : Set (Phase L)) : Prop := TickClosedBy (axis L) S

/-- The steps that keep `S` inside itself. -/
def stepMonoid (S : Set (Phase L)) : AddSubmonoid (Phase L) where
  carrier := {g | ∀ c ∈ S, c + g ∈ S}
  zero_mem' := fun c hc => by simpa using hc
  add_mem' := fun {_ b} ha hb c hc => by rw [← add_assoc]; exact hb _ (ha c hc)

theorem neg_mem_of_finite (M : AddSubmonoid (Phase L)) {v : Phase L} (hv : v ∈ M) : -v ∈ M := by
  have hpos := (isOfFinAddOrder_of_finite v).addOrderOf_pos
  have : -v = (addOrderOf v - 1) • v := by
    rw [eq_comm, ← add_eq_zero_iff_eq_neg, ← succ_nsmul, Nat.sub_add_cancel hpos,
      addOrderOf_nsmul_eq_zero]
  rw [this]; exact M.nsmul_mem hv _

/-- **THEOREM**. A nonempty set of phase combinations closed under ticks that generate the phase
group is every combination. A tick of finite order runs backwards by running forwards, so no
inverse tick is assumed. -/
theorem eq_univ_of_closure {v : Fin d → Phase L} (hgen : AddSubgroup.closure (Set.range v) = ⊤)
    {S : Set (Phase L)} (hne : S.Nonempty) (h : TickClosedBy v S) : S = Set.univ := by
  have hsub : AddSubmonoid.closure (Set.range v ∪ -Set.range v) ≤ stepMonoid S := by
    rw [AddSubmonoid.closure_le]
    rintro g (⟨X, rfl⟩ | ⟨X, hX⟩)
    · exact fun c hc => h c hc X
    · have := neg_mem_of_finite (stepMonoid S) (v := v X) (fun c hc => h c hc X)
      rwa [hX, neg_neg] at this
  obtain ⟨c, hc⟩ := hne
  refine Set.eq_univ_of_forall fun g => ?_
  have hg : g - c ∈ stepMonoid S := by
    apply hsub
    rw [← AddSubgroup.closure_toAddSubmonoid, hgen]; trivial
  simpa using hg c hc

/-- Every combination is a sum of axis ticks. -/
theorem sum_axis (g : Phase L) : g = ∑ X, (g X).val • axis L X := by
  ext1 Y
  rw [Finset.sum_apply, Finset.sum_eq_single Y]
  · rw [Pi.smul_apply, axis, Pi.single_eq_same, nsmul_one, ZMod.natCast_zmod_val]
  · intro X _ hXY; simp [axis, Ne.symm hXY]
  · simp

/-- **THEOREM**. Axis ticks generate the phase group. -/
theorem axis_closure : AddSubgroup.closure (Set.range (axis L)) = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  rw [sum_axis g]
  exact AddSubgroup.sum_mem _ fun X _ =>
    AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self X)) _

/-- **THEOREM**. A nonempty tick-closed set of combinations is every combination. -/
theorem eq_univ_of_tickClosed {S : Set (Phase L)} (hne : S.Nonempty) (h : TickClosed S) :
    S = Set.univ :=
  eq_univ_of_closure axis_closure hne h

/-- **THEOREM** (locked directions). Two directions of extent `L ≥ 2` whose ticks are locked,
each moving both phases: the diagonal is nonempty and closed, and not every combination. -/
theorem locked {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ S : Set (Phase (fun _ : Fin 2 => L)), S.Nonempty ∧
      TickClosedBy (fun _ => fun _ => 1) S ∧ S ≠ Set.univ := by
  have : Fact (1 < L) := ⟨by omega⟩
  refine ⟨{c | c 0 = c 1}, ⟨0, rfl⟩, fun c (hc : c 0 = c 1) _ =>
    show c 0 + 1 = c 1 + 1 by rw [hc], fun h => ?_⟩
  have : (Pi.single 0 1 : Phase (fun _ : Fin 2 => L)) ∈ {c | c 0 = c 1} := h ▸ Set.mem_univ _
  simp at this

/-! ## The record's registrations -/

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- Combinations as `Fin` tuples, the form `IsotropyFromSync.PhaseDistinct` uses. -/
def finPhase (L : Fin d → ℕ) [∀ X, NeZero (L X)] : Phase L ≃ ((X : Fin d) → Fin (L X)) :=
  Equiv.piCongrRight fun X => (ZMod.finEquiv (L X)).toEquiv.symm

omit [DecidableEq H] in
/-- **THEOREM**. For a record with at least one history, its registrations (the combinations its
readout writes) are phase-distinct iff they are tick-closed. -/
theorem phaseDistinct_iff_tickClosed [Nonempty H] (φ : H → Phase L) :
    Nonempty (PhaseDistinct (written φ) L) ↔ TickClosed (written φ : Set (Phase L)) := by
  constructor
  · rintro ⟨P⟩
    have hcard : (written φ).card = (Finset.univ : Finset (Phase L)).card := by
      rw [← Fintype.card_coe, Fintype.card_congr (P.phase.trans (finPhase L).symm), card_univ]
    rw [Finset.eq_univ_of_card _ hcard]
    intro c _ X; simp
  · intro h
    have hne : (written φ : Set (Phase L)).Nonempty :=
      ⟨φ (Classical.arbitrary H), by simp [written]⟩
    have hu : written φ = Finset.univ := by
      rw [← Finset.coe_eq_univ]; exact eq_univ_of_tickClosed hne h
    exact ⟨⟨(Equiv.subtypeUnivEquiv (fun c => hu ▸ Finset.mem_univ c)).trans (finPhase L)⟩⟩

/-- A registration's own count: the histories it merges. -/
def classSize (φ : H → Phase L) (r : written φ) : ℕ := (fibre φ r).card

theorem classSize_pos (φ : H → Phase L) (r : written φ) : 0 < classSize φ r :=
  Finset.card_pos.2 (mem_written_iff.1 r.2)

/-- **THEOREM** (isotropy from ticks). A tick-closed record whose registrations, counting their
own classes, are synchronised in `d ≥ 1` directions has `V = T^d` and `T^(d+1)` histories. -/
theorem isotropy_of_ticks [Nonempty H] (hd : 0 < d) {φ : H → Phase L}
    (hcl : TickClosed (written φ : Set (Phase L))) {ζ : Fin d → ℂ}
    (hζ : ∀ X, IsPrimitiveRoot (ζ X) (L X)) (hsync : Synchronised L ζ (classSize φ))
    (r : written φ) :
    registrations φ = classSize φ r ^ d ∧ classSize φ r ^ (d + 1) = Fintype.card H := by
  obtain ⟨P⟩ := (phaseDistinct_iff_tickClosed φ).2 hcl
  have hL : ∀ X, 0 < L X := fun X => Nat.pos_of_ne_zero (NeZero.ne (L X))
  have hT := classSize_pos φ
  have hV : Fintype.card (written φ) = registrations φ := by
    rw [Fintype.card_coe]; rfl
  refine ⟨hV ▸ isotropy P hζ hL hT hsync r, cover P hζ hL hT hsync r ?_⟩
  rw [hV, card_eq_registrations_mul (T := classSize φ r) fun c hc =>
    shared_step hd hζ hL hT hsync ⟨c, hc⟩ r]

/-! ## Witness: the job's triples at every scale -/

/-- An additive readout has equal classes: every written class is the class of `0` moved. -/
theorem fibre_card_hom {G K : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup K] [Fintype K] [DecidableEq K] (f : G →+ K) {c : K} (hc : c ∈ written f) :
    (fibre f c).card = (fibre f 0).card := by
  obtain ⟨x₀, -, rfl⟩ := Finset.mem_image.1 hc
  refine Finset.card_nbij' (· - x₀) (· + x₀) ?_ ?_ ?_ ?_ <;> intro x hx <;>
    simp_all [fibre]

/-- The readout of the `n × n` job at `n = s⁴`: each slot's index modulo `L = s³`. -/
def blockReadout (s : ℕ) : (Fin 3 → ZMod (s ^ 4)) →+ Phase (fun _ : Fin 3 => s ^ 3) :=
  AddMonoidHom.compLeft (ZMod.castHom (pow_dvd_pow s (by norm_num : 3 ≤ 4)) _).toAddMonoidHom
    (Fin 3)

/-- **THEOREM** (witness). For every `s > 0`: the readout of the job's `n³ = s¹²` triples by
each index modulo `s³` is tick-closed, every registration merges `s³` triples, the record is
synchronised with tick `exp(2πi/s³)` along each slot, and `V = s⁹ = T³`, `T⁴ = n³`. -/
theorem witness (s : ℕ) [NeZero s] :
    let φ := blockReadout s
    TickClosed (written φ : Set (Phase (fun _ : Fin 3 => s ^ 3))) ∧
      (∀ r, classSize φ r = s ^ 3) ∧
      Synchronised (fun _ : Fin 3 => s ^ 3)
        (fun _ => Complex.exp (2 * Real.pi * Complex.I / (s ^ 3 : ℕ))) (classSize φ) ∧
      registrations φ = (s ^ 3) ^ 3 ∧ (s ^ 3) ^ 4 = Fintype.card (Fin 3 → ZMod (s ^ 4)) := by
  intro φ
  have hs : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have hsurj : Function.Surjective φ := fun c =>
    ⟨fun X => (ZMod.castHom_surjective (pow_dvd_pow s (by norm_num : 3 ≤ 4)) (c X)).choose,
      funext fun X =>
        (ZMod.castHom_surjective (pow_dvd_pow s (by norm_num : 3 ≤ 4)) (c X)).choose_spec⟩
  have hu : written φ = Finset.univ :=
    Finset.eq_univ_of_forall fun c => by
      obtain ⟨x, hx⟩ := hsurj c; exact Finset.mem_image.2 ⟨x, Finset.mem_univ _, hx⟩
  have hreg : registrations φ = (s ^ 3) ^ 3 := by
    simp [registrations, hu, ZMod.card]
  have hcl : TickClosed (written φ : Set (Phase (fun _ : Fin 3 => s ^ 3))) := by
    intro c _ X; simp [hu]
  have hcardH : Fintype.card (Fin 3 → ZMod (s ^ 4)) = (s ^ 3) ^ 4 := by
    simp [ZMod.card]; ring
  have hclass : ∀ r, classSize φ r = s ^ 3 := by
    intro r
    have h0 : (0 : Phase (fun _ : Fin 3 => s ^ 3)) ∈ written φ := hu ▸ Finset.mem_univ _
    have hall : ∀ c ∈ written φ, (fibre φ c).card = (fibre φ 0).card :=
      fun c hc => fibre_card_hom _ hc
    have hH := card_eq_registrations_mul hall
    rw [hcardH, hreg] at hH
    have h3 : (fibre φ 0).card = s ^ 3 := by
      have hp : 0 < (s ^ 3) ^ 3 := by positivity
      refine Nat.eq_of_mul_eq_mul_left hp ?_
      rw [← hH]; ring
    exact (fibre_card_hom _ r.2).trans h3
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (s ^ 3 : ℕ))) (s ^ 3) :=
    Complex.isPrimitiveRoot_exp _ (by positivity)
  refine ⟨hcl, hclass, fun r _ => ?_, hreg, hcardH.symm⟩
  rw [hclass r]
  exact (count_eq_extent hζ (by positivity) (by positivity)).2 rfl

end Unification.PhaseFromTicks

#print axioms Unification.PhaseFromTicks.eq_univ_of_closure
#print axioms Unification.PhaseFromTicks.locked
#print axioms Unification.PhaseFromTicks.phaseDistinct_iff_tickClosed
#print axioms Unification.PhaseFromTicks.isotropy_of_ticks
#print axioms Unification.PhaseFromTicks.witness
