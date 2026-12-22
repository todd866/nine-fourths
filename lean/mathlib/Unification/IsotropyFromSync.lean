import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Unification.RegistrationCore
import Unification.NineFourthsTime

/-!
# Isotropy from synchronisation

Premises (`docs/ONTOLOGY.md`): 0 (a tick is a collapse), 1 and 6 (each registration keeps its
own count; two share time only as far as they register each other), 13 (no clock is paid for),
25 (upstream there are only phases and frequency ratios; time is what oscillators do as they
synchronise). Nothing here has a position, a side length, a metric or a global step.

**Model.** The record has `d` directions (the job's slots; `d = 3` is derived in
`MergingRecord` / `docs/NINE_FOURTHS.md` §0, not here). Along direction `X` the registrations
are told apart only by phase: the phases along `X` are the orbit of one tick, a primitive
`L X`-th root of unity `ζ X`. `L X` is the *extent* of the record along `X`: the number of
registrations one can tell apart along it. A registration `r` has its own count `T r` (its
class: the histories it merges, `MergingRecord.cellCount_final_eq_class`). One tick of `r` is
one history, and a history touches every slot, so each tick advances `r`'s phase relative to
the registration `m` steps away along `X` by `(ζ X)^m`, in every direction at once.

**Two bounds on a registration's own count** (Codex's two-bound pattern, applied to time):

* `Separates`: `r`'s readout, averaged over its own `T` ticks (it has no other clock), kills
  the cross term with every other phase along `X`. THEOREM `separates_iff`: this holds iff
  `L ∣ T`; the least such count is `L` (`least_separating`). Lower bound `T ≥ L`.
* `NoWinding`: the `T` phases `r` passes through along `X` are distinct. THEOREM
  `noWinding_iff`: iff `T ≤ L`. READING: past one full turn the relative phase repeats, so a
  further tick registers no new distinction (premise 0); counting turns would need a clock
  (premise 13). It is the transversality computed for Strassen-power classes (each class
  injects into every slot).

THEOREM `count_eq_extent`: both hold iff `T = L`. So for a synchronised record
(`Synchronised`: every registration separates and does not wind, in every direction):
`one_step`, every registration's own count is the extent along every direction; hence
`shared_step` (all counts equal: one shared step, `UniformCover`'s equal fibres, with no clock),
`extents_equal` (the directions have equal extents), `shared_clock` (the counts, as
`RegistrationCore.TickCount`s, share a clock).

**NAMED HYPOTHESIS** `PhaseDistinct`: registrations correspond one to one with the combinations
of phases along the `d` directions (registrations are distinguished by phase only, and every
combination is registered: the directions are independent). With it, THEOREM `isotropy`:
`V = T^d`; `cover`: `V T = W` gives `T^(d+1) = W`; `exponent`: the whole's exponent is
`w = m d/(d + 1)` (`CancellationMeet.recordVolumeExp`); `nine_fourths`: at `m = d = 3`,
`w = 9/4`; the second conjunct records that this exponent is consistent with
`NineFourthsTime.lightCone_nine_fourths_iff` (it holds at `w = 9/4` whatever the hypotheses; the
content is the first conjunct, derived without a light cone).
`witness`: the hypotheses are jointly met, for every extent.
-/

namespace Unification.IsotropyFromSync

open Finset

/-! ## 1. One direction: two bounds on a registration's own count -/

/-- Averaged over its own `T` ticks, the registration's readout kills the cross term with the
registration `m` steps away along the direction, for every `0 < m < L`. -/
def Separates (ζ : ℂ) (L T : ℕ) : Prop :=
  ∀ m, 0 < m → m < L → ∑ t ∈ range T, (ζ ^ m) ^ t = 0

/-- The `T` phases the registration passes through along the direction are distinct. -/
def NoWinding (ζ : ℂ) (T : ℕ) : Prop :=
  Set.InjOn (fun t : ℕ => ζ ^ t) (Set.Iio T)

variable {ζ : ℂ} {L T : ℕ}

/-- **THEOREM**. The own-count average separates every other phase iff the count is a whole
number of turns. -/
theorem separates_iff (hζ : IsPrimitiveRoot ζ L) (hL0 : 0 < L) : Separates ζ L T ↔ L ∣ T := by
  constructor
  · intro h
    rcases Nat.lt_or_ge L 2 with hL | hL
    · obtain rfl : L = 1 := by omega
      exact one_dvd T
    · have h1 := h 1 one_pos (by omega)
      have hne : ζ ≠ 1 := hζ.ne_one (by omega)
      rw [pow_one, geom_sum_eq hne, div_eq_zero_iff] at h1
      rcases h1 with h1 | h1
      · exact (hζ.pow_eq_one_iff_dvd T).1 (sub_eq_zero.1 h1)
      · exact absurd (sub_eq_zero.1 h1) hne
  · rintro hdvd m hm hmL
    have hne : ζ ^ m ≠ 1 := hζ.pow_ne_one_of_pos_of_lt hm.ne' hmL
    rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul,
      (hζ.pow_eq_one_iff_dvd T).2 hdvd, one_pow, sub_self, zero_div]

/-- **THEOREM**. The count passes through distinct phases iff it is at most one turn. -/
theorem noWinding_iff (hζ : IsPrimitiveRoot ζ L) (hL : 0 < L) : NoWinding ζ T ↔ T ≤ L := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have := h (show (0 : ℕ) ∈ Set.Iio T from by simp; omega)
      (show L ∈ Set.Iio T from hlt) (by simp [hζ.pow_eq_one])
    omega
  · intro hle i hi j hj hij
    exact hζ.pow_inj (lt_of_lt_of_le hi hle) (lt_of_lt_of_le hj hle) hij

/-- **THEOREM**. The least positive count that separates is one turn, `L`. -/
theorem least_separating (hζ : IsPrimitiveRoot ζ L) (hL : 0 < L) :
    IsLeast {T | 0 < T ∧ Separates ζ L T} L :=
  ⟨⟨hL, (separates_iff hζ hL).2 dvd_rfl⟩, fun _ ⟨hT, hs⟩ =>
    Nat.le_of_dvd hT ((separates_iff hζ hL).1 hs)⟩

/-- **THEOREM** (the two bounds meet). A registration that merges at least one history
separates the other phases along the direction by its own count and does not wind iff its
count is the extent along the direction. -/
theorem count_eq_extent (hζ : IsPrimitiveRoot ζ L) (hL : 0 < L) (hT : 0 < T) :
    Separates ζ L T ∧ NoWinding ζ T ↔ T = L := by
  rw [separates_iff hζ hL, noWinding_iff hζ hL]
  constructor
  · rintro ⟨hd, hle⟩
    exact le_antisymm hle (Nat.le_of_dvd hT hd)
  · rintro rfl
    exact ⟨dvd_rfl, le_rfl⟩

/-! ## 2. The record: one shared step, equal extents -/

variable {d : ℕ} {R : Type*} (L : Fin d → ℕ) (ζ : Fin d → ℂ) (T : R → ℕ)

/-- Every registration separates the others by its own count, and does not wind, along every
direction. -/
def Synchronised : Prop :=
  ∀ r X, Separates (ζ X) (L X) (T r) ∧ NoWinding (ζ X) (T r)

variable {L ζ T}

/-- **THEOREM**. In a synchronised record every registration's own count is the extent along
every direction. -/
theorem one_step (hζ : ∀ X, IsPrimitiveRoot (ζ X) (L X)) (hL : ∀ X, 0 < L X)
    (hT : ∀ r, 0 < T r) (h : Synchronised L ζ T) (r : R) (X : Fin d) : T r = L X :=
  (count_eq_extent (hζ X) (hL X) (hT r)).1 (h r X)

/-- **THEOREM**. All registrations' counts are equal when `d ≥ 1`: one shared step, with no
clock (the equal fibres of `NineFourthsTime.UniformCover`). -/
theorem shared_step (hd : 0 < d) (hζ : ∀ X, IsPrimitiveRoot (ζ X) (L X)) (hL : ∀ X, 0 < L X)
    (hT : ∀ r, 0 < T r) (h : Synchronised L ζ T) (r s : R) : T r = T s := by
  rw [one_step hζ hL hT h r ⟨0, hd⟩, one_step hζ hL hT h s ⟨0, hd⟩]

/-- **THEOREM**. If there is a registration, all directions have the same extent. -/
theorem extents_equal (hζ : ∀ X, IsPrimitiveRoot (ζ X) (L X)) (hL : ∀ X, 0 < L X)
    (hT : ∀ r, 0 < T r) (h : Synchronised L ζ T) (r : R) (X Y : Fin d) : L X = L Y := by
  rw [← one_step hζ hL hT h r X, one_step hζ hL hT h r Y]

/-- A registration's own count along labels `k`: it has made `min k T` of its `T` ticks. -/
def ownCount (T : ℕ) : RegistrationCore.TickCount ℕ :=
  ⟨fun k => ((min k T : ℕ) : ℝ), fun _ _ h => by
    simp only
    exact_mod_cast min_le_min_right T h⟩

/-- **THEOREM**. In a synchronised record any two registrations' own counts share a clock
(`RegistrationCore.TickCount.SharedClock`). -/
theorem shared_clock (hd : 0 < d) (hζ : ∀ X, IsPrimitiveRoot (ζ X) (L X)) (hL : ∀ X, 0 < L X)
    (hT : ∀ r, 0 < T r) (h : Synchronised L ζ T) (r s : R) :
    (ownCount (T r)).SharedClock (ownCount (T s)) := by
  rw [shared_step hd hζ hL hT h r s]
  exact RegistrationCore.TickCount.SharedClock.refl _

/-! ## 3. Isotropy and the whole's exponent -/

/-- **NAMED HYPOTHESIS**. Registrations correspond one to one with the combinations of phases
along the `d` directions. -/
structure PhaseDistinct (R : Type*) (L : Fin d → ℕ) where
  phase : R ≃ ((X : Fin d) → Fin (L X))

/-- **THEOREM** (isotropy). Under `PhaseDistinct`, a synchronised record has `V = T^d`. -/
theorem isotropy [Fintype R] (P : PhaseDistinct R L) (hζ : ∀ X, IsPrimitiveRoot (ζ X) (L X))
    (hL : ∀ X, 0 < L X) (hT : ∀ r, 0 < T r) (h : Synchronised L ζ T) (r : R) :
    Fintype.card R = T r ^ d := by
  rw [Fintype.card_congr P.phase, Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Finset.prod_congr rfl (fun X _ => (one_step hζ hL hT h r X).symm), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- **THEOREM**. With the cover `V · T = W` (`UniformCover.ticks_mul_rank`), `T^(d+1) = W`. -/
theorem cover [Fintype R] (P : PhaseDistinct R L) (hζ : ∀ X, IsPrimitiveRoot (ζ X) (L X))
    (hL : ∀ X, 0 < L X) (hT : ∀ r, 0 < T r) (h : Synchronised L ζ T) (r : R) {W : ℕ}
    (hW : Fintype.card R * T r = W) : T r ^ (d + 1) = W := by
  rw [← hW, isotropy P hζ hL hT h r, pow_succ]

/-- **THEOREM**. Cells `V = n^w`, `V = T^d`, `V T = n^m` with `n > 1`, `T > 0`: the whole's
exponent is `w = m d/(d + 1)`. -/
theorem exponent {n V T m w : ℝ} {d : ℕ} (hn : 1 < n) (hT : 0 < T) (hV : V = n ^ w)
    (iso : V = T ^ d) (cov : V * T = n ^ m) : w = CancellationMeet.recordVolumeExp m d := by
  have hn0 : 0 < n := by linarith
  have hVpos : 0 < V := hV ▸ Real.rpow_pos_of_pos hn0 w
  have hTeq : T = n ^ (m - w) := by
    rw [Real.rpow_sub hn0, ← cov, hV]; field_simp
  have key : n ^ w = n ^ ((m - w) * d) := by
    rw [← hV, iso, hTeq, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
  have hw : w = (m - w) * d :=
    le_antisymm ((Real.rpow_le_rpow_left_iff hn).1 key.le)
      ((Real.rpow_le_rpow_left_iff hn).1 key.ge)
  unfold CancellationMeet.recordVolumeExp
  have hd1 : (0 : ℝ) < d + 1 := by positivity
  field_simp
  linarith

/-- **THEOREM**. At three directions and three-index work, `w = 9/4` (derived from isotropy and
the cover). The second conjunct only records consistency with `lightCone_nine_fourths_iff`. -/
theorem nine_fourths {n V T w : ℝ} (hn : 1 < n) (hT : 0 < T) (hV : V = n ^ w)
    (iso : V = T ^ 3) (cov : V * T = n ^ (3 : ℝ)) :
    w = 9 / 4 ∧ NineFourthsTime.ticks n 3 (9 / 4) = NineFourthsTime.cells n (9 / 4) ^ (1 / (3 : ℝ)) := by
  refine ⟨?_, (NineFourthsTime.lightCone_nine_fourths_iff hn (by norm_num)).2 rfl⟩
  have := exponent (d := 3) hn hT hV (by exact_mod_cast iso) cov
  rw [this, CancellationMeet.recordVolumeExp]; norm_num

/-! ## 4. The hypotheses are met -/

/-- **THEOREM** (witness). For every extent `L > 0`, three directions with tick phase
`exp(2πi/L)`, one registration per phase combination and every count `L`: the record is
synchronised, `PhaseDistinct` holds, and `V = L^3 = T^3`. With `L = s³` and `n = s⁴` this is
the cardinal layout of `NineFourthsTime.schoolbook_layers` (`V = s⁹`, `T = s³`, `V T = n³`). -/
theorem witness {L : ℕ} (hL : 0 < L) :
    Synchronised (fun _ : Fin 3 => L) (fun _ => Complex.exp (2 * Real.pi * Complex.I / L))
        (fun _ : (Fin 3 → Fin L) => L) ∧
      Nonempty (PhaseDistinct (Fin 3 → Fin L) (fun _ : Fin 3 => L)) ∧
      Fintype.card (Fin 3 → Fin L) = L ^ 3 := by
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / L)) L :=
    Complex.isPrimitiveRoot_exp L hL.ne'
  refine ⟨fun _ _ => (count_eq_extent hζ hL hL).2 rfl, ⟨⟨Equiv.refl _⟩⟩, by simp⟩

end Unification.IsotropyFromSync

#print axioms Unification.IsotropyFromSync.count_eq_extent
#print axioms Unification.IsotropyFromSync.shared_clock
#print axioms Unification.IsotropyFromSync.isotropy
#print axioms Unification.IsotropyFromSync.cover
#print axioms Unification.IsotropyFromSync.nine_fourths
#print axioms Unification.IsotropyFromSync.witness
