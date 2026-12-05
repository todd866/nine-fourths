import Unification.ClockEntropyCost
import Unification.DataProcessingCount
import Unification.Landauer
import Unification.Metatime
import Unification.NestedPulseClock
import Unification.NoReentry
import Unification.OscillatorArrow
import Unification.StructureBeforeClock

/-!
# Metatime, the cut, and the arrow of time

Formalizes the thesis (Ian, 5 Dec 2026):
*"You need metatime so that the timeless whole can change."*

Here "timeless" means **unregistered** — without a clock count, a preferred direction, or a
distinguished origin — never unchanging or inert. The whole genuinely changes; that unregistered
change is **metatime**. **Time** is metatime registered across a **cut** that keeps a record and
discards the bulk state.

This module builds directly on `Unification.OscillatorArrow`, `Unification.Metatime`,
`Unification.NestedPulseClock`, `Unification.Landauer`, `Unification.ClockEntropyCost`,
`Unification.DataProcessingCount`, `Unification.NoReentry`, and
`Unification.StructureBeforeClock` without duplicating their definitions.

## Structure and honest flags

1. **Metatime: ordered, undirected, uncounted change (`metatime_ordered_undirected_uncounted`,
   `no_change_no_time`)**:
   - Modeled by an irrational rotation `rot θ` on `Phase = AddCircle (1 : ℝ)`.
   - Change is real: `rot θ y ≠ y` for every phase `y`, no positive iterate returns to `y`, and
     the `ℤ`-orbit `orbit θ x` is injective.
   - Order is intrinsic (`OscillatorArrow.order_from_oscillators`): `orbitLt θ x` is a strict
     linear order on `OrbitSet θ x`.
   - No direction (`OscillatorArrow.reversible_order_has_mirror`): `rot (-θ)` generates the exact
     same orbit with the reverse order, conjugated by `reflectOrbit θ x`, and `rotBulk θ` forbids
     `ExitWithoutReturn` everywhere (`NoReentry.group_no_exit`).
   - No count: no dynamically invariant integer clock (`clock (rotStep θ x y) = clock y`) and no
     reflection-symmetric integer clock (`clock (reflectOrbit θ x y) = clock y`) can order the
     orbit; and globally `Metatime.no_global_registered_time` excludes any boost-invariant or
     shift-invariant global clock.
   - Contrast (`no_change_no_time`): if the dynamics is trivial (`T = id`) or periodic
     (`T^[p] x = x` with `p > 0`), no strict order on the visited orbit can make `T` strictly
     increasing, and the dynamical record complexity `complexity w n` saturates (`= 1` for
     `T = id`; `≤ p` and constant for `n ≥ p` in the periodic case).
   - **Flag**: appending to a tape `recordHistory T R n x` still produces a list of length `n`
     even for `T = id` (`List.replicate n (R x)`), because the external tape counter supplies `n`.
     What collapses without metatime is dynamical state order and record complexity `complexity`.

2. **The cut (`joint_step_injective`, `joint_step_left_inverse`, `record_step_not_autonomous`,
   `record_underdetermines_bulk`, `arrow_lives_on_record_side`)**:
   - The joint bulk+record step `jointStep T R := (PrefixMonoid.recStep T R).toFun` is injective
     whenever `T` is injective (`joint_step_injective`), and has a global left inverse
     `jointUndo (rot (-θ))` on `Phase × List Code` (`joint_step_left_inverse`): bulk + record
     jointly loses nothing.
   - The cut is the projection `cutProj : S × List Code → List Code := Prod.snd` that keeps the
     record and discards the bulk state.
   - From the record side alone, the next record is not a function of the current record: for
     irrational `θ` and nontrivial `arcReadout c` (`0 < c < 1`), at **every** length `n`, Morse–
     Hedlund strict complexity growth forces two distinct bulk states with the same length-`n`
     record and different length-`(n+1)` records (`record_step_not_autonomous`).
   - Using non-injectivity of `arcReadout c` (an open right-neighborhood of compatible phases) and
     forward orbit density (`irrational_forward_orbit_dense`), every attained length-`n` record
     has infinitely many compatible bulk states — including infinitely many points along the same
     orbit — so no decoder `List Bool → Phase` can recover the discarded past or current bulk
     state (`record_underdetermines_bulk`).
   - `arrow_lives_on_record_side`: contrasts the lossless joint dynamics and mirror-symmetric bulk
     against the projected record description (which has strict prefix direction, breaks mirror
     symmetry, underdetermines the bulk, and is non-autonomous).
   - **Flag**: on `Phase × List Bool`, `jointStep (rot θ) R` is injective and left-invertible, yet
     its second coordinate still grows in length because `List Bool` is a one-sided tape initialized
     at `[]`. The absence of direction holds for the reversible bulk `rotBulk θ`; on the joint
     space what holds is zero information loss (injectivity / left-invertibility), whereas loss,
     underdetermination, and irreversibility live on the projected / append-only record side.

3. **Time = metatime registered (`time_is_registered_metatime`)**:
   - The forward half-orbit `ForwardHalfOrbit θ x` (with metatime order `orbitLt θ x`) is
     order-isomorphic (`OrderIso`) to the attained record trajectory `RecordOrbit (rot θ) R x`
     under prefix order `<+:`.
   - Prefix extension picks `orbitLt θ x` and rules out its mirror `orbitLt (-θ) x`, and supplies
     an intrinsic tick count via `List.length`.
   - When the count is calibrated by opposing incommensurate expand/collapse beats,
     `NestedPulseClock.nested_clock_is_log` forces it to be logarithmic in scale.

4. **Past from the empty record (`past_is_empty_record`, `record_entropy_rises`)**:
   - The empty record `[]` is the least element under `<+:`. Its compatible bulk set
     `compatibleBulk T R []` is all of `Set.univ` (nothing excluded), and `compatibleBulk T R r`
     is antitone under `<+:`, shrinking strictly at every step `n` for some attained record under
     an irrational rotation with `arcReadout c`.
   - `recordEntropy w n := Real.log (complexity w n)` equals `Landauer.shannonEntropy` of the
     uniform distribution on `factors w n`. It is `0` at `[]` (`n = 0`), strictly increases for
     irrational `θ` and `0 < c < 1`, equals `Real.log (n + 1)` for the Sturmian arc
     `c = Int.fract θ`, diverges to `+∞`, and stalls for rational `q`.
   - **Flag**: identifying the past with the empty record `[]` and calling `log(complexity w n)`
     "record entropy" is a conceptual identification; the mathematics here is light (applying
     `Real.log` to `OscillatorArrow.morse_hedlund_strict` / `sturmian_complexity`).

5. **Entropy follows the record (`entropy_follows_record`)**:
   - Connects `OscillatorArrow.sturmian_complexity` (`n + 1` distinguishable records at step `n`)
     and `OscillatorArrow.finite_storage_saturates` with `Landauer.RegistrationCycle` and
     `ClockEntropyCost.landauer_heat`:
     - Any fixed finite store `Storage` saturates at `≤ Fintype.card Storage` and cannot
       injectively separate the `n + 1` Sturmian records once `n ≥ Fintype.card Storage` (the
       record arrow stalls on the store).
     - To keep recording on a bounded memory, the memory must reset; under the Second Law
       (`Landauer.ThermodynamicProcess.second_law`), each reset of a uniformly populated binary
       cell costs at least `k_B T ln 2` (`ResettingBitRecorder`), and each reset of a uniformly
       populated Sturmian length-`L` window (`L ≥ 1`, `L + 1` records) costs at least
       `k_B T ln (L + 1) ≥ k_B T ln 2` (`ResettingWindowRecorder`).
     - Cumulative heat `Q` and bath (environment) entropy `Q / T` rise strictly in the exact
       direction records extend and diverge to `+∞`.
   - **Flag**: the thermodynamic arrow rests explicitly on (i) bounded memory requiring reset for
     reuse, (ii) the Second Law (`Landauer.ThermodynamicProcess.second_law`), and (iii) nontrivial
     pre-reset memory entropy (uniform over the binary cell or over the `L + 1` Sturmian records;
     resetting a deterministic point-mass state costs `0` heat).

6. **Summary (`metatime_cut_arrow`, `two_three_metatime_cut_arrow`)**:
   - Bundles metatime (ordered, undirected, uncounted change of the whole), lossless joint bulk +
     record evolution, the cut (underdetermination and non-autonomy), registered time (order
     isomorphism, direction, count, empty-record past, rising record entropy), and the
     bounded-memory thermodynamic dichotomy (saturate vs. reset and dissipate unbounded heat in
     the record-extension direction).
-/

namespace Unification.MetatimeArrow

open Filter
open scoped BigOperators
open Unification.ClockEntropyCost
open Unification.DataProcessingCount
open Unification.FixedSector
open Unification.Landauer
open Unification.Metatime
open Unification.NestedPulseClock
open Unification.NoReentry
open Unification.OscillatorArrow
open Unification.StructureBeforeClock

/-! ## 1. Metatime: ordered, undirected, uncounted change of the whole -/

section MetatimeSection

/-- An irrational rotation never fixes any phase: every step produces genuine change. -/
theorem rot_ne_self_of_irrational {θ : ℝ} (hθ : Irrational θ) (y : Phase) :
    rot θ y ≠ y := by
  intro heq
  have hzero : (1 : ℤ) • (θ : Phase) = 0 := by
    have h1 : y + (θ : Phase) = y + 0 := by simpa [rot] using heq
    simpa using add_left_cancel h1
  have h10 : (1 : ℤ) = 0 := (zsmul_coe_eq_zero_iff_of_irrational hθ 1).mp hzero
  omega

/-- No positive iterate of an irrational rotation ever returns a phase to itself. -/
theorem rot_iterate_ne_self_of_irrational {θ : ℝ} (hθ : Irrational θ) (y : Phase)
    {k : ℕ} (hk : 0 < k) :
    (rot θ)^[k] y ≠ y := by
  intro heq
  rw [rot_iterate] at heq
  have h0 : (k : ℤ) = 0 := incommensurate_orbit_injective hθ y (heq.trans (orbit_zero θ y).symm)
  omega

/-- Any integer-valued observable invariant under the whole's dynamics `rotStep θ x` is constant
on the orbit and therefore cannot order it in either direction. -/
theorem no_invariant_clock_on_orbit {θ : ℝ} (hθ : Irrational θ) (x : Phase)
    (clock : OrbitSet θ x → ℤ) (hinv : ∀ y : OrbitSet θ x, clock (rotStep θ x y) = clock y) :
    (∀ y z : OrbitSet θ x, clock y = clock z) ∧
    (¬ ∀ y z : OrbitSet θ x, orbitLt θ x y z → clock y < clock z) ∧
    (¬ ∀ y z : OrbitSet θ x,
      orbitLt (-θ) x (toNegOrbit θ x y) (toNegOrbit θ x z) → clock y < clock z) := by
  have hstep : ∀ n : ℤ, clock (orbitEquiv hθ x (n + 1)) = clock (orbitEquiv hθ x n) := by
    intro n
    have hr : rotStep θ x (orbitEquiv hθ x n) = orbitEquiv hθ x (n + 1) :=
      Subtype.ext (rot_orbit θ x n)
    rw [← hr]
    exact hinv (orbitEquiv hθ x n)
  have hconst_idx : ∀ n : ℤ, clock (orbitEquiv hθ x n) = clock (orbitEquiv hθ x 0) := by
    intro n
    induction n using Int.induction_on with
    | zero => rfl
    | succ k ih => rw [hstep, ih]
    | pred k ih =>
      have hback := hstep (-(k : ℤ) - 1)
      rw [show (-(k : ℤ) - 1) + 1 = -(k : ℤ) by ring] at hback
      exact hback.symm.trans ih
  have hconst : ∀ y z : OrbitSet θ x, clock y = clock z := by
    intro y z
    obtain ⟨m, rfl⟩ := (orbitEquiv hθ x).surjective y
    obtain ⟨n, rfl⟩ := (orbitEquiv hθ x).surjective z
    exact (hconst_idx m).trans (hconst_idx n).symm
  refine ⟨hconst, ?_, ?_⟩
  · intro hfwd
    have hlt : orbitLt θ x (orbitEquiv hθ x 0) (orbitEquiv hθ x 1) := by
      rw [orbitLt_iff_index_lt hθ x]
      simp [orbitIndex]
    have hclk := hfwd _ _ hlt
    rw [hconst (orbitEquiv hθ x 0) (orbitEquiv hθ x 1)] at hclk
    exact lt_irrefl _ hclk
  · intro hrev
    have hlt : orbitLt (-θ) x (toNegOrbit θ x (orbitEquiv hθ x 1))
        (toNegOrbit θ x (orbitEquiv hθ x 0)) := by
      rw [(reversible_order_has_mirror hθ x).2.2.1]
      rw [orbitLt_iff_index_lt hθ x]
      simp [orbitIndex]
    have hclk := hrev _ _ hlt
    rw [hconst (orbitEquiv hθ x 1) (orbitEquiv hθ x 0)] at hclk
    exact lt_irrefl _ hclk

/-- Any integer-valued clock invariant under the dynamical mirror reflection `reflectOrbit θ x`
cannot strictly increase along either `orbitLt θ x` or `orbitLt (-θ) x`: the whole's own
mirror symmetry forbids a preferred direction of counting. -/
theorem no_symmetric_clock_distinguishes_direction {θ : ℝ} (hθ : Irrational θ) (x : Phase)
    (clock : OrbitSet θ x → ℤ)
    (hsym : ∀ y : OrbitSet θ x, clock (reflectOrbit θ x y) = clock y) :
    (¬ ∀ y z : OrbitSet θ x, orbitLt θ x y z → clock y < clock z) ∧
    (¬ ∀ y z : OrbitSet θ x,
      orbitLt (-θ) x (toNegOrbit θ x y) (toNegOrbit θ x z) → clock y < clock z) := by
  have hrefl : reflectOrbit θ x (orbitEquiv hθ x 1) = orbitEquiv hθ x (-1) :=
    Subtype.ext (reflectPhase_orbit θ x 1)
  have heq : clock (orbitEquiv hθ x (-1)) = clock (orbitEquiv hθ x 1) := by
    rw [← hrefl]
    exact hsym (orbitEquiv hθ x 1)
  have hlt_fwd : orbitLt θ x (orbitEquiv hθ x (-1)) (orbitEquiv hθ x 1) := by
    rw [orbitLt_iff_index_lt hθ x]
    simp [orbitIndex]
  have hlt_rev : orbitLt (-θ) x (toNegOrbit θ x (orbitEquiv hθ x 1))
      (toNegOrbit θ x (orbitEquiv hθ x (-1))) := by
    rw [(reversible_order_has_mirror hθ x).2.2.1]
    exact hlt_fwd
  refine ⟨fun hfwd => ?_, fun hrev => ?_⟩
  · have h := hfwd _ _ hlt_fwd
    omega
  · have h := hrev _ _ hlt_rev
    omega

/-- **Metatime is ordered, undirected, and uncounted (`metatime_ordered_undirected_uncounted`)**:
For an irrational rotation `rot θ` representing the unregistered change of the whole:
1. **Real change (timeless ≠ unchanging)**: no phase is ever fixed (`rot θ y ≠ y`), no positive
   iterate ever returns (`(rot θ)^[k] y ≠ y`), and `orbit θ x` is injective.
2. **Intrinsic order**: `orbitLinearOrder hθ x` linearly orders `OrbitSet θ x` via forward
   reachability `orbitLt θ x`, uniquely among strict orders making `rotStep θ x` strictly
   increasing (`OscillatorArrow.order_from_oscillators`).
3. **No direction**: the inverse rotation `rot (-θ)` generates the exact same orbit with the
   exact reverse order, conjugated by `reflectOrbit θ x`, and `rotBulk θ` forbids
   `ExitWithoutReturn` everywhere (`OscillatorArrow.reversible_order_has_mirror`).
4. **No count (unregistered)**: no dynamically invariant integer clock and no reflection-symmetric
   integer clock orders the orbit, and globally `Metatime.GlobalObstruction ι` holds for every
   finite index type `ι` (`Metatime.no_global_registered_time`). -/
theorem metatime_ordered_undirected_uncounted {θ : ℝ} (hθ : Irrational θ) (x : Phase)
    (ι : Type*) [Fintype ι] :
    -- (a) Real change: never fixed, never returns
    ((∀ y : Phase, rot θ y ≠ y) ∧
      (∀ y : Phase, ∀ k : ℕ, 0 < k → (rot θ)^[k] y ≠ y) ∧
      Function.Injective (orbit θ x)) ∧
    -- (b) Intrinsic order (OscillatorArrow)
    (letI := orbitLinearOrder hθ x;
      (∀ y z : OrbitSet θ x, y < z ↔ orbitLt θ x y z) ∧
      (∀ R : OrbitSet θ x → OrbitSet θ x → Prop,
        IsStrictOrder (OrbitSet θ x) R →
        (∀ y : OrbitSet θ x, R y (rotStep θ x y)) →
        ∀ y z : OrbitSet θ x, R y z ↔ orbitLt θ x y z)) ∧
    -- (c) No direction: mirror order equally dynamical and no one-way exit
    (OrbitSet (-θ) x = OrbitSet θ x ∧
      (∀ y z : OrbitSet θ x,
        orbitLt (-θ) x (toNegOrbit θ x y) (toNegOrbit θ x z) ↔ orbitLt θ x z y) ∧
      (∀ y z : OrbitSet θ x,
        orbitLt θ x (reflectOrbit θ x y) (reflectOrbit θ x z) ↔ orbitLt θ x z y) ∧
      (∀ C : Set Phase, ¬ ExitWithoutReturn (rotBulk θ) C)) ∧
    -- (d) No count: no invariant or reflection-symmetric clock orders the orbit + global obstruction
    ((∀ clock : OrbitSet θ x → ℤ,
        (∀ y, clock (rotStep θ x y) = clock y) →
        (∀ y z, clock y = clock z) ∧
        ¬ ∀ y z, orbitLt θ x y z → clock y < clock z) ∧
      (∀ clock : OrbitSet θ x → ℤ,
        (∀ y, clock (reflectOrbit θ x y) = clock y) →
        (¬ ∀ y z, orbitLt θ x y z → clock y < clock z) ∧
        (¬ ∀ y z, orbitLt (-θ) x (toNegOrbit θ x y) (toNegOrbit θ x z) → clock y < clock z)) ∧
      GlobalObstruction ι) := by
  have hord := order_from_oscillators hθ x
  have hmir := reversible_order_has_mirror hθ x
  refine ⟨⟨rot_ne_self_of_irrational hθ, fun y k hk => rot_iterate_ne_self_of_irrational hθ y hk,
      incommensurate_orbit_injective hθ x⟩,
    ⟨hord.1, hord.2.2⟩,
    ⟨hmir.2.1, hmir.2.2.1, hmir.2.2.2.1.2.2.2, fun C => (hmir.2.2.2.2.2 C).1⟩,
    ⟨fun clock hinv => ⟨(no_invariant_clock_on_orbit hθ x clock hinv).1,
        (no_invariant_clock_on_orbit hθ x clock hinv).2.1⟩,
      fun clock hsym => no_symmetric_clock_distinguishes_direction hθ x clock hsym,
      no_global_registered_time ι⟩⟩

/-- **Without metatime there is nothing to register (`no_change_no_time`)**:
1. **Trivial (unchanging) dynamics `T = id`**: for any state `x` and any finite-alphabet readout
   `R : S → α`, the itinerary `w k = R (id^[k] x)` is constant, `complexity w n = 1` for every
   `n : ℕ` (already saturated at `n = 0`), every `recordHistory id R n x = List.replicate n (R x)`,
   and no strict order on the visited orbit can make `id` strictly increasing.
2. **Periodic dynamics (`T^[p] x = x` with `p > 0`)**: for any finite-alphabet readout
   `R : S → α`, the itinerary `w k = R (T^[k] x)` is eventually periodic, `complexity w n ≤ p`
   for all `n`, `complexity w n = complexity w p` for all `n ≥ p` (the record saturates), and no
   strict order on the forward orbit `Set.range (fun k : ℕ => T^[k] x)` can make `T` strictly
   increasing.

*Flag*: appending to a list `recordHistory T R n x` still has length `n` even when `T = id`,
because the external tape counter increments by `1` on each write. What collapses without
metatime is the dynamical state order and the distinct record content (`complexity w n`). -/
theorem no_change_no_time {S α : Type*} [Finite α] (x : S) (R : S → α) :
    -- (1) Trivial dynamics `T = id`: zero complexity growth and no dynamical order
    (let w₀ : ℕ → α := fun k => R ((id : S → S)^[k] x);
      (∀ k : ℕ, w₀ k = R x) ∧
      (∀ n : ℕ, complexity w₀ n = 1) ∧
      (∀ n : ℕ, recordHistory (id : S → S) R n x = List.replicate n (R x)) ∧
      (¬ ∃ Rel : S → S → Prop, IsStrictOrder S Rel ∧ ∀ s : S, Rel s (id s))) ∧
    -- (2) Periodic dynamics `T^[p] x = x` (`p > 0`): record saturates at `p` and no strict order
    (∀ (T : S → S) (p : ℕ), 0 < p → T^[p] x = x →
      let w : ℕ → α := fun k => R (T^[k] x)
      let Fwd := Set.range (fun k : ℕ => T^[k] x)
      let stepFwd : Fwd → Fwd := fun y =>
        ⟨T y.1, by obtain ⟨k, hk⟩ := y.2; exact ⟨k + 1, by dsimp only at hk ⊢; rw [Function.iterate_succ_apply', hk]⟩⟩
      EventuallyPeriodic w ∧
      (∀ n : ℕ, complexity w n ≤ p) ∧
      (∀ n : ℕ, p ≤ n → complexity w n = complexity w p) ∧
      ¬ ∃ Rel : Fwd → Fwd → Prop, IsStrictOrder Fwd Rel ∧ ∀ y : Fwd, Rel y (stepFwd y)) := by
  have hper_general : ∀ (T : S → S) (p : ℕ), 0 < p → T^[p] x = x →
      let w : ℕ → α := fun k => R (T^[k] x)
      let Fwd := Set.range (fun k : ℕ => T^[k] x)
      let stepFwd : Fwd → Fwd := fun y =>
        ⟨T y.1, by obtain ⟨k, hk⟩ := y.2; exact ⟨k + 1, by dsimp only at hk ⊢; rw [Function.iterate_succ_apply', hk]⟩⟩
      EventuallyPeriodic w ∧
      (∀ n : ℕ, complexity w n ≤ p) ∧
      (∀ n : ℕ, p ≤ n → complexity w n = complexity w p) ∧
      ¬ ∃ Rel : Fwd → Fwd → Prop, IsStrictOrder Fwd Rel ∧ ∀ y : Fwd, Rel y (stepFwd y) := by
    intro T p hp hTp
    dsimp only
    set w : ℕ → α := fun k => R (T^[k] x)
    set Fwd := Set.range (fun k : ℕ => T^[k] x)
    let stepFwd : Fwd → Fwd := fun y =>
      ⟨T y.1, by obtain ⟨k, hk⟩ := y.2; exact ⟨k + 1, by dsimp only at hk ⊢; rw [Function.iterate_succ_apply', hk]⟩⟩
    have hT_per : ∀ k : ℕ, T^[k + p] x = T^[k] x := by
      intro k
      rw [Function.iterate_add_apply, hTp]
    have hw_per : ∀ k : ℕ, w (k + p) = w k := fun k => congrArg R (hT_per k)
    have hev : EventuallyPeriodic w := ⟨0, p, hp, fun k _ => hw_per k⟩
    have hw_mod : ∀ k : ℕ, w k = w (k % p) := by
      intro k
      have hdiv : ∀ m : ℕ, w (k % p + m * p) = w (k % p) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, hw_per, ih]
      have hdecomp : k = k % p + (k / p) * p := by
        rw [mul_comm, add_comm]
        exact (Nat.div_add_mod k p).symm
      conv_lhs => rw [hdecomp]
      exact hdiv (k / p)
    have hle : ∀ n : ℕ, complexity w n ≤ p := by
      intro n
      let g : Fin p → factors w n := fun r => ⟨factor w n r.val, r.val, rfl⟩
      have hg_surj : Function.Surjective g := by
        rintro ⟨u, k, rfl⟩
        refine ⟨⟨k % p, Nat.mod_lt k hp⟩, Subtype.ext ?_⟩
        funext i
        dsimp [g, factor]
        rw [hw_mod (k % p + i.val), hw_mod (k + i.val), Nat.mod_add_mod]
      unfold complexity
      simpa using Nat.card_le_card_of_surjective g hg_surj
    have hstep : ∀ n : ℕ, p ≤ n → complexity w (n + 1) = complexity w n := by
      intro n hn
      have hrinj : Function.Injective (restrictFactor w n) := by
        rintro ⟨u₁, k₁, rfl⟩ ⟨u₂, k₂, rfl⟩ heq
        have hpre : factor w n k₁ = factor w n k₂ := by
          funext i
          exact congrFun (congrArg Subtype.val heq) i
        apply Subtype.ext
        funext i
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp i.isLt) with hlt | hlast
        · exact congrFun hpre ⟨i.val, hlt⟩
        · dsimp [factor]
          rw [hlast]
          have hsub_lt : n - p < n := Nat.sub_lt (lt_of_lt_of_le hp hn) hp
          have h1 : k₁ + n = (k₁ + (n - p)) + p := by omega
          have h2 : k₂ + n = (k₂ + (n - p)) + p := by omega
          rw [h1, h2, hw_per, hw_per]
          exact congrFun hpre ⟨n - p, hsub_lt⟩
      unfold complexity
      exact Nat.card_congr (Equiv.ofBijective (restrictFactor w n)
        ⟨hrinj, restrictFactor_surjective w n⟩)
    have hconst : ∀ n : ℕ, p ≤ n → complexity w n = complexity w p := by
      intro n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [← Nat.add_assoc, hstep (p + m) (Nat.le_add_right _ _)]
        exact ih (Nat.le_add_right _ _)
    have hnoord : ¬ ∃ Rel : Fwd → Fwd → Prop,
        IsStrictOrder Fwd Rel ∧ ∀ y : Fwd, Rel y (stepFwd y) := by
      rintro ⟨Rel, hRel, hinc⟩
      have _ : IsStrictOrder Fwd Rel := hRel
      have hiter_val : ∀ k : ℕ, ∀ y : Fwd, ((stepFwd)^[k] y).1 = T^[k] y.1 := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro y
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih y]
      have hreach : ∀ k : ℕ, 0 < k → ∀ y : Fwd, Rel y ((stepFwd)^[k] y) := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ih =>
          intro y
          rcases Nat.eq_zero_or_pos k with rfl | hk'
          · simpa using hinc y
          · rw [Function.iterate_succ_apply']
            exact _root_.trans (ih hk' y) (hinc ((stepFwd)^[k] y))
      let x₀ : Fwd := ⟨x, 0, rfl⟩
      have hloop : (stepFwd)^[p] x₀ = x₀ := Subtype.ext ((hiter_val p x₀).trans hTp)
      have hself := hreach p hp x₀
      rw [hloop] at hself
      exact irrefl x₀ hself
    exact ⟨hev, hle, hconst, hnoord⟩
  refine ⟨?_, hper_general⟩
  dsimp only
  have hid_per := hper_general id 1 zero_lt_one rfl
  refine ⟨fun k => by simp, ?_, ?_, ?_⟩
  · intro n
    have hle1 : complexity (fun k => R ((id : S → S)^[k] x)) n ≤ 1 := hid_per.2.1 n
    have hge1 : 1 ≤ complexity (fun k => R ((id : S → S)^[k] x)) n := by
      rw [← complexity_zero (fun k => R ((id : S → S)^[k] x))]
      exact complexity_mono _ (Nat.zero_le n)
    omega
  · intro n
    induction n with
    | zero => simp [recordHistory_zero]
    | succ k ih =>
      rw [recordHistory_succ, ih, List.replicate_succ']
      simp
  · rintro ⟨Rel, hRel, hinc⟩
    have _ : IsStrictOrder S Rel := hRel
    exact irrefl x (hinc x)

end MetatimeSection

/-! ## 2. The cut: keeping the record, discarding the bulk -/

section TheCut

/-- The joint bulk+record step `(s, r) ↦ (T s, r ++ [R s])`, reusing
`OscillatorArrow.PrefixMonoid.recStep`. -/
abbrev jointStep {S Code : Type*} (T : S → S) (R : S → Code) :
    S × List Code → S × List Code :=
  (PrefixMonoid.recStep T R).toFun

/-- The cut projection `(s, r) ↦ r`: keeps the record and discards the bulk state. -/
abbrev cutProj {S Code : Type*} : S × List Code → List Code :=
  Prod.snd

/-- Global left inverse to `jointStep T R` on the joint space `S × List Code` when `T` has a left
inverse `Tinv`: step the bulk backward by `Tinv` and drop the last appended entry. -/
def jointUndo {S Code : Type*} (Tinv : S → S) (p : S × List Code) : S × List Code :=
  (Tinv p.1, p.2.dropLast)

/-- Iterating `jointStep T R` from `(x, [])` tracks the bulk orbit in the first coordinate and
`recordHistory T R n x` in the second coordinate. -/
theorem jointStep_iterate {S Code : Type*} (T : S → S) (R : S → Code) (x : S) (n : ℕ) :
    (jointStep T R)^[n] (x, []) = (T^[n] x, recordHistory T R n x) := by
  induction n with
  | zero => simp [recordHistory_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', recordHistory_succ]
    rfl

/-- **Bulk + record jointly loses nothing (`joint_step_injective`)**:
Whenever the underlying bulk step `T : S → S` is injective (in particular for any rotation
`rot θ`), the joint step `(s, r) ↦ (T s, r ++ [R s])` is injective on `S × List Code`: no two
distinct joint states ever merge. -/
theorem joint_step_injective {S Code : Type*} {T : S → S} (hT : Function.Injective T)
    (R : S → Code) :
    Function.Injective (jointStep T R) := by
  rintro ⟨s₁, r₁⟩ ⟨s₂, r₂⟩ heq
  have hs : T s₁ = T s₂ := congrArg Prod.fst heq
  have hr : r₁ ++ [R s₁] = r₂ ++ [R s₂] := congrArg Prod.snd heq
  have hs' : s₁ = s₂ := hT hs
  subst hs'
  have hr' : r₁ = r₂ := List.append_cancel_right hr
  exact Prod.ext rfl hr'

/-- When `T` has a left inverse `Tinv` (as `rot (-θ)` is for `rot θ`), `jointUndo Tinv` is a
global left inverse of `jointStep T R` on `S × List Code`. -/
theorem joint_step_left_inverse {S Code : Type*} {T Tinv : S → S}
    (hinv : Function.LeftInverse Tinv T) (R : S → Code) :
    Function.LeftInverse (jointUndo Tinv) (jointStep T R) := by
  rintro ⟨s, r⟩
  exact Prod.ext (hinv s) (List.dropLast_concat)

/-- `rot (-θ)` is the left (and two-sided) inverse of `rot θ` on `Phase`. -/
theorem rot_leftInverse (θ : ℝ) : Function.LeftInverse (rot (-θ)) (rot θ) := by
  intro y
  simp only [rot, QuotientAddGroup.mk_neg]
  abel

theorem rot_injective (θ : ℝ) : Function.Injective (rot θ) :=
  (rot_leftInverse θ).injective

/-- Truncating `recordHistory T R n s` to its first `m ≤ n` entries recovers
`recordHistory T R m s`. -/
theorem recordHistory_take {S Code : Type*} (T : S → S) (R : S → Code)
    {m n : ℕ} (hmn : m ≤ n) (s : S) :
    (recordHistory T R n s).take m = recordHistory T R m s := by
  obtain ⟨tail, htail⟩ := recordHistory_prefix T R hmn s
  rw [← htail, List.take_left' (recordHistory_length T R m s)]

/-- The set of bulk initial states compatible with having produced a given record `r : List Code`. -/
def compatibleBulk {S Code : Type*} (T : S → S) (R : S → Code) (r : List Code) : Set S :=
  { s : S | recordHistory T R r.length s = r }

/-- Auxiliary lemma: `arcReadout c` agrees on a positive right-neighborhood `[0, δ)` around any
initial phase `x` across the first `n` steps of rotation by `θ`. -/
private theorem exists_compatible_right_interval (θ c : ℝ) (x : Phase) (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ toUnit x + δ ≤ 1 ∧
      ∀ t : ℝ, 0 ≤ t → t < δ →
        recordHistory (rot θ) (arcReadout c) n (x + (t : Phase)) =
          recordHistory (rot θ) (arcReadout c) n x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1 - toUnit x, sub_pos.mpr (toUnit_lt_one x), by linarith, fun _ _ _ => ?_⟩
    simp [recordHistory_zero]
  · let u : Fin n → ℝ := fun i => toUnit (orbit θ x (i.val : ℤ))
    let gap : Fin n → ℝ := fun i => if u i < c then min (c - u i) (1 - u i) else 1 - u i
    have hgap_pos : ∀ i : Fin n, 0 < gap i := by
      intro i
      dsimp [gap]
      have hu1 : u i < 1 := toUnit_lt_one _
      split_ifs with huc
      · exact lt_min (sub_pos.mpr huc) (sub_pos.mpr hu1)
      · exact sub_pos.mpr hu1
    have hgap_le : ∀ i : Fin n, gap i ≤ 1 - u i := by
      intro i
      dsimp [gap]
      split_ifs
      · exact min_le_right _ _
      · exact le_rfl
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let δ : ℝ := Finset.univ.inf' hne gap
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun i _ => hgap_pos i
    have hδ_le_gap : ∀ i : Fin n, δ ≤ gap i := fun i => Finset.inf'_le gap (Finset.mem_univ i)
    have hδ_u0 : toUnit x + δ ≤ 1 := by
      have h0 : δ ≤ 1 - u ⟨0, hn⟩ := (hδ_le_gap ⟨0, hn⟩).trans (hgap_le ⟨0, hn⟩)
      have hu0 : u ⟨0, hn⟩ = toUnit x := by simp [u, orbit_zero]
      linarith
    refine ⟨δ, hδ_pos, hδ_u0, fun t ht0 htδ => ?_⟩
    unfold recordHistory
    congr 1
    funext i
    simp only [prefixRecord, orbitRead, rot_iterate]
    have ht_lt_gap : t < gap i := lt_of_lt_of_le htδ (hδ_le_gap i)
    have ht_lt_sub : t < 1 - u i := lt_of_lt_of_le ht_lt_gap (hgap_le i)
    have hui_nn : 0 ≤ u i := toUnit_nonneg _
    have hshift : orbit θ (x + (t : Phase)) (i.val : ℤ) = ((u i + t : ℝ) : Phase) := by
      have hadd : orbit θ (x + (t : Phase)) (i.val : ℤ) =
          orbit θ x (i.val : ℤ) + (t : Phase) := by
        simp only [orbit]
        abel
      rw [hadd]
      have hrep : orbit θ x (i.val : ℤ) = ((u i : ℝ) : Phase) := (coe_toUnit _).symm
      conv_lhs => rw [hrep]
      rw [← QuotientAddGroup.mk_add]
    have htoUnit : toUnit (orbit θ (x + (t : Phase)) (i.val : ℤ)) = u i + t := by
      rw [hshift, toUnit_coe]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    change decide (toUnit (orbit θ (x + (t : Phase)) (i.val : ℤ)) < c) =
      decide (u i < c)
    rw [htoUnit, decide_eq_decide]
    by_cases huc : u i < c
    · have ht_lt_c : t < c - u i := by
        have hle : gap i ≤ c - u i := by simp [gap, huc]
        exact lt_of_lt_of_le ht_lt_gap hle
      exact ⟨fun _ => huc, fun _ => by linarith⟩
    · exact ⟨fun h => (huc (by linarith)).elim, fun h => (huc h).elim⟩

/-- **The step on records alone is not autonomous (`record_step_not_autonomous`)**:
1. On general `(state, record)` pairs, for any non-constant readout `R` (`R s₁ ≠ R s₂`), there is
   no function `F : List Code → List Code` with `∀ s r, F (cutProj (s, r)) = cutProj (jointStep T R (s, r))`.
2. Stronger, on the actual attained trajectories of an irrational rotation `rot θ` with nontrivial
   `arcReadout c` (`0 < c < 1`): for **every** length `n : ℕ`, there exist two bulk states
   `s₁, s₂ ∈ OrbitSet θ x` that share the exact same length-`n` record yet produce different
   length-`(n + 1)` records. Hence no function `F : List Bool → List Bool` advances all attained
   length-`n` records without reading the discarded bulk state. -/
theorem record_step_not_autonomous {θ c : ℝ} (hθ : Irrational θ) (hc0 : 0 < c) (hc1 : c < 1)
    (x : Phase) :
    (¬ ∃ F : List Bool → List Bool,
        ∀ p : Phase × List Bool, F (cutProj p) = cutProj (jointStep (rot θ) (arcReadout c) p)) ∧
    (∀ n : ℕ,
      (∃ j k : ℕ,
        recordHistory (rot θ) (arcReadout c) n (orbit θ x (j : ℤ)) =
          recordHistory (rot θ) (arcReadout c) n (orbit θ x (k : ℤ)) ∧
        recordHistory (rot θ) (arcReadout c) (n + 1) (orbit θ x (j : ℤ)) ≠
          recordHistory (rot θ) (arcReadout c) (n + 1) (orbit θ x (k : ℤ))) ∧
      ¬ ∃ F : List Bool → List Bool,
        ∀ s : Phase, F (recordHistory (rot θ) (arcReadout c) n s) =
          recordHistory (rot θ) (arcReadout c) (n + 1) s) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨F, hF⟩
    have h0 := (arcReadout_not_injective hc0 hc1).2.1
    have h1 := (arcReadout_not_injective hc0 hc1).2.2
    have e0 := hF (((0 : ℝ) : Phase), [])
    have e1 := hF (((c : ℝ) : Phase), [])
    simp only [cutProj, jointStep, PrefixMonoid.recStep, List.nil_append, h0, h1] at e0 e1
    have htf : ([true] : List Bool) = [false] := e0.symm.trans e1
    exact Bool.noConfusion (List.cons.inj htf).1
  · intro n
    set w := arcItinerary θ c x
    have hstrict : complexity w n < complexity w (n + 1) :=
      (irrational_record_never_saturates hθ hc0 hc1 x).2.1 (Nat.lt_succ_self n)
    have hnotinj : ¬ Function.Injective (restrictFactor w n) := by
      intro hinj
      have hle : complexity w (n + 1) ≤ complexity w n :=
        Nat.card_le_card_of_injective (restrictFactor w n) hinj
      omega
    have hpair : ∃ u₁ u₂ : factors w (n + 1),
        u₁ ≠ u₂ ∧ restrictFactor w n u₁ = restrictFactor w n u₂ := by
      by_contra h
      push Not at h
      apply hnotinj
      intro u₁ u₂ heq
      by_contra hne
      exact h u₁ u₂ hne heq
    obtain ⟨⟨v₁, j, hj⟩, ⟨v₂, k, hk⟩, hne, hres⟩ := hpair
    have hpre_eq : factor w n j = factor w n k := by
      funext i
      have hsub := congrFun (congrArg Subtype.val hres) i
      change prefixCoarsen (Alphabet := fun _ => Bool) (Nat.le_succ n) v₁ i =
        prefixCoarsen (Alphabet := fun _ => Bool) (Nat.le_succ n) v₂ i at hsub
      rw [← hj, ← hk] at hsub
      exact hsub
    have hsucc_ne : factor w (n + 1) j ≠ factor w (n + 1) k := by
      intro heq
      apply hne
      exact Subtype.ext (hj.symm.trans (heq.trans hk))
    have hfactor_eq : ∀ (m r : ℕ), factor w m r =
        prefixRecord (orbitRead (rot θ) (arcReadout c)) m (orbit θ x (r : ℤ)) := by
      intro m r
      funext i
      simp only [w, arcItinerary, factor, prefixRecord, orbitRead, rot_iterate, Nat.cast_add, orbit_add]
    have hrec_eq :
        recordHistory (rot θ) (arcReadout c) n (orbit θ x (j : ℤ)) =
          recordHistory (rot θ) (arcReadout c) n (orbit θ x (k : ℤ)) := by
      unfold recordHistory
      rw [← hfactor_eq n j, ← hfactor_eq n k, hpre_eq]
    have hrec_ne :
        recordHistory (rot θ) (arcReadout c) (n + 1) (orbit θ x (j : ℤ)) ≠
          recordHistory (rot θ) (arcReadout c) (n + 1) (orbit θ x (k : ℤ)) := by
      intro heq
      apply hsucc_ne
      rw [hfactor_eq (n + 1) j, hfactor_eq (n + 1) k]
      exact List.ofFn_injective heq
    refine ⟨⟨j, k, hrec_eq, hrec_ne⟩, ?_⟩
    rintro ⟨F, hF⟩
    apply hrec_ne
    rw [← hF (orbit θ x (j : ℤ)), ← hF (orbit θ x (k : ℤ)), hrec_eq]

/-- **From the record side the discarded bulk state is underdetermined
(`record_underdetermines_bulk`)**:
For an irrational rotation `rot θ`, any nontrivial arc readout `arcReadout c` (`0 < c < 1`), any
initial phase `x`, and **any** record length `n : ℕ`:
1. infinitely many distinct points along the *same* forward orbit (`k ≥ N` for every `N : ℕ`)
   produce the exact same length-`n` record as `x` (using non-injectivity of `arcReadout c` via
   an open compatible right-interval together with `irrational_forward_orbit_dense`);
2. consequently, the compatible bulk fiber `compatibleBulk (rot θ) (arcReadout c) r_n` is
   infinite (and contains distinct states);
3. no decoder `decode : List Bool → Phase` can recover the initial bulk state `s`, nor the
   post-step bulk state `(rot θ)^[n] s`, from the length-`n` record alone. -/
theorem record_underdetermines_bulk {θ : ℝ} (hθ : Irrational θ) (c : ℝ)
    (x : Phase) (n : ℕ) :
    let r := recordHistory (rot θ) (arcReadout c) n x
    (∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
      orbit θ x (k : ℤ) ∈ compatibleBulk (rot θ) (arcReadout c) r) ∧
    (compatibleBulk (rot θ) (arcReadout c) r).Infinite ∧
    (¬ ∃ decode : List Bool → Phase,
      ∀ s : Phase, decode (recordHistory (rot θ) (arcReadout c) n s) = s) ∧
    (¬ ∃ decode : List Bool → Phase,
      ∀ s : Phase, decode (recordHistory (rot θ) (arcReadout c) n s) = (rot θ)^[n] s) := by
  dsimp only
  set r := recordHistory (rot θ) (arcReadout c) n x
  obtain ⟨δ, hδ_pos, hδ_le, hcompat⟩ := exists_compatible_right_interval θ c x n
  have horb_hits : ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
      orbit θ x (k : ℤ) ∈ compatibleBulk (rot θ) (arcReadout c) r := by
    intro N
    let u₀ : ℝ := toUnit x
    have hu₀_nn : 0 ≤ u₀ := toUnit_nonneg x
    obtain ⟨m, hm_lo, hm_hi⟩ :=
      irrational_forward_orbit_dense hθ (orbit θ x (N : ℤ)) hu₀_nn (by linarith) hδ_le
    refine ⟨N + m, Nat.le_add_right N m, ?_⟩
    set y : Phase := orbit θ x ((N + m : ℕ) : ℤ)
    have hy_eq : y = orbit θ (orbit θ x (N : ℤ)) (m : ℤ) := by
      simp only [y, Nat.cast_add, orbit_add]
    set t : ℝ := toUnit y - u₀
    have ht0 : 0 ≤ t := by dsimp [t]; rw [hy_eq]; linarith
    have htδ : t < δ := by dsimp [t]; rw [hy_eq]; linarith
    have hy_shift : y = x + (t : Phase) := by
      have h1 : y = ((toUnit y : ℝ) : Phase) := (coe_toUnit y).symm
      have h2 : x = ((u₀ : ℝ) : Phase) := (coe_toUnit x).symm
      have hsum : toUnit y = u₀ + t := by dsimp [t]; ring
      rw [h1, hsum, QuotientAddGroup.mk_add, ← h2]
    change recordHistory (rot θ) (arcReadout c) r.length y = r
    rw [show r.length = n from recordHistory_length _ _ _ _, hy_shift]
    exact hcompat t ht0 htδ
  have hinf : (compatibleBulk (rot θ) (arcReadout c) r).Infinite := by
    intro hfin
    let S_nat : Set ℕ := { k : ℕ | orbit θ x (k : ℤ) ∈ compatibleBulk (rot θ) (arcReadout c) r }
    have hS_fin : S_nat.Finite := by
      refine hfin.preimage ?_
      intro a _ b _ heq
      have h := incommensurate_orbit_injective hθ x heq
      omega
    obtain ⟨N, hN⟩ := hS_fin.bddAbove
    obtain ⟨k, hk_ge, hk_mem⟩ := horb_hits (N + 1)
    have hk_le : k ≤ N := hN hk_mem
    omega
  obtain ⟨k₁, hk₁_ge, hk₁_mem⟩ := horb_hits 1
  have hne_x : orbit θ x (k₁ : ℤ) ≠ x := by
    intro heq
    have h0 := incommensurate_orbit_injective hθ x (heq.trans (orbit_zero θ x).symm)
    omega
  have hrec_same :
      recordHistory (rot θ) (arcReadout c) n (orbit θ x (k₁ : ℤ)) =
        recordHistory (rot θ) (arcReadout c) n x := by
    have hm : recordHistory (rot θ) (arcReadout c) r.length (orbit θ x (k₁ : ℤ)) = r := hk₁_mem
    rwa [recordHistory_length] at hm
  refine ⟨horb_hits, hinf, ?_, ?_⟩
  · rintro ⟨decode, hdec⟩
    apply hne_x
    calc
      orbit θ x (k₁ : ℤ) = decode (recordHistory (rot θ) (arcReadout c) n (orbit θ x (k₁ : ℤ))) :=
        (hdec _).symm
      _ = decode (recordHistory (rot θ) (arcReadout c) n x) := congrArg decode hrec_same
      _ = x := hdec x
  · rintro ⟨decode, hdec⟩
    have hrot_ne : (rot θ)^[n] (orbit θ x (k₁ : ℤ)) ≠ (rot θ)^[n] x := by
      intro heq
      exact hne_x ((rot_injective θ).iterate n heq)
    apply hrot_ne
    calc
      (rot θ)^[n] (orbit θ x (k₁ : ℤ)) =
          decode (recordHistory (rot θ) (arcReadout c) n (orbit θ x (k₁ : ℤ))) := (hdec _).symm
      _ = decode (recordHistory (rot θ) (arcReadout c) n x) := congrArg decode hrec_same
      _ = (rot θ)^[n] x := hdec x

/-- **The arrow lives on the record side (`arrow_lives_on_record_side`)**:
Contrasts the bulk / joint `(bulk, record)` description against the cut-projected record
description for an irrational rotation `rot θ` and nontrivial arc readout `arcReadout c`:
1. **Joint / bulk side (lossless and mirror-symmetric)**:
   - `jointStep (rot θ) (arcReadout c)` is injective and globally left-invertible via
     `jointUndo (rot (-θ))`: bulk + record jointly loses zero information.
   - The bulk dynamics `rotBulk θ` is mirror-symmetric (`reflectOrbit θ x` reverses `orbitLt θ x`)
     and forbids `ExitWithoutReturn` everywhere.
2. **Projected / record side (directed, irreversible, underdetermined, non-autonomous)**:
   - Projected states `cutProj ((jointStep (rot θ) (arcReadout c))^[n] (x, []))` equal
     `recordHistory (rot θ) (arcReadout c) n x`, grow by strict prefixes, and break the mirror
     symmetry (`orbitLt (-θ) x`).
   - Within append-only dynamics (`PrefixMonoid`), `recStep` exits `recordLenLe` without return
     and has no left inverse (`OscillatorArrow.record_arrow_needs_erasure`).
   - Projecting away the bulk makes the dynamics non-autonomous (`record_step_not_autonomous`)
     and leaves the bulk state infinitely underdetermined at every length `n`
     (`record_underdetermines_bulk`).

*Flag*: on `Phase × List Bool`, `jointStep` is injective and left-invertible (loses no state),
yet its tape coordinate grows in length along forward iteration because `List Bool` is one-sided
from `[]`. Absence of direction holds strictly for the reversible bulk `rotBulk θ`; on the joint
space what holds is zero information loss, while loss, irreversibility, and non-autonomy enter
at the cut (`cutProj`) and the append-only constraint (`PrefixMonoid`). -/
theorem arrow_lives_on_record_side {θ c : ℝ} (hθ : Irrational θ) (hc0 : 0 < c) (hc1 : c < 1)
    (x : Phase) :
    -- (1) Joint / bulk side: lossless joint step + undirected bulk
    (Function.Injective (jointStep (rot θ) (arcReadout c)) ∧
      Function.LeftInverse (jointUndo (rot (-θ))) (jointStep (rot θ) (arcReadout c)) ∧
      (∀ y z : OrbitSet θ x,
        orbitLt θ x (reflectOrbit θ x y) (reflectOrbit θ x z) ↔ orbitLt θ x z y) ∧
      (∀ C : Set Phase, ¬ ExitWithoutReturn (rotBulk θ) C)) ∧
    -- (2) Record (projected) side: directed, irreversible in PrefixMonoid, non-autonomous, underdetermined
    ((∀ n : ℕ, cutProj ((jointStep (rot θ) (arcReadout c))^[n] (x, [])) =
        recordHistory (rot θ) (arcReadout c) n x) ∧
      (∀ m n : ℕ, m < n →
        recordHistory (rot θ) (arcReadout c) m x <+: recordHistory (rot θ) (arcReadout c) n x ∧
        ¬ (recordHistory (rot θ) (arcReadout c) n x <+: recordHistory (rot θ) (arcReadout c) m x)) ∧
      (¬ ∀ m n : ℕ,
        (recordHistory (rot θ) (arcReadout c) m x <+: recordHistory (rot θ) (arcReadout c) n x ∧
         recordHistory (rot θ) (arcReadout c) m x ≠ recordHistory (rot θ) (arcReadout c) n x) →
        orbitLt (-θ) x (toNegOrbit θ x (orbitNat θ x m)) (toNegOrbit θ x (orbitNat θ x n))) ∧
      (∀ m' : PrefixMonoid Phase Bool,
        m' * PrefixMonoid.recStep (rot θ) (arcReadout c) ≠ 1) ∧
      (∀ n : ℕ, ¬ ∃ F : List Bool → List Bool,
        ∀ s : Phase, F (recordHistory (rot θ) (arcReadout c) n s) =
          recordHistory (rot θ) (arcReadout c) (n + 1) s) ∧
      (∀ n : ℕ, (compatibleBulk (rot θ) (arcReadout c)
        (recordHistory (rot θ) (arcReadout c) n x)).Infinite)) := by
  have hmir := reversible_order_has_mirror hθ x
  have hcol := (arcReadout_not_injective hc0 hc1).1
  have hrec := record_arrow_needs_erasure (rot θ) (arcReadout c) hcol
  have harr := arrow_from_change hθ x (arcReadout c)
  have hnonaut := record_step_not_autonomous hθ hc0 hc1 x
  refine ⟨⟨joint_step_injective (rot_injective θ) (arcReadout c),
      joint_step_left_inverse (rot_leftInverse θ) (arcReadout c),
      hmir.2.2.2.1.2.2.2,
      fun C => (hmir.2.2.2.2.2 C).1⟩,
    ⟨fun n => by rw [jointStep_iterate],
      fun m n hmn => ⟨(record_prefix_arrow (rot θ) (arcReadout c) x hmn).1,
        (record_prefix_arrow (rot θ) (arcReadout c) x hmn).2.1⟩,
      harr.2,
      hrec.2.1,
      fun n => (hnonaut.2 n).2,
      fun n => (record_underdetermines_bulk hθ c x n).2.1⟩⟩

end TheCut

/-! ## 3. Time = metatime registered -/

section RegisteredTime

/-- The forward half-orbit `{ orbitNat θ x n | n : ℕ }` inside `OrbitSet θ x`. -/
noncomputable def ForwardHalfOrbit (θ : ℝ) (x : Phase) : Set (OrbitSet θ x) :=
  Set.range (orbitNat θ x)

/-- The set of cumulative records attained along the forward trajectory from `x`. -/
def RecordOrbit {S Code : Type*} (T : S → S) (R : S → Code) (x : S) : Set (List Code) :=
  Set.range (fun n : ℕ => recordHistory T R n x)

/-- An attained record along the forward trajectory from `x`, wrapped as a dedicated type so its
prefix partial order `<+:` is canonical and never shadowed by lexicographic list order. -/
@[ext]
structure RecordPoint {S Code : Type*} (T : S → S) (R : S → Code) (x : S) where
  val : List Code
  mem : val ∈ RecordOrbit T R x

private theorem list_prefix_antisymm {α : Type*} {a b : List α} (hab : a <+: b) (hba : b <+: a) :
    a = b := by
  obtain ⟨t, ht⟩ := hab
  have hlen := hba.length_le
  rw [← ht, List.length_append] at hlen
  have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by omega)
  simp [ht0] at ht
  exact ht

/-- Canonical prefix partial order on attained records `RecordPoint T R x`:
`a ≤ b` iff `a.val <+: b.val`, and `a < b` iff `a.val <+: b.val ∧ a.val ≠ b.val`. -/
instance recordPointPartialOrder {S Code : Type*} (T : S → S) (R : S → Code) (x : S) :
    PartialOrder (RecordPoint T R x) where
  le a b := a.val <+: b.val
  lt a b := a.val <+: b.val ∧ a.val ≠ b.val
  le_refl a := List.prefix_refl a.val
  le_trans _ _ _ := List.IsPrefix.trans
  le_antisymm a b hab hba := RecordPoint.ext (list_prefix_antisymm hab hba)
  lt_iff_le_not_ge a b := by
    constructor
    · rintro ⟨hpre, hne⟩
      exact ⟨hpre, fun hrev => hne (list_prefix_antisymm hpre hrev)⟩
    · rintro ⟨hpre, hnot⟩
      exact ⟨hpre, fun heq => hnot (heq ▸ List.prefix_refl _)⟩

/-- Order isomorphism between the forward half-orbit (equipped with the metatime order
`orbitLinearOrder hθ x`) and the attained record trajectory (equipped with prefix order
`recordPointPartialOrder`). -/
noncomputable def forwardToRecordOrderIso {θ : ℝ} (hθ : Irrational θ) (x : Phase)
    {Code : Type*} (R : Phase → Code) :
    letI := orbitLinearOrder hθ x
    ForwardHalfOrbit θ x ≃o RecordPoint (rot θ) R x := by
  let _ := orbitLinearOrder hθ x
  refine
    { toFun := fun y =>
        ⟨recordHistory (rot θ) R (orbitIndex hθ x y.1).toNat x,
          (orbitIndex hθ x y.1).toNat, rfl⟩
      invFun := fun r => ⟨orbitNat θ x r.val.length, r.val.length, rfl⟩
      left_inv := ?_
      right_inv := ?_
      map_rel_iff' := ?_ }
  · rintro ⟨_, n, rfl⟩
    apply Subtype.ext
    change orbitNat θ x (recordHistory (rot θ) R (orbitIndex hθ x (orbitNat θ x n)).toNat x).length =
      orbitNat θ x n
    simp [orbitNat, recordHistory_length]
  · rintro ⟨_, n, rfl⟩
    apply RecordPoint.ext
    change recordHistory (rot θ) R (orbitIndex hθ x (orbitNat θ x (recordHistory (rot θ) R n x).length)).toNat x =
      recordHistory (rot θ) R n x
    simp [orbitNat, recordHistory_length]
  · rintro ⟨_, m, rfl⟩ ⟨_, n, rfl⟩
    change recordHistory (rot θ) R (orbitIndex hθ x (orbitNat θ x m)).toNat x <+:
        recordHistory (rot θ) R (orbitIndex hθ x (orbitNat θ x n)).toNat x ↔
      orbitIndex hθ x (orbitNat θ x m) ≤ orbitIndex hθ x (orbitNat θ x n)
    simp only [orbitNat, orbitIndex_orbit, Int.toNat_natCast, Int.ofNat_le]
    constructor
    · intro hpre
      have hlen := hpre.length_le
      simpa only [recordHistory_length] using hlen
    · intro hmn
      exact recordHistory_prefix (rot θ) R hmn x

/-- **Time is metatime registered (`time_is_registered_metatime`)**:
1. **Order isomorphism**: the metatime order `orbitLinearOrder hθ x` restricted to the forward
   half-orbit `ForwardHalfOrbit θ x` is order-isomorphic (`OrderIso`) to the attained record
   trajectory `RecordPoint (rot θ) R x` under the prefix order `<+:`.
2. **Direction selected**: strict prefix order on records coincides with `orbitLt θ x` and rules
   out the mirror order `orbitLt (-θ) x`.
3. **Count supplied**: `List.length` strictly increases along the record prefix order and recovers
   the forward tick count `(orbitIndex hθ x y.1).toNat` on every state of the forward half-orbit.
4. **Logarithmic scale-clock rigidity (`NestedPulseClock.nested_clock_is_log`)**: whenever a
   monotone clock `F` on `(0, ∞)` is calibrated by opposing incommensurate expand (`× a`, `+ α`)
   and collapse (`÷ b`, `- β`) beats, `F` is forced to be logarithmic in scale:
   `F s = F 1 + (α / Real.log a) * Real.log s` for all `s > 0`.

*Flag*: parts (1)–(3) hold for *any* readout `R` (even a constant one) because the tape length
`n` itself tracks the forward iteration step; nontriviality of the *content* of the record
requires a non-injective readout and irrational `θ` (Sections 2, 4, and 5). Part (4) links
directly to `NestedPulseClock.nested_clock_is_log` for scale-calibrated clocks. -/
theorem time_is_registered_metatime {θ : ℝ} (hθ : Irrational θ) (x : Phase)
    {Code : Type*} (R : Phase → Code) :
    letI := orbitLinearOrder hθ x
    -- (1) Order isomorphism between forward half-orbit and prefix-ordered records
    (∃ e : ForwardHalfOrbit θ x ≃o RecordPoint (rot θ) R x,
      (∀ n : ℕ, (e ⟨orbitNat θ x n, n, rfl⟩).val = recordHistory (rot θ) R n x) ∧
      (∀ y : ForwardHalfOrbit θ x, (e y).val.length = (orbitIndex hθ x y.1).toNat)) ∧
    -- (2) Picks one of the two mirror directions
    ((∀ m n : ℕ,
        orbitLt θ x (orbitNat θ x m) (orbitNat θ x n) ↔
          (recordHistory (rot θ) R m x <+: recordHistory (rot θ) R n x ∧
           recordHistory (rot θ) R m x ≠ recordHistory (rot θ) R n x)) ∧
      (¬ ∀ m n : ℕ,
        (recordHistory (rot θ) R m x <+: recordHistory (rot θ) R n x ∧
         recordHistory (rot θ) R m x ≠ recordHistory (rot θ) R n x) →
        orbitLt (-θ) x (toNegOrbit θ x (orbitNat θ x m)) (toNegOrbit θ x (orbitNat θ x n)))) ∧
    -- (3) Record length is a strictly increasing count on the record order
    (∀ r₁ r₂ : RecordPoint (rot θ) R x, r₁ < r₂ → r₁.val.length < r₂.val.length) ∧
    -- (4) With opposing incommensurate expand/collapse beats, the clock is forced logarithmic
    (∀ {F : ℝ → ℝ} {a b α β : ℝ},
      1 < a → 1 < b → Irrational (Real.log a / Real.log b) →
      MonotoneOn F (Set.Ioi 0) →
      (∀ s : ℝ, ExpandCollapseReach a b s → F (a * s) = F s + α) →
      (∀ s : ℝ, ExpandCollapseReach a b s → F (s / b) = F s - β) →
      ∀ s : ℝ, 0 < s → F s = F 1 + (α / Real.log a) * Real.log s) := by
  let _ := orbitLinearOrder hθ x
  refine ⟨⟨forwardToRecordOrderIso hθ x R, ?_, ?_⟩, arrow_from_change hθ x R, ?_, ?_⟩
  · intro n
    change recordHistory (rot θ) R (orbitIndex hθ x (orbitNat θ x n)).toNat x =
      recordHistory (rot θ) R n x
    simp [orbitNat]
  · rintro ⟨_, n, rfl⟩
    change (recordHistory (rot θ) R (orbitIndex hθ x (orbitNat θ x n)).toNat x).length =
      (orbitIndex hθ x (orbitNat θ x n)).toNat
    simp [recordHistory_length]
  · rintro ⟨_, m, rfl⟩ ⟨_, n, rfl⟩ ⟨hpre, hne⟩
    have hle : m ≤ n := by
      have := hpre.length_le
      simpa only [recordHistory_length] using this
    have hlt : m < n := lt_of_le_of_ne hle (by rintro rfl; exact hne rfl)
    simpa only [recordHistory_length] using hlt
  · intro F a b α β ha hb hirr hmono hexp hcol
    exact (nested_clock_is_log ha hb hirr hmono hexp hcol).2.2

end RegisteredTime

/-! ## 4. Past from the empty record -/

section EmptyRecordPast

/-- At the empty record `[]`, no bulk state is excluded: every bulk state is compatible. -/
theorem compatibleBulk_nil {S Code : Type*} (T : S → S) (R : S → Code) :
    compatibleBulk T R [] = Set.univ := by
  ext s
  simp [compatibleBulk, recordHistory_zero]

/-- Extending a record can only shrink the set of compatible bulk states: `compatibleBulk` is
antitone with respect to the prefix order `<+:`. -/
theorem compatibleBulk_antitone {S Code : Type*} (T : S → S) (R : S → Code)
    {r₁ r₂ : List Code} (hpre : r₁ <+: r₂) :
    compatibleBulk T R r₂ ⊆ compatibleBulk T R r₁ := by
  intro s hs
  change recordHistory T R r₂.length s = r₂ at hs
  change recordHistory T R r₁.length s = r₁
  have hle : r₁.length ≤ r₂.length := hpre.length_le
  have htake : r₂.take r₁.length = r₁ := by
    obtain ⟨t, rfl⟩ := hpre
    exact List.take_left' rfl
  calc
    recordHistory T R r₁.length s = (recordHistory T R r₂.length s).take r₁.length :=
      (recordHistory_take T R hle s).symm
    _ = r₂.take r₁.length := congrArg (List.take r₁.length) hs
    _ = r₁ := htake

/-- **The past is the empty record (`past_is_empty_record`)**:
1. The empty record `[]` belongs to `RecordOrbit (rot θ) (arcReadout c) x` and is the least
   element under prefix order (`[] <+: r` for every record `r`).
2. At `[]`, the compatible bulk set is maximal (`Set.univ`, nothing excluded).
3. As records extend under `<+:`, the compatible bulk set is non-increasing (`⊆`), and for any
   finite sample `A : Finset Phase` of bulk states, the count of compatible states in `A` is
   maximal at `[]` and antitone under `<+:`.
4. For irrational `θ` and nontrivial `0 < c < 1`, at **every** length `n : ℕ` there exists an
   attained length-`n` record `r` along the orbit whose extension `r'` strictly shrinks the
   compatible bulk (`compatibleBulk ... r' ⊂ compatibleBulk ... r`), driven by Morse–Hedlund
   complexity growth.

*Flag*: identifying the past with the empty record `[]` is a conceptual identification; the
order-theoretic and set-inclusion mathematics here is light (strict shrinking at every `n` rides
on `record_step_not_autonomous` / `OscillatorArrow.morse_hedlund_strict`). -/
theorem past_is_empty_record {θ c : ℝ} (hθ : Irrational θ) (hc0 : 0 < c) (hc1 : c < 1)
    (x : Phase) :
    -- (1) Empty record is in RecordOrbit and is the least element under prefix
    (([] : List Bool) ∈ RecordOrbit (rot θ) (arcReadout c) x ∧
      ∀ r : List Bool, ([] : List Bool) <+: r) ∧
    -- (2) Maximal compatible bulk at [] (nothing excluded)
    (compatibleBulk (rot θ) (arcReadout c) [] = Set.univ) ∧
    -- (3) Antitone in prefix (both as sets and as cardinalities on any finite sample A)
    ((∀ {r₁ r₂ : List Bool}, r₁ <+: r₂ →
        compatibleBulk (rot θ) (arcReadout c) r₂ ⊆ compatibleBulk (rot θ) (arcReadout c) r₁) ∧
      (∀ (A : Finset Phase) {r₁ r₂ : List Bool}, r₁ <+: r₂ →
        (A.filter (fun s => recordHistory (rot θ) (arcReadout c) r₂.length s = r₂)).card ≤
          (A.filter (fun s => recordHistory (rot θ) (arcReadout c) r₁.length s = r₁)).card)) ∧
    -- (4) Strict shrinking at every length n along the irrational orbit
    (∀ n : ℕ, ∃ j : ℕ,
      let s := orbit θ x (j : ℤ)
      let r := recordHistory (rot θ) (arcReadout c) n s
      let r' := recordHistory (rot θ) (arcReadout c) (n + 1) s
      r <+: r' ∧
      compatibleBulk (rot θ) (arcReadout c) r' ⊂ compatibleBulk (rot θ) (arcReadout c) r) := by
  classical
  refine ⟨⟨⟨0, recordHistory_zero _ _ _⟩, fun r => List.nil_prefix⟩,
    compatibleBulk_nil (rot θ) (arcReadout c),
    ⟨fun hpre => compatibleBulk_antitone (rot θ) (arcReadout c) hpre, ?_⟩, ?_⟩
  · intro A r₁ r₂ hpre
    refine Finset.card_le_card ?_
    intro s hs
    simp only [Finset.mem_filter] at hs ⊢
    exact ⟨hs.1, compatibleBulk_antitone (rot θ) (arcReadout c) hpre hs.2⟩
  · intro n
    obtain ⟨j, k, heq, hne⟩ := (record_step_not_autonomous hθ hc0 hc1 x).2 n |>.1
    refine ⟨j, ?_, ?_⟩
    · exact recordHistory_prefix (rot θ) (arcReadout c) (Nat.le_succ n) (orbit θ x (j : ℤ))
    · have hpre :
          recordHistory (rot θ) (arcReadout c) n (orbit θ x (j : ℤ)) <+:
            recordHistory (rot θ) (arcReadout c) (n + 1) (orbit θ x (j : ℤ)) :=
        recordHistory_prefix (rot θ) (arcReadout c) (Nat.le_succ n) (orbit θ x (j : ℤ))
      refine Set.ssubset_iff_subset_ne.mpr
        ⟨compatibleBulk_antitone (rot θ) (arcReadout c) hpre, ?_⟩
      intro hseteq
      have hk_mem : orbit θ x (k : ℤ) ∈
          compatibleBulk (rot θ) (arcReadout c)
            (recordHistory (rot θ) (arcReadout c) n (orbit θ x (j : ℤ))) := by
        change recordHistory (rot θ) (arcReadout c)
            (recordHistory (rot θ) (arcReadout c) n (orbit θ x (j : ℤ))).length
            (orbit θ x (k : ℤ)) = _
        rw [recordHistory_length]
        exact heq.symm
      rw [← hseteq] at hk_mem
      change recordHistory (rot θ) (arcReadout c)
          (recordHistory (rot θ) (arcReadout c) (n + 1) (orbit θ x (j : ℤ))).length
          (orbit θ x (k : ℤ)) = _ at hk_mem
      rw [recordHistory_length] at hk_mem
      exact hne hk_mem.symm

/-- Every `factors w n` is nonempty (witnessed by the factor at position `0`). -/
instance factors_nonempty {α : Type*} (w : ℕ → α) (n : ℕ) : Nonempty (factors w n) :=
  ⟨⟨factor w n 0, 0, rfl⟩⟩

/-- Record entropy at length `n`: `Real.log (complexity w n)`, i.e. the logarithm of the number of
distinguishable length-`n` records along `w`. By `recordEntropy_eq_shannonEntropy_uniform`, this
coincides with `Landauer.shannonEntropy` of the uniform distribution on `factors w n`. -/
noncomputable def recordEntropy {α : Type*} (w : ℕ → α) (n : ℕ) : ℝ :=
  Real.log (complexity w n : ℝ)

/-- `recordEntropy w n` equals `Landauer.shannonEntropy` of the uniform distribution on the finite
space of distinguishable length-`n` records `factors w n`. -/
theorem recordEntropy_eq_shannonEntropy_uniform {α : Type*} [Finite α] (w : ℕ → α) (n : ℕ)
    [Fintype (factors w n)] :
    recordEntropy w n = shannonEntropy (ProbDist.uniform (Ω := factors w n)) := by
  rw [shannonEntropy_uniform]
  unfold recordEntropy complexity
  rw [Nat.card_eq_fintype_card]

theorem recordEntropy_zero {α : Type*} (w : ℕ → α) : recordEntropy w 0 = 0 := by
  simp [recordEntropy, complexity_zero]

theorem recordEntropy_mono {α : Type*} [Finite α] (w : ℕ → α) : Monotone (recordEntropy w) := by
  intro m n hmn
  unfold recordEntropy
  have hpos : (0 : ℝ) < (complexity w m : ℝ) := by
    have h1 : 1 ≤ complexity w m := by
      rw [← complexity_zero w]
      exact complexity_mono w (Nat.zero_le m)
    exact_mod_cast h1
  exact Real.log_le_log hpos (by exact_mod_cast complexity_mono w hmn)

/-- **Record entropy rises from `0` at the empty record (`record_entropy_rises`)**:
For an irrational rotation `θ`, nontrivial arc `0 < c < 1`, and any initial phase `x`:
1. `recordEntropy (arcItinerary θ c x) 0 = 0` at the empty record;
2. `recordEntropy (arcItinerary θ c x)` is strictly increasing (`StrictMono`);
3. `Real.log (n + 1) ≤ recordEntropy (arcItinerary θ c x) n` for all `n : ℕ`, and
   `recordEntropy (arcItinerary θ c x)` diverges to `+∞` (`Tendsto ... atTop atTop`);
4. for the Sturmian arc `c = Int.fract θ`, `recordEntropy` is exact: `Real.log (n + 1)`;
5. contrast: for any rational rotation `q : ℚ`, `recordEntropy` stalls at `n = q.den`.

*Flag*: this is the identification of `Real.log (complexity w n)` (equivalently
`Landauer.shannonEntropy` of the uniform distribution over length-`n` factors) as record entropy;
the mathematics is light, riding on `OscillatorArrow.irrational_record_never_saturates`,
`sturmian_complexity`, and `commensurate_record_saturates`. -/
theorem record_entropy_rises {θ c : ℝ} (hθ : Irrational θ) (hc0 : 0 < c) (hc1 : c < 1)
    (x : Phase) (q : ℚ) :
    recordEntropy (arcItinerary θ c x) 0 = 0 ∧
    StrictMono (recordEntropy (arcItinerary θ c x)) ∧
    (∀ n : ℕ, Real.log ((n + 1 : ℕ) : ℝ) ≤ recordEntropy (arcItinerary θ c x) n) ∧
    Tendsto (recordEntropy (arcItinerary θ c x)) atTop atTop ∧
    (∀ n : ℕ, recordEntropy (arcItinerary θ (Int.fract θ) x) n = Real.log ((n + 1 : ℕ) : ℝ)) ∧
    (∀ n : ℕ, q.den ≤ n →
      recordEntropy (arcItinerary (q : ℝ) c x) n =
        recordEntropy (arcItinerary (q : ℝ) c x) q.den) := by
  have hirr := irrational_record_never_saturates hθ hc0 hc1 x
  have hstrict : StrictMono (recordEntropy (arcItinerary θ c x)) := by
    intro m n hmn
    unfold recordEntropy
    have hpos : (0 : ℝ) < (complexity (arcItinerary θ c x) m : ℝ) := by
      have h1 : 1 ≤ complexity (arcItinerary θ c x) m :=
        le_trans (Nat.succ_le_succ (Nat.zero_le m)) (hirr.2.2 m)
      exact_mod_cast h1
    exact Real.log_lt_log hpos (by exact_mod_cast hirr.2.1 hmn)
  have hlower : ∀ n : ℕ, Real.log ((n + 1 : ℕ) : ℝ) ≤ recordEntropy (arcItinerary θ c x) n := by
    intro n
    unfold recordEntropy
    exact Real.log_le_log (by positivity) (by exact_mod_cast hirr.2.2 n)
  have htend : Tendsto (recordEntropy (arcItinerary θ c x)) atTop atTop := by
    have hlog_nat : Tendsto (fun n : ℕ => Real.log ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    exact tendsto_atTop_mono hlower hlog_nat
  have hsturm : ∀ n : ℕ,
      recordEntropy (arcItinerary θ (Int.fract θ) x) n = Real.log ((n + 1 : ℕ) : ℝ) := by
    intro n
    simp [recordEntropy, sturmian_complexity hθ x n]
  have hrat : ∀ n : ℕ, q.den ≤ n →
      recordEntropy (arcItinerary (q : ℝ) c x) n =
        recordEntropy (arcItinerary (q : ℝ) c x) q.den := by
    intro n hn
    unfold recordEntropy arcItinerary
    have hc := (commensurate_record_saturates q x (arcReadout c)).2.2 n hn
    exact congrArg (fun k : ℕ => Real.log (k : ℝ)) hc
  exact ⟨recordEntropy_zero _, hstrict, hlower, htend, hsturm, hrat⟩

end EmptyRecordPast

/-! ## 5. Entropy follows the record: bounded memory, reset, and Landauer heat -/

section EntropyFollowsRecord

/-- **Finite storage cannot separate Sturmian records (`finite_storage_cannot_separate_sturmian`)**:
For an irrational rotation `θ` with the Sturmian arc `c = Int.fract θ`, there are `n + 1`
distinguishable length-`n` records (`OscillatorArrow.sturmian_complexity`). Consequently, any
fixed finite store `Storage` of capacity `B = Fintype.card Storage` both saturates at `≤ B`
(`OscillatorArrow.finite_storage_saturates`) and cannot support an injective encoding of the
length-`n` Sturmian records once `n ≥ B`. -/
theorem finite_storage_cannot_separate_sturmian {θ : ℝ} (hθ : Irrational θ) (x : Phase)
    (Storage : Type*) [Fintype Storage] :
    (∀ (store : ℕ → Phase → Storage) (n : ℕ),
      Nat.card (Set.range (fun k : Fin n => store k.val x)) ≤ Fintype.card Storage) ∧
    (∀ n : ℕ, Fintype.card Storage ≤ n →
      ¬ ∃ encode : factors (arcItinerary θ (Int.fract θ) x) n → Storage,
          Function.Injective encode) := by
  refine ⟨fun store n => finite_storage_saturates store x n, ?_⟩
  rintro n hn ⟨encode, hinj⟩
  have hle : Nat.card (factors (arcItinerary θ (Int.fract θ) x) n) ≤ Nat.card Storage :=
    Nat.card_le_card_of_injective encode hinj
  have hsturm : Nat.card (factors (arcItinerary θ (Int.fract θ) x) n) = n + 1 :=
    sturmian_complexity hθ x n
  rw [hsturm, Nat.card_eq_fintype_card] at hle
  omega

/-- A bounded-memory resetting recorder storing `M` binary cells without erasure and then executing
a one-bit Second-Law write-and-reset cycle (`Landauer.BitRegistrationCycle`) at every step
`n ≥ M` so the bounded memory can be reused as the record extends.

*Explicit hypotheses*:
1. Fixed finite capacity `M` bits;
2. Beyond step `M`, each new bit overwrites a cell via a Second-Law reset cycle starting from
   the uniform binary distribution `ProbDist.uniformBit`. -/
structure ResettingBitRecorder (M : ℕ) (bath : ThermalBath) where
  /-- One-bit write-and-reset thermodynamic cycle executed at the `k`-th overwrite (`n = M + k`). -/
  cycle : ℕ → BitRegistrationCycle bath

namespace ResettingBitRecorder

/-- Cumulative heat delivered to the thermal bath through step `n` (zero while filling the
initial `M`-bit buffer; one reset cycle per step thereafter). -/
noncomputable def cumHeat {M : ℕ} {bath : ThermalBath}
    (rec : ResettingBitRecorder M bath) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n - M), (rec.cycle k).totalHeat

/-- Cumulative entropy delivered to the thermal bath (`Q / T`) through step `n`. -/
noncomputable def cumBathEntropy {M : ℕ} {bath : ThermalBath}
    (rec : ResettingBitRecorder M bath) (n : ℕ) : ℝ :=
  bath.entropyChange (rec.cumHeat n)

/-- Each overwrite cycle dissipates at least `k_B T ln 2` of heat (via `ClockEntropyCost.landauer_heat`
and `Landauer.RegistrationCycle.write_heat_nonneg`). -/
theorem cycle_heat_ge {M : ℕ} {bath : ThermalBath}
    (rec : ResettingBitRecorder M bath) (k : ℕ) :
    heatCost bath (Real.log 2) ≤ (rec.cycle k).totalHeat := by
  have hS : Real.log 2 ≤ shannonEntropy (rec.cycle k).reset.initial -
      shannonEntropy (rec.cycle k).reset.final := by
    rw [(rec.cycle k).reset_init, (rec.cycle k).reset_final,
      shannonEntropy_uniformBit, shannonEntropy_pointMass, sub_zero]
  have hreset : heatCost bath (Real.log 2) ≤ (rec.cycle k).reset.heat :=
    landauer_heat (rec.cycle k).reset hS
  have hwrite : 0 ≤ (rec.cycle k).write.heat := (rec.cycle k).write_heat_nonneg
  unfold RegistrationCycle.totalHeat
  linarith

theorem cumHeat_ge {M : ℕ} {bath : ThermalBath}
    (rec : ResettingBitRecorder M bath) (n : ℕ) :
    ((n - M : ℕ) : ℝ) * (bath.kT * Real.log 2) ≤ rec.cumHeat n := by
  unfold cumHeat
  calc
    ((n - M : ℕ) : ℝ) * (bath.kT * Real.log 2)
        = ∑ _k ∈ Finset.range (n - M), heatCost bath (Real.log 2) := by
          simp [heatCost]
    _ ≤ ∑ k ∈ Finset.range (n - M), (rec.cycle k).totalHeat :=
          Finset.sum_le_sum fun k _ => rec.cycle_heat_ge k

theorem cumHeat_mono {M : ℕ} {bath : ThermalBath}
    (rec : ResettingBitRecorder M bath) : Monotone rec.cumHeat := by
  intro m n hmn
  unfold cumHeat
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le_sub_right hmn M)) ?_
  intro k _ _
  have hpos : 0 ≤ heatCost bath (Real.log 2) :=
    mul_nonneg bath.kT_pos.le (Real.log_nonneg (by norm_num))
  exact hpos.trans (rec.cycle_heat_ge k)

theorem cumHeat_strict_after_capacity {M : ℕ} {bath : ThermalBath}
    (rec : ResettingBitRecorder M bath) {m n : ℕ} (hM : M ≤ m) (hmn : m < n) :
    rec.cumHeat m < rec.cumHeat n := by
  have hsub : m - M < n - M := by omega
  have hle : m - M + 1 ≤ n - M := hsub
  have hstep : rec.cumHeat m < rec.cumHeat (m + 1) := by
    unfold cumHeat
    have heq : m + 1 - M = (m - M) + 1 := by omega
    rw [heq, Finset.sum_range_succ]
    have hpos : 0 < heatCost bath (Real.log 2) :=
      mul_pos bath.kT_pos (Real.log_pos (by norm_num))
    linarith [rec.cycle_heat_ge (m - M)]
  exact lt_of_lt_of_le hstep (rec.cumHeat_mono hmn)

end ResettingBitRecorder

/-- A bounded-memory resetting window recorder tracking an itinerary `w : ℕ → α` in fixed windows
of length `L ≥ 1`. Each window holds a uniformly distributed length-`L` record from `factors w L`
(which has exact cardinality `L + 1` for a Sturmian itinerary) and resets it back to a blank state
via a Second-Law `Landauer.RegistrationCycle` before starting the next window.

*Explicit hypotheses*:
1. Fixed window length `L ≥ 1` (bounded memory capacity `complexity w L`);
2. Each window reset starts from the uniform distribution on `factors w L` and obeys
   `Landauer.ThermodynamicProcess.second_law`. -/
structure ResettingWindowRecorder {α : Type*} [DecidableEq α] (w : ℕ → α) (L : ℕ)
    [Fintype (factors w L)] (bath : ThermalBath) where
  /-- Window length is at least `1`. -/
  hL : 1 ≤ L
  /-- Write-and-reset cycle executed at window `k : ℕ`. -/
  cycle : ℕ → RegistrationCycle bath (ProbDist.uniform (Ω := factors w L))

namespace ResettingWindowRecorder

/-- Cumulative heat delivered to the thermal bath after `m` window resets. -/
noncomputable def cumHeat {α : Type*} [DecidableEq α] {w : ℕ → α} {L : ℕ}
    [Fintype (factors w L)] {bath : ThermalBath}
    (rec : ResettingWindowRecorder w L bath) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, (rec.cycle k).totalHeat

/-- Cumulative entropy delivered to the thermal bath (`Q / T`) after `m` window resets. -/
noncomputable def cumBathEntropy {α : Type*} [DecidableEq α] {w : ℕ → α} {L : ℕ}
    [Fintype (factors w L)] {bath : ThermalBath}
    (rec : ResettingWindowRecorder w L bath) (m : ℕ) : ℝ :=
  bath.entropyChange (rec.cumHeat m)

/-- Each window reset dissipates at least `heatCost bath (recordEntropy w L) = k_B T ln(complexity w L)`
via `ClockEntropyCost.landauer_heat`. -/
theorem cycle_heat_ge {α : Type*} [DecidableEq α] [Finite α] {w : ℕ → α} {L : ℕ}
    [Fintype (factors w L)] {bath : ThermalBath}
    (rec : ResettingWindowRecorder w L bath) (k : ℕ) :
    heatCost bath (recordEntropy w L) ≤ (rec.cycle k).totalHeat := by
  have hS : recordEntropy w L ≤ shannonEntropy (rec.cycle k).reset.initial -
      shannonEntropy (rec.cycle k).reset.final := by
    rw [(rec.cycle k).reset_init, (rec.cycle k).reset_final,
      ← recordEntropy_eq_shannonEntropy_uniform w L, shannonEntropy_pointMass, sub_zero]
  have hreset : heatCost bath (recordEntropy w L) ≤ (rec.cycle k).reset.heat :=
    landauer_heat (rec.cycle k).reset hS
  have hwrite : 0 ≤ (rec.cycle k).write.heat := (rec.cycle k).write_heat_nonneg
  unfold RegistrationCycle.totalHeat
  linarith

end ResettingWindowRecorder

/-- **Entropy follows the record (`entropy_follows_record`)**:
Combines `OscillatorArrow.sturmian_complexity`, `OscillatorArrow.finite_storage_saturates`,
`Landauer.RegistrationCycle`, and `ClockEntropyCost.landauer_heat` for an irrational rotation `θ`
with Sturmian arc `c = Int.fract θ`:
1. **Bounded-store saturation horn**: any fixed finite store `Storage` saturates at
   `≤ Fintype.card Storage` and cannot injectively separate the `n + 1` Sturmian records once
   `n ≥ Fintype.card Storage` (without erasure, the record arrow stalls on the store).
2. **Bit-level resetting horn (`ResettingBitRecorder M bath`)**: a bounded `M`-bit memory that
   resets one cell per step for `n ≥ M` delivers cumulative heat `Q(n)` and bath entropy
   `Q(n) / T` that are monotone along record extension, strictly increasing for `n ≥ M`, bounded
   below by `(n - M) * k_B T ln 2` (heat) and `(n - M) * k_B ln 2` (bath entropy), and diverge to
   `+∞` as `n → ∞`.
3. **Sturmian-window resetting horn (`ResettingWindowRecorder w L bath`)**: resetting a bounded
   window of length `L ≥ 1` (carrying `L + 1` distinguishable Sturmian records by
   `sturmian_complexity`) pays at least `k_B T ln (L + 1) ≥ k_B T ln 2 > 0` per window reset, so
   cumulative heat and bath entropy are strictly increasing (`StrictMono`) in window count `m` and
   diverge to `+∞`.

*Explicit hypotheses (flagged)*:
- Bounded memory capacity (`Storage`, `M`, or window length `L ≥ 1`) forcing either saturation or
  reset for reuse;
- Second Law of Thermodynamics (`Landauer.ThermodynamicProcess.second_law`);
- Nontrivial pre-reset entropy (uniform binary cell or uniform distribution over the `L + 1`
  Sturmian words; resetting a deterministic point-mass state costs zero heat). -/
theorem entropy_follows_record {θ : ℝ} (hθ : Irrational θ) (x : Phase)
    (bath : ThermalBath) (Storage : Type*) [Fintype Storage]
    {M L : ℕ}
    [Fintype (factors (arcItinerary θ (Int.fract θ) x) L)]
    (bitRec : ResettingBitRecorder M bath)
    (winRec : ResettingWindowRecorder (arcItinerary θ (Int.fract θ) x) L bath) :
    -- (1) Saturation horn: fixed finite store saturates and merges Sturmian records once n ≥ |Storage|
    ((∀ (store : ℕ → Phase → Storage) (n : ℕ),
        Nat.card (Set.range (fun k : Fin n => store k.val x)) ≤ Fintype.card Storage) ∧
      (∀ n : ℕ, Fintype.card Storage ≤ n →
        ¬ ∃ encode : factors (arcItinerary θ (Int.fract θ) x) n → Storage,
            Function.Injective encode)) ∧
    -- (2) Bit-level resetting horn: heat & bath entropy rise along record steps n and diverge
    (Monotone bitRec.cumHeat ∧
      (∀ {m n : ℕ}, M ≤ m → m < n → bitRec.cumHeat m < bitRec.cumHeat n) ∧
      (∀ n : ℕ, ((n - M : ℕ) : ℝ) * (bath.kT * Real.log 2) ≤ bitRec.cumHeat n) ∧
      (∀ n : ℕ, ((n - M : ℕ) : ℝ) * (bath.k * Real.log 2) ≤ bitRec.cumBathEntropy n) ∧
      Tendsto bitRec.cumHeat atTop atTop ∧
      Tendsto bitRec.cumBathEntropy atTop atTop) ∧
    -- (3) Sturmian-window resetting horn: exact ln(L + 1) ≥ ln 2 floor per window reset
    (StrictMono winRec.cumHeat ∧
      StrictMono winRec.cumBathEntropy ∧
      (∀ m : ℕ, (m : ℝ) * (bath.kT * Real.log ((L + 1 : ℕ) : ℝ)) ≤ winRec.cumHeat m) ∧
      (∀ m : ℕ, (m : ℝ) * (bath.k * Real.log ((L + 1 : ℕ) : ℝ)) ≤ winRec.cumBathEntropy m) ∧
      (∀ m : ℕ, (m : ℝ) * (bath.kT * Real.log 2) ≤ winRec.cumHeat m) ∧
      Tendsto winRec.cumHeat atTop atTop ∧
      Tendsto winRec.cumBathEntropy atTop atTop) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hbit_ent : ∀ n : ℕ, ((n - M : ℕ) : ℝ) * (bath.k * Real.log 2) ≤ bitRec.cumBathEntropy n := by
    intro n
    unfold ResettingBitRecorder.cumBathEntropy ThermalBath.entropyChange
    rw [le_div_iff₀ bath.hT]
    have hq := bitRec.cumHeat_ge n
    have hrew : ((n - M : ℕ) : ℝ) * (bath.k * Real.log 2) * bath.T =
        ((n - M : ℕ) : ℝ) * (bath.kT * Real.log 2) := by
      unfold ThermalBath.kT
      ring
    linarith
  have hbit_heat_tend : Tendsto bitRec.cumHeat atTop atTop := by
    have hsub : Tendsto (fun n : ℕ => ((n - M : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat M)
    have hlin : Tendsto (fun n : ℕ => ((n - M : ℕ) : ℝ) * (bath.kT * Real.log 2)) atTop atTop :=
      hsub.atTop_mul_const (mul_pos bath.kT_pos hlog2_pos)
    exact tendsto_atTop_mono bitRec.cumHeat_ge hlin
  have hbit_ent_tend : Tendsto bitRec.cumBathEntropy atTop atTop := by
    have hsub : Tendsto (fun n : ℕ => ((n - M : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat M)
    have hlin : Tendsto (fun n : ℕ => ((n - M : ℕ) : ℝ) * (bath.k * Real.log 2)) atTop atTop :=
      hsub.atTop_mul_const (mul_pos bath.hk hlog2_pos)
    exact tendsto_atTop_mono hbit_ent hlin
  -- Sturmian window bounds
  have hL2 : (2 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by
    have h := winRec.hL
    exact_mod_cast (show 2 ≤ L + 1 by omega)
  have hlog2_le_L : Real.log 2 ≤ Real.log ((L + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by norm_num) hL2
  have hlogL_pos : 0 < Real.log ((L + 1 : ℕ) : ℝ) := lt_of_lt_of_le hlog2_pos hlog2_le_L
  have hsturm_ent : recordEntropy (arcItinerary θ (Int.fract θ) x) L =
      Real.log ((L + 1 : ℕ) : ℝ) := by
    simp [recordEntropy, sturmian_complexity hθ x L]
  have hwin_step : ∀ k : ℕ, bath.kT * Real.log ((L + 1 : ℕ) : ℝ) ≤ (winRec.cycle k).totalHeat := by
    intro k
    have h := winRec.cycle_heat_ge k
    rwa [hsturm_ent, heatCost] at h
  have hwin_step_pos : ∀ k : ℕ, 0 < (winRec.cycle k).totalHeat := fun k =>
    lt_of_lt_of_le (mul_pos bath.kT_pos hlogL_pos) (hwin_step k)
  have hwin_strict_heat : StrictMono winRec.cumHeat := by
    refine strictMono_nat_of_lt_succ fun m => ?_
    unfold ResettingWindowRecorder.cumHeat
    rw [Finset.sum_range_succ]
    linarith [hwin_step_pos m]
  have hwin_strict_ent : StrictMono winRec.cumBathEntropy := by
    intro m n hmn
    unfold ResettingWindowRecorder.cumBathEntropy ThermalBath.entropyChange
    exact div_lt_div_of_pos_right (hwin_strict_heat hmn) bath.hT
  have hwin_heat_ge : ∀ m : ℕ,
      (m : ℝ) * (bath.kT * Real.log ((L + 1 : ℕ) : ℝ)) ≤ winRec.cumHeat m := by
    intro m
    unfold ResettingWindowRecorder.cumHeat
    calc
      (m : ℝ) * (bath.kT * Real.log ((L + 1 : ℕ) : ℝ))
          = ∑ _k ∈ Finset.range m, (bath.kT * Real.log ((L + 1 : ℕ) : ℝ)) := by simp
      _ ≤ ∑ k ∈ Finset.range m, (winRec.cycle k).totalHeat :=
            Finset.sum_le_sum fun k _ => hwin_step k
  have hwin_ent_ge : ∀ m : ℕ,
      (m : ℝ) * (bath.k * Real.log ((L + 1 : ℕ) : ℝ)) ≤ winRec.cumBathEntropy m := by
    intro m
    unfold ResettingWindowRecorder.cumBathEntropy ThermalBath.entropyChange
    rw [le_div_iff₀ bath.hT]
    have hq := hwin_heat_ge m
    have hrew : (m : ℝ) * (bath.k * Real.log ((L + 1 : ℕ) : ℝ)) * bath.T =
        (m : ℝ) * (bath.kT * Real.log ((L + 1 : ℕ) : ℝ)) := by
      unfold ThermalBath.kT
      ring
    linarith
  have hwin_heat_ge_log2 : ∀ m : ℕ, (m : ℝ) * (bath.kT * Real.log 2) ≤ winRec.cumHeat m := by
    intro m
    have hmul : (m : ℝ) * (bath.kT * Real.log 2) ≤
        (m : ℝ) * (bath.kT * Real.log ((L + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlog2_le_L bath.kT_pos.le) (Nat.cast_nonneg m)
    exact hmul.trans (hwin_heat_ge m)
  have hwin_heat_tend : Tendsto winRec.cumHeat atTop atTop :=
    tendsto_atTop_mono hwin_heat_ge
      (tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos bath.kT_pos hlogL_pos))
  have hwin_ent_tend : Tendsto winRec.cumBathEntropy atTop atTop :=
    tendsto_atTop_mono hwin_ent_ge
      (tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos bath.hk hlogL_pos))
  exact ⟨finite_storage_cannot_separate_sturmian hθ x Storage,
    ⟨bitRec.cumHeat_mono, fun hM hmn => bitRec.cumHeat_strict_after_capacity hM hmn,
      bitRec.cumHeat_ge, hbit_ent, hbit_heat_tend, hbit_ent_tend⟩,
    ⟨hwin_strict_heat, hwin_strict_ent, hwin_heat_ge, hwin_ent_ge,
      hwin_heat_ge_log2, hwin_heat_tend, hwin_ent_tend⟩⟩

end EntropyFollowsRecord

/-! ## 6. Summary: metatime + cut = time with rising entropy -/

section Summary

/-- **Metatime + cut = time with rising entropy (`metatime_cut_arrow`)**:
Bundles the complete chain for an irrational rotation `rot θ`, Sturmian arc `c = Int.fract θ`,
initial phase `x : Phase`, thermal bath `bath`, finite storage `Storage`, and bounded resetting
recorders `bitRec` and `winRec`:
1. **Metatime (ordered, undirected, uncounted change of the whole)**:
   `rot θ` never fixes or returns to a state, induces an intrinsic strict linear order
   `orbitLt θ x`, admits the exact mirror `rot (-θ)` with no group `ExitWithoutReturn`, and
   carries no invariant or reflection-symmetric integer clock (nor any global registered clock).
2. **Joint bulk + record loses nothing**:
   `jointStep (rot θ) (arcReadout (Int.fract θ))` is injective and globally left-invertible via
   `jointUndo (rot (-θ))`.
3. **The cut (record kept, bulk discarded)**:
   at every length `n`, no autonomous function advances records without reading the bulk, and
   infinitely many bulk states (including infinitely many along the same orbit) share the record,
   so no decoder recovers the discarded bulk state.
4. **Time = metatime registered + past at the empty record**:
   the forward half-orbit is order-isomorphic to the prefix-ordered record trajectory, picking
   `orbitLt θ x` and ruling out `orbitLt (-θ) x`, with `List.length` as count, `[]` as least
   element with `compatibleBulk = Set.univ`, and `recordEntropy` starting at `0`, strictly
   increasing as `Real.log (n + 1)`, and diverging to `+∞`.
5. **Entropy follows the record**:
   any fixed finite store saturates and fails to separate Sturmian records once
   `n ≥ Fintype.card Storage`, whereas bounded resetting recorders obeying the Second Law
   dissipate strictly rising, unbounded heat and bath entropy in the exact direction records
   extend (and by `ClockEntropyCost.no_free_resolution`, any finite entropy budget limits clock
   rate resolution). -/
theorem metatime_cut_arrow {θ : ℝ} (hθ : Irrational θ) (x : Phase)
    (ι : Type*) [Fintype ι]
    (bath : ThermalBath) (Storage : Type*) [Fintype Storage]
    {M L : ℕ}
    [Fintype (factors (arcItinerary θ (Int.fract θ) x) L)]
    (bitRec : ResettingBitRecorder M bath)
    (winRec : ResettingWindowRecorder (arcItinerary θ (Int.fract θ) x) L bath) :
    let c := Int.fract θ
    let R := arcReadout c
    let w := arcItinerary θ c x
    letI := orbitLinearOrder hθ x
    -- (1) Metatime: ordered, undirected, uncounted change of the whole
    ((∀ y : Phase, rot θ y ≠ y) ∧
      Function.Injective (orbit θ x) ∧
      (∀ y z : OrbitSet θ x, y < z ↔ orbitLt θ x y z) ∧
      (∀ y z : OrbitSet θ x,
        orbitLt (-θ) x (toNegOrbit θ x y) (toNegOrbit θ x z) ↔ orbitLt θ x z y) ∧
      (∀ C : Set Phase, ¬ ExitWithoutReturn (rotBulk θ) C) ∧
      (∀ clock : OrbitSet θ x → ℤ,
        (∀ y, clock (reflectOrbit θ x y) = clock y) →
        ¬ ∀ y z, orbitLt θ x y z → clock y < clock z) ∧
      GlobalObstruction ι) ∧
    -- (2) Bulk + record jointly loses nothing
    (Function.Injective (jointStep (rot θ) R) ∧
      Function.LeftInverse (jointUndo (rot (-θ))) (jointStep (rot θ) R)) ∧
    -- (3) The cut: non-autonomous and infinitely underdetermined from the record side
    ((∀ n : ℕ, ¬ ∃ F : List Bool → List Bool,
        ∀ s : Phase, F (recordHistory (rot θ) R n s) = recordHistory (rot θ) R (n + 1) s) ∧
      (∀ n : ℕ, (compatibleBulk (rot θ) R (recordHistory (rot θ) R n x)).Infinite) ∧
      (∀ n : ℕ, ¬ ∃ decode : List Bool → Phase,
        ∀ s : Phase, decode (recordHistory (rot θ) R n s) = s)) ∧
    -- (4) Time = metatime registered + empty-record past + rising record entropy
    ((∃ e : ForwardHalfOrbit θ x ≃o RecordPoint (rot θ) R x,
        ∀ n : ℕ, (e ⟨orbitNat θ x n, n, rfl⟩).val = recordHistory (rot θ) R n x) ∧
      (¬ ∀ m n : ℕ,
        (recordHistory (rot θ) R m x <+: recordHistory (rot θ) R n x ∧
         recordHistory (rot θ) R m x ≠ recordHistory (rot θ) R n x) →
        orbitLt (-θ) x (toNegOrbit θ x (orbitNat θ x m)) (toNegOrbit θ x (orbitNat θ x n))) ∧
      (compatibleBulk (rot θ) R [] = Set.univ) ∧
      (∀ {r₁ r₂ : List Bool}, r₁ <+: r₂ → compatibleBulk (rot θ) R r₂ ⊆ compatibleBulk (rot θ) R r₁) ∧
      recordEntropy w 0 = 0 ∧
      StrictMono (recordEntropy w) ∧
      (∀ n : ℕ, recordEntropy w n = Real.log ((n + 1 : ℕ) : ℝ)) ∧
      Tendsto (recordEntropy w) atTop atTop) ∧
    -- (5) Entropy follows the record: finite store saturates OR resetting memory dissipates unbounded entropy
    ((∀ n : ℕ, Fintype.card Storage ≤ n →
        ¬ ∃ encode : factors w n → Storage, Function.Injective encode) ∧
      Monotone bitRec.cumHeat ∧
      Tendsto bitRec.cumBathEntropy atTop atTop ∧
      StrictMono winRec.cumHeat ∧
      StrictMono winRec.cumBathEntropy ∧
      (∀ m : ℕ, (m : ℝ) * (bath.kT * Real.log ((L + 1 : ℕ) : ℝ)) ≤ winRec.cumHeat m) ∧
      Tendsto winRec.cumBathEntropy atTop atTop) := by
  dsimp only
  let c := Int.fract θ
  have hc_irr : Irrational c := by
    dsimp [c]
    rw [Int.fract]
    exact hθ.sub_intCast ⌊θ⌋
  have hc0 : 0 < c := lt_of_le_of_ne (Int.fract_nonneg θ) (fun h => hc_irr.ne_zero h.symm)
  have hc1 : c < 1 := Int.fract_lt_one θ
  have hmeta := metatime_ordered_undirected_uncounted hθ x ι
  have hcut := arrow_lives_on_record_side hθ hc0 hc1 x
  have htime := time_is_registered_metatime hθ x (arcReadout c)
  have hpast := past_is_empty_record hθ hc0 hc1 x
  have hrent := record_entropy_rises hθ hc0 hc1 x 0
  obtain ⟨⟨_, hno_sep⟩, ⟨hbit_mono, _, _, _, _, hbit_ent_tend⟩,
    ⟨hwin_heat_strict, hwin_ent_strict, hwin_heat_ge, _, _, _, hwin_ent_tend⟩⟩ :=
    entropy_follows_record hθ x bath Storage bitRec winRec
  refine ⟨⟨hmeta.1.1, hmeta.1.2.2, hmeta.2.1.1, hmeta.2.2.1.2.1,
      hmeta.2.2.1.2.2.2, fun clock hsym => (hmeta.2.2.2.2.1 clock hsym).1,
      hmeta.2.2.2.2.2⟩,
    ⟨hcut.1.1, hcut.1.2.1⟩,
    ⟨hcut.2.2.2.2.2.1, hcut.2.2.2.2.2.2,
      fun n => (record_underdetermines_bulk hθ c x n).2.2.1⟩,
    ⟨⟨htime.1.choose, htime.1.choose_spec.1⟩, htime.2.1.2, hpast.2.1,
      hpast.2.2.1.1, hrent.1, hrent.2.1, hrent.2.2.2.2.1, hrent.2.2.2.1⟩,
    ⟨hno_sep, hbit_mono, hbit_ent_tend,
      hwin_heat_strict, hwin_ent_strict, hwin_heat_ge, hwin_ent_tend⟩⟩

/-- Concrete instantiation for the nested-pulse doubling/tripling oscillator ratio
`θ = Real.log 3 / Real.log 2` (`NestedPulseClock.two_three_irrational_ratio`), pairing
`metatime_cut_arrow` with `NestedPulseClock.nested_clock_is_log_two_three`. -/
theorem two_three_metatime_cut_arrow (x : Phase) (bath : ThermalBath)
    (Storage : Type*) [Fintype Storage]
    {M L : ℕ}
    [Fintype (factors (arcItinerary (Real.log 3 / Real.log 2)
      (Int.fract (Real.log 3 / Real.log 2)) x) L)]
    (bitRec : ResettingBitRecorder M bath)
    (winRec : ResettingWindowRecorder (arcItinerary (Real.log 3 / Real.log 2)
      (Int.fract (Real.log 3 / Real.log 2)) x) L bath) :
    let θ := Real.log 3 / Real.log 2
    let c := Int.fract θ
    let R := arcReadout c
    let w := arcItinerary θ c x
    (∀ y : Phase, rot θ y ≠ y) ∧
    Function.Injective (jointStep (rot θ) R) ∧
    (∀ n : ℕ, (compatibleBulk (rot θ) R (recordHistory (rot θ) R n x)).Infinite) ∧
    (∀ n : ℕ, recordEntropy w n = Real.log ((n + 1 : ℕ) : ℝ)) ∧
    StrictMono winRec.cumBathEntropy ∧
    Tendsto winRec.cumBathEntropy atTop atTop ∧
    (∀ F : ℝ → ℝ, ∀ β : ℝ,
      MonotoneOn F (Set.Ioi 0) →
      (∀ s : ℝ, ExpandCollapseReach 2 3 s → F (2 * s) = F s + 1) →
      (∀ s : ℝ, ExpandCollapseReach 2 3 s → F (s / 3) = F s - β) →
      ∀ s : ℝ, 0 < s → F s = F 1 + Real.logb 2 s) := by
  dsimp only
  have hθ := two_three_irrational_ratio
  obtain ⟨⟨hrot_ne, _⟩, ⟨hjoint_inj, _⟩, ⟨_, hinf, _⟩,
    ⟨_, _, _, _, _, _, hsturm_ent, _⟩, ⟨_, _, _, _, hwin_strict, _, hwin_tend⟩⟩ :=
    metatime_cut_arrow hθ x Unit bath Storage bitRec winRec
  refine ⟨hrot_ne, hjoint_inj, hinf, hsturm_ent, hwin_strict, hwin_tend, ?_⟩
  intro F β hmono hexp hcol
  exact (nested_clock_is_log_two_three hmono hexp hcol).2.1

end Summary

end Unification.MetatimeArrow
