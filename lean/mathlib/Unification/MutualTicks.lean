import Unification.PhaseFromTicks
import Unification.TimeInfiniteD

/-!
# Tick closure from mutual registration; unlocked ticks from the primes

Premises (`docs/ONTOLOGY.md`): 0 (a registration is a collapse that exists only as written), 4
(the whole is prime-rooted oscillators, frequencies `log p`), 6 (two registrations share time
only as far as they register each other), 25 (upstream only phases and frequency ratios). Nothing
here has a position, a side length, a metric or a clock. The real label `t` of the whole's
history is an order along it (`Folds`: "a label, not a time"); only its order is used.

`PhaseFromTicks` leaves `TickClosed` with unlocked ticks. This module treats each half.

**1. `TickClosed` is premise 6 applied to separation.** A registration `r` with own count `T`
passes, along direction `X`, through the phases `r + m • axis X`, `m < T`; by
`IsotropyFromSync.Separates` its readout separates each of them. `Registers S T r c`: `c` is
written (`c ∈ S`, premise 0) and `r`'s own count passes through it along some direction.
`Mutual`: each registers the other.
* THEOREM `registers_back`: when every extent is the shared count (`IsotropyFromSync.one_step`),
  registration along a direction is symmetric among written phases: one-way registration does
  not occur. So mutuality costs nothing beyond being written (`mutual_iff_written`).
* NAMED registration condition `SeparationsShared`: every phase a registration separates by its
  own count is one it registers and is registered by. READING: synchronisation makes a
  registration's separations its shared time (`shared_step`), and premise 6 says time is shared
  only by mutual registration, hence (premise 0) only with what is written.
* THEOREM `separationsShared_iff`: with count = extent, `SeparationsShared S T ↔ TickClosed S`.
  THEOREM `isotropy_of_shared`: a synchronised record whose separations are shared has
  `V = T^d` and `T^(d+1)` histories (through `PhaseFromTicks.isotropy_of_ticks`).
So `TickClosed` is not an extra rule: it is exactly the statement that a registration shares time
with what it separates. That statement (`SeparationsShared`) is what remains.

**2. Unlocked ticks from distinct primes.** Direction `X` is carried by the prime `p X`: its
record phase is the window (`arc`, one `L`-th of a turn) that oscillator `p X`'s phase is in.
* THEOREM `dense_reading`: for distinct primes, the whole's history after any label is dense in
  the joint phases of the directions (from `TimeInfiniteD.dense_primeFlow_tail`, which rests on
  the `ℚ`-independence of `log p`, `NestedTorus.primeLog_independent`).
* THEOREM `visits_after`, `passes`: every combination of windows is visited after every label,
  and the history passes from any combination to any other. In particular `axis_passes`: from
  every combination to its neighbour one tick along `X` alone: the whole makes the axis ticks.
* THEOREM `not_locked`: for distinct primes and `L Y ≥ 2`, the record phase along `Y` is not a
  function of the record phase along `X` on the whole's history: the obstruction of
  `PhaseFromTicks.locked` does not arise. THEOREM `same_prime_locked`: two directions carried by
  one prime are locked, their windows equal at every label (the diagonal of `locked`).
* THEOREM `realised_closure`: the steps the whole's history makes between windows generate the
  phase group (contains the axis ticks, `PhaseFromTicks.axis_closure`).

What part 2 does not give: that the record writes the windows the whole visits. That is part 1's
condition again (a visit is a registration only if written).
-/

namespace Unification.MutualTicks

noncomputable section

open Unification.PhaseFromTicks Unification.IsotropyFromSync Unification.MergingRecord Set

variable {d : ℕ} {L : Fin d → ℕ} [∀ X, NeZero (L X)]

/-! ## 1. Mutual registration -/

/-- `r` registers `c`: `c` is written and `r`'s own count `T` passes through it along some
direction. -/
def Registers (S : Set (Phase L)) (T : ℕ) (r c : Phase L) : Prop :=
  c ∈ S ∧ ∃ X, ∃ m < T, c = r + m • axis L X

/-- `r` and `c` register each other. -/
def Mutual (S : Set (Phase L)) (T : ℕ) (r c : Phase L) : Prop :=
  Registers S T r c ∧ Registers S T c r

/-- **NAMED registration condition** (premise 6 applied to separation). Every phase a written
registration separates by its own count is one it registers and is registered by. -/
def SeparationsShared (S : Set (Phase L)) (T : ℕ) : Prop :=
  ∀ r ∈ S, ∀ X, ∀ m, 0 < m → m < T → Mutual S T r (r + m • axis L X)

omit [∀ X, NeZero (L X)] in
/-- A full turn along a direction returns: `L X` axis ticks are no step. -/
theorem extent_smul_axis (X : Fin d) : L X • axis L X = 0 := by
  ext1 Y
  by_cases h : Y = X
  · subst h; simp [axis]
  · simp [axis, h]

omit [∀ X, NeZero (L X)] in
/-- **THEOREM** (no one-way registration). When every extent is the shared count `T`, a written
phase reached from a written registration by its own count reaches it back. -/
theorem registers_back {S : Set (Phase L)} {T : ℕ} (hT : ∀ X, L X = T) {r c : Phase L}
    (hr : r ∈ S) {X : Fin d} {m : ℕ} (hm : m < T) (hc : c = r + m • axis L X) :
    Registers S T c r := by
  refine ⟨hr, X, if m = 0 then 0 else T - m, by split_ifs <;> omega, ?_⟩
  split_ifs with h0
  · subst h0; simp [hc]
  · rw [hc, add_assoc, ← add_nsmul, Nat.add_sub_cancel' hm.le, ← hT X, extent_smul_axis,
      add_zero]

omit [∀ X, NeZero (L X)] in
/-- **THEOREM**. With count = extent, a written registration and a phase its count reaches
register each other iff that phase is written. -/
theorem mutual_iff_written {S : Set (Phase L)} {T : ℕ} (hT : ∀ X, L X = T) {r : Phase L}
    (hr : r ∈ S) (X : Fin d) {m : ℕ} (hm : m < T) :
    Mutual S T r (r + m • axis L X) ↔ r + m • axis L X ∈ S :=
  ⟨fun h => h.1.1, fun h => ⟨⟨h, X, m, hm, rfl⟩, registers_back hT hr hm rfl⟩⟩

omit [∀ X, NeZero (L X)] in
theorem axis_eq_zero_of_one {X : Fin d} (h : L X = 1) : axis L X = 0 := by
  ext1 Y
  by_cases hY : Y = X
  · subst hY
    have : Subsingleton (ZMod (L Y)) := by rw [h]; infer_instance
    exact Subsingleton.elim _ _
  · simp [axis, hY]

/-- **THEOREM**. With count = extent, separations are shared iff the record is tick-closed. -/
theorem separationsShared_iff {S : Set (Phase L)} {T : ℕ} (hT : ∀ X, L X = T) :
    SeparationsShared S T ↔ TickClosed S := by
  constructor
  · intro h c hc X
    by_cases h2 : 2 ≤ T
    · simpa using (h c hc X 1 one_pos (by omega)).1.1
    · have h1 : L X = 1 := by have := NeZero.ne (L X); rw [hT X] at this ⊢; omega
      simpa [axis_eq_zero_of_one h1] using hc
  · intro h r hr X m hm0 hm
    refine (mutual_iff_written hT hr X hm).2 ?_
    clear hm hm0
    induction m with
    | zero => simpa using hr
    | succ k ih => rw [succ_nsmul, ← add_assoc]; exact h _ ih X

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- **THEOREM** (isotropy from shared separations). A synchronised record, own counts its
classes, in which every registration's separations are shared, has `V = T^d` and `T^(d+1)`
histories. -/
theorem isotropy_of_shared [Nonempty H] (hd : 0 < d) {φ : H → Phase L} {ζ : Fin d → ℂ}
    (hζ : ∀ X, IsPrimitiveRoot (ζ X) (L X)) (hsync : Synchronised L ζ (classSize φ))
    (r : written φ) (hsh : SeparationsShared (written φ : Set (Phase L)) (classSize φ r)) :
    registrations φ = classSize φ r ^ d ∧ classSize φ r ^ (d + 1) = Fintype.card H := by
  have hL : ∀ X, 0 < L X := fun X => Nat.pos_of_ne_zero (NeZero.ne (L X))
  have hT : ∀ X, L X = classSize φ r := fun X =>
    (one_step hζ hL (classSize_pos φ) hsync r X).symm
  exact isotropy_of_ticks hd ((separationsShared_iff hT).1 hsh) hζ hsync r

/-! ## 2. Unlocked ticks from distinct primes -/

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The `k`-th of `L` equal phase windows on an oscillator's circle. -/
def arc (L : ℕ) (k : ZMod L) : Set TimeInfiniteD.Phase :=
  (fun x : ℝ => (x : TimeInfiniteD.Phase)) ''
    Ioo (2 * Real.pi * (k.val : ℝ) / L) (2 * Real.pi * ((k.val : ℝ) + 1) / L)

/-- The window of a phase combination: each direction's oscillator in its window. -/
def window (L : Fin d → ℕ) (c : Phase L) : Set (Fin d → TimeInfiniteD.Phase) :=
  univ.pi fun X => arc (L X) (c X)

/-- The whole's state at label `t`, read through the primes that carry the directions. -/
def reading (p : Fin d → Nat.Primes) (t : ℝ) : Fin d → TimeInfiniteD.Phase :=
  fun X => TimeInfiniteD.primeFlow t (p X)

/-- At label `t` the whole is in the window of `c`. -/
def Visits (p : Fin d → Nat.Primes) (c : Phase L) (t : ℝ) : Prop := reading p t ∈ window L c

theorem isOpen_arc (L : ℕ) (k : ZMod L) : IsOpen (arc L k) :=
  QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo

theorem arc_nonempty {L : ℕ} [NeZero L] (k : ZMod L) : (arc L k).Nonempty := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  refine (nonempty_Ioo.2 ?_).image _
  apply div_lt_div_of_pos_right _ hL
  nlinarith [Real.pi_pos]

omit [∀ X, NeZero (L X)] in
theorem isOpen_window (c : Phase L) : IsOpen (window L c) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_arc _ _

theorem window_nonempty (c : Phase L) : (window L c).Nonempty :=
  univ_pi_nonempty_iff.2 fun X => arc_nonempty (c X)

/-- **THEOREM**. For distinct primes, the whole's history after any label is dense in the joint
phases of the directions. -/
theorem dense_reading {p : Fin d → Nat.Primes} (hp : Function.Injective p) (a : ℝ) :
    Dense (reading p '' Ici a) := by
  let proj : TimeInfiniteD.PrimeTorus → (Fin d → TimeInfiniteD.Phase) := fun θ X => θ (p X)
  have hc : Continuous proj := continuous_pi fun X => continuous_apply (p X)
  have hs : Function.Surjective proj := fun y =>
    ⟨Function.extend p y 0, funext fun X => hp.extend_apply y 0 X⟩
  have := hs.denseRange.dense_image hc (TimeInfiniteD.dense_primeFlow_tail a)
  rwa [image_image] at this

/-- **THEOREM**. For distinct primes, every combination of windows is visited after every
label. -/
theorem visits_after {p : Fin d → Nat.Primes} (hp : Function.Injective p) (c : Phase L) (a : ℝ) :
    ∃ t, a ≤ t ∧ Visits p c t := by
  obtain ⟨_, ⟨t, ht, rfl⟩, hw⟩ :=
    (dense_reading hp a).exists_mem_open (isOpen_window c) (window_nonempty c)
  exact ⟨t, ht, hw⟩

/-- **THEOREM**. For distinct primes, after every label the history passes from any combination
of windows to any other. -/
theorem passes {p : Fin d → Nat.Primes} (hp : Function.Injective p) (c c' : Phase L) (a : ℝ) :
    ∃ t, a ≤ t ∧ Visits p c t ∧ ∃ t', t ≤ t' ∧ Visits p c' t' := by
  obtain ⟨t, ht, hv⟩ := visits_after hp c a
  obtain ⟨t', ht', hv'⟩ := visits_after hp c' t
  exact ⟨t, ht, hv, t', ht', hv'⟩

/-- **THEOREM** (the whole makes the axis ticks). For distinct primes, after every label the
history passes from every combination to its neighbour one tick along `X` alone. -/
theorem axis_passes {p : Fin d → Nat.Primes} (hp : Function.Injective p) (c : Phase L)
    (X : Fin d) (a : ℝ) :
    ∃ t, a ≤ t ∧ Visits p c t ∧ ∃ t', t ≤ t' ∧ Visits p (c + axis L X) t' :=
  passes hp c _ a

/-- The phase along `Y` is locked to the phase along `X` on the whole's history: a function of
it at every visit. -/
def Locked (p : Fin d → Nat.Primes) (L : Fin d → ℕ) (X Y : Fin d) : Prop :=
  ∃ g : ZMod (L X) → ZMod (L Y), ∀ (c : Phase L) t, Visits p c t → c Y = g (c X)

/-- **THEOREM** (distinct primes are not locked). For distinct primes, `X ≠ Y` and `L Y ≥ 2`,
the record phase along `Y` is not a function of the record phase along `X`. -/
theorem not_locked {p : Fin d → Nat.Primes} (hp : Function.Injective p) {X Y : Fin d}
    (hXY : X ≠ Y) (hL : 2 ≤ L Y) : ¬ Locked p L X Y := by
  rintro ⟨g, hg⟩
  obtain ⟨t₀, -, h₀⟩ := visits_after hp (0 : Phase L) 0
  obtain ⟨t₁, -, h₁⟩ := visits_after hp (Pi.single Y 1 : Phase L) 0
  have e₀ := hg _ _ h₀
  have e₁ := hg _ _ h₁
  simp only [Pi.zero_apply, Pi.single_eq_same, Pi.single_eq_of_ne hXY] at e₀ e₁
  have : Fact (1 < L Y) := ⟨by omega⟩
  exact one_ne_zero (e₁.trans e₀.symm)

theorem arc_inj {L : ℕ} [NeZero L] {k k' : ZMod L} {θ : TimeInfiniteD.Phase}
    (h : θ ∈ arc L k) (h' : θ ∈ arc L k') : k = k' := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hpi := Real.pi_pos
  obtain ⟨x, ⟨hx1, hx2⟩, rfl⟩ := h
  obtain ⟨y, ⟨hy1, hy2⟩, hxy⟩ := h'
  have hk : (k.val : ℝ) + 1 ≤ L := by exact_mod_cast ZMod.val_lt k
  have hk' : (k'.val : ℝ) + 1 ≤ L := by exact_mod_cast ZMod.val_lt k'
  have bound : ∀ j : ℝ, 0 ≤ j → j + 1 ≤ L → ∀ z : ℝ,
      2 * Real.pi * j / L < z → z < 2 * Real.pi * (j + 1) / L → z ∈ Ico 0 (0 + 2 * Real.pi) := by
    intro j hj hjL z h1 h2
    refine ⟨le_of_lt (lt_of_le_of_lt (by positivity) h1), ?_⟩
    rw [zero_add]
    refine lt_of_lt_of_le h2 ?_
    rw [div_le_iff₀ hL]; nlinarith
  have hyx : y = x := (AddCircle.coe_eq_coe_iff_of_mem_Ico
    (bound _ (by positivity) hk' y hy1 hy2) (bound _ (by positivity) hk x hx1 hx2)).1 hxy
  subst hyx
  have a1 : (k.val : ℝ) < k'.val + 1 := by
    have := hx1.trans hy2
    rwa [div_lt_div_iff_of_pos_right hL, mul_lt_mul_iff_of_pos_left (by positivity)] at this
  have a2 : (k'.val : ℝ) < k.val + 1 := by
    have := hy1.trans hx2
    rwa [div_lt_div_iff_of_pos_right hL, mul_lt_mul_iff_of_pos_left (by positivity)] at this
  have : k.val = k'.val := by
    have := (show (k.val : ℤ) < k'.val + 1 by exact_mod_cast a1)
    have := (show (k'.val : ℤ) < k.val + 1 by exact_mod_cast a2)
    omega
  exact ZMod.val_injective L this

/-- **THEOREM** (one prime, locked). Two directions of equal extent carried by the same prime
are in the same window at every label: the diagonal of `PhaseFromTicks.locked`. -/
theorem same_prime_locked {L : ℕ} [NeZero L] {p : Fin d → Nat.Primes} {X Y : Fin d}
    (hXY : p X = p Y) {c : Phase (fun _ : Fin d => L)} {t : ℝ} (h : Visits p c t) :
    c X = c Y := by
  have hX := h X (mem_univ _)
  have hY := h Y (mem_univ _)
  simp only [reading, hXY] at hX
  exact arc_inj hX hY

/-- The steps the whole's history makes between windows after every label. -/
def realisedSteps (p : Fin d → Nat.Primes) (L : Fin d → ℕ) [∀ X, NeZero (L X)] :
    Set (Phase L) :=
  {v | ∀ (c : Phase L) a, ∃ t, a ≤ t ∧ Visits p c t ∧ ∃ t', t ≤ t' ∧ Visits p (c + v) t'}

/-- **THEOREM**. For distinct primes, the whole's realised steps generate the phase group: they
contain the axis ticks (`PhaseFromTicks.axis_closure`). -/
theorem realised_closure {p : Fin d → Nat.Primes} (hp : Function.Injective p) :
    AddSubgroup.closure (realisedSteps p L) = ⊤ := by
  rw [eq_top_iff, ← axis_closure (L := L)]
  exact AddSubgroup.closure_mono (range_subset_iff.2 fun X c a => axis_passes hp c X a)

end

end Unification.MutualTicks

#print axioms Unification.MutualTicks.separationsShared_iff
#print axioms Unification.MutualTicks.isotropy_of_shared
#print axioms Unification.MutualTicks.dense_reading
#print axioms Unification.MutualTicks.not_locked
#print axioms Unification.MutualTicks.same_prime_locked
#print axioms Unification.MutualTicks.realised_closure
