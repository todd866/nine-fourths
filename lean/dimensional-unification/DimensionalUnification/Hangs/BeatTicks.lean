import DimensionalUnification.Hangs.SharedEvent
import DimensionalUnification.Whole

/-!
# Ticks as beats: the whole supplies the combinations; one registration's beats cannot
(premises 0, 4, 5, 6, 20, 25)

**Main statement.** One reversible history of the prime whole visits every combination, and a
finite record reads some of its modes. The whole is `Whole.flow`: mode `p` at phase `t · log p`,
one label `t` for all of them, `t` the whole's history and not a clock. A record whose direction
`X` reads mode `p X` (distinct primes) sees, after every label, every combination of windows
(`whole_visits_all`, from `Whole.visits_after`: Kronecker density, from the `ℚ`-independence of
the `log p`), and the history passes from each combination to its neighbour one tick along any
one direction (`whole_passes_axis`, from `Whole.axis_passes`). So the set the whole visits shares
its separations (`whole_supplies`). One label for the whole; no slot has its own label.

**Contrast: one registration's own beats cannot.** Two distinct primes align exactly at every
`kτ`, `τ = 2π/(log q − log p)` (`signal_eq_iff`).
* **The tick is the phase the holders share** at successive beats, `w = signal p τ`, the `k`-th
  being `w^k` (`beat_phase`). Then `w^T ≠ 1` for every `T > 0` (`beat_phase_never_closes`: at `Tτ`
  both primes would stand at the fold's phase, `no_two_return`), so `S6b.Separates w L T` fails
  for every `L ≥ 2`, `T > 0`.
* **The tick is one event, counted** (`count`, from the fold `t = 0`, premise 5), read modulo a
  resolution `T` (`beatRecord`), at one label for the whole record. Slots are pairs of legs
  (`ThreeSlots`) and their beats are differences of logs, so a triangle of legs `1, p, q` has
  `f Z = f X + f Y`: the registration's beats are dependent over `ℚ`, unlike the whole's modes.
  Then `count Z − count X − count Y ∈ {0, 1}` at every label (`locked`), and
  `triangle_not_shared`: no nonempty set of combinations the counts reach shares its separations
  once `T ≥ 4`. The beats of one registration are a low-dimensional shadow of a few modes; they
  are locked where the whole is not (`Whole.not_locked`).

**What is NOT derived.** A visit is not a registration. `whole_supplies` is about the set the
whole visits, not about what a record writes. What turns a visit into a registration is alignment
with enough energy (premise 20: waves "have to line up at some point if they are to create any
kind of structure"). That step is **open**, named `VisitRegisters`; with it, the written set shares
its separations (`shared_of_visitRegisters`). Nothing here says how much energy, or which visits.
`Alignment.visitRegisters` reduces it to one named threshold: for any `N` modes of the whole outside
the record, `VisitRegisters` holds once `E < N`, `E` the energy that registers.

**REMARK (superseded).** `own_labels_reach_all` and `own_labels_shared` are kept at the end as a
remark only. They read each slot at its own label (`ownRecord`), which gives every combination
without any property of the frequencies. That replaced the whole by an assumption about records:
the combinations came from letting each slot pick its own moment, not from the history that
passes through them. The whole does it at one label.

**NAMED.** `beatRecord` (identification: direction `X`'s phase is its events since the fold,
modulo `T`); `VisitRegisters` (open step, premise 20); `ownRecord` (superseded reading).
Trivial: `beat_phase` (`exp` of a multiple), `step_is_event` (`signal_eq_iff`), `locked` (floors),
`whole_supplies` once `whole_visits_all` is in hand (every combination is in the set),
`shared_of_visitRegisters` (the written set contains the visited one, which is everything).
Numerals in hypotheses: `2 ≤ L`, `4 ≤ T`, `2π` (one turn).
-/

namespace DimensionalUnification.BeatTicks

open Complex Finset DimensionalUnification.S6b DimensionalUnification.PrimePairs
  DimensionalUnification.PrimeMixtures

/-- The holders' shared phase at the `k`-th beat is the `k`-th power of the first. -/
theorem beat_phase (p q k : ℕ) :
    signal p (k * (2 * Real.pi / (Real.log q - Real.log p))) =
      signal p (2 * Real.pi / (Real.log q - Real.log p)) ^ k := by
  rw [signal, signal, ← exp_nat_mul]; congr 1; push_cast; ring

/-- **THEOREM** (the shared phase never closes). For distinct primes, `w^T ≠ 1` for `T > 0`, so
`w` separates no direction of extent `L ≥ 2` by any count. -/
theorem beat_phase_never_closes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    let w := signal p (2 * Real.pi / (Real.log q - Real.log p))
    (∀ T : ℕ, 0 < T → w ^ T ≠ 1) ∧ ∀ L T : ℕ, 2 ≤ L → 0 < T → ¬ Separates w L T := by
  intro w
  have hl := log_ne hp hq hpq
  have close : ∀ T : ℕ, 0 < T → w ^ T ≠ 1 := fun T hT h => by
    set s := (T : ℝ) * (2 * Real.pi / (Real.log q - Real.log p))
    have hs : s ≠ 0 := mul_ne_zero (by exact_mod_cast hT.ne') (div_ne_zero (by positivity) hl)
    have h1 : signal 1 s = 1 := by simp [signal]
    have hb : signal p s = signal q s :=
      signal_eq_iff.2 ⟨T, by simp only [s]; field_simp; norm_cast⟩
    have hps : signal p s = 1 := (beat_phase p q T).trans h
    exact no_two_return hp hq hpq hs (hps.trans h1.symm) (hb.symm.trans (hps.trans h1.symm))
  refine ⟨close, fun L T hL hT hsep => ?_⟩
  have h := hsep 1 one_pos (by omega)
  rw [pow_one, geom_sum_eq (by simpa using close 1 one_pos), div_eq_zero_iff, sub_eq_zero,
    sub_eq_zero] at h
  exact h.elim (close T hT) (by simpa using close 1 one_pos)

/-- Events of a progression of frequency `f` since the fold (`t = 0`). -/
noncomputable def count (f t : ℝ) : ℤ := ⌊t * f / (2 * Real.pi)⌋

/-- **THEOREM**. Each value `k` of the count of the beat of legs `a`, `b` is reached at an exact
alignment of the two legs. -/
theorem step_is_event {a b : ℕ} (h : Real.log b - Real.log a ≠ 0) (k : ℤ) :
    signal a (2 * Real.pi * k / (Real.log b - Real.log a)) =
        signal b (2 * Real.pi * k / (Real.log b - Real.log a)) ∧
      count (Real.log b - Real.log a) (2 * Real.pi * k / (Real.log b - Real.log a)) = k := by
  have ht : 2 * Real.pi * k / (Real.log b - Real.log a) * (Real.log b - Real.log a) =
      2 * Real.pi * k := by field_simp
  refine ⟨signal_eq_iff.2 ⟨k, ht⟩, ?_⟩
  rw [count, ht, show 2 * Real.pi * k / (2 * Real.pi) = (k : ℝ) by field_simp, Int.floor_intCast]

/-- **NAMED IDENTIFICATION**. Direction `X`'s phase at `t`: its events since the fold, mod `T`. -/
noncomputable def beatRecord {d : ℕ} (T : ℕ) [NeZero T] (f : Fin d → ℝ) (t : ℝ) :
    Phase (fun _ : Fin d => T) := fun X => (count (f X) t : ZMod T)

/-- **THEOREM** (locked). If `f Z = f X + f Y`, the counts differ from additive by `0` or `1`. -/
theorem locked {fX fY fZ : ℝ} (hf : fZ = fX + fY) (t : ℝ) :
    0 ≤ count fZ t - count fX t - count fY t ∧ count fZ t - count fX t - count fY t ≤ 1 := by
  have e : t * fZ / (2 * Real.pi) = t * fX / (2 * Real.pi) + t * fY / (2 * Real.pi) := by
    rw [hf]; ring
  have h1 := Int.floor_le (t * fX / (2 * Real.pi))
  have h2 := Int.floor_le (t * fY / (2 * Real.pi))
  have h3 := Int.lt_floor_add_one (t * fX / (2 * Real.pi))
  have h4 := Int.lt_floor_add_one (t * fY / (2 * Real.pi))
  have lo : count fX t + count fY t ≤ count fZ t :=
    Int.le_floor.2 (by rw [e]; push_cast; unfold count; linarith)
  have hi : count fZ t < count fX t + count fY t + 2 :=
    Int.floor_lt.2 (by rw [e]; push_cast; unfold count; linarith)
  omega

/-- **THEOREM** (separations not shared). Three directions carried by a triangle of beats,
`f Z = f X + f Y`, resolution `T ≥ 4`: no nonempty set of reached combinations shares its
separations. -/
theorem triangle_not_shared {d T : ℕ} [NeZero T] (hT : 4 ≤ T) {f : Fin d → ℝ} {X Y Z : Fin d}
    (hXZ : X ≠ Z) (hYZ : Y ≠ Z) (hf : f Z = f X + f Y) {S : Set (Phase (fun _ : Fin d => T))}
    (hS : S ⊆ Set.range (beatRecord T f)) (hne : S.Nonempty) : ¬ SeparationsShared S T := by
  intro hsh
  obtain ⟨r, hr⟩ := hne
  obtain ⟨t, ht⟩ := hS (hsh r hr Z 2 (by norm_num) (by omega)).1.1
  obtain ⟨s, rfl⟩ := hS hr
  have ev : ∀ W, (count (f W) t : ZMod T) = count (f W) s + if W = Z then 2 else 0 := fun W => by
    have := congrFun ht W
    by_cases hW : W = Z
    · subst hW; simpa [beatRecord, axis] using this
    · simpa [beatRecord, axis, hW] using this
  have hz : (((count (f Z) t - count (f X) t - count (f Y) t) -
      (count (f Z) s - count (f X) s - count (f Y) s) - 2 : ℤ) : ZMod T) = 0 := by
    push_cast; rw [ev Z, ev X, ev Y]; simp [hXZ, hYZ]
  have hd := dvd_neg.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ T).1 hz)
  have l1 := locked hf t; have l2 := locked hf s
  have := Int.le_of_dvd (by omega) hd
  omega

/-- **THEOREM** (witness). Holders `2`, `3` and the record (mode `1`): directions the returns of
`2`, `3` and their beat, each step an exact alignment; at `T = 8` the separations are not shared. -/
theorem witness :
    let f : Fin 3 → ℝ := ![Real.log 2 - Real.log 1, Real.log 3 - Real.log 1,
      Real.log 3 - Real.log 2]
    (∀ k : ℤ, signal 1 (2 * Real.pi * k / f 0) = signal 2 (2 * Real.pi * k / f 0) ∧
      signal 1 (2 * Real.pi * k / f 1) = signal 3 (2 * Real.pi * k / f 1) ∧
      signal 2 (2 * Real.pi * k / f 2) = signal 3 (2 * Real.pi * k / f 2)) ∧
      f 1 = f 0 + f 2 ∧ ¬ SeparationsShared (Set.range (beatRecord 8 f)) 8 := by
  intro f
  have h12 : Real.log ((2 : ℕ) : ℝ) - Real.log ((1 : ℕ) : ℝ) ≠ 0 := by
    simpa using (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have h13 : Real.log ((3 : ℕ) : ℝ) - Real.log ((1 : ℕ) : ℝ) ≠ 0 := by
    simpa using (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne'
  have h23 := log_ne Nat.prime_two Nat.prime_three (by norm_num)
  have hf : f 1 = f 0 + f 2 := by simp [f]
  refine ⟨fun k => ⟨by simpa [f] using (step_is_event h12 k).1,
    by simpa [f] using (step_is_event h13 k).1, by simpa [f] using (step_is_event h23 k).1⟩, hf,
    triangle_not_shared (by norm_num) (X := 0) (Y := 2) (Z := 1) (by decide) (by decide) hf
      subset_rfl ⟨_, 0, rfl⟩⟩

/-! ## The whole supplies the combinations -/

/-- The combinations the whole's history visits after label `a`, read through modes `p`. -/
def visited {d : ℕ} (p : Fin d → Nat.Primes) (L : Fin d → ℕ) (a : ℝ) : Set (Phase L) :=
  {c | ∃ t > a, Whole.Visits p c t}

/-- **THEOREM** (the whole visits every combination). Distinct primes per direction, any
resolutions, any label: the history visits every combination after it. -/
theorem whole_visits_all {d : ℕ} {p : Fin d → Nat.Primes} (hp : Function.Injective p)
    (L : Fin d → ℕ) [∀ X, NeZero (L X)] (a : ℝ) : visited p L a = Set.univ :=
  Set.eq_univ_of_forall fun c => Whole.visits_after p hp L c a

/-- **THEOREM** (the whole makes the axis ticks). From every combination the history passes, at
one label for the whole reading, to the combination `m` ticks along `X` alone. -/
theorem whole_passes_axis {d : ℕ} {p : Fin d → Nat.Primes} (hp : Function.Injective p)
    {L : Fin d → ℕ} [∀ X, NeZero (L X)] (r : Phase L) (X : Fin d) (m : ℕ) (a : ℝ) :
    ∃ t > a, Whole.Visits p r t ∧ ∃ t' > t, Whole.Visits p (r + m • axis L X) t' :=
  Whole.passes hp r _ a

/-- **THEOREM** (the whole supplies shared separations). For distinct primes per direction and
one resolution `T`, the set of combinations the whole visits after any label shares its
separations. This is about visits, not registrations (`VisitRegisters`). -/
theorem whole_supplies {d T : ℕ} [NeZero T] {p : Fin d → Nat.Primes} (hp : Function.Injective p)
    (a : ℝ) : SeparationsShared (visited p (fun _ => T) a) T := by
  rw [whole_visits_all hp]
  intro r _ X m hm hmT
  refine ⟨⟨trivial, X, m, hmT, rfl⟩, ⟨trivial, X, T - m, by omega, ?_⟩⟩
  have hT : (T : ℕ) • axis (fun _ : Fin d => T) X = 0 := by
    funext Y; by_cases hY : Y = X
    · subst hY; simp [axis]
    · simp [axis, hY]
  rw [add_assoc, ← add_smul, Nat.add_sub_cancel' hmT.le, hT, add_zero]

/-- **NAMED OPEN STEP** (premise 20: alignment with enough energy turns a visit into a
registration). Every combination the whole visits after label `a` is written in `S`. Not derived
here; reduced to a named threshold `E < N` in `Alignment.visitRegisters`. -/
def VisitRegisters {d : ℕ} (p : Fin d → Nat.Primes) {L : Fin d → ℕ} (S : Set (Phase L))
    (a : ℝ) : Prop :=
  visited p L a ⊆ S

/-- **THEOREM**. If every visit after some label registers (`VisitRegisters`, open), the written
set shares its separations. -/
theorem shared_of_visitRegisters {d T : ℕ} [NeZero T] {p : Fin d → Nat.Primes}
    (hp : Function.Injective p) {S : Set (Phase (fun _ : Fin d => T))} {a : ℝ}
    (h : VisitRegisters p S a) : SeparationsShared S T := by
  have hS : S = Set.univ := Set.eq_univ_of_univ_subset (whole_visits_all hp (fun _ => T) a ▸ h)
  have := whole_supplies (T := T) hp a
  rwa [whole_visits_all hp, ← hS] at this

/-! ## Remark: own labels (superseded) -/

/-- **REMARK (superseded reading)**: each slot read at its own label. This replaces the whole by an
assumption about records; the whole supplies the combinations at one label (`whole_supplies`). -/
noncomputable def ownRecord {d : ℕ} (T : ℕ) [NeZero T] (f : Fin d → ℝ) (t : Fin d → ℝ) :
    Phase (fun _ : Fin d => T) := fun X => (count (f X) (t X) : ZMod T)

/-- A nonzero beat reaches every count, at the exact alignment `2πk/f`. -/
theorem count_at {f : ℝ} (hf : f ≠ 0) (k : ℤ) : count f (2 * Real.pi * k / f) = k := by
  unfold count
  rw [show 2 * Real.pi * k / f * f / (2 * Real.pi) = k by field_simp]
  exact Int.floor_intCast k

/-- **REMARK** (own labels: every combination reached; superseded by `whole_visits_all`). With each slot at its own label and every
beat nonzero, the record reaches every combination, whatever relation the beats satisfy. -/
theorem own_labels_reach_all {d T : ℕ} [NeZero T] {f : Fin d → ℝ} (hf : ∀ X, f X ≠ 0) :
    Set.range (ownRecord T f) = Set.univ := by
  refine Set.eq_univ_of_forall fun c => ⟨fun X => 2 * Real.pi * ((c X).val : ℤ) / f X, ?_⟩
  funext X
  simp only [ownRecord, count_at (hf X)]
  push_cast
  exact ZMod.natCast_zmod_val (c X)

/-- **REMARK** (own labels: separations shared; superseded by `whole_supplies`). If every reached combination is written, the
record's separations are shared. Inputs: `SharedEvent`'s READING (`ownRecord`), "reached, therefore
written" (`S` is the reached set), and one resolution `T` for every slot. -/
theorem own_labels_shared {d T : ℕ} [NeZero T] {f : Fin d → ℝ} (hf : ∀ X, f X ≠ 0) :
    SeparationsShared (Set.range (ownRecord T f)) T := by
  rw [own_labels_reach_all hf]
  intro r _ X m hm hmT
  refine ⟨⟨trivial, X, m, hmT, rfl⟩, ⟨trivial, X, T - m, by omega, ?_⟩⟩
  have hT : (T : ℕ) • axis (fun _ : Fin d => T) X = 0 := by
    funext Y; by_cases hY : Y = X
    · subst hY; simp [axis]
    · simp [axis, hY]
  rw [add_assoc, ← add_smul, Nat.add_sub_cancel' hmT.le, hT, add_zero]

end DimensionalUnification.BeatTicks

#print axioms DimensionalUnification.BeatTicks.beat_phase_never_closes
#print axioms DimensionalUnification.BeatTicks.step_is_event
#print axioms DimensionalUnification.BeatTicks.locked
#print axioms DimensionalUnification.BeatTicks.triangle_not_shared
#print axioms DimensionalUnification.BeatTicks.witness
#print axioms DimensionalUnification.BeatTicks.whole_visits_all
#print axioms DimensionalUnification.BeatTicks.whole_passes_axis
#print axioms DimensionalUnification.BeatTicks.whole_supplies
#print axioms DimensionalUnification.BeatTicks.shared_of_visitRegisters
#print axioms DimensionalUnification.BeatTicks.own_labels_reach_all
#print axioms DimensionalUnification.BeatTicks.own_labels_shared
