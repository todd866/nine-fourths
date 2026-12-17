import Unification.ArrayPersist

/-!
# Conventions meeting across a wire

Two groups of arrays can use different kick tables and meet through one wiring.
A difference that only renames cell values leaves recoverable readings unchanged.
A difference that acts on the arrival can leave no trace on part of the period.
The two tables, the initial cells and the cost are inputs chosen so that a convention
can matter.

The examples use binary two-cell arrays. Registration tests one arrival after
quiet rounds. The game says nothing about how a group comes to its convention
or about more than two arrays at the boundary.
-/

namespace Unification.ArrayBoundary

open ArrayCouple ArrayExchange ArrayPersist

variable {Cell K : Type*} {M N : ℕ}

/-! ## A law with a table per array -/

/-- Several arrays under one reversible law, with a kick table of its own at each array.
In each round every array receives one arrival at `port`. The kick applied there is chosen
by that array, by the cell at `read`, and by the arrival. Then `wire` permutes cell positions.
Contact between arrays is supplied by `wire` and by nothing else. Assumes `read` and `port`
are distinct positions. -/
structure IndexedLaw (Cell K : Type*) (M N : ℕ) where
  port : Fin N
  read : Fin N
  distinct : read ≠ port
  init : State Cell M N
  kick : Fin M → Cell → K → Equiv.Perm Cell
  wire : Equiv.Perm (Fin M × Fin N)

namespace IndexedLaw

variable (L : IndexedLaw Cell K M N)

/-- One arrival at one array. The read cell is left unchanged, so the kick it selects can be
undone. Assumes the arrival `k` at array `i`. -/
def pulse (i : Fin M) (k : K) : Equiv.Perm (Fin N → Cell) where
  toFun x p := if p = L.port then L.kick i (x L.read) k (x p) else x p
  invFun x p := if p = L.port then (L.kick i (x L.read) k).symm (x p) else x p
  left_inv x := by
    funext p
    by_cases hp : p = L.port <;> simp [hp, L.distinct]
  right_inv x := by
    funext p
    by_cases hp : p = L.port <;> simp [hp, L.distinct]

/-- The kicked cell at the port, and the original cell elsewhere. -/
theorem pulse_apply (i : Fin M) (k : K) (x : Fin N → Cell) (p : Fin N) :
    L.pulse i k x p = if p = L.port then L.kick i (x L.read) k (x p) else x p := rfl

/-- Off the port, a pulse does not change the cell. -/
theorem pulse_off (i : Fin M) (k : K) (x : Fin N → Cell) (p : Fin N) (hp : p ≠ L.port) :
    L.pulse i k x p = x p := by
  simp [L.pulse_apply, hp]

/-- On the port, a pulse is the kick selected by the read cell and the arrival. -/
theorem pulse_on (i : Fin M) (k : K) (x : Fin N → Cell) :
    L.pulse i k x L.port = L.kick i (x L.read) k (x L.port) := by
  simp [L.pulse_apply]

/-- Move every cell along a wiring. The wiring is the only argument. -/
def route (w : Equiv.Perm (Fin M × Fin N)) : Equiv.Perm (State Cell M N) := CoupledLaw.route w

/-- One round: all arrivals, then the wiring. A permutation of the joint state.
Assumes one arrival at each array. -/
def round (k : Fin M → K) : Equiv.Perm (State Cell M N) :=
  (Equiv.piCongrRight fun i => L.pulse i (k i)).trans (route L.wire)

/-- Every round is a permutation of joint states. Assumes one arrival at each array. -/
theorem round_bijective (k : Fin M → K) : Function.Bijective (L.round k) :=
  (L.round k).bijective

/-- The cell at a position after a round is the pulsed cell at its source. -/
theorem round_at (k : Fin M → K) (x : State Cell M N) (i : Fin M) (p : Fin N) :
    L.round k x i p =
      let q := L.wire.symm (i, p)
      L.pulse q.1 (k q.1) (x q.1) q.2 := rfl

/-- The joint state after a history. The tail acts first. The head of a history is the newest
round. -/
def run : (t : ℕ) → Joint K M t → State Cell M N
  | 0, _ => L.init
  | t + 1, h => L.round (h 0) (run t (Fin.tail h))

end IndexedLaw

/-- A shared table is the special case of one table at every array. The fields other than the
kick are copied. Assumes a coupled law. -/
def IndexedLaw.ofCoupled (L : CoupledLaw Cell K M N) : IndexedLaw Cell K M N where
  port := L.port
  read := L.read
  distinct := L.distinct
  init := L.init
  kick _ := L.kick
  wire := L.wire

/-- The embedded shared table and the original law take the same round. -/
theorem ofCoupled_round (L : CoupledLaw Cell K M N) (k : Fin M → K) (x : State Cell M N) :
    (IndexedLaw.ofCoupled L).round k x = L.round k x := rfl

/-- The embedded shared table and the original law have the same run, at every round count. -/
theorem ofCoupled_run (L : CoupledLaw Cell K M N) (T : ℕ) (h : Joint K M T) :
    (IndexedLaw.ofCoupled L).run T h = L.run T h := by
  induction T with
  | zero => rfl
  | succ t ih =>
    rw [IndexedLaw.run, CoupledLaw.run, ih, ofCoupled_round]

/-- Apply the bit permutation. `bitKick false` fixes both values and `bitKick true` swaps them. -/
theorem bitKick_apply (b x : Bool) : bitKick b x = (x ^^ b) := by
  cases b <;> cases x <;> rfl

/-- Cancelling the same bit on the right. No assumption beyond the three bits. -/
theorem xor_cancel_right (a b c : Bool) : ((a ^^ c) = (b ^^ c)) ↔ a = b := by
  cases a <;> cases b <;> cases c <;> decide

/-- The association used when a signed kick is compared with the shared pair kick. -/
theorem signed_xor_identity (p0 p1 o0 o1 nu kappa : Bool) :
    ((p0 ^^ o0) ^^ (((p1 ^^ o1) ^^ nu) ^^ kappa)) =
      ((p0 ^^ (p1 ^^ kappa)) ^^ (o0 ^^ o1 ^^ nu)) := by
  revert p0 p1 o0 o1 nu kappa
  decide

/-! ## A renaming of cell values -/

/-- Where the port of array `i` is read from, under the two-cell wiring `link d`. -/
theorem link_symm_zero (d : Equiv.Perm (Fin M)) (i : Fin M) :
    (link d).symm (i, 0) = (i, 1) := by
  simp [link]

/-- Where the read cell of array `i` is read from, under the two-cell wiring `link d`. -/
theorem link_symm_one (d : Equiv.Perm (Fin M)) (i : Fin M) :
    (link d).symm (i, 1) = (d.symm i, 0) := by
  simp [link]

/-- After a round on wiring `link`, the new port cell is the old read cell.
Assumes the law uses port `0`, read `1` and wiring `link d`. -/
theorem indexed_port (L : IndexedLaw Cell K M 2) (d : Equiv.Perm (Fin M))
    (hw : L.wire = link d) (hp : L.port = 0) (k : Fin M → K) (x : State Cell M 2) (i : Fin M) :
    L.round k x i 0 = x i 1 := by
  rw [L.round_at, hw, link_symm_zero]
  exact L.pulse_off i (k i) (x i) 1 (by rw [hp]; decide)

/-- After a round on wiring `link`, the new read cell is the kick of the supplier's port.
Assumes port `0`, read `1` and wiring `link d`. -/
theorem indexed_read (L : IndexedLaw Cell K M 2) (d : Equiv.Perm (Fin M))
    (hw : L.wire = link d) (hp : L.port = 0) (hr : L.read = 1) (k : Fin M → K)
    (x : State Cell M 2) (i : Fin M) :
    L.round k x i 1 =
      L.kick (d.symm i) (x (d.symm i) 1) (k (d.symm i)) (x (d.symm i) 0) := by
  rw [L.round_at, hw, link_symm_one]
  have h := L.pulse_on (d.symm i) (k (d.symm i)) (x (d.symm i))
  rw [hp, hr] at h
  exact h

/-- Binary arrays on wiring `link d`. Array `j` reads the pair table through the sign `ν j`:
the port flips when the read cell, renamed by `ν j`, differs from the arrival. Every cell of
array `j` starts at `ν j`. Assumes a permutation `d` of the arrays and a sign at each array. -/
def signedPair (d : Equiv.Perm (Fin M)) (ν : Fin M → Bool) : IndexedLaw Bool Bool M 2 where
  port := 0
  read := 1
  distinct := by decide
  init j _ := ν j
  kick j b k := bitKick ((b ^^ ν j) ^^ k)
  wire := link d

/-- The cell offset of `signedPair` after a given number of rounds. It depends on the wiring,
the signs and the round count, and on nothing about the arrivals. -/
def signOffset (d : Equiv.Perm (Fin M)) (ν : Fin M → Bool) : ℕ → State Bool M 2
  | 0 => fun j _ => ν j
  | t + 1 => fun j p =>
      if p = 0 then signOffset d ν t j 1
      else signOffset d ν t (d.symm j) 0 ^^ signOffset d ν t (d.symm j) 1 ^^ ν (d.symm j)

/-- The new port under `signedPair` is the old read cell. -/
theorem signed_round_port (d : Equiv.Perm (Fin M)) (ν : Fin M → Bool) (k : Fin M → Bool)
    (x : State Bool M 2) (i : Fin M) :
    (signedPair d ν).round k x i 0 = x i 1 :=
  indexed_port (signedPair d ν) d rfl rfl k x i

/-- The new read cell under `signedPair` adds the renamed read bit and the arrival. -/
theorem signed_round_read (d : Equiv.Perm (Fin M)) (ν : Fin M → Bool) (k : Fin M → Bool)
    (x : State Bool M 2) (i : Fin M) :
    (signedPair d ν).round k x i 1 =
      (x (d.symm i) 0 ^^ ((x (d.symm i) 1 ^^ ν (d.symm i)) ^^ k (d.symm i))) := by
  rw [indexed_read (signedPair d ν) d rfl rfl rfl]
  exact bitKick_apply _ _

/-- The new port under `pair` is the old read cell. -/
theorem pair_round_port (d : Equiv.Perm (Fin M)) (k : Fin M → Bool) (x : State Bool M 2)
    (i : Fin M) : (pair d).round k x i 0 = x i 1 := by
  have h := indexed_port (IndexedLaw.ofCoupled (pair d)) d rfl rfl k x i
  simpa [ofCoupled_round] using h

/-- The new read cell under `pair` adds the read bit and the arrival. -/
theorem pair_round_read (d : Equiv.Perm (Fin M)) (k : Fin M → Bool) (x : State Bool M 2)
    (i : Fin M) :
    (pair d).round k x i 1 =
      (x (d.symm i) 0 ^^ (x (d.symm i) 1 ^^ k (d.symm i))) := by
  have h := indexed_read (IndexedLaw.ofCoupled (pair d)) d rfl rfl rfl k x i
  rw [ofCoupled_round] at h
  exact h.trans (bitKick_apply _ _)

/-- For every sign pattern `ν`, the signed run is the pair run with a cellwise offset.
The offset is `signOffset d ν T` and does not depend on the history. -/
theorem signed_run_xor (d : Equiv.Perm (Fin M)) (ν : Fin M → Bool) (T : ℕ) (h : Joint Bool M T)
    (i : Fin M) (p : Fin 2) :
    (signedPair d ν).run T h i p =
      ((pair d).run T h i p ^^ signOffset d ν T i p) := by
  induction T generalizing i p with
  | zero =>
    simp [IndexedLaw.run, CoupledLaw.run, signedPair, pair, signOffset]
  | succ t ih =>
    rcases (show p = 0 ∨ p = 1 by fin_cases p <;> decide) with rfl | rfl
    · rw [IndexedLaw.run, CoupledLaw.run, signed_round_port, pair_round_port]
      exact ih (Fin.tail h) i 1
    · rw [IndexedLaw.run, CoupledLaw.run, signed_round_read, pair_round_read]
      rw [ih (Fin.tail h) (d.symm i) 0, ih (Fin.tail h) (d.symm i) 1]
      exact signed_xor_identity _ _ _ _ _ _

/-- When every array carries the same sign, the offset remains that sign at every round.
Assumes a constant sign `c`. -/
theorem signOffset_const (d : Equiv.Perm (Fin M)) (c : Bool) (t : ℕ) (j : Fin M) (p : Fin 2) :
    signOffset d (fun _ => c) t j p = c := by
  induction t generalizing j p with
  | zero => rfl
  | succ t ih =>
    unfold signOffset
    rcases (show p = 0 ∨ p = 1 by fin_cases p <;> decide) with rfl | rfl
    · simp [ih]
    · simp [ih, show (1 : Fin 2) ≠ 0 by decide]

/-- A constant sign is `pair` with both cell values renamed by that sign, at every round. -/
theorem signed_const_run (d : Equiv.Perm (Fin M)) (c : Bool) (T : ℕ) (h : Joint Bool M T)
    (i : Fin M) (p : Fin 2) :
    (signedPair d (fun _ => c)).run T h i p = ((pair d).run T h i p ^^ c) := by
  rw [signed_run_xor, signOffset_const]

/-- Two groups differing only by renaming cell values can be wired together at no cost
to whether some reading recovers a record.
The offset does not depend on the history, so agreement of states on `S` is unchanged.
Assumes an arbitrary class `C` and an arbitrary set `S` of arrays. -/
theorem signed_records_iff (d : Equiv.Perm (Fin M)) (ν : Fin M → Bool) (T : ℕ)
    (C : Set (Joint Bool M T)) (S : Set (Fin M)) :
    Records ((signedPair d ν).run T) C S ↔ Holds (pair d) T C S := by
  simp only [Holds, Records, funext_iff, signed_run_xor, xor_cancel_right]

/-- For any signs, a single crossed observer distinguishes bursts after one quiet
round but fails after zero quiet rounds. -/
theorem signed_burst_test (ν : Fin 2 → Bool) (j : Fin 2) :
    Records ((signedPair swapTwo ν).run 2) (Set.range (burst 1)) {j} ∧
    ¬ Records ((signedPair swapTwo ν).run 1) (Set.range (burst 0)) {j} := by
  rw [signed_records_iff, signed_records_iff]
  exact ⟨(crossed_holds_iff 1 j).2 (by unfold jointPhase; decide),
    fun h => (show ¬ jointPhase 0 by unfold jointPhase; decide) ((crossed_holds_iff 0 j).1 h)⟩

/-! ## A table that can ignore an arrival -/

/-- Every arrival false. The length is the round count. -/
def silent {M : ℕ} (T : ℕ) : Joint Bool M T := fun _ _ => false

/-- `s` quiet rounds, then one arrival at array `j`. The newest round is the arrival. -/
def arrival {M : ℕ} (s : ℕ) (j : Fin M) : Joint Bool M (s + 1) :=
  fun t a => if t = 0 then decide (a = j) else false

/-- The tail of a silent history is silent. -/
theorem tail_silent {M : ℕ} (s : ℕ) :
    Fin.tail (silent (M := M) (s + 1)) = silent (M := M) s := rfl

/-- The tail of an arrival after quiet rounds is silent. -/
theorem tail_arrival {M : ℕ} (s : ℕ) (j : Fin M) :
    Fin.tail (arrival s j) = silent (M := M) s := by
  funext t a
  simp [Fin.tail, arrival, silent, Fin.succ_ne_zero]

/-- An arrival at `j` is registered when the run differs from the silent run of the same length.
Assumes a two-cell law, a quiet count `s` and an array `j`. -/
def Registered (L : IndexedLaw Bool Bool M 2) (s : ℕ) (j : Fin M) : Prop :=
  L.run (s + 1) (arrival s j) ≠ L.run (s + 1) (silent (s + 1))

/-- One more silent round is the silent round map applied to the state so far. -/
theorem run_silent_succ (L : IndexedLaw Bool Bool M 2) (s : ℕ) :
    L.run (s + 1) (silent (s + 1)) = L.round (fun _ => false) (L.run s (silent s)) := by
  rw [IndexedLaw.run, tail_silent]
  rfl

/-- An arrival after `s` silent rounds is one signal round applied to the silent state. -/
theorem run_arrival (L : IndexedLaw Bool Bool M 2) (s : ℕ) (j : Fin M) :
    L.run (s + 1) (arrival s j) =
      L.round (fun a => decide (a = j)) (L.run s (silent s)) := by
  rw [IndexedLaw.run, tail_arrival]
  congr 1

/-- On wiring `link`, if the read cell at `j` is not the tested bit `g`, one arrival at `j`
agrees with a silent round. Other arrays receive arrival false in both rounds. Assumes port `0`,
read `1`, wiring `link d`, and the displayed kick at `j`. -/
theorem link_arrival_eq_of_ne (L : IndexedLaw Bool Bool M 2) (d : Equiv.Perm (Fin M)) (g : Bool)
    (j : Fin M) (hw : L.wire = link d) (hp : L.port = 0) (hr : L.read = 1)
    (hk : ∀ b k, L.kick j b k = bitKick ((b == g) && k)) (x : State Bool M 2)
    (hne : x j 1 ≠ g) :
    L.round (fun a => decide (a = j)) x = L.round (fun _ => false) x := by
  funext i p
  rcases (show p = 0 ∨ p = 1 by fin_cases p <;> decide) with rfl | rfl
  · rw [indexed_port L d hw hp, indexed_port L d hw hp]
  · rw [indexed_read L d hw hp hr, indexed_read L d hw hp hr]
    by_cases hsup : d.symm i = j
    · simp [hsup, hk, bitKick_apply, show (x j 1 == g) = false by simpa using hne]
    · simp [hsup]

/-- On wiring `link`, if the read cell at `j` equals `g`, one arrival at `j` changes the read
cell of the next array. Assumes the same kick and wiring as `link_arrival_eq_of_ne`. -/
theorem link_arrival_ne_of_eq (L : IndexedLaw Bool Bool M 2) (d : Equiv.Perm (Fin M)) (g : Bool)
    (j : Fin M) (hw : L.wire = link d) (hp : L.port = 0) (hr : L.read = 1)
    (hk : ∀ b k, L.kick j b k = bitKick ((b == g) && k)) (x : State Bool M 2)
    (heq : x j 1 = g) :
    L.round (fun a => decide (a = j)) x ≠ L.round (fun _ => false) x := by
  intro same
  have hpos := congrFun (congrFun same (d j)) 1
  rw [indexed_read L d hw hp hr, indexed_read L d hw hp hr, Equiv.symm_apply_apply] at hpos
  rw [hk, hk, bitKick_apply, bitKick_apply, heq] at hpos
  simp [Bool.and_false] at hpos

/-- On wiring `link`, a single arrival at `j` changes the round exactly when the read cell at `j`
equals the bit `g` that the kick at `j` tests. -/
theorem link_arrival_visible (L : IndexedLaw Bool Bool M 2) (d : Equiv.Perm (Fin M)) (g : Bool)
    (j : Fin M) (hw : L.wire = link d) (hp : L.port = 0) (hr : L.read = 1)
    (hk : ∀ b k, L.kick j b k = bitKick ((b == g) && k)) (x : State Bool M 2) :
    L.round (fun a => decide (a = j)) x ≠ L.round (fun _ => false) x ↔ x j 1 = g := by
  constructor
  · intro hne
    by_cases heq : x j 1 = g
    · exact heq
    · exact absurd (link_arrival_eq_of_ne L d g j hw hp hr hk x heq) hne
  · exact link_arrival_ne_of_eq L d g j hw hp hr hk x

/-- Each array `j` flips its port exactly when its read cell equals its polarity `g j` and the
arrival is true. Every cell of array `j` starts at `g j`. Wiring is `link d`. A quiet arrival
therefore contributes no flip. -/
def gated (d : Equiv.Perm (Fin M)) (g : Fin M → Bool) : IndexedLaw Bool Bool M 2 where
  port := 0
  read := 1
  distinct := by decide
  init j _ := g j
  kick j b k := bitKick ((b == g j) && k)
  wire := link d

/-- A quiet round of `gated` copies the read cell into the port. -/
theorem gated_quiet_port (d : Equiv.Perm (Fin M)) (g : Fin M → Bool) (x : State Bool M 2)
    (j : Fin M) :
    (gated d g).round (fun _ => false) x j 0 = x j 1 :=
  indexed_port (gated d g) d rfl rfl _ x j

/-- A quiet round of `gated` copies the supplier's port into the read cell. Nothing flips. -/
theorem gated_quiet_read (d : Equiv.Perm (Fin M)) (g : Fin M → Bool) (x : State Bool M 2)
    (j : Fin M) :
    (gated d g).round (fun _ => false) x j 1 = x (d.symm j) 0 := by
  rw [indexed_read (gated d g) d rfl rfl rfl]
  simp [gated, bitKick_apply, Bool.and_false]

/-- An arrival at `j` changes a `gated` state exactly when the read cell equals the polarity. -/
theorem gated_arrival_iff (d : Equiv.Perm (Fin M)) (g : Fin M → Bool) (x : State Bool M 2)
    (j : Fin M) :
    (gated d g).round (fun a => decide (a = j)) x ≠
        (gated d g).round (fun _ => false) x ↔ x j 1 = g j :=
  link_arrival_visible (gated d g) d (g j) j rfl rfl rfl (fun _ _ => rfl) x

/-- Registration after `s` quiet rounds is the read cell equaling the polarity. -/
theorem gated_registered_iff (d : Equiv.Perm (Fin M)) (g : Fin M → Bool) (s : ℕ) (j : Fin M) :
    Registered (gated d g) s j ↔ (gated d g).run s (silent s) j 1 = g j := by
  unfold Registered
  rw [run_arrival, run_silent_succ, gated_arrival_iff]

/-- Exchange the two arrays twice and the array is unchanged. -/
theorem swapTwo_involutive (j : Fin 2) : swapTwo (swapTwo j) = j := by
  fin_cases j <;> rfl

/-- How the two displayed words step when the quiet count increases by one, modulo four. -/
theorem mod4_cells (r : ℕ) (hr : r < 4) (a b : Bool) :
    ((if (r + 1) % 4 = 0 ∨ (r + 1) % 4 = 1 then a else b) =
        (if r = 0 ∨ r = 3 then a else b)) ∧
    ((if (r + 1) % 4 = 0 ∨ (r + 1) % 4 = 3 then a else b) =
        (if r = 0 ∨ r = 1 then b else a)) := by
  interval_cases r <;> simp

/-- Port and read of each array after `s` silent rounds of two arrays wired to each other.
The value is the starting polarity of the array the cell came from. -/
theorem swap_silent_cells (g : Fin 2 → Bool) (s : ℕ) (j : Fin 2) :
    (gated swapTwo g).run s (silent s) j 0 =
        (if s % 4 = 0 ∨ s % 4 = 1 then g j else g (swapTwo j)) ∧
    (gated swapTwo g).run s (silent s) j 1 =
        (if s % 4 = 0 ∨ s % 4 = 3 then g j else g (swapTwo j)) := by
  induction s generalizing j with
  | zero =>
    simp [IndexedLaw.run, gated]
  | succ s ih =>
    rw [run_silent_succ]
    have ihj := ih j
    have ihn := ih (swapTwo j)
    have rlt : s % 4 < 4 := Nat.mod_lt _ (by decide)
    have step := mod4_cells (s % 4) rlt (g j) (g (swapTwo j))
    have hsucc : (s + 1) % 4 = (s % 4 + 1) % 4 := by
      rw [Nat.add_mod]
    constructor
    · rw [gated_quiet_port, ihj.2, hsucc]
      exact step.1.symm
    · rw [gated_quiet_read, show swapTwo.symm j = swapTwo j by rfl, ihn.1, swapTwo_involutive, hsucc]
      exact step.2.symm

/-- Equal polarities on the two arrays make the neighbour's polarity the same bit. -/
theorem swap_polarity_eq (g : Fin 2 → Bool) (h : g 0 = g 1) (j : Fin 2) :
    g (swapTwo j) = g j := by
  fin_cases j <;> simp [swapTwo, h]

/-- Opposite polarities on the two arrays make the neighbour's polarity the other bit. -/
theorem swap_polarity_ne (g : Fin 2 → Bool) (h : g 0 ≠ g 1) (j : Fin 2) :
    g (swapTwo j) ≠ g j := by
  fin_cases j
  · simpa [swapTwo] using h.symm
  · simpa [swapTwo] using h

/-- Same polarity on both arrays: an arrival is registered at every quiet count, at both arrays.
The read cell stays equal to the shared polarity. -/
theorem same_polarity_registered (g : Fin 2 → Bool) (h : g 0 = g 1) (s : ℕ) (j : Fin 2) :
    Registered (gated swapTwo g) s j := by
  rw [gated_registered_iff, (swap_silent_cells g s j).2, swap_polarity_eq g h]
  simp

/-- Opposite polarities: an arrival is registered exactly at quiet residues `0` and `3`
modulo four, at both arrays. At residues `1` and `2` the two runs agree, so the arrival
leaves no trace. -/
theorem opposite_polarity_registered_iff (g : Fin 2 → Bool) (h : g 0 ≠ g 1) (s : ℕ) (j : Fin 2) :
    Registered (gated swapTwo g) s j ↔ s % 4 = 0 ∨ s % 4 = 3 := by
  rw [gated_registered_iff, (swap_silent_cells g s j).2]
  have hb : g (swapTwo j) ≠ g j := swap_polarity_ne g h j
  by_cases hc : s % 4 = 0 ∨ s % 4 = 3
  · simp [hc]
  · simp [hc, hb]

/-- At the residues where an opposite-polarity arrival is not registered, the signal run and
the silent run are the same state. -/
theorem opposite_no_trace (g : Fin 2 → Bool) (h : g 0 ≠ g 1) (s : ℕ) (j : Fin 2)
    (hs : s % 4 = 1 ∨ s % 4 = 2) :
    (gated swapTwo g).run (s + 1) (arrival s j) =
      (gated swapTwo g).run (s + 1) (silent (s + 1)) := by
  rw [run_arrival, run_silent_succ]
  apply link_arrival_eq_of_ne (gated swapTwo g) swapTwo (g j) j rfl rfl rfl (fun _ _ => rfl)
  rw [(swap_silent_cells g s j).2]
  have hb : g (swapTwo j) ≠ g j := swap_polarity_ne g h j
  rcases hs with hs | hs <;> simp [hs, hb]

open scoped Classical

/-- Count the quiet indices below `n` at which a single arrival changes the run. -/
noncomputable def count (L : IndexedLaw Bool Bool M 2) (j : Fin M) (n : ℕ) : ℕ :=
  ∑ s ∈ Finset.range n, if Registered L s j then 1 else 0

/-- The four-round count of either array depends only on agreement of polarities. -/
theorem pair_count (g : Fin 2 → Bool) (j : Fin 2) :
    count (gated swapTwo g) j 4 = if g 0 = g 1 then 4 else 2 := by
  by_cases h : g 0 = g 1
  · simp [count, same_polarity_registered g h, h]
  · simp [count, opposite_polarity_registered_iff g h, h]
    decide

/-- Negation passes through an added bit. No assumption beyond the two bits. -/
theorem not_xor (a b : Bool) : (!(a ^^ b)) = ((!a) ^^ b) := by
  cases a <;> cases b <;> rfl

/-- Negating both sides of a cell comparison leaves the bit unchanged. -/
theorem not_beq (a b : Bool) : ((!a) == (!b)) = (a == b) := by
  cases a <;> cases b <;> rfl

/-- Negate every cell. -/
def notState (x : State Bool M 2) : State Bool M 2 := fun i p => !x i p

/-- Negating twice returns the state. -/
theorem notState_involutive (x : State Bool M 2) : notState (notState x) = x := by
  funext i p
  simp [notState]

/-- Negation of cells is injective, so two states differ exactly when their negations differ. -/
theorem notState_injective : Function.Injective (notState (M := M)) := by
  intro x y h
  simpa [notState_involutive] using congrArg notState h

/-- One round of `gated` commutes with negating every cell and every polarity.
The arrival vector is the same on both sides. -/
theorem gated_not_round (d : Equiv.Perm (Fin M)) (g : Fin M → Bool) (k : Fin M → Bool)
    (x : State Bool M 2) :
    notState ((gated d g).round k x) =
      (gated d (fun i => !g i)).round k (notState x) := by
  funext i p
  unfold notState
  rcases (show p = 0 ∨ p = 1 by fin_cases p <;> decide) with rfl | rfl
  · rw [indexed_port (gated d g) d rfl rfl, indexed_port (gated d (fun i => !g i)) d rfl rfl]
  · rw [indexed_read (gated d g) d rfl rfl rfl,
      indexed_read (gated d (fun i => !g i)) d rfl rfl rfl]
    simp only [gated, bitKick_apply, not_beq, not_xor]

/-- Negating every polarity carries `gated` to the negated law by negating every cell.
The arrivals are not changed. -/
theorem gated_not_run (d : Equiv.Perm (Fin M)) (g : Fin M → Bool) (T : ℕ) (h : Joint Bool M T) :
    notState ((gated d g).run T h) = (gated d (fun i => !g i)).run T h := by
  induction T with
  | zero =>
    funext i p
    simp [IndexedLaw.run, gated, notState]
  | succ t ih =>
    rw [IndexedLaw.run, IndexedLaw.run, ← ih (Fin.tail h)]
    exact gated_not_round d g (h 0) _

/-- Registration is unchanged by negating every polarity, because negation of cells is injective. -/
theorem gated_not_registered (d : Equiv.Perm (Fin M)) (g : Fin M → Bool) (s : ℕ) (j : Fin M) :
    Registered (gated d g) s j ↔ Registered (gated d (fun i => !g i)) s j := by
  unfold Registered
  rw [← gated_not_run, ← gated_not_run]
  exact (notState_injective (M := M)).ne_iff.symm

/-- The two constant polarities are negations of each other, so their runs match after renaming
every cell. On two arrays wired to each other both register at every quiet count, so neither
uniform convention has more registrations than the other. -/
theorem uniform_registered (b : Bool) (s : ℕ) (j : Fin 2) :
    Registered (gated swapTwo (fun _ => b)) s j :=
  same_polarity_registered (fun _ => b) rfl s j

/-- Negating both polarities of an opposite pair leaves the polarities opposite. -/
theorem opposite_neg (g : Fin 2 → Bool) (h : g 0 ≠ g 1) : (!g 0) ≠ (!g 1) := by
  simpa using h

/-- Keep the gates but give every array the same initial word `w`. -/
def commonStart (d : Equiv.Perm (Fin M)) (g : Fin M → Bool) (w : Fin 2 → Bool) :=
  { gated d g with init := fun _ => w }

/-- With identical initial words the common read bit alternates between the
initial read and port. A uniform word therefore favours exactly its own polarity. -/
theorem common_registered (d : Equiv.Perm (Fin M)) (g : Fin M → Bool)
    (w : Fin 2 → Bool) (s : ℕ) (j : Fin M) :
    Registered (commonStart d g w) s j ↔ (if s % 2 = 0 then w 1 else w 0) = g j := by
  have cellsAt (n : ℕ) (i : Fin M) :
      (commonStart d g w).run n (silent n) i 0 = (if n % 2 = 0 then w 0 else w 1) ∧
      (commonStart d g w).run n (silent n) i 1 = (if n % 2 = 0 then w 1 else w 0) := by
    induction n generalizing i with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      rw [run_silent_succ]
      let x := (commonStart d g w).run n (silent n)
      change (gated d g).round (fun _ => false) x i 0 = _ ∧
        (gated d g).round (fun _ => false) x i 1 = _
      rw [gated_quiet_port, gated_quiet_read]
      unfold x
      rw [(ih i).2, (ih (d.symm i)).1]
      split_ifs <;> first | exact ⟨rfl, rfl⟩ | omega
  unfold Registered
  rw [run_arrival, run_silent_succ, link_arrival_visible _ d (g j) j rfl rfl rfl
    (fun _ _ => rfl), (cellsAt s j).2]

/-! ## Adoption at a two-array boundary -/

/-- Initially opposite arrays start false and true respectively. A true choice adopts
the other starting polarity, including its initial cells. -/
def chosen (a b : Bool) (j : Fin 2) : Bool := if j = 0 then a else !b

/-- An array earns its four-round count less the supplied cost if it adopts.
The real cost is in units of registrations and has no thermodynamic interpretation. -/
noncomputable def payoff (c : ℝ) (a b : Bool) (j : Fin 2) : ℝ :=
  (count (gated swapTwo (chosen a b)) j 4 : ℝ) -
    (if (if j = 0 then a else b) then c else 0)

/-- Neither array gains by reversing its own choice with the other held fixed. -/
def Equilibrium (c : ℝ) (a b : Bool) : Prop :=
  payoff c (!a) b 0 ≤ payoff c a b 0 ∧ payoff c a (!b) 1 ≤ payoff c a b 1

/-- Either unilateral reversal strictly lowers the reversing array's payoff. -/
def StrictEquilibrium (c : ℝ) (a b : Bool) : Prop :=
  payoff c (!a) b 0 < payoff c a b 0 ∧ payoff c a (!b) 1 < payoff c a b 1

/-- With positive cost, keeping together requires cost at least two. One adoption
requires cost at most two. Both adopting never works. When adoption pays, the law
does not say which side adopts. -/
theorem equilibrium_iff (c : ℝ) (hc : 0 < c) (a b : Bool) :
    Equilibrium c a b ↔
      (a = false ∧ b = false ∧ 2 ≤ c) ∨ (a ≠ b ∧ c ≤ 2) := by
  cases a <;> cases b <;> norm_num [Equilibrium, payoff, pair_count, chosen] <;>
    grind

/-- For positive cost the two thresholds are strict for strict equilibrium.
At cost two no equilibrium is strict. -/
theorem strict_equilibrium_iff (c : ℝ) (hc : 0 < c) (a b : Bool) :
    StrictEquilibrium c a b ↔
      (a = false ∧ b = false ∧ 2 < c) ∨ (a ≠ b ∧ c < 2) := by
  cases a <;> cases b <;> norm_num [StrictEquilibrium, payoff, pair_count, chosen] <;>
    grind

/-- Exchanging the arrays exchanges the payoffs, including in the two distinct
one-adopter equilibria for positive cost at most two. -/
theorem exchange_payoff (c : ℝ) (a b : Bool) (j : Fin 2) :
    payoff c a b j = payoff c b a (swapTwo j) := by
  simp only [payoff, pair_count]
  cases a <;> cases b <;> fin_cases j <;> rfl

/-! ## Two intermediaries on a four-cycle -/

/-- Arrays zero and two keep opposite polarities. Each intermediary starts with
its predecessor's bit in both cells and flips every outgoing port. -/
def bridge : IndexedLaw Bool Bool 4 2 where
  port := 0
  read := 1
  distinct := by decide
  init i _ := decide (2 ≤ i.val)
  wire := link (finRotate 4)
  kick i b k := if i = 0 ∨ i = 2 then bitKick ((b == decide (2 ≤ i.val)) && k)
    else bitKick true

/-- The initial words form a fixed state for any number of quiet bridge rounds. -/
theorem bridge_quiet (s : ℕ) : bridge.run s (silent s) = bridge.init := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [run_silent_succ, ih]
    funext i p
    fin_cases i <;> fin_cases p <;> rfl

/-- Both end conventions are left as they are. The cost is two arrays that
carry cells across and keep no record of their own arrivals. -/
theorem bridge_registered (s : ℕ) (j : Fin 4) :
    Registered bridge s j ↔ j = 0 ∨ j = 2 := by
  unfold Registered
  rw [run_arrival, run_silent_succ, bridge_quiet]
  fin_cases j
  · exact iff_of_true (fun e => Bool.noConfusion (congrFun (congrFun e 1) 1)) (by decide)
  · exact iff_of_false (fun h => h (by funext i p; fin_cases i <;> fin_cases p <;> rfl))
      (by decide)
  · exact iff_of_true (fun e => Bool.noConfusion (congrFun (congrFun e 3) 1)) (by decide)
  · exact iff_of_false (fun h => h (by funext i p; fin_cases i <;> fin_cases p <;> rfl))
      (by decide)

/-- Even with arbitrary end arrivals, changing any intermediary arrivals
leaves the entire final state unchanged. -/
theorem bridge_ignores {T : ℕ} (h k : Joint Bool 4 T)
    (agree : ∀ t, h t 0 = k t 0 ∧ h t 2 = k t 2) :
    bridge.run T h = bridge.run T k := by
  induction T with
  | zero => rfl
  | succ t ih =>
    rw [IndexedLaw.run, IndexedLaw.run, ih (Fin.tail h) (Fin.tail k) (fun u => agree u.succ)]
    simp only [IndexedLaw.round, Equiv.trans_apply]
    apply congrArg (IndexedLaw.route bridge.wire)
    funext i
    simp only [Equiv.piCongrRight_apply, Pi.map]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> decide) with
      rfl | rfl | rfl | rfl
    · rw [(agree 0).1]
    · rfl
    · rw [(agree 0).2]
    · rfl

/-- No neighbour can change an intermediary's table after any history.
This excludes the table difference required by the two-array response test. -/
theorem bridge_table {T : ℕ} (h : Joint Bool 4 T) (j : Fin 4) (hj : j = 1 ∨ j = 3) :
    bridge.kick j (bridge.run T h j 1) = fun _ => bitKick true := by
  rcases hj with rfl | rfl <;> rfl

/-- In contrast, with two false gates the neighbour changes the table at array
zero after one round while array zero receives only false. -/
theorem gated_table_changes :
    let L := gated swapTwo (fun _ => false)
    own (arrival 0 (1 : Fin 2)) 0 = own (silent (M := 2) 1) 0 ∧
    L.kick 0 (L.run 1 (arrival 0 1) 0 1) ≠ L.kick 0 (L.run 1 (silent 1) 0 1) := by
  refine ⟨by funext t; fin_cases t; rfl, fun h => ?_⟩
  exact Bool.noConfusion (DFunLike.congr_fun (congrFun h true) false)

/-- A neighbour can still change the intermediary's port after two rounds,
despite its fixed table and unchanged own arrivals. -/
theorem bridge_port_changes :
    own (burst 1 (fun i : Fin 4 => decide (i = 0))) 1 = own (silent (M := 4) 2) 1 ∧
    bridge.run 2 (burst 1 (fun i => decide (i = 0))) 1 0 ≠ bridge.run 2 (silent 2) 1 0 := by
  exact ⟨by funext t; fin_cases t <;> rfl, by decide⟩

/-! ## Registration along a cycle -/

/-- The source position of the cell now at `q`, after `s` quiet moves along `link d`.
Quiet rounds of `gated` do not flip, so this is also where that cell started. -/
def cellSource (d : Equiv.Perm (Fin M)) : ℕ → Fin M × Fin 2 → Fin M × Fin 2
  | 0, q => q
  | n + 1, q => cellSource d n ((link d).symm q)

/-- After silent rounds of `gated`, the cell at a position is the initial cell of its source,
hence the polarity of the array where that cell started. -/
theorem gated_silent_source (d : Equiv.Perm (Fin M)) (g : Fin M → Bool) (s : ℕ) (i : Fin M)
    (p : Fin 2) :
    (gated d g).run s (silent s) i p = g (cellSource d s (i, p)).1 := by
  induction s generalizing i p with
  | zero =>
    simp [IndexedLaw.run, gated, cellSource]
  | succ s ih =>
    rw [run_silent_succ]
    rcases (show p = 0 ∨ p = 1 by fin_cases p <;> decide) with rfl | rfl
    · rw [gated_quiet_port, ih, cellSource, link_symm_zero]
    · rw [gated_quiet_read, ih, cellSource, link_symm_one]

/-- An arrival at `j` after `s` quiet rounds is registered exactly when the cell now at the
read position started in an array of `j`'s polarity. Assumes any wiring `link d` and any
polarities `g`. -/
theorem gated_registered_source (d : Equiv.Perm (Fin M)) (g : Fin M → Bool) (s : ℕ) (j : Fin M) :
    Registered (gated d g) s j ↔ g (cellSource d s (j, 1)).1 = g j := by
  rw [gated_registered_iff, gated_silent_source]

/-- Each pair of backward wire steps moves the read position back one array.
The intervening step visits that supplier's port. -/
theorem read_sources (d : Equiv.Perm (Fin M)) (j : Fin M) (n : ℕ) :
    cellSource d (2*n) (j, 1) = (d.symm^[n] j, 1) ∧
    cellSource d (2*n+1) (j, 1) = (d.symm^[n+1] j, 0) := by
  induction n generalizing j with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [Nat.mul_succ]
    exact ih (d.symm j)

/-- Tracing a wire back in two stages gives the same source as a single walk. -/
theorem source_add (d : Equiv.Perm (Fin M)) (s t : ℕ) (q : Fin M × Fin 2) :
    cellSource d (s+t) q = cellSource d s (cellSource d t q) := by
  induction t generalizing q with
  | zero => rfl
  | succ t ih => exact ih _

/-- A return after `n` suppliers gives a registration period of `2*n` quiet rounds.
The pattern may also have a shorter period. -/
theorem circuit_period (d : Equiv.Perm (Fin M)) (g : Fin M → Bool) (j : Fin M)
    (n s : ℕ) (back : d.symm^[n] j = j) :
    Registered (gated d g) (s + 2*n) j ↔ Registered (gated d g) s j := by
  rw [gated_registered_source, gated_registered_source, source_add, (read_sources d j n).1, back]

/-- An indicator of agreement with the array reached by walking back `k` suppliers. -/
def matchAt (d : Equiv.Perm (Fin M)) (g : Fin M → Bool) (j : Fin M) (k : ℕ) : ℕ :=
  if g (d.symm^[k] j) = g j then 1 else 0

/-- In a walk of `2*n` steps each internal array contributes twice.
The two endpoints each contribute once. -/
theorem walk_count (d : Equiv.Perm (Fin M)) (g : Fin M → Bool) (j : Fin M) (n : ℕ) :
    count (gated d g) j (2*n) + 1 =
      2 * (∑ k ∈ Finset.range n, matchAt d g j k) + matchAt d g j n := by
  induction n with
  | zero => simp [count, matchAt]
  | succ n ih =>
    unfold count at *
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      gated_registered_source, gated_registered_source, (read_sources d j n).1,
      (read_sources d j n).2]
    unfold matchAt at *
    dsimp only
    by_cases h : g (d.symm^[n] j) = g j <;>
      by_cases e : g (d.symm^[n+1] j) = g j <;>
      simp only [h, e, ↓reduceIte] at * <;> omega

/-- When the supplier walk returns after `n` steps the registration count is twice
the number of matching visits. For a single circuit each array occurs once. -/
theorem circuit_count (d : Equiv.Perm (Fin M)) (g : Fin M → Bool) (j : Fin M) (n : ℕ)
    (back : d.symm^[n] j = j) :
    count (gated d g) j (2*n) = 2 * ∑ k ∈ Finset.range n, matchAt d g j k := by
  have h := walk_count d g j n
  rw [show matchAt d g j n = 1 by simp [matchAt, back]] at h
  exact Nat.add_right_cancel h

/-- Over a full wire period, each array of the same polarity on the cycle contributes
two registrations. The least return of the supplier walk lists each member once. -/
theorem cycle_count (d : Equiv.Perm (Fin M)) (g : Fin M → Bool) (j : Fin M) :
    let n := Function.minimalPeriod d.symm j
    count (gated d g) j (2*n) =
      2 * ((Finset.range n).filter (fun k => g (d.symm^[k] j) = g j)).card := by
  dsimp only
  rw [circuit_count d g j _ Function.iterate_minimalPeriod]
  simp [matchAt]

/-- Count distinct matching arrays on the supplier cycle, using injectivity
before the first return to identify matching indices with their source arrays. -/
theorem cycle_array_count (d : Equiv.Perm (Fin M)) (g : Fin M → Bool) (j : Fin M) :
    let n := Function.minimalPeriod d.symm j
    let members := (Finset.range n).image (fun k => d.symm^[k] j)
    count (gated d g) j (2*n) = 2 * (members.filter (fun i => g i = g j)).card := by
  dsimp only
  rw [cycle_count, Finset.filter_image]
  congr 1
  symm
  apply Finset.card_image_of_injOn
  apply Function.iterate_injOn_Iio_minimalPeriod.mono
  intro k hk
  exact Finset.mem_range.mp (Finset.mem_filter.mp hk).1

/-- On the four-cycle, each array contributes twice if its polarity agrees with `j`. -/
theorem four_count (g : Fin 4 → Bool) (j : Fin 4) :
    count (gated (finRotate 4) g) j 8 =
      2 * ∑ k ∈ Finset.range 4, matchAt (finRotate 4) g j k :=
  circuit_count _ _ _ 4 (by fin_cases j <;> rfl)

/-- Two adjacent pairs if `alt` is false, alternating polarities otherwise. -/
def balanced (alt : Bool) (j : Fin 4) : Bool :=
  if alt then decide (j.val % 2 = 1) else decide (2 ≤ j.val)

/-- A single array changes polarity and both of its initial cells. -/
def adopt (g : Fin M → Bool) (i j : Fin M) : Bool :=
  if j = i then !g j else g j

/-- In either balanced arrangement every array starts with four registrations.
After any one adoption the old partner drops to two and all others, including
the adopter, rise to six. -/
theorem balanced_adoption (alt : Bool) (i j : Fin 4) :
    count (gated (finRotate 4) (balanced alt)) j 8 = 4 ∧
    count (gated (finRotate 4) (adopt (balanced alt) i)) j 8 =
      if j ≠ i ∧ balanced alt j = balanced alt i then 2 else 6 := by
  rw [four_count, four_count]
  cases alt <;> fin_cases i <;> fin_cases j <;> decide

end Unification.ArrayBoundary
