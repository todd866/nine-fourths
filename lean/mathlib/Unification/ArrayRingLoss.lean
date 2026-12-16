import Unification.ArrayPersist
import Mathlib.Data.Finset.Card

/-!
# One loss in a ring of three arrays

The law and wiring of this ring of three binary two-cell arrays are inputs.
One informative round precedes `s` quiet rounds and a reset. Joint survival
allows any common continuation. Refill concerns only `u` quiet rounds after
the reset and asks whether every neighbouring pair distinguishes the bursts.
The refill table covers no errors, other laws or other wiring.
-/

namespace Unification.ArrayRingLoss

open ArrayCouple ArrayPersist

/-- The two arrays left by resetting `i` are the neighbouring pair of its supplier. -/
theorem ring_survivor_pair (i : Fin 3) :
    {j | j ≠ i} = ({prev i, prev (prev i)} : Set (Fin 3)) := by
  ext j
  fin_cases i <;> fin_cases j <;> decide

/-- For every array `i`, every quiet count `s` and every continuation `k`, the bursts
remain separable after resetting `i` exactly when `s` is at residue one through twelve.
The continuation may have any length. -/
theorem ring_one_loss_survives_iff (u : ℕ) (s : ℕ) (i : Fin 3) (k : Joint Bool 3 u) :
    Set.InjOn (fun h => withLoss ring i h k) (Set.range (burst s)) ↔ ringPhase s := by
  rw [survives_iff, ring_survivor_pair]
  constructor
  · intro inj
    by_contra bad
    exact ring_pair_fails s bad (prev i) inj
  · intro good
    exact ring_pair_holds s good (prev i)

/-- Outside residues one through twelve, the quiet count is 0, 13 or 14 modulo fifteen. -/
theorem not_ringPhase_residues (s : ℕ) (bad : ¬ ringPhase s) :
    phase 15 s = 0 ∨ phase 15 s = 13 ∨ phase 15 s = 14 := by
  unfold ringPhase at bad
  generalize phase 15 s = r at *
  revert bad
  decide +revert

/-- At residues 0, 13 and 14 the two survivor words, arranged as the supplier's word
then the far word, agree exactly on the two arrivals named in the branch.
Residue 0 keeps the local arrival and the far arrival. Residues 13 and 14 keep the
supplier's arrival and the far arrival. -/
theorem survivor_word_iff :
    ∀ (r : Fin 15) (α β γ α' β' γ' : Bool),
      (r = 0 ∨ r = 13 ∨ r = 14) →
      ((ringWord r β γ α = ringWord r β' γ' α' ∧
        ringWord r γ α β = ringWord r γ' α' β') ↔
        if r = 0 then α = α' ∧ γ = γ' else β = β' ∧ γ = γ') := by
  decide

/-- At a quiet residue outside one through twelve, resetting `i` and then running any
common continuation leaves the same joint state for bursts `a` and `b` exactly when the
two first arrivals still carried by the surviving pair agree. Residue 0 keeps `a i` and
`a (prev (prev i))`. Residues 13 and 14 keep `a (prev i)` and `a (prev (prev i))`. -/
theorem ring_reset_survivor_bits (u : ℕ) (s : ℕ) (bad : ¬ ringPhase s) (i : Fin 3)
    (k : Joint Bool 3 u) (a b : Fin 3 → Bool) :
    withLoss ring i (burst s a) k = withLoss ring i (burst s b) k ↔
      (if phase 15 s = 0 then
        a i = b i ∧ a (prev (prev i)) = b (prev (prev i))
       else
        a (prev i) = b (prev i) ∧ a (prev (prev i)) = b (prev (prev i))) := by
  rw [withLoss_eq_iff, ← survivor_word_iff _ _ _ _ _ _ _ (not_ringPhase_residues s bad)]
  have hn : prev i ≠ i := by fin_cases i <;> decide
  have hf : prev (prev i) ≠ i := by fin_cases i <;> decide
  constructor
  · intro h
    exact ⟨by simpa only [reset, hn, ↓reduceIte, ring_cells, prev_three] using
              congrArg cells (congrFun h (prev i)),
           by simpa only [reset, hf, ↓reduceIte, ring_cells, prev_three] using
              congrArg cells (congrFun h (prev (prev i)))⟩
  · rintro ⟨near, far⟩
    funext j
    apply cells_injective
    rcases ring_cases j i with rfl | rfl | rfl
    · simp [reset]
    · simpa only [reset, hn, ↓reduceIte, ring_cells, prev_three] using near
    · simpa only [reset, hf, ↓reduceIte, ring_cells, prev_three] using far

/-- The supplier in the ring, written so the quiet table reduces on its own. -/
def ringPrev : Fin 3 → Fin 3
  | 0 => 2
  | 1 => 0
  | 2 => 1

/-- `ringPrev` is the supplier `prev` of the ring. -/
theorem ringPrev_eq (j : Fin 3) : ringPrev j = prev j := by
  fin_cases j <;> rfl

/-- One quiet round: the port takes the former read bit, and the read bit takes the
supplier parity. Arrivals in the round are false. -/
def quietOnce (x : Fin 3 → Bool × Bool) : Fin 3 → Bool × Bool :=
  fun j => ((x j).2, (x (ringPrev j)).1 ^^ (x (ringPrev j)).2)

/-- `n` quiet rounds, applied to an arbitrary six-bit word. -/
def quietIter : ℕ → (Fin 3 → Bool × Bool) → Fin 3 → Bool × Bool
  | 0, x => x
  | n + 1, x => quietOnce (quietIter n x)

/-- A six-bit word packed from its six cells, in array order. -/
def wordPack (a b c d e f : Bool) : Fin 3 → Bool × Bool :=
  fun j => if j = 0 then (a, b) else if j = 1 then (c, d) else (e, f)

/-- Fifteen quiet rounds restore every cell of every six-bit word. -/
theorem quietIter_fifteen_cell :
    ∀ a b c d e f : Bool, ∀ j : Fin 3,
      quietIter 15 (wordPack a b c d e f) j = wordPack a b c d e f j := by
  decide

/-- Fifteen quiet rounds act as the identity on every six-bit word. -/
theorem quietIter_fifteen (f : Fin 3 → Bool × Bool) : quietIter 15 f = f := by
  funext j
  have hp : f = wordPack (f 0).1 (f 0).2 (f 1).1 (f 1).2 (f 2).1 (f 2).2 := by
    funext k
    fin_cases k <;> simp [wordPack]
  rw [hp]
  exact quietIter_fifteen_cell (f 0).1 (f 0).2 (f 1).1 (f 1).2 (f 2).1 (f 2).2 j

/-- Quiet rounds add: `m` rounds and then `n` rounds are `m + n` rounds. -/
theorem quietIter_add (m n : ℕ) (f : Fin 3 → Bool × Bool) :
    quietIter (m + n) f = quietIter n (quietIter m f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, quietIter, ih, quietIter]

/-- Every multiple of fifteen quiet rounds restores the six-bit word. -/
theorem quietIter_mul_fifteen (q : ℕ) (f : Fin 3 → Bool × Bool) :
    quietIter (15 * q) f = f := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Nat.mul_succ, quietIter_add, ih, quietIter_fifteen]

/-- The word after `u` quiet rounds depends on `u` only through its residue modulo fifteen. -/
theorem quietIter_mod (u : ℕ) (f : Fin 3 → Bool × Bool) :
    quietIter u f = quietIter (u % 15) f := by
  conv_lhs => rw [← Nat.div_add_mod u 15]
  rw [quietIter_add, quietIter_mul_fifteen]

/-- The same residue statement, read from `phase`. -/
theorem quietIter_phase (u : ℕ) (f : Fin 3 → Bool × Bool) :
    quietIter u f = quietIter (phase 15 u).val f := by
  simpa [phase] using quietIter_mod u f

/-- One quiet round of the ring, read in cells. The continuation so far is `u` quiet rounds. -/
theorem ring_quiet_cells (x : State Bool 3 2) (j : Fin 3) (u : ℕ) :
    cells (continueRun ring (u + 1) (silence (u + 1)) x j) =
      let y := continueRun ring u (silence u) x
      ((cells (y j)).2, (cells (y (prev j))).1 ^^ (cells (y (prev j))).2) :=
  quiet_step (finRotate 3) _ _

/-- Both cells of a ring array at reset are false. -/
theorem ring_init_cells (j : Fin 3) : cells (ring.init j) = (false, false) := rfl

/-- Words just after resetting array `i`, at quiet residue `r`, from first arrivals `a`.
The reset array is the blank word. Each other array keeps the ring word of that residue. -/
def blankedWords (r : Fin 15) (i : Fin 3) (a : Fin 3 → Bool) : Fin 3 → Bool × Bool :=
  fun j => if j = i then (false, false) else
    ringWord r (a j) (a (ringPrev j)) (a (ringPrev (ringPrev j)))

/-- After the burst, the reset of `i` and `u` quiet rounds, each array's cells are the
quiet table starting from `blankedWords`. -/
theorem loss_cells (s u : ℕ) (i : Fin 3) (a : Fin 3 → Bool) (j : Fin 3) :
    cells (withLoss ring i (burst s a) (silence u) j) =
      quietIter u (blankedWords (phase 15 s) i a) j := by
  induction u generalizing j with
  | zero =>
    simp only [quietIter, withLoss, continueRun]
    by_cases hj : j = i
    · simp [reset, blankedWords, hj, ring_init_cells]
    · simp [reset, blankedWords, hj, ring_cells]
      simp_rw [ringPrev_eq]
  | succ u ih =>
    rw [quietIter]
    have step := ring_quiet_cells (reset ring i (ring.run (s + 1) (burst s a))) j u
    unfold withLoss at ih ⊢
    rw [step]
    simp only [ih, quietOnce, ringPrev_eq]

/-- After resetting `i` and `u` further quiet rounds, every neighbouring pair separates
the histories in `C`. A single array has two cells, and three first arrivals do not fit
in one such word. -/
def PairsRefilled {T : ℕ} (i : Fin 3) (C : Set (Joint Bool 3 T)) (u : ℕ) : Prop :=
  ∀ j : Fin 3, Records (fun h => withLoss ring i h (silence u)) C {j, prev j}

/-- No single array separates the three-bit bursts after resetting `i` and waiting `u`
quiet rounds. The observation may be any one of the three arrays. -/
theorem ring_one_array_never_records (s u : ℕ) (i j : Fin 3) :
    ¬ Records (fun h => withLoss ring i h (silence u)) (Set.range (burst s)) {j} :=
  ring_single_fails s (fun h => withLoss ring i h (silence u)) j

/-- The arrival function with the three given values, one per array. -/
def arrivalBits (a0 a1 a2 : Bool) : Fin 3 → Bool
  | 0 => a0
  | 1 => a1
  | 2 => a2

/-- Every arrival function is the triple of its values. -/
theorem arrivalBits_ext (a : Fin 3 → Bool) :
    arrivalBits (a 0) (a 1) (a 2) = a := by
  funext j
  fin_cases j <;> rfl

/-- Two triples give the same arrival function exactly when each coordinate agrees. -/
theorem arrivalBits_inj (a0 a1 a2 b0 b1 b2 : Bool) :
    arrivalBits a0 a1 a2 = arrivalBits b0 b1 b2 ↔ a0 = b0 ∧ a1 = b1 ∧ a2 = b2 := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
  · rintro ⟨h0, h1, h2⟩
    funext j
    fin_cases j <;> simp [arrivalBits, h0, h1, h2]

/-- Neighbouring pairs separate the eight bursts at residue `r` after `t` quiet rounds
from the reset of `i`. This is the finite form of `PairsRefilled`. -/
def separatesProp (r : Fin 15) (t : ℕ) (i : Fin 3) : Prop :=
  ∀ j : Fin 3, ∀ a0 a1 a2 b0 b1 b2 : Bool,
    quietIter t (blankedWords r i (arrivalBits a0 a1 a2)) j =
      quietIter t (blankedWords r i (arrivalBits b0 b1 b2)) j →
    quietIter t (blankedWords r i (arrivalBits a0 a1 a2)) (ringPrev j) =
      quietIter t (blankedWords r i (arrivalBits b0 b1 b2)) (ringPrev j) →
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2

/-- `PairsRefilled` after `s` quiet rounds and `u` further quiet rounds is the finite
separation test at those two residues. -/
theorem pairs_iff_separates (i : Fin 3) (s u : ℕ) :
    PairsRefilled i (Set.range (burst s)) u ↔
      separatesProp (phase 15 s) (phase 15 u).val i := by
  constructor
  · intro hold j a0 a1 a2 b0 b1 b2 eqj eqp
    apply (arrivalBits_inj a0 a1 a2 b0 b1 b2).1
    apply burst_injective s
    apply hold j (Set.mem_range_self (arrivalBits a0 a1 a2))
      (Set.mem_range_self (arrivalBits b0 b1 b2))
    intro k hk
    apply cells_injective
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    rcases hk with rfl | rfl
    · rw [loss_cells, loss_cells, quietIter_phase u, quietIter_phase u]
      exact eqj
    · rw [loss_cells, loss_cells, quietIter_phase u, quietIter_phase u, ← ringPrev_eq]
      exact eqp
  · intro sep j h hh g hg agree
    obtain ⟨a, rfl⟩ := hh
    obtain ⟨b, rfl⟩ := hg
    refine congrArg (burst s) ?_
    rw [← arrivalBits_ext a, ← arrivalBits_ext b]
    refine (arrivalBits_inj (a 0) (a 1) (a 2) (b 0) (b 1) (b 2)).2 ?_
    refine sep j (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) ?_ ?_
    · rw [arrivalBits_ext, arrivalBits_ext, ← quietIter_phase, ← quietIter_phase,
        ← loss_cells, ← loss_cells]
      exact congrArg cells (agree j (by simp))
    · rw [arrivalBits_ext, arrivalBits_ext, ringPrev_eq, ← quietIter_phase, ← quietIter_phase,
        ← loss_cells, ← loss_cells]
      exact congrArg cells (agree (prev j) (by simp))

/-- Quiet residues modulo fifteen, after the reset, at which every neighbouring pair
separates the bursts. The entry is the pre-reset residue. An empty list means no later
quiet count works. Each listed wait repeats every fifteen rounds. -/
def ringRefillWaits (r : Fin 15) : List ℕ :=
  match r.val with
  | 1 => [4, 5, 9, 10]
  | 2 => [5, 6, 10]
  | 3 => [3, 4, 5, 9, 10, 11]
  | 4 => [5, 6, 7, 8, 9, 10]
  | 5 => [4, 5, 6, 10, 11, 12]
  | 6 => [4, 5, 10]
  | 7 => [5, 10, 11]
  | 8 => [3, 4, 5, 9, 10, 11]
  | 9 => [5, 6, 7, 8, 9, 10]
  | 10 => [4, 5, 6, 10, 11, 12]
  | 11 => [5, 9, 10]
  | 12 => [5, 6, 10, 11]
  | _ => []

/-- `ringRefill r t` when pre-reset residue `r` and post-reset residue `t` put every
neighbouring pair in a position to separate the eight bursts. -/
def ringRefill (r t : Fin 15) : Bool :=
  List.elem t.val (ringRefillWaits r)

set_option maxHeartbeats 4000000 in
/-- The separation test agrees with `ringRefill` at every residue pair and every reset index. -/
theorem separates_iff_refill (r t : Fin 15) (i : Fin 3) :
    separatesProp r t.val i ↔ ringRefill r t = true := by
  unfold separatesProp
  revert r t i
  decide

/-- For every reset index, `PairsRefilled` holds exactly at the residue pairs in `ringRefill`.
The two indices are the quiet count before the reset and the quiet count after it. -/
theorem ring_pairs_refilled_iff (i : Fin 3) (s u : ℕ) :
    PairsRefilled i (Set.range (burst s)) u ↔
      ringRefill (phase 15 s) (phase 15 u) = true := by
  rw [pairs_iff_separates]
  exact separates_iff_refill (phase 15 s) (phase 15 u) i

/-- The least post-reset quiet count in `ringRefillWaits`. Residues outside one through
twelve have an empty list, and the value is then zero. -/
def leastRingWait (r : Fin 15) : ℕ :=
  (ringRefillWaits r).head?.getD 0

/-- Every least wait is a residue below fifteen. -/
theorem leastRingWait_lt (r : Fin 15) : leastRingWait r < 15 := by
  fin_cases r <;> decide

/-- A count below the modulus is its own residue. -/
theorem phase_of_lt {u : ℕ} (hu : u < 15) : phase 15 u = ⟨u, hu⟩ := by
  apply Fin.ext
  simp [phase, Nat.mod_eq_of_lt hu]

/-- At each residue from one through twelve, `leastRingWait` is a successful wait and
every smaller wait fails. -/
theorem leastRingWait_spec (r : Fin 15) (good : 1 ≤ r.val ∧ r.val ≤ 12) :
    ringRefill r ⟨leastRingWait r, leastRingWait_lt r⟩ = true ∧
      ∀ t : Fin 15, t.val < leastRingWait r → ringRefill r t = false := by
  revert good
  fin_cases r <;> decide

/-- At a surviving residue the least successful quiet count after the reset is
`leastRingWait`, and no smaller count makes every neighbouring pair separate the bursts. -/
theorem ring_least_wait (i : Fin 3) (s : ℕ) (good : ringPhase s) :
    PairsRefilled i (Set.range (burst s)) (leastRingWait (phase 15 s)) ∧
      ∀ u, u < leastRingWait (phase 15 s) →
        ¬ PairsRefilled i (Set.range (burst s)) u := by
  obtain ⟨works, before⟩ := leastRingWait_spec (phase 15 s) good
  constructor
  · rw [ring_pairs_refilled_iff, phase_of_lt (leastRingWait_lt _)]
    exact works
  · intro u hu
    have hu15 : u < 15 := lt_trans hu (leastRingWait_lt _)
    rw [ring_pairs_refilled_iff, phase_of_lt hu15]
    simp only [before ⟨u, hu15⟩ hu, Bool.false_eq_true, not_false_eq_true]

/-- Adding fifteen leaves the residue unchanged. -/
theorem phase_add_fifteen (u : ℕ) : phase 15 (u + 15) = phase 15 u := by
  apply Fin.ext
  simp [phase]

/-- Whether every neighbouring pair separates the bursts is unchanged by adding fifteen
quiet rounds after the reset. -/
theorem ring_refill_periodic (i : Fin 3) (s u : ℕ) :
    PairsRefilled i (Set.range (burst s)) u ↔
      PairsRefilled i (Set.range (burst s)) (u + 15) := by
  rw [ring_pairs_refilled_iff, ring_pairs_refilled_iff, phase_add_fifteen]

/-- Fourteen quiet rounds after the reset are off the refill list at every pre-reset residue. -/
theorem ringRefill_fourteen (r : Fin 15) : ringRefill r 14 = false := by
  fin_cases r <;> decide

/-- Fourteen quiet rounds after the reset never make every neighbouring pair separate the bursts. -/
theorem ring_refill_fails_at_fourteen (i : Fin 3) (s : ℕ) :
    ¬ PairsRefilled i (Set.range (burst s)) 14 := by
  rw [ring_pairs_refilled_iff]
  have hph : phase 15 14 = (14 : Fin 15) := by
    apply Fin.ext
    simp [phase]
  simp [hph, ringRefill_fourteen]

/-- The least wait, and that wait plus any number of later periods of fifteen, all succeed
at a surviving residue. -/
theorem ring_refill_returns (i : Fin 3) (s : ℕ) (good : ringPhase s) (n : ℕ) :
    PairsRefilled i (Set.range (burst s)) (leastRingWait (phase 15 s) + 15 * n) := by
  induction n with
  | zero => simpa using (ring_least_wait i s good).1
  | succ n ih =>
    have hper := (ring_refill_periodic i s (leastRingWait (phase 15 s) + 15 * n)).1 ih
    simpa [Nat.mul_succ, Nat.add_assoc] using hper

/-- Fourteen plus any number of periods of fifteen fails at every pre-reset count. -/
theorem ring_refill_misses (i : Fin 3) (s n : ℕ) :
    ¬ PairsRefilled i (Set.range (burst s)) (14 + 15 * n) := by
  induction n with
  | zero => simpa using ring_refill_fails_at_fourteen i s
  | succ n ih =>
    intro h
    apply ih
    have hper := (ring_refill_periodic i s (14 + 15 * n)).2
    exact hper (by simpa [Nat.mul_succ, Nat.add_assoc] using h)

/-- Residues 0, 13 and 14 are absent from the refill list at every later residue. -/
theorem ringRefill_outside (r t : Fin 15) (bad : r = 0 ∨ r = 13 ∨ r = 14) :
    ringRefill r t = false := by
  revert r t bad
  decide

/-- If the pre-reset residue is outside one through twelve, no later quiet count makes
every neighbouring pair separate the bursts. The post-reset word is then already blind
to one first arrival, and quiet rounds do not create that arrival. -/
theorem ring_bad_residue_never_refills (i : Fin 3) (s u : ℕ) (bad : ¬ ringPhase s) :
    ¬ PairsRefilled i (Set.range (burst s)) u := by
  rw [ring_pairs_refilled_iff]
  simp [ringRefill_outside _ _ (not_ringPhase_residues s bad)]

/-- No threshold makes all later quiet counts successful, for any pre-reset count. -/
theorem ring_refill_not_tail (i : Fin 3) (s bound : ℕ) :
    ¬ ∀ u, bound ≤ u → PairsRefilled i (Set.range (burst s)) u := by
  intro h
  exact ring_refill_misses i s bound (h _ (by omega))

/-- Resetting two distinct arrays leaves one array of two cells. The three first arrivals
are then unrecoverable at every quiet count `s` and every continuation of any length. -/
theorem ring_two_loss_never (u s : ℕ) (i k : Fin 3) (hik : i ≠ k) (g : Joint Bool 3 u) :
    ¬ Set.InjOn (fun h =>
        continueRun ring u g (reset ring k (reset ring i (ring.run (s + 1) h))))
      (Set.range (burst s)) := by
  intro inj
  have remaining : ∀ i k : Fin 3, i ≠ k →
      ∃ j : Fin 3, ∀ t, t ≠ i → t ≠ k → t = j := by decide
  obtain ⟨j, hj⟩ := remaining i k hik
  apply ring_single_fails s (ring.run (s + 1)) j
  intro h hh b hb agree
  apply inj hh hb
  apply congrArg (continueRun ring u g)
  funext t
  by_cases tk : t = k
  · simp [reset, tk]
  by_cases ti : t = i
  · simp [reset, ti]
  simp only [reset, tk, ti, ↓reduceIte]
  exact agree t (hj t ti tk)

/-- One loss in the wired pair is survived at exactly three of the six quiet residues. -/
theorem crossed_loss_residue_iff (u : ℕ) (s : ℕ) (i : Fin 2) (k : Joint Bool 2 u) :
    Set.InjOn (fun h => withLoss crossed i h k) (Set.range (burst s)) ↔
      phase 6 s = 1 ∨ phase 6 s = 2 ∨ phase 6 s = 3 := by
  rw [crossed_survives_iff]
  simp [jointPhase, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- The number of residues `r < 6` at which one loss in the wired pair is survived is 3. -/
theorem crossed_loss_residue_count :
    (Finset.univ.filter fun r : Fin 6 => r = 1 ∨ r = 2 ∨ r = 3).card = 3 := by
  decide

/-- One loss in the ring is survived at exactly the residues from 1 through 12. -/
theorem ring_loss_residue_iff (u : ℕ) (s : ℕ) (i : Fin 3) (k : Joint Bool 3 u) :
    Set.InjOn (fun h => withLoss ring i h k) (Set.range (burst s)) ↔
      1 ≤ (phase 15 s).val ∧ (phase 15 s).val ≤ 12 :=
  ring_one_loss_survives_iff u s i k

/-- The number of residues `r < 15` at which one loss in the ring is survived is 12. -/
theorem ring_loss_residue_count :
    (Finset.univ.filter fun r : Fin 15 => 1 ≤ r.val ∧ r.val ≤ 12).card = 12 := by
  decide

/-- The number of residue pairs below fifteen at which every neighbouring pair is refilled
is 56. `ring_pairs_refilled_iff` identifies each such pair with the pre-reset residue and
the post-reset residue. -/
theorem ring_refill_residue_count :
    (Finset.univ.filter fun p : Fin 15 × Fin 15 => ringRefill p.1 p.2 = true).card = 56 := by
  decide

end Unification.ArrayRingLoss
