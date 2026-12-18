import Unification.ArrayCouple

/-!
# A joint record across one external reset

Index zero is the newest round. In the binary examples the first round carries
one bit per array, then `s` quiet rounds precede the reset and `u` rounds follow it.
A record distinguishes histories within the specified class.
-/

namespace Unification.ArrayPersist

open ArrayCouple ArrayCouple.CoupledLaw ArrayExchange

variable {Cell K : Type*} {M N T u : ℕ} (L : CoupledLaw Cell K M N)

/-- The external event returns just array `i` to its initial word. It takes no law round. -/
def reset (i : Fin M) (x : State Cell M N) : State Cell M N :=
  fun j => if j = i then L.init i else x j

/-- With two distinct cell values the event identifies distinct states, at any round count. -/
theorem reset_not_injective [Nontrivial Cell] (i : Fin M) :
    ¬ Function.Injective (reset L i) := by
  obtain ⟨a,b,ne⟩ := exists_pair_ne Cell
  intro inj
  let x (c : Cell) : State Cell M N := fun j _ => if j = i then c else a
  have e : reset L i (x a) = reset L i (x b) := by
    funext j
    by_cases h : j = i <;> simp [reset, x, h]
  exact ne (by simpa [x] using congrFun (congrFun (inj e) i) L.port)

/-- A fixed continuation of `u` rounds acts on arbitrary joint states by a permutation. -/
def continueRun : (u : ℕ) → Joint K M u → Equiv.Perm (State Cell M N)
  | 0, _ => Equiv.refl _
  | t+1, h => (continueRun t (Fin.tail h)).trans (L.round (h 0))

/-- Run `T` rounds, reset array `i`, then run the supplied `u` rounds. -/
def withLoss (i : Fin M) (h : Joint K M T) (k : Joint K M u) :=
  continueRun L u k (reset L i (L.run T h))

/-- Equal known arrivals for `u` further rounds preserve exactly the collisions at the
reset after `T` rounds. This includes zero further rounds. -/
theorem withLoss_eq_iff (i : Fin M) (h g : Joint K M T) (k : Joint K M u) :
    withLoss L i h k = withLoss L i g k ↔
      reset L i (L.run T h) = reset L i (L.run T g) :=
  (continueRun L u k).injective.eq_iff

/-- For a state map `f`, observations on `S` distinguish inputs in `C`. Counts are
supplied by the map, and no assumption is made outside the class. -/
def Records {α : Type*} (f : α → State Cell M N) (C : Set α) (S : Set (Fin M)) : Prop :=
  ∀ ⦃a⦄, a ∈ C → ∀ ⦃b⦄, b ∈ C → (∀ j ∈ S, f a j = f b j) → a = b

/-- Arrays in `S` distinguish histories in `C` after `T` rounds from the initial state. -/
def Holds (T : ℕ) (C : Set (Joint K M T)) (S : Set (Fin M)) : Prop :=
  Records (L.run T) C S

/-- At fixed count `T` and class `C`, adding observations preserves recovery. -/
theorem holds_mono (C : Set (Joint K M T)) : Monotone (Holds L T C) :=
  fun _ _ sub h _ ha _ hb e => h ha hb fun j hj => e j (sub hj)

/-- If the class contains a distinct pair differing only at `i` (for example two
kinds there), recovery after `T` rounds requires an observer within `T` wires. -/
theorem holds_requires_reach (i : Fin M) {C : Set (Joint K M T)} {S : Set (Fin M)}
    (holds : Holds L T C S) {h g : Joint K M T} (hh : h ∈ C) (hg : g ∈ C)
    (ne : h ≠ g) (agree : ∀ t j, j ≠ i → h t j = g t j) :
    ∃ j ∈ S, j ∈ reach L.sends i T := by
  by_contra! far
  exact ne (holds hh hg fun j hj => (all_wires L i j h g agree (far j hj)).1)

/-- Recovery from the joint state after `T` rounds, one reset and `u` known rounds
is equivalent to recovery from all surviving arrays immediately before the event. -/
theorem survives_iff (i : Fin M) (C : Set (Joint K M T)) (k : Joint K M u) :
    Set.InjOn (fun h => withLoss L i h k) C ↔ Holds L T C {j | j ≠ i} := by
  constructor
  · intro inj h hh g hg e
    apply inj hh hg
    apply (withLoss_eq_iff L i h g k).2
    funext j
    by_cases hj : j = i
    · simp [reset, hj]
    · simp [reset, hj, e j hj]
  · intro holds h hh g hg e
    apply holds hh hg
    intro j hj
    have ne : j ≠ i := hj
    simpa [reset, ne] using congrFun ((withLoss_eq_iff L i h g k).1 e) j

/-- The oldest round carries `a`, followed by `s` rounds of false arrivals. -/
def burst (s : ℕ) (a : Fin M → Bool) : Joint Bool M (s+1) :=
  fun t j => if t.val = s then a j else false

/-- The first arrivals can be read at the oldest index for every quiet count `s`. -/
theorem burst_injective (s : ℕ) : Function.Injective (burst (M := M) s) := by
  intro a b e
  funext j
  simpa [burst] using congrFun (congrFun e (Fin.last s)) j

/-- The two coordinates of a binary word in port, read order, at any count. -/
def cells (x : Fin 2 → Bool) := (x 0, x 1)

/-- Both coordinates together identify a word at any count. -/
theorem cells_injective : Function.Injective cells := by
  intro x y e
  funext p
  fin_cases p
  · exact congrArg Prod.fst e
  · exact congrArg Prod.snd e

/-- A quiet round brings a local read bit and the supplier's parity to each array. -/
theorem quiet_step (d : Equiv.Perm (Fin M)) (x : State Bool M 2) (j : Fin M) :
    cells ((pair d).round (fun _ => false) x j) =
      ((cells (x j)).2, (cells (x (d.symm j))).1 ^^ (cells (x (d.symm j))).2) := by
  have kick : ∀ a b : Bool, bitKick (b ^^ false) a = (a ^^ b) := by decide
  exact Prod.ext rfl (kick _ _)

/-- Dropping the latest quiet round leaves the burst with `s` quiet rounds. -/
theorem burst_step (A : CoupledLaw Bool Bool M 2) (s : ℕ) (a : Fin M → Bool) :
    A.run (s+2) (burst (s+1) a) =
      A.round (fun _ => false) (A.run (s+1) (burst s a)) := by
  have tail : Fin.tail (burst (s+1) a) = burst s a := by
    funext t j
    simp [Fin.tail, burst]
  rw [run, tail, show burst (s+1) a 0 = fun _ => false by funext j; simp [burst]]

/-- The two possible initial arrivals at a supplier give the read bit after one round. -/
theorem burst_first (d : Equiv.Perm (Fin M)) (a : Fin M → Bool) (j : Fin M) :
    cells ((pair d).run 1 (burst 0 a) j) = (false, a (d.symm j)) := by
  have write : ∀ b : Bool, bitKick (false ^^ b) false = b := by decide
  exact Prod.ext rfl (write _)

/-- The residue of the quiet count `s` modulo a positive period `n`. -/
def phase (n : ℕ) [NeZero n] (s : ℕ) : Fin n := ⟨s % n, Nat.mod_lt _ (NeZero.pos n)⟩

/-- One further quiet round increments the residue, including wraparound. -/
theorem phase_succ (n : ℕ) [NeZero n] (s : ℕ) :
    phase n (s+1) = phase n s + 1 := by
  apply Fin.ext
  simp [phase, Fin.val_add, Nat.add_mod]

/-- Candidate word at quiet count modulo six for own arrival `a` and neighbour `b`. -/
def crossedWord (r : Fin 6) (a b : Bool) : Bool × Bool :=
  match r.val with
  | 0 => (false,b)
  | 1 => (b,a)
  | 2 => (a,a ^^ b)
  | 3 => (a ^^ b,a)
  | 4 => (a,a)
  | _ => (a,false)

/-- The crossed run follows the six words after one informative and `s` quiet rounds. -/
theorem crossed_cells (s : ℕ) (a : Fin 2 → Bool) (j : Fin 2) :
    cells (crossed.run (s+1) (burst s a) j) =
      crossedWord (phase 6 s) (a j) (a (swapTwo.symm j)) := by
  induction s generalizing j with
  | zero => exact burst_first swapTwo a j
  | succ s ih =>
    have step : ∀ (r : Fin 6) (x y : Bool),
        ((crossedWord r x y).2, (crossedWord r y x).1 ^^ (crossedWord r y x).2) =
          crossedWord (r+1) x y := by decide
    unfold crossed at *
    rw [burst_step, quiet_step swapTwo, ih, ih, phase_succ,
      show swapTwo.symm (swapTwo.symm j) = j by fin_cases j <;> rfl]
    exact step _ _ _

/-- With separate wires the same table uses the local bit twice at every quiet count. -/
theorem apart_cells (s : ℕ) (a : Fin 2 → Bool) (j : Fin 2) :
    cells (apart.run (s+1) (burst s a) j) = crossedWord (phase 6 s) (a j) (a j) := by
  induction s with
  | zero => exact burst_first (Equiv.refl _) a j
  | succ s ih =>
    have step : ∀ (r : Fin 6) (x : Bool),
        ((crossedWord r x x).2, (crossedWord r x x).1 ^^ (crossedWord r x x).2) =
          crossedWord (r+1) x x := by decide
    unfold apart at *
    rw [burst_step, quiet_step, Equiv.refl_symm, Equiv.refl_apply, ih, phase_succ]
    exact step _ _

/-- In the separate pair equality of words is exactly equality of own first arrivals
after any count `s` of quiet rounds. -/
theorem apart_word_eq (s : ℕ) (a b : Fin 2 → Bool) (j : Fin 2) :
    apart.run (s+1) (burst s a) j = apart.run (s+1) (burst s b) j ↔ a j = b j := by
  rw [← cells_injective.eq_iff, apart_cells, apart_cells]
  exact (show ∀ (r : Fin 6) (x y : Bool),
    crossedWord r x x = crossedWord r y y ↔ x = y by decide) _ _ _

/-- The quiet counts at which both arrivals can be distinguished in the six-word table. -/
def jointPhase (s : ℕ) : Prop := phase 6 s ∈ ({1,2,3} : Set (Fin 6))

/-- At each quiet count the crossed word tests equality of the other bit at zero,
both bits at residues one to three, and the local bit at four and five. -/
theorem crossed_word_eq (s : ℕ) (a b : Fin 2 → Bool) (j : Fin 2) :
    crossed.run (s+1) (burst s a) j = crossed.run (s+1) (burst s b) j ↔
      (if phase 6 s = 0 then a (swapTwo.symm j) = b (swapTwo.symm j)
       else if phase 6 s ∈ ({1,2,3} : Set (Fin 6)) then
         a j = b j ∧ a (swapTwo.symm j) = b (swapTwo.symm j) else a j = b j) := by
  rw [← cells_injective.eq_iff, crossed_cells, crossed_cells]
  exact (show ∀ (r : Fin 6) (x y z w : Bool),
    crossedWord r x y = crossedWord r z w ↔
      (if r = 0 then y = w else if r ∈ ({1,2,3} : Set (Fin 6)) then
        x = z ∧ y = w else x = z) by decide) _ _ _ _ _

/-- A singleton cannot distinguish bursts if changing just bit `i` never changes
its word after `s` quiet rounds. -/
theorem missing_bit (A : CoupledLaw Bool Bool M 2) (s : ℕ) (i j : Fin M)
    (blind : ∀ a b : Fin M → Bool, (∀ k, k ≠ i → a k = b k) →
      A.run (s+1) (burst s a) j = A.run (s+1) (burst s b) j) :
    ¬ Holds A (s+1) (Set.range (burst s)) {j} := by
  intro holds
  let a : Fin M → Bool := fun _ => false
  let b : Fin M → Bool := fun k => decide (k = i)
  have e := holds (Set.mem_range_self a) (Set.mem_range_self b) (by
    rintro _ rfl
    exact blind a b fun k hk => by simp [a, b, hk])
  simpa [a, b] using congrFun (burst_injective s e) i

/-- No single separate array distinguishes the bursts at any quiet count `s`. -/
theorem apart_never_holds (s : ℕ) (j : Fin 2) :
    ¬ Holds apart (s+1) (Set.range (burst s)) {j} :=
  missing_bit apart s (swapTwo.symm j) j fun a b agree =>
    (apart_word_eq s a b j).2 (agree j (by fin_cases j <;> decide))

/-- A crossed singleton distinguishes bursts at exactly residues one to three
of the quiet count `s`. -/
theorem crossed_holds_iff (s : ℕ) (j : Fin 2) :
    Holds crossed (s+1) (Set.range (burst s)) {j} ↔ jointPhase s := by
  unfold jointPhase
  constructor
  · intro holds
    by_contra out
    by_cases zero : phase 6 s = 0
    · refine missing_bit crossed s j j ?_ holds
      intro a b agree
      rw [crossed_word_eq, ite_eq_left zero]
      exact agree _ (by fin_cases j <;> decide)
    · refine missing_bit crossed s (swapTwo.symm j) j ?_ holds
      intro a b agree
      rw [crossed_word_eq, ite_eq_right zero, ite_eq_right out]
      exact agree _ (by fin_cases j <;> decide)
  · rintro good _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ e
    have nz : phase 6 s ≠ 0 := by intro h; simp [h] at good
    have eq := (crossed_word_eq s a b j).1 (e j rfl)
    rw [ite_eq_right nz, ite_eq_left good] at eq
    apply congrArg (burst s)
    funext k
    rcases (show k = j ∨ k = swapTwo.symm j by fin_cases k <;> fin_cases j <;> decide) with rfl | rfl
    · exact eq.1
    · exact eq.2

/-- In a pair the survivor set is a singleton, independently of the round count. -/
theorem survivor_set (i : Fin 2) : {j | j ≠ i} = {swapTwo.symm i} := by
  ext j
  fin_cases i <;> fin_cases j <;> decide

/-- After a crossed reset the joint state distinguishes bursts exactly for quiet
counts `s` congruent to one, two or three modulo six, for any `u` known rounds. -/
theorem crossed_survives_iff (s : ℕ) (i : Fin 2) (k : Joint Bool 2 u) :
    Set.InjOn (fun h => withLoss crossed i h k) (Set.range (burst s)) ↔ jointPhase s := by
  rw [survives_iff, survivor_set, crossed_holds_iff]

/-- With separate wiring no reset after `s` quiet rounds leaves the joint burst
recoverable, even with all `u` later arrivals known. -/
theorem apart_never_survives (s : ℕ) (i : Fin 2) (k : Joint Bool 2 u) :
    ¬ Set.InjOn (fun h => withLoss apart i h k) (Set.range (burst s)) := by
  rw [survives_iff, survivor_set]
  exact apart_never_holds _ _

/-- With separate wiring after any quiet count `s`, the post-reset state for
any common `u` rounds depends exactly on the survivor's first bit. -/
theorem apart_reset_loses_own_arrival (s : ℕ) (i : Fin 2) (k : Joint Bool 2 u)
    (a b : Fin 2 → Bool) :
    withLoss apart i (burst s a) k = withLoss apart i (burst s b) k ↔
      a (swapTwo.symm i) = b (swapTwo.symm i) := by
  rw [withLoss_eq_iff]
  constructor
  · intro e
    have ne : swapTwo.symm i ≠ i := by fin_cases i <;> decide
    simpa [reset, ne, apart_word_eq] using congrFun e (swapTwo.symm i)
  · intro eq
    funext j
    by_cases h : j = i
    · simp [reset, h]
    · have hj : j = swapTwo.symm i := by fin_cases i <;> fin_cases j <;> first | rfl | contradiction
      simp only [reset, h, ↓reduceIte, apart_word_eq]
      exact hj.symm ▸ eq

/-- At quiet residues four and five a crossed reset discards exactly the reset
array's bit for every common continuation of `u` rounds. -/
theorem crossed_reset_loses_own_arrival (s : ℕ) (late : phase 6 s = 4 ∨ phase 6 s = 5)
    (i : Fin 2) (k : Joint Bool 2 u) (a b : Fin 2 → Bool) :
    withLoss crossed i (burst s a) k = withLoss crossed i (burst s b) k ↔
      a (swapTwo.symm i) = b (swapTwo.symm i) := by
  rw [← apart_reset_loses_own_arrival s i k, withLoss_eq_iff, withLoss_eq_iff,
    funext_iff, funext_iff]
  apply forall_congr'
  intro j
  by_cases h : j = i
  · simp [reset, h]
  · rcases late with e | e <;> simp [reset, h, crossed_word_eq, apart_word_eq, e]

/-- All arrivals in the next `u` rounds are false. -/
def silence (u : ℕ) : Joint Bool M u := fun _ _ => false

/-- In the crossed pair one quiet round after `u` quiet rounds reads two current words. -/
theorem crossed_quiet_step (x : State Bool 2 2) (j : Fin 2) (u : ℕ) :
    cells (continueRun crossed (u+1) (silence (u+1)) x j) =
      let y := continueRun crossed u (silence u) x
      ((cells (y j)).2, (cells (y (swapTwo.symm j))).1 ^^ (cells (y (swapTwo.symm j))).2) :=
  quiet_step swapTwo _ _

/-- For any state before the crossed reset, three quiet rounds turn the surviving
word `(p,r)` into `(r,p+r)` at the reset array and `(p+r,p)` at the other. -/
theorem refill_cells (i j : Fin 2) (x : State Bool 2 2) :
    cells (continueRun crossed 3 (silence 3) (reset crossed i x) j) =
      let w := cells (x (swapTwo.symm i))
      if j = i then (w.2,w.1 ^^ w.2) else (w.1 ^^ w.2,w.1) := by
  have back (k : Fin 2) : swapTwo.symm (swapTwo.symm k) = k := by fin_cases k <;> rfl
  have other : swapTwo.symm i ≠ i := by fin_cases i <;> decide
  have start (k : Fin 2) :
      cells (continueRun crossed 0 (silence 0) (reset crossed i x) k) =
      if k = i then (false,false) else cells (x k) := by
    change cells (reset crossed i x k) = _
    by_cases e : k = i
    · rw [reset, ite_eq_left e, ite_eq_left e]; rfl
    · rw [reset, ite_eq_right e, ite_eq_right e]
  rcases (show j = i ∨ j = swapTwo.symm i by fin_cases j <;> fin_cases i <;> decide) with rfl | rfl
  · simp [crossed_quiet_step, start, back, show swapTwo.symm j ≠ j from other]
  · simp [crossed_quiet_step, start, back, other]

/-- After two total rounds with just the first informative, resetting `i` and
waiting three quiet rounds gives the displayed two words in the original bits. -/
theorem refill_after_one (i : Fin 2) (a : Fin 2 → Bool) :
    let y := withLoss crossed i (burst 1 a) (silence 3)
    let b := a (swapTwo.symm i)
    cells (y i) = (b,a i ^^ b) ∧ cells (y (swapTwo.symm i)) = (a i ^^ b,a i) := by
  have back : swapTwo.symm (swapTwo.symm i) = i := by fin_cases i <;> rfl
  have ne : swapTwo.symm i ≠ i := by fin_cases i <;> decide
  simp only [withLoss, refill_cells, crossed_cells, back, ne, ↓reduceIte]
  exact ⟨rfl,rfl⟩

/-- Each singleton distinguishes the permitted histories after a reset of `i` and
`u` further quiet rounds. The history length `T` counts all pre-reset rounds. -/
def Refilled (A : CoupledLaw Bool Bool M 2) (i : Fin M) (C : Set (Joint Bool M T))
    (u : ℕ) : Prop :=
  ∀ j, Records (fun h => withLoss A i h (silence u)) C {j}

/-- A singleton that distinguishes histories after the loss also gives joint
recovery after the same `u` rounds, with no restriction on the class. -/
theorem refilled_inj (A : CoupledLaw Bool Bool M 2) (i : Fin M)
    (C : Set (Joint Bool M T)) (u : ℕ) (h : Refilled A i C u) :
    Set.InjOn (fun g => withLoss A i g (silence u)) C :=
  fun _ ha _ hb e => h i ha hb fun j _ => congrFun e j

/-- For the crossed pair, three quiet rounds refill both singletons exactly when
the survivor held the burst after `s` quiet rounds. The same rounds do it without
any assumed copying process. This covers no errors, additional losses, other
post-reset arrivals or other laws. -/
theorem crossed_refill_iff (s : ℕ) (i : Fin 2) :
    Refilled crossed i (Set.range (burst s)) 3 ↔ jointPhase s := by
  constructor
  · exact fun h => (crossed_survives_iff s i (silence 3)).1 (refilled_inj _ _ _ _ h)
  · intro good j h hh g hg e
    apply (crossed_holds_iff s (swapTwo.symm i)).2 good hh hg
    rintro _ rfl
    have eq := congrArg cells (e j rfl)
    unfold withLoss at eq
    rw [refill_cells, refill_cells] at eq
    apply cells_injective
    have decode : ∀ p q : Bool × Bool,
        ((p.2,p.1 ^^ p.2) = (q.2,q.1 ^^ q.2) ∨
         (p.1 ^^ p.2,p.1) = (q.1 ^^ q.2,q.1)) → p = q := by decide
    apply decode
    by_cases same : j = i
    · left; simpa only [same, ↓reduceIte] using eq
    · right; simpa only [same, ↓reduceIte] using eq

/-- Separate arrays fail the same refill test for every count `s` before reset
and every count `u` of subsequent quiet rounds. -/
theorem apart_never_refills (s : ℕ) (i : Fin 2) (u : ℕ) :
    ¬ Refilled apart i (Set.range (burst s)) u :=
  fun h => apart_never_survives s i (silence u) (refilled_inj _ _ _ _ h)

open Landauer ArrayCopy CodesFromCollisions

/-- Charge the isolated array register only, with its entire uncertainty given by
`proc.initial` and no side information from other arrays. Assume a single bath,
the process second law and a point mass at the reset word after `T` run rounds. -/
theorem reset_heat (A : CoupledLaw Bool K M N) (i : Fin M) (h : Joint K M T)
    {bath : ThermalBath} (proc : ThermodynamicProcess (Ω := Fin N → Bool) bath)
    (final : proc.final = ProbDist.pointMass (reset A i (A.run T h) i)) :
    bath.kT * shannonEntropy proc.initial ≤ proc.heat :=
  erasure_to_pointMass_heat_ge proc _ final

/-- Compare two isolated processes at one bath after `T` run rounds. Erasure assumes
`N` independent fair bits without side information. Outside restoration assumes a
specified pre-reset word with independent errors of probability `e`, then that
exact word. The budget parameter is `σ`. Neither input distribution follows from
the run, and the ledger does not identify the two processes. -/
theorem reset_and_restoration_bounds (A : CoupledLaw Bool K M N) (i : Fin M)
    (h : Joint K M T) {bath : ThermalBath}
    (erase restore : ThermodynamicProcess (Ω := Fin N → Bool) bath)
    (unknown : erase.initial = ProbDist.uniformBits N)
    (blanked : erase.final = ProbDist.pointMass (reset A i (A.run T h) i))
    (e σ : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (target : Restores (A.run T h i) he0 he1 restore) :
    (N : ℝ) * (bath.kT * Real.log 2) ≤ erase.heat ∧
    bath.kT * Real.log 2 * (N * binEntropyBits e) ≤ restore.heat ∧
    (Maintainable bath σ he0 he1 (A.run T h i) ↔ N * binEntropyBits e ≤ Real.logb 2 σ) :=
  ⟨landauer_m_bit_erasure N _ erase unknown blanked,
    (array_copy_cost _ he0 he1 restore target).1, maintainable_iff _ _ _ _ _⟩

/-- The supplier in the three-array ring, independent of the round count. -/
def prev (j : Fin 3) := (finRotate 3).symm j

/-- Three supplier steps return to the start. These steps count wires. -/
theorem prev_three (j : Fin 3) : prev (prev (prev j)) = j := by fin_cases j <;> rfl

/-- Any index is the starting array or one of its first two suppliers. -/
theorem ring_cases (i j : Fin 3) : i = j ∨ i = prev j ∨ i = prev (prev j) := by
  fin_cases i <;> fin_cases j <;> decide

/-- The ring word indexed by the quiet count modulo fifteen. Inputs are the local
bit `a`, the supplier's bit `b` and its supplier's bit `c`. -/
def ringWord (r : Fin 15) (a b c : Bool) : Bool × Bool :=
  match r.val with
  | 0 => (false,b)
  | 1 => (b,c)
  | 2 => (c,a ^^ c)
  | 3 => (a ^^ c,b)
  | 4 => (b,a ^^ b ^^ c)
  | 5 => (a ^^ b ^^ c,a ^^ b)
  | 6 => (a ^^ b,a)
  | 7 => (a,c)
  | 8 => (c,a ^^ b)
  | 9 => (a ^^ b,a ^^ b ^^ c)
  | 10 => (a ^^ b ^^ c,a)
  | 11 => (a,a ^^ c)
  | 12 => (a ^^ c,a)
  | 13 => (a,a)
  | _ => (a,false)

/-- The three-array run reads the periodic table after one informative round
and any count `s` of quiet rounds. -/
theorem ring_cells (s : ℕ) (a : Fin 3 → Bool) (j : Fin 3) :
    cells (ring.run (s+1) (burst s a) j) =
      ringWord (phase 15 s) (a j) (a (prev j)) (a (prev (prev j))) := by
  induction s generalizing j with
  | zero => exact burst_first (finRotate 3) a j
  | succ s ih =>
    have step : ∀ (r : Fin 15) (x y z : Bool),
        ((ringWord r x y z).2, (ringWord r y z x).1 ^^ (ringWord r y z x).2) =
          ringWord (r+1) x y z := by decide
    have q (x : State Bool 3 2) : cells (ring.round (fun _ => false) x j) =
        ((cells (x j)).2, (cells (x (prev j))).1 ^^ (cells (x (prev j))).2) :=
      quiet_step (finRotate 3) x j
    rw [burst_step, q, ih, ih, prev_three, phase_succ]
    exact step _ _ _ _

/-- Quiet counts with residues one through twelve modulo fifteen. -/
def ringPhase (s : ℕ) : Prop := 1 ≤ (phase 15 s).val ∧ (phase 15 s).val ≤ 12

/-- At residues one through twelve two consecutive words distinguish all three
inputs. The finite index is the quiet count modulo fifteen. -/
theorem ring_pair_decode (r : Fin 15) (good : 1 ≤ r.val ∧ r.val ≤ 12) :
    ∀ a b c d e f : Bool, ringWord r a b c = ringWord r d e f →
      ringWord r b c a = ringWord r e f d → a = d ∧ b = e ∧ c = f := by
  fin_cases r <;> first | decide | contradiction

/-- The joint state of a wired binary pair law on any number of arrays distinguishes
bursts after every quiet count `s`. -/
theorem all_hold (d : Equiv.Perm (Fin M)) (s : ℕ) :
    Holds (pair d) (s+1) (Set.range (burst s)) Set.univ := by
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ e
  have eq := funext fun j => e j (Set.mem_univ j)
  have first : (pair d).run 1 (burst 0 a) = (pair d).run 1 (burst 0 b) := by
    clear e
    induction s with
    | zero => exact eq
    | succ s ih =>
      rw [burst_step, burst_step] at eq
      exact ih (((pair d).round _).injective eq)
  apply congrArg (burst s)
  funext j
  have h := congrArg cells (congrFun first (d j))
  simpa only [burst_first, Equiv.symm_apply_apply, Prod.mk.injEq, true_and] using h

/-- Two consecutive observers in the ring suffice at quiet residues one to twelve. -/
theorem ring_pair_holds (s : ℕ) (good : ringPhase s) (j : Fin 3) :
    Holds ring (s+1) (Set.range (burst s)) {j, prev j} := by
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ e
  have h := congrArg cells (e j (by simp))
  have k := congrArg cells (e (prev j) (by simp))
  rw [ring_cells, ring_cells] at h
  rw [ring_cells, ring_cells, prev_three] at k
  obtain ⟨x,y,z⟩ := ring_pair_decode _ good _ _ _ _ _ _ h k
  apply congrArg (burst s)
  funext i
  rcases ring_cases i j with rfl | rfl | rfl
  · exact x
  · exact y
  · exact z

/-- Outside quiet residues one to twelve a pair misses one input bit. -/
theorem ring_pair_fails (s : ℕ) (bad : ¬ ringPhase s) (j : Fin 3) :
    ¬ Holds ring (s+1) (Set.range (burst s)) {j, prev j} := by
  let a : Fin 3 → Bool := fun _ => false
  let b : Fin 3 → Bool := fun k => if phase 15 s = 0 then decide (k = j)
    else decide (k = prev (prev j))
  have ne : a ≠ b := by
    intro eq
    by_cases zero : phase 15 s = 0
    · simpa [a,b,zero] using congrFun eq j
    · simpa [a,b,zero] using congrFun eq (prev (prev j))
  intro holds
  apply ne
  apply burst_injective s
  apply holds (Set.mem_range_self a) (Set.mem_range_self b)
  intro k hk
  apply cells_injective
  rw [ring_cells, ring_cells]
  have miss : ∀ (r : Fin 15) (j k : Fin 3), ¬ (1 ≤ r.val ∧ r.val ≤ 12) →
      k ∈ ({j, prev j} : Set (Fin 3)) →
      let v := fun t => if r = 0 then decide (t = j) else decide (t = prev (prev j))
      ringWord r false false false = ringWord r (v k) (v (prev k)) (v (prev (prev k))) := by
    decide
  exact miss _ _ _ bad hk

/-- No single two-cell word can distinguish three-bit bursts at any quiet count,
even for an arbitrary subsequent state map. -/
theorem ring_single_fails (s : ℕ) (f : Joint Bool 3 (s+1) → State Bool 3 2) (j : Fin 3) :
    ¬ Records f (Set.range (burst s)) {j} := by
  intro holds
  have inj : Function.Injective (fun a => f (burst s a) j) := by
    intro a b eq
    apply burst_injective s
    apply holds (Set.mem_range_self a) (Set.mem_range_self b)
    rintro _ rfl
    exact eq
  have bound := Fintype.card_le_of_injective _ inj
  norm_num [Fintype.card_fun] at bound
