import Unification.ArrayPersist

/-!
# Proposals and records after one loss

The two-cell binary arrays, the law `pair`, the rule accepting just cyclic
proposals and the choice of payoff are inputs. We count quiet rounds after
one informative round and allow one loss. Thirty is a common period for the
tables of lengths one through three only. We evaluate payoffs only for those
lengths and say nothing yet about which couplings are stable.
-/

namespace Unification.ArrayCompete

open ArrayCouple ArrayPersist Function Equiv.Perm

variable {M : ℕ}

noncomputable section

/-- Accept a proposal exactly on a cycle, meaning a return by a positive iterate.
The cyclic restriction is bijective and the complement is fixed. -/
def coupling (σ : Fin M → Fin M) : Equiv.Perm (Fin M) := by
  classical
  refine Equiv.ofBijective (fun i => if i ∈ periodicPts σ then σ i else i)
    (Finite.injective_iff_bijective.mp ?_)
  intro i j e
  have h := bijOn_periodicPts σ
  dsimp only at e
  split_ifs at e with a b b
  · exact h.injOn a b e
  · exact (b (e ▸ h.mapsTo a)).elim
  · exact (a (e.symm ▸ h.mapsTo b)).elim
  · exact e

/-- An array with a positive return sends to its proposed destination. -/
theorem accepts {σ : Fin M → Fin M} {i : Fin M} (h : i ∈ periodicPts σ) :
    coupling σ i = σ i := by classical exact ite_eq_left h

/-- An array without a positive return keeps its port. -/
theorem rejects {σ : Fin M → Fin M} {i : Fin M} (h : i ∉ periodicPts σ) :
    coupling σ i = i := by classical exact ite_eq_right h

/-- Every proposal of a permutation is accepted. -/
theorem coupling_perm (d : Equiv.Perm (Fin M)) : coupling d = d :=
  Equiv.ext fun i => accepts (d.injective.mem_periodicPts i)

/-- Mutual proposals between different arrays exchange them. -/
theorem mutual_proposals {σ : Fin M → Fin M} {i j : Fin M} (ne : i ≠ j)
    (a : σ i = j) (b : σ j = i) :
    coupling σ i = j ∧ coupling σ j = i ∧ coupling σ i ≠ i := by
  have x : coupling σ i = j :=
    (accepts (mk_mem_periodicPts (by decide : 0 < 2)
      (show IsPeriodicPt σ 2 i from (congrArg σ a).trans b))).trans a
  exact ⟨x, (accepts (mk_mem_periodicPts (by decide : 0 < 2)
    (show IsPeriodicPt σ 2 j from (congrArg σ b).trans a))).trans b, x.symm ▸ ne.symm⟩

/-- Renaming both ends of every proposal conjugates the accepted permutation. -/
theorem coupling_relabel (σ : Fin M → Fin M) (π : Equiv.Perm (Fin M)) :
    coupling (π ∘ σ ∘ π.symm) = π.symm.trans ((coupling σ).trans π) := by
  let τ := π ∘ σ ∘ π.symm
  have f : Semiconj π σ τ := fun i => by simp [τ]
  have g : Semiconj π.symm τ σ := fun i => by simp [τ]
  apply Equiv.ext
  intro i
  change coupling τ i = π (coupling σ (π.symm i))
  by_cases h : i ∈ periodicPts τ
  · rw [accepts h, accepts (g.mapsTo_periodicPts h)]
    rfl
  · have n : π.symm i ∉ periodicPts σ := fun e => h (by simpa using f.mapsTo_periodicPts e)
    rw [rejects h, rejects n, Equiv.apply_symm_apply]

/-- The profile supplies just the wiring of the binary law. -/
def law (σ : Fin M → Fin M) := pair (coupling σ)

/-- The least positive return of an array under the wiring, including one for fixed points. -/
def cycleLength (d : Equiv.Perm (Fin M)) (i : Fin M) := minimalPeriod d i

/-- A finite permutation always returns. -/
theorem length_pos (d : Equiv.Perm (Fin M)) (i : Fin M) : 0 < cycleLength d i :=
  minimalPeriod_pos_of_mem_periodicPts (d.injective.mem_periodicPts i)

/-- The word in port, read order after one burst and the indicated quiet rounds. -/
def word (d : Equiv.Perm (Fin M)) (s : ℕ) (a : Fin M → Bool) (j : Fin M) :=
  cells ((pair d).run (s+1) (burst s a) j)

variable (d : Equiv.Perm (Fin M))

/-- Each further quiet round reads the local word and its supplier. -/
theorem word_step (s : ℕ) (a : Fin M → Bool) (j : Fin M) :
    word d (s+1) a j = ((word d s a j).2,
      (word d s a (d.symm j)).1 ^^ (word d s a (d.symm j)).2) := by
  unfold word
  rw [burst_step, quiet_step]

/-- Agreement on the observer's cycle suffices for agreement of its word. -/
theorem word_local (s : ℕ) (a b : Fin M → Bool) (j : Fin M)
    (h : ∀ k, d.SameCycle j k → a k = b k) : word d s a j = word d s b j := by
  induction s generalizing j with
  | zero =>
    unfold word
    rw [burst_first, burst_first, h _ (SameCycle.rfl.symm_apply_right)]
  | succ s ih =>
    rw [word_step, word_step, ih j h, ih (d.symm j) (fun k e => h k e.of_symm_apply_left)]

/-- A list of indices represents a sum modulo two, with repeats cancelling. -/
def parity (a : Fin M → Bool) (l : List (Fin M)) :=
  l.foldr (fun k b => a k ^^ b) false

/-- Concatenation adds the two sums modulo two. -/
theorem parity_append (a : Fin M → Bool) (l r : List (Fin M)) :
    parity a (l ++ r) = (parity a l ^^ parity a r) := by
  induction l with
  | nil => simp [parity]
  | cons k l ih =>
    unfold parity at *
    simp only [List.cons_append, List.foldr_cons, ih, Bool.xor_assoc]

/-- Both cells are linear sums of first arrivals on this cycle. A cell summing
several distinct bits determines none of them alone. Such a record is held in
relations among arrays and need not be readable in any one array. -/
theorem word_parities (s : ℕ) (j : Fin M) :
    ∃ l r : List (Fin M), (∀ k ∈ l ++ r, d.SameCycle j k) ∧
      ∀ a, word d s a j = (parity a l, parity a r) := by
  induction s generalizing j with
  | zero =>
    refine ⟨[], [d.symm j], ?_, fun a => ?_⟩
    · simp [sameCycle_symm_apply_right, SameCycle.refl]
    · simp [word, burst_first, parity]
  | succ s ih =>
    obtain ⟨l,r,h,e⟩ := ih j
    obtain ⟨u,v,g,f⟩ := ih (d.symm j)
    refine ⟨r,u ++ v, ?_, fun a => ?_⟩
    · intro k hk
      rcases List.mem_append.mp hk with x|x
      · exact h k (List.mem_append.mpr (.inr x))
      · exact (g k x).of_symm_apply_left
    · rw [word_step, e, f, parity_append]

/-- Two supplier steps returning to the observer give the crossed table. -/
theorem two_word (s : ℕ) (a : Fin M → Bool) (j : Fin M)
    (h : d.symm (d.symm j) = j) :
    word d s a j = crossedWord (phase 6 s) (a j) (a (d.symm j)) := by
  induction s generalizing j with
  | zero => exact burst_first d a j
  | succ s ih =>
    have step : ∀ (r : Fin 6) (x y : Bool),
        ((crossedWord r x y).2, (crossedWord r y x).1 ^^ (crossedWord r y x).2) =
          crossedWord (r+1) x y := by decide
    rw [word_step, ih j h, ih _ (congrArg d.symm h), h, phase_succ]
    exact step _ _ _

/-- A fixed point uses the separate table, with both arguments local. -/
theorem fixed_word (s : ℕ) (a : Fin M → Bool) (j : Fin M) (h : d j = j) :
    word d s a j = crossedWord (phase 6 s) (a j) (a j) := by
  have e := d.symm_apply_eq.mpr h.symm
  rw [two_word d s a j (by rw [e,e]), e]

/-- Three supplier steps returning to the observer give the ring table. -/
theorem three_word (s : ℕ) (a : Fin M → Bool) (j : Fin M)
    (h : d.symm (d.symm (d.symm j)) = j) :
    word d s a j = ringWord (phase 15 s) (a j) (a (d.symm j)) (a (d.symm (d.symm j))) := by
  induction s generalizing j with
  | zero => exact burst_first d a j
  | succ s ih =>
    have step : ∀ (r : Fin 15) (x y z : Bool),
        ((ringWord r x y z).2, (ringWord r y z x).1 ^^ (ringWord r y z x).2) =
          ringWord (r+1) x y z := by decide
    rw [word_step, ih j h, ih _ (congrArg d.symm h), h, phase_succ]
    exact step _ _ _ _

/-- Exactly these residues carry the three-way sum as a function of independent
inputs, first for the port and then for the read cell. -/
theorem triple_residues (r : Fin 15) :
    ((∀ a b c, (ringWord r a b c).1 = (a ^^ b ^^ c)) ↔ r = 5 ∨ r = 10) ∧
    ((∀ a b c, (ringWord r a b c).2 = (a ^^ b ^^ c)) ↔ r = 4 ∨ r = 9) := by
  fin_cases r <;> decide

/-- For either parity value and any chosen input value, each position of
a three-way sum can take that input value. The sum alone identifies no bit. -/
theorem triple_ambiguous (p x : Bool) :
    ∃ y z : Bool, (x ^^ y ^^ z) = p ∧ (y ^^ x ^^ z) = p ∧ (y ^^ z ^^ x) = p := by
  cases p <;> cases x <;> decide

/-- Read cell after quiet rounds from an arbitrary initial state. -/
def readBit (x : State Bool M 2) (j : Fin M) (s : ℕ) :=
  (cells (continueRun (pair d) s (silence s) x j)).2

/-- The port lags the read cell by one quiet round. -/
theorem lag (x : State Bool M 2) (j : Fin M) (s : ℕ) :
    cells (continueRun (pair d) (s+1) (silence (s+1)) x j) =
      (readBit d x j s, readBit d x j (s+1)) :=
  by
    have e := quiet_step d (continueRun (pair d) s (silence s) x) j
    have p := congrArg Prod.fst e
    exact Prod.ext p rfl

/-- Doubling a binary recurrence cancels the middle term. -/
private theorem double_step (b : Fin M → ℕ → Bool) (k : ℕ) (p : Fin M → Fin M)
    (h : ∀ j s, b j (s+2*k) = (b (p j) s ^^ b (p j) (s+k))) (j : Fin M) (s : ℕ) :
    b j (s+2*(2*k)) = (b (p (p j)) s ^^ b (p (p j)) (s+2*k)) := by
  rw [show s+2*(2*k) = s+2*k+2*k by omega, h, h (p j) s,
    show s+2*k+k = s+k+2*k by omega, h (p j) (s+k),
    show s+k+k = s+2*k by omega]
  exact (show ∀ a b c : Bool, ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c) by decide) _ _ _

/-- Eight quiet rounds relate three read bits four rounds apart on a four-cycle. -/
private theorem read_eight (x : State Bool M 2) (j : Fin M)
    (h : d.symm (d.symm (d.symm (d.symm j))) = j) (s : ℕ) :
    readBit d x j (s+8) = (readBit d x j s ^^ readBit d x j (s+4)) := by
  have base : ∀ i n, readBit d x i (n+2*1) =
      (readBit d x (d.symm i) n ^^ readBit d x (d.symm i) (n+1)) := by
    intro i n
    have e := congrArg Prod.snd (quiet_step d
      (continueRun (pair d) (n+1) (silence (n+1)) x) i)
    rw [lag d x (d.symm i)] at e
    exact e
  have e := double_step _ _ _ (double_step _ _ _ base) j s
  rw [h] at e
  exact e

/-- Every initial word on a four-cycle recurs after twelve quiet rounds. -/
theorem four_return (x : State Bool M 2) (j : Fin M)
    (h : d.symm (d.symm (d.symm (d.symm j))) = j) :
    continueRun (pair d) 12 (silence 12) x j = x j := by
  have recurs (i : Fin M) (hi : d.symm (d.symm (d.symm (d.symm i))) = i) (s : ℕ) :
      readBit d x i (s+12) = readBit d x i s := by
    rw [show s+12 = s+4+8 by omega, read_eight d x i hi, read_eight d x i hi s]
    exact (show ∀ a b : Bool, (b ^^ (a ^^ b)) = a by decide) _ _
  have e := recurs (d j) (by rw [Equiv.symm_apply_apply]; exact d.symm_apply_eq.mp h) 1
  have next (s : ℕ) : readBit d x (d j) (s+1) =
      let w := cells (continueRun (pair d) s (silence s) x j)
      w.1 ^^ w.2 := by
    have a := congrArg Prod.snd (quiet_step d (continueRun (pair d) s (silence s) x) (d j))
    rw [Equiv.symm_apply_apply] at a
    exact a
  change readBit d x (d j) (12+1) = _ at e
  rw [next, next 0] at e
  apply cells_injective
  have decode : ∀ a b : Bool × Bool, (a.1 ^^ a.2) = (b.1 ^^ b.2) → a.2 = b.2 → a = b
    := by decide
  apply decode
  · exact e
  · have r := recurs j h 0
    rw [Nat.zero_add] at r
    unfold readBit at r
    exact r

/-- A single read bit travels on the four-cycle. Each entry packs two bits
per array, read below port, starting with array zero at the low end. -/
private def pulseWord (r : Fin 12) (j : Fin 4) : Bool × Bool :=
  let packed := (![1,6,28,104,209,230,220,232,208,224,192,128] : Fin 12 → ℕ) r
  (packed.testBit (2*j.val+1), packed.testBit (2*j.val))

/-- A burst with only the last sender active follows the displayed words. -/
private theorem pulse_table (s : ℕ) (j : Fin 4) :
    word (finRotate 4) s (fun i => decide (i = 3)) j = pulseWord (phase 12 s) j := by
  induction s generalizing j with
  | zero =>
    unfold word
    rw [burst_first]
    fin_cases j <;> decide
  | succ s ih =>
    have step : ∀ (r : Fin 12) (k : Fin 4),
        ((pulseWord r k).2, (pulseWord r ((finRotate 4).symm k)).1 ^^
          (pulseWord r ((finRotate 4).symm k)).2) = pulseWord (r+1) k := by decide
    rw [word_step, ih, ih, phase_succ, step]

/-- Twelve is the least positive quiet count restoring every word of the
four-cycle. Already a single active sender rules out all smaller counts. -/
theorem four_least : IsLeast {n : ℕ | 0 < n ∧ ∀ x,
    continueRun (pair (finRotate 4)) n (silence n) x = x} 12 := by
  refine ⟨⟨by decide, fun x => funext fun j => four_return _ x j (by fin_cases j <;> rfl)⟩, ?_⟩
  rintro n ⟨pos,ret⟩
  let a := fun i : Fin 4 => decide (i = 3)
  let L := pair (finRotate 4)
  have run (s : ℕ) : L.run (s+1) (burst s a) =
      continueRun L s (silence s) (L.run 1 (burst 0 a)) := by
    induction s with
    | zero => rfl
    | succ s ih => rw [burst_step, ih]; rfl
  have e (j : Fin 4) : pulseWord (phase 12 n) j = pulseWord (phase 12 0) j := by
    rw [← pulse_table, ← pulse_table]
    exact congrArg (fun x => cells (x j)) ((run n).trans (ret _))
  have z : ∀ r : Fin 12, (∀ j, pulseWord r j = pulseWord (phase 12 0) j) → r = 0 := by
    decide
  have hz := congrArg Fin.val (z _ e)
  change n % 12 = 0 at hz
  omega

/-- Thirty quiet rounds do not restore even the initial burst word at zero
on the four-cycle with just the last sender active. -/
theorem four_not_thirty :
    word (finRotate 4) 30 (fun i => decide (i = 3)) 0 ≠
      word (finRotate 4) 0 (fun i => decide (i = 3)) 0 := by
  rw [pulse_table, pulse_table]
  decide

/-- Equality immediately after one reset. By `withLoss_eq_iff`, any fixed
known continuation has exactly the same equalities. -/
def Collision (i : Fin M) (s : ℕ) (a b : Fin M → Bool) : Prop :=
  withLoss (pair d) i (burst s a) (silence 0) =
    withLoss (pair d) i (burst s b) (silence 0)

/-- A collision means precisely that all surviving words agree. -/
theorem collision_iff (i : Fin M) (s : ℕ) (a b : Fin M → Bool) :
    Collision d i s a b ↔ ∀ j, j ≠ i → word d s a j = word d s b j := by
  rw [Collision, withLoss_eq_iff]
  constructor
  · intro e j ne
    exact congrArg cells (by simpa [reset, ne] using congrFun e j)
  · intro e
    funext j
    by_cases h : j = i
    · simp [reset,h]
    · simpa [reset,h] using cells_injective (e j h)

/-- Own recovery requires only the reset array's bit, for arbitrary bursts. -/
def OwnSurvives (σ : Fin M → Fin M) (i : Fin M) (s : ℕ) : Prop :=
  ∀ a b, Collision (coupling σ) i s a b → a i = b i

/-- Joint recovery asks for every first arrival, including other cycles. -/
def AllSurvive (σ : Fin M → Fin M) (i : Fin M) (s : ℕ) : Prop :=
  ∀ a b, Collision (coupling σ) i s a b → a = b

/-- Count successful quiet counts below thirty, with no weighting. -/
def count (P : ℕ → Prop) : ℕ := by
  classical
  exact ((Finset.range 30).filter P).card

/-- The profile payoff counts recovery of the reset array's first arrival. -/
def payoff (σ : Fin M → Fin M) (i : Fin M) := count (OwnSurvives σ i)

/-- The joint count requires recovery of all first arrivals. -/
def jointCount (σ : Fin M → Fin M) (i : Fin M) := count (AllSurvive σ i)

/-- Once the lost word is recovered, full joint injectivity recovers every bit. -/
private theorem complete_word {i : Fin M} {s : ℕ} {a b : Fin M → Bool}
    (e : Collision d i s a b) (h : word d s a i = word d s b i) : a = b := by
  apply burst_injective s
  apply all_hold d s (Set.mem_range_self a) (Set.mem_range_self b)
  intro j _
  apply cells_injective
  by_cases ne : j = i
  · subst j; exact h
  · exact (collision_iff d i s a b).mp e j ne

/-- For a set closed under the wiring, a change confined to the set cannot
affect words outside it, whatever the quiet count. -/
private theorem outside (S : Set (Fin M)) (closed : ∀ k ∈ S, d k ∈ S)
    (s : ℕ) (a b : Fin M → Bool) (agree : ∀ k, k ∉ S → a k = b k)
    (j : Fin M) (out : j ∉ S) : word d s a j = word d s b j := by
  have back (k : Fin M) (h : k ∉ S) : d.symm k ∉ S :=
    fun e => h (by simpa using closed _ e)
  induction s generalizing j with
  | zero => unfold word; rw [burst_first, burst_first, agree _ (back j out)]
  | succ s ih => rw [word_step, word_step, ih j out, ih _ (back j out)]

/-- Simultaneous tests for recovery of the reset bit and the entire input. -/
def Outcome (i : Fin M) (s : ℕ) (own joint : Prop) :=
  ((∀ a b, Collision d i s a b → a i = b i) ↔ own) ∧
  ((∀ a b, Collision d i s a b → a = b) ↔ joint)

/-- A decoder for every input also decodes the reset bit. -/
private theorem decoded {i : Fin M} {s : ℕ} {P Q : Prop} (p : P) (q : Q)
    (h : ∀ a b, Collision d i s a b → a = b) : Outcome d i s P Q :=
  ⟨⟨fun _ => p, fun _ a b e => congrFun (h a b e) i⟩, ⟨fun _ => q, fun _ => h⟩⟩

/-- A collision changing the reset bit rules out both decoders. -/
private theorem missed {i : Fin M} {s : ℕ} {P Q : Prop} (p : ¬P) (q : ¬Q)
    (h : Collision d i s (fun _ => false) (fun k => decide (k = i))) :
    Outcome d i s P Q := by
  have bad : ¬ (∀ a b, Collision d i s a b → a i = b i) := by
    intro f
    simpa using f _ _ h
  exact ⟨iff_of_false bad p, iff_of_false (fun f => bad fun a b e => congrFun (f a b e) i) q⟩

/-- At the initial residue on a nontrivial cycle the successor reads the lost
array's bit but the lost array alone had its supplier's bit. -/
private theorem initial {i : Fin M} {s : ℕ} {P Q : Prop} (p : P) (q : ¬Q)
    (ne : d i ≠ i) (h : ∀ a, word d s a (d i) = (false,a i))
    (blind : Collision d i s (fun _ => false) (fun k => decide (k = d.symm i))) :
    Outcome d i s P Q := by
  refine ⟨⟨fun _ => p, fun _ a b e => ?_⟩, iff_of_false ?_ q⟩
  · have x := (collision_iff d i s a b).mp e _ ne
    rw [h,h] at x
    exact congrArg Prod.snd x
  · intro f
    simpa using congrFun (f _ _ blind) (d.symm i)

/-- On a closed set containing the loss, a single changed bit there need
only be tested against other words of that set. -/
private theorem invisible (S : Set (Fin M)) (closed : ∀ k ∈ S, d k ∈ S)
    (i sidx : Fin M) (mem : sidx ∈ S) (s : ℕ)
    (blind : ∀ j ∈ S, j ≠ i → word d s (fun _ => false) j =
      word d s (fun k => decide (k = sidx)) j) :
    Collision d i s (fun _ => false) (fun k => decide (k = sidx)) := by
  apply (collision_iff ..).mpr
  intro j ne
  by_cases hj : j ∈ S
  · exact blind j hj ne
  · exact outside d S closed s _ _ (fun k hk => by
      simp [show k ≠ sidx from fun e => hk (e.symm ▸ mem)]) j hj

/-- A fixed point loses its own bit at every quiet count. -/
theorem fixed_outcome (i : Fin M) (s : ℕ) (h : d i = i) :
    Outcome d i s False False := by
  apply missed d id id
  exact invisible d {i} (by rintro _ rfl; exact h) i i rfl s (fun _ e n => (n e).elim)

/-- On a two-cycle, the survivor decodes both bits at residues one to three,
only the reset bit at zero and only its own at four and five. -/
theorem two_outcome (i : Fin M) (s : ℕ) (ne : d i ≠ i) (h : d (d i) = i) :
    Outcome d i s ((phase 6 s).val ≤ 3) (1 ≤ (phase 6 s).val ∧ (phase 6 s).val ≤ 3) := by
  have back : d.symm i = d i := d.symm_apply_eq.mpr h.symm
  have wi (a) : word d s a i = crossedWord (phase 6 s) (a i) (a (d i)) := by
    rw [two_word d s a i (by rw [back, Equiv.symm_apply_apply]), back]
  have wj (a) : word d s a (d i) = crossedWord (phase 6 s) (a (d i)) (a i) := by
    rw [two_word d s a (d i) (by rw [Equiv.symm_apply_apply, back]), Equiv.symm_apply_apply]
  have cl : ∀ k ∈ ({i,d i} : Set _), d k ∈ ({i,d i} : Set _) := by
    rintro k (rfl|e)
    · simp
    · change k = d i at e
      simp [e,h]
  by_cases z : phase 6 s = 0
  · apply initial d (by simp [z]) (by simp [z]) ne (fun a => by rw [wj,z]; rfl)
    rw [back]
    apply invisible d _ cl _ _ (by simp)
    rintro j (e|e) n
    · exact (n e).elim
    · change j = d i at e
      rw [e,wj,wj,z]
      simp [crossedWord, Ne.symm ne]
  by_cases good : (phase 6 s).val ≤ 3
  · have lo : 1 ≤ (phase 6 s).val := by omega
    apply decoded d good ⟨lo,good⟩
    intro a b e
    have x := (collision_iff ..).mp e _ ne
    rw [wj,wj] at x
    apply complete_word d e
    rw [wi,wi]
    exact (show ∀ (r : Fin 6) (a b c f : Bool), 1 ≤ r.val → r.val ≤ 3 →
      crossedWord r b a = crossedWord r f c → crossedWord r a b = crossedWord r c f
      by decide) _ _ _ _ _ lo good x
  · apply missed d good (fun g => good g.2)
    apply invisible d _ cl _ _ (by simp)
    rintro j (e|e) n
    · exact (n e).elim
    · change j = d i at e
      rw [e,wj,wj]
      simp only [ne, decide_false, decide_true]
      exact (show ∀ r : Fin 6, ¬ r.val ≤ 3 →
        crossedWord r false false = crossedWord r false true by decide) _ good

/-- On a three-cycle two surviving words decode all inputs at residues one
through twelve. Zero gives the reset bit alone of the two recovery tests. -/
theorem three_outcome (i : Fin M) (s : ℕ) (ne : d i ≠ i) (h : d (d (d i)) = i) :
    Outcome d i s ((phase 15 s).val ≤ 12) (ringPhase s) := by
  have back : d.symm i = d (d i) := d.symm_apply_eq.mpr h.symm
  have nk : d (d i) ≠ i := fun e => ne ((congrArg d e).symm.trans h)
  have wi (a) : word d s a i = ringWord (phase 15 s) (a i) (a (d (d i))) (a (d i)) := by
    rw [three_word d s a i (by simp [back]), back, Equiv.symm_apply_apply]
  have wj (a) : word d s a (d i) = ringWord (phase 15 s) (a (d i)) (a i) (a (d (d i))) := by
    rw [three_word d s a (d i) (by simp [back]), Equiv.symm_apply_apply, back]
  have wk (a) : word d s a (d (d i)) =
      ringWord (phase 15 s) (a (d (d i))) (a (d i)) (a i) := by
    rw [three_word d s a (d (d i)) (by simp [back]), Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
  have cl : ∀ k ∈ ({i,d i,d (d i)} : Set _), d k ∈ ({i,d i,d (d i)} : Set _) := by
    intro k e
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at e
    rcases e with rfl|rfl|rfl <;> simp [h]
  by_cases z : phase 15 s = 0
  · apply initial d (by simp [z]) (by simp [ringPhase,z]) ne (fun a => by rw [wj,z]; rfl)
    rw [back]
    apply invisible d _ cl _ _ (by simp)
    intro j e n
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at e
    rcases e with e|rfl|rfl
    · exact (n e).elim
    · rw [wj,wj,z]; simp [ringWord,Ne.symm nk]
    · rw [wk,wk,z]; simp [ringWord,Ne.symm ne]
  by_cases good : (phase 15 s).val ≤ 12
  · have g : ringPhase s := ⟨by omega,good⟩
    apply decoded d good g
    intro a b e
    have u := (collision_iff ..).mp e _ nk
    have v := (collision_iff ..).mp e _ ne
    rw [wk,wk] at u
    rw [wj,wj] at v
    obtain ⟨x,y,t⟩ := ring_pair_decode _ g _ _ _ _ _ _ u v
    apply complete_word d e
    rw [wi,wi,x,y,t]
  · apply missed d good (fun g => good g.2)
    apply invisible d _ cl _ _ (by simp)
    intro j e n
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at e
    have late : phase 15 s = 13 ∨ phase 15 s = 14 := by omega
    rcases e with e|rfl|rfl
    · exact (n e).elim
    · rw [wj,wj]; rcases late with r|r <;> simp [r,ringWord,ne]
    · rw [wk,wk]; rcases late with r|r <;> simp [r,ringWord,nk]

/-- Replace a recovery predicate by its decidable residue test. -/
private theorem count_test {P Q : ℕ → Prop} [DecidablePred Q] (h : ∀ s, P s ↔ Q s) :
    count P = ((Finset.range 30).filter Q).card := by
  unfold count
  congr 1
  ext s
  simp only [Finset.mem_filter, h]

variable (σ : Fin M → Fin M) (i : Fin M)

/-- A fixed point has no successful quiet counts under either test. -/
theorem fixed_counts (h : coupling σ i = i) : payoff σ i = 0 ∧ jointCount σ i = 0 := by
  have e := fun s => fixed_outcome (coupling σ) i s h
  unfold payoff jointCount
  rw [count_test (P := OwnSurvives σ i) (Q := fun _ => False) (fun s => (e s).1),
    count_test (P := AllSurvive σ i) (Q := fun _ => False) (fun s => (e s).2)]
  decide

/-- A two-cycle gives twenty own recoveries and fifteen joint recoveries. -/
theorem two_counts (ne : coupling σ i ≠ i) (h : coupling σ (coupling σ i) = i) :
    payoff σ i = 20 ∧ jointCount σ i = 15 := by
  have e := fun s => two_outcome (coupling σ) i s ne h
  unfold payoff jointCount
  rw [count_test (P := OwnSurvives σ i) (Q := fun s => (phase 6 s).val ≤ 3)
      (fun s => (e s).1),
    count_test (P := AllSurvive σ i) (Q := fun s => 1 ≤ (phase 6 s).val ∧ (phase 6 s).val ≤ 3)
      (fun s => (e s).2)]
  decide

/-- A three-cycle gives twenty-six own recoveries and twenty-four joint recoveries. -/
theorem three_counts (ne : coupling σ i ≠ i)
    (h : coupling σ (coupling σ (coupling σ i)) = i) :
    payoff σ i = 26 ∧ jointCount σ i = 24 := by
  have e := fun s => three_outcome (coupling σ) i s ne h
  unfold payoff jointCount
  rw [count_test (P := OwnSurvives σ i) (Q := fun s => (phase 15 s).val ≤ 12)
      (fun s => (e s).1),
    count_test (P := AllSurvive σ i) (Q := fun s => 1 ≤ (phase 15 s).val ∧ (phase 15 s).val ≤ 12)
      (fun s => (e s).2)]
  decide

/-- The own counts for lengths one through three, extended by zero elsewhere
only to give a total function. -/
def cyclePayoff : ℕ → ℕ
  | 2 => 20
  | 3 => 26
  | _ => 0

/-- For any profile and any cycle of length at most three, the count derived
from the reset depends only on that length. -/
theorem payoff_eq_cyclePayoff {n : ℕ} (len : cycleLength (coupling σ) i = n) (small : n ≤ 3) :
    payoff σ i = cyclePayoff n := by
  have pos := length_pos (coupling σ) i
  rw [len] at pos
  have ret := isPeriodicPt_minimalPeriod (coupling σ) i
  unfold cycleLength at len
  rw [len] at ret
  have fix : coupling σ i = i → n = 1 :=
    fun e => len.symm.trans (minimalPeriod_eq_one_iff_isFixedPt.mpr e)
  interval_cases n
  · exact (fixed_counts σ i ret).1
  · exact (two_counts σ i (fun e => by have := fix e; contradiction) ret).1
  · exact (three_counts σ i (fun e => by have := fix e; contradiction) ret).1

/-- The three evaluated own counts increase strictly. -/
theorem cyclePayoff_increases :
    cyclePayoff 1 < cyclePayoff 2 ∧ cyclePayoff 2 < cyclePayoff 3 := by decide

/-- The arrays on the cycle through the specified array, including itself. -/
def members (j : Fin M) : Finset (Fin M) := by
  classical
  exact Finset.univ.filter (d.SameCycle j)

/-- Membership is exactly reachability along permutation wires. -/
theorem mem_members (j k : Fin M) : k ∈ members d j ↔ d.SameCycle j k := by
  simp [members]

/-- Counting distinct iterates up to the first return gives the cycle length. -/
theorem card_members (j : Fin M) : (members d j).card = cycleLength d j := by
  let f := fun n : ℕ => d^[n] j
  have eq : members d j = (Finset.range (cycleLength d j)).image f := by
    ext k
    rw [mem_members, Finset.mem_image]
    constructor
    · intro e
      obtain ⟨n,rfl⟩ := e.exists_nat_pow_eq
      exact ⟨n % cycleLength d j, Finset.mem_range.mpr (Nat.mod_lt _ (length_pos d j)),
        iterate_mod_minimalPeriod_eq⟩
    · rintro ⟨n,_,rfl⟩
      exact (sameCycle_pow_right (n := n)).mpr SameCycle.rfl
  rw [eq, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb e
  exact iterate_injOn_Iio_minimalPeriod (f := d) (x := j)
    (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) e

/-- If each nonfixed wire away from the changer follows the original
permutation, reaching the changer implies membership in its original cycle. -/
private theorem contained (c : Equiv.Perm (Fin M)) (j : Fin M)
    (edge : ∀ k, k ≠ i → c k ≠ k → c k = d k)
    (h : c.SameCycle j i) : d.SameCycle j i := by
  obtain ⟨n,e⟩ := h.exists_nat_pow_eq
  change c^[n] j = i at e
  clear h
  induction n generalizing j with
  | zero => change j = i at e; rw [e]
  | succ n ih =>
    rw [iterate_succ_apply] at e
    by_cases eq : j = i
    · rw [eq]
    by_cases fix : c j = j
    · rw [fix] at e
      exact ih j e
    · have a := ih (c j) e
      rw [edge j eq fix, sameCycle_apply_left] at a
      exact a

/-- Changing one proposal in a permutation leaves a subcycle through the
changer or fixes it. Every omitted member of the old cycle becomes fixed.
The old destination has no incoming proposal and is always fixed. -/
theorem deviation (t : Fin M) (ne : t ≠ d i) :
    let c := coupling (update (⇑d) i t)
    (c i = i ∨ cycleLength c i < cycleLength d i) ∧
    (∀ j, c.SameCycle i j → d.SameCycle i j) ∧
    (∀ j, d.SameCycle i j → ¬ c.SameCycle i j → c j = j) ∧ c (d i) = d i := by
  let τ := update (⇑d) i t
  let c := coupling τ
  have accepted (k : Fin M) (m : c k ≠ k) : c k = τ k := by
    by_cases e : k ∈ periodicPts τ
    · exact accepts e
    · exact (m (rejects e)).elim
  have edge (k : Fin M) (n : k ≠ i) (m : c k ≠ k) : c k = d k := by
    rw [accepted k m]
    exact update_of_ne n _ _
  have sub (j : Fin M) (h : c.SameCycle i j) : d.SameCycle i j :=
    (contained d i c j edge h.symm).symm
  have lost : c (d i) = d i := by
    obtain ⟨k,hk⟩ := c.surjective (d i)
    by_cases fix : c k = k
    · rw [← hk,fix,fix]
    have e := (accepted k fix).symm.trans hk
    by_cases n : k = i
    · subst k
      exact (ne (by simpa [τ] using e)).elim
    · exact (n (d.injective ((edge k n fix).symm.trans hk))).elim
  refine ⟨?_,sub,?_,lost⟩
  · by_cases fix : c i = i
    · exact Or.inl fix
    right
    change cycleLength c i < _
    rw [← card_members, ← card_members]
    apply Finset.card_lt_card
    refine ⟨fun j hj => (mem_members ..).mpr (sub j ((mem_members ..).mp hj)), ?_⟩
    intro rev
    have e : c.SameCycle i (d i) :=
      (mem_members ..).mp (rev ((mem_members ..).mpr SameCycle.rfl.apply_right))
    exact fix (e.apply_eq_self_iff.mpr lost)
  · intro j old out
    change ¬ c.SameCycle i j at out
    change c j = j
    by_contra move
    have follow (n : ℕ) : c.SameCycle j (d^[n] j) := by
      induction n with
      | zero => exact SameCycle.rfl
      | succ n ih =>
        have nself : d^[n] j ≠ i := fun e => out (e ▸ ih.symm)
        have m := mt ih.apply_eq_self_iff.mpr move
        rw [iterate_succ_apply', ← edge _ nself m]
        exact ih.apply_right
    obtain ⟨n,e⟩ := old.symm.exists_nat_pow_eq
    apply out
    rw [← e]
    exact (follow n).symm

/-- Without a permutation to start from, a rejected proposal can become
mutual. Changing the fixed point of the constant profile makes a longer cycle. -/
theorem deviation_can_lengthen :
    let σ : Fin 2 → Fin 2 := fun _ => 0
    let τ := update σ 0 1
    coupling σ 1 ≠ σ 1 ∧ cycleLength (coupling σ) 0 = 1 ∧
      cycleLength (coupling τ) 0 = 2 := by
  intro f g
  have h : coupling f 0 = 0 :=
    accepts (σ := f) (mk_mem_periodicPts (by decide : 0 < 1) rfl)
  obtain ⟨a,b,n⟩ := mutual_proposals (σ := g) (by decide : (0 : Fin 2) ≠ 1)
    (by simp [g]) (by simp [g,f])
  refine ⟨fun e => (by decide : (1 : Fin 2) ≠ 0)
    ((coupling f).injective (e.trans h.symm)), minimalPeriod_eq_one_iff_isFixedPt.mpr h, ?_⟩
  have ret : IsPeriodicPt (coupling g) 2 0 := (congrArg (coupling g) a).trans b
  exact minimalPeriod_eq_prime ret n

/-- Repeating the same proposal on a swapped pair gives neither alternative
of the strict shortening test. -/
theorem unchanged_pair :
    let c := coupling (update (⇑swapTwo) 0 (swapTwo 0))
    c 0 ≠ 0 ∧ ¬ cycleLength c 0 < cycleLength swapTwo 0 := by
  simp only [update_eq_self, coupling_perm, lt_self_iff_false, not_false_eq_true, and_true]
  decide

/-- At zero quiet rounds the successor holds the reset bit on every nontrivial
cycle. This also shows why the zero extension of the table needs a length bound. -/
theorem own_first (h : coupling σ i ≠ i) : OwnSurvives σ i 0 := by
  intro a b e
  have x := (collision_iff ..).mp e _ h
  unfold word at x
  rw [burst_first,burst_first,Equiv.symm_apply_apply] at x
  exact congrArg Prod.snd x

/-- The zero extension cannot give the actual payoff beyond the three
evaluated lengths. No count for a longer cycle is needed. -/
theorem beyond_table (h : 3 < cycleLength (coupling σ) i) :
    payoff σ i ≠ cyclePayoff (cycleLength (coupling σ) i) := by
  classical
  have ne : coupling σ i ≠ i := by
    intro e
    have one : cycleLength (coupling σ) i = 1 := minimalPeriod_eq_one_iff_isFixedPt.mpr e
    omega
  have p : 0 < payoff σ i := by
    unfold payoff count
    exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨by decide,own_first σ i ne⟩⟩
  have zero : ∀ n : ℕ, 3 < n → cyclePayoff n = 0 := by
    intro n hn
    unfold cyclePayoff
    split <;> omega
  rw [zero _ h]
  exact p.ne'

/-- The four-cycle witnesses failure of the extended payoff formula when
the bound is dropped. -/
theorem four_beyond_table :
    cycleLength (coupling (finRotate 4)) 0 = 4 ∧ payoff (finRotate 4) 0 ≠ cyclePayoff 4 := by
  have len : cycleLength (coupling (finRotate 4)) 0 = 4 := by
    rw [coupling_perm]
    have pos := length_pos (finRotate 4) 0
    have ret : IsPeriodicPt (finRotate 4) 4 0 := rfl
    have le : cycleLength (finRotate 4) 0 ≤ 4 := ret.minimalPeriod_le (by decide)
    have e := iterate_minimalPeriod (f := ⇑(finRotate 4)) (x := 0)
    change (⇑(finRotate 4))^[cycleLength (finRotate 4) 0] 0 = 0 at e
    generalize cycleLength (finRotate 4) 0 = n at *
    interval_cases n <;> first | rfl | contradiction
  exact ⟨len, by simpa only [len] using beyond_table (finRotate 4) 0 (by omega)⟩

end

end Unification.ArrayCompete
