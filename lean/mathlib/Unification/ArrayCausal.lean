import Unification.ArrayCouple
import Unification.CausalTime

/-!
# Arrival records from a wired law

An event at count n receives the state after n rounds of routing and, if another
arrival is available, pulses that state locally. A terminal event only receives.
This distinction matters because a kick can leave its array in the same round.
Histories store the newest arrival first, while event counts increase from zero.

The law and its wiring are inputs. The graph bounds possible dependence even
when a kick ignores its arrival. No metric, dimension or field equation is derived.
-/

namespace Unification.ArrayCausal

open ArrayCouple ArrayCouple.CoupledLaw CausalTime

variable {Cell K : Type*} {M N T : ℕ}

/-- For T arrivals per array, count zero starts from the initial state and T ends the run. -/
abbrev Event (M T : ℕ) := Fin M × Fin (T + 1)

variable (L : CoupledLaw Cell K M N)

/-- At successive counts, an edge exists exactly when a destination cell has this source. -/
def Edge (a b : Event M T) : Prop :=
  a.2.val + 1 = b.2.val ∧ ∃ p, (L.wire.symm (b.1, p)).1 = a.1

/-- Each nonempty wire path strictly increases the arrival count. -/
theorem path_increases {a b : Event M T} (h : Relation.TransGen (Edge L) a b) :
    a.2.val < b.2.val := by
  induction h with
  | single e => exact Nat.le_of_eq e.1
  | tail _ e ih => exact lt_trans ih (Nat.le_of_eq e.1)

/-- For a fixed horizon only the wiring determines this acyclic graph. -/
def graph (T : ℕ) : CausalGraph (Event M T) where
  edge := Edge L
  acyclic _ h := (lt_irrefl _) (path_increases L h)

/-- The incoming and outgoing arrays at a single event, with the latter ready for routing. -/
abbrev Record (Cell : Type*) (N : ℕ) := (Fin N → Cell) × (Fin N → Cell)

/-- The first n rounds of a newest-first history, assuming n is within the horizon. -/
def firstRounds (h : Joint K M T) (n : Fin (T+1)) : Joint K M n.val :=
  fun k => h ⟨T - n.val + k.val, by omega⟩

/-- At a nonterminal event use just its own next arrival. At the boundary copy the input. -/
def localRecord (h : Joint K M T) (b : Event M T) (x : Fin N → Cell) : Record Cell N :=
  (x, if hb : b.2.val < T then L.pulse (h ⟨T - (b.2.val+1), by omega⟩ b.1) x else x)

/-- The reference record reads the synchronous run up to the event's count. -/
def synchronous (h : Joint K M T) (b : Event M T) : Record Cell N :=
  localRecord L h b (L.run b.2.val (firstRounds h b.2) b.1)

/-- For a positive count, trace a receiving cell back through one wire. -/
def parent (b : Event M T) (hb : 0 < b.2.val) (p : Fin N) : Event M T :=
  ((L.wire.symm (b.1,p)).1, ⟨b.2.val - 1, by omega⟩)

/-- Every traced source at a positive count is a direct parent. -/
theorem parent_edge (b : Event M T) (hb : 0 < b.2.val) (p : Fin N) :
    (graph L T).edge (parent L b hb p) b :=
  ⟨Nat.sub_add_cancel hb, p, rfl⟩

/-- Given records only for direct parents, assemble the incoming cells and pulse locally. -/
def assemble (h : Joint K M T) (b : Event M T)
    (read : ∀ a, (graph L T).edge a b → Record Cell N) : Record Cell N :=
  localRecord L h b (if hb : 0 < b.2.val then
    fun p => (read _ (parent_edge L b hb p)).2 (L.wire.symm (b.1,p)).2
    else L.init b.1)

/-- Evaluate a history recursively along the graph, requesting only direct parents. -/
noncomputable def value (h : Joint K M T) : Event M T → Record Cell N :=
  (graph L T).ancestor_wellFounded.fix (C := fun _ => Record Cell N)
    fun b rec => assemble L h b fun a e => rec a ((graph L T).ancestor_of_edge e)

/-- The recursive value satisfies the local equation for any history. -/
theorem value_eq (h : Joint K M T) (b : Event M T) :
    value L h b = assemble L h b (fun a _ => value L h a) := by
  unfold value
  rw [WellFounded.fix_eq]

/-- Trimming the latest arrival from a nonempty prefix gives the preceding prefix. -/
theorem tail_firstRounds (h : Joint K M T) (n : ℕ) (hn : n+1 < T+1) :
    Fin.tail (firstRounds h ⟨n+1, hn⟩) = firstRounds h ⟨n, by omega⟩ := by
  funext k
  apply congrArg h
  apply Fin.ext
  simp only [Fin.val_succ]
  omega

/-- The synchronous step gives exactly the parent equation, including the initial boundary. -/
theorem synchronous_eq (h : Joint K M T) (b : Event M T) :
    synchronous L h b = assemble L h b (fun a _ => synchronous L h a) := by
  rcases b with ⟨j, ⟨_ | n, hn⟩⟩
  · rfl
  unfold assemble synchronous
  apply congrArg (localRecord L h _)
  rw [dite_eq_left (show 0 < n+1 by omega)]
  funext p
  rw [step, tail_firstRounds h n hn]
  simp only [parent, localRecord, Nat.add_sub_cancel, dite_eq_left (show n < T by omega)]
  rfl

/-- For any law and history, graph evaluation recovers both stages of every synchronous event. -/
theorem value_synchronous (h : Joint K M T) (b : Event M T) :
    value L h b = synchronous L h b := by
  induction b using (graph L T).ancestor_wellFounded.induction with
  | h b ih =>
    rw [value_eq, synchronous_eq]
    apply congrArg (assemble L h b)
    funext a e
    exact ih a ((graph L T).ancestor_of_edge e)

/-- At the terminal count the incoming record is the whole run at the specified array. -/
theorem value_run (h : Joint K M T) (j : Fin M) :
    (value L h (j, Fin.last T)).1 = L.run T h j := by
  rw [value_synchronous]
  have he : firstRounds h (Fin.last T) = h := by
    funext k
    simp [firstRounds]
  change L.run T (firstRounds h (Fin.last T)) j = _
  rw [he]

/-- Two newest-first histories agree except possibly at one specified source event. -/
def AgreeAway (a : Event M T) (h g : Joint K M T) : Prop :=
  ∀ (b : Event M T) (hb : b.2.val < T), b ≠ a →
    h ⟨T - (b.2.val+1), by omega⟩ b.1 = g ⟨T - (b.2.val+1), by omega⟩ b.1

/-- Off the source and its descendants, changing just that arrival preserves the entire record. -/
theorem unaffected {a b : Event M T} {h g : Joint K M T} (same : AgreeAway a h g)
    (ne : b ≠ a) (outside : ¬ (graph L T).Ancestor a b) :
    value L h b = value L g b := by
  induction b using (graph L T).ancestor_wellFounded.induction with
  | h b ih =>
    have parents : (fun c (_ : (graph L T).edge c b) => value L h c) =
        (fun c _ => value L g c) := by
      funext c e
      have ec := (graph L T).ancestor_of_edge e
      exact ih c ec (fun eq => outside (eq ▸ ec))
        (fun ac => outside ((graph L T).ancestor_trans ac ec))
    rw [value_eq, value_eq L g, parents]
    unfold assemble localRecord
    by_cases hb : b.2.val < T
    · simp only [dite_eq_left hb, same b hb ne]
    · simp only [dite_eq_right hb]

/-- A change outside the strict past and distinct from the observation preserves the
synchronous state after the observed number of rounds. -/
theorem run_unaffected {a b : Event M T} {h g : Joint K M T} (same : AgreeAway a h g)
    (ne : b ≠ a) (outside : ¬ (graph L T).Ancestor a b) :
    L.run b.2.val (firstRounds h b.2) b.1 = L.run b.2.val (firstRounds g b.2) b.1 := by
  have e := unaffected L same ne outside
  rw [value_synchronous, value_synchronous] at e
  exact congrArg Prod.fst e

/-- A table for a fixed horizon has an empty slot at each unprocessed event. -/
abbrev Table (Cell : Type*) (M N T : ℕ) := Event M T → Option (Record Cell N)

/-- Given a successful partial table, fail if any parent is absent. Otherwise read
the parent slots and write the new record. Failure persists through subsequent steps. -/
noncomputable def write (h : Joint K M T) (s : Option (Table Cell M N T))
    (b : Event M T) : Option (Table Cell M N T) := by
  classical
  exact s.bind fun tab =>
    if ready : ∀ a, (graph L T).edge a b → (tab a).isSome then
      some (Function.update tab b (some (assemble L h b fun a e => (tab a).get (ready a e))))
    else none

/-- Execute a list from an empty table, stopping on an unavailable input. -/
noncomputable def execute (h : Joint K M T) (xs : List (Event M T)) :=
  xs.foldl (write L h) (some fun _ => none)

/-- For any history, events omitted from a list remain absent if the fold succeeds. -/
theorem missing_slot (h : Joint K M T) (a : Event M T) (xs : List (Event M T))
    (s : Option (Table Cell M N T)) (empty : ∀ t, s = some t → t a = none)
    (miss : a ∉ xs) :
    ∀ t, xs.foldl (write L h) s = some t → t a = none := by
  induction xs generalizing s with
  | nil => exact empty
  | cons b xs ih =>
    simp only [List.mem_cons, not_or] at miss
    apply ih _ _ miss.2
    cases s with
    | none => simp [write]
    | some t =>
      intro u eq
      simp only [write, Option.bind_some] at eq
      split at eq
      · cases eq
        rw [Function.update_of_ne miss.1]
        exact empty t rfl
      · contradiction

/-- If the prefix omits a parent, taking its child next fails for every suffix and history. -/
theorem child_before_parent (h : Joint K M T) {a b : Event M T}
    (edge : (graph L T).edge a b) (xs ys : List (Event M T)) (miss : a ∉ xs) :
    execute L h (xs ++ b :: ys) = none := by
  have failed : write L h (execute L h xs) b = none := by
    cases eq : execute L h xs with
    | none => rfl
    | some t =>
      have absent := missing_slot L h a xs (some fun _ => none)
        (by intro u e; cases e; rfl) miss t eq
      simp only [write, Option.bind_some]
      split
      · rename_i ready
        have bad := ready a edge
        simp [absent] at bad
      · rfl
  unfold execute at *
  rw [List.foldl_append, List.foldl_cons, failed]
  induction ys with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- The expected partial table has exactly the remaining list's slots empty. -/
noncomputable def pending (h : Joint K M T) (xs : List (Event M T)) : Table Cell M N T :=
  fun a => if a ∈ xs then none else some (value L h a)

/-- A strict comparison in the specified linear order excludes its reverse. -/
theorem excludes_reverse {V : Type*} (ord : LinearOrder V) {a b : V}
    (h : ord.lt a b) : ¬ ord.lt b a := by
  let _ := ord
  exact lt_asymm h

/-- With all earlier slots filled correctly, the next event of a strict extension
reads only filled slots and removes exactly one pending entry. -/
theorem write_pending (h : Joint K M T) (o : LinearTimeExtension (graph L T))
    (b : Event M T) (xs : List (Event M T)) (before : ∀ c ∈ xs, o.lin.lt b c) :
    write L h (some (pending L h (b :: xs))) b = some (pending L h xs) := by
  have done (a) (e : (graph L T).edge a b) :
      pending L h (b :: xs) a = some (value L h a) := by
    have lt : o.lin.lt a b := o.respects_causal ((graph L T).ancestor_of_edge e)
    have out : a ∉ xs := fun ha => excludes_reverse o.lin lt (before a ha)
    have ne : a ≠ b := by rintro rfl; exact excludes_reverse o.lin lt lt
    simp [pending, ne, out]
  have ready : ∀ a, (graph L T).edge a b → (pending L h (b :: xs) a).isSome := by
    intro a e
    simp [done a e]
  simp only [write, Option.bind_some, dite_eq_left ready]
  have inputs : (fun a e => (pending L h (b :: xs) a).get (ready a e)) =
      (fun a (_ : (graph L T).edge a b) => value L h a) := by
    funext a e
    exact Option.get_of_eq_some _ (done a e)
  rw [inputs, ← value_eq]
  congr 1
  funext a
  by_cases eq : a = b
  · subst a
    have out : b ∉ xs := fun hb => excludes_reverse o.lin (before b hb) (before b hb)
    rw [Function.update_self]
    simp [pending, out]
  · rw [Function.update_of_ne eq]
    simp [pending, eq]

/-- Enumerate a finite type using only the specified linear order. -/
noncomputable def orderedList {V : Type*} [Fintype V] (ord : LinearOrder V) : List V :=
  letI := ord
  Finset.univ.sort (· ≤ ·)

/-- The enumeration covers the type and is strictly increasing in the given order. -/
theorem orderedList_spec {V : Type*} [Fintype V] (ord : LinearOrder V) :
    (∀ a, a ∈ orderedList ord) ∧ (orderedList ord).Pairwise ord.lt := by
  let _ := ord
  exact ⟨fun a => by simp [orderedList], Finset.univ.sortedLT_sort.pairwise⟩

/-- List all events in the supplied extension's order. -/
noncomputable def schedule (o : LinearTimeExtension (graph L T)) : List (Event M T) :=
  orderedList o.lin

/-- Every linear extension computes the same complete synchronous records.
The round count of CoupledLaw.run gives one admissible ordering among many when
unrelated events exist. The index left at each array counts its arrivals. -/
theorem schedule_run (h : Joint K M T) (o : LinearTimeExtension (graph L T)) :
    execute L h (schedule L o) = some (fun b => some (synchronous L h b)) := by
  have finish (xs : List (Event M T)) (sorted : xs.Pairwise o.lin.lt) :
      xs.foldl (write L h) (some (pending L h xs)) =
        some (fun b => some (synchronous L h b)) := by
    induction xs with
    | nil =>
      rw [List.foldl_nil]
      congr 1
      funext a
      simp [pending, value_synchronous]
    | cons b xs ih =>
      obtain ⟨before, rest⟩ := List.pairwise_cons.mp sorted
      rw [List.foldl_cons, write_pending L h o b xs before]
      exact ih rest
  have empty : pending L h (schedule L o) = (fun _ => none) := by
    funext a
    simp [pending, schedule, (orderedList_spec o.lin).1]
  unfold execute
  rw [← empty]
  exact finish _ (orderedList_spec o.lin).2

/-- Sorting by arrival count, breaking ties by array, gives an extension for every wiring. -/
def roundOrder (T : ℕ) : LinearTimeExtension (graph L T) where
  lin := LinearOrder.lift' (fun a : Event M T => toLex (a.2, a.1))
    (by intro a b e; exact Prod.swap_injective (toLex.injective e))
  respects_causal := by
    intro a b h
    exact Prod.Lex.left _ _ (show a.2 < b.2 from path_increases L h)

/-- For unrelated events there are opposite schedules with identical successful tables.
Any function of the resulting records therefore gives the same answer on both. -/
theorem order_invisible (h : Joint K M T) {a b : Event M T}
    (apartEvents : (graph L T).Unrelated a b) :
    ∃ o p : LinearTimeExtension (graph L T), o.lin.lt a b ∧ p.lin.lt b a ∧
      execute L h (schedule L o) = some (fun c => some (synchronous L h c)) ∧
      execute L h (schedule L o) = execute L h (schedule L p) ∧
      ∀ {R : Type*} (f : Option (Table Cell M N T) → R),
        f (execute L h (schedule L o)) = f (execute L h (schedule L p)) := by
  obtain ⟨o, p, ab, ba⟩ := unrelated_events_orderable_oppositely _ apartEvents
  have eq := (schedule_run L h o).trans (schedule_run L h p).symm
  exact ⟨o, p, ab, ba, schedule_run L h o, eq, fun f => congrArg f eq⟩

/-- At adjacent counts, absence of a wire excludes paths in both directions. -/
theorem adjacent_unrelated {a b : Event M T} (next : a.2.val + 1 = b.2.val)
    (missing : ¬ Edge L a b) : (graph L T).Unrelated a b := by
  have ne : a ≠ b := by intro e; subst b; omega
  constructor
  · intro h
    have anc := (graph L T).ancestor_iff_causalLe_and_ne.mpr ⟨h, ne⟩
    cases anc with
    | single e => exact missing e
    | tail path e =>
      have lt := path_increases L path
      have stepCount := (show Edge L _ _ from e).1
      omega
  · intro h
    have lt := path_increases L ((graph L T).ancestor_iff_causalLe_and_ne.mpr ⟨h, ne.symm⟩)
    omega

/-- In the separate pair the other array's first arrival and this terminal state are unrelated. -/
theorem apart_unrelated : (graph apart 1).Unrelated (1,0) (0,1) := by
  apply adjacent_unrelated _ rfl
  rintro ⟨_, p, hp⟩
  exact (show (0 : Fin 2) ≠ 1 by decide) ((apart_separate 0 p).symm.trans hp)

/-- In the chain no single wire goes from the last array to the middle array. -/
theorem chain_unrelated : (graph chain 1).Unrelated (2,0) (1,1) := by
  apply adjacent_unrelated _ rfl
  rintro ⟨_, p, hp⟩
  fin_cases p <;> revert hp <;> decide

/-- For a single round, the signal differs from silence only at the specified event. -/
theorem signal_agrees (i : Fin M) : AgreeAway (i,0) (signal i) quiet := by
  rintro ⟨j,n⟩ hn ne
  have nz : n = 0 := Fin.ext (by simp only [Fin.val_zero]; change n.val < 1 at hn; omega)
  have diff : j ≠ i := fun e => ne (Prod.ext e nz)
  simp [signal, quiet, diff]

/-- A drive changes the destination state on histories differing only at the source. -/
theorem drive_changes {A : CoupledLaw Bool Bool M 2} {i j : Fin M} (d : Drives A i j) :
    AgreeAway (i,0) (signal i) quiet ∧ A.run 1 (signal i) j ≠ A.run 1 quiet j := by
  refine ⟨signal_agrees i, fun eq => d.2.2.2.2 ?_⟩
  rw [eq]

/-- The crossed edge must be respected in every schedule and carries a detectable change. -/
theorem crossed_influence :
    (graph crossed 1).edge (1,0) (0,1) ∧
    (∀ o : LinearTimeExtension (graph crossed 1), o.lin.lt (1,0) (0,1)) ∧
    AgreeAway (1,0) (signal 1) (quiet : Joint Bool 2 1) ∧
    crossed.run 1 (signal 1) 0 ≠ crossed.run 1 quiet 0 :=
  ⟨⟨rfl, 1, rfl⟩, fun o => o.respects_causal (.single ⟨rfl, 1, rfl⟩),
    drive_changes crossed_drives⟩

/-- The ring's first array changes the state at the next array across one edge. -/
theorem ring_influence :
    (graph ring 1).edge (0,0) (1,1) ∧
    AgreeAway (0,0) (signal 0) (quiet : Joint Bool 3 1) ∧
    ring.run 1 (signal 0) 1 ≠ ring.run 1 quiet 1 :=
  ⟨⟨rfl, 1, rfl⟩, drive_changes (ring_drives 1)⟩

/-- In the chain the diverted wire carries a single change into the first array's port. -/
theorem chain_influence :
    (graph chain 1).edge (2,0) (0,1) ∧
    AgreeAway (2,0) (signal 2) (quiet : Joint Bool 3 1) ∧
    chain.run 1 (signal 2) 0 ≠ chain.run 1 quiet 0 :=
  ⟨⟨rfl, 0, rfl⟩, signal_agrees 2, fun e => Bool.noConfusion (congrFun e 0)⟩

/-- The change from the last array reaches the middle array via the first in two steps. -/
theorem chain_two_steps :
    (graph chain 2).edge (2,0) (0,1) ∧ (graph chain 2).edge (0,1) (1,2) ∧
    AgreeAway (2,0) early blank ∧ chain.run 2 early 1 ≠ chain.run 2 blank 1 := by
  refine ⟨⟨rfl, 0, rfl⟩, ⟨rfl, 1, rfl⟩, ?_, indirect_effect.1⟩
  rintro ⟨j,n⟩ hn ne
  by_cases e : j = 2
  · subst j
    have nz : n ≠ 0 := fun he => ne (Prod.ext rfl he)
    fin_cases n <;> first | contradiction | rfl
  · exact only_two _ _ e

/-- The least wire bound is a distance counted in rounds, infinite for unreachable pairs.
It need not be attained by a change of state for a particular kick. -/
noncomputable def distance (i j : Fin M) : WithTop ℕ := by
  classical
  exact if h : ∃ n, j ∈ reach L.sends i n then ↑(Nat.find h) else ⊤

/-- A finite upper bound on distance is equivalent to reachability within that many rounds. -/
theorem distance_le (i j : Fin M) (n : ℕ) :
    distance L i j ≤ ↑n ↔ j ∈ reach L.sends i n := by
  classical
  unfold distance
  split
  · rename_i h
    refine (WithTop.coe_le_coe (α := ℕ)).trans ?_
    constructor
    · intro le
      induction n, le using Nat.le_induction with
      | base => exact Nat.find_spec h
      | succ _ _ ih => exact Or.inl ih
    · exact Nat.find_min' h
  · rename_i no
    simp [show j ∉ reach L.sends i n from fun e => no ⟨n,e⟩]

/-- Concatenating two bounded wire paths adds their round bounds. -/
theorem reach_add {i j k : Fin M} {m n : ℕ}
    (ij : j ∈ reach L.sends i m) (jk : k ∈ reach L.sends j n) :
    k ∈ reach L.sends i (m+n) := by
  induction n generalizing k with
  | zero =>
    change k = j at jk
    exact jk.symm ▸ ij
  | succ n ih =>
    rcases jk with old | ⟨p, step⟩
    · exact Or.inl (ih old)
    · exact Or.inr ⟨p, ih step⟩

/-- For any law, going through an intermediate array gives an upper bound on distance. -/
theorem distance_triangle (i j k : Fin M) :
    distance L i k ≤ distance L i j + distance L j k := by
  cases e : distance L i j with
  | top => simp
  | coe m =>
    cases f : distance L j k with
    | top => simp
    | coe n =>
      apply (distance_le L i k (m+n)).mpr
      exact reach_add L ((distance_le L i j m).mp e.le) ((distance_le L j k n).mp f.le)

/-- If every array-to-array wire has a return wire, every bounded path can be reversed. -/
theorem reverse_reach (back : ∀ i j, j ∈ L.sends {i} → i ∈ L.sends {j})
    {i j : Fin M} {n : ℕ} (h : j ∈ reach L.sends i n) : i ∈ reach L.sends j n := by
  induction n generalizing j with
  | zero => exact Eq.symm (show j = i from h)
  | succ n ih =>
    rcases h with old | ⟨p, step⟩
    · exact Or.inl (ih old)
    · have ret := back (L.wire.symm (j,p)).1 j ⟨p,rfl⟩
      rw [Nat.add_comm]
      exact reach_add L (Or.inr ret) (ih step)

/-- Distance is symmetric exactly when every array-to-array wire has a return wire. -/
theorem distance_symmetric_iff :
    (∀ i j, distance L i j = distance L j i) ↔
      ∀ i j, j ∈ L.sends {i} → i ∈ L.sends {j} := by
  constructor
  · intro sym i j e
    have le := (distance_le L i j 1).mpr (Or.inr e)
    rw [sym i j, distance_le] at le
    rcases le with eq | ret
    · change i = j at eq
      subst j
      exact e
    · exact ret
  · intro back
    have rev (i j : Fin M) : distance L j i ≤ distance L i j := by
      cases e : distance L i j with
      | top => exact le_top
      | coe n =>
        exact (distance_le L j i n).mpr (reverse_reach L back ((distance_le L i j n).mp e.le))
    exact fun i j => le_antisymm (rev j i) (rev i j)

/-- Before the wire bound, varying arrivals at the source alone preserves the run. -/
theorem before_distance (i j : Fin M) (h g : Joint K M T)
    (same : ∀ t a, a ≠ i → h t a = g t a) (earlyBound : ↑T < distance L i j) :
    L.run T h j = L.run T g j :=
  (all_wires L i j h g same (fun e => earlyBound.not_ge ((distance_le L i j T).mpr e))).1

/-- The chain attains the bound of two rounds for the last and middle arrays. -/
theorem chain_distance :
    distance chain 2 1 = ↑(2 : ℕ) ∧ chain.run 2 early 1 ≠ chain.run 2 blank 1 := by
  refine ⟨le_antisymm ((distance_le chain 2 1 2).mpr ?_) ?_, indirect_effect.1⟩
  · exact Or.inr ⟨1, Or.inr ⟨0, rfl⟩⟩
  · have far : ¬ distance chain 2 1 ≤ ↑(1 : ℕ) := by
      rw [distance_le]
      rintro (eq | ⟨p, hp⟩)
      · exact (show (1 : Fin 3) ≠ 2 by decide) eq
      · change (chain.wire.symm (1,p)).1 = 2 at hp
        fin_cases p <;> revert hp <;> decide
    cases e : distance chain 2 1 with
    | top => exact le_top
    | coe n =>
      rw [e] at far
      have small : ¬ n ≤ 1 := fun hn => far (WithTop.coe_le_coe.mpr hn)
      exact WithTop.coe_le_coe.mpr (by omega)

end Unification.ArrayCausal
