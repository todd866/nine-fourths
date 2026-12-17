import Unification.ArraySteer

/-!
# Records and kick tables across arrays

The newest round is at index zero. Wiring sends source positions to destinations.
In the two-round example each array can end in any state with any own history,
although the two states together recover both histories. Changing only the wiring
to keep the arrays separate restores local recovery.

Read edges describe only one destination per array. Their closure is graph
reachability. It supplies neither map of PortPolicy or the corresponding
LockClosure construction. There are no offers or rules relating them to ports.
-/

namespace Unification.ArrayCouple

open Coherence ArrayExchange ArraySteer

/-- The joint state: `M` arrays of `N` cells. -/
abbrev State (Cell : Type*) (M N : ℕ) := Fin M → Fin N → Cell

/-- Several arrays under one reversible law. In each round every array receives one arrival
at `port`. The kick applied there is chosen by the cell at `read`, a different position of
the same array. Then `wire` permutes all cell positions, within and between arrays.
Contact between arrays is supplied by `wire` and by nothing else. -/
structure CoupledLaw (Cell K : Type*) (M N : ℕ) where
  port : Fin N
  read : Fin N
  distinct : read ≠ port
  init : State Cell M N
  kick : Cell → K → Equiv.Perm Cell
  wire : Equiv.Perm (Fin M × Fin N)

variable {Cell K : Type*} {M N T : ℕ}

/-- One kind per array per round. The index counts rounds. -/
abbrev Joint (K : Type*) (M T : ℕ) := History (Fin M → K) T

/-- The arrivals at one array. -/
def own (h : Joint K M T) (i : Fin M) : History K T := fun t => h t i

namespace CoupledLaw

variable (L : CoupledLaw Cell K M N)

/-- The map from kinds to kicks in force at array `i`. The cell at the read position fixes it. -/
def table (x : State Cell M N) (i : Fin M) := L.kick (x i L.read)

/-- One arrival at one array. The read cell is left unchanged, so the kick it selects can be
undone. -/
def pulse (k : K) : Equiv.Perm (Fin N → Cell) where
  toFun x p := if p = L.port then L.kick (x L.read) k (x p) else x p
  invFun x p := if p = L.port then (L.kick (x L.read) k).symm (x p) else x p
  left_inv x := by
    funext p
    by_cases hp : p = L.port <;> simp [hp, L.distinct]
  right_inv x := by
    funext p
    by_cases hp : p = L.port <;> simp [hp, L.distinct]

/-- Move every cell along the wiring. -/
def route (w : Equiv.Perm (Fin M × Fin N)) : Equiv.Perm (State Cell M N) where
  toFun x i p := x (w.symm (i,p)).1 (w.symm (i,p)).2
  invFun x i p := x (w (i,p)).1 (w (i,p)).2
  left_inv x := by funext i p; simp
  right_inv x := by funext i p; simp

/-- One round: all arrivals, then the wiring. A permutation of the joint state. -/
def round (k : Fin M → K) : Equiv.Perm (State Cell M N) :=
  (Equiv.piCongrRight fun i => L.pulse (k i)).trans (route L.wire)

/-- The joint state after a history. The tail acts first. -/
def run : (t : ℕ) → Joint K M t → State Cell M N
  | 0, _ => L.init
  | t + 1, h => L.round (h 0) (run t (Fin.tail h))

/-- The cell found at a position after a round is the kicked cell at its source. -/
theorem step (h : Joint K M (T+1)) (i : Fin M) (p : Fin N) :
    let q := L.wire.symm (i,p)
    L.run (T+1) h i p = L.pulse (h 0 q.1) (L.run T (Fin.tail h) q.1) q.2 := rfl

/-- No wire crosses between arrays. -/
def Separate : Prop := ∀ i p, (L.wire.symm (i,p)).1 = i

/-- Under separate wiring every source lies in the same array. -/
theorem source (s : L.Separate) (i : Fin M) (p : Fin N) :
    (i, (L.wire.symm (i,p)).2) = L.wire.symm (i,p) :=
  Prod.ext (s i p).symm rfl

/-- The wiring of one array when no wire crosses. -/
def localWire (s : L.Separate) (i : Fin M) : Equiv.Perm (Fin N) where
  toFun p := (L.wire (i,p)).2
  invFun p := (L.wire.symm (i,p)).2
  left_inv p := by
    have e := s (L.wire (i,p)).1 (L.wire (i,p)).2
    simp only [Prod.mk.eta, Equiv.symm_apply_apply] at e
    dsimp only
    rw [show (i, (L.wire (i,p)).2) = L.wire (i,p) from Prod.ext e rfl]
    simp
  right_inv p := by dsimp only; rw [L.source s]; simp

/-- One array of a separately wired law, as a steered law that reads its one read position. -/
def single (s : L.Separate) (i : Fin M) : SteeredLaw Cell K Cell N where
  micro := Equiv.arrowCongr (L.localWire s i) (Equiv.refl Cell)
  port := L.port
  init := L.init i
  kick := L.kick
  P := {L.read}
  read x := x ⟨L.read, rfl⟩

/-- Separately wired arrays run independently. Each follows its own steered law on its own
arrivals. -/
theorem separate_run (s : L.Separate) (i : Fin M) (h : Joint K M T) :
    L.run T h i = ((L.single s i).run T (own h i)).1 := by
  induction T with
  | zero => rfl
  | succ t ih =>
    rw [SteeredLaw.run, SteeredLaw.run_record]
    change _ = (L.single s i).arrive ((L.single s i).record
      (((L.single s i).run t (own (Fin.tail h) i)).1)) (h 0 i)
      (((L.single s i).run t (own (Fin.tail h) i)).1)
    rw [← ih (Fin.tail h)]
    funext p
    rw [step]
    rw [s i p]
    let q := (L.wire.symm (i,p)).2
    let x := L.run t (Fin.tail h) i
    change (if q = L.port then L.kick (x L.read) (h 0 i) (x q) else x q) =
      (if q = L.port then L.kick (x L.read) (h 0 i) else Equiv.refl Cell) (x q)
    split <;> rfl

/-- With one array the coupled law is the steered law of the previous file, final reading
included. -/
theorem single_array_run (A : CoupledLaw Cell K 1 N) (h : Joint K 1 T) :
    (A.single (fun _ _ => Subsingleton.elim _ _) 0).run T (own h 0) =
      (A.run T h 0, A.run T h 0 A.read) := by
  have s : A.Separate := fun _ _ => Subsingleton.elim _ _
  rw [A.separate_run s]
  exact Prod.ext rfl ((A.single s 0).run_record _)

/-- Under separate wiring the state and kick table of an array depend on its own arrivals alone. -/
theorem separate_independent (s : L.Separate) (i : Fin M) {h g : Joint K M T}
    (e : own h i = own g i) :
    L.run T h i = L.run T g i ∧ L.table (L.run T h) i = L.table (L.run T g) i := by
  unfold table
  rw [L.separate_run s, L.separate_run s i g, e]
  exact ⟨rfl, rfl⟩

-- A local observation determines precisely the properties constant on
-- this set of possible own histories.
/-- The own histories of array `i` that occur together with a given final state of array `i`. -/
def compatible (t : ℕ) (i : Fin M) (x : Fin N → Cell) : Set (History K t) :=
  {a | ∃ h : Joint K M t, L.run t h i = x ∧ own h i = a}

/-- The state of an array determines its own history exactly when each state occurs with at
most one own history. -/
theorem local_recovery (i : Fin M) :
    (∀ h g : Joint K M T, L.run T h i = L.run T g i → own h i = own g i) ↔
      ∀ x, (L.compatible T i x).Subsingleton := by
  constructor
  · rintro f x _ ⟨h, eh, rfl⟩ _ ⟨g, eg, rfl⟩
    exact f h g (eh.trans eg.symm)
  · intro f h g e
    exact f _ ⟨h, e, rfl⟩ ⟨g, rfl, rfl⟩

/-- When the joint run is injective, the joint state determines the joint history. -/
theorem joint_recovery (inj : Function.Injective (L.run T)) (h : Joint K M T) :
    ∃! g, L.run T g = L.run T h := ⟨h, rfl, fun _ e => inj e⟩

/-- The array whose cell arrives at the read position of `j`. -/
def supplier (j : Fin M) := (L.wire.symm (j,L.read)).1

/-- The arrays whose read position is supplied from the given set. Defined from the wiring
alone. -/
def feeds (S : Set (Fin M)) : Set (Fin M) := L.supplier ⁻¹' S

/-- A larger set supplies no fewer arrays. -/
theorem feeds_mono : Monotone L.feeds := fun _ _ h _ hj => h hj

/-- Closure under `feeds`, unfolded. -/
theorem closed_iff (S : Set (Fin M)) :
    L.feeds S ⊆ S ↔ ∀ j, L.supplier j ∈ S → j ∈ S := Iff.rfl

/-- The arrays that receive any cell, read or not, from the given set. -/
def sends (S : Set (Fin M)) : Set (Fin M) :=
  {j | ∃ p, (L.wire.symm (j,p)).1 ∈ S}

-- Include paths of length zero and allow up to one more edge per round.
/-- Arrays reachable from `i` in at most `t` steps of `F`. -/
def reach (F : Set (Fin M) → Set (Fin M)) (i : Fin M) : ℕ → Set (Fin M)
  | 0 => {i}
  | t + 1 => reach F i t ∪ F (reach F i t)

/-- Every array reaches itself. -/
theorem self_mem (F : Set (Fin M) → Set (Fin M)) (i : Fin M) (t : ℕ) :
    i ∈ reach F i t := by
  induction t with
  | zero => exact rfl
  | succ _ ih => exact Or.inl ih

/-- A set is closed under `feeds` exactly when it contains everything reachable from its
members. -/
theorem closed_reach (S : Set (Fin M)) :
    L.feeds S ⊆ S ↔ ∀ i ∈ S, ∀ t, reach L.feeds i t ⊆ S := by
  constructor
  · intro hs i hi t
    induction t with
    | zero => exact Set.singleton_subset_iff.mpr hi
    | succ t ih => exact Set.union_subset ih ((L.feeds_mono ih).trans hs)
  · intro h j hj
    exact h (L.supplier j) hj 1 (Or.inr rfl)

/-- If `F` accounts for every wire, an array not reachable from `i` within `T` steps ends in
the same state whatever arrived at `i`. Influence crosses at most one wire per round.
Both indices count rounds. -/
theorem unreached_state_eq (F : Set (Fin M) → Set (Fin M))
    (covers : ∀ S, L.sends S ⊆ S ∪ F S)
    (i j : Fin M) (h g : Joint K M T)
    (agree : ∀ t a, a ≠ i → h t a = g t a) (far : j ∉ reach F i T) :
    L.run T h j = L.run T g j := by
  induction T generalizing j with
  | zero => rfl
  | succ t ih =>
    funext p
    rw [step, step]
    have out : (L.wire.symm (j,p)).1 ∉ reach F i t :=
      fun he => far (covers _ (show j ∈ L.sends (reach F i t) from ⟨p, he⟩))
    have ne : (L.wire.symm (j,p)).1 ≠ i := fun e => out (e.symm ▸ self_mem F i t)
    rw [agree 0 _ ne, ih _ (Fin.tail h) (Fin.tail g) (fun u => agree u.succ) out]

/-- The same for the kick table in force. -/
theorem unreached_state_table_eq (F : Set (Fin M) → Set (Fin M))
    (covers : ∀ S, L.sends S ⊆ S ∪ F S)
    (i j : Fin M) (h g : Joint K M T)
    (agree : ∀ t a, a ≠ i → h t a = g t a) (far : j ∉ reach F i T) :
    L.run T h j = L.run T g j ∧ L.table (L.run T h) j = L.table (L.run T g) j := by
  have e := L.unreached_state_eq F covers i j h g agree far
  exact ⟨e, by unfold table; rw [e]⟩

end CoupledLaw

open CoupledLaw

/-- Two cells per array. The port cell moves to the read position of the next array under
`d`. The read cell moves to the port of its own array. -/
def link (d : Equiv.Perm (Fin M)) : Equiv.Perm (Fin M × Fin 2) where
  toFun q := if q.2 = 0 then (d q.1, 1) else (q.1, 0)
  invFun q := if q.2 = 0 then (q.1, 1) else (d.symm q.1, 0)
  left_inv := by rintro ⟨i,p⟩; fin_cases p <;> simp
  right_inv := by rintro ⟨i,p⟩; fin_cases p <;> simp

/-- Binary arrays of two cells on the wiring `link d`. The port flips when the read cell and
the arrival differ. -/
def pair (d : Equiv.Perm (Fin M)) : CoupledLaw Bool Bool M 2 where
  port := 0
  read := 1
  distinct := by decide
  init _ _ := false
  kick b k := bitKick (b ^^ k)
  wire := link d

/-- Exchange the two arrays. -/
def swapTwo : Equiv.Perm (Fin 2) := Equiv.swap 0 1
/-- Two arrays wired to each other. -/
def crossed := pair swapTwo
/-- The same two arrays with no wire crossing. Cells, kinds, kicks and sizes are unchanged. -/
def apart := pair (Equiv.refl (Fin 2))

/-- No wire of `apart` crosses. -/
theorem apart_separate : apart.Separate := by
  intro i p
  fin_cases p <;> rfl

/-- In `pair` every crossing wire ends at a read position. -/
theorem pair_covers (d : Equiv.Perm (Fin M)) (S : Set (Fin M)) :
    (pair d).sends S ⊆ S ∪ (pair d).feeds S := by
  rintro j ⟨p,h⟩
  fin_cases p
  · exact Or.inl h
  · exact Or.inr h

/-- The state of each array after two rounds, in closed form. -/
theorem two_steps (d : Equiv.Perm (Fin M)) (h : Joint Bool M 2) (i : Fin M) :
    (pair d).run 2 h i 0 = h 1 (d.symm i) ∧
    (pair d).run 2 h i 1 = (h 1 (d.symm (d.symm i)) ^^ h 0 (d.symm i)) := by
  have write (b : Bool) : bitKick b false = b := by cases b <;> rfl
  change bitKick (false ^^ h 1 (d.symm i)) false = _ ∧
    bitKick (bitKick (false ^^ h 1 (d.symm (d.symm i))) false ^^ h 0 (d.symm i)) false = _
  simp only [write, Bool.false_xor]
  exact ⟨trivial, trivial⟩


/-- Apart, the state of each array determines its own two arrivals. -/
theorem apart_recovers (i : Fin 2) (h g : Joint Bool 2 2)
    (e : apart.run 2 h i = apart.run 2 g i) : own h i = own g i := by
  have a := congrFun e 0
  have b := congrFun e 1
  unfold apart at a b
  rw [(two_steps _ _ _).1, (two_steps _ g _).1] at a
  rw [(two_steps _ _ _).2, (two_steps _ g _).2] at b
  change h 1 i = g 1 i at a
  change (h 1 i ^^ h 0 i) = (g 1 i ^^ g 0 i) at b
  rw [a] at b
  funext t
  fin_cases t
  · exact (show ∀ x y z : Bool, (x ^^ y) = (x ^^ z) → y = z by decide) _ _ _ b
  · exact a

/-- The same fact as injectivity of the single-array run. -/
theorem apart_injective (i : Fin 2) :
    Function.Injective (fun a => ((apart.single apart_separate i).run 2 a).1) := by
  intro a b e
  apply apart_recovers i (fun t _ => a t) (fun t _ => b t)
  rw [apart.separate_run apart_separate, apart.separate_run apart_separate]
  exact e

/-- For every wiring `link d` the joint state after two rounds determines the joint history. -/
theorem pair_run_injective (d : Equiv.Perm (Fin M)) : Function.Injective ((pair d).run 2) := by
  intro h g e
  have first (i : Fin M) : h 1 i = g 1 i := by
    have a := congrFun (congrFun e (d i)) 0
    simpa only [(two_steps d h _).1, (two_steps d g _).1, Equiv.symm_apply_apply] using a
  funext t i
  fin_cases t
  · have b := congrFun (congrFun e (d i)) 1
    simp only [(two_steps d h _).2, (two_steps d g _).2, Equiv.symm_apply_apply, first] at b
    exact (show ∀ x y z : Bool, (x ^^ y) = (x ^^ z) → y = z by decide) _ _ _ b
  · exact first i

/-- Nothing is lost jointly, and every state of each array occurs with every own history of
that array. The state of an array then says nothing about its own arrivals. -/
def Distributed (A : CoupledLaw Bool Bool 2 2) : Prop :=
  Function.Injective (A.run 2) ∧
    ∀ i x, A.compatible 2 i x = Set.univ

/-- Wired to each other, the two arrays hold both histories jointly and neither holds any of
its own. By `two_steps` each holds the first arrival of the other and one relation between
the arrivals of the two. The sizes would let each array hold its own history, and apart
they do (`apart_recovers`). Wiring changes where the record is. It adds no capacity. -/
theorem crossed_record : Distributed crossed := by
  refine ⟨pair_run_injective swapTwo, ?_⟩
  intro i x
  apply Set.eq_univ_of_forall
  intro a
  let h : Joint Bool 2 2 := fun t j =>
    if j = i then a t else if t = 1 then x 0 else a 1 ^^ x 1
  have ne : swapTwo.symm i ≠ i := by fin_cases i <;> decide
  have inv : swapTwo.symm (swapTwo.symm i) = i := by fin_cases i <;> decide
  refine ⟨h, ?_, by funext t; simp [own, h]⟩
  funext p
  unfold crossed
  fin_cases p
  · exact (two_steps swapTwo h i).1.trans (by simp [h, ne])
  · exact (two_steps swapTwo h i).2.trans (by simp [inv, h, ne])

/-- With no wire crossing, the same arrays are not distributed in this sense. -/
theorem apart_not_distributed : ¬ Distributed apart := by
  intro hd
  let h : Joint Bool 2 2 := fun _ _ => false
  have mem : (fun _ => true) ∈ apart.compatible 2 0 (apart.run 2 h 0) := by
    rw [hd.2]
    trivial
  obtain ⟨g, e, a⟩ := mem
  have bad := congrFun (a.symm.trans (apart_recovers 0 g h e)) 0
  exact Bool.noConfusion bad

/-- One round with no arrival of kind true. -/
def quiet : Joint Bool M 1 := fun _ _ => false
/-- One round in which only array `i` receives kind true. -/
def signal (i : Fin M) : Joint Bool M 1 := fun _ a => decide (a = i)

/-- Array `i` drives array `j`: with the same arrival and the same port cell at `j`, one
arrival at `i` changes the kick table in force at `j` and its response to the same next
arrival. -/
def Drives (A : CoupledLaw Bool Bool M 2) (i j : Fin M) : Prop :=
  i ≠ j ∧ own (signal i) j = own quiet j ∧
    A.run 1 (signal i) j A.port = A.run 1 quiet j A.port ∧
    A.table (A.run 1 (signal i)) j ≠ A.table (A.run 1 quiet) j ∧
    A.pulse false (A.run 1 (signal i) j) A.port ≠
      A.pulse false (A.run 1 quiet j) A.port

/-- In `pair d` every array drives the next one. The law is built to do this: the wire
delivers a kicked cell to the read position of the next array. The witness for failure is
the same law with no wire crossing. -/
theorem pair_drives_next (d : Equiv.Perm (Fin M)) (i j : Fin M)
    (ne : i ≠ j) (edge : d.symm j = i) : Drives (pair d) i j := by
  refine ⟨ne, by funext t; simp [own, signal, quiet, Ne.symm ne], rfl, ?_, ?_⟩
  · intro eq
    have e := DFunLike.congr_fun (congrFun eq false) false
    change bitKick (bitKick (false ^^ decide (d.symm j = i)) false ^^ false) false =
      bitKick (bitKick (false ^^ false) false ^^ false) false at e
    rw [edge, decide_eq_true rfl] at e
    exact Bool.noConfusion e
  · change bitKick (bitKick (false ^^ decide (d.symm j = i)) false ^^ false) false ≠
      bitKick (bitKick (false ^^ false) false ^^ false) false
    rw [edge, decide_eq_true rfl]
    decide

/-- Array one supplies the read position of array zero. -/
theorem crossed_edge : 0 ∈ crossed.feeds {1} := rfl

/-- In the crossed pair, array one drives array zero. -/
theorem crossed_drives : Drives crossed 1 0 := pair_drives_next swapTwo 1 0 (by decide) rfl

-- Both rounds at array zero have kind false. The second response can also
-- be distinguished after routing, at array zero's own port.
/-- Two rounds in which only array one, in the first round, receives kind true. -/
def changed : Joint Bool 2 2 := fun t a => decide (t = 1 ∧ a = 1)
/-- Two rounds with no arrival of kind true. -/
def still : Joint Bool 2 2 := fun _ _ => false

/-- Array zero receives the constant kind false in both histories, and its kick table after
the first round and its final port cell still differ between them. -/
def ConstantResponse (A : CoupledLaw Bool Bool 2 2) : Prop :=
  own changed 0 = (fun _ => false) ∧ own still 0 = (fun _ => false) ∧
    A.table (A.run 1 (Fin.tail changed)) 0 ≠ A.table (A.run 1 (Fin.tail still)) 0 ∧
    A.run 2 changed 0 0 ≠ A.run 2 still 0 0

/-- An array whose own arrivals never vary still passes through different kick tables, set
by the history of its neighbour. -/
theorem constant_neighbour : ConstantResponse crossed := by
  refine ⟨by funext t; simp [own, changed], rfl, ?_, by decide⟩
  intro e
  exact Bool.noConfusion (DFunLike.congr_fun (congrFun e false) false)

/-- Apart, this does not happen. -/
theorem apart_constant : ¬ ConstantResponse apart := by
  intro h
  exact h.2.2.2 (congrFun (apart.separate_independent apart_separate 0
    (h.1.trans h.2.1.symm)).1 0)

/-- Apart, array one does not drive array zero. -/
theorem apart_no_drive : ¬ Drives apart 1 0 := by
  intro h
  exact h.2.2.2.1 (apart.separate_independent apart_separate 0 h.2.1).2

/-- For any coupled law, an array further than `T` wires from `i` is unaffected by arrivals
at `i` in `T` rounds. All wires count, including those that end at a port. -/
theorem all_wires (A : CoupledLaw Cell K M N) (i j : Fin M) (h g : Joint K M T)
    (agree : ∀ t a, a ≠ i → h t a = g t a) (far : j ∉ reach A.sends i T) :
    A.run T h j = A.run T g j ∧ A.table (A.run T h) j = A.table (A.run T g) j :=
  A.unreached_state_table_eq A.sends (fun _ _ h => Or.inr h) i j h g agree far

/-- When every cell arriving at an array comes from that array or from its read supplier,
chains of read edges suffice. -/
theorem read_chains (A : CoupledLaw Cell K M N)
    (w : ∀ j p, (A.wire.symm (j,p)).1 = j ∨ (A.wire.symm (j,p)).1 = A.supplier j)
    (i j : Fin M) (h g : Joint K M T)
    (agree : ∀ t a, a ≠ i → h t a = g t a) (far : j ∉ reach A.feeds i T) :
    A.run T h j = A.run T g j ∧ A.table (A.run T h) j = A.table (A.run T g) j := by
  refine A.unreached_state_table_eq A.feeds ?_ i j h g agree far
  rintro S a ⟨p,hp⟩
  rcases w a p with e | e
  · exact Or.inl (e ▸ hp)
  · exact Or.inr (show A.supplier a ∈ S from e ▸ hp)

/-- Three arrays, each supplying the next. -/
def ring := pair (finRotate 3)

-- Divert the last port into the first port and leave the first read in place.
-- This cuts one read edge while preserving a permutation on all six positions.
/-- The ring with one read edge cut. The port cell of the last array is diverted to the port
of the first, so every round is still a permutation. -/
def chain : CoupledLaw Bool Bool 3 2 :=
  { ring with wire := ring.wire.trans (Equiv.swap (0,0) (0,1)) }

/-- In the chain the read cell of the first array never changes, whatever arrives anywhere. -/
theorem chain_blind (h : Joint Bool 3 T) : chain.run T h 0 1 = false := by
  induction T with
  | zero => rfl
  | succ t ih => exact ih (Fin.tail h)

/-- In the ring every array drives its successor. -/
theorem ring_drives : ∀ j, Drives ring ((finRotate 3).symm j) j := by
  intro j
  exact pair_drives_next _ _ _ (by fin_cases j <;> decide) rfl

/-- In the chain not every array does. -/
theorem chain_not_ring : ¬ ∀ j, Drives chain ((finRotate 3).symm j) j := by
  intro h
  apply (h 0).2.2.2.1
  change chain.kick (chain.run 1 _ 0 1) = chain.kick (chain.run 1 _ 0 1)
  rw [chain_blind, chain_blind]

/-- The read edges of the chain. -/
theorem chain_edges : chain.supplier 0 = 0 ∧ chain.supplier 1 = 0 ∧
    chain.supplier 2 = 1 := by decide

/-- No chain of read edges leads from the last array to the middle one. -/
theorem chain_gap (t : ℕ) : 1 ∉ reach chain.feeds 2 t := by
  have hs : chain.feeds {2} ⊆ {2} := by
    rw [closed_iff]
    intro j
    fin_cases j <;> decide
  exact fun h => (show (1 : Fin 3) ≠ 2 by decide)
    ((chain.closed_reach _).mp hs 2 rfl t h)

/-- Two rounds in which only the last array, in the first round, receives kind true. -/
def early : Joint Bool 3 2 := fun t a => decide (t = 1 ∧ a = 2)
/-- Two rounds with no arrival of kind true. -/
def blank : Joint Bool 3 2 := fun _ _ => false

/-- The state and kick table of the middle array after two rounds depend on that one arrival
at the last array. -/
def Indirect (A : CoupledLaw Bool Bool 3 2) : Prop :=
  A.run 2 early 1 ≠ A.run 2 blank 1 ∧ A.table (A.run 2 early) 1 ≠ A.table (A.run 2 blank) 1

/-- The two histories differ only at the last array. -/
theorem only_two : ∀ t a, a ≠ 2 → early t a = blank t a := by
  intro t a ha
  simp [early, blank, ha]

/-- Read edges alone do not bound influence. In the chain the last array affects the middle
one through a wire that ends at a port. -/
theorem indirect_effect : Indirect chain := by
  constructor
  · intro e
    exact Bool.noConfusion (congrFun e 1)
  · intro e
    exact Bool.noConfusion (DFunLike.congr_fun (congrFun e false) false)

/-- With no wire crossing there is no such effect. -/
theorem separate_no_effect : ¬ Indirect (pair (Equiv.refl (Fin 3))) := by
  intro h
  apply h.1
  apply (separate_independent _ _ 1 _).1
  · intro i p
    fin_cases p <;> rfl
  · exact funext fun t => only_two t 1 (by decide)

end Unification.ArrayCouple
