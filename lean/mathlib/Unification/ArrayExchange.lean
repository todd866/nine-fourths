import Unification.ArrayOrigin
import Mathlib.Data.List.FinRange
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# History capacity under exchange

Each arrival acts at one coordinate before a fixed permutation of the array.
Rotation brings a fresh part to the port until the first circuit is complete.
Independent changes leave every other coordinate blind to the arrivals.
-/

namespace Unification.ArrayExchange

open ArrayOrigin Coherence CodeOrigin CodesFromCollisions CodeLayerGeometry Landauer Fintype

variable {A Cell K : Type*} {N T s : ℕ}

/-- Fixed reversible changes, one input port and a specified initial array. -/
structure ArrayLaw (Cell K : Type*) (N : ℕ) where
  micro : Equiv.Perm (Fin N → Cell)
  port : Fin N
  kick : K → Equiv.Perm Cell
  init : Fin N → Cell

variable (L : ArrayLaw Cell K N)

/-- Apply the arrival at the port, then change the whole array. -/
def ArrayLaw.arrive (k : K) : Equiv.Perm (Fin N → Cell) :=
  (Equiv.piCongrRight fun i : Fin N =>
    if i = L.port then L.kick k else Equiv.refl Cell).trans L.micro

/-- Undoing the whole-array change exposes the kicked port. -/
theorem ArrayLaw.read_kick (k : K) (x : Fin N → Cell) :
    L.micro.symm (L.arrive k x) L.port = L.kick k (x L.port) := by
  simp [ArrayLaw.arrive, Pi.map]

/-- As in historyInterior, the head is newest, so the tail acts first. -/
def ArrayLaw.run : {t : ℕ} → History K t → (Fin N → Cell)
  | 0, _ => L.init
  | _ + 1, h => L.arrive (h 0) (run (Fin.tail h))

/-- Independent permutations at the coordinates. -/
def Uncoupled (micro : Equiv.Perm (Fin N → Cell)) : Prop :=
  ∃ f : Fin N → Equiv.Perm Cell, ∀ x i, micro x i = f i (x i)

/-- A count of histories and interiors, valid for any update law. -/
theorem run_collides_at_overflow [Fintype Cell] [Fintype K]
    (large : card Cell ^ N < card K ^ T) :
    ¬ Function.Injective (L.run (t := T)) := by
  intro inj
  exact large.not_ge (by simpa [card_fun] using card_le_of_injective _ inj)

/-- For independent changes, equal arrival counts give equal nonport values. -/
theorem uncoupled_interior_blind (indep : Uncoupled L.micro) (i : Fin N) (hi : i ≠ L.port)
    (h g : History K T) : L.run h i = L.run g i := by
  obtain ⟨f, hf⟩ := indep
  induction T with
  | zero => rfl
  | succ t ih =>
    simp only [ArrayLaw.run, ArrayLaw.arrive, Equiv.trans_apply, hf, Equiv.piCongrRight_apply,
      Pi.map, ite_eq_right hi, Equiv.refl_apply, ih (Fin.tail h) (Fin.tail g)]

/-- With independent changes the port alone must distinguish histories. -/
theorem uncoupled_holds_one_part [Fintype Cell] [Fintype K] (indep : Uncoupled L.micro)
    (large : card Cell < card K ^ T) : ¬ Function.Injective (L.run (t := T)) := by
  intro inj
  apply between_parts large (fun h => ((), L.run h)) L.port
  intro h g eq
  apply inj
  funext i
  by_cases hi : i = L.port
  · subst i
    exact eq
  exact uncoupled_interior_blind L indep i hi h g

/-- The single-part count is an upper bound on the first collision. -/
theorem uncoupled_overflow [Fintype Cell] [Fintype K] (indep : Uncoupled L.micro)
    (hk : 1 < card K) (late : overflowStep (card K) (card Cell) ≤ T) :
    ¬ Function.Injective (L.run (t := T)) := by
  have h := overflow_step_iff (N := 1) (T := T) hk (card_pos_iff.mpr ⟨L.init L.port⟩)
  rw [pow_one] at h
  exact uncoupled_holds_one_part L indep (h.mp late)

/-- Reindex so coordinate i reads its successor, wrapping at the end. -/
def rotate (Cell : Type*) (N : ℕ) : Equiv.Perm (Fin N → Cell) :=
  (finRotate N).symm.arrowCongr (Equiv.refl Cell)

/-- Two inputs agreeing at zero can give different values there after rotation. -/
theorem rotation_not_uncoupled [Nontrivial Cell] (hn : 2 ≤ N) :
    ¬ Uncoupled (rotate Cell N) := by
  cases N with
  | zero => omega
  | succ n =>
    obtain ⟨a,b,hab⟩ := exists_pair_ne Cell
    rintro ⟨f,hf⟩
    let y : Fin (n+1) → Cell := fun i => if i.val = 0 then a else b
    have eq := (hf (fun _ => a) 0).trans (show f 0 a = rotate Cell _ y 0 from
      (hf y 0).symm)
    change a = y (finRotate (n+1) ⟨0, _⟩) at eq
    rw [finRotate_of_lt (show 0 < n by omega)] at eq
    exact hab eq

section Rotation
variable [NeZero N] (c : Cell) (kick : Cell → Equiv.Perm Cell)

/-- Both comparison laws start constant and receive arrivals at zero. -/
def rotation (N : ℕ) [NeZero N] : ArrayLaw Cell Cell N :=
  ⟨rotate Cell N, 0, kick, fun _ => c⟩

/-- Suppress exchange while keeping the same input and initial state. -/
def stationary (N : ℕ) [NeZero N] : ArrayLaw Cell Cell N :=
  { rotation c kick N with micro := Equiv.refl _ }

/-- A coordinate whose successors have not yet wrapped still has its initial value. -/
theorem rotation_fresh (h : History Cell T) (i : Fin N) (early : i.val + T < N) :
    (rotation c kick N).run h i = c := by
  cases N with
  | zero => omega
  | succ n =>
    induction T generalizing i with
    | zero => rfl
    | succ t ih =>
      obtain ⟨j,hj⟩ := i
      dsimp at early
      have lt : j < n := by omega
      rw [ArrayLaw.run]
      change ((if finRotate (n+1) ⟨j,hj⟩ = 0 then kick (h 0) else Equiv.refl Cell)
        ((rotation c kick (n+1)).run (Fin.tail h) (finRotate (n+1) ⟨j,hj⟩))) = c
      rw [finRotate_of_lt lt, ite_eq_right (by simp)]
      exact ih (Fin.tail h) _ (by simp; omega)

/-- Distinct kicks on the initial value suffice to recover every arrival
through one circuit. No finiteness assumption on the parts is needed. -/
theorem rotation_holds_whole_array (writes : Function.Injective fun k => kick k c)
    (fits : T ≤ N) : Function.Injective ((rotation c kick N).run (t := T)) := by
  induction T with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ t ih =>
    intro h g eq
    let R := rotation c kick N
    rw [ArrayLaw.run, ArrayLaw.run] at eq
    have same := congrArg (fun x => R.micro.symm x R.port) eq
    rw [ArrayLaw.read_kick, ArrayLaw.read_kick] at same
    have fresh (z : History Cell t) : R.run z 0 = c :=
      rotation_fresh c kick z 0 (by simp; omega)
    change kick (h 0) (R.run (Fin.tail h) 0) = kick (g 0) (R.run (Fin.tail g) 0) at same
    rw [fresh, fresh] at same
    have head := writes same
    rw [head] at eq
    have tail := ih (by omega) ((R.arrive (g 0)).injective eq)
    funext i
    exact Fin.cases head (fun j => congrFun tail j) i

/-- For a finite nontrivial alphabet the rotation attains exactly the counting bound. -/
theorem rotation_injective_iff [Fintype Cell] (hs : 1 < card Cell)
    (writes : Function.Injective fun k => kick k c) :
    Function.Injective ((rotation c kick N).run (t := T)) ↔ card Cell ^ T ≤ card Cell ^ N :=
  ⟨fun inj => le_of_not_gt fun gt => run_collides_at_overflow _ gt inj,
    fun fits => rotation_holds_whole_array c kick writes
      (le_of_not_gt fun gt => fits.not_gt (Nat.pow_lt_pow_right hs gt))⟩

/-- Exact counts for matching finite alphabets with at least two states. -/
theorem overflow_counts (hs : 1 < s) (n : ℕ) :
    overflowStep s s = 2 ∧ overflowStep s (s ^ n) = n + 1 := by
  have count (m : ℕ) : overflowStep s (s ^ m) = m + 1 := by
    rw [overflowStep, Nat.log_pow hs]
  exact ⟨by simpa using count 1, count n⟩

/-- With the same port, kicks and initial array, suppressing rotation loses
the second arrival as a distinguishable history. Rotation holds a full circuit.
The two overflow indices are counts. -/
theorem exchange_carries_capacity [Fintype Cell] (hs : 1 < card Cell) (hn : 2 ≤ N)
    (writes : Function.Injective fun k => kick k c) :
    overflowStep (card Cell) (card Cell) = 2 ∧
    overflowStep (card Cell) (card Cell ^ N) = N + 1 ∧
    ¬ Uncoupled (rotation c kick N).micro ∧
    Function.Injective ((stationary c kick N).run (t := 1)) ∧
    ¬ Function.Injective ((stationary c kick N).run (t := 2)) ∧
    (∀ t ≤ N, Function.Injective ((rotation c kick N).run (t := t))) ∧
    ¬ Function.Injective ((rotation c kick N).run (t := N + 1)) := by
  obtain ⟨one,all⟩ := overflow_counts hs N
  let _ : Nontrivial Cell := one_lt_card_iff_nontrivial.mp hs
  refine ⟨one, all, rotation_not_uncoupled hn, ?_, uncoupled_overflow _ ⟨fun _ => Equiv.refl _, fun _ _ => rfl⟩ hs one.le,
    fun _ => rotation_holds_whole_array c kick writes,
    run_collides_at_overflow _ (Nat.pow_lt_pow_right hs (Nat.lt_succ_self N))⟩
  intro h g eq
  have same := congrArg (fun x => (stationary c kick N).micro.symm x
    (stationary c kick N).port) eq
  simp only [ArrayLaw.run, ArrayLaw.read_kick] at same
  funext i
  rw [Subsingleton.elim i 0]
  exact writes same

/-- At one circuit injectivity gives surjectivity by counting. Appending
one fixed arrival preserves surjectivity because that arrival is reversible. -/
theorem rotation_surjective [Fintype Cell] (writes : Function.Injective fun k => kick k c) :
    Function.Surjective ((rotation c kick N).run (t := N + 1)) := by
  let R := rotation c kick N
  have full : Function.Bijective (R.run (t := N)) :=
    (bijective_iff_injective_and_card _).2 ⟨rotation_holds_whole_array c kick writes le_rfl, rfl⟩
  intro x
  obtain ⟨h,hh⟩ := full.2 ((R.arrive c).symm x)
  refine ⟨Fin.cons c h, ?_⟩
  change R.run (Fin.cons c h) = x
  rw [ArrayLaw.run, Fin.cons_zero, Fin.tail_cons, hh, Equiv.apply_symm_apply]

/-- Every nonempty port set distinguishes two histories at the overflow count. -/
theorem rotation_visible [Fintype Cell] (hs : 1 < card Cell)
    (writes : Function.Injective fun k => kick k c) (P : Finset (Fin N)) (hp : 0 < P.card) :
    ∃ h g : History Cell (overflowStep (card Cell) (card Cell ^ N)),
      observe P ((rotation c kick N).run h) ≠ observe P ((rotation c kick N).run g) := by
  rw [(overflow_counts hs N).2]
  let _ : Nontrivial Cell := one_lt_card_iff_nontrivial.mp hs
  obtain ⟨a,b,ne⟩ := exists_pair_ne Cell
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hp
  obtain ⟨h,hh⟩ := rotation_surjective c kick writes (N := N) (fun _ => a)
  obtain ⟨g,hg⟩ := rotation_surjective c kick writes (N := N) (fun _ => b)
  refine ⟨h,g,?_⟩
  rw [hh,hg]
  exact fun eq => ne (congrFun eq ⟨i,hi⟩)

end Rotation

/-- Read the chosen coordinates after the actual arrivals and spell their values in bits. -/
noncomputable def lawCode [Fintype Cell] (P : Finset (Fin N)) {bits : ℕ}
    (room : card Cell ^ P.card ≤ 2 ^ bits) (t : ℕ) : History K t → Fin bits → Bool :=
  spelling Cell P room ∘ observe P ∘ L.run

/-- Under uniform histories and ideal encoding, two distinct readings at
overflow suffice when the binary alphabet covers the cut and is short enough. -/
theorem law_boundary_first [Fintype Cell] [Fintype K] [Nonempty K] [DecidableEq K]
    (a : A) (bath : ThermalBath) (hk : 1 < card K)
    (P : Finset (Fin N)) {bits : ℕ} (room : card Cell ^ P.card ≤ 2 ^ bits)
    (small : 2 ^ bits < card K ^ overflowStep (card K) (card Cell ^ N))
    (visible : ∃ h g : History K (overflowStep (card K) (card Cell ^ N)),
      observe P (L.run h) ≠ observe P (L.run g)) :
    IsLeast {t | CodePays (B := Fin N → Cell) a bath (lawCode L P room t)}
      (overflowStep (card K) (card Cell ^ N)) := by
  let _ : Nonempty Cell := ⟨L.init L.port⟩
  have cap : card (Fin N → Cell) = card Cell ^ N := by simp
  rw [← cap] at small visible ⊢
  refine (first_code_at_capacity (B := Fin N → Cell) a bath (lawCode L P room) hk
    (idealEncodingProcess bath (Classical.arbitrary _) (fun _ => false) _)
    ((shorter_iff hk).2 small) ?_).1
  obtain ⟨h,g,ne⟩ := visible
  let f := lawCode L P room (overflowStep (card K) (card (Fin N → Cell)))
  have diff : f h ≠ f g := fun eq => ne ((spelling Cell P room).injective eq)
  have heq : outputDistribution f = codeWordDist f ProbDist.uniform := by
    ext m
    simp [outputDistribution, codeWordDist, FeedbackBound.sndMarginal,
      FeedbackBound.codeReadoutJoint, FeedbackBound.channelJoint, ProbDist.pointMass,
      ProbDist.uniform, eq_comm]
  change 0 < shannonEntropy (outputDistribution f)
  rw [heq]
  exact (RecordRequiresErasure.nonconstant_initial_record_info_pos ProbDist.uniform
    (by intro z; simp [ProbDist.uniform]; positivity) f ⟨h,g,diff⟩).2.1

/-- The cut reads a register whose reversible change is the law's own permutation. -/
def lawRegister [Fintype Cell] (P : Finset (Fin N)) :
    ChemicalRegister (Fin N → Cell) (P → Cell) :=
  ⟨L.micro, observe P⟩

/-- A proper cut merges interiors by counting, independently of the permutation. -/
theorem register_collision [Fintype Cell] [DecidableEq Cell] (hs : 1 < card Cell)
    (P : Finset (Fin N)) (proper : P.card < N) :
    ∃ x y, x ≠ y ∧ (lawRegister L P).obs x = (lawRegister L P).obs y := by
  let _ : Nonempty Cell := ⟨L.init L.port⟩
  exact (forced_collision_of_collapse (lawRegister L P)
    (by simpa [card_fun] using Nat.pow_lt_pow_right hs proper)).1

/-- Rotation exchanges coordinates even though a proper cut merges interiors. -/
theorem rotation_register_collision [Fintype Cell] [DecidableEq Cell] [NeZero N]
    (c : Cell) (kick : Cell → Equiv.Perm Cell) (hn : 2 ≤ N) (hs : 1 < card Cell)
    (P : Finset (Fin N)) (proper : P.card < N) :
    let R := lawRegister (rotation c kick N) P
    ¬ Uncoupled R.micro ∧ ∃ x y, x ≠ y ∧ R.obs x = R.obs y := by
  let _ : Nontrivial Cell := one_lt_card_iff_nontrivial.mp hs
  exact ⟨rotation_not_uncoupled hn, register_collision _ hs P proper⟩

/-- Assume the law distinguishes histories while they fit and gives two
readings at overflow. With the specified cut, bath and bit budget the same
law witnesses distributed storage and supplies the first paying record.
The inherited record comparison counts possible observation sequences. -/
theorem law_chain [Fintype Cell] [Nonempty Cell] [DecidableEq Cell]
    [Fintype K] [Nonempty K] [DecidableEq K] (P : ArrayPremises A Cell K N)
    (holds : ∀ t : ℕ, card K ^ t ≤ card Cell ^ N → Function.Injective (L.run (t := t)))
    (visible : ∃ h g : History K (overflowStep (card K) (card Cell ^ N)),
      observe P.ports (L.run h) ≠ observe P.ports (L.run g)) :
    (∀ t : ℕ, Function.Injective (L.run (t := t)) ↔ card K ^ t ≤ card Cell ^ N) ∧
    (Function.Injective (L.run (t := P.length)) ∧
      ∀ i : Fin N, ¬ Function.Injective (fun h : History K P.length => L.run h i)) ∧
    (∃ x y, x ≠ y ∧ (lawRegister L P.ports).obs x = (lawRegister L P.ports).obs y) ∧
    IsLeast {t | CodePays (B := Fin N → Cell) P.shadow P.bath
      (lawCode L P.ports P.room t)} (overflowStep (card K) (card Cell ^ N)) ∧
    ∀ n : ℕ, 1 ≤ n →
      (discardedRecords (observe (Cell := Cell) P.ports) n).card <
        (inheritedRecords (observe (Cell := Cell) P.ports) n).card :=
  ⟨fun t => ⟨fun inj => le_of_not_gt fun gt => run_collides_at_overflow L gt inj, holds t⟩,
    ⟨holds _ P.fits, between_parts P.large (fun h => (P.shadow, L.run h))⟩,
    register_collision L P.states P.ports P.proper,
    law_boundary_first L P.shadow P.bath P.kinds P.ports P.room P.small visible,
    inherited_outgrows P.states P.ports P.visible⟩

/-- Swapping the initial bit with the arriving bit is reversible for each kind. -/
def bitKick (k : Bool) : Equiv.Perm Bool := Equiv.swap false k

/-- Four rotating bits distinguish four arrivals and collide at five, when
a one-bit record first pays. Without exchange the second arrival already overflows. -/
theorem example_exchange :
    let R := rotation false bitKick 4
    overflowStep (card Bool) (card Bool) = 2 ∧
    overflowStep (card Bool) (card Bool ^ 4) = 5 ∧
    ¬ Function.Injective ((stationary false bitKick 4).run (t := 2)) ∧
    Function.Injective (R.run (t := 4)) ∧
    (∀ i : Fin 4, ¬ Function.Injective (fun h : History Bool 4 => R.run h i)) ∧
    ¬ Function.Injective (R.run (t := 5)) ∧
    IsLeast {t | CodePays (B := Fin 4 → Bool) () (onePort 0).bath
      (lawCode R (onePort 0).ports (onePort 0).room t)} 5 := by
  have writes : Function.Injective fun k => bitKick k false := by
    intro x y eq
    simpa [bitKick] using eq
  have hs : 1 < card Bool := by decide
  obtain ⟨one,all,_,_,lost,_,collision⟩ :=
    exchange_carries_capacity false bitKick hs (show 2 ≤ 4 by decide) writes
  have chain := law_chain (rotation false bitKick 4) (onePort 0)
    (fun _ => (rotation_injective_iff false bitKick hs writes).2)
    (rotation_visible false bitKick hs writes _ (onePort 0).visible)
  have step : overflowStep (card Bool) (card Bool ^ 4) = 5 := all
  exact ⟨one, all, lost, chain.2.1.1, chain.2.1.2, collision, step ▸ chain.2.2.2.1⟩

/-- In a variant where each arrival acts independently on every part,
commuting actions at each part erase the order of arrivals. The right fold
uses the same newest-first indexing as ArrayLaw.run. -/
theorem independent_actions_ignore_order (act : Fin N → K → Equiv.Perm Cell)
    (comm : ∀ i a b, Function.Commute (act i a) (act i b))
    (init : Fin N → Cell) (h : History K T) (σ : Equiv.Perm (Fin T)) :
    let run := fun g : History K T => fun i : Fin N =>
      (List.ofFn g).foldr (fun k x => act i k x) (init i)
    run (h ∘ σ) = run h := by
  funext i
  let f := fun k x => act i k x
  let _ : LeftCommutative f := ⟨fun a b x => comm i a b x⟩
  exact List.Perm.foldr_eq (f := f) (σ.ofFn_comp_perm h) (init i)

end Unification.ArrayExchange
