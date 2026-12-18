import Unification.Complexity.Tracking
import Unification.StatAudit.Parity

/-! A structural match describes motion on the synchronized graph.
It does not put an arbitrary receiver on that graph. A coupling can
open the feedback loops, allowing current input to replace missing
initial conditions. The depth is a count of contacts, not a duration. -/

namespace FoldEntrain
open Unification.Complexity.Source Unification.Complexity.Tracking
open Unification.StatAudit
variable {X O Y I A : Type*} {S : ProblemSource X O}

/-- Drive any fixed receiver from a live cut. The incoming symbol
is its only access to the source. -/
def listen (update : Y → O → Y) (feed : ℕ → O) (seed : Y) : ℕ → Y
  | 0 => seed
  | t+1 => update (listen update feed seed t) (feed t)

/-- With the incoming symbol fixed, each coordinate uses only
previous coordinates of strictly smaller rank. -/
def layered (update : (I → A) → O → I → A) (rank : I → ℕ) : Prop :=
  ∀ i o y z, (∀ j, rank j < rank i → y j = z j) → update y o i = update z o i

/-- Arbitrarily wide layers can be refreshed together. No constraint
on the source sequence, no linearity and no prepared initial state. -/
theorem forget {update : (I → A) → O → I → A} {rank : I → ℕ}
    (locality : layered update rank) (feed : ℕ → O) (y z : I → A) (t : ℕ) :
    ∀ i, rank i < t → listen update feed y t i = listen update feed z t i := by
  induction t with
  | zero => intro i h; omega
  | succ t ih =>
    intro i hi
    rw [listen, listen]
    exact locality i _ _ _ fun j hj => ih j (by omega)

/-- In the absence of an external input, close the port on the
receiver's own output. On the matched trajectory the two drives agree. -/
theorem matched (tr : ConjugateTracker S Y) (update : Y → O → Y)
    (closed : ∀ y, update y (tr.readout y) = tr.whole.T y) (x : X) (t : ℕ) :
    listen update (S.future x) (tr.iso x) t = tr.iso (S.whole.T^[t] x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [listen, ih, Function.iterate_succ_apply', tr.commutes]
    unfold ProblemSource.future
    rw [← tr.readout_eq, closed]

/-- After enough live contacts the structural match is acquired
from any seed. The proof works pointwise even with unbounded ranks. -/
theorem acquire (tr : ConjugateTracker S (I → A))
    {update : (I → A) → O → I → A} {rank : I → ℕ}
    (locality : layered update rank)
    (closed : ∀ y, update y (tr.readout y) = tr.whole.T y)
    (x : X) (seed : I → A) (t : ℕ) (i : I) (hi : rank i < t) :
    listen update (S.future x) seed t i = tr.iso (S.whole.T^[t] x) i := by
  rw [forget locality (S.future x) seed (tr.iso x) t i hi, matched tr update closed]

/-- At bounded depth the receiver can switch to its own feedback.
Every subsequent autonomous readout matches the source. -/
theorem release (tr : ConjugateTracker S (I → A))
    {update : (I → A) → O → I → A} {rank : I → ℕ}
    (locality : layered update rank)
    (closed : ∀ y, update y (tr.readout y) = tr.whole.T y)
    (x : X) (seed : I → A) (t : ℕ) (ready : ∀ i, rank i < t) (k : ℕ) :
    tr.readout (tr.whole.T^[k] (listen update (S.future x) seed t)) =
      S.future x (k+t) := by
  have a : listen update (S.future x) seed t = tr.iso (S.whole.T^[t] x) :=
    funext fun i => acquire tr locality closed x seed t i (ready i)
  rw [a, tr.direct_evolution_readout, ProblemSource.future, Function.iterate_add_apply]

/-- Universal converse. Even an unrestricted deterministic update
cannot acquire a reversible source from a common seed if two different
initial states yield the same sequence of contacts. -/
theorem separates (tr : ConjugateTracker S Y) (inj : Function.Injective S.whole.T)
    (update : Y → O → Y) (seed : Y) (t : ℕ)
    (lock : ∀ x, listen update (S.future x) seed t = tr.iso (S.whole.T^[t] x)) :
    Function.Injective (S.cutHistory t) := by
  intro x z eq
  have same : ∀ n ≤ t, listen update (S.future x) seed n =
      listen update (S.future z) seed n := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      have e : S.future x n = S.future z n := congrFun eq ⟨n, by omega⟩
      rw [listen, listen, ih (by omega), e]
  have h := same t le_rfl
  rw [lock, lock] at h
  exact inj.iterate t (tr.iso.injective h)

theorem contact_bound [Fintype X] [Fintype O]
    (tr : ConjugateTracker S Y) (inj : Function.Injective S.whole.T)
    (update : Y → O → Y) (seed : Y) (t : ℕ)
    (lock : ∀ x, listen update (S.future x) seed t = tr.iso (S.whole.T^[t] x)) :
    Fintype.card X ≤ Fintype.card O ^ t := by
  simpa [Fintype.card_fun] using
    Fintype.card_le_of_injective _ (separates tr inj update seed t lock)

section Ring
variable {n : ℕ}

/-- A uniform rule on a chain. The last site receives the shared
symbol. All other sites take their next neighbour's value. -/
def shift (y : Fin (n+1) → Bool) (o : Bool) (i : Fin (n+1)) : Bool :=
  if h : i.val < n then y ⟨i.val+1, by omega⟩ else o

def paritySource (n : ℕ) : ProblemSource (Fin (n+1) → Bool) Bool where
  cut x := decide (bitParity x = 0)
  whole := ⟨fun x => shift x (decide (bitParity x = 0))⟩

theorem chain : layered (shift (n := n)) (fun i => n-i.val) := by
  intro i o y z h
  unfold shift
  split
  · exact h _ (by dsimp; omega)
  · rfl

theorem reversible (n : ℕ) : Function.Bijective (paritySource n).whole.T := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, rfl⟩
  intro x z eq
  have tail (i : Fin n) : x i.succ = z i.succ := by
    have h := congrFun eq (Fin.castSucc i)
    simpa [paritySource, shift, i.isLt, Fin.succ] using h
  have last := congrFun eq (Fin.last n)
  have p : decide (bitParity x = 0) = decide (bitParity z = 0) := by
    simpa [paritySource, shift] using last
  have h : bitParity x = bitParity z := by
    generalize bitParity x = a, bitParity z = b at p ⊢
    fin_cases a <;> fin_cases b
    · rfl
    · exact (Bool.false_ne_true p.symm).elim
    · exact (Bool.false_ne_true p).elim
    · rfl
  unfold bitParity at h
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
  simp_rw [tail] at h
  have first := add_right_cancel h
  funext i
  refine Fin.cases ?_ tail i
  cases hx : x 0 <;> cases hz : z 0 <;> simp [hx, hz] at first ⊢

/-- A shared parity of arbitrary order drives a reversible system.
One live symbol per contact attains the lower bound for exact lock. -/
theorem sharp (n t : ℕ) :
    (∀ x y, listen shift ((paritySource n).future x) y t =
      (paritySource n).whole.T^[t] x) ↔ n+1 ≤ t := by
  constructor
  · intro lock
    have h := contact_bound (ConjugateTracker.refl (paritySource n)) (reversible n).1
      shift (fun _ => false) t (fun x => lock x _)
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at h
    by_contra! e
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) e).not_ge h
  · intro ht x y
    funext i
    exact acquire (ConjugateTracker.refl (paritySource n)) chain
      (fun _ => rfl) x y t i (by omega)

end Ring
end FoldEntrain
