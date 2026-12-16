-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.FieldStage
import Unification.OmegaNetworks.HardDictionary
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fin.VecNotation

section
/-!
# Bit-addressed memory tapes

A row specifies an address, the bit before the access and the bit
after it. Initial contents are zero. Reads can write back the same
bit, and initialization by advice can be implemented by writes.
-/

namespace Unification.OmegaNetworks.Transcript.RAM

open Coloring

abbrev Row (w : ℕ) := Format.pair (.addr w) (.pair .bit .bit)

abbrev Tape (j w : ℕ) := Format.vec j (Row w)

variable {j w : ℕ}

def cells (x : (Tape j w).obj) : ℕ → B w → Bool
  | 0 => fun _ => false
  | n + 1 => if h : n < 2 ^ j then
      Function.update (cells x n) (x ⟨n, h⟩).1 (x ⟨n, h⟩).2.2
    else cells x n

def Valid (x : (Tape j w).obj) : Prop :=
  ∀ i, (x i).2.1 = cells x i.val (x i).1

instance (x : (Tape j w).obj) : Decidable (Valid x) := by unfold Valid; infer_instance

theorem written (x : (Tape j w).obj) (i : B j) :
    cells x (i.val + 1) (x i).1 = (x i).2.2 := by
  rw [cells, dite_eq_left i.isLt, Function.update_self]

theorem unchanged (x : (Tape j w).obj) (a : B w) {start stop : ℕ} (h : start ≤ stop)
    (hn : ∀ i : B j, start ≤ i.val → i.val < stop → (x i).1 ≠ a) :
    cells x stop a = cells x start a := by
  induction stop, h using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    have hh := ih (fun i h₁ h₂ => hn i h₁ (by omega))
    rw [cells]
    split
    · rename_i hi
      rw [Function.update_of_ne (hn ⟨n, hi⟩ h (Nat.lt_succ_self n)).symm]
      exact hh
    · exact hh

end Unification.OmegaNetworks.Transcript.RAM
end

section
/-!
# Deterministic bit-graph programs with random-access memory

A gate sees a limited number of ordered arguments, plus one bit
of random-access memory. It produces one wire value and specifies
the new value of that cell. Returning the old value implements
read-only access. Gates may use constants and reuse any old wire.
-/

namespace Unification.OmegaNetworks.Transcript.RAM

open Coloring

abbrev Source (X : Type) (j : ℕ) := X ⊕ (Bool ⊕ B j)

def Available {X : Type} {j : ℕ} (i : B j) : Source X j → Prop
  | .inr (.inr k) => k < i
  | _ => True

structure Program (X : Type) (j w r : ℕ) where
  address : B j → slots (word w) → Source X j
  args : B j → Fin r → Source X j
  instruction : B j → (Fin r → Bool) → Bool → Bool × Bool
  address_ready : ∀ i k, Available i (address i k)
  args_ready : ∀ i k, Available i (args i k)

/-- The columns are the memory bit before and after the access and
the value on the gate's output wire. -/
abbrev Trace (j : ℕ) := B j → Fin 3 → Bool

variable {X : Type} {j w r : ℕ}

def signal (x : X → Bool) (t : Trace j) : Source X j → Bool :=
  Sum.elim x (Sum.elim id (fun i => t i 2))

namespace Program
variable (P : Program X j w r) (x : X → Bool)

def addr (t : Trace j) (i : B j) : B w := Control.decode w (signal x t ∘ P.address i)

def tape (t : Trace j) : (Tape j w).obj := fun i => (P.addr x t i, t i 0, t i 1)

def obeys (t : Trace j) : Prop :=
  Valid (P.tape x t) ∧
    ∀ i, (t i 1, t i 2) = P.instruction i (signal x t ∘ P.args i) (t i 0)

private def row (i : B j) (t : Trace j) : Fin 3 → Bool :=
  let a := cells (P.tape x t) i.val (P.addr x t i)
  let b := P.instruction i (signal x t ∘ P.args i) a
  ![a, b.1, b.2]

private theorem obeys_iff (t : Trace j) : P.obeys x t ↔ ∀ i, t i = P.row x i t := by
  constructor
  · rintro ⟨ht, he⟩ i
    have h := ht i
    change t i 0 = cells (P.tape x t) i.val (P.addr x t i) at h
    dsimp only [row]
    rw [← h, ← he i]
    funext k
    fin_cases k <;> rfl
  · intro h
    constructor
    · intro i
      exact congrFun (h i) 0
    · intro i
      rw [h i]
      rfl

private theorem cells_congr {u v : (Tape j w).obj} (n : ℕ)
    (h : ∀ i : B j, i.val < n → u i = v i) : cells u n = cells v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cells, cells, ih (fun i hi => h i (by omega))]
    split <;> rename_i hn
    · rw [h ⟨n, hn⟩ (Nat.lt_succ_self _)]
    · rfl

private theorem row_congr {t u : Trace j} (i : B j)
    (h : ∀ k, k < i → t k = u k) : P.row x i t = P.row x i u := by
  have hs (k : B j) (hk : k ≤ i) (z : Source X j) (hz : Available k z) :
      signal x t z = signal x u z := by
    rcases z with z | z | z
    · rfl
    · rfl
    · exact congrFun (h _ (lt_of_lt_of_le hz hk)) _
  have ha (k : B j) (hk : k ≤ i) : P.addr x t k = P.addr x u k := by
    unfold addr
    congr 1
    exact funext (fun z => hs k hk _ (P.address_ready k z))
  have hm : cells (P.tape x t) i.val = cells (P.tape x u) i.val := by
    apply cells_congr
    intro k hk
    change k < i at hk
    simp only [tape, ha k hk.le, h k hk]
  have he : signal x t ∘ P.args i = signal x u ∘ P.args i :=
    funext fun z => hs i le_rfl _ (P.args_ready i z)
  simp only [row, hm, ha i le_rfl, he]

def run (i : B j) : Fin 3 → Bool :=
  P.row x i (fun k => if k < i then run k else fun _ => false)
termination_by i.val

theorem run_obeys : P.obeys x (P.run x) := by
  apply (P.obeys_iff x _).mpr
  intro i
  rw [run]
  exact P.row_congr x i (fun k hk => ite_eq_left hk)

theorem unique {t : Trace j} (h : P.obeys x t) : t = P.run x := by
  have h₁ := (P.obeys_iff x t).mp h
  have h₂ := (P.obeys_iff x _).mp (P.run_obeys x)
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih => rw [h₁, h₂, P.row_congr x i ih]

def eval : Source X j → Bool := signal x (P.run x)

end Program
end Unification.OmegaNetworks.Transcript.RAM
end

section
/-! # Adjacent accesses in stable address order -/

namespace Unification.OmegaNetworks.Transcript.RAM

open Coloring

variable {j w : ℕ} (x : (Tape j w).obj)

def order : Equiv.Perm (B j) := permutation (fun i => (x i).1) (fun _ => true)

def sorted : (Tape j w).obj := x ∘ order x

private theorem earlier (i k : B j) :
    i < k ↔ (sorted x i).1 < (sorted x k).1 ∨
      (sorted x i).1 = (sorted x k).1 ∧ order x i < order x k := by
  let f := fun i : B j => toLex (false, toLex ((x i).1, i))
  have hi : Function.Injective f := fun _ _ h => congrArg (fun t => t.2.2) h
  have hm : StrictMono (f ∘ order x) :=
    (Tuple.monotone_sort f).strictMono_of_injective (hi.comp (order x).injective)
  rw [← hm.lt_iff_lt]
  simp [f, sorted, Prod.Lex.toLex_lt_toLex]

def prev (i : B j) : B j := ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩

/-- Any earlier access to this address lies no later than the previous
row in sorted order, which then has the same address. -/
private theorem previous (i k : B j) (hk : k < order x i) (he : (x k).1 = (sorted x i).1) :
    0 < i.val ∧ (sorted x (prev i)).1 = (sorted x i).1 ∧ k ≤ order x (prev i) := by
  let t := (order x).symm k
  have ht : order x t = k := (order x).apply_symm_apply k
  have he' : (sorted x t).1 = (sorted x i).1 := by rw [sorted, Function.comp_apply, ht]; exact he
  have hi : t < i := (earlier x t i).mpr (.inr ⟨he', ht.trans_lt hk⟩)
  change t.val < i.val at hi
  have hpos : 0 < i.val := by omega
  have hpred : t ≤ prev i := by change t.val ≤ i.val - 1; omega
  have hpred' : prev i < i := by change i.val - 1 < i.val; omega
  have hu : (sorted x (prev i)).1 ≤ (sorted x i).1 := by
    rcases (earlier x _ _).mp hpred' with h | h
    · exact h.le
    · exact h.1.le
  refine ⟨hpos, ?_⟩
  rcases hpred.eq_or_lt with heq | hl
  · rw [← heq, ht]; exact ⟨he', le_rfl⟩
  rcases (earlier x _ _).mp hl with h | h
  · exact (hu.not_gt (he' ▸ h)).elim
  · exact ⟨h.1.symm.trans he', ht.symm.le.trans h.2.le⟩

def expected (i : B j) : Bool :=
  if 0 < i.val ∧ (x (prev i)).1 = (x i).1 then (x (prev i)).2.2 else false

private theorem before (i : B j) :
    cells x (order x i).val (sorted x i).1 = expected (sorted x) i := by
  unfold expected
  split
  · rename_i h
    have hp : prev i < i := by change i.val - 1 < i.val; omega
    have htime := ((earlier x _ _).mp hp).resolve_left (not_lt_of_ge h.2.ge)
    rw [unchanged x _ (Nat.succ_le_of_lt htime.2) (by
      intro k hk hk' he
      have ht : k.val ≤ (order x (prev i)).val := (previous x i k hk' he).2.2
      omega), ← h.2]
    exact written x _
  · rename_i h
    rw [unchanged x _ (Nat.zero_le _) (by
      intro k _ hk he
      obtain ⟨h₁, h₂, _⟩ := previous x i k hk he
      exact h ⟨h₁, h₂⟩)]
    rfl

theorem valid_iff : Valid x ↔ ∀ i, (sorted x i).2.1 = expected (sorted x) i := by
  simp_rw [← before]
  constructor
  · exact fun h i => h (order x i)
  · intro h i
    obtain ⟨k, rfl⟩ := (order x).surjective i
    exact h k

end Unification.OmegaNetworks.Transcript.RAM
end

section
/-! # Computing all the local checks in stable address order -/

namespace Unification.OmegaNetworks.Transcript.RAM

open Coloring

variable (F : Type) [Field F] (j w : ℕ)

private theorem tape_width : (Tape j w).width ≤ 2 ^ j * (100 + (j + w + 2)) ^ 1 := by
  simp only [Tape, Row, Format.width_vec, Format.width_pair, Format.width_addr, pow_one]
  rw [Format.width_bit]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem cheap_sorted : Cheap F j (j + w + 2) (Tape j w) (Tape j w) sorted 43 := by
  have ha : (Format.vec j (.addr w)).width ≤ 2 ^ j * (100 + (j + w + 2)) ^ 1 := by
    simp only [Format.width_vec, Format.width_addr, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  have hb : (Format.vec j .bit).width ≤ 2 ^ j * (100 + (j + w + 2)) ^ 1 := by
    rw [Format.width_vec, Format.width_bit, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  have pick : Cheap F j (j + w + 2) (Tape j w) (.vec j (.addr w)) (fun x i => (x i).1) 2 :=
    Cheap.project F (tape_width _ _) ha (fun i => (i.1, .inl i.2)) (fun _ _ => rfl)
  have mark := Cheap.const F (tape_width j w) hb (fun _ => true)
  have perm := (pick.pair mark).comp ((cheap_permutation F j w).widen (l := j + w + 2) (by omega))
  have read := Cheap.lookup F j (j + w + 2) (Row w) (by omega) (by simp [Row])
  have H := ((Cheap.id F (tape_width j w)).pair perm).comp read
  simp only [Function.comp_def, id_eq] at H
  exact H

private abbrev Test := Format.pair (.pair (.addr w) (.addr w)) (.pair .bit .bit)

private def neighbors (x : (Tape j w).obj) (i : B j) : (Test w).obj :=
  (((x (prev i)).1, (x i).1), ((x i).2.1, (x (prev i)).2.2))

private theorem test_width : (Test w).width ≤ (100 + (j + w + 2)) ^ 2 := by
  simp only [Test, Format.width_pair, Format.width_addr]
  rw [Format.width_bit]
  ring_nf
  omega

private theorem cheap_neighbors : Cheap F j (j + w + 2) (Tape j w) (.vec j (Test w))
    (neighbors j w) 3 := by
  have ha : (Tape j w).width ≤ 2 ^ j * (100 + (j + w + 2)) ^ 2 :=
    (tape_width _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide)))
  have hb : (Format.vec j (Test w)).width ≤ 2 ^ j * (100 + (j + w + 2)) ^ 2 := by
    rw [Format.width_vec]
    exact Nat.mul_le_mul_left _ (test_width j w)
  let e : (Format.vec j (Test w)).pins → (Tape j w).pins
    | (i, .inl (.inl a)) => (prev i, .inl a)
    | (i, .inl (.inr a)) => (i, .inl a)
    | (i, .inr (.inl a)) => (i, .inr (.inl a))
    | (i, .inr (.inr a)) => (prev i, .inr (.inr a))
  apply Cheap.project F ha hb e
  rintro x ⟨i, (a | a) | (a | a)⟩ <;> rfl

private def test (i : B j) (x : (Test w).obj) : Bool :=
  decide (x.2.1 = if 0 < i.val ∧ x.1.1 = x.1.2 then x.2.2 else false)

private theorem cheap_test (i : B j) : Cheap F 0 (j + w + 2) (Test w) .bit (test j w i) 2 := by
  let g := fun x : Bool × Bool × Bool => decide (x.2.1 = if 0 < i.val ∧ x.1 then x.2.2 else false)
  have hc := (numeric_eq F w).par (Circuit.id F (.pair .bit .bit))
  have ho := hc.comp (small (F := F) (A := .pair .bit (.pair .bit .bit)) (by simp) g)
  have he : Circuit F (Test w) .bit (test j w i) (2 * w + 1 + 2 + 200) := by
    rw [Format.width_pair .bit .bit, Format.width_bit] at ho
    convert ho using 1
    funext x
    simp only [test, g, Function.comp_apply, Prod.map, id_eq, decide_eq_true_eq]
  refine ⟨_, he, ?_⟩
  simp only [Test, Format.width_pair, Format.width_addr, pow_zero, one_mul]
  rw [Format.width_bit]
  ring_nf
  omega

def checks (x : (Tape j w).obj) (i : B j) : Bool :=
  decide ((sorted x i).2.1 = expected (sorted x) i)

theorem cheap_checks : Cheap F j (j + w + 2) (Tape j w) (.vec j .bit) (checks j w) 45 :=
  ((cheap_sorted F j w).comp (cheap_neighbors F j w)).comp (Cheap.map _ (cheap_test F j w))

end Unification.OmegaNetworks.Transcript.RAM
end

section
/-! # Trivalent verification of a named memory tape -/

namespace Unification.OmegaNetworks.Transcript.RAM

open Coloring Install

private theorem estimate (j w : ℕ) :
    2 ^ j * (100 + (j + w + 2)) ^ 45 + 2 ^ j * 16 ≤ 2 ^ j * (100 + j + w) ^ 100 := by
  rw [← mul_add]
  apply Nat.mul_le_mul_left
  let k := 100 + j + w
  have hk : 100 ≤ k := by unfold k; omega
  have hh : 100 + (j + w + 2) ≤ k ^ 2 := by unfold k; ring_nf; omega
  calc
    _ ≤ (k ^ 2) ^ 45 + 16 := Nat.add_le_add_right (Nat.pow_le_pow_left hh _) _
    _ = k ^ 90 + 16 := by rw [← pow_mul]
    _ ≤ k ^ 90 * k := by
      have h : 0 < k ^ 90 := pow_pos (by omega) _
      generalize k ^ 90 = v at h ⊢
      nlinarith
    _ ≤ k ^ 100 := by rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by decide)

/-- One zero-one weight verifies every read against the most recent
write to the same address, with no multiplicity in any characteristic. -/
theorem weight (F : Type) [Field F] (j w : ℕ) :
    Weight F (fun b => if Valid ((Tape j w).code.symm b) then 1 else 0)
      (2 ^ j * (100 + j + w) ^ 100) := by
  let pin : (Unit → Bool) → F := fun x => if x () then 1 else 0
  have hp : Weight F pin 16 := Weight.dense F Unit pin
  obtain ⟨m, hm, hb⟩ := cheap_checks F j w
  have hn : m + 2 ^ j * 16 ≤ 2 ^ j * (100 + j + w) ^ 100 :=
    (Nat.add_le_add_right ((Nat.le_add_left _ _).trans hb) _).trans (estimate j w)
  have h := (BNet.weight hm (hp.prod j)).mono hn
  convert h using 1
  funext b
  let x := (Tape j w).code.symm b
  change (if Valid x then (1 : F) else 0) = ∏ i : B j, if checks j w x i then 1 else 0
  by_cases hx : Valid x
  · have hc (i : B j) : checks j w x i = true := decide_eq_true ((valid_iff x).mp hx i)
    simp only [hx, hc, ite_true, Finset.prod_const_one]
  · obtain ⟨i, hi⟩ := not_forall.mp (mt (valid_iff x).mpr hx)
    rw [ite_eq_right hx]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [checks, hi])

end Unification.OmegaNetworks.Transcript.RAM
end

/-!
# A weighted deterministic processor

Tap the output wires to check acceptance and to supply the arguments
of the installed dictionary tables. The only internal guesses are two
constant wires and the three columns of the execution. Their consistency
checks leave exactly one assignment, in every characteristic.
-/

noncomputable section
namespace Unification.OmegaNetworks.Transcript.RAM

open Coloring Install
open scoped Classical

variable {X F D : Type} [Field F] {Z : D → Type} {j w r : ℕ}

private abbrev Hidden (j : ℕ) := Bool ⊕ (B j × Fin 3)

private def emit (t : Trace j) : Hidden j → Bool := Sum.elim id (Function.uncurry t)
private def decode (y : Hidden j → Bool) : Trace j := fun i k => y (.inr (i, k))
private def ref : Source X j → X ⊕ Hidden j :=
  Sum.map id (Sum.map id (fun i => (i, 2)))

private theorem read_ref (x : X → Bool) (t : Trace j) (a : Source X j) :
    Sum.elim x (emit t) (ref a) = signal x t a := by rcases a with a | a | a <;> rfl

private abbrev Tasks (j : ℕ) (D : Type) := Option (Option (B j ⊕ D))

private abbrev ports (j w r : ℕ) (Z : D → Type) : Tasks j D → Type
  | none => Bool
  | some none => (Tape j w).pins
  | some (some (.inl _)) => Fin r ⊕ Fin 3
  | some (some (.inr d)) => Z d

private instance [∀ d, Fintype (Z d)] (k : Tasks j D) : Fintype (ports j w r Z k) := by
  rcases k with _ | (_ | (i | d)) <;> unfold ports <;> infer_instance

namespace Program
variable (P : Program X j w r)
    (data : (d : D) → (Z d → Bool) → F) (tap : (d : D) → Z d → Source X j)

private def wiring : (k : Tasks j D) → ports j w r Z k → X ⊕ Hidden j
  | none, b => .inr (.inl b)
  | some none, (i, .inl a) => ref (P.address i a)
  | some none, (i, .inr (.inl _)) => .inr (.inr (i, 0))
  | some none, (i, .inr (.inr _)) => .inr (.inr (i, 1))
  | some (some (.inl i)), .inl a => ref (P.args i a)
  | some (some (.inl i)), .inr k => .inr (.inr (i, k))
  | some (some (.inr d)), a => ref (tap d a)

private def factor : (k : Tasks j D) → (ports j w r Z k → Bool) → F
  | none, y => if y = id then 1 else 0
  | some none, y => if Valid ((Tape j w).code.symm y) then 1 else 0
  | some (some (.inl i)), y =>
    if (y (.inr 1), y (.inr 2)) = P.instruction i (y ∘ Sum.inl) (y (.inr 0)) then 1 else 0
  | some (some (.inr d)), y => data d y

private theorem tape_layout (x : X → Bool) (t : Trace j) :
    (Tape j w).code.symm (Sum.elim x (emit t) ∘ P.wiring tap (some none)) = P.tape x t := by
  apply (Tape j w).code.injective
  rw [Equiv.apply_symm_apply]
  funext ⟨i, a⟩
  rcases a with a | a | a
  · change Sum.elim x (emit t) (ref (P.address i a)) =
      (Control.decode w).symm (P.addr x t i) a
    rw [read_ref, addr, Equiv.symm_apply_apply]
    rfl
  · rfl
  · rfl

private theorem gate_layout (x : X → Bool) (t : Trace j) (i : B j) :
    P.factor data (some (some (.inl i))) (Sum.elim x (emit t) ∘ P.wiring tap (some (some (.inl i)))) =
      if (t i 1, t i 2) = P.instruction i (signal x t ∘ P.args i) (t i 0) then 1 else 0 := by
  have he : (Sum.elim x (emit t) ∘ P.wiring tap (some (some (.inl i)))) ∘ Sum.inl =
      signal x t ∘ P.args i := funext fun _ => read_ref _ _ _
  change (if (t i 1, t i 2) = P.instruction i
    ((Sum.elim x (emit t) ∘ P.wiring tap (some (some (.inl i)))) ∘ Sum.inl) (t i 0)
    then (1 : F) else 0) = _
  rw [he]

variable [Fintype D]

/-- The factors only see the wires intended as their arguments. -/
def products (x : X → Bool) : F := ∏ d, data d (P.eval x ∘ tap d)

private theorem only_execution (x : X → Bool) (y : Hidden j → Bool)
    (h : ∏ i, P.factor data i (Sum.elim x y ∘ P.wiring tap i) ≠ 0) : y = emit (P.run x) := by
  have he (i) : P.factor data i (Sum.elim x y ∘ P.wiring tap i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i)
  have hc : y ∘ Sum.inl = id := by
    have hh := he none
    change (if y ∘ Sum.inl = id then (1 : F) else 0) ≠ 0 at hh
    by_contra! hn
    exact hh (ite_eq_right hn)
  let t := decode y
  have hy : y = emit t := by
    funext k
    rcases k with b | ⟨i, l⟩
    · exact congrFun hc b
    · rfl
  rw [hy] at he ⊢
  apply congrArg emit
  apply P.unique x
  constructor
  · have h' := he (some none)
    change (if Valid ((Tape j w).code.symm (Sum.elim x (emit t) ∘ P.wiring tap (some none)))
      then (1 : F) else 0) ≠ 0 at h'
    rw [tape_layout] at h'
    by_contra hn
    exact h' (ite_eq_right hn)
  · intro i
    have h' := he (some (some (.inl i)))
    rw [gate_layout] at h'
    by_contra! hn
    exact h' (ite_eq_right hn)

private theorem run_product (x : X → Bool) :
    ∏ i, P.factor data i (Sum.elim x (emit (P.run x)) ∘ P.wiring tap i) = P.products data tap x := by
  let t := P.run x
  let f := fun i => P.factor data i (Sum.elim x (emit t) ∘ P.wiring tap i)
  have hc : f none = 1 := by
    change (if (id : Bool → Bool) = id then (1 : F) else 0) = 1
    rw [ite_eq_left rfl]
  have ht : f (some none) = 1 := by
    change (if Valid ((Tape j w).code.symm (Sum.elim x (emit t) ∘ P.wiring tap (some none)))
      then (1 : F) else 0) = 1
    rw [tape_layout, ite_eq_left (P.run_obeys x).1]
  have hi (i : B j) : f (some (some (.inl i))) = 1 := by
    unfold f
    rw [gate_layout, ite_eq_left ((P.run_obeys x).2 i)]
  have hd (d : D) : f (some (some (.inr d))) = data d (P.eval x ∘ tap d) :=
    congrArg (data d) (funext fun _ => read_ref x t _)
  change ∏ i, f i = _
  rw [Fintype.prod_option, Fintype.prod_option, Fintype.prod_sum_type]
  simp only [hc, ht, hi, hd, Finset.prod_const_one, one_mul, products]

variable [Fintype X] [∀ d, Fintype (Z d)]

def expense (j w r : ℕ) : ℕ :=
  2 ^ j * (3 + 4 * (100 + j + w) ^ 100 + 32 * 2 ^ (r + 3)) + 130

/-- All RAM operations and bounded-arity Boolean gates are trivalent.
The table set need only contain labels already used by the output factors. -/
theorem build {u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u) (cost : D → ℕ)
    (hc : ∀ d, WideWeight F u L (data d) (cost d)) :
    WideWeight F u L (P.products data tap) (9 * (Fintype.card X + expense j w r + ∑ d, cost d)) := by
  let m : Tasks j D → ℕ
    | none => 128
    | some none => 4 * (2 ^ j * (100 + j + w) ^ 100)
    | some (some (.inl _)) => 32 * 2 ^ (r + 3)
    | some (some (.inr d)) => cost d
  have hh (i) : WideWeight F u L (P.factor data i) (m i) := by
    rcases i with _ | (_ | (i | d))
    · exact of_weight hu (Weight.dense F Bool _)
    · exact of_weight hu (RAM.weight F j w)
    · have := of_weight (L := L) hu (Weight.dense F (Fin r ⊕ Fin 3) (P.factor data (some (some (.inl i)))))
      simpa only [m, Fintype.card_sum, Fintype.card_fin, ← mul_assoc, show 4 * 8 = 32 from rfl] using this
    · exact hc d
  have he : weightedSum (P.factor data) (P.wiring tap) = P.products data tap := by
    funext x
    unfold weightedSum
    rw [Finset.sum_eq_single (emit (P.run x))]
    · exact P.run_product data tap x
    · exact fun y _ hy => not_ne_iff.mp (mt (P.only_execution data tap x y) hy)
    · simp
  have h := wide_sum (P.factor data) (P.wiring tap) m hu hh
  rw [he] at h
  intro a i
  obtain ⟨n, hn, ht⟩ := h a i
  refine ⟨n, hn.trans ?_, ht⟩
  rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_sum_type]
  simp only [Hidden, m, expense, Fintype.card_sum, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin,
    Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
  generalize (100 + j + w) ^ 100 = q
  ring_nf
  omega

end Program
end Unification.OmegaNetworks.Transcript.RAM
end

/-!
# Dyadic dictionary seats

The active bit distinguishes an empty call from an unused seat.
Lengths are explicit and each width uses one common table label.
Uniformity is in the choice of the dictionary as well as the slot.
-/

noncomputable section
namespace Unification.OmegaNetworks.Transcript.RAM

open Coloring Install
open scoped Classical

abbrev token (b : ℕ) := Format.pair .bit (.pair (.addr (b + 1)) (.vec b .bit))

def tokenValue {F : Type} [Field F] (U : ℕ) (W : List Bool → F) (b : ℕ) :
    (token b).obj → F :=
  fun (active, n, x) => if !active then 1 else
    if n.val ≤ U ∧ n.val ≤ 2 ^ b then W ((List.ofFn x).take n.val) else 0

private theorem token_width (b : ℕ) : (token b).width ≤ 4 * 2 ^ b := by
  simp only [token, Format.width_pair, Format.width_vec]
  rw [Format.width_bit, Format.width_addr]
  have := Nat.lt_two_pow_self (n := b)
  omega

def ceiling (U : ℕ) := Nat.clog 2 (U + 1)
abbrev Calls (t U : ℕ) := Slot t t (ceiling U)

variable {F : Type} [Field F] (U : ℕ) (W : List Bool → F)

private def sites (b : ℕ) : (token b).pins ≃ slots (word (token b).width) :=
  Fintype.equivOfCardEq (by simp [Format.width])

def label (b : ℕ) : Table F :=
  ⟨word (token b).width, .unit,
    fun x _ => tokenValue U W b ((token b).code.symm (bits (word (token b).width) x ∘ sites b))⟩

def labels : Set (Table F) := label U W '' Set.Iic (ceiling U)

theorem label_cost {b : ℕ} (hb : b ≤ ceiling U) :
    WideWeight F (8 * (U + 1)) (labels U W) (tokenValue U W b ∘ (token b).code.symm) (5 * 2 ^ b) := by
  have h₁ : 2 ^ b ≤ 2 * (U + 1) :=
    (Nat.pow_le_pow_right (by decide) hb).trans (pow_clog_le_twice (by omega))
  have hw := token_width b
  let a := word (token b).width
  let f := fun (x : Val a) (_ : Val .unit) =>
    tokenValue U W b ((token b).code.symm (bits a x ∘ sites b))
  have hn : Wide F (8 * (U + 1)) (labels U W) a .unit f (1 + wd a) := by
    apply Wide.table
    · simp only [a, wd_word, wd, add_zero]
      omega
    · exact .inr ⟨b, hb, rfl⟩
  intro c e
  refine ⟨1 + wd a, ?_, ?_⟩
  · show 1 + wd a ≤ 5 * 2 ^ b
    rw [show wd a = (token b).width from wd_word _]
    have := Nat.two_pow_pos b
    omega
  · simpa [f, Function.comp_def] using hn.pre (rewire_reindex ((sites b).symm.trans e))

/-- A processor with bounded total charge reserves the indicated
number of seats at each length. Taps can include final memory reads. -/
structure Processor (a : Wire) (t U : ℕ) where
  clock : ℕ
  addressBits : ℕ
  fanIn : ℕ
  program : Program (slots a) clock addressBits fanIn
  accept : Source (slots a) clock
  call : ∀ s : Calls t U, (token s.1.val).pins → Source (slots a) clock

variable {a : Wire} {t U : ℕ}
namespace Processor
variable (p : Processor a t U)

def cost := 9 * (wd a + Program.expense p.clock p.addressBits p.fanIn + 64 +
  10 * (ceiling U + 1) * t)

def value (x : slots a → Bool) : F :=
  let y := p.program.eval x
  if y p.accept then ∏ s : Calls t U, tokenValue U W s.1.val
    ((token s.1.val).code.symm (y ∘ p.call s)) else 0

private abbrev pins (k : Option (Calls t U)) : Type :=
  match k with
  | none => Unit
  | some s => (token s.1.val).pins

private instance (k : Option (Calls t U)) : Fintype (pins k) := by
  cases k <;> unfold pins <;> infer_instance

theorem build : WideWeight F (8 * (U + 1)) (labels U W) (p.value W) p.cost := by
  let data : (i : Option (Calls t U)) → (pins i → Bool) → F
    | none, x => if x () then 1 else 0
    | some s, x => tokenValue U W s.1.val ((token s.1.val).code.symm x)
  let tap : (i : Option (Calls t U)) → pins i → Source (slots a) p.clock
    | none, _ => p.accept
    | some s, i => p.call s i
  let c : Option (Calls t U) → ℕ
    | none => 64
    | some s => 5 * capacity s
  have hu : 3 ≤ 8 * (U + 1) := by omega
  have hc (k) : WideWeight F (8 * (U + 1)) (labels U W) (data k) (c k) := by
    cases k with
    | none => exact of_weight hu (Weight.dense F Unit _)
    | some s => exact label_cost U W (Nat.lt_succ_iff.mp s.1.isLt)
  have hv : p.program.products data tap = p.value W := by
    funext x
    unfold Program.products value
    rw [Fintype.prod_option]
    simp only [data, tap, Function.comp_apply, ite_mul, one_mul, zero_mul]
  have hn := p.program.build data tap hu c hc
  rw [hv, OmegaNetworks.card_slots, Fintype.sum_option] at hn
  intro b e
  obtain ⟨n, h, he⟩ := hn b e
  refine ⟨n, h.trans ?_, he⟩
  simp only [c, cost, ← Finset.mul_sum]
  have hb := sum_capacity t t (ceiling U)
  linarith only [hb]

end Processor
end Unification.OmegaNetworks.Transcript.RAM
end

/-!
# Packing variable-length calls

Every call costs at least one bit of charge. Within each dyadic bucket
we use an initial segment of the installed seats, in issuance order.
Unused seats contribute one.
-/

noncomputable section
namespace Unification.OmegaNetworks.Transcript.RAM

open scoped Classical
variable {F : Type} [Field F] {n t U : ℕ}

def callCharge (x : List Bool) := max 1 x.length

def emptyToken (b : ℕ) : (token b).obj := (false, 0, fun _ => false)

def encodeToken (b : ℕ) (x : List Bool) : (token b).obj :=
  if h : x.length < 2 ^ (b + 1) then
    (true, ⟨x.length, h⟩, fun i => x[i.val]?.getD false)
  else emptyToken b

theorem tokenValue_encode (W : List Bool → F) (b : ℕ) (x : List Bool)
    (hx : x.length ≤ U) (hb : x.length ≤ 2 ^ b) :
    tokenValue U W b (encodeToken b x) = W x := by
  have hn : x.length < 2 ^ (b + 1) := lt_of_le_of_lt hb (by rw [pow_succ]; have := Nat.two_pow_pos b; omega)
  simp only [encodeToken, dite_eq_left hn, tokenValue, Bool.not_true, Bool.false_eq_true, ite_false,
    hx, hb, and_self, ite_true]
  congr 1
  apply List.ext_getElem
  · simp [hb]
  · intro i h₁ h₂
    simp [h₂]

/-- A slot stores the ordinal of its call, or a sentinel for an unused seat. -/
def Issuance (x : Fin n → List Bool) (p : Calls t U → Fin (n + 1)) : Prop :=
  ∀ b : Fin (ceiling U + 1), OrderedSeats (bucket (fun i => callCharge (x i)) b)
    (fun s => p ⟨b, s⟩)

theorem unique_issuance (x : Fin n → List Bool) (h : ∑ i, callCharge (x i) ≤ t) :
    ∃! p : Calls t U → Fin (n + 1), Issuance x p := by
  have hp (i : Fin n) : 1 ≤ callCharge (x i) := le_max_left _ _
  have hn : n ≤ t := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp i)).trans h
  have hh (b : Fin (ceiling U + 1)) := unique_seats (n := seats t t b)
    (bucket (fun i => callCharge (x i)) b.val)
    ((bucket_capacity hp h b.val).trans (min_le_min_right _ hn))
  let p := fun s : Calls t U => (hh s.1).choose s.2
  refine ⟨p, fun b => (hh b).choose_spec.1, ?_⟩
  intro q hq
  funext ⟨b, i⟩
  exact congrFun ((hh b).choose_spec.2 _ (hq b)) i

variable {x : Fin n → List Bool} {p : Calls t U → Fin (n + 1)}

private theorem Issuance.index (h : Issuance x p) {i s} (he : p s = i.castSucc) :
    Nat.clog 2 (callCharge (x i)) = s.1.val := by
  have hh := ((h s.1).2.1 i).mp ⟨s.2, he⟩
  simpa [bucket] using hh

theorem Issuance.covers (h : Issuance x p) (hu : ∀ i, (x i).length ≤ U) (i : Fin n) :
    ∃! s, p s = i.castSucc := by
  have hb : Nat.clog 2 (callCharge (x i)) ≤ ceiling U := by
    apply Nat.clog_mono_right
    exact max_le (by omega) ((hu i).trans (Nat.le_succ _))
  let b : Fin (ceiling U + 1) := ⟨_, Nat.lt_succ_of_le hb⟩
  obtain ⟨s, hs⟩ := ((h b).2.1 i).mpr (by simp [bucket, b])
  refine ⟨⟨b, s⟩, hs, ?_⟩
  rintro ⟨d, z⟩ hz
  have hd : d = b := Fin.ext (h.index hz).symm
  subst d
  have he : z = s := (h b).2.2 _ _ (hz.trans hs.symm) (hz.trans_ne (Fin.castSucc_ne_last i))
  rw [he]

def tokens (x : Fin n → List Bool) (p : Calls t U → Fin (n + 1)) (s : Calls t U) :
    (token s.1.val).obj :=
  Fin.lastCases (emptyToken _) (fun i => encodeToken _ (x i)) (p s)

theorem Issuance.product (h : Issuance x p) (hu : ∀ i, (x i).length ≤ U) (W : List Bool → F) :
    (∏ s, tokenValue U W s.1.val (tokens x p s)) = ∏ i, W (x i) := by
  have he (s : Calls t U) : tokenValue U W s.1.val (tokens x p s) =
      ∏ i : Fin n, if p s = i.castSucc then W (x i) else 1 := by
    by_cases hn : p s = Fin.last n
    · simp [tokens, hn, emptyToken, tokenValue, Ne.symm (Fin.castSucc_ne_last _)]
    obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hn
    have hb : (x i).length ≤ 2 ^ s.1.val := by
      rw [← h.index hi.symm]
      exact (le_max_right _ _).trans (Nat.le_pow_clog (by decide) _)
    simp [tokens, ← hi, tokenValue_encode W _ _ (hu i) hb]
  simp_rw [he]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  obtain ⟨s, hs, hu⟩ := h.covers hu i
  rw [Finset.prod_eq_single s]
  · exact ite_eq_left hs
  · intro z _ hz
    exact ite_eq_right (mt (hu z) hz)
  · simp

end Unification.OmegaNetworks.Transcript.RAM
end

/-!
# Encoding processor records without multiplicity

A transcript need only satisfy the aggregate and pointwise bounds when
it is accepted. The unused slots have prescribed contents.
-/

noncomputable section
namespace Unification.OmegaNetworks.Transcript
open Finset Classical

variable {P V k : ℕ} {R : Type}

def readRecord (x : Fin P → R) : Fin (P + 1) → Option (Fin P × R) :=
  Fin.lastCases none (fun p => some (p, x p))

def name : Option (Fin P × R) → Fin (P + 1)
  | none => Fin.last P
  | some (p, _) => p.castSucc

@[simp] theorem name_read (x : Fin P → R) (p : Fin (P + 1)) : name (readRecord x p) = p := by
  induction p using Fin.lastCases <;> simp [name, readRecord]

abbrev Records (P V k : ℕ) (R : Type) := Slot P V k → Option (Fin P × R)

/-- All occupied positions have the right charge and payload. An inactive
position carries no payload. -/
def Encodes (c : Fin P → R → ℕ) (x : Fin P → R) (y : Records P V k R) : Prop :=
  (∀ j : Fin (k + 1), OrderedSeats (bucket (fun p => c p (x p)) j.val)
    (fun s => name (y ⟨j, s⟩))) ∧
  ∀ s, y s = readRecord x (name (y s))

theorem unique_encoding (c : Fin P → R → ℕ) (x : Fin P → R)
    (hp : ∀ i, 0 < c i (x i)) (hs : ∑ i, c i (x i) ≤ V) :
    ∃! y : Records P V k R, Encodes c x y := by
  have h (j : Fin (k + 1)) := unique_seats _ (bucket_capacity hp hs j)
  let y : Records P V k R := fun s => readRecord x ((h s.1).choose s.2)
  refine ⟨y, ⟨?_, ?_⟩, ?_⟩
  · intro j; simpa only [y, name_read] using (h j).choose_spec.1
  · intro s; simp only [y, name_read]
  · intro z hz
    funext ⟨j, t⟩
    rw [hz.2]
    have he := (h j).choose_spec.2 _ (hz.1 j)
    exact congrArg (readRecord x) (congrFun he t)

theorem Encodes.covers {c : Fin P → R → ℕ} {x : Fin P → R} {y : Records P V k R}
    (h : Encodes c x y) (hc : ∀ i, c i (x i) ≤ 2 ^ k) (p : Fin P) :
    ∃ s : Slot P V k, y s = some (p, x p) := by
  have hp : Nat.clog 2 (c p (x p)) ≤ k := (Nat.clog_le_iff_le_pow (by decide)).mpr (hc p)
  let j : Fin (k + 1) := ⟨_, Nat.lt_succ_of_le hp⟩
  obtain ⟨i, hi⟩ := ((h.1 j).2.1 p).mpr (by simp [bucket, j])
  refine ⟨⟨j, i⟩, ?_⟩
  change name (y ⟨j, i⟩) = p.castSucc at hi
  rw [h.2, hi]; simp [readRecord]

theorem Encodes.unique {c : Fin P → R → ℕ} {x z : Fin P → R} {y : Records P V k R}
    (h : Encodes c x y) (hc : ∀ i, c i (x i) ≤ 2 ^ k) (hz : Encodes c z y) : x = z := by
  funext p
  obtain ⟨s, he⟩ := h.covers hc p
  have ht := hz.2 s
  simpa [he, name, readRecord] using ht

/-- A bijective witness relation preserves a weighted sum in all
characteristics. Rejected configurations can have arbitrary lengths. -/
theorem encode_sum {F : Type} [AddCommMonoid F] [Fintype R]
    (c : Fin P → R → ℕ) (good : (Fin P → R) → Prop) (f : (Fin P → R) → F)
    (g : Records P V k R → F)
    (bounds : ∀ x, good x → (∀ i, 0 < c i (x i) ∧ c i (x i) ≤ 2 ^ k) ∧ ∑ i, c i (x i) ≤ V)
    (match_value : ∀ x y, good x → Encodes c x y → g y = f x)
    (reject : ∀ y, (¬∃ x, good x ∧ Encodes c x y) → g y = 0) :
    ∑ y, g y = ∑ x, if good x then f x else 0 := by
  have row (y : Records P V k R) :
      g y = ∑ x, if good x ∧ Encodes c x y then f x else 0 := by
    by_cases h : ∃ x, good x ∧ Encodes c x y
    · obtain ⟨x, hx, he⟩ := h
      have hu (z) : good z ∧ Encodes c z y ↔ z = x :=
        ⟨fun hz => (he.unique (fun i => ((bounds x hx).1 i).2) hz.2).symm,
          fun ez => ez.symm ▸ And.intro hx he⟩
      simp only [hu, sum_ite_eq', mem_univ, ite_true]
      exact match_value x y hx he
    · rw [reject y h]
      simp only [not_exists] at h
      simp only [h, ite_false, sum_const_zero]
  simp_rw [row]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : good x
  · obtain ⟨hp, hs⟩ := bounds x hx
    obtain ⟨y, hy, hu⟩ := unique_encoding (k := k) c x (fun i => (hp i).1) hs
    have hz (z) : Encodes c x z ↔ z = y := ⟨hu z, fun e => e.symm ▸ hy⟩
    simp only [hx, true_and, hz, sum_ite_eq', mem_univ, ite_true]
  · simp only [hx, false_and, ite_false, sum_const_zero]

end Unification.OmegaNetworks.Transcript
end

section
/-!
# Connecting local weighted checks by packet communication

A sheet has fixed positions for guesses, advice, and message records.
Inactive records carry distinct dummy identifiers. The local factors
may include previously realized subnetworks or individual dictionary
entries. There is a single global check on the message tapes.
-/

namespace Unification.OmegaNetworks.Transcript

structure Sheet (K : Type) (x y : Wire) (j H w : ℕ) where
  privateBits : Wire
  I : Type
  [finite : Fintype I]
  port : I → Wire
  data : ∀ i, Val (port i) → K
  read : ∀ i, slots (port i) → slots (.pair (.pair x y) privateBits)
  messages : slots (tree j (Messages.row H w)) → slots (.pair (.pair x y) privateBits)

attribute [instance] Sheet.finite

noncomputable section
namespace Sheet
open Classical

variable {K : Type} [Field K] {a b : Wire} {j H w : ℕ} (S : Sheet K a b j H w)

def eval (x : Val a) (y : Val b) : K :=
  ∑ z : Val S.privateBits,
    if Messages.valid j H w (Install.project S.messages ((x, y), z))
    then ∏ i, S.data i (Install.project (S.read i) ((x, y), z)) else 0

def volume (cost : S.I → ℕ) :=
  wd a + wd b + wd S.privateBits + ∑ i, cost i

private def allPorts : Option S.I → Wire
  | none => tree j (Messages.row H w)
  | some i => S.port i

private def allData : (i : Option S.I) → Val (S.allPorts i) → K
  | none => fun x => if Messages.valid j H w x then 1 else 0
  | some i => S.data i

private def allReads : (i : Option S.I) → slots (S.allPorts i) → slots (.pair (.pair a b) S.privateBits)
  | none => S.messages
  | some i => S.read i

theorem build {F : Type} [Field F] [Algebra F K] {r m : ℕ} {L : Set (Table K)}
    (hr : 3 ≤ r) (tag : Radix.Tag F j (H + w + 2) m) (cost : S.I → ℕ)
    (localChecks : ∀ i, ∃ s ≤ cost i, Wide K r L (S.port i) .unit (fun x _ => S.data i x) s) :
    ∃ s ≤ 9 * S.volume cost + 36 * (m + 10000 * 2 ^ j * (w + (1 + H) * (j + 1) ^ 2)),
      Wide K r L a b S.eval s := by
  obtain ⟨n, hn, check⟩ := Messages.net tag
  let t : Option S.I → ℕ := fun i => i.elim (4 * n) cost
  have factors (i : Option S.I) :
      ∃ s ≤ t i, Wide K r L (S.allPorts i) .unit (fun x _ => S.allData i x) s := by
    cases i with
    | some i => exact localChecks i
    | none =>
      have hm := check.map (algebraMap F K)
      simp only [apply_ite (algebraMap F K), map_one, map_zero] at hm
      exact hm.includeWide hr
  obtain ⟨s, hs, hw⟩ := wide S.allPorts S.allData t S.allReads hr factors
  refine ⟨s, ?_, ?_⟩
  · rw [Fintype.sum_option] at hs
    dsimp [volume, t] at hs ⊢
    omega
  · have he : value S.allPorts S.allData S.allReads = S.eval := by
      funext x y
      unfold value eval
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Fintype.prod_option]
      simp only [allPorts, allData, allReads]
      split_ifs <;> simp_all only [ite_true, ite_false, one_mul, zero_mul]
    rwa [he] at hw

end Sheet
end
end Unification.OmegaNetworks.Transcript
end

section
/-!
# Cost of fixed transcript communication

Choose a power of the height large enough for the wide-record routing
estimate and the ordinary sort of the headers. Local polylogarithmic
losses and a small power spent on routing fit within any positive slack.
-/

namespace Unification.OmegaNetworks.Transcript.Sheet
open Filter

private theorem widths (A h j H : ℕ) (hh : 1 ≤ h) (hj : j ≤ h ^ 2) (hH : H ≤ h ^ 2) :
    let w := h ^ (2 * A + 6)
    j ^ A ≤ H + w + 2 ∧ H + w + 2 ≤ 4 * w ∧ w + (1 + H) * (j + 1) ^ 2 ≤ 9 * w := by
  let w := h ^ (2 * A + 6)
  have hw : h ^ 6 ≤ w := pow_le_pow_right₀ hh (by omega)
  have h2 : 1 ≤ h ^ 2 := one_le_pow₀ hh
  have h6 : h ^ 2 ≤ h ^ 6 := pow_le_pow_right₀ hh (by decide)
  have hscale : j ^ A ≤ w := calc
    _ ≤ (h ^ 2) ^ A := Nat.pow_le_pow_left hj _
    _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ hh (by omega)
  have hheads : (1 + H) * (j + 1) ^ 2 ≤ 8 * w := calc
    _ ≤ (2 * h ^ 2) * (2 * h ^ 2) ^ 2 := by gcongr <;> omega
    _ = 8 * h ^ 6 := by ring
    _ ≤ 8 * w := Nat.mul_le_mul_left _ hw
  change j ^ A ≤ H + w + 2 ∧ H + w + 2 ≤ 4 * w ∧ w + (1 + H) * (j + 1) ^ 2 ≤ 9 * w
  omega

private theorem eventually_small {τ ζ : ℝ} (hz : 2 * ζ < τ) (q : ℕ) (C : ℝ) :
    ∀ᶠ h : ℕ in atTop, C * (h : ℝ) ^ (2 * ζ) * (Real.log h) ^ q ≤ (h : ℝ) ^ τ := by
  have he := (isLittleO_log_rpow_rpow_atTop (q : ℝ) (sub_pos.mpr hz)).const_mul_left C
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually he.eventuallyLE] with h hh hb
  have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
  rw [Real.rpow_natCast, Real.norm_of_nonneg (Real.rpow_nonneg hh'.le _)] at hb
  calc
    _ = C * (Real.log h) ^ q * (h : ℝ) ^ (2 * ζ) := by ring
    _ ≤ (h : ℝ) ^ (τ - 2 * ζ) * (h : ℝ) ^ (2 * ζ) :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans hb) (by positivity)
    _ = _ := by rw [← Real.rpow_add hh', sub_add_cancel]

/-- Fix the chunk width and processor overhead before fixing the exponent on
local logarithmic factors. In particular, the latter can affect the threshold
but cannot enter the polynomial exponent on the number of processors. -/
theorem realizes {F : Type} [Field F] (wide : Radix.WideTag F)
    {τ : ℝ} (hτ : 0 < τ) (c : ℕ) :
    ∃ A C₀ : ℕ, 1 < A ∧ ∀ q : ℕ, ∀ᶠ h : ℕ in atTop,
    ∀ (K : Type) [Field K] [Algebra F K] (x y : Wire) (P V j H r : ℕ) (L : Set (Table K))
      (S : Sheet K x y j H (h ^ A)) (cost : S.I → ℕ),
      1 ≤ j → j ≤ h ^ 2 → H ≤ h ^ 2 → 3 ≤ r →
      (∀ i, ∃ s ≤ cost i, Wide K r L (S.port i) .unit (fun t _ => S.data i t) s) →
      (S.volume cost + 2 ^ j * h ^ A : ℕ) ≤ (Real.log h) ^ q * (V + (P : ℝ) * h ^ (A + c)) →
      ∃ s, Wide K r L x y S.eval s ∧ (s : ℝ) ≤ (h : ℝ) ^ τ * V + P * (h : ℝ) ^ C₀ := by
  let ζ := min τ 1 / 4
  have hz : 0 < ζ := by unfold ζ; positivity
  have hz' : 2 * ζ < min τ 1 := by unfold ζ; linarith [lt_min hτ (by norm_num : (0 : ℝ) < 1)]
  obtain ⟨B, _, C, ht⟩ := wide ζ hz
  have hc : 0 ≤ C := by
    obtain ⟨m, _, hb⟩ := ht 1 1 le_rfl (by simp)
    norm_num at hb
    linarith [Nat.cast_nonneg (α := ℝ) m]
  let A := 2 * B + 6
  let D := 9 + 36 * (4 * C + 90000)
  have hd : 0 < D := by unfold D; positivity
  refine ⟨A, A + c + 1, by unfold A; omega, fun q => ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_small hz' q D]
    with h hh hsmall K _ _ x y P V j H r L S cost hj hj' hH hr localChecks hvol
  let w := h ^ A
  have hh' : 1 ≤ (h : ℝ) := by exact_mod_cast hh
  obtain ⟨hwidth, hdata, hheads⟩ := widths B h j H hh hj' hH
  obtain ⟨m, hm, hcost⟩ := ht j (H + w + 2) hj hwidth
  obtain ⟨s, hs, hsnet⟩ := S.build hr hm cost localChecks
  refine ⟨s, hsnet, ?_⟩
  let t := (h : ℝ) ^ (2 * ζ)
  have ht' : 1 ≤ t := Real.one_le_rpow hh' (by positivity)
  have hjz : (j : ℝ) ^ ζ ≤ t := calc
    _ ≤ ((h : ℝ) ^ 2 : ℝ) ^ ζ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hj') hz.le
    _ = _ := by unfold t; rw [← Real.rpow_natCast_mul (by positivity)]; norm_num
  let U : ℝ := 2 ^ j * w
  have hU : 0 ≤ U := by unfold U; positivity
  have hcm : (m : ℝ) ≤ 4 * C * U * t := calc
    _ ≤ C * (2 : ℝ) ^ j * (H + w + 2 : ℕ) * (j : ℝ) ^ ζ := hcost
    _ ≤ C * (2 : ℝ) ^ j * (4 * (w : ℝ)) * t := by gcongr; exact_mod_cast hdata
    _ = _ := by unfold U; ring
  have hcs : s ≤ 9 * S.volume cost + 36 * (m + 90000 * (2 ^ j * w)) := by
    refine hs.trans ?_
    rw [show 90000 * (2 ^ j * w) = 10000 * 2 ^ j * (9 * w) by ring]
    gcongr
  have hnet : (s : ℝ) ≤ 9 * (S.volume cost : ℝ) + 36 * ((m : ℝ) + 90000 * U) := by
    unfold U; exact_mod_cast hcs
  have hst : (s : ℝ) ≤ D * t * ((S.volume cost : ℝ) + U) := by
    have h1 : 9 ≤ D * t := by unfold D; nlinarith
    have h2 : 36 * (4 * C * t + 90000) ≤ D * t := by unfold D; nlinarith
    nlinarith only [hnet, hcm, mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (S.volume cost)),
      mul_le_mul_of_nonneg_right h2 hU]
  calc
    _ ≤ D * t * ((S.volume cost : ℝ) + U) := hst
    _ ≤ D * t * ((Real.log h) ^ q * (V + (P : ℝ) * h ^ (A + c))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [U, w, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hvol
    _ ≤ (h : ℝ) ^ (min τ 1) * (V + (P : ℝ) * h ^ (A + c)) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ ≤ _ := by
      rw [mul_add, pow_succ, mul_comm ((h : ℝ) ^ (min τ 1)) ((P : ℝ) * _), mul_assoc]
      have h₁ := Real.rpow_le_rpow_of_exponent_le hh' (min_le_left τ 1)
      have h₂ := Real.rpow_le_rpow_of_exponent_le hh' (min_le_right τ 1)
      rw [Real.rpow_one] at h₂
      gcongr

end Unification.OmegaNetworks.Transcript.Sheet
end

/-! # Verifying a deterministic controller on two named tapes -/

noncomputable section
namespace Unification.OmegaNetworks.Coloring

open Install
open scoped Classical
variable {F : Type} [Field F] {A D : Format} {f : A.obj → D.obj} {j k c : ℕ}

def graph (F : Type) [Field F] (A D : Format) (f : A.obj → D.obj)
    (z : A.pins ⊕ D.pins → Bool) : F :=
  if f (A.code.symm (z ∘ Sum.inl)) = D.code.symm (z ∘ Sum.inr) then 1 else 0

theorem Cheap.weight (h : Cheap F j k A D f c) :
    Weight F (graph F A D f) (2 ^ j * (100 + k) ^ c) := by
  obtain ⟨m, hf, hm⟩ := h
  let a := word A.width
  let b := word D.width
  let i : A.pins ≃ slots a := Fintype.equivOfCardEq (by simp [a, Format.width])
  let l : D.pins ≃ slots b := Fintype.equivOfCardEq (by simp [b, Format.width])
  obtain ⟨v, hv, hf⟩ := hf a b i l
  have hb : wd b = D.width := wd_word _
  apply Weight.of_layout (a := .pair a b) (i.sumCongr l)
  refine ⟨v + wd b, by omega, ?_⟩
  have hu (k : Val a → Val b → F) (hk : Net F a b k v) :
      Net F (.pair a b) .unit (fun x _ => k x.1 x.2) (v + wd b) := by
    have both := (hk.par (Tagged.cap b)).pre (.assoc a b b)
    simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using
      (both.post (.swap _ _)).trace
  convert hu _ hf using 1
  funext z _
  have he (u : D.obj) : u = D.code.symm (bits b z.2 ∘ l) ↔
      (bits b).symm (D.code u ∘ l.symm) = z.2 := by
    rw [Equiv.eq_symm_apply, Equiv.symm_apply_eq]
    simp only [funext_iff, Function.comp_apply]
    exact ⟨fun h t => by simpa using h (l.symm t), fun h t => by simpa using h (l t)⟩
  change (if f (A.code.symm (bits a z.1 ∘ i)) = D.code.symm (bits b z.2 ∘ l) then (1 : F) else 0) = _
  simp only [he, Function.comp_apply]

end Unification.OmegaNetworks.Coloring
end

/-!
# Reading routed stations through a dictionary

Each station occupies exactly one installed seat. The other seats
are either dormant or encode withdrawn scalar factors.
-/

noncomputable section
namespace Unification.OmegaNetworks.Transcript

open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {d U : ℕ} {T J : Type}

structure Dispatch (D : Dictionary F d) (U : ℕ) (G : Diagram F x y)
    (T : Type) (width : J → ℕ) extends Route G T where
  place : Selector G.V J
  label : G.V → Fin d → Bool
  correct : ∀ v, D.table (label v) = G.table v
  size : ∀ v, d + G.arity v ≤ U ∧ d + G.arity v ≤ 2 ^ (width (place.write v))
  extra : (s : J) → (RAM.token (width s)).obj

namespace Dispatch
variable {D : Dictionary F d} {G : Diagram F x y} {width : J → ℕ}
  (P : Dispatch D U G T width)

def request (a : Val x) (b : Val y) (q : T → Bool) (v : G.V) : List Bool :=
  query (P.label v) (G.table v) (Sum.elim (exterior a b) q ∘ P.tap v)

def emit (a : Val x) (b : Val y) (q : T → Bool) (s : J) : (RAM.token (width s)).obj :=
  (P.place.read s).elim (P.extra s) (fun v => RAM.encodeToken _ (P.request a b q v))

def factor (s : J) : F :=
  if P.place.read s = none then RAM.tokenValue U D.eval (width s) (P.extra s) else 1

variable [Fintype J]

def scalar : F := ∏ s, P.factor s

theorem product (a : Val x) (b : Val y) (q : T → Bool) :
    (∏ s, RAM.tokenValue U D.eval (width s) (P.emit a b q s)) =
      P.scalar * ∏ v, P.toRoute.vertex a b q v := by
  have he (s : J) : RAM.tokenValue U D.eval (width s) (P.emit a b q s) =
      P.factor s * ∏ v, if s = P.place.write v then P.toRoute.vertex a b q v else 1 := by
    simp_rw [← P.place.valid]
    unfold emit factor
    cases h : P.place.read s with
    | none => simp
    | some v =>
      have hl : (P.request a b q v).length = d + G.arity v := query_length _ _ _
      have hv := P.size v
      rw [← (P.place.valid _ _).mp h] at hv
      simp only [Option.elim_some, reduceCtorEq, ite_false, one_mul, Option.some.injEq,
        Finset.prod_ite_eq, Finset.mem_univ, ite_true]
      rw [RAM.tokenValue_encode _ _ _ (hl.le.trans hv.1) (hl.le.trans hv.2)]
      exact D.eval_query _ _ (P.correct v) _
  simp_rw [he]
  rw [Finset.prod_mul_distrib, Finset.prod_comm]
  simp only [scalar, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

end Dispatch
end Unification.OmegaNetworks.Transcript
end

/-!
# Contracting a selected family

Control bits include intermediate deterministic decisions. A valid
selector has only one encoding. Payload bits may include paths and
padding; each internal edge retains exactly one independent bit.
-/

noncomputable section
namespace Unification.OmegaNetworks.Transcript

open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {d U : ℕ} {T J I C : Type}
  {width : J → ℕ} {D : Dictionary F d} {G : I → Diagram F x y}

namespace Dispatch

variable (S : Selector I C) (P : ∀ i, Dispatch D U (G i) T width)

def authorized (a : Val x) (b : Val y) (c : C) (t : T → Bool) : Prop :=
  ∃ i, S.read c = some i ∧ (P i).copies.Agrees (exterior a b) t

/-- Multiplicity is checked on both levels, first the internal wires
of a summand and then the index of the summand. -/
theorem sum [Fintype I] [Fintype C] [Fintype T] [Fintype J] (a : Val x) (b : Val y)
    (ok : C → (T → Bool) → Prop)
    (calls : C → (T → Bool) → (s : J) → (RAM.token (width s)).obj)
    (allowed : ∀ c t, ok c t ↔ authorized S P a b c t)
    (reads : ∀ i t, (P i).copies.Agrees (exterior a b) t →
      calls (S.write i) t = (P i).emit a b t) :
    (∑ c, ∑ t, if ok c t then ∏ s, RAM.tokenValue U D.eval (width s) (calls c t s) else 0) =
      ∑ i, (P i).scalar * (G i).eval a b := by
  rw [← S.sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  cases h : S.read c with
  | none =>
    have he (t) : ¬ok c t := by simp [allowed, authorized, h]
    simp [he]
  | some i =>
    have he (t) : ok c t ↔ (P i).copies.Agrees (exterior a b) t := by
      simp only [allowed, authorized, h, Option.some.injEq, exists_eq_left']
    simp only [Option.elim_some]
    rw [← (P i).toRoute.contract, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hx : ok c t
    · rw [ite_eq_left hx, (S.valid _ _).mp h, reads _ _ ((he _).mp hx), product]
      simp only [Route.value, ite_eq_left ((he _).mp hx)]
    · rw [ite_eq_right hx, Route.value, ite_eq_right (mt (he _).mpr hx), mul_zero]

end Dispatch
end Unification.OmegaNetworks.Transcript
end

/-!
# A charged sheet of bit-RAM processors

The fixed actors hold the static inputs. The other actors are
dyadic slots. Their programs read public or guessed bits, check
local consistency, and emit dictionary calls. The packet tape
uses the same bit sources.
-/

noncomputable section
namespace Unification.OmegaNetworks.Transcript.RAM

abbrev Actor (P V k : ℕ) := Fin P ⊕ Slot P V k

def quota {P V k : ℕ} : Actor P V k → ℕ := Sum.elim (fun _ => 1) capacity

/-- A variable-length transcript in dyadic slot form. -/
structure Layout (x y : Wire) (P V k j H w U : ℕ) where
  hidden : Wire
  port : Actor P V k → Wire
  processor : (i : Actor P V k) → Processor (port i) (quota i) U
  read : ∀ i, slots (port i) → slots (.pair (.pair x y) hidden)
  messages : slots (tree j (Messages.row H w)) → slots (.pair (.pair x y) hidden)

variable {x y : Wire} {P V k j H w U : ℕ} {F : Type} [Field F]

namespace Layout

variable (L : Layout x y P V k j H w U) (W : List Bool → F)

def sheet : Sheet F x y j H w where
  privateBits := L.hidden
  I := Actor P V k
  port := L.port
  data i z := (L.processor i).value W (bits (L.port i) z)
  read := L.read
  messages := L.messages

theorem localChecks (i : Actor P V k) :
    ∃ n ≤ (L.processor i).cost, Wide F (8 * (U + 1)) (labels U W)
      (L.port i) .unit (fun z _ => (L.sheet W).data i z) n :=
  (L.processor i).build W _ (Equiv.refl _)

/-- Resource bounds before verification. `B` absorbs polylogarithmic
factors, `C` the per-processor allowance, including partial packets. -/
structure Fits (B C : ℕ) : Prop where
  base : 100 ≤ B
  buckets : k + 1 ≤ B
  dictionary : ceiling U + 1 ≤ B
  perimeter : wd x + wd y + wd L.hidden + 2 ^ j * w ≤ B * (V + P * C)
  inputs : ∀ i, wd (L.port i) ≤ B * (quota i + C)
  time : ∀ i, 2 ^ (L.processor i).clock ≤ B * (quota i + C)
  widths : ∀ i, 100 + (L.processor i).clock + (L.processor i).addressBits ≤ B
  gates : ∀ i, 2 ^ ((L.processor i).fanIn + 3) ≤ B

private theorem actor_sum (C : ℕ) (hC : 1 ≤ C) :
    ∑ i : Actor P V k, (quota i + C) ≤ 3 * (k + 1) * (V + P * C) := by
  rw [Fintype.sum_sum_type]
  simp only [quota, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
  have h₁ := sum_capacity P V k
  have h₂ := Nat.mul_le_mul_right C (Transcript.card_slots P V k)
  have h₃ : P ≤ P * C := Nat.le_mul_of_pos_right P hC
  have h₄ : P * C ≤ (k + 1) * (P * C) := Nat.le_mul_of_pos_left _ (by omega)
  linarith only [h₁, h₂, h₃, h₄, Nat.zero_le ((k + 1) * V)]

variable {B C : ℕ}

private theorem Fits.actor_bound (h : L.Fits B C) (hC : 1 ≤ C) (i : Actor P V k) :
    (L.processor i).cost ≤ 3000 * B ^ 101 * (quota i + C) := by
  let t := quota i + C
  have ht : 0 < t := by unfold t; omega
  have hB : 0 < B := lt_of_lt_of_le (by decide) h.base
  have hpow : B ≤ B ^ 100 := Nat.le_pow (by decide)
  have hp : 0 < B ^ 100 := pow_pos hB _
  have hg : 3 + 4 * (100 + (L.processor i).clock + (L.processor i).addressBits) ^ 100
      + 32 * 2 ^ ((L.processor i).fanIn + 3) ≤ 39 * B ^ 100 := by
    have h₁ := Nat.pow_le_pow_left (h.widths i) 100
    have h₂ := (h.gates i).trans hpow
    omega
  have he := Nat.mul_le_mul (h.time i) hg
  have hd : (ceiling U + 1) * quota i ≤ B * t := Nat.mul_le_mul h.dictionary (Nat.le_add_right _ _)
  have hi := h.inputs i
  change wd (L.port i) ≤ B * t at hi
  have hcost : (L.processor i).cost ≤ 9 * (B * t + B * t * (39 * B ^ 100) + 194 + 10 * (B * t)) := by
    unfold Processor.cost Program.expense
    change _ ≤ B * t * (39 * B ^ 100) at he
    rw [mul_assoc 10]
    omega
  refine hcost.trans ?_
  change _ ≤ 3000 * B ^ 101 * t
  rw [show B ^ 101 = B * B ^ 100 from pow_succ' _ _]
  generalize B ^ 100 = a at hp ⊢
  have hbt : 0 < B * t := mul_pos hB ht
  linarith only [hbt, Nat.le_mul_of_pos_right (B * t) hp]

theorem Fits.volume (h : L.Fits B C) (hC : 1 ≤ C) :
    (L.sheet W).volume (fun i => (L.processor i).cost) + 2 ^ j * w ≤ B ^ 104 * (V + P * C) := by
  have ha := Finset.sum_le_sum (s := Finset.univ) (fun i _ => Fits.actor_bound L h hC i)
  rw [← Finset.mul_sum] at ha
  have hb : (∑ i : Actor P V k, (quota i + C)) ≤ 3 * B * (V + P * C) :=
    (actor_sum C hC).trans (by gcongr; exact h.buckets)
  have hc := ha.trans (Nat.mul_le_mul_left _ hb)
  have hd : (L.sheet W).volume (fun i => (L.processor i).cost) + 2 ^ j * w ≤
      B * (V + P * C) + 3000 * B ^ 101 * (3 * B * (V + P * C)) := by
    change wd x + wd y + wd L.hidden + (∑ i, (L.processor i).cost) + 2 ^ j * w ≤ _
    have := h.perimeter
    omega
  refine hd.trans ?_
  rw [show B ^ 104 = B ^ 102 * B ^ 2 from pow_add B 102 2,
    show B * (V + P * C) + 3000 * B ^ 101 * (3 * B * (V + P * C)) = (B + 9000 * B ^ 102) * (V + P * C) by ring]
  apply Nat.mul_le_mul_right
  have h₁ : B ≤ B ^ 102 := Nat.le_pow (by decide)
  have h₂ : 10000 ≤ B ^ 2 := by nlinarith only [h.base]
  have := Nat.mul_le_mul_left (B ^ 102) h₂
  omega

end Layout
end Unification.OmegaNetworks.Transcript.RAM
end

section
/-!
# Realization of a charged slot transcript

This is the slot normal form for the transcript estimate. A fixed
layout supplies the programs, their wiring and the packet format.
The bound has no network-cost or network-existence premise for any
local processor.
-/

namespace Unification.OmegaNetworks.Transcript.RAM.Layout

open Filter

theorem realizes {F : Type} [Field F] (wide : Radix.WideTag F) {τ : ℝ} (hτ : 0 < τ) (c : ℕ) :
    ∃ A C₀ : ℕ, 1 < A ∧ ∀ q : ℕ, ∀ᶠ h : ℕ in atTop,
    ∀ (K : Type) [Field K] [Algebra F K] (x y : Wire) (P V k j H U B : ℕ)
      (L : Layout x y P V k j H (h ^ A) U) (W : List Bool → K),
      1 ≤ j → j ≤ h ^ 2 → H ≤ h ^ 2 → (B : ℝ) ≤ (Real.log h) ^ q → L.Fits B (h ^ (A + c)) →
      ∃ s, Wide K (8 * (U + 1)) (labels U W) x y (L.sheet W).eval s ∧
        (s : ℝ) ≤ (h : ℝ) ^ τ * V + P * (h : ℝ) ^ C₀ := by
  obtain ⟨A, C₀, hA, ht⟩ := Sheet.realizes wide hτ c
  refine ⟨A, C₀, hA, fun q => ?_⟩
  filter_upwards [ht (q * 104), eventually_ge_atTop 1] with h he hh
    K _ _ x y P V k j H U B L W hj hlen hH hB hf
  refine he K x y P V j H (8 * (U + 1)) (labels U W) (L.sheet W)
    (fun i => (L.processor i).cost) hj hlen hH (by omega) (L.localChecks W) ?_
  have hv := Fits.volume L W hf (one_le_pow₀ hh)
  calc
    _ ≤ (↑(B ^ 104 * (V + P * h ^ (A + c)) : ℕ) : ℝ) := Nat.cast_le.mpr hv
    _ = (B : ℝ) ^ 104 * ((V : ℝ) + P * (h : ℝ) ^ (A + c)) := by push_cast; rfl
    _ ≤ _ := by
      rw [pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hB 104) (by positivity)

end Unification.OmegaNetworks.Transcript.RAM.Layout
end

/-!
# Recovering the sum over processor records

The three layout checks are the bucket order, the capacity claimed
by each active slot, and occurrence of each processor exactly once.
An accepted encoding can therefore be decoded without multiplicity.
-/

noncomputable section
namespace Unification.OmegaNetworks.Transcript

open scoped Classical
variable {P V k : ℕ} {R : Type} {c : Fin P → R → ℕ} {y : Records P V k R}

structure Canonical (c : Fin P → R → ℕ) (y : Records P V k R) : Prop where
  sorted : ∀ j : Fin (k + 1), Monotone (fun i => name (y ⟨j, i⟩))
  fits : ∀ s p r, y s = some (p, r) → Nat.clog 2 (c p r) = s.1.val
  occurs : ∀ p, ∃! s, ∃ r, y s = some (p, r)

theorem Canonical.records (h : Canonical c y) : ∃ x, Encodes c x y := by
  choose s hs hu using h.occurs
  choose x hx using hs
  have hh (i p r) (he : y i = some (p, r)) : i = s p ∧ r = x p := by
    have eq := hu p i ⟨r, he⟩
    rw [eq, hx] at he
    exact ⟨eq, (Prod.mk.inj (Option.some.inj he)).2.symm⟩
  have he (i p) (hi : name (y i) = p.castSucc) : i = s p := by
    cases hv : y i with
    | none => simp [hv, name, Ne.symm (Fin.castSucc_ne_last p)] at hi
    | some z =>
      obtain ⟨q, r⟩ := z
      have hpq : q = p := by simpa [hv, name] using hi
      exact hpq ▸ (hh _ _ _ hv).1
  refine ⟨x, fun j => ⟨h.sorted j, ?_, ?_⟩, ?_⟩
  · intro p
    simp only [bucket, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h.fits _ _ _ (hx p)]
    constructor
    · rintro ⟨i, hi⟩
      rw [← he _ _ hi]
    · intro eq
      have e : (s p).1 = j := Fin.ext eq
      subst j
      exact ⟨(s p).2, by simp [hx, name]⟩
  · intro i i' heq hlast
    obtain ⟨p, hp⟩ := Fin.exists_castSucc_eq.mpr hlast
    have hh := (he _ p hp.symm).trans (he _ p (heq.symm.trans hp.symm)).symm
    exact eq_of_heq (Sigma.mk.inj hh).2
  · intro i
    cases hv : y i with
    | none => simp [readRecord, name]
    | some z =>
      obtain ⟨p, r⟩ := z
      simp [readRecord, name, (hh i p r hv).2]

namespace RAM.Layout
variable {a b : Wire} {j H w U : ℕ} {F : Type} [Field F]
  (L : Layout a b P V k j H w U) (W : List Bool → F)

def entry (x : Val a) (y : Val b) (z : Val L.hidden) : F :=
  if Messages.valid j H w (Install.project L.messages ((x, y), z))
  then ∏ i, (L.sheet W).data i (Install.project (L.read i) ((x, y), z)) else 0

/-- Local decoding and inverse encoding on accepted records suffice.
Rejected private assignments may have noncanonical encodings. -/
theorem eval_records [Fintype R] (x : Val a) (y : Val b)
    (c : Fin P → R → ℕ) (good : (Fin P → R) → Prop) (value : (Fin P → R) → F)
    (read : Val L.hidden → Records P V k R) (write : Records P V k R → Val L.hidden)
    (bounds : ∀ z, good z → (∀ p, 0 < c p (z p) ∧ c p (z p) ≤ 2 ^ k) ∧ ∑ p, c p (z p) ≤ V)
    (live : ∀ b, L.entry W x y b ≠ 0 → Canonical c (read b) ∧ write (read b) = b ∧
      ∀ z, Encodes c z (read b) → good z)
    (accept : ∀ z s, good z → Encodes c z s → read (write s) = s ∧ L.entry W x y (write s) = value z) :
    (L.sheet W).eval x y = ∑ z, if good z then value z else 0 := by
  let f := L.entry W x y
  let g := fun s => ∑ b, if read b = s then f b else 0
  have hg : (L.sheet W).eval x y = ∑ s, g s := by
    change ∑ b, f b = _
    unfold g
    rw [Finset.sum_comm]
    simp
  rw [hg]
  apply encode_sum c good value g bounds
  · intro z s hz hs
    obtain ⟨h₁, h₂⟩ := accept z s hz hs
    unfold g
    rw [Finset.sum_eq_single (write s)]
    · simpa [h₁] using h₂
    · intro b _ hb
      split
      · rename_i he
        by_contra! hh
        exact hb ((live b hh).2.1.symm.trans (congrArg write he))
      · rfl
    · simp
  · intro s hs
    apply Finset.sum_eq_zero
    intro b _
    split
    · rename_i he
      by_contra! hb
      obtain ⟨hc, _, hv⟩ := live b hb
      obtain ⟨z, hz⟩ := hc.records
      exact hs ⟨z, hv z hz, he ▸ hz⟩
    · rfl

end RAM.Layout
end Unification.OmegaNetworks.Transcript
end

/-!
# From local controller observations to a weighted diagram family

The two observations are bit-level acceptance and the strings on
dictionary seats. Internal edges and exterior arguments are transported
by the declared equality links.
-/

noncomputable section
namespace Unification.OmegaNetworks.Transcript.RAM.Layout

open scoped Classical
variable {F : Type} [Field F] {x y : Wire} {P V k j H w U : ℕ}
  (L : Layout x y P V k j H w U)

abbrev Seat (P V k U : ℕ) := Σ i : Actor P V k, Calls (quota i) U

def depth (s : Seat P V k U) := s.2.1.val

def signals (a : Val x) (b : Val y) (z : Val L.hidden) (i : Actor P V k) :=
  (L.processor i).program.eval (bits (L.port i) (Install.project (L.read i) ((a, b), z)))

def ok (a : Val x) (b : Val y) (z : Val L.hidden) : Prop :=
  Messages.valid j H w (Install.project L.messages ((a, b), z)) ∧
    ∀ i, L.signals a b z i (L.processor i).accept = true

def calls (a : Val x) (b : Val y) (z : Val L.hidden) (s : Seat P V k U) :
    (token (depth s)).obj :=
  (token (depth s)).code.symm (L.signals a b z s.1 ∘ (L.processor s.1).call s.2)

theorem entry_eq (W : List Bool → F) (a : Val x) (b : Val y) (z : Val L.hidden) :
    L.entry W a b z =
      if L.ok a b z then ∏ s, tokenValue U W (depth s) (L.calls a b z s) else 0 := by
  unfold entry ok
  by_cases hm : Messages.valid j H w (Install.project L.messages ((a, b), z))
  swap
  · simp only [hm, false_and, ite_false]
  simp only [hm, true_and, ite_true]
  have hd (i : Actor P V k) :
      (L.sheet W).data i (Install.project (L.read i) ((a, b), z)) =
        if L.signals a b z i (L.processor i).accept then
          ∏ s, tokenValue U W (depth ⟨i, s⟩) (L.calls a b z ⟨i, s⟩) else 0 := rfl
  by_cases hp : ∀ i, L.signals a b z i (L.processor i).accept = true
  · rw [ite_eq_left hp, Fintype.prod_sigma]
    exact Finset.prod_congr rfl (fun i _ => (hd i).trans (ite_eq_left (hp i)))
  · rw [ite_eq_right hp]
    obtain ⟨i, hi⟩ := not_forall.mp hp
    exact Finset.prod_eq_zero (Finset.mem_univ i) ((hd i).trans (ite_eq_right hi))

variable {d : ℕ} {I C T : Type} (D : Dictionary F d) (G : I → Diagram F x y)

/-- Selector snapshots are encoded separately from the routed bits.
The dictionary data are checked only on accepted snapshots. -/
structure Implements where
  choice : Selector I C
  store : C × (T → Bool) ≃ Val L.hidden
  dispatch : ∀ i, Dispatch D U (G i) T (depth (P := P) (V := V) (k := k) (U := U))
  allowed : ∀ a b c t, L.ok a b (store (c, t)) ↔ Dispatch.authorized choice dispatch a b c t
  emits : ∀ a b i t, (dispatch i).copies.Agrees (exterior a b) t →
    L.calls a b (store (choice.write i, t)) = (dispatch i).emit a b t

theorem Implements.eval [Fintype I] [Fintype C] [Fintype T] (H : L.Implements D G (C := C) (T := T))
    (a : Val x) (b : Val y) :
    (L.sheet D.eval).eval a b = ∑ i, (H.dispatch i).scalar * (G i).eval a b := by
  change (∑ z, L.entry D.eval a b z) = _
  rw [← Equiv.sum_comp H.store, Fintype.sum_prod_type]
  simp_rw [entry_eq]
  exact Dispatch.sum H.choice H.dispatch a b _ _ (H.allowed a b) (H.emits a b)

end Unification.OmegaNetworks.Transcript.RAM.Layout
end

/-! # Labeled networks for a selected family of routed diagrams -/

noncomputable section
namespace Unification.OmegaNetworks.Transcript.RAM

open Filter
open scoped Classical

theorem labeled {K : Type} [Field K] {a b : Wire} {f : Val a → Val b → K}
    {W : List Bool → K} {U s : ℕ} (h : Wide K (8 * (U + 1)) (labels U W) a b f s) :
    Labeled f (ceiling U + 1) s (8 * (U + 1)) := by
  let L := (Finset.range (ceiling U + 1)).image (label U W)
  have he : (↑L : Set (Table K)) = labels U W := by
    ext
    simp [L, labels]
  exact ⟨L, Finset.card_image_le.trans_eq (Finset.card_range _), he.symm ▸ h⟩

theorem Layout.realizes_routes {F : Type} [Field F] (wide : Radix.WideTag F)
    {τ : ℝ} (hτ : 0 < τ) (c : ℕ) :
    ∃ A C₀ : ℕ, 1 < A ∧ ∀ q : ℕ, ∀ᶠ h : ℕ in atTop,
    ∀ (K I C T : Type) [Field K] [Algebra F K] [Fintype I] [Fintype C] [Fintype T]
      (x y : Wire) (P V k j H U B d : ℕ) (L : Layout x y P V k j H (h ^ A) U)
      (D : Dictionary K d) (G : I → Diagram K x y) (E : L.Implements D G (C := C) (T := T)),
      1 ≤ j → j ≤ h ^ 2 → H ≤ h ^ 2 → (B : ℝ) ≤ (Real.log h) ^ q → L.Fits B (h ^ (A + c)) →
      ∃ s, Labeled (fun a b => ∑ i, (E.dispatch i).scalar * (G i).eval a b)
        (ceiling U + 1) s (8 * (U + 1)) ∧ (s : ℝ) ≤ (h : ℝ) ^ τ * V + P * (h : ℝ) ^ C₀ := by
  obtain ⟨A, C, hA, ht⟩ := Layout.realizes wide hτ c
  refine ⟨A, C, hA, fun q => ?_⟩
  filter_upwards [ht q] with h he K I C T _ _ _ _ _ x y P V k j H U B d L D G E hj hj' hH hB hfit
  obtain ⟨s, hs, hcost⟩ := he K x y P V k j H U B L D.eval hj hj' hH hB hfit
  refine ⟨s, ?_, hcost⟩
  have hv : (L.sheet D.eval).eval = fun a b => ∑ i, (E.dispatch i).scalar * (G i).eval a b :=
    funext fun a => funext fun b => Layout.Implements.eval L D G E a b
  exact hv ▸ labeled hs

end Unification.OmegaNetworks.Transcript.RAM
end
