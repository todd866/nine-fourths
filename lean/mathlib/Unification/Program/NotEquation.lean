import Unification.Program.Program
import Mathlib.Data.Fintype.Card

/-!
# A program is not an equation: memory lower bounds and hysteresis

Premise 33 of `docs/ONTOLOGY.md`: a computer program with memory (hysteresis) is a different
category-theoretical object from a memoryless equation. This module proves that separation
by exact finite combinatorics.

**Definitions.**
* `IsEquation P`: `P`'s input-output map on histories equals a memoryless map `xs.map f`.
  `isEquation_iff_exists_unit` proves this is equivalent to run-equivalence with a one-state
  program `Mealy PUnit α β`.
* `Distinguishable P w`: a finite family of input histories `w : Fin k → List α` whose
  post-prefix suffix behaviors are pairwise distinct.
* `modCounter n`: an `n`-state reversible cyclic counter (`Fin n`, `step s () = (s + 1, s + 1 = 0)`).

**Proved.**
* `card_state_ge_of_distinguishable` (Myhill–Nerode lower bound): if `P` has `k` pairwise
  distinguishable prefixes, then every finite-state program `Q : Mealy τ α β` with the same
  input-output map on histories has `k ≤ Fintype.card τ`.
* `not_equation_of_two_distinguishable`: two distinguishable prefixes forbid any equation.
* `not_equation_of_mapOut`: if a projection of a program's outputs is not an equation, the
  program itself is not an equation.
* `modCounter_reversible`, `modCounter_stateReversible`, `modCounter_min_states`: for every
  `n ≥ 1`, `modCounter n` is a reversible `n`-state program whose history map equals no
  finite-state program with fewer than `n` states. For `n ≥ 2` it equals no equation
  (`modCounter_not_equation`).
* `hysteresisToggle_reversible`, `hysteresisToggle_not_equation`: concrete two-state
  reversible latch with hysteresis whose history map equals no equation.

**INPUT.** None (exact finite combinatorics).

**READING.** The minimum number of states required to realize a history map is the internal
dimension carried between layers. Changing scale changes this dimension; no single-state
equation can represent a reversible hysteretic bridge.
-/

namespace Unification.Program

open Mealy

universe u

variable {σ τ α β γ : Type*}

/-- An **equation** between layers is a program whose output at every step is a function of
the current input alone (memoryless: `P.run xs = xs.map f`). -/
def IsEquation (P : Mealy σ α β) : Prop :=
  ∃ f : α → β, ∀ xs : List α, P.run xs = xs.map f

/-- An equation is exactly a program observationally equivalent to a one-state program. -/
theorem isEquation_iff_exists_unit (P : Mealy σ α β) :
    IsEquation P ↔ ∃ Q : Mealy Unit α β, ∀ xs : List α, P.run xs = Q.run xs := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨Mealy.ofFn.{0} f, fun xs => (hf xs).trans (Mealy.run_ofFn.{0} f xs).symm⟩
  · rintro ⟨Q, hQ⟩
    let f : α → β := fun a => (Q.step () a).2
    have hrun : ∀ xs : List α, Q.runFrom () xs = ((), xs.map f) := by
      intro xs
      induction xs with
      | nil => rfl
      | cons a as ih =>
        rw [runFrom_cons]
        have h1 : (Q.step () a).1 = () := Subsingleton.elim _ _
        rw [h1, ih]
        rfl
    refine ⟨f, fun xs => (hQ xs).trans ?_⟩
    unfold Mealy.run
    have hi : Q.init = () := Subsingleton.elim _ _
    rw [hi, hrun]

/-- If a pure projection of `P`'s outputs is not an equation, `P` itself is not an equation. -/
theorem not_equation_of_mapOut {P : Mealy σ α β} (g : β → γ) (h : ¬ IsEquation (P.mapOut g)) :
    ¬ IsEquation P := by
  rintro ⟨f, hf⟩
  apply h
  refine ⟨g ∘ f, fun xs => ?_⟩
  rw [Mealy.run_mapOut, hf xs, List.map_map]

/-- If `P` is not an equation and `Q` preserves `P`'s output under some projection `π`, then
their sequential composition `P.comp Q` is not an equation. -/
theorem not_equation_of_comp_proj {P : Mealy σ₁ α β} {Q : Mealy σ₂ β γ} (π : γ → β)
    (hπ : ∀ ys : List β, (Q.run ys).map π = ys) (hP : ¬ IsEquation P) :
    ¬ IsEquation (P.comp Q) := by
  apply not_equation_of_mapOut π
  intro ⟨f, hf⟩
  apply hP
  refine ⟨f, fun xs => ?_⟩
  have h := hf xs
  rw [Mealy.run_mapOut, Mealy.run_comp, hπ] at h
  exact h

/-! ## Finite-combinatorial state lower bound (Myhill–Nerode) -/

/-- A family of `k` input histories `w : Fin k → List α` is **pairwise distinguishable** for
`P` if any two distinct histories produce different suffix outputs on some shared
continuation `z`. -/
def Distinguishable (P : Mealy σ α β) {k : ℕ} (w : Fin k → List α) : Prop :=
  ∀ i j : Fin k, i ≠ j →
    ∃ z : List α, (P.run (w i ++ z)).drop (w i).length ≠ (P.run (w j ++ z)).drop (w j).length

/-- **THEOREM (State-count lower bound).** If `P` has `k` pairwise distinguishable prefixes,
then every finite-state program `Q : Mealy τ α β` with the same input-output map on
histories has at least `k` states (`k ≤ Fintype.card τ`). -/
theorem card_state_ge_of_distinguishable [Fintype τ] {P : Mealy σ α β} {Q : Mealy τ α β}
    {k : ℕ} {w : Fin k → List α} (hdist : Distinguishable P w)
    (heq : ∀ xs : List α, Q.run xs = P.run xs) :
    k ≤ Fintype.card τ := by
  have hinj : Function.Injective (fun i : Fin k => Q.stateAfter (w i)) := by
    intro i j hij
    dsimp only at hij
    by_contra hne
    obtain ⟨z, hz⟩ := hdist i j hne
    apply hz
    rw [← heq (w i ++ z), ← heq (w j ++ z), Q.run_drop_append, Q.run_drop_append, hij]
  simpa using Fintype.card_le_of_injective _ hinj

/-- Two distinguishable prefixes forbid any one-state (equation) realization. -/
theorem not_equation_of_two_distinguishable {P : Mealy σ α β} {w : Fin 2 → List α}
    (hdist : Distinguishable P w) : ¬ IsEquation P := by
  rw [isEquation_iff_exists_unit]
  rintro ⟨Q, hQ⟩
  have hcard : 2 ≤ Fintype.card Unit :=
    card_state_ge_of_distinguishable hdist (fun xs => (hQ xs).symm)
  simp at hcard

/-! ## Concrete reversible family requiring `n` states -/

/-- Reversible `n`-state cyclic hysteresis program (`n ≥ 1`): each step advances the internal
phase `s ↦ s + 1` in `Fin n` and emits `true` iff the phase wraps back to `0`. -/
def modCounter (n : ℕ) [NeZero n] : Mealy (Fin n) Unit Bool where
  init := 0
  step s _ := (s + 1, decide (s + 1 = 0))

theorem modCounter_stateReversible (n : ℕ) [NeZero n] : (modCounter n).StateReversible := by
  intro _ s₁ s₂ h
  exact add_right_cancel h

theorem modCounter_reversible (n : ℕ) [NeZero n] : (modCounter n).Reversible :=
  (modCounter_stateReversible n).reversible

theorem modCounter_jointlyReversible (n : ℕ) [NeZero n] : (modCounter n).JointlyReversible := by
  rintro ⟨s₁, u₁⟩ ⟨s₂, u₂⟩ h
  cases u₁; cases u₂
  exact Prod.ext (add_right_cancel (congrArg Prod.fst h)) rfl

@[simp] theorem modCounter_step (n : ℕ) [NeZero n] (s : Fin n) (u : Unit) :
    (modCounter n).step s u = (s + 1, decide (s + 1 = 0)) := rfl

theorem modCounter_runFrom_state_val (n : ℕ) [NeZero n] (s : Fin n) (m : ℕ) :
    ((modCounter n).runFrom s (List.replicate m ())).1.val = (s.val + m) % n := by
  induction m generalizing s with
  | zero =>
    simp [Nat.mod_eq_of_lt s.isLt]
  | succ m ih =>
    simp only [List.replicate_succ, runFrom_cons, modCounter_step, ih]
    have h1 : (s + 1).val = (s.val + 1) % n := by simp [Fin.val_add]
    rw [h1, Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 m]

theorem modCounter_runFrom_getLast? (n : ℕ) [NeZero n] (s : Fin n) (m : ℕ) :
    ((modCounter n).runFrom s (List.replicate (m + 1) ())).2.getLast? =
      some (decide ((s.val + (m + 1)) % n = 0)) := by
  induction m generalizing s with
  | zero =>
    simp only [List.replicate_succ, List.replicate_zero, runFrom_cons, runFrom_nil,
      modCounter_step, List.getLast?_singleton]
    have h1 : (s + 1).val = (s.val + 1) % n := by simp [Fin.val_add]
    have hiff : (s + 1 = (0 : Fin n)) ↔ (s.val + 1) % n = 0 := by
      rw [Fin.ext_iff, Fin.val_zero, h1]
    exact congrArg some (decide_eq_decide.mpr hiff)
  | succ m ih =>
    have hne : ((modCounter n).runFrom (s + 1) (List.replicate (m + 1) ())).2 ≠ [] := by
      intro h
      have hlen := (modCounter n).runFrom_length (s + 1) (List.replicate (m + 1) ())
      rw [h] at hlen
      simp at hlen
    rw [List.replicate_succ, runFrom_cons, modCounter_step]
    change (decide (s + 1 = 0) :: ((modCounter n).runFrom (s + 1) (List.replicate (m + 1) ())).2).getLast? = _
    cases hlist : ((modCounter n).runFrom (s + 1) (List.replicate (m + 1) ())).2 with
    | nil => exact absurd hlist hne
    | cons b bs =>
      have hlast := ih (s + 1)
      rw [hlist] at hlast
      simp only [List.getLast?_cons_cons]
      rw [hlast]
      have h1 : (s + 1).val = (s.val + 1) % n := by simp [Fin.val_add]
      rw [h1, Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 (m + 1)]

/-- All `n` prefixes of length `0, 1, …, n - 1` are pairwise distinguishable for
`modCounter n`. -/
theorem modCounter_distinguishable (n : ℕ) [NeZero n] :
    Distinguishable (modCounter n) (fun i : Fin n => List.replicate i.val ()) := by
  intro i j hij
  wlog hlt : i.val < j.val generalizing i j
  · have hgt : j.val < i.val := lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hij (Fin.ext h.symm))
    obtain ⟨z, hz⟩ := this j i hij.symm hgt
    exact ⟨z, hz.symm⟩
  set k := n - j.val - 1 with hkdef
  have hk : k + 1 = n - j.val := by omega
  refine ⟨List.replicate (k + 1) (), fun heq => ?_⟩
  rw [(modCounter n).run_drop_append, (modCounter n).run_drop_append] at heq
  have hsi : (modCounter n).stateAfter (List.replicate i.val ()) = i := by
    apply Fin.ext
    unfold stateAfter
    rw [modCounter_runFrom_state_val]
    simp [modCounter, Nat.mod_eq_of_lt i.isLt]
  have hsj : (modCounter n).stateAfter (List.replicate j.val ()) = j := by
    apply Fin.ext
    unfold stateAfter
    rw [modCounter_runFrom_state_val]
    simp [modCounter, Nat.mod_eq_of_lt j.isLt]
  rw [hsi, hsj] at heq
  have hlast := congrArg List.getLast? heq
  rw [modCounter_runFrom_getLast?, modCounter_runFrom_getLast?, hk] at hlast
  have hj0 : (j.val + (n - j.val)) % n = 0 := by
    rw [Nat.add_sub_of_le j.isLt.le, Nat.mod_self]
  have hi0 : (i.val + (n - j.val)) % n ≠ 0 := by
    have hlt_n : i.val + (n - j.val) < n := by omega
    rw [Nat.mod_eq_of_lt hlt_n]
    omega
  rw [hj0] at hlast
  simp [hi0] at hlast

/-- **THEOREM (Arbitrary state dimension needed for reversible hysteresis).** For every
`n ≥ 1`, `modCounter n` is a reversible program with `n` states whose history map equals no
finite-state program with fewer than `n` states. -/
theorem modCounter_min_states (n : ℕ) [NeZero n] [Fintype τ] (Q : Mealy τ Unit Bool)
    (heq : ∀ xs : List Unit, Q.run xs = (modCounter n).run xs) :
    n ≤ Fintype.card τ :=
  card_state_ge_of_distinguishable (modCounter_distinguishable n) heq

/-- For `n ≥ 2`, `modCounter n` equals no memoryless equation. -/
theorem modCounter_not_equation (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    ¬ IsEquation (modCounter n) := by
  rw [isEquation_iff_exists_unit]
  rintro ⟨Q, hQ⟩
  have hcard : n ≤ Fintype.card Unit := modCounter_min_states n Q (fun xs => (hQ xs).symm)
  simp at hcard
  omega

/-! ## Concrete two-state reversible hysteresis latch -/

/-- A reversible two-state program with hysteresis (`toggleExample`): input `true` flips the
latch, input `false` holds it, and each step outputs the new latch state. -/
abbrev hysteresisToggle : Mealy Bool Bool Bool := toggleExample

theorem hysteresisToggle_reversible : hysteresisToggle.Reversible :=
  toggleExample_reversible

/-- `hysteresisToggle` equals no memoryless equation: reading `[true, true]` emits
`[true, false]`, so the same input `true` produces two different outputs depending on
history. -/
theorem hysteresisToggle_not_equation : ¬ IsEquation hysteresisToggle := by
  rintro ⟨f, hf⟩
  have h := hf [true, true]
  change [true, false] = [f true, f true] at h
  simp at h

/-- Existence theorem summarizing the category separation: for every `n ≥ 2` there is a
reversible `n`-state program whose history map equals no equation and no finite-state
program with fewer than `n` states. -/
theorem exists_reversible_not_equation (n : ℕ) (hn : 2 ≤ n) :
    ∃ (σ : Type) (_ : Fintype σ) (P : Mealy σ Unit Bool),
      Fintype.card σ = n ∧ P.Reversible ∧ ¬ IsEquation P ∧
      ∀ (τ : Type) [Fintype τ] (Q : Mealy τ Unit Bool),
        (∀ xs, Q.run xs = P.run xs) → n ≤ Fintype.card τ := by
  have : NeZero n := ⟨by omega⟩
  exact ⟨Fin n, inferInstance, modCounter n, Fintype.card_fin n, modCounter_reversible n,
    modCounter_not_equation n hn, fun τ _ Q hQ => modCounter_min_states n Q hQ⟩

end Unification.Program

#print axioms Unification.Program.isEquation_iff_exists_unit
#print axioms Unification.Program.card_state_ge_of_distinguishable
#print axioms Unification.Program.not_equation_of_two_distinguishable
#print axioms Unification.Program.modCounter_min_states
#print axioms Unification.Program.modCounter_not_equation
#print axioms Unification.Program.hysteresisToggle_not_equation
#print axioms Unification.Program.exists_reversible_not_equation
