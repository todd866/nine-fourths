import Unification.Landauer

/-!
# Steady registration: the heat bound and its scope

Referee point (c): "A lower bound on arithmetic operations does not by itself establish an equal
lower bound on bits irreversibly discarded (reversible computation). Either justify the
irreversible information loss or scope the conclusion to the registrar architecture."

We scope it. A *registrar* holds its records in a finite memory of `C` cells and keeps writing.
A record is the only copy of the registered event (the event source has moved on), so a cell
holding a record can be made blank again only by erasing it (`reset`); writing onto an occupied
cell is not allowed (an overwrite destroys the old record and is itself an erasure, so it is
counted as `reset` followed by `write`).

## What is defined
* `Op`, `step`, `run`: write/reset operations on the occupied set `s : Finset Cell`;
  `writes ops`, `resets ops` count them.
* `SteadyRegistrar`: a valid run on a memory `Cell` with `|Cell| = C`, together with one
  thermodynamic erasure process per reset, each erasing a uniformly distributed record bit.

## What is assumed
* The Second Law (Clausius 1865), as the field `second_law` of
  `Unification.Landauer.ThermodynamicProcess`, for each erasure.
* Each erased record is an unpredictable bit (`erased_uniform`, Landauer 1961). The
  reset model has no side information that could be used to erase a correlated copy.

## What is derived (`steady_registration_heat`)
1. Pigeonhole on occupancy: every valid run has `resets ≥ writes − C`.
2. Heat bound: total heat `≥ (w − C) kT ln 2` for `w` writes.
3. Tightness: for `w ≥ C ≥ 1` a registrar with exactly `w − C` resets and heat exactly
   `(w − C) kT ln 2` exists; so the minimal heat per event is `(w − C)/w · kT ln 2 → kT ln 2`.
4. Converse scope (the reversible loophole): if `C ≥ w`, a registrar writing `w` records with zero
   resets and zero heat exists. The bound applies exactly to registrars with bounded memory in
   steady state (`w > C`), not to computation in general.
-/

namespace Unification.SteadyRegistrar

open Finset Filter Unification.Landauer
open scoped Topology

/-- One operation on the memory. -/
inductive Op (Cell : Type*)
  /-- Write a record into a blank cell. -/
  | write (c : Cell)
  /-- Erase the record held in a cell, returning it to blank. -/
  | reset (c : Cell)

variable {Cell : Type*} [DecidableEq Cell]
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false

/-- One step on the occupied set; `none` if illegal (writing an occupied cell, resetting a blank
one). -/
def step (s : Finset Cell) : Op Cell → Option (Finset Cell)
  | .write c => if c ∈ s then none else some (insert c s)
  | .reset c => if c ∈ s then some (s.erase c) else none

/-- Running a list of operations. -/
def run : Finset Cell → List (Op Cell) → Option (Finset Cell)
  | s, [] => some s
  | s, o :: os => (step s o).bind fun s' => run s' os

/-- Number of writes. -/
def writes : List (Op Cell) → ℕ
  | [] => 0
  | .write _ :: os => writes os + 1
  | .reset _ :: os => writes os

/-- Number of resets. -/
def resets : List (Op Cell) → ℕ
  | [] => 0
  | .write _ :: os => resets os
  | .reset _ :: os => resets os + 1

/-- Occupancy balance: final occupancy plus resets equals initial occupancy plus writes. -/
theorem run_balance : ∀ (ops : List (Op Cell)) (s s' : Finset Cell), run s ops = some s' →
    s'.card + resets ops = s.card + writes ops
  | [], s, s', h => by
    simp only [run, Option.some.injEq] at h; subst h; simp [resets, writes]
  | .write c :: os, s, s', h => by
    simp only [run, step] at h
    split_ifs at h with hc
    · simp at h
    · simp only [Option.bind_some] at h
      have := run_balance os _ _ h
      rw [card_insert_of_notMem hc] at this
      simp only [resets, writes]; omega
  | .reset c :: os, s, s', h => by
    simp only [run, step] at h
    split_ifs at h with hc
    · simp only [Option.bind_some] at h
      have := run_balance os _ _ h
      have hcard := card_erase_add_one hc
      simp only [resets, writes]; omega
    · simp at h

/-- **Pigeonhole on memory occupancy.** On a memory of `C = |Cell|` cells every valid run
satisfies `writes ≤ resets + C`. -/
theorem writes_le_resets_add_card [Fintype Cell] (ops : List (Op Cell)) (s s' : Finset Cell)
    (h : run s ops = some s') : writes ops ≤ resets ops + Fintype.card Cell := by
  have hb := run_balance ops s s' h
  have := card_le_univ s'
  omega

/-- Writing a duplicate-free list of fresh cells. -/
theorem run_writes_fresh : ∀ (l : List Cell) (s : Finset Cell), l.Nodup → (∀ c ∈ l, c ∉ s) →
    run s (l.map Op.write) = some (s ∪ l.toFinset)
  | [], s, _, _ => by simp [run]
  | c :: l, s, hnd, hfresh => by
    have hc : c ∉ s := hfresh c (by simp)
    simp only [List.map_cons, run, step, hc, ite_false, Option.bind_some]
    rw [run_writes_fresh l (insert c s) (List.nodup_cons.mp hnd).2]
    · congr 1; ext x; simp
    · intro x hx hxs
      rcases mem_insert.mp hxs with rfl | hxs'
      · exact (List.nodup_cons.mp hnd).1 hx
      · exact hfresh x (by simp [hx]) hxs'

theorem writes_map_write (l : List Cell) : writes (l.map Op.write) = l.length := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [writes, ih]

theorem resets_map_write (l : List Cell) : resets (l.map Op.write) = 0 := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [resets, ih]

theorem run_append (s : Finset Cell) (l₁ l₂ : List (Op Cell)) :
    run s (l₁ ++ l₂) = (run s l₁).bind fun s' => run s' l₂ := by
  induction l₁ generalizing s with
  | nil => simp [run]
  | cons o l ih =>
    simp only [List.cons_append, run]
    cases step s o with
    | none => rfl
    | some s' => simp [ih]

theorem writes_append (l₁ l₂ : List (Op Cell)) : writes (l₁ ++ l₂) = writes l₁ + writes l₂ := by
  induction l₁ with
  | nil => simp [writes]
  | cons o l ih => cases o <;> (simp [writes, ih]; try omega)

theorem resets_append (l₁ l₂ : List (Op Cell)) : resets (l₁ ++ l₂) = resets l₁ + resets l₂ := by
  induction l₁ with
  | nil => simp [resets]
  | cons o l ih => cases o <;> (simp [resets, ih]; try omega)

/-- The steady cycle: erase cell `c` and write it again, `m` times. -/
def cycle (c : Cell) : ℕ → List (Op Cell)
  | 0 => []
  | m + 1 => Op.reset c :: Op.write c :: cycle c m

theorem run_cycle (c : Cell) (s : Finset Cell) (hc : c ∈ s) (m : ℕ) :
    run s (cycle c m) = some s := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [cycle, run, step, hc, ite_true, Option.bind_some, notMem_erase, ite_false,
      insert_erase hc]
    exact ih

theorem writes_cycle (c : Cell) (m : ℕ) : writes (cycle c m) = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [cycle, writes, ih]

theorem resets_cycle (c : Cell) (m : ℕ) : resets (cycle c m) = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [cycle, resets, ih]

/-- A registrar with a finite memory running in steady state. -/
structure SteadyRegistrar (Cell : Type*) [DecidableEq Cell] [Fintype Cell] where
  /-- The bath receiving the heat. -/
  bath : ThermalBath
  /-- The operations performed. -/
  ops : List (Op Cell)
  /-- Initial occupied set. -/
  start : Finset Cell
  /-- Final occupied set. -/
  final : Finset Cell
  /-- The run is legal. -/
  valid : run start ops = some final
  /-- One erasure process per reset, each obeying the Second Law (Clausius 1865) through
  `ThermodynamicProcess.second_law`. -/
  erasure : Fin (resets ops) → ThermodynamicProcess (Ω := Bool) bath
  /-- The erased record is an unpredictable bit (Landauer 1961): its distribution before
  erasure is uniform. -/
  erased_uniform : ∀ i, (erasure i).initial = ProbDist.uniformBit
  /-- After erasure the cell is in a definite blank state. -/
  erased_blank : ∀ i, ∃ b, (erasure i).final = ProbDist.pointMass b

namespace SteadyRegistrar

variable [Fintype Cell] (R : SteadyRegistrar Cell)

/-- Heat delivered to the bath by resets. Writes to blank cells carry no charge in this model. -/
def heat : ℝ := ∑ i, (R.erasure i).heat

/-- Each reset costs at least `kT ln 2` (Landauer's bound derived from the Second Law). -/
theorem heat_ge_resets : (resets R.ops : ℝ) * (R.bath.kT * Real.log 2) ≤ R.heat := by
  unfold heat
  calc (resets R.ops : ℝ) * (R.bath.kT * Real.log 2)
      = ∑ _i : Fin (resets R.ops), R.bath.kT * Real.log 2 := by simp
    _ ≤ ∑ i, (R.erasure i).heat := Finset.sum_le_sum fun i _ => by
        obtain ⟨b, hb⟩ := R.erased_blank i
        exact landauer_bit_erasure (R.erasure i) b (R.erased_uniform i) hb

/-- **Heat bound.** `w` writes on a memory of `C` cells cost at least `(w − C) kT ln 2`. -/
theorem heat_ge : ((writes R.ops : ℝ) - Fintype.card Cell) * (R.bath.kT * Real.log 2) ≤ R.heat := by
  have hw := writes_le_resets_add_card R.ops R.start R.final R.valid
  have hl : 0 ≤ R.bath.kT * Real.log 2 :=
    (mul_pos R.bath.kT_pos (Real.log_pos one_lt_two)).le
  have hcast : (writes R.ops : ℝ) - Fintype.card Cell ≤ resets R.ops := by
    have : (writes R.ops : ℝ) ≤ resets R.ops + Fintype.card Cell := by exact_mod_cast hw
    linarith
  exact le_trans (mul_le_mul_of_nonneg_right hcast hl) R.heat_ge_resets

end SteadyRegistrar

/-- A model process attaining the Clausius equality for erasing a uniform bit (Landauer 1961).
This specifies the reversible thermodynamic limit through its endpoints and heat. -/
noncomputable def quasistaticErasure (bath : ThermalBath) : ThermodynamicProcess (Ω := Bool) bath where
  initial := ProbDist.uniformBit
  final := ProbDist.pointMass false
  heat := bath.kT * Real.log 2
  second_law := by
    rw [gibbsEntropy_pointMass, gibbsEntropy_uniformBit, ThermalBath.entropyChange,
      ThermalBath.kT]
    have hT := bath.hT.ne'
    field_simp
    simp

/-- **Tightness.** For `w ≥ C ≥ 1` there is a registrar writing exactly `w` records with exactly
`w − C` resets and heat exactly `(w − C) kT ln 2`. -/
theorem exists_tight [Fintype Cell] [Nonempty Cell] (bath : ThermalBath) {w : ℕ}
    (hw : Fintype.card Cell ≤ w) :
    ∃ R : SteadyRegistrar Cell, R.bath = bath ∧ writes R.ops = w ∧
      resets R.ops = w - Fintype.card Cell ∧
      R.heat = ((w : ℝ) - Fintype.card Cell) * (bath.kT * Real.log 2) := by
  classical
  obtain ⟨c⟩ := (inferInstance : Nonempty Cell)
  let l : List Cell := (Finset.univ : Finset Cell).toList
  let ops := l.map Op.write ++ cycle c (w - Fintype.card Cell)
  have h1 : run ∅ (l.map Op.write) = some Finset.univ := by
    rw [run_writes_fresh l ∅ (Finset.nodup_toList _) (by simp)]
    simp [l]
  have hvalid : run ∅ ops = some Finset.univ := by
    rw [run_append, h1, Option.bind_some, run_cycle c _ (Finset.mem_univ c)]
  have hl : l.length = Fintype.card Cell := by simp [l]
  have hwr : writes ops = w := by
    rw [writes_append, writes_map_write, writes_cycle, hl]; omega
  have hrs : resets ops = w - Fintype.card Cell := by
    rw [resets_append, resets_map_write, resets_cycle, zero_add]
  refine ⟨⟨bath, ops, ∅, Finset.univ, hvalid, fun _ => quasistaticErasure bath, fun _ => rfl,
      fun _ => ⟨false, rfl⟩⟩, rfl, hwr, hrs, ?_⟩
  simp only [SteadyRegistrar.heat, quasistaticErasure, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  change ((resets ops : ℕ) : ℝ) * _ = _
  rw [hrs, Nat.cast_sub hw]

/-- **Converse scope (reversible loophole).** With at least as many cells as records (`w ≤ C`),
a registrar writes `w` records with no reset and zero heat. -/
theorem exists_zero_heat [Fintype Cell] (bath : ThermalBath) {w : ℕ}
    (hw : w ≤ Fintype.card Cell) :
    ∃ R : SteadyRegistrar Cell, R.bath = bath ∧ writes R.ops = w ∧ resets R.ops = 0 ∧
      R.heat = 0 := by
  classical
  let l : List Cell := ((Finset.univ : Finset Cell).toList).take w
  have hnd : l.Nodup := (Finset.nodup_toList _).sublist (List.take_sublist _ _)
  have hlen : l.length = w := by simp [l, hw]
  have hvalid : run ∅ (l.map Op.write) = some (∅ ∪ l.toFinset) :=
    run_writes_fresh l ∅ hnd (by simp)
  have hrs : resets (l.map Op.write) = 0 := resets_map_write l
  have h0 : ∀ i : Fin (resets (l.map Op.write)), False := fun i => by
    have := i.isLt; omega
  refine ⟨⟨bath, l.map Op.write, ∅, ∅ ∪ l.toFinset, hvalid,
      fun i => (h0 i).elim, fun i => (h0 i).elim, fun i => (h0 i).elim⟩,
    rfl, by rw [writes_map_write, hlen], hrs, ?_⟩
  unfold SteadyRegistrar.heat
  apply Finset.sum_eq_zero
  intro i _
  exact (h0 i).elim

/-- With an unbounded supply of cells, any finite prefix can write to fresh cells alone. -/
theorem unbounded_writes (w : ℕ) :
    ∃ ops : List (Op ℕ), ∃ final, run ∅ ops = some final ∧
      writes ops = w ∧ resets ops = 0 := by
  let l := List.range w
  refine ⟨l.map Op.write, ∅ ∪ l.toFinset,
    run_writes_fresh l ∅ List.nodup_range (by simp), ?_, resets_map_write l⟩
  simp [l, writes_map_write]

/-- The minimal heat per registered event tends to `kT ln 2` as `w → ∞` at fixed memory. -/
theorem per_event_tendsto (C : ℕ) (q : ℝ) :
    Tendsto (fun w : ℕ => ((w : ℝ) - C) / w * q) atTop (𝓝 q) := by
  have h : Tendsto (fun w : ℕ => 1 - (C : ℝ) / w) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (C : ℝ))
  rw [sub_zero] at h
  have h2 := h.mul_const q
  rw [one_mul] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with w hw
  have : (w : ℝ) ≠ 0 := by positivity
  field_simp

/-- **(O4) `steady_registration_heat`.** On a memory of `C ≥ 1` cells:
(1) every registrar writing `w` records delivers heat `≥ (w − C) kT ln 2`;
(2) for every `w ≥ C` this bound is attained, so the minimal heat per event is
`(w − C)/w · kT ln 2`, which tends to `kT ln 2`;
(3) for `w ≤ C` zero resets and zero heat are possible: the bound is a property of bounded
memory in steady state, not of computation in general. -/
theorem steady_registration_heat [Fintype Cell] [Nonempty Cell] (bath : ThermalBath) :
    (∀ R : SteadyRegistrar Cell, R.bath = bath →
      ((writes R.ops : ℝ) - Fintype.card Cell) * (bath.kT * Real.log 2) ≤ R.heat) ∧
    (∀ w : ℕ, Fintype.card Cell ≤ w → ∃ R : SteadyRegistrar Cell, R.bath = bath ∧
      writes R.ops = w ∧
      R.heat = ((w : ℝ) - Fintype.card Cell) * (bath.kT * Real.log 2)) ∧
    Tendsto (fun w : ℕ => ((w : ℝ) - Fintype.card Cell) / w * (bath.kT * Real.log 2)) atTop
      (𝓝 (bath.kT * Real.log 2)) ∧
    (∀ w : ℕ, w ≤ Fintype.card Cell ↔ ∃ R : SteadyRegistrar Cell, R.bath = bath ∧
      writes R.ops = w ∧ resets R.ops = 0 ∧ R.heat = 0) ∧
    (∀ R : SteadyRegistrar Cell, writes R.ops - Fintype.card Cell ≤ resets R.ops) := by
  refine ⟨fun R hR => hR ▸ R.heat_ge, fun w hw => ?_, per_event_tendsto _ _,
    fun w => ⟨exists_zero_heat bath, ?_⟩, fun R => ?_⟩
  · obtain ⟨R, h1, h2, _, h4⟩ := exists_tight (Cell := Cell) bath hw
    exact ⟨R, h1, h2, h4⟩
  · rintro ⟨R, _, hw, hr, _⟩
    simpa [hw, hr] using writes_le_resets_add_card R.ops R.start R.final R.valid
  · have := writes_le_resets_add_card R.ops R.start R.final R.valid
    omega

end Unification.SteadyRegistrar

#print axioms Unification.SteadyRegistrar.run_balance
#print axioms Unification.SteadyRegistrar.writes_le_resets_add_card
#print axioms Unification.SteadyRegistrar.run_writes_fresh
#print axioms Unification.SteadyRegistrar.writes_map_write
#print axioms Unification.SteadyRegistrar.resets_map_write
#print axioms Unification.SteadyRegistrar.run_append
#print axioms Unification.SteadyRegistrar.writes_append
#print axioms Unification.SteadyRegistrar.resets_append
#print axioms Unification.SteadyRegistrar.run_cycle
#print axioms Unification.SteadyRegistrar.writes_cycle
#print axioms Unification.SteadyRegistrar.resets_cycle
#print axioms Unification.SteadyRegistrar.SteadyRegistrar.heat_ge_resets
#print axioms Unification.SteadyRegistrar.SteadyRegistrar.heat_ge
#print axioms Unification.SteadyRegistrar.exists_tight
#print axioms Unification.SteadyRegistrar.exists_zero_heat
#print axioms Unification.SteadyRegistrar.unbounded_writes
#print axioms Unification.SteadyRegistrar.per_event_tendsto
#print axioms Unification.SteadyRegistrar.steady_registration_heat
