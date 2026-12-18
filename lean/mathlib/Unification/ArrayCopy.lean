import Unification.ArrayExchange
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Copying an array or its record

Counting gives a minimum array size for distinguishing all histories. The known
error threshold applied to independent bit errors gives a maximum size for
restoration under a heat budget. The ledger allows an ideal process for each
fixed target word. This assumes the target and supplies no decoding mechanism.
-/

namespace Unification.ArrayCopy

open ArrayExchange ArrayOrigin Coherence CodesFromCollisions Landauer Fintype

variable {N T bits s : ℕ} {K : Type*}

/-- Each phase advances by its own fixed increment modulo the cycle length. -/
def advance [NeZero s] (ω : Fin N → Fin s) : Equiv.Perm (Fin N → Fin s) :=
  Equiv.piCongrRight fun i => Equiv.addRight (ω i)

/-- The phase at each part depends only on its previous value. -/
theorem advance_uncoupled [NeZero s] (ω : Fin N → Fin s) : Uncoupled (advance ω) :=
  ⟨fun i => Equiv.addRight (ω i), fun _ _ => rfl⟩

/-- For any number of independent cycles only the port can distinguish histories.
This count is separate from the continuous statement about lack of contraction
in `uncoupled_cycles_no_alignment_bound`. -/
theorem cycles_hold_one_part [NeZero s] [Fintype K] (L : ArrayLaw (Fin s) K N)
    (ω : Fin N → Fin s) (step : L.micro = advance ω) (large : s < card K ^ T) :
    ¬ Function.Injective (L.run (t := T)) :=
  uncoupled_holds_one_part L (step.symm ▸ advance_uncoupled ω) (by simpa using large)

/-- At one full circuit each binary word represents exactly one arrival history. -/
theorem held_word (N : ℕ) [NeZero N] :
    Function.Bijective ((rotation false bitKick N).run (t := N)) := by
  have writes : Function.Injective fun k => bitKick k false := by
    intro x y eq
    simpa [bitKick] using eq
  exact (bijective_iff_injective_and_card _).2
    ⟨rotation_holds_whole_array false bitKick writes le_rfl, rfl⟩

variable {e σ : ℝ} {bath : ThermalBath}

/-- Restoration starts with independent bit errors and ends at the specified word. -/
def Restores (x : Fin N → Bool) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (proc : ThermodynamicProcess (Ω := Fin N → Bool) bath) : Prop :=
  proc.initial = noisyCopyDist x e he0 he1 ∧ proc.final = ProbDist.pointMass x

/-- The known ledger error threshold applied to the entire array of N bits. -/
theorem array_copy_cost (x : Fin N → Bool) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (proc : ThermodynamicProcess (Ω := Fin N → Bool) bath) (h : Restores x he0 he1 proc) :
    bath.kT * Real.log 2 * (N * binEntropyBits e) ≤ proc.heat ∧
    (∀ σ : ℝ, proc.heat ≤ bath.kT * Real.log 2 * Real.logb 2 σ →
      N * binEntropyBits e ≤ Real.logb 2 σ) := by
  obtain ⟨cost, limit⟩ := ledger_error_threshold x he0 he1 proc h.1 h.2
  exact ⟨cost, fun σ under => (limit σ under).1⟩

/-- Counting alone bounds the length held by any binary array law. -/
theorem held_length_le (L : ArrayLaw Bool Bool N) (inj : Function.Injective (L.run (t := T))) :
    T ≤ N := by
  by_contra! short
  exact run_collides_at_overflow L (Nat.pow_lt_pow_right (by decide : 1 < card Bool) short) inj

/-- Above the budget even the smallest array that distinguishes all histories
costs too much to restore. The state need not be reachable. -/
theorem full_over_budget (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (gap : Real.logb 2 σ < T * binEntropyBits e)
    (L : ArrayLaw Bool Bool N) (inj : Function.Injective (L.run (t := T)))
    (x : Fin N → Bool) (proc : ThermodynamicProcess (Ω := Fin N → Bool) bath)
    (h : Restores x he0 he1 proc) :
    bath.kT * Real.log 2 * Real.logb 2 σ < proc.heat := by
  apply lt_of_not_ge
  intro under
  exact gap.not_ge ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (held_length_le L inj)) (binEntropyBits_nonneg he0 he1)).trans
      ((array_copy_cost x he0 he1 proc h).2 σ under))

/-- A fixed word admits some restoration within the stated heat budget. -/
def Maintainable (bath : ThermalBath) (σ : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (x : Fin bits → Bool) : Prop :=
  ∃ proc : ThermodynamicProcess (Ω := Fin bits → Bool) bath,
    Restores x he0 he1 proc ∧ proc.heat ≤ bath.kT * Real.log 2 * Real.logb 2 σ

/-- The threshold is exact in the ledger because the second law allows equality
at the entropy drop for these endpoints. -/
theorem maintainable_iff (bath : ThermalBath) (σ : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (x : Fin bits → Bool) :
    Maintainable bath σ he0 he1 x ↔ bits * binEntropyBits e ≤ Real.logb 2 σ := by
  constructor
  · rintro ⟨proc, h, under⟩
    exact (array_copy_cost x he0 he1 proc h).2 σ under
  intro fits
  let p := noisyCopyDist x e he0 he1
  let q := ProbDist.pointMass x
  let ideal : ThermodynamicProcess bath :=
    { initial := p
      final := q
      heat := bath.kT * (shannonEntropy p - shannonEntropy q)
      second_law := second_law_of_heat_ge_entropy_drop _ _ le_rfl }
  refine ⟨ideal, ⟨rfl, rfl⟩, ?_⟩
  change bath.kT * (shannonEntropy p - shannonEntropy (ProbDist.pointMass x)) ≤ _
  rw [shannonEntropy_pointMass, sub_zero, ← landauer_mul_entropyBits_eq bath p,
    entropyBits_noisyCopyDist]
  exact mul_le_mul_of_nonneg_left fits (mul_pos bath.kT_pos (Real.log_pos one_lt_two)).le

/-- Fewer possible words than histories gives a collision class with distinct members. -/
theorem record_merges (small : 2 ^ bits < 2 ^ T) (record : History Bool T → Fin bits → Bool) :
    ¬ Function.Injective record ∧ ∃ w, 1 < (collisionClass record w).card := by
  have lost : ¬ Function.Injective record := by
    intro inj
    exact small.not_ge (by simpa [card_fun] using card_le_of_injective _ inj)
  refine ⟨lost, ?_⟩
  unfold Function.Injective at lost
  push Not at lost
  obtain ⟨a, b, eq, ne⟩ := lost
  exact ⟨record b, (collisionClass_card_gt_one_iff _ _).2 ⟨a, b, ne, eq, rfl⟩⟩

/-- The count applies to the actual port readings for any choice of ports and spelling. -/
theorem lawCode_merges (L : ArrayLaw Bool Bool N) (P : Finset (Fin N))
    (room : card Bool ^ P.card ≤ 2 ^ bits) (small : 2 ^ bits < 2 ^ T) :
    ¬ Function.Injective (lawCode L P room T) ∧
      ∃ w, 1 < (collisionClass (lawCode L P room T) w).card :=
  record_merges small _

/-- Under a strict budget gap, full distinction precludes affordable restoration.
Every record meeting the threshold can be restored word by word and merges
histories. Nonnegative entropy suffices, including at the error endpoints. -/
theorem copy_window (bath : ThermalBath) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (gap : Real.logb 2 σ < T * binEntropyBits e) :
    (∀ (N : ℕ) (L : ArrayLaw Bool Bool N), Function.Injective (L.run (t := T)) →
      ∀ (x : Fin N → Bool) (proc : ThermodynamicProcess (Ω := Fin N → Bool) bath),
        Restores x he0 he1 proc → bath.kT * Real.log 2 * Real.logb 2 σ < proc.heat) ∧
    (∀ bits : ℕ, bits * binEntropyBits e ≤ Real.logb 2 σ →
      (∀ x : Fin bits → Bool, Maintainable bath σ he0 he1 x) ∧
      (∀ record : History Bool T → Fin bits → Bool,
        ¬ Function.Injective record ∧ ∃ w, 1 < (collisionClass record w).card)) := by
  refine ⟨fun _ => full_over_budget he0 he1 gap, ?_⟩
  intro bits fits
  have short : bits < T := by
    by_contra! long
    exact gap.not_ge ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr long)
      (binEntropyBits_nonneg he0 he1)).trans fits)
  exact ⟨fun x => (maintainable_iff bath σ he0 he1 x).2 fits,
    record_merges (Nat.pow_lt_pow_right (by decide : 1 < 2) short)⟩

/-- At error one half and σ = 2 the budget covers exactly one bit.
Four rotating bits hold four arrivals. Restoring the whole exceeds the budget,
while the one-bit port record meets it and merges distinct histories. -/
theorem example_copy_window (bath : ThermalBath) :
    let R := rotation false bitKick 4
    let record := lawCode R (onePort 0).ports (onePort 0).room 4
    Function.Bijective (R.run (t := 4)) ∧
    (∀ (x : Fin 4 → Bool) (proc : ThermodynamicProcess (Ω := Fin 4 → Bool) bath),
      Restores (e := 1 / 2) x (by norm_num) (by norm_num) proc →
        bath.kT * Real.log 2 * Real.logb 2 2 < proc.heat) ∧
    (∀ h, Maintainable (e := 1 / 2) bath 2 (by norm_num) (by norm_num) (record h)) ∧
    ¬ Function.Injective record ∧ ∃ w, 1 < (collisionClass record w).card := by
  intro R record
  have two : Real.logb 2 2 = 1 := Real.logb_self_eq_one one_lt_two
  have half : binEntropyBits (1 / 2) = 1 := by
    rw [binEntropyBits_eq_logb, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      one_div, Real.logb_inv, two]
    norm_num
  obtain ⟨exceeds, within⟩ := copy_window (T := 4) (e := 1 / 2) (σ := 2) bath
    (by norm_num) (by norm_num) (by rw [half, two]; norm_num)
  obtain ⟨restore, merge⟩ := within 1 (by rw [half, two]; norm_num)
  exact ⟨held_word 4, exceeds 4 R (held_word 4).1, fun h => restore (record h), merge record⟩

end Unification.ArrayCopy
