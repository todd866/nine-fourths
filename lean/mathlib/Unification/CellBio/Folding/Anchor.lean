import Unification.CellBio.Folding.LastingFold

/-!
# A pattern that keeps going, and its anchor

Premise 32 (docs/ONTOLOGY.md): a pattern can go round in a reversible substrate without
being erased, but it needs a constant intake of energy to keep resetting its
low-dimensional anchor.

There is one whole, `K × (ι → K)`. Its three-dimensional part is the places `ι → K`,
the **anchor**. The pattern is the way the whole is folded, a value in `K`. It moves by
any reversible step `σ : K ≃ K`. One `round` is: the pattern moves, the places come to
hold anything at all (`mess`), they are cleared, and one turn of the whole
(`LastingFold.spread`) puts the pattern in every place again.

* `anchored`: after every round every place reads the pattern where it now is, whatever
  happened to the places in between, for ever.
* `pattern_kept`: the pattern itself only ever moved reversibly: from any later state it
  can be run back to the start.
* `uncleared`: leave out the clearing, and some mess makes a place read wrongly.
* `anchor_heat`: over `R` rounds at least `R n k_B T log |K|` leaves as heat, for `n`
  places. The bound does not mention `σ`: it charges for the anchor and not for how the
  pattern moves.

**Taken, not derived.** The heat law, that the mess reaches the places and not the
pattern, and that it leaves every value of the places equally likely before each
clearing. That the clearing in `round` is one `RegistrationCycle` is a reading; `anchor_heat`
is stated for the cycles themselves. It is a floor. It does not say a cell comes near it.
-/

namespace Unification.CellBio.Folding.Anchor

variable {ι K : Type*} [AddCommGroup K]

/-- One round: the pattern moves, the places are messed up, cleared to `0`, and set. -/
def round (σ : K ≃ K) (mess : K × (ι → K) → ι → K) (w : K × (ι → K)) : K × (ι → K) :=
  let messed : K × (ι → K) := (σ w.1, mess w)
  let cleared : K × (ι → K) := (messed.1, 0)
  LastingFold.spread ι K cleared

/-- The whole after `t` rounds, with a different mess in each. -/
def run (σ : K ≃ K) (mess : ℕ → K × (ι → K) → ι → K) (w : K × (ι → K)) :
    ℕ → K × (ι → K)
  | 0 => w
  | t + 1 => round σ (mess t) (run σ mess w t)

/-- The pattern after `t` rounds is the pattern moved `t` times. -/
theorem pattern (σ : K ≃ K) (mess : ℕ → K × (ι → K) → ι → K) (w : K × (ι → K)) (t : ℕ) :
    (run σ mess w t).1 = (σ ^ t : Equiv.Perm K) w.1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ← ih]
    rfl

/-- **Anchored for ever.** After every round every place reads the pattern where it is. -/
theorem anchored (σ : K ≃ K) (mess : ℕ → K × (ι → K) → ι → K) (w : K × (ι → K)) (t : ℕ)
    (i : ι) : (run σ mess w (t + 1)).2 i = (σ ^ (t + 1) : Equiv.Perm K) w.1 := by
  rw [← pattern σ mess w (t + 1)]
  simp [run, round, LastingFold.spread]

/-- **The pattern is never erased.** It can be run back to the start. -/
theorem pattern_kept (σ : K ≃ K) (mess : ℕ → K × (ι → K) → ι → K) (w : K × (ι → K))
    (t : ℕ) : ((σ ^ t : Equiv.Perm K)⁻¹) (run σ mess w t).1 = w.1 := by
  rw [pattern]; simp

/-- **Without clearing the anchor fails**: some mess makes a place read wrongly. -/
theorem uncleared (hK : ∃ k : K, k ≠ 0) (k : K) (i : ι) :
    ∃ x : ι → K, (LastingFold.spread ι K (k, x)).2 i ≠ k := by
  obtain ⟨d, hd⟩ := hK
  exact ⟨fun _ => d, by simpa [LastingFold.spread] using hd⟩

open Unification.Landauer in
/-- **What the anchor costs.** Clearing `n` places in each of `R` rounds. -/
theorem anchor_heat [Fintype K] [DecidableEq K] {n R : ℕ} {bath : ThermalBath}
    (clear : Fin R → RegistrationCycle bath (ProbDist.uniform (Ω := Fin n → K))) :
    R * (n * (bath.kT * Real.log (Fintype.card K))) ≤ ∑ r, (clear r).totalHeat := by
  have h : ∀ r, n * (bath.kT * Real.log (Fintype.card K)) ≤ (clear r).totalHeat := by
    intro r
    have h := cycle_heat_ge_price (clear r)
    simp only [price, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h
    linarith
  calc _ = ∑ _r : Fin R, n * (bath.kT * Real.log (Fintype.card K)) := by simp
    _ ≤ _ := Finset.sum_le_sum fun r _ => h r

#print axioms anchored
#print axioms pattern_kept
#print axioms uncleared
#print axioms anchor_heat

end Unification.CellBio.Folding.Anchor
