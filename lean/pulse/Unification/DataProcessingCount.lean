import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Set.Card
import Mathlib.Order.Fin.Basic

/-!
# Data processing for class counts

The range of a record map indexes its collision classes. Postcomposition can
merge these classes, and preserves their count exactly when it is injective on
the attained records.

Reading. A record describes the whole. A measurement chain cannot recover a
distinction that an earlier stage collapsed. Recovery requires a new coupling
to the whole beyond processing the existing record.
-/

namespace Unification.DataProcessingCount

variable {X Y Z : Type*} [Fintype X] [DecidableEq Y] [DecidableEq Z]

/-- Postcomposition can only decrease the number of attained records. -/
theorem card_range_comp_le (f : X → Y) (g : Y → Z) :
    Fintype.card (Set.range (g ∘ f)) ≤ Fintype.card (Set.range f) := by
  rw [Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard, Set.range_comp]
  exact Set.ncard_image_le

/-- The number of attained records is bounded by the size of the record type. -/
theorem card_range_le_codomain [Fintype Z] (f : X → Z) :
    Fintype.card (Set.range f) ≤ Fintype.card Z :=
  Fintype.card_le_of_injective Subtype.val Subtype.val_injective

/-- Postcomposition preserves the count exactly when it separates attained records. -/
theorem injective_comp_iff_preserves (f : X → Y) (g : Y → Z) :
    Fintype.card (Set.range (g ∘ f)) = Fintype.card (Set.range f) ↔
      Set.InjOn g (Set.range f) := by
  rw [Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard, Set.range_comp]
  exact Set.ncard_image_iff

/-- The composite through stage `i` of a chain of `n` maps between successive record types.
Stage zero is the identity on the input type. -/
def chainComposite {n : ℕ} {Stage : Fin (n + 1) → Type*}
    (step : (i : Fin n) → Stage i.castSucc → Stage i.succ) (i : Fin (n + 1)) :
    Stage 0 → Stage i :=
  Fin.induction (motive := fun i => Stage 0 → Stage i) id (fun j prev => step j ∘ prev) i

/-- The class counts of the successive composites form an antitone sequence. -/
theorem chain_monotone {n : ℕ} {Stage : Fin (n + 1) → Type*}
    [Fintype (Stage 0)] [∀ i, DecidableEq (Stage i)]
    (step : (i : Fin n) → Stage i.castSucc → Stage i.succ) :
    Antitone (fun i => Fintype.card (Set.range (chainComposite step i))) := by
  apply Fin.antitone_iff_succ_le.mpr
  intro i
  have hstep : chainComposite step i.succ = step i ∘ chainComposite step i.castSucc := by
    simp only [chainComposite, Fin.induction_succ]
  rw [hstep]
  exact card_range_comp_le (chainComposite step i.castSucc) (step i)

private theorem logb_two_mono_nat : Monotone (fun k : ℕ => Real.logb 2 (k : ℝ)) := by
  intro m n hmn
  change Real.logb 2 (m : ℝ) ≤ Real.logb 2 (n : ℝ)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact le_rfl
    · rw [Nat.cast_zero, Real.logb_zero]
      exact Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr hn)
  · exact Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hmn)

/-- The base-two logarithm of the class count cannot increase under postcomposition.
For an empty input, this uses Mathlib's convention `Real.logb 2 0 = 0`. -/
theorem log_count (f : X → Y) (g : Y → Z) :
    Real.logb 2 (Fintype.card (Set.range (g ∘ f)) : ℝ) ≤
      Real.logb 2 (Fintype.card (Set.range f) : ℝ) :=
  logb_two_mono_nat (card_range_comp_le f g)

/-- The logarithmic class count is bounded by the logarithm of the record type size. -/
theorem log_count_le_codomain [Fintype Z] (f : X → Z) :
    Real.logb 2 (Fintype.card (Set.range f) : ℝ) ≤ Real.logb 2 (Fintype.card Z : ℝ) :=
  logb_two_mono_nat (card_range_le_codomain f)

/-- The logarithmic count is preserved exactly when the attained records remain distinct. -/
theorem log_count_eq_iff_preserves (f : X → Y) (g : Y → Z) :
    Real.logb 2 (Fintype.card (Set.range (g ∘ f)) : ℝ) =
      Real.logb 2 (Fintype.card (Set.range f) : ℝ) ↔ Set.InjOn g (Set.range f) := by
  rw [← injective_comp_iff_preserves f g]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [Set.range_eq_empty]
  · have hcomp : (Fintype.card (Set.range (g ∘ f)) : ℝ) ∈ Set.Ioi 0 :=
      Set.mem_Ioi.mpr (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr
        (Set.range_nonempty (g ∘ f)).to_subtype))
    have hf : (Fintype.card (Set.range f) : ℝ) ∈ Set.Ioi 0 :=
      Set.mem_Ioi.mpr (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr
        (Set.range_nonempty f).to_subtype))
    exact (Nat.cast_inj (R := ℝ)).mp (Real.logb_injOn_pos one_lt_two hcomp hf h)

/-- The logarithmic class counts also form an antitone sequence along a chain. -/
theorem log_count_chain_monotone {n : ℕ} {Stage : Fin (n + 1) → Type*}
    [Fintype (Stage 0)] [∀ i, DecidableEq (Stage i)]
    (step : (i : Fin n) → Stage i.castSucc → Stage i.succ) :
    Antitone (fun i => Real.logb 2 (Fintype.card (Set.range (chainComposite step i)) : ℝ)) :=
  logb_two_mono_nat.comp_antitone (chain_monotone step)

#print axioms card_range_comp_le
#print axioms card_range_le_codomain
#print axioms injective_comp_iff_preserves
#print axioms chain_monotone
#print axioms log_count
#print axioms log_count_le_codomain
#print axioms log_count_eq_iff_preserves
#print axioms log_count_chain_monotone

end Unification.DataProcessingCount
