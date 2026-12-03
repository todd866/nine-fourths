import Unification.Coherence
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Nat.Log

/-!
# The first code at capacity

Paper 119 starts with coherence. Life's first mark is coherence. Codes form at the
boundary of a coherent chemistry once its interior fills, without assuming a replicator.
In this finite account the shadow returns to its representative, and a code can retain
a summary when the interior can no longer carry every history. The heat comparison
uses the ideal Landauer cost of a specified encoding of uniform histories and compares
it with lossless absorption and complete erasure. Falling apart forfeits the specified
shadow condition. The model gives a capacity mechanism for code formation.
-/

namespace Unification.CodeOrigin

open Coherence Landauer

variable {A B K : Type*} [Fintype B] [Fintype K]

/-- Up to capacity, all histories can still be packed injectively with the same
representative shadow. Such a packing preserves entropy by reindexing onto its image. -/
theorem can_absorb_iff (a : A) (T : ℕ) :
    (∃ result : History K T → A × B, (∀ h, (result h).1 = a) ∧ Function.Injective result) ↔
      Fintype.card K ^ T ≤ Fintype.card B := by
  constructor
  · rintro ⟨result, fixed, injective⟩
    exact Nat.le_of_not_gt fun overflow => (coherence_overflow fixed overflow).1 injective
  · intro fits
    have cardH : Fintype.card (History K T) ≤ Fintype.card B := by
      simpa [Fintype.card_fun] using fits
    obtain ⟨embed⟩ := Fin.nonempty_embedding_iff.mpr cardH
    let pack := (Fintype.equivFin B).symm ∘ embed ∘ Fintype.equivFin (History K T)
    have injective : Function.Injective pack :=
      (Fintype.equivFin B).symm.injective.comp (embed.injective.comp (Fintype.equivFin _).injective)
    exact ⟨fun h => (a, pack h), fun _ => rfl,
      fun _ _ eq => injective (congrArg Prod.snd eq)⟩

variable [Nonempty K] [DecidableEq K]

/-- Lossless absorption at the representative is unavailable, and an encoding run
costs strictly less than the Landauer bound of complete erasure of the uniform history. -/
def CodePays (a : A) (bath : ThermalBath) {T bits : ℕ}
    (encode : History K T → (Fin bits → Bool)) : Prop :=
  (∀ result : History K T → A × B, Function.Injective result → ∃ h, (result h).1 ≠ a) ∧
    ∃ run : EncodingProcess bath encode,
      0 < run.process.heat ∧
        run.process.heat < bath.kT * Real.log (Fintype.card (History K T) : ℝ)

/-- The thermal model admits equality in the second-law bound for the same encoding
endpoints. The resulting run represents the ideal charge. -/
private noncomputable def idealRun {T bits : ℕ} {bath : ThermalBath}
    {encode : History K T → (Fin bits → Bool)} (run : EncodingProcess bath encode) :
    EncodingProcess bath encode :=
  { run with
    process :=
      { run.process with
        heat := bath.kT * (shannonEntropy run.process.initial - shannonEntropy run.process.final)
        second_law := by
          have hT := bath.hT.ne'
          unfold ThermalBath.entropyChange ThermalBath.kT gibbsEntropy
          have hcancel (x : ℝ) : bath.k * bath.T * x / bath.T = bath.k * x := by
            apply (div_eq_iff hT).2
            ring
          rw [hcancel]
          linarith } }

/-- For an available, shorter code with positive record entropy, the ideal code
beats complete erasure and every lossless no-write continuation exactly at and after
overflow. A lossless continuation at overflow must let the shadow leave its representative. -/
theorem code_pays_at_overflow (a : A) {T bits : ℕ} {bath : ThermalBath}
    {encode : History K T → (Fin bits → Bool)} (run : EncodingProcess bath encode)
    (shorter : (bits : ℝ) < (T : ℝ) * Real.logb 2 (Fintype.card K : ℝ))
    (retains : 0 < shannonEntropy (outputDistribution encode)) :
    CodePays (B := B) a bath encode ↔ Fintype.card B < Fintype.card K ^ T := by
  constructor
  · intro pays
    by_contra! fits
    obtain ⟨result, fixed, injective⟩ := (can_absorb_iff (B := B) a T).2 fits
    obtain ⟨h, moves⟩ := pays.1 result injective
    exact moves (fixed h)
  · intro overflow
    have comparison := compress_cheaper (idealRun run) shorter retains
    refine ⟨fun result injective => ?_, idealRun run,
      comparison.1.trans_le (comparison.2.1.trans comparison.2.2.2), ?_⟩
    · by_contra! fixed
      exact (coherence_overflow (result := result) fixed overflow).1 injective
    · have cheaper := comparison.2.2.1
      change bath.kT * (shannonEntropy run.process.initial - shannonEntropy run.process.final) < _
      simp only [run.initial_eq, run.final_eq, shannonEntropy_prod, shannonEntropy_pointMass,
        zero_add, add_zero, shannonEntropy_uniform]
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
      unfold Real.logb at cheaper
      have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      convert cheaper using 1 <;> field_simp

/-- The first length requiring more interior states than are available. -/
def overflowStep (k capacity : ℕ) : ℕ := Nat.log k capacity + 1

private theorem overflow_iff_step {k capacity T : ℕ} (hk : 1 < k) (hB : 0 < capacity) :
    capacity < k ^ T ↔ overflowStep k capacity ≤ T := by
  rw [← not_le, ← Nat.le_log_iff_pow_le hk hB.ne']
  exact not_le.trans Nat.lt_iff_add_one_le

/-- An available shorter, informative code at the overflow step is the first to
beat the modeled alternatives. The step is the first integer above `log_k |B|`. -/
theorem first_code_at_capacity [Nonempty B] (a : A) (bath : ThermalBath) {bits : ℕ}
    (encode : (T : ℕ) → History K T → (Fin bits → Bool)) (hk : 1 < Fintype.card K)
    (run : EncodingProcess bath (encode (overflowStep (Fintype.card K) (Fintype.card B))))
    (shorter : (bits : ℝ) < (overflowStep (Fintype.card K) (Fintype.card B) : ℝ) *
      Real.logb 2 (Fintype.card K : ℝ))
    (retains : 0 < shannonEntropy (outputDistribution
      (encode (overflowStep (Fintype.card K) (Fintype.card B))))) :
    let first := overflowStep (Fintype.card K) (Fintype.card B)
    IsLeast {T | CodePays (B := B) a bath (encode T)} first ∧
      ((first - 1 : ℕ) : ℝ) ≤ Real.logb (Fintype.card K : ℝ) (Fintype.card B : ℝ) ∧
      Real.logb (Fintype.card K : ℝ) (Fintype.card B : ℝ) < (first : ℝ) := by
  dsimp only
  have hB : 0 < Fintype.card B := Fintype.card_pos
  have hk' : (1 : ℝ) < Fintype.card K := by exact_mod_cast hk
  have hB' : (0 : ℝ) < Fintype.card B := Nat.cast_pos.mpr hB
  refine ⟨⟨(code_pays_at_overflow (B := B) a run shorter retains).2
    ((overflow_iff_step hk hB).2 le_rfl), ?_⟩, ?_, ?_⟩
  · intro T pays
    apply (overflow_iff_step hk hB).1
    by_contra! fits
    obtain ⟨result, fixed, injective⟩ := (can_absorb_iff (B := B) a T).2 fits
    obtain ⟨h, moves⟩ := pays.1 result injective
    exact moves (fixed h)
  · apply (Real.le_logb_iff_rpow_le hk' hB').2
    rw [Real.rpow_natCast, overflowStep, Nat.add_sub_cancel]
    exact_mod_cast Nat.pow_log_le_self (Fintype.card K) hB.ne'
  · apply (Real.logb_lt_iff_lt_rpow hk' hB').2
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.lt_pow_succ_log_self hk (Fintype.card B)

/-- More sustainable flow weakly delays the overflow step. The delay is strict
exactly when the enlarged interior can hold every history from the old overflow step.
A fixed bit budget shorter than the old history is also shorter at the new step. -/
theorem flow_delays_codes (model : FlowModel) (Cell : Type*) [Fintype Cell] [Nonempty Cell]
    {F G : ℝ} (more : F ≤ G) (feasible : model.flowNeeded 0 ≤ F)
    (bounded : BddAbove {d | model.flowNeeded d ≤ G}) {k : ℕ} (hk : 1 < k) :
    let oldCapacity := Fintype.card (Fin (model.sustainableDimension F) → Cell)
    let newCapacity := Fintype.card (Fin (model.sustainableDimension G) → Cell)
    let old := overflowStep k oldCapacity
    let new := overflowStep k newCapacity
    old ≤ new ∧ (old < new ↔ k ^ old ≤ newCapacity) ∧
      ∀ bits : ℕ, (bits : ℝ) < (old : ℝ) * Real.logb 2 (k : ℝ) →
        (bits : ℝ) < (new : ℝ) * Real.logb 2 (k : ℝ) := by
  dsimp only
  have order := Nat.succ_le_succ (Nat.log_mono_right (b := k)
    (model.sustainableCapacity_mono Cell more feasible bounded))
  refine ⟨order, ?_, fun bits shorter => shorter.trans_le ?_⟩
  · have hB : 0 < Fintype.card (Fin (model.sustainableDimension G) → Cell) := Fintype.card_pos
    exact not_le.symm.trans ((not_congr (overflow_iff_step hk hB)).symm.trans not_lt)
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr order)
      (Real.logb_nonneg (by norm_num) (by exact_mod_cast hk.le))

end Unification.CodeOrigin
