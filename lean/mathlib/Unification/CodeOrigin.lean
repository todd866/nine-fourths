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

section FirstCode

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

end FirstCode

/-! ### Steering and Closed-Loop Feedback vs Open-Loop Replay -/

/-- Ideal Second-Law-saturating thermal realization of a deterministic history encoding. -/
noncomputable def idealEncodingProcess {H O : Type*} [Fintype H] [Fintype O]
    [Nonempty H] [DecidableEq H] [DecidableEq O]
    (bath : ThermalBath) (blankHistory : H) (blankOutput : O) (encode : H → O) :
    EncodingProcess bath encode :=
  let init := ProbDist.uniform.prod (ProbDist.pointMass blankOutput)
  let fin := (ProbDist.pointMass blankHistory).prod (outputDistribution encode)
  { blankHistory := blankHistory
    blankOutput := blankOutput
    process :=
      { initial := init
        final := fin
        heat := bath.kT * (shannonEntropy init - shannonEntropy fin)
        second_law := by
          have hT := bath.hT.ne'
          unfold ThermalBath.entropyChange ThermalBath.kT gibbsEntropy
          have hcancel (x : ℝ) : bath.k * bath.T * x / bath.T = bath.k * x := by
            apply (div_eq_iff hT).2
            ring
          rw [hcancel]
          linarith }
    initial_eq := rfl
    final_eq := rfl }

/-- Reading the latest perturbation through a bijection `e : K ≃ O` produces the uniform
distribution on `O`, so its Shannon entropy is `log |O|`. -/
theorem outputDistribution_head_equiv {K O : Type*}
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype O] [Nonempty O] [DecidableEq O]
    (e : K ≃ O) (n : ℕ) :
    outputDistribution (fun h : History K (n + 1) => e (h 0)) = ProbDist.uniform := by
  ext o
  unfold outputDistribution ProbDist.uniform
  dsimp only
  let ce : K × History K n ≃ History K (n + 1) := Fin.consEquiv (fun _ => K)
  rw [← Fintype.sum_equiv ce _ (fun h => if e (h 0) = o then (Fintype.card (History K (n + 1)) : ℝ)⁻¹ else 0)
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  have hhead : ∀ p : K, ∀ t : History K n, e ((ce (p, t)) 0) = o ↔ p = e.symm o := by
    intro p t
    change e p = o ↔ p = e.symm o
    constructor
    · rintro rfl
      exact (e.symm_apply_apply p).symm
    · rintro rfl
      exact e.apply_symm_apply o
  simp_rw [hhead]
  have hinner : ∀ x : K,
      (∑ _ : History K n, if x = e.symm o then (Fintype.card (History K (n + 1)) : ℝ)⁻¹ else 0) =
        if x = e.symm o then
          (Fintype.card (History K n) : ℝ) * (Fintype.card (History K (n + 1)) : ℝ)⁻¹
        else 0 := by
    intro x
    split_ifs <;> simp
  simp_rw [hinner]
  rw [Finset.sum_ite_eq' Finset.univ (e.symm o)]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hcard : Fintype.card (History K (n + 1)) = Fintype.card O * Fintype.card (History K n) := by
    rw [Fintype.card_congr ce.symm, Fintype.card_prod, Fintype.card_congr e]
  have htail_ne : (Fintype.card (History K n) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hO_ne : (Fintype.card O : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hcard, Nat.cast_mul]
  field_simp [htail_ne, hO_ne]

/-- Effective perturbations reaching the whole when the code outputs `w` and feeds it back
into the whole's next input via `steer`. -/
def steeredPerturbations {K Code : Type*} [Fintype K] [DecidableEq K]
    (steer : Code → K → K) (w : Code) : Finset K :=
  Finset.univ.image (steer w)

/-- Steering never increases the number of distinct single-step perturbations beyond `|K|`. -/
theorem steeredPerturbations_card_le {K Code : Type*} [Fintype K] [DecidableEq K]
    (steer : Code → K → K) (w : Code) :
    (steeredPerturbations steer w).card ≤ Fintype.card K :=
  Finset.card_le_univ _

/-- Steering delays interior overflow at least as long as open-loop exposure to `K`.
The delay is strict if and only if the enlarged horizon `openStep` fits inside `B` under the
steered perturbation alphabet. -/
theorem steering_delays_overflow {B K Code : Type*}
    [Fintype B] [Nonempty B] [Fintype K] [DecidableEq K]
    (steer : Code → K → K) (w : Code)
    (hkS : 1 < (steeredPerturbations steer w).card) :
    let openStep := overflowStep (Fintype.card K) (Fintype.card B)
    let steeredStep := overflowStep (steeredPerturbations steer w).card (Fintype.card B)
    openStep ≤ steeredStep ∧
      (openStep < steeredStep ↔ (steeredPerturbations steer w).card ^ openStep ≤ Fintype.card B) := by
  dsimp only
  have hB : 0 < Fintype.card B := Fintype.card_pos
  have hle : (steeredPerturbations steer w).card ≤ Fintype.card K :=
    steeredPerturbations_card_le steer w
  have hlog : Nat.log (Fintype.card K) (Fintype.card B) ≤
      Nat.log (steeredPerturbations steer w).card (Fintype.card B) := by
    apply (Nat.le_log_iff_pow_le hkS hB.ne').2
    exact (Nat.pow_le_pow_left hle _).trans (Nat.pow_log_le_self (Fintype.card K) hB.ne')
  refine ⟨Nat.succ_le_succ hlog, ?_⟩
  exact not_le.symm.trans ((not_congr (overflow_iff_step hkS hB)).symm.trans not_lt)

/-- Under the strict-delay premise `(steeredPerturbations steer w).card ^ openStep ≤ |B|`,
at the open-loop overflow step `openStep = ⌊log_k |B|⌋ + 1`:
1. steered overflow occurs strictly later (`openStep < steeredStep`),
2. all steered perturbation histories of length `openStep` can be absorbed losslessly into `B`
   at representative shadow `a`, whereas
3. open-loop histories over `K` cannot be absorbed injectively at `a`, and every open-loop
   thermal encoding into `B` dissipates strictly positive Landauer heat. -/
theorem steering_strict_advantage_at_overflow {A B K Code : Type*}
    [Fintype B] [Nonempty B] [DecidableEq B] [Fintype K] [Nonempty K] [DecidableEq K]
    (a : A) (bath : ThermalBath) (steer : Code → K → K) (w : Code)
    (hkS : 1 < (steeredPerturbations steer w).card)
    (hfits : (steeredPerturbations steer w).card ^
      overflowStep (Fintype.card K) (Fintype.card B) ≤ Fintype.card B) :
    let openStep := overflowStep (Fintype.card K) (Fintype.card B)
    let steeredStep := overflowStep (steeredPerturbations steer w).card (Fintype.card B)
    openStep < steeredStep ∧
      (∃ result : History (steeredPerturbations steer w) openStep → A × B,
        (∀ h, (result h).1 = a) ∧ Function.Injective result) ∧
      (¬ ∃ result : History K openStep → A × B,
        (∀ h, (result h).1 = a) ∧ Function.Injective result) ∧
      (∀ (encodeOpen : History K openStep → B) (runOpen : EncodingProcess bath encodeOpen),
        0 < runOpen.process.heat) := by
  dsimp only
  let openStep := overflowStep (Fintype.card K) (Fintype.card B)
  have hB : 0 < Fintype.card B := Fintype.card_pos
  have hkO : 1 < Fintype.card K := hkS.trans_le (steeredPerturbations_card_le steer w)
  have hoverflow : Fintype.card B < Fintype.card K ^ openStep :=
    (overflow_iff_step hkO hB).2 le_rfl
  refine ⟨(steering_delays_overflow (B := B) steer w hkS).2.2 hfits, ?_, ?_, ?_⟩
  · exact (can_absorb_iff (K := steeredPerturbations steer w) (B := B) a openStep).2
      (by simpa [Fintype.card_coe] using hfits)
  · rw [can_absorb_iff]
    exact hoverflow.not_ge
  · intro encodeOpen runOpen
    have hheat := coherence_overflow_heat runOpen hoverflow
    exact hheat.1.trans_le hheat.2

/-- Coupled whole-and-code dynamics: `wholeStep` feeds the code's output back into the
whole's next input, while `codeStep` updates the code by reading the whole. -/
structure FeedbackLoop (A B K Code : Type*) where
  wholeStep : Code → K → A × B → A × B
  codeStep : A × B → Code → Code

/-- Closed-loop (read-and-steer) evolution over a length-`T` perturbation history. -/
def FeedbackLoop.closedRun {A B K Code : Type*} (L : FeedbackLoop A B K Code)
    (s₀ : A × B) (w₀ : Code) : (T : ℕ) → History K T → (A × B) × Code
  | 0, _ => (s₀, w₀)
  | n + 1, h =>
    let prev := L.closedRun s₀ w₀ n (Fin.tail h)
    (L.wholeStep prev.2 (h 0) prev.1, L.codeStep prev.1 prev.2)

/-- Open-loop (replay) evolution replacing live code feedback by a fixed sequence
`replay : ℕ → Code` independent of the current perturbation history. -/
def FeedbackLoop.replayRun {A B K Code : Type*} (L : FeedbackLoop A B K Code)
    (replay : ℕ → Code) (s₀ : A × B) : (T : ℕ) → History K T → (A × B) × Code
  | 0, _ => (s₀, replay 0)
  | n + 1, h =>
    let prev := L.replayRun replay s₀ n (Fin.tail h)
    (L.wholeStep (replay n) (h 0) prev.1, replay (n + 1))

/-- Every step of `closedRun` maintains the representative shadow `a` when `s₀.1 = a` and
`wholeStep` returns `a`. -/
theorem FeedbackLoop.closedRun_shadow {A B K Code : Type*} (L : FeedbackLoop A B K Code)
    {a : A} {s₀ : A × B} (hs₀ : s₀.1 = a) (hstep : ∀ w u s, (L.wholeStep w u s).1 = a)
    (w₀ : Code) (T : ℕ) (h : History K T) :
    (L.closedRun s₀ w₀ T h).1.1 = a := by
  cases T with
  | zero => exact hs₀
  | succ _ => exact hstep _ _ _

/-- Every open-loop replay sequence `replay : ℕ → Code` overflows and merges histories once
`|B| < |K| ^ T` (in particular at `overflowStep |K| |B| = ⌊log_k |B|⌋ + 1`), because the
replayed code register is fixed independently of the live perturbation history. -/
theorem FeedbackLoop.replayRun_not_injective {A B K Code : Type*}
    [Fintype B] [Nonempty B] [Fintype K]
    (L : FeedbackLoop A B K Code) {a : A} (hstep : ∀ w u s, (L.wholeStep w u s).1 = a)
    {T : ℕ} (hoverflow : Fintype.card B < Fintype.card K ^ T)
    (replay : ℕ → Code) (s₀ : A × B) :
    ¬ Function.Injective (L.replayRun replay s₀ T) := by
  cases T with
  | zero =>
    rw [pow_zero] at hoverflow
    have hpos : 1 ≤ Fintype.card B := Fintype.card_pos
    omega
  | succ n =>
    intro hinj
    have hproj : Function.Injective (fun h : History K (n + 1) =>
        (L.replayRun replay s₀ (n + 1) h).1.2) := by
      intro h₁ h₂ heq
      apply hinj
      apply Prod.ext
      · apply Prod.ext
        · exact (hstep _ _ _).trans (hstep _ _ _).symm
        · exact heq
      · rfl
    have hle : Fintype.card (History K (n + 1)) ≤ Fintype.card B :=
      Fintype.card_le_of_injective _ hproj
    rw [Fintype.card_fun, Fintype.card_fin] at hle
    exact hoverflow.not_ge hle

/-- Closed-loop composite capacity `|B| * |Code|` weakly delays overflow relative to open-loop
replay capacity `|B|`, and strictly delays it iff `|K| ^ openStep ≤ |B| * |Code|`. -/
theorem FeedbackLoop.composite_overflow_delays {B K Code : Type*}
    [Fintype B] [Nonempty B] [Fintype K] [Fintype Code] [Nonempty Code]
    (hk : 1 < Fintype.card K) :
    let openStep := overflowStep (Fintype.card K) (Fintype.card B)
    let closedStep := overflowStep (Fintype.card K) (Fintype.card B * Fintype.card Code)
    openStep ≤ closedStep ∧
      (openStep < closedStep ↔ Fintype.card K ^ openStep ≤ Fintype.card B * Fintype.card Code) := by
  dsimp only
  have hcap : Fintype.card B ≤ Fintype.card B * Fintype.card Code :=
    Nat.le_mul_of_pos_right _ Fintype.card_pos
  have hpos : 0 < Fintype.card B * Fintype.card Code :=
    Nat.mul_pos Fintype.card_pos Fintype.card_pos
  refine ⟨Nat.succ_le_succ (Nat.log_mono_right hcap), ?_⟩
  exact not_le.symm.trans ((not_congr (overflow_iff_step hk hpos)).symm.trans not_lt)

/-- Shift one fresh cell into coordinate `0` of a `d`-cell interior, pushing older cells up. -/
def shiftIn {d : ℕ} {Cell : Type*} (u : Cell) (b : Fin d → Cell) : Fin d → Cell :=
  fun i => if _ : i.val = 0 then u else b ⟨i.val - 1, by omega⟩

/-- Concrete closed-loop feedback system on a `d`-cell interior `Fin d → K`: the code reads the
overflowing cell `d - 1`, and feeds its output back into coordinate `0` via `mix`. -/
def shiftFeedbackLoop {A K Code : Type*} {d : ℕ} (hd : 0 < d) (a : A)
    (mix : Code → K → K) (encodeCell : K → Code) :
    FeedbackLoop A (Fin d → K) K Code where
  wholeStep w u s := (a, shiftIn (mix w u) s.2)
  codeStep s _ := encodeCell (s.2 ⟨d - 1, by omega⟩)

private theorem shiftFeedbackLoop_closedRun_le {A K Code : Type*} {d : ℕ} (hd : 0 < d) (a : A)
    (z₀ : K) (w₀ : Code) (mix : Code → K → K) (encodeCell : K → Code)
    (hmix₀ : ∀ u, mix w₀ u = u) (henc₀ : encodeCell z₀ = w₀) :
    ∀ {t : ℕ} (_ht : t ≤ d) (h : History K t),
      ((shiftFeedbackLoop hd a mix encodeCell).closedRun (a, fun _ => z₀) w₀ t h).2 = w₀ ∧
      ∀ i : Fin d,
        ((shiftFeedbackLoop hd a mix encodeCell).closedRun (a, fun _ => z₀) w₀ t h).1.2 i =
          if hi : i.val < t then h ⟨i.val, hi⟩ else z₀
  | 0, _, _ => ⟨rfl, fun i => by simp [FeedbackLoop.closedRun]⟩
  | n + 1, ht, h => by
    have hn_le : n ≤ d := Nat.le_of_succ_le ht
    let L := shiftFeedbackLoop hd a mix encodeCell
    obtain ⟨hw_prev, hb_prev⟩ :=
      shiftFeedbackLoop_closedRun_le hd a z₀ w₀ mix encodeCell hmix₀ henc₀ hn_le (Fin.tail h)
    refine ⟨?_, fun i => ?_⟩
    · change encodeCell ((L.closedRun (a, fun _ => z₀) w₀ n (Fin.tail h)).1.2 ⟨d - 1, by omega⟩) = w₀
      rw [hb_prev ⟨d - 1, by omega⟩]
      split_ifs with hlt
      · dsimp at hlt
        omega
      · exact henc₀
    · change shiftIn (mix (L.closedRun (a, fun _ => z₀) w₀ n (Fin.tail h)).2 (h 0))
          (L.closedRun (a, fun _ => z₀) w₀ n (Fin.tail h)).1.2 i = _
      rw [hw_prev, hmix₀]
      unfold shiftIn
      split_ifs with h0 hi
      · exact congrArg h (Fin.ext h0.symm)
      · omega
      · rw [hb_prev ⟨i.val - 1, by omega⟩]
        split_ifs with hj
        · simp only [Fin.tail]
          exact congrArg h (Fin.ext (by dsimp; omega))
        · dsimp at hj
          omega
      · rw [hb_prev ⟨i.val - 1, by omega⟩]
        split_ifs with hj
        · dsimp at hj
          omega
        · rfl

/-- At `T = d + 1` (where the `d`-cell interior alone overflows), `shiftFeedbackLoop.closedRun`
is injective on all `|K|^(d + 1)` histories whenever `encodeCell` is injective, whereas every
open-loop replay schedule fails injectivity. -/
theorem shiftFeedbackLoop_closedRun_injective {A K Code : Type*} {d : ℕ} (hd : 0 < d) (a : A)
    (z₀ : K) (w₀ : Code) (mix : Code → K → K) (encodeCell : K → Code)
    (hmix₀ : ∀ u, mix w₀ u = u) (henc₀ : encodeCell z₀ = w₀)
    (hinj : Function.Injective encodeCell) :
    Function.Injective
      ((shiftFeedbackLoop hd a mix encodeCell).closedRun (a, fun _ => z₀) w₀ (d + 1)) := by
  intro h₁ h₂ heq
  let L := shiftFeedbackLoop hd a mix encodeCell
  obtain ⟨hw₁, hb₁⟩ :=
    shiftFeedbackLoop_closedRun_le hd a z₀ w₀ mix encodeCell hmix₀ henc₀ le_rfl (Fin.tail h₁)
  obtain ⟨hw₂, hb₂⟩ :=
    shiftFeedbackLoop_closedRun_le hd a z₀ w₀ mix encodeCell hmix₀ henc₀ le_rfl (Fin.tail h₂)
  funext k
  by_cases hk0 : k.val = 0
  · have h0 := congrFun (congrArg (fun p => p.1.2) heq) ⟨0, hd⟩
    change shiftIn (mix (L.closedRun (a, fun _ => z₀) w₀ d (Fin.tail h₁)).2 (h₁ 0))
        (L.closedRun (a, fun _ => z₀) w₀ d (Fin.tail h₁)).1.2 ⟨0, hd⟩ =
      shiftIn (mix (L.closedRun (a, fun _ => z₀) w₀ d (Fin.tail h₂)).2 (h₂ 0))
        (L.closedRun (a, fun _ => z₀) w₀ d (Fin.tail h₂)).1.2 ⟨0, hd⟩ at h0
    dsimp [shiftIn] at h0
    rw [hw₁, hw₂, hmix₀, hmix₀] at h0
    have hk_eq : (0 : Fin (d + 1)) = k := Fin.ext hk0.symm
    rwa [hk_eq] at h0
  · by_cases hkd : k.val < d
    · have hi := congrFun (congrArg (fun p => p.1.2) heq) ⟨k.val, hkd⟩
      change shiftIn (mix (L.closedRun (a, fun _ => z₀) w₀ d (Fin.tail h₁)).2 (h₁ 0))
          (L.closedRun (a, fun _ => z₀) w₀ d (Fin.tail h₁)).1.2 ⟨k.val, hkd⟩ =
        shiftIn (mix (L.closedRun (a, fun _ => z₀) w₀ d (Fin.tail h₂)).2 (h₂ 0))
          (L.closedRun (a, fun _ => z₀) w₀ d (Fin.tail h₂)).1.2 ⟨k.val, hkd⟩ at hi
      have hk0' : (⟨k.val, hkd⟩ : Fin d).val ≠ 0 := hk0
      simp only [shiftIn, hk0', ↓reduceDIte] at hi
      rw [hb₁ ⟨k.val - 1, by omega⟩, hb₂ ⟨k.val - 1, by omega⟩] at hi
      have hj_lt : (⟨k.val - 1, by omega⟩ : Fin d).val < d := by dsimp; omega
      simp only [hj_lt, ↓reduceDIte, Fin.tail] at hi
      have hk_eq : (⟨k.val - 1, by omega⟩ : Fin d).succ = k := Fin.ext (by dsimp; omega)
      rwa [hk_eq] at hi
    · have hk_last : k.val = d := by omega
      have hcode :
          encodeCell ((L.closedRun (a, fun _ => z₀) w₀ d (Fin.tail h₁)).1.2 ⟨d - 1, by omega⟩) =
            encodeCell ((L.closedRun (a, fun _ => z₀) w₀ d (Fin.tail h₂)).1.2 ⟨d - 1, by omega⟩) :=
        congrArg Prod.snd heq
      have hcell := hinj hcode
      rw [hb₁ ⟨d - 1, by omega⟩, hb₂ ⟨d - 1, by omega⟩] at hcell
      have hj_lt : (⟨d - 1, by omega⟩ : Fin d).val < d := by dsimp; omega
      simp only [hj_lt, ↓reduceDIte, Fin.tail] at hcell
      have hk_eq : (⟨d - 1, by omega⟩ : Fin d).succ = k := Fin.ext (by dsimp; omega)
      rwa [hk_eq] at hcell

end Unification.CodeOrigin
