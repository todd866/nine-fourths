import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Unification.Landauer
import Unification.PageCurve
import Unification.Physlib.Bridges
import Unification.Polya
import Unification.Unruh

/-!
# What measurement is, as matrix math

Reading (Ian Todd, 4 Dec 2026: "Which tells you something about what measurement *is* in
terms of high and variably dimensional matrix math").

Reading, and not proved here: a cut is a partial trace, the record is the spectrum of the
reduced density matrix, the size of the record is its rank or effective dimension `e^S`, and
measuring forces block-diagonal form, so the record says only which block. No theorem below
derives any of that. Every theorem takes the blocks as given, as a labelling `blk`, and
speaks about a finite spectrum already sorted into them.

What is proved:

* The entropy of a spectrum splits into the entropy of its record and the within-block
  entropy (`shannonEntropy_eq_blockProb_add_inner`). The same split holds for the von Neumann
  entropy of the diagonal, classical density matrices carrying the two spectra
  (`Sᵥₙ_eq_blockProb_add_inner`); this is not a statement about a general density matrix.
* Erasing only the record is charged at least `k_B T H(p)`, erasing the whole spectrum at
  least `k_B T (H(p) + ∑_k p_k S_k)`, and the Second Law forces nothing above the first bound
  (`centre_erasure_heat_ge`, `whole_erasure_heat_ge`, `centre_erasure_heat_sufficient`,
  `centre_erasure_heat_not_forced`).
* The effective dimension of a geometric mode varies strictly with its frequency at a fixed
  cut temperature (`effectiveDim`, `effectiveDim_strictMonoOn`, `effectiveDim_bounds`,
  `effectiveDim_tendsto_one`, `effectiveDim_tendsto_atTop`,
  `effectiveDim_modeBase_strictAntiOn`, `effectiveDim_modeBase_bounds`).
* A record space of at most `e^c` letters carries no entropy above `c`
  (`shannonEntropy_le_of_card_le_exp`).
* A record alphabet smaller than the whole forces collisions (`collisionCount_eq`,
  `collisionCount_ge`, `collisionCount_pos_of_card_lt_card`) and saturates `log m` only when
  uniform (`shannonEntropy_eq_log_card_iff_uniform`).
* A matrix fixed by every unitary conjugation is a scalar, so a state fixed that way is the
  maximally mixed state of its dimension, and at `n = 1` the unit matrix; no density matrix
  exists on `Fin 0` (`eq_smul_one_of_unitary_invariant`, `unitary_invariant_eq_maximallyMixed`,
  `maximallyMixedState_entropy`, `maximallyMixedState_one_pure`, `one_eq_zero_fin_zero`,
  `not_exists_densityMatrix_fin_zero`). The invariance is a hypothesis: no theorem derives it
  from coupling to every observable, from no-hair or from evaporation.

Scope. The block, erasure, collision and matrix statements are finite-dimensional. The mode
of `effectiveDim` is not: for `0 < q < 1` every weight `(1 - q) qⁿ` is strictly positive
(`Unruh.schmidt_pos`), its entropy is a series over all `n`, and its effective dimension is
above `1` (`effectiveDim_gt_one`). Only that effective dimension is compared with a finite
record space. The whole is high- or infinite-dimensional and is not claimed to be captured.
-/

namespace Unification.MeasurementCentre

open Filter Topology
open scoped BigOperators

/-! ### 1. The record is the centre: the block decomposition -/

section Blocks

open Finset

variable {Ω : Type*} [Fintype Ω] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The classical record left by a cut `blk : Ω → κ`: the probability of each block. -/
noncomputable def blockProb (d : Landauer.ProbDist Ω) (blk : Ω → κ) : Landauer.ProbDist κ where
  prob k := ∑ x ∈ univ.filter (fun x => blk x = k), d.prob x
  nonneg k := Finset.sum_nonneg fun x _ => d.nonneg x
  sum_eq_one := by
    rw [← d.sum_eq_one]
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_ite_eq univ (blk x) (fun _ => d.prob x)]
    simp

theorem blockProb_prob (d : Landauer.ProbDist Ω) (blk : Ω → κ) (k : κ) :
    (blockProb d blk).prob k = ∑ x : Ω, if blk x = k then d.prob x else 0 := by
  show (∑ x ∈ univ.filter (fun x => blk x = k), d.prob x) = _
  exact Finset.sum_filter (p := fun x => blk x = k) (f := fun x => d.prob x)

theorem uniform_prob {α : Type*} [Fintype α] [Nonempty α] (x : α) :
    (Landauer.ProbDist.uniform (Ω := α)).prob x = (Fintype.card α : ℝ)⁻¹ := by
  simp [Landauer.ProbDist.uniform]

/-- A single outcome lies in its block: `d x ≤ p (blk x)`. -/
theorem prob_le_blockProb (d : Landauer.ProbDist Ω) (blk : Ω → κ) (x : Ω) :
    d.prob x ≤ (blockProb d blk).prob (blk x) :=
  Finset.single_le_sum (fun y _ => d.nonneg y)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩)

/-- The entropy inside block `k`: the entropy of the spectrum conditioned on the record `k`. -/
noncomputable def innerEntropy (d : Landauer.ProbDist Ω) (blk : Ω → κ) (k : κ) : ℝ :=
  ∑ x : Ω, if blk x = k then
    Real.negMulLog (d.prob x / (blockProb d blk).prob k) else 0

/-- Split one term of `S = -∑ w log w` into the block term and the conditional term. -/
theorem negMulLog_eq_block_mul_inner_add_cond_mul_block (d : Landauer.ProbDist Ω)
    (blk : Ω → κ) (x : Ω) :
    Real.negMulLog (d.prob x) =
      (blockProb d blk).prob (blk x) *
          Real.negMulLog (d.prob x / (blockProb d blk).prob (blk x)) +
        (d.prob x / (blockProb d blk).prob (blk x)) *
          Real.negMulLog ((blockProb d blk).prob (blk x)) := by
  have hle := prob_le_blockProb d blk x
  by_cases h0 : (blockProb d blk).prob (blk x) = 0
  · have hx : d.prob x = 0 := by
      rw [h0] at hle
      exact le_antisymm hle (d.nonneg x)
    simp [h0, hx, Real.negMulLog_zero]
  · have hp : 0 < (blockProb d blk).prob (blk x) :=
      lt_of_le_of_ne ((blockProb d blk).nonneg _) (Ne.symm h0)
    have hmul : d.prob x =
        (blockProb d blk).prob (blk x) * (d.prob x / (blockProb d blk).prob (blk x)) := by
      field_simp
    conv_lhs => rw [hmul]
    rw [Real.negMulLog_mul]
    ring

private lemma sum_eq_sum_fiber {M : Type*} [AddCommMonoid M] (blk : Ω → κ) (f : Ω → M) :
    (∑ x : Ω, f x) = ∑ k : κ, ∑ x : Ω, if blk x = k then f x else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq univ (blk x) (fun _ => f x)]
  simp

/-- **Block decomposition: the Shannon chain rule for a finite alphabet.** For the spectrum
`d` and the blocks of a given labelling `blk`, `S(d) = H(p) + ∑_k p_k S_k`, where `p` is
the probability of each block and `S_k` the entropy of the spectrum conditioned on the
record `k`. This is the classical grouping property of Shannon entropy. Casini–Huerta–Rosabal
(arXiv:1312.1183) and Donnelly–Wall (arXiv:1412.1895) treat entanglement entropy for gauge
theories. They do not state this classical identity, and no result of theirs is proved here.
-/
theorem shannonEntropy_eq_blockProb_add_inner (d : Landauer.ProbDist Ω) (blk : Ω → κ) :
    Landauer.shannonEntropy d =
      Landauer.shannonEntropy (blockProb d blk) +
        ∑ k : κ, (blockProb d blk).prob k * innerEntropy d blk k := by
  have hsum :
      Landauer.shannonEntropy d =
        (∑ x : Ω, (blockProb d blk).prob (blk x) *
          Real.negMulLog (d.prob x / (blockProb d blk).prob (blk x))) +
        ∑ x : Ω, (d.prob x / (blockProb d blk).prob (blk x)) *
          Real.negMulLog ((blockProb d blk).prob (blk x)) := by
    unfold Landauer.shannonEntropy
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ =>
      negMulLog_eq_block_mul_inner_add_cond_mul_block d blk x
  have hS1 :
      (∑ x : Ω, (blockProb d blk).prob (blk x) *
        Real.negMulLog (d.prob x / (blockProb d blk).prob (blk x))) =
      ∑ k : κ, (blockProb d blk).prob k * innerEntropy d blk k := by
    rw [sum_eq_sum_fiber blk (fun x => (blockProb d blk).prob (blk x) *
      Real.negMulLog (d.prob x / (blockProb d blk).prob (blk x)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold innerEntropy
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : blk x = k
    · simp only [h, ite_true]
    · simp only [h, ite_false, mul_zero]
  have hS2 :
      (∑ x : Ω, (d.prob x / (blockProb d blk).prob (blk x)) *
        Real.negMulLog ((blockProb d blk).prob (blk x))) =
      Landauer.shannonEntropy (blockProb d blk) := by
    rw [sum_eq_sum_fiber blk (fun x => (d.prob x / (blockProb d blk).prob (blk x)) *
      Real.negMulLog ((blockProb d blk).prob (blk x)))]
    unfold Landauer.shannonEntropy
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h0 : (blockProb d blk).prob k = 0
    · have hfix :
          (∑ x : Ω, if blk x = k then
            (d.prob x / (blockProb d blk).prob (blk x)) *
              Real.negMulLog ((blockProb d blk).prob (blk x)) else 0) =
          ∑ x : Ω, if blk x = k then
            (d.prob x / (blockProb d blk).prob k) *
              Real.negMulLog ((blockProb d blk).prob k) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs with h
        · rw [h]
        · rfl
      rw [hfix, h0]
      simp [Real.negMulLog_zero]
    · have hp : 0 < (blockProb d blk).prob k :=
        lt_of_le_of_ne ((blockProb d blk).nonneg _) (Ne.symm h0)
      have hsumk : (∑ x : Ω, if blk x = k then d.prob x else 0) =
          (blockProb d blk).prob k := (blockProb_prob d blk k).symm
      have hsplit :
          (∑ x : Ω, if blk x = k then
            (d.prob x / (blockProb d blk).prob k) *
              Real.negMulLog ((blockProb d blk).prob k) else 0) =
          (∑ x : Ω, if blk x = k then d.prob x / (blockProb d blk).prob k else 0) *
            Real.negMulLog ((blockProb d blk).prob k) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
      have hfix2 :
          (∑ x : Ω, if blk x = k then
            (d.prob x / (blockProb d blk).prob (blk x)) *
              Real.negMulLog ((blockProb d blk).prob (blk x)) else 0) =
          ∑ x : Ω, if blk x = k then
            (d.prob x / (blockProb d blk).prob k) *
              Real.negMulLog ((blockProb d blk).prob k) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs with h
        · rw [h]
        · rfl
      have hdiv :
          (∑ x : Ω, if blk x = k then d.prob x / (blockProb d blk).prob k else 0) =
          (∑ x : Ω, if blk x = k then d.prob x else 0) / (blockProb d blk).prob k := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun x _ => by
          split_ifs with h
          · rfl
          · rw [zero_div]
      rw [hfix2, hsplit, hdiv, hsumk, div_self hp.ne', one_mul]
  rw [hsum, hS1, hS2]
  ring

/-- **Classical matrix form.** For the diagonal (classical) density matrices carrying the
joint spectrum and its record, the von Neumann entropies are the Shannon entropies, so the
same split holds. Both spectra are given. This says nothing about a general density matrix,
and it does not show that a measurement makes a state block-diagonal. -/
theorem Sᵥₙ_eq_blockProb_add_inner [DecidableEq Ω] (d : Landauer.ProbDist Ω) (blk : Ω → κ) :
    Unification.Physlib.Sᵥₙ
        (Unification.Physlib.MState.ofClassical
          (Unification.Physlib.Bridges.probEquiv d)) =
      Unification.Physlib.Sᵥₙ
          (Unification.Physlib.MState.ofClassical
            (Unification.Physlib.Bridges.probEquiv (blockProb d blk))) +
        ∑ k : κ, (blockProb d blk).prob k * innerEntropy d blk k := by
  have h1 := Unification.Physlib.Bridges.shannonEntropy_eq_Sᵥₙ (Ω := Ω) d
  have h2 := Unification.Physlib.Bridges.shannonEntropy_eq_Sᵥₙ (Ω := κ) (blockProb d blk)
  rw [← h1, ← h2, shannonEntropy_eq_blockProb_add_inner (d := d) (blk := blk)]

/-! #### A two-level spectrum: neither term is the whole -/

/-- For a uniform spectrum on a two-level space `κ × η` with `blk = fst`, the record is
uniform on `κ`. -/
theorem blockProb_uniform_fst {κ η : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [Fintype η] [Nonempty η] (k : κ) :
    (blockProb (Landauer.ProbDist.uniform (Ω := κ × η)) Prod.fst).prob k =
        (Landauer.ProbDist.uniform (Ω := κ)).prob k := by
  have hκ : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hη : (Fintype.card η : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hpre : ∀ a : κ,
      (∑ b : η, if a = k then (Landauer.ProbDist.uniform (Ω := κ × η)).prob (a, b) else 0) =
      (if a = k then (Fintype.card (κ × η) : ℝ)⁻¹ * (Fintype.card η : ℝ) else 0) := by
    intro a
    by_cases h : a = k
    · have hs : (∑ b : η, if a = k then
          (Landauer.ProbDist.uniform (Ω := κ × η)).prob (a, b) else 0) =
          ∑ _b : η, (Fintype.card (κ × η) : ℝ)⁻¹ :=
        Finset.sum_congr rfl (fun b _ => by simp only [h, ite_true, uniform_prob])
      rw [hs, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      simp only [h, ite_true]
      ring
    · simp only [h, ite_false, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_zero]
  rw [blockProb_prob, Fintype.sum_prod_type (fun x : κ × η =>
    if x.1 = k then (Landauer.ProbDist.uniform (Ω := κ × η)).prob x else 0)]
  simp only
  rw [Finset.sum_congr rfl (fun a _ => hpre a),
    Finset.sum_ite_eq' univ k (fun _ => (Fintype.card (κ × η) : ℝ)⁻¹ * (Fintype.card η : ℝ))]
  simp only [Finset.mem_univ, ite_true, uniform_prob, Fintype.card_prod, Nat.cast_mul]
  field_simp

/-- For a uniform spectrum on `κ × η`, every block's inner entropy is `log |η|`: the inside
of the block carries its own record, of size `|η|`. -/
theorem innerEntropy_uniform_fst {κ η : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [Fintype η] [Nonempty η] (k : κ) :
    innerEntropy (Landauer.ProbDist.uniform (Ω := κ × η)) Prod.fst k = Real.log (Fintype.card η) := by
  have hκ : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hη : (Fintype.card η : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hratio : (Fintype.card (κ × η) : ℝ)⁻¹ / (Fintype.card κ : ℝ)⁻¹ =
      (Fintype.card η : ℝ)⁻¹ := by
    rw [Fintype.card_prod, Nat.cast_mul]
    field_simp
  have hpre : ∀ a : κ,
      (∑ b : η, if a = k then
        Real.negMulLog ((Landauer.ProbDist.uniform (Ω := κ × η)).prob (a, b) /
          (Landauer.ProbDist.uniform (Ω := κ)).prob k) else 0) =
      (if a = k then (Fintype.card η : ℝ) * Real.negMulLog ((Fintype.card η : ℝ)⁻¹) else 0) := by
    intro a
    by_cases h : a = k
    · have hs : (∑ b : η, if a = k then
          Real.negMulLog ((Landauer.ProbDist.uniform (Ω := κ × η)).prob (a, b) /
            (Landauer.ProbDist.uniform (Ω := κ)).prob k) else 0) =
          ∑ _b : η, Real.negMulLog ((Fintype.card η : ℝ)⁻¹) :=
        Finset.sum_congr rfl (fun b _ => by simp only [h, ite_true, uniform_prob, hratio])
      rw [hs, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      simp only [h, ite_true]
    · simp only [h, ite_false, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_zero]
  have hun : Landauer.shannonEntropy (Landauer.ProbDist.uniform (Ω := η)) =
      (Fintype.card η : ℝ) * Real.negMulLog ((Fintype.card η : ℝ)⁻¹) := by
    have hstep : (∑ ω : η, Real.negMulLog ((Landauer.ProbDist.uniform (Ω := η)).prob ω)) =
        ∑ _ω : η, Real.negMulLog ((Fintype.card η : ℝ)⁻¹) :=
      Finset.sum_congr rfl (fun y _ => by rw [uniform_prob])
    show (∑ ω : η, Real.negMulLog ((Landauer.ProbDist.uniform (Ω := η)).prob ω)) = _
    rw [hstep, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  unfold innerEntropy
  rw [blockProb_uniform_fst k, Fintype.sum_prod_type (fun x : κ × η =>
    if x.1 = k then
      Real.negMulLog ((Landauer.ProbDist.uniform (Ω := κ × η)).prob x /
        (Landauer.ProbDist.uniform (Ω := κ)).prob k) else 0)]
  simp only
  rw [Finset.sum_congr rfl (fun a _ => hpre a),
    Finset.sum_ite_eq' univ k (fun _ =>
      (Fintype.card η : ℝ) * Real.negMulLog ((Fintype.card η : ℝ)⁻¹))]
  simp only [Finset.mem_univ, ite_true]
  exact hun.symm.trans (Landauer.shannonEntropy_uniform (Ω := η))

/-- **Hollowness witness.** For a uniform spectrum on `κ × η` with `|κ|, |η| ≥ 2`:
`H(p) = log |κ| > 0`, the inner entropy is `log |η| > 0`, and each is strictly below the
whole `log |κ| + log |η|`. Neither the centre nor the inside of the blocks is the record
on its own. -/
theorem two_level_split {κ η : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [Fintype η] [Nonempty η] (hκ : 2 ≤ Fintype.card κ) (hη : 2 ≤ Fintype.card η) :
    Landauer.shannonEntropy (blockProb (Landauer.ProbDist.uniform (Ω := κ × η)) Prod.fst) =
        Real.log (Fintype.card κ) ∧
      (∑ k : κ,
        (blockProb (Landauer.ProbDist.uniform (Ω := κ × η)) Prod.fst).prob k *
          innerEntropy (Landauer.ProbDist.uniform (Ω := κ × η)) Prod.fst k) =
        Real.log (Fintype.card η) ∧
      0 < Real.log (Fintype.card κ) ∧ 0 < Real.log (Fintype.card η) ∧
      Landauer.shannonEntropy (blockProb (Landauer.ProbDist.uniform (Ω := κ × η)) Prod.fst) <
        Landauer.shannonEntropy (Landauer.ProbDist.uniform (Ω := κ × η)) ∧
      (∑ k : κ,
        (blockProb (Landauer.ProbDist.uniform (Ω := κ × η)) Prod.fst).prob k *
          innerEntropy (Landauer.ProbDist.uniform (Ω := κ × η)) Prod.fst k) <
        Landauer.shannonEntropy (Landauer.ProbDist.uniform (Ω := κ × η)) := by
  have heq : blockProb (Landauer.ProbDist.uniform (Ω := κ × η)) Prod.fst =
      Landauer.ProbDist.uniform (Ω := κ) := by
    apply Landauer.ProbDist.ext
    intro k
    exact blockProb_uniform_fst k
  have hinner : (∑ k : κ,
      (blockProb (Landauer.ProbDist.uniform (Ω := κ × η)) Prod.fst).prob k *
        innerEntropy (Landauer.ProbDist.uniform (Ω := κ × η)) Prod.fst k) =
      Real.log (Fintype.card η) := by
    have hin : ∀ k : κ,
        (blockProb (Landauer.ProbDist.uniform (Ω := κ × η)) Prod.fst).prob k *
            innerEntropy (Landauer.ProbDist.uniform (Ω := κ × η)) Prod.fst k =
          (Fintype.card κ : ℝ)⁻¹ * Real.log (Fintype.card η) := by
      intro k
      rw [innerEntropy_uniform_fst k, heq, uniform_prob]
    rw [Finset.sum_congr rfl (fun k _ => hin k), ← Finset.sum_mul]
    have hsum : (∑ _k : κ, (Fintype.card κ : ℝ)⁻¹) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      field_simp
    rw [hsum, one_mul]
  have hκp : 0 < Real.log (Fintype.card κ) :=
    Real.log_pos (by exact_mod_cast (show 1 < Fintype.card κ by omega))
  have hηp : 0 < Real.log (Fintype.card η) :=
    Real.log_pos (by exact_mod_cast (show 1 < Fintype.card η by omega))
  have hsplit := shannonEntropy_eq_blockProb_add_inner
    (Landauer.ProbDist.uniform (Ω := κ × η)) Prod.fst
  rw [heq] at hsplit
  have hinner' := hinner
  rw [heq] at hinner'
  refine ⟨by rw [heq, Landauer.shannonEntropy_uniform], hinner, hκp, hηp, ?_, ?_⟩
  · rw [hsplit, heq, Landauer.shannonEntropy_uniform]
    linarith
  · rw [hsplit, Landauer.shannonEntropy_uniform (Ω := κ)]
    linarith

end Blocks

/-! ### 2. Erasure heat: the Second Law bounds the record's charge from below -/

section Erasure

open Finset

variable {Ω : Type*} [Fintype Ω] {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (d : Landauer.ProbDist Ω) (blk : Ω → κ)

/-- **Charged: the centre.** Erasing the block register (the record `p` on `κ`) to a blank
delivers at least `k_B T ln 2 · H(p) / ln 2`: `H(p) / ln 2` bits at `k_B T ln 2` each. -/
theorem centre_erasure_heat_ge {bath : Landauer.ThermalBath}
    (proc : Landauer.ThermodynamicProcess (Ω := κ) bath) (k₀ : κ)
    (hinit : proc.initial = blockProb d blk)
    (hfinal : proc.final = Landauer.ProbDist.pointMass k₀) :
    bath.kT * Real.log 2 * (Landauer.shannonEntropy (blockProb d blk) / Real.log 2) ≤
      proc.heat := by
  have h := Landauer.erasure_to_pointMass_heat_ge proc k₀ hfinal
  rw [hinit] at h
  have hne : Real.log 2 ≠ 0 := by
    intro h0
    have h := Real.log_eq_zero.mp h0
    norm_num at h
  have heq : bath.kT * Real.log 2 * (Landauer.shannonEntropy (blockProb d blk) / Real.log 2) =
      bath.kT * Landauer.shannonEntropy (blockProb d blk) := by
    field_simp
  rw [heq]
  exact h

/-- **The Second Law alone is compatible with heat `k_B T H(p)`.** There is a process erasing
the record `p` to the blank `k₀`, with the Second Law satisfied, whose heat is exactly
`k_B T H(p)`. The witness sets its `heat` field to that value and checks the Clausius
inequality; no physical reset is constructed, and this is no upper bound on the heat of one.
So `centre_erasure_heat_ge` is the only charge the Second Law forces on a process that
erases only the record. -/
theorem centre_erasure_heat_sufficient (bath : Landauer.ThermalBath) (k₀ : κ) :
    ∃ proc : Landauer.ThermodynamicProcess (Ω := κ) bath,
      proc.initial = blockProb d blk ∧ proc.final = Landauer.ProbDist.pointMass k₀ ∧
        proc.heat = bath.kT * Landauer.shannonEntropy (blockProb d blk) := by
  refine ⟨⟨blockProb d blk, Landauer.ProbDist.pointMass k₀,
    bath.kT * Landauer.shannonEntropy (blockProb d blk), ?_⟩, rfl, rfl, rfl⟩
  exact Landauer.second_law_of_heat_ge_entropy_drop _ _
    (by rw [Landauer.shannonEntropy_pointMass, sub_zero])

/-- **The Second Law forces nothing more.** For every `ε ≥ 0` there is a process erasing
the record `p` to the blank `k₀`, with the Second Law satisfied, whose heat is
`k_B T H(p) + ε`. The Second Law pins the heat of a reset of the record from below only. -/
theorem centre_erasure_heat_not_forced (bath : Landauer.ThermalBath) (k₀ : κ) (ε : ℝ)
    (hε : 0 ≤ ε) :
    ∃ proc : Landauer.ThermodynamicProcess (Ω := κ) bath,
      proc.initial = blockProb d blk ∧ proc.final = Landauer.ProbDist.pointMass k₀ ∧
        proc.heat = bath.kT * Landauer.shannonEntropy (blockProb d blk) + ε := by
  refine ⟨⟨blockProb d blk, Landauer.ProbDist.pointMass k₀,
    bath.kT * Landauer.shannonEntropy (blockProb d blk) + ε, ?_⟩, rfl, rfl, rfl⟩
  exact Landauer.second_law_of_heat_ge_entropy_drop _ _
    (by rw [Landauer.shannonEntropy_pointMass, sub_zero]
        have hnneg : 0 ≤ bath.kT * Landauer.shannonEntropy (blockProb d blk) :=
          mul_nonneg (Landauer.ThermalBath.kT_pos bath).le
            (Landauer.shannonEntropy_nonneg (blockProb d blk))
        linarith)

/-- **Charged only when recorded.** Erasing the whole spectrum `d` to a point delivers at
least `k_B T (H(p) + ∑_k p_k S_k)`: the within-block entropy enters the lower bound only
when the inside of the blocks is itself part of what is erased. -/
theorem whole_erasure_heat_ge [DecidableEq Ω] {bath : Landauer.ThermalBath}
    (proc : Landauer.ThermodynamicProcess (Ω := Ω) bath) (x₀ : Ω)
    (hinit : proc.initial = d)
    (hfinal : proc.final = Landauer.ProbDist.pointMass x₀) :
    bath.kT * (Landauer.shannonEntropy (blockProb d blk) +
      ∑ k : κ, (blockProb d blk).prob k * innerEntropy d blk k) ≤ proc.heat := by
  have h := Landauer.erasure_to_pointMass_heat_ge proc x₀ hfinal
  rw [hinit, shannonEntropy_eq_blockProb_add_inner d blk] at h
  exact h

/-- The gap between the two lower bounds, the whole and the record only, is exactly
`k_B T ∑_k p_k S_k`, the within-block entropy. It is strictly positive in the two-level
spectrum. This is a difference of bounds, not a statement about the heat of any device. -/
theorem uncharged_inner {bath : Landauer.ThermalBath} {κ η : Type*} [Fintype κ] [DecidableEq κ]
    [Nonempty κ] [Fintype η] [Nonempty η] (hκ : 2 ≤ Fintype.card κ) (hη : 2 ≤ Fintype.card η) :
    bath.kT * ((Landauer.shannonEntropy (Landauer.ProbDist.uniform (Ω := κ × η))) -
        Landauer.shannonEntropy
          (blockProb (Landauer.ProbDist.uniform (Ω := κ × η)) Prod.fst)) =
      bath.kT * (∑ k : κ,
        (blockProb (Landauer.ProbDist.uniform (Ω := κ × η)) Prod.fst).prob k *
          innerEntropy (Landauer.ProbDist.uniform (Ω := κ × η)) Prod.fst k) ∧
      0 < (∑ k : κ,
        (blockProb (Landauer.ProbDist.uniform (Ω := κ × η)) Prod.fst).prob k *
          innerEntropy (Landauer.ProbDist.uniform (Ω := κ × η)) Prod.fst k) := by
  have h := two_level_split hκ hη
  have hsplit := shannonEntropy_eq_blockProb_add_inner
    (Landauer.ProbDist.uniform (Ω := κ × η)) Prod.fst
  constructor
  · rw [hsplit]
    ring
  · rw [h.2.1]
    exact h.2.2.2.1

end Erasure

/-! ### 3. Variable dimension: the record size of a mode depends on its wavelength -/

section Dimension

open Unification.Unruh

/-- Effective dimension of the record of a geometric mode with base `q`: `e^{S}`, where `S`
is the entanglement entropy `Unification.Unruh.entanglementEntropy q` of the squared Schmidt
coefficients `(1 - q) qⁿ`. -/
noncomputable def effectiveDim (q : ℝ) : ℝ := Real.exp (entanglementEntropy q)

theorem effectiveDim_pos (q : ℝ) : 0 < effectiveDim q := Real.exp_pos _

/-- Closed form of the entropy on `(0, 1)`. -/
theorem entanglementEntropy_eq_form {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    entanglementEntropy q = -Real.log (1 - q) - q / (1 - q) * Real.log q := by
  rw [entanglementEntropy_eq_bose q hq0 hq1, boseEntropy_eq_logForm q hq0 hq1]
  rfl

/-- The derivative `S'(q) = -log q / (1 - q)²`, positive on `(0, 1)`. -/
theorem hasDerivAt_entanglementEntropy {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasDerivAt entanglementEntropy (-Real.log q / (1 - q) ^ 2) q := by
  have hne : 1 - q ≠ 0 := sub_ne_zero.mpr (ne_of_lt hq1).symm
  have hsub : HasDerivAt (fun x : ℝ => 1 - x) (0 - 1) q :=
    (hasDerivAt_const (c := (1:ℝ)) (x := q)).sub (hasDerivAt_id q)
  have h1 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 - q)⁻¹) q :=
    ((Real.hasDerivAt_log (x := 1 - q) hne).comp q hsub).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ => x / (1 - x)) ((1 - q)⁻¹ ^ 2) q :=
    ((hasDerivAt_id q).div hsub hne).congr_deriv (by rw [id_eq]; field_simp [hne]; ring)
  have h3 : HasDerivAt (fun x : ℝ => x / (1 - x) * Real.log x)
      ((1 - q)⁻¹ ^ 2 * Real.log q + q / (1 - q) * q⁻¹) q :=
    h2.mul (Real.hasDerivAt_log hq0.ne')
  have h4 : HasDerivAt (fun x : ℝ => -Real.log (1 - x) - x / (1 - x) * Real.log x)
      (-(-(1 - q)⁻¹) - ((1 - q)⁻¹ ^ 2 * Real.log q + q / (1 - q) * q⁻¹)) q :=
    h1.neg.sub h3
  refine h4.congr_deriv ?_ |>.congr_of_eventuallyEq ?_
  · field_simp [hne, hq0.ne']
    ring
  · filter_upwards [isOpen_Ioo.mem_nhds ⟨hq0, hq1⟩] with x hx
    exact entanglementEntropy_eq_form hx.1 hx.2

/-- The entropy is continuous on `(0, 1)`. -/
theorem continuousOn_entanglementEntropy : ContinuousOn entanglementEntropy (Set.Ioo (0:ℝ) 1) := by
  have hne : ∀ x ∈ Set.Ioo (0:ℝ) 1, (1 - x : ℝ) ≠ 0 := fun x hx => sub_ne_zero.mpr (ne_of_lt hx.2).symm
  have hA : ContinuousOn (fun x : ℝ => Real.log (1 - x)) (Set.Ioo (0:ℝ) 1) :=
    ((continuousOn_const (c := (1:ℝ))).sub continuousOn_id).log hne
  have hB : ContinuousOn (fun x : ℝ => x / (1 - x)) (Set.Ioo (0:ℝ) 1) :=
    continuousOn_id.div ((continuousOn_const (c := (1:ℝ))).sub continuousOn_id) hne
  have hC : ContinuousOn (fun x : ℝ => Real.log x) (Set.Ioo (0:ℝ) 1) :=
    continuousOn_id.log (fun x hx => hx.1.ne')
  exact ContinuousOn.congr (hA.neg.sub (hB.mul hC))
    (fun x hx => entanglementEntropy_eq_form hx.1 hx.2)

/-- **Strictly increasing in `q`.** `S(q)` is strictly increasing on `(0, 1)`. -/
theorem entanglementEntropy_strictMonoOn : StrictMonoOn entanglementEntropy (Set.Ioo (0:ℝ) 1) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun x => -Real.log x / (1 - x) ^ 2)
    (convex_Ioo 0 1) continuousOn_entanglementEntropy ?_ ?_
  <;> simp only [interior_Ioo]
  · intro x hx
    exact (hasDerivAt_entanglementEntropy hx.1 hx.2).hasDerivWithinAt (s := Set.Ioo (0:ℝ) 1)
  · intro x hx
    obtain ⟨hx0, hx1⟩ := hx
    have hlog : Real.log x < x - 1 := Real.log_lt_sub_one_of_pos hx0 (ne_of_lt hx1)
    have hden : 0 < (1 - x : ℝ) ^ 2 := sq_pos_of_pos (sub_pos.mpr hx1)
    exact div_pos (neg_pos.mpr (by linarith)) hden

/-- The effective dimension is strictly increasing in the base `q` on `(0, 1)`. -/
theorem effectiveDim_strictMonoOn : StrictMonoOn effectiveDim (Set.Ioo (0:ℝ) 1) := by
  intro a ha b hb hab
  exact Real.exp_lt_exp.mpr (entanglementEntropy_strictMonoOn ha hb hab)

/-- Two-sided bound: `1 / (1 - q) ≤ e^{S} ≤ e / (1 - q)` on `(0, 1)`. With
`n̄ = q / (1 - q)` this is `(n̄ + 1) ≤ e^{S} ≤ e (n̄ + 1)`. -/
theorem effectiveDim_bounds {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (1 - q)⁻¹ ≤ effectiveDim q ∧ effectiveDim q ≤ Real.exp 1 * (1 - q)⁻¹ := by
  have hq1' : 0 < 1 - q := sub_pos.mpr hq1
  have hlog : Real.log q ≤ q - 1 := Real.log_le_sub_one_of_pos hq0
  have hinv : Real.log q⁻¹ ≤ q⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hq0)
  rw [Real.log_inv] at hinv
  have hnneg : 0 ≤ q / (1 - q) := div_nonneg hq0.le hq1'.le
  have ht0 : 0 ≤ q / (1 - q) * (-Real.log q) :=
    mul_nonneg hnneg (neg_nonneg.mpr (by linarith))
  have ht1 : q / (1 - q) * (-Real.log q) ≤ 1 := by
    calc q / (1 - q) * (-Real.log q) ≤ q / (1 - q) * (q⁻¹ - 1) :=
          mul_le_mul_of_nonneg_left hinv hnneg
      _ = 1 := by
          field_simp [hq0.ne', sub_ne_zero.mpr (ne_of_lt hq1).symm]
  have hS : entanglementEntropy q = -Real.log (1 - q) + q / (1 - q) * (-Real.log q) := by
    rw [entanglementEntropy_eq_form hq0 hq1]
    ring
  have he : (1 - q)⁻¹ = Real.exp (-Real.log (1 - q)) := by
    rw [Real.exp_neg, Real.exp_log hq1']
  constructor
  · rw [effectiveDim, hS, he, Real.exp_le_exp]
    linarith
  · rw [effectiveDim, hS]
    have he2 : Real.exp 1 * (1 - q)⁻¹ = Real.exp (1 + -Real.log (1 - q)) := by
      rw [he, ← Real.exp_add]
    rw [he2, Real.exp_le_exp]
    linarith

/-- The geometric mode is never one-dimensional on `(0, 1)`: its entropy is strictly
positive. -/
theorem entanglementEntropy_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < entanglementEntropy q := by
  have hS : entanglementEntropy q = -Real.log (1 - q) + q / (1 - q) * (-Real.log q) := by
    rw [entanglementEntropy_eq_form hq0 hq1]
    ring
  rw [hS]
  have h1 : Real.log (1 - q) < 0 :=
    (Real.log_neg_iff (sub_pos.mpr hq1)).mpr (by linarith)
  have h2 : Real.log q < 0 := (Real.log_neg_iff hq0).mpr (by linarith)
  have hnneg : 0 ≤ q / (1 - q) := div_nonneg hq0.le (sub_pos.mpr hq1).le
  have h3 : 0 ≤ q / (1 - q) * (-Real.log q) := mul_nonneg hnneg (neg_nonneg.mpr h2.le)
  linarith

/-- **No finite record space for the mode.** On `(0, 1)` the effective dimension of the
geometric mode is strictly above `1`, and every weight `(1 - q) qⁿ` is strictly positive
(`Unruh.schmidt_pos`): the mode has support on all of `ℕ`, and it is not a finite record. -/
theorem effectiveDim_gt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 1 < effectiveDim q := by
  show 1 < Real.exp (entanglementEntropy q)
  exact Real.one_lt_exp_iff.mpr (entanglementEntropy_pos hq0 hq1)

/-- The continuous extension of the closed form to `q = 0`. -/
noncomputable def entropyExtension (q : ℝ) : ℝ :=
  -((1 - q) * Real.log (1 - q) + q * Real.log q) / (1 - q)

theorem entropyExtension_eq (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    entropyExtension q = entanglementEntropy q := by
  rw [entanglementEntropy_eq_form hq0 hq1]
  show -((1 - q) * Real.log (1 - q) + q * Real.log q) / (1 - q) = _
  field_simp [sub_ne_zero.mpr (ne_of_lt hq1).symm]
  ring

theorem continuousAt_entropyExtension_zero : ContinuousAt entropyExtension 0 := by
  have h1' : ContinuousAt (fun x : ℝ => x * Real.log x) (1:ℝ) :=
    Real.continuous_mul_log.continuousAt
  have hc : ContinuousAt ((fun x : ℝ => x * Real.log x) ∘ (fun x : ℝ => 1 - x)) 0 :=
    (Real.continuous_mul_log.comp ((continuous_const (y := (1:ℝ))).sub continuous_id)).continuousAt
  have h1 : ContinuousAt (fun x : ℝ => (1 - x) * Real.log (1 - x)) 0 := hc
  have h2 : ContinuousAt (fun x : ℝ => x * Real.log x) 0 := Real.continuous_mul_log.continuousAt
  have hden : ContinuousAt (fun x : ℝ => 1 - x) 0 :=
    (continuousAt_const (y := (1:ℝ))).sub continuousAt_id
  have hd : (fun x : ℝ => 1 - x) 0 ≠ 0 := by norm_num
  exact ((h1.add h2).neg).div hden hd

/-- `𝓝[>] 0` is `𝓝 0` together with `Ioi 0`. -/
private lemma nhdsWithin_pos_eq :
    (𝓝[>] (0:ℝ)) = (𝓝 (0:ℝ) ⊓ 𝓟 (Set.Ioi (0:ℝ))) := Filter.filter_eq rfl

/-- A limit to `0` along any filter on which the values are positive is a limit along the
right approach to `0`. -/
private lemma tendsto_nhdsWithin_pos_of_tendsto {f : ℝ → ℝ} {l : Filter ℝ}
    (h : Tendsto f l (𝓝 (0:ℝ))) (hp : ∀ᶠ x in l, f x ∈ Set.Ioi (0:ℝ)) :
    Tendsto f l (𝓝[>] (0:ℝ)) := by
  rw [nhdsWithin_pos_eq, tendsto_inf]
  exact ⟨h, (tendsto_principal).2 hp⟩

/-- `1 / x → +∞` as `x → 0⁺`. -/
private lemma tendsto_inv_nhdsWithin_pos :
    Tendsto (fun x : ℝ => x⁻¹) (𝓝[>] (0:ℝ)) atTop := by
  rw [tendsto_atTop]
  simp only [nhdsWithin_pos_eq]
  intro b
  have hb : 0 < max b 1 := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
  have hmem : Set.Ioi (0:ℝ) ∩ Set.Iio (max b 1 : ℝ)⁻¹ ∈ (𝓝 (0:ℝ) ⊓ 𝓟 (Set.Ioi (0:ℝ))) :=
    mem_inf_principal.mpr (Filter.mem_of_superset (Iio_mem_nhds (inv_pos.mpr hb))
    (fun x hx hxp => ⟨hxp, hx⟩))
  filter_upwards [hmem] with x hx
  have h1 : x * max b 1 < 1 := by
    have hlt := mul_lt_mul_of_pos_right (Set.mem_Iio.mp hx.2) hb
    rw [inv_mul_cancel₀ hb.ne'] at hlt
    exact hlt
  have h2 : b * x < x⁻¹ * x := by
    rw [inv_mul_cancel₀ (Set.mem_Ioi.mp hx.1).ne']
    calc b * x ≤ max b 1 * x :=
          mul_le_mul_of_nonneg_right (le_max_left b 1) (Set.mem_Ioi.mp hx.1).le
      _ < 1 := by rw [mul_comm]; exact h1
  exact (lt_of_mul_lt_mul_right h2 (Set.mem_Ioi.mp hx.1).le).le

private lemma tendsto_const_mul_nhdsWithin_pos {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => c * x) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  have h0 : Tendsto (fun x : ℝ => c * x) (𝓝[>] (0:ℝ)) (𝓝 (c * (0:ℝ))) :=
    ((continuousAt_const (y := c)).mul continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds
  rw [mul_zero] at h0
  refine tendsto_nhdsWithin_pos_of_tendsto h0 ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact mul_pos hc hx

/-- **`q → 0⁺`: the dimension tends to `1`.** With `q = e^{-ħω/T}` a small `q` is a high
angular frequency at a fixed temperature (short wavelength), or a temperature going to zero:
not a long wavelength. The entropy tends to `0`, so the effective dimension tends to `1`.
For every `q ∈ (0, 1)` all weights are strictly positive (`Unruh.schmidt_pos`) and
`1 < e^{S}` (`effectiveDim_gt_one`), so this is a statement about a limit of effective
dimensions. No state is shown to be pure. -/
theorem effectiveDim_tendsto_one : Tendsto effectiveDim (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have h0 : entropyExtension 0 = 0 := by simp [entropyExtension]
  have hexp : Tendsto (fun q : ℝ => Real.exp (entropyExtension q)) (𝓝 (0:ℝ)) (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto (entropyExtension 0)).comp
      continuousAt_entropyExtension_zero.tendsto
    rw [h0, Real.exp_zero] at h
    exact h
  have hI : Set.Ioi (0:ℝ) ∩ Set.Iio (1:ℝ) ∈ 𝓝[>] (0:ℝ) := by
    rw [nhdsWithin_pos_eq]
    exact mem_inf_principal.mpr (Filter.mem_of_superset (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))
      (fun x hx hxp => ⟨hxp, hx⟩))
  refine (hexp.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [hI] with q hq
  have hq1 := hq.2
  have hq := hq.1
  rw [entropyExtension_eq q hq hq1]
  rfl

/-- `𝓝[<] 1` is `𝓝 1` together with `Iio 1`. -/
private lemma nhdsWithin_lt_eq :
    (𝓝[<] (1:ℝ)) = (𝓝 (1:ℝ) ⊓ 𝓟 (Set.Iio (1:ℝ))) := Filter.filter_eq rfl

/-- **`q → 1⁻`: the dimension diverges.** -/
theorem effectiveDim_tendsto_atTop : Tendsto effectiveDim (𝓝[<] (1:ℝ)) atTop := by
  have hI : Set.Ioi (0:ℝ) ∩ Set.Iio (1:ℝ) ∈ 𝓝[<] (1:ℝ) := by
    rw [nhdsWithin_lt_eq]
    exact mem_inf_principal.mpr (Filter.mem_of_superset
      (Ioi_mem_nhds (by norm_num : (0:ℝ) < 1)) (fun x hx hxp => ⟨hx, hxp⟩))
  have hsub : Tendsto (fun q : ℝ => 1 - q) (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_pos_of_tendsto ?_ ?_
    · have h : Tendsto (fun q : ℝ => 1 - q) (𝓝 (1:ℝ)) (𝓝 ((1:ℝ) - 1)) :=
        ((continuousAt_const (y := (1:ℝ)) (x := (1:ℝ))).sub
          (continuousAt_id (x := (1:ℝ)))).tendsto
      have hz : (1:ℝ) - 1 = 0 := by norm_num
      rw [hz] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact sub_pos.mpr (Set.mem_Iio.mp hq)
  refine tendsto_atTop_mono' _ ?_ (tendsto_inv_nhdsWithin_pos.comp hsub)
  filter_upwards [hI] with q hq
  exact (effectiveDim_bounds hq.1 hq.2).1

/-! #### At a fixed cut temperature: `q = e^{-ħω/T}` -/

/-- Bose base of a mode of frequency `ω` at cut temperature `T` (`k_B = 1`). -/
noncomputable def modeBase (ħ ω T : ℝ) : ℝ := Real.exp (-ħ * ω / T)

/-- Unruh's base is this `q` at the Unruh temperature: `e^{-ħω/T_U} = e^{-2πω/κ}`. -/
theorem modeBase_eq_rindlerBase (ω κ ħ : ℝ) (hħ : 0 < ħ) (hκ : 0 < κ) :
    modeBase ħ ω (unruhTemperature ħ κ) = rindlerBase ω κ := by
  rw [modeBase, rindlerBase, unruhTemperature]
  congr 1
  field_simp [hħ.ne', hκ.ne', Real.pi_ne_zero]

theorem modeBase_eq_exp (ħ ω T : ℝ) (hT : T ≠ 0) :
    modeBase ħ ω T = Real.exp (-(ħ / T * ω)) := by
  rw [modeBase]
  congr 1
  field_simp [hT]

theorem modeBase_mem_Ioo (ħ ω T : ℝ) (hħ : 0 < ħ) (hω : 0 < ω) (hT : 0 < T) :
    0 < modeBase ħ ω T ∧ modeBase ħ ω T < 1 := by
  refine ⟨Real.exp_pos _, ?_⟩
  rw [modeBase_eq_exp ħ ω T hT.ne', Real.exp_lt_one_iff]
  have hpos : 0 < ħ / T * ω := mul_pos (div_pos hħ hT) hω
  linarith

/-- Bose–Einstein occupation of the mode: `n̄ = q / (1 - q) = 1 / (e^{ħω/T} - 1)`. -/
theorem meanOccupation_modeBase (ħ ω T : ℝ) :
    meanOccupation (modeBase ħ ω T) = 1 / (Real.exp (ħ * ω / T) - 1) := by
  rw [modeBase, show -ħ * ω / T = -(ħ * ω / T) by ring, meanOccupation, Real.exp_neg]
  field_simp [Real.exp_ne_zero _]

/-- **At fixed `T`, the record dimension decreases strictly with `ω`.** -/
theorem effectiveDim_modeBase_strictAntiOn (ħ T : ℝ) (hħ : 0 < ħ) (hT : 0 < T) :
    StrictAntiOn (fun ω => effectiveDim (modeBase ħ ω T)) (Set.Ioi (0:ℝ)) := by
  intro a ha b hb hab
  have hq : Real.exp (-ħ * b / T) < Real.exp (-ħ * a / T) := by
    refine Real.exp_lt_exp.mpr ?_
    have h1 : ħ * a / T < ħ * b / T :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hab hħ) hT
    have e1 : -ħ * b / T = -(ħ * b / T) := by ring
    have e2 : -ħ * a / T = -(ħ * a / T) := by ring
    rw [e1, e2]
    exact neg_lt_neg h1
  have hqa : modeBase ħ a T ∈ Set.Ioo (0:ℝ) 1 := modeBase_mem_Ioo ħ a T hħ ha hT
  have hqb : modeBase ħ b T ∈ Set.Ioo (0:ℝ) 1 := modeBase_mem_Ioo ħ b T hħ hb hT
  exact effectiveDim_strictMonoOn hqb hqa hq

/-- **`ω → ∞`: the dimension tends to `1`.** The effective dimension of a mode far above the
cut temperature tends to `1`; at every finite `ω` it is still above `1` (`effectiveDim_gt_one`),
so no finite frequency carries no record. -/
theorem effectiveDim_modeBase_tendsto_one (ħ T : ℝ) (hħ : 0 < ħ) (hT : 0 < T) :
    Tendsto (fun ω => effectiveDim (modeBase ħ ω T)) atTop (𝓝 1) := by
  have hc : 0 < ħ / T := div_pos hħ hT
  have hlin : Tendsto (fun ω : ℝ => ħ / T * ω) atTop atTop := Tendsto.const_mul_atTop hc tendsto_id
  have h0 : Tendsto (fun ω : ℝ => Real.exp (-(ħ / T * ω))) atTop (𝓝 (0:ℝ)) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
  have hpos : Tendsto (fun ω : ℝ => Real.exp (-(ħ / T * ω))) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_pos_of_tendsto h0 (Filter.Eventually.of_forall fun _ => Real.exp_pos _)
  simp only [modeBase_eq_exp ħ _ T hT.ne']
  exact effectiveDim_tendsto_one.comp hpos

/-- **The occupation plus one is not `1 / x`.** For the base `q = e^{-x}`, `x > 0`: the Bose
occupation plus one, `n̄ + 1 = 1 / (1 - e^{-x})`, is strictly larger than `1 / x` (the chord
`1 - e^{-x} < x`), and `e^{S}` lies between `n̄ + 1` and `e (n̄ + 1)`. -/
theorem effectiveDim_exp_neg_bounds {x : ℝ} (hx : 0 < x) :
    1 / x < 1 / (1 - Real.exp (-x)) ∧
      1 / (1 - Real.exp (-x)) ≤ effectiveDim (Real.exp (-x)) ∧
      effectiveDim (Real.exp (-x)) ≤ Real.exp 1 * (1 / (1 - Real.exp (-x))) := by
  have hq0 : 0 < Real.exp (-x) := Real.exp_pos _
  have hq1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  have hpos : 0 < 1 - Real.exp (-x) := sub_pos.mpr hq1
  have hlt : 1 - Real.exp (-x) < x := by
    have h := Real.log_lt_sub_one_of_pos hq0 (ne_of_lt hq1)
    rw [Real.log_exp] at h
    linarith
  have hb := effectiveDim_bounds hq0 hq1
  refine ⟨one_div_lt_one_div_of_lt hpos hlt, by simpa [one_div] using hb.1, ?_⟩
  simpa [one_div] using hb.2

/-- **At fixed `T`: `T / (ħω) < e^{S}`.** The effective dimension of a mode's record is
strictly above `T / (ħω)`, written `1 / (ħ / T * ω)`. The Bose occupation plus one,
`n̄ + 1 = 1 / (1 - e^{-ħω/T})`, is also above it, and `e^{S}` lies between `n̄ + 1` and
`e (n̄ + 1)`. -/
theorem effectiveDim_modeBase_bounds (ħ ω T : ℝ) (hħ : 0 < ħ) (hω : 0 < ω) (hT : 0 < T) :
    1 / (ħ / T * ω) < effectiveDim (modeBase ħ ω T) := by
  have hx : 0 < ħ / T * ω := mul_pos (div_pos hħ hT) hω
  have h := effectiveDim_exp_neg_bounds hx
  rw [modeBase_eq_exp ħ ω T hT.ne']
  exact lt_of_lt_of_le h.1 h.2.1

/-- **`ω → 0⁺`: the dimension is unbounded.** A mode far below the cut temperature has
`e^{S} > T / (ħω)` (`effectiveDim_modeBase_bounds`). -/
theorem effectiveDim_modeBase_tendsto_atTop (ħ T : ℝ) (hħ : 0 < ħ) (hT : 0 < T) :
    Tendsto (fun ω => effectiveDim (modeBase ħ ω T)) (𝓝[>] (0:ℝ)) atTop := by
  have hc : 0 < ħ / T := div_pos hħ hT
  have hle : ∀ ω ∈ Set.Ioi (0:ℝ), 1 / (ħ / T * ω) ≤ effectiveDim (modeBase ħ ω T) :=
    fun ω hω => (effectiveDim_modeBase_bounds ħ ω T hħ hω hT).le
  refine tendsto_atTop_mono' _ ?_ (tendsto_inv_nhdsWithin_pos.comp (tendsto_const_mul_nhdsWithin_pos hc))
  filter_upwards [self_mem_nhdsWithin] with ω hω
  simpa using hle ω hω

/-! #### The gravity cap on the log-rank -/

/-- **Gravity caps the record.** If a record space has at most `e^{c}` states (for an event
horizon `c = A / (4 ħ G)`), no spectrum on it has entropy above `c`. The cap is reached only
when the space has exactly `e^{c}` states: the uniform spectrum reaches `log |α|`
(`Landauer.shannonEntropy_uniform`), which is `c` only then (`maximallyMixedState_entropy_eq_exp`). -/
theorem shannonEntropy_le_of_card_le_exp {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (p : Landauer.ProbDist α) {c : ℝ} (h : (Fintype.card α : ℝ) ≤ Real.exp c) :
    Landauer.shannonEntropy p ≤ c :=
  calc Landauer.shannonEntropy p ≤ Real.log (Fintype.card α : ℝ) :=
        Landauer.shannonEntropy_le_log_card p
    _ ≤ c := Iff.mpr (Real.log_le_iff_le_exp (Nat.cast_pos.mpr p.card_pos) (y := c)) h

end Dimension

/-! ### 4. Collisions: a record alphabet smaller than the whole forces collisions -/

section Collisions

open Finset

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Number of collisions of a record map `f : Ω → κ`: the ordered pairs of distinct
whole-states that are written down as the same letter. -/
noncomputable def collisionCount (f : Ω → κ) : ℝ :=
  ((univ.filter (fun q : Ω × Ω => q.1 ≠ q.2 ∧ f q.1 = f q.2)).card : ℝ)

/-- Size of the block of the letter `k`: the fibre of `f` over `k`. -/
noncomputable def fibreCard (f : Ω → κ) (k : κ) : ℝ :=
  ((univ.filter (fun x => f x = k)).card : ℝ)

omit [DecidableEq Ω] in
theorem fibreCard_sum (f : Ω → κ) : ∑ k : κ, fibreCard f k = Fintype.card Ω := by
  unfold fibreCard
  have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := (univ : Finset Ω))
    (t := (univ : Finset κ)) (fun x _ => Finset.mem_univ (f x))
  rw [Finset.card_univ] at h
  exact_mod_cast h.symm

/-- The blocks are the fibres: a whole-state collides with exactly the other states in its
own block, so `C = ∑_k n_k (n_k - 1)` for the block sizes `n_k`. -/
theorem collisionCount_eq (f : Ω → κ) :
    collisionCount f = ∑ k : κ, fibreCard f k * (fibreCard f k - 1) := by
  have hcard : collisionCount f =
      ∑ x : Ω, ∑ y : Ω, if x ≠ y ∧ f x = f y then (1 : ℝ) else 0 := by
    unfold collisionCount
    rw [show ((univ.filter (fun q : Ω × Ω => q.1 ≠ q.2 ∧ f q.1 = f q.2)).card : ℝ) =
      ∑ q : Ω × Ω, (if q.1 ≠ q.2 ∧ f q.1 = f q.2 then (1 : ℝ) else 0) from by
        exact_mod_cast Finset.card_filter (s := univ)
          (p := fun q : Ω × Ω => q.1 ≠ q.2 ∧ f q.1 = f q.2)]
    exact Fintype.sum_prod_type _
  have hinner : ∀ x : Ω,
      (∑ y : Ω, if x ≠ y ∧ f x = f y then (1 : ℝ) else 0) = fibreCard f (f x) - 1 := by
    intro x
    have heq : (univ.filter (fun y => x ≠ y ∧ f x = f y)) =
        (univ.filter (fun y => f y = f x)) \ {x} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [h2], fun h => h1 h.symm⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun h => h2 h.symm, h1.symm⟩
    rw [show (∑ y : Ω, if x ≠ y ∧ f x = f y then (1 : ℝ) else 0) =
        ((univ.filter (fun y => x ≠ y ∧ f x = f y)).card : ℝ) from by
      exact_mod_cast (Finset.card_filter (s := univ) (p := fun y => x ≠ y ∧ f x = f y)).symm,
      heq]
    have hmem : x ∈ univ.filter (fun y => f y = f x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩
    have h1 : (univ.filter (fun y => f y = f x) \ {x}).card =
        (univ.filter (fun y => f y = f x)).card - 1 := by
      rw [Finset.card_sdiff, Finset.singleton_inter_of_mem hmem, Finset.card_singleton]
    have hpos : 1 ≤ (univ.filter (fun y => f y = f x)).card :=
      Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨x, hmem⟩)
    unfold fibreCard
    rw [h1, Nat.cast_sub hpos]
    simp
  rw [hcard, Finset.sum_congr rfl (fun x _ => hinner x),
    ← Finset.sum_fiberwise_of_maps_to (fun x (_ : x ∈ univ) => Finset.mem_univ (f x))
      (fun x => fibreCard f (f x) - 1)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
    Finset.sum_const, nsmul_eq_mul]
  rfl

/-- **Collision lower bound.** With `N` whole-states and an alphabet of `m` letters,
`C ≥ N² / m - N` (Cauchy–Schwarz on the block sizes). -/
theorem collisionCount_ge (f : Ω → κ) (hΩ : 0 < Fintype.card Ω) :
    (Fintype.card Ω : ℝ) ^ 2 / Fintype.card κ - Fintype.card Ω ≤ collisionCount f := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp hΩ
  have hκ : (0 : ℝ) < Fintype.card κ :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨f x⟩)
  have hN : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr hΩ
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset κ) (fibreCard f) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hcs
  rw [fibreCard_sum f] at hcs
  have hsum : (∑ k : κ, fibreCard f k * (fibreCard f k - 1)) =
      (∑ k : κ, fibreCard f k ^ 2) - Fintype.card Ω := by
    calc (∑ k : κ, fibreCard f k * (fibreCard f k - 1))
        = (∑ k : κ, (fibreCard f k * fibreCard f k - fibreCard f k)) :=
          Finset.sum_congr rfl fun k _ => by ring
      _ = (∑ k : κ, fibreCard f k * fibreCard f k) - ∑ k : κ, fibreCard f k :=
          Finset.sum_sub_distrib (fun k => fibreCard f k * fibreCard f k) (fun k => fibreCard f k)
      _ = (∑ k : κ, fibreCard f k ^ 2) - Fintype.card Ω := by
          rw [show (∑ k : κ, fibreCard f k * fibreCard f k) = ∑ k : κ, fibreCard f k ^ 2 from
            Finset.sum_congr rfl fun k _ => (sq (fibreCard f k)).symm, fibreCard_sum f]
  rw [collisionCount_eq, hsum]
  have hdiv := (div_le_iff₀ hκ).2 hcs
  linarith

/-- **Fewer letters than states forces a collision.** A record alphabet strictly smaller
than the whole cannot be injective: codes form from collisions. -/
theorem collisionCount_pos_of_card_lt_card (f : Ω → κ) (h : Fintype.card κ < Fintype.card Ω) :
    0 < collisionCount f := by
  have hΩ : 0 < Fintype.card Ω :=
    Nat.pos_of_ne_zero fun h0 => by
      rw [h0] at h
      exact (Nat.not_lt_zero _ h).elim
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp hΩ
  have hκ : (0 : ℝ) < Fintype.card κ :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨f x⟩)
  have hN0 : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr hΩ
  have hN : (Fintype.card κ : ℝ) < Fintype.card Ω := by exact_mod_cast h
  have hbound := collisionCount_ge f hΩ
  have hlt : (Fintype.card Ω : ℝ) < (Fintype.card Ω : ℝ) ^ 2 / Fintype.card κ := by
    rw [lt_div_iff₀ hκ]
    nlinarith [mul_pos (sub_pos.mpr hN) hN0]
  linarith

/-! #### The uniform whole: `log N = H(record) + mean log(block size)` -/

omit [DecidableEq Ω] in
theorem blockProb_uniform_eq (f : Ω → κ) [Nonempty Ω] (k : κ) :
    (blockProb (Landauer.ProbDist.uniform (Ω := Ω)) f).prob k = fibreCard f k / Fintype.card Ω := by
  rw [blockProb_prob]
  simp only [uniform_prob]
  unfold fibreCard
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Inside a nonempty block, a uniform whole is uniform on the block: the inner entropy is
the log of the block size. -/
theorem innerEntropy_uniform_eq (f : Ω → κ) [Nonempty Ω] (k : κ)
    (hne : 0 < fibreCard f k) :
    innerEntropy (Landauer.ProbDist.uniform (Ω := Ω)) f k = Real.log (fibreCard f k) := by
  have hN : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold innerEntropy fibreCard at *
  rw [blockProb_uniform_eq f k]
  unfold fibreCard
  have hstep : ∀ x : Ω, (if f x = k then
      Real.negMulLog ((Landauer.ProbDist.uniform (Ω := Ω)).prob x /
        ((univ.filter (fun x => f x = k)).card / Fintype.card Ω)) else 0) =
      (if f x = k then Real.negMulLog (((univ.filter (fun x => f x = k)).card : ℝ)⁻¹) else 0) := by
    intro x
    by_cases hx : f x = k
    · simp only [hx, ite_true, uniform_prob]
      congr 1
      field_simp [hne, hN]
    · simp only [hx, ite_false]
  have hne' : (univ.filter (fun x => f x = k)).Nonempty :=
    Finset.card_pos.mp (by exact_mod_cast hne)
  have hu : Landauer.shannonEntropy
      (Landauer.ProbDist.uniformOn (univ.filter (fun x => f x = k)) hne') =
      Real.log ((univ.filter (fun x => f x = k)).card : ℝ) :=
    Landauer.shannonEntropy_uniformOn _ _
  have hu' : (∑ x ∈ univ.filter (fun x => f x = k),
      Real.negMulLog (((univ.filter (fun x => f x = k)).card : ℝ)⁻¹)) =
      Real.log ((univ.filter (fun x => f x = k)).card : ℝ) := by
    rw [← hu]
    simp only [Landauer.shannonEntropy, Landauer.ProbDist.uniformOn, apply_ite,
      Real.negMulLog_zero, Finset.sum_ite_mem, Finset.univ_inter]
  rw [Finset.sum_congr rfl (fun x _ => hstep x), ← Finset.sum_filter]
  exact hu'

omit [DecidableEq Ω] in
/-- **The uniform whole, split by the record.** `log N = H(p) + ∑_k (n_k / N) log n_k`: the
record entropy plus the mean log of the block size. -/
theorem uniform_split (f : Ω → κ) [Nonempty Ω] :
    Real.log (Fintype.card Ω) =
      Landauer.shannonEntropy (blockProb (Landauer.ProbDist.uniform (Ω := Ω)) f) +
        ∑ k : κ, (blockProb (Landauer.ProbDist.uniform (Ω := Ω)) f).prob k *
          innerEntropy (Landauer.ProbDist.uniform (Ω := Ω)) f k := by
  rw [← shannonEntropy_eq_blockProb_add_inner (d := Landauer.ProbDist.uniform (Ω := Ω)) (blk := f),
    Landauer.shannonEntropy_uniform]

end Collisions

/-! #### Equality in `H ≤ log m` holds exactly for the uniform record -/

section UniformEq

open Finset

variable {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]

omit [Fintype κ] [DecidableEq κ] [Nonempty κ] in
private lemma negMulLog_term_eq (r : κ → ℝ) {N : ℝ} (hN : 0 < N) (x : κ) (hx : 0 < r x) :
    N * Real.negMulLog (r x) = (N * r x) * (-Real.log (N * r x)) + (N * r x) * Real.log N := by
  rw [Real.negMulLog_def]
  dsimp only
  have hl : Real.log (r x) = Real.log (N * r x) - Real.log N := by
    rw [Real.log_mul (ne_of_gt hN) (ne_of_gt hx)]
    ring
  rw [hl]
  ring

private lemma log_inv_mul_le {t : ℝ} (ht : 0 < t) : t * (-Real.log t) ≤ 1 - t := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv] at h
  have h2 := mul_le_mul_of_nonneg_left h ht.le
  rw [mul_sub, mul_inv_cancel₀ (ne_of_gt ht), mul_one] at h2
  linarith

private lemma log_inv_mul_lt {t : ℝ} (ht : 0 < t) (hne : t ≠ 1) : t * (-Real.log t) < 1 - t := by
  have h := Real.log_lt_sub_one_of_pos (inv_pos.mpr ht)
    (fun hi => hne (mul_right_cancel₀ (inv_ne_zero (ne_of_gt ht))
      (by rw [mul_inv_cancel₀ (ne_of_gt ht), hi, mul_one])))
  rw [Real.log_inv] at h
  have h2 := mul_lt_mul_of_pos_left h ht
  rw [mul_sub, mul_inv_cancel₀ (ne_of_gt ht), mul_one] at h2
  linarith

omit [DecidableEq κ] in
/-- **Saturation of `H ≤ log |κ|`.** A distribution on `κ` reaches the bound `log |κ|`
exactly when it is uniform. -/
theorem shannonEntropy_eq_log_card_iff_uniform (p : Landauer.ProbDist κ) :
    Landauer.shannonEntropy p = Real.log (Fintype.card κ) ↔
      p = Landauer.ProbDist.uniform := by
  set N : ℝ := (Fintype.card κ : ℝ) with hNdef
  have hN : 0 < N := p.card_pos_real
  have hdnonneg : ∀ x : κ,
      0 ≤ (N * p.prob x) * Real.log N + (1 - N * p.prob x)
        - N * Real.negMulLog (p.prob x) := by
    intro x
    by_cases hx : p.prob x = 0
    · rw [hx]
      simp
    · have hxp := lt_of_le_of_ne (p.nonneg x) (Ne.symm hx)
      rw [negMulLog_term_eq p.prob hN x hxp]
      have := log_inv_mul_le (mul_pos hN hxp)
      linarith
  have hsum : (∑ x : κ, ((N * p.prob x) * Real.log N + (1 - N * p.prob x)
      - N * Real.negMulLog (p.prob x))) =
      N * Real.log N - N * Landauer.shannonEntropy p := by
    have h1 : (∑ x : κ, (N * p.prob x) * Real.log N) = N * Real.log N := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, p.sum_eq_one, mul_one]
    have h2 : (∑ x : κ, (1 - N * p.prob x)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
        ← Finset.mul_sum, p.sum_eq_one, mul_one, ← hNdef, sub_self]
    have h3 : (∑ x : κ, N * Real.negMulLog (p.prob x)) = N * Landauer.shannonEntropy p := by
      rw [Landauer.shannonEntropy, ← Finset.mul_sum]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2, h3]
    ring
  constructor
  · intro h
    by_contra hne
    have hEX : ∃ y : κ, 0 < p.prob y ∧ N * p.prob y ≠ 1 := by
      by_contra hcon
      push Not at hcon
      apply hne
      apply Landauer.ProbDist.ext
      intro y
      have hpos : ∀ z : κ, 0 < p.prob z := by
        intro z
        by_contra hz
        have hz0 : p.prob z = 0 := by linarith [p.nonneg z]
        have hT : ∀ w : κ, 0 ≤ (1 - N * p.prob w) := by
          intro w
          by_cases hw : 0 < p.prob w
          · rw [hcon w hw, sub_self]
          · rw [show p.prob w = 0 by linarith [p.nonneg w]]
            simp
        have hz1 : (1 - N * p.prob z) = 1 := by rw [hz0]; simp
        have hsum0 : (∑ w : κ, (1 - N * p.prob w)) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
            ← Finset.mul_sum, p.sum_eq_one, mul_one, ← hNdef, sub_self]
        have hlt := Finset.sum_pos' (fun w _ => hT w)
          ⟨z, Finset.mem_univ z, by rw [hz1]; norm_num⟩
        rw [hsum0] at hlt
        exact lt_irrefl _ hlt
      have hmul : p.prob y * N = 1 := by rw [mul_comm]; exact hcon y (hpos y)
      rw [uniform_prob]
      exact mul_right_cancel₀ (ne_of_gt hN)
        (by rw [← hNdef, inv_mul_cancel₀ (ne_of_gt hN)]; exact hmul)
    obtain ⟨y, hy0, hy1⟩ := hEX
    have hdy : 0 < (N * p.prob y) * Real.log N + (1 - N * p.prob y)
        - N * Real.negMulLog (p.prob y) := by
      rw [negMulLog_term_eq p.prob hN y hy0]
      have := log_inv_mul_lt (mul_pos hN hy0) hy1
      linarith
    have hpos := Finset.sum_pos' (fun x _ => hdnonneg x) ⟨y, Finset.mem_univ y, hdy⟩
    rw [hsum, h] at hpos
    linarith
  · rintro rfl
    exact Landauer.shannonEntropy_uniform

end UniformEq

/-! ### 5. A black hole measures down to the unit matrix -/

section BlackHole

open Matrix Finset
open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
/-- Every matrix is `H + i K` with `H`, `K` Hermitian. -/
theorem exists_isHermitian_add_smul (B : Matrix n n ℂ) :
    ∃ H K : Matrix n n ℂ, H.IsHermitian ∧ K.IsHermitian ∧ B = H + Complex.I • K := by
  refine ⟨(1 / 2 : ℂ) • (B + Bᴴ), (-(Complex.I / 2 : ℂ) : ℂ) • (B - Bᴴ), ?_, ?_, ?_⟩
  · show ((1 / 2 : ℂ) • (B + Bᴴ))ᴴ = (1 / 2 : ℂ) • (B + Bᴴ)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose]
    simp [add_comm]
  · show ((-(Complex.I / 2 : ℂ) : ℂ) • (B - Bᴴ))ᴴ =
      (-(Complex.I / 2 : ℂ) : ℂ) • (B - Bᴴ)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    have hs : star ((-(Complex.I / 2 : ℂ) : ℂ)) = -(-(Complex.I / 2 : ℂ) : ℂ) := by
      simp
      ring
    rw [hs, neg_smul, ← smul_neg, neg_sub]
  · have hI : Complex.I * Complex.I = (-1 : ℂ) := by rw [← pow_two]; exact Complex.I_sq
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
      smul_eq_mul]
    linear_combination ((B i j - star (B j i)) / 2) * hI

/-- **(a) The commutant of everything is the scalars.** A matrix that commutes with every
matrix is a scalar multiple of `1`. Reading, not proved: for a cut that couples to every
observable, the only operator all of them leave alone is the identity. This is a statement
about a commuting operator; it does not imply that a state is unitary-invariant (a″). -/
theorem eq_smul_one_of_commute_all (A : Matrix n n ℂ) (h : ∀ B, A * B = B * A) :
    ∃ c : ℂ, A = c • 1 := by
  classical
  have hmul : ∀ (i j k : n), A k j = (if k = j then (1 : ℂ) else 0) * A i i := by
    intro i j k
    have hk := congrArg (fun M : Matrix n n ℂ => M k i) (h (Matrix.single j i (1 : ℂ)))
    simp only [Matrix.mul_apply, Matrix.single_apply, and_true, ite_true, ite_mul, mul_one,
      zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_and] at hk
    by_cases hkj : k = j
    · simp only [hkj, ite_true, one_mul]
      simpa [hkj] using hk
    · have hkj' : j ≠ k := fun h' => hkj h'.symm
      simp only [hkj', ite_false, Finset.sum_const_zero] at hk
      simp only [hkj, ite_false, zero_mul]
      exact hk
  by_cases hn : IsEmpty n
  · refine ⟨0, ?_⟩
    ext a b
    exact (hn.false a).elim
  · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hn
    refine ⟨A i₀ i₀, ?_⟩
    ext a b
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hab : a = b
    · simp only [hab, ite_true, mul_one]
      simpa [hab] using hmul i₀ a a
    · simp only [hab, ite_false, mul_zero]
      have h1 := hmul i₀ b a
      simp only [hab, ite_false, zero_mul] at h1
      exact h1

/-- **(a′) … or with every Hermitian matrix**, since every matrix is `H + iK`. -/
theorem eq_smul_one_of_commute_all_isHermitian (A : Matrix n n ℂ)
    (h : ∀ B : Matrix n n ℂ, B.IsHermitian → A * B = B * A) :
    ∃ c : ℂ, A = c • 1 :=
  eq_smul_one_of_commute_all A fun B => by
    obtain ⟨H, K, hH, hK, hB⟩ := exists_isHermitian_add_smul B
    rw [hB, Matrix.mul_add, Matrix.add_mul, h H hH, Matrix.mul_smul, h K hK]
    simp only [Matrix.smul_mul]

/-- A unitary involution that is its own adjoint turns conjugation invariance into
commutation: `U ρ U = ρ` with `U² = 1` gives `U ρ = ρ U`. -/
private lemma commute_of_conj_involution (U ρ : Matrix n n ℂ) (hUU : U * U = 1)
    (hU : Uᴴ = U) (h : U * ρ * Uᴴ = ρ) : U * ρ = ρ * U := by
  have h1 : U * ρ * Uᴴ * U = ρ * U := by rw [h]
  rw [hU, Matrix.mul_assoc (U * ρ) U U, hUU, Matrix.mul_one] at h1
  exact h1

/-- The sign-flip unitary: `-1` on the basis vector `j`, `1` elsewhere. -/
noncomputable def signFlip (j : n) : Matrix n n ℂ :=
  Matrix.diagonal (fun i => if i = j then (-1 : ℂ) else 1)

theorem signFlip_sq (j : n) : signFlip j * signFlip j = 1 := by
  rw [signFlip, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  split_ifs <;> norm_num

omit [Fintype n] in
theorem signFlip_conjTranspose (j : n) : (signFlip j)ᴴ = signFlip j := by
  rw [signFlip]
  ext a b
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : a = b
  · subst h
    split_ifs <;> simp
  · simp only [Ne.symm h, ite_false, star_zero, h]

omit [Fintype n] in
private lemma swap_swap_apply (i j x : n) :
    Equiv.swap i j (Equiv.swap i j x) = x := by
  simp only [← Equiv.trans_apply, Equiv.swap_swap, Equiv.refl_apply]

omit [Fintype n] in
/-- Applying the transposition on both sides: `σ x = y → x = σ y`. -/
private lemma swap_key (i j x y : n) (hx : Equiv.swap i j x = y) :
    x = Equiv.swap i j y := by
  rw [← hx, swap_swap_apply]

/-- The permutation matrix of the transposition of `i` and `j`. -/
noncomputable def swapMatrix (i j : n) : Matrix n n ℂ :=
  Matrix.of fun a c => if Equiv.swap i j a = c then (1 : ℂ) else 0

omit [Fintype n] in
theorem swapMatrix_conjTranspose (i j : n) : (swapMatrix i j)ᴴ = swapMatrix i j := by
  ext a b
  simp only [swapMatrix, Matrix.of_apply, Matrix.conjTranspose_apply]
  by_cases h1 : Equiv.swap i j b = a
  · have h2 : Equiv.swap i j a = b := (swap_key i j _ _ h1).symm
    simp only [h1, h2, ite_true, star_one]
  · have h2 : ¬ Equiv.swap i j a = b := fun hb => h1 (swap_key i j _ _ hb).symm
    simp only [h1, h2, ite_false, star_zero]

/-- Conjugation by the transposition permutes the entries: `(U ρ U)ₐᵦ = ρ_{σa, σb}`. -/
theorem swapMatrix_mul_apply (i j : n) (ρ : Matrix n n ℂ) (a b : n) :
    (swapMatrix i j * ρ * swapMatrix i j) a b = ρ (Equiv.swap i j a) (Equiv.swap i j b) := by
  have hleft : ∀ z : n, (swapMatrix i j * ρ) a z = ρ (Equiv.swap i j a) z := by
    intro z
    rw [Matrix.mul_apply, swapMatrix]
    rw [Finset.sum_eq_single_of_mem (Equiv.swap i j a) (Finset.mem_univ _) ?_]
    · simp
    · intro d _ hd
      have hd' : ¬ Equiv.swap i j a = d := fun hx => by
        have k1 := swap_key i j _ _ hx
        apply hd
        rw [k1, swap_swap_apply]
      simp only [Matrix.of_apply, hd', ite_false, zero_mul]
  show (∑ c : n, (swapMatrix i j * ρ) a c * swapMatrix i j c b) = _
  rw [Finset.sum_eq_single_of_mem (Equiv.swap i j b) (Finset.mem_univ _) ?_]
  · show (swapMatrix i j * ρ) a (Equiv.swap i j b) *
        (Matrix.of fun a c => if Equiv.swap i j a = c then (1 : ℂ) else 0) (Equiv.swap i j b) b = _
    rw [hleft]
    simp only [Matrix.of_apply]
    rw [swap_swap_apply]
    simp only [reduceIte, mul_one]
  · intro c _ hc
    have hc' : ¬ Equiv.swap i j c = b := fun hx => hc (swap_key i j _ _ hx)
    rw [show swapMatrix i j c b = (if Equiv.swap i j c = b then (1 : ℂ) else 0) from rfl]
    simp only [hc', ite_false, mul_zero]

theorem swapMatrix_sq (i j : n) : swapMatrix i j * swapMatrix i j = 1 := by
  ext a b
  have h := swapMatrix_mul_apply i j 1 a b
  simp only [Matrix.mul_one, Matrix.one_apply, Equiv.apply_eq_iff_eq] at h
  exact h

/-- **(a″) The unitary-invariant state.** The only matrix that every unitary conjugation
leaves fixed is a scalar multiple of `1`. -/
theorem eq_smul_one_of_unitary_invariant (ρ : Matrix n n ℂ)
    (h : ∀ U ∈ Matrix.unitaryGroup n ℂ, U * ρ * Uᴴ = ρ) : ∃ c : ℂ, ρ = c • 1 := by
  classical
  have hD : ∀ j : n, signFlip j * ρ = ρ * signFlip j := by
    intro j
    refine commute_of_conj_involution _ _ (signFlip_sq j) (signFlip_conjTranspose j)
      (h _ (Matrix.mem_unitaryGroup_iff.mpr ?_))
    rw [Matrix.star_eq_conjTranspose, signFlip_conjTranspose]
    exact signFlip_sq j
  have hoff : ∀ a b : n, a ≠ b → ρ a b = 0 := by
    intro a b hab
    have hk := congrArg (fun M : Matrix n n ℂ => M a b) (hD a)
    simp only [signFlip, Matrix.diagonal_mul, Matrix.mul_diagonal] at hk
    simp [Ne.symm hab] at hk
    have hz : ρ a b + ρ a b = 0 := by linear_combination -hk
    have h2 : (2 : ℂ) * ρ a b = 0 := by linear_combination hz
    rcases mul_eq_zero.mp h2 with h | h
    · norm_num at h
    · exact h
  have hdiag : ∀ a b : n, ρ a a = ρ b b := by
    intro a b
    have hk := congrArg (fun M : Matrix n n ℂ => M a a)
      (h (swapMatrix a b) (Matrix.mem_unitaryGroup_iff.mpr (by
        rw [Matrix.star_eq_conjTranspose, swapMatrix_conjTranspose]
        exact swapMatrix_sq a b)))
    rw [swapMatrix_conjTranspose, swapMatrix_mul_apply, Equiv.swap_apply_left] at hk
    exact hk.symm
  by_cases hn : IsEmpty n
  · refine ⟨0, ?_⟩
    ext a b
    exact (hn.false a).elim
  · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hn
    refine ⟨ρ i₀ i₀, ?_⟩
    ext a b
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hab : a = b
    · simp only [hab, ite_true, mul_one, hdiag b i₀]
    · simp only [hab, ite_false, mul_zero]
      exact hoff a b hab

/-- The maximally mixed state on `n` levels: `(1/n) • 1`. -/
noncomputable def maximallyMixedState (n : ℕ) [Nonempty (Fin n)] :
    Unification.Physlib.MState (Fin n) :=
  Unification.Physlib.MState.ofClassical
    (Unification.Physlib.Bridges.probEquiv (Landauer.ProbDist.uniform (Ω := Fin n)))

theorem maximallyMixedState_m (n : ℕ) [Nonempty (Fin n)] :
    (maximallyMixedState n).m = ((n : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have hconst : ∀ c : ℂ, Matrix.diagonal (fun _ : Fin n => c) = c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    intro c
    ext i j
    by_cases h : i = j
    · simp [h]
    · simp [h]
  show (Unification.Physlib.HermitianMat.diagonal
    (fun x => (((Unification.Physlib.Bridges.probEquiv
      (Landauer.ProbDist.uniform (Ω := Fin n))) x : unitInterval) : ℝ))).mat = _
  rw [Unification.Physlib.HermitianMat.diagonal_mat]
  simp only [Unification.Physlib.Bridges.probEquiv_apply, uniform_prob]
  rw [hconst, Fintype.card_fin, Complex.ofReal_inv]

/-- **A unitary-invariant state is maximally mixed.** A density matrix fixed by every unitary
conjugation is the maximally mixed state of its dimension. The invariance is a hypothesis.
No theorem derives it from coupling to every observable, from no-hair or from evaporation,
so this is not a proof of no-hair. -/
theorem unitary_invariant_eq_maximallyMixed {n : ℕ} [Nonempty (Fin n)]
    (ρ : Unification.Physlib.MState (Fin n))
    (hρ : ∀ U ∈ Matrix.unitaryGroup (Fin n) ℂ, U * ρ.m * Uᴴ = ρ.m) :
    ρ = maximallyMixedState n := by
  obtain ⟨c, hc⟩ := eq_smul_one_of_unitary_invariant ρ.m hρ
  have htr : (c • (1 : Matrix (Fin n) (Fin n) ℂ)).trace = 1 := by rw [← hc]; exact ρ.tr'
  rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at htr
  have hcard : (Fintype.card (Fin n) : ℂ) = (n : ℝ) := by simp
  rw [hcard] at htr
  have hn0 : (n : ℝ) ≠ 0 := by
    intro h0
    exact Fintype.card_ne_zero (α := Fin n) (by rw [Fintype.card_fin]; exact_mod_cast h0)
  have n0 : n ≠ 0 := fun h0 => hn0 (by rw [h0]; simp)
  push_cast at htr
  have hc' : c = ((n : ℝ)⁻¹ : ℂ) :=
    mul_right_cancel₀ (Nat.cast_ne_zero.mpr n0)
      (by push_cast; rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr n0)]; exact htr)
  refine Unification.Physlib.MState.m_inj ?_
  show ρ.m = _
  rw [hc, hc', maximallyMixedState_m n]

/-! #### (b) A shrinking record space (reading: evaporation) -/

/-- The entropy of the maximally mixed state on `n` levels is `log n`: for that state the
record is the dimension, one number. -/
theorem maximallyMixedState_entropy (n : ℕ) [Nonempty (Fin n)] :
    Unification.Physlib.Sᵥₙ (maximallyMixedState n) = Real.log n := by
  rw [maximallyMixedState, ← Unification.Physlib.Bridges.shannonEntropy_eq_Sᵥₙ (Ω := Fin n) _,
    Landauer.shannonEntropy_uniform]
  simp

/-- With `n = e^{A / (4 ħ G)}` states, that number is `A / (4 ħ G)`: the area. -/
theorem maximallyMixedState_entropy_eq_exp (n : ℕ) [Nonempty (Fin n)] {c : ℝ}
    (h : (n : ℝ) = Real.exp c) :
    Unification.Physlib.Sᵥₙ (maximallyMixedState n) = c := by
  rw [maximallyMixedState_entropy n, h, Real.log_exp]

/-- **Strict monotonicity in the dimension.** `log m < log n` when `m < n`. Reading: a
shrinking record space carries strictly less entropy. Evaporation itself is not modelled. -/
theorem maximallyMixedState_entropy_strictMono {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
    (hmn : m < n) :
    Unification.Physlib.Sᵥₙ (maximallyMixedState m) <
      Unification.Physlib.Sᵥₙ (maximallyMixedState n) := by
  have hm : 0 < m := by
    obtain ⟨x⟩ := (inferInstance : Nonempty (Fin m))
    have h1 := x.isLt
    have h2 := x.pos
    omega
  rw [maximallyMixedState_entropy, maximallyMixedState_entropy]
  exact Real.log_lt_log (Nat.cast_pos.mpr hm) (by exact_mod_cast hmn)

/-- At `n = 1` the state is the unit matrix. -/
theorem maximallyMixedState_one_m :
    (maximallyMixedState 1).m = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  rw [maximallyMixedState_m 1]
  norm_num

/-- **At `n = 1` the state is pure**: idempotent, of purity `1`, and of entropy `0`. -/
theorem maximallyMixedState_one_pure :
    (maximallyMixedState 1).m * (maximallyMixedState 1).m = (maximallyMixedState 1).m
      ∧ Unification.PageCurve.purity (maximallyMixedState 1).m = 1
      ∧ Unification.Physlib.Sᵥₙ (maximallyMixedState 1) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [maximallyMixedState_one_m]
    simp
  · rw [maximallyMixedState_one_m]
    simp [Unification.PageCurve.purity]
  · rw [maximallyMixedState_entropy 1]
    simp

/-! #### (c) The `0 × 0` endpoint -/

/-- The record space has ceased to exist: at `0 × 0` the identity is the zero matrix. This
is not a final state. -/
theorem one_eq_zero_fin_zero {R : Type*} [AddMonoidWithOne R] :
    (1 : Matrix (Fin 0) (Fin 0) R) = 0 := by
  ext i j
  exact i.elim0

/-- The determinant of the empty matrix is the empty product, `1`. -/
theorem det_one_fin_zero {R : Type*} [CommRing R] :
    (1 : Matrix (Fin 0) (Fin 0) R).det = 1 :=
  Matrix.det_isEmpty

/-- The trace of an empty matrix is the empty sum, `0`. -/
theorem trace_fin_zero {R : Type*} [AddCommMonoid R] (A : Matrix (Fin 0) (Fin 0) R) :
    A.trace = 0 := by
  simp [Matrix.trace]

/-- **No density matrix exists at `0 × 0`**: there is no matrix of trace one, so there is no
state and no record there. -/
theorem not_exists_densityMatrix_fin_zero {R : Type*} [CommRing R] [Nontrivial R] :
    ¬ ∃ ρ : Matrix (Fin 0) (Fin 0) R, ρ.trace = 1 := by
  rintro ⟨ρ, hρ⟩
  rw [trace_fin_zero] at hρ
  exact (one_ne_zero : (1 : R) ≠ 0) hρ.symm

/-! #### (d) Pólya -/

/-- `Unification.Polya.returnProb 0` is the constant series `1`. This only unfolds the
convention `if d = 0 then 1` of `Unification.Polya.returnProb`; it is no independent
evidence about the empty matrix. -/
theorem returnProb_zero_dim (t : ℕ) : Unification.Polya.returnProb 0 t = 1 := by
  simp [Unification.Polya.returnProb]

end BlackHole

end Unification.MeasurementCentre

#print axioms Unification.MeasurementCentre.shannonEntropy_eq_blockProb_add_inner
#print axioms Unification.MeasurementCentre.two_level_split
#print axioms Unification.MeasurementCentre.centre_erasure_heat_ge
#print axioms Unification.MeasurementCentre.centre_erasure_heat_sufficient
#print axioms Unification.MeasurementCentre.centre_erasure_heat_not_forced
#print axioms Unification.MeasurementCentre.effectiveDim_gt_one
#print axioms Unification.MeasurementCentre.effectiveDim_exp_neg_bounds
#print axioms Unification.MeasurementCentre.effectiveDim_modeBase_bounds
#print axioms Unification.MeasurementCentre.whole_erasure_heat_ge
#print axioms Unification.MeasurementCentre.effectiveDim_strictMonoOn
#print axioms Unification.MeasurementCentre.effectiveDim_tendsto_one
#print axioms Unification.MeasurementCentre.effectiveDim_tendsto_atTop
#print axioms Unification.MeasurementCentre.effectiveDim_modeBase_strictAntiOn
#print axioms Unification.MeasurementCentre.effectiveDim_modeBase_tendsto_one
#print axioms Unification.MeasurementCentre.effectiveDim_modeBase_tendsto_atTop
#print axioms Unification.MeasurementCentre.collisionCount_eq
#print axioms Unification.MeasurementCentre.collisionCount_ge
#print axioms Unification.MeasurementCentre.collisionCount_pos_of_card_lt_card
#print axioms Unification.MeasurementCentre.uniform_split
#print axioms Unification.MeasurementCentre.shannonEntropy_eq_log_card_iff_uniform
#print axioms Unification.MeasurementCentre.eq_smul_one_of_commute_all
#print axioms Unification.MeasurementCentre.eq_smul_one_of_commute_all_isHermitian
#print axioms Unification.MeasurementCentre.eq_smul_one_of_unitary_invariant
#print axioms Unification.MeasurementCentre.unitary_invariant_eq_maximallyMixed
#print axioms Unification.MeasurementCentre.maximallyMixedState_entropy
#print axioms Unification.MeasurementCentre.maximallyMixedState_entropy_eq_exp
#print axioms Unification.MeasurementCentre.maximallyMixedState_entropy_strictMono
#print axioms Unification.MeasurementCentre.maximallyMixedState_one_pure
#print axioms Unification.MeasurementCentre.one_eq_zero_fin_zero
#print axioms Unification.MeasurementCentre.det_one_fin_zero
#print axioms Unification.MeasurementCentre.trace_fin_zero
#print axioms Unification.MeasurementCentre.not_exists_densityMatrix_fin_zero
#print axioms Unification.MeasurementCentre.returnProb_zero_dim
