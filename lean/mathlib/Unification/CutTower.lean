import Mathlib.Analysis.Complex.Order
import Unification.MeasurementAsErasure

open Unification.MeasurementAsErasure

/-!
# Cut tower

The tower preserves an entry when all labels agree and zeros it otherwise.
If any cut separates two indices, `g ∘ cutTower bs` has no left inverse for any `g`.

The tower folds `pinchDensity` over a list of measurement cuts. Every diagonal
`blockDist` survives.

## Status

- `cutTower` is **DEFINITION**: the fold of `pinchDensity` along a list of labellings.
- `cutTower_apply` is **PROVED**: `(cutTower bs ρ).mat i j` equals `ρ.mat i j` when every
  `b ∈ bs` has `b i = b j`, and equals `0` otherwise.
- `cutTower_blockDist` is **PROVED**: for every labelling `q`,
  `blockDist q (cutTower bs ρ) = blockDist q ρ`. The diagonal is fixed, so every label
  distribution survives, including labellings that do not occur in `bs`.
- `cutTower_injective_iff` is **PROVED**: `cutTower bs` is injective if and only if every
  labelling in `bs` is constant.
- `downstream_no_leftInverse` is **PROVED**: if `b ∈ bs` separates indices `i` and `j`, then
  for every downstream `g` the composite `g ∘ cutTower bs` has no left inverse. The witness is
  the pure equal superposition on that pair and `pinchDensity b` of that state: two distinct
  `DensityMatrix` values with one tower output.
- `downstream_not_injective` is **PROVED**: the same separation hypothesis implies
  `g ∘ cutTower bs` is not injective.

## What would be vacuous

Banning every direct function from a dimension state to a later output does not state an
obstruction. `cutTower` is a function, and so is `g ∘ cutTower`. The obstruction is recovery:
a left inverse of that composite would rebuild the upstream `DensityMatrix` from the
downstream value.

Nested pinches do not pile up independent losses. `cutTower_apply` is one pinch, onto the
common refinement: the tower returns the original entry when all labels agree and zero
otherwise. That common refinement is the finest partition the list determines. A further pinch
by a coarser labelling changes nothing, and folding the same list again changes nothing.

Upward steps of `liftTower` are not where this loss sits. Stage `n + 1` is the supremum of
stage `n` with an increment, so stage `n` includes into stage `n + 1`. A submodule inclusion
is injective. Adjoining a coordinate does not destroy coherence. Coherence is lost when a cut
in the tower separates a pair and `pinchDensity` sets the corresponding off-diagonal entries
to zero.

## Why this is the form of "no single derivation" that the tower supports

These theorems concern only the measurement cut. After a nontrivial cut, no function of the
pinched state recovers the upstream coherence. A downstream quantity can be determined exactly
even when the upstream state cannot be recovered: `cutTower_blockDist` leaves every label
distribution unchanged. They do not quantify over laws, codes, or games, and they supply no
transport across any later joint.
-/

namespace Unification.CutTower

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

open scoped BigOperators ComplexOrder

noncomputable section

/-- **DEFINITION:** fold `pinchDensity` along the list `bs`, starting from `ρ`. -/
def cutTower (bs : List (ι → β)) (ρ : DensityMatrix ι) : DensityMatrix ι :=
  bs.foldl (fun s b => pinchDensity b s) ρ

/-- **PROVED:** the tower returns the original entry when all labels agree and zero otherwise. -/
theorem cutTower_apply (bs : List (ι → β)) (ρ : DensityMatrix ι) (i j : ι) :
    (cutTower bs ρ).mat i j =
      if ∀ b ∈ bs, b i = b j then ρ.mat i j else 0 := by
  induction bs generalizing ρ with
  | nil =>
    simp [cutTower]
  | cons b bs ih =>
    have hfold : cutTower (b :: bs) ρ = cutTower bs (pinchDensity b ρ) := by
      simp [cutTower]
    rw [hfold, ih, pinchDensity_mat, pinch_apply]
    have hiff :
        (∀ c ∈ b :: bs, c i = c j) ↔ (b i = b j ∧ ∀ c ∈ bs, c i = c j) := by
      constructor
      · intro hall
        exact ⟨hall b List.mem_cons_self, fun c hc => hall c (List.mem_cons_of_mem b hc)⟩
      · intro ⟨hb, htail⟩ c hc
        obtain rfl | hc := List.mem_cons.mp hc
        · exact hb
        · exact htail c hc
    by_cases hall : ∀ c ∈ b :: bs, c i = c j
    · rw [ite_eq_left hall]
      obtain ⟨hb, htail⟩ := hiff.mp hall
      rw [ite_eq_left htail, ite_eq_left hb]
    · rw [ite_eq_right hall]
      rw [hiff] at hall
      by_cases htail : ∀ c ∈ bs, c i = c j
      · have hbne : b i ≠ b j := by
          intro hb
          exact hall ⟨hb, htail⟩
        rw [ite_eq_left htail, ite_eq_right hbne]
      · rw [ite_eq_right htail]

/-- **PROVED:** every label distribution is read from the diagonal, which the tower fixes. -/
theorem cutTower_blockDist {γ : Type*} [Fintype γ] [DecidableEq γ]
    (bs : List (ι → β)) (q : ι → γ) (ρ : DensityMatrix ι) :
    blockDist q (cutTower bs ρ) = blockDist q ρ := by
  ext c
  simp only [blockDist_prob]
  rw [trace_blockProj_mul, trace_blockProj_mul]
  apply congrArg Complex.re
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cutTower_apply, ite_eq_left (fun _ _ => rfl)]

private def pairAmplitude : ℂ := ((Real.sqrt 2)⁻¹ : ℂ)

private lemma pairAmplitude_norm_sq : ‖pairAmplitude‖ ^ 2 = (1 / 2 : ℝ) := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  simp only [pairAmplitude, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2,
    inv_pow, Real.sq_sqrt two_pos.le, one_div]

/-- Equal superposition amplitude on the pair `{i, j}`, and `0` elsewhere. -/
private def pairVector (i j : ι) : ι → ℂ :=
  fun k => if k = i ∨ k = j then pairAmplitude else 0

private lemma pairVector_norm_sq {i j : ι} (hij : i ≠ j) :
    ∑ k : ι, ‖pairVector i j k‖ ^ 2 = 1 := by
  have hsplit : ∑ k : ι, ‖pairVector i j k‖ ^ 2 =
      ‖pairVector i j i‖ ^ 2 + ‖pairVector i j j‖ ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    rw [← Finset.add_sum_erase (Finset.univ.erase i) _
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, ‖pairVector i j k‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk1 : k ≠ j := (Finset.mem_erase.mp hk).1
      have hk2 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hdis : ¬ (k = i ∨ k = j) := by
        intro h
        cases h with
        | inl h => exact hk2 h
        | inr h => exact hk1 h
      simp [pairVector, hdis]
    rw [hrest, add_zero]
  have hi : ‖pairVector i j i‖ ^ 2 = 1 / 2 := by
    have : pairVector i j i = pairAmplitude := by simp [pairVector]
    rw [this, pairAmplitude_norm_sq]
  have hj : ‖pairVector i j j‖ ^ 2 = 1 / 2 := by
    have : pairVector i j j = pairAmplitude := by simp [pairVector]
    rw [this, pairAmplitude_norm_sq]
  rw [hsplit, hi, hj]
  norm_num

/-- Pure equal superposition on a separated pair, as a density matrix. -/
private def pairDensity {i j : ι} (hij : i ≠ j) : DensityMatrix ι where
  mat := Matrix.vecMulVec (pairVector i j) (star (pairVector i j))
  posSemidef := Matrix.posSemidef_vecMulVec_self_star (pairVector i j)
  trace_eq_one := by
    simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply]
    have hterm : ∀ k : ι,
        pairVector i j k * star (pairVector i j k) =
          ((‖pairVector i j k‖ ^ 2 : ℝ) : ℂ) := fun k => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hterm, ← Complex.ofReal_sum, pairVector_norm_sq hij, Complex.ofReal_one]

private lemma pairDensity_off {i j : ι} (hij : i ≠ j) :
    (pairDensity hij).mat i j = ((1 / 2 : ℝ) : ℂ) := by
  simp only [pairDensity, Matrix.vecMulVec_apply, Pi.star_apply]
  have hi : pairVector i j i = pairAmplitude := by simp [pairVector]
  have hj : pairVector i j j = pairAmplitude := by simp [pairVector]
  rw [hi, hj]
  have hmul : pairAmplitude * star pairAmplitude = ((‖pairAmplitude‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hmul, pairAmplitude_norm_sq]

/-- Existence of two distinct `DensityMatrix` values with one `cutTower bs` output. The proof
chooses the pure equal superposition on that pair and `pinchDensity b` of that state. -/
private lemma exists_separated_witness (bs : List (ι → β)) {b : ι → β} (hb : b ∈ bs)
    {i j : ι} (hij : b i ≠ b j) :
    ∃ ρ : DensityMatrix ι,
      ρ ≠ pinchDensity b ρ ∧ cutTower bs ρ = cutTower bs (pinchDensity b ρ) := by
  have hne_ij : i ≠ j := by
    rintro rfl
    exact hij rfl
  let ρ : DensityMatrix ι := pairDensity hne_ij
  refine ⟨ρ, ?_, ?_⟩
  · intro heq
    have hentry : ρ.mat i j = (pinchDensity b ρ).mat i j := congrArg (fun σ => σ.mat i j) heq
    rw [pairDensity_off hne_ij, pinchDensity_mat, pinch_apply, ite_eq_right hij] at hentry
    have hhalf : ((1 / 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by norm_num : (1 / 2 : ℝ) ≠ 0)
    exact hhalf hentry
  · apply DensityMatrix.ext
    ext x y
    rw [cutTower_apply, cutTower_apply, pinchDensity_mat, pinch_apply]
    by_cases hall : ∀ c ∈ bs, c x = c y
    · have hbxy : b x = b y := hall b hb
      rw [ite_eq_left hall, ite_eq_left hall, ite_eq_left hbxy]
    · rw [ite_eq_right hall, ite_eq_right hall]

/-- **PROVED:** `cutTower bs` is injective iff no cut in the list separates any pair. -/
theorem cutTower_injective_iff (bs : List (ι → β)) :
    Function.Injective (cutTower bs) ↔ ∀ b ∈ bs, ∀ i j, b i = b j := by
  constructor
  · intro hinj b hb i j
    by_contra hij
    obtain ⟨ρ, hne, hsame⟩ := exists_separated_witness bs hb hij
    exact hne (hinj hsame)
  · intro hconst ρ₁ ρ₂ hEq
    apply DensityMatrix.ext
    ext x y
    have h₁ : (cutTower bs ρ₁).mat x y = ρ₁.mat x y := by
      rw [cutTower_apply, ite_eq_left (fun b hb => hconst b hb x y)]
    have h₂ : (cutTower bs ρ₂).mat x y = ρ₂.mat x y := by
      rw [cutTower_apply, ite_eq_left (fun b hb => hconst b hb x y)]
    rw [← h₁, ← h₂]
    exact congrArg (fun σ => σ.mat x y) hEq

/-- **PROVED:** if a cut separates two indices, `g ∘ cutTower bs` has no left inverse for any `g`. -/
theorem downstream_no_leftInverse (bs : List (ι → β)) {L : Type*}
    (g : DensityMatrix ι → L) {b : ι → β} (hb : b ∈ bs)
    {i j : ι} (hij : b i ≠ b j) :
    ¬ ∃ r : L → DensityMatrix ι, Function.LeftInverse r (g ∘ cutTower bs) := by
  intro ⟨r, hr⟩
  obtain ⟨ρ, hne, hsame⟩ := exists_separated_witness bs hb hij
  apply hne
  have hsame_g : g (cutTower bs ρ) = g (cutTower bs (pinchDensity b ρ)) := congrArg g hsame
  calc
    ρ = r (g (cutTower bs ρ)) := (hr ρ).symm
    _ = r (g (cutTower bs (pinchDensity b ρ))) := congrArg r hsame_g
    _ = pinchDensity b ρ := hr (pinchDensity b ρ)

/-- **PROVED:** a separating cut makes every downstream composite fail to be injective. -/
theorem downstream_not_injective (bs : List (ι → β)) {L : Type*}
    (g : DensityMatrix ι → L) {b : ι → β} (hb : b ∈ bs)
    {i j : ι} (hij : b i ≠ b j) :
    ¬ Function.Injective (g ∘ cutTower bs) := by
  intro hinj
  have hcut : Function.Injective (cutTower bs) := Function.Injective.of_comp hinj
  have hconst : ∀ i j, b i = b j := (cutTower_injective_iff bs).mp hcut b hb
  exact hij (hconst i j)

end

end Unification.CutTower
