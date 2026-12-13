import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Finite products of probability spaces

If `F` is measurable and changing coordinate `i` alone moves it by at most `cᵢ`, then
`P(|F − E F| ≥ k √S) ≤ 2 exp(−2k²)` for `S = Σ cᵢ² > 0` and `k ≥ 0`.

Here `E F` is the mean of the real-valued function `F` under the product measure.
If `S = 0`, the function is constant and the probability of any positive absolute deviation is zero.

**THEOREM**. For every real `t`, `∫ exp (t (F - ∫ F)) ≤ exp (t² Σ c i² / 8)`
(`mgf_le_of_bounded_differences`), so `F - ∫ F` is sub-Gaussian with variance proxy `Σ c i² / 4`
(`hasSubgaussianMGF_of_bounded_differences`). For `s ≥ 0`, the measure of `{F - ∫ F ≥ s}` is at
most `exp (-2 s² / Σ c i²)` (`mcdiarmid`) and the measure of `{|F - ∫ F| ≥ s}` is at most
`2 exp (-2 s² / Σ c i²)` (`mcdiarmid_abs`). The index set is any finite type with decidable
equality and the factors may differ. On the torus `(AddCircle (2π))ⁿ` with the product of Haar
probability measures these are `torus_mcdiarmid` and `torus_mcdiarmid_abs`.

The uncentered bound `integral_exp_le_aux` follows by induction on `n` for factors indexed
by `Fin n`. In the successor case, `MeasurableEquiv.piFinSuccAbove` splits off coordinate `0`
(`measurePreserving_piFinSuccAbove`) and Fubini (`integral_prod_symm`) puts that coordinate inside.
For each value `y` of the others, the section `a ↦ F (a, y)` takes values in
`[m, m + c 0]` with `m` its infimum, so Mathlib's Hoeffding lemma
(`hasSubgaussianMGF_of_mem_Icc`) bounds its centred exponential moment by `exp (t² c 0² / 8)`.
The partial integral `G y = ∫ F (a, y) da` again has bounded differences, with constants
`c ∘ succAbove 0`, and the induction hypothesis finishes. Any finite index type is reduced to
`Fin (card ι)` along `measurePreserving_piCongrLeft`. The tail bounds are Mathlib's Chernoff bound
for sub-Gaussian variables (`HasSubgaussianMGF.measure_ge_le`).

The proof applies a one-variable exponential-moment bound to each coordinate section, then
integrates over the remaining coordinates. The torus corollaries specialize the product
inequality to normalized circle Haar measures.
-/

namespace Unification.ProductMcDiarmid

open MeasureTheory ProbabilityTheory Real

universe u

noncomputable section

/-- **DEFINITION**. `F` has bounded differences `c`: changing coordinate `i` alone moves `F` by at
most `c i`. -/
def BoundedDifferences {ι : Type*} [DecidableEq ι] {Ω : ι → Type*} (F : (∀ i, Ω i) → ℝ)
    (c : ι → ℝ) : Prop :=
  ∀ x i y, |F x - F (Function.update x i y)| ≤ c i

/-- **THEOREM**. Bounded differences bound the total oscillation by `Σ c i`. -/
theorem abs_sub_le_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    {F : (∀ i, Ω i) → ℝ} {c : ι → ℝ} (hc : BoundedDifferences F c) (x z : ∀ i, Ω i) :
    |F x - F z| ≤ ∑ i, c i := by
  have key : ∀ s : Finset ι, |F x - F (s.piecewise z x)| ≤ ∑ i ∈ s, c i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.piecewise_insert, Finset.sum_insert hi]
      calc |F x - F (Function.update (s.piecewise z x) i (z i))|
          ≤ |F x - F (s.piecewise z x)|
            + |F (s.piecewise z x) - F (Function.update (s.piecewise z x) i (z i))| :=
            abs_sub_le _ _ _
        _ ≤ ∑ i ∈ s, c i + c i := add_le_add ih (hc _ _ _)
        _ = c i + ∑ i ∈ s, c i := add_comm _ _
  simpa using key Finset.univ

/-- **THEOREM**. A function with bounded differences on a finite product of nonempty types is
bounded. -/
theorem exists_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Nonempty (Ω i)] {F : (∀ i, Ω i) → ℝ} {c : ι → ℝ} (hc : BoundedDifferences F c) :
    ∃ C, ∀ x, |F x| ≤ C := by
  obtain ⟨z⟩ : Nonempty (∀ i, Ω i) := inferInstance
  refine ⟨|F z| + ∑ i, c i, fun x => ?_⟩
  have h1 := abs_sub_le_sum hc x z
  have h2 := abs_sub_abs_le_abs_sub (F x) (F z)
  linarith

/-- **DEFINITION**. The variance proxy `Σ c i² / 4` of McDiarmid's inequality. -/
def proxy {ι : Type*} [Fintype ι] (c : ι → ℝ) : NNReal :=
  ⟨(∑ i, c i ^ 2) / 4, by positivity⟩

/-- Coercing `proxy c` to `ℝ` unfolds its definition. -/
theorem coe_proxy {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    (proxy c : ℝ) = (∑ i, c i ^ 2) / 4 := rfl

/-- A bounded measurable real function is integrable for a finite measure. -/
private lemma integrable_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hC x)

/-- `exp (t * f)` is bounded when `f` is. -/
private lemma abs_exp_mul_le {f : ℝ} {C t : ℝ} (hf : |f| ≤ C) :
    |exp (t * f)| ≤ exp (|t| * C) := by
  rw [abs_of_pos (exp_pos _), exp_le_exp]
  calc t * f ≤ |t * f| := le_abs_self _
    _ = |t| * |f| := abs_mul _ _
    _ ≤ |t| * C := mul_le_mul_of_nonneg_left hf (abs_nonneg _)

/-- `exp (t * f)` is integrable for a bounded measurable `f` and a finite
measure. -/
private lemma integrable_exp_mul_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) (t : ℝ) :
    Integrable (fun x => exp (t * f x)) μ :=
  integrable_of_abs_le (by fun_prop) (fun x => abs_exp_mul_le (t := t) (hC x))

private theorem integral_exp_le_of_bounded_differences :
    ∀ (n : ℕ) {Ω : Fin n → Type u} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)] (F : (∀ i, Ω i) → ℝ)
    (c : Fin n → ℝ), Measurable F → BoundedDifferences F c →
    ∀ t : ℝ, ∫ x, exp (t * F x) ∂(Measure.pi μ) ≤
      exp (t * ∫ x, F x ∂(Measure.pi μ) + t ^ 2 * (∑ i, c i ^ 2) / 8) := by
  intro n
  induction n with
  | zero =>
    intro Ω _ μ _ F c _ _ t
    simp [integral_unique]
  | succ n ih =>
    intro Ω _ μ _ F c hF hc t
    have : ∀ i, Nonempty (Ω i) := fun i => nonempty_of_isProbabilityMeasure (μ i)
    obtain ⟨C, hC⟩ := exists_abs_le hc
    set e := MeasurableEquiv.piFinSuccAbove Ω 0 with he_def
    have hmp := (measurePreserving_piFinSuccAbove μ 0).symm e
    set ν := Measure.pi fun j : Fin n => μ (Fin.succAbove 0 j) with hν
    have he : ∀ a y, e.symm (a, y) = Fin.insertNth 0 a y := fun a y => rfl
    -- the function on the product, and its partial integral over coordinate `0`
    set g : Ω 0 × (∀ j : Fin n, Ω (Fin.succAbove 0 j)) → ℝ := fun p => F (e.symm p) with hg_def
    have hg : Measurable g := hF.comp e.symm.measurable
    have hgC : ∀ p, |g p| ≤ C := fun p => hC _
    set G : (∀ j : Fin n, Ω (Fin.succAbove 0 j)) → ℝ := fun y => ∫ a, g (a, y) ∂(μ 0)
      with hG_def
    have hGm : Measurable G := (hg.stronglyMeasurable.integral_prod_left').measurable
    have hga : ∀ y, Measurable fun a => g (a, y) := fun y => hg.comp measurable_prodMk_right
    have hgi : ∀ y, Integrable (fun a => g (a, y)) (μ 0) :=
      fun y => integrable_of_abs_le (hga y) (fun a => hgC _)
    have hGC : ∀ y, |G y| ≤ C := by
      intro y
      have := norm_integral_le_of_norm_le_const (μ := μ 0) (f := fun a => g (a, y)) (C := C)
        (ae_of_all _ fun a => by simpa [Real.norm_eq_abs] using hgC (a, y))
      exact (by simpa [Real.norm_eq_abs] using this : |∫ a, g (a, y) ∂(μ 0)| ≤ C)
    have hGc : BoundedDifferences G (fun j => c (Fin.succAbove 0 j)) := by
      intro y j z
      have hsub : G y - G (Function.update y j z) =
          ∫ a, (g (a, y) - g (a, Function.update y j z)) ∂(μ 0) :=
        (integral_sub (hgi _) (hgi _)).symm
      rw [hsub]
      have := norm_integral_le_of_norm_le_const (μ := μ 0)
        (f := fun a => g (a, y) - g (a, Function.update y j z)) (C := c (Fin.succAbove 0 j))
        (ae_of_all _ fun a => by
          rw [Real.norm_eq_abs]
          simp only [hg_def, he, Fin.insertNth_update]
          exact hc _ _ _)
      simpa [Real.norm_eq_abs] using this
    -- Hoeffding's lemma in coordinate `0`, for each fixed value of the others
    have hinner : ∀ y, ∫ a, exp (t * g (a, y)) ∂(μ 0) ≤
        exp (t * G y + t ^ 2 * c 0 ^ 2 / 8) := by
      intro y
      have hbdd : BddBelow (Set.range fun a => g (a, y)) :=
        ⟨-C, by rintro _ ⟨a, rfl⟩; exact (abs_le.1 (hgC (a, y))).1⟩
      set m := ⨅ a, g (a, y) with hm
      have hmem : ∀ a, g (a, y) ∈ Set.Icc m (m + c 0) := by
        intro a
        have : Nonempty (Ω 0) := ⟨a⟩
        refine ⟨ciInf_le hbdd a, ?_⟩
        have : g (a, y) - c 0 ≤ m := by
          refine le_ciInf fun a' => ?_
          have h1 := hc (e.symm (a, y)) 0 a'
          have h2 : Function.update (e.symm (a, y)) 0 a' = e.symm (a', y) := by
            rw [he, he, Fin.update_insertNth]
          rw [h2] at h1
          have := (abs_le.1 h1).2
          simp only [hg_def]
          linarith
        linarith
      have hc0 : 0 ≤ c 0 := by
        obtain ⟨a⟩ := nonempty_of_isProbabilityMeasure (μ 0)
        exact le_trans (abs_nonneg _) (hc (e.symm (a, y)) 0 a)
      have hH := hasSubgaussianMGF_of_mem_Icc (μ := μ 0) (hga y).aemeasurable
        (ae_of_all _ hmem)
      have hmgf := hH.mgf_le t
      have hcoe : (((‖m + c 0 - m‖₊ / 2) ^ 2 : NNReal) : ℝ) = c 0 ^ 2 / 4 := by
        rw [add_sub_cancel_left]
        push_cast
        rw [Real.norm_eq_abs, div_pow, sq_abs]
        norm_num
      rw [hcoe] at hmgf
      simp only [mgf] at hmgf
      have hsplit : (fun a => exp (t * g (a, y))) =
          fun a => exp (t * G y) * exp (t * (g (a, y) - ∫ a, g (a, y) ∂(μ 0))) := by
        funext a
        rw [← exp_add]
        congr 1
        simp only [hG_def]
        ring
      rw [hsplit, integral_const_mul]
      calc exp (t * G y) * ∫ a, exp (t * (g (a, y) - ∫ a, g (a, y) ∂(μ 0))) ∂(μ 0)
          ≤ exp (t * G y) * exp (c 0 ^ 2 / 4 * t ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hmgf (exp_pos _).le
        _ = exp (t * G y + t ^ 2 * c 0 ^ 2 / 8) := by
            rw [← exp_add]
            congr 1
            ring
    -- integrability on the product
    have hexpg_int : Integrable (fun p => exp (t * g p))
        ((μ 0).prod ν) := integrable_exp_mul_of_abs_le hg hgC t
    have hg_int : Integrable g ((μ 0).prod ν) := integrable_of_abs_le hg hgC
    -- transfer the integrals to the product `Ω 0 × Π j, Ω (succAbove 0 j)`
    have hFint : ∫ x, F x ∂(Measure.pi μ) = ∫ y, G y ∂ν := by
      rw [← hmp.integral_comp' F]
      exact integral_prod_symm g hg_int
    have hexpint : ∫ x, exp (t * F x) ∂(Measure.pi μ) =
        ∫ y, ∫ a, exp (t * g (a, y)) ∂(μ 0) ∂ν := by
      rw [← hmp.integral_comp' (fun x => exp (t * F x))]
      exact integral_prod_symm (fun p => exp (t * g p)) hexpg_int
    have hIH := ih (fun j => μ (Fin.succAbove 0 j)) G (fun j => c (Fin.succAbove 0 j)) hGm hGc t
    have hsum : ∑ i, c i ^ 2 = c 0 ^ 2 + ∑ j : Fin n, c (Fin.succAbove 0 j) ^ 2 :=
      Fin.sum_univ_succAbove (fun i => c i ^ 2) 0
    rw [hexpint, hFint, hsum]
    calc ∫ y, ∫ a, exp (t * g (a, y)) ∂(μ 0) ∂ν
        ≤ ∫ y, exp (t ^ 2 * c 0 ^ 2 / 8) * exp (t * G y) ∂ν := by
          refine integral_mono hexpg_int.integral_prod_right ?_ fun y => ?_
          · exact (integrable_exp_mul_of_abs_le hGm hGC t).const_mul _
          · simp only
            rw [← exp_add]
            exact (hinner y).trans_eq (by congr 1; ring)
      _ = exp (t ^ 2 * c 0 ^ 2 / 8) * ∫ y, exp (t * G y) ∂ν := integral_const_mul _ _
      _ ≤ exp (t ^ 2 * c 0 ^ 2 / 8) *
            exp (t * ∫ y, G y ∂ν + t ^ 2 * (∑ j : Fin n, c (Fin.succAbove 0 j) ^ 2) / 8) :=
          mul_le_mul_of_nonneg_left hIH (exp_pos _).le
      _ = _ := by
          rw [← exp_add]
          congr 1
          ring

/-- On a product of probability spaces indexed by `Fin n`, let `F` be bounded and measurable,
with bounded differences `c`. Then `∫ exp (t F) ≤ exp (t ∫ F + t² Σ c i² / 8)` for every real `t`. -/
theorem integral_exp_le_aux : ∀ (n : ℕ) {Ω : Fin n → Type u} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)] (F : (∀ i, Ω i) → ℝ)
    (c : Fin n → ℝ), Measurable F → (∃ C, ∀ x, |F x| ≤ C) → BoundedDifferences F c →
    ∀ t : ℝ, ∫ x, exp (t * F x) ∂(Measure.pi μ) ≤
      exp (t * ∫ x, F x ∂(Measure.pi μ) + t ^ 2 * (∑ i, c i ^ 2) / 8) := by
  intro n Ω _ μ _ F c hF _ hc t
  exact integral_exp_le_of_bounded_differences n μ F c hF hc t

section FinIndex

variable {n : ℕ} {Ω : Fin n → Type u} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {F : (∀ i, Ω i) → ℝ} {c : Fin n → ℝ}

/-- Let `F` be measurable with bounded differences `c` on a product of probability spaces
indexed by `Fin n`. Then `∫ exp (t (F - ∫ F)) ≤ exp (t² Σ c i² / 8)` for every real `t`. -/
theorem mgf_le_of_bounded_differences_fin (hF : Measurable F) (hc : BoundedDifferences F c)
    (t : ℝ) :
    ∫ x, exp (t * (F x - ∫ x, F x ∂(Measure.pi μ))) ∂(Measure.pi μ) ≤
      exp (t ^ 2 * (∑ i, c i ^ 2) / 8) := by
  have h := integral_exp_le_of_bounded_differences n μ F c hF hc t
  set m := ∫ x, F x ∂(Measure.pi μ)
  have hsplit : (fun x => exp (t * (F x - m))) = fun x => exp (-(t * m)) * exp (t * F x) := by
    funext x
    rw [← exp_add]
    congr 1
    ring
  rw [hsplit, integral_const_mul]
  calc exp (-(t * m)) * ∫ x, exp (t * F x) ∂(Measure.pi μ)
      ≤ exp (-(t * m)) * exp (t * m + t ^ 2 * (∑ i, c i ^ 2) / 8) :=
        mul_le_mul_of_nonneg_left h (exp_pos _).le
    _ = exp (t ^ 2 * (∑ i, c i ^ 2) / 8) := by
        rw [← exp_add]
        congr 1
        ring

end FinIndex

/-- **THEOREM**. Relabelling the factors along an equivalence `e` keeps bounded differences,
with constants `c ∘ e`. -/
theorem boundedDifferences_piCongrLeft {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι']
    {Ω : ι → Type*} (e : ι' ≃ ι) {F : (∀ i, Ω i) → ℝ} {c : ι → ℝ}
    (hc : BoundedDifferences F c) :
    BoundedDifferences (fun x => F (Equiv.piCongrLeft Ω e x)) (fun k => c (e k)) := by
  intro x k y
  have key : Equiv.piCongrLeft Ω e (Function.update x k y) =
      Function.update (Equiv.piCongrLeft Ω e x) (e k)
        (Equiv.piCongrLeft Ω e (Function.update x k y) (e k)) := by
    funext b
    obtain ⟨a, rfl⟩ := e.surjective b
    by_cases h : a = k
    · subst h
      simp
    · rw [Function.update_of_ne (e.injective.ne h), Equiv.piCongrLeft_apply_apply,
        Equiv.piCongrLeft_apply_apply, Function.update_of_ne h]
  simp only
  rw [key]
  exact hc _ _ _

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type u} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {F : (∀ i, Ω i) → ℝ} {c : ι → ℝ}

/-- **THEOREM**. Bounded-differences exponential-moment bound (McDiarmid's lemma) on any finite
product of probability spaces: for every real `t`, `∫ exp (t (F - ∫ F)) ≤ exp (t² Σ c i² / 8)`
for the product measure `Measure.pi μ`. -/
theorem mgf_le_of_bounded_differences (hF : Measurable F) (hc : BoundedDifferences F c)
    (t : ℝ) :
    ∫ x, exp (t * (F x - ∫ x, F x ∂(Measure.pi μ))) ∂(Measure.pi μ) ≤
      exp (t ^ 2 * (∑ i, c i ^ 2) / 8) := by
  set e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hmp := measurePreserving_piCongrLeft μ e
  have h := mgf_le_of_bounded_differences_fin (Ω := fun k => Ω (e k)) (μ := fun k => μ (e k))
    (F := fun x => F (MeasurableEquiv.piCongrLeft Ω e x)) (c := fun k => c (e k))
    (hF.comp (MeasurableEquiv.measurable _))
    (boundedDifferences_piCongrLeft (Ω := Ω) e hc) t
  have hint : ∫ x, F (MeasurableEquiv.piCongrLeft Ω e x) ∂(Measure.pi fun k => μ (e k)) =
      ∫ x, F x ∂(Measure.pi μ) := hmp.integral_comp' F
  have hsum : ∑ k, c (e k) ^ 2 = ∑ i, c i ^ 2 := e.sum_comp (fun i => c i ^ 2)
  rw [hint, hsum] at h
  exact (hmp.integral_comp'
    (fun y => exp (t * (F y - ∫ x, F x ∂(Measure.pi μ))))).symm.trans_le h

/-- **THEOREM**. `F - ∫ F` is sub-Gaussian with variance proxy `Σ c i² / 4`. -/
theorem hasSubgaussianMGF_of_bounded_differences (hF : Measurable F)
    (hc : BoundedDifferences F c) :
    HasSubgaussianMGF (fun x => F x - ∫ x, F x ∂(Measure.pi μ))
      (proxy c) (Measure.pi μ) where
  integrable_exp_mul t := by
    have : ∀ i, Nonempty (Ω i) := fun i => nonempty_of_isProbabilityMeasure (μ i)
    obtain ⟨C, hC⟩ := exists_abs_le hc
    refine integrable_exp_mul_of_abs_le (C := C + |∫ x, F x ∂(Measure.pi μ)|) (by fun_prop)
      (fun x => ?_) t
    exact (abs_sub _ _).trans (add_le_add (hC x) le_rfl)
  mgf_le t := by
    have h := mgf_le_of_bounded_differences (μ := μ) hF hc t
    simp only [mgf, coe_proxy]
    convert h using 2
    ring

/-- **THEOREM**. **McDiarmid's inequality** on a product of probability spaces: for `s ≥ 0`,
`P (F - ∫ F ≥ s) ≤ exp (-2 s² / Σ c i²)`. -/
theorem mcdiarmid (hF : Measurable F) (hc : BoundedDifferences F c) {s : ℝ} (hs : 0 ≤ s) :
    (Measure.pi μ).real {x | s ≤ F x - ∫ x, F x ∂(Measure.pi μ)} ≤
      exp (-2 * s ^ 2 / ∑ i, c i ^ 2) := by
  have h := (hasSubgaussianMGF_of_bounded_differences (μ := μ) hF hc).measure_ge_le hs
  refine h.trans_eq ?_
  congr 1
  rw [coe_proxy]
  ring

/-- **THEOREM**. Two-sided **McDiarmid's inequality**: for `s ≥ 0`,
`P (|F - ∫ F| ≥ s) ≤ 2 exp (-2 s² / Σ c i²)`. -/
theorem mcdiarmid_abs (hF : Measurable F) (hc : BoundedDifferences F c) {s : ℝ} (hs : 0 ≤ s) :
    (Measure.pi μ).real {x | s ≤ |F x - ∫ x, F x ∂(Measure.pi μ)|} ≤
      2 * exp (-2 * s ^ 2 / ∑ i, c i ^ 2) := by
  set m := ∫ x, F x ∂(Measure.pi μ)
  have hH := hasSubgaussianMGF_of_bounded_differences (μ := μ) hF hc
  have h1 := hH.measure_ge_le hs
  have h2 := hH.neg.measure_ge_le hs
  have hset : {x | s ≤ |F x - m|} =
      {x | s ≤ F x - m} ∪ {x | s ≤ (-fun x => F x - m) x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.neg_apply]
    rw [le_abs']
    constructor
    · rintro (h | h)
      · right; linarith
      · left; exact h
    · rintro (h | h)
      · right; exact h
      · left; linarith
  have hexp : exp (-s ^ 2 / (2 * (proxy c : ℝ))) = exp (-2 * s ^ 2 / ∑ i, c i ^ 2) := by
    congr 1
    rw [coe_proxy]
    ring
  rw [hset]
  calc (Measure.pi μ).real ({x | s ≤ F x - m} ∪ {x | s ≤ (-fun x => F x - m) x})
      ≤ (Measure.pi μ).real {x | s ≤ F x - m} +
          (Measure.pi μ).real {x | s ≤ (-fun x => F x - m) x} := measureReal_union_le _ _
    _ ≤ exp (-2 * s ^ 2 / ∑ i, c i ^ 2) + exp (-2 * s ^ 2 / ∑ i, c i ^ 2) := by
        rw [← hexp]; exact add_le_add h1 h2
    _ = 2 * exp (-2 * s ^ 2 / ∑ i, c i ^ 2) := by ring

/-- If the sum of squared coordinate bounds is zero, every positive absolute deviation
from the product mean has probability zero. -/
theorem measure_abs_deviation_eq_zero_of_sum_sq_eq_zero (hc : BoundedDifferences F c)
    (hzero : (∑ i, c i ^ 2) = 0) {s : ℝ} (hs : 0 < s) :
    (Measure.pi μ).real {x | s ≤ |F x - ∫ y, F y ∂(Measure.pi μ)|} = 0 := by
  have hcz (i : ι) : c i = 0 := by
    have hle := Finset.single_le_sum (f := fun j => c j ^ 2)
      (fun j _ => sq_nonneg (c j)) (Finset.mem_univ i)
    rw [hzero] at hle
    nlinarith
  obtain ⟨z⟩ := nonempty_of_isProbabilityMeasure (Measure.pi μ)
  have hconst : F = fun _ => F z := by
    funext x
    have h := abs_sub_le_sum hc x z
    simpa [hcz, sub_eq_zero] using h
  conv_lhs => rw [hconst]
  simp [hs.not_ge]

end General

section Torus

/-- The circle `AddCircle (2π)` has positive period. -/
local instance instTwoPiPos : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-- **THEOREM**. McDiarmid's inequality on the torus `(AddCircle (2π))ⁿ` with the product of the
Haar probability measures: for measurable `F` with bounded differences `c` and `s ≥ 0`,
`P (F - ∫ F ≥ s) ≤ exp (-2 s² / Σ c i²)`. -/
theorem torus_mcdiarmid {n : ℕ} {F : (Fin n → AddCircle (2 * π)) → ℝ} {c : Fin n → ℝ}
    (hF : Measurable F) (hc : BoundedDifferences F c) {s : ℝ} (hs : 0 ≤ s) :
    (Measure.pi fun _ : Fin n => (AddCircle.haarAddCircle : Measure (AddCircle (2 * π)))).real
        {x | s ≤ F x - ∫ x, F x ∂(Measure.pi fun _ : Fin n => AddCircle.haarAddCircle)} ≤
      exp (-2 * s ^ 2 / ∑ i, c i ^ 2) :=
  mcdiarmid (Ω := fun _ => AddCircle (2 * π)) hF hc hs

/-- On the product of `n` circles of period `2π`, let `F` be measurable with bounded differences
`c`. For `s ≥ 0`, the product Haar probability of `|F − ∫F| ≥ s` is at most
`2 exp (−2 s² / Σ cᵢ²)`. -/
theorem torus_mcdiarmid_abs {n : ℕ} {F : (Fin n → AddCircle (2 * π)) → ℝ} {c : Fin n → ℝ}
    (hF : Measurable F) (hc : BoundedDifferences F c) {s : ℝ} (hs : 0 ≤ s) :
    (Measure.pi fun _ : Fin n => (AddCircle.haarAddCircle : Measure (AddCircle (2 * π)))).real
        {x | s ≤ |F x - ∫ x, F x ∂(Measure.pi fun _ : Fin n => AddCircle.haarAddCircle)|} ≤
      2 * exp (-2 * s ^ 2 / ∑ i, c i ^ 2) :=
  mcdiarmid_abs (Ω := fun _ => AddCircle (2 * π)) hF hc hs

end Torus

end

end Unification.ProductMcDiarmid

#print axioms Unification.ProductMcDiarmid.abs_sub_le_sum
#print axioms Unification.ProductMcDiarmid.exists_abs_le
#print axioms Unification.ProductMcDiarmid.coe_proxy
#print axioms Unification.ProductMcDiarmid.integral_exp_le_of_bounded_differences
#print axioms Unification.ProductMcDiarmid.integral_exp_le_aux
#print axioms Unification.ProductMcDiarmid.mgf_le_of_bounded_differences_fin
#print axioms Unification.ProductMcDiarmid.boundedDifferences_piCongrLeft
#print axioms Unification.ProductMcDiarmid.mgf_le_of_bounded_differences
#print axioms Unification.ProductMcDiarmid.hasSubgaussianMGF_of_bounded_differences
#print axioms Unification.ProductMcDiarmid.mcdiarmid
#print axioms Unification.ProductMcDiarmid.mcdiarmid_abs
#print axioms Unification.ProductMcDiarmid.measure_abs_deviation_eq_zero_of_sum_sq_eq_zero
#print axioms Unification.ProductMcDiarmid.torus_mcdiarmid
#print axioms Unification.ProductMcDiarmid.torus_mcdiarmid_abs

/-!
## Report

`mgf_le_of_bounded_differences` and `hasSubgaussianMGF_of_bounded_differences` give the
centered exponential-moment bound on the finite product. `mcdiarmid` and `mcdiarmid_abs`
give its one- and two-sided tails. The torus specializations use `AddCircle.haarAddCircle`,
which has total mass one.

At zero proxy, Lean's division convention gives upper bounds of one and two in the two tail
inequalities. `measure_abs_deviation_eq_zero_of_sum_sq_eq_zero` gives the exact probability
for every positive threshold.
-/
