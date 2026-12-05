import Unification.Quantum.States
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Topology.Instances.RealVectorSpace

/-! Busch's finite-dimensional effect theorem. The probability is defined only on the order
interval between zero and the identity. Its range supplies nonnegativity. Finite additivity,
including for noncommuting effects, and normalization are the operational assumptions. -/

namespace Unification.Quantum

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology NNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ

/-- The effects of the given finite-dimensional complex Hilbert space, in Löwner order. -/
noncomputable abbrev Effect (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  Set.Icc (0 : Matrix ι ι ℂ) 1

/-- Busch's effect probability (2003). Additivity applies whenever the sum is an effect. -/
structure EffectProbability (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Busch's probability assignment, with nonnegative real values. -/
  prob : Effect ι → ℝ≥0
  /-- Busch's effect-additivity assumption for an admissible pair. -/
  additive : ∀ (A B : Effect ι) (h : A.val + B.val ≤ 1),
    prob ⟨A.val + B.val, add_nonneg A.2.1 B.2.1, h⟩ = prob A + prob B
  /-- Busch's normalization for the certain outcome. -/
  normalized : prob ⟨1, zero_le_one, le_rfl⟩ = 1

namespace EffectProbability

variable (μ : EffectProbability ι)

/-- Totalize by zero for computations. All applications to data below prove effect bounds. -/
private noncomputable def raw (A : M) : ℝ := by
  classical
  exact if h : A ∈ Set.Icc 0 1 then (μ.prob ⟨A, h⟩ : ℝ) else 0

private theorem raw_add {A B : M} (ha : 0 ≤ A) (hb : 0 ≤ B) (hs : A + B ≤ 1) :
    μ.raw (A + B) = μ.raw A + μ.raw B := by
  have ea : A ∈ Set.Icc 0 1 := ⟨ha, (le_add_of_nonneg_right hb).trans hs⟩
  have eb : B ∈ Set.Icc 0 1 := ⟨hb, (le_add_of_nonneg_left ha).trans hs⟩
  have es : A + B ∈ Set.Icc 0 1 := ⟨add_nonneg ha hb, hs⟩
  simpa [raw, ea, eb, es] using congrArg NNReal.toReal (μ.additive ⟨A, ea⟩ ⟨B, eb⟩ hs)

private theorem raw_nsmul (A : M) (ha : 0 ≤ A) (k : ℕ) (hk : k • A ≤ 1) :
    μ.raw (k • A) = k * μ.raw A := by
  induction k with
  | zero =>
    have h := μ.raw_add (A := 0) (B := 0) le_rfl le_rfl (by simp)
    simpa using (show μ.raw 0 = 0 by simpa using h)
  | succ k ih =>
    have hle : k • A ≤ k.succ • A := nsmul_le_nsmul_left ha (Nat.le_succ _)
    have h := μ.raw_add (nsmul_nonneg ha k) ha (by simpa only [succ_nsmul] using hk)
    rw [succ_nsmul, h, ih (hle.trans hk), Nat.cast_succ, add_mul, one_mul]

private noncomputable def cut (k : ℕ) (A : M) : M := (k : ℝ)⁻¹ • A

omit [Fintype ι] [DecidableEq ι] in
private theorem restore_cut (k : ℕ) (hk : 0 < k) (A : M) :
    k • cut k A = A := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, cut, smul_smul, mul_inv_cancel₀, one_smul]
  exact_mod_cast hk.ne'

private theorem cut_nonneg (k : ℕ) {A : M} (ha : 0 ≤ A) : 0 ≤ cut k A :=
  smul_nonneg (by positivity) ha

/-- Integer rescalings give the same value on overlapping copies of the effect interval. -/
private theorem rescale_eq {A : M} (ha : 0 ≤ A) {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (ek : cut k A ≤ 1) (em : cut m A ≤ 1) :
    k * μ.raw (cut k A) = m * μ.raw (cut m A) := by
  have comm : cut k (cut m A) = cut m (cut k A) := smul_comm _ _ _
  have h₁ := μ.raw_nsmul _ (cut_nonneg k (cut_nonneg m ha)) k
    (by rwa [restore_cut _ hk])
  have h₂ := μ.raw_nsmul _ (cut_nonneg m (cut_nonneg k ha)) m
    (by rwa [restore_cut _ hm])
  rw [restore_cut _ hk, comm] at h₁
  rw [restore_cut _ hm] at h₂
  rw [h₁, h₂]
  ring

/-- Extend to the positive cone by clearing a common integer denominator. -/
theorem exists_cone_extension :
    ∃ C : M → ℝ, (∀ A, 0 ≤ A → 0 ≤ C A) ∧
      (∀ A B, 0 ≤ A → 0 ≤ B → C (A + B) = C A + C B) ∧
      (∀ E : Effect ι, C E = μ.prob E) := by
  let k (A : M) := ⌈‖A‖⌉₊ + 1
  have hk (A : M) : 0 < k A := Nat.succ_pos _
  have valid {A : M} (hA : 0 ≤ A) : cut (k A) A ≤ 1 := by
    have hb : ‖A‖ ≤ (k A : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp [k]; norm_cast; omega)
    have hnorm : ‖cut (k A) A‖ ≤ 1 := by
      rw [cut, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← div_eq_inv_mul]
      exact (div_le_one (by exact_mod_cast hk A)).mpr hb
    exact (IsSelfAdjoint.le_algebraMap_norm_self _ (.of_nonneg (cut_nonneg _ hA))).trans
      (by simpa using (show algebraMap ℝ M ‖cut (k A) A‖ ≤ algebraMap ℝ M 1 by
            gcongr))
  let C (A : M) := (k A : ℝ) * μ.raw (cut (k A) A)
  have scale {A : M} (ha : 0 ≤ A) {j : ℕ} (hj : 0 < j) (he : cut j A ≤ 1) :
      C A = j * μ.raw (cut j A) := μ.rescale_eq ha (hk A) hj (valid ha) he
  refine ⟨C, ?_, ?_, ?_⟩
  · intro A ha
    have he : cut (k A) A ∈ Set.Icc 0 1 := ⟨cut_nonneg _ ha, valid ha⟩
    dsimp [C, raw]
    rw [dite_eq_left he]
    positivity
  · intro A B ha hb
    let j := k (A + B)
    have hj : 0 < j := hk _
    have hab := valid (add_nonneg ha hb)
    change cut j (A + B) ≤ 1 at hab
    have hadd : cut j (A + B) = cut j A + cut j B := smul_add _ _ _
    rw [hadd] at hab
    have ea := (le_add_of_nonneg_right (a := cut j A) (cut_nonneg j hb)).trans hab
    have eb := (le_add_of_nonneg_left (a := cut j B) (cut_nonneg j ha)).trans hab
    change j * μ.raw (cut j (A + B)) = C A + C B
    rw [scale ha hj ea, scale hb hj eb, hadd, μ.raw_add (cut_nonneg j ha) (cut_nonneg j hb) hab,
      mul_add]
  · intro E
    rw [scale E.2.1 (j := 1) (by decide) (by simpa [cut] using E.2.2)]
    simp [cut, raw, E.2]

/-- The effect probabilities extend to a complex-linear, positive, normalized record
functional. Integer subdivision gives rational homogeneity. Boundedness on the unit ball
makes the additive extension continuous, so rational homogeneity extends to real scalars. -/
theorem exists_record_extension :
    ∃ ω : RecordFunctional ι, ∀ E : Effect ι, ω.expectation E = (μ.prob E : ℂ) := by
  obtain ⟨C, hpos, hadd, hagree⟩ := μ.exists_cone_extension
  have hzero : C 0 = 0 := by simpa using hadd 0 0 le_rfl le_rfl
  have hone : C 1 = 1 := by
    have h := hagree ⟨(1 : M), zero_le_one, le_rfl⟩
    rw [μ.normalized] at h
    simpa using h
  -- Differences of positive operators generate the Hermitian part.
  let part (a : M) : M := realPart a
  let f (a : M) := C (part a)⁺ - C (part a)⁻
  have decomp (a : M) : (part a)⁺ - (part a)⁻ = part a :=
    CFC.posPart_sub_negPart _ (realPart a).property
  have hdiff {a P N : M} (hp : 0 ≤ P) (hn : 0 ≤ N) (h : part a = P - N) :
      f a = C P - C N := by
    have he : (part a)⁺ + N = P + (part a)⁻ := by
      have := (decomp a).trans h
      linear_combination (norm := abel) this
    have eq := congrArg C he
    rw [hadd _ _ (CFC.posPart_nonneg _) hn, hadd _ _ hp (CFC.negPart_nonneg _)] at eq
    dsimp [f]
    linarith
  have part_add (a b : M) : part (a + b) = part a + part b := by simp [part]
  let F : M →+ ℝ :=
    { toFun := f
      map_zero' := (hdiff (a := 0) (P := 0) (N := 0) le_rfl le_rfl (by simp [part])).trans
        (sub_self _)
      map_add' := by
        intro a b
        have de : part (a + b) = ((part a)⁺ + (part b)⁺) - ((part a)⁻ + (part b)⁻) := by
          rw [part_add]
          linear_combination (norm := abel) -(decomp a) - (decomp b)
        rw [hdiff (add_nonneg (CFC.posPart_nonneg _) (CFC.posPart_nonneg _))
              (add_nonneg (CFC.negPart_nonneg _) (CFC.negPart_nonneg _)) de,
            hadd _ _ (CFC.posPart_nonneg _) (CFC.posPart_nonneg _),
            hadd _ _ (CFC.negPart_nonneg _) (CFC.negPart_nonneg _)]
        dsimp [f]
        abel }
  have onpos {a : M} (ha : 0 ≤ a) : F a = C a := by
    have hp : part a = a := (IsSelfAdjoint.of_nonneg ha).coe_realPart
    change f a = C a
    simpa [hzero] using hdiff ha (show (0 : M) ≤ 0 from le_rfl) (by simpa using hp)
  have boundedC {a : M} (ha : 0 ≤ a) (he : a ≤ 1) : C a ≤ 1 := by
    have hd := hadd a (1 - a) ha (sub_nonneg.mpr he)
    have hp := hpos (1 - a) (sub_nonneg.mpr he)
    rw [add_sub_cancel, hone] at hd
    linarith
  -- Additivity and positivity bound F on the unit ball, implying continuity.
  have hc : Continuous F := by
    apply F.continuous_of_isBounded_nhds_zero (Metric.ball_mem_nhds (0 : M) zero_lt_one)
    apply (Metric.isBounded_Icc (-1 : ℝ) 1).subset
    rintro _ ⟨x, hx, rfl⟩
    have hx' : ‖part x‖ ≤ 1 := (realPart.norm_le x).trans
      (le_of_lt (by simpa [Metric.mem_ball] using hx))
    have bound {a : M} (ha : 0 ≤ a) (hn : ‖a‖ ≤ 1) : C a ≤ 1 :=
      boundedC ha ((IsSelfAdjoint.le_algebraMap_norm_self _ (.of_nonneg ha)).trans
        (by simpa using (show algebraMap ℝ M ‖a‖ ≤ algebraMap ℝ M 1 by gcongr)))
    have hp := bound (CFC.posPart_nonneg (part x)) ((CStarAlgebra.norm_posPart_le _).trans hx')
    have hn := bound (CFC.negPart_nonneg (part x)) ((CStarAlgebra.norm_negPart_le _).trans hx')
    have hp' := hpos _ (CFC.posPart_nonneg (part x))
    have hn' := hpos _ (CFC.negPart_nonneg (part x))
    change -1 ≤ C (part x)⁺ - C (part x)⁻ ∧ C (part x)⁺ - C (part x)⁻ ≤ 1
    constructor <;> linarith
  -- Complexify via F(a) - i F(i a). On a positive a the imaginary term vanishes.
  let L : M →ₗ[ℂ] ℂ := Module.Dual.extendRCLike (F.toRealLinearMap hc).toLinearMap
  have hL {a : M} (ha : 0 ≤ a) : L a = (C a : ℂ) := by
    have hI : part (Complex.I • a) = 0 := by
      simp [part, (IsSelfAdjoint.of_nonneg ha).imaginaryPart]
    have hz := hdiff (P := 0) (N := 0) le_rfl le_rfl (by simpa using hI)
    have hF : F (Complex.I • a) = 0 := hz.trans (sub_self _)
    change (F a : ℂ) - Complex.I * (F (Complex.I • a) : ℂ) = _
    simp [hF, onpos ha]
  refine ⟨⟨L, ?_, ?_⟩, ?_⟩
  · intro a
    rw [hL (posSemidef_conjTranspose_mul_self _).nonneg]
    exact_mod_cast hpos _ (posSemidef_conjTranspose_mul_self _).nonneg
  · rw [hL zero_le_one, hone, Complex.ofReal_one]
  · intro E
    exact (hL E.2.1).trans (congrArg Complex.ofReal (hagree E))

/-- Busch's Born rule for every effect, hence for every outcome of a projective measurement. -/
theorem born_rule :
    ∃ ρ : Matrix ι ι ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      ∀ E : Effect ι, (μ.prob E : ℂ) = (ρ * E.val).trace := by
  obtain ⟨ω, hω⟩ := μ.exists_record_extension
  obtain ⟨ρ,⟨hp, ht, hr⟩,_⟩ := record_density_unique ω
  exact ⟨ρ, hp, ht,fun E => (hω E).symm.trans (hr E)⟩

/-- For a finite projective measurement resolving the identity, the Born weights give
every outcome and sum to one. -/
theorem projective_born_rule {κ : Type*} [Fintype κ] (P : κ → M)
    (hP : ∀ k, IsStarProjection (P k)) (htotal : ∑ k, P k = 1) :
    ∃ ρ : M, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      (∀ k, (μ.prob ⟨P k, (hP k).nonneg, (hP k).le_one⟩ : ℂ) = (ρ * P k).trace) ∧
      ∑ k, (ρ * P k).trace = 1 := by
  obtain ⟨ρ, hp, ht, hρ⟩ := μ.born_rule
  refine ⟨ρ, hp, ht, fun k => hρ ⟨P k, (hP k).nonneg, (hP k).le_one⟩, ?_⟩
  rw [← trace_sum, ← Matrix.mul_sum, htotal, mul_one, ht]

end EffectProbability
end Unification.Quantum

#print axioms Unification.Quantum.EffectProbability.raw_add
#print axioms Unification.Quantum.EffectProbability.raw_nsmul
#print axioms Unification.Quantum.EffectProbability.restore_cut
#print axioms Unification.Quantum.EffectProbability.cut_nonneg
#print axioms Unification.Quantum.EffectProbability.rescale_eq
#print axioms Unification.Quantum.EffectProbability.exists_cone_extension
#print axioms Unification.Quantum.EffectProbability.exists_record_extension
#print axioms Unification.Quantum.EffectProbability.born_rule
#print axioms Unification.Quantum.EffectProbability.projective_born_rule
