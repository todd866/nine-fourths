import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import Unification.Quantum.Entanglement
import Unification.Quantum.TomographyUncertainty

/-!
# CHSH and the rank of a record

Mathlib's `CHSH_inequality_of_comm` bounds the CHSH expression in a commutative
ordered star algebra, and `tsirelson_inequality` gives the general quantum upper bound.
Here the absolute bound of 2 is proved for finite mixtures of local response
laws and for finite mixtures of normalized product projectors. A particular
Bell state and four binary observables attain 2√2. For a normalized pure
state, exceeding 2 certifies Schmidt rank greater than one.
-/

namespace Unification.RecordRank

open Matrix
open scoped BigOperators Kronecker TensorProduct

noncomputable section

/-- The outcomes 0 and 1 have readouts +1 and −1, respectively. -/
def sign (i : Fin 2) : ℝ := if i = 0 then 1 else -1

/-- A response gives a normalized distribution on the two outcomes at each setting. -/
structure LocalResponse where
  prob : Fin 2 → Fin 2 → ℝ
  nonneg : ∀ x i, 0 ≤ prob x i
  total : ∀ x, ∑ i, prob x i = 1

/-- The local mean readout at a setting. -/
def LocalResponse.mean (a : LocalResponse) (x : Fin 2) : ℝ :=
  ∑ i, a.prob x i * sign i

/-- A table indexed by the two settings followed by the two outcomes. -/
abbrev JointLaw := Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ

/-- A separable record is a finite convex mixture of products of local responses. -/
def IsSeparable (P : JointLaw) : Prop :=
  ∃ (n : ℕ) (w : Fin n → ℝ) (a b : Fin n → LocalResponse),
    (∀ k, 0 ≤ w k) ∧ (∑ k, w k) = 1 ∧
      ∀ x y i j, P x y i j = ∑ k, w k * (a k).prob x i * (b k).prob y j

/-- The mean product of the two signed readouts. -/
def correlation (P : JointLaw) (x y : Fin 2) : ℝ :=
  ∑ i, ∑ j, P x y i j * (sign i * sign j)

/-- The signed CHSH combination of four correlations. -/
def chsh (E : Fin 2 → Fin 2 → ℝ) : ℝ := E 0 0 + E 0 1 + E 1 0 - E 1 1

private theorem chsh_weighted {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (E : ι → Fin 2 → Fin 2 → ℝ) :
    chsh (fun x y => ∑ k, w k * E k x y) = ∑ k, w k * chsh (E k) := by
  simp only [chsh, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]

private theorem abs_weighted_sum_le {ι : Type*} [Fintype ι] (w v : ι → ℝ)
    (hw : ∀ k, 0 ≤ w k) (ht : ∑ k, w k = 1) (hv : ∀ k, |v k| ≤ 2) :
    |∑ k, w k * v k| ≤ 2 := by
  calc
    |∑ k, w k * v k| ≤ ∑ k, |w k * v k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, w k * 2 := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul, abs_of_nonneg (hw k)]
      exact mul_le_mul_of_nonneg_left (hv k) (hw k)
    _ = 2 := by rw [← Finset.sum_mul, ht, one_mul]

private def readout (s : Fin 2 × Fin 2) (x : Fin 2) : Fin 2 :=
  if x = 0 then s.1 else s.2

private theorem chsh_fixed_readouts (s t : Fin 2 × Fin 2) :
    |chsh (fun x y => sign (readout s x) * sign (readout t y))| = 2 := by
  rcases s with ⟨s₀, s₁⟩
  rcases t with ⟨t₀, t₁⟩
  fin_cases s₀ <;> fin_cases s₁ <;> fin_cases t₀ <;> fin_cases t₁ <;>
    norm_num [chsh, sign, readout]

/-- The weight of assigning a local outcome to each setting. -/
private def assignmentWeight (a : LocalResponse) (s : Fin 2 × Fin 2) : ℝ :=
  a.prob 0 s.1 * a.prob 1 s.2

private theorem assignmentWeight_total (a : LocalResponse) :
    ∑ s, assignmentWeight a s = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [assignmentWeight, ← Finset.mul_sum, a.total, mul_one]

private theorem assignmentWeight_mean (a : LocalResponse) (x : Fin 2) :
    ∑ s, assignmentWeight a s * sign (readout s x) = a.mean x := by
  rw [Fintype.sum_prod_type]
  rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) x with rfl | rfl
  · simp only [assignmentWeight, readout, ite_true, LocalResponse.mean]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [mul_right_comm (a.prob 0 i), ← Finset.mul_sum, a.total, mul_one]
  · simp only [assignmentWeight, readout, show (1 : Fin 2) ≠ 0 by decide, ite_false,
      LocalResponse.mean, mul_assoc, ← Finset.mul_sum]
    rw [← Finset.sum_mul, a.total, one_mul]

private theorem chsh_response_product_bound (a b : LocalResponse) :
    |chsh (fun x y => a.mean x * b.mean y)| ≤ 2 := by
  let w (st : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :=
    assignmentWeight a st.1 * assignmentWeight b st.2
  let E (st : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (x y : Fin 2) :=
    sign (readout st.1 x) * sign (readout st.2 y)
  have hcorr (x y : Fin 2) : a.mean x * b.mean y = ∑ st, w st * E st x y := by
    rw [← assignmentWeight_mean a x, ← assignmentWeight_mean b y, Finset.sum_mul_sum]
    conv_rhs => rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    dsimp [w, E]
    ring
  have hw : ∀ st, 0 ≤ w st := fun st => mul_nonneg
    (mul_nonneg (a.nonneg _ _) (a.nonneg _ _))
    (mul_nonneg (b.nonneg _ _) (b.nonneg _ _))
  have ht : ∑ st, w st = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [w, ← Finset.mul_sum, assignmentWeight_total, mul_one]
  simp only [chsh, hcorr]
  change |chsh (fun x y => ∑ st, w st * E st x y)| ≤ 2
  rw [chsh_weighted]
  exact abs_weighted_sum_le w (fun st => chsh (E st)) hw ht
    (fun st => (chsh_fixed_readouts st.1 st.2).le)

/-- Every finite separable record satisfies the CHSH bound. -/
theorem chsh_record_bound {P : JointLaw} (hP : IsSeparable P) :
    |chsh (correlation P)| ≤ 2 := by
  obtain ⟨n, w, a, b, hw, ht, hP⟩ := hP
  let E (k : Fin n) (x y : Fin 2) := (a k).mean x * (b k).mean y
  have hcorr : correlation P = fun x y => ∑ k, w k * E k x y := by
    funext x y
    simp only [correlation, Fin.sum_univ_two, hP, E, LocalResponse.mean, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hcorr, chsh_weighted]
  exact abs_weighted_sum_le w (fun k => chsh (E k)) hw ht
    (fun k => chsh_response_product_bound (a k) (b k))

section Quantum

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- A Hermitian observable with eigenvalues in {−1, +1}. -/
structure BinaryObservable (ι : Type*) [Fintype ι] [DecidableEq ι] where
  matrix : Matrix ι ι ℂ
  hermitian : matrix.IsHermitian
  involution : matrix * matrix = 1

/-- The ket-bra of a vector in a finite orthonormal basis. -/
def ketBra {α : Type*} (u : α → ℂ) : Matrix α α ℂ := vecMulVec u (star u)

/-- The coordinates of a bipartite ket, indexed by the product basis. -/
def amplitudes (ψ : (ι → ℂ) ⊗[ℂ] (κ → ℂ)) : ι × κ → ℂ :=
  fun ij => Unification.Quantum.coefficients ψ ij.1 ij.2

/-- The outer product of the bipartite ket with its conjugate, with trace equal
to the squared norm of its coefficient vector. -/
def pureDensity (ψ : (ι → ℂ) ⊗[ℂ] (κ → ℂ)) : Matrix (ι × κ) (ι × κ) ℂ :=
  ketBra (amplitudes ψ)

/-- The mean of the joint observable for the two selected settings. -/
def quantumCorrelation (ρ : Matrix (ι × κ) (ι × κ) ℂ)
    (A : Fin 2 → BinaryObservable ι) (B : Fin 2 → BinaryObservable κ)
    (x y : Fin 2) : ℝ :=
  Unification.Quantum.obsMean ρ ((A x).matrix ⊗ₖ (B y).matrix)

private theorem obsMean_ketBra {α : Type*} [Fintype α] [DecidableEq α]
    (u : α → ℂ) (M : Matrix α α ℂ) :
    Unification.Quantum.obsMean (ketBra u) M = (star u ⬝ᵥ (M *ᵥ u)).re := by
  rw [Unification.Quantum.obsMean, ketBra, Matrix.trace_mul_comm,
    Unification.Quantum.trace_mul_vecMulVec_self_star]

end Quantum

section Bell

private def bellScale : ℝ := (Real.sqrt 2)⁻¹

private theorem bellScale_mul_self : bellScale * bellScale = 1 / 2 := by
  rw [bellScale, ← mul_inv, Real.mul_self_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
  norm_num

/-- The Bell ket (|00⟩ + |11⟩)/√2, given by its diagonal coefficient matrix. -/
def bellState : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) :=
  Unification.Quantum.coefficients.symm ((bellScale : ℂ) • 1)

private theorem bell_amplitudes (ij : Fin 2 × Fin 2) :
    amplitudes bellState ij = if ij.1 = ij.2 then (bellScale : ℂ) else 0 := by
  rcases ij with ⟨i, j⟩
  by_cases h : i = j <;> simp [amplitudes, bellState, h]

/-- The Bell state's density matrix has trace one. -/
theorem bell_state_normalized : (pureDensity bellState).trace = 1 := by
  rw [pureDensity, ketBra, Matrix.trace_vecMulVec]
  have h : (bellScale : ℂ) * (bellScale : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, bellScale_mul_self]
    norm_num
  norm_num [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, bell_amplitudes,
    Pi.star_apply, Complex.star_def, h]

private def pauliZ : BinaryObservable (Fin 2) where
  matrix := !![1, 0; 0, -1]
  hermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.conjTranspose_apply]
  involution := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private def pauliX : BinaryObservable (Fin 2) where
  matrix := !![0, 1; 1, 0]
  hermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.conjTranspose_apply]
  involution := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-- The first party measures σ_z or σ_x. -/
def bellAlice : Fin 2 → BinaryObservable (Fin 2) := ![pauliZ, pauliX]

/-- The second party measures (σ_z + σ_x)/√2 or (σ_z − σ_x)/√2. -/
def bellBob (y : Fin 2) : BinaryObservable (Fin 2) where
  matrix := !![(bellScale : ℂ), ((sign y * bellScale : ℝ) : ℂ);
    ((sign y * bellScale : ℝ) : ℂ), -(bellScale : ℂ)]
  hermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.conjTranspose_apply, Complex.star_def]
  involution := by
    ext i j
    fin_cases y <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, sign, Complex.mul_re,
        Complex.mul_im, bellScale_mul_self]

/-- The Bell ket and the four standard measurements give CHSH exactly 2√2. -/
theorem bell_chsh_value :
    chsh (quantumCorrelation (pureDensity bellState) bellAlice bellBob) = 2 * Real.sqrt 2 := by
  have hcorr (x y : Fin 2) :
      quantumCorrelation (pureDensity bellState) bellAlice bellBob x y =
        if x = 1 ∧ y = 1 then -bellScale else bellScale := by
    rw [quantumCorrelation, pureDensity, obsMean_ketBra]
    fin_cases x <;> fin_cases y <;>
      norm_num [bellAlice, bellBob, pauliZ, pauliX, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kronecker_apply, bell_amplitudes,
        sign, Pi.star_apply, Complex.star_def, Complex.add_re, Complex.mul_re,
        Complex.mul_im] <;>
      nlinarith [congrArg (fun t : ℝ => bellScale * t) bellScale_mul_self]
  simp only [chsh, hcorr]
  norm_num
  have hs := Real.mul_self_sqrt (by norm_num : 0 ≤ (2 : ℝ))
  unfold bellScale
  field_simp [ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))]
  linarith

/-- The exact Bell value exceeds the separable-record bound. -/
theorem chsh_exceeds_records : 2 < 2 * Real.sqrt 2 := by
  have h : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  linarith

end Bell

section ProductStates

open scoped ComplexOrder

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
private theorem pureDensity_tmul (u : ι → ℂ) (v : κ → ℂ) :
    pureDensity (u ⊗ₜ[ℂ] v) = ketBra u ⊗ₖ ketBra v := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [pureDensity, ketBra, amplitudes, Unification.Quantum.coefficients_tmul,
    Matrix.vecMulVec_apply, Pi.star_apply]
  ring

private def ketWeight {α : Type*} [Fintype α] (u : α → ℂ) : ℝ := (ketBra u).trace.re

private theorem ketBra_trace_nonneg {α : Type*} [Fintype α] (u : α → ℂ) :
    0 ≤ (ketBra u).trace := by
  rw [ketBra, Matrix.trace_vecMulVec]
  exact dotProduct_self_star_nonneg u

private theorem local_mean_bounds {α : Type*} [Fintype α] [DecidableEq α]
    (u : α → ℂ) (A : BinaryObservable α) :
    -ketWeight u ≤ Unification.Quantum.obsMean (ketBra u) A.matrix ∧
      Unification.Quantum.obsMean (ketBra u) A.matrix ≤ ketWeight u := by
  let v := A.matrix *ᵥ u
  have hsym : star v ⬝ᵥ u = star u ⬝ᵥ v := by
    rw [show v = A.matrix *ᵥ u from rfl, Matrix.star_mulVec,
      ← Matrix.dotProduct_mulVec, A.hermitian.eq]
  have hunit : star v ⬝ᵥ v = star u ⬝ᵥ u := by
    rw [show v = A.matrix *ᵥ u from rfl, Matrix.star_mulVec,
      ← Matrix.dotProduct_mulVec, A.hermitian.eq, Matrix.mulVec_mulVec,
      A.involution, Matrix.one_mulVec]
  have hplus := (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg (u + v))).1
  have hminus := (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg (u - v))).1
  simp only [star_add, add_dotProduct, dotProduct_add, hsym, hunit, Complex.add_re] at hplus
  simp only [star_sub, sub_dotProduct, dotProduct_sub, hsym, hunit, Complex.sub_re] at hminus
  rw [obsMean_ketBra, ketWeight, ketBra, Matrix.trace_vecMulVec, dotProduct_comm u]
  exact ⟨by linarith, by linarith⟩

/-- The two outcome weights obtained from a binary observable's normalized mean. -/
private def observableResponse {α : Type*} [Fintype α] [DecidableEq α]
    (u : α → ℂ) (A : Fin 2 → BinaryObservable α) (hu : 0 < ketWeight u) :
    LocalResponse where
  prob x i := (1 + sign i * (Unification.Quantum.obsMean (ketBra u) (A x).matrix /
    ketWeight u)) / 2
  nonneg := by
    intro x i
    obtain ⟨hl, hr⟩ := local_mean_bounds u (A x)
    have hlo : -1 ≤ Unification.Quantum.obsMean (ketBra u) (A x).matrix / ketWeight u :=
      (le_div_iff₀ hu).2 (by simpa using hl)
    have hhi : Unification.Quantum.obsMean (ketBra u) (A x).matrix / ketWeight u ≤ 1 :=
      (div_le_iff₀ hu).2 (by simpa using hr)
    rcases (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) i with rfl | rfl <;>
      norm_num [sign] <;> linarith
  total := by
    intro x
    simp [Fin.sum_univ_two, sign]
    ring

private theorem observableResponse_mean {α : Type*} [Fintype α] [DecidableEq α]
    (u : α → ℂ) (A : Fin 2 → BinaryObservable α) (hu : 0 < ketWeight u) (x : Fin 2) :
    (observableResponse u A hu).mean x =
      Unification.Quantum.obsMean (ketBra u) (A x).matrix / ketWeight u := by
  simp [LocalResponse.mean, observableResponse, Fin.sum_univ_two, sign]
  ring

private theorem observable_trace_im {α : Type*} [Fintype α] [DecidableEq α]
    (u : α → ℂ) (A : BinaryObservable α) : ((ketBra u * A.matrix).trace).im = 0 := by
  rw [Matrix.trace_mul_comm, ketBra, Unification.Quantum.trace_mul_vecMulVec_self_star]
  have h := congrArg Complex.im (A.hermitian.star_dotProduct_mulVec_comm u u)
  simp only [Complex.star_def, Complex.conj_im] at h
  linarith

/-- Every normalized product ket obeys the CHSH bound for binary Hermitian observables. -/
theorem rank_one_states_respect_bound (u : ι → ℂ) (v : κ → ℂ)
    (hψ : (pureDensity (u ⊗ₜ[ℂ] v)).trace = 1)
    (A : Fin 2 → BinaryObservable ι) (B : Fin 2 → BinaryObservable κ) :
    |chsh (quantumCorrelation (pureDensity (u ⊗ₜ[ℂ] v)) A B)| ≤ 2 := by
  have hm : ketWeight u * ketWeight v = 1 := by
    have h := congrArg Complex.re hψ
    rw [pureDensity_tmul, Matrix.trace_kronecker, Complex.mul_re,
      ← (Complex.nonneg_iff.mp (ketBra_trace_nonneg u)).2,
      zero_mul, sub_zero, Complex.one_re] at h
    exact h
  have hpos : 0 < ketWeight u * ketWeight v := by rw [hm]; norm_num
  have hu := pos_of_mul_pos_left hpos (Complex.nonneg_iff.mp (ketBra_trace_nonneg v)).1
  have hv := pos_of_mul_pos_right hpos (Complex.nonneg_iff.mp (ketBra_trace_nonneg u)).1
  have hfactor (x y : Fin 2) :
      quantumCorrelation (pureDensity (u ⊗ₜ[ℂ] v)) A B x y =
        (observableResponse u A hu).mean x * (observableResponse v B hv).mean y := by
    rw [quantumCorrelation, Unification.Quantum.obsMean, pureDensity_tmul,
      ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Complex.mul_re,
      observable_trace_im u (A x), zero_mul, sub_zero,
      observableResponse_mean, observableResponse_mean, div_mul_div_comm, hm, div_one]
    rfl
  simpa only [chsh, hfactor] using
    chsh_response_product_bound (observableResponse u A hu) (observableResponse v B hv)

/-- Finite convex mixtures of normalized product projectors also obey the CHSH bound. -/
theorem product_mixtures_respect_bound {n : ℕ} (w : Fin n → ℝ)
    (u : Fin n → ι → ℂ) (v : Fin n → κ → ℂ)
    (hw : ∀ k, 0 ≤ w k) (ht : ∑ k, w k = 1)
    (hunit : ∀ k, (pureDensity (u k ⊗ₜ[ℂ] v k)).trace = 1)
    (A : Fin 2 → BinaryObservable ι) (B : Fin 2 → BinaryObservable κ) :
    |chsh (quantumCorrelation (∑ k, (w k : ℂ) • pureDensity (u k ⊗ₜ[ℂ] v k)) A B)| ≤ 2 := by
  let E (k : Fin n) := quantumCorrelation (pureDensity (u k ⊗ₜ[ℂ] v k)) A B
  have hcorr : quantumCorrelation (∑ k, (w k : ℂ) • pureDensity (u k ⊗ₜ[ℂ] v k)) A B =
      fun x y => ∑ k, w k * E k x y := by
    funext x y
    simp [quantumCorrelation, Unification.Quantum.obsMean, E, Matrix.sum_mul,
      Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum, Complex.mul_re]
  rw [hcorr, chsh_weighted]
  exact abs_weighted_sum_le w (fun k => chsh (E k)) hw ht
    (fun k => rank_one_states_respect_bound (u k) (v k) (hunit k) A B)

/-- A CHSH violation by a normalized pure state certifies Schmidt rank greater than one. -/
theorem schmidt_rank_gt_one_of_chsh_violation
    (ψ : (ι → ℂ) ⊗[ℂ] (κ → ℂ)) (hψ : (pureDensity ψ).trace = 1)
    (A : Fin 2 → BinaryObservable ι) (B : Fin 2 → BinaryObservable κ)
    (h : 2 < |chsh (quantumCorrelation (pureDensity ψ) A B)|) :
    1 < Unification.Quantum.schmidtRank ψ := by
  have hnz : ψ ≠ 0 := by
    rintro rfl
    have hz : amplitudes (0 : (ι → ℂ) ⊗[ℂ] (κ → ℂ)) = 0 := by
      funext ij
      simp [amplitudes]
    simp [pureDensity, ketBra, hz] at hψ
  have hc : Unification.Quantum.coefficients ψ ≠ 0 :=
    fun hz => hnz (Unification.Quantum.coefficients.map_eq_zero_iff.mp hz)
  obtain ⟨i, j, hij⟩ : ∃ i j, Unification.Quantum.coefficients ψ i j ≠ 0 := by
    by_contra! hz
    exact hc (Matrix.ext hz)
  have hpos : 0 < Unification.Quantum.schmidtRank ψ := by
    rw [Unification.Quantum.schmidtRank, Matrix.rank_eq_finrank_span_cols]
    exact Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨_, Submodule.subset_span ⟨j, rfl⟩⟩, fun hz => hij
        (congrFun (congrArg Subtype.val hz) i)⟩
  have hne : Unification.Quantum.schmidtRank ψ ≠ 1 := by
    intro hr
    obtain ⟨u, v, rfl⟩ := (Unification.Quantum.product_iff_schmidt_one hnz).2 hr
    exact (not_lt_of_ge (rank_one_states_respect_bound u v hψ A B)) h
  omega

end ProductStates

/-- The Bell state has Schmidt rank two. -/
theorem bell_schmidt_rank : Unification.Quantum.schmidtRank bellState = 2 := by
  have hlo := schmidt_rank_gt_one_of_chsh_violation bellState bell_state_normalized
    bellAlice bellBob (by rw [bell_chsh_value, abs_of_pos (lt_trans (by norm_num : (0 : ℝ) < 2)
      chsh_exceeds_records)]; exact chsh_exceeds_records)
  have hhi : Unification.Quantum.schmidtRank bellState ≤ 2 :=
    Matrix.rank_le_width (Unification.Quantum.coefficients bellState)
  omega

/-- A separable record cannot reproduce the four Bell correlations. -/
theorem bell_correlations_not_separable {P : JointLaw} (hP : IsSeparable P) :
    correlation P ≠ quantumCorrelation (pureDensity bellState) bellAlice bellBob := by
  intro hE
  have h := chsh_record_bound hP
  rw [hE, bell_chsh_value] at h
  exact (not_lt_of_ge ((le_abs_self _).trans h)) chsh_exceeds_records

end

end Unification.RecordRank

#print axioms Unification.RecordRank.chsh_record_bound
#print axioms Unification.RecordRank.bell_state_normalized
#print axioms Unification.RecordRank.bell_chsh_value
#print axioms Unification.RecordRank.chsh_exceeds_records
#print axioms Unification.RecordRank.rank_one_states_respect_bound
#print axioms Unification.RecordRank.product_mixtures_respect_bound
#print axioms Unification.RecordRank.schmidt_rank_gt_one_of_chsh_violation
#print axioms Unification.RecordRank.bell_schmidt_rank
#print axioms Unification.RecordRank.bell_correlations_not_separable
