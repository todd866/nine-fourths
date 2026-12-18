import Unification.RegistrationHeat.Oscillator

/-!
# The quantum form: a pinching produces at most the label's information

This is the quantum-mechanical form of the oscillator result in `RegistrationHeat/Oscillator.lean`.
It uses the standard finite-dimensional formalism (density matrices, the spectral theorem, von
Neumann entropy as in `MeasurementAsErasure`).

**The bound** (`vonNeumann_pinch_sub_le`, THEOREM). For a density matrix `ρ` and a pinching `P`
onto blocks `blk` with block distribution `p` (`MeasurementAsErasure.blockDist`),
`S(P ρ) − S(ρ) ≤ H(p)`. Proof: write `ρ = Σⱼ λⱼ vⱼ vⱼᴴ`; the matrix `X` with columns
`√λⱼ Π_b vⱼ` has `X Xᴴ = P ρ`; `Xᴴ X` has the same nonzero spectrum (`Matrix.charpoly_mul_comm'`)
and diagonal `r(j, b) = λⱼ ‖Π_b vⱼ‖²`, so `S(P ρ) = S(Xᴴ X) ≤ H(r)` (a pinching to the diagonal
never lowers the entropy, `vonNeumann_pinch_ge`); `r` has marginals `λ` and `p`, so
`H(r) ≤ H(λ) + H(p) = S(ρ) + H(p)` (`shannonEntropy_le_add_marginals`).

**On the torus** (`torus_collapse_entropy_le`). For a state coupled to the prime whole through
characters `κ`, the collapse onto a cut is the pinching onto label blocks followed by the retained
phases (`collapse_coupledModes`); its von Neumann entropy exceeds that of the state by at most the
label information `labelInfo s κ`. The blocks of the pinching are the labels the whole defines.

**The quantum history's Clausius relation** (`RecordedQuantumHistory`, `quantum_clausius`). Let the
label of each pinching of a `QuantumHistory` enter a record of capacity `|R|` as in
`RecordHistory` (fresh labels). Then between steps `p ≤ q` the heat exported is at least
`k_B T` times the von Neumann entropy produced minus the record's entropy gain
(`quantum_clausius`), so at least `k_B T (ΔS − ln |R|)` (`quantum_clausius_sub_capacity`), and once
the record is full at least `k_B T ΔS`, the heat of the reversible ledger `quantumHeat`
(`quantum_clausius_of_full`). The equality ledger is the floor; the inequality is proved from the
second law and the bound above.
-/

namespace Unification.RegistrationCore

open MeasurementAsErasure Matrix Landauer Finset Polynomial
open scoped ComplexOrder MatrixOrder

noncomputable section

/-! ## Spectral entropy -/

section Spectral

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The entropy of the spectrum of a Hermitian matrix. -/
def specEntropy {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : ℝ :=
  ∑ i, Real.negMulLog (hA.eigenvalues i)

theorem vonNeumannEntropy_eq_specEntropy (ρ : DensityMatrix ι) :
    vonNeumannEntropy ρ = specEntropy ρ.isHermitian := rfl

theorem specEntropy_congr {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : A = B) : specEntropy hA = specEntropy hB := by
  subst h; rfl

theorem specEntropy_eq_roots {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    specEntropy hA = (A.charpoly.roots.map (fun z => Real.negMulLog z.re)).sum := by
  rw [hA.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  unfold specEntropy
  rw [Finset.sum_eq_multiset_sum]
  congr 1

theorem roots_sum_X_pow_mul (M : Matrix κ κ ℂ) (c : ℕ) :
    ((X ^ c * M.charpoly).roots.map (fun z : ℂ => Real.negMulLog z.re)).sum =
      (M.charpoly.roots.map (fun z => Real.negMulLog z.re)).sum := by
  rw [roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) M.charpoly_monic.ne_zero), roots_X_pow,
    Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.map_singleton,
    Multiset.sum_nsmul, Multiset.sum_singleton]
  simp

/-- **THEOREM**. `X Xᴴ` and `Xᴴ X` have the same spectral entropy, for any rectangular `X`. -/
theorem specEntropy_mul_conjTranspose (X : Matrix ι κ ℂ) :
    specEntropy (isHermitian_mul_conjTranspose_self X) =
      specEntropy (isHermitian_conjTranspose_mul_self X) := by
  rw [specEntropy_eq_roots, specEntropy_eq_roots, ← roots_sum_X_pow_mul _ (Fintype.card κ),
    charpoly_mul_comm' X Xᴴ, roots_sum_X_pow_mul]

/-- **THEOREM**. A diagonal matrix with real entries `d` has spectral entropy `Σ negMulLog dᵢ`. -/
theorem specEntropy_diagonal (d : ι → ℝ) (h : (diagonal (fun i => (d i : ℂ))).IsHermitian) :
    specEntropy h = ∑ i, Real.negMulLog (d i) := by
  rw [specEntropy_eq_roots, charpoly_diagonal]
  have : (∏ i, (X - C ((d i : ℂ)))) =
      ((univ.val.map (fun i => (d i : ℂ))).map (fun a => X - C a)).prod := by
    rw [Multiset.map_map, Finset.prod_eq_multiset_prod]; rfl
  rw [this, roots_multiset_prod_X_sub_C, Multiset.map_map, Finset.sum_eq_multiset_sum]
  congr 1

end Spectral

/-! ## The diagonal distribution of a state -/

section Diag

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

/-- The diagonal of a density matrix as a distribution on the basis. -/
def diagDist (ρ : DensityMatrix ι) : ProbDist ι where
  prob i := (ρ.mat i i).re
  nonneg i := (ρ.diag_nonneg_re i).1
  sum_eq_one := by
    have h := congrArg Complex.re ρ.trace_eq_one
    simpa [Matrix.trace, Complex.re_sum] using h

/-- **THEOREM**. Pinching onto single basis states gives the diagonal; its entropy is the
Shannon entropy of the diagonal distribution. -/
theorem vonNeumann_pinch_id (ρ : DensityMatrix ι) :
    vonNeumannEntropy (pinchDensity (fun i : ι => i) ρ) = shannonEntropy (diagDist ρ) := by
  have hmat : (pinchDensity (fun i : ι => i) ρ).mat =
      diagonal (fun i => (((diagDist ρ).prob i : ℝ) : ℂ)) := by
    ext i j
    rw [pinchDensity_mat, pinch_apply]
    by_cases h : i = j
    · subst h; simp [diagDist, ρ.diag_eq_ofReal]
    · simp [h]
  rw [vonNeumannEntropy_eq_specEntropy,
    specEntropy_congr _ (hmat ▸ (pinchDensity (fun i : ι => i) ρ).isHermitian) hmat,
    specEntropy_diagonal]
  rfl

/-- **THEOREM**. The block distribution is the image of the diagonal distribution under the
block map. -/
theorem blockDist_eq_pushDist (blk : ι → β) (ρ : DensityMatrix ι) :
    blockDist blk ρ = pushDist blk (diagDist ρ) := by
  ext b
  rw [blockDist_prob, trace_blockProj_mul, pushDist_prob, Complex.re_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [diagDist]

theorem pushDist_fst_prob {α γ : Type*} [Fintype α] [Fintype γ] [DecidableEq α]
    (J : ProbDist (α × γ)) (a : α) : (pushDist Prod.fst J).prob a = ∑ c, J.prob (a, c) := by
  rw [pushDist_prob, Finset.sum_filter, Fintype.sum_prod_type]
  have : ∀ x : α, (∑ y : γ, if (x, y).1 = a then J.prob (x, y) else 0) =
      if x = a then ∑ y, J.prob (x, y) else 0 := fun x => by
    by_cases h : x = a <;> simp [h]
  simp_rw [this]
  simp

theorem pushDist_snd_prob {α γ : Type*} [Fintype α] [Fintype γ] [DecidableEq γ]
    (J : ProbDist (α × γ)) (c : γ) : (pushDist Prod.snd J).prob c = ∑ a, J.prob (a, c) := by
  rw [pushDist_prob, Finset.sum_filter, Fintype.sum_prod_type]
  simp

end Diag

/-! ## The bound -/

section Bound

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

/-- The matrix whose columns are `√λⱼ Π_b vⱼ`. -/
def branchMatrix (blk : ι → β) (ρ : DensityMatrix ι) : Matrix ι (ι × β) ℂ :=
  fun i x => if blk i = x.2 then
    ρ.isHermitian.eigenvectorUnitary.val i x.1 * ((Real.sqrt (ρ.isHermitian.eigenvalues x.1) : ℝ) : ℂ)
  else 0

theorem eigenvalues_nonneg (ρ : DensityMatrix ι) (j : ι) : 0 ≤ ρ.isHermitian.eigenvalues j :=
  ρ.posSemidef.eigenvalues_nonneg j

/-- The spectral expansion entrywise: `ρᵢₖ = Σⱼ Uᵢⱼ λⱼ conj Uₖⱼ`. -/
theorem density_apply_spectral (ρ : DensityMatrix ι) (i k : ι) :
    ρ.mat i k = ∑ j, ρ.isHermitian.eigenvectorUnitary.val i j *
      ((ρ.isHermitian.eigenvalues j : ℝ) : ℂ) * star (ρ.isHermitian.eigenvectorUnitary.val k j) := by
  have hspec : ρ.mat = ρ.isHermitian.eigenvectorUnitary.val *
      diagonal (RCLike.ofReal ∘ ρ.isHermitian.eigenvalues) * star ρ.isHermitian.eigenvectorUnitary.val := by
    simpa [Unitary.conjStarAlgAut_apply] using ρ.isHermitian.spectral_theorem
  conv_lhs => rw [hspec]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, Matrix.star_apply]
  rfl

theorem sqrt_mul_star (ρ : DensityMatrix ι) (j : ι) :
    ((Real.sqrt (ρ.isHermitian.eigenvalues j) : ℝ) : ℂ) *
      star ((Real.sqrt (ρ.isHermitian.eigenvalues j) : ℝ) : ℂ) =
      ((ρ.isHermitian.eigenvalues j : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (eigenvalues_nonneg ρ j)]

/-- **THEOREM**. `X Xᴴ = P ρ`. -/
theorem branchMatrix_mul_conjTranspose (blk : ι → β) (ρ : DensityMatrix ι) :
    branchMatrix blk ρ * (branchMatrix blk ρ)ᴴ = pinch blk ρ.mat := by
  ext i k
  rw [pinch_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [conjTranspose_apply, branchMatrix]
  by_cases h : blk i = blk k
  · rw [if_pos h, density_apply_spectral]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (blk i)]
    · rw [if_pos rfl, if_pos h.symm, star_mul', ← sqrt_mul_star ρ j]; ring
    · intro b _ hb; rw [if_neg (Ne.symm hb), zero_mul]
    · intro hb; exact absurd (Finset.mem_univ _) hb
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : blk i = b
    · have hk : blk k ≠ b := fun e => h (hb.trans e.symm)
      rw [if_neg hk, star_zero, mul_zero]
    · rw [if_neg hb, zero_mul]

/-- `Xᴴ X` as a density matrix on (eigen-index, block). -/
def branchGram (blk : ι → β) (ρ : DensityMatrix ι) : DensityMatrix (ι × β) where
  mat := (branchMatrix blk ρ)ᴴ * branchMatrix blk ρ
  posSemidef := posSemidef_conjTranspose_mul_self _
  trace_eq_one := by
    rw [trace_mul_comm, branchMatrix_mul_conjTranspose, pinch_trace, ρ.trace_eq_one]

/-- The diagonal of `Xᴴ X`: `r(j, b) = λⱼ Σ_{blk i = b} ‖Uᵢⱼ‖²`. -/
theorem branchGram_diag (blk : ι → β) (ρ : DensityMatrix ι) (j : ι) (b : β) :
    (diagDist (branchGram blk ρ)).prob (j, b) =
      ρ.isHermitian.eigenvalues j *
        ∑ i, if blk i = b then ‖ρ.isHermitian.eigenvectorUnitary.val i j‖ ^ 2 else 0 := by
  simp only [diagDist, branchGram, Matrix.mul_apply, conjTranspose_apply, branchMatrix,
    Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · set u := ρ.isHermitian.eigenvectorUnitary.val i j
    set sq := ((Real.sqrt (ρ.isHermitian.eigenvalues j) : ℝ) : ℂ)
    have : star (u * sq) * (u * sq) = ((ρ.isHermitian.eigenvalues j * ‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [star_mul']
      have e1 : star u * u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have e2 : star sq * sq = ((ρ.isHermitian.eigenvalues j : ℝ) : ℂ) := by
        rw [mul_comm]; exact sqrt_mul_star ρ j
      calc star u * star sq * (u * sq) = (star u * u) * (star sq * sq) := by ring
        _ = _ := by rw [e1, e2]; push_cast; ring
    rw [this, Complex.ofReal_re]
  · simp

theorem unitary_col_norm_sq (ρ : DensityMatrix ι) (j : ι) :
    ∑ i, ‖ρ.isHermitian.eigenvectorUnitary.val i j‖ ^ 2 = 1 := by
  have hU : star ρ.isHermitian.eigenvectorUnitary.val * ρ.isHermitian.eigenvectorUnitary.val = 1 :=
    ρ.isHermitian.eigenvectorUnitary.2.1
  have hent := congrArg Complex.re (congrFun (congrFun hU j) j)
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.one_apply_eq, Complex.re_sum, Complex.one_re] at hent
  rw [← hent]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- The first marginal of `r` is the spectrum of `ρ`. -/
theorem branchGram_fst (blk : ι → β) (ρ : DensityMatrix ι) (j : ι) :
    (fstDist (diagDist (branchGram blk ρ))).prob j = ρ.isHermitian.eigenvalues j := by
  unfold fstDist
  rw [pushDist_fst_prob]
  simp_rw [branchGram_diag]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have : ∀ i, (∑ b, if blk i = b then ‖ρ.isHermitian.eigenvectorUnitary.val i j‖ ^ 2 else 0) =
      ‖ρ.isHermitian.eigenvectorUnitary.val i j‖ ^ 2 := fun i => by
    rw [Finset.sum_ite_eq]; simp
  rw [Finset.sum_congr rfl fun i _ => this i, unitary_col_norm_sq, mul_one]

/-- The second marginal of `r` is the block distribution of `ρ`. -/
theorem branchGram_snd (blk : ι → β) (ρ : DensityMatrix ι) :
    sndDist (diagDist (branchGram blk ρ)) = blockDist blk ρ := by
  ext b
  unfold sndDist
  rw [pushDist_snd_prob, blockDist_eq_pushDist, pushDist_prob, Finset.sum_filter]
  simp_rw [branchGram_diag, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdiag : (diagDist ρ).prob i =
      ∑ j, ρ.isHermitian.eigenvalues j * ‖ρ.isHermitian.eigenvectorUnitary.val i j‖ ^ 2 := by
    simp only [diagDist]
    rw [density_apply_spectral, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    set u := ρ.isHermitian.eigenvectorUnitary.val i j
    have : u * ((ρ.isHermitian.eigenvalues j : ℝ) : ℂ) * star u =
        ((ρ.isHermitian.eigenvalues j * ‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm u, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
    rw [this, Complex.ofReal_re]
  split_ifs with h
  · rw [hdiag]
  · simp

/-- **THEOREM** (a pinching produces at most the label's information).
`S(P ρ) − S(ρ) ≤ H(p)`, `p` the block distribution of `ρ`. -/
theorem vonNeumann_pinch_sub_le (blk : ι → β) (ρ : DensityMatrix ι) :
    vonNeumannEntropy (pinchDensity blk ρ) - vonNeumannEntropy ρ ≤
      shannonEntropy (blockDist blk ρ) := by
  set G := branchGram blk ρ
  have h1 : vonNeumannEntropy (pinchDensity blk ρ) = vonNeumannEntropy G := by
    rw [vonNeumannEntropy_eq_specEntropy, vonNeumannEntropy_eq_specEntropy,
      specEntropy_congr _ (isHermitian_mul_conjTranspose_self (branchMatrix blk ρ))
        (by rw [pinchDensity_mat, branchMatrix_mul_conjTranspose]),
      specEntropy_mul_conjTranspose]
    rfl
  have h2 : vonNeumannEntropy G ≤ shannonEntropy (diagDist G) := by
    rw [← vonNeumann_pinch_id]; exact vonNeumann_pinch_ge _ _
  have h3 := shannonEntropy_le_add_marginals (diagDist G)
  have h4 : shannonEntropy (fstDist (diagDist G)) = vonNeumannEntropy ρ := by
    unfold shannonEntropy vonNeumannEntropy
    exact Finset.sum_congr rfl fun j _ => by rw [branchGram_fst]
  rw [branchGram_snd] at h3
  linarith

/-- **THEOREM** (in bits). The quantum history's count advances at step `k` by at most the label
information of the pinching there, in bits. -/
theorem QuantumHistory.entropyCount_step_le (H : QuantumHistory ι β) (k : ℕ) :
    H.entropyCount.elapsed k (k + 1) ≤ Landauer.shannonEntropyBits (blockDist (H.blk k) (H.pre k)) := by
  rw [H.entropyCount_step]
  exact div_le_div_of_nonneg_right (vonNeumann_pinch_sub_le _ _) (Real.log_pos one_lt_two).le

end Bound

/-! ## On the torus -/

section Torus

open PrimeDuality TimeInfiniteD

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem modePhase_unitary (κ : ι → Nat.Primes →₀ ℤ) (x : PrimeTorus) :
    (diagonal (modePhase κ x))ᴴ * diagonal (modePhase κ x) = 1 := by
  rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; ext i
  simp only [Pi.star_apply, modePhase, RCLike.star_def]
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
  simp

/-- **THEOREM** (the torus instance). Couple a state `ρ` to the prime whole through characters
`κ` and collapse onto the cut `s`. The collapsed state is the label pinching of `ρ` conjugated by
the retained phases; its entropy exceeds `S(ρ)` by at most the label information
`labelInfo s κ`, the information the collapse adds to the record. -/
theorem torus_collapse_entropy_le (s : Finset Nat.Primes) (κ : ι → Nat.Primes →₀ ℤ)
    (ρ : DensityMatrix ι) (x : PrimeTorus) :
    Matrix.of (fun i j => collapse s (fun y => coupledModes κ y ρ.mat i j) x) =
        (unitaryConjDensity (modePhase_unitary κ x) (pinchDensity (labelBlock s κ) ρ)).mat ∧
      vonNeumannEntropy (unitaryConjDensity (modePhase_unitary κ x)
          (pinchDensity (labelBlock s κ) ρ)) - vonNeumannEntropy ρ ≤
        labelInfo s κ (diagDist ρ) := by
  refine ⟨?_, ?_⟩
  · rw [collapse_coupledModes]
    rfl
  · rw [vonNeumann_unitaryConj, labelInfo, labelDist, ← blockDist_eq_pushDist]
    exact vonNeumann_pinch_sub_le _ _

end Torus

/-! ## The quantum history's Clausius relation, proved -/

section Clausius

variable {ι β R : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Fintype R]
  [DecidableEq R]

/-- A quantum history whose pinching labels enter a record (`RecordHistory`) of capacity `|R|`:
the label arriving at step `k` is the block distribution of the state before the pinching. -/
structure RecordedQuantumHistory (bath : ThermalBath) (ι β R : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype β] [DecidableEq β] [Fintype R] [DecidableEq R] where
  /-- The quantum history. -/
  hist : QuantumHistory ι β
  /-- The record of its labels. -/
  record : RecordHistory bath R β
  label_eq : ∀ k, record.label k = blockDist (hist.blk k) (hist.pre k)

namespace RecordedQuantumHistory

variable {bath : ThermalBath} (Q : RecordedQuantumHistory bath ι β R)

theorem entropy_step_le (k : ℕ) :
    vonNeumannEntropy (Q.hist.state (k + 1)) - vonNeumannEntropy (Q.hist.state k) ≤
      shannonEntropy (Q.record.label k) := by
  rw [Q.label_eq, Q.hist.state_succ, ← Q.hist.entropy_pre]
  exact vonNeumann_pinch_sub_le _ _

theorem entropy_le_labelInfo {p q : ℕ} (hpq : p ≤ q) :
    vonNeumannEntropy (Q.hist.state q) - vonNeumannEntropy (Q.hist.state p) ≤
      Q.record.labelInfo p q := by
  induction q, hpq using Nat.le_induction with
  | base => simp [RecordHistory.labelInfo]
  | succ q hpq ih =>
    have := Q.entropy_step_le q
    simp only [RecordHistory.labelInfo, Finset.sum_Ico_succ_top hpq] at ih ⊢
    linarith

/-- **THEOREM** (Clausius for the quantum history, proved). Between steps `p ≤ q`, the heat
exported plus `k_B T` times the record's entropy gain is at least `k_B T` times the von Neumann
entropy produced. -/
theorem quantum_clausius {p q : ℕ} (hpq : p ≤ q) :
    bath.kT * ((vonNeumannEntropy (Q.hist.state q) - vonNeumannEntropy (Q.hist.state p)) -
      (shannonEntropy (Q.record.record q) - shannonEntropy (Q.record.record p))) ≤
      Q.record.heat p q := by
  have h1 := Q.record.heat_ge hpq
  have h2 := Q.entropy_le_labelInfo hpq
  have := bath.kT_pos
  nlinarith

/-- **THEOREM**. The heat falls short of `k_B T ΔS` by at most `k_B T ln |R|`, over any stretch. -/
theorem quantum_clausius_sub_capacity {p q : ℕ} (hpq : p ≤ q) :
    bath.kT * ((vonNeumannEntropy (Q.hist.state q) - vonNeumannEntropy (Q.hist.state p)) -
      Real.log (Fintype.card R : ℝ)) ≤ Q.record.heat p q := by
  have h := Q.quantum_clausius hpq
  have h1 := shannonEntropy_le_log_card (Q.record.record q)
  have h2 := shannonEntropy_nonneg (Q.record.record p)
  have := bath.kT_pos
  nlinarith

/-- **THEOREM** (the reversible ledger is the floor). Once the record is full at step `p`, every
later stretch exports at least the heat of the reversible ledger `quantumHeat`,
`T k_B ΔS_vN`: `δQ ≥ T dS`. -/
theorem quantum_clausius_of_full {ħ : ℝ} (hħ : 0 < ħ) {p q : ℕ} (hpq : p ≤ q)
    (hfull : shannonEntropy (Q.record.record p) = Real.log (Fintype.card R : ℝ)) :
    (Q.hist.quantumHeat bath.hk bath.hT hħ).heat q -
        (Q.hist.quantumHeat bath.hk bath.hT hħ).heat p ≤ Q.record.heat p q := by
  rw [QuantumHistory.quantumHeat_eq]
  have h := Q.quantum_clausius hpq
  have h1 := shannonEntropy_le_log_card (Q.record.record q)
  have hk : bath.T * bath.k = bath.kT := by unfold ThermalBath.kT; ring
  rw [hk]
  have := bath.kT_pos
  nlinarith

/-- **THEOREM** (the quantum heat law, as an inequality from the second law). For a quantum history
whose labels enter a record of capacity `|R|` (fresh labels):
1. each step's count is at most the label information of its pinching, in bits;
2. over every stretch, the heat is at least `k_B T ln 2 ×` (registrations `−` `log₂ |R|`);
3. from the moment the record is full, the heat is at least that of the reversible ledger
   `quantumHeat`: `δQ ≥ T dS`. -/
theorem quantum_heat_law {ħ : ℝ} (hħ : 0 < ħ) :
    (∀ k, Q.hist.entropyCount.elapsed k (k + 1) ≤
        Landauer.shannonEntropyBits (blockDist (Q.hist.blk k) (Q.hist.pre k))) ∧
      (∀ p q, p ≤ q → bath.kT * Real.log 2 *
          (Q.hist.entropyCount.elapsed p q - Real.logb 2 (Fintype.card R : ℝ)) ≤
            Q.record.heat p q) ∧
      (∀ p q, p ≤ q → shannonEntropy (Q.record.record p) = Real.log (Fintype.card R : ℝ) →
        (Q.hist.quantumHeat bath.hk bath.hT hħ).heat q -
          (Q.hist.quantumHeat bath.hk bath.hT hħ).heat p ≤ Q.record.heat p q) := by
  refine ⟨fun k => Q.hist.entropyCount_step_le k, fun p q hpq => ?_,
    fun p q hpq hfull => Q.quantum_clausius_of_full hħ hpq hfull⟩
  have h := Q.quantum_clausius_sub_capacity hpq
  rw [QuantumHistory.entropyCount_elapsed]
  have e : bath.kT * Real.log 2 *
      ((vonNeumannEntropy (Q.hist.state q) - vonNeumannEntropy (Q.hist.state p)) / Real.log 2 -
        Real.logb 2 (Fintype.card R : ℝ)) =
      bath.kT * ((vonNeumannEntropy (Q.hist.state q) - vonNeumannEntropy (Q.hist.state p)) -
        Real.log (Fintype.card R : ℝ)) := by
    rw [Real.logb]; field_simp [(Real.log_pos one_lt_two).ne']
  rw [e]; exact h

end RecordedQuantumHistory

end Clausius

end

end Unification.RegistrationCore

#print axioms Unification.RegistrationCore.specEntropy_mul_conjTranspose
#print axioms Unification.RegistrationCore.specEntropy_diagonal
#print axioms Unification.RegistrationCore.vonNeumann_pinch_id
#print axioms Unification.RegistrationCore.blockDist_eq_pushDist
#print axioms Unification.RegistrationCore.branchMatrix_mul_conjTranspose
#print axioms Unification.RegistrationCore.vonNeumann_pinch_sub_le
#print axioms Unification.RegistrationCore.QuantumHistory.entropyCount_step_le
#print axioms Unification.RegistrationCore.torus_collapse_entropy_le
#print axioms Unification.RegistrationCore.RecordedQuantumHistory.quantum_clausius
#print axioms Unification.RegistrationCore.RecordedQuantumHistory.quantum_clausius_sub_capacity
#print axioms Unification.RegistrationCore.RecordedQuantumHistory.quantum_clausius_of_full
#print axioms Unification.RegistrationCore.RecordedQuantumHistory.quantum_heat_law
