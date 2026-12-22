import Unification.RegistrationHeat.QuantumBound
import Unification.RegistrationHeat.CutRecord

/-!
# Kraus instruments, and the multi-step bound of a quantum history

Standard finite-dimensional formalism (density matrices, von Neumann entropy). The proof is the
`X Xᴴ` argument of `vonNeumann_pinch_sub_le`, with Kraus operators in place of block projectors;
no strong subadditivity of quantum entropy is used.

**One instrument** (`KrausFamily`, `vonNeumann_kraus_sub_le`). For operators `K_b` with
`Σ_b K_bᴴ K_b = 1`, the state `Σ_b K_b ρ K_bᴴ` (`krausDensity`) and the outcome law
`p(b) = tr(K_b ρ K_bᴴ)` (`krausDist`): `S(Σ_b K_b ρ K_bᴴ) − S(ρ) ≤ H(p)`. Proof: `X` with
columns `K_b U √λⱼ eⱼ` (`ρ = U Λ Uᴴ`) has `X Xᴴ = Σ_b K_b ρ K_bᴴ`; `Xᴴ X` has the same
spectral entropy and diagonal `r(j, b) = ((K_b U √Λ)ᴴ (K_b U √Λ))_{jj}`, with marginals `λ`
(completeness) and `p` (cyclicity of the trace); so `S = S(Xᴴ X) ≤ H(r) ≤ H(λ) + H(p)`.

**A quantum history as one instrument** (`QuantumHistory.seqOp`, `seqKraus`). The outcomes
`b₀ … b_{t−1}` of the first `t` steps have the operator `Π_{b_{t−1}} U_{t−1} ⋯ Π_{b₀} U₀`; these
are complete (`seqOp_complete`) and give the state after `t` steps (`state_mat_eq_seq`). Their
law `seqDist t` is the sequential (Lüders) law of the outcomes.
* `entropy_le_seqDist`: `S(ρ_t) − S(ρ₀) ≤ H(b₀, …, b_{t−1})`.
* `seqDist_init`, `seqDist_last`: the law of the first `t` outcomes is the marginal of the law of
  `t + 1`; the outcome of step `t` has the block distribution of the state before that pinching.
* `seqDist_succ`, `seqDist_eq_sum`: `H(b₀ … b_{t−1}) = Σ_{k<t} H(b_k | b₀ … b_{k−1})` (Shannon's
  chain rule, `shannonEntropy_eq_add_condEntropy`).
* `entropy_le_sum_condEntropy`: `S(ρ_t) − S(ρ₀) ≤ Σ_{k<t} H(b_k | b₀ … b_{k−1})`, each term at
  most `H(b_k)`.

So a record that keeps every outcome needs no freshness: the entropy produced is bounded by what
each outcome adds beyond the earlier outcomes. For a record of fixed capacity that keeps a
function of them, `QuantumClausius.lean` proves `H(b_k | f(…)) ≥ H(b_k | b₀ … b_{k−1})` (classical
strong subadditivity, `condEntropy_le_push`) and the model in which a finite cut's memory is that
function (`QuantumCutRecord`).
-/

namespace Unification.RegistrationCore

open MeasurementAsErasure Matrix Landauer Finset
open scoped ComplexOrder MatrixOrder

noncomputable section

section Kraus

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

/-- A family of Kraus operators: `Σ_b K_bᴴ K_b = 1`. -/
structure KrausFamily (ι β : Type*) [Fintype ι] [DecidableEq ι] [Fintype β] where
  /-- The operator of outcome `b`. -/
  op : β → Matrix ι ι ℂ
  complete : ∑ b, (op b)ᴴ * op b = 1

variable (K : KrausFamily ι β) (ρ : DensityMatrix ι)

/-- The matrix `K_b U √Λ`, `ρ = U Λ Uᴴ`. -/
def krausFactor (b : β) : Matrix ι ι ℂ :=
  K.op b * ρ.isHermitian.eigenvectorUnitary.val *
    diagonal (fun j => ((Real.sqrt (ρ.isHermitian.eigenvalues j) : ℝ) : ℂ))

/-- The matrix with columns `K_b U √Λ eⱼ`, indexed by `(j, b)`. -/
def krausBranch : Matrix ι (ι × β) ℂ := fun i x => krausFactor K ρ x.2 i x.1

theorem sqrtDiag_mul_conjTranspose :
    diagonal (fun j => ((Real.sqrt (ρ.isHermitian.eigenvalues j) : ℝ) : ℂ)) *
        (diagonal (fun j => ((Real.sqrt (ρ.isHermitian.eigenvalues j) : ℝ) : ℂ)))ᴴ =
      diagonal (fun j => ((ρ.isHermitian.eigenvalues j : ℝ) : ℂ)) := by
  rw [diagonal_conjTranspose, diagonal_mul_diagonal]
  congr 1; ext j
  exact sqrt_mul_star ρ j

theorem spectral_mat :
    ρ.mat = ρ.isHermitian.eigenvectorUnitary.val *
      diagonal (fun j => ((ρ.isHermitian.eigenvalues j : ℝ) : ℂ)) *
        (ρ.isHermitian.eigenvectorUnitary.val)ᴴ := by
  have hspec : ρ.mat = ρ.isHermitian.eigenvectorUnitary.val *
      diagonal (RCLike.ofReal ∘ ρ.isHermitian.eigenvalues) *
        star ρ.isHermitian.eigenvectorUnitary.val := by
    simpa [Unitary.conjStarAlgAut_apply] using ρ.isHermitian.spectral_theorem
  conv_lhs => rw [hspec]
  rw [star_eq_conjTranspose]
  rfl

omit [DecidableEq ι] in
theorem factor_gram {K U D L : Matrix ι ι ℂ} (h : D * Dᴴ = L) :
    K * U * D * (K * U * D)ᴴ = K * (U * L * Uᴴ) * Kᴴ := by
  rw [conjTranspose_mul, conjTranspose_mul, ← h]
  simp only [Matrix.mul_assoc]

omit [DecidableEq β] in
theorem krausFactor_mul_conjTranspose (b : β) :
    krausFactor K ρ b * (krausFactor K ρ b)ᴴ = K.op b * ρ.mat * (K.op b)ᴴ := by
  unfold krausFactor
  conv_rhs => rw [spectral_mat ρ]
  exact factor_gram (sqrtDiag_mul_conjTranspose ρ)

omit [DecidableEq β] in
theorem krausBranch_mul_conjTranspose :
    krausBranch K ρ * (krausBranch K ρ)ᴴ = ∑ b, K.op b * ρ.mat * (K.op b)ᴴ := by
  ext i k
  rw [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← krausFactor_mul_conjTranspose, Matrix.mul_apply]
  rfl

/-- The state after the instrument: `Σ_b K_b ρ K_bᴴ`. -/
def krausDensity : DensityMatrix ι where
  mat := ∑ b, K.op b * ρ.mat * (K.op b)ᴴ
  posSemidef := by
    rw [← krausBranch_mul_conjTranspose]; exact posSemidef_self_mul_conjTranspose _
  trace_eq_one := by
    rw [Matrix.trace_sum]
    have : ∀ b, (K.op b * ρ.mat * (K.op b)ᴴ).trace = ((K.op b)ᴴ * K.op b * ρ.mat).trace := by
      intro b; rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    simp_rw [this]
    rw [← Matrix.trace_sum, ← Finset.sum_mul, K.complete, Matrix.one_mul, ρ.trace_eq_one]

/-- The outcome distribution `p(b) = tr(K_b ρ K_bᴴ)`. -/
def krausDist : ProbDist β where
  prob b := ((K.op b * ρ.mat * (K.op b)ᴴ).trace).re
  nonneg b := (Complex.nonneg_iff.1
    (ρ.posSemidef.mul_mul_conjTranspose_same (K.op b)).trace_nonneg).1
  sum_eq_one := by
    rw [← Complex.re_sum, ← Matrix.trace_sum]
    change ((krausDensity K ρ).mat.trace).re = 1
    rw [(krausDensity K ρ).trace_eq_one, Complex.one_re]

/-- `Xᴴ X` as a density matrix on (eigen-index, outcome). -/
def krausGram : DensityMatrix (ι × β) where
  mat := (krausBranch K ρ)ᴴ * krausBranch K ρ
  posSemidef := posSemidef_conjTranspose_mul_self _
  trace_eq_one := by
    rw [Matrix.trace_mul_comm, krausBranch_mul_conjTranspose]
    exact (krausDensity K ρ).trace_eq_one

theorem krausGram_diag (j : ι) (b : β) :
    (diagDist (krausGram K ρ)).prob (j, b) =
      (((krausFactor K ρ b)ᴴ * krausFactor K ρ b) j j).re := by
  simp only [diagDist, krausGram, Matrix.mul_apply, conjTranspose_apply, krausBranch]

omit [DecidableEq β] in
theorem sum_factor_gram (Kop : β → Matrix ι ι ℂ) (hK : ∑ b, (Kop b)ᴴ * Kop b = 1)
    (U D : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) :
    ∑ b, (Kop b * U * D)ᴴ * (Kop b * U * D) = Dᴴ * D := by
  have h : ∀ b, (Kop b * U * D)ᴴ * (Kop b * U * D) = (Dᴴ * Uᴴ) * ((Kop b)ᴴ * Kop b) * (U * D) := by
    intro b; simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [Finset.sum_congr rfl (fun b _ => h b), ← Finset.sum_mul, ← Finset.mul_sum, hK,
    Matrix.mul_one]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul]

theorem krausGram_fst (j : ι) :
    (fstDist (diagDist (krausGram K ρ))).prob j = ρ.isHermitian.eigenvalues j := by
  unfold fstDist
  rw [pushDist_fst_prob]
  simp_rw [krausGram_diag]
  rw [← Complex.re_sum]
  have hU : (ρ.isHermitian.eigenvectorUnitary.val)ᴴ * ρ.isHermitian.eigenvectorUnitary.val = 1 :=
    ρ.isHermitian.eigenvectorUnitary.2.1
  have hsum := sum_factor_gram K.op K.complete _
    (diagonal (fun j => ((Real.sqrt (ρ.isHermitian.eigenvalues j) : ℝ) : ℂ))) hU
  have e : ∑ b, ((krausFactor K ρ b)ᴴ * krausFactor K ρ b) j j =
      (∑ b, (krausFactor K ρ b)ᴴ * krausFactor K ρ b) j j := by rw [Matrix.sum_apply]
  rw [e]
  unfold krausFactor
  rw [hsum, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_apply_eq, Pi.star_apply,
    mul_comm, sqrt_mul_star, Complex.ofReal_re]

theorem krausGram_snd : sndDist (diagDist (krausGram K ρ)) = krausDist K ρ := by
  ext b
  unfold sndDist
  rw [pushDist_snd_prob]
  simp_rw [krausGram_diag]
  rw [← Complex.re_sum]
  change (((krausFactor K ρ b)ᴴ * krausFactor K ρ b).trace).re = _
  rw [Matrix.trace_mul_comm, krausFactor_mul_conjTranspose]
  rfl

/-- **THEOREM** (an instrument produces at most its outcome's information). For any family of
Kraus operators, `S(Σ_b K_b ρ K_bᴴ) − S(ρ) ≤ H(p)`, `p(b) = tr(K_b ρ K_bᴴ)`. -/
theorem vonNeumann_kraus_sub_le :
    vonNeumannEntropy (krausDensity K ρ) - vonNeumannEntropy ρ ≤
      shannonEntropy (krausDist K ρ) := by
  set G := krausGram K ρ
  have h1 : vonNeumannEntropy (krausDensity K ρ) = vonNeumannEntropy G := by
    rw [vonNeumannEntropy_eq_specEntropy, vonNeumannEntropy_eq_specEntropy,
      specEntropy_congr _ (isHermitian_mul_conjTranspose_self (krausBranch K ρ))
        (by rw [krausBranch_mul_conjTranspose]; rfl),
      specEntropy_mul_conjTranspose]
    rfl
  have h2 : vonNeumannEntropy G ≤ shannonEntropy (diagDist G) := by
    rw [← vonNeumann_pinch_id]; exact vonNeumann_pinch_ge _ _
  have h3 := shannonEntropy_le_add_marginals (diagDist G)
  have h4 : shannonEntropy (fstDist (diagDist G)) = vonNeumannEntropy ρ := by
    unfold shannonEntropy vonNeumannEntropy
    exact Finset.sum_congr rfl fun j _ => by rw [krausGram_fst]
  rw [krausGram_snd] at h3
  linarith

end Kraus


/-! ## The sequential instrument of a quantum history -/

theorem densityMatrix_ext {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ : DensityMatrix ι}
    (h : ρ.mat = σ.mat) : ρ = σ := by
  cases ρ; cases σ; subst h; rfl

section Sequential

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

/-- The Kraus operator of the outcomes `b₀ … b_{t−1}` of the first `t` steps:
`Π_{b_{t−1}} U_{t−1} ⋯ Π_{b₀} U₀`. -/
def QuantumHistory.seqOp (H : QuantumHistory ι β) : (t : ℕ) → (Fin t → β) → Matrix ι ι ℂ
  | 0, _ => 1
  | t + 1, b => blockProj (H.blk t) (b (Fin.last t)) * H.U t * H.seqOp t (Fin.init b)

variable (H : QuantumHistory ι β)

omit [DecidableEq β] in
theorem sum_fin_succ_fun {M : Type*} [AddCommMonoid M] (t : ℕ) (f : (Fin (t + 1) → β) → M) :
    ∑ b, f b = ∑ c : Fin t → β, ∑ x : β, f (Fin.snoc c x) := by
  rw [← (Fin.snocEquiv (fun _ => β)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem sum_blockProj_sq (blk : ι → β) :
    ∑ x, (blockProj blk x)ᴴ * blockProj blk x = 1 := by
  simp_rw [blockProj_conjTranspose, blockProj_mul_same]
  exact sum_blockProj blk

/-- **THEOREM**. The sequential operators are complete: `Σ_{b⃗} K_{b⃗}ᴴ K_{b⃗} = 1`. -/
theorem QuantumHistory.seqOp_complete (t : ℕ) :
    ∑ b, (H.seqOp t b)ᴴ * H.seqOp t b = 1 := by
  induction t with
  | zero => simp [QuantumHistory.seqOp]
  | succ t ih =>
    rw [sum_fin_succ_fun]
    simp only [QuantumHistory.seqOp, Fin.snoc_last, Fin.init_snoc]
    have h : ∀ (c : Fin t → β) (x : β),
        (blockProj (H.blk t) x * H.U t * H.seqOp t c)ᴴ *
            (blockProj (H.blk t) x * H.U t * H.seqOp t c) =
          ((H.seqOp t c)ᴴ * (H.U t)ᴴ) * ((blockProj (H.blk t) x)ᴴ * blockProj (H.blk t) x) *
            (H.U t * H.seqOp t c) := by
      intro c x; simp only [conjTranspose_mul, Matrix.mul_assoc]
    simp_rw [h]
    have h2 : ∀ c : Fin t → β, ∑ x, ((H.seqOp t c)ᴴ * (H.U t)ᴴ) *
        ((blockProj (H.blk t) x)ᴴ * blockProj (H.blk t) x) * (H.U t * H.seqOp t c) =
        (H.seqOp t c)ᴴ * H.seqOp t c := by
      intro c
      rw [← Finset.sum_mul, ← Finset.mul_sum, sum_blockProj_sq, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (H.U t)ᴴ, H.unitary t, Matrix.one_mul]
    simp_rw [h2]
    exact ih

/-- The sequential instrument of the first `t` steps. -/
def QuantumHistory.seqKraus (t : ℕ) : KrausFamily ι (Fin t → β) :=
  ⟨H.seqOp t, H.seqOp_complete t⟩

/-- **THEOREM**. The state after `t` steps is the sequential instrument applied to `ρ₀`. -/
theorem QuantumHistory.state_mat_eq_seq (t : ℕ) :
    (H.state t).mat = ∑ b, H.seqOp t b * H.ρ₀.mat * (H.seqOp t b)ᴴ := by
  induction t with
  | zero => simp [QuantumHistory.state, QuantumHistory.seqOp]
  | succ t ih =>
    rw [sum_fin_succ_fun]
    simp only [QuantumHistory.seqOp, Fin.snoc_last, Fin.init_snoc]
    change pinch (H.blk t) (unitaryConj (H.U t) (H.state t).mat) = _
    rw [ih, pinch, unitaryConj, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    conv_rhs => rw [conjTranspose_mul, conjTranspose_mul, blockProj_conjTranspose]
    simp only [Matrix.mul_assoc]

/-- The joint law of the outcomes of the first `t` steps:
`p(b₀ … b_{t−1}) = tr(K_{b⃗} ρ₀ K_{b⃗}ᴴ)`. -/
def QuantumHistory.seqDist (t : ℕ) : ProbDist (Fin t → β) := krausDist (H.seqKraus t) H.ρ₀

/-- **THEOREM** (the multi-step bound). Over the first `t` steps the von Neumann entropy produced
is at most the information of the joint law of all `t` outcomes:
`S(ρ_t) − S(ρ₀) ≤ H(b₀, …, b_{t−1})`. No strong subadditivity is used. -/
theorem QuantumHistory.entropy_le_seqDist (t : ℕ) :
    vonNeumannEntropy (H.state t) - vonNeumannEntropy H.ρ₀ ≤ shannonEntropy (H.seqDist t) := by
  have he : H.state t = krausDensity (H.seqKraus t) H.ρ₀ :=
    densityMatrix_ext (H.state_mat_eq_seq t)
  rw [he]
  exact vonNeumann_kraus_sub_le _ _

/-! ## The chain over steps -/

theorem shannonEntropy_push_of_injective {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] [DecidableEq Ω']
    {f : Ω → Ω'} (hf : Function.Injective f) (p : ProbDist Ω) :
    shannonEntropy (pushDist f p) = shannonEntropy p := by
  rw [shannonEntropy_push_eq]
  unfold shannonEntropy
  refine Finset.sum_congr rfl fun x _ => ?_
  have : (pushDist f p).prob (f x) = p.prob x := by
    rw [pushDist_prob]
    have hs : Finset.univ.filter (fun y => f y = f x) = {x} := by
      ext y; simp [hf.eq_iff]
    rw [hs, Finset.sum_singleton]
  rw [this, Real.negMulLog]; ring

theorem shannonEntropy_of_subsingleton {Ω : Type*} [Fintype Ω] [Subsingleton Ω] (p : ProbDist Ω) :
    shannonEntropy p = 0 := by
  have h1 := shannonEntropy_le_log_card p
  have h2 := shannonEntropy_nonneg p
  have hc : Fintype.card Ω ≤ 1 := Fintype.card_le_one_iff_subsingleton.2 inferInstance
  have hc' : (Fintype.card Ω : ℝ) ≤ 1 := by exact_mod_cast hc
  have hpos := p.card_pos_real
  have : Real.log (Fintype.card Ω : ℝ) ≤ 0 := Real.log_nonpos hpos.le hc'
  linarith

theorem trace_sum_blockProj_conj (blk : ι → β) (A : Matrix ι ι ℂ) :
    ∑ x, (blockProj blk x * A * (blockProj blk x)ᴴ).trace = A.trace := by
  have : ∀ x, (blockProj blk x * A * (blockProj blk x)ᴴ).trace =
      ((blockProj blk x)ᴴ * blockProj blk x * A).trace := by
    intro x; rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  simp_rw [this]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, sum_blockProj_sq, Matrix.one_mul]

omit [Fintype β] in
theorem seqOp_snoc (t : ℕ) (c : Fin t → β) (x : β) :
    H.seqOp (t + 1) (Fin.snoc c x) = blockProj (H.blk t) x * H.U t * H.seqOp t c := by
  simp [QuantumHistory.seqOp, Fin.snoc_last, Fin.init_snoc]

theorem seqDist_prob (t : ℕ) (b : Fin t → β) :
    (H.seqDist t).prob b = ((H.seqOp t b * H.ρ₀.mat * (H.seqOp t b)ᴴ).trace).re := rfl

/-- **THEOREM**. The joint law of the first `t + 1` outcomes has the joint law of the first `t`
as its marginal. -/
theorem QuantumHistory.seqDist_init (t : ℕ) :
    pushDist Fin.init (H.seqDist (t + 1)) = H.seqDist t := by
  ext c
  rw [pushDist_prob, Finset.sum_filter, sum_fin_succ_fun]
  simp only [Fin.init_snoc]
  rw [Finset.sum_eq_single c (fun c' _ hc' => by simp [hc']) (by simp)]
  simp only [ite_true]
  simp_rw [seqDist_prob, seqOp_snoc]
  rw [← Complex.re_sum]
  congr 1
  have e : ∀ x, blockProj (H.blk t) x * H.U t * H.seqOp t c * H.ρ₀.mat *
      (blockProj (H.blk t) x * H.U t * H.seqOp t c)ᴴ =
      blockProj (H.blk t) x * unitaryConj (H.U t) (H.seqOp t c * H.ρ₀.mat * (H.seqOp t c)ᴴ) *
        (blockProj (H.blk t) x)ᴴ := by
    intro x; simp only [unitaryConj, conjTranspose_mul, Matrix.mul_assoc]
  simp_rw [e]
  rw [trace_sum_blockProj_conj, unitaryConj_trace (H.unitary t)]

/-- **THEOREM**. The marginal law of the outcome of step `t` is the block distribution of the
state before that pinching. -/
theorem QuantumHistory.seqDist_last (t : ℕ) :
    pushDist (fun b : Fin (t + 1) → β => b (Fin.last t)) (H.seqDist (t + 1)) =
      blockDist (H.blk t) (H.pre t) := by
  ext x
  rw [pushDist_prob, Finset.sum_filter, sum_fin_succ_fun, Finset.sum_comm]
  simp only [Fin.snoc_last]
  rw [Finset.sum_eq_single x (fun x' _ hx' => by simp [hx']) (by simp)]
  simp only [ite_true]
  simp_rw [seqDist_prob, seqOp_snoc]
  rw [← Complex.re_sum, blockDist_prob]
  congr 1
  have e : ∀ c, blockProj (H.blk t) x * H.U t * H.seqOp t c * H.ρ₀.mat *
      (blockProj (H.blk t) x * H.U t * H.seqOp t c)ᴴ =
      blockProj (H.blk t) x * (H.U t * (H.seqOp t c * H.ρ₀.mat * (H.seqOp t c)ᴴ) * (H.U t)ᴴ) *
        blockProj (H.blk t) x := by
    intro c; simp only [conjTranspose_mul, blockProj_conjTranspose, Matrix.mul_assoc]
  simp_rw [e]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
    ← H.state_mat_eq_seq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, blockProj_mul_same]
  rfl

/-- The joint law of (outcomes before step `t`, outcome of step `t`). -/
def QuantumHistory.seqJoint (t : ℕ) : ProbDist ((Fin t → β) × β) :=
  pushDist (fun b : Fin (t + 1) → β => (Fin.init b, b (Fin.last t))) (H.seqDist (t + 1))

theorem QuantumHistory.seqJoint_fst (t : ℕ) : fstDist (H.seqJoint t) = H.seqDist t := by
  unfold fstDist QuantumHistory.seqJoint
  rw [pushDist_pushDist]
  exact H.seqDist_init t

theorem QuantumHistory.seqJoint_snd (t : ℕ) :
    sndDist (H.seqJoint t) = blockDist (H.blk t) (H.pre t) := by
  unfold sndDist QuantumHistory.seqJoint
  rw [pushDist_pushDist]
  exact H.seqDist_last t

/-- **THEOREM** (chain rule over steps). `H(b₀ … b_t) = H(b₀ … b_{t−1}) + H(b_t | b₀ … b_{t−1})`. -/
theorem QuantumHistory.seqDist_succ (t : ℕ) :
    shannonEntropy (H.seqDist (t + 1)) =
      shannonEntropy (H.seqDist t) + condEntropy (H.seqJoint t) := by
  have hinj : Function.Injective (fun b : Fin (t + 1) → β => (Fin.init b, b (Fin.last t))) := by
    intro b b' h
    simp only [Prod.mk.injEq] at h
    rw [← Fin.snoc_init_self b, ← Fin.snoc_init_self b', h.1, h.2]
  rw [← shannonEntropy_push_of_injective hinj, ← H.seqJoint_fst t]
  exact shannonEntropy_eq_add_condEntropy _

theorem QuantumHistory.seqDist_eq_sum (t : ℕ) :
    shannonEntropy (H.seqDist t) = ∑ k ∈ Finset.range t, condEntropy (H.seqJoint k) := by
  induction t with
  | zero => simp [shannonEntropy_of_subsingleton]
  | succ t ih => rw [H.seqDist_succ, ih, Finset.sum_range_succ]

/-- **THEOREM** (correlated labels, quantum, from the history's own outcomes). Over the first `t`
steps, `S(ρ_t) − S(ρ₀) ≤ Σ_{k<t} H(b_k | b₀ … b_{k−1})` for the sequential law of the outcomes,
and each term is at most `H(b_k)`, the information of the label of step `k`. -/
theorem QuantumHistory.entropy_le_sum_condEntropy (t : ℕ) :
    vonNeumannEntropy (H.state t) - vonNeumannEntropy H.ρ₀ ≤
        ∑ k ∈ Finset.range t, condEntropy (H.seqJoint k) ∧
      ∀ k, condEntropy (H.seqJoint k) ≤ shannonEntropy (blockDist (H.blk k) (H.pre k)) := by
  refine ⟨?_, fun k => ?_⟩
  · rw [← H.seqDist_eq_sum]; exact H.entropy_le_seqDist t
  · rw [← H.seqJoint_snd]; exact condEntropy_le _

end Sequential

end

end Unification.RegistrationCore

#print axioms Unification.RegistrationCore.krausFactor_mul_conjTranspose
#print axioms Unification.RegistrationCore.krausBranch_mul_conjTranspose
#print axioms Unification.RegistrationCore.krausGram_fst
#print axioms Unification.RegistrationCore.krausGram_snd
#print axioms Unification.RegistrationCore.vonNeumann_kraus_sub_le
#print axioms Unification.RegistrationCore.QuantumHistory.seqOp_complete
#print axioms Unification.RegistrationCore.QuantumHistory.state_mat_eq_seq
#print axioms Unification.RegistrationCore.QuantumHistory.entropy_le_seqDist
#print axioms Unification.RegistrationCore.QuantumHistory.seqDist_init
#print axioms Unification.RegistrationCore.QuantumHistory.seqDist_last
#print axioms Unification.RegistrationCore.QuantumHistory.seqDist_succ
#print axioms Unification.RegistrationCore.QuantumHistory.seqDist_eq_sum
#print axioms Unification.RegistrationCore.QuantumHistory.entropy_le_sum_condEntropy
