import Unification.RegistrationHeat.QuantumClausius

/-!
# The quantum heat law over a stretch

Header written at the end.
-/

namespace Unification.RegistrationCore

open MeasurementAsErasure Matrix Landauer Finset
open scoped ComplexOrder

noncomputable section

/-! ## Mixtures, and the convexity of what an instrument produces -/

section Mixture

variable {ι β α : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Fintype α]
  [DecidableEq α]

/-- The mixture `Σ_a w(a) σ_a` of density matrices. -/
def mixDensity (w : ProbDist α) (σ : α → DensityMatrix ι) : DensityMatrix ι where
  mat := ∑ a, ((w.prob a : ℝ) : ℂ) • (σ a).mat
  posSemidef := posSemidef_sum _ fun a _ =>
    (σ a).posSemidef.smul (by exact_mod_cast w.nonneg a)
  trace_eq_one := by
    rw [trace_sum]
    simp_rw [trace_smul, (σ _).trace_eq_one, smul_eq_mul, mul_one]
    exact_mod_cast w.sum_eq_one

/-- **NAMED HYPOTHESIS** (convexity of the entropy an instrument produces). For every family of
Kraus operators `K` with outcomes in `β`, every law `w` on `α` and every family of states `σ_a`,
`S(K(Σ w σ)) − S(Σ w σ) ≤ Σ_a w(a) (S(K σ_a) − S(σ_a))`.

This is the concavity of the conditional von Neumann entropy, equivalent to quantum strong
subadditivity (Lieb–Ruskai 1973): with a Stinespring dilation `ρ ↦ V ρ Vᴴ` on system and
environment `E`, `S(K ρ) − S(ρ) = −S(E | system)`, linear in `ρ` inside a concave function. It is a
known theorem; it is not proved here, because quantum strong subadditivity is not in Mathlib or in
this repository. -/
def KrausGainConvex (ι β α : Type*) [Fintype ι] [DecidableEq ι] [Fintype β] [Fintype α] : Prop :=
  ∀ (K : KrausFamily ι β) (w : ProbDist α) (σ : α → DensityMatrix ι),
    vonNeumannEntropy (krausDensity K (mixDensity w σ)) - vonNeumannEntropy (mixDensity w σ) ≤
      ∑ a, w.prob a * (vonNeumannEntropy (krausDensity K (σ a)) - vonNeumannEntropy (σ a))

omit [DecidableEq α] in
/-- **THEOREM** (given `KrausGainConvex`). An instrument applied to a mixture produces at most the
average information of its outcome in each component:
`S(K(Σ w σ)) − S(Σ w σ) ≤ Σ_a w(a) H(p_a)`, `p_a(b) = tr(K_b σ_a K_bᴴ)`. -/
theorem mix_kraus_sub_le (hG : KrausGainConvex ι β α) (K : KrausFamily ι β) (w : ProbDist α)
    (σ : α → DensityMatrix ι) :
    vonNeumannEntropy (krausDensity K (mixDensity w σ)) - vonNeumannEntropy (mixDensity w σ) ≤
      ∑ a, w.prob a * shannonEntropy (krausDist K (σ a)) :=
  (hG K w σ).trans (Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (vonNeumann_kraus_sub_le K (σ a)) (w.nonneg a))

omit [DecidableEq β] in
/-- **THEOREM** (conditional entropy of a mixture of laws). If `J(a, b) = w(a) P_a(b)` with
`w = fstDist J`, then `H(b | a) = Σ_a w(a) H(P_a)`. -/
theorem condEntropy_eq_sum_of_cond (J : ProbDist (α × β)) (P : α → ProbDist β)
    (hJ : ∀ a b, J.prob (a, b) = (fstDist J).prob a * (P a).prob b) :
    condEntropy J = ∑ a, (fstDist J).prob a * shannonEntropy (P a) := by
  unfold condEntropy shannonEntropy
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hJ]
  rcases (ProbDist.nonneg _ a).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · rw [mul_div_cancel_left₀ _ hpos.ne', Real.negMulLog]; ring

end Mixture

/-! ## The branches of a quantum history -/

section Branches

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

namespace QuantumHistory

variable (H : QuantumHistory ι β)

/-- The instrument of step `k`: the unitary `U_k`, then the projector onto block `c`. -/
def stepKraus (k : ℕ) : KrausFamily ι β where
  op c := blockProj (H.blk k) c * H.U k
  complete := by
    have h : ∀ c, (blockProj (H.blk k) c * H.U k)ᴴ * (blockProj (H.blk k) c * H.U k) =
        (H.U k)ᴴ * ((blockProj (H.blk k) c)ᴴ * blockProj (H.blk k) c) * H.U k := by
      intro c; simp only [conjTranspose_mul, Matrix.mul_assoc]
    simp_rw [h]
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_blockProj_sq, Matrix.mul_one, H.unitary k]

/-- **THEOREM**. Step `k` of the history is its step instrument applied to the state. -/
theorem krausDensity_stepKraus (k : ℕ) (ρ : DensityMatrix ι) :
    (krausDensity (H.stepKraus k) ρ).mat = (pinchDensity (H.blk k)
      (unitaryConjDensity (H.unitary k) ρ)).mat := by
  change ∑ c, blockProj (H.blk k) c * H.U k * ρ.mat * (blockProj (H.blk k) c * H.U k)ᴴ =
    ∑ c, blockProj (H.blk k) c * (H.U k * ρ.mat * (H.U k)ᴴ) * blockProj (H.blk k) c
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [conjTranspose_mul, blockProj_conjTranspose]
  simp only [Matrix.mul_assoc]

theorem state_succ_eq_kraus (k : ℕ) :
    H.state (k + 1) = krausDensity (H.stepKraus k) (H.state k) :=
  DensityMatrix.ext (H.krausDensity_stepKraus k (H.state k)).symm

/-- The unnormalised branch of the outcomes `b₀ … b_{k−1}`: `K_b ρ₀ K_bᴴ`. -/
def branchOp (k : ℕ) (b : Fin k → β) : Matrix ι ι ℂ :=
  H.seqOp k b * H.ρ₀.mat * (H.seqOp k b)ᴴ

omit [Fintype β] in
theorem branchOp_posSemidef (k : ℕ) (b : Fin k → β) : (H.branchOp k b).PosSemidef :=
  H.ρ₀.posSemidef.mul_mul_conjTranspose_same _

theorem branchOp_trace (k : ℕ) (b : Fin k → β) :
    (H.branchOp k b).trace = (((H.seqDist k).prob b : ℝ) : ℂ) := by
  have h := (Complex.nonneg_iff.1 (H.branchOp_posSemidef k b).trace_nonneg)
  apply Complex.ext
  · rfl
  · simpa using h.2.symm

theorem branchOp_eq_zero {k : ℕ} {b : Fin k → β} (h : (H.seqDist k).prob b = 0) :
    H.branchOp k b = 0 :=
  ((H.branchOp_posSemidef k b).trace_eq_zero_iff).1 (by rw [branchOp_trace, h]; simp)

/-- The state of the branch `b₀ … b_{k−1}`: `K_b ρ₀ K_bᴴ / p(b)`, and `ρ₀` where `p(b) = 0`. -/
def branch (k : ℕ) (b : Fin k → β) : DensityMatrix ι :=
  if h : (H.seqDist k).prob b = 0 then H.ρ₀ else
    { mat := (((H.seqDist k).prob b)⁻¹ : ℝ) • H.branchOp k b
      posSemidef := (H.branchOp_posSemidef k b).smul (by
        have := (H.seqDist k).nonneg b
        exact_mod_cast (inv_nonneg.2 this))
      trace_eq_one := by
        rw [trace_smul, branchOp_trace, Complex.real_smul, ← Complex.ofReal_mul,
          inv_mul_cancel₀ h, Complex.ofReal_one] }

theorem branch_mat_of_ne {k : ℕ} {b : Fin k → β} (h : (H.seqDist k).prob b ≠ 0) :
    (H.branch k b).mat = (((H.seqDist k).prob b)⁻¹ : ℝ) • H.branchOp k b := by
  unfold branch
  split
  · contradiction
  · rfl

/-- **THEOREM**. The state after `k` steps is the mixture of its branches with the outcomes' law. -/
theorem mixDensity_branch (k : ℕ) : mixDensity (H.seqDist k) (H.branch k) = H.state k := by
  apply DensityMatrix.ext
  change ∑ b, (((H.seqDist k).prob b : ℝ) : ℂ) • (H.branch k b).mat = _
  rw [H.state_mat_eq_seq k]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : (H.seqDist k).prob b = 0
  · rw [h, Complex.ofReal_zero, zero_smul]
    exact (H.branchOp_eq_zero h).symm
  · rw [H.branch_mat_of_ne h, ← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ h, Complex.ofReal_one, one_smul]
    rfl

theorem stepKraus_branchOp (k : ℕ) (b : Fin k → β) (c : β) :
    (H.stepKraus k).op c * H.branchOp k b * ((H.stepKraus k).op c)ᴴ =
      H.branchOp (k + 1) (Fin.snoc b c) := by
  change blockProj (H.blk k) c * H.U k * (H.seqOp k b * H.ρ₀.mat * (H.seqOp k b)ᴴ) *
      (blockProj (H.blk k) c * H.U k)ᴴ = H.seqOp (k + 1) (Fin.snoc b c) * H.ρ₀.mat *
        (H.seqOp (k + 1) (Fin.snoc b c))ᴴ
  rw [seqOp_snoc]
  simp only [conjTranspose_mul, Matrix.mul_assoc]

theorem seqJoint_prob (k : ℕ) (b : Fin k → β) (c : β) :
    (H.seqJoint k).prob (b, c) = (H.seqDist (k + 1)).prob (Fin.snoc b c) := by
  unfold seqJoint
  rw [pushDist_prob]
  have hs : Finset.univ.filter (fun x : Fin (k + 1) → β => (Fin.init x, x (Fin.last k)) = (b, c)) =
      {Fin.snoc b c} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩; rw [← Fin.snoc_init_self x, h1, h2]
    · rintro rfl; simp
  rw [hs, Finset.sum_singleton]

/-- **THEOREM** (the outcome of step `k` in each branch). Where `p(b) > 0`, the law of the outcome
of step `k` in the branch `b` is `p(b, c) / p(b)`. -/
theorem krausDist_branch {k : ℕ} {b : Fin k → β} (h : (H.seqDist k).prob b ≠ 0) (c : β) :
    (krausDist (H.stepKraus k) (H.branch k b)).prob c =
      ((H.seqDist k).prob b)⁻¹ * (H.seqDist (k + 1)).prob (Fin.snoc b c) := by
  change ((_ * (H.branch k b).mat * _).trace).re = _
  rw [H.branch_mat_of_ne h, Matrix.mul_smul, Matrix.smul_mul, trace_smul, stepKraus_branchOp,
    Complex.real_smul, Complex.re_ofReal_mul]
  rfl

/-- **THEOREM**. `H(b_k | b₀ … b_{k−1}) = Σ_b p(b) H(outcome of step k in branch b)`. -/
theorem condEntropy_seqJoint_eq_branch (k : ℕ) :
    condEntropy (H.seqJoint k) =
      ∑ b, (H.seqDist k).prob b * shannonEntropy (krausDist (H.stepKraus k) (H.branch k b)) := by
  rw [condEntropy_eq_sum_of_cond (H.seqJoint k) _ ?_, H.seqJoint_fst]
  intro b c
  rw [H.seqJoint_fst]
  by_cases h : (H.seqDist k).prob b = 0
  · rw [h, zero_mul]
    have h1 := le_pushDist_prob Prod.fst (H.seqJoint k) (b, c)
    change _ ≤ (fstDist (H.seqJoint k)).prob b at h1
    rw [H.seqJoint_fst, h] at h1
    exact le_antisymm h1 ((H.seqJoint k).nonneg _)
  · rw [H.krausDist_branch h, ← mul_assoc, mul_inv_cancel₀ h, one_mul, seqJoint_prob]

/-- **THEOREM** (one step, given `KrausGainConvex`). The entropy produced at step `k` is at most
what its outcome adds beyond all earlier outcomes:
`S(ρ_{k+1}) − S(ρ_k) ≤ H(b_k | b₀ … b_{k−1})`. -/
theorem step_entropy_le (k : ℕ) (hG : KrausGainConvex ι β (Fin k → β)) :
    vonNeumannEntropy (H.state (k + 1)) - vonNeumannEntropy (H.state k) ≤
      condEntropy (H.seqJoint k) := by
  have h := mix_kraus_sub_le hG (H.stepKraus k) (H.seqDist k) (H.branch k)
  rw [H.mixDensity_branch, ← H.state_succ_eq_kraus] at h
  rwa [H.condEntropy_seqJoint_eq_branch]

/-- **THEOREM** (the stretch bound, given `KrausGainConvex` at the steps of the stretch). Between
steps `p ≤ q`, `S(ρ_q) − S(ρ_p) ≤ Σ_{k ∈ [p, q)} H(b_k | b₀ … b_{k−1}) =
H(b_p … b_{q−1} | b₀ … b_{p−1})`. -/
theorem entropy_stretch_le {p q : ℕ} (hpq : p ≤ q)
    (hG : ∀ k ∈ Finset.Ico p q, KrausGainConvex ι β (Fin k → β)) :
    vonNeumannEntropy (H.state q) - vonNeumannEntropy (H.state p) ≤
        ∑ k ∈ Finset.Ico p q, condEntropy (H.seqJoint k) ∧
      ∑ k ∈ Finset.Ico p q, condEntropy (H.seqJoint k) =
        shannonEntropy (H.seqDist q) - shannonEntropy (H.seqDist p) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hpq
    induction n with
    | zero => simp
    | succ n ih =>
      have hG' : ∀ k ∈ Finset.Ico p (p + n), KrausGainConvex ι β (Fin k → β) := fun k hk =>
        hG k (Finset.Ico_subset_Ico_right (by omega) hk)
      have h1 := ih (by omega) hG'
      have h2 := H.step_entropy_le (p + n) (hG _ (by simp))
      rw [← add_assoc, Finset.sum_Ico_succ_top (by omega)]
      linarith
  · rw [H.seqDist_eq_sum, H.seqDist_eq_sum, ← Finset.sum_range_add_sum_Ico _ hpq,
      add_sub_cancel_left]

/-- The label information of the first `p` steps that did not become von Neumann entropy:
`H(b₀ … b_{p−1}) − (S(ρ_p) − S(ρ₀))`. -/
def unpaid (p : ℕ) : ℝ :=
  shannonEntropy (H.seqDist p) - (vonNeumannEntropy (H.state p) - vonNeumannEntropy H.ρ₀)

theorem unpaid_nonneg (p : ℕ) : 0 ≤ H.unpaid p := by
  have := H.entropy_le_seqDist p
  unfold unpaid; linarith

theorem unpaid_zero : H.unpaid 0 = 0 := by
  have : shannonEntropy (H.seqDist 0) = 0 := shannonEntropy_of_subsingleton _
  simp [unpaid, this, QuantumHistory.state]

/-- **THEOREM** (the stretch bound with no hypothesis). Between steps `p ≤ q`,
`S(ρ_q) − S(ρ_p) ≤ H(b_p … b_{q−1} | b₀ … b_{p−1}) + unpaid p`: the stretch bound holds up to the
label information of the first `p` steps that did not become entropy. -/
theorem entropy_stretch_le_add_unpaid {p q : ℕ} (hpq : p ≤ q) :
    vonNeumannEntropy (H.state q) - vonNeumannEntropy (H.state p) ≤
      ∑ k ∈ Finset.Ico p q, condEntropy (H.seqJoint k) + H.unpaid p := by
  have h := H.entropy_le_seqDist q
  have e : ∑ k ∈ Finset.Ico p q, condEntropy (H.seqJoint k) =
      shannonEntropy (H.seqDist q) - shannonEntropy (H.seqDist p) := by
    rw [H.seqDist_eq_sum, H.seqDist_eq_sum, ← Finset.sum_range_add_sum_Ico _ hpq,
      add_sub_cancel_left]
  rw [e]; unfold unpaid; linarith

end QuantumHistory

end Branches

end

end Unification.RegistrationCore
