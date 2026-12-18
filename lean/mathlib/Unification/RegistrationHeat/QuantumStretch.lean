import Unification.RegistrationHeat.QuantumClausius
import Unification.RegistrationHeat.Witness

/-!
# The quantum heat law over a stretch, for a correlated prior, and on the horizon

`QuantumClausius.lean` proved `heat + k_B T ΔH(memory) ≥ k_B T ΔS_vN` for a record fed by a quantum
history's own collapses, from step `0`, with the memory's prior content uncorrelated with the
system. This module treats the three cases it left open.

**The obstruction, exactly.** Over a stretch `[p, q)` the statement needs
`S(ρ_q) − S(ρ_p) ≤ H(b_p … b_{q−1} | b₀ … b_{p−1})`. It is true, and it is not elementary: step by
step it is `S(ρ_{k+1}) − S(ρ_k) ≤ Σ_b p(b) H(b_k | branch b)`, with `ρ_k = Σ_b p(b) σ_b` the
mixture of the branch states (`QuantumHistory.mixDensity_branch`). The per-branch bound is
`vonNeumann_kraus_sub_le`; what joins the branches is that the entropy an instrument produces is
convex in the state, which is the concavity of the conditional von Neumann entropy, equivalent to
quantum strong subadditivity (Lieb–Ruskai 1973). Branch states that overlap, which the previous
module could not handle, are exactly where that convexity is needed. It is not in Mathlib or in
this repository, so it enters as one **NAMED HYPOTHESIS**, `KrausGainConvex`; no counterexample
exists, since it is a known theorem.

**THEOREMS given `KrausGainConvex`.**
* `QuantumHistory.step_entropy_le`, `entropy_stretch_le`: `S(ρ_q) − S(ρ_p) ≤
  Σ_{k∈[p,q)} H(b_k | b₀ … b_{k−1}) = H(b_p … b_{q−1} | b₀ … b_{p−1})`.
* `QuantumCutRecord.quantum_clausius_stretch`: over any stretch, `heat + k_B T ΔH(memory) ≥
  k_B T ΔS_vN`; `quantum_clausius_stretch_of_full`: memory full at `p` ⇒ `heat ≥ k_B T ΔS_vN`.
* `QuantumContinuation.quantum_clausius_second`: a record whose prior content is the record of an
  earlier stretch of the same history obeys the bound on its own stretch.
* `CQCutRecord.quantum_clausius`: a memory whose prior content is correlated with the system
  through a classical–quantum state `Σ_m ν(m) |m⟩⟨m| ⊗ ρ_m` (`CQHistory`) obeys the bound from the
  start, with no mutual-information term (`CQHistory.entropy_le_condLabelInfo`:
  `S(ρ_t) − S(ρ₀) ≤ H(b₀ … b_{t−1} | prior)`).
* `QuantumHorizonStretch.entropy_le_bits`, `heat_ge`, `entropy_le_area`: the horizon's quantum step
  without `start_zero`.

**THEOREMS with no hypothesis.**
* `QuantumHistory.entropy_stretch_le_add_unpaid`, `QuantumCutRecord.quantum_clausius_stretch_unpaid`,
  `QuantumContinuation.quantum_clausius_second_unpaid`, `QuantumHorizonStretch.entropy_le_bits_add_unpaid`:
  the stretch bounds hold up to `unpaid p = H(b₀ … b_{p−1}) − (S(ρ_p) − S(ρ₀)) ≥ 0`, the label
  information of the first `p` steps that did not become entropy; `unpaid 0 = 0`.
* `QuantumContinuation.quantum_clausius_composite`: the two stretches together from the start.
* `QuantumCutRecord.condInfo_le_card`, `QuantumHorizonStretch.bits_le`: a quantum cut on `ℂ^V`
  absorbs at most `ln |V|` per step, so a pencil of `q − p` steps carries `ln 2 · bits ≤
  (q − p) ln |V|`.
* `WitnessData.quantumStretch`, `quantumStretch_entropy`: the witness's horizon cut (Witness.lean)
  is realised by quantum cuts, one per null generator, on `ℂ^β` with `β` the pencil's label type:
  `|ψ⟩`, `ψ = (√ν_k(i))ᵢ`, pinched in its own basis. The entropy produced is exactly
  `ln 2 · bits = ln 2 σ δA(k) > 0`: the bound is attained.
* `WitnessData.not_quantumHorizonCut`: obstruction. No `QuantumHorizonCut` of the witness's cut on one
  fixed `ℂ^V` exists: its pencils are one step, and its bits `t² σ δA(k)` on `t k` are unbounded on
  the null cone. That is why `QuantumHorizonStretch` lets `V` depend on the generator;
  `QuantumHorizonCut.toStretch` embeds the old structure.

**NOT SHOWN.** `KrausGainConvex` itself (quantum strong subadditivity). The stretch bound and the
correlated-prior bound without it, beyond the `unpaid` form. A prior correlated with the system in a
way that is not a classical–quantum state; `mutualInfo_term_needed` shows that a free joint law of
record and label needs the mutual-information term.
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

/-! ## The record over a stretch, and two records spliced -/

section Record

variable {ι β M : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Fintype M]
  [DecidableEq M]

namespace QuantumCutRecord

variable {bath : ThermalBath} (Q : QuantumCutRecord bath ι β M)

/-- **THEOREM** (given `KrausGainConvex` on the stretch). Between steps `p ≤ q`,
`S(ρ_q) − S(ρ_p) ≤ Σ_{k ∈ [p, q)} H(b_k | memory_k)`. -/
theorem entropy_stretch_le_condInfo {p q : ℕ} (hpq : p ≤ q)
    (hG : ∀ k ∈ Finset.Ico p q, KrausGainConvex ι β (Fin k → β)) :
    vonNeumannEntropy (Q.hist.state q) - vonNeumannEntropy (Q.hist.state p) ≤
      Q.toHistory.condInfo p q :=
  (Q.hist.entropy_stretch_le hpq hG).1.trans (Finset.sum_le_sum fun k _ =>
    Q.hist.condEntropy_seqJoint_le_recJoint Q.init Q.u k)

/-- **THEOREM** (quantum Clausius over a stretch, given `KrausGainConvex` on the stretch). Between
steps `p ≤ q`, `heat + k_B T ΔH(memory) ≥ k_B T ΔS_vN`. No mutual-information term, and the memory
at `p` may be correlated with the system through the outcomes before `p`. -/
theorem quantum_clausius_stretch {p q : ℕ} (hpq : p ≤ q)
    (hG : ∀ k ∈ Finset.Ico p q, KrausGainConvex ι β (Fin k → β)) :
    bath.kT * ((vonNeumannEntropy (Q.hist.state q) - vonNeumannEntropy (Q.hist.state p)) -
      (shannonEntropy (Q.toHistory.record q) - shannonEntropy (Q.toHistory.record p))) ≤
      Q.toHistory.heat p q := by
  have h1 := Q.toHistory.heat_ge hpq
  have h2 := Q.entropy_stretch_le_condInfo hpq hG
  have := bath.kT_pos
  nlinarith

/-- **THEOREM** (the full record over a stretch, given `KrausGainConvex` on the stretch). If the
memory is full at step `p`, `H(memory_p) = ln |M|`, then `heat ≥ k_B T (S(ρ_q) − S(ρ_p))`. -/
theorem quantum_clausius_stretch_of_full {p q : ℕ} (hpq : p ≤ q)
    (hG : ∀ k ∈ Finset.Ico p q, KrausGainConvex ι β (Fin k → β))
    (hfull : shannonEntropy (Q.toHistory.record p) = Real.log (Fintype.card M : ℝ)) :
    bath.kT * (vonNeumannEntropy (Q.hist.state q) - vonNeumannEntropy (Q.hist.state p)) ≤
      Q.toHistory.heat p q := by
  have h := Q.quantum_clausius_stretch hpq hG
  have h1 := shannonEntropy_le_log_card (Q.toHistory.record q)
  have := bath.kT_pos
  rw [hfull] at h
  nlinarith

/-- **THEOREM** (quantum Clausius over a stretch, no hypothesis). Between steps `p ≤ q`,
`heat + k_B T ΔH(memory) ≥ k_B T (ΔS_vN − unpaid p)`, where `unpaid p ≥ 0` is the label information
of the first `p` steps that did not become entropy, and `unpaid 0 = 0`. -/
theorem quantum_clausius_stretch_unpaid {p q : ℕ} (hpq : p ≤ q) :
    bath.kT * ((vonNeumannEntropy (Q.hist.state q) - vonNeumannEntropy (Q.hist.state p)) -
      Q.hist.unpaid p -
      (shannonEntropy (Q.toHistory.record q) - shannonEntropy (Q.toHistory.record p))) ≤
      Q.toHistory.heat p q := by
  have h1 := Q.toHistory.heat_ge hpq
  have h2 := Q.hist.entropy_stretch_le_add_unpaid hpq
  have h3 : ∑ k ∈ Finset.Ico p q, condEntropy (Q.hist.seqJoint k) ≤ Q.toHistory.condInfo p q :=
    Finset.sum_le_sum fun k _ => Q.hist.condEntropy_seqJoint_le_recJoint Q.init Q.u k
  have := bath.kT_pos
  nlinarith

end QuantumCutRecord

/-- The update of a record that follows `u₁` before step `p` and `u₂` from step `p` on. -/
def spliceU (p : ℕ) (u₁ u₂ : ℕ → M → β → M) : ℕ → M → β → M :=
  fun k => if k < p then u₁ k else u₂ k

omit [Fintype β] [DecidableEq β] [Fintype M] [DecidableEq M] in
theorem cutMemAt_congr {u u' : ℕ → M → β → M} {k : ℕ} (h : ∀ j < k, u j = u' j) :
    cutMemAt u k = cutMemAt u' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext m b
    rw [cutMemAt_succ, cutMemAt_succ, ih fun j hj => h j (by omega), h k (by omega)]

theorem recJoint_congr (H : QuantumHistory ι β) (ν : ProbDist M) {u u' : ℕ → M → β → M} {k : ℕ}
    (h : ∀ j < k, u j = u' j) : H.recJoint ν u k = H.recJoint ν u' k := by
  unfold QuantumHistory.recJoint; rw [cutMemAt_congr h]

theorem recLaw_congr (H : QuantumHistory ι β) (ν : ProbDist M) {u u' : ℕ → M → β → M} {k : ℕ}
    (h : ∀ j < k, u j = u' j) : H.recLaw ν u k = H.recLaw ν u' k := by
  unfold QuantumHistory.recLaw; rw [cutMemAt_congr h]

omit [Fintype β] [DecidableEq β] [Fintype M] [DecidableEq M] in
theorem spliceU_lt {p : ℕ} {u₁ u₂ : ℕ → M → β → M} {k : ℕ} (hk : k < p) :
    spliceU p u₁ u₂ k = u₁ k := ite_eq_left hk

/-- **A record continued over a second stretch** (NAMED HYPOTHESIS: the second-law processes of
the second stretch). `Q` registers the history from step `0`; from step `p` on the same memory is
updated by `u₂`, so its content at `p` is the record of the first stretch, a function of the
initial content and of the outcomes `b₀ … b_{p−1}`, and is correlated with the system. At every
step `k ≥ p` a second-law process takes the derived law of (memory, outcome) to the updated
memory. -/
structure QuantumContinuation {bath : ThermalBath} (Q : QuantumCutRecord bath ι β M) (p : ℕ) where
  /-- The update from step `p` on. -/
  u₂ : ℕ → M → β → M
  /-- The process carrying out step `k ≥ p`. -/
  proc₂ : ℕ → ThermodynamicProcess (Ω := M × β) bath
  initial_eq : ∀ k, p ≤ k → (proc₂ k).initial = Q.hist.recJoint Q.init (spliceU p Q.u u₂) k
  final_eq : ∀ k, p ≤ k →
    (proc₂ k).final = (Q.hist.recLaw Q.init (spliceU p Q.u u₂) (k + 1)).prod
      (ProbDist.pointMass Q.slot)

namespace QuantumContinuation

variable {bath : ThermalBath} {Q : QuantumCutRecord bath ι β M} {p : ℕ} (C : QuantumContinuation Q p)

/-- The two stretches as one record: a `QuantumCutRecord` with the spliced update. -/
def compose : QuantumCutRecord bath ι β M where
  hist := Q.hist
  init := Q.init
  u := spliceU p Q.u C.u₂
  slot := Q.slot
  proc k := if k < p then Q.proc k else C.proc₂ k
  initial_eq k := by
    by_cases hk : k < p
    · rw [ite_eq_left hk, Q.initial_eq k]
      exact recJoint_congr _ _ fun j hj => (spliceU_lt (by omega)).symm
    · rw [ite_eq_right hk]; exact C.initial_eq k (by omega)
  final_eq k := by
    by_cases hk : k < p
    · rw [ite_eq_left hk, Q.final_eq k]
      congr 1
      exact recLaw_congr _ _ fun j hj => (spliceU_lt (by omega)).symm
    · rw [ite_eq_right hk]; exact C.final_eq k (by omega)

/-- The heat of the second stretch. -/
def heat₂ (q : ℕ) : ℝ := ∑ k ∈ Finset.Ico p q, (C.proc₂ k).heat

theorem compose_heat_first : C.compose.toHistory.heat 0 p = Q.toHistory.heat 0 p := by
  unfold CorrRecordHistory.heat
  refine Finset.sum_congr rfl fun k hk => ?_
  change (if k < p then Q.proc k else C.proc₂ k).heat = (Q.proc k).heat
  rw [ite_eq_left (Finset.mem_Ico.1 hk).2]

theorem compose_heat_second (q : ℕ) : C.compose.toHistory.heat p q = C.heat₂ q := by
  unfold CorrRecordHistory.heat heat₂
  refine Finset.sum_congr rfl fun k hk => ?_
  change (if k < p then Q.proc k else C.proc₂ k).heat = (C.proc₂ k).heat
  rw [ite_eq_right (by have := (Finset.mem_Ico.1 hk).1; omega)]

/-- **THEOREM**. Up to step `p` the composite's memory is the first record's memory. -/
theorem compose_record_le {k : ℕ} (hk : k ≤ p) : C.compose.toHistory.record k = Q.toHistory.record k := by
  rw [QuantumCutRecord.toHistory_record, QuantumCutRecord.toHistory_record]
  exact recLaw_congr _ _ fun j hj => spliceU_lt (by omega)

/-- **THEOREM** (the two stretches together, from the start, no hypothesis). For `p ≤ q`:
`heat₁[0, p) + heat₂[p, q) + k_B T (H(memory_q) − H(ν)) ≥ k_B T (S(ρ_q) − S(ρ₀))`. -/
theorem quantum_clausius_composite {q : ℕ} (hpq : p ≤ q) :
    bath.kT * ((vonNeumannEntropy (Q.hist.state q) - vonNeumannEntropy Q.hist.ρ₀) -
      (shannonEntropy (C.compose.toHistory.record q) - shannonEntropy Q.init)) ≤
      Q.toHistory.heat 0 p + C.heat₂ q := by
  have h := C.compose.quantum_clausius q
  have e : C.compose.toHistory.heat 0 q = C.compose.toHistory.heat 0 p +
      C.compose.toHistory.heat p q := by
    unfold CorrRecordHistory.heat
    rw [Finset.sum_Ico_consecutive _ (Nat.zero_le p) hpq]
  rw [e, compose_heat_first, compose_heat_second] at h
  exact h

/-- **THEOREM** (the second stretch alone, given `KrausGainConvex` on it). For `p ≤ q`, a record
whose content at `p` is the record of the first stretch obeys
`heat₂[p, q) + k_B T (H(memory_q) − H(memory_p)) ≥ k_B T (S(ρ_q) − S(ρ_p))`. No
mutual-information term for the correlation of the memory at `p` with the system. -/
theorem quantum_clausius_second {q : ℕ} (hpq : p ≤ q)
    (hG : ∀ k ∈ Finset.Ico p q, KrausGainConvex ι β (Fin k → β)) :
    bath.kT * ((vonNeumannEntropy (Q.hist.state q) - vonNeumannEntropy (Q.hist.state p)) -
      (shannonEntropy (C.compose.toHistory.record q) - shannonEntropy (Q.toHistory.record p))) ≤
      C.heat₂ q := by
  have h := C.compose.quantum_clausius_stretch hpq hG
  rw [compose_heat_second, C.compose_record_le le_rfl] at h
  exact h

/-- **THEOREM** (the second stretch alone, no hypothesis). For `p ≤ q`,
`heat₂[p, q) + k_B T (H(memory_q) − H(memory_p)) ≥ k_B T (S(ρ_q) − S(ρ_p) − unpaid p)`. -/
theorem quantum_clausius_second_unpaid {q : ℕ} (hpq : p ≤ q) :
    bath.kT * ((vonNeumannEntropy (Q.hist.state q) - vonNeumannEntropy (Q.hist.state p)) -
      Q.hist.unpaid p -
      (shannonEntropy (C.compose.toHistory.record q) - shannonEntropy (Q.toHistory.record p))) ≤
      C.heat₂ q := by
  have h := C.compose.quantum_clausius_stretch_unpaid hpq
  rw [compose_heat_second, C.compose_record_le le_rfl] at h
  exact h

end QuantumContinuation

end Record

/-! ## A prior content correlated with the system through a state -/

section CQ

theorem pushDist_prob_of_injective {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] [DecidableEq Ω']
    {f : Ω → Ω'} (hf : Function.Injective f) (p : ProbDist Ω) (x : Ω) :
    (pushDist f p).prob (f x) = p.prob x := by
  rw [pushDist_prob]
  have hs : Finset.univ.filter (fun y => f y = f x) = {x} := by
    ext y; simp [hf.eq_iff]
  rw [hs, Finset.sum_singleton]

theorem fstDist_eq_of_cond {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (J : ProbDist (α × β)) (w : ProbDist α) (P : α → ProbDist β)
    (hJ : ∀ a b, J.prob (a, b) = w.prob a * (P a).prob b) : fstDist J = w := by
  ext a
  unfold fstDist
  rw [pushDist_fst_prob]
  simp_rw [hJ]
  rw [← Finset.mul_sum, (P a).sum_eq_one, mul_one]

variable {ι β M : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Fintype M]
  [DecidableEq M]

/-- **A prior content correlated with the system through a state.** With probability `ν(m)` the
prior content is `m` and the system is in `ρ m`: the classical–quantum state
`Σ_m ν(m) |m⟩⟨m| ⊗ ρ m`. The unitaries and blocks of the history are fixed. -/
structure CQHistory (M ι β : Type*) [Fintype M] [Fintype ι] [DecidableEq ι] where
  ν : ProbDist M
  ρ : M → DensityMatrix ι
  U : ℕ → Matrix ι ι ℂ
  unitary : ∀ k, (U k)ᴴ * U k = 1
  blk : ℕ → ι → β

namespace CQHistory

variable (Q : CQHistory M ι β)

/-- The history given the prior content `m`. -/
def comp (m : M) : QuantumHistory ι β := ⟨Q.ρ m, Q.U, Q.unitary, Q.blk⟩

/-- The history of the system's state `Σ_m ν(m) ρ m`. -/
def mixed : QuantumHistory ι β := ⟨mixDensity Q.ν Q.ρ, Q.U, Q.unitary, Q.blk⟩

omit [Fintype β] [DecidableEq M] in
theorem seqOp_comp (m : M) (k : ℕ) : (Q.comp m).seqOp k = Q.mixed.seqOp k := by
  induction k with
  | zero => rfl
  | succ k ih => funext b; simp only [QuantumHistory.seqOp, ih]; rfl

/-- The joint law of (prior content, outcomes of the first `k` steps). -/
def law (k : ℕ) : ProbDist (M × (Fin k → β)) where
  prob x := Q.ν.prob x.1 * ((Q.comp x.1).seqDist k).prob x.2
  nonneg x := mul_nonneg (Q.ν.nonneg _) (ProbDist.nonneg _ _)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ProbDist.sum_eq_one, mul_one]
    exact Q.ν.sum_eq_one

omit [DecidableEq M] in
/-- **THEOREM**. The system's state after `k` steps is the mixture, over (prior content, outcomes),
of the branches. -/
theorem mixDensity_law_branch (k : ℕ) :
    mixDensity (Q.law k) (fun x => (Q.comp x.1).branch k x.2) = Q.mixed.state k := by
  apply DensityMatrix.ext
  change ∑ x : M × (Fin k → β), (((Q.ν.prob x.1 * ((Q.comp x.1).seqDist k).prob x.2 : ℝ)) : ℂ) •
    ((Q.comp x.1).branch k x.2).mat = _
  rw [Fintype.sum_prod_type, Q.mixed.state_mat_eq_seq k]
  have hm : ∀ m : M, ∑ b : Fin k → β, ((Q.ν.prob m * ((Q.comp m).seqDist k).prob b : ℝ) : ℂ) •
      ((Q.comp m).branch k b).mat =
      ((Q.ν.prob m : ℝ) : ℂ) • ∑ b, Q.mixed.seqOp k b * (Q.ρ m).mat * (Q.mixed.seqOp k b)ᴴ := by
    intro m
    have h := congrArg DensityMatrix.mat ((Q.comp m).mixDensity_branch k)
    change ∑ b, (((Q.comp m).seqDist k).prob b : ℂ) • ((Q.comp m).branch k b).mat = _ at h
    rw [(Q.comp m).state_mat_eq_seq k, Q.seqOp_comp m k] at h
    change _ = ((Q.ν.prob m : ℝ) : ℂ) • ∑ b, Q.mixed.seqOp k b * (Q.comp m).ρ₀.mat *
      (Q.mixed.seqOp k b)ᴴ
    rw [← h, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_smul, Complex.ofReal_mul]
  simp_rw [hm]
  change _ = ∑ b, Q.mixed.seqOp k b * (∑ m, ((Q.ν.prob m : ℝ) : ℂ) • (Q.ρ m).mat) *
    (Q.mixed.seqOp k b)ᴴ
  simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

omit [DecidableEq M] in
/-- **THEOREM** (one step, correlated prior, given `KrausGainConvex`). The entropy produced at
step `k` is at most what its outcome adds beyond the prior content and all earlier outcomes:
`S(ρ_{k+1}) − S(ρ_k) ≤ Σ_m ν(m) H(b_k | b₀ … b_{k−1}; prior m)`. -/
theorem step_entropy_le (k : ℕ) (hG : KrausGainConvex ι β (M × (Fin k → β))) :
    vonNeumannEntropy (Q.mixed.state (k + 1)) - vonNeumannEntropy (Q.mixed.state k) ≤
      ∑ m, Q.ν.prob m * condEntropy ((Q.comp m).seqJoint k) := by
  have h := mix_kraus_sub_le hG (Q.mixed.stepKraus k) (Q.law k)
    (fun x => (Q.comp x.1).branch k x.2)
  rw [Q.mixDensity_law_branch, ← Q.mixed.state_succ_eq_kraus] at h
  refine h.trans (le_of_eq ?_)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [(Q.comp m).condEntropy_seqJoint_eq_branch k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  change Q.ν.prob m * ((Q.comp m).seqDist k).prob b *
    shannonEntropy (krausDist ((Q.comp m).stepKraus k) ((Q.comp m).branch k b)) = _
  ring

/-- The outcomes' information given the prior content: `H(b₀ … b_{t−1} | m) = Σ_m ν(m) H_m(b₀ … b_{t−1})`. -/
def condLabelInfo (t : ℕ) : ℝ := ∑ m, Q.ν.prob m * shannonEntropy ((Q.comp m).seqDist t)

omit [DecidableEq M] in
/-- **THEOREM** (correlated prior, given `KrausGainConvex` at every step). From the start,
`S(ρ_t) − S(ρ₀) ≤ H(b₀ … b_{t−1} | prior content)`. -/
theorem entropy_le_condLabelInfo (t : ℕ)
    (hG : ∀ k < t, KrausGainConvex ι β (M × (Fin k → β))) :
    vonNeumannEntropy (Q.mixed.state t) - vonNeumannEntropy Q.mixed.ρ₀ ≤ Q.condLabelInfo t := by
  induction t with
  | zero =>
    have : Q.condLabelInfo 0 = 0 := by
      unfold condLabelInfo
      simp [shannonEntropy_of_subsingleton]
    rw [this]; simp [QuantumHistory.state]
  | succ t ih =>
    have h1 := ih fun k hk => hG k (by omega)
    have h2 := Q.step_entropy_le t (hG t (by omega))
    have e : Q.condLabelInfo (t + 1) = Q.condLabelInfo t +
        ∑ m, Q.ν.prob m * condEntropy ((Q.comp m).seqJoint t) := by
      unfold condLabelInfo
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [(Q.comp m).seqDist_succ]; ring
    rw [e]; linarith

/-- The joint law of ((prior content, earlier outcomes), outcome of step `k`). -/
def fullJoint (k : ℕ) : ProbDist ((M × (Fin k → β)) × β) :=
  pushDist (fun x : M × (Fin (k + 1) → β) => ((x.1, Fin.init x.2), x.2 (Fin.last k))) (Q.law (k + 1))

omit [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Fintype M] [DecidableEq M] in
theorem fullJoint_inj (k : ℕ) : Function.Injective
    (fun x : M × (Fin (k + 1) → β) => ((x.1, Fin.init x.2), x.2 (Fin.last k))) := by
  rintro ⟨m, b⟩ ⟨m', b'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨⟨rfl, h1⟩, h2⟩ := h
  rw [← Fin.snoc_init_self b, ← Fin.snoc_init_self b', h1, h2]

/-- **THEOREM**. `H(b_k | prior, b₀ … b_{k−1}) = Σ_m ν(m) H_m(b_k | b₀ … b_{k−1})`. -/
theorem condEntropy_fullJoint (k : ℕ) :
    condEntropy (Q.fullJoint k) = ∑ m, Q.ν.prob m * condEntropy ((Q.comp m).seqJoint k) := by
  set P : M × (Fin k → β) → ProbDist β :=
    fun x => krausDist ((Q.comp x.1).stepKraus k) ((Q.comp x.1).branch k x.2) with hP
  have hJ : ∀ x c, (Q.fullJoint k).prob (x, c) = (Q.law k).prob x * (P x).prob c := by
    rintro ⟨m, b⟩ c
    have e := pushDist_prob_of_injective (fullJoint_inj (M := M) (β := β) k) (Q.law (k + 1)) (m, Fin.snoc b c)
    simp only [Fin.init_snoc, Fin.snoc_last] at e
    unfold fullJoint
    rw [e]
    change Q.ν.prob m * ((Q.comp m).seqDist (k + 1)).prob (Fin.snoc b c) =
      Q.ν.prob m * ((Q.comp m).seqDist k).prob b * (P (m, b)).prob c
    by_cases h : ((Q.comp m).seqDist k).prob b = 0
    · rw [h, mul_zero, zero_mul]
      have h1 := le_pushDist_prob Prod.fst ((Q.comp m).seqJoint k) (b, c)
      change _ ≤ (fstDist ((Q.comp m).seqJoint k)).prob b at h1
      rw [(Q.comp m).seqJoint_fst, h, QuantumHistory.seqJoint_prob] at h1
      rw [le_antisymm h1 (ProbDist.nonneg _ _), mul_zero]
    · rw [hP]
      simp only
      rw [(Q.comp m).krausDist_branch h, mul_assoc, ← mul_assoc _ (_⁻¹), mul_inv_cancel₀ h,
        one_mul]
  have hf := fstDist_eq_of_cond _ _ _ hJ
  rw [condEntropy_eq_sum_of_cond _ P (by rw [hf]; exact hJ), hf, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [(Q.comp m).condEntropy_seqJoint_eq_branch k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  change Q.ν.prob m * ((Q.comp m).seqDist k).prob b * shannonEntropy (P (m, b)) = _
  ring

/-- The joint law of (memory, outcome) at step `k`, for a memory that starts with the prior
content and absorbs each outcome by `u`. -/
def memJoint (u : ℕ → M → β → M) (k : ℕ) : ProbDist (M × β) :=
  pushDist (fun y : (M × (Fin k → β)) × β => (cutMemAt u k y.1.1 y.1.2, y.2)) (Q.fullJoint k)

omit [DecidableEq M] in
theorem law_init (k : ℕ) [DecidableEq M] :
    pushDist (fun x : M × (Fin (k + 1) → β) => (x.1, Fin.init x.2)) (Q.law (k + 1)) = Q.law k := by
  ext ⟨m, b⟩
  rw [pushDist_prob, Finset.sum_filter, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single m]
  · change ∑ b' : Fin (k + 1) → β, (if (m, Fin.init b') = (m, b) then
        Q.ν.prob m * ((Q.comp m).seqDist (k + 1)).prob b' else 0) =
      Q.ν.prob m * ((Q.comp m).seqDist k).prob b
    rw [← (Q.comp m).seqDist_init k, pushDist_prob, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    by_cases h : Fin.init b' = b
    · simp [h]
    · have : (m, Fin.init b') ≠ (m, b) := fun e => h (Prod.mk.inj e).2
      simp [h, this]
  · intro m' _ hm'
    refine Finset.sum_eq_zero fun b' _ => ?_
    have : (m', Fin.init b') ≠ (m, b) := fun e => hm' (Prod.mk.inj e).1
    simp [this]
  · simp

/-- **THEOREM**. The memory's law at step `k + 1` is the image of (memory, outcome) at step `k`
under the update. -/
theorem memJoint_succ (u : ℕ → M → β → M) (k : ℕ) :
    fstDist (Q.memJoint u (k + 1)) = pushDist (fun p : M × β => u k p.1 p.2) (Q.memJoint u k) := by
  have hL : fstDist (Q.memJoint u (k + 1)) =
      pushDist (fun x : M × (Fin (k + 1) → β) => cutMemAt u (k + 1) x.1 x.2) (Q.law (k + 1)) := by
    conv_rhs => rw [← Q.law_init (k + 1)]
    unfold memJoint fullJoint fstDist
    simp only [pushDist_pushDist]
    rfl
  have hR : pushDist (fun p : M × β => u k p.1 p.2) (Q.memJoint u k) =
      pushDist (fun x : M × (Fin (k + 1) → β) => cutMemAt u (k + 1) x.1 x.2) (Q.law (k + 1)) := by
    unfold memJoint fullJoint
    simp only [pushDist_pushDist]
    rfl
  rw [hL, hR]

/-- **THEOREM** (the memory knows no more than the prior and the earlier outcomes).
`H(b_k | prior, b₀ … b_{k−1}) ≤ H(b_k | memory_k)`. -/
theorem condEntropy_fullJoint_le_memJoint (u : ℕ → M → β → M) (k : ℕ) :
    condEntropy (Q.fullJoint k) ≤ condEntropy (Q.memJoint u k) :=
  condEntropy_le_push (Q.fullJoint k) (fun a : M × (Fin k → β) => cutMemAt u k a.1 a.2)

end CQHistory

/-- **NAMED HYPOTHESIS: the record of a correlated prior.** A memory whose content before step `0`
is the prior content `m` of a `CQHistory` (so the memory is correlated with the system), updated by
`u k` at step `k`; at every step one second-law process takes the derived law of (memory, outcome)
to the updated memory, the outcome's carrier left at `slot`. -/
structure CQCutRecord (bath : ThermalBath) (M ι β : Type*) [Fintype ι] [DecidableEq ι] [Fintype β]
    [DecidableEq β] [Fintype M] [DecidableEq M] where
  cq : CQHistory M ι β
  u : ℕ → M → β → M
  slot : β
  proc : ℕ → ThermodynamicProcess (Ω := M × β) bath
  initial_eq : ∀ k, (proc k).initial = cq.memJoint u k
  final_eq : ∀ k, (proc k).final = (fstDist (cq.memJoint u (k + 1))).prod (ProbDist.pointMass slot)

namespace CQCutRecord

variable {bath : ThermalBath} (R : CQCutRecord bath M ι β)

/-- The registrations as a record history with correlated labels. -/
def toHistory : CorrRecordHistory bath M β where
  joint := R.cq.memJoint R.u
  absorb k p := R.u k p.1 p.2
  slot := R.slot
  proc := R.proc
  initial_eq := R.initial_eq
  final_eq := R.final_eq
  rec_succ k := R.cq.memJoint_succ R.u k

/-- **THEOREM** (quantum Clausius with a prior correlated through a state, given
`KrausGainConvex` at every step). From the start to step `t`,
`heat + k_B T ΔH(memory) ≥ k_B T ΔS_vN`, where `ΔS_vN` is the entropy produced in the system's
state `Σ_m ν(m) ρ m`. No mutual-information term, although the memory is correlated with the
system from the start. -/
theorem quantum_clausius (t : ℕ) (hG : ∀ k < t, KrausGainConvex ι β (M × (Fin k → β))) :
    bath.kT * ((vonNeumannEntropy (R.cq.mixed.state t) - vonNeumannEntropy R.cq.mixed.ρ₀) -
      (shannonEntropy (R.toHistory.record t) - shannonEntropy (R.toHistory.record 0))) ≤
      R.toHistory.heat 0 t := by
  have h1 := R.toHistory.heat_ge (Nat.zero_le t)
  have h2 := R.cq.entropy_le_condLabelInfo t hG
  have h3 : R.cq.condLabelInfo t ≤ R.toHistory.condInfo 0 t := by
    have e : R.cq.condLabelInfo t = ∑ k ∈ Finset.range t, condEntropy (R.cq.fullJoint k) := by
      unfold CQHistory.condLabelInfo
      simp_rw [CQHistory.condEntropy_fullJoint, (R.cq.comp _).seqDist_eq_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [e, CorrRecordHistory.condInfo, ← Nat.Ico_zero_eq_range]
    exact Finset.sum_le_sum fun k _ => R.cq.condEntropy_fullJoint_le_memJoint R.u k
  have := bath.kT_pos
  nlinarith

end CQCutRecord

end CQ

/-! ## What a quantum cut on `ℂ^V` can register per step -/

section Capacity

variable {V β M : Type*} [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β] [Fintype M]
  [DecidableEq M]

/-- **THEOREM**. A pinching of a state on `ℂ^V` produces a label of entropy at most `ln |V|`. -/
theorem shannonEntropy_blockDist_le (blk : V → β) (ρ : DensityMatrix V) :
    shannonEntropy (blockDist blk ρ) ≤ Real.log (Fintype.card V : ℝ) := by
  have hV : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := ρ.trace_eq_one
    simp [Matrix.trace] at this
  set B := Finset.univ.image blk with hB
  have hne : B.Nonempty := Finset.univ_nonempty.image _
  have hsupp : ∀ b ∉ B, (blockDist blk ρ).prob b = 0 := by
    intro b hb
    rw [blockDist_prob, trace_blockProj_mul]
    refine (congrArg Complex.re (Finset.sum_eq_zero fun i _ => ?_)).trans Complex.zero_re
    rw [ite_eq_right]
    exact fun h => hb (h ▸ Finset.mem_image_of_mem blk (Finset.mem_univ i))
  refine (shannonEntropy_le_log_card_of_support _ B hne hsupp).trans ?_
  have h1 : (0 : ℝ) < B.card := Nat.cast_pos.2 hne.card_pos
  exact Real.log_le_log h1 (by exact_mod_cast Finset.card_image_le)

/-- **THEOREM** (a quantum cut registers at most `ln |V|` per step). For a `QuantumCutRecord` on
`ℂ^V`, the information its memory absorbs over `[p, q)` is at most `(q − p) ln |V|`. -/
theorem QuantumCutRecord.condInfo_le_card {bath : ThermalBath} (Q : QuantumCutRecord bath V β M)
    (p q : ℕ) :
    Q.toHistory.condInfo p q ≤ ((q - p : ℕ) : ℝ) * Real.log (Fintype.card V : ℝ) := by
  unfold CorrRecordHistory.condInfo
  calc ∑ k ∈ Finset.Ico p q, condEntropy (Q.toHistory.joint k)
      ≤ ∑ _k ∈ Finset.Ico p q, Real.log (Fintype.card V : ℝ) := Finset.sum_le_sum fun k _ => by
        refine (condEntropy_le _).trans ?_
        change shannonEntropy (sndDist (Q.hist.recJoint Q.init Q.u k)) ≤ _
        rw [QuantumHistory.sndDist_recJoint]
        exact shannonEntropy_blockDist_le _ _
    _ = ((q - p : ℕ) : ℝ) * Real.log (Fintype.card V : ℝ) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

end Capacity

/-! ## A pure state pinched in its own basis, and an appending record -/

section Pure

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- The amplitude vector `(√ν(i))ᵢ`. -/
def sqrtAmp (ν : ProbDist β) : β → ℂ := fun i => ((Real.sqrt (ν.prob i) : ℝ) : ℂ)

omit [DecidableEq β] in
theorem sqrtAmp_mul_star (ν : ProbDist β) (i : β) :
    sqrtAmp ν i * star (sqrtAmp ν i) = ((ν.prob i : ℝ) : ℂ) := by
  unfold sqrtAmp
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (ν.nonneg i)]

/-- The pure state `|ψ⟩⟨ψ|` with `ψ = (√ν(i))ᵢ`. -/
def sqrtState (ν : ProbDist β) : DensityMatrix β where
  mat := Matrix.vecMulVec (sqrtAmp ν) (star (sqrtAmp ν))
  posSemidef := Matrix.posSemidef_vecMulVec_self_star _
  trace_eq_one := by
    simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply, sqrtAmp_mul_star]
    exact_mod_cast ν.sum_eq_one

theorem diagDist_sqrtState (ν : ProbDist β) : diagDist (sqrtState ν) = ν := by
  ext i
  change ((Matrix.vecMulVec (sqrtAmp ν) (star (sqrtAmp ν))) i i).re = _
  rw [Matrix.vecMulVec_apply, Pi.star_apply, sqrtAmp_mul_star, Complex.ofReal_re]

/-- **THEOREM**. The state `|ψ⟩⟨ψ|` has von Neumann entropy `0`. -/
theorem vonNeumann_sqrtState (ν : ProbDist β) : vonNeumannEntropy (sqrtState ν) = 0 := by
  set X : Matrix β Unit ℂ := fun i _ => sqrtAmp ν i with hX
  have h1 : X * Xᴴ = (sqrtState ν).mat := by
    ext i j
    rw [Matrix.mul_apply]
    simp [hX, sqrtState, Matrix.vecMulVec_apply]
    exact Or.inl rfl
  have hGram : (Xᴴ * X).PosSemidef := posSemidef_conjTranspose_mul_self X
  have htr : (Xᴴ * X).trace = 1 := by
    rw [Matrix.trace_mul_comm, h1]; exact (sqrtState ν).trace_eq_one
  let G : DensityMatrix Unit := ⟨Xᴴ * X, hGram, htr⟩
  have h2 : vonNeumannEntropy (sqrtState ν) = vonNeumannEntropy G := by
    rw [vonNeumannEntropy_eq_specEntropy, vonNeumannEntropy_eq_specEntropy,
      specEntropy_congr _ (isHermitian_mul_conjTranspose_self X) h1.symm,
      specEntropy_mul_conjTranspose]
  rw [h2]
  have hs := DensityMatrix.sum_eigenvalues_eq_one G
  rw [Fintype.sum_unique] at hs
  unfold vonNeumannEntropy
  rw [Fintype.sum_unique, hs, Real.negMulLog_one]

/-- The blocks of the appending history: each basis state at step `0`, one block `b₀` after. -/
def appendBlk (b₀ : β) : ℕ → β → β
  | 0 => fun i => i
  | _ + 1 => fun _ => b₀

/-- The quantum history behind the appending record: `|ψ⟩`, `ψ = (√ν(i))ᵢ`, pinched in its own
basis at step `0`; no unitary, and one block from step `1` on. -/
def appendQHist (ν : ProbDist β) (b₀ : β) : QuantumHistory β β where
  ρ₀ := sqrtState ν
  U _ := 1
  unitary _ := by simp
  blk := appendBlk b₀

theorem appendQHist_pre_mat (ν : ProbDist β) (b₀ : β) (k : ℕ) :
    ((appendQHist ν b₀).pre k).mat = ((appendQHist ν b₀).state k).mat := by
  change unitaryConj 1 _ = _
  simp [unitaryConj]

theorem blockDist_const (b₀ : β) {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : DensityMatrix ι) :
    blockDist (fun _ : ι => b₀) ρ = ProbDist.pointMass b₀ := by
  ext b
  rw [blockDist_prob, trace_blockProj_mul]
  by_cases hb : b₀ = b
  · subst hb
    simp only [ite_true]
    have := congrArg Complex.re ρ.trace_eq_one
    simpa [Matrix.trace, ProbDist.pointMass] using this
  · simp [hb, ProbDist.pointMass, Ne.symm hb]

theorem blockDist_id_sqrtState (ν : ProbDist β) :
    blockDist (fun i : β => i) (sqrtState ν) = ν := by
  ext b
  rw [blockDist_prob, trace_blockProj_mul, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  change ((Matrix.vecMulVec (sqrtAmp ν) (star (sqrtAmp ν))) b b).re = _
  rw [Matrix.vecMulVec_apply, Pi.star_apply, sqrtAmp_mul_star, Complex.ofReal_re]

/-- **THEOREM**. The appending history produces exactly `H(ν)` at its first step:
`S(ρ₁) − S(ρ₀) = H(ν)`. -/
theorem appendQHist_entropy (ν : ProbDist β) (b₀ : β) :
    vonNeumannEntropy ((appendQHist ν b₀).state 1) - vonNeumannEntropy (appendQHist ν b₀).ρ₀ =
      shannonEntropy ν := by
  have h1 : (appendQHist ν b₀).state 1 = pinchDensity (fun i : β => i) (sqrtState ν) := by
    apply DensityMatrix.ext
    rw [QuantumHistory.state_succ]
    change pinch (fun i => i) ((appendQHist ν b₀).pre 0).mat = pinch (fun i => i) (sqrtState ν).mat
    rw [appendQHist_pre_mat]; rfl
  rw [h1, vonNeumann_pinch_id, diagDist_sqrtState]
  change _ - vonNeumannEntropy (sqrtState ν) = _
  rw [vonNeumann_sqrtState, sub_zero]

/-- A joint law whose second marginal is a point mass is the product of its first marginal with it. -/
theorem joint_eq_prod_pointMass {α : Type*} [Fintype α] [DecidableEq α] (J : ProbDist (α × β))
    (c : β) (h : sndDist J = ProbDist.pointMass c) :
    J = (fstDist J).prod (ProbDist.pointMass c) := by
  have hz : ∀ a b, b ≠ c → J.prob (a, b) = 0 := by
    intro a b hb
    have h1 := le_pushDist_prob Prod.snd J (a, b)
    change _ ≤ (sndDist J).prob b at h1
    rw [h, ProbDist.pointMass] at h1
    simp only [hb, ite_false] at h1
    exact le_antisymm h1 (J.nonneg _)
  ext ⟨a, b⟩
  simp only [ProbDist.prod, ProbDist.pointMass]
  by_cases hb : b = c
  · subst hb
    simp only [ite_true, mul_one]
    change _ = (pushDist Prod.fst J).prob a
    rw [pushDist_prob]
    rw [Finset.sum_eq_single (a, b)]
    · intro x _ hx
      obtain ⟨a', b'⟩ := x
      by_cases hb' : b' = b
      · subst hb'
        simp only [Finset.mem_filter] at *
        exact absurd (by simp_all) hx
      · exact hz a' b' hb'
    · simp
  · simp only [hb, ite_false, mul_zero]
    exact hz a b hb

end Pure

end

end Unification.RegistrationCore

namespace Unification.RegistrationCore.HorizonPencil

open Landauer Jacobson MeasurementAsErasure

noncomputable section

section AppendQuantum

variable {R₀ β : Type} [Fintype R₀] [DecidableEq R₀] [Fintype β] [DecidableEq β]
  (bath : ThermalBath) (μ₀ : ProbDist R₀) (ν : ProbDist β) (b₀ : β)

/-- The update of the appending record, as a cut's update. -/
def appendU : ℕ → (R₀ × β) → β → R₀ × β := fun k m b => appendAbsorb k (m, b)

/-- **THEOREM**. The joint law of (memory, outcome) of the appending history registered by the
appending update, from `μ₀ × (blank slot)`, is the appending record's joint law at every step. -/
theorem appendQHist_recJoint (k : ℕ) :
    (appendQHist ν b₀).recJoint (μ₀.prod (ProbDist.pointMass b₀)) appendU k =
      appendJoint μ₀ ν b₀ k := by
  induction k with
  | zero =>
    change pushDist (fun z : (R₀ × β) × (Fin 1 → β) => (z.1, z.2 (Fin.last 0))) _ = _
    rw [pushDist_prod_map_snd (μ₀.prod (ProbDist.pointMass b₀)) ((appendQHist ν b₀).seqDist (0 + 1))
      (fun b => b (Fin.last 0)), (appendQHist ν b₀).seqDist_last 0]
    change _ = (μ₀.prod (ProbDist.pointMass b₀)).prod ν
    congr 1
    have : blockDist ((appendQHist ν b₀).blk 0) ((appendQHist ν b₀).pre 0) =
        blockDist (fun i : β => i) (sqrtState ν) := by
      ext b
      rw [blockDist_prob, blockDist_prob, appendQHist_pre_mat]; rfl
    rw [this, blockDist_id_sqrtState]
  | succ k ih =>
    set J := (appendQHist ν b₀).recJoint (μ₀.prod (ProbDist.pointMass b₀)) appendU (k + 1)
    have hsnd : sndDist J = ProbDist.pointMass b₀ := by
      rw [QuantumHistory.sndDist_recJoint]
      exact blockDist_const b₀ _
    rw [joint_eq_prod_pointMass J b₀ hsnd, QuantumHistory.fstDist_recJoint,
      QuantumHistory.recLaw_succ, ih]
    change _ = (μ₀.prod ν).prod (ProbDist.pointMass b₀)
    congr 1
    have h := (appendHistory ⟨1, 1, one_pos, one_pos⟩ μ₀ ν b₀).rec_succ k
    change fstDist (appendJoint μ₀ ν b₀ (k + 1)) = pushDist (appendAbsorb k) (appendJoint μ₀ ν b₀ k)
      at h
    change pushDist (appendAbsorb k) (appendJoint μ₀ ν b₀ k) = _
    rw [← h]
    exact fstDist_prod _ _

/-- **The appending record as a quantum cut's memory.** -/
def appendQuantum : QuantumCutRecord bath β β (R₀ × β) where
  hist := appendQHist ν b₀
  init := μ₀.prod (ProbDist.pointMass b₀)
  u := appendU
  slot := b₀
  proc := (appendHistory bath μ₀ ν b₀).proc
  initial_eq k := by
    rw [appendQHist_recJoint]; exact (appendHistory bath μ₀ ν b₀).initial_eq k
  final_eq k := by
    rw [(appendHistory bath μ₀ ν b₀).final_eq k, ← QuantumHistory.fstDist_recJoint,
      appendQHist_recJoint]
    rfl

theorem corrRecordHistory_ext {R : Type*} [Fintype R] [DecidableEq R]
    {A B : CorrRecordHistory bath R β} (hj : A.joint = B.joint) (ha : A.absorb = B.absorb)
    (hs : A.slot = B.slot) (hp : A.proc = B.proc) : A = B := by
  cases A; cases B
  cases hj; cases ha; cases hs; cases hp
  rfl

/-- **THEOREM**. The appending record history is the record of `appendQuantum`. -/
theorem appendQuantum_toHistory :
    (appendQuantum bath μ₀ ν b₀).toHistory = appendHistory bath μ₀ ν b₀ :=
  corrRecordHistory_ext bath (funext fun k => appendQHist_recJoint μ₀ ν b₀ k) rfl rfl rfl

end AppendQuantum

variable {d : ℕ} {H : HorizonGeometry d} {ι : Type*} {L : LostRegistrars H ι} {C : CrossSection H}

/-- **NAMED HYPOTHESIS: the horizon record over its stretch is a quantum cut's memory.** For every
null generator `k`, the record of the pencil of `k` is the memory of a `QuantumCutRecord` on
`ℂ^{V k}`. Unlike `QuantumHorizonCut`, the pencil need not start at step `0`, and the dimension
`V k` may depend on the generator. -/
structure QuantumHorizonStretch (Hc : HorizonCut L C) where
  /-- The system's basis on the pencil of `k`. -/
  V : (Fin d → ℝ) → Type
  [instF : ∀ k, Fintype (V k)]
  [instD : ∀ k, DecidableEq (V k)]
  /-- The quantum cut whose memory is the record of the pencil of `k`. -/
  quantum : (k : Fin d → ℝ) →
    QuantumCutRecord (Hc.pencil k).bath (V k) (Hc.pencil k).β (Hc.pencil k).R
  realises : ∀ k, IsNull k → (Hc.pencil k).hist.toCorrRecordHistory = (quantum k).toHistory

attribute [instance] QuantumHorizonStretch.instF QuantumHorizonStretch.instD

namespace QuantumHorizonStretch

variable {Hc : HorizonCut L C} (Qs : QuantumHorizonStretch Hc)

/-- The von Neumann entropy produced over the pencil of `k`, `S(ρ_q) − S(ρ_p)`. -/
def entropyProduced (k : Fin d → ℝ) : ℝ :=
  vonNeumannEntropy ((Qs.quantum k).hist.state (Hc.pencil k).q) -
    vonNeumannEntropy ((Qs.quantum k).hist.state (Hc.pencil k).p)

theorem condInfo_eq {k : Fin d → ℝ} (hk : IsNull k) :
    (Hc.pencil k).hist.condInfo (Hc.pencil k).p (Hc.pencil k).q =
      (Qs.quantum k).toHistory.condInfo (Hc.pencil k).p (Hc.pencil k).q :=
  congrArg (fun G => CorrRecordHistory.condInfo G (Hc.pencil k).p (Hc.pencil k).q)
    (Qs.realises k hk)

/-- **THEOREM** (the quantum step over the stretch, given `KrausGainConvex` on it). On every null
generator, `S(ρ_q) − S(ρ_p) ≤ ln 2 · L.bits k`. -/
theorem entropy_le_bits {k : Fin d → ℝ} (hk : IsNull k)
    (hG : ∀ j ∈ Finset.Ico (Hc.pencil k).p (Hc.pencil k).q,
      KrausGainConvex (Qs.V k) (Hc.pencil k).β (Fin j → (Hc.pencil k).β)) :
    Qs.entropyProduced k ≤ Real.log 2 * L.bits k := by
  have h := (Qs.quantum k).entropy_stretch_le_condInfo (Hc.pencil k).hpq hG
  rw [← Qs.condInfo_eq hk, Hc.labels_are_lost k hk] at h
  exact h

/-- **THEOREM** (the quantum step from the start of the history, no hypothesis). If the pencil of a
null `k` starts at step `0`, `S(ρ_q) − S(ρ₀) ≤ ln 2 · L.bits k`. -/
theorem entropy_le_bits_of_start {k : Fin d → ℝ} (hk : IsNull k) (h0 : (Hc.pencil k).p = 0) :
    Qs.entropyProduced k ≤ Real.log 2 * L.bits k := by
  have e := Qs.condInfo_eq hk
  have hl := Hc.labels_are_lost k hk
  rw [h0] at e hl
  have h := (Qs.quantum k).entropy_le_condInfo (Hc.pencil k).q
  unfold entropyProduced
  rw [h0]
  change _ - vonNeumannEntropy (Qs.quantum k).hist.ρ₀ ≤ _
  linarith

/-- **THEOREM** (the quantum step over the stretch, no hypothesis). On every null generator,
`S(ρ_q) − S(ρ_p) ≤ ln 2 · L.bits k + unpaid p`. -/
theorem entropy_le_bits_add_unpaid {k : Fin d → ℝ} (hk : IsNull k) :
    Qs.entropyProduced k ≤
      Real.log 2 * L.bits k + (Qs.quantum k).hist.unpaid (Hc.pencil k).p := by
  have h := (Qs.quantum k).hist.entropy_stretch_le_add_unpaid (Hc.pencil k).hpq
  have h3 : ∑ j ∈ Finset.Ico (Hc.pencil k).p (Hc.pencil k).q,
      condEntropy ((Qs.quantum k).hist.seqJoint j) ≤
        (Qs.quantum k).toHistory.condInfo (Hc.pencil k).p (Hc.pencil k).q :=
    Finset.sum_le_sum fun j _ =>
      (Qs.quantum k).hist.condEntropy_seqJoint_le_recJoint (Qs.quantum k).init (Qs.quantum k).u j
  rw [← Qs.condInfo_eq hk, Hc.labels_are_lost k hk] at h3
  unfold entropyProduced
  linarith

/-- **THEOREM** (the horizon's heat over the stretch, given `KrausGainConvex` on it). Saturated at
the start of the pencil of a null `k`, the record exports at least `k_B T (ΔS_vN − ln 2 σ δA)`. -/
theorem heat_ge {k : Fin d → ℝ} (hk : IsNull k)
    (hG : ∀ j ∈ Finset.Ico (Hc.pencil k).p (Hc.pencil k).q,
      KrausGainConvex (Qs.V k) (Hc.pencil k).β (Fin j → (Hc.pencil k).β))
    (hs : Hc.SaturatedStart k) :
    (Hc.pencil k).bath.kT * (Qs.entropyProduced k - Real.log 2 * (C.σ * H.deltaA k)) ≤
      Hc.heat k := by
  have h1 := Hc.heat_ge hk hs
  have h2 := Qs.entropy_le_bits hk hG
  have := (Hc.pencil k).bath.kT_pos
  nlinarith

/-- **THEOREM** (the balance bounds the entropy of the stretch by the area, given
`KrausGainConvex` on it). -/
theorem entropy_le_area (hB : RegistrationBalance L C) {k : Fin d → ℝ} (hk : IsNull k)
    (hG : ∀ j ∈ Finset.Ico (Hc.pencil k).p (Hc.pencil k).q,
      KrausGainConvex (Qs.V k) (Hc.pencil k).β (Fin j → (Hc.pencil k).β)) :
    Qs.entropyProduced k ≤ Real.log 2 * (C.σ * H.deltaA k) := by
  have h := Qs.entropy_le_bits hk hG
  rwa [hB k hk, C.gained_eq hk] at h

/-- **THEOREM** (what one pencil can carry). On every null generator,
`ln 2 · L.bits k ≤ (q − p) · ln |V k|`. -/
theorem bits_le {k : Fin d → ℝ} (hk : IsNull k) :
    Real.log 2 * L.bits k ≤
      (((Hc.pencil k).q - (Hc.pencil k).p : ℕ) : ℝ) * Real.log (Fintype.card (Qs.V k) : ℝ) := by
  rw [← Hc.labels_are_lost k hk, Qs.condInfo_eq hk]
  exact (Qs.quantum k).condInfo_le_card _ _

end QuantumHorizonStretch

/-- **CONSTRUCTION**. Every `QuantumHorizonCut` with `V : Type` is a `QuantumHorizonStretch` with
`V k = V` on every generator (`toStretch_entropyProduced`: with the same entropy produced). -/
def QuantumHorizonCut.toStretch {Hc : HorizonCut L C} {V : Type} [Fintype V] [DecidableEq V]
    (Qh : QuantumHorizonCut Hc V) : QuantumHorizonStretch Hc where
  V _ := V
  quantum := Qh.quantum
  realises := Qh.realises

/-- **THEOREM**. `toStretch` keeps the entropy produced on every null generator. -/
theorem QuantumHorizonCut.toStretch_entropyProduced {Hc : HorizonCut L C} {V : Type} [Fintype V]
    [DecidableEq V] (Qh : QuantumHorizonCut Hc V) {k : Fin d → ℝ} (hk : IsNull k) :
    Qh.toStretch.entropyProduced k = Qh.entropyProduced k := by
  unfold QuantumHorizonStretch.entropyProduced QuantumHorizonCut.entropyProduced
  rw [Qh.start_zero k hk]
  rfl

namespace WitnessData

variable (W : WitnessData)

/-- **The witness's horizon record, realised by quantum cuts.** On the pencil of `k`, the system is
`ℂ^β` with `β` the pencil's label type; the state is `|ψ⟩`, `ψ = (√ν_k(i))ᵢ`, pinched in its own
basis; the memory starts with content `μ₀` and an empty slot, and the update writes the outcome into
the slot. -/
def quantumStretch [NeZero d] : QuantumHorizonStretch (W.cut (d := d)) where
  V k := (W.pencilRecord k).β
  quantum k := appendQuantum W.bath W.μ₀ (W.ν k) (0 : Fin (entN (W.h₁_nonneg (d := d) k) + 1))
  realises k _ :=
    (appendQuantum_toHistory W.bath W.μ₀ (W.ν k) (0 : Fin (entN (W.h₁_nonneg (d := d) k) + 1))).symm

/-- **THEOREM** (the witness saturates the quantum step). On every null generator of the witness,
the von Neumann entropy produced is exactly `ln 2 · L.bits k = ln 2 σ δA(k) > 0`: the bound
`QuantumHorizonStretch.entropy_le_bits_of_start` holds with equality. -/
theorem quantumStretch_entropy [NeZero d] {k : Fin d → ℝ} (hk : IsNull k) :
    W.quantumStretch.entropyProduced k = Real.log 2 * (W.lost d).bits k ∧
      W.quantumStretch.entropyProduced k = Real.log 2 * (W.σ * (W.horizon d).deltaA k) ∧
      0 < W.quantumStretch.entropyProduced k := by
  have e : W.quantumStretch.entropyProduced k = shannonEntropy (W.ν k) :=
    appendQHist_entropy (W.ν k) 0
  have e2 : W.quantumStretch.entropyProduced k = Real.log 2 * (W.σ * (W.horizon d).deltaA k) := by
    rw [e, W.ν_entropy]
  refine ⟨by rw [e2, W.lost_bits], e2, ?_⟩
  rw [e2]
  have := W.horizon_deltaA_pos hk
  have := W.σ_pos
  have := Real.log_pos one_lt_two
  positivity

/-- **THEOREM** (obstruction: one fixed `ℂ^V` cannot realise the witness). If the witness has a
null generator, then for every finite `V` there is no `QuantumHorizonCut` of the witness's cut on
`ℂ^V`: each pencil is one step, a step on `ℂ^V` registers at most `ln |V|`, and the witness's bits
`σ δA(t k) = t² σ δA(k)` are unbounded on the null cone. -/
theorem not_quantumHorizonCut [NeZero d] {k₀ : Fin d → ℝ} (hk₀ : IsNull k₀) (V : Type) [Fintype V]
    [DecidableEq V] : IsEmpty (QuantumHorizonCut (W.cut (d := d)) V) := by
  refine ⟨fun Qh => ?_⟩
  set x := Real.log 2 * (W.lost d).bits k₀ with hx
  have hxpos : 0 < x := mul_pos (Real.log_pos one_lt_two) (W.lost_bits_pos hk₀)
  set Lg := Real.log (Fintype.card V : ℝ) with hLg
  have hLg0 : 0 ≤ Lg := Real.log_natCast_nonneg _
  set t := Lg / x + 1 with ht
  have ht1 : 1 ≤ t := by have := div_nonneg hLg0 hxpos.le; linarith
  have htne : t ≠ 0 := by linarith
  have hnull := (deltaA_smul (W.horizon d) hk₀ htne).1
  have hb := Qh.toStretch.bits_le hnull
  change Real.log 2 * (W.lost d).bits (t • k₀) ≤ (((1 : ℕ) - 0 : ℕ) : ℝ) * Lg at hb
  rw [W.lost_bits_smul hk₀ htne] at hb
  norm_num at hb
  have h1 : Lg < t * x := by
    rw [ht, add_mul, div_mul_cancel₀ _ hxpos.ne']; linarith
  have h2 : t * x ≤ t ^ 2 * x := by nlinarith
  nlinarith

end WitnessData

end

end Unification.RegistrationCore.HorizonPencil

#print axioms Unification.RegistrationCore.mix_kraus_sub_le
#print axioms Unification.RegistrationCore.condEntropy_eq_sum_of_cond
#print axioms Unification.RegistrationCore.QuantumHistory.krausDensity_stepKraus
#print axioms Unification.RegistrationCore.QuantumHistory.mixDensity_branch
#print axioms Unification.RegistrationCore.QuantumHistory.krausDist_branch
#print axioms Unification.RegistrationCore.QuantumHistory.condEntropy_seqJoint_eq_branch
#print axioms Unification.RegistrationCore.QuantumHistory.step_entropy_le
#print axioms Unification.RegistrationCore.QuantumHistory.entropy_stretch_le
#print axioms Unification.RegistrationCore.QuantumHistory.unpaid_nonneg
#print axioms Unification.RegistrationCore.QuantumHistory.unpaid_zero
#print axioms Unification.RegistrationCore.QuantumHistory.entropy_stretch_le_add_unpaid
#print axioms Unification.RegistrationCore.QuantumCutRecord.entropy_stretch_le_condInfo
#print axioms Unification.RegistrationCore.QuantumCutRecord.quantum_clausius_stretch
#print axioms Unification.RegistrationCore.QuantumCutRecord.quantum_clausius_stretch_of_full
#print axioms Unification.RegistrationCore.QuantumCutRecord.quantum_clausius_stretch_unpaid
#print axioms Unification.RegistrationCore.cutMemAt_congr
#print axioms Unification.RegistrationCore.QuantumContinuation.compose_record_le
#print axioms Unification.RegistrationCore.QuantumContinuation.quantum_clausius_composite
#print axioms Unification.RegistrationCore.QuantumContinuation.quantum_clausius_second
#print axioms Unification.RegistrationCore.QuantumContinuation.quantum_clausius_second_unpaid
#print axioms Unification.RegistrationCore.CQHistory.mixDensity_law_branch
#print axioms Unification.RegistrationCore.CQHistory.step_entropy_le
#print axioms Unification.RegistrationCore.CQHistory.entropy_le_condLabelInfo
#print axioms Unification.RegistrationCore.CQHistory.condEntropy_fullJoint
#print axioms Unification.RegistrationCore.CQHistory.memJoint_succ
#print axioms Unification.RegistrationCore.CQHistory.condEntropy_fullJoint_le_memJoint
#print axioms Unification.RegistrationCore.CQCutRecord.quantum_clausius
#print axioms Unification.RegistrationCore.shannonEntropy_blockDist_le
#print axioms Unification.RegistrationCore.QuantumCutRecord.condInfo_le_card
#print axioms Unification.RegistrationCore.vonNeumann_sqrtState
#print axioms Unification.RegistrationCore.appendQHist_entropy
#print axioms Unification.RegistrationCore.joint_eq_prod_pointMass
#print axioms Unification.RegistrationCore.HorizonPencil.appendQHist_recJoint
#print axioms Unification.RegistrationCore.HorizonPencil.appendQuantum_toHistory
#print axioms Unification.RegistrationCore.HorizonPencil.QuantumHorizonStretch.entropy_le_bits
#print axioms Unification.RegistrationCore.HorizonPencil.QuantumHorizonStretch.entropy_le_bits_of_start
#print axioms Unification.RegistrationCore.HorizonPencil.QuantumHorizonStretch.entropy_le_bits_add_unpaid
#print axioms Unification.RegistrationCore.HorizonPencil.QuantumHorizonStretch.heat_ge
#print axioms Unification.RegistrationCore.HorizonPencil.QuantumHorizonStretch.entropy_le_area
#print axioms Unification.RegistrationCore.HorizonPencil.QuantumHorizonStretch.bits_le
#print axioms Unification.RegistrationCore.HorizonPencil.QuantumHorizonCut.toStretch_entropyProduced
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.quantumStretch_entropy
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.not_quantumHorizonCut
