import Unification.EntanglementSharedStructure

namespace Unification.RegistrationCore.FoldDecoherence

open MeasurementAsErasure Matrix Finset
open Unification.EntanglementSharedStructure

noncomputable section

/-! ## 0. Sums over the constant configurations -/

section Const

variable {H α : Type*} [Fintype H] [DecidableEq H] [Fintype α] [DecidableEq α]

/-- The configuration in which every part reads `a`. -/
abbrev cst (H : Type*) (a : α) : H → α := fun _ => a

omit [Fintype H] [DecidableEq H] [Fintype α] [DecidableEq α] in
theorem cst_inj [Nonempty H] {a b : α} : cst H a = cst H b ↔ a = b :=
  ⟨fun h => congrFun h (Classical.arbitrary H), fun h => h ▸ rfl⟩

/-- At most one term of `Σ_a [e = a…a] v a` survives when there is a part, so any map fixing `0`
passes through the sum. -/
theorem map_sum_cst {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] [Nonempty H]
    (φ : M → N) (h0 : φ 0 = 0) (e : H → α) (v : α → M) :
    φ (∑ a, if e = cst H a then v a else 0) = ∑ a, if e = cst H a then φ (v a) else 0 := by
  classical
  by_cases h : ∃ a, e = cst H a
  · obtain ⟨a₀, rfl⟩ := h
    rw [Finset.sum_eq_single a₀, Finset.sum_eq_single a₀]
    · simp
    · intro b _ hb; simp [cst_inj, Ne.symm hb]
    · simp
    · intro b _ hb; simp [cst_inj, Ne.symm hb]
    · simp
  · push Not at h
    simp [h, h0]

/-- `Σ_g (Σ_a [g = a…a] X a) · Z g = Σ_a X a · Z (a…a)`. -/
theorem sum_cst_mul {R : Type*} [CommSemiring R] (X : α → R)
    (Z : (H → α) → R) :
    ∑ g : H → α, (∑ a, if g = cst H a then X a else 0) * Z g = ∑ a, X a * Z (cst H a) := by
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => by simp

/-- `Σ_b [a…a = b…b] Y b = Y a` when there is a part. -/
theorem sum_cst_eq [Nonempty H] {R : Type*} [AddCommMonoid R] (a : α) (Y : α → R) :
    ∑ b, (if cst H a = cst H b then Y b else 0) = Y a := by
  simp_rw [cst_inj]
  simp

end Const

/-! ## 1. The branching state and what a holder of some of its parts holds -/

section Branching

variable {J α : Type*} [Fintype J] [DecidableEq J] [Fintype α] [DecidableEq α]

/-- The branching state of parts `J` (the system is one of them): amplitude `c a` on the
configuration where every part reads `a`, zero elsewhere. -/
def branch (c : α → ℂ) (x : J → α) : ℂ := ∑ a, if x = cst J a then c a else 0

variable (p : J → Prop) [DecidablePred p]

/-- A configuration of the whole from a configuration of the held parts and one of the rest. -/
def glue (e : {j // p j} → α) (g : {j // ¬ p j} → α) : J → α :=
  (Equiv.piEquivPiSubtypeProd p (fun _ => α)).symm (e, g)

omit [Fintype J] [DecidableEq J] [Fintype α] [DecidableEq α] in
theorem glue_eq_cst_iff (e : {j // p j} → α) (g : {j // ¬ p j} → α) (a : α) :
    glue p e g = cst J a ↔ e = cst _ a ∧ g = cst _ a := by
  constructor
  · intro h
    refine ⟨funext fun j => ?_, funext fun j => ?_⟩
    · have := congrFun h j.1
      simpa [glue, Equiv.piEquivPiSubtypeProd, j.2] using this
    · have := congrFun h j.1
      simpa [glue, Equiv.piEquivPiSubtypeProd, j.2] using this
  · rintro ⟨rfl, rfl⟩
    funext j
    by_cases hj : p j <;> simp [glue, Equiv.piEquivPiSubtypeProd, hj]

/-- The branching state as a matrix from the held parts' configurations to the rest's: the pure
state of the whole cut between the parts `p` holds and the parts it does not. -/
def coeff (c : α → ℂ) : Matrix ({j // p j} → α) ({j // ¬ p j} → α) ℂ :=
  fun e g => ∑ a, if e = cst _ a ∧ g = cst _ a then c a else 0

/-- **THEOREM**. The matrix is the one state `branch c` of the whole, reshaped along the cut. -/
theorem coeff_eq_branch (c : α → ℂ) (e : {j // p j} → α) (g : {j // ¬ p j} → α) :
    coeff p c e g = branch c (glue p e g) := by
  simp only [coeff, branch, glue_eq_cst_iff]

/-- What a holder of the parts `p` holds: the partial trace of the whole's pure state over the
other parts, `Tr_rest |ψ⟩⟨ψ| = M Mᴴ` (`EntanglementSharedStructure.reducedLeft`). -/
def heldMat (c : α → ℂ) : Matrix ({j // p j} → α) ({j // p j} → α) ℂ :=
  coeff p c * (coeff p c)ᴴ

/-- The weights `|c a|²`. -/
def weight (c : α → ℂ) (a : α) : ℝ := ‖c a‖ ^ 2

/-- The Shannon entropy (nats) of the weights `|c a|²`. -/
def branchEntropy (c : α → ℂ) : ℝ := ∑ a, Real.negMulLog (weight c a)

/-- A normalised amplitude vector. -/
def Normed (c : α → ℂ) : Prop := ∑ a, weight c a = 1

omit [DecidablePred p] in
theorem sum_norm_branch [Nonempty J] (c : α → ℂ) :
    ∑ x : J → α, ‖branch c x‖ ^ 2 = ∑ a, weight c a := by
  have h : ∀ x : J → α, ‖branch c x‖ ^ 2 = ∑ a, if x = cst J a then ‖c a‖ ^ 2 else 0 := fun x =>
    map_sum_cst (fun z : ℂ => ‖z‖ ^ 2) (by simp) x c
  simp_rw [h]
  rw [Finset.sum_comm]
  simp [weight]

/-- **THEOREM**. The whole's state is pure and normalised, whichever cut it is read across. -/
theorem coeff_isPure [Nonempty J] {c : α → ℂ} (hc : Normed c) : IsPureState (coeff p c) := by
  rw [isPureState_iff_sum_norm_sq]
  simp_rw [coeff_eq_branch]
  rw [← Fintype.sum_prod_type' (f := fun e g => ‖branch c (glue p e g)‖ ^ 2)]
  have := Equiv.sum_comp (Equiv.piEquivPiSubtypeProd p (fun _ => α)).symm
    (fun x => ‖branch c x‖ ^ 2)
  simp only [glue]
  rw [this, sum_norm_branch]
  exact hc

/-- The held parts' state as a density matrix. -/
def heldState [Nonempty J] (c : α → ℂ) (hc : Normed c) : DensityMatrix ({j // p j} → α) :=
  reducedLeft (coeff p c) (coeff_isPure p hc)

theorem heldState_mat [Nonempty J] (c : α → ℂ) (hc : Normed c) :
    (heldState p c hc).mat = heldMat p c := rfl

/-- **THEOREM** (what is held when some part is not). If some part is not held, the held parts'
state has entry `Σ_a [e = a…a ∧ f = a…a] |c a|²` at `(e, f)`. -/
theorem heldMat_apply (hl : ∃ j, ¬ p j) (c : α → ℂ) (e f : {j // p j} → α) :
    heldMat p c e f = ∑ a, if e = cst _ a ∧ f = cst _ a then ((weight c a : ℝ) : ℂ) else 0 := by
  obtain ⟨j₀, hj₀⟩ := hl
  have : Nonempty {j // ¬ p j} := ⟨⟨j₀, hj₀⟩⟩
  have hco : ∀ e g, coeff p c e g =
      ∑ a, if g = cst _ a then (if e = cst _ a then c a else 0) else 0 := fun e g => by
    simp only [coeff]
    exact Finset.sum_congr rfl fun a _ => by
      by_cases h1 : e = cst _ a <;> by_cases h2 : g = cst _ a <;> simp [h1, h2]
  have hcf : ∀ f (a : α), coeff p c f (cst _ a) = if f = cst _ a then c a else 0 := fun f a => by
    rw [hco]; exact sum_cst_eq a (fun b => if f = cst _ b then c b else 0)
  simp only [heldMat, Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp_rw [hco e]
  rw [sum_cst_mul (fun a => if e = cst _ a then c a else 0) (fun g => star (coeff p c f g))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hcf]
  by_cases he : e = cst _ a <;> by_cases hf : f = cst _ a <;> simp [he, hf, weight,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The diagonal of the held state: `d e = Σ_a [e = a…a] |c a|²`. -/
def heldDiag (c : α → ℂ) (e : {j // p j} → α) : ℝ := ∑ a, if e = cst _ a then weight c a else 0

/-- **THEOREM** (decohered: a classical mixture). If some part is not held, the held state is
diagonal: `Σ_a |c a|² |a…a⟩⟨a…a|`. Every entry between two different configurations vanishes. -/
theorem heldMat_eq_diagonal (hl : ∃ j, ¬ p j) (c : α → ℂ) :
    heldMat p c = diagonal fun e => ((heldDiag p c e : ℝ) : ℂ) := by
  ext e f
  rw [heldMat_apply p hl, diagonal_apply]
  by_cases hef : e = f
  · subst hef
    simp only [↓reduceIte]
    rw [heldDiag, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp_all
  · simp only [hef, ↓reduceIte]
    exact Finset.sum_eq_zero fun a _ => by
      split_ifs with h
      · exact absurd (h.1.trans h.2.symm) hef
      · rfl

/-- **THEOREM** (the weights are a partial trace). If some part is not held and some part is, the
held state's weight on `a…a` is `|c a|²`. No weight rule is assumed: this is the partial trace. -/
theorem heldMat_weight (hl : ∃ j, ¬ p j) (hh : ∃ j, p j) (c : α → ℂ) (a : α) :
    heldMat p c (cst _ a) (cst _ a) = ((weight c a : ℝ) : ℂ) := by
  obtain ⟨j₁, hj₁⟩ := hh
  have : Nonempty {j // p j} := ⟨⟨j₁, hj₁⟩⟩
  rw [heldMat_eq_diagonal p hl, diagonal_apply_eq, heldDiag, sum_cst_eq a (weight c)]

/-- **THEOREM** (blind to the phases). If some part is not held, the held state depends on the
amplitudes only through their moduli: two superpositions with the same weights give the same
held state, whatever their relative phases. -/
theorem heldMat_phase_blind (hl : ∃ j, ¬ p j) {c c' : α → ℂ} (h : ∀ a, ‖c a‖ = ‖c' a‖) :
    heldMat p c = heldMat p c' := by
  rw [heldMat_eq_diagonal p hl, heldMat_eq_diagonal p hl]
  simp [heldDiag, weight, h]

/-- **THEOREM** (the entropy of what is held). For a normalised superposition, the held state has
entropy `H(|c|²)` (nats) when some part is held and some is not, and `0` otherwise (all parts
held: the whole, pure; no part held: nothing). -/
theorem entropy_heldState [Nonempty J] {c : α → ℂ} (hc : Normed c) :
    vonNeumannEntropy (heldState p c hc) =
      if (∃ j, p j) ∧ (∃ j, ¬ p j) then branchEntropy c else 0 := by
  split_ifs with h
  · obtain ⟨⟨j₁, hj₁⟩, hl⟩ := h
    have : Nonempty {j // p j} := ⟨⟨j₁, hj₁⟩⟩
    have hd : (heldState p c hc).mat = diagonal fun e => ((heldDiag p c e : ℝ) : ℂ) := by
      rw [heldState_mat]; exact heldMat_eq_diagonal p hl c
    rw [vonNeumannEntropy_diagonal _ (heldDiag p c) hd]
    have hφ : ∀ e, Real.negMulLog (heldDiag p c e) =
        ∑ a, if e = cst _ a then Real.negMulLog (weight c a) else 0 := fun e =>
      map_sum_cst Real.negMulLog Real.negMulLog_zero e (weight c)
    simp_rw [hφ]
    rw [Finset.sum_comm]
    simp [branchEntropy]
  · rw [heldState, vonNeumannEntropy_reducedLeft_eq_zero_iff]
    refine le_antisymm ((sharedDim_le_min _).trans ?_) (one_le_sharedDim (coeff_isPure p hc))
    rw [not_and_or] at h
    rcases h with h | h
    · push Not at h
      refine min_le_of_left_le (Fintype.card_le_one_iff.mpr fun x y => funext fun j => ?_)
      exact absurd j.2 (h j.1)
    · push Not at h
      refine min_le_of_right_le (Fintype.card_le_one_iff.mpr fun x y => funext fun j => ?_)
      exact absurd (h j.1) j.2

end Branching

end

end Unification.RegistrationCore.FoldDecoherence
