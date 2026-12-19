import Unification.CellBio.CoarseReadout
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Registering an oscillator: the coarse readout with no finite dimension anywhere

`CoarseReadout` proves step 5 for a coarse readout of a state on a **finite**
index type. The ontology's oscillators are not finite-dimensional -- that is the
whole point of the dimension ladder in `BitFromIt.DimensionLadder`, where a clocked
finite-dimensional model sits strictly below an unclocked continuous one -- so a
theorem about `Matrix ι ι ℂ` with `Fintype ι` does not by itself say anything about
registering a mode. This file does the case that matters, with no finiteness
assumption on the state space at all.

What makes it possible without any infinite-dimensional entropy theory is a fact
about the readout rather than about the state: **a coarse readout of a pure state
produces a finite-rank record**. A readout with finitely many outcomes splits the
state into finitely many mutually orthogonal components `v b = Π_b ψ`, and the
registered state -- the pinch -- is supported on their span, which has dimension at
most the number of outcomes however large the oscillator's state space is. Its
matrix in that frame is the Gram matrix of the components, which orthogonality
makes diagonal, with the Born weights `‖v b‖²` on the diagonal. So

* `vonNeumannEntropy_recordDensity`: the record's entropy is exactly the Shannon
  entropy of the Born distribution;
* `production_eq_bornEntropy`: since the state read is pure, the entropy the
  readout *produces* is exactly that -- an identity, not a bound;
* `heat_ge_production_pure`: and the registration cycle charges `k_B T` times it.

So in the case the draft's own proposed test describes -- a superposition read by a
threshold -- the finite-dimensional bound of `CoarseReadout` is **tight**, and it
is tight on a state space of any size. `l2Split`, `equalSuperposition` and
`production_equalSuperposition` carry this out on `ℓ²(ℕ, ℂ)` -- two levels of a
mode in equal superposition read by a two-outcome detector, where the production is
exactly `log 2` -- and `not_finiteDimensional_l2` checks that the space really is
not finite-dimensional, so that `CoarseReadout` could not have been applied to it.

**Not claimed.** The *inequality* for a mixed state of an oscillator. That needs
`S(ρ)` for a state with infinite support, which is a `tsum` rather than a finite
sum, and the chain in `Quantum/ArakiLieb` is finite-dimensional throughout. The
obstruction is not the dilation -- the label space stays finite -- but that the von
Neumann entropy is only lower semicontinuous, so the finite-dimensional theorem
does not transfer by truncating the state and passing to the limit. Nothing here
should be read as covering a thermal mode.
-/

noncomputable section
namespace Unification.CellBio

open Unification.MeasurementAsErasure Unification.Landauer Matrix
open scoped InnerProductSpace ComplexOrder

/-! ### What a readout with finitely many outcomes does to a state -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {β : Type*} [Fintype β] [DecidableEq β]

/-- A readout with outcomes `β`, applied to a unit vector: the state is split into
mutually orthogonal components, one per outcome, whose squared norms sum to one.
No assumption is made about the dimension of `H`. -/
structure BlockSplit (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (β : Type*) [Fintype β] where
  /-- The component of the state in outcome `b`, i.e. `Π_b ψ`. -/
  comp : β → H
  /-- Distinct outcomes are orthogonal: that is what makes them outcomes. -/
  ortho : ∀ b b' : β, b ≠ b' → ⟪comp b, comp b'⟫_ℂ = 0
  /-- The state read is a unit vector. -/
  normalised : ∑ b : β, ‖comp b‖ ^ 2 = 1

namespace BlockSplit

/-- The state read. -/
def whole (S : BlockSplit H β) : H := ∑ b : β, S.comp b

/-- The distribution of outcomes: Born's rule. -/
def bornDist (S : BlockSplit H β) : ProbDist β where
  prob b := ‖S.comp b‖ ^ 2
  nonneg b := by positivity
  sum_eq_one := S.normalised

/-- **The record.** The registered state, written in the frame of the components:
the Gram matrix `⟪Π_b ψ, Π_b' ψ⟫`. This is a `β × β` matrix whatever `H` is, which
is the point -- a readout with finitely many outcomes leaves a finite record. -/
def record (S : BlockSplit H β) : Matrix β β ℂ :=
  Matrix.of fun b b' => ⟪S.comp b, S.comp b'⟫_ℂ

omit [DecidableEq β] in
theorem record_isHermitian (S : BlockSplit H β) : S.record.IsHermitian := by
  ext b b'
  simp only [Matrix.conjTranspose_apply, record, Matrix.of_apply, RCLike.star_def]
  exact inner_conj_symm (S.comp b) (S.comp b')

omit [DecidableEq β] in
/-- The Gram matrix's quadratic form is the squared norm of the corresponding
combination of components -- which is why it is positive semidefinite. -/
theorem dotProduct_record (S : BlockSplit H β) (x : β → ℂ) :
    star x ⬝ᵥ (S.record *ᵥ x) = ((‖∑ b : β, x b • S.comp b‖ ^ 2 : ℝ) : ℂ) := by
  have hinner : ⟪∑ b : β, x b • S.comp b, ∑ b : β, x b • S.comp b⟫_ℂ
      = ∑ b : β, ∑ b' : β, (starRingEnd ℂ) (x b) * (x b' * ⟪S.comp b, S.comp b'⟫_ℂ) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [inner_smul_left, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [inner_smul_right]
  have hnorm : ((‖∑ b : β, x b • S.comp b‖ ^ 2 : ℝ) : ℂ)
      = ⟪∑ b : β, x b • S.comp b, ∑ b : β, x b • S.comp b⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    simp only [RCLike.ofReal_eq_complex_ofReal]
  rw [hnorm, hinner]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Matrix.mulVec, record, Matrix.of_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
  ring

omit [DecidableEq β] in
theorem record_posSemidef (S : BlockSplit H β) : S.record.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg S.record_isHermitian fun x => by
    rw [dotProduct_record]
    exact Complex.zero_le_real.mpr (by positivity)

omit [DecidableEq β] in
theorem record_trace (S : BlockSplit H β) : S.record.trace = 1 := by
  have h : S.record.trace = ((∑ b : β, ‖S.comp b‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [Matrix.trace, Matrix.diag_apply, record, Matrix.of_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    simp only [RCLike.ofReal_eq_complex_ofReal]
  rw [h, S.normalised, Complex.ofReal_one]

/-- The record as a state in its own right. -/
def recordDensity (S : BlockSplit H β) : DensityMatrix β where
  mat := S.record
  posSemidef := S.record_posSemidef
  trace_eq_one := S.record_trace

/-- **Orthogonality makes the record diagonal**, with the Born weights on it. -/
theorem record_eq_diagonal (S : BlockSplit H β) :
    S.record = Matrix.diagonal (fun b => ((‖S.comp b‖ ^ 2 : ℝ) : ℂ)) := by
  ext b b'
  by_cases h : b = b'
  · subst h
    rw [Matrix.diagonal_apply_eq]
    simp only [record, Matrix.of_apply]
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    simp only [RCLike.ofReal_eq_complex_ofReal]
  · rw [Matrix.diagonal_apply_ne _ h]
    exact S.ortho b b' h

/-- **The record's entropy is the entropy of the label.** -/
theorem vonNeumannEntropy_recordDensity (S : BlockSplit H β) :
    vonNeumannEntropy S.recordDensity = shannonEntropy S.bornDist :=
  EntanglementSharedStructure.vonNeumannEntropy_diagonal _ _ S.record_eq_diagonal

/-! ### The state read is pure -/

/-- Pythagoras: the components are orthogonal, so the state read is a unit
vector. -/
theorem norm_whole (S : BlockSplit H β) : ‖S.whole‖ = 1 := by
  have h2 : ‖S.whole‖ ^ 2 = 1 := by
    have hx : star (fun _ : β => (1 : ℂ)) ⬝ᵥ (S.record *ᵥ fun _ : β => (1 : ℂ))
        = ((‖S.whole‖ ^ 2 : ℝ) : ℂ) := by
      rw [dotProduct_record]
      simp only [whole, one_smul]
    rw [record_eq_diagonal] at hx
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.diagonal, Matrix.of_apply,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, star_one, one_mul, mul_one] at hx
    rw [← Complex.ofReal_sum, S.normalised] at hx
    exact_mod_cast hx.symm
  nlinarith [norm_nonneg S.whole]

/-- The readout that merges everything: one outcome, no information. -/
def trivial (ψ : H) (hψ : ‖ψ‖ = 1) : BlockSplit H Unit where
  comp _ := ψ
  ortho b b' h := absurd (Subsingleton.elim b b') h
  normalised := by simp [hψ]

/-- **A pure state carries no entropy.** Read by the readout that merges
everything, its record is the `1 × 1` identity. -/
theorem vonNeumannEntropy_trivial (ψ : H) (hψ : ‖ψ‖ = 1) :
    vonNeumannEntropy (trivial ψ hψ).recordDensity = 0 := by
  rw [vonNeumannEntropy_recordDensity]
  simp only [shannonEntropy, bornDist, trivial, Finset.sum_const, Finset.card_univ,
    Fintype.card_unit, one_smul, hψ, one_pow, Real.negMulLog_one]

/-! ### Step 5, as an identity, in any dimension -/

/-- **The production, exactly.** A coarse readout of a pure state produces exactly
the Shannon entropy of its Born distribution -- an identity, with no finiteness
assumption on the state space. -/
theorem production_eq_bornEntropy (S : BlockSplit H β) :
    vonNeumannEntropy S.recordDensity
        - vonNeumannEntropy (trivial S.whole S.norm_whole).recordDensity
      = shannonEntropy S.bornDist := by
  rw [vonNeumannEntropy_trivial, vonNeumannEntropy_recordDensity, sub_zero]

/-- **The heat charge, and it is tight.** The cycle that registers a superposition
and clears the register exports at least `k_B T` times the entropy the readout
produced -- and by `production_eq_bornEntropy` that entropy is exactly the label's,
so this is the registration cycle's own bound with nothing lost. -/
theorem heat_ge_production_pure {bath : ThermalBath} (S : BlockSplit H β)
    (cycle : RegistrationCycle bath S.bornDist) :
    bath.kT * (vonNeumannEntropy S.recordDensity
        - vonNeumannEntropy (trivial S.whole S.norm_whole).recordDensity)
      ≤ cycle.totalHeat := by
  rw [production_eq_bornEntropy]
  exact cycle.totalHeat_ge

end BlockSplit

/-! ### A mode of an oscillator, read by a threshold

`ℓ²(ℕ, ℂ)` is the state space of a single mode with its levels indexed by `ℕ`, and
it is not finite-dimensional. Two levels in superposition, read by a detector that
only says "which of the two", is the draft's proposed test. -/

/-- **The mode's state space is not finite-dimensional.** The levels are
orthonormal, so they are linearly independent, so the rank is at least `ℵ₀`. This
is what makes the witness below a witness: `CoarseReadout`'s theorems cannot be
applied to this space at all. -/
theorem not_finiteDimensional_l2 : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ => ℂ) 2) := by
  intro hfin
  have hli : LinearIndependent ℂ
      (fun n : ℕ => lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ)) := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun n => ?_) (fun m n hmn => ?_)
    · show lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ) ≠ 0
      intro h0
      have hn : ‖lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ)‖ = 1 := by
        rw [lp.norm_single (show (0 : ENNReal) < 2 by norm_num), norm_one]
      rw [h0, norm_zero] at hn
      exact zero_ne_one hn
    · show ⟪lp.single (E := fun _ : ℕ => ℂ) 2 m (1 : ℂ),
        lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ)⟫_ℂ = 0
      rw [lp.inner_single_left, lp.single_apply_ne _ _ _ hmn, inner_zero_right]
  have hge : Cardinal.aleph0 ≤ Module.rank ℂ (lp (fun _ : ℕ => ℂ) 2) := by
    simpa [Cardinal.mk_nat] using hli.cardinal_lift_le_rank
  exact not_lt_of_ge hge (Module.rank_lt_aleph0 ℂ _)

/-- Two levels of a mode in superposition, read by a two-outcome detector. -/
def l2Split (a b : ℂ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    BlockSplit (lp (fun _ : ℕ => ℂ) 2) Bool where
  comp t := cond t (lp.single 2 1 b) (lp.single 2 0 a)
  ortho t t' htt := by
    have h01 : (0 : ℕ) ≠ 1 := by decide
    cases t <;> cases t'
    · exact absurd rfl htt
    · simp only [Bool.cond_false, Bool.cond_true]
      rw [lp.inner_single_left, lp.single_apply_ne _ _ _ h01, inner_zero_right]
    · simp only [Bool.cond_false, Bool.cond_true]
      rw [lp.inner_single_left, lp.single_apply_ne _ _ _ h01.symm, inner_zero_right]
    · exact absurd rfl htt
  normalised := by
    rw [Fintype.sum_bool]
    simp only [Bool.cond_false, Bool.cond_true]
    rw [lp.norm_single (show (0:ENNReal) < 2 by norm_num),
      lp.norm_single (show (0:ENNReal) < 2 by norm_num)]
    linarith [h]

@[simp]
theorem l2Split_bornDist (a b : ℂ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) (t : Bool) :
    ((l2Split a b h).bornDist).prob t = cond t (‖b‖ ^ 2) (‖a‖ ^ 2) := by
  cases t <;> simp only [BlockSplit.bornDist, l2Split, Bool.cond_false, Bool.cond_true] <;>
    rw [lp.norm_single (show (0:ENNReal) < 2 by norm_num)]

theorem norm_sq_inv_sqrt_two : ‖((((Real.sqrt 2)⁻¹ : ℝ)) : ℂ)‖ ^ 2 = 1 / 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ (Real.sqrt 2)⁻¹), inv_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

/-- Two levels of a mode in **equal** superposition, read by a two-outcome
detector: the draft's proposed test, on a state space of infinite dimension. -/
def equalSuperposition : BlockSplit (lp (fun _ : ℕ => ℂ) 2) Bool :=
  l2Split ((((Real.sqrt 2)⁻¹ : ℝ)) : ℂ) ((((Real.sqrt 2)⁻¹ : ℝ)) : ℂ)
    (by rw [norm_sq_inv_sqrt_two]; norm_num)

/-- **The equal superposition costs exactly `log 2`.** On a state space of infinite
dimension, a two-outcome readout of an equal superposition of two levels produces
exactly one nat of entropy, and by `heat_ge_production_pure` the cycle pays
`k_B T log 2` for it. -/
theorem production_equalSuperposition :
    shannonEntropy equalSuperposition.bornDist = Real.log 2 := by
  have hhalf : Real.negMulLog (1 / 2 : ℝ) = Real.log 2 / 2 := by
    rw [Real.negMulLog, one_div, Real.log_inv]
    ring
  rw [shannonEntropy, Fintype.sum_bool]
  simp only [equalSuperposition, l2Split_bornDist, Bool.cond_false, Bool.cond_true, norm_sq_inv_sqrt_two,
    hhalf]
  ring

end Unification.CellBio
end

section Audit
open Unification.CellBio Unification.CellBio.BlockSplit
#print axioms Unification.CellBio.BlockSplit.record_posSemidef
#print axioms Unification.CellBio.BlockSplit.record_eq_diagonal
#print axioms Unification.CellBio.BlockSplit.vonNeumannEntropy_recordDensity
#print axioms Unification.CellBio.BlockSplit.norm_whole
#print axioms Unification.CellBio.BlockSplit.vonNeumannEntropy_trivial
#print axioms Unification.CellBio.BlockSplit.production_eq_bornEntropy
#print axioms Unification.CellBio.BlockSplit.heat_ge_production_pure
#print axioms Unification.CellBio.not_finiteDimensional_l2
#print axioms Unification.CellBio.l2Split
#print axioms Unification.CellBio.equalSuperposition
#print axioms Unification.CellBio.production_equalSuperposition
end Audit
