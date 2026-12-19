import Unification.CellBio.CoarseReadout
import Unification.Quantum.PsdSqrt
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Registering an oscillator: the coarse readout with no finite dimension anywhere

`CoarseReadout` proves step 5 for a coarse readout of a state on a **finite**
index type. The ontology's oscillators are not finite-dimensional -- that is the
point of the dimension ladder in `BitFromIt.DimensionLadder`, where a clocked
finite-dimensional model sits strictly below an unclocked continuous one; that ladder
is about real state spaces and encodings rather than a mode's complex Hilbert space,
so it is the framing here and not the support. Either way a theorem about
`Matrix ι ι ℂ` with `Fintype ι` does not by itself say anything about registering a
mode. This file does the case that matters, with no finiteness
assumption on the state space at all.

What makes it possible without any infinite-dimensional entropy theory is a fact
about the readout rather than about the state: **a coarse readout leaves a
finite-rank record**. A readout with finitely many outcomes splits the state into
finitely many mutually orthogonal components `v b = Π_b ψ`, and the registered
state -- the pinch -- is supported on their span, which has dimension at most the
number of outcomes however large the oscillator's state space is. Its matrix in
that frame is the Gram matrix of the components, and a Gram matrix of a family
whose squared norms sum to one is a density matrix whatever the space (`gramDensity`).

## A pure state: an identity

Orthogonality makes the record diagonal, with the Born weights on the diagonal, so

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
not finite-dimensional, so that `CoarseReadout`'s hypotheses do not fit it. That is a
statement about the hypotheses: the two components span a two-dimensional subspace,
and `CoarseReadout` applied inside that subspace returns the same `log 2`.

## A mixed state of finite rank: the inequality

A state of finite rank needs no operator either: it is an **ensemble** `w j`, a
finite family of vectors with `∑ ‖w j‖² = 1`, and `ρ = ∑ j |w j⟩⟨w j|`. Its record
is the Gram matrix `⟪w j, w j'⟫`, which carries the state's spectrum: the nonzero
spectrum of `WᴴW` is that of `WWᴴ = ρ`, which is why its entropy is the state's.
Nothing below constructs `ρ` as an operator; everything is the finite data.

`MixedReadout` is such an ensemble together with a readout, written as the
components `comp b j = Π_b (w j)`, orthogonal across outcomes. Then

* `joint`: the Gram matrix of the doubly-indexed family is a state on `β × J` --
  the cq-state. Cross-outcome orthogonality makes it block-diagonal in `b`, so it
  is the record of the *pinched* state, whose ensemble is exactly `{Π_b w j}`;
* `marginalRight_joint`: tracing out the outcome returns the Gram matrix of the
  `w j`, i.e. the record of the state read;
* `marginalLeft_joint`: tracing out the ensemble returns `diagonal p` with
  `p b = ∑ j ‖Π_b w j‖²`, Born's rule for the outcome;
* `production_le_bornEntropy`: **unconditional subadditivity**
  (`Quantum.vonNeumannEntropy_le_add_marginals'`) then gives step 5 -- the entropy
  the readout produces is at most the outcome's -- for every finite-rank state on
  an arbitrary inner product space. No limit is taken and no trace-class theory is
  used; what carries the argument is again that the record is finite.
* `heat_ge_production_mixed`: and the cycle charges `k_B T` times the production;
* `production_nonneg`: the production is nonnegative, via the coordinate realisation
  `coordDensity`, whose pinch along the outcome is the joint record
  (`pinchDensity_coordDensity`) and whose entropy is the state's
  (`vonNeumannEntropy_coordDensity`).

`vonNeumannEntropy_state_ofBlockSplit` checks the two fit together: a pure state is
the `J = Unit` case, where the state's own record is `1 × 1` and the inequality
degenerates to the identity above.

**Not claimed, and the limit is real.** A state of infinite rank -- a thermal mode,
whose spectrum is `(1-x) xⁿ` over all `n`. That needs `S(ρ)` for infinite support, a
`tsum` rather than a finite sum, and the von Neumann entropy is only lower
semicontinuous, so the finite-rank theorem does not transfer by truncating and
passing to the limit.

Registration does not rescue this. **Pinching never lowers rank**: if `u ∈ ran Π_b`
and `Π_b ρ Π_b u = 0` then `⟪u, ρ u⟫ = 0`, so Cauchy-Schwarz for the positive form
`(x, y) ↦ ⟪x, ρ y⟫` puts `u ∈ ker ρ`; since the pinch is block diagonal this gives
`ker (pinch ρ) ⊆ ker ρ`, i.e. `rank ρ ≤ rank (pinch ρ)`. A thermal mode read by a
detector whose blocks are infinite-dimensional therefore still has infinite rank
after any number of registrations. What the finite-rank case covers is a mode
*prepared* at finite rank -- a pure state and finitely many registrations of it,
which is the draft's test case -- not a thermally occupied mode. An earlier draft of
this header claimed the opposite; it was wrong. `CellBio.ThermalMode` goes around
the obstruction rather than removing it: it bounds the production of each finite cut
of a countable ensemble, and shows a thermal mode read in a rotated basis produces
strictly positive entropy.

**What the generality here actually buys.** Not escape from finite dimension: every
inhabitant of `BlockSplit` or `MixedReadout` is supported on the span of its
components, of dimension at most `|β| * |J|`, so the mathematics is
finite-dimensional mathematics re-presented. What it buys is that no frame has to be
chosen and the blocks need not be basis-aligned: `CoarseReadout` quantifies over a
labelling `blk : ι → β` of basis vectors, while a readout here is onto arbitrary
mutually orthogonal subspaces of an arbitrary space.

**That the record's entropy is the state's is itself a theorem**, from the other end.
`W : ℂ^J → H` is not a matrix when `H` is infinite-dimensional, so the usual `WᴴW`
versus `WWᴴ` argument cannot be applied to it directly. It does not have to be: each
diagonal block of the joint record is itself a Gram matrix, so its Hermitian square
root (`Quantum.psdSqrt`) realises that block's family in coordinates, and
`exists_matrixState_pinch_eq_joint` exhibits a matrix state on `β × J` whose pinch
along the outcome *is* the joint record and whose own entropy *is* the state's. So
`S(joint) - S(state)` is literally the entropy a pinch produces, and
`production_nonneg` follows from `vonNeumann_pinch_ge`: the quantity bounded above by
`production_le_bornEntropy` is a production and not a signed difference. What is still
not constructed is `ρ` as an operator on `H`; the claim that the exhibited matrix
state is `ρ` in some frame is the reading, and it is not needed for any statement
here. The **pure** case needs none of this at all -- `record_eq_diagonal` makes the
record the pinch's matrix in the orthonormal frame `comp b / ‖comp b‖`.
-/

noncomputable section
namespace Unification.CellBio

open Unification.MeasurementAsErasure Unification.Landauer Unification.Quantum Matrix
open scoped InnerProductSpace ComplexOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### The record of a finite family of vectors

The one construction the whole file rests on: a finite family of vectors in any
inner product space, whose squared norms sum to one, has a Gram matrix that is a
density matrix. The space's dimension never enters. -/

section Gram

variable {ι : Type*} [Fintype ι]

/-- **The Gram matrix** of a finite family: `⟪v i, v i'⟫`. For matrices the same
`WᴴW` versus `WWᴴ` relation is `Quantum.sum_negMulLog_eigenvalues_comm`, used by
`Quantum.Purification`; here the left factor is a space rather than an index. -/
def gramMatrix (v : ι → H) : Matrix ι ι ℂ :=
  Matrix.of fun i i' => ⟪v i, v i'⟫_ℂ

omit [Fintype ι] in
@[simp]
theorem gramMatrix_apply (v : ι → H) (i i' : ι) :
    gramMatrix v i i' = ⟪v i, v i'⟫_ℂ := rfl

omit [Fintype ι] in
theorem gramMatrix_isHermitian (v : ι → H) : (gramMatrix v).IsHermitian := by
  ext i i'
  simp only [Matrix.conjTranspose_apply, gramMatrix, Matrix.of_apply, RCLike.star_def]
  exact inner_conj_symm (v i) (v i')

/-- The Gram matrix's quadratic form is the squared norm of the corresponding
combination -- which is why it is positive semidefinite. -/
theorem dotProduct_gramMatrix (v : ι → H) (x : ι → ℂ) :
    star x ⬝ᵥ (gramMatrix v *ᵥ x) = ((‖∑ i : ι, x i • v i‖ ^ 2 : ℝ) : ℂ) := by
  have hinner : ⟪∑ i : ι, x i • v i, ∑ i : ι, x i • v i⟫_ℂ
      = ∑ i : ι, ∑ i' : ι, (starRingEnd ℂ) (x i) * (x i' * ⟪v i, v i'⟫_ℂ) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [inner_smul_right]
  have hnorm : ((‖∑ i : ι, x i • v i‖ ^ 2 : ℝ) : ℂ)
      = ⟪∑ i : ι, x i • v i, ∑ i : ι, x i • v i⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    simp only [RCLike.ofReal_eq_complex_ofReal]
  rw [hnorm, hinner]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Matrix.mulVec, gramMatrix,
    Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  ring

omit [Fintype ι] in
/-- Scaling every component scales the Gram matrix. -/
theorem gramMatrix_smul (c : ℂ) (v : ι → H) :
    gramMatrix (fun i => c • v i) = ((starRingEnd ℂ) c * c) • gramMatrix v := by
  ext i i'
  simp only [gramMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    inner_smul_left, inner_smul_right]
  ring

theorem gramMatrix_posSemidef (v : ι → H) : (gramMatrix v).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (gramMatrix_isHermitian v) fun x => by
    rw [dotProduct_gramMatrix]
    exact Complex.zero_le_real.mpr (by positivity)

theorem gramMatrix_trace (v : ι → H) :
    (gramMatrix v).trace = ((∑ i : ι, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  simp only [Matrix.trace, Matrix.diag_apply, gramMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  simp only [RCLike.ofReal_eq_complex_ofReal]

/-- **The record as a state.** A finite family of vectors whose squared norms sum
to one has a Gram matrix that is a density matrix -- in any dimension. -/
def gramDensity [DecidableEq ι] (v : ι → H) (hv : ∑ i : ι, ‖v i‖ ^ 2 = 1) :
    DensityMatrix ι where
  mat := gramMatrix v
  posSemidef := gramMatrix_posSemidef v
  trace_eq_one := by rw [gramMatrix_trace, hv, Complex.ofReal_one]

@[simp]
theorem gramDensity_mat [DecidableEq ι] (v : ι → H) (hv : ∑ i : ι, ‖v i‖ ^ 2 = 1) :
    (gramDensity v hv).mat = gramMatrix v := rfl

end Gram

/-! ### What a readout with finitely many outcomes does to a pure state -/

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
def record (S : BlockSplit H β) : Matrix β β ℂ := gramMatrix S.comp

omit [DecidableEq β] in
theorem record_isHermitian (S : BlockSplit H β) : S.record.IsHermitian :=
  gramMatrix_isHermitian S.comp

omit [DecidableEq β] in
/-- The Gram matrix's quadratic form is the squared norm of the corresponding
combination of components -- which is why it is positive semidefinite. -/
theorem dotProduct_record (S : BlockSplit H β) (x : β → ℂ) :
    star x ⬝ᵥ (S.record *ᵥ x) = ((‖∑ b : β, x b • S.comp b‖ ^ 2 : ℝ) : ℂ) :=
  dotProduct_gramMatrix S.comp x

omit [DecidableEq β] in
theorem record_posSemidef (S : BlockSplit H β) : S.record.PosSemidef :=
  gramMatrix_posSemidef S.comp

omit [DecidableEq β] in
theorem record_trace (S : BlockSplit H β) : S.record.trace = 1 := by
  rw [record, gramMatrix_trace, S.normalised, Complex.ofReal_one]

/-- The record as a state in its own right. -/
def recordDensity (S : BlockSplit H β) : DensityMatrix β :=
  gramDensity S.comp S.normalised

/-- **Orthogonality makes the record diagonal**, with the Born weights on it. -/
theorem record_eq_diagonal (S : BlockSplit H β) :
    S.record = Matrix.diagonal (fun b => ((‖S.comp b‖ ^ 2 : ℝ) : ℂ)) := by
  ext b b'
  by_cases h : b = b'
  · subst h
    rw [Matrix.diagonal_apply_eq]
    simp only [record, gramMatrix, Matrix.of_apply]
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

/-! ### A mixed state of finite rank, in any dimension

The state is given as an ensemble `w j` with `∑ ‖w j‖² = 1`; the readout splits
each ensemble member into components `comp b j = Π_b (w j)`, orthogonal across
outcomes. Nothing is assumed about `H`. -/

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- A readout with outcomes `β` applied to a finite-rank mixed state presented as
an ensemble indexed by `J`. -/
structure MixedReadout (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (β : Type*) [Fintype β] (J : Type*) [Fintype J] where
  /-- The component in outcome `b` of ensemble member `j`, i.e. `Π_b (w j)`. -/
  comp : β → J → H
  /-- Distinct outcomes are orthogonal -- across the whole ensemble, since the
  projections do not see the ensemble index. -/
  ortho : ∀ b b' : β, b ≠ b' → ∀ j j' : J, ⟪comp b j, comp b' j'⟫_ℂ = 0
  /-- The ensemble is normalised: `Tr ρ = 1`. -/
  normalised : ∑ b : β, ∑ j : J, ‖comp b j‖ ^ 2 = 1

namespace MixedReadout

variable (S : MixedReadout H β J)

/-- Ensemble member `j` of the state read: its components summed. This is the `w j`
of the header -- `∑_b Π_b (w j) = w j` because the projections are complete on the
state's support, which is how the structure presents a readout. -/
def vec (j : J) : H := ∑ b : β, S.comp b j

/-- The distribution of outcomes: Born's rule for a mixed state. -/
def bornDist : ProbDist β where
  prob b := ∑ j : J, ‖S.comp b j‖ ^ 2
  nonneg b := by positivity
  sum_eq_one := S.normalised

omit [DecidableEq β] [DecidableEq J] in
/-- Cross terms vanish, so the ensemble's Gram matrix is the outcome-sum of the
components' Gram matrices. -/
theorem inner_vec (j j' : J) :
    ⟪S.vec j, S.vec j'⟫_ℂ = ∑ b : β, ⟪S.comp b j, S.comp b j'⟫_ℂ := by
  rw [vec, vec, sum_inner]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [inner_sum]
  refine Finset.sum_eq_single b (fun b' _ hb' => S.ortho b b' (Ne.symm hb') j j')
    (fun h => absurd (Finset.mem_univ b) h)

omit [DecidableEq β] [DecidableEq J] in
/-- Pythagoras, per ensemble member. -/
theorem norm_sq_vec (j : J) : ‖S.vec j‖ ^ 2 = ∑ b : β, ‖S.comp b j‖ ^ 2 := by
  have h := S.inner_vec j j
  rw [inner_self_eq_norm_sq_to_K] at h
  have h2 : ∀ b : β, ⟪S.comp b j, S.comp b j⟫_ℂ = ((‖S.comp b j‖ ^ 2 : ℝ) : ℂ) := fun b => by
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    simp only [RCLike.ofReal_eq_complex_ofReal]
  simp only [h2, ← Complex.ofReal_sum, RCLike.ofReal_eq_complex_ofReal] at h
  rw [← Complex.ofReal_pow] at h
  exact Complex.ofReal_inj.mp h

omit [DecidableEq β] [DecidableEq J] in
theorem sum_norm_sq_vec : ∑ j : J, ‖S.vec j‖ ^ 2 = 1 := by
  simp only [S.norm_sq_vec]
  rw [Finset.sum_comm]
  exact S.normalised

omit [DecidableEq β] [DecidableEq J] in
theorem sum_norm_sq_comp : ∑ p : β × J, ‖S.comp p.1 p.2‖ ^ 2 = 1 := by
  rw [Fintype.sum_prod_type]
  exact S.normalised

/-- **The joint record: the cq-state.** The Gram matrix of the whole doubly-indexed
family of components. It is the record of the *pinched* state, because the pinch's
own ensemble is exactly the components `{Π_b w j}` -- that holds whatever the inner
products are. Cross-outcome orthogonality is a separate hypothesis doing separate
work: it makes this matrix block-diagonal in the outcome, and it is what makes
`marginalRight_joint` return the record of the state read rather than of something
else. -/
def joint : DensityMatrix (β × J) :=
  gramDensity (fun p : β × J => S.comp p.1 p.2) S.sum_norm_sq_comp

/-- **The record of the state read**: the Gram matrix of the ensemble. Its nonzero
spectrum is the state's own, since `WᴴW` and `WWᴴ = ρ` are isospectral. -/
def state : DensityMatrix J := gramDensity S.vec S.sum_norm_sq_vec

/-- **Tracing out the outcome returns the state read.** -/
theorem marginalRight_joint : (marginalRight S.joint).mat = S.state.mat := by
  ext j j'
  simp only [marginalRight, state, joint, gramDensity_mat, gramMatrix, Matrix.of_apply,
    Unification.Quantum.partialTraceLeft, Matrix.of_apply]
  rw [S.inner_vec j j']

/-- **Tracing out the ensemble returns Born's rule.** -/
theorem marginalLeft_joint :
    (marginalLeft S.joint).mat
      = Matrix.diagonal (fun b => ((S.bornDist.prob b : ℝ) : ℂ)) := by
  ext b b'
  simp only [marginalLeft, joint, gramDensity_mat, gramMatrix, Matrix.of_apply,
    Unification.Quantum.partialTraceRight, Matrix.of_apply]
  by_cases h : b = b'
  · subst h
    rw [Matrix.diagonal_apply_eq]
    simp only [bornDist, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    simp only [RCLike.ofReal_eq_complex_ofReal]
  · rw [Matrix.diagonal_apply_ne _ h]
    exact Finset.sum_eq_zero fun j _ => S.ortho b b' h j j

theorem vonNeumannEntropy_marginalLeft_joint :
    vonNeumannEntropy (marginalLeft S.joint) = shannonEntropy S.bornDist :=
  EntanglementSharedStructure.vonNeumannEntropy_diagonal _ _ S.marginalLeft_joint

theorem vonNeumannEntropy_marginalRight_joint :
    vonNeumannEntropy (marginalRight S.joint) = vonNeumannEntropy S.state :=
  Unification.Quantum.vonNeumannEntropy_congr S.marginalRight_joint

/-- **Step 5 for a finite-rank mixed state, in any dimension.** The entropy a
coarse readout produces is at most the entropy of the outcome it records. The state
space is an arbitrary inner product space: no limit is taken, and no entropy of an
infinite-dimensional operator appears, because the record of a finite-rank state
read by finitely many outcomes is a finite matrix. -/
theorem production_le_bornEntropy :
    vonNeumannEntropy S.joint - vonNeumannEntropy S.state ≤ shannonEntropy S.bornDist := by
  have h := Unification.Quantum.vonNeumannEntropy_le_add_marginals' S.joint
  rw [S.vonNeumannEntropy_marginalLeft_joint, S.vonNeumannEntropy_marginalRight_joint] at h
  linarith

/-- **The heat charge for a mixed state.** The cycle that registers the outcome and
clears the register exports at least `k_B T` times the entropy the readout
produced. -/
theorem heat_ge_production_mixed {bath : ThermalBath}
    (cycle : RegistrationCycle bath S.bornDist) :
    bath.kT * (vonNeumannEntropy S.joint - vonNeumannEntropy S.state)
      ≤ cycle.totalHeat := by
  have hkT : (0 : ℝ) ≤ bath.kT := le_of_lt bath.kT_pos
  have h1 : bath.kT * (vonNeumannEntropy S.joint - vonNeumannEntropy S.state)
      ≤ bath.kT * shannonEntropy S.bornDist :=
    mul_le_mul_of_nonneg_left S.production_le_bornEntropy hkT
  exact h1.trans cycle.totalHeat_ge

/-! #### The record realised in coordinates

The identification of `S(joint)` with the entropy of the pinch, and of `S(state)`
with that of `ρ`, was left as prose above because `W : ℂ^J → H` is not a matrix. It
can be made formal from the other end, with no operator on `H`: each diagonal block
of the joint record is itself a Gram matrix, so its Hermitian square root
(`Quantum.psdSqrt`) realises that block's family in coordinates. The resulting
matrix state on `β × J` has the joint record as its pinch along the outcome and the
state's record as its own entropy -- so the production really is a pinch production
of an honest matrix state, and in particular it is nonnegative. -/

/-- The Hermitian square root of the record of outcome `b`'s components. -/
def blockRoot (b : β) : Matrix J J ℂ :=
  Unification.Quantum.psdSqrt (gramMatrix_posSemidef (S.comp b))

omit [DecidableEq β] in
theorem blockRoot_mul_self (b : β) : S.blockRoot b * S.blockRoot b = gramMatrix (S.comp b) :=
  Unification.Quantum.psdSqrt_mul_self _

omit [DecidableEq β] in
theorem blockRoot_isHermitian (b : β) : (S.blockRoot b).IsHermitian :=
  Unification.Quantum.psdSqrt_isHermitian _

omit [DecidableEq β] in
theorem blockRoot_conjTranspose_mul_self (b : β) :
    (S.blockRoot b)ᴴ * S.blockRoot b = gramMatrix (S.comp b) := by
  rw [S.blockRoot_isHermitian b, S.blockRoot_mul_self b]

omit [DecidableEq β] in
theorem blockRoot_mul_conjTranspose (b : β) :
    S.blockRoot b * (S.blockRoot b)ᴴ = gramMatrix (S.comp b) := by
  conv_lhs => rw [S.blockRoot_isHermitian b]
  rw [S.blockRoot_mul_self b]

/-- The ensemble in coordinates: column `j` holds outcome `b`'s share of member `j`,
written in the frame the block's own square root provides. -/
def coordMat : Matrix (β × J) J ℂ :=
  Matrix.of fun p j => S.blockRoot p.1 p.2 j

omit [DecidableEq β] in
theorem coordMat_conjTranspose_mul_self : S.coordMatᴴ * S.coordMat = S.state.mat := by
  ext j j'
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have key : ∀ b : β, ∑ k : J, S.coordMatᴴ j (b, k) * S.coordMat (b, k) j'
      = gramMatrix (S.comp b) j j' := by
    intro b
    have h := S.blockRoot_conjTranspose_mul_self b
    have h2 : ((S.blockRoot b)ᴴ * S.blockRoot b) j j' = gramMatrix (S.comp b) j j' := by
      rw [h]
    rw [Matrix.mul_apply] at h2
    simpa only [coordMat, Matrix.conjTranspose_apply, Matrix.of_apply] using h2
  simp only [key]
  simp only [state, gramDensity_mat, gramMatrix, Matrix.of_apply]
  rw [S.inner_vec j j']

omit [DecidableEq β] in
theorem trace_coordMat_mul_conjTranspose : (S.coordMat * S.coordMatᴴ).trace = 1 := by
  rw [Matrix.trace_mul_comm, S.coordMat_conjTranspose_mul_self]
  exact S.state.trace_eq_one

/-- **The ensemble as a matrix state on `β × J`.** -/
def coordDensity : DensityMatrix (β × J) where
  mat := S.coordMat * S.coordMatᴴ
  posSemidef := Matrix.posSemidef_self_mul_conjTranspose _
  trace_eq_one := S.trace_coordMat_mul_conjTranspose

/-- **Its pinch along the outcome is the joint record.** -/
theorem pinchDensity_coordDensity :
    pinchDensity Prod.fst S.coordDensity = S.joint := by
  refine DensityMatrix.ext ?_
  ext p q
  obtain ⟨b, j⟩ := p
  obtain ⟨b', j'⟩ := q
  rw [pinchDensity_mat, pinch_apply]
  split_ifs with h
  · subst h
    have h2 : (S.blockRoot b * (S.blockRoot b)ᴴ) j j' = gramMatrix (S.comp b) j j' := by
      rw [S.blockRoot_mul_conjTranspose b]
    rw [Matrix.mul_apply] at h2
    simp only [coordDensity, joint, gramDensity_mat, gramMatrix, Matrix.of_apply] at h2 ⊢
    rw [Matrix.mul_apply]
    simpa only [coordMat, Matrix.conjTranspose_apply, Matrix.of_apply] using h2
  · simp only [joint, gramDensity_mat, gramMatrix, Matrix.of_apply]
    exact (S.ortho b b' h j j').symm

/-- **And its entropy is the state's**, because `WᴴW` and `WWᴴ` have the same
nonzero spectrum -- here a statement about two honest matrices. -/
theorem vonNeumannEntropy_coordDensity :
    vonNeumannEntropy S.coordDensity = vonNeumannEntropy S.state := by
  have hL : vonNeumannEntropy S.coordDensity
      = ∑ p : β × J, Real.negMulLog
          ((Matrix.isHermitian_mul_conjTranspose_self S.coordMat).eigenvalues p) := rfl
  have hstate : vonNeumannEntropy S.state
      = ∑ j : J, Real.negMulLog
          ((Matrix.isHermitian_conjTranspose_mul_self S.coordMat).eigenvalues j) := by
    refine Eq.trans (Unification.Quantum.vonNeumannEntropy_congr
      (τ := ⟨S.coordMatᴴ * S.coordMat,
        Matrix.posSemidef_conjTranspose_mul_self _,
        by rw [Matrix.trace_mul_comm]; exact S.trace_coordMat_mul_conjTranspose⟩)
      S.coordMat_conjTranspose_mul_self.symm) rfl
  rw [hL, hstate, Unification.Quantum.sum_negMulLog_eigenvalues_comm]

/-- **The production is nonnegative.** Pinching never lowers entropy
(`vonNeumann_pinch_ge`), and the coordinate realisation turns the readout into an
honest pinch, so the quantity bounded above by `production_le_bornEntropy` is a
genuine production and not a signed difference. -/
theorem production_nonneg :
    0 ≤ vonNeumannEntropy S.joint - vonNeumannEntropy S.state := by
  have h := vonNeumann_pinch_ge (β := β) Prod.fst S.coordDensity
  rw [S.pinchDensity_coordDensity, S.vonNeumannEntropy_coordDensity] at h
  linarith

/-- **The prose bridge, as a theorem.** There is a matrix state on `β × J` whose
pinch along the outcome is the joint record and whose entropy is the state's -- so
`S(joint) - S(state)` is the entropy a pinch produces, with no operator on `H`
anywhere in the statement. -/
theorem exists_matrixState_pinch_eq_joint :
    ∃ ρ' : DensityMatrix (β × J),
      pinchDensity Prod.fst ρ' = S.joint ∧ vonNeumannEntropy ρ' = vonNeumannEntropy S.state :=
  ⟨S.coordDensity, S.pinchDensity_coordDensity, S.vonNeumannEntropy_coordDensity⟩

/-- The coordinate state's entry, block-diagonal or not: the product of the two
blocks' square roots. -/
theorem coordDensity_apply (p q : β × J) :
    S.coordDensity.mat p q = (S.blockRoot p.1 * S.blockRoot q.1) p.2 q.2 := by
  have h2 : (S.blockRoot p.1 * (S.blockRoot q.1)ᴴ) p.2 q.2
      = (S.blockRoot p.1 * S.blockRoot q.1) p.2 q.2 := by
    conv_lhs => rw [S.blockRoot_isHermitian q.1]
  rw [← h2, Matrix.mul_apply]
  simp only [coordDensity, coordMat, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply]

/-- **A readout produces entropy exactly when it does not commute with the state.**
The production is strictly positive iff the coordinate realisation has an off-block
entry, which is `vonNeumann_pinch_gt_iff` transported along
`exists_matrixState_pinch_eq_joint`. -/
theorem production_pos_iff :
    0 < vonNeumannEntropy S.joint - vonNeumannEntropy S.state
      ↔ ∃ p q : β × J, p.1 ≠ q.1 ∧ S.coordDensity.mat p q ≠ 0 := by
  have h := vonNeumann_pinch_gt_iff (β := β) Prod.fst S.coordDensity
  rw [S.pinchDensity_coordDensity, S.vonNeumannEntropy_coordDensity] at h
  rw [sub_pos]
  exact h

/-- **A criterion that needs no square root.** If two outcomes' records fail to
annihilate each other, the readout produces entropy. (The converse direction is not
needed and is not claimed: `√A √B = 0` forces `A B = 0`, not the other way about
without more work.) -/
theorem production_pos_of_gram_mul_ne_zero {b b' : β} (hbb : b ≠ b')
    (hne : gramMatrix (S.comp b) * gramMatrix (S.comp b') ≠ 0) :
    0 < vonNeumannEntropy S.joint - vonNeumannEntropy S.state := by
  rw [S.production_pos_iff]
  by_contra hcon
  push Not at hcon
  have hzero : S.blockRoot b * S.blockRoot b' = 0 := by
    ext j j'
    have := hcon (b, j) (b', j') hbb
    rw [S.coordDensity_apply (b, j) (b', j')] at this
    simpa using this
  refine hne ?_
  calc gramMatrix (S.comp b) * gramMatrix (S.comp b')
      = S.blockRoot b * (S.blockRoot b * S.blockRoot b') * S.blockRoot b' := by
        rw [← Matrix.mul_assoc, S.blockRoot_mul_self b]
        rw [Matrix.mul_assoc, S.blockRoot_mul_self b']
    _ = 0 := by rw [hzero]; simp

/-- **A readout already diagonal in the ensemble's own frame produces nothing.** If
the components are mutually orthogonal and each ensemble member goes to a single
outcome, the readout merely reads off populations it has not disturbed, and the
production is exactly zero. This is the case to check a witness against: a detector
that commutes with the state tests the inequality on `0 ≤ H(p)`. -/
theorem production_eq_zero_of_sharp
    (hortho : ∀ (b b' : β) (j j' : J), (b, j) ≠ (b', j') → ⟪S.comp b j, S.comp b' j'⟫_ℂ = 0)
    (hsharp : ∀ (j : J) (b b' : β), S.comp b j ≠ 0 → S.comp b' j ≠ 0 → b = b') :
    vonNeumannEntropy S.joint - vonNeumannEntropy S.state = 0 := by
  have hjoint : S.joint.mat
      = Matrix.diagonal (fun p : β × J => ((‖S.comp p.1 p.2‖ ^ 2 : ℝ) : ℂ)) := by
    ext p q
    simp only [joint, gramDensity_mat, gramMatrix, Matrix.of_apply]
    by_cases h : p = q
    · subst h
      rw [Matrix.diagonal_apply_eq, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      simp only [RCLike.ofReal_eq_complex_ofReal]
    · rw [Matrix.diagonal_apply_ne _ h]
      exact hortho p.1 q.1 p.2 q.2 (by simpa using h)
  have hstate : S.state.mat
      = Matrix.diagonal (fun j : J => ((‖S.vec j‖ ^ 2 : ℝ) : ℂ)) := by
    ext j j'
    simp only [state, gramDensity_mat, gramMatrix, Matrix.of_apply]
    by_cases h : j = j'
    · subst h
      rw [Matrix.diagonal_apply_eq, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      simp only [RCLike.ofReal_eq_complex_ofReal]
    · rw [Matrix.diagonal_apply_ne _ h, S.inner_vec j j']
      exact Finset.sum_eq_zero fun b _ => hortho b b j j' (by simpa using h)
  have hsum : ∀ j : J, ∑ b : β, Real.negMulLog (‖S.comp b j‖ ^ 2)
      = Real.negMulLog (‖S.vec j‖ ^ 2) := by
    intro j
    rw [S.norm_sq_vec j]
    by_cases hex : ∃ b : β, S.comp b j ≠ 0
    · obtain ⟨b₀, hb₀⟩ := hex
      have hother : ∀ b : β, b ≠ b₀ → S.comp b j = 0 := by
        intro b hb
        by_contra hbne
        exact hb (hsharp j b b₀ hbne hb₀)
      rw [Finset.sum_eq_single b₀
            (fun b _ hb => by rw [hother b hb, norm_zero]; simp)
            (fun h => absurd (Finset.mem_univ b₀) h),
        Finset.sum_eq_single b₀ (fun b _ hb => by rw [hother b hb, norm_zero]; simp)
            (fun h => absurd (Finset.mem_univ b₀) h)]
    · push Not at hex
      have hzero : ∀ b : β, S.comp b j = 0 := hex
      simp only [hzero, norm_zero]
      simp
  rw [EntanglementSharedStructure.vonNeumannEntropy_diagonal _ _ hjoint,
    EntanglementSharedStructure.vonNeumannEntropy_diagonal _ _ hstate,
    Fintype.sum_prod_type, Finset.sum_comm]
  simp only [hsum]
  exact sub_self _

end MixedReadout

/-- A pure state is the one-member ensemble. -/
def BlockSplit.toMixedReadout (S : BlockSplit H β) : MixedReadout H β Unit where
  comp b _ := S.comp b
  ortho b b' h _ _ := S.ortho b b' h
  normalised := by simpa using S.normalised

/-- **The two agree where they overlap.** For a one-member ensemble the state's own
record is the `1 × 1` identity, so the inequality `production_le_bornEntropy`
degenerates to the identity `production_eq_bornEntropy`. -/
theorem vonNeumannEntropy_state_ofBlockSplit (S : BlockSplit H β) :
    vonNeumannEntropy S.toMixedReadout.state = 0 := by
  have hdiag : S.toMixedReadout.state.mat
      = Matrix.diagonal (fun _ : Unit => ((1 : ℝ) : ℂ)) := by
    ext u u'
    have huu : u = u' := Subsingleton.elim u u'
    subst huu
    rw [Matrix.diagonal_apply_eq]
    have hvec : S.toMixedReadout.vec u = S.whole := by
      simp only [MixedReadout.vec, BlockSplit.toMixedReadout, BlockSplit.whole]
    simp only [MixedReadout.state, gramDensity_mat, gramMatrix, Matrix.of_apply, hvec]
    rw [inner_self_eq_norm_sq_to_K, S.norm_whole]
    norm_num
  rw [EntanglementSharedStructure.vonNeumannEntropy_diagonal _ _ hdiag]
  simp [Real.negMulLog_one]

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

/-- **The equal superposition's Born entropy is exactly `log 2`.** On a state space
of infinite dimension, a two-outcome readout of an equal superposition of two levels
records exactly one bit, which is `log 2` nats in the natural-log convention
`shannonEntropy` uses. `production_equalSuperposition_eq` turns this into the
production itself, and `heat_ge_production_pure` then charges the cycle at least
`k_B T log 2` -- a floor, not an amount. -/
theorem production_equalSuperposition :
    shannonEntropy equalSuperposition.bornDist = Real.log 2 := by
  have hhalf : Real.negMulLog (1 / 2 : ℝ) = Real.log 2 / 2 := by
    rw [Real.negMulLog, one_div, Real.log_inv]
    ring
  rw [shannonEntropy, Fintype.sum_bool]
  simp only [equalSuperposition, l2Split_bornDist, Bool.cond_false, Bool.cond_true, norm_sq_inv_sqrt_two,
    hhalf]
  ring

/-- **The production for the witness.** What the previous theorem computes is the
Born entropy; this is the quantity the chain is about -- the entropy the readout
produces, on a state space of infinite dimension, exactly `log 2`. -/
theorem production_equalSuperposition_eq :
    vonNeumannEntropy equalSuperposition.recordDensity
        - vonNeumannEntropy (BlockSplit.trivial equalSuperposition.whole
            equalSuperposition.norm_whole).recordDensity
      = Real.log 2 := by
  rw [BlockSplit.production_eq_bornEntropy, production_equalSuperposition]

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
#print axioms Unification.CellBio.production_equalSuperposition_eq
#print axioms Unification.CellBio.gramDensity
#print axioms Unification.CellBio.MixedReadout.marginalLeft_joint
#print axioms Unification.CellBio.MixedReadout.marginalRight_joint
#print axioms Unification.CellBio.MixedReadout.production_le_bornEntropy
#print axioms Unification.CellBio.MixedReadout.heat_ge_production_mixed
#print axioms Unification.CellBio.vonNeumannEntropy_state_ofBlockSplit
#print axioms Unification.CellBio.MixedReadout.pinchDensity_coordDensity
#print axioms Unification.CellBio.MixedReadout.vonNeumannEntropy_coordDensity
#print axioms Unification.CellBio.MixedReadout.production_nonneg
#print axioms Unification.CellBio.MixedReadout.exists_matrixState_pinch_eq_joint
#print axioms Unification.CellBio.MixedReadout.production_pos_iff
#print axioms Unification.CellBio.MixedReadout.production_pos_of_gram_mul_ne_zero
#print axioms Unification.CellBio.MixedReadout.production_eq_zero_of_sharp
end Audit
