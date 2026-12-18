import Unification.MeasurementAsErasure
import Unification.Landauer

/-!
# A cell's register: what a readout produces, and what clearing it costs

The BioSystems draft's Appendix D, step 5, gives the route to its quantum heat
inequality in two parts:

> The entropy produced in the system is at most the entropy of that label. A
> pointer of finite memory must be reset before it can register again, and the
> reset exports at least `k_B T` times the entropy of the label. So a count that
> keeps advancing in finite memory pays at least `k_B T` times the entropy it
> produced, over each cycle of record and reset.

The second part is already machine-checked and merged, as
`Landauer.RegistrationCycle.reset_heat_ge` and `.totalHeat_ge` (Bennett 1982).
This file supplies the first part **for a readout in a basis** -- the case a cell
is in, where a threshold reads one observable and leaves a mark, and the case the
draft's own proposed test describes -- and then chains the two.

The argument needs no concavity of entropy, which is why it can be done at all
here. Dephasing in a basis takes `ρ` to the diagonal matrix of its own diagonal,
whose spectrum **is** that diagonal, so its von Neumann entropy is exactly the
Shannon entropy of the outcome distribution. The entropy produced is that minus
`S ρ`, and `S ρ ≥ 0`, so the production is at most the label entropy, with
equality exactly when the state going in is pure.

* `vonNeumannEntropy_diagonal`: the entropy of a diagonal density matrix is the
  Shannon entropy of its diagonal. Proved from the characteristic polynomial: the
  roots of `charpoly (diagonal d)` are the multiset `d`, and the roots of a
  Hermitian matrix's characteristic polynomial are its eigenvalues.
* `entropy_pinch_self_eq_outcomeEntropy`: so dephasing in a basis produces a state
  whose entropy is the Shannon entropy of the readout's outcome distribution.
* `production_le_outcomeEntropy`: **step 5's first inequality**, for a readout in
  a basis: the entropy produced is at most the entropy of the label. Said plainly,
  the work is the identity above; once it is in hand this inequality is immediate
  from `vonNeumannEntropy_nonneg`, and nobody should mistake it for the general
  case, which needs concavity.
* `production_eq_outcomeEntropy_iff_zero_entropy`: with equality exactly when the
  state read was pure -- the draft's equal superposition.
* `heat_ge_production`: **the chain.** A register that must be cleared before it
  can register again exports at least `k_B T` times the entropy the readout
  produced.

**READING.** A threshold cell is the biological case: it reads one observable of
its own membrane, writes a mark, and must restore the register -- pump the
gradients back -- before it can respond again. The theorem says that cycle cannot
cost less than `k_B T` times the entropy the readout itself produced, and that a
readout of a state with no coherence in its own basis produces nothing and is
free.

**Not claimed.** The general-block case: `production_le_outcomeEntropy` is for
`blk = id`, a readout that resolves every basis state, and a coarser cut needs the
concavity argument the draft describes, which is not here and is not in Mathlib.
That the dephasing is what a cell physically does, rather than a model of it. And
nothing here identifies `k_B T ln 2` with any particular cell's measured
metabolic cost: that comparison is in
[FOLD_DEPTH.md](../../../../docs/FOLD_DEPTH.md) for folding, and is not attempted
for a membrane.
-/

noncomputable section
namespace Unification.CellBio

open Unification.MeasurementAsErasure Unification.Landauer
open Matrix Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The entropy of a diagonal density matrix is the Shannon entropy of its
diagonal.** The spectrum of `diagonal d` is `d` itself, so no spectral
decomposition is needed beyond the characteristic polynomial. -/
theorem vonNeumannEntropy_diagonal (ρ : DensityMatrix ι)
    (d : ι → ℝ) (hd : ρ.mat = Matrix.diagonal fun i => (d i : ℂ)) :
    vonNeumannEntropy ρ = ∑ i : ι, Real.negMulLog (d i) := by
  classical
  have hherm := ρ.isHermitian
  -- The characteristic polynomial, read two ways.
  have hchar : ρ.mat.charpoly = ∏ i : ι, (X - C ((d i : ℂ))) := by
    rw [hd, Matrix.charpoly_diagonal]
  have hprod : (∏ i : ι, (X - C ((d i : ℂ))))
      = (Multiset.map (fun a : ℂ => X - C a)
          (Multiset.map (fun i => ((d i : ℂ))) Finset.univ.val)).prod := by
    rw [Multiset.map_map, Finset.prod_eq_multiset_prod]
    rfl
  have hroots_diag : ρ.mat.charpoly.roots
      = Multiset.map (fun i => ((d i : ℂ))) Finset.univ.val := by
    rw [hchar, hprod, roots_multiset_prod_X_sub_C]
  have hroots_eig := hherm.roots_charpoly_eq_eigenvalues
  have hmulti : Multiset.map (RCLike.ofReal ∘ hherm.eigenvalues) Finset.univ.val
      = Multiset.map (fun i => ((d i : ℂ))) Finset.univ.val := by
    rw [← hroots_eig, hroots_diag]
  -- Read a real-valued function off both multisets.
  have hmap := congrArg (Multiset.map fun z : ℂ => Real.negMulLog z.re) hmulti
  rw [Multiset.map_map, Multiset.map_map] at hmap
  have hleft : ((fun z : ℂ => Real.negMulLog z.re) ∘ RCLike.ofReal ∘ hherm.eigenvalues)
      = fun i => Real.negMulLog (hherm.eigenvalues i) := by
    funext i
    simp [Function.comp]
  have hright : ((fun z : ℂ => Real.negMulLog z.re) ∘ fun i => ((d i : ℂ)))
      = fun i => Real.negMulLog (d i) := by
    funext i
    simp [Function.comp]
  rw [hleft, hright] at hmap
  have hsum := congrArg Multiset.sum hmap
  rw [vonNeumannEntropy]
  simp only [Finset.sum_eq_multiset_sum]
  exact hsum

/-- The distribution a readout in the basis returns: the diagonal of `ρ`. Its
entries are real and nonnegative and sum to one, because `ρ` is a density
matrix. -/
def outcomeDist (ρ : DensityMatrix ι) : ProbDist ι where
  prob i := (ρ.mat i i).re
  nonneg i := (ρ.diag_nonneg_re i).1
  sum_eq_one := by
    have htr : ρ.mat.trace = 1 := ρ.trace_eq_one
    have hre : (∑ i : ι, (ρ.mat i i).re) = (ρ.mat.trace).re := by
      simp [Matrix.trace, Matrix.diag, Complex.re_sum]
    rw [hre, htr]
    simp

/-- Dephasing in the basis is taking the diagonal. -/
theorem pinch_id_eq_diagonal (A : Matrix ι ι ℂ) :
    pinch (id : ι → ι) A = Matrix.diagonal fun i => A i i := by
  funext i j
  rw [pinch_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- **So a readout in the basis produces a state whose entropy is the Shannon
entropy of its own outcome distribution.** -/
theorem entropy_pinch_self_eq_outcomeEntropy (ρ : DensityMatrix ι) :
    vonNeumannEntropy (pinchDensity (id : ι → ι) ρ) = shannonEntropy (outcomeDist ρ) := by
  refine vonNeumannEntropy_diagonal _ (fun i => (ρ.mat i i).re) ?_ |>.trans ?_
  · rw [pinchDensity_mat, pinch_id_eq_diagonal]
    congr 1
    funext i
    exact (ρ.diag_eq_ofReal i).symm
  · rfl

/-- Every density matrix has nonnegative von Neumann entropy: its eigenvalues are
nonnegative and sum to one, so each lies in `[0, 1]` and each `negMulLog` term is
nonnegative. -/
theorem vonNeumannEntropy_nonneg (ρ : DensityMatrix ι) : 0 ≤ vonNeumannEntropy ρ := by
  classical
  have hherm := ρ.isHermitian
  have hnonneg : ∀ i, 0 ≤ hherm.eigenvalues i := fun i =>
    ρ.posSemidef.eigenvalues_nonneg i
  have hsum : ∑ i : ι, hherm.eigenvalues i = 1 := by
    have h := hherm.trace_eq_sum_eigenvalues
    rw [ρ.trace_eq_one] at h
    have hre := congrArg Complex.re h
    simpa [Complex.re_sum] using hre.symm
  have hle : ∀ i, hherm.eigenvalues i ≤ 1 := by
    intro i
    have := Finset.single_le_sum (f := fun j => hherm.eigenvalues j)
      (fun j _ => hnonneg j) (Finset.mem_univ i)
    rwa [hsum] at this
  exact Finset.sum_nonneg fun i _ =>
    Real.negMulLog_nonneg (hnonneg i) (hle i)

/-- **Step 5's first inequality, for a readout in a basis.** The entropy the
dephasing produces is at most the Shannon entropy of the label it leaves. -/
theorem production_le_outcomeEntropy (ρ : DensityMatrix ι) :
    vonNeumannEntropy (pinchDensity (id : ι → ι) ρ) - vonNeumannEntropy ρ
      ≤ shannonEntropy (outcomeDist ρ) := by
  rw [entropy_pinch_self_eq_outcomeEntropy]
  linarith [vonNeumannEntropy_nonneg ρ]

/-- **And it is an equality exactly when the state read was pure.** The draft's
equal superposition is this case: all of the label's entropy is produced. -/
theorem production_eq_outcomeEntropy_iff_zero_entropy (ρ : DensityMatrix ι) :
    vonNeumannEntropy (pinchDensity (id : ι → ι) ρ) - vonNeumannEntropy ρ
        = shannonEntropy (outcomeDist ρ) ↔ vonNeumannEntropy ρ = 0 := by
  rw [entropy_pinch_self_eq_outcomeEntropy]
  constructor
  · intro h; linarith
  · intro h; rw [h]; ring

/-- **The chain.** A register that must be cleared before it can register again
exports at least `k_B T` times the entropy its readout produced. The write stage
is free by `write_heat_nonneg` and the reset stage pays the label's entropy by
`reset_heat_ge` (Bennett 1982; Landauer 1961); the production is at most that
entropy by `production_le_outcomeEntropy`. Only `second_law` is assumed. -/
theorem heat_ge_production {bath : ThermalBath} (ρ : DensityMatrix ι)
    (cycle : RegistrationCycle bath (outcomeDist ρ)) :
    bath.kT * (vonNeumannEntropy (pinchDensity (id : ι → ι) ρ) - vonNeumannEntropy ρ)
      ≤ cycle.totalHeat :=
  le_trans (by
    have := production_le_outcomeEntropy ρ
    exact mul_le_mul_of_nonneg_left this bath.kT_pos.le) cycle.totalHeat_ge

end Unification.CellBio
