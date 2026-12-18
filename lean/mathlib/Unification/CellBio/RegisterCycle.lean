import Unification.EntanglementSharedStructure
import Unification.MeasurementAsErasure
import Unification.Landauer

/-!
# A cell's register: what a readout produces, and the floor under clearing it

A readout that resolves every basis state produces exactly the Shannon entropy of
its own outcome distribution less the entropy of the state read, and a register
that must be cleared before it registers again has `k_B T` times that production
as a floor on the heat it exports.

The BioSystems draft's Appendix D, step 5, gives the route to its quantum heat
inequality in two parts:

> The entropy produced in the system is at most the entropy of that label. A
> pointer of finite memory must be reset before it can register again, and the
> reset exports at least `k_B T` times the entropy of the label. So a count that
> keeps advancing in finite memory pays at least `k_B T` times the entropy it
> produced, over each cycle of record and reset.

The second part is already machine-checked and merged, as
`Landauer.RegistrationCycle.reset_heat_ge` and `.totalHeat_ge` (Bennett 1982).
This file supplies the first part **for the finest readout in a basis**: one whose
projectors are rank one, so that the readout resolves every basis state. It then
chains the two.

Dephasing in a basis takes `ρ` to the diagonal matrix of its own diagonal, whose
spectrum **is** that diagonal, so its von Neumann entropy is exactly the Shannon
entropy of the outcome distribution. The entropy produced is that minus `S ρ`, and
`S ρ ≥ 0`, so the production is at most the label entropy, with equality exactly
when `S ρ = 0`.

* `entropy_pinch_self_eq_outcomeEntropy`: dephasing in a basis produces a state
  whose entropy is the Shannon entropy of the readout's outcome distribution. This
  is the one identity the file turns on, and it is a specialisation: the entropy of
  a diagonal density matrix is `EntanglementSharedStructure.vonNeumannEntropy_diagonal`,
  which the repository already carried, and what is added here is that the
  rank-one pinch of `ρ` is such a matrix, with `ρ`'s own diagonal as its spectrum.
* `production_le_outcomeEntropy`: **step 5's first inequality**, for the finest
  readout in a basis: the entropy produced is at most the entropy of the label.
  Said plainly, the identity above is the whole of it; on top of that identity this
  inequality is `S ρ ≥ 0` and nothing more, by the merged
  `EntanglementSharedStructure.vonNeumannEntropy_nonneg`. Nobody should mistake it
  for the general case.
* `production_le_finest_outcomeEntropy`: and for **any** cut, coarse or fine, the
  production is at most the entropy of the *finest* label, since a cut leaves the
  diagonal alone and refining a readout can only raise the entropy. This is not
  step 5 for a coarse cut -- step 5 asks for the cut's own label entropy, which is
  smaller -- but it is a bound that holds for every readout, and
  `heat_ge_production_of_cut` charges it.
* `production_eq_outcomeEntropy_iff_zero_entropy`: with equality exactly when the
  state read was pure -- the draft's equal superposition.
* `heat_ge_production`: **the chain.** A register that must be cleared before it
  can register again exports at least `k_B T` times the entropy the readout
  produced.

**READING.** A cell that reads its own membrane, writes a mark, and must restore
the register -- pump the gradients back -- before it can respond again is the
biological picture. The theorem says that cycle cannot cost less than `k_B T`
times the entropy the readout produced. It says this for a register whose
microstates are in bijection with the states read, which is a full-resolution
register, not a one-bit mark: a **threshold** readout, the two-outcome case the
draft's proposed test describes, is a coarse cut and is not covered *by this file*
-- it is covered by `Unification.CellBio.CoarseReadout`, which proves step 5 for
every cut and every state; see below for what this file does and does not add.
And where `ρ` has no coherence in its own basis the production is zero, so the
floor is zero, which is not the same as the cycle being free: `0 ≤ totalHeat` is
then all that is left of the charge, and `write_heat_nonneg` gives that much
unconditionally.

**Not claimed here.** Step 5's inequality for a coarser cut, where two or more
basis states share a label -- including the threshold readout just named.
`production_le_outcomeEntropy` is for `blk = id`, whose projectors are rank one.
What this file proves for every cut is the weaker
`production_le_finest_outcomeEntropy`, whose right-hand side is the finest label's
entropy rather than the cut's own; the two coincide exactly when the cut is the
finest one. The general statement `S(P ρ) - S ρ ≤ H p` is **proved**, in
`Unification.CellBio.CoarseReadout` (`production_le_labelEntropy`,
`heat_ge_production_of_blocks`), by the route sketched when this file was written:
not concavity, which points the other way (it gives `S(∑ pᵦ ρᵦ) ≥ ∑ pᵦ S(ρᵦ)`,
whereas the step needed is `∑ pᵦ S(ρᵦ) ≤ S ρ`), but the Araki-Lieb triangle
inequality applied to the Stinespring dilation `V ψ = ∑ᵦ Πᵦ ψ ⊗ bᵦ`, under which
`S(V ρ V†) = S ρ`, one partial trace is `P ρ` and the other is `diag p`. Mathlib
still has no von Neumann entropy, so nothing was borrowed: Araki-Lieb and
subadditivity are both proved in `Unification.Quantum`. What this file does not
claim is that the dephasing is what a cell physically does, rather than a model of
it. That a readout with no production is
free, as against having a floor of zero. And
nothing here identifies `k_B T ln 2` with any particular cell's measured
metabolic cost: that comparison is in
[FOLD_DEPTH.md](../../../../docs/FOLD_DEPTH.md) for folding, and is not attempted
for a membrane.
-/

noncomputable section
namespace Unification.CellBio

open Unification.MeasurementAsErasure Unification.Landauer
open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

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
entropy of its own outcome distribution.** The entropy of a diagonal density
matrix is the merged `EntanglementSharedStructure.vonNeumannEntropy_diagonal`;
what is specific to the readout is that `pinch id ρ` is diagonal with `ρ`'s own
diagonal on it. -/
theorem entropy_pinch_self_eq_outcomeEntropy (ρ : DensityMatrix ι) :
    vonNeumannEntropy (pinchDensity (id : ι → ι) ρ) = shannonEntropy (outcomeDist ρ) := by
  refine EntanglementSharedStructure.vonNeumannEntropy_diagonal _
      (fun i => (ρ.mat i i).re) ?_ |>.trans ?_
  · rw [pinchDensity_mat, pinch_id_eq_diagonal]
    congr 1
    funext i
    exact (ρ.diag_eq_ofReal i).symm
  · rfl

/-- **Step 5's first inequality, for a readout in a basis.** The entropy the
dephasing produces is at most the Shannon entropy of the label it leaves. -/
theorem production_le_outcomeEntropy (ρ : DensityMatrix ι) :
    vonNeumannEntropy (pinchDensity (id : ι → ι) ρ) - vonNeumannEntropy ρ
      ≤ shannonEntropy (outcomeDist ρ) := by
  rw [entropy_pinch_self_eq_outcomeEntropy]
  linarith [EntanglementSharedStructure.vonNeumannEntropy_nonneg ρ]

/-- The diagonal survives any cut: pinching only kills entries off the blocks, and
a diagonal entry is never off its own block. -/
theorem pinch_diag_eq {β : Type*} [Fintype β] [DecidableEq β]
    (blk : ι → β) (A : Matrix ι ι ℂ) (i : ι) : pinch blk A i i = A i i := by
  rw [pinch_apply]; simp

/-- **Step 5's first inequality for *any* cut, against the finest label.** For
every readout `blk`, coarse or fine, the entropy produced is at most the Shannon
entropy of the *finest* label -- the diagonal of `ρ`. The route is the merged
`vonNeumann_pinch_ge` applied a second time: refining a coarse readout to the
finest one can only raise the entropy, and the finest one's value is the identity
above, because a cut leaves the diagonal alone.

**This is not step 5 for a coarse cut**, and must not be read as it. Step 5 asks
for the entropy of the *cut's own* label, `H p` over the blocks, which is smaller
than the finest label's entropy whenever any block holds more than one state. So
this bound is weaker exactly where a coarse cut differs from a fine one, and the
general statement is still out of reach -- see the module header for why, and for
why concavity is not the missing piece. -/
theorem production_le_finest_outcomeEntropy {β : Type*} [Fintype β] [DecidableEq β]
    (blk : ι → β) (ρ : DensityMatrix ι) :
    vonNeumannEntropy (pinchDensity blk ρ) - vonNeumannEntropy ρ
      ≤ shannonEntropy (outcomeDist ρ) := by
  have hrefine : vonNeumannEntropy (pinchDensity blk ρ)
      ≤ vonNeumannEntropy (pinchDensity (id : ι → ι) (pinchDensity blk ρ)) :=
    vonNeumann_pinch_ge _ _
  have hfinest : vonNeumannEntropy (pinchDensity (id : ι → ι) (pinchDensity blk ρ))
      = shannonEntropy (outcomeDist ρ) := by
    rw [entropy_pinch_self_eq_outcomeEntropy]
    unfold shannonEntropy outcomeDist
    exact Finset.sum_congr rfl fun i _ => by
      simp only [pinchDensity_mat, pinch_diag_eq]
  rw [hfinest] at hrefine
  linarith [EntanglementSharedStructure.vonNeumannEntropy_nonneg ρ]

/-- **And it is an equality exactly when `S ρ = 0`.** That is the pure case -- the
draft's equal superposition -- but purity itself is not what is proved: the
statement is about the entropy vanishing, and `S ρ = 0 ↔ ρ` pure is not proved
here. All of the label's entropy is produced in that case. -/
theorem production_eq_outcomeEntropy_iff_zero_entropy (ρ : DensityMatrix ι) :
    vonNeumannEntropy (pinchDensity (id : ι → ι) ρ) - vonNeumannEntropy ρ
        = shannonEntropy (outcomeDist ρ) ↔ vonNeumannEntropy ρ = 0 := by
  rw [entropy_pinch_self_eq_outcomeEntropy]
  constructor
  · intro h; linarith
  · intro h; rw [h]; ring

/-- **The chain.** A register that must be cleared before it can register again
exports at least `k_B T` times the entropy its readout produced. The write stage
cannot *extract* heat (`write_heat_nonneg`: `0 ≤ Q_write`, which is not the same as
being free) and the reset stage has the label's entropy as a floor
(`reset_heat_ge`: `k_B T * S ≤ Q_reset`; Bennett 1982, Landauer 1961); the
production is at most that entropy by `production_le_outcomeEntropy`.

Two honest qualifications. This bound is *weaker* than the merged
`RegistrationCycle.totalHeat_ge` it is derived from, which already gives
`k_B T * H p ≤ totalHeat`; since `S ρ ≥ 0`, what is added here is not
thermodynamic strength but the reading of the right-hand side as "the entropy the
readout produced". And the only physical *law* assumed is `second_law`, but
`RegistrationCycle` carries modelling hypotheses besides -- a perfect copy, an
exact reset to a deterministic blank, independence at the start, and a register
indexed by `ι` itself, one microstate per state read. -/
theorem heat_ge_production {bath : ThermalBath} (ρ : DensityMatrix ι)
    (cycle : RegistrationCycle bath (outcomeDist ρ)) :
    bath.kT * (vonNeumannEntropy (pinchDensity (id : ι → ι) ρ) - vonNeumannEntropy ρ)
      ≤ cycle.totalHeat :=
  le_trans (by
    have := production_le_outcomeEntropy ρ
    exact mul_le_mul_of_nonneg_left this bath.kT_pos.le) cycle.totalHeat_ge

/-! ### How far the any-cut bound sits above step 5's target -/

/-- Merging two outcomes into one loses entropy: `negMulLog` is superadditive on
the nonnegatives, because `x log x ≤ x log (x + y)` termwise. -/
theorem negMulLog_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.negMulLog (x + y) ≤ Real.negMulLog x + Real.negMulLog y := by
  rcases eq_or_lt_of_le (by positivity : (0:ℝ) ≤ x + y) with hzero | hpos
  · have hx0 : x = 0 := by linarith [hy, hzero.symm ▸ hx]
    have hy0 : y = 0 := by linarith [hx, hzero.symm ▸ hy]
    simp [hx0, hy0]
  · have hxlog : x * Real.log x ≤ x * Real.log (x + y) := by
      rcases eq_or_lt_of_le hx with h | h
      · simp [← h]
      · exact mul_le_mul_of_nonneg_left
          (Real.log_le_log h (by linarith)) hx
    have hylog : y * Real.log y ≤ y * Real.log (x + y) := by
      rcases eq_or_lt_of_le hy with h | h
      · simp [← h]
      · exact mul_le_mul_of_nonneg_left
          (Real.log_le_log h (by linarith)) hy
    simp only [Real.negMulLog, neg_mul]
    nlinarith [hxlog, hylog]

/-- Merging any finite family of outcomes into one loses entropy. -/
theorem negMulLog_sum_le_sum {ι' : Type*} (s : Finset ι') (f : ι' → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.negMulLog (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.negMulLog (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hA : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hS : 0 ≤ ∑ i ∈ s, f i :=
        Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
      refine le_trans (negMulLog_add_le hA hS) ?_
      have := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      linarith

/-- The distribution a **coarse** readout returns: each label carries the total
diagonal weight of the basis states it merges. -/
def labelDist {β : Type*} [Fintype β] [DecidableEq β] (blk : ι → β)
    (ρ : DensityMatrix ι) : ProbDist β where
  prob b := ∑ i ∈ Finset.univ.filter (fun i => blk i = b), (ρ.mat i i).re
  nonneg b := Finset.sum_nonneg fun i _ => (ρ.diag_nonneg_re i).1
  sum_eq_one := by
    classical
    rw [Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_univ (blk i))]
    exact (outcomeDist ρ).sum_eq_one

/-- **A coarse label carries no more entropy than the finest one.** Grouping
outcomes can only lose entropy, so step 5's own target for a cut sits at or below
the finest label's entropy. -/
theorem labelEntropy_le_outcomeEntropy {β : Type*} [Fintype β] [DecidableEq β]
    (blk : ι → β) (ρ : DensityMatrix ι) :
    shannonEntropy (labelDist blk ρ) ≤ shannonEntropy (outcomeDist ρ) := by
  classical
  have hgroup : ∑ b : β, ∑ i ∈ Finset.univ.filter (fun i => blk i = b),
      Real.negMulLog ((ρ.mat i i).re)
      = ∑ i : ι, Real.negMulLog ((ρ.mat i i).re) :=
    Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_univ (blk i)) _
  refine le_trans (Finset.sum_le_sum fun b _ => ?_) (le_of_eq hgroup)
  exact negMulLog_sum_le_sum _ _ fun i _ => (ρ.diag_nonneg_re i).1

/-- At the finest cut the coarse label *is* the finest one: each fibre of `id` is a
single basis state, so no weight is merged. This is why the shortfall below
vanishes there. -/
theorem labelEntropy_id_eq_outcomeEntropy (ρ : DensityMatrix ι) :
    shannonEntropy (labelDist (id : ι → ι) ρ) = shannonEntropy (outcomeDist ρ) := by
  classical
  unfold shannonEntropy labelDist outcomeDist
  exact Finset.sum_congr rfl fun b _ => by
    simp [Finset.filter_eq' (Finset.univ : Finset ι) b]

/-- **The exact shortfall.** `production_le_finest_outcomeEntropy` bounds the
production by the finest label's entropy; step 5 asks for the cut's own. The gap
between the two right-hand sides is `H(diag ρ) - H(p)`, and it is nonnegative, so
the bound proved here is never stronger than step 5's and is weaker by exactly
that much. For `blk = id` the gap is zero and the two coincide, which is
`production_le_outcomeEntropy`. -/
theorem finest_bound_shortfall_nonneg {β : Type*} [Fintype β] [DecidableEq β]
    (blk : ι → β) (ρ : DensityMatrix ι) :
    0 ≤ shannonEntropy (outcomeDist ρ) - shannonEntropy (labelDist blk ρ) := by
  linarith [labelEntropy_le_outcomeEntropy blk ρ]

/-- **The chain, for any cut.** A register fine enough to hold every state read,
cleared before it registers again, exports at least `k_B T` times the entropy
produced by *any* readout of that state -- coarse or fine. Same caveat as
`production_le_finest_outcomeEntropy`: the right-hand side is the finest label's
entropy, so for a coarse cut this is weaker than step 5 asks. -/
theorem heat_ge_production_of_cut {β : Type*} [Fintype β] [DecidableEq β]
    {bath : ThermalBath} (blk : ι → β) (ρ : DensityMatrix ι)
    (cycle : RegistrationCycle bath (outcomeDist ρ)) :
    bath.kT * (vonNeumannEntropy (pinchDensity blk ρ) - vonNeumannEntropy ρ)
      ≤ cycle.totalHeat :=
  le_trans (mul_le_mul_of_nonneg_left (production_le_finest_outcomeEntropy blk ρ)
    bath.kT_pos.le) cycle.totalHeat_ge

/-! ### What a coarse cut does and does not buy

A correction to an earlier reading of these results, kept because the shortcut it
rules out is a tempting one. It is tempting to say that if the cut leaves no
coherence *within* a block then step 5 becomes classical, because each block's
state is then diagonal and `S(ρ_b)` is a Shannon entropy. That is wrong. With
`ρ_b` diagonal the identity `∑_b p_b H(q|b) = H(q) - H(p)` turns step 5 into
`H(q) - H(p) ≤ S(ρ)`, whereas the classical grouping inequality proved above gives
`H(p) ≤ H(q)` -- the other direction, and no help. The coarse case was closed by
quantum means instead, in `Unification.CellBio.CoarseReadout`; these results say
what could be had without them, and the one case that is free outright is the
state with no coherence at all. -/

/-- **No within-block coherence.** Every off-diagonal entry of `ρ` connects two
states the cut separates; inside a block `ρ` is already diagonal. -/
def NoWithinBlockCoherence {β : Type*} (blk : ι → β) (ρ : DensityMatrix ι) : Prop :=
  ∀ i j : ι, i ≠ j → blk i = blk j → ρ.mat i j = 0

/-- **Such a cut is not coarse at all.** If the state has no within-block
coherence then pinching along `blk` is the *finest* pinching: the coarse readout
and the full dephasing give the same post-measurement state. -/
theorem pinchDensity_eq_id_of_noWithinBlockCoherence {β : Type*} [Fintype β] [DecidableEq β]
    (blk : ι → β) (ρ : DensityMatrix ι) (h : NoWithinBlockCoherence blk ρ) :
    pinchDensity blk ρ = pinchDensity (id : ι → ι) ρ := by
  apply DensityMatrix.ext
  rw [pinchDensity_mat, pinchDensity_mat]
  funext i j
  rw [pinch_apply, pinch_apply]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hb : blk i = blk j
    · simp [hij, hb, h i j hij hb]
    · simp [hij, hb]

/-- **What step 5 reduces to, for such a state.** The entropy the readout
produces is exactly the relative entropy between `ρ` and its full dephasing. So
step 5 asks for `D(ρ ‖ diag ρ) ≤ H(p)`: the coherence the readout destroys is
bounded by the entropy of the *coarse* label. That is still a quantum statement
-- the label entropy on the right can be as small as `log` of the number of
blocks while the left-hand side counts every basis state. Removing within-block
coherence does not make it classical. -/
theorem production_eq_relEnt_diag_of_noWithinBlockCoherence
    {β : Type*} [Fintype β] [DecidableEq β]
    (blk : ι → β) (ρ : DensityMatrix ι) (h : NoWithinBlockCoherence blk ρ) :
    vonNeumannEntropy (pinchDensity blk ρ) - vonNeumannEntropy ρ
      = quantumRelEnt ρ (pinchDensity (id : ι → ι) ρ) := by
  rw [pinchDensity_eq_id_of_noWithinBlockCoherence blk ρ h]
  exact vonNeumann_pinch_sub_eq_relEnt _ ρ

/-- **The case that is free.** If the state is already diagonal in the readout
basis -- no coherence at all, within blocks or across them -- then every cut
produces nothing. -/
theorem production_eq_zero_of_diagonal {β : Type*} [Fintype β] [DecidableEq β]
    (blk : ι → β) (ρ : DensityMatrix ι) (h : ∀ i j : ι, i ≠ j → ρ.mat i j = 0) :
    vonNeumannEntropy (pinchDensity blk ρ) - vonNeumannEntropy ρ = 0 :=
  sub_eq_zero.mpr ((vonNeumann_pinch_eq_iff blk ρ).mpr
    fun i j hne => h i j fun hij => hne (congrArg blk hij))

/-- **Step 5, for a classical state and any cut however coarse.** When the state
carries no coherence the production is zero, and the cycle's heat is nonnegative,
so the inequality holds with the *coarse* label entropy on the right -- which is
what step 5 asks. This was all the coarse case gave before Araki-Lieb was proved;
`CoarseReadout.heat_ge_production_of_blocks` now gives the same conclusion for
every state, and this is its no-coherence special case, proved without any of that
machinery. -/
theorem heat_ge_production_of_diagonal {β : Type*} [Fintype β] [DecidableEq β]
    {bath : ThermalBath} (blk : ι → β) (ρ : DensityMatrix ι)
    (h : ∀ i j : ι, i ≠ j → ρ.mat i j = 0)
    (cycle : RegistrationCycle bath (labelDist blk ρ)) :
    bath.kT * (vonNeumannEntropy (pinchDensity blk ρ) - vonNeumannEntropy ρ)
      ≤ cycle.totalHeat := by
  rw [production_eq_zero_of_diagonal blk ρ h, mul_zero]
  exact le_trans (mul_nonneg bath.kT_pos.le (shannonEntropy_nonneg _)) cycle.totalHeat_ge

end Unification.CellBio

section Audit
open Unification.CellBio
#print axioms Unification.CellBio.outcomeDist
#print axioms Unification.CellBio.pinch_id_eq_diagonal
#print axioms Unification.CellBio.entropy_pinch_self_eq_outcomeEntropy
#print axioms Unification.CellBio.production_le_outcomeEntropy
#print axioms Unification.CellBio.production_eq_outcomeEntropy_iff_zero_entropy
#print axioms Unification.CellBio.heat_ge_production
#print axioms Unification.CellBio.pinch_diag_eq
#print axioms Unification.CellBio.production_le_finest_outcomeEntropy
#print axioms Unification.CellBio.heat_ge_production_of_cut
#print axioms Unification.CellBio.negMulLog_add_le
#print axioms Unification.CellBio.negMulLog_sum_le_sum
#print axioms Unification.CellBio.labelDist
#print axioms Unification.CellBio.labelEntropy_le_outcomeEntropy
#print axioms Unification.CellBio.labelEntropy_id_eq_outcomeEntropy
#print axioms Unification.CellBio.finest_bound_shortfall_nonneg
#print axioms Unification.CellBio.NoWithinBlockCoherence
#print axioms Unification.CellBio.pinchDensity_eq_id_of_noWithinBlockCoherence
#print axioms Unification.CellBio.production_eq_relEnt_diag_of_noWithinBlockCoherence
#print axioms Unification.CellBio.production_eq_zero_of_diagonal
#print axioms Unification.CellBio.heat_ge_production_of_diagonal
end Audit
