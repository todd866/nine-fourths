import Speculative.Platonic
import Speculative.Regeneration.Response

/-!
# A lower bound on changed loop patterns from a conditional response

A fixed reader sees only the registration update in `Speculative.Platonic`.
A change in its response requires a changed closed-loop monomial and cannot
be a change of clock origins. A weighted bound allows arbitrary selection.

The application to the planarian figures in Durant et al. (2017) is conditional.
In particular the later failure risk for cryptic-origin double-headed animals
is unknown. See docs/REGENERATION.md for the cohort and measurement assumptions.
-/

namespace Speculative.Regeneration

open Unification Speculative.Platonic
open Unification.Clocks (ClockShift)
open scoped BigOperators

noncomputable section

variable {L V J ι Shadow Record : Type*} {k : ℕ}
    [AddCommGroup Shadow] [Module ℝ Shadow] [Module.Finite ℝ Shadow]
    [AddCommGroup Record] [Module ℝ Record]

/-- Each update acts on the whole and its record. A response function can
inspect the update, with no separate access to the route to the state. -/
abbrev Update (ι Record : Type*) :=
  CodeShadow.SliceTriple ι ℝ × Record → CodeShadow.SliceTriple ι ℝ × Record

/-- At least one monomial used by the reader has changed, and the two
inputs cannot be related by a shift of clock origins. A monomial may
itself be the product of several closed loops. -/
def LoopChange [Fintype L] [Fintype V] (patterns : J → Pattern L V)
    (x y : PairData L V) : Prop :=
  (¬ ∃ u : ClockShift V ℂ, shiftPair u x = y) ∧
    ∃ j, ∃ d ∈ (patterns j).val.support, Quantum.ClosedLoops d ∧
      (∏ e, x e ^ d e) ≠ ∏ e, y e ^ d e

theorem change_requires_loop [Fintype L] [Fintype V]
    (patterns : J → Pattern L V)
    (layer : CodeShadow.CodeLayer (J → ℂ) Shadow k) (write : Shadow →ₗ[ℝ] Record)
    {x y : PairData L V}
    (h : ingress (ι := ι) patterns layer write x ≠ ingress patterns layer write y) :
    LoopChange patterns x y := by
  classical
  refine ⟨fun e => h (ingress_eq_of_sameOrbit patterns layer write e), ?_⟩
  apply Classical.byContradiction
  intro hn
  apply h
  apply CodeShadow.shadowRegisterStep_factors_through_code
  refine congrArg layer.code ?_
  funext j
  unfold Pattern.value
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun d hd => ?_
  have hclosed := (mem_patternAlgebra_iff_loop_sum (patterns j).val).mp
    (patterns j).property d hd
  exact congrArg (fun z => (patterns j).val.coeff d * z)
    (Classical.byContradiction fun ne => hn ⟨j, d, hd, hclosed, ne⟩)

/-- Weight that crosses the distinction. The indicator has value one
even if the resulting change in risk is less than one. -/
def changedMass {I : Type*} (s : Finset I) (w : I → ℝ) (changed : I → Prop) : ℝ := by
  classical
  exact ∑ i ∈ s, if changed i then w i else 0

/-- The increase in risk on selected histories is paid for by moved mass.
Selection is encoded by a subset and may be correlated with either response.
Weights need not be uniform or normalised. -/
theorem risk_gain_le_changed {I : Type*} (s : Finset I)
    (w a b : I → ℝ) (changed : I → Prop)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, b i ≤ 1)
    (forces : ∀ i ∈ s, a i ≠ b i → changed i) :
    (∑ i ∈ s, w i * b i) - (∑ i ∈ s, w i * a i) ≤ changedMass s w changed := by
  classical
  unfold changedMass
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  split_ifs with h
  · exact (sub_le_self _ (mul_nonneg (hw i hi) (ha i hi))).trans
      (mul_le_of_le_one_right (hw i hi) (hb i hi))
  · have eq : a i = b i := Classical.byContradiction fun ne => h (forces i hi ne)
    rw [eq, sub_self]

/-- Only the selected subset s enters the sums. Direct failures on the
entire comparable population may be used as an upper bound on the direct
failure mass in s. The reader and its code are fixed across both histories. -/
theorem loop_mass_bound [Fintype L] [Fintype V] {I : Type*}
    (patterns : J → Pattern L V)
    (layer : CodeShadow.CodeLayer (J → ℂ) Shadow k) (write : Shadow →ₗ[ℝ] Record)
    (read : I → Update ι Record → ℝ) (hr : ∀ i z, UnitRate (read i z))
    (x y : I → PairData L V) (s : Finset I) (w : I → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    {p q b : ℝ}
    (direct : (∑ i ∈ s, w i * read i (ingress patterns layer write (x i))) ≤ b)
    (later : (∑ i ∈ s, w i * read i (ingress patterns layer write (y i))) = p*q) :
    p*q-b ≤ changedMass s w (fun i => LoopChange patterns (x i) (y i)) := by
  rw [← later]
  refine (sub_le_sub_left direct _).trans ?_
  refine risk_gain_le_changed s w (fun i => read i (ingress patterns layer write (x i)))
    (fun i => read i (ingress patterns layer write (y i))) _ hw ?_ ?_ ?_
  · exact fun i _ => (hr i _).1
  · exact fun i _ => (hr i _).2
  · intro i _ h
    exact change_requires_loop (ι := ι) patterns layer write
      (fun e => h (congrArg (read i) e))

/-- For positive selected mass p, the conditional fraction of changed
loops and the reference discrepancy together cover the selection gap. -/
theorem loop_or_route {p b q d mass : ℝ} (hp : 0 < p) (h : p*q-b ≤ mass) :
    d - b/p ≤ mass/p + (d-q) := by
  have e : q-b/p ≤ mass/p := by
    apply (le_div_iff₀ hp).mpr
    rw [sub_mul, div_mul_cancel₀ _ hp.ne', mul_comm q p]
    exact h
  linarith

/-- An illustration at the published margins with the extra hypothesis
that q equals the pooled reference rate. No such equality is inferred. -/
theorem common_response_minimum {mass : ℝ}
    (h : (23/100:ℝ)*(66/100) - 1/100 ≤ mass) :
    709/5000 ≤ mass ∧ 709/1150 ≤ mass/(23/100) := by
  constructor <;> linarith

end
end Speculative.Regeneration

#print axioms Speculative.Regeneration.change_requires_loop
#print axioms Speculative.Regeneration.risk_gain_le_changed
#print axioms Speculative.Regeneration.loop_mass_bound
#print axioms Speculative.Regeneration.loop_or_route
#print axioms Speculative.Regeneration.common_response_minimum
