import Speculative.Platonic
import Speculative.Regeneration.Response
import Speculative.Regeneration.RelativeTime
import Speculative.Regeneration.ClockCapacity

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

/-- A lower bound using only the share w of the target route in a
reference with risk d. Other routes may have any risk up to one. -/
theorem pooled_mass_bound {p q b mass w v d : ℝ}
    (hp : 0 ≤ p) (hw : UnitRate w) (hv : v ≤ 1)
    (mixing : d = w*q + (1-w)*v) (gain : p*q-b ≤ mass) :
    p*(d+w-1) - w*b ≤ w*mass := by
  have le : d+w-1 ≤ w*q := by
    linarith [mul_le_of_le_one_right (sub_nonneg.mpr hw.2) hv]
  linarith only [mul_le_mul_of_nonneg_left le hp, mul_le_mul_of_nonneg_left gain hw.1]

/-! ## A two-edge realisation

The fixed failure gate is visible to the product of two signed edges.
A uniform mask makes each individual edge uninformative about the word.
The reversible map acts on the word and auxiliary label, leaving the mask
alone. It is specified globally. No local implementation is assumed.
-/

/-- Gate membership coded by a sign. -/
def gateSign (i : ℕ) : ℂ := if i < 100 then 1 else -1

def maskedPair (i : ℕ) (r : Bool) : PairData Unit Bool := fun e =>
  if e.2.1 = e.2.2 then 1
  else (if r then (-1 : ℂ) else 1) * (if e.2.1 then gateSign i else 1)

/-- A single edge has the same two values up to permutation at every
word. Which permutation works is allowed to depend on the edge. -/
theorem single_edge (i j : ℕ) (e : Quantum.Entry Unit Bool) :
    (maskedPair i false e = maskedPair j false e ∧
     maskedPair i true e = maskedPair j true e) ∨
    (maskedPair i false e = maskedPair j true e ∧
     maskedPair i true e = maskedPair j false e) := by
  rcases e with ⟨_, a, b⟩
  cases a <;> cases b <;> by_cases hi : i < 100 <;> by_cases hj : j < 100 <;>
    simp [maskedPair, gateSign, hi, hj]

/-- The directed two-cycle as an element of the invariant algebra. -/
def twoCycle : Pattern Unit Bool := by
  refine ⟨MvPolynomial.X ((), false, true) * MvPolynomial.X ((), true, false), ?_⟩
  intro u x
  simp only [map_mul, MvPolynomial.eval_X, shiftPair, Clocks.shiftAction]
  field_simp

/-- Read one loop through the same code and register used in the general theorem. -/
def cycleLayer : CodeShadow.CodeLayer (Unit → ℂ) ℂ (Module.finrank ℝ ℂ) :=
  CodeShadow.CodeLayer.ofLinearSurjection (LinearMap.proj ())
    (fun z => ⟨fun _ => z, rfl⟩) rfl

def cycleUpdate (i : ℕ) (r : Bool) : Update Unit ℂ :=
  ingress (fun _ => twoCycle) cycleLayer LinearMap.id (maskedPair i r)

/-- The registration increment at the zero state is exactly the gate sign. -/
theorem read_cycle (i : ℕ) (r : Bool) :
    (cycleUpdate i r (0, 0)).2 = gateSign i := by
  change (0 : ℂ) + twoCycle.value (maskedPair i r) = gateSign i
  cases r <;> simp [twoCycle, Pattern.value, maskedPair]

/-- Exactly the words in [100,1518) change their loop pattern. This
attains the lower bound for the gate on the clean auxiliary slice. -/
theorem moved_iff (i : ℕ) (r : Bool) :
    LoopChange (fun _ : Unit => twoCycle)
        (maskedPair i r) (maskedPair (swapWord (i,0)).1 r) ↔
      100 ≤ i ∧ i < 1518 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro outside
    have same : gateSign i = gateSign (swapWord (i,0)).1 := by
      by_cases hi : i < 1518
      · have lo : i < 100 := by omega
        have hit := ((accepted_iff i).mpr hi).2
        simp only [gateSign, ite_eq_left lo, ite_eq_left hit]
      · have lo : ¬ i < 100 := by omega
        have fixed : swapWord (i, 0) = (i, 0) := by simp [swapWord, hi, lo]
        rw [fixed]
    apply h.1
    refine ⟨1, ?_⟩
    funext e
    simp [shiftPair, Clocks.shiftAction, maskedPair, same]
  · rintro ⟨lo, hi⟩
    have hit := ((accepted_iff i).mpr hi).2
    apply change_requires_loop (ι := Unit) _ cycleLayer LinearMap.id
    intro eq
    have h := congrArg (fun f : Update Unit ℂ => (f (0, 0)).2) eq
    change (cycleUpdate i r (0,0)).2 = (cycleUpdate (swapWord (i,0)).1 r (0,0)).2 at h
    rw [read_cycle, read_cycle] at h
    norm_num [gateSign, hit, Nat.not_lt.mpr lo] at h

/-- Compute the intermediate word, query the register into a separate
output bit, then run the transport backwards. The mask is read only. -/
def loopEcho (r : Bool) (z : (ℕ × ℕ) × Bool) : (ℕ × ℕ) × Bool := by
  classical
  let t := swapWord z.1
  exact (swapWord t, if (cycleUpdate t.1 r (0, 0)).2 = 1 then !z.2 else z.2)

/-- Every workspace coordinate is restored. The output may retain a
record of the intermediate gate, independently of the chosen mask. -/
theorem echo_spec (r : Bool) (z : ℕ × ℕ) (b : Bool) :
    loopEcho r (z, b) = (z, if (swapWord z).1 < 100 then !b else b) := by
  have h : swapWord (swapWord z) = z := reversible z
  by_cases hit : (swapWord z).1 < 100 <;>
    norm_num [loopEcho, h, read_cycle, gateSign, hit]

theorem echo_involutive (r : Bool) : Function.Involutive (loopEcho r) := by
  rintro ⟨z, b⟩
  rw [echo_spec, echo_spec]
  split <;> simp

/-- The response bit counts the 1,518 hits even after the workspace has
returned to its initial state. The selection contains the first 2,300 words. -/
theorem echo_hits (r : Bool) (i : ℕ) :
    (i < 2300 ∧ (loopEcho r ((i,0), false)).2 = true) ↔ i < 1518 := by
  rw [echo_spec, ← accepted_iff i]
  by_cases hit : (swapWord (i,0)).1 < 100 <;> simp [hit]

/-- The two binary symbols colliding at a site are signs on opposite
directed edges. Self-edges have value one. -/
def phasePair (a b : Bool) : PairData Unit Bool := fun e =>
  if e.2.1 = e.2.2 then 1 else if (if e.2.1 then b else a) then -1 else 1

/-- The local mismatch counter reads exactly the sign of the two-cycle
through the same registration update as the global example. -/
theorem local_cycle (a b : Bool) :
    (ingress (ι := Unit) (fun _ => twoCycle) cycleLayer LinearMap.id
      (phasePair a b) (0, 0)).2 = 1 - 2 * (LocalRing.miss a b : ℂ) := by
  change (0 : ℂ) + twoCycle.value (phasePair a b) = _
  cases a <;> cases b <;>
    norm_num [twoCycle, Pattern.value, phasePair, LocalRing.miss]

end
end Speculative.Regeneration

#print axioms Speculative.Regeneration.change_requires_loop
#print axioms Speculative.Regeneration.risk_gain_le_changed
#print axioms Speculative.Regeneration.loop_mass_bound
#print axioms Speculative.Regeneration.loop_or_route
#print axioms Speculative.Regeneration.common_response_minimum
#print axioms Speculative.Regeneration.pooled_mass_bound
#print axioms Speculative.Regeneration.single_edge
#print axioms Speculative.Regeneration.read_cycle
#print axioms Speculative.Regeneration.moved_iff
#print axioms Speculative.Regeneration.echo_spec
#print axioms Speculative.Regeneration.echo_involutive
#print axioms Speculative.Regeneration.echo_hits
#print axioms Speculative.Regeneration.local_cycle
