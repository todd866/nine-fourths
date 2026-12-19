import Unification.CellBio.OscillatorRegister

/-!
# The thermal case: a mode no finite ensemble exhausts

`OscillatorRegister` proves step 5 -- a readout's entropy production is at most the
Born entropy of its outcomes -- for a state of finite rank on a state space of any
dimension. A thermally occupied mode is not of finite rank, and registration does
not make it so (pinching never lowers rank), so that result does not reach such a
state directly.

This file does not remove that obstruction; it goes around it. The route is to
bound what a **finite portion of the ensemble** produces, and to let the idealised
state appear only as a limit. Nothing here constructs the trace-class operator `ρ`
or its entropy, and nothing here proves the inequality *for* `ρ`.

A `CountableReadout` is a readout with finitely many outcomes applied to a state
presented as a countable ensemble: `comp b j = Π_b (w j)` with
`∑_b ∑'_j ‖comp b j‖² = 1`. The index `j` runs over **ensemble members** -- for a
thermal mode, energy levels -- and not over registrations; a record of the readout
has one entry, whatever the ensemble's length. Then

* `trunc N` is the ensemble cut at its first `N` members, renormalised -- a
  finite-rank `MixedReadout`, so `production_le_bornEntropy` applies verbatim;
* `weight N` is the share of the state that cut carries, `tendsto_weight` says it
  tends to one, and `eventually_weight_pos` says the cuts are eventually non-trivial;
* `production_le_truncEntropy` is the sharp inequality for each cut, with no `ε`;
* `tendsto_truncEntropy`: the cuts' outcome distributions converge to the mode's
  own, and so do their entropies -- which needs only that the number of *outcomes*
  is finite, never that the ensemble is;
* `eventually_production_le`: hence for every `ε > 0`, all sufficiently deep cuts
  produce at most `H(p) + ε`, where `H(p)` is the mode's outcome entropy;
* `heat_ge_production_trunc`: and the registration cycle charges `k_B T` times the
  production of each cut.

`thermalMode` carries this out for the mode itself: levels `n` occupied as
`(1-x) xⁿ` on `ℓ²(ℕ, ℂ)`, read by a detector distinguishing the ground state from
the rest. `thermalMode_weight` computes the share the first `N` levels carry as
exactly `1 - xᴺ`, which is never `1` -- no finite cut exhausts a thermal mode --
and `thermalMode_bornDist_false`/`_true` give the outcome distribution as
`(1-x, x)`, so the bound in the limit is the binary entropy of the ground-state
occupation.

**The detector matters, and one witness is empty.** A detector diagonal in the
number basis commutes with the thermal state, and reads populations it does not
disturb: `thermalMode_production_eq_zero` proves its production is exactly zero at
every cut, so for that witness the inequality is only `0 ≤ H(p)`. The content is in
`thermalRotated`: the same state, presented in the ensemble `(|0⟩ ± |1⟩)/√2` for
its two lowest levels, read by the same detector. There the detector does not
commute with the state, `thermalRotated_production_pos` proves the production of a
two-member cut is *strictly* positive, and `thermalRotated_heat_pos` turns that
into a strictly positive floor on the heat the cycle must export.

**What is and is not claimed.** The bound is on the production of each finite cut
of the ensemble, and on the limit of those bounds. It is *not* phrased as
`S(P(ρ)) - S(ρ)` for the idealised operator `ρ`; identifying the limit with that
difference is a reading, and it is the step that would need operator entropy and
its lower semicontinuity. What replaces it here is weaker and honest: every finite
record of a thermal mode obeys step 5, and the bounds converge.
-/
noncomputable section
namespace Unification.CellBio

open Unification.MeasurementAsErasure Unification.Landauer Unification.Quantum Matrix Filter
open scoped InnerProductSpace ComplexOrder Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {β : Type*} [Fintype β]

/-- A finite sum of convergent sequences converges to the sum of the limits. Stated
here because this Mathlib has no `tendsto_finset_sum`; the sum is over the
**outcomes**, which are finite, and that is the only finiteness the mode's case
needs. -/
private theorem tendsto_sum_of_tendsto {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (a : ι → ℝ) (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((h i (Finset.mem_insert_self i s)).add
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- A readout with outcomes `β` applied to a state presented as a **countable**
ensemble: outcome `b`'s share of ensemble member `j` is `comp b j`. No finiteness
of the ensemble, and none of the state space. -/
structure CountableReadout (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (β : Type*) [Fintype β] where
  /-- The component in outcome `b` of ensemble member `j`. -/
  comp : β → ℕ → H
  /-- Distinct outcomes are orthogonal, across the whole ensemble. -/
  ortho : ∀ b b' : β, b ≠ b' → ∀ j j' : ℕ, ⟪comp b j, comp b' j'⟫_ℂ = 0
  /-- Each outcome's share is summable. -/
  summable : ∀ b : β, Summable fun j : ℕ => ‖comp b j‖ ^ 2
  /-- The ensemble is normalised. -/
  normalised : ∑ b : β, ∑' j : ℕ, ‖comp b j‖ ^ 2 = 1

namespace CountableReadout

variable (S : CountableReadout H β)

/-- Born's rule for the mode. -/
def bornDist : ProbDist β where
  prob b := ∑' j : ℕ, ‖S.comp b j‖ ^ 2
  nonneg b := tsum_nonneg fun j => by positivity
  sum_eq_one := S.normalised

/-- **The share of the state the ensemble's first `N` members carry.** -/
def weight (N : ℕ) : ℝ := ∑ b : β, ∑ j ∈ Finset.range N, ‖S.comp b j‖ ^ 2

theorem weight_nonneg (N : ℕ) : 0 ≤ S.weight N :=
  Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun j _ => by positivity

/-- **In the limit a record holds the whole state.** (Monotonicity in `N` is not
claimed here; only the limit is used.) -/
theorem tendsto_weight : Tendsto S.weight atTop (𝓝 1) := by
  have h : Tendsto (fun N => ∑ b : β, ∑ j ∈ Finset.range N, ‖S.comp b j‖ ^ 2) atTop
      (𝓝 (∑ b : β, ∑' j : ℕ, ‖S.comp b j‖ ^ 2)) :=
    tendsto_sum_of_tendsto _ _ _ fun b _ => (S.summable b).hasSum.tendsto_sum_nat
  rw [S.normalised] at h
  exact h

/-- **The ensemble cut at its first `N` members**, renormalised: a finite-rank
readout, to which every theorem of `MixedReadout` applies. -/
def trunc (N : ℕ) (hN : 0 < S.weight N) : MixedReadout H β (Fin N) where
  comp b k := (((Real.sqrt (S.weight N))⁻¹ : ℝ) : ℂ) • S.comp b (k : ℕ)
  ortho b b' h k k' := by
    rw [inner_smul_left, inner_smul_right, S.ortho b b' h, mul_zero, mul_zero]
  normalised := by
    have hw : (0:ℝ) ≤ S.weight N := S.weight_nonneg N
    have hc : ‖(((Real.sqrt (S.weight N))⁻¹ : ℝ) : ℂ)‖ ^ 2 = (S.weight N)⁻¹ := by
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0:ℝ) ≤ (Real.sqrt (S.weight N))⁻¹), inv_pow,
        Real.sq_sqrt hw]
    have hstep : ∀ b : β, ∑ k : Fin N,
        ‖(((Real.sqrt (S.weight N))⁻¹ : ℝ) : ℂ) • S.comp b (k : ℕ)‖ ^ 2
        = (S.weight N)⁻¹ * ∑ j ∈ Finset.range N, ‖S.comp b j‖ ^ 2 := by
      intro b
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun j => (S.weight N)⁻¹ * ‖S.comp b j‖ ^ 2)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [norm_smul, mul_pow, hc]
    simp only [hstep]
    rw [← Finset.mul_sum, ← weight]
    exact inv_mul_cancel₀ (ne_of_gt hN)

/-- The outcome distribution the cut at `N` members shows. -/
def truncProb (N : ℕ) (b : β) : ℝ :=
  (∑ j ∈ Finset.range N, ‖S.comp b j‖ ^ 2) / S.weight N

theorem trunc_bornDist_prob (N : ℕ) (hN : 0 < S.weight N) (b : β) :
    (S.trunc N hN).bornDist.prob b = S.truncProb N b := by
  have hw : (0:ℝ) ≤ S.weight N := S.weight_nonneg N
  have hc : ‖(((Real.sqrt (S.weight N))⁻¹ : ℝ) : ℂ)‖ ^ 2 = (S.weight N)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (Real.sqrt (S.weight N))⁻¹), inv_pow,
      Real.sq_sqrt hw]
  show ∑ k : Fin N, ‖(((Real.sqrt (S.weight N))⁻¹ : ℝ) : ℂ) • S.comp b (k : ℕ)‖ ^ 2
      = S.truncProb N b
  rw [truncProb, div_eq_inv_mul, Finset.mul_sum,
    ← Fin.sum_univ_eq_sum_range (fun j => (S.weight N)⁻¹ * ‖S.comp b j‖ ^ 2)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [norm_smul, mul_pow, hc]

/-- The entropy of the outcome distribution the cut at `N` members shows. -/
def truncEntropy (N : ℕ) : ℝ := ∑ b : β, Real.negMulLog (S.truncProb N b)

theorem shannonEntropy_trunc_bornDist (N : ℕ) (hN : 0 < S.weight N) :
    shannonEntropy (S.trunc N hN).bornDist = S.truncEntropy N := by
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [S.trunc_bornDist_prob N hN b]

/-- **The records' outcome entropies converge to the mode's.** This is where the
finiteness that matters is used, and it is the finiteness of the *outcomes*: the
sum over `β` is finite, so continuity of `negMulLog` suffices and the ensemble may
be as infinite as it likes. -/
theorem tendsto_truncEntropy :
    Tendsto S.truncEntropy atTop (𝓝 (shannonEntropy S.bornDist)) := by
  have hb : ∀ b : β, Tendsto (fun N => S.truncProb N b) atTop (𝓝 (S.bornDist.prob b)) := by
    intro b
    have hnum : Tendsto (fun N => ∑ j ∈ Finset.range N, ‖S.comp b j‖ ^ 2) atTop
        (𝓝 (S.bornDist.prob b)) := (S.summable b).hasSum.tendsto_sum_nat
    have hden : Tendsto S.weight atTop (𝓝 1) := S.tendsto_weight
    have h2 := hnum.div hden one_ne_zero
    rw [div_one] at h2
    exact h2
  have h : Tendsto (fun N => ∑ b : β, Real.negMulLog (S.truncProb N b)) atTop
      (𝓝 (∑ b : β, Real.negMulLog (S.bornDist.prob b))) :=
    tendsto_sum_of_tendsto _ _ _ fun b _ =>
      (Real.continuous_negMulLog.tendsto _).comp (hb b)
  exact h

/-- **The sharp inequality, record by record.** No limit and no `ε`: each record's
production is at most the outcome entropy that record itself shows. -/
theorem production_le_truncEntropy [DecidableEq β] (N : ℕ) (hN : 0 < S.weight N) :
    vonNeumannEntropy (S.trunc N hN).joint - vonNeumannEntropy (S.trunc N hN).state
      ≤ S.truncEntropy N := by
  have hb := (S.trunc N hN).production_le_bornEntropy
  rwa [S.shannonEntropy_trunc_bornDist N hN] at hb

/-- The statements about cuts are not vacuous: deep enough cuts carry positive
weight, so `trunc` applies to them. -/
theorem eventually_weight_pos : ∀ᶠ N in atTop, 0 < S.weight N :=
  S.tendsto_weight.eventually (eventually_gt_nhds (by norm_num : (0:ℝ) < 1))

/-- **Step 5 for every finite cut of an unbounded ensemble.** For every `ε > 0`,
every sufficiently deep cut of the mode produces at most the mode's own outcome
entropy, up to `ε`. No entropy of an operator of infinite rank occurs in the
statement or the proof -- and none is claimed for one either. -/
theorem eventually_production_le [DecidableEq β] (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ hN : 0 < S.weight N,
      vonNeumannEntropy (S.trunc N hN).joint - vonNeumannEntropy (S.trunc N hN).state
        ≤ shannonEntropy S.bornDist + ε := by
  have hlt : shannonEntropy S.bornDist < shannonEntropy S.bornDist + ε := by linarith
  have hev : ∀ᶠ N in atTop, S.truncEntropy N ≤ shannonEntropy S.bornDist + ε :=
    S.tendsto_truncEntropy.eventually (eventually_le_nhds hlt)
  filter_upwards [hev] with N hNe hN
  have hb := (S.trunc N hN).production_le_bornEntropy
  rw [S.shannonEntropy_trunc_bornDist N hN] at hb
  linarith

/-- **And the cycle pays for it.** Each cut's registration cycle exports at least
`k_B T` times the entropy that cut's readout produced. -/
theorem heat_ge_production_trunc [DecidableEq β] {bath : ThermalBath} (N : ℕ) (hN : 0 < S.weight N)
    (cycle : RegistrationCycle bath (S.trunc N hN).bornDist) :
    bath.kT * (vonNeumannEntropy (S.trunc N hN).joint
        - vonNeumannEntropy (S.trunc N hN).state)
      ≤ cycle.totalHeat :=
  (S.trunc N hN).heat_ge_production_mixed cycle

/-- Every cut's production is nonnegative, so the bound is on a production. -/
theorem production_trunc_nonneg [DecidableEq β] (N : ℕ) (hN : 0 < S.weight N) :
    0 ≤ vonNeumannEntropy (S.trunc N hN).joint - vonNeumannEntropy (S.trunc N hN).state :=
  (S.trunc N hN).production_nonneg

end CountableReadout

/-! ### The thermal mode itself

Level `n` of a single mode, occupied with weight `(1-x) xⁿ` for `0 < x < 1`, read
by a detector that distinguishes the ground state from everything else. Every level
carries weight, so no finite cut of the ensemble exhausts the state:
`thermalMode_weight` is exactly `1 - xᴺ`, never `1`. (That the state is of infinite
*rank* is not proved here -- there is no operator in this file to take the rank of;
what is proved is that no finite cut carries all the weight.) -/

/-- The amplitude of level `j` in the thermal ensemble. -/
noncomputable def thermalAmp (x : ℝ) (j : ℕ) : ℂ :=
  ((Real.sqrt ((1 - x) * x ^ j) : ℝ) : ℂ)

theorem norm_sq_thermalSingle (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (j : ℕ) :
    ‖lp.single (E := fun _ : ℕ => ℂ) 2 j (thermalAmp x j)‖ ^ 2 = (1 - x) * x ^ j := by
  have hnn : (0:ℝ) ≤ (1 - x) * x ^ j := by
    have : (0:ℝ) ≤ 1 - x := by linarith
    positivity
  rw [lp.norm_single (show (0:ENNReal) < 2 by norm_num), thermalAmp, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hnn]

/-- Outcome `true`'s share is summable: it is dominated by the geometric series. -/
theorem summable_thermalExcited (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    Summable fun j : ℕ => ‖(if j = 0 then (0 : lp (fun _ : ℕ => ℂ) 2)
      else lp.single (E := fun _ : ℕ => ℂ) 2 j (thermalAmp x j))‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
    ((summable_geometric_of_lt_one hx0.le hx1).mul_left (1 - x))
  by_cases hj : j = 0
  · have hnn : (0:ℝ) ≤ (1 - x) * x ^ j := by
      have : (0:ℝ) ≤ 1 - x := by linarith
      positivity
    simpa [hj] using hnn
  · simp only [hj, ite_false]
    rw [norm_sq_thermalSingle x hx0 hx1 j]

/-- The ground state carries weight `1 - x`. -/
theorem tsum_thermalGround (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    ∑' j : ℕ, ‖(if j = 0 then lp.single (E := fun _ : ℕ => ℂ) 2 0 (thermalAmp x 0)
      else (0 : lp (fun _ : ℕ => ℂ) 2))‖ ^ 2 = 1 - x := by
  rw [tsum_eq_single 0 (fun j hj => by simp [hj])]
  simpa using norm_sq_thermalSingle x hx0 hx1 0

/-- Everything above the ground state carries weight `x`. -/
theorem tsum_thermalExcited (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    ∑' j : ℕ, ‖(if j = 0 then (0 : lp (fun _ : ℕ => ℂ) 2)
      else lp.single (E := fun _ : ℕ => ℂ) 2 j (thermalAmp x j))‖ ^ 2 = x := by
  have hx1' : (1:ℝ) - x ≠ 0 := by linarith
  rw [(summable_thermalExcited x hx0 hx1).tsum_eq_zero_add]
  have hzero : ‖(if (0:ℕ) = 0 then (0 : lp (fun _ : ℕ => ℂ) 2)
      else lp.single (E := fun _ : ℕ => ℂ) 2 0 (thermalAmp x 0))‖ ^ 2 = 0 := by simp
  have hshift : ∀ j : ℕ, ‖(if j + 1 = 0 then (0 : lp (fun _ : ℕ => ℂ) 2)
      else lp.single (E := fun _ : ℕ => ℂ) 2 (j + 1) (thermalAmp x (j + 1)))‖ ^ 2
      = (1 - x) * x * x ^ j := by
    intro j
    have hne : ¬ (j + 1 = 0) := Nat.succ_ne_zero j
    simp only [hne, ite_false]
    rw [norm_sq_thermalSingle x hx0 hx1 (j + 1)]
    ring
  rw [hzero, zero_add]
  simp only [hshift]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hx0.le hx1]
  field_simp

/-- **A thermally occupied mode**, read by a ground-state detector. `false` is the
ground state, `true` is everything above it. -/
noncomputable def thermalMode (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    CountableReadout (lp (fun _ : ℕ => ℂ) 2) Bool where
  comp t j :=
    match t with
    | false => if j = 0 then lp.single (E := fun _ : ℕ => ℂ) 2 0 (thermalAmp x 0) else 0
    | true => if j = 0 then 0 else lp.single (E := fun _ : ℕ => ℂ) 2 j (thermalAmp x j)
  ortho t t' htt j j' := by
    have hsingle : ∀ (i k : ℕ) (a b : ℂ), i ≠ k →
        ⟪lp.single (E := fun _ : ℕ => ℂ) 2 i a,
          lp.single (E := fun _ : ℕ => ℂ) 2 k b⟫_ℂ = 0 := by
      intro i k a b h
      rw [lp.inner_single_left, lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 k b h, inner_zero_right]
    cases t <;> cases t'
    · exact absurd rfl htt
    · by_cases hj : j = 0 <;> by_cases hj' : j' = 0
      · simp [hj, hj']
      · simpa [hj, hj'] using hsingle 0 j' (thermalAmp x 0) (thermalAmp x j') (Ne.symm hj')
      · simp [hj]
      · simp [hj]
    · by_cases hj : j = 0 <;> by_cases hj' : j' = 0
      · simp [hj]
      · simp [hj]
      · simpa [hj, hj'] using hsingle j 0 (thermalAmp x j) (thermalAmp x 0) hj
      · simp [hj']
    · exact absurd rfl htt
  summable t := by
    cases t
    · refine summable_of_ne_finset_zero (s := {0}) fun j hj => ?_
      simp only [Finset.mem_singleton] at hj
      simp [hj]
    · exact summable_thermalExcited x hx0 hx1
  normalised := by
    rw [Fintype.sum_bool]
    show ∑' j : ℕ, ‖(if j = 0 then (0 : lp (fun _ : ℕ => ℂ) 2)
        else lp.single (E := fun _ : ℕ => ℂ) 2 j (thermalAmp x j))‖ ^ 2
      + ∑' j : ℕ, ‖(if j = 0 then lp.single (E := fun _ : ℕ => ℂ) 2 0 (thermalAmp x 0)
        else 0)‖ ^ 2 = 1
    rw [tsum_thermalGround x hx0 hx1, tsum_thermalExcited x hx0 hx1]
    ring


/-! #### What the thermal mode's records hold, and what they cost -/

theorem thermalMode_bornDist_false (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    (thermalMode x hx0 hx1).bornDist.prob false = 1 - x :=
  tsum_thermalGround x hx0 hx1

theorem thermalMode_bornDist_true (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    (thermalMode x hx0 hx1).bornDist.prob true = x :=
  tsum_thermalExcited x hx0 hx1

/-- **The mode's outcome entropy** is the binary entropy of its ground-state
occupation. -/
theorem thermalMode_shannonEntropy (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    shannonEntropy (thermalMode x hx0 hx1).bornDist
      = Real.negMulLog x + Real.negMulLog (1 - x) := by
  rw [shannonEntropy, Fintype.sum_bool, thermalMode_bornDist_true x hx0 hx1,
    thermalMode_bornDist_false x hx0 hx1]

/-- **The share of the mode its first `N` levels carry**: exactly
`1 - xᴺ`. -/
theorem thermalMode_weight (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (N : ℕ) :
    (thermalMode x hx0 hx1).weight N = 1 - x ^ N := by
  have hxne : x ≠ 1 := ne_of_lt hx1
  have hterm : ∀ j : ℕ, ‖(thermalMode x hx0 hx1).comp true j‖ ^ 2
      + ‖(thermalMode x hx0 hx1).comp false j‖ ^ 2 = (1 - x) * x ^ j := by
    intro j
    by_cases hj : j = 0
    · subst hj
      have h0 := norm_sq_thermalSingle x hx0 hx1 0
      show ‖(if (0:ℕ) = 0 then (0 : lp (fun _ : ℕ => ℂ) 2)
          else lp.single (E := fun _ : ℕ => ℂ) 2 0 (thermalAmp x 0))‖ ^ 2
        + ‖(if (0:ℕ) = 0 then lp.single (E := fun _ : ℕ => ℂ) 2 0 (thermalAmp x 0)
          else (0 : lp (fun _ : ℕ => ℂ) 2))‖ ^ 2 = (1 - x) * x ^ 0
      simp only [ite_true, norm_zero]
      rw [h0]
      ring
    · have hj' := norm_sq_thermalSingle x hx0 hx1 j
      show ‖(if j = 0 then (0 : lp (fun _ : ℕ => ℂ) 2)
          else lp.single (E := fun _ : ℕ => ℂ) 2 j (thermalAmp x j))‖ ^ 2
        + ‖(if j = 0 then lp.single (E := fun _ : ℕ => ℂ) 2 0 (thermalAmp x 0)
          else (0 : lp (fun _ : ℕ => ℂ) 2))‖ ^ 2 = (1 - x) * x ^ j
      simp only [hj, ite_false, norm_zero]
      rw [hj']
      ring
  rw [CountableReadout.weight, Fintype.sum_bool, ← Finset.sum_add_distrib]
  simp only [hterm]
  rw [← Finset.mul_sum, geom_sum_eq hxne]
  field_simp
  ring

/-- **No finite record exhausts a thermal mode.** -/
theorem thermalMode_weight_lt_one (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (N : ℕ) :
    (thermalMode x hx0 hx1).weight N < 1 := by
  rw [thermalMode_weight x hx0 hx1 N]
  have : 0 < x ^ N := pow_pos hx0 N
  linarith

/-- But every cut past the first level holds something, so the bound
below is not vacuous. -/
theorem thermalMode_weight_pos (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) {N : ℕ} (hN : 1 ≤ N) :
    0 < (thermalMode x hx0 hx1).weight N := by
  rw [thermalMode_weight x hx0 hx1 N]
  have hlt : x ^ N < 1 := pow_lt_one₀ hx0.le hx1 (by omega)
  linarith

/-- **Step 5 for every finite cut of a thermally occupied mode.** Every sufficiently
deep cut produces at most the binary entropy of the mode's ground-state occupation,
up to `ε`. No finite cut exhausts the mode (`thermalMode_weight_lt_one`), and no
entropy of an operator of infinite rank appears anywhere in the proof -- nor is the
inequality claimed for such an operator. Note that for *this* detector the left
side is identically zero (`thermalMode_production_eq_zero`); the witness with
content is `thermalRotated`. -/
theorem thermalMode_eventually_production_le (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ hN : 0 < (thermalMode x hx0 hx1).weight N,
      vonNeumannEntropy ((thermalMode x hx0 hx1).trunc N hN).joint
          - vonNeumannEntropy ((thermalMode x hx0 hx1).trunc N hN).state
        ≤ (Real.negMulLog x + Real.negMulLog (1 - x)) + ε := by
  have h := (thermalMode x hx0 hx1).eventually_production_le ε hε
  rw [thermalMode_shannonEntropy x hx0 hx1] at h
  exact h

/-- **The same bound with nothing left to discharge.** For a thermal mode every
cut past the first level has positive weight, so the hypothesis is
derived rather than assumed and the statement cannot be vacuous. -/
theorem thermalMode_eventually_production_le_of_one_le (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ hN : 1 ≤ N,
      vonNeumannEntropy ((thermalMode x hx0 hx1).trunc N
            (thermalMode_weight_pos x hx0 hx1 hN)).joint
          - vonNeumannEntropy ((thermalMode x hx0 hx1).trunc N
            (thermalMode_weight_pos x hx0 hx1 hN)).state
        ≤ (Real.negMulLog x + Real.negMulLog (1 - x)) + ε := by
  filter_upwards [thermalMode_eventually_production_le x hx0 hx1 ε hε] with N hN hone
  exact hN (thermalMode_weight_pos x hx0 hx1 hone)

/-! #### The ground-state detector commutes with the mode, and so records nothing

This is the check any witness has to pass, and the first version of this section
did not: a detector diagonal in the number basis reads populations it does not
disturb. Its production is exactly zero, so it tests the inequality on `0 ≤ H(p)`
and says nothing about the bound. The non-commuting case is below. -/

/-- The thermal family is orthogonal outright, not only across outcomes. -/
theorem thermalMode_inner_eq_zero (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (b b' : Bool) (j j' : ℕ) (h : (b, j) ≠ (b', j')) :
    ⟪(thermalMode x hx0 hx1).comp b j, (thermalMode x hx0 hx1).comp b' j'⟫_ℂ = 0 := by
  have hsingle : ∀ (i k : ℕ) (a c : ℂ), i ≠ k →
      ⟪lp.single (E := fun _ : ℕ => ℂ) 2 i a,
        lp.single (E := fun _ : ℕ => ℂ) 2 k c⟫_ℂ = 0 := by
    intro i k a c hik
    rw [lp.inner_single_left, lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 k c hik,
      inner_zero_right]
  by_cases hbb : b = b'
  · subst hbb
    have hjj : j ≠ j' := fun hj => h (by rw [hj])
    cases b
    · by_cases hj : j = 0
      · have hj' : j' ≠ 0 := fun h0 => hjj (hj.trans h0.symm)
        have e2 : (thermalMode x hx0 hx1).comp false j' = 0 := by
          simp only [thermalMode, hj', ite_false]
        rw [e2, inner_zero_right]
      · have e1 : (thermalMode x hx0 hx1).comp false j = 0 := by
          simp only [thermalMode, hj, ite_false]
        rw [e1, inner_zero_left]
    · by_cases hj : j = 0
      · have e1 : (thermalMode x hx0 hx1).comp true j = 0 := by
          simp only [thermalMode, hj, ite_true]
        rw [e1, inner_zero_left]
      · by_cases hj' : j' = 0
        · have e2 : (thermalMode x hx0 hx1).comp true j' = 0 := by
            simp only [thermalMode, hj', ite_true]
          rw [e2, inner_zero_right]
        · have e1 : (thermalMode x hx0 hx1).comp true j
              = lp.single (E := fun _ : ℕ => ℂ) 2 j (thermalAmp x j) := by
            simp only [thermalMode, hj, ite_false]
          have e2 : (thermalMode x hx0 hx1).comp true j'
              = lp.single (E := fun _ : ℕ => ℂ) 2 j' (thermalAmp x j') := by
            simp only [thermalMode, hj', ite_false]
          rw [e1, e2]
          exact hsingle j j' (thermalAmp x j) (thermalAmp x j') hjj
  · exact (thermalMode x hx0 hx1).ortho b b' hbb j j'

/-- Each level belongs to one outcome: the detector is sharp on the ensemble. -/
theorem thermalMode_sharp (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (j : ℕ) (b b' : Bool)
    (hb : (thermalMode x hx0 hx1).comp b j ≠ 0)
    (hb' : (thermalMode x hx0 hx1).comp b' j ≠ 0) : b = b' := by
  by_cases hj : j = 0
  · subst hj
    cases b <;> cases b' <;> simp_all only [thermalMode, ite_true, ne_eq, not_true_eq_false]
  · cases b <;> cases b' <;> simp_all only [thermalMode, ite_false, ne_eq, not_true_eq_false]

/-- **The ground-state detector produces nothing**, at every truncation. -/
theorem thermalMode_production_eq_zero (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (N : ℕ)
    (hN : 0 < (thermalMode x hx0 hx1).weight N) :
    vonNeumannEntropy ((thermalMode x hx0 hx1).trunc N hN).joint
      - vonNeumannEntropy ((thermalMode x hx0 hx1).trunc N hN).state = 0 := by
  refine MixedReadout.production_eq_zero_of_sharp _ (fun b b' j j' hne => ?_)
    (fun j b b' hb hb' => ?_)
  · show ⟪(((Real.sqrt ((thermalMode x hx0 hx1).weight N))⁻¹ : ℝ) : ℂ)
        • (thermalMode x hx0 hx1).comp b (j : ℕ),
      (((Real.sqrt ((thermalMode x hx0 hx1).weight N))⁻¹ : ℝ) : ℂ)
        • (thermalMode x hx0 hx1).comp b' (j' : ℕ)⟫_ℂ = 0
    rw [inner_smul_left, inner_smul_right,
      thermalMode_inner_eq_zero x hx0 hx1 b b' (j : ℕ) (j' : ℕ)
        (by simpa [Prod.ext_iff, Fin.val_inj] using hne),
      mul_zero, mul_zero]
  · have hc : (((Real.sqrt ((thermalMode x hx0 hx1).weight N))⁻¹ : ℝ) : ℂ) ≠ 0 := by
      simp only [ne_eq, Complex.ofReal_eq_zero, inv_eq_zero]
      exact ne_of_gt (Real.sqrt_pos.mpr hN)
    refine thermalMode_sharp x hx0 hx1 (j : ℕ) b b' ?_ ?_
    · intro h0
      exact hb (by show _ • _ = 0; rw [h0, smul_zero])
    · intro h0
      exact hb' (by show _ • _ = 0; rw [h0, smul_zero])

/-! ### A detector that does *not* commute with the mode

The ground-state detector above reads the number basis, which is why it produces
nothing. Rotate the two lowest levels of the ensemble into the superpositions
`(|0⟩ ± |1⟩)/√2` -- the same state up to a change of ensemble, since an ensemble is
a presentation, not a state -- and keep the same detector. Now the detector's
outcomes do not align with the ensemble, the record's joint entropy exceeds the
mode's, and the production is *strictly positive*: the bound has content. -/

/-- Half a thermal weight, as an amplitude: the two lowest levels are shared. -/
noncomputable def rotAmp (x : ℝ) (j : ℕ) : ℂ :=
  ((Real.sqrt ((1 - x) * x ^ j / 2) : ℝ) : ℂ)

private theorem rot_nonneg {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (j : ℕ) :
    (0:ℝ) ≤ (1 - x) * x ^ j / 2 := by
  have h1 : (0:ℝ) ≤ 1 - x := by linarith
  positivity

theorem norm_sq_rotSingle (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (i j : ℕ) :
    ‖lp.single (E := fun _ : ℕ => ℂ) 2 i (rotAmp x j)‖ ^ 2 = (1 - x) * x ^ j / 2 := by
  rw [lp.norm_single (show (0:ENNReal) < 2 by norm_num), rotAmp, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (rot_nonneg hx0 hx1 j)]

theorem norm_sq_rotSingle_neg (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (i j : ℕ) :
    ‖lp.single (E := fun _ : ℕ => ℂ) 2 i (-(rotAmp x j))‖ ^ 2 = (1 - x) * x ^ j / 2 := by
  rw [lp.norm_single (show (0:ENNReal) < 2 by norm_num), norm_neg, rotAmp, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (rot_nonneg hx0 hx1 j)]

/-- The inner product of two amplitudes carried on the same level. -/
theorem inner_single_same (i : ℕ) (a b : ℂ) :
    ⟪lp.single (E := fun _ : ℕ => ℂ) 2 i a, lp.single (E := fun _ : ℕ => ℂ) 2 i b⟫_ℂ
      = (starRingEnd ℂ) a * b := by
  rw [lp.inner_single_left, lp.single_apply_self]
  exact RCLike.inner_apply' a b

/-- The rotated ensemble: levels `0` and `1` of the thermal mode, presented in the
basis `(|0⟩ ± |1⟩)/√2`, with the rest of the ladder untouched. Outcome `false`
collects the amplitudes the detector sends to the ground state. -/
noncomputable def rotComp (x : ℝ) : Bool → ℕ → lp (fun _ : ℕ => ℂ) 2
  | false, j => if j = 0 then lp.single (E := fun _ : ℕ => ℂ) 2 0 (rotAmp x 0)
      else if j = 1 then lp.single (E := fun _ : ℕ => ℂ) 2 0 (rotAmp x 1) else 0
  | true, j => if j = 0 then lp.single (E := fun _ : ℕ => ℂ) 2 1 (rotAmp x 0)
      else if j = 1 then lp.single (E := fun _ : ℕ => ℂ) 2 1 (-(rotAmp x 1))
      else lp.single (E := fun _ : ℕ => ℂ) 2 j (thermalAmp x j)

theorem rotComp_false_zero (x : ℝ) :
    rotComp x false 0 = lp.single (E := fun _ : ℕ => ℂ) 2 0 (rotAmp x 0) := rfl

theorem rotComp_false_one (x : ℝ) :
    rotComp x false 1 = lp.single (E := fun _ : ℕ => ℂ) 2 0 (rotAmp x 1) := rfl

theorem rotComp_false_of_two_le (x : ℝ) {j : ℕ} (hj : 2 ≤ j) : rotComp x false j = 0 := by
  have h0 : j ≠ 0 := by omega
  have h1 : j ≠ 1 := by omega
  simp only [rotComp, h0, h1, ite_false]

theorem rotComp_true_zero (x : ℝ) :
    rotComp x true 0 = lp.single (E := fun _ : ℕ => ℂ) 2 1 (rotAmp x 0) := rfl

theorem rotComp_true_one (x : ℝ) :
    rotComp x true 1 = lp.single (E := fun _ : ℕ => ℂ) 2 1 (-(rotAmp x 1)) := rfl

theorem rotComp_true_of_two_le (x : ℝ) {j : ℕ} (hj : 2 ≤ j) :
    rotComp x true j = lp.single (E := fun _ : ℕ => ℂ) 2 j (thermalAmp x j) := by
  have h0 : j ≠ 0 := by omega
  have h1 : j ≠ 1 := by omega
  simp only [rotComp, h0, h1, ite_false]

/-- Every amplitude of outcome `false` sits on level `0`, every amplitude of
outcome `true` on a level above it: the two outcomes stay orthogonal. -/
theorem rotComp_ortho (x : ℝ) (j j' : ℕ) : ⟪rotComp x false j, rotComp x true j'⟫_ℂ = 0 := by
  have hsingle : ∀ (i k : ℕ) (a b : ℂ), i ≠ k →
      ⟪lp.single (E := fun _ : ℕ => ℂ) 2 i a,
        lp.single (E := fun _ : ℕ => ℂ) 2 k b⟫_ℂ = 0 := by
    intro i k a b h
    rw [lp.inner_single_left, lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 k b h, inner_zero_right]
  rcases Nat.lt_or_ge j 2 with hj | hj
  · rcases Nat.lt_or_ge j' 2 with hj' | hj'
    · interval_cases j <;> interval_cases j' <;>
        [skip; skip; skip; skip] <;>
        simp only [rotComp_false_zero, rotComp_false_one, rotComp_true_zero, rotComp_true_one] <;>
        exact hsingle 0 1 _ _ (by norm_num)
    · interval_cases j <;>
        simp only [rotComp_false_zero, rotComp_false_one, rotComp_true_of_two_le x hj'] <;>
        exact hsingle 0 j' _ _ (by omega)
  · rw [rotComp_false_of_two_le x hj, inner_zero_left]

/-- Outcome `true`'s weights are summable: they are dominated by the ladder. -/
theorem summable_rotTrue (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    Summable fun j : ℕ => ‖rotComp x true j‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
    ((summable_geometric_of_lt_one hx0.le hx1).mul_left (1 - x))
  have h1 : (0:ℝ) ≤ 1 - x := by linarith
  rcases Nat.lt_or_ge j 2 with hj | hj
  · interval_cases j
    · rw [rotComp_true_zero, norm_sq_rotSingle x hx0 hx1]
      nlinarith [pow_pos hx0 0]
    · rw [rotComp_true_one, norm_sq_rotSingle_neg x hx0 hx1]
      nlinarith [pow_pos hx0 1]
  · rw [rotComp_true_of_two_le x hj, norm_sq_thermalSingle x hx0 hx1]

/-- **The rotated thermal mode.** The same state as `thermalMode`, presented in a
basis the detector does not share. -/
noncomputable def thermalRotated (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    CountableReadout (lp (fun _ : ℕ => ℂ) 2) Bool where
  comp := rotComp x
  ortho t t' htt j j' := by
    cases t <;> cases t'
    · exact absurd rfl htt
    · exact rotComp_ortho x j j'
    · rw [← inner_conj_symm, rotComp_ortho x j' j, map_zero]
    · exact absurd rfl htt
  summable t := by
    cases t
    · refine summable_of_ne_finset_zero (s := {0, 1}) fun j hj => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [rotComp_false_of_two_le x (by omega), norm_zero]
      norm_num
    · exact summable_rotTrue x hx0 hx1
  normalised := by
    have h1 : (0:ℝ) ≤ 1 - x := by linarith
    have hfalse : ∑' j : ℕ, ‖rotComp x false j‖ ^ 2 = (1 - x) / 2 + (1 - x) * x / 2 := by
      rw [tsum_eq_sum (s := {0, 1}) (fun j hj => ?_)]
      · rw [Finset.sum_insert (by norm_num), Finset.sum_singleton,
          rotComp_false_zero, rotComp_false_one,
          norm_sq_rotSingle x hx0 hx1, norm_sq_rotSingle x hx0 hx1]
        norm_num
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        rw [rotComp_false_of_two_le x (by omega), norm_zero]
        norm_num
    have hg : Summable fun j : ℕ => ‖(if j = 0 then (0 : lp (fun _ : ℕ => ℂ) 2)
        else lp.single (E := fun _ : ℕ => ℂ) 2 j (thermalAmp x j))‖ ^ 2 :=
      summable_thermalExcited x hx0 hx1
    have hh : Summable fun j : ℕ => (if j = 0 then (1 - x) / 2
        else if j = 1 then -((1 - x) * x / 2) else 0) := by
      refine summable_of_ne_finset_zero (s := {0, 1}) fun j hj => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp only [hj.1, hj.2, ite_false]
    have hpt : ∀ j : ℕ, ‖rotComp x true j‖ ^ 2
        = ‖(if j = 0 then (0 : lp (fun _ : ℕ => ℂ) 2)
            else lp.single (E := fun _ : ℕ => ℂ) 2 j (thermalAmp x j))‖ ^ 2
          + (if j = 0 then (1 - x) / 2 else if j = 1 then -((1 - x) * x / 2) else 0) := by
      intro j
      rcases Nat.lt_or_ge j 2 with hj | hj
      · interval_cases j
        · rw [rotComp_true_zero, norm_sq_rotSingle x hx0 hx1]
          norm_num
        · rw [rotComp_true_one, norm_sq_rotSingle_neg x hx0 hx1]
          simp only [one_ne_zero, ite_false, ite_true]
          rw [norm_sq_thermalSingle x hx0 hx1 1]
          ring
      · have h0 : j ≠ 0 := by omega
        have h1' : j ≠ 1 := by omega
        rw [rotComp_true_of_two_le x hj]
        simp only [h0, h1', ite_false, add_zero]
    have htrue : ∑' j : ℕ, ‖rotComp x true j‖ ^ 2
        = x + ((1 - x) / 2 - (1 - x) * x / 2) := by
      rw [tsum_congr hpt, hg.tsum_add hh, tsum_thermalExcited x hx0 hx1,
        tsum_eq_sum (s := {0, 1}) (fun j hj => ?_)]
      · rw [Finset.sum_insert (by norm_num), Finset.sum_singleton]
        norm_num
        ring
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp only [hj.1, hj.2, ite_false]
    rw [Fintype.sum_bool, htrue, hfalse]
    ring

/-- A two-member cut of the rotated ensemble carries weight `1 - x²`. -/
theorem thermalRotated_weight_two (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    (thermalRotated x hx0 hx1).weight 2 = 1 - x ^ 2 := by
  have hone : ∀ b : Bool, ∑ j ∈ Finset.range 2, ‖rotComp x b j‖ ^ 2
      = (1 - x) / 2 + (1 - x) * x / 2 := by
    intro b
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    cases b
    · rw [rotComp_false_zero, rotComp_false_one, norm_sq_rotSingle x hx0 hx1,
        norm_sq_rotSingle x hx0 hx1]
      norm_num
    · rw [rotComp_true_zero, rotComp_true_one, norm_sq_rotSingle x hx0 hx1,
        norm_sq_rotSingle_neg x hx0 hx1]
      norm_num
  show ∑ b : Bool, ∑ j ∈ Finset.range 2, ‖rotComp x b j‖ ^ 2 = 1 - x ^ 2
  rw [Fintype.sum_bool, hone, hone]
  ring

theorem thermalRotated_weight_two_pos (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    0 < (thermalRotated x hx0 hx1).weight 2 := by
  rw [thermalRotated_weight_two x hx0 hx1]
  nlinarith

/-- **The rotated mode's record produces strictly positive entropy.** The detector
no longer commutes with the state, the joint record carries more entropy than the
state it was taken from, and the heat bound therefore bounds something nonzero. -/
theorem thermalRotated_production_pos (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hN : 0 < (thermalRotated x hx0 hx1).weight 2) :
    0 < vonNeumannEntropy ((thermalRotated x hx0 hx1).trunc 2 hN).joint
      - vonNeumannEntropy ((thermalRotated x hx0 hx1).trunc 2 hN).state := by
  set w : ℝ := (thermalRotated x hx0 hx1).weight 2 with hw
  set c : ℂ := (((Real.sqrt w)⁻¹ : ℝ) : ℂ) with hc
  have hcne : (starRingEnd ℂ) c * c ≠ 0 := by
    have hs : (0:ℝ) < Real.sqrt w := Real.sqrt_pos.mpr hN
    have : c ≠ 0 := by
      rw [hc, ne_eq, Complex.ofReal_eq_zero, inv_eq_zero]
      exact ne_of_gt hs
    exact mul_ne_zero (by simpa using this) this
  -- the two outcomes' Gram matrices, before renormalisation
  set A : Matrix (Fin 2) (Fin 2) ℂ := gramMatrix (fun m : Fin 2 => rotComp x false (m : ℕ)) with hA
  set B : Matrix (Fin 2) (Fin 2) ℂ := gramMatrix (fun m : Fin 2 => rotComp x true (m : ℕ)) with hB
  have ha0 : (0:ℝ) ≤ (1 - x) * x ^ 0 / 2 := rot_nonneg hx0 hx1 0
  have ha1 : (0:ℝ) ≤ (1 - x) * x ^ 1 / 2 := rot_nonneg hx0 hx1 1
  have hmul : ∀ j k : ℕ, (starRingEnd ℂ) (rotAmp x j) * rotAmp x k
      = ((Real.sqrt ((1 - x) * x ^ j / 2) * Real.sqrt ((1 - x) * x ^ k / 2) : ℝ) : ℂ) := by
    intro j k
    rw [rotAmp, rotAmp, Complex.conj_ofReal, ← Complex.ofReal_mul]
  have hAB : A * B ≠ 0 := by
    intro hzero
    have h00 : (A * B) 0 0 = 0 := by rw [hzero]; simp
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h00
    simp only [hA, hB, gramMatrix_apply, Fin.isValue, Fin.val_zero, Fin.val_one,
      rotComp_false_zero, rotComp_false_one, rotComp_true_zero, rotComp_true_one,
      inner_single_same, map_neg, neg_mul, hmul] at h00
    have h00' : Real.sqrt ((1 - x) * x ^ 0 / 2) * Real.sqrt ((1 - x) * x ^ 0 / 2)
        * (Real.sqrt ((1 - x) * x ^ 0 / 2) * Real.sqrt ((1 - x) * x ^ 0 / 2))
        + Real.sqrt ((1 - x) * x ^ 0 / 2) * Real.sqrt ((1 - x) * x ^ 1 / 2)
          * -(Real.sqrt ((1 - x) * x ^ 1 / 2) * Real.sqrt ((1 - x) * x ^ 0 / 2)) = 0 := by
      exact_mod_cast h00
    clear h00
    rename' h00' => h00
    have hP : Real.sqrt ((1 - x) * x ^ 0 / 2) * Real.sqrt ((1 - x) * x ^ 0 / 2)
        * (Real.sqrt ((1 - x) * x ^ 0 / 2) * Real.sqrt ((1 - x) * x ^ 0 / 2))
        = ((1 - x) * x ^ 0 / 2) * ((1 - x) * x ^ 0 / 2) := by
      rw [Real.mul_self_sqrt ha0]
    have hQR : Real.sqrt ((1 - x) * x ^ 0 / 2) * Real.sqrt ((1 - x) * x ^ 1 / 2)
        * (Real.sqrt ((1 - x) * x ^ 1 / 2) * Real.sqrt ((1 - x) * x ^ 0 / 2))
        = ((1 - x) * x ^ 0 / 2) * ((1 - x) * x ^ 1 / 2) := by
      have e : Real.sqrt ((1 - x) * x ^ 0 / 2) * Real.sqrt ((1 - x) * x ^ 1 / 2)
          * (Real.sqrt ((1 - x) * x ^ 1 / 2) * Real.sqrt ((1 - x) * x ^ 0 / 2))
          = (Real.sqrt ((1 - x) * x ^ 0 / 2) * Real.sqrt ((1 - x) * x ^ 0 / 2))
            * (Real.sqrt ((1 - x) * x ^ 1 / 2) * Real.sqrt ((1 - x) * x ^ 1 / 2)) := by ring
      rw [e, Real.mul_self_sqrt ha0, Real.mul_self_sqrt ha1]
    have hcomb : Real.sqrt ((1 - x) * x ^ 0 / 2) * Real.sqrt ((1 - x) * x ^ 1 / 2)
        * -(Real.sqrt ((1 - x) * x ^ 1 / 2) * Real.sqrt ((1 - x) * x ^ 0 / 2))
        = -(((1 - x) * x ^ 0 / 2) * ((1 - x) * x ^ 1 / 2)) := by
      rw [← hQR]; ring
    rw [hP, hcomb] at h00
    simp only [pow_zero, pow_one, mul_one] at h00
    have h1 : (0:ℝ) < 1 - x := by linarith
    nlinarith [h00, mul_pos (mul_pos h1 h1) h1]
  refine ((thermalRotated x hx0 hx1).trunc 2 hN).production_pos_of_gram_mul_ne_zero
    (b := false) (b' := true) (by simp) ?_
  have hcompf : ((thermalRotated x hx0 hx1).trunc 2 hN).comp false
      = fun m : Fin 2 => c • rotComp x false (m : ℕ) := rfl
  have hcompt : ((thermalRotated x hx0 hx1).trunc 2 hN).comp true
      = fun m : Fin 2 => c • rotComp x true (m : ℕ) := rfl
  rw [hcompf, hcompt, gramMatrix_smul, gramMatrix_smul, ← hA, ← hB,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  exact smul_ne_zero (mul_ne_zero hcne hcne) hAB

/-- **And so the cycle must export heat.** For the rotated mode the lower bound is
strictly positive: a registration of this record cannot be run for free. -/
theorem thermalRotated_heat_pos (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) {bath : ThermalBath}
    (cycle : RegistrationCycle bath
      ((thermalRotated x hx0 hx1).trunc 2 (thermalRotated_weight_two_pos x hx0 hx1)).bornDist) :
    0 < cycle.totalHeat := by
  have hprod := thermalRotated_production_pos x hx0 hx1 (thermalRotated_weight_two_pos x hx0 hx1)
  have hheat := (thermalRotated x hx0 hx1).heat_ge_production_trunc
    (bath := bath) 2 (thermalRotated_weight_two_pos x hx0 hx1) cycle
  have hkT := bath.kT_pos
  nlinarith [hheat, hprod, hkT]


end Unification.CellBio
end

section Audit
#print axioms Unification.CellBio.CountableReadout.tendsto_weight
#print axioms Unification.CellBio.CountableReadout.tendsto_truncEntropy
#print axioms Unification.CellBio.CountableReadout.eventually_production_le
#print axioms Unification.CellBio.CountableReadout.heat_ge_production_trunc
#print axioms Unification.CellBio.thermalMode
#print axioms Unification.CellBio.thermalMode_weight
#print axioms Unification.CellBio.thermalMode_shannonEntropy
#print axioms Unification.CellBio.thermalMode_eventually_production_le
#print axioms Unification.CellBio.thermalMode_eventually_production_le_of_one_le
#print axioms Unification.CellBio.thermalMode_weight_lt_one
#print axioms Unification.CellBio.CountableReadout.production_le_truncEntropy
#print axioms Unification.CellBio.CountableReadout.eventually_weight_pos
#print axioms Unification.CellBio.CountableReadout.production_trunc_nonneg
#print axioms Unification.CellBio.thermalMode_weight_pos
#print axioms Unification.CellBio.thermalMode_production_eq_zero
#print axioms Unification.CellBio.thermalRotated
#print axioms Unification.CellBio.thermalRotated_weight_two
#print axioms Unification.CellBio.thermalRotated_production_pos
#print axioms Unification.CellBio.thermalRotated_heat_pos
end Audit
