import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NeuroImaging.Ontology

/-!
# Passive Cable Theory and Branching Dendrites (Rall's 3/2 Power Law)

This module formalizes passive one-dimensional cable theory (Hodgkin & Rushton 1946) and
branching dendritic equivalence under Rall's 3/2 power rule (Rall 1959, 1962).

## Ontology reading

* **Flat vs branching geometry:** an unbranched passive cable is a flat 1D linear conduit with
  exponential electrotonic attenuation `V(x) = V₀ exp(-x / λ)`. Under Rall's 3/2 impedance-matching
  condition `d_p^(3/2) = ∑ d_j^(3/2)` and uniform distal electrotonic length `L`, a finite
  branching dendritic tree collapses identically to a single equivalent cylinder
  (`rall_tree_equivalent_cylinder`), eliminating branch-point reflections (`reflectionCoeff = 0`).
* **Where cuts are localized and paid for:** breaking the 3/2 match introduces reflections and
  electrically isolates dendritic sub-compartments where local threshold cuts can be written.
  Collapsing a `k`-branch Rall-matched tree to a single somatic registration cell reduces the
  Landauer lower bound on simultaneous independent compartment cuts from `k · k_B T ln 2` to
  `k_B T ln 2` (`rall_collapse_reduces_cut_floor`).

## Standard sources (verified)

* A. L. Hodgkin and W. A. H. Rushton (1946), *The electrical constants of a crustacean nerve
  fibre*, Proceedings of the Royal Society of London B 133:444–479,
  DOI `10.1098/rspb.1946.0024`.
* W. Rall (1959), *Branching dendritic trees and motoneuron membrane resistivity*,
  Experimental Neurology 1:491–527, DOI `10.1016/0014-4886(59)90046-9`.
* W. Rall (1962), *Theory of physiological properties of dendrites*,
  Annals of the New York Academy of Sciences 96:1071–1092,
  DOI `10.1111/j.1749-6632.1962.tb54120.x`.
* B. Hille (2001), *Ion Channels of Excitable Membranes*, 3rd ed., Sinauer Associates,
  ISBN `978-0-87893-321-1`.
-/

namespace NeuroImaging.Bio.Cable

open NeuroImaging.Ontology
open Unification.Registration

/-! ### 1. Passive cable parameters, length constant, and electrotonic distance -/

/-- Electrical parameters of a uniform passive cylindrical cable per unit length:
membrane resistance × unit length `r_m > 0` (`Ω·cm`), axial resistance per unit length
`r_i > 0` (`Ω/cm`), and membrane capacitance per unit length `c_m > 0` (`F/cm`). -/
structure CableParams where
  r_m : ℝ
  r_i : ℝ
  c_m : ℝ
  r_m_pos : 0 < r_m
  r_i_pos : 0 < r_i
  c_m_pos : 0 < c_m

namespace CableParams

/-- Cable space (length) constant `λ = √(r_m / r_i)`. -/
noncomputable def lengthConst (c : CableParams) : ℝ :=
  Real.sqrt (c.r_m / c.r_i)

/-- Cable time constant `τ = r_m c_m`. -/
def timeConst (c : CableParams) : ℝ :=
  c.r_m * c.c_m

/-- Dimensionless electrotonic distance `X = x / λ`. -/
noncomputable def electrotonicDist (c : CableParams) (x : ℝ) : ℝ :=
  x / c.lengthConst

theorem lengthConst_pos (c : CableParams) : 0 < c.lengthConst :=
  Real.sqrt_pos.mpr (div_pos c.r_m_pos c.r_i_pos)

theorem lengthConst_sq (c : CableParams) : c.lengthConst ^ 2 = c.r_m / c.r_i :=
  Real.sq_sqrt (div_pos c.r_m_pos c.r_i_pos).le

theorem timeConst_pos (c : CableParams) : 0 < c.timeConst :=
  mul_pos c.r_m_pos c.c_m_pos

theorem electrotonicDist_add (c : CableParams) (x y : ℝ) :
    c.electrotonicDist (x + y) = c.electrotonicDist x + c.electrotonicDist y := by
  unfold electrotonicDist
  ring

end CableParams

/-- Computable rational squared length constant `λ² = r_m / r_i`. -/
def lengthConstSqQ (r_m r_i : ℚ) : ℚ := r_m / r_i

/-- Computable rational time constant `τ = r_m c_m`. -/
def timeConstQ (r_m c_m : ℚ) : ℚ := r_m * c_m

theorem lengthConstSqQ_cast (r_m r_i : ℚ) :
    ((lengthConstSqQ r_m r_i : ℚ) : ℝ) = (r_m : ℝ) / (r_i : ℝ) := by
  simp [lengthConstSqQ]

theorem timeConstQ_cast (r_m c_m : ℚ) :
    ((timeConstQ r_m c_m : ℚ) : ℝ) = (r_m : ℝ) * (c_m : ℝ) := by
  simp [timeConstQ]

/-! ### 2. Steady-state passive cable equation and exponential decay solution -/

/-- Named hypothesis predicate for the time-dependent passive cable PDE
`τ ∂V/∂t = λ² ∂²V/∂x² - V` on a spatial domain (Hodgkin & Rushton 1946). -/
def SatisfiesPassiveCablePDE (c : CableParams) (V : ℝ → ℝ → ℝ) : Prop :=
  ∀ t x : ℝ,
    c.timeConst * deriv (fun s => V s x) t =
      c.lengthConst ^ 2 * deriv (fun y => deriv (V t) y) x - V t x

/-- Steady-state semi-infinite cable solution `V(x) = V₀ exp(-x / λ)`. -/
noncomputable def steadyDecay (c : CableParams) (V₀ x : ℝ) : ℝ :=
  V₀ * Real.exp (-x / c.lengthConst)

theorem steadyDecay_zero (c : CableParams) (V₀ : ℝ) :
    steadyDecay c V₀ 0 = V₀ := by
  simp [steadyDecay]

theorem steadyDecay_electrotonic (c : CableParams) (V₀ x : ℝ) :
    steadyDecay c V₀ x = V₀ * Real.exp (-c.electrotonicDist x) := by
  unfold steadyDecay CableParams.electrotonicDist
  ring_nf

/-- First spatial derivative of `steadyDecay`: `V'(x) = -(1 / λ) V(x)`. -/
theorem steadyDecay_hasDerivAt (c : CableParams) (V₀ x : ℝ) :
    HasDerivAt (steadyDecay c V₀) (-(1 / c.lengthConst) * steadyDecay c V₀ x) x := by
  have hlin : HasDerivAt (fun y : ℝ => -y / c.lengthConst) (-1 / c.lengthConst) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x).neg.div_const c.lengthConst
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (-y / c.lengthConst))
      (Real.exp (-x / c.lengthConst) * (-1 / c.lengthConst)) x := hlin.exp
  refine (hexp.const_mul V₀).congr_deriv ?_
  unfold steadyDecay
  ring

/-- Second spatial derivative of `steadyDecay`: `V''(x) = (1 / λ²) V(x)`. -/
theorem steadyDecay_hasSecondDerivAt (c : CableParams) (V₀ x : ℝ) :
    HasDerivAt (fun y => deriv (steadyDecay c V₀) y)
      ((1 / c.lengthConst ^ 2) * steadyDecay c V₀ x) x := by
  have hderiv : (fun y => deriv (steadyDecay c V₀) y) =
      fun y => -(1 / c.lengthConst) * steadyDecay c V₀ y := by
    funext y
    exact (steadyDecay_hasDerivAt c V₀ y).deriv
  rw [hderiv]
  refine ((steadyDecay_hasDerivAt c V₀ x).const_mul (-(1 / c.lengthConst))).congr_deriv ?_
  have hlam : c.lengthConst ≠ 0 := c.lengthConst_pos.ne'
  field_simp [hlam]

/-- **Steady-state passive cable ODE theorem:** `steadyDecay c V₀` solves
`λ² V''(x) = V(x)` (equivalently `(r_m / r_i) V''(x) = V(x)`) at every `x : ℝ`. -/
theorem steadyDecay_solves_cable_ode (c : CableParams) (V₀ x : ℝ) :
    c.lengthConst ^ 2 * deriv (fun y => deriv (steadyDecay c V₀) y) x =
      steadyDecay c V₀ x := by
  rw [(steadyDecay_hasSecondDerivAt c V₀ x).deriv]
  have hlam : c.lengthConst ≠ 0 := c.lengthConst_pos.ne'
  field_simp [hlam]

/-- As a stationary profile `(t, x) ↦ steadyDecay c V₀ x`, `steadyDecay` satisfies the full
passive cable PDE with `∂V/∂t = 0`. -/
theorem steadyDecay_satisfies_pde (c : CableParams) (V₀ : ℝ) :
    SatisfiesPassiveCablePDE c (fun _ x => steadyDecay c V₀ x) := by
  intro t x
  simp only [deriv_const, mul_zero, steadyDecay_solves_cable_ode, sub_self]

/-- For positive somatic depolarization `V₀ > 0`, steady-state cable potential strictly decreases
with distance `x`. -/
theorem steadyDecay_strictAnti (c : CableParams) {V₀ : ℝ} (hV₀ : 0 < V₀) :
    StrictAnti (steadyDecay c V₀) := by
  intro x₁ x₂ hx
  unfold steadyDecay
  apply mul_lt_mul_of_pos_left _ hV₀
  apply Real.exp_lt_exp.mpr
  exact div_lt_div_of_pos_right (neg_lt_neg hx) c.lengthConst_pos

/-! ### 3. Cylinder geometry and Rall's 3/2 power rule -/

/-- Characteristic semi-infinite input conductance of a cylindrical cable of diameter `d > 0`
with specific membrane resistivity `R_m > 0` and axial resistivity `R_i > 0`:
`G_∞(d) = (π / 2) (R_m R_i)^(-1/2) d^(3/2)` (Rall 1959). -/
noncomputable def semiInfConductance (R_m R_i d : ℝ) : ℝ :=
  (Real.pi / (2 * Real.sqrt (R_m * R_i))) * d ^ ((3 : ℝ) / 2)

/-- Specific conductance scale `κ = π / (2 √(R_m R_i))`. -/
noncomputable def cylinderConductanceScale (R_m R_i : ℝ) : ℝ :=
  Real.pi / (2 * Real.sqrt (R_m * R_i))

theorem cylinderConductanceScale_pos {R_m R_i : ℝ} (hRm : 0 < R_m) (hRi : 0 < R_i) :
    0 < cylinderConductanceScale R_m R_i := by
  unfold cylinderConductanceScale
  have hsq : 0 < Real.sqrt (R_m * R_i) := Real.sqrt_pos.mpr (mul_pos hRm hRi)
  positivity

/-- Diameter-dependent length constant of a cylinder with specific resistivities `R_m, R_i`:
from `r_m = R_m / (π d)` and `r_i = 4 R_i / (π d²)`, `λ = √(R_m d / (4 R_i))`. -/
theorem cylinder_lengthConst_sq {R_m R_i d : ℝ} (hd : 0 < d) (hRi : 0 < R_i) :
    (R_m / (Real.pi * d)) / (4 * R_i / (Real.pi * d ^ 2)) = R_m * d / (4 * R_i) := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi, hd.ne', hRi.ne']

/-- Rall's 3/2 power impedance-matching condition at a dendritic branch point:
`d_parent^(3/2) = ∑_{j} d_j^(3/2)` (Rall 1959, 1962). -/
def RallMatch (d_parent : ℝ) (daughters : List ℝ) : Prop :=
  d_parent ^ ((3 : ℝ) / 2) = (daughters.map (fun d => d ^ ((3 : ℝ) / 2))).sum

/-- Computable rational check for Rall's 3/2 rule parameterized by square-root diameters
`s = √d` (`s_p³ = ∑ s_j³`). -/
def rallSqrtCheckQ (s_parent : ℚ) (s_daughters : List ℚ) : Bool :=
  decide (s_parent ^ 3 = (s_daughters.map (fun s => s ^ 3)).sum)

/-- Exact equivalence between the rational square-root check and real `RallMatch` on squared
nonnegative rational parameters `d = s²`. -/
theorem rallSqrtCheckQ_iff_rallMatch (s_parent : ℚ) (s_daughters : List ℚ)
    (hp : 0 ≤ s_parent) (hd : ∀ s ∈ s_daughters, 0 ≤ s) :
    rallSqrtCheckQ s_parent s_daughters = true ↔
      RallMatch ((s_parent : ℝ) ^ 2) (s_daughters.map (fun s : ℚ => (s : ℝ) ^ 2)) := by
  have rpow_sq_three_halves : ∀ x : ℝ, 0 ≤ x → (x ^ 2) ^ ((3 : ℝ) / 2) = x ^ 3 := by
    intro x hx
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]
    norm_num
  have hsum :
      ((s_daughters.map (fun s : ℚ => (s : ℝ) ^ 2)).map (fun d => d ^ ((3 : ℝ) / 2))).sum =
        ((s_daughters.map (fun s : ℚ => s ^ 3)).sum : ℚ) := by
    induction s_daughters with
    | nil => simp
    | cons s tl ih =>
      have hs0 : (0 : ℝ) ≤ (s : ℝ) := Rat.cast_nonneg.mpr (hd s (by simp))
      have htl : ∀ t ∈ tl, 0 ≤ t := fun t ht => hd t (List.mem_cons_of_mem s ht)
      simp only [List.map_cons, List.sum_cons, Rat.cast_add, Rat.cast_pow]
      rw [rpow_sq_three_halves (s : ℝ) hs0]
      rw [ih htl]
  unfold rallSqrtCheckQ RallMatch
  rw [decide_eq_true_iff, rpow_sq_three_halves (s_parent : ℝ) (Rat.cast_nonneg.mpr hp), hsum]
  constructor
  · intro h
    have hc := congrArg (fun q : ℚ => (q : ℝ)) h
    simpa only [Rat.cast_pow] using hc
  · intro h
    exact Rat.cast_injective (α := ℝ) (by simpa only [Rat.cast_pow] using h)

/-- Voltage reflection coefficient `(G_p - G_load) / (G_p + G_load)` at a branch junction. -/
noncomputable def reflectionCoeff (G_parent G_load : ℝ) : ℝ :=
  (G_parent - G_load) / (G_parent + G_load)

/-- **Single-junction impedance matching:** under Rall's 3/2 rule, the parallel sum of
semi-infinite daughter conductances equals the parent's characteristic conductance and the
reflection coefficient vanishes identically. -/
theorem rall_impedance_match {R_m R_i d_parent : ℝ} {daughters : List ℝ}
    (hmatch : RallMatch d_parent daughters) :
    (daughters.map (semiInfConductance R_m R_i)).sum =
        semiInfConductance R_m R_i d_parent ∧
      reflectionCoeff (semiInfConductance R_m R_i d_parent)
        (daughters.map (semiInfConductance R_m R_i)).sum = 0 := by
  have hsum : (daughters.map (semiInfConductance R_m R_i)).sum =
      semiInfConductance R_m R_i d_parent := by
    unfold semiInfConductance
    rw [hmatch]
    have hfactor : ∀ (κ : ℝ) (xs : List ℝ),
        (xs.map (fun d => κ * d ^ ((3 : ℝ) / 2))).sum =
          κ * (xs.map (fun d => d ^ ((3 : ℝ) / 2))).sum := by
      intro κ xs
      induction xs with
      | nil => simp
      | cons d tl ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        ring
    exact hfactor (Real.pi / (2 * Real.sqrt (R_m * R_i))) daughters
  refine ⟨hsum, ?_⟩
  simp [reflectionCoeff, hsum]

/-! ### 4. Finite dendritic trees and Rall's equivalent-cylinder theorem -/

/-- Standard hyperbolic tangent addition identity:
`tanh(a + b) = (tanh a + tanh b) / (1 + tanh a * tanh b)`. -/
theorem tanh_add (a b : ℝ) :
    Real.tanh (a + b) = (Real.tanh a + Real.tanh b) / (1 + Real.tanh a * Real.tanh b) := by
  have hca : Real.cosh a ≠ 0 := (Real.cosh_pos a).ne'
  have hcb : Real.cosh b ≠ 0 := (Real.cosh_pos b).ne'
  have hcab : Real.cosh (a + b) ≠ 0 := (Real.cosh_pos (a + b)).ne'
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    Real.sinh_add, Real.cosh_add]
  have hdenom : 1 + Real.sinh a / Real.cosh a * (Real.sinh b / Real.cosh b) =
      (Real.cosh a * Real.cosh b + Real.sinh a * Real.sinh b) / (Real.cosh a * Real.cosh b) := by
    field_simp [hca, hcb]
  rw [hdenom]
  have hnum : Real.sinh a / Real.cosh a + Real.sinh b / Real.cosh b =
      (Real.sinh a * Real.cosh b + Real.cosh a * Real.sinh b) / (Real.cosh a * Real.cosh b) := by
    field_simp [hca, hcb]
  rw [hnum]
  have hcab' : Real.cosh a * Real.cosh b + Real.sinh a * Real.sinh b ≠ 0 := by
    simpa [Real.cosh_add] using hcab
  field_simp [hca, hcb, hcab']

/-- Input conductance transform of a finite cable segment with characteristic conductance `gInf`,
electrotonic length `l`, and distal load conductance `gLoad`:
`G_in = gInf * (gLoad + gInf * tanh l) / (gInf + gLoad * tanh l)`. -/
noncomputable def cableSegmentConductance (gInf l gLoad : ℝ) : ℝ :=
  gInf * (gLoad + gInf * Real.tanh l) / (gInf + gLoad * Real.tanh l)

/-- Computable rational version of the segment conductance step (with `tL = tanh l`). -/
def cableSegmentConductanceQ (gInf tL gLoad : ℚ) : ℚ :=
  gInf * (gLoad + gInf * tL) / (gInf + gLoad * tL)

theorem cableSegmentConductanceQ_cast (gInf tL gLoad : ℚ) :
    ((cableSegmentConductanceQ gInf tL gLoad : ℚ) : ℝ) =
      (gInf : ℝ) * ((gLoad : ℝ) + (gInf : ℝ) * (tL : ℝ)) /
        ((gInf : ℝ) + (gLoad : ℝ) * (tL : ℝ)) := by
  simp [cableSegmentConductanceQ]

/-- A finite rooted branching dendritic tree: each segment carries diameter `diam` and
electrotonic length `elecLen`. Terminal tips have sealed ends (`G_load = 0`). -/
inductive DendriteTree where
  | tip (diam elecLen : ℝ)
  | fork (diam elecLen : ℝ) (children : List DendriteTree)

namespace DendriteTree

/-- Diameter of the root segment of a dendritic tree. -/
def rootDiam : DendriteTree → ℝ
  | tip d _ => d
  | fork d _ _ => d

/-- Exact sealed-end input conductance of a finite dendritic tree with specific conductance
scale `κ = π / (2 √(R_m R_i))`. -/
noncomputable def inputConductance (κ : ℝ) : DendriteTree → ℝ
  | tip d l => cableSegmentConductance (κ * d ^ ((3 : ℝ) / 2)) l 0
  | fork d l cs =>
      cableSegmentConductance (κ * d ^ ((3 : ℝ) / 2)) l
        ((cs.map (inputConductance κ)).sum)

/-- Rall's equivalent-cylinder conditions for a finite tree of total electrotonic length `L`:
every segment has positive diameter and nonnegative electrotonic length, every branch satisfies
`d_p^(3/2) = ∑ d_j^(3/2)`, and every root-to-tip path has total electrotonic length `L`. -/
def IsRallMatched (L : ℝ) : DendriteTree → Prop
  | tip d l => 0 < d ∧ 0 ≤ l ∧ l = L
  | fork d l cs =>
      0 < d ∧ 0 ≤ l ∧ cs ≠ [] ∧
        RallMatch d (cs.map rootDiam) ∧
        ∀ c ∈ cs, IsRallMatched (L - l) c

/-- **Rall's equivalent-cylinder theorem (finite dendritic trees):**
Under Rall's 3/2 power rule and uniform root-to-tip electrotonic length `L`, the exact input
conductance of an arbitrarily deep finite branched dendritic tree equals the input conductance
`G_∞(d_root) * tanh(L)` of a single unbranched sealed-end cylinder of diameter `d_root` and
electrotonic length `L`. -/
theorem rall_tree_equivalent_cylinder {κ : ℝ} (hκ : 0 < κ) :
    ∀ (t : DendriteTree) (L : ℝ),
      t.IsRallMatched L →
      t.inputConductance κ = (κ * t.rootDiam ^ ((3 : ℝ) / 2)) * Real.tanh L
  | tip d l, L, h => by
      unfold IsRallMatched at h
      rcases h with ⟨hd, _, hl⟩
      subst hl
      have hg : 0 < κ * d ^ ((3 : ℝ) / 2) := mul_pos hκ (Real.rpow_pos_of_pos hd _)
      unfold inputConductance rootDiam cableSegmentConductance
      field_simp [hg.ne']
      ring
  | fork d l cs, L, h => by
      unfold IsRallMatched at h
      rcases h with ⟨hd, _, _, hmatch, hcs⟩
      have hg : 0 < κ * d ^ ((3 : ℝ) / 2) := mul_pos hκ (Real.rpow_pos_of_pos hd _)
      have hsum : (cs.map (inputConductance κ)).sum =
          (κ * d ^ ((3 : ℝ) / 2)) * Real.tanh (L - l) := by
        have hmap : cs.map (inputConductance κ) =
            cs.map (fun c => (κ * c.rootDiam ^ ((3 : ℝ) / 2)) * Real.tanh (L - l)) := by
          refine List.map_congr_left fun c hc => ?_
          exact rall_tree_equivalent_cylinder hκ c (L - l) (hcs c hc)
        rw [hmap]
        have hfactor : ∀ (xs : List DendriteTree),
            (xs.map (fun c => (κ * c.rootDiam ^ ((3 : ℝ) / 2)) * Real.tanh (L - l))).sum =
              κ * ((xs.map rootDiam).map (fun r => r ^ ((3 : ℝ) / 2))).sum *
                Real.tanh (L - l) := by
          intro xs
          induction xs with
          | nil => simp
          | cons x tl ih =>
            simp only [List.map_cons, List.sum_cons]
            rw [ih]
            ring
        rw [hfactor cs]
        unfold RallMatch at hmatch
        rw [← hmatch]
      unfold inputConductance rootDiam cableSegmentConductance
      rw [hsum]
      set g : ℝ := κ * d ^ ((3 : ℝ) / 2)
      have hdenom_tanh : 1 + Real.tanh l * Real.tanh (L - l) ≠ 0 := by
        have h1 : Real.cosh l ≠ 0 := (Real.cosh_pos l).ne'
        have h2 : Real.cosh (L - l) ≠ 0 := (Real.cosh_pos (L - l)).ne'
        have h3 : Real.cosh (l + (L - l)) ≠ 0 := (Real.cosh_pos _).ne'
        rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
        have heq : 1 + Real.sinh l / Real.cosh l * (Real.sinh (L - l) / Real.cosh (L - l)) =
            Real.cosh (l + (L - l)) / (Real.cosh l * Real.cosh (L - l)) := by
          rw [Real.cosh_add]
          field_simp [h1, h2]
        rw [heq]
        exact div_ne_zero h3 (mul_ne_zero h1 h2)
      have hdenom : g + g * Real.tanh (L - l) * Real.tanh l ≠ 0 := by
        have : g + g * Real.tanh (L - l) * Real.tanh l =
            g * (1 + Real.tanh l * Real.tanh (L - l)) := by ring
        rw [this]
        exact mul_ne_zero hg.ne' hdenom_tanh
      have htanh := tanh_add l (L - l)
      rw [show l + (L - l) = L by ring] at htanh
      rw [htanh]
      field_simp [hg.ne', hdenom_tanh, hdenom]
      ring

end DendriteTree

/-! ### 5. Ontology reading: branching cut cardinality vs Rall collapse -/

/-- **Branching cut floor vs equivalent-cylinder collapse:** if a dendritic arbor supports `k ≥ 1`
electrically isolated compartment cuts registered as an `ImageRecord Cell` on a `Registrar` (each
paying at least `k_B T ln 2`), its Landauer heat floor is `k · k_B T ln 2`, whereas collapsing a
Rall-matched tree to a single somatic registration cell has floor
`1 · k_B T ln 2 ≤ k · k_B T ln 2` (connecting to `NeuroImaging.Ontology.imageRecord_landauer_floor`
and `NeuroImaging.Ontology.Conjecture_BiologicalCutsPayLandauer`). -/
theorem rall_collapse_reduces_cut_floor {Cell : Type*} (reg : Registrar Cell)
    (compartments : ImageRecord Cell) (hk : 1 ≤ compartments.card) :
    reg.minHeat 1 ≤ reg.minHeat (compartments.card : ℝ) ∧
      reg.minHeat (compartments.card : ℝ) ≤ reg.recordHeat compartments := by
  refine ⟨?_, ?_⟩
  · unfold Registrar.minHeat
    have hk' : (1 : ℝ) ≤ (compartments.card : ℝ) := by exact_mod_cast hk
    exact mul_le_mul_of_nonneg_right hk' reg.landauerBit_pos.le
  · simpa [Registrar.minHeat] using imageRecord_landauer_floor reg compartments

end NeuroImaging.Bio.Cable

#print axioms NeuroImaging.Bio.Cable.CableParams.lengthConst_pos
#print axioms NeuroImaging.Bio.Cable.CableParams.lengthConst_sq
#print axioms NeuroImaging.Bio.Cable.CableParams.timeConst_pos
#print axioms NeuroImaging.Bio.Cable.CableParams.electrotonicDist_add
#print axioms NeuroImaging.Bio.Cable.lengthConstSqQ_cast
#print axioms NeuroImaging.Bio.Cable.timeConstQ_cast
#print axioms NeuroImaging.Bio.Cable.steadyDecay_zero
#print axioms NeuroImaging.Bio.Cable.steadyDecay_electrotonic
#print axioms NeuroImaging.Bio.Cable.steadyDecay_hasDerivAt
#print axioms NeuroImaging.Bio.Cable.steadyDecay_hasSecondDerivAt
#print axioms NeuroImaging.Bio.Cable.steadyDecay_solves_cable_ode
#print axioms NeuroImaging.Bio.Cable.steadyDecay_satisfies_pde
#print axioms NeuroImaging.Bio.Cable.steadyDecay_strictAnti
#print axioms NeuroImaging.Bio.Cable.cylinderConductanceScale_pos
#print axioms NeuroImaging.Bio.Cable.cylinder_lengthConst_sq
#print axioms NeuroImaging.Bio.Cable.rallSqrtCheckQ_iff_rallMatch
#print axioms NeuroImaging.Bio.Cable.rall_impedance_match
#print axioms NeuroImaging.Bio.Cable.tanh_add
#print axioms NeuroImaging.Bio.Cable.cableSegmentConductanceQ_cast
#print axioms NeuroImaging.Bio.Cable.DendriteTree.rall_tree_equivalent_cylinder
#print axioms NeuroImaging.Bio.Cable.rall_collapse_reduces_cut_floor
