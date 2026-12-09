/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Eukaryotic Cilia: Dynein Sliding-Control Hopf Instability

**Tier A** — standard biophysics (reduced two-variable axonemal dynein sliding-control
oscillator, cf. Camalet, Jülicher & Prost 1999, *Phys. Rev. Lett.* 82:1590–1593), upstreamable,
no programme ontology.

In a reduced single-mode two-variable sliding-control model of a eukaryotic cilium / flagellum,
the inter-doublet sliding coordinate `x` balances viscous friction `γ > 0`, passive elastic
bending stiffness `K > 0`, cubic nonlinear stiffening `β > 0`, instantaneous load-destabilizing
dynein activity `A`, and a delayed adaptive dynein recovery force `f` relaxing on motor turnover
timescale `τ₀ > 0` with feedback coupling `c > 0`:

  dx/dt = ((A - K) * x - f - β * x³) / γ
  df/dt = (c * x - f) / τ₀

subject to the dynamic-recovery condition `γ < c * τ₀` (delayed motor recovery exceeds passive
viscous damping).

## Statement fidelity note

Camalet, Jülicher & Prost (1999) derive the spontaneous-beating Hopf instability for the full
filament PDE with a general frequency-dependent linear response function `χ(ω)`. The ODE above
is the reduced single-mode, single-relaxation-time two-variable model; its algebraic and
transversality Hopf conditions are **PROVED** in this model (cf. Camalet, Jülicher & Prost
1999), and the existence of a bifurcating periodic orbit above `A_c` is **CONDITIONAL** on the
named planar Poincaré–Andronov–Hopf premise `HopfBifurcationTheorem` (same pattern as
`Unification.StateFormation.Cycles`).

## Main results

1. **Quiescent equilibrium uniqueness (`quiescent_eq_unique`):**
   `(0, 0)` is an exact stationary point for all `A`, and is the unique stationary point for
   all `A < K + c` (including a full neighborhood of the Hopf threshold `A_c = K + γ / τ₀ < K + c`).
2. **Exact Jacobian via Mathlib derivatives (`hasDerivAt_dxdt_x`, `hasDerivAt_dxdt_f`,
   `hasDerivAt_dfdt_x`, `hasDerivAt_dfdt_f`):**
   At `(0, 0)`:
     `tr J(A) = (A - A_c) / γ`,    `det J(A) = (K + c - A) / (γ * τ₀)`,
   with critical motor activity `A_c = K + γ / τ₀`.
3. **Hopf algebraic & transversality conditions (`dyneinOscillator_hopfConditions`):**
   - For `A < A_c`: `tr J(A) < 0` and `det J(A) > 0` (quiescent straight cilium stable);
   - At `A = A_c`: `tr J(A_c) = 0`, `det J(A_c) = (c * τ₀ - γ) / (γ * τ₀²) > 0`, critical beat
     frequency `ω_c = √(det J(A_c)) > 0`, and transversality `(d/dA) tr J(A_c) = 1 / γ > 0`;
   - For `A_c < A < K + c`: `tr J(A) > 0` and `det J(A) > 0` (oscillatory instability).
4. **Named Hopf bifurcation theorem (`beating_above_critActivity`):**
   Under the named `HopfBifurcationTheorem` premise, spontaneous periodic beating exists in a
   right neighborhood `(A_c, A_c + ε)`.
5. **Scope counterexample (`static_buckling_when_no_delayed_recovery`):**
   When `c * τ₀ ≤ γ` (insufficient delayed motor recovery), `det J(A)` vanishes at
   `A = K + c ≤ A_c` while `tr J(K + c) ≤ 0`: static buckling precedes any Hopf oscillation.
-/

namespace Unification.CellBio.Motors.CiliaHopf

noncomputable section

/-- Parameters of the reduced two-variable dynein sliding-control ciliary oscillator. -/
structure DyneinOscillator where
  /-- Passive axonemal elastic bending stiffness `K > 0`. -/
  stiffness : ℝ
  /-- Hydrodynamic / internal viscous drag `γ > 0`. -/
  drag : ℝ
  /-- Cubic elastic stiffening coefficient `β > 0`. -/
  nonlin : ℝ
  /-- Delayed motor recovery coupling stiffness `c > 0`. -/
  recovery : ℝ
  /-- Dynein mechanochemical relaxation timescale `τ₀ > 0`. -/
  relaxTime : ℝ
  hK : 0 < stiffness
  hγ : 0 < drag
  hβ : 0 < nonlin
  hc : 0 < recovery
  hτ₀ : 0 < relaxTime
  /-- Dynamic recovery condition: delayed recovery exceeds viscous drag (`γ < c * τ₀`),
  ensuring `det J(A_c) > 0` so Hopf oscillation precedes static buckling. -/
  hosc : drag < recovery * relaxTime

namespace DyneinOscillator

variable (D : DyneinOscillator)

/-- Sliding velocity drift `dx/dt = ((A - K) x - f - β x³) / γ`. -/
def dxdt (A x f : ℝ) : ℝ :=
  ((A - D.stiffness) * x - f - D.nonlin * x ^ 3) / D.drag

/-- Delayed motor recovery drift `df/dt = (c x - f) / τ₀`. -/
def dfdt (x f : ℝ) : ℝ :=
  (D.recovery * x - f) / D.relaxTime

/-- Critical dynein motor activity `A_c = K + γ / τ₀` for the Hopf bifurcation. -/
def critActivity : ℝ :=
  D.stiffness + D.drag / D.relaxTime

/-- Static-buckling activity threshold `A_buck = K + c`, strictly above `A_c` when `γ < c τ₀`. -/
def buckleActivity : ℝ :=
  D.stiffness + D.recovery

theorem critActivity_pos : 0 < D.critActivity :=
  add_pos D.hK (div_pos D.hγ D.hτ₀)

/-- The Hopf threshold strictly precedes static buckling: `A_c < K + c`. -/
theorem critActivity_lt_buckleActivity : D.critActivity < D.buckleActivity := by
  unfold critActivity buckleActivity
  have h : D.drag / D.relaxTime < D.recovery := (div_lt_iff₀ D.hτ₀).mpr D.hosc
  linarith

/-! ### Quiescent equilibrium `(0, 0)` -/

@[simp]
theorem dxdt_zero (A : ℝ) : D.dxdt A 0 0 = 0 := by
  simp [dxdt]

@[simp]
theorem dfdt_zero : D.dfdt 0 0 = 0 := by
  simp [dfdt]

/-- **Uniqueness of the quiescent equilibrium (`PROVED`):**
for all motor activities `A < K + c` (in particular throughout a neighborhood of `A_c`),
`(0, 0)` is the unique stationary point of `(dxdt, dfdt)`. -/
theorem quiescent_eq_unique {A x f : ℝ} (hA : A < D.buckleActivity) :
    (D.dxdt A x f = 0 ∧ D.dfdt x f = 0) ↔ (x = 0 ∧ f = 0) := by
  constructor
  · rintro ⟨hx0, hf0⟩
    unfold dfdt at hf0
    have hfeq : f = D.recovery * x := by
      have hnum : D.recovery * x - f = 0 := (div_eq_zero_iff.mp hf0).resolve_right D.hτ₀.ne'
      linarith
    unfold dxdt at hx0
    have hxnum : (A - D.stiffness) * x - f - D.nonlin * x ^ 3 = 0 :=
      (div_eq_zero_iff.mp hx0).resolve_right D.hγ.ne'
    rw [hfeq] at hxnum
    have hfac : x * ((D.buckleActivity - A) + D.nonlin * x ^ 2) = 0 := by
      unfold buckleActivity
      linarith
    have hpos : 0 < (D.buckleActivity - A) + D.nonlin * x ^ 2 := by
      have h1 : 0 < D.buckleActivity - A := sub_pos.mpr hA
      have h2 : 0 ≤ D.nonlin * x ^ 2 := mul_nonneg D.hβ.le (sq_nonneg x)
      linarith
    have hx_eq : x = 0 := (mul_eq_zero.mp hfac).resolve_right hpos.ne'
    exact ⟨hx_eq, by simp [hfeq, hx_eq]⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨D.dxdt_zero A, D.dfdt_zero⟩

/-! ### Exact Jacobian entries via Mathlib derivatives -/

def J11 (A : ℝ) : ℝ := (A - D.stiffness) / D.drag
def J12 : ℝ := -(1 / D.drag)
def J21 : ℝ := D.recovery / D.relaxTime
def J22 : ℝ := -(1 / D.relaxTime)

/-- Trace of the linearized Jacobian at `(0, 0)`: `tr J(A) = (A - A_c) / γ`. -/
def jacTrace (A : ℝ) : ℝ := D.J11 A + D.J22

/-- Determinant of the linearized Jacobian at `(0, 0)`: `det J(A) = (K + c - A) / (γ τ₀)`. -/
def jacDet (A : ℝ) : ℝ := D.J11 A * D.J22 - D.J12 * D.J21

/-- Critical angular beat frequency at Hopf onset: `ω_c = √(det J(A_c))`. -/
def critFreq : ℝ := Real.sqrt (D.jacDet D.critActivity)

theorem hasDerivAt_dxdt_x (A : ℝ) :
    HasDerivAt (fun x => D.dxdt A x 0) (D.J11 A) 0 := by
  unfold dxdt J11
  have h1 : HasDerivAt (fun x : ℝ => (A - D.stiffness) * x) (A - D.stiffness) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (A - D.stiffness)
  have h2 : HasDerivAt (fun x : ℝ => D.nonlin * x ^ 3) 0 0 := by
    have hp : HasDerivAt (fun x : ℝ => x ^ 3) (3 * (0 : ℝ) ^ 2) 0 := hasDerivAt_pow 3 0
    simpa using hp.const_mul D.nonlin
  have hsub : HasDerivAt (fun x : ℝ => (A - D.stiffness) * x - 0 - D.nonlin * x ^ 3)
      (A - D.stiffness) 0 := by
    have h10 : HasDerivAt (fun x : ℝ => (A - D.stiffness) * x - 0) (A - D.stiffness) 0 :=
      h1.sub_const 0
    convert HasDerivAt.sub h10 h2 using 1
    ring
  exact hsub.div_const D.drag

theorem hasDerivAt_dxdt_f (A : ℝ) :
    HasDerivAt (fun f => D.dxdt A 0 f) D.J12 0 := by
  unfold dxdt J12
  have h : HasDerivAt (fun f : ℝ => ((A - D.stiffness) * 0 - f - D.nonlin * 0 ^ 3) / D.drag)
      ((-1) / D.drag) 0 := by
    have h1 : HasDerivAt (fun f : ℝ => (A - D.stiffness) * 0 - f) (-1) 0 :=
      (hasDerivAt_id (0 : ℝ)).const_sub ((A - D.stiffness) * 0)
    have h2 : HasDerivAt (fun f : ℝ => (A - D.stiffness) * 0 - f - D.nonlin * 0 ^ 3) (-1) 0 :=
      h1.sub_const (D.nonlin * 0 ^ 3)
    exact h2.div_const D.drag
  refine h.congr_deriv ?_
  ring

theorem hasDerivAt_dfdt_x :
    HasDerivAt (fun x => D.dfdt x 0) D.J21 0 := by
  unfold dfdt J21
  have h : HasDerivAt (fun x : ℝ => D.recovery * x - 0) D.recovery 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul D.recovery).sub_const 0
  exact h.div_const D.relaxTime

theorem hasDerivAt_dfdt_f :
    HasDerivAt (fun f => D.dfdt 0 f) D.J22 0 := by
  unfold dfdt J22
  have h : HasDerivAt (fun f : ℝ => D.recovery * 0 - f) (-1) 0 :=
    (hasDerivAt_id (0 : ℝ)).const_sub (D.recovery * 0)
  refine (h.div_const D.relaxTime).congr_deriv ?_
  ring

/-! ### Closed forms, sign changes, and Hopf transversality -/

theorem jacTrace_eq (A : ℝ) : D.jacTrace A = (A - D.critActivity) / D.drag := by
  unfold jacTrace J11 J22 critActivity
  field_simp [D.hγ.ne', D.hτ₀.ne']
  ring

theorem jacDet_eq (A : ℝ) : D.jacDet A = (D.buckleActivity - A) / (D.drag * D.relaxTime) := by
  unfold jacDet J11 J12 J21 J22 buckleActivity
  field_simp [D.hγ.ne', D.hτ₀.ne']
  ring

theorem jacTrace_zero_at_crit : D.jacTrace D.critActivity = 0 := by
  rw [D.jacTrace_eq, sub_self, zero_div]

theorem jacTrace_neg_of_lt {A : ℝ} (hA : A < D.critActivity) : D.jacTrace A < 0 := by
  rw [D.jacTrace_eq]
  exact div_neg_of_neg_of_pos (sub_neg.mpr hA) D.hγ

theorem jacTrace_pos_of_gt {A : ℝ} (hA : D.critActivity < A) : 0 < D.jacTrace A := by
  rw [D.jacTrace_eq]
  exact div_pos (sub_pos.mpr hA) D.hγ

theorem jacDet_pos_of_lt_buckle {A : ℝ} (hA : A < D.buckleActivity) : 0 < D.jacDet A := by
  rw [D.jacDet_eq]
  exact div_pos (sub_pos.mpr hA) (mul_pos D.hγ D.hτ₀)

theorem jacDet_at_crit :
    D.jacDet D.critActivity = (D.recovery * D.relaxTime - D.drag) / (D.drag * D.relaxTime ^ 2) := by
  rw [D.jacDet_eq]
  unfold buckleActivity critActivity
  field_simp [D.hγ.ne', D.hτ₀.ne']
  ring

theorem jacDet_at_crit_pos : 0 < D.jacDet D.critActivity :=
  D.jacDet_pos_of_lt_buckle D.critActivity_lt_buckleActivity

theorem critFreq_pos : 0 < D.critFreq :=
  Real.sqrt_pos.mpr D.jacDet_at_crit_pos

/-- Exact Hopf transversality derivative `(d/dA) tr J(A) = 1 / γ > 0`. -/
theorem hasDerivAt_jacTrace (A : ℝ) :
    HasDerivAt D.jacTrace (1 / D.drag) A := by
  have hfun : D.jacTrace = fun a => (a - D.critActivity) / D.drag := funext D.jacTrace_eq
  rw [hfun]
  exact ((hasDerivAt_id A).sub_const D.critActivity).div_const D.drag

theorem transversality_pos : 0 < (1 / D.drag) :=
  div_pos one_pos D.hγ

/-! ### Complete Algebraic Hopf Conditions and Named Bifurcation Premise -/

/-- Complete algebraic and transversality Hopf bifurcation conditions for the dynein
sliding-control oscillator at critical motor activity `A_crit`. -/
structure HasHopfConditions (D : DyneinOscillator) (A_crit : ℝ) : Prop where
  below_buckle : A_crit < D.buckleActivity
  trace_zero : D.jacTrace A_crit = 0
  det_pos : 0 < D.jacDet A_crit
  transverse : HasDerivAt D.jacTrace (1 / D.drag) A_crit ∧ 0 < 1 / D.drag
  stable_below : ∀ A, A < A_crit → D.jacTrace A < 0 ∧ 0 < D.jacDet A
  unstable_above : ∀ A, A_crit < A → A < D.buckleActivity → 0 < D.jacTrace A ∧ 0 < D.jacDet A

/-- **Hopf instability at critical dynein activity (`PROVED` in `DyneinOscillator`,
cf. Camalet, Jülicher & Prost 1999):**
all algebraic and transversality Hopf conditions hold at `A_c = K + γ / τ₀`. -/
theorem dyneinOscillator_hopfConditions (D : DyneinOscillator) :
    D.HasHopfConditions D.critActivity where
  below_buckle := D.critActivity_lt_buckleActivity
  trace_zero := D.jacTrace_zero_at_crit
  det_pos := D.jacDet_at_crit_pos
  transverse := ⟨D.hasDerivAt_jacTrace D.critActivity, D.transversality_pos⟩
  stable_below := fun _ hlt =>
    ⟨D.jacTrace_neg_of_lt hlt, D.jacDet_pos_of_lt_buckle (hlt.trans D.critActivity_lt_buckleActivity)⟩
  unstable_above := fun _ hgt hlt =>
    ⟨D.jacTrace_pos_of_gt hgt, D.jacDet_pos_of_lt_buckle hlt⟩

/-- Named premise for the planar supercritical Poincaré–Andronov–Hopf bifurcation theorem
(not yet formalised in Mathlib v4.36). -/
structure HopfBifurcationTheorem (D : DyneinOscillator) where
  /-- Predicate asserting existence of a nontrivial spontaneous beating limit cycle at activity `A`. -/
  HasBeatingOrbit : ℝ → Prop
  /-- Supercritical Hopf bifurcation: `HasHopfConditions` implies periodic beating immediately
  above `A_crit`. -/
  limit_cycle_exists : ∀ A_crit, D.HasHopfConditions A_crit →
    ∃ ε > 0, ∀ A, A_crit < A → A < A_crit + ε → HasBeatingOrbit A

/-- **Spontaneous ciliary beating above critical motor activity (`CONDITIONAL` on
`HopfBifurcationTheorem`):** raising dynein activity `A` past `A_c = K + γ / τ₀` triggers
periodic oscillations. -/
theorem beating_above_critActivity (D : DyneinOscillator) (H : HopfBifurcationTheorem D) :
    ∃ ε > 0, ∀ A, D.critActivity < A → A < D.critActivity + ε → H.HasBeatingOrbit A :=
  H.limit_cycle_exists D.critActivity D.dyneinOscillator_hopfConditions

end DyneinOscillator

/-! ### Scope Counterexample: Static Buckling Without Sufficient Delayed Recovery -/

/-- **Scope counterexample (`PROVED`):** when delayed recovery fails to exceed viscous drag
(`c * τ₀ ≤ γ`), `det J(A)` vanishes at the static-buckling activity `A_buck = K + c` while
`tr J(A_buck) ≤ 0` — the cilium buckles statically rather than crossing a Hopf threshold
with `det J > 0`. -/
theorem static_buckling_when_no_delayed_recovery {K γ c τ₀ : ℝ}
    (hγ : 0 < γ) (hτ₀ : 0 < τ₀) (hnodelay : c * τ₀ ≤ γ) :
    let A_buck := K + c
    let tr_buck := (A_buck - K) / γ - 1 / τ₀
    let det_buck := (K + c - A_buck) / (γ * τ₀)
    det_buck = 0 ∧ tr_buck ≤ 0 := by
  dsimp only
  refine ⟨by ring, ?_⟩
  have h1 : (K + c - K) / γ - 1 / τ₀ = (c * τ₀ - γ) / (γ * τ₀) := by
    field_simp [hγ.ne', hτ₀.ne']
    ring
  rw [h1]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hnodelay) (mul_pos hγ hτ₀).le

/-- Non-vacuous witness for `DyneinOscillator`. -/
def axonemeWitness : DyneinOscillator where
  stiffness := 1
  drag := 1
  nonlin := 1
  recovery := 4
  relaxTime := 1
  hK := one_pos
  hγ := one_pos
  hβ := one_pos
  hc := by norm_num
  hτ₀ := one_pos
  hosc := by norm_num

end

end Unification.CellBio.Motors.CiliaHopf

#print axioms Unification.CellBio.Motors.CiliaHopf.DyneinOscillator.quiescent_eq_unique
#print axioms Unification.CellBio.Motors.CiliaHopf.DyneinOscillator.hasDerivAt_dxdt_x
#print axioms Unification.CellBio.Motors.CiliaHopf.DyneinOscillator.hasDerivAt_dxdt_f
#print axioms Unification.CellBio.Motors.CiliaHopf.DyneinOscillator.hasDerivAt_dfdt_x
#print axioms Unification.CellBio.Motors.CiliaHopf.DyneinOscillator.hasDerivAt_dfdt_f
#print axioms Unification.CellBio.Motors.CiliaHopf.DyneinOscillator.dyneinOscillator_hopfConditions
#print axioms Unification.CellBio.Motors.CiliaHopf.DyneinOscillator.beating_above_critActivity
#print axioms Unification.CellBio.Motors.CiliaHopf.static_buckling_when_no_delayed_recovery
