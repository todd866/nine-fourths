import Unification.MeasuredSpacetime
import Unification.RecordStabilityD3
import Unification.RecordLocalityD3
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orbits through Jacobson: The Balanced Ledger Sets the Force Law

This module composes Jacobson's local-horizon thermodynamics (`Unification.MeasuredSpacetime`)
with Ehrenfest's orbital-stability theorem (`Unification.RecordStabilityD3`) and the radial
Green's function (`Unification.RecordLocalityD3`) through an explicit weak-field bridge and
spherical flux-share law.

## Dimension convention

`Unification.MeasuredSpacetime` (`Measurer D`, `MeasurerField s`,
`einstein_iff_all_ledgers_balance`) indexes **spacetime** dimension `D`, with Lorentz signature
`(-, +, …, +)` on `Fin D` (`Jacobson.minkowskiMatrix D`). By contrast,
`Unification.RecordStabilityD3` and `Unification.RecordLocalityD3` index **spatial** dimension
`d` (sphere `S^{d-1}` of area `A_{d-1} r^{d-1}`, Green's function `r^{2-d}`, effective potential
`V_eff(r) = L^2 / (2 r^2) + V(r)`).

Throughout this file, `d : ℕ` always denotes **spatial** dimension (`d ≥ 3`), and the
corresponding spacetime geometry in `MeasuredSpacetime` lives in **`d + 1` spacetime dimensions**
(so `3 ≤ d + 1` holds automatically whenever `d ≥ 3`).

## Attribution, causal direction, and epistemology

- **Jacobson (1995) (`Unification.Jacobson`, `Unification.MeasuredSpacetime`):** Einstein's field
  equation in `D = d + 1` spacetime dimensions is equivalent to Clausius balance `δQ = T dS` on
  every local Rindler horizon, with Unruh temperature `T` derived from the measurer's acceleration
  and entropy density `η = 1 / (4 ħ G_N)`.
- **Ehrenfest (1917) & Tangherlini (1963) (`Unification.RecordStabilityD3`,
  `Unification.RecordLocalityD3`):** In `d ≥ 3` spatial dimensions, the static weak-field
  potential `V(r) = -G_d M r^{2-d} / (d - 2)` admits a stable circular orbit iff `d < 4`.
- **Gravity is upstream (NOT Verlinde-style "force from entropy"):** Newton's constant `G` is
  upstream and fixes the per-area record budget `η = 1 / (4 ħ G)`. Local ledgers balance *because*
  of `G`; the weak-field coupling `G_d` is fixed by `G_N = newtonG ms.ħ ms.η` with no free knob.
- **Derived temperature & finite scale:** Temperature is never stored as a field; for every local
  measurer `m : Measurer (d + 1)` at finite resolution `ℓ > 0`, `m.temperature = ħ c / (2π ℓ)`
  (`MeasuredSpacetime.measurer_temperature`). The share law, flux conservation, and potential
  integration up to an additive zero-point are proved at finite radius `r > 0`.
- **Our reading (CONJECTURE where it identifies physics):** Reading local Clausius balance as a
  measurer's record ledger, reading the spherical Gauss dilution `M / (A_{d-1} r^{d-1})` as the
  per-area share of a gravity-budgeted record flux, and reading Ehrenfest's `d < 4` bound as the
  persistence condition for bound records are our measurement-ledger interpretation and are
  **CONJECTURE** where they identify physical records.

## Main results

1. **`share_law`:** For a source of strength `M` in `d` spatial dimensions with fixed total
   registered flux on the sphere of finite radius `r > 0` (area `A_{d-1} r^{d-1}`), the per-area
   registered share is `M / (A_{d-1} r^{d-1})`, the radial field is `g(r) = G_d M / r^{d-1}`, and
   the share per unit of gravity-fixed sphere record budget `A / (4 ħ G)` scales with `4 ħ G`.
2. **`WeakFieldLimit`, `weak_field_bridge`, & `dustBall_exterior_field_from_einstein`:**
   Rather than assuming `share * sphereArea = M` and `V' = A_{d-1} G_d share`, `WeakFieldLimit`
   now states the genuine linearised static spherical weak-field hypotheses:
   - `Λ = 0` (`lambda_zero`, discharged from any flat vacuum reference point via
     `lambda_eq_zero_of_flat_vacuum`),
   - exterior static vacuum (`T_{ii} = 0`),
   - linearised Ricci-Laplacian `d/dr (A_{d-1} r^{d-1} V'(r)) = A_{d-1} r^{d-1} R_{00}(r)`, and
   - inner Gauss boundary flux `A_{d-1} r^{d-1} V'(r) → A_{d-1} G_d M` as `r → 0⁺`.
   `weak_field_bridge` wires `einstein_iff_all_ledgers_balance` → `Λ = 0` → `ricci00_eq_poisson_source`
   → `R_{00} = 0` → radial flux constancy (MVT) → `V'(r) = G_d M / r^{d-1}` →
   `V(r) = -G_d M r^{2-d} / (d - 2)` (matching `RecordLocalityD3.radialGreen`), with `wf.share`
   derived rather than assumed. Furthermore, `dustBall_exterior_field_from_einstein` derives even
   the Tangherlini coupling `A_{d-1} G_d M` directly from `ricci00_eq_poisson_source` + FTC over a
   finite-radius static dust ball, with zero `newtonGd` in its hypotheses.
3. **`ledger_orbit_stable_iff`:** Composing (1)–(2) with Ehrenfest (`RecordStabilityD3`), a
   circular orbit in the potential produced by a balanced ledger in `d ≥ 3` space dimensions is
   stable (`∃ r₀ > 0, V_eff'(r₀) = 0 ∧ V_eff''(r₀) > 0`, and equivalently strict local minimum or
   `RecordStabilityD3.boundStable d`) if and only if `d < 4`.
4. **Constant-share countermodel (`constantShare_potential_linear`,
   `constantShare_orbit_always_stable`, `constantShare_changes_stability_verdict`):** If the
   registered share does not fall as the sphere's area (constant share `σ₀ > 0`), the derived
   potential is linear (`F₀ r + C`) and admits a unique strictly stable circular orbit (strict
   global minimum) in *every* dimension `d`, flipping the stability verdict for all `d ≥ 4` and
   proving that the `1 / (A_{d-1} r^{d-1})` area law is load-bearing.
-/

namespace Unification.LedgerOrbit

open Filter Topology Matrix
open Unification.Jacobson
open Unification.MeasuredSpacetime
open Unification.RecordStabilityD3
open Unification.RecordLocalityD3

noncomputable section

/-! ## 1. Upstream gravity budget and the spherical share law -/

/-- Per-area record density `η = 1 / (4 ħ G)` determined upstream by Newton's constant `G`.
Gravity is upstream: `G` fixes `η`, and `Jacobson.newtonG ħ (recordDensityOfG ħ G) = G`. -/
def recordDensityOfG (ħ G : ℝ) : ℝ :=
  1 / (4 * ħ * G)

theorem recordDensityOfG_pos {ħ G : ℝ} (hħ : 0 < ħ) (hG : 0 < G) :
    0 < recordDensityOfG ħ G := by
  unfold recordDensityOfG
  positivity

/-- Fixing `η = 1 / (4 ħ G)` from upstream gravity `G` recovers `Jacobson.newtonG ħ η = G`. -/
theorem newtonG_recordDensityOfG {ħ G : ℝ} (hħ : 0 < ħ) (hG : 0 < G) :
    newtonG ħ (recordDensityOfG ħ G) = G := by
  unfold newtonG recordDensityOfG
  field_simp [hħ.ne', hG.ne']

/-- Area of the `(d - 1)`-sphere of finite radius `r > 0` in `d` spatial dimensions:
`A(r) = A_{d-1} r^{d-1}`, with unit-sphere area `A_{d-1}` supplied as a positive constant. -/
def sphereArea (d : ℕ) (A_unit r : ℝ) : ℝ :=
  A_unit * r ^ ((d : ℝ) - 1)

theorem sphereArea_pos (d : ℕ) {A_unit r : ℝ} (hA : 0 < A_unit) (hr : 0 < r) :
    0 < sphereArea d A_unit r := by
  unfold sphereArea
  exact mul_pos hA (Real.rpow_pos_of_pos hr _)

theorem sphereArea_eq_natPow {d : ℕ} (hd : 1 ≤ d) (A_unit r : ℝ) :
    sphereArea d A_unit r = A_unit * r ^ (d - 1) := by
  unfold sphereArea
  congr 1
  rw [← Real.rpow_natCast r (d - 1), Nat.cast_sub hd, Nat.cast_one]

/-- Gravity-fixed record budget of the sphere of radius `r` in `d` spatial dimensions:
`η · A_{d-1} r^{d-1} = A_{d-1} r^{d-1} / (4 ħ G)`. -/
def sphereRecordBudget (d : ℕ) (A_unit ħ G r : ℝ) : ℝ :=
  recordDensityOfG ħ G * sphereArea d A_unit r

theorem sphereRecordBudget_eq (d : ℕ) (A_unit ħ G r : ℝ) :
    sphereRecordBudget d A_unit ħ G r = sphereArea d A_unit r / (4 * ħ * G) := by
  unfold sphereRecordBudget recordDensityOfG
  ring

theorem sphereRecordBudget_pos (d : ℕ) {A_unit ħ G r : ℝ}
    (hA : 0 < A_unit) (hħ : 0 < ħ) (hG : 0 < G) (hr : 0 < r) :
    0 < sphereRecordBudget d A_unit ħ G r :=
  mul_pos (recordDensityOfG_pos hħ hG) (sphereArea_pos d hA hr)

/-- Per-area share `M / (A_{d-1} r^{d-1})` of a source of strength `M` registered by a measurer
on the sphere of radius `r` in `d` spatial dimensions. -/
def registeredShare (d : ℕ) (A_unit M r : ℝ) : ℝ :=
  M / (A_unit * r ^ ((d : ℝ) - 1))

/-- Radial gravitational field `g(r) = G_d M / r^{d-1}` in `d` spatial dimensions. -/
def radialField (d : ℕ) (Gd M r : ℝ) : ℝ :=
  Gd * M / r ^ ((d : ℝ) - 1)

/-- **`share_law`:** For a source of strength `M` in `d` spatial dimensions with total registered
flux fixed across the sphere of finite radius `r > 0` (`σ · A_{d-1} r^{d-1} = M`, with per-area
record budget fixed upstream by `G` via `η = 1 / (4 ħ G)`):
1. A measurer on the sphere registers the per-area share `σ = M / (A_{d-1} r^{d-1})`.
2. The induced radial field `g = A_{d-1} G_d σ` equals `G_d M / r^{d-1}`.
3. Total gravitational flux across the sphere is conserved (`g · A_{d-1} r^{d-1} = A_{d-1} G_d M`).
4. The source strength per unit of sphere record budget `M / (η A(r))` equals `4 ħ G σ`
   (showing `G` upstream fixes the budget normalization).

**CONJECTURE (physical reading):** Identifying spherical Gauss flux dilution with a local
measurer's registered share of a gravity-budgeted record flux is our measurement-ledger reading. -/
theorem share_law {d : ℕ} {A_unit Gd M ħ G r σ g : ℝ}
    (hA : 0 < A_unit) (hħ : 0 < ħ) (hG : 0 < G) (hr : 0 < r)
    (hflux : σ * sphereArea d A_unit r = M)
    (hg : g = A_unit * Gd * σ) :
    σ = M / (A_unit * r ^ ((d : ℝ) - 1)) ∧
    g = Gd * M / r ^ ((d : ℝ) - 1) ∧
    g * sphereArea d A_unit r = A_unit * Gd * M ∧
    M / sphereRecordBudget d A_unit ħ G r = 4 * ħ * G * σ := by
  have hrpow : 0 < r ^ ((d : ℝ) - 1) := Real.rpow_pos_of_pos hr _
  have harea_pos : 0 < sphereArea d A_unit r := sphereArea_pos d hA hr
  have hσ : σ = M / (A_unit * r ^ ((d : ℝ) - 1)) := by
    have h1 : σ = M / sphereArea d A_unit r := eq_div_of_mul_eq harea_pos.ne' hflux
    simpa [sphereArea] using h1
  have hg_eq : g = Gd * M / r ^ ((d : ℝ) - 1) := by
    rw [hg, hσ]
    field_simp [hA.ne', hrpow.ne']
  have hgrav_flux : g * sphereArea d A_unit r = A_unit * Gd * M := by
    rw [hg_eq, sphereArea]
    field_simp [hrpow.ne']
  have hbudget : M / sphereRecordBudget d A_unit ħ G r = 4 * ħ * G * σ := by
    rw [sphereRecordBudget_eq, ← hflux]
    field_simp [harea_pos.ne', hħ.ne', hG.ne']
  exact ⟨hσ, hg_eq, hgrav_flux, hbudget⟩

/-- Derived-temperature reminder at finite resolution: any local measurer on the sphere of radius
`r` carries temperature `m.temperature = ħ c / (2π ℓ)` derived from its finite resolution `ℓ > 0`
(never stored as a field), while `G = newtonG m.ħ m.η` fixes its record density upstream. -/
theorem measurer_on_sphere_temperature_and_budget {d : ℕ} (m : Measurer (d + 1)) :
    m.temperature = m.ħ * m.c / (2 * Real.pi * m.ℓ) ∧
    recordDensityOfG m.ħ (newtonG m.ħ m.η) = m.η := by
  refine ⟨measurer_temperature m, ?_⟩
  unfold recordDensityOfG newtonG
  field_simp [m.ħ_pos.ne', m.η_pos.ne']

/-! ## 2. Trace-reversed `(0, 0)` Einstein coupling and `WeakFieldLimit` -/

/-- Einstein's equation in `d + 1` spacetime dimensions (`d` spatial dimensions) with Newton
coupling `G_N = newtonG ms.ħ ms.η` fixed upstream by gravity. -/
def EinsteinHolds {X : Type*} {d : ℕ} (s : Geometry.Region X (d + 1))
    (ms : MeasurerField s) : Prop :=
  ∃ Λ : ℝ, ∀ x : X,
    s.R x - ((1 / 2 : ℝ) * minkowskiTrace (s.R x)) • minkowskiMatrix (d + 1) +
      Λ • minkowskiMatrix (d + 1) =
      (8 * Real.pi * newtonG ms.ħ ms.η) • s.T x

/-- Specialization of `MeasuredSpacetime.einstein_iff_all_ledgers_balance` to `d` spatial
dimensions (`d + 1` spacetime dimensions) for `d ≥ 2` (in particular `d ≥ 3`). -/
theorem einsteinHolds_iff_all_ledgers_balance {X Cell : Type*} {d : ℕ} (hd : 2 ≤ d)
    (s : Geometry.Region X (d + 1)) (ms : MeasurerField s)
    (reg : X → Registration.Registrar Cell)
    (hkT : ∀ x, (reg x).kT = (ms.measurer x).temperature) :
    (∀ x, registrationLedger (ms.measurer x) (reg x)) ↔ EinsteinHolds s ms :=
  einstein_iff_all_ledgers_balance (by omega : 3 ≤ d + 1) s ms reg hkT

/-- Effective `d`-dimensional Newtonian coupling `G_d` fixed upstream by `G_N = newtonG ħ η`
(from the trace-reversed `(0, 0)` Einstein equation in `d + 1` spacetime dimensions,
Tangherlini 1963):
`A_{d-1} G_d = 8π G_N (d - 2) / (d - 1)`.
For `d = 3` and `A_2 = 4π`, `newtonGd 3 (4π) ħ η = newtonG ħ η` exactly. -/
def newtonGd (d : ℕ) (A_unit ħ η : ℝ) : ℝ :=
  8 * Real.pi * newtonG ħ η * ((d : ℝ) - 2) / (((d : ℝ) - 1) * A_unit)

theorem newtonGd_pos {d : ℕ} (hd : 3 ≤ d) {A_unit ħ η : ℝ}
    (hA : 0 < A_unit) (hħ : 0 < ħ) (hη : 0 < η) :
    0 < newtonGd d A_unit ħ η := by
  have hd_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd2 : 0 < (d : ℝ) - 2 := by linarith
  have hd1 : 0 < (d : ℝ) - 1 := by linarith
  have hGN : 0 < newtonG ħ η := by
    unfold newtonG
    positivity
  unfold newtonGd
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- In `d = 3` spatial dimensions (`3 + 1 = 4` spacetime dimensions) with unit-sphere area
`A_2 = 4π`, `newtonGd` equals `Jacobson.newtonG` identically (zero free knob). -/
theorem newtonGd_three_eq_newtonG (ħ η : ℝ) :
    newtonGd 3 (4 * Real.pi) ħ η = newtonG ħ η := by
  unfold newtonGd
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  push_cast
  field_simp [hpi]
  ring

private lemma minkowskiTrace_sub {D : ℕ} (A B : Matrix (Fin D) (Fin D) ℝ) :
    minkowskiTrace (A - B) = minkowskiTrace A - minkowskiTrace B := by
  unfold minkowskiTrace
  rw [Matrix.mul_sub, Matrix.trace_sub]

private lemma minkowskiTrace_smul {D : ℕ} (c : ℝ) (A : Matrix (Fin D) (Fin D) ℝ) :
    minkowskiTrace (c • A) = c * minkowskiTrace A := by
  unfold minkowskiTrace
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- **Trace-reversed `(0, 0)` Einstein equation in `d + 1` spacetime dimensions:**
When Einstein's equation holds at `x` with `Λ = 0` and static pressureless dust
(`s.T x i i = 0` for all spatial indices `i ≠ 0`), taking the Minkowski trace and projecting to
the `(0, 0)` entry yields the exact `d`-dimensional Poisson source coefficient
`s.R x 0 0 = (A_{d-1} G_d) · s.T x 0 0`, with `G_d = newtonGd d A_unit ms.ħ ms.η`. -/
theorem ricci00_eq_poisson_source {X : Type*} {d : ℕ} (hd : 3 ≤ d)
    {s : Geometry.Region X (d + 1)} {ms : MeasurerField s} {x : X}
    {A_unit : ℝ} (hA : 0 < A_unit)
    (hEin0 :
      s.R x - ((1 / 2 : ℝ) * minkowskiTrace (s.R x)) • minkowskiMatrix (d + 1) =
        (8 * Real.pi * newtonG ms.ħ ms.η) • s.T x)
    (hdust : ∀ i : Fin (d + 1), i ≠ 0 → s.T x i i = 0) :
    s.R x 0 0 = (A_unit * newtonGd d A_unit ms.ħ ms.η) * s.T x 0 0 := by
  have hd_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1_ne : (d : ℝ) - 1 ≠ 0 := by linarith
  -- Trace of Einstein's equation gives `((1 - d) / 2) * tr R = 8π G_N * tr T`.
  have htr : minkowskiTrace (s.R x) -
      ((1 / 2 : ℝ) * minkowskiTrace (s.R x)) * ((d + 1 : ℕ) : ℝ) =
      (8 * Real.pi * newtonG ms.ħ ms.η) * minkowskiTrace (s.T x) := by
    have h := congrArg minkowskiTrace hEin0
    rw [minkowskiTrace_sub, minkowskiTrace_smul, minkowskiTrace_smul,
      minkowskiTrace_minkowskiMatrix] at h
    exact h
  -- For static dust, `tr_G T = -T_{00}`.
  have htrT : minkowskiTrace (s.T x) = -(s.T x 0 0) := by
    rw [minkowskiTrace_eq]
    have hsum0 : ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), s.T x i i = 0 :=
      Finset.sum_eq_zero fun i hi => hdust i (Finset.mem_erase.mp hi).1
    rw [hsum0, add_zero]
  rw [htrT] at htr
  -- Evaluate the `(0, 0)` component of Einstein's equation (`G_{00} = -1`).
  have h00 : s.R x 0 0 - ((1 / 2 : ℝ) * minkowskiTrace (s.R x)) * (-1 : ℝ) =
      (8 * Real.pi * newtonG ms.ħ ms.η) * s.T x 0 0 := by
    have h := congrFun (congrFun hEin0 0) 0
    simpa [minkowskiMatrix] using h
  -- Solve for `tr R` from `htr` and substitute into `h00`.
  have htrR : minkowskiTrace (s.R x) =
      (2 / ((d : ℝ) - 1)) * (8 * Real.pi * newtonG ms.ħ ms.η) * s.T x 0 0 := by
    have hcast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
    rw [hcast] at htr
    have hlin : ((d : ℝ) - 1) * minkowskiTrace (s.R x) =
        2 * (8 * Real.pi * newtonG ms.ħ ms.η) * s.T x 0 0 := by
      linarith
    field_simp [hd1_ne]
    linarith
  unfold newtonGd
  rw [htrR] at h00
  have hR00 : s.R x 0 0 =
      (8 * Real.pi * newtonG ms.ħ ms.η) * s.T x 0 0 -
        ((1 / 2 : ℝ) * ((2 / ((d : ℝ) - 1)) * (8 * Real.pi * newtonG ms.ħ ms.η) * s.T x 0 0)) := by
    linarith
  rw [hR00]
  field_simp [hd1_ne, hA.ne']
  ring

/-- If a coordinate region contains a flat vacuum reference point `x₀` (`s.R x₀ = 0` and
`s.T x₀ = 0`, e.g. asymptotic Minkowski space), then any cosmological constant `Λ` witnessing
`EinsteinHolds s ms` must vanish (`Λ = 0`). -/
theorem lambda_eq_zero_of_flat_vacuum {X : Type*} {d : ℕ}
    {s : Geometry.Region X (d + 1)} {ms : MeasurerField s} {x₀ : X}
    (hR0 : s.R x₀ = 0) (hT0 : s.T x₀ = 0)
    {Λ : ℝ}
    (hEin : ∀ x : X,
      s.R x - ((1 / 2 : ℝ) * minkowskiTrace (s.R x)) • minkowskiMatrix (d + 1) +
        Λ • minkowskiMatrix (d + 1) =
        (8 * Real.pi * newtonG ms.ħ ms.η) • s.T x) :
    Λ = 0 := by
  have hx := congrFun (congrFun (hEin x₀) 0) 0
  have htr0 : minkowskiTrace (s.R x₀) = 0 := by
    rw [hR0]
    unfold minkowskiTrace
    simp
  rw [htr0, hR0, hT0] at hx
  simp [minkowskiMatrix] at hx
  exact hx

/-- **Explicit Weak-Field Bridge (`WeakFieldLimit`):**
Hypothesis structure stating the linearised static, spherically symmetric weak-field reduction
of `(d + 1)`-dimensional GR around a point source of mass `M > 0`:
1. Vanishing cosmological constant (`Λ = 0`, e.g. from a flat vacuum point via
   `lambda_eq_zero_of_flat_vacuum`);
2. Static pressureless dust / exterior vacuum (`T_{ii}(radialPoint r) = 0` for all `r > 0`);
3. Linearised spherical Ricci-Laplacian identification `R_{00} = Δ_r V`, i.e.,
   `d/dr (A_{d-1} r^{d-1} V'(r)) = A_{d-1} r^{d-1} R_{00}(radialPoint r)`;
4. Inner Gauss boundary condition enclosing point mass `M` at `r → 0⁺`:
   `A_{d-1} r^{d-1} V'(r) → A_{d-1} G_d M` (eliminated completely in the finite-radius dust-ball
   theorem `dustBall_exterior_field_from_einstein`);
5. Zero-at-infinity potential gauge `V(r) → 0` for `d ≥ 3`.

Unlike an assumption-laundering struct, `WeakFieldLimit` does **not** assume
`share r * sphereArea = M`, does **not** assume `V'(r) = G_d M / r^{d-1}`, and does **not**
assume `V(r) = -G_d M r^{2-d} / (d - 2)`. Instead, `weak_field_potential_up_to_const` and
`weak_field_bridge` **derive** the inverse-power force law, the share law, and the Green's
potential directly by wiring `einstein_iff_all_ledgers_balance` into `ricci00_eq_poisson_source`.

**Attribution & CONJECTURE:**
- Jacobson (1995) establishes `Clausius ↔ Einstein`.
- The linearised weak-field reduction `R_{00} = Δ V` of `(d + 1)`-dimensional GR is standard GR /
  Tangherlini (1963), isolated here as `linearised_ricci00_eq_laplacian`.
- Interpreting `wf.share` as a local measurer's registered share of a gravity-budgeted record flux
  is our reading (**CONJECTURE** where it identifies physics). -/
structure WeakFieldLimit {X : Type*} (d : ℕ) (s : Geometry.Region X (d + 1))
    (ms : MeasurerField s) where
  /-- Positive unit-sphere area `A_{d-1} = Area(S^{d-1})`. -/
  unitSphereArea : ℝ
  unitSphereArea_pos : 0 < unitSphereArea
  /-- Positive source strength (mass) `M`. -/
  sourceMass : ℝ
  sourceMass_pos : 0 < sourceMass
  /-- Exterior radial chart embedding `(0, ∞)` into spacetime points `X`. -/
  radialPoint : ℝ → X
  /-- Static gravitational potential `V(r)` on `r > 0`. -/
  potential : ℝ → ℝ
  /-- `V` is differentiable on `(0, ∞)`. -/
  potential_differentiable : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ potential r
  /-- Vanishing cosmological constant (`Λ = 0`) for Einstein solutions on `s`. -/
  lambda_zero :
    ∀ Λ : ℝ,
      (∀ x : X,
        s.R x - ((1 / 2 : ℝ) * minkowskiTrace (s.R x)) • minkowskiMatrix (d + 1) +
          Λ • minkowskiMatrix (d + 1) =
          (8 * Real.pi * newtonG ms.ħ ms.η) • s.T x) →
      Λ = 0
  /-- Static pressureless vacuum outside the origin (`T_{ii}(radialPoint r) = 0` for all `i`). -/
  exterior_static_vacuum :
    ∀ r : ℝ, 0 < r → ∀ i : Fin (d + 1), s.T (radialPoint r) i i = 0
  /-- Linearised weak-field spherical Ricci-Laplacian equation (`R_{00} = Δ_r V`):
  `d/dr (A_{d-1} r^{d-1} V'(r)) = A_{d-1} r^{d-1} R_{00}(radialPoint r)`. -/
  linearised_ricci00_eq_laplacian :
    ∀ r : ℝ, 0 < r →
      HasDerivAt (fun x : ℝ => sphereArea d unitSphereArea x * deriv potential x)
        (sphereArea d unitSphereArea r * s.R (radialPoint r) 0 0) r
  /-- Inner Gauss flux boundary condition at the point source `r → 0⁺`:
  `A_{d-1} r^{d-1} V'(r) → A_{d-1} G_d M` as `r → 0⁺`. -/
  inner_gauss_flux :
    Tendsto (fun r : ℝ => sphereArea d unitSphereArea r * deriv potential r)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (𝓝 (unitSphereArea * newtonGd d unitSphereArea ms.ħ ms.η * sourceMass))
  /-- Zero-at-infinity potential gauge for `d ≥ 3`. -/
  potential_tendsto_zero : Tendsto potential atTop (𝓝 0)

/-- The `d`-dimensional Newton coupling `G_d` of a `WeakFieldLimit`, determined upstream from
`ms.ħ`, `ms.η`, and `unitSphereArea` (zero free knob). -/
def WeakFieldLimit.Gd {X : Type*} {d : ℕ} {s : Geometry.Region X (d + 1)}
    {ms : MeasurerField s} (wf : WeakFieldLimit d s ms) : ℝ :=
  newtonGd d wf.unitSphereArea ms.ħ ms.η

theorem WeakFieldLimit.Gd_pos {X : Type*} {d : ℕ} (hd : 3 ≤ d)
    {s : Geometry.Region X (d + 1)} {ms : MeasurerField s} (wf : WeakFieldLimit d s ms) :
    0 < wf.Gd :=
  newtonGd_pos hd wf.unitSphereArea_pos ms.ħ_pos ms.η_pos

/-- Per-area registered share `σ(r) := V'(r) / (A_{d-1} G_d)` derived from the potential's
radial field (NOT an assumed field of `WeakFieldLimit`). -/
def WeakFieldLimit.share {X : Type*} {d : ℕ} {s : Geometry.Region X (d + 1)}
    {ms : MeasurerField s} (wf : WeakFieldLimit d s ms) (r : ℝ) : ℝ :=
  deriv wf.potential r / (wf.unitSphereArea * wf.Gd)

/-- Canonical `d`-dimensional attractive potential formula `-G_d M r^{2-d} / (d - 2)` for `d ≥ 3`. -/
def ledgerPotentialFormula (d : ℕ) (Gd M r : ℝ) : ℝ :=
  -Gd * M * r ^ (2 - (d : ℝ)) / ((d : ℝ) - 2)

/-- Matching `ledgerPotentialFormula` to `RecordLocalityD3.radialGreen` for `d ≥ 3`. -/
theorem ledgerPotentialFormula_eq_radialGreen {d : ℕ} (hd : 3 ≤ d) (Gd M r : ℝ) :
    ledgerPotentialFormula d Gd M r =
      -(Gd * M / ((d : ℝ) - 2)) * radialGreen d r := by
  rw [ledgerPotentialFormula, radialGreen_of_ge_three hd]
  ring

/-- Exact radial derivative of `ledgerPotentialFormula` on `r > 0`:
`d/dr (-G_d M r^{2-d} / (d - 2)) = G_d M / r^{d-1} = radialField d Gd M r`. -/
theorem hasDerivAt_ledgerPotentialFormula {d : ℕ} (hd : 3 ≤ d) {Gd M r : ℝ} (hr : 0 < r) :
    HasDerivAt (ledgerPotentialFormula d Gd M) (radialField d Gd M r) r := by
  have hd_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd2 : (d : ℝ) - 2 ≠ 0 := by linarith
  have hpow : HasDerivAt (fun x : ℝ => x ^ (2 - (d : ℝ)))
      ((2 - (d : ℝ)) * r ^ ((2 - (d : ℝ)) - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have hmul := hpow.const_mul (-(Gd * M / ((d : ℝ) - 2)))
  have hfun : (fun x : ℝ => -(Gd * M / ((d : ℝ) - 2)) * x ^ (2 - (d : ℝ))) =
      ledgerPotentialFormula d Gd M := by
    funext x
    unfold ledgerPotentialFormula
    ring
  rw [hfun] at hmul
  convert hmul using 1
  unfold radialField
  have hexp : (2 - (d : ℝ)) - 1 = -((d : ℝ) - 1) := by ring
  rw [hexp, Real.rpow_neg hr.le]
  have hrpow : r ^ ((d : ℝ) - 1) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  field_simp [hd2, hrpow]
  ring

/-- Radial `d`-dimensional Laplace conservation law outside the source:
`d/dr (A_{d-1} r^{d-1} · g(r)) = 0` for all `r > 0`. -/
theorem radial_laplace_of_share_law (d : ℕ) {A_unit Gd M r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => sphereArea d A_unit x * radialField d Gd M x) 0 r := by
  have heq : (fun x : ℝ => sphereArea d A_unit x * radialField d Gd M x) =ᶠ[𝓝 r]
      fun _ : ℝ => A_unit * Gd * M := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    unfold sphereArea radialField
    have hxpow : x ^ ((d : ℝ) - 1) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
    field_simp [hxpow]
  exact (hasDerivAt_const r (A_unit * Gd * M)).congr_of_eventuallyEq heq

/-- Mean Value Theorem helper on `(0, ∞)`: a function with zero derivative everywhere on `(0, ∞)`
is constant on `(0, ∞)`. -/
private lemma eq_of_hasDerivAt_zero_on_Ioi {f : ℝ → ℝ}
    (hf : ∀ r : ℝ, 0 < r → HasDerivAt f 0 r) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    f r₁ = f r₂ := by
  have hlt : ∀ a b : ℝ, 0 < a → a < b → f a = f b := by
    intro a b ha hab
    have hcont : ContinuousOn f (Set.Icc a b) := fun x hx =>
      (hf x (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f ((fun _ => (0 : ℝ)) x) x := fun x hx =>
      hf x (lt_trans ha hx.1)
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ => (0 : ℝ)) hab hcont hderiv
    have hne : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
    have hzero : f b - f a = 0 := by
      have := (div_eq_zero_iff.mp hc.symm).resolve_right hne
      exact this
    linarith
  rcases lt_trichotomy r₁ r₂ with h | rfl | h
  · exact hlt r₁ r₂ hr₁ h
  · rfl
  · exact (hlt r₂ r₁ hr₂ h).symm

/-- **Finite-scale potential derivation wired through `ricci00_eq_poisson_source`:**
From a balanced ledger (`einstein_iff_all_ledgers_balance`), `wf.lambda_zero`,
`ricci00_eq_poisson_source`, `wf.linearised_ricci00_eq_laplacian`, and `wf.inner_gauss_flux`,
we **derive**:
1. `wf.share r = M / (A_{d-1} r^{d-1})` (the inverse-area share law),
2. `HasDerivAt wf.potential (G_d M / r^{d-1}) r` (the inverse-power gravitational field),
3. `wf.potential r = -G_d M r^{2-d} / (d - 2) + C` on `(0, ∞)` up to an additive constant fixed at
   any finite reference radius `r_ref > 0`. -/
theorem weak_field_potential_up_to_const {X Cell : Type*} {d : ℕ} (hd : 3 ≤ d)
    {s : Geometry.Region X (d + 1)} {ms : MeasurerField s}
    {reg : X → Registration.Registrar Cell}
    (hkT : ∀ x, (reg x).kT = (ms.measurer x).temperature)
    (hbal : ∀ x, registrationLedger (ms.measurer x) (reg x))
    (wf : WeakFieldLimit d s ms) {r_ref : ℝ} (hr_ref : 0 < r_ref) :
    (∀ r : ℝ, 0 < r → wf.share r = registeredShare d wf.unitSphereArea wf.sourceMass r) ∧
    (∀ r : ℝ, 0 < r → HasDerivAt wf.potential (radialField d wf.Gd wf.sourceMass r) r) ∧
    (∀ r : ℝ, 0 < r →
      wf.potential r =
        ledgerPotentialFormula d wf.Gd wf.sourceMass r +
          (wf.potential r_ref - ledgerPotentialFormula d wf.Gd wf.sourceMass r_ref)) := by
  -- 1. Balanced ledger implies Einstein's equation (`einsteinHolds_iff_all_ledgers_balance`).
  have hEin : EinsteinHolds s ms :=
    (einsteinHolds_iff_all_ledgers_balance (by omega) s ms reg hkT).mp hbal
  rcases hEin with ⟨Λ, hΛ⟩
  -- 2. Vanishing cosmological constant (`Λ = 0`).
  have hLam0 : Λ = 0 := wf.lambda_zero Λ hΛ
  have hEin0 : ∀ x : X,
      s.R x - ((1 / 2 : ℝ) * minkowskiTrace (s.R x)) • minkowskiMatrix (d + 1) =
        (8 * Real.pi * newtonG ms.ħ ms.η) • s.T x := by
    intro x
    simpa [hLam0] using hΛ x
  -- 3. Wire `ricci00_eq_poisson_source` on the exterior static vacuum chart: `R_{00}(r) = 0`.
  have hR00_zero : ∀ r : ℝ, 0 < r → s.R (wf.radialPoint r) 0 0 = 0 := by
    intro r hr
    have hpois := ricci00_eq_poisson_source hd wf.unitSphereArea_pos (hEin0 (wf.radialPoint r))
      (fun i _ => wf.exterior_static_vacuum r hr i)
    rw [wf.exterior_static_vacuum r hr 0, mul_zero] at hpois
    exact hpois
  -- 4. Linearised `R_{00} = Δ_r V` gives `d/dr (A_{d-1} r^{d-1} V'(r)) = 0` on `(0, ∞)`.
  have hflux_deriv_zero : ∀ r : ℝ, 0 < r →
      HasDerivAt (fun x : ℝ => sphereArea d wf.unitSphereArea x * deriv wf.potential x) 0 r := by
    intro r hr
    have hlap := wf.linearised_ricci00_eq_laplacian r hr
    rwa [hR00_zero r hr, mul_zero] at hlap
  -- 5. By MVT on `(0, ∞)` + `inner_gauss_flux` as `r → 0⁺`, the radial flux is identically
  --    `A_{d-1} G_d M` on `(0, ∞)`.
  have hflux_const : ∀ r : ℝ, 0 < r →
      sphereArea d wf.unitSphereArea r * deriv wf.potential r =
        wf.unitSphereArea * wf.Gd * wf.sourceMass := by
    intro r hr
    have hEv : (fun x : ℝ => sphereArea d wf.unitSphereArea x * deriv wf.potential x) =ᶠ[
        nhdsWithin (0 : ℝ) (Set.Ioi 0)]
        fun _ : ℝ => sphereArea d wf.unitSphereArea r * deriv wf.potential r := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact eq_of_hasDerivAt_zero_on_Ioi hflux_deriv_zero hx hr
    have ht_const : Tendsto
        (fun x : ℝ => sphereArea d wf.unitSphereArea x * deriv wf.potential x)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (𝓝 (sphereArea d wf.unitSphereArea r * deriv wf.potential r)) :=
      tendsto_const_nhds.congr' hEv.symm
    exact tendsto_nhds_unique ht_const wf.inner_gauss_flux
  -- 6. Derive the inverse-power radial field `V'(r) = G_d M / r^{d-1}` and the share law.
  have hGd : 0 < wf.Gd := wf.Gd_pos hd
  have hGN : 0 < newtonG ms.ħ ms.η := by
    unfold newtonG
    have hħ := ms.ħ_pos
    have hη := ms.η_pos
    positivity
  have hfield : ∀ r : ℝ, 0 < r → deriv wf.potential r = radialField d wf.Gd wf.sourceMass r := by
    intro r hr
    have hfc := hflux_const r hr
    have harea : 0 < sphereArea d wf.unitSphereArea r := sphereArea_pos d wf.unitSphereArea_pos hr
    have hrpow : 0 < r ^ ((d : ℝ) - 1) := Real.rpow_pos_of_pos hr _
    unfold radialField
    unfold sphereArea at hfc
    have hA0 : wf.unitSphereArea ≠ 0 := wf.unitSphereArea_pos.ne'
    field_simp [hrpow.ne']
    have hmul : wf.unitSphereArea * (deriv wf.potential r * r ^ ((d : ℝ) - 1)) =
        wf.unitSphereArea * (wf.Gd * wf.sourceMass) := by linarith
    exact mul_left_cancel₀ hA0 hmul
  have hshare : ∀ r : ℝ, 0 < r →
      wf.share r = registeredShare d wf.unitSphereArea wf.sourceMass r := by
    intro r hr
    have hAGd : wf.unitSphereArea * wf.Gd ≠ 0 := (mul_pos wf.unitSphereArea_pos hGd).ne'
    have hflux_share : wf.share r * sphereArea d wf.unitSphereArea r = wf.sourceMass := by
      unfold WeakFieldLimit.share
      have hfc := hflux_const r hr
      calc
        deriv wf.potential r / (wf.unitSphereArea * wf.Gd) * sphereArea d wf.unitSphereArea r
          = (sphereArea d wf.unitSphereArea r * deriv wf.potential r) /
              (wf.unitSphereArea * wf.Gd) := by ring
        _ = (wf.unitSphereArea * wf.Gd * wf.sourceMass) / (wf.unitSphereArea * wf.Gd) := by
              rw [hfc]
        _ = wf.sourceMass := mul_div_cancel_left₀ wf.sourceMass hAGd
    exact (share_law (d := d) (A_unit := wf.unitSphereArea) (Gd := wf.Gd)
      (M := wf.sourceMass) (ħ := ms.ħ) (G := newtonG ms.ħ ms.η)
      wf.unitSphereArea_pos ms.ħ_pos hGN hr hflux_share rfl).1
  have hderiv : ∀ r : ℝ, 0 < r →
      HasDerivAt wf.potential (radialField d wf.Gd wf.sourceMass r) r := by
    intro r hr
    rw [← hfield r hr]
    exact (wf.potential_differentiable r hr).hasDerivAt
  have hdiff_zero : ∀ r : ℝ, 0 < r →
      HasDerivAt (wf.potential - ledgerPotentialFormula d wf.Gd wf.sourceMass) 0 r := by
    intro r hr
    have hsub := (hderiv r hr).sub
      (hasDerivAt_ledgerPotentialFormula hd (Gd := wf.Gd) (M := wf.sourceMass) hr)
    rwa [sub_self] at hsub
  refine ⟨hshare, hderiv, fun r hr => ?_⟩
  have hconst := eq_of_hasDerivAt_zero_on_Ioi hdiff_zero hr hr_ref
  simp only [Pi.sub_apply] at hconst
  linarith

/-- **`weak_field_bridge`:**
In `d ≥ 3` spatial dimensions (`d + 1` spacetime dimensions), given a balanced measurer ledger
(`∀ x, registrationLedger (ms.measurer x) (reg x)` at derived temperature
`(ms.measurer x).temperature`) and a `WeakFieldLimit d s ms` bridge:
1. Wiring `einstein_iff_all_ledgers_balance` → `Λ = 0` → `ricci00_eq_poisson_source` →
   `R_{00} = Δ_r V` → MVT + `inner_gauss_flux`, the derived share on the sphere of radius `r > 0`
   is `M / (A_{d-1} r^{d-1})`.
2. The radial derivative of the static potential is the inverse-power field `G_d M / r^{d-1}`.
3. Integrating on `(0, ∞)` and pinning the zero-point via `V(r) → 0` (`d ≥ 3`) derives the exact
   potential `V(r) = -G_d M r^{2-d} / (d - 2)`.
4. `V(r)` matches `RecordLocalityD3.radialGreen d r` up to `-(G_d M / (d - 2))`.
5. `V` satisfies the radial `d`-dimensional Laplace conservation law outside the source:
   `deriv (fun x => sphereArea d A_{d-1} x * deriv V x) r = 0`. -/
theorem weak_field_bridge {X Cell : Type*} {d : ℕ} (hd : 3 ≤ d)
    {s : Geometry.Region X (d + 1)} {ms : MeasurerField s}
    {reg : X → Registration.Registrar Cell}
    (hkT : ∀ x, (reg x).kT = (ms.measurer x).temperature)
    (hbal : ∀ x, registrationLedger (ms.measurer x) (reg x))
    (wf : WeakFieldLimit d s ms) :
    (∀ r : ℝ, 0 < r →
      wf.share r = wf.sourceMass / (wf.unitSphereArea * r ^ ((d : ℝ) - 1))) ∧
    (∀ r : ℝ, 0 < r →
      deriv wf.potential r = wf.Gd * wf.sourceMass / r ^ ((d : ℝ) - 1)) ∧
    (∀ r : ℝ, 0 < r →
      wf.potential r = -wf.Gd * wf.sourceMass * r ^ (2 - (d : ℝ)) / ((d : ℝ) - 2)) ∧
    (∀ r : ℝ, 0 < r →
      wf.potential r = -(wf.Gd * wf.sourceMass / ((d : ℝ) - 2)) * radialGreen d r) ∧
    (∀ r : ℝ, 0 < r →
      deriv (fun x : ℝ => sphereArea d wf.unitSphereArea x * deriv wf.potential x) r = 0) := by
  have ⟨hshare, hderiv, hconst⟩ :=
    weak_field_potential_up_to_const hd hkT hbal wf zero_lt_one
  set C : ℝ := wf.potential 1 - ledgerPotentialFormula d wf.Gd wf.sourceMass 1
  -- Show `C = 0` using `potential_tendsto_zero` and `radialGreen_tendsto_zero_iff` (`d ≥ 3`).
  have hV0_tend : Tendsto (ledgerPotentialFormula d wf.Gd wf.sourceMass) atTop (𝓝 0) := by
    have hg : Tendsto (radialGreen d) atTop (𝓝 0) :=
      (radialGreen_tendsto_zero_iff (by omega)).mpr hd
    have hscaled : Tendsto
        (fun r : ℝ => -(wf.Gd * wf.sourceMass / ((d : ℝ) - 2)) * radialGreen d r)
        atTop (𝓝 (-(wf.Gd * wf.sourceMass / ((d : ℝ) - 2)) * 0)) :=
      hg.const_mul _
    rw [mul_zero] at hscaled
    exact hscaled.congr fun r => (ledgerPotentialFormula_eq_radialGreen hd wf.Gd wf.sourceMass r).symm
  have hC_tend : Tendsto (fun _ : ℝ => C) atTop (𝓝 0) := by
    have hsub := wf.potential_tendsto_zero.sub hV0_tend
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hcr := hconst r hr
    linarith
  have hC0 : C = 0 := tendsto_nhds_unique tendsto_const_nhds hC_tend
  have hpot : ∀ r : ℝ, 0 < r →
      wf.potential r = -wf.Gd * wf.sourceMass * r ^ (2 - (d : ℝ)) / ((d : ℝ) - 2) := by
    intro r hr
    have hcr := hconst r hr
    rw [hC0, add_zero] at hcr
    exact hcr
  refine ⟨hshare, fun r hr => (hderiv r hr).deriv, hpot, ?_, ?_⟩
  · intro r hr
    rw [hpot r hr]
    exact ledgerPotentialFormula_eq_radialGreen hd wf.Gd wf.sourceMass r
  · intro r hr
    have hEv : (fun x : ℝ => sphereArea d wf.unitSphereArea x * deriv wf.potential x) =ᶠ[𝓝 r]
        fun x : ℝ => sphereArea d wf.unitSphereArea x * radialField d wf.Gd wf.sourceMass x := by
      filter_upwards [Ioi_mem_nhds hr] with x hx
      rw [(hderiv x hx).deriv]
    rw [hEv.deriv_eq]
    exact (radial_laplace_of_share_law d (A_unit := wf.unitSphereArea)
      (Gd := wf.Gd) (M := wf.sourceMass) hr).deriv

/-- **Finite-radius static dust ball — deriving BOTH the inverse-power law AND the exact
Tangherlini coupling `G_d = newtonGd` directly from `ricci00_eq_poisson_source` + FTC (ZERO
`newtonGd` in any hypothesis!):**
Given a balanced measurer ledger with `Λ = 0` (e.g. via `lambda_eq_zero_of_flat_vacuum`), a
spherical static pressureless dust distribution supported on `[0, R_src]` (`R_src > 0`) with
enclosed mass `M = ∫ r in (0:ℝ)..R_src, sphereArea d A_unit r * s.T (radialPoint r) 0 0` and
vacuum `T_{00} = 0` for `r > R_src`, if the radial flux `Φ(r) = A_{d-1} r^{d-1} V'(r)` vanishes
at the origin (`Φ(0) = 0`) and obeys the linearised spherical Ricci-Laplacian equation
`Φ'(r) = A_{d-1} r^{d-1} R_{00}(radialPoint r)` on `[0, ∞)`, then for every exterior radius
`r ≥ R_src`:
1. `Φ(r) = A_{d-1} · newtonGd d A_unit ms.ħ ms.η · M`,
2. `V'(r) = newtonGd d A_unit ms.ħ ms.η * M / r^{d-1}` (inverse-power law with GR coupling),
3. and if `V(r) → 0` as `r → ∞`, `V(r) = -newtonGd d A_unit ms.ħ ms.η * M * r^{2-d} / (d - 2)`. -/
theorem dustBall_exterior_field_from_einstein {X Cell : Type*} {d : ℕ} (hd : 3 ≤ d)
    {s : Geometry.Region X (d + 1)} {ms : MeasurerField s}
    {reg : X → Registration.Registrar Cell}
    (hkT : ∀ x, (reg x).kT = (ms.measurer x).temperature)
    (hbal : ∀ x, registrationLedger (ms.measurer x) (reg x))
    {A_unit R_src M : ℝ} (hA : 0 < A_unit) (hR_src : 0 < R_src)
    (radialPoint : ℝ → X) (V : ℝ → ℝ)
    (hV_diff : ∀ r : ℝ, R_src ≤ r → DifferentiableAt ℝ V r)
    (hLam0 : ∀ Λ : ℝ,
      (∀ x : X,
        s.R x - ((1 / 2 : ℝ) * minkowskiTrace (s.R x)) • minkowskiMatrix (d + 1) +
          Λ • minkowskiMatrix (d + 1) =
          (8 * Real.pi * newtonG ms.ħ ms.η) • s.T x) →
      Λ = 0)
    (hdust : ∀ r : ℝ, 0 ≤ r → ∀ i : Fin (d + 1), i ≠ 0 → s.T (radialPoint r) i i = 0)
    (hvac : ∀ r : ℝ, R_src < r → s.T (radialPoint r) 0 0 = 0)
    (hLap : ∀ r : ℝ, 0 ≤ r →
      HasDerivAt (fun x : ℝ => sphereArea d A_unit x * deriv V x)
        (sphereArea d A_unit r * s.R (radialPoint r) 0 0) r)
    (hInt : IntervalIntegrable
      (fun r : ℝ => sphereArea d A_unit r * s.R (radialPoint r) 0 0)
      MeasureTheory.volume 0 R_src)
    (hPhi0 : sphereArea d A_unit 0 * deriv V 0 = 0)
    (hMass : ∫ r in (0 : ℝ)..R_src, sphereArea d A_unit r * s.T (radialPoint r) 0 0 = M)
    (hV_zero : Tendsto V atTop (𝓝 0)) :
    let Gd := newtonGd d A_unit ms.ħ ms.η
    (∀ r : ℝ, R_src ≤ r → sphereArea d A_unit r * deriv V r = A_unit * Gd * M) ∧
    (∀ r : ℝ, R_src ≤ r → deriv V r = radialField d Gd M r) ∧
    (∀ r : ℝ, R_src ≤ r → V r = ledgerPotentialFormula d Gd M r) := by
  intro Gd
  have hEin : EinsteinHolds s ms :=
    (einsteinHolds_iff_all_ledgers_balance (by omega) s ms reg hkT).mp hbal
  rcases hEin with ⟨Λ, hΛ⟩
  have hL0 : Λ = 0 := hLam0 Λ hΛ
  have hEin0 : ∀ x : X,
      s.R x - ((1 / 2 : ℝ) * minkowskiTrace (s.R x)) • minkowskiMatrix (d + 1) =
        (8 * Real.pi * newtonG ms.ħ ms.η) • s.T x := fun x => by simpa [hL0] using hΛ x
  -- Wire `ricci00_eq_poisson_source` on `[0, ∞)`: `R_{00}(r) = (A_unit * Gd) * T_{00}(r)`.
  have hR00 : ∀ r : ℝ, 0 ≤ r →
      s.R (radialPoint r) 0 0 = (A_unit * Gd) * s.T (radialPoint r) 0 0 :=
    fun r hr => ricci00_eq_poisson_source hd hA (hEin0 (radialPoint r)) (hdust r hr)
  -- FTC on `[0, R_src]`: `Φ(R_src) = Φ(R_src) - Φ(0) = ∫_0^{R_src} A r^{d-1} R_{00}(r) dr = A Gd M`.
  have hPhi_R : sphereArea d A_unit R_src * deriv V R_src = A_unit * Gd * M := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => sphereArea d A_unit x * deriv V x)
      (f' := fun r : ℝ => sphereArea d A_unit r * s.R (radialPoint r) 0 0)
      (a := (0 : ℝ)) (b := R_src)
      (fun r hr => by
        rw [Set.uIcc_of_le hR_src.le] at hr
        exact hLap r hr.1)
      hInt
    rw [hPhi0, sub_zero] at hftc
    rw [← hftc, ← hMass]
    have hcongr : Set.EqOn
        (fun r : ℝ => sphereArea d A_unit r * s.R (radialPoint r) 0 0)
        (fun r : ℝ => (A_unit * Gd) * (sphereArea d A_unit r * s.T (radialPoint r) 0 0))
        (Set.uIcc 0 R_src) := by
      intro r hr
      rw [Set.uIcc_of_le hR_src.le] at hr
      dsimp only
      rw [hR00 r hr.1]
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  -- Exterior constancy of `Φ(r)` for `r ≥ R_src` via MVT (`T_{00} = 0 ⟹ R_{00} = 0 ⟹ Φ' = 0`).
  have hPhi_ext : ∀ r : ℝ, R_src ≤ r →
      sphereArea d A_unit r * deriv V r = A_unit * Gd * M := by
    intro r hr
    rcases eq_or_lt_of_le hr with rfl | hgt
    · exact hPhi_R
    · have hcont : ContinuousOn (fun x : ℝ => sphereArea d A_unit x * deriv V x)
          (Set.Icc R_src r) := fun x hx =>
        (hLap x (le_trans hR_src.le hx.1)).continuousAt.continuousWithinAt
      have hderiv0 : ∀ x ∈ Set.Ioo R_src r,
          HasDerivAt (fun y : ℝ => sphereArea d A_unit y * deriv V y) 0 x := by
        intro x hx
        have hlap := hLap x (le_trans hR_src.le hx.1.le)
        rw [hR00 x (le_trans hR_src.le hx.1.le), hvac x hx.1, mul_zero, mul_zero] at hlap
        exact hlap
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope
        (fun x : ℝ => sphereArea d A_unit x * deriv V x) (fun _ => (0 : ℝ)) hgt hcont hderiv0
      have hne : r - R_src ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgt)
      have hdiff0 : sphereArea d A_unit r * deriv V r - sphereArea d A_unit R_src * deriv V R_src = 0 :=
        (div_eq_zero_iff.mp hc.symm).resolve_right hne
      linarith
  -- Divide by `sphereArea` to obtain `V'(r) = Gd M / r^{d-1}` on `[R_src, ∞)`.
  have hfield : ∀ r : ℝ, R_src ≤ r → deriv V r = radialField d Gd M r := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le hR_src hr
    have hrpow : 0 < r ^ ((d : ℝ) - 1) := Real.rpow_pos_of_pos hr_pos _
    have hfc := hPhi_ext r hr
    unfold radialField
    unfold sphereArea at hfc
    field_simp [hrpow.ne']
    have hmul : A_unit * (deriv V r * r ^ ((d : ℝ) - 1)) = A_unit * (Gd * M) := by linarith
    exact mul_left_cancel₀ hA.ne' hmul
  -- Integrate `V'` on `[R_src, ∞)` and pin the additive constant via `V → 0`.
  have hpot_const : ∀ r : ℝ, R_src ≤ r →
      V r - ledgerPotentialFormula d Gd M r = V R_src - ledgerPotentialFormula d Gd M R_src := by
    intro r hr
    rcases eq_or_lt_of_le hr with rfl | hgt
    · rfl
    · have hdiff : ∀ x : ℝ, R_src ≤ x →
          HasDerivAt (V - ledgerPotentialFormula d Gd M) 0 x := by
        intro x hx
        have hx_pos : 0 < x := lt_of_lt_of_le hR_src hx
        have h1 : HasDerivAt V (radialField d Gd M x) x := by
          rw [← hfield x hx]
          exact (hV_diff x hx).hasDerivAt
        have hsub := h1.sub (hasDerivAt_ledgerPotentialFormula hd (Gd := Gd) (M := M) hx_pos)
        rwa [sub_self] at hsub
      have hcont : ContinuousOn (V - ledgerPotentialFormula d Gd M) (Set.Icc R_src r) :=
        fun x hx => (hdiff x hx.1).continuousAt.continuousWithinAt
      have hd0 : ∀ x ∈ Set.Ioo R_src r,
          HasDerivAt (V - ledgerPotentialFormula d Gd M) ((fun _ => (0 : ℝ)) x) x :=
        fun x hx => hdiff x hx.1.le
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope
        (V - ledgerPotentialFormula d Gd M) (fun _ => (0 : ℝ)) hgt hcont hd0
      have hne : r - R_src ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgt)
      have h0 : (V - ledgerPotentialFormula d Gd M) r -
          (V - ledgerPotentialFormula d Gd M) R_src = 0 :=
        (div_eq_zero_iff.mp hc.symm).resolve_right hne
      simp only [Pi.sub_apply] at h0
      linarith
  have hV0_tend : Tendsto (ledgerPotentialFormula d Gd M) atTop (𝓝 0) := by
    have hg : Tendsto (radialGreen d) atTop (𝓝 0) :=
      (radialGreen_tendsto_zero_iff (by omega)).mpr hd
    have hscaled : Tendsto (fun r : ℝ => -(Gd * M / ((d : ℝ) - 2)) * radialGreen d r)
        atTop (𝓝 (-(Gd * M / ((d : ℝ) - 2)) * 0)) := hg.const_mul _
    rw [mul_zero] at hscaled
    exact hscaled.congr fun r => (ledgerPotentialFormula_eq_radialGreen hd Gd M r).symm
  have hC0 : V R_src - ledgerPotentialFormula d Gd M R_src = 0 := by
    have hsub := hV_zero.sub hV0_tend
    rw [sub_zero] at hsub
    have hC_tend : Tendsto (fun _ : ℝ => V R_src - ledgerPotentialFormula d Gd M R_src)
        atTop (𝓝 0) := by
      refine hsub.congr' ?_
      filter_upwards [eventually_ge_atTop R_src] with r hr
      exact hpot_const r hr
    exact tendsto_nhds_unique tendsto_const_nhds hC_tend
  refine ⟨hPhi_ext, hfield, fun r hr => ?_⟩
  have h := hpot_const r hr
  rw [hC0] at h
  linarith

/-- Non-vacuity witness: for any `d ≥ 3`, `s : Geometry.Region X (d + 1)`, `ms : MeasurerField s`
satisfying `EinsteinHolds s ms` with `Λ = 0` and exterior static vacuum along `radialPoint`,
the canonical potential `ledgerPotentialFormula` inhabits `WeakFieldLimit d s ms`.
Notice this witness genuinely consumes `hEin : EinsteinHolds s ms` via `ricci00_eq_poisson_source`
to verify `linearised_ricci00_eq_laplacian`. -/
def canonicalWeakFieldLimit {X : Type*} {d : ℕ} (hd : 3 ≤ d)
    (s : Geometry.Region X (d + 1)) (ms : MeasurerField s)
    (hEin : EinsteinHolds s ms)
    (A_unit M : ℝ) (hA : 0 < A_unit) (hM : 0 < M)
    (radialPoint : ℝ → X)
    (hLam0 : ∀ Λ : ℝ,
      (∀ x : X,
        s.R x - ((1 / 2 : ℝ) * minkowskiTrace (s.R x)) • minkowskiMatrix (d + 1) +
          Λ • minkowskiMatrix (d + 1) =
          (8 * Real.pi * newtonG ms.ħ ms.η) • s.T x) →
      Λ = 0)
    (hVac : ∀ r : ℝ, 0 < r → ∀ i : Fin (d + 1), s.T (radialPoint r) i i = 0) :
    WeakFieldLimit d s ms where
  unitSphereArea := A_unit
  unitSphereArea_pos := hA
  sourceMass := M
  sourceMass_pos := hM
  radialPoint := radialPoint
  potential := ledgerPotentialFormula d (newtonGd d A_unit ms.ħ ms.η) M
  potential_differentiable r hr := (hasDerivAt_ledgerPotentialFormula hd hr).differentiableAt
  lambda_zero := hLam0
  exterior_static_vacuum := hVac
  linearised_ricci00_eq_laplacian r hr := by
    -- Genuinely use `hEin` + `hLam0` + `ricci00_eq_poisson_source` to derive `R_{00} = 0`.
    rcases hEin with ⟨Λ, hΛ⟩
    have hL0 : Λ = 0 := hLam0 Λ hΛ
    have hEin0 : s.R (radialPoint r) -
        ((1 / 2 : ℝ) * minkowskiTrace (s.R (radialPoint r))) • minkowskiMatrix (d + 1) =
        (8 * Real.pi * newtonG ms.ħ ms.η) • s.T (radialPoint r) := by
      simpa [hL0] using hΛ (radialPoint r)
    have hR00 : s.R (radialPoint r) 0 0 = 0 := by
      have hpois := ricci00_eq_poisson_source hd hA hEin0 (fun i _ => hVac r hr i)
      rw [hVac r hr 0, mul_zero] at hpois
      exact hpois
    rw [hR00, mul_zero]
    have hEv : (fun x : ℝ => sphereArea d A_unit x *
          deriv (ledgerPotentialFormula d (newtonGd d A_unit ms.ħ ms.η) M) x) =ᶠ[𝓝 r]
        fun x : ℝ => sphereArea d A_unit x * radialField d (newtonGd d A_unit ms.ħ ms.η) M x := by
      filter_upwards [Ioi_mem_nhds hr] with x hx
      rw [(hasDerivAt_ledgerPotentialFormula hd hx).deriv]
    exact (radial_laplace_of_share_law d (A_unit := A_unit)
      (Gd := newtonGd d A_unit ms.ħ ms.η) (M := M) hr).congr_of_eventuallyEq hEv
  inner_gauss_flux := by
    have hEv : (fun x : ℝ => sphereArea d A_unit x *
          deriv (ledgerPotentialFormula d (newtonGd d A_unit ms.ħ ms.η) M) x) =ᶠ[
        nhdsWithin (0 : ℝ) (Set.Ioi 0)]
        fun _ : ℝ => A_unit * newtonGd d A_unit ms.ħ ms.η * M := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [(hasDerivAt_ledgerPotentialFormula hd hx).deriv]
      unfold sphereArea radialField
      have hxpow : x ^ ((d : ℝ) - 1) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
      field_simp [hxpow]
    exact tendsto_const_nhds.congr' hEv.symm
  potential_tendsto_zero := by
    have hg : Tendsto (radialGreen d) atTop (𝓝 0) :=
      (radialGreen_tendsto_zero_iff (by omega)).mpr hd
    have hscaled : Tendsto
        (fun r : ℝ => -(newtonGd d A_unit ms.ħ ms.η * M / ((d : ℝ) - 2)) * radialGreen d r)
        atTop (𝓝 (-(newtonGd d A_unit ms.ħ ms.η * M / ((d : ℝ) - 2)) * 0)) :=
      hg.const_mul _
    rw [mul_zero] at hscaled
    exact hscaled.congr fun r =>
      (ledgerPotentialFormula_eq_radialGreen hd (newtonGd d A_unit ms.ħ ms.η) M r).symm

/-! ## 3. Composing the balanced ledger with Ehrenfest (`ledger_orbit_stable_iff`) -/

/-- General radial effective potential `V_eff(r) = L^2 / (2 r^2) + V(r)` for angular momentum `L`
and an arbitrary radial potential `V`. -/
def effectivePotential (L : ℝ) (V : ℝ → ℝ) (r : ℝ) : ℝ :=
  L ^ 2 / (2 * r ^ 2) + V r

/-- Rescaling lemma linking `effectivePotential L V` to `RecordStabilityD3.vEff` whenever `V`
equals `-κ r^{2-d}` on `(0, ∞)` with `κ > 0`. Public for downstream reuse (e.g. `Interlock`). -/
theorem effectivePotential_eq_scaled_vEff {d : ℕ} {L κ : ℝ} (hκ : 0 < κ)
    {V : ℝ → ℝ} (hV : ∀ r : ℝ, 0 < r → V r = -(κ * r ^ (2 - (d : ℝ)))) :
    ∀ r : ℝ, 0 < r →
      effectivePotential L V r = κ * vEff (L / Real.sqrt κ) (d : ℝ) r := by
  intro r hr
  unfold effectivePotential vEff RecordStabilityD3.potential
  rw [hV r hr, div_pow, Real.sq_sqrt hκ.le]
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hr2 : 2 * r ^ 2 ≠ 0 := by positivity
  field_simp [hκ0, hr2]

/-- First-derivative rescaling lemma linking `deriv (effectivePotential L V)` to
`deriv (RecordStabilityD3.vEff (L / √κ) d)`. Public for downstream reuse (e.g. `Interlock`). -/
theorem deriv_effectivePotential_eq_scaled {d : ℕ} {L κ : ℝ} (hκ : 0 < κ)
    {V : ℝ → ℝ} (hV : ∀ r : ℝ, 0 < r → V r = -(κ * r ^ (2 - (d : ℝ))))
    {r : ℝ} (hr : 0 < r) :
    deriv (effectivePotential L V) r = κ * deriv (vEff (L / Real.sqrt κ) (d : ℝ)) r := by
  have hEq : effectivePotential L V =ᶠ[𝓝 r]
      fun x => κ * vEff (L / Real.sqrt κ) (d : ℝ) x := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact effectivePotential_eq_scaled_vEff hκ hV x hx
  rw [hEq.deriv_eq, ((hasDerivAt_vEff hr).const_mul κ).deriv, deriv_vEff hr]

/-- Second-derivative rescaling lemma linking `deriv (deriv (effectivePotential L V))` to
`deriv (deriv (RecordStabilityD3.vEff (L / √κ) d))`. Public for downstream reuse (e.g. `Interlock`). -/
theorem second_deriv_effectivePotential_eq_scaled {d : ℕ} {L κ : ℝ} (hκ : 0 < κ)
    {V : ℝ → ℝ} (hV : ∀ r : ℝ, 0 < r → V r = -(κ * r ^ (2 - (d : ℝ))))
    {r : ℝ} (hr : 0 < r) :
    deriv (deriv (effectivePotential L V)) r =
      κ * deriv (deriv (vEff (L / Real.sqrt κ) (d : ℝ))) r := by
  have hEq : deriv (effectivePotential L V) =ᶠ[𝓝 r]
      fun x => κ * vEffDeriv (L / Real.sqrt κ) (d : ℝ) x := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    rw [deriv_effectivePotential_eq_scaled hκ hV hx, deriv_vEff hx]
  rw [hEq.deriv_eq, ((hasDerivAt_vEffDeriv hr).const_mul κ).deriv, deriv_deriv_vEff hr]

/-- Exact second derivative of the ledger-derived effective potential at any positive critical
radius `r₀ > 0`, obtained by composing `weak_field_bridge` (which passes through `share_law`)
with `RecordStabilityD3.vEff_second_deriv_at_crit`:
`V_eff''(r₀) = G_d M (4 - d) r₀^{-d}`. -/
theorem ledger_orbit_second_deriv_at_crit {X Cell : Type*} {d : ℕ} (hd : 3 ≤ d)
    {s : Geometry.Region X (d + 1)} {ms : MeasurerField s}
    {reg : X → Registration.Registrar Cell}
    (hkT : ∀ x, (reg x).kT = (ms.measurer x).temperature)
    (hbal : ∀ x, registrationLedger (ms.measurer x) (reg x))
    (wf : WeakFieldLimit d s ms) {L r₀ : ℝ} (hr₀ : 0 < r₀)
    (hcrit : deriv (effectivePotential L wf.potential) r₀ = 0) :
    deriv (deriv (effectivePotential L wf.potential)) r₀ =
      wf.Gd * wf.sourceMass * (4 - (d : ℝ)) * r₀ ^ (-(d : ℝ)) := by
  have hbridge := weak_field_bridge hd hkT hbal wf
  have hd_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd2 : 0 < (d : ℝ) - 2 := by linarith
  have hGd : 0 < wf.Gd := wf.Gd_pos hd
  set κ : ℝ := wf.Gd * wf.sourceMass / ((d : ℝ) - 2)
  have hκ : 0 < κ := div_pos (mul_pos hGd wf.sourceMass_pos) hd2
  have hV : ∀ r : ℝ, 0 < r → wf.potential r = -(κ * r ^ (2 - (d : ℝ))) := by
    intro r hr
    rw [hbridge.2.2.1 r hr]
    dsimp [κ]
    ring
  have hcrit' : deriv (vEff (L / Real.sqrt κ) (d : ℝ)) r₀ = 0 := by
    rw [deriv_effectivePotential_eq_scaled hκ hV hr₀] at hcrit
    exact (mul_eq_zero.mp hcrit).resolve_left hκ.ne'
  rw [second_deriv_effectivePotential_eq_scaled hκ hV hr₀,
    vEff_second_deriv_at_crit hr₀ hcrit']
  dsimp [κ]
  field_simp [hd2.ne']

/-- **`ledger_orbit_stable_iff`:**
Composing `MeasuredSpacetime.einstein_iff_all_ledgers_balance`, `share_law`, `weak_field_bridge`,
and Ehrenfest (`RecordStabilityD3.ehrenfest_circular_stable_iff`): in `d ≥ 3` spatial dimensions
(`d + 1` spacetime dimensions), a circular orbit in the static potential produced by a balanced
measurer ledger is linearly stable (`∃ r₀ > 0, V_eff'(r₀) = 0 ∧ V_eff''(r₀) > 0`) if and only
if `d < 4`.

The proof passes explicitly through `share_law` via `weak_field_bridge` and does not assume the
potential formula.

**CONJECTURE (physical reading):** Identifying circular-orbit stability with the persistence of a
bound record makes `d < 4` a statement about the ledger's share fall-off. -/
theorem ledger_orbit_stable_iff {X Cell : Type*} {d : ℕ} (hd : 3 ≤ d)
    {s : Geometry.Region X (d + 1)} {ms : MeasurerField s}
    {reg : X → Registration.Registrar Cell}
    (hkT : ∀ x, (reg x).kT = (ms.measurer x).temperature)
    (hbal : ∀ x, registrationLedger (ms.measurer x) (reg x))
    (wf : WeakFieldLimit d s ms) {L : ℝ} (hL : 0 < L) :
    (∃ r₀ : ℝ, 0 < r₀ ∧
      deriv (effectivePotential L wf.potential) r₀ = 0 ∧
      0 < deriv (deriv (effectivePotential L wf.potential)) r₀) ↔ d < 4 := by
  have hbridge := weak_field_bridge hd hkT hbal wf
  have hd_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd2 : 0 < (d : ℝ) - 2 := by linarith
  have hGd : 0 < wf.Gd := wf.Gd_pos hd
  set κ : ℝ := wf.Gd * wf.sourceMass / ((d : ℝ) - 2)
  have hκ : 0 < κ := div_pos (mul_pos hGd wf.sourceMass_pos) hd2
  have hLeff : 0 < L / Real.sqrt κ := div_pos hL (Real.sqrt_pos.mpr hκ)
  have hV : ∀ r : ℝ, 0 < r → wf.potential r = -(κ * r ^ (2 - (d : ℝ))) := by
    intro r hr
    rw [hbridge.2.2.1 r hr]
    dsimp [κ]
    ring
  have hiff_vEff :
      (∃ r₀ : ℝ, 0 < r₀ ∧
        deriv (effectivePotential L wf.potential) r₀ = 0 ∧
        0 < deriv (deriv (effectivePotential L wf.potential)) r₀) ↔
      (∃ r₀ : ℝ, 0 < r₀ ∧
        deriv (vEff (L / Real.sqrt κ) (d : ℝ)) r₀ = 0 ∧
        0 < deriv (deriv (vEff (L / Real.sqrt κ) (d : ℝ))) r₀) := by
    constructor
    · rintro ⟨r₀, hr₀, hcrit, hpos⟩
      rw [deriv_effectivePotential_eq_scaled hκ hV hr₀] at hcrit
      rw [second_deriv_effectivePotential_eq_scaled hκ hV hr₀] at hpos
      exact ⟨r₀, hr₀, (mul_eq_zero.mp hcrit).resolve_left hκ.ne', pos_of_mul_pos_right hpos hκ.le⟩
    · rintro ⟨r₀, hr₀, hcrit, hpos⟩
      refine ⟨r₀, hr₀, ?_, ?_⟩
      · rw [deriv_effectivePotential_eq_scaled hκ hV hr₀, hcrit, mul_zero]
      · rw [second_deriv_effectivePotential_eq_scaled hκ hV hr₀]
        exact mul_pos hκ hpos
  rw [hiff_vEff, ehrenfest_circular_stable_iff hd_r hLeff]
  norm_cast

/-- Equivalent formulation tying `ledger_orbit_stable_iff` directly to
`RecordStabilityD3.boundStable`. -/
theorem ledger_orbit_stable_iff_boundStable {X Cell : Type*} {d : ℕ} (hd : 3 ≤ d)
    {s : Geometry.Region X (d + 1)} {ms : MeasurerField s}
    {reg : X → Registration.Registrar Cell}
    (hkT : ∀ x, (reg x).kT = (ms.measurer x).temperature)
    (hbal : ∀ x, registrationLedger (ms.measurer x) (reg x))
    (wf : WeakFieldLimit d s ms) {L : ℝ} (hL : 0 < L) :
    (∃ r₀ : ℝ, 0 < r₀ ∧
      deriv (effectivePotential L wf.potential) r₀ = 0 ∧
      0 < deriv (deriv (effectivePotential L wf.potential)) r₀) ↔ boundStable d :=
  ledger_orbit_stable_iff hd hkT hbal wf hL

/-- Strict-local-minimum form of `ledger_orbit_stable_iff`, composing `weak_field_bridge` with
`RecordStabilityD3.ehrenfest_strict_local_min_iff`. -/
theorem ledger_orbit_strict_local_min_iff {X Cell : Type*} {d : ℕ} (hd : 3 ≤ d)
    {s : Geometry.Region X (d + 1)} {ms : MeasurerField s}
    {reg : X → Registration.Registrar Cell}
    (hkT : ∀ x, (reg x).kT = (ms.measurer x).temperature)
    (hbal : ∀ x, registrationLedger (ms.measurer x) (reg x))
    (wf : WeakFieldLimit d s ms) {L : ℝ} (hL : 0 < L) :
    (∃ r₀ : ℝ, 0 < r₀ ∧
      deriv (effectivePotential L wf.potential) r₀ = 0 ∧
      ∀ᶠ r in 𝓝 r₀, r ≠ r₀ →
        effectivePotential L wf.potential r₀ < effectivePotential L wf.potential r) ↔ d < 4 := by
  have hbridge := weak_field_bridge hd hkT hbal wf
  have hd_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd2 : 0 < (d : ℝ) - 2 := by linarith
  have hGd : 0 < wf.Gd := wf.Gd_pos hd
  set κ : ℝ := wf.Gd * wf.sourceMass / ((d : ℝ) - 2)
  have hκ : 0 < κ := div_pos (mul_pos hGd wf.sourceMass_pos) hd2
  have hLeff : 0 < L / Real.sqrt κ := div_pos hL (Real.sqrt_pos.mpr hκ)
  have hV : ∀ r : ℝ, 0 < r → wf.potential r = -(κ * r ^ (2 - (d : ℝ))) := by
    intro r hr
    rw [hbridge.2.2.1 r hr]
    dsimp [κ]
    ring
  have hiff_vEff :
      (∃ r₀ : ℝ, 0 < r₀ ∧
        deriv (effectivePotential L wf.potential) r₀ = 0 ∧
        ∀ᶠ r in 𝓝 r₀, r ≠ r₀ →
          effectivePotential L wf.potential r₀ < effectivePotential L wf.potential r) ↔
      (∃ r₀ : ℝ, 0 < r₀ ∧
        deriv (vEff (L / Real.sqrt κ) (d : ℝ)) r₀ = 0 ∧
        ∀ᶠ r in 𝓝 r₀, r ≠ r₀ →
          vEff (L / Real.sqrt κ) (d : ℝ) r₀ < vEff (L / Real.sqrt κ) (d : ℝ) r) := by
    constructor
    · rintro ⟨r₀, hr₀, hcrit, hmin⟩
      rw [deriv_effectivePotential_eq_scaled hκ hV hr₀] at hcrit
      refine ⟨r₀, hr₀, (mul_eq_zero.mp hcrit).resolve_left hκ.ne', ?_⟩
      filter_upwards [hmin, Ioi_mem_nhds hr₀] with r hr_lt hr_pos hne
      have hlt := hr_lt hne
      rw [effectivePotential_eq_scaled_vEff hκ hV r₀ hr₀,
        effectivePotential_eq_scaled_vEff hκ hV r hr_pos] at hlt
      exact (mul_lt_mul_iff_right₀ hκ).mp hlt
    · rintro ⟨r₀, hr₀, hcrit, hmin⟩
      refine ⟨r₀, hr₀, ?_, ?_⟩
      · rw [deriv_effectivePotential_eq_scaled hκ hV hr₀, hcrit, mul_zero]
      · filter_upwards [hmin, Ioi_mem_nhds hr₀] with r hr_lt hr_pos hne
        rw [effectivePotential_eq_scaled_vEff hκ hV r₀ hr₀,
          effectivePotential_eq_scaled_vEff hκ hV r hr_pos]
        exact mul_lt_mul_of_pos_left (hr_lt hne) hκ
  rw [hiff_vEff, ehrenfest_strict_local_min_iff hd_r hLeff]
  norm_cast

/-- Unique `d = 3` corollary: among spatial dimensions `d ≥ 3` (where `radialGreen d → 0`), a
balanced-ledger circular orbit is stable if and only if `d = 3`. -/
theorem ledger_orbit_stable_unique_d3 {X Cell : Type*} {d : ℕ} (hd : 3 ≤ d)
    {s : Geometry.Region X (d + 1)} {ms : MeasurerField s}
    {reg : X → Registration.Registrar Cell}
    (hkT : ∀ x, (reg x).kT = (ms.measurer x).temperature)
    (hbal : ∀ x, registrationLedger (ms.measurer x) (reg x))
    (wf : WeakFieldLimit d s ms) {L : ℝ} (hL : 0 < L) :
    (∃ r₀ : ℝ, 0 < r₀ ∧
      deriv (effectivePotential L wf.potential) r₀ = 0 ∧
      0 < deriv (deriv (effectivePotential L wf.potential)) r₀) ↔ d = 3 := by
  rw [ledger_orbit_stable_iff hd hkT hbal wf hL]
  omega

/-! ## 4. Countermodel: constant share (area law is load-bearing) -/

/-- **Constant-share potential is linear:**
If a measurer's registered share did *not* dilute as the sphere's area `A_{d-1} r^{d-1}`, and
instead remained a positive constant `σ₀` (giving constant radial field `F₀ = A_{d-1} G_d σ₀`),
then any potential `V` with `V'(r) = F₀` on `(0, ∞)` is affine-linear: `V(r) = F₀ r + C` for a
constant `C` determined at any finite reference radius `r_ref > 0`. -/
theorem constantShare_potential_linear {A_unit Gd σ₀ : ℝ} {V : ℝ → ℝ}
    (hderiv : ∀ r : ℝ, 0 < r → HasDerivAt V (A_unit * Gd * σ₀) r)
    {r_ref : ℝ} (hr_ref : 0 < r_ref) :
    ∀ r : ℝ, 0 < r →
      V r = (A_unit * Gd * σ₀) * r + (V r_ref - (A_unit * Gd * σ₀) * r_ref) := by
  set F₀ : ℝ := A_unit * Gd * σ₀
  have hlin : ∀ r : ℝ, HasDerivAt (fun x : ℝ => F₀ * x) F₀ r := fun r => by
    simpa [mul_one] using (hasDerivAt_id r).const_mul F₀
  have hdiff : ∀ r : ℝ, 0 < r → HasDerivAt (V - fun x : ℝ => F₀ * x) 0 r := by
    intro r hr
    have hsub := (hderiv r hr).sub (hlin r)
    rwa [sub_self] at hsub
  intro r hr
  have hconst := eq_of_hasDerivAt_zero_on_Ioi hdiff hr hr_ref
  simp only [Pi.sub_apply] at hconst
  linarith

/-- **Constant-share circular orbits are always strictly stable (every dimension):**
For any constant radial field `F₀ > 0`, any potential `V` with `V'(r) = F₀` on `(0, ∞)`, and any
angular momentum `L > 0`, the effective potential `V_eff(r) = L^2 / (2 r^2) + V(r)` has a unique
positive critical radius `r₀ = (L^2 / F₀)^(1/3)` with strictly positive second derivative
`3 L^2 r₀^(-4) > 0` and strict global minimum on `(0, ∞)` — independent of spatial dimension `d`. -/
theorem constantShare_orbit_always_stable {F₀ L : ℝ} (hF₀ : 0 < F₀) (hL : 0 < L)
    {V : ℝ → ℝ} (hV : ∀ r : ℝ, 0 < r → HasDerivAt V F₀ r) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      deriv (effectivePotential L V) r₀ = 0 ∧
      0 < deriv (deriv (effectivePotential L V)) r₀ ∧
      (∀ r : ℝ, 0 < r → r ≠ r₀ →
        effectivePotential L V r₀ < effectivePotential L V r) := by
  have hVeff_deriv : ∀ r : ℝ, 0 < r →
      HasDerivAt (effectivePotential L V) (-(L ^ 2) * r ^ (-3 : ℝ) + F₀) r := by
    intro r hr
    unfold effectivePotential
    exact (hasDerivAt_centrifugal hr).add (hV r hr)
  have hVeff_second : ∀ r : ℝ, 0 < r →
      HasDerivAt (fun x : ℝ => -(L ^ 2) * x ^ (-3 : ℝ) + F₀)
        (3 * L ^ 2 * r ^ (-4 : ℝ)) r := by
    intro r hr
    have h1 : HasDerivAt (fun x : ℝ => x ^ (-3 : ℝ)) ((-3 : ℝ) * r ^ ((-3 : ℝ) - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr.ne')
    have h2 := (h1.const_mul (-(L ^ 2))).add (hasDerivAt_const r F₀)
    convert h2 using 1
    have hexp : (-3 : ℝ) - 1 = -4 := by norm_num
    rw [hexp]
    ring
  let r₀ : ℝ := (L ^ 2 / F₀) ^ ((1 : ℝ) / 3)
  have hbase : 0 < L ^ 2 / F₀ := div_pos (sq_pos_of_pos hL) hF₀
  have hr₀ : 0 < r₀ := Real.rpow_pos_of_pos hbase _
  have hr₀_cube : r₀ ^ (3 : ℝ) = L ^ 2 / F₀ := by
    dsimp [r₀]
    rw [← Real.rpow_mul hbase.le]
    norm_num
  have hLsq : L ^ 2 = F₀ * r₀ ^ (3 : ℝ) := by
    rw [hr₀_cube]
    field_simp [hF₀.ne']
  have hcrit : deriv (effectivePotential L V) r₀ = 0 := by
    rw [(hVeff_deriv r₀ hr₀).deriv, hLsq]
    have hinv : r₀ ^ (3 : ℝ) * r₀ ^ (-3 : ℝ) = 1 := by
      rw [← Real.rpow_add hr₀]
      norm_num
    calc
      -(F₀ * r₀ ^ (3 : ℝ)) * r₀ ^ (-3 : ℝ) + F₀
        = -F₀ * (r₀ ^ (3 : ℝ) * r₀ ^ (-3 : ℝ)) + F₀ := by ring
      _ = -F₀ * 1 + F₀ := by rw [hinv]
      _ = 0 := by ring
  have hsecond : deriv (deriv (effectivePotential L V)) r₀ = 3 * L ^ 2 * r₀ ^ (-4 : ℝ) := by
    have hEq : deriv (effectivePotential L V) =ᶠ[𝓝 r₀]
        fun x : ℝ => -(L ^ 2) * x ^ (-3 : ℝ) + F₀ := by
      filter_upwards [Ioi_mem_nhds hr₀] with x hx
      exact (hVeff_deriv x hx).deriv
    rw [hEq.deriv_eq, (hVeff_second r₀ hr₀).deriv]
  have hsecond_pos : 0 < deriv (deriv (effectivePotential L V)) r₀ := by
    rw [hsecond]
    have hpow : 0 < r₀ ^ (-4 : ℝ) := Real.rpow_pos_of_pos hr₀ _
    positivity
  have hderiv_sign : ∀ x : ℝ, 0 < x →
      deriv (effectivePotential L V) x = F₀ * x ^ (-3 : ℝ) * (x ^ (3 : ℝ) - r₀ ^ (3 : ℝ)) := by
    intro x hx
    rw [(hVeff_deriv x hx).deriv, hLsq]
    have hxinv : x ^ (-3 : ℝ) * x ^ (3 : ℝ) = 1 := by
      rw [← Real.rpow_add hx]
      norm_num
    calc
      -(F₀ * r₀ ^ (3 : ℝ)) * x ^ (-3 : ℝ) + F₀
        = -(F₀ * r₀ ^ (3 : ℝ)) * x ^ (-3 : ℝ) + F₀ * (x ^ (-3 : ℝ) * x ^ (3 : ℝ)) := by
            rw [hxinv, mul_one]
      _ = F₀ * x ^ (-3 : ℝ) * (x ^ (3 : ℝ) - r₀ ^ (3 : ℝ)) := by ring
  have hcont : ContinuousOn (effectivePotential L V) (Set.Ioi 0) := fun x hx =>
    (hVeff_deriv x hx).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn (effectivePotential L V) (Set.Ioc 0 r₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 r₀)
      (hcont.mono Set.Ioc_subset_Ioi_self) ?_
    intro x hx
    rw [interior_Ioc] at hx
    rw [hderiv_sign x hx.1]
    have hpowlt : x ^ (3 : ℝ) < r₀ ^ (3 : ℝ) :=
      Real.rpow_lt_rpow hx.1.le hx.2 (by norm_num : (0 : ℝ) < 3)
    exact mul_neg_of_pos_of_neg (mul_pos hF₀ (Real.rpow_pos_of_pos hx.1 _)) (sub_neg.mpr hpowlt)
  have hmono : StrictMonoOn (effectivePotential L V) (Set.Ici r₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici r₀)
      (hcont.mono fun x hx => lt_of_lt_of_le hr₀ hx) ?_
    intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := lt_trans hr₀ hx
    rw [hderiv_sign x hx0]
    have hpowlt : r₀ ^ (3 : ℝ) < x ^ (3 : ℝ) :=
      Real.rpow_lt_rpow hr₀.le hx (by norm_num : (0 : ℝ) < 3)
    exact mul_pos (mul_pos hF₀ (Real.rpow_pos_of_pos hx0 _)) (sub_pos.mpr hpowlt)
  refine ⟨r₀, hr₀, hcrit, hsecond_pos, fun r hr hne => ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hanti ⟨hr, hlt.le⟩ ⟨hr₀, le_rfl⟩ hlt
  · exact hmono (Set.mem_Ici.mpr (le_refl r₀)) (Set.mem_Ici.mpr hgt.le) hgt

/-- **Countermodel — the `1 / (A_{d-1} r^{d-1})` area law is load-bearing:**
Consider the linear potential `V_const(r) = (A_{d-1} G_d σ₀) r` produced by a constant (non-area-
diluted) share `σ₀ > 0`. In every spatial dimension `d ≥ 4` (where `¬ d < 4` and `¬ boundStable d`):
1. `V_const` has constant radial derivative `A_{d-1} G_d σ₀` and matches the 1D linear Green's
   function `RecordLocalityD3.radialGreen 1`;
2. `effectivePotential L V_const` still admits a strictly stable circular orbit (`V_eff''(r₀) > 0`
   and strict global minimum);
3. Therefore the Ehrenfest / ledger stability biconditional `stable ↔ d < 4` **fails** for every
   `d ≥ 4`. Dropping the sphere's `r^{d-1}` area dilution changes the stability verdict. -/
theorem constantShare_changes_stability_verdict {d : ℕ} (hd4 : 4 ≤ d)
    {A_unit Gd σ₀ L : ℝ} (hA : 0 < A_unit) (hGd : 0 < Gd) (hσ₀ : 0 < σ₀) (hL : 0 < L) :
    let V_const : ℝ → ℝ := fun r => (A_unit * Gd * σ₀) * r
    (∀ r : ℝ, 0 < r → HasDerivAt V_const (A_unit * Gd * σ₀) r) ∧
    (∀ r : ℝ, V_const r = (A_unit * Gd * σ₀) * radialGreen 1 r) ∧
    (∃ r₀ : ℝ, 0 < r₀ ∧
      deriv (effectivePotential L V_const) r₀ = 0 ∧
      0 < deriv (deriv (effectivePotential L V_const)) r₀ ∧
      (∀ r : ℝ, 0 < r → r ≠ r₀ →
        effectivePotential L V_const r₀ < effectivePotential L V_const r)) ∧
    ¬ ((∃ r₀ : ℝ, 0 < r₀ ∧
        deriv (effectivePotential L V_const) r₀ = 0 ∧
        0 < deriv (deriv (effectivePotential L V_const)) r₀) ↔ d < 4) := by
  intro V_const
  have hF₀ : 0 < A_unit * Gd * σ₀ := mul_pos (mul_pos hA hGd) hσ₀
  have hderiv : ∀ r : ℝ, 0 < r → HasDerivAt V_const (A_unit * Gd * σ₀) r := fun r _ => by
    simpa [V_const, mul_one] using (hasDerivAt_id r).const_mul (A_unit * Gd * σ₀)
  have hstab := constantShare_orbit_always_stable hF₀ hL hderiv
  refine ⟨hderiv, fun _ => rfl, hstab, ?_⟩
  intro hiff
  rcases hstab with ⟨r₀, hr₀, hcrit, hpos, _⟩
  have hlt : d < 4 := hiff.mp ⟨r₀, hr₀, hcrit, hpos⟩
  omega

end

end Unification.LedgerOrbit

#print axioms Unification.LedgerOrbit.recordDensityOfG_pos
#print axioms Unification.LedgerOrbit.newtonG_recordDensityOfG
#print axioms Unification.LedgerOrbit.sphereArea_pos
#print axioms Unification.LedgerOrbit.sphereArea_eq_natPow
#print axioms Unification.LedgerOrbit.sphereRecordBudget_eq
#print axioms Unification.LedgerOrbit.sphereRecordBudget_pos
#print axioms Unification.LedgerOrbit.share_law
#print axioms Unification.LedgerOrbit.measurer_on_sphere_temperature_and_budget
#print axioms Unification.LedgerOrbit.einsteinHolds_iff_all_ledgers_balance
#print axioms Unification.LedgerOrbit.newtonGd_pos
#print axioms Unification.LedgerOrbit.newtonGd_three_eq_newtonG
#print axioms Unification.LedgerOrbit.ricci00_eq_poisson_source
#print axioms Unification.LedgerOrbit.lambda_eq_zero_of_flat_vacuum
#print axioms Unification.LedgerOrbit.WeakFieldLimit.Gd_pos
#print axioms Unification.LedgerOrbit.ledgerPotentialFormula_eq_radialGreen
#print axioms Unification.LedgerOrbit.hasDerivAt_ledgerPotentialFormula
#print axioms Unification.LedgerOrbit.radial_laplace_of_share_law
#print axioms Unification.LedgerOrbit.weak_field_potential_up_to_const
#print axioms Unification.LedgerOrbit.weak_field_bridge
#print axioms Unification.LedgerOrbit.dustBall_exterior_field_from_einstein
#print axioms Unification.LedgerOrbit.effectivePotential_eq_scaled_vEff
#print axioms Unification.LedgerOrbit.deriv_effectivePotential_eq_scaled
#print axioms Unification.LedgerOrbit.second_deriv_effectivePotential_eq_scaled
#print axioms Unification.LedgerOrbit.ledger_orbit_second_deriv_at_crit
#print axioms Unification.LedgerOrbit.ledger_orbit_stable_iff
#print axioms Unification.LedgerOrbit.ledger_orbit_stable_iff_boundStable
#print axioms Unification.LedgerOrbit.ledger_orbit_strict_local_min_iff
#print axioms Unification.LedgerOrbit.ledger_orbit_stable_unique_d3
#print axioms Unification.LedgerOrbit.constantShare_potential_linear
#print axioms Unification.LedgerOrbit.constantShare_orbit_always_stable
#print axioms Unification.LedgerOrbit.constantShare_changes_stability_verdict
