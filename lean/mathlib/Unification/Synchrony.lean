import Unification.Correspondence
import Unification.InfiniteWhole
import Unification.Consciousness
import Unification.Hinge
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Synchronisation as a physical process, with a silent record channel

Referee point (b): "syncRecord is defined as the empty set ... Specify two coupled systems,
define a measure of their synchronization, and demonstrate that it changes while the chosen
record channel remains silent. Then account separately for the energy."

## What is defined
* `CoupledPair`: two systems `x, y` in a real inner-product space with conservative internal
  dynamics `A` (skew: `<Av, v> = 0`) and linear diffusive coupling `κ > 0`:
  `ẋ = Ax + κ(y − x)`, `ẏ = Ay + κ(x − y)`.
* The synchrony measure `‖x − y‖`; the mean `m = (x + y)/2`; the energy `(‖x‖² + ‖y‖²)/2`.
* `ClockedReadout`: a clocked record channel reading a monitored quantity at its tick times and
  writing a record at a tick when the quantity is at or above threshold (`levelRecords`) or has
  switched sides since the previous sample (`crossingRecords`). The record set is computed from
  the trajectory.
* `CoadvectedPair`: two Zeitlin matrix wholes advected by a common anti-Hermitian generator and
  coupled diffusively; `SelfAdvectedPair`: two Zeitlin wholes with their own stream functions,
  under a stated one-sided contraction bound.

## What is derived
* `‖x(t) − y(t)‖ = e^{−2κt} ‖x(0) − y(0)‖ → 0` while `‖m(t)‖` is constant, so a readout monitoring
  `‖m‖` (or any coupling-invariant quantity) writes no record: zero Landauer heat.
* Energy, separately: `d/dt E = −κ‖x − y‖²`, `E = ‖m‖² + ‖x − y‖²/4`, the energy dissipated up to
  `t` is `‖e(0)‖²(1 − e^{−4κt})/4`, finite, bounded by `‖e(0)‖²/4`; the dissipation rate tends to 0.
* Matrix wholes: the squared Hilbert–Schmidt error decays as `e^{−4κt}` and the Casimirs
  `tr M(t)^k` of the mean are conserved. The common unitary advects the mean and both
  deviations from it. It also transports each supplied trilinear law and its H1 witness.
-/

namespace Unification.Synchrony

open Filter Set Matrix Unification.Correspondence
open scoped Topology Matrix ComplexOrder Matrix.Norms.L2Operator

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

/-! ## Part A: two coupled systems -/

section Vector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two linearly diffusively coupled copies of a conservative system. -/
structure CoupledPair (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- Internal dynamics. -/
  A : E →L[ℝ] E
  /-- Coupling strength. -/
  κ : ℝ
  /-- Positive coupling. -/
  hκ : 0 < κ
  /-- The internal dynamics conserves energy: `<Av, v> = 0` (antisymmetric `A`; Hamiltonian /
  Euler internal dynamics). -/
  A_skew : ∀ v, inner ℝ (A v) v = 0
  /-- First system. -/
  x : ℝ → E
  /-- Second system. -/
  y : ℝ → E
  /-- Linear diffusive coupling of the first system (the Laplacian-coupling form used in
  Pecora and Carroll's master stability framework, 1998). -/
  hx : ∀ t, HasDerivAt x (A (x t) + κ • (y t - x t)) t
  /-- Linear diffusive coupling of the second system (Pecora and Carroll 1998). -/
  hy : ∀ t, HasDerivAt y (A (y t) + κ • (x t - y t)) t

namespace CoupledPair

variable (S : CoupledPair E)

/-- Synchrony error. -/
def err (t : ℝ) : E := S.x t - S.y t

/-- Mean. -/
def mean (t : ℝ) : E := (1 / 2 : ℝ) • (S.x t + S.y t)

/-- Energy. -/
def energy (t : ℝ) : ℝ := (‖S.x t‖ ^ 2 + ‖S.y t‖ ^ 2) / 2

theorem err_hasDerivAt (t : ℝ) :
    HasDerivAt S.err (S.A (S.err t) - (2 * S.κ) • S.err t) t := by
  have h : HasDerivAt S.err (S.A (S.x t) + S.κ • (S.y t - S.x t) -
      (S.A (S.y t) + S.κ • (S.x t - S.y t))) t := (S.hx t).sub (S.hy t)
  convert h using 1
  simp only [err, map_sub]
  module

theorem errSq_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s => ‖S.err s‖ ^ 2) (-(4 * S.κ) * ‖S.err t‖ ^ 2) t := by
  have h := (S.err_hasDerivAt t).norm_sq
  convert h using 1
  have hA : inner ℝ (S.err t) (S.A (S.err t)) = 0 := by rw [real_inner_comm]; exact S.A_skew _
  rw [inner_sub_right, hA, real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- `‖x(t) − y(t)‖² = e^{−4κt} ‖x(0) − y(0)‖²`. -/
theorem errSq_eq (t : ℝ) : ‖S.err t‖ ^ 2 = Real.exp (-(4 * S.κ) * t) * ‖S.err 0‖ ^ 2 := by
  have hg : ∀ s, HasDerivAt (fun s => Real.exp ((4 * S.κ) * s) * ‖S.err s‖ ^ 2) 0 s := by
    intro s
    have h1 : HasDerivAt (fun s => Real.exp ((4 * S.κ) * s))
        (Real.exp ((4 * S.κ) * s) * (4 * S.κ)) s := by
      have := ((hasDerivAt_id s).const_mul (4 * S.κ)).exp
      simpa using this
    convert h1.mul (S.errSq_hasDerivAt s) using 1
    ring
  have h := const_of_hasDerivAt_zero hg t 0
  simp only [mul_zero, Real.exp_zero, one_mul] at h
  calc ‖S.err t‖ ^ 2
      = Real.exp (-(4 * S.κ) * t) * (Real.exp ((4 * S.κ) * t) * ‖S.err t‖ ^ 2) := by
        rw [← mul_assoc, ← Real.exp_add, show -(4 * S.κ) * t + 4 * S.κ * t = 0 by ring,
          Real.exp_zero, one_mul]
    _ = _ := by rw [h]

/-- (O3) Exact exponential synchronisation: `‖x(t) − y(t)‖ = e^{−2κt} ‖x(0) − y(0)‖`. -/
theorem err_norm_eq (t : ℝ) : ‖S.err t‖ = Real.exp (-(2 * S.κ) * t) * ‖S.err 0‖ := by
  have h := S.errSq_eq t
  have hexp : Real.exp (-(4 * S.κ) * t) = Real.exp (-(2 * S.κ) * t) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  rw [hexp, ← mul_pow] at h
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h

theorem exp_neg_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => Real.exp (-c * t)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))

/-- (O3) The synchrony error tends to zero. -/
theorem err_tendsto : Tendsto (fun t => ‖S.err t‖) atTop (𝓝 0) := by
  have h := (exp_neg_tendsto (by linarith [S.hκ] : 0 < 2 * S.κ)).mul_const ‖S.err 0‖
  rw [zero_mul] at h
  exact h.congr fun t => (S.err_norm_eq t).symm

/-- (O3) The synchrony measure changes: it is strictly decreasing unless already synchronised. -/
theorem err_strictAnti (h0 : S.err 0 ≠ 0) : StrictAnti fun t => ‖S.err t‖ := by
  intro a b hab
  dsimp only
  rw [S.err_norm_eq a, S.err_norm_eq b]
  have hpos : 0 < ‖S.err 0‖ := norm_pos_iff.mpr h0
  apply mul_lt_mul_of_pos_right _ hpos
  apply Real.exp_lt_exp.mpr
  nlinarith [S.hκ]

theorem mean_hasDerivAt (t : ℝ) : HasDerivAt S.mean (S.A (S.mean t)) t := by
  have h : HasDerivAt S.mean ((1 / 2 : ℝ) • (S.A (S.x t) + S.κ • (S.y t - S.x t) +
      (S.A (S.y t) + S.κ • (S.x t - S.y t)))) t := ((S.hx t).add (S.hy t)).const_smul (1 / 2 : ℝ)
  convert h using 1
  simp only [mean, map_smul, map_add]
  module

/-- The norm of the mean is conserved by the coupling. -/
theorem meanNorm_const (s t : ℝ) : ‖S.mean s‖ = ‖S.mean t‖ := by
  have hz : ∀ r, HasDerivAt (fun r => ‖S.mean r‖ ^ 2) 0 r := by
    intro r
    have h := (S.mean_hasDerivAt r).norm_sq
    convert h using 1
    rw [real_inner_comm, S.A_skew, mul_zero]
  have h := const_of_hasDerivAt_zero hz s t
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-- Energy identity `E = ‖m‖² + ‖x − y‖²/4` (parallelogram law). -/
theorem energy_eq (t : ℝ) : S.energy t = ‖S.mean t‖ ^ 2 + ‖S.err t‖ ^ 2 / 4 := by
  have hp := parallelogram_law_with_norm ℝ (S.x t) (S.y t)
  have hm : ‖S.mean t‖ = (1 / 2) * ‖S.x t + S.y t‖ := by
    rw [mean, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  rw [energy, hm, err]
  nlinarith [hp]

/-- (O3, energy) `dE/dt = −κ‖x − y‖²`. -/
theorem energy_hasDerivAt (t : ℝ) :
    HasDerivAt S.energy (-S.κ * ‖S.err t‖ ^ 2) t := by
  have hfun : S.energy = fun s => ‖S.mean 0‖ ^ 2 + ‖S.err s‖ ^ 2 / 4 :=
    funext fun s => by rw [S.energy_eq, S.meanNorm_const s 0]
  rw [hfun]
  convert ((S.errSq_hasDerivAt t).div_const 4).const_add (‖S.mean 0‖ ^ 2) using 1
  ring

/-- (O3, energy) Energy dissipated by the coupling up to time `t`. -/
theorem energy_dissipated (t : ℝ) :
    S.energy 0 - S.energy t = ‖S.err 0‖ ^ 2 / 4 * (1 - Real.exp (-(4 * S.κ) * t)) := by
  rw [S.energy_eq, S.energy_eq, S.meanNorm_const t 0, S.errSq_eq t]
  ring

/-- (O3, energy) The dissipated energy is finite: at most `‖x(0) − y(0)‖²/4` for `t ≥ 0`, and it
tends to that value; the dissipation rate `κ‖x − y‖²` tends to zero. -/
theorem energy_account :
    (∀ t, 0 ≤ t → S.energy 0 - S.energy t ≤ ‖S.err 0‖ ^ 2 / 4) ∧
    Tendsto (fun t => S.energy 0 - S.energy t) atTop (𝓝 (‖S.err 0‖ ^ 2 / 4)) ∧
    Tendsto (fun t => S.κ * ‖S.err t‖ ^ 2) atTop (𝓝 0) := by
  refine ⟨fun t _ => ?_, ?_, ?_⟩
  · rw [S.energy_dissipated]
    have : 0 < Real.exp (-(4 * S.κ) * t) := Real.exp_pos _
    have h2 : 0 ≤ ‖S.err 0‖ ^ 2 / 4 := by positivity
    nlinarith
  · simp only [S.energy_dissipated]
    have h := ((exp_neg_tendsto (by linarith [S.hκ] : 0 < 4 * S.κ)).const_sub 1).const_mul
      (‖S.err 0‖ ^ 2 / 4)
    simpa using h
  · have h := (S.err_tendsto.pow 2).const_mul S.κ
    simpa using h

end CoupledPair

/-! ## Part B: a clocked record channel -/

/-- A clocked readout of a monitored quantity, with a threshold and a finite set of tick times. -/
structure ClockedReadout (α : Type*) where
  /-- The monitored quantity. -/
  monitor : α → ℝ
  /-- The threshold. -/
  threshold : ℝ
  /-- The clock's tick times. -/
  ticks : Finset ℝ

namespace ClockedReadout

variable {α : Type*} (R : ClockedReadout α)

open Classical in
/-- Level-triggered records: ticks at which the monitored quantity is at or above threshold. -/
def levelRecords (traj : ℝ → α) : Finset ℝ :=
  R.ticks.filter fun τ => R.threshold ≤ R.monitor (traj τ)

open Classical in
/-- Crossing-triggered records compare ticks after zero with their most recent sample,
including the initial sample at zero. -/
def crossingRecords (traj : ℝ → α) : Finset ℝ :=
  R.ticks.filter fun τ =>
    ∃ σ ∈ insert 0 R.ticks, 0 ≤ σ ∧ σ < τ ∧
      (∀ q ∈ R.ticks, q < τ → q ≤ σ) ∧
      (R.threshold ≤ R.monitor (traj τ)) ≠ (R.threshold ≤ R.monitor (traj σ))

/-- A quantity invariant along the trajectory never triggers a crossing record. -/
theorem crossingRecords_eq_empty {traj : ℝ → α}
    (hinv : ∀ τ, R.monitor (traj τ) = R.monitor (traj 0)) : R.crossingRecords traj = ∅ := by
  classical
  unfold crossingRecords
  rw [Finset.filter_eq_empty_iff]
  rintro τ _ ⟨σ, _, _, _, _, hcross⟩
  exact hcross (by rw [hinv τ, hinv σ])

/-- An invariant quantity below threshold never triggers a level record. -/
theorem levelRecords_eq_empty {traj : ℝ → α}
    (hinv : ∀ τ, R.monitor (traj τ) = R.monitor (traj 0))
    (hbelow : R.monitor (traj 0) < R.threshold) : R.levelRecords traj = ∅ := by
  classical
  unfold levelRecords
  rw [Finset.filter_eq_empty_iff]
  intro τ _
  rw [hinv τ]
  exact not_le.mpr hbelow

end ClockedReadout

namespace CoupledPair

variable (S : CoupledPair E)

/-- The joint trajectory. -/
def traj (t : ℝ) : E × E := (S.x t, S.y t)

/-- The monitored quantity `‖(x + y)/2‖`. -/
def meanMonitor (p : E × E) : ℝ := ‖(1 / 2 : ℝ) • (p.1 + p.2)‖

theorem meanMonitor_invariant (τ : ℝ) :
    meanMonitor (S.traj τ) = meanMonitor (S.traj 0) :=
  S.meanNorm_const τ 0

/-- The monitored scalar `‖m(t)‖` has metric speed zero at every time: a code-forming layer
(`Consciousness.CodeLayer`) driven by it writes no record on any interval. -/
theorem codeLayer_silent (L : Unification.Consciousness.CodeLayer) {a b : ℝ} (hab : a ≤ b) :
    (∀ τ, Unification.Consciousness.HasMetricSpeed (fun r => ‖S.mean r‖) 0 τ) ∧
    L.recordsWritten (fun _ => 0) a b = 0 := by
  have hspeed : ∀ τ, Unification.Consciousness.HasMetricSpeed
      (fun r => ‖S.mean r‖) ((fun _ : ℝ => (0 : ℝ)) τ) τ := fun τ =>
    Unification.Consciousness.hasMetricSpeed_zero_of_eventuallyEq
      (Filter.Eventually.of_forall fun r => S.meanNorm_const r τ)
  exact ⟨hspeed, (Unification.Consciousness.static_trajectory_no_consciousness_no_record L hab
    hspeed (fun τ _ => S.meanNorm_const τ a)).2.2.2⟩

/-- **(O3, vector form) `pair_synchronises_without_records`.** For two diffusively coupled
conservative systems and a clocked readout of `‖(x + y)/2‖` with the mean below threshold:
the synchrony error decays exactly as `e^{−2κt}` and tends to `0` (strictly decreasing unless
already synchronised); the readout writes no level record and no crossing record; under any
Landauer registrar the registration heat is `0`; the energy is dissipated at rate `κ‖x − y‖²`,
with total at most `‖x(0) − y(0)‖²/4`. -/
theorem pair_synchronises_without_records (R : ClockedReadout (E × E))
    (hR : R.monitor = meanMonitor) (hbelow : ‖S.mean 0‖ < R.threshold)
    (reg : Unification.Registration.Registrar ℝ) :
    (∀ t, ‖S.err t‖ = Real.exp (-(2 * S.κ) * t) * ‖S.err 0‖) ∧
    Tendsto (fun t => ‖S.err t‖) atTop (𝓝 0) ∧
    (S.err 0 ≠ 0 → StrictAnti fun t => ‖S.err t‖) ∧
    R.levelRecords S.traj = ∅ ∧ R.crossingRecords S.traj = ∅ ∧
    reg.recordHeat (R.levelRecords S.traj) = 0 ∧
    reg.recordHeat (R.crossingRecords S.traj) = 0 ∧
    (∀ t, HasDerivAt S.energy (-S.κ * ‖S.err t‖ ^ 2) t) ∧
    (∀ t, 0 ≤ t → S.energy 0 - S.energy t ≤ ‖S.err 0‖ ^ 2 / 4) := by
  have hinv : ∀ τ, R.monitor (S.traj τ) = R.monitor (S.traj 0) := fun τ => by
    rw [hR]; exact S.meanMonitor_invariant τ
  have hb : R.monitor (S.traj 0) < R.threshold := by rw [hR]; exact hbelow
  have hL := R.levelRecords_eq_empty hinv hb
  have hC := R.crossingRecords_eq_empty hinv
  refine ⟨S.err_norm_eq, S.err_tendsto, S.err_strictAnti, hL, hC, ?_, ?_, S.energy_hasDerivAt,
    S.energy_account.1⟩
  · rw [hL]; exact reg.recordHeat_empty
  · rw [hC]; exact reg.recordHeat_empty

end CoupledPair

/-- A concrete nonstationary example: with no internal drift and unit coupling, the
states start at `1` and `−1`. The synchrony error strictly falls, every sampled mean
stays below threshold, and registration heat is zero for any clock schedule. -/
theorem exists_silent_synchronising_pair (ticks : Finset ℝ)
    (reg : Unification.Registration.Registrar ℝ) :
    ∃ S : CoupledPair ℝ,
      S.x 0 = 1 ∧ S.y 0 = -1 ∧ StrictAnti (fun t => ‖S.err t‖) ∧
      let R : ClockedReadout (ℝ × ℝ) := ⟨CoupledPair.meanMonitor, 1, ticks⟩
      R.crossingRecords S.traj = ∅ ∧ reg.recordHeat (R.crossingRecords S.traj) = 0 := by
  let x (t : ℝ) := Real.exp (-2 * t)
  have hx (t : ℝ) : HasDerivAt x (x t * -2) t := by
    simpa [x] using ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
  let S : CoupledPair ℝ :=
    { A := 0
      κ := 1
      hκ := one_pos
      A_skew := by simp
      x := x
      y := -x
      hx := fun t => by
        convert hx t using 1
        simp
        ring
      hy := fun t => by
        convert (hx t).neg using 1
        simp
        ring }
  let R : ClockedReadout (ℝ × ℝ) := ⟨CoupledPair.meanMonitor, 1, ticks⟩
  have hbelow : ‖S.mean 0‖ < R.threshold := by simp [S, R, CoupledPair.mean]
  have hw := S.pair_synchronises_without_records R rfl hbelow reg
  refine ⟨S, by simp [S, x], by simp [S, x], S.err_strictAnti ?_, hw.2.2.2.2.1, hw.2.2.2.2.2.2.1⟩
  simp [S, CoupledPair.err, x]

end Vector

/-! ## Part C: two matrix wholes -/

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ

/-- The bracket term `[B, E]` is Hilbert–Schmidt orthogonal to every `E` when `B` is
anti-Hermitian. -/
theorem re_trace_bracket_zero {B : M} (hB : Bᴴ = -B) (X : M) :
    (Xᴴ * (B * X - X * B)).trace.re = 0 := by
  set z := (Xᴴ * (B * X - X * B)).trace
  have hm : (Xᴴ * (B * X - X * B))ᴴ = -(Xᴴ * (B * X - X * B)) + (B * (Xᴴ * X) - (Xᴴ * X) * B) := by
    rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hB,
      conjTranspose_conjTranspose]
    noncomm_ring
  have hs : star z = -z := by
    rw [← trace_conjTranspose, hm, trace_add, trace_neg, trace_sub, Matrix.trace_mul_comm B,
      sub_self, add_zero]
  have hre := congrArg Complex.re hs
  rw [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
  linarith

/-- Derivative of the enstrophy (Hilbert–Schmidt square) of a matrix trajectory. -/
theorem enstrophy_hasDerivAt {X : ℝ → M} {X' : M} {t : ℝ} (h : HasDerivAt X X' t) :
    HasDerivAt (fun s => enstrophy (X s)) (2 * ((X t)ᴴ * X').trace.re) t := by
  have hp := (hasDerivAt_conjTranspose h).mul h
  have h' : HasDerivAt (fun s => enstrophy (X s)) ((X'ᴴ * X t + (X t)ᴴ * X').trace.re) t :=
    (Complex.reCLM.comp (traceCLM (ι := ι))).hasFDerivAt.comp_hasDerivAt t hp
  convert h' using 1
  have hc : (X'ᴴ * X t).trace = star ((X t)ᴴ * X').trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [trace_add, Complex.add_re, hc, Complex.star_def, Complex.conj_re]
  ring

theorem enstrophy_nonneg (X : M) : 0 ≤ enstrophy X := re_trace_gram_nonneg X

/-- Two Zeitlin wholes advected by a common anti-Hermitian generator `B(t)` (the same stream) and
coupled diffusively. -/
structure CoadvectedPair (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The common stream generator. -/
  B : ℝ → Matrix ι ι ℂ
  /-- It is anti-Hermitian (Zeitlin 1991). -/
  B_skew : ∀ t, (B t)ᴴ = -B t
  /-- Coupling strength. -/
  κ : ℝ
  /-- Positive coupling. -/
  hκ : 0 < κ
  /-- First whole. -/
  W₁ : ℝ → Matrix ι ι ℂ
  /-- Second whole. -/
  W₂ : ℝ → Matrix ι ι ℂ
  /-- Equation of the first whole (Zeitlin 1991 common-stream transport plus diffusive coupling). -/
  h₁ : ∀ t, HasDerivAt W₁ (B t * W₁ t - W₁ t * B t + κ • (W₂ t - W₁ t)) t
  /-- Equation of the second whole (Zeitlin 1991 common-stream transport plus diffusive coupling). -/
  h₂ : ∀ t, HasDerivAt W₂ (B t * W₂ t - W₂ t * B t + κ • (W₁ t - W₂ t)) t

namespace CoadvectedPair

variable (S : CoadvectedPair ι)

/-- Matrix synchrony error. -/
def err (t : ℝ) : M := S.W₁ t - S.W₂ t

/-- Mean whole. -/
def mean (t : ℝ) : M := (1 / 2 : ℝ) • (S.W₁ t + S.W₂ t)

theorem err_hasDerivAt (t : ℝ) :
    HasDerivAt S.err (S.B t * S.err t - S.err t * S.B t - (2 * S.κ) • S.err t) t := by
  have h : HasDerivAt S.err (S.B t * S.W₁ t - S.W₁ t * S.B t + S.κ • (S.W₂ t - S.W₁ t) -
      (S.B t * S.W₂ t - S.W₂ t * S.B t + S.κ • (S.W₁ t - S.W₂ t))) t := (S.h₁ t).sub (S.h₂ t)
  convert h using 1
  simp only [err, mul_sub, sub_mul]
  module

theorem errEnstrophy_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s => enstrophy (S.err s)) (-(4 * S.κ) * enstrophy (S.err t)) t := by
  convert enstrophy_hasDerivAt (S.err_hasDerivAt t) using 1
  rw [mul_sub, trace_sub, Complex.sub_re, re_trace_bracket_zero (S.B_skew t), mul_smul_comm,
    trace_smul, Complex.real_smul, Complex.re_ofReal_mul, enstrophy]
  ring

/-- (O3, matrix) The Hilbert–Schmidt synchrony error decays as `e^{−4κt}`. -/
theorem errEnstrophy_eq (t : ℝ) :
    enstrophy (S.err t) = Real.exp (-(4 * S.κ) * t) * enstrophy (S.err 0) := by
  have hg : ∀ s, HasDerivAt (fun s => Real.exp ((4 * S.κ) * s) * enstrophy (S.err s)) 0 s := by
    intro s
    have h1 : HasDerivAt (fun s => Real.exp ((4 * S.κ) * s))
        (Real.exp ((4 * S.κ) * s) * (4 * S.κ)) s := by
      have := ((hasDerivAt_id s).const_mul (4 * S.κ)).exp
      simpa using this
    convert h1.mul (S.errEnstrophy_hasDerivAt s) using 1
    ring
  have h := const_of_hasDerivAt_zero hg t 0
  simp only [mul_zero, Real.exp_zero, one_mul] at h
  calc enstrophy (S.err t)
      = Real.exp (-(4 * S.κ) * t) * (Real.exp ((4 * S.κ) * t) * enstrophy (S.err t)) := by
        rw [← mul_assoc, ← Real.exp_add, show -(4 * S.κ) * t + 4 * S.κ * t = 0 by ring,
          Real.exp_zero, one_mul]
    _ = _ := by rw [h]

theorem errEnstrophy_tendsto : Tendsto (fun t => enstrophy (S.err t)) atTop (𝓝 0) := by
  have h := (CoupledPair.exp_neg_tendsto (by linarith [S.hκ] : 0 < 4 * S.κ)).mul_const
    (enstrophy (S.err 0))
  rw [zero_mul] at h
  exact h.congr fun t => (S.errEnstrophy_eq t).symm

theorem mean_hasDerivAt (t : ℝ) :
    HasDerivAt S.mean (S.B t * S.mean t - S.mean t * S.B t) t := by
  have h : HasDerivAt S.mean ((1 / 2 : ℝ) •
      (S.B t * S.W₁ t - S.W₁ t * S.B t + S.κ • (S.W₂ t - S.W₁ t) +
        (S.B t * S.W₂ t - S.W₂ t * S.B t + S.κ • (S.W₁ t - S.W₂ t)))) t :=
    ((S.h₁ t).add (S.h₂ t)).const_smul (1 / 2 : ℝ)
  convert h using 1
  simp only [mean, mul_smul_comm, smul_mul_assoc, mul_add, add_mul]
  module

/-- (O3, matrix) The joint Casimirs `tr M(t)^k` of the mean are conserved. -/
theorem mean_casimir (k : ℕ) (s t : ℝ) : (S.mean s ^ k).trace = (S.mean t ^ k).trace :=
  Unification.Quantum.lax_trace_powers S.mean_hasDerivAt k s t

/-- The mean is carried by the common transport. -/
theorem mean_transport {U : ℝ → M} (hU : ∀ t, HasDerivAt U (S.B t * U t) t) (h0 : U 0 = 1)
    (t : ℝ) : S.mean t = U t * S.mean 0 * (U t)ᴴ :=
  lax_transport convex_univ (fun r _ => S.B_skew r) (fun r _ => (hU r).hasDerivWithinAt) h0
    (fun r _ => (S.mean_hasDerivAt r).hasDerivWithinAt) (mem_univ _) (mem_univ t)

/-- The same unitary advects the error after the scalar diffusive decay is removed. -/
theorem err_transport {U : ℝ → M} (hU : ∀ t, HasDerivAt U (S.B t * U t) t) (h0 : U 0 = 1)
    (t : ℝ) : S.err t = Real.exp (-(2 * S.κ) * t) • (U t * S.err 0 * (U t)ᴴ) := by
  let X (r : ℝ) := Real.exp (2 * S.κ * r) • S.err r
  have hX (r : ℝ) : HasDerivAt X (S.B r * X r - X r * S.B r) r := by
    have he : HasDerivAt (fun q => Real.exp (2 * S.κ * q))
        (Real.exp (2 * S.κ * r) * (2 * S.κ)) r := by
      simpa using ((hasDerivAt_id r).const_mul (2 * S.κ)).exp
    have h := he.smul (S.err_hasDerivAt r)
    convert h using 1
    simp only [X, mul_smul_comm, smul_mul_assoc]
    module
  have h := lax_transport convex_univ (fun r _ => S.B_skew r)
    (fun r _ => (hU r).hasDerivWithinAt) h0 (fun r _ => (hX r).hasDerivWithinAt)
    (mem_univ _) (mem_univ t)
  have hscale : Real.exp (-(2 * S.κ) * t) * Real.exp (2 * S.κ * t) = 1 := by
    rw [← Real.exp_add, show -(2 * S.κ) * t + 2 * S.κ * t = 0 by ring, Real.exp_zero]
  simpa only [X, mul_zero, Real.exp_zero, smul_smul, hscale, one_smul] using
    congrArg (fun A : M => Real.exp (-(2 * S.κ) * t) • A) h

/-- A clocked comparison of the second mean Casimir stays silent during coupling.
The heat here is the registrar's charge for the resulting record set. -/
theorem casimir_readout_silent (R : ClockedReadout M)
    (hR : R.monitor = fun A => (A ^ 2).trace.re) (reg : Unification.Registration.Registrar ℝ) :
    R.crossingRecords S.mean = ∅ ∧ reg.recordHeat (R.crossingRecords S.mean) = 0 := by
  have hempty := R.crossingRecords_eq_empty (traj := S.mean) fun t => by
    rw [hR]
    exact congrArg Complex.re (S.mean_casimir 2 t 0)
  exact ⟨hempty, by rw [hempty, reg.recordHeat_empty]⟩

end CoadvectedPair

/-- Two self-advected Zeitlin wholes (each with its own stream `P(Wᵢ)`), coupled diffusively. -/
structure SelfAdvectedPair (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Stream-function map. -/
  P : Matrix ι ι ℂ → Matrix ι ι ℂ
  /-- Coupling strength. -/
  κ : ℝ
  /-- First whole. -/
  W₁ : ℝ → Matrix ι ι ℂ
  /-- Second whole. -/
  W₂ : ℝ → Matrix ι ι ℂ
  /-- Equation of the first whole (Zeitlin 1991 plus diffusive coupling). -/
  h₁ : ∀ t, HasDerivAt W₁ (P (W₁ t) * W₁ t - W₁ t * P (W₁ t) + κ • (W₂ t - W₁ t)) t
  /-- Equation of the second whole. -/
  h₂ : ∀ t, HasDerivAt W₂ (P (W₂ t) * W₂ t - W₂ t * P (W₂ t) + κ • (W₁ t - W₂ t)) t
  /-- One-sided Lipschitz constant of the internal dynamics along the trajectory. -/
  K : ℝ
  /-- One-sided Lipschitz bound on the internal vector field along both trajectories. -/
  contraction : ∀ t, ((W₁ t - W₂ t)ᴴ *
    ((P (W₁ t) * W₁ t - W₁ t * P (W₁ t)) - (P (W₂ t) * W₂ t - W₂ t * P (W₂ t)))).trace.re
      ≤ K * enstrophy (W₁ t - W₂ t)
  /-- The coupling beats the internal divergence. -/
  hK : K < 2 * κ

namespace SelfAdvectedPair

variable (S : SelfAdvectedPair ι)

/-- Matrix synchrony error. -/
def err (t : ℝ) : M := S.W₁ t - S.W₂ t

/-- (O3, self-advected) `enstrophy(e(t)) ≤ e^{−2(2κ−K)t} enstrophy(e(0))` for `t ≥ 0`. -/
theorem errEnstrophy_le {t : ℝ} (ht : 0 ≤ t) :
    enstrophy (S.err t) ≤ Real.exp (-(2 * (2 * S.κ - S.K)) * t) * enstrophy (S.err 0) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 * (2 * S.κ - S.K) := ⟨_, rfl⟩
  set Fd : ℝ → M := fun s => (S.P (S.W₁ s) * S.W₁ s - S.W₁ s * S.P (S.W₁ s)) -
    (S.P (S.W₂ s) * S.W₂ s - S.W₂ s * S.P (S.W₂ s)) with hFd
  have herr : ∀ s, HasDerivAt S.err (Fd s - (2 * S.κ) • S.err s) s := by
    intro s
    have h : HasDerivAt S.err
        (S.P (S.W₁ s) * S.W₁ s - S.W₁ s * S.P (S.W₁ s) + S.κ • (S.W₂ s - S.W₁ s) -
          (S.P (S.W₂ s) * S.W₂ s - S.W₂ s * S.P (S.W₂ s) + S.κ • (S.W₁ s - S.W₂ s))) s :=
      (S.h₁ s).sub (S.h₂ s)
    convert h using 1
    rw [show S.err s = S.W₁ s - S.W₂ s from rfl, hFd]
    module
  have hg : ∀ s, HasDerivAt (fun s => Real.exp (c * s) * enstrophy (S.err s))
      (Real.exp (c * s) * c * enstrophy (S.err s) +
        Real.exp (c * s) * (2 * ((S.err s)ᴴ * (Fd s - (2 * S.κ) • S.err s)).trace.re)) s := by
    intro s
    have h1 : HasDerivAt (fun s => Real.exp (c * s)) (Real.exp (c * s) * c) s := by
      have := ((hasDerivAt_id s).const_mul c).exp
      simpa using this
    exact h1.mul (enstrophy_hasDerivAt (herr s))
  have hanti : Antitone fun s => Real.exp (c * s) * enstrophy (S.err s) := by
    refine antitone_of_hasDerivAt_nonpos hg fun s => ?_
    have hb : ((S.err s)ᴴ * Fd s).trace.re ≤ S.K * enstrophy (S.err s) := S.contraction s
    have hexp : ((S.err s)ᴴ * (Fd s - (2 * S.κ) • S.err s)).trace.re =
        ((S.err s)ᴴ * Fd s).trace.re - 2 * S.κ * enstrophy (S.err s) := by
      rw [mul_sub, trace_sub, Complex.sub_re, mul_smul_comm, trace_smul, Complex.real_smul,
        Complex.re_ofReal_mul, enstrophy]
    have he : 0 < Real.exp (c * s) := Real.exp_pos _
    have key : Real.exp (c * s) * c * enstrophy (S.err s) +
        Real.exp (c * s) * (2 * ((S.err s)ᴴ * (Fd s - (2 * S.κ) • S.err s)).trace.re) =
        Real.exp (c * s) * (2 * (((S.err s)ᴴ * Fd s).trace.re - S.K * enstrophy (S.err s))) := by
      rw [hexp, hc]; ring
    rw [Pi.zero_apply, key]
    exact mul_nonpos_of_nonneg_of_nonpos he.le (by linarith)
  have h := hanti ht
  simp only [mul_zero, Real.exp_zero, one_mul] at h
  have hfinal : enstrophy (S.err t) ≤ Real.exp (-c * t) * enstrophy (S.err 0) :=
    calc enstrophy (S.err t)
        = Real.exp (-c * t) * (Real.exp (c * t) * enstrophy (S.err t)) := by
          rw [← mul_assoc, ← Real.exp_add, show -c * t + c * t = 0 by ring, Real.exp_zero,
            one_mul]
      _ ≤ Real.exp (-c * t) * enstrophy (S.err 0) :=
          mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  subst hc
  exact hfinal

/-- (O3, self-advected) The synchrony error tends to zero. -/
theorem errEnstrophy_tendsto : Tendsto (fun t => enstrophy (S.err t)) atTop (𝓝 0) := by
  have hc : 0 < 2 * (2 * S.κ - S.K) := by linarith [S.hK]
  have h := (CoupledPair.exp_neg_tendsto hc).mul_const (enstrophy (S.err 0))
  rw [zero_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact Filter.Eventually.of_forall fun t => enstrophy_nonneg _
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact S.errEnstrophy_le ht

end SelfAdvectedPair

/-! ## Part D: the triangle obstruction persists along the flow -/

/-- The real bracket form `Re tr(Cᴴ (AB − BA))`, the structure constants of `u(n)` paired with the
Hilbert–Schmidt form. -/
def bracketForm (A B C : M) : ℝ := (Cᴴ * (A * B - B * A)).trace.re

/-- `C ↦ Re tr(Cᴴ X)` as a real-linear functional. -/
def hsFunctional (X : M) : M →ₗ[ℝ] ℝ where
  toFun C := (Cᴴ * X).trace.re
  map_add' C D := by simp [conjTranspose_add, add_mul, trace_add]
  map_smul' r C := by
    simp [conjTranspose_smul, trace_smul, Complex.real_smul]

/-- The bracket law of a Zeitlin whole as a `TrilinearLaw`. -/
def bracketLaw : Unification.InfiniteWhole.TrilinearLaw M M M :=
  LinearMap.mk₂ ℝ (fun A B => hsFunctional (A * B - B * A))
    (fun A₁ A₂ B => by
      ext C; simp [hsFunctional, add_mul, mul_add, mul_sub, trace_add, trace_sub]; ring)
    (fun r A B => by
      ext C; simp [hsFunctional, mul_sub, trace_sub, trace_smul, Complex.real_smul])
    (fun A B₁ B₂ => by
      ext C; simp [hsFunctional, add_mul, mul_add, mul_sub, trace_add, trace_sub]; ring)
    (fun r A B => by
      ext C; simp [hsFunctional, mul_sub, trace_sub, trace_smul, Complex.real_smul])

theorem bracketLaw_apply (A B C : M) : bracketLaw A B C = bracketForm A B C := rfl

/-- Conjugation by a unitary as a real-linear equivalence. -/
def conjEquiv (U : M) (hU : Uᴴ * U = 1) : M ≃ₗ[ℝ] M where
  toFun X := U * X * Uᴴ
  invFun X := Uᴴ * X * U
  map_add' X Y := by simp [mul_add, add_mul]
  map_smul' r X := by
    change U * (r • X) * Uᴴ = r • (U * X * Uᴴ)
    rw [mul_smul_comm, smul_mul_assoc]
  left_inv X := by
    simp only
    rw [show Uᴴ * (U * X * Uᴴ) * U = (Uᴴ * U) * X * (Uᴴ * U) by simp only [mul_assoc], hU,
      one_mul, mul_one]
  right_inv X := by
    have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
    simp only
    rw [show U * (Uᴴ * X * U) * Uᴴ = (U * Uᴴ) * X * (U * Uᴴ) by simp only [mul_assoc], hU',
      one_mul, mul_one]

/-- **Law invariance.** Unitary conjugation is a synchronisation of the bracket law with itself. -/
def adSync (U : M) (hU : Uᴴ * U = 1) :
    Unification.InfiniteWhole.TrilinearSync (bracketLaw (ι := ι)) (bracketLaw (ι := ι)) where
  e₁ := conjEquiv U hU
  e₂ := conjEquiv U hU
  e₃ := conjEquiv U hU
  map_law A B C := by
    simp only [bracketLaw_apply, bracketForm, conjEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk]
    have hcomm : (U * C * Uᴴ)ᴴ * ((U * A * Uᴴ) * (U * B * Uᴴ) - (U * B * Uᴴ) * (U * A * Uᴴ)) =
        U * (Cᴴ * (A * B - B * A)) * Uᴴ := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [mul_sub, sub_mul, mul_assoc]
      rw [← mul_assoc Uᴴ U, hU, one_mul, ← mul_assoc Uᴴ U, hU, one_mul, ← mul_assoc Uᴴ U, hU,
        one_mul, ← mul_assoc Uᴴ U, hU, one_mul]
    rw [hcomm, trace_conj hU]

/-- Advect a trilinear law by using the common flow's inverse transport on its arguments. -/
def advectedLaw (e : M ≃ₗ[ℝ] M) (L : Unification.InfiniteWhole.TrilinearLaw M M M) :
    Unification.InfiniteWhole.TrilinearLaw M M M :=
  Unification.InfiniteWhole.pullbackLaw e.symm.toLinearMap e.symm.toLinearMap
    e.symm.toLinearMap L

/-- Transport of all three legs supplies the law isomorphism used for H1. -/
def advectedLawSync (e : M ≃ₗ[ℝ] M) (L : Unification.InfiniteWhole.TrilinearLaw M M M) :
    Unification.InfiniteWhole.TrilinearSync L (advectedLaw e L) where
  e₁ := e
  e₂ := e
  e₃ := e
  map_law A B C := by simp [advectedLaw]

/-- For the Zeitlin bracket itself, unitary advection preserves the law as a tensor. -/
theorem advected_bracketLaw_eq (U : M) (hu : Uᴴ * U = 1) :
    advectedLaw (conjEquiv U hu) bracketLaw = bracketLaw := by
  let e := conjEquiv U hu
  ext A B C
  change bracketLaw (e.symm A) (e.symm B) (e.symm C) = bracketLaw A B C
  have h := (adSync U hu).map_law (e.symm A) (e.symm B) (e.symm C)
  change bracketLaw (e (e.symm A)) (e (e.symm B)) (e (e.symm C)) = _ at h
  simpa only [LinearEquiv.apply_symm_apply] using h.symm

/-- The central H1 witness supplies the synchrony hypothesis once the flow's response
slices are realized as a linear restriction of the chosen matrix law. -/
theorem separatingWitness_of_hinge {Cell : Type*} {flow : Unification.Hinge.Flow Cell}
    (h1 : Unification.Hinge.H1 flow) {L : Unification.InfiniteWhole.TrilinearLaw M M M}
    (hres : Unification.InfiniteWhole.IsRestriction
      (Unification.InfiniteWhole.sliceTripleLaw (Unification.Triads.nsSlicesR flow.trunc)) L) :
    Unification.InfiniteWhole.HasSeparatingWitness L :=
  ⟨2, Unification.Triads.nsSlicesR flow.trunc, h1.separatingTest_ne_zero, hres⟩

/-- **(O3) `wholes_synchronise_dynamically`.** Two co-advected Zeitlin wholes with diffusive
coupling `κ > 0` and a supplied solution `U` of the common transport equation. Each whole's
initial law has a separating-test witness (H1). The squared error decays as `e^{−4κt}`, the
mean retains its Casimirs, and the same unitary advects the mean, the rescaled difference,
and the attached laws. The H1 conclusion concerns each law's finite restriction. -/
theorem wholes_synchronise_dynamically (S : CoadvectedPair ι) {U : ℝ → M}
    (hU : ∀ t, HasDerivAt U (S.B t * U t) t) (h0 : U 0 = 1)
    (L₁ L₂ : Unification.InfiniteWhole.TrilinearLaw M M M)
    (hS₁ : Unification.InfiniteWhole.HasSeparatingWitness L₁)
    (hS₂ : Unification.InfiniteWhole.HasSeparatingWitness L₂) :
    (∀ t, enstrophy (S.err t) = Real.exp (-(4 * S.κ) * t) * enstrophy (S.err 0)) ∧
    Tendsto (fun t => enstrophy (S.err t)) atTop (𝓝 0) ∧
    (∀ (k : ℕ) (s t : ℝ), (S.mean s ^ k).trace = (S.mean t ^ k).trace) ∧
    ∀ t, ∃ hu : (U t)ᴴ * U t = 1,
      let e := conjEquiv (U t) hu
      S.mean t = e (S.mean 0) ∧ S.err t = Real.exp (-(2 * S.κ) * t) • e (S.err 0) ∧
        Unification.InfiniteWhole.HasSeparatingWitness (advectedLaw e L₁) ∧
        Unification.InfiniteWhole.HasSeparatingWitness (advectedLaw e L₂) := by
  refine ⟨S.errEnstrophy_eq, S.errEnstrophy_tendsto, S.mean_casimir, fun t => ?_⟩
  have hu := (transport_unitary convex_univ (fun r _ => S.B_skew r)
    (fun r _ => (hU r).hasDerivWithinAt) h0 (mem_univ _) (mem_univ t)).1
  refine ⟨hu, S.mean_transport hU h0 t, S.err_transport hU h0 t, ?_, ?_⟩
  · exact (advectedLawSync _ L₁).hasSeparatingWitness_iff.mp hS₁
  · exact (advectedLawSync _ L₂).hasSeparatingWitness_iff.mp hS₂

end Matrix

end
end Unification.Synchrony

#print axioms Unification.Synchrony.CoupledPair.err_hasDerivAt
#print axioms Unification.Synchrony.CoupledPair.errSq_hasDerivAt
#print axioms Unification.Synchrony.CoupledPair.errSq_eq
#print axioms Unification.Synchrony.CoupledPair.err_norm_eq
#print axioms Unification.Synchrony.CoupledPair.exp_neg_tendsto
#print axioms Unification.Synchrony.CoupledPair.err_tendsto
#print axioms Unification.Synchrony.CoupledPair.err_strictAnti
#print axioms Unification.Synchrony.CoupledPair.mean_hasDerivAt
#print axioms Unification.Synchrony.CoupledPair.meanNorm_const
#print axioms Unification.Synchrony.CoupledPair.energy_eq
#print axioms Unification.Synchrony.CoupledPair.energy_hasDerivAt
#print axioms Unification.Synchrony.CoupledPair.energy_dissipated
#print axioms Unification.Synchrony.CoupledPair.energy_account
#print axioms Unification.Synchrony.ClockedReadout.crossingRecords_eq_empty
#print axioms Unification.Synchrony.ClockedReadout.levelRecords_eq_empty
#print axioms Unification.Synchrony.CoupledPair.meanMonitor_invariant
#print axioms Unification.Synchrony.CoupledPair.codeLayer_silent
#print axioms Unification.Synchrony.CoupledPair.pair_synchronises_without_records
#print axioms Unification.Synchrony.exists_silent_synchronising_pair
#print axioms Unification.Synchrony.re_trace_bracket_zero
#print axioms Unification.Synchrony.enstrophy_hasDerivAt
#print axioms Unification.Synchrony.enstrophy_nonneg
#print axioms Unification.Synchrony.CoadvectedPair.err_hasDerivAt
#print axioms Unification.Synchrony.CoadvectedPair.errEnstrophy_hasDerivAt
#print axioms Unification.Synchrony.CoadvectedPair.errEnstrophy_eq
#print axioms Unification.Synchrony.CoadvectedPair.errEnstrophy_tendsto
#print axioms Unification.Synchrony.CoadvectedPair.mean_hasDerivAt
#print axioms Unification.Synchrony.CoadvectedPair.mean_casimir
#print axioms Unification.Synchrony.CoadvectedPair.mean_transport
#print axioms Unification.Synchrony.CoadvectedPair.err_transport
#print axioms Unification.Synchrony.CoadvectedPair.casimir_readout_silent
#print axioms Unification.Synchrony.SelfAdvectedPair.errEnstrophy_le
#print axioms Unification.Synchrony.SelfAdvectedPair.errEnstrophy_tendsto
#print axioms Unification.Synchrony.bracketLaw_apply
#print axioms Unification.Synchrony.advected_bracketLaw_eq
#print axioms Unification.Synchrony.separatingWitness_of_hinge
#print axioms Unification.Synchrony.wholes_synchronise_dynamically
