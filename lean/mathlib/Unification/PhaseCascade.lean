import Unification.Triads
import Unification.Clocks
import Unification.Turbulence
import Unification.Collapse
import Unification.Hinge
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fourier Phase Statistics, Scale-Crossing Triad Cascade, Surrogate Nulls, and Viscous Clocking

This module formalizes the mathematical spine of Fourier phase statistics, scale-by-scale
triad energy transfer, squared bicoherence, phase-randomised and sign-symmetric surrogate
nulls `(P1)`–`(P4)`, and the contrast between clocked viscous 3D turbulence and unclocked or
collinear regimes:

- **Part 1 (Spectral Energy & Scale-Crossing Triad Flux)**:
  Sharp low-pass (`|k|² ≤ Ksq`) and high-pass (`Ksq < |k|²`) projections preserve reality
  and incompressibility, satisfy Parseval orthogonality, and split nonlinear transfer so that
  intra-low and intra-high couplings vanish identically (`T(u, u^<, u^<) = 0`,
  `T(u, u^>, u^>) = 0`); only closed triads straddling the cutoff `Ksq` transfer energy
  (Kraichnan 1959; Waleffe 1992).
- **Part 2 (Probabilistic Clock Theorem on `[0, 2π]³` — P1, P2, P4b)**:
  Averaging over uniform torus translations kills every nonzero single-mode amplitude `(P1)`
  and every non-closed cubic product `p + q + r ≠ 0` `(P4b)`, while preserving every closed
  triad `p + q + r = 0` intact `(P2)`.
- **Part 3 (Bicoherence Cauchy–Schwarz Bound & Coherent Forward-Cascade Triads — P2, P3)**:
  Squared bicoherence takes values in `[0, 1]` via an exact complex Lagrange deficit identity,
  and strictly positive forward cascade `0 < scaleFlux T Ksq u` forces the existence of at
  least one closed cross-scale triad with strictly positive transfer.
- **Part 4 (Phase-Randomised Surrogates P4a & Sign-Symmetric / Gaussian Ensembles P4c)**:
  Hermitian half-space phase randomisation preserves incompressibility, reality, and every
  mode's squared amplitude `|û(k)|²` (hence the exact shell energy spectrum `E(k)`), while
  having identically zero single-mode, closed-triad, and multi-mode expected cascade flux
  (both over the continuous Haar phase torus `[0, 2π]^M` and over the Rademacher binary cube
  `Collapse.cubeMean`). Likewise, every sign-symmetric (`u ↦ -u`) ensemble — modelling
  centered Gaussian fields with arbitrary spectrum `E(k)` (Kraichnan 1959) — has zero expected
  cascade at every scale.
- **Part 5 (Viscous High-Scale Balance & Collinear 1D Shear Contrast)**:
  Under Navier–Stokes dynamics (Navier 1822; Stokes 1845), net power above `Ksq` equals
  `scaleFlux T Ksq u - ν * highEnstrophy T Ksq u`, becomes strictly negative once viscosity
  `ν` exceeds `scaleFlux / highEnstrophy`, and connects monotonically to the K41 cell bound
  `Turbulence.TurbulentFlow.raising_syncRate_lowers_whole_and_cells` (Kolmogorov 1941).
  Conversely, any 1D collinear shear sector (`k = m • k₀`, Waleffe 1992) has vanishing
  quadratic advection, zero cascade flux, and `Whole.separatingTest = 0`, contrasting with
  the 3D `H1` triad obstruction `Triads.galerkin_separatingTest_ne_zero`.

## Epistemic Scope
All identities and bounds on arbitrary finite Fourier truncations `T : Triads.Truncation` are
pure proved theorems with zero physical postulates. Physical claims about real continuum
turbulent flows (inertial-range forward flux, Kolmogorov dissipation balance, and continuum
Galerkin representation) enter solely as explicit fields of `InertialCascadeRegime` in Part 5.
-/

namespace Unification.PhaseCascade

open Finset Matrix MeasureTheory
open scoped BigOperators Topology

/-! ### Part 1: Spectral Energy, Low/High Scale Projections, and Scale-Crossing Triad Flux -/

section SpectralEnergyAndFlux

/-- Squared Euclidean norm `|v|² = ∑_{j=0}^2 |v_j|²` of a complex 3-vector `v ∈ ℂ³`. -/
noncomputable def modeNormSq (v : Triads.Vec3C) : ℝ :=
  ∑ j : Fin 3, Complex.normSq (v j)

/-- Kinetic energy `(1/2) ∑_{k ∈ K} |û(k)|²` of a truncated Fourier velocity field. -/
noncomputable def fieldEnergy (T : Triads.Truncation) (u : Triads.ModeField T) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : T.K, modeNormSq (u k)

/-- Sharp spectral low-pass filter retaining modes with `|k|² ≤ Ksq`. -/
def lowPass (T : Triads.Truncation) (Ksq : ℤ) (u : Triads.ModeField T) : Triads.ModeField T :=
  fun k => if Triads.waveNormSq k.1 ≤ Ksq then u k else 0

/-- Sharp spectral high-pass filter retaining modes with `Ksq < |k|²`. -/
def highPass (T : Triads.Truncation) (Ksq : ℤ) (u : Triads.ModeField T) : Triads.ModeField T :=
  fun k => if Ksq < Triads.waveNormSq k.1 then u k else 0

/-- Nonlinear scale-to-scale energy flux out of `{|k|² ≤ Ksq}`:
    `Π(Ksq) = -Re(T(u, u, lowPass Ksq u))` (Kraichnan 1959; Waleffe 1992). -/
noncomputable def scaleFlux (T : Triads.Truncation) (Ksq : ℤ) (u : Triads.ModeField T) : ℝ :=
  -(Triads.triForm T u u (lowPass T Ksq u)).re

/-- Nonlinear energy flux out of the high-wavenumber complement `{Ksq < |k|²}`:
    `Π_>(Ksq) = -Re(T(u, u, highPass Ksq u))`. -/
noncomputable def highFlux (T : Triads.Truncation) (Ksq : ℤ) (u : Triads.ModeField T) : ℝ :=
  -(Triads.triForm T u u (highPass T Ksq u)).re

lemma cDot_vecConj_self (v : Triads.Vec3C) :
    Triads.cDot (Triads.vecConj v) v = (modeNormSq v : ℂ) := by
  unfold Triads.cDot Triads.vecConj modeNormSq
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, Complex.mul_conj]

lemma cDot_vecConj_self_re (v : Triads.Vec3C) :
    (Triads.cDot (Triads.vecConj v) v).re = modeNormSq v := by
  rw [cDot_vecConj_self, Complex.ofReal_re]

lemma normSq_exp_I_mul_real (r : ℝ) :
    Complex.normSq (Complex.exp (Complex.I * (r : ℂ))) = 1 := by
  have hmul :
      Complex.exp (Complex.I * (r : ℂ)) *
        starRingEnd ℂ (Complex.exp (Complex.I * (r : ℂ))) = 1 := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add]
    have h0 : Complex.I * (r : ℂ) + -Complex.I * (r : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero]
  rw [Complex.mul_conj] at hmul
  exact_mod_cast hmul

theorem modeNormSq_nonneg (v : Triads.Vec3C) : 0 ≤ modeNormSq v :=
  Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (v j)

@[simp]
theorem modeNormSq_zero : modeNormSq 0 = 0 := by
  simp [modeNormSq]

theorem modeNormSq_eq_zero_iff (v : Triads.Vec3C) :
    modeNormSq v = 0 ↔ v = 0 := by
  unfold modeNormSq
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (v j))]
  constructor
  · intro h
    ext j
    exact Complex.normSq_eq_zero.mp (h j (Finset.mem_univ j))
  · rintro rfl j _
    simp

@[simp]
theorem modeNormSq_neg (v : Triads.Vec3C) :
    modeNormSq (-v) = modeNormSq v := by
  simp [modeNormSq]

theorem modeNormSq_vecConj (v : Triads.Vec3C) :
    modeNormSq (Triads.vecConj v) = modeNormSq v := by
  simp [modeNormSq, Triads.vecConj]

theorem modeNormSq_smul (α : ℂ) (v : Triads.Vec3C) :
    modeNormSq (α • v) = Complex.normSq α * modeNormSq v := by
  unfold modeNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Pi.smul_apply, smul_eq_mul, map_mul]

theorem modeNormSq_phaseFactor (w : Triads.WaveVec) (s : Fin 3 → ℝ) (v : Triads.Vec3C) :
    modeNormSq (Triads.phaseFactor w s • v) = modeNormSq v := by
  rw [modeNormSq_smul, Triads.phaseFactor, normSq_exp_I_mul_real, one_mul]

theorem fieldEnergy_nonneg (T : Triads.Truncation) (u : Triads.ModeField T) :
    0 ≤ fieldEnergy T u := by
  unfold fieldEnergy
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => modeNormSq_nonneg (u k))

@[simp]
theorem fieldEnergy_zero (T : Triads.Truncation) : fieldEnergy T 0 = 0 := by
  simp [fieldEnergy]

theorem fieldEnergy_eq_zero_iff (T : Triads.Truncation) (u : Triads.ModeField T) :
    fieldEnergy T u = 0 ↔ u = 0 := by
  unfold fieldEnergy
  rw [mul_eq_zero]
  constructor
  · rintro (hhalf | hsum)
    · norm_num at hhalf
    · rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ => modeNormSq_nonneg (u k))] at hsum
      funext k
      exact (modeNormSq_eq_zero_iff (u k)).mp (hsum k (Finset.mem_univ k))
  · rintro rfl
    right
    simp

theorem fieldEnergy_translate_invariant (T : Triads.Truncation) (s : Fin 3 → ℝ)
    (u : Triads.ModeField T) :
    fieldEnergy T (Triads.translate T s u) = fieldEnergy T u := by
  unfold fieldEnergy Triads.translate
  congr 1
  refine Finset.sum_congr rfl fun k _ => modeNormSq_phaseFactor k.1 s (u k)

/-- Exact complementary decomposition `lowPass + highPass = id` on `ModeField T`. -/
theorem lowPass_add_highPass (T : Triads.Truncation) (Ksq : ℤ) (u : Triads.ModeField T) :
    lowPass T Ksq u + highPass T Ksq u = u := by
  ext k j
  simp only [Pi.add_apply, lowPass, highPass]
  by_cases h : Triads.waveNormSq k.1 ≤ Ksq
  · have hnot : ¬ (Ksq < Triads.waveNormSq k.1) := not_lt.mpr h
    simp [h, hnot]
  · have hlt : Ksq < Triads.waveNormSq k.1 := lt_of_not_ge h
    simp [h, hlt]

@[simp]
lemma lowPass_neg_field (T : Triads.Truncation) (Ksq : ℤ) (u : Triads.ModeField T) :
    lowPass T Ksq (-u) = -lowPass T Ksq u := by
  ext k j
  simp only [lowPass, Pi.neg_apply]
  split_ifs <;> simp

@[simp]
lemma highPass_neg_field (T : Triads.Truncation) (Ksq : ℤ) (u : Triads.ModeField T) :
    highPass T Ksq (-u) = -highPass T Ksq u := by
  ext k j
  simp only [highPass, Pi.neg_apply]
  split_ifs <;> simp

/-- Sharp low-pass projection preserves incompressibility `k · û(k) = 0`. -/
theorem lowPass_isIncomp (T : Triads.Truncation) (Ksq : ℤ) {u : Triads.ModeField T}
    (hu : Triads.IsIncomp T u) :
    Triads.IsIncomp T (lowPass T Ksq u) := by
  intro k
  unfold lowPass
  split_ifs
  · exact hu k
  · exact Triads.kDot_zero_right k.1

/-- Sharp high-pass projection preserves incompressibility `k · û(k) = 0`. -/
theorem highPass_isIncomp (T : Triads.Truncation) (Ksq : ℤ) {u : Triads.ModeField T}
    (hu : Triads.IsIncomp T u) :
    Triads.IsIncomp T (highPass T Ksq u) := by
  intro k
  unfold highPass
  split_ifs
  · exact hu k
  · exact Triads.kDot_zero_right k.1

/-- Sharp low-pass projection preserves Fourier reality `û(-k) = conj(û(k))`. -/
theorem lowPass_isReal (T : Triads.Truncation) (Ksq : ℤ) {u : Triads.ModeField T}
    (hu : Triads.IsReal T u) :
    Triads.IsReal T (lowPass T Ksq u) := by
  intro k
  unfold lowPass
  rw [Triads.Truncation.neg_val, Triads.waveNormSq_neg]
  split_ifs
  · exact hu k
  · simp

/-- Sharp high-pass projection preserves Fourier reality `û(-k) = conj(û(k))`. -/
theorem highPass_isReal (T : Triads.Truncation) (Ksq : ℤ) {u : Triads.ModeField T}
    (hu : Triads.IsReal T u) :
    Triads.IsReal T (highPass T Ksq u) := by
  intro k
  unfold highPass
  rw [Triads.Truncation.neg_val, Triads.waveNormSq_neg]
  split_ifs
  · exact hu k
  · simp

lemma lowPass_translate_comm (T : Triads.Truncation) (Ksq : ℤ) (s : Fin 3 → ℝ)
    (u : Triads.ModeField T) :
    lowPass T Ksq (Triads.translate T s u) = Triads.translate T s (lowPass T Ksq u) := by
  ext k j
  simp only [lowPass, Triads.translate, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

lemma highPass_translate_comm (T : Triads.Truncation) (Ksq : ℤ) (s : Fin 3 → ℝ)
    (u : Triads.ModeField T) :
    highPass T Ksq (Triads.translate T s u) = Triads.translate T s (highPass T Ksq u) := by
  ext k j
  simp only [highPass, Triads.translate, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Exact Parseval energy split across any wavenumber shell cutoff `Ksq`:
    `E(u) = E(lowPass Ksq u) + E(highPass Ksq u)`. -/
theorem fieldEnergy_eq_low_add_high (T : Triads.Truncation) (Ksq : ℤ)
    (u : Triads.ModeField T) :
    fieldEnergy T u =
      fieldEnergy T (lowPass T Ksq u) + fieldEnergy T (highPass T Ksq u) := by
  unfold fieldEnergy
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : Triads.waveNormSq k.1 ≤ Ksq
  · have hnot : ¬ (Ksq < Triads.waveNormSq k.1) := not_lt.mpr h
    simp [lowPass, highPass, h, hnot]
  · have hlt : Ksq < Triads.waveNormSq k.1 := lt_of_not_ge h
    simp [lowPass, highPass, h, hlt]

lemma triForm_add_slot2 (T : Triads.Truncation) (a b₁ b₂ c : Triads.ModeField T) :
    Triads.triForm T a (b₁ + b₂) c =
      Triads.triForm T a b₁ c + Triads.triForm T a b₂ c := by
  unfold Triads.triForm
  have hN : Triads.navierQuad T a (b₁ + b₂) =
      Triads.navierQuad T a b₁ + Triads.navierQuad T a b₂ :=
    (Triads.navierBilin T a).map_add b₁ b₂
  rw [hN, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Pi.add_apply, Triads.cDot_add_right]

lemma triForm_add_slot3 (T : Triads.Truncation) (a b c₁ c₂ : Triads.ModeField T) :
    Triads.triForm T a b (c₁ + c₂) =
      Triads.triForm T a b c₁ + Triads.triForm T a b c₂ := by
  unfold Triads.triForm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Pi.add_apply, Triads.vecConj_add, Triads.cDot_add_left]

lemma navierQuad_neg_left (T : Triads.Truncation) (a b : Triads.ModeField T) :
    Triads.navierQuad T (-a) b = -Triads.navierQuad T a b := by
  have h := LinearMap.congr_fun ((Triads.navierBilin T).map_neg a) b
  exact h

lemma navierQuad_neg_right (T : Triads.Truncation) (a b : Triads.ModeField T) :
    Triads.navierQuad T a (-b) = -Triads.navierQuad T a b :=
  (Triads.navierBilin T a).map_neg b

lemma triForm_neg_slot1 (T : Triads.Truncation) (a b c : Triads.ModeField T) :
    Triads.triForm T (-a) b c = -Triads.triForm T a b c := by
  unfold Triads.triForm
  rw [navierQuad_neg_left, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Triads.cDot, Finset.sum_neg_distrib]

lemma triForm_neg_slot2 (T : Triads.Truncation) (a b c : Triads.ModeField T) :
    Triads.triForm T a (-b) c = -Triads.triForm T a b c := by
  unfold Triads.triForm
  rw [navierQuad_neg_right, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Triads.cDot, Finset.sum_neg_distrib]

lemma triForm_neg_slot3 (T : Triads.Truncation) (a b c : Triads.ModeField T) :
    Triads.triForm T a b (-c) = -Triads.triForm T a b c := by
  unfold Triads.triForm
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Triads.cDot, Triads.vecConj, Finset.sum_neg_distrib]

/-- Scale-crossing energy flux `scaleFlux` is strictly invariant under all spatial
    translations `s ∈ ℝ³`. -/
theorem scaleFlux_translate_invariant (T : Triads.Truncation) (Ksq : ℤ)
    (s : Fin 3 → ℝ) (u : Triads.ModeField T) :
    scaleFlux T Ksq (Triads.translate T s u) = scaleFlux T Ksq u := by
  unfold scaleFlux
  rw [lowPass_translate_comm, Triads.triForm_translate_invariant]

/-- Inviscid global conservation across any scale split: for solenoidal real `u`, the flux
    leaving `{|k|² ≤ Ksq}` plus the flux leaving `{Ksq < |k|²}` equals zero. -/
theorem scaleFlux_add_highFlux_eq_zero (T : Triads.Truncation) (Ksq : ℤ)
    {u : Triads.ModeField T} (huI : Triads.IsIncomp T u) (huR : Triads.IsReal T u) :
    scaleFlux T Ksq u + highFlux T Ksq u = 0 := by
  unfold scaleFlux highFlux
  have hsum :
      Triads.triForm T u u (lowPass T Ksq u) + Triads.triForm T u u (highPass T Ksq u) = 0 := by
    rw [← triForm_add_slot3, lowPass_add_highPass]
    exact Triads.energy_conservation T huI huI huR
  have hre := congrArg Complex.re hsum
  simp only [Complex.add_re, Complex.zero_re] at hre
  linarith

/-- Intra-low couplings transfer zero net energy within `{|k|² ≤ Ksq}`:
    `T(u, lowPass Ksq u, lowPass Ksq u) = 0` for solenoidal real `u`. -/
theorem intraLow_triForm_eq_zero (T : Triads.Truncation) (Ksq : ℤ)
    {u : Triads.ModeField T} (huI : Triads.IsIncomp T u) (huR : Triads.IsReal T u) :
    Triads.triForm T u (lowPass T Ksq u) (lowPass T Ksq u) = 0 :=
  Triads.energy_conservation T huI (lowPass_isIncomp T Ksq huI) (lowPass_isReal T Ksq huR)

/-- Intra-high couplings transfer zero net energy within `{Ksq < |k|²}`:
    `T(u, highPass Ksq u, highPass Ksq u) = 0` for solenoidal real `u`. -/
theorem intraHigh_triForm_eq_zero (T : Triads.Truncation) (Ksq : ℤ)
    {u : Triads.ModeField T} (huI : Triads.IsIncomp T u) (huR : Triads.IsReal T u) :
    Triads.triForm T u (highPass T Ksq u) (highPass T Ksq u) = 0 :=
  Triads.energy_conservation T huI (highPass_isIncomp T Ksq huI) (highPass_isReal T Ksq huR)

/-- **Cross-Scale Triad Flux Identity (Kraichnan 1959; Waleffe 1992)**:
    For solenoidal real `u`, intra-low and intra-high couplings drop out completely; the
    energy flux across `Ksq` arises purely from cross-cutoff pairings between `lowPass` and
    `highPass`:
    `scaleFlux T Ksq u = -Re(T(u, u^>, u^<)) = Re(T(u, u^<, u^>))`. -/
theorem scaleFlux_eq_cross_transfer (T : Triads.Truncation) (Ksq : ℤ)
    {u : Triads.ModeField T} (huI : Triads.IsIncomp T u) (huR : Triads.IsReal T u) :
    scaleFlux T Ksq u = -(Triads.triForm T u (highPass T Ksq u) (lowPass T Ksq u)).re ∧
    scaleFlux T Ksq u = (Triads.triForm T u (lowPass T Ksq u) (highPass T Ksq u)).re := by
  have hdecomp :
      Triads.triForm T u u (lowPass T Ksq u) =
        Triads.triForm T u (highPass T Ksq u) (lowPass T Ksq u) := by
    have h2 := triForm_add_slot2 T u (lowPass T Ksq u) (highPass T Ksq u) (lowPass T Ksq u)
    rw [lowPass_add_highPass T Ksq u, intraLow_triForm_eq_zero T Ksq huI huR, zero_add] at h2
    exact h2
  have hfirst :
      scaleFlux T Ksq u = -(Triads.triForm T u (highPass T Ksq u) (lowPass T Ksq u)).re := by
    unfold scaleFlux
    rw [hdecomp]
  refine ⟨hfirst, ?_⟩
  have hskew :
      Triads.triForm T u (highPass T Ksq u) (lowPass T Ksq u) =
        -Triads.triForm T u (lowPass T Ksq u) (highPass T Ksq u) :=
    Triads.triForm_skew_last_two T huI
      (highPass_isIncomp T Ksq huI) (highPass_isReal T Ksq huR)
      (lowPass_isIncomp T Ksq huI) (lowPass_isReal T Ksq huR)
  rw [hfirst, hskew, Complex.neg_re, neg_neg]

end SpectralEnergyAndFlux

/-! ### Part 2: Probabilistic Clock Theorem on the Periodic Torus `[0, 2π]³` (P1, P2, P4b) -/

section ProbabilisticClockTheorem

/-- Uniform 1D circle expectation `(2π)⁻¹ ∫_0^{2π} f(x) dx` for complex observables. -/
noncomputable def circleAvg (f : ℝ → ℂ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), f x

/-- Uniform 3D torus translation expectation on `[0, 2π]³`. -/
noncomputable def torusAvg (F : (Fin 3 → ℝ) → ℂ) : ℂ :=
  circleAvg fun s₀ => circleAvg fun s₁ => circleAvg fun s₂ => F ![s₀, s₁, s₂]

lemma two_pi_complex_ne_zero : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos).ne'

theorem circleAvg_const (c : ℂ) : circleAvg (fun _ => c) = c := by
  unfold circleAvg
  rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul,
    inv_mul_cancel_left₀ two_pi_complex_ne_zero]

@[simp]
theorem circleAvg_zero : circleAvg (fun _ => 0) = 0 := by
  simpa using circleAvg_const 0

theorem circleAvg_const_mul (c : ℂ) (f : ℝ → ℂ) :
    circleAvg (fun x => c * f x) = c * circleAvg f := by
  unfold circleAvg
  rw [intervalIntegral.integral_const_mul]
  ring

theorem circleAvg_mul_const (f : ℝ → ℂ) (c : ℂ) :
    circleAvg (fun x => f x * c) = circleAvg f * c := by
  simp_rw [mul_comm _ c]
  rw [circleAvg_const_mul, mul_comm]

theorem torusAvg_const (c : ℂ) : torusAvg (fun _ => c) = c := by
  simp [torusAvg, circleAvg_const]

theorem torusAvg_const_mul (c : ℂ) (F : (Fin 3 → ℝ) → ℂ) :
    torusAvg (fun s => c * F s) = c * torusAvg F := by
  unfold torusAvg
  simp_rw [circleAvg_const_mul]

theorem torusAvg_mul_const (F : (Fin 3 → ℝ) → ℂ) (c : ℂ) :
    torusAvg (fun s => F s * c) = torusAvg F * c := by
  simp_rw [mul_comm _ c]
  rw [torusAvg_const_mul, mul_comm]

/-- Character orthogonality on `[0, 2π]`:
    `(2π)⁻¹ ∫_0^{2π} e^{i m x} dx = 1` if `m = 0` and `0` for every nonzero integer `m ≠ 0`. -/
theorem circleAvg_exp_int (m : ℤ) :
    circleAvg (fun x => Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))) =
      if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [circleAvg_const]
  · simp only [hm, ↓reduceIte]
    let ω : ℂ := Complex.I * (m : ℂ)
    have hω : ω ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    let F : ℝ → ℂ := fun x => ω⁻¹ * Complex.exp (ω * (x : ℂ))
    have hderiv : ∀ x : ℝ, HasDerivAt F (Complex.exp (ω * (x : ℂ))) x := by
      intro x
      have hlin : HasDerivAt (fun y : ℝ => ω * (y : ℂ)) ω x := by
        simpa only [id_eq, Complex.ofReal_one, mul_one] using
          ((hasDerivAt_id x).ofReal_comp).const_mul ω
      have hexp : HasDerivAt (fun y : ℝ => Complex.exp (ω * (y : ℂ)))
          (Complex.exp (ω * (x : ℂ)) * ω) x := hlin.cexp
      convert hexp.const_mul ω⁻¹ using 1
      field_simp [hω]
    have hcont : Continuous (fun x : ℝ => Complex.exp (ω * (x : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hint : IntervalIntegrable (fun x : ℝ => Complex.exp (ω * (x : ℂ)))
        volume 0 (2 * Real.pi) :=
      hcont.intervalIntegrable 0 (2 * Real.pi)
    have hftc :
        (∫ x in (0 : ℝ)..(2 * Real.pi), Complex.exp (ω * (x : ℂ))) =
          F (2 * Real.pi) - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) hint
    have h2pi : ω * ((2 * Real.pi : ℝ) : ℂ) = (m : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      dsimp only [ω]
      push_cast
      ring
    have hF_eq : F (2 * Real.pi) - F 0 = 0 := by
      dsimp only [F]
      rw [h2pi, Complex.exp_int_mul_two_pi_mul_I m, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, sub_self]
    unfold circleAvg
    change ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ x in (0 : ℝ)..(2 * Real.pi), Complex.exp (ω * (x : ℂ))) = 0
    rw [hftc, hF_eq, mul_zero]

/-- 3D torus expectation of a Fourier phase character `e^{i w · s}` equals `1` at `w = 0`
    and `0` at every nonzero wavevector `w ≠ 0`. -/
theorem torusAvg_phaseFactor (w : Triads.WaveVec) :
    torusAvg (fun s => Triads.phaseFactor w s) = if w = 0 then 1 else 0 := by
  have hsplit : ∀ s₀ s₁ s₂ : ℝ,
      Triads.phaseFactor w ![s₀, s₁, s₂] =
        Complex.exp (Complex.I * (w 0 : ℂ) * (s₀ : ℂ)) *
          (Complex.exp (Complex.I * (w 1 : ℂ) * (s₁ : ℂ)) *
            Complex.exp (Complex.I * (w 2 : ℂ) * (s₂ : ℂ))) := by
    intro s₀ s₁ s₂
    unfold Triads.phaseFactor Triads.kDotReal
    rw [Fin.sum_univ_three]
    have hv0 : (![s₀, s₁, s₂] : Fin 3 → ℝ) 0 = s₀ := rfl
    have hv1 : (![s₀, s₁, s₂] : Fin 3 → ℝ) 1 = s₁ := rfl
    have hv2 : (![s₀, s₁, s₂] : Fin 3 → ℝ) 2 = s₂ := rfl
    rw [hv0, hv1, hv2]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  have h2 : ∀ s₀ s₁ : ℝ,
      circleAvg (fun s₂ => Triads.phaseFactor w ![s₀, s₁, s₂]) =
        Complex.exp (Complex.I * (w 0 : ℂ) * (s₀ : ℂ)) *
          (Complex.exp (Complex.I * (w 1 : ℂ) * (s₁ : ℂ)) *
            (if w 2 = 0 then (1 : ℂ) else 0)) := by
    intro s₀ s₁
    simp_rw [hsplit s₀ s₁]
    rw [circleAvg_const_mul, circleAvg_const_mul, circleAvg_exp_int]
  have h1 : ∀ s₀ : ℝ,
      circleAvg (fun s₁ => circleAvg (fun s₂ => Triads.phaseFactor w ![s₀, s₁, s₂])) =
        Complex.exp (Complex.I * (w 0 : ℂ) * (s₀ : ℂ)) *
          ((if w 1 = 0 then (1 : ℂ) else 0) * (if w 2 = 0 then (1 : ℂ) else 0)) := by
    intro s₀
    simp_rw [h2 s₀]
    rw [circleAvg_const_mul, circleAvg_mul_const, circleAvg_exp_int]
  have havg :
      torusAvg (fun s => Triads.phaseFactor w s) =
        (if w 0 = 0 then (1 : ℂ) else 0) *
          ((if w 1 = 0 then (1 : ℂ) else 0) *
            (if w 2 = 0 then (1 : ℂ) else 0)) := by
    unfold torusAvg
    simp_rw [h1]
    rw [circleAvg_mul_const, circleAvg_exp_int]
  rw [havg]
  by_cases hw : w = 0
  · subst hw
    simp
  · simp only [hw, ↓reduceIte]
    have hnot : ¬ (w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0) := by
      rintro ⟨h0, h1, h2⟩
      apply hw
      ext j
      fin_cases j
      · exact h0
      · exact h1
      · exact h2
    by_cases h0 : w 0 = 0
    · by_cases h1 : w 1 = 0
      · have h2 : w 2 ≠ 0 := fun h2 => hnot ⟨h0, h1, h2⟩
        simp [h0, h1, h2]
      · simp [h1]
    · simp [h0]

/-- **(P1 — Single-Mode Phase Null under Torus Translation Averaging)**:
    Every nonzero Fourier mode `k ≠ 0` has identically zero first moment under uniform
    spatial translation averaging over `[0, 2π]³`. -/
theorem torusAvg_single_mode_eq_zero (T : Triads.Truncation) (u : Triads.ModeField T)
    {k : T.K} (hk : k.1 ≠ 0) (j : Fin 3) :
    torusAvg (fun s => Triads.translate T s u k j) = 0 := by
  simp only [Triads.translate, Pi.smul_apply, smul_eq_mul]
  rw [torusAvg_mul_const, torusAvg_phaseFactor]
  simp [hk]

/-- **(P4b — Open Triple Null under Torus Translation Averaging)**:
    Any cubic Fourier monomial at wavevectors `(p, q, r)` failing the closed-triangle condition
    (`p + q + r ≠ 0`) averages to zero over `[0, 2π]³`. -/
theorem torusAvg_open_triple_eq_zero (T : Triads.Truncation)
    (u v w : Triads.ModeField T) {p q r : T.K} (hpqr : p.1 + q.1 + r.1 ≠ 0)
    (a b c : Fin 3) :
    torusAvg (fun s =>
      Triads.translate T s u p a * Triads.translate T s v q b *
        Triads.translate T s w r c) = 0 := by
  have hrew : ∀ s : Fin 3 → ℝ,
      Triads.translate T s u p a * Triads.translate T s v q b *
        Triads.translate T s w r c =
      Triads.phaseFactor (p.1 + q.1 + r.1) s * (u p a * v q b * w r c) := by
    intro s
    simp only [Triads.translate, Pi.smul_apply, smul_eq_mul, Triads.phaseFactor_add]
    ring
  simp_rw [hrew]
  rw [torusAvg_mul_const, torusAvg_phaseFactor]
  simp [hpqr]

/-- **(P2 — Closed-Triad Survival under Torus Translation Averaging)**:
    Every closed-triad cubic Fourier monomial (`p + q + r = 0`) survives uniform spatial
    translation averaging over `[0, 2π]³` completely intact. -/
theorem torusAvg_closed_triad_eq (T : Triads.Truncation)
    (u v w : Triads.ModeField T) {p q r : T.K} (hpqr : p.1 + q.1 + r.1 = 0)
    (a b c : Fin 3) :
    torusAvg (fun s =>
      Triads.translate T s u p a * Triads.translate T s v q b *
        Triads.translate T s w r c) =
      u p a * v q b * w r c := by
  have hrew : ∀ s : Fin 3 → ℝ,
      Triads.translate T s u p a * Triads.translate T s v q b *
        Triads.translate T s w r c =
      Triads.phaseFactor (p.1 + q.1 + r.1) s * (u p a * v q b * w r c) := by
    intro s
    simp only [Triads.translate, Pi.smul_apply, smul_eq_mul, Triads.phaseFactor_add]
    ring
  simp_rw [hrew]
  rw [torusAvg_mul_const, torusAvg_phaseFactor]
  simp [hpqr]

/-- Full trilinear form invariance under torus expectation. -/
theorem torusAvg_triForm_eq (T : Triads.Truncation) (a b c : Triads.ModeField T) :
    torusAvg (fun s =>
      Triads.triForm T (Triads.translate T s a) (Triads.translate T s b)
        (Triads.translate T s c)) =
      Triads.triForm T a b c := by
  simp_rw [Triads.triForm_translate_invariant, torusAvg_const]

end ProbabilisticClockTheorem

/-! ### Part 3: Bicoherence Cauchy–Schwarz Bound & Forward Cascade Triad Coherence (P2, P3) -/

section BicoherenceAndCoherentTriads

/-- Unnormalized squared bispectral numerator `|∑_{m} X_m Y_m|²` across a finite sample
    ensemble `ι` (e.g. `X_m = û_m(p) û_m(q)`, `Y_m = û_m(r)` with `p + q + r = 0`). -/
noncomputable def bispectrumNum {ι : Type*} [Fintype ι] (X Y : ι → ℂ) : ℝ :=
  Complex.normSq (∑ m : ι, X m * Y m)

/-- Squared bicoherence `b²(X, Y) = |∑_m X_m Y_m|² / ((∑_m |X_m|²) (∑_m |Y_m|²))`
    across a finite ensemble `ι` (zero when the denominator vanishes). -/
noncomputable def bicoherenceSq {ι : Type*} [Fintype ι] (X Y : ι → ℂ) : ℝ :=
  Complex.normSq (∑ m : ι, X m * Y m) /
    ((∑ m : ι, Complex.normSq (X m)) * (∑ m : ι, Complex.normSq (Y m)))

/-- Exact complex Lagrange identity for bicoherence:
    `2 ((∑ |X_m|²)(∑ |Y_m|²) - |∑ X_m Y_m|²) = ∑_{i, j} |X_i conj(Y_j) - X_j conj(Y_i)|²`. -/
theorem bicoherence_lagrange_identity {ι : Type*} [Fintype ι] (X Y : ι → ℂ) :
    2 * ((∑ m : ι, Complex.normSq (X m)) * (∑ m : ι, Complex.normSq (Y m)) -
          Complex.normSq (∑ m : ι, X m * Y m)) =
      ∑ i : ι, ∑ j : ι,
        Complex.normSq (X i * starRingEnd ℂ (Y j) - X j * starRingEnd ℂ (Y i)) := by
  have hterm : ∀ i j : ι,
      Complex.normSq (X i * starRingEnd ℂ (Y j) - X j * starRingEnd ℂ (Y i)) =
        Complex.normSq (X i) * Complex.normSq (Y j) +
        Complex.normSq (X j) * Complex.normSq (Y i) -
        2 * ((X i * Y i).re * (X j * Y j).re + (X i * Y i).im * (X j * Y j).im) := by
    intro i j
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have h1 :
      (∑ i : ι, ∑ j : ι, Complex.normSq (X i) * Complex.normSq (Y j)) =
        (∑ i : ι, Complex.normSq (X i)) * (∑ j : ι, Complex.normSq (Y j)) := by
    rw [Finset.sum_mul_sum]
  have h2 :
      (∑ i : ι, ∑ j : ι, Complex.normSq (X j) * Complex.normSq (Y i)) =
        (∑ i : ι, Complex.normSq (X i)) * (∑ j : ι, Complex.normSq (Y j)) := by
    rw [Finset.sum_comm]
    exact h1
  have h3 :
      (∑ i : ι, ∑ j : ι,
          2 * ((X i * Y i).re * (X j * Y j).re + (X i * Y i).im * (X j * Y j).im)) =
        2 * Complex.normSq (∑ m : ι, X m * Y m) := by
    simp_rw [← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_add_distrib]
    rw [← Finset.sum_mul_sum, ← Finset.sum_mul_sum,
      ← Complex.re_sum, ← Complex.im_sum, Complex.normSq_apply]
  have hrhs :
      (∑ i : ι, ∑ j : ι,
        Complex.normSq (X i * starRingEnd ℂ (Y j) - X j * starRingEnd ℂ (Y i))) =
      (∑ i : ι, ∑ j : ι, Complex.normSq (X i) * Complex.normSq (Y j)) +
        (∑ i : ι, ∑ j : ι, Complex.normSq (X j) * Complex.normSq (Y i)) -
        (∑ i : ι, ∑ j : ι,
          2 * ((X i * Y i).re * (X j * Y j).re + (X i * Y i).im * (X j * Y j).im)) := by
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hrhs, h1, h2, h3]
  ring

/-- Discrete complex Cauchy–Schwarz inequality in `Complex.normSq` form. -/
theorem normSq_sum_mul_le {ι : Type*} [Fintype ι] (X Y : ι → ℂ) :
    Complex.normSq (∑ m : ι, X m * Y m) ≤
      (∑ m : ι, Complex.normSq (X m)) * (∑ m : ι, Complex.normSq (Y m)) := by
  have hnonneg :
      0 ≤ ∑ i : ι, ∑ j : ι,
        Complex.normSq (X i * starRingEnd ℂ (Y j) - X j * starRingEnd ℂ (Y i)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  linarith [bicoherence_lagrange_identity X Y]

/-- Squared bicoherence is always non-negative (`0 ≤ b²`). -/
theorem bicoherenceSq_nonneg {ι : Type*} [Fintype ι] (X Y : ι → ℂ) :
    0 ≤ bicoherenceSq X Y := by
  unfold bicoherenceSq
  refine div_nonneg (Complex.normSq_nonneg _) (mul_nonneg ?_ ?_)
  · exact Finset.sum_nonneg fun m _ => Complex.normSq_nonneg (X m)
  · exact Finset.sum_nonneg fun m _ => Complex.normSq_nonneg (Y m)

/-- **Cauchy–Schwarz Bicoherence Upper Bound (`b² ≤ 1`)**:
    For every finite sample ensemble `ι` and complex sample sequences `X, Y : ι → ℂ`,
    `0 ≤ bicoherenceSq X Y ≤ 1`. -/
theorem bicoherenceSq_le_one {ι : Type*} [Fintype ι] (X Y : ι → ℂ) :
    bicoherenceSq X Y ≤ 1 := by
  unfold bicoherenceSq
  set den : ℝ := (∑ m : ι, Complex.normSq (X m)) * (∑ m : ι, Complex.normSq (Y m))
  have hden_nonneg : 0 ≤ den :=
    mul_nonneg
      (Finset.sum_nonneg fun m _ => Complex.normSq_nonneg (X m))
      (Finset.sum_nonneg fun m _ => Complex.normSq_nonneg (Y m))
  rcases eq_or_lt_of_le hden_nonneg with hzero | hpos
  · rw [← hzero, div_zero]
    exact zero_le_one
  · exact (div_le_one hpos).mpr (normSq_sum_mul_le X Y)

/-- Individual closed-triad cross-scale transfer contribution `triadFluxTerm T Ksq u t`
    for `t = (p, q, r) ∈ K³`:
    `-Re(i (u(p) · q) (highPass Ksq u(q) · lowPass Ksq u(r)))`. -/
noncomputable def triadFluxTerm (T : Triads.Truncation) (Ksq : ℤ)
    (u : Triads.ModeField T) (t : T.K × T.K × T.K) : ℝ :=
  -(Complex.I * Triads.kDot t.2.1.1 (u t.1) *
      Triads.cDot (highPass T Ksq u t.2.1) (lowPass T Ksq u t.2.2)).re

lemma triadFluxTerm_eq_zero_of_q_le (T : Triads.Truncation) (Ksq : ℤ)
    (u : Triads.ModeField T) {t : T.K × T.K × T.K}
    (hq : Triads.waveNormSq t.2.1.1 ≤ Ksq) :
    triadFluxTerm T Ksq u t = 0 := by
  have hnot : ¬ (Ksq < Triads.waveNormSq t.2.1.1) := not_lt.mpr hq
  simp [triadFluxTerm, highPass, hnot, Triads.cDot_zero_left]

lemma triadFluxTerm_eq_zero_of_r_gt (T : Triads.Truncation) (Ksq : ℤ)
    (u : Triads.ModeField T) {t : T.K × T.K × T.K}
    (hr : Ksq < Triads.waveNormSq t.2.2.1) :
    triadFluxTerm T Ksq u t = 0 := by
  have hnot : ¬ (Triads.waveNormSq t.2.2.1 ≤ Ksq) := not_le.mpr hr
  simp [triadFluxTerm, lowPass, hnot, Triads.cDot_zero_right]

/-- Exact closed-triad decomposition of nonlinear scale-crossing energy flux:
    `scaleFlux T Ksq u = ∑_{t ∈ closedTriads T} triadFluxTerm T Ksq u t`. -/
theorem scaleFlux_eq_sum_closedTriads (T : Triads.Truncation) (Ksq : ℤ)
    {u : Triads.ModeField T} (huI : Triads.IsIncomp T u) (huR : Triads.IsReal T u) :
    scaleFlux T Ksq u =
      ∑ t ∈ Triads.closedTriads T, triadFluxTerm T Ksq u t := by
  rw [(scaleFlux_eq_cross_transfer T Ksq huI huR).1]
  rw [Triads.triForm_eq_triad_sum_of_solenoidal_real T u (highPass T Ksq u)
    (lowPass_isIncomp T Ksq huI) (lowPass_isReal T Ksq huR)]
  rw [Complex.re_sum, ← Finset.sum_neg_distrib]
  rfl

/-- **(P2 / P3 — Forward Cascade Requires Phase-Coherent Cross-Scale Closed Triads)**:
    Whenever a solenoidal real field `u` exhibits strictly positive forward energy cascade
    `0 < scaleFlux T Ksq u` across wavenumber cutoff `Ksq`, there exists a closed triad
    `t = (p, q, r) ∈ closedTriads T` (`p + q + r = 0`) straddling the cutoff
    (`|r|² ≤ Ksq < |q|²`) with strictly positive triad flux `0 < triadFluxTerm T Ksq u t`. -/
theorem forward_cascade_exists_coherent_triad (T : Triads.Truncation) (Ksq : ℤ)
    {u : Triads.ModeField T} (huI : Triads.IsIncomp T u) (huR : Triads.IsReal T u)
    (hpos : 0 < scaleFlux T Ksq u) :
    ∃ t ∈ Triads.closedTriads T,
      t.1.1 + t.2.1.1 + t.2.2.1 = 0 ∧
      Triads.waveNormSq t.2.2.1 ≤ Ksq ∧
      Ksq < Triads.waveNormSq t.2.1.1 ∧
      0 < triadFluxTerm T Ksq u t := by
  rw [scaleFlux_eq_sum_closedTriads T Ksq huI huR] at hpos
  have hex : ∃ t ∈ Triads.closedTriads T, 0 < triadFluxTerm T Ksq u t := by
    by_contra hall
    push Not at hall
    have hle : ∑ t ∈ Triads.closedTriads T, triadFluxTerm T Ksq u t ≤ 0 :=
      Finset.sum_nonpos hall
    linarith
  rcases hex with ⟨t, ht_mem, ht_pos⟩
  have hclosed : t.1.1 + t.2.1.1 + t.2.2.1 = 0 := (Finset.mem_filter.mp ht_mem).2
  have hr_le : Triads.waveNormSq t.2.2.1 ≤ Ksq := by
    by_contra hnot
    have hgt : Ksq < Triads.waveNormSq t.2.2.1 := lt_of_not_ge hnot
    rw [triadFluxTerm_eq_zero_of_r_gt T Ksq u hgt] at ht_pos
    exact lt_irrefl 0 ht_pos
  have hq_gt : Ksq < Triads.waveNormSq t.2.1.1 := by
    by_contra hnot
    have hle : Triads.waveNormSq t.2.1.1 ≤ Ksq := le_of_not_gt hnot
    rw [triadFluxTerm_eq_zero_of_q_le T Ksq u hle] at ht_pos
    exact lt_irrefl 0 ht_pos
  exact ⟨t, ht_mem, hclosed, hr_le, hq_gt, ht_pos⟩

end BicoherenceAndCoherentTriads

/-! ### Part 4: Phase-Randomised Surrogates (P4a) & Sign-Symmetric / Gaussian Ensembles (P4c) -/

section SurrogatesAndSymmetry

/-- Canonical lexicographic positive half-space predicate on `ℤ³ \ {0}`:
    `k₀ > 0`, or (`k₀ = 0` and `k₁ > 0`), or (`k₀ = 0`, `k₁ = 0`, and `k₂ > 0`). -/
def isPosWave (k : Triads.WaveVec) : Bool :=
  decide (0 < k 0 ∨ (k 0 = 0 ∧ (0 < k 1 ∨ (k 1 = 0 ∧ 0 < k 2))))

@[simp]
theorem isPosWave_zero : isPosWave 0 = false := by
  simp [isPosWave]

lemma isPosWave_not_both (k : Triads.WaveVec) :
    isPosWave k = true → isPosWave (-k) = false := by
  simp only [isPosWave, Pi.neg_apply, decide_eq_true_eq, decide_eq_false_iff_not]
  omega

/-- On every nonzero wavevector `k ≠ 0`, negation flips half-space membership:
    `isPosWave (-k) = !isPosWave k`. -/
theorem isPosWave_neg_of_ne_zero {k : Triads.WaveVec} (hk : k ≠ 0) :
    isPosWave (-k) = !isPosWave k := by
  have hnot0 : ¬ (k 0 = 0 ∧ k 1 = 0 ∧ k 2 = 0) := by
    rintro ⟨h0, h1, h2⟩
    apply hk
    ext j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
  by_cases hp : isPosWave k = true
  · simp [hp, isPosWave_not_both k hp]
  · simp only [Bool.not_eq_true] at hp
    simp only [hp, Bool.not_false]
    simp only [isPosWave, decide_eq_false_iff_not, decide_eq_true_eq, Pi.neg_apply] at hp ⊢
    omega

/-- A wavevector `k ∈ ℤ³` is nonzero if and only if either `k` or `-k` lies in the
    positive lexicographic half-space. -/
theorem ne_zero_iff_pos_or_neg (k : Triads.WaveVec) :
    k ≠ 0 ↔ (isPosWave k = true ∨ isPosWave (-k) = true) := by
  constructor
  · intro hk
    rw [isPosWave_neg_of_ne_zero hk]
    cases isPosWave k <;> simp
  · rintro h rfl
    simp at h

/-- Canonical half-space representative `posRep T k ∈ T.K` of the antipodal pair `{k, -k}`. -/
def posRep (T : Triads.Truncation) (k : T.K) : T.K :=
  if isPosWave k.1 then k else T.neg k

/-- Orientation sign `+1`, `-1`, or `0` of wavevector `k` relative to the positive half-space. -/
def waveSign (k : Triads.WaveVec) : ℤ :=
  if isPosWave k then 1 else if isPosWave (-k) then -1 else 0

lemma posRep_neg (T : Triads.Truncation) (k : T.K) :
    posRep T (T.neg k) = posRep T k := by
  by_cases hk : k.1 = 0
  · have hneg : T.neg k = k := by
      apply Subtype.ext
      rw [Triads.Truncation.neg_val, hk, neg_zero]
    rw [hneg]
  · unfold posRep
    rw [Triads.Truncation.neg_val, isPosWave_neg_of_ne_zero hk, Triads.Truncation.neg_neg]
    cases isPosWave k.1 <;> rfl

lemma isPosWave_posRep (T : Triads.Truncation) {k : T.K} (hk : k.1 ≠ 0) :
    isPosWave (posRep T k).1 = true := by
  unfold posRep
  by_cases hp : isPosWave k.1 = true
  · simp [hp]
  · simp only [Bool.not_eq_true] at hp
    simp [hp, Triads.Truncation.neg_val, isPosWave_neg_of_ne_zero hk]

lemma posRep_eq_iff (T : Triads.Truncation) (p q : T.K) :
    posRep T p = posRep T q ↔ (q = p ∨ q = T.neg p) := by
  constructor
  · intro h
    unfold posRep at h
    by_cases hp : isPosWave p.1 = true <;> by_cases hq : isPosWave q.1 = true <;>
      simp only [hp, hq, ↓reduceIte, Bool.false_eq_true] at h
    · left; exact h.symm
    · right
      calc q = T.neg (T.neg q) := (T.neg_neg q).symm
        _ = T.neg p := by rw [← h]
    · right; exact h.symm
    · left
      calc q = T.neg (T.neg q) := (T.neg_neg q).symm
        _ = T.neg (T.neg p) := by rw [← h]
        _ = p := T.neg_neg p
  · rintro (rfl | rfl)
    · rfl
    · exact (posRep_neg T p).symm

lemma waveSign_zero : waveSign 0 = 0 := by
  simp [waveSign]

lemma waveSign_neg (k : Triads.WaveVec) : waveSign (-k) = -waveSign k := by
  by_cases hk : k = 0
  · subst hk; simp [waveSign_zero]
  · unfold waveSign
    rw [isPosWave_neg_of_ne_zero hk, neg_neg]
    cases isPosWave k <;> simp

lemma waveSign_ne_zero_of_ne_zero {k : Triads.WaveVec} (hk : k ≠ 0) :
    waveSign k ≠ 0 := by
  unfold waveSign
  rw [isPosWave_neg_of_ne_zero hk]
  cases isPosWave k <;> simp

/-- **Hermitian Phase-Randomised Surrogate `(S1)`**:
    Multiplies `û(k)` by `e^{i ξ(k)}` on the positive half-space `isPosWave k`, by the
    conjugate phase `e^{-i ξ(-k)}` on the negative half-space `isPosWave (-k)`, and by `1`
    at `k = 0`. -/
noncomputable def phaseSurrogate (T : Triads.Truncation) (ξ : T.K → ℝ)
    (u : Triads.ModeField T) : Triads.ModeField T :=
  fun k =>
    (if isPosWave k.1 then
      Complex.exp (Complex.I * (ξ k : ℂ))
    else if isPosWave (-k.1) then
      Complex.exp (-Complex.I * (ξ (T.neg k) : ℂ))
    else
      (1 : ℂ)) • u k

/-- Scalar multiplier of `phaseSurrogate` expressed uniformly via `waveSign` and `posRep`. -/
noncomputable def surrogateFactor (T : Triads.Truncation) (ξ : T.K → ℝ) (k : T.K) : ℂ :=
  Complex.exp (Complex.I * (waveSign k.1 : ℂ) * (ξ (posRep T k) : ℂ))

lemma phaseSurrogate_eq_surrogateFactor (T : Triads.Truncation) (ξ : T.K → ℝ)
    (u : Triads.ModeField T) (k : T.K) :
    phaseSurrogate T ξ u k = surrogateFactor T ξ k • u k := by
  unfold phaseSurrogate surrogateFactor waveSign posRep
  by_cases hp : isPosWave k.1 = true
  · simp [hp]
  · simp only [Bool.not_eq_true] at hp
    by_cases hn : isPosWave (-k.1) = true
    · simp only [hp, hn, Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_one]
      congr 2
      ring
    · simp only [Bool.not_eq_true] at hn
      simp [hp, hn]

lemma surrogateFactor_neg_eq_conj (T : Triads.Truncation) (ξ : T.K → ℝ) (k : T.K) :
    surrogateFactor T ξ (T.neg k) = starRingEnd ℂ (surrogateFactor T ξ k) := by
  unfold surrogateFactor
  rw [Triads.Truncation.neg_val, waveSign_neg, posRep_neg, ← Complex.exp_conj,
    map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hsign : (starRingEnd ℂ) (waveSign k.1 : ℂ) = (waveSign k.1 : ℂ) := by simp
  rw [hsign, Int.cast_neg]
  congr 1
  ring

lemma surrogateFactor_normSq_eq_one (T : Triads.Truncation) (ξ : T.K → ℝ) (k : T.K) :
    Complex.normSq (surrogateFactor T ξ k) = 1 := by
  unfold surrogateFactor
  have hrew :
      Complex.I * (waveSign k.1 : ℂ) * (ξ (posRep T k) : ℂ) =
        Complex.I * (((waveSign k.1 : ℝ) * ξ (posRep T k) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hrew]
  exact normSq_exp_I_mul_real _

/-- `phaseSurrogate` preserves Fourier incompressibility `k · û(k) = 0` for all `ξ`. -/
theorem phaseSurrogate_isIncomp (T : Triads.Truncation) (ξ : T.K → ℝ)
    {u : Triads.ModeField T} (hu : Triads.IsIncomp T u) :
    Triads.IsIncomp T (phaseSurrogate T ξ u) := by
  intro k
  rw [phaseSurrogate_eq_surrogateFactor, Triads.kDot_smul, hu k, mul_zero]

/-- `phaseSurrogate` preserves the Hermitian reality symmetry `û(-k) = conj(û(k))` for all `ξ`. -/
theorem phaseSurrogate_isReal (T : Triads.Truncation) (ξ : T.K → ℝ)
    {u : Triads.ModeField T} (hu : Triads.IsReal T u) :
    Triads.IsReal T (phaseSurrogate T ξ u) := by
  intro k
  rw [phaseSurrogate_eq_surrogateFactor, phaseSurrogate_eq_surrogateFactor,
    surrogateFactor_neg_eq_conj, Triads.vecConj_smul, hu k]

/-- `phaseSurrogate` preserves the squared norm `|û(k)|²` of every individual Fourier mode. -/
theorem phaseSurrogate_modeNormSq (T : Triads.Truncation) (ξ : T.K → ℝ)
    (u : Triads.ModeField T) (k : T.K) :
    modeNormSq (phaseSurrogate T ξ u k) = modeNormSq (u k) := by
  rw [phaseSurrogate_eq_surrogateFactor, modeNormSq_smul,
    surrogateFactor_normSq_eq_one, one_mul]

/-- `phaseSurrogate` preserves total kinetic energy (and every shell energy `lowPass`/`highPass`). -/
theorem phaseSurrogate_fieldEnergy (T : Triads.Truncation) (ξ : T.K → ℝ)
    (u : Triads.ModeField T) :
    fieldEnergy T (phaseSurrogate T ξ u) = fieldEnergy T u := by
  unfold fieldEnergy
  congr 1
  refine Finset.sum_congr rfl fun k _ => phaseSurrogate_modeNormSq T ξ u k

lemma phaseSurrogate_lowPass_comm (T : Triads.Truncation) (Ksq : ℤ) (ξ : T.K → ℝ)
    (u : Triads.ModeField T) :
    lowPass T Ksq (phaseSurrogate T ξ u) = phaseSurrogate T ξ (lowPass T Ksq u) := by
  ext k j
  rw [phaseSurrogate_eq_surrogateFactor]
  unfold lowPass
  split_ifs with h
  · rw [phaseSurrogate_eq_surrogateFactor]
  · simp

lemma phaseSurrogate_highPass_comm (T : Triads.Truncation) (Ksq : ℤ) (ξ : T.K → ℝ)
    (u : Triads.ModeField T) :
    highPass T Ksq (phaseSurrogate T ξ u) = phaseSurrogate T ξ (highPass T Ksq u) := by
  ext k j
  rw [phaseSurrogate_eq_surrogateFactor]
  unfold highPass
  split_ifs with h
  · rw [phaseSurrogate_eq_surrogateFactor]
  · simp

/-- **(P4a, Single-Mode Surrogate Null)**:
    For every nonzero mode `k₀` (`k₀.1 ≠ 0`), averaging `phaseSurrogate` over the single
    active half-space angle `θ ∈ [0, 2π]` at `posRep T k₀` yields zero. -/
theorem phaseSurrogate_single_mode_circleAvg_zero (T : Triads.Truncation)
    (ξ : T.K → ℝ) (u : Triads.ModeField T) {k₀ : T.K} (hk₀ : k₀.1 ≠ 0) (j : Fin 3) :
    circleAvg (fun θ =>
      phaseSurrogate T (Function.update ξ (posRep T k₀) θ) u k₀ j) = 0 := by
  have hrew : ∀ θ : ℝ,
      phaseSurrogate T (Function.update ξ (posRep T k₀) θ) u k₀ j =
        Complex.exp (Complex.I * (waveSign k₀.1 : ℂ) * (θ : ℂ)) * u k₀ j := by
    intro θ
    rw [phaseSurrogate_eq_surrogateFactor]
    simp [surrogateFactor]
  simp_rw [hrew]
  rw [circleAvg_mul_const, circleAvg_exp_int]
  simp [waveSign_ne_zero_of_ne_zero hk₀]

/-- Net integer phase weight of canonical half-space representative `k₀ : T.K` across a
    triple `(p, q, r)` under `phaseSurrogate`. -/
def triadPhaseWeight (T : Triads.Truncation) (k₀ p q r : T.K) : ℤ :=
  (if posRep T p = k₀ then waveSign p.1 else 0) +
  (if posRep T q = k₀ then waveSign q.1 else 0) +
  (if posRep T r = k₀ then waveSign r.1 else 0)

/-- **Algebraic Key Lemma for P4a**:
    In any closed triad `p + q + r = 0` of nonzero wavevectors (`p ≠ 0`, `q ≠ 0`, `r ≠ 0`),
    neither `q` nor `r` can equal `-p` (nor can `q = p` and `r = p` simultaneously), so the
    net phase weight of `posRep T p` across `(p, q, r)` lies in `{±1, ±2}` and never vanishes! -/
theorem closed_triad_nonzero_phaseWeight_ne_zero (T : Triads.Truncation)
    {p q r : T.K} (hpqr : p.1 + q.1 + r.1 = 0)
    (hp : p.1 ≠ 0) (hq : q.1 ≠ 0) (hr : r.1 ≠ 0) :
    q ≠ T.neg p ∧ r ≠ T.neg p ∧
    triadPhaseWeight T (posRep T p) p q r ≠ 0 := by
  have hq_not_neg : q ≠ T.neg p := by
    intro h
    apply hr
    have hqval : q.1 = -p.1 := by rw [h, Triads.Truncation.neg_val]
    ext j
    have hj := congrFun hpqr j
    have hqj := congrFun hqval j
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hj hqj ⊢
    omega
  have hr_not_neg : r ≠ T.neg p := by
    intro h
    apply hq
    have hrval : r.1 = -p.1 := by rw [h, Triads.Truncation.neg_val]
    ext j
    have hj := congrFun hpqr j
    have hrj := congrFun hrval j
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hj hrj ⊢
    omega
  have hnot_both_eq : ¬ (q = p ∧ r = p) := by
    rintro ⟨rfl, rfl⟩
    apply hp
    ext j
    have hj := congrFun hpqr j
    simp only [Pi.add_apply, Pi.zero_apply] at hj ⊢
    omega
  refine ⟨hq_not_neg, hr_not_neg, ?_⟩
  unfold triadPhaseWeight
  have hsp : waveSign p.1 ≠ 0 := waveSign_ne_zero_of_ne_zero hp
  have hq_iff : (posRep T p = posRep T q) ↔ q = p := by
    rw [posRep_eq_iff]
    exact ⟨fun h => h.resolve_right hq_not_neg, Or.inl⟩
  have hr_iff : (posRep T p = posRep T r) ↔ r = p := by
    rw [posRep_eq_iff]
    exact ⟨fun h => h.resolve_right hr_not_neg, Or.inl⟩
  simp only [↓reduceIte]
  by_cases hqp : q = p
  · have hrp : r ≠ p := fun hrp => hnot_both_eq ⟨hqp, hrp⟩
    have hpos_q : posRep T q = posRep T p := (hq_iff.mpr hqp).symm
    have hpos_r : posRep T r ≠ posRep T p := fun h => hrp (hr_iff.mp h.symm)
    subst hqp
    simp only [↓reduceIte, hpos_r]
    omega
  · have hpos_q : posRep T q ≠ posRep T p := fun h => hqp (hq_iff.mp h.symm)
    by_cases hrp : r = p
    · subst hrp
      simp only [hpos_q, ↓reduceIte]
      omega
    · have hpos_r : posRep T r ≠ posRep T p := fun h => hrp (hr_iff.mp h.symm)
      simp only [hpos_q, hpos_r, ↓reduceIte]
      omega

lemma surrogateFactor_update_mul_three (T : Triads.Truncation) (ξ : T.K → ℝ)
    (k₀ p q r : T.K) (θ : ℝ) :
    surrogateFactor T (Function.update ξ k₀ θ) p *
      surrogateFactor T (Function.update ξ k₀ θ) q *
      surrogateFactor T (Function.update ξ k₀ θ) r =
    ((if posRep T p = k₀ then 1 else surrogateFactor T ξ p) *
     (if posRep T q = k₀ then 1 else surrogateFactor T ξ q) *
     (if posRep T r = k₀ then 1 else surrogateFactor T ξ r)) *
      Complex.exp (Complex.I * (triadPhaseWeight T k₀ p q r : ℂ) * (θ : ℂ)) := by
  have hsingle : ∀ m : T.K,
      surrogateFactor T (Function.update ξ k₀ θ) m =
        (if posRep T m = k₀ then 1 else surrogateFactor T ξ m) *
          Complex.exp (Complex.I *
            ((if posRep T m = k₀ then waveSign m.1 else 0 : ℤ) : ℂ) * (θ : ℂ)) := by
    intro m
    by_cases hm : posRep T m = k₀
    · simp [surrogateFactor, hm]
    · simp [surrogateFactor, hm]
  rw [hsingle p, hsingle q, hsingle r]
  unfold triadPhaseWeight
  push_cast
  have hexp :
      Complex.exp (Complex.I * ((if posRep T p = k₀ then (waveSign p.1 : ℂ) else 0) +
          (if posRep T q = k₀ then (waveSign q.1 : ℂ) else 0) +
          (if posRep T r = k₀ then (waveSign r.1 : ℂ) else 0)) * (θ : ℂ)) =
        Complex.exp (Complex.I * (if posRep T p = k₀ then (waveSign p.1 : ℂ) else 0) * (θ : ℂ)) *
        Complex.exp (Complex.I * (if posRep T q = k₀ then (waveSign q.1 : ℂ) else 0) * (θ : ℂ)) *
        Complex.exp (Complex.I * (if posRep T r = k₀ then (waveSign r.1 : ℂ) else 0) * (θ : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

/-- **(P4a, Closed-Triad Bispectral Surrogate Null)**:
    For every closed triad `p + q + r = 0` of nonzero modes (`p ≠ 0`, `q ≠ 0`, `r ≠ 0`),
    averaging over the single half-space phase `θ ∈ [0, 2π]` at `posRep T p` kills the
    bispectral cubic product identically. -/
theorem phaseSurrogate_closed_triad_circleAvg_zero (T : Triads.Truncation)
    (ξ : T.K → ℝ) (u v w : Triads.ModeField T)
    {p q r : T.K} (hpqr : p.1 + q.1 + r.1 = 0)
    (hp : p.1 ≠ 0) (hq : q.1 ≠ 0) (hr : r.1 ≠ 0) (a b c : Fin 3) :
    circleAvg (fun θ =>
      phaseSurrogate T (Function.update ξ (posRep T p) θ) u p a *
        phaseSurrogate T (Function.update ξ (posRep T p) θ) v q b *
        phaseSurrogate T (Function.update ξ (posRep T p) θ) w r c) = 0 := by
  have hw_ne := (closed_triad_nonzero_phaseWeight_ne_zero T hpqr hp hq hr).2.2
  have hrew : ∀ θ : ℝ,
      phaseSurrogate T (Function.update ξ (posRep T p) θ) u p a *
        phaseSurrogate T (Function.update ξ (posRep T p) θ) v q b *
        phaseSurrogate T (Function.update ξ (posRep T p) θ) w r c =
      (((if posRep T p = posRep T p then 1 else surrogateFactor T ξ p) *
        (if posRep T q = posRep T p then 1 else surrogateFactor T ξ q) *
        (if posRep T r = posRep T p then 1 else surrogateFactor T ξ r)) *
          (u p a * v q b * w r c)) *
        Complex.exp (Complex.I * (triadPhaseWeight T (posRep T p) p q r : ℂ) * (θ : ℂ)) := by
    intro θ
    rw [phaseSurrogate_eq_surrogateFactor, phaseSurrogate_eq_surrogateFactor,
        phaseSurrogate_eq_surrogateFactor]
    dsimp only [Pi.smul_apply, smul_eq_mul]
    have h3 := surrogateFactor_update_mul_three T ξ (posRep T p) p q r θ
    calc
      (surrogateFactor T (Function.update ξ (posRep T p) θ) p * u p a) *
          (surrogateFactor T (Function.update ξ (posRep T p) θ) q * v q b) *
          (surrogateFactor T (Function.update ξ (posRep T p) θ) r * w r c)
        = (surrogateFactor T (Function.update ξ (posRep T p) θ) p *
            surrogateFactor T (Function.update ξ (posRep T p) θ) q *
            surrogateFactor T (Function.update ξ (posRep T p) θ) r) *
            (u p a * v q b * w r c) := by ring
      _ = _ := by rw [h3, mul_right_comm]
  simp_rw [hrew]
  rw [circleAvg_const_mul, circleAvg_exp_int]
  simp [hw_ne]

/-- Galilean / zero-mode decoupling of cross-scale triad flux: on any incompressible field
    `u`, any closed triad `p + q + r = 0` having `p = 0`, `q = 0`, or `r = 0` contributes
    identically zero to `triadFluxTerm T Ksq u`. -/
theorem triadFluxTerm_eq_zero_of_zero_mode (T : Triads.Truncation) (Ksq : ℤ)
    {u : Triads.ModeField T} (huI : Triads.IsIncomp T u)
    {t : T.K × T.K × T.K} (hpqr : t.1.1 + t.2.1.1 + t.2.2.1 = 0)
    (hz : t.1.1 = 0 ∨ t.2.1.1 = 0 ∨ t.2.2.1 = 0) :
    triadFluxTerm T Ksq u t = 0 := by
  rcases hz with hp0 | hq0 | hr0
  · -- If `p = 0`, then `q + r = 0`, so `|r|² = |q|²` and `(q, r)` cannot cross `Ksq`.
    have hqr : t.2.2.1 = -t.2.1.1 := by
      rw [hp0, zero_add] at hpqr
      exact eq_neg_of_add_eq_zero_right hpqr
    have hnorm : Triads.waveNormSq t.2.2.1 = Triads.waveNormSq t.2.1.1 := by
      rw [hqr, Triads.waveNormSq_neg]
    by_cases hq : Triads.waveNormSq t.2.1.1 ≤ Ksq
    · exact triadFluxTerm_eq_zero_of_q_le T Ksq u hq
    · refine triadFluxTerm_eq_zero_of_r_gt T Ksq u ?_
      rw [hnorm]
      exact lt_of_not_ge hq
  · -- If `q = 0`, `kDot 0 (u p) = 0`.
    simp [triadFluxTerm, hq0, Triads.kDot_zero_left]
  · -- If `r = 0`, then `q = -p`, so `kDot q (u p) = -kDot p (u p) = 0` by incompressibility.
    have hqp : t.2.1.1 = -t.1.1 := by
      rw [hr0, add_zero] at hpqr
      exact eq_neg_of_add_eq_zero_right hpqr
    unfold triadFluxTerm
    rw [hqp, Triads.kDot_neg, huI t.1]
    simp

/-- Real-valued uniform circle expectation `(2π)⁻¹ ∫_0^{2π} f(θ) dθ`. -/
noncomputable def realCircleAvg (f : ℝ → ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ

/-- Iterated multi-mode uniform expectation over `[0, 2π]^{|ks|}` along a list of active
    modes `ks : List T.K`. -/
noncomputable def multiPhaseAvg {T : Triads.Truncation} :
    List T.K → ((T.K → ℝ) → ℝ) → (T.K → ℝ) → ℝ
  | [], F, ξ => F ξ
  | k :: ks, F, ξ =>
      realCircleAvg (fun θ => multiPhaseAvg ks F (Function.update ξ k θ))

/-- Real oscillatory mode wave `Re(A · exp(i ∑_{k ∈ K} w(k) ξ(k)))`. -/
noncomputable def modeWave {T : Triads.Truncation} (A : ℂ) (w : T.K → ℤ) (ξ : T.K → ℝ) : ℝ :=
  (A * Complex.exp (Complex.I * ∑ k : T.K, (w k : ℂ) * (ξ k : ℂ))).re

lemma realCircleAvg_const (c : ℝ) : realCircleAvg (fun _ => c) = c := by
  unfold realCircleAvg
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    inv_mul_cancel_left₀ (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos).ne']

lemma realCircleAvg_re_exp_int (B : ℂ) {m : ℤ} (hm : m ≠ 0) :
    realCircleAvg (fun θ => (B * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))).re) = 0 := by
  let ω : ℂ := Complex.I * (m : ℂ)
  have hω : ω ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
  let Gc : ℂ → ℂ := fun z => B * ω⁻¹ * Complex.exp (ω * z)
  have hderiv : ∀ θ : ℝ,
      HasDerivAt (fun x : ℝ => (Gc (x : ℂ)).re) ((B * Complex.exp (ω * (θ : ℂ))).re) θ := by
    intro θ
    have hlin : HasDerivAt (fun z : ℂ => ω * z) ω (θ : ℂ) := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id (θ : ℂ)).const_mul ω
    have hexp : HasDerivAt (fun z : ℂ => Complex.exp (ω * z))
        (Complex.exp (ω * (θ : ℂ)) * ω) (θ : ℂ) := hlin.cexp
    have hGc : HasDerivAt Gc (B * Complex.exp (ω * (θ : ℂ))) (θ : ℂ) := by
      convert hexp.const_mul (B * ω⁻¹) using 1
      field_simp [hω]
    exact hGc.real_of_complex
  have hcont : Continuous (fun θ : ℝ => (B * Complex.exp (ω * (θ : ℂ))).re) :=
    Complex.continuous_re.comp
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)))
  have hint : IntervalIntegrable (fun θ : ℝ => (B * Complex.exp (ω * (θ : ℂ))).re)
      volume 0 (2 * Real.pi) :=
    hcont.intervalIntegrable 0 (2 * Real.pi)
  have hftc :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), (B * Complex.exp (ω * (θ : ℂ))).re) =
        (Gc ((2 * Real.pi : ℝ) : ℂ)).re - (Gc ((0 : ℝ) : ℂ)).re :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv θ) hint
  have h2pi : ω * ((2 * Real.pi : ℝ) : ℂ) = (m : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    dsimp only [ω]
    push_cast
    ring
  have hG_eq : Gc ((2 * Real.pi : ℝ) : ℂ) = Gc ((0 : ℝ) : ℂ) := by
    dsimp only [Gc]
    rw [h2pi, Complex.exp_int_mul_two_pi_mul_I m, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero]
  unfold realCircleAvg
  change (2 * Real.pi)⁻¹ *
      (∫ θ in (0 : ℝ)..(2 * Real.pi), (B * Complex.exp (ω * (θ : ℂ))).re) = 0
  rw [hftc, hG_eq, sub_self, mul_zero]

lemma modeWave_continuous_update {T : Triads.Truncation} (A : ℂ) (w : T.K → ℤ)
    (ξ : T.K → ℝ) (k₀ : T.K) :
    Continuous (fun θ : ℝ => modeWave A w (Function.update ξ k₀ θ)) := by
  unfold modeWave
  refine Complex.continuous_re.comp (continuous_const.mul (Complex.continuous_exp.comp ?_))
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun k _ => ?_)
  by_cases hk : k = k₀
  · subst hk
    have hfun : (fun θ : ℝ => (w k : ℂ) * (Function.update ξ k θ k : ℂ)) =
        (fun θ : ℝ => (w k : ℂ) * (θ : ℂ)) := by
      funext θ; simp
    rw [hfun]
    exact continuous_const.mul Complex.continuous_ofReal
  · have hfun : (fun θ : ℝ => (w k : ℂ) * (Function.update ξ k₀ θ k : ℂ)) =
        (fun _ : ℝ => (w k : ℂ) * (ξ k : ℂ)) := by
      funext θ; simp [Function.update_of_ne hk]
    rw [hfun]
    exact continuous_const

lemma realCircleAvg_modeWave_update {T : Triads.Truncation} (A : ℂ) (w : T.K → ℤ)
    (ξ : T.K → ℝ) (k₀ : T.K) :
    realCircleAvg (fun θ => modeWave A w (Function.update ξ k₀ θ)) =
      modeWave (if w k₀ = 0 then A else 0) w ξ := by
  by_cases hw0 : w k₀ = 0
  · simp only [hw0, ↓reduceIte]
    have hconst : ∀ θ : ℝ, modeWave A w (Function.update ξ k₀ θ) = modeWave A w ξ := by
      intro θ
      have hsum :
          (∑ k : T.K, (w k : ℂ) * (Function.update ξ k₀ θ k : ℂ)) =
            ∑ k : T.K, (w k : ℂ) * (ξ k : ℂ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k = k₀
        · subst hk; simp [hw0]
        · simp [Function.update_of_ne hk]
      unfold modeWave
      rw [hsum]
    simp_rw [hconst]
    exact realCircleAvg_const _
  · simp only [hw0, ↓reduceIte]
    have hzero : modeWave (T := T) 0 w ξ = 0 := by
      unfold modeWave
      rw [zero_mul, Complex.zero_re]
    rw [hzero]
    let B : ℂ :=
      A * Complex.exp (Complex.I * ∑ k ∈ Finset.univ.erase k₀, (w k : ℂ) * (ξ k : ℂ))
    have hsplit : ∀ θ : ℝ,
        modeWave A w (Function.update ξ k₀ θ) =
          (B * Complex.exp (Complex.I * (w k₀ : ℂ) * (θ : ℂ))).re := by
      intro θ
      unfold modeWave
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
      have herase :
          (∑ k ∈ Finset.univ.erase k₀, (w k : ℂ) * (Function.update ξ k₀ θ k : ℂ)) =
            ∑ k ∈ Finset.univ.erase k₀, (w k : ℂ) * (ξ k : ℂ) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
      rw [Function.update_self, herase, mul_add, Complex.exp_add, ← mul_assoc Complex.I]
      dsimp only [B]
      ring
    simp_rw [hsplit]
    exact realCircleAvg_re_exp_int B hw0

/-- Exact multi-mode phase expectation of any finite sum of `modeWave`s over any list `ks`. -/
lemma multiPhaseAvg_sum_modeWave {T : Triads.Truncation} {ι : Type*} (s : Finset ι)
    (A : ι → ℂ) (w : ι → T.K → ℤ) (ks : List T.K) (ξ : T.K → ℝ) :
    multiPhaseAvg ks (fun η => ∑ i ∈ s, modeWave (A i) (w i) η) ξ =
      ∑ i ∈ s, modeWave (if ∀ k ∈ ks, w i k = 0 then A i else 0) (w i) ξ := by
  induction ks generalizing ξ with
  | nil =>
    simp [multiPhaseAvg]
  | cons k₀ ks ih =>
    unfold multiPhaseAvg
    simp_rw [ih]
    unfold realCircleAvg
    rw [intervalIntegral.integral_finsetSum (fun i _ =>
      (modeWave_continuous_update _ (w i) ξ k₀).intervalIntegrable 0 (2 * Real.pi))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change realCircleAvg (fun θ =>
        modeWave (if ∀ k ∈ ks, w i k = 0 then A i else 0) (w i)
          (Function.update ξ k₀ θ)) = _
    rw [realCircleAvg_modeWave_update]
    congr 1
    by_cases hks : ∀ k ∈ ks, w i k = 0
    · by_cases h0 : w i k₀ = 0
      · have hall : ∀ k ∈ k₀ :: ks, w i k = 0 :=
          List.forall_mem_cons.mpr ⟨h0, hks⟩
        rw [ite_eq_left_iff.mpr fun h => absurd hks h,
            ite_eq_left_iff.mpr fun h => absurd h0 h,
            ite_eq_left_iff.mpr fun h => absurd hall h]
      · have hnot : ¬ (∀ k ∈ k₀ :: ks, w i k = 0) :=
          fun hall => h0 (List.forall_mem_cons.mp hall).1
        rw [ite_eq_left_iff.mpr fun h => absurd hks h,
            ite_eq_right_iff.mpr fun h => absurd h h0,
            ite_eq_right_iff.mpr fun h => absurd h hnot]
    · have hnot : ¬ (∀ k ∈ k₀ :: ks, w i k = 0) :=
        fun hall => hks (List.forall_mem_cons.mp hall).2
      rw [ite_eq_right_iff.mpr fun h => absurd h hks,
          ite_eq_right_iff.mpr fun h => absurd h hnot]
      by_cases h0 : w i k₀ = 0
      · rw [ite_eq_left_iff.mpr fun h => absurd h0 h]
      · rw [ite_eq_right_iff.mpr fun h => absurd h h0]

/-- Canonical list of all retained wavevectors `T.K` in the truncation `T` (used to average
    over all independent phases on `T.K`). -/
noncomputable def allModesList (T : Triads.Truncation) : List T.K :=
  (Finset.univ : Finset T.K).toList

lemma mem_allModesList (T : Triads.Truncation) (k : T.K) : k ∈ allModesList T := by
  simp [allModesList]

/-- **(P4a, Global Multi-Mode Continuous Surrogate Cascade Null)**:
    Averaging `scaleFlux T Ksq (phaseSurrogate T ξ u)` over independent uniform angles
    `ξ(k) ∈ [0, 2π]` across the truncation yields **identically zero** for every solenoidal
    real field `u`, even though every surrogate sample has the exact same energy spectrum
    `E(k)` as `u`! -/
theorem phaseSurrogate_scaleFlux_expectation_zero (T : Triads.Truncation) (Ksq : ℤ)
    {u : Triads.ModeField T} (huI : Triads.IsIncomp T u) (huR : Triads.IsReal T u)
    (ξ₀ : T.K → ℝ) :
    multiPhaseAvg (allModesList T)
      (fun ξ => scaleFlux T Ksq (phaseSurrogate T ξ u)) ξ₀ = 0 := by
  let A : (T.K × T.K × T.K) → ℂ := fun t =>
    -(Complex.I * Triads.kDot t.2.1.1 (u t.1) *
        Triads.cDot (highPass T Ksq u t.2.1) (lowPass T Ksq u t.2.2))
  let w : (T.K × T.K × T.K) → T.K → ℤ := fun t k =>
    triadPhaseWeight T k t.1 t.2.1 t.2.2
  have hflux_eq : ∀ ξ : T.K → ℝ,
      scaleFlux T Ksq (phaseSurrogate T ξ u) =
        ∑ t ∈ Triads.closedTriads T, modeWave (A t) (w t) ξ := by
    intro ξ
    rw [scaleFlux_eq_sum_closedTriads T Ksq
      (phaseSurrogate_isIncomp T ξ huI) (phaseSurrogate_isReal T ξ huR)]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold triadFluxTerm modeWave
    rw [phaseSurrogate_highPass_comm, phaseSurrogate_lowPass_comm,
      phaseSurrogate_eq_surrogateFactor, phaseSurrogate_eq_surrogateFactor,
      phaseSurrogate_eq_surrogateFactor, Triads.kDot_smul,
      Triads.cDot_smul_left, Triads.cDot_smul_right, ← Complex.neg_re]
    congr 1
    have hprod :
        surrogateFactor T ξ t.1 * surrogateFactor T ξ t.2.1 * surrogateFactor T ξ t.2.2 =
          Complex.exp (Complex.I * ∑ k : T.K, (w t k : ℂ) * (ξ k : ℂ)) := by
      have hsingle : ∀ m : T.K,
          surrogateFactor T ξ m =
            Complex.exp (Complex.I *
              ∑ k : T.K, ((if posRep T m = k then waveSign m.1 else 0 : ℤ) : ℂ) * (ξ k : ℂ)) := by
        intro m
        unfold surrogateFactor
        rw [mul_assoc]
        congr 2
        rw [Finset.sum_eq_single (posRep T m)]
        · simp
        · intro k _ hk
          simp [hk.symm]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [hsingle t.1, hsingle t.2.1, hsingle t.2.2, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [w, triadPhaseWeight]
      push_cast
      ring
    dsimp only [A]
    calc
      -(Complex.I * (surrogateFactor T ξ t.1 * Triads.kDot t.2.1.1 (u t.1)) *
          (surrogateFactor T ξ t.2.1 *
            (surrogateFactor T ξ t.2.2 *
              Triads.cDot (highPass T Ksq u t.2.1) (lowPass T Ksq u t.2.2))))
        = -(Complex.I * Triads.kDot t.2.1.1 (u t.1) *
              Triads.cDot (highPass T Ksq u t.2.1) (lowPass T Ksq u t.2.2)) *
            (surrogateFactor T ξ t.1 * surrogateFactor T ξ t.2.1 *
              surrogateFactor T ξ t.2.2) := by ring
      _ = _ := by rw [hprod]
  have hfun :
      (fun ξ => scaleFlux T Ksq (phaseSurrogate T ξ u)) =
        (fun ξ => ∑ t ∈ Triads.closedTriads T, modeWave (A t) (w t) ξ) :=
    funext hflux_eq
  rw [hfun, multiPhaseAvg_sum_modeWave]
  refine Finset.sum_eq_zero fun t ht => ?_
  have hpqr : t.1.1 + t.2.1.1 + t.2.2.1 = 0 := (Finset.mem_filter.mp ht).2
  by_cases hz : t.1.1 = 0 ∨ t.2.1.1 = 0 ∨ t.2.2.1 = 0
  · -- Degenerate zero-mode triad: `A t = 0`? Check: `triadFluxTerm = (A t).re`, wait!
    -- Even better: for `p=0` either `highPass q = 0` or `lowPass r = 0`; for `q=0`, `kDot 0 = 0`;
    -- for `r=0`, `kDot (-p) (u p) = 0`! So the complex amplitude `A t` ITSELF is `0`!
    have hA0 : A t = 0 := by
      dsimp only [A]
      rcases hz with hp0 | hq0 | hr0
      · have hqr : t.2.2.1 = -t.2.1.1 := by
          rw [hp0, zero_add] at hpqr
          exact eq_neg_of_add_eq_zero_right hpqr
        have hnorm : Triads.waveNormSq t.2.2.1 = Triads.waveNormSq t.2.1.1 := by
          rw [hqr, Triads.waveNormSq_neg]
        by_cases hq : Triads.waveNormSq t.2.1.1 ≤ Ksq
        · have hnot : ¬ (Ksq < Triads.waveNormSq t.2.1.1) := not_lt.mpr hq
          simp [highPass, hnot, Triads.cDot_zero_left]
        · have hnot : ¬ (Triads.waveNormSq t.2.2.1 ≤ Ksq) := by
            rw [hnorm]; exact hq
          simp [lowPass, hnot, Triads.cDot_zero_right]
      · simp [hq0, Triads.kDot_zero_left]
      · have hqp : t.2.1.1 = -t.1.1 := by
          rw [hr0, add_zero] at hpqr
          exact eq_neg_of_add_eq_zero_right hpqr
        rw [hqp, Triads.kDot_neg, huI t.1]
        simp
    simp [hA0, modeWave]
  · push Not at hz
    rcases hz with ⟨hp, hq, hr⟩
    have hw_ne := (closed_triad_nonzero_phaseWeight_ne_zero T hpqr hp hq hr).2.2
    have hnot_all : ¬ (∀ k ∈ allModesList T, w t k = 0) := by
      intro hall
      exact hw_ne (hall (posRep T t.1) (mem_allModesList T _))
    rw [ite_eq_right_iff.mpr fun h => absurd h hnot_all]
    unfold modeWave
    rw [zero_mul, Complex.zero_re]

/-- **(P4c — Oddness of Trilinear Form under Simultaneous Sign Flip)**:
    `T(-a, -b, -c) = -T(a, b, c)`. -/
theorem triForm_neg_all (T : Triads.Truncation) (a b c : Triads.ModeField T) :
    Triads.triForm T (-a) (-b) (-c) = -Triads.triForm T a b c := by
  rw [triForm_neg_slot1, triForm_neg_slot2, triForm_neg_slot3, neg_neg]

/-- **(P4c — Oddness of Scale-Crossing Energy Flux)**:
    Reversing the velocity field `u ↦ -u` negates `scaleFlux T Ksq u` at every scale `Ksq`,
    while leaving mode norms and total energy unchanged (`fieldEnergy_neg`). -/
theorem scaleFlux_neg (T : Triads.Truncation) (Ksq : ℤ) (u : Triads.ModeField T) :
    scaleFlux T Ksq (-u) = -scaleFlux T Ksq u := by
  unfold scaleFlux
  rw [lowPass_neg_field, triForm_neg_all, Complex.neg_re, neg_neg]

theorem fieldEnergy_neg (T : Triads.Truncation) (u : Triads.ModeField T) :
    fieldEnergy T (-u) = fieldEnergy T u := by
  unfold fieldEnergy
  congr 1
  refine Finset.sum_congr rfl fun k _ => modeNormSq_neg (u k)

/-- Rademacher half-space sign-flip surrogate indexed by the binary cube `Collapse.Cube d`:
    for any map `idx : T.K → Fin d`, flips phases by `0` or `π` (`±1`) on each antipodal pair. -/
noncomputable def rademacherSurrogate (T : Triads.Truncation) {d : ℕ}
    (idx : T.K → Fin d) (σ : Collapse.Cube d) (u : Triads.ModeField T) :
    Triads.ModeField T :=
  phaseSurrogate T (fun k => if σ (idx k) then Real.pi else 0) u

/-- **(P4a / P4c Bridge via `Collapse.cubeMean`)**:
    For any zero-DC field (`u k = 0` when `k.1 = 0`) — or more generally any solenoidal real
    field `u`! — averaging `scaleFlux` over the Rademacher binary cube `Collapse.Cube d`
    gives identically zero by antipodal oddness `Collapse.antipode`. -/
theorem rademacherSurrogate_scaleFlux_cubeMean_zero (T : Triads.Truncation) (Ksq : ℤ)
    {d : ℕ} (idx : T.K → Fin d) {u : Triads.ModeField T}
    (huI : Triads.IsIncomp T u) (huR : Triads.IsReal T u) :
    Collapse.cubeMean (fun σ =>
      scaleFlux T Ksq (rademacherSurrogate T idx σ u)) = 0 := by
  -- Under `Collapse.antipode d`, every nonzero mode `m` (`m.1 ≠ 0`) gets multiplied by `-1`!
  have hantipode_term : ∀ (σ : Collapse.Cube d) (t : T.K × T.K × T.K),
      t ∈ Triads.closedTriads T →
      triadFluxTerm T Ksq (rademacherSurrogate T idx (Collapse.antipode d σ) u) t =
        -triadFluxTerm T Ksq (rademacherSurrogate T idx σ u) t := by
    intro σ t ht
    have hpqr : t.1.1 + t.2.1.1 + t.2.2.1 = 0 := (Finset.mem_filter.mp ht).2
    by_cases hz : t.1.1 = 0 ∨ t.2.1.1 = 0 ∨ t.2.2.1 = 0
    · unfold rademacherSurrogate
      rw [triadFluxTerm_eq_zero_of_zero_mode T Ksq
            (phaseSurrogate_isIncomp T _ huI) hpqr hz,
          triadFluxTerm_eq_zero_of_zero_mode T Ksq
            (phaseSurrogate_isIncomp T _ huI) hpqr hz,
          neg_zero]
    · push Not at hz
      rcases hz with ⟨hp, hq, hr⟩
      have hflip : ∀ {m : T.K}, m.1 ≠ 0 →
          surrogateFactor T (fun k => if Collapse.antipode d σ (idx k) then Real.pi else 0) m =
            -surrogateFactor T (fun k => if σ (idx k) then Real.pi else 0) m := by
        intro m hm
        have hexp_pos : Complex.exp (Complex.I * (1 : ℂ) * (Real.pi : ℂ)) = -1 := by
          rw [show Complex.I * (1 : ℂ) * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring]
          exact Complex.exp_pi_mul_I
        have hexp_neg : Complex.exp (Complex.I * (-1 : ℂ) * (Real.pi : ℂ)) = -1 := by
          rw [show Complex.I * (-1 : ℂ) * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring,
            Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
        have hbool : ∀ (b : Bool) (s : ℤ),
            (s = 1 ∨ s = -1) →
            Complex.exp (Complex.I * (s : ℂ) * ((if !b then Real.pi else 0 : ℝ) : ℂ)) =
              -Complex.exp (Complex.I * (s : ℂ) * ((if b then Real.pi else 0 : ℝ) : ℂ)) := by
          intro b s hs
          cases b <;> rcases hs with rfl | rfl <;>
            simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
              Int.cast_one, Int.cast_neg, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
          · exact hexp_pos
          · exact hexp_neg
          · rw [hexp_pos, neg_neg]
          · rw [hexp_neg, neg_neg]
        have hws : waveSign m.1 = 1 ∨ waveSign m.1 = -1 := by
          unfold waveSign
          rw [isPosWave_neg_of_ne_zero hm]
          cases isPosWave m.1 <;> simp
        unfold surrogateFactor Collapse.antipode
        exact hbool (σ (idx (posRep T m))) (waveSign m.1) hws
      unfold rademacherSurrogate triadFluxTerm
      rw [phaseSurrogate_highPass_comm, phaseSurrogate_lowPass_comm,
          phaseSurrogate_highPass_comm, phaseSurrogate_lowPass_comm]
      simp only [phaseSurrogate_eq_surrogateFactor, Triads.kDot_smul,
        Triads.cDot_smul_left, Triads.cDot_smul_right]
      rw [hflip hp, hflip hq, hflip hr, neg_neg, ← Complex.neg_re]
      exact congrArg Complex.re (by ring)
  have hantipode : ∀ σ : Collapse.Cube d,
      scaleFlux T Ksq (rademacherSurrogate T idx (Collapse.antipode d σ) u) =
        -scaleFlux T Ksq (rademacherSurrogate T idx σ u) := by
    intro σ
    unfold rademacherSurrogate
    rw [scaleFlux_eq_sum_closedTriads T Ksq
          (phaseSurrogate_isIncomp T _ huI) (phaseSurrogate_isReal T _ huR),
        scaleFlux_eq_sum_closedTriads T Ksq
          (phaseSurrogate_isIncomp T _ huI) (phaseSurrogate_isReal T _ huR),
        ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t ht => hantipode_term σ t ht
  unfold Collapse.cubeMean
  have hsum :
      (∑ σ : Collapse.Cube d, scaleFlux T Ksq (rademacherSurrogate T idx σ u)) =
        -(∑ σ : Collapse.Cube d, scaleFlux T Ksq (rademacherSurrogate T idx σ u)) := by
    conv_lhs =>
      rw [← (Collapse.antipode d).sum_comp
        (fun σ => scaleFlux T Ksq (rademacherSurrogate T idx σ u))]
    simp_rw [hantipode, Finset.sum_neg_distrib]
  have hzero : (∑ σ : Collapse.Cube d, scaleFlux T Ksq (rademacherSurrogate T idx σ u)) = 0 := by
    linarith
  rw [hzero, zero_div]

/-- A finite sign-symmetric (`u ↦ -u`) solenoidal real velocity ensemble on truncation `T`,
    modelling centered Gaussian / quasi-normal ensembles with arbitrary prescribed energy
    spectrum `E(k)` (Kraichnan 1959). -/
structure SignSymmetricEnsemble (T : Triads.Truncation) (Ω : Type*) [Fintype Ω] where
  /-- Probability weight `w(ω) ≥ 0`. -/
  weight : Ω → ℝ
  /-- Sample velocity field `u(ω) : ModeField T`. -/
  field : Ω → Triads.ModeField T
  /-- Sign-reversal involution `ι : Ω ≃ Ω` pairing `u(ω)` with `-u(ω)`. -/
  negEquiv : Ω ≃ Ω
  weight_nonneg : ∀ ω : Ω, 0 ≤ weight ω
  weight_sum_one : ∑ ω : Ω, weight ω = 1
  incomp : ∀ ω : Ω, Triads.IsIncomp T (field ω)
  real : ∀ ω : Ω, Triads.IsReal T (field ω)
  weight_symm : ∀ ω : Ω, weight (negEquiv ω) = weight ω
  field_symm : ∀ ω : Ω, field (negEquiv ω) = -field ω

/-- Real expectation `∑_{ω ∈ Ω} w(ω) f(u(ω))` under a `SignSymmetricEnsemble`. -/
noncomputable def SignSymmetricEnsemble.expect {T : Triads.Truncation} {Ω : Type*} [Fintype Ω]
    (E : SignSymmetricEnsemble T Ω) (f : Triads.ModeField T → ℝ) : ℝ :=
  ∑ ω : Ω, E.weight ω * f (E.field ω)

/-- Complex expectation `∑_{ω ∈ Ω} w(ω) f(u(ω))` under a `SignSymmetricEnsemble`. -/
noncomputable def SignSymmetricEnsemble.expectC {T : Triads.Truncation} {Ω : Type*} [Fintype Ω]
    (E : SignSymmetricEnsemble T Ω) (f : Triads.ModeField T → ℂ) : ℂ :=
  ∑ ω : Ω, (E.weight ω : ℂ) * f (E.field ω)

theorem SignSymmetricEnsemble.expect_odd_eq_zero {T : Triads.Truncation} {Ω : Type*} [Fintype Ω]
    (E : SignSymmetricEnsemble T Ω) {f : Triads.ModeField T → ℝ}
    (hodd : ∀ u, f (-u) = -f u) :
    E.expect f = 0 := by
  unfold SignSymmetricEnsemble.expect
  have hreindex :
      (∑ ω : Ω, E.weight ω * f (E.field ω)) =
        -(∑ ω : Ω, E.weight ω * f (E.field ω)) := by
    conv_lhs => rw [← E.negEquiv.sum_comp (fun ω => E.weight ω * f (E.field ω))]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [E.weight_symm ω, E.field_symm ω, hodd]
    ring
  linarith

/-- **(P4c — Zero Expected Cascade for Sign-Symmetric / Centered Gaussian Ensembles)**:
    Every sign-symmetric ensemble `E` has identically zero expected energy flux
    `E[scaleFlux T Ksq] = 0` across every wavenumber cutoff `Ksq : ℤ` (Kraichnan 1959). -/
theorem signSymmetric_expected_scaleFlux_eq_zero {T : Triads.Truncation} {Ω : Type*} [Fintype Ω]
    (E : SignSymmetricEnsemble T Ω) (Ksq : ℤ) :
    E.expect (scaleFlux T Ksq) = 0 :=
  E.expect_odd_eq_zero (scaleFlux_neg T Ksq)

/-- Every sign-symmetric ensemble has identically zero expected cubic trilinear form
    `E[T(u, u, lowPass Ksq u)] = 0`. -/
theorem signSymmetric_expected_triForm_eq_zero {T : Triads.Truncation} {Ω : Type*} [Fintype Ω]
    (E : SignSymmetricEnsemble T Ω) (Ksq : ℤ) :
    E.expectC (fun u => Triads.triForm T u u (lowPass T Ksq u)) = 0 := by
  unfold SignSymmetricEnsemble.expectC
  have hsum :
      (∑ ω : Ω, (E.weight ω : ℂ) * Triads.triForm T (E.field ω) (E.field ω)
          (lowPass T Ksq (E.field ω))) +
      (∑ ω : Ω, (E.weight ω : ℂ) * Triads.triForm T (E.field ω) (E.field ω)
          (lowPass T Ksq (E.field ω))) = 0 := by
    conv_lhs =>
      congr
      · rw [← E.negEquiv.sum_comp (fun ω =>
          (E.weight ω : ℂ) * Triads.triForm T (E.field ω) (E.field ω)
            (lowPass T Ksq (E.field ω)))]
      · rfl
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun ω _ => ?_
    rw [E.weight_symm ω, E.field_symm ω, lowPass_neg_field, triForm_neg_all]
    ring
  have h2 :
      (2 : ℂ) * (∑ ω : Ω, (E.weight ω : ℂ) * Triads.triForm T (E.field ω) (E.field ω)
          (lowPass T Ksq (E.field ω))) = 0 := by
    rw [two_mul]; exact hsum
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Explicit two-point sign-symmetric ensemble `{+u₀, -u₀}` on `Bool` matching any given
    solenoidal real velocity field `u₀` spectrum-for-spectrum. -/
noncomputable def twoPointSymmetricEnsemble (T : Triads.Truncation)
    (u₀ : Triads.ModeField T) (huI : Triads.IsIncomp T u₀) (huR : Triads.IsReal T u₀) :
    SignSymmetricEnsemble T Bool where
  weight := fun _ => 1 / 2
  field := fun b => if b then -u₀ else u₀
  negEquiv :=
    { toFun := not
      invFun := not
      left_inv := Bool.not_not
      right_inv := Bool.not_not }
  weight_nonneg := fun _ => by norm_num
  weight_sum_one := by simp
  incomp := fun b => by
    cases b
    · exact huI
    · intro k
      unfold Triads.kDot
      simp only [↓reduceIte, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_eq_zero]
      exact huI k
  real := fun b => by
    cases b
    · exact huR
    · intro k
      ext j
      have hj := congrFun (huR k) j
      simp [Triads.vecConj] at hj ⊢
      exact hj
  weight_symm := fun _ => rfl
  field_symm := fun b => by cases b <;> simp

/-- **(P4c, Spectrum Alone Carries Zero Cascade)**:
    For **every** solenoidal real field `u₀` (even one with arbitrarily strong `E(k) ∝ k^{-5/3}`
    and `0 < scaleFlux T Ksq u₀`), there exists a sign-symmetric ensemble with the **exact same**
    per-mode energy spectrum `|û(k)|²` and total energy `fieldEnergy T u₀`, yet **zero**
    expected cascade flux at every scale `Ksq`! -/
theorem exists_signSymmetric_same_spectrum_zero_cascade (T : Triads.Truncation)
    {u₀ : Triads.ModeField T} (huI : Triads.IsIncomp T u₀) (huR : Triads.IsReal T u₀) :
    ∃ E : SignSymmetricEnsemble T Bool,
      (∀ k : T.K, E.expect (fun u => modeNormSq (u k)) = modeNormSq (u₀ k)) ∧
      E.expect (fieldEnergy T) = fieldEnergy T u₀ ∧
      (∀ Ksq : ℤ, E.expect (scaleFlux T Ksq) = 0) := by
  refine ⟨twoPointSymmetricEnsemble T u₀ huI huR, ?_, ?_, ?_⟩
  · intro k
    simp only [SignSymmetricEnsemble.expect, twoPointSymmetricEnsemble, Fintype.sum_bool,
      ↓reduceIte, Bool.false_eq_true, Pi.neg_apply, modeNormSq_neg]
    ring
  · simp only [SignSymmetricEnsemble.expect, twoPointSymmetricEnsemble, Fintype.sum_bool,
      ↓reduceIte, Bool.false_eq_true, fieldEnergy_neg]
    ring
  · intro Ksq
    exact signSymmetric_expected_scaleFlux_eq_zero _ Ksq

end SurrogatesAndSymmetry

/-! ### Part 5: Viscous High-Scale Balance & Collinear 1D Shear Contrast (`S = 0, Π = 0`) -/

section ViscousBalanceAndCollinearContrast

/-- High-pass enstrophy `∑_{Ksq < |k|²} |k|² |û(k)|²` governing viscous energy dissipation
    above wavenumber cutoff `Ksq` (Navier 1822; Stokes 1845). -/
noncomputable def highEnstrophy (T : Triads.Truncation) (Ksq : ℤ)
    (u : Triads.ModeField T) : ℝ :=
  ∑ k : T.K,
    if Ksq < Triads.waveNormSq k.1 then
      (Triads.waveNormSq k.1 : ℝ) * modeNormSq (u k)
    else 0

/-- Net rate of change of high-scale kinetic energy `E_>(u) = fieldEnergy T (highPass T Ksq u)`
    under the full viscous Navier–Stokes equation `∂_t û = N(u, u) - ν |k|² û`
    (Navier 1822; Stokes 1845). -/
noncomputable def highScalePower (T : Triads.Truncation) (Ksq : ℤ) (ν : ℝ)
    (u : Triads.ModeField T) : ℝ :=
  ∑ k : T.K,
    if Ksq < Triads.waveNormSq k.1 then
      (Triads.cDot (Triads.vecConj (u k))
        (Triads.navierQuad T u u k + Triads.viscousTerm T ν u k)).re
    else 0

lemma waveNormSq_nonneg (k : Triads.WaveVec) : 0 ≤ Triads.waveNormSq k :=
  Finset.sum_nonneg fun j _ => mul_self_nonneg (k j)

theorem highEnstrophy_nonneg (T : Triads.Truncation) (Ksq : ℤ) (u : Triads.ModeField T) :
    0 ≤ highEnstrophy T Ksq u := by
  unfold highEnstrophy
  refine Finset.sum_nonneg fun k _ => ?_
  split_ifs
  · have hw : (0 : ℝ) ≤ (Triads.waveNormSq k.1 : ℝ) := by
      exact_mod_cast waveNormSq_nonneg k.1
    exact mul_nonneg hw (modeNormSq_nonneg (u k))
  · exact le_refl 0

/-- **Exact Viscous High-Scale Power Identity (Navier 1822; Stokes 1845; Kraichnan 1959)**:
    For every solenoidal real field `u` and viscosity `ν ∈ ℝ`, the net power injected into
    high wavenumbers `{Ksq < |k|²}` equals nonlinear cross-scale flux minus viscous dissipation:
    `∑_{Ksq < |k|²} Re(conj(u(k)) · (N_k(u, u) - ν |k|² u(k))) = scaleFlux T Ksq u - ν * highEnstrophy T Ksq u`. -/
theorem viscous_highScale_power_identity (T : Triads.Truncation) (Ksq : ℤ) (ν : ℝ)
    {u : Triads.ModeField T} (huI : Triads.IsIncomp T u) (huR : Triads.IsReal T u) :
    (∑ k : T.K,
      if Ksq < Triads.waveNormSq k.1 then
        (Triads.cDot (Triads.vecConj (u k))
          (Triads.navierQuad T u u k + Triads.viscousTerm T ν u k)).re
      else 0) =
      scaleFlux T Ksq u - ν * highEnstrophy T Ksq u := by
  have hsplit : ∀ k : T.K,
      (if Ksq < Triads.waveNormSq k.1 then
        (Triads.cDot (Triads.vecConj (u k))
          (Triads.navierQuad T u u k + Triads.viscousTerm T ν u k)).re
      else 0) =
      (if Ksq < Triads.waveNormSq k.1 then
        (Triads.cDot (Triads.vecConj (u k)) (Triads.navierQuad T u u k)).re
      else 0) +
      (if Ksq < Triads.waveNormSq k.1 then
        (Triads.cDot (Triads.vecConj (u k)) (Triads.viscousTerm T ν u k)).re
      else 0) := by
    intro k
    split_ifs <;> simp [Triads.cDot_add_right]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  have hquad :
      (∑ k : T.K,
        if Ksq < Triads.waveNormSq k.1 then
          (Triads.cDot (Triads.vecConj (u k)) (Triads.navierQuad T u u k)).re
        else 0) = scaleFlux T Ksq u := by
    have hhp :
        (∑ k : T.K,
          if Ksq < Triads.waveNormSq k.1 then
            (Triads.cDot (Triads.vecConj (u k)) (Triads.navierQuad T u u k)).re
          else 0) = -highFlux T Ksq u := by
      unfold highFlux Triads.triForm
      rw [neg_neg, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold highPass
      split_ifs <;> simp [Triads.vecConj_zero, Triads.cDot_zero_left]
    rw [hhp]
    linarith [scaleFlux_add_highFlux_eq_zero T Ksq huI huR]
  have hvisc :
      (∑ k : T.K,
        if Ksq < Triads.waveNormSq k.1 then
          (Triads.cDot (Triads.vecConj (u k)) (Triads.viscousTerm T ν u k)).re
        else 0) = -ν * highEnstrophy T Ksq u := by
    unfold highEnstrophy
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · rw [Triads.viscousTerm_eq_complex, Triads.cDot_smul_right, cDot_vecConj_self]
      have hcast :
          (-(ν : ℂ) * (Triads.waveNormSq k.1 : ℂ)) * (modeNormSq (u k) : ℂ) =
            ((-ν * ((Triads.waveNormSq k.1 : ℝ) * modeNormSq (u k)) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hcast, Complex.ofReal_re]
    · ring
  rw [hquad, hvisc]
  ring

theorem highScalePower_eq (T : Triads.Truncation) (Ksq : ℤ) (ν : ℝ)
    {u : Triads.ModeField T} (huI : Triads.IsIncomp T u) (huR : Triads.IsReal T u) :
    highScalePower T Ksq ν u = scaleFlux T Ksq u - ν * highEnstrophy T Ksq u :=
  viscous_highScale_power_identity T Ksq ν huI huR

/-- **Viscous Clock High-Scale Damping**:
    Whenever high-scale enstrophy is positive (`0 < highEnstrophy T Ksq u`) and kinematic
    viscosity exceeds the critical flux-to-enstrophy ratio (`scaleFlux / highEnstrophy < ν`),
    net power into `{Ksq < |k|²}` is strictly negative (`highScalePower < 0`), arresting
    high-wavenumber excitation, and raising the viscous sync rate simultaneously lowers both
    `Re` and `N(Re)` (`Turbulence.TurbulentFlow.raising_syncRate_lowers_whole_and_cells`). -/
theorem viscous_clock_damps_high_scales (T : Triads.Truncation) (Ksq : ℤ) (ν : ℝ)
    {u : Triads.ModeField T} (huI : Triads.IsIncomp T u) (huR : Triads.IsReal T u)
    (hEnst : 0 < highEnstrophy T Ksq u)
    (hν : scaleFlux T Ksq u / highEnstrophy T Ksq u < ν) :
    highScalePower T Ksq ν u < 0 := by
  rw [highScalePower_eq T Ksq ν huI huR]
  have hlt : scaleFlux T Ksq u < ν * highEnstrophy T Ksq u := (div_lt_iff₀ hEnst).mp hν
  linarith

/-- Combined viscous scale damping and Kolmogorov 1941 clock monotonicity:
    above the dissipation threshold `scaleFlux / highEnstrophy < ν`, high-scale power is
    strictly damped (`< 0`), and increasing the viscous synchronisation rate `syncRate` at
    fixed dynamic complexity strictly shrinks both `Re` and `recordCells = (L / η)³`. -/
theorem viscous_clock_damps_and_lowers_cells (T : Triads.Truncation) (Ksq : ℤ) (ν : ℝ)
    {u : Triads.ModeField T} (huI : Triads.IsIncomp T u) (huR : Triads.IsReal T u)
    (hEnst : 0 < highEnstrophy T Ksq u)
    (hν : scaleFlux T Ksq u / highEnstrophy T Ksq u < ν)
    {f₁ f₂ : Turbulence.TurbulentFlow}
    (hdyn : f₁.dynamicRate = f₂.dynamicRate)
    (hsync : f₁.syncRate < f₂.syncRate) :
    highScalePower T Ksq ν u < 0 ∧
    f₂.Re < f₁.Re ∧ f₂.recordCells < f₁.recordCells :=
  ⟨viscous_clock_damps_high_scales T Ksq ν huI huR hEnst hν,
   Turbulence.TurbulentFlow.raising_syncRate_lowers_whole_and_cells hdyn hsync⟩

/-- Collinear 1D mode support: all active modes (possibly including `k = 0`) lie along integer
    multiples `m • k₀` of a single wavevector axis `k₀ ∈ ℤ³` (1D parallel shear, Waleffe 1992). -/
def IsCollinearSupport (T : Triads.Truncation) (k₀ : Triads.WaveVec)
    (u : Triads.ModeField T) : Prop :=
  ∀ k : T.K, u k ≠ 0 → ∃ m : ℤ, k.1 = m • k₀

/-- Zero-mean collinear 1D shear: all active modes lie on strictly nonzero harmonics
    `k = m • k₀` (`m ≠ 0`) of a single axis `k₀ ∈ ℤ³` (Waleffe 1992). -/
def IsCollinearShear (T : Triads.Truncation) (k₀ : Triads.WaveVec)
    (u : Triads.ModeField T) : Prop :=
  ∀ k : T.K, u k ≠ 0 → ∃ m : ℤ, m ≠ 0 ∧ k.1 = m • k₀

lemma kDot_zsmul_left (m : ℤ) (k₀ : Triads.WaveVec) (v : Triads.Vec3C) :
    Triads.kDot (m • k₀) v = (m : ℂ) * Triads.kDot k₀ v := by
  unfold Triads.kDot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc]

lemma kDot_axis_eq_zero_of_incomp_zsmul {k₀ : Triads.WaveVec} {v : Triads.Vec3C}
    {m : ℤ} (hm : m ≠ 0) (hincomp : Triads.kDot (m • k₀) v = 0) :
    Triads.kDot k₀ v = 0 := by
  rw [kDot_zsmul_left] at hincomp
  exact (mul_eq_zero.mp hincomp).resolve_left (Int.cast_ne_zero.mpr hm)

/-- **Collinear 1D Shear Vanishing Advection (`N(u, v) = 0`)**:
    When a zero-mean solenoidal field `u` (`IsCollinearShear T k₀ u`) advects any collinearly
    supported field `v` (`IsCollinearSupport T k₀ v`), the quadratic Navier–Stokes nonlinearity
    vanishes identically (`Triads.navierQuad T u v = 0`). -/
theorem collinear_navierQuad_eq_zero (T : Triads.Truncation) (k₀ : Triads.WaveVec)
    {u v : Triads.ModeField T} (huI : Triads.IsIncomp T u)
    (huC : IsCollinearShear T k₀ u) (hvC : IsCollinearSupport T k₀ v) :
    Triads.navierQuad T u v = 0 := by
  ext k
  unfold Triads.navierQuad
  have hadv : Triads.advectRaw T u v k = 0 := by
    unfold Triads.advectRaw
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    split_ifs with hpq
    · by_cases hup : u p = 0
      · simp [hup, Triads.kDot_zero_right]
      · by_cases hvq : v q = 0
        · simp [hvq]
        · obtain ⟨m₁, hm₁, hp1⟩ := huC p hup
          obtain ⟨m₂, hq1⟩ := hvC q hvq
          have hp_incomp : Triads.kDot (m₁ • k₀) (u p) = 0 := by
            rw [← hp1]; exact huI p
          have haxis0 : Triads.kDot k₀ (u p) = 0 :=
            kDot_axis_eq_zero_of_incomp_zsmul hm₁ hp_incomp
          rw [hq1, kDot_zsmul_left, haxis0, mul_zero, mul_zero, zero_smul]
    · rfl
  rw [hadv, Triads.leray_zero]
  rfl

/-- **Collinear 1D Shear Zero Cascade (`scaleFlux = 0`)**:
    Even allowing an arbitrary `k = 0` uniform drift (`IsCollinearSupport T k₀ u`, `m ∈ ℤ`),
    every solenoidal real field supported on a single wavevector axis `ℤ • k₀` has
    **identically zero** scale-crossing energy flux `scaleFlux T Ksq u = 0` at all `Ksq`! -/
theorem collinear_scaleFlux_eq_zero (T : Triads.Truncation) (k₀ : Triads.WaveVec) (Ksq : ℤ)
    {u : Triads.ModeField T} (huI : Triads.IsIncomp T u) (huR : Triads.IsReal T u)
    (hcol : IsCollinearSupport T k₀ u) :
    scaleFlux T Ksq u = 0 := by
  rw [scaleFlux_eq_sum_closedTriads T Ksq huI huR]
  refine Finset.sum_eq_zero fun t ht => ?_
  have hpqr : t.1.1 + t.2.1.1 + t.2.2.1 = 0 := (Finset.mem_filter.mp ht).2
  by_cases hp0 : t.1.1 = 0
  · exact triadFluxTerm_eq_zero_of_zero_mode T Ksq huI hpqr (Or.inl hp0)
  · by_cases hup : u t.1 = 0
    · simp [triadFluxTerm, hup, Triads.kDot_zero_right]
    · by_cases huq : u t.2.1 = 0
      · unfold triadFluxTerm highPass
        split_ifs <;> simp [huq, Triads.cDot_zero_left]
      · obtain ⟨m₁, hp1⟩ := hcol t.1 hup
        obtain ⟨m₂, hq1⟩ := hcol t.2.1 huq
        have hm₁ : m₁ ≠ 0 := by
          intro hm0
          rw [hm0, zero_smul] at hp1
          exact hp0 hp1
        have hp_incomp : Triads.kDot (m₁ • k₀) (u t.1) = 0 := by
          rw [← hp1]; exact huI t.1
        have haxis0 : Triads.kDot k₀ (u t.1) = 0 :=
          kDot_axis_eq_zero_of_incomp_zsmul hm₁ hp_incomp
        unfold triadFluxTerm
        rw [hq1, kDot_zsmul_left, haxis0]
        simp

/-- **Collinear 1D Shear Separating-Test Null (`S = 0`)**:
    Any finite family of zero-mean collinear solenoidal basis fields (`IsCollinearShear T k₀`)
    produces identically zero polarized Navier–Stokes response slices against ANY three probe
    fields, hence `Whole.separatingTest (M 0) (M 1) (M 2) = 0` — in stark contrast to 3D `H1`
    turbulence where `Triads.galerkin_separatingTest_ne_zero` gives `S ≠ 0`! -/
theorem collinear_separatingTest_eq_zero (T : Triads.Truncation) (k₀ : Triads.WaveVec)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (basis : ι → Triads.SolenoidalRealSpace T)
    (probe : Fin 3 → Triads.ModeField T)
    (hbasis : ∀ i : ι, IsCollinearShear T k₀ (basis i).1) :
    let M : Fin 3 → Matrix ι ι ℝ :=
      fun r i j => (Triads.symTriForm T (basis i).1 (basis j).1 (probe r)).re
    Whole.separatingTest (M 0) (M 1) (M 2) = 0 := by
  intro M
  have hsupp : ∀ i : ι, IsCollinearSupport T k₀ (basis i).1 := by
    intro i k hk
    obtain ⟨m, _, hm⟩ := hbasis i k hk
    exact ⟨m, hm⟩
  have hM0 : ∀ r : Fin 3, M r = 0 := by
    intro r
    ext i j
    dsimp only [M]
    unfold Triads.symTriForm Triads.triForm
    rw [collinear_navierQuad_eq_zero T k₀ (basis i).2.1 (hbasis i) (hsupp j),
        collinear_navierQuad_eq_zero T k₀ (basis j).2.1 (hbasis j) (hsupp i)]
    simp [Triads.cDot_zero_right]
  rw [hM0 0, hM0 1, hM0 2]
  simp [Whole.separatingTest]

/-- Explicit physical hypothesis structure packaging an inertial-to-dissipation turbulent
    cascade regime on a finite truncation `flow : Hinge.Flow Cell`:
    - `Hinge.H1 flow` (active 3D triad `Triads.witnessK ⊆ flow.trunc.K` and Kolmogorov 1941
      spacetime cell resolution, Kolmogorov 1941),
    - an inertial cutoff `Ksq_inertial` with strictly positive forward triad cascade
      `0 < scaleFlux flow.trunc Ksq_inertial u` (Kolmogorov 1941; Kraichnan 1959; Waleffe 1992),
    - a dissipative cutoff `Ksq_dissip` where Navier–Stokes viscosity `flow.ν` dominates the
      flux-to-enstrophy ratio `scaleFlux / highEnstrophy < flow.ν` (Navier 1822; Stokes 1845). -/
structure InertialCascadeRegime {Cell : Type*} (flow : Hinge.Flow Cell) where
  /-- Hinge hypothesis `(H1)` witnessing 3D triangle content and K41 cell resolution. -/
  h1 : Hinge.H1 flow
  /-- Instantaneous solenoidal real velocity field realising the cascade snapshot. -/
  u : Triads.ModeField flow.trunc
  huI : Triads.IsIncomp flow.trunc u
  huR : Triads.IsReal flow.trunc u
  /-- Inertial-range wavenumber cutoff `Ksq_inertial` (Kolmogorov 1941; Kraichnan 1959). -/
  Ksq_inertial : ℤ
  /-- Forward inertial cascade postulate: net triad flux across `Ksq_inertial` is positive
      (Kolmogorov 1941; Waleffe 1992). -/
  forward_flux_pos : 0 < scaleFlux flow.trunc Ksq_inertial u
  /-- Dissipation-range wavenumber cutoff `Ksq_dissip` (Navier 1822; Stokes 1845). -/
  Ksq_dissip : ℤ
  dissip_enstrophy_pos : 0 < highEnstrophy flow.trunc Ksq_dissip u
  /-- Viscous clock dominance above `Ksq_dissip` (Navier 1822; Stokes 1845; Kolmogorov 1941). -/
  viscous_dominance :
    scaleFlux flow.trunc Ksq_dissip u / highEnstrophy flow.trunc Ksq_dissip u < flow.ν

/-- **Master Synthesis Theorem (`phase_cascade_synthesis`)**:
    Unifies the pure mathematical theorems `(P1)`–`(P4)` and the dynamical contrast between
    viscous-clocked 3D `H1` turbulence and phase-randomised, Gaussian, or 1D collinear flows:
    1. **(P1 & P4b)** Uniform torus translation averaging kills all nonzero single-mode entries
       and all open (`p + q + r ≠ 0`) cubic products,
    2. **(P2)** Closed triads (`p + q + r = 0`) survive torus translation averaging intact,
       bicoherence obeys `0 ≤ b² ≤ 1`, and `forward_flux_pos` forces a cross-cutoff closed
       triad with strictly positive forward energy transfer across `Ksq_inertial`,
    3. **(P4a)** Phase-randomised surrogates `(S1)` preserve `IsIncomp`, `IsReal`, every mode's
       `|û(k)|²`, and `fieldEnergy`, yet annihilate multi-mode expected cascade flux across
       `Ksq_inertial`,
    4. **(P4c)** There exists a sign-symmetric ensemble with the exact same spectrum `|û(k)|²`
       as `regime.u` and zero expected cascade at every scale,
    5. **(Viscous Clock vs Collinear Shear & H1)** Viscosity strictly damps net power above
       `Ksq_dissip` (`highScalePower < 0`), 3D `H1` response slices carry nonvanishing triangle
       content (`Whole.separatingTest ≠ 0`), and every 1D collinear shear basis collapses to
       `Whole.separatingTest = 0` and `scaleFlux = 0`. -/
theorem phase_cascade_synthesis {Cell : Type*} {flow : Hinge.Flow Cell}
    (regime : InertialCascadeRegime flow) :
    -- (1) P1 & P4b: single-mode and open-triple translation-average nulls
    (∀ (k : flow.trunc.K), k.1 ≠ 0 → ∀ j : Fin 3,
      torusAvg (fun s => Triads.translate flow.trunc s regime.u k j) = 0) ∧
    (∀ (p q r : flow.trunc.K), p.1 + q.1 + r.1 ≠ 0 → ∀ a b c : Fin 3,
      torusAvg (fun s =>
        Triads.translate flow.trunc s regime.u p a *
          Triads.translate flow.trunc s regime.u q b *
          Triads.translate flow.trunc s regime.u r c) = 0) ∧
    -- (2) P2 & P3: coherent cross-cutoff closed triad witnessing forward cascade
    (∃ t ∈ Triads.closedTriads flow.trunc,
      t.1.1 + t.2.1.1 + t.2.2.1 = 0 ∧
      Triads.waveNormSq t.2.2.1 ≤ regime.Ksq_inertial ∧
      regime.Ksq_inertial < Triads.waveNormSq t.2.1.1 ∧
      0 < triadFluxTerm flow.trunc regime.Ksq_inertial regime.u t) ∧
    -- (3) P4a: phase-randomised surrogates preserve exact spectrum yet have zero expected flux
    (∀ ξ : flow.trunc.K → ℝ,
      fieldEnergy flow.trunc (phaseSurrogate flow.trunc ξ regime.u) =
        fieldEnergy flow.trunc regime.u ∧
      multiPhaseAvg (allModesList flow.trunc)
        (fun η => scaleFlux flow.trunc regime.Ksq_inertial
          (phaseSurrogate flow.trunc η regime.u)) ξ = 0) ∧
    -- (4) P4c: spectrum-matched sign-symmetric ensemble has zero cascade at every scale
    (∃ E : SignSymmetricEnsemble flow.trunc Bool,
      (∀ k : flow.trunc.K, E.expect (fun v => modeNormSq (v k)) = modeNormSq (regime.u k)) ∧
      (∀ Ksq : ℤ, E.expect (scaleFlux flow.trunc Ksq) = 0)) ∧
    -- (5) Viscous high-scale damping + 3D H1 `S ≠ 0` vs 1D collinear `S = 0` contrast
    highScalePower flow.trunc regime.Ksq_dissip flow.ν regime.u < 0 ∧
    Whole.separatingTest
      (Triads.nsSlicesR flow.trunc 0)
      (Triads.nsSlicesR flow.trunc 1)
      (Triads.nsSlicesR flow.trunc 2) ≠ 0 ∧
    (∀ (k₀ : Triads.WaveVec) (basis : Fin 2 → Triads.SolenoidalRealSpace flow.trunc)
       (probe : Fin 3 → Triads.ModeField flow.trunc),
       (∀ i : Fin 2, IsCollinearShear flow.trunc k₀ (basis i).1) →
       let M : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
         fun r i j => (Triads.symTriForm flow.trunc (basis i).1 (basis j).1 (probe r)).re
       Whole.separatingTest (M 0) (M 1) (M 2) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk j
    exact torusAvg_single_mode_eq_zero flow.trunc regime.u hk j
  · intro p q r hpqr a b c
    exact torusAvg_open_triple_eq_zero flow.trunc regime.u regime.u regime.u hpqr a b c
  · exact forward_cascade_exists_coherent_triad flow.trunc regime.Ksq_inertial
      regime.huI regime.huR regime.forward_flux_pos
  · intro ξ
    exact ⟨phaseSurrogate_fieldEnergy flow.trunc ξ regime.u,
      phaseSurrogate_scaleFlux_expectation_zero flow.trunc regime.Ksq_inertial
        regime.huI regime.huR ξ⟩
  · obtain ⟨E, hspec, _, hflux⟩ :=
      exists_signSymmetric_same_spectrum_zero_cascade flow.trunc regime.huI regime.huR
    exact ⟨E, hspec, hflux⟩
  · exact viscous_clock_damps_high_scales flow.trunc regime.Ksq_dissip flow.ν
      regime.huI regime.huR regime.dissip_enstrophy_pos regime.viscous_dominance
  · exact regime.h1.separatingTest_ne_zero
  · intro k₀ basis probe hbasis
    exact collinear_separatingTest_eq_zero flow.trunc k₀ basis probe hbasis

end ViscousBalanceAndCollinearContrast

end Unification.PhaseCascade

#print axioms Unification.PhaseCascade.cDot_vecConj_self
#print axioms Unification.PhaseCascade.cDot_vecConj_self_re
#print axioms Unification.PhaseCascade.normSq_exp_I_mul_real
#print axioms Unification.PhaseCascade.modeNormSq_nonneg
#print axioms Unification.PhaseCascade.modeNormSq_zero
#print axioms Unification.PhaseCascade.modeNormSq_eq_zero_iff
#print axioms Unification.PhaseCascade.modeNormSq_neg
#print axioms Unification.PhaseCascade.modeNormSq_vecConj
#print axioms Unification.PhaseCascade.modeNormSq_smul
#print axioms Unification.PhaseCascade.modeNormSq_phaseFactor
#print axioms Unification.PhaseCascade.fieldEnergy_nonneg
#print axioms Unification.PhaseCascade.fieldEnergy_zero
#print axioms Unification.PhaseCascade.fieldEnergy_eq_zero_iff
#print axioms Unification.PhaseCascade.fieldEnergy_translate_invariant
#print axioms Unification.PhaseCascade.lowPass_add_highPass
#print axioms Unification.PhaseCascade.lowPass_neg_field
#print axioms Unification.PhaseCascade.highPass_neg_field
#print axioms Unification.PhaseCascade.lowPass_isIncomp
#print axioms Unification.PhaseCascade.highPass_isIncomp
#print axioms Unification.PhaseCascade.lowPass_isReal
#print axioms Unification.PhaseCascade.highPass_isReal
#print axioms Unification.PhaseCascade.lowPass_translate_comm
#print axioms Unification.PhaseCascade.highPass_translate_comm
#print axioms Unification.PhaseCascade.fieldEnergy_eq_low_add_high
#print axioms Unification.PhaseCascade.triForm_add_slot2
#print axioms Unification.PhaseCascade.triForm_add_slot3
#print axioms Unification.PhaseCascade.navierQuad_neg_left
#print axioms Unification.PhaseCascade.navierQuad_neg_right
#print axioms Unification.PhaseCascade.triForm_neg_slot1
#print axioms Unification.PhaseCascade.triForm_neg_slot2
#print axioms Unification.PhaseCascade.triForm_neg_slot3
#print axioms Unification.PhaseCascade.scaleFlux_translate_invariant
#print axioms Unification.PhaseCascade.scaleFlux_add_highFlux_eq_zero
#print axioms Unification.PhaseCascade.intraLow_triForm_eq_zero
#print axioms Unification.PhaseCascade.intraHigh_triForm_eq_zero
#print axioms Unification.PhaseCascade.scaleFlux_eq_cross_transfer
#print axioms Unification.PhaseCascade.two_pi_complex_ne_zero
#print axioms Unification.PhaseCascade.circleAvg_const
#print axioms Unification.PhaseCascade.circleAvg_zero
#print axioms Unification.PhaseCascade.circleAvg_const_mul
#print axioms Unification.PhaseCascade.circleAvg_mul_const
#print axioms Unification.PhaseCascade.torusAvg_const
#print axioms Unification.PhaseCascade.torusAvg_const_mul
#print axioms Unification.PhaseCascade.torusAvg_mul_const
#print axioms Unification.PhaseCascade.circleAvg_exp_int
#print axioms Unification.PhaseCascade.torusAvg_phaseFactor
#print axioms Unification.PhaseCascade.torusAvg_single_mode_eq_zero
#print axioms Unification.PhaseCascade.torusAvg_open_triple_eq_zero
#print axioms Unification.PhaseCascade.torusAvg_closed_triad_eq
#print axioms Unification.PhaseCascade.torusAvg_triForm_eq
#print axioms Unification.PhaseCascade.bicoherence_lagrange_identity
#print axioms Unification.PhaseCascade.normSq_sum_mul_le
#print axioms Unification.PhaseCascade.bicoherenceSq_nonneg
#print axioms Unification.PhaseCascade.bicoherenceSq_le_one
#print axioms Unification.PhaseCascade.triadFluxTerm_eq_zero_of_q_le
#print axioms Unification.PhaseCascade.triadFluxTerm_eq_zero_of_r_gt
#print axioms Unification.PhaseCascade.scaleFlux_eq_sum_closedTriads
#print axioms Unification.PhaseCascade.forward_cascade_exists_coherent_triad
#print axioms Unification.PhaseCascade.isPosWave_zero
#print axioms Unification.PhaseCascade.isPosWave_not_both
#print axioms Unification.PhaseCascade.isPosWave_neg_of_ne_zero
#print axioms Unification.PhaseCascade.ne_zero_iff_pos_or_neg
#print axioms Unification.PhaseCascade.posRep_neg
#print axioms Unification.PhaseCascade.isPosWave_posRep
#print axioms Unification.PhaseCascade.posRep_eq_iff
#print axioms Unification.PhaseCascade.waveSign_zero
#print axioms Unification.PhaseCascade.waveSign_neg
#print axioms Unification.PhaseCascade.waveSign_ne_zero_of_ne_zero
#print axioms Unification.PhaseCascade.phaseSurrogate_eq_surrogateFactor
#print axioms Unification.PhaseCascade.surrogateFactor_neg_eq_conj
#print axioms Unification.PhaseCascade.surrogateFactor_normSq_eq_one
#print axioms Unification.PhaseCascade.phaseSurrogate_isIncomp
#print axioms Unification.PhaseCascade.phaseSurrogate_isReal
#print axioms Unification.PhaseCascade.phaseSurrogate_modeNormSq
#print axioms Unification.PhaseCascade.phaseSurrogate_fieldEnergy
#print axioms Unification.PhaseCascade.phaseSurrogate_lowPass_comm
#print axioms Unification.PhaseCascade.phaseSurrogate_highPass_comm
#print axioms Unification.PhaseCascade.phaseSurrogate_single_mode_circleAvg_zero
#print axioms Unification.PhaseCascade.closed_triad_nonzero_phaseWeight_ne_zero
#print axioms Unification.PhaseCascade.surrogateFactor_update_mul_three
#print axioms Unification.PhaseCascade.phaseSurrogate_closed_triad_circleAvg_zero
#print axioms Unification.PhaseCascade.triadFluxTerm_eq_zero_of_zero_mode
#print axioms Unification.PhaseCascade.realCircleAvg_const
#print axioms Unification.PhaseCascade.realCircleAvg_re_exp_int
#print axioms Unification.PhaseCascade.modeWave_continuous_update
#print axioms Unification.PhaseCascade.realCircleAvg_modeWave_update
#print axioms Unification.PhaseCascade.multiPhaseAvg_sum_modeWave
#print axioms Unification.PhaseCascade.mem_allModesList
#print axioms Unification.PhaseCascade.phaseSurrogate_scaleFlux_expectation_zero
#print axioms Unification.PhaseCascade.triForm_neg_all
#print axioms Unification.PhaseCascade.scaleFlux_neg
#print axioms Unification.PhaseCascade.fieldEnergy_neg
#print axioms Unification.PhaseCascade.rademacherSurrogate_scaleFlux_cubeMean_zero
#print axioms Unification.PhaseCascade.SignSymmetricEnsemble.expect_odd_eq_zero
#print axioms Unification.PhaseCascade.signSymmetric_expected_scaleFlux_eq_zero
#print axioms Unification.PhaseCascade.signSymmetric_expected_triForm_eq_zero
#print axioms Unification.PhaseCascade.exists_signSymmetric_same_spectrum_zero_cascade
#print axioms Unification.PhaseCascade.waveNormSq_nonneg
#print axioms Unification.PhaseCascade.highEnstrophy_nonneg
#print axioms Unification.PhaseCascade.viscous_highScale_power_identity
#print axioms Unification.PhaseCascade.highScalePower_eq
#print axioms Unification.PhaseCascade.viscous_clock_damps_high_scales
#print axioms Unification.PhaseCascade.viscous_clock_damps_and_lowers_cells
#print axioms Unification.PhaseCascade.kDot_zsmul_left
#print axioms Unification.PhaseCascade.kDot_axis_eq_zero_of_incomp_zsmul
#print axioms Unification.PhaseCascade.collinear_navierQuad_eq_zero
#print axioms Unification.PhaseCascade.collinear_scaleFlux_eq_zero
#print axioms Unification.PhaseCascade.collinear_separatingTest_eq_zero
#print axioms Unification.PhaseCascade.phase_cascade_synthesis
