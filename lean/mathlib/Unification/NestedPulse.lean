import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Unification.AlignmentArrow
import Unification.Landauer
import Unification.OrderParameter
import Unification.RecordPrice
import Unification.TimeFromReversibleWhole

/-!
# Nested Oscillation Pulses, Dimensional Squeeze, and Slow-Band Time Grain

This module extends `Unification.AlignmentArrow` to a multi-band nested oscillator hierarchy
(physical identification with multi-band biological/neural rhythms is a CONJECTURE):
low-to-high frequency bands `f_b = f_0 * q^b` (`q > 1` integer), coupled within each band by
attractive Kuramoto coupling `K_b > 0` and across adjacent bands by `q : 1` harmonic
phase-amplitude coupling `J_e > 0` reading the `q`-th harmonic of slow band `b` against the phase
and coherence amplitude of fast band `b + 1`.

**Only presupposition:** oscillators attract in phase (`K_b > 0`, `J_e > 0`).

## Main results

1. **Nested hierarchy and maximal contraction at the pulse (`nested_contraction_rate`,
   `nested_gradient_form`, `contractionRate_max_iff_jointPulse`):**
   For `M` bands with `N_b ≥ 1` oscillators in band `b`, total phase-space contraction rate
   `-div F(θ)` computed from Mathlib's `deriv` equals
   `∑ b, K_b (N_b r_b² - 1) + ∑ e, (1 + q²) J_e C_e(θ)`,
   where `C_e(θ) = Re(Z_q(θ_b) · conj(Z_1(θ_{b+1})))` is the cross-band phase-amplitude coupling
   coherence. Under `K_b > 0` and `J_e > 0`, contraction is globally maximised **exactly** at the
   joint alignment event `JointPulse q θ` (all bands fully coherent `r_b = 1` with commensurate
   phases across bands at ratio `q`).
2. **Pulse is the dimensional squeeze (`hasDerivAt_nestedField_dir`, `nestedQuadForm_eq`,
   `pulse_dimensional_squeeze`, `pulse_ker_dim_eq_one`):**
   Using the exact Gateaux linearization `nestedLin q K J θ` of `nestedField`:
   - At the pulse (`JointPulse q θ`), all `(∑ N_b) - M` intra-band relative phase directions
     strictly contract, leaving a complement of dimension `M` (one collective phase per band);
     every non-contracting subspace (including `ker L`) has dimension `≤ M`, and with `J_e > 0`
     the exact neutral kernel collapses to dimension `1 ≤ M` (the single locked commensurate mode).
   - Between pulses (incoherent splay configuration `θ_{b,j} = 2π j / N_b` with `2 ≤ N_b` and
     `¬ (N_b ∣ q)`), contraction vanishes on a subspace of dimension `≥ (∑ N_b) - 2(M - 1)`, so
     the complement of any strictly contracting subspace has dimension `≥ (∑ N_b) - 2(M - 1)`
     (and `finrank (ker L) ≥ (∑ N_b) - (2M + 2(M - 1)) ~ ∑ N_b`).
3. **Each pulse is an erasure event (`pulse_cutTime_advance_and_heat`,
   `pulse_squeeze_bits_from_fast_bands`, `nested_liouville_export`, `nested_cutTime_heat_rate`,
   `pulse_erased_phases_to_whole`):**
   Reusing `TimeFromReversibleWhole.cutTime`, `landauer_per_merge`, `erased_goes_to_whole`, and
   `AlignmentArrow`: merging `K_merge` phase configurations at a pulse advances `cutTime` by at
   least `log₂ K_merge`, dissipates heat `≥ k_B T ln 2 · log₂ K_merge` (`≥ k_B T ln 2` per merged
   bit), and exports erased distinctions to the unread reversible whole. In the continuous
   Liouville/registrar form, the heat rate peaks at `k_B T (∑ K_b (N_b - 1) + ∑ (1 + q²) J_e)`
   at the pulse.
4. **Pulse rate set by the slowest band (`commensurate_recurrence_iff`,
   `commensurate_min_period`, `commensurate_pulse_recurrence_iff`,
   `fast_band_cycles_per_slow_pulse`, `slow_pulse_grain_and_fast_info`):**
   For idealised commensurate frequencies `f_b = f_0 * q^b` (`f_0 > 0`, `q > 1`), exact joint
   phase return (and joint pulse recurrence with intra-band commensurate detuning) occurs **iff**
   `t = k / f_0` (`k : ℤ`), fixing the minimal positive pulse period to `1 / f_0` (the slow band's
   grain), while band `b` completes `q^b` cycles per pulse and the fast bands supply
   `∑_{b > 0} (N_b - 1)` squeezed relative degrees of freedom at each pulse.
5. **Countermodels (`zero_band_coupling_breaks_pulse`, `zero_slow_coupling_breaks_pulse_with_pac`,
   `incommensurate_no_exact_recurrence`, `sqrt_two_incommensurate_no_recurrence`):**
   Setting `K_{b₀} = 0` in any band eliminates that band's contraction, leaves its `N_{b₀} - 1`
   relative directions uncontracted (when decoupled from cross-band input), and even with `J > 0`
   at `b₀ = 0` (`q ≥ 2`) allows an incoherent state to achieve `maxContractionRate`; irrational
   frequency ratios (`Irrational α`, witnessed by `√2`) give no exact recurrence of joint
   alignment for any `t ≠ 0`.
-/

namespace Unification.NestedPulse

open Finset Filter
open scoped BigOperators Topology

/-! ### Section 1: Nested Hierarchy, Cross-Band PAC, and Exact Contraction Rate -/

section Hierarchy

/-- Total number of phase oscillators across all `M` nested bands: `∑ b, N b`. -/
def totalOscillators {M : ℕ} (N : Fin M → ℕ) : ℕ :=
  ∑ b : Fin M, N b

/-- State space of a nested oscillator hierarchy: a phase `θ b i : ℝ` for each band `b : Fin M`
and oscillator `i : Fin (N b)`. -/
abbrev NestedPhase {M : ℕ} (N : Fin M → ℕ) : Type :=
  (b : Fin M) → Fin (N b) → ℝ

/-- Nominal frequency of band `b` in a `q`-nested hierarchy: `f_b = f_0 * q^b`. -/
def bandFreq {M : ℕ} (f₀ : ℝ) (q : ℕ) (b : Fin M) : ℝ :=
  f₀ * ((q : ℝ) ^ b.val)

/-- Nominal angular frequency of band `b`: `ω_b = 2π f_0 q^b`. -/
noncomputable def bandAngularFreq {M : ℕ} (f₀ : ℝ) (q : ℕ) (b : Fin M) : ℝ :=
  2 * Real.pi * bandFreq f₀ q b

/-- Lower (slower) band endpoint of cross-band edge `e : Fin (M - 1)`. -/
def bandLo {M : ℕ} (e : Fin (M - 1)) : Fin M :=
  ⟨e.val, by omega⟩

/-- Upper (faster) band endpoint of cross-band edge `e : Fin (M - 1)`. -/
def bandHi {M : ℕ} (e : Fin (M - 1)) : Fin M :=
  ⟨e.val + 1, by omega⟩

theorem bandLo_ne_bandHi {M : ℕ} (e : Fin (M - 1)) : bandLo e ≠ bandHi e := by
  intro h
  have hv := congrArg Fin.val h
  simp [bandLo, bandHi] at hv

theorem bandLo_injective {M : ℕ} : Function.Injective (@bandLo M) := by
  intro e₁ e₂ h
  have hv := congrArg Fin.val h
  exact Fin.ext hv

theorem bandHi_injective {M : ℕ} : Function.Injective (@bandHi M) := by
  intro e₁ e₂ h
  have hv := congrArg Fin.val h
  simp [bandHi] at hv
  exact Fin.ext hv

/-- The `q`-th harmonic complex order parameter of a single band:
`Z_q(θ) = (1 / N) ∑_j exp(i q θ_j)`. -/
noncomputable def harmonicOrderParam {N : ℕ} (q : ℕ) (θ : Fin N → ℝ) : ℂ :=
  ((1 : ℂ) / (N : ℂ)) * ∑ j : Fin N, Complex.exp (Complex.I * (((q : ℝ) * θ j : ℝ) : ℂ))

/-- Cross-band `q : 1` phase-amplitude coupling coherence on adjacent edge `e`
connecting slow band `b = bandLo e` and fast band `b' = bandHi e`:
`C_e(θ) = (1 / (N_b N_{b'})) ∑_j ∑_k cos(q θ_{b,j} - θ_{b',k})`. -/
noncomputable def crossBandCoherence {M : ℕ} {N : Fin M → ℕ} (q : ℕ)
    (θ : NestedPhase N) (e : Fin (M - 1)) : ℝ :=
  (1 / ((N (bandLo e) : ℝ) * (N (bandHi e) : ℝ))) *
    ∑ j : Fin (N (bandLo e)), ∑ k : Fin (N (bandHi e)),
      Real.cos ((q : ℝ) * θ (bandLo e) j - θ (bandHi e) k)

/-- Exact complex phase-amplitude identity:
`C_e(θ) = Re(Z_q(θ_b) · conj(Z_1(θ_{b+1})))`.
Thus `C_e` couples the `q`-th harmonic phase of slow band `b` with the complex order parameter
(amplitude `r_{b+1}` and mean phase `ψ_{b+1}`) of fast band `b + 1`. -/
theorem crossBandCoherence_eq_re {M : ℕ} {N : Fin M → ℕ} (hN : ∀ b, 1 ≤ N b)
    (q : ℕ) (θ : NestedPhase N) (e : Fin (M - 1)) :
    crossBandCoherence q θ e =
      (harmonicOrderParam q (θ (bandLo e)) *
        starRingEnd ℂ (AlignmentArrow.complexOrderParam (θ (bandHi e)))).re := by
  set b := bandLo e
  set b' := bandHi e
  have hNb : (N b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hN b; omega)
  have hNb' : (N b' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hN b'; omega)
  let Zq : ℂ := ∑ j : Fin (N b), Complex.exp (Complex.I * (((q : ℝ) * θ b j : ℝ) : ℂ))
  let Z1 : ℂ := ∑ k : Fin (N b'), Complex.exp (Complex.I * (θ b' k : ℂ))
  have hZq := AlignmentArrow.sum_exp_re_im (fun j : Fin (N b) => (q : ℝ) * θ b j)
  have hZ1 := AlignmentArrow.sum_exp_re_im (θ b')
  have hre : (Zq * starRingEnd ℂ Z1).re =
      ∑ j : Fin (N b), ∑ k : Fin (N b'), Real.cos ((q : ℝ) * θ b j - θ b' k) := by
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    rw [hZq.1, hZq.2, hZ1.1, hZ1.2]
    have h1 :
        (∑ j : Fin (N b), Real.cos ((q : ℝ) * θ b j)) * (∑ k : Fin (N b'), Real.cos (θ b' k)) -
          (∑ j : Fin (N b), Real.sin ((q : ℝ) * θ b j)) * (-(∑ k : Fin (N b'), Real.sin (θ b' k))) =
        (∑ j : Fin (N b), Real.cos ((q : ℝ) * θ b j)) * (∑ k : Fin (N b'), Real.cos (θ b' k)) +
          (∑ j : Fin (N b), Real.sin ((q : ℝ) * θ b j)) * (∑ k : Fin (N b'), Real.sin (θ b' k)) := by
      ring
    rw [h1, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.cos_sub]
  have hmul :
      harmonicOrderParam q (θ b) * starRingEnd ℂ (AlignmentArrow.complexOrderParam (θ b')) =
        (((1 / ((N b : ℝ) * (N b' : ℝ)) : ℝ) : ℂ)) * (Zq * starRingEnd ℂ Z1) := by
    unfold harmonicOrderParam AlignmentArrow.complexOrderParam
    dsimp only [Zq, Z1]
    simp only [map_mul, map_div₀, map_one, Complex.conj_natCast]
    push_cast
    ring
  rw [hmul, Complex.re_ofReal_mul, hre]
  rfl

/-- Amplitude modulation bound for cross-band PAC:
`|C_e(θ)| ≤ ‖Z_q(θ_b)‖ * r_{b+1} ≤ r_{b+1}`. -/
theorem abs_crossBandCoherence_le {M : ℕ} {N : Fin M → ℕ} (hN : ∀ b, 1 ≤ N b)
    (q : ℕ) (θ : NestedPhase N) (e : Fin (M - 1)) :
    |crossBandCoherence q θ e| ≤
      ‖harmonicOrderParam q (θ (bandLo e))‖ * OrderParameter.orderParameter (θ (bandHi e)) ∧
    |crossBandCoherence q θ e| ≤ OrderParameter.orderParameter (θ (bandHi e)) := by
  have h1 :
      |crossBandCoherence q θ e| ≤
        ‖harmonicOrderParam q (θ (bandLo e))‖ * OrderParameter.orderParameter (θ (bandHi e)) := by
    rw [crossBandCoherence_eq_re hN]
    calc
      |(harmonicOrderParam q (θ (bandLo e)) *
          starRingEnd ℂ (AlignmentArrow.complexOrderParam (θ (bandHi e)))).re|
          ≤ ‖harmonicOrderParam q (θ (bandLo e)) *
              starRingEnd ℂ (AlignmentArrow.complexOrderParam (θ (bandHi e)))‖ :=
            Complex.abs_re_le_norm _
      _ = ‖harmonicOrderParam q (θ (bandLo e))‖ *
            ‖AlignmentArrow.complexOrderParam (θ (bandHi e))‖ := by
            rw [norm_mul, Complex.norm_conj]
      _ = ‖harmonicOrderParam q (θ (bandLo e))‖ *
            OrderParameter.orderParameter (θ (bandHi e)) := by
            rw [AlignmentArrow.norm_complexOrderParam_eq]
  have hZq_le : ‖harmonicOrderParam q (θ (bandLo e))‖ ≤ 1 := by
    have hEq : ‖harmonicOrderParam q (θ (bandLo e))‖ =
        OrderParameter.orderParameter (fun j => (q : ℝ) * θ (bandLo e) j) := by
      unfold harmonicOrderParam OrderParameter.orderParameter
      rw [one_div, inv_mul_eq_div]
    rw [hEq]
    exact OrderParameter.order_le_one (Nat.succ_le_iff.mp (hN (bandLo e))) _
  have hr_nonneg : 0 ≤ OrderParameter.orderParameter (θ (bandHi e)) := norm_nonneg _
  exact ⟨h1, h1.trans (by nlinarith)⟩

/-- Upper bound `crossBandCoherence q θ e ≤ 1` for every configuration `θ`. -/
theorem crossBandCoherence_le_one {M : ℕ} {N : Fin M → ℕ} (hN : ∀ b, 1 ≤ N b)
    (q : ℕ) (θ : NestedPhase N) (e : Fin (M - 1)) :
    crossBandCoherence q θ e ≤ 1 := by
  have hle := (abs_crossBandCoherence_le hN q θ e).2
  have hr1 : OrderParameter.orderParameter (θ (bandHi e)) ≤ 1 :=
    OrderParameter.order_le_one (Nat.succ_le_iff.mp (hN (bandHi e))) _
  exact (le_abs_self _).trans (hle.trans hr1)

/-- Helper: `cos(a - b) = 1 ↔ exp(i a) = exp(i b)`. -/
theorem cos_sub_eq_one_iff_exp_eq (a b : ℝ) :
    Real.cos (a - b) = 1 ↔
      Complex.exp (Complex.I * (a : ℂ)) = Complex.exp (Complex.I * (b : ℂ)) := by
  constructor
  · intro hcos
    have hsin0 : Real.sin (a - b) = 0 := by
      have hsq := Real.sin_sq_add_cos_sq (a - b)
      rw [hcos, one_pow] at hsq
      nlinarith
    have hexp1 : Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) = 1 := by
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin0]
      simp
    have hmul : Complex.exp (Complex.I * (a : ℂ)) =
        Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) * Complex.exp (Complex.I * (b : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hmul, hexp1, one_mul]
  · intro hexp
    have hdiv : Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) = 1 := by
      have hne : Complex.exp (Complex.I * (b : ℂ)) ≠ 0 := Complex.exp_ne_zero _
      have hmul : Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (b : ℂ)) = Complex.exp (Complex.I * (b : ℂ)) := by
        rw [← Complex.exp_add]
        have harg : Complex.I * ((a - b : ℝ) : ℂ) + Complex.I * (b : ℂ) =
            Complex.I * (a : ℂ) := by push_cast; ring
        rw [harg, hexp]
      exact mul_right_cancel₀ hne (by simpa using hmul)
    have hre : (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ))).re = Real.cos (a - b) := by
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero]
      ring
    rw [hdiv, Complex.one_re] at hre
    exact hre.symm

/-- Cross-band coherence equals `1` iff every pair `(j, k)` across bands `b` and `b + 1` is
commensurately locked at ratio `q`: `cos(q θ_{b,j} - θ_{b+1,k}) = 1`, equivalently
`exp(i q θ_{b,j}) = exp(i θ_{b+1,k})`. -/
theorem crossBandCoherence_eq_one_iff {M : ℕ} {N : Fin M → ℕ} (hN : ∀ b, 1 ≤ N b)
    (q : ℕ) (θ : NestedPhase N) (e : Fin (M - 1)) :
    (crossBandCoherence q θ e = 1 ↔
      ∀ j : Fin (N (bandLo e)), ∀ k : Fin (N (bandHi e)),
        Real.cos ((q : ℝ) * θ (bandLo e) j - θ (bandHi e) k) = 1) ∧
    (crossBandCoherence q θ e = 1 ↔
      ∀ j : Fin (N (bandLo e)), ∀ k : Fin (N (bandHi e)),
        Complex.exp (Complex.I * (((q : ℝ) * θ (bandLo e) j : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (θ (bandHi e) k : ℂ))) := by
  set b := bandLo e
  set b' := bandHi e
  have hNbPos : (0 : ℝ) < (N b : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp (hN b))
  have hNb'Pos : (0 : ℝ) < (N b' : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp (hN b'))
  have hprodPos : (0 : ℝ) < (N b : ℝ) * (N b' : ℝ) := mul_pos hNbPos hNb'Pos
  have h1 :
      crossBandCoherence q θ e = 1 ↔
        ∀ j : Fin (N b), ∀ k : Fin (N b'),
          Real.cos ((q : ℝ) * θ b j - θ b' k) = 1 := by
    constructor
    · intro hEq
      have hsum :
          ∑ j : Fin (N b), ∑ k : Fin (N b'), Real.cos ((q : ℝ) * θ b j - θ b' k) =
            (N b : ℝ) * (N b' : ℝ) := by
        have hEq' :
            (1 / ((N b : ℝ) * (N b' : ℝ))) *
              ∑ j : Fin (N b), ∑ k : Fin (N b'), Real.cos ((q : ℝ) * θ b j - θ b' k) = 1 := hEq
        field_simp [hprodPos.ne'] at hEq'
        linarith
      have hdiff :
          ∑ j : Fin (N b), ∑ k : Fin (N b'), (1 - Real.cos ((q : ℝ) * θ b j - θ b' k)) = 0 := by
        simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
        rw [hsum]
        ring
      intro j k
      have houter : ∀ a ∈ (Finset.univ : Finset (Fin (N b))),
          ∑ c : Fin (N b'), (1 - Real.cos ((q : ℝ) * θ b a - θ b' c)) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
          Finset.sum_nonneg fun c _ => sub_nonneg.mpr (Real.cos_le_one _)).mp hdiff
      have hinner : ∀ c ∈ (Finset.univ : Finset (Fin (N b'))),
          1 - Real.cos ((q : ℝ) * θ b j - θ b' c) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun c _ =>
          sub_nonneg.mpr (Real.cos_le_one _)).mp (houter j (Finset.mem_univ j))
      linarith [hinner k (Finset.mem_univ k)]
    · intro hcos
      change (1 / ((N b : ℝ) * (N b' : ℝ))) *
        ∑ j : Fin (N b), ∑ k : Fin (N b'), Real.cos ((q : ℝ) * θ b j - θ b' k) = 1
      simp only [hcos, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp [hprodPos.ne']
  refine ⟨h1, h1.trans ?_⟩
  constructor
  · intro h j k
    exact (cos_sub_eq_one_iff_exp_eq _ _).mp (h j k)
  · intro h j k
    exact (cos_sub_eq_one_iff_exp_eq _ _).mpr (h j k)

/-- Incoming cross-band phase-amplitude coupling force on oscillator `(b, i)` from the slower
adjacent band `b - 1` read at harmonic ratio `q`. -/
noncomputable def crossIncoming {M : ℕ} {N : Fin M → ℕ} (q : ℕ) (J : Fin (M - 1) → ℝ)
    (θ : NestedPhase N) (b : Fin M) (i : Fin (N b)) : ℝ :=
  if hb : 0 < b.val then
    let e : Fin (M - 1) := ⟨b.val - 1, by omega⟩
    let bLo : Fin M := ⟨b.val - 1, by omega⟩
    (J e / ((N bLo : ℝ) * (N b : ℝ))) *
      ∑ j : Fin (N bLo), Real.sin ((q : ℝ) * θ bLo j - θ b i)
  else 0

/-- Outgoing cross-band phase-amplitude coupling reaction on oscillator `(b, i)` from the faster
adjacent band `b + 1` read at harmonic ratio `q`. -/
noncomputable def crossOutgoing {M : ℕ} {N : Fin M → ℕ} (q : ℕ) (J : Fin (M - 1) → ℝ)
    (θ : NestedPhase N) (b : Fin M) (i : Fin (N b)) : ℝ :=
  if hb : b.val + 1 < M then
    let e : Fin (M - 1) := ⟨b.val, by omega⟩
    let bHi : Fin M := ⟨b.val + 1, by omega⟩
    ((q : ℝ) * J e / ((N b : ℝ) * (N bHi : ℝ))) *
      ∑ k : Fin (N bHi), Real.sin (θ bHi k - (q : ℝ) * θ b i)
  else 0

/-- Full nested Kuramoto + cross-band `q : 1` PAC vector field:
`F_{b,i}(θ) = ω_{b,i} + (K_b / N_b) ∑_j sin(θ_{b,j} - θ_{b,i}) + crossIncoming + crossOutgoing`. -/
noncomputable def nestedField {M : ℕ} {N : Fin M → ℕ} (q : ℕ) (K : Fin M → ℝ)
    (J : Fin (M - 1) → ℝ) (ω : NestedPhase N) (θ : NestedPhase N)
    (b : Fin M) (i : Fin (N b)) : ℝ :=
  AlignmentArrow.kuramotoField (K b) (ω b) (θ b) i +
    crossIncoming q J θ b i + crossOutgoing q J θ b i

/-- Joint coherence potential for the nested oscillator hierarchy:
`U(θ) = ∑_b U_b(θ_b) - ∑_e J_e C_e(θ)`. -/
noncomputable def nestedPotential {M : ℕ} {N : Fin M → ℕ} (q : ℕ)
    (K : Fin M → ℝ) (J : Fin (M - 1) → ℝ) (θ : NestedPhase N) : ℝ :=
  (∑ b : Fin M, AlignmentArrow.kuramotoPotential (K b) (θ b)) -
    ∑ e : Fin (M - 1), J e * crossBandCoherence q θ e

/-- Single-coordinate update of oscillator `i` in band `b` to phase `x`. -/
noncomputable def nestedUpdate {M : ℕ} {N : Fin M → ℕ} (θ : NestedPhase N)
    (b : Fin M) (i : Fin (N b)) (x : ℝ) : NestedPhase N :=
  Function.update θ b (Function.update (θ b) i x)

theorem nestedUpdate_self {M : ℕ} {N : Fin M → ℕ} (θ : NestedPhase N)
    (b : Fin M) (i : Fin (N b)) (x : ℝ) :
    nestedUpdate θ b i x b = Function.update (θ b) i x := by
  simp [nestedUpdate]

theorem nestedUpdate_of_ne {M : ℕ} {N : Fin M → ℕ} (θ : NestedPhase N)
    {b b' : Fin M} (hbb' : b' ≠ b) (i : Fin (N b)) (x : ℝ) :
    nestedUpdate θ b i x b' = θ b' := by
  simp [nestedUpdate, Function.update_of_ne hbb']

/-- Coordinate partial derivative `∂f/∂θ_{b,i}` evaluated at `θ`. -/
noncomputable def nestedPartialDeriv {M : ℕ} {N : Fin M → ℕ} (f : NestedPhase N → ℝ)
    (b : Fin M) (i : Fin (N b)) (θ : NestedPhase N) : ℝ :=
  deriv (fun x : ℝ => f (nestedUpdate θ b i x)) (θ b i)

/-- Total phase-space divergence `∑_b ∑_i ∂F_{b,i}/∂θ_{b,i}` across all `M` bands. -/
noncomputable def nestedDiv {M : ℕ} {N : Fin M → ℕ}
    (F : NestedPhase N → NestedPhase N) (θ : NestedPhase N) : ℝ :=
  ∑ b : Fin M, ∑ i : Fin (N b), nestedPartialDeriv (fun φ => F φ b i) b i θ

/-- Total phase-volume contraction rate `-div F(θ)` across all `M` bands. -/
noncomputable def contractionRate {M : ℕ} {N : Fin M → ℕ}
    (F : NestedPhase N → NestedPhase N) (θ : NestedPhase N) : ℝ :=
  -nestedDiv F θ

theorem hasDerivAt_crossIncoming_coord {M : ℕ} {N : Fin M → ℕ} (q : ℕ) (J : Fin (M - 1) → ℝ)
    (θ : NestedPhase N) (b : Fin M) (i : Fin (N b)) :
    HasDerivAt (fun x : ℝ => crossIncoming q J (nestedUpdate θ b i x) b i)
      (if hb : 0 < b.val then
        -(J ⟨b.val - 1, by omega⟩ / ((N ⟨b.val - 1, by omega⟩ : ℝ) * (N b : ℝ))) *
          ∑ j : Fin (N ⟨b.val - 1, by omega⟩),
            Real.cos ((q : ℝ) * θ ⟨b.val - 1, by omega⟩ j - θ b i)
      else 0) (θ b i) := by
  by_cases hb : 0 < b.val
  · simp only [hb, ↓reduceDIte]
    let e : Fin (M - 1) := ⟨b.val - 1, by omega⟩
    let bLo : Fin M := ⟨b.val - 1, by omega⟩
    have hne : bLo ≠ b := by
      intro h
      have hv := congrArg Fin.val h
      simp [bLo] at hv
      omega
    have hfun : (fun x : ℝ => crossIncoming q J (nestedUpdate θ b i x) b i) =
        fun x : ℝ => (J e / ((N bLo : ℝ) * (N b : ℝ))) *
          ∑ j : Fin (N bLo), Real.sin ((q : ℝ) * θ bLo j - x) := by
      funext x
      simp only [crossIncoming, hb, ↓reduceDIte, nestedUpdate_of_ne θ hne, nestedUpdate_self,
        Function.update_self, e, bLo]
    rw [hfun]
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin (N bLo))),
        HasDerivAt (fun x : ℝ => Real.sin ((q : ℝ) * θ bLo j - x))
          (-Real.cos ((q : ℝ) * θ bLo j - θ b i)) (θ b i) := by
      intro j _
      have hinner : HasDerivAt (fun x : ℝ => (q : ℝ) * θ bLo j - x) (-1) (θ b i) :=
        (hasDerivAt_id (θ b i)).const_sub _
      convert hinner.sin using 1
      ring
    have hsum := HasDerivAt.fun_sum hterm
    convert hsum.const_mul (J e / ((N bLo : ℝ) * (N b : ℝ))) using 1
    rw [Finset.sum_neg_distrib]
    ring
  · simp only [crossIncoming, hb, ↓reduceDIte]
    exact hasDerivAt_const (θ b i) (0 : ℝ)

theorem hasDerivAt_crossOutgoing_coord {M : ℕ} {N : Fin M → ℕ} (q : ℕ) (J : Fin (M - 1) → ℝ)
    (θ : NestedPhase N) (b : Fin M) (i : Fin (N b)) :
    HasDerivAt (fun x : ℝ => crossOutgoing q J (nestedUpdate θ b i x) b i)
      (if hb : b.val + 1 < M then
        -(((q : ℝ) ^ 2 * J ⟨b.val, by omega⟩) / ((N b : ℝ) * (N ⟨b.val + 1, by omega⟩ : ℝ))) *
          ∑ k : Fin (N ⟨b.val + 1, by omega⟩),
            Real.cos ((q : ℝ) * θ b i - θ ⟨b.val + 1, by omega⟩ k)
      else 0) (θ b i) := by
  by_cases hb : b.val + 1 < M
  · simp only [hb, ↓reduceDIte]
    let e : Fin (M - 1) := ⟨b.val, by omega⟩
    let bHi : Fin M := ⟨b.val + 1, by omega⟩
    have hne : bHi ≠ b := by
      intro h
      have hv := congrArg Fin.val h
      simp [bHi] at hv
    have hfun : (fun x : ℝ => crossOutgoing q J (nestedUpdate θ b i x) b i) =
        fun x : ℝ => ((q : ℝ) * J e / ((N b : ℝ) * (N bHi : ℝ))) *
          ∑ k : Fin (N bHi), Real.sin (θ bHi k - (q : ℝ) * x) := by
      funext x
      simp only [crossOutgoing, hb, ↓reduceDIte, nestedUpdate_of_ne θ hne, nestedUpdate_self,
        Function.update_self, e, bHi]
    rw [hfun]
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin (N bHi))),
        HasDerivAt (fun x : ℝ => Real.sin (θ bHi k - (q : ℝ) * x))
          (-(q : ℝ) * Real.cos ((q : ℝ) * θ b i - θ bHi k)) (θ b i) := by
      intro k _
      have hmul : HasDerivAt (fun x : ℝ => (q : ℝ) * x) (q : ℝ) (θ b i) := by
        simpa using (hasDerivAt_id (θ b i)).const_mul (q : ℝ)
      have hinner : HasDerivAt (fun x : ℝ => θ bHi k - (q : ℝ) * x) (-(q : ℝ)) (θ b i) := by
        simpa using hmul.const_sub (θ bHi k)
      convert hinner.sin using 1
      have hcos : Real.cos (θ bHi k - (q : ℝ) * θ b i) =
          Real.cos ((q : ℝ) * θ b i - θ bHi k) := by
        rw [← Real.cos_neg, neg_sub]
      rw [hcos]
      ring
    have hsum := HasDerivAt.fun_sum hterm
    convert hsum.const_mul ((q : ℝ) * J e / ((N b : ℝ) * (N bHi : ℝ))) using 1
    rw [← Finset.mul_sum]
    ring
  · simp only [crossOutgoing, hb, ↓reduceDIte]
    exact hasDerivAt_const (θ b i) (0 : ℝ)

theorem partialDeriv_nestedField {M : ℕ} {N : Fin M → ℕ} (q : ℕ) (K : Fin M → ℝ)
    (J : Fin (M - 1) → ℝ) (ω : NestedPhase N) (θ : NestedPhase N)
    (b : Fin M) (i : Fin (N b)) :
    nestedPartialDeriv (fun φ => nestedField q K J ω φ b i) b i θ =
      AlignmentArrow.partialDeriv (fun ψ => AlignmentArrow.kuramotoField (K b) (ω b) ψ i) i (θ b) +
      (if hb : 0 < b.val then
        -(J ⟨b.val - 1, by omega⟩ / ((N ⟨b.val - 1, by omega⟩ : ℝ) * (N b : ℝ))) *
          ∑ j : Fin (N ⟨b.val - 1, by omega⟩),
            Real.cos ((q : ℝ) * θ ⟨b.val - 1, by omega⟩ j - θ b i)
      else 0) +
      (if hb : b.val + 1 < M then
        -(((q : ℝ) ^ 2 * J ⟨b.val, by omega⟩) / ((N b : ℝ) * (N ⟨b.val + 1, by omega⟩ : ℝ))) *
          ∑ k : Fin (N ⟨b.val + 1, by omega⟩),
            Real.cos ((q : ℝ) * θ b i - θ ⟨b.val + 1, by omega⟩ k)
      else 0) := by
  have hkur : HasDerivAt
      (fun x : ℝ => AlignmentArrow.kuramotoField (K b) (ω b) (nestedUpdate θ b i x b) i)
      (AlignmentArrow.partialDeriv (fun ψ => AlignmentArrow.kuramotoField (K b) (ω b) ψ i) i (θ b))
      (θ b i) := by
    rw [AlignmentArrow.partialDeriv_kuramotoField]
    simpa only [nestedUpdate_self] using
      AlignmentArrow.hasDerivAt_kuramotoField_coord (K b) (ω b) (θ b) i
  have hin := hasDerivAt_crossIncoming_coord q J θ b i
  have hout := hasDerivAt_crossOutgoing_coord q J θ b i
  exact ((hkur.fun_add hin).fun_add hout).deriv

/-- Reindexing helper: summing a function over all bands `b : Fin M` with `0 < b.val` equals
summing over cross-band edges `e : Fin (M - 1)` via `bandHi e`. -/
theorem sum_dite_pos_eq_sum_edges {M : ℕ} (g : Fin (M - 1) → ℝ) :
    (∑ b : Fin M, if hb : 0 < b.val then g ⟨b.val - 1, by omega⟩ else 0) =
      ∑ e : Fin (M - 1), g e := by
  have hfilt :
      (∑ b : Fin M, if hb : 0 < b.val then g ⟨b.val - 1, by omega⟩ else 0) =
        ∑ b ∈ Finset.univ.filter (fun b : Fin M => 0 < b.val),
          if hb : 0 < b.val then g ⟨b.val - 1, by omega⟩ else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : 0 < b.val <;> simp [hb]
  rw [hfilt]
  refine Finset.sum_bij (fun b hb => ⟨b.val - 1, by
    have hpos : 0 < b.val := (Finset.mem_filter.mp hb).2
    omega⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro b₁ hb₁ b₂ hb₂ hEq
    have h1 : 0 < b₁.val := (Finset.mem_filter.mp hb₁).2
    have h2 : 0 < b₂.val := (Finset.mem_filter.mp hb₂).2
    have hv := congrArg Fin.val hEq
    simp only at hv
    exact Fin.ext (by omega)
  · intro e _
    refine ⟨bandHi e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [bandHi]⟩, ?_⟩
    exact Fin.ext (by simp [bandHi])
  · intro b hb
    have hpos : 0 < b.val := (Finset.mem_filter.mp hb).2
    simp [hpos]

/-- Reindexing helper: summing a function over all bands `b : Fin M` with `b.val + 1 < M` equals
summing over cross-band edges `e : Fin (M - 1)` via `bandLo e`. -/
theorem sum_dite_lt_eq_sum_edges {M : ℕ} (g : Fin (M - 1) → ℝ) :
    (∑ b : Fin M, if hb : b.val + 1 < M then g ⟨b.val, by omega⟩ else 0) =
      ∑ e : Fin (M - 1), g e := by
  have hfilt :
      (∑ b : Fin M, if hb : b.val + 1 < M then g ⟨b.val, by omega⟩ else 0) =
        ∑ b ∈ Finset.univ.filter (fun b : Fin M => b.val + 1 < M),
          if hb : b.val + 1 < M then g ⟨b.val, by omega⟩ else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : b.val + 1 < M <;> simp [hb]
  rw [hfilt]
  refine Finset.sum_bij (fun b hb => ⟨b.val, by
    have hlt : b.val + 1 < M := (Finset.mem_filter.mp hb).2
    omega⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro b₁ _ b₂ _ hEq
    have hv := congrArg Fin.val hEq
    exact Fin.ext hv
  · intro e _
    refine ⟨bandLo e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have := e.isLt; simp [bandLo]; omega⟩, ?_⟩
    exact Fin.ext (by simp [bandLo])
  · intro b hb
    have hlt : b.val + 1 < M := (Finset.mem_filter.mp hb).2
    simp [hlt]

/-- **Theorem 1a (`nested_divergence` and `nested_contraction_rate`):**
For `M` nested bands with `N_b ≥ 1` oscillators in each band, the total phase-volume contraction
rate `-div F(θ)` equals the sum over bands of `K_b (N_b r_b² - 1)` plus the cross-band
phase-amplitude term `∑_e (1 + q²) J_e C_e(θ)`. Natural frequencies `ω` drop out completely. -/
theorem nested_contraction_rate {M : ℕ} {N : Fin M → ℕ} (hN : ∀ b, 1 ≤ N b)
    (q : ℕ) (K : Fin M → ℝ) (J : Fin (M - 1) → ℝ) (ω : NestedPhase N) (θ : NestedPhase N) :
    nestedDiv (nestedField q K J ω) θ =
      -(∑ b : Fin M, K b * ((N b : ℝ) * AlignmentArrow.orderParamSq (θ b) - 1)) -
        ∑ e : Fin (M - 1), (1 + (q : ℝ) ^ 2) * J e * crossBandCoherence q θ e ∧
    contractionRate (nestedField q K J ω) θ =
      (∑ b : Fin M, K b * ((N b : ℝ) * AlignmentArrow.orderParamSq (θ b) - 1)) +
        ∑ e : Fin (M - 1), (1 + (q : ℝ) ^ 2) * J e * crossBandCoherence q θ e := by
  have hdiv :
      nestedDiv (nestedField q K J ω) θ =
        -(∑ b : Fin M, K b * ((N b : ℝ) * AlignmentArrow.orderParamSq (θ b) - 1)) -
          ∑ e : Fin (M - 1), (1 + (q : ℝ) ^ 2) * J e * crossBandCoherence q θ e := by
    unfold nestedDiv
    simp_rw [partialDeriv_nestedField, Finset.sum_add_distrib]
    have hkur :
        (∑ b : Fin M, ∑ i : Fin (N b),
            AlignmentArrow.partialDeriv (fun ψ => AlignmentArrow.kuramotoField (K b) (ω b) ψ i)
              i (θ b)) =
          -(∑ b : Fin M, K b * ((N b : ℝ) * AlignmentArrow.orderParamSq (θ b) - 1)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have h1 := AlignmentArrow.kuramoto_divergence_eq_orderParam (hN b) (K b) (ω b) (θ b)
      unfold AlignmentArrow.vecDiv at h1
      rw [h1]
      ring
    have hin :
        (∑ b : Fin M, ∑ i : Fin (N b),
          if hb : 0 < b.val then
            -(J ⟨b.val - 1, by omega⟩ / ((N ⟨b.val - 1, by omega⟩ : ℝ) * (N b : ℝ))) *
              ∑ j : Fin (N ⟨b.val - 1, by omega⟩),
                Real.cos ((q : ℝ) * θ ⟨b.val - 1, by omega⟩ j - θ b i)
          else 0) =
          -(∑ e : Fin (M - 1), J e * crossBandCoherence q θ e) := by
      have hband : ∀ b : Fin M,
          (∑ i : Fin (N b),
            if hb : 0 < b.val then
              -(J ⟨b.val - 1, by omega⟩ / ((N ⟨b.val - 1, by omega⟩ : ℝ) * (N b : ℝ))) *
                ∑ j : Fin (N ⟨b.val - 1, by omega⟩),
                  Real.cos ((q : ℝ) * θ ⟨b.val - 1, by omega⟩ j - θ b i)
            else 0) =
          if hb : 0 < b.val then
            -(J ⟨b.val - 1, by omega⟩ * crossBandCoherence q θ ⟨b.val - 1, by omega⟩)
          else 0 := by
        intro b
        by_cases hb : 0 < b.val
        · simp only [hb, ↓reduceDIte]
          set e : Fin (M - 1) := ⟨b.val - 1, by omega⟩
          have hhi : bandHi e = b := Fin.ext (by simp [bandHi, e]; omega)
          have hlo : bandLo e = ⟨b.val - 1, by omega⟩ := rfl
          rw [← Finset.mul_sum, Finset.sum_comm]
          unfold crossBandCoherence
          rw [hhi, hlo]
          ring
        · simp [hb]
      simp_rw [hband]
      rw [sum_dite_pos_eq_sum_edges (fun e => -(J e * crossBandCoherence q θ e)),
        Finset.sum_neg_distrib]
    have hout :
        (∑ b : Fin M, ∑ i : Fin (N b),
          if hb : b.val + 1 < M then
            -(((q : ℝ) ^ 2 * J ⟨b.val, by omega⟩) / ((N b : ℝ) * (N ⟨b.val + 1, by omega⟩ : ℝ))) *
              ∑ k : Fin (N ⟨b.val + 1, by omega⟩),
                Real.cos ((q : ℝ) * θ b i - θ ⟨b.val + 1, by omega⟩ k)
          else 0) =
          -(∑ e : Fin (M - 1), (q : ℝ) ^ 2 * J e * crossBandCoherence q θ e) := by
      have hband : ∀ b : Fin M,
          (∑ i : Fin (N b),
            if hb : b.val + 1 < M then
              -(((q : ℝ) ^ 2 * J ⟨b.val, by omega⟩) / ((N b : ℝ) * (N ⟨b.val + 1, by omega⟩ : ℝ))) *
                ∑ k : Fin (N ⟨b.val + 1, by omega⟩),
                  Real.cos ((q : ℝ) * θ b i - θ ⟨b.val + 1, by omega⟩ k)
            else 0) =
          if hb : b.val + 1 < M then
            -((q : ℝ) ^ 2 * J ⟨b.val, by omega⟩ * crossBandCoherence q θ ⟨b.val, by omega⟩)
          else 0 := by
        intro b
        by_cases hb : b.val + 1 < M
        · simp only [hb, ↓reduceDIte]
          set e : Fin (M - 1) := ⟨b.val, by omega⟩
          have hlo : bandLo e = b := Fin.ext (by simp [bandLo, e])
          have hhi : bandHi e = ⟨b.val + 1, by omega⟩ := rfl
          rw [← Finset.mul_sum]
          unfold crossBandCoherence
          rw [hlo, hhi]
          ring
        · simp [hb]
      simp_rw [hband]
      rw [sum_dite_lt_eq_sum_edges (fun e => -((q : ℝ) ^ 2 * J e * crossBandCoherence q θ e)),
        Finset.sum_neg_distrib]
    rw [hkur, hin, hout]
    have hcomb :
        (∑ e : Fin (M - 1), J e * crossBandCoherence q θ e) +
          (∑ e : Fin (M - 1), (q : ℝ) ^ 2 * J e * crossBandCoherence q θ e) =
        ∑ e : Fin (M - 1), (1 + (q : ℝ) ^ 2) * J e * crossBandCoherence q θ e := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => by ring
    linarith
  refine ⟨hdiv, ?_⟩
  unfold contractionRate
  rw [hdiv]
  ring

/-- **Theorem 1b (`nested_gradient_form`):**
The nested coupling force `F_{b,i}(θ) - ω_{b,i}` is the exact negative gradient of the joint
coherence potential `nestedPotential q K J θ`. -/
theorem nested_gradient_form {M : ℕ} {N : Fin M → ℕ} (q : ℕ) (K : Fin M → ℝ)
    (J : Fin (M - 1) → ℝ) (ω : NestedPhase N) (θ : NestedPhase N)
    (b : Fin M) (i : Fin (N b)) :
    nestedField q K J ω θ b i - ω b i =
      -nestedPartialDeriv (nestedPotential q K J) b i θ := by
  have hintra_term : ∀ b' : Fin M,
      HasDerivAt (fun x : ℝ => AlignmentArrow.kuramotoPotential (K b') (nestedUpdate θ b i x b'))
        (if b' = b then AlignmentArrow.partialDeriv (AlignmentArrow.kuramotoPotential (K b)) i (θ b) else 0)
        (θ b i) := by
    intro b'
    by_cases hbb' : b' = b
    · subst hbb'
      simp only [↓reduceIte, nestedUpdate_self]
      rw [AlignmentArrow.partialDeriv_kuramotoPotential]
      exact AlignmentArrow.hasDerivAt_kuramotoPotential_coord (K b') (θ b') i
    · simp only [hbb', ↓reduceIte]
      have hconst : (fun x : ℝ => AlignmentArrow.kuramotoPotential (K b') (nestedUpdate θ b i x b')) =
          fun _ => AlignmentArrow.kuramotoPotential (K b') (θ b') := by
        funext x; rw [nestedUpdate_of_ne θ hbb']
      rw [hconst]
      exact hasDerivAt_const (θ b i) _
  have hintra : HasDerivAt
      (fun x : ℝ => ∑ b' : Fin M, AlignmentArrow.kuramotoPotential (K b') (nestedUpdate θ b i x b'))
      (AlignmentArrow.partialDeriv (AlignmentArrow.kuramotoPotential (K b)) i (θ b)) (θ b i) := by
    convert HasDerivAt.fun_sum (fun b' _ => hintra_term b') using 1
    simp
  have hcrossEdge : ∀ e : Fin (M - 1),
      HasDerivAt (fun x : ℝ => J e * crossBandCoherence q (nestedUpdate θ b i x) e)
        ((if bandHi e = b then crossIncoming q J θ b i else 0) +
         (if bandLo e = b then crossOutgoing q J θ b i else 0)) (θ b i) := by
    intro e
    by_cases hhi : bandHi e = b
    · subst hhi
      have hlo_ne : bandLo e ≠ bandHi e := bandLo_ne_bandHi e
      have hpos : 0 < (bandHi e).val := by simp [bandHi]
      have hterm_jk : ∀ j : Fin (N (bandLo e)), ∀ k : Fin (N (bandHi e)),
          HasDerivAt
            (fun x : ℝ => Real.cos ((q : ℝ) * nestedUpdate θ (bandHi e) i x (bandLo e) j -
              nestedUpdate θ (bandHi e) i x (bandHi e) k))
            (if k = i then Real.sin ((q : ℝ) * θ (bandLo e) j - θ (bandHi e) i) else 0)
            (θ (bandHi e) i) := by
        intro j k
        by_cases hki : k = i
        · subst hki
          simp only [↓reduceIte]
          have hfun : (fun x : ℝ => Real.cos ((q : ℝ) * nestedUpdate θ (bandHi e) k x (bandLo e) j -
              nestedUpdate θ (bandHi e) k x (bandHi e) k)) =
              fun x : ℝ => Real.cos ((q : ℝ) * θ (bandLo e) j - x) := by
            funext x
            rw [nestedUpdate_of_ne θ hlo_ne, nestedUpdate_self, Function.update_self]
          rw [hfun]
          have hinner : HasDerivAt (fun x : ℝ => (q : ℝ) * θ (bandLo e) j - x) (-1) (θ (bandHi e) k) :=
            (hasDerivAt_id (θ (bandHi e) k)).const_sub _
          convert hinner.cos using 1
          ring
        · simp only [hki, ↓reduceIte]
          have hconst : (fun x : ℝ => Real.cos ((q : ℝ) * nestedUpdate θ (bandHi e) i x (bandLo e) j -
              nestedUpdate θ (bandHi e) i x (bandHi e) k)) =
              fun _ => Real.cos ((q : ℝ) * θ (bandLo e) j - θ (bandHi e) k) := by
            funext x
            rw [nestedUpdate_of_ne θ hlo_ne, nestedUpdate_self, Function.update_of_ne hki]
          rw [hconst]
          exact hasDerivAt_const (θ (bandHi e) i) _
      have hdbl : HasDerivAt
          (fun x : ℝ => ∑ j : Fin (N (bandLo e)), ∑ k : Fin (N (bandHi e)),
            Real.cos ((q : ℝ) * nestedUpdate θ (bandHi e) i x (bandLo e) j -
              nestedUpdate θ (bandHi e) i x (bandHi e) k))
          (∑ j : Fin (N (bandLo e)), Real.sin ((q : ℝ) * θ (bandLo e) j - θ (bandHi e) i))
          (θ (bandHi e) i) := by
        have h1 := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
          HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => hterm_jk j k
        convert h1 using 1
        refine Finset.sum_congr rfl fun j _ => ?_
        simp
      have hscaled := (hdbl.const_mul (1 / ((N (bandLo e) : ℝ) * (N (bandHi e) : ℝ)))).const_mul (J e)
      unfold crossBandCoherence
      convert hscaled using 1
      have he_eq : (⟨(bandHi e).val - 1, by omega⟩ : Fin (M - 1)) = e :=
        Fin.ext (by simp [bandHi])
      simp only [↓reduceIte, hlo_ne, add_zero, crossIncoming, hpos, ↓reduceDIte, he_eq]
      change (J e / ((N (bandLo e) : ℝ) * (N (bandHi e) : ℝ))) *
          ∑ j : Fin (N (bandLo e)), Real.sin ((q : ℝ) * θ (bandLo e) j - θ (bandHi e) i) =
        J e * (1 / ((N (bandLo e) : ℝ) * (N (bandHi e) : ℝ)) *
          ∑ j : Fin (N (bandLo e)), Real.sin ((q : ℝ) * θ (bandLo e) j - θ (bandHi e) i))
      ring
    · by_cases hlo : bandLo e = b
      · subst hlo
        have hlt : (bandLo e).val + 1 < M := by have := e.isLt; simp [bandLo]; omega
        have hterm_jk : ∀ j : Fin (N (bandLo e)), ∀ k : Fin (N (bandHi e)),
            HasDerivAt
              (fun x : ℝ => Real.cos ((q : ℝ) * nestedUpdate θ (bandLo e) i x (bandLo e) j -
                nestedUpdate θ (bandLo e) i x (bandHi e) k))
              (if j = i then (q : ℝ) * Real.sin (θ (bandHi e) k - (q : ℝ) * θ (bandLo e) i) else 0)
              (θ (bandLo e) i) := by
          intro j k
          by_cases hji : j = i
          · subst hji
            simp only [↓reduceIte]
            have hfun : (fun x : ℝ => Real.cos ((q : ℝ) * nestedUpdate θ (bandLo e) j x (bandLo e) j -
                nestedUpdate θ (bandLo e) j x (bandHi e) k)) =
                fun x : ℝ => Real.cos ((q : ℝ) * x - θ (bandHi e) k) := by
              funext x
              rw [nestedUpdate_of_ne θ hhi, nestedUpdate_self, Function.update_self]
            rw [hfun]
            have hmul : HasDerivAt (fun x : ℝ => (q : ℝ) * x) (q : ℝ) (θ (bandLo e) j) := by
              simpa using (hasDerivAt_id (θ (bandLo e) j)).const_mul (q : ℝ)
            have hinner : HasDerivAt (fun x : ℝ => (q : ℝ) * x - θ (bandHi e) k) (q : ℝ)
                (θ (bandLo e) j) := hmul.sub_const _
            convert hinner.cos using 1
            have hsin : -Real.sin ((q : ℝ) * θ (bandLo e) j - θ (bandHi e) k) =
                Real.sin (θ (bandHi e) k - (q : ℝ) * θ (bandLo e) j) := by
              rw [← Real.sin_neg, neg_sub]
            linarith [congrArg ((q : ℝ) * ·) hsin]
          · simp only [hji, ↓reduceIte]
            have hconst : (fun x : ℝ => Real.cos ((q : ℝ) * nestedUpdate θ (bandLo e) i x (bandLo e) j -
                nestedUpdate θ (bandLo e) i x (bandHi e) k)) =
                fun _ => Real.cos ((q : ℝ) * θ (bandLo e) j - θ (bandHi e) k) := by
              funext x
              rw [nestedUpdate_of_ne θ hhi, nestedUpdate_self, Function.update_of_ne hji]
            rw [hconst]
            exact hasDerivAt_const (θ (bandLo e) i) _
        have hdbl : HasDerivAt
            (fun x : ℝ => ∑ j : Fin (N (bandLo e)), ∑ k : Fin (N (bandHi e)),
              Real.cos ((q : ℝ) * nestedUpdate θ (bandLo e) i x (bandLo e) j -
                nestedUpdate θ (bandLo e) i x (bandHi e) k))
            ((q : ℝ) * ∑ k : Fin (N (bandHi e)), Real.sin (θ (bandHi e) k - (q : ℝ) * θ (bandLo e) i))
            (θ (bandLo e) i) := by
          have h1 := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
            HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => hterm_jk j k
          convert h1 using 1
          have hsum_ite :
              (∑ j : Fin (N (bandLo e)), ∑ k : Fin (N (bandHi e)),
                if j = i then (q : ℝ) * Real.sin (θ (bandHi e) k - (q : ℝ) * θ (bandLo e) i) else 0) =
              ∑ k : Fin (N (bandHi e)),
                (q : ℝ) * Real.sin (θ (bandHi e) k - (q : ℝ) * θ (bandLo e) i) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp
          rw [hsum_ite, Finset.mul_sum]
        have hscaled := (hdbl.const_mul (1 / ((N (bandLo e) : ℝ) * (N (bandHi e) : ℝ)))).const_mul (J e)
        unfold crossBandCoherence
        convert hscaled using 1
        have he_eq : (⟨(bandLo e).val, by omega⟩ : Fin (M - 1)) = e :=
          Fin.ext (by simp [bandLo])
        simp only [hhi, ↓reduceIte, zero_add, crossOutgoing, hlt, ↓reduceDIte, he_eq]
        change ((q : ℝ) * J e / ((N (bandLo e) : ℝ) * (N (bandHi e) : ℝ))) *
            ∑ k : Fin (N (bandHi e)), Real.sin (θ (bandHi e) k - (q : ℝ) * θ (bandLo e) i) =
          J e * (1 / ((N (bandLo e) : ℝ) * (N (bandHi e) : ℝ)) *
            ((q : ℝ) * ∑ k : Fin (N (bandHi e)), Real.sin (θ (bandHi e) k - (q : ℝ) * θ (bandLo e) i)))
        ring
      · have hconst : (fun x : ℝ => J e * crossBandCoherence q (nestedUpdate θ b i x) e) =
            fun _ => J e * crossBandCoherence q θ e := by
          funext x
          unfold crossBandCoherence
          simp only [nestedUpdate_of_ne θ hlo, nestedUpdate_of_ne θ hhi]
        rw [hconst]
        simpa [hhi, hlo] using hasDerivAt_const (θ b i) (J e * crossBandCoherence q θ e)
  have hcrossSum :
      HasDerivAt (fun x : ℝ => ∑ e : Fin (M - 1), J e * crossBandCoherence q (nestedUpdate θ b i x) e)
        (crossIncoming q J θ b i + crossOutgoing q J θ b i) (θ b i) := by
    have hsum := HasDerivAt.fun_sum fun e (_ : e ∈ Finset.univ) => hcrossEdge e
    convert hsum using 1
    rw [Finset.sum_add_distrib]
    congr 1
    · by_cases hb : 0 < b.val
      · let e₀ : Fin (M - 1) := ⟨b.val - 1, by omega⟩
        rw [Finset.sum_eq_single e₀]
        · have hhi : bandHi e₀ = b := Fin.ext (by simp [bandHi, e₀]; omega)
          simp [hhi]
        · intro e _ hne
          have hhi : bandHi e ≠ b := fun h => hne (bandHi_injective (h.trans (Fin.ext (by
            simp [bandHi, e₀]; omega)).symm))
          simp [hhi]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · have hall : ∀ e : Fin (M - 1), bandHi e ≠ b := by
          intro e h
          have hv := congrArg Fin.val h
          simp [bandHi] at hv
          omega
        simp [hall, crossIncoming, hb]
    · by_cases hb : b.val + 1 < M
      · let e₀ : Fin (M - 1) := ⟨b.val, by omega⟩
        rw [Finset.sum_eq_single e₀]
        · have hlo : bandLo e₀ = b := Fin.ext (by simp [bandLo, e₀])
          simp [hlo]
        · intro e _ hne
          have hlo : bandLo e ≠ b := fun h => hne (bandLo_injective (h.trans (Fin.ext (by
            simp [bandLo, e₀])).symm))
          simp [hlo]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · have hall : ∀ e : Fin (M - 1), bandLo e ≠ b := by
          intro e h
          have := e.isLt
          have hv := congrArg Fin.val h
          simp [bandLo] at hv
          omega
        simp [hall, crossOutgoing, hb]
  have hpot : nestedPartialDeriv (nestedPotential q K J) b i θ =
      AlignmentArrow.partialDeriv (AlignmentArrow.kuramotoPotential (K b)) i (θ b) -
        (crossIncoming q J θ b i + crossOutgoing q J θ b i) :=
    (hintra.fun_sub hcrossSum).deriv
  rw [hpot, nestedField]
  have hkur := AlignmentArrow.kuramoto_gradient_form (K b) (ω b) (θ b) i
  linarith

/-! ### Section 2: Cross-Band Alignment Event, Joint Pulse, and Maximal Contraction -/

/-- Pairwise commensurate phase alignment across adjacent bands at harmonic ratio `q`:
every oscillator `j` in band `b` and `k` in band `b + 1` satisfy `q θ_{b,j} ≡ θ_{b+1,k} (mod 2π)`. -/
def PhasesCommensurate {M : ℕ} {N : Fin M → ℕ} (q : ℕ) (θ : NestedPhase N) : Prop :=
  ∀ e : Fin (M - 1), ∀ j : Fin (N (bandLo e)), ∀ k : Fin (N (bandHi e)),
    Complex.exp (Complex.I * (((q : ℝ) * θ (bandLo e) j : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (θ (bandHi e) k : ℂ))

/-- Mean-phase commensurability across the nested hierarchy: each band `b` has mean phase `ψ_b`
(`Z_b = r_b exp(i ψ_b)`) and adjacent band mean phases lock at ratio `q`
(`exp(i q ψ_b) = exp(i ψ_{b+1})`). -/
def CommensurateMeanPhases {M : ℕ} {N : Fin M → ℕ} (q : ℕ) (θ : NestedPhase N) : Prop :=
  ∃ ψ : Fin M → ℝ,
    (∀ b : Fin M,
      AlignmentArrow.complexOrderParam (θ b) =
        (OrderParameter.orderParameter (θ b) : ℂ) * Complex.exp (Complex.I * (ψ b : ℂ))) ∧
    (∀ e : Fin (M - 1),
      Complex.exp (Complex.I * (((q : ℝ) * ψ (bandLo e) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (ψ (bandHi e) : ℂ)))

/-- The cross-band alignment event at threshold `r_*`: every band's order parameter satisfies
`r_b ≥ r_*`, and the band mean phases are commensurate at ratio `q`. -/
def CrossBandAlignment {M : ℕ} {N : Fin M → ℕ} (q : ℕ) (rStar : ℝ) (θ : NestedPhase N) : Prop :=
  (∀ b : Fin M, rStar ≤ OrderParameter.orderParameter (θ b)) ∧ CommensurateMeanPhases q θ

/-- The exact joint alignment event (the pulse): `CrossBandAlignment q 1 θ` (`r_b = 1` in every
band with commensurate band phases at ratio `q`). -/
def JointPulse {M : ℕ} {N : Fin M → ℕ} (q : ℕ) (θ : NestedPhase N) : Prop :=
  CrossBandAlignment q 1 θ

/-- Helper: at full intra-band alignment (`r = 1`), the complex order parameter equals the common
unit phase factor `exp(i θ j)` of every oscillator `j`. -/
theorem complexOrderParam_eq_exp_of_aligned {N : ℕ} (hN : 1 ≤ N) {θ : Fin N → ℝ}
    (hAligned : AlignmentArrow.FullPhaseAlignment θ) (j : Fin N) :
    AlignmentArrow.complexOrderParam θ = Complex.exp (Complex.I * (θ j : ℂ)) := by
  unfold AlignmentArrow.complexOrderParam
  have hsum : (∑ k : Fin N, Complex.exp (Complex.I * (θ k : ℂ))) =
      (N : ℂ) * Complex.exp (Complex.I * (θ j : ℂ)) := by
    simp_rw [fun k => hAligned k j]
    simp [nsmul_eq_mul]
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hsum]
  field_simp [hNne]

/-- Equivalence characterizing `JointPulse q θ`: full intra-band phase alignment in every band
together with pairwise commensurate phases across every adjacent band pair. -/
theorem jointPulse_iff {M : ℕ} {N : Fin M → ℕ} (hN : ∀ b, 1 ≤ N b) (q : ℕ) (θ : NestedPhase N) :
    JointPulse q θ ↔
      (∀ b : Fin M, AlignmentArrow.FullPhaseAlignment (θ b)) ∧ PhasesCommensurate q θ := by
  constructor
  · rintro ⟨hr, ψ, hZ, hcomm⟩
    have hAligned : ∀ b : Fin M, AlignmentArrow.FullPhaseAlignment (θ b) := by
      intro b
      have hr1 : OrderParameter.orderParameter (θ b) = 1 :=
        le_antisymm (OrderParameter.order_le_one (Nat.succ_le_iff.mp (hN b)) (θ b)) (hr b)
      exact (OrderParameter.order_eq_one_iff (Nat.succ_le_iff.mp (hN b)) (θ b)).mp hr1
    refine ⟨hAligned, fun e j k => ?_⟩
    have hlo1 : OrderParameter.orderParameter (θ (bandLo e)) = 1 :=
      le_antisymm (OrderParameter.order_le_one (Nat.succ_le_iff.mp (hN _)) _) (hr _)
    have hhi1 : OrderParameter.orderParameter (θ (bandHi e)) = 1 :=
      le_antisymm (OrderParameter.order_le_one (Nat.succ_le_iff.mp (hN _)) _) (hr _)
    have hj : Complex.exp (Complex.I * (θ (bandLo e) j : ℂ)) =
        Complex.exp (Complex.I * (ψ (bandLo e) : ℂ)) := by
      rw [← complexOrderParam_eq_exp_of_aligned (hN _) (hAligned _) j, hZ, hlo1]
      simp
    have hk : Complex.exp (Complex.I * (θ (bandHi e) k : ℂ)) =
        Complex.exp (Complex.I * (ψ (bandHi e) : ℂ)) := by
      rw [← complexOrderParam_eq_exp_of_aligned (hN _) (hAligned _) k, hZ, hhi1]
      simp
    have hpow : Complex.exp (Complex.I * (((q : ℝ) * θ (bandLo e) j : ℝ) : ℂ)) =
        (Complex.exp (Complex.I * (θ (bandLo e) j : ℂ))) ^ q := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hpowψ : Complex.exp (Complex.I * (((q : ℝ) * ψ (bandLo e) : ℝ) : ℂ)) =
        (Complex.exp (Complex.I * (ψ (bandLo e) : ℂ))) ^ q := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hpow, hj, ← hpowψ, hcomm e, hk]
  · rintro ⟨hAligned, hcomm⟩
    have hr : ∀ b : Fin M, 1 ≤ OrderParameter.orderParameter (θ b) := by
      intro b
      rw [(OrderParameter.order_eq_one_iff (Nat.succ_le_iff.mp (hN b)) (θ b)).mpr (hAligned b)]
    refine ⟨hr, fun b => θ b ⟨0, Nat.succ_le_iff.mp (hN b)⟩, ?_, ?_⟩
    · intro b
      have hr1 : OrderParameter.orderParameter (θ b) = 1 :=
        (OrderParameter.order_eq_one_iff (Nat.succ_le_iff.mp (hN b)) (θ b)).mpr (hAligned b)
      rw [hr1, Complex.ofReal_one, one_mul]
      exact complexOrderParam_eq_exp_of_aligned (hN b) (hAligned b) ⟨0, Nat.succ_le_iff.mp (hN b)⟩
    · intro e
      exact hcomm e ⟨0, Nat.succ_le_iff.mp (hN _)⟩ ⟨0, Nat.succ_le_iff.mp (hN _)⟩

/-- The zero phase configuration `θ_{b,i} = 0` realizes a `JointPulse` for every `M`, `N`, `q`. -/
theorem jointPulse_zero {M : ℕ} {N : Fin M → ℕ} (hN : ∀ b, 1 ≤ N b) (q : ℕ) :
    JointPulse (N := N) q (fun _ _ => (0 : ℝ)) := by
  rw [jointPulse_iff hN]
  exact ⟨fun _ _ _ => rfl, fun _ _ _ => by simp⟩

/-- Maximum possible phase-volume contraction rate of the nested hierarchy:
`∑ b, K_b (N_b - 1) + ∑ e, (1 + q²) J_e`. -/
def maxContractionRate {M : ℕ} (N : Fin M → ℕ) (q : ℕ)
    (K : Fin M → ℝ) (J : Fin (M - 1) → ℝ) : ℝ :=
  (∑ b : Fin M, K b * ((N b : ℝ) - 1)) + ∑ e : Fin (M - 1), (1 + (q : ℝ) ^ 2) * J e

/-- **Theorem 1c (`contractionRate_max_iff_jointPulse`):**
Under attractive coupling (`K_b > 0` in every band, `J_e > 0` across every adjacent band pair) and
`N_b ≥ 1`:
1. `contractionRate (nestedField q K J ω) φ ≤ maxContractionRate N q K J` for every `φ`,
2. `contractionRate (nestedField q K J ω) θ = maxContractionRate N q K J ↔ JointPulse q θ`,
3. `θ` globally maximises the contraction rate **if and only if** `JointPulse q θ` holds (the pulse). -/
theorem contractionRate_max_iff_jointPulse {M : ℕ} {N : Fin M → ℕ} (hN : ∀ b, 1 ≤ N b)
    (q : ℕ) {K : Fin M → ℝ} (hK : ∀ b, 0 < K b)
    {J : Fin (M - 1) → ℝ} (hJ : ∀ e, 0 < J e)
    (ω : NestedPhase N) (θ : NestedPhase N) :
    (∀ φ : NestedPhase N, contractionRate (nestedField q K J ω) φ ≤ maxContractionRate N q K J) ∧
    (contractionRate (nestedField q K J ω) θ = maxContractionRate N q K J ↔ JointPulse q θ) ∧
    ((∀ φ : NestedPhase N,
        contractionRate (nestedField q K J ω) φ ≤ contractionRate (nestedField q K J ω) θ) ↔
      JointPulse q θ) := by
  have hle : ∀ φ : NestedPhase N,
      contractionRate (nestedField q K J ω) φ ≤ maxContractionRate N q K J := by
    intro φ
    rw [(nested_contraction_rate hN q K J ω φ).2]
    unfold maxContractionRate
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum fun b _ => ?_
      have hr : AlignmentArrow.orderParamSq (φ b) ≤ 1 := AlignmentArrow.orderParamSq_le_one (hN b) _
      have hNb : (0 : ℝ) ≤ (N b : ℝ) := Nat.cast_nonneg _
      have hsub : (N b : ℝ) * AlignmentArrow.orderParamSq (φ b) - 1 ≤ (N b : ℝ) - 1 := by
        nlinarith
      exact mul_le_mul_of_nonneg_left hsub (hK b).le
    · refine Finset.sum_le_sum fun e _ => ?_
      have hc : crossBandCoherence q φ e ≤ 1 := crossBandCoherence_le_one hN q φ e
      have hcoeff : 0 ≤ (1 + (q : ℝ) ^ 2) * J e := by
        have hJe := (hJ e).le
        positivity
      nlinarith
  have heq_iff : ∀ φ : NestedPhase N,
      contractionRate (nestedField q K J ω) φ = maxContractionRate N q K J ↔ JointPulse q φ := by
    intro φ
    rw [(nested_contraction_rate hN q K J ω φ).2, jointPulse_iff hN]
    unfold maxContractionRate
    constructor
    · intro hEq
      have hintra_le : ∀ b : Fin M,
          K b * ((N b : ℝ) * AlignmentArrow.orderParamSq (φ b) - 1) ≤ K b * ((N b : ℝ) - 1) := by
        intro b
        have hr := AlignmentArrow.orderParamSq_le_one (hN b) (φ b)
        have hNb : (0 : ℝ) ≤ (N b : ℝ) := Nat.cast_nonneg _
        have hsub : (N b : ℝ) * AlignmentArrow.orderParamSq (φ b) - 1 ≤ (N b : ℝ) - 1 := by
          nlinarith
        exact mul_le_mul_of_nonneg_left hsub (hK b).le
      have hcross_le : ∀ e : Fin (M - 1),
          (1 + (q : ℝ) ^ 2) * J e * crossBandCoherence q φ e ≤ (1 + (q : ℝ) ^ 2) * J e := by
        intro e
        have hc := crossBandCoherence_le_one hN q φ e
        have hcoeff : 0 ≤ (1 + (q : ℝ) ^ 2) * J e := by
          have hJe := (hJ e).le; positivity
        nlinarith
      have hintra_sum_le :
          ∑ b : Fin M, K b * ((N b : ℝ) * AlignmentArrow.orderParamSq (φ b) - 1) ≤
            ∑ b : Fin M, K b * ((N b : ℝ) - 1) :=
        Finset.sum_le_sum fun b _ => hintra_le b
      have hcross_sum_le :
          ∑ e : Fin (M - 1), (1 + (q : ℝ) ^ 2) * J e * crossBandCoherence q φ e ≤
            ∑ e : Fin (M - 1), (1 + (q : ℝ) ^ 2) * J e :=
        Finset.sum_le_sum fun e _ => hcross_le e
      have hintra_sum_eq :
          ∑ b : Fin M, K b * ((N b : ℝ) * AlignmentArrow.orderParamSq (φ b) - 1) =
            ∑ b : Fin M, K b * ((N b : ℝ) - 1) := by linarith
      have hcross_sum_eq :
          ∑ e : Fin (M - 1), (1 + (q : ℝ) ^ 2) * J e * crossBandCoherence q φ e =
            ∑ e : Fin (M - 1), (1 + (q : ℝ) ^ 2) * J e := by linarith
      have hintra_diff :
          ∑ b : Fin M,
            (K b * ((N b : ℝ) - 1) -
              K b * ((N b : ℝ) * AlignmentArrow.orderParamSq (φ b) - 1)) = 0 := by
        rw [Finset.sum_sub_distrib, hintra_sum_eq, sub_self]
      have hcross_diff :
          ∑ e : Fin (M - 1),
            ((1 + (q : ℝ) ^ 2) * J e -
              (1 + (q : ℝ) ^ 2) * J e * crossBandCoherence q φ e) = 0 := by
        rw [Finset.sum_sub_distrib, hcross_sum_eq, sub_self]
      constructor
      · intro b
        have hb0 := (Finset.sum_eq_zero_iff_of_nonneg fun b' _ =>
          sub_nonneg.mpr (hintra_le b')).mp hintra_diff b (Finset.mem_univ b)
        have hKN : 0 < K b * (N b : ℝ) :=
          mul_pos (hK b) (Nat.cast_pos.mpr (Nat.succ_le_iff.mp (hN b)))
        have hr1 : AlignmentArrow.orderParamSq (φ b) = 1 := by
          have hfac : K b * (N b : ℝ) * (1 - AlignmentArrow.orderParamSq (φ b)) = 0 := by
            linarith
          rcases mul_eq_zero.mp hfac with h0 | h1
          · linarith
          · linarith
        exact (AlignmentArrow.orderParamSq_eq_one_iff_aligned (hN b) (φ b)).mp hr1
      · intro e
        have he0 := (Finset.sum_eq_zero_iff_of_nonneg fun e' _ =>
          sub_nonneg.mpr (hcross_le e')).mp hcross_diff e (Finset.mem_univ e)
        have hcoeff : 0 < (1 + (q : ℝ) ^ 2) * J e := by
          have h1q : 0 < 1 + (q : ℝ) ^ 2 := by positivity
          exact mul_pos h1q (hJ e)
        have hc1 : crossBandCoherence q φ e = 1 := by
          have hfac : (1 + (q : ℝ) ^ 2) * J e * (1 - crossBandCoherence q φ e) = 0 := by
            linarith
          rcases mul_eq_zero.mp hfac with h0 | h1
          · linarith
          · linarith
        exact (crossBandCoherence_eq_one_iff hN q φ e).2.mp hc1
    · rintro ⟨hAligned, hcomm⟩
      have hintra_eq : ∀ b : Fin M,
          K b * ((N b : ℝ) * AlignmentArrow.orderParamSq (φ b) - 1) = K b * ((N b : ℝ) - 1) := by
        intro b
        rw [(AlignmentArrow.orderParamSq_eq_one_iff_aligned (hN b) (φ b)).mpr (hAligned b), mul_one]
      have hcross_eq : ∀ e : Fin (M - 1),
          (1 + (q : ℝ) ^ 2) * J e * crossBandCoherence q φ e = (1 + (q : ℝ) ^ 2) * J e := by
        intro e
        rw [(crossBandCoherence_eq_one_iff hN q φ e).2.mpr (hcomm e), mul_one]
      simp_rw [hintra_eq, hcross_eq]
  refine ⟨hle, heq_iff θ, ?_⟩
  constructor
  · intro hmax
    have h0 : contractionRate (nestedField q K J ω) (fun _ _ => 0) = maxContractionRate N q K J :=
      (heq_iff (fun _ _ => 0)).mpr (jointPulse_zero hN q)
    have hge : maxContractionRate N q K J ≤ contractionRate (nestedField q K J ω) θ := by
      simpa [h0] using hmax (fun _ _ => 0)
    exact (heq_iff θ).mp (le_antisymm (hle θ) hge)
  · intro hpulse φ
    rw [(heq_iff θ).mpr hpulse]
    exact hle φ

/-- Threshold-coherence lower bound: at any `CrossBandAlignment q rStar θ` with `0 ≤ rStar`,
`1 < N b * rStar²` in each band and `0 ≤ crossBandCoherence q θ e`, the total contraction rate
is strictly positive and bounded below by `∑ b, K_b (N_b r_*² - 1)`. -/
theorem contractionRate_ge_of_crossBandAlignment {M : ℕ} {N : Fin M → ℕ} (hN : ∀ b, 1 ≤ N b)
    (q : ℕ) {K : Fin M → ℝ} (hK : ∀ b, 0 < K b)
    {J : Fin (M - 1) → ℝ} (hJ : ∀ e, 0 ≤ J e)
    (ω : NestedPhase N) {rStar : ℝ} (hrStar : 0 ≤ rStar)
    {θ : NestedPhase N} (hAlign : CrossBandAlignment q rStar θ)
    (hCross : ∀ e, 0 ≤ crossBandCoherence q θ e) :
    (∑ b : Fin M, K b * ((N b : ℝ) * rStar ^ 2 - 1)) ≤
      contractionRate (nestedField q K J ω) θ := by
  rw [(nested_contraction_rate hN q K J ω θ).2]
  have hintra :
      ∑ b : Fin M, K b * ((N b : ℝ) * rStar ^ 2 - 1) ≤
        ∑ b : Fin M, K b * ((N b : ℝ) * AlignmentArrow.orderParamSq (θ b) - 1) := by
    refine Finset.sum_le_sum fun b _ => ?_
    rw [AlignmentArrow.orderParamSq_eq_orderParameter_sq]
    have hsq : rStar ^ 2 ≤ (OrderParameter.orderParameter (θ b)) ^ 2 := by
      nlinarith [hAlign.1 b]
    have hNb : (0 : ℝ) ≤ (N b : ℝ) := Nat.cast_nonneg _
    have hsub : (N b : ℝ) * rStar ^ 2 - 1 ≤
        (N b : ℝ) * (OrderParameter.orderParameter (θ b)) ^ 2 - 1 := by
      nlinarith
    exact mul_le_mul_of_nonneg_left hsub (hK b).le
  have hcross_nonneg :
      0 ≤ ∑ e : Fin (M - 1), (1 + (q : ℝ) ^ 2) * J e * crossBandCoherence q θ e := by
    refine Finset.sum_nonneg fun e _ => ?_
    have h1q : 0 ≤ 1 + (q : ℝ) ^ 2 := by positivity
    exact mul_nonneg (mul_nonneg h1q (hJ e)) (hCross e)
  linarith

end Hierarchy

/-! ### Section 3: Pulse is the Dimensional Squeeze (Linearization & Free Degrees of Freedom) -/

section DimensionalSqueeze

/-- Euclidean inner product on the total phase tangent space `NestedPhase N`. -/
def nestedInner {M : ℕ} {N : Fin M → ℕ} (u v : NestedPhase N) : ℝ :=
  ∑ b : Fin M, ∑ i : Fin (N b), u b i * v b i

/-- Exact linearization (Jacobian linear operator `L = DF(θ)`) of `nestedField q K J ω` at `θ`. -/
noncomputable def nestedLin {M : ℕ} {N : Fin M → ℕ} (q : ℕ) (K : Fin M → ℝ)
    (J : Fin (M - 1) → ℝ) (θ : NestedPhase N) :
    NestedPhase N →ₗ[ℝ] NestedPhase N where
  toFun v b i :=
    (K b / (N b : ℝ)) * ∑ j : Fin (N b), Real.cos (θ b j - θ b i) * (v b j - v b i) +
    (if hb : 0 < b.val then
      let e : Fin (M - 1) := ⟨b.val - 1, by omega⟩
      let bLo : Fin M := ⟨b.val - 1, by omega⟩
      (J e / ((N bLo : ℝ) * (N b : ℝ))) *
        ∑ j : Fin (N bLo), Real.cos ((q : ℝ) * θ bLo j - θ b i) * ((q : ℝ) * v bLo j - v b i)
    else 0) +
    (if hb : b.val + 1 < M then
      let e : Fin (M - 1) := ⟨b.val, by omega⟩
      let bHi : Fin M := ⟨b.val + 1, by omega⟩
      ((q : ℝ) * J e / ((N b : ℝ) * (N bHi : ℝ))) *
        ∑ k : Fin (N bHi), Real.cos (θ bHi k - (q : ℝ) * θ b i) * (v bHi k - (q : ℝ) * v b i)
    else 0)
  map_add' u v := by
    funext b i
    simp only [Pi.add_apply]
    have h1 :
        ∑ j : Fin (N b), Real.cos (θ b j - θ b i) * (u b j + v b j - (u b i + v b i)) =
          (∑ j : Fin (N b), Real.cos (θ b j - θ b i) * (u b j - u b i)) +
            ∑ j : Fin (N b), Real.cos (θ b j - θ b i) * (v b j - v b i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∀ (hb : 0 < b.val),
        let bLo : Fin M := ⟨b.val - 1, by omega⟩
        ∑ j : Fin (N bLo),
            Real.cos ((q : ℝ) * θ bLo j - θ b i) * ((q : ℝ) * (u bLo j + v bLo j) - (u b i + v b i)) =
          (∑ j : Fin (N bLo),
            Real.cos ((q : ℝ) * θ bLo j - θ b i) * ((q : ℝ) * u bLo j - u b i)) +
          ∑ j : Fin (N bLo),
            Real.cos ((q : ℝ) * θ bLo j - θ b i) * ((q : ℝ) * v bLo j - v b i) := by
      intro hb
      dsimp only
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have h3 : ∀ (hb : b.val + 1 < M),
        let bHi : Fin M := ⟨b.val + 1, by omega⟩
        ∑ k : Fin (N bHi),
            Real.cos (θ bHi k - (q : ℝ) * θ b i) * (u bHi k + v bHi k - (q : ℝ) * (u b i + v b i)) =
          (∑ k : Fin (N bHi),
            Real.cos (θ bHi k - (q : ℝ) * θ b i) * (u bHi k - (q : ℝ) * u b i)) +
          ∑ k : Fin (N bHi),
            Real.cos (θ bHi k - (q : ℝ) * θ b i) * (v bHi k - (q : ℝ) * v b i) := by
      intro hb
      dsimp only
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    by_cases hpos : 0 < b.val <;> by_cases hlt : b.val + 1 < M <;>
      simp only [hpos, hlt, ↓reduceDIte]
    · rw [h1, h2 hpos, h3 hlt]; ring
    · rw [h1, h2 hpos]; ring
    · rw [h1, h3 hlt]; ring
    · rw [h1]; ring
  map_smul' c v := by
    funext b i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have h1 :
        ∑ j : Fin (N b), Real.cos (θ b j - θ b i) * (c * v b j - c * v b i) =
          c * ∑ j : Fin (N b), Real.cos (θ b j - θ b i) * (v b j - v b i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∀ (hb : 0 < b.val),
        let bLo : Fin M := ⟨b.val - 1, by omega⟩
        ∑ j : Fin (N bLo),
            Real.cos ((q : ℝ) * θ bLo j - θ b i) * ((q : ℝ) * (c * v bLo j) - c * v b i) =
          c * ∑ j : Fin (N bLo),
            Real.cos ((q : ℝ) * θ bLo j - θ b i) * ((q : ℝ) * v bLo j - v b i) := by
      intro hb
      dsimp only
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have h3 : ∀ (hb : b.val + 1 < M),
        let bHi : Fin M := ⟨b.val + 1, by omega⟩
        ∑ k : Fin (N bHi),
            Real.cos (θ bHi k - (q : ℝ) * θ b i) * (c * v bHi k - (q : ℝ) * (c * v b i)) =
          c * ∑ k : Fin (N bHi),
            Real.cos (θ bHi k - (q : ℝ) * θ b i) * (v bHi k - (q : ℝ) * v b i) := by
      intro hb
      dsimp only
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    by_cases hpos : 0 < b.val <;> by_cases hlt : b.val + 1 < M <;>
      simp only [hpos, hlt, ↓reduceDIte]
    · rw [h1, h2 hpos, h3 hlt]; ring
    · rw [h1, h2 hpos]; ring
    · rw [h1, h3 hlt]; ring
    · rw [h1]; ring

/-- **Exact Gateaux linearization (`hasDerivAt_nestedField_dir`):**
`nestedLin q K J θ v` is the exact directional derivative of `nestedField q K J ω` at `θ`
along any tangent vector `v : NestedPhase N`. -/
theorem hasDerivAt_nestedField_dir {M : ℕ} {N : Fin M → ℕ} (q : ℕ) (K : Fin M → ℝ)
    (J : Fin (M - 1) → ℝ) (ω : NestedPhase N) (θ v : NestedPhase N)
    (b : Fin M) (i : Fin (N b)) :
    HasDerivAt (fun t : ℝ => nestedField q K J ω (θ + t • v) b i)
      (nestedLin q K J θ v b i) 0 := by
  have hlin : ∀ (a c : ℝ), HasDerivAt (fun t : ℝ => a + t * c) c 0 := by
    intro a c
    simpa only [zero_add, one_mul, id_eq] using
      (hasDerivAt_const (0 : ℝ) a).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const c)
  have hkur : HasDerivAt
      (fun t : ℝ => AlignmentArrow.kuramotoField (K b) (ω b) ((θ + t • v) b) i)
      ((K b / (N b : ℝ)) * ∑ j : Fin (N b), Real.cos (θ b j - θ b i) * (v b j - v b i)) 0 := by
    unfold AlignmentArrow.kuramotoField
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin (N b))),
        HasDerivAt (fun t : ℝ => Real.sin ((θ + t • v) b j - (θ + t • v) b i))
          (Real.cos (θ b j - θ b i) * (v b j - v b i)) 0 := by
      intro j _
      have harg : (fun t : ℝ => Real.sin ((θ + t • v) b j - (θ + t • v) b i)) =
          fun t : ℝ => Real.sin ((θ b j - θ b i) + t * (v b j - v b i)) := by
        funext t; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; congr 1; ring
      rw [harg]
      simpa only [zero_mul, add_zero] using (hlin (θ b j - θ b i) (v b j - v b i)).sin
    simpa only [zero_add] using (hasDerivAt_const (0 : ℝ) (ω b i)).fun_add
      ((HasDerivAt.fun_sum hterm).const_mul (K b / (N b : ℝ)))
  have hin : HasDerivAt
      (fun t : ℝ => crossIncoming q J (θ + t • v) b i)
      (if hb : 0 < b.val then
        (J ⟨b.val - 1, by omega⟩ / ((N ⟨b.val - 1, by omega⟩ : ℝ) * (N b : ℝ))) *
          ∑ j : Fin (N ⟨b.val - 1, by omega⟩),
            Real.cos ((q : ℝ) * θ ⟨b.val - 1, by omega⟩ j - θ b i) *
              ((q : ℝ) * v ⟨b.val - 1, by omega⟩ j - v b i)
      else 0) 0 := by
    by_cases hb : 0 < b.val
    · simp only [crossIncoming, hb, ↓reduceDIte]
      let bLo : Fin M := ⟨b.val - 1, by omega⟩
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin (N bLo))),
          HasDerivAt (fun t : ℝ => Real.sin ((q : ℝ) * (θ + t • v) bLo j - (θ + t • v) b i))
            (Real.cos ((q : ℝ) * θ bLo j - θ b i) * ((q : ℝ) * v bLo j - v b i)) 0 := by
        intro j _
        have harg : (fun t : ℝ => Real.sin ((q : ℝ) * (θ + t • v) bLo j - (θ + t • v) b i)) =
            fun t : ℝ => Real.sin (((q : ℝ) * θ bLo j - θ b i) + t * ((q : ℝ) * v bLo j - v b i)) := by
          funext t; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; congr 1; ring
        rw [harg]
        simpa only [zero_mul, add_zero] using
          (hlin ((q : ℝ) * θ bLo j - θ b i) ((q : ℝ) * v bLo j - v b i)).sin
      exact (HasDerivAt.fun_sum hterm).const_mul _
    · simp only [crossIncoming, hb, ↓reduceDIte]
      exact hasDerivAt_const 0 0
  have hout : HasDerivAt
      (fun t : ℝ => crossOutgoing q J (θ + t • v) b i)
      (if hb : b.val + 1 < M then
        ((q : ℝ) * J ⟨b.val, by omega⟩ / ((N b : ℝ) * (N ⟨b.val + 1, by omega⟩ : ℝ))) *
          ∑ k : Fin (N ⟨b.val + 1, by omega⟩),
            Real.cos (θ ⟨b.val + 1, by omega⟩ k - (q : ℝ) * θ b i) *
              (v ⟨b.val + 1, by omega⟩ k - (q : ℝ) * v b i)
      else 0) 0 := by
    by_cases hb : b.val + 1 < M
    · simp only [crossOutgoing, hb, ↓reduceDIte]
      let bHi : Fin M := ⟨b.val + 1, by omega⟩
      have hterm : ∀ k ∈ (Finset.univ : Finset (Fin (N bHi))),
          HasDerivAt (fun t : ℝ => Real.sin ((θ + t • v) bHi k - (q : ℝ) * (θ + t • v) b i))
            (Real.cos (θ bHi k - (q : ℝ) * θ b i) * (v bHi k - (q : ℝ) * v b i)) 0 := by
        intro k _
        have harg : (fun t : ℝ => Real.sin ((θ + t • v) bHi k - (q : ℝ) * (θ + t • v) b i)) =
            fun t : ℝ => Real.sin ((θ bHi k - (q : ℝ) * θ b i) + t * (v bHi k - (q : ℝ) * v b i)) := by
          funext t; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; congr 1; ring
        rw [harg]
        simpa only [zero_mul, add_zero] using
          (hlin (θ bHi k - (q : ℝ) * θ b i) (v bHi k - (q : ℝ) * v b i)).sin
      exact (HasDerivAt.fun_sum hterm).const_mul _
    · simp only [crossOutgoing, hb, ↓reduceDIte]
      exact hasDerivAt_const 0 0
  exact (hkur.fun_add hin).fun_add hout

/-- Linearized Lyapunov contraction quadratic form `⟨v, L v⟩` measuring the instantaneous
contraction rate `d/dt (½ ‖δθ‖²)` along tangent direction `v`. -/
noncomputable def nestedQuadForm {M : ℕ} {N : Fin M → ℕ} (q : ℕ) (K : Fin M → ℝ)
    (J : Fin (M - 1) → ℝ) (θ : NestedPhase N) (v : NestedPhase N) : ℝ :=
  nestedInner v (nestedLin q K J θ v)

/-- **Universal quadratic-form identity (`nestedQuadForm_eq`):**
For EVERY phase configuration `θ` and tangent perturbation `v`,
`⟨v, L v⟩ = - ∑_b (K_b / (2 N_b)) ∑_{i,j} cos(θ_{b,j} - θ_{b,i}) (v_{b,j} - v_{b,i})²`
`           - ∑_e (J_e / (N_b N_{b'})) ∑_{j,k} cos(q θ_{b,j} - θ_{b',k}) (q v_{b,j} - v_{b',k})²`. -/
theorem nestedQuadForm_eq {M : ℕ} {N : Fin M → ℕ} (q : ℕ) (K : Fin M → ℝ)
    (J : Fin (M - 1) → ℝ) (θ v : NestedPhase N) :
    nestedQuadForm q K J θ v =
      -(∑ b : Fin M, (K b / (2 * (N b : ℝ))) *
          ∑ i : Fin (N b), ∑ j : Fin (N b),
            Real.cos (θ b j - θ b i) * (v b j - v b i) ^ 2) -
      ∑ e : Fin (M - 1), (J e / ((N (bandLo e) : ℝ) * (N (bandHi e) : ℝ))) *
          ∑ j : Fin (N (bandLo e)), ∑ k : Fin (N (bandHi e)),
            Real.cos ((q : ℝ) * θ (bandLo e) j - θ (bandHi e) k) *
              ((q : ℝ) * v (bandLo e) j - v (bandHi e) k) ^ 2 := by
  unfold nestedQuadForm nestedInner nestedLin
  simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_add, Finset.sum_add_distrib]
  have hintra :
      (∑ b : Fin M, ∑ i : Fin (N b),
        v b i * ((K b / (N b : ℝ)) *
          ∑ j : Fin (N b), Real.cos (θ b j - θ b i) * (v b j - v b i))) =
      -(∑ b : Fin M, (K b / (2 * (N b : ℝ))) *
          ∑ i : Fin (N b), ∑ j : Fin (N b),
            Real.cos (θ b j - θ b i) * (v b j - v b i) ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hswap :
        (∑ i : Fin (N b), ∑ j : Fin (N b),
          Real.cos (θ b j - θ b i) * (v b i * (v b j - v b i))) =
        (∑ i : Fin (N b), ∑ j : Fin (N b),
          Real.cos (θ b j - θ b i) * (v b j * (v b i - v b j))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← Real.cos_neg (θ b j - θ b i), neg_sub]
    have hsq :
        2 * (∑ i : Fin (N b), ∑ j : Fin (N b),
          Real.cos (θ b j - θ b i) * (v b i * (v b j - v b i))) =
        -(∑ i : Fin (N b), ∑ j : Fin (N b),
          Real.cos (θ b j - θ b i) * (v b j - v b i) ^ 2) := by
      have hadd :
          (∑ i : Fin (N b), ∑ j : Fin (N b),
            Real.cos (θ b j - θ b i) * (v b i * (v b j - v b i))) +
          (∑ i : Fin (N b), ∑ j : Fin (N b),
            Real.cos (θ b j - θ b i) * (v b j * (v b i - v b j))) =
          -(∑ i : Fin (N b), ∑ j : Fin (N b),
            Real.cos (θ b j - θ b i) * (v b j - v b i) ^ 2) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    have hrewrite :
        (∑ i : Fin (N b), v b i * ((K b / (N b : ℝ)) *
          ∑ j : Fin (N b), Real.cos (θ b j - θ b i) * (v b j - v b i))) =
        (K b / (N b : ℝ)) * (∑ i : Fin (N b), ∑ j : Fin (N b),
          Real.cos (θ b j - θ b i) * (v b i * (v b j - v b i))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrewrite]
    have hhalf :
        (∑ i : Fin (N b), ∑ j : Fin (N b),
          Real.cos (θ b j - θ b i) * (v b i * (v b j - v b i))) =
        -(1 / 2) * (∑ i : Fin (N b), ∑ j : Fin (N b),
          Real.cos (θ b j - θ b i) * (v b j - v b i) ^ 2) := by linarith
    rw [hhalf]
    ring
  have hin :
      (∑ b : Fin M, ∑ i : Fin (N b),
        v b i *
          (if hb : 0 < b.val then
            (J ⟨b.val - 1, by omega⟩ / ((N ⟨b.val - 1, by omega⟩ : ℝ) * (N b : ℝ))) *
              ∑ j : Fin (N ⟨b.val - 1, by omega⟩),
                Real.cos ((q : ℝ) * θ ⟨b.val - 1, by omega⟩ j - θ b i) *
                  ((q : ℝ) * v ⟨b.val - 1, by omega⟩ j - v b i)
          else 0)) =
      ∑ e : Fin (M - 1), (J e / ((N (bandLo e) : ℝ) * (N (bandHi e) : ℝ))) *
        ∑ j : Fin (N (bandLo e)), ∑ k : Fin (N (bandHi e)),
          Real.cos ((q : ℝ) * θ (bandLo e) j - θ (bandHi e) k) *
            ((q : ℝ) * v (bandLo e) j - v (bandHi e) k) * v (bandHi e) k := by
    have hband : ∀ b : Fin M,
        (∑ i : Fin (N b),
          v b i *
            (if hb : 0 < b.val then
              (J ⟨b.val - 1, by omega⟩ / ((N ⟨b.val - 1, by omega⟩ : ℝ) * (N b : ℝ))) *
                ∑ j : Fin (N ⟨b.val - 1, by omega⟩),
                  Real.cos ((q : ℝ) * θ ⟨b.val - 1, by omega⟩ j - θ b i) *
                    ((q : ℝ) * v ⟨b.val - 1, by omega⟩ j - v b i)
            else 0)) =
        if hb : 0 < b.val then
          (J ⟨b.val - 1, by omega⟩ / ((N (bandLo ⟨b.val - 1, by omega⟩) : ℝ) * (N (bandHi ⟨b.val - 1, by omega⟩) : ℝ))) *
            ∑ j : Fin (N (bandLo ⟨b.val - 1, by omega⟩)), ∑ k : Fin (N (bandHi ⟨b.val - 1, by omega⟩)),
              Real.cos ((q : ℝ) * θ (bandLo ⟨b.val - 1, by omega⟩) j - θ (bandHi ⟨b.val - 1, by omega⟩) k) *
                ((q : ℝ) * v (bandLo ⟨b.val - 1, by omega⟩) j - v (bandHi ⟨b.val - 1, by omega⟩) k) *
                v (bandHi ⟨b.val - 1, by omega⟩) k
        else 0 := by
      intro b
      by_cases hb : 0 < b.val
      · simp only [hb, ↓reduceDIte]
        set e : Fin (M - 1) := ⟨b.val - 1, by omega⟩
        have hhi : bandHi e = b := Fin.ext (by simp [bandHi, e]; omega)
        have hlo : bandLo e = ⟨b.val - 1, by omega⟩ := rfl
        rw [hhi, hlo, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      · simp [hb]
    simp_rw [hband]
    exact sum_dite_pos_eq_sum_edges (fun e =>
      (J e / ((N (bandLo e) : ℝ) * (N (bandHi e) : ℝ))) *
        ∑ j : Fin (N (bandLo e)), ∑ k : Fin (N (bandHi e)),
          Real.cos ((q : ℝ) * θ (bandLo e) j - θ (bandHi e) k) *
            ((q : ℝ) * v (bandLo e) j - v (bandHi e) k) * v (bandHi e) k)
  have hout :
      (∑ b : Fin M, ∑ i : Fin (N b),
        v b i *
          (if hb : b.val + 1 < M then
            ((q : ℝ) * J ⟨b.val, by omega⟩ / ((N b : ℝ) * (N ⟨b.val + 1, by omega⟩ : ℝ))) *
              ∑ k : Fin (N ⟨b.val + 1, by omega⟩),
                Real.cos (θ ⟨b.val + 1, by omega⟩ k - (q : ℝ) * θ b i) *
                  (v ⟨b.val + 1, by omega⟩ k - (q : ℝ) * v b i)
          else 0)) =
      -(∑ e : Fin (M - 1), (J e / ((N (bandLo e) : ℝ) * (N (bandHi e) : ℝ))) *
        ∑ j : Fin (N (bandLo e)), ∑ k : Fin (N (bandHi e)),
          Real.cos ((q : ℝ) * θ (bandLo e) j - θ (bandHi e) k) *
            ((q : ℝ) * v (bandLo e) j - v (bandHi e) k) * ((q : ℝ) * v (bandLo e) j)) := by
    have hband : ∀ b : Fin M,
        (∑ i : Fin (N b),
          v b i *
            (if hb : b.val + 1 < M then
              ((q : ℝ) * J ⟨b.val, by omega⟩ / ((N b : ℝ) * (N ⟨b.val + 1, by omega⟩ : ℝ))) *
                ∑ k : Fin (N ⟨b.val + 1, by omega⟩),
                  Real.cos (θ ⟨b.val + 1, by omega⟩ k - (q : ℝ) * θ b i) *
                    (v ⟨b.val + 1, by omega⟩ k - (q : ℝ) * v b i)
            else 0)) =
        if hb : b.val + 1 < M then
          -((J ⟨b.val, by omega⟩ / ((N (bandLo ⟨b.val, by omega⟩) : ℝ) * (N (bandHi ⟨b.val, by omega⟩) : ℝ))) *
            ∑ j : Fin (N (bandLo ⟨b.val, by omega⟩)), ∑ k : Fin (N (bandHi ⟨b.val, by omega⟩)),
              Real.cos ((q : ℝ) * θ (bandLo ⟨b.val, by omega⟩) j - θ (bandHi ⟨b.val, by omega⟩) k) *
                ((q : ℝ) * v (bandLo ⟨b.val, by omega⟩) j - v (bandHi ⟨b.val, by omega⟩) k) *
                ((q : ℝ) * v (bandLo ⟨b.val, by omega⟩) j))
        else 0 := by
      intro b
      by_cases hb : b.val + 1 < M
      · simp only [hb, ↓reduceDIte]
        set e : Fin (M - 1) := ⟨b.val, by omega⟩
        have hlo : bandLo e = b := Fin.ext (by simp [bandLo, e])
        have hhi : bandHi e = ⟨b.val + 1, by omega⟩ := rfl
        rw [hlo, hhi, ← neg_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hcos : Real.cos (θ ⟨b.val + 1, by omega⟩ k - (q : ℝ) * θ b i) =
            Real.cos ((q : ℝ) * θ b i - θ ⟨b.val + 1, by omega⟩ k) := by
          rw [← Real.cos_neg, neg_sub]
        rw [hcos]
        ring
      · simp [hb]
    simp_rw [hband]
    rw [sum_dite_lt_eq_sum_edges (fun e =>
      -((J e / ((N (bandLo e) : ℝ) * (N (bandHi e) : ℝ))) *
        ∑ j : Fin (N (bandLo e)), ∑ k : Fin (N (bandHi e)),
          Real.cos ((q : ℝ) * θ (bandLo e) j - θ (bandHi e) k) *
            ((q : ℝ) * v (bandLo e) j - v (bandHi e) k) * ((q : ℝ) * v (bandLo e) j))),
      Finset.sum_neg_distrib]
  rw [hintra, hin, hout]
  have hcross :
      (∑ e : Fin (M - 1), (J e / ((N (bandLo e) : ℝ) * (N (bandHi e) : ℝ))) *
        ∑ j : Fin (N (bandLo e)), ∑ k : Fin (N (bandHi e)),
          Real.cos ((q : ℝ) * θ (bandLo e) j - θ (bandHi e) k) *
            ((q : ℝ) * v (bandLo e) j - v (bandHi e) k) * v (bandHi e) k) -
      (∑ e : Fin (M - 1), (J e / ((N (bandLo e) : ℝ) * (N (bandHi e) : ℝ))) *
        ∑ j : Fin (N (bandLo e)), ∑ k : Fin (N (bandHi e)),
          Real.cos ((q : ℝ) * θ (bandLo e) j - θ (bandHi e) k) *
            ((q : ℝ) * v (bandLo e) j - v (bandHi e) k) * ((q : ℝ) * v (bandLo e) j)) =
      -(∑ e : Fin (M - 1), (J e / ((N (bandLo e) : ℝ) * (N (bandHi e) : ℝ))) *
        ∑ j : Fin (N (bandLo e)), ∑ k : Fin (N (bandHi e)),
          Real.cos ((q : ℝ) * θ (bandLo e) j - θ (bandHi e) k) *
            ((q : ℝ) * v (bandLo e) j - v (bandHi e) k) ^ 2) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← mul_sub, ← mul_neg, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  linarith

/-- Total dimension of the phase space `NestedPhase N` equals `totalOscillators N = ∑ b, N b`. -/
theorem finrank_nestedPhase {M : ℕ} (N : Fin M → ℕ) :
    Module.finrank ℝ (NestedPhase N) = totalOscillators N := by
  unfold NestedPhase totalOscillators
  rw [Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp

/-- Linear map computing each band's phase sum `v ↦ (b ↦ ∑_i v_{b,i})`. -/
def bandSumMap {M : ℕ} (N : Fin M → ℕ) : NestedPhase N →ₗ[ℝ] (Fin M → ℝ) where
  toFun v b := ∑ i : Fin (N b), v b i
  map_add' u v := by funext b; simp [Finset.sum_add_distrib]
  map_smul' c v := by funext b; simp [Finset.mul_sum]

/-- Linear map embedding `M` collective band phases (one per band) as constant vectors within each
band: `c ↦ (b, i ↦ c b)`. -/
def bandConstMap {M : ℕ} (N : Fin M → ℕ) : (Fin M → ℝ) →ₗ[ℝ] NestedPhase N where
  toFun c b _ := c b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Intra-band relative phase subspace `{v | ∀ b, ∑_i v_{b,i} = 0}` (dimension `(∑ N_b) - M`). -/
def relativeSubspace {M : ℕ} (N : Fin M → ℕ) : Submodule ℝ (NestedPhase N) :=
  LinearMap.ker (bandSumMap N)

/-- Collective band-mean phase subspace `{v | ∀ b i j, v_{b,i} = v_{b,j}}` (dimension `M`). -/
def bandMeanSubspace {M : ℕ} (N : Fin M → ℕ) : Submodule ℝ (NestedPhase N) :=
  LinearMap.range (bandConstMap N)

theorem finrank_bandMeanSubspace {M : ℕ} {N : Fin M → ℕ} (hN : ∀ b, 1 ≤ N b) :
    Module.finrank ℝ (bandMeanSubspace N) = M := by
  have hinj : Function.Injective (bandConstMap N) := by
    intro c₁ c₂ hEq
    funext b
    exact congrFun (congrFun hEq b) ⟨0, Nat.succ_le_iff.mp (hN b)⟩
  unfold bandMeanSubspace
  rw [LinearMap.finrank_range_of_inj hinj]
  simp

theorem finrank_relativeSubspace {M : ℕ} {N : Fin M → ℕ} (hN : ∀ b, 1 ≤ N b) :
    Module.finrank ℝ (relativeSubspace N) + M = totalOscillators N := by
  have hsurj : Function.Surjective (bandSumMap N) := by
    intro c
    refine ⟨fun b i => if i.val = 0 then c b else 0, ?_⟩
    funext b
    change ∑ i : Fin (N b), (if i.val = 0 then c b else 0) = c b
    rw [Finset.sum_eq_single (⟨0, Nat.succ_le_iff.mp (hN b)⟩ : Fin (N b))]
    · simp
    · intro i _ hne
      have hv : i.val ≠ 0 := fun h => hne (Fin.ext h)
      simp [hv]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hrk := LinearMap.finrank_range_add_finrank_ker (bandSumMap N)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi_fintype,
    finrank_nestedPhase] at hrk
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hrk
  unfold relativeSubspace
  omega

theorem isCompl_relative_bandMean {M : ℕ} {N : Fin M → ℕ} (hN : ∀ b, 1 ≤ N b) :
    IsCompl (relativeSubspace N) (bandMeanSubspace N) := by
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro v ⟨hvRel, ⟨c, rfl⟩⟩
    funext b i
    have hsum : ∑ _ : Fin (N b), c b = 0 := congrFun hvRel b
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hNb : (N b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hN b; omega)
    rcases mul_eq_zero.mp hsum with h0 | hc0
    · exact (hNb h0).elim
    · exact hc0
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    let c : Fin M → ℝ := fun b => (∑ i : Fin (N b), v b i) / (N b : ℝ)
    let u : NestedPhase N := v - bandConstMap N c
    have hu : u ∈ relativeSubspace N := by
      funext b
      have hNb : (N b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hN b; omega)
      change ∑ i : Fin (N b), (v b i - c b) = 0
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, c]
      field_simp [hNb]
      ring
    have hsplit : v = u + bandConstMap N c := by simp [u]
    rw [hsplit]
    exact Submodule.add_mem_sup hu ⟨c, rfl⟩

/-- At a `JointPulse q θ`, the quadratic form simplifies to an exact negative sum of squares. -/
theorem nestedQuadForm_at_pulse {M : ℕ} {N : Fin M → ℕ} (hN : ∀ b, 1 ≤ N b)
    (q : ℕ) (K : Fin M → ℝ) (J : Fin (M - 1) → ℝ)
    {θ : NestedPhase N} (hPulse : JointPulse q θ) (v : NestedPhase N) :
    nestedQuadForm q K J θ v =
      -(∑ b : Fin M, (K b / (2 * (N b : ℝ))) *
          ∑ i : Fin (N b), ∑ j : Fin (N b), (v b j - v b i) ^ 2) -
      ∑ e : Fin (M - 1), (J e / ((N (bandLo e) : ℝ) * (N (bandHi e) : ℝ))) *
          ∑ j : Fin (N (bandLo e)), ∑ k : Fin (N (bandHi e)),
            ((q : ℝ) * v (bandLo e) j - v (bandHi e) k) ^ 2 := by
  rw [nestedQuadForm_eq]
  obtain ⟨hAligned, hcomm⟩ := (jointPulse_iff hN q θ).mp hPulse
  have hcos_intra : ∀ b i j, Real.cos (θ b j - θ b i) = 1 :=
    fun b => (AlignmentArrow.fullPhaseAlignment_iff_cos_eq_one (hN b) (θ b)).mp (hAligned b)
  have hcos_cross : ∀ e j k, Real.cos ((q : ℝ) * θ (bandLo e) j - θ (bandHi e) k) = 1 :=
    fun e j k => (cos_sub_eq_one_iff_exp_eq _ _).mpr (hcomm e j k)
  simp only [hcos_intra, hcos_cross, one_mul]

/-- At the pulse, every nonzero intra-band relative perturbation `v ∈ relativeSubspace N` strictly
contracts (`nestedQuadForm < 0`). -/
theorem pulse_contracts_relativeSubspace {M : ℕ} {N : Fin M → ℕ} (hN : ∀ b, 1 ≤ N b)
    (q : ℕ) {K : Fin M → ℝ} (hK : ∀ b, 0 < K b)
    {J : Fin (M - 1) → ℝ} (hJ : ∀ e, 0 ≤ J e)
    {θ : NestedPhase N} (hPulse : JointPulse q θ)
    {v : NestedPhase N} (hv : v ∈ relativeSubspace N) (hne : v ≠ 0) :
    nestedQuadForm q K J θ v < 0 := by
  rw [nestedQuadForm_at_pulse hN q K J hPulse v]
  have hcross_nonneg :
      0 ≤ ∑ e : Fin (M - 1), (J e / ((N (bandLo e) : ℝ) * (N (bandHi e) : ℝ))) *
        ∑ j : Fin (N (bandLo e)), ∑ k : Fin (N (bandHi e)),
          ((q : ℝ) * v (bandLo e) j - v (bandHi e) k) ^ 2 := by
    refine Finset.sum_nonneg fun e _ => mul_nonneg ?_ ?_
    · have hJe := hJ e; positivity
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hband_eq : ∀ b : Fin M,
      (K b / (2 * (N b : ℝ))) * ∑ i : Fin (N b), ∑ j : Fin (N b), (v b j - v b i) ^ 2 =
        K b * ∑ i : Fin (N b), (v b i) ^ 2 := by
    intro b
    have hNb : (N b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hN b; omega)
    have hsum0 : ∑ i : Fin (N b), v b i = 0 := congrFun hv b
    have hexpand :
        ∑ i : Fin (N b), ∑ j : Fin (N b), (v b j - v b i) ^ 2 =
          2 * (N b : ℝ) * (∑ i : Fin (N b), (v b i) ^ 2) := by
      have h1 :
          ∑ i : Fin (N b), ∑ j : Fin (N b), (v b j - v b i) ^ 2 =
            ∑ i : Fin (N b), ∑ j : Fin (N b), ((v b j) ^ 2 - 2 * v b i * v b j + (v b i) ^ 2) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h1]
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hmid : ∑ i : Fin (N b), ∑ j : Fin (N b), 2 * v b i * v b j = 0 := by
        have hfact :
            ∑ i : Fin (N b), ∑ j : Fin (N b), 2 * v b i * v b j =
              2 * (∑ i : Fin (N b), v b i) * (∑ j : Fin (N b), v b j) := by
          rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hfact, hsum0]
        ring
      rw [hmid]
      have hright : ∑ i : Fin (N b), (N b : ℝ) * (v b i) ^ 2 =
          (N b : ℝ) * ∑ i : Fin (N b), (v b i) ^ 2 := (Finset.mul_sum _ _ _).symm
      rw [hright]
      ring
    rw [hexpand]
    field_simp [hNb]
  simp_rw [hband_eq]
  have hpos : 0 < ∑ b : Fin M, K b * ∑ i : Fin (N b), (v b i) ^ 2 := by
    have hex : ∃ b : Fin M, ∃ i : Fin (N b), v b i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      funext b i
      exact hall b i
    obtain ⟨b₀, i₀, hvi₀⟩ := hex
    refine Finset.sum_pos' (fun b _ => mul_nonneg (hK b).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)) ?_
    refine ⟨b₀, Finset.mem_univ b₀, mul_pos (hK b₀) ?_⟩
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hvi₀⟩
  linarith

/-- At the pulse, ANY subspace `W` of non-contracting directions (`∀ v ∈ W, 0 ≤ ⟨v, L v⟩`) has
dimension at most `M` (one collective phase per band). -/
theorem pulse_free_dim_le_M {M : ℕ} {N : Fin M → ℕ} (hN : ∀ b, 1 ≤ N b)
    (q : ℕ) {K : Fin M → ℝ} (hK : ∀ b, 0 < K b)
    {J : Fin (M - 1) → ℝ} (hJ : ∀ e, 0 ≤ J e)
    {θ : NestedPhase N} (hPulse : JointPulse q θ)
    (W : Submodule ℝ (NestedPhase N))
    (hFree : ∀ v ∈ W, 0 ≤ nestedQuadForm q K J θ v) :
    Module.finrank ℝ W ≤ M := by
  have hinf : W ⊓ relativeSubspace N = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro v ⟨hvW, hvRel⟩
    by_contra hne
    have hlt := pulse_contracts_relativeSubspace hN q hK hJ hPulse hvRel hne
    linarith [hFree v hvW]
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq W (relativeSubspace N)
  rw [hinf, finrank_bot, add_zero] at hadd
  have hsup_le : Module.finrank ℝ ↥(W ⊔ relativeSubspace N) ≤ totalOscillators N := by
    rw [← finrank_nestedPhase N]
    exact Submodule.finrank_le _
  have hrel := finrank_relativeSubspace hN
  omega

/-- Sharp pulse kernel collapse: when `1 ≤ M`, `K_b > 0`, and `J_e > 0`, the exact neutral kernel
`ker (nestedLin q K J θ)` at the pulse collapses to dimension `1 ≤ M` (the single locked
commensurate pulse phase `v_{b,i} = q^b`). -/
theorem pulse_ker_dim_eq_one {M : ℕ} (hM : 1 ≤ M) {N : Fin M → ℕ} (hN : ∀ b, 1 ≤ N b)
    (q : ℕ) {K : Fin M → ℝ} (hK : ∀ b, 0 < K b)
    {J : Fin (M - 1) → ℝ} (hJ : ∀ e, 0 < J e)
    {θ : NestedPhase N} (hPulse : JointPulse q θ) :
    Module.finrank ℝ (LinearMap.ker (nestedLin q K J θ)) = 1 := by
  let g : NestedPhase N := fun b _ => (q : ℝ) ^ b.val
  have hg_mem : g ∈ LinearMap.ker (nestedLin q K J θ) := by
    rw [LinearMap.mem_ker]
    funext b i
    change nestedLin q K J θ g b i = 0
    unfold nestedLin
    simp only [LinearMap.coe_mk, AddHom.coe_mk, g, sub_self, mul_zero, Finset.sum_const_zero,
      zero_add]
    have h1 :
        (if hb : 0 < b.val then
          let e : Fin (M - 1) := ⟨b.val - 1, by omega⟩
          let bLo : Fin M := ⟨b.val - 1, by omega⟩
          (J e / ((N bLo : ℝ) * (N b : ℝ))) *
            ∑ j : Fin (N bLo), Real.cos ((q : ℝ) * θ bLo j - θ b i) *
              ((q : ℝ) * (q : ℝ) ^ bLo.val - (q : ℝ) ^ b.val)
        else 0) = 0 := by
      by_cases hb : 0 < b.val
      · simp only [hb, ↓reduceDIte]
        have hpow : (q : ℝ) * (q : ℝ) ^ (b.val - 1) = (q : ℝ) ^ b.val := by
          rw [← pow_succ', Nat.sub_add_cancel hb]
        simp [hpow]
      · simp [hb]
    have h2 :
        (if hb : b.val + 1 < M then
          let e : Fin (M - 1) := ⟨b.val, by omega⟩
          let bHi : Fin M := ⟨b.val + 1, by omega⟩
          ((q : ℝ) * J e / ((N b : ℝ) * (N bHi : ℝ))) *
            ∑ k : Fin (N bHi), Real.cos (θ bHi k - (q : ℝ) * θ b i) *
              ((q : ℝ) ^ bHi.val - (q : ℝ) * (q : ℝ) ^ b.val)
        else 0) = 0 := by
      by_cases hb : b.val + 1 < M
      · simp only [hb, ↓reduceDIte]
        have hpow : (q : ℝ) ^ (b.val + 1) = (q : ℝ) * (q : ℝ) ^ b.val := by rw [pow_succ']
        simp [hpow]
      · simp [hb]
    rw [h1, h2, add_zero]
  have hg_ne : g ≠ 0 := by
    intro h0
    have hval := congrFun (congrFun h0 ⟨0, Nat.succ_le_iff.mp hM⟩)
      ⟨0, Nat.succ_le_iff.mp (hN ⟨0, Nat.succ_le_iff.mp hM⟩)⟩
    simp [g] at hval
  have hker_eq : LinearMap.ker (nestedLin q K J θ) = Submodule.span ℝ {g} := by
    apply le_antisymm
    · intro v hv
      have hquad0 : nestedQuadForm q K J θ v = 0 := by
        unfold nestedQuadForm nestedInner
        rw [LinearMap.mem_ker.mp hv]
        simp
      rw [nestedQuadForm_at_pulse hN q K J hPulse v] at hquad0
      have hintra_nonneg : ∀ b : Fin M,
          0 ≤ (K b / (2 * (N b : ℝ))) *
            ∑ i : Fin (N b), ∑ j : Fin (N b), (v b j - v b i) ^ 2 := fun b =>
        mul_nonneg (by have := (hK b).le; positivity)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hcross_nonneg : ∀ e : Fin (M - 1),
          0 ≤ (J e / ((N (bandLo e) : ℝ) * (N (bandHi e) : ℝ))) *
            ∑ j : Fin (N (bandLo e)), ∑ k : Fin (N (bandHi e)),
              ((q : ℝ) * v (bandLo e) j - v (bandHi e) k) ^ 2 := fun e =>
        mul_nonneg (by have := (hJ e).le; positivity)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hintra_sum0 :
          ∑ b : Fin M, (K b / (2 * (N b : ℝ))) *
            ∑ i : Fin (N b), ∑ j : Fin (N b), (v b j - v b i) ^ 2 = 0 := by
        have h1 : 0 ≤ ∑ b : Fin M, (K b / (2 * (N b : ℝ))) *
            ∑ i : Fin (N b), ∑ j : Fin (N b), (v b j - v b i) ^ 2 :=
          Finset.sum_nonneg fun b _ => hintra_nonneg b
        have h2 : 0 ≤ ∑ e : Fin (M - 1), (J e / ((N (bandLo e) : ℝ) * (N (bandHi e) : ℝ))) *
            ∑ j : Fin (N (bandLo e)), ∑ k : Fin (N (bandHi e)),
              ((q : ℝ) * v (bandLo e) j - v (bandHi e) k) ^ 2 :=
          Finset.sum_nonneg fun e _ => hcross_nonneg e
        linarith
      have hcross_sum0 :
          ∑ e : Fin (M - 1), (J e / ((N (bandLo e) : ℝ) * (N (bandHi e) : ℝ))) *
            ∑ j : Fin (N (bandLo e)), ∑ k : Fin (N (bandHi e)),
              ((q : ℝ) * v (bandLo e) j - v (bandHi e) k) ^ 2 = 0 := by linarith
      have hconst_band : ∀ b : Fin M, ∀ i j : Fin (N b), v b j = v b i := by
        intro b i j
        have hb0 := (Finset.sum_eq_zero_iff_of_nonneg fun b' _ => hintra_nonneg b').mp
          hintra_sum0 b (Finset.mem_univ b)
        have hcoeff : 0 < K b / (2 * (N b : ℝ)) :=
          div_pos (hK b) (mul_pos two_pos (Nat.cast_pos.mpr (Nat.succ_le_iff.mp (hN b))))
        have hdbl0 : ∑ i' : Fin (N b), ∑ j' : Fin (N b), (v b j' - v b i') ^ 2 = 0 := by
          rcases mul_eq_zero.mp hb0 with h0 | h1
          · linarith
          · exact h1
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hdbl0 i (Finset.mem_univ i)
        have hij0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp
          hi0 j (Finset.mem_univ j)
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hij0)
      have hstep : ∀ e : Fin (M - 1), ∀ j k, (q : ℝ) * v (bandLo e) j = v (bandHi e) k := by
        intro e j k
        have he0 := (Finset.sum_eq_zero_iff_of_nonneg fun e' _ => hcross_nonneg e').mp
          hcross_sum0 e (Finset.mem_univ e)
        have hcoeff : 0 < J e / ((N (bandLo e) : ℝ) * (N (bandHi e) : ℝ)) :=
          div_pos (hJ e) (mul_pos (Nat.cast_pos.mpr (Nat.succ_le_iff.mp (hN _)))
            (Nat.cast_pos.mpr (Nat.succ_le_iff.mp (hN _))))
        have hdbl0 : ∑ j' : Fin (N (bandLo e)), ∑ k' : Fin (N (bandHi e)),
            ((q : ℝ) * v (bandLo e) j' - v (bandHi e) k') ^ 2 = 0 := by
          rcases mul_eq_zero.mp he0 with h0 | h1
          · linarith
          · exact h1
        have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hdbl0 j (Finset.mem_univ j)
        have hjk0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp
          hj0 k (Finset.mem_univ k)
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hjk0)
      let c₀ : ℝ := v ⟨0, Nat.succ_le_iff.mp hM⟩ ⟨0, Nat.succ_le_iff.mp (hN _)⟩
      have hv_eq : v = c₀ • g := by
        have hind : ∀ (m : ℕ) (hm : m < M) (i : Fin (N ⟨m, hm⟩)),
            v ⟨m, hm⟩ i = c₀ * (q : ℝ) ^ m := by
          intro m
          induction m with
          | zero =>
            intro hm i
            simpa [c₀] using hconst_band ⟨0, hm⟩ ⟨0, Nat.succ_le_iff.mp (hN _)⟩ i
          | succ m ih =>
            intro hm i
            let e : Fin (M - 1) := ⟨m, by omega⟩
            have hhi : bandHi e = ⟨m + 1, hm⟩ := rfl
            have hlo : bandLo e = ⟨m, by omega⟩ := rfl
            have hrec := hstep e ⟨0, Nat.succ_le_iff.mp (hN _)⟩ (hhi.symm ▸ i)
            have hprev := ih (by omega) ⟨0, Nat.succ_le_iff.mp (hN _)⟩
            change (q : ℝ) * v ⟨m, by omega⟩ ⟨0, Nat.succ_le_iff.mp (hN _)⟩ = v ⟨m + 1, hm⟩ i at hrec
            rw [← hrec, hprev, pow_succ]
            ring
        funext b i
        exact hind b.val b.isLt i
      rw [hv_eq]
      exact Submodule.smul_mem _ c₀ (Submodule.subset_span (Set.mem_singleton g))
    · rw [Submodule.span_le]
      rintro _ rfl
      exact hg_mem
  rw [hker_eq]
  exact finrank_span_singleton hg_ne

/-- Equally spaced splay configuration in every band (between pulses, incoherent):
`θ_{b,j} = 2π j / N_b`. -/
noncomputable def splayNestedPhase {M : ℕ} (N : Fin M → ℕ) : NestedPhase N :=
  fun b j => 2 * Real.pi * (j.val : ℝ) / (N b : ℝ)

/-- Harmonic vanishing at the splay state: if `1 ≤ n` and `¬ (n ∣ m)` (e.g. `m = 1` with `n ≥ 2`,
or `m = q` with `¬ (n ∣ q)`), then the `m`-th harmonic phase sum vanishes:
`∑_{j : Fin n} exp(i (m · 2π j / n - α)) = 0`, hence both its cosine and sine sums vanish. -/
theorem splay_harmonic_sum_zero {n m : ℕ} (hn : 1 ≤ n) (hndiv : ¬ (n ∣ m)) (α : ℝ) :
    (∑ j : Fin n, Real.cos ((m : ℝ) * (2 * Real.pi * (j.val : ℝ) / (n : ℝ)) - α) = 0) ∧
    (∑ j : Fin n, Real.sin ((m : ℝ) * (2 * Real.pi * (j.val : ℝ) / (n : ℝ)) - α) = 0) := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (n : ℂ))
  have hζ_ne_one : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiv : (m : ℂ) / (n : ℂ) = (k : ℂ) := by
      have hmul : (2 * Real.pi * Complex.I) * ((m : ℂ) / (n : ℂ)) =
          (2 * Real.pi * Complex.I) * (k : ℂ) := by
        calc
          (2 * Real.pi * Complex.I) * ((m : ℂ) / (n : ℂ))
              = 2 * Real.pi * Complex.I * (m : ℂ) / (n : ℂ) := by ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          _ = (2 * Real.pi * Complex.I) * (k : ℂ) := by ring
      exact mul_left_cancel₀ h2piI hmul
    have hEqC : (m : ℂ) = (n : ℂ) * (k : ℂ) := by
      have h := (div_eq_iff hnC).mp hdiv
      rw [h, mul_comm]
    have hEqZ : (m : ℤ) = (n : ℤ) * k := by
      exact_mod_cast hEqC
    have hdvdZ : (n : ℤ) ∣ (m : ℤ) := ⟨k, hEqZ⟩
    exact hndiv (Int.ofNat_dvd.mp hdvdZ)
  have hζ_pow : ζ ^ n = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : (n : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (n : ℂ)) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hnC]
    rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hgeom : ∑ j : Fin n, ζ ^ j.val = 0 := by
    rw [Fin.sum_univ_eq_sum_range]
    have h := geom_sum_mul ζ n
    rw [hζ_pow, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hζ_ne_one)
  have hexp_sum :
      ∑ j : Fin n,
        Complex.exp (Complex.I * (((m : ℝ) * (2 * Real.pi * (j.val : ℝ) / (n : ℝ)) - α : ℝ) : ℂ)) =
      0 := by
    have hterm : ∀ j : Fin n,
        Complex.exp (Complex.I * (((m : ℝ) * (2 * Real.pi * (j.val : ℝ) / (n : ℝ)) - α : ℝ) : ℂ)) =
          Complex.exp (-(Complex.I * (α : ℂ))) * ζ ^ j.val := by
      intro j
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [hterm, ← Finset.mul_sum, hgeom, mul_zero]
  have hre_im := AlignmentArrow.sum_exp_re_im
    (fun j : Fin n => (m : ℝ) * (2 * Real.pi * (j.val : ℝ) / (n : ℝ)) - α)
  rw [hexp_sum] at hre_im
  exact ⟨hre_im.1.symm, hre_im.2.symm⟩

/-- Between pulses (incoherent splay state with `2 ≤ N_b` and `¬ (N_b ∣ q)`), every band has
`r_b² = 0`, every cross-band coherence vanishes (`C_e = 0`), and total contraction is negative
(`-∑ K_b < 0`, local expansion rather than squeeze). -/
theorem splay_no_contraction {M : ℕ} {N : Fin M → ℕ}
    (hN2 : ∀ b, 2 ≤ N b) {q : ℕ} (hndiv : ∀ e : Fin (M - 1), ¬ (N (bandLo e) ∣ q))
    (K : Fin M → ℝ) (J : Fin (M - 1) → ℝ) (ω : NestedPhase N) :
    (∀ b, AlignmentArrow.orderParamSq (splayNestedPhase N b) = 0) ∧
    (∀ e, crossBandCoherence q (splayNestedPhase N) e = 0) ∧
    contractionRate (nestedField q K J ω) (splayNestedPhase N) = -(∑ b : Fin M, K b) := by
  have hr0 : ∀ b, AlignmentArrow.orderParamSq (splayNestedPhase N b) = 0 := by
    intro b
    unfold splayNestedPhase
    rw [AlignmentArrow.orderParamSq_eq_orderParameter_sq,
      OrderParameter.order_zero_splay (hN2 b), zero_pow two_ne_zero]
  have hc0 : ∀ e, crossBandCoherence q (splayNestedPhase N) e = 0 := by
    intro e
    unfold crossBandCoherence splayNestedPhase
    have hinner : ∀ k : Fin (N (bandHi e)),
        ∑ j : Fin (N (bandLo e)),
          Real.cos ((q : ℝ) * (2 * Real.pi * (j.val : ℝ) / (N (bandLo e) : ℝ)) -
            2 * Real.pi * (k.val : ℝ) / (N (bandHi e) : ℝ)) = 0 := fun k =>
      (splay_harmonic_sum_zero (by have := hN2 (bandLo e); omega) (hndiv e) _).1
    rw [Finset.sum_comm]
    simp [hinner]
  have hN1 : ∀ b, 1 ≤ N b := fun b => by have := hN2 b; omega
  have hrate := (nested_contraction_rate hN1 q K J ω (splayNestedPhase N)).2
  simp only [hr0, hc0, mul_zero, zero_sub, mul_neg, mul_one, Finset.sum_const_zero, add_zero,
    Finset.sum_neg_distrib] at hrate
  exact ⟨hr0, hc0, hrate⟩

/-- Linear map projecting perturbations onto the `2(M - 1)` slow-band `q`-harmonic modes
`(∑_j v_{b,j} cos(q θ_{b,j}), ∑_j v_{b,j} sin(q θ_{b,j}))` at the splay state. -/
noncomputable def splayCrossProj {M : ℕ} (N : Fin M → ℕ) (q : ℕ) :
    NestedPhase N →ₗ[ℝ] (Fin (M - 1) → ℝ × ℝ) where
  toFun v e :=
    (∑ j : Fin (N (bandLo e)),
        v (bandLo e) j * Real.cos ((q : ℝ) * splayNestedPhase N (bandLo e) j),
     ∑ j : Fin (N (bandLo e)),
        v (bandLo e) j * Real.sin ((q : ℝ) * splayNestedPhase N (bandLo e) j))
  map_add' u v := by
    funext e
    ext <;> simp [add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    funext e
    ext <;> simp [mul_assoc, Finset.mul_sum]

/-- Non-contracting subspace at the splay state (`ker (splayCrossProj N q)`), of dimension at
least `(∑ N_b) - 2(M - 1)`. -/
noncomputable def splayNonContractingSubspace {M : ℕ} (N : Fin M → ℕ) (q : ℕ) :
    Submodule ℝ (NestedPhase N) :=
  LinearMap.ker (splayCrossProj N q)

theorem finrank_splayNonContractingSubspace {M : ℕ} (N : Fin M → ℕ) (q : ℕ) :
    totalOscillators N ≤
      Module.finrank ℝ (splayNonContractingSubspace N q) + 2 * (M - 1) := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (splayCrossProj N q)
  rw [finrank_nestedPhase] at hrk
  have hrange : Module.finrank ℝ (LinearMap.range (splayCrossProj N q)) ≤ 2 * (M - 1) := by
    calc
      Module.finrank ℝ (LinearMap.range (splayCrossProj N q))
          ≤ Module.finrank ℝ (Fin (M - 1) → ℝ × ℝ) := Submodule.finrank_le _
      _ = 2 * (M - 1) := by
          rw [Module.finrank_pi_fintype]
          simp only [Module.finrank_prod, Module.finrank_self, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]
          ring
  unfold splayNonContractingSubspace
  omega

/-- Every perturbation in `splayNonContractingSubspace N q` is non-contracting (`0 ≤ ⟨v, L v⟩`)
at the incoherent splay state. -/
theorem splay_nonContracting_quadForm_nonneg {M : ℕ} {N : Fin M → ℕ}
    (hN2 : ∀ b, 2 ≤ N b) {q : ℕ} (hndiv : ∀ e : Fin (M - 1), ¬ (N (bandLo e) ∣ q))
    {K : Fin M → ℝ} (hK : ∀ b, 0 ≤ K b) (J : Fin (M - 1) → ℝ)
    {v : NestedPhase N} (hv : v ∈ splayNonContractingSubspace N q) :
    0 ≤ nestedQuadForm q K J (splayNestedPhase N) v := by
  rw [nestedQuadForm_eq]
  have hintra : ∀ b : Fin M,
      -((K b / (2 * (N b : ℝ))) *
          ∑ i : Fin (N b), ∑ j : Fin (N b),
            Real.cos (splayNestedPhase N b j - splayNestedPhase N b i) * (v b j - v b i) ^ 2) =
      (K b / (N b : ℝ)) *
        ((∑ i : Fin (N b), v b i * Real.cos (splayNestedPhase N b i)) ^ 2 +
         (∑ i : Fin (N b), v b i * Real.sin (splayNestedPhase N b i)) ^ 2) := by
    intro b
    have hndiv1 : ¬ (N b ∣ 1) := by
      have := hN2 b
      exact fun h => by have := Nat.le_of_dvd zero_lt_one h; omega
    have hcos0 : ∀ α : ℝ, ∑ j : Fin (N b), Real.cos (splayNestedPhase N b j - α) = 0 := by
      intro α
      simpa [splayNestedPhase] using
        (splay_harmonic_sum_zero (m := 1) (by have := hN2 b; omega) hndiv1 α).1
    have hcos0' : ∀ α : ℝ, ∑ i : Fin (N b), Real.cos (α - splayNestedPhase N b i) = 0 := by
      intro α
      have h : ∀ i : Fin (N b), Real.cos (α - splayNestedPhase N b i) =
          Real.cos (splayNestedPhase N b i - α) := fun i => by rw [← Real.cos_neg, neg_sub]
      simp_rw [h]
      exact hcos0 α
    have hexpand :
        ∑ i : Fin (N b), ∑ j : Fin (N b),
          Real.cos (splayNestedPhase N b j - splayNestedPhase N b i) * (v b j - v b i) ^ 2 =
        -2 * ∑ i : Fin (N b), ∑ j : Fin (N b),
          Real.cos (splayNestedPhase N b j - splayNestedPhase N b i) * v b i * v b j := by
      have h1 :
          ∑ i : Fin (N b), ∑ j : Fin (N b),
            Real.cos (splayNestedPhase N b j - splayNestedPhase N b i) * (v b j - v b i) ^ 2 =
          (∑ i : Fin (N b), ∑ j : Fin (N b),
            Real.cos (splayNestedPhase N b j - splayNestedPhase N b i) * (v b j) ^ 2) -
          (∑ i : Fin (N b), ∑ j : Fin (N b),
            2 * (Real.cos (splayNestedPhase N b j - splayNestedPhase N b i) * v b i * v b j)) +
          (∑ i : Fin (N b), ∑ j : Fin (N b),
            Real.cos (splayNestedPhase N b j - splayNestedPhase N b i) * (v b i) ^ 2) := by
        simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h1]
      have ht1 :
          ∑ i : Fin (N b), ∑ j : Fin (N b),
            Real.cos (splayNestedPhase N b j - splayNestedPhase N b i) * (v b j) ^ 2 = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [← Finset.sum_mul, hcos0', zero_mul]
      have ht3 :
          ∑ i : Fin (N b), ∑ j : Fin (N b),
            Real.cos (splayNestedPhase N b j - splayNestedPhase N b i) * (v b i) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [← Finset.sum_mul, hcos0, zero_mul]
      rw [ht1, ht3, zero_sub, add_zero]
      simp_rw [← Finset.mul_sum]
      ring
    have hfactor :
        ∑ i : Fin (N b), ∑ j : Fin (N b),
          Real.cos (splayNestedPhase N b j - splayNestedPhase N b i) * v b i * v b j =
        (∑ i : Fin (N b), v b i * Real.cos (splayNestedPhase N b i)) ^ 2 +
          (∑ i : Fin (N b), v b i * Real.sin (splayNestedPhase N b i)) ^ 2 := by
      simp_rw [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Real.cos_sub]
      ring
    rw [hexpand, hfactor]
    ring
  have hcross : ∀ e : Fin (M - 1),
      ∑ j : Fin (N (bandLo e)), ∑ k : Fin (N (bandHi e)),
        Real.cos ((q : ℝ) * splayNestedPhase N (bandLo e) j - splayNestedPhase N (bandHi e) k) *
          ((q : ℝ) * v (bandLo e) j - v (bandHi e) k) ^ 2 = 0 := by
    intro e
    set b := bandLo e
    set b' := bandHi e
    have hndiv1' : ¬ (N b' ∣ 1) := by
      have := hN2 b'
      exact fun h => by have := Nat.le_of_dvd zero_lt_one h; omega
    have hsum_k : ∀ α : ℝ, ∑ k : Fin (N b'), Real.cos (α - splayNestedPhase N b' k) = 0 := by
      intro α
      have h : ∀ k : Fin (N b'), Real.cos (α - splayNestedPhase N b' k) =
          Real.cos (splayNestedPhase N b' k - α) := fun k => by rw [← Real.cos_neg, neg_sub]
      simp_rw [h]
      simpa [splayNestedPhase] using
        (splay_harmonic_sum_zero (m := 1) (by have := hN2 b'; omega) hndiv1' α).1
    have hNb1 : 1 ≤ N b := by have := hN2 b; omega
    have hsum_j : ∀ α : ℝ, ∑ j : Fin (N b), Real.cos ((q : ℝ) * splayNestedPhase N b j - α) = 0 :=
      fun α => (splay_harmonic_sum_zero hNb1 (hndiv e) α).1
    have h1 :
        ∑ j : Fin (N b), ∑ k : Fin (N b'),
          Real.cos ((q : ℝ) * splayNestedPhase N b j - splayNestedPhase N b' k) *
            ((q : ℝ) * v b j - v b' k) ^ 2 =
        (∑ j : Fin (N b), ∑ k : Fin (N b'),
          Real.cos ((q : ℝ) * splayNestedPhase N b j - splayNestedPhase N b' k) *
            ((q : ℝ) * v b j) ^ 2) -
        (∑ j : Fin (N b), ∑ k : Fin (N b'),
          2 * (q : ℝ) * (Real.cos ((q : ℝ) * splayNestedPhase N b j - splayNestedPhase N b' k) *
            v b j * v b' k)) +
        (∑ j : Fin (N b), ∑ k : Fin (N b'),
          Real.cos ((q : ℝ) * splayNestedPhase N b j - splayNestedPhase N b' k) * (v b' k) ^ 2) := by
      simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [h1]
    have ht1 :
        ∑ j : Fin (N b), ∑ k : Fin (N b'),
          Real.cos ((q : ℝ) * splayNestedPhase N b j - splayNestedPhase N b' k) *
            ((q : ℝ) * v b j) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.sum_mul, hsum_k, zero_mul]
    have ht3 :
        ∑ j : Fin (N b), ∑ k : Fin (N b'),
          Real.cos ((q : ℝ) * splayNestedPhase N b j - splayNestedPhase N b' k) * (v b' k) ^ 2 =
          0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← Finset.sum_mul, hsum_j, zero_mul]
    have hv_e := congrFun (LinearMap.mem_ker.mp hv) e
    have hv_cos : ∑ j : Fin (N b), v b j * Real.cos ((q : ℝ) * splayNestedPhase N b j) = 0 :=
      congrArg Prod.fst hv_e
    have hv_sin : ∑ j : Fin (N b), v b j * Real.sin ((q : ℝ) * splayNestedPhase N b j) = 0 :=
      congrArg Prod.snd hv_e
    have ht2 :
        ∑ j : Fin (N b), ∑ k : Fin (N b'),
          Real.cos ((q : ℝ) * splayNestedPhase N b j - splayNestedPhase N b' k) *
            v b j * v b' k = 0 := by
      have hfac :
          ∑ j : Fin (N b), ∑ k : Fin (N b'),
            Real.cos ((q : ℝ) * splayNestedPhase N b j - splayNestedPhase N b' k) *
              v b j * v b' k =
          (∑ j : Fin (N b), v b j * Real.cos ((q : ℝ) * splayNestedPhase N b j)) *
            (∑ k : Fin (N b'), v b' k * Real.cos (splayNestedPhase N b' k)) +
          (∑ j : Fin (N b), v b j * Real.sin ((q : ℝ) * splayNestedPhase N b j)) *
            (∑ k : Fin (N b'), v b' k * Real.sin (splayNestedPhase N b' k)) := by
        simp_rw [Finset.sum_mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        rw [Real.cos_sub]
        ring
      rw [hfac, hv_cos, hv_sin]
      ring
    have ht2' :
        ∑ j : Fin (N b), ∑ k : Fin (N b'),
          2 * (q : ℝ) * (Real.cos ((q : ℝ) * splayNestedPhase N b j - splayNestedPhase N b' k) *
            v b j * v b' k) = 0 := by
      simp_rw [← Finset.mul_sum, ht2, mul_zero]
    rw [ht1, ht2', ht3]
    ring
  have hneg :
      -(∑ b : Fin M, (K b / (2 * (N b : ℝ))) *
          ∑ i : Fin (N b), ∑ j : Fin (N b),
            Real.cos (splayNestedPhase N b j - splayNestedPhase N b i) * (v b j - v b i) ^ 2) =
      ∑ b : Fin M, (K b / (N b : ℝ)) *
        ((∑ i : Fin (N b), v b i * Real.cos (splayNestedPhase N b i)) ^ 2 +
         (∑ i : Fin (N b), v b i * Real.sin (splayNestedPhase N b i)) ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ => hintra b
  rw [hneg]
  simp only [hcross, mul_zero, Finset.sum_const_zero, sub_zero]
  refine Finset.sum_nonneg fun b _ => mul_nonneg ?_ (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hKb := hK b
  positivity

/-- Between pulses (splay state), ANY strictly contracting subspace `S` has dimension at most
`2(M - 1)`, so every complement `C` of `S` has dimension at least `(∑ N_b) - 2(M - 1)`. -/
theorem splay_contracting_complement_dim_ge {M : ℕ} {N : Fin M → ℕ}
    (hN2 : ∀ b, 2 ≤ N b) {q : ℕ} (hndiv : ∀ e : Fin (M - 1), ¬ (N (bandLo e) ∣ q))
    {K : Fin M → ℝ} (hK : ∀ b, 0 ≤ K b) (J : Fin (M - 1) → ℝ)
    (S C : Submodule ℝ (NestedPhase N))
    (hContract : ∀ v ∈ S, v ≠ 0 → nestedQuadForm q K J (splayNestedPhase N) v < 0)
    (hCompl : IsCompl S C) :
    Module.finrank ℝ S ≤ 2 * (M - 1) ∧
    totalOscillators N ≤ Module.finrank ℝ C + 2 * (M - 1) := by
  have hinf : S ⊓ splayNonContractingSubspace N q = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro v ⟨hvS, hvFree⟩
    by_contra hne
    have hlt := hContract v hvS hne
    have hge := splay_nonContracting_quadForm_nonneg hN2 hndiv hK J hvFree
    linarith
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq S (splayNonContractingSubspace N q)
  rw [hinf, finrank_bot, add_zero] at hadd
  have hsup_le : Module.finrank ℝ ↥(S ⊔ splayNonContractingSubspace N q) ≤ totalOscillators N := by
    rw [← finrank_nestedPhase N]
    exact Submodule.finrank_le _
  have hfree := finrank_splayNonContractingSubspace N q
  have hS : Module.finrank ℝ S ≤ 2 * (M - 1) := by omega
  have hSC := Submodule.finrank_add_eq_of_isCompl hCompl
  rw [finrank_nestedPhase] at hSC
  exact ⟨hS, by omega⟩

/-- **Theorem 2 (`pulse_dimensional_squeeze`):**
Comparing free phase degrees of freedom at the pulse vs. between pulses (splay state):
1. **At the pulse (`JointPulse q θ`):** `relativeSubspace N` strictly contracts with complement
   `bandMeanSubspace N` of dimension `M` (one phase per band); every non-contracting subspace
   (and `ker L`) has dimension `≤ M`, and with `1 ≤ M`, `J_e > 0`, `finrank (ker L) = 1 ≤ M`.
2. **Between pulses (`splayNestedPhase N`):** `splayNonContractingSubspace N q` is non-contracting
   with dimension `≥ totalOscillators N - 2(M - 1)`, and every complement of any strictly
   contracting subspace has dimension `≥ totalOscillators N - 2(M - 1)`.
3. **Strict squeeze gap:** whenever `3 * M - 2 < totalOscillators N` (for instance `N_b ≥ 3` in
   every band with `M ≥ 1`), the between-pulse free dimension strictly exceeds the pulse bound `M`. -/
theorem pulse_dimensional_squeeze {M : ℕ} (hM : 1 ≤ M) {N : Fin M → ℕ}
    (hN2 : ∀ b, 2 ≤ N b) {q : ℕ} (hndiv : ∀ e : Fin (M - 1), ¬ (N (bandLo e) ∣ q))
    {K : Fin M → ℝ} (hK : ∀ b, 0 < K b)
    {J : Fin (M - 1) → ℝ} (hJ : ∀ e, 0 < J e)
    {θ : NestedPhase N} (hPulse : JointPulse q θ) :
    (IsCompl (relativeSubspace N) (bandMeanSubspace N) ∧
      Module.finrank ℝ (bandMeanSubspace N) = M ∧
      (∀ v ∈ relativeSubspace N, v ≠ 0 → nestedQuadForm q K J θ v < 0) ∧
      (∀ W : Submodule ℝ (NestedPhase N),
        (∀ v ∈ W, 0 ≤ nestedQuadForm q K J θ v) → Module.finrank ℝ W ≤ M) ∧
      Module.finrank ℝ (LinearMap.ker (nestedLin q K J θ)) = 1) ∧
    ((∀ v ∈ splayNonContractingSubspace N q,
        0 ≤ nestedQuadForm q K J (splayNestedPhase N) v) ∧
      totalOscillators N ≤
        Module.finrank ℝ (splayNonContractingSubspace N q) + 2 * (M - 1) ∧
      (∀ S C : Submodule ℝ (NestedPhase N),
        (∀ v ∈ S, v ≠ 0 → nestedQuadForm q K J (splayNestedPhase N) v < 0) →
        IsCompl S C →
        totalOscillators N ≤ Module.finrank ℝ C + 2 * (M - 1))) ∧
    ((∀ b, 3 ≤ N b) → M < Module.finrank ℝ (splayNonContractingSubspace N q)) := by
  have hN1 : ∀ b, 1 ≤ N b := fun b => by have := hN2 b; omega
  have hK0 : ∀ b, 0 ≤ K b := fun b => (hK b).le
  have hJ0 : ∀ e, 0 ≤ J e := fun e => (hJ e).le
  refine ⟨⟨isCompl_relative_bandMean hN1, finrank_bandMeanSubspace hN1,
      fun v hv hne => pulse_contracts_relativeSubspace hN1 q hK hJ0 hPulse hv hne,
      fun W hW => pulse_free_dim_le_M hN1 q hK hJ0 hPulse W hW,
      pulse_ker_dim_eq_one hM hN1 q hK hJ hPulse⟩,
    ⟨fun v hv => splay_nonContracting_quadForm_nonneg hN2 hndiv hK0 J hv,
      finrank_splayNonContractingSubspace N q,
      fun S C hS hC => (splay_contracting_complement_dim_ge hN2 hndiv hK0 J S C hS hC).2⟩,
    ?_⟩
  intro hN3
  have htot : 3 * M ≤ totalOscillators N := by
    unfold totalOscillators
    calc
      3 * M = ∑ _ : Fin M, 3 := by simp [mul_comm]
      _ ≤ ∑ b : Fin M, N b := Finset.sum_le_sum fun b _ => hN3 b
  have hfree := finrank_splayNonContractingSubspace N q
  omega

end DimensionalSqueeze

/-! ### Section 4: Each Pulse is an Erasure Event (`cutTime`, Landauer Heat, and Liouville Export) -/

section PulseErasure

/-- Combinatorial pulse branching lemma: if each realized length-`t` history at step `t` extends
injectively with `K_merge` distinct pre-pulse phase configurations into length-`(t + 1)` realized
histories, then `histCount W C t * K_merge ≤ histCount W C (t + 1)`. -/
theorem histCount_mul_le_of_pulse_injection {Omega O M_mem : Type*} [Fintype M_mem]
    (W : TimeFromReversibleWhole.ReversibleWhole Omega)
    (C : TimeFromReversibleWhole.FiniteCut Omega O M_mem)
    (hFin : TimeFromReversibleWhole.FiniteStepHistories W C)
    (t K_merge : ℕ)
    (extend : (Fin t → O) → Fin K_merge → (Fin (t + 1) → O))
    (hMem : ∀ h ∈ TimeFromReversibleWhole.realizedHistories W C t,
      ∀ c : Fin K_merge, extend h c ∈ TimeFromReversibleWhole.realizedHistories W C (t + 1))
    (hInj : Set.InjOn (fun p : (Fin t → O) × Fin K_merge => extend p.1 p.2)
      (TimeFromReversibleWhole.realizedHistories W C t ×ˢ (Set.univ : Set (Fin K_merge)))) :
    TimeFromReversibleWhole.histCount W C t * K_merge ≤
      TimeFromReversibleWhole.histCount W C (t + 1) := by
  classical
  let S := TimeFromReversibleWhole.realizedHistories W C t ×ˢ (Set.univ : Set (Fin K_merge))
  let f : (Fin t → O) × Fin K_merge → (Fin (t + 1) → O) := fun p => extend p.1 p.2
  have hSub : f '' S ⊆ TimeFromReversibleWhole.realizedHistories W C (t + 1) := by
    rintro _ ⟨⟨h, c⟩, ⟨hh, _⟩, rfl⟩
    exact hMem h hh c
  have hSfin : S.Finite := (hFin t).prod (Set.toFinite _)
  have himg_eq : (f '' S).ncard = S.ncard := by
    have hfinImg : (f '' S).Finite := hSfin.image f
    rw [Set.ncard_eq_toFinset_card _ hfinImg, Set.ncard_eq_toFinset_card _ hSfin]
    have htoFin : hfinImg.toFinset = hSfin.toFinset.image f := by
      ext y
      simp [Set.Finite.mem_toFinset]
    rw [htoFin, Finset.card_image_of_injOn (by simpa [Set.Finite.coe_toFinset] using hInj)]
  unfold TimeFromReversibleWhole.histCount
  calc
    (TimeFromReversibleWhole.realizedHistories W C t).ncard * K_merge
        = S.ncard := by
          rw [Set.ncard_prod]
          simp
    _ = (f '' S).ncard := himg_eq.symm
    _ ≤ (TimeFromReversibleWhole.realizedHistories W C (t + 1)).ncard :=
          Set.ncard_le_ncard hSub (hFin (t + 1))

/-- **Theorem 3a (`pulse_cutTime_advance_and_heat`):**
At a pulse step `t → t + 1` where the cut's memory is saturated (`|M_mem| ≤ histCount W C t`) and
`K_merge ≥ 1` distinct phase configurations merge at the pulse
(`histCount W C t * K_merge ≤ histCount W C (t + 1)`):
1. The cut's clock advances by at least `log₂ K_merge` bits:
   `Real.logb 2 K_merge ≤ cutTime W C (t + 1) - cutTime W C t`,
2. Via `TimeFromReversibleWhole.landauer_per_merge`, the bath receives at least `k_B T ln 2` per
   merged bit (`k_B T ln 2 * log₂ K_merge ≤ resetHeat` and `≤ totalHeat`, and even
   `k_B T ln 2 * (cutTime W C t + log₂ K_merge) ≤ totalHeat`). -/
theorem pulse_cutTime_advance_and_heat {Omega O M_mem Cell : Type*}
    [Fintype M_mem] [Nonempty M_mem] [DecidableEq Cell] [Fintype Cell]
    {bath : Landauer.ThermalBath}
    (W : TimeFromReversibleWhole.ReversibleWhole Omega)
    (C : TimeFromReversibleWhole.FiniteCut Omega O M_mem)
    (bridge : TimeFromReversibleWhole.CutThermodynamicBridge W C Cell bath)
    {t K_merge : ℕ} (hK : 1 ≤ K_merge)
    (hSat : Fintype.card M_mem ≤ TimeFromReversibleWhole.histCount W C t)
    (hBranch : TimeFromReversibleWhole.histCount W C t * K_merge ≤
      TimeFromReversibleWhole.histCount W C (t + 1)) :
    Real.logb 2 (K_merge : ℝ) ≤
      TimeFromReversibleWhole.cutTime W C (t + 1) - TimeFromReversibleWhole.cutTime W C t ∧
    bath.kT * Real.log 2 * Real.logb 2 (K_merge : ℝ) ≤ (bridge.run (t + 1)).resetHeat ∧
    bath.kT * Real.log 2 * Real.logb 2 (K_merge : ℝ) ≤ (bridge.run (t + 1)).totalHeat := by
  have hMpos : 0 < Fintype.card M_mem := Fintype.card_pos
  have hMR : (0 : ℝ) < (Fintype.card M_mem : ℝ) := Nat.cast_pos.mpr hMpos
  have htPos : (0 : ℝ) < (TimeFromReversibleWhole.histCount W C t : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hMpos hSat)
  have hKR : (0 : ℝ) < (K_merge : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hK)
  have hSatR : (Fintype.card M_mem : ℝ) ≤ (TimeFromReversibleWhole.histCount W C t : ℝ) := by
    exact_mod_cast hSat
  have hStepLe : TimeFromReversibleWhole.histCount W C t ≤
      TimeFromReversibleWhole.histCount W C (t + 1) := by
    calc
      TimeFromReversibleWhole.histCount W C t
          = TimeFromReversibleWhole.histCount W C t * 1 := (Nat.mul_one _).symm
      _ ≤ TimeFromReversibleWhole.histCount W C t * K_merge := Nat.mul_le_mul_left _ hK
      _ ≤ TimeFromReversibleWhole.histCount W C (t + 1) := hBranch
  have hSat1R : (Fintype.card M_mem : ℝ) ≤ (TimeFromReversibleWhole.histCount W C (t + 1) : ℝ) :=
    hSatR.trans (by exact_mod_cast hStepLe)
  have hnonneg_t : 0 ≤ TimeFromReversibleWhole.mergedBitsLower W C t := by
    unfold TimeFromReversibleWhole.mergedBitsLower
    have hlog := Real.logb_le_logb_of_le one_lt_two hMR hSatR
    linarith
  have hnonneg_t1 : 0 ≤ TimeFromReversibleWhole.mergedBitsLower W C (t + 1) := by
    unfold TimeFromReversibleWhole.mergedBitsLower
    have hlog := Real.logb_le_logb_of_le one_lt_two hMR hSat1R
    linarith
  have hcut_t : TimeFromReversibleWhole.cutTime W C t =
      TimeFromReversibleWhole.mergedBitsLower W C t := max_eq_right hnonneg_t
  have hcut_t1 : TimeFromReversibleWhole.cutTime W C (t + 1) =
      TimeFromReversibleWhole.mergedBitsLower W C (t + 1) := max_eq_right hnonneg_t1
  have hBranchR :
      (TimeFromReversibleWhole.histCount W C t : ℝ) * (K_merge : ℝ) ≤
        (TimeFromReversibleWhole.histCount W C (t + 1) : ℝ) := by
    exact_mod_cast hBranch
  have hlog :
      Real.logb 2 (TimeFromReversibleWhole.histCount W C t : ℝ) + Real.logb 2 (K_merge : ℝ) ≤
        Real.logb 2 (TimeFromReversibleWhole.histCount W C (t + 1) : ℝ) := by
    rw [← Real.logb_mul htPos.ne' hKR.ne']
    exact Real.logb_le_logb_of_le one_lt_two (mul_pos htPos hKR) hBranchR
  have hadv : Real.logb 2 (K_merge : ℝ) ≤
      TimeFromReversibleWhole.cutTime W C (t + 1) - TimeFromReversibleWhole.cutTime W C t := by
    rw [hcut_t, hcut_t1]
    unfold TimeFromReversibleWhole.mergedBitsLower
    linarith
  have hle_t1 : Real.logb 2 (K_merge : ℝ) ≤ TimeFromReversibleWhole.cutTime W C (t + 1) := by
    linarith [TimeFromReversibleWhole.cutTime_nonneg W C t]
  have hlandPos : 0 ≤ bath.kT * Real.log 2 :=
    (mul_pos bath.kT_pos (Real.log_pos one_lt_two)).le
  have hlm := TimeFromReversibleWhole.landauer_per_merge W C bridge (t + 1)
  exact ⟨hadv,
    (mul_le_mul_of_nonneg_left hle_t1 hlandPos).trans hlm.1,
    (mul_le_mul_of_nonneg_left hle_t1 hlandPos).trans hlm.2.1⟩

/-- **Multi-pulse accumulation (`multi_pulse_cutTime_and_heat`):**
Across `n` consecutive saturated pulses starting at `t₀`, each merging at least `K_merge ≥ 1`
phase configurations, `cutTime` advances by at least `n * log₂ K_merge` and cumulative Landauer
heat is at least `k_B T ln 2 * (n * log₂ K_merge)`. -/
theorem multi_pulse_cutTime_and_heat {Omega O M_mem Cell : Type*}
    [Fintype M_mem] [Nonempty M_mem] [DecidableEq Cell] [Fintype Cell]
    {bath : Landauer.ThermalBath}
    (W : TimeFromReversibleWhole.ReversibleWhole Omega)
    (C : TimeFromReversibleWhole.FiniteCut Omega O M_mem)
    (bridge : TimeFromReversibleWhole.CutThermodynamicBridge W C Cell bath)
    {t₀ K_merge : ℕ} (hK : 1 ≤ K_merge)
    (hSat : Fintype.card M_mem ≤ TimeFromReversibleWhole.histCount W C t₀)
    (n : ℕ)
    (hBranch : ∀ k < n,
      TimeFromReversibleWhole.histCount W C (t₀ + k) * K_merge ≤
        TimeFromReversibleWhole.histCount W C (t₀ + k + 1)) :
    (n : ℝ) * Real.logb 2 (K_merge : ℝ) ≤
      TimeFromReversibleWhole.cutTime W C (t₀ + n) - TimeFromReversibleWhole.cutTime W C t₀ ∧
    bath.kT * Real.log 2 * ((n : ℝ) * Real.logb 2 (K_merge : ℝ)) ≤
      (bridge.run (t₀ + n)).totalHeat := by
  have hpow : TimeFromReversibleWhole.histCount W C t₀ * K_merge ^ n ≤
      TimeFromReversibleWhole.histCount W C (t₀ + n) := by
    induction n with
    | zero => simp
    | succ m ih =>
      have hprev := ih (fun k hk => hBranch k (Nat.lt_succ_of_lt hk))
      have hlast := hBranch m (Nat.lt_succ_self m)
      calc
        TimeFromReversibleWhole.histCount W C t₀ * K_merge ^ (m + 1)
            = (TimeFromReversibleWhole.histCount W C t₀ * K_merge ^ m) * K_merge := by
              rw [pow_succ, mul_assoc]
        _ ≤ TimeFromReversibleWhole.histCount W C (t₀ + m) * K_merge :=
              Nat.mul_le_mul_right _ hprev
        _ ≤ TimeFromReversibleWhole.histCount W C (t₀ + m + 1) := hlast
        _ = TimeFromReversibleWhole.histCount W C (t₀ + (m + 1)) := by rw [Nat.add_assoc]
  have hMpos : 0 < Fintype.card M_mem := Fintype.card_pos
  have hMR : (0 : ℝ) < (Fintype.card M_mem : ℝ) := Nat.cast_pos.mpr hMpos
  have htPos : (0 : ℝ) < (TimeFromReversibleWhole.histCount W C t₀ : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hMpos hSat)
  have hKR : (0 : ℝ) < (K_merge : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hK)
  have hSatR : (Fintype.card M_mem : ℝ) ≤ (TimeFromReversibleWhole.histCount W C t₀ : ℝ) := by
    exact_mod_cast hSat
  have hKn : 1 ≤ K_merge ^ n := Nat.one_le_pow n K_merge (Nat.succ_le_iff.mp hK)
  have hLeN : TimeFromReversibleWhole.histCount W C t₀ ≤
      TimeFromReversibleWhole.histCount W C (t₀ + n) := by
    calc
      TimeFromReversibleWhole.histCount W C t₀
          = TimeFromReversibleWhole.histCount W C t₀ * 1 := (Nat.mul_one _).symm
      _ ≤ TimeFromReversibleWhole.histCount W C t₀ * K_merge ^ n := Nat.mul_le_mul_left _ hKn
      _ ≤ TimeFromReversibleWhole.histCount W C (t₀ + n) := hpow
  have hSatNR : (Fintype.card M_mem : ℝ) ≤ (TimeFromReversibleWhole.histCount W C (t₀ + n) : ℝ) :=
    hSatR.trans (by exact_mod_cast hLeN)
  have hcut0 : TimeFromReversibleWhole.cutTime W C t₀ =
      TimeFromReversibleWhole.mergedBitsLower W C t₀ := by
    refine max_eq_right ?_
    unfold TimeFromReversibleWhole.mergedBitsLower
    linarith [Real.logb_le_logb_of_le one_lt_two hMR hSatR]
  have hcutN : TimeFromReversibleWhole.cutTime W C (t₀ + n) =
      TimeFromReversibleWhole.mergedBitsLower W C (t₀ + n) := by
    refine max_eq_right ?_
    unfold TimeFromReversibleWhole.mergedBitsLower
    linarith [Real.logb_le_logb_of_le one_lt_two hMR hSatNR]
  have hpowR : (TimeFromReversibleWhole.histCount W C t₀ : ℝ) * (K_merge : ℝ) ^ n ≤
      (TimeFromReversibleWhole.histCount W C (t₀ + n) : ℝ) := by
    exact_mod_cast hpow
  have hlog :
      Real.logb 2 (TimeFromReversibleWhole.histCount W C t₀ : ℝ) +
          (n : ℝ) * Real.logb 2 (K_merge : ℝ) ≤
        Real.logb 2 (TimeFromReversibleWhole.histCount W C (t₀ + n) : ℝ) := by
    have h1 := Real.logb_le_logb_of_le one_lt_two (mul_pos htPos (pow_pos hKR n)) hpowR
    rw [Real.logb_mul htPos.ne' (pow_pos hKR n).ne', Real.logb_pow] at h1
    exact h1
  have hadv : (n : ℝ) * Real.logb 2 (K_merge : ℝ) ≤
      TimeFromReversibleWhole.cutTime W C (t₀ + n) - TimeFromReversibleWhole.cutTime W C t₀ := by
    rw [hcut0, hcutN]
    unfold TimeFromReversibleWhole.mergedBitsLower
    linarith
  have hleN : (n : ℝ) * Real.logb 2 (K_merge : ℝ) ≤
      TimeFromReversibleWhole.cutTime W C (t₀ + n) := by
    linarith [TimeFromReversibleWhole.cutTime_nonneg W C t₀]
  have hlandPos : 0 ≤ bath.kT * Real.log 2 :=
    (mul_pos bath.kT_pos (Real.log_pos one_lt_two)).le
  exact ⟨hadv,
    (mul_le_mul_of_nonneg_left hleN hlandPos).trans
      (TimeFromReversibleWhole.landauer_per_merge W C bridge (t₀ + n)).2.1⟩

/-- **Dimensional-squeeze bit accounting (`pulse_squeeze_bits_from_fast_bands`):**
When the `totalOscillators N - M = ∑ b, (N b - 1)` relative phase degrees of freedom squeezed at a
pulse each hold `B ≥ 2` distinguishable phase configurations (`K_merge = B ^ (totalOscillators N - M)`),
the merged bit count decomposes as the sum over all bands:
`log₂ K_merge = (∑ b, (N b - 1)) * log₂ B`,
connecting the dimensional squeeze directly to `cutTime` advance and Landauer heat. -/
theorem pulse_squeeze_bits_from_fast_bands {M : ℕ} {N : Fin M → ℕ} (hN : ∀ b, 1 ≤ N b)
    {B : ℕ} (hB : 2 ≤ B) :
    totalOscillators N - M = ∑ b : Fin M, (N b - 1) ∧
    0 < Real.logb 2 (B : ℝ) ∧
    Real.logb 2 ((B ^ (totalOscillators N - M) : ℕ) : ℝ) =
      ((∑ b : Fin M, (N b - 1) : ℕ) : ℝ) * Real.logb 2 (B : ℝ) := by
  have hsum : (∑ b : Fin M, (N b - 1)) + M = totalOscillators N := by
    unfold totalOscillators
    calc
      (∑ b : Fin M, (N b - 1)) + M
          = (∑ b : Fin M, (N b - 1)) + ∑ _ : Fin M, (1 : ℕ) := by simp
      _ = ∑ b : Fin M, ((N b - 1) + 1) := (Finset.sum_add_distrib).symm
      _ = ∑ b : Fin M, N b := Finset.sum_congr rfl fun b _ => Nat.sub_add_cancel (hN b)
  have hsub : totalOscillators N - M = ∑ b : Fin M, (N b - 1) := by omega
  have hBgt1 : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (show 1 < B by omega)
  refine ⟨hsub, Real.logb_pos one_lt_two hBgt1, ?_⟩
  rw [hsub, Nat.cast_pow, Real.logb_pow]

/-- **Erased pulse configurations go to the unread reversible whole (`pulse_erased_phases_to_whole`):**
Directly reusing `TimeFromReversibleWhole.erased_goes_to_whole` and
`TimeFromReversibleWhole.erased_fiber_injects_into_whole`, every distinction among pre-pulse phase
configurations merged into a single post-pulse cut state `m'` under a globally reversible joint map
`F : (Omega × M_mem) ≃ (Omega × M_mem)` injects into the unread whole `Omega`. -/
theorem pulse_erased_phases_to_whole {Omega M_mem : Type*}
    (W : TimeFromReversibleWhole.ReversibleWhole Omega)
    (F : (Omega × M_mem) ≃ (Omega × M_mem))
    (w : Omega) (m' : M_mem) :
    Function.Injective (fun m : {m : M_mem // (F (w, m)).2 = m'} => (F (w, m.1)).1) ∧
    (∀ t : ℕ,
      Function.LeftInverse (W.T.symm^[t]) (W.T^[t]) ∧
      Function.RightInverse (W.T.symm^[t]) (W.T^[t])) :=
  ⟨TimeFromReversibleWhole.erased_fiber_injects_into_whole F w m',
    TimeFromReversibleWhole.whole_has_two_sided_inverse W⟩

/-- Explicit Liouville/Gibbs entropy-rate hypotheses for the nested hierarchy coupled to an unread
reversible whole (multi-band generalization of `AlignmentArrow.LiouvilleKuramotoSystem`). -/
structure LiouvilleNestedSystem {M : ℕ} {N : Fin M → ℕ} (q : ℕ)
    (K : Fin M → ℝ) (J : Fin (M - 1) → ℝ) (ω : NestedPhase N) (θ : NestedPhase N) where
  /-- Rate of change `dS_osc / dt` of the nested oscillators' Gibbs entropy (nats per unit time). -/
  dS_osc : ℝ
  /-- Rate of change `dS_whole / dt` of the unread whole's entropy (nats per unit time). -/
  dS_whole : ℝ
  /-- Explicit Liouville/Gibbs entropy-rate hypothesis: `dS_osc = div F(θ)` (nats per unit time). -/
  liouville_entropy_rate : dS_osc = nestedDiv (nestedField q K J ω) θ
  /-- Global reversibility of `whole × oscillators`: `0 ≤ dS_whole + dS_osc`. -/
  global_reversibility : 0 ≤ dS_whole + dS_osc

/-- Explicit `RecordPrice` bridge for the nested oscillator hierarchy over window `dt > 0`. -/
structure NestedRegistrarExport {M : ℕ} {N : Fin M → ℕ} {q : ℕ}
    {K : Fin M → ℝ} {J : Fin (M - 1) → ℝ} {ω : NestedPhase N} {θ : NestedPhase N}
    (sys : LiouvilleNestedSystem q K J ω θ)
    (Cell : Type*) [DecidableEq Cell] [Fintype Cell]
    (bath : Landauer.ThermalBath) where
  /-- Positive duration `dt > 0` of the observation window. -/
  dt : ℝ
  /-- Positivity of `dt`. -/
  hdt : 0 < dt
  /-- Finite-memory registrar run coupled to `bath`. -/
  run : RecordPrice.FiniteRegistrarRun Cell bath
  /-- Explicit thermodynamic bridge: Gibbs entropy drop `(-dS_osc) * dt` (nats) is at most
  `run.erasedEntropy` (nats). -/
  contraction_le_erasedEntropy : (-sys.dS_osc) * dt ≤ run.erasedEntropy

/-- **Theorem 3b (`nested_liouville_export`):**
Multi-band generalization of `AlignmentArrow.liouville_export`:
1. The nested oscillators' Gibbs entropy falls at rate
   `∑ b, K_b (N_b r_b² - 1) + ∑ e, (1 + q²) J_e C_e(θ)` nats per unit time,
2. The unread whole gains at least that entropy rate,
3. The thermal bath receives heat at rate at least
   `k_B T · (∑ b, K_b (N_b r_b² - 1) + ∑ e, (1 + q²) J_e C_e(θ))` per unit time. -/
theorem nested_liouville_export {M : ℕ} {N : Fin M → ℕ} (hN : ∀ b, 1 ≤ N b)
    {q : ℕ} {K : Fin M → ℝ} {J : Fin (M - 1) → ℝ} {ω : NestedPhase N} {θ : NestedPhase N}
    (sys : LiouvilleNestedSystem q K J ω θ)
    {Cell : Type*} [DecidableEq Cell] [Fintype Cell]
    {bath : Landauer.ThermalBath}
    (reg : NestedRegistrarExport sys Cell bath) :
    -sys.dS_osc =
      (∑ b : Fin M, K b * ((N b : ℝ) * AlignmentArrow.orderParamSq (θ b) - 1)) +
        ∑ e : Fin (M - 1), (1 + (q : ℝ) ^ 2) * J e * crossBandCoherence q θ e ∧
    ((∑ b : Fin M, K b * ((N b : ℝ) * AlignmentArrow.orderParamSq (θ b) - 1)) +
        ∑ e : Fin (M - 1), (1 + (q : ℝ) ^ 2) * J e * crossBandCoherence q θ e) ≤
      sys.dS_whole ∧
    bath.kT * ((∑ b : Fin M, K b * ((N b : ℝ) * AlignmentArrow.orderParamSq (θ b) - 1)) +
        ∑ e : Fin (M - 1), (1 + (q : ℝ) ^ 2) * J e * crossBandCoherence q θ e) ≤
      reg.run.resetHeat / reg.dt ∧
    bath.kT * ((∑ b : Fin M, K b * ((N b : ℝ) * AlignmentArrow.orderParamSq (θ b) - 1)) +
        ∑ e : Fin (M - 1), (1 + (q : ℝ) ^ 2) * J e * crossBandCoherence q θ e) ≤
      reg.run.totalHeat / reg.dt := by
  have hdiv := (nested_contraction_rate hN q K J ω θ).1
  have hdS : -sys.dS_osc =
      (∑ b : Fin M, K b * ((N b : ℝ) * AlignmentArrow.orderParamSq (θ b) - 1)) +
        ∑ e : Fin (M - 1), (1 + (q : ℝ) ^ 2) * J e * crossBandCoherence q θ e := by
    rw [sys.liouville_entropy_rate, hdiv]
    ring
  have hexport :
      (∑ b : Fin M, K b * ((N b : ℝ) * AlignmentArrow.orderParamSq (θ b) - 1)) +
        ∑ e : Fin (M - 1), (1 + (q : ℝ) ^ 2) * J e * crossBandCoherence q θ e ≤ sys.dS_whole := by
    linarith [sys.global_reversibility, hdS]
  have hdtPos : 0 < reg.dt := reg.hdt
  have herase :
      ((∑ b : Fin M, K b * ((N b : ℝ) * AlignmentArrow.orderParamSq (θ b) - 1)) +
          ∑ e : Fin (M - 1), (1 + (q : ℝ) ^ 2) * J e * crossBandCoherence q θ e) * reg.dt ≤
        reg.run.erasedEntropy := by
    simpa [hdS] using reg.contraction_le_erasedEntropy
  have hreset_win :
      bath.kT * (((∑ b : Fin M, K b * ((N b : ℝ) * AlignmentArrow.orderParamSq (θ b) - 1)) +
          ∑ e : Fin (M - 1), (1 + (q : ℝ) ^ 2) * J e * crossBandCoherence q θ e) * reg.dt) ≤
        reg.run.resetHeat :=
    (mul_le_mul_of_nonneg_left herase bath.kT_pos.le).trans reg.run.resetHeat_ge_erasedEntropy
  have hreset_rate :
      bath.kT * ((∑ b : Fin M, K b * ((N b : ℝ) * AlignmentArrow.orderParamSq (θ b) - 1)) +
          ∑ e : Fin (M - 1), (1 + (q : ℝ) ^ 2) * J e * crossBandCoherence q θ e) ≤
        reg.run.resetHeat / reg.dt := by
    rw [le_div_iff₀ hdtPos]
    linarith
  have htotal_rate :
      bath.kT * ((∑ b : Fin M, K b * ((N b : ℝ) * AlignmentArrow.orderParamSq (θ b) - 1)) +
          ∑ e : Fin (M - 1), (1 + (q : ℝ) ^ 2) * J e * crossBandCoherence q θ e) ≤
        reg.run.totalHeat / reg.dt := by
    rw [le_div_iff₀ hdtPos]
    unfold RecordPrice.FiniteRegistrarRun.totalHeat
    linarith [reg.run.writeHeat_nonneg]
  exact ⟨hdS, hexport, hreset_rate, htotal_rate⟩

/-- **Theorem 3c (`nested_cutTime_heat_rate`):**
Multi-band generalization of `AlignmentArrow.cutTime_alignment_heat_rate` reusing
`TimeFromReversibleWhole.cutTime` and `TimeFromReversibleWhole.landauer_per_merge`:
whenever `cutTime W C t` records at least `contractionRate * dt / ln 2` merged bits over `dt > 0`,
the thermal bath receives heat at rate at least `k_B T * contractionRate`, reaching
`k_B T * maxContractionRate N q K J` at the `JointPulse`. -/
theorem nested_cutTime_heat_rate {M : ℕ} {N : Fin M → ℕ} (hN : ∀ b, 1 ≤ N b)
    {Omega O M_mem Cell : Type*} [Fintype M_mem] [DecidableEq Cell] [Fintype Cell]
    {bath : Landauer.ThermalBath}
    (W : TimeFromReversibleWhole.ReversibleWhole Omega)
    (C : TimeFromReversibleWhole.FiniteCut Omega O M_mem)
    (bridge : TimeFromReversibleWhole.CutThermodynamicBridge W C Cell bath)
    (q : ℕ) (K : Fin M → ℝ) (J : Fin (M - 1) → ℝ) (ω : NestedPhase N) (θ : NestedPhase N)
    {t : ℕ} {dt : ℝ} (hdt : 0 < dt)
    (hCut : contractionRate (nestedField q K J ω) θ * dt / Real.log 2 ≤
      TimeFromReversibleWhole.cutTime W C t) :
    bath.kT * contractionRate (nestedField q K J ω) θ ≤ (bridge.run t).resetHeat / dt ∧
    bath.kT * contractionRate (nestedField q K J ω) θ ≤ (bridge.run t).totalHeat / dt ∧
    (JointPulse q θ →
      bath.kT * maxContractionRate N q K J ≤ (bridge.run t).totalHeat / dt) := by
  have hlogPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogNe : Real.log 2 ≠ 0 := hlogPos.ne'
  have hlandPos : 0 ≤ bath.kT * Real.log 2 := (mul_pos bath.kT_pos hlogPos).le
  have hlm := TimeFromReversibleWhole.landauer_per_merge W C bridge t
  have hEq :
      bath.kT * Real.log 2 * (contractionRate (nestedField q K J ω) θ * dt / Real.log 2) =
        bath.kT * contractionRate (nestedField q K J ω) θ * dt := by
    field_simp [hlogNe]
  have hreset :
      bath.kT * contractionRate (nestedField q K J ω) θ * dt ≤ (bridge.run t).resetHeat := by
    rw [← hEq]
    exact (mul_le_mul_of_nonneg_left hCut hlandPos).trans hlm.1
  have htotal :
      bath.kT * contractionRate (nestedField q K J ω) θ * dt ≤ (bridge.run t).totalHeat := by
    rw [← hEq]
    exact (mul_le_mul_of_nonneg_left hCut hlandPos).trans hlm.2.1
  have hreset_rate :
      bath.kT * contractionRate (nestedField q K J ω) θ ≤ (bridge.run t).resetHeat / dt :=
    (le_div_iff₀ hdt).mpr hreset
  have htotal_rate :
      bath.kT * contractionRate (nestedField q K J ω) θ ≤ (bridge.run t).totalHeat / dt :=
    (le_div_iff₀ hdt).mpr htotal
  refine ⟨hreset_rate, htotal_rate, ?_⟩
  intro hPulse
  have hmaxEq : contractionRate (nestedField q K J ω) θ = maxContractionRate N q K J := by
    rw [(nested_contraction_rate hN q K J ω θ).2]
    obtain ⟨hAligned, hcomm⟩ := (jointPulse_iff hN q θ).mp hPulse
    unfold maxContractionRate
    have h1 : ∀ b, K b * ((N b : ℝ) * AlignmentArrow.orderParamSq (θ b) - 1) =
        K b * ((N b : ℝ) - 1) := by
      intro b
      rw [(AlignmentArrow.orderParamSq_eq_one_iff_aligned (hN b) (θ b)).mpr (hAligned b), mul_one]
    have h2 : ∀ e, (1 + (q : ℝ) ^ 2) * J e * crossBandCoherence q θ e = (1 + (q : ℝ) ^ 2) * J e := by
      intro e
      rw [(crossBandCoherence_eq_one_iff hN q θ e).2.mpr (hcomm e), mul_one]
    simp_rw [h1, h2]
  rwa [hmaxEq] at htotal_rate

end PulseErasure

/-! ### Section 5: Pulse Rate Set by the Slowest Band (`period = 1 / f₀`) -/

section SlowBandPeriod

/-- Helper: `exp(i * 2π x) = 1 ↔ ∃ k : ℤ, x = k`. -/
theorem exp_two_pi_mul_I_eq_one_iff (x : ℝ) :
    Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) = 1 ↔ ∃ k : ℤ, x = (k : ℝ) := by
  rw [Complex.exp_eq_one_iff]
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hmul : (x : ℂ) * (2 * Real.pi * Complex.I) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      calc
        (x : ℂ) * (2 * Real.pi * Complex.I) = Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) := by
          push_cast; ring
        _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
    have hxC : (x : ℂ) = (k : ℂ) := mul_right_cancel₀ h2piI hmul
    exact_mod_cast hxC
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    ring

/-- Idealised commensurate nested trajectory where every oscillator in band `b` rotates at exact
commensurate frequency `f_b = f_0 * q^b` from initial commensurate phase `q^b * φ₀`:
`θ_{b,j}(t) = q^b φ₀ + 2π (f_0 q^b) t`. -/
noncomputable def commensurateTraj {M : ℕ} (N : Fin M → ℕ) (f₀ : ℝ) (q : ℕ) (φ₀ t : ℝ) :
    NestedPhase N :=
  fun b _ => (q : ℝ) ^ b.val * φ₀ + bandAngularFreq f₀ q b * t

/-- Simultaneous phase return on the torus `(S¹)^{∑ N_b}`: every oscillator in every band returns
to its `t = 0` complex unit phase factor. -/
def SimultaneousReturn {M : ℕ} {N : Fin M → ℕ} (traj : ℝ → NestedPhase N) (t : ℝ) : Prop :=
  ∀ b : Fin M, ∀ j : Fin (N b),
    Complex.exp (Complex.I * (traj t b j : ℂ)) = Complex.exp (Complex.I * (traj 0 b j : ℂ))

/-- **Theorem 4a (`commensurate_recurrence_iff`):**
For an idealised commensurate nested hierarchy (`1 ≤ M`, `∀ b, 1 ≤ N b`, `0 < f₀`, integer `q`):
exact simultaneous phase return across all `M` bands occurs **if and only if** `t = k / f₀` for
some integer `k : ℤ`. -/
theorem commensurate_recurrence_iff {M : ℕ} (hM : 1 ≤ M) {N : Fin M → ℕ} (hN : ∀ b, 1 ≤ N b)
    {f₀ : ℝ} (hf₀ : 0 < f₀) (q : ℕ) (φ₀ t : ℝ) :
    SimultaneousReturn (commensurateTraj N f₀ q φ₀) t ↔ ∃ k : ℤ, t = (k : ℝ) / f₀ := by
  constructor
  · intro hRet
    let b₀ : Fin M := ⟨0, Nat.succ_le_iff.mp hM⟩
    let j₀ : Fin (N b₀) := ⟨0, Nat.succ_le_iff.mp (hN b₀)⟩
    have h0 := hRet b₀ j₀
    unfold commensurateTraj bandAngularFreq bandFreq at h0
    simp only [b₀, pow_zero, mul_one, one_mul, mul_zero, add_zero] at h0
    have hfac : Complex.exp (Complex.I * ((2 * Real.pi * (f₀ * t) : ℝ) : ℂ)) = 1 := by
      have hne : Complex.exp (Complex.I * (φ₀ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
      have hmul :
          Complex.exp (Complex.I * ((2 * Real.pi * (f₀ * t) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (φ₀ : ℂ)) =
            Complex.exp (Complex.I * (φ₀ : ℂ)) := by
        rw [← Complex.exp_add]
        have harg :
            Complex.I * ((2 * Real.pi * (f₀ * t) : ℝ) : ℂ) + Complex.I * (φ₀ : ℂ) =
              Complex.I * ((φ₀ + 2 * Real.pi * f₀ * t : ℝ) : ℂ) := by
          push_cast; ring
        rw [harg, h0]
      exact mul_right_cancel₀ hne (by simpa using hmul)
    obtain ⟨k, hk⟩ := (exp_two_pi_mul_I_eq_one_iff (f₀ * t)).mp hfac
    refine ⟨k, ?_⟩
    exact eq_div_of_mul_eq hf₀.ne' (by linarith)
  · rintro ⟨k, rfl⟩ b j
    unfold commensurateTraj bandAngularFreq bandFreq
    simp only [mul_zero, add_zero]
    have harg :
        Complex.I * ((((q : ℝ) ^ b.val * φ₀ + 2 * Real.pi * (f₀ * (q : ℝ) ^ b.val) * ((k : ℝ) / f₀) : ℝ) : ℂ)) =
          Complex.I * (((q : ℝ) ^ b.val * φ₀ : ℝ) : ℂ) +
            Complex.I * ((2 * Real.pi * (((q ^ b.val : ℕ) * k : ℤ) : ℝ) : ℝ) : ℂ) := by
      have hfne : (f₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf₀.ne'
      push_cast
      field_simp [hfne]
    rw [harg, Complex.exp_add]
    have h1 : Complex.exp (Complex.I * ((2 * Real.pi * (((q ^ b.val : ℕ) * k : ℤ) : ℝ) : ℝ) : ℂ)) = 1 :=
      (exp_two_pi_mul_I_eq_one_iff _).mpr ⟨((q ^ b.val : ℕ) : ℤ) * k, by push_cast; ring⟩
    rw [h1, mul_one]

/-- **Theorem 4b (`commensurate_min_period`):**
The minimal positive simultaneous recurrence period of the commensurate nested hierarchy is
**exactly `1 / f₀`** (set by the slowest band `b = 0`):
1. `0 < 1 / f₀` and simultaneous return holds at `t = 1 / f₀` (and at every `t + 1 / f₀`),
2. No `t` with `0 < t < 1 / f₀` achieves simultaneous return. -/
theorem commensurate_min_period {M : ℕ} (hM : 1 ≤ M) {N : Fin M → ℕ} (hN : ∀ b, 1 ≤ N b)
    {f₀ : ℝ} (hf₀ : 0 < f₀) (q : ℕ) (φ₀ : ℝ) :
    0 < 1 / f₀ ∧
    SimultaneousReturn (commensurateTraj N f₀ q φ₀) (1 / f₀) ∧
    (∀ t : ℝ, 0 < t → t < 1 / f₀ → ¬ SimultaneousReturn (commensurateTraj N f₀ q φ₀) t) := by
  refine ⟨one_div_pos.mpr hf₀, ?_, ?_⟩
  · exact (commensurate_recurrence_iff hM hN hf₀ q φ₀ (1 / f₀)).mpr ⟨1, by simp⟩
  · intro t htPos htLt hRet
    obtain ⟨k, hk⟩ := (commensurate_recurrence_iff hM hN hf₀ q φ₀ t).mp hRet
    have hkPos : (0 : ℝ) < (k : ℝ) := by
      have h1 : 0 < (k : ℝ) / f₀ := hk ▸ htPos
      exact (div_pos_iff_of_pos_right hf₀).mp h1
    have hkLt1 : (k : ℝ) < 1 := by
      have h1 : (k : ℝ) / f₀ < 1 / f₀ := hk ▸ htLt
      exact (div_lt_div_iff_of_pos_right hf₀).mp h1
    have hkZpos : (0 : ℤ) < k := by exact_mod_cast hkPos
    have hkZlt : k < (1 : ℤ) := by exact_mod_cast hkLt1
    omega

/-- Idealised commensurate nested trajectory with intra-band harmonic spread
`f_{b,j} = f_0 * (q^b + j)` starting aligned at `t = 0`:
oscillators in band `b` rotate near `f_b = f_0 q^b`, dephase between pulses, and line up
simultaneously into a `JointPulse` once per slow-band period `1 / f_0`. -/
noncomputable def detunedCommensurateTraj {M : ℕ} (N : Fin M → ℕ) (f₀ : ℝ) (q : ℕ) (t : ℝ) :
    NestedPhase N :=
  fun b j => 2 * Real.pi * (f₀ * ((q : ℝ) ^ b.val + (j.val : ℝ))) * t

/-- **Theorem 4c (`commensurate_pulse_recurrence_iff`):**
When at least one band has `2 ≤ N b` oscillators with commensurate frequencies
`f_{b,j} = f_0 * (q^b + j)` (starting aligned at `t = 0`), the joint alignment event
`JointPulse q (detunedCommensurateTraj N f₀ q t)` holds **if and only if** `t = k / f₀` (`k : ℤ`),
so the pulse itself recurs with exact minimal positive period `1 / f₀`. -/
theorem commensurate_pulse_recurrence_iff {M : ℕ} {N : Fin M → ℕ}
    (hN : ∀ b, 1 ≤ N b) (hN2 : ∃ b : Fin M, 2 ≤ N b)
    {f₀ : ℝ} (hf₀ : 0 < f₀) (q : ℕ) (t : ℝ) :
    (JointPulse q (detunedCommensurateTraj N f₀ q t) ↔ ∃ k : ℤ, t = (k : ℝ) / f₀) ∧
    (JointPulse q (detunedCommensurateTraj N f₀ q (1 / f₀)) ∧
      ∀ s : ℝ, 0 < s → s < 1 / f₀ → ¬ JointPulse q (detunedCommensurateTraj N f₀ q s)) := by
  have hiff : ∀ s : ℝ, JointPulse q (detunedCommensurateTraj N f₀ q s) ↔ ∃ k : ℤ, s = (k : ℝ) / f₀ := by
    intro s
    rw [jointPulse_iff hN]
    constructor
    · rintro ⟨hAligned, _⟩
      obtain ⟨b, hb2⟩ := hN2
      have h01 := hAligned b ⟨1, by omega⟩ ⟨0, by omega⟩
      unfold detunedCommensurateTraj at h01
      simp only [Nat.cast_one, Nat.cast_zero, add_zero] at h01
      have hexp1 : Complex.exp (Complex.I * ((2 * Real.pi * (f₀ * s) : ℝ) : ℂ)) = 1 := by
        have hne : Complex.exp (Complex.I * ((2 * Real.pi * (f₀ * (q : ℝ) ^ b.val) * s : ℝ) : ℂ)) ≠ 0 :=
          Complex.exp_ne_zero _
        have hmul :
            Complex.exp (Complex.I * ((2 * Real.pi * (f₀ * s) : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((2 * Real.pi * (f₀ * (q : ℝ) ^ b.val) * s : ℝ) : ℂ)) =
              Complex.exp (Complex.I * ((2 * Real.pi * (f₀ * (q : ℝ) ^ b.val) * s : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]
          have harg :
              Complex.I * ((2 * Real.pi * (f₀ * s) : ℝ) : ℂ) +
                  Complex.I * ((2 * Real.pi * (f₀ * (q : ℝ) ^ b.val) * s : ℝ) : ℂ) =
                Complex.I * ((2 * Real.pi * (f₀ * ((q : ℝ) ^ b.val + 1)) * s : ℝ) : ℂ) := by
            push_cast; ring
          rw [harg, h01]
        exact mul_right_cancel₀ hne (by simpa using hmul)
      obtain ⟨k, hk⟩ := (exp_two_pi_mul_I_eq_one_iff (f₀ * s)).mp hexp1
      refine ⟨k, ?_⟩
      exact eq_div_of_mul_eq hf₀.ne' (by linarith)
    · rintro ⟨k, rfl⟩
      have hall1 : ∀ b : Fin M, ∀ j : Fin (N b),
          Complex.exp (Complex.I * (detunedCommensurateTraj N f₀ q ((k : ℝ) / f₀) b j : ℂ)) = 1 := by
        intro b j
        unfold detunedCommensurateTraj
        have harg :
            Complex.I * ((2 * Real.pi * (f₀ * ((q : ℝ) ^ b.val + (j.val : ℝ))) * ((k : ℝ) / f₀) : ℝ) : ℂ) =
              Complex.I * ((2 * Real.pi * (((q ^ b.val + j.val : ℕ) * k : ℤ) : ℝ) : ℝ) : ℂ) := by
          have hfne : (f₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf₀.ne'
          push_cast
          field_simp [hfne]
        rw [harg]
        exact (exp_two_pi_mul_I_eq_one_iff _).mpr ⟨((q ^ b.val + j.val : ℕ) : ℤ) * k, by
          push_cast; ring⟩
      refine ⟨fun b i j => by rw [hall1 b i, hall1 b j], fun e j k' => ?_⟩
      have hpow :
          Complex.exp (Complex.I * (((q : ℝ) * detunedCommensurateTraj N f₀ q ((k : ℝ) / f₀) (bandLo e) j : ℝ) : ℂ)) =
            (Complex.exp (Complex.I * (detunedCommensurateTraj N f₀ q ((k : ℝ) / f₀) (bandLo e) j : ℂ))) ^ q := by
        rw [← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [hpow, hall1, one_pow, hall1]
  refine ⟨hiff t, (hiff (1 / f₀)).mpr ⟨1, by simp⟩, ?_⟩
  intro s hsPos hsLt hPulse
  obtain ⟨k, hk⟩ := (hiff s).mp hPulse
  have hkPos : (0 : ℝ) < (k : ℝ) := (div_pos_iff_of_pos_right hf₀).mp (hk ▸ hsPos)
  have hkLt1 : (k : ℝ) < 1 := (div_lt_div_iff_of_pos_right hf₀).mp (hk ▸ hsLt)
  have hkZpos : (0 : ℤ) < k := by exact_mod_cast hkPos
  have hkZlt : k < (1 : ℤ) := by exact_mod_cast hkLt1
  omega

/-- **Theorem 4d (`slow_pulse_grain_and_fast_info`):**
During one slow-band pulse period `T₀ = 1 / f₀`:
1. Band `b` completes `q^b` full oscillation cycles (`bandFreq f₀ q b * (1 / f₀) = q^b`),
   strictly increasing with `b` for `q > 1` (`1 < q^b` for every fast band `0 < b.val`).
2. The relative phase degrees of freedom squeezed at each slow pulse split into slow-band plus
   fast-band contributions:
   `totalOscillators N - M = (N 0 - 1) + ∑_{b : 0 < b.val} (N b - 1)`.
3. Across `n` pulses (physical duration `n / f₀`, pulse rate `f₀`), the average Landauer heat rate
   per unit physical time for `K_merge` merged phase configurations per pulse is at least
   `f₀ * k_B T ln 2 * log₂ K_merge`. -/
theorem slow_pulse_grain_and_fast_info {M : ℕ} (hM : 1 ≤ M) {N : Fin M → ℕ} (hN : ∀ b, 1 ≤ N b)
    {f₀ : ℝ} (hf₀ : 0 < f₀) {q : ℕ} (hq : 1 < q)
    {Omega O M_mem Cell : Type*} [Fintype M_mem] [Nonempty M_mem] [DecidableEq Cell] [Fintype Cell]
    {bath : Landauer.ThermalBath}
    (W : TimeFromReversibleWhole.ReversibleWhole Omega)
    (C : TimeFromReversibleWhole.FiniteCut Omega O M_mem)
    (bridge : TimeFromReversibleWhole.CutThermodynamicBridge W C Cell bath)
    {t₀ K_merge n : ℕ} (hK : 1 ≤ K_merge) (hn : 1 ≤ n)
    (hSat : Fintype.card M_mem ≤ TimeFromReversibleWhole.histCount W C t₀)
    (hBranch : ∀ k < n,
      TimeFromReversibleWhole.histCount W C (t₀ + k) * K_merge ≤
        TimeFromReversibleWhole.histCount W C (t₀ + k + 1)) :
    (∀ b : Fin M, bandFreq f₀ q b * (1 / f₀) = (q : ℝ) ^ b.val) ∧
    (∀ b : Fin M, 0 < b.val → (1 : ℝ) < bandFreq f₀ q b * (1 / f₀)) ∧
    (totalOscillators N - M =
      (N ⟨0, Nat.succ_le_iff.mp hM⟩ - 1) +
        ∑ b ∈ Finset.univ.erase (⟨0, Nat.succ_le_iff.mp hM⟩ : Fin M), (N b - 1)) ∧
    (f₀ * (bath.kT * Real.log 2 * Real.logb 2 (K_merge : ℝ)) ≤
      (bridge.run (t₀ + n)).totalHeat / ((n : ℝ) * (1 / f₀))) := by
  have hcyc : ∀ b : Fin M, bandFreq f₀ q b * (1 / f₀) = (q : ℝ) ^ b.val := by
    intro b
    unfold bandFreq
    field_simp [hf₀.ne']
  have hfast : ∀ b : Fin M, 0 < b.val → (1 : ℝ) < bandFreq f₀ q b * (1 / f₀) := by
    intro b hb
    rw [hcyc b]
    have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    exact one_lt_pow₀ hq1 (Nat.ne_of_gt hb)
  have hsplit : totalOscillators N - M =
      (N ⟨0, Nat.succ_le_iff.mp hM⟩ - 1) +
        ∑ b ∈ Finset.univ.erase (⟨0, Nat.succ_le_iff.mp hM⟩ : Fin M), (N b - 1) := by
    have h1 := (pulse_squeeze_bits_from_fast_bands hN (B := 2) (by omega)).1
    rw [h1, ← Finset.add_sum_erase Finset.univ (fun b : Fin M => N b - 1)
      (Finset.mem_univ (⟨0, Nat.succ_le_iff.mp hM⟩ : Fin M))]
  have hheat := (multi_pulse_cutTime_and_heat W C bridge hK hSat n hBranch).2
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  have hdurPos : 0 < (n : ℝ) * (1 / f₀) := mul_pos hnPos (one_div_pos.mpr hf₀)
  have hrate : f₀ * (bath.kT * Real.log 2 * Real.logb 2 (K_merge : ℝ)) ≤
      (bridge.run (t₀ + n)).totalHeat / ((n : ℝ) * (1 / f₀)) := by
    rw [le_div_iff₀ hdurPos]
    have hEq :
        f₀ * (bath.kT * Real.log 2 * Real.logb 2 (K_merge : ℝ)) * ((n : ℝ) * (1 / f₀)) =
          bath.kT * Real.log 2 * ((n : ℝ) * Real.logb 2 (K_merge : ℝ)) := by
      field_simp [hf₀.ne']
    rw [hEq]
    exact hheat
  exact ⟨hcyc, hfast, hsplit, hrate⟩

end SlowBandPeriod

/-! ### Section 6: Countermodels (`K_b = 0` Breaks the Pulse; Irrational Ratio Has No Recurrence) -/

section Countermodels

/-- **Countermodel 1a (`zero_band_coupling_breaks_pulse`):**
If `K b₀ = 0` in any band `b₀` (with `2 ≤ N b₀`), then:
1. Band `b₀`'s intra-band contraction contribution vanishes identically (`0`) for every `θ`,
2. When cross-band couplings incident to `b₀` also vanish (`∀ e, bandLo e = b₀ ∨ bandHi e = b₀ → J e = 0`),
   putting band `b₀` in the completely incoherent splay state (`r_{b₀} = 0`, `¬ JointPulse q θ`)
   while aligning all other bands STILL achieves `maxContractionRate`,
3. Every perturbation `v` supported purely in band `b₀` has `nestedQuadForm = 0` (the dimensional
   squeeze in band `b₀` is completely broken: all `N b₀ - 1` relative directions in band `b₀` are
   uncontracted),
4. Band `b₀` alone has zero divergence, zero potential, and admits a zero-heat export model
   (reusing `AlignmentArrow.zero_coupling_no_arrow`). -/
theorem zero_band_coupling_breaks_pulse {M : ℕ} {N : Fin M → ℕ} (hN : ∀ b, 1 ≤ N b)
    (b₀ : Fin M) (hNb₀ : 2 ≤ N b₀) (q : ℕ)
    (K : Fin M → ℝ) (hKb₀ : K b₀ = 0)
    (J : Fin (M - 1) → ℝ) (hJinc : ∀ e : Fin (M - 1), bandLo e = b₀ ∨ bandHi e = b₀ → J e = 0)
    (ω : NestedPhase N) (bath : Landauer.ThermalBath) {dt : ℝ} (hdt : 0 < dt) :
    (∀ θ : NestedPhase N,
      K b₀ * ((N b₀ : ℝ) * AlignmentArrow.orderParamSq (θ b₀) - 1) = 0) ∧
    (let θ_bad : NestedPhase N :=
        fun b j => if b = b₀ then 2 * Real.pi * (j.val : ℝ) / (N b : ℝ) else 0;
      AlignmentArrow.orderParamSq (θ_bad b₀) = 0 ∧
      ¬ JointPulse q θ_bad ∧
      contractionRate (nestedField q K J ω) θ_bad = maxContractionRate N q K J ∧
      (∀ v : NestedPhase N, (∀ b ≠ b₀, ∀ i, v b i = 0) →
        nestedQuadForm q K J θ_bad v = 0)) ∧
    (∃ (sys : AlignmentArrow.LiouvilleKuramotoSystem (K b₀) (ω b₀) (fun _ => 0))
       (reg : AlignmentArrow.KuramotoRegistrarExport sys Bool bath),
      sys.dS_osc = 0 ∧ sys.dS_whole = 0 ∧ reg.dt = dt ∧ reg.run.totalHeat = 0) := by
  have hzero_term : ∀ θ : NestedPhase N,
      K b₀ * ((N b₀ : ℝ) * AlignmentArrow.orderParamSq (θ b₀) - 1) = 0 := by
    intro θ; rw [hKb₀, zero_mul]
  let θ_bad : NestedPhase N :=
    fun b j => if b = b₀ then 2 * Real.pi * (j.val : ℝ) / (N b : ℝ) else 0
  have hr0 : AlignmentArrow.orderParamSq (θ_bad b₀) = 0 := by
    have hfun : θ_bad b₀ = fun j : Fin (N b₀) => 2 * Real.pi * (j.val : ℝ) / (N b₀ : ℝ) := by
      funext j; simp [θ_bad]
    rw [hfun, AlignmentArrow.orderParamSq_eq_orderParameter_sq,
      OrderParameter.order_zero_splay hNb₀, zero_pow two_ne_zero]
  have hnotPulse : ¬ JointPulse q θ_bad := by
    intro hp
    have hAligned := ((jointPulse_iff hN q θ_bad).mp hp).1 b₀
    have hr1 := (AlignmentArrow.orderParamSq_eq_one_iff_aligned (hN b₀) (θ_bad b₀)).mpr hAligned
    linarith
  have hmax : contractionRate (nestedField q K J ω) θ_bad = maxContractionRate N q K J := by
    rw [(nested_contraction_rate hN q K J ω θ_bad).2]
    unfold maxContractionRate
    congr 1
    · refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b = b₀
      · subst hb; simp [hKb₀]
      · have hfun : θ_bad b = fun _ => 0 := by funext j; simp [θ_bad, hb]
        rw [hfun, (AlignmentArrow.orderParamSq_eq_one_iff_aligned (hN b) _).mpr
          (AlignmentArrow.fullPhaseAlignment_of_all_eq fun _ _ => rfl), mul_one]
    · refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hinc : bandLo e = b₀ ∨ bandHi e = b₀
      · simp [hJinc e hinc]
      · push Not at hinc
        have hlo : θ_bad (bandLo e) = fun _ => 0 := by funext j; simp [θ_bad, hinc.1]
        have hhi : θ_bad (bandHi e) = fun _ => 0 := by funext k; simp [θ_bad, hinc.2]
        have hc1 : crossBandCoherence q θ_bad e = 1 := by
          rw [(crossBandCoherence_eq_one_iff hN q θ_bad e).1]
          intro j k
          simp [hlo, hhi]
        rw [hc1, mul_one]
  have hquad0 : ∀ v : NestedPhase N, (∀ b ≠ b₀, ∀ i, v b i = 0) →
      nestedQuadForm q K J θ_bad v = 0 := by
    intro v hsupp
    rw [nestedQuadForm_eq]
    have h1 :
        ∑ b : Fin M, (K b / (2 * (N b : ℝ))) *
          ∑ i : Fin (N b), ∑ j : Fin (N b),
            Real.cos (θ_bad b j - θ_bad b i) * (v b j - v b i) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : b = b₀
      · subst hb; simp [hKb₀]
      · simp [hsupp b hb]
    have h2 :
        ∑ e : Fin (M - 1), (J e / ((N (bandLo e) : ℝ) * (N (bandHi e) : ℝ))) *
          ∑ j : Fin (N (bandLo e)), ∑ k : Fin (N (bandHi e)),
            Real.cos ((q : ℝ) * θ_bad (bandLo e) j - θ_bad (bandHi e) k) *
              ((q : ℝ) * v (bandLo e) j - v (bandHi e) k) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun e _ => ?_
      by_cases hinc : bandLo e = b₀ ∨ bandHi e = b₀
      · simp [hJinc e hinc]
      · push Not at hinc
        simp [hsupp (bandLo e) hinc.1, hsupp (bandHi e) hinc.2]
    rw [h1, h2]
    ring
  have hzeroArrow := AlignmentArrow.zero_coupling_no_arrow (hN b₀) (ω b₀) (fun _ => 0) bath hdt
  obtain ⟨sys0, reg0, hosc, hwhole, hdtEq, _, htot⟩ := hzeroArrow.2.2.2
  refine ⟨hzero_term, ⟨hr0, hnotPulse, hmax, hquad0⟩, ?_⟩
  rw [hKb₀]
  exact ⟨sys0, reg0, hosc, hwhole, hdtEq, htot⟩

/-- **Countermodel 1b (`zero_slow_coupling_breaks_pulse_with_pac`):**
Even with STRICTLY POSITIVE cross-band phase-amplitude coupling `∀ e, 0 < J e` and `2 ≤ q`,
setting `K 0 = 0` in the slow band `b = 0` (with `2 ≤ N 0`) STILL breaks the pulse uniqueness:
the unaligned slow-band configuration `θ 0 j = if j = 0 then 0 else 2π / q` (all other bands at `0`)
is NOT a `JointPulse` (its `q`-th harmonic aliases `2π / q` to `0 mod 2π`, while its fundamental
phase is incoherent), yet achieves the exact `maxContractionRate`! -/
theorem zero_slow_coupling_breaks_pulse_with_pac {M : ℕ} (hM : 1 ≤ M) {N : Fin M → ℕ}
    (hN : ∀ b, 1 ≤ N b) (hN0 : 2 ≤ N ⟨0, Nat.succ_le_iff.mp hM⟩)
    {q : ℕ} (hq : 2 ≤ q)
    (K : Fin M → ℝ) (hK0 : K ⟨0, Nat.succ_le_iff.mp hM⟩ = 0)
    (J : Fin (M - 1) → ℝ) (ω : NestedPhase N) :
    ∃ θ : NestedPhase N,
      ¬ JointPulse q θ ∧
      contractionRate (nestedField q K J ω) θ = maxContractionRate N q K J := by
  let b₀ : Fin M := ⟨0, Nat.succ_le_iff.mp hM⟩
  have hNb₀ : 2 ≤ N b₀ := hN0
  have hKb₀ : K b₀ = 0 := hK0
  let θ : NestedPhase N := fun b j =>
    if b = b₀ then (if j.val = 0 then 0 else 2 * Real.pi / (q : ℝ)) else 0
  refine ⟨θ, ?_, ?_⟩
  · intro hPulse
    have hAligned := ((jointPulse_iff hN q θ).mp hPulse).1 b₀
    have h01 := hAligned ⟨0, by omega⟩ ⟨1, by omega⟩
    have hval0 : θ b₀ ⟨0, by omega⟩ = 0 := by simp [θ]
    have hval1 : θ b₀ ⟨1, by omega⟩ = 2 * Real.pi / (q : ℝ) := by simp [θ]
    rw [hval0, hval1] at h01
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h01
    have hEq1 : Complex.exp (Complex.I * ((2 * Real.pi * (1 / (q : ℝ)) : ℝ) : ℂ)) = 1 := by
      have harg : (2 * Real.pi * (1 / (q : ℝ)) : ℝ) = 2 * Real.pi / (q : ℝ) := by ring
      rw [harg]
      exact h01.symm
    obtain ⟨k, hk⟩ := (exp_two_pi_mul_I_eq_one_iff (1 / (q : ℝ))).mp hEq1
    have hqPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hqGt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
    have hkPos : (0 : ℝ) < (k : ℝ) := by
      rw [← hk]; exact one_div_pos.mpr hqPos
    have hkLt1 : (k : ℝ) < 1 := by
      rw [← hk]
      exact (div_lt_one hqPos).mpr hqGt1
    have hkZpos : (0 : ℤ) < k := by exact_mod_cast hkPos
    have hkZlt : k < (1 : ℤ) := by exact_mod_cast hkLt1
    omega
  · rw [(nested_contraction_rate hN q K J ω θ).2]
    unfold maxContractionRate
    congr 1
    · refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b = b₀
      · subst hb; simp [hKb₀]
      · have hfun : θ b = fun _ => 0 := by funext j; simp [θ, hb]
        rw [hfun, (AlignmentArrow.orderParamSq_eq_one_iff_aligned (hN b) _).mpr
          (AlignmentArrow.fullPhaseAlignment_of_all_eq fun _ _ => rfl), mul_one]
    · refine Finset.sum_congr rfl fun e _ => ?_
      have hhi_ne : bandHi e ≠ b₀ := by
        intro h
        have hv := congrArg Fin.val h
        simp [bandHi, b₀] at hv
      have hhi0 : ∀ k, θ (bandHi e) k = 0 := fun k => by simp [θ, hhi_ne]
      have hc1 : crossBandCoherence q θ e = 1 := by
        rw [(crossBandCoherence_eq_one_iff hN q θ e).1]
        intro j k
        rw [hhi0 k, sub_zero]
        by_cases hlo : bandLo e = b₀
        · by_cases hj : j.val = 0
          · simp [θ, hlo, hj]
          · simp only [θ, hlo, hj, ↓reduceIte]
            have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hmul : (q : ℝ) * (2 * Real.pi / (q : ℝ)) = 2 * Real.pi := by field_simp [hqne]
            rw [hmul, Real.cos_two_pi]
        · simp [θ, hlo]
      rw [hc1, mul_one]

/-- Irrationality predicate on `ℝ` (`x` is not the cast of any rational number `r : ℚ`). -/
def IsIrrational (x : ℝ) : Prop :=
  ∀ r : ℚ, (r : ℝ) ≠ x

/-- Elementary proof that `√2` is irrational (`∀ r : ℚ, (r : ℝ) ≠ Real.sqrt 2`). -/
theorem sqrt_two_isIrrational : IsIrrational (Real.sqrt 2) := by
  intro r hr
  have hsqR : ((r ^ 2 : ℚ) : ℝ) = 2 := by
    push_cast
    rw [hr, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsqQ : r ^ 2 = 2 := by exact_mod_cast hsqR
  have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hnum_eq : (r.num : ℚ) ^ 2 = 2 * (r.den : ℚ) ^ 2 := by
    have h1 := r.num_div_den
    rw [← h1, div_pow] at hsqQ
    field_simp [hden_ne] at hsqQ
    linarith
  have hnumZ : r.num ^ 2 = 2 * (r.den : ℤ) ^ 2 := by exact_mod_cast hnum_eq
  have hnumN : r.num.natAbs ^ 2 = 2 * r.den ^ 2 := by
    have h1 : ((r.num.natAbs ^ 2 : ℕ) : ℤ) = ((2 * r.den ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs]
      exact hnumZ
    exact_mod_cast h1
  have hnum_even : 2 ∣ r.num.natAbs := by
    have hmod : (r.num.natAbs % 2) ^ 2 % 2 = 0 := by
      have h := congrArg (· % 2) hnumN
      rw [Nat.pow_mod, Nat.mul_mod] at h
      simpa using h
    have hrem : r.num.natAbs % 2 = 0 := by
      have hlt : r.num.natAbs % 2 < 2 := Nat.mod_lt _ (by omega)
      interval_cases (r.num.natAbs % 2) <;> simp at hmod ⊢
    exact Nat.dvd_of_mod_eq_zero hrem
  obtain ⟨m, hm⟩ := hnum_even
  have hdenN : r.den ^ 2 = 2 * m ^ 2 := by
    rw [hm] at hnumN
    nlinarith
  have hden_even : 2 ∣ r.den := by
    have hmod : (r.den % 2) ^ 2 % 2 = 0 := by
      have h := congrArg (· % 2) hdenN
      rw [Nat.pow_mod, Nat.mul_mod] at h
      simpa using h
    have hrem : r.den % 2 = 0 := by
      have hlt : r.den % 2 < 2 := Nat.mod_lt _ (by omega)
      interval_cases (r.den % 2) <;> simp at hmod ⊢
    exact Nat.dvd_of_mod_eq_zero hrem
  have hdvd1 : 2 ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd ⟨m, hm⟩ hden_even
  rw [r.reduced] at hdvd1
  have hle := Nat.le_of_dvd one_pos hdvd1
  omega

/-- **Countermodel 2a (`incommensurate_no_exact_recurrence`):**
For any frequency profile `f : Fin M → ℝ` containing two bands `b₀, b₁` with `f b₀ ≠ 0` and
irrational frequency ratio `IsIrrational (f b₁ / f b₀)`, the linear torus flow
`t ↦ (b, j ↦ φ₀ b j + 2π f b t)` has **no exact simultaneous recurrence** at any `t ≠ 0`. -/
theorem incommensurate_no_exact_recurrence {M : ℕ} {N : Fin M → ℕ} (hN : ∀ b, 1 ≤ N b)
    (f : Fin M → ℝ) (φ₀ : NestedPhase N)
    {b₀ b₁ : Fin M} (hf₀ : f b₀ ≠ 0) (hirr : IsIrrational (f b₁ / f b₀))
    {t : ℝ} (ht : t ≠ 0) :
    ¬ SimultaneousReturn (fun s b j => φ₀ b j + 2 * Real.pi * f b * s) t := by
  intro hRet
  have hband_int : ∀ b : Fin M, ∃ k : ℤ, f b * t = (k : ℝ) := by
    intro b
    have hb := hRet b ⟨0, Nat.succ_le_iff.mp (hN b)⟩
    simp only [mul_zero, add_zero] at hb
    have hfac : Complex.exp (Complex.I * ((2 * Real.pi * (f b * t) : ℝ) : ℂ)) = 1 := by
      have hne : Complex.exp (Complex.I * (φ₀ b ⟨0, Nat.succ_le_iff.mp (hN b)⟩ : ℂ)) ≠ 0 :=
        Complex.exp_ne_zero _
      have hmul :
          Complex.exp (Complex.I * ((2 * Real.pi * (f b * t) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (φ₀ b ⟨0, Nat.succ_le_iff.mp (hN b)⟩ : ℂ)) =
            Complex.exp (Complex.I * (φ₀ b ⟨0, Nat.succ_le_iff.mp (hN b)⟩ : ℂ)) := by
        rw [← Complex.exp_add]
        have harg :
            Complex.I * ((2 * Real.pi * (f b * t) : ℝ) : ℂ) +
                Complex.I * (φ₀ b ⟨0, Nat.succ_le_iff.mp (hN b)⟩ : ℂ) =
              Complex.I * ((φ₀ b ⟨0, Nat.succ_le_iff.mp (hN b)⟩ + 2 * Real.pi * f b * t : ℝ) : ℂ) := by
          push_cast; ring
        rw [harg, hb]
      exact mul_right_cancel₀ hne (by simpa using hmul)
    exact (exp_two_pi_mul_I_eq_one_iff (f b * t)).mp hfac
  obtain ⟨k₀, hk₀⟩ := hband_int b₀
  obtain ⟨k₁, hk₁⟩ := hband_int b₁
  have hk₀_ne : (k₀ : ℝ) ≠ 0 := by
    rw [← hk₀]
    exact mul_ne_zero hf₀ ht
  have hrat : (((k₁ : ℚ) / (k₀ : ℚ) : ℚ) : ℝ) = f b₁ / f b₀ := by
    push_cast
    have h1 : f b₁ / f b₀ = (f b₁ * t) / (f b₀ * t) := by
      field_simp [hf₀, ht]
    rw [h1, hk₁, hk₀]
  exact hirr ((k₁ : ℚ) / (k₀ : ℚ)) hrat

/-- **Countermodel 2b (`sqrt_two_incommensurate_no_recurrence`):**
Concrete 2-band incommensurate witness with `f₀ = 1` and `f₁ = √2`: aligned at `t = 0`, yet no
`t ≠ 0` ever repeats the joint alignment on `(S¹)^{N₀ + N₁}`. -/
theorem sqrt_two_incommensurate_no_recurrence {N : Fin 2 → ℕ} (hN : ∀ b, 1 ≤ N b) :
    let f : Fin 2 → ℝ := fun b => if b.val = 0 then 1 else Real.sqrt 2
    let traj : ℝ → NestedPhase N := fun s b _ => 2 * Real.pi * f b * s
    SimultaneousReturn traj 0 ∧
    ∀ t : ℝ, t ≠ 0 → ¬ SimultaneousReturn traj t := by
  intro f traj
  refine ⟨fun _ _ => rfl, fun t ht => ?_⟩
  have hf0 : f 0 ≠ 0 := by simp [f]
  have hirr : IsIrrational (f 1 / f 0) := by
    simpa [f] using sqrt_two_isIrrational
  have htraj : traj = fun s b j => (0 : ℝ) + 2 * Real.pi * f b * s := by
    funext s b j; simp [traj]
  rw [htraj]
  exact incommensurate_no_exact_recurrence hN f (fun _ _ => 0) hf0 hirr ht

end Countermodels

end Unification.NestedPulse

-- Audit coverage for every theorem in Unification.NestedPulse
#print axioms Unification.NestedPulse.bandLo_ne_bandHi
#print axioms Unification.NestedPulse.bandLo_injective
#print axioms Unification.NestedPulse.bandHi_injective
#print axioms Unification.NestedPulse.crossBandCoherence_eq_re
#print axioms Unification.NestedPulse.abs_crossBandCoherence_le
#print axioms Unification.NestedPulse.crossBandCoherence_le_one
#print axioms Unification.NestedPulse.cos_sub_eq_one_iff_exp_eq
#print axioms Unification.NestedPulse.crossBandCoherence_eq_one_iff
#print axioms Unification.NestedPulse.nestedUpdate_self
#print axioms Unification.NestedPulse.nestedUpdate_of_ne
#print axioms Unification.NestedPulse.hasDerivAt_crossIncoming_coord
#print axioms Unification.NestedPulse.hasDerivAt_crossOutgoing_coord
#print axioms Unification.NestedPulse.partialDeriv_nestedField
#print axioms Unification.NestedPulse.sum_dite_pos_eq_sum_edges
#print axioms Unification.NestedPulse.sum_dite_lt_eq_sum_edges
#print axioms Unification.NestedPulse.nested_contraction_rate
#print axioms Unification.NestedPulse.nested_gradient_form
#print axioms Unification.NestedPulse.complexOrderParam_eq_exp_of_aligned
#print axioms Unification.NestedPulse.jointPulse_iff
#print axioms Unification.NestedPulse.jointPulse_zero
#print axioms Unification.NestedPulse.contractionRate_max_iff_jointPulse
#print axioms Unification.NestedPulse.contractionRate_ge_of_crossBandAlignment
#print axioms Unification.NestedPulse.hasDerivAt_nestedField_dir
#print axioms Unification.NestedPulse.nestedQuadForm_eq
#print axioms Unification.NestedPulse.finrank_nestedPhase
#print axioms Unification.NestedPulse.finrank_bandMeanSubspace
#print axioms Unification.NestedPulse.finrank_relativeSubspace
#print axioms Unification.NestedPulse.isCompl_relative_bandMean
#print axioms Unification.NestedPulse.nestedQuadForm_at_pulse
#print axioms Unification.NestedPulse.pulse_contracts_relativeSubspace
#print axioms Unification.NestedPulse.pulse_free_dim_le_M
#print axioms Unification.NestedPulse.pulse_ker_dim_eq_one
#print axioms Unification.NestedPulse.splay_harmonic_sum_zero
#print axioms Unification.NestedPulse.splay_no_contraction
#print axioms Unification.NestedPulse.finrank_splayNonContractingSubspace
#print axioms Unification.NestedPulse.splay_nonContracting_quadForm_nonneg
#print axioms Unification.NestedPulse.splay_contracting_complement_dim_ge
#print axioms Unification.NestedPulse.pulse_dimensional_squeeze
#print axioms Unification.NestedPulse.histCount_mul_le_of_pulse_injection
#print axioms Unification.NestedPulse.pulse_cutTime_advance_and_heat
#print axioms Unification.NestedPulse.multi_pulse_cutTime_and_heat
#print axioms Unification.NestedPulse.pulse_squeeze_bits_from_fast_bands
#print axioms Unification.NestedPulse.pulse_erased_phases_to_whole
#print axioms Unification.NestedPulse.nested_liouville_export
#print axioms Unification.NestedPulse.nested_cutTime_heat_rate
#print axioms Unification.NestedPulse.exp_two_pi_mul_I_eq_one_iff
#print axioms Unification.NestedPulse.commensurate_recurrence_iff
#print axioms Unification.NestedPulse.commensurate_min_period
#print axioms Unification.NestedPulse.commensurate_pulse_recurrence_iff
#print axioms Unification.NestedPulse.slow_pulse_grain_and_fast_info
#print axioms Unification.NestedPulse.zero_band_coupling_breaks_pulse
#print axioms Unification.NestedPulse.zero_slow_coupling_breaks_pulse_with_pac
#print axioms Unification.NestedPulse.sqrt_two_isIrrational
#print axioms Unification.NestedPulse.incommensurate_no_exact_recurrence
#print axioms Unification.NestedPulse.sqrt_two_incommensurate_no_recurrence
