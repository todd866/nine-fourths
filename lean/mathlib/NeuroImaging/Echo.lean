import NeuroImaging.Bloch
import Unification.Landauer

/-!
# Free Induction Decay, Spin Echoes, CPMG, and Irreversible Dephasing

Standard NMR/MRI echo physics:
* Finite spin ensembles (`SpinEnsemble`) with normalised isochromat weights and static
  off-resonance frequencies `Δω_i`.
* Free induction decay (`fidSignal`), the envelope bound `‖FID(t)‖ ≤ ‖m₀‖ exp(-t / T₂)`
  (`fid_norm_le_t2_envelope`), and the `T₂*` relation `1 / T₂* = 1 / T₂ + γ ΔB₀`
  (`T2Star`, `T2Star_le_T2`) with explicit Lorentzian continuum scope (`LorentzianT2StarScope`).
* Hahn spin echo (`spinEchoSignal`): a `180°` refocusing pulse at `τ` cancels all static
  off-resonance phases identically at `TE = 2 τ` for any finite ensemble
  (`spinEcho_refocuses_static_offsets`, `spinEcho_pure_static_perfect_recovery`).
* Environment-coupled random phase dephasing (`randomPhaseExpectation`): exact variance-drop
  identity (`randomPhase_normSq_identity`), strict expectation decay whenever the phase
  distribution is nontrivial (`randomPhase_strict_decay`, `independentRandomPhase_echo_decays`),
  and proof that no RF pulse or CPTP recovery inverse restores irreversible dephasing
  (`no_pulse_restores_irreversible_dephasing`).
* Meiboom–Gill CPMG echo train (`cpmgEcho_refocuses_all_n`) and stimulated echo
  (`stimulatedEcho_exact_decomposition`, yielding the `(1/2) M₀ exp(-TE/T₂) exp(-TM/T₁)`
  refocused component).

## Whole–record ontology reading

* Static off-resonance dispersion across a finite spin ensemble is a reversible re-labelling of
  the upstream whole: the `180°` refocusing pulse runs it back to full amplitude
  (`spinEcho_pure_static_perfect_recovery`). Static dephasing is **not** record formation.
* Irreversible `T₂` relaxation from stochastic spin–environment phase fluctuations contracts
  the ensemble density matrix via `Unification.DephasingChannel.channel`, strictly lowers purity,
  and cannot be undone by any unitary pulse or CPTP inverse (`no_pulse_restores_irreversible_dephasing`).

## Standard references

* E. L. Hahn, *Spin Echoes*, Phys. Rev. 80, 580–594 (1950),
  DOI `10.1103/PhysRev.80.580`.
* H. Y. Carr and E. M. Purcell, *Effects of Diffusion on Free Precession in Nuclear Magnetic
  Resonance Experiments*, Phys. Rev. 94, 630–638 (1954), DOI `10.1103/PhysRev.94.630`.
* S. Meiboom and D. Gill, *Modified Spin-Echo Method for Measuring Nuclear Relaxation Times*,
  Rev. Sci. Instrum. 29, 688–691 (1958), DOI `10.1063/1.1716296`.
* R. W. Brown, Y.-C. N. Cheng, E. M. Haacke, M. R. Thompson, and R. Venkatesan,
  *Magnetic Resonance Imaging: Physical Principles and Sequence Design*, 2nd ed.,
  Wiley-Blackwell (2014), ISBN 978-0-471-72085-0, Ch. 8.
* M. A. Bernstein, K. F. King, and X. J. Zhou, *Handbook of MRI Pulse Sequences*,
  Academic Press / Elsevier (2004), ISBN 978-0-12-092861-3, Ch. 16.
-/

namespace NeuroImaging.Echo

open Unification
open NeuroImaging.Ontology
open NeuroImaging.Spin
open NeuroImaging.Bloch
open scoped BigOperators

/-! ## 1. Complex transverse magnetisation and Bloch correspondence -/

/-- Complex transverse magnetisation `M_+ = M_x + i M_y`. -/
def transverseComplex (v : Vec3) : ℂ :=
  (v 0 : ℂ) + Complex.I * (v 1 : ℂ)

/-- Free Bloch relaxation acts on `M_+ = M_x + i M_y` by multiplication by
`exp(-t / T₂) * exp(-i Δω t)`. -/
theorem transverseComplex_freeRelaxation (p : BlochParams) (Δω : ℝ) (v : Vec3) (t : ℝ) :
    transverseComplex (freeRelaxation p Δω v t) =
      transverseComplex v * (Real.exp (-t / p.T2) : ℂ) *
        Complex.exp (-Complex.I * ((Δω * t : ℝ) : ℂ)) := by
  unfold transverseComplex freeRelaxation
  simp only [mkVec3_zero, mkVec3_one]
  have hexp :
      Complex.exp (-Complex.I * ((Δω * t : ℝ) : ℂ)) =
        (Real.cos (Δω * t) : ℂ) - Complex.I * (Real.sin (Δω * t) : ℂ) := by
    rw [show -Complex.I * ((Δω * t : ℝ) : ℂ) = (-(Δω * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  rw [hexp]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- A `180°` pulse about `+x` conjugates complex transverse magnetisation `M_+ ↦ star M_+`. -/
theorem transverseComplex_rfPulseX_pi (v : Vec3) :
    transverseComplex (rfPulseX Real.pi v) = star (transverseComplex v) := by
  rw [rfPulseX_pi_inverts_z]
  simp only [transverseComplex, mkVec3_zero, mkVec3_one, map_add, map_mul,
    Complex.star_def, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  ring

/-- A `180°` pulse about `+y` reflects `M_+ ↦ -star M_+`. -/
theorem transverseComplex_rfPulseY_pi (v : Vec3) :
    transverseComplex (rfPulseY Real.pi v) = -star (transverseComplex v) := by
  rw [rfPulseY_pi_inverts_x_z]
  simp only [transverseComplex, mkVec3_zero, mkVec3_one, map_add, map_mul,
    Complex.star_def, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  ring

/-! ## 2. Finite spin ensembles, FID, and T₂* -/

/-- A finite ensemble of spin isochromats indexed by `ι`, with normalised nonnegative weights
and static off-resonance frequencies `Δω : ι → ℝ`. -/
structure SpinEnsemble (ι : Type*) [Fintype ι] where
  weight : ι → ℝ
  weight_nonneg : ∀ i, 0 ≤ weight i
  weight_sum : ∑ i : ι, weight i = 1
  Δω : ι → ℝ

/-- Single-isochromat free induction decay factor: `m₀ exp(-t / T₂) exp(-i Δω t)`. -/
noncomputable def fidIsochromat (T2 Δω t : ℝ) (m₀ : ℂ) : ℂ :=
  m₀ * (Real.exp (-t / T2) : ℂ) * Complex.exp (-Complex.I * ((Δω * t : ℝ) : ℂ))

/-- Ensemble FID transverse signal `∑_i w_i m₀ exp(-t / T₂) exp(-i Δω_i t)`. -/
noncomputable def fidSignal {ι : Type*} [Fintype ι] (E : SpinEnsemble ι)
    (T2 t : ℝ) (m₀ : ℂ) : ℂ :=
  ∑ i : ι, (E.weight i : ℂ) * fidIsochromat T2 (E.Δω i) t m₀

/-- Helper: unit-circle complex exponential has norm `1`. -/
private theorem norm_exp_neg_I_mul_real (θ : ℝ) :
    ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
  rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (-θ)

/-- Helper: positive-real complex exponential has norm `1`. -/
private theorem norm_exp_I_mul_real (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I θ

/-- **FID envelope bound:** static off-resonance dispersion can only attenuate (or preserve) the
transverse signal relative to the intrinsic `T₂` decay envelope `‖m₀‖ exp(-t / T₂)`. -/
theorem fid_norm_le_t2_envelope {ι : Type*} [Fintype ι] (E : SpinEnsemble ι)
    (T2 t : ℝ) (m₀ : ℂ) :
    ‖fidSignal E T2 t m₀‖ ≤ ‖m₀‖ * Real.exp (-t / T2) := by
  unfold fidSignal fidIsochromat
  calc
    ‖∑ i : ι, (E.weight i : ℂ) * (m₀ * (Real.exp (-t / T2) : ℂ) *
        Complex.exp (-Complex.I * ((E.Δω i * t : ℝ) : ℂ)))‖
      ≤ ∑ i : ι, ‖(E.weight i : ℂ) * (m₀ * (Real.exp (-t / T2) : ℂ) *
          Complex.exp (-Complex.I * ((E.Δω i * t : ℝ) : ℂ)))‖ :=
          norm_sum_le _ _
    _ = ∑ i : ι, E.weight i * (‖m₀‖ * Real.exp (-t / T2)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (E.weight_nonneg i),
            Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_exp_neg_I_mul_real, mul_one]
    _ = (∑ i : ι, E.weight i) * (‖m₀‖ * Real.exp (-t / T2)) := by
          rw [← Finset.sum_mul]
    _ = ‖m₀‖ * Real.exp (-t / T2) := by
          rw [E.weight_sum, one_mul]

/-- Effective transverse relaxation rate `1 / T₂* = 1 / T₂ + γ ΔB₀` (under the Lorentzian
inhomogeneity scope stated in `LorentzianT2StarScope`). -/
noncomputable def invT2Star (T2 γ ΔB0 : ℝ) : ℝ :=
  1 / T2 + γ * ΔB0

/-- Effective transverse relaxation time `T₂* = 1 / (1 / T₂ + γ ΔB₀)`. -/
noncomputable def T2Star (T2 γ ΔB0 : ℝ) : ℝ :=
  1 / (1 / T2 + γ * ΔB0)

/-- Computable rational `T₂* = 1 / (1 / T₂ + γ ΔB₀)` for golden-vector verification. -/
def T2StarQ (T2 γ ΔB0 : ℚ) : ℚ :=
  1 / (1 / T2 + γ * ΔB0)

/-- `0 < T₂* ≤ T₂` whenever `T₂ > 0` and the inhomogeneity broadening `γ ΔB₀ ≥ 0`. -/
theorem T2Star_le_T2 {T2 γ ΔB0 : ℝ} (hT2 : 0 < T2) (hB : 0 ≤ γ * ΔB0) :
    0 < T2Star T2 γ ΔB0 ∧ T2Star T2 γ ΔB0 ≤ T2 := by
  have hinv_pos : 0 < 1 / T2 := one_div_pos.mpr hT2
  have hden_pos : 0 < 1 / T2 + γ * ΔB0 := by linarith
  refine ⟨one_div_pos.mpr hden_pos, ?_⟩
  unfold T2Star
  rw [div_le_iff₀ hden_pos]
  have h1 : (1 / T2) * T2 = 1 := one_div_mul_cancel hT2.ne'
  nlinarith

/-- Strict inequality `T₂* < T₂` whenever `T₂ > 0` and `γ ΔB₀ > 0`. -/
theorem T2Star_lt_T2 {T2 γ ΔB0 : ℝ} (hT2 : 0 < T2) (hB : 0 < γ * ΔB0) :
    T2Star T2 γ ΔB0 < T2 := by
  have hinv_pos : 0 < 1 / T2 := one_div_pos.mpr hT2
  have hden_pos : 0 < 1 / T2 + γ * ΔB0 := by linarith
  unfold T2Star
  rw [div_lt_iff₀ hden_pos]
  have h1 : (1 / T2) * T2 = 1 := one_div_mul_cancel hT2.ne'
  nlinarith

/-- **Continuum scope hypothesis for `1 / T₂* = 1 / T₂ + γ ΔB₀`:**
Exact mono-exponential `T₂*` decay `exp(-t / T₂*)` holds when the continuum off-resonance
frequency distribution within a voxel is Lorentzian with half-width at half-maximum
`γ ΔB₀` (whose Fourier transform is `exp(-γ ΔB₀ |t|)`). Non-Lorentzian distributions
(e.g., Gaussian or linear slice gradients) exhibit non-exponential FID envelopes.
Source: Brown, Cheng, Haacke, Thompson & Venkatesan (2014), ISBN 978-0-471-72085-0, Ch. 8. -/
structure LorentzianT2StarScope (T2 γ ΔB0 : ℝ) (envelope : ℝ → ℝ) : Prop where
  hT2 : 0 < T2
  hBroad : 0 ≤ γ * ΔB0
  lorentzian_ft : ∀ t ≥ 0, envelope t = Real.exp (-t / T2) * Real.exp (-(γ * ΔB0) * t)

theorem lorentzianT2Star_decay {T2 γ ΔB0 : ℝ} {envelope : ℝ → ℝ}
    (h : LorentzianT2StarScope T2 γ ΔB0 envelope) {t : ℝ} (ht : 0 ≤ t) :
    envelope t = Real.exp (-t / T2Star T2 γ ΔB0) := by
  rw [h.lorentzian_ft t ht, ← Real.exp_add]
  congr 1
  unfold T2Star
  rw [div_div_eq_mul_div, div_one]
  ring

/-! ## 3. Hahn spin echo: exact refocusing of arbitrary static offsets -/

/-- Single-isochromat Hahn spin-echo trajectory: free evolution for `τ`, ideal `180°_x` pulse
(`z ↦ star z`), then free evolution for time `t` after the pulse. -/
noncomputable def spinEchoIsochromat (T2 Δω τ t : ℝ) (m₀ : ℂ) : ℂ :=
  fidIsochromat T2 Δω t (star (fidIsochromat T2 Δω τ m₀))

/-- Ensemble Hahn spin-echo transverse signal at time `t` after a `180°_x` pulse applied at `τ`. -/
noncomputable def spinEchoSignal {ι : Type*} [Fintype ι] (E : SpinEnsemble ι)
    (T2 τ t : ℝ) (m₀ : ℂ) : ℂ :=
  ∑ i : ι, (E.weight i : ℂ) * spinEchoIsochromat T2 (E.Δω i) τ t m₀

/-- Single-isochromat spin-echo phase algebra: the static phase accumulated over `τ` before the
`180°` pulse is inverted to `+Δω τ` and cancels `-Δω t` at `t = τ`. -/
theorem spinEchoIsochromat_eq (T2 Δω τ t : ℝ) (m₀ : ℂ) :
    spinEchoIsochromat T2 Δω τ t m₀ =
      star m₀ * (Real.exp (-(τ + t) / T2) : ℂ) *
        Complex.exp (Complex.I * ((Δω * (τ - t) : ℝ) : ℂ)) := by
  unfold spinEchoIsochromat fidIsochromat
  have hstar_exp :
      star (Complex.exp (-Complex.I * ((Δω * τ : ℝ) : ℂ))) =
        Complex.exp (Complex.I * ((Δω * τ : ℝ) : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  have hphase :
      Complex.exp (Complex.I * ((Δω * τ : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((Δω * t : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((Δω * (τ - t) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hdecay :
      (Real.exp (-τ / T2) : ℂ) * (Real.exp (-t / T2) : ℂ) =
        (Real.exp (-(τ + t) / T2) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
  change (star (Complex.exp (-Complex.I * ((Δω * τ : ℝ) : ℂ))) *
      ((Real.exp (-τ / T2) : ℂ) * star m₀)) *
      (Real.exp (-t / T2) : ℂ) * Complex.exp (-Complex.I * ((Δω * t : ℝ) : ℂ)) = _
  rw [hstar_exp]
  calc
    (Complex.exp (Complex.I * ((Δω * τ : ℝ) : ℂ)) * ((Real.exp (-τ / T2) : ℂ) * star m₀)) *
        (Real.exp (-t / T2) : ℂ) * Complex.exp (-Complex.I * ((Δω * t : ℝ) : ℂ))
      = star m₀ * ((Real.exp (-τ / T2) : ℂ) * (Real.exp (-t / T2) : ℂ)) *
          (Complex.exp (Complex.I * ((Δω * τ : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((Δω * t : ℝ) : ℂ))) := by ring
    _ = star m₀ * (Real.exp (-(τ + t) / T2) : ℂ) *
          Complex.exp (Complex.I * ((Δω * (τ - t) : ℝ) : ℂ)) := by rw [hdecay, hphase]

/-- **Hahn spin-echo theorem:** For any finite ensemble `E` with arbitrary static off-resonance
frequencies `E.Δω`, a `180°` pulse at `τ` refocuses all static offsets identically at `t = τ`
(total echo time `TE = 2 τ`), leaving only the intrinsic `T₂` attenuation `exp(-2 τ / T₂)`. -/
theorem spinEcho_refocuses_static_offsets {ι : Type*} [Fintype ι] (E : SpinEnsemble ι)
    (T2 τ : ℝ) (m₀ : ℂ) :
    spinEchoSignal E T2 τ τ m₀ = star m₀ * (Real.exp (-(2 * τ) / T2) : ℂ) := by
  unfold spinEchoSignal
  have hterm : ∀ i : ι,
      spinEchoIsochromat T2 (E.Δω i) τ τ m₀ = star m₀ * (Real.exp (-(2 * τ) / T2) : ℂ) := by
    intro i
    rw [spinEchoIsochromat_eq]
    have h1 : τ + τ = 2 * τ := by ring
    have h2 : τ - τ = 0 := sub_self τ
    rw [h1, h2]
    simp
  simp_rw [hterm, ← Finset.sum_mul]
  have hsum : (∑ i : ι, (E.weight i : ℂ)) = 1 := by
    exact_mod_cast E.weight_sum
  rw [hsum, one_mul]

/-- Purely static dephasing (without `T₂` relaxation) for an isochromat ensemble, with a `180°_x`
pulse at `τ`. -/
noncomputable def staticSpinEcho {ι : Type*} [Fintype ι] (E : SpinEnsemble ι)
    (τ t : ℝ) (m₀ : ℂ) : ℂ :=
  ∑ i : ι, (E.weight i : ℂ) *
    (star (m₀ * Complex.exp (-Complex.I * ((E.Δω i * τ : ℝ) : ℂ))) *
      Complex.exp (-Complex.I * ((E.Δω i * t : ℝ) : ℂ)))

/-- **Ontology reading (static dephasing is reversible, not a record):**
In the absence of irreversible `T₂` coupling, the `180°` echo at `2 τ` restores `star m₀`
with exact amplitude `‖m₀‖` for any finite ensemble, regardless of how strongly the FID dephased. -/
theorem spinEcho_pure_static_perfect_recovery {ι : Type*} [Fintype ι] (E : SpinEnsemble ι)
    (τ : ℝ) (m₀ : ℂ) :
    staticSpinEcho E τ τ m₀ = star m₀ ∧ ‖staticSpinEcho E τ τ m₀‖ = ‖m₀‖ := by
  have heq : staticSpinEcho E τ τ m₀ = star m₀ := by
    unfold staticSpinEcho
    have hterm : ∀ i : ι,
        star (m₀ * Complex.exp (-Complex.I * ((E.Δω i * τ : ℝ) : ℂ))) *
          Complex.exp (-Complex.I * ((E.Δω i * τ : ℝ) : ℂ)) = star m₀ := by
      intro i
      rw [star_mul, Complex.star_def, ← Complex.exp_conj]
      have hconj : (starRingEnd ℂ) (-Complex.I * ((E.Δω i * τ : ℝ) : ℂ)) =
          Complex.I * ((E.Δω i * τ : ℝ) : ℂ) := by
        simp [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
      rw [hconj, ← Complex.star_def, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
      have hz : Complex.I * ((E.Δω i * τ : ℝ) : ℂ) + -Complex.I * ((E.Δω i * τ : ℝ) : ℂ) = 0 := by
        ring
      rw [hz, Complex.exp_zero, mul_one]
    simp_rw [hterm, ← Finset.sum_mul]
    have hsum : (∑ i : ι, (E.weight i : ℂ)) = 1 := by
      exact_mod_cast E.weight_sum
    rw [hsum, one_mul]
  exact ⟨heq, by rw [heq, norm_star]⟩

/-! ## 4. Environment-coupled random phase: irreversible decay cannot be refocused -/

/-- Expected phase factor `𝔼[exp(i φ)]` under a finite environment probability distribution
`μ : Unification.Landauer.ProbDist Ω`. -/
noncomputable def randomPhaseExpectation {Ω : Type*} [Fintype Ω]
    (μ : Landauer.ProbDist Ω) (φ : Ω → ℝ) : ℂ :=
  ∑ ω : Ω, (μ.prob ω : ℂ) * Complex.exp (Complex.I * (φ ω : ℂ))

/-- Exact pairwise variance identity for unit-circle phase averaging:
`|𝔼[exp(i φ)]|² = 1 - (1/2) ∑_{ω₁, ω₂} p(ω₁) p(ω₂) |exp(i φ(ω₁)) - exp(i φ(ω₂))|²`. -/
theorem randomPhase_normSq_identity {Ω : Type*} [Fintype Ω]
    (μ : Landauer.ProbDist Ω) (φ : Ω → ℝ) :
    Complex.normSq (randomPhaseExpectation μ φ) =
      1 - (1 / 2 : ℝ) * ∑ ω₁ : Ω, ∑ ω₂ : Ω,
        μ.prob ω₁ * μ.prob ω₂ *
          Complex.normSq (Complex.exp (Complex.I * (φ ω₁ : ℂ)) -
            Complex.exp (Complex.I * (φ ω₂ : ℂ))) := by
  let z : Ω → ℂ := fun ω => Complex.exp (Complex.I * (φ ω : ℂ))
  have hz_unit : ∀ ω, Complex.normSq (z ω) = 1 := by
    intro ω
    rw [Complex.normSq_eq_norm_sq, norm_exp_I_mul_real, one_pow]
  have hz_diff : ∀ ω₁ ω₂,
      Complex.normSq (z ω₁ - z ω₂) = 2 - 2 * (z ω₁ * star (z ω₂)).re := by
    intro ω₁ ω₂
    have h1 := hz_unit ω₁
    have h2 := hz_unit ω₂
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im] at h1 h2 ⊢
    linarith
  have hsum_pair :
      (∑ ω₁ : Ω, ∑ ω₂ : Ω, μ.prob ω₁ * μ.prob ω₂ * Complex.normSq (z ω₁ - z ω₂)) =
        2 - 2 * Complex.normSq (randomPhaseExpectation μ φ) := by
    have hnorm :
        Complex.normSq (randomPhaseExpectation μ φ) =
          ∑ ω₁ : Ω, ∑ ω₂ : Ω, μ.prob ω₁ * μ.prob ω₂ * (z ω₁ * star (z ω₂)).re := by
      have hre :
          (Complex.normSq (randomPhaseExpectation μ φ) : ℝ) =
            (randomPhaseExpectation μ φ * star (randomPhaseExpectation μ φ)).re := by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      rw [hre]
      unfold randomPhaseExpectation
      rw [Complex.star_def, map_sum (starRingEnd ℂ), Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun ω₁ _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun ω₂ _ => ?_
      simp only [map_mul, Complex.conj_ofReal]
      have hmul :
          ((μ.prob ω₁ : ℂ) * z ω₁) * ((μ.prob ω₂ : ℂ) * (starRingEnd ℂ) (z ω₂)) =
            ((μ.prob ω₁ * μ.prob ω₂ : ℝ) : ℂ) * (z ω₁ * star (z ω₂)) := by
        rw [Complex.star_def]
        push_cast
        ring
      change (((μ.prob ω₁ : ℂ) * z ω₁) * ((μ.prob ω₂ : ℂ) * (starRingEnd ℂ) (z ω₂))).re = _
      rw [hmul, Complex.re_ofReal_mul]
      rfl
    have h2sum : (∑ ω₁ : Ω, ∑ ω₂ : Ω, μ.prob ω₁ * μ.prob ω₂ * 2) = 2 := by
      have h1 : ∀ ω₁ : Ω, (∑ ω₂ : Ω, μ.prob ω₁ * μ.prob ω₂ * 2) = 2 * μ.prob ω₁ := by
        intro ω₁
        have hstep : (∑ ω₂ : Ω, μ.prob ω₁ * μ.prob ω₂ * 2) =
            (2 * μ.prob ω₁) * ∑ ω₂ : Ω, μ.prob ω₂ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω₂ _ => by ring
        rw [hstep, μ.sum_eq_one, mul_one]
      simp_rw [h1, ← Finset.mul_sum, μ.sum_eq_one, mul_one]
    have hre2 :
        (∑ ω₁ : Ω, ∑ ω₂ : Ω, μ.prob ω₁ * μ.prob ω₂ * (2 * (z ω₁ * star (z ω₂)).re)) =
          2 * Complex.normSq (randomPhaseExpectation μ φ) := by
      rw [hnorm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω₂ _ => by ring
    simp_rw [hz_diff, mul_sub, Finset.sum_sub_distrib, h2sum, hre2]
  rw [hsum_pair]
  ring

/-- **Strict decay of random-phase expectation:**
Whenever the environment phase distribution `μ` assigns positive probability to two distinct
unit-circle phases `exp(i φ ω₁) ≠ exp(i φ ω₂)`, the expected transverse coherence satisfies
`‖𝔼[exp(i φ)]‖ < 1` strictly. -/
theorem randomPhase_strict_decay {Ω : Type*} [Fintype Ω] (μ : Landauer.ProbDist Ω) (φ : Ω → ℝ)
    {ω₁ ω₂ : Ω} (h₁ : 0 < μ.prob ω₁) (h₂ : 0 < μ.prob ω₂)
    (hne : Complex.exp (Complex.I * (φ ω₁ : ℂ)) ≠ Complex.exp (Complex.I * (φ ω₂ : ℂ))) :
    ‖randomPhaseExpectation μ φ‖ < 1 := by
  have hid := randomPhase_normSq_identity μ φ
  let term : Ω → Ω → ℝ := fun a b =>
    μ.prob a * μ.prob b *
      Complex.normSq (Complex.exp (Complex.I * (φ a : ℂ)) - Complex.exp (Complex.I * (φ b : ℂ)))
  have hterm_nn : ∀ a b, 0 ≤ term a b := fun a b =>
    mul_nonneg (mul_nonneg (μ.nonneg a) (μ.nonneg b)) (Complex.normSq_nonneg _)
  have hdiff_ne :
      Complex.exp (Complex.I * (φ ω₁ : ℂ)) - Complex.exp (Complex.I * (φ ω₂ : ℂ)) ≠ 0 :=
    sub_ne_zero.mpr hne
  have hterm_pos : 0 < term ω₁ ω₂ :=
    mul_pos (mul_pos h₁ h₂) (Complex.normSq_pos.mpr hdiff_ne)
  have hinner_le : term ω₁ ω₂ ≤ ∑ b : Ω, term ω₁ b :=
    Finset.single_le_sum (fun b _ => hterm_nn ω₁ b) (Finset.mem_univ ω₂)
  have houter_le : (∑ b : Ω, term ω₁ b) ≤ ∑ a : Ω, ∑ b : Ω, term a b :=
    Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hterm_nn a b)
      (Finset.mem_univ ω₁)
  have hnsq_lt : Complex.normSq (randomPhaseExpectation μ φ) < 1 := by
    change Complex.normSq (randomPhaseExpectation μ φ) =
      1 - (1 / 2 : ℝ) * ∑ a : Ω, ∑ b : Ω, term a b at hid
    linarith
  rw [Complex.normSq_eq_norm_sq] at hnsq_lt
  nlinarith [norm_nonneg (randomPhaseExpectation μ φ)]

/-- **Irreversible environment phase in a spin echo:**
With independent identically distributed random environment phases `φ₁, φ₂ ~ μ` in `[0, τ]`
and `[τ, 2 τ]`, the expected spin-echo factor `𝔼[exp(i (φ₁ - φ₂))]` equals `|𝔼[exp(i φ)]|²`,
which is strictly less than `1` whenever `φ` has nontrivial phase spread. -/
theorem independentRandomPhase_echo_decays {Ω : Type*} [Fintype Ω]
    (μ : Landauer.ProbDist Ω) (φ : Ω → ℝ)
    {ω₁ ω₂ : Ω} (h₁ : 0 < μ.prob ω₁) (h₂ : 0 < μ.prob ω₂)
    (hne : Complex.exp (Complex.I * (φ ω₁ : ℂ)) ≠ Complex.exp (Complex.I * (φ ω₂ : ℂ))) :
    (∑ a : Ω, ∑ b : Ω,
        ((μ.prob a * μ.prob b : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((φ a - φ b : ℝ) : ℂ))) =
      ((‖randomPhaseExpectation μ φ‖ ^ 2 : ℝ) : ℂ) ∧
    ‖randomPhaseExpectation μ φ‖ ^ 2 < 1 := by
  have heq :
      (∑ a : Ω, ∑ b : Ω,
        ((μ.prob a * μ.prob b : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((φ a - φ b : ℝ) : ℂ))) =
      ((‖randomPhaseExpectation μ φ‖ ^ 2 : ℝ) : ℂ) := by
    have hfactor :
        ∀ a b : Ω,
          ((μ.prob a * μ.prob b : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((φ a - φ b : ℝ) : ℂ)) =
          ((μ.prob a : ℂ) * Complex.exp (Complex.I * (φ a : ℂ))) *
            (starRingEnd ℂ) ((μ.prob b : ℂ) * Complex.exp (Complex.I * (φ b : ℂ))) := by
      intro a b
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal]
      have hexp :
          Complex.exp (Complex.I * ((φ a - φ b : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (φ a : ℂ)) * Complex.exp (-Complex.I * (φ b : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp]
      push_cast
      ring
    simp_rw [hfactor, ← Finset.mul_sum, ← Finset.sum_mul, ← map_sum (starRingEnd ℂ)]
    change randomPhaseExpectation μ φ * (starRingEnd ℂ) (randomPhaseExpectation μ φ) = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hlt := randomPhase_strict_decay μ φ h₁ h₂ hne
  exact ⟨heq, by nlinarith [norm_nonneg (randomPhaseExpectation μ φ)]⟩

/-- **No pulse restores irreversible environment dephasing:**
Any environment dephasing channel `DephasingChannel.channel` with coherence factor `c ∈ [0, 1)`
strictly reduces purity on transversely coherent states and has no two-sided CPTP inverse
(in particular, no sequence of unitary RF pulses can invert it). -/
theorem no_pulse_restores_irreversible_dephasing {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ¬ ∃ Ψ : Physlib.CPTPMap (Fin 2) (Fin 2),
      (∀ X, Ψ.map ((DephasingChannel.channel ⟨hc0, hc1.le⟩).map X) = X) ∧
      (∀ Y, (DephasingChannel.channel ⟨hc0, hc1.le⟩).map (Ψ.map Y) = Y) := by
  have hpur :
      Correspondence.ViscousZeitlinFluid.purity
          ((DephasingChannel.channel ⟨hc0, hc1.le⟩).map (blochDensity 1 0 0)) <
        Correspondence.ViscousZeitlinFluid.purity (blochDensity 1 0 0) := by
    have hmap :
        (DephasingChannel.channel ⟨hc0, hc1.le⟩).map (blochDensity 1 0 0) =
          blochDensity c 0 0 := by
      ext i j
      change DephasingChannel.dephase c (blochDensity 1 0 0) i j = _
      fin_cases i <;> fin_cases j <;>
        simp [DephasingChannel.dephase_apply, blochDensity] <;> ring
    rw [hmap, blochDensity_purity, blochDensity_purity]
    nlinarith
  exact Physlib.no_reversible_cptp_of_purity_lt (DephasingChannel.channel ⟨hc0, hc1.le⟩) hpur

/-! ## 5. CPMG echo train (Carr–Purcell–Meiboom–Gill) -/

/-- One Meiboom–Gill CPMG block `τ - 180°_y - τ` on complex transverse magnetisation. -/
noncomputable def cpmgBlock (T2 Δω τ : ℝ) (m : ℂ) : ℂ :=
  fidIsochromat T2 Δω τ (-star (fidIsochromat T2 Δω τ m))

/-- `n`-th CPMG echo of an isochromat starting at `m₀` (iterating `cpmgBlock` `n` times). -/
noncomputable def cpmgIsochromat (T2 Δω τ : ℝ) (n : ℕ) (m₀ : ℂ) : ℂ :=
  (cpmgBlock T2 Δω τ)^[n] m₀

/-- Ensemble `n`-th CPMG echo at `t = 2 n τ` after `90°_x` excitation (`m₀ = -i M₀`). -/
noncomputable def cpmgSignal {ι : Type*} [Fintype ι] (E : SpinEnsemble ι)
    (T2 τ : ℝ) (n : ℕ) (M0 : ℝ) : ℂ :=
  ∑ i : ι, (E.weight i : ℂ) * cpmgIsochromat T2 (E.Δω i) τ n (-Complex.I * (M0 : ℂ))

/-- Single CPMG block preserves purely imaginary `-i A` without sign alternation and cancels
`Δω` identically. -/
theorem cpmgBlock_imag (T2 Δω τ A : ℝ) :
    cpmgBlock T2 Δω τ (-Complex.I * (A : ℂ)) =
      -Complex.I * ((A * Real.exp (-(2 * τ) / T2) : ℝ) : ℂ) := by
  unfold cpmgBlock fidIsochromat
  have hstar_exp :
      star (Complex.exp (-Complex.I * ((Δω * τ : ℝ) : ℂ))) =
        Complex.exp (Complex.I * ((Δω * τ : ℝ) : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  have hphase :
      Complex.exp (Complex.I * ((Δω * τ : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((Δω * τ : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have hz : Complex.I * ((Δω * τ : ℝ) : ℂ) + -Complex.I * ((Δω * τ : ℝ) : ℂ) = 0 := by ring
    rw [hz, Complex.exp_zero]
  have hdecay :
      (Real.exp (-τ / T2) : ℂ) * (Real.exp (-τ / T2) : ℂ) =
        (Real.exp (-(2 * τ) / T2) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  simp only [star_mul, star_neg, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  change -(star (Complex.exp (-Complex.I * ((Δω * τ : ℝ) : ℂ))) *
      ((Real.exp (-τ / T2) : ℂ) * ((A : ℂ) * -(-Complex.I)))) *
      (Real.exp (-τ / T2) : ℂ) * Complex.exp (-Complex.I * ((Δω * τ : ℝ) : ℂ)) = _
  rw [hstar_exp]
  calc
    -(Complex.exp (Complex.I * ((Δω * τ : ℝ) : ℂ)) *
        ((Real.exp (-τ / T2) : ℂ) * ((A : ℂ) * -(-Complex.I)))) *
        (Real.exp (-τ / T2) : ℂ) * Complex.exp (-Complex.I * ((Δω * τ : ℝ) : ℂ))
      = -Complex.I * (A : ℂ) * ((Real.exp (-τ / T2) : ℂ) * (Real.exp (-τ / T2) : ℂ)) *
          (Complex.exp (Complex.I * ((Δω * τ : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((Δω * τ : ℝ) : ℂ))) := by ring
    _ = -Complex.I * ((A * Real.exp (-(2 * τ) / T2) : ℝ) : ℂ) := by
          rw [hdecay, hphase, mul_one]
          push_cast
          ring

/-- **CPMG echo train theorem (Carr–Purcell–Meiboom–Gill):**
For every echo index `n : ℕ` and any finite ensemble `E`, all static offsets `E.Δω` cancel at
the `n`-th echo (`TE_n = 2 n τ`), giving exact signal `-i M₀ exp(-(2 n τ) / T₂)`. -/
theorem cpmgEcho_refocuses_all_n {ι : Type*} [Fintype ι] (E : SpinEnsemble ι)
    (T2 τ : ℝ) (n : ℕ) (M0 : ℝ) :
    cpmgSignal E T2 τ n M0 = -Complex.I * ((M0 * Real.exp (-(2 * (n : ℝ) * τ) / T2) : ℝ) : ℂ) := by
  have hiso : ∀ Δω : ℝ,
      cpmgIsochromat T2 Δω τ n (-Complex.I * (M0 : ℂ)) =
        -Complex.I * ((M0 * Real.exp (-(2 * (n : ℝ) * τ) / T2) : ℝ) : ℂ) := by
    intro Δω
    induction n with
    | zero =>
      simp [cpmgIsochromat]
    | succ k ih =>
      unfold cpmgIsochromat at ih ⊢
      rw [Function.iterate_succ_apply', ih, cpmgBlock_imag]
      congr 1
      push_cast
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      ring
  unfold cpmgSignal
  simp_rw [hiso, ← Finset.sum_mul]
  have hsum : (∑ i : ι, (E.weight i : ℂ)) = 1 := by
    exact_mod_cast E.weight_sum
  rw [hsum, one_mul]

/-! ## 6. Stimulated echo (90° - τ - 90° - TM - 90° - τ) -/

/-- The `y`-component of the phase-encoded stimulated echo pathway after `90°_x - τ - 90°_x -
(TM with longitudinal storage only) - 90°_x - τ` for an isochromat at offset `Δω`. -/
noncomputable def stimulatedEchoPathwayY (p : BlochParams) (Δω τ TM : ℝ) : ℝ :=
  -- Step 1: 90°_x on equilibrium (0, 0, M₀) followed by free evolution τ
  let m1 := freeRelaxation p Δω (rfPulseX (Real.pi / 2) (mkVec3 0 0 p.M0)) τ
  -- Step 2: second 90°_x stores m1_y along +z; keep the phase-encoded longitudinal component
  let mzStored := (rfPulseX (Real.pi / 2) m1) 2
  -- Step 3: T₁ attenuation of the phase-encoded longitudinal component over TM (crushed xy)
  let mzAfterTM := mzStored * Real.exp (-TM / p.T1)
  -- Step 4: third 90°_x tips stored component into transverse plane, followed by free evolution τ
  let m3 := freeRelaxation p Δω (rfPulseX (Real.pi / 2) (mkVec3 0 0 mzAfterTM)) τ
  m3 1

/-- **Stimulated echo exact decomposition (Hahn 1950):**
The `90° - τ - 90° - TM - 90° - τ` stimulated-echo pathway splits into:
1. the static-offset-independent refocused stimulated echo
   `(1/2) M₀ exp(-2 τ / T₂) exp(-TM / T₁)`, and
2. a double-frequency dephasing term `(1/2) M₀ exp(-2 τ / T₂) exp(-TM / T₁) cos(2 Δω τ)`
   that vanishes under crusher gradients. -/
theorem stimulatedEcho_exact_decomposition (p : BlochParams) (Δω τ TM : ℝ) :
    stimulatedEchoPathwayY p Δω τ TM =
      (1 / 2 : ℝ) * p.M0 * Real.exp (-(2 * τ) / p.T2) * Real.exp (-TM / p.T1) +
      (1 / 2 : ℝ) * p.M0 * Real.exp (-(2 * τ) / p.T2) * Real.exp (-TM / p.T1) *
        Real.cos (2 * (Δω * τ)) := by
  unfold stimulatedEchoPathwayY
  simp only [freeRelaxation, rfPulseX, rotX, mkVec3_zero, mkVec3_one, mkVec3_two,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hcos2 : Real.cos (Δω * τ) ^ 2 = (1 + Real.cos (2 * (Δω * τ))) / 2 := by
    have h := Real.cos_two_mul (Δω * τ)
    linarith
  have he2 : Real.exp (-τ / p.T2) * Real.exp (-τ / p.T2) = Real.exp (-(2 * τ) / p.T2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = p.M0 * (Real.exp (-τ / p.T2) * Real.exp (-τ / p.T2)) * Real.exp (-TM / p.T1) *
          Real.cos (Δω * τ) ^ 2 := by ring
    _ = p.M0 * Real.exp (-(2 * τ) / p.T2) * Real.exp (-TM / p.T1) *
          ((1 + Real.cos (2 * (Δω * τ))) / 2) := by rw [he2, hcos2]
    _ = (1 / 2 : ℝ) * p.M0 * Real.exp (-(2 * τ) / p.T2) * Real.exp (-TM / p.T1) +
        (1 / 2 : ℝ) * p.M0 * Real.exp (-(2 * τ) / p.T2) * Real.exp (-TM / p.T1) *
          Real.cos (2 * (Δω * τ)) := by ring

end NeuroImaging.Echo

#print axioms NeuroImaging.Echo.transverseComplex_freeRelaxation
#print axioms NeuroImaging.Echo.transverseComplex_rfPulseX_pi
#print axioms NeuroImaging.Echo.transverseComplex_rfPulseY_pi
#print axioms NeuroImaging.Echo.fid_norm_le_t2_envelope
#print axioms NeuroImaging.Echo.T2Star_le_T2
#print axioms NeuroImaging.Echo.T2Star_lt_T2
#print axioms NeuroImaging.Echo.lorentzianT2Star_decay
#print axioms NeuroImaging.Echo.spinEchoIsochromat_eq
#print axioms NeuroImaging.Echo.spinEcho_refocuses_static_offsets
#print axioms NeuroImaging.Echo.spinEcho_pure_static_perfect_recovery
#print axioms NeuroImaging.Echo.randomPhase_normSq_identity
#print axioms NeuroImaging.Echo.randomPhase_strict_decay
#print axioms NeuroImaging.Echo.independentRandomPhase_echo_decays
#print axioms NeuroImaging.Echo.no_pulse_restores_irreversible_dephasing
#print axioms NeuroImaging.Echo.cpmgBlock_imag
#print axioms NeuroImaging.Echo.cpmgEcho_refocuses_all_n
#print axioms NeuroImaging.Echo.stimulatedEcho_exact_decomposition
