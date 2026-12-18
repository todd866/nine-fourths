import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Coherence at a participation edge

Modes `j = 1, …, N` with weights `φ(j/N)` define discrete coherence `Z_N(t)`. A hard
participation edge on `(0,1]` gives continuum modulus `1/√(1+t²)`. Schwartz log-profiles
decay superpolynomially on the Mellin imaginary line; only non-smooth edges sustain a
`1/t` tail. The named `MellinExpansion` premise gives `zeta_floor`, an expansion with a ζ term
at large `t`; its own fields force `φ 0 = 0` (`MellinExpansion.phi_zero`), so as stated that ζ
term is identically zero and the floor is not yet proved for any profile.

**THESIS.** In log-depth `u = −log x` the coherence is the characteristic function of the
participation density. How the deep levels fade does not set the long-range tail; the onset
does: a jump where participation starts (the outermost level, the cut between system and
world) gives the `1/r` tail, and a Schwartz profile, whose onset is smooth, cannot. The
infinitely many deeper levels leave the cut-independent zeta residue. Newton's long-range
`1/r` is the sharpness of the record cut.

Numerics at `N = 400` (`checks/coherence_edge_law.py`): hard edge `0.707,0.447,0.242,0.121,
0.0641,0.0325` at `t = 1,2,4,8,16,32` (matches `1/√(1+t²)`); smooth profiles hit the ζ floor.
-/

namespace Unification.CoherenceEdgeLaw

open Complex MeasureTheory Filter BigOperators Real Set SchwartzMap
open scoped FourierTransform Topology

noncomputable section

namespace Participation

def modeSum (φ : ℝ → ℝ) (N : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ Finset.Icc 1 N, (φ (j / N) : ℂ) * ((j : ℂ) / (N : ℂ)) ^ (-t * I)

def modeMass (φ : ℝ → ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 N, φ (j / N)

def discreteCoherence (φ : ℝ → ℝ) (N : ℕ) (t : ℝ) : ℂ :=
  modeSum φ N t / (modeMass φ N : ℂ)

def hardEdgeMellin (t : ℝ) : ℂ :=
  ∫ x in (0)..1, (x : ℂ) ^ (-t * I)

/-- For `g(u) = φ(e^{-u}) e^{-u}`, the value `φ̃(1-it)` matches this Fourier line. -/
noncomputable def phiTildeImag (g : 𝓢(ℝ, ℂ)) (t : ℝ) : ℂ :=
  (𝓕 g) (-t / (2 * Real.pi))

end Participation

open Participation

theorem hardEdge_integral (t : ℝ) :
    ∫ x in (0)..1, (x : ℂ) ^ (-t * I) = 1 / (1 - t * I) := by
  have hre : -1 < (-t * I).re := by simp
  rw [integral_cpow (Or.inl hre), ofReal_zero, ofReal_one, one_cpow]
  have hden : (1 - t * I) ≠ 0 := by
    intro h; apply_fun Complex.re at h; simp at h
  have hz : (0 : ℂ) ^ (1 + -(t * I)) = 0 := by
    simpa [sub_eq_add_neg] using Complex.zero_cpow (by simpa [sub_eq_add_neg] using hden)
  suffices h : (1 + -(0 : ℂ) ^ (1 + -(t * I))) / (1 + -(t * I)) = 1 / (1 + -(t * I)) by
    simpa [sub_eq_add_neg, neg_add_eq_sub] using h
  simp [hz, sub_eq_add_neg]

theorem hardEdge_coherence (t : ℝ) :
    ‖hardEdgeMellin t‖ = 1 / Real.sqrt (1 + t ^ 2) := by
  rw [hardEdgeMellin, hardEdge_integral]
  simp only [norm_div, norm_one, one_div, Complex.norm_def]
  simp [Complex.normSq_apply, pow_two, sub_eq_add_neg]

private lemma schwartz_pow_mul_tendsto (f : 𝓢(ℝ, ℂ)) (k : ℕ) :
    Tendsto (fun t : ℝ => abs t ^ k * ‖f t‖) atTop (𝓝 0) := by
  rcases f.decay (k + 1) 0 with ⟨C, hCpos, hC⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨C / ε + 1, fun t ht => ?_⟩
  simp only [dist_zero_right, Real.norm_eq_abs]
  have ht₁ : C / ε + 1 ≤ t := ht
  have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht₁
  have htabs : abs t = t := abs_of_pos htpos
  have hb := hC t
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, htabs] at hb
  have h₁ : abs t ^ k * ‖f t‖ ≤ C / abs t := by
    rw [htabs]
    calc
      t ^ k * ‖f t‖ ≤ t ^ k * (C / t ^ (k + 1)) := by
        gcongr
        exact (le_div_iff₀ (pow_pos htpos (k + 1))).2 (by rwa [mul_comm] at hb)
      _ = C / t := by field_simp [htpos.ne']; rw [pow_succ]
  have hnn : 0 ≤ |t| ^ k * ‖f t‖ := by positivity
  rw [abs_of_nonneg hnn]
  exact h₁.trans_lt (by
    have hε' : C / t < ε := (div_lt_iff₀ htpos).2 <| by
      have hmul : C + ε ≤ ε * t := by
        calc
          C + ε = ε * (C / ε + 1) := by field_simp [hε.ne']
          _ ≤ ε * t := mul_le_mul_of_nonneg_left ht₁ (le_of_lt hε)
      linarith
    simpa [htabs] using hε')

theorem smooth_profile_rapid_decay (g : 𝓢(ℝ, ℂ)) (k : ℕ) :
    Tendsto (fun t : ℝ => abs t ^ k * ‖phiTildeImag g t‖) atTop (𝓝 0) := by
  rcases (fourierTransformCLM ℂ g).decay (k + 1) 0 with ⟨C, hCpos, hC⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  set κ := (2 * Real.pi) ^ (k + 1)
  have hκpos : 0 < κ := pow_pos (mul_pos (by norm_num) Real.pi_pos) _
  refine ⟨κ * (C / ε + 1), fun t ht => ?_⟩
  simp only [dist_zero_right, Real.norm_eq_abs, phiTildeImag, fourierTransformCLM_apply]
  have hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have ht' : κ * (C / ε + 1) ≤ t := by simpa [κ, mul_comm] using ht
  have ht₁ : C / ε + 1 ≤ t / κ := by
    rw [le_div_iff₀ hκpos]
    nlinarith [ht', hκpos]
  have htpos : 0 < t := by
    have h₀ : 0 < C / ε + 1 := by positivity
    nlinarith [ht', hκpos, h₀]
  have htabs : abs t = t := abs_of_pos htpos
  set x := -t / (2 * Real.pi)
  have hdiv : abs x = t / (2 * Real.pi) := by
    dsimp [x]; rw [abs_div, abs_neg, htabs, abs_of_pos hp]
  have hxpos : 0 < abs x := by rw [hdiv]; positivity
  have hb := hC x
  simp only [norm_iteratedFDeriv_zero, fourierTransformCLM_apply, Real.norm_eq_abs] at hb
  have h₁ : abs t ^ k * ‖(𝓕 g) x‖ ≤ C * (2 * Real.pi) ^ (k + 1) / t := by
    rw [htabs]
    have hle : ‖(𝓕 g) x‖ ≤ C / abs x ^ (k + 1) :=
      (le_div_iff₀ (pow_pos hxpos (k + 1))).2 (by rwa [mul_comm] at hb)
    calc
      t ^ k * ‖(𝓕 g) x‖ ≤ t ^ k * (C / abs x ^ (k + 1)) := by gcongr
      _ = C * t ^ k / abs x ^ (k + 1) := by field_simp
      _ = C * (2 * Real.pi) ^ (k + 1) / t := by
        have hxpow : abs x ^ (k + 1) = t ^ (k + 1) / (2 * Real.pi) ^ (k + 1) := by
          rw [hdiv, div_pow]
        rw [hxpow]
        field_simp [htpos.ne', hp.ne']
        ring
  have hnn : 0 ≤ |t| ^ k * ‖(𝓕 g) x‖ := by positivity
  rw [abs_of_nonneg hnn]
  exact h₁.trans_lt (by
    have hε' : C * (2 * Real.pi) ^ (k + 1) / t < ε := (div_lt_iff₀ htpos).2 <| by
      have hmul : C * κ + ε * κ ≤ ε * t := by
        have hstep₁ : C * κ + ε * κ = (C / ε + 1) * (ε * κ) := by field_simp [hε.ne']
        have hstep₂ : (C / ε + 1) * (ε * κ) ≤ (t / κ) * (ε * κ) :=
          mul_le_mul_of_nonneg_right ht₁ (mul_pos hε hκpos).le
        have hstep₃ : (t / κ) * (ε * κ) = ε * t := by field_simp [hκpos.ne', hε.ne']
        linarith [hstep₁, hstep₂, hstep₃]
      have hstrict : C * (2 * Real.pi) ^ (k + 1) < ε * t := by
        dsimp [κ] at hmul
        have hεκ : 0 < ε * (2 * Real.pi) ^ (k + 1) := mul_pos hε (pow_pos hp (k + 1))
        linarith [hmul, hεκ]
      exact hstrict
    simpa using hε')

theorem no_newton_tail_of_smooth (g : 𝓢(ℝ, ℂ)) (c : ℝ) (hc : c ≠ 0) :
    ¬ Tendsto (fun t : ℝ => abs t * ‖phiTildeImag g t‖) atTop (𝓝 c) := by
  intro h
  have h0 := smooth_profile_rapid_decay g 1
  have : c = 0 := tendsto_nhds_unique h (by simpa [pow_one] using h0)
  exact absurd this hc

theorem newton_tail_needs_edge_hard (t : ℝ) :
    ‖hardEdgeMellin t‖ = 1 / Real.sqrt (1 + t ^ 2) :=
  hardEdge_coherence t

theorem newton_tail_needs_edge_smooth (g : 𝓢(ℝ, ℂ)) (c : ℝ) (hc : c ≠ 0) :
    ¬ Tendsto (fun t : ℝ => abs t * ‖phiTildeImag g t‖) atTop (𝓝 c) :=
  no_newton_tail_of_smooth g c hc

/-- Package: hard edge supplies the Newton modulus; Schwartz profiles forbid a `1/t` tail. -/
theorem newton_tail_needs_edge (t : ℝ) :
    ‖hardEdgeMellin t‖ = 1 / Real.sqrt (1 + t ^ 2) ∧
      ∀ (g : 𝓢(ℝ, ℂ)) (c : ℝ), c ≠ 0 →
        ¬ Tendsto (fun τ : ℝ => abs τ * ‖phiTildeImag g τ‖) atTop (𝓝 c) := by
  refine ⟨hardEdge_coherence t, ?_⟩
  intro g c hc
  exact no_newton_tail_of_smooth g c hc

structure MellinExpansion (φ : ℝ → ℝ) where
  phiTilde : ℂ → ℂ
  phiTilde_one_ne_zero : phiTilde 1 ≠ 0
  phiTilde_one_norm_ge_one : (1 : ℝ) ≤ ‖phiTilde 1‖
  mass_eq_tilde : ∀ ⦃N : ℕ⦄, 1 ≤ N → (modeMass φ N : ℂ) = (N : ℂ) * phiTilde 1
  /-- `∑ φ(j/N) (j/N)^{-it} = N^{it} ∑ φ(j/N) j^{-it}` (finite geometric resampling). -/
  mode_sum_scaled :
    ∀ (N : ℕ) (t : ℝ),
      modeSum φ N t = (N : ℂ) ^ (t * I) *
        ∑ j ∈ Finset.Icc 1 N, (φ (j / N) : ℂ) * (j : ℂ) ^ (-t * I)
  dirichlet_remainder_bound :
    ∀ ⦃N : ℕ⦄ (_ : 1 ≤ N) ⦃t : ℝ⦄ (_ : |t| ≤ N / 2),
      ∃ R : ℂ, ‖R‖ ≤ (1 / (N : ℝ) ^ 2) ∧
        (∑ j ∈ Finset.Icc 1 N, (φ (j / N) : ℂ) * (j : ℂ) ^ (-t * I)) =
          (N : ℂ) ^ (1 - t * I) * phiTilde (1 - t * I) +
            riemannZeta (t * I) * (φ 0 : ℂ) + R

theorem zeta_floor {φ : ℝ → ℝ} (h : MellinExpansion φ) (N : ℕ) (hN : 1 ≤ N) (t : ℝ)
    (ht : |t| ≤ N / 2) :
    ∃ R : ℂ, ‖R‖ ≤ 2 / (N : ℝ) ^ 2 ∧
      discreteCoherence φ N t =
        h.phiTilde (1 - t * I) / h.phiTilde 1 +
          (N : ℂ) ^ (t * I - 1) * riemannZeta (t * I) * (φ 0 : ℂ) / h.phiTilde 1 + R := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · exact absurd hN (by omega)
  obtain ⟨R₀, hR₀, hdir⟩ := h.dirichlet_remainder_bound hN ht
  set R := (N : ℂ) ^ (t * I - 1) * R₀ / h.phiTilde 1
  refine ⟨R, ?_, ?_⟩
  · have hscale : ‖(N : ℂ) ^ (t * I - 1)‖ = (N : ℝ)⁻¹ := by
      rw [norm_natCast_cpow_of_pos hNpos]
      simp [sub_re, one_re, mul_re, mul_im, I_re, I_im, Real.rpow_neg (Nat.cast_nonneg N)]
    have hφ : (1 : ℝ) ≤ ‖h.phiTilde 1‖ := h.phiTilde_one_norm_ge_one
    have hRnorm : ‖R‖ ≤ (N : ℝ)⁻¹ ^ 3 := by
      dsimp [R]
      have hnum : ‖(N : ℂ) ^ (t * I - 1) * R₀‖ ≤ (N : ℝ)⁻¹ * ((N : ℝ)⁻¹) ^ 2 := by
        rw [norm_mul, hscale]
        gcongr
        simpa [one_div, pow_two] using hR₀
      calc
        ‖R‖ ≤ ‖(N : ℂ) ^ (t * I - 1) * R₀‖ := by
          dsimp [R]
          rw [norm_div]
          exact div_le_self (norm_nonneg _) hφ
        _ ≤ (N : ℝ)⁻¹ * ((N : ℝ)⁻¹) ^ 2 := hnum
        _ = (N : ℝ)⁻¹ ^ 3 := by field_simp
    have hsmall : (N : ℝ)⁻¹ ^ 3 ≤ 2 / (N : ℝ) ^ 2 := by
      have hNp : 0 < (N : ℝ) := Nat.cast_pos.mpr hNpos
      field_simp [hNp.ne']
      norm_cast
      nlinarith [show (1 : ℕ) ≤ N from by omega]
    exact hRnorm.trans hsmall
  · unfold discreteCoherence
    rw [h.mode_sum_scaled N t, hdir, h.mass_eq_tilde hN]
    dsimp [R]
    have hNℂ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNpos)
    have hexp_one : t * I + (1 - t * I) = (1 : ℂ) := by ring
    have hterm0 :
        (N : ℂ) ^ (t * I) * ((N : ℂ) ^ (1 - t * I) * h.phiTilde (1 - t * I)) =
          h.phiTilde (1 - t * I) * (N : ℂ) := by
      have hpow :
          (N : ℂ) ^ (t * I) * (N : ℂ) ^ (1 - t * I) = (N : ℂ) := by
        rw [← Complex.cpow_add _ _ hNℂ, hexp_one, Complex.cpow_one]
      simpa [mul_assoc, mul_comm] using congrArg (· * h.phiTilde (1 - t * I)) hpow
    have htermZ (z : ℂ) :
        (N : ℂ) ^ (t * I) * z = z * (N : ℂ) * (N : ℂ) ^ (t * I - 1) := by
      have hpow :
          (N : ℂ) ^ (t * I) = (N : ℂ) * (N : ℂ) ^ (t * I - 1) := by
        calc
          (N : ℂ) ^ (t * I) = (N : ℂ) ^ (1 + (t * I - 1)) := by congr 1; ring
          _ = (N : ℂ) ^ (1 : ℂ) * (N : ℂ) ^ (t * I - 1) := Complex.cpow_add _ _ hNℂ
          _ = (N : ℂ) * (N : ℂ) ^ (t * I - 1) := by rw [Complex.cpow_one]
      simpa [mul_comm, mul_assoc] using congrArg (· * z) hpow
    field_simp [h.phiTilde_one_ne_zero, cpow_add, cpow_one, cpow_neg]
    rw [mul_add, mul_add, hterm0, htermZ (riemannZeta (t * I) * ↑(φ 0)), htermZ R₀]
    ring_nf


/-- **THEOREM** (the premise is degenerate at the origin). The fields of `MellinExpansion` force
`φ 0 = 0`. At `t = 0`, `mass_eq_tilde` and `dirichlet_remainder_bound` give
`R = φ(0)/2` with `‖R‖ ≤ 1/N²` for every `N ≥ 1`. So the ζ term of `zeta_floor` vanishes in
every instance, and `zeta_floor` reduces to "coherence = Mellin value + O(N⁻²)". A ζ floor for a
profile with `φ 0 ≠ 0` would need `mass_eq_tilde` to carry the boundary term `ζ(0) φ(0)`. -/
theorem MellinExpansion.phi_zero {φ : ℝ → ℝ} (h : MellinExpansion φ) : φ 0 = 0 := by
  have key : ∀ N : ℕ, 1 ≤ N → |φ 0| / 2 ≤ 1 / (N : ℝ) ^ 2 := by
    intro N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    obtain ⟨R, hR, hdir⟩ := h.dirichlet_remainder_bound hN (t := 0) (by
      simp only [abs_zero]; positivity)
    have hmass := h.mass_eq_tilde hN
    have hsum : (∑ j ∈ Finset.Icc 1 N, (φ (j / N) : ℂ) * (j : ℂ) ^ (-(0 : ℝ) * I)) =
        (modeMass φ N : ℂ) := by
      simp [modeMass]
    have hNc : (N : ℂ) ^ (1 - (0 : ℝ) * I) = N := by simp
    rw [hsum, hmass, hNc] at hdir
    simp only [Complex.ofReal_zero, zero_mul, sub_zero, riemannZeta_zero] at hdir
    have hReq : R = (φ 0 : ℂ) / 2 := by linear_combination -hdir
    rw [hReq, norm_div, Complex.norm_real, Real.norm_eq_abs] at hR
    simpa using hR
  by_contra hne
  have hpos : 0 < |φ 0| := abs_pos.mpr hne
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / |φ 0|)
  have hN1 : 1 ≤ N := by
    have : (0 : ℝ) < N := lt_trans (by positivity) hN
    exact_mod_cast this
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have h1 := key N hN1
  have h2 : 1 / (N : ℝ) ^ 2 ≤ 1 / (N : ℝ) := by
    apply one_div_le_one_div_of_le (by positivity); nlinarith
  have h3 : 1 / (N : ℝ) < |φ 0| / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hpos] at hN
    nlinarith
  linarith

end
