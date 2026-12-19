import Unification.RegistrationHeat.RadiationHorizon
import Unification.TimeLineHull

/-!
# Alignment is when energy enters the record

DOCSTRING-PLACEHOLDER
-/

namespace Unification.RegistrationCore.AlignmentThreshold

open Unification.RegistrationCore Unification.TimeLineHull Filter MeasureTheory
open scoped BigOperators ComplexOrder

noncomputable section

open Classical

/-! ## 1. The energy at a cut from many modes -/

/-- **DEFINITION**. A finite family of modes read by one cut: mode `i` has amplitude `amp i`,
frequency `freq i` and phase offset `phase i`, so its phase at label `t` is
`freq i * t + phase i`. The label `t` is a parameter along the reversible history, not a time. -/
structure Modes (ι : Type*) where
  amp : ι → ℝ
  freq : ι → ℝ
  phase : ι → ℝ

namespace Modes

variable {ι : Type*} (M : Modes ι)

/-- **DEFINITION**. The phase of mode `i` at label `t`. -/
def angle (i : ι) (t : ℝ) : ℝ := M.freq i * t + M.phase i

/-- **DEFINITION**. The contribution `a_i e^{i θ_i(t)}` of mode `i` at the cut. -/
def term (i : ι) (t : ℝ) : ℂ := (M.amp i : ℂ) * Complex.exp ((M.angle i t : ℂ) * Complex.I)

section Finite
variable [Fintype ι]

/-- **DEFINITION**. The coherent sum `Σ a_i e^{i θ_i(t)}` at the cut. -/
def amplitude (t : ℝ) : ℂ := ∑ i, M.term i t

/-- **DEFINITION**. The coherent energy `|Σ a_i e^{i θ_i(t)}|²` at the cut. -/
def coherent (t : ℝ) : ℝ := ‖M.amplitude t‖ ^ 2

/-- **DEFINITION**. The incoherent total `Σ a_i²`. -/
def incoherent : ℝ := ∑ i, M.amp i ^ 2

/-- **DEFINITION**. The ceiling `(Σ |a_i|)²`. -/
def ceiling : ℝ := (∑ i, |M.amp i|) ^ 2

/-- **DEFINITION**. The modes are **aligned** at `t`: every contribution points the same way,
`a_i e^{i θ_i(t)} = |a_i| u` for one unit complex number `u`. -/
def Aligned (t : ℝ) : Prop := ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ i, M.term i t = ((|M.amp i| : ℝ) : ℂ) * u

end Finite

lemma term_re (i : ι) (t : ℝ) : (M.term i t).re = M.amp i * Real.cos (M.angle i t) := by
  simp [term, Complex.exp_ofReal_mul_I_re]

lemma term_im (i : ι) (t : ℝ) : (M.term i t).im = M.amp i * Real.sin (M.angle i t) := by
  simp [term, Complex.exp_ofReal_mul_I_im]

lemma norm_term (i : ι) (t : ℝ) : ‖M.term i t‖ = |M.amp i| := by
  simp [term, Complex.norm_exp_ofReal_mul_I]

variable [Fintype ι]

lemma continuous_amplitude : Continuous M.amplitude := by
  unfold amplitude term angle
  fun_prop

lemma continuous_coherent : Continuous M.coherent := by
  unfold coherent
  exact (M.continuous_amplitude.norm).pow 2

lemma coherent_nonneg (t : ℝ) : 0 ≤ M.coherent t := by
  unfold coherent; positivity

lemma incoherent_nonneg : 0 ≤ M.incoherent :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma norm_amplitude_le (t : ℝ) : ‖M.amplitude t‖ ≤ ∑ i, |M.amp i| := by
  unfold amplitude
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun i _ => M.norm_term i t

/-- **THEOREM** (the range). The coherent energy lies in `[0, (Σ |a_i|)²]`. -/
theorem coherent_mem_Icc (t : ℝ) : M.coherent t ∈ Set.Icc 0 M.ceiling := by
  refine ⟨M.coherent_nonneg t, ?_⟩
  unfold coherent ceiling
  exact pow_le_pow_left₀ (norm_nonneg _) (M.norm_amplitude_le t) 2

/-- The real part of `A e^{iα} · conj (B e^{iβ})` is `A B cos (α − β)`. -/
lemma re_mul_conj_exp (A B α β : ℝ) :
    ((A : ℂ) * Complex.exp ((α : ℂ) * Complex.I) *
      (starRingEnd ℂ) ((B : ℂ) * Complex.exp ((β : ℂ) * Complex.I))).re =
      A * B * Real.cos (α - β) := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, map_mul, Complex.conj_ofReal]
  rw [Real.cos_sub]
  ring

/-- The squared modulus of a finite sum of pure terms `A_x e^{iα_x}` is
`Σ_x Σ_y A_x A_y cos (α_x − α_y)`. -/
lemma norm_sum_sq {κ : Type*} (s : Finset κ) (A α : κ → ℝ) :
    ‖∑ x ∈ s, (A x : ℂ) * Complex.exp ((α x : ℂ) * Complex.I)‖ ^ 2 =
      ∑ x ∈ s, ∑ y ∈ s, A x * A y * Real.cos (α x - α y) := by
  set Z := ∑ x ∈ s, (A x : ℂ) * Complex.exp ((α x : ℂ) * Complex.I)
  have h1 : ‖Z‖ ^ 2 = (Z * (starRingEnd ℂ) Z).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [h1, map_sum, Finset.sum_mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun y _ => re_mul_conj_exp _ _ _ _

/-- **THEOREM** (pairwise form). `|Σ a_i e^{iθ_i}|² = Σ_i Σ_j a_i a_j cos (θ_i − θ_j)`. -/
theorem coherent_eq_pairs (t : ℝ) :
    M.coherent t = ∑ i, ∑ j, M.amp i * M.amp j * Real.cos (M.angle i t - M.angle j t) :=
  norm_sum_sq Finset.univ M.amp (fun i => M.angle i t)

/-- **DEFINITION**. The cross terms `Σ_{i ≠ j} a_i a_j cos (θ_i − θ_j)`: what the coherent energy
has beyond the incoherent total. -/
def cross (t : ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, M.amp i * M.amp j * Real.cos (M.angle i t - M.angle j t)

/-- **THEOREM** (coherent = incoherent + cross). -/
theorem coherent_eq_incoherent_add_cross (t : ℝ) :
    M.coherent t = M.incoherent + M.cross t := by
  rw [coherent_eq_pairs, incoherent, cross, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, Real.cos_zero, mul_one, sq]

/-- **THEOREM** (alignment reaches the ceiling). At an aligned label the coherent energy is the
ceiling `(Σ |a_i|)²`. -/
theorem coherent_of_aligned {t : ℝ} (h : M.Aligned t) : M.coherent t = M.ceiling := by
  obtain ⟨u, hu, hterm⟩ := h
  have hZ : M.amplitude t = ((∑ i, |M.amp i| : ℝ) : ℂ) * u := by
    rw [amplitude, Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_mul, Complex.ofReal_sum]
  rw [coherent, ceiling, hZ, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)]

/-- **THEOREM** (only alignment reaches the ceiling). The coherent energy equals the ceiling
exactly when the modes are aligned. -/
theorem coherent_eq_ceiling_iff (t : ℝ) : M.coherent t = M.ceiling ↔ M.Aligned t := by
  refine ⟨fun h => ?_, M.coherent_of_aligned⟩
  set S := ∑ i, |M.amp i| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hnorm : ‖M.amplitude t‖ = S := by
    have h' : ‖M.amplitude t‖ ^ 2 = S ^ 2 := h
    exact (pow_left_inj₀ (norm_nonneg _) hS0 two_ne_zero).mp h'
  rcases hS0.eq_or_lt with h0 | hpos
  · -- every amplitude vanishes
    have hz : ∀ i, M.amp i = 0 := fun i => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (M.amp i))).mp h0.symm i
        (Finset.mem_univ _)
      exact abs_eq_zero.mp this
    refine ⟨1, by simp, fun i => ?_⟩
    simp [term, hz i]
  · set Z := M.amplitude t
    have hZ0 : Z ≠ 0 := by
      intro hz; rw [hz, norm_zero] at hnorm; linarith
    set u : ℂ := Z / (S : ℂ) with hu
    have hSc : (S : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hunorm : ‖u‖ = 1 := by
      rw [hu, norm_div, hnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
        div_self hpos.ne']
    -- the projections of the terms on `u`
    set w : ι → ℂ := fun i => (starRingEnd ℂ) u * M.term i t with hw
    have hwle : ∀ i, (w i).re ≤ |M.amp i| := fun i => by
      calc (w i).re ≤ ‖w i‖ := Complex.re_le_norm _
        _ = |M.amp i| := by rw [hw]; simp [hunorm, M.norm_term]
    have hsum : ∑ i, (w i).re = S := by
      rw [← Complex.re_sum, hw]
      simp only
      rw [← Finset.mul_sum]
      show ((starRingEnd ℂ) u * Z).re = S
      have : (starRingEnd ℂ) u * Z = (S : ℂ) := by
        have hZu : Z = (S : ℂ) * u := by rw [hu]; field_simp
        rw [hZu, ← mul_assoc, mul_comm ((starRingEnd ℂ) u), mul_assoc, mul_comm ((starRingEnd ℂ) u) u,
          Complex.mul_conj, Complex.normSq_eq_norm_sq, hunorm]
        simp
      rw [this, Complex.ofReal_re]
    have heq : ∀ i, (w i).re = |M.amp i| := by
      have hle : ∀ i ∈ Finset.univ, (w i).re ≤ |M.amp i| := fun i _ => hwle i
      intro i
      exact le_antisymm (hwle i) (by
        by_contra hlt
        push Not at hlt
        have := Finset.sum_lt_sum hle ⟨i, Finset.mem_univ _, hlt⟩
        linarith)
    refine ⟨u, hunorm, fun i => ?_⟩
    have hwnorm : ‖w i‖ = |M.amp i| := by rw [hw]; simp [hunorm, M.norm_term]
    have hwpos : 0 ≤ w i := Complex.re_eq_norm.mp (by rw [heq i, hwnorm])
    have hwreal : w i = ((|M.amp i| : ℝ) : ℂ) := by
      rw [← hwnorm]
      exact (Complex.eq_coe_norm_of_nonneg hwpos)
    calc M.term i t = (u * (starRingEnd ℂ) u) * M.term i t := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hunorm]; simp
      _ = w i * u := by rw [hw]; ring
      _ = ((|M.amp i| : ℝ) : ℂ) * u := by rw [hwreal]

omit [Fintype ι] in
/-- **THEOREM** (a common phase is an alignment). With nonnegative amplitudes, if every phase
`θ_i(t)` equals one angle `θ` modulo `2π`, the modes are aligned at `t`. -/
theorem aligned_of_common_angle {t θ : ℝ} (hamp : ∀ i, 0 ≤ M.amp i)
    (h : ∀ i, ∃ m : ℤ, M.angle i t = θ + m * (2 * Real.pi)) : M.Aligned t := by
  refine ⟨Complex.exp ((θ : ℂ) * Complex.I), Complex.norm_exp_ofReal_mul_I θ, fun i => ?_⟩
  obtain ⟨m, hm⟩ := h i
  rw [term, abs_of_nonneg (hamp i), hm]
  congr 1
  push_cast
  rw [add_mul, Complex.exp_add, mul_assoc, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **THEOREM** (near alignment pays nearly the ceiling). With nonnegative amplitudes, if every
phase is within the angle `δ` of one angle `θ` in the sense `c ≤ cos (θ_i(t) − θ)` with `c ≥ 0`
(for instance `c = cos δ`), the coherent energy is at least `(c Σ a_i)²`. -/
theorem coherent_ge_of_spread {t θ c : ℝ} (hamp : ∀ i, 0 ≤ M.amp i) (hc : 0 ≤ c)
    (h : ∀ i, c ≤ Real.cos (M.angle i t - θ)) :
    (c * ∑ i, M.amp i) ^ 2 ≤ M.coherent t := by
  have hre : (Complex.exp ((-θ : ℝ) * Complex.I) * M.amplitude t).re =
      ∑ i, M.amp i * Real.cos (M.angle i t - θ) := by
    rw [amplitude, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [term, mul_left_comm, ← Complex.exp_add, ← add_mul]
    rw [show ((-θ : ℝ) : ℂ) + (M.angle i t : ℂ) = ((M.angle i t - θ : ℝ) : ℂ) by push_cast; ring]
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hlow : c * ∑ i, M.amp i ≤ ‖M.amplitude t‖ := by
    calc c * ∑ i, M.amp i = ∑ i, M.amp i * c := by rw [Finset.mul_sum]; simp [mul_comm]
      _ ≤ ∑ i, M.amp i * Real.cos (M.angle i t - θ) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hamp i)
      _ = (Complex.exp ((-θ : ℝ) * Complex.I) * M.amplitude t).re := hre.symm
      _ ≤ ‖Complex.exp ((-θ : ℝ) * Complex.I) * M.amplitude t‖ := Complex.re_le_norm _
      _ = ‖M.amplitude t‖ := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact pow_le_pow_left₀ (mul_nonneg hc (Finset.sum_nonneg fun i _ => hamp i)) hlow 2

end Modes

end

end Unification.RegistrationCore.AlignmentThreshold
