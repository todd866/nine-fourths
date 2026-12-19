import Unification.RegistrationHeat.RadiationHorizon
import Unification.TimeLineHull
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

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

/-! ### The long-label mean: the cross terms average out -/

omit [Fintype ι] in
/-- The mean over `[0, T]` of `c · f`. -/
lemma timeAvg_const_mul (c : ℝ) (f : ℝ → ℝ) (T : ℝ) :
    timeAvg (fun t => c * f t) T = c * timeAvg f T := by
  simp only [timeAvg, intervalIntegral.integral_const_mul, smul_eq_mul]
  ring

omit [Fintype ι] in
/-- **THEOREM**. The mean over labels `[0, T]` of `cos (w t + φ)` tends to `cos φ` when `w = 0`
and to `0` otherwise; for `w ≠ 0` it is at most `2 / (|w| T)` in size. -/
theorem tendsto_timeAvg_cos_add (w φ : ℝ) :
    Tendsto (fun T => timeAvg (fun t => Real.cos (w * t + φ)) T) atTop
      (nhds (if w = 0 then Real.cos φ else 0)) := by
  by_cases hw : w = 0
  · simp only [hw, zero_mul, zero_add, ite_true]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    exact (timeAvg_const hT _).symm
  simp only [hw, ite_false]
  have hint : ∀ T : ℝ, ∫ t in (0:ℝ)..T, Real.cos (w * t + φ) =
      (Real.sin (w * T + φ) - Real.sin φ) / w := by
    intro T
    have hd : ∀ x ∈ Set.uIcc (0:ℝ) T,
        HasDerivAt (fun y : ℝ => Real.sin (w * y + φ) / w) (Real.cos (w * x + φ)) x := by
      intro x _
      have h2 := ((((hasDerivAt_id x).const_mul w).add_const φ).sin).div_const w
      refine h2.congr_deriv ?_
      simp only [id, mul_one]
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun t : ℝ => Real.cos (w * t + φ)).intervalIntegrable 0 T)]
    simp [sub_div]
  refine tendsto_timeAvg_zero_of_bound (C := 2 / |w|) ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have h2 : |Real.sin (w * T + φ) - Real.sin φ| ≤ 2 := by
    refine abs_le.mpr ⟨?_, ?_⟩ <;>
      linarith [Real.neg_one_le_sin (w * T + φ), Real.sin_le_one (w * T + φ),
        Real.neg_one_le_sin φ, Real.sin_le_one φ]
  simp only [timeAvg, hint T, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_div,
    abs_of_pos (inv_pos.mpr hT)]
  calc T⁻¹ * (|Real.sin (w * T + φ) - Real.sin φ| / |w|) ≤ T⁻¹ * (2 / |w|) := by gcongr
    _ = 2 / |w| * T⁻¹ := by ring

/-- **THEOREM** (the long-label mean of the coherent energy). The mean of `|Σ a_i e^{iθ_i}|²`
over labels `[0, T]` tends to `Σ_{ω_i = ω_j} a_i a_j cos (φ_i − φ_j)`: only pairs of modes with
equal frequency survive. -/
theorem tendsto_timeAvg_coherent :
    Tendsto (fun T => timeAvg M.coherent T) atTop
      (nhds (∑ i, ∑ j, if M.freq i = M.freq j then
        M.amp i * M.amp j * Real.cos (M.phase i - M.phase j) else 0)) := by
  have hfun : M.coherent = fun t => ∑ i, ∑ j, M.amp i * M.amp j *
      Real.cos ((M.freq i - M.freq j) * t + (M.phase i - M.phase j)) := by
    funext t
    rw [coherent_eq_pairs]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 2
    unfold angle
    ring
  rw [hfun]
  refine tendsto_timeAvg_sum _ _ _ (fun i _ => by fun_prop) fun i _ => ?_
  refine tendsto_timeAvg_sum _ _ _ (fun j _ => by fun_prop) fun j _ => ?_
  have h := (tendsto_timeAvg_cos_add (M.freq i - M.freq j) (M.phase i - M.phase j)).const_mul
    (M.amp i * M.amp j)
  simp only [← timeAvg_const_mul] at h
  convert h using 2
  by_cases hij : M.freq i = M.freq j
  · simp [hij]
  · simp [hij, sub_eq_zero]

/-- **THEOREM** (the incoherent mean). When the frequencies are pairwise distinct, the mean of the
coherent energy over labels `[0, T]` tends to the incoherent total `Σ a_i²`: every cross term
averages out. -/
theorem tendsto_timeAvg_coherent_of_injective (h : Function.Injective M.freq) :
    Tendsto (fun T => timeAvg M.coherent T) atTop (nhds M.incoherent) := by
  have e : (∑ i, ∑ j, if M.freq i = M.freq j then
      M.amp i * M.amp j * Real.cos (M.phase i - M.phase j) else 0) = M.incoherent := by
    rw [incoherent]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [h.eq_iff]
    rw [Finset.sum_ite_eq Finset.univ i]
    simp [sq]
  rw [← e]
  exact M.tendsto_timeAvg_coherent

/-! ### Equal amplitudes: the factor `n` -/

/-- **THEOREM** (the factor `n`). For `n` modes of one amplitude `a`, the ceiling is `n² a²` and
the incoherent total is `n a²`: alignment gives `n` times the incoherent energy. -/
theorem equal_amplitudes {a : ℝ} (h : ∀ i, M.amp i = a) :
    M.ceiling = (Fintype.card ι : ℝ) ^ 2 * a ^ 2 ∧
      M.incoherent = (Fintype.card ι : ℝ) * a ^ 2 ∧
      M.ceiling = (Fintype.card ι : ℝ) * M.incoherent := by
  have hc : M.ceiling = (Fintype.card ι : ℝ) ^ 2 * a ^ 2 := by
    simp only [ceiling, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, sq_abs]
  have hi : M.incoherent = (Fintype.card ι : ℝ) * a ^ 2 := by
    simp only [incoherent, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ⟨hc, hi, by rw [hc, hi]; ring⟩

/-! ### Continuity in the label -/

/-- **DEFINITION**. The speed bound `Σ |a_i| |ω_i|` of the coherent sum. -/
def speed : ℝ := ∑ i, |M.amp i| * |M.freq i|

lemma speed_nonneg : 0 ≤ M.speed :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)

/-- **THEOREM**. The coherent sum moves by at most `speed · |s − t|` between labels `s` and `t`. -/
theorem norm_amplitude_sub_le (s t : ℝ) :
    ‖M.amplitude s - M.amplitude t‖ ≤ M.speed * |s - t| := by
  rw [amplitude, amplitude, ← Finset.sum_sub_distrib, speed, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hsplit : M.term i s - M.term i t = (M.amp i : ℂ) *
      Complex.exp ((M.angle i t : ℂ) * Complex.I) *
      (Complex.exp (Complex.I * ((M.freq i * (s - t) : ℝ) : ℂ)) - 1) := by
    rw [term, term, mul_sub, mul_one, mul_assoc, ← Complex.exp_add]
    congr 3
    push_cast
    unfold angle
    push_cast
    ring
  rw [hsplit, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp_ofReal_mul_I, mul_one, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc ‖Complex.exp (Complex.I * ((M.freq i * (s - t) : ℝ) : ℂ)) - 1‖
      ≤ ‖M.freq i * (s - t)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = |M.freq i| * |s - t| := by rw [Real.norm_eq_abs, abs_mul]

/-- **THEOREM**. If the coherent energy is at least `b ≥ 0` at `t`, it is at least `b / 4` at
every label within `ρ` of `t`, provided `speed · ρ ≤ √b / 2`. -/
theorem coherent_ge_near {b ρ t s : ℝ} (hb : 0 ≤ b) (ht : b ≤ M.coherent t)
    (hs : |s - t| ≤ ρ) (hρ : M.speed * ρ ≤ Real.sqrt b / 2) : b / 4 ≤ M.coherent s := by
  have h1 : Real.sqrt b ≤ ‖M.amplitude t‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (M.amplitude t))]
    exact Real.sqrt_le_sqrt ht
  have h2 : ‖M.amplitude s - M.amplitude t‖ ≤ Real.sqrt b / 2 :=
    (M.norm_amplitude_sub_le s t).trans
      ((mul_le_mul_of_nonneg_left hs M.speed_nonneg).trans hρ)
  have h3 : Real.sqrt b / 2 ≤ ‖M.amplitude s‖ := by
    have := norm_sub_norm_le (M.amplitude t) (M.amplitude s)
    rw [norm_sub_rev] at h2
    linarith
  have h4 := pow_le_pow_left₀ (by positivity) h3 2
  rw [div_pow, Real.sq_sqrt hb] at h4
  unfold coherent
  linarith

end Modes

/-! ## 2. The threshold: a registration is paid for only where the modes line up -/

/-- **DEFINITION**. The record's count is a whole number of bits at every label. -/
def WholeBits (R : RegistrationHeat ℝ) : Prop := ∀ t, ∃ m : ℤ, R.count.count t = m

/-- **NAMED HYPOTHESIS** (`CoherentSupply`: the cut's available energy is the coherent sum).
A record `R`, labelled by the label of the modes `M`, takes the heat of its registrations from the
modes at the cut. Over any stretch no longer than the cut's resolution `τ`, the heat it exports is
at most `κ` times the coherent energy `|Σ a_i e^{iθ_i(t)}|²` at one label `t` of the stretch: the
cut takes the energy present at one label and does not pool energy from different labels within
its resolution. `κ > 0` is the coupling (the fraction of the coherent energy the cut can take).

What is assumed: that the cut reads the modes with weights `a_i` at one label (the in-phase sum,
not a mean over a long window), and that no energy is stored between labels. Over a window much
longer than the dephasing time the mean of the coherent energy is the incoherent total
(`Modes.tendsto_timeAvg_coherent_of_injective`); `LightSubstrate.overlap_tendsto` is that limit
for one arriving pattern against one absorber mode. -/
structure CoherentSupply {ι : Type*} [Fintype ι] (M : Modes ι) (R : RegistrationHeat ℝ) where
  /-- The coupling. -/
  κ : ℝ
  κ_pos : 0 < κ
  /-- The cut's resolution in label. -/
  τ : ℝ
  τ_pos : 0 < τ
  supply : ∀ p q : ℝ, p ≤ q → q - p ≤ τ →
    ∃ t ∈ Set.Icc p q, R.heat q - R.heat p ≤ κ * M.coherent t

namespace CoherentSupply

variable {ι : Type*} [Fintype ι] {M : Modes ι} {R : RegistrationHeat ℝ} (S : CoherentSupply M R)

/-- **DEFINITION**. A label is **payable** when the energy the cut can take there covers one bit:
`k_B T ln 2 ≤ κ |Σ a_i e^{iθ_i(t)}|²`. The alignment set is the superlevel set
`{t | k_B T ln 2 / κ ≤ |Σ a_i e^{iθ_i(t)}|²}`. -/
def Payable (t : ℝ) : Prop := R.bitCost ≤ S.κ * M.coherent t

theorem payable_iff (t : ℝ) : S.Payable t ↔ R.bitCost / S.κ ≤ M.coherent t := by
  rw [Payable, div_le_iff₀ S.κ_pos, mul_comm]

/-- **THEOREM** (a bit needs a payable label). Under `CoherentSupply`, a stretch no longer than
the resolution over which the record registers at least one bit contains a payable label. -/
theorem registration_needs_payable {p q : ℝ} (hpq : p ≤ q) (hτ : q - p ≤ S.τ)
    (h1 : 1 ≤ R.count.elapsed p q) : ∃ t ∈ Set.Icc p q, S.Payable t := by
  obtain ⟨t, ht, hheat⟩ := S.supply p q hpq hτ
  exact ⟨t, ht, RadiationHorizon.one_bit_threshold R hpq hheat h1⟩

/-- **THEOREM** (the window budget). Over a stretch no longer than the resolution the record
registers at most `κ (Σ |a_i|)² / (k_B T ln 2)` bits. -/
theorem window_bits_le {p q : ℝ} (hpq : p ≤ q) (hτ : q - p ≤ S.τ) :
    R.count.elapsed p q ≤ S.κ * M.ceiling / R.bitCost := by
  obtain ⟨t, _, hheat⟩ := S.supply p q hpq hτ
  refine TickAction.bits_le_budget R hpq (hheat.trans ?_)
  exact mul_le_mul_of_nonneg_left (M.coherent_mem_Icc t).2 S.κ_pos.le

/-- **THEOREM** (above the incoherent price, payable means partly aligned). If the bit costs more
than the cut can take from the incoherent total, `κ Σ a_i² < k_B T ln 2`, then at every payable
label the coherent energy exceeds the incoherent total and the cross terms
`Σ_{i≠j} a_i a_j cos (θ_i − θ_j)` are positive. -/
theorem payable_coherence (hb : S.κ * M.incoherent < R.bitCost) {t : ℝ} (ht : S.Payable t) :
    M.incoherent < M.coherent t ∧ 0 < M.cross t := by
  have h1 : M.incoherent < M.coherent t := by
    have := hb.trans_le ht
    exact lt_of_mul_lt_mul_left this S.κ_pos.le
  refine ⟨h1, ?_⟩
  have := M.coherent_eq_incoherent_add_cross t
  linarith

/-- **DEFINITION**. The order parameter `|Σ a_i e^{iθ_i}| / Σ |a_i|` in `[0, 1]`. -/
def _root_.Unification.RegistrationCore.AlignmentThreshold.Modes.order (M : Modes ι) (t : ℝ) : ℝ :=
  ‖M.amplitude t‖ / ∑ i, |M.amp i|

/-- **THEOREM** (the tolerance). With `Σ |a_i| > 0`, a label is payable exactly when the order
parameter is at least `r₀ = √(k_B T ln 2 / κ) / Σ |a_i|`. When `κ Σ a_i² < k_B T ln 2`, the
tolerance `r₀` exceeds `√(Σ a_i²) / Σ |a_i|` (which is `1/√n` for `n` equal amplitudes). -/
theorem payable_iff_order (hpos : 0 < ∑ i, |M.amp i|) (t : ℝ) :
    S.Payable t ↔ Real.sqrt (R.bitCost / S.κ) / (∑ i, |M.amp i|) ≤ M.order t := by
  rw [S.payable_iff, Modes.order, div_le_div_iff_of_pos_right hpos, Modes.coherent,
    Real.sqrt_le_iff]
  exact ⟨fun h => ⟨norm_nonneg _, h⟩, fun h => h.2⟩

end CoherentSupply

end

end Unification.RegistrationCore.AlignmentThreshold
