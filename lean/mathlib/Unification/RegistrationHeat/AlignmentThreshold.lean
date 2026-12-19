import Unification.RegistrationHeat.RadiationHorizon
import Unification.TimeLineHull
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Alignment is when energy enters the record

Premise 20 of `docs/ONTOLOGY.md`: waves in an infinite-dimensional space have to line up if they
are to create any structure, and when they line up there can be enough energy for a transfer into
the spacetime record, enough to erase a bit. This module says what the energy at a cut is, when it
covers the price of one registration, and what that fixes about the count. The label `t` along
the reversible history is a parameter, not a time; time is the count the record keeps.

**§1. The energy at a cut from many modes** (`Modes`: amplitudes `a_i`, frequencies `ω_i`, phase
offsets `φ_i`, phase `θ_i(t) = ω_i t + φ_i`). The coherent sum is `Z(t) = Σ a_i e^{iθ_i(t)}`, the
coherent energy `|Z(t)|²`, the incoherent total `Σ a_i²`, the ceiling `(Σ |a_i|)²`.
* `coherent_mem_Icc` (THEOREM): `|Z(t)|² ∈ [0, (Σ |a_i|)²]`.
* `coherent_eq_pairs`, `coherent_eq_incoherent_add_cross` (THEOREMS):
  `|Z|² = Σ_i Σ_j a_i a_j cos (θ_i − θ_j) = Σ a_i² + Σ_{i≠j} a_i a_j cos (θ_i − θ_j)`.
* `coherent_eq_ceiling_iff` (THEOREM): `|Z(t)|² = (Σ |a_i|)²` exactly when the modes are aligned at
  `t` (`Aligned`: every `a_i e^{iθ_i(t)}` is `|a_i| u` for one unit `u`). `aligned_of_common_angle`:
  a common phase modulo `2π` (nonnegative amplitudes) is an alignment.
  `coherent_ge_of_spread`: if `c ≤ cos (θ_i − θ)` for all `i`, `c ≥ 0`, then `|Z|² ≥ (c Σ a_i)²`.
* `tendsto_timeAvg_coherent` (THEOREM): the mean of `|Z|²` over labels `[0, T]` tends to
  `Σ_{ω_i = ω_j} a_i a_j cos (φ_i − φ_j)`. `tendsto_timeAvg_coherent_of_injective`: with pairwise
  distinct frequencies it tends to the incoherent total `Σ a_i²`; the cross terms average out.
  The mean of each `cos (θ_i − θ_j)` with `ω_i ≠ ω_j` is at most `2 / (|ω_i − ω_j| T)` in size
  (`abs_timeAvg_cos_add_le`).
* `equal_amplitudes` (THEOREM): for `n` modes of amplitude `a`, ceiling `n² a²`, incoherent `n a²`,
  ratio `n`.
* `norm_amplitude_sub_le`, `coherent_ge_near` (THEOREMS): `|Z(s) − Z(t)| ≤ (Σ |a_i| |ω_i|) |s − t|`,
  so a label with `|Z|² ≥ b` is surrounded by an interval with `|Z|² ≥ b / 4`.

**§2. The threshold.** `RegistrationHeat` (`Law.lean`) prices a bit at `k_B T ln 2`
(`RadiationHorizon.one_bit_threshold`, `TickAction.bits_le_budget`).
* NAMED HYPOTHESIS `CoherentSupply M R`: over any stretch no longer than the cut's resolution `τ`,
  the heat the record exports is at most `κ |Z(t)|²` at one label `t` of the stretch. Assumed: the
  cut takes the in-phase sum at one label and pools nothing across labels within `τ`. Over long
  windows the cut would get only the mean, which is the incoherent total (§1); `LightSubstrate`'s
  resonance overlap is that long-window limit for one pattern against one absorber mode.
* `WholeBits R` (a property used as a hypothesis where stated): the count is a whole number of
  bits at every label.
* `Payable t`: `k_B T ln 2 ≤ κ |Z(t)|²`. The alignment set is this superlevel set of `|Z|²`.
* `registration_needs_payable` (THEOREM): a stretch of length `≤ τ` that registers a bit contains
  a payable label. `window_bits_le`: it registers at most `κ (Σ |a_i|)² / (k_B T ln 2)` bits.
* `payable_coherence` (THEOREM): if `κ Σ a_i² < k_B T ln 2 ≤ κ (Σ |a_i|)²`, every payable label has
  `|Z|² > Σ a_i²` and positive cross terms. `payable_iff_order`: payable exactly when the order
  parameter `|Z| / Σ |a_i|` is at least `√(k_B T ln 2 / κ) / Σ |a_i|`; `tolerance_gt`: that
  tolerance then exceeds `√(Σ a_i²) / Σ |a_i|` (`1/√n` for equal amplitudes). `payable_of_aligned`, `payable_of_spread`:
  alignment, or phases within the spread `c`, pay when the ceiling (or `(c Σ a_i)²`) covers a bit.
* `elapsed_eq_zero_of_not_payable`, `count_le_alignedWindows`, `no_alignment_no_record`,
  `tick_needs_alignment` (THEOREMS, with `WholeBits`): windows of length `τ` without a payable label
  register nothing; the count over `N` windows is at most the budget per window times the number
  of windows that meet the alignment set; a stretch with no payable label registers nothing.
* `hot_bath_no_record` (THEOREM): if `κ (Σ |a_i|)² < k_B T ln 2` the record never registers, even
  at exact alignment.
* `alignedWindows_le_measure`, `rate_le_alignDensity` (THEOREMS): for `0 < ρ ≤ τ / 2` with
  `(Σ |a_i| |ω_i|) ρ ≤ √(k_B T ln 2 / κ) / 2`, the bits per unit label over `[0, N τ]` are at most
  `κ (Σ |a_i|)² / (k_B T ln 2 · ρ)` times the density of `{t | k_B T ln 2 / (4κ) ≤ |Z(t)|²}` on
  `[0, N τ]`: the count's rate is at most the alignment density times the budget.

**§3. Alignment recurs.** `simultaneous_return` (THEOREM; the pigeonhole argument of Dirichlet,
COMPARISON: Kronecker's theorem and Poincaré recurrence): for any finite family, step `s` and
`K ≥ 1`, some `m ∈ [1, K^n]` turns every phase by whole turns up to `2π / K` over `m s`.
`amplitude_return`, `amplitude_recurs`: `Z` returns within any `ε` of its value at any label,
after every label. `payable_recurs`, `payable_recurs_of_aligned`: if some label pays strictly
more than a bit (for instance an aligned label when `k_B T ln 2 < κ (Σ |a_i|)²`), payable labels
occur after every label. The count can advance after every label; whether it does is the record's.

**§4. The converse.** `alignment_does_not_force` (THEOREM): the record that never registers
satisfies `CoherentSupply` with whole bits for every family. `alignment_permits_registration`
(THEOREM): at any payable label `t₀` the record `oneBit` registering one bit at `t₀`, paid at the
floor, satisfies `CoherentSupply` with whole bits. Alignment is necessary for a registration
(§2), not sufficient; with the bath too hot it is not even possible (`hot_bath_no_record`).

**NOT SHOWN.** That a physical cut reading the substrate satisfies `CoherentSupply`, or the values
of `κ` and `τ` from the oscillators; that a bit counted here is a merge of a `FiniteCut`'s memory
(`RegistrationCore.tick_iff_collapse`): the two models share no type, and the link is stated in
the documentation only; any statement about infinitely many modes (see `AlignmentDensity` and
`Folds`).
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
lemma integral_cos_add {w : ℝ} (hw : w ≠ 0) (φ T : ℝ) :
    ∫ t in (0:ℝ)..T, Real.cos (w * t + φ) = (Real.sin (w * T + φ) - Real.sin φ) / w := by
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

omit [Fintype ι] in
/-- **THEOREM** (a cross term's mean is small). For `w ≠ 0` and `T > 0`, the mean over labels
`[0, T]` of `cos (w t + φ)` is at most `2 / (|w| T)` in size. -/
theorem abs_timeAvg_cos_add_le {w : ℝ} (hw : w ≠ 0) (φ : ℝ) {T : ℝ} (hT : 0 < T) :
    |timeAvg (fun t => Real.cos (w * t + φ)) T| ≤ 2 / |w| * T⁻¹ := by
  have h2 : |Real.sin (w * T + φ) - Real.sin φ| ≤ 2 := by
    refine abs_le.mpr ⟨?_, ?_⟩ <;>
      linarith [Real.neg_one_le_sin (w * T + φ), Real.sin_le_one (w * T + φ),
        Real.neg_one_le_sin φ, Real.sin_le_one φ]
  simp only [timeAvg, integral_cos_add hw φ T, smul_eq_mul, abs_mul, abs_div,
    abs_of_pos (inv_pos.mpr hT)]
  calc T⁻¹ * (|Real.sin (w * T + φ) - Real.sin φ| / |w|) ≤ T⁻¹ * (2 / |w|) := by gcongr
    _ = 2 / |w| * T⁻¹ := by ring

omit [Fintype ι] in
/-- **THEOREM**. The mean over labels `[0, T]` of `cos (w t + φ)` tends to `cos φ` when `w = 0`
and to `0` otherwise (at the rate of `abs_timeAvg_cos_add_le`). -/
theorem tendsto_timeAvg_cos_add (w φ : ℝ) :
    Tendsto (fun T => timeAvg (fun t => Real.cos (w * t + φ)) T) atTop
      (nhds (if w = 0 then Real.cos φ else 0)) := by
  by_cases hw : w = 0
  · simp only [hw, zero_mul, zero_add, ite_true]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    exact (timeAvg_const hT _).symm
  simp only [hw, ite_false]
  refine tendsto_timeAvg_zero_of_bound (C := 2 / |w|) ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [Real.norm_eq_abs]
  exact abs_timeAvg_cos_add_le hw φ hT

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

lemma ceiling_nonneg : 0 ≤ M.ceiling := sq_nonneg _

/-- **DEFINITION**. The fraction of labels in `[0, T]` at which the coherent energy is at least
`r`: the density of the alignment set `{t | r ≤ |Σ a_i e^{iθ_i(t)}|²}` up to `T`. -/
def alignDensity (r T : ℝ) : ℝ :=
  volume.real {t : ℝ | t ∈ Set.Icc 0 T ∧ r ≤ M.coherent t} / T

omit [Fintype ι] in
lemma term_sub (i : ι) (s t : ℝ) : M.term i s - M.term i t = (M.amp i : ℂ) *
    Complex.exp ((M.angle i t : ℂ) * Complex.I) *
    (Complex.exp (Complex.I * ((M.freq i * (s - t) : ℝ) : ℂ)) - 1) := by
  rw [term, term, mul_sub, mul_one, mul_assoc, ← Complex.exp_add]
  congr 3
  push_cast
  unfold angle
  push_cast
  ring

end Modes

/-! ## 3. Alignment recurs -/

/-- **THEOREM** (simultaneous return; Dirichlet's pigeonhole argument, COMPARISON: Kronecker,
Poincaré recurrence). For finitely many frequencies `ω_i`, any step `s` and any `K ≥ 1`, some
multiple `m s` with `1 ≤ m ≤ K^n` (`n` the number of modes) turns every phase by a whole number of
turns up to `2π / K`. -/
theorem simultaneous_return {ι : Type*} [Fintype ι] (ω : ι → ℝ) (s : ℝ) {K : ℕ} (hK : 0 < K) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ K ^ Fintype.card ι ∧
      ∀ i, ∃ z : ℤ, |ω i * (m * s) - z * (2 * Real.pi)| ≤ 2 * Real.pi / K := by
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  set x : ℕ → ι → ℝ := fun m i => ω i * (m * s) / (2 * Real.pi) with hx
  have hbox : ∀ m i, ⌊(K : ℝ) * Int.fract (x m i)⌋₊ < K := fun m i =>
    (Nat.floor_lt (mul_nonneg hKr.le (Int.fract_nonneg _))).mpr
      (mul_lt_of_lt_one_right hKr (Int.fract_lt_one _))
  let box : ℕ → (ι → Fin K) := fun m i => ⟨⌊(K : ℝ) * Int.fract (x m i)⌋₊, hbox m i⟩
  have key : ∀ a b : ℕ, a < b → b ≤ K ^ Fintype.card ι → box a = box b →
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ K ^ Fintype.card ι ∧
        ∀ i, ∃ z : ℤ, |ω i * (m * s) - z * (2 * Real.pi)| ≤ 2 * Real.pi / K := by
    intro a b hab hb heq
    refine ⟨b - a, by omega, by omega, fun i => ?_⟩
    have hfl : ⌊(K : ℝ) * Int.fract (x a i)⌋₊ = ⌊(K : ℝ) * Int.fract (x b i)⌋₊ :=
      congrArg Fin.val (congrFun heq i)
    have hd : |(K : ℝ) * Int.fract (x b i) - (K : ℝ) * Int.fract (x a i)| < 1 := by
      have h1 := Nat.floor_le (mul_nonneg hKr.le (Int.fract_nonneg (x a i)))
      have h2 := Nat.lt_floor_add_one ((K : ℝ) * Int.fract (x a i))
      have h3 := Nat.floor_le (mul_nonneg hKr.le (Int.fract_nonneg (x b i)))
      have h4 := Nat.lt_floor_add_one ((K : ℝ) * Int.fract (x b i))
      rw [hfl] at h1 h2
      rw [abs_lt]; constructor <;> linarith
    have hfr : |Int.fract (x b i) - Int.fract (x a i)| < 1 / K := by
      rw [← mul_sub, abs_mul, abs_of_pos hKr] at hd
      rw [lt_div_iff₀ hKr]; linarith
    refine ⟨⌊x b i⌋ - ⌊x a i⌋, ?_⟩
    have hsplit : ω i * (((b - a : ℕ) : ℝ) * s) - ((⌊x b i⌋ - ⌊x a i⌋ : ℤ) : ℝ) * (2 * Real.pi) =
        (Int.fract (x b i) - Int.fract (x a i)) * (2 * Real.pi) := by
      have e1 := Int.floor_add_fract (x b i)
      have e2 := Int.floor_add_fract (x a i)
      have hxb : x b i * (2 * Real.pi) = ω i * (b * s) := by
        rw [hx]; field_simp
      have hxa : x a i * (2 * Real.pi) = ω i * (a * s) := by
        rw [hx]; field_simp
      rw [Nat.cast_sub hab.le]
      push_cast
      have : ω i * ((b - a) * s) = x b i * (2 * Real.pi) - x a i * (2 * Real.pi) := by
        rw [hxb, hxa]; ring
      rw [this]
      linear_combination (-(2 * Real.pi)) * e1 + (2 * Real.pi) * e2
    rw [hsplit, abs_mul, abs_of_pos hpi]
    calc |Int.fract (x b i) - Int.fract (x a i)| * (2 * Real.pi) ≤ 1 / K * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_right hfr.le hpi.le
      _ = 2 * Real.pi / K := by ring
  have hcard : (Finset.univ : Finset (ι → Fin K)).card <
      (Finset.range (K ^ Fintype.card ι + 1)).card := by
    simp [Finset.card_univ, Fintype.card_fin]
  obtain ⟨a, ha, b, hb, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := box) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  have ha' : a ≤ K ^ Fintype.card ι := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hb' : b ≤ K ^ Fintype.card ι := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  rcases lt_or_gt_of_ne hne with h | h
  · exact key a b h hb' heq
  · exact key b a h ha' heq.symm

namespace Modes

variable {ι : Type*} [Fintype ι] (M : Modes ι)

/-- **THEOREM** (the coherent sum returns). For any label `t₀`, step `s` and `K ≥ 1`, some
`m ∈ [1, K^n]` brings the coherent sum at `t₀ + m s` within `(2π / K) Σ |a_i|` of its value at
`t₀`. -/
theorem amplitude_return (t₀ s : ℝ) {K : ℕ} (hK : 0 < K) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ K ^ Fintype.card ι ∧
      ‖M.amplitude (t₀ + m * s) - M.amplitude t₀‖ ≤ 2 * Real.pi / K * ∑ i, |M.amp i| := by
  obtain ⟨m, hm1, hmK, hz⟩ := simultaneous_return M.freq s hK
  refine ⟨m, hm1, hmK, ?_⟩
  rw [amplitude, amplitude, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [M.term_sub, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp_ofReal_mul_I, mul_one, add_sub_cancel_left, mul_comm (2 * Real.pi / K)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  obtain ⟨z, hzi⟩ := hz i
  have hper : Complex.exp (Complex.I * ((M.freq i * (m * s) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((M.freq i * (m * s) - z * (2 * Real.pi) : ℝ) : ℂ)) := by
    push_cast
    rw [mul_sub, Complex.exp_sub]
    have : Complex.I * ((z : ℂ) * (2 * (Real.pi : ℂ))) = (z : ℂ) * (2 * Real.pi * Complex.I) := by
      ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I, div_one]
  rw [hper]
  calc ‖Complex.exp (Complex.I * ((M.freq i * (m * s) - z * (2 * Real.pi) : ℝ) : ℂ)) - 1‖
      ≤ ‖M.freq i * (m * s) - z * (2 * Real.pi)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ ≤ 2 * Real.pi / K := by rw [Real.norm_eq_abs]; exact hzi

/-- **THEOREM** (near return after every label). For every label `t₀`, tolerance `ε > 0` and
label `a`, there is a label `t ≥ a` at which the coherent sum is within `ε` of its value at `t₀`. -/
theorem amplitude_recurs (t₀ : ℝ) {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    ∃ t, a ≤ t ∧ ‖M.amplitude t - M.amplitude t₀‖ ≤ ε := by
  set A := ∑ i, |M.amp i|
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set K : ℕ := ⌈2 * Real.pi * A / ε⌉₊ + 1
  have hK : 0 < K := Nat.succ_pos _
  set s : ℝ := max (a - t₀) 0 + 1
  have hs : 1 ≤ s := by simp only [s]; linarith [le_max_right (a - t₀) 0]
  obtain ⟨m, hm1, _, hbound⟩ := M.amplitude_return t₀ s hK
  refine ⟨t₀ + m * s, ?_, hbound.trans ?_⟩
  · have hm : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have : s ≤ m * s := le_mul_of_one_le_left (by linarith) hm
    linarith [le_max_left (a - t₀) 0]
  · have hKr : (0 : ℝ) < K := by exact_mod_cast hK
    have hK2 : 2 * Real.pi * A / ε ≤ K := by
      have := Nat.le_ceil (2 * Real.pi * A / ε)
      simp only [K]; push_cast; linarith
    rw [div_le_iff₀ hε] at hK2
    rw [div_mul_eq_mul_div, div_le_iff₀ hKr]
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
longer than the label span over which the modes dephase, the mean of the coherent energy is the
incoherent total (`Modes.tendsto_timeAvg_coherent_of_injective`). Reading: `LightSubstrate.overlap_tendsto` is the
same long-window limit for one arriving pattern against one absorber mode. -/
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
parameter is at least `r₀ = √(k_B T ln 2 / κ) / Σ |a_i|` (see `tolerance_gt` for how `r₀`
compares with the incoherent level). -/
theorem payable_iff_order (hpos : 0 < ∑ i, |M.amp i|) (t : ℝ) :
    S.Payable t ↔ Real.sqrt (R.bitCost / S.κ) / (∑ i, |M.amp i|) ≤ M.order t := by
  rw [S.payable_iff, Modes.order, div_le_div_iff_of_pos_right hpos, Modes.coherent,
    Real.sqrt_le_iff]
  exact ⟨fun h => ⟨norm_nonneg _, h⟩, fun h => h.2⟩

/-- **THEOREM** (the tolerance is above the incoherent level). If `κ Σ a_i² < k_B T ln 2` and
`Σ |a_i| > 0`, the order parameter needed to pay, `√(k_B T ln 2 / κ) / Σ |a_i|`, exceeds
`√(Σ a_i²) / Σ |a_i|`, the root-mean-square order parameter over long label windows when the
frequencies are distinct (`Modes.tendsto_timeAvg_coherent_of_injective`). -/
theorem tolerance_gt (hb : S.κ * M.incoherent < R.bitCost) (hpos : 0 < ∑ i, |M.amp i|) :
    Real.sqrt M.incoherent / (∑ i, |M.amp i|) <
      Real.sqrt (R.bitCost / S.κ) / (∑ i, |M.amp i|) := by
  refine div_lt_div_of_pos_right ?_ hpos
  refine Real.sqrt_lt_sqrt M.incoherent_nonneg ?_
  rw [lt_div_iff₀ S.κ_pos, mul_comm]
  exact hb

/-- **THEOREM** (alignment pays). If the ceiling covers a bit, `k_B T ln 2 ≤ κ (Σ |a_i|)²`, every
aligned label is payable. -/
theorem payable_of_aligned (hb : R.bitCost ≤ S.κ * M.ceiling) {t : ℝ} (h : M.Aligned t) :
    S.Payable t := by
  rw [Payable, M.coherent_of_aligned h]; exact hb

/-- **THEOREM** (near alignment pays). With nonnegative amplitudes, if every phase satisfies
`c ≤ cos (θ_i(t) − θ)` with `c ≥ 0` and `k_B T ln 2 ≤ κ (c Σ a_i)²`, the label is payable. -/
theorem payable_of_spread {t θ c : ℝ} (hamp : ∀ i, 0 ≤ M.amp i) (hc : 0 ≤ c)
    (h : ∀ i, c ≤ Real.cos (M.angle i t - θ)) (hb : R.bitCost ≤ S.κ * (c * ∑ i, M.amp i) ^ 2) :
    S.Payable t :=
  hb.trans (mul_le_mul_of_nonneg_left (M.coherent_ge_of_spread hamp hc h) S.κ_pos.le)

omit S in
lemma elapsed_int (hW : WholeBits R) (p q : ℝ) : ∃ m : ℤ, R.count.elapsed p q = m := by
  obtain ⟨a, ha⟩ := hW p
  obtain ⟨b, hb⟩ := hW q
  exact ⟨b - a, by rw [TickCount.elapsed, ha, hb]; push_cast; ring⟩

/-- **THEOREM** (no payable label, no tick). With whole bits, a stretch no longer than the
resolution with no payable label registers nothing. -/
theorem elapsed_eq_zero_of_not_payable (hW : WholeBits R) {p q : ℝ} (hpq : p ≤ q)
    (hτ : q - p ≤ S.τ) (hno : ∀ t ∈ Set.Icc p q, ¬ S.Payable t) : R.count.elapsed p q = 0 := by
  obtain ⟨m, hm⟩ := elapsed_int hW p q
  have h0 : (0 : ℝ) ≤ m := hm ▸ R.count.elapsed_nonneg hpq
  have h1 : (m : ℝ) < 1 := by
    by_contra h
    push Not at h
    obtain ⟨t, ht, hp⟩ := S.registration_needs_payable hpq hτ (by rw [hm]; exact h)
    exact hno t ht hp
  have h0' : (0 : ℤ) ≤ m := by exact_mod_cast h0
  have h1' : m < 1 := by exact_mod_cast h1
  have : m = 0 := by omega
  rw [hm, this, Int.cast_zero]

/-- The count over `N` consecutive windows of length `τ` is the sum of the window counts. -/
lemma elapsed_windows (p : ℝ) (N : ℕ) :
    R.count.elapsed p (p + N * S.τ) =
      ∑ j ∈ Finset.range N, R.count.elapsed (p + j * S.τ) (p + (j + 1) * S.τ) := by
  induction N with
  | zero => simp [TickCount.elapsed]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, R.count.elapsed_add]
    push_cast
    rfl

lemma window_le (j : ℕ) (p : ℝ) : p + j * S.τ ≤ p + (j + 1) * S.τ := by
  nlinarith [S.τ_pos]

lemma window_len (j : ℕ) (p : ℝ) : (p + (j + 1) * S.τ) - (p + j * S.τ) ≤ S.τ := by
  ring_nf; rfl

/-- **DEFINITION**. Window `j` after `p`, the labels `[p + j τ, p + (j + 1) τ]`, contains a payable
label. -/
def AlignedWindow (p : ℝ) (j : ℕ) : Prop :=
  ∃ t ∈ Set.Icc (p + j * S.τ) (p + (j + 1) * S.τ), S.Payable t

/-- **THEOREM** (bits only from aligned windows). With whole bits, over `N` windows the record
registers at most `κ (Σ |a_i|)² / (k_B T ln 2)` bits per window that contains a payable label,
and none in the others. -/
theorem count_le_alignedWindows (hW : WholeBits R) (p : ℝ) (N : ℕ) :
    R.count.elapsed p (p + N * S.τ) ≤
      S.κ * M.ceiling / R.bitCost * ((Finset.range N).filter (S.AlignedWindow p)).card := by
  rw [S.elapsed_windows, ← Finset.sum_filter_add_sum_filter_not _ (S.AlignedWindow p)]
  have h0 : ∑ j ∈ (Finset.range N).filter (fun j => ¬ S.AlignedWindow p j),
      R.count.elapsed (p + j * S.τ) (p + (j + 1) * S.τ) = 0 :=
    Finset.sum_eq_zero fun j hj => S.elapsed_eq_zero_of_not_payable hW (S.window_le j p)
      (S.window_len j p) fun t ht hp => (Finset.mem_filter.mp hj).2 ⟨t, ht, hp⟩
  rw [h0, add_zero]
  calc _ ≤ ∑ j ∈ (Finset.range N).filter (S.AlignedWindow p), S.κ * M.ceiling / R.bitCost :=
        Finset.sum_le_sum fun j _ => S.window_bits_le (S.window_le j p) (S.window_len j p)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **THEOREM** (no alignment, no record). With whole bits, if no label of `[p, p + N τ]` is
payable, the record registers nothing over it. -/
theorem no_alignment_no_record (hW : WholeBits R) (p : ℝ) (N : ℕ)
    (hno : ∀ t ∈ Set.Icc p (p + N * S.τ), ¬ S.Payable t) :
    R.count.elapsed p (p + N * S.τ) = 0 := by
  have hc := S.count_le_alignedWindows hW p N
  have hempty : (Finset.range N).filter (S.AlignedWindow p) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun j hj => ?_
    rintro ⟨t, ⟨ht1, ht2⟩, hp⟩
    have hjN : (j : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.mp hj
    refine hno t ⟨?_, ?_⟩ hp
    · nlinarith [S.τ_pos, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    · nlinarith [S.τ_pos]
  rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero] at hc
  exact le_antisymm hc (R.count.elapsed_nonneg (by nlinarith [S.τ_pos, (Nat.cast_nonneg N : (0:ℝ) ≤ N)]))

/-- **THEOREM** (a tick lies at an alignment). With whole bits, if the record registers anything
over `[p, p + N τ]`, some label of it is payable. -/
theorem tick_needs_alignment (hW : WholeBits R) (p : ℝ) (N : ℕ)
    (h : 0 < R.count.elapsed p (p + N * S.τ)) :
    ∃ t ∈ Set.Icc p (p + N * S.τ), S.Payable t := by
  by_contra hno
  push Not at hno
  rw [S.no_alignment_no_record hW p N hno] at h
  exact lt_irrefl _ h

/-- **THEOREM** (a hot bath registers nothing, even at alignment). With whole bits, if the bit
costs more than the cut can take at full alignment, `κ (Σ |a_i|)² < k_B T ln 2`, the record never
registers. -/
theorem hot_bath_no_record (hW : WholeBits R) (hhot : S.κ * M.ceiling < R.bitCost) {p q : ℝ}
    (hpq : p ≤ q) : R.count.elapsed p q = 0 := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((q - p) / S.τ)
  have hq : q ≤ p + N * S.τ := by
    rw [div_le_iff₀ S.τ_pos] at hN; linarith
  have h0 := S.no_alignment_no_record hW p N fun t _ hp => by
    have := hp.trans (mul_le_mul_of_nonneg_left (M.coherent_mem_Icc t).2 S.κ_pos.le)
    linarith
  have hmono : R.count.elapsed p q ≤ R.count.elapsed p (p + N * S.τ) := by
    unfold TickCount.elapsed; linarith [R.count.mono hq]
  exact le_antisymm (h0 ▸ hmono) (R.count.elapsed_nonneg hpq)

/-- **THEOREM** (windows that meet the alignment set occupy labels of high coherent energy).
For `0 < ρ ≤ τ / 2` with `speed · ρ ≤ √(k_B T ln 2 / κ) / 2`, each window that contains a payable
label contains an interval of length `ρ` on which the coherent energy is at least
`k_B T ln 2 / (4 κ)`; so the number of such windows among the first `N`, times `ρ`, is at most the
measure of `{t ∈ [p, p + N τ) | k_B T ln 2 / (4 κ) ≤ |Σ a_i e^{iθ_i(t)}|²}`. -/
theorem alignedWindows_le_measure (p : ℝ) (N : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (hρτ : ρ ≤ S.τ / 2)
    (hρs : M.speed * ρ ≤ Real.sqrt (R.bitCost / S.κ) / 2) :
    ((Finset.range N).filter (S.AlignedWindow p)).card * ρ ≤
      volume.real {t : ℝ | t ∈ Set.Ico p (p + N * S.τ) ∧
        R.bitCost / S.κ / 4 ≤ M.coherent t} := by
  set b := R.bitCost / S.κ with hbdef
  have hb : 0 ≤ b := div_nonneg R.bitCost_pos.le S.κ_pos.le
  set G : Set ℝ := {t : ℝ | b / 4 ≤ M.coherent t} with hGdef
  have hG : MeasurableSet G := measurableSet_le measurable_const M.continuous_coherent.measurable
  set W : ℕ → Set ℝ := fun j => Set.Ico (p + j * S.τ) (p + (j + 1) * S.τ) with hW
  set J := (Finset.range N).filter (S.AlignedWindow p) with hJ
  have hlow : ∀ j ∈ J, ENNReal.ofReal ρ ≤ volume (G ∩ W j) := by
    intro j hj
    obtain ⟨t, ⟨ht1, ht2⟩, hpay⟩ := (Finset.mem_filter.mp hj).2
    have hbt : b ≤ M.coherent t := (S.payable_iff t).mp hpay
    have hnear : ∀ s, |s - t| ≤ ρ → s ∈ G := fun s hs => M.coherent_ge_near hb hbt hs hρs
    have hτ := S.τ_pos
    by_cases hcase : t + ρ ≤ p + (j + 1) * S.τ
    · have hsub : Set.Ioo t (t + ρ) ⊆ G ∩ W j := fun s hs =>
        ⟨hnear s (by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]),
          ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
      calc ENNReal.ofReal ρ = volume (Set.Ioo t (t + ρ)) := by
            rw [Real.volume_Ioo, add_sub_cancel_left]
        _ ≤ _ := measure_mono hsub
    · push Not at hcase
      have hsub : Set.Ioo (t - ρ) t ⊆ G ∩ W j := fun s hs =>
        ⟨hnear s (by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]),
          ⟨by nlinarith [hs.1], by linarith [hs.2]⟩⟩
      calc ENNReal.ofReal ρ = volume (Set.Ioo (t - ρ) t) := by
            rw [Real.volume_Ioo, sub_sub_cancel]
        _ ≤ _ := measure_mono hsub
  have hdisj : (J : Set ℕ).PairwiseDisjoint (fun j => G ∩ W j) := by
    intro j _ k _ hjk
    refine Disjoint.mono Set.inter_subset_right Set.inter_subset_right ?_
    simp only [hW]
    rw [Set.Ico_disjoint_Ico]
    have hτ := S.τ_pos
    rcases lt_or_gt_of_ne hjk with h | h
    · have h' : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
      have h1 : p + (j + 1) * S.τ ≤ p + k * S.τ := by nlinarith
      exact (min_le_left _ _).trans (h1.trans (le_max_right _ _))
    · have h' : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
      have h1 : p + (k + 1) * S.τ ≤ p + j * S.τ := by nlinarith
      exact (min_le_right _ _).trans (h1.trans (le_max_left _ _))
  have hunion : volume (⋃ j ∈ J, G ∩ W j) = ∑ j ∈ J, volume (G ∩ W j) :=
    measure_biUnion_finset hdisj fun j _ => hG.inter measurableSet_Ico
  have hsubU : (⋃ j ∈ J, G ∩ W j) ⊆
      {t : ℝ | t ∈ Set.Ico p (p + N * S.τ) ∧ b / 4 ≤ M.coherent t} := by
    intro s hs
    simp only [Set.mem_iUnion] at hs
    obtain ⟨j, hj, hsG, hs1, hs2⟩ := hs
    have hjN : (j : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hτ := S.τ_pos
    refine ⟨⟨?_, ?_⟩, hsG⟩
    · nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    · nlinarith
  have hfin : volume {t : ℝ | t ∈ Set.Ico p (p + N * S.τ) ∧ b / 4 ≤ M.coherent t} ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
      (measure_mono fun t ht => ht.1)
  have hsum : ENNReal.ofReal (J.card * ρ) ≤
      volume {t : ℝ | t ∈ Set.Ico p (p + N * S.τ) ∧ b / 4 ≤ M.coherent t} := by
    calc ENNReal.ofReal (J.card * ρ) = ∑ _j ∈ J, ENNReal.ofReal ρ := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ ∑ j ∈ J, volume (G ∩ W j) := Finset.sum_le_sum hlow
      _ = volume (⋃ j ∈ J, G ∩ W j) := hunion.symm
      _ ≤ _ := measure_mono hsubU
  rw [measureReal_def]
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hsum

/-- **THEOREM** (the count's rate is at most the alignment density times the budget). With whole
bits and `ρ` as in `alignedWindows_le_measure`, over `N ≥ 1` windows from label `0` the bits per
unit label are at most `κ (Σ |a_i|)² / (k_B T ln 2 · ρ)` times the density of the alignment set
`{t | k_B T ln 2 / (4 κ) ≤ |Σ a_i e^{iθ_i(t)}|²}` on `[0, N τ]`. -/
theorem rate_le_alignDensity (hW : WholeBits R) {N : ℕ} (hN : 0 < N) {ρ : ℝ} (hρ : 0 < ρ)
    (hρτ : ρ ≤ S.τ / 2) (hρs : M.speed * ρ ≤ Real.sqrt (R.bitCost / S.κ) / 2) :
    R.count.elapsed 0 (N * S.τ) / (N * S.τ) ≤
      S.κ * M.ceiling / R.bitCost / ρ * M.alignDensity (R.bitCost / S.κ / 4) (N * S.τ) := by
  have h1 := S.count_le_alignedWindows hW 0 N
  have h2 := S.alignedWindows_le_measure 0 N hρ hρτ hρs
  simp only [zero_add] at h1 h2
  have hB : 0 ≤ S.κ * M.ceiling / R.bitCost :=
    div_nonneg (mul_nonneg S.κ_pos.le M.ceiling_nonneg) R.bitCost_pos.le
  have hT : 0 < (N : ℝ) * S.τ := mul_pos (by exact_mod_cast hN) S.τ_pos
  have h3 : volume.real {t : ℝ | t ∈ Set.Ico 0 (N * S.τ) ∧ R.bitCost / S.κ / 4 ≤ M.coherent t} ≤
      volume.real {t : ℝ | t ∈ Set.Icc 0 (N * S.τ) ∧ R.bitCost / S.κ / 4 ≤ M.coherent t} := by
    refine measureReal_mono (fun t ht => ⟨Set.Ico_subset_Icc_self ht.1, ht.2⟩) ?_
    exact ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono fun t ht => ht.1)
  have h4 : R.count.elapsed 0 (N * S.τ) ≤ S.κ * M.ceiling / R.bitCost / ρ *
      volume.real {t : ℝ | t ∈ Set.Icc 0 (N * S.τ) ∧ R.bitCost / S.κ / 4 ≤ M.coherent t} := by
    calc R.count.elapsed 0 (N * S.τ)
        ≤ S.κ * M.ceiling / R.bitCost * ((Finset.range N).filter (S.AlignedWindow 0)).card := h1
      _ = S.κ * M.ceiling / R.bitCost / ρ *
          (((Finset.range N).filter (S.AlignedWindow 0)).card * ρ) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (h2.trans h3) (div_nonneg hB hρ.le)
  rw [Modes.alignDensity, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h4 hT.le

/-- **THEOREM** (registrations stay possible). If the cut can take more than a bit at some label
`t₀`, `k_B T ln 2 < κ |Σ a_i e^{iθ_i(t₀)}|²`, then after every label there is a payable label. -/
theorem payable_recurs {t₀ : ℝ} (h : R.bitCost < S.κ * M.coherent t₀) (a : ℝ) :
    ∃ t, a ≤ t ∧ S.Payable t := by
  set β := Real.sqrt (R.bitCost / S.κ)
  have hlt : R.bitCost / S.κ < M.coherent t₀ := by rw [div_lt_iff₀ S.κ_pos, mul_comm]; exact h
  have hβ : β < ‖M.amplitude t₀‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (M.amplitude t₀))]
    exact Real.sqrt_lt_sqrt (div_nonneg R.bitCost_pos.le S.κ_pos.le) hlt
  obtain ⟨t, hat, hclose⟩ := M.amplitude_recurs t₀ (sub_pos.mpr hβ) a
  refine ⟨t, hat, (S.payable_iff t).mpr ?_⟩
  have h1 : β ≤ ‖M.amplitude t‖ := by
    have := norm_sub_norm_le (M.amplitude t₀) (M.amplitude t)
    rw [norm_sub_rev] at hclose
    linarith
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  rw [Real.sq_sqrt (div_nonneg R.bitCost_pos.le S.κ_pos.le)] at h2
  exact h2

/-- **THEOREM** (alignment recurs, so payable labels never run out). If the ceiling exceeds the
price of a bit, `k_B T ln 2 < κ (Σ |a_i|)²`, and the modes are aligned at some label, then after
every label there is a payable label. -/
theorem payable_recurs_of_aligned (hb : R.bitCost < S.κ * M.ceiling) {t₀ : ℝ}
    (h : M.Aligned t₀) (a : ℝ) : ∃ t, a ≤ t ∧ S.Payable t :=
  S.payable_recurs (by rw [M.coherent_of_aligned h]; exact hb) a

end CoherentSupply

/-! ## 4. The converse: alignment permits a registration and does not force one -/

section Witness

variable {ι : Type*} [Fintype ι]

/-- **DEFINITION** (witness). The record that never registers, with bath constants `k_B, T, ħ`. -/
def zeroRecord (kB T ħ : ℝ) (hkB : 0 < kB) (hT : 0 < T) (hħ : 0 < ħ) : RegistrationHeat ℝ where
  count := ⟨fun _ => 0, monotone_const⟩
  kB := kB
  kB_pos := hkB
  T := T
  T_pos := hT
  ħ := ħ
  ħ_pos := hħ
  heat := fun _ => 0
  clausius := by intro p q _; simp [TickCount.elapsed]
  paid_only_registered := by intro p q _ _; simp

/-- **DEFINITION** (witness). The record that registers exactly one bit, at label `t₀`, paid at
the floor `k_B T ln 2`. -/
def oneBit (kB T ħ : ℝ) (hkB : 0 < kB) (hT : 0 < T) (hħ : 0 < ħ) (t₀ : ℝ) :
    RegistrationHeat ℝ where
  count := ⟨fun t => if t₀ ≤ t then 1 else 0, fun a b hab => by
    by_cases ha : t₀ ≤ a
    · simp [ha, ha.trans hab]
    · by_cases hb : t₀ ≤ b <;> simp [ha, hb]⟩
  kB := kB
  kB_pos := hkB
  T := T
  T_pos := hT
  ħ := ħ
  ħ_pos := hħ
  heat := fun t => kB * T * Real.log 2 * (if t₀ ≤ t then 1 else 0)
  clausius := by
    intro p q _
    simp only [TickCount.elapsed]
    apply le_of_eq
    ring
  paid_only_registered := by
    intro p q _ h
    simp only [TickCount.elapsed] at h
    rw [← mul_sub, h, mul_zero]

/-- **THEOREM** (alignment does not force a registration). For any modes, coupling and
resolution, the record that never registers satisfies `CoherentSupply` and has whole bits: at
every label, aligned or not, it registers nothing. -/
theorem alignment_does_not_force (M : Modes ι) {κ τ kB T ħ : ℝ} (hκ : 0 < κ) (hτ : 0 < τ)
    (hkB : 0 < kB) (hT : 0 < T) (hħ : 0 < ħ) :
    ∃ S : CoherentSupply M (zeroRecord kB T ħ hkB hT hħ), S.κ = κ ∧ S.τ = τ ∧
      WholeBits (zeroRecord kB T ħ hkB hT hħ) ∧
      ∀ p q, (zeroRecord kB T ħ hkB hT hħ).count.elapsed p q = 0 := by
  refine ⟨⟨κ, hκ, τ, hτ, fun p q hpq _ => ⟨p, ⟨le_rfl, hpq⟩, ?_⟩⟩, rfl, rfl,
    fun _ => ⟨0, by simp [zeroRecord]⟩, fun p q => by simp [zeroRecord, TickCount.elapsed]⟩
  simp only [zeroRecord, sub_self]
  exact mul_nonneg hκ.le (M.coherent_nonneg p)

/-- **THEOREM** (alignment permits a registration). If label `t₀` is payable for bath constants
`k_B, T` and coupling `κ`, i.e. `k_B T ln 2 ≤ κ |Σ a_i e^{iθ_i(t₀)}|²`, then for every resolution
`τ > 0` the record `oneBit` registering one bit at `t₀` satisfies `CoherentSupply` with whole
bits: the bit is registered over `[t₀ − τ, t₀]`. -/
theorem alignment_permits_registration (M : Modes ι) {κ τ kB T ħ : ℝ} (hκ : 0 < κ) (hτ : 0 < τ)
    (hkB : 0 < kB) (hT : 0 < T) (hħ : 0 < ħ) {t₀ : ℝ}
    (hpay : kB * T * Real.log 2 ≤ κ * M.coherent t₀) :
    ∃ S : CoherentSupply M (oneBit kB T ħ hkB hT hħ t₀), S.κ = κ ∧ S.τ = τ ∧
      WholeBits (oneBit kB T ħ hkB hT hħ t₀) ∧
      (oneBit kB T ħ hkB hT hħ t₀).count.elapsed (t₀ - τ) t₀ = 1 := by
  have hc0 : ∀ t, 0 ≤ κ * M.coherent t := fun t => mul_nonneg hκ.le (M.coherent_nonneg t)
  refine ⟨⟨κ, hκ, τ, hτ, fun p q hpq _ => ?_⟩, rfl, rfl, fun t => ?_, ?_⟩
  · simp only [oneBit]
    by_cases hp : t₀ ≤ p
    · exact ⟨p, ⟨le_rfl, hpq⟩, by simp [hp, hp.trans hpq, hc0 p]⟩
    · by_cases hq : t₀ ≤ q
      · push Not at hp
        exact ⟨t₀, ⟨hp.le, hq⟩, by simp [hp.not_ge, hq]; exact hpay⟩
      · exact ⟨p, ⟨le_rfl, hpq⟩, by simp [hp, hq, hc0 p]⟩
  · by_cases h : t₀ ≤ t
    · exact ⟨1, by simp [oneBit, h]⟩
    · exact ⟨0, by simp [oneBit, h]⟩
  · simp [oneBit, TickCount.elapsed, hτ]

end Witness

end

end Unification.RegistrationCore.AlignmentThreshold

#print axioms Unification.RegistrationCore.AlignmentThreshold.Modes.coherent_eq_ceiling_iff
#print axioms Unification.RegistrationCore.AlignmentThreshold.Modes.tendsto_timeAvg_coherent_of_injective
#print axioms Unification.RegistrationCore.AlignmentThreshold.CoherentSupply.registration_needs_payable
#print axioms Unification.RegistrationCore.AlignmentThreshold.CoherentSupply.no_alignment_no_record
#print axioms Unification.RegistrationCore.AlignmentThreshold.CoherentSupply.rate_le_alignDensity
#print axioms Unification.RegistrationCore.AlignmentThreshold.CoherentSupply.payable_recurs_of_aligned
#print axioms Unification.RegistrationCore.AlignmentThreshold.alignment_permits_registration
