import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Unification.Landauer

/-!
# Diagonal speed limits for joint evolution and completed writes

A completed write needs orthogonal conditional pointer states and an irreversible
retention cycle. The initial-to-evolved joint overlap has its own orthogonality time.
The joint bound follows by removing the mean-energy phase and averaging a sharp
quadratic lower bound on the cosine. Applying that bound to relative pointer evolution
gives the imprint bound for two equally weighted control branches.
-/

namespace Unification.WriteRate

open Landauer
open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Phase of a branch with dimensionless action `x`. -/
def phase (x : ℝ) : ℂ := Complex.exp (-(x : ℂ) * Complex.I)

/-- Overlap of the initial and evolved states for the diagonal coupling. -/
def overlap (p : ProbDist ι) (E : ι → ℝ) (ħ t : ℝ) : ℂ :=
  ∑ i, (p.prob i : ℂ) * phase (E i * (t / ħ))

/-- Mean energy of the diagonal coupling. -/
def meanEnergy (p : ProbDist ι) (E : ι → ℝ) : ℝ :=
  ∑ i, p.prob i * E i

/-- The standard deviation of the diagonal coupling energy. -/
def energySpread (p : ProbDist ι) (E : ι → ℝ) : ℝ :=
  Real.sqrt (∑ i, p.prob i * (E i - meanEnergy p E) ^ 2)

private theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  simpa [phase] using Complex.norm_exp_ofReal_mul_I (-x)

private theorem phase_re (x : ℝ) : (phase x).re = Real.cos x := by
  simp [phase, Complex.exp_re, Complex.mul_re, Complex.mul_im]

private theorem phase_im (x : ℝ) : (phase x).im = -Real.sin x := by
  simp [phase, Complex.exp_im, Complex.mul_re, Complex.mul_im]

/-- The sharp quadratic bound has equality at `x = ±π/2`. -/
private theorem cos_quadratic (x : ℝ) : (Real.pi / 2) ^ 2 ≤ x ^ 2 + Real.pi * Real.cos x := by
  let f := fun y : ℝ => y ^ 2 + Real.pi * Real.cos y
  have hd (y : ℝ) : HasDerivAt f (2 * y - Real.pi * Real.sin y) y := by
    convert ((hasDerivAt_id y).pow 2).add ((Real.hasDerivAt_cos y).const_mul Real.pi) using 1
    · rfl
    · norm_num [id]
      ring
  have hf : Differentiable ℝ f := fun y => (hd y).differentiableAt
  have hleft : AntitoneOn f (Set.Icc 0 (Real.pi / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..) hf.continuous.continuousOn hf.differentiableOn
    intro y hy
    have hy' : y ∈ Set.Icc 0 (Real.pi / 2) := interior_subset hy
    have hs := mul_le_mul_of_nonneg_left (Real.mul_le_sin hy'.1 hy'.2) Real.pi_pos.le
    rw [(hd y).deriv]
    have hcancel : Real.pi * (2 / Real.pi * y) = 2 * y := by field_simp
    rw [hcancel] at hs
    linarith
  have hright : MonotoneOn f (Set.Ici (Real.pi / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) hf.continuous.continuousOn hf.differentiableOn
    intro y hy
    have hy' : Real.pi / 2 ≤ y := interior_subset hy
    rw [(hd y).deriv]
    linarith [mul_le_mul_of_nonneg_left (Real.sin_le_one y) Real.pi_pos.le]
  have hminimum (y : ℝ) (hy : 0 ≤ y) : f (Real.pi / 2) ≤ f y := by
    rcases le_total y (Real.pi / 2) with hy' | hy'
    · exact hleft ⟨hy, hy'⟩ ⟨Real.pi_div_two_pos.le, le_rfl⟩ hy'
    · exact hright (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy') hy'
  have h := hminimum |x| (abs_nonneg x)
  simpa [f, sq_abs, Real.cos_abs] using h

/-- Joint orthogonality requires at least `π/2` units of action in standard deviations. -/
theorem write_action_ge (p : ProbDist ι) (E : ι → ℝ) {ħ t : ℝ}
    (hħ : 0 < ħ) (ht : 0 ≤ t) (hw : overlap p E ħ t = 0) :
    Real.pi / 2 ≤ energySpread p E * (t / ħ) := by
  let x := fun i => (E i - meanEnergy p E) * (t / ħ)
  have hcenter : (∑ i, (p.prob i : ℂ) * phase (x i)) = 0 := by
    calc
      (∑ i, (p.prob i : ℂ) * phase (x i)) =
          overlap p E ħ t * phase (-(meanEnergy p E) * (t / ħ)) := by
        rw [overlap, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_assoc, ← phase_add]
        congr 2
        dsimp [x]
        ring
      _ = 0 := by rw [hw, zero_mul]
  have hcos : (∑ i, p.prob i * Real.cos (x i)) = 0 := by
    have h := congrArg Complex.reCLM hcenter
    simpa only [map_sum, Complex.reCLM_apply, Complex.zero_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, phase_re] using h
  have hsum : (Real.pi / 2) ^ 2 ≤ ∑ i, p.prob i * x i ^ 2 := by
    calc
      (Real.pi / 2) ^ 2 = ∑ i, p.prob i * (Real.pi / 2) ^ 2 := by
        rw [← Finset.sum_mul, p.sum_eq_one, one_mul]
      _ ≤ ∑ i, p.prob i * (x i ^ 2 + Real.pi * Real.cos (x i)) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (cos_quadratic (x i)) (p.nonneg i)
      _ = ∑ i, p.prob i * x i ^ 2 := by
        simp only [mul_add, Finset.sum_add_distrib]
        have h : (∑ i, p.prob i * (Real.pi * Real.cos (x i))) =
            Real.pi * (∑ i, p.prob i * Real.cos (x i)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [h, hcos, mul_zero, add_zero]
  apply (sq_le_sq₀ Real.pi_div_two_pos.le
    (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg ht hħ.le))).mp
  calc
    (Real.pi / 2) ^ 2 ≤ ∑ i, p.prob i * x i ^ 2 := hsum
    _ = (energySpread p E * (t / ħ)) ^ 2 := by
      rw [mul_pow, energySpread, Real.sq_sqrt
        (Finset.sum_nonneg fun i _ => mul_nonneg (p.nonneg i) (sq_nonneg _)), Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by dsimp [x]; ring

/-- The Mandelstam–Tamm orthogonality bound for a finite diagonal coupling. -/
theorem write_time_ge (p : ProbDist ι) (E : ι → ℝ) {ħ t : ℝ}
    (hħ : 0 < ħ) (ht : 0 ≤ t) (hw : overlap p E ħ t = 0) :
    Real.pi * ħ / (2 * energySpread p E) ≤ t := by
  have h := write_action_ge p E hħ ht hw
  have hspread : 0 < energySpread p E :=
    pos_of_mul_pos_left (Real.pi_div_two_pos.trans_le h) (div_nonneg ht hħ.le)
  rw [← mul_div_assoc, le_div_iff₀ hħ] at h
  apply (div_le_iff₀ (mul_pos two_pos hspread)).mpr
  linarith

/-- The reciprocal time to joint orthogonality is bounded by the energy spread. -/
theorem max_write_rate (p : ProbDist ι) (E : ι → ℝ) {ħ t : ℝ}
    (hħ : 0 < ħ) (ht : 0 ≤ t) (hw : overlap p E ħ t = 0) :
    1 / t ≤ 2 * energySpread p E / (Real.pi * ħ) := by
  have h := write_action_ge p E hħ ht hw
  have ht' := pos_of_mul_pos_right (Real.pi_div_two_pos.trans_le h) (Real.sqrt_nonneg _)
  have htpos := (div_pos_iff_of_pos_right hħ).mp ht'
  rw [div_le_div_iff₀ htpos (mul_pos Real.pi_pos hħ), one_mul]
  rw [← mul_div_assoc, le_div_iff₀ hħ] at h
  linarith

/-- A window bounds the number of disjoint evolutions to joint orthogonality it contains. -/
theorem write_rate_le {Cell : Type*} (p : ProbDist ι) (E : ι → ℝ) {ħ T : ℝ}
    (hħ : 0 < ħ) (R : Finset Cell) (duration : Cell → ℝ)
    (ht : ∀ c ∈ R, 0 ≤ duration c) (hw : ∀ c ∈ R, overlap p E ħ (duration c) = 0)
    (hwindow : ∑ c ∈ R, duration c ≤ T) :
    (R.card : ℝ) ≤ 2 * T * energySpread p E / (Real.pi * ħ) := by
  apply (le_div_iff₀ (mul_pos Real.pi_pos hħ)).mpr
  calc
    (R.card : ℝ) * (Real.pi * ħ) = ∑ _c ∈ R, Real.pi * ħ := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ c ∈ R, 2 * duration c * energySpread p E := by
      apply Finset.sum_le_sum
      intro c hc
      have h := write_action_ge p E hħ (ht c hc) (hw c hc)
      rw [← mul_div_assoc, le_div_iff₀ hħ] at h
      linarith
    _ = 2 * (∑ c ∈ R, duration c) * energySpread p E := by
      rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ 2 * T * energySpread p E :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwindow two_pos.le)
        (Real.sqrt_nonneg _)

/-- Counting one evolution that began before the window adds at most one to the bound. -/
theorem write_rate_le_with_boundary {Cell : Type*} [DecidableEq Cell]
    (p : ProbDist ι) (E : ι → ℝ) {ħ T : ℝ} (hħ : 0 < ħ)
    (R : Finset Cell) {boundary : Cell} (hboundary : boundary ∈ R) (duration : Cell → ℝ)
    (ht : ∀ c ∈ R.erase boundary, 0 ≤ duration c)
    (hw : ∀ c ∈ R.erase boundary, overlap p E ħ (duration c) = 0)
    (hwindow : ∑ c ∈ R.erase boundary, duration c ≤ T) :
    (R.card : ℝ) ≤ 2 * T * energySpread p E / (Real.pi * ħ) + 1 := by
  rw [← Finset.card_erase_add_one hboundary, Nat.cast_add, Nat.cast_one]
  linarith only [write_rate_le p E hħ (R.erase boundary) duration ht hw hwindow]

/-- With zero spread the overlap is a single phase of unit norm, at every time. -/
theorem phase_without_write (p : ProbDist ι) (E : ι → ℝ) (ħ t : ℝ)
    (hzero : energySpread p E = 0) :
    overlap p E ħ t = phase (meanEnergy p E * (t / ħ)) ∧ ‖overlap p E ħ t‖ = 1 := by
  have hnonneg (i : ι) : 0 ≤ p.prob i * (E i - meanEnergy p E) ^ 2 :=
    mul_nonneg (p.nonneg i) (sq_nonneg _)
  have hsum : (∑ i, p.prob i * (E i - meanEnergy p E) ^ 2) = 0 := by
    have hv : 0 ≤ ∑ i, p.prob i * (E i - meanEnergy p E) ^ 2 :=
      Finset.sum_nonneg fun i _ => hnonneg i
    have hsq := Real.sq_sqrt hv
    change energySpread p E ^ 2 = _ at hsq
    simpa [hzero] using hsq.symm
  have hEq : overlap p E ħ t = phase (meanEnergy p E * (t / ħ)) := by
    have hp : (∑ i, (p.prob i : ℂ)) = 1 := by exact_mod_cast p.sum_eq_one
    calc
      overlap p E ħ t = ∑ i, (p.prob i : ℂ) * phase (meanEnergy p E * (t / ħ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnonneg i)).mp hsum i hi
        rcases mul_eq_zero.mp hz with hz | hz
        · simp [hz]
        · rw [sub_eq_zero.mp (sq_eq_zero_iff.mp hz)]
      _ = phase (meanEnergy p E * (t / ħ)) := by rw [← Finset.sum_mul, hp, one_mul]
  exact ⟨hEq, hEq ▸ phase_norm _⟩

private theorem uniformBit_prob (b : Bool) : ProbDist.uniformBit.prob b = 1 / 2 := by
  norm_num [ProbDist.uniformBit, ProbDist.uniform]

/-- Two unit phases can cancel only when their weights are equal. -/
theorem two_level_uniform_of_write (p : ProbDist Bool) (E : Bool → ℝ) {ħ t : ℝ}
    (hw : overlap p E ħ t = 0) : p = ProbDist.uniformBit := by
  have hsum : (p.prob true : ℂ) * phase (E true * (t / ħ)) +
      (p.prob false : ℂ) * phase (E false * (t / ħ)) = 0 := by
    simpa only [overlap, Fintype.sum_bool] using hw
  have heq := congrArg norm (eq_neg_of_add_eq_zero_left hsum)
  simp only [norm_neg, norm_mul, phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (p.nonneg _)] at heq
  have hp := p.sum_eq_one
  rw [Fintype.sum_bool] at hp
  apply ProbDist.ext
  intro b
  rw [uniformBit_prob]
  cases b <;> linarith

/-- Equal weights on two levels give a standard deviation of half the absolute gap. -/
theorem two_level_energySpread (E : Bool → ℝ) :
    energySpread ProbDist.uniformBit E = |(E true - E false) / 2| := by
  unfold energySpread meanEnergy
  simp only [Fintype.sum_bool, uniformBit_prob]
  rw [← Real.sqrt_sq_eq_abs]
  congr 1
  ring

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The equal-weight two-level overlap has a cosine envelope at the half-gap frequency. -/
theorem two_level_overlap_norm (E : Bool → ℝ) (ħ t : ℝ) :
    ‖overlap ProbDist.uniformBit E ħ t‖ =
      |Real.cos (energySpread ProbDist.uniformBit E * (t / ħ))| := by
  let m := ((E false + E true) / 2) * (t / ħ)
  let δ := ((E true - E false) / 2) * (t / ħ)
  have hfalse : E false * (t / ħ) = m + -δ := by dsimp [m, δ]; ring
  have htrue : E true * (t / ħ) = m + δ := by dsimp [m, δ]; ring
  have hcos : phase (-δ) + phase δ = 2 * (Real.cos δ : ℂ) := by
    rw [Complex.ofReal_cos, Complex.two_cos]
    simp [phase]
  have hoverlap : overlap ProbDist.uniformBit E ħ t = phase m * (Real.cos δ : ℂ) := by
    simp only [overlap, Fintype.sum_bool, uniformBit_prob, hfalse, htrue, phase_add]
    norm_num only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    calc
      _ = phase m * (phase (-δ) + phase δ) / 2 := by ring
      _ = _ := by rw [hcos]; ring
  rw [hoverlap, norm_mul, phase_norm, one_mul, Complex.norm_real, Real.norm_eq_abs,
    two_level_energySpread]
  rcases le_total 0 ((E true - E false) / 2) with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, neg_mul, Real.cos_neg]

/-- For a nonzero two-level gap, the first nonnegative orthogonality time attains the bound. -/
theorem two_level_first_write (E : Bool → ℝ) {ħ : ℝ} (hħ : 0 < ħ)
    (hgap : E true ≠ E false) :
    IsLeast {t : ℝ | 0 ≤ t ∧ overlap ProbDist.uniformBit E ħ t = 0}
      (Real.pi * ħ / (2 * energySpread ProbDist.uniformBit E)) := by
  have hspread : 0 < energySpread ProbDist.uniformBit E := by
    rw [two_level_energySpread]
    exact abs_pos.mpr (div_ne_zero (sub_ne_zero.mpr hgap) two_ne_zero)
  refine ⟨⟨by positivity, ?_⟩, ?_⟩
  · apply norm_eq_zero.mp
    rw [two_level_overlap_norm]
    have harg : energySpread ProbDist.uniformBit E *
        ((Real.pi * ħ / (2 * energySpread ProbDist.uniformBit E)) / ħ) =
        Real.pi / 2 := by field_simp
    rw [harg, Real.cos_pi_div_two, abs_zero]
  · intro t ht
    exact write_time_ge ProbDist.uniformBit E hħ ht.1 ht.2

section Controlled

/-- Energy difference between the control branches at pointer eigenstate `i`
in their common diagonal basis. -/
def branchGap (E : Bool → ι → ℝ) (i : ι) : ℝ := E true i - E false i

/-- Spectral amplitudes of the conditional pointer, starting from amplitudes
`√(p.prob i)`. Common initial phases cancel in the imprint overlap. -/
def branchImprint (p : ProbDist ι) (E : Bool → ι → ℝ) (ħ t : ℝ) (b : Bool) (i : ι) : ℂ :=
  (Real.sqrt (p.prob i) : ℂ) * phase (E b i * (t / ħ))

/-- Relative evolution of the two conditional pointers. -/
def imprintOverlap (p : ProbDist ι) (E : Bool → ι → ℝ) (ħ t : ℝ) : ℂ :=
  overlap p (branchGap E) ħ t

/-- Joint energy standard deviation for an equal superposition of the control branches
and a common initial pointer with spectral probabilities `p`. -/
def jointEnergySpread (p : ProbDist ι) (E : Bool → ι → ℝ) : ℝ :=
  energySpread (ProbDist.uniformBit.prod p) (fun bi => E bi.1 bi.2)

private theorem phase_conj (x : ℝ) : (starRingEnd ℂ) (phase x) = phase (-x) := by
  rw [phase, ← Complex.exp_conj]
  simp [phase]

/-- The branch-gap overlap is the inner product of the two evolved pointer states. -/
theorem imprintOverlap_eq_inner (p : ProbDist ι) (E : Bool → ι → ℝ) (ħ t : ℝ) :
    imprintOverlap p E ħ t = ∑ i, (starRingEnd ℂ) (branchImprint p E ħ t false i) *
      branchImprint p E ħ t true i := by
  apply Finset.sum_congr rfl
  intro i _
  have hsqrt : (Real.sqrt (p.prob i) : ℂ) * (Real.sqrt (p.prob i) : ℂ) =
      (p.prob i : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (p.nonneg i)
  have harg : branchGap E i * (t / ħ) = -(E false i * (t / ħ)) + E true i * (t / ħ) := by
    unfold branchGap
    ring
  rw [branchImprint, branchImprint, map_mul, Complex.conj_ofReal, phase_conj, harg, phase_add,
    ← hsqrt]
  ring

/-- Centering a distribution's second moment can only decrease it. -/
private theorem centered_second_moment_le (p : ProbDist ι) (F : ι → ℝ) :
    (∑ i, p.prob i * (F i - meanEnergy p F) ^ 2) ≤ ∑ i, p.prob i * F i ^ 2 := by
  let μ := meanEnergy p F
  change (∑ i, p.prob i * (F i - μ) ^ 2) ≤ _
  calc
    _ = ∑ i, (p.prob i * F i ^ 2 - (p.prob i * F i) * (2 * μ) + p.prob i * μ ^ 2) :=
      Finset.sum_congr rfl fun _ _ => by ring
    _ = (∑ i, p.prob i * F i ^ 2) - μ ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        p.sum_eq_one, one_mul]
      change _ - μ * (2 * μ) + μ ^ 2 = _
      ring
    _ ≤ _ := sub_le_self _ (sq_nonneg μ)

/-- The spread of the relative Hamiltonian is at most twice the spread of the
joint Hamiltonian for an equal-weight control and a common initial pointer. -/
theorem branchGap_energySpread_le (p : ProbDist ι) (E : Bool → ι → ℝ) :
    energySpread p (branchGap E) ≤ 2 * jointEnergySpread p E := by
  let q := ProbDist.uniformBit.prod p
  let H := fun bi : Bool × ι => E bi.1 bi.2
  let m := meanEnergy q H
  change energySpread p (branchGap E) ≤ 2 * energySpread q H
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg two_pos.le (Real.sqrt_nonneg _))).mp
  have hp : 0 ≤ ∑ i, p.prob i * (branchGap E i - meanEnergy p (branchGap E)) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (p.nonneg i) (sq_nonneg _)
  have hq : 0 ≤ ∑ i, q.prob i * (H i - m) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (q.nonneg i) (sq_nonneg _)
  rw [mul_pow, Real.sq_sqrt hp, Real.sq_sqrt hq]
  calc
    _ ≤ ∑ i, p.prob i * branchGap E i ^ 2 := centered_second_moment_le p _
    _ ≤ ∑ i, p.prob i * (2 * ((E true i - m) ^ 2 + (E false i - m) ^ 2)) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (p.nonneg i)
      unfold branchGap
      nlinarith [sq_nonneg (E true i + E false i - 2 * m)]
    _ = _ := by
      change _ = 2 ^ 2 * ∑ bi : Bool × ι, (ProbDist.uniformBit.prob bi.1 * p.prob bi.2) *
        (E bi.1 bi.2 - m) ^ 2
      rw [Fintype.sum_prod_type, Fintype.sum_bool, mul_add, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [uniformBit_prob, uniformBit_prob]; ring

/-- The first vanishing of the mutual pointer overlap requires at least
`π/4` units of joint action in standard deviations. -/
theorem imprint_action_ge (p : ProbDist ι) (E : Bool → ι → ℝ) {ħ t : ℝ}
    (hħ : 0 < ħ) (ht : 0 ≤ t) (himprint : imprintOverlap p E ħ t = 0) :
    Real.pi / 4 ≤ jointEnergySpread p E * (t / ħ) := by
  have h := write_action_ge p (branchGap E) hħ ht himprint
  have hspread := mul_le_mul_of_nonneg_right (branchGap_energySpread_le p E) (div_nonneg ht hħ.le)
  linarith

/-- The sharp time bound for distinguishable imprints in the controlled commuting model. -/
theorem imprint_time_ge (p : ProbDist ι) (E : Bool → ι → ℝ) {ħ t : ℝ}
    (hħ : 0 < ħ) (ht : 0 ≤ t) (himprint : imprintOverlap p E ħ t = 0) :
    Real.pi * ħ / (4 * jointEnergySpread p E) ≤ t := by
  have h := imprint_action_ge p E hħ ht himprint
  have hspread : 0 < jointEnergySpread p E :=
    pos_of_mul_pos_left ((by positivity : 0 < Real.pi / 4).trans_le h) (div_nonneg ht hħ.le)
  rw [← mul_div_assoc, le_div_iff₀ hħ] at h
  apply (div_le_iff₀ (mul_pos (by norm_num) hspread)).mpr
  linarith

/-- Orthogonal imprints at a time within the full duration, and retention through
a one-bit registration cycle. The registrar copies the distinguishable label and
resets its memory for reuse after the label has been recorded. -/
structure CompletedWrite (p : ProbDist ι) (E : Bool → ι → ℝ) (ħ t : ℝ)
    (bath : ThermalBath) where
  imprintTime : ℝ
  imprintTime_nonneg : 0 ≤ imprintTime
  imprintTime_le : imprintTime ≤ t
  imprint_orthogonal : imprintOverlap p E ħ imprintTime = 0
  cycle : BitRegistrationCycle bath

/-- A reversible copy of a uniform bit can be heat-free in the thermodynamic model. -/
theorem reversible_imprint_zero_heat (bath : ThermalBath) (blank : Bool) :
    ∃ proc : ThermodynamicProcess (Ω := Bool × Bool) bath,
      proc.initial = ProbDist.uniformBit.prod (ProbDist.pointMass blank) ∧
      proc.final = ProbDist.copyDist ProbDist.uniformBit ∧ proc.heat = 0 := by
  refine ⟨⟨_, _, 0, ?_⟩, rfl, rfl, rfl⟩
  change 0 ≤ gibbsEntropy bath.k (ProbDist.copyDist ProbDist.uniformBit) -
    gibbsEntropy bath.k (ProbDist.uniformBit.prod (ProbDist.pointMass blank)) + bath.entropyChange 0
  simp [gibbsEntropy, ThermalBath.entropyChange, shannonEntropy_prod_pointMass, shannonEntropy_copyDist]

/-- A completed write takes at least the imprint time bound and costs at least
one Landauer bit of heat at temperature `bath.T`. -/
theorem completed_write_time_heat_ge {p : ProbDist ι} {E : Bool → ι → ℝ} {ħ t : ℝ}
    {bath : ThermalBath} (hħ : 0 < ħ) (w : CompletedWrite p E ħ t bath) :
    Real.pi * ħ / (4 * jointEnergySpread p E) ≤ t ∧
      bath.kT * Real.log 2 ≤ w.cycle.totalHeat :=
  ⟨(imprint_time_ge p E hħ w.imprintTime_nonneg w.imprint_orthogonal).trans w.imprintTime_le,
    w.cycle.totalHeat_ge_landauer⟩

end Controlled

section PauliExample

/-- The eigenvalues of `g Z ⊗ Y` in the control Z basis and pointer Y basis.
In each factor, `true` denotes the positive eigenvalue. -/
def pauliZYEnergy (g : ℝ) (b y : Bool) : ℝ := if b = y then g else -g

private def pauliY (v : ℂ × ℂ) : ℂ × ℂ :=
  (-Complex.I * v.2, Complex.I * v.1)

/-- The unnormalized Y eigenvectors in computational coordinates. Their normalized
versions have equal spectral probabilities in the initial pointer ket `|0⟩`. -/
private theorem pauliY_eigenvectors :
    pauliY (1, Complex.I) = (1, Complex.I) ∧
      pauliY (1, -Complex.I) = (-1, Complex.I) := by
  simp [pauliY, Complex.I_mul_I]

private theorem phase_euler (x : ℝ) :
    phase x = (Real.cos x : ℂ) - (Real.sin x : ℂ) * Complex.I := by
  rw [phase, Complex.exp_mul_I]
  simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, sub_eq_add_neg]

private theorem phase_pair (x : ℝ) :
    phase x + phase (-x) = 2 * (Real.cos x : ℂ) := by
  rw [phase_euler, phase_euler, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

/-- Computational coordinates of the pointer evolved from `|0⟩`. Expanding
`|0⟩` in the two Y eigenvectors and evolving each term gives the half-sum
and the signed half-difference of the spectral phases. -/
def pauliZYPointer (g ħ t : ℝ) (b : Bool) : ℂ × ℂ :=
  let a := phase (pauliZYEnergy g b true * (t / ħ))
  let c := phase (pauliZYEnergy g b false * (t / ħ))
  ((a + c) / 2, Complex.I * (a - c) / 2)

/-- The two conditional rotations are `cos(x)|0⟩ ± sin(x)|1⟩`, with `x = gt/ħ`. -/
theorem pauliZY_pointer_eq (g ħ t : ℝ) :
    pauliZYPointer g ħ t true = ((Real.cos (g * (t / ħ)) : ℂ), (Real.sin (g * (t / ħ)) : ℂ)) ∧
      pauliZYPointer g ħ t false =
        ((Real.cos (g * (t / ħ)) : ℂ), -(Real.sin (g * (t / ħ)) : ℂ)) := by
  simp only [pauliZYPointer, pauliZYEnergy, ite_true, Bool.true_eq_false, Bool.false_eq_true,
    ite_false, neg_mul, phase_euler, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
    Prod.mk.injEq]
  refine ⟨⟨by ring, ?_⟩, ⟨by ring, ?_⟩⟩
  · linear_combination -(Real.sin (g * (t / ħ)) : ℂ) * Complex.I_mul_I
  · linear_combination (Real.sin (g * (t / ħ)) : ℂ) * Complex.I_mul_I

/-- The energy standard deviation on the initial joint ket `|+⟩|0⟩` is `g` for
positive coupling, since the spectral weights on energies `±g` are equal. -/
theorem pauliZY_energySpread {g : ℝ} (hg : 0 ≤ g) :
    jointEnergySpread ProbDist.uniformBit (pauliZYEnergy g) = g := by
  unfold jointEnergySpread energySpread meanEnergy
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ProbDist.prod, uniformBit_prob,
    pauliZYEnergy, Bool.true_eq_false, Bool.false_eq_true, ite_false, ite_true]
  calc
    _ = Real.sqrt (g ^ 2) := by congr 1; ring
    _ = g := Real.sqrt_sq hg

/-- The branch imprints have mutual overlap `cos(2gt/ħ)`. -/
theorem pauliZY_imprint_overlap (g ħ t : ℝ) :
    imprintOverlap ProbDist.uniformBit (pauliZYEnergy g) ħ t =
      (Real.cos (2 * (g * (t / ħ))) : ℂ) := by
  have harg : (g - -g) * (t / ħ) = 2 * (g * (t / ħ)) := by ring
  have hneg : (-g - g) * (t / ħ) = -(2 * (g * (t / ħ))) := by ring
  simp only [imprintOverlap, overlap, Fintype.sum_bool, uniformBit_prob, branchGap,
    pauliZYEnergy, Bool.true_eq_false, Bool.false_eq_true, ite_false, ite_true, harg, hneg]
  norm_num only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [← mul_add, phase_pair]
  ring

/-- The spectral overlap agrees with the inner product in the computational basis. -/
theorem pauliZY_imprint_overlap_eq_pointer_inner (g ħ t : ℝ) :
    let a := pauliZYPointer g ħ t false
    let b := pauliZYPointer g ħ t true
    imprintOverlap ProbDist.uniformBit (pauliZYEnergy g) ħ t =
      (starRingEnd ℂ) a.1 * b.1 + (starRingEnd ℂ) a.2 * b.2 := by
  dsimp only
  rw [(pauliZY_pointer_eq g ħ t).1, (pauliZY_pointer_eq g ħ t).2, pauliZY_imprint_overlap]
  rw [two_mul, Real.cos_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]
  simp only [Complex.conj_ofReal, map_neg, neg_mul, sub_eq_add_neg]

/-- The initial-to-evolved overlap of the joint state is `cos(gt/ħ)`. -/
theorem pauliZY_joint_overlap (g ħ t : ℝ) :
    overlap (ProbDist.uniformBit.prod ProbDist.uniformBit)
      (fun bi => pauliZYEnergy g bi.1 bi.2) ħ t = (Real.cos (g * (t / ħ)) : ℂ) := by
  simp only [overlap, Fintype.sum_prod_type, Fintype.sum_bool, ProbDist.prod,
    uniformBit_prob, pauliZYEnergy, Bool.true_eq_false, Bool.false_eq_true, ite_false,
    ite_true, neg_mul]
  norm_num only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  calc
    _ = (phase (g * (t / ħ)) + phase (-(g * (t / ħ)))) / 2 := by ring
    _ = _ := by rw [phase_pair]; ring

private theorem pauliZY_angle {g ħ n : ℝ} (hg : 0 < g) (hħ : 0 < ħ) (hn : n ≠ 0) :
    g * ((Real.pi * ħ / (n * g)) / ħ) = Real.pi / n := by
  field_simp

/-- The imprints first become orthogonal at `πħ/(4g)`, attaining the imprint bound. -/
theorem pauliZY_first_imprint {g ħ : ℝ} (hg : 0 < g) (hħ : 0 < ħ) :
    IsLeast {t : ℝ | 0 ≤ t ∧ imprintOverlap ProbDist.uniformBit (pauliZYEnergy g) ħ t = 0}
      (Real.pi * ħ / (4 * g)) := by
  refine ⟨⟨by positivity, ?_⟩, ?_⟩
  · rw [pauliZY_imprint_overlap, pauliZY_angle hg hħ (by norm_num : (4 : ℝ) ≠ 0),
      show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two, Complex.ofReal_zero]
  · intro t ht
    have h := imprint_time_ge ProbDist.uniformBit (pauliZYEnergy g) hħ ht.1 ht.2
    rwa [pauliZY_energySpread hg.le] at h

/-- At the first orthogonal imprint the joint state still has overlap `1/√2`. -/
theorem pauliZY_joint_overlap_at_imprint {g ħ : ℝ} (hg : 0 < g) (hħ : 0 < ħ) :
    overlap (ProbDist.uniformBit.prod ProbDist.uniformBit)
      (fun bi => pauliZYEnergy g bi.1 bi.2) ħ (Real.pi * ħ / (4 * g)) =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  rw [pauliZY_joint_overlap, pauliZY_angle hg hħ (by norm_num : (4 : ℝ) ≠ 0),
    Real.cos_pi_div_four]
  congr 1
  apply (div_eq_div_iff (by norm_num : (2 : ℝ) ≠ 0) (by positivity)).mpr
  rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_mul]

/-- The joint state first becomes orthogonal at `πħ/(2g)`. -/
theorem pauliZY_first_joint_orthogonality {g ħ : ℝ} (hg : 0 < g) (hħ : 0 < ħ) :
    IsLeast {t : ℝ | 0 ≤ t ∧ overlap (ProbDist.uniformBit.prod ProbDist.uniformBit)
      (fun bi => pauliZYEnergy g bi.1 bi.2) ħ t = 0} (Real.pi * ħ / (2 * g)) := by
  refine ⟨⟨by positivity, ?_⟩, ?_⟩
  · rw [pauliZY_joint_overlap, pauliZY_angle hg hħ (by norm_num : (2 : ℝ) ≠ 0),
      Real.cos_pi_div_two, Complex.ofReal_zero]
  · intro t ht
    have h := write_time_ge _ _ hħ ht.1 ht.2
    change Real.pi * ħ / (2 * jointEnergySpread ProbDist.uniformBit (pauliZYEnergy g)) ≤ t at h
    rwa [pauliZY_energySpread hg.le] at h

end PauliExample

/-- With one registrar cell per evolution to joint orthogonality, the count bound
caps the Landauer budget per unit time. Actual heat is at least that budget. -/
theorem landauer_heat_rate_le {Cell : Type*} (reg : Registration.Registrar Cell)
    (p : ProbDist ι) (E : ι → ℝ) {ħ T : ℝ}
    (hħ : 0 < ħ) (hT : 0 < T) (R : Finset Cell) (duration : Cell → ℝ)
    (ht : ∀ c ∈ R, 0 ≤ duration c) (hw : ∀ c ∈ R, overlap p E ħ (duration c) = 0)
    (hwindow : ∑ c ∈ R, duration c ≤ T) :
    reg.minHeat (R.card : ℝ) / T = reg.landauerBit * ((R.card : ℝ) / T) ∧
    reg.minHeat (R.card : ℝ) / T ≤ reg.landauerBit * (2 * energySpread p E / (Real.pi * ħ)) ∧
    reg.minHeat (R.card : ℝ) / T ≤ reg.recordHeat R / T := by
  have hprice : reg.minHeat (R.card : ℝ) / T = reg.landauerBit * ((R.card : ℝ) / T) := by
    unfold Registration.Registrar.minHeat Registration.Registrar.landauerBit
    ring
  refine ⟨hprice, ?_, ?_⟩
  · rw [hprice]
    apply mul_le_mul_of_nonneg_left _ reg.landauerBit_pos.le
    apply (div_le_iff₀ hT).mpr
    calc
      (R.card : ℝ) ≤ 2 * T * energySpread p E / (Real.pi * ħ) :=
        write_rate_le p E hħ R duration ht hw hwindow
      _ = (2 * energySpread p E / (Real.pi * ħ)) * T := by ring
  · exact div_le_div_of_nonneg_right (reg.recordHeat_ge_card_mul_landauer R) hT.le

/-- When each write saturates the one-bit floor, actual heat per time equals the price per
bit times the completed write rate. -/
theorem saturated_heat_rate_eq {Cell : Type*} (reg : Registration.Registrar Cell)
    (R : Finset Cell) (T : ℝ) (hsat : ∀ c ∈ R, reg.cellHeat c = reg.landauerBit) :
    reg.recordHeat R / T = reg.landauerBit * ((R.card : ℝ) / T) := by
  have hheat : reg.recordHeat R = (R.card : ℝ) * reg.landauerBit := by
    rw [Registration.Registrar.recordHeat]
    calc
      _ = ∑ _c ∈ R, reg.landauerBit := Finset.sum_congr rfl hsat
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hheat]
  ring

/-- Newtonian interaction energies at separations `d` and `d + dx`. -/
def newtonianEnergy (G m₁ m₂ d dx : ℝ) (b : Bool) : ℝ :=
  -G * m₁ * m₂ / (if b then d + dx else d)

/-- The positive-separation Newtonian branch gap in closed form for `dx ≥ 0`. -/
theorem newtonian_energy_gap (G m₁ m₂ : ℝ) {d dx : ℝ}
    (hd : 0 < d) (hdx : 0 ≤ dx) :
    newtonianEnergy G m₁ m₂ d dx true - newtonianEnergy G m₁ m₂ d dx false =
      G * m₁ * m₂ * dx / (d * (d + dx)) := by
  have hfar : 0 < d + dx := add_pos_of_pos_of_nonneg hd hdx
  simp only [newtonianEnergy, Bool.false_eq_true, ite_false, ite_true]
  field_simp
  ring

/-- Mean energy above a constant lower bound of the spectrum. -/
def excitationAbove (p : ProbDist ι) (E : ι → ℝ) (E₀ : ℝ) : ℝ :=
  meanEnergy p E - E₀

/-- `cos y ≥ 1 - (2/π) (y + sin y)` for `y ≥ 0`. Equality holds at `0` and at `π`. -/
private theorem ml_half_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ Real.arctan (2 / Real.pi)) :
    0 ≤ (2 / Real.pi) * Real.cos u - Real.sin u := by
  have hu_lt : u < Real.pi / 2 := lt_of_le_of_lt hu (Real.arctan_lt_pi_div_two _)
  have hmemu : u ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨lt_of_lt_of_le (neg_lt_zero.mpr (div_pos Real.pi_pos two_pos)) hu0, hu_lt⟩
  have hmema : Real.arctan (2 / Real.pi) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  have htan : Real.tan u ≤ 2 / Real.pi :=
    (Real.strictMonoOn_tan.monotoneOn hmemu hmema hu).trans_eq (Real.tan_arctan _)
  have hcos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo hmemu
  rw [show Real.sin u = Real.tan u * Real.cos u by
    rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos.ne']]
  have hprod : (2 / Real.pi) * Real.cos u - Real.tan u * Real.cos u =
      ((2 / Real.pi) - Real.tan u) * Real.cos u := by ring
  rw [hprod]
  exact mul_nonneg (sub_nonneg.mpr htan) hcos.le

private theorem ml_half_nonpos {u : ℝ} (hu : Real.arctan (2 / Real.pi) ≤ u)
    (hu_lt : u < Real.pi / 2) :
    (2 / Real.pi) * Real.cos u - Real.sin u ≤ 0 := by
  have hlow : -(Real.pi / 2) < u := lt_of_lt_of_le (Real.neg_pi_div_two_lt_arctan _) hu
  have hmemu : u ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨hlow, hu_lt⟩
  have hmema : Real.arctan (2 / Real.pi) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  have htan : 2 / Real.pi ≤ Real.tan u :=
    (Real.tan_arctan _).symm.trans_le (Real.strictMonoOn_tan.monotoneOn hmema hmemu hu)
  have hcos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo hmemu
  rw [show Real.sin u = Real.tan u * Real.cos u by
    rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos.ne']]
  have hprod : (2 / Real.pi) * Real.cos u - Real.tan u * Real.cos u =
      ((2 / Real.pi) - Real.tan u) * Real.cos u := by ring
  rw [hprod]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr htan) hcos.le

private theorem ml_deriv_factor (z : ℝ) :
    -Real.sin z + (2 / Real.pi) * (1 + Real.cos z) =
      2 * Real.cos (z / 2) * ((2 / Real.pi) * Real.cos (z / 2) - Real.sin (z / 2)) := by
  have hz : z = 2 * (z / 2) := by ring
  rw [hz, Real.sin_two_mul, Real.cos_two_mul]
  ring_nf

private theorem cos_ml_chord {y : ℝ} (hy : 0 ≤ y) :
    1 - (2 / Real.pi) * (y + Real.sin y) ≤ Real.cos y := by
  let φ := fun z : ℝ => Real.cos z - 1 + (2 / Real.pi) * (z + Real.sin z)
  let x0 := 2 * Real.arctan (2 / Real.pi)
  have hd (z : ℝ) : HasDerivAt φ (-Real.sin z + (2 / Real.pi) * (1 + Real.cos z)) z := by
    convert ((Real.hasDerivAt_cos z).sub (hasDerivAt_const z (1 : ℝ))).add
        (((hasDerivAt_id z).add (Real.hasDerivAt_sin z)).const_mul (2 / Real.pi)) using 1
    · rfl
    · ring_nf
  have hdiff : Differentiable ℝ φ := fun z => (hd z).differentiableAt
  have hx0_pos : 0 < x0 := by
    dsimp [x0]
    exact mul_pos two_pos ((Real.arctan_pos).2 (div_pos two_pos Real.pi_pos))
  have hx0_lt : x0 < Real.pi := by
    dsimp [x0]
    linarith [Real.arctan_lt_pi_div_two (2 / Real.pi)]
  have hφ0 : φ 0 = 0 := by simp [φ, Real.cos_zero, Real.sin_zero]
  have hφπ : φ Real.pi = 0 := by
    have hcancel : (2 / Real.pi) * Real.pi = 2 := by field_simp
    simp [φ, Real.cos_pi, Real.sin_pi, hcancel]
    norm_num
  have hinc : MonotoneOn φ (Set.Icc 0 x0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..) hdiff.continuous.continuousOn
      hdiff.differentiableOn
    intro z hz
    rw [(hd z).deriv, ml_deriv_factor z]
    have hz' : z ∈ Set.Icc 0 x0 := interior_subset hz
    have hhalf : z / 2 ≤ Real.arctan (2 / Real.pi) := by
      dsimp [x0] at hz'
      rw [div_le_iff₀ two_pos, mul_comm]
      exact hz'.2
    have hgap := ml_half_nonneg (u := z / 2) (div_nonneg hz'.1 two_pos.le) hhalf
    have hcos : 0 ≤ Real.cos (z / 2) :=
      (Real.cos_pos_of_mem_Ioo
        ⟨lt_of_lt_of_le (neg_lt_zero.mpr (div_pos Real.pi_pos two_pos))
            (div_nonneg hz'.1 two_pos.le),
          lt_of_le_of_lt hhalf (Real.arctan_lt_pi_div_two _)⟩).le
    nlinarith
  have hdec : AntitoneOn φ (Set.Icc x0 Real.pi) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..) hdiff.continuous.continuousOn
      hdiff.differentiableOn
    intro z hz
    rw [(hd z).deriv, ml_deriv_factor z]
    have hz' : z ∈ Set.Ioo x0 Real.pi := by rwa [interior_Icc] at hz
    have hhalf : Real.arctan (2 / Real.pi) ≤ z / 2 := by
      have hlt : 2 * Real.arctan (2 / Real.pi) < z := by simpa [x0] using hz'.1
      exact (le_div_iff₀ two_pos).2 (le_of_lt (by simpa [mul_comm] using hlt))
    have hupper : z / 2 < Real.pi / 2 := by
      have hπ : (Real.pi / 2) * 2 = Real.pi := by ring
      exact (div_lt_iff₀ two_pos).2 (by linarith [hz'.2, hπ])
    have hgap := ml_half_nonpos (u := z / 2) hhalf hupper
    have hcos : 0 ≤ Real.cos (z / 2) :=
      (Real.cos_pos_of_mem_Ioo ⟨lt_of_lt_of_le (Real.neg_pi_div_two_lt_arctan _) hhalf, hupper⟩).le
    nlinarith
  have hmid : ∀ z, Real.pi ≤ z → z ≤ 2 * Real.pi → 0 ≤ φ z := by
    intro z hzπ hz2
    let w := z - Real.pi
    have hw0 : 0 ≤ w := by dsimp [w]; linarith
    have hw1 : w ≤ Real.pi := by dsimp [w]; linarith
    let ψ := fun s : ℝ => 1 - Real.cos s + (2 / Real.pi) * s - (2 / Real.pi) * Real.sin s
    have hψd (s : ℝ) : HasDerivAt ψ
        (Real.sin s + 2 / Real.pi - (2 / Real.pi) * Real.cos s) s := by
      have h1 : HasDerivAt (fun s => (1 : ℝ) - Real.cos s) (Real.sin s) s := by
        convert (hasDerivAt_const s (1 : ℝ)).sub (Real.hasDerivAt_cos s) using 1
        ring
      have h2 : HasDerivAt (fun s => (2 / Real.pi) * s) (2 / Real.pi) s := by
        simpa [id, mul_one] using (hasDerivAt_id s).const_mul (2 / Real.pi)
      have h3 : HasDerivAt (fun s => (2 / Real.pi) * Real.sin s)
          ((2 / Real.pi) * Real.cos s) s :=
        (Real.hasDerivAt_sin s).const_mul _
      have hsum := (h1.add h2).sub h3
      convert hsum using 1
    have hψdiff : Differentiable ℝ ψ := fun s => (hψd s).differentiableAt
    have hψmono : MonotoneOn ψ (Set.Icc 0 Real.pi) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc ..) hψdiff.continuous.continuousOn
        hψdiff.differentiableOn
      intro s hs
      rw [(hψd s).deriv]
      have hs' : s ∈ Set.Icc 0 Real.pi := interior_subset hs
      have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hs'.1 hs'.2
      have hrest : 0 ≤ 2 / Real.pi - (2 / Real.pi) * Real.cos s := by
        have : 2 / Real.pi - (2 / Real.pi) * Real.cos s =
            (2 / Real.pi) * (1 - Real.cos s) := by ring
        rw [this]
        exact mul_nonneg (div_nonneg two_pos.le Real.pi_pos.le)
          (sub_nonneg.mpr (Real.cos_le_one s))
      linarith
    have hψ0 : ψ 0 = 0 := by simp [ψ, Real.cos_zero, Real.sin_zero]
    have hshift : φ z = ψ w := by
      have hyz : z = w + Real.pi := by dsimp [w]; ring
      dsimp [φ, ψ]
      rw [hyz, Real.cos_add_pi, Real.sin_add_pi]
      ring_nf
      rw [mul_inv_cancel₀ Real.pi_ne_zero]
      ring
    have hψ := hψmono (Set.mem_Icc.mpr ⟨le_rfl, Real.pi_pos.le⟩)
      (Set.mem_Icc.mpr ⟨hw0, hw1⟩) hw0
    linarith [hψ0, hshift]
  have htail : 2 * Real.pi ≤ y → 0 ≤ φ y := by
    intro hy2
    have hcos := Real.neg_one_le_cos y
    have hsin := Real.neg_one_le_sin y
    have hcoef : 0 ≤ 2 / Real.pi := div_nonneg two_pos.le Real.pi_pos.le
    have hdiv : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).2 Real.two_le_pi
    have hbase : 0 ≤ (2 / Real.pi) * (2 * Real.pi - 1) - 2 := by
      have h : (2 / Real.pi) * (2 * Real.pi - 1) - 2 = 2 - 2 / Real.pi := by field_simp; ring
      linarith
    have hgrow : (2 / Real.pi) * (2 * Real.pi - 1) - 2 ≤ (2 / Real.pi) * (y - 1) - 2 :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left (by linarith) hcoef) _
    have hcos' : -2 ≤ Real.cos y - 1 := by linarith
    have hsin' : (2 / Real.pi) * (y - 1) ≤ (2 / Real.pi) * (y + Real.sin y) :=
      mul_le_mul_of_nonneg_left (by linarith) hcoef
    dsimp [φ]
    linarith
  have hφ : 0 ≤ φ y := by
    by_cases h2 : 2 * Real.pi ≤ y
    · exact htail h2
    · have h2' : y < 2 * Real.pi := lt_of_not_ge h2
      by_cases hπ : y ≤ Real.pi
      · by_cases hx : y ≤ x0
        · have hle := hinc (Set.mem_Icc.mpr ⟨le_rfl, hx0_pos.le⟩)
            (Set.mem_Icc.mpr ⟨hy, hx⟩) hy
          linarith [hφ0]
        · have hx' : x0 ≤ y := le_of_not_ge hx
          have hle := hdec (Set.mem_Icc.mpr ⟨hx', hπ⟩)
            (Set.mem_Icc.mpr ⟨hx0_lt.le, le_rfl⟩) hπ
          linarith [hφπ]
      · exact hmid y (le_of_not_ge hπ) h2'.le
  have hdef : φ y = Real.cos y - 1 + (2 / Real.pi) * (y + Real.sin y) := rfl
  linarith


/-- Equal weights sit halfway above the lower branch. -/
theorem two_level_excitationAbove (E : Bool → ℝ) :
    excitationAbove ProbDist.uniformBit E (E false) = (E true - E false) / 2 := by
  unfold excitationAbove meanEnergy
  simp only [Fintype.sum_bool, uniformBit_prob]
  ring

/-- Orthogonality takes at least `π/2` units of action above a spectral lower bound. -/
theorem margolus_levitin_action_ge (p : ProbDist ι) (E : ι → ℝ) (E₀ : ℝ)
    (hE : ∀ i, E₀ ≤ E i) {ħ t : ℝ} (hħ : 0 < ħ) (ht : 0 ≤ t)
    (hw : overlap p E ħ t = 0) :
    Real.pi / 2 ≤ excitationAbove p E E₀ * (t / ħ) := by
  let θ := fun i => (E i - E₀) * (t / ħ)
  have hθ (i) : 0 ≤ θ i := mul_nonneg (sub_nonneg.mpr (hE i)) (div_nonneg ht hħ.le)
  have hcenter : (∑ i, (p.prob i : ℂ) * phase (θ i)) = 0 := by
    calc
      (∑ i, (p.prob i : ℂ) * phase (θ i)) =
          overlap p E ħ t * phase (-E₀ * (t / ħ)) := by
        rw [overlap, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_assoc, ← phase_add]
        congr 2
        dsimp [θ]
        ring
      _ = 0 := by rw [hw, zero_mul]
  have hcos : (∑ i, p.prob i * Real.cos (θ i)) = 0 := by
    have h := congrArg Complex.reCLM hcenter
    simpa only [map_sum, Complex.reCLM_apply, Complex.zero_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, phase_re] using h
  have hsin : (∑ i, p.prob i * Real.sin (θ i)) = 0 := by
    have h := congrArg Complex.imCLM hcenter
    simp only [map_sum, Complex.imCLM_apply, Complex.zero_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero, phase_im] at h
    simpa using (neg_eq_zero.mp (by simpa [Finset.sum_neg_distrib] using h))
  have hchord := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun i _ =>
    mul_le_mul_of_nonneg_left (cos_ml_chord (hθ i)) (p.nonneg i)
  rw [hcos] at hchord
  have hsum :
      (∑ i, p.prob i * (1 - (2 / Real.pi) * (θ i + Real.sin (θ i)))) =
        1 - (2 / Real.pi) * ∑ i, p.prob i * θ i := by
    calc
      _ = ∑ i, (p.prob i - (2 / Real.pi) * (p.prob i * (θ i + Real.sin (θ i)))) := by
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ i, p.prob i - (2 / Real.pi) * ∑ i, p.prob i * (θ i + Real.sin (θ i)) := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum]
      _ = 1 - (2 / Real.pi) * (∑ i, p.prob i * θ i + ∑ i, p.prob i * Real.sin (θ i)) := by
        have hsplit : ∑ i, p.prob i * (θ i + Real.sin (θ i)) =
            ∑ i, (p.prob i * θ i + p.prob i * Real.sin (θ i)) :=
          Finset.sum_congr rfl fun _ _ => by ring
        rw [p.sum_eq_one, hsplit, Finset.sum_add_distrib]
      _ = _ := by rw [hsin, add_zero]
  rw [hsum] at hchord
  have haction : Real.pi / 2 ≤ ∑ i, p.prob i * θ i := by
    have hcoef : 0 ≤ Real.pi / 2 := Real.pi_div_two_pos.le
    have hscaled := mul_le_mul_of_nonneg_left hchord hcoef
    have hcancel : (Real.pi / 2) * (2 / Real.pi) = 1 := by field_simp
    have hrew : (Real.pi / 2) * (1 - (2 / Real.pi) * ∑ i, p.prob i * θ i) =
        Real.pi / 2 - ∑ i, p.prob i * θ i := by
      rw [mul_sub, mul_one, ← mul_assoc, hcancel, one_mul]
    rw [hrew] at hscaled
    linarith
  have hmean : ∑ i, p.prob i * θ i = excitationAbove p E E₀ * (t / ħ) := by
    calc
      ∑ i, p.prob i * θ i = (∑ i, p.prob i * (E i - E₀)) * (t / ħ) := by
        dsimp [θ]
        have hassoc : ∀ i, p.prob i * ((E i - E₀) * (t / ħ)) =
            p.prob i * (E i - E₀) * (t / ħ) := by
          intro i; ring
        simp_rw [hassoc, ← Finset.sum_mul]
      _ = (meanEnergy p E - E₀) * (t / ħ) := by
        congr 1
        unfold meanEnergy
        have hsub : ∀ i, p.prob i * (E i - E₀) = p.prob i * E i - p.prob i * E₀ := by
          intro i; ring
        rw [Finset.sum_congr rfl fun i _ => hsub i, Finset.sum_sub_distrib, ← Finset.sum_mul,
          p.sum_eq_one, one_mul]
      _ = _ := rfl
  linarith

/-- The Margolus–Levitin orthogonality time for a finite diagonal coupling. -/
theorem margolus_levitin_time_ge (p : ProbDist ι) (E : ι → ℝ) (E₀ : ℝ)
    (hE : ∀ i, E₀ ≤ E i) {ħ t : ℝ} (hħ : 0 < ħ) (ht : 0 ≤ t)
    (hw : overlap p E ħ t = 0) :
    Real.pi * ħ / (2 * excitationAbove p E E₀) ≤ t := by
  have h := margolus_levitin_action_ge p E E₀ hE hħ ht hw
  have hexc : 0 < excitationAbove p E E₀ :=
    pos_of_mul_pos_left (Real.pi_div_two_pos.trans_le h) (div_nonneg ht hħ.le)
  rw [← mul_div_assoc, le_div_iff₀ hħ] at h
  apply (div_le_iff₀ (mul_pos two_pos hexc)).mpr
  linarith

/-- Newtonian two-branch joint orthogonality requires equal weights, so its minimum time is
`π ħ` divided by the full energy gap. -/
theorem gravitational_write_time_ge {G m₁ m₂ d dx ħ t : ℝ}
    (p : ProbDist Bool)
    (hG : 0 < G) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hd : 0 < d) (hdx : 0 < dx)
    (hħ : 0 < ħ) (ht : 0 ≤ t)
    (hw : overlap p (newtonianEnergy G m₁ m₂ d dx) ħ t = 0) :
    Real.pi * ħ / (G * m₁ * m₂ * dx / (d * (d + dx))) ≤ t := by
  have hgap := newtonian_energy_gap G m₁ m₂ hd hdx.le
  have hpos : 0 ≤ G * m₁ * m₂ * dx / (d * (d + dx)) := by positivity
  have horder : newtonianEnergy G m₁ m₂ d dx false ≤
      newtonianEnergy G m₁ m₂ d dx true := by linarith [hgap, hpos]
  have hmin : ∀ b, newtonianEnergy G m₁ m₂ d dx false ≤
      newtonianEnergy G m₁ m₂ d dx b := by
    intro b
    cases b
    · exact le_rfl
    · exact horder
  have h := margolus_levitin_time_ge p (newtonianEnergy G m₁ m₂ d dx)
    (newtonianEnergy G m₁ m₂ d dx false) hmin hħ ht hw
  rw [two_level_uniform_of_write p _ hw, two_level_excitationAbove, hgap] at h
  have hden : Real.pi * ħ / (G * m₁ * m₂ * dx / (d * (d + dx))) =
      Real.pi * ħ / (2 * ((G * m₁ * m₂ * dx / (d * (d + dx))) / 2)) := by
    field_simp
  rw [hden]
  exact h

#print axioms phase_add
#print axioms phase_norm
#print axioms phase_re
#print axioms phase_im
#print axioms cos_quadratic
#print axioms cos_ml_chord
#print axioms write_action_ge
#print axioms write_time_ge
#print axioms max_write_rate
#print axioms write_rate_le
#print axioms write_rate_le_with_boundary
#print axioms phase_without_write
#print axioms uniformBit_prob
#print axioms two_level_uniform_of_write
#print axioms two_level_energySpread
#print axioms two_level_excitationAbove
#print axioms two_level_overlap_norm
#print axioms two_level_first_write
#print axioms phase_conj
#print axioms imprintOverlap_eq_inner
#print axioms centered_second_moment_le
#print axioms branchGap_energySpread_le
#print axioms imprint_action_ge
#print axioms imprint_time_ge
#print axioms reversible_imprint_zero_heat
#print axioms completed_write_time_heat_ge
#print axioms pauliY_eigenvectors
#print axioms phase_euler
#print axioms phase_pair
#print axioms pauliZY_pointer_eq
#print axioms pauliZY_energySpread
#print axioms pauliZY_imprint_overlap
#print axioms pauliZY_imprint_overlap_eq_pointer_inner
#print axioms pauliZY_joint_overlap
#print axioms pauliZY_angle
#print axioms pauliZY_first_imprint
#print axioms pauliZY_joint_overlap_at_imprint
#print axioms pauliZY_first_joint_orthogonality
#print axioms landauer_heat_rate_le
#print axioms saturated_heat_rate_eq
#print axioms newtonian_energy_gap
#print axioms margolus_levitin_action_ge
#print axioms margolus_levitin_time_ge
#print axioms gravitational_write_time_ge

end

end Unification.WriteRate
