import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.Basic
import Unification.MeasurementAsErasure

/-!
# Excited population under repeated two-level rotations and pinches

Starting in the ground level, `n` rotations by `θ/n`, each followed by a level pinch, give
excited population `(1 - cos(θ/n)^n) / 2`. For fixed total angle `θ`, the excited population
tends to zero as the step count tends to infinity. Each pinch discards the measurement outcome.

Experimental reference: *Quantum Zeno effect*, Phys. Rev. A **41**, 2295–2300 (1990),
doi `10.1103/PhysRevA.41.2295`. For `θ = π`, the closed form specializes to
`[1 - cos(π/n)^n] / 2` (arXiv `quant-ph/9506029`, Eq. (3)). At two steps the excited
population is `1/2` and its majorant is `3/4`.
-/

namespace Unification.Anchors.QuantumZeno

open Unification.MeasurementAsErasure
open Matrix Filter

noncomputable section

/-- Each level forms its own block. Pinching preserves the level populations and sets
the off-diagonal entries to zero. -/
def levelBlocks : Fin 2 → Fin 2
  | 0 => 0
  | 1 => 1

/-- ILLUSTRATION. `levelBlocks` is the identity on `Fin 2`. -/
@[simp] theorem levelBlocks_apply (i : Fin 2) : levelBlocks i = i := by
  fin_cases i <;> rfl

/-- DEFINITION. Resonant two-level rotation by Bloch angle `φ`:
diagonal `cos(φ / 2)`, off-diagonal `-I sin(φ / 2)`. -/
def levelRotation (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j =>
    if i = j then (Real.cos (φ / 2) : ℂ)
    else -Complex.I * (Real.sin (φ / 2) : ℂ)

/-- Diagonal matrix with entries `g` and `1 - g`. It represents a state when `0 ≤ g ≤ 1`. -/
def levelDiag (g : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(g : ℂ), (1 - g : ℂ)]

/-- DEFINITION. Ground population after `k` rotate-then-pinch steps, starting
from `1`. -/
def groundAfter (φ : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
      Real.cos (φ / 2) ^ 2 * groundAfter φ k +
        Real.sin (φ / 2) ^ 2 * (1 - groundAfter φ k)

/-- DEFINITION. `n` rotations by `φ`, each followed by `pinch levelBlocks`,
from `|0⟩⟨0|`. -/
def iteratedMat (φ : ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => (basisState (0 : Fin 2)).mat
  | k + 1 => pinch levelBlocks (unitaryConj (levelRotation φ) (iteratedMat φ k))

/-- DEFINITION. Majorant `1 - cos(θ / (2n)) ^ (2n)` of the excited population.
Not the population: `piPulse_two_below_majorant` separates them at `n = 2`. -/
def zenoBound (θ : ℝ) (n : ℕ) : ℝ :=
  1 - Real.cos (θ / (2 * (n : ℝ))) ^ (2 * n)

/-- ILLUSTRATION. The excited diagonal entry is `1 - g`, by the definition of
`levelDiag`. -/
theorem levelDiag_excited (g : ℝ) : ((levelDiag g) 1 1).re = 1 - g := by
  simp [levelDiag]

/-- ILLUSTRATION. The hub ground state `basisState 0` is `levelDiag 1`. -/
theorem basis_eq_levelDiag : (basisState (0 : Fin 2)).mat = levelDiag 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [basisState, basisStateMat, levelDiag]

/-- Ground entry of one rotation of a diagonal matrix. -/
private theorem rotate_ground_entry (φ g : ℝ) :
    unitaryConj (levelRotation φ) (levelDiag g) 0 0 =
      (Real.cos (φ / 2) ^ 2 * g + Real.sin (φ / 2) ^ 2 * (1 - g) : ℂ) := by
  set c : ℂ := (Real.cos (φ / 2) : ℂ)
  set s : ℂ := (Real.sin (φ / 2) : ℂ)
  have h00 : levelRotation φ 0 0 = c := by
    unfold c
    simp [levelRotation]
  have h01 : levelRotation φ 0 1 = -Complex.I * s := by
    unfold s
    simp [levelRotation]
  have d00 : levelDiag g 0 0 = (g : ℂ) := by simp [levelDiag]
  have d01 : levelDiag g 0 1 = 0 := by simp [levelDiag]
  have d10 : levelDiag g 1 0 = 0 := by simp [levelDiag]
  have d11 : levelDiag g 1 1 = (1 - g : ℂ) := by simp [levelDiag]
  have c00 : (levelRotation φ)ᴴ 0 0 = c := by
    rw [Matrix.conjTranspose_apply, h00, Complex.star_def]
    unfold c
    rw [Complex.conj_ofReal]
  have c10 : (levelRotation φ)ᴴ 1 0 = Complex.I * s := by
    rw [Matrix.conjTranspose_apply, h01, Complex.star_def]
    simp only [map_neg, map_mul, Complex.conj_I]
    unfold s
    simp only [neg_neg, Complex.conj_ofReal]
  have ud00 : (levelRotation φ * levelDiag g) 0 0 = c * (g : ℂ) := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, h00, h01, d00, d10]
    ring
  have ud01 : (levelRotation φ * levelDiag g) 0 1 =
      (-Complex.I * s) * (1 - g : ℂ) := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, h00, h01, d01, d11]
    ring
  rw [unitaryConj, Matrix.mul_apply, Fin.sum_univ_two, ud00, ud01, c00, c10]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have halg :
      c * (g : ℂ) * c + (-Complex.I * s) * (1 - g : ℂ) * (Complex.I * s) =
        c * c * (g : ℂ) + (-(Complex.I * Complex.I)) * (s * s) * (1 - g : ℂ) := by
    ring
  rw [halg, hI]
  simp only [neg_neg, one_mul]
  ring

/-- Excited entry of one rotation of a diagonal matrix. -/
private theorem rotate_excited_entry (φ g : ℝ) :
    unitaryConj (levelRotation φ) (levelDiag g) 1 1 =
      (1 - (Real.cos (φ / 2) ^ 2 * g + Real.sin (φ / 2) ^ 2 * (1 - g)) : ℂ) := by
  set c : ℂ := (Real.cos (φ / 2) : ℂ)
  set s : ℂ := (Real.sin (φ / 2) : ℂ)
  have h10 : levelRotation φ 1 0 = -Complex.I * s := by
    unfold s
    simp [levelRotation]
  have h11 : levelRotation φ 1 1 = c := by
    unfold c
    simp [levelRotation]
  have d00 : levelDiag g 0 0 = (g : ℂ) := by simp [levelDiag]
  have d01 : levelDiag g 0 1 = 0 := by simp [levelDiag]
  have d10 : levelDiag g 1 0 = 0 := by simp [levelDiag]
  have d11 : levelDiag g 1 1 = (1 - g : ℂ) := by simp [levelDiag]
  have c01 : (levelRotation φ)ᴴ 0 1 = Complex.I * s := by
    rw [Matrix.conjTranspose_apply, h10, Complex.star_def]
    simp only [map_neg, map_mul, Complex.conj_I]
    unfold s
    simp only [neg_neg, Complex.conj_ofReal]
  have c11 : (levelRotation φ)ᴴ 1 1 = c := by
    rw [Matrix.conjTranspose_apply, h11, Complex.star_def]
    unfold c
    rw [Complex.conj_ofReal]
  have ud10 : (levelRotation φ * levelDiag g) 1 0 = (-Complex.I * s) * (g : ℂ) := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, h10, h11, d00, d10]
    ring
  have ud11 : (levelRotation φ * levelDiag g) 1 1 = c * (1 - g : ℂ) := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, h10, h11, d01, d11]
    ring
  rw [unitaryConj, Matrix.mul_apply, Fin.sum_univ_two, ud10, ud11, c01, c11]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have halg :
      (-Complex.I * s) * (g : ℂ) * (Complex.I * s) + c * (1 - g : ℂ) * c =
        (-(Complex.I * Complex.I)) * (s * s) * (g : ℂ) + c * c * (1 - g : ℂ) := by
    ring
  rw [halg, hI]
  simp only [neg_neg, one_mul]
  have hsum : c * c + s * s = 1 := by
    unfold c s
    have h : Real.cos (φ / 2) ^ 2 + Real.sin (φ / 2) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq (φ / 2)
    rw [pow_two, pow_two] at h
    exact_mod_cast h
  calc
    s * s * (g : ℂ) + c * c * (1 - g : ℂ)
        = (c * c + s * s) - (c * c * (g : ℂ) + s * s * (1 - g : ℂ)) := by ring
    _ = 1 - (c * c * (g : ℂ) + s * s * (1 - g : ℂ)) := by rw [hsum]
    _ = (1 - (Real.cos (φ / 2) ^ 2 * g + Real.sin (φ / 2) ^ 2 * (1 - g)) : ℂ) := by
        unfold c s
        push_cast
        ring

/-- Rotating `levelDiag g` by `φ` and pinching gives
`levelDiag (cos²(φ/2) · g + sin²(φ/2) · (1 - g))`. -/
theorem pinch_rotate_levelDiag (φ g : ℝ) :
    pinch levelBlocks (unitaryConj (levelRotation φ) (levelDiag g)) =
      levelDiag (Real.cos (φ / 2) ^ 2 * g + Real.sin (φ / 2) ^ 2 * (1 - g)) := by
  let g' : ℝ := Real.cos (φ / 2) ^ 2 * g + Real.sin (φ / 2) ^ 2 * (1 - g)
  ext i j
  fin_cases i <;> fin_cases j
  · change
        pinch levelBlocks (unitaryConj (levelRotation φ) (levelDiag g)) 0 0 =
          levelDiag g' 0 0
    have hpin : pinch levelBlocks (unitaryConj (levelRotation φ) (levelDiag g)) 0 0 =
        unitaryConj (levelRotation φ) (levelDiag g) 0 0 := by
      simp [pinch_apply, levelBlocks]
    rw [hpin, rotate_ground_entry]
    simp [levelDiag, g']
  · simp [pinch_apply, levelBlocks, levelDiag]
  · simp [pinch_apply, levelBlocks, levelDiag]
  · change
        pinch levelBlocks (unitaryConj (levelRotation φ) (levelDiag g)) 1 1 =
          levelDiag g' 1 1
    have hpin : pinch levelBlocks (unitaryConj (levelRotation φ) (levelDiag g)) 1 1 =
        unitaryConj (levelRotation φ) (levelDiag g) 1 1 := by
      simp [pinch_apply, levelBlocks]
    rw [hpin, rotate_excited_entry]
    simp [levelDiag, g']

/-- PROVED. `iteratedMat` stays on `levelDiag`, with ground population
`groundAfter`. -/
theorem iteratedMat_eq (φ : ℝ) (k : ℕ) :
    iteratedMat φ k = levelDiag (groundAfter φ k) := by
  induction k with
  | zero =>
      simpa [iteratedMat, groundAfter] using basis_eq_levelDiag
  | succ k ih =>
      rw [iteratedMat, ih, groundAfter, pinch_rotate_levelDiag]

/-- Every iterate is diagonal in the level basis. The initial basis state is diagonal,
and each subsequent step ends with `pinch levelBlocks`. -/
theorem iterated_isBlockDiagonal (φ : ℝ) (k : ℕ) :
    IsBlockDiagonal levelBlocks (iteratedMat φ k) := by
  cases k with
  | zero =>
      rw [iteratedMat, basis_eq_levelDiag]
      intro i j hij
      have hij' : i ≠ j := by simpa [levelBlocks_apply] using hij
      simp [levelDiag, hij']
  | succ k =>
      simpa [iteratedMat] using pinch_isBlockDiagonal levelBlocks
        (unitaryConj (levelRotation φ) (iteratedMat φ k))

/-- PROVED. The ground population stays inside `[0, 1]`. -/
theorem groundAfter_mem_Icc (φ : ℝ) (k : ℕ) :
    0 ≤ groundAfter φ k ∧ groundAfter φ k ≤ 1 := by
  induction k with
  | zero => simp [groundAfter]
  | succ k ih =>
      simp only [groundAfter]
      have hc : 0 ≤ Real.cos (φ / 2) ^ 2 := sq_nonneg _
      have hs : 0 ≤ Real.sin (φ / 2) ^ 2 := sq_nonneg _
      have hsum : Real.cos (φ / 2) ^ 2 + Real.sin (φ / 2) ^ 2 = 1 := by
        simpa [pow_two] using Real.cos_sq_add_sin_sq (φ / 2)
      constructor <;> nlinarith

/-- PROVED. The ground population stays at least the pure-survival factor
`cos(φ/2) ^ (2k)`. This is the step that makes `zenoBound` a majorant. -/
theorem groundAfter_ge_cosPow (φ : ℝ) (k : ℕ) :
    Real.cos (φ / 2) ^ (2 * k) ≤ groundAfter φ k := by
  induction k with
  | zero => simp [groundAfter]
  | succ k ih =>
      have hc : 0 ≤ Real.cos (φ / 2) ^ 2 := sq_nonneg _
      have hg : groundAfter φ k ≤ 1 := (groundAfter_mem_Icc φ k).2
      have hstep : Real.cos (φ / 2) ^ 2 * groundAfter φ k ≤ groundAfter φ (k + 1) := by
        simp only [groundAfter]
        have hs : 0 ≤ Real.sin (φ / 2) ^ 2 * (1 - groundAfter φ k) :=
          mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hg)
        linarith
      calc
        Real.cos (φ / 2) ^ (2 * (k + 1))
            = Real.cos (φ / 2) ^ (2 * k + 2) := by rw [Nat.mul_succ]
        _ = Real.cos (φ / 2) ^ (2 * k) * Real.cos (φ / 2) ^ 2 := by rw [pow_add]
        _ = Real.cos (φ / 2) ^ 2 * Real.cos (φ / 2) ^ (2 * k) := by ring
        _ ≤ Real.cos (φ / 2) ^ 2 * groundAfter φ k :=
              mul_le_mul_of_nonneg_left ih hc
        _ ≤ groundAfter φ (k + 1) := hstep

/-- PROVED. The recurrence closes: `groundAfter φ k = (1/2) (1 + cos φ ^ k)`. -/
theorem groundAfter_closed (φ : ℝ) (k : ℕ) :
    groundAfter φ k = (1 / 2) * (1 + Real.cos φ ^ k) := by
  induction k with
  | zero =>
      simp [groundAfter]
      ring
  | succ k ih =>
      have hdouble : 2 * (φ / 2) = φ := by ring
      have hcos2 : Real.cos (φ / 2) ^ 2 = (1 + Real.cos φ) / 2 := by
        rw [Real.cos_sq, hdouble]
        ring
      have hsin : Real.sin (φ / 2) ^ 2 = (1 - Real.cos φ) / 2 := by
        have h := Real.cos_two_mul_eq_one_sub (φ / 2)
        rw [hdouble] at h
        linarith
      simp only [groundAfter]
      rw [ih, hcos2, hsin]
      ring

/-- Starting from `basisState 0`, `n` rotate-then-pinch steps at angle `θ/n` give an
excited diagonal entry with real part `(1/2) * (1 - cos(θ/n)^n)`. -/
theorem transition_eq_closedForm (θ : ℝ) (n : ℕ) :
    ((iteratedMat (θ / (n : ℝ)) n) 1 1).re =
      (1 / 2) * (1 - Real.cos (θ / (n : ℝ)) ^ n) := by
  rw [iteratedMat_eq, levelDiag_excited, groundAfter_closed]
  ring

/-- At total angle `π` and two steps, the population majorant equals `3/4`. -/
theorem zenoBound_pi_two : zenoBound Real.pi 2 = 3 / 4 := by
  have hpow : Real.cos (Real.pi / 4) ^ (2 * 2) = 1 / 4 := by
    rw [show (2 * 2 : ℕ) = 4 from rfl, Real.cos_pi_div_four]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
    calc
      (Real.sqrt 2 / 2) ^ 4 = Real.sqrt 2 ^ 4 / 2 ^ 4 := by ring
      _ = (Real.sqrt 2 ^ 2) ^ 2 / 16 := by ring
      _ = 2 ^ 2 / 16 := by rw [hsq]
      _ = 1 / 4 := by norm_num
  have hangle : Real.pi / (2 * ((2 : ℕ) : ℝ)) = Real.pi / 4 := by ring
  unfold zenoBound
  rw [hangle, hpow]
  norm_num

/-- At total angle `π` and two steps, the excited population is `1/2` and is strictly
below `zenoBound Real.pi 2`. -/
theorem piPulse_two_below_majorant :
    ((iteratedMat (Real.pi / (2 : ℝ)) 2) 1 1).re = 1 / 2 ∧
      (1 / 2 : ℝ) < zenoBound Real.pi 2 := by
  refine ⟨?_, ?_⟩
  · have h := transition_eq_closedForm Real.pi 2
    simp only [Nat.cast_ofNat, Real.cos_pi_div_two, pow_two, mul_zero, sub_zero, mul_one] at h
    exact h
  · rw [zenoBound_pi_two]
    norm_num

/-- The angle `θ / (2(n+1))` tends to `0`. -/
private theorem angle_tendsto_zero (θ : ℝ) :
    Tendsto (fun n : ℕ => θ / (2 * ((n : ℝ) + 1))) atTop (nhds 0) := by
  have hden : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
    hden.inv_tendsto_atTop
  have hmul : Tendsto (fun n : ℕ => (θ / 2) * ((n : ℝ) + 1)⁻¹) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hinv : Tendsto _ atTop (nhds ((θ / 2) * 0)))
  refine hmul.congr fun n => ?_
  field_simp

/-- PROVED. The majorant `zenoBound θ (n + 1)` tends to `0`. This is the
ceiling in the squeeze for the closed form, not the population itself. -/
theorem zenoBound_tendsto_zero (θ : ℝ) :
    Tendsto (fun n : ℕ => zenoBound θ (n + 1)) atTop (nhds 0) := by
  let a : ℕ → ℝ := fun n => θ / (2 * ((n : ℝ) + 1))
  have ha : Tendsto a atTop (nhds 0) := angle_tendsto_zero θ
  have haSq : Tendsto (fun n => a n ^ 2) atTop (nhds 0) := by
    have hcomp := ((continuous_pow 2).tendsto (0 : ℝ)).comp ha
    have hfun : ((fun x : ℝ => x ^ 2) ∘ a) = fun n => a n ^ 2 := by
      ext n; rfl
    rw [hfun] at hcomp
    simpa using hcomp
  have ha2 : Tendsto (fun n => a n ^ 2 / 2) atTop (nhds 0) := by
    have hmul : Tendsto (fun n => (1 / 2) * a n ^ 2) atTop (nhds ((1 / 2) * 0)) :=
      tendsto_const_nhds.mul haSq
    simp only [one_div, mul_zero] at hmul
    refine hmul.congr fun n => ?_
    ring
  have hbase : ∀ᶠ n in atTop, (1 / 2 : ℝ) < 1 - a n ^ 2 / 2 := by
    have hlt : ∀ᶠ t in nhds (0 : ℝ), t < (1 / 2 : ℝ) := eventually_lt_nhds (by norm_num)
    filter_upwards [ha2.eventually hlt] with n hn
    linarith
  have hcosPos : ∀ᶠ n in atTop, 0 < Real.cos (a n) := by
    filter_upwards [hbase] with n hn
    exact lt_of_lt_of_le (by linarith : (0 : ℝ) < 1 - a n ^ 2 / 2)
      (Real.one_sub_sq_div_two_le_cos (x := a n))
  let L : ℕ → ℝ := fun n => (2 * ((n : ℝ) + 1)) * Real.log (Real.cos (a n))
  let lower : ℕ → ℝ := fun n =>
    (2 * ((n : ℝ) + 1)) * (-(a n ^ 2 / 2) / (1 - a n ^ 2 / 2))
  have hLower : Tendsto lower atTop (nhds 0) := by
    have hden : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
      hden.inv_tendsto_atTop
    have hnum0 : Tendsto (fun n : ℕ => (θ ^ 2 / 4) * ((n : ℝ) + 1)⁻¹) atTop
        (nhds ((θ ^ 2 / 4) * 0)) :=
      tendsto_const_nhds.mul hinv
    have hnum : Tendsto (fun n : ℕ => θ ^ 2 / (4 * ((n : ℝ) + 1))) atTop (nhds 0) := by
      simp only [mul_zero] at hnum0
      refine hnum0.congr fun n => ?_
      field_simp
    have hb : Tendsto (fun n : ℕ => 1 - a n ^ 2 / 2) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub ha2
    have hb' : Tendsto (fun n : ℕ => 1 - a n ^ 2 / 2) atTop (nhds 1) := by
      simpa using hb
    have hinvb : Tendsto (fun n => (1 - a n ^ 2 / 2)⁻¹) atTop (nhds ((1 : ℝ)⁻¹)) :=
      hb'.inv₀ one_ne_zero
    have hquot : Tendsto (fun k : ℕ =>
        (θ ^ 2 / (4 * ((k : ℝ) + 1))) * (1 - a k ^ 2 / 2)⁻¹) atTop (nhds 0) := by
      simpa using (hnum.mul hinvb : Tendsto _ atTop (nhds (0 * (1 : ℝ)⁻¹)))
    have hneg : Tendsto (fun k : ℕ =>
        -((θ ^ 2 / (4 * ((k : ℝ) + 1))) * (1 - a k ^ 2 / 2)⁻¹)) atTop (nhds 0) := by
      simpa using hquot.neg
    refine hneg.congr' ?_
    filter_upwards [hbase] with n hn
    have hbpos : 1 - a n ^ 2 / 2 ≠ 0 := by linarith
    have hmpos : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [lower, a]
    field_simp [hbpos, hmpos]
    ring
  have hL : Tendsto L atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower tendsto_const_nhds ?_ ?_
    · filter_upwards [hbase, hcosPos] with n hbpos hcpos
      have hb_le_cos : 1 - a n ^ 2 / 2 ≤ Real.cos (a n) :=
        Real.one_sub_sq_div_two_le_cos (x := a n)
      have hbpos' : 0 < 1 - a n ^ 2 / 2 := by linarith
      have hinvLe : (Real.cos (a n))⁻¹ ≤ (1 - a n ^ 2 / 2)⁻¹ :=
        inv_anti₀ hbpos' hb_le_cos
      have hlog : -(a n ^ 2 / 2) / (1 - a n ^ 2 / 2) ≤ Real.log (Real.cos (a n)) := by
        set b : ℝ := 1 - a n ^ 2 / 2
        have hbne : b ≠ 0 := hbpos'.ne'
        have hchain : 1 - (Real.cos (a n))⁻¹ ≤ Real.log (Real.cos (a n)) :=
          Real.one_sub_inv_le_log_of_pos hcpos
        have hdiff : 1 - b⁻¹ ≤ 1 - (Real.cos (a n))⁻¹ := by
          dsimp [b] at hinvLe
          linarith
        have hrewrite : 1 - b⁻¹ = -(a n ^ 2 / 2) / b := by
          have hbsub : b - 1 = -(a n ^ 2 / 2) := by
            dsimp [b]
            ring
          calc
            1 - b⁻¹ = b * b⁻¹ - b⁻¹ := by rw [mul_inv_cancel₀ hbne]
            _ = (b - 1) * b⁻¹ := by ring
            _ = -(a n ^ 2 / 2) * b⁻¹ := by rw [hbsub]
            _ = -(a n ^ 2 / 2) / b := by
                rw [div_eq_mul_inv]
                rfl
        linarith
      have hmul : 0 ≤ 2 * ((n : ℝ) + 1) := by positivity
      simpa [L, lower] using mul_le_mul_of_nonneg_left hlog hmul
    · filter_upwards [hcosPos] with n hcpos
      have hlog : Real.log (Real.cos (a n)) ≤ 0 :=
        Real.log_nonpos hcpos.le (Real.cos_le_one _)
      have hmul : 0 ≤ 2 * ((n : ℝ) + 1) := by positivity
      simpa [L] using mul_nonpos_of_nonneg_of_nonpos hmul hlog
  have hexp : Tendsto (fun n => Real.exp (L n)) atTop (nhds 1) := by
    have hcomp := (Real.continuous_exp.tendsto (0 : ℝ)).comp hL
    have hfun : (Real.exp ∘ L) = fun n => Real.exp (L n) := by
      ext n; rfl
    rw [hfun] at hcomp
    simpa using hcomp
  have hpow : Tendsto (fun n => Real.cos (a n) ^ (2 * (n + 1))) atTop (nhds 1) := by
    refine hexp.congr' ?_
    filter_upwards [hcosPos] with n hcpos
    have hcoe : L n = ↑(2 * (n + 1)) * Real.log (Real.cos (a n)) := by
      simp only [L, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    rw [hcoe, Real.exp_nat_mul, Real.exp_log hcpos]
  have hsub : Tendsto (fun n => (1 : ℝ) - Real.cos (a n) ^ (2 * (n + 1))) atTop
      (nhds (1 - 1)) :=
    tendsto_const_nhds.sub hpow
  have hsub0 : Tendsto (fun n => (1 : ℝ) - Real.cos (a n) ^ (2 * (n + 1))) atTop (nhds 0) := by
    simpa using hsub
  refine hsub0.congr fun n => ?_
  simp [zenoBound, a]

/-- PROVED. The closed form `(1/2) (1 - cos(θ/(n+1)) ^ (n+1))` tends to `0`,
by the squeeze `0 ≤` that form `≤ zenoBound θ (n+1)`. -/
theorem closedForm_tendsto_zero (θ : ℝ) :
    Tendsto (fun n : ℕ =>
        (1 / 2) * (1 - Real.cos (θ / ((n + 1 : ℕ) : ℝ)) ^ (n + 1))) atTop (nhds 0) := by
  refine squeeze_zero (fun n => ?_) (fun n => ?_) (zenoBound_tendsto_zero θ)
  · have hpop := transition_eq_closedForm θ (n + 1)
    rw [← hpop, iteratedMat_eq, levelDiag_excited]
    linarith [(groundAfter_mem_Icc (θ / ((n + 1 : ℕ) : ℝ)) (n + 1)).2]
  · have hpop := transition_eq_closedForm θ (n + 1)
    rw [← hpop, iteratedMat_eq, levelDiag_excited, zenoBound]
    have hhalf : (θ / ((n + 1 : ℕ) : ℝ)) / 2 =
        θ / (2 * ((n + 1 : ℕ) : ℝ)) := by field_simp
    rw [← hhalf]
    linarith [groundAfter_ge_cosPow (θ / ((n + 1 : ℕ) : ℝ)) (n + 1)]

@[deprecated closedForm_tendsto_zero (since := "2026-12-11")]
alias transition_tendsto_zero := closedForm_tendsto_zero

/-- At fixed total angle `θ`, the excited population of the matrix iterate tends to zero. -/
theorem iteratedMat_excited_tendsto_zero (θ : ℝ) :
    Tendsto (fun n : ℕ => ((iteratedMat (θ / ((n + 1 : ℕ) : ℝ)) (n + 1)) 1 1).re)
      atTop (nhds 0) := by
  simpa only [transition_eq_closedForm] using closedForm_tendsto_zero θ

end

end Unification.Anchors.QuantumZeno

#print axioms Unification.Anchors.QuantumZeno.pinch_rotate_levelDiag
#print axioms Unification.Anchors.QuantumZeno.iterated_isBlockDiagonal
#print axioms Unification.Anchors.QuantumZeno.groundAfter_closed
#print axioms Unification.Anchors.QuantumZeno.transition_eq_closedForm
#print axioms Unification.Anchors.QuantumZeno.piPulse_two_below_majorant
#print axioms Unification.Anchors.QuantumZeno.zenoBound_tendsto_zero
#print axioms Unification.Anchors.QuantumZeno.closedForm_tendsto_zero
#print axioms Unification.Anchors.QuantumZeno.zenoBound_pi_two
#print axioms Unification.Anchors.QuantumZeno.iteratedMat_excited_tendsto_zero
