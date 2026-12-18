import Unification.Geometry.FrameRegion
import Unification.Geometry.ConformallyFlat

/-!
# An orthonormal frame field from the metric: smooth Gram–Schmidt

`Geometry/FrameRegion.lean` takes an orthonormal frame field `E` (`Eᵀ g E = η` on all of `ℝᵈ`) as
data. Here its existence is proved from the metric's components, for every metric in a class stated
as pointwise inequalities on the components, by Gram–Schmidt on the coordinate basis `∂₀, ∂₁, …` in
that order; `frameField` is a frame field chosen from that existence statement.

**The class** (`TimeSplit`, on `ℝ^{n+1}`; `x⁰` is a coordinate label): at every point `g₀₀ < 0`
(`∂₀` is `g`-timelike), and the Schur complement
`S_{kl} = g_{kl} − g_{k0} g_{0l} / g₀₀` (`k, l ≥ 1`) is positive definite:
`∑_{k,l} v_k S_{kl} v_l > 0` for every nonzero `v` on the directions `∂₁, …, ∂ₙ`. It contains every metric with `g₀₀ < 0`
and positive definite block `g_{kl}`, `k, l ≥ 1` (`TimeSplit.of_spatial`, since `S = g_{kl} + b bᵀ/|g₀₀|`
there), and every diagonal metric `diag(−e^{2f₀}, e^{2f₁}, …)` (`diag_timeSplit`).

**The construction.** One step (`stepMat`): the first column is `e₀/√|h₀₀|`; column `j + 1` is the
`j`-th column of a frame of `S`, shifted to indices `≥ 1`, minus its `h`-projection on `e₀`. Then
`Lᵀ h L` is `diag(sign h₀₀, L'ᵀ S L')` (`step_apply`, pure algebra). Smoothness is proved from the
smoothness of the components: division by the nowhere-zero `h₀₀` and `1/√` of a positive smooth
function. Induction on the size gives a smooth Cholesky frame for every smooth positive definite
family (`cholesky`); one Lorentzian step on top gives `Lᵀ g L = η` (`lorentz`).

**THEOREMS.**
* `step_apply`, `qf_schur`, `qf_cons`, `schur_pos_of_pos`, `schur_pos_of_neg`: the Gram–Schmidt
  step and the positivity of the Schur complement.
* `cholesky`: every smooth family of symmetric positive definite matrices on a normed space has a
  smooth `L` with `Lᵀ h L = 1`.
* `lorentz`: every smooth symmetric family with `h₀₀ < 0` and positive definite Schur complement
  has a smooth `L` with `Lᵀ h L = η`.
* `frameField`: a `FrameRegion.FrameField` for every metric in `TimeSplit`, chosen from the existence
  proved by Gram–Schmidt (`lorentz`); no hypothesis beyond the class. The Lean statement does not
  record that the chosen frame is the Gram–Schmidt one.
* `coord_clausius_iff_einstein`: for any metric on `ℝᵈ`, `d ≥ 3`, with a frame field and any smooth symmetric
  coordinate tensor `T` with `∇^a T_{ab} = 0`, Clausius with `δA` along the first-order equilibrium
  congruences `jetCongruence` of every nonzero `g`-null vector at every point ⇔
  `Ric − ½ R g + Λ g = (2π/ħη) T` for some `Λ`. Every object in the statement is a coordinate
  object; the frame enters only the proof (`einstein_frame_iff`).
* `split_clausius_iff_einstein`: the same for every metric in `TimeSplit`, with no frame anywhere.
* `diagMetric`, `diagMetric_const`, `diag_not_conformal`, `diag_timeSplit`: diagonal metrics; with
  equal exponents they are `e^{2φ} η`; with `f₀ ≠ f_i` at one point they are not of the form
  `e^{2φ} η` in the chart; all are in `TimeSplit`.
* `staticMetric`, `static_timeSplit`, `static_not_conformal`: `g = −e^{|x|²} (dx⁰)² + ∑ (dx^i)²`
  (`|x|²` the coordinate radius squared on `x¹, …, xⁿ`; the components do not depend on `x⁰`) is in `TimeSplit` and, for `n ≥ 1`, not of the form
  `e^{2φ} η` in the chart.

**NOT SHOWN.** A frame field for a metric outside `TimeSplit` (for example a Lorentzian metric
with `g₀₀ ≥ 0` somewhere, where `∂₀` is not timelike). A frame field on an open `U ⊊ ℝᵈ`.
-/

namespace Unification.Geometry.FrameGramSchmidt

open Matrix
open scoped ContDiff

noncomputable section

variable {n : ℕ}

/-- The Schur complement `H − b bᵀ / a` of the `(0,0)` entry. -/
def schur (h : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun k l => h k.succ l.succ - h k.succ 0 * h 0 l.succ / h 0 0

/-- One Gram–Schmidt step: first column `s e₀`, column `j + 1` is `L'_j` shifted down, minus
its `h`-projection on `e₀`. -/
def stepMat (s : ℝ) (h : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (L' : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun r c => Fin.cases (motive := fun _ => ℝ)
    (Fin.cases (motive := fun _ => ℝ) s (fun _ => 0) r)
    (fun j => Fin.cases (motive := fun _ => ℝ) (-(∑ k, h 0 k.succ * L' k j) / h 0 0)
      (fun k => L' k j) r) c

@[simp] theorem stepMat_zero_zero (s : ℝ) (h) (L' : Matrix (Fin n) (Fin n) ℝ) :
    stepMat s h L' 0 0 = s := rfl
@[simp] theorem stepMat_succ_zero (s : ℝ) (h) (L' : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    stepMat s h L' k.succ 0 = 0 := rfl
@[simp] theorem stepMat_zero_succ (s : ℝ) (h) (L' : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    stepMat s h L' 0 j.succ = -(∑ k, h 0 k.succ * L' k j) / h 0 0 := rfl
@[simp] theorem stepMat_succ_succ (s : ℝ) (h) (L' : Matrix (Fin n) (Fin n) ℝ) (k j : Fin n) :
    stepMat s h L' k.succ j.succ = L' k j := rfl

/-- **THEOREM** (one Gram–Schmidt step, algebra). If `h` is symmetric, `h₀₀ ≠ 0` and
`s² h₀₀ = ε`, then `Lᵀ h L` has `ε` at `(0,0)`, zeros in the rest of row and column `0`, and the
block `L'ᵀ S L'` with `S` the Schur complement. -/
theorem step_apply (s ε : ℝ) (h : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hsym : h.IsSymm)
    (ha : h 0 0 ≠ 0) (hs : s * s * h 0 0 = ε) (L' : Matrix (Fin n) (Fin n) ℝ) :
    (stepMat s h L')ᵀ * h * stepMat s h L' =
      fun r c => Fin.cases (motive := fun _ => ℝ)
        (Fin.cases (motive := fun _ => ℝ) ε (fun _ => 0) r)
        (fun j => Fin.cases (motive := fun _ => ℝ) 0
          (fun i => (L'ᵀ * schur h * L') i j) r) c := by
  have hsy : ∀ a b, h a b = h b a := fun a b => hsym.apply b a
  ext r c
  refine Fin.cases ?_ (fun i => ?_) r <;> refine Fin.cases ?_ (fun j => ?_) c <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, stepMat, Fin.cases_zero,
      Fin.cases_succ, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  · linarith [hs]
  · have e : ∑ k, s * h 0 k.succ * L' k j = s * ∑ k, h 0 k.succ * L' k j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e]; field_simp; ring
  · have hb : ∑ k, L' k i * h k.succ 0 = ∑ k, h 0 k.succ * L' k i :=
      Finset.sum_congr rfl fun k _ => by rw [hsy k.succ 0, mul_comm]
    rw [hb]; field_simp; ring
  · have hb : ∑ k, L' k i * h k.succ 0 = ∑ k, h 0 k.succ * L' k i :=
      Finset.sum_congr rfl fun k _ => by rw [hsy k.succ 0, mul_comm]
    have h0 : (-∑ k, h 0 k.succ * L' k i) / h 0 0 * h 0 0 + ∑ k, L' k i * h k.succ 0 = 0 := by
      rw [hb]; field_simp; ring
    rw [h0, zero_mul, zero_add]
    set βi := ∑ k, h 0 k.succ * L' k i
    set βj := ∑ k, h 0 k.succ * L' k j
    have eA : ∑ l, (-βi / h 0 0 * h 0 l.succ + ∑ k, L' k i * h k.succ l.succ) * L' l j =
        -βi / h 0 0 * βj + ∑ l, ∑ k, L' k i * h k.succ l.succ * L' l j := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, βj, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    have eB : ∑ l, (∑ k, L' k i * schur h k l) * L' l j =
        ∑ l, ∑ k, L' k i * h k.succ l.succ * L' l j - βi * βj / h 0 0 := by
      have e2 : βi * βj / h 0 0 =
          ∑ l, ∑ k, L' k i * (h k.succ 0 * h 0 l.succ / h 0 0) * L' l j := by
        rw [← hb, Finset.sum_mul_sum]
        simp only [Finset.sum_div]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
        field_simp
      rw [e2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [schur]; ring
    rw [eA, eB]; field_simp; ring

/-! ## Positive forms and the Schur complement -/

/-- The quadratic form `vᵀ h v` as a double sum. -/
def qf (h : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ := ∑ k, ∑ l, v k * h k l * v l

/-- **DEFINITION**. `h` is positive definite: `vᵀ h v > 0` for every `v ≠ 0`. -/
def PosForm (h : Matrix (Fin n) (Fin n) ℝ) : Prop := ∀ v : Fin n → ℝ, v ≠ 0 → 0 < qf h v

/-- **THEOREM**. `vᵀ S v = vᵀ H v − (b·v)²/h₀₀` with `H` the block of indices `≥ 1` and
`b_k = h_{0,k+1}`. -/
theorem qf_schur (h : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (v : Fin n → ℝ) :
    qf (schur h) v = qf (fun k l => h k.succ l.succ) v -
      (∑ k, h k.succ 0 * v k) * (∑ l, h 0 l.succ * v l) / h 0 0 := by
  unfold qf schur
  rw [Finset.sum_mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- **THEOREM**. The form of `h` on `(t, v)` is `h₀₀ t² + t (b·v + vᵀ b) + vᵀ H v`. -/
theorem qf_cons (h : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (t : ℝ) (v : Fin n → ℝ) :
    qf h (Fin.cons t v) = h 0 0 * t * t + t * (∑ l, h 0 l.succ * v l) +
      (∑ k, h k.succ 0 * v k) * t + qf (fun k l => h k.succ l.succ) v := by
  unfold qf
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib]
  have e1 : ∑ l, t * h 0 l.succ * v l = t * ∑ l, h 0 l.succ * v l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have e2 : ∑ k, v k * h k.succ 0 * t = (∑ k, h k.succ 0 * v k) * t := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e1, e2]; ring

/-- **THEOREM**. For symmetric positive definite `h`, `h₀₀ > 0` and the Schur complement is
positive definite. -/
theorem schur_pos_of_pos (h : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hsym : h.IsSymm)
    (hp : PosForm h) : 0 < h 0 0 ∧ PosForm (schur h) := by
  have hsy : ∀ a b, h a b = h b a := fun a b => hsym.apply b a
  have ha : 0 < h 0 0 := by
    have := hp (Fin.cons 1 0) (fun e => by simpa using congrFun e 0)
    rw [qf_cons] at this
    simpa [qf] using this
  refine ⟨ha, fun v hv => ?_⟩
  set β := ∑ l, h 0 l.succ * v l
  have hb : ∑ k, h k.succ 0 * v k = β := Finset.sum_congr rfl fun k _ => by rw [hsy]
  have hw : (Fin.cons (-β / h 0 0) v : Fin (n + 1) → ℝ) ≠ 0 := fun e =>
    hv (funext fun k => by simpa using congrFun e k.succ)
  have := hp _ hw
  rw [qf_cons, hb] at this
  rw [qf_schur, hb]
  have e : h 0 0 * (-β / h 0 0) * (-β / h 0 0) + -β / h 0 0 * β + β * (-β / h 0 0) =
      -(β * β / h 0 0) := by field_simp; ring
  linarith

/-- **THEOREM**. If `h₀₀ < 0` and the block `H` of indices `≥ 1` is positive definite, the Schur
complement is positive definite: `vᵀ S v = vᵀ H v + (b·v)²/|h₀₀| ≥ vᵀ H v`. -/
theorem schur_pos_of_neg (h : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hsym : h.IsSymm)
    (ha : h 0 0 < 0) (hH : PosForm (fun k l => h k.succ l.succ)) : PosForm (schur h) := by
  have hsy : ∀ a b, h a b = h b a := fun a b => hsym.apply b a
  intro v hv
  have hb : ∑ k, h k.succ 0 * v k = ∑ l, h 0 l.succ * v l :=
    Finset.sum_congr rfl fun k _ => by rw [hsy]
  rw [qf_schur, hb]
  have h1 := hH v hv
  have h2 : (∑ l, h 0 l.succ * v l) * (∑ l, h 0 l.succ * v l) / h 0 0 ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) ha.le
  linarith

/-! ## Smooth families -/

section Smooth

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Every entry of the matrix family is smooth. -/
def SmoothEntries {m : ℕ} (h : X → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ a b, ContDiff ℝ ∞ fun x => h x a b

theorem smooth_schur (h : X → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hs : SmoothEntries h)
    (ha : ∀ x, h x 0 0 ≠ 0) : SmoothEntries fun x => schur (h x) := fun _ _ =>
  (hs _ _).sub (((hs _ _).mul (hs _ _)).div (hs _ _) ha)

theorem smooth_stepMat (s : X → ℝ) (hs' : ContDiff ℝ ∞ s) (h : X → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hs : SmoothEntries h) (ha : ∀ x, h x 0 0 ≠ 0) (L' : X → Matrix (Fin n) (Fin n) ℝ)
    (hL : SmoothEntries L') : SmoothEntries fun x => stepMat (s x) (h x) (L' x) := by
  intro r c
  refine Fin.cases ?_ (fun i => ?_) r <;> refine Fin.cases ?_ (fun j => ?_) c <;>
    simp only [stepMat, Fin.cases_zero, Fin.cases_succ]
  · exact hs'
  · exact ((ContDiff.sum fun k _ => (hs _ _).mul (hL k j)).neg).div (hs _ _) ha
  · exact contDiff_const
  · exact hL i j

theorem symm_schur (h : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hsym : h.IsSymm) :
    (schur h).IsSymm := by
  have hsy : ∀ a b, h a b = h b a := fun a b => hsym.apply b a
  ext k l
  simp only [Matrix.transpose_apply, schur, hsy l.succ k.succ, hsy l.succ 0, hsy 0 k.succ]
  ring

/-- **THEOREM** (smooth Cholesky / Gram–Schmidt). Every smooth family of symmetric positive
definite matrices on a normed space has a smooth family `L` with `Lᵀ h L = 1`. -/
theorem cholesky : ∀ (n : ℕ) (h : X → Matrix (Fin n) (Fin n) ℝ), SmoothEntries h →
    (∀ x, (h x).IsSymm) → (∀ x, PosForm (h x)) →
    ∃ L : X → Matrix (Fin n) (Fin n) ℝ, SmoothEntries L ∧ ∀ x, (L x)ᵀ * h x * L x = 1
  | 0, _, _, _, _ => ⟨fun _ => 1, fun a => a.elim0, fun _ => Matrix.ext fun a => a.elim0⟩
  | n + 1, h, hs, hsym, hp => by
    have ha : ∀ x, 0 < h x 0 0 := fun x => (schur_pos_of_pos _ (hsym x) (hp x)).1
    obtain ⟨L', hL', hL'1⟩ := cholesky n (fun x => schur (h x))
      (smooth_schur h hs fun x => (ha x).ne') (fun x => symm_schur _ (hsym x))
      (fun x => (schur_pos_of_pos _ (hsym x) (hp x)).2)
    let s : X → ℝ := fun x => (Real.sqrt (h x 0 0))⁻¹
    have hsq : ∀ x, s x * s x * h x 0 0 = 1 := fun x => by
      have := Real.mul_self_sqrt (ha x).le
      have := Real.sqrt_pos.mpr (ha x)
      simp only [s]; field_simp; linarith
    have hs' : ContDiff ℝ ∞ s :=
      ((hs 0 0).sqrt fun x => (ha x).ne').inv fun x => (Real.sqrt_pos.mpr (ha x)).ne'
    refine ⟨fun x => stepMat (s x) (h x) (L' x),
      smooth_stepMat s hs' h hs (fun x => (ha x).ne') L' hL', fun x => ?_⟩
    rw [step_apply (s x) 1 (h x) (hsym x) (ha x).ne' (hsq x), hL'1 x]
    ext r c
    refine Fin.cases ?_ (fun i => ?_) r <;> refine Fin.cases ?_ (fun j => ?_) c <;>
      simp [Matrix.one_apply, Fin.succ_ne_zero, Fin.succ_inj, (Fin.succ_ne_zero _).symm]

/-- **THEOREM** (smooth Lorentzian Gram–Schmidt). A smooth family of symmetric matrices with
`h₀₀ < 0` and positive definite Schur complement `S = H − b bᵀ/h₀₀` has a smooth family `L` with
`Lᵀ h L = η = diag(−1, 1, …, 1)`. (The proof builds it by Gram–Schmidt with first column
`e₀/√(−h₀₀)`; the statement records only existence.) -/
theorem lorentz (h : X → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hs : SmoothEntries h)
    (hsym : ∀ x, (h x).IsSymm) (ha : ∀ x, h x 0 0 < 0) (hS : ∀ x, PosForm (schur (h x))) :
    ∃ L : X → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, SmoothEntries L ∧
      ∀ x, (L x)ᵀ * h x * L x = Jacobson.minkowskiMatrix (n + 1) := by
  obtain ⟨L', hL', hL'1⟩ := cholesky n (fun x => schur (h x))
    (smooth_schur h hs fun x => (ha x).ne) (fun x => symm_schur _ (hsym x)) hS
  have hna : ∀ x, 0 < -h x 0 0 := fun x => neg_pos.mpr (ha x)
  let s : X → ℝ := fun x => (Real.sqrt (-h x 0 0))⁻¹
  have hsq : ∀ x, s x * s x * h x 0 0 = -1 := fun x => by
    have := Real.mul_self_sqrt (hna x).le
    have := Real.sqrt_pos.mpr (hna x)
    simp only [s]; field_simp; linarith
  have hs' : ContDiff ℝ ∞ s :=
    (((hs 0 0).neg).sqrt fun x => (hna x).ne').inv fun x => (Real.sqrt_pos.mpr (hna x)).ne'
  refine ⟨fun x => stepMat (s x) (h x) (L' x),
    smooth_stepMat s hs' h hs (fun x => (ha x).ne) L' hL', fun x => ?_⟩
  rw [step_apply (s x) (-1) (h x) (hsym x) (ha x).ne (hsq x), hL'1 x]
  ext r c
  refine Fin.cases ?_ (fun i => ?_) r <;> refine Fin.cases ?_ (fun j => ?_) c <;>
    simp [Matrix.one_apply, Jacobson.minkowskiMatrix, Matrix.diagonal_apply, Fin.succ_inj,
      (Fin.succ_ne_zero _).symm]

end Smooth

/-! ## The frame field of a metric with `g₀₀ < 0` and positive definite Schur complement -/

/-- **DEFINITION** (the class, as inequalities on the components). A metric on `ℝ^{n+1}` with
`g₀₀ < 0` everywhere (`∂₀` is `g`-timelike) and, at every point,
`∑_{k,l} v_k (g_{kl} − g_{k0} g_{0l}/g₀₀) v_l > 0` for every nonzero `v` on the directions
`∂₁, …, ∂ₙ` (indices `k, l ≥ 1`). -/
structure TimeSplit (m : Metric (n + 1)) : Prop where
  time_neg : ∀ x, ev x (m.g 0 0) < 0
  schur_pos : ∀ x (v : Fin n → ℝ), v ≠ 0 →
    0 < ∑ k, ∑ l, v k * (ev x (m.g k.succ l.succ) -
      ev x (m.g k.succ 0) * ev x (m.g 0 l.succ) / ev x (m.g 0 0)) * v l

theorem TimeSplit.posForm {m : Metric (n + 1)} (hm : TimeSplit m) (x : Vec (n + 1)) :
    PosForm (schur (atPoint x m.g)) := hm.schur_pos x

theorem smooth_g (m : Metric (n + 1)) : SmoothEntries fun x => atPoint x m.g := fun a b =>
  (m.g a b).property

theorem symm_g (m : Metric (n + 1)) (x : Vec (n + 1)) : (atPoint x m.g).IsSymm := by
  ext a b; exact congrArg (ev x) (m.symm b a)

/-- **THEOREM**. `g₀₀ < 0` and a positive definite spatial block `g_{kl}` (`k, l ≥ 1`) give
`TimeSplit`: every metric with `g₀₀ < 0` and positive definite block `g_{kl}` (`k, l ≥ 1`) is in the
class. -/
theorem TimeSplit.of_spatial (m : Metric (n + 1)) (h0 : ∀ x, ev x (m.g 0 0) < 0)
    (hsp : ∀ x (v : Fin n → ℝ), v ≠ 0 → 0 < ∑ k, ∑ l, v k * ev x (m.g k.succ l.succ) * v l) :
    TimeSplit m :=
  ⟨h0, fun x v hv => schur_pos_of_neg (atPoint x m.g) (symm_g m x) (h0 x) (hsp x) v hv⟩

theorem exists_frame {m : Metric (n + 1)} (hm : TimeSplit m) :
    ∃ L : Vec (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, SmoothEntries L ∧
      ∀ x, (L x)ᵀ * atPoint x m.g * L x = Jacobson.minkowskiMatrix (n + 1) :=
  lorentz _ (smooth_g m) (symm_g m) hm.time_neg hm.posForm

/-- **CONSTRUCTION** (the frame field, from the metric). For every metric in `TimeSplit`, the
smooth frame field chosen from the existence proved by Gram–Schmidt (`lorentz`). -/
def frameField {m : Metric (n + 1)} (hm : TimeSplit m) : FrameRegion.FrameField m where
  E a b := ⟨fun x => (exists_frame hm).choose x a b, (exists_frame hm).choose_spec.1 a b⟩
  orthonormal x := (exists_frame hm).choose_spec.2 x

/-! ## Clausius and Einstein in coordinates, for any metric with a frame field -/

section Coordinates

open FrameRegion Jacobson

variable {d : ℕ} {m : Metric d} (F : FrameField m)

theorem at_co_E (x : Vec d) : atPoint x F.co * atPoint x F.E = 1 := by
  rw [← FrameRegion.atPoint_mul, co_mul_E, FrameRegion.atPoint_one]

theorem at_E_co (x : Vec d) : atPoint x F.E * atPoint x F.co = 1 := by
  rw [← FrameRegion.atPoint_mul, E_mul_co, FrameRegion.atPoint_one]

/-- **THEOREM**. Conjugation by the frame is injective: `Eᵀ A E = Eᵀ B E → A = B`. -/
theorem conj_inj (x : Vec d) {A B : Matrix (Fin d) (Fin d) ℝ}
    (h : (atPoint x F.E)ᵀ * A * atPoint x F.E = (atPoint x F.E)ᵀ * B * atPoint x F.E) : A = B := by
  have hl : (atPoint x F.co)ᵀ * (atPoint x F.E)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, at_E_co, Matrix.transpose_one]
  have := congrArg (fun M => (atPoint x F.co)ᵀ * M * atPoint x F.co) h
  simp only [← Matrix.mul_assoc, hl, one_mul] at this
  simpa [Matrix.mul_assoc, at_E_co] using this

/-- The frame components `Eᵀ T E` of a coordinate tensor `T`. -/
def frameT (T : Tensor d) (x : Vec d) : Matrix (Fin d) (Fin d) ℝ := atPoint x (F.Eᵀ * T * F.E)

theorem frameT_mem (T : Tensor d) : frameT F T ∈ ConformalFRW.smoothTensors d := fun a b =>
  ((F.Eᵀ * T * F.E) a b).2

theorem frameT_div (T : Tensor d) (hT : ∀ c, divTensor m T c = 0) :
    divF F ⟨frameT F T, frameT_mem F T⟩ = 0 := by
  have h : toT ⟨frameT F T, frameT_mem F T⟩ = F.Eᵀ * T * F.E := by ext a b; rfl
  funext x b
  change ev x (∑ c, F.E c b * divTensor m (F.lift (toT _)) c) = 0
  rw [h, lift_frame]
  simp [hT]

theorem frameT_symm (T : Tensor d) (hTs : ∀ a b, T a b = T b a) (x : Vec d) :
    (frameT F T x).IsSymm := by
  unfold frameT
  rw [FrameRegion.atPoint_mul, FrameRegion.atPoint_mul, FrameRegion.atPoint_transpose]
  have hs : (atPoint x T).IsSymm := by ext a b; exact congrArg (ev x) (hTs b a)
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hs.eq, Matrix.mul_assoc]

/-- **THEOREM** (the field equation in the frame is the field equation in coordinates). -/
theorem einstein_frame_iff (T : Tensor d) (x : Vec d) (Λ α : ℝ) :
    Rhat F x - ((1 / 2 : ℝ) * minkowskiTrace (Rhat F x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = α • frameT F T x ↔
      atPoint x (ricci m) - ((1 / 2 : ℝ) * ev x (scalarCurvature m)) • atPoint x m.g +
        Λ • atPoint x m.g = α • atPoint x T := by
  have hR : Rhat F x = (atPoint x F.E)ᵀ * atPoint x (ricci m) * atPoint x F.E := by
    unfold Rhat; rw [FrameRegion.atPoint_mul, FrameRegion.atPoint_mul, FrameRegion.atPoint_transpose]
  have hT : frameT F T x = (atPoint x F.E)ᵀ * atPoint x T * atPoint x F.E := by
    unfold frameT; rw [FrameRegion.atPoint_mul, FrameRegion.atPoint_mul, FrameRegion.atPoint_transpose]
  have hη := F.orthonormal x
  rw [trace_Rhat F x, ← hη, hR, hT]
  set E := atPoint x F.E
  have conj : ∀ M : Matrix (Fin d) (Fin d) ℝ,
      Eᵀ * (atPoint x (ricci m) - ((1 / 2 : ℝ) * ev x (scalarCurvature m)) • atPoint x m.g +
        Λ • atPoint x m.g) * E =
      Eᵀ * atPoint x (ricci m) * E -
        ((1 / 2 : ℝ) * ev x (scalarCurvature m)) • (Eᵀ * atPoint x m.g * E) +
        Λ • (Eᵀ * atPoint x m.g * E) := fun _ => by
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul]
  constructor
  · intro h
    apply conj_inj F x
    rw [conj 0, h, Matrix.mul_smul, Matrix.smul_mul]
  · intro h
    rw [← conj 0, h, Matrix.mul_smul, Matrix.smul_mul]

variable [NeZero d]

include F in
/-- **THEOREM** (Clausius ⇔ Einstein, in coordinates, for any metric on `ℝᵈ`, `d ≥ 3`, with a
frame field). For a smooth symmetric coordinate tensor `T` with `∇^a T_{ab} = 0`: Clausius with `δA = −c dθ/dλ` along
the first-order equilibrium congruence `jetCongruence` of every nonzero `g`-null vector `v` at every
point holds exactly when `Ric − ½ R g + Λ g = (2π/ħη) T` for some `Λ`. The frame field enters only
the proof. -/
theorem coord_clausius_iff_einstein (hd : 3 ≤ d) (T : Tensor d) (hTs : ∀ a b, T a b = T b a)
    (hdivT : ∀ c, divTensor m T c = 0)
    (η ħ κ c : ℝ) (η_pos : 0 < η) (ħ_pos : 0 < ħ) (κ_pos : 0 < κ) (c_pos : 0 < c) :
    (∀ x v (hv : v ≠ 0) (hn : metricForm m x v v = 0),
        (κ * c) * (v ⬝ᵥ (atPoint x T *ᵥ v)) = ħ * κ / (2 * Real.pi) * η *
          (-c * ev x (along (jetCongruence m x v hn hv).k
            (expansion m (jetCongruence m x v hn hv).k)))) ↔
      ∃ Λ : ℝ, ∀ x, atPoint x (ricci m) - ((1 / 2 : ℝ) * ev x (scalarCurvature m)) • atPoint x m.g +
        Λ • atPoint x m.g = couplingConstant ħ η • atPoint x T := by
  have key := frame_clausius_iff_einstein' hd m F (frameT F T) (frameT_mem F T)
    (frameT_div F T hdivT) (frameT_symm F T hTs) η ħ κ c η_pos ħ_pos κ_pos c_pos
  have hq : ∀ x k, k ⬝ᵥ (frameT F T x *ᵥ k) =
      ((F.at x).E *ᵥ k) ⬝ᵥ (atPoint x T *ᵥ ((F.at x).E *ᵥ k)) := fun x k => by
    rw [quad_frame]; unfold frameT
    rw [FrameRegion.atPoint_mul, FrameRegion.atPoint_mul, FrameRegion.atPoint_transpose]; rfl
  constructor
  · intro h
    obtain ⟨Λ, hΛ⟩ := key.mp fun x k hk => by
      rw [hq]; exact h x _ ((F.at x).mulVec_ne_zero hk.2)
        (by rw [(F.at x).metricForm_frame]; exact hk.1)
    exact ⟨Λ, fun x => (einstein_frame_iff F T x Λ _).mp (hΛ x)⟩
  · rintro ⟨Λ, hΛ⟩ x v hv hn
    have h := key.mpr ⟨Λ, fun x => (einstein_frame_iff F T x Λ _).mpr (hΛ x)⟩
    obtain ⟨k, rfl⟩ : ∃ k, (F.at x).E *ᵥ k = v :=
      ⟨atPoint x F.co *ᵥ v, by
        change atPoint x F.E *ᵥ (atPoint x F.co *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, at_E_co, Matrix.one_mulVec]⟩
    have hk : IsNull k := ⟨by rw [← (F.at x).metricForm_frame]; exact hn,
      fun h0 => hv (by rw [h0, Matrix.mulVec_zero])⟩
    have := h x k hk
    rw [hq] at this
    exact this

end Coordinates

/-! ## The class `TimeSplit`: no frame in the hypotheses -/

/-- **THEOREM** (Clausius ⇔ Einstein for every metric in `TimeSplit`, no frame supplied). For
every metric on `ℝ^{n+1}`, `n + 1 ≥ 3`, with `g₀₀ < 0` and positive definite Schur complement,
and every smooth symmetric conserved coordinate tensor `T`: Clausius with `δA` along the
first-order equilibrium congruences of all nonzero `g`-null vectors at all points ⇔
`Ric − ½ R g + Λ g = (2π/ħη) T` for some `Λ`. -/
theorem split_clausius_iff_einstein (hd : 3 ≤ n + 1) {m : Metric (n + 1)} (hm : TimeSplit m)
    (T : Tensor (n + 1)) (hTs : ∀ a b, T a b = T b a) (hdivT : ∀ c, divTensor m T c = 0)
    (η ħ κ c : ℝ) (η_pos : 0 < η) (ħ_pos : 0 < ħ) (κ_pos : 0 < κ) (c_pos : 0 < c) :
    (∀ x v (hv : v ≠ 0) (hn : metricForm m x v v = 0),
        (κ * c) * (v ⬝ᵥ (atPoint x T *ᵥ v)) = ħ * κ / (2 * Real.pi) * η *
          (-c * ev x (along (jetCongruence m x v hn hv).k
            (expansion m (jetCongruence m x v hn hv).k)))) ↔
      ∃ Λ : ℝ, ∀ x, atPoint x (ricci m) - ((1 / 2 : ℝ) * ev x (scalarCurvature m)) • atPoint x m.g +
        Λ • atPoint x m.g = Jacobson.couplingConstant ħ η • atPoint x T :=
  coord_clausius_iff_einstein (frameField hm) hd T hTs hdivT η ħ κ c η_pos ħ_pos κ_pos c_pos

/-! ## Diagonal metrics: a family inside `TimeSplit` that is not of the form `e^{2φ} η` -/

section Diagonal

open ConformallyFlat (eφ ev_eφ exp_cancel)

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
theorem C_zero : (C 0 : Scalar d) = 0 := rfl

omit [NeZero d] in
theorem eta_off {a b : Fin d} (h : a ≠ b) : Jacobson.minkowskiMatrix d a b = 0 :=
  Matrix.diagonal_apply_ne _ h

/-- **CONSTRUCTION**. The diagonal metric `g = diag(−e^{2f₀}, e^{2f₁}, …, e^{2f_{d−1}})` for smooth
`f_a`, with inverse `diag(−e^{−2f₀}, e^{−2f₁}, …)`. -/
def diagMetric (f : Fin d → Scalar d) : Metric d where
  g a b := eφ (f a) 2 * C (Jacobson.minkowskiMatrix d a b)
  inv a b := eφ (f a) (-2) * C (Jacobson.minkowskiMatrix d a b)
  symm a b := by
    by_cases h : a = b
    · subst h; rfl
    · rw [eta_off h, eta_off (Ne.symm h), C_zero, mul_zero, mul_zero]
  invSymm a b := by
    by_cases h : a = b
    · subst h; rfl
    · rw [eta_off h, eta_off (Ne.symm h), C_zero, mul_zero, mul_zero]
  inverse := by
    apply Matrix.ext; intro a b
    apply Subtype.ext; funext p
    let A : Tensor d := fun a b => eφ (f a) 2 * C (Jacobson.minkowskiMatrix d a b)
    let B : Tensor d := fun a b => eφ (f a) (-2) * C (Jacobson.minkowskiMatrix d a b)
    change ev p ((A * B) a b) = ev p ((1 : Tensor d) a b)
    rw [Matrix.mul_apply, map_sum, Finset.sum_eq_single a]
    · simp only [A, B, map_mul, ev_eφ, ConformalFRW.ev_C]
      rw [show Real.exp (2 * ev p (f a)) * Jacobson.minkowskiMatrix d a a *
          (Real.exp (-2 * ev p (f a)) * Jacobson.minkowskiMatrix d a b) =
          (Real.exp (2 * ev p (f a)) * Real.exp (-2 * ev p (f a))) *
            (Jacobson.minkowskiMatrix d a a * Jacobson.minkowskiMatrix d a b) by ring,
        exp_cancel (f a) p 2 (-2) (by norm_num), one_mul]
      by_cases h : a = b
      · subst h
        rw [ConformalFRW.η_apply, ConformalFRW.δ_self, one_mul, ConformalFRW.eta_sq]
        simp
      · rw [eta_off h, mul_zero]
        simp [Matrix.one_apply_ne h]
    · intro c _ hc
      simp [A, B, eta_off (Ne.symm hc)]
    · simp

omit [NeZero d] in
theorem ev_diag_g (f : Fin d → Scalar d) (x : Vec d) (a b : Fin d) :
    ev x ((diagMetric f).g a b) = Real.exp (2 * ev x (f a)) * Jacobson.minkowskiMatrix d a b := rfl

omit [NeZero d] in
/-- **THEOREM**. With every `f_a = φ`, the diagonal metric is `e^{2φ} η`. -/
theorem diagMetric_const (φ : Scalar d) : diagMetric (fun _ => φ) = ConformallyFlat.metric φ := rfl

/-- **THEOREM**. If `f₀(x) ≠ f_i(x)` at one point for one `i ≠ 0`, the diagonal metric is not of the
form `e^{2φ} η` in the chart, for any smooth `φ`. -/
theorem diag_not_conformal (f : Fin d → Scalar d) {i : Fin d} (hi : i ≠ 0) (x : Vec d)
    (hx : ev x (f 0) ≠ ev x (f i)) : ∀ φ : Scalar d, (diagMetric f).g ≠ (ConformallyFlat.metric φ).g := by
  intro φ h
  have h0 := congrArg (ev x) (congrFun (congrFun h 0) 0)
  have h1 := congrArg (ev x) (congrFun (congrFun h i) i)
  rw [ev_diag_g] at h0 h1
  change _ = ev x (eφ φ 2 * C _) at h0 h1
  simp only [map_mul, ev_eφ, ConformalFRW.ev_C, ConformalFRW.η_apply, ConformalFRW.δ_self,
    ConformalFRW.eta_of_zero, ConformalFRW.eta_of_ne hi, mul_one, mul_neg] at h0 h1
  have e0 := Real.exp_injective (neg_inj.mp h0)
  have e1 := Real.exp_injective h1
  exact hx (by linarith)

end Diagonal

section DiagonalSplit

open ConformallyFlat (eφ ev_eφ)

/-- **THEOREM**. Every diagonal metric `diag(−e^{2f₀}, e^{2f₁}, …)` is in `TimeSplit`. -/
theorem diag_timeSplit (f : Fin (n + 1) → Scalar (n + 1)) : TimeSplit (diagMetric f) := by
  refine TimeSplit.of_spatial _ (fun x => ?_) (fun x v hv => ?_)
  · rw [ev_diag_g, ConformalFRW.η_apply, ConformalFRW.δ_self, one_mul, ConformalFRW.eta_of_zero]
    nlinarith [Real.exp_pos (2 * ev x (f 0))]
  · have hrow : ∀ k, ∑ l, v k * ev x ((diagMetric f).g k.succ l.succ) * v l =
        Real.exp (2 * ev x (f k.succ)) * (v k * v k) := fun k => by
      rw [Finset.sum_eq_single k]
      · rw [ev_diag_g, ConformalFRW.η_apply, ConformalFRW.δ_self, one_mul,
          ConformalFRW.eta_of_ne (Fin.succ_ne_zero k)]
        ring
      · intro l _ hl
        rw [ev_diag_g, eta_off (fun e => hl (Fin.succ_inj.mp e).symm)]; ring
      · simp
    simp only [hrow]
    obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
      by_contra h; exact hv (funext fun k => not_not.mp fun hk => h ⟨k, hk⟩)
    exact Finset.sum_pos' (fun j _ => mul_nonneg (Real.exp_pos _).le (mul_self_nonneg _))
      ⟨k, Finset.mem_univ _, mul_pos (Real.exp_pos _) (mul_self_pos.mpr hk)⟩

/-- **CONSTRUCTION** (the frame field from the metric, for every diagonal metric). -/
def diagFrame (f : Fin (n + 1) → Scalar (n + 1)) : FrameRegion.FrameField (diagMetric f) :=
  frameField (diag_timeSplit f)

/-- The spatial radius-squared function `½ ∑_{i ≥ 1} (x^i)²`. -/
def halfRadiusSq : Scalar (n + 1) :=
  ⟨fun x => (1 / 2 : ℝ) * ∑ i : Fin n, x i.succ * x i.succ, by
    show ContDiff ℝ ∞ (fun x : Vec (n + 1) => (1 / 2 : ℝ) * ∑ i : Fin n, x i.succ * x i.succ)
    refine contDiff_const.mul (ContDiff.sum fun i _ => ?_)
    have h : ContDiff ℝ ∞ (fun x : Vec (n + 1) => x i.succ) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) i.succ).contDiff
    exact h.mul h⟩

/-- **CONSTRUCTION** (a metric whose components do not depend on the label `x⁰`). `g = −e^{|x|²} (dx⁰)² + ∑_{i ≥ 1} (dx^i)²`, `|x|²` the
coordinate radius squared on `x¹, …, xⁿ`: `diagMetric` with `f₀ = ½ |x|²` and `f_i = 0`. -/
def staticMetric : Metric (n + 1) := diagMetric (Pi.single 0 halfRadiusSq)

/-- **THEOREM**. The static metric is in `TimeSplit`. -/
theorem static_timeSplit : TimeSplit (staticMetric (n := n)) := diag_timeSplit _

/-- **THEOREM**. For `n ≥ 1` the static metric is not of the form `e^{2φ} η` in the chart: at the
point `x¹ = 1`, all other coordinates `0`, `g₀₀ = −e` while `g₁₁ = 1`. -/
theorem static_not_conformal (hn : 1 ≤ n) (φ : Scalar (n + 1)) :
    (staticMetric (n := n)).g ≠ (ConformallyFlat.metric φ).g := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine diag_not_conformal _ (i := (0 : Fin (m + 1)).succ) (Fin.succ_ne_zero _)
    (Pi.single (0 : Fin (m + 1)).succ 1) ?_ φ
  simp only [Pi.single_eq_same, ne_eq, Fin.succ_ne_zero, not_false_eq_true, Pi.single_eq_of_ne]
  change (1 / 2 : ℝ) * ∑ i : Fin (m + 1), _ ≠ ev _ 0
  rw [Fin.sum_univ_succ]
  simp [Fin.succ_succ_ne_one]

end DiagonalSplit



end

end Unification.Geometry.FrameGramSchmidt

#print axioms Unification.Geometry.FrameGramSchmidt.schur
#print axioms Unification.Geometry.FrameGramSchmidt.stepMat
#print axioms Unification.Geometry.FrameGramSchmidt.stepMat_zero_zero
#print axioms Unification.Geometry.FrameGramSchmidt.stepMat_succ_zero
#print axioms Unification.Geometry.FrameGramSchmidt.stepMat_zero_succ
#print axioms Unification.Geometry.FrameGramSchmidt.stepMat_succ_succ
#print axioms Unification.Geometry.FrameGramSchmidt.step_apply
#print axioms Unification.Geometry.FrameGramSchmidt.qf
#print axioms Unification.Geometry.FrameGramSchmidt.PosForm
#print axioms Unification.Geometry.FrameGramSchmidt.qf_schur
#print axioms Unification.Geometry.FrameGramSchmidt.qf_cons
#print axioms Unification.Geometry.FrameGramSchmidt.schur_pos_of_pos
#print axioms Unification.Geometry.FrameGramSchmidt.schur_pos_of_neg
#print axioms Unification.Geometry.FrameGramSchmidt.SmoothEntries
#print axioms Unification.Geometry.FrameGramSchmidt.smooth_schur
#print axioms Unification.Geometry.FrameGramSchmidt.smooth_stepMat
#print axioms Unification.Geometry.FrameGramSchmidt.symm_schur
#print axioms Unification.Geometry.FrameGramSchmidt.cholesky
#print axioms Unification.Geometry.FrameGramSchmidt.lorentz
#print axioms Unification.Geometry.FrameGramSchmidt.TimeSplit
#print axioms Unification.Geometry.FrameGramSchmidt.TimeSplit.posForm
#print axioms Unification.Geometry.FrameGramSchmidt.smooth_g
#print axioms Unification.Geometry.FrameGramSchmidt.symm_g
#print axioms Unification.Geometry.FrameGramSchmidt.TimeSplit.of_spatial
#print axioms Unification.Geometry.FrameGramSchmidt.exists_frame
#print axioms Unification.Geometry.FrameGramSchmidt.frameField
#print axioms Unification.Geometry.FrameGramSchmidt.at_co_E
#print axioms Unification.Geometry.FrameGramSchmidt.at_E_co
#print axioms Unification.Geometry.FrameGramSchmidt.conj_inj
#print axioms Unification.Geometry.FrameGramSchmidt.frameT
#print axioms Unification.Geometry.FrameGramSchmidt.frameT_mem
#print axioms Unification.Geometry.FrameGramSchmidt.frameT_div
#print axioms Unification.Geometry.FrameGramSchmidt.frameT_symm
#print axioms Unification.Geometry.FrameGramSchmidt.einstein_frame_iff
#print axioms Unification.Geometry.FrameGramSchmidt.coord_clausius_iff_einstein
#print axioms Unification.Geometry.FrameGramSchmidt.split_clausius_iff_einstein
#print axioms Unification.Geometry.FrameGramSchmidt.C_zero
#print axioms Unification.Geometry.FrameGramSchmidt.eta_off
#print axioms Unification.Geometry.FrameGramSchmidt.diagMetric
#print axioms Unification.Geometry.FrameGramSchmidt.ev_diag_g
#print axioms Unification.Geometry.FrameGramSchmidt.diagMetric_const
#print axioms Unification.Geometry.FrameGramSchmidt.diag_not_conformal
#print axioms Unification.Geometry.FrameGramSchmidt.diag_timeSplit
#print axioms Unification.Geometry.FrameGramSchmidt.diagFrame
#print axioms Unification.Geometry.FrameGramSchmidt.halfRadiusSq
#print axioms Unification.Geometry.FrameGramSchmidt.staticMetric
#print axioms Unification.Geometry.FrameGramSchmidt.static_timeSplit
#print axioms Unification.Geometry.FrameGramSchmidt.static_not_conformal
