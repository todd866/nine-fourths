import Unification.Geometry.FrameRegion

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

end Smooth

end

end Unification.Geometry.FrameGramSchmidt
