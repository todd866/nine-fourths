import Unification.GlobalMarkov.StripDerivative

/-!
# The strip function is bounded on `0 ≤ Re z ≤ 1/2`

`‖hfun g‖ ≤ ∑ᵢ ‖g(λᵢ)‖`, so every factor of `f` is bounded on the closed strip, and
`|Tr X| ≤ dim · ‖X‖` finishes the bound (`stripFun_bounded`).
-/

namespace Unification.GlobalMarkov

open Matrix Complex
open scoped Matrix.Norms.L2Operator ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

section General

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem opNorm_hfun_le {M : Matrix n n ℂ} (hM : M.IsHermitian) (g : ℝ → ℂ) :
    ‖hfun hM g‖ ≤ ∑ i, ‖g (hM.eigenvalues i)‖ := by
  unfold hfun
  have hU : ‖eU hM‖ ≤ 1 := opNorm_le_one_of_isometry (by
    rw [← star_eq_conjTranspose]; exact eU_star_mul hM)
  have hU' : ‖star (eU hM)‖ ≤ 1 := opNorm_le_one_of_isometry (by
    rw [star_eq_conjTranspose, conjTranspose_conjTranspose, ← star_eq_conjTranspose]
    exact eU_mul_star hM)
  have hD : ‖(diagonal fun i => g (hM.eigenvalues i) : Matrix n n ℂ)‖ ≤
      ∑ i, ‖g (hM.eigenvalues i)‖ := by
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr
      fun i => ?_
    exact Finset.single_le_sum (f := fun i => ‖g (hM.eigenvalues i)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  calc ‖eU hM * diagonal (fun i => g (hM.eigenvalues i)) * star (eU hM)‖
      ≤ ‖eU hM‖ * ‖(diagonal fun i => g (hM.eigenvalues i) : Matrix n n ℂ)‖ * ‖star (eU hM)‖ :=
        (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _)
          (norm_nonneg _))
    _ ≤ 1 * (∑ i, ‖g (hM.eigenvalues i)‖) * 1 := by gcongr
    _ = _ := by ring

theorem norm_cexp_mul_ofReal (z : ℂ) (c : ℝ) : ‖cexp (z * c)‖ = Real.exp (z.re * c) := by
  rw [Complex.norm_exp]; simp

/-- On `a ≤ s ≤ b`, `exp(s c) ≤ exp(a c) + exp(b c)`. -/
theorem exp_mul_le_add {a b s : ℝ} (has : a ≤ s) (hsb : s ≤ b) (c : ℝ) :
    Real.exp (s * c) ≤ Real.exp (a * c) + Real.exp (b * c) := by
  rcases le_total 0 c with hc | hc
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsb hc)).trans
      (le_add_of_nonneg_left (Real.exp_pos _).le)
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right has hc)).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)

/-- `‖exp(z e(M))‖ ≤ ∑ᵢ (exp(a e(λᵢ)) + exp(b e(λᵢ)))` for `a ≤ Re z ≤ b`. -/
theorem opNorm_epow_le {M : Matrix n n ℂ} (hM : M.IsHermitian) (e : ℝ → ℝ) {a b : ℝ} {z : ℂ}
    (ha : a ≤ z.re) (hb : z.re ≤ b) :
    ‖epow hM e z‖ ≤ ∑ i, (Real.exp (a * e (hM.eigenvalues i)) +
      Real.exp (b * e (hM.eigenvalues i))) := by
  refine (opNorm_hfun_le hM _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_cexp_mul_ofReal]
  exact exp_mul_le_add ha hb _

theorem norm_trace_le (X : Matrix n n ℂ) : ‖X.trace‖ ≤ Fintype.card n * ‖X‖ := by
  have h1 := norm_trace_mul_le X 1
  rw [Matrix.mul_one] at h1
  have h2 := hsNorm_mul_le_left X (1 : Matrix n n ℂ)
  rw [Matrix.mul_one] at h2
  have h3 : hsNorm (1 : Matrix n n ℂ) ^ 2 = Fintype.card n := by
    rw [hsNorm_sq, hsSq]
    have h1a : ∀ i j : n, (1 : Matrix n n ℂ) i j = if i = j then 1 else 0 :=
      fun i j => Matrix.one_apply
    simp only [h1a]
    have : ∀ i : n, (∑ j, ‖(if i = j then (1 : ℂ) else 0)‖ ^ 2) = 1 := by
      intro i
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
      simp
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  calc ‖X.trace‖ ≤ hsNorm X * hsNorm 1 := h1
    _ ≤ ‖X‖ * hsNorm 1 * hsNorm 1 := mul_le_mul_of_nonneg_right h2 (hsNorm_nonneg _)
    _ = Fintype.card n * ‖X‖ := by rw [mul_assoc, ← sq, h3]; ring

end General

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

theorem opNorm_onBC_le (Y : Matrix B B ℂ) : ‖onBC C Y‖ ≤ ‖Y‖ := by
  refine opNorm_le_of_sqNorm (norm_nonneg _) fun v => ?_
  have hsplit : ∀ w : B × C → ℂ, sqNorm w = ∑ c, sqNorm fun b => w (b, c) := by
    intro w; simp only [sqNorm]; rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [hsplit, hsplit v, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  have : (fun b => (onBC C Y *ᵥ v) (b, c)) = Y *ᵥ fun b => v (b, c) := by
    funext b
    simp only [mulVec, dotProduct, onBC_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  rw [this]
  exact mulVec_sqNorm_le Y _

theorem opNorm_liftB_le (Y : Matrix B B ℂ) : ‖liftB A C Y‖ ≤ ‖Y‖ :=
  (opNorm_liftBC_le _).trans (opNorm_onBC_le Y)

namespace ConsistentPair

variable [Nonempty A] [Nonempty C] (ω : ConsistentPair A B C)
variable {H : Matrix (A × B × C) (A × B × C) ℂ} (hH : H.IsHermitian) (β : ℝ)

/-- The strip function is bounded on the closed strip `0 ≤ Re z ≤ 1/2`. -/
theorem stripFun_bounded :
    ∃ M, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1/2 → ‖ω.stripFun hH β z‖ ≤ M := by
  set KB := ∑ i, (Real.exp (-1 * Real.log (ω.posB.isHermitian.eigenvalues i)) +
      Real.exp (-(1/2) * Real.log (ω.posB.isHermitian.eigenvalues i)))
  set KAB := ∑ i, (Real.exp ((1/2) * Real.log (ω.posAB.isHermitian.eigenvalues i)) +
      Real.exp (1 * Real.log (ω.posAB.isHermitian.eigenvalues i)))
  set KBC := ∑ i, (Real.exp ((1/2) * Real.log (ω.posBC.isHermitian.eigenvalues i)) +
      Real.exp (1 * Real.log (ω.posBC.isHermitian.eigenvalues i)))
  set KS := ∑ i, (Real.exp (0 * gibbsExp hH β (hH.eigenvalues i)) +
      Real.exp ((1/2) * gibbsExp hH β (hH.eigenvalues i)))
  refine ⟨Fintype.card (A × B × C) * (KB * KAB * KS * KBC), fun z h0 h1 => ?_⟩
  rw [stripFun_apply]
  refine (norm_trace_le _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have hB : ‖liftB A C (ω.pB (z - 1))‖ ≤ KB :=
    (opNorm_liftB_le _).trans (opNorm_epow_le _ _ (by simp; linarith) (by simp; linarith))
  have hAB : ‖liftAB C (ω.pAB (1 - z))‖ ≤ KAB :=
    (opNorm_liftAB_le _).trans (opNorm_epow_le _ _ (by simp; linarith) (by simp; linarith))
  have hBC : ‖liftBC A (ω.pBC (1 - z))‖ ≤ KBC :=
    (opNorm_liftBC_le _).trans (opNorm_epow_le _ _ (by simp; linarith) (by simp; linarith))
  have hS : ‖sigmaPow hH β z‖ ≤ KS := opNorm_epow_le _ _ h0 h1
  calc _ ≤ ‖liftB A C (ω.pB (z - 1)) * liftAB C (ω.pAB (1 - z)) * sigmaPow hH β z‖ *
        ‖liftBC A (ω.pBC (1 - z))‖ := l2_opNorm_mul _ _
    _ ≤ ‖liftB A C (ω.pB (z - 1)) * liftAB C (ω.pAB (1 - z))‖ * ‖sigmaPow hH β z‖ *
        ‖liftBC A (ω.pBC (1 - z))‖ := by gcongr; exact l2_opNorm_mul _ _
    _ ≤ ‖liftB A C (ω.pB (z - 1))‖ * ‖liftAB C (ω.pAB (1 - z))‖ * ‖sigmaPow hH β z‖ *
        ‖liftBC A (ω.pBC (1 - z))‖ := by gcongr; exact l2_opNorm_mul _ _
    _ ≤ KB * KAB * KS * KBC := by gcongr

end ConsistentPair

end

end Unification.GlobalMarkov
