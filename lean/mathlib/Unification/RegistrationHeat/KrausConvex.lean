import Unification.RegistrationHeat.QuantumStretch
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Matrix.Order

/-!
# The entropy any instrument produces is convex in the state

`KrausGainConvex` (`QuantumStretch.lean`) is a **THEOREM** here, for every family of Kraus
operators: `krausGainConvex`, `krausGainConvexFor`. Finite dimensions, density matrices, the
repository's `vonNeumannEntropy` and `quantumRelEnt`. No hypothesis is named.

**The route.** For Kraus operators `K_b` on `ℂ^ι` with outcomes in `β`:
* `dil K`, `dil_isometry`: `V x = Σ_b K_b x ⊗ e_b` is an isometry, `Vᴴ V = 1`.
* `dilState`, `vonNeumann_dilState`, `ptrB_dilState`: `ω = V ρ Vᴴ` on `ℂ^ι ⊗ ℂ^β` has
  `S(ω) = S(ρ)` and partial trace `tr_β ω = K ρ`.
* `spectralMap_eq_of_conj`: the spectral map `g(A) = U diag(g(λ)) Uᴴ` does not depend on the
  eigenbasis chosen (Lagrange interpolation on the joint spectrum).
* `prodState`, `spectralMap_prodState`, `trace_mul_kronecker_one`: for `τ ⊗ 1/|β|`,
  `g(τ ⊗ 1/|β|) = g(· / |β|)(τ) ⊗ 1` and `tr(Ω (M ⊗ 1)) = tr(tr_β Ω · M)`.
* `kraus_gain_eq_relEnt`: `S(K ρ) − S(ρ) = D(V ρ Vᴴ ‖ K ρ ⊗ 1/|β|) − ln |β|`.
* `ker_prodState_le`: `ker(K ρ ⊗ 1/|β|) ⊆ ker(V ρ Vᴴ)`.
* `dilState_mix`, `krausDensity_mix`, `prodState_mix`: both arguments are linear in `ρ`.
* `krausGainConvexFor`, `krausGainConvex`: with the joint convexity of relative entropy
  (`quantumRelEnt_mix_le`, `RelEntConvex.lean`),
  `S(K(Σ w σ)) − S(Σ w σ) ≤ Σ_a w(a) (S(K σ_a) − S(σ_a))`.

Comparison: this is the concavity of the conditional von Neumann entropy, equivalent to quantum
strong subadditivity (Lieb–Ruskai 1973). The stretch bounds of `QuantumStretch.lean` use only the
unitary-then-pinching case (`QuantumHistory.stepKraus_gainConvex`); this module gives the same
convexity for every instrument, so `mix_kraus_sub_le` holds for every Kraus family.
-/

namespace Unification.RegistrationCore

open MeasurementAsErasure Matrix Landauer Finset Polynomial
open scoped ComplexOrder Kronecker

noncomputable section

/-! ## The spectral map does not depend on the eigenbasis -/

section Unique

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem aeval_conj_diagonal {W : Matrix ι ι ℂ} (hW : star W * W = 1) (hW' : W * star W = 1)
    (d : ι → ℂ) (r : ℂ[X]) :
    aeval (W * diagonal d * star W) r = W * diagonal (fun k => r.eval (d k)) * star W := by
  induction r using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, Algebra.algebraMap_eq_smul_one]
    simp only [eval_C]
    rw [show diagonal (fun _ : ι => a) = a • (1 : Matrix ι ι ℂ) by
      ext i j; by_cases h : i = j <;> simp [h]]
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hW']
  | add p q hp hq =>
    rw [map_add, hp, hq, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
    simp only [eval_add]
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, h, aeval_X]
    rw [show W * diagonal (fun k => eval (d k) (C a * X ^ n)) * star W *
        (W * diagonal d * star W) =
        W * (diagonal (fun k => eval (d k) (C a * X ^ n)) * (star W * W) * diagonal d) * star W by
      simp only [Matrix.mul_assoc]]
    rw [hW, Matrix.mul_one, diagonal_mul_diagonal]
    congr 2; ext k
    simp [eval_mul, eval_pow, eval_C, eval_X]

/-- **THEOREM** (the spectral map does not depend on the eigenbasis). If `A = W diag(d) Wᴴ` with
`W` unitary and `d` real, then `g(A) = W diag(g ∘ d) Wᴴ`. -/
theorem spectralMap_eq_of_conj {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {W : Matrix ι ι ℂ}
    (hW : star W * W = 1) (hW' : W * star W = 1) (d : ι → ℝ)
    (hAd : A = W * diagonal (fun k => ((d k : ℝ) : ℂ)) * star W) (g : ℝ → ℝ) :
    spectralMap hA g = W * diagonal (fun k => ((g (d k) : ℝ) : ℂ)) * star W := by
  classical
  set s : Finset ℝ := univ.image hA.eigenvalues ∪ univ.image d
  set r : ℂ[X] := Lagrange.interpolate s (fun x : ℝ => (x : ℂ)) (fun x => ((g x : ℝ) : ℂ))
  have hinj : Set.InjOn (fun x : ℝ => (x : ℂ)) s := fun x _ y _ h => Complex.ofReal_injective h
  have hr : ∀ x ∈ s, r.eval (x : ℂ) = ((g x : ℝ) : ℂ) := fun x hx =>
    Lagrange.eval_interpolate_at_node (v := fun x : ℝ => (x : ℂ)) _ hinj hx
  have hU : star hA.eigenvectorUnitary.val * hA.eigenvectorUnitary.val = 1 :=
    hA.eigenvectorUnitary.2.1
  have hU' : hA.eigenvectorUnitary.val * star hA.eigenvectorUnitary.val = 1 :=
    hA.eigenvectorUnitary.2.2
  have e1 : aeval A r = aeval (hA.eigenvectorUnitary.val *
      diagonal (fun k => ((hA.eigenvalues k : ℝ) : ℂ)) * star hA.eigenvectorUnitary.val) r :=
    congrArg (fun M => aeval M r) (spectral_eq hA)
  have e2 : aeval A r = aeval (W * diagonal (fun k => ((d k : ℝ) : ℂ)) * star W) r :=
    congrArg (fun M => aeval M r) hAd
  rw [aeval_conj_diagonal hU hU'] at e1
  rw [aeval_conj_diagonal hW hW'] at e2
  have f1 : (fun k => ((g (hA.eigenvalues k) : ℝ) : ℂ)) =
      fun k => r.eval ((hA.eigenvalues k : ℝ) : ℂ) := funext fun k =>
    (hr _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))).symm
  have f2 : (fun k => ((g (d k) : ℝ) : ℂ)) = fun k => r.eval ((d k : ℝ) : ℂ) := funext fun k =>
    (hr _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))).symm
  change hA.eigenvectorUnitary.val * diagonal (fun k => ((g (hA.eigenvalues k) : ℝ) : ℂ)) *
    star hA.eigenvectorUnitary.val = _
  rw [f1, f2, ← e1, ← e2]

end Unique

/-! ## The dilation of an instrument -/

section Dilation

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

/-- The isometry `V : ℂ^ι → ℂ^ι ⊗ ℂ^β`, `V x = Σ_b K_b x ⊗ e_b`. -/
def dil (K : KrausFamily ι β) : Matrix (ι × β) ι ℂ := fun x j => K.op x.2 x.1 j

omit [DecidableEq β] in
theorem dil_isometry (K : KrausFamily ι β) : (dil K)ᴴ * dil K = 1 := by
  rw [← K.complete]
  ext j j'
  rw [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_apply]
  rfl

/-- The dilated state `ω = V ρ Vᴴ` on `ℂ^ι ⊗ ℂ^β`. -/
def dilState (K : KrausFamily ι β) (ρ : DensityMatrix ι) : DensityMatrix (ι × β) where
  mat := dil K * ρ.mat * (dil K)ᴴ
  posSemidef := ρ.posSemidef.mul_mul_conjTranspose_same _
  trace_eq_one := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, dil_isometry, Matrix.one_mul, ρ.trace_eq_one]

/-- The partial trace over `β`. -/
def ptrB (Ω : Matrix (ι × β) (ι × β) ℂ) : Matrix ι ι ℂ := fun i j => ∑ b, Ω (i, b) (j, b)

/-- **THEOREM**. The partial trace of the dilated state is the instrument's output. -/
theorem ptrB_dilState (K : KrausFamily ι β) (ρ : DensityMatrix ι) :
    ptrB (dilState K ρ).mat = (krausDensity K ρ).mat := by
  ext i j
  change ∑ b, (dil K * ρ.mat * (dil K)ᴴ) (i, b) (j, b) = (∑ b, K.op b * ρ.mat * (K.op b)ᴴ) i j
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rfl

omit [DecidableEq ι] in
/-- `tr(Ω (M ⊗ 1)) = tr(tr_β Ω · M)`. -/
theorem trace_mul_kronecker_one (Ω : Matrix (ι × β) (ι × β) ℂ) (M : Matrix ι ι ℂ) :
    (Ω * (M ⊗ₖ (1 : Matrix β β ℂ))).trace = (ptrB Ω * M).trace := by
  rw [Matrix.trace, Matrix.trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : ∀ b, (Ω * (M ⊗ₖ (1 : Matrix β β ℂ))).diag (i, b) =
      ∑ j, Ω (i, b) (j, b) * M j i := by
    intro b
    rw [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [kronecker_apply]
    rw [Finset.sum_eq_single b (fun b' _ hb' => by simp [Matrix.one_apply_ne hb']) (by simp)]
    simp
  simp_rw [e]
  rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = (∑ b, Ω (i, b) (j, b)) * M j i
  rw [Finset.sum_mul]

/-- **THEOREM**. The dilated state has the entropy of the state: `S(V ρ Vᴴ) = S(ρ)`. -/
theorem vonNeumann_dilState (K : KrausFamily ι β) (ρ : DensityMatrix ι) :
    vonNeumannEntropy (dilState K ρ) = vonNeumannEntropy ρ := by
  set F : Matrix ι ι ℂ := ρ.isHermitian.eigenvectorUnitary.val *
    diagonal (fun j => ((Real.sqrt (ρ.isHermitian.eigenvalues j) : ℝ) : ℂ))
  have hF : F * Fᴴ = ρ.mat := by
    rw [spectral_mat ρ]
    simp only [F, conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (diagonal _) (diagonal _)ᴴ, sqrtDiag_mul_conjTranspose]
  have hX : dil K * F * (dil K * F)ᴴ = (dilState K ρ).mat := by
    change _ = dil K * ρ.mat * (dil K)ᴴ
    rw [← hF, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hXX : (dil K * F)ᴴ * (dil K * F) = Fᴴ * F := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (dil K)ᴴ, dil_isometry,
      Matrix.one_mul]
  rw [vonNeumannEntropy_eq_specEntropy, vonNeumannEntropy_eq_specEntropy,
    specEntropy_congr _ (isHermitian_mul_conjTranspose_self (dil K * F)) hX.symm,
    specEntropy_mul_conjTranspose, specEntropy_congr _ (isHermitian_mul_conjTranspose_self F) hF.symm,
    specEntropy_mul_conjTranspose]
  exact specEntropy_congr _ _ hXX

end Dilation

/-! ## The product state `τ ⊗ 1/|β|` and its logarithm -/

section Product

variable {ι β α : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Nonempty β]
  [Fintype α]

/-- `|β|` as a real number. -/
def nB (β : Type*) [Fintype β] : ℝ := Fintype.card β

omit [DecidableEq β] in
theorem nB_pos : 0 < nB β := by unfold nB; exact_mod_cast Fintype.card_pos

omit [Fintype β] [Nonempty β] in
theorem smul_one_eq_diagonal (c : ℂ) :
    c • (1 : Matrix β β ℂ) = diagonal (fun _ => c) := by
  ext i j; by_cases h : i = j <;> simp [h]

/-- The state `τ ⊗ 1/|β|` on `ℂ^ι ⊗ ℂ^β`. -/
def prodState (τ : DensityMatrix ι) : DensityMatrix (ι × β) where
  mat := τ.mat ⊗ₖ ((((nB β)⁻¹ : ℝ) : ℂ) • (1 : Matrix β β ℂ))
  posSemidef := τ.posSemidef.kronecker (PosSemidef.one.smul (by
    have := (inv_pos.2 (nB_pos (β := β))).le
    exact_mod_cast this))
  trace_eq_one := by
    rw [trace_kronecker, τ.trace_eq_one, one_mul, trace_smul, trace_one, smul_eq_mul]
    have h := (nB_pos (β := β)).ne'
    unfold nB at h ⊢
    push_cast
    field_simp

/-- **THEOREM** (the spectral map of a product state). `g(τ ⊗ 1/|β|) = g(· / |β|)(τ) ⊗ 1`. -/
theorem spectralMap_prodState (τ : DensityMatrix ι) (g : ℝ → ℝ) :
    spectralMap (prodState (β := β) τ).isHermitian g =
      spectralMap τ.isHermitian (fun x => g (x / nB β)) ⊗ₖ (1 : Matrix β β ℂ) := by
  set U := τ.isHermitian.eigenvectorUnitary.val
  have hU : star U * U = 1 := τ.isHermitian.eigenvectorUnitary.2.1
  have hU' : U * star U = 1 := τ.isHermitian.eigenvectorUnitary.2.2
  set W : Matrix (ι × β) (ι × β) ℂ := U ⊗ₖ (1 : Matrix β β ℂ)
  have hsW : star W = star U ⊗ₖ (1 : Matrix β β ℂ) := by
    simp only [W, star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one]
  have hW : star W * W = 1 := by
    rw [hsW, ← mul_kronecker_mul, hU, Matrix.mul_one, one_kronecker_one]
  have hW' : W * star W = 1 := by
    rw [hsW, ← mul_kronecker_mul, hU', Matrix.mul_one, one_kronecker_one]
  have hdiag : ∀ f : ι → ℝ, diagonal (fun x : ι × β => ((f x.1 : ℝ) : ℂ)) =
      diagonal (fun i => ((f i : ℝ) : ℂ)) ⊗ₖ (1 : Matrix β β ℂ) := by
    intro f
    rw [← diagonal_one, diagonal_kronecker_diagonal]
    simp
  have hd1 : diagonal (fun x : ι × β => ((τ.isHermitian.eigenvalues x.1 / nB β : ℝ) : ℂ)) =
      diagonal (fun i => ((τ.isHermitian.eigenvalues i / nB β : ℝ) : ℂ)) ⊗ₖ
        (1 : Matrix β β ℂ) := hdiag (fun i => τ.isHermitian.eigenvalues i / nB β)
  have hd2 : diagonal (fun x : ι × β => ((g (τ.isHermitian.eigenvalues x.1 / nB β) : ℝ) : ℂ)) =
      diagonal (fun i => ((g (τ.isHermitian.eigenvalues i / nB β) : ℝ) : ℂ)) ⊗ₖ
        (1 : Matrix β β ℂ) := hdiag (fun i => g (τ.isHermitian.eigenvalues i / nB β))
  have hD : diagonal (fun i => ((τ.isHermitian.eigenvalues i / nB β : ℝ) : ℂ)) =
      (((nB β)⁻¹ : ℝ) : ℂ) • diagonal (fun i => ((τ.isHermitian.eigenvalues i : ℝ) : ℂ)) := by
    ext i j; by_cases h : i = j <;> simp [h, div_eq_mul_inv, mul_comm]
  have hAd : (prodState (β := β) τ).mat = W * diagonal (fun x : ι × β =>
      ((τ.isHermitian.eigenvalues x.1 / nB β : ℝ) : ℂ)) * star W := by
    rw [hd1, hsW, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, hD,
      Matrix.mul_smul, Matrix.smul_mul, ← spectral_eq τ.isHermitian, smul_kronecker]
    change τ.mat ⊗ₖ _ = _
    rw [kronecker_smul]
  rw [spectralMap_eq_of_conj _ hW hW' _ hAd, hd2, hsW, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.mul_one]
  rfl

end Product

/-! ## The entropy an instrument produces is a relative entropy, and is convex -/

section Gain

variable {ι β α : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Nonempty β]
  [Fintype α]

/-- **THEOREM** (the entropy an instrument produces as a relative entropy). With `ω = V ρ Vᴴ`,
`S(K ρ) − S(ρ) = D(ω ‖ K ρ ⊗ 1/|β|) − ln |β|`. -/
theorem kraus_gain_eq_relEnt (K : KrausFamily ι β) (ρ : DensityMatrix ι) :
    vonNeumannEntropy (krausDensity K ρ) - vonNeumannEntropy ρ =
      quantumRelEnt (dilState K ρ) (prodState (β := β) (krausDensity K ρ)) - Real.log (nB β) := by
  have hn := nB_pos (β := β)
  unfold quantumRelEnt matrixLog
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, spectralMap_prodState,
    trace_mul_kronecker_one, ptrB_dilState,
    re_trace_self_mul_spectralMap (krausDensity K ρ) (fun x => Real.log (x / nB β))]
  have h1 := vonNeumannEntropy_eq_neg_trace_log (dilState K ρ)
  unfold matrixLog at h1
  rw [vonNeumann_dilState] at h1
  have h2 : ∑ i, (krausDensity K ρ).isHermitian.eigenvalues i *
      Real.log ((krausDensity K ρ).isHermitian.eigenvalues i / nB β) =
      -vonNeumannEntropy (krausDensity K ρ) - Real.log (nB β) := by
    unfold vonNeumannEntropy
    have hs := (krausDensity K ρ).sum_eigenvalues_eq_one
    have : ∀ i, (krausDensity K ρ).isHermitian.eigenvalues i *
        Real.log ((krausDensity K ρ).isHermitian.eigenvalues i / nB β) =
        -Real.negMulLog ((krausDensity K ρ).isHermitian.eigenvalues i) -
          (krausDensity K ρ).isHermitian.eigenvalues i * Real.log (nB β) := by
      intro i
      rcases (eig_nonneg (krausDensity K ρ) i).eq_or_lt with h0 | hp
      · rw [← h0]; simp
      · rw [Real.log_div hp.ne' hn.ne', Real.negMulLog]; ring
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_sub_distrib, ← Finset.sum_mul, hs,
      Finset.sum_neg_distrib]
    ring
  rw [h2]
  linarith

/-- **THEOREM** (support of the dilated state). `ker(K ρ ⊗ 1/|β|) ⊆ ker(V ρ Vᴴ)`. -/
theorem ker_prodState_le (K : KrausFamily ι β) (ρ : DensityMatrix ι) :
    ∀ v : ι × β → ℂ, (prodState (β := β) (krausDensity K ρ)).mat *ᵥ v = 0 →
      (dilState K ρ).mat *ᵥ v = 0 := by
  intro v hv
  have hc : (((nB β)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    have := (inv_pos.2 (nB_pos (β := β))).ne'; exact_mod_cast this
  -- each slice `v_b` lies in the kernel of `K ρ`
  have hslice : ∀ b, (krausDensity K ρ).mat *ᵥ (fun i => v (i, b)) = 0 := by
    intro b; ext i
    have h := congrFun hv (i, b)
    change ∑ y, (krausDensity K ρ).mat i y.1 * ((((nB β)⁻¹ : ℝ) : ℂ) • (1 : Matrix β β ℂ)) b y.2 *
      v y = 0 at h
    rw [Fintype.sum_prod_type] at h
    have h' : (((nB β)⁻¹ : ℝ) : ℂ) * ∑ j, (krausDensity K ρ).mat i j * v (j, b) = 0 := by
      rw [← h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single b (fun b' _ hb' => by simp [Ne.symm hb']) (by simp)]
      simp; ring
    exact (mul_eq_zero.1 h').resolve_left hc
  -- so `ρ K_cᴴ v_b = 0` for all `b, c`
  have hρ : ∀ b c, ρ.mat *ᵥ ((K.op c)ᴴ *ᵥ (fun i => v (i, b))) = 0 := by
    intro b c
    set u : ι → ℂ := fun i => v (i, b)
    have hq : ∀ c, 0 ≤ star u ⬝ᵥ ((K.op c * ρ.mat * (K.op c)ᴴ) *ᵥ u) := fun c =>
      (ρ.posSemidef.mul_mul_conjTranspose_same (K.op c)).dotProduct_mulVec_nonneg u
    have hsum : ∑ c, star u ⬝ᵥ ((K.op c * ρ.mat * (K.op c)ᴴ) *ᵥ u) = 0 := by
      rw [← dotProduct_sum, ← Matrix.sum_mulVec]
      change star u ⬝ᵥ ((krausDensity K ρ).mat *ᵥ u) = 0
      rw [hslice b]; simp
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => hq c).1 hsum c (Finset.mem_univ c)
    have e : star u ⬝ᵥ ((K.op c * ρ.mat * (K.op c)ᴴ) *ᵥ u) =
        star ((K.op c)ᴴ *ᵥ u) ⬝ᵥ (ρ.mat *ᵥ ((K.op c)ᴴ *ᵥ u)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.star_mulVec, conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]
    rw [e] at hz
    exact ρ.posSemidef.dotProduct_mulVec_zero_iff.1 hz
  -- `Vᴴ v = Σ_b K_bᴴ v_b`
  have hV : (dil K)ᴴ *ᵥ v = ∑ b, (K.op b)ᴴ *ᵥ (fun i => v (i, b)) := by
    ext j
    simp only [Matrix.mulVec, dotProduct, conjTranspose_apply, dil, Fintype.sum_prod_type,
      Finset.sum_apply]
    exact Finset.sum_comm
  change (dil K * ρ.mat * (dil K)ᴴ) *ᵥ v = 0
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hV, Matrix.mulVec_sum,
    Finset.sum_eq_zero (fun b _ => hρ b b), Matrix.mulVec_zero]

end Gain

section Final

variable {ι β α : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Fintype α]

theorem dilState_mix (K : KrausFamily ι β) (w : ProbDist α) (σ : α → DensityMatrix ι) :
    dilState K (mixDensity w σ) = mixDensity w (fun a => dilState K (σ a)) := by
  apply DensityMatrix.ext
  change dil K * (∑ a, ((w.prob a : ℝ) : ℂ) • (σ a).mat) * (dil K)ᴴ =
    ∑ a, ((w.prob a : ℝ) : ℂ) • (dil K * (σ a).mat * (dil K)ᴴ)
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

omit [DecidableEq β] in
theorem krausDensity_mix (K : KrausFamily ι β) (w : ProbDist α) (σ : α → DensityMatrix ι) :
    krausDensity K (mixDensity w σ) = mixDensity w (fun a => krausDensity K (σ a)) := by
  apply DensityMatrix.ext
  change ∑ b, K.op b * (∑ a, ((w.prob a : ℝ) : ℂ) • (σ a).mat) * (K.op b)ᴴ =
    ∑ a, ((w.prob a : ℝ) : ℂ) • ∑ b, K.op b * (σ a).mat * (K.op b)ᴴ
  simp_rw [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

theorem prodState_mix [Nonempty β] (w : ProbDist α) (τ : α → DensityMatrix ι) :
    prodState (β := β) (mixDensity w τ) = mixDensity w (fun a => prodState (β := β) (τ a)) := by
  apply DensityMatrix.ext
  change (∑ a, ((w.prob a : ℝ) : ℂ) • (τ a).mat) ⊗ₖ
      ((((nB β)⁻¹ : ℝ) : ℂ) • (1 : Matrix β β ℂ)) =
    ∑ a, ((w.prob a : ℝ) : ℂ) • ((τ a).mat ⊗ₖ ((((nB β)⁻¹ : ℝ) : ℂ) • (1 : Matrix β β ℂ)))
  ext ⟨x1, x2⟩ ⟨y1, y2⟩
  rw [kronecker_apply, Matrix.sum_apply, Matrix.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.smul_apply, Matrix.smul_apply (((w.prob a : ℝ) : ℂ)), kronecker_apply, smul_eq_mul,
    smul_eq_mul]
  ring

/-- **THEOREM** (the entropy any instrument produces is convex in the state). For every family of
Kraus operators `K`, law `w` and states `σ_a`,
`S(K(Σ w σ)) − S(Σ w σ) ≤ Σ_a w(a) (S(K σ_a) − S(σ_a))`. From `kraus_gain_eq_relEnt`, the
linearity of `ρ ↦ V ρ Vᴴ` and `ρ ↦ K ρ ⊗ 1/|β|`, and `quantumRelEnt_mix_le`. -/
theorem krausGainConvexFor (K : KrausFamily ι β) (α : Type*) [Fintype α] :
    KrausGainConvexFor K α := by
  intro w σ
  rcases isEmpty_or_nonempty β with hβ | hβ
  · have h0 : (1 : Matrix ι ι ℂ) = 0 := by rw [← K.complete]; simp
    have h := (mixDensity w σ).trace_eq_one
    rw [← Matrix.one_mul (mixDensity w σ).mat, h0, Matrix.zero_mul, trace_zero] at h
    exact absurd h zero_ne_one
  · rw [kraus_gain_eq_relEnt K (mixDensity w σ)]
    simp_rw [kraus_gain_eq_relEnt K (σ _)]
    rw [krausDensity_mix, dilState_mix, prodState_mix]
    have h := quantumRelEnt_mix_le w (fun a => dilState K (σ a))
      (fun a => prodState (β := β) (krausDensity K (σ a))) (fun a => ker_prodState_le K (σ a))
    have e : ∑ a, w.prob a * (quantumRelEnt (dilState K (σ a))
        (prodState (β := β) (krausDensity K (σ a))) - Real.log (nB β)) =
        ∑ a, w.prob a * quantumRelEnt (dilState K (σ a))
          (prodState (β := β) (krausDensity K (σ a))) - Real.log (nB β) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, w.sum_eq_one, one_mul]
    rw [e]
    linarith

/-- **THEOREM** (`KrausGainConvex` holds). The convexity of the entropy an instrument produces, for
every Kraus family on `ℂ^ι` with outcomes in `β` and every finite index type `α`. -/
theorem krausGainConvex (ι β α : Type*) [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
    [Fintype α] : KrausGainConvex ι β α :=
  fun K => krausGainConvexFor K α

/-- **THEOREM** (every instrument, applied to a mixture). For every Kraus family `K`,
`S(K(Σ w σ)) − S(Σ w σ) ≤ Σ_a w(a) H(p_a)`, `p_a(b) = tr(K_b σ_a K_bᴴ)`. -/
theorem mix_kraus_sub_le' (K : KrausFamily ι β) (w : ProbDist α) (σ : α → DensityMatrix ι) :
    vonNeumannEntropy (krausDensity K (mixDensity w σ)) - vonNeumannEntropy (mixDensity w σ) ≤
      ∑ a, w.prob a * shannonEntropy (krausDist K (σ a)) :=
  mix_kraus_sub_le (krausGainConvexFor K α) w σ

end Final

end

end Unification.RegistrationCore

#print axioms Unification.RegistrationCore.aeval_conj_diagonal
#print axioms Unification.RegistrationCore.spectralMap_eq_of_conj
#print axioms Unification.RegistrationCore.dil_isometry
#print axioms Unification.RegistrationCore.ptrB_dilState
#print axioms Unification.RegistrationCore.trace_mul_kronecker_one
#print axioms Unification.RegistrationCore.vonNeumann_dilState
#print axioms Unification.RegistrationCore.spectralMap_prodState
#print axioms Unification.RegistrationCore.kraus_gain_eq_relEnt
#print axioms Unification.RegistrationCore.ker_prodState_le
#print axioms Unification.RegistrationCore.dilState_mix
#print axioms Unification.RegistrationCore.krausDensity_mix
#print axioms Unification.RegistrationCore.prodState_mix
#print axioms Unification.RegistrationCore.krausGainConvexFor
#print axioms Unification.RegistrationCore.krausGainConvex
#print axioms Unification.RegistrationCore.mix_kraus_sub_le'
