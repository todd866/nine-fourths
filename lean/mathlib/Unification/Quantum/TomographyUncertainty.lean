import Unification.Quantum.States
import Unification.PageCurve
import Unification.OrderFinding
import Unification.Clocks
import Whole.CutsVsWhole
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Pure-Projector Tomography, Bargmann Loops, Purity Stability, Uncertainty, and Cut Rank Loss

This module closes five formal results connecting operational quantum state tomography,
clock-invariant ket overlaps, Hilbert–Schmidt readout stability, Robertson–Schrödinger
uncertainty bounds, and Sylvester rank loss across a single linear cut:

1. **Pure-Projector Born Tomography (`eq_of_dotProduct_mulVec_eq`, `eq_of_unit_projector_trace_eq`,
   `record_density_unique_of_projectors`):**
   Complex matrix polarization (`x + y` and `x + I • y`, extended from unit vectors by
   homogeneity) proves that two complex matrices or Busch `RecordFunctional`s agree on all
   observables if and only if they agree on rank-one unit projectors `|ψ⟩⟨ψ|`.
2. **Cyclic 3-Ket Bargmann Invariant (`bargmannInvariant`, `bargmann_eq_trace_projectors`,
   `norm_bargmann_le_one`, `bargmann_reverse_eq_star`, `bargmann_phase_invariant`):**
   Specializes `Clocks.cycleProd` to the overlap Gram pair-data `G i j = ⟪ψ i, ψ j⟫_ℂ`,
   identifies `Δ₃` with `(P₀ * P₁ * P₂).trace` unconditionally (including orthogonal kets),
   bounds `‖Δ₃‖ ≤ 1` for unit kets via Cauchy–Schwarz, proves cycle reversal conjugates `Δ₃`,
   and proves ket phase shifts act as `Clocks.shiftAction` so `Δ₃` is gauge-invariant.
3. **Purity / Frobenius Measurement Stability (`trace_mul_norm_le_sqrt_purity`,
   `readout_stable_of_purity`, `readout_re_stable_of_purity`):**
   Proves Hilbert–Schmidt Cauchy–Schwarz in terms of `PageCurve.purity` and deduces measurement
   stability `‖((ρ - σ) * E).trace‖ ≤ √purity(ρ - σ) · √purity(E)`, complementing
   `OrderFinding.readout_stable`.
4. **Robertson–Schrödinger Uncertainty (`robertson_schrodinger_uncertainty`,
   `heisenberg_robertson_uncertainty`, `uncertaintyMatrix_posSemidef`):**
   Proves both the Schrödinger covariance-strengthened bound and Heisenberg–Robertson commutator
   bound directly from positivity `0 ≤ ω((A₀ + c • B₀)ᴴ * (A₀ + c • B₀))`, together with the
   `m`-observable positive-semidefinite correlation matrix and nonnegative determinant.
5. **Sylvester Single-Cut Rank-Loss Inequality (`finrank_range_add_finrank_range_le`,
   `rank_mul_add_rank_le`, `cut_readout_rank_ge`):**
   Proves Sylvester's rank inequality over any field and specializes it to `Whole.matLeftMul`
   under an arbitrary linear readout `P` on the `n²`-dimensional output cut:
   `rank(P ∘ L_A) ≥ n · rank(A) - nullity(P)`.
-/

namespace Unification.Quantum

open Matrix
open scoped ComplexOrder MatrixOrder BigOperators InnerProductSpace

noncomputable section

/-! ## 1. Pure-Projector Born Tomography -/

section Tomography

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Complex matrix polarization (mirrors Mathlib PR #46500, Apache-2.0): two complex square
matrices with equal sesquilinear quadratic forms `star x ⬝ᵥ (A *ᵥ x)` on all vectors are equal. -/
theorem eq_of_dotProduct_mulVec_eq {A B : Matrix ι ι ℂ}
    (h : ∀ x : ι → ℂ, star x ⬝ᵥ (A *ᵥ x) = star x ⬝ᵥ (B *ᵥ x)) :
    A = B := by
  let D : Matrix ι ι ℂ := A - B
  have hD : ∀ x : ι → ℂ, star x ⬝ᵥ (D *ᵥ x) = 0 := by
    intro x
    simp only [D, Matrix.sub_mulVec, dotProduct_sub, h x, sub_self]
  have hbilin : ∀ x y : ι → ℂ, star x ⬝ᵥ (D *ᵥ y) = 0 := by
    intro x y
    have hplus : star x ⬝ᵥ (D *ᵥ y) + star y ⬝ᵥ (D *ᵥ x) = 0 := by
      have hp := hD (x + y)
      simp only [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, hD x, hD y,
        zero_add, add_zero] at hp
      linear_combination hp
    have himag : star x ⬝ᵥ (D *ᵥ y) - star y ⬝ᵥ (D *ᵥ x) = 0 := by
      have hi := hD (x + Complex.I • y)
      have hstarI : star (Complex.I • y) = (-Complex.I) • star y := by
        ext k
        simp [Pi.smul_apply]
      rw [star_add, hstarI, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct,
        dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
        smul_dotProduct, smul_dotProduct, hD x, hD y] at hi
      simp only [smul_eq_mul, mul_zero, add_zero, zero_add] at hi
      have hmul : Complex.I * (star x ⬝ᵥ (D *ᵥ y) - star y ⬝ᵥ (D *ᵥ x)) = 0 := by
        linear_combination hi
      exact (mul_eq_zero.mp hmul).resolve_left Complex.I_ne_zero
    have htwo : (2 : ℂ) * (star x ⬝ᵥ (D *ᵥ y)) = 0 := by
      linear_combination hplus + himag
    exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero
  ext i j
  have hij := hbilin (Pi.single i 1) (Pi.single j 1)
  have hentry : star (Pi.single i (1 : ℂ)) ⬝ᵥ (D *ᵥ Pi.single j (1 : ℂ)) = D i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hentry] at hij
  exact sub_eq_zero.mp hij

omit [DecidableEq ι] in
/-- Trace against a rank-one ket-bra `vecMulVec x (star x)` equals the sesquilinear quadratic
form `star x ⬝ᵥ (M *ᵥ x)`. -/
theorem trace_mul_vecMulVec_self_star (M : Matrix ι ι ℂ) (x : ι → ℂ) :
    (M * vecMulVec x (star x)).trace = star x ⬝ᵥ (M *ᵥ x) := by
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

/-- Pure-projector tomography: two complex matrices that have the same trace pairing against
every rank-one unit projector `vecMulVec ψ.ofLp (star ψ.ofLp)` (`‖ψ‖ = 1`) are equal. -/
theorem eq_of_unit_projector_trace_eq {ρ σ : Matrix ι ι ℂ}
    (h : ∀ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 →
      (ρ * vecMulVec ψ.ofLp (star ψ.ofLp)).trace =
        (σ * vecMulVec ψ.ofLp (star ψ.ofLp)).trace) :
    ρ = σ := by
  apply eq_of_dotProduct_mulVec_eq
  intro x
  let v : EuclideanSpace ℂ ι := WithLp.toLp 2 x
  by_cases hv : v = 0
  · have hx : x = 0 := congrArg WithLp.ofLp hv
    simp [hx]
  · set r : ℝ := ‖v‖
    have hr_pos : 0 < r := norm_pos_iff.mpr hv
    have hr_ne : r ≠ 0 := hr_pos.ne'
    let ψ : EuclideanSpace ℂ ι := r⁻¹ • v
    have hψ : ‖ψ‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_ne]
    have hproj := h ψ hψ
    rw [trace_mul_vecMulVec_self_star, trace_mul_vecMulVec_self_star] at hproj
    have hx_eq : x = (r : ℂ) • ψ.ofLp := by
      ext i
      simp only [ψ, WithLp.ofLp_smul, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
        Complex.ofReal_inv]
      have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
      rw [← mul_assoc, mul_inv_cancel₀ hrc, one_mul]
    rw [hx_eq]
    have hscale : ∀ M : Matrix ι ι ℂ,
        star ((r : ℂ) • ψ.ofLp) ⬝ᵥ (M *ᵥ ((r : ℂ) • ψ.ofLp)) =
          ((r : ℂ) * (r : ℂ)) * (star ψ.ofLp ⬝ᵥ (M *ᵥ ψ.ofLp)) := by
      intro M
      rw [star_smul, Complex.star_def, Complex.conj_ofReal, Matrix.mulVec_smul,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
    rw [hscale ρ, hscale σ, hproj]

/-- Two matrices agree in trace against all observables iff they agree on rank-one unit
projectors. -/
theorem forall_trace_eq_iff_unit_projector_trace_eq (ρ σ : Matrix ι ι ℂ) :
    (∀ X : Matrix ι ι ℂ, (ρ * X).trace = (σ * X).trace) ↔
      ∀ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 →
        (ρ * vecMulVec ψ.ofLp (star ψ.ofLp)).trace =
          (σ * vecMulVec ψ.ofLp (star ψ.ofLp)).trace := by
  refine ⟨fun h ψ _ => h _, fun h X => ?_⟩
  rw [eq_of_unit_projector_trace_eq h]

/-- Strengthened Busch density uniqueness: a positive semidefinite trace-one density matrix
representing `ω : RecordFunctional ι` is uniquely determined by its Born probabilities on
rank-one unit projectors alone. -/
theorem record_density_unique_of_projectors (ω : RecordFunctional ι) :
    ∃! ρ : Matrix ι ι ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      ∀ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 →
        ω.expectation (vecMulVec ψ.ofLp (star ψ.ofLp)) =
          (ρ * vecMulVec ψ.ofLp (star ψ.ofLp)).trace := by
  obtain ⟨ρ, ⟨hp, ht, hω⟩, _⟩ := record_density_unique ω
  refine ⟨ρ, ⟨hp, ht, fun ψ _ => hω _⟩, ?_⟩
  intro σ ⟨_, _, hσ⟩
  apply eq_of_unit_projector_trace_eq
  intro ψ hψ
  exact (hσ ψ hψ).symm.trans (hω _)

/-- Two Busch record functionals are equal iff they assign the same Born expectation to every
rank-one unit projector. -/
theorem recordFunctional_eq_iff_unit_projectors (ω₁ ω₂ : RecordFunctional ι) :
    ω₁ = ω₂ ↔
      ∀ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 →
        ω₁.expectation (vecMulVec ψ.ofLp (star ψ.ofLp)) =
          ω₂.expectation (vecMulVec ψ.ofLp (star ψ.ofLp)) := by
  refine ⟨fun h ψ _ => by rw [h], fun h => ?_⟩
  have hd : recordDensity ω₁.expectation = recordDensity ω₂.expectation := by
    apply eq_of_unit_projector_trace_eq
    intro ψ hψ
    rw [← trace_recordDensity, ← trace_recordDensity]
    exact h ψ hψ
  have hexp : ω₁.expectation = ω₂.expectation := by
    ext A
    rw [trace_recordDensity, trace_recordDensity, hd]
  cases ω₁
  cases ω₂
  cases hexp
  rfl

end Tomography

/-! ## 2. Cyclic 3-Ket Bargmann Invariant -/

section Bargmann

variable {ι : Type*} [Fintype ι]

/-- Overlap Gram pair-data `G i j = ⟪ψ i, ψ j⟫_ℂ` of an indexed ket family, viewed as
`Clocks.PairData` so directed loop products specialize `Clocks.cycleProd`. -/
def ketOverlapData {n : Type*} (ψ : n → EuclideanSpace ℂ ι) : Clocks.PairData n ℂ :=
  fun i j => ⟪ψ i, ψ j⟫_ℂ

/-- Cyclic 3-ket Bargmann invariant `Δ₃(ψ₀, ψ₁, ψ₂) = ⟪ψ₀, ψ₁⟫ ⟪ψ₁, ψ₂⟫ ⟪ψ₂, ψ₀⟫`
(Bargmann 1964; mirrors Physlib `QuantumInfo/States/Pure/BargmannInvariant.lean`, Apache-2.0),
defined as `Clocks.cycleProd` on `ketOverlapData ψ` along the 3-cycle `0 → 1 → 2 → 0`. -/
def bargmannInvariant (ψ : Fin 3 → EuclideanSpace ℂ ι) : ℂ :=
  Clocks.cycleProd (ketOverlapData ψ) id

/-- Explicit product expansion of `bargmannInvariant`. -/
theorem bargmannInvariant_eq (ψ : Fin 3 → EuclideanSpace ℂ ι) :
    bargmannInvariant ψ = ⟪ψ 0, ψ 1⟫_ℂ * ⟪ψ 1, ψ 2⟫_ℂ * ⟪ψ 2, ψ 0⟫_ℂ := by
  simp [bargmannInvariant, ketOverlapData, Clocks.cycleProd, Fin.prod_univ_three,
    Clocks.cycleNext, mul_assoc]

/-- The 3-ket Bargmann invariant equals the trace of the ordered product of the three ket-bra
outer products `P_k = |ψ_k⟩⟨ψ_k|`; this holds unconditionally, including for orthogonal kets. -/
theorem bargmann_eq_trace_projectors (ψ : Fin 3 → EuclideanSpace ℂ ι) :
    let P := fun k : Fin 3 => vecMulVec (ψ k).ofLp (star (ψ k).ofLp)
    bargmannInvariant ψ = (P 0 * P 1 * P 2).trace := by
  intro P
  have hinner : ∀ j k : Fin 3, star (ψ j).ofLp ⬝ᵥ (ψ k).ofLp = ⟪ψ j, ψ k⟫_ℂ := by
    intro j k
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hsmul_right : ∀ (c : ℂ) (u v : ι → ℂ), vecMulVec u (c • v) = c • vecMulVec u v := by
    intro c u v
    ext i j
    simp [vecMulVec_apply, mul_left_comm]
  dsimp only [P]
  rw [bargmannInvariant_eq, vecMulVec_mul_vecMulVec, hsmul_right, smul_mul_assoc,
    vecMulVec_mul_vecMulVec, hsmul_right, smul_smul, trace_smul, trace_vecMulVec,
    dotProduct_comm ((ψ 0).ofLp), hinner 0 1, hinner 1 2, hinner 2 0, smul_eq_mul]

/-- For unit kets (`‖ψ k‖ = 1`), Cauchy–Schwarz bounds the Bargmann invariant by `‖Δ₃‖ ≤ 1`. -/
theorem norm_bargmann_le_one {ψ : Fin 3 → EuclideanSpace ℂ ι}
    (hψ : ∀ k : Fin 3, ‖ψ k‖ = 1) :
    ‖bargmannInvariant ψ‖ ≤ 1 := by
  have hcs : ∀ i j : Fin 3, ‖⟪ψ i, ψ j⟫_ℂ‖ ≤ 1 := by
    intro i j
    calc
      ‖⟪ψ i, ψ j⟫_ℂ‖ ≤ ‖ψ i‖ * ‖ψ j‖ := norm_inner_le_norm (ψ i) (ψ j)
      _ = 1 := by rw [hψ i, hψ j, mul_one]
  rw [bargmannInvariant_eq, norm_mul, norm_mul]
  have h01 : ‖⟪ψ 0, ψ 1⟫_ℂ‖ * ‖⟪ψ 1, ψ 2⟫_ℂ‖ ≤ 1 := by
    calc
      ‖⟪ψ 0, ψ 1⟫_ℂ‖ * ‖⟪ψ 1, ψ 2⟫_ℂ‖ ≤ 1 * ‖⟪ψ 1, ψ 2⟫_ℂ‖ :=
        mul_le_mul_of_nonneg_right (hcs 0 1) (norm_nonneg _)
      _ = ‖⟪ψ 1, ψ 2⟫_ℂ‖ := one_mul _
      _ ≤ 1 := hcs 1 2
  calc
    ‖⟪ψ 0, ψ 1⟫_ℂ‖ * ‖⟪ψ 1, ψ 2⟫_ℂ‖ * ‖⟪ψ 2, ψ 0⟫_ℂ‖ ≤ 1 * ‖⟪ψ 2, ψ 0⟫_ℂ‖ :=
      mul_le_mul_of_nonneg_right h01 (norm_nonneg _)
    _ = ‖⟪ψ 2, ψ 0⟫_ℂ‖ := one_mul _
    _ ≤ 1 := hcs 2 0

/-- Reversing the cyclic order `(0, 1, 2) ↦ (0, 2, 1)` conjugates the Bargmann invariant. -/
theorem bargmann_reverse_eq_star (ψ : Fin 3 → EuclideanSpace ℂ ι) :
    bargmannInvariant (fun k => ψ (![0, 2, 1] k)) = star (bargmannInvariant ψ) := by
  rw [bargmannInvariant_eq, bargmannInvariant_eq]
  have h0 : (![0, 2, 1] : Fin 3 → Fin 3) 0 = 0 := rfl
  have h1 : (![0, 2, 1] : Fin 3 → Fin 3) 1 = 2 := rfl
  have h2 : (![0, 2, 1] : Fin 3 → Fin 3) 2 = 1 := rfl
  rw [h0, h1, h2]
  simp only [star_mul, Complex.star_def, inner_conj_symm]
  ring

/-- Local U(1) ket phase shifts `ψ k ↦ exp(i θ_k) • ψ k` act on `ketOverlapData` as a
unit-modulus `Clocks.shiftAction` with gauge factors `u k = exp(-i θ_k)`. -/
theorem ketOverlapData_phase_eq_shiftAction {n : Type*}
    (ψ : n → EuclideanSpace ℂ ι) (θ : n → ℝ) :
    ketOverlapData (fun k => Complex.exp (Complex.I * (θ k : ℂ)) • ψ k) =
      Clocks.shiftAction
        (fun k => Units.mk0 (Complex.exp (-Complex.I * (θ k : ℂ))) (Complex.exp_ne_zero _))
        (ketOverlapData ψ) := by
  funext i j
  simp only [ketOverlapData, Clocks.shiftAction, Units.val_mk0, inner_smul_left, inner_smul_right]
  have hconj : (starRingEnd ℂ) (Complex.exp (Complex.I * (θ i : ℂ))) =
      Complex.exp (-Complex.I * (θ i : ℂ)) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hinv : (Complex.exp (-Complex.I * (θ j : ℂ)))⁻¹ =
      Complex.exp (Complex.I * (θ j : ℂ)) := by
    rw [← Complex.exp_neg, neg_mul_eq_neg_mul, neg_neg]
  rw [hconj, hinv]
  ring

/-- Phase/clock gauge invariance of the Bargmann invariant: independent ket phase rotations
`ψ k ↦ exp(i θ_k) • ψ k` leave `bargmannInvariant` unchanged via `Clocks.cycleProd_shiftAction`. -/
theorem bargmann_phase_invariant (ψ : Fin 3 → EuclideanSpace ℂ ι) (θ : Fin 3 → ℝ) :
    bargmannInvariant (fun k => Complex.exp (Complex.I * (θ k : ℂ)) • ψ k) =
      bargmannInvariant ψ := by
  unfold bargmannInvariant
  rw [ketOverlapData_phase_eq_shiftAction, Clocks.cycleProd_shiftAction]

end Bargmann

/-! ## 3. Purity / Frobenius Measurement Stability -/

section PurityStability

variable {ι : Type*} [Fintype ι]

/-- Cauchy–Schwarz for the Hilbert–Schmidt inner product expressed via `PageCurve.purity`
(mirrors Mathlib PR #46537, Apache-2.0): `‖Tr(Aᴴ B)‖ ≤ √purity(A) · √purity(B)`. -/
theorem trace_mul_norm_le_sqrt_purity (A B : Matrix ι ι ℂ) :
    ‖(Aᴴ * B).trace‖ ≤ Real.sqrt (PageCurve.purity A) * Real.sqrt (PageCurve.purity B) := by
  let vecOf : Matrix ι ι ℂ → EuclideanSpace ℂ (ι × ι) :=
    fun M => WithLp.toLp 2 (fun p : ι × ι => M p.1 p.2)
  have hinner : ∀ X Y : Matrix ι ι ℂ, ⟪vecOf X, vecOf Y⟫_ℂ = (Xᴴ * Y).trace := by
    intro X Y
    simp only [vecOf, PiLp.inner_apply, RCLike.inner_apply']
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hnorm : ∀ X : Matrix ι ι ℂ, ‖vecOf X‖ = Real.sqrt (PageCurve.purity X) := by
    intro X
    have hsq : ‖vecOf X‖ ^ 2 = PageCurve.purity X := by
      have hre := congrArg (RCLike.re (K := ℂ)) (hinner X X)
      rw [inner_self_eq_norm_sq] at hre
      exact hre
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [← hinner A B, ← hnorm A, ← hnorm B]
  exact norm_inner_le_norm (vecOf A) (vecOf B)

/-- Left-unconjugated Frobenius trace bound: `‖Tr(A B)‖ ≤ √purity(A) · √purity(B)` for all
complex square matrices `A, B`. -/
theorem trace_mul_norm_le_sqrt_purity_left (A B : Matrix ι ι ℂ) :
    ‖(A * B).trace‖ ≤ Real.sqrt (PageCurve.purity A) * Real.sqrt (PageCurve.purity B) := by
  have h := trace_mul_norm_le_sqrt_purity Aᴴ B
  rwa [conjTranspose_conjTranspose, PageCurve.purity_conjTranspose] at h

/-- Hilbert–Schmidt measurement stability complementing `OrderFinding.readout_stable`: for
Hermitian matrices `ρ, σ, E`, the Born readout discrepancy is bounded by
`√purity(ρ - σ) · √purity(E)`. -/
theorem readout_stable_of_purity {ρ σ E : Matrix ι ι ℂ}
    (_hρ : ρ.IsHermitian) (_hσ : σ.IsHermitian) (_hE : E.IsHermitian) :
    ‖((ρ - σ) * E).trace‖ ≤
      Real.sqrt (PageCurve.purity (ρ - σ)) * Real.sqrt (PageCurve.purity E) :=
  trace_mul_norm_le_sqrt_purity_left (ρ - σ) E

/-- Real-part readout stability matching the left-hand side of `OrderFinding.readout_stable`:
`|Re Tr(ρ E) - Re Tr(σ E)| ≤ √purity(ρ - σ) · √purity(E)`. -/
theorem readout_re_stable_of_purity {ρ σ E : Matrix ι ι ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (hE : E.IsHermitian) :
    |(ρ * E).trace.re - (σ * E).trace.re| ≤
      Real.sqrt (PageCurve.purity (ρ - σ)) * Real.sqrt (PageCurve.purity E) := by
  have hsub : (ρ * E).trace.re - (σ * E).trace.re = (((ρ - σ) * E).trace).re := by
    simp [sub_mul, Matrix.trace_sub, Complex.sub_re]
  rw [hsub]
  exact (Complex.abs_re_le_norm _).trans (readout_stable_of_purity hρ hσ hE)

end PurityStability

/-! ## 4. Robertson–Schrödinger Uncertainty Inequality -/

section Uncertainty

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real Born mean `μ_ρ(X) = Re Tr(ρ X)` of an observable `X` in state `ρ`. -/
def obsMean (ρ X : Matrix ι ι ℂ) : ℝ :=
  (ρ * X).trace.re

/-- Observable `X` centered by its real expectation `X - μ_ρ(X) • 1`. -/
def obsCentered (ρ X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  X - (obsMean ρ X : ℂ) • (1 : Matrix ι ι ℂ)

/-- Born variance `Var_ρ(X) = Re Tr(ρ (X - μ_ρ(X) • 1)²)` of `X` in state `ρ`. -/
def obsVariance (ρ X : Matrix ι ι ℂ) : ℝ :=
  (ρ * (obsCentered ρ X ^ 2)).trace.re

/-- Symmetrized Born covariance `Cov_ρ(A, B) = (1/2) Re Tr(ρ (A₀ B₀ + B₀ A₀))` of centered
observables `A₀, B₀`. -/
def obsCovariance (ρ A B : Matrix ι ι ℂ) : ℝ :=
  (1 / 2) * (ρ * (obsCentered ρ A * obsCentered ρ B + obsCentered ρ B * obsCentered ρ A)).trace.re

theorem isHermitian_obsCentered {X : Matrix ι ι ℂ} (ρ : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    (obsCentered ρ X).IsHermitian := by
  unfold obsCentered Matrix.IsHermitian
  rw [conjTranspose_sub, hX.eq, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    conjTranspose_one]

omit [DecidableEq ι] in
private theorem trace_mul_conj_of_hermitian {ρ X Y : Matrix ι ι ℂ}
    (hρ : ρ.IsHermitian) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    star ((ρ * (X * Y)).trace) = (ρ * (Y * X)).trace := by
  rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul,
    hY.eq, hX.eq, hρ.eq, trace_mul_comm]

omit [DecidableEq ι] in
private theorem trace_posSemidef_mul_sq_nonneg {ρ M : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    0 ≤ (ρ * (Mᴴ * M)).trace := by
  rw [← Matrix.mul_assoc, trace_mul_cycle]
  exact (hρ.mul_mul_conjTranspose_same M).trace_nonneg

/-- Variance of any Hermitian observable in a positive semidefinite state is nonnegative. -/
theorem obsVariance_nonneg {ρ X : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hX : X.IsHermitian) :
    0 ≤ obsVariance ρ X := by
  have hsq : obsCentered ρ X ^ 2 = (obsCentered ρ X)ᴴ * obsCentered ρ X := by
    rw [sq, (isHermitian_obsCentered ρ hX).eq]
  unfold obsVariance
  rw [hsq]
  exact (Complex.nonneg_iff.mp (trace_posSemidef_mul_sq_nonneg hρ)).1

private theorem centered_commutator_eq (ρ A B : Matrix ι ι ℂ) :
    obsCentered ρ A * obsCentered ρ B - obsCentered ρ B * obsCentered ρ A =
      A * B - B * A := by
  unfold obsCentered
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Robertson–Schrödinger uncertainty inequality** (Robertson 1929; Schrödinger 1930; mirrors
Physlib `Physlib/ProbabilisticTheory/CStarAlgebra/Uncertainty.lean`, Apache-2.0):
for any positive semidefinite matrix `ρ` and Hermitian observables `A, B`,
`Cov_ρ(A, B)² + (1/4) ‖Tr(ρ (AB - BA))‖² ≤ Var_ρ(A) · Var_ρ(B)`. -/
theorem robertson_schrodinger_uncertainty {ρ A B : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    obsCovariance ρ A B ^ 2 + (1 / 4) * ‖(ρ * (A * B - B * A)).trace‖ ^ 2 ≤
      obsVariance ρ A * obsVariance ρ B := by
  let A₀ := obsCentered ρ A
  let B₀ := obsCentered ρ B
  have hA₀ : A₀.IsHermitian := isHermitian_obsCentered ρ hA
  have hB₀ : B₀.IsHermitian := isHermitian_obsCentered ρ hB
  let z : ℂ := (ρ * (A₀ * B₀)).trace
  have hstar_z : star z = (ρ * (B₀ * A₀)).trace :=
    trace_mul_conj_of_hermitian hρ.isHermitian hA₀ hB₀
  have hcov_eq : obsCovariance ρ A B = z.re := by
    unfold obsCovariance
    change (1 / 2) * (ρ * (A₀ * B₀ + B₀ * A₀)).trace.re = z.re
    rw [Matrix.mul_add, trace_add]
    change (1 / 2) * (z + (ρ * (B₀ * A₀)).trace).re = z.re
    rw [← hstar_z, Complex.add_re, Complex.star_def, Complex.conj_re]
    ring
  have hcomm_center : A₀ * B₀ - B₀ * A₀ = A * B - B * A := centered_commutator_eq ρ A B
  have hcomm_sq : (1 / 4) * ‖(ρ * (A * B - B * A)).trace‖ ^ 2 = z.im ^ 2 := by
    rw [← hcomm_center, Matrix.mul_sub, trace_sub]
    change (1 / 4) * ‖z - (ρ * (B₀ * A₀)).trace‖ ^ 2 = z.im ^ 2
    rw [← hstar_z, ← Complex.normSq_eq_norm_sq]
    have hdiff : z - star z = ⟨0, 2 * z.im⟩ := by
      apply Complex.ext
      · simp
      · simp; ring
    rw [hdiff, Complex.normSq_mk]
    ring
  have hquad : ∀ c : ℂ, 0 ≤ obsVariance ρ A + 2 * (c * z).re + Complex.normSq c * obsVariance ρ B := by
    intro c
    have hnn := (Complex.nonneg_iff.mp
      (trace_posSemidef_mul_sq_nonneg (M := A₀ + c • B₀) hρ)).1
    have hexp : (A₀ + c • B₀)ᴴ * (A₀ + c • B₀) =
        A₀ ^ 2 + c • (A₀ * B₀) + star c • (B₀ * A₀) + (star c * c) • (B₀ ^ 2) := by
      rw [conjTranspose_add, conjTranspose_smul, hA₀.eq, hB₀.eq]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, sq]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hexp] at hnn
    simp only [Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul,
      Complex.add_re] at hnn
    have hterm1 : (ρ * A₀ ^ 2).trace.re = obsVariance ρ A := rfl
    have hterm4 : ((star c * c) * (ρ * B₀ ^ 2).trace).re =
        Complex.normSq c * obsVariance ρ B := by
      have hc2 : star c * c = (Complex.normSq c : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj]
      rw [hc2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rfl
    have hterm23 : (c * z).re + (star c * (ρ * (B₀ * A₀)).trace).re = 2 * (c * z).re := by
      have hre_conj : (star (c * z)).re = (c * z).re := Complex.conj_re (c * z)
      rw [← hstar_z, ← star_mul, mul_comm z c, hre_conj]
      ring
    change 0 ≤ (ρ * A₀ ^ 2).trace.re + (c * z).re +
      (star c * (ρ * (B₀ * A₀)).trace).re + ((star c * c) * (ρ * B₀ ^ 2).trace).re at hnn
    linarith
  have hnormSq_le : Complex.normSq z ≤ obsVariance ρ A * obsVariance ρ B := by
    have hVB_nn : 0 ≤ obsVariance ρ B := obsVariance_nonneg hρ hB
    rcases eq_or_lt_of_le hVB_nn with hVB0 | hVB_pos
    · rw [← hVB0, mul_zero]
      by_contra hlt
      have hpos_z : 0 < Complex.normSq z :=
        (Complex.normSq_nonneg z).lt_of_ne' (fun h0 => hlt (le_of_eq h0))
      let t : ℝ := (obsVariance ρ A + 1) / (2 * Complex.normSq z)
      have hq := hquad (-(t : ℂ) * star z)
      rw [← hVB0, mul_zero, add_zero] at hq
      have hcz : ((-(t : ℂ) * star z) * z).re = -t * Complex.normSq z := by
        have hmul : (-(t : ℂ) * star z) * z = ((-t * Complex.normSq z : ℝ) : ℂ) := by
          rw [mul_assoc, Complex.star_def, mul_comm ((starRingEnd ℂ) z) z, Complex.mul_conj]
          push_cast
          ring
        rw [hmul, Complex.ofReal_re]
      rw [hcz] at hq
      have hcancel : 2 * (-t * Complex.normSq z) = -(obsVariance ρ A + 1) := by
        dsimp [t]
        field_simp [hpos_z.ne']
      linarith
    · set v : ℝ := obsVariance ρ B
      have hv_ne : v ≠ 0 := hVB_pos.ne'
      let c : ℂ := -((v : ℂ)⁻¹) * star z
      have hq := hquad c
      have hcz : (c * z).re = -(Complex.normSq z / v) := by
        have hmul : c * z = ((-(Complex.normSq z / v) : ℝ) : ℂ) := by
          dsimp [c]
          rw [mul_assoc, mul_comm ((starRingEnd ℂ) z) z, Complex.mul_conj]
          push_cast
          ring
        rw [hmul, Complex.ofReal_re]
      have hcnorm : Complex.normSq c * v = Complex.normSq z / v := by
        dsimp [c]
        rw [map_mul, Complex.normSq_neg, map_inv₀, Complex.normSq_ofReal, Complex.normSq_conj]
        field_simp [hv_ne]
      rw [hcz, hcnorm] at hq
      have hsub : 0 ≤ obsVariance ρ A - Complex.normSq z / v := by linarith
      have hmul := mul_nonneg hsub hVB_pos.le
      have hexpand : (obsVariance ρ A - Complex.normSq z / v) * v =
          obsVariance ρ A * v - Complex.normSq z := by
        field_simp [hv_ne]
      linarith
  have hlhs : obsCovariance ρ A B ^ 2 + (1 / 4) * ‖(ρ * (A * B - B * A)).trace‖ ^ 2 =
      Complex.normSq z := by
    rw [hcov_eq, hcomm_sq, Complex.normSq_apply]
    ring
  rwa [hlhs]

/-- **Heisenberg–Robertson uncertainty inequality**:
`(1/4) ‖Tr(ρ (AB - BA))‖² ≤ Var_ρ(A) · Var_ρ(B)` for any positive semidefinite `ρ` and
Hermitian `A, B`. -/
theorem heisenberg_robertson_uncertainty {ρ A B : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (1 / 4) * ‖(ρ * (A * B - B * A)).trace‖ ^ 2 ≤ obsVariance ρ A * obsVariance ρ B := by
  have hrs := robertson_schrodinger_uncertainty hρ hA hB
  nlinarith [sq_nonneg (obsCovariance ρ A B)]

/-- Operational Robertson–Schrödinger uncertainty directly on a Busch `RecordFunctional ι`. -/
theorem record_robertson_schrodinger_uncertainty (ω : RecordFunctional ι)
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    let ρ := (record_density_unique ω).exists.choose
    obsCovariance ρ A B ^ 2 + (1 / 4) * ‖ω.expectation (A * B - B * A)‖ ^ 2 ≤
      obsVariance ρ A * obsVariance ρ B := by
  intro ρ
  have hspec := (record_density_unique ω).exists.choose_spec
  rw [hspec.2.2 (A * B - B * A)]
  exact robertson_schrodinger_uncertainty hspec.1 hA hB

/-- Multi-observable quantum correlation matrix `G i j = Tr(ρ (O₀ i * O₀ j))` of a family
`O : m → Matrix ι ι ℂ` of observables in state `ρ` (Robertson 1934). -/
def uncertaintyMatrix {m : Type*} (ρ : Matrix ι ι ℂ) (O : m → Matrix ι ι ℂ) : Matrix m m ℂ :=
  Matrix.of fun i j => (ρ * (obsCentered ρ (O i) * obsCentered ρ (O j))).trace

/-- Decomposition of the multi-observable correlation matrix into symmetric covariance plus
half the commutator expectation. -/
theorem uncertaintyMatrix_apply_decomp {m : Type*} {ρ : Matrix ι ι ℂ} {O : m → Matrix ι ι ℂ}
    (hρ : ρ.IsHermitian) (hO : ∀ k, (O k).IsHermitian) (i j : m) :
    uncertaintyMatrix ρ O i j =
      (obsCovariance ρ (O i) (O j) : ℂ) +
        (1 / 2 : ℂ) * (ρ * (O i * O j - O j * O i)).trace := by
  let A₀ := obsCentered ρ (O i)
  let B₀ := obsCentered ρ (O j)
  have hA₀ := isHermitian_obsCentered ρ (hO i)
  have hB₀ := isHermitian_obsCentered ρ (hO j)
  let z : ℂ := (ρ * (A₀ * B₀)).trace
  have hstar_z : star z = (ρ * (B₀ * A₀)).trace :=
    trace_mul_conj_of_hermitian hρ hA₀ hB₀
  have hcov : obsCovariance ρ (O i) (O j) = z.re := by
    unfold obsCovariance
    change (1 / 2) * (ρ * (A₀ * B₀ + B₀ * A₀)).trace.re = z.re
    rw [Matrix.mul_add, trace_add]
    change (1 / 2) * (z + (ρ * (B₀ * A₀)).trace).re = z.re
    rw [← hstar_z, Complex.add_re, Complex.star_def, Complex.conj_re]
    ring
  have hcomm : A₀ * B₀ - B₀ * A₀ = O i * O j - O j * O i :=
    centered_commutator_eq ρ (O i) (O j)
  change z = (obsCovariance ρ (O i) (O j) : ℂ) + (1 / 2 : ℂ) * (ρ * (O i * O j - O j * O i)).trace
  rw [hcov, ← hcomm, Matrix.mul_sub, trace_sub]
  change z = (z.re : ℂ) + (1 / 2 : ℂ) * (z - (ρ * (B₀ * A₀)).trace)
  rw [← hstar_z]
  apply Complex.ext
  · simp
  · simp; ring

/-- **Multi-observable Robertson positivity:** for any finite family `O : m → Matrix ι ι ℂ` of
Hermitian observables and any positive semidefinite `ρ`, `uncertaintyMatrix ρ O` is positive
semidefinite. -/
theorem uncertaintyMatrix_posSemidef {m : Type*} [Fintype m]
    {ρ : Matrix ι ι ℂ} {O : m → Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hO : ∀ k, (O k).IsHermitian) :
    (uncertaintyMatrix ρ O).PosSemidef := by
  let G := uncertaintyMatrix ρ O
  have hGH : G.IsHermitian := by
    ext i j
    simp only [G, uncertaintyMatrix, Matrix.conjTranspose_apply, Matrix.of_apply]
    exact trace_mul_conj_of_hermitian hρ.isHermitian
      (isHermitian_obsCentered ρ (hO j)) (isHermitian_obsCentered ρ (hO i))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hGH fun x => ?_
  let M : Matrix ι ι ℂ := ∑ j : m, x j • obsCentered ρ (O j)
  have hM_adj : Mᴴ = ∑ i : m, star (x i) • obsCentered ρ (O i) := by
    simp only [M, conjTranspose_sum, conjTranspose_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(isHermitian_obsCentered ρ (hO i)).eq]
  have hprod : ρ * (Mᴴ * M) =
      ∑ i : m, ∑ j : m,
        (star (x i) * x j) • (ρ * (obsCentered ρ (O i) * obsCentered ρ (O j))) := by
    rw [hM_adj, Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [M]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sum, Matrix.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.mul_smul, smul_smul]
  have hquad : star x ⬝ᵥ (G *ᵥ x) = (ρ * (Mᴴ * M)).trace := by
    rw [hprod, trace_sum]
    simp only [dotProduct, Matrix.mulVec, G, uncertaintyMatrix, Matrix.of_apply, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [trace_smul, smul_eq_mul]
    ring
  rw [hquad]
  exact trace_posSemidef_mul_sq_nonneg hρ

/-- **Robertson determinant inequality:** the determinant of the `m`-observable quantum
correlation matrix is real and nonnegative (`0 ≤ det G`). -/
theorem uncertaintyMatrix_det_nonneg {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix ι ι ℂ} {O : m → Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hO : ∀ k, (O k).IsHermitian) :
    0 ≤ (uncertaintyMatrix ρ O).det := by
  have hG := uncertaintyMatrix_posSemidef hρ hO
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hG.nonneg
  change uncertaintyMatrix ρ O = B * Bᴴ at hB
  rw [hB, Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.mul_conj]
  exact_mod_cast Complex.normSq_nonneg B.det

end Uncertainty

/-! ## 5. Sylvester Single-Cut Rank-Loss Inequality -/

section Sylvester

/-- **Sylvester's rank inequality for linear maps** (mirrors Mathlib PR #43065, Apache-2.0):
for composable linear maps `B : U →ₗ[K] Mid` and `A : Mid →ₗ[K] W` over a field `K` with
finite-dimensional intermediate space `Mid`,
`finrank(range A) + finrank(range B) ≤ finrank(range (A ∘ B)) + finrank(Mid)`. -/
theorem finrank_range_add_finrank_range_le
    {K U Mid W : Type*} [Field K]
    [AddCommGroup U] [Module K U]
    [AddCommGroup Mid] [Module K Mid] [FiniteDimensional K Mid]
    [AddCommGroup W] [Module K W]
    (A : Mid →ₗ[K] W) (B : U →ₗ[K] Mid) :
    Module.finrank K (LinearMap.range A) + Module.finrank K (LinearMap.range B) ≤
      Module.finrank K (LinearMap.range (A.comp B)) + Module.finrank K Mid := by
  let A' : LinearMap.range B →ₗ[K] W := A.domRestrict (LinearMap.range B)
  have hrange : LinearMap.range A' = LinearMap.range (A.comp B) := by
    ext w
    simp only [A', LinearMap.mem_range, LinearMap.domRestrict_apply, LinearMap.comp_apply,
      Subtype.exists]
    constructor
    · rintro ⟨m, ⟨u, rfl⟩, rfl⟩
      exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨B u, ⟨u, rfl⟩, rfl⟩
  let incl : LinearMap.ker A' →ₗ[K] LinearMap.ker A :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hincl : Function.Injective incl := by
    intro x y hxy
    have hval : (incl x).1 = (incl y).1 := congrArg Subtype.val hxy
    exact Subtype.ext (Subtype.ext hval)
  have hker_le : Module.finrank K (LinearMap.ker A') ≤ Module.finrank K (LinearMap.ker A) :=
    LinearMap.finrank_le_finrank_of_injective hincl
  have hrn_A' := LinearMap.finrank_range_add_finrank_ker A'
  have hrn_A := LinearMap.finrank_range_add_finrank_ker A
  rw [hrange] at hrn_A'
  omega

/-- **Sylvester's rank inequality for matrices**: for `A : Matrix l m K` and `B : Matrix m n K`
over a field `K`, `rank(A) + rank(B) ≤ rank(A * B) + |m|`. -/
theorem rank_mul_add_rank_le
    {K l m n : Type*} [Field K] [Fintype m] [Fintype n]
    (A : Matrix l m K) (B : Matrix m n K) :
    A.rank + B.rank ≤ (A * B).rank + Fintype.card m := by
  have hsylv := finrank_range_add_finrank_range_le A.mulVecLin B.mulVecLin
  have hmid : Module.finrank K (m → K) = Fintype.card m := Module.finrank_pi K
  rw [← Matrix.mulVecLin_mul, hmid] at hsylv
  exact hsylv

/-- **Single-cut rank-loss lower bound** extending `Whole.matLeftMul_rank`: for left
multiplication `Whole.matLeftMul A` on `|ι| × |ι|` matrices followed by any linear readout
`P : Matrix ι ι K →ₗ[K] Out`, the observed slice rank is at least
`|ι| * rank(A) - nullity(P)`. -/
theorem cut_readout_rank_ge
    {K ι Out : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    [AddCommGroup Out] [Module K Out]
    (A : Matrix ι ι K) (P : Matrix ι ι K →ₗ[K] Out) :
    Fintype.card ι * A.rank - Module.finrank K (LinearMap.ker P) ≤
      Module.finrank K (LinearMap.range (P.comp (Whole.matLeftMul A))) := by
  have hsylv := finrank_range_add_finrank_range_le P (Whole.matLeftMul A)
  have hrn_P := LinearMap.finrank_range_add_finrank_ker P
  rw [Whole.matLeftMul_rank] at hsylv
  omega

/-- Addition form of `cut_readout_rank_ge` without natural subtraction:
`|ι| * rank(A) ≤ rank(P ∘ L_A) + nullity(P)`. -/
theorem cut_readout_rank_add_nullity_ge
    {K ι Out : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    [AddCommGroup Out] [Module K Out]
    (A : Matrix ι ι K) (P : Matrix ι ι K →ₗ[K] Out) :
    Fintype.card ι * A.rank ≤
      Module.finrank K (LinearMap.range (P.comp (Whole.matLeftMul A))) +
        Module.finrank K (LinearMap.ker P) := by
  have hsylv := finrank_range_add_finrank_range_le P (Whole.matLeftMul A)
  have hrn_P := LinearMap.finrank_range_add_finrank_ker P
  rw [Whole.matLeftMul_rank] at hsylv
  omega

end Sylvester

end

end Unification.Quantum

#print axioms Unification.Quantum.eq_of_dotProduct_mulVec_eq
#print axioms Unification.Quantum.trace_mul_vecMulVec_self_star
#print axioms Unification.Quantum.eq_of_unit_projector_trace_eq
#print axioms Unification.Quantum.forall_trace_eq_iff_unit_projector_trace_eq
#print axioms Unification.Quantum.record_density_unique_of_projectors
#print axioms Unification.Quantum.recordFunctional_eq_iff_unit_projectors
#print axioms Unification.Quantum.bargmannInvariant_eq
#print axioms Unification.Quantum.bargmann_eq_trace_projectors
#print axioms Unification.Quantum.norm_bargmann_le_one
#print axioms Unification.Quantum.bargmann_reverse_eq_star
#print axioms Unification.Quantum.ketOverlapData_phase_eq_shiftAction
#print axioms Unification.Quantum.bargmann_phase_invariant
#print axioms Unification.Quantum.trace_mul_norm_le_sqrt_purity
#print axioms Unification.Quantum.trace_mul_norm_le_sqrt_purity_left
#print axioms Unification.Quantum.readout_stable_of_purity
#print axioms Unification.Quantum.readout_re_stable_of_purity
#print axioms Unification.Quantum.isHermitian_obsCentered
#print axioms Unification.Quantum.trace_mul_conj_of_hermitian
#print axioms Unification.Quantum.trace_posSemidef_mul_sq_nonneg
#print axioms Unification.Quantum.obsVariance_nonneg
#print axioms Unification.Quantum.centered_commutator_eq
#print axioms Unification.Quantum.robertson_schrodinger_uncertainty
#print axioms Unification.Quantum.heisenberg_robertson_uncertainty
#print axioms Unification.Quantum.record_robertson_schrodinger_uncertainty
#print axioms Unification.Quantum.uncertaintyMatrix_apply_decomp
#print axioms Unification.Quantum.uncertaintyMatrix_posSemidef
#print axioms Unification.Quantum.uncertaintyMatrix_det_nonneg
#print axioms Unification.Quantum.finrank_range_add_finrank_range_le
#print axioms Unification.Quantum.rank_mul_add_rank_le
#print axioms Unification.Quantum.cut_readout_rank_ge
#print axioms Unification.Quantum.cut_readout_rank_add_nullity_ge
