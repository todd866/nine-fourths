import Unification.CenteredKernel
import Unification.ShearMultiplicity
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# The spectral zeta function of the centered shear sector

On the odd torus of size `2*K+1`, the main difference diagonal has centered
Fourier frequencies from `-K` through `K`. Removing the scalar mode leaves two
modes of each positive magnitude. The normalized trace of the spectral power
`Δ^(-s/2)` on this sector therefore converges to the Riemann zeta function
on its Dirichlet half-plane.
-/

namespace Unification.ShearSpectralZeta

open CenteredKernel Matrix Whole Filter
open scoped BigOperators Topology

/-- Row in the centered Fourier transform for a signed nonconstant shear mode. -/
def row {K : ℕ} : Mode K → Fin (2*K+1)
  | .inl i => ⟨K - (i.val + 1), by omega⟩
  | .inr i => ⟨K + (i.val + 1), by omega⟩

/-- These labels enumerate every shear Fourier row except the scalar row exactly once. -/
theorem row_bijective (K : ℕ) : Function.Bijective
    (fun u : Mode K ↦ (⟨row u, by cases u <;> simp only [row] <;> omega⟩ :
      {k : Fin (2*K+1) // k.val ≠ K})) := by
  constructor
  · intro u v h
    have h' := congrArg (fun k : {k : Fin (2*K+1) // k.val ≠ K} ↦ k.val.val) h
    cases u <;> cases v <;> simp_all [row, Fin.ext_iff] <;> omega
  · rintro ⟨⟨k,hk⟩,h₀⟩
    change k ≠ K at h₀
    by_cases h : k < K
    · refine ⟨.inl ⟨K - 1 - k, by omega⟩, ?_⟩
      apply Subtype.ext
      apply Fin.ext
      simp only [row]
      omega
    · refine ⟨.inr ⟨k - K - 1, by omega⟩, ?_⟩
      apply Subtype.ext
      apply Fin.ext
      simp only [row]
      omega

/-- The centered Laplacian's computed eigenvalue on a shear Fourier coordinate. -/
theorem shear_symbol {K : ℕ} (u : Mode K) :
    centeredSymbol (row u) 0 = (magnitude u : ℂ)^2 := by
  have hhalf : (2*K+1)/2 = K := by omega
  cases u with
  | inl i =>
    have hi : i.val+1 ≤ K := i.isLt
    simp [centeredSymbol, row, magnitude, hhalf, Nat.cast_sub hi]
    ring
  | inr i => simp [centeredSymbol, row, magnitude, hhalf]

theorem centeredLaplacian_shear_fourier {K : ℕ} {ζ : ℂ}
    (hz : IsPrimitiveRoot ζ (2*K+1)) (W : Square (2*K+1) ℂ) (u : Mode K) :
    centeredFourier hz (centeredLaplacian (2*K+1) ζ W) (row u) 0 =
      (magnitude u : ℂ)^2 * centeredFourier hz W (row u) 0 := by
  rw [centeredLaplacian_fourier, shear_symbol]

/-- A single shear coefficient, transformed back to a vorticity matrix. -/
noncomputable def shearMode {K : ℕ} {ζ : ℂ} (hz : IsPrimitiveRoot ζ (2*K+1))
    (u : Mode K) : Square (2*K+1) ℂ :=
  (centeredFourier hz).symm (Matrix.single (row u) 0 1)

theorem shearMode_ne_zero {K : ℕ} {ζ : ℂ} (hz : IsPrimitiveRoot ζ (2*K+1))
    (u : Mode K) : shearMode hz u ≠ 0 := by
  intro h
  have he := congrArg (centeredFourier hz) h
  have := congrFun (congrFun he (row u)) 0
  simp [shearMode] at this

/-- In physical coordinates the shear mode is a diagonal matrix. -/
theorem shearMode_diagonal {K : ℕ} {ζ : ℂ} (hz : IsPrimitiveRoot ζ (2*K+1))
    (u : Mode K) : shearMode hz u = diagonal (shearMode hz u).diag := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [Matrix.diag]
  · rw [Matrix.diagonal_apply_ne _ hij]
    change ∑ l, _ * (Matrix.single (row u) 0 (1 : ℂ)) l (i-j) = 0
    apply Finset.sum_eq_zero
    intro l _
    have hd : 0 ≠ i-j := fun h ↦ hij (sub_eq_zero.mp h.symm)
    simp [Matrix.single, hd]

/-- The signed rows give genuine eigenvectors of the physical operator. -/
theorem shearMode_eigen {K : ℕ} {ζ : ℂ} (hz : IsPrimitiveRoot ζ (2*K+1))
    (u : Mode K) : centeredLaplacian (2*K+1) ζ (shearMode hz u) =
      (magnitude u : ℂ)^2 • shearMode hz u := by
  apply (centeredFourier hz).injective
  ext k d
  rw [centeredLaplacian_fourier, map_smul]
  simp only [shearMode, LinearEquiv.apply_symm_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : k = row u
  · subst k
    by_cases hd : d = 0
    · subst d
      rw [shear_symbol]
    · simp [Matrix.single, Ne.symm hd]
  · simp [Matrix.single, Ne.symm h]

/-- Matrix of the spectral power of the centered Laplacian in nonzero shear Fourier coordinates. -/
noncomputable def shearPower (K : ℕ) (s : ℂ) : Matrix (Mode K) (Mode K) ℂ :=
  diagonal (fun u ↦ centeredSymbol (row u) 0 ^ (-s/2))

private theorem square_cpow {n : ℕ} (s : ℂ) :
    ((n : ℂ)^2) ^ (-s/2) = 1 / (n : ℂ)^s := by
  have h := Complex.cpow_mul_ofReal_nonneg (x := (n : ℝ)) (by positivity) 2 (-s/2)
  simp only [Real.rpow_two, Complex.ofReal_pow, Complex.ofReal_natCast,
    Complex.ofReal_ofNat] at h
  rw [← h, show (2 : ℂ) * (-s/2) = -s by ring, Complex.cpow_neg, one_div]

/-- The factor of two in the shear trace is exactly the signed-mode multiplicity. -/
theorem half_shear_trace (K : ℕ) (s : ℂ) :
    (shearPower K s).trace / 2 = ∑ i ∈ Finset.range K, 1 / (i+1 : ℂ)^s := by
  simp only [shearPower, Matrix.trace_diagonal, shear_symbol, square_cpow,
    Fintype.sum_sum_type, magnitude, Sum.elim_inl, Sum.elim_inr, Nat.cast_add, Nat.cast_one]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ 1 / ((i : ℂ) + 1)^s)]
  ring

/-- Dirichlet-half-plane convergence of the normalized trace as the torus size grows. -/
theorem half_shear_trace_tendsto {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun K ↦ (shearPower K s).trace / 2) atTop (𝓝 (riemannZeta s)) := by
  simp_rw [half_shear_trace]
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  apply HasSum.tendsto_sum_nat
  apply Summable.hasSum
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℂ)^s) 1).mpr
      (Complex.summable_one_div_nat_cpow.mpr hs)

/-- Every diagonal stream function gives stationary vorticity for the centered Euler field. -/
theorem diagonal_shear_stationary {N : ℕ} [NeZero N] (ζ : ℂ)
    {inv : Square N ℂ →ₗ[ℂ] Square N ℂ}
    (hinv : InverseModScalars ℂ (centeredLaplacian N ζ) inv) (a : Fin N → ℂ) :
    zeitlinField ℂ (centeredLaplacian N ζ) inv (centeredLaplacian N ζ (diagonal a)) = 0 := by
  let W := centeredLaplacian N ζ (diagonal a)
  have hW : W = diagonal W.diag := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.diag]
    · rw [Matrix.diagonal_apply_ne _ hij]
      change ∑ l, _ * (diagonal a) l (l-(i-j)) = 0
      apply Finset.sum_eq_zero
      intro l _
      have hn : l ≠ l-(i-j) := fun e ↦ hij (sub_eq_zero.mp (sub_eq_self.mp e.symm))
      simp [Matrix.diagonal_apply_ne _ hn]
  obtain ⟨c, hc⟩ := hinv (diagonal a)
  change inv W * W - W * inv W = 0
  change inv W = _ at hc
  rw [hc, add_mul, mul_add, smul_mul_assoc, Matrix.mul_smul, one_mul, mul_one]
  have hcomm : diagonal a * W = W * diagonal a := by
    conv_lhs => rw [hW]
    conv_rhs => rw [hW]
    exact (Matrix.commute_diagonal a W.diag).eq
  rw [hcomm, sub_self]

end Unification.ShearSpectralZeta

#print axioms Unification.ShearSpectralZeta.row_bijective
#print axioms Unification.ShearSpectralZeta.shear_symbol
#print axioms Unification.ShearSpectralZeta.centeredLaplacian_shear_fourier
#print axioms Unification.ShearSpectralZeta.shearMode_ne_zero
#print axioms Unification.ShearSpectralZeta.shearMode_diagonal
#print axioms Unification.ShearSpectralZeta.shearMode_eigen
#print axioms Unification.ShearSpectralZeta.normalizedShearMultiplicity_eq
#print axioms Unification.ShearSpectralZeta.half_shear_trace
#print axioms Unification.ShearSpectralZeta.half_shear_trace_tendsto
#print axioms Unification.ShearSpectralZeta.diagonal_shear_stationary
