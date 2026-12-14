import Unification.TriadConservation
import Unification.TriadLocality

/-!
# Fourier transfer for the energy-conserving split form

The split nonlinearity on the real cyclic grid has a Fourier coefficient supported on
pairwise sums of input modes. In the convolution from `TriadLocality`, the term
`u · D u` takes the centred-difference symbol at the input mode `k - p`, while
`D (u²)` takes it at the output mode `k`. Together they determine which triads can
contribute to the mode transfer defined in `TriadConservation`.
-/

namespace Unification.Bridges.TriadFourierTransfer

open TriadConservation TriadLocality
open scoped BigOperators Pointwise ZMod

variable {N : ℕ} [NeZero N]

private theorem ofReal_D (u : Grid N) (x : ZMod N) :
    (D u x : ℂ) = centredDifference (fun y => (u y : ℂ)) x := by
  change (((u (x + 1) - u (x - 1)) / 2 : ℝ) : ℂ) = _
  rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_ofNat,
    centredDifference, div_eq_mul_inv, mul_comm]

/-- The Fourier coefficient of the split nonlinearity at `k` is the cyclic convolution
of two input coefficients weighted by the sum of the symbols at `k - p` and `k`,
with normalization `1 / (3 N)`. -/
theorem fourier_nonlinear (u : Grid N) (k : ZMod N) :
    fourier k (nonlinear u) = (3 * (N : ℂ))⁻¹ * ∑ p : ZMod N,
      fourier p u * fourier (k - p) u *
        (centredDifferenceSymbol (k - p) + centredDifferenceSymbol k) := by
  let v : ZMod N → ℂ := fun x => (u x : ℂ)
  let squared : Grid N := WithLp.toLp 2 fun x => u x ^ 2
  have hsquare : (fun x => (squared x : ℂ)) = v * v := by
    funext x
    change ((u x ^ 2 : ℝ) : ℂ) = (u x : ℂ) * (u x : ℂ)
    rw [Complex.ofReal_pow, pow_two]
  have hsplit : (fun x => (nonlinear u x : ℂ)) =
      (3 : ℂ)⁻¹ • (v * centredDifference v + centredDifference (v * v)) := by
    funext x
    change (((1 / 3) * (u x * D u x + D squared x) : ℝ) : ℂ) = _
    simp only [Complex.ofReal_mul, Complex.ofReal_add, one_div, Complex.ofReal_inv,
      Complex.ofReal_ofNat, ofReal_D, hsquare,
      Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.mul_apply, v]
  change 𝓕 (fun x => (nonlinear u x : ℂ)) k = (3 * (N : ℂ))⁻¹ * ∑ p : ZMod N,
    𝓕 v p * 𝓕 v (k - p) * (centredDifferenceSymbol (k - p) + centredDifferenceSymbol k)
  rw [hsplit, map_smul, Pi.smul_apply, smul_eq_mul, map_add, Pi.add_apply,
    dft_mul, dft_centredDifference, dft_mul]
  simp only [dft_centredDifference, mul_inv_rev, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  ring

/-- If the input Fourier coefficients vanish outside `S`, the split nonlinear
coefficient vanishes outside the cyclic sumset `S + S`. -/
theorem fourier_nonlinear_eq_zero_of_notMem_add (u : Grid N) (S : Set (ZMod N))
    (hu : ∀ p ∉ S, fourier p u = 0) {k : ZMod N} (hk : k ∉ S + S) :
    fourier k (nonlinear u) = 0 := by
  rw [fourier_nonlinear]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro p _
  by_cases hp : p ∈ S
  · have hq : k - p ∉ S := fun h => hk (Set.mem_add.mpr ⟨p, hp, k - p, h, by abel⟩)
    simp [hu _ hq]
  · simp [hu _ hp]

/-- If the input Fourier coefficients vanish outside `S`, every mode outside
the cyclic sumset `S + S` has zero energy transfer under the split nonlinearity. -/
theorem transfer_eq_zero_of_notMem_add (u : Grid N) (S : Set (ZMod N))
    (hu : ∀ p ∉ S, fourier p u = 0) {k : ZMod N} (hk : k ∉ S + S) :
    transfer k u = 0 := by
  simp [transfer, map_neg, fourier_nonlinear_eq_zero_of_notMem_add u S hu hk]

#print axioms fourier_nonlinear
#print axioms fourier_nonlinear_eq_zero_of_notMem_add
#print axioms transfer_eq_zero_of_notMem_add

end Unification.Bridges.TriadFourierTransfer
