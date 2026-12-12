import Unification.OmegaMoves

/-!
# Fourier diagonalization of the centered torus Laplacian

On each difference diagonal, the centered finite Fourier transform turns the
Laplacian into multiplication by the squared frequency plus the squared diagonal
index. The zero mode is the scalar identity.
-/

namespace Unification.CenteredKernel

open Matrix Whole
open scoped BigOperators

variable {N : ℕ} [NeZero N]

/-- The centered symbol at row frequency `k` and difference diagonal `d`. -/
noncomputable def centeredSymbol (k d : Fin N) : ℂ :=
  ((k.val : ℂ) - (N / 2 : ℕ)) ^ 2 + ((ZMod.finEquiv N d).valMinAbs : ℂ) ^ 2

/-- Replace the column index by the row minus the column. -/
private def differenceCoordinates : Square N ℂ ≃ₗ[ℂ] Square N ℂ where
  toFun W := Matrix.of fun i d => W i (i - d)
  invFun W := Matrix.of fun i j => W i (i - j)
  left_inv W := by ext i j; simp
  right_inv W := by ext i j; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

-- The columns are the characters with exponents k - floor(N/2).
private noncomputable def synthesis (ζ : ℂ) : Square N ℂ :=
  Matrix.of fun i k => (ζ ^ i.val) ^ k.val / (ζ ^ i.val) ^ (N / 2)

private noncomputable def analysis (ζ : ℂ) : Square N ℂ :=
  Matrix.of fun k i => ((synthesis ζ : Square N ℂ) i k)⁻¹ / N

private theorem synthesis_analysis_entry {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) (i l k : Fin N) :
    synthesis ζ i k * analysis ζ k l =
      ((ζ ^ i.val / ζ ^ l.val) ^ (N / 2))⁻¹ / N * (ζ ^ i.val / ζ ^ l.val) ^ k.val := by
  have hζ := hz.ne_zero (NeZero.ne N)
  simp only [synthesis, analysis, Matrix.of_apply, div_pow]
  field_simp [pow_ne_zero _ hζ]

private theorem synthesis_mul_analysis {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) :
    (synthesis ζ : Square N ℂ) * analysis ζ = 1 := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hζ := hz.ne_zero (NeZero.ne N)
  ext i l
  rw [Matrix.mul_apply]
  simp only [synthesis_analysis_entry hz, ← Finset.mul_sum]
  by_cases h : i = l
  · subst l
    simp [pow_ne_zero _ hζ, hN]
  · let x := ζ ^ i.val / ζ ^ l.val
    have hx : x ≠ 1 := by
      intro heq
      exact h (Fin.ext (hz.pow_inj i.isLt l.isLt ((div_eq_one_iff_eq
        (pow_ne_zero _ hζ)).mp heq)))
    have hxN : x ^ N = 1 := by
      dsimp [x]
      rw [div_pow, ← pow_mul, ← pow_mul, Nat.mul_comm i.val N, Nat.mul_comm l.val N,
        pow_mul, pow_mul, hz.pow_eq_one]
      simp
    have hsum : ∑ k : Fin N, x ^ k.val = 0 := by
      rw [Fin.sum_univ_eq_sum_range]
      exact (mul_eq_zero.mp (by rw [geom_sum_mul, hxN, sub_self])).resolve_right (sub_ne_zero.mpr hx)
    change (x ^ (N / 2))⁻¹ / N * (∑ k : Fin N, x ^ k.val) = _
    rw [hsum, mul_zero]
    simp [h]

/-- The centered finite Fourier transform, separately on each difference diagonal.
The output indices are the row frequency and the difference diagonal. -/
noncomputable def centeredFourier {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) :
    Square N ℂ ≃ₗ[ℂ] Square N ℂ where
  toFun W := analysis ζ * differenceCoordinates W
  invFun A := differenceCoordinates.symm (synthesis ζ * A)
  left_inv W := by
    dsimp only
    rw [← Matrix.mul_assoc, synthesis_mul_analysis hz, one_mul, LinearEquiv.symm_apply_apply]
  right_inv A := by
    dsimp only
    rw [LinearEquiv.apply_symm_apply, ← Matrix.mul_assoc,
      mul_eq_one_comm.mp (synthesis_mul_analysis hz), one_mul]
  map_add' W V := by rw [map_add, Matrix.mul_add]
  map_smul' c W := by simp

private theorem centeredKernel_eq_sum {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) (i l : Fin N) (b : ℂ) :
    centeredKernel N (N / 2) b (ζ ^ i.val / ζ ^ l.val) =
      ∑ k : Fin N, synthesis ζ i k * (((k.val : ℂ) - (N / 2 : ℕ)) ^ 2 + b ^ 2) *
        analysis ζ k l := by
  unfold centeredKernel
  rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_right_comm (synthesis ζ i k), synthesis_analysis_entry hz]
  ring

private theorem centeredLaplacian_differenceCoordinates {ζ : ℂ} (hz : IsPrimitiveRoot ζ N)
    (W : Square N ℂ) :
    differenceCoordinates (centeredLaplacian N ζ W) =
      synthesis ζ * Matrix.of (fun k d => centeredSymbol k d * centeredFourier hz W k d) := by
  ext i d
  change (∑ l : Fin N, centeredKernel N (N / 2) ((ZMod.finEquiv N (i - (i - d))).valMinAbs : ℂ)
      (ζ ^ i.val / ζ ^ l.val) * W l (l - (i - (i - d)))) = _
  simp only [sub_sub_cancel, centeredKernel_eq_sum hz, Finset.sum_mul]
  rw [Finset.sum_comm, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  change _ = synthesis ζ i k * (centeredSymbol k d * ∑ l, analysis ζ k l * W l (l - d))
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by unfold centeredSymbol; ring

/-- In centered Fourier coordinates the Laplacian multiplies each mode by its symbol. -/
theorem centeredLaplacian_fourier {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) (W : Square N ℂ)
    (k d : Fin N) :
    centeredFourier hz (centeredLaplacian N ζ W) k d =
      centeredSymbol k d * centeredFourier hz W k d := by
  change ((analysis ζ : Square N ℂ) * differenceCoordinates (centeredLaplacian N ζ W)) k d = _
  rw [centeredLaplacian_differenceCoordinates hz, ← Matrix.mul_assoc,
    mul_eq_one_comm.mp (synthesis_mul_analysis hz), one_mul]
  rfl

/-- The centered symbol vanishes exactly at row frequency `N / 2` on the main diagonal. -/
theorem centeredSymbol_eq_zero (k d : Fin N) :
    centeredSymbol k d = 0 ↔ k.val = N / 2 ∧ d = 0 := by
  constructor
  · intro h
    let a : ℤ := (k.val : ℤ) - Nat.cast (N / 2)
    let b : ℤ := (ZMod.finEquiv N d).valMinAbs
    have hh : ((a ^ 2 + b ^ 2 : ℤ) : ℂ) = 0 := by
      simpa only [a, b, centeredSymbol, Int.cast_add, Int.cast_pow, Int.cast_sub,
        Int.cast_natCast] using h
    have hab : a ^ 2 + b ^ 2 = 0 := by exact_mod_cast hh
    have ha : a = 0 := by nlinarith [sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a]
    refine ⟨?_, (ZMod.finEquiv N).injective ?_⟩
    · have hval : (k.val : ℤ) = Nat.cast (N / 2) := sub_eq_zero.mp ha
      exact_mod_cast hval
    · simpa only [map_zero] using (ZMod.valMinAbs_eq_zero _).mp hb
  · rintro ⟨hk, rfl⟩
    simp [centeredSymbol, hk]

/-- The sole possible Fourier mode in the kernel is the constant main diagonal. -/
theorem centeredLaplacian_ker_le_scalars {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) :
    LinearMap.ker (centeredLaplacian N ζ) ≤ ℂ ∙ (1 : Square N ℂ) := by
  intro W hW
  let A := centeredFourier hz W
  let k₀ : Fin N := ⟨N / 2, Nat.div_lt_self (Nat.pos_of_ne_zero (NeZero.ne N)) (by decide)⟩
  have hζ := hz.ne_zero (NeZero.ne N)
  have support (k d : Fin N) (h : k ≠ k₀ ∨ d ≠ 0) : A k d = 0 := by
    have hsym : centeredSymbol k d ≠ 0 := by
      rw [ne_eq, centeredSymbol_eq_zero]
      exact fun ⟨hk, hd⟩ => h.elim (fun hn => hn (Fin.ext hk)) (fun hn => hn hd)
    have hh := centeredLaplacian_fourier hz W k d
    rw [LinearMap.mem_ker.mp hW, map_zero, Matrix.zero_apply] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left hsym
  apply Submodule.mem_span_singleton.mpr
  refine ⟨A k₀ 0, ?_⟩
  have reconstruct := (centeredFourier hz).symm_apply_apply W
  change (differenceCoordinates : Square N ℂ ≃ₗ[ℂ] Square N ℂ).symm
    (synthesis ζ * A) = W at reconstruct
  rw [← reconstruct]
  ext i j
  change A k₀ 0 * (1 : Square N ℂ) i j = ∑ k, synthesis ζ i k * A k (i - j)
  rw [Finset.sum_eq_single_of_mem k₀ (Finset.mem_univ k₀)
    (fun k _ hk => by rw [support k (i - j) (Or.inl hk), mul_zero])]
  have hcenter : synthesis ζ i k₀ = 1 := by
    simp [synthesis, k₀, pow_ne_zero _ hζ]
  rw [hcenter, one_mul, Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij, support k₀ (i - j) (Or.inr (sub_ne_zero.mpr hij))]

/-- A linear inverse modulo scalars exists for every positive size and every primitive root. -/
theorem centeredLaplacian_exists_inverseModScalars {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) :
    ∃ inv, InverseModScalars ℂ (centeredLaplacian N ζ) inv :=
  OmegaMoves.exists_inverseModScalars_of_ker_le 0 _ (centeredLaplacian_ker_le_scalars hz)

private theorem centered_torus_half_side (N : ℕ) [NeZero N] :
    ∃ (I J : Fin (N / 2) ↪ Fin N), (∀ i j, I i ≠ J j) ∧
      Nonempty (SideLift (centeredLaplacian N (Complex.exp (2 * Real.pi * Complex.I / N))) I J) := by
  obtain ⟨m, rfl | rfl⟩ : ∃ m, N = 2 * m ∨ N = 2 * m + 1 := ⟨N / 2, by omega⟩
  · rw [show (2 * m) / 2 = m by omega]
    have : NeZero m := ⟨fun hm => (NeZero.ne (2 * m)) (by simp [hm])⟩
    refine ⟨firstHalf m, secondHalf m, ?_, even_centered_half_side m⟩
    intro i j h
    have hh := congrArg Fin.val h
    change i.val = m + j.val at hh
    omega
  · rw [show (2 * m + 1) / 2 = m by omega]
    let I := (firstHalf m).trans (Fin.castLEEmb (by omega : 2 * m ≤ 2 * m + 1))
    let J := (secondHalf m).trans (Fin.castLEEmb (by omega : 2 * m ≤ 2 * m + 1))
    refine ⟨I, J, ?_, odd_centered_half_side m _
      (Complex.isPrimitiveRoot_exp _ (NeZero.ne (2 * m + 1))) I J⟩
    intro i j h
    have hh := congrArg Fin.val h
    change i.val = m + j.val at hh
    omega

/-- For the standard exponential root at every positive size, the centered torus
field admits a linear inverse modulo scalars and its vorticity polarization
restricts to multiplication at side `N / 2`. -/
theorem centered_torus_polar_restriction (N : ℕ) [NeZero N] :
    let Δ := centeredLaplacian N (Complex.exp (2 * Real.pi * Complex.I / N))
    ∃ inv, InverseModScalars ℂ Δ inv ∧
      ∃ (E F : Square (N / 2) ℂ →ₗ[ℂ] Square N ℂ)
        (D : Square N ℂ →ₗ[ℂ] Square (N / 2) ℂ),
        ∀ A B, D (zeitlinField ℂ Δ inv (E A + F B) -
          zeitlinField ℂ Δ inv (E A) - zeitlinField ℂ Δ inv (F B)) = A * B := by
  dsimp only
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  let Δ := centeredLaplacian N ζ
  obtain ⟨inv, hinv⟩ :=
    centeredLaplacian_exists_inverseModScalars (Complex.isPrimitiveRoot_exp N (NeZero.ne N))
  obtain ⟨I, J, apart, ⟨H⟩⟩ := centered_torus_half_side N
  obtain ⟨E, F, D, polar⟩ :=
    OmegaMoves.matrixMul_restricts_streamPolar Δ I J apart J.injective H
  -- Converting from streamfunction to vorticity reverses the commutator.
  refine ⟨inv, hinv, Δ.comp E, Δ.comp F, -D, fun A B => ?_⟩
  let Q (S : Square N ℂ) := Δ S * S - S * Δ S
  have eval (S : Square N ℂ) : zeitlinField ℂ Δ inv (Δ S) = -Q S := by
    obtain ⟨c, hc⟩ := hinv S
    rw [zeitlinField, hc, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one, add_sub_add_right_eq_sub]
    simp [Q]
  change (-D) (zeitlinField ℂ Δ inv (Δ (E A) + Δ (F B)) -
    zeitlinField ℂ Δ inv (Δ (E A)) - zeitlinField ℂ Δ inv (Δ (F B))) = A * B
  rw [← map_add, eval, eval, eval, LinearMap.neg_apply, ← map_neg]
  have h : -(-Q (E A + F B) - -Q (E A) - -Q (F B)) =
      Δ (E A) * F B - F B * Δ (E A) + (Δ (F B) * E A - E A * Δ (F B)) := by
    simp only [Q, map_add, Matrix.add_mul, Matrix.mul_add]
    abel
  rw [h, polar]

end Unification.CenteredKernel

#print axioms Unification.CenteredKernel.synthesis_analysis_entry
#print axioms Unification.CenteredKernel.synthesis_mul_analysis
#print axioms Unification.CenteredKernel.centeredKernel_eq_sum
#print axioms Unification.CenteredKernel.centeredLaplacian_differenceCoordinates
#print axioms Unification.CenteredKernel.centeredLaplacian_fourier
#print axioms Unification.CenteredKernel.centeredSymbol_eq_zero
#print axioms Unification.CenteredKernel.centeredLaplacian_ker_le_scalars
#print axioms Unification.CenteredKernel.centeredLaplacian_exists_inverseModScalars
#print axioms Unification.CenteredKernel.centered_torus_half_side
#print axioms Unification.CenteredKernel.centered_torus_polar_restriction
