module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Grain and entropy on the integer lattice

Hadamard's inequality bounds a Gram determinant by the product of the squared row
norms. For an independent family of integer rows, integrality supplies a lower bound
of one. Taking logarithms puts both bounds on the same scale.

## READING (entropy)

For a centred `n`-dimensional Gaussian with positive definite covariance `G`,
`log det G = 2 h(G) − n log(2πe)`, where `h(G)` is its differential entropy.
With `G` a Gram matrix, Hadamard's inequality expresses entropy subadditivity
against the one-dimensional marginals. Integrality supplies the discrete-record
floor in this lattice model. The entropy analogue is that Shannon entropy is
nonnegative, while differential entropy can be arbitrarily negative.

## READING (shorter RH proof)

The shorter RH proof runs this squeeze adelically. In `grh-lean` at `72fead1`,
`New.TwistedLattice.covolumeLe_of_normSqAt_le` gives the conjugate-wise Hadamard
bound, and `New.TwistedLattice.covolume_add_index_nonneg` uses the product formula
to supply the lower bound with index and height terms.
[TwistedLattice.lean at 72fead1](https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/Reduction/Lattices/TwistedLattice.lean)
-/

@[expose] public section

namespace Unification.GrainEntropy

open Matrix InnerProductSpace
open scoped BigOperators InnerProductSpace

/-- Interpret real coordinates in Euclidean space, with its usual two-norm. -/
abbrev rowVector {d : ℕ} (x : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 x

private theorem gram_det_le_prod_norm_sq {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : Fin n → E}
    (hv : LinearIndependent ℝ v) :
    (Matrix.gram ℝ v).det ≤ ∏ i, ‖v i‖ ^ 2 := by
  let b := Module.Basis.span hv
  let : FiniteDimensional ℝ (Submodule.span ℝ (Set.range v)) := Module.Finite.of_basis b
  have hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = Fintype.card (Fin n) :=
    Module.finrank_eq_card_basis b
  let q := gramSchmidtOrthonormalBasis hdim (fun i => b i)
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => q.repr (b j) i
  have hupper : A.IsUpperTriangular :=
    fun _ _ hij => gramSchmidtOrthonormalBasis_inv_triangular' hdim (fun i => b i) hij
  have hcoe (i : Fin n) : (b i : E) = v i := Module.Basis.coe_span_apply hv i
  -- The orthonormal coordinates give the Gram matrix as Aᴴ * A.
  have hgram : Matrix.gram ℝ v = Matrix.gram ℝ (fun i => b i) := by
    ext i j
    change ⟪v i, v j⟫_ℝ = ⟪(b i : E), (b j : E)⟫_ℝ
    rw [hcoe i, hcoe j]
  have hdet : (Matrix.gram ℝ v).det = A.det ^ 2 := by
    rw [hgram, Matrix.gram_eq_conjTranspose_mul q (fun i => b i)]
    change (Aᴴ * A).det = A.det ^ 2
    rw [Matrix.det_mul, Matrix.det_conjTranspose, star_trivial, pow_two]
  have hdiag (i : Fin n) : A i i ^ 2 ≤ ‖v i‖ ^ 2 := by
    have hnorm : ‖b i‖ = ‖v i‖ := congrArg norm (hcoe i)
    have hbound : |A i i| ≤ ‖v i‖ := by
      change |q.repr (b i) i| ≤ ‖v i‖
      rw [q.repr_apply_apply, ← hnorm]
      simpa only [q.norm_eq_one, one_mul] using abs_real_inner_le_norm (q i) (b i)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (A i i)) hbound 2
  calc
    (Matrix.gram ℝ v).det = ∏ i, A i i ^ 2 := by
      rw [hdet, Matrix.det_of_isUpperTriangular hupper, Finset.prod_pow]
    _ ≤ ∏ i, ‖v i‖ ^ 2 := Finset.prod_le_prod₀ (fun i _ => sq_nonneg (A i i)) (fun i _ => hdiag i)

/-- Hadamard's inequality in logarithmic form for real coordinate rows. -/
theorem gram_log_le_sum {n d : ℕ} (v : Fin n → (Fin d → ℝ))
    (hdet : 0 < (Matrix.gram ℝ (fun i => rowVector (v i))).det) :
    Real.log (Matrix.gram ℝ (fun i => rowVector (v i))).det ≤
      ∑ i, Real.log (‖rowVector (v i)‖ ^ 2) := by
  have hv : LinearIndependent ℝ (fun i => rowVector (v i)) :=
    Matrix.linearIndependent_of_det_gram_ne_zero hdet.ne'
  rw [← Real.log_prod (fun i _ => pow_ne_zero _ (norm_ne_zero_iff.mpr (hv.ne_zero i)))]
  exact Real.log_le_log hdet (gram_det_le_prod_norm_sq hv)

#print axioms gram_log_le_sum

/-- Cast an integer row family to real coordinates. -/
def realRows {n d : ℕ} (v : Fin n → (Fin d → ℤ)) : Fin n → (Fin d → ℝ) :=
  fun i k => (v i k : ℝ)

private theorem realRows_independent {n d : ℕ} {v : Fin n → (Fin d → ℤ)}
    (hv : LinearIndependent ℝ (realRows v)) :
    LinearIndependent ℝ (fun i => rowVector (realRows v i)) := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm
  exact hv.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)

/-- The real Gram determinant of integer rows is the cast of an integer determinant. -/
theorem integral_gram_det {n d : ℕ} (v : Fin n → (Fin d → ℤ)) :
    ∃ k : ℤ, (k : ℝ) = (Matrix.gram ℝ (fun i => rowVector (realRows v i))).det := by
  let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => ∑ k, v i k * v j k
  have hM : M.map (Int.castRingHom ℝ) = Matrix.gram ℝ (fun i => rowVector (realRows v i)) := by
    ext i j
    change (↑(∑ k : Fin d, v i k * v j k) : ℝ) =
      ⟪rowVector (realRows v i), rowVector (realRows v j)⟫_ℝ
    simp only [Int.cast_sum, Int.cast_mul, PiLp.inner_apply, RCLike.inner_apply',
      conj_trivial, rowVector, realRows]
  exact ⟨M.det, ((Int.castRingHom ℝ).map_det M).trans (congrArg Matrix.det hM)⟩

/-- Independence makes the integer Gram determinant positive, giving a logarithmic floor. -/
theorem integral_gram_ge_one {n d : ℕ} (v : Fin n → (Fin d → ℤ))
    (hv : LinearIndependent ℝ (realRows v)) :
    1 ≤ (Matrix.gram ℝ (fun i => rowVector (realRows v i))).det ∧
      0 ≤ Real.log (Matrix.gram ℝ (fun i => rowVector (realRows v i))).det := by
  have hpos := (Matrix.posDef_gram_of_linearIndependent (realRows_independent hv)).det_pos
  obtain ⟨k, hk⟩ := integral_gram_det v
  have hkpos : 0 < k := (Int.cast_pos (R := ℝ)).mp (by rwa [hk])
  have hkone : 1 ≤ k := by simpa only [zero_add] using Int.add_one_le_iff.mpr hkpos
  have hfloor : 1 ≤ (Matrix.gram ℝ (fun i => rowVector (realRows v i))).det := by
    rw [← hk, ← Int.cast_one]
    exact Int.cast_le.mpr hkone
  exact ⟨hfloor, Real.log_nonneg hfloor⟩

#print axioms integral_gram_det
#print axioms integral_gram_ge_one

/-- The integer floor and Hadamard bound constrain the row norms and any common upper bound. -/
theorem grain_squeeze {n d : ℕ} (v : Fin n → (Fin d → ℤ))
    (hv : LinearIndependent ℝ (realRows v)) :
    (0 ≤ ∑ i, Real.log (‖rowVector (realRows v i)‖ ^ 2)) ∧
      (0 < n → ∃ i, 1 ≤ ‖rowVector (realRows v i)‖) ∧
      (∀ h : ℝ, (∀ i, ‖rowVector (realRows v i)‖ ^ 2 ≤ Real.exp h) → 0 ≤ (n : ℝ) * h) := by
  have hv' := realRows_independent hv
  have hpos := (Matrix.posDef_gram_of_linearIndependent hv').det_pos
  have hsum := (integral_gram_ge_one v hv).2.trans (gram_log_le_sum (realRows v) hpos)
  have hsq (i : Fin n) : 0 < ‖rowVector (realRows v i)‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (hv'.ne_zero i)) 2
  refine ⟨hsum, ?_, ?_⟩
  · intro hn
    by_contra hexists
    have hshort (i : Fin n) : ‖rowVector (realRows v i)‖ < 1 :=
      lt_of_not_ge fun hi => hexists ⟨i, hi⟩
    have hnonempty : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hlt : (∑ i, Real.log (‖rowVector (realRows v i)‖ ^ 2)) < ∑ _ : Fin n, (0 : ℝ) := by
      refine Finset.sum_lt_sum_of_nonempty hnonempty fun i _ => Real.log_neg (hsq i) ?_
      simpa only [one_pow] using
        pow_lt_pow_left₀ (hshort i) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)
    exact (not_lt_of_ge hsum) (by simpa using hlt)
  · intro h hbound
    apply hsum.trans
    calc
      _ ≤ ∑ _ : Fin n, h := Finset.sum_le_sum fun i _ => by
        simpa only [Real.log_exp] using Real.log_le_log (hsq i) (hbound i)
      _ = (n : ℝ) * h := by simp

#print axioms grain_squeeze

end Unification.GrainEntropy
