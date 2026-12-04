import Whole.ZeitlinHardness

/-!
# One real skew-symmetric input for the spherical Euler–Zeitlin readout

The indices split into source, middle, target and unused blocks. The guard makes
the shifted entries of the Hoppe–Yau stencil vanish on the two paths used by
the readout. Ladder coefficients elsewhere are arbitrary.
-/

namespace Whole.ZeitlinSphericalBlock

open Matrix

variable {n : ℕ} {U : Type*} [Fintype U]

/-- Three equal active blocks and an arbitrary unused block. -/
abbrev Index (n : ℕ) (U : Type*) := Fin n ⊕ (Fin n ⊕ (Fin n ⊕ U))

abbrev source (i : Fin n) : Index n U := .inl i
abbrev middle (j : Fin n) : Index n U := .inr (.inl j)
abbrev target (k : Fin n) : Index n U := .inr (.inr (.inl k))
abbrev unused (v : U) : Index n U := .inr (.inr (.inr v))

/-- A real skew-symmetric stream matrix with two independent edge blocks. -/
def stream (X Y : Square n ℝ) : Matrix (Index n U) (Index n U) ℝ
  | .inl i, .inr (.inl j) => X i j
  | .inr (.inl j), .inl i => -X i j
  | .inr (.inl j), .inr (.inr (.inl k)) => Y j k
  | .inr (.inr (.inl k)), .inr (.inl j) => -Y j k
  | _, _ => 0

omit [Fintype U] in
theorem stream_skew (X Y : Square n ℝ) :
    (stream (U := U) X Y).transpose = -stream X Y := by
  ext (i | j | k | u) (i' | j' | k' | u') <;> simp [stream]

theorem stream_trace_zero (X Y : Square n ℝ) :
    (stream (U := U) X Y).trace = 0 := by
  apply Finset.sum_eq_zero
  rintro (i | j | k | u) _ <;> rfl

omit [Fintype U] in
@[simp] theorem stream_unused_right (X Y : Square n ℝ) (a : Index n U) (u : U) :
    stream X Y a (unused u) = 0 := by
  rcases a with (i | j | k | z) <;> rfl

omit [Fintype U] in
@[simp] theorem stream_unused_left (X Y : Square n ℝ) (a : Index n U) (u : U) :
    stream X Y (unused u) a = 0 := by
  rcases a with (i | j | k | z) <;> rfl

/-- Only the source-middle and middle-target entries of the Laplacian image matter.
The remaining entries of `L` may be nonzero. -/
theorem commutator_readout (X Y : Square n ℝ)
    (L : Matrix (Index n U) (Index n U) ℝ) (c : ℝ) (w : Index n U → ℝ)
    (hIJ : ∀ i j, L (source i) (middle j) =
      (c - 2 * w (source i) * w (middle j)) * X i j)
    (hJT : ∀ j k, L (middle j) (target k) =
      (c - 2 * w (middle j) * w (target k)) * Y j k) (i k : Fin n) :
    (stream (U := U) X Y * L - L * stream (U := U) X Y) (source i) (target k) =
      2 * (w (source i) - w (target k)) * ∑ j, w (middle j) * X i j * Y j k := by
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type, stream,
    source, target, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [hIJ, hJT]
  ring

/-- Spherical three-term stencil on the block labels; `next` and `prev` are the
adjacent spin indices after transporting them into the chosen partition. -/
def stencil (w : Index n U → ℝ) (c : ℝ) (next prev : Index n U → Index n U)
    (plus minus S : Matrix (Index n U) (Index n U) ℝ) : Matrix (Index n U) (Index n U) ℝ :=
  Matrix.of fun a b => (c - 2 * w a * w b) * S a b +
    plus a b * S (next a) (next b) + minus a b * S (prev a) (prev b)

/-- Shifting either index away from an active middle label into unused coordinates
kills the corresponding stencil term on both readout paths. -/
theorem stencil_readout (X Y : Square n ℝ) (c : ℝ) (w : Index n U → ℝ)
    (next prev : Index n U → Index n U) (plus minus : Matrix (Index n U) (Index n U) ℝ)
    (guardNext : ∀ j, ∃ u, next (middle j) = unused u)
    (guardPrev : ∀ j, ∃ u, prev (middle j) = unused u) (i k : Fin n) :
    let S := stream (U := U) X Y
    let L := stencil w c next prev plus minus S
    (S * L - L * S) (source i) (target k) =
      2 * (w (source i) - w (target k)) * ∑ j, w (middle j) * X i j * Y j k := by
  apply commutator_readout
  · intro i j
    obtain ⟨u,hu⟩ := guardNext j
    obtain ⟨v,hv⟩ := guardPrev j
    simp only [stencil, Matrix.of_apply, hu, hv, stream_unused_right, mul_zero, add_zero]
    rfl
  · intro j k
    obtain ⟨u,hu⟩ := guardNext j
    obtain ⟨v,hv⟩ := guardPrev j
    simp only [stencil, Matrix.of_apply, hu, hv, stream_unused_left, mul_zero, add_zero]
    rfl

/-- With nonzero middle weights and separated source and target weights, one
real commutator gives any matrix product. `scale` can be taken to be the side
length when bounding the conditioning of the linear input encoding. -/
theorem extract_matrix_product (X Y : Square n ℝ) (c scale : ℝ) (hscale : scale ≠ 0)
    (w : Index n U → ℝ) (hm : ∀ j, w (middle j) ≠ 0)
    (apart : ∀ i k, w (source i) ≠ w (target k))
    (next prev : Index n U → Index n U) (plus minus : Matrix (Index n U) (Index n U) ℝ)
    (guardNext : ∀ j, ∃ u, next (middle j) = unused u)
    (guardPrev : ∀ j, ∃ u, prev (middle j) = unused u) (i k : Fin n) :
    let Z := Matrix.of fun i j => scale / w (middle j) * X i j
    let S := stream (U := U) Z Y
    let L := stencil w c next prev plus minus S
    (S * L - L * S) (source i) (target k) / (2 * (w (source i) - w (target k)) * scale) =
      (X * Y) i k := by
  dsimp only
  rw [stencil_readout _ _ _ _ _ _ _ _ guardNext guardPrev]
  have entry (j : Fin n) : w (middle j) * (scale / w (middle j) * X i j) * Y j k =
      scale * (X i j * Y j k) := by field_simp [hm j]
  simp only [Matrix.of_apply, entry, ← Finset.mul_sum, Matrix.mul_apply]
  field_simp [hscale, sub_ne_zero.mpr (apart i k)]


omit [Fintype U] in
/-- The three-term stencil sends skew-symmetric matrices to skew-symmetric
matrices when the two ladder coefficient matrices are symmetric. -/
theorem stencil_skew (w : Index n U → ℝ) (c : ℝ) (next prev : Index n U → Index n U)
    (plus minus S : Matrix (Index n U) (Index n U) ℝ)
    (hplus : plus.transpose = plus) (hminus : minus.transpose = minus)
    (hS : S.transpose = -S) :
    (stencil w c next prev plus minus S).transpose = -stencil w c next prev plus minus S := by
  have skew (a b) : S b a = -S a b := congrFun (congrFun hS a) b
  have symm₁ (a b) : plus b a = plus a b := congrFun (congrFun hplus a) b
  have symm₂ (a b) : minus b a = minus a b := congrFun (congrFun hminus a) b
  have hcoef (x y : ℝ) : 2 * x * y = 2 * y * x := by
    rw [mul_assoc, mul_comm x y, ← mul_assoc]
  ext a b
  simp only [Matrix.transpose_apply, stencil, Matrix.of_apply, Matrix.neg_apply]
  rw [skew a b, skew (next a) (next b), skew (prev a) (prev b), symm₁ a b, symm₂ a b,
    hcoef (w b) (w a)]
  simp only [mul_neg, neg_add]

section Transport

variable {N : ℕ} [NeZero N]

/-- Diagonal spin coefficient of the spherical three-term stencil; conventionally
`c = 2s(s+1)` and `weight a = a - s` in the spin basis. -/
def spinDiagonal (weight : Fin N → ℝ) (c : ℝ) : Square N ℝ :=
  Matrix.of fun a b => c - 2 * weight a * weight b

omit [Fintype U] in
/-- Relabelling the indexed three-term Laplacian of the library gives the
same stencil on the source/middle/target/unused partition. -/
theorem localLaplacian_relabel (e : Index n U ≃ Fin N) (weight : Fin N → ℝ) (c : ℝ)
    (plus minus : Square N ℝ) (S : Matrix (Index n U) (Index n U) ℝ) :
    ((localLaplacian (spinDiagonal weight c) plus minus) (S.submatrix e.symm e.symm)).submatrix e e =
      stencil (weight ∘ e) c (fun a => e.symm (e a + 1)) (fun a => e.symm (e a - 1))
        (plus.submatrix e e) (minus.submatrix e e) S := by
  ext a b
  simp [localLaplacian, spinDiagonal, stencil]

/-- A single call of the actual Euler–Zeitlin field on an encoded vorticity
recovers an arbitrary real matrix product. The indexed spin partition, guards,
and inverse-modulo-scalars are explicit premises. -/
theorem zeitlinField_real_product (e : Index n U ≃ Fin N) (weight : Fin N → ℝ)
    (c scale : ℝ) (hscale : scale ≠ 0) (plus minus : Square N ℝ)
    (inv : Square N ℝ →ₗ[ℝ] Square N ℝ)
    (inverse : InverseModScalars ℝ (localLaplacian (spinDiagonal weight c) plus minus) inv)
    (hm : ∀ j, weight (e (middle j)) ≠ 0)
    (apart : ∀ i k, weight (e (source i)) ≠ weight (e (target k)))
    (guardNext : ∀ j, ∃ u, e.symm (e (middle j) + 1) = unused u)
    (guardPrev : ∀ j, ∃ u, e.symm (e (middle j) - 1) = unused u)
    (X Y : Square n ℝ) (i k : Fin n) :
    let Z := Matrix.of fun i j => scale / weight (e (middle j)) * X i j
    let S := (stream (U := U) Z Y).submatrix e.symm e.symm
    let Δ := localLaplacian (spinDiagonal weight c) plus minus
    zeitlinField ℝ Δ inv (Δ S) (e (source i)) (e (target k)) /
      (2 * (weight (e (source i)) - weight (e (target k))) * scale) = (X * Y) i k := by
  let Z := Matrix.of fun i j => scale / weight (e (middle j)) * X i j
  let S := stream (U := U) Z Y
  let SA := S.submatrix e.symm e.symm
  let Δ := localLaplacian (spinDiagonal weight c) plus minus
  change zeitlinField ℝ Δ inv (Δ SA) (e (source i)) (e (target k)) / _ = _
  have cancel : zeitlinField ℝ Δ inv (Δ SA) = SA * Δ SA - Δ SA * SA := by
    obtain ⟨d, hd⟩ := inverse SA
    change inv (Δ SA) = SA + d • 1 at hd
    simp [zeitlinField, hd, add_mul, mul_add]
  rw [cancel]
  have hS : SA.submatrix e e = S := by ext a b; simp [SA]
  have relabel : (SA * Δ SA - Δ SA * SA).submatrix e e =
      S * (Δ SA).submatrix e e - (Δ SA).submatrix e e * S := by
    change (SA * Δ SA).submatrix e e - (Δ SA * SA).submatrix e e = _
    rw [Matrix.submatrix_mul _ _ _ e _ e.bijective,
      Matrix.submatrix_mul _ _ _ e _ e.bijective, hS]
  have h := congrFun (congrFun relabel (source i)) (target k)
  change (SA * Δ SA - Δ SA * SA) (e (source i)) (e (target k)) = _ at h
  rw [h]
  change (S * ((localLaplacian (spinDiagonal weight c) plus minus) (S.submatrix e.symm e.symm)).submatrix e e -
    ((localLaplacian (spinDiagonal weight c) plus minus) (S.submatrix e.symm e.symm)).submatrix e e * S)
    (source i) (target k) / _ = _
  rw [localLaplacian_relabel]
  exact extract_matrix_product X Y c scale hscale (weight ∘ e) hm apart _ _ _ _ guardNext guardPrev i k

end Transport

end Whole.ZeitlinSphericalBlock
