import Whole.BlockMul
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The half-side construction in the coordinate basis used for each Laplacian. -/

namespace Whole
open Matrix

abbrev Square (n : ℕ) (R : Type*) := Matrix (Fin n) (Fin n) R

section Readout
variable {R : Type*} [CommRing R] {N m : ℕ}

/-- Read the selected rows by left multiplication, or columns by the transpose. -/
def rowSelector (I : Fin m → Fin N) : Matrix (Fin m) (Fin N) R :=
  of fun i k => if I i = k then 1 else 0

set_option backward.isDefEq.respectTransparency false in
theorem selected_rows {n : Type*} (I : Fin m → Fin N) (A : Matrix (Fin N) n R) (i j) :
    (rowSelector (R := R) I * A) i j = A (I i) j := by
  rw (config := { transparency := .default }) [Matrix.mul_apply]
  simp only [rowSelector, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

set_option backward.isDefEq.respectTransparency false in
theorem selected_cols {n : Type*} (J : Fin m → Fin N) (A : Matrix n (Fin N) R) (i j) :
    (A * (rowSelector (R := R) J)ᵀ) i j = A i (J j) := by
  rw (config := { transparency := .default }) [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, rowSelector, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The three lift properties (i)–(iii) from Proposition Side ⌊N/2⌋. -/
structure SideLift (Δ : Square N R →ₗ[R] Square N R) (I J : Fin m → Fin N) where
  lift : Square m R →ₗ[R] Square N R
  rows : ∀ X i k, lift X (I i) k = 0
  cols : ∀ X k j, lift X k (J j) = 0
  block : ∀ X i j, Δ (lift X) (I i) (J j) = X i j

set_option backward.isDefEq.respectTransparency false in
/-- One linear encoding and one commutator evaluation recover the matrix product. -/
theorem sideLift_one_evaluation (Δ : Square N R →ₗ[R] Square N R)
    (I J : Fin m → Fin N) (distinct : ∀ i j, I i ≠ J j) (hj : Function.Injective J)
    (H : SideLift Δ I J) (X Y : Square m R) :
    let U : Matrix (Fin m) (Fin N) R := rowSelector I
    let V : Matrix (Fin m) (Fin N) R := rowSelector J
    let C := Vᵀ * Y * V
    let S := C + H.lift (X - U * Δ C * Vᵀ)
    U * (Δ S * S - S * Δ S) * Vᵀ = X * Y := by
  intro U V C S
  have uv : U * Vᵀ = 0 := by
    ext i j
    rw [show U = rowSelector I from rfl, selected_rows]
    simp [V, rowSelector, (distinct i j).symm]
  have vv : V * Vᵀ = 1 := by
    ext i j
    rw [show V = rowSelector J from rfl, selected_rows]
    rw (config := { transparency := .default }) [Matrix.one_apply]
    simp [rowSelector, Matrix.transpose_apply, Matrix.of_apply, hj.eq_iff, eq_comm]
  have uc : U * C = 0 := by simp [C, ← Matrix.mul_assoc, uv]
  have cv : C * Vᵀ = Vᵀ * Y := by simp [C, Matrix.mul_assoc, vv]
  have rows Z : U * H.lift Z = 0 := by ext; simp [U, selected_rows, H.rows]
  have cols Z : H.lift Z * Vᵀ = 0 := by ext; simp [V, selected_cols, H.cols]
  have block Z : U * Δ (H.lift Z) * Vᵀ = Z := by ext; simp [U, V, selected_cols, selected_rows, H.block]
  have ds : U * Δ S * Vᵀ = X := by simp only [S, map_add, Matrix.mul_add, Matrix.add_mul, block, add_sub_cancel]
  have us : U * S = 0 := by simp only [S, Matrix.mul_add, uc, rows, add_zero]
  have sv : S * Vᵀ = Vᵀ * Y := by simp only [S, Matrix.add_mul, cv, cols, add_zero]
  rw [Matrix.mul_sub, ← Matrix.mul_assoc U S, us, Matrix.zero_mul, sub_zero, ← Matrix.mul_assoc,
    Matrix.mul_assoc (U * Δ S), sv, ← Matrix.mul_assoc, ds]

/-- A scalar ambiguity in the inverse Laplacian disappears from the commutator. -/
theorem inverse_laplacian_field (Δ inv : Square N R →ₗ[R] Square N R)
    (modScalars : ∀ S, ∃ c : R, inv (Δ S) = S + c • 1) (S : Square N R) :
    inv (Δ S) * Δ S - Δ S * inv (Δ S) = S * Δ S - Δ S * S := by
  obtain ⟨c,hc⟩ := modScalars S
  rw [hc, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  abel

end Readout

section Odd
variable {K : Type*} [Field K] {m : ℕ}

def evenRow (i : Fin m) : Fin (2*m+1) := ⟨2*i.val, by omega⟩
def oddRow (i : Fin m) : Fin (2*m+1) := ⟨2*i.val+1, by omega⟩
def nextEven (i : Fin m) : Fin (2*m+1) := ⟨2*i.val+2, by omega⟩
def prevRow (i : Fin m) : Fin (2*m+1) := ⟨if i.val = 0 then 2*m else 2*i.val-1, by split <;> omega⟩

/-- Free entries on the shifted rectangle (2i+1,2j+2) at odd size. -/
def oddPlacement : Square m K →ₗ[K] Square (2*m+1) K where
  toFun H := of fun u v =>
    if h : u.val % 2 = 1 ∧ 0 < v.val ∧ v.val % 2 = 0 then
      H ⟨u.val / 2, by omega⟩ ⟨(v.val-1)/2, by omega⟩ else 0
  map_add' _ _ := by ext; simp only [of_apply, Matrix.add_apply]; split <;> simp_all only [add_zero]
  map_smul' _ _ := by ext; simp only [of_apply, Matrix.smul_apply, RingHom.id_apply]; split <;> simp_all only [smul_zero]

/-- Only the predecessor on the preceding row can enter the triangular recurrence. -/
theorem odd_predecessor_zero (H : Square m K) (i j : Fin m)
    (earlier : ∀ p : Fin m, p.val < i.val → ∀ q, H p q = 0) :
    oddPlacement H (prevRow i) (evenRow j) = 0 := by
  simp only [oddPlacement, LinearMap.coe_mk, AddHom.coe_mk, of_apply]
  split
  · rename_i h
    apply earlier
    change (if i.val = 0 then 2*m else 2*i.val-1) / 2 < i.val
    have hp := h.1
    change (if i.val = 0 then 2*m else 2*i.val-1) % 2 = 1 at hp
    split at hp <;> split <;> omega
  · rfl

/-- Odd N: a diagonal plus the two simultaneous nearest-neighbour shifts.
The predecessor wraps at the torus boundary and may have coefficient zero on the sphere. -/
theorem odd_stencil_half_lift (Δ : Square (2*m+1) K →ₗ[K] Square (2*m+1) K)
    (a plus minus : Square m K) (hp : ∀ i j, plus i j ≠ 0)
    (stencil : ∀ W i j, Δ W (evenRow i) (oddRow j) =
      a i j * W (evenRow i) (oddRow j) + plus i j * W (oddRow i) (nextEven j) +
        minus i j * W (prevRow i) (evenRow j)) :
    Nonempty (SideLift Δ evenRow oddRow) := by
  let F : Square m K →ₗ[K] Square m K :=
    { toFun := fun H => (Δ (oddPlacement H)).submatrix evenRow oddRow
      map_add' := by intros; ext; simp [submatrix]
      map_smul' := by intros; ext; simp [submatrix] }
  have rows (H : Square m K) i k : oddPlacement H (evenRow i) k = 0 := by
    simp [oddPlacement, evenRow]
  have cols (H : Square m K) k j : oddPlacement H k (oddRow j) = 0 := by
    simp [oddPlacement, oddRow]
  have placed (H : Square m K) i j : oddPlacement H (oddRow i) (nextEven j) = H i j := by
    simp only [oddPlacement, LinearMap.coe_mk, AddHom.coe_mk, of_apply, oddRow, nextEven]
    rw [dite_eq_left (by omega)]
    congr 1 <;> apply Fin.ext <;> simp only <;> omega
  have inj : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro H hz
    have solve (p : ℕ) : ∀ i : Fin m, i.val = p → ∀ j, H i j = 0 := by
      induction p using Nat.strong_induction_on with
      | ind p ih =>
        intro i hi j
        have eq := congrArg (fun M : Square m K => M i j) hz
        change Δ (oddPlacement H) (evenRow i) (oddRow j) = 0 at eq
        rw [stencil, rows, placed, odd_predecessor_zero H i j
          (fun t ht => ih t.val (hi ▸ ht) t rfl)] at eq
        exact (mul_eq_zero.mp (by simpa using eq : plus i j * H i j = 0)).resolve_left (hp i j)
    exact Matrix.ext fun i j => solve i.val i rfl j
  let e := LinearEquiv.ofBijective F ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩
  refine ⟨⟨oddPlacement.comp e.symm.toLinearMap, fun X => rows _, fun X => cols _, ?_⟩⟩
  intro X i j
  exact congrArg (fun M : Square m K => M i j) (e.apply_symm_apply X)

end Odd

/-- The two-term cyclic system on every odd difference diagonal at N = 2m. -/
noncomputable def cyclicStencil {K : Type*} [Field K] {m : ℕ} [NeZero m]
    (a b : ZMod m → K) : (ZMod m → ZMod m → K) →ₗ[K] (ZMod m → ZMod m → K) where
  toFun H d t := a d * H d (t+1) + b d * H d t
  map_add' _ _ := by ext; simp [mul_add]; ring
  map_smul' _ _ := by ext; simp; ring

theorem cyclic_stencil_bijective {K : Type*} [Field K] {m : ℕ} [NeZero m]
    (a b : ZMod m → K) (ha : ∀ d, a d ≠ 0) (period : ∀ d, (-b d / a d)^m ≠ 1) :
    Function.Bijective (cyclicStencil a b) := by
  suffices inj : Function.Injective (cyclicStencil a b) from
    ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩
  apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro H hz
  funext d t
  let q := -b d / a d
  have step (u : ZMod m) : H d (u+1) = q * H d u := by
    have eq := congrFun (congrFun hz d) u
    change a d * H d (u+1) + b d * H d u = 0 at eq
    dsimp [q]
    field_simp [ha d]
    linear_combination eq
  have walk (n : ℕ) : H d (t+n) = q^n * H d t := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, ← add_assoc, step, ih, pow_succ]; ring
  have eq := walk m
  simp only [ZMod.natCast_self, add_zero] at eq
  exact (mul_eq_zero.mp (show (q^m-1)*H d t = 0 by rw [sub_mul, one_mul, ← eq, sub_self])).resolve_left
    (sub_ne_zero.mpr (period d))

/-- Standard torus coordinates at N ≡ 2 (mod 4). -/
theorem odd_period_torus {K : Type*} [Field K] [CharZero K] {m : ℕ} [NeZero m] (hm : Odd m) :
    Function.Bijective (cyclicStencil (m := m) (fun _ => (-1 : K)) (fun _ => -1)) := by
  apply cyclic_stencil_bijective <;> intro d <;> norm_num [hm.neg_one_pow]

/-- In the twisted basis the ratio is −z for z = q^d; odd d gives z^m = −1. -/
theorem even_period_torus {K : Type*} [Field K] [CharZero K] {m : ℕ} [NeZero m] (hm : Even m)
    (z : ZMod m → K) (hz : ∀ d, z d ^ m = -1) :
    Function.Bijective (cyclicStencil (fun d => -(1+(z d)⁻¹)) (fun d => -(1+z d))) := by
  have hn (d) : z d ≠ 0 := by
    intro h
    have e := hz d
    simp [h, NeZero.ne m] at e
  have notneg (d) : z d ≠ -1 := by
    intro h
    have e := hz d
    rw [h, hm.neg_one_pow] at e
    norm_num at e
  have ha (d) : -(1+(z d)⁻¹) ≠ 0 := by
    intro h
    apply notneg d
    field_simp [hn d] at h
    linear_combination -h
  apply cyclic_stencil_bijective _ _ ha
  intro d
  have ratio : -(-(1+z d)) / -(1+(z d)⁻¹) = -z d := by
    apply (div_eq_iff (ha d)).mpr
    field_simp [hn d]
    ring
  rw [ratio, hm.neg_pow, hz]
  norm_num

/-- Two telescoping identities before evaluation at an N-th root of unity. -/
theorem fourier_moments {K : Type*} [CommRing K] (x : K) (N : ℕ) :
    (x-1) * (∑ k ∈ Finset.range N, (k : K)*x^k) =
      N*x^N - x * ∑ k ∈ Finset.range N, x^k ∧
    (x-1) * (∑ k ∈ Finset.range N, (k : K)^2*x^k) =
      (N : K)^2*x^N - x * (2*(∑ k ∈ Finset.range N, (k : K)*x^k) +
        ∑ k ∈ Finset.range N, x^k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [Finset.sum_range_succ, Nat.cast_succ, pow_succ x N]
    constructor
    · linear_combination ih.1
    · linear_combination ih.2

/-- Off-diagonal Fourier kernel of the centered symbol a²+b², with denominators cleared. -/
theorem zeitlin_centered_kernel {K : Type*} [Field K] (x b : K) (N m : ℕ)
    (root : x^N = 1) (offDiag : x ≠ 1) :
    (x-1)^2 * (∑ k ∈ Finset.range N, (((k : K)-m)^2+b^2)*x^k) =
      (N : K) * (((N : K)-2*m)*(x-1)-2*x) := by
  have zero : ∑ k ∈ Finset.range N, x^k = 0 := by
    rw [geom_sum_eq offDiag, root, sub_self, zero_div]
  obtain ⟨one,two⟩ := fourier_moments x N
  rw [root, zero] at one two
  have expand (k : ℕ) : (((k : K)-m)^2+b^2)*x^k =
      (k : K)^2*x^k - (2*m:K)*((k : K)*x^k) + ((m:K)^2+b^2)*x^k := by ring
  simp_rw [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, zero, mul_zero,
    add_zero]
  linear_combination (x-1)*two + (-2*x - 2*m*(x-1))*one


/-- On each diagonal there are enough free sites for a square interpolation system. -/
theorem zeitlin_free_site_count {N : ℕ} (I Jshift : Finset (Fin N))
    (hi : I.card = N/2) (hj : Jshift.card = N/2) :
    (I ∩ Jshift).card ≤ (I ∪ Jshift)ᶜ.card := by
  have eq := Finset.card_union_add_card_inter I Jshift
  rw [Finset.card_compl, Fintype.card_fin]
  omega

abbrev SideDiagonal {N m : ℕ} [NeZero N] (I J : Fin m → Fin N) (d : Fin N) :=
  {p : Fin m × Fin m // I p.1 - J p.2 = d}

/-- The square kernel minor indexed by target sites on one matrix diagonal. -/
noncomputable def sideMinor {K : Type*} [Field K] {N m : ℕ} [NeZero N]
    (Δ : Square N K →ₗ[K] Square N K) (I J : Fin m → Fin N)
    (F : ∀ d, SideDiagonal I J d → Fin N) (d : Fin N) :
    Matrix (SideDiagonal I J d) (SideDiagonal I J d) K := of fun p q =>
      Δ (Matrix.single (F d q) (F d q - d) 1) (I p.val.1) (J p.val.2)

/-- For a diagonal-preserving symbol, invert the selected minor on each
diagonal and place that solution on its free sites. -/
theorem zeitlin_minor_lift {K : Type*} [Field K] {N m : ℕ} [NeZero N]
    (Δ : Square N K →ₗ[K] Square N K) (I J : Fin m → Fin N)
    (F : ∀ d, SideDiagonal I J d → Fin N)
    (fr : ∀ d p i, F d p ≠ I i) (fc : ∀ d p j, F d p - d ≠ J j)
    (preserves : ∀ d q i j, I i - J j ≠ d →
      Δ (Matrix.single (F d q) (F d q - d) 1) (I i) (J j) = 0)
    (nonsingular : ∀ d, (sideMinor Δ I J F d).det ≠ 0) :
    Nonempty (SideLift Δ I J) := by
  classical
  let M := sideMinor Δ I J F
  let rhs (d : Fin N) : Square m K →ₗ[K] (SideDiagonal I J d → K) :=
    { toFun := fun X p => X p.val.1 p.val.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let coeff d := (M d)⁻¹.mulVecLin.comp (rhs d)
  let A : Square m K →ₗ[K] Square N K := ∑ d, ∑ p : SideDiagonal I J d,
    ((LinearMap.proj p).comp (coeff d)).smulRight (Matrix.single (F d p) (F d p - d) 1)
  have place X : A X = ∑ d, ∑ p, coeff d X p • Matrix.single (F d p) (F d p - d) 1 := by
    simp [A]
  refine ⟨⟨A, ?_, ?_, ?_⟩⟩
  · intro X i k
    simp [place, Matrix.sum_apply, fr]
  · intro X k j
    simp [place, Matrix.sum_apply, fc]
  · intro X i j
    let d := I i - J j
    let p : SideDiagonal I J d := ⟨(i,j),rfl⟩
    rw [place]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single d]
    · have inv := Matrix.mul_nonsing_inv (M d) (isUnit_iff_ne_zero.mpr (nonsingular d))
      have sol : (M d).mulVec (coeff d X) = rhs d X := by
        change (M d).mulVec ((M d)⁻¹.mulVec (rhs d X)) = _
        rw [Matrix.mulVec_mulVec, inv, Matrix.one_mulVec]
      have entry := congrFun sol p
      change (∑ q, Δ (Matrix.single (F d q) (F d q - d) 1) (I i) (J j) * coeff d X q) =
        X i j at entry
      simpa only [mul_comm] using entry
    · intro e _ he
      simp [preserves e _ i j (Ne.symm he)]
    · simp

/-- At ε = 0 the coherent-state basis gives a Schur multiplier
with entries (tᵢ − tⱼ)² on the free block. -/
theorem sphere_unperturbed_block {K : Type*} [CommRing K] {m : ℕ}
    (t : Fin m → K) (D : Square m K) (i j : Fin m) :
    -( (-diagonal (fun j => t j ^ 2)) * D * (1 : Square m K) + (1 : Square m K) * D * (-diagonal (fun j => t j ^ 2)) +
      (2 : K) • ((-diagonal t) * D * (-diagonal t))) i j = (t i - t j)^2 * D i j := by
  simp [Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

/-- Cauchy minors in arbitrary characteristic, via barycentric interpolation. -/
theorem cauchy_minor_unit {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (x y : ι → K) (hx : Function.Injective x) (hy : Function.Injective y)
    (apart : ∀ i j, x i ≠ y j) :
    IsUnit (of fun i j => (x i - y j)⁻¹) := by
  classical
  let B := of fun i j => (x i - y j)⁻¹
  apply Matrix.mulVec_injective_iff_isUnit.mp
  change Function.Injective B.mulVecLin
  apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro u hu
  let s := (Finset.univ : Finset ι)
  let v j := u j / Lagrange.nodalWeight s y j
  let P := Lagrange.interpolate s y v
  have weight j : Lagrange.nodalWeight s y j ≠ 0 :=
    Lagrange.nodalWeight_ne_zero hy.injOn (Finset.mem_univ j)
  have zero (i) : P.eval (x i) = 0 := by
    rw [show P = Lagrange.interpolate s y v from rfl,
      Lagrange.eval_interpolate_not_at_node v (fun j _ => apart i j)]
    suffices h : ∑ j ∈ s, Lagrange.nodalWeight s y j * (x i - y j)⁻¹ * v j = 0 by simp [h]
    have term j : Lagrange.nodalWeight s y j * (x i - y j)⁻¹ * v j = (x i - y j)⁻¹ * u j := by
      dsimp [v]
      field_simp [weight]
    simp only [term]
    exact congrFun hu i
  have hp : P = 0 := by
    exact (Lagrange.eq_interpolate_of_eval_eq (f := P) (s := s) (r := 0) hx.injOn
      (Lagrange.degree_interpolate_lt v hy.injOn) (fun i _ => zero i)).trans (map_zero _)
  funext j
  have hv := Lagrange.eval_interpolate_at_node v hy.injOn (Finset.mem_univ j)
  change P.eval (y j) = v j at hv
  rw [hp, Polynomial.eval_zero] at hv
  exact (div_eq_zero_iff.mp hv.symm).resolve_right (weight j)

/-- The squared-kernel numerator reduces to an ordinary Cauchy matrix in characteristic two. -/
theorem odd_kernel_char_two {K ι : Type*} [Field K] [CharP K 2] [Fintype ι] [DecidableEq ι]
    (x y : ι → K) (hx : Function.Injective x) (hy : Function.Injective y)
    (apart : ∀ i j, x i ≠ y j) : IsUnit (of fun i j => (x i+y j)/(x i-y j)^2) := by
  convert cauchy_minor_unit x y hx hy apart using 1
  ext i j
  change (x i+y j)/(x i-y j)^2 = (x i-y j)⁻¹
  rw [← CharTwo.sub_eq_add]
  field_simp [sub_ne_zero.mpr (apart i j)]

/-- A double zero with nonzero residual factor has nonzero second derivative. -/
theorem sphere_double_node {K : Type*} [Field K] [CharZero K] (t : K) (P : Polynomial K)
    (hp : P.eval t ≠ 0) :
    (((Polynomial.X - Polynomial.C t)^2 * P).derivative.derivative).eval t ≠ 0 := by
  simp [Polynomial.derivative_mul, Polynomial.derivative_pow, hp]


/-- Assemble the cyclic solutions into the free (odd,even) block at N = 2m.
The coordinate chart lists parity and the index within that parity class. -/
theorem even_stencil_half_lift {K : Type*} [Field K] {m : ℕ} [NeZero m]
    (chart : Fin (2*m) ≃ Bool × ZMod m)
    (Δ : Square (2*m) K →ₗ[K] Square (2*m) K) (a b : ZMod m → K)
    (diag : ZMod m → ZMod m → K)
    (solve : Function.Bijective (cyclicStencil a b))
    (stencil : ∀ W r s, Δ W (chart.symm (false,r)) (chart.symm (true,s)) =
      diag r s * W (chart.symm (false,r)) (chart.symm (true,s)) +
      a (r-s) * W (chart.symm (true,r)) (chart.symm (false,s+1)) +
      b (r-s) * W (chart.symm (true,r-1)) (chart.symm (false,s))) :
    Nonempty (SideLift Δ (fun i => chart.symm (false, ZMod.finEquiv m i))
      (fun j => chart.symm (true, ZMod.finEquiv m j))) := by
  let f := ZMod.finEquiv m
  let rhs : Square m K →ₗ[K] (ZMod m → ZMod m → K) :=
    { toFun := fun X d t => X (f.symm t) (f.symm (t-d))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let e := LinearEquiv.ofBijective (cyclicStencil a b) solve
  let H := e.symm.toLinearMap.comp rhs
  let place : (ZMod m → ZMod m → K) →ₗ[K] Square (2*m) K :=
    { toFun := fun h => of fun u v =>
        if (chart u).1 = true ∧ (chart v).1 = false then
          h ((chart u).2 - (chart v).2 + 1) ((chart u).2 + 1) else 0
      map_add' := by intros; ext; simp only [of_apply, Matrix.add_apply]; split <;> simp_all
      map_smul' := by intros; ext; simp only [of_apply, Matrix.smul_apply]; split <;> simp_all }
  refine ⟨⟨place.comp H, ?_, ?_, ?_⟩⟩
  · intros; simp [place]
  · intros; simp [place]
  · intro X i j
    change Δ (place (H X)) _ _ = _
    rw [stencil]
    have eq := congrFun (congrFun (e.apply_symm_apply (rhs X)) (f i - f j)) (f i)
    change a (f i-f j) * H X (f i-f j) (f i+1) + b (f i-f j) * H X (f i-f j) (f i) =
      X (f.symm (f i)) (f.symm (f i - (f i-f j))) at eq
    have plus (r s : ZMod m) : r - (s+1) + 1 = r-s := by abel
    have minus (r s : ZMod m) : r-1-s+1 = r-s := by abel
    simp only [sub_sub_cancel, RingEquiv.symm_apply_apply] at eq
    simpa [place, f, plus, minus] using eq

/-- Simultaneous diagonal shifts in the standard basis. Boundary coefficients
are zero for the sphere; both shift coefficients are −1 for the torus. -/
def localLaplacian {K : Type*} [CommRing K] {N : ℕ} [NeZero N]
    (a plus minus : Square N K) : Square N K →ₗ[K] Square N K where
  toFun W := of fun i j => a i j * W i j + plus i j * W (i+1) (j+1) +
    minus i j * W (i-1) (j-1)
  map_add' _ _ := by ext; simp [mul_add]; ring
  map_smul' _ _ := by ext; simp; ring

theorem odd_local_half_side {K : Type*} [Field K] {m : ℕ}
    (a plus minus : Square (2*m+1) K) (hp : ∀ i j, plus (evenRow i) (oddRow j) ≠ 0) :
    Nonempty (SideLift (localLaplacian a plus minus) evenRow oddRow) := by
  apply odd_stencil_half_lift _ (a.submatrix evenRow oddRow) (plus.submatrix evenRow oddRow)
    (minus.submatrix evenRow oddRow) hp
  intro W i j
  have e (t : Fin m) : evenRow t + 1 = oddRow t := by
    apply Fin.ext
    simp [Fin.val_add, evenRow, oddRow, Nat.mod_eq_of_lt (show 2*t.val+1 < 2*m+1 by omega)]
  have o (t : Fin m) : oddRow t + 1 = nextEven t := by
    apply Fin.ext
    simp [Fin.val_add, oddRow, nextEven]
    omega
  have pred (t : Fin m) : evenRow t - 1 = prevRow t := by
    apply Eq.symm
    apply eq_sub_iff_add_eq.mpr
    apply Fin.ext
    simp only [prevRow, evenRow, Fin.val_add, Fin.val_one']
    have ht := t.isLt
    rw [Nat.mod_eq_of_lt (show 1 < 2*m+1 by omega)]
    split
    · rename_i ht
      simp [ht]
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  have back : oddRow j - 1 = evenRow j := by rw [← e j, add_sub_cancel_right]
  change _ + _ * W (evenRow i + 1) (oddRow j + 1) + _ * W (evenRow i - 1) (oddRow j - 1) = _
  rw [e, o, pred, back]
  rfl

/-- For odd N the value of the diagonal torus multiplier does not affect the lift. -/
theorem odd_torus_half_side {K : Type*} [Field K] {m : ℕ} (a : Square (2*m+1) K) :
    Nonempty (SideLift (localLaplacian a (of fun _ _ => -1) (of fun _ _ => -1))
      evenRow oddRow) :=
  odd_local_half_side _ _ _ (fun _ _ => neg_ne_zero.mpr one_ne_zero)

/-- Hoppe–Yau shift coefficient from the two spin ladder entries in an odd square. -/
noncomputable def sphereLadder {m : ℕ} (i : Fin (2*m+1)) : ℝ :=
  Real.sqrt ((i.val+1 : ℝ) * ((2*m : ℕ) - (i.val : ℝ)))

theorem odd_sphere_half_side {m : ℕ} (a minus : Square (2*m+1) ℝ) :
    Nonempty (SideLift (localLaplacian a (of fun i j => -(sphereLadder i * sphereLadder j))
      minus) evenRow oddRow) := by
  apply odd_local_half_side
  intro i j
  have pos (k : Fin (2*m+1)) (hk : k.val < 2*m) : 0 < sphereLadder k := by
    apply Real.sqrt_pos.mpr (mul_pos (by positivity) (sub_pos.mpr (by exact_mod_cast hk)))
  exact neg_ne_zero.mpr (mul_ne_zero (pos _ (by change 2*i.val < 2*m; omega)).ne'
    (pos _ (by change 2*j.val+1 < 2*m; omega)).ne')

/-- Clearing a rational denominator and dividing each initially zero row by ε
reduces generic invertibility to a block triangular matrix at ε = 0. -/
theorem sphere_pencil_finite_exceptions {K U V : Type*} [Field K] [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V]
    (A : Matrix U U (Polynomial K)) (B : Matrix U V (Polynomial K))
    (C : Matrix V U (Polynomial K)) (D : Matrix V V (Polynomial K))
    (hA : (A.map (Polynomial.eval 0)).det ≠ 0)
    (hB : B.map (Polynomial.eval 0) = 0) (hD : (D.map (Polynomial.eval 0)).det ≠ 0) :
    {t : K | (fromBlocks (A.map (Polynomial.eval t)) (B.map (Polynomial.eval t))
      (t • C.map (Polynomial.eval t)) (t • D.map (Polynomial.eval t))).det = 0}.Finite := by
  classical
  let P := (fromBlocks A B C D).det
  have ht (t : K) : P.eval t = (fromBlocks (A.map (Polynomial.eval t)) (B.map (Polynomial.eval t))
      (C.map (Polynomial.eval t)) (D.map (Polynomial.eval t))).det := by
    simpa [P, Matrix.fromBlocks_map] using (Polynomial.evalRingHom t).map_det (fromBlocks A B C D)
  have hP : P ≠ 0 := by
    intro zero
    have eq := ht 0
    rw [zero, Polynomial.eval_zero, hB, Matrix.det_fromBlocks_zero₁₂] at eq
    exact (mul_ne_zero hA hD) eq.symm
  apply ((Set.finite_singleton (0 : K)).union (Polynomial.finite_setOfPred_isRoot hP)).subset
  intro t bad
  by_cases z : t = 0
  · exact Or.inl z
  · right
    let scale : Matrix (U ⊕ V) (U ⊕ V) K := fromBlocks 1 0 0 (t • 1)
    have unit : scale.det ≠ 0 := by simp [scale, z]
    have scaled : scale * fromBlocks (A.map (Polynomial.eval t)) (B.map (Polynomial.eval t))
        (C.map (Polynomial.eval t)) (D.map (Polynomial.eval t)) =
        fromBlocks (A.map (Polynomial.eval t)) (B.map (Polynomial.eval t))
        (t • C.map (Polynomial.eval t)) (t • D.map (Polynomial.eval t)) := by
      simp [scale, Matrix.fromBlocks_multiply, Matrix.smul_mul]
    change P.eval t = 0
    rw [ht]
    apply (mul_eq_zero.mp _).resolve_left unit
    rw [← Matrix.det_mul, scaled]
    exact bad

/-- Nonvanishing survives lifting a cleared minor from a residue field. -/
theorem residue_minor_det {A K F ι : Type*} [CommRing A] [Field K] [Field F]
    [Fintype ι] [DecidableEq ι] (embed : A →+* K) (inj : Function.Injective embed)
    (reduce : A →+* F) (M : Matrix ι ι A) (good : IsUnit (M.map reduce)) :
    (M.map embed).det ≠ 0 := by
  change (embed.mapMatrix M).det ≠ 0
  rw [← embed.map_det]
  intro eq
  have h : M.det = 0 := inj (eq.trans embed.map_zero.symm)
  have := (Matrix.isUnit_iff_isUnit_det _).mp good
  change IsUnit (reduce.mapMatrix M).det at this
  rw [← reduce.map_det, h, map_zero] at this
  exact not_isUnit_zero this

/-- A positive real matrix up to nonzero row and column factors has nonzero permanent. -/
theorem phased_permanent_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r c : ι → ℂ) (P : Matrix ι ι ℝ)
    (hr : ∀ i, r i ≠ 0) (hc : ∀ i, c i ≠ 0) (hp : ∀ i j, 0 < P i j)
    (factor : ∀ i j, A i j = r i * c j * (P i j : ℂ)) : A.permanent ≠ 0 := by
  classical
  have per : A.permanent = ((∏ i, r i) * ∏ i, c i) * (P.permanent : ℂ) := by
    simp only [Matrix.permanent, factor, Finset.prod_mul_distrib, Complex.ofReal_sum,
      Complex.ofReal_prod, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by rw [Equiv.prod_comp σ]
  have pos : 0 < P.permanent := Finset.sum_pos
    (fun σ _ => Finset.prod_pos fun i _ => hp (σ i) i) Finset.univ_nonempty
  rw [per]
  exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => hr i))
    (Finset.prod_ne_zero_iff.mpr (fun i _ => hc i))) (Complex.ofReal_ne_zero.mpr pos.ne')

/-- Encoders and readout for the field itself and its polar form. -/
theorem sideLift_field_restriction {R : Type*} [CommRing R] {N m : ℕ}
    (Δ inv : Square N R →ₗ[R] Square N R) (I J : Fin m → Fin N)
    (apart : ∀ i j, I i ≠ J j) (hj : Function.Injective J) (H : SideLift Δ I J)
    (inverse : ∀ S, ∃ c : R, inv (Δ S) = S+c • 1) :
    let Q (W : Square N R) := inv W*W-W*inv W
    ∃ (E F : Square m R →ₗ[R] Square N R) (D : Square N R →ₗ[R] Square m R), ∀ X Y,
      D (Q (E X+F Y)) = X*Y ∧ D (Q (E X+F Y)-Q (E X)-Q (F Y)) = X*Y := by
  intro Q
  let U := rowSelector (R := R) I
  let V := rowSelector (R := R) J
  let put : Square m R →ₗ[R] Square N R :=
    { toFun := fun Y => Vᵀ*Y*V
      map_add' := by intros; simp [Matrix.mul_add,Matrix.add_mul]
      map_smul' := by intros; simp }
  let readBlock : Square N R →ₗ[R] Square m R :=
    { toFun := fun W => U*W*Vᵀ
      map_add' := by intros; simp [Matrix.mul_add,Matrix.add_mul]
      map_smul' := by intros; simp }
  let E := Δ.comp H.lift
  let F := Δ.comp (put - H.lift.comp (readBlock.comp (Δ.comp put)))
  let D := -readBlock
  have result (X Y) : D (Q (E X+F Y)) = X*Y := by
    let S := put Y + H.lift (X-readBlock (Δ (put Y)))
    have enc : E X+F Y=Δ S := by
      change Δ (H.lift X)+Δ (put Y-H.lift (readBlock (Δ (put Y)))) = _
      rw [← map_add]
      congr 1; simp [S]; abel
    rw [enc]
    change -(U*(inv (Δ S)*Δ S-Δ S*inv (Δ S))*Vᵀ)=_
    rw [inverse_laplacian_field Δ inv inverse]
    have eq : U*(Δ S*S-S*Δ S)*Vᵀ=X*Y := sideLift_one_evaluation Δ I J apart hj H X Y
    simpa only [Matrix.mul_sub,Matrix.sub_mul,neg_sub] using eq
  refine ⟨E,F,D,fun X Y => ⟨result X Y,?_⟩⟩
  have p : D (Q (E X)) = 0 := by simpa using result X 0
  have q : D (Q (F Y)) = 0 := by simpa using result 0 Y
  rw [map_sub,map_sub,result,p,q,sub_zero,sub_zero]

/-- Polarizing L quadratic products gives two separated products per channel.
Applied after the field restriction, this is the rank lower bound. -/
theorem side_polar_product_count {R V W A B C : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    {L : ℕ} (p q : Fin L → V →ₗ[R] R) (w : Fin L → W) (Q : V → W)
    (form : ∀ v, Q v = ∑ i, (p i v*q i v) • w i)
    (E : A →ₗ[R] V) (F : B →ₗ[R] V) (D : W →ₗ[R] C) (T : A → B → C)
    (restrict : ∀ a b, T a b = D (Q (E a+F b)-Q (E a)-Q (F b))) :
    ∃ (u : Fin L ⊕ Fin L → A →ₗ[R] R) (v : Fin L ⊕ Fin L → B →ₗ[R] R)
      (out : Fin L ⊕ Fin L → C), ∀ a b, T a b = ∑ i, (u i a*v i b) • out i := by
  refine ⟨Sum.elim (fun i => (p i).comp E) (fun i => (q i).comp E),
    Sum.elim (fun i => (q i).comp F) (fun i => (p i).comp F),Sum.elim (fun i => D (w i)) (fun i => D (w i)),?_⟩
  intro a b
  simp only [restrict,form,map_add,← Finset.sum_sub_distrib,
    ← sub_smul,map_sum,map_smul,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    LinearMap.comp_apply,← Finset.sum_add_distrib,← add_smul]
  apply Finset.sum_congr rfl; intro i _; congr 1; ring

/-- Complexification of the odd-spin forward coefficients. -/
theorem odd_sphere_complex_half_side {m : ℕ} (a minus : Square (2*m+1) ℂ) :
    Nonempty (SideLift (localLaplacian a (of fun i j => -((sphereLadder i * sphereLadder j : ℝ) : ℂ))
      minus) evenRow oddRow) := by
  apply odd_local_half_side
  intro i j
  apply neg_ne_zero.mpr
  apply Complex.ofReal_ne_zero.mpr
  apply mul_ne_zero <;> apply Real.sqrt_ne_zero'.mpr <;>
    apply mul_pos (by positivity) <;> apply sub_pos.mpr
  · exact_mod_cast (by change 2*i.val < 2*m; omega : (evenRow i).val < 2*m)
  · exact_mod_cast (by change 2*j.val+1 < 2*m; omega : (oddRow j).val < 2*m)

end Whole
