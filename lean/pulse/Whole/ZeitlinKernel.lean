import Whole.ZeitlinSide
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! The centered Fourier symbol on odd cyclic lattices. -/

namespace Whole
open Matrix Polynomial

/-- Clear all squared Cauchy denominators within each row. -/
noncomputable def clearedKernel {A ι : Type*} [CommRing A] [Fintype ι] [DecidableEq ι]
    (x y : ι → A) : Matrix ι ι A := of fun i j =>
  (x i+y j)*∏ l ∈ Finset.univ.erase j, (x i-y l)^2

theorem cleared_kernel_map {A B ι : Type*} [CommRing A] [CommRing B] [Fintype ι] [DecidableEq ι]
    (f : A →+* B) (x y : ι → A) :
    f.mapMatrix (clearedKernel x y) = clearedKernel (fun i => f (x i)) (fun j => f (y j)) := by
  ext i j
  simp [clearedKernel, RingHom.mapMatrix_apply]

theorem cleared_kernel_unit_iff {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (x y : ι → K) (apart : ∀ i j, x i ≠ y j) :
    IsUnit (clearedKernel x y) ↔ IsUnit (of fun i j => (x i+y j)/(x i-y j)^2) := by
  let d (i : ι) := ∏ j, (x i - y j)^2
  have nz i : d i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (sub_ne_zero.mpr (apart i j))
  have eq : clearedKernel x y = diagonal d * of (fun i j => (x i+y j)/(x i-y j)^2) := by
    ext i j
    simp only [clearedKernel, of_apply, Matrix.diagonal_mul, d]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    field_simp [sub_ne_zero.mpr (apart i j)]
  rw [eq, Matrix.isUnit_iff_isUnit_det, det_mul, det_diagonal]
  simp [nz, Matrix.isUnit_iff_isUnit_det, Finset.prod_ne_zero_iff]

/-- Evaluating an integral polynomial at a primitive odd-order root in
characteristic two detects nonvanishing at a complex primitive root. -/
theorem odd_root_specialization {F : Type*} [Field F] {N : ℕ} [NeZero (N : F)]
    {ζ : ℂ} {η : F} (hz : IsPrimitiveRoot ζ N) (he : IsPrimitiveRoot η N)
    (hN : 0 < N) (P : Polynomial ℤ) (nonzero : aeval η P ≠ 0) : aeval ζ P ≠ 0 := by
  intro zero
  have dvd := minpoly.isIntegrallyClosed_dvd (hz.isIntegral hN) zero
  rw [← Polynomial.cyclotomic_eq_minpoly hz hN] at dvd
  obtain ⟨Q,eq⟩ := dvd
  apply nonzero
  rw [eq, map_mul]
  suffices h : aeval η (cyclotomic N ℤ) = 0 by rw [h, zero_mul]
  rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic, ← IsRoot.def, isRoot_cyclotomic_iff]
  exact he

/-- Every square off-diagonal minor of the odd lattice kernel (after removing
the nonzero row and column phase factors) is invertible. -/
theorem odd_lattice_kernel_unit {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} (odd : Odd N)
    {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) (I J : ι ↪ Fin N) (apart : ∀ i j, I i ≠ J j) :
    IsUnit (of fun i j => (ζ^(I i).val+ζ^(J j).val)/(ζ^(I i).val-ζ^(J j).val)^2) := by
  let F := AlgebraicClosure (ZMod 2)
  have hn : 0 < N := odd.pos
  have : NeZero (N : ZMod 2) := ⟨by
    simpa [ZMod.natCast_eq_zero_iff] using odd.not_two_dvd_nat⟩
  have : NeZero (N : F) := (inferInstance : NeZero (N : ZMod 2)).of_injective (algebraMap (ZMod 2) F).injective
  obtain ⟨η,he⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot F N
  have inject {L : Type} [Field L] {z : L} (h : IsPrimitiveRoot z N) :
      Function.Injective (fun i : Fin N => z^i.val) := fun i j eq => Fin.ext (h.pow_inj i.isLt j.isLt eq)
  let x (i : ι) : Polynomial ℤ := X^(I i).val
  let y (i : ι) : Polynomial ℤ := X^(J i).val
  let P := (clearedKernel x y).det
  have eval {L : Type} [Field L] (z : L) : aeval z P =
      (clearedKernel (fun i => z^(I i).val) (fun i => z^(J i).val)).det := by
    rw [show P = (clearedKernel x y).det from rfl, AlgHom.map_det]
    change ((aeval z).toRingHom.mapMatrix (clearedKernel x y)).det = _
    rw [cleared_kernel_map]
    simp [x,y]
  have sep {L : Type} [Field L] {z : L} (h : IsPrimitiveRoot z N) (i j) :
      z^(I i).val ≠ z^(J j).val := fun eq => apart i j (inject h eq)
  have reduced := odd_kernel_char_two (fun i => η^(I i).val) (fun j => η^(J j).val)
    ((inject he).comp I.injective) ((inject he).comp J.injective) (sep he)
  have good := (cleared_kernel_unit_iff _ _ (sep he)).mpr reduced
  apply (cleared_kernel_unit_iff _ _ (sep hz)).mp
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← eval]
  apply odd_root_specialization hz he hn
  rw [eval]
  exact (Matrix.isUnit_iff_isUnit_det _).mp good |>.ne_zero

/-- Choose distinct free rows separately for each difference diagonal. -/
theorem choose_diagonal_sites {N m : ℕ} [NeZero N] (hm : m = N/2)
    (I J : Fin m ↪ Fin N) (d : Fin N) :
    ∃ F : SideDiagonal I J d ↪ Fin N,
      (∀ p i, F p ≠ I i) ∧ (∀ p j, F p - d ≠ J j) := by
  classical
  let shift : Fin m ↪ Fin N := ⟨fun j => J j + d,fun _ _ eq => J.injective (add_right_cancel eq)⟩
  let rows := Finset.univ.map I
  let cols := Finset.univ.map shift
  have target (p : SideDiagonal I J d) : I p.val.1 ∈ rows ∩ cols := by
    exact Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩,
      Finset.mem_map.mpr ⟨p.val.2,Finset.mem_univ _,by
        change J p.val.2 + d = I p.val.1
        exact (add_comm ..).trans ((eq_sub_iff_add_eq.mp p.property.symm))⟩⟩
  let index : SideDiagonal I J d ↪ ↥(rows ∩ cols) := ⟨fun p => ⟨I p.val.1,target p⟩,by
    intro p q eq
    have first := I.injective (congrArg Subtype.val eq)
    have diff := p.property.trans q.property.symm
    rw [first] at diff
    exact Subtype.ext (Prod.ext first (J.injective (sub_right_inj.mp diff)))⟩
  have enough := zeitlin_free_site_count rows cols (by simp [rows,hm]) (by simp [cols,hm])
  obtain ⟨F,good⟩ := Function.Embedding.exists_of_card_le_finset
    (s := (rows ∪ cols)ᶜ) ((Fintype.card_le_of_embedding index).trans (by rwa [Fintype.card_coe]))
  refine ⟨F,?_,?_⟩
  · intro p i eq
    have free := Finset.mem_compl.mp (good ⟨p,rfl⟩)
    exact free (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,eq.symm⟩))
  · intro p j eq
    have free := Finset.mem_compl.mp (good ⟨p,rfl⟩)
    exact free (Finset.mem_union_right _ (Finset.mem_map.mpr
      ⟨j,Finset.mem_univ _,by change J j + d = F p; rw [← eq, sub_add_cancel]⟩))

/-- Centered inverse Fourier transform of a²+b² on one matrix diagonal. -/
noncomputable def centeredKernel (N m : ℕ) (b x : ℂ) : ℂ :=
  (x^m)⁻¹ / N * ∑ k ∈ Finset.range N, (((k : ℂ)-m)^2+b^2)*x^k

/-- The diagonal-convolution coordinate form of the centered-symbol Laplacian. -/
noncomputable def centeredLaplacian (N : ℕ) [NeZero N] (ζ : ℂ) : Square N ℂ →ₗ[ℂ] Square N ℂ where
  toFun W := of fun i j => ∑ l, centeredKernel N (N/2) ((ZMod.finEquiv N (i-j)).valMinAbs : ℂ)
    (ζ^i.val / ζ^l.val) * W l (l-(i-j))
  map_add' _ _ := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c W := by ext; simp [Finset.mul_sum, mul_left_comm]

theorem centered_slice {N : ℕ} [NeZero N] (ζ : ℂ) (r b i j : Fin N) :
    centeredLaplacian N ζ (Matrix.single r (r-b) 1) i j =
    if i-j = b then centeredKernel N (N/2) ((ZMod.finEquiv N (i-j)).valMinAbs : ℂ)
      (ζ^i.val / ζ^r.val) else 0 := by
  classical
  simp only [centeredLaplacian, LinearMap.coe_mk, AddHom.coe_mk, of_apply]
  rw [Finset.sum_eq_single r]
  · by_cases h : i-j = b
    · simp [h]
    · simp [h, Ne.symm h]
  · intro l _ hl; simp [Ne.symm hl]
  · simp

theorem odd_centered_entry (m : ℕ) (b x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0)
    (apart : x ≠ y) (root : (x/y)^(2*m+1) = 1) :
    centeredKernel (2*m+1) m b (x/y) =
      -(x^m)⁻¹ * (y^m*y) * ((x+y)/(x-y)^2) := by
  have offdiag : x/y ≠ 1 := by simpa [div_eq_one_iff_eq hy] using apart
  let S := ∑ k ∈ Finset.range (2*m+1), (((k : ℂ)-m)^2+b^2)*(x/y)^k
  have eq := zeitlin_centered_kernel (x/y) b _ m root offdiag
  change (x/y-1)^2*S = _ at eq
  push_cast at eq
  have sol : S = ((2*(m:ℂ)+1)*(((2*(m:ℂ)+1)-2*m)*(x/y-1)-2*(x/y))) / (x/y-1)^2 :=
    (eq_div_iff (pow_ne_zero _ (sub_ne_zero.mpr offdiag))).mpr ((mul_comm ..).trans eq)
  change ((x/y)^m)⁻¹ / _ * S = _
  rw [sol, div_pow]
  push_cast
  have Npos : 2*(m:ℂ)+1 ≠ 0 := by exact_mod_cast (by omega : 2*m+1 ≠ 0)
  field_simp [hy, hx, sub_ne_zero.mpr apart, Npos]
  ring

/-- Reading the row is injective within a fixed difference diagonal. -/
def diagonalRows {N m : ℕ} [NeZero N] (I J : Fin m ↪ Fin N) (d : Fin N) :
    SideDiagonal I J d ↪ Fin N := ⟨fun p => I p.val.1,by
  intro p q eq
  have first := I.injective eq
  have diff := p.property.trans q.property.symm
  rw [first] at diff
  exact Subtype.ext (Prod.ext first (J.injective (sub_right_inj.mp diff)))⟩

/-- At odd size the actual centered-symbol Laplacian has the lift for any two
injections of floor(N/2) indices; disjointness is used only by the field readout. -/
theorem odd_centered_half_side (m : ℕ) (ζ : ℂ) (hz : IsPrimitiveRoot ζ (2*m+1))
    (I J : Fin m ↪ Fin (2*m+1)) : Nonempty (SideLift (centeredLaplacian _ ζ) I J) := by
  classical
  choose F fr fc using choose_diagonal_sites (by omega : m = (2*m+1)/2) I J
  apply zeitlin_minor_lift _ I J (fun d => F d) fr fc
  · intro d p i j hd
    simp [centered_slice, hd]
  · intro d
    let IX := diagonalRows I J d
    let x (p : SideDiagonal I J d) := ζ^(IX p).val
    let y (p : SideDiagonal I J d) := ζ^(F d p).val
    have apart (p q) : x p ≠ y q := fun eq => fr d q p.val.1
      (Fin.ext (hz.pow_inj (IX p).isLt (F d q).isLt eq)).symm
    have nz : ζ ≠ 0 := hz.ne_zero (by omega)
    have xn p : x p ≠ 0 := pow_ne_zero _ nz
    have yn p : y p ≠ 0 := pow_ne_zero _ nz
    let M := of fun p q => (x p+y q)/(x p-y q)^2
    have unit : IsUnit M := odd_lattice_kernel_unit (by exact ⟨m,by omega⟩) hz IX (F d)
      (fun p q => (fr d q p.val.1).symm)
    have matrix : sideMinor (centeredLaplacian _ ζ) I J (fun b => F b) d =
        diagonal (fun p => -(x p^m)⁻¹) * M * diagonal (fun q => y q^m*y q) := by
      ext p q
      simp only [sideMinor, of_apply, centered_slice, p.property, ite_true,
        Matrix.mul_diagonal, Matrix.diagonal_mul]
      rw [show (2*m+1)/2 = m by omega]
      change centeredKernel _ m _ (x p/y q) = _
      rw [odd_centered_entry m _ _ _ (xn _) (yn _) (apart _ _) (by
        rw [div_pow]; unfold x y; rw [pow_right_comm ζ _ (2*m+1), pow_right_comm ζ _ (2*m+1), hz.pow_eq_one]; simp)]
      simp [M]; ring
    rw [matrix, det_mul,det_mul, det_diagonal,det_diagonal]
    have nM := ((Matrix.isUnit_iff_isUnit_det _).mp unit).ne_zero
    simp [Finset.prod_ne_zero_iff, xn, yn, nM]

end Whole

