import Whole.ZeitlinKernel
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-! The centered-symbol lift on consecutive half intervals of an even lattice. -/

namespace Whole
open Matrix
/-- A linear combination of n shifted reciprocal powers cannot have n
distinct zeros to the right of all its poles unless all coefficients vanish. -/
theorem reciprocal_zeros (n : ℕ) (k : ℕ) (x y a : Fin n → ℝ) (xs : StrictMono x)
    (ys : Function.Injective y) (sep : ∀ i j, y j < x i)
    (zeros : ∀ i, ∑ j, a j / (x i-y j)^(k+1) = 0) : ∀ j, a j = 0 := by
  induction n generalizing k with
  | zero => exact fun j => j.elim0
  | succ n ih =>
    let f (u : ℝ) := ∑ j, a j * ((u-y 0)/(u-y j))^(k+1)
    let df (u : ℝ) := (k+1:ℝ)*(u-y 0)^k *
      ∑ j : Fin n, (a j.succ*(y 0-y j.succ))/(u-y j.succ)^(k+2)
    have vanish i : f (x i) = 0 := by
      have h := congrArg (fun z : ℝ => (x i-y 0)^(k+1)*z) (zeros i)
      simp only [mul_zero, Finset.mul_sum] at h
      convert h using 1
      apply Finset.sum_congr rfl
      intro j _
      simp only [div_pow]; ring
    have diff {u : ℝ} (h : ∀ j, y j < u) : HasDerivAt f (df u) u := by
      have term (j : Fin (n+1)) : HasDerivAt (fun v => a j*((v-y 0)/(v-y j))^(k+1))
          ((k+1:ℝ)*(u-y 0)^k * ((a j*(y 0-y j))/(u-y j)^(k+2))) u := by
        convert (((((hasDerivAt_id u).sub_const (y 0)).div
          ((hasDerivAt_id u).sub_const (y j)) (sub_ne_zero.mpr (h j).ne')).pow (k+1)).const_mul (a j)) using 1
        · rfl
        simp only [Pi.div_apply,id_eq, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, div_pow]
        field_simp [sub_ne_zero.mpr (h j).ne']
        ring
      convert HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => term j) using 1
      simp [df, ← Finset.mul_sum, Fin.sum_univ_succ]
    have between (i : Fin n) : ∃ u ∈ Set.Ioo (x i.castSucc) (x i.succ), df u = 0 := by
      apply exists_hasDerivAt_eq_zero (xs (Fin.castSucc_lt_succ (i := i)))
      · exact fun u hu => (diff (fun j => (sep i.castSucc j).trans_le hu.1)).continuousAt.continuousWithinAt
      · rw [vanish,vanish]
      · exact fun u hu => diff (fun j => (sep i.castSucc j).trans hu.1)
    choose u gap zero using between
    have us : StrictMono u := by
      intro i j lt
      exact (gap i).2.trans_le ((xs.monotone (show i.succ ≤ j.castSucc by exact lt)).trans (gap j).1.le)
    have tail := ih (k+1) u (fun j => y j.succ) (fun j => a j.succ*(y 0-y j.succ))
      us (ys.comp (Fin.succ_injective _)) (fun i j => (sep i.castSucc j.succ).trans (gap i).1)
      (fun i => (mul_eq_zero.mp (zero i)).resolve_left (mul_ne_zero (by positivity)
        (pow_ne_zero _ (sub_ne_zero.mpr ((sep i.castSucc 0).trans (gap i).1).ne'))))
    have az j : a (Fin.succ j) = 0 := (mul_eq_zero.mp (tail j)).resolve_right
      (sub_ne_zero.mpr (fun eq => Fin.succ_ne_zero j (ys eq).symm))
    refine Fin.cases ?_ az
    have h := zeros 0
    simp only [Fin.sum_univ_succ, az, zero_div, Finset.sum_const_zero, add_zero] at h
    exact (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero _ (sub_ne_zero.mpr (sep 0 0).ne'))

/-- Separated real Cauchy power minors are nonsingular, in either row order. -/
theorem separated_power_minor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι → ℝ) (hx : Function.Injective x) (hy : Function.Injective y)
    (sep : ∀ i j, y j < x i) (k : ℕ) : IsUnit (of fun i j => ((x i-y j)^(k+1))⁻¹) := by
  classical
  let _ := LinearOrder.lift' x hx
  let e := Fintype.orderIsoFinOfCardEq ι rfl
  apply Matrix.mulVec_injective_iff_isUnit.mp
  change Function.Injective (Matrix.mulVecLin _)
  apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro a zero
  have z := reciprocal_zeros _ k (fun i => x (e i)) (fun i => y (e i)) (fun i => a (e i))
    e.strictMono (hy.comp e.injective) (fun i j => sep _ _) (fun i => by
      refine (e.toEquiv.sum_comp (fun j => a j/(x (e i)-y j)^(k+1))).trans ?_
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, div_eq_inv_mul] using congrFun zero (e i))
  funext j
  simpa using z (e.symm j)

/-- Stereographic coordinates separate the upper and lower semicircles. -/
noncomputable def circleCoordinate (z : ℂ) : ℝ := z.im / (1-z.re)

theorem circle_coordinate_formula (z : ℂ) (unit : ‖z‖ = 1) (off : z.im ≠ 0) :
    0 < 1-z.re ∧ (circleCoordinate z : ℂ)*(z-1) = Complex.I*(z+1) := by
  have h := Complex.normSq_eq_norm_sq z
  rw [unit, one_pow, Complex.normSq_apply] at h
  have pos : 0 < 1-z.re := by nlinarith [sq_pos_of_ne_zero off, sq_nonneg (1-z.re)]
  refine ⟨pos,Complex.ext ?_ ?_⟩ <;> simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, sub_zero, add_zero, zero_add]; unfold circleCoordinate
  · field_simp [pos.ne']; ring
  · change z.im / (1-z.re) * z.im = z.re + 1
    field_simp [pos.ne']; nlinarith

theorem semicircle_squared_minor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι → ℂ) (hx : Function.Injective x) (hy : Function.Injective y)
    (ux : ∀ i, ‖x i‖ = 1) (uy : ∀ j, ‖y j‖ = 1)
    (upper : ∀ i, 0 < (x i).im) (lower : ∀ j, (y j).im < 0) :
    IsUnit (of fun i j => ((x i-y j)^2)⁻¹) := by
  classical
  let X i := circleCoordinate (x i)
  let Y j := circleCoordinate (y j)
  have fx i := circle_coordinate_formula _ (ux i) (upper i).ne'
  have fy j := circle_coordinate_formula _ (uy j) (lower j).ne
  have sep i j : Y j < X i := (div_neg_of_neg_of_pos (lower j) (fy j).1).trans
    (div_pos (upper i) (fx i).1)
  have inject {z : ι → ℂ} (inj : Function.Injective z)
      (f : ∀ i, (circleCoordinate (z i) : ℂ)*(z i-1) = Complex.I*(z i+1)) :
      Function.Injective (fun i => circleCoordinate (z i)) := by
    intro i j eq
    have den : (circleCoordinate (z i) : ℂ)-Complex.I ≠ 0 := by
      intro h; have := congrArg Complex.im (sub_eq_zero.mp h); simp at this
    apply inj
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show ((circleCoordinate (z i):ℂ)-Complex.I)*(z i-z j)=0 from ?_)).resolve_left den
    change circleCoordinate (z i) = circleCoordinate (z j) at eq
    have fj := f j
    rw [← eq] at fj
    linear_combination f i - fj
  let M := of fun i j => ((X i-Y j)^2)⁻¹
  have hr : IsUnit M := separated_power_minor X Y (inject hx (fun i => (fx i).2))
    (inject hy (fun i => (fy i).2)) sep 1
  let B := Complex.ofRealHom.mapMatrix M
  have hb : IsUnit B := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hr).map _
  have nx i : x i-1 ≠ 0 := by intro eq; have := congrArg Complex.im (sub_eq_zero.mp eq); exact (upper i).ne' (by simpa using this)
  have ny j : y j-1 ≠ 0 := by intro eq; have := congrArg Complex.im (sub_eq_zero.mp eq); exact (lower j).ne (by simpa using this)
  have rel i j : ((X i-Y j : ℝ) : ℂ)*(x i-1)*(y j-1) = (-2*Complex.I)*(x i-y j) := by
    push_cast; dsimp [X,Y]; linear_combination (y j-1)*(fx i).2 - (x i-1)*(fy j).2
  let r i := ((-2*Complex.I)/(x i-1))^2
  let c j := ((y j-1)^2)⁻¹
  have eq : of (fun i j => ((x i-y j)^2)⁻¹) = diagonal r * B * diagonal c := by
    ext i j
    have d : x i ≠ y j := by intro h; have hh := upper i; rw [h] at hh; exact (lower j).asymm hh
    have nz : ((X i-Y j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (sep i j).ne')
    simp only [of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    change _ = (((-2*Complex.I)/(x i-1))^2 * ((((X i-Y j)^2)⁻¹ : ℝ) : ℂ)) * ((y j-1)^2)⁻¹
    rw [Complex.ofReal_inv, Complex.ofReal_pow]
    field_simp [nx, ny, nz, sub_ne_zero.mpr d]
    linear_combination (norm := ring_nf) (rel i j) *
      (((X i-Y j : ℝ) : ℂ)*(x i-1)*(y j-1) + (-2*Complex.I)*(x i-y j))
  rw [eq, Matrix.isUnit_iff_isUnit_det,det_mul,det_mul,det_diagonal,det_diagonal]
  have bdet := ((Matrix.isUnit_iff_isUnit_det _).mp hb).ne_zero
  simp [r,c,Finset.prod_ne_zero_iff,nx,ny,bdet]

/-- A half-step rotation puts the two consecutive half lattices on opposite
open semicircles, preserving nonsingularity of the squared reciprocal kernel. -/
theorem even_lattice_kernel_unit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ℕ) [NeZero m] (U V : ι ↪ Fin (2*m)) (hu : ∀ i, (U i).val < m)
    (hv : ∀ j, m ≤ (V j).val) :
    let ζ := Complex.exp (2*Real.pi*Complex.I / (2*m:ℕ))
    IsUnit (of fun i j => ((ζ^(U i).val-ζ^(V j).val)^2)⁻¹) := by
  classical
  intro ζ
  let θ (i : Fin (2*m)) : ℝ := (2*i.val+1)*Real.pi/(2*m)
  let rot := Complex.exp ((Real.pi/(2*m):ℝ)*Complex.I)
  have rm : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have rotate (i : Fin (2*m)) : rot * ζ^i.val = Complex.exp ((θ i : ℂ)*Complex.I) := by
    dsimp [rot, ζ, θ]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  have norm (i : Fin (2*m)) : ‖rot*ζ^i.val‖ = 1 := by rw [rotate,Complex.norm_exp_ofReal_mul_I]
  have bounds (i : Fin (2*m)) : 0 < θ i ∧ θ i < 2*Real.pi := by
    have hi : (i.val : ℝ)+1 ≤ 2*m := by exact_mod_cast i.isLt
    refine ⟨by dsimp [θ]; positivity, (div_lt_iff₀ (by positivity : 0 < (2:ℝ)*m)).mpr ?_⟩
    nlinarith [mul_pos Real.pi_pos (by linarith : 0 < 4*(m:ℝ)-(2*i.val+1))]
  have upper i : 0 < (rot*ζ^(U i).val).im := by
    rw [rotate, Complex.exp_ofReal_mul_I_im]
    apply Real.sin_pos_of_pos_of_lt_pi (bounds _).1
    apply (div_lt_iff₀ (by positivity : 0 < (2:ℝ)*m)).mpr
    have hi : ((U i).val:ℝ)+1 ≤ m := by exact_mod_cast hu i
    nlinarith [mul_pos Real.pi_pos (by linarith : 0 < 2*(m:ℝ)-(2*(U i).val+1))]
  have lower j : (rot*ζ^(V j).val).im < 0 := by
    rw [rotate, Complex.exp_ofReal_mul_I_im]
    have gt : Real.pi < θ (V j) := by
      apply (lt_div_iff₀ (by positivity : 0 < (2:ℝ)*m)).mpr
      have h : (m:ℝ) ≤ (V j).val := by exact_mod_cast hv j
      nlinarith [mul_pos Real.pi_pos (by linarith : 0 < (2*(V j).val+1:ℝ)-2*m)]
    have neg := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr gt) (by linarith [(bounds (V j)).2] : θ (V j)-Real.pi < Real.pi)
    simpa using neg
  have hz : IsPrimitiveRoot ζ (2*m) := Complex.isPrimitiveRoot_exp _ (Nat.mul_ne_zero (by decide) (NeZero.ne m))
  have rn : rot ≠ 0 := Complex.exp_ne_zero _
  have inj : Function.Injective (fun i : Fin (2*m) => rot*ζ^i.val) :=
    fun i j e => Fin.ext (hz.pow_inj i.isLt j.isLt (mul_left_cancel₀ rn e))
  have good := semicircle_squared_minor (fun i => rot*ζ^(U i).val) (fun i => rot*ζ^(V i).val)
    (inj.comp U.injective) (inj.comp V.injective) (fun i => norm _) (fun j => norm _) upper lower
  let A := of fun i j => ((rot*ζ^(U i).val-rot*ζ^(V j).val)^2)⁻¹
  have eq : of (fun i j => ((ζ^(U i).val-ζ^(V j).val)^2)⁻¹) = rot^2 • A := by
    ext i j; simp [A,← mul_sub,mul_pow,rn, mul_comm]
  rw [eq, Matrix.isUnit_iff_isUnit_det, det_smul]
  exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (pow_ne_zero _ rn))).mul ((Matrix.isUnit_iff_isUnit_det _).mp good)

theorem even_centered_entry (m : ℕ) [NeZero m] (b x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0)
    (apart : x ≠ y) (root : (x/y)^(2*m) = 1) :
    centeredKernel (2*m) m b (x/y) =
      (-2*x*(x^m)⁻¹) * (y^m*y) * (((x-y)^2)⁻¹) := by
  have offdiag : x/y ≠ 1 := by simpa [div_eq_one_iff_eq hy] using apart
  let S := ∑ k ∈ Finset.range (2*m), (((k : ℂ)-m)^2+b^2)*(x/y)^k
  have eq := zeitlin_centered_kernel (x/y) b _ m root offdiag
  change (x/y-1)^2*S = _ at eq
  push_cast at eq
  have sol : S = ((2*(m:ℂ))*(-2*(x/y))) / (x/y-1)^2 := by
    apply (eq_div_iff (pow_ne_zero _ (sub_ne_zero.mpr offdiag))).mpr
    linear_combination eq
  change ((x/y)^m)⁻¹ / _ * S = _
  rw [sol, div_pow]
  push_cast
  have mn : (m:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  field_simp [hy, hx, sub_ne_zero.mpr apart, mn]

/-- The consecutive first and second halves in the standard basis. -/
def firstHalf (m : ℕ) : Fin m ↪ Fin (2*m) :=
  ⟨fun i => ⟨i.val,by omega⟩,fun _ _ eq => Fin.ext (congrArg (fun t : Fin (2*m) => t.val) eq)⟩

def secondHalf (m : ℕ) : Fin m ↪ Fin (2*m) :=
  ⟨fun j => ⟨m+j.val,by omega⟩,by intro i j eq; apply Fin.ext; have := congrArg Fin.val eq; change m+i.val = m+j.val at this; omega⟩

/-- The centered Fourier symbol lifts the full consecutive half block for
every even size. -/
theorem even_centered_half_side (m : ℕ) [NeZero m] :
    Nonempty (SideLift (centeredLaplacian (2*m) (Complex.exp (2*Real.pi*Complex.I / (2*m:ℕ))))
      (firstHalf m) (secondHalf m)) := by
  classical
  let I := firstHalf m
  let J := secondHalf m
  let ζ := Complex.exp (2*Real.pi*Complex.I / (2*m:ℕ))
  have hz : IsPrimitiveRoot ζ (2*m) := Complex.isPrimitiveRoot_exp _ (Nat.mul_ne_zero (by decide) (NeZero.ne m))
  choose F fr fc using choose_diagonal_sites (by omega : m = (2*m)/2) I J
  apply zeitlin_minor_lift _ I J (fun d => F d) fr fc
  · intro d p i j hd
    simp [centered_slice, hd]
  · intro d
    let IX := diagonalRows I J d
    let x (p : SideDiagonal I J d) := ζ^(IX p).val
    let y (p : SideDiagonal I J d) := ζ^(F d p).val
    have apart (p q) : x p ≠ y q := fun eq => fr d q p.val.1
      (Fin.ext (hz.pow_inj (IX p).isLt (F d q).isLt eq)).symm
    have nz : ζ ≠ 0 := hz.ne_zero (Nat.mul_ne_zero (by decide) (NeZero.ne m))
    have xn p : x p ≠ 0 := pow_ne_zero _ nz
    have yn p : y p ≠ 0 := pow_ne_zero _ nz
    let M := of fun p q => ((x p-y q)^2)⁻¹
    have unit : IsUnit M := even_lattice_kernel_unit m IX (F d) (fun p => p.val.1.isLt) (by
      intro q
      by_contra! low
      exact fr d q ⟨_,low⟩ (Fin.ext rfl))
    have matrix : sideMinor (centeredLaplacian _ ζ) I J (fun b => F b) d =
        diagonal (fun p => -2*x p*(x p^m)⁻¹) * M * diagonal (fun q => y q^m*y q) := by
      ext p q
      simp only [sideMinor, of_apply, centered_slice, p.property, ite_true,
        Matrix.mul_diagonal, Matrix.diagonal_mul]
      rw [show (2*m)/2 = m by omega]
      change centeredKernel _ m _ (x p/y q) = _
      rw [even_centered_entry m _ _ _ (xn _) (yn _) (apart _ _) (by
        rw [div_pow]; unfold x y; rw [pow_right_comm ζ _ (2*m), pow_right_comm ζ _ (2*m), hz.pow_eq_one]; simp)]
      simp [M]; ring
    rw [matrix, det_mul,det_mul, det_diagonal,det_diagonal]
    have nM := ((Matrix.isUnit_iff_isUnit_det _).mp unit).ne_zero
    simp [Finset.prod_ne_zero_iff, xn, yn, nM]

end Whole
