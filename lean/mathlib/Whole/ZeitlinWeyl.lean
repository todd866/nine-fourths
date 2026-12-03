import Whole.ZeitlinSide
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! Standard and twisted cyclic bases for the even torus. -/

namespace Whole
open Matrix
/-- For a Weyl pair, an eigenvector of T = U V⁻¹ and its translates give
the cyclic basis, with the indicated weights for U = T V. -/
theorem weyl_shift_basis {K : Type*} [Field K] [IsAlgClosed K] {N : ℕ} [NeZero N]
    {q : K} (root : IsPrimitiveRoot q N)
    (T V : (Fin N → K) ≃ₗ[K] (Fin N → K)) (period : V^N = 1)
    (weyl : ∀ v, T (V v) = q • V (T v)) :
    ∃ (weight : K) (b : Module.Basis (Fin N) K (Fin N → K)), weight ≠ 0 ∧
      (∀ i, T (b i) = (weight*q^i.val) • b i) ∧ (∀ i, V (b i) = b (i+1)) ∧
      (∀ i, T (V (b i)) = (weight*q^(i.val+1)) • b (i+1)) := by
  classical
  obtain ⟨l,hl⟩ := Module.End.exists_eigenvalue T.toLinearMap
  obtain ⟨v,ev⟩ := hl.exists_hasEigenvector
  obtain ⟨eq,vn⟩ := Module.End.hasEigenvector_iff.mp ev
  rw [Module.End.mem_eigenspace_iff] at eq
  change T v = l • v at eq
  have ln : l ≠ 0 := by
    intro h
    rw [h,zero_smul] at eq
    exact vn (T.map_eq_zero_iff.mp eq)
  let f (n : ℕ) := (V^n) v
  have shift (n) : f (n+1) = V (f n) := by simp [f,pow_succ',LinearEquiv.mul_apply]
  have eig n : T (f n) = (l*q^n) • f n := by
    induction n with
    | zero => simpa [f] using eq
    | succ n ih => rw [shift,weyl,ih,map_smul,smul_smul,pow_succ]; congr 1; ring
  have ind := Module.End.eigenvectors_linearIndependent' T.toLinearMap (fun i : Fin N => l*q^i.val)
    (fun i j eq => Fin.ext (root.pow_inj i.isLt j.isLt (mul_left_cancel₀ ln eq)))
    (fun i => f i.val) (fun i => Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr (eig _),fun z =>
      vn ((V^i.val).map_eq_zero_iff.mp z)⟩)
  let b := basisOfLinearIndependentOfCardEqFinrank ind (Module.finrank_fintype_fun_eq_card K).symm
  have bv (i : Fin N) : b i = f i.val := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i
  have cyc (i : Fin N) : V (b i) = b (i+1) := by
    rw [bv,bv,← shift]
    have e : (i+1).val = (i.val+1)%N := by
      rw [Fin.val_add]; exact Nat.add_mod_mod ..
    rw [e]
    by_cases h : i.val+1 < N
    · rw [Nat.mod_eq_of_lt h]
    · rw [show i.val+1 = N by omega]; simp [f,period]
  refine ⟨l,b,ln,fun i => by rw [bv]; exact eig _,cyc,fun i => ?_⟩
  rw [weyl,show T (b i) = (l*q^i.val) • b i by rw [bv]; exact eig i.val,map_smul,cyc,smul_smul,pow_succ]
  congr 1; ring

/-- The odd difference d=2k−1 contributes a phase of m-th power −1. -/
theorem odd_difference_phase {K : Type*} [Field K] {m : ℕ} [NeZero m] {q : K}
    (hz : IsPrimitiveRoot q (2*m)) (k : ℕ) : ((q^2)^k/q)^m = -1 := by
  have hm : IsPrimitiveRoot (q^m) 2 := by
    simpa [Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (NeZero.ne m))] using
      hz.pow_of_dvd (NeZero.ne m) (dvd_mul_left m 2)
  have h := hm.eq_neg_one_of_two_right
  rw [div_pow,pow_right_comm _ k m, ← pow_mul q 2 m,hz.pow_eq_one,h]; simp

/-- The even and odd standard indices, with the cyclic coordinate on each. -/
def parityIndex {m : ℕ} [NeZero m] (b : Bool) (r : ZMod m) : Fin (2*m) :=
  ⟨2*r.val + if b then 1 else 0,by have := ZMod.val_lt r; cases b <;> simp <;> omega⟩

def parityChart (m : ℕ) [NeZero m] : Fin (2*m) ≃ Bool × ZMod m where
  toFun i := (decide (i.val%2=1),((i.val/2:ℕ):ZMod m))
  invFun p := parityIndex p.1 p.2
  left_inv i := by
    apply Fin.ext
    have h : i.val/2 < m := by omega
    simp [parityIndex,ZMod.val_natCast_of_lt h]; split <;> omega
  right_inv := by
    rintro ⟨b,r⟩
    cases b <;> simp [parityIndex,Nat.add_div]

theorem parity_next_even {m : ℕ} [NeZero m] (r : ZMod m) :
    parityIndex false r + 1 = parityIndex true r := by
  apply Fin.ext
  rw [Fin.val_add]; change (_ + 1 % _) % _ = _; rw [Nat.add_mod_mod]
  have := ZMod.val_lt r
  simp [parityIndex,Nat.mod_eq_of_lt (show 2*r.val+1 < 2*m by omega)]

theorem parity_next_odd {m : ℕ} [NeZero m] (r : ZMod m) :
    parityIndex true r + 1 = parityIndex false (r+1) := by
  apply Fin.ext
  rw [Fin.val_add]; change (_ + 1 % _) % _ = _; rw [Nat.add_mod_mod]
  simp only [parityIndex,ite_true,Bool.false_eq_true,ite_false,add_zero,ZMod.val_add]
  rw [show (1 : ZMod m).val = 1%m by simpa using ZMod.val_natCast m 1, Nat.add_mod_mod]
  rw [show 2*r.val+1+1 = 2*(r.val+1) by omega,Nat.mul_mod_mul_left]

/-- Lift a simultaneous nearest-neighbor shift given its two parity weights. -/
theorem even_local_half_side {K : Type*} [Field K] {m : ℕ} [NeZero m]
    (a plus minus : Square (2*m) K) (p q : ZMod m → K)
    (hp : ∀ r s, plus (parityIndex false r) (parityIndex true s) = p (r-s))
    (hq : ∀ r s, minus (parityIndex false r) (parityIndex true s) = q (r-s))
    (solve : Function.Bijective (cyclicStencil p q)) :
    Nonempty (SideLift (localLaplacian a plus minus)
      (fun i => parityIndex false (ZMod.finEquiv m i)) (fun j => parityIndex true (ZMod.finEquiv m j))) := by
  apply even_stencil_half_lift (parityChart m) _ p q (fun r s => a (parityIndex false r) (parityIndex true s)) solve
  intro W r s
  simp only [localLaplacian,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply]
  change a _ _ * _ + plus (parityIndex false r) (parityIndex true s) * W _ _ +
    minus (parityIndex false r) (parityIndex true s) * W _ _ = _
  have chart (b : Bool) (z : ZMod m) : (parityChart m).symm (b,z) = parityIndex b z := rfl
  simp only [chart]
  rw [hp,hq,parity_next_even,parity_next_odd]
  have pr : parityIndex false r - 1 = parityIndex true (r-1) :=
    (eq_sub_iff_add_eq.mpr ((parity_next_odd (r-1)).trans (congrArg (parityIndex false) (sub_add_cancel r 1)))).symm
  have ps : parityIndex true s - 1 = parityIndex false s :=
    (eq_sub_iff_add_eq.mpr (parity_next_even s)).symm
  rw [pr,ps]

theorem even_standard_torus_half_side {K : Type*} [Field K] [CharZero K] {m : ℕ} [NeZero m]
    (odd : Odd m) (a : Square (2*m) K) :
    Nonempty (SideLift (localLaplacian a (fun _ _ => -1) (fun _ _ => -1))
      (fun i => parityIndex false (ZMod.finEquiv m i)) (fun j => parityIndex true (ZMod.finEquiv m j))) :=
  even_local_half_side _ _ _ _ _ (fun _ _ => rfl) (fun _ _ => rfl) (odd_period_torus odd)

/-- Simultaneous shift weights of the two conjugations in the cyclic Weyl basis. -/
theorem twisted_torus_half_side {K : Type*} [Field K] [CharZero K] {m : ℕ} [NeZero m]
    (even : Even m) {q : K} (root : IsPrimitiveRoot q (2*m)) (a : Square (2*m) K) :
    let w (i : Fin (2*m)) := q^i.val
    Nonempty (SideLift (localLaplacian a (fun i j => -(1+w j/w i)) (fun i j => -(1+w i/w j)))
      (fun i => parityIndex false (ZMod.finEquiv m i)) (fun j => parityIndex true (ZMod.finEquiv m j))) := by
  intro w
  let χ (r : ZMod m) := (q^2)^r.val
  have qn := root.ne_zero (Nat.mul_ne_zero (by decide) (NeZero.ne m))
  have nonzero r : χ r ≠ 0 := pow_ne_zero _ (pow_ne_zero _ qn)
  have qm : (q^2)^m = 1 := by rw [← pow_mul, root.pow_eq_one]
  have add (r s) : χ (r+s) = χ r * χ s := by
    dsimp [χ]; rw [ZMod.val_add,← pow_add]
    exact (pow_eq_pow_mod _ qm).symm
  have ratio r s : χ (r-s) = χ r / χ s := (eq_div_iff (nonzero _)).mpr (by rw [← add,sub_add_cancel])
  let z d := χ d/q
  apply even_local_half_side _ _ _ (fun d => -(1+(z d)⁻¹)) (fun d => -(1+z d))
  · intro r s
    dsimp only [z]; rw [ratio]; simp only [w,parityIndex,ite_true,Bool.false_eq_true,ite_false,add_zero,pow_succ,pow_mul,χ]
    field_simp [qn]
  · intro r s
    dsimp only [z]; rw [ratio]; simp only [w,parityIndex,ite_true,Bool.false_eq_true,ite_false,add_zero,pow_succ,pow_mul,χ]
    field_simp [qn]
  · exact even_period_torus even _ (fun d => odd_difference_phase root d.val)

/-- Forward shift with weight at the destination, and its reverse. -/
def forwardShift {K : Type*} [Field K] {N : ℕ} [NeZero N] (w : Fin N → K) : Square N K :=
  of fun i j => if i=j+1 then w i else 0
def reverseShift {K : Type*} [Field K] {N : ℕ} [NeZero N] (w : Fin N → K) : Square N K :=
  of fun i j => if j=i+1 then (w j)⁻¹ else 0

theorem shift_conjugations {K : Type*} [Field K] {N : ℕ} [NeZero N]
    (w : Fin N → K) (W : Square N K) (i j : Fin N) :
    (forwardShift w * W * reverseShift w) i j = w i/w j * W (i-1) (j-1) ∧
    (reverseShift w * W * forwardShift w) i j = w (j+1)/w (i+1) * W (i+1) (j+1) := by
  have test (a b : Fin N) : (a=b+1) ↔ a-1=b := sub_eq_iff_eq_add.symm
  constructor
  · simp [Matrix.mul_apply,forwardShift,reverseShift,test,ite_mul,mul_ite,div_eq_mul_inv]; ring
  · simp [Matrix.mul_apply,forwardShift,reverseShift,ite_mul,mul_ite,div_eq_mul_inv]; ring

theorem reverse_shift_inverse {K : Type*} [Field K] {N : ℕ} [NeZero N]
    (w : Fin N → K) (nz : ∀ i,w i ≠ 0) :
    forwardShift w * reverseShift w = 1 ∧ reverseShift w * forwardShift w = 1 := by
  constructor <;> ext i j
  · by_cases eq : i=j <;> simpa [Matrix.one_apply,sub_left_inj,nz,eq] using (shift_conjugations w 1 i j).1
  · by_cases eq : i=j <;> simpa [Matrix.one_apply,nz,eq] using (shift_conjugations w 1 i j).2

/-- The four conjugations of the torus Laplacian agree entrywise with the
twisted stencil in the cyclic Weyl basis. The eigenvalue cancels. -/
theorem weyl_conjugation_stencil {K : Type*} [Field K] {N : ℕ} [NeZero N] {q l : K}
    (root : IsPrimitiveRoot q N) (ln : l ≠ 0) (W : Square N K) :
    let w (i : Fin N) := l*q^i.val
    let u := forwardShift w
    let v := forwardShift (fun _ : Fin N => (1:K))
    let ui := reverseShift w
    let vi := reverseShift (fun _ : Fin N => (1:K))
    (4:K) • W-u*W*ui-ui*W*u-v*W*vi-vi*W*v =
      localLaplacian (fun _ _ => 4) (fun i j => -(1+q^j.val/q^i.val))
        (fun i j => -(1+q^i.val/q^j.val)) W := by
  intro w u v ui vi
  have qn := root.ne_zero (NeZero.ne N)
  have step (i : Fin N) : q^(i+1).val = q^i.val*q := by
    have eq : (i+1).val = (i.val+1)%N := by rw [Fin.val_add]; exact Nat.add_mod_mod ..
    rw [eq,← pow_eq_pow_mod _ root.pow_eq_one,pow_succ]
  ext i j
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  rw [(shift_conjugations w W i j).1,(shift_conjugations w W i j).2,
    (shift_conjugations (fun _ => (1:K)) W i j).1,(shift_conjugations (fun _ => (1:K)) W i j).2]
  simp [localLaplacian,w,step]
  field_simp [ln,qn]; ring

end Whole
