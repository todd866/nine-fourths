import Whole.ZeitlinSide
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Half-size lifts in the perturbed Hermite basis of the even spin representation. -/

namespace Whole
open Matrix Polynomial
/-- Divide the initially vanishing rows by the parameter. Off-diagonal rows
then fix the off-diagonal unknowns; the diagonal first derivatives fix the rest. -/
theorem sphere_regular_pencil {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (A : Matrix (ι × ι) (ι × ι) (Polynomial K)) (d e : ι × ι → K)
    (h0 : ∀ u v, (A u v).coeff 0 = if u = v then d u else 0)
    (hd : ∀ i, d (i,i) = 0) (hn : ∀ i j, i ≠ j → d (i,j) ≠ 0)
    (h1 : ∀ i j, (A (i,i) (j,j)).coeff 1 = if i = j then e (i,i) else 0)
    (he : ∀ i, e (i,i) ≠ 0) :
    {t : K | (A.map (Polynomial.eval t)).det = 0}.Finite := by
  classical
  let B := of fun (u v : ι × ι) => if u.1=u.2 then (A u v).divX else A u v
  let M := B.map (Polynomial.eval 0)
  have off (i j : ι) (h : i ≠ j) (v : ι × ι) :
      M (i,j) v = if (i,j) = v then d (i,j) else 0 := by simp [M,B,h,h0,← coeff_zero_eq_eval_zero]
  have diag (i j : ι) : M (i,i) (j,j) = if i=j then e (i,i) else 0 := by
    simp [M,B,← coeff_zero_eq_eval_zero,coeff_divX,h1]
  have unit : IsUnit M := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    change Function.Injective M.mulVecLin
    apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro a ha
    have vanish (i j : ι) (h : i ≠ j) : a (i,j) = 0 := by
      have z := congrFun ha (i,j)
      change ∑ v, M (i,j) v * a v = 0 at z
      simpa [off i j h,ite_mul,hn i j h] using z
    funext ⟨i,j⟩
    by_cases eq : i=j
    · subst j
      have z := congrFun ha (i,i)
      change ∑ v, M (i,i) v * a v = 0 at z
      rw [Finset.sum_eq_single (i,i)] at z
      · simpa [diag,he] using z
      · rintro ⟨k,l⟩ _ ne
        by_cases h : k=l
        · subst l
          have hk : i ≠ k := by rintro rfl; exact ne rfl
          simp [diag,hk]
        · simp [vanish _ _ h]
      · simp
    · exact vanish i j eq
  have ev (t : K) : B.det.eval t = (B.map (Polynomial.eval t)).det :=
    (Polynomial.evalRingHom t).map_det B
  have nz : B.det ≠ 0 := by
    intro h
    have z := ev 0
    rw [h,Polynomial.eval_zero] at z
    exact ((Matrix.isUnit_iff_isUnit_det _).mp unit).ne_zero z.symm
  apply ((Set.finite_singleton (0 : K)).union (Polynomial.finite_setOfPred_isRoot nz)).subset
  intro t bad
  by_cases z : t = 0
  · exact Or.inl z
  · right
    change B.det.eval t = 0
    let s (u : ι × ι) := if u.1=u.2 then t else 1
    have scaled : A.map (Polynomial.eval t) = diagonal s * B.map (Polynomial.eval t) := by
      ext ⟨i,j⟩ v
      by_cases h : i=j
      · subst j
        have coeff : (A (i,i) v).coeff 0 = 0 := by simp [h0,hd]
        have p := Polynomial.X_mul_divX_add (A (i,i) v)
        rw [coeff,map_zero,add_zero] at p
        simpa [s,B,Matrix.diagonal_mul] using (congrArg (Polynomial.eval t) p).symm
      · simp [s,B,h,Matrix.diagonal_mul]
    rw [ev]
    change (A.map (Polynomial.eval t)).det = 0 at bad
    rw [scaled,det_mul,det_diagonal] at bad
    exact (mul_eq_zero.mp bad).resolve_left (Finset.prod_ne_zero_iff.mpr (fun i _ => by dsimp [s]; split <;> simp_all))

/-- Entries of the compressed sphere operator on the free lower-left block. -/
def sphereCompression {R ι : Type*} [CommRing R] (P M H : Matrix ι ι R) :
    Matrix (ι × ι) (ι × ι) R := of fun u v =>
  -(P u.1 v.1 * M v.2 u.2 + M u.1 v.1 * P v.2 u.2 + 2*H u.1 v.1 * H v.2 u.2)

/-- A nonzero first variation in each diagonal direction suffices for the full
sphere compression to be invertible away from a finite set. -/
theorem sphere_compression_generic {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    (P M H : Matrix ι ι (Polynomial K)) (t : ι → K) (ht : Function.Injective t)
    (p0 : ∀ i j, (P i j).coeff 0 = if i=j then -(t i)^2 else 0)
    (m0 : ∀ i j, (M i j).coeff 0 = if i=j then 1 else 0)
    (h0 : ∀ i j, (H i j).coeff 0 = if i=j then -(t i) else 0)
    (slope : ∀ i, (P i i).coeff 1 - (t i)^2*(M i i).coeff 1 - 2*t i*(H i i).coeff 1 ≠ 0) :
    {ε : K | ((sphereCompression P M H).map (Polynomial.eval ε)).det = 0}.Finite := by
  apply sphere_regular_pencil _ (fun u => (t u.1-t u.2)^2)
    (fun u => -2*((P u.1 u.1).coeff 1-(t u.1)^2*(M u.1 u.1).coeff 1-2*t u.1*(H u.1 u.1).coeff 1))
  · rintro ⟨i,j⟩ ⟨k,l⟩
    by_cases h : i=k <;> by_cases g : l=j <;>
      simp [sphereCompression,mul_coeff_zero,p0,m0,h0,h,g,Ne.symm,eq_comm]; grind
  · simp
  · intro i j h; exact pow_ne_zero _ (sub_ne_zero.mpr (ht.ne h))
  · intro i j
    by_cases h : i=j
    · subst j
      simp [sphereCompression,mul_coeff_one,p0,m0,h0]; ring
    · simp [sphereCompression,mul_coeff_one,p0,m0,h0,h,Ne.symm h]
  · intro i; exact mul_ne_zero (by norm_num) (slope i)

/-- Cardinal polynomials for the tangent and value coordinates of the rational
normal curve at the interpolation nodes. -/
noncomputable def tangentCardinal {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (t : ι → K) (i : ι) : Polynomial K := (X-C (t i))*(Lagrange.basis Finset.univ t i)^2

noncomputable def valueCardinal {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (t : ι → K) (i : ι) : Polynomial K :=
  let L := Lagrange.basis Finset.univ t i
  (1-C (2*L.derivative.eval (t i))*(X-C (t i)))*L^2

theorem hermite_cardinal_data {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (t : ι → K) (ht : Function.Injective t) (i j : ι) :
    (tangentCardinal t i).eval (t j) = 0 ∧
    (tangentCardinal t i).derivative.eval (t j) = (if i=j then 1 else 0) ∧
    (valueCardinal t i).eval (t j) = (if i=j then 1 else 0) ∧
    (valueCardinal t i).derivative.eval (t j) = 0 := by
  by_cases h : i=j
  · subst j
    simp [tangentCardinal,valueCardinal,derivative_mul,derivative_pow,
      Lagrange.eval_basis_self ht.injOn (Finset.mem_univ i)]
  · simp [tangentCardinal,valueCardinal,derivative_mul,derivative_pow,
      Lagrange.eval_basis_of_ne h (Finset.mem_univ j),h]

theorem hermite_tangent_curvature {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    (t : ι → K) (ht : Function.Injective t) {i j : ι} (ne : i ≠ j) :
    (tangentCardinal t i).derivative.derivative.eval (t j) ≠ 0 := by
  let s := (Finset.univ : Finset ι).erase i
  let A := ∏ k ∈ s.erase j, Lagrange.basisDivisor (t i) (t k)
  have fact : Lagrange.basis Finset.univ t i = C ((t i-t j)⁻¹)*(X-C (t j))*A :=
    (Finset.mul_prod_erase s (fun k => Lagrange.basisDivisor (t i) (t k))
      (Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩)).symm
  have nz : A.eval (t j) ≠ 0 := by
    rw [show A = _ from rfl, Polynomial.eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    obtain ⟨hj,rest⟩ := Finset.mem_erase.mp hk
    have hi := (Finset.mem_erase.mp rest).1
    simp [Lagrange.basisDivisor,sub_ne_zero.mpr (ht.ne hi.symm),sub_ne_zero.mpr (ht.ne hj.symm)]
  rw [tangentCardinal,fact,show (X-C (t i))*(C ((t i-t j)⁻¹)*(X-C (t j))*A)^2 =
    (X-C (t j))^2*((X-C (t i))*(C ((t i-t j)⁻¹)*A)^2) by ring]
  apply sphere_double_node
  simp [nz,sub_ne_zero.mpr (ht.ne ne),sub_ne_zero.mpr (ht.ne ne.symm)]

/-- The upper-right block after replacing vⱼ by vⱼ+εv′ at the next node.
The inverse basis change subtracts ε times the cyclic permutation of values. -/
noncomputable def spinBlock {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (t : ι → K) (σ : Equiv.Perm ι) (op : Polynomial K → Polynomial K) :
    Matrix ι ι (Polynomial K) := of fun i j =>
  let h := op (tangentCardinal t i)
  let g := op (valueCardinal t (σ.symm i))
  C (h.eval (t j)) + X*C (h.derivative.eval (t (σ j))-g.eval (t j)) -
    X^2*C (g.derivative.eval (t (σ j)))

noncomputable def spinLower {K : Type*} [Field K] (h : Polynomial K) := h.derivative
noncomputable def spinCartan {K : Type*} [Field K] (n : K) (h : Polynomial K) := C (n/2)*h - X*h.derivative
noncomputable def spinRaise {K : Type*} [Field K] (n : K) (h : Polynomial K) := C n*X*h - X^2*h.derivative

theorem spin_block_coefficients {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (t : ι → K) (σ : Equiv.Perm ι) (op : Polynomial K → Polynomial K) (i j : ι) :
    ((spinBlock t σ op i j).coeff 0 = (op (tangentCardinal t i)).eval (t j)) ∧
    ((spinBlock t σ op i j).coeff 1 = (op (tangentCardinal t i)).derivative.eval (t (σ j)) -
      (op (valueCardinal t (σ.symm i))).eval (t j)) := by
  simp [spinBlock,Polynomial.coeff_X_mul,Polynomial.coeff_C]

/-- Every fixed-point-free neighbor choice makes the spin compression
invertible outside a finite set of perturbation parameters. -/
theorem sphere_hermite_finite_exceptions {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    (t : ι → K) (ht : Function.Injective t) (σ : Equiv.Perm ι) (away : ∀ i, σ i ≠ i) (n : K) :
    {ε : K | ((sphereCompression (spinBlock t σ (spinRaise n)) (spinBlock t σ spinLower)
      (spinBlock t σ (spinCartan n))).map (Polynomial.eval ε)).det = 0}.Finite := by
  apply sphere_compression_generic _ _ _ t ht
  · intro i j
    rw [(spin_block_coefficients ..).1]
    obtain ⟨v,d,_⟩ := hermite_cardinal_data t ht i j
    by_cases h : i=j <;> simp_all [spinRaise]
  · intro i j
    rw [(spin_block_coefficients ..).1]
    exact (hermite_cardinal_data t ht i j).2.1
  · intro i j
    rw [(spin_block_coefficients ..).1]
    obtain ⟨v,d,_⟩ := hermite_cardinal_data t ht i j
    by_cases h : i=j <;> simp_all [spinCartan]
  · intro i
    simp only [(spin_block_coefficients t σ _ i i).2]
    obtain ⟨v,d,_⟩ := hermite_cardinal_data t ht i (σ i)
    have ne := (away i).symm
    simp [ne] at d
    apply ne_of_eq_of_ne (b := -(t (σ i)-t i)^2 * (tangentCardinal t i).derivative.derivative.eval (t (σ i)))
    ·
      dsimp only [spinRaise,spinLower,spinCartan]
      simp [derivative_mul,derivative_pow,v,d]
      ring
    · exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (sub_ne_zero.mpr (ht.ne (away i)))))
        (hermite_tangent_curvature t ht ne)

/-- Quadratic Casimir in a two-block basis. The factors on the far left and
right drop out when the input is supported in the lower-left block. -/
def sphereCasimir {K : Type*} [Field K] {m : ℕ}
    (L R P M H : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) :
    Square (m+m) K →ₗ[K] Square (m+m) K :=
  let re := Matrix.reindexLinearEquiv K K (finSumFinEquiv (m := m) (n := m)) (finSumFinEquiv (m := m) (n := m))
  let op : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K →ₗ[K] Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K :=
    { toFun := fun D => L*D+D*R-(P*D*M+M*D*P+(2:K) • (H*D*H))
      map_add' := by intros; simp [Matrix.mul_add,Matrix.add_mul,smul_add]; abel
      map_smul' := by intro c D; simp [smul_add,smul_sub,smul_comm (2:K) c] }
  re.toLinearMap.comp (op.comp re.symm.toLinearMap)

/-- Vectorizing the free block gives the compressed operator entry by entry. -/
theorem sphere_compression_apply {K ι : Type*} [Field K] [Fintype ι]
    (P M H D : Matrix ι ι K) (i j : ι) :
    (sphereCompression P M H).mulVec (fun v => D v.1 v.2) (i,j) =
    -(P*D*M+M*D*P+(2:K) • (H*D*H)) i j := by
  simp only [Matrix.mulVec,dotProduct,sphereCompression,of_apply,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Fintype.sum_prod_type,
    Finset.sum_mul,Finset.mul_sum,← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  ring

theorem sphere_casimir_lift {K : Type*} [Field K] {m : ℕ}
    (L R P M H : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K)
    (unit : IsUnit (sphereCompression P.toBlocks₁₂ M.toBlocks₁₂ H.toBlocks₁₂)) :
    Nonempty (SideLift (sphereCasimir L R P M H)
      (fun i => finSumFinEquiv (Sum.inl i)) (fun j => finSumFinEquiv (Sum.inr j))) := by
  classical
  let C := sphereCompression P.toBlocks₁₂ M.toBlocks₁₂ H.toBlocks₁₂
  let e := LinearEquiv.ofBijective C.mulVecLin ⟨Matrix.mulVec_injective_iff_isUnit.mpr unit,
    LinearMap.injective_iff_surjective.mp (Matrix.mulVec_injective_iff_isUnit.mpr unit)⟩
  let solve : Square m K →ₗ[K] Square m K :=
    { toFun := fun A => of fun i j => e.symm (fun u => A u.1 u.2) (i,j)
      map_add' := fun A B => by ext i j; exact congrFun (e.symm.map_add (fun u => A u.1 u.2) (fun u => B u.1 u.2)) _
      map_smul' := fun c A => by ext i j; exact congrFun (e.symm.map_smul c (fun u => A u.1 u.2)) _ }
  let placeBlock : Square m K →ₗ[K] Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K :=
    { toFun := fun A => fromBlocks 0 0 A 0
      map_add' := fun _ _ => by simp [Matrix.fromBlocks_add]
      map_smul' := fun _ _ => by simp [Matrix.fromBlocks_smul] }
  let place := (Matrix.reindexLinearEquiv K K finSumFinEquiv finSumFinEquiv).toLinearMap.comp placeBlock
  refine ⟨⟨place.comp solve,?_,?_,?_⟩⟩
  · intro A i k
    change fromBlocks 0 0 (solve A) 0 (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) (finSumFinEquiv.symm k) = 0
    rw [Equiv.symm_apply_apply]
    cases finSumFinEquiv.symm k <;> rfl
  · intro A k j
    change fromBlocks 0 0 (solve A) 0 (finSumFinEquiv.symm k) (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = 0
    rw [Equiv.symm_apply_apply]
    cases finSumFinEquiv.symm k <;> rfl
  · intro A i j
    let D := solve A
    have sol := congrFun (e.apply_symm_apply (fun u => A u.1 u.2)) (i,j)
    change C.mulVec (fun u => D u.1 u.2) (i,j) = A i j at sol
    rw [show C = _ from rfl,sphere_compression_apply] at sol
    change sphereCasimir L R P M H (place D) _ _ = _
    let Z : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K := fromBlocks 0 0 D 0
    let re := Matrix.reindexLinearEquiv K K (finSumFinEquiv (m := m) (n := m)) (finSumFinEquiv (m := m) (n := m))
    let Z' := re.symm (re Z)
    change (L*Z'+Z'*R-(P*Z'*M+M*Z'*P+(2:K) • (H*Z'*H)))
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = _
    rw [show Z'=Z from re.symm_apply_apply Z,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    unfold Z
    rw [← Matrix.fromBlocks_toBlocks L,← Matrix.fromBlocks_toBlocks R,
      ← Matrix.fromBlocks_toBlocks P,← Matrix.fromBlocks_toBlocks M,← Matrix.fromBlocks_toBlocks H]
    simpa [Matrix.fromBlocks_multiply,Matrix.fromBlocks_apply₁₂, Matrix.sub_apply,Matrix.add_apply] using sol

/-- A generator in the basis of tangents followed by values at the nodes.
Rows are the cardinal polynomial coordinates and columns are sampled jets. -/
noncomputable def hermiteGenerator {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (t : ι → K) (op : Polynomial K → Polynomial K) : Matrix (ι ⊕ ι) (ι ⊕ ι) K :=
  fromBlocks (of fun i j => (op (tangentCardinal t i)).derivative.eval (t j))
    (of fun i j => (op (tangentCardinal t i)).eval (t j))
    (of fun i j => (op (valueCardinal t i)).derivative.eval (t j))
    (of fun i j => (op (valueCardinal t i)).eval (t j))

/-- The second family of columns is perturbed by ε times the permuted first family. -/
def hermiteShear {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (z : K) : Matrix (ι ⊕ ι) (ι ⊕ ι) K :=
  fromBlocks 1 (of fun i j => if i=σ j then z else 0) 0 1

theorem hermite_shear_inverse {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (z : K) : hermiteShear σ (-z) * hermiteShear σ z = 1 := by
  rw [hermiteShear,hermiteShear,Matrix.fromBlocks_multiply]
  simp only [mul_one,one_mul,zero_mul,mul_zero,add_zero,zero_add]
  have eq : of (fun i j => if i=σ j then z else 0) + of (fun i j => if i=σ j then -z else 0) = 0 := by
    ext i j; by_cases h : i=σ j <;> simp [h]
  rw [eq]; exact Matrix.fromBlocks_one

noncomputable def perturbedSpin {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (t : ι → K) (σ : Equiv.Perm ι) (op : Polynomial K → Polynomial K) (z : K) :=
  hermiteShear σ (-z)*hermiteGenerator t op*hermiteShear σ z

theorem perturbed_spin_block {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (t : ι → K) (σ : Equiv.Perm ι) (op : Polynomial K → Polynomial K) (z : K) :
    (perturbedSpin t σ op z).toBlocks₁₂ = (spinBlock t σ op).map (Polynomial.eval z) := by
  ext i j
  simp only [perturbedSpin,hermiteGenerator,hermiteShear,Matrix.fromBlocks_multiply,
    zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,Matrix.toBlocks_fromBlocks₁₂,
    spinBlock,Matrix.map_apply,of_apply,eval_sub,eval_add,eval_mul,eval_X,eval_C,eval_pow]
  have iff (i j : ι) : i=σ j ↔ σ.symm i=j := by rw [Equiv.symm_apply_eq]
  simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.of_apply,ite_mul,mul_ite,zero_mul,mul_zero,
    iff,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp only [Equiv.symm_apply_eq,Finset.sum_ite_eq', Finset.mem_univ,ite_true]
  ring

/-- The perturbed spin operators lift an arbitrary half-size product in every
even dimension, for all parameters outside a finite exceptional set. -/
theorem even_sphere_half_side {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (t : Fin m → K) (ht : Function.Injective t) (σ : Equiv.Perm (Fin m)) (away : ∀ i, σ i ≠ i)
    (n : K) : ∃ E : Set K, E.Finite ∧ ∀ z ∉ E, ∀ L R,
    Nonempty (SideLift (sphereCasimir L R (perturbedSpin t σ (spinRaise n) z)
      (perturbedSpin t σ spinLower z) (perturbedSpin t σ (spinCartan n) z))
      (fun i => finSumFinEquiv (Sum.inl i)) (fun j => finSumFinEquiv (Sum.inr j))) := by
  refine ⟨_,sphere_hermite_finite_exceptions t ht σ away n,?_⟩
  intro z good L R
  apply sphere_casimir_lift
  simp only [perturbed_spin_block]
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  change ((sphereCompression _ _ _).map (Polynomial.eval z)).det ≠ 0 at good
  rw [show sphereCompression ((spinBlock t σ (spinRaise n)).map (Polynomial.eval z))
      ((spinBlock t σ spinLower).map (Polynomial.eval z)) ((spinBlock t σ (spinCartan n)).map (Polynomial.eval z)) =
      (sphereCompression (spinBlock t σ (spinRaise n)) (spinBlock t σ spinLower) (spinBlock t σ (spinCartan n))).map (Polynomial.eval z) by
    ext u v; simp [sphereCompression]]
  exact good

/-- Sampling derivatives and values is an isomorphism in degree < 2m. -/
noncomputable def hermiteSamples {K : Type*} [Field K] {m : ℕ} (t : Fin m → K) :
    degreeLT K (m+m) →ₗ[K] (Fin m ⊕ Fin m → K) :=
  LinearMap.pi fun u => Sum.elim (fun i => ((leval (t i)).comp Polynomial.derivative).comp
    (degreeLT K (m+m)).subtype) (fun i => (leval (t i)).comp (degreeLT K (m+m)).subtype) u

theorem hermite_samples_bijective {K : Type*} [Field K] {m : ℕ} (t : Fin m → K)
    (ht : Function.Injective t) : Function.Bijective (hermiteSamples t) := by
  classical
  let card : (Fin m ⊕ Fin m) → Polynomial K := Sum.elim (tangentCardinal t) (valueCardinal t)
  have mem (u) : card u ∈ degreeLT K (m+m) := by
    have deg (i : Fin m) := Lagrange.natDegree_basis ht.injOn (Finset.mem_univ i)
    simp only [Finset.card_univ,Fintype.card_fin] at deg
    have bound (i : Fin m) : (Lagrange.basis Finset.univ t i ^2).natDegree ≤ 2*(m-1) :=
      (natDegree_pow_le).trans_eq (by rw [deg])
    suffices h : (card u).natDegree < m+m from mem_degreeLT.mpr (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr h))
    cases u with
    | inl i =>
      have positive : 0 < m := (Nat.zero_le _).trans_lt i.isLt
      dsimp only [card,Sum.elim_inl,tangentCardinal]
      exact lt_of_le_of_lt natDegree_mul_le (by
        rw [natDegree_X_sub_C]; have := bound i; omega)
    | inr i =>
      have positive : 0 < m := (Nat.zero_le _).trans_lt i.isLt
      dsimp only [card,Sum.elim_inr,valueCardinal]
      apply lt_of_le_of_lt natDegree_mul_le
      have l (c : K) : ((1 : Polynomial K)-C c*(X-C (t i))).natDegree ≤ 1 :=
        (natDegree_sub_le ..).trans (max_le (by simp) ((natDegree_C_mul_le ..).trans (by simp)))
      have := l (2*(Lagrange.basis Finset.univ t i).derivative.eval (t i))
      have := bound i
      omega
  let p (u) : degreeLT K (m+m) := ⟨card u,mem u⟩
  have dual (i j : Fin m ⊕ Fin m) : hermiteSamples t (p i) j = if i=j then 1 else 0 := by
    cases i with
    | inl i =>
      cases j with
      | inl j => simpa [hermiteSamples,p,card] using (hermite_cardinal_data t ht i j).2.1
      | inr j => simpa [hermiteSamples,p,card] using (hermite_cardinal_data t ht i j).1
    | inr i =>
      cases j with
      | inl j => simpa [hermiteSamples,p,card] using (hermite_cardinal_data t ht i j).2.2.2
      | inr j => simpa [hermiteSamples,p,card] using (hermite_cardinal_data t ht i j).2.2.1
  have onto : Function.Surjective (hermiteSamples t) := by
    intro v
    refine ⟨∑ i, v i • p i,?_⟩
    ext j
    cases j <;> simp [map_sum,Finset.sum_apply,Pi.smul_apply,dual]
  let eqv := Polynomial.degreeLTEquiv K (m+m)
  let _ : FiniteDimensional K (degreeLT K (m+m)) := Module.Finite.equiv eqv.symm
  have dim : Module.finrank K (degreeLT K (m+m)) = Module.finrank K (Fin m ⊕ Fin m → K) := by
    rw [eqv.finrank_eq]; simp
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr onto,onto⟩

/-- At spin degree 2m−1 the cyclic neighbor has no fixed point for m ≥ 2. -/
theorem even_sphere_cyclic_half_side {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (t : Fin m → K) (ht : Function.Injective t) (hm : 2 ≤ m) : ∃ E : Set K, E.Finite ∧ ∀ z ∉ E, ∀ L R,
    Nonempty (SideLift (sphereCasimir L R (perturbedSpin t (finRotate m) (spinRaise (2*(m:K)-1)) z)
      (perturbedSpin t (finRotate m) spinLower z) (perturbedSpin t (finRotate m) (spinCartan (2*(m:K)-1)) z))
      (fun i => finSumFinEquiv (Sum.inl i)) (fun j => finSumFinEquiv (Sum.inr j))) := by
  apply even_sphere_half_side _ ht
  intro i eq
  let _ : NeZero m := ⟨by omega⟩
  rw [finRotate_apply] at eq
  have z : (1 : Fin m) = 0 := add_eq_left.mp eq
  have bad := congrArg Fin.val z
  change 1%m = 0 at bad
  rw [Nat.mod_eq_of_lt (by omega)] at bad
  contradiction

/-- The three polynomial operators in the monomial basis. At k=n the
raising coefficient vanishes, preserving the finite spin representation. -/
theorem spin_monomials {K : Type*} [Field K] (n : K) (k : ℕ) :
    spinLower ((X : Polynomial K)^k) = C (k:K)*X^(k-1) ∧
    spinCartan n (X^k) = C (n/2-k)*X^k ∧ spinRaise n (X^k) = C (n-k)*X^(k+1) := by
  simp only [spinLower,spinCartan,spinRaise,derivative_X_pow,true_and,Polynomial.C_sub]
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.add_one_sub_one,pow_succ]
    constructor <;> ring


/-- The physical ladder in coordinates counted down from the highest weight. -/
noncomputable def spinWeight (n k : ℕ) : ℝ := Real.sqrt ((k+1:ℝ)*(n-k:ℝ))

/-- Coefficients of the coherent-state curve in the normalized spin basis.
Conjugating the monomial generators by this diagonal gives the two symmetric
square-root ladders. -/
noncomputable def spinScale (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => spinWeight n k * spinScale n k / (k+1:ℝ)

theorem spin_scale_positive {n k : ℕ} (h : k ≤ n) : 0 < spinScale n k := by
  induction k with
  | zero => simp [spinScale]
  | succ k ih =>
    have hk : (k:ℝ) < n := by exact_mod_cast h
    exact div_pos (mul_pos (Real.sqrt_pos.mpr (mul_pos (by positivity) (sub_pos.mpr hk)))
      (ih (by omega))) (by positivity)

theorem spin_scale_intertwines (n : ℕ) :
    let d (i : Fin (n+1)) := spinScale n i.val
    let lower : Square (n+1) ℝ := of fun i j => if j.val+1=i.val then (i.val:ℝ) else 0
    let raise : Square (n+1) ℝ := of fun i j => if i.val+1=j.val then (n-i.val:ℝ) else 0
    let ladder : Square (n+1) ℝ := of fun i j => if j.val+1=i.val then spinWeight n j.val else 0
    IsUnit (diagonal d) ∧ diagonal d*lower = ladder*diagonal d ∧ diagonal d*raise = ladderᵀ*diagonal d := by
  intro d lower raise ladder
  have step (k : ℕ) : (k+1:ℝ)*spinScale n (k+1) = spinWeight n k*spinScale n k := by
    rw [spinScale]; field_simp [show (k:ℝ)+1 ≠ 0 by positivity]
  have back (k : ℕ) (hk : k < n) : (n-k:ℝ)*spinScale n k = spinWeight n k*spinScale n (k+1) := by
    have h : 0 ≤ (k+1:ℝ)*(n-k:ℝ) := mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hk.le))
    have sq : (spinWeight n k)^2 = _ := Real.sq_sqrt h
    rw [spinScale]
    field_simp [show (k:ℝ)+1 ≠ 0 by positivity]
    linear_combination -(spinScale n k)*sq
  refine ⟨?_,?_,?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det,det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => (spin_scale_positive (by omega : i.val ≤ n)).ne'))
  · apply Matrix.ext; intro i j
    by_cases h : j.val+1=i.val
    · simp only [Matrix.diagonal_mul,Matrix.mul_diagonal,d,lower,ladder,of_apply,h,ite_true]
      rw [← h,Nat.cast_succ,mul_comm (spinScale n (j.val+1))]
      exact step _
    · simp [Matrix.diagonal_mul,Matrix.mul_diagonal,d,lower,ladder,h]
  · apply Matrix.ext; intro i j
    by_cases h : i.val+1=j.val
    · simp only [Matrix.diagonal_mul,Matrix.mul_diagonal,d,raise,ladder,transpose_apply,of_apply,h,ite_true]
      rw [← h,mul_comm (spinScale n i.val)]
      exact back _ (by omega)
    · simp [Matrix.diagonal_mul,Matrix.mul_diagonal,d,raise,ladder,h]

end Whole
