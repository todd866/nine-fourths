import Whole.ZeitlinHardness
import Unification.QuantumClassical
import Unification.Clocks

/-! Matrix multiplication restrictions for the commutator and the Euler–Zeitlin
polarization, and the effect of restricting the clock-shift group. -/

namespace Unification.OmegaMoves

open Matrix Whole

/-- The full inner index is available: only the exterior row and column sets
must be disjoint to kill the reverse product. -/
theorem matrixMul_restricts_commutator {K : Type*} [CommRing K] {N p q : ℕ}
    (I : Fin p ↪ Fin N) (J : Fin q ↪ Fin N) (apart : ∀ i j, I i ≠ J j) :
    ∃ (L : Matrix (Fin p) (Fin N) K →ₗ[K] Square N K)
      (R : Matrix (Fin N) (Fin q) K →ₗ[K] Square N K)
      (D : Square N K →ₗ[K] Matrix (Fin p) (Fin q) K),
      ∀ A B, D (L A * R B - R B * L A) = A * B := by
  let U := rowSelector (R := K) I
  let V := rowSelector (R := K) J
  have uu : U * Uᵀ = 1 := by
    ext i j
    rw [show U = rowSelector I from rfl, selected_rows]
    simp [rowSelector, I.injective.eq_iff, Matrix.one_apply, eq_comm]
  have vv : V * Vᵀ = 1 := by
    ext i j
    rw [show V = rowSelector J from rfl, selected_rows]
    simp [rowSelector, J.injective.eq_iff, Matrix.one_apply, eq_comm]
  have vu : V * Uᵀ = 0 := by
    ext j i
    rw [show V = rowSelector J from rfl, selected_rows]
    simp [U, rowSelector, apart i j]
  refine ⟨
    { toFun := fun A => Uᵀ * A
      map_add' := by intros; simp [Matrix.mul_add]
      map_smul' := by intros; simp },
    { toFun := fun B => B * V
      map_add' := by intros; simp [Matrix.add_mul]
      map_smul' := by intros; simp },
    { toFun := fun C => U * C * Vᵀ
      map_add' := by intros; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := by intros; simp }, ?_⟩
  intro A B
  change U * (Uᵀ * A * (B * V) - B * V * (Uᵀ * A)) * Vᵀ = A * B
  have hzero : B * V * (Uᵀ * A) = 0 := by
    calc
      _ = B * (V * Uᵀ) * A := by simp only [Matrix.mul_assoc]
      _ = 0 := by simp [vu]
  calc
    _ = (U * Uᵀ) * (A * B) * (V * Vᵀ) := by
      rw [hzero, sub_zero]
      simp only [Matrix.mul_assoc]
    _ = A * B := by simp [uu, vv]

/-- A SideLift gives a restriction of the polarized field in streamfunction
coordinates. In these coordinates the quadratic map is `S ↦ [Δ S, S]`. -/
theorem matrixMul_restricts_streamPolar {K : Type*} [CommRing K] {N m : ℕ}
    (Δ : Square N K →ₗ[K] Square N K) (I J : Fin m → Fin N)
    (apart : ∀ i j, I i ≠ J j) (hj : Function.Injective J) (H : SideLift Δ I J) :
    ∃ (E F : Square m K →ₗ[K] Square N K) (D : Square N K →ₗ[K] Square m K),
      ∀ A B, D (Δ (E A) * F B - F B * Δ (E A) +
        (Δ (F B) * E A - E A * Δ (F B))) = A * B := by
  let U := rowSelector (R := K) I
  let V := rowSelector (R := K) J
  let put : Square m K →ₗ[K] Square N K :=
    { toFun := fun B => Vᵀ * B * V
      map_add' := by intros; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := by intros; simp }
  let readBlock : Square N K →ₗ[K] Square m K :=
    { toFun := fun W => U * W * Vᵀ
      map_add' := by intros; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := by intros; simp }
  let F := put - H.lift.comp (readBlock.comp (Δ.comp put))
  let Q (S : Square N K) := Δ S * S - S * Δ S
  have eval (A B) : readBlock (Q (H.lift A + F B)) = A * B := by
    have heq : H.lift A + F B = put B + H.lift (A - readBlock (Δ (put B))) := by
      simp only [F, LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
      abel
    rw [heq]
    exact sideLift_one_evaluation Δ I J apart hj H A B
  refine ⟨H.lift, F, readBlock, fun A B => ?_⟩
  have hA : readBlock (Q (H.lift A)) = 0 := by simpa using eval A 0
  have hB : readBlock (Q (F B)) = 0 := by simpa using eval 0 B
  have hpolar : Q (H.lift A + F B) - Q (H.lift A) - Q (F B) =
      Δ (H.lift A) * F B - F B * Δ (H.lift A) +
        (Δ (F B) * H.lift A - H.lift A * Δ (F B)) := by
    simp only [Q, map_add, Matrix.add_mul, Matrix.mul_add]
    abel
  rw [← hpolar, map_sub, map_sub, eval, hA, hB, sub_zero, sub_zero]

/-- The scalar kernel condition suffices to construct the inverse required by
the vorticity-coordinate reduction. The initial matrix entry specifies the
scalar to subtract. -/
theorem exists_inverseModScalars_of_ker_le {K : Type*} [Field K] {N : ℕ}
    (i : Fin N) (Δ : Square N K →ₗ[K] Square N K)
    (hker : LinearMap.ker Δ ≤ K ∙ (1 : Square N K)) :
    ∃ inv, InverseModScalars K Δ inv := by
  let P : Square N K →ₗ[K] Square N K :=
    { toFun := fun S => S - S i i • 1
      map_add' := by intros; simp [add_smul]; abel
      map_smul' := by intros; simp [smul_sub, smul_smul] }
  have hp : LinearMap.ker Δ ≤ LinearMap.ker P := by
    intro S hS
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hker hS)
    simp [P]
  let δ := (LinearMap.ker Δ).liftQ Δ le_rfl
  obtain ⟨leftInv, hleft⟩ := δ.exists_leftInverse_of_injective
    ((LinearMap.ker Δ).ker_liftQ_eq_bot' Δ rfl)
  refine ⟨((LinearMap.ker Δ).liftQ P hp).comp leftInv, fun S => ⟨-S i i, ?_⟩⟩
  have h (x : Square N K ⧸ LinearMap.ker Δ) : leftInv (δ x) = x :=
    LinearMap.congr_fun hleft x
  change (LinearMap.ker Δ).liftQ P hp (leftInv (δ ((LinearMap.ker Δ).mkQ S))) = _
  rw [h]
  change S - S i i • 1 = S + (-S i i) • 1
  rw [neg_smul, sub_eq_add_neg]

/-- Exact rank in the local slice model is exactly decomposition length in
the three-site coefficient model. The output is the third coefficient index. -/
theorem hasExactRankLe_iff_coefficient_decomposition {ι : Type*} [Fintype ι]
    [DecidableEq ι] (μ : QuantumClassical.BilinearLaw ι) (r : ℕ) :
    QuantumClassical.HasExactRankLe μ r ↔
      ∃ (A B C : Fin r → ι → ℝ), ∀ i j k,
        μ (Pi.single i 1) (Pi.single j 1) k = ∑ t, A t i * B t j * C t k := by
  open QuantumClassical in
  constructor
  · rintro ⟨P, Q, R, h⟩
    refine ⟨P, Q, fun t k => R k t, fun i j k => ?_⟩
    have h' := congrArg (fun M : Matrix ι ι ℝ => M k j) (h (Pi.single i 1))
    rw [mul_diagonal_mul_apply] at h'
    simpa [sliceMat, Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm, mul_left_comm,
      mul_assoc] using h'
  · rintro ⟨A, B, C, h⟩
    let R : Matrix ι (Fin r) ℝ := Matrix.of fun k t => C t k
    refine ⟨A, B, R, fun x => ?_⟩
    ext k j
    change μ x (Pi.single j 1) k = (R * diagonal (Matrix.mulVec (Matrix.of A) x) * Matrix.of B) k j
    rw [mul_diagonal_mul_apply]
    have hx : x = ∑ i : ι, x i • Pi.single i (1 : ℝ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h, Finset.mul_sum,
      Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [R, Matrix.of_apply, mul_comm, mul_left_comm]

/-- A shared shift parameter acts trivially. Every entry, and indeed every
function of the pair data, is invariant under this restricted action. -/
theorem shared_clockShift_fixes {ι K : Type*} [Field K]
    (u : Kˣ) (X : Clocks.PairData ι K) :
    Clocks.shiftAction (fun _ => u) X = X := by
  funext i j
  simp only [Clocks.shiftAction]
  rw [mul_comm (u : K), mul_assoc, mul_inv_cancel₀ (Units.ne_zero u), mul_one]

end Unification.OmegaMoves
