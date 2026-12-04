import Whole.ZeitlinHardness
import Mathlib.Analysis.Matrix.Normed

/-! # Relative error and matrix multiplication rank

The matrix algebra factorization uses the zero-product characterization of Brešar,
Grašič and Sánchez Ortega, *Zero product determined matrix algebras* (2009).
The norm convention for relative error compares against the exact product itself.
-/

namespace Whole.ZeroProductFidelity

open Matrix
open scoped Matrix.Norms.Elementwise

variable {K : Type*} [Field K] {m : ℕ} {V : Type*} [AddCommGroup V] [Module K V]

/-- Moving an idempotent between slots leaves a zero-product preserving bilinear map unchanged. -/
theorem balance_idempotent (B : Square m K →ₗ[K] Square m K →ₗ[K] V)
    (hz : ∀ A C, A * C = 0 → B A C = 0) (X P Y : Square m K) (hid : P * P = P) :
    B (X * P) Y = B X (P * Y) := by
  have h : X * P * (P * Y) = X * P * Y := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc X P P, hid]
  have h₁ := hz (X * P) (Y - P * Y) (by rw [Matrix.mul_sub, h, sub_self])
  have h₂ := hz (X - X * P) (P * Y) (by rw [Matrix.sub_mul, ← Matrix.mul_assoc, h, sub_self])
  simp only [map_sub, LinearMap.sub_apply, sub_eq_zero] at h₁ h₂
  exact h₁.trans h₂.symm

/-- Every zero-product preserving bilinear map on a full matrix algebra factors through its
product. Diagonal units and the idempotents `Eᵢᵢ + c Eᵢⱼ` span the algebra. -/
theorem zero_product_factor (B : Square m K →ₗ[K] Square m K →ₗ[K] V)
    (hz : ∀ A C, A * C = 0 → B A C = 0) (X Y : Square m K) :
    B X Y = B (X * Y) 1 := by
  have bal (A : Square m K) : B (X * A) 1 = B X A := by
    induction A using Matrix.induction_on' with
    | h_zero => simp
    | h_add P Q hP hQ => simp [Matrix.mul_add, hP, hQ]
    | h_std_basis i j c =>
      let D : Square m K := Matrix.single i i 1
      have hd : D * D = D := by simp [D]
      have diag := balance_idempotent B hz X D 1 hd
      rw [Matrix.mul_one] at diag
      by_cases hij : i = j
      · subst j
        have scl : Matrix.single i i c = c • D := by simp [D, Matrix.smul_single]
        simpa [scl, Matrix.mul_smul] using congrArg (fun v : V => c • v) diag
      · let E : Square m K := Matrix.single i j c
        have hid : (D + E) * (D + E) = D + E := by
          simp [D, E, Matrix.add_mul, Matrix.mul_add, Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm hij)]
        have both := balance_idempotent B hz X (D + E) 1 hid
        simp only [Matrix.mul_one, Matrix.mul_add, map_add, LinearMap.add_apply, diag,
          add_right_inj] at both
        exact both
  exact (bal Y).symm

end Whole.ZeroProductFidelity

namespace Whole.ZeroProductFidelity

open Matrix
open scoped Matrix.Norms.Elementwise

variable {K : Type*} [RCLike K] {m : ℕ}

/-- Subunit error relative to every exact product forces a bilinear evaluator to equal
matrix multiplication followed by a single invertible linear change of output. -/
theorem relative_bilinear_rigidity (B : Square m K →ₗ[K] Square m K →ₗ[K] Square m K)
    {ε : ℝ} (hε : ε < 1)
    (hrel : ∀ X Y, ‖B X Y - X * Y‖ ≤ ε * ‖X * Y‖) :
    ∃ e : Square m K ≃ₗ[K] Square m K, ∀ X Y, B X Y = e (X * Y) := by
  have hz (X Y : Square m K) (h : X * Y = 0) : B X Y = 0 := by
    have := hrel X Y
    simpa [h] using this
  let L := B.flip (1 : Square m K)
  have eq (X Y : Square m K) : B X Y = L (X * Y) := zero_product_factor B hz X Y
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro A hA
    have e := hrel A 1
    rw [eq, Matrix.mul_one, hA, zero_sub, norm_neg] at e
    by_contra hn
    have hp : 0 < ‖A‖ := norm_pos_iff.mpr hn
    nlinarith [mul_pos (sub_pos.mpr hε) hp]
  exact ⟨LinearEquiv.ofBijective L ⟨inj, (LinearMap.injective_iff_surjective).mp inj⟩, eq⟩


/-- A separated product scheme defines a bundled bilinear law. -/
def separatedLaw {ι : Type*} [Fintype ι] (u v : ι → Square m K →ₗ[K] K)
    (w : ι → Square m K) : Square m K →ₗ[K] Square m K →ₗ[K] Square m K :=
  ∑ i, (u i).smulRight ((v i).smulRight (w i))

theorem separatedLaw_apply {ι : Type*} [Fintype ι] (u v : ι → Square m K →ₗ[K] K)
    (w : ι → Square m K) (X Y : Square m K) :
    separatedLaw u v w X Y = ∑ i, (u i X * v i Y) • w i := by
  simp [separatedLaw, LinearMap.sum_apply, LinearMap.smulRight_apply, smul_smul]

/-- Any sum of `r` separated products uniformly accurate relative to the exact product
already has enough channels to realize exact matrix multiplication. -/
theorem separated_relative_rank {ι : Type} [Fintype ι]
    (u v : ι → Square m K →ₗ[K] K) (w : ι → Square m K) {ε : ℝ} (hε : ε < 1)
    (hrel : ∀ X Y, ‖(∑ i, (u i X * v i Y) • w i) - X * Y‖ ≤ ε * ‖X * Y‖) :
    separatedRank K m ≤ Fintype.card ι := by
  obtain ⟨e, he⟩ := relative_bilinear_rigidity (separatedLaw u v w) hε
    (fun X Y => by simpa [separatedLaw_apply] using hrel X Y)
  apply Nat.sInf_le
  refine ⟨ι, inferInstance, rfl, u, v, fun i => e.symm (w i), ?_⟩
  intro X Y
  have recovered := congrArg e.symm (he X Y)
  simpa [separatedLaw_apply, matMul] using recovered.symm

variable {S O : Type*} [AddCommGroup S] [Module K S] [AddCommGroup O] [Module K O]

/-- Subunit relative accuracy on the decoded mixed response enforces the same
rank floor. This version also applies when the true reduction uses polarization. -/
theorem polarized_relative_rank {r : ℕ}
    (E F : Square m K →ₗ[K] S) (D : O →ₗ[K] Square m K)
    (A : S → O) (hr : ProductForm K A (Fin r))
    {ε : ℝ} (hε : ε < 1)
    (hrel : ∀ X Y, ‖D (A (E X + F Y) - A (E X) - A (F Y)) - X * Y‖ ≤ ε * ‖X * Y‖) :
    separatedRank K m ≤ 2 * r := by
  obtain ⟨p, q, w, form⟩ := hr
  let T := fun X Y => D (A (E X + F Y) - A (E X) - A (F Y))
  obtain ⟨u, v, out, sep⟩ := side_polar_product_count p q w A form E F D T (fun _ _ => rfl)
  have le := separated_relative_rank u v out hε (fun X Y => by rw [← sep]; exact hrel X Y)
  simpa [two_mul] using le

/-- A homogeneous quadratic state surrogate whose decoded output attains relative error
below one on all encoded pairs costs at least half the exact matrix multiplication rank. -/
theorem quadratic_relative_rank {r : ℕ}
    (E F : Square m K →ₗ[K] S) (D : O →ₗ[K] Square m K)
    (A : S → O) (hr : ProductForm K A (Fin r))
    {ε : ℝ} (hε : ε < 1)
    (hrel : ∀ X Y, ‖D (A (E X + F Y)) - X * Y‖ ≤ ε * ‖X * Y‖) :
    separatedRank K m ≤ 2 * r := by
  have leftNull (X : Square m K) : D (A (E X)) = 0 := by simpa using hrel X 0
  have rightNull (Y : Square m K) : D (A (F Y)) = 0 := by simpa using hrel 0 Y
  apply polarized_relative_rank E F D A hr hε
  intro X Y
  simpa [leftNull, rightNull] using hrel X Y

/-- The one-call encoders of the fluid reduction transfer the relative lower bound to
the observed Euler–Zeitlin field. The uniform error is relative to the observed field. -/
theorem hardness_relative_rank {N : ℕ} (Δ inv : Square N K →ₗ[K] Square N K)
    (H : Hardness K Δ inv m) :
    ∃ (E F : Square m K →ₗ[K] Square N K) (D : Square N K →ₗ[K] Square m K),
      (∀ X Y, D (zeitlinField K Δ inv (E X + F Y)) = X * Y) ∧
      ∀ (r : ℕ) (A : Square N K → Square N K), ProductForm K A (Fin r) →
        ∀ ε : ℝ, ε < 1 →
          (∀ X Y, let W := E X + F Y
                  let B := D (zeitlinField K Δ inv W)
                  ‖D (A W) - B‖ ≤ ε * ‖B‖) → separatedRank K m ≤ 2 * r := by
  obtain ⟨⟨E, F, D, h, _⟩, _⟩ := H
  refine ⟨E, F, D, h, ?_⟩
  intro r A hA ε hε hrel
  exact quadratic_relative_rank E F D A hA hε (fun X Y => by simpa [h] using hrel X Y)

end Whole.ZeroProductFidelity
