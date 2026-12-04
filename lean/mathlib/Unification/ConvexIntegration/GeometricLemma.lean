import Mathlib

/-!
# Convex integration, CI3: the geometric lemma

Blueprint item **CI3** of `turbulence-ninefourths/docs/CONVEX_INTEGRATION_BLUEPRINT.md`.

**Bridge.** De Lellis, C. and Székelyhidi, L. Jr. (2013), *Dissipative continuous Euler flows*,
Invent. Math. 193, 377–407, doi 10.1007/s00222-012-0429-9, Lemma 3.3 (the "geometric lemma"), as
cited by the blueprint. The same step opens the iteration in Isett, arXiv:1608.08301, and in
Buckmaster, De Lellis, Székelyhidi and Vicol, arXiv:1701.08678; Bruè and De Lellis,
arXiv:2207.06301 use it for forced Navier–Stokes.

**What is proved.** On the symmetric real `3×3` matrices there are six integer directions
`k_j = dir j` and explicit functions `γ_j = gamma j` such that every symmetric `R` in an open
neighbourhood `nbhd` of the identity (it contains every `R` with all entries within `1/16` of
the identity) satisfies `R = ∑ j, γ_j (R) ^ 2 • (Id − k_j ⊗ k_j / |k_j|²)` with `γ_j (R) ≥ 0`:

* `pinv k` is `Id − k ⊗ k / |k|²`: for `k ≠ 0` a symmetric idempotent of trace `card − 1`,
  positive semidefinite, with kernel `ℝ k` (any finite dimension).
* `coord j R` are the linear coordinates of a symmetric `R` in the basis of projectors
  (`sum_coord_smul_pinv`), and they are unique (`coord_eq_of_eq_sum_smul_pinv`, hence the six
  projectors are independent: `smul_pinv_eq_zero_iff`). They equal `1/4` at the identity.
* `gamma j R = √(coord j R)`: `geometric_lemma_of_nonneg`, `geometric_lemma`, `gamma_nonneg`,
  `continuous_gamma`, `contDiffOn_gamma` (smooth on `nbhd`).

The coordinates are explicit, so the proof is finite-dimensional linear algebra checked
entrywise. No named inputs.
-/

noncomputable section

open Matrix Topology
open scoped Matrix.Norms.Elementwise ContDiff

namespace Unification.ConvexIntegration.GeometricLemma

/-! ### The projectors `Id − k ⊗ k / |k|²` -/

section Pinv

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a vector `k`, `pinv k = Id − k ⊗ k / |k|²`, entrywise
`pinv k a b = δ_ab − k_a k_b / ∑ i, k i ^ 2`. For `k ≠ 0` it is the orthogonal projector onto
`k^⊥` (`pinv_symm`, `pinv_idem`, `pinv_mulVec_self`, `pinv_pos_semidef`) and has trace
`card ι − 1` (`trace_pinv`). -/
def pinv (k : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun a b => (if a = b then 1 else 0) - k a * k b / (∑ i, k i ^ 2)

@[simp] lemma pinv_apply (k : ι → ℝ) (a b : ι) :
    pinv k a b = (if a = b then 1 else 0) - k a * k b / (∑ i, k i ^ 2) := rfl

omit [DecidableEq ι] in
lemma sq_sum_ne_zero {k : ι → ℝ} (hk : k ≠ 0) : ∑ i, k i ^ 2 ≠ 0 := by
  obtain ⟨a, ha⟩ : ∃ a, k a ≠ 0 := by
    by_contra h
    apply hk
    funext a
    by_contra ha
    exact h ⟨a, ha⟩
  intro h
  have hz : k a ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (k i))).1 h a (Finset.mem_univ a)
  exact ha (by nlinarith [hz])

/-- Row `a` of `pinv k` paired with `w`: `w_a − (k · w) k_a / |k|²`. -/
lemma pinv_dot (k : ι → ℝ) (w : ι → ℝ) (a : ι) :
    (∑ b, pinv k a b * w b) = w a - (∑ b, k b * w b) * k a / (∑ i, k i ^ 2) := by
  have hterm : ∀ b : ι, pinv k a b * w b
      = (if b = a then w b else 0) - (k b * w b) * (k a / (∑ i, k i ^ 2)) := by
    intro b
    rw [pinv_apply]
    split
    · next hb => simp [hb]; ring
    · next hb => simp [Ne.symm hb]; ring
  rw [Finset.sum_congr rfl (fun b _ => hterm b), Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Finset.sum_mul, mul_div_assoc]

lemma pinv_mulVec_apply (k : ι → ℝ) (v : ι → ℝ) (a : ι) :
    (pinv k *ᵥ v) a = v a - (∑ b, k b * v b) * k a / (∑ i, k i ^ 2) := by
  simp only [Matrix.mulVec, dotProduct]
  exact pinv_dot k v a

lemma pinv_mul_apply (k : ι → ℝ) (M : Matrix ι ι ℝ) (a c : ι) :
    (pinv k * M) a c = M a c - (∑ b, k b * M b c) * k a / (∑ i, k i ^ 2) := by
  simp only [Matrix.mul_apply]
  exact pinv_dot k (fun b => M b c) a

lemma pinv_symm (k : ι → ℝ) : (pinv k).IsSymm :=
  Matrix.IsSymm.ext fun a b => by simp only [pinv_apply, eq_comm, mul_comm]

/-- `ℝ k` is in the kernel. -/
lemma pinv_mulVec_self (k : ι → ℝ) (hk : k ≠ 0) : pinv k *ᵥ k = 0 := by
  have hκ := sq_sum_ne_zero hk
  have h2 : ∑ b, k b * k b = ∑ i, k i ^ 2 :=
    Finset.sum_congr rfl fun b _ => (pow_two (k b)).symm
  funext a
  have hdiv : (∑ i, k i ^ 2) * k a / (∑ i, k i ^ 2) = k a := (div_eq_iff hκ).2 (by ring)
  rw [pinv_mulVec_apply, h2, hdiv, sub_self, Pi.zero_apply]

/-- `pinv k` is an idempotent. -/
lemma pinv_idem (k : ι → ℝ) (hk : k ≠ 0) : pinv k * pinv k = pinv k := by
  have h0 : pinv k *ᵥ k = 0 := pinv_mulVec_self k hk
  apply Matrix.ext
  intro a c
  have hker : (∑ b, k b * pinv k b c) = 0 := by
    have h1 : (∑ b, pinv k c b * k b) = 0 := by
      simpa [Matrix.mulVec, dotProduct] using congrFun h0 c
    rw [Finset.sum_congr rfl (fun b _ => show pinv k c b * k b = k b * pinv k b c from by
      rw [(pinv_symm k).apply b c]; ring)] at h1
    exact h1
  rw [pinv_mul_apply, hker, zero_mul, zero_div, sub_zero]

/-- The quadratic form of `pinv k`: `|v|² − (k · v)² / |k|²`. -/
lemma pinv_quadraticForm (k : ι → ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (pinv k *ᵥ v)
      = (∑ i, v i ^ 2) - (∑ i, k i * v i) ^ 2 / (∑ i, k i ^ 2) := by
  simp only [dotProduct]
  simp_rw [pinv_mulVec_apply]
  rw [Finset.sum_congr rfl (fun a _ => show v a * (v a - (∑ b, k b * v b) * k a / (∑ i, k i ^ 2)) =
      v a ^ 2 - (k a * v a) * (∑ b, k b * v b) / (∑ i, k i ^ 2) by ring),
    Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, pow_two (∑ b, k b * v b)]

/-- `pinv k` is positive semidefinite. -/
lemma pinv_pos_semidef (k : ι → ℝ) (hk : k ≠ 0) (v : ι → ℝ) : 0 ≤ v ⬝ᵥ (pinv k *ᵥ v) := by
  have hκ0 := sq_sum_ne_zero hk
  have hκ : 0 < ∑ i, k i ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm hκ0)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ k v
  rw [pinv_quadraticForm]
  have h2 : (∑ i, k i * v i) ^ 2 / (∑ i, k i ^ 2) ≤ ∑ i, v i ^ 2 :=
    (div_le_iff₀ hκ).2 (by nlinarith [h])
  linarith

lemma trace_pinv (k : ι → ℝ) (hk : k ≠ 0) : Matrix.trace (pinv k) = Fintype.card ι - 1 := by
  have hκ0 := sq_sum_ne_zero hk
  have hone : (∑ _i : ι, (1 : ℝ)) = Fintype.card ι := by simp
  simp only [Matrix.trace, Matrix.diag_apply, pinv_apply, ite_true]
  rw [Finset.sum_sub_distrib, hone, ← Finset.sum_div,
    Finset.sum_congr rfl (fun i _ => (pow_two (k i)).symm), div_self hκ0]

end Pinv

/-! ### Six integer directions whose projectors span the symmetric `3×3` matrices -/

/-- The six integer directions
`(1,1,0), (1,0,1), (0,1,1), (1,-1,0), (1,0,-1), (0,1,-1)`. -/
def dir : Fin 6 → Fin 3 → ℤ :=
  ![![1, 1, 0], ![1, 0, 1], ![0, 1, 1], ![1, -1, 0], ![1, 0, -1], ![0, 1, -1]]

/-- The same directions read as real vectors. -/
def dirR (j : Fin 6) : Fin 3 → ℝ := fun i => (dir j i : ℝ)

lemma dirR_apply (j : Fin 6) (i : Fin 3) : dirR j i = (dir j i : ℝ) := rfl

lemma dirR_ne_zero (j : Fin 6) : dirR j ≠ 0 := by
  intro h
  have hne : dirR j 0 ≠ 0 ∨ dirR j 1 ≠ 0 := by
    fin_cases j <;> norm_num [dirR_apply, dir]
  rcases hne with h0 | h1
  · exact h0 (congrFun h 0)
  · exact h1 (congrFun h 1)

@[simp] lemma sum_sq_dirR (j : Fin 6) : ∑ i, dirR j i ^ 2 = 2 := by
  fin_cases j <;> norm_num [dirR_apply, dir, Fin.sum_univ_three]

/-- Entrywise form of the six projectors. -/
lemma pinv_dirR_apply (j : Fin 6) (a b : Fin 3) :
    pinv (dirR j) a b = (if a = b then 1 else 0) - (dir j a : ℝ) * (dir j b) / 2 := by
  rw [pinv_apply, sum_sq_dirR]
  simp only [dirR_apply]

/-- The six projectors of the directions. -/
lemma dirR_pinv_symm (j : Fin 6) : (pinv (dirR j)).IsSymm := pinv_symm _

lemma dirR_pinv_idem (j : Fin 6) : pinv (dirR j) * pinv (dirR j) = pinv (dirR j) :=
  pinv_idem _ (dirR_ne_zero j)

lemma dirR_pinv_trace (j : Fin 6) : Matrix.trace (pinv (dirR j)) = 2 := by
  rw [trace_pinv _ (dirR_ne_zero j)]
  norm_num

lemma dirR_pinv_pos_semidef (j : Fin 6) (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ (pinv (dirR j) *ᵥ v) :=
  pinv_pos_semidef _ (dirR_ne_zero j) v

/-! ### Linear coordinates in the basis of projectors -/

/-- The linear coordinate functions. For a symmetric `R`,
`R = ∑ j, coord j R • pinv (dirR j)` (`sum_coord_smul_pinv`) and the coordinates are unique.
The pair `(0, 3)` carries the `(0,1)` off-diagonal, `(1, 4)` the `(0,2)` one and `(2, 5)` the
`(1,2)` one; the sums `coord 0 R + coord 3 R` etc. solve the diagonal system. -/
def coord (j : Fin 6) : Matrix (Fin 3) (Fin 3) ℝ → ℝ :=
  ![fun R => (3 * R 2 2 - R 0 0 - R 1 1) / 4 - R 0 1,
    fun R => (3 * R 1 1 - R 0 0 - R 2 2) / 4 - R 0 2,
    fun R => (3 * R 0 0 - R 1 1 - R 2 2) / 4 - R 1 2,
    fun R => (3 * R 2 2 - R 0 0 - R 1 1) / 4 + R 0 1,
    fun R => (3 * R 1 1 - R 0 0 - R 2 2) / 4 + R 0 2,
    fun R => (3 * R 0 0 - R 1 1 - R 2 2) / 4 + R 1 2] j

@[simp] lemma coord_one (j : Fin 6) : coord j 1 = 1 / 4 := by
  fin_cases j <;> norm_num [coord]

@[simp] lemma coord_zero (j : Fin 6) : coord j 0 = 0 := by
  fin_cases j <;> norm_num [coord]

lemma coord_add (j : Fin 6) (R S : Matrix (Fin 3) (Fin 3) ℝ) :
    coord j (R + S) = coord j R + coord j S := by
  fin_cases j <;> norm_num [coord, Matrix.add_apply] <;> ring

lemma coord_smul (j : Fin 6) (c : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) :
    coord j (c • R) = c * coord j R := by
  fin_cases j <;> norm_num [coord, Matrix.smul_apply] <;> ring

/-- Entrywise form of a linear combination of the six projectors. -/
lemma sum_smul_pinv_apply (c : Fin 6 → ℝ) (a b : Fin 3) :
    (∑ j, c j • pinv (dirR j)) a b
      = ∑ j, c j * ((if a = b then 1 else 0) - (dir j a : ℝ) * (dir j b) / 2) := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pinv_apply, sum_sq_dirR]
  simp only [dirR_apply]

/-- Linear combinations of the six projectors are symmetric matrices. -/
lemma sum_smul_pinv_apply_comm (c : Fin 6 → ℝ) (a b : Fin 3) :
    (∑ j, c j • pinv (dirR j)) a b = (∑ j, c j • pinv (dirR j)) b a := by
  rw [Matrix.sum_apply, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      (pinv_symm (dirR j)).apply a b]

/-- **Decomposition of a symmetric matrix.** Every symmetric real `3×3` matrix is the linear
combination `∑ j, coord j R • (Id − k_j ⊗ k_j / |k_j|²)`. -/
theorem sum_coord_smul_pinv (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R.IsSymm) :
    ∑ j, coord j R • pinv (dirR j) = R := by
  have upper : ∀ a b : Fin 3, a ≤ b →
      (∑ j, coord j R • pinv (dirR j)) a b = R a b := by
    intro a b hab
    rw [sum_smul_pinv_apply]
    fin_cases a <;> fin_cases b <;> first
      | exact absurd hab (by decide)
      | (norm_num [coord, dir, Fin.sum_univ_six]; ring)
  apply Matrix.ext
  intro a b
  by_cases hab : a ≤ b
  · exact upper a b hab
  · rw [sum_smul_pinv_apply_comm (fun j => coord j R) a b, ← hR.apply a b]
    exact upper b a (not_le.1 hab).le

/-- **Uniqueness of the coordinates.** If `R = ∑ j, c j • pinv (dirR j)` with `R` symmetric,
then `c j` is the linear coordinate `coord j R`. -/
theorem coord_eq_of_eq_sum_smul_pinv (R : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 6 → ℝ)
    (h : R = ∑ j, c j • pinv (dirR j)) (j : Fin 6) : c j = coord j R := by
  have e : ∀ a b : Fin 3,
      R a b = ∑ j', c j' * ((if a = b then 1 else 0) - (dir j' a : ℝ) * (dir j' b) / 2) := by
    intro a b
    rw [h, sum_smul_pinv_apply]
  have e00 := e 0 0
  have e11 := e 1 1
  have e22 := e 2 2
  have e01 := e 0 1
  have e02 := e 0 2
  have e12 := e 1 2
  norm_num [dir, Fin.sum_univ_six] at e00 e11 e22 e01 e02 e12
  fin_cases j <;> (norm_num [coord]; linarith)

/-- **The six projectors are linearly independent.** -/
theorem smul_pinv_eq_zero_iff {c : Fin 6 → ℝ} (h : ∑ j, c j • pinv (dirR j) = 0) : c = 0 := by
  funext j
  have hsymm : (0 : Matrix (Fin 3) (Fin 3) ℝ).IsSymm := Matrix.IsSymm.ext fun _ _ => rfl
  exact (coord_eq_of_eq_sum_smul_pinv (0 : Matrix (Fin 3) (Fin 3) ℝ) c h.symm j).trans
    (coord_zero j)

/-! ### The neighbourhood of the identity and the weights `γ_j` -/

/-- The neighbourhood `N`: matrices (symmetric or not) whose six coordinates are all positive.
It is open, contains the identity and every matrix whose entries are within `1/16` of the
identity. -/
def nbhd : Set (Matrix (Fin 3) (Fin 3) ℝ) := {R | ∀ j, 0 < coord j R}

lemma mem_nbhd {R : Matrix (Fin 3) (Fin 3) ℝ} : R ∈ nbhd ↔ ∀ j, 0 < coord j R := Iff.rfl

lemma one_mem_nbhd : (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ nbhd := fun j => by
  rw [coord_one]
  positivity

lemma continuous_coord (j : Fin 6) : Continuous (coord j) := by
  fin_cases j <;> norm_num [coord] <;> fun_prop

lemma isOpen_nbhd : IsOpen nbhd := by
  have hset : nbhd = ⋂ j : Fin 6, (coord j) ⁻¹' (Set.Ioi (0 : ℝ)) := by
    ext R
    simp [nbhd]
  rw [isOpen_iff_forall_mem_open]
  intro R hR
  refine ⟨nbhd, fun x hx => hx, ?_, hR⟩
  rw [hset]
  exact isOpen_iInter_of_finite fun j => (continuous_coord j).isOpen_preimage _ isOpen_Ioi

lemma nbhd_mem_nhds : nbhd ∈ 𝓝 (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
  isOpen_nbhd.mem_nhds one_mem_nbhd

/-- An explicit neighbourhood inside `N`: the entrywise ball of radius `1/16` about the
identity. -/
lemma mem_nbhd_of_entrywise_lt {R : Matrix (Fin 3) (Fin 3) ℝ}
    (h : ∀ a b, |R a b - if a = b then (1 : ℝ) else 0| < 1 / 16) : R ∈ nbhd := by
  have e00 : |R 0 0 - 1| < 1 / 16 := by simpa using h 0 0
  have e11 : |R 1 1 - 1| < 1 / 16 := by simpa using h 1 1
  have e22 : |R 2 2 - 1| < 1 / 16 := by simpa using h 2 2
  have e01 : |R 0 1| < 1 / 16 := by simpa using h 0 1
  have e02 : |R 0 2| < 1 / 16 := by simpa using h 0 2
  have e12 : |R 1 2| < 1 / 16 := by simpa using h 1 2
  rw [abs_lt] at e00 e11 e22 e01 e02 e12
  rw [mem_nbhd]
  intro j
  fin_cases j <;> norm_num [coord] <;> linarith

/-- `γ_j (R) = √(coord j R)`. -/
def gamma (j : Fin 6) (R : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := √(coord j R)

lemma gamma_apply (j : Fin 6) (R : Matrix (Fin 3) (Fin 3) ℝ) : gamma j R = √(coord j R) := rfl

lemma sq_gamma {R : Matrix (Fin 3) (Fin 3) ℝ} {j : Fin 6} (h : 0 ≤ coord j R) :
    gamma j R ^ 2 = coord j R := by
  rw [gamma_apply, Real.sq_sqrt h]

lemma gamma_nonneg (j : Fin 6) (R : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ gamma j R :=
  Real.sqrt_nonneg _

lemma continuous_gamma (j : Fin 6) : Continuous (gamma j) := (continuous_coord j).sqrt

/-- **The geometric lemma.** Every symmetric `R` whose six coordinates are nonnegative is
`∑ j, γ_j (R) ^ 2 • (Id − k_j ⊗ k_j / |k_j|²)` with `γ_j (R) ≥ 0`. -/
theorem geometric_lemma_of_nonneg {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R.IsSymm)
    (h : ∀ j, 0 ≤ coord j R) : R = ∑ j, gamma j R ^ 2 • pinv (dirR j) := by
  conv_lhs => rw [← sum_coord_smul_pinv R hR]
  exact Finset.sum_congr rfl fun j _ => by rw [sq_gamma (h j)]

/-- **The geometric lemma on `N`.** -/
theorem geometric_lemma {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R.IsSymm) (hRn : R ∈ nbhd) :
    R = ∑ j, gamma j R ^ 2 • pinv (dirR j) :=
  geometric_lemma_of_nonneg hR fun j => (hRn j).le

/-- Entry evaluation is smooth. -/
lemma contDiff_entry (a b : Fin 3) :
    ContDiff ℝ ∞ (fun R : Matrix (Fin 3) (Fin 3) ℝ => R a b) :=
  contDiff_apply_apply (𝕜 := ℝ) (E := ℝ) a b

/-- The coordinates are smooth (they are linear). -/
lemma contDiff_coord (j : Fin 6) : ContDiff ℝ ∞ (coord j) := by
  have E := contDiff_entry
  have main : ∀ a b c : Fin 3, ContDiff ℝ ∞ (fun R : Matrix (Fin 3) (Fin 3) ℝ =>
      (R a a * 3 - R b b - R c c) * (4⁻¹ : ℝ)) := fun a b c =>
    ContDiff.mul ((((E a a).mul (contDiff_const (c := (3 : ℝ)))).sub (E b b)).sub (E c c))
      (contDiff_const (c := (4⁻¹ : ℝ)))
  fin_cases j <;> norm_num [coord]
  · convert (main 2 0 1).sub (E 0 1) using 1 <;> funext R <;> ring
  · convert (main 1 0 2).sub (E 0 2) using 1 <;> funext R <;> ring
  · convert (main 0 1 2).sub (E 1 2) using 1 <;> funext R <;> ring
  · convert (main 2 0 1).add (E 0 1) using 1 <;> funext R <;> ring
  · convert (main 1 0 2).add (E 0 2) using 1 <;> funext R <;> ring
  · convert (main 0 1 2).add (E 1 2) using 1 <;> funext R <;> ring

/-- The weights are smooth on `N`. -/
theorem contDiffOn_gamma (j : Fin 6) : ContDiffOn ℝ ∞ (gamma j) nbhd :=
  ((contDiff_coord j).contDiffOn.sqrt fun _R hR => ne_of_gt (hR j))

#print axioms sum_coord_smul_pinv
#print axioms coord_eq_of_eq_sum_smul_pinv
#print axioms smul_pinv_eq_zero_iff
#print axioms geometric_lemma_of_nonneg
#print axioms geometric_lemma
#print axioms contDiffOn_gamma
#print axioms continuous_gamma
#print axioms mem_nbhd_of_entrywise_lt
#print axioms nbhd_mem_nhds
#print axioms isOpen_nbhd
#print axioms contDiff_coord
#print axioms pinv_idem
#print axioms pinv_pos_semidef
#print axioms pinv_mulVec_self
#print axioms trace_pinv

end Unification.ConvexIntegration.GeometricLemma
