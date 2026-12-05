import Unification.Physlib.Channels
import Unification.Physlib.Bridges
import Unification.PageCurve

/-!
# Choi–Jamiołkowski Positivity, Finite Kraus Channels, and the Kronecker Commutant

This module closes two formal channel and subsystem-locality gaps on our `Unification.Physlib`
and `Unification.PageCurve` types:

1. **Choi–Jamiołkowski Matrix & Finite Kraus Representation (`choiMatrix`, `HasKrausRep`,
   `isCompletelyPositive_iff_choi_posSemidef`, `isCompletelyPositive_iff_exists_kraus`,
   `hasKrausRep_iff_choi_posSemidef_and_rank_le`, `isTracePreserving_iff_kraus_sum_one`):**
   Replaces the infinite-ancilla quantification in `MatrixMap.IsCompletelyPositive` with
   positivity of a single finite matrix `choiMatrix M`, proves exact Kraus length minimality at
   `r = (choiMatrix M).rank` (hence `r ≤ |A × B|`), proves trace preservation is equivalent to
   `∑ i, (K i)ᴴ * K i = 1`, and verifies the identity channel (rank 1) and qubit dephasing
   channel (rank 2).
2. **Kronecker Commutant & Invisible Interior Unitaries
   (`eq_one_kronecker_of_commute_kronecker_right`, `unitary_conj_kronecker_one_iff`,
   `partialTraceRight_unitary_conj_eq_iff`, `density_partialTraceRight_unitary_conj_eq_iff`):**
   Proves that a bipartite operator on `A × B` (`[Nonempty A]`) commutes with `X ⊗ₖ 1_B` for
   every `X : Matrix A A ℂ` if and only if it has the form `1_A ⊗ₖ V` for a unique `V`, and
   connects this directly to `PageCurve.partialTraceRight`: a bipartite unitary leaves all
   subsystem-`A` marginals invariant iff it acts purely on interior `B` as `1_A ⊗ₖ V` for a
   unique unitary `V`.

Provenance notes:
* Mirrors results 1–6 of Hayata–Yamasaki `ComparatorChallenges/Paper1.lean` (commit `a1256b75`,
  Apache-2.0) on our finite `MatrixMap` / `CPTPMap` API.
* Mirrors Anthropic FLT `Thm_Matrix_existsUnique_eq_one_kroneckerMap_of_forall_commute_kroneckerMap_one`
  (commit `6e837e75`, Apache-2.0) with a direct matrix-unit proof and `PageCurve` bridge.
-/

namespace Unification.Physlib

open Matrix
open scoped ComplexOrder MatrixOrder BigOperators Kronecker

noncomputable section

/-! ## 1. Choi–Jamiołkowski Matrix and Finite Kraus Representation -/

section ChoiKraus

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- The Choi–Jamiołkowski matrix of `M : MatrixMap A B ℂ` (Choi 1975; Jamiołkowski 1972):
its `(a₁, b₁), (a₂, b₂)` entry is `M (Matrix.single a₁ a₂ 1) b₁ b₂`. -/
def choiMatrix (M : MatrixMap A B ℂ) : Matrix (A × B) (A × B) ℂ :=
  Matrix.of fun p₁ p₂ => M (Matrix.single p₁.1 p₂.1 1) p₁.2 p₂.2

omit [Fintype A] [Fintype B] [DecidableEq B] in
@[simp] theorem choiMatrix_apply (M : MatrixMap A B ℂ) (a₁ a₂ : A) (b₁ b₂ : B) :
    choiMatrix M (a₁, b₁) (a₂, b₂) = M (Matrix.single a₁ a₂ 1) b₁ b₂ := rfl

omit [Fintype B] [DecidableEq B] in
/-- The Choi–Jamiołkowski map is injective: `choiMatrix M` uniquely determines `M` on all inputs. -/
theorem choiMatrix_injective : Function.Injective (choiMatrix (A := A) (B := B)) := by
  intro M₁ M₂ h
  ext X b₁ b₂
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  conv_rhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
  have hentry := congrArg (fun C : Matrix (A × B) (A × B) ℂ => C (a₁, b₁) (a₂, b₂)) h
  simp only [choiMatrix_apply] at hentry
  rw [← mul_one (X a₁ a₂), ← smul_eq_mul, ← Matrix.smul_single,
    LinearMap.map_smul, LinearMap.map_smul]
  simp [hentry]

/-- `M : MatrixMap A B ℂ` admits a finite Kraus representation of length `r` if
`M X = ∑ i : Fin r, K i * X * (K i)ᴴ` for some `K : Fin r → Matrix B A ℂ` (Kraus 1971). -/
def HasKrausRep (M : MatrixMap A B ℂ) (r : ℕ) : Prop :=
  ∃ K : Fin r → Matrix B A ℂ, ∀ X : Matrix A A ℂ, M X = ∑ i : Fin r, K i * X * (K i)ᴴ

omit [Fintype B] [DecidableEq A] [DecidableEq B] in
/-- Padding a Kraus tuple with zero matrices increases its length bound monotonically. -/
theorem hasKrausRep_mono {M : MatrixMap A B ℂ} {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) (hM : HasKrausRep M r₁) :
    HasKrausRep M r₂ := by
  rcases hM with ⟨K, hK⟩
  let K' : Fin r₂ → Matrix B A ℂ := fun i =>
    if hi : i.val < r₁ then K ⟨i.val, hi⟩ else 0
  refine ⟨K', fun X => ?_⟩
  rw [hK X]
  have hpad : (∑ i : Fin r₂, K' i * X * (K' i)ᴴ) =
      ∑ i ∈ Finset.univ.image (Fin.castLE hr), K' i * X * (K' i)ᴴ := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    have hnot : ¬ i.val < r₁ := by
      intro hlt
      exact hi (Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [K', hnot]
  rw [hpad, Finset.sum_image (fun x _ y _ hxy => Fin.castLE_injective hr hxy)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [K', j.isLt]

omit [DecidableEq B] in
/-- Every map with a finite Kraus representation is completely positive, by summing
`MatrixMap.conj_isCompletelyPositive`. -/
theorem hasKrausRep_isCompletelyPositive {M : MatrixMap A B ℂ} {r : ℕ}
    (hK : HasKrausRep M r) : M.IsCompletelyPositive := by
  rcases hK with ⟨K, hM⟩
  intro n m hm
  have hkron : (MatrixMap.kron M (LinearMap.id : MatrixMap (Fin n) (Fin n) ℂ)) m =
      ∑ i : Fin r,
        (MatrixMap.kron (MatrixMap.conj (K i)) (LinearMap.id : MatrixMap (Fin n) (Fin n) ℂ)) m := by
    ext ⟨b₁, d₁⟩ ⟨b₂, d₂⟩
    rw [MatrixMap.kron_def, Matrix.sum_apply]
    simp only [LinearMap.id_apply]
    have hlhs :
        (∑ a₁ : A, ∑ a₂ : A, ∑ c₁ : Fin n, ∑ c₂ : Fin n,
          M (Matrix.single a₁ a₂ (1 : ℂ)) b₁ b₂ *
            (Matrix.single c₁ c₂ (1 : ℂ)) d₁ d₂ * m (a₁, c₁) (a₂, c₂)) =
        ∑ a₁ : A, ∑ a₂ : A, ∑ c₁ : Fin n, ∑ c₂ : Fin n, ∑ i : Fin r,
          (K i * Matrix.single a₁ a₂ (1 : ℂ) * (K i)ᴴ) b₁ b₂ *
            (Matrix.single c₁ c₂ (1 : ℂ)) d₁ d₂ * m (a₁, c₁) (a₂, c₂) := by
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ =>
        Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => ?_
      rw [hM (Matrix.single a₁ a₂ (1 : ℂ)), Matrix.sum_apply, Finset.sum_mul, Finset.sum_mul]
    rw [hlhs]
    calc
      (∑ a₁ : A, ∑ a₂ : A, ∑ c₁ : Fin n, ∑ c₂ : Fin n, ∑ i : Fin r,
          (K i * Matrix.single a₁ a₂ (1 : ℂ) * (K i)ᴴ) b₁ b₂ *
            (Matrix.single c₁ c₂ (1 : ℂ)) d₁ d₂ * m (a₁, c₁) (a₂, c₂))
        = ∑ a₁ : A, ∑ a₂ : A, ∑ c₁ : Fin n, ∑ i : Fin r, ∑ c₂ : Fin n,
            (K i * Matrix.single a₁ a₂ (1 : ℂ) * (K i)ᴴ) b₁ b₂ *
              (Matrix.single c₁ c₂ (1 : ℂ)) d₁ d₂ * m (a₁, c₁) (a₂, c₂) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a₁ : A, ∑ a₂ : A, ∑ i : Fin r, ∑ c₁ : Fin n, ∑ c₂ : Fin n,
            (K i * Matrix.single a₁ a₂ (1 : ℂ) * (K i)ᴴ) b₁ b₂ *
              (Matrix.single c₁ c₂ (1 : ℂ)) d₁ d₂ * m (a₁, c₁) (a₂, c₂) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a₁ : A, ∑ i : Fin r, ∑ a₂ : A, ∑ c₁ : Fin n, ∑ c₂ : Fin n,
            (K i * Matrix.single a₁ a₂ (1 : ℂ) * (K i)ᴴ) b₁ b₂ *
              (Matrix.single c₁ c₂ (1 : ℂ)) d₁ d₂ * m (a₁, c₁) (a₂, c₂) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin r, ∑ a₁ : A, ∑ a₂ : A, ∑ c₁ : Fin n, ∑ c₂ : Fin n,
            (K i * Matrix.single a₁ a₂ (1 : ℂ) * (K i)ᴴ) b₁ b₂ *
              (Matrix.single c₁ c₂ (1 : ℂ)) d₁ d₂ * m (a₁, c₁) (a₂, c₂) :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [MatrixMap.kron_def]
          rfl
  rw [hkron]
  exact posSemidef_sum Finset.univ fun i _ => MatrixMap.conj_isCompletelyPositive (K i) n hm

omit [DecidableEq B] in
/-- Every completely positive map has a positive semidefinite Choi–Jamiołkowski matrix, obtained
by evaluating `kron M id` on the unnormalized maximally entangled projection. -/
theorem choiMatrix_posSemidef_of_isCompletelyPositive {M : MatrixMap A B ℂ}
    (hcp : M.IsCompletelyPositive) : (choiMatrix M).PosSemidef := by
  let n : ℕ := Fintype.card A
  let e : A ≃ Fin n := Fintype.equivFin A
  let v : A × Fin n → ℂ := fun p => if e p.1 = p.2 then 1 else 0
  let Ω : Matrix (A × Fin n) (A × Fin n) ℂ := vecMulVec v (star v)
  have hΩ : Ω.PosSemidef := posSemidef_vecMulVec_self_star v
  have hKΩ : ((MatrixMap.kron M (LinearMap.id : MatrixMap (Fin n) (Fin n) ℂ)) Ω).PosSemidef :=
    hcp n hΩ
  let f : A × B → B × Fin n := fun p => (p.2, e p.1)
  have hsub : choiMatrix M =
      ((MatrixMap.kron M (LinearMap.id : MatrixMap (Fin n) (Fin n) ℂ)) Ω).submatrix f f := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [choiMatrix_apply, Matrix.submatrix_apply, f]
    rw [MatrixMap.kron_def]
    simp only [LinearMap.id_apply]
    rw [Finset.sum_eq_single a₁]
    · rw [Finset.sum_eq_single a₂]
      · rw [Finset.sum_eq_single (e a₁)]
        · rw [Finset.sum_eq_single (e a₂)]
          · simp [Ω, vecMulVec_apply, v]
          · intro c₂ _ hc₂
            simp [hc₂]
          · intro ha
            exact (ha (Finset.mem_univ _)).elim
        · intro c₁ _ hc₁
          refine Finset.sum_eq_zero fun c₂ _ => ?_
          simp [hc₁]
        · intro ha
          exact (ha (Finset.mem_univ _)).elim
      · intro x₂ _ hx₂
        refine Finset.sum_eq_zero fun c₁ _ => Finset.sum_eq_zero fun c₂ _ => ?_
        by_cases hc : c₁ = e a₁ ∧ c₂ = e a₂
        · rcases hc with ⟨rfl, rfl⟩
          have hne : e x₂ ≠ e a₂ := e.injective.ne hx₂
          simp [Ω, vecMulVec_apply, v, hne]
        · simp [hc]
      · intro ha
        exact (ha (Finset.mem_univ _)).elim
    · intro x₁ _ hx₁
      refine Finset.sum_eq_zero fun x₂ _ =>
        Finset.sum_eq_zero fun c₁ _ => Finset.sum_eq_zero fun c₂ _ => ?_
      by_cases hc : c₁ = e a₁ ∧ c₂ = e a₂
      · rcases hc with ⟨rfl, rfl⟩
        have hne : e x₁ ≠ e a₁ := e.injective.ne hx₁
        simp [Ω, vecMulVec_apply, v, hne]
      · simp [hc]
    · intro ha
      exact (ha (Finset.mem_univ _)).elim
  rw [hsub]
  exact hKΩ.submatrix f

/-- Spectral Kraus decomposition: if `choiMatrix M` is positive semidefinite, then `M` admits a
Kraus representation with `(choiMatrix M).rank` operators. -/
theorem hasKrausRep_rank_of_choiMatrix_posSemidef {M : MatrixMap A B ℂ}
    (hC : (choiMatrix M).PosSemidef) :
    HasKrausRep M (choiMatrix M).rank := by
  let C := choiMatrix M
  let hH := hC.isHermitian
  let U : Matrix (A × B) (A × B) ℂ := (hH.eigenvectorUnitary : Matrix (A × B) (A × B) ℂ)
  let ev : A × B → ℝ := hH.eigenvalues
  have hspec : C = U * Matrix.diagonal (fun p => (ev p : ℂ)) * Uᴴ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def]
      using hH.spectral_theorem
  have hnn : ∀ p : A × B, 0 ≤ ev p := hC.eigenvalues_nonneg
  let S : Finset (A × B) := Finset.univ.filter (fun p => ev p ≠ 0)
  have hcard : Fintype.card (Fin C.rank) = Fintype.card {p : A × B // p ∈ S} := by
    rw [Fintype.card_fin, Fintype.card_coe]
    have hr := hH.rank_eq_card_non_zero_eigs
    rw [Fintype.card_subtype] at hr
    exact hr
  let eS : Fin C.rank ≃ {p : A × B // p ∈ S} := Fintype.equivOfCardEq hcard
  let K : Fin C.rank → Matrix B A ℂ := fun i =>
    Matrix.of fun b a => (Real.sqrt (ev (eS i).1) : ℂ) * U (a, b) (eS i).1
  have hunit : ∀ (a₁ a₂ : A) (b₁ b₂ : B),
      M (Matrix.single a₁ a₂ (1 : ℂ)) b₁ b₂ =
        ∑ i : Fin C.rank, (K i * Matrix.single a₁ a₂ (1 : ℂ) * (K i)ᴴ) b₁ b₂ := by
    intro a₁ a₂ b₁ b₂
    have hsum_kraus :
        (∑ i : Fin C.rank, (K i * Matrix.single a₁ a₂ (1 : ℂ) * (K i)ᴴ) b₁ b₂) =
        ∑ s : {p : A × B // p ∈ S},
          U (a₁, b₁) s.1 * (ev s.1 : ℂ) * star (U (a₂, b₂) s.1) := by
      simp_rw [MatrixMap.conj_single_apply]
      refine Fintype.sum_equiv eS _ _ fun i => ?_
      simp only [K, Matrix.of_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
      have hsq : ((Real.sqrt (ev (eS i).1) : ℂ) * (Real.sqrt (ev (eS i).1) : ℂ)) =
          (ev (eS i).1 : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hnn _)]
      calc
        _ = U (a₁, b₁) (eS i).1 * ((Real.sqrt (ev (eS i).1) : ℂ) * (Real.sqrt (ev (eS i).1) : ℂ)) *
              (starRingEnd ℂ) (U (a₂, b₂) (eS i).1) := by ring
        _ = U (a₁, b₁) (eS i).1 * (ev (eS i).1 : ℂ) *
              (starRingEnd ℂ) (U (a₂, b₂) (eS i).1) := by rw [hsq]
    have hsum_S :
        (∑ s : {p : A × B // p ∈ S},
          U (a₁, b₁) s.1 * (ev s.1 : ℂ) * star (U (a₂, b₂) s.1)) =
        ∑ p : A × B, U (a₁, b₁) p * (ev p : ℂ) * star (U (a₂, b₂) p) := by
      rw [Finset.sum_coe_sort S (fun p => U (a₁, b₁) p * (ev p : ℂ) * star (U (a₂, b₂) p))]
      refine Finset.sum_subset (Finset.subset_univ S) fun p _ hp => ?_
      have hz : ev p = 0 := by simpa [S] using hp
      simp [hz]
    have hchoi_entry :
        C (a₁, b₁) (a₂, b₂) = ∑ p : A × B, U (a₁, b₁) p * (ev p : ℂ) * star (U (a₂, b₂) p) := by
      conv_lhs => rw [hspec]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    rw [hsum_kraus, hsum_S, ← hchoi_entry]
    rfl
  let M' : MatrixMap A B ℂ := ∑ i : Fin C.rank, MatrixMap.conj (K i)
  have hchoi_eq : choiMatrix M = choiMatrix M' := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [choiMatrix_apply, M', LinearMap.sum_apply, Matrix.sum_apply,
      MatrixMap.conj_apply]
    exact hunit a₁ a₂ b₁ b₂
  have hM_eq : M = M' := choiMatrix_injective hchoi_eq
  refine ⟨K, fun X => ?_⟩
  have hMX : M X = M' X := congrArg (fun L : MatrixMap A B ℂ => L X) hM_eq
  rw [hMX]
  simp only [M', LinearMap.sum_apply, MatrixMap.conj_apply]
  rfl

/-- Every map with a positive semidefinite Choi–Jamiołkowski matrix admits a Kraus representation
of length `Fintype.card (A × B)`. -/
theorem hasKrausRep_card_of_choiMatrix_posSemidef {M : MatrixMap A B ℂ}
    (hC : (choiMatrix M).PosSemidef) :
    HasKrausRep M (Fintype.card (A × B)) :=
  hasKrausRep_mono (Matrix.rank_le_card_height (choiMatrix M))
    (hasKrausRep_rank_of_choiMatrix_posSemidef hC)

omit [DecidableEq B] in
/-- Minimality of the Choi rank: every Kraus representation of `M` of length `r` satisfies
`(choiMatrix M).rank ≤ r`. -/
theorem choiMatrix_rank_le_of_hasKrausRep {M : MatrixMap A B ℂ} {r : ℕ}
    (hK : HasKrausRep M r) :
    (choiMatrix M).rank ≤ r := by
  rcases hK with ⟨K, hM⟩
  let L : Matrix (A × B) (Fin r) ℂ := Matrix.of fun p i => K i p.2 p.1
  have hLL : choiMatrix M = L * Lᴴ := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    rw [choiMatrix_apply, hM (Matrix.single a₁ a₂ 1), Matrix.sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MatrixMap.conj_single_apply]
    simp [L]
  calc
    (choiMatrix M).rank = (L * Lᴴ).rank := by rw [hLL]
    _ = L.rank := Matrix.rank_self_mul_conjTranspose L
    _ ≤ Fintype.card (Fin r) := Matrix.rank_le_card_width L
    _ = r := Fintype.card_fin r

omit [DecidableEq B] in
/-- **Choi's theorem:** a matrix map is completely positive if and only if its Choi–Jamiołkowski
matrix is positive semidefinite. -/
theorem isCompletelyPositive_iff_choi_posSemidef (M : MatrixMap A B ℂ) :
    M.IsCompletelyPositive ↔ (choiMatrix M).PosSemidef := by
  classical
  exact ⟨choiMatrix_posSemidef_of_isCompletelyPositive,
    fun hC => hasKrausRep_isCompletelyPositive (hasKrausRep_rank_of_choiMatrix_posSemidef hC)⟩

omit [DecidableEq B] in
/-- **Kraus's theorem:** a matrix map is completely positive if and only if it admits a finite
Kraus operator-sum representation. -/
theorem isCompletelyPositive_iff_exists_kraus (M : MatrixMap A B ℂ) :
    M.IsCompletelyPositive ↔ ∃ r : ℕ, HasKrausRep M r := by
  classical
  refine ⟨fun hcp => ⟨(choiMatrix M).rank,
    hasKrausRep_rank_of_choiMatrix_posSemidef (choiMatrix_posSemidef_of_isCompletelyPositive hcp)⟩,
    ?_⟩
  rintro ⟨r, hr⟩
  exact hasKrausRep_isCompletelyPositive hr

/-- Exact rank characterization of Kraus representations: `HasKrausRep M r` holds if and only if
`choiMatrix M` is positive semidefinite and has rank at most `r`. -/
theorem hasKrausRep_iff_choi_posSemidef_and_rank_le (M : MatrixMap A B ℂ) (r : ℕ) :
    HasKrausRep M r ↔ (choiMatrix M).PosSemidef ∧ (choiMatrix M).rank ≤ r := by
  refine ⟨fun hK => ⟨choiMatrix_posSemidef_of_isCompletelyPositive
      (hasKrausRep_isCompletelyPositive hK), choiMatrix_rank_le_of_hasKrausRep hK⟩, ?_⟩
  rintro ⟨hC, hr⟩
  exact hasKrausRep_mono hr (hasKrausRep_rank_of_choiMatrix_posSemidef hC)

/-- Every `CPTPMap` admits a Kraus representation with `(choiMatrix Λ.map).rank` operators. -/
theorem cptp_hasKrausRep (Λ : CPTPMap A B) :
    HasKrausRep Λ.map (choiMatrix Λ.map).rank :=
  hasKrausRep_rank_of_choiMatrix_posSemidef (choiMatrix_posSemidef_of_isCompletelyPositive Λ.cp)

omit [DecidableEq B] in
/-- **Kraus trace-preservation criterion:** for a map `M X = ∑ i, K i * X * (K i)ᴴ`, `M` is
trace-preserving if and only if `∑ i, (K i)ᴴ * K i = 1`. -/
theorem isTracePreserving_iff_kraus_sum_one {M : MatrixMap A B ℂ} {r : ℕ}
    {K : Fin r → Matrix B A ℂ}
    (hM : ∀ X : Matrix A A ℂ, M X = ∑ i : Fin r, K i * X * (K i)ᴴ) :
    M.IsTracePreserving ↔ ∑ i : Fin r, (K i)ᴴ * K i = 1 := by
  have htr : ∀ X : Matrix A A ℂ,
      (M X).trace = ((∑ i : Fin r, (K i)ᴴ * K i) * X).trace := by
    intro X
    rw [hM X, trace_sum, Finset.sum_mul, trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
  unfold MatrixMap.IsTracePreserving
  rw [Matrix.ext_iff_trace_mul_right]
  constructor
  · intro h X
    rw [← htr X, h X, Matrix.one_mul]
  · intro h X
    rw [htr X, h X, Matrix.one_mul]

/-! ### Explicit Channel Examples -/

/-- The identity channel on `A` has a 1-term Kraus representation (`K 0 = 1`). -/
theorem id_hasKrausRep_one :
    HasKrausRep (LinearMap.id : MatrixMap A A ℂ) 1 := by
  refine ⟨fun _ => 1, fun X => ?_⟩
  simp

/-- On a nonempty finite index type `A`, the Choi matrix of the identity channel has rank `1`. -/
theorem choiMatrix_id_rank [Nonempty A] :
    (choiMatrix (LinearMap.id : MatrixMap A A ℂ)).rank = 1 := by
  have hle : (choiMatrix (LinearMap.id : MatrixMap A A ℂ)).rank ≤ 1 :=
    choiMatrix_rank_le_of_hasKrausRep id_hasKrausRep_one
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hge : 1 ≤ (choiMatrix (LinearMap.id : MatrixMap A A ℂ)).rank := by
    have hmul_ne : (choiMatrix (LinearMap.id : MatrixMap A A ℂ)).mulVecLin
        (Pi.single (a₀, a₀) 1) ≠ 0 := by
      intro hz
      have := congrFun hz (a₀, a₀)
      simp [Matrix.mulVec, dotProduct, Pi.single_apply] at this
    exact Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨_, ⟨Pi.single (a₀, a₀) 1, rfl⟩⟩, fun hz => hmul_ne (congrArg Subtype.val hz)⟩
  omega

/-- Complete projective qubit dephasing map `X ↦ diagonal (diag X)` on `Fin 2`. -/
def qubitDephasing : MatrixMap (Fin 2) (Fin 2) ℂ where
  toFun X := Matrix.diagonal (Matrix.diag X)
  map_add' X Y := by ext i j; by_cases h : i = j <;> simp [h]
  map_smul' c X := by ext i j; by_cases h : i = j <;> simp [h]

/-- Explicit 2-term Kraus operators `|0⟩⟨0|` and `|1⟩⟨1|` for `qubitDephasing`. -/
def qubitDephasingKraus : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![Matrix.single 0 0 1, Matrix.single 1 1 1]

/-- `qubitDephasing` equals the 2-term Kraus sum of `qubitDephasingKraus` and satisfies
`∑ i, (K i)ᴴ * K i = 1`, hence is CPTP (`HasKrausRep qubitDephasing 2`). -/
theorem qubitDephasing_kraus_two :
    (∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      qubitDephasing X = ∑ i : Fin 2, qubitDephasingKraus i * X * (qubitDephasingKraus i)ᴴ) ∧
    (∑ i : Fin 2, (qubitDephasingKraus i)ᴴ * qubitDephasingKraus i = 1) ∧
    HasKrausRep qubitDephasing 2 ∧
    qubitDephasing.IsCompletelyPositive ∧
    qubitDephasing.IsTracePreserving := by
  have hrep : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      qubitDephasing X = ∑ i : Fin 2, qubitDephasingKraus i * X * (qubitDephasingKraus i)ᴴ := by
    intro X
    ext b₁ b₂
    rw [Fin.sum_univ_two]
    fin_cases b₁ <;> fin_cases b₂ <;> simp [qubitDephasing, qubitDephasingKraus]
  have hsum : ∑ i : Fin 2, (qubitDephasingKraus i)ᴴ * qubitDephasingKraus i = 1 := by
    ext b₁ b₂
    rw [Fin.sum_univ_two]
    fin_cases b₁ <;> fin_cases b₂ <;> simp [qubitDephasingKraus]
  have hK : HasKrausRep qubitDephasing 2 := ⟨qubitDephasingKraus, hrep⟩
  exact ⟨hrep, hsum, hK, hasKrausRep_isCompletelyPositive hK,
    (isTracePreserving_iff_kraus_sum_one hrep).mpr hsum⟩

/-- Bundled `CPTPMap` for the 2-Kraus-term qubit dephasing channel. -/
def qubitDephasingCPTP : CPTPMap (Fin 2) (Fin 2) where
  toLinearMap := qubitDephasing
  TP := qubitDephasing_kraus_two.2.2.2.2
  cp := qubitDephasing_kraus_two.2.2.2.1

/-- The Choi matrix of `qubitDephasing` has exact rank `2`, so `qubitDephasing` admits no
1-term Kraus representation. -/
theorem choiMatrix_qubitDephasing_rank :
    (choiMatrix qubitDephasing).rank = 2 ∧ ¬ HasKrausRep qubitDephasing 1 := by
  have hle : (choiMatrix qubitDephasing).rank ≤ 2 :=
    choiMatrix_rank_le_of_hasKrausRep qubitDephasing_kraus_two.2.2.1
  let v : Fin 2 → (Fin 2 × Fin 2 → ℂ) :=
    ![Pi.single (0, 0) 1, Pi.single (1, 1) 1]
  have hv_range : ∀ k : Fin 2, v k ∈ LinearMap.range (choiMatrix qubitDephasing).mulVecLin := by
    intro k
    refine ⟨v k, ?_⟩
    ext ⟨a, b⟩
    fin_cases k <;> fin_cases a <;> fin_cases b <;>
      simp [v, choiMatrix, qubitDephasing, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hv_indep : LinearIndependent ℂ (fun k : Fin 2 =>
      (⟨v k, hv_range k⟩ : LinearMap.range (choiMatrix qubitDephasing).mulVecLin)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have hval := congrArg Subtype.val hg
    rw [Fin.sum_univ_two] at hval
    fin_cases k
    · have h00 := congrFun hval (0, 0)
      simpa [v, Pi.single_apply] using h00
    · have h11 := congrFun hval (1, 1)
      simpa [v, Pi.single_apply] using h11
  have hge : 2 ≤ (choiMatrix qubitDephasing).rank := by
    have hcard := hv_indep.fintype_card_le_finrank
    simpa [Matrix.rank] using hcard
  have hrank : (choiMatrix qubitDephasing).rank = 2 := le_antisymm hle hge
  refine ⟨hrank, fun h1 => ?_⟩
  have hle1 := choiMatrix_rank_le_of_hasKrausRep h1
  omega

end ChoiKraus

/-! ## 2. Kronecker Commutant Converse and Invisible Interior Unitaries -/

section KroneckerCommutant

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

private lemma mul_single_kronecker_one_apply (M : Matrix (A × B) (A × B) ℂ)
    (x y a₁ a₂ : A) (b₁ b₂ : B) :
    (M * (Matrix.single x y (1 : ℂ) ⊗ₖ (1 : Matrix B B ℂ))) (a₁, b₁) (a₂, b₂) =
      if a₂ = y then M (a₁, b₁) (x, b₂) else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single b₂]
    · by_cases ha : a₂ = y
      · subst ha; simp [Matrix.kroneckerMap_apply]
      · simp [Matrix.kroneckerMap_apply, ha, Ne.symm ha]
    · intro b _ hb
      simp [Matrix.kroneckerMap_apply, hb]
    · intro hb
      exact (hb (Finset.mem_univ _)).elim
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [Matrix.kroneckerMap_apply, Ne.symm ha]
  · intro ha
    exact (ha (Finset.mem_univ _)).elim

private lemma single_kronecker_one_mul_apply (M : Matrix (A × B) (A × B) ℂ)
    (x y a₁ a₂ : A) (b₁ b₂ : B) :
    ((Matrix.single x y (1 : ℂ) ⊗ₖ (1 : Matrix B B ℂ)) * M) (a₁, b₁) (a₂, b₂) =
      if a₁ = x then M (y, b₁) (a₂, b₂) else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single b₁]
    · by_cases ha : a₁ = x
      · subst ha; simp [Matrix.kroneckerMap_apply]
      · simp [Matrix.kroneckerMap_apply, ha, Ne.symm ha]
    · intro b _ hb
      simp [Matrix.kroneckerMap_apply, hb.symm]
    · intro hb
      exact (hb (Finset.mem_univ _)).elim
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [Matrix.kroneckerMap_apply, Ne.symm ha]
  · intro ha
    exact (ha (Finset.mem_univ _)).elim

omit [Fintype A] [Fintype B] [DecidableEq B] in
/-- For nonempty `A`, `V ↦ 1_A ⊗ₖ V` is injective. -/
theorem one_kronecker_injective [Nonempty A] :
    Function.Injective (fun V : Matrix B B ℂ => (1 : Matrix A A ℂ) ⊗ₖ V) := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  intro V₁ V₂ h
  ext b₁ b₂
  have hentry := congrArg (fun M : Matrix (A × B) (A × B) ℂ => M (a₀, b₁) (a₀, b₂)) h
  simpa [Matrix.kroneckerMap_apply] using hentry

/-- **Kronecker commutant theorem:** for nonempty `A`, `M : Matrix (A × B) (A × B) ℂ` commutes
with `X ⊗ₖ 1_B` for every `X : Matrix A A ℂ` if and only if `M = 1_A ⊗ₖ V` for some
`V : Matrix B B ℂ`. -/
theorem eq_one_kronecker_of_commute_kronecker_right [Nonempty A]
    (M : Matrix (A × B) (A × B) ℂ) :
    (∀ X : Matrix A A ℂ,
      M * (X ⊗ₖ (1 : Matrix B B ℂ)) = (X ⊗ₖ (1 : Matrix B B ℂ)) * M) ↔
      ∃ V : Matrix B B ℂ, M = (1 : Matrix A A ℂ) ⊗ₖ V := by
  constructor
  · intro hcomm
    obtain ⟨a₀⟩ := ‹Nonempty A›
    let V : Matrix B B ℂ := Matrix.of fun b₁ b₂ => M (a₀, b₁) (a₀, b₂)
    refine ⟨V, ?_⟩
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    by_cases ha : a₁ = a₂
    · subst ha
      have hc := congrArg (fun N : Matrix (A × B) (A × B) ℂ => N (a₁, b₁) (a₀, b₂))
        (hcomm (Matrix.single a₁ a₀ 1))
      rw [mul_single_kronecker_one_apply, single_kronecker_one_mul_apply] at hc
      simp only [↓reduceIte] at hc
      simp [V, Matrix.kroneckerMap_apply, hc]
    · have hc := congrArg (fun N : Matrix (A × B) (A × B) ℂ => N (a₁, b₁) (a₂, b₂))
        (hcomm (Matrix.single a₂ a₂ 1))
      rw [mul_single_kronecker_one_apply, single_kronecker_one_mul_apply] at hc
      simp only [↓reduceIte, ha] at hc
      simp [V, Matrix.kroneckerMap_apply, ha, hc]
  · rintro ⟨V, rfl⟩ X
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]

/-- Unique-factor form of the Kronecker commutant theorem. -/
theorem existsUnique_eq_one_kronecker_of_commute_kronecker_right [Nonempty A]
    {M : Matrix (A × B) (A × B) ℂ}
    (hcomm : ∀ X : Matrix A A ℂ,
      M * (X ⊗ₖ (1 : Matrix B B ℂ)) = (X ⊗ₖ (1 : Matrix B B ℂ)) * M) :
    ∃! V : Matrix B B ℂ, M = (1 : Matrix A A ℂ) ⊗ₖ V := by
  obtain ⟨V, hV⟩ := (eq_one_kronecker_of_commute_kronecker_right M).mp hcomm
  exact ⟨V, hV, fun V' hV' => one_kronecker_injective (hV'.symm.trans hV)⟩

/-- For nonempty `A`, `1_A ⊗ₖ V` belongs to `Matrix.unitaryGroup (A × B) ℂ` iff `V` belongs to
`Matrix.unitaryGroup B ℂ`. -/
theorem one_kronecker_mem_unitaryGroup_iff [Nonempty A] (V : Matrix B B ℂ) :
    ((1 : Matrix A A ℂ) ⊗ₖ V) ∈ Matrix.unitaryGroup (A × B) ℂ ↔
      V ∈ Matrix.unitaryGroup B ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  change ((1 : Matrix A A ℂ) ⊗ₖ V) * ((1 : Matrix A A ℂ) ⊗ₖ V)ᴴ = 1 ↔ V * Vᴴ = 1
  rw [Matrix.conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, ← Matrix.one_kronecker_one (α := ℂ) (m := A) (n := B)]
  exact ⟨fun h => one_kronecker_injective h, fun h => by rw [h]⟩

/-- **Invisible Heisenberg unitary theorem:** a bipartite unitary `U ∈ unitaryGroup (A × B) ℂ`
leaves every subsystem-`A` observable `X ⊗ₖ 1_B` invariant under conjugation if and only if
`U = 1_A ⊗ₖ V` for a unique unitary `V ∈ unitaryGroup B ℂ`. -/
theorem unitary_conj_kronecker_one_iff [Nonempty A]
    {U : Matrix (A × B) (A × B) ℂ} (hU : U ∈ Matrix.unitaryGroup (A × B) ℂ) :
    (∀ X : Matrix A A ℂ,
      U * (X ⊗ₖ (1 : Matrix B B ℂ)) * Uᴴ = X ⊗ₖ (1 : Matrix B B ℂ)) ↔
      ∃! V : Matrix B B ℂ,
        V ∈ Matrix.unitaryGroup B ℂ ∧ U = (1 : Matrix A A ℂ) ⊗ₖ V := by
  have hU_mul_star : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hU_star_mul : Uᴴ * U = 1 := (Unitary.mem_iff.mp hU).1
  have hcomm_iff :
      (∀ X : Matrix A A ℂ, U * (X ⊗ₖ (1 : Matrix B B ℂ)) * Uᴴ = X ⊗ₖ (1 : Matrix B B ℂ)) ↔
      (∀ X : Matrix A A ℂ, U * (X ⊗ₖ (1 : Matrix B B ℂ)) = (X ⊗ₖ (1 : Matrix B B ℂ)) * U) := by
    constructor
    · intro hconj X
      calc
        U * (X ⊗ₖ (1 : Matrix B B ℂ))
          = (U * (X ⊗ₖ (1 : Matrix B B ℂ)) * Uᴴ) * U := by
            simp [Matrix.mul_assoc, hU_star_mul]
        _ = (X ⊗ₖ (1 : Matrix B B ℂ)) * U := by rw [hconj X]
    · intro hcomm X
      calc
        U * (X ⊗ₖ (1 : Matrix B B ℂ)) * Uᴴ
          = (X ⊗ₖ (1 : Matrix B B ℂ)) * (U * Uᴴ) := by
            rw [hcomm X, Matrix.mul_assoc]
        _ = X ⊗ₖ (1 : Matrix B B ℂ) := by rw [hU_mul_star, Matrix.mul_one]
  rw [hcomm_iff]
  constructor
  · intro hcomm
    obtain ⟨V, hV, huniq⟩ := existsUnique_eq_one_kronecker_of_commute_kronecker_right hcomm
    have hVu : V ∈ Matrix.unitaryGroup B ℂ :=
      (one_kronecker_mem_unitaryGroup_iff V).mp (hV ▸ hU)
    exact ⟨V, ⟨hVu, hV⟩, fun V' ⟨_, hV'⟩ => huniq V' hV'⟩
  · rintro ⟨V, ⟨_, rfl⟩, _⟩
    exact (eq_one_kronecker_of_commute_kronecker_right _).mpr ⟨V, rfl⟩

/-- **Invisible Schrödinger unitary theorem (`PageCurve.partialTraceRight` converse):**
for nonempty `A`, a bipartite unitary `U ∈ unitaryGroup (A × B) ℂ` leaves the subsystem-`A`
partial trace `PageCurve.partialTraceRight (U * ρ * Uᴴ) = PageCurve.partialTraceRight ρ`
invariant for every matrix `ρ` if and only if `U = 1_A ⊗ₖ V` for a unique unitary
`V ∈ unitaryGroup B ℂ`. -/
theorem partialTraceRight_unitary_conj_eq_iff [Nonempty A]
    {U : Matrix (A × B) (A × B) ℂ} (hU : U ∈ Matrix.unitaryGroup (A × B) ℂ) :
    (∀ ρ : Matrix (A × B) (A × B) ℂ,
      PageCurve.partialTraceRight (U * ρ * Uᴴ) = PageCurve.partialTraceRight ρ) ↔
      ∃! V : Matrix B B ℂ,
        V ∈ Matrix.unitaryGroup B ℂ ∧ U = (1 : Matrix A A ℂ) ⊗ₖ V := by
  have hU_mul_star : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hU_star_mul : Uᴴ * U = 1 := (Unitary.mem_iff.mp hU).1
  have hduality : ∀ (ρ : Matrix (A × B) (A × B) ℂ) (O_A : Matrix A A ℂ),
      (PageCurve.partialTraceRight (U * ρ * Uᴴ) * O_A).trace =
        (ρ * (Uᴴ * (O_A ⊗ₖ (1 : Matrix B B ℂ)) * U)).trace := by
    intro ρ O_A
    rw [PageCurve.partialTraceRight_mul_trace]
    calc
      ((U * ρ * Uᴴ) * (O_A ⊗ₖ (1 : Matrix B B ℂ))).trace
        = ((U * ρ) * (Uᴴ * (O_A ⊗ₖ (1 : Matrix B B ℂ)))).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((Uᴴ * (O_A ⊗ₖ (1 : Matrix B B ℂ))) * (U * ρ)).trace :=
          Matrix.trace_mul_comm _ _
      _ = ((Uᴴ * (O_A ⊗ₖ (1 : Matrix B B ℂ)) * U) * ρ).trace := by
          simp only [Matrix.mul_assoc]
      _ = (ρ * (Uᴴ * (O_A ⊗ₖ (1 : Matrix B B ℂ)) * U)).trace :=
          Matrix.trace_mul_comm _ _
  rw [← unitary_conj_kronecker_one_iff hU]
  constructor
  · intro hptr X
    have hadj : Uᴴ * (X ⊗ₖ (1 : Matrix B B ℂ)) * U = X ⊗ₖ (1 : Matrix B B ℂ) := by
      rw [Matrix.ext_iff_trace_mul_left]
      intro ρ
      rw [← hduality ρ X, hptr ρ, PageCurve.partialTraceRight_mul_trace]
    calc
      U * (X ⊗ₖ (1 : Matrix B B ℂ)) * Uᴴ
        = U * (Uᴴ * (X ⊗ₖ (1 : Matrix B B ℂ)) * U) * Uᴴ := by rw [hadj]
      _ = (U * Uᴴ) * (X ⊗ₖ (1 : Matrix B B ℂ)) * (U * Uᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = X ⊗ₖ (1 : Matrix B B ℂ) := by
          rw [hU_mul_star, Matrix.one_mul, Matrix.mul_one]
  · intro hconj ρ
    rw [Matrix.ext_iff_trace_mul_right]
    intro O_A
    have hadj : Uᴴ * (O_A ⊗ₖ (1 : Matrix B B ℂ)) * U = O_A ⊗ₖ (1 : Matrix B B ℂ) := by
      calc
        Uᴴ * (O_A ⊗ₖ (1 : Matrix B B ℂ)) * U
          = Uᴴ * (U * (O_A ⊗ₖ (1 : Matrix B B ℂ)) * Uᴴ) * U := by rw [hconj O_A]
        _ = (Uᴴ * U) * (O_A ⊗ₖ (1 : Matrix B B ℂ)) * (Uᴴ * U) := by
            simp only [Matrix.mul_assoc]
        _ = O_A ⊗ₖ (1 : Matrix B B ℂ) := by
            rw [hU_star_mul, Matrix.one_mul, Matrix.mul_one]
    rw [hduality ρ O_A, hadj, PageCurve.partialTraceRight_mul_trace]

/-- Strengthening to physical density matrices: a bipartite unitary `U` preserves
`PageCurve.partialTraceRight` on all joint density matrices (`PosSemidef`, `trace = 1`) on
`A × B` (`[Nonempty A]`) if and only if `U = 1_A ⊗ₖ V` for a unique unitary `V`. -/
theorem density_partialTraceRight_unitary_conj_eq_iff [Nonempty A]
    {U : Matrix (A × B) (A × B) ℂ} (hU : U ∈ Matrix.unitaryGroup (A × B) ℂ) :
    (∀ ρ : Matrix (A × B) (A × B) ℂ, ρ.PosSemidef → ρ.trace = 1 →
      PageCurve.partialTraceRight (U * ρ * Uᴴ) = PageCurve.partialTraceRight ρ) ↔
      ∃! V : Matrix B B ℂ,
        V ∈ Matrix.unitaryGroup B ℂ ∧ U = (1 : Matrix A A ℂ) ⊗ₖ V := by
  rw [← partialTraceRight_unitary_conj_eq_iff hU]
  refine ⟨fun hdens => ?_, fun hall ρ _ _ => hall ρ⟩
  have heff : ∀ (E : Quantum.Effect (A × B)) (O_A : Matrix A A ℂ),
      (PageCurve.partialTraceRight (U * E.val * Uᴴ) * O_A).trace =
        (PageCurve.partialTraceRight E.val * O_A).trace := by
    intro E O_A
    obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp E.2.1
    change E.val = Cᴴ * C at hC
    have hE_psd : E.val.PosSemidef := hC ▸ posSemidef_conjTranspose_mul_self C
    by_cases hE0 : E.val = 0
    · simp [hE0, PageCurve.partialTraceRight]
    · have hp_pos : 0 < PageCurve.purity E.val := PageCurve.purity_pos_of_ne_zero hE0
      have htr_re_pos : 0 < (E.val.trace).re := by
        rw [hE_psd.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
        have hex : ∃ p : A × B, hE_psd.isHermitian.eigenvalues p ≠ 0 := by
          by_contra! hall0
          rw [PageCurve.purity_eq_sum_eigenvalues_sq hE_psd.isHermitian] at hp_pos
          simp [hall0] at hp_pos
        obtain ⟨p₀, hp₀⟩ := hex
        have hp₀_pos : 0 < hE_psd.isHermitian.eigenvalues p₀ :=
          (hE_psd.eigenvalues_nonneg p₀).lt_of_ne' hp₀
        exact lt_of_lt_of_le hp₀_pos
          (Finset.single_le_sum (fun p _ => hE_psd.eigenvalues_nonneg p) (Finset.mem_univ p₀))
      set t : ℝ := (E.val.trace).re
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htr_re_pos.ne'
      have htr_eq : E.val.trace = (t : ℂ) := by
        have him : (E.val.trace).im = 0 := (Complex.nonneg_iff.mp hE_psd.trace_nonneg).2.symm
        exact Complex.ext rfl him
      let ρ : Matrix (A × B) (A × B) ℂ := ((t : ℂ)⁻¹) • E.val
      have hρ_psd : ρ.PosSemidef := by
        have hc : (0 : ℂ) ≤ ((t : ℂ)⁻¹) := by
          rw [← Complex.ofReal_inv]
          exact_mod_cast (inv_pos.mpr htr_re_pos).le
        exact hE_psd.smul hc
      have hρ_tr : ρ.trace = 1 := by
        dsimp [ρ]
        rw [Matrix.trace_smul, htr_eq, smul_eq_mul, inv_mul_cancel₀ ht_ne]
      have hptr := hdens ρ hρ_psd hρ_tr
      have hscale : ∀ M : Matrix (A × B) (A × B) ℂ,
          PageCurve.partialTraceRight (((t : ℂ)⁻¹) • M) =
            ((t : ℂ)⁻¹) • PageCurve.partialTraceRight M := by
        intro M
        ext a₁ a₂
        simp [PageCurve.partialTraceRight, Finset.mul_sum]
      have h1 : PageCurve.partialTraceRight (U * ρ * Uᴴ) =
          ((t : ℂ)⁻¹) • PageCurve.partialTraceRight (U * E.val * Uᴴ) := by
        dsimp [ρ]
        rw [Matrix.mul_smul, Matrix.smul_mul, hscale]
      have h2 : PageCurve.partialTraceRight ρ =
          ((t : ℂ)⁻¹) • PageCurve.partialTraceRight E.val := hscale E.val
      rw [h1, h2] at hptr
      have heq : PageCurve.partialTraceRight (U * E.val * Uᴴ) =
          PageCurve.partialTraceRight E.val :=
        smul_right_injective (Matrix A A ℂ) (inv_ne_zero ht_ne) hptr
      rw [heq]
  intro ρ
  rw [Matrix.ext_iff_trace_mul_right]
  intro O_A
  have hmat : Uᴴ * (O_A ⊗ₖ (1 : Matrix B B ℂ)) * U = O_A ⊗ₖ (1 : Matrix B B ℂ) := by
    apply Bridges.eq_of_trace_effect_eq
    intro E
    rw [Matrix.trace_mul_comm (O_A ⊗ₖ (1 : Matrix B B ℂ)) E.val,
      ← PageCurve.partialTraceRight_mul_trace E.val O_A, ← heff E O_A,
      PageCurve.partialTraceRight_mul_trace]
    calc
      ((Uᴴ * (O_A ⊗ₖ (1 : Matrix B B ℂ)) * U) * E.val).trace
        = ((Uᴴ * (O_A ⊗ₖ (1 : Matrix B B ℂ))) * (U * E.val)).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((U * E.val) * (Uᴴ * (O_A ⊗ₖ (1 : Matrix B B ℂ)))).trace :=
          Matrix.trace_mul_comm _ _
      _ = ((U * E.val * Uᴴ) * (O_A ⊗ₖ (1 : Matrix B B ℂ))).trace := by
          simp only [Matrix.mul_assoc]
  rw [PageCurve.partialTraceRight_mul_trace, PageCurve.partialTraceRight_mul_trace]
  calc
    ((U * ρ * Uᴴ) * (O_A ⊗ₖ (1 : Matrix B B ℂ))).trace
      = ((U * ρ) * (Uᴴ * (O_A ⊗ₖ (1 : Matrix B B ℂ)))).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((Uᴴ * (O_A ⊗ₖ (1 : Matrix B B ℂ))) * (U * ρ)).trace :=
        Matrix.trace_mul_comm _ _
    _ = (ρ * (Uᴴ * (O_A ⊗ₖ (1 : Matrix B B ℂ)) * U)).trace := by
        rw [← Matrix.mul_assoc (Uᴴ * _), Matrix.trace_mul_comm]
    _ = (ρ * (O_A ⊗ₖ (1 : Matrix B B ℂ))).trace := by rw [hmat]

end KroneckerCommutant

end

end Unification.Physlib

#print axioms Unification.Physlib.choiMatrix_apply
#print axioms Unification.Physlib.choiMatrix_injective
#print axioms Unification.Physlib.hasKrausRep_mono
#print axioms Unification.Physlib.hasKrausRep_isCompletelyPositive
#print axioms Unification.Physlib.choiMatrix_posSemidef_of_isCompletelyPositive
#print axioms Unification.Physlib.hasKrausRep_rank_of_choiMatrix_posSemidef
#print axioms Unification.Physlib.hasKrausRep_card_of_choiMatrix_posSemidef
#print axioms Unification.Physlib.choiMatrix_rank_le_of_hasKrausRep
#print axioms Unification.Physlib.isCompletelyPositive_iff_choi_posSemidef
#print axioms Unification.Physlib.isCompletelyPositive_iff_exists_kraus
#print axioms Unification.Physlib.hasKrausRep_iff_choi_posSemidef_and_rank_le
#print axioms Unification.Physlib.cptp_hasKrausRep
#print axioms Unification.Physlib.isTracePreserving_iff_kraus_sum_one
#print axioms Unification.Physlib.id_hasKrausRep_one
#print axioms Unification.Physlib.choiMatrix_id_rank
#print axioms Unification.Physlib.qubitDephasing_kraus_two
#print axioms Unification.Physlib.choiMatrix_qubitDephasing_rank
#print axioms Unification.Physlib.mul_single_kronecker_one_apply
#print axioms Unification.Physlib.single_kronecker_one_mul_apply
#print axioms Unification.Physlib.one_kronecker_injective
#print axioms Unification.Physlib.eq_one_kronecker_of_commute_kronecker_right
#print axioms Unification.Physlib.existsUnique_eq_one_kronecker_of_commute_kronecker_right
#print axioms Unification.Physlib.one_kronecker_mem_unitaryGroup_iff
#print axioms Unification.Physlib.unitary_conj_kronecker_one_iff
#print axioms Unification.Physlib.partialTraceRight_unitary_conj_eq_iff
#print axioms Unification.Physlib.density_partialTraceRight_unitary_conj_eq_iff
