import Whole.ZeitlinKernel
import Whole.ZeitlinEven
import Whole.ZeitlinWeyl
import Whole.ZeitlinSphere
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Theorem A of the note: the Euler–Zeitlin field is as hard as matrix multiplication

Everything here is for the vector field `zeitlinField K Δ inv W = inv W * W - W * inv W`.
The inverse Laplacian enters only through `InverseModScalars`: the library has no inverse
for any concrete Laplacian, so that property is a named hypothesis of every theorem that
uses it, exactly as in `Whole.sideLift_field_restriction`.

Standing of what is proved, so that no name here is read for more than it says:
- costs are counted in the products-of-linear-forms normal form; the passage from a
  straight-line program to that form (Strassen) is not formalised;
- `InverseModScalars` is a hypothesis of every theorem that uses it;
- `zeitlin_exponent` is the arithmetic implication of Theorem A (iii) for a family on fixed
  modules; it is not specialised to the matrix fields of sizes `N`;
- `zeitlin_corollary_A` gives `L ≥ ½⌊N/3⌋^(9/4)` for `N ≥ 6` from `R(MM n) ≥ n^(9/4)` at the
  rank `R`; the note's premise is about border rank, and that comparison is not here.
-/

namespace Whole
open Matrix Filter Topology

section Cost
variable (K : Type*) [CommRing K] {A B C V W : Type*}
variable [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The product of two `n × n` matrices over `K`. -/
abbrev matMul (n : ℕ) (K : Type*) [Mul K] [AddCommMonoid K] :
    Matrix (Fin n) (Fin n) K → Matrix (Fin n) (Fin n) K → Matrix (Fin n) (Fin n) K :=
  fun A B => A * B

/-- A bilinear map computed with `Fintype.card ι` separated products of pairs of linear forms. -/
def Separated (F : A → B → C) (ι : Type*) [Fintype ι] : Prop :=
  ∃ (u : ι → A →ₗ[K] K) (v : ι → B →ₗ[K] K) (w : ι → C), ∀ a b, F a b = ∑ i, (u i a * v i b) • w i

/-- A quadratic map computed with `Fintype.card ι` multiplications of pairs of linear forms. -/
def ProductForm (Q : V → W) (ι : Type*) [Fintype ι] : Prop :=
  ∃ (p q : ι → V →ₗ[K] K) (w : ι → W), ∀ x, Q x = ∑ i, (p i x * q i x) • w i

/-- The note's rank `R` of the product of two `n × n` matrices: the least number of
separated products of linear forms that compute it. -/
noncomputable def separatedRank (n : ℕ) : ℕ :=
  sInf {d | ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = d ∧ Separated K (matMul n K) ι}

/-- The multiplicative cost of a quadratic map, in the products-of-linear-forms normal form. -/
noncomputable def quadraticCount (Q : V → W) : ℕ :=
  sInf {d | ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = d ∧ ProductForm K Q ι}

/-- The Euler–Zeitlin vector field `W ↦ [Δ⁻¹ W, W]`. -/
noncomputable def zeitlinField {N : ℕ} (Δ inv : Square N K →ₗ[K] Square N K)
    (W : Square N K) : Square N K := inv W * W - W * inv W

/-- A linear inverse up to scalars: the only property of `Δ⁻¹` that the field needs. -/
def InverseModScalars {N : ℕ} (Δ inv : Square N K →ₗ[K] Square N K) : Prop :=
  ∀ S, ∃ c : K, inv (Δ S) = S + c • 1

/-- The note's "restriction" by one evaluation and by its polar form, and the two
cost reductions, for one Laplacian and one side. -/
def Hardness {N : ℕ} (Δ inv : Square N K →ₗ[K] Square N K) (m : ℕ) : Prop :=
  (∃ (E F : Square m K →ₗ[K] Square N K) (D : Square N K →ₗ[K] Square m K),
      (∀ X Y, D (zeitlinField K Δ inv (E X + F Y)) = X * Y) ∧
      (∀ X Y, D (zeitlinField K Δ inv (E X + F Y) - zeitlinField K Δ inv (E X)
        - zeitlinField K Δ inv (F Y)) = X * Y)) ∧
  separatedRank K m ≤ 2 * quadraticCount K (zeitlinField K Δ inv) ∧
  quadraticCount K (zeitlinField K Δ inv) ≤ 2 * separatedRank K N

/-- Relabelling the product channels changes nothing. -/
theorem separated_reindex {F : A → B → C} {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (h : Separated K F ι) : Separated K F κ := by
  obtain ⟨u, v, w, law⟩ := h
  refine ⟨fun j => u (e.symm j), fun j => v (e.symm j), fun j => w (e.symm j), ?_⟩
  intro a b
  rw [law]
  exact (e.symm.sum_comp (fun i => (u i a * v i b) • w i)).symm

/-- Relabelling the multiplications changes nothing. -/
theorem product_reindex {Q : V → W} {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (h : ProductForm K Q ι) : ProductForm K Q κ := by
  obtain ⟨p, q, w, form⟩ := h
  refine ⟨fun j => p (e.symm j), fun j => q (e.symm j), fun j => w (e.symm j), ?_⟩
  intro x
  rw [form]
  exact (e.symm.sum_comp (fun i => (p i x * q i x) • w i)).symm

/-- The schoolbook scheme: `n³` separated products compute an `n × n` product. -/
theorem separated_naive (n : ℕ) : Separated K (matMul n K) (Fin n × Fin n × Fin n) := by
  refine ⟨fun t => Matrix.entryLinearMap K K t.1 t.2.1,
    fun t => Matrix.entryLinearMap K K t.2.1 t.2.2,
    fun t => Matrix.single t.1 t.2.2 1, ?_⟩
  intro A B
  ext i j
  simp only [matMul, Matrix.mul_apply, Matrix.entryLinearMap_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, mul_ite, mul_one, mul_zero,
    Fintype.sum_prod_type, ite_and]
  symm
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp only [eq_self, ite_true]
    refine Finset.sum_congr rfl ?_
    intro k _
    rewrite [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · simp only [eq_self, ite_true]
    · intro c _ hc
      simp only [hc, ite_false]
  · intro r _ hr
    simp only [hr, ite_false, Finset.sum_const_zero]

/-- The set defining `separatedRank` is not empty. -/
theorem separatedRank_nonempty (n : ℕ) :
    Fintype.card (Fin n × Fin n × Fin n) ∈
      {d | ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = d ∧ Separated K (matMul n K) ι} := by
  exact ⟨_, inferInstance, rfl, separated_naive K n⟩

/-- **Theorem A (ii), upper bound** (`thm:A`): a scheme for the side-`N` product with
`Fintype.card ι` separated products evaluates the field with `2 * Fintype.card ι`
multiplications, whatever the linear map `inv` is. Full statement of that half, in the
products-of-linear-forms normal form; the passage from a straight-line program to that
form (Strassen) is not formalised. -/
theorem zeitlin_upper {N : ℕ} {ι : Type} [Fintype ι] (Δ inv : Square N K →ₗ[K] Square N K)
    (scheme : Separated K (matMul N K) ι) :
    ProductForm K (zeitlinField K Δ inv) (ι ⊕ ι) := by
  obtain ⟨u, v, w, law⟩ := scheme
  refine ⟨Sum.elim (fun i => (u i).comp inv) u,
    Sum.elim v (fun i => (v i).comp inv),
    Sum.elim (fun i => w i) (fun i => -w i), ?_⟩
  intro X
  have first : inv X * X = ∑ i, (u i (inv X) * v i X) • w i := law (inv X) X
  have second : X * inv X = ∑ i, (u i X * v i (inv X)) • w i := law X (inv X)
  show inv X * X - X * inv X = _
  rw [first, second]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, LinearMap.comp_apply,
    smul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- The set defining `quadraticCount` contains the schoolbook count for the Euler–Zeitlin field. -/
theorem quadraticCount_nonempty {N : ℕ} (Δ inv : Square N K →ₗ[K] Square N K) :
    Fintype.card ((Fin N × Fin N × Fin N) ⊕ (Fin N × Fin N × Fin N)) ∈
      {d | ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = d ∧ ProductForm K (zeitlinField K Δ inv) ι} := by
  exact ⟨_, inferInstance, rfl, zeitlin_upper K Δ inv (separated_naive K N)⟩

/-- **Theorem A (i) and (ii)** (`thm:A`, conditional form at the side of Proposition
`prop:half`): given a lift (`SideLift`) and a Laplacian inverse up to scalars
(`InverseModScalars`), one evaluation of the field returns the
product of two `m × m` matrices, its polar form has that product as a restriction, and
`R(MM m) ≤ 2 L(Q) ≤ 4 R(MM N)`, i.e. `½ R(MM m) ≤ L(Q) ≤ 2 R(MM N)`. `L` is counted in
the products-of-linear-forms normal form. Part (iii) of the theorem is the arithmetic
corollary `zeitlin_exponent`. -/
theorem zeitlin_hardness {N m : ℕ} (Δ inv : Square N K →ₗ[K] Square N K)
    (I J : Fin m → Fin N) (apart : ∀ i j, I i ≠ J j) (hj : Function.Injective J)
    (H : SideLift Δ I J) (inverse : InverseModScalars K Δ inv) :
    Hardness K Δ inv m := by
  obtain ⟨E, F, D, h⟩ := sideLift_field_restriction Δ inv I J apart hj H inverse
  unfold Hardness
  refine ⟨⟨E, F, D, fun X Y => (h X Y).1, fun X Y => (h X Y).2⟩, ?_, ?_⟩
  · obtain ⟨ι, hι, hcard, scheme⟩ :=
      Nat.sInf_mem ⟨_, quadraticCount_nonempty K Δ inv⟩
    letI : Fintype ι := hι
    change Fintype.card ι = quadraticCount K (zeitlinField K Δ inv) at hcard
    obtain ⟨p, q, w, form⟩ := product_reindex K (Fintype.equivFin ι) scheme
    obtain ⟨u, v, out, sep⟩ := side_polar_product_count p q w (zeitlinField K Δ inv) form E F D
      (matMul m K) (fun X Y => (h X Y).2.symm)
    have le : separatedRank K m ≤ Fintype.card ι + Fintype.card ι := by
      apply Nat.sInf_le
      exact ⟨Fin (Fintype.card ι) ⊕ Fin (Fintype.card ι), inferInstance, by simp, ⟨u, v, out, sep⟩⟩
    simpa only [two_mul, hcard] using le
  · obtain ⟨ι, hι, hcard, scheme⟩ := Nat.sInf_mem ⟨_, separatedRank_nonempty K N⟩
    letI : Fintype ι := hι
    change Fintype.card ι = separatedRank K N at hcard
    have le : quadraticCount K (zeitlinField K Δ inv) ≤ Fintype.card ι + Fintype.card ι := by
      apply Nat.sInf_le
      exact ⟨ι ⊕ ι, inferInstance, by simp, zeitlin_upper K Δ inv scheme⟩
    simpa only [two_mul, hcard] using le

/-- The rank is at least the side: `n ≤ R(MM n)`. -/
theorem separated_side_le_rank [StrongRankCondition K] (n : ℕ) : n ≤ separatedRank K n := by
  classical
  obtain ⟨ι, hι, hcard, u, v, w, law⟩ := Nat.sInf_mem ⟨_, separatedRank_nonempty K n⟩
  letI : Fintype ι := hι
  change Fintype.card ι = separatedRank K n at hcard
  have inj : Function.Injective (LinearMap.pi u) := by
    apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro A ha
    change (fun i => u i A) = (0 : ι → K) at ha
    have hz (i) : u i A = 0 := congrFun ha i
    simpa [matMul, hz] using law A 1
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  simp [Module.finrank_matrix, Module.finrank_fintype_fun_eq_card] at dim
  exact (le_trans (Nat.le_mul_self n) dim).trans_eq hcard

end Cost

section Real

/-- **Theorem A (iii)** (`thm:A`, arithmetic implication): for a family on fixed real
modules, the eventual half-side lower bound and full-side upper bound imply
`log L(Q_N) / log N → ω` when `log R(MM n) / log n → ω`.

For `N`-indexed matrix families whose ambient spaces vary with `N` (`Q : ∀ N, V N → W N`),
see the canonical dependent-module squeeze `Unification.BracketReductions.family_exponent_omega`
(and its ring-polymorphic version `Unification.BracketReductions.family_exponent_omega_over`
together with the unconditional torus applications `centered_torus_exponent_omega` and
`doubleComm_torus_exponent_omega`). -/
theorem zeitlin_exponent {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (Q : ℕ → V → W) (ω : ℝ) (hω : 0 < ω)
    (exponent : Tendsto (fun n : ℕ => Real.log ((separatedRank ℝ n : ℕ) : ℝ) / Real.log n) atTop (𝓝 ω))
    (low : ∀ᶠ N in atTop, separatedRank ℝ (N/2) ≤ 2 * quadraticCount ℝ (Q N))
    (up : ∀ᶠ N in atTop, quadraticCount ℝ (Q N) ≤ 2 * separatedRank ℝ N) :
    Tendsto (fun N : ℕ => Real.log ((quadraticCount ℝ (Q N) : ℕ) : ℝ) / Real.log N) atTop (𝓝 ω) := by
  have halfInf : Tendsto (fun N : ℕ => N/2) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨2*b, fun a ha => by omega⟩
  have composed : Tendsto (fun N : ℕ =>
      Real.log ((separatedRank ℝ (N/2) : ℕ) : ℝ) / Real.log ((N/2 : ℕ) : ℝ)) atTop (𝓝 ω) :=
    exponent.comp halfInf
  have logInf : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have small (c : ℝ) : Tendsto (fun N : ℕ => c / Real.log (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop logInf
  have ratio : Tendsto (fun N : ℕ => Real.log ((N/2 : ℕ) : ℝ) / Real.log (N : ℝ)) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun N : ℕ => 1 - Real.log 4 / Real.log (N : ℝ)) (h := fun _ : ℕ => (1 : ℝ))
      (by simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub (small (Real.log 4)))
      tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop 4] with N hN
      have npos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have e : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have quarter : (N : ℝ) / 4 ≤ ((N/2 : ℕ) : ℝ) := by
        apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
        exact_mod_cast (by omega : N ≤ (N/2) * 4)
      have hlog : Real.log (N : ℝ) - Real.log 4 ≤ Real.log ((N/2 : ℕ) : ℝ) := by
        rw [← Real.log_div npos.ne' (by norm_num : (4 : ℝ) ≠ 0)]
        exact Real.log_le_log (div_pos npos (by norm_num)) quarter
      calc
        1 - Real.log 4 / Real.log (N : ℝ) =
            (Real.log (N : ℝ) - Real.log 4) / Real.log (N : ℝ) := by
          rw [sub_div, div_self e.ne']
        _ ≤ Real.log ((N/2 : ℕ) : ℝ) / Real.log (N : ℝ) :=
          div_le_div_of_nonneg_right hlog e.le
    · filter_upwards [eventually_ge_atTop 4] with N hN
      have e : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      calc
        Real.log ((N/2 : ℕ) : ℝ) / Real.log (N : ℝ) ≤ Real.log (N : ℝ) / Real.log (N : ℝ) :=
          div_le_div_of_nonneg_right
            (Real.log_le_log (by exact_mod_cast (by omega : 0 < N/2))
              (by exact_mod_cast Nat.div_le_self N 2)) e.le
        _ = 1 := div_self e.ne'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun N : ℕ =>
      (Real.log ((separatedRank ℝ (N/2) : ℕ) : ℝ) / Real.log ((N/2 : ℕ) : ℝ)) *
        (Real.log ((N/2 : ℕ) : ℝ) / Real.log (N : ℝ)) - Real.log 2 / Real.log (N : ℝ))
    (h := fun N : ℕ =>
      Real.log ((separatedRank ℝ N : ℕ) : ℝ) / Real.log (N : ℝ) + Real.log 2 / Real.log (N : ℝ))
    (by simpa only [mul_one, sub_zero] using (composed.mul ratio).sub (small (Real.log 2)))
    (by simpa only [add_zero] using exponent.add (small (Real.log 2)))
  · filter_upwards [low, eventually_ge_atTop 4] with N hl hN
    have hr := separated_side_le_rank ℝ (N/2)
    have e : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have n1 : (1 : ℝ) < ((N/2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < N/2)
    have lpos : 0 < ((quadraticCount ℝ (Q N) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < quadraticCount ℝ (Q N))
    have hmnz : Real.log ((N/2 : ℕ) : ℝ) ≠ 0 := (Real.log_pos n1).ne'
    have hl' : ((separatedRank ℝ (N/2) : ℕ) : ℝ) ≤ 2 * ((quadraticCount ℝ (Q N) : ℕ) : ℝ) := by
      exact_mod_cast hl
    have rpos : 0 < ((separatedRank ℝ (N/2) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < separatedRank ℝ (N/2))
    have step := Real.log_le_log rpos hl'
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) lpos.ne'] at step
    have hlog : Real.log ((separatedRank ℝ (N/2) : ℕ) : ℝ) - Real.log 2 ≤
        Real.log ((quadraticCount ℝ (Q N) : ℕ) : ℝ) := by linarith
    have ident : (Real.log ((separatedRank ℝ (N/2) : ℕ) : ℝ) / Real.log ((N/2 : ℕ) : ℝ)) *
        (Real.log ((N/2 : ℕ) : ℝ) / Real.log (N : ℝ)) =
        Real.log ((separatedRank ℝ (N/2) : ℕ) : ℝ) / Real.log (N : ℝ) := by
      field_simp [hmnz, e.ne'] <;> ring
    show (Real.log ((separatedRank ℝ (N/2) : ℕ) : ℝ) / Real.log ((N/2 : ℕ) : ℝ)) *
        (Real.log ((N/2 : ℕ) : ℝ) / Real.log (N : ℝ)) - Real.log 2 / Real.log (N : ℝ) ≤
      Real.log ((quadraticCount ℝ (Q N) : ℕ) : ℝ) / Real.log (N : ℝ)
    rw [ident, ← sub_div]
    exact div_le_div_of_nonneg_right hlog e.le
  · filter_upwards [up, low, eventually_ge_atTop 4] with N hu hl hN
    have hr := separated_side_le_rank ℝ N
    have hrHalf := separated_side_le_rank ℝ (N/2)
    have e : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have rpos : 0 < ((separatedRank ℝ N : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < separatedRank ℝ N)
    have lpos : 0 < ((quadraticCount ℝ (Q N) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < quadraticCount ℝ (Q N))
    have hu' : ((quadraticCount ℝ (Q N) : ℕ) : ℝ) ≤ 2 * ((separatedRank ℝ N : ℕ) : ℝ) := by
      exact_mod_cast hu
    have step := Real.log_le_log lpos hu'
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) rpos.ne'] at step
    have hlog : Real.log ((quadraticCount ℝ (Q N) : ℕ) : ℝ) ≤
        Real.log ((separatedRank ℝ N : ℕ) : ℝ) + Real.log 2 := by linarith
    show Real.log ((quadraticCount ℝ (Q N) : ℕ) : ℝ) / Real.log (N : ℝ) ≤
      Real.log ((separatedRank ℝ N : ℕ) : ℝ) / Real.log (N : ℝ) + Real.log 2 / Real.log (N : ℝ)
    rw [← add_div]
    exact div_le_div_of_nonneg_right hlog e.le

/-- The upper reduction with a power bound: if the side-`n` product costs at most
`C n^ω` multiplications for `n ≥ 1`, the field at side `N` costs at most `2 C N^ω`.
This is the first half of `thm:A` (ii) with its constant made explicit. -/
theorem zeitlin_upper_power {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (Q : ℕ → V → W) (C ω : ℝ)
    (rankBound : ∀ n : ℕ, 1 ≤ n → ((separatedRank ℝ n : ℕ) : ℝ) ≤ C * (n : ℝ)^ω)
    {N : ℕ} (hN : 1 ≤ N) (up : quadraticCount ℝ (Q N) ≤ 2 * separatedRank ℝ N) :
    ((quadraticCount ℝ (Q N) : ℕ) : ℝ) ≤ 2 * C * (N : ℝ)^ω := by
  have h := rankBound N hN
  have h' : ((quadraticCount ℝ (Q N) : ℕ) : ℝ) ≤ 2 * ((separatedRank ℝ N : ℕ) : ℝ) := by
    exact_mod_cast up
  linarith

/-- **Corollary A** (`cor:A`, first half): if `R(MM n) ≥ n^{9/4}` for all `n ≥ 2`
(the note assumes this of the border rank, which is at most the rank; that comparison is
not formalised), then `L(Q_N) ≥ ½ ⌊N/3⌋^{9/4}` for `N ≥ 6`. The side here is the larger
one of Proposition `prop:half`, `⌊N/2⌋`, which contains the corollary's `⌊N/3⌋`.
The exponent transfer at `ω = 9/4` is an instance of `zeitlin_exponent`. -/
theorem zeitlin_corollary_A {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (Q : ℕ → V → W)
    (rankLower : ∀ n : ℕ, 2 ≤ n → ((n : ℝ))^(9/4 : ℝ) ≤ ((separatedRank ℝ n : ℕ) : ℝ))
    {N : ℕ} (hN : 6 ≤ N) (low : separatedRank ℝ (N/2) ≤ 2 * quadraticCount ℝ (Q N)) :
    (1/2 : ℝ) * (((N/3 : ℕ) : ℝ))^(9/4 : ℝ) ≤ ((quadraticCount ℝ (Q N) : ℕ) : ℝ) := by
  have hk : 2 ≤ N/2 := by omega
  have hkm : N/3 ≤ N/2 := by omega
  have h := rankLower (N/2) hk
  have mono : (((N/3 : ℕ) : ℝ))^(9/4 : ℝ) ≤ (((N/2 : ℕ) : ℝ))^(9/4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hkm) (by norm_num)
  have hl : ((separatedRank ℝ (N/2) : ℕ) : ℝ) ≤ 2 * ((quadraticCount ℝ (Q N) : ℕ) : ℝ) := by
    exact_mod_cast low
  linarith

end Real

section Odd

/-- **Theorem A (i),(ii)** for the torus Laplacian at odd size `N = 2m+1`, in the
coordinate form `localLaplacian a (-1) (-1)` used by the library (Proposition
`prop:half` (a)); the side is `m = ⌊N/2⌋`. Both parts, with `InverseModScalars` as the
named hypothesis. -/
theorem odd_torus_hardness {K : Type*} [Field K] {m : ℕ} (a : Square (2*m+1) K)
    (inv : Square (2*m+1) K →ₗ[K] Square (2*m+1) K)
    (inverse : InverseModScalars K (localLaplacian a (of fun _ _ => -1) (of fun _ _ => -1)) inv) :
    Hardness K (localLaplacian a (of fun _ _ => -1) (of fun _ _ => -1)) inv ((2*m+1)/2) := by
  rw [show (2*m+1)/2 = m by omega]
  have lift : Nonempty (SideLift (localLaplacian a (of fun _ _ => -1) (of fun _ _ => -1)) evenRow oddRow) :=
    odd_torus_half_side a
  exact zeitlin_hardness K _ _ evenRow oddRow
    (fun i j h => by
      have hv := congrArg Fin.val h
      simp [evenRow, oddRow] at hv
      omega)
    (fun x y h => by
      have hv := congrArg Fin.val h
      simp [oddRow] at hv
      exact Fin.ext (by omega))
    lift.some inverse

/-- **Theorem A (i),(ii)** for the Hoppe–Yau Laplacian at odd size `N = 2m+1`, in the
three-term form `localLaplacian` with the spin ladder coefficients used by the library
(Proposition `prop:half` (a)); the side is `m = ⌊N/2⌋`. Both parts, with
`InverseModScalars` as the named hypothesis. -/
theorem odd_sphere_hardness {m : ℕ} (a minus : Square (2*m+1) ℂ)
    (inv : Square (2*m+1) ℂ →ₗ[ℂ] Square (2*m+1) ℂ)
    (inverse : InverseModScalars ℂ
      (localLaplacian a (of fun i j => -((sphereLadder i * sphereLadder j : ℝ) : ℂ)) minus) inv) :
    Hardness ℂ (localLaplacian a (of fun i j => -((sphereLadder i * sphereLadder j : ℝ) : ℂ)) minus)
      inv ((2*m+1)/2) := by
  rw [show (2*m+1)/2 = m by omega]
  have lift : Nonempty (SideLift
      (localLaplacian a (of fun i j => -((sphereLadder i * sphereLadder j : ℝ) : ℂ)) minus)
      evenRow oddRow) := odd_sphere_complex_half_side a minus
  exact zeitlin_hardness _ _ _ evenRow oddRow
    (fun i j h => by
      have hv := congrArg Fin.val h
      simp [evenRow, oddRow] at hv
      omega)
    (fun x y h => by
      have hv := congrArg Fin.val h
      simp [oddRow] at hv
      exact Fin.ext (by omega))
    lift.some inverse

/-- **Theorem A (i),(ii)** for Zeitlin's torus Laplacian (symbol `a² + b²`) at odd size
`N = 2m+1`, for any two disjoint index sets (Proposition `prop:half` (b)); the side is
`m = ⌊N/2⌋`. Both parts, with `InverseModScalars` as the named hypothesis.

At the `Unification` layer, `InverseModScalars` is discharged unconditionally by
`Unification.CenteredKernel.centeredLaplacian_exists_inverseModScalars` and packaged in
`Unification.BracketReductions.odd_centered_torus_hardness`. -/
theorem odd_zeitlin_hardness {m : ℕ} (ζ : ℂ) (hz : IsPrimitiveRoot ζ (2*m+1))
    (I J : Fin m ↪ Fin (2*m+1)) (apart : ∀ i j, I i ≠ J j)
    (inv : Square (2*m+1) ℂ →ₗ[ℂ] Square (2*m+1) ℂ)
    (inverse : InverseModScalars ℂ (centeredLaplacian (2*m+1) ζ) inv) :
    Hardness ℂ (centeredLaplacian (2*m+1) ζ) inv ((2*m+1)/2) := by
  rw [show (2*m+1)/2 = m by omega]
  have lift : Nonempty (SideLift (centeredLaplacian (2*m+1) ζ)
      (fun i => (I : Fin m → Fin (2*m+1)) i) (fun j => (J : Fin m → Fin (2*m+1)) j)) :=
    odd_centered_half_side m ζ hz I J
  exact zeitlin_hardness _ _ _ (fun i => (I : Fin m → Fin (2*m+1)) i)
    (fun j => (J : Fin m → Fin (2*m+1)) j) apart J.injective lift.some inverse

end Odd

section Even

/-- **Theorem A (i),(ii)** for Zeitlin's torus Laplacian (symbol `a² + b²`) at even size
`N = 2m`, on the two consecutive halves (Proposition `prop:half` (c)); the side is
`m = ⌊N/2⌋`. Both parts, with `InverseModScalars` as the named hypothesis.

At the `Unification` layer, `InverseModScalars` is discharged unconditionally by
`Unification.CenteredKernel.centeredLaplacian_exists_inverseModScalars` and packaged in
`Unification.BracketReductions.even_centered_torus_hardness`. -/
theorem even_zeitlin_hardness {m : ℕ} [NeZero m]
    (inv : Square (2*m) ℂ →ₗ[ℂ] Square (2*m) ℂ)
    (inverse : InverseModScalars ℂ
      (centeredLaplacian (2*m) (Complex.exp (2*Real.pi*Complex.I / (2*m:ℕ)))) inv) :
    Hardness ℂ (centeredLaplacian (2*m) (Complex.exp (2*Real.pi*Complex.I / (2*m:ℕ)))) inv ((2*m)/2) := by
  rw [show (2*m)/2 = m by omega]
  have lift : Nonempty (SideLift (centeredLaplacian (2*m) (Complex.exp (2*Real.pi*Complex.I / (2*m:ℕ))))
      (fun i => (firstHalf m : Fin m → Fin (2*m)) i) (fun j => (secondHalf m : Fin m → Fin (2*m)) j)) :=
    even_centered_half_side m
  exact zeitlin_hardness _ _ _ (fun i => (firstHalf m : Fin m → Fin (2*m)) i)
    (fun j => (secondHalf m : Fin m → Fin (2*m)) j)
    (fun i j h => by
      have hv := congrArg Fin.val h
      change i.val = m + j.val at hv
      have hi := i.isLt
      omega)
    (fun x y h => (secondHalf m).injective h)
    lift.some inverse

/-- The odd standard index family is injective. -/
theorem parity_odd_injective {K : Type*} [Field K] {m : ℕ} [NeZero m] :
    Function.Injective (fun r : ZMod m => parityIndex true r) := by
  intro x y h
  have hv := congrArg Fin.val h
  change 2 * x.val + 1 = 2 * y.val + 1 at hv
  exact ZMod.val_injective m (by omega)

/-- **Theorem A (i),(ii)** for the torus Laplacian in the standard basis at size
`N = 2m` with `m` odd, in the coordinate form `localLaplacian a (-1) (-1)` used by the
library (Proposition `prop:half` (d), `N ≡ 2 mod 4`); the side is `m = ⌊N/2⌋`.
Both parts, with `InverseModScalars` as the named hypothesis. -/
theorem even_standard_torus_hardness {K : Type*} [Field K] [CharZero K] {m : ℕ} [NeZero m]
    (odd : Odd m) (a : Square (2*m) K)
    (inv : Square (2*m) K →ₗ[K] Square (2*m) K)
    (inverse : InverseModScalars K (localLaplacian a (fun _ _ => -1) (fun _ _ => -1)) inv) :
    Hardness K (localLaplacian a (fun _ _ => -1) (fun _ _ => -1)) inv ((2*m)/2) := by
  rw [show (2*m)/2 = m by omega]
  have lift : Nonempty (SideLift (localLaplacian a (fun _ _ => -1) (fun _ _ => -1))
      (fun i => parityIndex false (ZMod.finEquiv m i)) (fun j => parityIndex true (ZMod.finEquiv m j))) :=
    even_standard_torus_half_side odd a
  exact zeitlin_hardness _ _ _ (fun i => parityIndex false (ZMod.finEquiv m i))
    (fun j => parityIndex true (ZMod.finEquiv m j))
    (fun i j h => by
      have hv := congrArg Fin.val h
      simp [parityIndex] at hv
      omega)
    ((parity_odd_injective (K := K) (m := m)).comp (ZMod.finEquiv m).injective)
    lift.some inverse

/-- The stencil that the four conjugations of the torus Laplacian with clock
`U = diag (q^i)` give (`weyl_conjugation_stencil`). -/
def twistedStencil {K : Type*} [CommRing K] [Div K] {N : ℕ} [NeZero N] (q : K) (a : Square N K) :
    Square N K →ₗ[K] Square N K :=
  localLaplacian a (fun i j => -(1+q^j.val/q^i.val)) (fun i j => -(1+q^i.val/q^j.val))

/-- **Theorem A (i),(ii)** for the torus Laplacian with clock `U = diag (q^i)`,
`q` a primitive `2m`-th root, at size `N = 2m` with `m` even (Proposition `prop:half`
(d), `4 ∣ N`); the side is `m = ⌊N/2⌋`. Both parts, with `InverseModScalars` as the
named hypothesis. -/
theorem twisted_torus_hardness {K : Type*} [Field K] [CharZero K] {m : ℕ} [NeZero m]
    (even : Even m) {q : K} (root : IsPrimitiveRoot q (2*m)) (a : Square (2*m) K)
    (inv : Square (2*m) K →ₗ[K] Square (2*m) K)
    (inverse : InverseModScalars K (twistedStencil q a) inv) :
    Hardness K (twistedStencil q a) inv ((2*m)/2) := by
  rw [show (2*m)/2 = m by omega]
  have lift : Nonempty (SideLift (twistedStencil q a)
      (fun i => parityIndex false (ZMod.finEquiv m i)) (fun j => parityIndex true (ZMod.finEquiv m j))) := by
    simpa only [twistedStencil] using twisted_torus_half_side even root a
  exact zeitlin_hardness _ _ _ (fun i => parityIndex false (ZMod.finEquiv m i))
    (fun j => parityIndex true (ZMod.finEquiv m j))
    (fun i j h => by
      have hv := congrArg Fin.val h
      simp [parityIndex] at hv
      omega)
    ((parity_odd_injective (K := K) (m := m)).comp (ZMod.finEquiv m).injective)
    lift.some inverse

/-- **Theorem A (i),(ii)** in the block coordinates of Proposition `prop:half` (e), at
even size `N = 2m ≥ 4`. The witness is `sphereCasimir 0 0` for a cyclic perturbation
parameter outside a finite set. Given `InverseModScalars` for this operator, the field
carries the side-`m` product and satisfies both cost bounds. -/
theorem even_sphere_hardness {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : 2 ≤ m) :
    ∃ Δ : Square (m+m) K →ₗ[K] Square (m+m) K, ∀ inv : Square (m+m) K →ₗ[K] Square (m+m) K,
      InverseModScalars K Δ inv → Hardness K Δ inv ((m+m)/2) := by
  have ht : Function.Injective (fun i : Fin m => (i.val : K)) := by
    intro x y h
    exact Fin.ext (Nat.cast_injective h)
  obtain ⟨E, hE, hz⟩ := even_sphere_cyclic_half_side (fun i : Fin m => (i.val : K)) ht hm
  letI : Infinite K := Infinite.of_injective (fun n : ℕ => (n : K)) Nat.cast_injective
  obtain ⟨z, hz0⟩ := ((Set.infinite_univ (α := K)).sdiff hE).nonempty
  have hz' : z ∉ E := hz0.2
  refine ⟨sphereCasimir 0 0
    (perturbedSpin (fun i : Fin m => (i.val : K)) (finRotate m) (spinRaise (2*(m:K)-1)) z)
    (perturbedSpin (fun i : Fin m => (i.val : K)) (finRotate m) spinLower z)
    (perturbedSpin (fun i : Fin m => (i.val : K)) (finRotate m) (spinCartan (2*(m:K)-1)) z),
    fun inv hi => ?_⟩
  rw [show (m+m)/2 = m by omega]
  have lift := hz z hz' 0 0
  exact zeitlin_hardness _ _ _ (fun i => finSumFinEquiv (Sum.inl i)) (fun j => finSumFinEquiv (Sum.inr j))
    (fun i j h => by
      have hv := finSumFinEquiv.injective h
      simp at hv)
    ((finSumFinEquiv (m := m) (n := m)).injective.comp Sum.inr_injective)
    lift.some hi

end Even

end Whole
