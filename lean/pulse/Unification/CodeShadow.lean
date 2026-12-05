import Whole.SeparatingTest
import Whole.CutsVsWhole
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Code-Forming Shadow Layer and Resistance to Decoherence

This module formalizes how a high-dimensional whole with nonzero triangle content
(measured by the separating-test commutator `S(W) = M₁ adj(M₀) M₂ - M₂ adj(M₀) M₁`
from `Whole/SeparatingTest.lean`) resists decoherence when bound to a low-dimensional,
rate-independent code-forming layer (Hypothesis H2).

## Physical Hypotheses (entered as explicit structures / parameters)
- **H1 (Whole upstream of spacetime):** A system's law carries triangle content,
  witnessed by `HasTriangleContent W` (`separatingTest (W 0) (W 1) (W 2) ≠ 0`).
- **H2 (Code-forming layer):** A linear surjection `code : State →ₗ[ℝ] Shadow` onto a
  `k`-dimensional space that is rate-independent (invariant under all strictly monotone
  time reparametrisations of trajectories). We prove that rate-independence holds
  automatically for any map applied pointwise to states (explaining why codes are
  timeless) and contrast it with clock-rate derivatives.
- **Landauer's principle (Landauer 1961):** Each written record cell incurs a strictly
  positive thermodynamic heat cost `cost_per_cell > 0` (`Registrar`).
- **Asymptotic `9/4` scaling (`NineFourthsScaling`):** Optional scaling hypothesis
  `r(n) ≥ C * n^(9/4)` (excess `1/4` over the `n^2` cut) yielding eventual separation
  from both fixed-dimension and cut-sized shadows.

## Main Results
- **(D1) Cost bounds:** `shadow_registration_cost_le`, `separated_registration_cost_ge`,
  `triangle_registration_cost_gt_cut`, `nineFourths_registration_cost_ge`,
  `nineFourths_beats_cut_shadow`, `nineFourths_beats_fixed_shadow`.
- **(D2) Survival of the whole:** `whole_survives_shadow_step`,
  `whole_survives_tensor_shadow_registration`, `exists_readout_whole_survives`.
- **(D3) Decoherence destroys the whole:** `decoherence_erases_triangleContent_exact`,
  `decoherence_erases_triangleContent`, `shadow_vs_decoherence_contrast`.
- **(D4) Package theorem:** `intelligence_resists_decoherence`,
  `intelligence_resists_decoherence_of_cut`.
-/

namespace Unification.CodeShadow

open Matrix Filter Module LinearMap
open scoped Topology TensorProduct

/-! ### Section 1: Wholes, Trilinear Laws, Separating Test, and Border Rank -/

/-- A three-slice presentation of a bilinear/trilinear law with square slices of side
`Fintype.card ι`, matching the slice triples of `Whole/SeparatingTest.lean`. -/
abbrev SliceTriple (ι R : Type*) := Fin 3 → Matrix ι ι R

/-- The separating-test commutator `S(W) = W₁ adj(W₀) W₂ - W₂ adj(W₀) W₁` of a slice triple. -/
def triangleObstruction {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (W : SliceTriple ι R) : Matrix ι ι R :=
  Whole.separatingTest (W 0) (W 1) (W 2)

/-- Hypothesis H1 predicate: the whole carries genuine triangle content, witnessed by a
nonzero separating-test commutator `S(W) ≠ 0`. -/
def HasTriangleContent {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (W : SliceTriple ι R) : Prop :=
  triangleObstruction W ≠ 0

/-- Three probe slices of a trilinear law `T : A →ₗ[R] (ι → R) →ₗ[R] (ι → R) →ₗ[R] R`
evaluated at probe inputs `a : Fin 3 → A`. -/
def lawSlices {A ι R : Type*} [DecidableEq ι] [CommRing R] [AddCommGroup A] [Module R A]
    (T : A →ₗ[R] (ι → R) →ₗ[R] (ι → R) →ₗ[R] R) (a : Fin 3 → A) : SliceTriple ι R :=
  fun i p q => T (a i) (Pi.single p 1) (Pi.single q 1)

/-- A trilinear law `T` has separated-product (tensor) rank at most `r` if it is a sum of
`r` rank-one trilinear functionals `α_s(x) * β_s(y) * γ_s(z)`. -/
def HasTrilinearRankLe {A ι R : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (r : ℕ) (T : A →ₗ[R] (ι → R) →ₗ[R] (ι → R) →ₗ[R] R) : Prop :=
  ∃ (α : Fin r → A →ₗ[R] R) (β γ : Fin r → (ι → R) →ₗ[R] R),
    ∀ x y z, T x y z = ∑ s : Fin r, α s x * β s y * γ s z

/-- A slice triple `W` has exact separated-product rank at most `r` if it decomposes as a
sum of `r` rank-one product terms `a_s(i) * u_s(p) * v_s(q)`. -/
def HasProductRankLe {ι R : Type*} [CommRing R] (r : ℕ) (W : SliceTriple ι R) : Prop :=
  ∃ (a : Fin 3 → Fin r → R) (u v : Fin r → ι → R),
    ∀ i p q, W i p q = ∑ s : Fin r, a i s * u s p * v s q

/-- A slice triple `W` has border rank at most `r` if it is an entrywise limit of slice
triples of exact separated-product rank at most `r`. -/
def HasBorderRankLe {ι R : Type*} [CommRing R] [TopologicalSpace R]
    (r : ℕ) (W : SliceTriple ι R) : Prop :=
  ∃ Wseq : ℕ → SliceTriple ι R,
    (∀ k, HasProductRankLe r (Wseq k)) ∧
    (∀ i p q, Tendsto (fun k => Wseq k i p q) atTop (𝓝 (W i p q)))

/-- Exact border rank of a slice triple `W`: `r` is the least natural number such that
`HasBorderRankLe r W`. -/
def IsBorderRank {ι R : Type*} [CommRing R] [TopologicalSpace R]
    (W : SliceTriple ι R) (r : ℕ) : Prop :=
  HasBorderRankLe r W ∧ ∀ m, HasBorderRankLe m W → r ≤ m

/-- Padding a sum over `Fin r` with zeros to a sum over `Fin c` for `r ≤ c`. -/
private theorem sum_fin_pad {R : Type*} [AddCommMonoid R] {r c : ℕ} (hrc : r ≤ c)
    (f : Fin r → R) :
    (∑ m : Fin c, if h : m.val < r then f ⟨m.val, h⟩ else 0) = ∑ s : Fin r, f s := by
  let g : Fin c → R := fun m => if h : m.val < r then f ⟨m.val, h⟩ else 0
  have himg : (∑ s : Fin r, f s) = ∑ m ∈ Finset.univ.image (Fin.castLE hrc), g m := by
    rw [Finset.sum_image (fun x _ y _ hxy => Fin.castLE_injective hrc hxy)]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [g, s.isLt]
  rw [himg]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_
  have hnot : ¬ m.val < r := by
    intro hlt
    apply hm
    exact Finset.mem_image.mpr ⟨⟨m.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  simp [g, hnot]

/-- Any three slices of a trilinear law of separated-product rank at most `r` inherit
separated-product rank at most `r`. -/
theorem hasProductRankLe_lawSlices {A ι R : Type*} [DecidableEq ι] [CommRing R]
    [AddCommGroup A] [Module R A] {r : ℕ}
    {T : A →ₗ[R] (ι → R) →ₗ[R] (ι → R) →ₗ[R] R}
    (hT : HasTrilinearRankLe r T) (a : Fin 3 → A) :
    HasProductRankLe r (lawSlices T a) := by
  rcases hT with ⟨α, β, γ, hEq⟩
  refine ⟨fun i s => α s (a i), fun s p => β s (Pi.single p 1),
    fun s q => γ s (Pi.single q 1), fun i p q => ?_⟩
  exact hEq (a i) (Pi.single p 1) (Pi.single q 1)

/-- Separated-product rank is monotone in the upper bound `r`. -/
theorem hasProductRankLe_mono {ι R : Type*} [CommRing R] {r₁ r₂ : ℕ} (h : r₁ ≤ r₂)
    {W : SliceTriple ι R} (hW : HasProductRankLe r₁ W) :
    HasProductRankLe r₂ W := by
  rcases hW with ⟨a, u, v, hEq⟩
  refine ⟨fun i s => if hs : s.val < r₁ then a i ⟨s.val, hs⟩ else 0,
    fun s p => if hs : s.val < r₁ then u ⟨s.val, hs⟩ p else 0,
    fun s q => if hs : s.val < r₁ then v ⟨s.val, hs⟩ q else 0,
    fun i p q => ?_⟩
  rw [hEq i p q]
  have hterm : (∑ s : Fin r₂,
      (if hs : s.val < r₁ then a i ⟨s.val, hs⟩ else 0) *
      (if hs : s.val < r₁ then u ⟨s.val, hs⟩ p else 0) *
      (if hs : s.val < r₁ then v ⟨s.val, hs⟩ q else 0)) =
      ∑ s : Fin r₂, if hs : s.val < r₁ then
        a i ⟨s.val, hs⟩ * u ⟨s.val, hs⟩ p * v ⟨s.val, hs⟩ q else 0 := by
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> simp
  rw [hterm]
  exact (sum_fin_pad h (fun s => a i s * u s p * v s q)).symm

/-- Exact separated-product rank at most `r` implies border rank at most `r`. -/
theorem hasBorderRankLe_of_productRankLe {ι R : Type*} [CommRing R] [TopologicalSpace R]
    {r : ℕ} {W : SliceTriple ι R} (hW : HasProductRankLe r W) :
    HasBorderRankLe r W :=
  ⟨fun _ => W, fun _ => hW, fun _ _ _ => tendsto_const_nhds⟩

/-- Border rank is monotone in the upper bound `r`. -/
theorem hasBorderRankLe_mono {ι R : Type*} [CommRing R] [TopologicalSpace R]
    {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) {W : SliceTriple ι R} (hW : HasBorderRankLe r₁ W) :
    HasBorderRankLe r₂ W := by
  rcases hW with ⟨Wseq, hseq, hlim⟩
  exact ⟨Wseq, fun k => hasProductRankLe_mono h (hseq k), hlim⟩

/-- Every slice triple of exact separated-product rank `r ≤ Fintype.card ι` (at most the
slice side) is simultaneously diagonalizable as `U * diagonal (d i) * V` by padding with
zeros to square matrices of size `Fintype.card ι`. -/
theorem productRankLe_imp_simultaneous_diagonal {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] {r : ℕ} {W : SliceTriple ι R}
    (hW : HasProductRankLe r W) (hr : r ≤ Fintype.card ι) :
    ∃ (U V : Matrix ι ι R) (d : Fin 3 → ι → R),
      ∀ i, W i = U * diagonal (d i) * V := by
  rcases hW with ⟨a, u, v, hEq⟩
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let U : Matrix ι ι R := Matrix.of fun p t =>
    if ht : (e t).val < r then u ⟨(e t).val, ht⟩ p else 0
  let V : Matrix ι ι R := Matrix.of fun t q =>
    if ht : (e t).val < r then v ⟨(e t).val, ht⟩ q else 0
  let d : Fin 3 → ι → R := fun i t =>
    if ht : (e t).val < r then a i ⟨(e t).val, ht⟩ else 0
  refine ⟨U, V, d, fun i => ?_⟩
  ext p q
  rw [hEq i p q, Matrix.mul_apply]
  have hmul : (∑ t : ι, (U * diagonal (d i)) p t * V t q) =
      ∑ t : ι, U p t * d i t * V t q := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.mul_diagonal]
  rw [hmul]
  have hreindex : (∑ t : ι, U p t * d i t * V t q) =
      ∑ m : Fin (Fintype.card ι),
        if hm : m.val < r then a i ⟨m.val, hm⟩ * u ⟨m.val, hm⟩ p * v ⟨m.val, hm⟩ q else 0 := by
    refine Fintype.sum_equiv e _ _ fun t => ?_
    dsimp [U, V, d]
    split_ifs <;> ring
  rw [hreindex]
  exact (sum_fin_pad hr (fun s => a i s * u s p * v s q)).symm

/-- Any slice triple of exact separated-product rank at most the slice side `Fintype.card ι`
has vanishing separating-test commutator `S(W) = 0`. -/
theorem separatingTest_eq_zero_of_productRankLe {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] {r : ℕ} {W : SliceTriple ι R}
    (hW : HasProductRankLe r W) (hr : r ≤ Fintype.card ι) :
    triangleObstruction W = 0 := by
  obtain ⟨U, V, d, hdiag⟩ := productRankLe_imp_simultaneous_diagonal hW hr
  exact Whole.separatingTest_simultaneous_diagonal U V d W hdiag

/-- Over any Hausdorff topological commutative ring (in particular `ℝ`), any slice triple
of border rank at most the slice side `Fintype.card ι` has vanishing separating test `S = 0`. -/
theorem separatingTest_eq_zero_of_borderRankLe {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    {r : ℕ} {W : SliceTriple ι R}
    (hW : HasBorderRankLe r W) (hr : r ≤ Fintype.card ι) :
    triangleObstruction W = 0 := by
  rcases hW with ⟨Wseq, hseq, hlim⟩
  have hdiag : ∀ k, ∃ (U V : Matrix ι ι R) (d : Fin 3 → ι → R),
      ∀ i, Wseq k i = U * diagonal (d i) * V :=
    fun k => productRankLe_imp_simultaneous_diagonal (hseq k) hr
  choose U V d hUVd using hdiag
  exact Whole.separatingTest_limit U V d Wseq W hUVd hlim

/-- Contrapositive (from H1): if a whole carries triangle content (`S(W) ≠ 0`), then every
border-rank decomposition of `W` requires strictly more separated products than the slice
side (`Fintype.card ι + 1 ≤ r`). -/
theorem borderRank_gt_cut_of_triangleContent {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    {W : SliceTriple ι R} (hW : HasTriangleContent W)
    {r : ℕ} (hr : HasBorderRankLe r W) :
    Fintype.card ι + 1 ≤ r := by
  by_contra hlt
  have hle : r ≤ Fintype.card ι := by omega
  exact hW (separatingTest_eq_zero_of_borderRankLe hr hle)

/-- Concrete witness from `Whole/SeparatingTest.lean`: the `4 × 4` left-multiplication
slice triple `(L I, L E₁₂, L E₂₁)` of `2 × 2` matrix multiplication over `ℝ`. -/
noncomputable def witness2x2 : SliceTriple (Fin 2 × Fin 2) ℝ :=
  ![Whole.leftMulMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ),
    Whole.leftMulMatrix (Matrix.single (0 : Fin 2) 1 (1 : ℝ)),
    Whole.leftMulMatrix (Matrix.single (1 : Fin 2) 0 (1 : ℝ))]

/-- The `2 × 2` matrix-multiplication witness carries triangle content and therefore has
border rank at least `5` (strictly exceeding its cut size `4`). -/
theorem witness_hasTriangleContent_and_borderRank_ge_five :
    HasTriangleContent witness2x2 ∧
    ∀ r, HasBorderRankLe r witness2x2 → 5 ≤ r := by
  have hW : HasTriangleContent witness2x2 :=
    Whole.separatingTest_witness_ne_zero (R := ℝ)
  refine ⟨hW, fun r hr => ?_⟩
  have h := borderRank_gt_cut_of_triangleContent hW hr
  simpa using h

/-! ### Section 2: Landauer Registration Cost and Asymptotic `9/4` Scaling (D1) -/

/-- Thermodynamic registration device governed by Landauer's principle (Landauer 1961):
writing or erasing each record cell dissipates a strictly positive heat `cost_per_cell`. -/
structure Registrar where
  /-- Minimum heat dissipated per written record cell (`k_B T ln 2`, Landauer 1961). -/
  cost_per_cell : ℝ
  /-- Positivity of Landauer's per-cell erasure/registration heat (Landauer 1961). -/
  cost_per_cell_pos : 0 < cost_per_cell

namespace Registrar

/-- Total Landauer heat cost of writing `cells` record cells. -/
def cost (reg : Registrar) (cells : ℕ) : ℝ :=
  reg.cost_per_cell * (cells : ℝ)

theorem cost_nonneg (reg : Registrar) (cells : ℕ) : 0 ≤ reg.cost cells := by
  unfold cost
  have hpos := reg.cost_per_cell_pos
  positivity

theorem cost_mono (reg : Registrar) {a b : ℕ} (h : a ≤ b) :
    reg.cost a ≤ reg.cost b := by
  unfold cost
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (le_of_lt reg.cost_per_cell_pos)

theorem cost_strictMono (reg : Registrar) {a b : ℕ} (h : a < b) :
    reg.cost a < reg.cost b := by
  unfold cost
  exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr h) reg.cost_per_cell_pos

end Registrar

/-- Number of independent record cells written by a linear registration map
`R : State →ₗ[ℝ] Record`, defined as the dimension of its image `LinearMap.range R`. -/
noncomputable def cellsWritten {State Record : Type*}
    [AddCommGroup State] [Module ℝ State]
    [AddCommGroup Record] [Module ℝ Record]
    (R : State →ₗ[ℝ] Record) : ℕ :=
  Module.finrank ℝ (LinearMap.range R)

/-- Asymptotic border-rank scaling hypothesis (`ω = 9/4`, reflecting the paper's excess
`1/4` over the `n^2` cut): a family of wholes of side `n` has border rank `r n` eventually
bounded below by `C * n^(9/4)` with `C > 0`. -/
structure NineFourthsScaling (r : ℕ → ℕ) where
  /-- Positive prefactor in the asymptotic `n^(9/4)` border-rank lower bound. -/
  C : ℝ
  /-- Positivity of the asymptotic prefactor. -/
  C_pos : 0 < C
  /-- Threshold side length above which the `9/4` lower bound holds. -/
  N₀ : ℕ
  /-- Asymptotic lower bound `r(n) ≥ C * n^(9/4)` for all `n ≥ N₀`
  (paper hypothesis: matrix-multiplication exponent `ω = 9/4`, excess `1/4` over cut `n^2`). -/
  lower_bound : ∀ n ≥ N₀, C * (n : ℝ) ^ ((9 : ℝ) / 4) ≤ (r n : ℝ)

/-! ### Section 3: Code-Forming Layer and Timeless Rate-Independence (H2, D1) -/

/-- A time reparametrisation of `ℝ`: a strictly monotone bijection `φ : ℝ → ℝ`. -/
structure TimeReparam where
  /-- Underlying time change `φ : ℝ → ℝ`. -/
  toFun : ℝ → ℝ
  /-- `φ` preserves the direction of time strictly. -/
  strictMono : StrictMono toFun
  /-- `φ` is a bijection on `ℝ`. -/
  bijective : Function.Bijective toFun

instance : CoeFun TimeReparam (fun _ => ℝ → ℝ) where
  coe := TimeReparam.toFun

/-- A state trajectory parameterised by real time `t : ℝ`. -/
abbrev Trajectory (State : Type*) := ℝ → State

/-- Rate-independence of an encoding map `f : State → Shadow`: for every state trajectory
`γ` and every strictly monotone time reparametrisation `φ`, the image set of `f ∘ γ ∘ φ`
equals the image set of `f ∘ γ`. -/
def IsRateIndependent {State Shadow : Type*} (f : State → Shadow) : Prop :=
  ∀ (γ : Trajectory State) (φ : TimeReparam),
    Set.range (f ∘ γ ∘ φ) = Set.range (f ∘ γ)

/-- Any map applied pointwise to states is automatically rate-independent: reparametrising
time by a bijection `φ` permutes the domain of `γ` and therefore leaves `Set.range (f ∘ γ)`
unchanged. This is why pointwise codes are timeless (independent of clock rate). -/
theorem pointwise_rate_independent {State Shadow : Type*} (f : State → Shadow) :
    IsRateIndependent f := by
  intro γ φ
  ext y
  simp only [Set.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨φ t, rfl⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨t, rfl⟩ := φ.bijective.surjective s
    exact ⟨t, rfl⟩

/-- Contrast showing rate-independence is nontrivial: the clock-rate (time derivative)
functional `γ ↦ deriv γ` is NOT invariant under the time reparametrisation `t ↦ 2 * t`. -/
theorem deriv_not_rate_independent :
    ∃ (γ : Trajectory ℝ) (φ : TimeReparam),
      Set.range (deriv (γ ∘ φ)) ≠ Set.range (deriv γ) := by
  let φ : TimeReparam :=
    { toFun := fun t => 2 * t
      strictMono := fun a b hab => by linarith
      bijective :=
        ⟨fun a b hab => by linarith,
         fun y => ⟨y / 2, by ring⟩⟩ }
  refine ⟨id, φ, ?_⟩
  intro hEq
  have h1 : (1 : ℝ) ∈ Set.range (deriv (id : ℝ → ℝ)) := by
    refine ⟨0, ?_⟩
    simp
  rw [← hEq] at h1
  rcases h1 with ⟨t, ht⟩
  have hderiv : deriv ((id : ℝ → ℝ) ∘ φ) t = 2 := by
    have h := (HasDerivAt.const_mul (2 : ℝ) (hasDerivAt_id t)).deriv
    change deriv ((id : ℝ → ℝ) ∘ φ) t = 2 * 1 at h
    linarith
  linarith

/-- Hypothesis H2 (code-forming layer): a linear surjection `code : State →ₗ[ℝ] Shadow`
onto a `k`-dimensional shadow space, together with rate-independence of encoded
trajectories. -/
structure CodeLayer (State Shadow : Type*)
    [AddCommGroup State] [Module ℝ State]
    [AddCommGroup Shadow] [Module ℝ Shadow] [Module.Finite ℝ Shadow] (k : ℕ) where
  /-- Linear projection from whole states onto low-dimensional codewords. -/
  code : State →ₗ[ℝ] Shadow
  /-- Surjectivity onto the `k`-dimensional shadow space. -/
  surjective : Function.Surjective code
  /-- Dimension of the shadow space equals `k`. -/
  shadow_dim : Module.finrank ℝ Shadow = k
  /-- Rate-independence (H2: timeless code): image of every encoded trajectory is
  invariant under every strictly monotone time reparametrisation. -/
  rate_independent : IsRateIndependent code

/-- Smart constructor: every linear surjection onto a `k`-dimensional shadow space
automatically forms a rate-independent `CodeLayer`, by `pointwise_rate_independent`. -/
def CodeLayer.ofLinearSurjection {State Shadow : Type*}
    [AddCommGroup State] [Module ℝ State]
    [AddCommGroup Shadow] [Module ℝ Shadow] [Module.Finite ℝ Shadow] {k : ℕ}
    (code : State →ₗ[ℝ] Shadow)
    (surjective : Function.Surjective code)
    (shadow_dim : Module.finrank ℝ Shadow = k) :
    CodeLayer State Shadow k where
  code := code
  surjective := surjective
  shadow_dim := shadow_dim
  rate_independent := pointwise_rate_independent code

/-- (D1, cell count) Any linear registration factoring through a `k`-dimensional code
layer writes at most `k` independent record cells. -/
theorem shadow_cells_le {State Shadow Record : Type*}
    [AddCommGroup State] [Module ℝ State]
    [AddCommGroup Shadow] [Module ℝ Shadow] [Module.Finite ℝ Shadow]
    [AddCommGroup Record] [Module ℝ Record]
    {k : ℕ} (L : CodeLayer State Shadow k) (write : Shadow →ₗ[ℝ] Record) :
    cellsWritten (write.comp L.code) ≤ k := by
  unfold cellsWritten
  rw [LinearMap.range_comp]
  calc
    Module.finrank ℝ (Submodule.map write (LinearMap.range L.code))
      ≤ Module.finrank ℝ (LinearMap.range L.code) := Submodule.finrank_map_le write _
    _ ≤ Module.finrank ℝ Shadow := Submodule.finrank_le _
    _ = k := L.shadow_dim

/-- Direct registration of the shadow itself writes exactly `k` cells. -/
theorem shadow_direct_cells {State Shadow : Type*}
    [AddCommGroup State] [Module ℝ State]
    [AddCommGroup Shadow] [Module ℝ Shadow] [Module.Finite ℝ Shadow]
    {k : ℕ} (L : CodeLayer State Shadow k) :
    cellsWritten L.code = k := by
  unfold cellsWritten
  rw [LinearMap.range_eq_top.mpr L.surjective, finrank_top, L.shadow_dim]

/-- (D1, shadow upper bound) Registering through a `k`-dimensional code layer costs at
most `cost_per_cell * k` per registration under Landauer's principle. -/
theorem shadow_registration_cost_le {State Shadow Record : Type*}
    [AddCommGroup State] [Module ℝ State]
    [AddCommGroup Shadow] [Module ℝ Shadow] [Module.Finite ℝ Shadow]
    [AddCommGroup Record] [Module ℝ Record]
    {k : ℕ} (L : CodeLayer State Shadow k) (write : Shadow →ₗ[ℝ] Record)
    (reg : Registrar) :
    reg.cost (cellsWritten (write.comp L.code)) ≤ reg.cost_per_cell * (k : ℝ) :=
  reg.cost_mono (shadow_cells_le L write)

/-- (D1, whole lower bound) Any separated-product registration decomposing a whole `W` of
border rank `r` writes at least `r` cells and costs at least `cost_per_cell * r`. -/
theorem separated_registration_cost_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : SliceTriple ι ℝ} {r m : ℕ}
    (hr : IsBorderRank W r) (hm : HasBorderRankLe m W) (reg : Registrar) :
    reg.cost_per_cell * (r : ℝ) ≤ reg.cost m :=
  reg.cost_mono (hr.2 m hm)

/-- (D1, triangle lower bound from H1) For any whole carrying triangle content (`S(W) ≠ 0`),
every separated-product registration of `W` writes at least `Fintype.card ι + 1` cells and pays
at least the per-cell cost times that bound. -/
theorem triangle_registration_cost_gt_cut {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : SliceTriple ι ℝ} (hW : HasTriangleContent W)
    {m : ℕ} (hm : HasBorderRankLe m W) (reg : Registrar) :
    reg.cost_per_cell * ((Fintype.card ι + 1 : ℕ) : ℝ) ≤ reg.cost m :=
  reg.cost_mono (borderRank_gt_cut_of_triangleContent hW hm)

/-- (D1, `9/4` scaling lower bound) Under the asymptotic `ω = 9/4` border-rank hypothesis,
registering the whole in separated products eventually costs at least
`cost_per_cell * C * n^(9/4)`. -/
theorem nineFourths_registration_cost_ge {r : ℕ → ℕ}
    (s : NineFourthsScaling r) (reg : Registrar) :
    ∀ n ≥ s.N₀, reg.cost_per_cell * (s.C * (n : ℝ) ^ ((9 : ℝ) / 4)) ≤ reg.cost (r n) := by
  intro n hn
  unfold Registrar.cost
  exact mul_le_mul_of_nonneg_left (s.lower_bound n hn) (le_of_lt reg.cost_per_cell_pos)

/-- (D1, excess `1/4` beats the entire cut) Under `NineFourthsScaling`, even a shadow of
cut size `n^2` is eventually strictly cheaper than separated-product registration of the
whole. -/
theorem nineFourths_beats_cut_shadow {r : ℕ → ℕ}
    (s : NineFourthsScaling r) (reg : Registrar) :
    ∃ N₁ : ℕ, ∀ n ≥ N₁, n ^ 2 < r n ∧ reg.cost (n ^ 2) < reg.cost (r n) := by
  obtain ⟨M, hM⟩ := exists_nat_gt ((1 / s.C) ^ (4 : ℕ))
  refine ⟨max (max s.N₀ 1) M, fun n hn => ?_⟩
  have hn0 : s.N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnM : M ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have ha_pos : (0 : ℝ) < 1 / s.C := one_div_pos.mpr s.C_pos
  have hpow4 : (1 / s.C) ^ (4 : ℕ) < (n : ℝ) := lt_of_lt_of_le hM (Nat.cast_le.mpr hnM)
  have hrpow_lt : ((1 / s.C) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) < (n : ℝ) ^ ((1 : ℝ) / 4) :=
    Real.rpow_lt_rpow (pow_nonneg (le_of_lt ha_pos) 4) hpow4 (by norm_num)
  have hcancel : ((1 / s.C) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = 1 / s.C := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ha_pos)]
    norm_num
  rw [hcancel] at hrpow_lt
  have hC_gt_one : 1 < s.C * (n : ℝ) ^ ((1 : ℝ) / 4) := by
    have hmul := mul_lt_mul_of_pos_left hrpow_lt s.C_pos
    rwa [mul_one_div_cancel (ne_of_gt s.C_pos)] at hmul
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ (2 : ℕ) := pow_pos hn_pos 2
  have hsplit : (n : ℝ) ^ ((9 : ℝ) / 4) = (n : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ ((1 : ℝ) / 4) := by
    have h94 : ((9 : ℝ) / 4) = (2 : ℝ) + (1 : ℝ) / 4 := by norm_num
    rw [h94, Real.rpow_add hn_pos]
    congr 1
    exact Real.rpow_natCast (n : ℝ) 2
  have hlt_real : ((n ^ 2 : ℕ) : ℝ) < (r n : ℝ) := by
    calc
      ((n ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ (2 : ℕ) := by push_cast; rfl
      _ = 1 * (n : ℝ) ^ (2 : ℕ) := (one_mul _).symm
      _ < (s.C * (n : ℝ) ^ ((1 : ℝ) / 4)) * (n : ℝ) ^ (2 : ℕ) :=
        mul_lt_mul_of_pos_right hC_gt_one hn2_pos
      _ = s.C * ((n : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ ((1 : ℝ) / 4)) := by ring
      _ = s.C * (n : ℝ) ^ ((9 : ℝ) / 4) := by rw [hsplit]
      _ ≤ (r n : ℝ) := s.lower_bound n hn0
  have hlt : n ^ 2 < r n := Nat.cast_lt.mp hlt_real
  exact ⟨hlt, reg.cost_strictMono hlt⟩

/-- (D1, fixed shadow separation) Under `NineFourthsScaling`, any fixed shadow dimension
`k` is eventually strictly smaller and strictly cheaper than separated-product
registration of the whole. -/
theorem nineFourths_beats_fixed_shadow {r : ℕ → ℕ}
    (s : NineFourthsScaling r) (reg : Registrar) (k : ℕ) :
    ∃ N₁ : ℕ, ∀ n ≥ N₁, k < r n ∧ reg.cost k < reg.cost (r n) := by
  obtain ⟨N₀, hN₀⟩ := nineFourths_beats_cut_shadow s reg
  refine ⟨max N₀ k, fun n hn => ?_⟩
  have h1 := (hN₀ n (le_trans (le_max_left _ _) hn)).1
  have hkn : k ≤ n := le_trans (le_max_right _ _) hn
  have hnn2 : n ≤ n ^ 2 := by nlinarith
  have hlt : k < r n := lt_of_le_of_lt (le_trans hkn hnn2) h1
  exact ⟨hlt, reg.cost_strictMono hlt⟩

/-! ### Section 4: The Whole Survives Shadow Registration (D2) -/

/-- Homogeneity of the adjugate under scalar multiplication:
`adjugate (c • A) = c ^ (|ι| - 1) • adjugate A`. -/
theorem adjugate_smul_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (c : R) (A : Matrix ι ι R) :
    Matrix.adjugate (c • A) = c ^ (Fintype.card ι - 1) • Matrix.adjugate A := by
  ext i j
  simp only [Matrix.adjugate_apply, Matrix.smul_apply, smul_eq_mul, Matrix.det_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hprod : (∏ k : ι, Matrix.updateRow (c • A) j (Pi.single i (1 : R)) (σ k) k) =
      c ^ (Fintype.card ι - 1) *
        ∏ k : ι, Matrix.updateRow A j (Pi.single i (1 : R)) (σ k) k := by
    let k₀ : ι := σ⁻¹ j
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
    have hk₀ : σ k₀ = j := σ.apply_symm_apply j
    have herase : (∏ k ∈ Finset.univ.erase k₀,
        Matrix.updateRow (c • A) j (Pi.single i (1 : R)) (σ k) k) =
        c ^ (Fintype.card ι - 1) *
          ∏ k ∈ Finset.univ.erase k₀,
            Matrix.updateRow A j (Pi.single i (1 : R)) (σ k) k := by
      have hcongr : (∏ k ∈ Finset.univ.erase k₀,
          Matrix.updateRow (c • A) j (Pi.single i (1 : R)) (σ k) k) =
          ∏ k ∈ Finset.univ.erase k₀,
            (c * Matrix.updateRow A j (Pi.single i (1 : R)) (σ k) k) := by
        refine Finset.prod_congr rfl fun k hk => ?_
        have hne : σ k ≠ j := by
          intro hkj
          have hk' : k = k₀ := σ.injective (hkj.trans hk₀.symm)
          exact (Finset.mem_erase.mp hk).1 hk'
        simp [Matrix.updateRow_ne hne]
      rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ]
    rw [hk₀, Matrix.updateRow_self, Matrix.updateRow_self, herase]
    ring
  rw [hprod]
  simp only [Units.smul_def, zsmul_eq_mul]
  ring

/-- Homogeneity of the separating test under scalar multiplication:
`S(c • W) = c ^ (|ι| + 1) • S(W)`. -/
theorem triangleObstruction_smul {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (c : R) (W : SliceTriple ι R) :
    triangleObstruction (c • W) = c ^ (Fintype.card ι + 1) • triangleObstruction W := by
  by_cases hne : Nonempty ι
  · have hpos : 1 ≤ Fintype.card ι := Fintype.card_pos
    have hexp : c * (c ^ (Fintype.card ι - 1) * c) = c ^ (Fintype.card ι + 1) := by
      have h1 : Fintype.card ι - 1 + 2 = Fintype.card ι + 1 := by omega
      calc
        c * (c ^ (Fintype.card ι - 1) * c)
          = c ^ (Fintype.card ι - 1) * c ^ 2 := by ring
        _ = c ^ (Fintype.card ι - 1 + 2) := (pow_add c _ 2).symm
        _ = c ^ (Fintype.card ι + 1) := by rw [h1]
    unfold triangleObstruction Whole.separatingTest
    simp only [Pi.smul_apply, adjugate_smul_eq, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [← smul_sub, hexp]
  · rw [not_nonempty_iff] at hne
    ext i
    exact isEmptyElim i

/-- Nonzero scalar rescaling preserves triangle content (`S(c • W) ≠ 0 ↔ S(W) ≠ 0`). -/
theorem hasTriangleContent_smul_iff {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {c : K} (hc : c ≠ 0) (W : SliceTriple ι K) :
    HasTriangleContent (c • W) ↔ HasTriangleContent W := by
  unfold HasTriangleContent
  rw [triangleObstruction_smul]
  have hpow : c ^ (Fintype.card ι + 1) ≠ 0 := pow_ne_zero _ hc
  constructor
  · intro h h0
    apply h
    rw [h0, smul_zero]
  · intro h h0
    rcases smul_eq_zero.mp h0 with hcp | hW0
    · exact hpow hcp
    · exact h hW0

/-- Shadow registration on a coupled `(Whole, Record)` system: reads the state `x` only
through `L.code` and writes into the separate record register, leaving `W` untouched. -/
def shadowRegisterStep {ι State Shadow Record : Type*}
    [AddCommGroup State] [Module ℝ State]
    [AddCommGroup Shadow] [Module ℝ Shadow] [Module.Finite ℝ Shadow]
    {k : ℕ} (L : CodeLayer State Shadow k) (write : Shadow → Record → Record) (x : State) :
    SliceTriple ι ℝ × Record → SliceTriple ι ℝ × Record :=
  fun p => (p.1, write (L.code x) p.2)

/-- Shadow registration factors through `L.code`: states with identical codewords produce
identical updates. -/
theorem shadowRegisterStep_factors_through_code {ι State Shadow Record : Type*}
    [AddCommGroup State] [Module ℝ State]
    [AddCommGroup Shadow] [Module ℝ Shadow] [Module.Finite ℝ Shadow]
    {k : ℕ} (L : CodeLayer State Shadow k) (write : Shadow → Record → Record)
    {x₁ x₂ : State} (hx : L.code x₁ = L.code x₂) :
    shadowRegisterStep (ι := ι) L write x₁ = shadowRegisterStep (ι := ι) L write x₂ := by
  funext p
  simp [shadowRegisterStep, hx]

/-- (D2, coupled system) Shadow registration leaves the whole untouched, so `S(W) ≠ 0`
before implies `S(W) ≠ 0` after. -/
theorem whole_survives_shadow_step {ι State Shadow Record : Type*}
    [Fintype ι] [DecidableEq ι]
    [AddCommGroup State] [Module ℝ State]
    [AddCommGroup Shadow] [Module ℝ Shadow] [Module.Finite ℝ Shadow]
    {k : ℕ} (L : CodeLayer State Shadow k) (write : Shadow → Record → Record)
    (x : State) (W : SliceTriple ι ℝ) (r : Record)
    (hW : HasTriangleContent W) :
    HasTriangleContent (shadowRegisterStep L write x (W, r)).1 :=
  hW

/-- Partial contraction of the record leg in `SliceTriple ι ℝ ⊗[ℝ] Record` against a linear
readout functional `φ : Module.Dual ℝ Record`, sending `W ⊗ₜ r ↦ (φ r) • W`. -/
noncomputable def contractRecord {ι Record : Type*}
    [AddCommGroup Record] [Module ℝ Record]
    (φ : Module.Dual ℝ Record) :
    (SliceTriple ι ℝ ⊗[ℝ] Record) →ₗ[ℝ] SliceTriple ι ℝ :=
  TensorProduct.lift
    { toFun := fun W =>
        { toFun := fun r => φ r • W
          map_add' := fun r₁ r₂ => by rw [map_add, add_smul]
          map_smul' := fun c r => by simp [smul_smul] }
      map_add' := fun W₁ W₂ => by ext r i p q; simp [smul_add]
      map_smul' := fun c W => by
        ext r i p q
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
          Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }

@[simp]
theorem contractRecord_tmul {ι Record : Type*}
    [AddCommGroup Record] [Module ℝ Record]
    (φ : Module.Dual ℝ Record) (W : SliceTriple ι ℝ) (r : Record) :
    contractRecord φ (W ⊗ₜ[ℝ] r) = (φ r) • W := by
  simp [contractRecord]

/-- A registration operator on the tensor product `SliceTriple ι ℝ ⊗[ℝ] Record` that acts
solely on the separate record factor via `F : Record →ₗ[ℝ] Record` while leaving the whole
factor untouched (`LinearMap.id ⊗ F`). -/
noncomputable def tensorShadowOp {ι Record : Type*}
    [AddCommGroup Record] [Module ℝ Record]
    (F : Record →ₗ[ℝ] Record) :
    (SliceTriple ι ℝ ⊗[ℝ] Record) →ₗ[ℝ] (SliceTriple ι ℝ ⊗[ℝ] Record) :=
  TensorProduct.map LinearMap.id F

/-- Applying `id ⊗ F` to `W ⊗ r` and contracting the record leg with `φ` rescales `W` by
the scalar `φ (F r)`. -/
theorem contractRecord_tensorShadowOp {ι Record : Type*}
    [AddCommGroup Record] [Module ℝ Record]
    (F : Record →ₗ[ℝ] Record) (φ : Module.Dual ℝ Record)
    (W : SliceTriple ι ℝ) (r : Record) :
    contractRecord φ (tensorShadowOp F (W ⊗ₜ[ℝ] r)) = (φ (F r)) • W := by
  simp [tensorShadowOp]

/-- (D2, tensor-product survival) Any operation `id ⊗ F` acting on the separate record
factor of `W ⊗ r` preserves triangle content under every readout `φ` with `φ (F r) ≠ 0`:
`S(W) ≠ 0` before implies `S(after) ≠ 0` after. -/
theorem whole_survives_tensor_shadow_registration {ι Record : Type*}
    [Fintype ι] [DecidableEq ι]
    [AddCommGroup Record] [Module ℝ Record]
    (F : Record →ₗ[ℝ] Record) (φ : Module.Dual ℝ Record)
    (W : SliceTriple ι ℝ) (r : Record) (hφ : φ (F r) ≠ 0)
    (hW : HasTriangleContent W) :
    HasTriangleContent (contractRecord φ (tensorShadowOp F (W ⊗ₜ[ℝ] r))) := by
  rw [contractRecord_tensorShadowOp]
  exact (hasTriangleContent_smul_iff hφ W).mpr hW

/-- For every nonzero record vector `r' ≠ 0`, there exists a normalized linear readout
functional `φ : Module.Dual ℝ Record` with `φ r' = 1`. -/
theorem exists_dual_eq_one {Record : Type*} [AddCommGroup Record] [Module ℝ Record]
    {r' : Record} (hr' : r' ≠ 0) :
    ∃ φ : Module.Dual ℝ Record, φ r' = 1 := by
  let f : ℝ →ₗ[ℝ] Record := LinearMap.toSpanSingleton ℝ Record r'
  have hker : LinearMap.ker f = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    have h0 : c • r' = 0 := by simpa [f] using hc
    rcases smul_eq_zero.mp h0 with hc0 | hr0
    · exact hc0
    · exact (hr' hr0).elim
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective f hker
  refine ⟨φ, ?_⟩
  have h1 := LinearMap.congr_fun hφ (1 : ℝ)
  simpa [f] using h1

/-- (D2, normalized readout) Whenever a shadow-registration write into `Record` produces a
nonzero record `r' = write (L.code x) ≠ 0` in `W ⊗ r'`, there exists a unit readout `φ`
with `φ r' = 1` that recovers `W` identically and preserves `HasTriangleContent W`. -/
theorem exists_readout_whole_survives {ι State Shadow Record : Type*}
    [Fintype ι] [DecidableEq ι]
    [AddCommGroup State] [Module ℝ State]
    [AddCommGroup Shadow] [Module ℝ Shadow] [Module.Finite ℝ Shadow]
    [AddCommGroup Record] [Module ℝ Record]
    {k : ℕ} (L : CodeLayer State Shadow k) (write : Shadow → Record) (x : State)
    (W : SliceTriple ι ℝ) (hrec : write (L.code x) ≠ 0)
    (hW : HasTriangleContent W) :
    ∃ φ : Module.Dual ℝ Record,
      φ (write (L.code x)) = 1 ∧
      contractRecord φ (W ⊗ₜ[ℝ] write (L.code x)) = W ∧
      HasTriangleContent (contractRecord φ (W ⊗ₜ[ℝ] write (L.code x))) := by
  obtain ⟨φ, hφ⟩ := exists_dual_eq_one hrec
  refine ⟨φ, hφ, ?_, ?_⟩
  · rw [contractRecord_tmul, hφ, one_smul]
  · rw [contractRecord_tmul, hφ, one_smul]
    exact hW

/-! ### Section 5: Decoherence Destroys the Whole (D3) -/

/-- (D3, exact separated products) A decohering registration that replaces the whole by a
sum of at most `c ≤ Fintype.card ι` separated products forces the separating test to
vanish (`S = 0`). -/
theorem decoherence_erases_triangleContent_exact {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℕ} {W' : SliceTriple ι ℝ}
    (hW' : HasProductRankLe c W') (hc : c ≤ Fintype.card ι) :
    triangleObstruction W' = 0 ∧ ¬ HasTriangleContent W' := by
  have h0 := separatingTest_eq_zero_of_productRankLe hW' hc
  exact ⟨h0, fun h => h h0⟩

/-- (D3, border-rank decoherence) A decohering registration that replaces the whole by a
law of border rank at most `c ≤ Fintype.card ι` forces `S = 0` (via the limit form of the
separating test in `Whole/SeparatingTest.lean`). -/
theorem decoherence_erases_triangleContent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℕ} {W' : SliceTriple ι ℝ}
    (hW' : HasBorderRankLe c W') (hc : c ≤ Fintype.card ι) :
    triangleObstruction W' = 0 ∧ ¬ HasTriangleContent W' := by
  have h0 := separatingTest_eq_zero_of_borderRankLe hW' hc
  exact ⟨h0, fun h => h h0⟩

/-- (D3, contrast) For a whole carrying triangle content (`S(W) ≠ 0`), shadow registration
through `L.code` keeps `S ≠ 0`, whereas any decohering registration separating the whole
with border rank at most the slice side (`HasBorderRankLe (Fintype.card ι) W'`)
forces `S(W') = 0`. -/
theorem shadow_vs_decoherence_contrast {ι State Shadow Record : Type*}
    [Fintype ι] [DecidableEq ι]
    [AddCommGroup State] [Module ℝ State]
    [AddCommGroup Shadow] [Module ℝ Shadow] [Module.Finite ℝ Shadow]
    {k : ℕ} (L : CodeLayer State Shadow k) (write : Shadow → Record → Record)
    (x : State) (W W' : SliceTriple ι ℝ) (rec : Record)
    (hW : HasTriangleContent W)
    (hdec : HasBorderRankLe (Fintype.card ι) W') :
    HasTriangleContent (shadowRegisterStep L write x (W, rec)).1 ∧
    triangleObstruction W' = 0 :=
  ⟨whole_survives_shadow_step L write x W rec hW,
   (decoherence_erases_triangleContent hdec le_rfl).1⟩

/-! ### Section 6: Package Theorem `intelligence_resists_decoherence` (D4) -/

/-- A registration policy acting on a whole `W : SliceTriple ι ℝ` specifies the number of
record cells written per registration and the post-registration slice triple `after`. -/
structure RegistrationPolicy (ι : Type*) where
  /-- Number of record cells written per registration. -/
  cells : ℕ
  /-- Post-registration slice triple of the whole. -/
  after : SliceTriple ι ℝ

/-- A policy that registers the whole `W` directly in separated products:
1. To represent `W` in separated products requires a border-rank decomposition of `W` into
   `cells` product terms (`approximates_whole`).
2. Directly separating the whole decoheres it onto a separated law of border
   rank at most `Fintype.card ι` (`after_separated`). -/
structure SeparatedProductPolicy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : SliceTriple ι ℝ) extends RegistrationPolicy ι where
  /-- Faithful separated-product readout of `W` into `cells` product cells. -/
  approximates_whole : HasBorderRankLe cells W
  /-- Decoherence: direct separation leaves a law of border rank at most the slice side. -/
  after_separated : HasBorderRankLe (Fintype.card ι) after

/-- The shadow-registration policy induced by a code layer `L : CodeLayer State Shadow k`
and a linear write `write : Shadow →ₗ[ℝ] Record`: writes `cellsWritten (write.comp L.code)`
cells into a separate record space while leaving `W` untouched. -/
noncomputable def shadowPolicy {ι State Shadow Record : Type*}
    [AddCommGroup State] [Module ℝ State]
    [AddCommGroup Shadow] [Module ℝ Shadow] [Module.Finite ℝ Shadow]
    [AddCommGroup Record] [Module ℝ Record]
    {k : ℕ} (L : CodeLayer State Shadow k) (write : Shadow →ₗ[ℝ] Record)
    (W : SliceTriple ι ℝ) : RegistrationPolicy ι where
  cells := cellsWritten (write.comp L.code)
  after := W

/-- (D4, Package Theorem) **Intelligence resists decoherence:**
Given a whole `W` carrying triangle content (`S(W) ≠ 0`, H1) with border rank `r`,
a `k`-dimensional rate-independent code-forming layer `L` (H2) with `k < r`,
and a Landauer `Registrar` (`cost_per_cell > 0`, Landauer 1961):
there exists a registration policy `p` (registering through `L.code`) with
- Landauer cost at most `cost_per_cell * k`, and
- triangle content preserved (`S(p.after) ≠ 0`),
while EVERY policy `q` that registers the whole in separated products
- costs at least `cost_per_cell * r` (strictly more than `p`), and
- destroys triangle content (`S(q.after) = 0`). -/
theorem intelligence_resists_decoherence {ι State Shadow : Type*}
    [Fintype ι] [DecidableEq ι]
    [AddCommGroup State] [Module ℝ State]
    [AddCommGroup Shadow] [Module ℝ Shadow] [Module.Finite ℝ Shadow]
    {k r : ℕ}
    (W : SliceTriple ι ℝ) (hW : HasTriangleContent W)
    (hr : IsBorderRank W r)
    (L : CodeLayer State Shadow k) (hk : k < r)
    (reg : Registrar) :
    ∃ p : RegistrationPolicy ι,
      p.cells = cellsWritten L.code ∧
      reg.cost p.cells ≤ reg.cost_per_cell * (k : ℝ) ∧
      HasTriangleContent p.after ∧
      ∀ q : SeparatedProductPolicy W,
        reg.cost_per_cell * (r : ℝ) ≤ reg.cost q.cells ∧
        reg.cost p.cells < reg.cost q.cells ∧
        triangleObstruction q.after = 0 := by
  let p : RegistrationPolicy ι := shadowPolicy L LinearMap.id W
  have hp_cells : p.cells = cellsWritten L.code := rfl
  have hp_le : reg.cost p.cells ≤ reg.cost_per_cell * (k : ℝ) :=
    shadow_registration_cost_le L LinearMap.id reg
  refine ⟨p, hp_cells, hp_le, hW, fun q => ?_⟩
  have hq_ge : reg.cost_per_cell * (r : ℝ) ≤ reg.cost q.cells :=
    separated_registration_cost_ge hr q.approximates_whole reg
  have hk_lt_r : reg.cost_per_cell * (k : ℝ) < reg.cost_per_cell * (r : ℝ) :=
    reg.cost_strictMono hk
  have hp_lt_q : reg.cost p.cells < reg.cost q.cells :=
    lt_of_le_of_lt hp_le (lt_of_lt_of_le hk_lt_r hq_ge)
  have hq_zero : triangleObstruction q.after = 0 :=
    (decoherence_erases_triangleContent q.after_separated le_rfl).1
  exact ⟨hq_ge, hp_lt_q, hq_zero⟩

/-- (D4, slice-side corollary) Without naming `r` in advance: whenever `S(W) ≠ 0` (H1)
and the code dimension satisfies `k ≤ Fintype.card ι` (at most the slice side), shadow
registration is strictly cheaper than every separated-product policy (`cost p < cost q`)
because `S(W) ≠ 0` forces every separated-product policy to write at least
`Fintype.card ι + 1` cells while still yielding `S(q.after) = 0`. -/
theorem intelligence_resists_decoherence_of_cut {ι State Shadow : Type*}
    [Fintype ι] [DecidableEq ι]
    [AddCommGroup State] [Module ℝ State]
    [AddCommGroup Shadow] [Module ℝ Shadow] [Module.Finite ℝ Shadow]
    {k : ℕ}
    (W : SliceTriple ι ℝ) (hW : HasTriangleContent W)
    (L : CodeLayer State Shadow k) (hk : k ≤ Fintype.card ι)
    (reg : Registrar) :
    ∃ p : RegistrationPolicy ι,
      p.cells = cellsWritten L.code ∧
      reg.cost p.cells ≤ reg.cost_per_cell * (k : ℝ) ∧
      HasTriangleContent p.after ∧
      ∀ q : SeparatedProductPolicy W,
        reg.cost_per_cell * ((Fintype.card ι + 1 : ℕ) : ℝ) ≤ reg.cost q.cells ∧
        reg.cost p.cells < reg.cost q.cells ∧
        triangleObstruction q.after = 0 := by
  let p : RegistrationPolicy ι := shadowPolicy L LinearMap.id W
  have hp_le : reg.cost p.cells ≤ reg.cost_per_cell * (k : ℝ) :=
    shadow_registration_cost_le L LinearMap.id reg
  refine ⟨p, rfl, hp_le, hW, fun q => ?_⟩
  have hq_ge : reg.cost_per_cell * ((Fintype.card ι + 1 : ℕ) : ℝ) ≤ reg.cost q.cells :=
    triangle_registration_cost_gt_cut hW q.approximates_whole reg
  have hk_lt : reg.cost_per_cell * (k : ℝ) <
      reg.cost_per_cell * ((Fintype.card ι + 1 : ℕ) : ℝ) :=
    reg.cost_strictMono (Nat.lt_succ_of_le hk)
  have hp_lt_q : reg.cost p.cells < reg.cost q.cells :=
    lt_of_le_of_lt hp_le (lt_of_lt_of_le hk_lt hq_ge)
  have hq_zero : triangleObstruction q.after = 0 :=
    (decoherence_erases_triangleContent q.after_separated le_rfl).1
  exact ⟨hq_ge, hp_lt_q, hq_zero⟩

/-- (D4, asymptotic `9/4` package) Under `NineFourthsScaling r` (excess `1/4` over the
`n^2` cut), for any family of wholes `W n` with `S(W n) ≠ 0` and border rank `r n`,
and any family of `k`-dimensional rate-independent code layers `L n` (fixed `k`),
eventually for all `n ≥ N₁` shadow registration costs `≤ cost_per_cell * k` and keeps
`S ≠ 0`, while every separated-product policy costs `≥ cost_per_cell * C * n^(9/4)`
(strictly greater than the shadow cost) and yields `S = 0`. -/
theorem intelligence_resists_decoherence_nineFourths
    {ι State Shadow : ℕ → Type*}
    [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    [∀ n, AddCommGroup (State n)] [∀ n, Module ℝ (State n)]
    [∀ n, AddCommGroup (Shadow n)] [∀ n, Module ℝ (Shadow n)] [∀ n, Module.Finite ℝ (Shadow n)]
    {k : ℕ} {r : ℕ → ℕ}
    (W : ∀ n, SliceTriple (ι n) ℝ)
    (hW : ∀ n, HasTriangleContent (W n))
    (hr : ∀ n, IsBorderRank (W n) (r n))
    (s : NineFourthsScaling r)
    (L : ∀ n, CodeLayer (State n) (Shadow n) k)
    (reg : Registrar) :
    ∃ N₁ : ℕ, ∀ n ≥ N₁,
      ∃ p : RegistrationPolicy (ι n),
        p.cells = cellsWritten (L n).code ∧
        reg.cost p.cells ≤ reg.cost_per_cell * (k : ℝ) ∧
        HasTriangleContent p.after ∧
        ∀ q : SeparatedProductPolicy (W n),
          reg.cost_per_cell * (s.C * (n : ℝ) ^ ((9 : ℝ) / 4)) ≤ reg.cost q.cells ∧
          reg.cost p.cells < reg.cost q.cells ∧
          triangleObstruction q.after = 0 := by
  obtain ⟨N₀, hN₀⟩ := nineFourths_beats_fixed_shadow s reg k
  refine ⟨max N₀ s.N₀, fun n hn => ?_⟩
  have hn_beats : k < r n := (hN₀ n (le_trans (le_max_left _ _) hn)).1
  have hn_scale : s.N₀ ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨p, hp_cells, hp_le, hp_surv, hq_all⟩ :=
    intelligence_resists_decoherence (W n) (hW n) (hr n) (L n) hn_beats reg
  refine ⟨p, hp_cells, hp_le, hp_surv, fun q => ?_⟩
  obtain ⟨hq_ge_r, hp_lt_q, hq_zero⟩ := hq_all q
  have h94_le_r : reg.cost_per_cell * (s.C * (n : ℝ) ^ ((9 : ℝ) / 4)) ≤
      reg.cost_per_cell * (r n : ℝ) :=
    nineFourths_registration_cost_ge s reg n hn_scale
  exact ⟨le_trans h94_le_r hq_ge_r, hp_lt_q, hq_zero⟩

end Unification.CodeShadow

-- Foundation audit for every theorem proved in this module:
#print axioms Unification.CodeShadow.hasProductRankLe_lawSlices
#print axioms Unification.CodeShadow.hasProductRankLe_mono
#print axioms Unification.CodeShadow.hasBorderRankLe_of_productRankLe
#print axioms Unification.CodeShadow.hasBorderRankLe_mono
#print axioms Unification.CodeShadow.productRankLe_imp_simultaneous_diagonal
#print axioms Unification.CodeShadow.separatingTest_eq_zero_of_productRankLe
#print axioms Unification.CodeShadow.separatingTest_eq_zero_of_borderRankLe
#print axioms Unification.CodeShadow.borderRank_gt_cut_of_triangleContent
#print axioms Unification.CodeShadow.witness_hasTriangleContent_and_borderRank_ge_five
#print axioms Unification.CodeShadow.Registrar.cost_nonneg
#print axioms Unification.CodeShadow.Registrar.cost_mono
#print axioms Unification.CodeShadow.Registrar.cost_strictMono
#print axioms Unification.CodeShadow.pointwise_rate_independent
#print axioms Unification.CodeShadow.deriv_not_rate_independent
#print axioms Unification.CodeShadow.shadow_cells_le
#print axioms Unification.CodeShadow.shadow_direct_cells
#print axioms Unification.CodeShadow.shadow_registration_cost_le
#print axioms Unification.CodeShadow.separated_registration_cost_ge
#print axioms Unification.CodeShadow.triangle_registration_cost_gt_cut
#print axioms Unification.CodeShadow.nineFourths_registration_cost_ge
#print axioms Unification.CodeShadow.nineFourths_beats_cut_shadow
#print axioms Unification.CodeShadow.nineFourths_beats_fixed_shadow
#print axioms Unification.CodeShadow.adjugate_smul_eq
#print axioms Unification.CodeShadow.triangleObstruction_smul
#print axioms Unification.CodeShadow.hasTriangleContent_smul_iff
#print axioms Unification.CodeShadow.shadowRegisterStep_factors_through_code
#print axioms Unification.CodeShadow.whole_survives_shadow_step
#print axioms Unification.CodeShadow.contractRecord_tmul
#print axioms Unification.CodeShadow.contractRecord_tensorShadowOp
#print axioms Unification.CodeShadow.whole_survives_tensor_shadow_registration
#print axioms Unification.CodeShadow.exists_dual_eq_one
#print axioms Unification.CodeShadow.exists_readout_whole_survives
#print axioms Unification.CodeShadow.decoherence_erases_triangleContent_exact
#print axioms Unification.CodeShadow.decoherence_erases_triangleContent
#print axioms Unification.CodeShadow.shadow_vs_decoherence_contrast
#print axioms Unification.CodeShadow.intelligence_resists_decoherence
#print axioms Unification.CodeShadow.intelligence_resists_decoherence_of_cut
#print axioms Unification.CodeShadow.intelligence_resists_decoherence_nineFourths
