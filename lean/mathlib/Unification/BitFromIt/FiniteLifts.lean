import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Logic.Equiv.List
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Finite Lifts vs the Infinite-Dimensional Whole

In `ℓ²(ℕ, ℝ)` the union of the finite lift stages is dense and meagre. For every
`x ∈ ℓ²(ℕ, ℝ)`, every `ε > 0`, and every finite family `Φ` of continuous linear readouts,
some point `y` at some finite lift stage (depending on `x`, `ε`, and `Φ`) satisfies
`‖φ x - φ y‖ < ε` for all `φ ∈ Φ`.

Each finite stage is a proper finite-dimensional subspace. Their union consists of the
finitely supported sequences. The first infinite ordinal `ω` is a limit ordinal.

Over a complete nontrivially normed field, every compact subset of an infinite-dimensional
normed space is nowhere dense. If the space is also complete, it admits no countable Hamel
basis. In particular, the image of any continuous map from a `σ`-compact parameter space
(such as `ℝᵈ`) into `ℓ²(ℕ, ℝ)` is meagre.

## Main Results
- **T1 (No stage is the whole)**: `finiteLiftTower_finiteDimensional`,
  `stage_ne_top_of_infiniteDimensional`, `finiteStage_finiteDimensional`,
  `finiteStage_ne_top`, `omega0_isSuccLimit`, `omega0_not_isSucc`,
  `T1_no_stage_is_whole`.
- **T2 (Indistinguishable)**: `tendsto_finiteTrunc`, `dense_finiteLiftUnion`,
  `dense_finiteLiftSubmodule`, `dense_finitelySupported`,
  `finite_stage_matches_readouts_normed`, `finite_stage_matches_readouts`,
  `T2_indistinguishable`.
- **T3 (Almost nowhere)**: `submodule_isNowhereDense_of_isClosed_ne_top`,
  `submodule_isNowhereDense_of_finiteDimensional`, `isMeagre_iUnion_finiteDimensional`,
  `isMeagre_finiteLiftUnion`, `dense_compl_finiteLiftUnion`,
  `no_countable_hamel_basis`, `aleph0_lt_rank_of_complete_infiniteDimensional`,
  `T3_almost_nowhere`.
- **T4 (Headline)**: `T4_finite_lifts_headline`, `T4_finite_lifts_dense_yet_meagre`.
- **T5 (Finitely parameterised systems)**: `isCompact_isNowhereDense_of_infiniteDimensional`,
  `isSigmaCompact_isMeagre_of_infiniteDimensional`,
  `isMeagre_range_of_continuous_sigmaCompact`, `not_surjective_of_continuous_sigmaCompact`,
  `isMeagre_range_fin_real_l2`, `isMeagre_range_euclidean_l2`,
  `isMeagre_iUnion_range_fin_real_l2`, `T5_finitely_parameterised_systems`.
-/

namespace Unification.BitFromIt.FiniteLifts

open Filter Finset Set
open scoped Topology BigOperators ENNReal

/-! ## Section 0: Real `ℓ²(ℕ)` and the Tower of Finite Lifts -/

/-- The real Hilbert space `ℓ²(ℕ, ℝ)` of square-summable real sequences. -/
abbrev l2 : Type := lp (fun _ : ℕ => ℝ) 2

/-- The `n`-th standard unit vector `eₙ ∈ ℓ²(ℕ, ℝ)`. -/
noncomputable def stdBasis (n : ℕ) : l2 :=
  lp.single 2 n (1 : ℝ)

@[simp]
theorem stdBasis_apply (n k : ℕ) : stdBasis n k = if k = n then (1 : ℝ) else 0 := by
  simp only [stdBasis, lp.single_apply]
  by_cases h : k = n
  · subst h; simp
  · simp [h]

@[simp]
theorem stdBasis_apply_self (n : ℕ) : stdBasis n n = 1 := by
  simp [stdBasis]

theorem stdBasis_apply_ne {n k : ℕ} (h : k ≠ n) : stdBasis n k = 0 := by
  simp [stdBasis_apply, h]

/-- Scaling the `n`-th standard basis vector reproduces `lp.single 2 n a`. -/
theorem smul_stdBasis (n : ℕ) (a : ℝ) : a • stdBasis n = lp.single 2 n a := by
  rw [stdBasis, ← lp.single_smul, smul_eq_mul, mul_one]

/-- The `n`-th finite lift stage in `ℓ²(ℕ, ℝ)`: the span of the first `n` standard
    basis vectors `e₀, …, eₙ₋₁`. -/
noncomputable def finiteStage (n : ℕ) : Submodule ℝ l2 :=
  Submodule.span ℝ (stdBasis '' (Finset.range n : Set ℕ))

/-- The countable union of all finite lift stages in `ℓ²(ℕ, ℝ)`. -/
noncomputable def finiteLiftUnion : Set l2 :=
  ⋃ n : ℕ, (finiteStage n : Set l2)

/-- The linear span of the entire standard basis in `ℓ²(ℕ, ℝ)`. -/
noncomputable def finiteLiftSubmodule : Submodule ℝ l2 :=
  Submodule.span ℝ (Set.range stdBasis)

/-- The set of finitely supported sequences inside `ℓ²(ℕ, ℝ)`. -/
def finitelySupported : Set l2 :=
  {x : l2 | (Function.support (x : ℕ → ℝ)).Finite}

theorem finiteStage_mono : Monotone finiteStage := by
  intro m n hmn
  apply Submodule.span_mono
  apply Set.image_mono
  intro k hk
  simp only [Finset.mem_coe, Finset.mem_range] at hk ⊢
  exact lt_of_lt_of_le hk hmn

theorem stdBasis_mem_finiteStage {k n : ℕ} (hk : k < n) : stdBasis k ∈ finiteStage n := by
  apply Submodule.subset_span
  exact ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr hk), rfl⟩

/-- The `n`-th finite truncation of a vector `x ∈ ℓ²(ℕ, ℝ)`. -/
noncomputable def finiteTrunc (n : ℕ) (x : l2) : l2 :=
  ∑ i ∈ Finset.range n, (x i) • stdBasis i

theorem finiteTrunc_mem_finiteStage (n : ℕ) (x : l2) : finiteTrunc n x ∈ finiteStage n := by
  unfold finiteTrunc
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
  exact stdBasis_mem_finiteStage (Finset.mem_range.mp hi)

/-- Coordinate evaluation commutes with finite sums in `ℓ²(ℕ, ℝ)`. -/
theorem lp_sum_apply {ι : Type*} (s : Finset ι) (f : ι → l2) (k : ℕ) :
    (∑ j ∈ s, f j : l2) k = ∑ j ∈ s, f j k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, lp.coeFn_add, Pi.add_apply, ih]

theorem finiteTrunc_apply (n : ℕ) (x : l2) (k : ℕ) :
    finiteTrunc n x k = if k < n then x k else 0 := by
  unfold finiteTrunc
  rw [lp_sum_apply]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, stdBasis_apply, mul_ite, mul_one, mul_zero]
  by_cases hk : k < n
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [Ne.symm hik]
    · intro hkn; exact absurd (Finset.mem_range.mpr hk) hkn
  · simp only [hk, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro i hi
    have hik : k ≠ i := fun h => hk (h ▸ Finset.mem_range.mp hi)
    simp [hik]

theorem apply_eq_zero_of_mem_finiteStage {n : ℕ} {x : l2} (hx : x ∈ finiteStage n)
    {k : ℕ} (hk : n ≤ k) : x k = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨i, hi, rfl⟩
    have hin : i < n := Finset.mem_range.mp (Finset.mem_coe.mp hi)
    exact stdBasis_apply_ne (Nat.ne_of_gt (lt_of_lt_of_le hin hk))
  | zero => simp
  | add y z _ _ ihy ihz =>
    rw [lp.coeFn_add, Pi.add_apply, ihy, ihz, add_zero]
  | smul c y _ ihy =>
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ihy, mul_zero]

/-- The union of all finite lift stages coincides with the span of the standard basis. -/
theorem finiteLiftUnion_eq_span : finiteLiftUnion = (finiteLiftSubmodule : Set l2) := by
  ext x
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, hx⟩
    have hle : finiteStage n ≤ finiteLiftSubmodule :=
      Submodule.span_mono (Set.image_subset_range stdBasis _)
    exact hle hx
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨k, rfl⟩
      exact Set.mem_iUnion.mpr ⟨k + 1, stdBasis_mem_finiteStage (Nat.lt_succ_self k)⟩
    | zero =>
      exact Set.mem_iUnion.mpr ⟨0, Submodule.zero_mem _⟩
    | add y z _ _ ihy ihz =>
      rcases Set.mem_iUnion.mp ihy with ⟨m, hm⟩
      rcases Set.mem_iUnion.mp ihz with ⟨n, hn⟩
      refine Set.mem_iUnion.mpr ⟨max m n, Submodule.add_mem _ ?_ ?_⟩
      · exact finiteStage_mono (le_max_left m n) hm
      · exact finiteStage_mono (le_max_right m n) hn
    | smul c y _ ihy =>
      rcases Set.mem_iUnion.mp ihy with ⟨n, hn⟩
      exact Set.mem_iUnion.mpr ⟨n, Submodule.smul_mem _ c hn⟩

/-- The union of all finite lift stages coincides with the set of finitely supported
    sequences in `ℓ²(ℕ, ℝ)`. -/
theorem finiteLiftUnion_eq_finitelySupported : finiteLiftUnion = finitelySupported := by
  ext x
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, hx⟩
    refine (Finset.finite_toSet (Finset.range n)).subset fun k hk => ?_
    simp only [Function.mem_support, ne_eq] at hk
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra hkn
    exact hk (apply_eq_zero_of_mem_finiteStage hx (Nat.le_of_not_lt hkn))
  · intro hx
    let s : Finset ℕ := hx.toFinset
    let N : ℕ := s.sup id + 1
    refine Set.mem_iUnion.mpr ⟨N, ?_⟩
    have hEq : x = finiteTrunc N x := by
      ext k
      rw [finiteTrunc_apply]
      by_cases hk : k < N
      · simp [hk]
      · simp only [hk, ↓reduceIte]
        by_contra hxk
        have hmem : k ∈ s := hx.mem_toFinset.mpr hxk
        have hle : k ≤ s.sup id := Finset.le_sup (f := id) hmem
        exact hk (Nat.lt_succ_of_le hle)
    rw [hEq]
    exact finiteTrunc_mem_finiteStage N x

/-- The standard basis vectors `stdBasis : ℕ → l2` are linearly independent over `ℝ`. -/
theorem linearIndependent_stdBasis : LinearIndependent ℝ stdBasis := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have heval : (∑ j ∈ s, g j • stdBasis j : l2) i = 0 := by
    rw [hg]; rfl
  rw [lp_sum_apply] at heval
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, stdBasis_apply,
    mul_ite, mul_one, mul_zero] at heval
  rw [Finset.sum_eq_single i] at heval
  · simpa using heval
  · intro j _ hji; simp [Ne.symm hji]
  · intro hni; exact absurd hi hni

/-- `ℓ²(ℕ, ℝ)` is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_l2 : ¬ FiniteDimensional ℝ l2 := by
  intro hfin
  have hge : Cardinal.aleph0 ≤ Module.rank ℝ l2 := by
    simpa [Cardinal.mk_nat] using linearIndependent_stdBasis.cardinal_lift_le_rank
  have hlt : Module.rank ℝ l2 < Cardinal.aleph0 := Module.rank_lt_aleph0 ℝ l2
  exact not_lt_of_ge hge hlt

/-! ## Section 1: T1 — No Stage Is the Whole -/

/-- The `n`-th stage of a tower obtained from a base subspace `V₀` by successively adjoining
    increments `W 0, W 1, …`. -/
def liftTower {𝕜 E : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (V₀ : Submodule 𝕜 E) (W : ℕ → Submodule 𝕜 E) : ℕ → Submodule 𝕜 E
  | 0 => V₀
  | n + 1 => liftTower V₀ W n ⊔ W n

/-- Starting from a finite-dimensional base subspace `V₀` and adjoining a finite-dimensional
    increment `W n` at each step keeps every finite stage `n : ℕ` finite-dimensional. -/
theorem finiteLiftTower_finiteDimensional {𝕜 E : Type*} [DivisionRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E]
    (V₀ : Submodule 𝕜 E) [hV₀ : FiniteDimensional 𝕜 V₀]
    (W : ℕ → Submodule 𝕜 E) [hW : ∀ n, FiniteDimensional 𝕜 (W n)] :
    ∀ n : ℕ, FiniteDimensional 𝕜 (liftTower V₀ W n) := by
  intro n
  induction n with
  | zero => exact hV₀
  | succ k ih =>
    dsimp [liftTower]
    exact @Submodule.finite_sup 𝕜 E _ _ _ (liftTower V₀ W k) (W k) ih (hW k)

/-- Every finite-dimensional subspace of an infinite-dimensional vector space is strictly
    proper: no finite-dimensional stage equals the whole space. -/
theorem stage_ne_top_of_infiniteDimensional {𝕜 E : Type*} [DivisionRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E]
    (hinf : ¬ FiniteDimensional 𝕜 E) (V : Submodule 𝕜 E) [FiniteDimensional 𝕜 V] :
    V ≠ ⊤ := by
  intro htop
  apply hinf
  have e : (V : Type _) ≃ₗ[𝕜] E :=
    (LinearEquiv.ofEq V ⊤ htop).trans Submodule.topEquiv
  exact Module.Finite.equiv e

/-- Every finite lift stage `finiteStage n` in `ℓ²(ℕ, ℝ)` is finite-dimensional. -/
instance finiteStage_finiteDimensional (n : ℕ) : FiniteDimensional ℝ (finiteStage n) := by
  unfold finiteStage
  exact FiniteDimensional.span_of_finite ℝ ((Finset.finite_toSet (Finset.range n)).image stdBasis)

/-- No finite lift stage `finiteStage n` equals all of `ℓ²(ℕ, ℝ)`. -/
theorem finiteStage_ne_top (n : ℕ) : finiteStage n ≠ ⊤ :=
  stage_ne_top_of_infiniteDimensional not_finiteDimensional_l2 (finiteStage n)

/-- Witness that `finiteStage n` misses an explicit point of `ℓ²(ℕ, ℝ)`: namely `stdBasis n`. -/
theorem stdBasis_notMem_finiteStage (n : ℕ) : stdBasis n ∉ finiteStage n := by
  intro hmem
  have h0 : stdBasis n n = 0 := apply_eq_zero_of_mem_finiteStage hmem le_rfl
  rw [stdBasis_apply_self] at h0
  exact one_ne_zero h0

/-- The first infinite ordinal `ω` is a limit ordinal (citing Mathlib's `Ordinal.isSuccLimit_omega0`). -/
theorem omega0_isSuccLimit : Order.IsSuccLimit Ordinal.omega0 :=
  Ordinal.isSuccLimit_omega0

/-- The first infinite ordinal `ω` is not the successor of any ordinal. -/
theorem omega0_not_isSucc (o : Ordinal) : Order.succ o ≠ Ordinal.omega0 := by
  intro h
  have hlt : o < Ordinal.omega0 := by
    rw [← h]
    exact Order.lt_succ o
  have hsucc_lt : Order.succ o < Ordinal.omega0 :=
    Ordinal.isSuccLimit_omega0.succ_lt hlt
  rw [h] at hsucc_lt
  exact lt_irrefl _ hsucc_lt

/-- No finite ordinal `(n : Ordinal)` equals `ω`. -/
theorem natCast_ne_omega0 (n : ℕ) : (n : Ordinal) ≠ Ordinal.omega0 :=
  ne_of_lt (Ordinal.natCast_lt_omega0 n)

/-- **T1 (No stage is the whole)**: In any infinite-dimensional vector space `E`, every stage
    of a tower of finite-dimensional subspaces is strictly proper (`V n ≠ ⊤`); in particular
    every `finiteStage n` in `ℓ²(ℕ, ℝ)` is finite-dimensional and proper; and `ω` is a limit
    ordinal, never a successor. -/
theorem T1_no_stage_is_whole {𝕜 E : Type*} [DivisionRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] (hinf : ¬ FiniteDimensional 𝕜 E)
    (V : ℕ → Submodule 𝕜 E) [∀ n, FiniteDimensional 𝕜 (V n)] :
    (∀ n : ℕ, V n ≠ ⊤) ∧
    Order.IsSuccLimit Ordinal.omega0 ∧
    (∀ o : Ordinal, Order.succ o ≠ Ordinal.omega0) :=
  ⟨fun n => stage_ne_top_of_infiniteDimensional hinf (V n),
   omega0_isSuccLimit,
   omega0_not_isSucc⟩

/-! ## Section 2: T2 — Indistinguishable Under Every Finite Readout -/

/-- The finite truncations `finiteTrunc n x` converge in `ℓ²(ℕ, ℝ)` norm to `x`. -/
theorem tendsto_finiteTrunc (x : l2) :
    Tendsto (fun n : ℕ => finiteTrunc n x) atTop (𝓝 x) := by
  have hsum : HasSum (fun i : ℕ => (x i) • stdBasis i) x := by
    have h := lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) x
    convert h using 1
    funext i
    exact smul_stdBasis i (x i)
  exact hsum.tendsto_sum_nat

/-- The union of all finite lift stages is dense in `ℓ²(ℕ, ℝ)`. -/
theorem dense_finiteLiftUnion : Dense finiteLiftUnion := by
  intro x
  exact mem_closure_of_tendsto (tendsto_finiteTrunc x)
    (Eventually.of_forall fun n => Set.mem_iUnion.mpr ⟨n, finiteTrunc_mem_finiteStage n x⟩)

/-- The span of the standard basis is dense in `ℓ²(ℕ, ℝ)`. -/
theorem dense_finiteLiftSubmodule : Dense (finiteLiftSubmodule : Set l2) := by
  rw [← finiteLiftUnion_eq_span]
  exact dense_finiteLiftUnion

/-- The finitely supported sequences are dense in `ℓ²(ℕ, ℝ)`. -/
theorem dense_finitelySupported : Dense finitelySupported := by
  rw [← finiteLiftUnion_eq_finitelySupported]
  exact dense_finiteLiftUnion

/-- General finite-readout indistinguishability: if `S` is dense in a normed space `E`, then
    for every `x ∈ E`, every `ε > 0`, and every finite family `Φ` of continuous linear readouts
    into a normed space `F`, some `y ∈ S` matches all readouts of `x` within `ε`. -/
theorem exists_mem_matching_readouts_of_dense {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {S : Set E} (hS : Dense S)
    (x : E) {ε : ℝ} (hε : 0 < ε) (Φ : Finset (E →L[𝕜] F)) :
    ∃ y ∈ S, ∀ φ ∈ Φ, ‖φ x - φ y‖ < ε := by
  let U : Set E := ⋂ φ ∈ (Φ : Set (E →L[𝕜] F)), {y : E | ‖φ x - φ y‖ < ε}
  have hU_open : IsOpen U := by
    refine Φ.finite_toSet.isOpen_biInter fun φ _ => ?_
    exact isOpen_lt (continuous_const.sub φ.continuous).norm continuous_const
  have hxU : x ∈ U := by
    simp only [U, Set.mem_iInter, Finset.mem_coe, Set.mem_ofPred_eq, sub_self, norm_zero]
    intro _ _
    exact hε
  rcases hS.inter_open_nonempty U hU_open ⟨x, hxU⟩ with ⟨y, hyU, hyS⟩
  refine ⟨y, hyS, fun φ hφ => ?_⟩
  have := Set.mem_iInter₂.mp hyU φ (Finset.mem_coe.mpr hφ)
  exact this

/-- For every `x ∈ ℓ²(ℕ, ℝ)`, every `ε > 0`, and every finite family `Φ` of continuous linear
    readouts into a real seminormed space `F`, some point `y` at some finite lift stage `n`
    (depending on `x`, `ε`, and `Φ`) satisfies `‖φ x - φ y‖ < ε` for all `φ ∈ Φ`. -/
theorem finite_stage_matches_readouts_normed {F : Type*}
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (x : l2) {ε : ℝ} (hε : 0 < ε) (Φ : Finset (l2 →L[ℝ] F)) :
    ∃ n : ℕ, ∃ y ∈ finiteStage n, ∀ φ ∈ Φ, ‖φ x - φ y‖ < ε := by
  rcases exists_mem_matching_readouts_of_dense dense_finiteLiftUnion x hε Φ with ⟨y, hy, hmatch⟩
  rcases Set.mem_iUnion.mp hy with ⟨n, hyn⟩
  exact ⟨n, y, hyn, hmatch⟩

/-- For every `x ∈ ℓ²(ℕ, ℝ)`, every `ε > 0`, and every finite family `Φ` of continuous linear
    functionals on `ℓ²(ℕ, ℝ)`, some point `y` at some finite lift stage `n`
    (depending on `x`, `ε`, and `Φ`) satisfies `|φ x - φ y| < ε` for all `φ ∈ Φ`. -/
theorem finite_stage_matches_readouts
    (x : l2) {ε : ℝ} (hε : 0 < ε) (Φ : Finset (l2 →L[ℝ] ℝ)) :
    ∃ n : ℕ, ∃ y ∈ finiteStage n, ∀ φ ∈ Φ, |φ x - φ y| < ε := by
  simpa only [Real.norm_eq_abs] using finite_stage_matches_readouts_normed x hε Φ

/-- **T2 (Indistinguishable)**: The union of the finite lift stages (equivalently the span of
    the standard basis or the finitely supported sequences) is dense in `ℓ²(ℕ, ℝ)`, and for
    every `x ∈ ℓ²(ℕ, ℝ)`, every `ε > 0`, and every finite set `Φ` of continuous linear
    readouts, some finite-stage point matches all readouts of `x` within `ε`. -/
theorem T2_indistinguishable :
    Dense finiteLiftUnion ∧
    Dense (finiteLiftSubmodule : Set l2) ∧
    Dense finitelySupported ∧
    (∀ (x : l2) (ε : ℝ), 0 < ε → ∀ (Φ : Finset (l2 →L[ℝ] ℝ)),
      ∃ n : ℕ, ∃ y ∈ finiteStage n, ∀ φ ∈ Φ, |φ x - φ y| < ε) :=
  ⟨dense_finiteLiftUnion, dense_finiteLiftSubmodule, dense_finitelySupported,
   fun x _ hε Φ => finite_stage_matches_readouts x hε Φ⟩

/-! ## Section 3: T3 — Almost Nowhere (Meagre Union and No Countable Hamel Basis) -/

/-- Every closed proper subspace of a normed space over a nontrivially normed field is
    nowhere dense. -/
theorem submodule_isNowhereDense_of_isClosed_ne_top {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (V : Submodule 𝕜 E) (hclosed : IsClosed (V : Set E)) (hne : V ≠ ⊤) :
    IsNowhereDense (V : Set E) := by
  change interior (closure (V : Set E)) = ∅
  rw [hclosed.closure_eq]
  by_contra hne_int
  have hnonempty : (interior (V : Set E)).Nonempty := Set.nonempty_iff_ne_empty.mpr hne_int
  exact hne (V.eq_top_of_nonempty_interior' hnonempty)

/-- Every finite-dimensional subspace of an infinite-dimensional normed space over a complete
    nontrivially normed field is closed, proper, and nowhere dense. -/
theorem submodule_isNowhereDense_of_finiteDimensional {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hinf : ¬ FiniteDimensional 𝕜 E) (V : Submodule 𝕜 E) [FiniteDimensional 𝕜 V] :
    IsNowhereDense (V : Set E) :=
  submodule_isNowhereDense_of_isClosed_ne_top V
    (Submodule.isClosed_of_finiteDimensional V)
    (stage_ne_top_of_infiniteDimensional hinf V)

/-- Any countable union of finite-dimensional subspaces of an infinite-dimensional normed
    space over a complete nontrivially normed field is meagre. -/
theorem isMeagre_iUnion_finiteDimensional {𝕜 E ι : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [Countable ι]
    (hinf : ¬ FiniteDimensional 𝕜 E)
    (V : ι → Submodule 𝕜 E) [∀ i, FiniteDimensional 𝕜 (V i)] :
    IsMeagre (⋃ i : ι, (V i : Set E)) :=
  isMeagre_iUnion fun i => (submodule_isNowhereDense_of_finiteDimensional hinf (V i)).isMeagre

/-- Each finite lift stage `finiteStage n` is closed in `ℓ²(ℕ, ℝ)`. -/
theorem finiteStage_isClosed (n : ℕ) : IsClosed (finiteStage n : Set l2) :=
  Submodule.isClosed_of_finiteDimensional (finiteStage n)

/-- Each finite lift stage `finiteStage n` is nowhere dense in `ℓ²(ℕ, ℝ)`. -/
theorem finiteStage_isNowhereDense (n : ℕ) : IsNowhereDense (finiteStage n : Set l2) :=
  submodule_isNowhereDense_of_finiteDimensional not_finiteDimensional_l2 (finiteStage n)

/-- The union of all finite lift stages is meagre in `ℓ²(ℕ, ℝ)`. -/
theorem isMeagre_finiteLiftUnion : IsMeagre finiteLiftUnion :=
  isMeagre_iUnion_finiteDimensional not_finiteDimensional_l2 finiteStage

/-- The span of the standard basis is meagre in `ℓ²(ℕ, ℝ)`. -/
theorem isMeagre_finiteLiftSubmodule : IsMeagre (finiteLiftSubmodule : Set l2) := by
  rw [← finiteLiftUnion_eq_span]
  exact isMeagre_finiteLiftUnion

/-- The set of finitely supported sequences is meagre in `ℓ²(ℕ, ℝ)`. -/
theorem isMeagre_finitelySupported : IsMeagre finitelySupported := by
  rw [← finiteLiftUnion_eq_finitelySupported]
  exact isMeagre_finiteLiftUnion

/-- Because `ℓ²(ℕ, ℝ)` is a complete metric space (hence a Baire space), the complement of
    the finite-lift union is residual and dense. -/
theorem dense_compl_finiteLiftUnion : Dense finiteLiftUnionᶜ :=
  dense_of_mem_residual isMeagre_finiteLiftUnion

/-- The finite-lift union does not cover `ℓ²(ℕ, ℝ)`: there exist points unreachable at every
    finite stage. -/
theorem finiteLiftUnion_ne_univ : finiteLiftUnion ≠ Set.univ := by
  intro h
  have hmeagre : IsMeagre (Set.univ : Set l2) := h ▸ isMeagre_finiteLiftUnion
  exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty hmeagre

/-- **No countable Hamel basis**: A complete infinite-dimensional normed space over a complete
    nontrivially normed field admits no countable Hamel basis. -/
theorem no_countable_hamel_basis {𝕜 E ι : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (hinf : ¬ FiniteDimensional 𝕜 E) [Countable ι] :
    IsEmpty (Module.Basis ι 𝕜 E) := by
  refine ⟨fun b => ?_⟩
  let V : Finset ι → Submodule 𝕜 E := fun s => Submodule.span 𝕜 (b '' (s : Set ι))
  have hfin : ∀ s : Finset ι, FiniteDimensional 𝕜 (V s) := fun s =>
    FiniteDimensional.span_of_finite 𝕜 (s.finite_toSet.image b)
  have huniv : (Set.univ : Set E) = ⋃ s : Finset ι, (V s : Set E) := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, SetLike.mem_coe, true_iff]
    set s : Finset ι := (b.repr x).support
    refine ⟨s, ?_⟩
    have hrepr : ∑ i ∈ s, (b.repr x i) • b i = x := by
      simpa [s, Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr x
    rw [← hrepr]
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩
  have hmeagre : IsMeagre (Set.univ : Set E) := by
    rw [huniv]
    exact @isMeagre_iUnion_finiteDimensional 𝕜 E (Finset ι) _ _ _ _ inferInstance hinf V hfin
  exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty hmeagre

/-- Every Hamel basis of a complete infinite-dimensional normed space over a complete
    nontrivially normed field has an uncountable index set. -/
theorem not_countable_of_hamel_basis {𝕜 E ι : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (hinf : ¬ FiniteDimensional 𝕜 E) (b : Module.Basis ι 𝕜 E) :
    ¬ Countable ι :=
  fun _ => (no_countable_hamel_basis (𝕜 := 𝕜) (E := E) hinf).false b

/-- The algebraic dimension (`Module.rank`) of any complete infinite-dimensional normed space
    over a complete nontrivially normed field is strictly uncountable (`ℵ₀ < rank`). -/
theorem aleph0_lt_rank_of_complete_infiniteDimensional {𝕜 : Type*} {E : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (hinf : ¬ FiniteDimensional 𝕜 E) :
    Cardinal.aleph0 < Module.rank 𝕜 E := by
  by_contra hle
  have hle' : Module.rank 𝕜 E ≤ Cardinal.aleph0 := not_lt.mp hle
  let b := Module.Basis.ofVectorSpace 𝕜 E
  have hmk : Cardinal.mk (Module.Basis.ofVectorSpaceIndex 𝕜 E) ≤ Cardinal.aleph0 := by
    rwa [← b.mk_eq_rank''] at hle'
  have hcount : Countable (Module.Basis.ofVectorSpaceIndex 𝕜 E) :=
    Cardinal.le_aleph0_iff_set_countable.mp (by simpa using hmk) |>.to_subtype
  exact not_countable_of_hamel_basis hinf b hcount

/-- `ℓ²(ℕ, ℝ)` admits no countable Hamel basis over `ℝ`. -/
theorem l2_no_countable_hamel_basis {ι : Type*} [Countable ι] :
    IsEmpty (Module.Basis ι ℝ l2) :=
  no_countable_hamel_basis not_finiteDimensional_l2

/-- **T3 (Almost nowhere)**: Every finite lift stage in `ℓ²(ℕ, ℝ)` is closed, proper, and
    nowhere dense; their union is meagre in `ℓ²(ℕ, ℝ)` with dense complement; and `ℓ²(ℕ, ℝ)`
    admits no countable Hamel basis (`ℵ₀ < Module.rank ℝ l2`). -/
theorem T3_almost_nowhere :
    (∀ n : ℕ, IsClosed (finiteStage n : Set l2) ∧ finiteStage n ≠ ⊤ ∧
      IsNowhereDense (finiteStage n : Set l2)) ∧
    IsMeagre finiteLiftUnion ∧
    Dense finiteLiftUnionᶜ ∧
    Cardinal.aleph0 < Module.rank ℝ l2 :=
  ⟨fun n => ⟨finiteStage_isClosed n, finiteStage_ne_top n, finiteStage_isNowhereDense n⟩,
   isMeagre_finiteLiftUnion,
   dense_compl_finiteLiftUnion,
   aleph0_lt_rank_of_complete_infiniteDimensional not_finiteDimensional_l2⟩

/-! ## Section 4: T4 — Headline Theorem (Dense Yet Meagre) -/

/-- **T4 (Headline)**: In `ℓ²(ℕ, ℝ)`, every finite set of continuous linear readouts of every
    point is matched within any `ε > 0` by a finite lift, and yet the set of all points
    reachable by finite lifts is meagre. -/
theorem T4_finite_lifts_headline :
    (∀ (x : l2) (ε : ℝ), 0 < ε → ∀ (Φ : Finset (l2 →L[ℝ] ℝ)),
      ∃ n : ℕ, ∃ y ∈ finiteStage n, ∀ φ ∈ Φ, |φ x - φ y| < ε) ∧
    IsMeagre finiteLiftUnion :=
  ⟨fun x _ hε Φ => finite_stage_matches_readouts x hε Φ, isMeagre_finiteLiftUnion⟩

/-- Expanded headline statement: the set of finite-lift points in `ℓ²(ℕ, ℝ)` is simultaneously
    dense, meagre, has dense complement, and matches every finite family of continuous linear
    readouts of every point within arbitrary tolerance. -/
theorem T4_finite_lifts_dense_yet_meagre :
    Dense finiteLiftUnion ∧
    IsMeagre finiteLiftUnion ∧
    Dense finiteLiftUnionᶜ ∧
    (∀ (x : l2) (ε : ℝ), 0 < ε → ∀ (Φ : Finset (l2 →L[ℝ] ℝ)),
      ∃ n : ℕ, ∃ y ∈ finiteStage n, ∀ φ ∈ Φ, |φ x - φ y| < ε) :=
  ⟨dense_finiteLiftUnion, isMeagre_finiteLiftUnion, dense_compl_finiteLiftUnion,
   fun x _ hε Φ => finite_stage_matches_readouts x hε Φ⟩

/-! ## Section 5: T5 — Finitely Parameterised Continuous Systems -/

/-- Every compact subset of an infinite-dimensional normed space over a complete nontrivially
    normed field is nowhere dense (via Riesz's theorem `FiniteDimensional.of_isCompact_closedBall`). -/
theorem isCompact_isNowhereDense_of_infiniteDimensional {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hinf : ¬ FiniteDimensional 𝕜 E) {K : Set E} (hK : IsCompact K) :
    IsNowhereDense K := by
  change interior (closure K) = ∅
  rw [hK.isClosed.closure_eq]
  by_contra hne
  rcases Set.nonempty_iff_ne_empty.mpr hne with ⟨x, hx⟩
  rcases Metric.isOpen_iff.mp isOpen_interior x hx with ⟨r, hr, hball⟩
  have hsub : Metric.closedBall x (r / 2) ⊆ K :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans (hball.trans interior_subset)
  have hcomp : IsCompact (Metric.closedBall x (r / 2)) :=
    hK.of_isClosed_subset Metric.isClosed_closedBall hsub
  exact hinf (FiniteDimensional.of_isCompact_closedBall 𝕜 (half_pos hr) hcomp)

/-- Every `σ`-compact subset of an infinite-dimensional normed space over a complete
    nontrivially normed field is meagre. -/
theorem isSigmaCompact_isMeagre_of_infiniteDimensional {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hinf : ¬ FiniteDimensional 𝕜 E) {S : Set E} (hS : IsSigmaCompact S) :
    IsMeagre S := by
  rcases hS with ⟨K, hK, rfl⟩
  exact isMeagre_iUnion fun n =>
    (isCompact_isNowhereDense_of_infiniteDimensional hinf (hK n)).isMeagre

/-- The image of any continuous map from a `σ`-compact space into an infinite-dimensional
    normed space over a complete nontrivially normed field is meagre. -/
theorem isMeagre_range_of_continuous_sigmaCompact {𝕜 E X : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace X] [SigmaCompactSpace X]
    (hinf : ¬ FiniteDimensional 𝕜 E) {f : X → E} (hf : Continuous f) :
    IsMeagre (Set.range f) :=
  isSigmaCompact_isMeagre_of_infiniteDimensional hinf (isSigmaCompact_range hf)

/-- In an infinite-dimensional Banach space over a complete nontrivially normed field,
    the complement of any continuous image of a `σ`-compact space is residual and dense. -/
theorem dense_compl_range_of_continuous_sigmaCompact {𝕜 E X : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [TopologicalSpace X] [SigmaCompactSpace X]
    (hinf : ¬ FiniteDimensional 𝕜 E) {f : X → E} (hf : Continuous f) :
    Dense (Set.range f)ᶜ :=
  dense_of_mem_residual (isMeagre_range_of_continuous_sigmaCompact hinf hf)

/-- No continuous map from a `σ`-compact space surjects onto an infinite-dimensional Banach
    space over a complete nontrivially normed field. -/
theorem not_surjective_of_continuous_sigmaCompact {𝕜 E X : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [TopologicalSpace X] [SigmaCompactSpace X]
    (hinf : ¬ FiniteDimensional 𝕜 E) {f : X → E} (hf : Continuous f) :
    ¬ Function.Surjective f := by
  intro hsurj
  have hmeagre : IsMeagre (Set.univ : Set E) := by
    rw [← hsurj.range_eq]
    exact isMeagre_range_of_continuous_sigmaCompact hinf hf
  exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty hmeagre

/-- Every compact subset of `ℓ²(ℕ, ℝ)` is nowhere dense. -/
theorem isCompact_isNowhereDense_l2 {K : Set l2} (hK : IsCompact K) :
    IsNowhereDense K :=
  isCompact_isNowhereDense_of_infiniteDimensional not_finiteDimensional_l2 hK

/-- The image of any continuous map from any `σ`-compact parameter space into `ℓ²(ℕ, ℝ)`
    is meagre. -/
theorem isMeagre_range_sigmaCompact_l2 {X : Type*} [TopologicalSpace X] [SigmaCompactSpace X]
    {f : X → l2} (hf : Continuous f) :
    IsMeagre (Set.range f) :=
  isMeagre_range_of_continuous_sigmaCompact not_finiteDimensional_l2 hf

/-- Any finitely parameterised continuous family `f : ℝᵈ → ℓ²(ℕ, ℝ)` reaches only a meagre
    subset of `ℓ²(ℕ, ℝ)`. -/
theorem isMeagre_range_fin_real_l2 {d : ℕ} {f : (Fin d → ℝ) → l2} (hf : Continuous f) :
    IsMeagre (Set.range f) :=
  isMeagre_range_sigmaCompact_l2 hf

/-- Any continuous map from `d`-dimensional Euclidean space into `ℓ²(ℕ, ℝ)` reaches only a
    meagre subset of `ℓ²(ℕ, ℝ)`. -/
theorem isMeagre_range_euclidean_l2 {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → l2}
    (hf : Continuous f) :
    IsMeagre (Set.range f) :=
  isMeagre_range_sigmaCompact_l2 hf

/-- Even a countable family of finitely parameterised continuous maps `f_k : ℝ^{d_k} → ℓ²(ℕ, ℝ)`
    (with arbitrary growing parameter counts `d_k`) together reaches only a meagre subset of
    `ℓ²(ℕ, ℝ)`. -/
theorem isMeagre_iUnion_range_fin_real_l2 {d : ℕ → ℕ}
    {f : ∀ k, (Fin (d k) → ℝ) → l2} (hf : ∀ k, Continuous (f k)) :
    IsMeagre (⋃ k : ℕ, Set.range (f k)) :=
  isMeagre_iUnion fun k => isMeagre_range_fin_real_l2 (hf k)

/-- **T5 (Finitely parameterised systems)**: In `ℓ²(ℕ, ℝ)`, every compact set is nowhere dense;
    every continuous finite-parameter family `f : ℝᵈ → ℓ²(ℕ, ℝ)` has meagre image, dense
    complement, and fails to be surjective; and even the union of any countable collection of
    such finite-parameter families remains meagre with dense complement. -/
theorem T5_finitely_parameterised_systems :
    (∀ K : Set l2, IsCompact K → IsNowhereDense K) ∧
    (∀ (d : ℕ) (f : (Fin d → ℝ) → l2), Continuous f →
      IsMeagre (Set.range f) ∧ Dense (Set.range f)ᶜ ∧ ¬ Function.Surjective f) ∧
    (∀ (d : ℕ → ℕ) (f : ∀ k, (Fin (d k) → ℝ) → l2), (∀ k, Continuous (f k)) →
      IsMeagre (⋃ k : ℕ, Set.range (f k)) ∧ Dense (⋃ k : ℕ, Set.range (f k))ᶜ) :=
  ⟨fun _ hK => isCompact_isNowhereDense_l2 hK,
   fun _ _ hf =>
     ⟨isMeagre_range_fin_real_l2 hf,
      dense_compl_range_of_continuous_sigmaCompact not_finiteDimensional_l2 hf,
      not_surjective_of_continuous_sigmaCompact not_finiteDimensional_l2 hf⟩,
   fun _ _ hf =>
     ⟨isMeagre_iUnion_range_fin_real_l2 hf,
      dense_of_mem_residual (isMeagre_iUnion_range_fin_real_l2 hf)⟩⟩

end Unification.BitFromIt.FiniteLifts
