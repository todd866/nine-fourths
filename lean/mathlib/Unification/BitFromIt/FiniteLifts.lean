import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Finite Lifts vs the Infinite-Dimensional Whole

Every finite stage in a tower of finite-dimensional lifts inside an infinite-dimensional
space stays strictly finite-dimensional, and the first infinite ordinal `ω` is a limit
ordinal rather than a successor. Yet in `ℓ²(ℕ, ℝ)`, the countable union of all finite stages
(the span of the standard basis, equivalently the finitely supported sequences) is both
**dense** — matching every finite set of continuous linear readouts of any point within any
positive tolerance — and **meagre** (a countable union of closed proper subspaces, each
nowhere dense). Moreover, no complete infinite-dimensional normed space admits a countable
Hamel basis, and every compact subset of an infinite-dimensional normed space is nowhere
dense, so the image of any continuous map from a `σ`-compact parameter space (such as `ℝᵈ`)
into `ℓ²(ℕ, ℝ)` is meagre.

## Main Results
- **T1 (No stage is the whole)**: `finiteLiftTower_finiteDimensional`,
  `stage_ne_top_of_infiniteDimensional`, `finiteStage_finiteDimensional`,
  `finiteStage_ne_top`, `omega0_isSuccLimit`, `omega0_not_isSucc`,
  `T1_no_stage_is_whole`.
- **T2 (Indistinguishable)**: `tendsto_finiteTrunc`, `dense_finiteLiftUnion`,
  `dense_finiteLiftSubmodule`, `dense_finitelySupported`,
  `finite_stage_matches_readouts_normed`, `finite_stage_matches_readouts`,
  `T2_indistinguishable`.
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

/-- Every finite collection of continuous linear readouts (into any real normed space `F`) of
    any point `x ∈ ℓ²(ℕ, ℝ)` is matched within `ε` by a point at some finite lift stage `n`. -/
theorem finite_stage_matches_readouts_normed {F : Type*}
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (x : l2) {ε : ℝ} (hε : 0 < ε) (Φ : Finset (l2 →L[ℝ] F)) :
    ∃ n : ℕ, ∃ y ∈ finiteStage n, ∀ φ ∈ Φ, ‖φ x - φ y‖ < ε := by
  rcases exists_mem_matching_readouts_of_dense dense_finiteLiftUnion x hε Φ with ⟨y, hy, hmatch⟩
  rcases Set.mem_iUnion.mp hy with ⟨n, hyn⟩
  exact ⟨n, y, hyn, hmatch⟩

/-- Every finite collection of continuous linear functionals on `ℓ²(ℕ, ℝ)` evaluated at any
    point `x ∈ ℓ²(ℕ, ℝ)` is matched within `ε` by a point at some finite lift stage `n`. -/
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

end Unification.BitFromIt.FiniteLifts
