import Unification.RecordDimension

/-!
# Bridging the record's own order to lattice packing and order dimension

Tests whether the last open input of `Unification.RecordDimension` (`NineFourthsBridge`)
can be discharged by treating `ProdGrid m` itself as a lattice region `gridBox m ⊆ ℤ^k`
with local cover steps.

## Main results

1. **Embedding & local cover steps (§1):** `ProdGrid m` embeds order-isomorphically as
   `gridBox m ⊆ ℤ^k` (`gridEmbed`, `image_gridEmbed_eq_gridBox`, `card_gridBox`). Every
   `OneStep` of any finite strictly-acyclic diamond `StepSystem` (and in particular
   `crossingStepSys` from `Chains.lean`) transports to `UnitStep` in `ℤ^k`, changing one
   coordinate by `+1`, which is `Local` (`commutingSteps_oneStep_unitStep`, `unitStep_local`).
2. **Permutation analysis (§2):**
   - *Negative:* no single map (hence no `Equiv.Perm`) matches all cover steps at once
     (`no_single_map_matches_all_unitSteps`); no injection maps level `0` onto level `1`
     (`no_inj_level_zero_to_one`); and exact Mirsky thrift `|ProdGrid m| = height * width`
     fails whenever two chains have length `≥ 2` (`prodGrid_not_mirsky_saturated`).
   - *Positive:* each single step kind `i : Fin k` extends to `shiftPerm i : Equiv.Perm (Fin k → ℤ)`,
     which is `Local`, matches `UnitStep`, satisfies `EvacuatesForever (shiftPerm i) (gridBox m) (m i + 1)`,
     has `crossCount = ∏_{j ≠ i} (m j + 1)`, and satisfies exact thrift
     `crossCount * (m i + 1) = (gridBox m).card`. Moreover, on `gridBox m`, `IsFat β`
     automatically bounds every chain length `2 * r + 1 ≤ m i + 1 ≤ β * (2 * r + 1)`,
     discharging `EventualFast` (`gridBox_isFat_chain_bounds`) and feeding directly into
     `Packing` and `Fat` (`gridBox_shift_nine_fourths_dim_eq_three`).
3. **Monotone local step relations without `Equiv.Perm` (§3):**
   Replacing `(Equiv.Perm, Local, Evacuates)` by `(Step, LocalRel, MonoRel, RelEvacuates)`
   preserves the exact diameter speed limit `2 * r + 1 ≤ T` (`mono_localRel_evacuate_ball_time_ge`)
   and the full `Fat` pipeline to `d = 3` (`nine_fourths_mono_localRel_fat_dim_eq_three`).
   Without monotonicity or bijectivity, `LocalRel` alone gives the sharp radius bound `r + 1 ≤ T`
   (`localRel_evacuate_ball_time_ge`, `radial_nonbijective_sharp`). For universal path exit
   (`NoInBoxPath UnitStep`), `D * (2 * r) + 1 ≤ T` (`unitStep_noInBoxPath_ball_time_ge`).
4. **Order-theoretic counts and exact agreement of the two routes (§4):**
   For `ProdGrid (m n)` with `|ProdGrid (m n)| ≍ n^3` and largest rank level
   `maxLevelCard (m n) ≍ n^(9/4)`:
   - *Lower bound unconditionally:* `4 ≤ k` (`3 ≤ k - 1`) without fatness, thrift, or equal chains
     (`order_route_four_le_k`).
   - *Upper bound needs balance:* `sevenLengths` (`k = 7`) achieves `|grid| = L^8`,
     `maxLevelCard = width = L^6 = |grid|^(3/4)` (`seven_chains_maxLevel_counterexample`).
   - *Saturation & fatness:* width-exponent saturation `(k - 1)/k` forces equal chain exponents
     `log (m n i + 1) / log |grid| → 1/k` (`maxLevel_saturation_forces_equal_exponents`);
     on a `UniformlyFat` box family `gridBox (m n)`, `maxLevelCard`, `width`, and
     `crossCount (shiftPerm 0)` are Θ-equivalent (`gridBox_isFat_level_shift_sandwich`),
     and both Route 1 (`Fat` + `shiftPerm 0`) and Route 2 (`OrderDim` + `maxLevelCard`)
     agree identically on `k = 4`, `d = k - 1 = 3` (`two_routes_dim_formula_iff`,
     `two_routes_agree_on_fat_gridBox`).
5. **The `crossingStepSys` dimension-mismatch diagnostic (§5):**
   For `crossingStepSys σ Q K` (`Chains.lean`), the `ProdGrid` dimension is `k = K.card`
   (the crossing-link count `V`) and `|Reachable| = ∏ (exitDepth + 1) ≥ 2 ^ K.card`,
   while the number of registered sites in `Q` is `height - 1 = ∑ exitDepth`
   (`crossingStepSys_card_ge_two_pow`, `crossingStepSys_height_eq_sum_exitDepth`).
   Thus `|ProdGrid m| = n^3` with constant `k = 4` comes from `commutingSteps_orderIso_prodGrid`
   on a 4-kind commuting step system whose reachable states are the `n^3` registrations,
   not from `crossingStepSys` on `V = n^(9/4)` crossing links.
-/

namespace Unification.RecordDimension.Bridge

open Finset Filter Topology
open Unification.RecordDimension.Chains
open Unification.RecordDimension.Packing
open Unification.RecordDimension.Fat
open Unification.RegistrationCore
open Unification.RegistrationCore.HorizonCollapse
open Unification.SpaceTimeSplit
open Unification.MeshBridge
open Unification.NineFourthsTime

noncomputable section

attribute [local instance 10] Classical.propDecidable

/-! ## §1. Embedding `ProdGrid m` into `ℤ^k` and Local Cover Steps -/

section Embed

/-- Canonical embedding of `ProdGrid m` into the integer lattice `ℤ^k`. -/
def gridEmbed {k : ℕ} {m : Fin k → ℕ} (x : ProdGrid m) : Fin k → ℤ :=
  fun i => (x i : ℤ)

/-- The finite lattice box `∏ i, [0, m i]` in `ℤ^k`. -/
def gridBox {k : ℕ} (m : Fin k → ℕ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset fun i => Finset.Ico (0 : ℤ) ((m i : ℤ) + 1)

theorem mem_gridBox_iff {k : ℕ} (m : Fin k → ℕ) (z : Fin k → ℤ) :
    z ∈ gridBox m ↔ ∀ i : Fin k, 0 ≤ z i ∧ z i ≤ (m i : ℤ) := by
  simp only [gridBox, Fintype.mem_piFinset, Finset.mem_Ico]
  constructor <;> intro h i <;> have := h i <;> omega

theorem gridEmbed_mem_gridBox {k : ℕ} {m : Fin k → ℕ} (x : ProdGrid m) :
    gridEmbed x ∈ gridBox m := by
  rw [mem_gridBox_iff]
  intro i
  have hlt := (x i).isLt
  simp only [gridEmbed]
  omega

theorem gridEmbed_injective {k : ℕ} (m : Fin k → ℕ) :
    Function.Injective (gridEmbed (m := m)) := by
  intro x y h
  funext i
  have hi : ((x i : ℕ) : ℤ) = ((y i : ℕ) : ℤ) := congrFun h i
  exact Fin.ext (by exact_mod_cast hi)

theorem gridEmbed_le_iff {k : ℕ} {m : Fin k → ℕ} (x y : ProdGrid m) :
    x ≤ y ↔ gridEmbed x ≤ gridEmbed y := by
  constructor
  · intro h i
    simp only [gridEmbed]
    exact_mod_cast Fin.le_def.mp (h i)
  · intro h i
    have hi := h i
    simp only [gridEmbed] at hi
    exact Fin.le_def.mpr (by exact_mod_cast hi)

theorem image_gridEmbed_eq_gridBox {k : ℕ} (m : Fin k → ℕ) :
    (univ : Finset (ProdGrid m)).image gridEmbed = gridBox m := by
  ext z
  simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_gridBox_iff]
  constructor
  · rintro ⟨x, rfl⟩ i
    have := (x i).isLt
    simp only [gridEmbed]; omega
  · intro hz
    refine ⟨fun i => ⟨(z i).toNat, by have := hz i; omega⟩, ?_⟩
    funext i
    have := hz i
    simp only [gridEmbed]; omega

theorem card_gridBox {k : ℕ} (m : Fin k → ℕ) :
    (gridBox m).card = ∏ i : Fin k, (m i + 1) := by
  rw [← image_gridEmbed_eq_gridBox, Finset.card_image_of_injective _ (gridEmbed_injective m),
    card_prodGrid]

theorem gridBox_const_eq_box (k m₀ : ℕ) :
    gridBox (fun _ : Fin k => m₀) = HorizonCollapse.box k (m₀ + 1) := by
  ext z
  simp only [gridBox, HorizonCollapse.box, Fintype.mem_piFinset, Finset.mem_Ico]
  push_cast
  rfl

/-- A single-coordinate `+1` lattice step on `ℤ^k`. -/
def UnitStep {k : ℕ} (x y : Fin k → ℤ) : Prop :=
  ∃ i : Fin k, y = x + Pi.single i 1

/-- Cover step inside `ProdGrid m`: increment one coordinate by `1`, keep all others fixed. -/
def GridCoverStep {k : ℕ} (m : Fin k → ℕ) (x y : ProdGrid m) : Prop :=
  ∃ i : Fin k, (y i : ℕ) = (x i : ℕ) + 1 ∧ ∀ j ≠ i, y j = x j

theorem gridCoverStep_iff_unitStep {k : ℕ} {m : Fin k → ℕ} (x y : ProdGrid m) :
    GridCoverStep m x y ↔ UnitStep (gridEmbed x) (gridEmbed y) := by
  constructor
  · rintro ⟨i, hi, hrest⟩
    refine ⟨i, funext fun j => ?_⟩
    by_cases hji : j = i
    · subst hji
      simp [gridEmbed, Pi.single_eq_same, hi]
    · simp [gridEmbed, Pi.single_eq_of_ne hji, hrest j hji]
  · rintro ⟨i, heq⟩
    refine ⟨i, ?_, ?_⟩
    · have := congrFun heq i
      simp only [gridEmbed, Pi.add_apply, Pi.single_eq_same] at this
      exact_mod_cast this
    · intro j hji
      have := congrFun heq j
      simp only [gridEmbed, Pi.add_apply, Pi.single_eq_of_ne hji, add_zero] at this
      exact Fin.ext (by exact_mod_cast this)

/-- Every `UnitStep` is `Local` (`ℓ_∞` step `≤ 1`), monotone, and has exact `ℓ_1` norm `1`. -/
theorem unitStep_local {k : ℕ} {x y : Fin k → ℤ} (h : UnitStep x y) :
    (∀ j : Fin k, |y j - x j| ≤ 1) ∧
      (∀ j : Fin k, x j ≤ y j) ∧
      (∑ j : Fin k, |y j - x j| = 1) := by
  obtain ⟨i, rfl⟩ := h
  refine ⟨fun j => ?_, fun j => ?_, ?_⟩
  · by_cases hji : j = i
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]
  · by_cases hji : j = i
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Every `OneStep` of a finite, strictly acyclic, diamond `StepSystem` transports under
`commutingSteps_orderIso_prodGrid` and `gridEmbed` to a `UnitStep` in `ℤ^k`. -/
theorem commutingSteps_oneStep_unitStep {S : Type*} [Fintype S] {k : ℕ}
    (sys : StepSystem S k) (hacyc : StrictAcyclic sys)
    (hfd : ForwardDiamond sys) (hbd : BackwardDiamond sys)
    (x y : Reachable sys) (hstep : OneStep sys x.1 y.1) :
    let e := commutingSteps_orderIso_prodGrid sys hacyc hfd hbd
    UnitStep (gridEmbed (e x)) (gridEmbed (e y)) := by
  intro e
  obtain ⟨i, hxy⟩ := hstep
  rw [← gridCoverStep_iff_unitStep]
  refine ⟨i, ?_, ?_⟩
  · have hself := rem_step_self sys hacyc i x hxy
    have hcongr : rem sys hacyc i ⟨y.1, x.2.tail ⟨i, hxy⟩⟩ = rem sys hacyc i y :=
      rem_congr sys hacyc i rfl
    rw [hcongr] at hself
    -- Extract the underlying coordinate formula from `commutingSteps_orderIso_prodGrid`
    have hle : rem sys hacyc i x ≤ rem sys hacyc i ⟨sys.init, .refl⟩ := by
      obtain ⟨w, hw⟩ := exists_exec_of_reach x.2
      have h := rem_exec sys hacyc hfd hbd w ⟨sys.init, .refl⟩ x.1 hw i
      have hcx : rem sys hacyc i ⟨x.1, _⟩ = rem sys hacyc i x := rem_congr sys hacyc i rfl
      omega
    change rem sys hacyc i ⟨sys.init, .refl⟩ - rem sys hacyc i y =
      (rem sys hacyc i ⟨sys.init, .refl⟩ - rem sys hacyc i x) + 1
    omega
  · intro j hji
    have hne := rem_step_ne sys hacyc hfd hbd hji x hxy
    have hcongr : rem sys hacyc j ⟨y.1, x.2.tail ⟨i, hxy⟩⟩ = rem sys hacyc j y :=
      rem_congr sys hacyc j rfl
    rw [hcongr] at hne
    apply Fin.ext
    change rem sys hacyc j ⟨sys.init, .refl⟩ - rem sys hacyc j y =
      rem sys hacyc j ⟨sys.init, .refl⟩ - rem sys hacyc j x
    rw [hne]

/-- Corollary for `Chains.crossingStepSys`: every step of the exchange record transports to
a `UnitStep` in `ℤ^(K.card)` (which is `Local` and monotone). -/
theorem crossingStepSys_oneStep_unitStep {ι : Type*} [DecidableEq ι]
    (σ : Equiv.Perm ι) (Q : Finset ι) (K : Finset (Crossing σ Q))
    (x y : Reachable (crossingStepSys σ Q K))
    (hstep : OneStep (crossingStepSys σ Q K) x.1 y.1) :
    let e := crossingStepSys_orderIso_prodGrid σ Q K
    UnitStep (gridEmbed (e x)) (gridEmbed (e y)) := by
  intro e
  have h := commutingSteps_oneStep_unitStep (crossingStepSys σ Q K)
    (crossingStepSys_strictAcyclic σ Q K)
    (crossingStepSys_forwardDiamond σ Q K)
    (crossingStepSys_backwardDiamond σ Q K) x y hstep
  obtain ⟨i, hi⟩ := h
  refine ⟨i, funext fun j => ?_⟩
  have hj := congrFun hi j
  exact hj

end Embed

/-! ## §2. `Equiv.Perm` Analysis on `gridBox m` (Negative & Positive) -/

section PermAnalysis

/-- **Negative 1 (branching obstruction):** whenever at least two chains have length `≥ 2`,
no single deterministic map (hence no `Equiv.Perm`) can realize all cover steps of `gridBox m`
simultaneously. -/
theorem no_single_map_matches_all_unitSteps {k : ℕ} {m : Fin k → ℕ}
    {i j : Fin k} (hij : i ≠ j) (hi : 1 ≤ m i) (hj : 1 ≤ m j) :
    ¬ ∃ f : (Fin k → ℤ) → (Fin k → ℤ),
      ∀ x ∈ gridBox m, ∀ y ∈ gridBox m, UnitStep x y → f x = y := by
  rintro ⟨f, hf⟩
  let z0 : Fin k → ℤ := 0
  let eI : Fin k → ℤ := Pi.single i 1
  let eJ : Fin k → ℤ := Pi.single j 1
  have hz0 : z0 ∈ gridBox m := by
    rw [mem_gridBox_iff]; intro a; simp [z0]
  have heI : eI ∈ gridBox m := by
    rw [mem_gridBox_iff]; intro a
    by_cases h : a = i
    · subst h; simp [eI]; omega
    · simp [eI, Pi.single_eq_of_ne h]
  have heJ : eJ ∈ gridBox m := by
    rw [mem_gridBox_iff]; intro a
    by_cases h : a = j
    · subst h; simp [eJ]; omega
    · simp [eJ, Pi.single_eq_of_ne h]
  have h1 : f z0 = eI := hf z0 hz0 eI heI ⟨i, by simp [z0, eI]⟩
  have h2 : f z0 = eJ := hf z0 hz0 eJ heJ ⟨j, by simp [z0, eJ]⟩
  have hEq : eI = eJ := h1.symm.trans h2
  have hcontra := congrFun hEq i
  simp [eI, eJ, Pi.single_eq_same, Pi.single_eq_of_ne hij] at hcontra

/-- The rank-`c` level of `ProdGrid m` (an antichain). -/
def prodLevel {k : ℕ} (m : Fin k → ℕ) (c : ℕ) : Finset (ProdGrid m) :=
  univ.filter fun x => prodRank x = c

theorem card_prodLevel_zero {k : ℕ} (m : Fin k → ℕ) : (prodLevel m 0).card = 1 := by
  have heq : prodLevel m 0 = {fun _ => ⟨0, Nat.succ_pos _⟩} := by
    ext x
    simp only [prodLevel, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      unfold prodRank at h
      rw [Finset.sum_eq_zero_iff] at h
      funext i
      exact Fin.ext (h i (Finset.mem_univ i))
    · rintro rfl
      simp [prodRank]
  rw [heq, Finset.card_singleton]

theorem card_prodLevel_one_eq {k : ℕ} {m : Fin k → ℕ} (hm : ∀ i, 1 ≤ m i) :
    (prodLevel m 1).card = k := by
  let e : Fin k → ProdGrid m := fun j i =>
    if h : i = j then ⟨1, by have := hm i; omega⟩ else ⟨0, Nat.succ_pos _⟩
  have heq : prodLevel m 1 = (univ : Finset (Fin k)).image e := by
    ext x
    simp only [prodLevel, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      have hex : ∃ j : Fin k, 0 < (x j : ℕ) := by
        by_contra hall
        push Not at hall
        have h0 : prodRank x = 0 := Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall i)
        omega
      obtain ⟨j, hj⟩ := hex
      have hsum := h
      unfold prodRank at hsum
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hsum
      have hx1 : (x j : ℕ) = 1 := by omega
      have hrest0 : ∑ i ∈ univ.erase j, (x i : ℕ) = 0 := by omega
      have hrest : ∀ i ≠ j, (x i : ℕ) = 0 := fun i hi =>
        (Finset.sum_eq_zero_iff.mp hrest0) i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
      refine ⟨j, funext fun i => Fin.ext ?_⟩
      by_cases hji : i = j
      · subst hji; simp [e, hx1]
      · simp [e, hji, hrest i hji]
    · rintro ⟨j, rfl⟩
      unfold prodRank
      rw [Finset.sum_eq_single j]
      · simp [e]
      · intro i _ hji; simp [e, hji]
      · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    by_contra hne
    have := congrArg (fun f : ProdGrid m => (f a : ℕ)) hab
    simp [e, hne] at this

/-- **Negative 2 (no level-to-level bijection):** for `k ≥ 2` and `m i ≥ 1`, level `0` has
size `1` while level `1` has size `k ≥ 2`, so no bijection (in particular no `Equiv.Perm`)
maps level `0` onto level `1`. -/
theorem no_inj_level_zero_to_one {k : ℕ} (hk : 2 ≤ k) {m : Fin k → ℕ} (hm : ∀ i, 1 ≤ m i) :
    ¬ ∃ f : (prodLevel m 0) → (prodLevel m 1), Function.Surjective f := by
  rintro ⟨f, hf⟩
  have hle := Fintype.card_le_of_surjective f hf
  simp only [Fintype.card_coe, card_prodLevel_zero, card_prodLevel_one_eq hm] at hle
  omega

/-- Every rank level of `ProdGrid m` is an antichain. -/
theorem isAntichain_prodLevel {k : ℕ} (m : Fin k → ℕ) (c : ℕ) :
    IsAntichain (· ≤ ·) ((prodLevel m c : Finset (ProdGrid m)) : Set (ProdGrid m)) := by
  intro x hx y hy hne hle
  simp only [prodLevel, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
  exact (prodRank_lt_of_lt (lt_of_le_of_ne hle hne)).ne (hx.trans hy.symm)

/-- Prefix sum for staircase chains in `ProdGrid m`. -/
private def pSum {k : ℕ} (m : Fin k → ℕ) (i : Fin k) : ℕ :=
  ∑ j ∈ univ.filter (fun j : Fin k => j < i), m j

/-- Staircase chain realizing `height (univ : Finset (ProdGrid m)) = (∑ i, m i) + 1`. -/
private def pDiag {k : ℕ} (m : Fin k → ℕ) (t : ℕ) : ProdGrid m :=
  fun i => ⟨min (m i) (t - pSum m i), Nat.lt_succ_of_le (min_le_left _ _)⟩

private lemma pDiag_mono {k : ℕ} (m : Fin k → ℕ) : Monotone (pDiag m) := by
  intro t t' h i
  exact Fin.le_iff_val_le_val.mpr (min_le_min_left _ (Nat.sub_le_sub_right h _))

private lemma prodRank_pDiag {k : ℕ} (m : Fin k → ℕ) (t : ℕ) :
    prodRank (pDiag m t) = min (∑ i, m i) t := by
  induction k generalizing t with
  | zero => simp [prodRank]
  | succ k ih =>
    let m' : Fin k → ℕ := fun i => m i.succ
    have hpref0 : pSum m 0 = 0 := by simp [pSum]
    have hprefs : ∀ i : Fin k, pSum m i.succ = m 0 + pSum m' i := by
      intro i
      unfold pSum
      rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
      simp [m', Fin.succ_pos, Fin.succ_lt_succ_iff]
    have ih' := ih m' (t - m 0)
    simp only [prodRank, pDiag] at ih' ⊢
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [hpref0, Nat.sub_zero, hprefs]
    have hsh : ∀ i : Fin k, min (m i.succ) (t - (m 0 + pSum m' i)) =
        min (m' i) (t - m 0 - pSum m' i) := fun i => by simp only [m', Nat.sub_add_eq]
    simp_rw [hsh, ih']
    change min (m 0) t + min (∑ i : Fin k, m' i) (t - m 0) = min (m 0 + ∑ i : Fin k, m' i) t
    generalize ∑ i : Fin k, m' i = c
    omega

/-- Exact height of `ProdGrid m`: `(∑ i, m i) + 1`. -/
theorem height_prodGrid {k : ℕ} (m : Fin k → ℕ) :
    height (univ : Finset (ProdGrid m)) = (∑ i, m i) + 1 := by
  apply le_antisymm
  · apply Finset.sup_le
    intro c hc
    rw [mem_chainSet_iff] at hc
    have hinj : Set.InjOn prodRank (c : Set (ProdGrid m)) := by
      intro x hx y hy hxy
      by_contra hne
      rcases hc.2.total hx hy with h | h
      · exact (prodRank_lt_of_lt (lt_of_le_of_ne h hne)).ne hxy
      · exact (prodRank_lt_of_lt (lt_of_le_of_ne h (Ne.symm hne))).ne hxy.symm
    calc c.card = (c.image prodRank).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (range ((∑ i, m i) + 1)).card := by
          apply Finset.card_le_card
          intro r hr
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hr
          have := prodRank_le x
          simp only [Finset.mem_range]; omega
      _ = (∑ i, m i) + 1 := Finset.card_range _
  · let C := (range ((∑ i, m i) + 1)).image (pDiag m)
    have hC : C ∈ chainSet (univ : Finset (ProdGrid m)) := by
      rw [mem_chainSet_iff]
      refine ⟨subset_univ _, ?_⟩
      intro x hx y hy _
      simp only [C, coe_image, Set.mem_image] at hx hy
      obtain ⟨a, _, rfl⟩ := hx
      obtain ⟨b, _, rfl⟩ := hy
      rcases le_total a b with h | h
      · exact Or.inl (pDiag_mono m h)
      · exact Or.inr (pDiag_mono m h)
    have hcard : C.card = (∑ i, m i) + 1 := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb hab
      have := congrArg prodRank hab
      simp only [prodRank_pDiag] at this
      simp only [coe_range, Set.mem_Iio] at ha hb
      omega
    rw [← hcard]
    exact Finset.le_sup (f := (·.card)) hC

/-- Largest rank-level cardinality of `ProdGrid m`. -/
def maxLevelCard {k : ℕ} (m : Fin k → ℕ) : ℕ :=
  (range ((∑ i, m i) + 1)).sup fun c => (prodLevel m c).card

theorem prodLevel_card_le_maxLevelCard {k : ℕ} (m : Fin k → ℕ) {c : ℕ} (hc : c ≤ ∑ i, m i) :
    (prodLevel m c).card ≤ maxLevelCard m :=
  Finset.le_sup (f := fun r => (prodLevel m r).card) (Finset.mem_range.mpr (by omega))

theorem maxLevelCard_le_width {k : ℕ} (m : Fin k → ℕ) :
    maxLevelCard m ≤ width (univ : Finset (ProdGrid m)) := by
  apply Finset.sup_le
  intro c _
  have hm : prodLevel m c ∈ antichainSet (univ : Finset (ProdGrid m)) :=
    mem_antichainSet_iff.mpr ⟨subset_univ _, isAntichain_prodLevel m c⟩
  exact Finset.le_sup (f := fun a : Finset (ProdGrid m) => a.card) hm

theorem card_prodGrid_le_height_mul_maxLevelCard {k : ℕ} (m : Fin k → ℕ) :
    (univ : Finset (ProdGrid m)).card ≤
      height (univ : Finset (ProdGrid m)) * maxLevelCard m := by
  have hR : (univ : Finset (ProdGrid m)).card =
      ∑ c ∈ range ((∑ i, m i) + 1), (prodLevel m c).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro x _
    have := prodRank_le x
    simp only [Finset.coe_range, Set.mem_Iio]; omega
  rw [hR, height_prodGrid]
  calc ∑ c ∈ range ((∑ i, m i) + 1), (prodLevel m c).card
      ≤ ∑ _c ∈ range ((∑ i, m i) + 1), maxLevelCard m :=
        Finset.sum_le_sum fun c hc => prodLevel_card_le_maxLevelCard m (by
          simp only [Finset.mem_range] at hc; omega)
    _ = ((∑ i, m i) + 1) * maxLevelCard m := by simp

/-- **Negative 3 (exact Mirsky thrift fails on every nontrivial `ProdGrid m`):**
whenever at least two chains have length `≥ 2`, `|ProdGrid m| < height * maxLevelCard`
(and hence `< height * width`). -/
theorem prodGrid_not_mirsky_saturated {k : ℕ} {m : Fin k → ℕ}
    {i j : Fin k} (hij : i ≠ j) (hi : 1 ≤ m i) (hj : 1 ≤ m j) :
    (univ : Finset (ProdGrid m)).card <
        height (univ : Finset (ProdGrid m)) * maxLevelCard m ∧
      (univ : Finset (ProdGrid m)).card <
        height (univ : Finset (ProdGrid m)) * width (univ : Finset (ProdGrid m)) := by
  let xI : ProdGrid m := fun a => if h : a = i then ⟨1, by subst h; omega⟩ else ⟨0, Nat.succ_pos _⟩
  let xJ : ProdGrid m := fun a => if h : a = j then ⟨1, by subst h; omega⟩ else ⟨0, Nat.succ_pos _⟩
  have hrI : prodRank xI = 1 := by
    unfold prodRank; rw [Finset.sum_eq_single i]
    · simp [xI]
    · intro a _ hai; simp [xI, hai]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hrJ : prodRank xJ = 1 := by
    unfold prodRank; rw [Finset.sum_eq_single j]
    · simp [xJ]
    · intro a _ haj; simp [xJ, haj]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hne : xI ≠ xJ := by
    intro h
    have := congrArg (fun f : ProdGrid m => (f i : ℕ)) h
    simp [xI, xJ, hij] at this
  have hlev1 : 2 ≤ (prodLevel m 1).card := by
    have : 1 < (prodLevel m 1).card := Finset.one_lt_card.mpr
      ⟨xI, by simp [prodLevel, hrI], xJ, by simp [prodLevel, hrJ], hne⟩
    omega
  have hsum_pos : 1 ≤ ∑ a, m a := by
    have := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hL2 : 2 ≤ maxLevelCard m := hlev1.trans (prodLevel_card_le_maxLevelCard m hsum_pos)
  have hR : (univ : Finset (ProdGrid m)).card =
      ∑ c ∈ range ((∑ a, m a) + 1), (prodLevel m c).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro x _
    have := prodRank_le x
    simp only [Finset.coe_range, Set.mem_Iio]; omega
  rw [hR, height_prodGrid, Finset.sum_range_succ']
  have hrest : ∑ c ∈ range (∑ a, m a), (prodLevel m (c + 1)).card ≤
      (∑ a, m a) * maxLevelCard m := by
    calc _ ≤ ∑ _c ∈ range (∑ a, m a), maxLevelCard m :=
          Finset.sum_le_sum fun c hc => prodLevel_card_le_maxLevelCard m (by
            simp only [Finset.mem_range] at hc; omega)
      _ = (∑ a, m a) * maxLevelCard m := by simp
  have h0 : (prodLevel m 0).card = 1 := card_prodLevel_zero m
  have h1 : (prodLevel m 0).card + ∑ c ∈ range (∑ a, m a), (prodLevel m (c + 1)).card <
      ((∑ a, m a) + 1) * maxLevelCard m := by
    rw [h0, add_mul, one_mul]
    omega
  refine ⟨by rw [add_comm]; exact h1, lt_of_lt_of_le (by rw [add_comm]; exact h1)
    (Nat.mul_le_mul_left _ (maxLevelCard_le_width m))⟩

/-! ### Positive side: single-kind coordinate shift `shiftPerm i` -/

/-- The unit coordinate shift along axis `i : Fin k` on `ℤ^k`: `x ↦ x + e_i`. -/
def shiftPerm {k : ℕ} (i : Fin k) : Equiv.Perm (Fin k → ℤ) :=
  Equiv.addRight (Pi.single i 1)

theorem shiftPerm_apply {k : ℕ} (i : Fin k) (x : Fin k → ℤ) :
    shiftPerm i x = x + Pi.single i 1 := rfl

theorem shiftPerm_local {k : ℕ} (i : Fin k) : Local (shiftPerm i) := by
  intro x j
  exact (unitStep_local ⟨i, rfl⟩).1 j

theorem shiftPerm_matches_unitStep {k : ℕ} (i : Fin k) (x : Fin k → ℤ) :
    UnitStep x (shiftPerm i x) :=
  ⟨i, rfl⟩

theorem shiftPerm_iter {k : ℕ} (i : Fin k) (t : ℕ) (x : Fin k → ℤ) (j : Fin k) :
    ((shiftPerm i)^[t] x) j = if j = i then x j + (t : ℤ) else x j := by
  induction t with
  | zero => split_ifs <;> simp_all
  | succ t ih =>
    rw [Function.iterate_succ_apply', shiftPerm_apply, Pi.add_apply, ih]
    by_cases hji : j = i
    · subst hji; simp; ring
    · simp [hji]

theorem shiftPerm_evacuatesForever {k : ℕ} (m : Fin k → ℕ) (i : Fin k) :
    EvacuatesForever (shiftPerm i) (gridBox m) (m i + 1) := by
  intro x hx
  rw [mem_gridBox_iff] at hx
  refine ⟨m i + 1, by omega, le_rfl, fun t ht hmem => ?_⟩
  rw [mem_gridBox_iff] at hmem
  have h1 := (hmem i).2
  rw [shiftPerm_iter] at h1
  simp only [ite_true] at h1
  have h0 := (hx i).1
  omega

/-- Crossing count and unclosable crossing count of `shiftPerm i` on `gridBox m`:
the face orthogonal to `i`, `∏_{j ≠ i} (m j + 1)`. -/
theorem shiftPerm_crossCount {k : ℕ} (m : Fin k → ℕ) (i : Fin k) :
    crossCount (shiftPerm i) (gridBox m) = ∏ j ∈ univ.erase i, (m j + 1) ∧
      (Unification.RecordDimension.Packing.unclosableSet (shiftPerm i) (gridBox m)).card =
        ∏ j ∈ univ.erase i, (m j + 1) := by
  have hle : crossCount (shiftPerm i) (gridBox m) ≤ ∏ j ∈ univ.erase i, (m j + 1) := by
    rw [crossCount_eq]
    let rest := (j : {j : Fin k // j ≠ i}) → Fin (m j.1 + 1)
    let face : Finset (Fin k → ℤ) :=
      (univ : Finset rest).image fun r j => if h : j = i then (m i : ℤ) else (r ⟨j, h⟩ : ℤ)
    have hsub : ((gridBox m).filter fun x => shiftPerm i x ∉ gridBox m) ⊆ face := by
      intro x hx
      obtain ⟨hxB, hout⟩ := Finset.mem_filter.mp hx
      rw [mem_gridBox_iff] at hxB
      have hxi : x i = (m i : ℤ) := by
        by_contra hne
        apply hout
        rw [mem_gridBox_iff]
        intro j
        rw [shiftPerm_apply, Pi.add_apply]
        by_cases hji : j = i
        · subst hji; simp only [Pi.single_eq_same]; have := hxB j; omega
        · simp only [Pi.single_eq_of_ne hji, add_zero]; exact hxB j
      simp only [face, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun j => ⟨(x j.1).toNat, by have := hxB j.1; omega⟩, funext fun j => ?_⟩
      by_cases hji : j = i
      · subst hji; simp [hxi]
      · simp only [hji, ↓reduceDIte]; have := hxB j; omega
    have hcard_face : face.card = ∏ j ∈ univ.erase i, (m j + 1) := by
      rw [Finset.card_image_of_injective]
      · simp only [rest, Finset.card_univ, Fintype.card_pi, Fintype.card_fin]
        symm
        exact Finset.prod_subtype (univ.erase i) (fun _ => by simp) (fun j => m j + 1)
      · intro r₁ r₂ hr
        funext ⟨j, hj⟩
        have := congrFun hr j
        simp only [hj, ↓reduceDIte] at this
        exact Fin.ext (by exact_mod_cast this)
    exact (Finset.card_le_card hsub).trans hcard_face.le
  have hge : ∏ j ∈ univ.erase i, (m j + 1) ≤
      (Unification.RecordDimension.Packing.unclosableSet (shiftPerm i) (gridBox m)).card := by
    have h := evacuateForever_card_le_unclosable_mul (shiftPerm i) (gridBox m) (m i + 1)
      (shiftPerm_evacuatesForever m i)
    rw [card_gridBox, ← Finset.mul_prod_erase univ (fun j => m j + 1) (mem_univ i),
      mul_comm (m i + 1)] at h
    exact Nat.le_of_mul_le_mul_right h (Nat.succ_pos (m i))
  have hu := Unification.RecordDimension.Packing.card_unclosableSet_le (shiftPerm i) (gridBox m)
  exact ⟨le_antisymm hle (hge.trans hu), le_antisymm (hu.trans hle) hge⟩

theorem shiftPerm_exact_thrift {k : ℕ} (m : Fin k → ℕ) (i : Fin k) :
    crossCount (shiftPerm i) (gridBox m) * (m i + 1) = (gridBox m).card := by
  rw [(shiftPerm_crossCount m i).1, card_gridBox, mul_comm,
    Finset.mul_prod_erase univ (fun j => m j + 1) (mem_univ i)]

/-- On equal chains, `Packing.local_thrifty_box_satisfiesPacking` applies verbatim to
`(gridBox (fun _ => m₀), shiftPerm 0)`. -/
theorem gridBox_equal_satisfiesPacking {d m₀ : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m₀) :
    SatisfiesPacking (d : ℝ) (((m₀ + 1) ^ (d + 1) : ℕ) : ℝ) (((m₀ + 1) ^ d : ℕ) : ℝ)
      ((m₀ + 1 : ℕ) : ℝ) := by
  have hevac : Evacuates (shiftPerm (0 : Fin (d + 1))) (box (d + 1) (m₀ + 1)) (m₀ + 1) := by
    rw [← gridBox_const_eq_box]
    exact (shiftPerm_evacuatesForever (fun _ : Fin (d + 1) => m₀) 0).toEvacuates
  exact local_thrifty_box_satisfiesPacking hd (by omega : 3 ≤ m₀ + 1)
    (shiftPerm_local (0 : Fin (d + 1))) hevac (by rw [pow_succ])

/-- Every `ℓ_∞`-ball contained in `gridBox m` has diameter `2 * r + 1 ≤ m i + 1` in every
direction `i`. -/
theorem ballFinset_subset_gridBox_le {k r : ℕ} {m : Fin k → ℕ} {x₀ : Fin k → ℤ}
    (h : ballFinset x₀ r ⊆ gridBox m) (i : Fin k) :
    2 * r + 1 ≤ m i + 1 := by
  let pLo : Fin k → ℤ := fun j => if j = i then x₀ i - r else x₀ j
  let pHi : Fin k → ℤ := fun j => if j = i then x₀ i + r else x₀ j
  have hpLo : pLo ∈ ballFinset x₀ r := by
    rw [mem_ballFinset_iff]; intro j
    by_cases hji : j = i
    · subst hji; simp [pLo]
    · simp [pLo, hji]
  have hpHi : pHi ∈ ballFinset x₀ r := by
    rw [mem_ballFinset_iff]; intro j
    by_cases hji : j = i
    · subst hji; simp [pHi]
    · simp [pHi, hji]
  have hL := (mem_gridBox_iff m pLo).mp (h hpLo) i
  have hH := (mem_gridBox_iff m pHi).mp (h hpHi) i
  simp only [pLo, pHi, ite_true] at hL hH
  omega

/-- **Fatness of `gridBox m` forces bounded chain aspect ratio (and discharges `EventualFast`):**
if `IsFat β (gridBox m) x₀ r`, then for EVERY `i : Fin k`,
`2 * r + 1 ≤ m i + 1 ≤ β * (2 * r + 1)`. -/
theorem gridBox_isFat_chain_bounds {k r : ℕ} {β : ℝ} {m : Fin k → ℕ} {x₀ : Fin k → ℤ}
    (hfat : IsFat β (gridBox m) x₀ r) (i : Fin k) :
    ((2 * r + 1 : ℕ) : ℝ) ≤ ((m i + 1 : ℕ) : ℝ) ∧
      ((m i + 1 : ℕ) : ℝ) ≤ β * ((2 * r + 1 : ℕ) : ℝ) := by
  have hlo : ∀ j : Fin k, 2 * r + 1 ≤ m j + 1 := ballFinset_subset_gridBox_le hfat.1
  refine ⟨by exact_mod_cast hlo i, ?_⟩
  have hrest : (2 * r + 1) ^ (k - 1) ≤ ∏ j ∈ univ.erase i, (m j + 1) := by
    calc (2 * r + 1) ^ (k - 1)
        = ∏ _j ∈ univ.erase i, (2 * r + 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (mem_univ i), Finset.card_fin]
      _ ≤ ∏ j ∈ univ.erase i, (m j + 1) := Finset.prod_le_prod fun j _ => hlo j
  have hmul : (m i + 1) * (2 * r + 1) ^ (k - 1) ≤ (gridBox m).card := by
    rw [card_gridBox, ← Finset.mul_prod_erase univ (fun j => m j + 1) (mem_univ i)]
    exact Nat.mul_le_mul_left (m i + 1) hrest
  have hmulR : ((m i + 1 : ℕ) : ℝ) * ((2 * r + 1 : ℕ) : ℝ) ^ (k - 1) ≤
      β * ((2 * r + 1 : ℕ) : ℝ) ^ k :=
    (by exact_mod_cast hmul : ((m i + 1 : ℕ) : ℝ) * ((2 * r + 1 : ℕ) : ℝ) ^ (k - 1) ≤
      ((gridBox m).card : ℝ)).trans hfat.2
  have hkpos : 1 ≤ k := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 i)
  have hpow : ((2 * r + 1 : ℕ) : ℝ) ^ k =
      ((2 * r + 1 : ℕ) : ℝ) * ((2 * r + 1 : ℕ) : ℝ) ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
  rw [hpow, ← mul_assoc] at hmulR
  exact le_of_mul_le_mul_right hmulR (by positivity)

/-- **Converse: bounded chain aspect ratio implies `IsFat` on `gridBox m`:**
if `∀ i j, (m i + 1 : ℚ) ≤ K * (m j + 1 : ℚ)` (`1 ≤ K`) and `k ≥ 1`, then `gridBox m` is
fat with constant `(2 * K) ^ k`. -/
theorem gridBox_balanced_isFat {k : ℕ} (hk : 0 < k) {K : ℚ} (hK : 1 ≤ K) (m : Fin k → ℕ)
    (hbal : ∀ i j : Fin k, ((m i + 1 : ℕ) : ℚ) ≤ K * ((m j + 1 : ℕ) : ℚ)) :
    let mMin : ℕ := (Finset.univ : Finset (Fin k)).inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ m
    IsFat (((2 * K) ^ k : ℚ) : ℝ) (gridBox m) (fun _ => (mMin / 2 : ℕ)) (mMin / 2) := by
  intro mMin
  have hmMin_le : ∀ i : Fin k, mMin ≤ m i := fun i => Finset.inf'_le m (Finset.mem_univ i)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ m
  refine ⟨?_, ?_⟩
  · intro z hz
    rw [mem_ballFinset_iff] at hz
    rw [mem_gridBox_iff]
    intro i
    have hzi := abs_le.mp (hz i)
    have hmi := hmMin_le i
    omega
  · have hside : ∀ i : Fin k, ((m i + 1 : ℕ) : ℚ) ≤ (2 * K) * ((2 * (mMin / 2) + 1 : ℕ) : ℚ) := by
      intro i
      have h1 : ((m i + 1 : ℕ) : ℚ) ≤ K * ((mMin + 1 : ℕ) : ℚ) := by
        dsimp only [mMin]; rw [hi₀]; exact hbal i i₀
      have h2 : mMin + 1 ≤ 2 * (2 * (mMin / 2) + 1) := by omega
      have h2Q : ((mMin + 1 : ℕ) : ℚ) ≤ 2 * ((2 * (mMin / 2) + 1 : ℕ) : ℚ) := by exact_mod_cast h2
      have hKnn : (0 : ℚ) ≤ K := by linarith
      nlinarith
    have hprodQ : ((gridBox m).card : ℚ) ≤
        ((2 * K) ^ k) * ((2 * (mMin / 2) + 1 : ℕ) : ℚ) ^ k := by
      rw [card_gridBox, Nat.cast_prod]
      calc ∏ i : Fin k, ((m i + 1 : ℕ) : ℚ)
          ≤ ∏ _i : Fin k, ((2 * K) * ((2 * (mMin / 2) + 1 : ℕ) : ℚ)) := by
            gcongr with i _
            exact hside i
        _ = ((2 * K) * ((2 * (mMin / 2) + 1 : ℕ) : ℚ)) ^ k := by
            rw [Finset.prod_const, Finset.card_fin]
        _ = (2 * K) ^ k * ((2 * (mMin / 2) + 1 : ℕ) : ℚ) ^ k := mul_pow _ _ k
    exact_mod_cast hprodQ

/-- **Route 1 on `gridBox (m n)` via `shiftPerm 0` (`EventualFast` discharged automatically):**
for any `UniformlyFat β` family `gridBox (m n) ⊆ ℤ^(d + 1)` with `|gridBox (m n)| ≍ n^3` and
`crossCount (shiftPerm 0) (gridBox (m n)) ≍ n^(9/4)`, `Fat.nine_fourths_fat_dim_eq_three`
applies directly and proves `d = 3`. -/
theorem gridBox_shift_nine_fourths_dim_eq_three {d : ℕ} {β cW CW cV CV : ℝ}
    (hcW : 0 < cW) (hCW : 0 < CW) (hcV : 0 < cV) (hCV : 0 < CV)
    {m : ℕ → Fin (d + 1) → ℕ} {x : ℕ → Fin (d + 1) → ℤ} {r : ℕ → ℕ}
    (hfat : UniformlyFat β (fun n => gridBox (m n)) x r)
    (hW : ∀ᶠ n : ℕ in atTop, cW * (n : ℝ) ^ (3 : ℝ) ≤ ((gridBox (m n)).card : ℝ) ∧
      ((gridBox (m n)).card : ℝ) ≤ CW * (n : ℝ) ^ (3 : ℝ))
    (hV : ∀ᶠ n : ℕ in atTop,
      cV * (n : ℝ) ^ ((9 : ℝ) / 4) ≤ (crossCount (shiftPerm 0) (gridBox (m n)) : ℝ) ∧
      (crossCount (shiftPerm 0) (gridBox (m n)) : ℝ) ≤ CV * (n : ℝ) ^ ((9 : ℝ) / 4)) :
    d = 3 := by
  have hβ1 : 1 ≤ β := hfat.one_le_beta
  have hrpos : ∀ᶠ n : ℕ in atTop, 1 ≤ r n := by
    have hgrow : Tendsto (fun n : ℕ => cW * (n : ℝ) ^ (3 : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hcW (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3) |>.comp
        tendsto_natCast_atTop_atTop)
    filter_upwards [hfat, hW, hgrow.eventually_gt_atTop β] with n hfn hWn hgt
    by_contra h0
    have hr0 : r n = 0 := by omega
    have hcard := hfn.2
    rw [hr0] at hcard
    simp only [mul_zero, zero_add, Nat.cast_one, one_pow, mul_one] at hcard
    linarith [hWn.1]
  have hopt : ∀ᶠ n : ℕ in atTop, ((m n 0 + 1 : ℕ) : ℝ) ≤ (3 * β) * (r n : ℝ) := by
    filter_upwards [hfat, hrpos] with n hfn hrn
    have hb := (gridBox_isFat_chain_bounds hfn 0).2
    have h2r : ((2 * r n + 1 : ℕ) : ℝ) ≤ 3 * (r n : ℝ) := by
      have : 2 * r n + 1 ≤ 3 * r n := by omega
      exact_mod_cast this
    calc ((m n 0 + 1 : ℕ) : ℝ)
        ≤ β * ((2 * r n + 1 : ℕ) : ℝ) := hb
      _ ≤ β * (3 * (r n : ℝ)) := by gcongr
      _ = (3 * β) * (r n : ℝ) := by ring
  exact (nine_fourths_fat_dim_eq_three hcW hCW hcV hCV
    (σ := fun _ => shiftPerm 0)
    (V := fun n => crossCount (shiftPerm 0) (gridBox (m n)))
    (T := fun n => m n 0 + 1)
    (Eventually.of_forall fun _ => shiftPerm_local 0)
    (Eventually.of_forall fun n => (shiftPerm_evacuatesForever (m n) 0).toEvacuates)
    hfat
    (Eventually.of_forall fun n => shiftPerm_exact_thrift (m n) 0)
    hW hV hopt).2.2

end PermAnalysis

/-! ## §3. What Replaces `Evacuates` for Monotone Local Step Relations (No `Equiv.Perm`) -/

section MonotoneStepRelations

/-- Exact `t`-step reachability along a binary relation `Step`. -/
inductive RelPow {α : Type*} (Step : α → α → Prop) : ℕ → α → α → Prop
  | zero (x : α) : RelPow Step 0 x x
  | succ {t : ℕ} {x y z : α} : Step x y → RelPow Step t y z → RelPow Step (t + 1) x z

/-- Relational locality on `ℤ^D`: each step changes every coordinate by at most `1`. -/
def LocalRel {D : ℕ} (Step : (Fin D → ℤ) → (Fin D → ℤ) → Prop) : Prop :=
  ∀ x y, Step x y → ∀ j : Fin D, |y j - x j| ≤ 1

/-- Monotonicity on `ℤ^D`: each step is nondecreasing in every coordinate. -/
def MonoRel {D : ℕ} (Step : (Fin D → ℤ) → (Fin D → ℤ) → Prop) : Prop :=
  ∀ x y, Step x y → ∀ j : Fin D, x j ≤ y j

/-- Existential evacuation for a general step relation: every `x ∈ Q` can exit `Q` along
some `Step`-path of length `1 ≤ t ≤ T`. -/
def RelEvacuates {ι : Type*} (Step : ι → ι → Prop) (Q : Finset ι) (T : ℕ) : Prop :=
  ∀ x ∈ Q, ∃ t y, 1 ≤ t ∧ t ≤ T ∧ RelPow Step t x y ∧ y ∉ Q

/-- Universal exit (height bound): no `T`-step `Step`-path stays entirely inside `Q`
(every in-`Q` `Step`-chain visits at most `T` sites). -/
def NoInBoxPath {ι : Type*} (Step : ι → ι → Prop) (Q : Finset ι) (T : ℕ) : Prop :=
  ¬ ∃ p : Fin (T + 1) → ι, (∀ i, p i ∈ Q) ∧ (∀ i : Fin T, Step (p i.castSucc) (p i.succ))

theorem unitStep_localRel (D : ℕ) : LocalRel (UnitStep (k := D)) :=
  fun _ _ h => (unitStep_local h).1

theorem unitStep_monoRel (D : ℕ) : MonoRel (UnitStep (k := D)) :=
  fun _ _ h => (unitStep_local h).2.1

theorem localRel_pow_displacement_le {D : ℕ} {Step : (Fin D → ℤ) → (Fin D → ℤ) → Prop}
    (hloc : LocalRel Step) {t : ℕ} {x y : Fin D → ℤ} (h : RelPow Step t x y) (j : Fin D) :
    |y j - x j| ≤ (t : ℤ) := by
  induction h with
  | zero x => simp
  | @succ t x y z hxy _ ih =>
    have h1 := abs_le.mp (hloc x y hxy j)
    have h2 := abs_le.mp ih
    rw [abs_le]
    constructor <;> push_cast <;> linarith

theorem mono_localRel_pow_bounds {D : ℕ} {Step : (Fin D → ℤ) → (Fin D → ℤ) → Prop}
    (hloc : LocalRel Step) (hmono : MonoRel Step) {t : ℕ} {x y : Fin D → ℤ}
    (h : RelPow Step t x y) (j : Fin D) :
    x j ≤ y j ∧ y j ≤ x j + (t : ℤ) := by
  induction h with
  | zero x => simp
  | @succ t x y z hxy _ ih =>
    have hm := hmono x y hxy j
    have hl := (abs_le.mp (hloc x y hxy j)).2
    constructor
    · linarith [ih.1]
    · push_cast; linarith [ih.2]

/-- **Speed limit without permutation or monotonicity (`r + 1 ≤ T`):**
under `LocalRel Step` alone, evacuating a region containing `ballFinset x₀ r` takes at least
`r + 1` steps (starting from the center `x₀`). -/
theorem localRel_evacuate_ball_time_ge {D r T : ℕ} {Step : (Fin D → ℤ) → (Fin D → ℤ) → Prop}
    (hloc : LocalRel Step) {Q : Finset (Fin D → ℤ)} {x₀ : Fin D → ℤ}
    (hball : ballFinset x₀ r ⊆ Q) (hevac : RelEvacuates Step Q T) :
    r + 1 ≤ T := by
  have hx₀ : x₀ ∈ ballFinset x₀ r := by rw [mem_ballFinset_iff]; intro j; simp
  obtain ⟨t, y, _, htT, hpath, hout⟩ := hevac x₀ (hball hx₀)
  by_contra hlt
  have htr : t ≤ r := by omega
  have hin : y ∈ ballFinset x₀ r := by
    rw [mem_ballFinset_iff]
    intro j
    exact (localRel_pow_displacement_le hloc hpath j).trans (by exact_mod_cast htr)
  exact hout (hball hin)

/-- **Sharpness of `r + 1` without monotonicity or bijectivity:** the radial outward step
`x ↦ (fun j => if 0 ≤ x j then x j + 1 else x j - 1)` is `LocalRel` and evacuates
`ballFinset 0 r` in exactly `r + 1` steps. -/
theorem radial_nonbijective_sharp (D r : ℕ) (hD : 0 < D) :
    let rad : (Fin D → ℤ) → (Fin D → ℤ) := fun x j => if 0 ≤ x j then x j + 1 else x j - 1
    let Step : (Fin D → ℤ) → (Fin D → ℤ) → Prop := fun x y => y = rad x
    LocalRel Step ∧ RelEvacuates Step (ballFinset 0 r) (r + 1) := by
  intro rad Step
  have hloc : LocalRel Step := by
    rintro x _ rfl j
    dsimp only [rad]
    split_ifs <;> simp
  have hpow : ∀ (t : ℕ) (x : Fin D → ℤ), RelPow Step t x (rad^[t] x) := by
    intro t
    induction t with
    | zero => intro x; exact RelPow.zero x
    | succ t ih =>
      intro x
      rw [Function.iterate_succ_apply]
      exact RelPow.succ rfl (ih (rad x))
  have hcoord : ∀ (t : ℕ) (x : Fin D → ℤ) (j : Fin D),
      (rad^[t] x) j = if 0 ≤ x j then x j + (t : ℤ) else x j - (t : ℤ) := by
    intro t
    induction t with
    | zero => intro x j; split_ifs <;> simp
    | succ t ih =>
      intro x j
      rw [Function.iterate_succ_apply']
      dsimp only [rad]
      rw [ih x j]
      by_cases h : 0 ≤ x j
      · have h' : 0 ≤ x j + (t : ℤ) := by omega
        simp only [h, h', ↓reduceIte]; push_cast; ring
      · have h' : ¬ (0 ≤ x j - (t : ℤ)) := by omega
        simp only [h, h', ↓reduceIte]; push_cast; ring
  refine ⟨hloc, fun x _ => ⟨r + 1, rad^[r + 1] x, by omega, le_rfl, hpow (r + 1) x, fun hin => ?_⟩⟩
  rw [mem_ballFinset_iff] at hin
  have h0 := hin ⟨0, hD⟩
  rw [hcoord (r + 1) x ⟨0, hD⟩] at h0
  simp only [Pi.zero_apply, sub_zero] at h0
  split_ifs at h0 <;> rw [abs_le] at h0 <;> omega

/-- **Full diameter speed limit (`2 * r + 1 ≤ T`) for monotone local step relations (NO `Equiv.Perm`):**
starting from the bottom corner `x_min = x₀ - (r, …, r)` of `ballFinset x₀ r`, any monotone
local path of length `≤ 2 * r` stays inside `ballFinset x₀ r ⊆ Q`, so `2 * r + 1 ≤ T`. -/
theorem mono_localRel_evacuate_ball_time_ge {D r T : ℕ}
    {Step : (Fin D → ℤ) → (Fin D → ℤ) → Prop}
    (hloc : LocalRel Step) (hmono : MonoRel Step)
    {Q : Finset (Fin D → ℤ)} {x₀ : Fin D → ℤ}
    (hball : ballFinset x₀ r ⊆ Q) (hevac : RelEvacuates Step Q T) :
    2 * r + 1 ≤ T := by
  let xMin : Fin D → ℤ := fun j => x₀ j - (r : ℤ)
  have hxMin : xMin ∈ ballFinset x₀ r := by
    rw [mem_ballFinset_iff]
    intro j
    simp [xMin]
  obtain ⟨t, y, _, htT, hpath, hout⟩ := hevac xMin (hball hxMin)
  by_contra hlt
  have ht2r : t ≤ 2 * r := by omega
  have hin : y ∈ ballFinset x₀ r := by
    rw [mem_ballFinset_iff]
    intro j
    have ⟨hlo, hhi⟩ := mono_localRel_pow_bounds hloc hmono hpath j
    dsimp only [xMin] at hlo hhi
    rw [abs_le]
    constructor <;> omega
  exact hout (hball hin)

/-- **Universal exit speed limit for `UnitStep` (`D * (2 * r) + 1 ≤ T`):**
if no `T`-step `UnitStep`-path stays inside `Q ⊇ ballFinset x₀ r`, then `D * (2 * r) + 1 ≤ T`. -/
theorem unitStep_noInBoxPath_ball_time_ge {D r T : ℕ}
    {Q : Finset (Fin D → ℤ)} {x₀ : Fin D → ℤ}
    (hball : ballFinset x₀ r ⊆ Q) (hno : NoInBoxPath UnitStep Q T) :
    D * (2 * r) + 1 ≤ T := by
  by_contra hlt
  have hle : T ≤ D * (2 * r) := by omega
  apply hno
  let m : Fin D → ℕ := fun _ => 2 * r
  let p : Fin (T + 1) → Fin D → ℤ := fun t j => x₀ j - (r : ℤ) + (pDiag m t.1 j : ℤ)
  refine ⟨p, ?_, ?_⟩
  · intro t
    apply hball
    rw [mem_ballFinset_iff]
    intro j
    have hltm := (pDiag m t.1 j).isLt
    dsimp only [p, m] at hltm ⊢
    rw [abs_le]
    constructor <;> omega
  · intro t
    have hmono : pDiag m t.1 ≤ pDiag m (t.1 + 1) := pDiag_mono m (Nat.le_succ _)
    have hrank : prodRank (pDiag m (t.1 + 1)) = prodRank (pDiag m t.1) + 1 := by
      rw [prodRank_pDiag, prodRank_pDiag]
      have hsum : ∑ _i : Fin D, m _i = D * (2 * r) := by simp [m]
      rw [hsum]
      have ht := t.isLt
      omega
    have hex : ∃ i : Fin D, (pDiag m (t.1 + 1) i : ℕ) = (pDiag m t.1 i : ℕ) + 1 ∧
        ∀ j ≠ i, pDiag m (t.1 + 1) j = pDiag m t.1 j := by
      have hex1 : ∃ i : Fin D, (pDiag m t.1 i : ℕ) < (pDiag m (t.1 + 1) i : ℕ) := by
        by_contra hall
        push Not at hall
        have hEq : prodRank (pDiag m (t.1 + 1)) ≤ prodRank (pDiag m t.1) :=
          Finset.sum_le_sum fun i _ => hall i
        omega
      obtain ⟨i, hi⟩ := hex1
      have hdiff : ∑ j : Fin D, ((pDiag m (t.1 + 1) j : ℕ) - (pDiag m t.1 j : ℕ)) = 1 := by
        have hadd : ∑ j : Fin D, ((pDiag m (t.1 + 1) j : ℕ) - (pDiag m t.1 j : ℕ)) +
            prodRank (pDiag m t.1) = prodRank (pDiag m (t.1 + 1)) := by
          unfold prodRank
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (Fin.le_def.mp (hmono j))
        omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hdiff
      have hi1 : (pDiag m (t.1 + 1) i : ℕ) - (pDiag m t.1 i : ℕ) = 1 := by omega
      have hrest0 : ∑ j ∈ univ.erase i, ((pDiag m (t.1 + 1) j : ℕ) - (pDiag m t.1 j : ℕ)) = 0 := by
        omega
      refine ⟨i, by omega, fun j hji => Fin.ext ?_⟩
      have hj0 := (Finset.sum_eq_zero_iff.mp hrest0) j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      have hjle := Fin.le_def.mp (hmono j)
      omega
    obtain ⟨i, hi, hrest⟩ := hex
    refine ⟨i, funext fun j => ?_⟩
    by_cases hji : j = i
    · subst hji
      simp only [p, Fin.val_succ, Fin.val_castSucc, Pi.add_apply, Pi.single_eq_same, hi]
      push_cast; ring
    · simp only [p, Fin.val_succ, Fin.val_castSucc, Pi.add_apply, Pi.single_eq_of_ne hji,
        add_zero, hrest j hji]

/-- **`UnitStep` evacuates `gridBox m` existentially in `m i + 1` steps and universally in
`height = (∑ i, m i) + 1` steps.** -/
theorem unitStep_evacuates_gridBox {k : ℕ} (m : Fin k → ℕ) :
    (∀ i : Fin k, RelEvacuates UnitStep (gridBox m) (m i + 1)) ∧
      NoInBoxPath UnitStep (gridBox m) ((∑ i, m i) + 1) := by
  constructor
  · intro i x hx
    have hpow : ∀ (t : ℕ) (z : Fin k → ℤ), RelPow UnitStep t z ((shiftPerm i)^[t] z) := by
      intro t
      induction t with
      | zero => intro z; exact RelPow.zero z
      | succ t ih =>
        intro z
        rw [Function.iterate_succ_apply]
        exact RelPow.succ ⟨i, rfl⟩ (ih (shiftPerm i z))
    obtain ⟨t, ht1, htT, hout⟩ := (shiftPerm_evacuatesForever m i).toEvacuates x hx
    exact ⟨t, (shiftPerm i)^[t] x, ht1, htT, hpow t x, hout⟩
  · rintro ⟨p, hpQ, hpStep⟩
    have hrank : ∀ t : Fin ((∑ i, m i) + 2),
        (∑ j : Fin k, p t j) = (∑ j : Fin k, p 0 j) + (t.1 : ℤ) := by
      intro ⟨t, ht⟩
      induction t with
      | zero => simp
      | succ t ih =>
        have ih' := ih (by omega)
        have hstep := hpStep ⟨t, by omega⟩
        obtain ⟨i, hi⟩ := hstep
        have hsum : (∑ j : Fin k, p ⟨t + 1, ht⟩ j) = (∑ j : Fin k, p ⟨t, by omega⟩ j) + 1 := by
          have hi' : p ⟨t + 1, ht⟩ = p ⟨t, by omega⟩ + Pi.single i (1 : ℤ) := hi
          rw [hi']
          simp only [Pi.add_apply, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Pi.single_eq_of_ne hji]
          · intro hmem; exact absurd (Finset.mem_univ i) hmem
        rw [hsum, ih']; push_cast; ring
    have hlast := hrank (Fin.last ((∑ i, m i) + 1))
    have h0 : 0 ≤ ∑ j : Fin k, p 0 j :=
      Finset.sum_nonneg fun j _ => ((mem_gridBox_iff m (p 0)).mp (hpQ 0) j).1
    have hhi : (∑ j : Fin k, p (Fin.last ((∑ i, m i) + 1)) j) ≤ ((∑ j : Fin k, m j : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      exact Finset.sum_le_sum fun j _ => ((mem_gridBox_iff m _).mp (hpQ _) j).2
    simp only [Fin.val_last] at hlast
    omega

/-- **Full `Fat` dimension theorem WITHOUT `Equiv.Perm` (for monotone local step relations):**
replacing `(σ n : Equiv.Perm, Local, Evacuates)` by `(Step n, LocalRel, MonoRel, RelEvacuates)`
yields `3 ≤ d`, and with `T n ≤ C * r n` yields `d = 3`. -/
theorem nine_fourths_mono_localRel_fat_dim_eq_three {d : ℕ} {β cW CW cV CV C : ℝ}
    (hcW : 0 < cW) (hCW : 0 < CW) (hcV : 0 < cV) (hCV : 0 < CV)
    {Q : ℕ → Finset (Fin (d + 1) → ℤ)}
    {Step : ℕ → (Fin (d + 1) → ℤ) → (Fin (d + 1) → ℤ) → Prop}
    {V T : ℕ → ℕ} {x : ℕ → Fin (d + 1) → ℤ} {r : ℕ → ℕ}
    (hloc : ∀ᶠ n in atTop, LocalRel (Step n))
    (hmono : ∀ᶠ n in atTop, MonoRel (Step n))
    (hevac : ∀ᶠ n in atTop, RelEvacuates (Step n) (Q n) (T n))
    (hfat : UniformlyFat β Q x r)
    (hthrift : ∀ᶠ n in atTop, V n * T n = (Q n).card)
    (hW : ∀ᶠ n : ℕ in atTop, cW * (n : ℝ) ^ (3 : ℝ) ≤ ((Q n).card : ℝ) ∧
      ((Q n).card : ℝ) ≤ CW * (n : ℝ) ^ (3 : ℝ))
    (hV : ∀ᶠ n : ℕ in atTop, cV * (n : ℝ) ^ ((9 : ℝ) / 4) ≤ (V n : ℝ) ∧
      (V n : ℝ) ≤ CV * (n : ℝ) ^ ((9 : ℝ) / 4)) :
    3 ≤ d ∧ ((∀ᶠ n : ℕ in atTop, (T n : ℝ) ≤ C * (r n : ℝ)) → d = 3) := by
  have hβ1 : 1 ≤ β := hfat.one_le_beta
  have hβpos : 0 < β := by linarith
  have hd1pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hTge : ∀ᶠ n in atTop, 2 * r n + 1 ≤ T n := by
    filter_upwards [hloc, hmono, hevac, hfat] with n hln hmn hen hfn
    exact mono_localRel_evacuate_ball_time_ge hln hmn hfn.1 hen
  have hth := thrifty_theta_time_tendsto hcW hCW hcV hCV hthrift hW hV
  have hT34 : Tendsto (fun n : ℕ => Real.log (T n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 ((3 : ℝ) / 4)) := by
    simpa [show (3 : ℝ) - 9 / 4 = 3 / 4 by norm_num] using hth.2.2
  have hEvLo : ∀ᶠ n : ℕ in atTop,
      (3 : ℝ) / ((d : ℝ) + 1) + (Real.log cW - Real.log β) / (((d : ℝ) + 1) * Real.log (n : ℝ)) ≤
        Real.log (T n : ℝ) / Real.log (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 2, hTge, hfat, hW] with n hn hTn hfn hWn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hTpos : (0 : ℝ) < (T n : ℝ) := by exact_mod_cast (by omega : 0 < T n)
    have hvol : cW * (n : ℝ) ^ (3 : ℝ) ≤ β * (T n : ℝ) ^ (d + 1) := by
      have hTr : ((2 * r n + 1 : ℕ) : ℝ) ≤ (T n : ℝ) := by exact_mod_cast hTn
      exact hWn.1.trans (hfn.2.trans (by gcongr))
    have hlog := Real.log_le_log (mul_pos hcW (Real.rpow_pos_of_pos hn0 3)) hvol
    rw [Real.log_mul hcW.ne' (Real.rpow_pos_of_pos hn0 3).ne', Real.log_rpow hn0,
      Real.log_mul hβpos.ne' (pow_pos hTpos (d + 1)).ne', Real.log_pow] at hlog
    push_cast at hlog
    rw [show (3 : ℝ) / ((d : ℝ) + 1) +
          (Real.log cW - Real.log β) / (((d : ℝ) + 1) * Real.log (n : ℝ)) =
        (Real.log cW - Real.log β + 3 * Real.log (n : ℝ)) / (((d : ℝ) + 1) * Real.log (n : ℝ))
        by field_simp [hd1pos.ne', hlogn.ne']; ring,
      div_le_div_iff₀ (mul_pos hd1pos hlogn) hlogn]
    nlinarith
  have hLTend : Tendsto (fun n : ℕ =>
      (3 : ℝ) / ((d : ℝ) + 1) + (Real.log cW - Real.log β) / (((d : ℝ) + 1) * Real.log (n : ℝ)))
      atTop (𝓝 ((3 : ℝ) / ((d : ℝ) + 1))) := by
    have hEq : (fun n : ℕ =>
        (3 : ℝ) / ((d : ℝ) + 1) + (Real.log cW - Real.log β) / (((d : ℝ) + 1) * Real.log (n : ℝ))) =
        (fun n : ℕ =>
          (3 : ℝ) / ((d : ℝ) + 1) + ((Real.log cW - Real.log β) / ((d : ℝ) + 1)) / Real.log (n : ℝ)) := by
      funext n; rw [div_div]
    rw [hEq]
    simpa using (tendsto_const_nhds (x := (3 : ℝ) / ((d : ℝ) + 1))).add
      (tendsto_const_div_log_nat _)
  have hle : (3 : ℝ) / ((d : ℝ) + 1) ≤ 3 / 4 := le_of_tendsto_of_tendsto hLTend hT34 hEvLo
  have hdge : 3 ≤ d := by
    have hd3R : (3 : ℝ) ≤ (d : ℝ) := by
      have := (div_le_iff₀ hd1pos).mp hle; linarith
    exact_mod_cast hd3R
  refine ⟨hdge, fun hopt => ?_⟩
  have hCpos : 0 < C := by
    obtain ⟨n, hTn, hon⟩ := (hTge.and hopt).exists
    have h1 : (1 : ℝ) ≤ C * (r n : ℝ) := by
      have : (1 : ℝ) ≤ (T n : ℝ) := by exact_mod_cast (by omega : 1 ≤ T n)
      linarith
    by_contra hle0
    have hC0 : C ≤ 0 := not_lt.mp hle0
    have : C * (r n : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC0 (Nat.cast_nonneg _)
    linarith
  have hEvHi : ∀ᶠ n : ℕ in atTop,
      Real.log (T n : ℝ) / Real.log (n : ℝ) ≤
        (3 : ℝ) / ((d : ℝ) + 1) +
          Real.log (C ^ (d + 1) * CW) / (((d : ℝ) + 1) * Real.log (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 2, hTge, hfat, hW, hopt] with n hn hTn hfn hWn hon
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hTpos : (0 : ℝ) < (T n : ℝ) := by exact_mod_cast (by omega : 0 < T n)
    have hTpow : (T n : ℝ) ^ (d + 1) ≤ (C ^ (d + 1) * CW) * (n : ℝ) ^ (3 : ℝ) := by
      calc (T n : ℝ) ^ (d + 1)
          ≤ C ^ (d + 1) * ((Q n).card : ℝ) := inscribed_ball_time_pow_le hCpos.le hfn.1 hon
        _ ≤ C ^ (d + 1) * (CW * (n : ℝ) ^ (3 : ℝ)) := by gcongr; exact hWn.2
        _ = (C ^ (d + 1) * CW) * (n : ℝ) ^ (3 : ℝ) := by ring
    have hKpos : 0 < C ^ (d + 1) * CW := mul_pos (pow_pos hCpos (d + 1)) hCW
    have hlog := Real.log_le_log (pow_pos hTpos (d + 1)) hTpow
    rw [Real.log_pow, Real.log_mul hKpos.ne' (Real.rpow_pos_of_pos hn0 3).ne',
      Real.log_rpow hn0] at hlog
    push_cast at hlog
    rw [show (3 : ℝ) / ((d : ℝ) + 1) +
          Real.log (C ^ (d + 1) * CW) / (((d : ℝ) + 1) * Real.log (n : ℝ)) =
        (Real.log (C ^ (d + 1) * CW) + 3 * Real.log (n : ℝ)) / (((d : ℝ) + 1) * Real.log (n : ℝ))
        by field_simp [hd1pos.ne', hlogn.ne']; ring,
      div_le_div_iff₀ hlogn (mul_pos hd1pos hlogn)]
    nlinarith
  have hHTend : Tendsto (fun n : ℕ =>
      (3 : ℝ) / ((d : ℝ) + 1) +
        Real.log (C ^ (d + 1) * CW) / (((d : ℝ) + 1) * Real.log (n : ℝ)))
      atTop (𝓝 ((3 : ℝ) / ((d : ℝ) + 1))) := by
    have hEq : (fun n : ℕ =>
        (3 : ℝ) / ((d : ℝ) + 1) +
          Real.log (C ^ (d + 1) * CW) / (((d : ℝ) + 1) * Real.log (n : ℝ))) =
        (fun n : ℕ =>
          (3 : ℝ) / ((d : ℝ) + 1) +
            (Real.log (C ^ (d + 1) * CW) / ((d : ℝ) + 1)) / Real.log (n : ℝ)) := by
      funext n; rw [div_div]
    rw [hEq]
    simpa using (tendsto_const_nhds (x := (3 : ℝ) / ((d : ℝ) + 1))).add
      (tendsto_const_div_log_nat _)
  have hge : (3 : ℝ) / 4 ≤ (3 : ℝ) / ((d : ℝ) + 1) := le_of_tendsto_of_tendsto hT34 hHTend hEvHi
  have hdle : d ≤ 3 := by
    have hd3R : (d : ℝ) ≤ 3 := by
      have := (le_div_iff₀ hd1pos).mp hge; linarith
    exact_mod_cast hd3R
  omega

end MonotoneStepRelations

/-! ## §4. Order-Theoretic Counts on `ProdGrid m` and Exact Agreement of Both Routes -/

section TwoRoutes

/-- Dropping coordinate `i` injects any antichain of `ProdGrid m` into the other `k - 1` chains. -/
theorem prodGrid_antichain_mul_le {k : ℕ} {m : Fin k → ℕ} (i : Fin k)
    (s : Finset (ProdGrid m)) (hs : IsAntichain (· ≤ ·) (s : Set (ProdGrid m))) :
    (m i + 1) * s.card ≤ (univ : Finset (ProdGrid m)).card := by
  let rest := (j : {j : Fin k // j ≠ i}) → Fin (m j.1 + 1)
  have hinj : Set.InjOn (fun x : ProdGrid m => (fun j : {j : Fin k // j ≠ i} => x j.1))
      (s : Set (ProdGrid m)) := by
    intro x hx y hy hxy
    by_contra hne
    have hrest : ∀ j ≠ i, x j = y j := fun j hj => congrFun hxy ⟨j, hj⟩
    rcases le_total (x i) (y i) with hl | hl
    · refine hs hx hy hne fun j => ?_
      by_cases hji : j = i
      · subst hji; exact hl
      · exact (hrest j hji).le
    · refine hs hy hx (Ne.symm hne) fun j => ?_
      by_cases hji : j = i
      · subst hji; exact hl
      · exact (hrest j hji).ge
  have hle : s.card ≤ (univ : Finset rest).card :=
    Finset.card_le_card_of_injOn (fun x : ProdGrid m => (fun j : {j : Fin k // j ≠ i} => x j.1))
      (fun _ _ => mem_coe.mpr (mem_univ _)) hinj
  have hcard_rest : (univ : Finset rest).card = ∏ j ∈ univ.erase i, (m j + 1) := by
    simp only [rest, card_univ, Fintype.card_pi, Fintype.card_fin]
    symm
    exact Finset.prod_subtype (univ.erase i) (fun _ => by simp) (fun j => m j + 1)
  rw [card_prodGrid, ← Finset.mul_prod_erase univ (fun j => m j + 1) (mem_univ i)]
  exact Nat.mul_le_mul_left (m i + 1) (hle.trans_eq hcard_rest)

theorem width_prodGrid_mul_le {k : ℕ} (m : Fin k → ℕ) (i : Fin k) :
    (m i + 1) * width (univ : Finset (ProdGrid m)) ≤ (univ : Finset (ProdGrid m)).card := by
  have hle : width (univ : Finset (ProdGrid m)) ≤ ∏ j ∈ univ.erase i, (m j + 1) := by
    apply Finset.sup_le
    intro a ha
    rw [mem_antichainSet_iff] at ha
    have h1 := prodGrid_antichain_mul_le i a ha.2
    rw [card_prodGrid, ← Finset.mul_prod_erase univ (fun j => m j + 1) (mem_univ i)] at h1
    exact Nat.le_of_mul_le_mul_left h1 (Nat.succ_pos (m i))
  rw [card_prodGrid, ← Finset.mul_prod_erase univ (fun j => m j + 1) (mem_univ i)]
  exact Nat.mul_le_mul_left (m i + 1) hle

theorem maxLevelCard_mul_le {k : ℕ} (m : Fin k → ℕ) (i : Fin k) :
    (m i + 1) * maxLevelCard m ≤ (univ : Finset (ProdGrid m)).card :=
  (Nat.mul_le_mul_left (m i + 1) (maxLevelCard_le_width m)).trans (width_prodGrid_mul_le m i)

theorem maxLevelCard_pos {k : ℕ} (m : Fin k → ℕ) : 0 < maxLevelCard m := by
  have h := card_prodGrid_le_height_mul_maxLevelCard m
  have hpos : 0 < (univ : Finset (ProdGrid m)).card := by
    rw [card_prodGrid]; exact Finset.prod_pos fun i _ => Nat.succ_pos (m i)
  by_contra h0
  have : maxLevelCard m = 0 := by omega
  rw [this, mul_zero] at h; omega

/-- For every product of `k ≥ 1` chains (equal or unequal), `maxLevelCard^k ≤ width^k ≤ R^(k - 1)`. -/
theorem maxLevelCard_pow_le {k : ℕ} (hk : 0 < k) (m : Fin k → ℕ) :
    maxLevelCard m ^ k ≤ width (univ : Finset (ProdGrid m)) ^ k ∧
      width (univ : Finset (ProdGrid m)) ^ k ≤ (univ : Finset (ProdGrid m)).card ^ (k - 1) := by
  refine ⟨Nat.pow_le_pow_left (maxLevelCard_le_width m) k, ?_⟩
  set R := (univ : Finset (ProdGrid m)).card
  set W := width (univ : Finset (ProdGrid m))
  have hR : 0 < R := by dsimp only [R]; rw [card_prodGrid]; exact Finset.prod_pos fun i _ => Nat.succ_pos (m i)
  have hprod : ∏ i : Fin k, ((m i + 1) * W) ≤ ∏ _i : Fin k, R :=
    Finset.prod_le_prod fun i _ => width_prodGrid_mul_le m i
  rw [Finset.prod_mul_distrib, ← card_prodGrid, Finset.prod_const, Finset.prod_const,
    Finset.card_fin] at hprod
  have hpow : R ^ k = R * R ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
  rw [hpow] at hprod
  exact Nat.le_of_mul_le_mul_left hprod hR

theorem maxLevelCard_log_ratio_le {k : ℕ} (hk : 0 < k) (m : Fin k → ℕ)
    (hR : 1 < (univ : Finset (ProdGrid m)).card) :
    Real.log (maxLevelCard m : ℝ) / Real.log ((univ : Finset (ProdGrid m)).card : ℝ) ≤
      ((k : ℝ) - 1) / k := by
  have hlogR : 0 < Real.log ((univ : Finset (ProdGrid m)).card : ℝ) :=
    Real.log_pos (by exact_mod_cast hR)
  have hLr : (0 : ℝ) < maxLevelCard m := by exact_mod_cast maxLevelCard_pos m
  have hpowNat := (maxLevelCard_pow_le hk m).1.trans (maxLevelCard_pow_le hk m).2
  have hpow : (maxLevelCard m : ℝ) ^ k ≤ ((univ : Finset (ProdGrid m)).card : ℝ) ^ (k - 1) := by
    exact_mod_cast hpowNat
  have hlog := Real.log_le_log (pow_pos hLr k) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  rw [hk1] at hlog
  rw [div_le_div_iff₀ hlogR hkR]
  nlinarith

/-- **Route 2 Lower Bound (`4 ≤ k`, unconditionally — NO fatness, NO thrift, NO equal chains):**
if a family of `k`-chain products `ProdGrid (m n)` has `|grid| ≍ n^3` and
`maxLevelCard (m n) ≍ n^(9/4)`, then `log maxLevelCard / log |grid| → 3/4` and **`4 ≤ k`**
(equivalently `3 ≤ k - 1`). -/
theorem order_route_four_le_k {k : ℕ} (hk : 0 < k) {cW CW cV CV : ℝ}
    (hcW : 0 < cW) (hCW : 0 < CW) (hcV : 0 < cV) (hCV : 0 < CV)
    (m : ℕ → Fin k → ℕ)
    (hW : ∀ᶠ n : ℕ in atTop, cW * (n : ℝ) ^ (3 : ℝ) ≤ ((univ : Finset (ProdGrid (m n))).card : ℝ) ∧
      ((univ : Finset (ProdGrid (m n))).card : ℝ) ≤ CW * (n : ℝ) ^ (3 : ℝ))
    (hV : ∀ᶠ n : ℕ in atTop, cV * (n : ℝ) ^ ((9 : ℝ) / 4) ≤ (maxLevelCard (m n) : ℝ) ∧
      (maxLevelCard (m n) : ℝ) ≤ CV * (n : ℝ) ^ ((9 : ℝ) / 4)) :
    Tendsto (fun n : ℕ => Real.log (maxLevelCard (m n) : ℝ) /
        Real.log ((univ : Finset (ProdGrid (m n))).card : ℝ)) atTop (𝓝 ((3 : ℝ) / 4)) ∧
      4 ≤ k := by
  have hlogW := tendsto_log_div_log_of_theta hcW hCW hW
  have hlogV := tendsto_log_div_log_of_theta hcV hCV hV
  have hratio : Tendsto (fun n : ℕ => Real.log (maxLevelCard (m n) : ℝ) /
      Real.log ((univ : Finset (ProdGrid (m n))).card : ℝ)) atTop (𝓝 ((3 : ℝ) / 4)) := by
    have hdiv := hlogV.div hlogW (by norm_num : (3 : ℝ) ≠ 0)
    have heq : (9 : ℝ) / 4 / 3 = 3 / 4 := by norm_num
    rw [heq] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hlogn : Real.log (n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    simp only [Pi.div_apply]
    field_simp [hlogn]
  have hRgt1 : ∀ᶠ n : ℕ in atTop, 1 < (univ : Finset (ProdGrid (m n))).card := by
    have hgrow : Tendsto (fun n : ℕ => cW * (n : ℝ) ^ (3 : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hcW (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3) |>.comp
        tendsto_natCast_atTop_atTop)
    filter_upwards [hW, hgrow.eventually_gt_atTop 1] with n hWn hgt
    have : (1 : ℝ) < ((univ : Finset (ProdGrid (m n))).card : ℝ) := lt_of_lt_of_le hgt hWn.1
    exact_mod_cast this
  have hle : (3 : ℝ) / 4 ≤ ((k : ℝ) - 1) / k := by
    refine le_of_tendsto hratio ?_
    filter_upwards [hRgt1] with n hn
    exact maxLevelCard_log_ratio_le hk (m n) hn
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [div_le_div_iff₀ (by norm_num) hkR] at hle
  have hk4 : (4 : ℝ) ≤ k := by linarith
  exact ⟨hratio, by exact_mod_cast hk4⟩

/-- **Counterexample (`k = 7` attains exact `|grid| = L^8` and `maxLevelCard = L^6 = |grid|^(3/4)`):**
six chains of length `L = m + 1` and one of length `L^2`. With `L = s^3`, `n = s^8`,
`|grid| = s^24 = n^3` and `maxLevelCard = s^18 = n^(9/4)`, so `(n^3, n^(9/4))` on `ProdGrid`
alone does NOT force `k = 4` without chain balance / fatness / minimal `k`. -/
def sevenLengths (m : ℕ) : Fin 7 → ℕ :=
  fun i => if i.1 < 6 then m else (m + 1) ^ 2 - 1

theorem seven_chains_maxLevel_counterexample (m : ℕ) (hm : 4 ≤ m) :
    (univ : Finset (ProdGrid (sevenLengths m))).card = (m + 1) ^ 8 ∧
      maxLevelCard (sevenLengths m) = (m + 1) ^ 6 ∧
      width (univ : Finset (ProdGrid (sevenLengths m))) = (m + 1) ^ 6 ∧
      height (univ : Finset (ProdGrid (sevenLengths m))) = 6 * m + (m + 1) ^ 2 := by
  have hL2 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow 2 (m + 1) (Nat.succ_pos m)
  have hcard : (univ : Finset (ProdGrid (sevenLengths m))).card = (m + 1) ^ 8 := by
    rw [card_prodGrid]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, sevenLengths]
    have hsub : (m + 1) ^ 2 - 1 + 1 = (m + 1) ^ 2 := by omega
    simp [hsub]; ring
  have hH : height (univ : Finset (ProdGrid (sevenLengths m))) = 6 * m + (m + 1) ^ 2 := by
    rw [height_prodGrid]
    simp [Fin.sum_univ_succ, sevenLengths]
    omega
  have hWle : width (univ : Finset (ProdGrid (sevenLengths m))) ≤ (m + 1) ^ 6 := by
    have h1 := width_prodGrid_mul_le (sevenLengths m) (Fin.last 6)
    rw [hcard] at h1
    have h6 : sevenLengths m (Fin.last 6) + 1 = (m + 1) ^ 2 := by
      simp [sevenLengths]; omega
    rw [h6] at h1
    have hpow : (m + 1) ^ 8 = (m + 1) ^ 2 * (m + 1) ^ 6 := by ring
    rw [hpow] at h1
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  -- Construct `(m + 1)^6` points all at rank `6 * m`:
  have h6m_lt : 6 * m < (m + 1) ^ 2 := by nlinarith
  let f : (Fin 6 → Fin (m + 1)) → ProdGrid (sevenLengths m) := fun a i =>
    if h : i.1 < 6 then
      ⟨(a ⟨i.1, h⟩).1, by simp only [sevenLengths, h, ite_true]; exact (a ⟨i.1, h⟩).isLt⟩
    else
      ⟨6 * m - ∑ j : Fin 6, (a j : ℕ), by
        simp only [sevenLengths, h, ite_false]; omega⟩
  have hf_rank : ∀ a : Fin 6 → Fin (m + 1), prodRank (f a) = 6 * m := by
    intro a
    have hsum_le : ∑ j : Fin 6, (a j : ℕ) ≤ 6 * m := by
      calc ∑ j : Fin 6, (a j : ℕ) ≤ ∑ _j : Fin 6, m :=
            Finset.sum_le_sum fun j _ => Nat.lt_succ_iff.mp (a j).isLt
        _ = 6 * m := by simp
    unfold prodRank
    rw [Fin.sum_univ_castSucc]
    have hcast : ∑ j : Fin 6, (f a j.castSucc : ℕ) = ∑ j : Fin 6, (a j : ℕ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [f, j.isLt]
    have hlast : (f a (Fin.last 6) : ℕ) = 6 * m - ∑ j : Fin 6, (a j : ℕ) := by
      simp [f]
    rw [hcast, hlast]
    omega
  have hf_inj : Function.Injective f := by
    intro a b hab
    funext j
    have := congrArg (fun g : ProdGrid (sevenLengths m) => (g ⟨j.1, Nat.lt_trans j.isLt (by decide)⟩ : ℕ)) hab
    simp [f, j.isLt] at this
    exact Fin.ext this
  have hlev_ge : (m + 1) ^ 6 ≤ (prodLevel (sevenLengths m) (6 * m)).card := by
    have hsub : (univ : Finset (Fin 6 → Fin (m + 1))).image f ⊆
        prodLevel (sevenLengths m) (6 * m) := by
      intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      simp [prodLevel, hf_rank a]
    calc (m + 1) ^ 6
        = ((univ : Finset (Fin 6 → Fin (m + 1))).image f).card := by
            rw [Finset.card_image_of_injective _ hf_inj]; simp
      _ ≤ (prodLevel (sevenLengths m) (6 * m)).card := Finset.card_le_card hsub
  have hsum_ge : 6 * m ≤ ∑ i : Fin 7, sevenLengths m i := by
    have : height (univ : Finset (ProdGrid (sevenLengths m))) = (∑ i, sevenLengths m i) + 1 :=
      height_prodGrid (sevenLengths m)
    omega
  have hLge : (m + 1) ^ 6 ≤ maxLevelCard (sevenLengths m) :=
    hlev_ge.trans (prodLevel_card_le_maxLevelCard (sevenLengths m) hsum_ge)
  have hLeq : maxLevelCard (sevenLengths m) = (m + 1) ^ 6 :=
    le_antisymm ((maxLevelCard_le_width _).trans hWle) hLge
  have hWeq : width (univ : Finset (ProdGrid (sevenLengths m))) = (m + 1) ^ 6 :=
    le_antisymm hWle (hLge.trans (maxLevelCard_le_width _))
  exact ⟨hcard, hLeq, hWeq, hH⟩

/-- **Width-exponent saturation on `maxLevelCard` forces asymptotically equal chain exponents:**
if `log maxLevelCard / log |grid| → (k - 1) / k`, then every chain carries share `1 / k` of
`log |grid|`. At minimal `k = 4` and `3 / 4`, every chain has length `|grid|^(1/4 + o(1))`. -/
theorem maxLevel_saturation_forces_equal_exponents {k : ℕ} (hk : 0 < k)
    (m : ℕ → Fin k → ℕ)
    (hgrow : Tendsto (fun n => (univ : Finset (ProdGrid (m n))).card) atTop atTop)
    (hsat : Tendsto (fun n => Real.log (maxLevelCard (m n) : ℝ) /
      Real.log ((univ : Finset (ProdGrid (m n))).card : ℝ)) atTop (𝓝 (((k : ℝ) - 1) / k))) :
    ∀ i : Fin k, Tendsto (fun n => Real.log ((m n i : ℝ) + 1) /
      Real.log ((univ : Finset (ProdGrid (m n))).card : ℝ)) atTop (𝓝 (1 / (k : ℝ))) := by
  intro i
  set w : ℕ → ℝ := fun n => Real.log (maxLevelCard (m n) : ℝ) /
    Real.log ((univ : Finset (ProdGrid (m n))).card : ℝ)
  have hhi_lim : Tendsto (fun n => 1 - w n) atTop (𝓝 (1 / (k : ℝ))) := by
    have h1 : 1 - ((k : ℝ) - 1) / k = 1 / (k : ℝ) := by
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      field_simp; ring
    rw [← h1]; exact tendsto_const_nhds.sub hsat
  have hlo_lim : Tendsto (fun n => ((k : ℝ) - 1) * w n - ((k : ℝ) - 2)) atTop (𝓝 (1 / (k : ℝ))) := by
    have h1 : ((k : ℝ) - 1) * (((k : ℝ) - 1) / k) - ((k : ℝ) - 2) = 1 / (k : ℝ) := by
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      field_simp; ring
    rw [← h1]; exact (tendsto_const_nhds.mul hsat).sub tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [hgrow.eventually_gt_atTop 1] with n hn
    have hlogR : 0 < Real.log ((univ : Finset (ProdGrid (m n))).card : ℝ) :=
      Real.log_pos (by exact_mod_cast hn)
    have hLr : (0 : ℝ) < maxLevelCard (m n) := by exact_mod_cast maxLevelCard_pos (m n)
    have hupper : ∀ j : Fin k, Real.log ((m n j : ℝ) + 1) /
        Real.log ((univ : Finset (ProdGrid (m n))).card : ℝ) ≤ 1 - w n := by
      intro j
      have hmul : ((m n j : ℝ) + 1) * (maxLevelCard (m n) : ℝ) ≤
          ((univ : Finset (ProdGrid (m n))).card : ℝ) := by
        exact_mod_cast maxLevelCard_mul_le (m n) j
      have hlog := Real.log_le_log (by positivity) hmul
      rw [Real.log_mul (by positivity) hLr.ne'] at hlog
      dsimp only [w]
      rw [le_sub_iff_add_le, ← add_div, div_le_one hlogR]
      exact hlog
    have hsum1 : ∑ j : Fin k, Real.log ((m n j : ℝ) + 1) /
        Real.log ((univ : Finset (ProdGrid (m n))).card : ℝ) = 1 := by
      rw [← Finset.sum_div, ← Real.log_prod (fun j _ => by positivity)]
      have hR : ∏ j : Fin k, ((m n j : ℝ) + 1) = ((univ : Finset (ProdGrid (m n))).card : ℝ) := by
        rw [card_prodGrid]; push_cast; rfl
      rw [hR, div_self hlogR.ne']
    have herase : ∑ j ∈ univ.erase i, Real.log ((m n j : ℝ) + 1) /
        Real.log ((univ : Finset (ProdGrid (m n))).card : ℝ) ≤ ((k : ℝ) - 1) * (1 - w n) := by
      calc _ ≤ ∑ _j ∈ univ.erase i, (1 - w n) := Finset.sum_le_sum fun j _ => hupper j
        _ = ((univ.erase i).card : ℝ) * (1 - w n) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((k : ℝ) - 1) * (1 - w n) := by
            rw [Finset.card_erase_of_mem (mem_univ i), Finset.card_fin, Nat.cast_sub hk, Nat.cast_one]
    have hsplit : Real.log ((m n i : ℝ) + 1) /
        Real.log ((univ : Finset (ProdGrid (m n))).card : ℝ) +
        ∑ j ∈ univ.erase i, Real.log ((m n j : ℝ) + 1) /
          Real.log ((univ : Finset (ProdGrid (m n))).card : ℝ) = 1 := by
      rw [Finset.add_sum_erase univ
        (fun j => Real.log ((m n j : ℝ) + 1) / Real.log ((univ : Finset (ProdGrid (m n))).card : ℝ))
        (mem_univ i)]
      exact hsum1
    linarith
  · filter_upwards [hgrow.eventually_gt_atTop 1] with n hn
    have hlogR : 0 < Real.log ((univ : Finset (ProdGrid (m n))).card : ℝ) :=
      Real.log_pos (by exact_mod_cast hn)
    have hLr : (0 : ℝ) < maxLevelCard (m n) := by exact_mod_cast maxLevelCard_pos (m n)
    have hmul : ((m n i : ℝ) + 1) * (maxLevelCard (m n) : ℝ) ≤
        ((univ : Finset (ProdGrid (m n))).card : ℝ) := by
      exact_mod_cast maxLevelCard_mul_le (m n) i
    have hlog := Real.log_le_log (by positivity) hmul
    rw [Real.log_mul (by positivity) hLr.ne'] at hlog
    dsimp only [w]
    rw [le_sub_iff_add_le, ← add_div, div_le_one hlogR]
    exact hlog

/-- **Exact rational equivalence of the two dimension formulas (Route 1 vs Route 2):**
for any rational exponents `0 < w < m` and `k ≥ 1`,
`(k - 1) / k = w / m ↔ k - 1 = w / (m - w)`.
At `(m, w) = (3, 9/4)`: both hold iff `k = 4` (`d = k - 1 = 3`). -/
theorem two_routes_dim_formula_iff {k : ℕ} (hk : 1 ≤ k) {m w : ℚ} (hm : 0 < m) (hwm : w < m) :
    (((k : ℚ) - 1) / (k : ℚ) = w / m ↔ ((k - 1 : ℕ) : ℚ) = w / (m - w)) ∧
      ((((k : ℚ) - 1) / (k : ℚ) = ((9 : ℚ) / 4) / 3 ↔ k = 4) ∧
        (((k - 1 : ℕ) : ℚ) = ((9 : ℚ) / 4) / (3 - (9 : ℚ) / 4) ↔ k - 1 = 3)) := by
  have hkQ : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hsub : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  have hmw : m - w ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hsub, div_eq_div_iff hkQ hm.ne', eq_div_iff hmw]
    constructor <;> intro h <;> nlinarith
  · constructor
    · intro h
      field_simp at h
      exact_mod_cast (by linarith : (k : ℚ) = 4)
    · rintro rfl; norm_num
  · rw [hsub]
    constructor
    · intro h
      have : (k : ℚ) = 4 := by linarith
      have hk4 : k = 4 := by exact_mod_cast this
      omega
    · intro h
      have hk4 : k = 4 := by omega
      subst hk4; norm_num

/-- **Exact sandwich on a fat `gridBox m`:** under `IsFat β (gridBox m) x₀ r`,
`maxLevelCard m ≤ width ≤ crossCount (shiftPerm i) (gridBox m) ≤ (k * β) * maxLevelCard m`,
and `m i + 1 ≤ height ≤ (k * β) * (m i + 1)`. -/
theorem gridBox_isFat_level_shift_sandwich {k r : ℕ} {β : ℝ} {m : Fin k → ℕ} {x₀ : Fin k → ℤ}
    (hfat : IsFat β (gridBox m) x₀ r) (i : Fin k) :
    (maxLevelCard m : ℝ) ≤ (width (univ : Finset (ProdGrid m)) : ℝ) ∧
      (width (univ : Finset (ProdGrid m)) : ℝ) ≤ (crossCount (shiftPerm i) (gridBox m) : ℝ) ∧
      (crossCount (shiftPerm i) (gridBox m) : ℝ) ≤ (k : ℝ) * β * (maxLevelCard m : ℝ) ∧
      ((m i + 1 : ℕ) : ℝ) ≤ (height (univ : Finset (ProdGrid m)) : ℝ) ∧
      (height (univ : Finset (ProdGrid m)) : ℝ) ≤ (k : ℝ) * β * ((m i + 1 : ℕ) : ℝ) := by
  have hβ1 : 1 ≤ β := hfat.one_le_beta
  have hW_le_cc : width (univ : Finset (ProdGrid m)) ≤ crossCount (shiftPerm i) (gridBox m) := by
    have h1 := width_prodGrid_mul_le m i
    rw [card_prodGrid, ← Finset.mul_prod_erase univ (fun j => m j + 1) (mem_univ i)] at h1
    rw [(shiftPerm_crossCount m i).1]
    exact Nat.le_of_mul_le_mul_left h1 (Nat.succ_pos (m i))
  have hH_ge : m i + 1 ≤ height (univ : Finset (ProdGrid m)) := by
    rw [height_prodGrid]
    have := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hH_le : (height (univ : Finset (ProdGrid m)) : ℝ) ≤
      (k : ℝ) * β * ((m i + 1 : ℕ) : ℝ) := by
    have h1 : height (univ : Finset (ProdGrid m)) ≤ ∑ j : Fin k, (m j + 1) := by
      rw [height_prodGrid, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
        smul_eq_mul, mul_one]
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 i)
      omega
    have hsum : (∑ j : Fin k, ((m j + 1 : ℕ) : ℝ)) ≤ (k : ℝ) * β * ((m i + 1 : ℕ) : ℝ) := by
      have hiLo := (gridBox_isFat_chain_bounds hfat i).1
      calc ∑ j : Fin k, ((m j + 1 : ℕ) : ℝ)
          ≤ ∑ _j : Fin k, (β * ((2 * r + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun j _ => (gridBox_isFat_chain_bounds hfat j).2
        _ = (k : ℝ) * (β * ((2 * r + 1 : ℕ) : ℝ)) := by simp
        _ ≤ (k : ℝ) * (β * ((m i + 1 : ℕ) : ℝ)) := by gcongr
        _ = (k : ℝ) * β * ((m i + 1 : ℕ) : ℝ) := by ring
    exact (by exact_mod_cast h1 : (height (univ : Finset (ProdGrid m)) : ℝ) ≤
      ∑ j : Fin k, ((m j + 1 : ℕ) : ℝ)).trans hsum
  have hcc_le : (crossCount (shiftPerm i) (gridBox m) : ℝ) ≤
      (k : ℝ) * β * (maxLevelCard m : ℝ) := by
    have hmir : ((gridBox m).card : ℝ) ≤
        (height (univ : Finset (ProdGrid m)) : ℝ) * (maxLevelCard m : ℝ) := by
      rw [card_gridBox, ← card_prodGrid]
      exact_mod_cast card_prodGrid_le_height_mul_maxLevelCard m
    have hth : (crossCount (shiftPerm i) (gridBox m) : ℝ) * ((m i + 1 : ℕ) : ℝ) =
        ((gridBox m).card : ℝ) := by exact_mod_cast shiftPerm_exact_thrift m i
    have hmul : (crossCount (shiftPerm i) (gridBox m) : ℝ) * ((m i + 1 : ℕ) : ℝ) ≤
        ((k : ℝ) * β * (maxLevelCard m : ℝ)) * ((m i + 1 : ℕ) : ℝ) := by
      calc (crossCount (shiftPerm i) (gridBox m) : ℝ) * ((m i + 1 : ℕ) : ℝ)
          = ((gridBox m).card : ℝ) := hth
        _ ≤ (height (univ : Finset (ProdGrid m)) : ℝ) * (maxLevelCard m : ℝ) := hmir
        _ ≤ ((k : ℝ) * β * ((m i + 1 : ℕ) : ℝ)) * (maxLevelCard m : ℝ) := by gcongr
        _ = ((k : ℝ) * β * (maxLevelCard m : ℝ)) * ((m i + 1 : ℕ) : ℝ) := by ring
    exact le_of_mul_le_mul_right hmul (by positivity)
  exact ⟨by exact_mod_cast maxLevelCard_le_width m, by exact_mod_cast hW_le_cc,
    hcc_le, by exact_mod_cast hH_ge, hH_le⟩

/-- **Route 2 on a `UniformlyFat` `gridBox (m n)` family proves `log maxLevelCard / log |grid| → (k - 1) / k`.** -/
theorem fat_gridBox_maxLevel_exponent {k : ℕ} (hk : 0 < k) {β : ℝ}
    {m : ℕ → Fin k → ℕ} {x : ℕ → Fin k → ℤ} {r : ℕ → ℕ}
    (hfat : UniformlyFat β (fun n => gridBox (m n)) x r)
    (hgrow : Tendsto (fun n => (univ : Finset (ProdGrid (m n))).card) atTop atTop) :
    Tendsto (fun n : ℕ => Real.log (maxLevelCard (m n) : ℝ) /
        Real.log ((univ : Finset (ProdGrid (m n))).card : ℝ)) atTop (𝓝 (((k : ℝ) - 1) / k)) := by
  have hβ1 : 1 ≤ β := hfat.one_le_beta
  have hβpos : 0 < β := by linarith
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hKpos : (0 : ℝ) < (k : ℝ) * β := mul_pos hkR hβpos
  let i0 : Fin k := ⟨0, hk⟩
  have hloLim : Tendsto (fun n : ℕ =>
      ((k : ℝ) - 1) / k - Real.log ((k : ℝ) * β) /
        Real.log ((univ : Finset (ProdGrid (m n))).card : ℝ)) atTop (𝓝 (((k : ℝ) - 1) / k)) := by
    have hlogTop : Tendsto (fun n : ℕ =>
        Real.log ((univ : Finset (ProdGrid (m n))).card : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hgrow)
    have h0 : Tendsto (fun n : ℕ =>
        Real.log ((k : ℝ) * β) / Real.log ((univ : Finset (ProdGrid (m n))).card : ℝ))
        atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := Real.log ((k : ℝ) * β))).mul
        hlogTop.inv_tendsto_atTop
    simpa using (tendsto_const_nhds (x := ((k : ℝ) - 1) / k)).sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hloLim tendsto_const_nhds ?_ ?_
  · filter_upwards [hfat, hgrow.eventually_gt_atTop 1] with n hfn hRgt
    have hRpos : (0 : ℝ) < ((univ : Finset (ProdGrid (m n))).card : ℝ) := by
      exact_mod_cast (by omega : 0 < (univ : Finset (ProdGrid (m n))).card)
    have hlogR : 0 < Real.log ((univ : Finset (ProdGrid (m n))).card : ℝ) :=
      Real.log_pos (by exact_mod_cast hRgt)
    have hLr : (0 : ℝ) < maxLevelCard (m n) := by exact_mod_cast maxLevelCard_pos (m n)
    have hH : (height (univ : Finset (ProdGrid (m n))) : ℝ) ≤
        (k : ℝ) * β * ((2 * r n + 1 : ℕ) : ℝ) := by
      have h1 : height (univ : Finset (ProdGrid (m n))) ≤ ∑ j : Fin k, (m n j + 1) := by
        rw [height_prodGrid, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
          smul_eq_mul, mul_one]; omega
      calc (height (univ : Finset (ProdGrid (m n))) : ℝ)
          ≤ ∑ j : Fin k, ((m n j + 1 : ℕ) : ℝ) := by exact_mod_cast h1
        _ ≤ ∑ _j : Fin k, (β * ((2 * r n + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun j _ => (gridBox_isFat_chain_bounds hfn j).2
        _ = (k : ℝ) * β * ((2 * r n + 1 : ℕ) : ℝ) := by simp [mul_assoc]
    have hball : ((2 * r n + 1 : ℕ) : ℝ) ^ k ≤ ((univ : Finset (ProdGrid (m n))).card : ℝ) := by
      rw [card_prodGrid, ← card_gridBox]
      exact hfn.ball_card_le
    have hHpow : (height (univ : Finset (ProdGrid (m n))) : ℝ) ^ k ≤
        ((k : ℝ) * β) ^ k * ((univ : Finset (ProdGrid (m n))).card : ℝ) := by
      calc (height (univ : Finset (ProdGrid (m n))) : ℝ) ^ k
          ≤ ((k : ℝ) * β * ((2 * r n + 1 : ℕ) : ℝ)) ^ k :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hH k
        _ = ((k : ℝ) * β) ^ k * ((2 * r n + 1 : ℕ) : ℝ) ^ k := mul_pow _ _ k
        _ ≤ ((k : ℝ) * β) ^ k * ((univ : Finset (ProdGrid (m n))).card : ℝ) := by gcongr
    have hmir : ((univ : Finset (ProdGrid (m n))).card : ℝ) ≤
        (height (univ : Finset (ProdGrid (m n))) : ℝ) * (maxLevelCard (m n) : ℝ) := by
      exact_mod_cast card_prodGrid_le_height_mul_maxLevelCard (m n)
    have hpow : ((univ : Finset (ProdGrid (m n))).card : ℝ) ^ k ≤
        ((k : ℝ) * β) ^ k * ((univ : Finset (ProdGrid (m n))).card : ℝ) *
          (maxLevelCard (m n) : ℝ) ^ k := by
      calc ((univ : Finset (ProdGrid (m n))).card : ℝ) ^ k
          ≤ ((height (univ : Finset (ProdGrid (m n))) : ℝ) * (maxLevelCard (m n) : ℝ)) ^ k :=
            pow_le_pow_left₀ hRpos.le hmir k
        _ = (height (univ : Finset (ProdGrid (m n))) : ℝ) ^ k * (maxLevelCard (m n) : ℝ) ^ k :=
            mul_pow _ _ k
        _ ≤ (((k : ℝ) * β) ^ k * ((univ : Finset (ProdGrid (m n))).card : ℝ)) *
              (maxLevelCard (m n) : ℝ) ^ k := by gcongr
    have hlog := Real.log_le_log (pow_pos hRpos k) hpow
    rw [Real.log_pow, Real.log_mul (mul_pos (pow_pos hKpos k) hRpos).ne' (pow_pos hLr k).ne',
      Real.log_mul (pow_pos hKpos k).ne' hRpos.ne', Real.log_pow, Real.log_pow] at hlog
    rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ hkR hlogR]
    nlinarith
  · filter_upwards [hgrow.eventually_gt_atTop 1] with n hn
    exact maxLevelCard_log_ratio_le hk (m n) hn

/-- **EXACT AGREEMENT OF BOTH ROUTES ON A FAT `gridBox (m n)` FAMILY:**
given a `UniformlyFat β` family `gridBox (m n) ⊆ ℤ^(d + 1)` with `|gridBox (m n)| ≍ n^3`:
1. `maxLevelCard (m n) ≍ n^(9/4)` ↔ `width (m n) ≍ n^(9/4)` ↔ `crossCount (shiftPerm 0) ≍ n^(9/4)`
   (up to explicit constant `(d + 1) * β`).
2. Under `maxLevelCard (m n) ≍ n^(9/4)`, BOTH Route 1 (`Fat` + `shiftPerm 0`) AND Route 2
   (order theory on `ProdGrid (m n)` via `maxLevelCard`) prove **`d = 3`** (`k = d + 1 = 4`),
   and every chain has exact exponent `log (m n i + 1) / log |grid| → 1/4`. -/
theorem two_routes_agree_on_fat_gridBox {d : ℕ} {β cW CW cV CV : ℝ}
    (hcW : 0 < cW) (hCW : 0 < CW) (hcV : 0 < cV) (hCV : 0 < CV)
    {m : ℕ → Fin (d + 1) → ℕ} {x : ℕ → Fin (d + 1) → ℤ} {r : ℕ → ℕ}
    (hfat : UniformlyFat β (fun n => gridBox (m n)) x r)
    (hW : ∀ᶠ n : ℕ in atTop, cW * (n : ℝ) ^ (3 : ℝ) ≤ ((gridBox (m n)).card : ℝ) ∧
      ((gridBox (m n)).card : ℝ) ≤ CW * (n : ℝ) ^ (3 : ℝ))
    (hL : ∀ᶠ n : ℕ in atTop, cV * (n : ℝ) ^ ((9 : ℝ) / 4) ≤ (maxLevelCard (m n) : ℝ) ∧
      (maxLevelCard (m n) : ℝ) ≤ CV * (n : ℝ) ^ ((9 : ℝ) / 4)) :
    let K := ((d + 1 : ℕ) : ℝ) * β
    -- (a) Shift crossing count matches `maxLevelCard` up to constant `K`:
    (∀ᶠ n : ℕ in atTop,
      cV * (n : ℝ) ^ ((9 : ℝ) / 4) ≤ (crossCount (shiftPerm 0) (gridBox (m n)) : ℝ) ∧
      (crossCount (shiftPerm 0) (gridBox (m n)) : ℝ) ≤ (K * CV) * (n : ℝ) ^ ((9 : ℝ) / 4)) ∧
    -- (b) Route 1 (`Fat` + `shiftPerm 0`) yields `d = 3`:
    d = 3 ∧
    -- (c) Route 2 (order theory on `ProdGrid`) yields `d + 1 = 4` and equal chain exponents `1/4`:
    (d + 1 = 4 ∧
      ∀ i : Fin (d + 1), Tendsto (fun n => Real.log ((m n i : ℝ) + 1) /
        Real.log ((univ : Finset (ProdGrid (m n))).card : ℝ)) atTop (𝓝 (1 / (4 : ℝ)))) := by
  intro K
  have hβ1 : 1 ≤ β := hfat.one_le_beta
  have hKpos : 0 < K := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos d)) (by linarith)
  have hVshift : ∀ᶠ n : ℕ in atTop,
      cV * (n : ℝ) ^ ((9 : ℝ) / 4) ≤ (crossCount (shiftPerm 0) (gridBox (m n)) : ℝ) ∧
      (crossCount (shiftPerm 0) (gridBox (m n)) : ℝ) ≤ (K * CV) * (n : ℝ) ^ ((9 : ℝ) / 4) := by
    filter_upwards [hfat, hL] with n hfn hLn
    have hs := gridBox_isFat_level_shift_sandwich hfn 0
    refine ⟨hLn.1.trans (hs.1.trans hs.2.1), ?_⟩
    calc (crossCount (shiftPerm 0) (gridBox (m n)) : ℝ)
        ≤ K * (maxLevelCard (m n) : ℝ) := hs.2.2.1
      _ ≤ K * (CV * (n : ℝ) ^ ((9 : ℝ) / 4)) := by gcongr; exact hLn.2
      _ = (K * CV) * (n : ℝ) ^ ((9 : ℝ) / 4) := by ring
  -- Route 1 (`Fat` + `shiftPerm 0`):
  have hd_route1 : d = 3 :=
    gridBox_shift_nine_fourths_dim_eq_three hcW hCW hcV (mul_pos hKpos hCV) hfat hW hVshift
  -- Route 2 (order theory on `ProdGrid`):
  have hWgrid : ∀ᶠ n : ℕ in atTop,
      cW * (n : ℝ) ^ (3 : ℝ) ≤ ((univ : Finset (ProdGrid (m n))).card : ℝ) ∧
      ((univ : Finset (ProdGrid (m n))).card : ℝ) ≤ CW * (n : ℝ) ^ (3 : ℝ) := by
    filter_upwards [hW] with n hn
    rwa [card_gridBox, ← card_prodGrid] at hn
  have hgrow : Tendsto (fun n => (univ : Finset (ProdGrid (m n))).card) atTop atTop := by
    have hgrowR : Tendsto (fun n : ℕ => cW * (n : ℝ) ^ (3 : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hcW (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3) |>.comp
        tendsto_natCast_atTop_atTop)
    rw [tendsto_atTop]
    intro B
    filter_upwards [hWgrid, hgrowR.eventually_ge_atTop (B : ℝ)] with n hWn hB
    exact_mod_cast hB.trans hWn.1
  have hlim34 := (order_route_four_le_k (Nat.succ_pos d) hcW hCW hcV hCV m hWgrid hL).1
  have hlimk := fat_gridBox_maxLevel_exponent (Nat.succ_pos d) hfat hgrow
  have heq_exp : (((d + 1 : ℕ) : ℝ) - 1) / ((d + 1 : ℕ) : ℝ) = 3 / 4 :=
    tendsto_nhds_unique hlimk hlim34
  have hk4 : d + 1 = 4 := by
    have hpos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d)
    rw [div_eq_div_iff hpos.ne' (by norm_num : (4 : ℝ) ≠ 0)] at heq_exp
    have : ((d + 1 : ℕ) : ℝ) = 4 := by linarith
    exact_mod_cast this
  have hchains := maxLevel_saturation_forces_equal_exponents (Nat.succ_pos d) m hgrow hlimk
  have hchains4 : ∀ i : Fin (d + 1), Tendsto (fun n => Real.log ((m n i : ℝ) + 1) /
      Real.log ((univ : Finset (ProdGrid (m n))).card : ℝ)) atTop (𝓝 (1 / (4 : ℝ))) := by
    intro i
    have hi : Tendsto (fun n => Real.log ((m n i : ℝ) + 1) /
        Real.log ((univ : Finset (ProdGrid (m n))).card : ℝ)) atTop (𝓝 (1 / ((d + 1 : ℕ) : ℝ))) :=
      hchains i
    have h14 : (1 : ℝ) / ((d + 1 : ℕ) : ℝ) = 1 / 4 := by rw [hk4]; norm_num
    rwa [h14] at hi
  exact ⟨hVshift, hd_route1, hk4, hchains4⟩

end TwoRoutes

/-! ## §5. Diagnostic on `Chains.crossingStepSys`: State Space vs Site Count -/

section CrossingStepSysDiagnostic

/-- In `Chains.crossingStepSys σ Q K`, the reachable state space has cardinality
`∏_{c ∈ K} (exitDepth σ Q c + 1) ≥ 2 ^ K.card`, while the height is
`(∑_{c ∈ K} exitDepth σ Q c) + 1`. Thus for `V = K.card` crossing links,
`crossingStepSys` produces a `V`-dimensional `ProdGrid` of at least `2^V` subset-states,
not a 4-dimensional box of `|Q|` sites. -/
theorem crossingStepSys_card_and_height {ι : Type*} [DecidableEq ι]
    (σ : Equiv.Perm ι) (Q : Finset ι) (K : Finset (Crossing σ Q)) :
    let sys := crossingStepSys σ Q K
    let m : Fin K.card → ℕ := fun i => exitDepth σ Q (kindOf K i)
    Nat.card (Reachable sys) = ∏ i : Fin K.card, (m i + 1) ∧
      2 ^ K.card ≤ Nat.card (Reachable sys) ∧
      height (univ : Finset (ProdGrid m)) = (∑ i : Fin K.card, m i) + 1 ∧
      ∑ i : Fin K.card, m i ≤ Q.card := by
  intro sys m
  have e := crossingStepSys_orderIso_prodGrid σ Q K
  have hcard : Nat.card (Reachable sys) = ∏ i : Fin K.card, (m i + 1) := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ← Finset.card_univ, card_prodGrid]
  have h2 : 2 ^ K.card ≤ Nat.card (Reachable sys) := by
    rw [hcard]
    calc 2 ^ K.card = ∏ _i : Fin K.card, 2 := by rw [Finset.prod_const, Finset.card_fin]
      _ ≤ ∏ i : Fin K.card, (m i + 1) := Finset.prod_le_prod fun i _ => by
          have := exitDepth_pos σ Q (kindOf K i); dsimp only [m]; omega
  have hsum_le : ∑ i : Fin K.card, m i ≤ Q.card := by
    let f : (Σ i : Fin K.card, Fin (m i)) → Q := fun p =>
      ⟨σ.symm^[p.2.1] (kindOf K p.1).1.1, mem_box_of_lt_exitDepth σ Q (kindOf K p.1) p.2.isLt⟩
    have hinj : Function.Injective f := by
      rintro ⟨i₁, ⟨r₁, hr₁⟩⟩ ⟨i₂, ⟨r₂, hr₂⟩⟩ heq
      have hval : σ.symm^[r₁] (kindOf K i₁).1.1 = σ.symm^[r₂] (kindOf K i₂).1.1 :=
        congrArg Subtype.val heq
      have ⟨hc, hr⟩ := feeder_disjoint σ Q hr₁ hr₂ hval
      have hi : i₁ = i₂ := kindOf_injective K hc
      subst hi hr
      rfl
    have hle := Fintype.card_le_of_injective f hinj
    simpa only [Fintype.card_sigma, Fintype.card_fin, Fintype.card_coe] using hle
  exact ⟨hcard, h2, height_prodGrid m, hsum_le⟩

end CrossingStepSysDiagnostic

/-! ## §6. Per-Step Average vs Largest Layer (Removing the Layer Identification)

For `ProdGrid m` with `k ≥ 1` chains, `H = height (ProdGrid m) = (∑ i, m i) + 1`, and
`|grid| / H` is the average number of registrations per step of the record's own height.
We prove:
1. Exact height and average-level sandwich: `|grid| / H ≤ maxLevelCard m ≤ |grid|`
   (`avgLevel_le_maxLevelCard_le_card_nat`, `avgLevel_le_maxLevelCard_le_card_rat`).
2. Exact symmetry, unimodality, and middle-level maximality of rank levels
   (`prodLevel_symm`, `prodLevel_unimodal`, `maxLevelCard_eq_midLevel`), plus the exact
   unconditional upper bound `H * maxLevelCard m ≤ H * width ≤ k * |grid|` (`C_k = k`,
   NO chain balance needed! `maxLevelCard_avgLevel_sandwich_rat`), sharp asymptotically at
   `k = 2` (`two_chains_ratio_sharp`).
3. Removing the layer identification: `order_route_four_le_k_perStep` (and
   `order_route_four_le_k_of_height`) derives `maxLevelCard ≍ n^(9/4)` and `4 ≤ k` directly
   from `|grid| ≍ n^3` and `|grid| / H ≍ n^(9/4)` (equivalently `H ≍ n^(3/4)`) WITHOUT balance.
4. Balance test (`sevenLengths`): `sevenLengths_perStep_exact` and
   `sevenLengths_perStep_asymptotic_counterexample` show that `k = 7` realizes `|grid| ≍ n^3`,
   `H ≍ n^(3/4)`, `|grid| / H ≍ n^(9/4)`, and `maxLevelCard ≍ n^(9/4)`, so `k ≥ 4` needs NO
   balance while `k = 4` DOES need balance.
5. With chain balance (`ChainBalanced K`) or `UniformlyFat β`, `(W ≍ n^3, W/H ≍ n^(9/4))`
   pins `k = 4` (`d = 3`) and agrees with Route 1 (`balanced_order_route_perStep_eq_four`,
   `two_routes_agree_on_fat_gridBox_perStep`).
-/

section LayerRemoval

/-! ### (1) Height and average-level sandwich -/

theorem maxLevelCard_le_card_prodGrid {k : ℕ} (m : Fin k → ℕ) :
    maxLevelCard m ≤ (univ : Finset (ProdGrid m)).card := by
  unfold maxLevelCard
  apply Finset.sup_le
  intro c _
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem height_prodGrid_pos {k : ℕ} (m : Fin k → ℕ) :
    0 < height (univ : Finset (ProdGrid m)) := by
  rw [height_prodGrid]
  exact Nat.succ_pos _

/-- Exact `ℕ` form of Part (1): `H = (∑ i, m i) + 1`, `|grid| ≤ H * maxLevelCard`, and
`maxLevelCard ≤ |grid|`. -/
theorem avgLevel_le_maxLevelCard_le_card_nat {k : ℕ} (m : Fin k → ℕ) :
    height (univ : Finset (ProdGrid m)) = (∑ i, m i) + 1 ∧
      (univ : Finset (ProdGrid m)).card ≤
        height (univ : Finset (ProdGrid m)) * maxLevelCard m ∧
      maxLevelCard m ≤ (univ : Finset (ProdGrid m)).card :=
  ⟨height_prodGrid m, card_prodGrid_le_height_mul_maxLevelCard m, maxLevelCard_le_card_prodGrid m⟩

/-- Exact `ℚ` form of Part (1): `|grid| / H ≤ maxLevelCard ≤ |grid|`. -/
theorem avgLevel_le_maxLevelCard_le_card_rat {k : ℕ} (m : Fin k → ℕ) :
    ((univ : Finset (ProdGrid m)).card : ℚ) / (height (univ : Finset (ProdGrid m)) : ℚ) ≤
        (maxLevelCard m : ℚ) ∧
      (maxLevelCard m : ℚ) ≤ ((univ : Finset (ProdGrid m)).card : ℚ) := by
  have hHpos : (0 : ℚ) < (height (univ : Finset (ProdGrid m)) : ℚ) :=
    Nat.cast_pos.mpr (height_prodGrid_pos m)
  refine ⟨?_, by exact_mod_cast maxLevelCard_le_card_prodGrid m⟩
  rw [div_le_iff₀ hHpos, mul_comm]
  exact_mod_cast card_prodGrid_le_height_mul_maxLevelCard m

/-! ### (2a) Exact symmetry, unimodality, and middle-level maximality of `prodLevel` -/

/-- `ℤ`-indexed level count of `ProdGrid m`, extended by `0` for negative ranks. -/
def prodLevelZ {k : ℕ} (m : Fin k → ℕ) (z : ℤ) : ℕ :=
  if 0 ≤ z then (prodLevel m z.toNat).card else 0

/-- A `ℤ → ℕ` sequence supported on `[0, S]`, symmetric around `S / 2`, and nondecreasing
towards the center (`x ≤ y` and `x + y ≤ S` implies `g x ≤ g y`). -/
def IsSymUnimodal (S : ℕ) (g : ℤ → ℕ) : Prop :=
  (∀ z : ℤ, z < 0 ∨ (S : ℤ) < z → g z = 0) ∧
    (∀ z : ℤ, g ((S : ℤ) - z) = g z) ∧
    (∀ x y : ℤ, x ≤ y → x + y ≤ (S : ℤ) → g x ≤ g y)

private lemma isSymUnimodal_windowSum {S m₀ : ℕ} {g : ℤ → ℕ} (hg : IsSymUnimodal S g) :
    IsSymUnimodal (S + m₀) (fun z => ∑ a ∈ range (m₀ + 1), g (z - (a : ℤ))) := by
  obtain ⟨hsupp, hsymm, hmono⟩ := hg
  set h : ℤ → ℕ := fun z => ∑ a ∈ range (m₀ + 1), g (z - (a : ℤ))
  have hh_supp : ∀ z : ℤ, z < 0 ∨ ((S + m₀ : ℕ) : ℤ) < z → h z = 0 := by
    intro z hz
    apply Finset.sum_eq_zero
    intro a ha
    have ha_le : a ≤ m₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    apply hsupp
    rcases hz with hlt | hgt
    · left; omega
    · right; push_cast at hgt; omega
  have hh_symm : ∀ z : ℤ, h (((S + m₀ : ℕ) : ℤ) - z) = h z := by
    intro z
    dsimp only [h]
    have hstep : ∀ a ∈ range (m₀ + 1),
        g (((S + m₀ : ℕ) : ℤ) - z - (a : ℤ)) = g (z - ((m₀ - a : ℕ) : ℤ)) := by
      intro a ha
      have ha_le : a ≤ m₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have heq : ((S + m₀ : ℕ) : ℤ) - z - (a : ℤ) = (S : ℤ) - (z - ((m₀ - a : ℕ) : ℤ)) := by
        have hsub : ((m₀ - a : ℕ) : ℤ) = (m₀ : ℤ) - (a : ℤ) := Nat.cast_sub ha_le
        push_cast; linarith
      rw [heq, hsymm]
    rw [Finset.sum_congr rfl hstep]
    simpa [Nat.add_sub_cancel] using
      (Finset.sum_range_reflect (fun b => g (z - (b : ℤ))) (m₀ + 1))
  have hh_step : ∀ c : ℤ, 2 * c + 1 ≤ ((S + m₀ : ℕ) : ℤ) → h c ≤ h (c + 1) := by
    intro c hc
    dsimp only [h]
    have h1 : ∑ a ∈ range (m₀ + 1), g (c + 1 - (a : ℤ)) =
        (∑ a ∈ range m₀, g (c - (a : ℤ))) + g (c + 1) := by
      rw [Finset.sum_range_succ']
      congr 1
      · apply Finset.sum_congr rfl
        intro a _
        congr 1; push_cast; ring
      · simp
    have h0 : ∑ a ∈ range (m₀ + 1), g (c - (a : ℤ)) =
        (∑ a ∈ range m₀, g (c - (a : ℤ))) + g (c - (m₀ : ℤ)) := by
      rw [Finset.sum_range_succ]
    rw [h1, h0]
    have hgle : g (c - (m₀ : ℤ)) ≤ g (c + 1) := by
      apply hmono
      · omega
      · push_cast at hc; omega
    omega
  have hh_mono_left : ∀ x y : ℤ, x ≤ y → 2 * y ≤ ((S + m₀ : ℕ) : ℤ) → h x ≤ h y := by
    intro x y hxy h2y
    obtain ⟨d, hd⟩ : ∃ d : ℕ, y = x + (d : ℤ) := ⟨(y - x).toNat, by omega⟩
    subst hd
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 : h x ≤ h (x + (d : ℤ)) := ih (by omega) (by push_cast at h2y ⊢; omega)
      have h2 : h (x + (d : ℤ)) ≤ h (x + (d : ℤ) + 1) :=
        hh_step (x + (d : ℤ)) (by push_cast at h2y ⊢; omega)
      have heq : x + ((d + 1 : ℕ) : ℤ) = x + (d : ℤ) + 1 := by push_cast; ring
      rw [heq]
      exact h1.trans h2
  refine ⟨hh_supp, hh_symm, fun x y hxy hsum => ?_⟩
  by_cases h2y : 2 * y ≤ ((S + m₀ : ℕ) : ℤ)
  · exact hh_mono_left x y hxy h2y
  · rw [← hh_symm y]
    exact hh_mono_left x (((S + m₀ : ℕ) : ℤ) - y) (by omega) (by omega)

private lemma prodLevel_eq_empty_of_gt {k : ℕ} (m : Fin k → ℕ) {c : ℕ} (hc : ∑ i, m i < c) :
    prodLevel m c = ∅ := by
  ext x
  simp only [prodLevel, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false]
  have := prodRank_le x
  omega

private lemma prodLevelZ_ofNat {k : ℕ} (m : Fin k → ℕ) (c : ℕ) :
    prodLevelZ m (c : ℤ) = (prodLevel m c).card := by
  simp [prodLevelZ]

private lemma prodLevelZ_neg {k : ℕ} (m : Fin k → ℕ) {z : ℤ} (hz : ¬ 0 ≤ z) :
    prodLevelZ m z = 0 := by
  simp [prodLevelZ, hz]

private lemma prodLevelZ_succ {k : ℕ} (m : Fin (k + 1) → ℕ) (z : ℤ) :
    prodLevelZ m z =
      ∑ a ∈ range (m 0 + 1), prodLevelZ (fun i : Fin k => m i.succ) (z - (a : ℤ)) := by
  let m' : Fin k → ℕ := fun i => m i.succ
  by_cases hz : 0 ≤ z
  · set c : ℕ := z.toNat
    have hzc : z = (c : ℤ) := by omega
    rw [hzc, prodLevelZ_ofNat]
    change (prodLevel m c).card =
      ∑ a ∈ range (m 0 + 1), prodLevelZ m' ((c : ℤ) - (a : ℤ))
    have hfib : (prodLevel m c).card =
        ∑ a ∈ range (m 0 + 1), ((prodLevel m c).filter fun x => (x 0 : ℕ) = a).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro x _
      simp only [Finset.coe_range, Set.mem_Iio]
      exact (x 0).isLt
    rw [hfib]
    apply Finset.sum_congr rfl
    intro a ha
    have ha_lt : a < m 0 + 1 := Finset.mem_range.mp ha
    by_cases hac : a ≤ c
    · have hsub : (c : ℤ) - (a : ℤ) = ((c - a : ℕ) : ℤ) := (Nat.cast_sub hac).symm
      rw [hsub, prodLevelZ_ofNat]
      let f : ProdGrid m' → ProdGrid m :=
        Fin.cons (α := fun i : Fin (k + 1) => Fin (m i + 1)) ⟨a, ha_lt⟩
      have hf_inj : Function.Injective f := by
        intro y₁ y₂ heq
        funext i
        have := congrFun heq i.succ
        simpa [f] using this
      have heq_set : (prodLevel m c).filter (fun x => (x 0 : ℕ) = a) =
          (prodLevel m' (c - a)).image f := by
        ext x
        simp only [prodLevel, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨hrank, hx0⟩
          refine ⟨fun i => x i.succ, ?_, ?_⟩
          · unfold prodRank at hrank ⊢
            rw [Fin.sum_univ_succ] at hrank
            dsimp only
            omega
          · funext i
            refine Fin.cases ?_ ?_ i
            · simp [f]; exact Fin.ext hx0.symm
            · intro j; simp [f]
        · rintro ⟨y, hy, rfl⟩
          constructor
          · unfold prodRank at hy ⊢
            rw [Fin.sum_univ_succ]
            simp only [f, Fin.cons_zero, Fin.cons_succ]
            omega
          · simp [f]
      rw [heq_set, Finset.card_image_of_injective _ hf_inj]
    · rw [prodLevelZ_neg m' (by omega)]
      have hempty : (prodLevel m c).filter (fun x => (x 0 : ℕ) = a) = ∅ := by
        ext x
        simp only [prodLevel, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rintro ⟨hrank, hx0⟩
        unfold prodRank at hrank
        rw [Fin.sum_univ_succ] at hrank
        omega
      rw [hempty, Finset.card_empty]
  · rw [prodLevelZ_neg m hz]
    symm
    apply Finset.sum_eq_zero
    intro a _
    rw [prodLevelZ_neg _ (by omega)]

/-- The rank-level sequence of EVERY `ProdGrid m` is symmetric and unimodal on `[0, ∑ i, m i]`. -/
theorem prodLevelZ_isSymUnimodal {k : ℕ} (m : Fin k → ℕ) :
    IsSymUnimodal (∑ i, m i) (prodLevelZ m) := by
  induction k with
  | zero =>
    have hzero_ne : ∀ z : ℤ, z ≠ 0 → prodLevelZ m z = 0 := by
      intro z hz
      by_cases hpos : 0 ≤ z
      · have hzn : z = (z.toNat : ℤ) := by omega
        rw [hzn, prodLevelZ_ofNat]
        have : prodLevel m z.toNat = ∅ := prodLevel_eq_empty_of_gt m (by simp; omega)
        rw [this, Finset.card_empty]
      · exact prodLevelZ_neg m hpos
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero] at hz
      exact hzero_ne z (by omega)
    · intro z
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, zero_sub]
      by_cases hz : z = 0
      · subst hz; simp
      · rw [hzero_ne (-z) (by omega), hzero_ne z hz]
    · intro x y hxy hsum
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero] at hsum
      by_cases hx : x = 0
      · subst hx
        have hy : y = 0 := by omega
        subst hy; exact le_rfl
      · rw [hzero_ne x hx]; exact Nat.zero_le _
  | succ k ih =>
    have hsum : ∑ i : Fin (k + 1), m i = (∑ i : Fin k, m i.succ) + m 0 := by
      rw [Fin.sum_univ_succ, add_comm]
    rw [hsum]
    have hfun : prodLevelZ m =
        fun z => ∑ a ∈ range (m 0 + 1), prodLevelZ (fun i : Fin k => m i.succ) (z - (a : ℤ)) :=
      funext (prodLevelZ_succ m)
    rw [hfun]
    exact isSymUnimodal_windowSum (ih (fun i => m i.succ))

/-- Rank-level symmetry of `ProdGrid m`: `|level(∑ m_i - c)| = |level(c)|`. -/
theorem prodLevel_symm {k : ℕ} (m : Fin k → ℕ) {c : ℕ} (hc : c ≤ ∑ i, m i) :
    (prodLevel m (∑ i, m i - c)).card = (prodLevel m c).card := by
  have h := (prodLevelZ_isSymUnimodal m).2.1 (c : ℤ)
  have hsub : ((∑ i, m i : ℕ) : ℤ) - (c : ℤ) = ((∑ i, m i - c : ℕ) : ℤ) :=
    (Nat.cast_sub hc).symm
  rw [hsub, prodLevelZ_ofNat, prodLevelZ_ofNat] at h
  exact h

/-- Rank-level unimodality of `ProdGrid m`: nondecreasing up to the midpoint and nonincreasing
past it. -/
theorem prodLevel_unimodal {k : ℕ} (m : Fin k → ℕ) :
    (∀ c : ℕ, 2 * c + 1 ≤ ∑ i, m i → (prodLevel m c).card ≤ (prodLevel m (c + 1)).card) ∧
      (∀ c : ℕ, ∑ i, m i ≤ 2 * c + 1 → (prodLevel m (c + 1)).card ≤ (prodLevel m c).card) := by
  set S : ℕ := ∑ i, m i
  obtain ⟨_, hsymm, hmono⟩ := prodLevelZ_isSymUnimodal m
  constructor
  · intro c hc
    have h := hmono (c : ℤ) ((c + 1 : ℕ) : ℤ) (by omega) (by exact_mod_cast (show c + (c + 1) ≤ S by omega))
    rwa [prodLevelZ_ofNat, prodLevelZ_ofNat] at h
  · intro c hc
    have h1 := hmono ((S : ℤ) - ((c + 1 : ℕ) : ℤ)) ((S : ℤ) - (c : ℤ))
      (by omega) (by
        have hSc : (S : ℤ) ≤ 2 * (c : ℤ) + 1 := by exact_mod_cast hc
        have hcp : ((c + 1 : ℕ) : ℤ) = (c : ℤ) + 1 := Nat.cast_succ c
        linarith)
    rw [hsymm, hsymm, prodLevelZ_ofNat, prodLevelZ_ofNat] at h1
    exact h1

/-- **Middle level attains `maxLevelCard`:** for EVERY `ProdGrid m`, the largest rank level is
the middle level `c = (∑ i, m i) / 2`. -/
theorem maxLevelCard_eq_midLevel {k : ℕ} (m : Fin k → ℕ) :
    maxLevelCard m = (prodLevel m ((∑ i, m i) / 2)).card := by
  set S : ℕ := ∑ i, m i
  obtain ⟨_, hsymm, hmono⟩ := prodLevelZ_isSymUnimodal m
  apply le_antisymm
  · unfold maxLevelCard
    apply Finset.sup_le
    intro c _
    by_cases hc : c ≤ S / 2
    · have h := hmono (c : ℤ) ((S / 2 : ℕ) : ℤ) (by exact_mod_cast hc)
        (by exact_mod_cast (show c + S / 2 ≤ S by omega))
      rwa [prodLevelZ_ofNat, prodLevelZ_ofNat] at h
    · have h := hmono ((S : ℤ) - (c : ℤ)) ((S / 2 : ℕ) : ℤ)
        (by
          have : S ≤ c + S / 2 := by omega
          have h1 : (S : ℤ) ≤ (c : ℤ) + (S / 2 : ℕ) := by exact_mod_cast this
          linarith)
        (by
          have : S / 2 ≤ c := by omega
          have h1 : ((S / 2 : ℕ) : ℤ) ≤ (c : ℤ) := by exact_mod_cast this
          linarith)
      rw [hsymm, prodLevelZ_ofNat, prodLevelZ_ofNat] at h
      exact h
  · exact prodLevel_card_le_maxLevelCard m (Nat.div_le_self _ 2)

/-! ### (2b) Exact unconditional upper bound `maxLevelCard ≤ k · |grid| / H` (`C_k = k`) -/

/-- **Unconditional height-width bound (NO chain balance needed):**
for EVERY `ProdGrid m` with `k ≥ 1` chains, `H * maxLevelCard m ≤ H * width ≤ k * |grid|`. -/
theorem height_mul_width_le_k_mul_card {k : ℕ} (hk : 0 < k) (m : Fin k → ℕ) :
    height (univ : Finset (ProdGrid m)) * maxLevelCard m ≤
        height (univ : Finset (ProdGrid m)) * width (univ : Finset (ProdGrid m)) ∧
      height (univ : Finset (ProdGrid m)) * width (univ : Finset (ProdGrid m)) ≤
        k * (univ : Finset (ProdGrid m)).card := by
  refine ⟨Nat.mul_le_mul_left _ (maxLevelCard_le_width m), ?_⟩
  obtain ⟨iMax, _, hiMax⟩ := Finset.exists_max_image univ m ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hH_le : height (univ : Finset (ProdGrid m)) ≤ k * (m iMax + 1) := by
    rw [height_prodGrid]
    have hsum : ∑ j : Fin k, m j ≤ k * m iMax := by
      calc ∑ j : Fin k, m j ≤ ∑ _j : Fin k, m iMax :=
            Finset.sum_le_sum fun j _ => hiMax j (Finset.mem_univ j)
        _ = k * m iMax := by simp
    have hmul : k * (m iMax + 1) = k * m iMax + k := by ring
    omega
  calc height (univ : Finset (ProdGrid m)) * width (univ : Finset (ProdGrid m))
      ≤ (k * (m iMax + 1)) * width (univ : Finset (ProdGrid m)) :=
        Nat.mul_le_mul_right _ hH_le
    _ = k * ((m iMax + 1) * width (univ : Finset (ProdGrid m))) := by ring
    _ ≤ k * (univ : Finset (ProdGrid m)).card :=
        Nat.mul_le_mul_left k (width_prodGrid_mul_le m iMax)

/-- **Exact `ℚ` sandwich (unconditional, explicit `C_k = k`):**
for EVERY `ProdGrid m` with `k ≥ 1` chains (balanced or not!),
`|grid| / H ≤ maxLevelCard m ≤ width ≤ k * (|grid| / H)`. -/
theorem maxLevelCard_avgLevel_sandwich_rat {k : ℕ} (hk : 0 < k) (m : Fin k → ℕ) :
    ((univ : Finset (ProdGrid m)).card : ℚ) / (height (univ : Finset (ProdGrid m)) : ℚ) ≤
        (maxLevelCard m : ℚ) ∧
      (maxLevelCard m : ℚ) ≤ (width (univ : Finset (ProdGrid m)) : ℚ) ∧
      (width (univ : Finset (ProdGrid m)) : ℚ) ≤
        (k : ℚ) * (((univ : Finset (ProdGrid m)).card : ℚ) /
          (height (univ : Finset (ProdGrid m)) : ℚ)) := by
  have hHpos : (0 : ℚ) < (height (univ : Finset (ProdGrid m)) : ℚ) :=
    Nat.cast_pos.mpr (height_prodGrid_pos m)
  refine ⟨(avgLevel_le_maxLevelCard_le_card_rat m).1,
    by exact_mod_cast maxLevelCard_le_width m, ?_⟩
  rw [mul_div_assoc', le_div_iff₀ hHpos, mul_comm]
  exact_mod_cast (height_mul_width_le_k_mul_card hk m).2

/-- **Sharpness at `k = 2`:** on two equal chains of length `L + 1`, `maxLevelCard = L + 1`,
`|grid| = (L + 1)^2`, `H = 2 * L + 1`, so `maxLevelCard / (|grid| / H) = (2 * L + 1) / (L + 1) → 2 = C_2`. -/
theorem two_chains_ratio_sharp (L : ℕ) :
    let m : Fin 2 → ℕ := fun _ => L
    (univ : Finset (ProdGrid m)).card = (L + 1) ^ 2 ∧
      height (univ : Finset (ProdGrid m)) = 2 * L + 1 ∧
      maxLevelCard m = L + 1 ∧
      (maxLevelCard m : ℚ) /
          (((univ : Finset (ProdGrid m)).card : ℚ) / (height (univ : Finset (ProdGrid m)) : ℚ)) =
        (2 * (L : ℚ) + 1) / ((L : ℚ) + 1) := by
  intro m
  have hcard : (univ : Finset (ProdGrid m)).card = (L + 1) ^ 2 := by
    rw [card_prodGrid]; simp [m, sq]
  have hH : height (univ : Finset (ProdGrid m)) = 2 * L + 1 := by
    rw [height_prodGrid]; simp [m]
  have hmid : maxLevelCard m = L + 1 := by
    rw [maxLevelCard_eq_midLevel]
    have hsum : (∑ i : Fin 2, m i) / 2 = L := by simp [m]
    rw [hsum]
    let f : Fin (L + 1) → ProdGrid m := fun a i =>
      if i.1 = 0 then a else ⟨L - a.1, by simp [m]⟩
    have hf_inj : Function.Injective f := by
      intro a b hab
      have := congrFun hab 0
      simpa [f] using this
    have heq : prodLevel m L = (univ : Finset (Fin (L + 1))).image f := by
      ext x
      simp only [prodLevel, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hr
        unfold prodRank at hr
        rw [Fin.sum_univ_two] at hr
        refine ⟨x 0, funext fun i => ?_⟩
        fin_cases i
        · simp [f]
        · apply Fin.ext
          simp only [f, Nat.one_ne_zero, ↓reduceIte]
          change L - (x 0 : ℕ) = (x 1 : ℕ)
          omega
      · rintro ⟨a, rfl⟩
        unfold prodRank
        rw [Fin.sum_univ_two]
        simp only [f, Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero]
        have := a.isLt
        omega
    rw [heq, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  refine ⟨hcard, hH, hmid, ?_⟩
  rw [hcard, hH, hmid]
  push_cast
  have hL1 : ((L : ℚ) + 1) ≠ 0 := by positivity
  field_simp [hL1]

/-! ### (2c) Chain balance and exact height-volume bounds -/

/-- All chain lengths `m i + 1` lie within a constant factor `K` of each other. -/
def ChainBalanced {k : ℕ} (K : ℚ) (m : Fin k → ℕ) : Prop :=
  ∀ i j : Fin k, ((m i + 1 : ℕ) : ℚ) ≤ K * ((m j + 1 : ℕ) : ℚ)

/-- Unconditional height-volume floor: `|ProdGrid m| ≤ H ^ k` (source of `4 ≤ k`). -/
theorem card_prodGrid_le_height_pow {k : ℕ} (m : Fin k → ℕ) :
    (univ : Finset (ProdGrid m)).card ≤ height (univ : Finset (ProdGrid m)) ^ k := by
  rw [card_prodGrid, height_prodGrid]
  calc ∏ i : Fin k, (m i + 1)
      ≤ ∏ _i : Fin k, ((∑ j : Fin k, m j) + 1) := by
        apply Finset.prod_le_prod
        intro i _
        have := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
    _ = ((∑ j : Fin k, m j) + 1) ^ k := by rw [Finset.prod_const, Finset.card_fin]

/-- Under `ChainBalanced K m`, `H ^ k ≤ (k * K) ^ k * |ProdGrid m|` (source of `k ≤ 4`). -/
theorem height_pow_le_balanced_card {k : ℕ} (hk : 0 < k) {K : ℚ} (hK : 1 ≤ K)
    {m : Fin k → ℕ} (hbal : ChainBalanced K m) :
    (height (univ : Finset (ProdGrid m)) : ℚ) ^ k ≤
      ((k : ℚ) * K) ^ k * ((univ : Finset (ProdGrid m)).card : ℚ) := by
  obtain ⟨iMin, _, hiMin⟩ := Finset.exists_min_image univ m ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hH_le : (height (univ : Finset (ProdGrid m)) : ℚ) ≤
      (k : ℚ) * K * ((m iMin + 1 : ℕ) : ℚ) := by
    have h1 : height (univ : Finset (ProdGrid m)) ≤ ∑ j : Fin k, (m j + 1) := by
      rw [height_prodGrid, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
        smul_eq_mul, mul_one]; omega
    calc (height (univ : Finset (ProdGrid m)) : ℚ)
        ≤ ∑ j : Fin k, ((m j + 1 : ℕ) : ℚ) := by exact_mod_cast h1
      _ ≤ ∑ _j : Fin k, (K * ((m iMin + 1 : ℕ) : ℚ)) :=
          Finset.sum_le_sum fun j _ => hbal j iMin
      _ = (k : ℚ) * (K * ((m iMin + 1 : ℕ) : ℚ)) := by simp
      _ = (k : ℚ) * K * ((m iMin + 1 : ℕ) : ℚ) := by ring
  have hmin_pow : ((m iMin + 1 : ℕ) : ℚ) ^ k ≤ ((univ : Finset (ProdGrid m)).card : ℚ) := by
    rw [card_prodGrid, Nat.cast_prod]
    calc ((m iMin + 1 : ℕ) : ℚ) ^ k
        = ∏ _j : Fin k, ((m iMin + 1 : ℕ) : ℚ) := by rw [Finset.prod_const, Finset.card_fin]
      _ ≤ ∏ j : Fin k, ((m j + 1 : ℕ) : ℚ) := by
          gcongr with j _
          exact hiMin j (Finset.mem_univ j)
  have hKpos : (0 : ℚ) ≤ (k : ℚ) * K := by positivity
  calc (height (univ : Finset (ProdGrid m)) : ℚ) ^ k
      ≤ ((k : ℚ) * K * ((m iMin + 1 : ℕ) : ℚ)) ^ k :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hH_le k
    _ = ((k : ℚ) * K) ^ k * ((m iMin + 1 : ℕ) : ℚ) ^ k := mul_pow _ _ k
    _ ≤ ((k : ℚ) * K) ^ k * ((univ : Finset (ProdGrid m)).card : ℚ) := by gcongr

/-! ### (3) Removing the layer identification from `order_route_four_le_k` -/

/-- **Order route from per-step count `|grid| / H` (NO layer identification, NO balance needed):**
if `|ProdGrid (m n)| ≍ n^3` and the average per-step registration count
`|ProdGrid (m n)| / height (ProdGrid (m n)) ≍ n^(9/4)`, then:
1. `maxLevelCard (m n) ≍ n^(9/4)` is DERIVED (within factor `k`),
2. `log (|grid| / H) / log |grid| → 3/4` and `log maxLevelCard / log |grid| → 3/4`,
3. **`4 ≤ k`** unconditionally (no chain balance required). -/
theorem order_route_four_le_k_perStep {k : ℕ} (hk : 0 < k) {cW CW cV CV : ℝ}
    (hcW : 0 < cW) (hCW : 0 < CW) (hcV : 0 < cV) (hCV : 0 < CV)
    (m : ℕ → Fin k → ℕ)
    (hW : ∀ᶠ n : ℕ in atTop,
      cW * (n : ℝ) ^ (3 : ℝ) ≤ ((univ : Finset (ProdGrid (m n))).card : ℝ) ∧
      ((univ : Finset (ProdGrid (m n))).card : ℝ) ≤ CW * (n : ℝ) ^ (3 : ℝ))
    (hPerStep : ∀ᶠ n : ℕ in atTop,
      cV * (n : ℝ) ^ ((9 : ℝ) / 4) ≤
        ((univ : Finset (ProdGrid (m n))).card : ℝ) /
          (height (univ : Finset (ProdGrid (m n))) : ℝ) ∧
      ((univ : Finset (ProdGrid (m n))).card : ℝ) /
          (height (univ : Finset (ProdGrid (m n))) : ℝ) ≤
        CV * (n : ℝ) ^ ((9 : ℝ) / 4)) :
    (∀ᶠ n : ℕ in atTop,
      cV * (n : ℝ) ^ ((9 : ℝ) / 4) ≤ (maxLevelCard (m n) : ℝ) ∧
      (maxLevelCard (m n) : ℝ) ≤ ((k : ℝ) * CV) * (n : ℝ) ^ ((9 : ℝ) / 4)) ∧
    Tendsto (fun n : ℕ =>
      Real.log (((univ : Finset (ProdGrid (m n))).card : ℝ) /
          (height (univ : Finset (ProdGrid (m n))) : ℝ)) /
        Real.log ((univ : Finset (ProdGrid (m n))).card : ℝ)) atTop (𝓝 ((3 : ℝ) / 4)) ∧
    Tendsto (fun n : ℕ =>
      Real.log (maxLevelCard (m n) : ℝ) /
        Real.log ((univ : Finset (ProdGrid (m n))).card : ℝ)) atTop (𝓝 ((3 : ℝ) / 4)) ∧
    4 ≤ k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hL : ∀ᶠ n : ℕ in atTop,
      cV * (n : ℝ) ^ ((9 : ℝ) / 4) ≤ (maxLevelCard (m n) : ℝ) ∧
      (maxLevelCard (m n) : ℝ) ≤ ((k : ℝ) * CV) * (n : ℝ) ^ ((9 : ℝ) / 4) := by
    filter_upwards [hPerStep] with n hn
    have hsQ := maxLevelCard_avgLevel_sandwich_rat hk (m n)
    have hlo : ((univ : Finset (ProdGrid (m n))).card : ℝ) /
        (height (univ : Finset (ProdGrid (m n))) : ℝ) ≤ (maxLevelCard (m n) : ℝ) := by
      simpa using (Rat.cast_le (K := ℝ)).mpr hsQ.1
    have hhi : (maxLevelCard (m n) : ℝ) ≤
        (k : ℝ) * (((univ : Finset (ProdGrid (m n))).card : ℝ) /
          (height (univ : Finset (ProdGrid (m n))) : ℝ)) := by
      simpa using (Rat.cast_le (K := ℝ)).mpr (hsQ.2.1.trans hsQ.2.2)
    refine ⟨hn.1.trans hlo, ?_⟩
    calc (maxLevelCard (m n) : ℝ)
        ≤ (k : ℝ) * (((univ : Finset (ProdGrid (m n))).card : ℝ) /
            (height (univ : Finset (ProdGrid (m n))) : ℝ)) := hhi
      _ ≤ (k : ℝ) * (CV * (n : ℝ) ^ ((9 : ℝ) / 4)) := by gcongr; exact hn.2
      _ = ((k : ℝ) * CV) * (n : ℝ) ^ ((9 : ℝ) / 4) := by ring
  have hOrd := order_route_four_le_k hk hcW hCW hcV (mul_pos hkR hCV) m hW hL
  have hlogW := tendsto_log_div_log_of_theta hcW hCW hW
  have hlogPS := tendsto_log_div_log_of_theta hcV hCV hPerStep
  have hratioPS : Tendsto (fun n : ℕ =>
      Real.log (((univ : Finset (ProdGrid (m n))).card : ℝ) /
          (height (univ : Finset (ProdGrid (m n))) : ℝ)) /
        Real.log ((univ : Finset (ProdGrid (m n))).card : ℝ)) atTop (𝓝 ((3 : ℝ) / 4)) := by
    have hdiv := hlogPS.div hlogW (by norm_num : (3 : ℝ) ≠ 0)
    have heq : (9 : ℝ) / 4 / 3 = 3 / 4 := by norm_num
    rw [heq] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hlogn : Real.log (n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    simp only [Pi.div_apply]
    field_simp [hlogn]
  exact ⟨hL, hratioPS, hOrd.1, hOrd.2⟩

/-- Equivalent `T = H` form: given `|ProdGrid (m n)| ≍ n^3` and `height (ProdGrid (m n)) ≍ n^(3/4)`,
the per-step count `|grid| / H ≍ n^(9/4)`, `maxLevelCard ≍ n^(9/4)`, and **`4 ≤ k`**
unconditionally (no balance needed). -/
theorem order_route_four_le_k_of_height {k : ℕ} (hk : 0 < k) {cW CW cT CT : ℝ}
    (hcW : 0 < cW) (hCW : 0 < CW) (hcT : 0 < cT) (hCT : 0 < CT)
    (m : ℕ → Fin k → ℕ)
    (hW : ∀ᶠ n : ℕ in atTop,
      cW * (n : ℝ) ^ (3 : ℝ) ≤ ((univ : Finset (ProdGrid (m n))).card : ℝ) ∧
      ((univ : Finset (ProdGrid (m n))).card : ℝ) ≤ CW * (n : ℝ) ^ (3 : ℝ))
    (hH : ∀ᶠ n : ℕ in atTop,
      cT * (n : ℝ) ^ ((3 : ℝ) / 4) ≤ (height (univ : Finset (ProdGrid (m n))) : ℝ) ∧
      (height (univ : Finset (ProdGrid (m n))) : ℝ) ≤ CT * (n : ℝ) ^ ((3 : ℝ) / 4)) :
    (∀ᶠ n : ℕ in atTop,
      (cW / CT) * (n : ℝ) ^ ((9 : ℝ) / 4) ≤
        ((univ : Finset (ProdGrid (m n))).card : ℝ) /
          (height (univ : Finset (ProdGrid (m n))) : ℝ) ∧
      ((univ : Finset (ProdGrid (m n))).card : ℝ) /
          (height (univ : Finset (ProdGrid (m n))) : ℝ) ≤
        (CW / cT) * (n : ℝ) ^ ((9 : ℝ) / 4)) ∧
    4 ≤ k := by
  have hPS : ∀ᶠ n : ℕ in atTop,
      (cW / CT) * (n : ℝ) ^ ((9 : ℝ) / 4) ≤
        ((univ : Finset (ProdGrid (m n))).card : ℝ) /
          (height (univ : Finset (ProdGrid (m n))) : ℝ) ∧
      ((univ : Finset (ProdGrid (m n))).card : ℝ) /
          (height (univ : Finset (ProdGrid (m n))) : ℝ) ≤
        (CW / cT) * (n : ℝ) ^ ((9 : ℝ) / 4) := by
    filter_upwards [eventually_ge_atTop 1, hW, hH] with n hn hWn hHn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hHpos : (0 : ℝ) < (height (univ : Finset (ProdGrid (m n))) : ℝ) :=
      Nat.cast_pos.mpr (height_prodGrid_pos (m n))
    have hpow : (n : ℝ) ^ ((9 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4) = (n : ℝ) ^ (3 : ℝ) := by
      rw [← Real.rpow_add hn0]; norm_num
    constructor
    · rw [le_div_iff₀ hHpos]
      calc (cW / CT) * (n : ℝ) ^ ((9 : ℝ) / 4) * (height (univ : Finset (ProdGrid (m n))) : ℝ)
          ≤ (cW / CT) * (n : ℝ) ^ ((9 : ℝ) / 4) * (CT * (n : ℝ) ^ ((3 : ℝ) / 4)) := by
            gcongr; exact hHn.2
        _ = cW * ((n : ℝ) ^ ((9 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4)) := by field_simp [hCT.ne']
        _ = cW * (n : ℝ) ^ (3 : ℝ) := by rw [hpow]
        _ ≤ ((univ : Finset (ProdGrid (m n))).card : ℝ) := hWn.1
    · rw [div_le_iff₀ hHpos]
      calc ((univ : Finset (ProdGrid (m n))).card : ℝ)
          ≤ CW * (n : ℝ) ^ (3 : ℝ) := hWn.2
        _ = CW * ((n : ℝ) ^ ((9 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4)) := by rw [hpow]
        _ = (CW / cT) * (n : ℝ) ^ ((9 : ℝ) / 4) * (cT * (n : ℝ) ^ ((3 : ℝ) / 4)) := by
            field_simp [hcT.ne']
        _ ≤ (CW / cT) * (n : ℝ) ^ ((9 : ℝ) / 4) * (height (univ : Finset (ProdGrid (m n))) : ℝ) := by
            gcongr; exact hHn.1
  exact ⟨hPS, (order_route_four_le_k_perStep hk hcW hCW (div_pos hcW hCT) (div_pos hCW hcT) m hW hPS).2.2.2⟩

/-! ### Balance test on `sevenLengths` (`k = 7` refutes `k = 4` without balance) -/

/-- Exact `ℚ` per-step counts on `sevenLengths m` (`k = 7`, `m ≥ 4`):
`|grid| = (m + 1)^8`, `H ∈ [(m + 1)^2, 2 (m + 1)^2]`, `|grid| / H ∈ [(1/2)(m + 1)^6, (m + 1)^6]`,
and `maxLevelCard = (m + 1)^6`. -/
theorem sevenLengths_perStep_exact (m : ℕ) (hm : 4 ≤ m) :
    ((univ : Finset (ProdGrid (sevenLengths m))).card : ℚ) = ((m + 1 : ℕ) : ℚ) ^ 8 ∧
      ((m + 1 : ℕ) : ℚ) ^ 2 ≤ (height (univ : Finset (ProdGrid (sevenLengths m))) : ℚ) ∧
      (height (univ : Finset (ProdGrid (sevenLengths m))) : ℚ) ≤ 2 * ((m + 1 : ℕ) : ℚ) ^ 2 ∧
      (1 / 2 : ℚ) * ((m + 1 : ℕ) : ℚ) ^ 6 ≤
        ((univ : Finset (ProdGrid (sevenLengths m))).card : ℚ) /
          (height (univ : Finset (ProdGrid (sevenLengths m))) : ℚ) ∧
      ((univ : Finset (ProdGrid (sevenLengths m))).card : ℚ) /
          (height (univ : Finset (ProdGrid (sevenLengths m))) : ℚ) ≤
        ((m + 1 : ℕ) : ℚ) ^ 6 ∧
      (maxLevelCard (sevenLengths m) : ℚ) = ((m + 1 : ℕ) : ℚ) ^ 6 := by
  obtain ⟨hcard, hL, _, hH⟩ := seven_chains_maxLevel_counterexample m hm
  have hH_lo : (m + 1) ^ 2 ≤ height (univ : Finset (ProdGrid (sevenLengths m))) := by omega
  have hH_hi : height (univ : Finset (ProdGrid (sevenLengths m))) ≤ 2 * (m + 1) ^ 2 := by
    rw [hH]; nlinarith
  have hHpos : (0 : ℚ) < (height (univ : Finset (ProdGrid (sevenLengths m))) : ℚ) :=
    Nat.cast_pos.mpr (height_prodGrid_pos _)
  have hcardQ : ((univ : Finset (ProdGrid (sevenLengths m))).card : ℚ) = ((m + 1 : ℕ) : ℚ) ^ 8 := by
    exact_mod_cast hcard
  have hHloQ : ((m + 1 : ℕ) : ℚ) ^ 2 ≤ (height (univ : Finset (ProdGrid (sevenLengths m))) : ℚ) := by
    exact_mod_cast hH_lo
  have hHhiQ : (height (univ : Finset (ProdGrid (sevenLengths m))) : ℚ) ≤ 2 * ((m + 1 : ℕ) : ℚ) ^ 2 := by
    exact_mod_cast hH_hi
  refine ⟨hcardQ, hHloQ, hHhiQ, ?_, ?_, by exact_mod_cast hL⟩
  · rw [le_div_iff₀ hHpos, hcardQ]
    calc (1 / 2 : ℚ) * ((m + 1 : ℕ) : ℚ) ^ 6 * (height (univ : Finset (ProdGrid (sevenLengths m))) : ℚ)
        ≤ (1 / 2 : ℚ) * ((m + 1 : ℕ) : ℚ) ^ 6 * (2 * ((m + 1 : ℕ) : ℚ) ^ 2) := by gcongr
      _ = ((m + 1 : ℕ) : ℚ) ^ 8 := by ring
  · rw [div_le_iff₀ hHpos, hcardQ]
    calc ((m + 1 : ℕ) : ℚ) ^ 8
        = ((m + 1 : ℕ) : ℚ) ^ 6 * ((m + 1 : ℕ) : ℚ) ^ 2 := by ring
      _ ≤ ((m + 1 : ℕ) : ℚ) ^ 6 * (height (univ : Finset (ProdGrid (sevenLengths m))) : ℚ) := by gcongr

/-- Explicit asymptotic `k = 7` family (`sevenFamily n = sevenLengths ⌊n^(3/8)⌋`) satisfying
`|grid| ≍ n^3`, `H ≍ n^(3/4)`, `|grid| / H ≍ n^(9/4)`, and `maxLevelCard ≍ n^(9/4)`,
refuting `k = 4` from `(W ≍ n^3, W / H ≍ n^(9/4))` without chain balance. -/
def sevenFamily (n : ℕ) : Fin 7 → ℕ :=
  sevenLengths (Nat.floor ((n : ℝ) ^ ((3 : ℝ) / 8)))

theorem sevenLengths_perStep_asymptotic_counterexample :
    (∀ᶠ n : ℕ in atTop,
      (1 : ℝ) * (n : ℝ) ^ (3 : ℝ) ≤ ((univ : Finset (ProdGrid (sevenFamily n))).card : ℝ) ∧
      ((univ : Finset (ProdGrid (sevenFamily n))).card : ℝ) ≤ (256 : ℝ) * (n : ℝ) ^ (3 : ℝ)) ∧
    (∀ᶠ n : ℕ in atTop,
      (1 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4) ≤ (height (univ : Finset (ProdGrid (sevenFamily n))) : ℝ) ∧
      (height (univ : Finset (ProdGrid (sevenFamily n))) : ℝ) ≤ (8 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4)) ∧
    (∀ᶠ n : ℕ in atTop,
      ((1 : ℝ) / 2) * (n : ℝ) ^ ((9 : ℝ) / 4) ≤
        ((univ : Finset (ProdGrid (sevenFamily n))).card : ℝ) /
          (height (univ : Finset (ProdGrid (sevenFamily n))) : ℝ) ∧
      ((univ : Finset (ProdGrid (sevenFamily n))).card : ℝ) /
          (height (univ : Finset (ProdGrid (sevenFamily n))) : ℝ) ≤
        (64 : ℝ) * (n : ℝ) ^ ((9 : ℝ) / 4)) ∧
    (∀ᶠ n : ℕ in atTop,
      (1 : ℝ) * (n : ℝ) ^ ((9 : ℝ) / 4) ≤ (maxLevelCard (sevenFamily n) : ℝ) ∧
      (maxLevelCard (sevenFamily n) : ℝ) ≤ (64 : ℝ) * (n : ℝ) ^ ((9 : ℝ) / 4)) := by
  have hbase : ∀ n : ℕ, 65536 ≤ n →
      let x : ℝ := (n : ℝ) ^ ((3 : ℝ) / 8)
      let m : ℕ := Nat.floor x
      4 ≤ m ∧ x ≤ ((m + 1 : ℕ) : ℝ) ∧ ((m + 1 : ℕ) : ℝ) ≤ 2 * x ∧
        x ^ 8 = (n : ℝ) ^ (3 : ℝ) ∧ x ^ 2 = (n : ℝ) ^ ((3 : ℝ) / 4) ∧
        x ^ 6 = (n : ℝ) ^ ((9 : ℝ) / 4) := by
    intro n hn x m
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hx4 : (4 : ℝ) ≤ x := by
      have h65 : (4 : ℝ) ^ (8 : ℝ) ≤ (n : ℝ) := by
        have : (65536 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have h48 : (4 : ℝ) ^ (8 : ℝ) = 65536 := by norm_num
        linarith
      calc (4 : ℝ) = (4 : ℝ) ^ ((1 : ℝ)) := (Real.rpow_one 4).symm
        _ ≤ (4 : ℝ) ^ ((3 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = ((4 : ℝ) ^ (8 : ℝ)) ^ ((3 : ℝ) / 8) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (n : ℝ) ^ ((3 : ℝ) / 8) :=
            Real.rpow_le_rpow (by positivity) h65 (by norm_num)
    have hm4 : 4 ≤ m := Nat.le_floor hx4
    have hlo : x ≤ ((m + 1 : ℕ) : ℝ) := by
      push_cast; exact (Nat.lt_floor_add_one x).le
    have hhi : ((m + 1 : ℕ) : ℝ) ≤ 2 * x := by
      have hfl : (m : ℝ) ≤ x := Nat.floor_le (by positivity)
      push_cast; linarith
    have hp8 : x ^ 8 = (n : ℝ) ^ (3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_nn]; norm_num
    have hp2 : x ^ 2 = (n : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_nn]; norm_num
    have hp6 : x ^ 6 = (n : ℝ) ^ ((9 : ℝ) / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_nn]; norm_num
    exact ⟨hm4, hlo, hhi, hp8, hp2, hp6⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 65536] with n hn
    obtain ⟨hm4, hlo, hhi, hp8, _, _⟩ := hbase n hn
    obtain ⟨hcardQ, _, _, _, _, _⟩ := sevenLengths_perStep_exact _ hm4
    have hcardR : ((univ : Finset (ProdGrid (sevenFamily n))).card : ℝ) =
        ((Nat.floor ((n : ℝ) ^ ((3 : ℝ) / 8)) + 1 : ℕ) : ℝ) ^ 8 := by exact_mod_cast hcardQ
    rw [hcardR, one_mul, ← hp8]
    refine ⟨pow_le_pow_left₀ (by positivity) hlo 8, ?_⟩
    calc ((Nat.floor ((n : ℝ) ^ ((3 : ℝ) / 8)) + 1 : ℕ) : ℝ) ^ 8
        ≤ (2 * (n : ℝ) ^ ((3 : ℝ) / 8)) ^ 8 := pow_le_pow_left₀ (by positivity) hhi 8
      _ = 256 * ((n : ℝ) ^ ((3 : ℝ) / 8)) ^ 8 := by ring
  · filter_upwards [eventually_ge_atTop 65536] with n hn
    obtain ⟨hm4, hlo, hhi, _, hp2, _⟩ := hbase n hn
    obtain ⟨_, hHloQ, hHhiQ, _, _, _⟩ := sevenLengths_perStep_exact _ hm4
    have hHloR : ((Nat.floor ((n : ℝ) ^ ((3 : ℝ) / 8)) + 1 : ℕ) : ℝ) ^ 2 ≤
        (height (univ : Finset (ProdGrid (sevenFamily n))) : ℝ) := by exact_mod_cast hHloQ
    have hHhiR : (height (univ : Finset (ProdGrid (sevenFamily n))) : ℝ) ≤
        2 * ((Nat.floor ((n : ℝ) ^ ((3 : ℝ) / 8)) + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hHhiQ
    rw [one_mul, ← hp2]
    refine ⟨(pow_le_pow_left₀ (by positivity) hlo 2).trans hHloR, hHhiR.trans ?_⟩
    calc 2 * ((Nat.floor ((n : ℝ) ^ ((3 : ℝ) / 8)) + 1 : ℕ) : ℝ) ^ 2
        ≤ 2 * (2 * (n : ℝ) ^ ((3 : ℝ) / 8)) ^ 2 := by
          gcongr
      _ = 8 * ((n : ℝ) ^ ((3 : ℝ) / 8)) ^ 2 := by ring
  · filter_upwards [eventually_ge_atTop 65536] with n hn
    obtain ⟨hm4, hlo, hhi, _, _, hp6⟩ := hbase n hn
    obtain ⟨_, _, _, hPSloQ, hPShiQ, _⟩ := sevenLengths_perStep_exact _ hm4
    have hPSloR : ((1 : ℝ) / 2) * ((Nat.floor ((n : ℝ) ^ ((3 : ℝ) / 8)) + 1 : ℕ) : ℝ) ^ 6 ≤
        ((univ : Finset (ProdGrid (sevenFamily n))).card : ℝ) /
          (height (univ : Finset (ProdGrid (sevenFamily n))) : ℝ) := by
      have h := (Rat.cast_le (K := ℝ)).mpr hPSloQ
      push_cast at h ⊢
      exact h
    have hPShiR : ((univ : Finset (ProdGrid (sevenFamily n))).card : ℝ) /
          (height (univ : Finset (ProdGrid (sevenFamily n))) : ℝ) ≤
        ((Nat.floor ((n : ℝ) ^ ((3 : ℝ) / 8)) + 1 : ℕ) : ℝ) ^ 6 := by
      have h := (Rat.cast_le (K := ℝ)).mpr hPShiQ
      push_cast at h ⊢
      exact h
    rw [← hp6]
    refine ⟨?_, hPShiR.trans ?_⟩
    · calc ((1 : ℝ) / 2) * ((n : ℝ) ^ ((3 : ℝ) / 8)) ^ 6
          ≤ ((1 : ℝ) / 2) * ((Nat.floor ((n : ℝ) ^ ((3 : ℝ) / 8)) + 1 : ℕ) : ℝ) ^ 6 := by
            gcongr
        _ ≤ _ := hPSloR
    · calc ((Nat.floor ((n : ℝ) ^ ((3 : ℝ) / 8)) + 1 : ℕ) : ℝ) ^ 6
          ≤ (2 * (n : ℝ) ^ ((3 : ℝ) / 8)) ^ 6 := pow_le_pow_left₀ (by positivity) hhi 6
        _ = 64 * ((n : ℝ) ^ ((3 : ℝ) / 8)) ^ 6 := by ring
  · filter_upwards [eventually_ge_atTop 65536] with n hn
    obtain ⟨hm4, hlo, hhi, _, _, hp6⟩ := hbase n hn
    obtain ⟨_, _, _, _, _, hLQ⟩ := sevenLengths_perStep_exact _ hm4
    have hLR : (maxLevelCard (sevenFamily n) : ℝ) =
        ((Nat.floor ((n : ℝ) ^ ((3 : ℝ) / 8)) + 1 : ℕ) : ℝ) ^ 6 := by exact_mod_cast hLQ
    rw [hLR, one_mul, ← hp6]
    refine ⟨pow_le_pow_left₀ (by positivity) hlo 6, ?_⟩
    calc ((Nat.floor ((n : ℝ) ^ ((3 : ℝ) / 8)) + 1 : ℕ) : ℝ) ^ 6
        ≤ (2 * (n : ℝ) ^ ((3 : ℝ) / 8)) ^ 6 := pow_le_pow_left₀ (by positivity) hhi 6
      _ = 64 * ((n : ℝ) ^ ((3 : ℝ) / 8)) ^ 6 := by ring

/-! ### Balanced & fat agreement from per-step count `|grid| / H` (NO layer identification) -/

/-- **Two-route agreement on a `UniformlyFat` `gridBox` family WITHOUT the layer identification:**
takes only `|gridBox (m n)| ≍ n^3` and the average per-step rate `|gridBox (m n)| / H ≍ n^(9/4)`
(with `H = height (ProdGrid (m n))`). Derives `maxLevelCard ≍ n^(9/4)`,
`crossCount (shiftPerm 0) ≍ n^(9/4)`, Route 1 `d = 3`, Route 2 `k = d + 1 = 4`, and equal
chain exponents `1 / 4`. -/
theorem two_routes_agree_on_fat_gridBox_perStep {d : ℕ} {β cW CW cV CV : ℝ}
    (hcW : 0 < cW) (hCW : 0 < CW) (hcV : 0 < cV) (hCV : 0 < CV)
    {m : ℕ → Fin (d + 1) → ℕ} {x : ℕ → Fin (d + 1) → ℤ} {r : ℕ → ℕ}
    (hfat : UniformlyFat β (fun n => gridBox (m n)) x r)
    (hW : ∀ᶠ n : ℕ in atTop, cW * (n : ℝ) ^ (3 : ℝ) ≤ ((gridBox (m n)).card : ℝ) ∧
      ((gridBox (m n)).card : ℝ) ≤ CW * (n : ℝ) ^ (3 : ℝ))
    (hPerStep : ∀ᶠ n : ℕ in atTop,
      cV * (n : ℝ) ^ ((9 : ℝ) / 4) ≤
        ((gridBox (m n)).card : ℝ) / (height (univ : Finset (ProdGrid (m n))) : ℝ) ∧
      ((gridBox (m n)).card : ℝ) / (height (univ : Finset (ProdGrid (m n))) : ℝ) ≤
        CV * (n : ℝ) ^ ((9 : ℝ) / 4)) :
    let K := ((d + 1 : ℕ) : ℝ) * β
    (∀ᶠ n : ℕ in atTop,
      cV * (n : ℝ) ^ ((9 : ℝ) / 4) ≤ (maxLevelCard (m n) : ℝ) ∧
      (maxLevelCard (m n) : ℝ) ≤ (((d + 1 : ℕ) : ℝ) * CV) * (n : ℝ) ^ ((9 : ℝ) / 4)) ∧
    (∀ᶠ n : ℕ in atTop,
      cV * (n : ℝ) ^ ((9 : ℝ) / 4) ≤ (crossCount (shiftPerm 0) (gridBox (m n)) : ℝ) ∧
      (crossCount (shiftPerm 0) (gridBox (m n)) : ℝ) ≤
        (K * (((d + 1 : ℕ) : ℝ) * CV)) * (n : ℝ) ^ ((9 : ℝ) / 4)) ∧
    d = 3 ∧
    (d + 1 = 4 ∧
      ∀ i : Fin (d + 1), Tendsto (fun n => Real.log ((m n i : ℝ) + 1) /
        Real.log ((univ : Finset (ProdGrid (m n))).card : ℝ)) atTop (𝓝 (1 / (4 : ℝ)))) := by
  intro K
  have hWgrid : ∀ᶠ n : ℕ in atTop,
      cW * (n : ℝ) ^ (3 : ℝ) ≤ ((univ : Finset (ProdGrid (m n))).card : ℝ) ∧
      ((univ : Finset (ProdGrid (m n))).card : ℝ) ≤ CW * (n : ℝ) ^ (3 : ℝ) := by
    filter_upwards [hW] with n hn
    rwa [card_gridBox, ← card_prodGrid] at hn
  have hPSgrid : ∀ᶠ n : ℕ in atTop,
      cV * (n : ℝ) ^ ((9 : ℝ) / 4) ≤
        ((univ : Finset (ProdGrid (m n))).card : ℝ) /
          (height (univ : Finset (ProdGrid (m n))) : ℝ) ∧
      ((univ : Finset (ProdGrid (m n))).card : ℝ) /
          (height (univ : Finset (ProdGrid (m n))) : ℝ) ≤
        CV * (n : ℝ) ^ ((9 : ℝ) / 4) := by
    filter_upwards [hPerStep] with n hn
    rwa [card_gridBox, ← card_prodGrid] at hn
  have hL := (order_route_four_le_k_perStep (Nat.succ_pos d) hcW hCW hcV hCV m hWgrid hPSgrid).1
  have hCV' : 0 < ((d + 1 : ℕ) : ℝ) * CV := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos d)) hCV
  have hAgree := two_routes_agree_on_fat_gridBox hcW hCW hcV hCV' hfat hW hL
  exact ⟨hL, hAgree.1, hAgree.2.1, hAgree.2.2⟩

/-- **Balanced-chain order theorem from per-step count `|grid| / H` (pure order statement):**
given `k ≥ 1`, eventually `ChainBalanced K (m n)` (`1 ≤ K`), `|ProdGrid (m n)| ≍ n^3`, and
`|ProdGrid (m n)| / height (ProdGrid (m n)) ≍ n^(9/4)`, proves **`k = 4`**,
`maxLevelCard (m n) ≍ n^(9/4)`, and `∀ i : Fin k, log (m n i + 1) / log |grid| → 1 / 4`. -/
theorem balanced_order_route_perStep_eq_four {k : ℕ} (hk : 0 < k) {K : ℚ} (hK : 1 ≤ K)
    {cW CW cV CV : ℝ} (hcW : 0 < cW) (hCW : 0 < CW) (hcV : 0 < cV) (hCV : 0 < CV)
    (m : ℕ → Fin k → ℕ)
    (hbal : ∀ᶠ n : ℕ in atTop, ChainBalanced K (m n))
    (hW : ∀ᶠ n : ℕ in atTop,
      cW * (n : ℝ) ^ (3 : ℝ) ≤ ((univ : Finset (ProdGrid (m n))).card : ℝ) ∧
      ((univ : Finset (ProdGrid (m n))).card : ℝ) ≤ CW * (n : ℝ) ^ (3 : ℝ))
    (hPerStep : ∀ᶠ n : ℕ in atTop,
      cV * (n : ℝ) ^ ((9 : ℝ) / 4) ≤
        ((univ : Finset (ProdGrid (m n))).card : ℝ) /
          (height (univ : Finset (ProdGrid (m n))) : ℝ) ∧
      ((univ : Finset (ProdGrid (m n))).card : ℝ) /
          (height (univ : Finset (ProdGrid (m n))) : ℝ) ≤
        CV * (n : ℝ) ^ ((9 : ℝ) / 4)) :
    k = 4 ∧
      (∀ᶠ n : ℕ in atTop,
        cV * (n : ℝ) ^ ((9 : ℝ) / 4) ≤ (maxLevelCard (m n) : ℝ) ∧
        (maxLevelCard (m n) : ℝ) ≤ ((k : ℝ) * CV) * (n : ℝ) ^ ((9 : ℝ) / 4)) ∧
      (∀ i : Fin k, Tendsto (fun n => Real.log ((m n i : ℝ) + 1) /
        Real.log ((univ : Finset (ProdGrid (m n))).card : ℝ)) atTop (𝓝 (1 / (4 : ℝ)))) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  let r : ℕ → ℕ := fun n =>
    ((Finset.univ : Finset (Fin (d + 1))).inf' ⟨⟨0, Nat.succ_pos d⟩, Finset.mem_univ _⟩ (m n)) / 2
  let x : ℕ → Fin (d + 1) → ℤ := fun n _ => (r n : ℤ)
  have hfat : UniformlyFat (((2 * K) ^ (d + 1) : ℚ) : ℝ) (fun n => gridBox (m n)) x r := by
    filter_upwards [hbal] with n hbn
    exact gridBox_balanced_isFat (Nat.succ_pos d) hK (m n) hbn
  have hWbox : ∀ᶠ n : ℕ in atTop,
      cW * (n : ℝ) ^ (3 : ℝ) ≤ ((gridBox (m n)).card : ℝ) ∧
      ((gridBox (m n)).card : ℝ) ≤ CW * (n : ℝ) ^ (3 : ℝ) := by
    filter_upwards [hW] with n hn
    rwa [card_prodGrid, ← card_gridBox] at hn
  have hPSbox : ∀ᶠ n : ℕ in atTop,
      cV * (n : ℝ) ^ ((9 : ℝ) / 4) ≤
        ((gridBox (m n)).card : ℝ) / (height (univ : Finset (ProdGrid (m n))) : ℝ) ∧
      ((gridBox (m n)).card : ℝ) / (height (univ : Finset (ProdGrid (m n))) : ℝ) ≤
        CV * (n : ℝ) ^ ((9 : ℝ) / 4) := by
    filter_upwards [hPerStep] with n hn
    rwa [card_prodGrid, ← card_gridBox] at hn
  have hAgree := two_routes_agree_on_fat_gridBox_perStep hcW hCW hcV hCV hfat hWbox hPSbox
  exact ⟨hAgree.2.2.2.1, hAgree.1, hAgree.2.2.2.2⟩

end LayerRemoval

end

end Unification.RecordDimension.Bridge

#print axioms Unification.RecordDimension.Bridge.gridEmbed_le_iff
#print axioms Unification.RecordDimension.Bridge.commutingSteps_oneStep_unitStep
#print axioms Unification.RecordDimension.Bridge.crossingStepSys_oneStep_unitStep
#print axioms Unification.RecordDimension.Bridge.no_single_map_matches_all_unitSteps
#print axioms Unification.RecordDimension.Bridge.no_inj_level_zero_to_one
#print axioms Unification.RecordDimension.Bridge.prodGrid_not_mirsky_saturated
#print axioms Unification.RecordDimension.Bridge.shiftPerm_local
#print axioms Unification.RecordDimension.Bridge.shiftPerm_evacuatesForever
#print axioms Unification.RecordDimension.Bridge.shiftPerm_crossCount
#print axioms Unification.RecordDimension.Bridge.shiftPerm_exact_thrift
#print axioms Unification.RecordDimension.Bridge.gridBox_equal_satisfiesPacking
#print axioms Unification.RecordDimension.Bridge.gridBox_isFat_chain_bounds
#print axioms Unification.RecordDimension.Bridge.gridBox_balanced_isFat
#print axioms Unification.RecordDimension.Bridge.gridBox_shift_nine_fourths_dim_eq_three
#print axioms Unification.RecordDimension.Bridge.localRel_evacuate_ball_time_ge
#print axioms Unification.RecordDimension.Bridge.radial_nonbijective_sharp
#print axioms Unification.RecordDimension.Bridge.mono_localRel_evacuate_ball_time_ge
#print axioms Unification.RecordDimension.Bridge.unitStep_noInBoxPath_ball_time_ge
#print axioms Unification.RecordDimension.Bridge.unitStep_evacuates_gridBox
#print axioms Unification.RecordDimension.Bridge.nine_fourths_mono_localRel_fat_dim_eq_three
#print axioms Unification.RecordDimension.Bridge.order_route_four_le_k
#print axioms Unification.RecordDimension.Bridge.seven_chains_maxLevel_counterexample
#print axioms Unification.RecordDimension.Bridge.maxLevel_saturation_forces_equal_exponents
#print axioms Unification.RecordDimension.Bridge.two_routes_dim_formula_iff
#print axioms Unification.RecordDimension.Bridge.gridBox_isFat_level_shift_sandwich
#print axioms Unification.RecordDimension.Bridge.fat_gridBox_maxLevel_exponent
#print axioms Unification.RecordDimension.Bridge.two_routes_agree_on_fat_gridBox
#print axioms Unification.RecordDimension.Bridge.crossingStepSys_card_and_height
#print axioms Unification.RecordDimension.Bridge.avgLevel_le_maxLevelCard_le_card_nat
#print axioms Unification.RecordDimension.Bridge.avgLevel_le_maxLevelCard_le_card_rat
#print axioms Unification.RecordDimension.Bridge.prodLevelZ_isSymUnimodal
#print axioms Unification.RecordDimension.Bridge.prodLevel_symm
#print axioms Unification.RecordDimension.Bridge.prodLevel_unimodal
#print axioms Unification.RecordDimension.Bridge.maxLevelCard_eq_midLevel
#print axioms Unification.RecordDimension.Bridge.height_mul_width_le_k_mul_card
#print axioms Unification.RecordDimension.Bridge.maxLevelCard_avgLevel_sandwich_rat
#print axioms Unification.RecordDimension.Bridge.two_chains_ratio_sharp
#print axioms Unification.RecordDimension.Bridge.card_prodGrid_le_height_pow
#print axioms Unification.RecordDimension.Bridge.height_pow_le_balanced_card
#print axioms Unification.RecordDimension.Bridge.order_route_four_le_k_perStep
#print axioms Unification.RecordDimension.Bridge.order_route_four_le_k_of_height
#print axioms Unification.RecordDimension.Bridge.sevenLengths_perStep_exact
#print axioms Unification.RecordDimension.Bridge.sevenLengths_perStep_asymptotic_counterexample
#print axioms Unification.RecordDimension.Bridge.two_routes_agree_on_fat_gridBox_perStep
#print axioms Unification.RecordDimension.Bridge.balanced_order_route_perStep_eq_four
