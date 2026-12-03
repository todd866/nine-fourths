import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Thermodynamics of Registration

This module formalizes the thermodynamic cost of writing a finite record of elementary
events (record cells) under Landauer's principle (Landauer 1961), the asymptotic excess
cost of recording an unclocked whole with separated-product exponent `ω = 9/4` over any
single cut of size `n²`, and the irreversibility, disjoint additivity, and inclusion
monotonicity of registration via `RecordMap`.

## Physical principles entered as hypotheses
- **Landauer's principle (Landauer 1961)**: writing one registered event (one record cell,
  one bit) into a thermal bath at energy scale `kT > 0` dissipates at least `kT * log 2`
  of heat (`Registrar.landauer`).
- **Whole separated-product scaling (`ω = 9/4`)**: an external asymptotic hypothesis
  (`WholeProductScaling`) stating that recording a whole of side `n` requires at least
  `C * n^(9/4)` separated products for all sufficiently large `n`.
-/

namespace Unification.Registration

open Filter Finset
open scoped BigOperators

/-- A record is a finite set of elementary registered cells. -/
abbrev Record (Cell : Type*) := Finset Cell

/-- A physical registrar operating at thermal energy scale `kT > 0` and obeying
    Landauer's principle (Landauer 1961): writing any single registered event
    (one record cell, one bit) dissipates at least `kT * Real.log 2` of heat. -/
structure Registrar (Cell : Type*) where
  /-- Thermal energy scale `k_B T` of the registering bath. -/
  kT : ℝ
  /-- Positivity of the thermal energy scale (`k_B T > 0`). -/
  hkT : 0 < kT
  /-- Heat dissipated when writing a single record cell (one registered event / bit). -/
  cellHeat : Cell → ℝ
  /-- Landauer's principle (Landauer 1961): writing one registered event (one record
      cell, one bit) dissipates at least `k_B T ln 2` of heat. -/
  landauer : ∀ c : Cell, kT * Real.log 2 ≤ cellHeat c

namespace Registrar

variable {Cell : Type*}

/-- The Landauer thermal cost of registering one bit, `kT * Real.log 2`. -/
noncomputable def landauerBit (reg : Registrar Cell) : ℝ :=
  reg.kT * Real.log 2

/-- Total heat dissipated when writing a finite record `R : Finset Cell`. -/
def recordHeat (reg : Registrar Cell) (R : Finset Cell) : ℝ :=
  ∑ c ∈ R, reg.cellHeat c

/-- Minimum Landauer heat required to write `r` elementary cells (real-valued count). -/
noncomputable def minHeat (reg : Registrar Cell) (r : ℝ) : ℝ :=
  r * (reg.kT * Real.log 2)

/-- The Landauer cost per registered bit is strictly positive whenever `kT > 0`. -/
theorem landauerBit_pos (reg : Registrar Cell) : 0 < reg.kT * Real.log 2 :=
  mul_pos reg.hkT (Real.log_pos one_lt_two)

/-- Every single registered cell dissipates strictly positive heat. -/
theorem cellHeat_pos (reg : Registrar Cell) (c : Cell) : 0 < reg.cellHeat c :=
  lt_of_lt_of_le reg.landauerBit_pos (reg.landauer c)

/-- Writing the empty record dissipates zero heat. -/
theorem recordHeat_empty (reg : Registrar Cell) : reg.recordHeat ∅ = 0 := by
  simp [recordHeat]

/-- Writing a single cell dissipates `reg.cellHeat c`. -/
theorem recordHeat_singleton (reg : Registrar Cell) (c : Cell) :
    reg.recordHeat {c} = reg.cellHeat c := by
  simp [recordHeat]

/-- (B1) Landauer lower bound for finite records: writing a record `R` of `r = R.card`
    cells dissipates at least `r * kT * Real.log 2` of heat. -/
theorem recordHeat_ge_card_mul_landauer (reg : Registrar Cell) (R : Finset Cell) :
    (R.card : ℝ) * (reg.kT * Real.log 2) ≤ reg.recordHeat R := by
  unfold recordHeat
  calc
    (R.card : ℝ) * (reg.kT * Real.log 2)
      = ∑ _c ∈ R, (reg.kT * Real.log 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ c ∈ R, reg.cellHeat c :=
          Finset.sum_le_sum fun c _ => reg.landauer c

/-- (B1 corollary) Any real lower bound `r ≤ R.card` on the cell count yields the
    heat lower bound `r * (kT * Real.log 2) ≤ reg.recordHeat R`. -/
theorem recordHeat_ge_of_le_card (reg : Registrar Cell) (R : Finset Cell) {r : ℝ}
    (hr : r ≤ (R.card : ℝ)) :
    r * (reg.kT * Real.log 2) ≤ reg.recordHeat R :=
  le_trans (mul_le_mul_of_nonneg_right hr reg.landauerBit_pos.le)
    (reg.recordHeat_ge_card_mul_landauer R)

/-- Total heat dissipated by writing any finite record is nonnegative. -/
theorem recordHeat_nonneg (reg : Registrar Cell) (R : Finset Cell) :
    0 ≤ reg.recordHeat R :=
  Finset.sum_nonneg fun c _ => (reg.cellHeat_pos c).le

/-- Irreversibility of nontrivial registration: any nonempty record dissipates strictly
    positive heat. -/
theorem recordHeat_pos_of_nonempty (reg : Registrar Cell) {R : Finset Cell}
    (hR : R.Nonempty) : 0 < reg.recordHeat R :=
  Finset.sum_pos (fun c _ => reg.cellHeat_pos c) hR

/-- (B3) Additivity of registration heat over disjoint records. -/
theorem recordHeat_union_disjoint [DecidableEq Cell] (reg : Registrar Cell)
    {R₁ R₂ : Finset Cell} (hdisj : Disjoint R₁ R₂) :
    reg.recordHeat (R₁ ∪ R₂) = reg.recordHeat R₁ + reg.recordHeat R₂ := by
  unfold recordHeat
  exact Finset.sum_union hdisj

/-- (B3) Monotonicity of registration heat under record inclusion. -/
theorem recordHeat_mono (reg : Registrar Cell) {R₁ R₂ : Finset Cell}
    (hsub : R₁ ⊆ R₂) : reg.recordHeat R₁ ≤ reg.recordHeat R₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub fun c _ _ => (reg.cellHeat_pos c).le

/-- (B3) Strict monotonicity of registration heat under strict inclusion: extending a
    record with at least one new cell strictly increases dissipated heat. -/
theorem recordHeat_strictMono [DecidableEq Cell] (reg : Registrar Cell)
    {R₁ R₂ : Finset Cell} (hssub : R₁ ⊂ R₂) :
    reg.recordHeat R₁ < reg.recordHeat R₂ := by
  have hne : (R₂ \ R₁).Nonempty := Finset.sdiff_nonempty.mpr hssub.not_subset
  have hunion : R₁ ∪ (R₂ \ R₁) = R₂ := Finset.union_sdiff_of_subset hssub.subset
  have hadd : reg.recordHeat (R₁ ∪ (R₂ \ R₁)) = reg.recordHeat R₁ + reg.recordHeat (R₂ \ R₁) :=
    reg.recordHeat_union_disjoint disjoint_sdiff_self_right
  rw [hunion] at hadd
  have hpos : 0 < reg.recordHeat (R₂ \ R₁) := reg.recordHeat_pos_of_nonempty hne
  linarith

/-- Decomposition of the heat of a union into the base record plus newly written cells. -/
theorem recordHeat_union_eq_add_sdiff [DecidableEq Cell] (reg : Registrar Cell)
    (R₁ R₂ : Finset Cell) :
    reg.recordHeat (R₁ ∪ R₂) = reg.recordHeat R₁ + reg.recordHeat (R₂ \ R₁) := by
  rw [← Finset.union_sdiff_self_eq_union]
  exact reg.recordHeat_union_disjoint disjoint_sdiff_self_right

end Registrar

/-! ### (B3) Registration maps from states to records -/

/-- A registration map assigning each state of a system to the finite record of cells
    written when that state is registered. -/
structure RecordMap (State Cell : Type*) where
  /-- Finite set of record cells written when registering a given state. -/
  toRecord : State → Finset Cell

namespace RecordMap

variable {State Cell : Type*}

/-- Heat dissipated when registering state `s` through `m` on registrar `reg`. -/
def heat (m : RecordMap State Cell) (reg : Registrar Cell) (s : State) : ℝ :=
  reg.recordHeat (m.toRecord s)

/-- Landauer lower bound for registering a state via `RecordMap`. -/
theorem heat_ge_card_mul_landauer (m : RecordMap State Cell) (reg : Registrar Cell)
    (s : State) :
    ((m.toRecord s).card : ℝ) * (reg.kT * Real.log 2) ≤ m.heat reg s :=
  reg.recordHeat_ge_card_mul_landauer (m.toRecord s)

/-- Additivity over states whose records are disjoint. -/
theorem heat_union_disjoint [DecidableEq Cell] (m : RecordMap State Cell)
    (reg : Registrar Cell) {s₁ s₂ : State}
    (hdisj : Disjoint (m.toRecord s₁) (m.toRecord s₂)) :
    reg.recordHeat (m.toRecord s₁ ∪ m.toRecord s₂) = m.heat reg s₁ + m.heat reg s₂ :=
  reg.recordHeat_union_disjoint hdisj

/-- Monotonicity of registration heat under inclusion of state records. -/
theorem heat_mono (m : RecordMap State Cell) (reg : Registrar Cell) {s₁ s₂ : State}
    (hsub : m.toRecord s₁ ⊆ m.toRecord s₂) :
    m.heat reg s₁ ≤ m.heat reg s₂ :=
  reg.recordHeat_mono hsub

/-- Strict monotonicity of registration heat when one state strictly extends another's
    record. -/
theorem heat_strictMono [DecidableEq Cell] (m : RecordMap State Cell)
    (reg : Registrar Cell) {s₁ s₂ : State}
    (hssub : m.toRecord s₁ ⊂ m.toRecord s₂) :
    m.heat reg s₁ < m.heat reg s₂ :=
  reg.recordHeat_strictMono hssub

/-- Irreversibility: any state whose record is nonempty dissipates strictly positive heat. -/
theorem heat_pos_of_nonempty (m : RecordMap State Cell) (reg : Registrar Cell)
    {s : State} (hne : (m.toRecord s).Nonempty) :
    0 < m.heat reg s :=
  reg.recordHeat_pos_of_nonempty hne

end RecordMap

/-! ### (B2) Asymptotic whole-to-cut heat ratio under `ω = 9/4` -/

/-- Hypothesis on the separated-product count `r(n)` of a family of wholes of side `n`:
    there exist `C > 0` and `N0 : ℕ` such that `r(n) ≥ C * n^(9/4)` for all `n ≥ N0`
    (matrix-multiplication / separated-product exponent `ω = 9/4`). -/
structure WholeProductScaling where
  /-- Separated-product count `r(n)` of the whole at side `n`. -/
  r : ℕ → ℝ
  /-- Leading positive constant in the `n^(9/4)` lower bound. -/
  C : ℝ
  /-- Positivity of the leading constant. -/
  hC : 0 < C
  /-- Threshold side length beyond which the `9/4` lower bound holds. -/
  N0 : ℕ
  /-- Separated-product lower bound with exponent `ω = 9/4`:
      for all `n ≥ N0`, `C * n^(9/4) ≤ r n`. -/
  lower_bound : ∀ n ≥ N0, C * (n : ℝ) ^ ((9 : ℝ) / 4) ≤ r n

/-- Algebraic exponent excess `9/4 - 2 = 1/4` for positive natural side lengths `n ≥ 1`. -/
theorem rpow_nine_fourths_div_sq (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) ^ ((9 : ℝ) / 4) / ((n : ℝ) ^ (2 : ℕ)) = (n : ℝ) ^ ((1 : ℝ) / 4) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
  rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hn_pos]
  norm_num

/-- Any positive multiple of `n^(1/4)` diverges to `+∞` as `n → ∞`. -/
theorem tendsto_const_mul_rpow_quarter_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => c * (n : ℝ) ^ ((1 : ℝ) / 4)) atTop atTop := by
  have hquarter : (0 : ℝ) < (1 : ℝ) / 4 := by norm_num
  have hrpow : Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 4)) atTop atTop :=
    (tendsto_rpow_atTop hquarter).comp tendsto_natCast_atTop_atTop
  exact Tendsto.const_mul_atTop hc hrpow

/-- (B2, explicit `n^(1/4)` growth) Against the Landauer heat of any single cut of size
    `n²`, the heat ratio for registering a whole of side `n` with separated-product count
    `≥ C * n^(9/4)` grows at least as `C * n^(1/4)` for all `n ≥ max W.N0 1`. -/
theorem whole_to_cut_heat_ratio_ge {Cell : Type*} (reg : Registrar Cell)
    (W : WholeProductScaling) (whole : ℕ → Finset Cell)
    (hwhole : ∀ n, W.r n ≤ (whole n).card)
    {n : ℕ} (hn0 : W.N0 ≤ n) (hn1 : 1 ≤ n) :
    W.C * (n : ℝ) ^ ((1 : ℝ) / 4) ≤
      reg.recordHeat (whole n) / reg.minHeat ((n : ℝ) ^ (2 : ℕ)) := by
  have hbit : 0 < reg.kT * Real.log 2 := reg.landauerBit_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hsq_pos : 0 < (n : ℝ) ^ (2 : ℕ) := pow_pos hn_pos 2
  have hcut_pos : 0 < reg.minHeat ((n : ℝ) ^ (2 : ℕ)) := mul_pos hsq_pos hbit
  have hwhole_heat :
      W.C * (n : ℝ) ^ ((9 : ℝ) / 4) * (reg.kT * Real.log 2) ≤ reg.recordHeat (whole n) :=
    reg.recordHeat_ge_of_le_card (whole n) (le_trans (W.lower_bound n hn0) (hwhole n))
  rw [le_div_iff₀ hcut_pos]
  unfold Registrar.minHeat
  have hpow : (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ (2 : ℕ) = (n : ℝ) ^ ((9 : ℝ) / 4) := by
    rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]
    norm_num
  calc
    W.C * (n : ℝ) ^ ((1 : ℝ) / 4) * ((n : ℝ) ^ (2 : ℕ) * (reg.kT * Real.log 2))
      = W.C * ((n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ (2 : ℕ)) * (reg.kT * Real.log 2) := by
          ring
    _ = W.C * (n : ℝ) ^ ((9 : ℝ) / 4) * (reg.kT * Real.log 2) := by
          rw [hpow]
    _ ≤ reg.recordHeat (whole n) := hwhole_heat

/-- (B2, divergence) Under `ω = 9/4`, the ratio of the heat required to write the whole
    to the Landauer heat of any single cut of size `n²` tends to `+∞` as `n → ∞`. -/
theorem whole_to_cut_heat_ratio_tendsto_atTop {Cell : Type*} (reg : Registrar Cell)
    (W : WholeProductScaling) (whole : ℕ → Finset Cell)
    (hwhole : ∀ n, W.r n ≤ (whole n).card) :
    Tendsto
      (fun n : ℕ => reg.recordHeat (whole n) / reg.minHeat ((n : ℝ) ^ (2 : ℕ)))
      atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_const_mul_rpow_quarter_atTop W.hC)
  filter_upwards [eventually_ge_atTop (max W.N0 1)] with n hn
  exact whole_to_cut_heat_ratio_ge reg W whole hwhole
    (le_trans (le_max_left _ _) hn) (le_trans (le_max_right _ _) hn)

/-- (B2, arbitrary physical cut with bounded per-cell dissipation `M > 0`, explicit `n^(1/4)`
    growth) If each cut at side `n` has at most `n²` cells and each cut cell dissipates at
    most `M > 0`, the ratio `heat(whole n) / heat(cut n)` grows at least as
    `(W.C * kT * log 2 / M) * n^(1/4)`. -/
theorem whole_to_arbitrary_cut_ratio_ge {Cell : Type*} (reg : Registrar Cell)
    (W : WholeProductScaling) (whole cut : ℕ → Finset Cell)
    (hwhole : ∀ n, W.r n ≤ (whole n).card)
    (hcut_card : ∀ n, (cut n).card ≤ n ^ 2)
    (hcut_ne : ∀ n, 1 ≤ n → (cut n).Nonempty)
    {M : ℝ} (hM : 0 < M) (hcut_cell : ∀ n, ∀ c ∈ cut n, reg.cellHeat c ≤ M)
    {n : ℕ} (hn0 : W.N0 ≤ n) (hn1 : 1 ≤ n) :
    (W.C * (reg.kT * Real.log 2) / M) * (n : ℝ) ^ ((1 : ℝ) / 4) ≤
      reg.recordHeat (whole n) / reg.recordHeat (cut n) := by
  have hbit : 0 < reg.kT * Real.log 2 := reg.landauerBit_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hcut_pos : 0 < reg.recordHeat (cut n) := reg.recordHeat_pos_of_nonempty (hcut_ne n hn1)
  have hcut_upper : reg.recordHeat (cut n) ≤ (n : ℝ) ^ (2 : ℕ) * M := by
    unfold Registrar.recordHeat
    calc
      ∑ c ∈ cut n, reg.cellHeat c
        ≤ ∑ _c ∈ cut n, M := Finset.sum_le_sum fun c hc => hcut_cell n c hc
      _ = ((cut n).card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n ^ 2 : ℕ) : ℝ) * M := by
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcut_card n)) hM.le
      _ = (n : ℝ) ^ (2 : ℕ) * M := by push_cast; rfl
  have hwhole_heat :
      W.C * (n : ℝ) ^ ((9 : ℝ) / 4) * (reg.kT * Real.log 2) ≤ reg.recordHeat (whole n) :=
    reg.recordHeat_ge_of_le_card (whole n) (le_trans (W.lower_bound n hn0) (hwhole n))
  have hpow : (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ (2 : ℕ) = (n : ℝ) ^ ((9 : ℝ) / 4) := by
    rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]
    norm_num
  have hcoeff_nonneg : 0 ≤ W.C * (reg.kT * Real.log 2) / M * (n : ℝ) ^ ((1 : ℝ) / 4) :=
    mul_nonneg (div_nonneg (mul_nonneg W.hC.le hbit.le) hM.le) (Real.rpow_nonneg hn_pos.le _)
  rw [le_div_iff₀ hcut_pos]
  calc
    (W.C * (reg.kT * Real.log 2) / M) * (n : ℝ) ^ ((1 : ℝ) / 4) * reg.recordHeat (cut n)
      ≤ (W.C * (reg.kT * Real.log 2) / M) * (n : ℝ) ^ ((1 : ℝ) / 4) *
          ((n : ℝ) ^ (2 : ℕ) * M) :=
        mul_le_mul_of_nonneg_left hcut_upper hcoeff_nonneg
    _ = W.C * ((n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ (2 : ℕ)) *
          (reg.kT * Real.log 2) * (M / M) := by ring
    _ = W.C * (n : ℝ) ^ ((9 : ℝ) / 4) * (reg.kT * Real.log 2) := by
          rw [hpow, div_self hM.ne', mul_one]
    _ ≤ reg.recordHeat (whole n) := hwhole_heat

/-- (B2, divergence against any physical cut of size `≤ n²` with bounded per-cell cost)
    The ratio `heat(whole n) / heat(cut n)` tends to `+∞` as `n → ∞`. -/
theorem whole_to_arbitrary_cut_ratio_tendsto_atTop {Cell : Type*} (reg : Registrar Cell)
    (W : WholeProductScaling) (whole cut : ℕ → Finset Cell)
    (hwhole : ∀ n, W.r n ≤ (whole n).card)
    (hcut_card : ∀ n, (cut n).card ≤ n ^ 2)
    (hcut_ne : ∀ n, 1 ≤ n → (cut n).Nonempty)
    {M : ℝ} (hM : 0 < M) (hcut_cell : ∀ n, ∀ c ∈ cut n, reg.cellHeat c ≤ M) :
    Tendsto
      (fun n : ℕ => reg.recordHeat (whole n) / reg.recordHeat (cut n))
      atTop atTop := by
  have hc : 0 < W.C * (reg.kT * Real.log 2) / M :=
    div_pos (mul_pos W.hC reg.landauerBit_pos) hM
  refine tendsto_atTop_mono' atTop ?_ (tendsto_const_mul_rpow_quarter_atTop hc)
  filter_upwards [eventually_ge_atTop (max W.N0 1)] with n hn
  exact whole_to_arbitrary_cut_ratio_ge reg W whole cut hwhole hcut_card hcut_ne
    hM hcut_cell (le_trans (le_max_left _ _) hn) (le_trans (le_max_right _ _) hn)

end Unification.Registration

#print axioms Unification.Registration.Registrar.landauerBit_pos
#print axioms Unification.Registration.Registrar.cellHeat_pos
#print axioms Unification.Registration.Registrar.recordHeat_empty
#print axioms Unification.Registration.Registrar.recordHeat_singleton
#print axioms Unification.Registration.Registrar.recordHeat_ge_card_mul_landauer
#print axioms Unification.Registration.Registrar.recordHeat_ge_of_le_card
#print axioms Unification.Registration.Registrar.recordHeat_nonneg
#print axioms Unification.Registration.Registrar.recordHeat_pos_of_nonempty
#print axioms Unification.Registration.Registrar.recordHeat_union_disjoint
#print axioms Unification.Registration.Registrar.recordHeat_mono
#print axioms Unification.Registration.Registrar.recordHeat_strictMono
#print axioms Unification.Registration.Registrar.recordHeat_union_eq_add_sdiff
#print axioms Unification.Registration.RecordMap.heat_ge_card_mul_landauer
#print axioms Unification.Registration.RecordMap.heat_union_disjoint
#print axioms Unification.Registration.RecordMap.heat_mono
#print axioms Unification.Registration.RecordMap.heat_strictMono
#print axioms Unification.Registration.RecordMap.heat_pos_of_nonempty
#print axioms Unification.Registration.rpow_nine_fourths_div_sq
#print axioms Unification.Registration.tendsto_const_mul_rpow_quarter_atTop
#print axioms Unification.Registration.whole_to_cut_heat_ratio_ge
#print axioms Unification.Registration.whole_to_cut_heat_ratio_tendsto_atTop
#print axioms Unification.Registration.whole_to_arbitrary_cut_ratio_ge
#print axioms Unification.Registration.whole_to_arbitrary_cut_ratio_tendsto_atTop
