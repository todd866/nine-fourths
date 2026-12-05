import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Unification.WindingGrain

/-!
# A stationary current hidden by a winding clock

The preparation consists of two phases on a thirty-point grid. The readout
records the windings (2,3) and (−1,6). A single hidden displacement generates
its entire kernel. A continuous-time nearest-neighbour walk on one such
fifteen-state fibre has uniform stationary mass. Its entropy production is
computed from the stationary forward and reverse fluxes, in units of k_B per
time. The physical assumption is that these are the microscopic jump channels.
-/

namespace Unification.ClockHiddenCurrent

open scoped BigOperators

abbrev Preparation := ZMod 30 × ZMod 30

/-- Winding coordinates, in thirtieths of a full turn. -/
def readout : Preparation →+ Preparation where
  toFun z := (2 * z.1 + 3 * z.2, -z.1 + 6 * z.2)
  map_zero' := by simp
  map_add' z w := by ext <;> simp <;> ring

/-- The microscopic readout is reduction of the previously constructed
two-stage winding mixer at its two calibrated output frequencies. -/
theorem readout_is_cascade (z : Preparation) :
    (WindingGrain.cascade.map fun a ↦ (a : ZMod 30)).mulVec ![z.1, z.2] =
      ![(readout z).1, (readout z).2] := by
  funext i
  fin_cases i <;> simp [WindingGrain.cascade, Matrix.mulVec, dotProduct, Fin.sum_univ_two, readout]

/-- A fifth-turn alias plus a third-turn alias. -/
def step : Preparation := (6, 16)

theorem step_split :
    step = ((6, 6) : Preparation) + ((0, 10) : Preparation) := by decide

theorem step_invisible : readout step = 0 := by decide

theorem step_order : addOrderOf step = 15 := by
  change addOrderOf ((6, 16) : Preparation) = 15
  rw [Prod.addOrderOf_mk]
  exact (congrArg₂ Nat.lcm (ZMod.addOrderOf_coe 6 (n := 30) (by decide))
    (ZMod.addOrderOf_coe 16 (n := 30) (by decide))).trans (by decide)

/-- Every pair of phases giving the zero reading is reached by this step. -/
theorem zero_readout_iff (z : Preparation) :
    readout z = 0 ↔ ∃ k : ℕ, z = k • step := by
  constructor
  · intro hz
    have h₁ : 2 * z.1 + 3 * z.2 = 0 := congrArg Prod.fst hz
    have h₂ : -z.1 + 6 * z.2 = 0 := congrArg Prod.snd hz
    refine ⟨z.2.val, Prod.ext ?_ ?_⟩
    · change z.1 = z.2.val • (6 : ZMod 30)
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
      linear_combination -h₂
    · change z.2 = z.2.val • (16 : ZMod 30)
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
      linear_combination -h₁ - 2 * h₂
  · rintro ⟨k, rfl⟩
    rw [map_nsmul, step_invisible, nsmul_zero]

/-- Pathwise equality for any visible process and any sequence of forward or
backward hidden jumps, including samples taken at arbitrary times. -/
theorem path_record_unchanged {T : Type*} (visible : T → Preparation) (winding : T → ℤ) :
    (fun t ↦ readout (visible t + winding t • step)) = fun t ↦ readout (visible t) := by
  funext t
  rw [map_add, map_zsmul, step_invisible, zsmul_zero, add_zero]

/-- Ring state k is the kth preparation on a fixed readout fibre. -/
def ringState (z : Preparation) (k : ZMod 15) : Preparation := z + k.val • step

theorem ringState_injective (z : Preparation) : Function.Injective (ringState z) := by
  intro i j hij
  have hsmul : i.val • step = j.val • step := add_left_cancel hij
  apply ZMod.val_injective
  apply nsmul_injOn_Iio_addOrderOf (x := step)
  · simpa [step_order] using i.val_lt
  · simpa [step_order] using j.val_lt
  · exact hsmul

theorem ringState_record (z : Preparation) (k : ZMod 15) :
    readout (ringState z k) = readout z := by
  rw [ringState, map_add, map_nsmul, step_invisible, nsmul_zero, add_zero]

private theorem mod_fifteen_step (n : ℕ) : (n % 15) • step = n • step := by
  simpa only [step_order] using mod_addOrderOf_nsmul step n

/-- Every state with this reading occurs in the fifteen-state orbit. -/
theorem same_readout_iff_ringState (z y : Preparation) :
    readout y = readout z ↔ ∃ i : ZMod 15, y = ringState z i := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := (zero_readout_iff (y - z)).mp (by rw [map_sub, h, sub_self])
    refine ⟨(k : ZMod 15), ?_⟩
    rw [ringState, ZMod.val_natCast, mod_fifteen_step, ← hk, add_sub_cancel]
  · rintro ⟨i, rfl⟩
    exact ringState_record z i

/-- The ring's forward edge realizes the same fixed microscopic translation
at every preparation in the fibre. -/
theorem ringState_succ (z : Preparation) (i : ZMod 15) :
    ringState z (i + 1) = ringState z i + step := by
  simp only [ringState, ZMod.val_add, show (1 : ZMod 15).val = 1 from rfl,
    mod_fifteen_step, add_nsmul, one_nsmul, add_assoc]

/-- Net probability gain in the ring master equation for clockwise rate u and
counterclockwise rate v. -/
def probabilityGain (u v : ℝ) (π : ZMod 15 → ℝ) (k : ZMod 15) : ℝ :=
  u * π (k - 1) + v * π (k + 1) - (u + v) * π k

noncomputable def uniformMass (_ : ZMod 15) : ℝ := 1 / 15

theorem uniform_normalized : ∑ k : ZMod 15, uniformMass k = 1 := by
  simp [uniformMass, ZMod.card]

theorem uniform_stationary (u v : ℝ) (k : ZMod 15) :
    probabilityGain u v uniformMass k = 0 := by
  unfold probabilityGain uniformMass
  ring

/-- Dimensionless affinity per oriented forward step. -/
noncomputable def affinity (u v : ℝ) : ℝ := Real.log (u / v)

/-- Stationary entropy production rate divided by Boltzmann's constant. -/
noncomputable def production (u v : ℝ) : ℝ := (u - v) * affinity u v

/-- Sum the stationary edge currents times their log forward/reverse flux
ratio. Each of the fifteen unoriented bonds is included once. -/
theorem edge_sum_eq_production (u v : ℝ) :
    (∑ k : ZMod 15, (uniformMass k * u - uniformMass (k + 1) * v) *
      Real.log ((uniformMass k * u) / (uniformMass (k + 1) * v))) = production u v := by
  have hratio : (1 / 15 * u) / (1 / 15 * v) = u / v :=
    mul_div_mul_left _ _ (by norm_num : (1 : ℝ) / 15 ≠ 0)
  simp only [uniformMass, hratio, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, production, affinity]
  ring

theorem production_pos_of_ne {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hne : u ≠ v) :
    0 < production u v := by
  unfold production affinity
  rw [Real.log_div hu.ne' hv.ne']
  rcases lt_or_gt_of_ne hne with huv | hvu
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr huv) (sub_neg.mpr (Real.log_lt_log hu huv))
  · exact mul_pos (sub_pos.mpr hvu) (sub_pos.mpr (Real.log_lt_log hv hvu))

theorem production_nonneg {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    0 ≤ production u v := by
  by_cases heq : u = v
  · simp [heq, production]
  · exact (production_pos_of_ne hu hv heq).le

theorem production_zero_iff {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    production u v = 0 ↔ u = v := by
  constructor
  · intro hz
    by_contra hne
    exact (production_pos_of_ne hu hv hne).ne' hz
  · rintro rfl
    simp [production]

theorem affinity_scale {s : ℝ} (hs : 0 < s) (u v : ℝ) :
    affinity (s * u) (s * v) = affinity u v := by
  simp [affinity, mul_div_mul_left _ _ hs.ne']

theorem production_scale {s : ℝ} (hs : 0 < s) (u v : ℝ) :
    production (s * u) (s * v) = s * production u v := by
  unfold production
  rw [affinity_scale hs]
  ring

/-- Every positive production rate can be realized on the invisible fibre
without changing its affinity. -/
theorem realize_production_at_fixed_affinity {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hne : u ≠ v) {target : ℝ} (ht : 0 < target) :
    ∃ s : ℝ, 0 < s ∧ affinity (s * u) (s * v) = affinity u v ∧
      production (s * u) (s * v) = target := by
  have hp := production_pos_of_ne hu hv hne
  let s := target / production u v
  have hs : 0 < s := div_pos ht hp
  exact ⟨s, hs, affinity_scale hs u v, (production_scale hs u v).trans (div_mul_cancel₀ _ hp.ne')⟩

/-- Scaling both rates on the same invisible fibre preserves the affinity and
can exceed any proposed bound on its stationary entropy production rate. -/
theorem unbounded_at_fixed_affinity {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hne : u ≠ v) (bound : ℝ) :
    ∃ s : ℝ, 0 < s ∧ affinity (s * u) (s * v) = affinity u v ∧
      bound < production (s * u) (s * v) := by
  obtain ⟨s, hs, ha, hσ⟩ := realize_production_at_fixed_affinity hu hv hne
    (show 0 < |bound| + 1 by positivity)
  refine ⟨s, hs, ha, ?_⟩
  rw [hσ]
  exact (le_abs_self bound).trans_lt (lt_add_one _)

#print axioms readout_is_cascade
#print axioms step_order
#print axioms zero_readout_iff
#print axioms path_record_unchanged
#print axioms ringState_injective
#print axioms same_readout_iff_ringState
#print axioms ringState_succ
#print axioms uniform_stationary
#print axioms edge_sum_eq_production
#print axioms production_zero_iff
#print axioms realize_production_at_fixed_affinity
#print axioms unbounded_at_fixed_affinity

end Unification.ClockHiddenCurrent
