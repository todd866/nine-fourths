import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Unification.ShadowClosure
import Unification.Spine.LeslieMatrix

/-!
# Transport, delayed recruitment and pooled exchange

Counterflow and cargo in a hypha, a recruitment threshold for delayed offspring, and what
a pooled clock-protein measurement can resolve.

Was 3 modules (NetFlow, ClusterRenewal, ClockExchange); each keeps its namespace, so no theorem name changed.
-/

/-! ## Counterflow and cargo in a hypha

Pooling counts loses the distinction between opposite crossings within
a time bin and reversals across bins. Independently bounded loads give
a separate test for the direction of net cargo transport.
-/

namespace CellBio.Fungi.NetFlow

private lemma self_eq_min_add_posPart (u v : ℝ) :
    u = min u v + max (u - v) 0 := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
    ring

private lemma min_add_left (c a b : ℝ) :
    min (c + a) (c + b) = c + min a b := by
  rcases le_total a b with h | h
  · have h' : c + a ≤ c + b := by linarith
    rw [min_eq_left h', min_eq_left h]
  · have h' : c + b ≤ c + a := by linarith
    rw [min_eq_right h', min_eq_right h]

/-- Decomposition of aggregate balanced flow into within-bin overlap
plus cross-bin counterflow across a finite set of bins `s`. -/
theorem pooled_overlap
    {ι : Type*} (s : Finset ι) (U V : ι → ℝ) :
    min (∑ i ∈ s, U i) (∑ i ∈ s, V i) =
      (∑ i ∈ s, min (U i) (V i)) +
        min (∑ i ∈ s, max (U i - V i) 0) (∑ i ∈ s, max (V i - U i) 0) := by
  have hsumU :
      ∑ i ∈ s, U i = (∑ i ∈ s, min (U i) (V i)) + ∑ i ∈ s, max (U i - V i) 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => self_eq_min_add_posPart (U i) (V i)
  have hsumV :
      ∑ i ∈ s, V i = (∑ i ∈ s, min (U i) (V i)) + ∑ i ∈ s, max (V i - U i) 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [min_comm]
      exact self_eq_min_add_posPart (V i) (U i)
  rw [hsumU, hsumV, min_add_left]

/-- Directional counts u,v and independently bounded mean loads a,b. -/
theorem cargo_bounds {u v l h a b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : l ≤ a ∧ a ≤ h) (hb : l ≤ b ∧ b ≤ h) :
    l * u - h * v ≤ a * u - b * v ∧ a * u - b * v ≤ h * u - l * v :=
  ⟨sub_le_sub (mul_le_mul_of_nonneg_right ha.1 hu) (mul_le_mul_of_nonneg_right hb.2 hv),
   sub_le_sub (mul_le_mul_of_nonneg_right ha.2 hu) (mul_le_mul_of_nonneg_right hb.1 hv)⟩

/-- The worst case is attained, including at the zero transport boundary. -/
theorem forward_iff {u v l h : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hlh : l ≤ h) :
    (∀ a b : ℝ, (l ≤ a ∧ a ≤ h) → (l ≤ b ∧ b ≤ h) → 0 < a * u - b * v) ↔
      h * v < l * u := by
  constructor
  · intro hall
    exact sub_pos.mp (hall l h ⟨le_rfl, hlh⟩ ⟨hlh, le_rfl⟩)
  · intro hpos a b ha hb
    exact lt_of_lt_of_le (sub_pos.mpr hpos) (cargo_bounds hu hv ha hb).1

#print axioms pooled_overlap
#print axioms cargo_bounds
#print axioms forward_iff

end CellBio.Fungi.NetFlow

/-! ## Recruitment timing in a cluster life cycle

Compare successful recruits by age of the parent cluster. A uniform
one-step delay and a common multiplier on viable recruitment are model
assumptions. Neither a benefit of cell loss nor a delay follows from
fragmentation alone. Rates are roots of the discrete renewal equation.
-/

namespace CellBio.Fungi.ClusterRenewal

open Real Unification.Spine.LeslieMatrix

variable {n : ℕ} {m : Fin n → ℝ} {q : Fin (n + 1) → ℝ} {k r s : ℝ}

theorem delayed_sum (hz : q 0 = 0) (hd : ∀ i : Fin n, q i.succ = k * m i) :
    charSum q r = k * exp (-r) * charSum m r := by
  unfold charSum
  rw [Fin.sum_univ_succ, hz, zero_mul, zero_add, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hd, Fin.val_succ, Nat.cast_add, Nat.cast_one,
    show -(r * ((i.val : ℝ) + 1 + 1)) = -r + -(r * ((i.val : ℝ) + 1)) by ring,
    Real.exp_add]
  ring

theorem delayed_admissible (hm : AdmissibleWeights m) (hk : 0 < k)
    (hz : q 0 = 0) (hd : ∀ i : Fin n, q i.succ = k * m i) :
    AdmissibleWeights q := by
  constructor
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact le_of_eq hz.symm
    · rw [hd]
      exact mul_nonneg hk.le (hm.nonneg j)
  · rw [← charSum_zero, delayed_sum hz hd, charSum_zero]
    exact mul_pos (mul_pos hk (exp_pos _)) hm.total_pos

theorem delay_threshold (hm : AdmissibleWeights m) (hk : 0 < k)
    (hz : q 0 = 0) (hd : ∀ i : Fin n, q i.succ = k * m i)
    (hr : charSum m r = 1) (hs : charSum q s = 1) :
    r < s ↔ exp r < k := by
  have hq := delayed_admissible hm hk hz hd
  rw [← (charSum_strictAnti hq).lt_iff_gt, hs, delayed_sum hz hd, hr,
    mul_one, exp_neg, ← div_eq_mul_inv]
  exact (lt_div_iff₀ (exp_pos r)).trans (by rw [one_mul])

/-- At fixed offspring budget, each new fragment costs a fraction c of
the old amount and survives at a fraction p of the old probability. -/
theorem budget_threshold (hm : AdmissibleWeights m) {p c : ℝ}
    (hp : 0 < p) (hc : 0 < c) (hz : q 0 = 0)
    (hd : ∀ i : Fin n, q i.succ = p / c * m i)
    (hr : charSum m r = 1) (hs : charSum q s = 1) :
    r < s ↔ exp r * c < p :=
  (delay_threshold hm (div_pos hp hc) hz hd hr hs).trans (lt_div_iff₀ hc)

#print axioms delayed_sum
#print axioms delayed_admissible
#print axioms delay_threshold
#print axioms budget_threshold

end CellBio.Fungi.ClusterRenewal

/-! ## What a pooled clock protein measurement can resolve

Two nuclear compartments retain fractions a and b of their initial
amounts. A net transfer q times the initial difference moves between
them. For amounts take 0 ≤ q ≤ min a b and max a b ≤ 1. For signed
deviations the identities hold without those bounds. This is a short
exchange interval without new synthesis. It does not generate a clock.
-/

noncomputable section
namespace CellBio.Fungi.ClockExchange

def step (a b q : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (a * p.1 - q * (p.1 - p.2), b * p.2 + q * (p.1 - p.2))
  map_add' := by intros; ext <;> simp <;> ring
  map_smul' := by intros; ext <;> simp <;> ring

def pooled : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ

variable (a b q : ℝ) (p : ℝ × ℝ)

theorem cancellation : pooled (step a b q p) = a * p.1 + b * p.2 := by
  change a * p.1 - q * (p.1 - p.2) + (b * p.2 + q * (p.1 - p.2)) = _
  ring

/-- Apply the physics library's criterion to the invisible redistribution. -/
theorem closed_iff :
    (∃ F : ℝ → ℝ, ∀ x, pooled (step a b q x) = F (pooled x)) ↔ a = b := by
  rw [Unification.ShadowClosure.exact_shadow_iff_ker_invariant]
  constructor
  · intro h
    have e := LinearMap.mem_ker.mp (h (1, -1) (by
      apply LinearMap.mem_ker.mpr
      change (1 : ℝ) + -1 = 0
      ring))
    rw [cancellation] at e
    change a * 1 + b * -1 = 0 at e
    linarith
  · rintro rfl d hd
    apply LinearMap.mem_ker.mpr
    rw [cancellation, ← mul_add]
    exact mul_eq_zero_of_right _ (LinearMap.mem_ker.mp hd)

/-- An identical pooled trace permits both persistent and vanishing contrasts. -/
theorem contrast (n : ℕ) :
    let x := (step a a q)^[n] p
    pooled x = a ^ n * pooled p ∧ x.1 - x.2 = (a - 2*q) ^ n * (p.1 - p.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply', pow_succ]
    constructor
    · rw [cancellation, ← mul_add]
      change a * pooled ((step a a q)^[n] p) = _
      rw [ih.1]
      ring
    · generalize (step a a q)^[n] p = y at *
      change a * y.1 - q * (y.1 - y.2) - (a * y.2 + q * (y.1 - y.2)) = _
      linear_combination (a - 2*q) * ih.2

/-- With unequal known retention, two pooled readings recover the first amount. -/
theorem recover (h : a ≠ b) :
    (pooled (step a b q p) - b * pooled p) / (a - b) = p.1 := by
  rw [cancellation, div_eq_iff (sub_ne_zero.mpr h)]
  change a * p.1 + b * p.2 - b * (p.1 + p.2) = _
  ring

/-- The first possible effect of changing exchange on the total. -/
theorem delayed_effect (r : ℝ) :
    pooled (step a b q (step a b q p)) - pooled (step a b r (step a b r p)) =
      (b - a) * (q - r) * (p.1 - p.2) := by
  rw [cancellation, cancellation]
  simp only [step, LinearMap.coe_mk, AddHom.coe_mk]
  ring

#print axioms cancellation
#print axioms closed_iff
#print axioms contrast
#print axioms recover
#print axioms delayed_effect

end CellBio.Fungi.ClockExchange
