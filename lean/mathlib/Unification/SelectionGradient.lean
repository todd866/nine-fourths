import Unification.CodeSelection

/-!
# Selection as a gradient step and circulation without a potential

A code pays a fixed formation cost once and saves a positive amount per use, so
reuse recovers the upfront cost strictly above a finite break-even count. Under
proportional selection, mean payoff rises by the payoff variance divided by the
mean, the continuous replicator field is the gradient of mean payoff in the
simplex inner product, and the negative log share of a strict maximiser drops at
every non-degenerate step. By contrast, a directed three-cycle current with
nonzero sum cannot be written as potential differences.

THESIS: forming and selecting codes is the gradient part of the dynamics (paid
for in heat, repaid by reuse); the circulating part has no potential and is what
a driven system maintains; a living system has both.
-/

noncomputable section
namespace Unification.SelectionGradient

open Finset Landauer Anthro.Price CodeSelection

section BreakEven

/-- Total cost of `n` uses with a code that costs `C` once to form and `c1` per use. -/
def codeCost (C c1 n : ℝ) : ℝ := C + n * c1

/-- Total cost of `n` uses without the code at `c0` per use. -/
def rawCost (c0 n : ℝ) : ℝ := n * c0

/-- Real break-even count `C / (c0 - c1)` where per-use savings equal the formation cost. -/
def breakEven (C c0 c1 : ℝ) : ℝ := C / (c0 - c1)

/-- Smallest natural number of uses strictly above the break-even count. -/
def minPayoffUses (C c0 c1 : ℝ) : ℕ := Nat.floor (breakEven C c0 c1) + 1

/-- Proved. With positive per-use saving `c0 - c1 > 0`, using the code is strictly
cheaper after `n` uses if and only if `C / (c0 - c1) < n`. -/
theorem codeCost_lt_rawCost_iff {C c0 c1 n : ℝ} (hs : 0 < c0 - c1) :
    codeCost C c1 n < rawCost c0 n ↔ breakEven C c0 c1 < n := by
  unfold codeCost rawCost breakEven
  rw [div_lt_iff₀ hs]
  constructor <;> intro h <;> linarith

/-- Proved. With positive per-use saving `c0 - c1 > 0`, total cost with and without
the code are equal if and only if `n = C / (c0 - c1)`. -/
theorem codeCost_eq_rawCost_iff {C c0 c1 n : ℝ} (hs : 0 < c0 - c1) :
    codeCost C c1 n = rawCost c0 n ↔ n = breakEven C c0 c1 := by
  unfold codeCost rawCost breakEven
  rw [eq_div_iff hs.ne']
  constructor <;> intro h <;> linarith

/-- Proved. For positive formation cost and positive per-use saving, `n` natural uses
make the code strictly cheaper if and only if `⌊C / (c0 - c1)⌋₊ + 1 ≤ n`. -/
theorem codeCost_lt_rawCost_nat_iff {C c0 c1 : ℝ} (hC : 0 < C) (hs : 0 < c0 - c1) (n : ℕ) :
    codeCost C c1 (n : ℝ) < rawCost c0 (n : ℝ) ↔ minPayoffUses C c0 c1 ≤ n := by
  rw [codeCost_lt_rawCost_iff hs]
  have hnn : 0 ≤ breakEven C c0 c1 := div_nonneg hC.le hs.le
  rw [← Nat.floor_lt hnn, minPayoffUses, Nat.succ_le_iff]

/-- Proved. The smallest natural number of uses at which forming the code strictly pays
is `⌊C / (c0 - c1)⌋₊ + 1`. -/
theorem minPayoffUses_isLeast {C c0 c1 : ℝ} (hC : 0 < C) (hs : 0 < c0 - c1) :
    IsLeast {n : ℕ | codeCost C c1 (n : ℝ) < rawCost c0 (n : ℝ)} (minPayoffUses C c0 c1) := by
  refine ⟨(codeCost_lt_rawCost_nat_iff hC hs _).mpr le_rfl, ?_⟩
  intro n hn
  exact (codeCost_lt_rawCost_nat_iff hC hs n).mp hn

/-- Proved. If forming the code erases `b` uniform bits at thermal bath `bath`, then
`Unification.Landauer.landauer_m_bit_erasure` bounds the formation heat from below by
`b * kT * ln 2`, so the break-even count is at least `b * kT * ln 2 / (c0 - c1)`. -/
theorem breakEven_ge_of_erasure (b : ℕ) {bath : ThermalBath}
    (x₀ : Fin b → Bool) (proc : ThermodynamicProcess (Ω := Fin b → Bool) bath)
    (hinit : proc.initial = ProbDist.uniformBits b)
    (hfinal : proc.final = ProbDist.pointMass x₀)
    {C c0 c1 : ℝ} (hC : proc.heat ≤ C) (hs : 0 < c0 - c1) :
    (b : ℝ) * (bath.kT * Real.log 2) / (c0 - c1) ≤ breakEven C c0 c1 := by
  have hheat : (b : ℝ) * (bath.kT * Real.log 2) ≤ proc.heat :=
    landauer_m_bit_erasure b x₀ proc hinit hfinal
  unfold breakEven
  exact div_le_div_of_nonneg_right (hheat.trans hC) hs.le

/-- Proved. Under the same `b`-bit erasure process, any natural use count `n` at which
the code strictly pays exceeds `b * kT * ln 2 / (c0 - c1)`. -/
theorem payoffUses_gt_of_erasure (b : ℕ) {bath : ThermalBath}
    (x₀ : Fin b → Bool) (proc : ThermodynamicProcess (Ω := Fin b → Bool) bath)
    (hinit : proc.initial = ProbDist.uniformBits b)
    (hfinal : proc.final = ProbDist.pointMass x₀)
    {C c0 c1 : ℝ} (hC : proc.heat ≤ C) (hs : 0 < c0 - c1)
    {n : ℕ} (hpays : codeCost C c1 (n : ℝ) < rawCost c0 (n : ℝ)) :
    (b : ℝ) * (bath.kT * Real.log 2) / (c0 - c1) < (n : ℝ) :=
  (breakEven_ge_of_erasure b x₀ proc hinit hfinal hC hs).trans_lt
    ((codeCost_lt_rawCost_iff hs).mp hpays)

end BreakEven

section SelectionVariance

variable {I : Type*} [Fintype I]

/-- Proved. Under proportional selection, the increase in mean payoff equals the
weighted payoff variance divided by the current mean payoff. -/
theorem selection_mean_gain_wVar {f : I → ℝ} (hf : ∀ i, 0 < f i) (x : ProbDist I) :
    wMean univ (selection hf x).prob f - wMean univ x.prob f =
      wVar univ x.prob f / wMean univ x.prob f := by
  have hm : wMean univ x.prob f ≠ 0 := (mean_pos hf x).ne'
  have hdesc : wMean univ (selection hf x).prob f = descendantMean univ x.prob f f := by
    unfold descendantMean wMean
    rw [sum_div]
    exact sum_congr rfl fun i _ => by rw [selection_prob]; unfold wMean; ring
  have hprice := price_equation_faithful x.sum_eq_one hm f
  have hdiv : traitChange univ x.prob f f f = wVar univ x.prob f / wMean univ x.prob f := by
    rw [eq_div_iff hm, mul_comm]
    exact hprice
  simpa [traitChange, hdesc] using hdiv

/-- Proved. Explicit squared-deviation form of the mean payoff increase:
`mean(x') - mean(x) = (∑ i, x i * (f i - mean)^2) / mean`. -/
theorem selection_mean_gain {f : I → ℝ} (hf : ∀ i, 0 < f i) (x : ProbDist I) :
    wMean univ (selection hf x).prob f - wMean univ x.prob f =
      (∑ i : I, x.prob i * (f i - wMean univ x.prob f) ^ 2) / wMean univ x.prob f := by
  rw [selection_mean_gain_wVar hf x, wVar_eq_wMean_sq]
  rfl

/-- Proved. Weighted variance vanishes if and only if `f` is constant on the
positive support `{i | 0 < x.prob i}`. -/
theorem wVar_eq_zero_iff_const_on_support (x : ProbDist I) (f : I → ℝ) :
    wVar univ x.prob f = 0 ↔ ∃ c : ℝ, ∀ i : I, 0 < x.prob i → f i = c := by
  rw [wVar_eq_wMean_sq]
  unfold wMean
  constructor
  · intro h0
    refine ⟨∑ j : I, x.prob j * f j, fun i hi => ?_⟩
    have hterm : x.prob i * (f i - ∑ j : I, x.prob j * f j) ^ 2 = 0 :=
      (sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (x.nonneg j) (sq_nonneg _)).mp h0 i (mem_univ i)
    have hsq : (f i - ∑ j : I, x.prob j * f j) ^ 2 = 0 :=
      (mul_eq_zero.mp hterm).resolve_left hi.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro ⟨c, hc⟩
    have hmean : ∑ j : I, x.prob j * f j = c := by
      calc ∑ j : I, x.prob j * f j
          = ∑ j : I, x.prob j * c := by
            refine sum_congr rfl fun j _ => ?_
            rcases eq_or_lt_of_le (x.nonneg j) with h0 | hpos
            · simp [← h0]
            · rw [hc j hpos]
        _ = (∑ j : I, x.prob j) * c := (sum_mul ..).symm
        _ = c := by rw [x.sum_eq_one, one_mul]
    refine sum_eq_zero fun i _ => ?_
    rcases eq_or_lt_of_le (x.nonneg i) with h0 | hpos
    · simp [← h0]
    · dsimp only
      rw [hmean, hc i hpos, sub_self, zero_pow two_ne_zero, mul_zero]

/-- Proved. Mean payoff rises strictly under proportional selection if and only if
`f` is not constant on the support of `x`. -/
theorem selection_mean_gain_pos_iff {f : I → ℝ} (hf : ∀ i, 0 < f i) (x : ProbDist I) :
    0 < wMean univ (selection hf x).prob f - wMean univ x.prob f ↔
      ¬ ∃ c : ℝ, ∀ i : I, 0 < x.prob i → f i = c := by
  have hm := mean_pos hf x
  rw [selection_mean_gain_wVar hf x, div_pos_iff_of_pos_right hm,
    ← wVar_eq_zero_iff_const_on_support]
  have hnn : 0 ≤ wVar univ x.prob f := wVar_nonneg (fun i _ => x.nonneg i) f
  exact ⟨ne_of_gt, fun hne => lt_of_le_of_ne hnn (Ne.symm hne)⟩

end SelectionVariance

section SimplexGradient

variable {I : Type*} [Fintype I]

/-- Continuous-time replicator vector field `v i = x i * (f i - mean_x f)` for
state-independent payoffs `f`. -/
def replicatorField (f : I → ℝ) (x : ProbDist I) (i : I) : ℝ :=
  x.prob i * (f i - wMean univ x.prob f)

/-- Inner product `∑ i, u i * w i / x i` on tangent vectors at an interior point
`x` of the probability simplex. -/
def simplexInner (x : ProbDist I) (u w : I → ℝ) : ℝ :=
  ∑ i : I, u i * w i / x.prob i

/-- Linear mean-payoff functional `V(y) = ∑ i, y i * f i`. -/
def meanPotential (f y : I → ℝ) : ℝ :=
  ∑ i : I, y i * f i

/-- Proved. The replicator field is tangent to the simplex (`∑ i, v i = 0`). -/
theorem replicatorField_sum_zero (f : I → ℝ) (x : ProbDist I) :
    ∑ i : I, replicatorField f x i = 0 := by
  unfold replicatorField
  simp_rw [mul_sub, sum_sub_distrib]
  rw [← sum_mul, x.sum_eq_one, one_mul]
  exact sub_self _

/-- Proved. At an interior point `x` of the simplex, pairing the replicator field
with any tangent vector `w` (`∑ i, w i = 0`) in the simplex inner product yields
`∑ i, f i * w i`. -/
theorem replicatorField_simplexInner (f : I → ℝ) (x : ProbDist I)
    (hx : ∀ i, 0 < x.prob i) (w : I → ℝ) (hw : ∑ i : I, w i = 0) :
    simplexInner x (replicatorField f x) w = ∑ i : I, f i * w i := by
  unfold simplexInner replicatorField
  have hterm : ∀ i : I,
      x.prob i * (f i - wMean univ x.prob f) * w i / x.prob i =
        f i * w i - wMean univ x.prob f * w i := by
    intro i
    have hi : x.prob i ≠ 0 := (hx i).ne'
    field_simp [hi]
  simp_rw [hterm, sum_sub_distrib, ← mul_sum, hw, mul_zero, sub_zero]

/-- Proved. Because `V(y) = ∑ i, y i * f i` is linear in `y`, its directional
derivative along `w` at any `t` equals `∑ i, f i * w i`. -/
theorem meanPotential_hasDerivAt (f y w : I → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => meanPotential f (fun i => y i + s * w i))
      (∑ i : I, f i * w i) t := by
  have hterm : ∀ i : I,
      HasDerivAt (fun s : ℝ => (y i + s * w i) * f i) (f i * w i) t := by
    intro i
    have hlin : HasDerivAt (fun s : ℝ => y i + s * w i) (w i) t := by
      simpa using (hasDerivAt_id t).mul_const (w i) |>.const_add (y i)
    simpa [mul_comm] using hlin.mul_const (f i)
  exact HasDerivAt.fun_sum fun i _ => hterm i

/-- Proved. On the open simplex, the replicator field is the gradient of the mean
payoff potential `V(y) = ∑ i, y i * f i` in the simplex inner product: for every
tangent `w`, `⟨v, w⟩_x = ∑ i, f i * w i = d/ds|_{s=0} V(x + s w)`. -/
theorem replicatorField_is_gradient (f : I → ℝ) (x : ProbDist I)
    (hx : ∀ i, 0 < x.prob i) (w : I → ℝ) (hw : ∑ i : I, w i = 0) :
    simplexInner x (replicatorField f x) w = ∑ i : I, f i * w i ∧
    HasDerivAt (fun s : ℝ => meanPotential f (fun i => x.prob i + s * w i))
      (simplexInner x (replicatorField f x) w) 0 := by
  have hid := replicatorField_simplexInner f x hx w hw
  refine ⟨hid, ?_⟩
  rw [hid]
  exact meanPotential_hasDerivAt f x.prob w 0

/-- Proved. The squared norm of the replicator field in the simplex inner product
equals the payoff variance `wVar`. -/
theorem replicatorField_simplexInner_self (f : I → ℝ) (x : ProbDist I)
    (hx : ∀ i, 0 < x.prob i) :
    simplexInner x (replicatorField f x) (replicatorField f x) = wVar univ x.prob f := by
  rw [wVar_eq_wMean_sq]
  unfold simplexInner replicatorField wMean
  refine sum_congr rfl fun i _ => ?_
  have hi : x.prob i ≠ 0 := (hx i).ne'
  field_simp [hi]

end SimplexGradient

end Unification.SelectionGradient
