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

THESIS: forming and selecting codes is gradient descent, paid for in heat and
repaid by reuse. The gradient lives on a high-dimensional landscape whose
structure comes from the world, so the descent has modes at every rate and the
slow ones carry the long view. The cycle statement records the complementary
fact about currents: a circulation has no potential.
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

section DiscreteDescent

variable {I : Type*} [Fintype I]

/-- Proved. If `i` is a strict maximiser of `f`, the population mean payoff never
exceeds `f i`. -/
theorem wMean_le_of_strictMax (x : ProbDist I) (f : I → ℝ) (i : I)
    (hmax : ∀ j, j ≠ i → f j < f i) :
    wMean univ x.prob f ≤ f i := by
  calc wMean univ x.prob f
      = ∑ j : I, x.prob j * f j := rfl
    _ ≤ ∑ j : I, x.prob j * f i := by
        refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (x.nonneg j)
        by_cases hji : j = i
        · simp [hji]
        · exact (hmax j hji).le
    _ = (∑ j : I, x.prob j) * f i := (sum_mul ..).symm
    _ = f i := by rw [x.sum_eq_one, one_mul]

/-- Proved. If `i` is a strict maximiser of `f` and `x i ≠ 1`, then some rival has
positive weight, so the population mean payoff is strictly below `f i`. -/
theorem wMean_lt_of_strictMax (x : ProbDist I) (f : I → ℝ) (i : I)
    (hmax : ∀ j, j ≠ i → f j < f i) (hne : x.prob i ≠ 1) :
    wMean univ x.prob f < f i := by
  classical
  have hlt1 : x.prob i < 1 := lt_of_le_of_ne (x.prob_le_one i) hne
  have herase_pos : 0 < ∑ j ∈ univ.erase i, x.prob j := by
    have hsplit : x.prob i + ∑ j ∈ univ.erase i, x.prob j = 1 :=
      (add_sum_erase univ x.prob (mem_univ i)).trans x.sum_eq_one
    linarith
  have hex : ∃ j ∈ univ.erase i, 0 < x.prob j := by
    by_contra hall
    push Not at hall
    have hzero : ∑ j ∈ univ.erase i, x.prob j = 0 :=
      sum_eq_zero fun j hj => le_antisymm (hall j hj) (x.nonneg j)
    linarith
  obtain ⟨j₀, hj₀, hj₀pos⟩ := hex
  have hj₀ne : j₀ ≠ i := (mem_erase.mp hj₀).1
  calc wMean univ x.prob f
      = ∑ j : I, x.prob j * f j := rfl
    _ < ∑ j : I, x.prob j * f i := by
        refine sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left ?_ (x.nonneg j))
          ⟨j₀, mem_univ j₀, mul_lt_mul_of_pos_left (hmax j₀ hj₀ne) hj₀pos⟩
        by_cases hji : j = i
        · simp [hji]
        · exact (hmax j hji).le
    _ = (∑ j : I, x.prob j) * f i := (sum_mul ..).symm
    _ = f i := by rw [x.sum_eq_one, one_mul]

/-- Proved. Along the discrete replicator step, `-log (x i)` does not increase
when `i` is a strict maximiser of `f` with positive share `x i > 0`. -/
theorem negLog_step_le {f : I → ℝ} (hf : ∀ j, 0 < f j) (x : ProbDist I)
    (i : I) (hxi : 0 < x.prob i) (hmax : ∀ j, j ≠ i → f j < f i) :
    -Real.log ((selection hf x).prob i) ≤ -Real.log (x.prob i) := by
  have hm := mean_pos hf x
  have hle : x.prob i ≤ (selection hf x).prob i := by
    rw [selection_prob, le_div_iff₀ hm]
    exact mul_le_mul_of_nonneg_left (wMean_le_of_strictMax x f i hmax) hxi.le
  exact neg_le_neg (Real.log_le_log hxi hle)

/-- Proved. Along the discrete replicator step, `-log (x i)` decreases strictly
when `i` is a strict maximiser of `f` with `0 < x i` if and only if `x i ≠ 1`. -/
theorem negLog_step_lt_iff {f : I → ℝ} (hf : ∀ j, 0 < f j) (x : ProbDist I)
    (i : I) (hxi : 0 < x.prob i) (hmax : ∀ j, j ≠ i → f j < f i) :
    -Real.log ((selection hf x).prob i) < -Real.log (x.prob i) ↔ x.prob i ≠ 1 := by
  have hm := mean_pos hf x
  constructor
  · intro hlt h1
    have hge : x.prob i ≤ (selection hf x).prob i := by
      rw [selection_prob, le_div_iff₀ hm]
      exact mul_le_mul_of_nonneg_left (wMean_le_of_strictMax x f i hmax) hxi.le
    have heq : (selection hf x).prob i = x.prob i :=
      le_antisymm ((selection hf x).prob_le_one i |>.trans_eq h1.symm) hge
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  · intro hne
    have hlt : x.prob i < (selection hf x).prob i := by
      rw [selection_prob, lt_div_iff₀ hm]
      exact mul_lt_mul_of_pos_left (wMean_lt_of_strictMax x f i hmax hne) hxi
    exact neg_lt_neg (Real.log_lt_log hxi hlt)

/-- Proved. Summary descent property for `-log (x i)` at a strict maximiser `i`
with positive share: it is nonnegative, never increases under `selection`, and
decreases strictly if and only if `x i ≠ 1`. -/
theorem negLog_descent {f : I → ℝ} (hf : ∀ j, 0 < f j) (x : ProbDist I)
    (i : I) (hxi : 0 < x.prob i) (hmax : ∀ j, j ≠ i → f j < f i) :
    0 ≤ -Real.log (x.prob i) ∧
    -Real.log ((selection hf x).prob i) ≤ -Real.log (x.prob i) ∧
    (-Real.log ((selection hf x).prob i) < -Real.log (x.prob i) ↔ x.prob i ≠ 1) :=
  ⟨neg_nonneg.mpr (Real.log_nonpos hxi.le (x.prob_le_one i)),
    negLog_step_le hf x i hxi hmax,
    negLog_step_lt_iff hf x i hxi hmax⟩

end DiscreteDescent

section CycleCirculation

/-- An edge current `J` on the directed 3-cycle (`k → k + 1`) is a potential
difference if there exists a vertex potential `φ` with `J k = φ k - φ (k + 1)`. -/
def IsPotentialDiff (J : Fin 3 → ℝ) : Prop :=
  ∃ φ : Fin 3 → ℝ, ∀ k : Fin 3, J k = φ k - φ (k + 1)

/-- Uniform circulation component `(∑ k, J k) / 3` of a 3-cycle current. -/
def uniformCirculation (J : Fin 3 → ℝ) : ℝ :=
  (∑ k : Fin 3, J k) / 3

/-- Potential-difference component `J k - (∑ j, J j) / 3` of a 3-cycle current. -/
def potentialPart (J : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  J k - uniformCirculation J

/-- Proved. An edge current on the directed 3-cycle is a potential difference if
and only if its cycle sum vanishes. -/
theorem isPotentialDiff_iff_sum_zero (J : Fin 3 → ℝ) :
    IsPotentialDiff J ↔ ∑ k : Fin 3, J k = 0 := by
  constructor
  · rintro ⟨φ, hφ⟩
    rw [Fin.sum_univ_three, hφ 0, hφ 1, hφ 2]
    have h01 : (0 : Fin 3) + 1 = 1 := by decide
    have h12 : (1 : Fin 3) + 1 = 2 := by decide
    have h20 : (2 : Fin 3) + 1 = 0 := by decide
    rw [h01, h12, h20]
    ring
  · intro hsum
    rw [Fin.sum_univ_three] at hsum
    refine ⟨![0, -J 0, -(J 0 + J 1)], fun k => ?_⟩
    fin_cases k
    · change J 0 = (0 : ℝ) - (-J 0)
      ring
    · change J 1 = -J 0 - -(J 0 + J 1)
      ring
    · change J 2 = -(J 0 + J 1) - 0
      linarith

/-- Proved. Subtracting the uniform circulation leaves a potential difference. -/
theorem potentialPart_isPotentialDiff (J : Fin 3 → ℝ) :
    IsPotentialDiff (potentialPart J) := by
  rw [isPotentialDiff_iff_sum_zero]
  unfold potentialPart uniformCirculation
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  ring

/-- Proved. Every 3-cycle current splits uniquely as a potential difference plus
the uniform circulation `(∑ k, J k) / 3` on every edge. -/
theorem cycle_split_unique (J : Fin 3 → ℝ) :
    IsPotentialDiff (potentialPart J) ∧
    (∀ k : Fin 3, J k = potentialPart J k + uniformCirculation J) ∧
    (∀ (g : Fin 3 → ℝ) (c : ℝ),
      IsPotentialDiff g → (∀ k : Fin 3, J k = g k + c) →
      g = potentialPart J ∧ c = uniformCirculation J) := by
  refine ⟨potentialPart_isPotentialDiff J, fun k => by unfold potentialPart; ring, ?_⟩
  intro g c hg hsplit
  have hgs : ∑ k : Fin 3, g k = 0 := (isPotentialDiff_iff_sum_zero g).mp hg
  have hsum : ∑ k : Fin 3, J k = (∑ k : Fin 3, g k) + 3 * c := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three, hsplit 0, hsplit 1, hsplit 2]
    ring
  have hc : c = uniformCirculation J := by
    unfold uniformCirculation
    linarith
  refine ⟨funext fun k => ?_, hc⟩
  unfold potentialPart
  linarith [hsplit k]

/-- Proved. Existence-and-uniqueness packaging of the 3-cycle decomposition into
a potential difference and a uniform circulation. -/
theorem cycle_split_existsUnique (J : Fin 3 → ℝ) :
    ∃! p : (Fin 3 → ℝ) × ℝ,
      IsPotentialDiff p.1 ∧ (∀ k : Fin 3, J k = p.1 k + p.2) := by
  obtain ⟨hpot, hsum, huniq⟩ := cycle_split_unique J
  refine ⟨(potentialPart J, uniformCirculation J), ⟨hpot, hsum⟩, ?_⟩
  rintro ⟨g, c⟩ ⟨hg, hgc⟩
  obtain ⟨rfl, rfl⟩ := huniq g c hg hgc
  rfl

/-- Proved. Any nonzero uniform circulation on the 3-cycle is not a potential
difference. -/
theorem nonzero_uniform_not_potentialDiff {c : ℝ} (hc : c ≠ 0) :
    ¬ IsPotentialDiff (fun _ : Fin 3 => c) := by
  rw [isPotentialDiff_iff_sum_zero, Fin.sum_univ_three]
  intro h
  exact hc (by linarith)

end CycleCirculation

/-- Proved. Side-by-side summary of the gradient and circulating parts:
1. Proportional selection raises mean payoff by the payoff variance divided by
   the current mean, strictly unless `f` is constant on the support of `x`.
2. On the open simplex, the replicator field is the gradient of the linear mean
   payoff potential in the simplex inner product.
3. On a directed 3-cycle, any edge current with nonzero cycle sum is not a
   potential difference and carries a unique nonzero uniform circulation that is
   itself not a potential difference. -/
theorem selection_gradient_vs_circulation {I : Type*} [Fintype I]
    {f : I → ℝ} (hf : ∀ i, 0 < f i) (x : ProbDist I) (hx : ∀ i, 0 < x.prob i)
    (J : Fin 3 → ℝ) (hJ : ∑ k : Fin 3, J k ≠ 0) :
    (wMean univ (selection hf x).prob f - wMean univ x.prob f =
      (∑ i : I, x.prob i * (f i - wMean univ x.prob f) ^ 2) / wMean univ x.prob f) ∧
    (0 < wMean univ (selection hf x).prob f - wMean univ x.prob f ↔
      ¬ ∃ c : ℝ, ∀ i : I, 0 < x.prob i → f i = c) ∧
    (∀ w : I → ℝ, ∑ i : I, w i = 0 →
      simplexInner x (replicatorField f x) w = ∑ i : I, f i * w i ∧
      HasDerivAt (fun s : ℝ => meanPotential f (fun i => x.prob i + s * w i))
        (simplexInner x (replicatorField f x) w) 0) ∧
    (¬ IsPotentialDiff J ∧
      uniformCirculation J ≠ 0 ∧
      ¬ IsPotentialDiff (fun _ : Fin 3 => uniformCirculation J)) := by
  have hc : uniformCirculation J ≠ 0 := by
    unfold uniformCirculation
    exact div_ne_zero hJ (by norm_num)
  refine ⟨selection_mean_gain hf x,
    selection_mean_gain_pos_iff hf x,
    fun w hw => replicatorField_is_gradient f x hx w hw,
    mt (isPotentialDiff_iff_sum_zero J).mp hJ,
    hc,
    nonzero_uniform_not_potentialDiff hc⟩

end Unification.SelectionGradient
