import Unification.CodeSelection
import Unification.GibbsClausius

/-!
# Descent and the cost of a code

Five results on finite state spaces, all for the relative entropy
`klDiv p q = ∑ p log (p / q)` of `FeedbackBound`.

1. A row-stochastic kernel with a strictly positive stationary distribution never
   raises the relative entropy to that distribution, so along the iterates of the
   kernel the relative entropy is antitone.
2. When the stationary distribution is the thermal equilibrium state of an energy
   function, the thermal energy scale times the relative entropy is the free energy
   of the current state minus the equilibrium free energy. A kernel that preserves
   the equilibrium state therefore never raises free energy.
3. Under proportional selection with positive payoffs, the logarithms of a type's
   payoff over the mean payoff, summed over the first `N` steps, equal the logarithm
   of its final share over its initial share. The total is at most the initial
   surprisal `-log x₀(i)`.
4. For code lengths `⌈-log₂ q(a)⌉`, the sum of `2 ^ (-length)` is at most one, and
   the expected length under `p` lies between `H₂(p) + KL₂(p‖q)` and that quantity
   plus one. The excess over the entropy is at least `KL₂(p‖q)`, which is zero
   exactly when `p = q`.
5. `descent_and_code_cost` states 1, 3 and 4 for one distribution `p` on one state
   space, with the stationary distribution serving as the code's model.

**THESIS.** Learning a code is descent in relative entropy. The distance still to
descend is the surprisal. A code fitted to the wrong statistics pays the remaining
relative entropy on every use.

What is not shown. No rate of descent is given, and the relative entropy need not
reach zero: the identity kernel is allowed. The selection step and the stochastic
kernel are separate dynamics. Selection is not linear in the distribution, and no
kernel is exhibited whose step equals the selection step. Item 4 bounds lengths
only. It does not construct a prefix-free code with these lengths, and it does not
assign a heat to the extra bits. No energy cost of forming the code is derived.
-/

noncomputable section
namespace Unification.DescentCodeCost

open Finset Landauer FeedbackBound WriteFluctuation
open Unification.CodeSelection Unification.Anthro.Price
open scoped BigOperators

/-! ### 1. Relative entropy falls under a stochastic map -/

section Kernel
variable {Ω : Type*} [Fintype Ω]

/-- One step of a row-stochastic kernel: `(p K)(y) = ∑ x, p(x) K(x, y)`. -/
def push (K : Ω → ProbDist Ω) (p : ProbDist Ω) : ProbDist Ω where
  prob y := ∑ x, p.prob x * (K x).prob y
  nonneg y := sum_nonneg fun x _ => mul_nonneg (p.nonneg x) ((K x).nonneg y)
  sum_eq_one := by
    calc ∑ y, ∑ x, p.prob x * (K x).prob y
        = ∑ x, ∑ y, p.prob x * (K x).prob y := sum_comm
      _ = ∑ x, p.prob x :=
        sum_congr rfl fun x _ => by rw [← mul_sum, (K x).sum_eq_one, mul_one]
      _ = 1 := p.sum_eq_one

private theorem weight_point (a b k t : ℝ) (ha : a ≠ 0) :
    a * k / b * (t / a) = t * k / b := by
  calc a * k / b * (t / a) = a / a * (t * k / b) := by ring
    _ = t * k / b := by rw [div_self ha, one_mul]

private theorem scale_point (a b k t L : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    b * (a * k / b * (t / a * L)) = k * (t * L) := by
  calc b * (a * k / b * (t / a * L)) = b / b * (a / a) * (k * (t * L)) := by ring
    _ = k * (t * L) := by rw [div_self hb, div_self ha, one_mul, one_mul]

/-- Proved. The convexity step at one target state: the reversed kernel
`s(x) K(x, y) / s(y)` averages the ratios `p(x) / s(x)` to the ratio after the step. -/
theorem push_term_le (K : Ω → ProbDist Ω) (p s : ProbDist Ω)
    (hs : ∀ x, 0 < s.prob x) (hstat : push K s = s) (y : Ω) :
    (push K p).prob y * Real.log ((push K p).prob y / s.prob y) ≤
      ∑ x, (K x).prob y * (p.prob x * Real.log (p.prob x / s.prob x)) := by
  have hy := hs y
  have hsum : ∑ x, s.prob x * (K x).prob y = s.prob y :=
    congrArg (fun r : ProbDist Ω => r.prob y) hstat
  have hmean : ∑ x, s.prob x * (K x).prob y / s.prob y * (p.prob x / s.prob x) =
      (push K p).prob y / s.prob y := by
    calc ∑ x, s.prob x * (K x).prob y / s.prob y * (p.prob x / s.prob x)
        = ∑ x, p.prob x * (K x).prob y / s.prob y :=
          sum_congr rfl fun x _ => weight_point _ _ _ _ (hs x).ne'
      _ = (∑ x, p.prob x * (K x).prob y) / s.prob y := (sum_div _ _ _).symm
      _ = (push K p).prob y / s.prob y := rfl
  have hJ := Real.convexOn_mul_log.map_sum_le (t := univ)
    (w := fun x => s.prob x * (K x).prob y / s.prob y)
    (p := fun x => p.prob x / s.prob x)
    (fun x _ => div_nonneg (mul_nonneg (s.nonneg x) ((K x).nonneg y)) hy.le)
    (by rw [← sum_div, hsum, div_self hy.ne'])
    (fun x _ => Set.mem_Ici.mpr (div_nonneg (p.nonneg x) (s.nonneg x)))
  simp only [smul_eq_mul] at hJ
  rw [hmean] at hJ
  have hscaled := mul_le_mul_of_nonneg_left hJ hy.le
  calc (push K p).prob y * Real.log ((push K p).prob y / s.prob y)
      = s.prob y * ((push K p).prob y / s.prob y *
          Real.log ((push K p).prob y / s.prob y)) := by
        rw [← mul_assoc, mul_comm (s.prob y), div_mul_cancel₀ _ hy.ne']
    _ ≤ s.prob y * ∑ x, s.prob x * (K x).prob y / s.prob y *
          (p.prob x / s.prob x * Real.log (p.prob x / s.prob x)) := hscaled
    _ = ∑ x, (K x).prob y * (p.prob x * Real.log (p.prob x / s.prob x)) := by
        rw [mul_sum]
        exact sum_congr rfl fun x _ => scale_point _ _ _ _ _ (hs x).ne' hy.ne'

/-- Proved. A row-stochastic kernel with a strictly positive stationary distribution
does not raise the relative entropy to that distribution. -/
theorem klDiv_push_le (K : Ω → ProbDist Ω) (p s : ProbDist Ω)
    (hs : ∀ x, 0 < s.prob x) (hstat : push K s = s) :
    klDiv (push K p) s ≤ klDiv p s := by
  calc klDiv (push K p) s
      = ∑ y, (push K p).prob y * Real.log ((push K p).prob y / s.prob y) := rfl
    _ ≤ ∑ y, ∑ x, (K x).prob y * (p.prob x * Real.log (p.prob x / s.prob x)) :=
        sum_le_sum fun y _ => push_term_le K p s hs hstat y
    _ = ∑ x, ∑ y, (K x).prob y * (p.prob x * Real.log (p.prob x / s.prob x)) := sum_comm
    _ = ∑ x, p.prob x * Real.log (p.prob x / s.prob x) :=
        sum_congr rfl fun x _ => by rw [← sum_mul, (K x).sum_eq_one, one_mul]
    _ = klDiv p s := rfl

/-- Proved. Along the iterates of the kernel the relative entropy to the stationary
distribution is antitone. -/
theorem klDiv_iterate_antitone (K : Ω → ProbDist Ω) (p s : ProbDist Ω)
    (hs : ∀ x, 0 < s.prob x) (hstat : push K s = s) :
    Antitone fun n => klDiv ((push K)^[n] p) s :=
  antitone_nat_of_succ_le fun n => by
    show klDiv ((push K)^[n + 1] p) s ≤ klDiv ((push K)^[n] p) s
    rw [Function.iterate_succ_apply']
    exact klDiv_push_le K _ s hs hstat

/-- Proved. The kernel that resamples from `s` at every state has `s` stationary and
sends every distribution to `s` in one step. So the hypotheses of `klDiv_push_le`
hold for every `s`, and the descent can be complete. -/
theorem push_const (s p : ProbDist Ω) : push (fun _ => s) p = s := by
  ext y
  show ∑ x, p.prob x * s.prob y = s.prob y
  rw [← sum_mul, p.sum_eq_one, one_mul]

end Kernel

/-! ### 2. Free-energy reading -/

section FreeEnergy
variable {Ω : Type*} [Fintype Ω] [Nonempty Ω] {bath : ThermalBath}

/-- Free energy of an arbitrary state: mean energy minus `kT` times its entropy. -/
def stateFreeEnergy (bath : ThermalBath) (E : Ω → ℝ) (p : ProbDist Ω) : ℝ :=
  GibbsClausius.stateEnergy p E - bath.kT * shannonEntropy p

/-- Proved. Every state has positive weight in the equilibrium distribution. -/
theorem equilibrium_pos (E : Ω → ℝ) (x : Ω) : 0 < (gibbs bath E).prob x :=
  div_pos (Real.exp_pos _) (partition_pos bath E)

/-- Proved. `kT` times the relative entropy to equilibrium is the free energy of the
state minus the equilibrium free energy. This rescales `GibbsClausius.klDiv_gibbs`. -/
theorem kT_mul_klDiv_equilibrium (p : ProbDist Ω) (E : Ω → ℝ) :
    bath.kT * klDiv p (gibbs bath E) =
      stateFreeEnergy bath E p - freeEnergy bath E := by
  have h : klDiv p (gibbs bath E) =
      -shannonEntropy p + GibbsClausius.stateEnergy p E / bath.kT +
        Real.log (partition bath E) := GibbsClausius.klDiv_gibbs p E
  have hU : GibbsClausius.stateEnergy p E / bath.kT * bath.kT =
      GibbsClausius.stateEnergy p E := div_mul_cancel₀ _ bath.kT_pos.ne'
  rw [h]
  unfold stateFreeEnergy freeEnergy
  linear_combination hU

/-- Proved. No state has less free energy than equilibrium. -/
theorem freeEnergy_le_stateFreeEnergy (p : ProbDist Ω) (E : Ω → ℝ) :
    freeEnergy bath E ≤ stateFreeEnergy bath E p := by
  have h0 : 0 ≤ klDiv p (gibbs bath E) := GibbsClausius.kl_gibbs_nonneg p E
  have h := mul_nonneg bath.kT_pos.le h0
  rw [kT_mul_klDiv_equilibrium] at h
  linarith

/-- Proved. A kernel that preserves the equilibrium state never raises free energy. -/
theorem stateFreeEnergy_push_le (K : Ω → ProbDist Ω) (E : Ω → ℝ)
    (hstat : push K (gibbs bath E) = gibbs bath E) (p : ProbDist Ω) :
    stateFreeEnergy bath E (push K p) ≤ stateFreeEnergy bath E p := by
  have h := mul_le_mul_of_nonneg_left
    (klDiv_push_le K p (gibbs bath E) (equilibrium_pos E) hstat) bath.kT_pos.le
  rw [kT_mul_klDiv_equilibrium, kT_mul_klDiv_equilibrium] at h
  linarith

/-- Proved. Along the iterates of such a kernel the free energy is antitone and stays
at or above the equilibrium value. -/
theorem stateFreeEnergy_iterate (K : Ω → ProbDist Ω) (E : Ω → ℝ)
    (hstat : push K (gibbs bath E) = gibbs bath E) (p : ProbDist Ω) :
    (Antitone fun n => stateFreeEnergy bath E ((push K)^[n] p)) ∧
      ∀ n, freeEnergy bath E ≤ stateFreeEnergy bath E ((push K)^[n] p) := by
  refine ⟨antitone_nat_of_succ_le fun n => ?_, fun n => freeEnergy_le_stateFreeEnergy _ E⟩
  show stateFreeEnergy bath E ((push K)^[n + 1] p) ≤ stateFreeEnergy bath E ((push K)^[n] p)
  rw [Function.iterate_succ_apply']
  exact stateFreeEnergy_push_le K E hstat _

end FreeEnergy

/-! ### 3. Surprisal budget for selection -/

section Selection
variable {I : Type*} [Fintype I] {f : I → ℝ} (hf : ∀ i, 0 < f i)

/-- Proved. A type present at the start is present after every step. -/
theorem iterate_prob_pos (x : ProbDist I) (i : I) (hi : 0 < x.prob i) (n : ℕ) :
    0 < ((selection hf)^[n] x).prob i := by
  induction n with
  | zero => exact hi
  | succ n ih =>
    rw [Function.iterate_succ_apply', selection_prob]
    exact div_pos (mul_pos ih (hf i)) (mean_pos hf _)

/-- Proved. The log advantages over the first `N` steps sum to the log of the
share gained. -/
theorem log_advantage_sum (x : ProbDist I) (i : I) (hi : 0 < x.prob i) (N : ℕ) :
    ∑ n ∈ range N, Real.log (f i / wMean univ ((selection hf)^[n] x).prob f) =
      Real.log (((selection hf)^[N] x).prob i / x.prob i) := by
  induction N with
  | zero =>
    rw [sum_range_zero]
    show 0 = Real.log (x.prob i / x.prob i)
    rw [div_self hi.ne', Real.log_one]
  | succ N ih =>
    have hN := iterate_prob_pos hf x i hi N
    have hm := mean_pos hf ((selection hf)^[N] x)
    rw [sum_range_succ, ih, Function.iterate_succ_apply', selection_prob,
      ← Real.log_mul (div_pos hN hi).ne' (div_pos (hf i) hm).ne']
    congr 1
    ring

/-- Proved. The total log advantage a type can accumulate is at most its initial
surprisal. -/
theorem log_advantage_le_surprisal (x : ProbDist I) (i : I) (hi : 0 < x.prob i) (N : ℕ) :
    ∑ n ∈ range N, Real.log (f i / wMean univ ((selection hf)^[n] x).prob f) ≤
      -Real.log (x.prob i) := by
  have hN := iterate_prob_pos hf x i hi N
  rw [log_advantage_sum hf x i hi N, Real.log_div hN.ne' hi.ne']
  have h := Real.log_nonpos hN.le (((selection hf)^[N] x).prob_le_one i)
  linarith

end Selection

/-! ### 4. A mismatched code costs the relative entropy -/

section Code
variable {X : Type*} [Fintype X]

/-- Code length `⌈-log₂ q(a)⌉` fitted to the model `q`. -/
def codeLength (q : ProbDist X) (a : X) : ℕ := ⌈-Real.logb 2 (q.prob a)⌉₊

/-- Expected length, under the source `p`, of the code fitted to `q`. -/
def expectedLength (p q : ProbDist X) : ℝ := ∑ a, p.prob a * (codeLength q a : ℝ)

/-- Relative entropy in bits. -/
def klBits (p q : ProbDist X) : ℝ := klDiv p q / Real.log 2

/-- Proved. Each length is at least the model's surprisal in bits. -/
theorem surprisal_le_codeLength (q : ProbDist X) (a : X) :
    -Real.logb 2 (q.prob a) ≤ (codeLength q a : ℝ) := Nat.le_ceil _

/-- Proved. Each length exceeds the model's surprisal by less than one bit. -/
theorem codeLength_lt (q : ProbDist X) (a : X) :
    (codeLength q a : ℝ) < -Real.logb 2 (q.prob a) + 1 := by
  have h : Real.logb 2 (q.prob a) ≤ 0 :=
    Real.logb_nonpos one_lt_two (q.nonneg a) (q.prob_le_one a)
  exact Nat.ceil_lt_add_one (by linarith)

/-- Proved. `2 ^ (-length)` is at most the model probability. -/
theorem two_zpow_neg_codeLength_le (q : ProbDist X) (hq : ∀ a, 0 < q.prob a) (a : X) :
    (2 : ℝ) ^ (-(codeLength q a : ℤ)) ≤ q.prob a := by
  have h1 : (2 : ℝ) ^ (-(codeLength q a : ℤ)) = (2 : ℝ) ^ (-(codeLength q a : ℝ)) := by
    rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
  rw [h1]
  calc (2 : ℝ) ^ (-(codeLength q a : ℝ)) ≤ (2 : ℝ) ^ Real.logb 2 (q.prob a) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two
          (by linarith [surprisal_le_codeLength q a])
    _ = q.prob a := Real.rpow_logb (by norm_num) (by norm_num) (hq a)

/-- Proved. The lengths satisfy the prefix-code sum bound, in the form used by
`MixtureKraft.kraft_inequality`. -/
theorem codeLength_sum_le_one (q : ProbDist X) (hq : ∀ a, 0 < q.prob a) :
    ∑ a, (2 : ℝ) ^ (-(codeLength q a : ℤ)) ≤ 1 :=
  (sum_le_sum fun a _ => two_zpow_neg_codeLength_le q hq a).trans_eq q.sum_eq_one

/-- Proved. Entropy plus relative entropy is the cross entropy. -/
theorem entropy_add_klDiv (p q : ProbDist X) (hq : ∀ a, 0 < q.prob a) :
    shannonEntropy p + klDiv p q = -∑ a, p.prob a * Real.log (q.prob a) := by
  have h : klDiv p q =
      ∑ a, (p.prob a * Real.log (p.prob a) - p.prob a * Real.log (q.prob a)) := by
    show ∑ a, p.prob a * Real.log (p.prob a / q.prob a) = _
    refine sum_congr rfl fun a _ => ?_
    by_cases h0 : p.prob a = 0
    · simp [h0]
    · rw [Real.log_div h0 (hq a).ne']
      ring
  rw [shannonEntropy_eq_neg_sum, h, sum_sub_distrib]
  ring

/-- Proved. In bits, entropy plus relative entropy is the mean model surprisal. -/
theorem entropyBits_add_klBits (p q : ProbDist X) (hq : ∀ a, 0 < q.prob a) :
    shannonEntropyBits p + klBits p q = ∑ a, p.prob a * (-Real.logb 2 (q.prob a)) := by
  unfold shannonEntropyBits klBits
  rw [← add_div, entropy_add_klDiv p q hq, neg_div, sum_div, ← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  show -(p.prob a * Real.log (q.prob a) / Real.log 2) =
    p.prob a * (-(Real.log (q.prob a) / Real.log 2))
  ring

/-- Proved. The expected length is at least the entropy plus the relative entropy. -/
theorem entropy_add_kl_le_expectedLength (p q : ProbDist X) (hq : ∀ a, 0 < q.prob a) :
    shannonEntropyBits p + klBits p q ≤ expectedLength p q := by
  rw [entropyBits_add_klBits p q hq]
  exact sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (surprisal_le_codeLength q a) (p.nonneg a)

/-- Proved. The expected length is less than the entropy plus the relative entropy
plus one bit. -/
theorem expectedLength_lt (p q : ProbDist X) (hq : ∀ a, 0 < q.prob a) :
    expectedLength p q < shannonEntropyBits p + klBits p q + 1 := by
  rw [entropyBits_add_klBits p q hq]
  obtain ⟨a0, ha0⟩ : ∃ a, 0 < p.prob a := by
    by_contra hne
    have hz : ∑ a, p.prob a = 0 := sum_eq_zero fun a _ =>
      le_antisymm (not_lt.mp fun h => hne ⟨a, h⟩) (p.nonneg a)
    rw [p.sum_eq_one] at hz
    exact one_ne_zero hz
  have h1 : ∑ a, p.prob a * (codeLength q a : ℝ) <
      ∑ a, p.prob a * (-Real.logb 2 (q.prob a) + 1) :=
    sum_lt_sum
      (fun a _ => mul_le_mul_of_nonneg_left (codeLength_lt q a).le (p.nonneg a))
      ⟨a0, mem_univ a0, mul_lt_mul_of_pos_left (codeLength_lt q a0) ha0⟩
  have h2 : ∑ a, p.prob a * (-Real.logb 2 (q.prob a) + 1) =
      ∑ a, p.prob a * (-Real.logb 2 (q.prob a)) + 1 := by
    calc ∑ a, p.prob a * (-Real.logb 2 (q.prob a) + 1)
        = ∑ a, (p.prob a * (-Real.logb 2 (q.prob a)) + p.prob a) :=
          sum_congr rfl fun a _ => by ring
      _ = ∑ a, p.prob a * (-Real.logb 2 (q.prob a)) + 1 := by
          rw [sum_add_distrib, p.sum_eq_one]
  unfold expectedLength
  linarith

/-- Proved. Relative entropy in bits is nonnegative. -/
theorem klBits_nonneg (p q : ProbDist X) (hq : ∀ a, 0 < q.prob a) : 0 ≤ klBits p q :=
  div_nonneg (klDiv_nonneg fun a ha => absurd ha (hq a).ne') (Real.log_pos one_lt_two).le

/-- Proved. Relative entropy in bits vanishes exactly when the model is the source.
This is `FeedbackBound.klDiv_eq_zero_iff` for a positive model. -/
theorem klBits_eq_zero_iff (p q : ProbDist X) (hq : ∀ a, 0 < q.prob a) :
    klBits p q = 0 ↔ p = q := by
  have hiff : klDiv p q = 0 ↔ p = q :=
    klDiv_eq_zero_iff fun a ha => absurd ha (hq a).ne'
  unfold klBits
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact hiff.mp h
    · exact absurd h (Real.log_pos one_lt_two).ne'
  · exact fun h => Or.inl (hiff.mpr h)

/-- Proved. The excess of the expected length over the entropy is at least the
relative entropy, and less than the relative entropy plus one bit. -/
theorem excess_length_bracket (p q : ProbDist X) (hq : ∀ a, 0 < q.prob a) :
    klBits p q ≤ expectedLength p q - shannonEntropyBits p ∧
      expectedLength p q - shannonEntropyBits p < klBits p q + 1 := by
  have h1 := entropy_add_kl_le_expectedLength p q hq
  have h2 := expectedLength_lt p q hq
  constructor <;> linarith

/-- Proved. If the fitted code attains the entropy then the model is the source. -/
theorem eq_of_expectedLength_eq_entropy (p q : ProbDist X) (hq : ∀ a, 0 < q.prob a)
    (h : expectedLength p q = shannonEntropyBits p) : p = q := by
  have h1 := (excess_length_bracket p q hq).1
  have h0 := klBits_nonneg p q hq
  exact (klBits_eq_zero_iff p q hq).mp (by linarith)

end Code

/-! ### 5. Closing theorem -/

/-- Proved. One distribution `p` on one finite state space, read three ways.
A kernel with positive stationary distribution `s` does not raise the relative
entropy of `p` to `s`. Under selection with positive payoffs, the cumulative log
advantage of a type present in `p` is at most its initial surprisal. A code fitted
to `s` and used on `p` pays at least `klBits p s` bits per symbol above the entropy,
and that lower bound does not rise when the kernel acts. -/
theorem descent_and_code_cost {Ω : Type*} [Fintype Ω]
    (K : Ω → ProbDist Ω) (p s : ProbDist Ω) (hs : ∀ x, 0 < s.prob x)
    (hstat : push K s = s) {f : Ω → ℝ} (hf : ∀ i, 0 < f i)
    (i : Ω) (hi : 0 < p.prob i) (N : ℕ) :
    klDiv (push K p) s ≤ klDiv p s ∧
    ∑ n ∈ range N, Real.log (f i / wMean univ ((selection hf)^[n] p).prob f) ≤
      -Real.log (p.prob i) ∧
    klBits p s ≤ expectedLength p s - shannonEntropyBits p ∧
    klBits (push K p) s ≤ klBits p s :=
  ⟨klDiv_push_le K p s hs hstat, log_advantage_le_surprisal hf p i hi N,
    (excess_length_bracket p s hs).1,
    div_le_div_of_nonneg_right (klDiv_push_le K p s hs hstat) (Real.log_pos one_lt_two).le⟩

end Unification.DescentCodeCost
