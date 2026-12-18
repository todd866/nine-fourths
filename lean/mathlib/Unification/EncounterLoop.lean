import Unification.ArrayExchange

/-!
# A bit kept by its own use

One address holds one bit, read as an action: keep the present surroundings (`true`) or
redraw them (`false`). The surroundings are in one of two worlds, and the world switches
between rounds with probability `k`. In world `x` keeping succeeds with probability `u x` and
redrawing with probability `v x`. At a visit a fair action is sometimes tried; a tried action
writes itself on success and its opposite on failure. Otherwise the visit is used: the action
the bit prescribes is taken.

In the open law a used visit writes nothing, so what the bit holds never affects whether it is
kept. In the closed law a used visit keeps the bit on success and flips it on failure, which is
the array kick of the failure, `ArrayExchange.bitKick` (`used_write`). The probability that a
bit is kept is computed from these write rules, not assumed (`stay_open_true` and the three
statements after it).

* Raising the success of both actions by the same amount leaves the open law unchanged and
  raises the probability that either value is kept in the closed law (`stay_open_shift`,
  `stay_closed_shift`). Closing costs exactly the failure rate of the bit's own action
  (`closed_cost`).
* For joint weights on world and bit with one half on each world, one round is an exact affine
  law for the two conditional mean signs, at every round (`step_fair`, `mean_step`). A
  stationary state therefore satisfies two balance equations, derived here from the write rules
  (`open_balance`, `closed_balance`).
* The closed law has the open law's form, with relaxation rate `relax a c` in place of `a` and
  the drives divided by it, when both actions together succeed equally often in the two worlds
  (`closed_shape`). When they do not, no common rate gives that form (`closed_no_shape`).
* When nothing is tried and both actions always succeed, the relaxation rate is zero and every
  common value of the bit is stationary (`closed_unpinned`): which record stays is then not
  fixed by the law.

No heat is assigned to a write here; the transition probabilities do not fix it.
-/

namespace Unification.EncounterLoop

open ArrayExchange

noncomputable section

/-- The bit held after one visit. `trial` says whether a fair action was tried, `act` is the
tried action, and `ok` says whether the action taken succeeded. A tried action writes itself on
success and its opposite on failure, whatever was held. On a used visit the closed law applies
the array kick of the failure to the held bit, and the open law leaves it. -/
def write (closed held trial act ok : Bool) : Bool :=
  if trial then (if ok then act else !act)
  else if closed then bitKick (!ok) held else held

/-- The action taken at a visit: the tried action, or the held bit when the visit is used. -/
def taken (held trial act : Bool) : Bool := if trial then act else held

/-- Weight of one visit outcome. A fair action is tried with probability `a`, and the tried
action is `act` with probability one half; on a used visit `act` is an unused draw of the same
weight. The action taken succeeds with probability `u` when it is `true` and `v` when it is
`false`. -/
def outcome (a u v : ℝ) (held trial act ok : Bool) : ℝ :=
  (if trial then a else 1 - a) * (1 / 2) *
    (if ok then (if taken held trial act then u else v)
      else 1 - (if taken held trial act then u else v))

/-- Probability that one encounter leaves the held bit unchanged. The address is visited with
probability `w`, and an unvisited address keeps its bit. -/
def stay (closed : Bool) (a w u v : ℝ) (held : Bool) : ℝ :=
  (1 - w) + w * ∑ trial : Bool, ∑ act : Bool, ∑ ok : Bool,
    outcome a u v held trial act ok * (if write closed held trial act ok = held then 1 else 0)

/-- Open law, held `true`: a used visit always keeps it, a trial rewrites it to `true` with
probability `(u + 1 - v) / 2`. -/
theorem stay_open_true (a w u v : ℝ) :
    stay false a w u v true = 1 - w + w * (1 - a + a * ((u + 1 - v) / 2)) := by
  simp only [stay, outcome, write, taken, Fintype.sum_bool, Bool.not_true, Bool.not_false,
    ↓reduceIte, Bool.false_eq_true]
  ring

/-- Open law, held `false`: a trial rewrites it to `false` with probability `(1 - u + v) / 2`. -/
theorem stay_open_false (a w u v : ℝ) :
    stay false a w u v false = 1 - w + w * (1 - a + a * ((1 - u + v) / 2)) := by
  simp only [stay, outcome, write, taken, Fintype.sum_bool, Bool.not_true, Bool.not_false,
    ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
  ring

/-- Closed law, held `true`: a used visit keeps it exactly when keeping succeeds. -/
theorem stay_closed_true (a w u v : ℝ) :
    stay true a w u v true = 1 - w + w * ((1 - a) * u + a * ((u + 1 - v) / 2)) := by
  simp only [stay, outcome, write, taken, bitKick, Fintype.sum_bool, Bool.not_true,
    Bool.not_false, ↓reduceIte, Bool.false_eq_true, Equiv.swap_self,
    Equiv.refl_apply, Equiv.swap_apply_right]
  ring

/-- Closed law, held `false`: a used visit keeps it exactly when redrawing succeeds. -/
theorem stay_closed_false (a w u v : ℝ) :
    stay true a w u v false = 1 - w + w * ((1 - a) * v + a * ((1 - u + v) / 2)) := by
  simp only [stay, outcome, write, taken, bitKick, Fintype.sum_bool, Bool.not_true,
    Bool.not_false, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
    Equiv.swap_apply_left]
  ring

/-- A used visit of the closed law is the array kick of the failure. -/
theorem used_write (held act ok : Bool) : write true held false act ok = bitKick (!ok) held := by
  simp [write]

/-- A used visit of the closed law keeps the held bit exactly when the action it prescribes
succeeds. -/
theorem used_write_iff (held act ok : Bool) : write true held false act ok = held ↔ ok = true := by
  cases held <;> cases ok <;> simp [write, bitKick]

/-- A tried action writes the same bit whatever was held. -/
theorem tried_write (closed held held' act ok : Bool) :
    write closed held true act ok = write closed held' true act ok := by
  simp [write]

/-- Raising the success of both actions by `t` leaves every keep probability of the open law
unchanged. -/
theorem stay_open_shift (a w u v t : ℝ) (b : Bool) :
    stay false a w (u + t) (v + t) b = stay false a w u v b := by
  cases b <;> simp only [stay_open_true, stay_open_false] <;> ring

/-- Raising the success of both actions by `t` raises the probability that either value is
kept in the closed law by `(1 - a) w t`: the held bit is kept by the success of its own action. -/
theorem stay_closed_shift (a w u v t : ℝ) (b : Bool) :
    stay true a w (u + t) (v + t) b = stay true a w u v b + (1 - a) * w * t := by
  cases b <;> simp only [stay_closed_true, stay_closed_false] <;> ring

/-- Closing the law lowers the keep probability of the held bit by the used-visit weight times
the failure rate of the action that bit prescribes. -/
theorem closed_cost (a w u v : ℝ) (b : Bool) :
    stay true a w u v b = stay false a w u v b - (1 - a) * w * (1 - if b then u else v) := by
  cases b <;> simp [stay_closed_true, stay_closed_false, stay_open_true, stay_open_false] <;> ring

/-- Joint weights on world and held bit after one round. In world `y` the held bit `c` is
unchanged by the encounter with probability `s y c`; then the world switches with probability
`k`. -/
def step (s : Bool → Bool → ℝ) (k : ℝ) (p : Bool → Bool → ℝ) (x b : Bool) : ℝ :=
  (1 - k) * (p x b * s x b + p x (!b) * (1 - s x (!b))) +
    k * (p (!x) b * s (!x) b + p (!x) (!b) * (1 - s (!x) (!b)))

/-- Each world carries total weight one half. -/
def Fair (p : Bool → Bool → ℝ) : Prop := ∀ x, p x true + p x false = 1 / 2

/-- Conditional mean sign of the held bit in world `x`, with `+1` for keep and `-1` for redraw,
when the world carries weight one half. -/
def mean (p : Bool → Bool → ℝ) (x : Bool) : ℝ := 2 * (p x true - p x false)

/-- The conditional mean sign after one encounter in world `x`, from conditional mean `μ`. -/
def push (s : Bool → Bool → ℝ) (x : Bool) (μ : ℝ) : ℝ :=
  (s x true + s x false - 1) * μ + (s x true - s x false)

/-- A round keeps one half on each world. -/
theorem step_fair (s : Bool → Bool → ℝ) (k : ℝ) (p : Bool → Bool → ℝ) (hp : Fair p) :
    Fair (step s k p) := by
  intro x
  have h1 := hp x
  have h2 := hp (!x)
  simp only [step, Bool.not_true, Bool.not_false]
  linear_combination (1 - k) * h1 + k * h2

/-- At every round the conditional mean in world `x` is the encounter's affine law in `x`,
mixed with the same law in the other world by the switch probability. -/
theorem mean_step (s : Bool → Bool → ℝ) (k : ℝ) (p : Bool → Bool → ℝ) (hp : Fair p) (x : Bool) :
    mean (step s k p) x = (1 - k) * push s x (mean p x) + k * push s (!x) (mean p (!x)) := by
  have h1 := hp x
  have h2 := hp (!x)
  simp only [mean, push, step, Bool.not_true, Bool.not_false]
  linear_combination (1 - k) * 2 * (s x true - s x false) * h1 +
    k * 2 * (s (!x) true - s (!x) false) * h2

/-- At a stationary state the conditional means are a fixed point of that law. -/
theorem stationary_means (s : Bool → Bool → ℝ) (k : ℝ) (p : Bool → Bool → ℝ) (hp : Fair p)
    (fix : step s k p = p) (x : Bool) :
    mean p x = (1 - k) * push s x (mean p x) + k * push s (!x) (mean p (!x)) := by
  have h := mean_step s k p hp x
  rwa [fix] at h

/-- Keep probabilities of the open law in each world. -/
def openStay (a w : ℝ) (u v : Bool → ℝ) (x b : Bool) : ℝ := stay false a w (u x) (v x) b

/-- Keep probabilities of the closed law in each world. -/
def closedStay (a w : ℝ) (u v : Bool → ℝ) (x b : Bool) : ℝ := stay true a w (u x) (v x) b

/-- Rate at which the closed law relaxes per visit, when the two success rates add to `1 + c`. -/
def relax (a c : ℝ) : ℝ := 1 - (1 - a) * c

/-- Open law: the mean relaxes at rate `a` per visit towards the trial drive `u - v`. -/
theorem push_open (a w : ℝ) (u v : Bool → ℝ) (x : Bool) (μ : ℝ) :
    push (openStay a w u v) x μ = (1 - a * w) * μ + a * w * (u x - v x) := by
  simp only [push, openStay, stay_open_true, stay_open_false]
  ring

/-- Closed law: the mean relaxes at rate `relax a (u + v - 1)` per visit, and the drive is
`w (u - v)`. -/
theorem push_closed (a w : ℝ) (u v : Bool → ℝ) (x : Bool) (μ : ℝ) :
    push (closedStay a w u v) x μ = (1 - relax a (u x + v x - 1) * w) * μ + w * (u x - v x) := by
  simp only [push, closedStay, stay_closed_true, stay_closed_false, relax]
  ring

/-- A visit that is always used (`a = 0`, `w = 1`) maps the mean `μ` to
`(u + v - 1) μ + (u - v)`. -/
theorem push_used (u v : Bool → ℝ) (x : Bool) (μ : ℝ) :
    push (closedStay 0 1 u v) x μ = (u x + v x - 1) * μ + (u x - v x) := by
  rw [push_closed]
  simp only [relax]
  ring

/-- Stationary open law: the two balance equations, with each world's drive `u - v`. -/
theorem open_balance (a w k : ℝ) (u v : Bool → ℝ) (p : Bool → Bool → ℝ) (hp : Fair p)
    (fix : step (openStay a w u v) k p = p) :
    mean p false = (1 - k) * ((1 - a * w) * mean p false + a * w * (u false - v false)) +
        k * ((1 - a * w) * mean p true + a * w * (u true - v true)) ∧
    mean p true = (1 - k) * ((1 - a * w) * mean p true + a * w * (u true - v true)) +
        k * ((1 - a * w) * mean p false + a * w * (u false - v false)) := by
  have h0 := stationary_means _ k p hp fix false
  have h1 := stationary_means _ k p hp fix true
  simp only [push_open, Bool.not_false, Bool.not_true] at h0 h1
  exact ⟨h0, h1⟩

/-- When both actions together succeed equally often in the two worlds, the closed law has the
open law's form with rate `relax a c` in place of `a` and each drive divided by it. -/
theorem closed_shape (a w c : ℝ) (u v : Bool → ℝ) (hc : ∀ x, u x + v x - 1 = c)
    (hg : relax a c ≠ 0) (x : Bool) (μ : ℝ) :
    push (closedStay a w u v) x μ =
      (1 - relax a c * w) * μ + relax a c * w * ((u x - v x) / relax a c) := by
  rw [push_closed, hc x]
  congr 1
  field_simp

/-- Stationary closed law with a common `c`: the same two balance equations, with rate
`relax a c` and drives `(u - v) / relax a c`. -/
theorem closed_balance (a w k c : ℝ) (u v : Bool → ℝ) (hc : ∀ x, u x + v x - 1 = c)
    (hg : relax a c ≠ 0) (p : Bool → Bool → ℝ) (hp : Fair p)
    (fix : step (closedStay a w u v) k p = p) :
    mean p false = (1 - k) * ((1 - relax a c * w) * mean p false +
          relax a c * w * ((u false - v false) / relax a c)) +
        k * ((1 - relax a c * w) * mean p true +
          relax a c * w * ((u true - v true) / relax a c)) ∧
    mean p true = (1 - k) * ((1 - relax a c * w) * mean p true +
          relax a c * w * ((u true - v true) / relax a c)) +
        k * ((1 - relax a c * w) * mean p false +
          relax a c * w * ((u false - v false) / relax a c)) := by
  have h0 := stationary_means _ k p hp fix false
  have h1 := stationary_means _ k p hp fix true
  simp only [closed_shape a w c u v hc hg, Bool.not_false, Bool.not_true] at h0 h1
  exact ⟨h0, h1⟩

/-- When the two worlds relax at different rates, no single rate `b` and drives `D`, `E` give
the closed law the open law's form in both worlds. -/
theorem closed_no_shape (a w : ℝ) (u v : Bool → ℝ) (hw : w ≠ 0)
    (differ : relax a (u false + v false - 1) ≠ relax a (u true + v true - 1)) :
    ¬ ∃ b D E : ℝ, ∀ μ : ℝ,
      push (closedStay a w u v) false μ = (1 - b * w) * μ + b * w * D ∧
      push (closedStay a w u v) true μ = (1 - b * w) * μ + b * w * E := by
  rintro ⟨b, D, E, h⟩
  obtain ⟨f0, t0⟩ := h 0
  obtain ⟨f1, t1⟩ := h 1
  rw [push_closed] at f0 f1 t0 t1
  have ef : relax a (u false + v false - 1) * w = b * w := by linear_combination f0 - f1
  have et : relax a (u true + v true - 1) * w = b * w := by linear_combination t0 - t1
  exact differ ((mul_right_cancel₀ hw ef).trans (mul_right_cancel₀ hw et).symm)

/-- When nothing is tried and both actions always succeed, the relaxation rate is zero. -/
theorem relax_unpinned : relax 0 (1 + 1 - 1) = 0 := by
  norm_num [relax]

/-- When nothing is tried and both actions always succeed, two stationary states with one half
on each world have different conditional means. -/
theorem closed_unpinned (w k : ℝ) :
    ∃ p q : Bool → Bool → ℝ, Fair p ∧ Fair q ∧
      step (closedStay 0 w (fun _ => 1) (fun _ => 1)) k p = p ∧
      step (closedStay 0 w (fun _ => 1) (fun _ => 1)) k q = q ∧
      mean p false ≠ mean q false := by
  have one : ∀ x b, closedStay 0 w (fun _ => 1) (fun _ => 1) x b = 1 := by
    intro x b
    cases b <;> simp only [closedStay, stay_closed_true, stay_closed_false] <;> ring
  refine ⟨fun _ b => if b then 1 / 2 else 0, fun _ _ => 1 / 4, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    norm_num
  · intro x
    norm_num
  · funext x b
    simp only [step, one]
    cases b
    · simp
    · simp
      ring
  · funext x b
    simp only [step, one]
    ring
  · norm_num [mean]

/-- In a world that does not switch, a fixed point of the open law is the trial drive. -/
theorem open_fixed (a w : ℝ) (u v : Bool → ℝ) (x : Bool) (m : ℝ) (ha : 0 < a) (hw : 0 < w)
    (hm : push (openStay a w u v) x m = m) : m = u x - v x := by
  rw [push_open] at hm
  have h : a * w * (u x - v x - m) = 0 := by linear_combination hm
  have := (mul_eq_zero.mp h).resolve_left (ne_of_gt (mul_pos ha hw))
  linarith

/-- In a world that does not switch, a fixed point of the closed law times the relaxation rate
is the drive. -/
theorem closed_fixed (a w : ℝ) (u v : Bool → ℝ) (x : Bool) (n : ℝ) (hw : 0 < w)
    (hn : push (closedStay a w u v) x n = n) : relax a (u x + v x - 1) * n = u x - v x := by
  rw [push_closed] at hn
  have h : w * (u x - v x - relax a (u x + v x - 1) * n) = 0 := by linear_combination hn
  have := (mul_eq_zero.mp h).resolve_left (ne_of_gt hw)
  linarith

/-- In a world that does not switch, when both actions together succeed at least half the time,
used visits of the closed law return at least as much over a fair action as those of the open
law, each at its fixed point. The return is `(1 - a) m (u - v) / 2`. -/
theorem closing_pays_still (a w : ℝ) (u v : Bool → ℝ) (x : Bool) (m n : ℝ) (ha : 0 < a)
    (ha1 : a ≤ 1) (hw : 0 < w) (hc0 : 0 ≤ u x + v x - 1) (hc1 : u x + v x - 1 ≤ 1)
    (hm : push (openStay a w u v) x m = m) (hn : push (closedStay a w u v) x n = n) :
    (1 - a) * m * (u x - v x) / 2 ≤ (1 - a) * n * (u x - v x) / 2 := by
  have hmd := open_fixed a w u v x m ha hw hm
  have hnd := closed_fixed a w u v x n hw hn
  have g1 : relax a (u x + v x - 1) ≤ 1 := by
    simp only [relax]; nlinarith
  have g0 : 0 ≤ relax a (u x + v x - 1) := by
    simp only [relax]; nlinarith
  have key : 0 ≤ (1 - a) * relax a (u x + v x - 1) * (1 - relax a (u x + v x - 1)) * n ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) g0) (by linarith)) (sq_nonneg n)
  rw [hmd, ← hnd]
  nlinarith [key]

/-- The contrast denominator is positive when the partner switches at most half the time. -/
theorem den_pos (r w k : ℝ) (hr : 0 < r * w) (hk0 : 0 ≤ k) (hk1 : k ≤ 1 / 2) :
    0 < 2 * k + (1 - 2 * k) * (r * w) := by
  have h1 : 0 ≤ (1 - 2 * k) * (r * w) := mul_nonneg (by linarith) hr.le
  rcases hk0.eq_or_lt with h | h
  · rw [← h]
    linarith
  · linarith

/-- The two balance equations, at relaxation rate `r` and drives `d`, `e`, determine both
conditional means when the partner switches at most half the time. -/
theorem balance_solve (r w k d e m n : ℝ) (hr : 0 < r * w) (hk0 : 0 ≤ k) (hk1 : k ≤ 1 / 2)
    (left : m = (1 - k) * ((1 - r * w) * m + r * w * d) + k * ((1 - r * w) * n + r * w * e))
    (right : n = (1 - k) * ((1 - r * w) * n + r * w * e) + k * ((1 - r * w) * m + r * w * d)) :
    m = (d + e) / 2 + (1 - 2 * k) * (r * w) * (d - e) / (2 * (2 * k + (1 - 2 * k) * (r * w))) ∧
    n = (d + e) / 2 - (1 - 2 * k) * (r * w) * (d - e) / (2 * (2 * k + (1 - 2 * k) * (r * w))) := by
  have den := den_pos r w k hr hk0 hk1
  have sum : r * w * (m + n - (d + e)) = 0 := by linear_combination left + right
  have hs : m + n = d + e := by
    have := (mul_eq_zero.mp sum).resolve_left (ne_of_gt hr)
    linarith
  have diff : (2 * k + (1 - 2 * k) * (r * w)) * (m - n) = (1 - 2 * k) * (r * w) * (d - e) := by
    linear_combination left - right
  have hd : m - n = (1 - 2 * k) * (r * w) * (d - e) / (2 * k + (1 - 2 * k) * (r * w)) := by
    rw [eq_div_iff (ne_of_gt den)]
    linear_combination diff
  constructor
  · have : m = ((m + n) + (m - n)) / 2 := by ring
    rw [this, hs, hd]
    field_simp
  · have : n = ((m + n) - (m - n)) / 2 := by ring
    rw [this, hs, hd]
    field_simp

/-- Both worlds relax at the closed rate `g` with drives divided by `g`, against the open rate
`a`. With `0 < a ≤ 1`, `0 < g ≤ 1` and a partner that switches at most half the time, the
closed means paired with the drives return at least as much as the open ones. -/
theorem closing_pays_paired (a g w k d e m n m' n' : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hg : 0 < g) (hg1 : g ≤ 1) (hw : 0 < w) (hk0 : 0 ≤ k) (hk1 : k ≤ 1 / 2)
    (lo : m = (1 - k) * ((1 - a * w) * m + a * w * d) + k * ((1 - a * w) * n + a * w * e))
    (ro : n = (1 - k) * ((1 - a * w) * n + a * w * e) + k * ((1 - a * w) * m + a * w * d))
    (lc : m' = (1 - k) * ((1 - g * w) * m' + g * w * (d / g)) +
      k * ((1 - g * w) * n' + g * w * (e / g)))
    (rc : n' = (1 - k) * ((1 - g * w) * n' + g * w * (e / g)) +
      k * ((1 - g * w) * m' + g * w * (d / g))) :
    m * d + n * e ≤ m' * d + n' * e := by
  obtain ⟨hm, hn⟩ := balance_solve a w k d e m n (mul_pos ha hw) hk0 hk1 lo ro
  obtain ⟨hm', hn'⟩ := balance_solve g w k (d / g) (e / g) m' n' (mul_pos hg hw) hk0 hk1 lc rc
  have Da := den_pos a w k (mul_pos ha hw) hk0 hk1
  have Dg := den_pos g w k (mul_pos hg hw) hk0 hk1
  have key : (m' * d + n' * e) - (m * d + n * e) =
      (d + e) ^ 2 * (1 - g) / (2 * g) +
        (d - e) ^ 2 * ((1 - 2 * k) * w) * (2 * k * (1 - a) + (1 - 2 * k) * (a * w) * (1 - g)) /
          (2 * (2 * k + (1 - 2 * k) * (g * w)) * (2 * k + (1 - 2 * k) * (a * w))) := by
    rw [hm, hn, hm', hn']
    have h3 := hg.ne'
    generalize hA : 2 * k + (1 - 2 * k) * (a * w) = A at Da ⊢
    generalize hB : 2 * k + (1 - 2 * k) * (g * w) = B at Dg ⊢
    have h1 := Da.ne'
    have h2 := Dg.ne'
    field_simp
    rw [← hA, ← hB]
    ring
  have t1 : 0 ≤ (d + e) ^ 2 * (1 - g) / (2 * g) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith)
  have t2 : 0 ≤ (d - e) ^ 2 * ((1 - 2 * k) * w) * (2 * k * (1 - a) + (1 - 2 * k) * (a * w) * (1 - g)) /
      (2 * (2 * k + (1 - 2 * k) * (g * w)) * (2 * k + (1 - 2 * k) * (a * w))) := by
    apply div_nonneg
    · apply mul_nonneg
      · exact mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith) hw.le)
      · have : 0 ≤ (1 - 2 * k) * (a * w) * (1 - g) :=
          mul_nonneg (mul_nonneg (by linarith) (mul_pos ha hw).le) (by linarith)
        nlinarith
    · positivity
  linarith


/-- For `0 ≤ k ≤ 1/2` and positive `x`, `y`, the combination `k x + (1 - 2k) y` is positive. -/
theorem mix_pos (k x y : ℝ) (hk0 : 0 ≤ k) (hk1 : k ≤ 1 / 2) (hx : 0 < x) (hy : 0 < y) :
    0 < k * x + (1 - 2 * k) * y := by
  have h1 : 0 ≤ (1 - 2 * k) * y := mul_nonneg (by linarith) hy.le
  rcases hk0.eq_or_lt with h | h
  · rw [← h]
    linarith
  · nlinarith

/-- The stationary return of the closed rule when the two worlds relax at their own rates
`g₁ w` and `g₂ w`, each world's drive being divided by its own rate. -/
theorem return_closed (g₁ g₂ w k d e m n : ℝ) (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0) (hw : 0 < w)
    (left : m = (1 - k) * ((1 - g₁ * w) * m + g₁ * w * (d / g₁)) +
      k * ((1 - g₂ * w) * n + g₂ * w * (e / g₂)))
    (right : n = (1 - k) * ((1 - g₂ * w) * n + g₂ * w * (e / g₂)) +
      k * ((1 - g₁ * w) * m + g₁ * w * (d / g₁))) :
    (k * (g₁ + g₂) + (1 - 2 * k) * (w * g₁ * g₂)) * (m * d + n * e) =
      k * (d + e) ^ 2 + (1 - 2 * k) * (w * (g₂ * d ^ 2 + g₁ * e ^ 2)) := by
  have h₁ : g₁ * w * (d / g₁) = w * d := by field_simp
  have h₂ : g₂ * w * (e / g₂) = w * e := by field_simp
  rw [h₁, h₂] at left right
  have key : w * ((k * (g₁ + g₂) + (1 - 2 * k) * (w * g₁ * g₂)) * (m * d + n * e)) =
      w * (k * (d + e) ^ 2 + (1 - 2 * k) * (w * (g₂ * d ^ 2 + g₁ * e ^ 2))) := by
    linear_combination (d * (g₂ * w * (left - right) +
      (2 * k + (1 - 2 * k) * (g₂ * w)) * (left + right)) +
      e * ((2 * k + (1 - 2 * k) * (g₁ * w)) * (left + right) -
      g₁ * w * (left - right))) / 2
  exact mul_left_cancel₀ hw.ne' key

/-- The stationary return of the open rule, at the common rate `a w`. -/
theorem return_open (a w k d e m n : ℝ) (hr : 0 < a * w)
    (left : m = (1 - k) * ((1 - a * w) * m + a * w * d) + k * ((1 - a * w) * n + a * w * e))
    (right : n = (1 - k) * ((1 - a * w) * n + a * w * e) + k * ((1 - a * w) * m + a * w * d)) :
    (k * 2 + (1 - 2 * k) * (a * w)) * (m * d + n * e) =
      k * (d + e) ^ 2 + (1 - 2 * k) * (a * w * (d ^ 2 + e ^ 2)) := by
  have key : (a * w) * ((k * 2 + (1 - 2 * k) * (a * w)) * (m * d + n * e)) =
      (a * w) * (k * (d + e) ^ 2 + (1 - 2 * k) * (a * w * (d ^ 2 + e ^ 2))) := by
    linear_combination (d * (a * w * (left - right) +
      (2 * k + (1 - 2 * k) * (a * w)) * (left + right)) +
      e * ((2 * k + (1 - 2 * k) * (a * w)) * (left + right) -
      a * w * (left - right))) / 2
  exact mul_left_cancel₀ hr.ne' key

/-- Closing the loop pays even when the two worlds relax at different rates. The partner
switches at most half the time, and each world's closed rate lies in `(0, 1]`. The open
rule's rate `a` need not lie below them. -/
theorem closing_pays (a g₁ g₂ w k d e m n m' n' : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hg₁ : 0 < g₁) (hg₁1 : g₁ ≤ 1) (hg₂ : 0 < g₂) (hg₂1 : g₂ ≤ 1) (hw : 0 < w)
    (hk0 : 0 ≤ k) (hk1 : k ≤ 1 / 2)
    (lo : m = (1 - k) * ((1 - a * w) * m + a * w * d) + k * ((1 - a * w) * n + a * w * e))
    (ro : n = (1 - k) * ((1 - a * w) * n + a * w * e) + k * ((1 - a * w) * m + a * w * d))
    (lc : m' = (1 - k) * ((1 - g₁ * w) * m' + g₁ * w * (d / g₁)) +
      k * ((1 - g₂ * w) * n' + g₂ * w * (e / g₂)))
    (rc : n' = (1 - k) * ((1 - g₂ * w) * n' + g₂ * w * (e / g₂)) +
      k * ((1 - g₁ * w) * m' + g₁ * w * (d / g₁))) :
    m * d + n * e ≤ m' * d + n' * e := by
  have j0 : 0 ≤ 1 - 2 * k := by linarith
  have Mo := mix_pos k 2 (a * w) hk0 hk1 (by norm_num) (mul_pos ha hw)
  have Mc := mix_pos k (g₁ + g₂) (w * g₁ * g₂) hk0 hk1 (by linarith)
    (mul_pos (mul_pos hw hg₁) hg₂)
  have M1 := mix_pos k (1 + g₂) (w * 1 * g₂) hk0 hk1 (by linarith) (by positivity)
  have M2 := mix_pos k (1 + 1) (w * 1 * 1) hk0 hk1 (by norm_num) (by positivity)
  have po := return_open a w k d e m n (mul_pos ha hw) lo ro
  have pc := return_closed g₁ g₂ w k d e m' n' hg₁.ne' hg₂.ne' hw lc rc
  have hP : m * d + n * e = (k * (d + e) ^ 2 + (1 - 2 * k) * (a * w * (d ^ 2 + e ^ 2))) /
      (k * 2 + (1 - 2 * k) * (a * w)) := by
    rw [eq_div_iff Mo.ne']
    linarith [po]
  have hQ : m' * d + n' * e = (k * (d + e) ^ 2 + (1 - 2 * k) * (w * (g₂ * d ^ 2 + g₁ * e ^ 2))) /
      (k * (g₁ + g₂) + (1 - 2 * k) * (w * g₁ * g₂)) := by
    rw [eq_div_iff Mc.ne']
    linarith [pc]
  rw [hP, hQ]
  -- lowering a closed rate to one only lowers the return
  have s1 : (k * (d + e) ^ 2 + (1 - 2 * k) * (w * (g₂ * d ^ 2 + 1 * e ^ 2))) /
        (k * (1 + g₂) + (1 - 2 * k) * (w * 1 * g₂)) ≤
      (k * (d + e) ^ 2 + (1 - 2 * k) * (w * (g₂ * d ^ 2 + g₁ * e ^ 2))) /
        (k * (g₁ + g₂) + (1 - 2 * k) * (w * g₁ * g₂)) := by
    rw [div_le_div_iff₀ M1 Mc]
    nlinarith [mul_nonneg (sub_nonneg.2 hg₁1)
      (sq_nonneg (k * (d + e) + (1 - 2 * k) * w * g₂ * d))]
  have s2 : (k * (d + e) ^ 2 + (1 - 2 * k) * (w * (1 * d ^ 2 + 1 * e ^ 2))) /
        (k * (1 + 1) + (1 - 2 * k) * (w * 1 * 1)) ≤
      (k * (d + e) ^ 2 + (1 - 2 * k) * (w * (g₂ * d ^ 2 + 1 * e ^ 2))) /
        (k * (1 + g₂) + (1 - 2 * k) * (w * 1 * g₂)) := by
    rw [div_le_div_iff₀ M2 M1]
    nlinarith [mul_nonneg (sub_nonneg.2 hg₂1)
      (sq_nonneg (k * (d + e) + (1 - 2 * k) * w * e))]
  -- at rate one the closed return exceeds the open return at rate `a`
  have s3 : (k * (d + e) ^ 2 + (1 - 2 * k) * (a * w * (d ^ 2 + e ^ 2))) /
        (k * 2 + (1 - 2 * k) * (a * w)) ≤
      (k * (d + e) ^ 2 + (1 - 2 * k) * (w * (1 * d ^ 2 + 1 * e ^ 2))) /
        (k * (1 + 1) + (1 - 2 * k) * (w * 1 * 1)) := by
    rw [div_le_div_iff₀ Mo M2]
    have gap : (k * (d + e) ^ 2 + (1 - 2 * k) * (w * (1 * d ^ 2 + 1 * e ^ 2))) *
          (k * 2 + (1 - 2 * k) * (a * w)) -
        (k * (d + e) ^ 2 + (1 - 2 * k) * (a * w * (d ^ 2 + e ^ 2))) *
          (k * (1 + 1) + (1 - 2 * k) * (w * 1 * 1)) =
        ((1 - 2 * k) * w * (1 - a)) * (k * (d - e) ^ 2) := by ring
    have hn : 0 ≤ ((1 - 2 * k) * w * (1 - a)) * (k * (d - e) ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg j0 hw.le) (sub_nonneg.2 ha1))
        (mul_nonneg hk0 (sq_nonneg (d - e)))
    linarith
  linarith


/-- Stationary closed law when each world has its own `c`: the two balance equations, with
rate `relax a (u x + v x - 1)` and drive `u x - v x` in world `x`. -/
theorem closed_balance_each (a w k : ℝ) (u v : Bool → ℝ) (p : Bool → Bool → ℝ) (hp : Fair p)
    (fix : step (closedStay a w u v) k p = p) :
    mean p false = (1 - k) * ((1 - relax a (u false + v false - 1) * w) * mean p false +
          w * (u false - v false)) +
        k * ((1 - relax a (u true + v true - 1) * w) * mean p true + w * (u true - v true)) ∧
    mean p true = (1 - k) * ((1 - relax a (u true + v true - 1) * w) * mean p true +
          w * (u true - v true)) +
        k * ((1 - relax a (u false + v false - 1) * w) * mean p false +
          w * (u false - v false)) := by
  have h0 := stationary_means _ k p hp fix false
  have h1 := stationary_means _ k p hp fix true
  simp only [push_closed, Bool.not_false, Bool.not_true] at h0 h1
  exact ⟨h0, h1⟩

/-- Closing the loop pays, stated on the two laws themselves. In each world the success
rates are at most one and add to at least one, the partner switches at most half the time,
and `p`, `q` are fixed points of the open and closed laws. Then the closed law's mean sign,
weighted by each world's drive `u x - v x`, is at least the open law's. -/
theorem closing_pays_law (a w k : ℝ) (u v : Bool → ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hw : 0 < w)
    (hk0 : 0 ≤ k) (hk1 : k ≤ 1 / 2) (hu : ∀ x, u x ≤ 1) (hv : ∀ x, v x ≤ 1)
    (hc : ∀ x, 1 ≤ u x + v x) (p q : Bool → Bool → ℝ) (hp : Fair p) (hq : Fair q)
    (fo : step (openStay a w u v) k p = p) (fc : step (closedStay a w u v) k q = q) :
    mean p false * (u false - v false) + mean p true * (u true - v true) ≤
      mean q false * (u false - v false) + mean q true * (u true - v true) := by
  have pos : ∀ x, 0 < relax a (u x + v x - 1) := by
    intro x
    have h1 := hu x
    have h2 := hv x
    have h3 := hc x
    unfold relax
    nlinarith [mul_nonneg (sub_nonneg.2 ha1) (by linarith : (0 : ℝ) ≤ 2 - u x - v x)]
  have le1 : ∀ x, relax a (u x + v x - 1) ≤ 1 := by
    intro x
    have h3 := hc x
    unfold relax
    nlinarith [mul_nonneg (sub_nonneg.2 ha1) (by linarith : (0 : ℝ) ≤ u x + v x - 1)]
  obtain ⟨lo, ro⟩ := open_balance a w k u v p hp fo
  obtain ⟨l0, r0⟩ := closed_balance_each a w k u v q hq fc
  set g₁ := relax a (u false + v false - 1)
  set g₂ := relax a (u true + v true - 1)
  have e₁ : g₁ * w * ((u false - v false) / g₁) = w * (u false - v false) := by
    have h := (pos false).ne'
    rw [mul_comm g₁ w, mul_assoc, mul_div_cancel₀ _ h]
  have e₂ : g₂ * w * ((u true - v true) / g₂) = w * (u true - v true) := by
    have h := (pos true).ne'
    rw [mul_comm g₂ w, mul_assoc, mul_div_cancel₀ _ h]
  exact closing_pays a g₁ g₂ w k (u false - v false) (u true - v true) (mean p false)
    (mean p true) (mean q false) (mean q true) ha ha1 (pos false) (le1 false) (pos true)
    (le1 true) hw hk0 hk1 lo ro (by rw [e₁, e₂]; exact l0) (by rw [e₁, e₂]; exact r0)


/-! ### Visits that depend on what the bit holds

Here the visit probability is `w b` when the bit holds `b`: what the bit prescribes changes how
often the surroundings are met. Each held value then has its own rate. This covers how often an
encounter happens, not which world is met, which would break the one half on each world. The
open law sees the visit and trial probabilities only through their product, so for it a trial
probability that depends on the held bit is covered too. -/

/-- Keep probability when the visit probability depends on the held bit. -/
def stayHeld (closed : Bool) (a : ℝ) (w : Bool → ℝ) (u v : ℝ) (held : Bool) : ℝ :=
  stay closed a (w held) u v held

/-- Open law with visits that depend on the held bit, in each world. -/
def openHeld (a : ℝ) (w : Bool → ℝ) (u v : Bool → ℝ) (x b : Bool) : ℝ :=
  stayHeld false a w (u x) (v x) b

/-- Closed law with visits that depend on the held bit, in each world. -/
def closedHeld (a : ℝ) (w : Bool → ℝ) (u v : Bool → ℝ) (x b : Bool) : ℝ :=
  stayHeld true a w (u x) (v x) b

/-- Open law with held-dependent visits: the mean still moves affinely, but its rate and
drive now mix the two visit probabilities. -/
theorem push_openHeld (a : ℝ) (w : Bool → ℝ) (u v : Bool → ℝ) (x : Bool) (μ : ℝ) :
    push (openHeld a w u v) x μ =
      (1 - a * (w true * (1 - u x + v x) + w false * (1 + u x - v x)) / 2) * μ +
        a * (w false * (1 + u x - v x) - w true * (1 - u x + v x)) / 2 := by
  simp only [push, openHeld, stayHeld, stay_open_true, stay_open_false]
  ring

/-- In the open law a used visit writes nothing, yet once visits depend on the held bit the
bit is driven even where the two actions succeed equally often: the drive is
`a (w false - w true) / 2`, towards the value that is visited less. -/
theorem openHeld_driven (a : ℝ) (w : Bool → ℝ) (u v : Bool → ℝ) (x : Bool) (μ : ℝ)
    (same : u x = v x) :
    push (openHeld a w u v) x μ =
      (1 - a * (w true + w false) / 2) * μ + a * (w false - w true) / 2 := by
  rw [push_openHeld, same]
  ring

/-- With visits that do not depend on the held bit, the open law is the earlier one. -/
theorem openHeld_const (a w : ℝ) (u v : Bool → ℝ) :
    openHeld a (fun _ => w) u v = openStay a w u v := by
  rfl

/-- Closed law with held-dependent visits. -/
theorem push_closedHeld (a : ℝ) (w : Bool → ℝ) (u v : Bool → ℝ) (x : Bool) (μ : ℝ) :
    push (closedHeld a w u v) x μ =
      (1 - (w true * ((1 - a) * (1 - u x) + a * (1 - u x + v x) / 2) +
          w false * ((1 - a) * (1 - v x) + a * (1 + u x - v x) / 2))) * μ +
        (w false * ((1 - a) * (1 - v x) + a * (1 + u x - v x) / 2) -
          w true * ((1 - a) * (1 - u x) + a * (1 - u x + v x) / 2)) := by
  simp only [push, closedHeld, stayHeld, stay_closed_true, stay_closed_false]
  ring


/-- In a world that does not switch, with held-dependent visits, the stationary mean sign of
the closed law is at least the open law's when keeping is the better action and the two
success rates add to at least one. The visit probabilities may be any positive numbers: they
enter both laws in the same way and cancel from the comparison. This compares how often the
better action is held, not the return per round, which also counts how often each held value
is visited. -/
theorem closing_holds_better (a : ℝ) (w : Bool → ℝ) (u v : Bool → ℝ) (x : Bool) (μ μ' : ℝ)
    (ha : 0 < a) (ha1 : a ≤ 1) (hwt : 0 < w true) (hwf : 0 < w false)
    (hu : u x ≤ 1) (hv : v x ≤ 1) (better : v x ≤ u x) (gap : u x - v x < 1)
    (hc : 1 ≤ u x + v x)
    (fo : μ = push (openHeld a w u v) x μ) (fc : μ' = push (closedHeld a w u v) x μ') :
    μ ≤ μ' := by
  rw [push_openHeld] at fo
  rw [push_closedHeld] at fc
  set Ct := (1 - a) * (1 - u x) + a * (1 - u x + v x) / 2
  set Cf := (1 - a) * (1 - v x) + a * (1 + u x - v x) / 2
  have j : 0 ≤ 1 - a := by linarith
  have pt : 0 < a * (1 - u x + v x) / 2 := by
    have : 0 < 1 - u x + v x := by linarith
    positivity
  have pf : 0 < a * (1 + u x - v x) / 2 := by
    have : 0 < 1 + u x - v x := by linarith
    positivity
  have hCt : 0 < Ct := by
    show 0 < (1 - a) * (1 - u x) + a * (1 - u x + v x) / 2
    have : 0 ≤ (1 - a) * (1 - u x) := mul_nonneg j (by linarith)
    linarith
  have hCf : 0 < Cf := by
    show 0 < (1 - a) * (1 - v x) + a * (1 + u x - v x) / 2
    have : 0 ≤ (1 - a) * (1 - v x) := mul_nonneg j (by linarith)
    linarith
  set Lo := a * (w true * (1 - u x + v x) + w false * (1 + u x - v x)) / 2
  set Lc := w true * Ct + w false * Cf
  have hLo : 0 < Lo := by
    have h : Lo = w true * (a * (1 - u x + v x) / 2) + w false * (a * (1 + u x - v x) / 2) := by
      ring
    rw [h]
    positivity
  have hLc : 0 < Lc := by positivity
  have eo : μ = (a * (w false * (1 + u x - v x) - w true * (1 - u x + v x)) / 2) / Lo := by
    rw [eq_div_iff hLo.ne']
    linear_combination fo
  have ec : μ' = (w false * Cf - w true * Ct) / Lc := by
    rw [eq_div_iff hLc.ne']
    linear_combination fc
  rw [eo, ec, div_le_div_iff₀ hLo hLc]
  have key : (w false * Cf - w true * Ct) * Lo -
      (a * (w false * (1 + u x - v x) - w true * (1 - u x + v x)) / 2) * Lc =
      w true * w false * a * (1 - a) * (u x - v x) * (u x + v x - 1) := by
    simp only [Lo, Lc, Ct, Cf]
    ring
  have hn : 0 ≤ w true * w false * a * (1 - a) * (u x - v x) * (u x + v x - 1) := by
    have h1 : 0 ≤ u x - v x := by linarith
    have h2 : 0 ≤ u x + v x - 1 := by linarith
    have := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hwt.le hwf.le) ha.le) j)
      h1) h2
    simpa only [mul_assoc] using this
  linarith

end

end Unification.EncounterLoop
