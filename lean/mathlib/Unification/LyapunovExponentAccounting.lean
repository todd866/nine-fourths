import Mathlib

/-!
# Exponent accounting for power-law scaling sequences

A sequence `f` of eventually positive reals **has exponent `e`** (`HasExponent f e`) when
`log (f N) / log N → e` as `N → ∞`, i.e. `f N = N ^ (e + o(1))`. The exponent is unique
(`exponent_unique`); products add their exponents (`exponent_mul`), quotients subtract them
(`exponent_div`); `N ↦ N ^ c` has exponent `c` (`exponent_pow_const`), and a positive constant
factor leaves the exponent unchanged (`exponent_const_mul`). `HasExponent f 0` is equivalent to
dividing `f` by `N ^ e` lowering the exponent to `0` (`hasExponent_zero_iff_div`).

## Additive accounting for `tickEntropy`

Define `tickEntropy b S q t N = b N * N ^ q * N ^ t * S N`, where `b N` is a bracket scaling
factor, `N ^ q` an amplitude factor, `N ^ t` a tick-length factor, and `S N` a base sequence.
Under `HasExponent b β`, `exponent_tickEntropy` gives the additive identity

`exp (tickEntropy) = β + q + t + exp S`,

and its converse (`exponent_tickEntropy_iff`) shows that the exponent of `tickEntropy` determines
and is determined by the exponent of `S`.

## Normalisation of the base sequence

For `β = 1` (e.g. a linear bracket scaling `|b N| = N / (2π)`), `q = 5 / 4`, and `t = 0`, the
exponent sum is `9 / 4 + exp S`. Accordingly, `nine_fourths_iff` proves that `tickEntropy` has
exponent `9 / 4` if and only if `S` has exponent `0`. Under the rescaled convention `b N * S N`
(exponent `1 + exp S`), `nine_fourths_iff_physical` proves that `tickEntropy` has exponent `9 / 4`
if and only if `b N * S N` has exponent `1`.

`exponent_nine_fourths_shift` and `nine_fourths_above_iff` record how a base exponent `s` shifts
the resulting exponent around `9 / 4`: the threshold `s₀ = 9 / 4 - (β + q + t)` gives `9 / 4`,
any other value `s` gives `9 / 4 + (s - s₀)`, and the total exponent exceeds `9 / 4` if and only
if `s > s₀` (specialised to `0 < s` in `nine_fourths_above_iff_amplified`).

## What is proved, and what is not

* Every statement here is a theorem about sequences of real numbers. No dynamical flow, invariant
  measure, tangent map, or Lyapunov exponent appears in any formal statement.
* **CONJECTURE (physical identification):** Identifying `tickEntropy b S q t N` with the
  Kolmogorov–Sinai entropy per tick of a physical dynamical flow via Ruelle's inequality, Pesin's
  formula, and homogeneity of the positive Lyapunov sum in amplitude, bracket constant, and tick
  length is an unformalised physical identification, not proved here.
* **CONJECTURE (ensemble scaling):** The exponent `9 / 4` is not proved for any dynamical
  ensemble. What is proved is the exact equivalence between the scaling exponent of the base
  sequence `S` (or `b * S`) and the scaling exponent of `tickEntropy`.
-/

open Filter Topology

namespace Unification.LyapunovExponentAccounting

/-- A sequence `f` of eventually positive reals has exponent `e`: `log (f N) / log N` tends to
`e`, i.e. `f N = N ^ (e + o(1))` as `N → ∞`. -/
def HasExponent (f : ℕ → ℝ) (e : ℝ) : Prop :=
  (∀ᶠ N in atTop, 0 < f N) ∧ Tendsto (fun N => Real.log (f N) / Real.log (N : ℝ)) atTop (𝓝 e)

theorem HasExponent.eventually_pos {f : ℕ → ℝ} {e : ℝ} (hf : HasExponent f e) :
    ∀ᶠ N in atTop, 0 < f N := hf.1

theorem HasExponent.tendsto_log {f : ℕ → ℝ} {e : ℝ} (hf : HasExponent f e) :
    Tendsto (fun N => Real.log (f N) / Real.log (N : ℝ)) atTop (𝓝 e) := hf.2

/-- Having an exponent does not depend on finitely many terms. -/
theorem HasExponent.congr' {f g : ℕ → ℝ} {e : ℝ} (h : f =ᶠ[atTop] g) (hf : HasExponent f e) :
    HasExponent g e := by
  refine ⟨?_, hf.tendsto_log.congr' (h.mono fun N hfg => by rw [hfg])⟩
  filter_upwards [hf.eventually_pos, h] with N hN hfg
  rw [← hfg]; exact hN

/-- The exponent of a sequence is unique. -/
theorem exponent_unique {f : ℕ → ℝ} {a b : ℝ} (ha : HasExponent f a) (hb : HasExponent f b) :
    a = b :=
  tendsto_nhds_unique ha.tendsto_log hb.tendsto_log

/-- The exponent is named, so it can be rewritten as any equal number. -/
theorem HasExponent.congr_exp {f : ℕ → ℝ} {a b : ℝ} (h : a = b) (hf : HasExponent f a) :
    HasExponent f b := by
  rw [← h]; exact hf

/-- On a tail, `log N ≠ 0`. -/
theorem eventually_log_natCast_ne_zero : ∀ᶠ N in atTop, Real.log ((N : ℕ) : ℝ) ≠ 0 := by
  refine Filter.eventually_atTop (α := ℕ).mpr ⟨2, fun N hN => ?_⟩
  have h1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : (1 : ℕ) < N)
  have h2 := Real.log_lt_log (by norm_num) h1
  rw [Real.log_one] at h2
  exact ne_of_gt h2

/-- `log N → ∞` along the naturals. -/
theorem tendsto_log_natCast_atTop : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- `N ↦ N ^ c` has exponent `c`. -/
theorem exponent_pow_const (c : ℝ) : HasExponent (fun N : ℕ => (N : ℝ) ^ c) c := by
  refine ⟨(eventually_gt_atTop 1).mono fun N hN =>
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega : (0 : ℕ) < N)) c, ?_⟩
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [eventually_gt_atTop 1, eventually_log_natCast_ne_zero] with N hN hlog
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega : (0 : ℕ) < N)
  rw [Real.log_rpow hNpos]
  exact (mul_div_cancel_right₀ c hlog).symm

/-- The constant sequence `1` has exponent `0`. -/
theorem exponent_one : HasExponent (fun _ : ℕ => (1 : ℝ)) 0 := by
  refine ⟨Filter.Eventually.of_forall fun _ => zero_lt_one, ?_⟩
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [] with N
  simp

/-- A positive constant factor does not change the exponent. -/
theorem exponent_const_mul {f : ℕ → ℝ} {e c : ℝ} (hc : 0 < c) (hf : HasExponent f e) :
    HasExponent (fun N => c * f N) e := by
  refine ⟨hf.eventually_pos.mono fun N h => mul_pos hc h, ?_⟩
  have heq : (fun N : ℕ => Real.log (c * f N) / Real.log (N : ℝ))
      =ᶠ[atTop] (fun N : ℕ => Real.log c / Real.log (N : ℝ)
        + Real.log (f N) / Real.log (N : ℝ)) := by
    filter_upwards [hf.eventually_pos] with N hN
    rw [Real.log_mul (ne_of_gt hc) (ne_of_gt hN)]
    ring
  have ht : Tendsto (fun N : ℕ => Real.log c / Real.log (N : ℝ)
      + Real.log (f N) / Real.log (N : ℝ)) atTop (𝓝 (0 + e)) :=
    ((tendsto_const_nhds (x := Real.log c)).div_atTop tendsto_log_natCast_atTop).add
      hf.tendsto_log
  rw [zero_add] at ht
  exact Tendsto.congr' heq.symm ht

/-- Exponents add under multiplication. -/
theorem exponent_mul {f g : ℕ → ℝ} {a b : ℝ} (hf : HasExponent f a) (hg : HasExponent g b) :
    HasExponent (fun N => f N * g N) (a + b) := by
  refine ⟨(hf.eventually_pos.and hg.eventually_pos).mono fun N h => mul_pos h.1 h.2, ?_⟩
  refine Tendsto.congr' ?_ (hf.tendsto_log.add hg.tendsto_log)
  filter_upwards [hf.eventually_pos, hg.eventually_pos] with N h1 h2
  rw [Real.log_mul (ne_of_gt h1) (ne_of_gt h2)]
  ring

/-- Exponents subtract under division. -/
theorem exponent_div {f g : ℕ → ℝ} {a b : ℝ} (hf : HasExponent f a) (hg : HasExponent g b) :
    HasExponent (fun N => f N / g N) (a - b) := by
  refine ⟨(hf.eventually_pos.and hg.eventually_pos).mono fun N h => div_pos h.1 h.2, ?_⟩
  refine Tendsto.congr' ?_ (hf.tendsto_log.sub hg.tendsto_log)
  filter_upwards [hf.eventually_pos, hg.eventually_pos] with N h1 h2
  rw [Real.log_div (ne_of_gt h1) (ne_of_gt h2)]
  ring

/-- `HasExponent f 0` is the statement `f N = N ^ (o(1))`: dividing by `N ^ e` lowers the
exponent to `0`. -/
theorem hasExponent_zero_iff_div {f : ℕ → ℝ} {e : ℝ} :
    HasExponent f e ↔ HasExponent (fun N => f N / (N : ℝ) ^ e) 0 := by
  constructor
  · intro hf
    have hpow : HasExponent (fun N => (N : ℝ) ^ e) e := exponent_pow_const e
    have := (exponent_div hf hpow).congr_exp (by ring : e - e = 0)
    exact this
  · intro h
    have hpow : HasExponent (fun N => (N : ℝ) ^ e) e := exponent_pow_const e
    have hmul := exponent_mul h hpow
    have heq : (fun N => f N / (N : ℝ) ^ e * (N : ℝ) ^ e) =ᶠ[atTop] f := by
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      exact div_mul_cancel₀ (f N) (Real.rpow_pos_of_pos hNpos e).ne'
    exact (hmul.congr' heq).congr_exp (by ring : 0 + e = e)

/-- Product-form scaling sequence for one tick: bracket factor `b N`, amplitude factor `N ^ q`,
tick-length factor `N ^ t`, and base sequence `S N`. Identifying this expression with the
Kolmogorov–Sinai entropy per tick of a dynamical flow is a physical conjecture; see the module
header. -/
noncomputable def tickEntropy (b S : ℕ → ℝ) (q t : ℝ) : ℕ → ℝ :=
  fun N => b N * (N : ℝ) ^ q * (N : ℝ) ^ t * S N

/-- The exponents add under `tickEntropy`. -/
theorem exponent_tickEntropy {β q t s : ℝ} {b S : ℕ → ℝ} (hb : HasExponent b β)
    (hS : HasExponent S s) : HasExponent (tickEntropy b S q t) (β + q + t + s) :=
  exponent_mul (exponent_mul (exponent_mul hb (exponent_pow_const q)) (exponent_pow_const t)) hS

/-- Exponent of the bracket factor times the function, cancelled from the left. -/
theorem HasExponent.mul_cancel_left {b f : ℕ → ℝ} {β e : ℝ} (hb : HasExponent b β)
    (h : HasExponent (fun N => b N * f N) e) : HasExponent f (e - β) := by
  have hd := exponent_div h hb
  have heq : (fun N => b N * f N / b N) =ᶠ[atTop] f := by
    filter_upwards [hb.eventually_pos] with N hbN
    exact mul_div_cancel_left₀ (f N) (ne_of_gt hbN)
  exact hd.congr' heq

/-- The exponent of `tickEntropy` is `β + q + t + s` if and only if the base sequence `S` has
exponent `s`. -/
theorem exponent_tickEntropy_iff {β q t s : ℝ} {b S : ℕ → ℝ} (hb : HasExponent b β) :
    HasExponent (tickEntropy b S q t) (β + q + t + s) ↔ HasExponent S s := by
  constructor
  · intro h
    have hprod : HasExponent (fun N => b N * (N : ℝ) ^ q * (N : ℝ) ^ t) (β + q + t) :=
      exponent_mul (exponent_mul hb (exponent_pow_const q)) (exponent_pow_const t)
    refine (exponent_div h hprod).congr' ?_ |>.congr_exp (by ring : β + q + t + s - (β + q + t) = s)
    filter_upwards [hb.eventually_pos, eventually_gt_atTop 0] with N hbN hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hd : b N * (N : ℝ) ^ q * (N : ℝ) ^ t ≠ 0 := by positivity
    show b N * (N : ℝ) ^ q * (N : ℝ) ^ t * S N / (b N * (N : ℝ) ^ q * (N : ℝ) ^ t) = S N
    field_simp
  · intro hs
    exact exponent_tickEntropy hb hs

/-- Unit bracket (`b = 1`), unit tick (`t = 0`): the exponent is `q + s`. -/
theorem exponent_unit_bracket {q s : ℝ} {S : ℕ → ℝ} (hS : HasExponent S s) :
    HasExponent (tickEntropy (fun _ => (1 : ℝ)) S q 0) (q + s) :=
  (exponent_tickEntropy (t := 0) exponent_one hS).congr_exp (by ring : 0 + q + 0 + s = q + s)

/-- Linear bracket (`β = 1`), unit tick (`t = 0`): the exponent is `1 + q + s`. -/
theorem exponent_physical_unit_tick {q s : ℝ} {S : ℕ → ℝ} {b : ℕ → ℝ} (hb : HasExponent b 1)
    (hS : HasExponent S s) : HasExponent (tickEntropy b S q 0) (1 + q + s) :=
  (exponent_tickEntropy (t := 0) hb hS).congr_exp (by ring : 1 + q + 0 + s = 1 + q + s)

/-- Amplified scaling (`q = 5 / 4`, unit tick `t = 0`, bracket exponent `1`): `tickEntropy` has
exponent `9 / 4` if and only if the unit-bracket base sequence `S` has exponent `0`. Equivalently,
under the rescaled convention `b N * S N`, that sequence has exponent `1`; see
`nine_fourths_iff_physical`. -/
theorem nine_fourths_iff {b S : ℕ → ℝ} (hb : HasExponent b 1) :
    HasExponent (tickEntropy b S (5 / 4) 0) (9 / 4) ↔ HasExponent S 0 := by
  have h := exponent_tickEntropy_iff (β := 1) (q := 5 / 4) (t := 0) (s := 0) (S := S) hb
  norm_num at h
  exact h

/-- Amplified scaling (`q = 5 / 4`, unit tick `t = 0`, bracket exponent `1`): `tickEntropy` has
exponent `9 / 4` if and only if the rescaled base sequence `b N * S N` has exponent `1`. -/
theorem nine_fourths_iff_physical {b S : ℕ → ℝ} (hb : HasExponent b 1) :
    HasExponent (tickEntropy b S (5 / 4) 0) (9 / 4) ↔ HasExponent (fun N => b N * S N) 1 := by
  rw [nine_fourths_iff hb]
  constructor
  · intro h; exact (exponent_mul hb h).congr_exp (by norm_num)
  · intro h
    exact (HasExponent.mul_cancel_left (b := b) (f := S) hb h).congr_exp
      (by norm_num : (1 : ℝ) - 1 = 0)

/-- A base exponent `s` shifts the exponent of `tickEntropy` away from `9 / 4` by `s - s₀`, where
`s₀ = 9 / 4 - (β + q + t)` is the base exponent that yields `9 / 4`. -/
theorem exponent_nine_fourths_shift {β q t s : ℝ} {b S : ℕ → ℝ} (hb : HasExponent b β)
    (hS : HasExponent S s) :
    HasExponent (tickEntropy b S q t) (9 / 4 + (s - (9 / 4 - (β + q + t)))) :=
  (exponent_tickEntropy hb hS).congr_exp (by ring)

/-- The exponent of `tickEntropy` exceeds `9 / 4` if and only if the base exponent exceeds
`s₀ = 9 / 4 - (β + q + t)`. -/
theorem nine_fourths_above_iff {β q t s e : ℝ} {b S : ℕ → ℝ} (hb : HasExponent b β)
    (he : HasExponent (tickEntropy b S q t) e) (hS : HasExponent S s) :
    9 / 4 < e ↔ 9 / 4 - (β + q + t) < s := by
  have h := exponent_unique he (exponent_tickEntropy hb hS)
  rw [h]
  constructor <;> intro h
  · linarith
  · linarith

/-- Amplified scaling (`q = 5 / 4`, unit tick `t = 0`, bracket exponent `1`): the exponent of
`tickEntropy` exceeds `9 / 4` if and only if the base exponent `s` is positive (equivalently, the
rescaled base sequence `b N * S N` has exponent above `1`). -/
theorem nine_fourths_above_iff_amplified {s e : ℝ} {b S : ℕ → ℝ} (hb : HasExponent b 1)
    (he : HasExponent (tickEntropy b S (5 / 4) 0) e) (hS : HasExponent S s) :
    9 / 4 < e ↔ 0 < s := by
  have h := nine_fourths_above_iff (β := 1) (q := 5 / 4) (t := 0) hb he hS
  norm_num at h
  exact h

end Unification.LyapunovExponentAccounting

#print axioms Unification.LyapunovExponentAccounting.HasExponent.eventually_pos
#print axioms Unification.LyapunovExponentAccounting.HasExponent.tendsto_log
#print axioms Unification.LyapunovExponentAccounting.HasExponent.congr'
#print axioms Unification.LyapunovExponentAccounting.exponent_unique
#print axioms Unification.LyapunovExponentAccounting.HasExponent.congr_exp
#print axioms Unification.LyapunovExponentAccounting.eventually_log_natCast_ne_zero
#print axioms Unification.LyapunovExponentAccounting.tendsto_log_natCast_atTop
#print axioms Unification.LyapunovExponentAccounting.exponent_pow_const
#print axioms Unification.LyapunovExponentAccounting.exponent_one
#print axioms Unification.LyapunovExponentAccounting.exponent_const_mul
#print axioms Unification.LyapunovExponentAccounting.exponent_mul
#print axioms Unification.LyapunovExponentAccounting.exponent_div
#print axioms Unification.LyapunovExponentAccounting.hasExponent_zero_iff_div
#print axioms Unification.LyapunovExponentAccounting.exponent_tickEntropy
#print axioms Unification.LyapunovExponentAccounting.HasExponent.mul_cancel_left
#print axioms Unification.LyapunovExponentAccounting.exponent_tickEntropy_iff
#print axioms Unification.LyapunovExponentAccounting.exponent_unit_bracket
#print axioms Unification.LyapunovExponentAccounting.exponent_physical_unit_tick
#print axioms Unification.LyapunovExponentAccounting.nine_fourths_iff
#print axioms Unification.LyapunovExponentAccounting.nine_fourths_iff_physical
#print axioms Unification.LyapunovExponentAccounting.exponent_nine_fourths_shift
#print axioms Unification.LyapunovExponentAccounting.nine_fourths_above_iff
#print axioms Unification.LyapunovExponentAccounting.nine_fourths_above_iff_amplified
