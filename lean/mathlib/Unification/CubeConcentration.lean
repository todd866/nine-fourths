import Unification.CubeFourier
import Unification.CubeHypercontractive

/-
# Concentration and anti-concentration for low-degree functions on a binary cube

A function on the cube has degree at most `d` when its Walsh expansion stops at level `d`.
Bonami's inequality fixes its fourth moment by its second: `E[f⁴] ≤ 9^d E[f²]²`. Two classical
consequences follow from that one bound, by Markov's inequality and by the Paley–Zygmund
inequality. The first bounds the fraction of the cube on which `f` is large, and the second
bounds from below the fraction on which `f` is not small.

**THEOREM**. For `f` of degree at most `d`, `E[f⁴] ≤ 9^d E[f²]²` (`bonami_four`). If `f` does
not vanish in square average (`E f² ≠ 0`), the fraction of cube points with `|f x| ≥ t √(E f²)`
is at most `9^d / t⁴` for `t > 0` (`tail_le`), and for `0 ≤ θ < 1` the fraction of points with
`f x² > θ E f²` is at least `(1 - θ)² / 9^d` (`anticoncentration`). The fraction is `E` of the
indicator. For a Rademacher sum `Z = Σ bᵢ xᵢ` with `Σ bᵢ² = 1` and `t > 0`, the fraction of
points with `|Z| ≥ t` is at most `3 / t⁴` (`rademacher_tail`).

The fourth-moment bound follows `hypercontractive_four`: inflating each level-`S` coefficient of
`f` by `√3^|S|` gives a function `g` with `T_{1/√3} g = f`, so `E f⁴ ≤ E[g²]²`, and Plancherel
gives `E g² = Σ_S 3^{|S|} f̂(S)² ≤ 3^d E f²`. Both tail statements share one Markov step
(`tail_of_moment`), which takes the fourth-moment bound as a hypothesis. The Rademacher tail uses
the exact fourth moment `3σ₂² - 2σ₄ ≤ 3` in place of `9`. The lower bound splits `f²` over the
event and its complement and applies Cauchy–Schwarz to the part on the event.

**BRIDGE**. Bonami (1970) is the fourth-moment inequality, already stated as
`hypercontractive_four` in `Unification.CubeHypercontractive`. The Paley–Zygmund inequality is
the second-moment lower bound for the probability of exceeding a fraction of the mean; it is the
inequality `anticoncentration` proves from `bonami_four`, in the form Markov's inequality is the
inequality `tail_le` proves.

**THESIS**. One coordinate repeated many times is already a high-dimensional space, and
concentration of measure is how low-degree readings of it behave.
-/

namespace Unification.CubeConcentration

open Unification.CubeFourier
open Unification.CubeHypercontractive

open Finset

open scoped BigOperators

universe u

noncomputable section

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- **DEFINITION**. `f` has degree at most `d` if every Fourier coefficient above level `d`
vanishes. -/
def DegreeAtMost (f : (ι → Bool) → ℝ) (d : ℕ) : Prop :=
  ∀ S : Finset ι, d < S.card → fc f S = 0

/-! ## The fourth moment of a low-degree function -/

/-- **THEOREM**. The Fourier coefficients of a Walsh sum are the coefficients of the sum. -/
theorem fc_walsh_sum (c : Finset ι → ℝ) (U : Finset ι) :
    fc (fun x => ∑ S, c S * chi S x) U = c U := by
  have h : (fun x => (∑ S, c S * chi S x) * chi U x) =
      fun x => ∑ S, c S * (chi S x * chi U x) := by
    funext x
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun S _ => by ring
  show E (fun x => (∑ S, c S * chi S x) * chi U x) = c U
  rw [h, E_sum]
  simp only [E_smul, E_chi_mul_chi]
  simp

/-- **THEOREM** (Bonami). For `f` of degree at most `d`, `E f⁴ ≤ 9^d (E f²)²`. -/
theorem bonami_four {f : (ι → Bool) → ℝ} {d : ℕ} (hd : DegreeAtMost f d) :
    E (fun x => f x ^ 4) ≤ 9 ^ d * E (fun x => f x ^ 2) ^ 2 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set c : Finset ι → ℝ := fun S => Real.sqrt 3 ^ (S.card : ℕ) * fc f S with hc
  set g : (ι → Bool) → ℝ := fun x => ∑ S, c S * chi S x with hg
  have hcg : ∀ S, fc g S = c S := fun S => fc_walsh_sum c S
  have hρ : (1 / Real.sqrt 3) ^ 2 ≤ 1 / 3 := by
    rw [one_div, inv_pow, hs3]
    norm_num
  have hinv : 1 / Real.sqrt 3 * Real.sqrt 3 = 1 := by field_simp
  -- `T_{1/√3} g = f`
  have hT : T (1 / Real.sqrt 3) g = f := by
    funext x
    rw [T_eq_sum_fc, fourier_expansion f x]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [hcg]
    simp only [hc]
    rw [← mul_assoc, ← mul_pow, hinv, one_pow, one_mul]
  have h1 := hypercontractive_four hρ g
  rw [hT] at h1
  have hpow : ∀ k : ℕ, (Real.sqrt 3 ^ k) ^ 2 = 3 ^ k := by
    intro k
    calc (Real.sqrt 3 ^ k) ^ 2 = Real.sqrt 3 ^ (k * 2) := (pow_mul _ _ _).symm
      _ = Real.sqrt 3 ^ (2 * k) := by rw [mul_comm k 2]
      _ = (Real.sqrt 3 ^ 2) ^ k := pow_mul _ _ _
      _ = 3 ^ k := by rw [hs3]
  -- Plancherel: `E g² = Σ_S 3^{|S|} f̂(S)²`
  have hEg : E (fun x => g x ^ 2) = ∑ S : Finset ι, 3 ^ (S.card : ℕ) * fc f S ^ 2 := by
    rw [show (fun x => g x ^ 2) = fun x => g x * g x from funext fun x => by ring, plancherel]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [hcg]
    simp only [hc]
    calc Real.sqrt 3 ^ (S.card : ℕ) * fc f S * (Real.sqrt 3 ^ (S.card : ℕ) * fc f S) =
        (Real.sqrt 3 ^ (S.card : ℕ)) ^ 2 * fc f S ^ 2 := by ring
      _ = 3 ^ (S.card : ℕ) * fc f S ^ 2 := by rw [hpow]
  have hEf : E (fun x => f x ^ 2) = ∑ S : Finset ι, fc f S ^ 2 := by
    rw [show (fun x => f x ^ 2) = fun x => f x * f x from funext fun x => by ring, plancherel]
    exact Finset.sum_congr rfl fun S _ => by ring
  have hbound : E (fun x => g x ^ 2) ≤ 3 ^ d * E (fun x => f x ^ 2) := by
    rw [hEg, hEf, Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases hS : d < S.card
    · rw [hd S hS]
      simp
    · exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (not_lt.mp hS)) (sq_nonneg _)
  have hEg0 : 0 ≤ E (fun x => g x ^ 2) := HC.E_nonneg_of fun x => sq_nonneg _
  have h9 : (9 : ℝ) ^ d = (3 ^ d) ^ 2 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm d 2]
  rw [h9]
  simpa only [mul_pow] using le_trans h1 (pow_le_pow_left₀ hEg0 hbound 2)

/-! ## Tails -/

/-- **THEOREM**. Markov's step for a fourth-moment bound: if `E f⁴ ≤ C (E f²)²`, `t > 0`, `C ≥ 0`
and `E f² ≠ 0`, then the fraction of cube points with `|f x| ≥ t √(E f²)` is at most `C / t⁴`. -/
theorem tail_of_moment {f : (ι → Bool) → ℝ} {t C : ℝ} (ht : 0 < t) (_hC : 0 ≤ C)
    (hne : E (fun x => f x ^ 2) ≠ 0)
    (h4 : E (fun x => f x ^ 4) ≤ C * E (fun x => f x ^ 2) ^ 2) :
    E (fun x => if t * Real.sqrt (E (fun x => f x ^ 2)) ≤ |f x| then (1 : ℝ) else 0) ≤ C / t ^ 4 := by
  have hM₂0 : 0 ≤ E (fun x => f x ^ 2) := HC.E_nonneg_of fun x => sq_nonneg _
  have hM₂p : 0 < E (fun x => f x ^ 2) := lt_of_le_of_ne hM₂0 (Ne.symm hne)
  have hs : Real.sqrt (E (fun x => f x ^ 2)) ^ 2 = E (fun x => f x ^ 2) := Real.sq_sqrt hM₂0
  have hpoint : ∀ x : ι → Bool,
      (t ^ 4 * E (fun x => f x ^ 2) ^ 2) *
          (if t * Real.sqrt (E (fun x => f x ^ 2)) ≤ |f x| then (1 : ℝ) else 0) ≤ f x ^ 4 := by
    intro x
    split_ifs with h
    · rw [mul_one]
      have h0 : 0 ≤ t * Real.sqrt (E (fun x => f x ^ 2)) := mul_nonneg ht.le (Real.sqrt_nonneg _)
      calc t ^ 4 * E (fun x => f x ^ 2) ^ 2 = ((t * Real.sqrt (E (fun x => f x ^ 2))) ^ 2) ^ 2 := by
            rw [mul_pow, hs]
            ring
        _ ≤ ((|f x|) ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ h0 h 2) 2
        _ = (f x ^ 2) ^ 2 := by rw [sq_abs]
        _ = f x ^ 4 := by rw [show f x ^ 4 = f x ^ (2 * 2) by norm_num, pow_mul]
    · rw [mul_zero]
      positivity
  have h1 := E_mono hpoint
  rw [E_smul] at h1
  have h2 : t ^ 4 *
      E (fun x => if t * Real.sqrt (E (fun x => f x ^ 2)) ≤ |f x| then (1 : ℝ) else 0) ≤ C := by
    have h3 : t ^ 4 *
        E (fun x => if t * Real.sqrt (E (fun x => f x ^ 2)) ≤ |f x| then (1 : ℝ) else 0) *
        E (fun x => f x ^ 2) ^ 2 ≤ C * E (fun x => f x ^ 2) ^ 2 := by
      rw [show t ^ 4 *
          E (fun x => if t * Real.sqrt (E (fun x => f x ^ 2)) ≤ |f x| then (1 : ℝ) else 0) *
          E (fun x => f x ^ 2) ^ 2 =
          (t ^ 4 * E (fun x => f x ^ 2) ^ 2) *
            E (fun x => if t * Real.sqrt (E (fun x => f x ^ 2)) ≤ |f x| then (1 : ℝ) else 0) by
        ring]
      exact h1.trans h4
    exact le_of_mul_le_mul_right h3 (pow_pos hM₂p 2)
  rw [le_div_iff₀ (pow_pos ht 4)]
  nlinarith

/-- **THEOREM** (concentration). For `f` of degree at most `d` with `E f² ≠ 0` and `t > 0`, the
fraction of cube points with `|f x| ≥ t √(E f²)` is at most `9^d / t⁴`. -/
theorem tail_le {f : (ι → Bool) → ℝ} {d : ℕ} (hd : DegreeAtMost f d) {t : ℝ} (ht : 0 < t)
    (hne : E (fun x => f x ^ 2) ≠ 0) :
    E (fun x => if t * Real.sqrt (E (fun x => f x ^ 2)) ≤ |f x| then (1 : ℝ) else 0) ≤
      9 ^ d / t ^ 4 :=
  tail_of_moment ht (by positivity) hne (bonami_four hd)

/-- **THEOREM** (anti-concentration, Paley–Zygmund). For `f` of degree at most `d` with
`E f² ≠ 0` and `0 ≤ θ < 1`, the fraction of cube points with `f x² > θ E f²` is at least
`(1 - θ)² / 9^d`. -/
theorem anticoncentration {f : (ι → Bool) → ℝ} {d : ℕ} (hd : DegreeAtMost f d) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hne : E (fun x => f x ^ 2) ≠ 0) :
    E (fun x => if θ * E (fun x => f x ^ 2) < f x ^ 2 then (1 : ℝ) else 0) ≥
      (1 - θ) ^ 2 / 9 ^ d := by
  set M₂ := E (fun x => f x ^ 2) with hM₂
  set M₄ := E (fun x => f x ^ 4) with hM₄
  set ind : (ι → Bool) → ℝ := fun x => if θ * M₂ < f x ^ 2 then 1 else 0 with hind
  change E ind ≥ (1 - θ) ^ 2 / 9 ^ d
  have hM₂0 : 0 ≤ M₂ := HC.E_nonneg_of fun x => sq_nonneg (f x)
  have hM₂p : 0 < M₂ := lt_of_le_of_ne hM₂0 (Ne.symm hne)
  -- the mean is the part on the event plus at most `θ` times the mean
  have h1 : M₂ ≤ E (fun x => ind x * f x ^ 2) + θ * M₂ := by
    have h := E_mono (f := fun x => f x ^ 2) (g := fun x => ind x * f x ^ 2 + θ * M₂) (by
      intro x
      simp only [hind]
      split_ifs with hx
      · linarith [mul_nonneg hθ0 hM₂0]
      · linarith [not_lt.mp hx])
    rw [E_add, E_const] at h
    exact h
  -- Cauchy–Schwarz on the part over the event
  have hcs := HC.E_mul_sq_le ind (fun x => f x ^ 2)
  have hind2 : E (fun x => ind x ^ 2) = E ind := by
    congr 1
    funext x
    simp only [hind]
    split_ifs <;> ring
  rw [hind2, show (fun x => (f x ^ 2) ^ 2) = fun x => f x ^ 4 from funext fun x => by ring,
    ← hM₄] at hcs
  have hlt : (1 - θ) * M₂ ≤ E (fun x => ind x * f x ^ 2) := by nlinarith
  have hsq : (1 - θ) ^ 2 * M₂ ^ 2 ≤ E ind * M₄ := by
    calc (1 - θ) ^ 2 * M₂ ^ 2 = ((1 - θ) * M₂) ^ 2 := (mul_pow (1 - θ) M₂ 2).symm
      _ ≤ E (fun x => ind x * f x ^ 2) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (by linarith) hM₂0) hlt 2
      _ ≤ E ind * M₄ := hcs
  have hP0 : 0 ≤ E ind := by
    apply HC.E_nonneg_of
    intro x
    simp only [hind]
    split_ifs <;> norm_num
  have hb := bonami_four hd
  rw [← hM₂, ← hM₄] at hb
  have h2 : (1 - θ) ^ 2 * M₂ ^ 2 ≤ E ind * 9 ^ d * M₂ ^ 2 := by
    rw [mul_assoc]
    exact hsq.trans (mul_le_mul_of_nonneg_left hb hP0)
  rw [ge_iff_le, div_le_iff₀ (by positivity : (0 : ℝ) < 9 ^ d)]
  exact le_of_mul_le_mul_right h2 (pow_pos hM₂p 2)

/-- **THEOREM**. For a Rademacher sum `Z = Σ bᵢ xᵢ` with `Σ bᵢ² = 1` and `t > 0`, the fraction of
cube points with `|Z| ≥ t` is at most `3 / t⁴`. The constant `3` follows from the exact
fourth-moment formula `E Z⁴ = 3 - 2σ₄`, where `σ₄ = Σ bᵢ⁴ ≥ 0`. -/
theorem rademacher_tail (b : ι → ℝ) (hb : pow_sum b 2 = 1) {t : ℝ} (ht : 0 < t) :
    E (fun x => if t ≤ |radSum b x| then (1 : ℝ) else 0) ≤ 3 / t ^ 4 := by
  have h2 : E (fun x => radSum b x ^ 2) = 1 := by rw [E_radSum_pow_two, hb]
  have h4 : E (fun x => radSum b x ^ 4) ≤ 3 * E (fun x => radSum b x ^ 2) ^ 2 := by
    rw [E_radSum_pow_four, h2, hb]
    have hs4 : 0 ≤ pow_sum b 4 := Finset.sum_nonneg fun i _ => by positivity
    linarith
  have h := tail_of_moment ht (by norm_num) (by rw [h2]; exact one_ne_zero) h4
  rw [h2] at h
  simp only [Real.sqrt_one, mul_one] at h
  exact h

end

end Unification.CubeConcentration

#print axioms Unification.CubeConcentration.fc_walsh_sum
#print axioms Unification.CubeConcentration.bonami_four
#print axioms Unification.CubeConcentration.tail_of_moment
#print axioms Unification.CubeConcentration.tail_le
#print axioms Unification.CubeConcentration.anticoncentration
#print axioms Unification.CubeConcentration.rademacher_tail

/-
## REPORT

**THEOREM**. New in this module, on top of `Unification.CubeFourier` and
`Unification.CubeHypercontractive`; nothing is ported and nothing from those two modules is
reproved. `fc_walsh_sum`, `bonami_four`, `tail_of_moment`, `tail_le`, `anticoncentration` and
`rademacher_tail`, with the definition `DegreeAtMost`. `tail_of_moment` is the Markov step that
`tail_le` and `rademacher_tail` share.

`bonami_four` is the route of the brief, with `g` the Walsh sum of coefficients
`√3^|S| f̂(S)`: `T_{1/√3} g = f` and `hypercontractive_four` give `E f⁴ ≤ E[g²]²`; Plancherel
gives `E g² = Σ_S 3^{|S|} f̂(S)² ≤ 3^d E f²`.

Two statements carry a hypothesis the brief does not state, `E f² ≠ 0`: `tail_le` and
`anticoncentration`. The brief's form, for every `f` of degree at most `d`, is false and not
merely unproved. For `f = 0`, which has degree at most every `d`, the tail event
`|f x| ≥ t √(E f²)` is `0 ≥ 0` and holds at every point, so the fraction is `1` while `9^d / t⁴`
is below `1` for `t > 9^{d/4}`; the Paley–Zygmund event `f x² > θ E f²` is `0 > 0` and holds
nowhere, so the fraction is `0` while `(1 - θ)² / 9^d` is positive for `θ < 1`. The hypothesis
is the usual one for both inequalities. With it, the constants are those of the brief.

`rademacher_tail` is stated with the constant `3`, which `E_radSum_pow_four` gives:
`E Z⁴ = 3σ₂² - 2σ₄ ≤ 3σ₂² = 3 (E Z²)²` for `σ₂ = 1`. It is sharper than the `9 / t⁴` that
`tail_le` gives at `d = 1`. The event is written `t ≤ |Z x|`, which is the event of `tail_le`
once `E Z² = 1`.

Not weakened: nothing beyond the two hypotheses above. Not proved: nothing. Every theorem here
is proved for every finite index type with decidable equality.
-/
