import Unification.CubeConcentration
import Unification.CubeHoeffding
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-
# Bounded differences on a binary cube (McDiarmid's inequality)

A real function on the cube has bounded differences with constants `cᵢ` when changing coordinate
`i` moves its value by at most `cᵢ`. McDiarmid's inequality bounds the tail of such a function by
a Gaussian one: the fraction of cube points where `f` exceeds its average by `t` is at most
`exp(-2t² / Σᵢ cᵢ²)`. The proof is the exponential-moment method of `Unification.CubeHoeffding`
with the sum replaced by an arbitrary function: average an exponential, bound the average, and
choose the exponential.

**THEOREM**. On two equally likely points `u, v` with `|u - v| ≤ c`, the average of
`exp(λ(x - m))` over `x = u, v`, with `m = (u + v) / 2`, is at most `exp(λ²c²/8)`
(`hoeffding_lemma`). For `f` with bounded differences `cᵢ`, the average of
`exp(λ(f - E f))` is at most `exp(λ² Σᵢ cᵢ² / 8)` for every real `λ`
(`E_exp_le_of_bounded_differences`). For `t ≥ 0` and `Σᵢ cᵢ² > 0`, the fraction of cube points
with `t ≤ f x - E f` is at most `exp(-2t² / Σᵢ cᵢ²)` (`mcdiarmid`), and the fraction with
`t ≤ |f x - E f|` is at most twice that (`mcdiarmid_abs`). For `f` that is 1-Lipschitz in the
Hamming distance on `n` coordinates, the fraction of points where `t√n` is exceeded in absolute
value is at most `2 exp(-2t²)`, for every `n` (`lipschitz_hamming`), and with `≥` in place of `>`
for `n ≥ 1` (`lipschitz_hamming_of_ne_zero`). The fraction is `E` of the indicator, as in
`Unification.CubeConcentration`.

The average is taken one coordinate at a time. Conditioned on all but one coordinate, the cube has
two points, the two values of the remaining coordinate, and `hoeffding_lemma` bounds their share
of the exponential by `exp(λ²cᵢ²/8)` times the exponential of the conditional average. What is
left is the exponential of the conditional-average function, which again has bounded differences,
with the constants of the remaining coordinates; so induction over coordinates
(`cube_induction`, `E_option`) multiplies one factor per coordinate. On the event
`t ≤ f x - E f` the indicator is at most `exp(λ(f x - E f - t))` for `λ ≥ 0`, so the fraction is
at most `exp(λ² Σᵢ cᵢ² / 8 - λt)` (`tail_le_exp`); `λ = 4t / Σᵢ cᵢ²` gives the minimum,
`exp(-2t² / Σᵢ cᵢ²)`. The two-sided bound adds the two one-sided bounds along the reflection
`f ↦ -f`. A 1-Lipschitz function has bounded differences `cᵢ = 1`, since flipping one coordinate
moves a point by Hamming distance one. The exponential moment needs no sign or size hypothesis on
the constants, since `|f x - f (flip i x)| ≤ cᵢ` already forces `0 ≤ cᵢ` wherever a point `x`
exists; the tail bounds need `Σᵢ cᵢ² > 0`, because the formula divides by it.

**BRIDGE**. McDiarmid (1989) proved the bound for functions of independent variables with bounded
differences; Azuma (1967) proved it for martingales with bounded increments, of which this is the
independent case. Talagrand (1996) proved the convex-distance inequality for product measures, and
the concentration of Lipschitz functions on the sphere goes back to Lévy.

**THESIS**. In a high-dimensional space built by repetition, any reading that depends only a little
on each coordinate is nearly a constant, which is why a whole can look fixed while its parts vary.
-/

namespace Unification.CubeMcDiarmid

open Unification.CubeFourier
open Unification.CubeHypercontractive
open Unification.CubeInduction

open Finset

open scoped BigOperators

universe u

noncomputable section

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- **DEFINITION**. Flip one coordinate of a cube point: the `i`-th answer is reversed and the
others are kept. -/
def flip (i : ι) (x : ι → Bool) : ι → Bool := Function.update x i !(x i)

/-- **DEFINITION**. Hamming distance: the number of coordinates on which two cube points differ. -/
def hamming (x y : ι → Bool) : ℕ := ∑ i, if x i = y i then 0 else 1

/-! ## Two-point bound and the induction step -/

/-- **THEOREM**. Hoeffding's lemma on two equally likely points: if `|u - v| ≤ c` and
`m = (u + v) / 2`, then the average of `exp(λ(x - m))` over `x = u, v` is at most
`exp(λ²c²/8)`, for every real `λ`. -/
theorem hoeffding_lemma (lam u v c : ℝ) (h : |u - v| ≤ c) :
    (Real.exp (lam * (u - (u + v) / 2)) + Real.exp (lam * (v - (u + v) / 2))) / 2 ≤
      Real.exp (lam ^ 2 * c ^ 2 / 8) := by
  have h1 : (Real.exp (lam * (u - (u + v) / 2)) + Real.exp (lam * (v - (u + v) / 2))) / 2 =
      Real.cosh (lam * (u - v) / 2) := by
    rw [Real.cosh_eq, show lam * (u - (u + v) / 2) = lam * (u - v) / 2 from by ring,
      show lam * (v - (u + v) / 2) = -(lam * (u - v) / 2) from by ring]
  rw [h1]
  have h2 := abs_le.mp h
  have h3 : (u - v) ^ 2 ≤ c ^ 2 := by
    nlinarith [sq_nonneg (u - v - c), sq_nonneg (u - v + c)]
  have h4 : (lam * (u - v) / 2) ^ 2 / 2 = lam ^ 2 * (u - v) ^ 2 / 8 := by ring
  calc Real.cosh (lam * (u - v) / 2) ≤ Real.exp ((lam * (u - v) / 2) ^ 2 / 2) :=
        Real.cosh_le_exp_half_sq _
    _ ≤ Real.exp (lam ^ 2 * c ^ 2 / 8) := by
        rw [h4]
        exact Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (sq_nonneg lam)) (by norm_num))

/-- **THEOREM**. The average of a negated function is the negated average. -/
theorem E_neg (f : (ι → Bool) → ℝ) : E (fun x => -f x) = -E f := by
  rw [show (fun x => -f x) = fun x => (-1 : ℝ) * f x from funext fun x => by ring, E_smul]
  ring

/-- **THEOREM**. Flipping a coordinate of the smaller cube is flipping the same coordinate of
the larger cube, after the new coordinate is prepended. -/
theorem ocons_flip {α : Type u} [DecidableEq α] (b : Bool) (x : α → Bool) (i : α) :
    ocons b (flip i x) = flip (some i) (ocons b x) := by
  funext o
  cases o with
  | none => rfl
  | some j =>
    by_cases h : i = j
    · subst h
      simp [flip]
    · simp [flip, Function.update_of_ne (Ne.symm h),
        Function.update_of_ne (show some j ≠ some i from fun h' => h (Option.some.inj h'.symm))]

/-- **THEOREM**. One induction step: averaging an exponential over the cube with one more
coordinate. Let `f` live on `Option α → Bool`, let `g` be the average of its two sections in the
new coordinate and `c₀` bound their difference. If the average of `exp(λ(g - E g))` is at most
`exp(λ²S/8)`, then the average of `exp(λ(f - E f))` is at most `exp(λ²c₀²/8)` times it. -/
theorem E_exp_option_step {α : Type u} [Fintype α] [DecidableEq α] (f : (Option α → Bool) → ℝ)
    (g : (α → Bool) → ℝ) (c₀ lam S : ℝ)
    (hg : ∀ x, g x = (f (ocons true x) + f (ocons false x)) / 2)
    (hd : ∀ x, |f (ocons true x) - f (ocons false x)| ≤ c₀)
    (ih : E (fun x => Real.exp (lam * (g x - E g))) ≤ Real.exp (lam ^ 2 * S / 8)) :
    E (fun y => Real.exp (lam * (f y - E f))) ≤
      Real.exp (lam ^ 2 * c₀ ^ 2 / 8) * Real.exp (lam ^ 2 * S / 8) := by
  have hμ : E f = E g := by
    rw [E_option f, HC.E_half_add, ← congrArg E (funext hg)]
  rw [hμ] at ⊢
  rw [E_option (fun y => Real.exp (lam * (f y - E g))), HC.E_half_add]
  have hmono : ∀ x : α → Bool,
      (Real.exp (lam * (f (ocons true x) - E g)) + Real.exp (lam * (f (ocons false x) - E g))) / 2 ≤
        Real.exp (lam * (g x - E g)) * Real.exp (lam ^ 2 * c₀ ^ 2 / 8) := by
    intro x
    have h := hoeffding_lemma lam (f (ocons true x)) (f (ocons false x)) c₀ (hd x)
    rw [← hg x] at h
    have e₁ : Real.exp (lam * (f (ocons true x) - E g)) =
        Real.exp (lam * (f (ocons true x) - g x)) * Real.exp (lam * (g x - E g)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e₂ : Real.exp (lam * (f (ocons false x) - E g)) =
        Real.exp (lam * (f (ocons false x) - g x)) * Real.exp (lam * (g x - E g)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e₁, e₂,
      show (Real.exp (lam * (f (ocons true x) - g x)) * Real.exp (lam * (g x - E g)) +
        Real.exp (lam * (f (ocons false x) - g x)) * Real.exp (lam * (g x - E g))) / 2 =
        Real.exp (lam * (g x - E g)) *
          ((Real.exp (lam * (f (ocons true x) - g x)) +
            Real.exp (lam * (f (ocons false x) - g x))) / 2) from by ring]
    exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  calc E (fun x => (Real.exp (lam * (f (ocons true x) - E g)) +
        Real.exp (lam * (f (ocons false x) - E g))) / 2) ≤
        E (fun x => Real.exp (lam * (g x - E g)) * Real.exp (lam ^ 2 * c₀ ^ 2 / 8)) := E_mono hmono
    _ = E (fun x => Real.exp (lam ^ 2 * c₀ ^ 2 / 8) * Real.exp (lam * (g x - E g))) := by
      apply congrArg E
      funext x
      ring
    _ = Real.exp (lam ^ 2 * c₀ ^ 2 / 8) * E (fun x => Real.exp (lam * (g x - E g))) := E_smul _ _
    _ ≤ Real.exp (lam ^ 2 * c₀ ^ 2 / 8) * Real.exp (lam ^ 2 * S / 8) :=
      mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le

/-- **THEOREM**. Flipping one coordinate changes one answer, so a point moved by a flip is at
Hamming distance one from where it started. -/
theorem hamming_flip (x : ι → Bool) (i : ι) : hamming (flip i x) x = 1 := by
  unfold hamming flip
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Function.update_of_ne hj]
  · simp

section Relabel

variable {α : Type u} [DecidableEq α] {β : Type u} [DecidableEq β]

/-- **THEOREM**. Flipping a coordinate commutes with relabelling the coordinates. -/
theorem flip_comp_equiv (e : α ≃ β) (x : α → Bool) (i : α) :
    (flip i x : α → Bool) ∘ e.symm = flip (e i) (x ∘ e.symm) := by
  funext j
  by_cases h : e i = j
  · subst h
    simp [flip]
  · have hi : i ≠ e.symm j := fun h' => h (by rw [h', e.apply_symm_apply])
    simp [flip, Function.update_of_ne (Ne.symm hi), Function.update_of_ne (Ne.symm h)]

end Relabel

/-! ## The exponential moment -/

/-- **THEOREM**. Bounded differences give a bounded exponential moment: if
`|f x - f (flip i x)| ≤ cᵢ` for every point `x` and coordinate `i`, then for every real `λ` the
average of `exp(λ(f - E f))` is at most `exp(λ² Σᵢ cᵢ² / 8)`. -/
theorem E_exp_le_of_bounded_differences (f : (ι → Bool) → ℝ) (c : ι → ℝ) (lam : ℝ)
    (h : ∀ (x : ι → Bool) (i : ι), |f x - f (flip i x)| ≤ c i) :
    E (fun x => Real.exp (lam * (f x - E f))) ≤ Real.exp (lam ^ 2 * (∑ i, c i ^ 2) / 8) := by
  revert lam f c
  refine cube_induction (P := fun α [Fintype α] [DecidableEq α] =>
    ∀ (f : (α → Bool) → ℝ) (c : α → ℝ) (lam : ℝ), (∀ (x : α → Bool) (i : α), |f x - f (flip i x)| ≤ c i) →
      E (fun x => Real.exp (lam * (f x - E f))) ≤ Real.exp (lam ^ 2 * (∑ i, c i ^ 2) / 8)) ?_ ?_ ?_ ι
  · intro α β _ _ _ _ e hα f c lam hd
    have hd' : ∀ (x : α → Bool) (i : α),
        |(fun y : α → Bool => f (y ∘ e.symm)) x -
          (fun y : α → Bool => f (y ∘ e.symm)) (flip i x)| ≤ (c ∘ e) i := by
      intro x i
      have hcomp := flip_comp_equiv e x i
      dsimp only
      rw [hcomp]
      exact hd _ _
    have h1 := hα (fun y : α → Bool => f (y ∘ e.symm)) (c ∘ e) lam hd'
    rw [E_comp_equiv e f,
      E_comp_equiv e (fun z : β → Bool => Real.exp (lam * (f z - E f))),
      show (∑ i : α, (c ∘ e) i ^ 2) = ∑ j : β, c j ^ 2 from
      Equiv.sum_comp e (fun j => c j ^ 2)] at h1
    exact h1
  · intro α _ _ _ f c _ lam
    have hE : E f = f (fun _ => true) := E_of_isEmpty f _
    rw [E_of_isEmpty _ (fun _ => true), hE]
    simp
  · intro α _ _ ih f c lam hd
    have hi := ih (fun x => (f (ocons true x) + f (ocons false x)) / 2) (c ∘ some) lam (by
      intro x i
      have h1 := abs_le.mp (hd (ocons true x) (some i))
      have h2 := abs_le.mp (hd (ocons false x) (some i))
      rw [ocons_flip, ocons_flip, Function.comp_apply, abs_le]
      constructor <;> linarith)
    simp only [Function.comp_apply] at hi
    have hstep := E_exp_option_step f (fun x => (f (ocons true x) + f (ocons false x)) / 2) (c none)
      lam (∑ i, c (some i) ^ 2) (fun x => rfl)
      (by
        intro x
        have h1 : ocons false x = flip none (ocons true x) := by
          funext o; cases o <;> simp [flip]
        rw [h1]
        exact hd (ocons true x) none)
      hi
    refine hstep.trans ?_
    rw [Fintype.sum_option, ← Real.exp_add]
    apply le_of_eq
    congr 2
    ring

/-! ## The tails -/

/-- **THEOREM**. Markov's step with an exponential: for a function with bounded differences
`cᵢ` and `λ ≥ 0`, the fraction of cube points with `t ≤ f x - E f` is at most
`exp(λ² Σᵢ cᵢ² / 8 - λt)`. -/
theorem tail_le_exp (f : (ι → Bool) → ℝ) (c : ι → ℝ)
    (h : ∀ (x : ι → Bool) (i : ι), |f x - f (flip i x)| ≤ c i) {t lam : ℝ} (hlam : 0 ≤ lam) :
    E (fun x => if t ≤ f x - E f then (1 : ℝ) else 0) ≤
      Real.exp (lam ^ 2 * (∑ i, c i ^ 2) / 8 - lam * t) := by
  have hpoint : ∀ x : ι → Bool,
      (if t ≤ f x - E f then (1 : ℝ) else 0) ≤ Real.exp (lam * (f x - E f - t)) := by
    intro x
    split_ifs with hx
    · have h0 : 0 ≤ lam * (f x - E f - t) := mul_nonneg hlam (by linarith)
      calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp (lam * (f x - E f - t)) := Real.exp_le_exp.mpr (by linarith)
    · exact (Real.exp_pos _).le
  calc E (fun x => if t ≤ f x - E f then (1 : ℝ) else 0) ≤
        E (fun x => Real.exp (lam * (f x - E f - t))) := E_mono hpoint
    _ = Real.exp (-(lam * t)) * E (fun x => Real.exp (lam * (f x - E f))) := by
      rw [show (fun x => Real.exp (lam * (f x - E f - t))) =
        fun x => Real.exp (-(lam * t)) * Real.exp (lam * (f x - E f)) from funext fun x => by
          rw [show lam * (f x - E f - t) = lam * (f x - E f) + -(lam * t) from by ring, Real.exp_add]
          ring]
      rw [E_smul]
    _ ≤ Real.exp (-(lam * t)) * Real.exp (lam ^ 2 * (∑ i, c i ^ 2) / 8) :=
      mul_le_mul_of_nonneg_left (E_exp_le_of_bounded_differences f c lam h) (Real.exp_pos _).le
    _ = Real.exp (lam ^ 2 * (∑ i, c i ^ 2) / 8 - lam * t) := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- **THEOREM**. McDiarmid's inequality, one side: if `f` has bounded differences `cᵢ`, `t ≥ 0`
and `Σᵢ cᵢ² > 0`, the fraction of cube points with `t ≤ f x - E f` is at most
`exp(-2t² / Σᵢ cᵢ²)`. -/
theorem mcdiarmid (f : (ι → Bool) → ℝ) (c : ι → ℝ)
    (h : ∀ (x : ι → Bool) (i : ι), |f x - f (flip i x)| ≤ c i)
    (hV : 0 < ∑ i, c i ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    E (fun x => if t ≤ f x - E f then (1 : ℝ) else 0) ≤
      Real.exp (-(2 * t ^ 2 / ∑ i, c i ^ 2)) := by
  have key : ∀ V : ℝ, 0 < V →
      (4 * t / V) ^ 2 * V / 8 - 4 * t / V * t = -(2 * t ^ 2 / V) := by
    intro V hVpos
    field_simp
    ring
  refine (tail_le_exp f c h (lam := 4 * t / ∑ i, c i ^ 2) (div_nonneg (mul_nonneg (by norm_num) ht) hV.le)).trans ?_
  rw [key _ hV]

/-- **THEOREM**. McDiarmid's inequality, two sides: if `f` has bounded differences `cᵢ`, `t ≥ 0`
and `Σᵢ cᵢ² > 0`, the fraction of cube points with `t ≤ |f x - E f|` is at most
`2 exp(-2t² / Σᵢ cᵢ²)`. -/
theorem mcdiarmid_abs (f : (ι → Bool) → ℝ) (c : ι → ℝ)
    (h : ∀ (x : ι → Bool) (i : ι), |f x - f (flip i x)| ≤ c i)
    (hV : 0 < ∑ i, c i ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    E (fun x => if t ≤ |f x - E f| then (1 : ℝ) else 0) ≤
      2 * Real.exp (-(2 * t ^ 2 / ∑ i, c i ^ 2)) := by
  have h1 := mcdiarmid f c h hV ht
  have h2 := mcdiarmid (fun x => -f x) c (by
    intro x i
    show |-f x - -f (flip i x)| ≤ c i
    rw [show (-f x : ℝ) - -f (flip i x) = f (flip i x) - f x from by ring, abs_sub_comm]
    exact h x i) hV ht
  rw [E_neg] at h2
  simp only [show ∀ x : ι → Bool, (-f x : ℝ) - -E f = -(f x - E f) from fun x => by ring] at h2
  have hu : E (fun x => if t ≤ |f x - E f| then (1 : ℝ) else 0) ≤
      E (fun x => (if t ≤ f x - E f then (1 : ℝ) else 0) +
        (if t ≤ -(f x - E f) then (1 : ℝ) else 0)) := by
    apply E_mono
    intro x
    by_cases hx : t ≤ f x - E f
    · simp only [hx, ↓reduceIte]
      split_ifs <;> norm_num
    · by_cases hy : t ≤ -(f x - E f)
      · simp only [hy, ↓reduceIte]
        split_ifs <;> norm_num
      · have hlt : |f x - E f| < t := by
          rw [abs_lt]
          constructor <;> linarith
        simp only [not_le.mpr hlt, hx, hy, ite_false]
        norm_num
  rw [E_add] at hu
  linarith

/-! ## Lipschitz functions in the Hamming distance -/

/-- **THEOREM**. A function that is 1-Lipschitz in the Hamming distance on `n ≥ 1` coordinates
has bounded differences `cᵢ = 1`. The fraction of cube points with `t√n ≤ |f x - E f|` is at
most `2 exp(-2t²)`. -/
theorem lipschitz_hamming_of_ne_zero {n : ℕ} (hn : n ≠ 0) {f : (Fin n → Bool) → ℝ} {t : ℝ}
    (hf : ∀ x y : Fin n → Bool, |f x - f y| ≤ hamming x y) (ht : 0 ≤ t) :
    E (fun x => if t * Real.sqrt n ≤ |f x - E f| then (1 : ℝ) else 0) ≤
      2 * Real.exp (-(2 * t ^ 2)) := by
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  have hs : ∑ i : Fin n, (fun _ : Fin n => (1 : ℝ)) i ^ 2 = n := by simp
  have hd : ∀ (x : Fin n → Bool) (i : Fin n),
      |f x - f (flip i x)| ≤ (fun _ : Fin n => (1 : ℝ)) i := by
    intro x i
    calc |f x - f (flip i x)| = |f (flip i x) - f x| := abs_sub_comm _ _
      _ ≤ hamming (flip i x) x := hf _ _
      _ = ((1 : ℕ) : ℝ) := by rw [hamming_flip]
      _ ≤ (fun _ : Fin n => (1 : ℝ)) i := le_refl _
  have h := mcdiarmid_abs f (fun _ : Fin n => (1 : ℝ)) hd (by rw [hs]; exact Nat.cast_pos.mpr hn')
    (mul_nonneg ht (Real.sqrt_nonneg n))
  rw [hs] at h
  refine h.trans (le_of_eq ?_)
  congr 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  field_simp

/-- **THEOREM**. A function that is 1-Lipschitz in the Hamming distance on `n` coordinates
deviates from its average by more than `t√n` at a fraction of the cube points of at most
`2 exp(-2t²)`, for every `n` and `t ≥ 0`. -/
theorem lipschitz_hamming (n : ℕ) {f : (Fin n → Bool) → ℝ} {t : ℝ}
    (hf : ∀ x y : Fin n → Bool, |f x - f y| ≤ hamming x y) (ht : 0 ≤ t) :
    E (fun x => if t * Real.sqrt n < |f x - E f| then (1 : ℝ) else 0) ≤
      2 * Real.exp (-(2 * t ^ 2)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hE : E f = f (fun _ => true) := E_of_isEmpty f _
    rw [E_of_isEmpty _ (fun _ => true), hE]
    rw [Nat.cast_zero, Real.sqrt_zero]
    simp
    exact (Real.exp_pos _).le
  · calc E (fun x => if t * Real.sqrt n < |f x - E f| then (1 : ℝ) else 0) ≤
          E (fun x => if t * Real.sqrt n ≤ |f x - E f| then (1 : ℝ) else 0) := by
          apply E_mono
          intro x
          split_ifs with h' h''
          · norm_num
          · exfalso; linarith
          · norm_num
          · norm_num
      _ ≤ 2 * Real.exp (-(2 * t ^ 2)) := lipschitz_hamming_of_ne_zero (ne_of_gt hn) hf ht

end

end Unification.CubeMcDiarmid

#print axioms Unification.CubeMcDiarmid.hoeffding_lemma
#print axioms Unification.CubeMcDiarmid.E_neg
#print axioms Unification.CubeMcDiarmid.ocons_flip
#print axioms Unification.CubeMcDiarmid.E_exp_option_step
#print axioms Unification.CubeMcDiarmid.hamming_flip
#print axioms Unification.CubeMcDiarmid.flip_comp_equiv
#print axioms Unification.CubeMcDiarmid.E_exp_le_of_bounded_differences
#print axioms Unification.CubeMcDiarmid.tail_le_exp
#print axioms Unification.CubeMcDiarmid.mcdiarmid
#print axioms Unification.CubeMcDiarmid.mcdiarmid_abs
#print axioms Unification.CubeMcDiarmid.lipschitz_hamming_of_ne_zero
#print axioms Unification.CubeMcDiarmid.lipschitz_hamming

/-
## REPORT

**THEOREM**. New in this module, on top of `Unification.CubeFourier`, `Unification.CubeInduction`,
`Unification.CubeHypercontractive` and `Unification.CubeHoeffding`: `hoeffding_lemma`, `E_neg`,
`ocons_flip`, `E_exp_option_step`, `hamming_flip`, `flip_comp_equiv`,
`E_exp_le_of_bounded_differences`, `tail_le_exp`, `mcdiarmid`, `mcdiarmid_abs`,
`lipschitz_hamming_of_ne_zero` and `lipschitz_hamming`. New definitions: `flip` and `hamming`.
Nothing is ported, and nothing from the earlier modules is reproved. Reused: `E`, `E_mono`,
`E_smul`, `E_add`, `cube_induction`, `E_option`, `ocons`, `E_comp_equiv` and `E_of_isEmpty`;
`HC.E_half_add` from `Unification.CubeHypercontractive`; and `Real.cosh_le_exp_half_sq`, which
`Unification.CubeHoeffding` imports.

`hoeffding_lemma` is stated with `m` written out as `(u + v) / 2`, and needs no hypothesis
`0 ≤ c`: `|u - v| ≤ c` already gives it. `E_exp_le_of_bounded_differences` is the induction over
coordinates that the brief describes. `E_exp_option_step` is one step of it: condition on all but
one coordinate (`E_option`), bound the two remaining values with `hoeffding_lemma`, and multiply
by the exponential of the conditional average, which again has bounded differences
(`ocons_flip`). It does not go through `E_exp_radSum_le`, which is stated for a Rademacher sum.

`tail_le_exp` has the name and the proof of `Unification.CubeHoeffding.tail_le_exp`, which is
stated for a Rademacher sum only; it is restated here for any function with bounded differences,
in its own namespace.

`lipschitz_hamming` is stated with a strict inequality, `t√n < |f x - E f|`, where the brief says
"deviation ≥ t√n". With `t√n ≤ |f x - E f|` the statement would be false at `n = 0`: the cube is
one point, `f - E f` vanishes there, the event is `0 ≤ 0` and holds, the fraction is `1`, and
`2 exp(-2t²)` is below `1` for `t² > (log 2) / 2`. For `n ≥ 1` the non-strict event contains the
strict one, so the same bound `2 exp(-2t²)` holds for the non-strict event there too; that is
`lipschitz_hamming_of_ne_zero`, and `lipschitz_hamming` is proved through it. "1-Lipschitz in the
Hamming distance" is the hypothesis `|f x - f y| ≤ hamming x y`, with `hamming` the number of
coordinates on which `x` and `y` differ.

`mcdiarmid` and `mcdiarmid_abs` carry the hypothesis `Σᵢ cᵢ² > 0` of the brief, since the bound
`exp(-2t² / Σᵢ cᵢ²)` is not defined by that formula at `Σᵢ cᵢ² = 0`. The degenerate case, where
`f` is constant, is not stated as a separate theorem.

In the BRIDGE line Lévy is named without a year: no year for the spherical concentration was
verified while writing this module.

Not weakened: nothing beyond the strict inequality in `lipschitz_hamming`, explained above. Not
proved: nothing else. Every theorem about a cube is proved for every finite index type with
decidable equality, including the empty one; `lipschitz_hamming_of_ne_zero` assumes `n ≠ 0`.
-/
