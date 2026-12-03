import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# No product of the whole algebra comes out of a commutator

A small exact case of the "side" question of `note/note.tex`
(Question `q:half`, Proposition `prop:bracket` (c)). There, the product of `m×m` matrices is a
restriction of the bracket when there are linear maps `P`, `Q` from `m×m` to `N×N` matrices and a
linear read-out `ψ` with `ψ(PX * QY - QY * PX) = X * Y`. The note's bound `m² ≤ N² - N` already
excludes `m = N`. What is proved here is the argument behind that endpoint, stated so that it can
be reused: it fails as soon as the first factor reaches the identity matrix.

Standing:
- `product_not_through_bracket` is all that is proved. It assumes `P` surjective, which is what
  `m = N` forces (`P` injective of a space of dimension `N²` into one of dimension `N²`).
- No bound for `m < N` is claimed; the gap between `⌈N/2⌉` and `N - 2` is open.
- Nothing here involves the Laplacian or the Euler–Zeitlin field.
-/

namespace Whole

/-- **No product through a bracket.** If the first factor can be the identity, no linear read-out of
the commutator is a product with a unit. -/
theorem product_not_through_bracket {R : Type*} [CommRing R] [Nontrivial R] {n : Type*}
    [Fintype n] [DecidableEq n] [Nonempty n]
    (P Q ψ : (Matrix n n R) →ₗ[R] Matrix n n R) (hP : Function.Surjective P) :
    ¬ ∀ X Y : Matrix n n R, ψ (P X * Q Y - Q Y * P X) = X * Y := by
  intro h
  obtain ⟨X₀, hX₀⟩ := hP 1
  have hY : ∀ Y : Matrix n n R, X₀ * Y = 0 := by
    intro Y
    have := h X₀ Y
    simp only [hX₀, one_mul, mul_one, sub_self, map_zero] at this
    exact this.symm
  have h1 : X₀ = 0 := by
    rw [← mul_one X₀]
    exact hY 1
  have hP0 : (1 : Matrix n n R) = P 0 := by
    rw [← hX₀, h1]
  rw [map_zero] at hP0
  exact one_ne_zero hP0

end Whole
