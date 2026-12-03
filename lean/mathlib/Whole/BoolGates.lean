import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Binary Boolean gates over the two-element field

A step from the arithmetic model of `Whole/ZeitlinHardness.lean` to gates. Over `ZMod 2` every
binary Boolean gate is one multiplication of its two inputs plus a linear form. So a circuit of
two-input Boolean gates on bits is an arithmetic circuit over `ZMod 2` with at most one
multiplication per gate.

Standing of what is proved here, so that no name is read for more than it says:
- `zmod_two_gate` is the gate lemma, and it is all that is proved.
- The passage from an arithmetic circuit to the products-of-linear-forms normal form of
  `Separated` (the homogeneous-component step, Strassen) is NOT formalised, here or in
  `Whole/ZeitlinHardness.lean`; the factor of two it costs is used in the note by hand only.
- No lower bound on the number of Boolean gates for the Euler–Zeitlin field is claimed. The
  note's Theorem A is not stated over `ZMod 2`.
-/

namespace Whole

/-- **Gate lemma.** Every binary gate on the two-element field is a linear form in its inputs
plus a multiple of their product. -/
theorem zmod_two_gate (g : ZMod 2 → ZMod 2 → ZMod 2) :
    ∃ a b c d : ZMod 2, ∀ x y : ZMod 2,
      g x y = a + b * x + c * y + d * (x * y) := by
  refine ⟨g 0 0, g 1 0 - g 0 0, g 0 1 - g 0 0, g 1 1 - g 1 0 - g 0 1 + g 0 0, ?_⟩
  intro x y
  have hx : x = 0 ∨ x = 1 := by decide +revert
  have hy : y = 0 ∨ y = 1 := by decide +revert
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp only [hx, hy] <;> ring

/-- A gate is a linear form of its inputs exactly when the product coefficient is zero, and then
the linear form is the one written with the gate's own values. -/
theorem zmod_two_gate_coeff (g : ZMod 2 → ZMod 2 → ZMod 2) (a b c d : ZMod 2)
    (h : ∀ x y : ZMod 2, g x y = a + b * x + c * y + d * (x * y)) :
    d = 0 ↔ ∀ x y : ZMod 2, g x y = g 0 0 + (g 1 0 - g 0 0) * x + (g 0 1 - g 0 0) * y := by
  constructor
  · intro hd x y
    have h0 : g 0 0 = a := by rw [h 0 0]; ring
    have h1 : g 1 0 = a + b := by rw [h 1 0]; ring
    have h2 : g 0 1 = a + c := by rw [h 0 1]; ring
    rw [h x y, h0, h1, h2, hd]
    ring
  · intro hlin
    rw [h 0 0, h 1 0, h 0 1] at hlin
    have := hlin 1 1
    rw [h 1 1] at this
    linear_combination this

end Whole
