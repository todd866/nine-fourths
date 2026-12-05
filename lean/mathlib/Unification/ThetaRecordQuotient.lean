import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

/-!
# Closed spans of translated theta records

The centered factor of the 27-state gas on the critical line is
`5/2 + 2 cos(t log 16)`. In the scale coordinate it adds the preceding
and following translates to `5/2` times the original record. We prove that
this operation preserves the closed linear span of the whole two-sided
translation orbit. A projection determined only by that span therefore gives
the same subspace for the original and modified records.
-/

namespace Unification.ThetaRecordQuotient

private theorem bounded_recurrence {a : ℤ → ℂ} {c : ℝ} (hc : 2 < c)
    (hb : BddAbove (Set.range fun k ↦ ‖a k‖))
    (h : ∀ k, (c : ℂ) * a k + a (k - 1) + a (k + 1) = 0) :
    ∀ k, a k = 0 := by
  have hc' : 0 < c := by linarith
  let m := ⨆ k, ‖a k‖
  have hm (k : ℤ) : ‖a k‖ ≤ m := le_ciSup hb k
  have hbound : m ≤ (m + m) / c := by
    apply ciSup_le
    intro k
    apply (le_div_iff₀ hc').2
    have he : (c : ℂ) * a k = -(a (k-1) + a (k+1)) := by
      linear_combination h k
    calc
      ‖a k‖ * c = ‖(c : ℂ) * a k‖ := by simp [abs_of_pos hc', mul_comm]
      _ = ‖a (k-1) + a (k+1)‖ := by rw [he, norm_neg]
      _ ≤ ‖a (k-1)‖ + ‖a (k+1)‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (hm _) (hm _)
  have hmul := (le_div_iff₀ hc').1 hbound
  have hm0 : m ≤ 0 := by
    by_contra! hp
    nlinarith [mul_pos (sub_pos.mpr hc) hp]
  intro k
  exact norm_eq_zero.mp (le_antisymm ((hm k).trans hm0) (norm_nonneg _))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A centered real multiplier `c+2 cos(tL)` in terms of consecutive shifts. -/
def centered (c : ℝ) (x : ℤ → E) (k : ℤ) : E :=
  (c : ℂ) • x k + x (k - 1) + x (k + 1)

private theorem mem_span_orthogonal (v : E) (x : ℤ → E) :
    v ∈ (Submodule.span ℂ (Set.range x))ᗮ ↔ ∀ k, inner ℂ v (x k) = 0 := by
  rw [Submodule.mem_orthogonal']
  constructor
  · intro h k
    exact h _ (Submodule.subset_span ⟨k, rfl⟩)
  · intro h
    have hz : Submodule.span ℂ (Set.range x) ≤ (innerSL ℂ v).ker :=
      Submodule.span_le.mpr fun _ ⟨k, hk⟩ ↦ hk ▸ h k
    exact fun _ hu ↦ hz hu

/-- The statement applies to every bounded orbit, with no spectral hypothesis.
The strict threshold `2<c` gives a gap in the real-frequency multiplier. -/
theorem closed_span_centered [CompleteSpace E] {c : ℝ} (hc : 2 < c)
    (x : ℤ → E) {M : ℝ} (hx : ∀ k, ‖x k‖ ≤ M) :
    (Submodule.span ℂ (Set.range (centered c x))).topologicalClosure =
      (Submodule.span ℂ (Set.range x)).topologicalClosure := by
  have orth : (Submodule.span ℂ (Set.range (centered c x)))ᗮ =
      (Submodule.span ℂ (Set.range x))ᗮ := by
    ext v
    rw [mem_span_orthogonal, mem_span_orthogonal]
    simp only [centered, inner_add_right, inner_smul_right]
    constructor
    · intro h
      apply bounded_recurrence hc _ h
      exact ⟨‖v‖ * M, fun _ ⟨k, hk⟩ ↦ hk ▸
        (norm_inner_le_norm v (x k)).trans (mul_le_mul_of_nonneg_left (hx k) (norm_nonneg _))⟩
    · intro h k
      simp [h]
  rw [← Submodule.orthogonal_orthogonal_eq_closure,
    ← Submodule.orthogonal_orthogonal_eq_closure, orth]

theorem centered_orbit (U : E ≃ₗᵢ[ℂ] E) (v : E) (c : ℝ) (k : ℤ) :
    centered c (fun j : ℤ ↦ (U ^ j) v) k =
      (U ^ k) ((c : ℂ) • v + U⁻¹ v + U v) := by
  simp [centered, sub_eq_add_neg, zpow_add, LinearIsometryEquiv.coe_mul]
  simpa using ((U ^ k).map_smul (c : ℂ) v).symm

/-- All translates of an arbitrary preparation in any complex Hilbert space have
the same closed span after applying the centered 27-state control. -/
theorem control_closed_span [CompleteSpace E] (U : E ≃ₗᵢ[ℂ] E) (v : E) :
    (Submodule.span ℂ (Set.range fun k : ℤ ↦ (U ^ k) ((5/2 : ℂ) • v + U⁻¹ v + U v))).topologicalClosure =
      (Submodule.span ℂ (Set.range fun k : ℤ ↦ (U ^ k) v)).topologicalClosure := by
  have h := closed_span_centered (by norm_num : (2 : ℝ) < 5/2) (fun k : ℤ ↦ (U ^ k) v)
    (M := ‖v‖) (fun k ↦ ((U ^ k).norm_map v).le)
  simpa only [funext (centered_orbit U v (5/2)), Complex.ofReal_div, Complex.ofReal_ofNat] using h

/-- At the alternating phase an unbalanced factor keeps a nonzero amplitude
when `c=5/2`, while the balanced factor `c=2` gives zero. -/
theorem centered_on_alternating (c : ℝ) (x : ℤ → E) (h : ∀ k, x (k+1) = -x k) (k : ℤ) :
    centered c x k = ((c : ℂ) - 2) • x k := by
  have prev : x (k - 1) = -x k := by
    have ha : x k = -x (k - 1) := by simpa using h (k - 1)
    rw [ha, neg_neg]
  rw [centered, prev, h k]
  module

/-- The uncentered 27-state sum on a one-sided dilation space. -/
def oneSided (T : E → E) (f : E) : E :=
  f + (10 : ℂ) • T f + (16 : ℂ) • T (T f)

/-- An adjoint eigenvector at `-1/8` annihilates the entire one-sided record. -/
theorem oneSided_annihilated {T : E → E} {g : E}
    (hT : ∀ f, inner ℂ g (T f) = (-1/8 : ℂ) * inner ℂ g f) (f : E) :
    inner ℂ g (oneSided T f) = 0 := by
  simp only [oneSided, inner_add_right, inner_smul_right, hT]
  ring

/-- With the norms of the dyadic witness, even limits of arbitrary linear
combinations of one-sided records stay a positive distance from the target. -/
theorem oneSided_error_bound {T : E → E} {g target x : E}
    (hT : ∀ f, inner ℂ g (T f) = (-1/8 : ℂ) * inner ℂ g f)
    (hg : ‖g‖^2 = 5/4) (hgt : inner ℂ g target = 5/6)
    (hx : x ∈ (Submodule.span ℂ (Set.range (oneSided T))).topologicalClosure) :
    (5/9 : ℝ) ≤ ‖target - x‖^2 := by
  have hk : Submodule.span ℂ (Set.range (oneSided T)) ≤ (innerSL ℂ g).ker :=
    Submodule.span_le.mpr fun _ ⟨f, hf⟩ ↦ hf ▸ oneSided_annihilated hT f
  have hzero : inner ℂ g x = 0 := Submodule.topologicalClosure_minimal _ hk
    (innerSL ℂ g).isClosed_ker hx
  have hcs : ‖inner ℂ g (target - x)‖ ≤ ‖g‖ * ‖target - x‖ := norm_inner_le_norm _ _
  rw [inner_sub_right, hgt, hzero, sub_zero] at hcs
  have hn : ‖(5/6 : ℂ)‖ = 5/6 := by norm_num [norm_div]
  rw [hn] at hcs
  have hs := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 5/6) hcs
  rw [← sq, ← sq, mul_pow, hg] at hs
  linarith

end Unification.ThetaRecordQuotient
