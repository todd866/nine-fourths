import Unification.HilbertHydrodynamics.HarmonicPair

/-! Two successive lower energies recover the signed neighbor, even when the sign of the first amplitude is hidden. -/

noncomputable section
namespace HilbertSpine.Harmonic

def decode (A B : ℝ) : ℝ :=
  let D := Real.sqrt (A / B)
  (D ^ 2 - 1 - A) / (2 * D)

theorem decode_gate {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    decode (a ^ 2) (lower a b ^ 2) = b := by
  have hden : 0 < size a b + b := denom_pos a b
  have hlower : lower a b ≠ 0 := by
    intro hz
    have hz' := lower_mul a b
    rw [hz, zero_mul] at hz'
    exact ha hz'.symm
  have hquot : a ^ 2 / lower a b ^ 2 = (size a b + b) ^ 2 := by
    rw [div_eq_iff (pow_ne_zero 2 hlower), mul_comm, ← mul_pow, lower_mul]
  have hD : Real.sqrt (a ^ 2 / lower a b ^ 2) = size a b + b := by
    rw [hquot, Real.sqrt_sq_eq_abs, abs_of_pos hden]
  simp only [decode, hD]
  have hs := size_sq a b
  rw [div_eq_iff (mul_pos (by norm_num : (0:ℝ) < 2) hden).ne']
  linear_combination hs

theorem infer_gate {a b c d : ℝ} (ha : a ≠ 0)
    (h : a ^ 2 = c ^ 2) (hl : lower a b ^ 2 = lower c d ^ 2) :
    b = d ∧ upper a b = upper c d := by
  have hc : c ≠ 0 := by
    intro hc
    apply ha
    nlinarith
  have hab := decode_gate ha b
  have hcd := decode_gate hc d
  have hbd : b = d := by
    calc
      b = decode (a ^ 2) (lower a b ^ 2) := hab.symm
      _ = decode (c ^ 2) (lower c d ^ 2) := by rw [h, hl]
      _ = d := hcd
  refine ⟨hbd, ?_⟩
  subst d
  unfold upper size
  rw [h]

theorem upper_pos {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    0 < upper a b := by
  unfold upper
  exact add_pos_of_nonneg_of_pos hb
    (div_pos (sq_pos_of_pos ha) (denom_pos a b))

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.decode_gate
#print axioms HilbertSpine.Harmonic.infer_gate
#print axioms HilbertSpine.Harmonic.upper_pos
