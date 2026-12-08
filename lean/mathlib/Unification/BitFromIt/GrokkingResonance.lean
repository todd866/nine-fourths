import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Target 5: Grokking as Resonance — Modular Addition via Phase Characters

Formal companion to the paper (*Bit from It: Proofs, Ideas, and Machine-Checked
Mathematics*).

## Scope boundary (mathematics vs. empirical finding vs. philosophical thesis)

- **Proved in Lean here:** Modular addition on `ZMod n` (`n ≠ 0`) is faithfully
  represented by multiplication of unit-circle additive characters (phases)
  `phaseChar n k a = exp (i * 2π k a / n)`:
  1. `phaseChar_add`: addition in `ZMod n` becomes multiplication of phases
     (phase rotation on the unit circle).
  2. `cos_phaseAngle_add`, `sin_phaseAngle_add`: the real and imaginary parts obey
     the exact trigonometric angle-addition circuit (`cos(θ_a + θ_b)`, `sin(θ_a + θ_b)`).
  3. `phaseChar_sum_eq`, `resonanceScore_eq`, `resonanceScore_strict_max`: summing
     character phases across frequencies `k : ZMod n` yields `n` at `c = a + b` and
     `0` at every `c ≠ a + b`, recovering modular addition by exact constructive
     interference (resonance).
- **Empirical literature (cited, not proved here):** Nanda, Chan, Lieberum, Smith &
  Steinhardt (2023, *Progress measures for grokking via mechanistic interpretability*,
  ICLR 2023) observed empirically that small transformers trained past memorisation
  on modular addition `(a + b) mod p` implement this exact Fourier / trigonometric
  phase-rotation algorithm.
- **Philosophical reading (THESIS, recorded in `docs/BIT_FROM_IT.md`, not formalised):**
  Reading grokking/digestion in minds as reorganising internal dynamics into a
  structure in step with the mathematical object is an interpretive thesis beyond
  the algebra proved below.
-/

namespace Unification.BitFromIt.GrokkingResonance

open Finset
open scoped BigOperators

/-! ### 1. Additive phase characters on `ZMod n` -/

/-- Phase angle `2π * (k.val * a.val) / n` associated to frequency `k` and input `a` in `ZMod n`. -/
noncomputable def phaseAngle (n : ℕ) (k a : ZMod n) : ℝ :=
  2 * Real.pi * ((k.val * a.val : ℕ) : ℝ) / (n : ℝ)

/-- Additive phase character `exp (i * 2π k a / n)` on `ZMod n`. -/
noncomputable def phaseChar (n : ℕ) (k a : ZMod n) : ℂ :=
  Complex.exp ((phaseAngle n k a : ℂ) * Complex.I)

/-- Symmetry between frequency `k` and input `a`. -/
theorem phaseAngle_comm (n : ℕ) (k a : ZMod n) :
    phaseAngle n k a = phaseAngle n a k := by
  unfold phaseAngle
  rw [Nat.mul_comm]

theorem phaseChar_comm (n : ℕ) (k a : ZMod n) :
    phaseChar n k a = phaseChar n a k := by
  unfold phaseChar
  rw [phaseAngle_comm]

/-- Zero input maps to phase `1`. -/
theorem phaseChar_zero (n : ℕ) [NeZero n] (k : ZMod n) :
    phaseChar n k 0 = 1 := by
  simp [phaseChar, phaseAngle]

/-- Every phase character lies on the unit circle (`‖phaseChar n k a‖ = 1`). -/
theorem phaseChar_norm (n : ℕ) (k a : ZMod n) :
    ‖phaseChar n k a‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (phaseAngle n k a)

/-- Real part of `phaseChar n k a` is `cos (phaseAngle n k a)`. -/
theorem phaseChar_re (n : ℕ) (k a : ZMod n) :
    (phaseChar n k a).re = Real.cos (phaseAngle n k a) := by
  unfold phaseChar
  rw [Complex.exp_ofReal_mul_I_re]

/-- Imaginary part of `phaseChar n k a` is `sin (phaseAngle n k a)`. -/
theorem phaseChar_im (n : ℕ) (k a : ZMod n) :
    (phaseChar n k a).im = Real.sin (phaseAngle n k a) := by
  unfold phaseChar
  rw [Complex.exp_ofReal_mul_I_im]

/-- **Core homomorphism theorem**: modular addition in `ZMod n` becomes multiplication
of unit-circle phases (rotation). -/
theorem phaseChar_add (n : ℕ) [NeZero n] (k a b : ZMod n) :
    phaseChar n k (a + b) = phaseChar n k a * phaseChar n k b := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hval : (a + b).val = (a.val + b.val) % n := ZMod.val_add a b
  set q : ℕ := (a.val + b.val) / n
  have hdiv : n * q + (a + b).val = a.val + b.val := by
    rw [hval]
    exact Nat.div_add_mod (a.val + b.val) n
  have hdiff : ((phaseAngle n k a : ℂ) + (phaseAngle n k b : ℂ)) * Complex.I =
      (phaseAngle n k (a + b) : ℂ) * Complex.I + ((k.val * q : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    unfold phaseAngle
    push_cast
    have hdivC : (n : ℂ) * (q : ℂ) + ((a + b).val : ℂ) = (a.val : ℂ) + (b.val : ℂ) := by
      exact_mod_cast hdiv
    field_simp [hn]
    rw [← hdivC]
    ring
  unfold phaseChar
  rw [← Complex.exp_add, ← add_mul, hdiff, Complex.exp_add]
  have hper : Complex.exp (((k.val * q : ℕ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
    simpa [Nat.cast_mul] using Complex.exp_nat_mul_two_pi_mul_I (k.val * q)
  rw [hper, mul_one]

/-- Modular subtraction corresponds to multiplication by the complex conjugate phase. -/
theorem phaseChar_sub (n : ℕ) [NeZero n] (k a b : ZMod n) :
    phaseChar n k (a - b) = phaseChar n k a * starRingEnd ℂ (phaseChar n k b) := by
  have hadd : phaseChar n k ((a - b) + b) = phaseChar n k (a - b) * phaseChar n k b :=
    phaseChar_add n k (a - b) b
  rw [sub_add_cancel] at hadd
  have hconj : phaseChar n k b * starRingEnd ℂ (phaseChar n k b) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, phaseChar_norm]
    norm_num
  calc
    phaseChar n k (a - b)
      = phaseChar n k (a - b) * (phaseChar n k b * starRingEnd ℂ (phaseChar n k b)) := by
          rw [hconj, mul_one]
    _ = (phaseChar n k (a - b) * phaseChar n k b) * starRingEnd ℂ (phaseChar n k b) := by
          ring
    _ = phaseChar n k a * starRingEnd ℂ (phaseChar n k b) := by
          rw [← hadd]

/-- **Trigonometric cosine circuit (Nanda et al. 2023)**: real part of `phaseChar_add`. -/
theorem cos_phaseAngle_add (n : ℕ) [NeZero n] (k a b : ZMod n) :
    Real.cos (phaseAngle n k (a + b)) =
      Real.cos (phaseAngle n k a) * Real.cos (phaseAngle n k b) -
      Real.sin (phaseAngle n k a) * Real.sin (phaseAngle n k b) := by
  have h := congrArg Complex.re (phaseChar_add n k a b)
  simpa [Complex.mul_re, phaseChar_re, phaseChar_im] using h

/-- **Trigonometric sine circuit (Nanda et al. 2023)**: imaginary part of `phaseChar_add`. -/
theorem sin_phaseAngle_add (n : ℕ) [NeZero n] (k a b : ZMod n) :
    Real.sin (phaseAngle n k (a + b)) =
      Real.sin (phaseAngle n k a) * Real.cos (phaseAngle n k b) +
      Real.cos (phaseAngle n k a) * Real.sin (phaseAngle n k b) := by
  have h := congrArg Complex.im (phaseChar_add n k a b)
  simpa [Complex.mul_im, phaseChar_re, phaseChar_im, add_comm, mul_comm] using h

/-! ### 2. Character orthogonality and modular-addition resonance readout -/

/-- For every nonzero `x : ZMod n`, the fundamental character `phaseChar n 1 x` is not `1`. -/
theorem phaseChar_one_ne_one_of_ne_zero {n : ℕ} [NeZero n] {x : ZMod n} (hx : x ≠ 0) :
    phaseChar n 1 x ≠ 1 := by
  intro heq
  unfold phaseChar phaseAngle at heq
  rw [Complex.exp_eq_one_iff] at heq
  rcases heq with ⟨m, hm⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have h1val : (1 : ZMod n).val = 1 := by
    have hgt : 1 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · exact absurd h0 (NeZero.ne n)
      · by_contra hle
        have hn1 : n = 1 := by omega
        subst hn1
        exact hx (Subsingleton.elim x 0)
    have : Fact (1 < n) := ⟨hgt⟩
    exact ZMod.val_one n
  have hx_pos : 0 < x.val := by
    by_contra h0
    have hv : x.val = 0 := by omega
    exact hx ((ZMod.val_eq_zero x).mp hv)
  have hx_lt : x.val < n := ZMod.val_lt x
  have him : 2 * Real.pi * (x.val : ℝ) / (n : ℝ) = (m : ℝ) * (2 * Real.pi) := by
    have h := congrArg Complex.im hm
    simpa [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im, h1val] using h
  have hratio : (x.val : ℝ) / (n : ℝ) = (m : ℝ) := by
    have h2pi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
    have hmul : (2 * Real.pi) * ((x.val : ℝ) / (n : ℝ)) = (2 * Real.pi) * (m : ℝ) := by
      rw [← mul_div_assoc, him, mul_comm]
    exact mul_left_cancel₀ h2pi hmul
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    rw [← hratio]
    exact div_pos (Nat.cast_pos.mpr hx_pos) hn_pos
  have hm_lt : (m : ℝ) < 1 := by
    rw [← hratio]
    exact (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hx_lt)
  have hm1 : (0 : ℤ) < m := by exact_mod_cast hm_pos
  have hm2 : m < (1 : ℤ) := by exact_mod_cast hm_lt
  omega

/-- **Character orthogonality on `ZMod n`**: summing `phaseChar n k x` over all
frequencies `k : ZMod n` yields `n` at `x = 0` and cancels identically to `0` at every `x ≠ 0`. -/
theorem phaseChar_sum_eq (n : ℕ) [NeZero n] (x : ZMod n) :
    (∑ k : ZMod n, phaseChar n k x) = if x = 0 then (n : ℂ) else 0 := by
  by_cases hx : x = 0
  · subst hx
    simp [phaseChar_zero, ZMod.card]
  · simp only [hx, ↓reduceIte]
    set S : ℂ := ∑ k : ZMod n, phaseChar n k x
    set ζ : ℂ := phaseChar n 1 x
    have hshift : ζ * S = S := by
      calc
        ζ * S = ∑ k : ZMod n, phaseChar n 1 x * phaseChar n k x := by
            rw [Finset.mul_sum]
        _ = ∑ k : ZMod n, phaseChar n (1 + k) x := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [phaseChar_comm n 1 x, phaseChar_comm n k x, ← phaseChar_add n x 1 k,
              phaseChar_comm n x (1 + k)]
        _ = ∑ k : ZMod n, phaseChar n k x := by
            exact Fintype.sum_equiv (Equiv.addLeft (1 : ZMod n)) _ _ (fun _ => rfl)
        _ = S := rfl
    have hmul0 : (ζ - 1) * S = 0 := by
      calc
        (ζ - 1) * S = ζ * S - S := by ring
        _ = 0 := sub_eq_zero.mpr hshift
    have hne : ζ - 1 ≠ 0 := sub_ne_zero.mpr (phaseChar_one_ne_one_of_ne_zero hx)
    exact (mul_eq_zero.mp hmul0).resolve_left hne

/-- Real-valued Fourier resonance logit for candidate sum `c` given inputs `a, b : ZMod n`:
`∑ k : ZMod n, cos (2π k (a + b - c) / n)`. -/
noncomputable def resonanceScore (n : ℕ) [NeZero n] (a b c : ZMod n) : ℝ :=
  ∑ k : ZMod n, Real.cos (phaseAngle n k (a + b - c))

/-- **Exact trigonometric unembedding form (Nanda et al. 2023)**:
`resonanceScore n a b c` equals the inner product of the rotated phase features
`(cos θ_k(a+b), sin θ_k(a+b))` with the output frequency embedding `(cos θ_k(c), sin θ_k(c))`. -/
theorem resonanceScore_trig_expand (n : ℕ) [NeZero n] (a b c : ZMod n) :
    resonanceScore n a b c =
      ∑ k : ZMod n,
        ((Real.cos (phaseAngle n k a) * Real.cos (phaseAngle n k b) -
          Real.sin (phaseAngle n k a) * Real.sin (phaseAngle n k b)) *
            Real.cos (phaseAngle n k c) +
         (Real.sin (phaseAngle n k a) * Real.cos (phaseAngle n k b) +
          Real.cos (phaseAngle n k a) * Real.sin (phaseAngle n k b)) *
            Real.sin (phaseAngle n k c)) := by
  unfold resonanceScore
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsub := congrArg Complex.re (phaseChar_sub n k (a + b) c)
  rw [phaseChar_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    phaseChar_re, phaseChar_im, phaseChar_re, phaseChar_im,
    cos_phaseAngle_add, sin_phaseAngle_add] at hsub
  linarith

/-- **Constructive interference at the true sum**: `resonanceScore n a b c` equals `n`
when `c = a + b` and vanishes identically for every `c ≠ a + b`. -/
theorem resonanceScore_eq (n : ℕ) [NeZero n] (a b c : ZMod n) :
    resonanceScore n a b c = if c = a + b then (n : ℝ) else 0 := by
  have hre : resonanceScore n a b c = (∑ k : ZMod n, phaseChar n k (a + b - c)).re := by
    unfold resonanceScore
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => (phaseChar_re n k (a + b - c)).symm
  rw [hre, phaseChar_sum_eq]
  have hiff : a + b - c = 0 ↔ c = a + b := by
    constructor
    · intro h; exact (sub_eq_zero.mp h).symm
    · intro h; rw [h, sub_self]
  by_cases hc : c = a + b
  · simp [hc]
  · have h0 : a + b - c ≠ 0 := fun h => hc (hiff.mp h)
    simp [hc, h0]

/-- Modular addition `c = a + b` is uniquely selected as the strict global maximum
of the Fourier resonance score. -/
theorem resonanceScore_strict_max (n : ℕ) [NeZero n] (a b c : ZMod n) (hne : c ≠ a + b) :
    resonanceScore n a b c < resonanceScore n a b (a + b) := by
  rw [resonanceScore_eq, resonanceScore_eq]
  simp only [hne, ↓reduceIte]
  exact Nat.cast_pos.mpr (NeZero.pos n)

end Unification.BitFromIt.GrokkingResonance

#print axioms Unification.BitFromIt.GrokkingResonance.phaseAngle_comm
#print axioms Unification.BitFromIt.GrokkingResonance.phaseChar_comm
#print axioms Unification.BitFromIt.GrokkingResonance.phaseChar_zero
#print axioms Unification.BitFromIt.GrokkingResonance.phaseChar_norm
#print axioms Unification.BitFromIt.GrokkingResonance.phaseChar_re
#print axioms Unification.BitFromIt.GrokkingResonance.phaseChar_im
#print axioms Unification.BitFromIt.GrokkingResonance.phaseChar_add
#print axioms Unification.BitFromIt.GrokkingResonance.phaseChar_sub
#print axioms Unification.BitFromIt.GrokkingResonance.cos_phaseAngle_add
#print axioms Unification.BitFromIt.GrokkingResonance.sin_phaseAngle_add
#print axioms Unification.BitFromIt.GrokkingResonance.phaseChar_one_ne_one_of_ne_zero
#print axioms Unification.BitFromIt.GrokkingResonance.phaseChar_sum_eq
#print axioms Unification.BitFromIt.GrokkingResonance.resonanceScore_trig_expand
#print axioms Unification.BitFromIt.GrokkingResonance.resonanceScore_eq
#print axioms Unification.BitFromIt.GrokkingResonance.resonanceScore_strict_max
