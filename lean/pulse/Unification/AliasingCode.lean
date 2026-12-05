import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith

/-!
# Fourier aliasing on a finite grid

**Reading.** A record of the whole with `N` equally spaced samples distinguishes exactly `N`
integer Fourier modes up to equality of their samples. The infinitely many continuum modes
fall into collision classes indexed by `ℤ/Nℤ`. In this reading, the finite sampling record
forces collisions, and their residue classes form the code.
-/

namespace Unification.AliasingCode

variable (N : ℕ) [NeZero N]

/-- The complex samples of the integer Fourier mode `k` on the cyclic grid. -/
noncomputable def e (k : ℤ) (x : ZMod N) : ℂ :=
  ZMod.stdAddChar ((k : ZMod N) * x)

/-- At the grid point represented by `x.val`, the mode has its usual exponential value. -/
theorem e_apply_exp (k : ℤ) (x : ZMod N) :
    e N k x = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * k * x.val / N) := by
  unfold e
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [← Int.cast_natCast, ← Int.cast_mul, ZMod.stdAddChar_coe]
  simp only [Int.cast_mul, Int.cast_natCast, mul_assoc]

/-- Two sampled modes coincide exactly when their integer labels have the same residue. -/
theorem alias_iff (k l : ℤ) : e N k = e N l ↔ (k : ZMod N) = (l : ZMod N) := by
  constructor
  · intro h
    apply ZMod.injective_stdAddChar
    simpa only [e, mul_one] using congrFun h (1 : ZMod N)
  · intro h
    funext x
    simp only [e, h]

/-- Adding one grid period to the frequency leaves every sample unchanged. -/
theorem alias_eq (k : ℤ) : e N (k + N) = e N k := by
  apply (alias_iff N _ _).mpr
  simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]

/-- The collision class of `k` consists of the labels differing from `k` by a multiple of `N`. -/
theorem alias_iff_dvd (k l : ℤ) : e N k = e N l ↔ (N : ℤ) ∣ k - l :=
  (alias_iff N k l).trans (by
    rw [eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub])

/-- Each residue names exactly one distinct sampled mode. -/
noncomputable def aliasClassesEquiv : ZMod N ≃ Set.range (e N) := by
  let f (a : ZMod N) : Set.range (e N) := ⟨e N (ZMod.cast a), ⟨_, rfl⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b h
    have hab := (alias_iff N (ZMod.cast a) (ZMod.cast b)).mp (Subtype.ext_iff.mp h)
    simpa only [ZMod.intCast_zmod_cast] using hab
  · rintro ⟨_, k, rfl⟩
    exact ⟨(k : ZMod N), Subtype.ext ((alias_iff N _ _).mpr (ZMod.intCast_zmod_cast _))⟩

/-- The cyclic sampling grid distinguishes exactly `N` sampled modes. -/
theorem alias_classes_card : Nat.card (Set.range (e N)) = N :=
  (Nat.card_congr (aliasClassesEquiv N).symm).trans (Nat.card_zmod N)

/-- Integer frequencies strictly inside the symmetric Nyquist band have distinct samples. -/
theorem band_limited_injective : Set.InjOn (e N) {k : ℤ | |(k : ℝ)| < (N : ℝ) / 2} := by
  intro k hk l hl h
  change |(k : ℝ)| < (N : ℝ) / 2 at hk
  change |(l : ℝ)| < (N : ℝ) / 2 at hl
  have hkl : |(k : ℝ) - (l : ℝ)| < (N : ℝ) := by
    obtain ⟨hklo, hkhi⟩ := abs_lt.mp hk
    obtain ⟨hllo, hlhi⟩ := abs_lt.mp hl
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hsmall : (k - l).natAbs < (N : ℤ).natAbs := by
    rw [Int.natAbs_natCast]
    have hreal : ((k - l).natAbs : ℝ) < (N : ℝ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub]
      exact hkl
    exact_mod_cast hreal
  exact sub_eq_zero.mp
    (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((alias_iff_dvd N k l).mp h) hsmall)

end Unification.AliasingCode

#print axioms Unification.AliasingCode.e_apply_exp
#print axioms Unification.AliasingCode.alias_iff
#print axioms Unification.AliasingCode.alias_eq
#print axioms Unification.AliasingCode.alias_iff_dvd
#print axioms Unification.AliasingCode.aliasClassesEquiv
#print axioms Unification.AliasingCode.alias_classes_card
#print axioms Unification.AliasingCode.band_limited_injective
