import Unification.HilbertHydrodynamics.OrbitSector

/-!
# Three sine readings determine an exact time

A single sine coordinate permits both whole turns and reflections. For
three distinct primes, two coordinates must use the same alternative.
Unique factorization excludes the common nonzero turn in either case.
The readings through index four still admit aliases arbitrarily late.
These are exact equalities, with no claim about stability under noise.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Real Unification Unification.Primes

def ClockTurn (p : Nat.Primes) (u : ℝ) : Prop :=
  ∃ m : ℤ, u * modeEnergy p = 2 * π * m

/-- A reflected coincidence gives an odd half turn. Doubling it gives
a whole turn at a nonzero time. -/
theorem clock_sine_cases {p : Nat.Primes} {s t : ℝ}
    (h : sin (s * modeEnergy p) = sin (t * modeEnergy p)) :
    ClockTurn p (t - s) ∨ (2 * (t + s) ≠ 0 ∧ ClockTurn p (2 * (t + s))) := by
  obtain ⟨m, hm | hm⟩ := sin_eq_sin_iff.mp h
  · exact Or.inl ⟨m, by linarith only [hm]⟩
  · have he : 2 * (t + s) * modeEnergy p = 2 * π * ((2*m+1 : ℤ) : ℝ) := by
      push_cast
      linarith only [hm]
    have hn : ((2*m+1 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show 2*m+1 ≠ 0 by omega)
    have hz : 2 * (t + s) ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at he
      exact (mul_ne_zero (by positivity) hn) he.symm
    exact Or.inr ⟨hz, 2*m+1, he⟩

theorem clock_turn_disjoint {p q : Nat.Primes} (hpq : p ≠ q) {u : ℝ}
    (hu : u ≠ 0) (hp : ClockTurn p u) (hq : ClockTurn q u) : False := by
  obtain ⟨m,hm⟩ := hp
  obtain ⟨n,hn⟩ := hq
  exact PrimePhaseCycles.no_common_period hpq hu ⟨m,n,hm,hn⟩

/-- Only one quadrature per prime is needed, even for signed real times. -/
theorem three_prime_sines {p q r : Nat.Primes} (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) {s t : ℝ}
    (hp : sin (s * modeEnergy p) = sin (t * modeEnergy p))
    (hq : sin (s * modeEnergy q) = sin (t * modeEnergy q))
    (hr : sin (s * modeEnergy r) = sin (t * modeEnergy r)) : s = t := by
  by_contra h
  have hdiff := sub_ne_zero.mpr (Ne.symm h)
  rcases clock_sine_cases hp with a | ⟨ha,a⟩
  · rcases clock_sine_cases hq with b | ⟨hb,b⟩
    · exact clock_turn_disjoint hpq hdiff a b
    rcases clock_sine_cases hr with c | ⟨_,c⟩
    · exact clock_turn_disjoint hpr hdiff a c
    exact clock_turn_disjoint hqr hb b c
  · rcases clock_sine_cases hq with b | ⟨_,b⟩
    · rcases clock_sine_cases hr with c | ⟨_,c⟩
      · exact clock_turn_disjoint hqr hdiff b c
      exact clock_turn_disjoint hpr ha a c
    exact clock_turn_disjoint hpq ha a b

theorem log_sine_three {s t : ℝ}
    (h2 : sin (s * log 2) = sin (t * log 2))
    (h3 : sin (s * log 3) = sin (t * log 3))
    (h5 : sin (s * log 5) = sin (t * log 5)) : s = t := by
  apply three_prime_sines (p := ⟨2, by decide⟩) (q := ⟨3, by decide⟩)
    (r := ⟨5, by decide⟩)
  · exact fun h => (by decide : (2 : ℕ) ≠ 3) (congrArg Subtype.val h)
  · exact fun h => (by decide : (2 : ℕ) ≠ 5) (congrArg Subtype.val h)
  · exact fun h => (by decide : (3 : ℕ) ≠ 5) (congrArg Subtype.val h)
  · simpa [modeEnergy] using h2
  · simpa [modeEnergy] using h3
  · simpa [modeEnergy] using h5

/-- One whole turn at 2 also gives two whole turns at 4. Choose the two
angles at 3 to sum to an arbitrarily late odd multiple of π. -/
theorem log_sine_late_alias (lower : ℝ) :
    ∃ s t : ℝ, lower < s ∧ s < t ∧ t - s = 2 * π / log 2 ∧
      ∀ n : ℕ, n ≤ 4 → sin (s * log n) = sin (t * log n) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h3 : 0 < log 3 := log_pos (by norm_num)
  let d := 2 * π / log 2
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨m,hm⟩ := exists_nat_gt ((2 * lower + d) * log 3 / (2 * π))
  let a := (2 * (m : ℝ) + 1) * π / log 3
  have ha : 2 * lower + d < a := by
    unfold a
    apply (lt_div_iff₀ h3).mpr
    have hn := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * π)).mp hm
    linarith only [hn, pi_pos]
  let s := (a - d) / 2
  let t := (a + d) / 2
  have diff : t - s = d := by unfold t s; ring
  have same : (t - s) * log 2 = 2 * π := by rw [diff]; exact div_mul_cancel₀ _ h2.ne'
  have reflected : (t + s) * log 3 = (2 * (m : ℝ) + 1) * π := by
    rw [show t + s = a by unfold t s; ring]
    exact div_mul_cancel₀ _ h3.ne'
  refine ⟨s,t,by unfold s; linarith only [ha], by linarith only [hd,diff], diff, ?_⟩
  intro n hn
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega) with rfl|rfl|rfl|rfl|rfl
  · simp
  · simp
  · apply sin_eq_sin_iff.mpr
    refine ⟨1, Or.inl ?_⟩
    push_cast
    linarith only [same]
  · apply sin_eq_sin_iff.mpr
    refine ⟨m, Or.inr ?_⟩
    push_cast
    linarith only [reflected]
  · have h4 : log 4 = 2 * log 2 := by
      rw [show (4 : ℝ) = 2^2 by norm_num, log_pow]
      norm_num
    apply sin_eq_sin_iff.mpr
    refine ⟨2, Or.inl ?_⟩
    push_cast
    rw [h4]
    linarith only [same]

theorem log_sine_alias :
    ∃ s t : ℝ, s ≠ t ∧ ∀ n : ℕ, n ≤ 4 → sin (s * log n) = sin (t * log n) := by
  obtain ⟨s,t,_,hst,_,he⟩ := log_sine_late_alias 0
  exact ⟨s,t,hst.ne,he⟩

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.clock_sine_cases
#print axioms HilbertSpine.ShearSector.clock_turn_disjoint
#print axioms HilbertSpine.ShearSector.three_prime_sines
#print axioms HilbertSpine.ShearSector.log_sine_three
#print axioms HilbertSpine.ShearSector.log_sine_late_alias
#print axioms HilbertSpine.ShearSector.log_sine_alias
