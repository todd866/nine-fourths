import Unification.Primes
import Unification.ClockTraceCounting
import Mathlib.Topology.Order.Real

/-! # Relative scales from prime-gas energy gaps

A difference of occupation energies gives a relative phase frequency. In the
energy units fixed by log p, exponentiation recovers the positive rational
ratio of the two labels. The resulting dense set determines any continuous
real-valued scale calibration. A Hilbert-space representation of dilations
requires a choice of measure and action in addition to this scalar calibration.
-/

namespace Unification.ClockRecordScale

open Primes CyclicTimeRecord Set

/-- The occupation state of a positive integer has energy log n. -/
noncomputable def energy (n : ℕ+) : ℝ := gasEnergy (primeFactorization n)

theorem energy_eq (n : ℕ+) : energy n = Real.log (n : ℝ) := gasEnergy_factorization n

noncomputable def gap (m n : ℕ+) : ℝ := energy m - energy n

/-- The relative phase from two occupied energy blocks runs at their gap frequency. -/
theorem gap_phase (m n : ℕ+) (t : ℝ) :
    ShearClockGenerator.phase (gap m n) t =
      ShearClockGenerator.phase (Real.log (m : ℝ)) t /
        ShearClockGenerator.phase (Real.log (n : ℝ)) t := by
  simp only [gap, energy_eq, ShearClockGenerator.phase, ← Complex.exp_sub, Complex.ofReal_sub]
  congr 1
  ring

theorem exp_gap (m n : ℕ+) : Real.exp (gap m n) = (m : ℝ) / (n : ℝ) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast m.pos
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  rw [gap, energy_eq, energy_eq, Real.exp_sub, Real.exp_log hm, Real.exp_log hn]

/-- Following a middle label composes the relative scales multiplicatively. -/
theorem compose_scales (m n k : ℕ+) :
    Real.exp (gap m n) * Real.exp (gap n k) = Real.exp (gap m k) := by
  rw [← Real.exp_add]
  congr 1
  unfold gap
  ring

/-- Occupation energy after coupling the independent 27-state spectator. -/
noncomputable def dressedEnergy (p : ℕ+ × Ancilla) : ℝ :=
  energy p.1 + Real.log (scale p.2)

private theorem scale_pos (a : Ancilla) : 0 < scale a := by
  rcases a with a | a | a <;> norm_num [scale]

/-- Dressing changes degeneracies; every total energy still has an integer label. -/
theorem common_energies : range dressedEnergy = range energy := by
  ext y
  constructor
  · rintro ⟨⟨n,a⟩, rfl⟩
    let m : ℕ := (n : ℕ) * scale a
    have hm : 0 < m := Nat.mul_pos n.pos (scale_pos a)
    refine ⟨m.toPNat hm, ?_⟩
    rw [dressedEnergy, energy_eq, energy_eq]
    change Real.log (m : ℝ) = Real.log (n : ℝ) + Real.log (scale a)
    unfold m
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr n.ne_zero)
      (Nat.cast_ne_zero.mpr (scale_pos a).ne')]
  · rintro ⟨n, rfl⟩
    exact ⟨(n, Sum.inl ()), by simp [dressedEnergy, scale]⟩

/-- Differences between attainable energy levels agree in the two gases. -/
theorem common_gaps :
    range (fun p : (ℕ+ × Ancilla) × (ℕ+ × Ancilla) => dressedEnergy p.1 - dressedEnergy p.2) =
      range (fun p : ℕ+ × ℕ+ => gap p.1 p.2) := by
  ext y
  constructor
  · rintro ⟨⟨a,b⟩, rfl⟩
    obtain ⟨m, hm⟩ := common_energies ▸ (mem_range_self a : dressedEnergy a ∈ range dressedEnergy)
    obtain ⟨n, hn⟩ := common_energies ▸ (mem_range_self b : dressedEnergy b ∈ range dressedEnergy)
    exact ⟨(m,n), congrArg₂ (· - ·) hm hn⟩
  · rintro ⟨⟨m,n⟩,rfl⟩
    obtain ⟨a, ha⟩ := common_energies.symm ▸ (mem_range_self m : energy m ∈ range energy)
    obtain ⟨b, hb⟩ := common_energies.symm ▸ (mem_range_self n : energy n ∈ range energy)
    exact ⟨(a,b), congrArg₂ (· - ·) ha hb⟩

/-- Every positive rational scale occurs as an exponentiated occupation-energy gap. -/
theorem realize_rational {q : ℚ} (hq : 0 < q) :
    ∃ m n : ℕ+, Real.exp (gap m n) = (q : ℝ) := by
  have hn : 0 < q.num := Rat.num_pos.mpr hq
  refine ⟨q.num.toNat.toPNat (by omega), q.den.toPNat q.pos, ?_⟩
  rw [exp_gap, Rat.cast_def]
  change (q.num.toNat : ℝ) / q.den = (q.num : ℝ) / q.den
  have hnum : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg hn.le
  exact congrArg (· / (q.den : ℝ)) (by exact_mod_cast hnum)

/-- Every open interval of positive real scales contains an exact record ratio. -/
theorem scales_between {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ m n : ℕ+, a < Real.exp (gap m n) ∧ Real.exp (gap m n) < b := by
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn hab
  have hq : 0 < q := by exact_mod_cast (ha.trans_lt h₁)
  obtain ⟨m,n,he⟩ := realize_rational hq
  exact ⟨m,n,he ▸ h₁,he ▸ h₂⟩

theorem gaps_dense : Dense (range (fun p : ℕ+ × ℕ+ => gap p.1 p.2)) := by
  apply dense_of_exists_between
  intro a b hab
  obtain ⟨m,n,hl,hu⟩ := scales_between (Real.exp_pos a).le (Real.exp_lt_exp.mpr hab)
  exact ⟨gap m n, ⟨(m,n),rfl⟩, Real.exp_lt_exp.mp hl, Real.exp_lt_exp.mp hu⟩

/-- The calibration on exact energy gaps uniquely determines a continuous extension. -/
theorem unique_continuous_scale {F : ℝ → ℝ} (hF : Continuous F)
    (h : ∀ m n : ℕ+, F (gap m n) = (m : ℝ)/(n : ℝ)) : F = Real.exp := by
  apply Continuous.ext_on gaps_dense hF Real.continuous_exp
  rintro _ ⟨⟨m,n⟩,rfl⟩
  exact (h m n).trans (exp_gap m n).symm

/-- Rank counts distinct angular frequencies up to and including the cutoff T. -/
noncomputable def rank (T : ℝ) : ℕ :=
  (ClockTraceCounting.distinctModes (ClockTraceCounting.cutoff T)).card

theorem rank_energy (m : ℕ+) : rank (energy m) = (m : ℕ) := by
  rw [rank, ClockTraceCounting.distinct_count, ClockTraceCounting.cutoff, energy_eq,
    Real.exp_log (by exact_mod_cast m.pos), Nat.floor_natCast]

/-- Adding an occupation state to the original occupation concatenates their labels. -/
theorem rank_concat (n m : ℕ+) :
    rank (gasEnergy (primeFactorization n + primeFactorization m)) = (n : ℕ)*(m : ℕ) := by
  rw [← primeFactorization_mul]
  exact (rank_energy (n*m)).trans (PNat.mul_coe n m)

/-- The signed interval from one frequency to another uses their observed ranks. -/
noncomputable def rankInterval (a b : ℕ+) : ℤ := (rank (energy b) : ℤ) - rank (energy a)

theorem rankInterval_eq (a b : ℕ+) : rankInterval a b = ((b : ℕ) : ℤ) - ((a : ℕ) : ℤ) := by
  simp only [rankInterval, rank_energy]

theorem rankInterval_add (a b c : ℕ+) :
    rankInterval a b + rankInterval b c = rankInterval a c := by
  simp only [rankInterval_eq]
  ring

/-- Adding the same occupation n to both endpoints multiplies their signed interval by n. -/
theorem rankInterval_concat (n a b : ℕ+) :
    rankInterval (n*a) (n*b) = ((n : ℕ) : ℤ) * rankInterval a b := by
  simp only [rankInterval_eq, PNat.mul_coe, Nat.cast_mul]
  ring

theorem rankInterval_surjective (z : ℤ) : ∃ a b : ℕ+, rankInterval a b = z := by
  cases z with
  | ofNat k =>
    refine ⟨1, k.succPNat, ?_⟩
    rw [rankInterval_eq, PNat.one_coe, Nat.succPNat_coe]
    change (k.succ : ℤ) - 1 = (k : ℤ)
    simp
  | negSucc k =>
    refine ⟨(k+1).succPNat, 1, ?_⟩
    rw [rankInterval_eq, PNat.one_coe, Nat.succPNat_coe]
    omega

/-- For comparison, the full basis trace counts all microscopic copies. -/
def fullInterval (a b : ℕ+) : ℤ :=
  (ClockTraceCounting.fullCount (b : ℕ) : ℤ) - ClockTraceCounting.fullCount (a : ℕ)

theorem full_doubling_witness :
    fullInterval 6 7 = 1 ∧ fullInterval 7 8 = 1 ∧
    fullInterval 12 14 = 2 ∧ fullInterval 14 16 = 12 := by
  norm_num [fullInterval, ClockTraceCounting.full_count_exact]

/-- Identical full-count intervals can give different intervals after doubling both endpoints. -/
theorem full_doubling_no_map : ¬ ∃ F : ℤ → ℤ,
    ∀ a b : ℕ+, fullInterval (2*a) (2*b) = F (fullInterval a b) := by
  rintro ⟨F, hF⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := full_doubling_witness
  have ha := hF 6 7
  have hb := hF 7 8
  change fullInterval 12 14 = F (fullInterval 6 7) at ha
  change fullInterval 14 16 = F (fullInterval 7 8) at hb
  rw [h₁,h₃] at ha
  rw [h₂,h₄] at hb
  omega

/-- Normalized fraction of distinct labels at rank at most xN inside the first N. -/
noncomputable def rankCDF (N : ℕ) (x : ℝ) : ℝ :=
  ((ClockTraceCounting.distinctModes (min N ⌊x*N⌋₊)).card : ℝ) / N

theorem rankCDF_error {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ x - rankCDF N x ∧ x - rankCDF N x < 1/(N : ℝ) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hfloor := Nat.floor_le (mul_nonneg hx.1 hn.le)
  have hceil := Nat.lt_floor_add_one (x*(N : ℝ))
  have hcap : ⌊x*N⌋₊ ≤ N :=
    Nat.floor_le_of_le ((mul_le_mul_of_nonneg_right hx.2 hn.le).trans_eq (one_mul _))
  rw [rankCDF, ClockTraceCounting.distinct_count, min_eq_right hcap]
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ hn).mpr hfloor)
  · rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hn]
    linarith

end Unification.ClockRecordScale

#print axioms Unification.ClockRecordScale.energy_eq
#print axioms Unification.ClockRecordScale.gap_phase
#print axioms Unification.ClockRecordScale.exp_gap
#print axioms Unification.ClockRecordScale.compose_scales
#print axioms Unification.ClockRecordScale.common_energies
#print axioms Unification.ClockRecordScale.common_gaps
#print axioms Unification.ClockRecordScale.realize_rational
#print axioms Unification.ClockRecordScale.scales_between
#print axioms Unification.ClockRecordScale.gaps_dense
#print axioms Unification.ClockRecordScale.unique_continuous_scale
#print axioms Unification.ClockRecordScale.rank_energy
#print axioms Unification.ClockRecordScale.rank_concat
#print axioms Unification.ClockRecordScale.rankInterval_eq
#print axioms Unification.ClockRecordScale.rankInterval_add
#print axioms Unification.ClockRecordScale.rankInterval_concat
#print axioms Unification.ClockRecordScale.rankInterval_surjective
#print axioms Unification.ClockRecordScale.full_doubling_witness
#print axioms Unification.ClockRecordScale.full_doubling_no_map
#print axioms Unification.ClockRecordScale.rankCDF_error
