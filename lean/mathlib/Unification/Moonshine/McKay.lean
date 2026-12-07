import Unification.Moonshine.GradedCount
import Unification.Moonshine.JCoefficients
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Sqrt

/-! Identity traces, published moonshine inputs, and elementary partition growth. -/

namespace Unification.Moonshine

open Filter Topology PowerSeries
open scoped BigOperators

/-- Character degrees at the identity (class 1A) in the ATLAS of Finite Groups
(Conway, Curtis, Norton, Parker and Wilson, 1985). The decompositions are those
of monstrous moonshine (Conway and Norton, 1979, DOI 10.1112/blms/11.3.308). -/
def monsterDegrees : Fin 4 → ℕ := ![1, 196883, 21296876, 842609326]

theorem mckay_q1 : 196884 = monsterDegrees 0 + monsterDegrees 1 := by decide

theorem mckay_q2 : 21493760 = monsterDegrees 0 + monsterDegrees 1 + monsterDegrees 2 := by decide

theorem mckay_q3 :
    864299970 =
      2 * monsterDegrees 0 + 2 * monsterDegrees 1 + monsterDegrees 2 + monsterDegrees 3 := by
  decide

/-- Identity-element part of Borcherds' moonshine theorem, for the Monster group:
the FLM module has a linear action at every weight and graded trace `j - 744`.
With grade equal to conformal weight, the power series is `q(j - 744)`.
Borcherds (1992), DOI 10.1007/BF01232032. This structure is a cited hypothesis. -/
structure BorcherdsIdentityTrace (Monster : Type*) [Group Monster] where
  whole : GradedWhole.{0,0} ℂ
  action : ∀ n, Monster →* (whole.cut n ≃ₗ[ℂ] whole.cut n)
  character : whole.series.map (Int.castRingHom ℂ) = analyticQJ - C (744 : ℂ) * X

/-- Cited Rademacher/Petersson growth of the positive-index coefficients of `j`.
Petersson (1932), DOI 10.1007/BF02547776, and Rademacher (1938), DOI 10.2307/2371313. -/
def RademacherPeterssonGrowth : Prop :=
  Tendsto (fun n : ℕ ↦ (analyticQJ.coeff (n + 1)).re /
    (Real.exp (4 * Real.pi * Real.sqrt (n : ℝ)) /
      (Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 4)))) atTop (𝓝 1)

private def selectedParts {m : ℕ} (s : Finset (Fin m)) : Multiset ℕ :=
  s.val.map fun i ↦ i.val + 2

private theorem selectedParts_sum_le {m : ℕ} (s : Finset (Fin m)) :
    (selectedParts s).sum ≤ m * (m + 1) := by
  calc
    (selectedParts s).sum ≤ (selectedParts s).card • (m + 1) := by
      apply Multiset.sum_le_card_nsmul
      simp only [selectedParts, Multiset.mem_map]
      rintro _ ⟨i, _, rfl⟩
      omega
    _ ≤ m * (m + 1) := by
      simpa [selectedParts, nsmul_eq_mul] using
        Nat.mul_le_mul_right (m + 1) (card_finset_fin_le s)

private def paddedPartition {m n : ℕ} (h : m * (m + 1) ≤ n) (s : Finset (Fin m)) :
    Nat.Partition n :=
  Nat.Partition.ofSums n
    (selectedParts s + Multiset.replicate (n - (selectedParts s).sum) 1) (by
      have hs := (selectedParts_sum_le s).trans h
      simp [Nat.add_sub_of_le hs])

private theorem mem_paddedPartition {m n : ℕ} (h : m * (m + 1) ≤ n)
    (s : Finset (Fin m)) (i : Fin m) :
    i.val + 2 ∈ (paddedPartition h s).parts ↔ i ∈ s := by
  simp only [paddedPartition, Nat.Partition.ofSums, Multiset.mem_filter, Multiset.mem_add,
    Multiset.mem_replicate, selectedParts, Multiset.mem_map, Finset.mem_val]
  constructor
  · rintro ⟨⟨j, hj, hji⟩ | ⟨_, hi⟩, _⟩
    · rwa [show j = i from Fin.ext (by omega)] at hj
    · omega
  · intro hi
    exact ⟨Or.inl ⟨i, hi, rfl⟩, by omega⟩

/-- Every subset of `{2, …, m+1}` can be read back from a partition padded with ones. -/
theorem partition_lower_bound {m n : ℕ} (h : m * (m + 1) ≤ n) :
    2 ^ m ≤ Fintype.card (Nat.Partition n) := by
  have hi : Function.Injective (paddedPartition h) := by
    intro s t eq
    ext i
    rw [← mem_paddedPartition h s i, ← mem_paddedPartition h t i, eq]
  simpa using Fintype.card_le_of_injective (paddedPartition h) hi

/-- Ordinary partition counts eventually exceed every fixed polynomial bound. -/
theorem partitions_exceed_polynomials (C : ℝ) (hC : 0 ≤ C) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ d < Fintype.card (Nat.Partition n) := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt (2 * d) (by norm_num : 1 < (2 : ℝ))).const_mul
    (C * 9 ^ d)
  simp only [mul_zero] at ht
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_order.1 ht).2 1 zero_lt_one)
  refine eventually_atTop.mpr ⟨(max M 1 + 1) ^ 2, fun n hn ↦ ?_⟩
  let m := n.sqrt - 1
  have hm : max M 1 ≤ m := by
    have := Nat.le_sqrt'.mpr hn
    dsimp [m]
    omega
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hms : m + 1 = n.sqrt := by dsimp [m] at *; omega
  have hlo : m * (m + 1) ≤ n := by
    calc
      m * (m + 1) ≤ (m + 1) ^ 2 := by rw [pow_two]; gcongr; omega
      _ ≤ n := hms ▸ Nat.sqrt_le' n
  have hhi : n ≤ 9 * m ^ 2 := by
    have hs : n < (m + 2) ^ 2 := by
      have hs := Nat.lt_succ_sqrt' n
      rw [← hms] at hs
      exact hs
    calc
      n ≤ (m + 2) ^ 2 := hs.le
      _ ≤ (3 * m) ^ 2 := Nat.pow_le_pow_left (by omega) _
      _ = 9 * m ^ 2 := by ring
  calc
    C * (n : ℝ) ^ d ≤ C * (9 * (m : ℝ) ^ 2) ^ d := by
      have hcast : (n : ℝ) ≤ 9 * (m : ℝ) ^ 2 := by exact_mod_cast hhi
      gcongr
    _ = C * 9 ^ d * (m : ℝ) ^ (2 * d) := by rw [mul_pow, pow_mul]; ring
    _ < (2 : ℝ) ^ m := by
      have h' := hM m (le_trans (le_max_left _ _) hm)
      change C * 9 ^ d * ((m : ℝ) ^ (2 * d) / 2 ^ m) < 1 at h'
      rwa [← mul_div_assoc, div_lt_one (by positivity)] at h'
    _ ≤ Fintype.card (Nat.Partition n) := by exact_mod_cast partition_lower_bound hlo

private def emptyColouredPartition : (k : ℕ) → ColouredPartition k 0
  | 0 => ⟨0, by decide⟩
  | k + 1 => ⟨⟨(0, 0), by simp⟩, Nat.Partition.indiscrete 0, emptyColouredPartition k⟩

/-- Assign all parts to one colour to embed ordinary partitions. -/
theorem partition_card_le_coloured (k n : ℕ) :
    Fintype.card (Nat.Partition n) ≤ Fintype.card (ColouredPartition (k + 1) n) := by
  let weight : Finset.HasAntidiagonal.antidiagonal n := ⟨(n, 0), by simp⟩
  let colour : Nat.Partition n → ColouredPartition (k + 1) n :=
    fun p ↦ ⟨weight, p, emptyColouredPartition k⟩
  apply Fintype.card_le_of_injective colour
  intro p q h
  have hp : (p, emptyColouredPartition k) = (q, emptyColouredPartition k) :=
    @sigma_mk_injective _
      (fun i : Finset.HasAntidiagonal.antidiagonal n ↦
        Nat.Partition i.val.1 × ColouredPartition k i.val.2) weight _ _ h
  exact congrArg Prod.fst hp

theorem oscillator_coeffs_exceed_polynomials (k : ℕ) (C : ℝ) (hC : 0 ≤ C) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      C * (n : ℝ) ^ d < ((oscillatorWhole ℚ (k + 1)).series.coeff n : ℝ) := by
  filter_upwards [partitions_exceed_polynomials C hC d] with n hn
  rw [GradedWhole.coeff_series, finrank_oscillatorCut, Int.cast_natCast]
  exact hn.trans_le (by exact_mod_cast partition_card_le_coloured k n)

#print axioms mckay_q1
#print axioms mckay_q2
#print axioms mckay_q3
#print axioms selectedParts_sum_le
#print axioms mem_paddedPartition
#print axioms partition_lower_bound
#print axioms partitions_exceed_polynomials
#print axioms partition_card_le_coloured
#print axioms oscillator_coeffs_exceed_polynomials

end Unification.Moonshine
