import DimensionalUnification.Core.Heat

/-!
# Records and baths in a thermal state

What the second law and the first law need: relative entropy, the Gibbs state of a finite bath, and its entropy. These began in the
chapters `S0`, `S1` and `S3`, and keep their names.

* `gibbs_ineq_nonneg`, `relEntropy_eq_zero_iff`: relative entropy is never negative, and it is zero only between equal states.
* `gibbsDist`, `shannonEntropy_gibbsDist`: the thermal state, whose entropy is `β` times its mean energy plus `log Z`.
* `reversible_bijection_zero_entropy_change`: a reversible step keeps entropy.
-/

namespace DimensionalUnification.S0

open scoped BigOperators

namespace ProbDist

variable {Ω : Type*} [Fintype Ω]

@[ext] theorem ext {p q : ProbDist Ω} (h : ∀ x, p.prob x = q.prob x) : p = q := by
  cases p; cases q
  congr
  funext x
  exact h x

/-- The homogeneous (uniform) distribution over a nonempty finite type. -/
noncomputable def uniform [Nonempty Ω] : ProbDist Ω where
  prob _ := 1 / (Fintype.card Ω : ℝ)
  nonneg _ := by positivity
  sum_eq_one := by
    have hc : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [hc]

/-- Pushforward of a distribution along a bijection `U : Ω ≃ Ω`. -/
def mapEquiv (U : Ω ≃ Ω) (p : ProbDist Ω) : ProbDist Ω where
  prob y := p.prob (U.symm y)
  nonneg y := p.nonneg (U.symm y)
  sum_eq_one := by
    rw [Equiv.sum_comp U.symm]
    exact p.sum_eq_one

end ProbDist

/-- Relative entropy (KL divergence) in nats: `D(p ‖ q) = ∑ x, p(x) log(p(x) / q(x))`. -/
noncomputable def relEntropy {Ω : Type*} [Fintype Ω] (p q : ProbDist Ω) : ℝ :=
  ∑ x, p.prob x * Real.log (p.prob x / q.prob x)

/-- **Gibbs' inequality (`0 ≤ D(p ‖ q)`):** for any `p` and strictly positive reference `q`. -/
theorem gibbs_ineq_nonneg {Ω : Type*} [Fintype Ω] (p q : ProbDist Ω)
    (hq : ∀ x, 0 < q.prob x) :
    0 ≤ relEntropy p q := by
  unfold relEntropy
  have hbound : ∀ x : Ω, p.prob x - q.prob x ≤ p.prob x * Real.log (p.prob x / q.prob x) := by
    intro x
    by_cases hp : p.prob x = 0
    · simp [hp]; linarith [hq x]
    · have hp_pos : 0 < p.prob x := lt_of_le_of_ne (p.nonneg x) (Ne.symm hp)
      have hratio_pos : 0 < q.prob x / p.prob x := div_pos (hq x) hp_pos
      have hlog : Real.log (q.prob x / p.prob x) ≤ q.prob x / p.prob x - 1 :=
        Real.log_le_sub_one_of_pos hratio_pos
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      have hneg : -Real.log (p.prob x / q.prob x) = Real.log (q.prob x / p.prob x) := by
        rw [← Real.log_inv, inv_div]
      have hcancel : p.prob x * (q.prob x / p.prob x - 1) = q.prob x - p.prob x := by
        field_simp [hp_pos.ne']
      rw [hcancel, ← hneg] at hmul
      linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun x _ => hbound x
  rw [Finset.sum_sub_distrib, p.sum_eq_one, q.sum_eq_one, sub_self] at hsum
  exact hsum

/-- Strict zero-characterization of KL divergence: for strictly positive `q`, `D(p ‖ q) = 0` iff
`p = q`. -/
theorem relEntropy_eq_zero_iff {Ω : Type*} [Fintype Ω] (p q : ProbDist Ω)
    (hq : ∀ x, 0 < q.prob x) :
    relEntropy p q = 0 ↔ p = q := by
  constructor
  · intro hzero
    let g : Ω → ℝ := fun x => p.prob x * Real.log (p.prob x / q.prob x) - (p.prob x - q.prob x)
    have hg_nonneg : ∀ x, 0 ≤ g x := by
      intro x
      by_cases hp : p.prob x = 0
      · simp [g, hp]; exact (hq x).le
      · have hp_pos : 0 < p.prob x := lt_of_le_of_ne (p.nonneg x) (Ne.symm hp)
        have hlog := Real.log_le_sub_one_of_pos (div_pos (hq x) hp_pos)
        have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
        have hneg : -Real.log (p.prob x / q.prob x) = Real.log (q.prob x / p.prob x) := by
          rw [← Real.log_inv, inv_div]
        have hcancel : p.prob x * (q.prob x / p.prob x - 1) = q.prob x - p.prob x := by
          field_simp [hp_pos.ne']
        rw [hcancel, ← hneg] at hmul
        dsimp only [g]; linarith
    have hg_sum : ∑ x, g x = 0 := by
      simp only [g, Finset.sum_sub_distrib, p.sum_eq_one, q.sum_eq_one, sub_self, sub_zero]
      exact hzero
    have hall : ∀ x, g x = 0 := fun x =>
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hg_nonneg y).mp hg_sum x (Finset.mem_univ x)
    apply ProbDist.ext
    intro x
    have hx := hall x
    by_cases hp : p.prob x = 0
    · dsimp only [g] at hx
      simp [hp] at hx
      linarith [hq x]
    · have hp_pos : 0 < p.prob x := lt_of_le_of_ne (p.nonneg x) (Ne.symm hp)
      dsimp only [g] at hx
      have hlog_eq : Real.log (q.prob x / p.prob x) = q.prob x / p.prob x - 1 := by
        have hneg : -Real.log (p.prob x / q.prob x) = Real.log (q.prob x / p.prob x) := by
          rw [← Real.log_inv, inv_div]
        have hmul_eq : p.prob x * Real.log (q.prob x / p.prob x) =
            p.prob x * (q.prob x / p.prob x - 1) := by
          have hcancel : p.prob x * (q.prob x / p.prob x - 1) = q.prob x - p.prob x := by
            field_simp [hp_pos.ne']
          rw [hcancel, ← hneg]
          linarith
        exact mul_left_cancel₀ hp_pos.ne' hmul_eq
      have hratio_one : q.prob x / p.prob x = 1 := by
        by_contra hne
        have hlt := Real.log_lt_sub_one_of_pos (div_pos (hq x) hp_pos) hne
        linarith
      exact ((div_eq_one_iff_eq hp_pos.ne').mp hratio_one).symm
  · rintro rfl
    unfold relEntropy
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hp : p.prob x = 0
    · simp [hp]
    · simp [div_self hp]

end DimensionalUnification.S0

namespace DimensionalUnification.S1

open DimensionalUnification.S0
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Partition function `Z(β) = ∑ i, exp (-β E_i)`. -/
noncomputable def partition (E : ι → ℝ) (β : ℝ) : ℝ :=
  ∑ i, Real.exp (-β * E i)

theorem partition_pos (E : ι → ℝ) (β : ℝ) : 0 < partition E β :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- Gibbs state produced by a fold at inverse temperature `β`. -/
noncomputable def gibbsDist (E : ι → ℝ) (β : ℝ) : ProbDist ι where
  prob i := Real.exp (-β * E i) / partition E β
  nonneg i := div_nonneg (Real.exp_pos _).le (partition_pos E β).le
  sum_eq_one := by
    rw [← Finset.sum_div]
    exact div_self (partition_pos E β).ne'

theorem gibbsDist_pos (E : ι → ℝ) (β : ℝ) (i : ι) : 0 < (gibbsDist E β).prob i :=
  div_pos (Real.exp_pos _) (partition_pos E β)

/-- Expected energy under a distribution `p`. -/
noncomputable def meanEnergy (E : ι → ℝ) (p : ProbDist ι) : ℝ :=
  ∑ i, p.prob i * E i

theorem log_gibbsDist (E : ι → ℝ) (β : ℝ) (i : ι) :
    Real.log ((gibbsDist E β).prob i) = -β * E i - Real.log (partition E β) := by
  unfold gibbsDist
  rw [Real.log_div (Real.exp_pos _).ne' (partition_pos E β).ne', Real.log_exp]

theorem shannonEntropy_gibbsDist (E : ι → ℝ) (β : ℝ) :
    shannonEntropy (gibbsDist E β) = β * meanEnergy E (gibbsDist E β) + Real.log (partition E β) := by
  unfold shannonEntropy meanEnergy
  simp_rw [log_gibbsDist]
  have hrew : ∀ i : ι,
      (gibbsDist E β).prob i * (-β * E i - Real.log (partition E β)) =
        -β * ((gibbsDist E β).prob i * E i) - (gibbsDist E β).prob i * Real.log (partition E β) := by
    intro i; ring
  simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    (gibbsDist E β).sum_eq_one, one_mul]
  ring

end DimensionalUnification.S1

namespace DimensionalUnification.S3

open DimensionalUnification.S0

/-- **Zero erasure in reversible bijective dynamics:** pushing any distribution through a
bijection `U : Ω ≃ Ω` leaves Shannon entropy strictly unchanged (`ΔH = 0`). -/
theorem reversible_bijection_zero_entropy_change {Ω : Type*} [Fintype Ω]
    (U : Ω ≃ Ω) (p : ProbDist Ω) :
    shannonEntropy (p.mapEquiv U) = shannonEntropy p := by
  unfold shannonEntropy ProbDist.mapEquiv
  simp only
  congr 1
  exact Equiv.sum_comp U.symm (fun x => p.prob x * Real.log (p.prob x))

end DimensionalUnification.S3
