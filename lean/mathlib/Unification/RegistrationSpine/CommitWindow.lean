import Unification.RegistrationSpine.PowerWait

/-!
# Recurrent excursions for any initial phases

Every open target on the prime torus admits a single bounded window
that works across all preparations. Apply this to low and high power
and use continuity to cross a fixed intermediate level in both directions.
The bound may depend on the number of modes.
-/
namespace Unification.RegistrationSpine.CommitWindow
open PhaseBlind PowerWait TimeInfiniteD PrimeBathArrow Set Real
noncomputable section
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

theorem uniform_visit {U : Set PrimeTorus} (op : IsOpen U) (ne : U.Nonempty) :
    ∃ L > (0:ℝ), ∀ θ : PrimeTorus, ∀ a : ℝ, ∃ t ∈ Ioc a (a+L), θ + primeFlow t ∈ U := by
  let cover (t : ℝ) := {x : PrimeTorus | 0 < t ∧ x + primeFlow t ∈ U}
  have opened (t : ℝ) : IsOpen (cover t) := by
    by_cases pt : 0 < t
    · simp only [cover,pt,true_and]
      exact op.preimage (show Continuous (fun x : PrimeTorus => x + primeFlow t) from
        continuous_id.add continuous_const)
    simp [cover,pt]
  have hit : (univ : Set PrimeTorus) ⊆ ⋃ t, cover t := by
    intro x _
    obtain ⟨y,hy⟩ := ne
    have pre : ((fun z : PrimeTorus => x+z) ⁻¹' U).Nonempty := ⟨y-x,by simpa using hy⟩
    obtain ⟨_,⟨t,ht,rfl⟩,h⟩ := (dense_primeFlow_tail 1).exists_mem_open
      (op.preimage (continuous_const.add continuous_id)) pre
    exact mem_iUnion.mpr ⟨t,lt_of_lt_of_le zero_lt_one ht,h⟩
  obtain ⟨s,sub⟩ := isCompact_univ.elim_finite_subcover cover opened hit
  have choose (x : PrimeTorus) : ∃ t ∈ s, 0 < t ∧ x + primeFlow t ∈ U := by
    obtain ⟨t,ht⟩ := mem_iUnion.mp (sub (mem_univ x))
    obtain ⟨m,h⟩ := mem_iUnion.mp ht
    exact ⟨t,m,h⟩
  obtain ⟨t,ht,p,_⟩ := choose 0
  obtain ⟨L,_,maximal⟩ := s.exists_max_image id ⟨t,ht⟩
  refine ⟨L,p.trans_le (maximal t ht),fun θ a => ?_⟩
  obtain ⟨u,hu,pos,h⟩ := choose (θ + primeFlow a)
  have law : primeFlow (a+u) = primeFlow a + primeFlow u := by
    ext p
    simp only [primeFlow,add_mul,AddCircle.coe_add,Pi.add_apply]
  exact ⟨a+u,⟨by linarith,add_le_add le_rfl (maximal u hu)⟩,by rwa [law,← add_assoc]⟩

def power (P : ℕ) (θ : PrimeTorus) (t : ℝ) := ‖signal P θ t‖^2

theorem continuous_power (P : ℕ) (θ : PrimeTorus) : Continuous (power P θ) := by
  unfold power signal
  exact (continuous_finsetSum _ (fun p _ =>
    continuous_const.mul (continuous_primeMode p))).norm.pow 2

theorem continuous_initial (P : ℕ) : Continuous (fun θ => power P θ 0) := by
  unfold power signal
  apply Continuous.pow
  apply Continuous.norm
  apply continuous_finsetSum
  intro p _
  have cp : Continuous (fun x : PrimeTorus => unitPhase (x p)) :=
    continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp (continuous_apply p))
  exact (continuous_const.mul cp).mul continuous_const

/-- Oppose half the signs. For even N the sum vanishes. For odd N
only one sign remains and N is at least three. -/
theorem low_target {P : ℕ} (n : 2 ≤ Nat.primeCounting P) :
    ∃ θ, power P θ 0 < 1/8 := by
  classical
  let S := primeFinset P
  have size : 2 ≤ S.card := by rwa [show S.card = _ from card_primeFinset P]
  obtain ⟨B,sub,b⟩ := Finset.exists_subset_card_eq (Nat.div_le_self S.card 2)
  let θ : PrimeTorus := fun p => if p ∈ B then ((Real.pi : ℝ) : Phase) else 0
  have phase : unitPhase ((Real.pi : ℝ) : Phase) = -1 := by
    rw [unitPhase,AddCircle.toCircle_apply_mk,Circle.coe_exp,div_self Real.two_pi_pos.ne',one_mul]
    exact Complex.exp_pi_mul_I
  have idn (p : Nat.Primes) (hp : p ∈ S) :
      (weight P p : ℂ) * unitPhase (θ p) * primeMode p 0 =
      ((S.card:ℝ)⁻¹:ℂ) - (if p ∈ B then 2*((S.card:ℝ)⁻¹:ℂ) else 0) := by
    have e : weight P p = (S.card:ℝ)⁻¹ := equalWeights_norm_sq hp
    rw [e,primeMode_zero,mul_one]
    by_cases h : p ∈ B
    · simp only [θ,h,↓reduceIte,phase]
      push_cast
      ring
    simp [θ,h,unitPhase]
  have sum : signal P θ 0 = (((S.card:ℝ)-2*B.card)/(S.card:ℝ) : ℝ) := by
    unfold signal
    rw [Finset.sum_congr rfl idn,Finset.sum_sub_distrib,Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr sub,Finset.sum_const,Finset.sum_const]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  have pos : (0:ℝ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
  have d : 0 ≤ (S.card:ℝ)-2*B.card := sub_nonneg.mpr (by exact_mod_cast (show 2*B.card ≤ S.card by omega))
  have e : 3*((S.card:ℝ)-2*B.card) ≤ S.card := by
    have u : (3:ℝ)*S.card ≤ (S.card:ℝ)+6*B.card := by
      exact_mod_cast (show 3*S.card ≤ S.card+6*B.card by omega)
    linarith
  have ub : ((S.card:ℝ)-2*B.card)/(S.card:ℝ) ≤ 1/3 := (div_le_iff₀ pos).mpr (by linarith)
  refine ⟨θ,?_⟩
  rw [power,sum,Complex.norm_real,Real.norm_of_nonneg (div_nonneg d pos.le)]
  exact (pow_le_pow_left₀ (div_nonneg d pos.le) ub 2).trans_lt (by norm_num)

theorem excursions {P : ℕ} (n : 2 ≤ Nat.primeCounting P) :
    ∃ L > (0:ℝ), ∀ θ : PrimeTorus, ∀ a : ℝ,
      ∃ s t u, a < s ∧ s < t ∧ t < u ∧ u ≤ a+L ∧
        power P θ s < 1/8 ∧ 3/4 < power P θ t ∧ power P θ u < 1/8 := by
  have high : 3/4 < power P 0 0 := by
    rw [power,PhaseBlind.zero,equalCutAmp_zero (by omega)]
    norm_num
  obtain ⟨A,pa,low⟩ := uniform_visit (isOpen_lt (continuous_initial P) continuous_const)
    (show {θ | power P θ 0 < 1/8}.Nonempty from low_target n)
  obtain ⟨B,pb,up⟩ := uniform_visit (isOpen_lt continuous_const (continuous_initial P))
    (show {θ | 3/4 < power P θ 0}.Nonempty from ⟨0,high⟩)
  refine ⟨A+B+A,by linarith,fun θ a => ?_⟩
  obtain ⟨s,hs,ls⟩ := low θ a
  obtain ⟨t,ht,ht'⟩ := up θ (a+A)
  obtain ⟨u,hu,lu⟩ := low θ (a+A+B)
  refine ⟨s,t,u,hs.1,hs.2.trans_lt ht.1,ht.2.trans_lt hu.1,by linarith [hu.2],?_⟩
  change power P (θ + primeFlow s) 0 < 1/8 at ls
  change 3/4 < power P (θ + primeFlow t) 0 at ht'
  change power P (θ + primeFlow u) 0 < 1/8 at lu
  simpa only [power,translate,add_zero] using And.intro ls (And.intro ht' lu)

end
end Unification.RegistrationSpine.CommitWindow
#print axioms Unification.RegistrationSpine.CommitWindow.uniform_visit
#print axioms Unification.RegistrationSpine.CommitWindow.continuous_power
#print axioms Unification.RegistrationSpine.CommitWindow.continuous_initial
#print axioms Unification.RegistrationSpine.CommitWindow.low_target
#print axioms Unification.RegistrationSpine.CommitWindow.excursions
