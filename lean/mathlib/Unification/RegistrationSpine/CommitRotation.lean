import Unification.RegistrationSpine.CommitResolution
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# An energy-tolerant observation on the prime-2 section

Read the two-mode cut {2,3} once per full revolution of the 2 mode.
Every positive integer stride reaches a band where the memory accepts
either sign, while the aligned state fails the protection test.
-/
namespace Unification.RegistrationSpine.CommitRotation
open TimeInfiniteD PrimeBathArrow PhaseBlind CommitClock CommitWindow CommitSymmetry Set Real
noncomputable section
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

def two : Nat.Primes := ⟨2,Nat.prime_two⟩
def step := primeFlow primeStep2
def response (z : Phase) : ℝ := Complex.normSq ((1+unitPhase z)/2)

theorem section_zero : step two = 0 := by
  have pos : 0 < log 2 := Real.log_pos (by norm_num)
  change ((primeStep2 * log (2:ℕ) : ℝ) : Phase) = 0
  rw [primeStep2,Nat.cast_ofNat,div_mul_cancel₀ _ pos.ne',AddCircle.coe_period]

theorem response_eq (θ : PrimeTorus) (h : θ two = 0) :
    power 3 θ 0 = response (θ primeThree) := by
  have S : primeFinset 3 = {two,primeThree} := by decide
  have ne : two ≠ primeThree := by decide
  have w {p : Nat.Primes} (hp : p ∈ primeFinset 3) : (weight 3 p : ℂ) = 1/2 := by
    unfold weight
    rw [equalWeights_norm_sq hp,S]
    norm_num [ne]
  have a : signal 3 θ 0 = (1 + unitPhase (θ primeThree))/2 := by
    unfold signal
    have u := w (p := two) (by simp [S])
    have v := w (p := primeThree) (by simp [S])
    rw [S,Finset.sum_pair ne,u,v,h,primeMode_zero,primeMode_zero]
    rw [show unitPhase 0 = 1 by simp [unitPhase]]
    ring
  rw [power,response,Complex.normSq_eq_norm_sq,a]

theorem stride_dense {k : ℕ} (pk : 0 < k) :
    DenseRange (fun j : ℤ => j • (k • step primeThree)) := by
  apply AddCircle.denseRange_zsmul_iff.mpr
  by_contra h
  have eq := addOrderOf_nsmul_eq_zero (k • step primeThree)
  rw [← mul_smul] at eq
  exact primeThreePhase_infiniteOrder (mul_ne_zero h pk.ne') eq

theorem ready_multiple {k : ℕ} (pk : 0 < k) :
    ∃ m : ℕ, (0:ℝ) ∈ ready 3 ((m*k) • step) (1/16) (1/16) := by
  let U := response ⁻¹' Ioo (15/32:ℝ) (17/32)
  have ct : Continuous response := by
    have h : Continuous unitPhase := continuous_subtype_val.comp AddCircle.continuous_toCircle
    unfold response
    fun_prop
  have mid : response ((Real.pi/2:ℝ) : Phase) = 1/2 := by
    have eq : unitPhase ((Real.pi/2:ℝ) : Phase) = Complex.I := by
      rw [unitPhase,AddCircle.toCircle_apply_mk,Circle.coe_exp,div_self Real.two_pi_pos.ne',one_mul]
      push_cast
      exact Complex.exp_pi_div_two_mul_I
    rw [response,eq,Complex.normSq_div]
    norm_num [Complex.normSq_apply]
  have hit : U.Nonempty := ⟨_,show response ((Real.pi/2:ℝ) : Phase) ∈ Ioo _ _ by rw [mid]; constructor <;> norm_num⟩
  obtain ⟨j,obs⟩ := (stride_dense pk).exists_mem_open (isOpen_Ioo.preimage ct) hit
  have e : (0:ℝ) ∈ ready 3 (j • (k • step)) (1/16) (1/16) := by
    have eq := response_eq (j • (k • step)) (by simp [Pi.smul_apply,section_zero])
    rw [Pi.smul_apply,Pi.smul_apply] at eq
    apply band <;> rw [eq]
    · exact (show response (j • k • step primeThree) ∈ Ioo (15/32:ℝ) (17/32) from obs).1.le
    · exact (show response (j • k • step primeThree) ∈ Ioo (15/32:ℝ) (17/32) from obs).2.le
  cases j with
  | ofNat m => exact ⟨m,by simpa [mul_smul] using e⟩
  | negSucc m =>
    refine ⟨m+1,?_⟩
    have rev := (reversal 3 (((m+1)*k) • step) (1/16) (1/16) 0).mp
    apply rev
    simpa [mul_smul] using e

theorem aligned_closed : (0:ℝ) ∉ ready 3 0 (1/16) (1/16) := by
  have n := PowerWait.count_pos (P := 3) (by decide)
  apply excluded n
  right
  rw [power,PhaseBlind.zero,equalCutAmp_zero n]
  norm_num

end
end Unification.RegistrationSpine.CommitRotation
#print axioms Unification.RegistrationSpine.CommitRotation.section_zero
#print axioms Unification.RegistrationSpine.CommitRotation.response_eq
#print axioms Unification.RegistrationSpine.CommitRotation.stride_dense
#print axioms Unification.RegistrationSpine.CommitRotation.ready_multiple
#print axioms Unification.RegistrationSpine.CommitRotation.aligned_closed
