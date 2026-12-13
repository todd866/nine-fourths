import Unification.RegistrationSpine.PrimeEncounters

/-!
# How many relative half-turn patterns can one receiver accept?

For a fixed template of k+1 unit phasors, choose a sign for each
oscillator except the reference. If less than one unit of energy
is left behind, at most one of the 2^k patterns can fire. This is a
count on configurations. No sampling law or time coordinate is used.
-/
namespace Unification.RegistrationSpine.AlignmentCount
open CommonReceiver AlignmentPotential CommitInformation PrimeCapture Real
noncomputable section
variable {N k : ℕ}

theorem pair_bound (x : Fin N → ℂ) {i j : Fin N} (ne : i ≠ j) :
    Complex.normSq (x i - x j) ≤ 2 * rest x := by
  let z := mean x
  let f (l : Fin N) := Complex.normSq (x l - z)
  have b : f i + f j ≤ rest x := by
    have a := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i,j} : Finset (Fin N)))
      (f := f) (fun _ _ _ => Complex.normSq_nonneg _)
    simpa only [Finset.sum_insert (by simpa using ne : i ∉ ({j} : Finset (Fin N))),
      Finset.sum_singleton,rest,cost,f,z] using a
  have id : Complex.normSq (x i - x j) + Complex.normSq (x i + x j - 2*z)
      = 2 * (f i + f j) := by
    simp [f,Complex.normSq_apply]
    ring
  linarith [Complex.normSq_nonneg (x i + x j - 2*z)]

/-- The reference oscillator fixes the irrelevant overall sign. -/
def bank (θ : Fin (k+1) → ℝ) (b : Fin k → Bool) : Fin (k+1) → ℂ :=
  Fin.cons (wave θ 0) (fun i => encode (wave θ i.succ) (b i))

theorem energy (θ : Fin (k+1) → ℝ) (b : Fin k → Bool) :
    cost (bank θ b) 0 = ↑(k+1:ℕ) := by
  have u (i : Fin (k+1)) : Complex.normSq (bank θ b i) = 1 := by
    cases i using Fin.cases with
    | zero => simp [bank,unit]
    | succ j => cases h : b j <;> simp [bank,encode,h,unit]
  simp [cost,u]

def accepts (θ : Fin (k+1) → ℝ) (b : Fin k → Bool) :=
  (↑(k+1:ℕ) : ℝ) - 1 < collective (bank θ b)

theorem residual (θ : Fin (k+1) → ℝ) (b : Fin k → Bool) :
    accepts θ b ↔ rest (bank θ b) < 1 := by
  have e := (blank (Nat.succ_pos k) (bank θ b)).2.2
  rw [energy] at e
  unfold accepts
  constructor <;> intro u <;> linarith

theorem narrow {θ : Fin (k+1) → ℝ} {b : Fin k → Bool} (h : accepts θ b) (i : Fin k) :
    Complex.normSq (wave θ 0 - encode (wave θ i.succ) (b i)) < 2 := by
  have u := pair_bound (bank θ b) (i := 0) (j := i.succ) (Fin.succ_ne_zero i).symm
  have m := (residual _ _).mp h
  have r : Complex.normSq (bank θ b 0 - bank θ b i.succ) < 2 := by linarith
  simpa only [bank,Fin.cons_zero,Fin.cons_succ] using r

/-- The accepted signs can be recovered from the template alone. -/
theorem identify {θ : Fin (k+1) → ℝ} {b : Fin k → Bool} (h : accepts θ b) (i : Fin k) :
    b i = detect (wave θ 0) (wave θ i.succ) := by
  have e : Complex.normSq (wave θ 0 - wave θ i.succ) +
      Complex.normSq (wave θ 0 + wave θ i.succ) = 4 := by
    have a := unit θ 0
    have c := unit θ i.succ
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im] at a c ⊢
    linear_combination 2*a + 2*c
  have m := narrow h i
  cases z : b i
  · simp only [encode,z,Bool.false_eq_true,ite_false] at m
    have le : ¬ Complex.normSq (wave θ 0 + wave θ i.succ) <
        Complex.normSq (wave θ 0 - wave θ i.succ) := by linarith
    simp [detect,le]
  · simp only [encode,z,ite_true,sub_neg_eq_add] at m
    have lt : Complex.normSq (wave θ 0 + wave θ i.succ) <
        Complex.normSq (wave θ 0 - wave θ i.succ) := by linarith
    simp [detect,lt]

open scoped Classical in
def hits (θ : Fin (k+1) → ℝ) := Finset.univ.filter (accepts θ)

theorem count (θ : Fin (k+1) → ℝ) : (hits θ).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro b hb c hc
  simp only [hits,Finset.mem_filter] at hb hc
  exact funext fun i => (identify hb.2 i).trans (identify hc.2 i).symm

theorem tight {θ : Fin (k+1) → ℝ} (h : (↑(k+1:ℕ) : ℝ) - 1 < received θ) :
    (hits θ).card = 1 := by
  classical
  apply le_antisymm (count θ)
  apply Finset.card_pos.mpr
  refine ⟨fun _ => false,?_⟩
  have eq : bank θ (fun _ => false) = wave θ := by
    funext i
    cases i using Fin.cases <;> simp [bank,encode]
  simpa only [hits,Finset.mem_filter,Finset.mem_univ,true_and,accepts,eq,received] using h

/-- Fraction under a uniform choice of relative signs for a fixed template. -/
def fraction (θ : Fin (k+1) → ℝ) :=
  ((hits θ).card:ℝ) / Fintype.card (Fin k → Bool)

theorem upper (θ : Fin (k+1) → ℝ) : fraction θ ≤ (1:ℝ) / 2^k := by
  have a : ((hits θ).card:ℝ) ≤ 1 := by exact_mod_cast count θ
  simp only [fraction,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,
    Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right a (by positivity)

theorem prime_tight (p : Fin (k+1) → Nat.Primes) (L : ℝ) :
    ∃ s : ℝ, L < s ∧ fraction (phases p s) = (1:ℝ) / 2^k := by
  let n : ℝ := ↑(k+1:ℕ)
  have pos : 0 < n := by unfold n; positivity
  obtain ⟨s,hs,g⟩ := threshold p ((div_lt_one pos).mpr (by linarith : n - 1 < n)) L
  rw [mul_div_cancel₀ _ pos.ne'] at g
  refine ⟨s,hs,?_⟩
  simp [fraction,tight g]

end
end Unification.RegistrationSpine.AlignmentCount
#print axioms Unification.RegistrationSpine.AlignmentCount.pair_bound
#print axioms Unification.RegistrationSpine.AlignmentCount.energy
#print axioms Unification.RegistrationSpine.AlignmentCount.residual
#print axioms Unification.RegistrationSpine.AlignmentCount.narrow
#print axioms Unification.RegistrationSpine.AlignmentCount.identify
#print axioms Unification.RegistrationSpine.AlignmentCount.count
#print axioms Unification.RegistrationSpine.AlignmentCount.tight
#print axioms Unification.RegistrationSpine.AlignmentCount.upper
#print axioms Unification.RegistrationSpine.AlignmentCount.prime_tight
