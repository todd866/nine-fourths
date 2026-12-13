import Unification.RegistrationSpine.CommitWork

/-!
# Repeated, separated opportunities to write

At any relative half turn of two modes at least two units of
mismatch remain. A threshold above that receiving level and below
full capture admits arbitrarily many distinct off/on pairs. This
is a statement about the free phase family, without back reaction.
-/
namespace Unification.RegistrationSpine.PrimeEncounters
open AlignmentPotential CommonReceiver PrimeCapture CommitInformation Primes Real
noncomputable section
variable {N k : ℕ}

theorem miss {i j : Fin N} (ne : i ≠ j) (θ : Fin N → ℝ)
    (opp : wave θ j = -wave θ i) : 2 ≤ potential θ := by
  let z := mean (wave θ)
  let f (l : Fin N) := Complex.normSq (wave θ l - z)
  have u : f i + f j = 2 * Complex.normSq (wave θ i) + 2 * Complex.normSq z := by
    unfold f
    rw [opp]
    simp [Complex.normSq_apply]
    ring
  have b : f i + f j ≤ ∑ l, f l := by
    have a := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i,j} : Finset (Fin N)))
      (f := f) (fun _ _ _ => Complex.normSq_nonneg _)
    simpa [ne] using a
  rw [u,unit] at b
  change 2 ≤ ∑ l, f l
  linarith [Complex.normSq_nonneg z]

theorem half_turn (p : Fin N → Nat.Primes) {i j : Fin N} (lt : (p i).val < (p j).val)
    (L : ℝ) : ∃ s : ℝ, L < s ∧ wave (phases p s) j = -wave (phases p s) i := by
  let d := modeEnergy (p j) - modeEnergy (p i)
  have pos : 0 < d := sub_pos.mpr
    (log_lt_log (by exact_mod_cast (p i).property.pos) (by exact_mod_cast lt))
  obtain ⟨n,hn⟩ := exists_nat_gt ((L*d-π)/(2*π))
  let s := (π+n*(2*π))/d
  have eq : phases p s j - phases p s i = π+n*(2*π) := by
    change s * modeEnergy (p j) - s * modeEnergy (p i) = _
    rw [← mul_sub]
    exact div_mul_cancel₀ _ pos.ne'
  have ce : Complex.I * (phases p s j : ℂ) =
      Complex.I * (phases p s i : ℂ) + π * Complex.I + n * (2 * π * Complex.I) := by
    have z := congrArg Complex.ofReal eq
    push_cast at z
    linear_combination Complex.I * z
  refine ⟨s,(lt_div_iff₀ pos).mpr ?_,?_⟩
  · rw [div_lt_iff₀ (by positivity : 0 < 2*π)] at hn
    linarith
  unfold wave
  rw [ce,Complex.exp_add,Complex.exp_nat_mul_two_pi_mul_I,mul_one,Complex.exp_add,
     Complex.exp_pi_mul_I,mul_neg_one]

/-- A gate can be rearmed even if the previous accepted configuration
was arbitrarily far out in the phase family. -/
theorem encounter (p : Fin (k+1) → Nat.Primes) {i j : Fin (k+1)}
    (lt : (p i).val < (p j).val) {T : ℝ}
    (reset : (↑(k+1:ℕ) : ℝ)-2 ≤ T) (live : T < ↑(k+1:ℕ)) (L : ℝ) :
    ∃ a b : ℝ, L < a ∧ a < b ∧
      received (phases p a) ≤ (↑(k+1:ℕ) : ℝ)-2 ∧ T < received (phases p b) ∧
      ∀ bit m, stamp (phases p a) T bit m = m ∧
        stamp (phases p b) T bit m = Bool.xor m bit := by
  have h : 1 ≤ k+1 := Nat.succ_pos _
  have ne : i ≠ j := by intro e; subst i; exact lt_irrefl _ lt
  obtain ⟨a,la,opp⟩ := half_turn p lt L
  have low : received (phases p a) ≤ (↑(k+1:ℕ) : ℝ)-2 :=
    by linarith [miss ne _ opp,split h (phases p a)]
  let n : ℝ := ↑(k+1:ℕ)
  have pos : 0 < n := by unfold n; positivity
  obtain ⟨b,ab,hit⟩ := threshold p ((div_lt_one pos).mpr live) a
  rw [mul_div_cancel₀ _ pos.ne'] at hit
  have zero : 0 ≤ received (phases p a) := by
    rw [order]
    exact mul_nonneg (Nat.cast_nonneg _) (AlignmentArrow.orderParamSq_nonneg _)
  exact ⟨a,b,la,ab,low,hit,fun bit m =>
    ⟨ite_eq_right (low.trans reset).not_gt,writes ((zero.trans low).trans reset) hit bit m⟩⟩

/-- An arbitrarily long sequence can be chosen without counting any
one connected high window twice. The choice of increasing labels is
an orientation convention, not inferred from the energy. -/
theorem separated (p : Fin (k+1) → Nat.Primes) {i j : Fin (k+1)}
    (lt : (p i).val < (p j).val) {T : ℝ}
    (reset : (↑(k+1:ℕ) : ℝ)-2 ≤ T) (live : T < ↑(k+1:ℕ)) :
    ∃ a b : ℕ → ℝ, ∀ m, a m < b m ∧ b m + 1 < a (m+1) ∧
      received (phases p (a m)) ≤ T ∧ T < received (phases p (b m)) := by
  choose off on h using encounter p lt reset live
  let seed := Nat.rec (motive := fun _ => ℝ) 0 (fun _ x => on x + 1)
  refine ⟨fun m => off (seed m),fun m => on (seed m),fun m => ?_⟩
  exact ⟨(h _).2.1,(h (seed (m+1))).1, (h _).2.2.1.trans reset,(h _).2.2.2.1⟩

/-- For the leg from an accepted state back to the low gate, price
the loss of collective energy and the actual reset cycles together.
Other stored energy must be included in the balance. -/
theorem rearm_cost {ι : Type*} (M : Landauer.MemoryRegistrarModel ι) (R : Finset ι)
    {J T Δ W : ℝ} (pos : 0 < J) (h : 1 ≤ N) {x y : Fin N → ℝ}
    (high : T < received x) (low : received y ≤ (N:ℝ)-2)
    (bal : CommitWork.Balance M R J x y Δ W) :
    J * (T - ((N:ℝ)-2)) + (R.card:ℝ) * (M.bath.kT * log 2) < W - Δ := by
  have gap := mul_lt_mul_of_pos_left
    (show T - ((N:ℝ)-2) < received x - received y by linarith) pos
  linarith [CommitWork.budget h bal]

end
end Unification.RegistrationSpine.PrimeEncounters
#print axioms Unification.RegistrationSpine.PrimeEncounters.miss
#print axioms Unification.RegistrationSpine.PrimeEncounters.half_turn
#print axioms Unification.RegistrationSpine.PrimeEncounters.encounter
#print axioms Unification.RegistrationSpine.PrimeEncounters.separated
#print axioms Unification.RegistrationSpine.PrimeEncounters.rearm_cost
