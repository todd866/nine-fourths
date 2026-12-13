import Unification.RegistrationSpine.MemoryLift

/-!
# Exact switch threshold on recurrent prime-log excursions

The source scale per mode is j in units of the memory coupling.
The same labelled excursion serves all nonnegative j. A passage is a
connected set in a potential sublevel, with no kinetic law imposed.
-/
namespace Unification.RegistrationSpine.MemoryEncounter
open MemoryLift PhaseMemory MemoryRoute MemoryControl PrimeCapture AlignmentPotential
  AlignmentArrow Set
noncomputable section
variable {N k : ℕ}

def fraction (p : Fin N → Nat.Primes) (s : ℝ) := orderParamSq (phases p s)

theorem continuous_fraction (p : Fin N → Nat.Primes) : Continuous (fraction p) := by
  unfold fraction orderParamSq complexOrderParam phases
  fun_prop

theorem input (p : Fin N → Nat.Primes) (s : ℝ) (x : State) :
    coupled (CommonReceiver.mean (wave (phases p s))) x =
      PhaseMemory.energy (fraction p s) x := by
  rw [receiver,Complex.normSq_eq_norm_sq]
  rfl

theorem joint (h : 1 ≤ N) (p : Fin N → Nat.Primes) (s j : ℝ) (x : State) :
    j * potential (phases p s) + coupled (CommonReceiver.mean (wave (phases p s))) x =
      total (N*j) (fraction p s,x) := by
  rw [input,total]
  have v := AlignmentPotential.split h (phases p s)
  rw [order] at v
  change potential (phases p s) + N * fraction p s = N at v
  dsimp only
  linear_combination j * v

theorem strict (h : 1 ≤ N) (p : Fin N → Nat.Primes) {s : ℝ} (hs : s ≠ 0)
    {i j l : Fin N} (ij : p i ≠ p j) (il : p i ≠ p l) (jl : p j ≠ p l) :
    0 < barrier (fraction p s) := by
  have a := no_exact h p hs ij il jl
  rw [order] at a
  have np : 0 < (N:ℝ) := by exact_mod_cast h
  have u : fraction p s < 1 := (mul_lt_mul_iff_right₀ np).mp (by rw [mul_one]; exact a)
  exact sq_pos_of_pos (sub_pos.mpr u)

theorem zero_iff {f : ℝ → ℝ} (cf : Continuous f) {a b d r c : ℝ}
    (ab : a ≤ b) (bd : b ≤ d) (lr : 0 ≤ r) (fa : f a = r) (fd : f d = r)
    (band : ∀ s ∈ Icc a d, f s ∈ Icc r 1) (high : (1+r)/2 ≤ f b) (pos : 0 ≤ c) :
    Passage f c r a d 0 ↔ 2*(1-r) ≤ c := by
  have ru := (band b ⟨ab,bd⟩).1.trans (band b ⟨ab,bd⟩).2
  constructor
  · intro path
    exact ((no_climb pos lr ru le_rfl).mp (necessity cf fa fd path)).1
  intro h
  have both := lower pos lr ru ((half_way pos lr ru).mpr h)
  obtain ⟨u,v⟩ := max_le_iff.mp both
  apply passage cf ab bd lr fa fd band c 0 u
  unfold crest at v ⊢
  linarith [mul_le_mul_of_nonneg_left high pos]

/-- Exact starting barrier on the chosen excursion. -/
theorem reset_barrier {n : ℝ} (np : 0 < n) :
    barrier ((n-2)/n) = 4/n^2 := by
  unfold barrier
  field_simp
  ring

theorem prime_window (p : Fin (k+1) → Nat.Primes) {i j : Fin (k+1)}
    (lt : (p i).val < (p j).val) (size : 2 ≤ k+1) (L : ℝ) :
    let n : ℝ := ↑(k+1:ℕ)
    let r : ℝ := (n-2)/n
    ∃ a b d : ℝ, L < a ∧ a < b ∧ b < d ∧ fraction p a = r ∧ fraction p d = r ∧
      (1+r)/2 < fraction p b ∧ (∀ s ∈ Icc a d, fraction p s ∈ Icc r 1) ∧
      ∀ j : ℝ, 0 ≤ j → (Passage (fraction p) (n*j) r a d 0 ↔ 4 ≤ j*n^2) := by
  intro n r
  have np : 0 < n := by unfold n; positivity
  have n2 : 2 ≤ n := by unfold n; exact_mod_cast size
  have lr : 0 ≤ r := div_nonneg (sub_nonneg.mpr n2) np.le
  have low (s : ℝ) (z : received (phases p s) ≤ n-2) : fraction p s ≤ r := by
    rw [order] at z
    exact (le_div_iff₀ np).mpr (by rw [mul_comm]; exact z)
  have bracket (v : ℝ) := PrimeEncounters.encounter p lt (T := n-1)
    (by change n-2 ≤ n-1; linarith) (by change n-1 < n; linarith) v
  obtain ⟨x,b,lx,xb,off,on,_⟩ := bracket L
  obtain ⟨y,_,by',_,back,_⟩ := bracket b
  have re : n*r = n-2 := mul_div_cancel₀ _ np.ne'
  rw [order] at on
  change n-1 < n * fraction p b at on
  have high : (1+r)/2 < fraction p b := by
    by_contra! le
    linarith [mul_le_mul_of_nonneg_left le np.le]
  have ru : r ≤ 1 := by
    have u : fraction p b ≤ 1 := orderParamSq_le_one (by omega) _
    linarith
  obtain ⟨a,d,xa,ab,bd,_,fa,fd,floor⟩ := excursion (continuous_fraction p)
    xb by' (low x off) (by linarith : r < fraction p b) (low y back)
  have band : ∀ s ∈ Icc a d, fraction p s ∈ Icc r 1 :=
    fun s hs => ⟨floor s hs,orderParamSq_le_one (by omega) _⟩
  refine ⟨a,b,d,lx.trans_le xa,ab,bd,fa,fd,high,band,?_⟩
  intro j hj
  rw [zero_iff (continuous_fraction p) ab.le bd.le lr fa fd band high.le (mul_nonneg np.le hj)]
  constructor
  · intro h
    linarith [mul_le_mul_of_nonneg_left h np.le]
  intro h
  by_contra! e
  linarith [mul_lt_mul_of_pos_left e np]

end
end Unification.RegistrationSpine.MemoryEncounter
#print axioms Unification.RegistrationSpine.MemoryEncounter.continuous_fraction
#print axioms Unification.RegistrationSpine.MemoryEncounter.input
#print axioms Unification.RegistrationSpine.MemoryEncounter.joint
#print axioms Unification.RegistrationSpine.MemoryEncounter.strict
#print axioms Unification.RegistrationSpine.MemoryEncounter.zero_iff
#print axioms Unification.RegistrationSpine.MemoryEncounter.reset_barrier
#print axioms Unification.RegistrationSpine.MemoryEncounter.prime_window
