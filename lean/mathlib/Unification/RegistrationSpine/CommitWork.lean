import Unification.RegistrationSpine.CommitInformation

/-!
# Alignment, recycling and a directed record

The energy balance compares configurations. No trajectory or duration is
assumed. Identifying the minimized mismatch with a physical potential
and pricing a reset are separate hypotheses. Captured energy and the
potential drop are alternative descriptions, never two energy sources.
-/
namespace Unification.RegistrationSpine.CommitWork
open AlignmentPotential PrimeCapture AlignmentArrow Landauer Real
noncomputable section
variable {N k : ℕ} {J : ℝ} {x y : Fin N → ℝ}

/-- Reversal changes the phases but leaves the alignment trigger unchanged. -/
theorem even (h : 1 ≤ N) (p : Fin N → Nat.Primes) (s : ℝ) :
    received (phases p (-s)) = received (phases p s) := by
  have e : kuramotoPotential 2 (phases p (-s)) = kuramotoPotential 2 (phases p s) := by
    have c (a b : ℝ) : cos (-s*a - -s*b) = cos (s*a - s*b) := by
      rw [show -s*a - -s*b = -(s*a - s*b) by ring,cos_neg]
    simp only [kuramotoPotential,phases,c]
  linarith [eliminated h (phases p (-s)),eliminated h (phases p s),
    split h (phases p (-s)),split h (phases p s)]

/-- Energy required to go from x to y. It can be paid by stored energy. -/
def change (J : ℝ) (x y : Fin N → ℝ) := J * (potential y - potential x)

theorem price (h : 1 ≤ N) (J : ℝ) (x y : Fin N → ℝ) :
    change J x y = J * (received x - received y) := by
  unfold change
  congr 1
  linarith [split h x,split h y]

theorem departure (h : 1 ≤ N) (pos : 0 < J) (less : received y < received x) :
    0 < change J x y := by
  rw [price h]
  exact mul_pos pos (sub_pos.mpr less)

theorem round_trip (J : ℝ) (x y : Fin N → ℝ) : change J x y + change J y x = 0 := by
  unfold change
  ring

/-- Exact energy eligibility for the free prime-log family. This tests
available potential drop, without prescribing paths between configurations. -/
theorem available (p : Fin (k+1) → Nat.Primes) {i j l : Fin (k+1)}
    (ij : p i ≠ p j) (il : p i ≠ p l) (jl : p j ≠ p l)
    (pos : 0 < J) (x : Fin (k+1) → ℝ) (q L : ℝ) (lo : 0 ≤ L) :
    (∃ s : ℝ, L < s ∧ q ≤ -change J x (phases p s)) ↔ q < J * potential x := by
  have h : 1 ≤ k+1 := Nat.succ_pos _
  constructor
  · rintro ⟨s,hs,e⟩
    have z := no_exact h p (lt_of_le_of_lt lo hs).ne' ij il jl
    have u : 0 < potential (phases p s) := by linarith [split h (phases p s)]
    unfold change at e
    linarith [mul_pos pos u]
  intro e
  let n : ℝ := ↑(k+1:ℕ)
  have npos : 0 < n := by unfold n; positivity
  have b : (received x + q/J) / n < 1 := by
    rw [div_lt_iff₀ npos,one_mul]
    have a := (div_lt_iff₀ pos).mpr (show q < potential x * J by rw [mul_comm]; exact e)
    unfold n
    linarith [split h x]
  obtain ⟨s,hs,g⟩ := threshold p b L
  change n * ((received x + q/J) / n) < received (phases p s) at g
  rw [mul_div_cancel₀ _ npos.ne'] at g
  have d := (div_lt_iff₀ pos).mp (show q/J < received (phases p s) - received x by linarith)
  exact ⟨s,hs,by rw [price h]; linarith⟩

/-- A finite set of complete binary write/reset cycles. Each reset is
uniform to blank, with no source side information used for erasure.
Δ is the net increase in other stored energy. W is supplied work.
The balance is in the same mean energy units as the bath heat. -/
def Balance {ι : Type*} (M : MemoryRegistrarModel ι) (R : Finset ι)
    (J : ℝ) (x y : Fin N → ℝ) (Δ W : ℝ) : Prop :=
  W = change J x y + Δ + M.toRegistrar.recordHeat R

variable {ι : Type*} {M : MemoryRegistrarModel ι} {R : Finset ι} {Δ W : ℝ}

theorem budget (h : 1 ≤ N) (bal : Balance M R J x y Δ W) :
    (R.card:ℝ) * (M.bath.kT * log 2) + Δ ≤ W + J * (received y - received x) := by
  rw [Balance,price h] at bal
  linarith [M.toRegistrar_recordHeat_ge R]

theorem closed (bal : Balance M R J x x Δ W) (reserve : 0 ≤ Δ) :
    (R.card:ℝ) * (M.bath.kT * log 2) ≤ W := by
  unfold Balance change at bal
  linarith [M.toRegistrar_recordHeat_ge R]

/-- No work supplied and no other store depleted. Any nonempty batch
of recycled bits strictly increases the collective energy. -/
theorem directed (h : 1 ≤ N) (pos : 0 < J) (bal : Balance M R J x y Δ W)
    (noWork : W ≤ 0) (reserve : 0 ≤ Δ) (live : R.Nonempty) :
    received x < received y := by
  have a : 0 < (R.card:ℝ) * (M.bath.kT * log 2) :=
    mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr live))
      (mul_pos M.bath.kT_pos (log_pos one_lt_two))
  by_contra! ge
  have z := mul_nonpos_of_nonneg_of_nonpos pos.le (sub_nonpos.mpr ge)
  linarith [budget h bal]

theorem finite_reserve (h : 1 ≤ N) (pos : 0 < J) (bal : Balance M R J x y Δ W)
    (noWork : W ≤ 0) (reserve : 0 ≤ Δ) :
    (R.card:ℝ) * (M.bath.kT * log 2) ≤ J * potential x := by
  have g : 0 ≤ potential y := by linarith [split h y,(maximum h y).1]
  unfold Balance change at bal
  linarith [M.toRegistrar_recordHeat_ge R,mul_nonneg pos.le g]

end
end Unification.RegistrationSpine.CommitWork
#print axioms Unification.RegistrationSpine.CommitWork.even
#print axioms Unification.RegistrationSpine.CommitWork.price
#print axioms Unification.RegistrationSpine.CommitWork.departure
#print axioms Unification.RegistrationSpine.CommitWork.round_trip
#print axioms Unification.RegistrationSpine.CommitWork.available
#print axioms Unification.RegistrationSpine.CommitWork.budget
#print axioms Unification.RegistrationSpine.CommitWork.closed
#print axioms Unification.RegistrationSpine.CommitWork.directed
#print axioms Unification.RegistrationSpine.CommitWork.finite_reserve
