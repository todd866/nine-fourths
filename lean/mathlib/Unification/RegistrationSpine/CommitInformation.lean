import Unification.RegistrationSpine.PrimeCapture

/-!
# What an alignment can record

Two banks can encode a relative sign. Their separate receiver energies
are identical for both messages. An interference comparison recovers
the sign without an absolute phase. A controlled write into a blank
cell creates a correlation and leaves the joint entropy unchanged.
-/
namespace Unification.RegistrationSpine.CommitInformation
open CommonReceiver AlignmentPotential PrimeCapture Landauer Real
noncomputable section
variable {N k : ℕ}

def encode (a : ℂ) (b : Bool) := if b then -a else a

theorem port (x : Fin N → ℂ) (b : Bool) :
    (CommonReceiver.swap (fun i => encode (x i) b) 0).2 = encode (mean x) b := by
  change mean _ = _
  cases b <;> simp [mean,encode,Finset.sum_neg_distrib]

theorem equal_energy (a : ℂ) (b : Bool) : power (encode a b) N = power a N := by
  cases b <;> simp [power,encode]

theorem ambiguous (a : ℂ) (read : ℝ → Bool) :
    ¬ ∀ b : Bool, read (power (encode a b) N) = b := by
  intro h
  have u := h true
  have v := h false
  rw [equal_energy] at u v
  simp [u] at v

/-- A relative comparison of two ports. -/
def detect (a z : ℂ) : Bool := decide (Complex.normSq (a+z) < Complex.normSq (a-z))

theorem independent_phase {w : ℂ} (hw : w ≠ 0) (a z : ℂ) :
    detect (w*a) (w*z) = detect a z := by
  have p : 0 < Complex.normSq w :=
    lt_of_le_of_ne (Complex.normSq_nonneg w) (Ne.symm (mt Complex.normSq_eq_zero.mp hw))
  simp only [detect,← mul_add,← mul_sub,Complex.normSq_mul,mul_lt_mul_iff_right₀ p]

theorem recover {a : ℂ} (h : a ≠ 0) (b : Bool) : detect a (encode a b) = b := by
  have p : 0 < Complex.normSq (a+a) := by
    have z : a+a ≠ 0 := by rw [← two_mul]; exact mul_ne_zero (by norm_num) h
    exact lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm (mt Complex.normSq_eq_zero.mp z))
  cases b <;> simp [detect,encode,p,p.not_gt]

/-- A real threshold and one memory bit. The source survives the write. -/
def stamp (θ : Fin N → ℝ) (level : ℝ) (b m : Bool) :=
  if level < received θ then
    Bool.xor m (detect (mean (wave θ)) (encode (mean (wave θ)) b))
  else m

theorem undo (θ : Fin N → ℝ) (level : ℝ) (b m : Bool) :
    stamp θ level b (stamp θ level b m) = m := by
  unfold stamp
  split
  · generalize detect _ _ = d
    cases m <;> cases d <;> rfl
  rfl

theorem writes {θ : Fin N → ℝ} {level : ℝ} (pos : 0 ≤ level)
    (high : level < received θ) (b m : Bool) : stamp θ level b m = Bool.xor m b := by
  have a : mean (wave θ) ≠ 0 := by
    intro z
    simp [received,collective,power,z] at high
    exact high.not_ge pos
  simp [stamp,high,recover a]

theorem enabled (p : Fin (k+1) → Nat.Primes) {a : ℝ} (lo : 0 ≤ a) (hi : a < 1)
    (L : ℝ) : ∃ s : ℝ, L < s ∧ ∀ b : Bool,
    stamp (phases p s) ((↑(k+1:ℕ) : ℝ) * a) b false = b := by
  obtain ⟨s,hs,e⟩ := threshold p hi L
  exact ⟨s,hs,fun b => by rw [writes (by positivity) e]; cases b <;> rfl⟩

def write (θ : Fin N → ℝ) (level : ℝ) : (Bool × Bool) ≃ (Bool × Bool) where
  toFun x := (x.1, stamp θ level x.1 x.2)
  invFun x := (x.1, stamp θ level x.1 x.2)
  left_inv x := by simp [undo]
  right_inv x := by simp [undo]

theorem copy {θ : Fin N → ℝ} {level : ℝ} (pos : 0 ≤ level)
    (high : level < received θ) (p : ProbDist Bool) :
    ProbDist.mapEquiv (write θ level) (p.prod (ProbDist.pointMass false)) =
      ProbDist.copyDist p := by
  apply ProbDist.ext
  rintro ⟨b,m⟩
  cases b <;> cases m <;>
    simp [ProbDist.mapEquiv,write,ProbDist.prod,ProbDist.pointMass,ProbDist.copyDist,
      writes pos high]

/-- For an equiprobable relative sign the memory gains one bit while
the source-memory pair has the same entropy as the input. -/
theorem entropy {θ : Fin N → ℝ} {level : ℝ} (pos : 0 ≤ level)
    (high : level < received θ) :
    let initial := ProbDist.uniformBit.prod (ProbDist.pointMass false)
    let final := ProbDist.mapEquiv (write θ level) initial
    shannonEntropy final = shannonEntropy initial ∧
    shannonEntropy ProbDist.uniformBit + shannonEntropy ProbDist.uniformBit -
      shannonEntropy final = log 2 := by
  dsimp only
  rw [copy pos high,shannonEntropy_copyDist,shannonEntropy_prod_pointMass,
    shannonEntropy_uniformBit]
  constructor
  · rfl
  ring

end
end Unification.RegistrationSpine.CommitInformation
#print axioms Unification.RegistrationSpine.CommitInformation.port
#print axioms Unification.RegistrationSpine.CommitInformation.equal_energy
#print axioms Unification.RegistrationSpine.CommitInformation.ambiguous
#print axioms Unification.RegistrationSpine.CommitInformation.independent_phase
#print axioms Unification.RegistrationSpine.CommitInformation.recover
#print axioms Unification.RegistrationSpine.CommitInformation.undo
#print axioms Unification.RegistrationSpine.CommitInformation.writes
#print axioms Unification.RegistrationSpine.CommitInformation.enabled
#print axioms Unification.RegistrationSpine.CommitInformation.copy
#print axioms Unification.RegistrationSpine.CommitInformation.entropy
