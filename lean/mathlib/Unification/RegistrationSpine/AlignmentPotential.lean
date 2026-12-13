import Unification.RegistrationSpine.CommonReceiver

/-!
# The energy received and the attractive phase potential

Each unit amplitude couples to the same adjustable complex value.
Eliminating that value from the sum of squared mismatches gives the
Kuramoto potential up to a constant. No evolution equation is imposed.
-/
namespace Unification.RegistrationSpine.AlignmentPotential
open CommonReceiver AlignmentArrow Real
noncomputable section
variable {N : ℕ}

def wave (θ : Fin N → ℝ) (i : Fin N) := Complex.exp (Complex.I * (θ i : ℂ))
def received (θ : Fin N → ℝ) := collective (wave θ)
def potential (θ : Fin N → ℝ) := rest (wave θ)

theorem unit (θ : Fin N → ℝ) (i : Fin N) : Complex.normSq (wave θ i) = 1 := by
  rw [Complex.normSq_eq_norm_sq,wave,mul_comm,Complex.norm_exp_ofReal_mul_I,one_pow]

theorem energy (θ : Fin N → ℝ) : cost (wave θ) 0 = N := by
  simp [cost,unit]

theorem order (θ : Fin N → ℝ) : received θ = N * orderParamSq θ := by
  unfold received collective power
  rw [Complex.normSq_eq_norm_sq]
  rfl

theorem split (h : 1 ≤ N) (θ : Fin N → ℝ) : potential θ + received θ = N :=
  (blank h (wave θ)).2.2.symm.trans (energy θ)

theorem maximum (h : 1 ≤ N) (θ : Fin N → ℝ) :
    received θ ≤ N ∧ (received θ = N ↔ FullPhaseAlignment θ) := by
  have n : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [order,← orderParamSq_eq_one_iff_aligned h]
  exact ⟨mul_le_of_le_one_right n.le (orderParamSq_le_one h θ),
    by rw [mul_eq_left₀ n.ne']⟩

theorem eliminated (h : 1 ≤ N) (θ : Fin N → ℝ) :
    potential θ = N + kuramotoPotential 2 θ := by
  have e := split h θ
  rw [order] at e
  rw [kuramotoPotential_eq_orderParamSq h]
  linarith

theorem pull (h : 1 ≤ N) (θ : Fin N → ℝ) (i : Fin N) :
    -partialDeriv potential i θ = (2 / N) * ∑ j, sin (θ j - θ i) := by
  have eq : (fun t => potential (Function.update θ i t)) =
      (fun t => (N:ℝ) + kuramotoPotential 2 (Function.update θ i t)) :=
    funext fun _ => eliminated h _
  rw [partialDeriv,eq,((hasDerivAt_kuramotoPotential_coord 2 θ i).const_add (N:ℝ)).deriv]
  ring

/-- A lagging phase at the edge of a cluster strictly less than a
half turn wide feels a strictly positive pull if another is ahead. -/
theorem attractive (h : 1 ≤ N) (θ : Fin N → ℝ) (i : Fin N)
    (arc : ∀ j, θ i ≤ θ j ∧ θ j - θ i < π) (ahead : ∃ j, θ i < θ j) :
    0 < -partialDeriv potential i θ := by
  rw [pull h]
  have n : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  apply mul_pos (by positivity)
  obtain ⟨j,hj⟩ := ahead
  exact Finset.sum_pos' (fun k _ => sin_nonneg_of_nonneg_of_le_pi
    (sub_nonneg.mpr (arc k).1) (arc k).2.le)
    ⟨j,Finset.mem_univ _,sin_pos_of_pos_of_lt_pi (sub_pos.mpr hj) (arc j).2⟩

theorem at_peak (h : 1 ≤ N) {θ : Fin N → ℝ} (a : FullPhaseAlignment θ) :
    power (CommonReceiver.swap (wave θ) 0).2 N = N ∧ potential θ = 0 ∧
      ∀ i, -partialDeriv potential i θ = 0 := by
  have e := (maximum h θ).2.mpr a
  refine ⟨e,by linarith [split h θ],fun i => ?_⟩
  rw [pull h]
  have z (j : Fin N) : sin (θ j - θ i) = 0 := by
    have m := sin_sq_add_cos_sq (θ j - θ i)
    rw [(fullPhaseAlignment_iff_cos_eq_one h θ).mp a i j] at m
    nlinarith
  simp [z]

end
end Unification.RegistrationSpine.AlignmentPotential
#print axioms Unification.RegistrationSpine.AlignmentPotential.unit
#print axioms Unification.RegistrationSpine.AlignmentPotential.energy
#print axioms Unification.RegistrationSpine.AlignmentPotential.order
#print axioms Unification.RegistrationSpine.AlignmentPotential.split
#print axioms Unification.RegistrationSpine.AlignmentPotential.maximum
#print axioms Unification.RegistrationSpine.AlignmentPotential.eliminated
#print axioms Unification.RegistrationSpine.AlignmentPotential.pull
#print axioms Unification.RegistrationSpine.AlignmentPotential.attractive
#print axioms Unification.RegistrationSpine.AlignmentPotential.at_peak
