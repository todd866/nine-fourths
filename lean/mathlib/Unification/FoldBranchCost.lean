import Unification.FoldSharedMotion
import Unification.SteadyRegistrar

/-!
# The price of routing a shared motion through a reusable register

Each of m pairs can stay at rest or move. A controller that fixes its
actions in advance can miss every active choice. A controller that must
reconstruct the choices from binary writes needs at least m writes.
The thermal conclusion is conditional on the registrar's reset model.
-/

namespace FoldBranchCost
noncomputable section
open Real FoldSharedMotion Unification Unification.SteadyRegistrar

variable {m w : ℕ} {κ : ℝ}

/-- Every pair initially agrees and is at rest. -/
def Ensemble (κ : ℝ) (X U Y V : Fin m → ℝ → ℝ) : Prop :=
  ∀ i, Coupled κ (X i) (U i) (Y i) (V i) ∧
    X i 0 = 0 ∧ U i 0 = 0 ∧ Y i 0 = 0 ∧ V i 0 = 0

/-- A fixed schedule can disagree at every site. -/
theorem opposite (κ : ℝ) (a : Fin m → Bool) :
    ∃ X U Y V, Ensemble (m := m) κ X U Y V ∧
      ∀ i, decide (2 < Y i π) ≠ a i := by
  obtain ⟨X,U,h,r,b,_⟩ := all_patterns κ (fun i => !(a i))
  refine ⟨X,U,X,U,fun i => ?_,fun i => ?_⟩
  · obtain ⟨p,q⟩ := r i 0 (Or.inl le_rfl)
    exact ⟨h i,p,q,p,q⟩
  · rw [b]
    cases a i <;> norm_num

/-- The actual coupled dynamics maintain alignment with no binary
controller in the equations. This is independent of a reset model. -/
theorem following (hk : 0 < κ) {X U Y V : Fin m → ℝ → ℝ}
    (h : Ensemble κ X U Y V) (i : Fin m) (t : ℝ) :
    X i t = Y i t ∧ U i t = V i t := by
  obtain ⟨d,a,b,c,e⟩ := h i
  exact stay_together d hk 0 (a.trans c.symm) (b.trans e.symm) t

/-- All that passes from the moving side to the controller is its
w-bit record. The controller must choose the correct side of 2 at π. -/
def Tracks (κ : ℝ) (encode : (Fin m → ℝ) → (Fin w → Bool))
    (act : (Fin w → Bool) → Fin m → Bool) : Prop :=
  ∀ X U Y V, Ensemble κ X U Y V → ∀ i,
    act (encode (fun j => X j π)) i = decide (2 < Y i π)

/-- Equality is attainable for the number of transmitted bits. -/
theorem one_per_site (m : ℕ) (hk : 0 < κ) :
    Tracks κ (fun x : Fin m → ℝ => fun i => decide (2 < x i)) id := by
  intro X U Y V h i
  simp only [id, (following hk h i π).1]

theorem writes_needed {encode : (Fin m → ℝ) → (Fin w → Bool)}
    {act : (Fin w → Bool) → Fin m → Bool} (h : Tracks κ encode act) :
    m ≤ w := by
  let pack := fun b : Fin m → Bool => encode (fun j => if b j then 4 else 0)
  have recover : Function.LeftInverse act pack := by
    intro b
    obtain ⟨X,U,c,r,e,_⟩ := all_patterns κ b
    have motion : Ensemble κ X U X U := by
      intro i
      obtain ⟨p,q⟩ := r i 0 (Or.inl le_rfl)
      exact ⟨c i,p,q,p,q⟩
    funext i
    have hi := h X U X U motion i
    simp_rw [e] at hi
    unfold pack
    rw [hi]
    cases b i <;> norm_num
  have hc := Fintype.card_le_of_injective pack recover.injective
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hc
  exact (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp hc

variable {Cell : Type*} [DecidableEq Cell] [Fintype Cell]
    (R : SteadyRegistrar Cell)
    {encode : (Fin m → ℝ) → (Fin (writes R.ops) → Bool)}
    {act : (Fin (writes R.ops) → Bool) → Fin m → Bool}

/-- Returning to the initial occupancy forces one reset per write.
The imported registrar assumes uniform bits and a thermal bath. -/
theorem cycle_heat (h : Tracks κ encode act) (cycle : R.final = R.start) :
    (m:ℝ) * (R.bath.kT * Real.log 2) ≤ R.heat := by
  have balance := run_balance R.ops R.start R.final R.valid
  rw [cycle] at balance
  have count : m ≤ resets R.ops := by
    have := writes_needed h
    omega
  exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count)
    (mul_pos R.bath.kT_pos (Real.log_pos one_lt_two)).le) R.heat_ge_resets

/-- If the independently variable sites cover the separated products,
the existing scaling hypothesis gives the corresponding finite-memory
floor. There is no assertion that a particular molecule meets it. -/
theorem whole_heat (h : Tracks κ encode act)
    (W : Registration.WholeProductScaling) {n : ℕ} (hn : W.N0 ≤ n)
    (sites : W.r n ≤ (m:ℝ)) :
    (W.C * (n : ℝ) ^ ((9:ℝ)/4) - (Fintype.card Cell : ℝ)) *
      (R.bath.kT * Real.log 2) ≤ R.heat :=
  bounded_whole_heat_ge R W hn (sites.trans (Nat.cast_le.mpr (writes_needed h)))

end
end FoldBranchCost
