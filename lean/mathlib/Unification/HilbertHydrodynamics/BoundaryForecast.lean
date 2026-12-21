import Unification.HilbertHydrodynamics.BoundaryFront
import Unification.HilbertHydrodynamics.BoundaryCone

/-!
# A fixed preparation defeats every finite prediction window

For each k, one alternative swaps two upper amplitudes and stays
aligned. A second changes just one sign and preserves every initial
mode energy. Both reproduce the reference record through k exactly.
-/

noncomputable section
namespace HilbertSpine.Harmonic

def taper (j : ℕ) : ℝ := (1/2 : ℝ)^j
def rearrange (σ : Equiv.Perm ℕ) : Ladder := fun j => (taper j, taper (σ j))
def reference : Ladder := rearrange (Equiv.refl ℕ)
def switchSign (k : ℕ) : Ladder :=
  fun j => (taper j, if j = k then -taper j else taper j)

theorem taper_pos (j : ℕ) : 0 < taper j := by unfold taper; positivity

theorem taper_sum : HasSum (fun j => taper j ^ 2) (4/3 : ℝ) := by
  have h : (fun j => taper j ^ 2) = fun j : ℕ => (1/4 : ℝ)^j := by
    funext j
    unfold taper
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [h]
  convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) using 1
  norm_num

theorem rearranged (σ : Equiv.Perm ℕ) :
    Energy (rearrange σ) (8/3) ∧ Aligned (rearrange σ) := by
  constructor
  · rw [show (8:ℝ)/3 = 4/3 + 4/3 by norm_num]
    exact taper_sum.add ((Equiv.hasSum_iff σ).mpr taper_sum)
  · exact fun j => ⟨(taper_pos j).le, (taper_pos (σ j)).le⟩

theorem sign_same (k : ℕ) :
    Energy (switchSign k) (8/3) ∧
    ∀ j, (switchSign k j).1 ^ 2 = (reference j).1 ^ 2 ∧
      (switchSign k j).2 ^ 2 = (reference j).2 ^ 2 := by
  have hs (j : ℕ) : (switchSign k j).2 ^ 2 = (reference j).2 ^ 2 := by
    change (if j = k then -taper j else taper j) ^ 2 = taper j ^ 2
    split <;> simp
  constructor
  · have e : cell (switchSign k) = cell reference := by
      funext j
      unfold cell
      rw [hs j]
      rfl
    rw [Energy, e]
    exact (rearranged _).1
  · exact fun j => ⟨rfl, hs j⟩

theorem sign_arrival (k : ℕ) :
    RecordEq reference (switchSign k) k ∧
    readEnergy reference (k+1) ≠ readEnergy (switchSign k) (k+1) := by
  refine first_difference (x := reference) (y := switchSign k) (k := k)
    (rearranged _).2 (fun j _ => taper_pos j) ?_ rfl ?_
  · intro j hj
    simp [reference, rearrange, switchSign, hj.ne]
  · change taper k ≠ if k = k then -taper k else taper k
    rw [ite_eq_left rfl]
    linarith only [taper_pos k]

theorem swap_arrival (k : ℕ) :
    RecordEq reference (rearrange (Equiv.swap k (k+1))) k ∧
      readEnergy reference (k+1) ≠ readEnergy (rearrange (Equiv.swap k (k+1))) (k+1) := by
  refine first_difference (x := reference) (y := rearrange (Equiv.swap k (k+1))) (k := k)
    (rearranged _).2 (fun j _ => taper_pos j) ?_ rfl ?_
  · intro j hj
    change (taper j, taper j) = (taper j, taper (Equiv.swap k (k+1) j))
    rw [Equiv.swap_apply_of_ne_of_ne hj.ne (by omega)]
  · change taper k ≠ taper (Equiv.swap k (k+1) k)
    rw [Equiv.swap_apply_left]
    have e : taper (k+1) = taper k * (1/2) := pow_succ _ _
    rw [e]
    linarith only [taper_pos k]

theorem no_finite_forecast (k : ℕ) (predict : (Fin (k+1) → ℝ) → ℝ) :
    ∃ x : Ladder, Energy x (8/3) ∧ Aligned x ∧ (x 0).1 = 1 ∧
      predict (fun i => readEnergy x i.val) ≠ readEnergy x (k+1) := by
  let z := rearrange (Equiv.swap k (k+1))
  have he : (fun i : Fin (k+1) => readEnergy reference i.val) =
      fun i : Fin (k+1) => readEnergy z i.val := by
    funext i
    exact (swap_arrival k).1 i (by omega)
  by_cases h : predict (fun i => readEnergy reference i.val) = readEnergy reference (k+1)
  · refine ⟨z, (rearranged _).1, (rearranged _).2, ?_, ?_⟩
    · change taper 0 = 1
      exact pow_zero _
    · rw [← he, h]
      exact (swap_arrival k).2
  · exact ⟨reference, (rearranged _).1, (rearranged _).2, pow_zero _, h⟩

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.taper_pos
#print axioms HilbertSpine.Harmonic.taper_sum
#print axioms HilbertSpine.Harmonic.rearranged
#print axioms HilbertSpine.Harmonic.sign_same
#print axioms HilbertSpine.Harmonic.sign_arrival
#print axioms HilbertSpine.Harmonic.swap_arrival
#print axioms HilbertSpine.Harmonic.no_finite_forecast
