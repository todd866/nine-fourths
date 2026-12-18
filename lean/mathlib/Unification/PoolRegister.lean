import Mathlib.Tactic

/-! Logical computation on the sum of finite group shares.
Each pool has one share. A logical operation may inspect the entire
tuple. No locality or physical implementation of the gate is assumed. -/

namespace Unification.PoolRegister
open Finset
noncomputable section
variable {I G : Type} [Fintype I] [DecidableEq I] [AddCommGroup G]

/-- The joint register. For binary words this takes parity independently
in each column of the array of shares. -/
def readout (x : I → G) : G := ∑ i, x i

/-- Apply the correction at one pool. Its value depends on the joint word. -/
def correct (i : I) (e : Equiv.Perm G) (x : I → G) (j : I) :=
  x j + if j = i then e (readout x) - readout x else 0

theorem compute (i : I) (e : Equiv.Perm G) (x : I → G) :
    readout (correct i e x) = e (readout x) := by
  simp only [readout, correct, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
  abel

theorem undo (i : I) (e : Equiv.Perm G) (x : I → G) :
    correct i e.symm (correct i e x) = x := by
  funext j
  rw [correct, compute, Equiv.symm_apply_apply, correct]
  split <;> abel

def gate (i : I) (e : Equiv.Perm G) : Equiv.Perm (I → G) where
  toFun := correct i e
  invFun := correct i e.symm
  left_inv := undo i e
  right_inv := undo i e.symm

theorem compose (i : I) (e d : Equiv.Perm G) (x : I → G) :
    gate i d (gate i e x) = gate i (e.trans d) x := by
  change correct i d (correct i e x) = correct i (e.trans d) x
  funext j
  rw [correct, compute, correct, correct, Equiv.trans_apply]
  split <;> abel

variable [Fintype G] [DecidableEq G]

def sector (z : G) : Finset (I → G) := univ.filter (fun x => readout x = z)

@[simp] theorem mem_sector (z : G) (x : I → G) :
    x ∈ sector z ↔ readout x = z := by simp [sector]

theorem occupied (i : I) (z : G) : (sector (I := I) z).Nonempty := by
  refine ⟨fun j => if j = i then z else 0, ?_⟩
  simp [readout]

theorem transport (i : I) (e : Equiv.Perm G) (z : G) :
    (sector z).image (gate i e) = sector (e z) := by
  ext x
  simp only [mem_image, mem_sector]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (compute i e y).trans (congrArg e hy)
  · intro hx
    refine ⟨(gate i e).symm x, ?_, Equiv.apply_symm_apply _ _⟩
    change readout (correct i e.symm x) = z
    rw [compute, hx, Equiv.symm_apply_apply]

/-- A real test missing pool i has the same total on every sector. -/
theorem invisible (i : I) (f : (I → G) → ℝ)
    (miss : ∀ x y : I → G, (∀ j, j ≠ i → x j = y j) → f x = f y)
    (u v : G) : ∑ x ∈ sector u, f x = ∑ x ∈ sector v, f x := by
  have h := transport i (Equiv.swap u v) u
  rw [Equiv.swap_apply_left] at h
  rw [← h, sum_image (gate i (Equiv.swap u v)).injective.injOn]
  refine sum_congr rfl fun x _ => miss x _ ?_
  intro j hj
  change x j = correct i (Equiv.swap u v) x j
  simp [correct, hj]

/-- The average on a locked sector equals the unconstrained uniform
average for every test missing at least one pool. Cross-multiplied. -/
theorem uniform_test (i : I) (f : (I → G) → ℝ)
    (miss : ∀ x y : I → G, (∀ j, j ≠ i → x j = y j) → f x = f y)
    (z : G) :
    (Fintype.card G : ℝ) * ∑ x ∈ sector z, f x = ∑ x, f x := by
  calc
    _ = ∑ _ : G, ∑ x ∈ sector z, f x := by simp
    _ = ∑ u : G, ∑ x ∈ sector u, f x :=
      sum_congr rfl fun u _ => invisible i f miss z u
    _ = _ := by
      simp only [sector, sum_filter]
      rw [sum_comm]
      simp

theorem count (i : I) (z : G) :
    Fintype.card G * (sector (I := I) z).card = Fintype.card (I → G) := by
  have h := uniform_test i (fun _ => 1) (fun _ _ _ => rfl) z
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ] at h
  exact_mod_cast h

/-- The readout takes every value. Distinct programs give distinct
permutations of the microscopic state space. -/
theorem faithful (i : I) : Function.Injective (gate (G := G) i) := by
  intro e d h
  ext z
  obtain ⟨x, hx⟩ := occupied i z
  rw [mem_sector] at hx
  have same := congrArg (fun p : Equiv.Perm (I → G) => readout (p x)) h
  change readout (correct i e x) = readout (correct i d x) at same
  rwa [compute, compute, hx] at same

end
end Unification.PoolRegister
