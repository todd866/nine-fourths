import Unification.PoolRegister

/-!
# A collective phase from local contacts

At each link a finite phase is shifted by the local offset and then
passed on or replaced by a uniform draw. Sum over the intermediate
phases without giving the last site the population sum.
-/

namespace FoldPhaseRelay
noncomputable section
open Finset Unification.PoolRegister

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- A link retains its preferred value a with probability r and otherwise
draws afresh. The fresh draw can also give a. -/
def link (r : ℝ) (a b : G) : ℝ :=
  (if b = a then r else 0) + (1-r) / Fintype.card G

theorem link_sum (r : ℝ) (a : G) : ∑ b, link r a b = 1 := by
  have hn : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [link, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const,
    card_univ, nsmul_eq_mul]
  field_simp
  ring

theorem link_nonneg {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) (a b : G) :
    0 ≤ link r a b := by
  apply add_nonneg
  · split_ifs
    · exact hr.1
    · exact le_rfl
  · exact div_nonneg (sub_nonneg.mpr hr.2) (by positivity)

theorem compose (r s : ℝ) (a z b : G) :
    ∑ y, link r a y * link s (y+z) b = link (r*s) (a+z) b := by
  have e (y : G) : link s (y+z) b =
      (if y = b-z then s else 0) + (1-s) / Fintype.card G := by
    simp only [link, eq_sub_iff_add_eq, eq_comm (a := b)]
  simp only [e, mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq',
    mem_univ, ite_true, ← sum_mul, link_sum, one_mul]
  unfold link
  simp only [sub_eq_iff_eq_add]
  split_ifs <;> ring

/-- A chain is defined by local transitions, including a prescribed
start phase. The empty chain transmits it unchanged. -/
def chain : {n : ℕ} → (Fin n → ℝ) → (Fin n → G) → G → G → ℝ
  | 0, _, _, a, b => if b = a then 1 else 0
  | n+1, r, x, a, b =>
    ∑ y, link (r 0) (a+x 0) y *
      chain (n := n) (fun j => r j.succ) (fun j => x j.succ) y b

/-- Summing out every intermediate phase gives a single attenuated
channel, even when every link has a different strength. -/
theorem end_law {n : ℕ} (r : Fin n → ℝ) (x : Fin n → G) (a b : G) :
    chain r x a b = link (∏ j, r j) (a + readout x) b := by
  induction n generalizing a with
  | zero => simp [chain, readout, link]
  | succ n ih =>
    rw [chain, Fin.prod_univ_succ]
    simp_rw [ih]
    rw [compose]
    simp only [readout, Fin.sum_univ_succ x, add_assoc]

theorem strength {n : ℕ} {r : Fin n → ℝ} (h : ∀ j, r j ∈ Set.Icc (0:ℝ) 1) :
    (∏ j, r j) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨prod_nonneg fun j _ => (h j).1, prod_le_one₀ (fun j _ => (h j).1) fun j _ => (h j).2⟩

/-- The mass for matching the two ends favours one orientation by
exactly the product of the local strengths. -/
theorem contrast {n : ℕ} (r : Fin n → ℝ) (x : Fin n → G) (a b : G)
    (hb : b ≠ a + readout x) :
    chain r x a (a + readout x) - chain r x a b = ∏ j, r j := by
  simp [end_law, link, hb]

/-- A free end gives no preference to any set of offsets. -/
theorem open_end {n : ℕ} (r : Fin n → ℝ) (x : Fin n → G) (a : G) :
    ∑ b, chain r x a b = 1 := by
  simp_rw [end_law]
  exact link_sum _ _

/-- For a common imperfect link the contrast vanishes with length. -/
theorem long_chain {r : ℝ} (hr : 0 ≤ r) (hlt : r < 1) :
    Filter.Tendsto (fun n : ℕ => ∏ _j : Fin n, r) Filter.atTop (nhds 0) := by
  simpa using tendsto_pow_atTop_nhds_zero_of_lt_one hr hlt

end
end FoldPhaseRelay
