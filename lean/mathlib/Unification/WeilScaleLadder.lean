import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Integer gains on the planar oscillator energy ladder

In oscillator units the unshifted planar excitation basis has energy j+k+1.
The chosen gain embeds its occupation labels into another subset of the same
basis. It acts on energy labels; it is not a dilation of the position variable.
The classification of possible gains depends only on the energy ladder. -/

namespace Unification.WeilScaleLadder

abbrev State := ℕ × ℕ

def energy (s : State) : ℕ := s.1 + s.2 + 1

/-- The asymmetric choice of a first occupation records the zero-point offset. -/
def gain (m : ℕ) (s : State) : State := (m * s.1 + (m - 1), m * s.2)

private theorem lifted_first {m : ℕ} (hm : 0 < m) (s : State) :
    (gain m s).1 + 1 = m * (s.1 + 1) := by
  simp only [gain, Nat.mul_add, Nat.mul_one]
  omega

theorem energy_gain {m : ℕ} (hm : 0 < m) (s : State) :
    energy (gain m s) = m * energy s := by
  have h := lifted_first hm s
  change (gain m s).1 + m * s.2 + 1 = m * (s.1 + s.2 + 1)
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
  rw [Nat.mul_add, Nat.mul_one] at h
  omega

theorem gain_one (s : State) : gain 1 s = s := by simp [gain]

theorem gain_comp {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (s : State) :
    gain m (gain n s) = gain (m*n) s := by
  apply Prod.ext
  · apply Nat.add_right_cancel (m := 1)
    rw [lifted_first hm, lifted_first hn, lifted_first (Nat.mul_pos hm hn), Nat.mul_assoc]
  · exact (Nat.mul_assoc m n s.2).symm

theorem gain_injective {m : ℕ} (hm : 0 < m) : Function.Injective (gain m) := by
  intro s t h
  apply Prod.ext
  · have hfirst := congrArg (fun x : State => x.1 + 1) h
    change (gain m s).1 + 1 = (gain m t).1 + 1 at hfirst
    rw [lifted_first hm, lifted_first hm] at hfirst
    exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left hm hfirst)
  · exact Nat.eq_of_mul_eq_mul_left hm (congrArg Prod.snd h)

/-- Preserving the ladder allows mapping into a proper subset of its energies. -/
def PreservesLadder (r : ℝ) : Prop :=
  ∀ s : State, ∃ t : State, (energy t : ℝ) = r * energy s

theorem preservesLadder_iff (r : ℝ) :
    PreservesLadder r ↔ ∃ m : ℕ, 0 < m ∧ r = (m : ℝ) := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := h (0, 0)
    exact ⟨energy t, Nat.zero_lt_succ _, by simpa [energy] using ht.symm⟩
  · rintro ⟨m, hm, rfl⟩ s
    refine ⟨gain m s, ?_⟩
    exact_mod_cast energy_gain hm s

/-- The operators are distinguished already by the new energy of the ground state. -/
theorem gain_faithful {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : gain m = gain n) : m = n := by
  have he := congrArg (fun f : State → State => energy (f (0, 0))) h
  change energy (gain m (0, 0)) = energy (gain n (0, 0)) at he
  rw [energy_gain hm, energy_gain hn] at he
  simpa [energy] using he

/-- A gain of size at least two is prime exactly when it has no factorization
as two smaller positive gains. -/
theorem prime_gain_iff (p : ℕ) :
    p.Prime ↔ 2 ≤ p ∧ ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a < p ∧ b < p ∧
        gain p = gain a ∘ gain b := by
  rw [Nat.prime_iff_not_exists_mul_eq]
  refine and_congr_right fun hp => ?_
  constructor
  · rintro h ⟨a,b,ha,hb,hap,hbp,he⟩
    have hcomp : gain (a*b) = gain a ∘ gain b := funext fun s => (gain_comp ha hb s).symm
    have hav := gain_faithful (by omega : 0 < p) (Nat.mul_pos ha hb) (he.trans hcomp.symm)
    exact h ⟨a,b,hap,hbp,hav.symm⟩
  · rintro h ⟨a,b,hap,hbp,hab⟩
    have hpos : 0 < a*b := by omega
    obtain ⟨hane,hbne⟩ := mul_ne_zero_iff.mp hpos.ne'
    have ha := Nat.pos_of_ne_zero hane
    have hb := Nat.pos_of_ne_zero hbne
    exact h ⟨a,b,ha,hb,hap,hbp,by
      rw [← hab]
      exact funext fun s => (gain_comp ha hb s).symm⟩

/-- The local heat-kernel readout uses just the rates (4j+1)/2. -/
noncomputable def visibleRate (j : ℕ) : ℝ := (4 * j + 1) / 2

/-- Within the full real gain family the rates seen at the origin close only
under integer gains congruent to one modulo four. -/
theorem visible_gains_iff (r : ℝ) :
    (∀ j : ℕ, ∃ k : ℕ, visibleRate k = r * visibleRate j) ↔
      ∃ b : ℕ, r = 4 * (b : ℝ) + 1 := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := h 0
    refine ⟨b, ?_⟩
    simp [visibleRate] at hb
    linarith
  · rintro ⟨b, rfl⟩ j
    refine ⟨4*b*j+b+j, ?_⟩
    simp [visibleRate, Nat.cast_add, Nat.cast_mul]
    ring

/-- A nonidentity visible gain is indecomposable if every factorization within
the visible gain family uses the identity (the zero choice of parameter). -/
def VisibleAtom (m : ℕ) : Prop :=
  m % 4 = 1 ∧ 1 < m ∧ ∀ a b : ℕ, (4*a + 1) * (4*b + 1) = m → a = 0 ∨ b = 0

private theorem three_atoms {m : ℕ} (hm : m = 9 ∨ m = 21 ∨ m = 49) : VisibleAtom m := by
  refine ⟨by omega, by omega, ?_⟩
  intro a b h
  by_contra! hn
  have ha : a ≤ 2 := by
    by_contra! hlarge
    have hprod := Nat.mul_le_mul (show 13 ≤ 4*a+1 by omega) (show 5 ≤ 4*b+1 by omega)
    omega
  have hb : b ≤ 2 := by
    by_contra! hlarge
    have hprod := Nat.mul_le_mul (show 5 ≤ 4*a+1 by omega) (show 13 ≤ 4*b+1 by omega)
    omega
  interval_cases a <;> interval_cases b <;> omega

/-- The rate-preserving gain monoid has two distinct decompositions of 441
into indecomposable gains. -/
theorem visible_nonunique_example :
    VisibleAtom 9 ∧ VisibleAtom 21 ∧ VisibleAtom 49 ∧ (9:ℕ)*49 = 21*21 := by
  exact ⟨three_atoms (by omega), three_atoms (by omega), three_atoms (by omega), rfl⟩

/-- Referencing the same point-visible modes to their lowest mode gives the
positive transition frequencies. Index j names the transition to mode j+1. -/
noncomputable def groundGap (j : ℕ) : ℝ := visibleRate (j+1) - visibleRate 0

theorem groundGap_eq (j : ℕ) : groundGap j = 2 * ((j : ℝ) + 1) := by
  simp [groundGap, visibleRate]
  ring

/-- Exactly the positive integer gains act on every positive transition
frequency recorded relative to the lowest mode. -/
theorem ground_gap_gains_iff (r : ℝ) :
    (∀ j : ℕ, ∃ k : ℕ, groundGap k = r * groundGap j) ↔
      ∃ m : ℕ, 0 < m ∧ r = (m : ℝ) := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h 0
    refine ⟨k+1, Nat.succ_pos k, ?_⟩
    simp [groundGap_eq] at hk
    push_cast
    linarith
  · rintro ⟨m, hm, rfl⟩ j
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    refine ⟨(a+1)*j+a, ?_⟩
    simp [groundGap_eq, Nat.cast_add, Nat.cast_mul]
    ring

end Unification.WeilScaleLadder
