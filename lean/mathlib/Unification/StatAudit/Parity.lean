import Unification.StatAudit.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Proper-subset marginals versus joint independence (parity blind spot)

For `n ≥ 2` fair bits, the uniform distribution on all `2^n` strings and the uniform
distribution on the `2^(n - 1)` even-parity strings agree on the joint distribution of
every proper subset of coordinates (every marginal of order strictly below `n`).
The uniform distribution is jointly independent, while the even-parity distribution is
not; moreover, on the support of the even-parity distribution any `n - 1` coordinates
uniquely determine the remaining coordinate.
-/

noncomputable section
namespace Unification.StatAudit

open Finset

/-- A finite probability distribution on `n`-bit binary strings. -/
structure BitDist (n : ℕ) where
  /-- Probability mass function on `Fin n → Bool`. -/
  pmf : (Fin n → Bool) → ℝ
  /-- Every probability mass is nonnegative. -/
  nonneg : ∀ x, 0 ≤ pmf x
  /-- Total probability mass equals one. -/
  sum_one : ∑ x : Fin n → Bool, pmf x = 1

/-- XOR parity of an `n`-bit string, valued in `ZMod 2` (`0` for even, `1` for odd). -/
def bitParity {n : ℕ} (x : Fin n → Bool) : ZMod 2 :=
  ∑ i : Fin n, if x i then (1 : ZMod 2) else 0

/-- Flip coordinate `k` of a bit string. -/
def flipAt {n : ℕ} (x : Fin n → Bool) (k : Fin n) : Fin n → Bool :=
  Function.update x k (!x k)

theorem flipAt_flipAt {n : ℕ} (x : Fin n → Bool) (k : Fin n) :
    flipAt (flipAt x k) k = x := by
  funext i
  by_cases h : i = k
  · subst h
    simp [flipAt]
  · simp [flipAt, h]

theorem bitParity_flipAt {n : ℕ} (x : Fin n → Bool) (k : Fin n) :
    bitParity (flipAt x k) = bitParity x + 1 := by
  unfold bitParity
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hrest :
      ∑ i ∈ Finset.univ.erase k, (if flipAt x k i then (1 : ZMod 2) else 0) =
      ∑ i ∈ Finset.univ.erase k, (if x i then (1 : ZMod 2) else 0) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ k := (Finset.mem_erase.mp hi).1
    simp [flipAt, hne]
  rw [hrest]
  have hfk : flipAt x k k = !x k := by simp [flipAt]
  have hk : (if flipAt x k k then (1 : ZMod 2) else 0) =
      (if x k then (1 : ZMod 2) else 0) + 1 := by
    rw [hfk]
    cases x k <;> decide
  rw [hk]
  ring

private lemma card_even_eq_card_odd_of_flip {n : ℕ} (C : Finset (Fin n → Bool)) (k : Fin n)
    (hC : ∀ x ∈ C, flipAt x k ∈ C) :
    (C.filter fun x => bitParity x = 0).card =
      (C.filter fun x => bitParity x = 1).card := by
  refine Finset.card_bij (fun x _ => flipAt x k) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    refine ⟨hC x hx.1, ?_⟩
    rw [bitParity_flipAt, hx.2, zero_add]
  · intro x _ y _ hxy
    have hinv := congrArg (fun z => flipAt z k) hxy
    simpa [flipAt_flipAt] using hinv
  · intro y hy
    simp only [Finset.mem_filter] at hy
    refine ⟨flipAt y k, ?_, flipAt_flipAt y k⟩
    simp only [Finset.mem_filter]
    refine ⟨hC y hy.1, ?_⟩
    rw [bitParity_flipAt, hy.2]
    decide

private lemma two_mul_card_even_of_flip {n : ℕ} (C : Finset (Fin n → Bool)) (k : Fin n)
    (hC : ∀ x ∈ C, flipAt x k ∈ C) :
    2 * (C.filter fun x => bitParity x = 0).card = C.card := by
  have hpart : (C.filter fun x => bitParity x = 0).card +
      (C.filter fun x => ¬ bitParity x = 0).card = C.card :=
    Finset.card_filter_add_card_filter_not (s := C) (p := fun x => bitParity x = 0)
  have hneg : C.filter (fun x => ¬ bitParity x = 0) = C.filter (fun x => bitParity x = 1) := by
    ext x
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    generalize bitParity x = b
    fin_cases b
    · exact ⟨fun h => absurd rfl h, fun h => absurd h zero_ne_one⟩
    · exact ⟨fun _ => rfl, fun _ => one_ne_zero⟩
  rw [hneg, ← card_even_eq_card_odd_of_flip C k hC] at hpart
  omega

/-- Uniform distribution on all `n`-bit binary strings (independent fair bits). -/
def uniformDist (n : ℕ) : BitDist n where
  pmf := fun _ => (1 : ℝ) / (2 : ℝ) ^ n
  nonneg := fun _ => by positivity
  sum_one := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
      simp [Fintype.card_pi, Fintype.card_bool]
    rw [hcard]
    have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp

/-- Uniform distribution on even-parity `n`-bit binary strings (`n ≥ 1`). -/
def evenParityDist (n : ℕ) (hn : 1 ≤ n) : BitDist n where
  pmf := fun x => if bitParity x = 0 then (2 : ℝ) / (2 : ℝ) ^ n else 0
  nonneg := fun x => by
    split_ifs <;> positivity
  sum_one := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h2 : 2 * (Finset.univ.filter fun x : Fin n → Bool => bitParity x = 0).card =
        (Finset.univ : Finset (Fin n → Bool)).card :=
      two_mul_card_even_of_flip Finset.univ ⟨0, by omega⟩ (fun _ _ => Finset.mem_univ _)
    have hcard : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
      simp [Finset.card_univ, Fintype.card_pi, Fintype.card_bool]
    rw [hcard] at h2
    have h2R : 2 * ((Finset.univ.filter fun x : Fin n → Bool => bitParity x = 0).card : ℝ) =
        (2 : ℝ) ^ n := by
      exact_mod_cast h2
    have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp
    linarith

/-- Marginal probability that coordinates in `S` match the assignment `a`. -/
def marginal {n : ℕ} (μ : BitDist n) (S : Finset (Fin n)) (a : Fin n → Bool) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ∀ i ∈ S, x i = a i), μ.pmf x

/-- The collection of all proper-subset marginals (every order strictly below `n`). -/
def properMarginals {n : ℕ} (μ : BitDist n) :
    {S : Finset (Fin n) // S ≠ Finset.univ} → (Fin n → Bool) → ℝ :=
  fun S a => marginal μ S.1 a

/-- Joint independence of the `n` bit coordinates. -/
def IsIndependent {n : ℕ} (μ : BitDist n) : Prop :=
  ∀ x : Fin n → Bool, μ.pmf x = ∏ i : Fin n, marginal μ {i} x

/-- The uniform and even-parity distributions agree on every proper-subset marginal. -/
theorem evenParity_same_properMarginals {n : ℕ} (hn : 1 ≤ n) :
    properMarginals (uniformDist n) = properMarginals (evenParityDist n hn) := by
  funext ⟨S, hS⟩ a
  have hex : ∃ k : Fin n, k ∉ S := by
    by_contra hall
    push Not at hall
    exact hS (Finset.eq_univ_of_forall hall)
  obtain ⟨k, hk⟩ := hex
  set C : Finset (Fin n → Bool) := Finset.univ.filter (fun x => ∀ i ∈ S, x i = a i)
  have hC : ∀ x ∈ C, flipAt x k ∈ C := by
    intro x hx
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    intro i hi
    have hik : i ≠ k := fun h => hk (h ▸ hi)
    simp [flipAt, hik, hx i hi]
  have h2 := two_mul_card_even_of_flip C k hC
  have h2R : 2 * ((C.filter fun x => bitParity x = 0).card : ℝ) = (C.card : ℝ) := by
    exact_mod_cast h2
  have hlhs : marginal (uniformDist n) S a = (C.card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ n) := by
    simp [marginal, C, uniformDist, Finset.sum_const, nsmul_eq_mul]
  have hrhs : marginal (evenParityDist n hn) S a =
      ((C.filter fun x => bitParity x = 0).card : ℝ) * ((2 : ℝ) / (2 : ℝ) ^ n) := by
    simp [marginal, C, evenParityDist, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change marginal (uniformDist n) S a = marginal (evenParityDist n hn) S a
  rw [hlhs, hrhs]
  have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp
  linarith

/-- Every single-bit marginal of the uniform distribution is `1 / 2`. -/
theorem uniform_single_marginal {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    marginal (uniformDist n) {i} x = 1 / 2 := by
  set C : Finset (Fin n → Bool) := Finset.univ.filter (fun y => y i = x i)
  have hCeq : Finset.univ.filter (fun y : Fin n → Bool => ∀ j ∈ ({i} : Finset (Fin n)), y j = x j) = C := by
    ext y
    simp [C]
  have hbij : C.card = (Finset.univ.filter fun y : Fin n → Bool => ¬ y i = x i).card := by
    refine Finset.card_bij (fun y _ => flipAt y i) ?_ ?_ ?_
    · intro y hy
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      simp [flipAt, hy]
    · intro y _ z _ hyz
      have hinv := congrArg (fun w => flipAt w i) hyz
      simpa [flipAt_flipAt] using hinv
    · intro z hz
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      refine ⟨flipAt z i, ?_, flipAt_flipAt z i⟩
      have hne : z i = !x i := by
        cases hzi : z i <;> cases hxi : x i <;> simp_all
      simp [flipAt, hne]
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n → Bool)))
    (p := fun y => y i = x i)
  have hcard : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
    simp [Finset.card_univ, Fintype.card_pi, Fintype.card_bool]
  have h2 : 2 * C.card = 2 ^ n := by
    change C.card + (Finset.univ.filter fun y : Fin n → Bool => ¬ y i = x i).card =
      (Finset.univ : Finset (Fin n → Bool)).card at hpart
    omega
  have h2R : 2 * (C.card : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast h2
  have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
  simp only [marginal, hCeq, uniformDist, Finset.sum_const, nsmul_eq_mul]
  field_simp
  linarith

/-- The uniform distribution on `n` bits is jointly independent. -/
theorem uniform_isIndependent (n : ℕ) : IsIndependent (uniformDist n) := by
  intro x
  simp_rw [uniform_single_marginal]
  simp only [uniformDist, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div_pow]

/-- For `n ≥ 2`, the even-parity distribution is not jointly independent. -/
theorem evenParity_not_isIndependent {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsIndependent (evenParityDist n (by omega)) := by
  intro hind
  let x₀ : Fin n → Bool := flipAt (fun _ => false) ⟨0, by omega⟩
  have hzero : bitParity (fun _ : Fin n => false) = 0 := by
    simp [bitParity]
  have hpar : bitParity x₀ = 1 := by
    dsimp [x₀]
    rw [bitParity_flipAt, hzero, zero_add]
  have hpmf0 : (evenParityDist n (by omega)).pmf x₀ = 0 := by
    simp [evenParityDist, hpar]
  have hmarg : ∀ i : Fin n, marginal (evenParityDist n (by omega)) {i} x₀ = 1 / 2 := by
    intro i
    have hne_univ : ({i} : Finset (Fin n)) ≠ Finset.univ := by
      intro heq
      let j : Fin n := if i = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hj : j ∈ ({i} : Finset (Fin n)) := by
        rw [heq]
        exact Finset.mem_univ j
      rw [Finset.mem_singleton] at hj
      by_cases hi0 : i = ⟨0, by omega⟩
      · simp only [j, hi0, ↓reduceIte] at hj
        exact absurd (congrArg Fin.val hj) (by norm_num)
      · simp only [j, hi0, ↓reduceIte] at hj
        exact hi0 hj.symm
    have hsame := congrFun (congrFun (evenParity_same_properMarginals (by omega)) ⟨{i}, hne_univ⟩) x₀
    change marginal (uniformDist n) {i} x₀ = marginal (evenParityDist n (by omega)) {i} x₀ at hsame
    rw [← hsame, uniform_single_marginal]
  have heq := hind x₀
  rw [hpmf0] at heq
  simp only [hmarg, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at heq
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  linarith

/-- On the support of the even-parity distribution, any `n - 1` coordinates determine the last. -/
theorem evenParity_determined_by_others {n : ℕ} (hn : 1 ≤ n)
    (x y : Fin n → Bool)
    (hx : 0 < (evenParityDist n hn).pmf x)
    (hy : 0 < (evenParityDist n hn).pmf y)
    (k : Fin n) (hother : ∀ i, i ≠ k → x i = y i) :
    x k = y k := by
  have hpx : bitParity x = 0 := by
    by_contra hne
    simp [evenParityDist, hne] at hx
  have hpy : bitParity y = 0 := by
    by_contra hne
    simp [evenParityDist, hne] at hy
  have hsum : bitParity x = bitParity y := hpx.trans hpy.symm
  unfold bitParity at hsum
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hsum
  have hrest :
      ∑ i ∈ Finset.univ.erase k, (if x i then (1 : ZMod 2) else 0) =
      ∑ i ∈ Finset.univ.erase k, (if y i then (1 : ZMod 2) else 0) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hother i (Finset.mem_erase.mp hi).1]
  rw [hrest] at hsum
  have hk : (if x k then (1 : ZMod 2) else 0) = (if y k then (1 : ZMod 2) else 0) :=
    add_right_cancel hsum
  cases hxk : x k <;> cases hyk : y k <;> simp_all

/-- Blind spot: for `n ≥ 2` fair bits, all proper-subset marginals cannot distinguish
joint independence from the even-parity constraint. -/
theorem parity_blindSpot {n : ℕ} (hn : 2 ≤ n) :
    BlindSpot (properMarginals (n := n)) IsIndependent :=
  BlindSpot.ofPair
    (uniformDist n)
    (evenParityDist n (by omega))
    (evenParity_same_properMarginals (by omega))
    (uniform_isIndependent n)
    (evenParity_not_isIndependent hn)

/-- Corollary: no function of all proper-subset marginals decides joint independence. -/
theorem parity_not_decidable {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ g : ({S : Finset (Fin n) // S ≠ Finset.univ} → (Fin n → Bool) → ℝ) → Prop,
      ∀ μ : BitDist n, g (properMarginals μ) ↔ IsIndependent μ :=
  (parity_blindSpot hn).not_decidable_by_stat

end Unification.StatAudit
end
