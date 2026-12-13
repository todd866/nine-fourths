import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Antichain
import Mathlib.Tactic
import Unification.OrbitStability
import Unification.Rivals.CausalSetTheory

/-!
# Myrheim–Meyer ordering fraction and causal-set dimension counting

Formalises the **counting route** from causal-set theory to spacetime dimension via the
expected ordering fraction of sprinkled points in a Minkowski causal diamond:

- **Jan Myrheim (1978)**, *"Statistical geometry"*, *CERN preprint*.
- **David A. Meyer (1988)**, *"The dimension of ordered sets"*, *Physical Review Letters*
  61, 753–756.

The Poisson-sprinkling **expectation** that the sample fraction equals the closed form
`myrheimMeyerFunction d` is **not proved** here (measure theory); it enters only as an
explicit `SprinklingExpectation` premise documented as published.

## Summary of proved results
1. **`orderingFraction`:** for a finite partial order, fraction of comparable unordered pairs;
   `0 ≤ f ≤ 1`; `f = 1` on total orders, `f = 0` on antichains.
2. **`myrheimMeyerFunction`:** `F(d) = Γ(d+1)Γ(d/2) / (2 Γ(3d/2))`; evaluations `F(1)=1`,
   `F(2)=1/2`, `F(4)=1/10`; strict decrease on `d = 1,…,6`.
3. **`mmDimension`:** inverse on that range; under `SprinklingExpectation`, fraction `1/10`
   yields spacetime dimension `4 = 3 + 1`.
4. **`counting_orbit_agree_on_three_plus_one` / `counting_orbit_disagreement_witness`:**
   comparison with the orbit route to spatial dimension `3`
   (`OrbitStability.stable_dimension_gaussPotential_iff_three`).

**THESIS.** Ordering-fraction counting and orbit stability are independent routes to dimension;
agreement at observed fraction `1/10` is their joint `3 + 1` prediction, not a single mechanism.
-/

namespace Unification.Rivals.MyrheimMeyer

open Finset
open Unification.OrbitStability

noncomputable section

/-! ## Section 1: Ordering fraction of a finite partial order -/

namespace OrderingFraction

/-- Directed pairs of **distinct** comparable elements. -/
def directedComparablePairs (α : Type*) [Fintype α] [DecidableEq α] [PartialOrder α] [DecidableLE α] :
    Finset (α × α) :=
  (univ : Finset α).offDiag.filter fun p => p.1 ≤ p.2 ∨ p.2 ≤ p.1

/-- Number of unordered comparable pairs. -/
def comparablePairCount (α : Type*) [Fintype α] [DecidableEq α] [PartialOrder α] [DecidableLE α] : ℕ :=
  (directedComparablePairs α).card / 2

def pairDenom (n : ℕ) : ℕ :=
  Nat.choose n 2

/-- Ordering fraction `(# comparable pairs) / C(n,2)` (`0` when `n < 2`). -/
noncomputable def orderingFraction (α : Type*) [Fintype α] [DecidableEq α] [PartialOrder α] [DecidableLE α] :
    ℝ :=
  if h : Fintype.card α < 2 then (0 : ℝ)
  else (comparablePairCount α : ℝ) / pairDenom (Fintype.card α)

theorem directedComparablePairs_subset_offDiag (α : Type*) [Fintype α] [DecidableEq α]
    [PartialOrder α] [DecidableLE α] :
    directedComparablePairs α ⊆ univ.offDiag :=
  fun _ hp => (mem_filter.mp hp).1

theorem comparablePairCount_le_pairDenom (α : Type*) [Fintype α] [DecidableEq α] [PartialOrder α]
    [DecidableLE α] :
    comparablePairCount α ≤ pairDenom (Fintype.card α) := by
  have hle := card_le_card (directedComparablePairs_subset_offDiag α)
  rw [offDiag_card, card_univ] at hle
  have hle' : (directedComparablePairs α).card ≤ Fintype.card α * (Fintype.card α - 1) := by
    simpa [Nat.mul_sub_left_distrib] using hle
  unfold comparablePairCount pairDenom
  rw [Nat.choose_two_right]
  exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).2 <|
    (Nat.div_mul_le_self (directedComparablePairs α).card 2).trans hle'

theorem orderingFraction_nonneg (α : Type*) [Fintype α] [DecidableEq α] [PartialOrder α] [DecidableLE α] :
    0 ≤ orderingFraction α := by
  unfold orderingFraction
  split_ifs with hn
  · norm_num
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem orderingFraction_le_one (α : Type*) [Fintype α] [DecidableEq α] [PartialOrder α] [DecidableLE α] :
    orderingFraction α ≤ 1 := by
  unfold orderingFraction
  split_ifs with hn
  · norm_num
  · have h2 : 2 ≤ Fintype.card α := by omega
    have hpos : 0 < pairDenom (Fintype.card α) := by
      unfold pairDenom
      exact Nat.choose_pos (by omega : 2 ≤ Fintype.card α)
    rw [div_le_one (by exact_mod_cast hpos : (0 : ℝ) < _)]
    exact_mod_cast comparablePairCount_le_pairDenom α

/-- On a finite chain (`Fin n` linearly ordered, `n ≥ 2`), `f = 1`. -/
theorem orderingFraction_chain {n : ℕ} (hn : 2 ≤ n) :
    orderingFraction (Fin n) = 1 := by
  classical
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hn' : ¬ Fintype.card (Fin n) < 2 := by rw [hcard]; omega
  have hc : comparablePairCount (Fin n) = Nat.choose n 2 := by
    dsimp [comparablePairCount]
    have hcard_eq :
        (directedComparablePairs (Fin n)).card = (univ : Finset (Fin n)).offDiag.card := by
      have hsup :
          (univ : Finset (Fin n)).offDiag ⊆ directedComparablePairs (Fin n) := fun p hp => by
        simp only [directedComparablePairs, mem_filter, mem_offDiag, mem_univ, true_and]
        rcases mem_offDiag.mp hp with ⟨_, _, hne⟩
        exact ⟨hne, le_total p.1 p.2⟩
      exact le_antisymm (card_le_card (directedComparablePairs_subset_offDiag (Fin n))) (card_le_card hsup)
    rw [hcard_eq, offDiag_card, card_univ, hcard]
    have h1 : n * n - n = n * (n - 1) := by rw [Nat.mul_sub_left_distrib]; omega
    rw [h1, Nat.choose_two_right]
  have hne : (Nat.choose n 2 : ℝ) ≠ 0 := mod_cast (Nat.choose_pos hn).ne'
  have hfrac :
      orderingFraction (Fin n) = (Nat.choose n 2 : ℝ) / (Nat.choose n 2 : ℝ) := by
    dsimp [orderingFraction, pairDenom]
    have hlt : ¬ Fintype.card (Fin n) < 2 := Nat.not_lt.mpr (by rwa [hcard])
    rw [if_neg hlt]
    simp [hcard, hc, Nat.choose_two_right]
  rw [hfrac, div_self hne]

/-- On an antichain (`n ≥ 2`), no unordered pair is comparable. -/
theorem orderingFraction_antichain {n : ℕ}
    (hanti : IsAntichain (· ≤ ·) (Set.univ : Set (Fin n))) (hn : 2 ≤ n) :
    orderingFraction (Fin n) = 0 := by
  classical
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hn' : ¬ Fintype.card (Fin n) < 2 := by rw [hcard]; omega
  have hc : comparablePairCount (Fin n) = 0 := by
    dsimp [comparablePairCount]
    have hempty : (directedComparablePairs (Fin n)).card = 0 := by
      by_contra hne
      have hpos : 0 < (directedComparablePairs (Fin n)).card := Nat.pos_of_ne_zero hne
      rcases Finset.card_pos.mp hpos with ⟨p, hp⟩
      simp only [directedComparablePairs, mem_filter, mem_offDiag, mem_univ, true_and] at hp
      rcases hp with ⟨hne, hcmp⟩
      rcases hcmp with hle | hle
      · have hlt : p.1 < p.2 := lt_of_le_of_ne hle hne
        exact absurd hlt ((isAntichain_iff_forall_not_lt.mp hanti) (Set.mem_univ _) (Set.mem_univ _))
      · have hlt : p.2 < p.1 := lt_of_le_of_ne hle hne.symm
        exact absurd hlt ((isAntichain_iff_forall_not_lt.mp hanti) (Set.mem_univ _) (Set.mem_univ _))
    simpa [hempty, card_empty]
  dsimp [orderingFraction, pairDenom]
  simp [hn', hc, hcard, Nat.choose_two_right, zero_div]

end OrderingFraction

open OrderingFraction

/-! ## Section 2: Myrheim–Meyer function -/

/-- Myrheim–Meyer function `F(d) = Γ(d+1) Γ(d/2) / (2 Γ(3d/2))`. -/
noncomputable def myrheimMeyerFunction (d : ℕ) : ℝ :=
  let half : ℝ := (1 : ℝ) / 2
  let dR : ℝ := d
  Real.Gamma (d + 1) * Real.Gamma (dR * half) / (2 * Real.Gamma (3 * dR * half))

open scoped Nat in

theorem myrheimMeyerFunction_one : myrheimMeyerFunction 1 = 1 := by
  unfold myrheimMeyerFunction
  simp only [Nat.cast_one, mul_one, one_mul]
  rw [show Real.Gamma (1 + 1) = 1 from by norm_num [Real.Gamma_nat_eq_factorial],
    show Real.Gamma (1 / 2) = Real.sqrt Real.pi from Real.Gamma_one_half_eq,
    show Real.Gamma (3 * (1 / 2)) = Real.sqrt Real.pi / 2 from by
      convert Real.Gamma_nat_add_half 1 using 2 <;> norm_num]
  field_simp <;> ring

theorem myrheimMeyerFunction_two : myrheimMeyerFunction 2 = 1 / 2 := by
  unfold myrheimMeyerFunction
  norm_num [Real.Gamma_nat_eq_factorial, Real.Gamma_one]

theorem myrheimMeyerFunction_four : myrheimMeyerFunction 4 = 1 / 10 := by
  unfold myrheimMeyerFunction
  norm_num [Real.Gamma_nat_eq_factorial]

theorem myrheimMeyerFunction_three : myrheimMeyerFunction 3 = 8 / 35 := by
  unfold myrheimMeyerFunction
  simp only [Nat.cast_ofNat, mul_one, one_mul]
  rw [show Real.Gamma (3 + 1) = 6 from by norm_num [Real.Gamma_nat_eq_factorial],
    show Real.Gamma (3 * (1 / 2)) = Real.sqrt Real.pi / 2 from by
      convert Real.Gamma_nat_add_half 1 using 2 <;> norm_num,
    show Real.Gamma (3 * 3 * (1 / 2)) = 105 * Real.sqrt Real.pi / 16 from by
      convert Real.Gamma_nat_add_half 4 using 2 <;> norm_num]
  field_simp
  norm_num

theorem myrheimMeyerFunction_six : myrheimMeyerFunction 6 = 1 / 56 := by
  unfold myrheimMeyerFunction
  norm_num [Real.Gamma_nat_eq_factorial]

private def mmStepLt (d : ℕ) : Prop := myrheimMeyerFunction (d + 1) < myrheimMeyerFunction d

private theorem mmStepLt_one : mmStepLt 1 := by
  dsimp [mmStepLt]
  linarith [myrheimMeyerFunction_one, myrheimMeyerFunction_two]

private theorem mmStepLt_two : mmStepLt 2 := by
  dsimp [mmStepLt]
  linarith [myrheimMeyerFunction_two, myrheimMeyerFunction_three]

private theorem mmStepLt_three : mmStepLt 3 := by
  dsimp [mmStepLt]
  have h4 : myrheimMeyerFunction 4 = 1 / 10 := myrheimMeyerFunction_four
  linarith [myrheimMeyerFunction_three, h4]

private theorem mmStepLt_four : mmStepLt 4 := by
  dsimp [mmStepLt]
  have hbound : myrheimMeyerFunction 5 < (1 / 10 : ℝ) := by
    unfold myrheimMeyerFunction
    simp only [Nat.cast_ofNat, mul_one, one_mul]
    rw [show Real.Gamma (5 + 1) = 120 from by norm_num [Real.Gamma_nat_eq_factorial],
      show Real.Gamma (5 * (1 / 2)) = 3 * Real.sqrt Real.pi / 4 from by
        convert Real.Gamma_nat_add_half 2 using 2 <;> norm_num,
      show Real.Gamma (3 * 5 * (1 / 2)) = 135135 * Real.sqrt Real.pi / 128 from by
        convert Real.Gamma_nat_add_half 7 using 2 <;> norm_num]
    field_simp
    norm_num
  simpa [myrheimMeyerFunction_four] using hbound

private theorem mmStepLt_five : mmStepLt 5 := by
  dsimp [mmStepLt]
  have hbound : (1 / 56 : ℝ) < myrheimMeyerFunction 5 := by
    unfold myrheimMeyerFunction
    simp only [Nat.cast_ofNat, mul_one, one_mul]
    rw [show Real.Gamma (5 + 1) = 120 from by norm_num [Real.Gamma_nat_eq_factorial],
      show Real.Gamma (5 * (1 / 2)) = 3 * Real.sqrt Real.pi / 4 from by
        convert Real.Gamma_nat_add_half 2 using 2 <;> norm_num,
      show Real.Gamma (3 * 5 * (1 / 2)) = 135135 * Real.sqrt Real.pi / 128 from by
        convert Real.Gamma_nat_add_half 7 using 2 <;> norm_num]
    field_simp
    norm_num
  simpa [myrheimMeyerFunction_six] using hbound

theorem myrheimMeyerFunction_strictMono_step {d : ℕ} (hd : 1 ≤ d) (hd' : d < 6) :
    myrheimMeyerFunction (d + 1) < myrheimMeyerFunction d := by
  interval_cases d
  · exact mmStepLt_one
  · exact mmStepLt_two
  · exact mmStepLt_three
  · exact mmStepLt_four
  · exact mmStepLt_five

theorem myrheimMeyerFunction_strictAnti_on_decade {d d' : ℕ}
    (hd : 1 ≤ d) (hlt : d < d') (hd' : d' ≤ 6) :
    myrheimMeyerFunction d' < myrheimMeyerFunction d := by
  have hdlt6 : d < 6 := by omega
  suffices ∀ k : ℕ, 0 < k → k ≤ d' - d → myrheimMeyerFunction (d + k) < myrheimMeyerFunction d by
    have hn : 0 < d' - d := Nat.sub_pos_of_lt hlt
    have h := this (d' - d) hn le_rfl
    simpa [Nat.add_sub_cancel' (Nat.le_of_lt hlt)] using h
  intro k hk hkle
  induction k with
  | zero => simp at hk
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      simpa [Nat.add_zero] using myrheimMeyerFunction_strictMono_step hd hdlt6
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      have ih' := ih hkpos (by omega)
      have hstep :=
        myrheimMeyerFunction_strictMono_step (by omega : 1 ≤ d + k) (by omega : d + k < 6)
      exact hstep.trans ih'

/-! ## Section 3: Sprinkling premise and dimension estimator -/

/--
**Published premise** (Myrheim 1978; Meyer 1988): Poisson sprinkling in a `d`-dimensional
Minkowski causal diamond yields expected ordering fraction `f`. The measure-theoretic proof
is omitted.
-/
structure SprinklingExpectation (d : ℕ) (f : ℝ) : Prop where
  expected_eq_closed_form : f = myrheimMeyerFunction d

noncomputable def mmDimensionSet (f : ℝ) : Set ℕ :=
  {d | 1 ≤ d ∧ d ≤ 6 ∧ myrheimMeyerFunction d = f}

/-- The unique `d ∈ {1,…,6}` with `F d = f` (sup of the preimage; `0` when empty). -/
noncomputable def mmDimension (f : ℝ) : ℕ :=
  sSup (mmDimensionSet f)

theorem myrheimMeyer_preimage_unique {f : ℝ} {d d' : ℕ}
    (hd : 1 ≤ d) (hdu : d ≤ 6) (heq : myrheimMeyerFunction d = f)
    (hd' : 1 ≤ d') (hdu' : d' ≤ 6) (heq' : myrheimMeyerFunction d' = f) : d = d' := by
  rcases lt_trichotomy d d' with hlt | rfl | hgt
  · have := myrheimMeyerFunction_strictAnti_on_decade hd hlt hdu'
    linarith [heq, heq']
  · rfl
  · have := myrheimMeyerFunction_strictAnti_on_decade hd' hgt hdu
    linarith [heq, heq']

theorem mmDimension_eq_of_expectation {d : ℕ} {f : ℝ} (hd : 1 ≤ d) (hdu : d ≤ 6)
    (h : SprinklingExpectation d f) : mmDimension f = d := by
  have hmem : d ∈ mmDimensionSet f := ⟨hd, hdu, h.expected_eq_closed_form.symm⟩
  have huniq : ∀ x ∈ mmDimensionSet f, x = d := by
    intro x ⟨hx₁, hx₂, hx₃⟩
    exact myrheimMeyer_preimage_unique hx₁ hx₂ hx₃ hd hdu h.expected_eq_closed_form.symm
  have hsing : mmDimensionSet f = {d} := by
    ext x
    simp only [mmDimensionSet, Set.mem_singleton_iff]
    exact ⟨fun hx => huniq x hx, fun hx => hx ▸ hmem⟩
  simp [mmDimension, hsing, csSup_singleton]

theorem mmDimension_tenth_gives_four (h : SprinklingExpectation 4 (1 / 10)) :
    mmDimension (1 / 10) = 4 :=
  mmDimension_eq_of_expectation (by norm_num) (by norm_num) h

theorem mmDimension_tenth_gives_three_plus_one (h : SprinklingExpectation 4 (1 / 10)) :
    mmDimension (1 / 10) = 3 + 1 := by
  rw [mmDimension_tenth_gives_four h, show (3 + 1 : ℕ) = 4 by rfl]

/-! ## Section 4: Comparison with the orbit route (`Rivals/Compare` style) -/

theorem orbit_route_spatial_dim_three {m k L : ℝ} (hm : 0 < m) (hk : 0 < k) (hL : 0 < L)
    (hOrbit : RecordEscapes 3 ∧ HasStableBoundOrbit 3 m k L) :
    ∀ d : ℕ, (RecordEscapes d ∧ HasStableBoundOrbit d m k L) → d = 3 := by
  intro d hd
  exact (stable_dimension_gaussPotential_iff_three d hm hk hL).mp hd

/--
**Agreement corollary.** Orbit route spatial dimension `3` plus sprinkling at `f = 1/10`
identify spacetime dimension `3 + 1`.
-/
theorem counting_orbit_agree_on_three_plus_one {m k L : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hL : 0 < L)
    (hOrbit : RecordEscapes 3 ∧ HasStableBoundOrbit 3 m k L)
    (hCount : SprinklingExpectation 4 (1 / 10)) :
    mmDimension (1 / 10) = 3 + 1 ∧
      (∀ d : ℕ, (RecordEscapes d ∧ HasStableBoundOrbit d m k L) → d = 3) :=
  ⟨mmDimension_tenth_gives_three_plus_one hCount,
    orbit_route_spatial_dim_three hm hk hL hOrbit⟩

/--
**Disagreement witness.** With the orbit route at spatial `3`, fraction `f ≠ 1/10` cannot
satisfy the published `d = 4` sprinkling identification.
-/
theorem counting_orbit_disagreement_witness {m k L f : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hL : 0 < L)
    (hOrbit : RecordEscapes 3 ∧ HasStableBoundOrbit 3 m k L)
    (hf : f ≠ 1 / 10) :
    ¬ SprinklingExpectation 4 f := by
  intro hSpr
  have : f = 1 / 10 := by simpa [myrheimMeyerFunction_four] using hSpr.expected_eq_closed_form
  exact hf this

end

end Unification.Rivals.MyrheimMeyer

#print axioms Unification.Rivals.MyrheimMeyer.OrderingFraction.orderingFraction_chain
#print axioms Unification.Rivals.MyrheimMeyer.myrheimMeyerFunction_four
#print axioms Unification.Rivals.MyrheimMeyer.counting_orbit_agree_on_three_plus_one
#print axioms Unification.Rivals.MyrheimMeyer.counting_orbit_disagreement_witness