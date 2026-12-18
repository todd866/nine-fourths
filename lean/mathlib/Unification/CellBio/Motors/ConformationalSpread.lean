/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Unification.GibbsClausius
import Unification.Spine.RingContagion

/-!
# CW/CCW Switching as Conformational Spread on the C-Ring

**Tier A** — standard statistical mechanics and biophysics (1D periodic Ising / conformational
spread model of the bacterial flagellar switch complex), upstreamable, no programme ontology.

The C-ring (FliM/FliG/FliN complex, `N ≈ 34` FliM protomers in *E. coli*) switches between
counter-clockwise (CCW) and clockwise (CW) rotation in response to CheY-P binding with an
effective Hill coefficient near 10 (Cluzel, Surette & Leibler 2000, *Science* 287:1652–1655).
Duke, Le Novère & Bray (2001, *J. Mol. Biol.* 308:541–553) and Bai et al. (2010, *Science*
327:685–689) model this ring as `N` two-state protomers on `ZMod N` with nearest-neighbour
coupling `J` (in units of `k_B T`) and effective CheY-P field `h`:

  β H(σ) = -J ∑_{i : ZMod N} s(σ_i) s(σ_{i+1}) - h ∑_{i : ZMod N} s(σ_i),    s(true) = +1, s(false) = -1.

We reuse `Unification.WriteFluctuation.gibbs` for the exact `2^N`-state equilibrium Boltzmann
distribution and `ZMod N` ring geometry shared with `Unification.Spine.RingContagion`.

## Main results (`PROVED` in the exact `ZMod N` Ising ring model)

1. **Topological domain-wall bound on a ring (`domainWalls_ge_two_of_mixed`,
   `ringEnergy_zero_field`):**
   Every non-constant ring configuration `σ : ZMod N → Bool` (`N ≥ 2`) has at least two
   domain walls (`2 ≤ domainWalls σ`), raising its coupling energy by at least `4 J` above
   the coherent states `allCW` and `allCCW`.
2. **Coherent switching above a coupling threshold (`coherentProb_gt_of_coupling_gt`,
   `coherentProb_gt_half_above_threshold`):**
   At the CheY-P switching midpoint (`h = 0`), the exact Boltzmann probability of the two
   coherent states `{allCW, allCCW}` satisfies
     `P(coherent) ≥ 1 / (1 + (2^(N - 1) - 1) · exp(-4 J))`.
   Hence for every target coherence `1 - ε` (`0 < ε < 1`), above the explicit threshold
     `J_crit(N, ε) = ((N - 1) · log 2 + log ((1 - ε) / ε)) / 4`,
   the coherent states strictly dominate (`P(coherent) > 1 - ε`; at `ε = 1/2`, `P(coherent) > 1/2`
   whenever `J > (N - 1) · log 2 / 4`).
3. **Exact fluctuation-dissipation Hill slope (`hasDerivAt_meanCWFraction_zero`,
   `boltzmannHill_bounds`):**
   At `h = 0`, the exact equilibrium effective Hill coefficient
   `n_H(N, J) := 2 · (d/dh) ⟨f_CW⟩|_{h=0}` equals the normalized magnetization variance
   `⟨M²⟩_{h=0} / N`, and obeys the exact finite-`N` lower bound
   `N · P(coherent) ≤ n_H(N, J) ≤ N`.
4. **Closed-form Ising ring Hill coefficient (`isingRingHill N J`) rising with `N` and `J`
   (`isingRingHill_strictMono_N`, `isingRingHill_strictMono_J`, `isingRingHill_bounds`):**
   For the exact 1D periodic Ising susceptibility
   `χ_N(J) = ((1 + tanh J) / (1 - tanh J)) · ((1 - (tanh J)^N) / (1 + (tanh J)^N))`,
   we prove `χ_N(0) = 1`, `1 < χ_N(J) < N` for `N ≥ 2, J > 0`, and strict monotonicity
   separately in ring size `N ≥ 2` and in coupling `J > 0` (the identification
   `isingRingHill N J = boltzmannHill N J` is cross-checked numerically in `rust/motor-check`
   for `N ∈ {2, 4, 6, 8, 10}` and `J ∈ {0, 0.4, 1, 1.5}`, not proved in Lean).
5. **CheY-P binding field (`cheYField`, `cheYField_strictMono`):**
   For distinct CW/CCW dissociation constants `0 < K_CW < K_CCW`, the effective biasing field
   `h(c) = (1/2) log((1 + c / K_CW) / (1 + c / K_CCW)) - h₀` is strictly increasing in CheY-P
   concentration `c ≥ 0`.
-/

namespace Unification.CellBio.Motors.ConformationalSpread

open Finset Unification.Landauer Unification.WriteFluctuation Unification.GibbsClausius
open scoped BigOperators

noncomputable section

/-- Spin value of a binary protomer conformation: `true` (CW) ↦ `+1`, `false` (CCW) ↦ `-1`. -/
def spin (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem spin_true : spin true = 1 := rfl
@[simp] theorem spin_false : spin false = -1 := rfl

theorem spin_sq (b : Bool) : spin b ^ 2 = 1 := by cases b <;> norm_num [spin]

theorem spin_mul_self (b : Bool) : spin b * spin b = 1 := by cases b <;> norm_num [spin]

theorem spin_mul_eq_ite (a b : Bool) : spin a * spin b = if a = b then 1 else -1 := by
  cases a <;> cases b <;> norm_num [spin]

/-- Coherent all-CW state on the `N`-protomer C-ring. -/
def allCW (N : ℕ) : ZMod N → Bool := fun _ => true

/-- Coherent all-CCW state on the `N`-protomer C-ring. -/
def allCCW (N : ℕ) : ZMod N → Bool := fun _ => false

/-- A configuration is coherent if all protomers share the same state (`allCW` or `allCCW`). -/
def IsCoherent {N : ℕ} (σ : ZMod N → Bool) : Prop :=
  σ = allCW N ∨ σ = allCCW N

/-- Number of nearest-neighbour domain walls (`σ_i ≠ σ_{i+1}`) around the `ZMod N` ring. -/
def domainWalls {N : ℕ} [NeZero N] (σ : ZMod N → Bool) : ℕ :=
  (Finset.univ.filter fun i : ZMod N => σ i ≠ σ (i + 1)).card

/-- Total ring magnetization `M(σ) = ∑_i s(σ_i)`. -/
def ringMag {N : ℕ} [NeZero N] (σ : ZMod N → Bool) : ℝ :=
  ∑ i : ZMod N, spin (σ i)

/-- CW protomer fraction `f_CW(σ) = (1 / N) ∑_i 1_{σ_i = true} = (1 + M(σ)/N) / 2`. -/
def cwFraction {N : ℕ} [NeZero N] (σ : ZMod N → Bool) : ℝ :=
  (1 + ringMag σ / (N : ℝ)) / 2

/-- Dimensionless Ising ring Hamiltonian (energy in units of `k_B T`):
`H(J, h)(σ) = -J ∑_i s(σ_i) s(σ_{i+1}) - h ∑_i s(σ_i)`. -/
def ringEnergy {N : ℕ} [NeZero N] (J h : ℝ) (σ : ZMod N → Bool) : ℝ :=
  -J * (∑ i : ZMod N, spin (σ i) * spin (σ (i + 1))) - h * ringMag σ

/-- Unit thermal bath (`k_B = 1, T = 1`, so `k_B T = 1`) for working in reduced `k_B T` units. -/
def unitBath : ThermalBath where
  k := 1
  T := 1
  hk := one_pos
  hT := one_pos

@[simp] theorem unitBath_kT : unitBath.kT = 1 := by simp [unitBath, ThermalBath.kT]

/-- Exact `2^N`-state equilibrium Boltzmann distribution of the C-ring at coupling `J` and
effective CheY-P field `h`, reusing `Unification.WriteFluctuation.gibbs`. -/
def ringGibbs {N : ℕ} [NeZero N] (J h : ℝ) : ProbDist (ZMod N → Bool) :=
  gibbs unitBath (ringEnergy J h)

/-! ### Section 1: Domain-Wall Parity and Energy Decomposition -/

theorem domainWalls_allCW {N : ℕ} [NeZero N] : domainWalls (allCW N) = 0 := by
  simp [domainWalls, allCW]

theorem domainWalls_allCCW {N : ℕ} [NeZero N] : domainWalls (allCCW N) = 0 := by
  simp [domainWalls, allCCW]

theorem ringMag_allCW {N : ℕ} [NeZero N] : ringMag (allCW N) = (N : ℝ) := by
  simp [ringMag, allCW, ZMod.card]

theorem ringMag_allCCW {N : ℕ} [NeZero N] : ringMag (allCCW N) = -(N : ℝ) := by
  simp [ringMag, allCCW, ZMod.card]

/-- Helper: walking along `k` steps from `a` to `a + k` with `σ a ≠ σ (a + k)` hits a boundary
step `j < k` with `σ (a + j) ≠ σ (a + j + 1)`. -/
private lemma exists_boundary_on_arc {N : ℕ} (σ : ZMod N → Bool) (a : ZMod N) :
    ∀ k : ℕ, σ a ≠ σ (a + (k : ZMod N)) →
      ∃ j : ℕ, j < k ∧ σ (a + (j : ZMod N)) ≠ σ (a + (j : ZMod N) + 1)
  | 0, h => absurd (by simp) h
  | k + 1, h => by
      by_cases hstep : σ (a + (k : ZMod N)) = σ (a + ((k + 1 : ℕ) : ZMod N))
      · have hprev : σ a ≠ σ (a + (k : ZMod N)) := by rwa [hstep]
        obtain ⟨j, hj, hne⟩ := exists_boundary_on_arc σ a k hprev
        exact ⟨j, Nat.lt_succ_of_lt hj, hne⟩
      · refine ⟨k, Nat.lt_succ_self k, ?_⟩
        simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hstep

/-- **Topological ring lemma:** every non-coherent (mixed) configuration on a ring `ZMod N`
has at least two domain walls (`2 ≤ domainWalls σ`). -/
theorem domainWalls_ge_two_of_mixed {N : ℕ} [NeZero N] {σ : ZMod N → Bool}
    (hmix : ¬ IsCoherent σ) : 2 ≤ domainWalls σ := by
  have h1 : ∃ a : ZMod N, σ a ≠ true := by
    by_contra h
    push Not at h
    exact hmix (Or.inl (funext h))
  have h2 : ∃ b : ZMod N, σ b ≠ false := by
    by_contra h
    push Not at h
    exact hmix (Or.inr (funext h))
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  have hab : σ a ≠ σ b := by
    cases hsa : σ a <;> cases hsb : σ b <;> simp_all
  let d1 : ℕ := (b - a).val
  let d2 : ℕ := (a - b).val
  have hba : a + (d1 : ZMod N) = b := by
    dsimp [d1]
    rw [ZMod.natCast_zmod_val, add_sub_cancel]
  have hab' : b + (d2 : ZMod N) = a := by
    dsimp [d2]
    rw [ZMod.natCast_zmod_val, add_sub_cancel]
  obtain ⟨j1, hj1, hne1⟩ := exists_boundary_on_arc σ a d1 (by rwa [hba])
  obtain ⟨j2, hj2, hne2⟩ := exists_boundary_on_arc σ b d2 (by rwa [hab', ne_comm])
  let x1 : ZMod N := a + (j1 : ZMod N)
  let x2 : ZMod N := b + (j2 : ZMod N)
  have hne_pos : x1 ≠ x2 := by
    intro heq
    have hdiff : (j1 : ZMod N) = (b - a) + (j2 : ZMod N) := by
      dsimp [x1, x2] at heq
      linear_combination heq
    have hsum_val : d1 + d2 = N := by
      have hne_ab : b - a ≠ 0 := by
        intro h0
        have : b = a := sub_eq_zero.mp h0
        exact hab (this ▸ rfl)
      have hne_ba : a - b ≠ 0 := by
        intro h0
        have : a = b := sub_eq_zero.mp h0
        exact hab (this ▸ rfl)
      have hd1_pos : 0 < d1 := Nat.pos_of_ne_zero (fun h0 => hne_ab ((ZMod.val_eq_zero _).mp h0))
      have hd2_pos : 0 < d2 := Nat.pos_of_ne_zero (fun h0 => hne_ba ((ZMod.val_eq_zero _).mp h0))
      have hd1_lt : d1 < N := ZMod.val_lt _
      have hd2_lt : d2 < N := ZMod.val_lt _
      have hcast0 : ((d1 + d2 : ℕ) : ZMod N) = 0 := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        ring
      have hmod : (d1 + d2) % N = 0 := by
        rw [← ZMod.val_natCast (n := N), hcast0, ZMod.val_zero]
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
      have hk1 : k = 1 := by nlinarith
      rw [hk, hk1, mul_one]
    have hj1_lt : j1 < d1 := hj1
    have hj2_lt : j2 < d2 := hj2
    have h1_lt : d1 + j2 < N := by omega
    have hcast : ((j1 : ℕ) : ZMod N) = (((d1 + j2 : ℕ) : ZMod N)) := by
      rw [Nat.cast_add, show (d1 : ZMod N) = b - a from ZMod.natCast_zmod_val _]
      exact hdiff
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt h1_lt] at hval
    omega
  have hx1 : x1 ∈ Finset.univ.filter (fun i : ZMod N => σ i ≠ σ (i + 1)) := by
    simp [x1, hne1]
  have hx2 : x2 ∈ Finset.univ.filter (fun i : ZMod N => σ i ≠ σ (i + 1)) := by
    simp [x2, hne2]
  have hsub : ({x1, x2} : Finset (ZMod N)) ⊆
      Finset.univ.filter (fun i : ZMod N => σ i ≠ σ (i + 1)) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hne_pos] at hcard
  exact hcard

/-- Exact nearest-neighbour spin sum in terms of domain walls:
`∑_i s(σ_i) s(σ_{i+1}) = N - 2 · domainWalls(σ)`. -/
theorem sum_neighbor_spins_eq {N : ℕ} [NeZero N] (σ : ZMod N → Bool) :
    (∑ i : ZMod N, spin (σ i) * spin (σ (i + 1))) = (N : ℝ) - 2 * (domainWalls σ : ℝ) := by
  have hterm (i : ZMod N) :
      spin (σ i) * spin (σ (i + 1)) = 1 - if σ i ≠ σ (i + 1) then (2 : ℝ) else 0 := by
    rw [spin_mul_eq_ite]
    by_cases h : σ i = σ (i + 1)
    · simp [h]
    · simp [h]; norm_num
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, mul_one, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul]
  unfold domainWalls
  ring

/-- Exact zero-field ring energy in terms of domain walls:
`H(J, 0)(σ) = -J · N + 2 J · domainWalls(σ)`. -/
theorem ringEnergy_zero_field {N : ℕ} [NeZero N] (J : ℝ) (σ : ZMod N → Bool) :
    ringEnergy J 0 σ = -J * (N : ℝ) + 2 * J * (domainWalls σ : ℝ) := by
  unfold ringEnergy
  rw [sum_neighbor_spins_eq]
  ring

/-- Coherent states have exact zero-field Boltzmann weight `exp(J · N)`. -/
theorem boltzmann_coherent_zero {N : ℕ} [NeZero N] (J : ℝ) {σ : ZMod N → Bool}
    (hcoh : IsCoherent σ) :
    boltzmann unitBath (ringEnergy J 0) σ = Real.exp (J * (N : ℝ)) := by
  unfold boltzmann
  rw [unitBath_kT, div_one, ringEnergy_zero_field]
  rcases hcoh with rfl | rfl
  · simp [domainWalls_allCW]
  · simp [domainWalls_allCCW]

/-- Every mixed state has zero-field Boltzmann weight at most `exp(J · N) · exp(-4 J)` for `J ≥ 0`. -/
theorem boltzmann_mixed_le {N : ℕ} [NeZero N] {J : ℝ} (hJ : 0 ≤ J) {σ : ZMod N → Bool}
    (hmix : ¬ IsCoherent σ) :
    boltzmann unitBath (ringEnergy J 0) σ ≤ Real.exp (J * (N : ℝ)) * Real.exp (-4 * J) := by
  unfold boltzmann
  rw [unitBath_kT, div_one, ringEnergy_zero_field, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hd : (2 : ℝ) ≤ (domainWalls σ : ℝ) := by
    exact_mod_cast domainWalls_ge_two_of_mixed hmix
  nlinarith

/-! ### Section 2: Coherent Switching Above a Coupling Threshold -/

/-- Exact total equilibrium probability of the two coherent states `{allCW, allCCW}`. -/
def coherentProb {N : ℕ} [NeZero N] (J h : ℝ) : ℝ :=
  (ringGibbs J h).prob (allCW N) + (ringGibbs J h).prob (allCCW N)

/-- `allCW N ≠ allCCW N` whenever `N ≠ 0`. -/
theorem allCW_ne_allCCW {N : ℕ} [NeZero N] : allCW N ≠ allCCW N := by
  intro h
  have := congrFun h (0 : ZMod N)
  simp [allCW, allCCW] at this

/-- **Finite-`N` coherent-switching lower bound at the switching midpoint (`h = 0`):**
for `J ≥ 0`,
`P(coherent) ≥ 1 / (1 + (2^(N - 1) - 1) · exp(-4 J))`. -/
theorem coherentProb_ge {N : ℕ} [NeZero N] {J : ℝ} (hJ : 0 ≤ J) :
    1 / (1 + ((2 : ℝ) ^ (N - 1) - 1) * Real.exp (-4 * J)) ≤ coherentProb (N := N) J 0 := by
  classical
  let coh : Finset (ZMod N → Bool) := {allCW N, allCCW N}
  let mix : Finset (ZMod N → Bool) := Finset.univ \ coh
  have hcoh_card : coh.card = 2 := Finset.card_pair (allCW_ne_allCCW (N := N))
  have hmix_card : (mix.card : ℝ) = (2 : ℝ) ^ N - 2 := by
    have hsub : coh ⊆ Finset.univ := Finset.subset_univ _
    have hc : mix.card = Fintype.card (ZMod N → Bool) - coh.card := by
      simp [mix, Finset.card_sdiff, hsub]
    have hcard_fn : Fintype.card (ZMod N → Bool) = 2 ^ N := by
      simp [Fintype.card_pi, ZMod.card]
    have h2le : 2 ≤ 2 ^ N := by
      have hNpos : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hNpos
    rw [hc, hcard_fn, hcoh_card, Nat.cast_sub h2le]
    push_cast
    rfl
  set w0 := Real.exp (J * (N : ℝ)) with hw0_def
  have hw0_pos : 0 < w0 := Real.exp_pos _
  have hZ_split :
      partition unitBath (ringEnergy (N := N) J 0) =
        (∑ σ ∈ coh, boltzmann unitBath (ringEnergy (N := N) J 0) σ) +
          (∑ σ ∈ mix, boltzmann unitBath (ringEnergy (N := N) J 0) σ) := by
    unfold partition
    rw [← Finset.sum_sdiff (Finset.subset_univ coh), add_comm]
  have hcoh_sum :
      ∑ σ ∈ coh, boltzmann unitBath (ringEnergy J 0) σ = 2 * w0 := by
    rw [Finset.sum_pair (allCW_ne_allCCW (N := N)),
      boltzmann_coherent_zero J (Or.inl rfl),
      boltzmann_coherent_zero J (Or.inr rfl)]
    ring
  have hmix_sum :
      ∑ σ ∈ mix, boltzmann unitBath (ringEnergy J 0) σ ≤
        (2 * w0) * (((2 : ℝ) ^ (N - 1) - 1) * Real.exp (-4 * J)) := by
    have hle :
        ∑ σ ∈ mix, boltzmann unitBath (ringEnergy J 0) σ ≤
          ∑ _σ ∈ mix, (w0 * Real.exp (-4 * J)) := by
      refine Finset.sum_le_sum fun σ hσ => ?_
      have hnot : ¬ IsCoherent σ := by
        intro hc
        have hmem : σ ∈ coh := by
          rcases hc with rfl | rfl <;> simp [coh]
        exact (Finset.mem_sdiff.mp hσ).2 hmem
      exact boltzmann_mixed_le hJ hnot
    rw [Finset.sum_const, nsmul_eq_mul, hmix_card] at hle
    have hpow : (2 : ℝ) ^ N = 2 * (2 : ℝ) ^ (N - 1) := by
      have hNpos : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
      conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ]
      ring
    rw [hpow] at hle
    linarith
  have hZ_le :
      partition unitBath (ringEnergy (N := N) J 0) ≤
        (2 * w0) * (1 + ((2 : ℝ) ^ (N - 1) - 1) * Real.exp (-4 * J)) := by
    linarith [hZ_split, hcoh_sum, hmix_sum]
  have hZ_pos : 0 < partition unitBath (ringEnergy (N := N) J 0) := partition_pos _ _
  have hden_pos : 0 < 1 + ((2 : ℝ) ^ (N - 1) - 1) * Real.exp (-4 * J) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (N - 1) := one_le_pow₀ (by norm_num)
    have : 0 ≤ ((2 : ℝ) ^ (N - 1) - 1) * Real.exp (-4 * J) :=
      mul_nonneg (sub_nonneg.mpr h1) (Real.exp_nonneg _)
    linarith
  have hP_eq :
      coherentProb (N := N) J 0 = (2 * w0) / partition unitBath (ringEnergy (N := N) J 0) := by
    unfold coherentProb ringGibbs gibbs
    dsimp only
    rw [← add_div, boltzmann_coherent_zero J (Or.inl rfl),
      boltzmann_coherent_zero J (Or.inr rfl)]
    ring
  rw [hP_eq, div_le_div_iff₀ hden_pos hZ_pos, one_mul]
  exact hZ_le

/-- Explicit coupling threshold `J_crit(N, ε) = ((N - 1) · log 2 + log ((1 - ε) / ε)) / 4`
guaranteeing coherent probability strictly above `1 - ε`. -/
def couplingThreshold (N : ℕ) (ε : ℝ) : ℝ :=
  (((N - 1 : ℕ) : ℝ) * Real.log 2 + Real.log ((1 - ε) / ε)) / 4

/-- **Coherent switching dominance theorem (`PROVED`):**
for every ring size `N ≥ 2` and target failure rate `0 < ε < 1`, whenever `J > J_crit(N, ε)`
(with `J ≥ 0`), the coherent all-CW and all-CCW states carry strictly more than `1 - ε` of the
total equilibrium Boltzmann probability. -/
theorem coherentProb_gt_of_coupling_gt {N : ℕ} [NeZero N] {ε J : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hJ0 : 0 ≤ J) (hJ : couplingThreshold N ε < J) :
    1 - ε < coherentProb (N := N) J 0 := by
  have hge := coherentProb_ge (N := N) hJ0
  have hlt_exp : ((2 : ℝ) ^ (N - 1) - 1) * Real.exp (-4 * J) < ε / (1 - ε) := by
    have hlog_lt : (((N - 1 : ℕ) : ℝ) * Real.log 2 + Real.log ((1 - ε) / ε)) < 4 * J := by
      unfold couplingThreshold at hJ
      linarith
    have h1e : 0 < 1 - ε := sub_pos.mpr hε1
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (N - 1) := by positivity
    have hprod_lt : (2 : ℝ) ^ (N - 1) * ((1 - ε) / ε) < Real.exp (4 * J) := by
      have hlog : Real.log ((2 : ℝ) ^ (N - 1) * ((1 - ε) / ε)) =
          (((N - 1 : ℕ) : ℝ) * Real.log 2 + Real.log ((1 - ε) / ε)) := by
        rw [Real.log_mul hpow_pos.ne' (div_pos h1e hε0).ne', Real.log_pow]
      rw [← hlog] at hlog_lt
      calc
        (2 : ℝ) ^ (N - 1) * ((1 - ε) / ε)
            = Real.exp (Real.log ((2 : ℝ) ^ (N - 1) * ((1 - ε) / ε))) :=
              (Real.exp_log (mul_pos hpow_pos (div_pos h1e hε0))).symm
        _ < Real.exp (4 * J) := Real.exp_lt_exp.mpr hlog_lt
    have hstrict : ((2 : ℝ) ^ (N - 1) - 1) * ((1 - ε) / ε) < Real.exp (4 * J) := by
      have : ((2 : ℝ) ^ (N - 1) - 1) * ((1 - ε) / ε) < (2 : ℝ) ^ (N - 1) * ((1 - ε) / ε) := by
        nlinarith [div_pos h1e hε0]
      exact this.trans hprod_lt
    have hexp_inv : Real.exp (-4 * J) = (Real.exp (4 * J))⁻¹ := by
      rw [show (-4 * J : ℝ) = -(4 * J) by ring, Real.exp_neg]
    rw [hexp_inv, ← div_eq_mul_inv, div_lt_div_iff₀ (Real.exp_pos _) h1e]
    have hmul := mul_lt_mul_of_pos_right hstrict hε0
    have hsimp : ((2 : ℝ) ^ (N - 1) - 1) * ((1 - ε) / ε) * ε =
        ((2 : ℝ) ^ (N - 1) - 1) * (1 - ε) := by
      field_simp [hε0.ne']
    rw [hsimp] at hmul
    linarith
  have hden_pos : 0 < 1 + ((2 : ℝ) ^ (N - 1) - 1) * Real.exp (-4 * J) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (N - 1) := one_le_pow₀ (by norm_num)
    have : 0 ≤ ((2 : ℝ) ^ (N - 1) - 1) * Real.exp (-4 * J) :=
      mul_nonneg (sub_nonneg.mpr h1) (Real.exp_nonneg _)
    linarith
  have h1e : 0 < 1 - ε := sub_pos.mpr hε1
  have hstep : 1 - ε < 1 / (1 + ((2 : ℝ) ^ (N - 1) - 1) * Real.exp (-4 * J)) := by
    rw [lt_div_iff₀ hden_pos]
    have hmul : ((2 : ℝ) ^ (N - 1) - 1) * Real.exp (-4 * J) * (1 - ε) < ε := by
      exact (lt_div_iff₀ h1e).mp hlt_exp
    linarith
  exact hstep.trans_le hge

/-- Corollary (`ε = 1/2`): coherent states hold strictly more than half the probability
whenever `J > (N - 1) · log 2 / 4`. -/
theorem coherentProb_gt_half_above_threshold {N : ℕ} [NeZero N] {J : ℝ}
    (hJ : (((N - 1 : ℕ) : ℝ) * Real.log 2) / 4 < J) :
    (1 / 2 : ℝ) < coherentProb (N := N) J 0 := by
  have hJ0 : 0 ≤ J := by
    have hnn : 0 ≤ (((N - 1 : ℕ) : ℝ) * Real.log 2) / 4 := by
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      positivity
    linarith
  have hthr : couplingThreshold N (1 / 2) = (((N - 1 : ℕ) : ℝ) * Real.log 2) / 4 := by
    unfold couplingThreshold
    have h1 : (1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ) = 1 := by norm_num
    rw [h1, Real.log_one, add_zero]
  have h := coherentProb_gt_of_coupling_gt (N := N) (ε := 1 / 2) (by norm_num) (by norm_num) hJ0
    (by rwa [hthr])
  linarith

/-! ### Section 3: Exact Boltzmann Midpoint Susceptibility / Hill Slope -/

/-- Equilibrium mean CW fraction `⟨f_CW⟩(J, h)` in the exact `2^N`-state C-ring Boltzmann law. -/
def meanCWFraction {N : ℕ} [NeZero N] (J h : ℝ) : ℝ :=
  ∑ σ : ZMod N → Bool, (ringGibbs J h).prob σ * cwFraction σ

/-- Exact equilibrium effective Hill coefficient at the switching midpoint (`h = 0`):
`n_H(N, J) = (1 / N) · ⟨M²⟩_{h=0}`. -/
def boltzmannHill {N : ℕ} [NeZero N] (J : ℝ) : ℝ :=
  (∑ σ : ZMod N → Bool, (ringGibbs J 0).prob σ * (ringMag σ) ^ 2) / (N : ℝ)

/-- By spin-flip symmetry (`σ ↦ !σ`), the zero-field mean magnetization vanishes: `⟨M⟩_{h=0} = 0`. -/
theorem meanMag_zero {N : ℕ} [NeZero N] (J : ℝ) :
    ∑ σ : ZMod N → Bool, (ringGibbs J 0).prob σ * ringMag σ = 0 := by
  let flip : (ZMod N → Bool) ≃ (ZMod N → Bool) :=
    { toFun := fun σ i => !(σ i)
      invFun := fun σ i => !(σ i)
      left_inv := fun σ => funext fun i => Bool.not_not (σ i)
      right_inv := fun σ => funext fun i => Bool.not_not (σ i) }
  have hspin_not (b : Bool) : spin (!b) = -spin b := by cases b <;> rfl
  have hmag_flip (σ : ZMod N → Bool) : ringMag (flip σ) = -ringMag σ := by
    unfold ringMag
    simp only [flip, Equiv.coe_fn_mk, hspin_not, Finset.sum_neg_distrib]
  have henergy_flip (σ : ZMod N → Bool) : ringEnergy J 0 (flip σ) = ringEnergy J 0 σ := by
    unfold ringEnergy
    simp only [flip, Equiv.coe_fn_mk, hspin_not, neg_mul_neg, zero_mul, sub_zero]
  have hprob_flip (σ : ZMod N → Bool) : (ringGibbs J 0).prob (flip σ) = (ringGibbs J 0).prob σ := by
    unfold ringGibbs gibbs boltzmann
    dsimp only
    rw [henergy_flip]
  have hsum :
      (∑ σ : ZMod N → Bool, (ringGibbs J 0).prob σ * ringMag σ) =
        -(∑ σ : ZMod N → Bool, (ringGibbs J 0).prob σ * ringMag σ) := by
    conv_lhs => rw [← Equiv.sum_comp flip]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hprob_flip, hmag_flip]
    ring
  linarith

/-- **Fluctuation–dissipation theorem for the C-ring switch:**
the derivative of the exact Boltzmann CW fraction at `h = 0` is `boltzmannHill J / 2`, so the
effective Hill slope `2 · (d/dh) ⟨f_CW⟩|_{h=0}` equals `boltzmannHill J = ⟨M²⟩_{h=0} / N`. -/
theorem hasDerivAt_meanCWFraction_zero {N : ℕ} [NeZero N] (J : ℝ) :
    HasDerivAt (fun h => meanCWFraction (N := N) J h) (boltzmannHill (N := N) J / 2) 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hZpos : 0 < partition unitBath (ringEnergy (N := N) J 0) := partition_pos _ _
  have hboltz (σ : ZMod N → Bool) :
      HasDerivAt (fun h => boltzmann unitBath (ringEnergy J h) σ)
        (boltzmann unitBath (ringEnergy J 0) σ * ringMag σ) 0 := by
    have hfun : (fun h => boltzmann unitBath (ringEnergy J h) σ) =
        (fun h => Real.exp (-(ringEnergy J 0 σ) + h * ringMag σ)) := by
      funext h
      unfold boltzmann ringEnergy
      rw [unitBath_kT, div_one]
      congr 1
      ring
    rw [hfun]
    have hlin : HasDerivAt (fun h => -(ringEnergy J 0 σ) + h * ringMag σ) (ringMag σ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ringMag σ)).const_add (-(ringEnergy J 0 σ))
    have hexp := hlin.exp
    refine hexp.congr_deriv ?_
    unfold boltzmann
    rw [unitBath_kT, div_one]
    simp
  have hZderiv :
      HasDerivAt (fun h => partition unitBath (ringEnergy (N := N) J h))
        (∑ σ : ZMod N → Bool, boltzmann unitBath (ringEnergy (N := N) J 0) σ * ringMag σ) 0 := by
    unfold partition
    exact HasDerivAt.fun_sum fun σ _ => hboltz σ
  have hZderiv_zero :
      (∑ σ : ZMod N → Bool, boltzmann unitBath (ringEnergy J 0) σ * ringMag σ) = 0 := by
    have hm := meanMag_zero (N := N) J
    unfold ringGibbs gibbs at hm
    dsimp only at hm
    have hrew :
        (∑ σ : ZMod N → Bool,
            boltzmann unitBath (ringEnergy (N := N) J 0) σ /
              partition unitBath (ringEnergy (N := N) J 0) * ringMag σ) =
          (∑ σ : ZMod N → Bool, boltzmann unitBath (ringEnergy (N := N) J 0) σ * ringMag σ) /
            partition unitBath (ringEnergy (N := N) J 0) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun σ _ => by ring
    rw [hrew, div_eq_zero_iff] at hm
    exact hm.resolve_right hZpos.ne'
  rw [hZderiv_zero] at hZderiv
  have hnum_deriv :
      HasDerivAt
        (fun h => ∑ σ : ZMod N → Bool, boltzmann unitBath (ringEnergy (N := N) J h) σ * ringMag σ)
        (∑ σ : ZMod N → Bool, boltzmann unitBath (ringEnergy (N := N) J 0) σ * (ringMag σ) ^ 2) 0 := by
    have hterm (σ : ZMod N → Bool) :
        HasDerivAt (fun h => boltzmann unitBath (ringEnergy (N := N) J h) σ * ringMag σ)
          (boltzmann unitBath (ringEnergy (N := N) J 0) σ * (ringMag σ) ^ 2) 0 := by
      simpa [sq, mul_assoc] using (hboltz σ).mul_const (ringMag σ)
    exact HasDerivAt.fun_sum fun σ _ => hterm σ
  have hmeanM_eq :
      (fun h => meanCWFraction (N := N) J h) =
        (fun h =>
          (1 + ((∑ σ : ZMod N → Bool, boltzmann unitBath (ringEnergy (N := N) J h) σ * ringMag σ) /
            partition unitBath (ringEnergy (N := N) J h)) / (N : ℝ)) / 2) := by
    funext h
    unfold meanCWFraction cwFraction
    have hsum1 : ∑ σ : ZMod N → Bool, (ringGibbs J h).prob σ = 1 := (ringGibbs J h).sum_eq_one
    have hsplit :
        (∑ σ : ZMod N → Bool, (ringGibbs J h).prob σ * ((1 + ringMag σ / (N : ℝ)) / 2)) =
          ((∑ σ : ZMod N → Bool, (ringGibbs J h).prob σ) +
            (∑ σ : ZMod N → Bool, (ringGibbs J h).prob σ * ringMag σ) / (N : ℝ)) / 2 := by
      rw [Finset.sum_div, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun σ _ => by ring
    rw [hsplit, hsum1]
    congr 2
    congr 1
    unfold ringGibbs gibbs
    dsimp only
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => by ring
  rw [hmeanM_eq]
  have hquot := hnum_deriv.div hZderiv hZpos.ne'
  have hdivN := hquot.div_const (N : ℝ)
  have hadd1 := hdivN.const_add (1 : ℝ)
  have hdiv2 := hadd1.div_const (2 : ℝ)
  refine hdiv2.congr_deriv ?_
  unfold boltzmannHill ringGibbs gibbs
  dsimp only
  have hsum_div :
      (∑ σ : ZMod N → Bool,
          boltzmann unitBath (ringEnergy (N := N) J 0) σ /
            partition unitBath (ringEnergy (N := N) J 0) *
            (ringMag σ) ^ 2) =
        (∑ σ : ZMod N → Bool, boltzmann unitBath (ringEnergy (N := N) J 0) σ * (ringMag σ) ^ 2) /
          partition unitBath (ringEnergy (N := N) J 0) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => by ring
  rw [hsum_div]
  field_simp [hZpos.ne', hNpos.ne']
  ring

/-- **Exact finite-`N` Boltzmann Hill-coefficient bounds:**
`N · P(coherent) ≤ boltzmannHill N J ≤ N`.
In particular, above the coherent switching threshold `J_crit(N, ε)`,
`(1 - ε) · N < boltzmannHill N J ≤ N`. -/
theorem boltzmannHill_bounds {N : ℕ} [NeZero N] (J : ℝ) :
    (N : ℝ) * coherentProb (N := N) J 0 ≤ boltzmannHill (N := N) J ∧
      boltzmannHill (N := N) J ≤ (N : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  let coh : Finset (ZMod N → Bool) := {allCW N, allCCW N}
  constructor
  · unfold boltzmannHill
    rw [le_div_iff₀ hNpos]
    have hle :
        ∑ σ ∈ coh, (ringGibbs J 0).prob σ * (ringMag σ) ^ 2 ≤
          ∑ σ : ZMod N → Bool, (ringGibbs J 0).prob σ * (ringMag σ) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun σ =>
        mul_nonneg ((ringGibbs J 0).nonneg σ) (sq_nonneg _)
    rw [Finset.sum_pair (allCW_ne_allCCW (N := N)), ringMag_allCW, ringMag_allCCW] at hle
    unfold coherentProb
    nlinarith
  · unfold boltzmannHill
    rw [div_le_iff₀ hNpos]
    have hmag_le (σ : ZMod N → Bool) : (ringMag σ) ^ 2 ≤ (N : ℝ) ^ 2 := by
      have habs : |ringMag σ| ≤ (N : ℝ) := by
        unfold ringMag
        calc
          |∑ i : ZMod N, spin (σ i)| ≤ ∑ i : ZMod N, |spin (σ i)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ _i : ZMod N, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            cases σ i <;> norm_num [spin]
          _ = (N : ℝ) := by simp [ZMod.card]
      nlinarith [sq_abs (ringMag σ), abs_nonneg (ringMag σ)]
    calc
      ∑ σ : ZMod N → Bool, (ringGibbs J 0).prob σ * (ringMag σ) ^ 2
          ≤ ∑ σ : ZMod N → Bool, (ringGibbs J 0).prob σ * (N : ℝ) ^ 2 :=
            Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hmag_le σ) ((ringGibbs J 0).nonneg σ)
      _ = (∑ σ : ZMod N → Bool, (ringGibbs J 0).prob σ) * (N : ℝ) ^ 2 := by rw [Finset.sum_mul]
      _ = (N : ℝ) * (N : ℝ) := by rw [(ringGibbs J 0).sum_eq_one, one_mul, sq]

/-- Corollary: above `J_crit(N, ε)`, the exact Boltzmann Hill coefficient exceeds `(1 - ε) · N`. -/
theorem boltzmannHill_gt_above_threshold {N : ℕ} [NeZero N] {ε J : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hJ0 : 0 ≤ J) (hJ : couplingThreshold N ε < J) :
    (1 - ε) * (N : ℝ) < boltzmannHill (N := N) J := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hcoh := coherentProb_gt_of_coupling_gt (N := N) hε0 hε1 hJ0 hJ
  have hge := (boltzmannHill_bounds (N := N) J).1
  nlinarith

/-! ### Section 4: Closed-Form 1D Periodic Ising Susceptibility / Hill Coefficient -/

/-- Exact 1D periodic Ising susceptibility (effective Hill coefficient) for a ring of `N`
protomers with coupling `J`:
`χ_N(J) = ((1 + tanh J) / (1 - tanh J)) · ((1 - (tanh J)^N) / (1 + (tanh J)^N))`. -/
def isingRingHill (N : ℕ) (J : ℝ) : ℝ :=
  ((1 + Real.tanh J) / (1 - Real.tanh J)) *
    ((1 - (Real.tanh J) ^ N) / (1 + (Real.tanh J) ^ N))

private lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have h : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  linarith

private lemma tanh_pos_of_pos {J : ℝ} (hJ : 0 < J) : 0 < Real.tanh J := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (sinh_pos_of_pos hJ) (Real.cosh_pos J)

private lemma tanh_lt_one (J : ℝ) : Real.tanh J < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos J)]
  rw [Real.sinh_eq, Real.cosh_eq]
  have h : 0 < Real.exp (-J) := Real.exp_pos _
  linarith

private lemma tanh_strictMono : StrictMono Real.tanh := by
  intro x y hxy
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  rw [div_lt_div_iff₀ (Real.cosh_pos x) (Real.cosh_pos y)]
  have hsub : Real.sinh y * Real.cosh x - Real.sinh x * Real.cosh y = Real.sinh (y - x) := by
    rw [Real.sinh_sub]
    ring
  have hpos : 0 < Real.sinh (y - x) := sinh_pos_of_pos (sub_pos.mpr hxy)
  linarith

/-- At zero coupling (`J = 0`, independent protomers), the Hill coefficient is identically `1`
(non-cooperative Michaelis–Menten response). -/
theorem isingRingHill_zero_coupling {N : ℕ} (hN : 1 ≤ N) :
    isingRingHill N 0 = 1 := by
  unfold isingRingHill
  have h0 : (0 : ℝ) ^ N = 0 := zero_pow (by omega)
  simp [h0]

/-- **Monotonicity in ring size `N`:** for every positive coupling `J > 0`, `isingRingHill N J`
is strictly increasing in `N`. -/
theorem isingRingHill_strictMono_N {J : ℝ} (hJ : 0 < J) :
    StrictMono (fun N : ℕ => isingRingHill N J) := by
  apply strictMono_nat_of_lt_succ
  intro N
  unfold isingRingHill
  set t := Real.tanh J
  have ht0 : 0 < t := tanh_pos_of_pos hJ
  have ht1 : t < 1 := tanh_lt_one J
  have hpre : 0 < (1 + t) / (1 - t) := div_pos (by linarith) (by linarith)
  apply mul_lt_mul_of_pos_left _ hpre
  have hd1 : 0 < 1 + t ^ N := by positivity
  have hd2 : 0 < 1 + t ^ (N + 1) := by positivity
  rw [div_lt_div_iff₀ hd1 hd2]
  have hpow_pos : 0 < t ^ N := pow_pos ht0 N
  have hstep : t ^ (N + 1) = t ^ N * t := pow_succ t N
  nlinarith

/-- Helper: algebraic positivity of the logarithmic derivative numerator
`∑_{k=0}^{N-1} t^(2k) - N · t^(N-1) > 0` for `N ≥ 2` and `0 < t < 1`. -/
private lemma geom_sum_sq_gt_mul {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (N : ℝ) * t ^ (N - 1) < ∑ k ∈ Finset.range N, t ^ (2 * k) := by
  have hpair :
      2 * ((∑ k ∈ Finset.range N, t ^ (2 * k)) - (N : ℝ) * t ^ (N - 1)) =
        ∑ k ∈ Finset.range N, (t ^ k - t ^ (N - 1 - k)) ^ 2 := by
    have hrev :
        ∑ k ∈ Finset.range N, t ^ (2 * (N - 1 - k)) = ∑ k ∈ Finset.range N, t ^ (2 * k) := by
      exact Finset.sum_range_reflect (fun k => t ^ (2 * k)) N
    have hexp :
        ∑ k ∈ Finset.range N, (t ^ k - t ^ (N - 1 - k)) ^ 2 =
          (∑ k ∈ Finset.range N, t ^ (2 * k)) +
            (∑ k ∈ Finset.range N, t ^ (2 * (N - 1 - k))) -
            2 * ∑ k ∈ Finset.range N, t ^ (N - 1) := by
      have hterm (k : ℕ) (hk : k ∈ Finset.range N) :
          (t ^ k - t ^ (N - 1 - k)) ^ 2 =
            t ^ (2 * k) + t ^ (2 * (N - 1 - k)) - 2 * t ^ (N - 1) := by
        have hklt : k < N := Finset.mem_range.mp hk
        have hadd : k + (N - 1 - k) = N - 1 := by omega
        calc
          (t ^ k - t ^ (N - 1 - k)) ^ 2
              = (t ^ k) ^ 2 + (t ^ (N - 1 - k)) ^ 2 - 2 * (t ^ k * t ^ (N - 1 - k)) := by ring
          _ = t ^ (2 * k) + t ^ (2 * (N - 1 - k)) - 2 * t ^ (k + (N - 1 - k)) := by
            rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm k 2, mul_comm (N - 1 - k) 2]
          _ = t ^ (2 * k) + t ^ (2 * (N - 1 - k)) - 2 * t ^ (N - 1) := by rw [hadd]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    rw [hexp, hrev, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hsum_pos : 0 < ∑ k ∈ Finset.range N, (t ^ k - t ^ (N - 1 - k)) ^ 2 := by
    have h0mem : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    have h0pos : 0 < (t ^ 0 - t ^ (N - 1 - 0)) ^ 2 := by
      have hlt : t ^ (N - 1) < 1 := pow_lt_one₀ ht0.le ht1 (by omega)
      simp only [pow_zero, Nat.sub_zero]
      exact sq_pos_of_pos (sub_pos.mpr hlt)
    exact lt_of_lt_of_le h0pos
      (Finset.single_le_sum (f := fun k => (t ^ k - t ^ (N - 1 - k)) ^ 2)
        (fun _ _ => sq_nonneg _) h0mem)
  linarith

/-- **Monotonicity in coupling `J`:** for every ring of `N ≥ 2` protomers, `isingRingHill N J`
is strictly increasing in `J ≥ 0`. -/
theorem isingRingHill_strictMono_J {N : ℕ} (hN : 2 ≤ N) :
    StrictMonoOn (isingRingHill N) (Set.Ici 0) := by
  -- Show `g(t) = ((1 + t)/(1 - t)) * ((1 - t^N)/(1 + t^N))` is strictly increasing on `[0, 1)`.
  let g : ℝ → ℝ := fun t => ((1 + t) / (1 - t)) * ((1 - t ^ N) / (1 + t ^ N))
  have hg_mono : StrictMonoOn g (Set.Ico 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico 0 1)
    · -- ContinuousOn
      intro t ht
      have h1t : 1 - t ≠ 0 := by linarith [ht.2]
      have h1tN : 1 + t ^ N ≠ 0 := by
        have : 0 ≤ t ^ N := pow_nonneg ht.1 N
        linarith
      exact (((continuousAt_const.add continuousAt_id).div
        (continuousAt_const.sub continuousAt_id) h1t).mul
        ((continuousAt_const.sub (continuousAt_id.pow N)).div
          (continuousAt_const.add (continuousAt_id.pow N)) h1tN)).continuousWithinAt
    · -- deriv > 0 on interior `(0, 1)`
      intro t ht
      rw [interior_Ico] at ht
      have ht0 : 0 < t := ht.1
      have ht1 : t < 1 := ht.2
      have h1t : 0 < 1 - t := sub_pos.mpr ht1
      have h1pt : 0 < 1 + t := by linarith
      have htN_lt : t ^ N < 1 := pow_lt_one₀ ht0.le ht1 (by omega)
      have h1mtN : 0 < 1 - t ^ N := sub_pos.mpr htN_lt
      have h1ptN : 0 < 1 + t ^ N := by positivity
      have hA : HasDerivAt (fun x => (1 + x) / (1 - x)) (2 / (1 - t) ^ 2) t := by
        have h1 : HasDerivAt (fun x => 1 + x) 1 t := by simpa using (hasDerivAt_id t).const_add 1
        have h2 : HasDerivAt (fun x => 1 - x) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub 1
        refine (h1.div h2 h1t.ne').congr_deriv ?_
        ring
      have hB : HasDerivAt (fun x => (1 - x ^ N) / (1 + x ^ N))
          (-(2 * (N : ℝ) * t ^ (N - 1)) / (1 + t ^ N) ^ 2) t := by
        have hp : HasDerivAt (fun x : ℝ => x ^ N) ((N : ℝ) * t ^ (N - 1)) t :=
          hasDerivAt_pow N t
        have h1 : HasDerivAt (fun x => 1 - x ^ N) (-((N : ℝ) * t ^ (N - 1))) t :=
          hp.const_sub 1
        have h2 : HasDerivAt (fun x => 1 + x ^ N) ((N : ℝ) * t ^ (N - 1)) t :=
          hp.const_add 1
        refine (h1.div h2 h1ptN.ne').congr_deriv ?_
        ring
      have hg_deriv : HasDerivAt g
          (2 / (1 - t) ^ 2 * ((1 - t ^ N) / (1 + t ^ N)) +
            (1 + t) / (1 - t) * (-(2 * (N : ℝ) * t ^ (N - 1)) / (1 + t ^ N) ^ 2)) t :=
        hA.mul hB
      rw [hg_deriv.deriv]
      have hgeom : (1 - t ^ (2 * N)) = (1 - t ^ 2) * ∑ k ∈ Finset.range N, t ^ (2 * k) := by
        have h := geom_sum_mul (t ^ 2) N
        have hpow : (t ^ 2) ^ N = t ^ (2 * N) := by rw [← pow_mul]
        have hsum : ∑ i ∈ Finset.range N, (t ^ 2) ^ i = ∑ i ∈ Finset.range N, t ^ (2 * i) :=
          Finset.sum_congr rfl fun i _ => by rw [← pow_mul]
        rw [hpow, hsum] at h
        linarith
      have hgt := geom_sum_sq_gt_mul hN ht0 ht1
      have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith
      have hnum_pos : 0 < (1 - t ^ (2 * N)) - (N : ℝ) * t ^ (N - 1) * (1 - t ^ 2) := by
        rw [hgeom]
        nlinarith
      have hrew :
          2 / (1 - t) ^ 2 * ((1 - t ^ N) / (1 + t ^ N)) +
              (1 + t) / (1 - t) * (-(2 * (N : ℝ) * t ^ (N - 1)) / (1 + t ^ N) ^ 2) =
            2 * ((1 - t ^ (2 * N)) - (N : ℝ) * t ^ (N - 1) * (1 - t ^ 2)) /
              ((1 - t) ^ 2 * (1 + t ^ N) ^ 2) := by
        have hpow2 : t ^ (2 * N) = (t ^ N) ^ 2 := by rw [mul_comm, pow_mul]
        rw [hpow2]
        field_simp [h1t.ne', h1ptN.ne']
        ring
      rw [hrew]
      exact div_pos (by linarith) (mul_pos (sq_pos_of_pos h1t) (sq_pos_of_pos h1ptN))
  intro J₁ hJ₁ J₂ hJ₂ hlt
  have h1 : Real.tanh J₁ ∈ Set.Ico 0 1 := by
    refine ⟨?_, tanh_lt_one J₁⟩
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hJ₁) with rfl | hpos
    · simp
    · exact (tanh_pos_of_pos hpos).le
  have h2 : Real.tanh J₂ ∈ Set.Ico 0 1 :=
    ⟨(tanh_pos_of_pos (lt_of_le_of_lt (Set.mem_Ici.mp hJ₁) hlt)).le, tanh_lt_one J₂⟩
  exact hg_mono h1 h2 (tanh_strictMono hlt)

/-- Strict bounds `1 < isingRingHill N J < N` for every ring of `N ≥ 2` protomers with `J > 0`. -/
theorem isingRingHill_bounds {N : ℕ} (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) :
    1 < isingRingHill N J ∧ isingRingHill N J < (N : ℝ) := by
  constructor
  · rw [← isingRingHill_zero_coupling (by omega : 1 ≤ N)]
    exact isingRingHill_strictMono_J hN (Set.mem_Ici.mpr le_rfl) hJ.le hJ
  · unfold isingRingHill
    set t := Real.tanh J
    have ht0 : 0 < t := tanh_pos_of_pos hJ
    have ht1 : t < 1 := tanh_lt_one J
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have h1ptN : 0 < 1 + t ^ N := by positivity
    have hgeom : (1 - t ^ N) / (1 - t) = ∑ k ∈ Finset.range N, t ^ k := by
      have h := geom_sum_mul t N
      rw [div_eq_iff h1t.ne']
      linarith
    have hrew : ((1 + t) / (1 - t)) * ((1 - t ^ N) / (1 + t ^ N)) =
        ((1 + t) * ∑ k ∈ Finset.range N, t ^ k) / (1 + t ^ N) := by
      rw [← hgeom]
      field_simp [h1t.ne', h1ptN.ne']
    rw [hrew, div_lt_iff₀ h1ptN]
    have hrev :
        ∑ k ∈ Finset.range N, t ^ (N - k) = t * ∑ k ∈ Finset.range N, t ^ k := by
      have h1 : ∑ k ∈ Finset.range N, t ^ (N - 1 - k + 1) =
          ∑ k ∈ Finset.range N, t ^ (k + 1) :=
        Finset.sum_range_reflect (fun k => t ^ (k + 1)) N
      have h2 : ∑ k ∈ Finset.range N, t ^ (N - k) =
          ∑ k ∈ Finset.range N, t ^ (N - 1 - k + 1) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hklt : k < N := Finset.mem_range.mp hk
        rw [show N - k = N - 1 - k + 1 by omega]
      rw [h2, h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [pow_succ']
    have hdiff :
        (N : ℝ) * (1 + t ^ N) - (1 + t) * ∑ k ∈ Finset.range N, t ^ k =
          ∑ k ∈ Finset.range N, (1 - t ^ k) * (1 - t ^ (N - k)) := by
      have hexp :
          ∑ k ∈ Finset.range N, (1 - t ^ k) * (1 - t ^ (N - k)) =
            ∑ k ∈ Finset.range N, (1 + t ^ N - t ^ k - t ^ (N - k)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hklt : k < N := Finset.mem_range.mp hk
        have hmul : t ^ k * t ^ (N - k) = t ^ N := by
          rw [← pow_add, Nat.add_sub_cancel' hklt.le]
        nlinarith
      rw [hexp, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, hrev]
      ring
    have hsum_pos : 0 < ∑ k ∈ Finset.range N, (1 - t ^ k) * (1 - t ^ (N - k)) := by
      have hnn : ∀ k ∈ Finset.range N, 0 ≤ (1 - t ^ k) * (1 - t ^ (N - k)) := by
        intro k _
        have h1 : t ^ k ≤ 1 := pow_le_one₀ ht0.le ht1.le
        have h2 : t ^ (N - k) ≤ 1 := pow_le_one₀ ht0.le ht1.le
        exact mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
      have h1mem : 1 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
      have h1pos : 0 < (1 - t ^ 1) * (1 - t ^ (N - 1)) := by
        have h2 : t ^ (N - 1) < 1 := pow_lt_one₀ ht0.le ht1 (by omega)
        simp only [pow_one]
        exact mul_pos (sub_pos.mpr ht1) (sub_pos.mpr h2)
      exact lt_of_lt_of_le h1pos (Finset.single_le_sum hnn h1mem)
    linarith

/-! ### Section 5: Effective CheY-P Bias Field -/

/-- Effective dimensionless CheY-P biasing field acting on each FliM protomer:
`h(c) = (1/2) · log((1 + c / K_CW) / (1 + c / K_CCW)) - h₀`,
where `0 < K_CW < K_CCW` (CheY-P binds preferentially to the CW conformation). -/
def cheYField (K_CW K_CCW h₀ c : ℝ) : ℝ :=
  Real.log ((1 + c / K_CW) / (1 + c / K_CCW)) / 2 - h₀

/-- When CheY-P binds more tightly to CW than CCW (`0 < K_CW < K_CCW`), the effective biasing
field is strictly increasing in CheY-P concentration `c ≥ 0`. -/
theorem cheYField_strictMono {K_CW K_CCW h₀ : ℝ} (hCW : 0 < K_CW) (hlt : K_CW < K_CCW) :
    StrictMonoOn (cheYField K_CW K_CCW h₀) (Set.Ici 0) := by
  intro c₁ hc₁ c₂ hc₂ hc
  unfold cheYField
  have hCCW : 0 < K_CCW := lt_trans hCW hlt
  have hd1 : 0 < 1 + c₁ / K_CCW := by positivity [Set.mem_Ici.mp hc₁]
  have hd2 : 0 < 1 + c₂ / K_CCW := by positivity [Set.mem_Ici.mp hc₂]
  have hn1 : 0 < 1 + c₁ / K_CW := by positivity [Set.mem_Ici.mp hc₁]
  have hn2 : 0 < 1 + c₂ / K_CW := by positivity [Set.mem_Ici.mp hc₂]
  have hrat : (1 + c₁ / K_CW) / (1 + c₁ / K_CCW) < (1 + c₂ / K_CW) / (1 + c₂ / K_CCW) := by
    rw [div_lt_div_iff₀ hd1 hd2]
    have hinv : 1 / K_CCW < 1 / K_CW := one_div_lt_one_div_of_lt hCW hlt
    have hdiff : (c₂ - c₁) * (1 / K_CW - 1 / K_CCW) > 0 :=
      mul_pos (sub_pos.mpr hc) (sub_pos.mpr hinv)
    have hrew :
        (1 + c₂ / K_CW) * (1 + c₁ / K_CCW) - (1 + c₁ / K_CW) * (1 + c₂ / K_CCW) =
          (c₂ - c₁) * (1 / K_CW - 1 / K_CCW) := by ring
    linarith
  have hlog := Real.log_lt_log (div_pos hn1 hd1) hrat
  linarith

end

end Unification.CellBio.Motors.ConformationalSpread

#print axioms Unification.CellBio.Motors.ConformationalSpread.domainWalls_ge_two_of_mixed
#print axioms Unification.CellBio.Motors.ConformationalSpread.coherentProb_ge
#print axioms Unification.CellBio.Motors.ConformationalSpread.coherentProb_gt_of_coupling_gt
#print axioms Unification.CellBio.Motors.ConformationalSpread.coherentProb_gt_half_above_threshold
#print axioms Unification.CellBio.Motors.ConformationalSpread.hasDerivAt_meanCWFraction_zero
#print axioms Unification.CellBio.Motors.ConformationalSpread.boltzmannHill_bounds
#print axioms Unification.CellBio.Motors.ConformationalSpread.boltzmannHill_gt_above_threshold
#print axioms Unification.CellBio.Motors.ConformationalSpread.isingRingHill_zero_coupling
#print axioms Unification.CellBio.Motors.ConformationalSpread.isingRingHill_strictMono_N
#print axioms Unification.CellBio.Motors.ConformationalSpread.isingRingHill_strictMono_J
#print axioms Unification.CellBio.Motors.ConformationalSpread.isingRingHill_bounds
#print axioms Unification.CellBio.Motors.ConformationalSpread.cheYField_strictMono
