/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Games.Replicator

/-!
# Rock–Paper–Scissors Replicator Dynamics and Empirical Contact

## Reduction note
A three-strategy Rock–Paper–Scissors (RPS) payoff matrix is not a free-standing world; it is a
low-dimensional reduction forced when three distinct behavioral morphs or microbial strains exhibit
cyclic, non-transitive pairwise dominance (`Paper > Rock > Scissors > Paper`) with symmetric
interaction rates and a uniform tie-payoff offset `t` (or win/loss asymmetry `a, b`).

## What is proved
1. **Interior equilibrium** (`cyclicRPS_center_isSymmetricNash`): for every `(t, a, b)`, the
   uniform mixture `rpsCenter = (1/3, 1/3, 1/3)` is an interior symmetric Nash equilibrium of
   `cyclicRPS t a b`.
2. **Exact KL-divergence derivative** (`cyclicRPS_klDiv_hasDerivAt`, `tieRPS_klDiv_hasDerivAt`):
   along any interior replicator trajectory `x(τ)`,
   `d/dτ D_KL(x* ‖ x(τ)) = (t - (a - b) / 2) * ∑ i, (x_i(τ) - 1/3)²`.
   For tie-payoff RPS (`a = b = 1`, tie `ε`), this simplifies to `ε * ∑ i, (x_i(τ) - 1/3)²`.
3. **Three dynamical regimes** (Hofbauer & Sigmund 1998):
   - **Zero-sum (`ε = 0`, or `2t = a - b`)**: `D_KL(x* ‖ x(τ))` is an exact constant of motion
     (`zeroSumRPS_klDiv_conserved`), as is the strategy product `x₀ x₁ x₂`
     (`zeroSumRPS_product_conserved`): closed periodic orbits around `x*`.
   - **Negative tie payoff (`ε < 0`, or `2t < a - b`, positive-sum / self-crowding penalty)**:
     `x*` is a global interior ESS (`tieRPS_neg_isESS`), `d/dτ D_KL < 0` off `x*`
     (`tieRPS_neg_klDiv_deriv_neg`), and `D_KL` descends via `ContinuousLyapunovDescent`
     (`tieRPS_neg_continuousLyapunov`): trajectories spiral inward toward `x*`.
   - **Positive tie payoff (`ε > 0`, or `2t > a - b`, negative-sum / self-play advantage)**:
     `x*` fails ESS (`tieRPS_pos_not_isESS`), `d/dτ D_KL > 0` off `x*`
     (`tieRPS_pos_klDiv_deriv_pos`), and `D_KL` is monotone increasing (`tieRPS_pos_klDiv_monotone`):
     trajectories cycle outward toward the heteroclinic boundary.
4. **Empirical contact structures (L1/L2, data as hypotheses with provenance, never as theorems)**:
   - `SideBlotchedLizardContact`: *Uta stansburiana* throat-color morphs (orange, blue, yellow),
     Sinervo & Lively 1996, *Nature* **380**, 240–243, DOI `10.1038/380240a0`.
   - `ColicinEColiContact`: colicinogenic *Escherichia coli* (C, S, R strains in well-mixed flasks
     vs static agar plates), Kerr, Riley, Feldman & Bohannan 2002, *Nature* **418**, 171–174,
     DOI `10.1038/nature00823`.

## References
* J. Hofbauer & K. Sigmund, *Evolutionary Games and Population Dynamics*, Cambridge University
  Press (1998), §7.7.
* B. Sinervo & C. M. Lively, *The rock–paper–scissors game and the evolution of alternative male
  strategies*, Nature **380** (1996), 240–243, DOI: `10.1038/380240a0`.
* B. Kerr, M. A. Riley, M. W. Feldman & B. J. M. Bohannan, *Local dispersal promotes biodiversity
  in a real-life game of rock–paper–scissors*, Nature **418** (2002), 171–174,
  DOI: `10.1038/nature00823`.
-/

namespace Games.RockPaperScissors

open Finset Games.Core Games.Replicator Unification.FeedbackBound Unification.Landauer
open scoped BigOperators

noncomputable section

/-! ### Section 1: Parametrized RPS games and interior equilibrium -/

/-- General cyclic 3-strategy Rock–Paper–Scissors payoff matrix with tie payoff `t`, win payoff
`a`, and loss payoff `-b`:
- `0` (Rock) ties `0` (`t`), loses to `1` (`-b`), beats `2` (`a`);
- `1` (Paper) beats `0` (`a`), ties `1` (`t`), loses to `2` (`-b`);
- `2` (Scissors) loses to `0` (`-b`), beats `1` (`a`), ties `2` (`t`). -/
def cyclicRPS (t a b : ℝ) : SymmetricGame (Fin 3) where
  payoff i j :=
    if i = j then t
    else if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then a
    else -b

/-- Standard tie-payoff Rock–Paper–Scissors with win `+1`, loss `-1`, and tie payoff `ε`. -/
def tieRPS (ε : ℝ) : SymmetricGame (Fin 3) := cyclicRPS ε 1 1

/-- Standard zero-sum Rock–Paper–Scissors (`ε = 0`, win `+1`, loss `-1`, tie `0`). -/
def zeroSumRPS : SymmetricGame (Fin 3) := tieRPS 0

/-- The symmetric interior equilibrium `x* = (1/3, 1/3, 1/3)` of cyclic RPS. -/
def rpsCenter : MixedStrategy (Fin 3) where
  prob _ := (1 : ℝ) / 3
  nonneg _ := by norm_num
  sum_eq_one := by rw [Fin.sum_univ_three]; norm_num

theorem rpsCenter_isInterior : rpsCenter.IsInterior := fun _ => by
  change (0 : ℝ) < 1 / 3
  norm_num

/-- Squared Euclidean distance `∑ i, (x_i - 1/3)²` of a 3-strategy mixture from `rpsCenter`. -/
def rpsDistSq (x : MixedStrategy (Fin 3)) : ℝ :=
  ∑ i : Fin 3, (x.prob i - 1 / 3) ^ 2

theorem rpsDistSq_nonneg (x : MixedStrategy (Fin 3)) : 0 ≤ rpsDistSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem rpsDistSq_eq_sum_sq_sub (x : MixedStrategy (Fin 3)) :
    rpsDistSq x = (∑ i : Fin 3, x.prob i ^ 2) - 1 / 3 := by
  have hsum : x.prob 0 + x.prob 1 + x.prob 2 = 1 := by
    simpa [Fin.sum_univ_three] using x.sum_eq_one
  unfold rpsDistSq
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  nlinarith

theorem rpsDistSq_eq_zero_iff (x : MixedStrategy (Fin 3)) :
    rpsDistSq x = 0 ↔ x = rpsCenter := by
  constructor
  · intro h
    unfold rpsDistSq at h
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (x.prob i - 1 / 3)).mp h
    ext i
    have hi : (x.prob i - 1 / 3) ^ 2 = 0 := hall i (Finset.mem_univ i)
    have hsub : x.prob i - 1 / 3 = 0 := sq_eq_zero_iff.mp hi
    change x.prob i = 1 / 3
    linarith
  · rintro rfl
    unfold rpsDistSq rpsCenter
    rw [Fin.sum_univ_three]
    norm_num

theorem rpsDistSq_pos_iff (x : MixedStrategy (Fin 3)) :
    0 < rpsDistSq x ↔ x ≠ rpsCenter := by
  constructor
  · intro hpos hEq
    rw [hEq, (rpsDistSq_eq_zero_iff rpsCenter).mpr rfl] at hpos
    exact lt_irrefl 0 hpos
  · intro hne
    exact lt_of_le_of_ne (rpsDistSq_nonneg x)
      (fun h0 => hne ((rpsDistSq_eq_zero_iff x).mp h0.symm))

/-- Every pure action earns `(t + a - b) / 3` against `rpsCenter`. -/
theorem cyclicRPS_rowPayoff_center (t a b : ℝ) (i : Fin 3) :
    rowPayoff (cyclicRPS t a b).payoff i rpsCenter = (t + a - b) / 3 := by
  unfold rowPayoff cyclicRPS rpsCenter
  rw [Fin.sum_univ_three]
  fin_cases i <;> norm_num <;> ring

/-- The uniform center `x* = (1/3, 1/3, 1/3)` is a symmetric Nash equilibrium of `cyclicRPS t a b`
for all parameters `(t, a, b)`. -/
theorem cyclicRPS_center_isSymmetricNash (t a b : ℝ) :
    (cyclicRPS t a b).IsSymmetricNash rpsCenter := by
  rw [(cyclicRPS t a b).isSymmetricNash_iff_support]
  have hmean : (cyclicRPS t a b).expectedPayoff rpsCenter rpsCenter = (t + a - b) / 3 := by
    change bilinearPayoff (cyclicRPS t a b).payoff rpsCenter rpsCenter = (t + a - b) / 3
    rw [bilinearPayoff_eq_sum_rowPayoff]
    simp_rw [cyclicRPS_rowPayoff_center]
    rw [← Finset.sum_mul, rpsCenter.sum_eq_one, one_mul]
  refine ⟨fun i => ?_, fun i _ => ?_⟩
  · rw [cyclicRPS_rowPayoff_center, hmean]
  · rw [cyclicRPS_rowPayoff_center, hmean]

/-- Exact payoff difference between `rpsCenter` and any strategy `x` playing against `x`:
`(x*)ᵀ A x - xᵀ A x = -(t - (a - b) / 2) * rpsDistSq x`. -/
theorem cyclicRPS_payoff_gap (t a b : ℝ) (x : MixedStrategy (Fin 3)) :
    (cyclicRPS t a b).expectedPayoff rpsCenter x - (cyclicRPS t a b).expectedPayoff x x =
      -(t - (a - b) / 2) * rpsDistSq x := by
  have hsum : x.prob 0 + x.prob 1 + x.prob 2 = 1 := by
    simpa [Fin.sum_univ_three] using x.sum_eq_one
  have h1 : (cyclicRPS t a b).expectedPayoff rpsCenter x = (t + a - b) / 3 := by
    change bilinearPayoff (cyclicRPS t a b).payoff rpsCenter x = _
    unfold bilinearPayoff cyclicRPS rpsCenter
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      and_false, false_and, or_self, and_self, or_true, true_or]
    calc 1 / 3 * t * x.prob 0 + 1 / 3 * -b * x.prob 1 + 1 / 3 * a * x.prob 2 +
            (1 / 3 * a * x.prob 0 + 1 / 3 * t * x.prob 1 + 1 / 3 * -b * x.prob 2) +
            (1 / 3 * -b * x.prob 0 + 1 / 3 * a * x.prob 1 + 1 / 3 * t * x.prob 2)
        = (t + a - b) / 3 * (x.prob 0 + x.prob 1 + x.prob 2) := by ring
      _ = (t + a - b) / 3 := by rw [hsum, mul_one]
  have h2 : (cyclicRPS t a b).expectedPayoff x x =
      t * (x.prob 0 ^ 2 + x.prob 1 ^ 2 + x.prob 2 ^ 2) +
        (a - b) * (x.prob 0 * x.prob 1 + x.prob 1 * x.prob 2 + x.prob 2 * x.prob 0) := by
    change bilinearPayoff (cyclicRPS t a b).payoff x x = _
    unfold bilinearPayoff cyclicRPS
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      and_false, false_and, or_self, and_self, or_true, true_or]
    ring
  have hcross : x.prob 0 * x.prob 1 + x.prob 1 * x.prob 2 + x.prob 2 * x.prob 0 =
      (1 - (x.prob 0 ^ 2 + x.prob 1 ^ 2 + x.prob 2 ^ 2)) / 2 := by
    have hsq : (x.prob 0 + x.prob 1 + x.prob 2) ^ 2 = 1 := by rw [hsum]; norm_num
    linarith
  rw [h1, h2, hcross, rpsDistSq_eq_sum_sq_sub, Fin.sum_univ_three]
  ring

/-! ### Section 2: Exact KL-divergence dynamics and the three regimes -/

/-- **Master RPS KL-derivative identity:**
Along any interior replicator trajectory `traj` of `cyclicRPS t a b`,
`d/dτ D_KL(x* ‖ x(τ)) = (t - (a - b) / 2) * rpsDistSq (traj.x τ)`. -/
theorem cyclicRPS_klDiv_hasDerivAt {t a b : ℝ} (traj : ReplicatorTrajectory (cyclicRPS t a b))
    (τ : ℝ) :
    HasDerivAt (fun s => klDiv rpsCenter (traj.x s))
      ((t - (a - b) / 2) * rpsDistSq (traj.x τ)) τ := by
  have h := klDiv_hasDerivAt_replicator traj rpsCenter τ
  rw [cyclicRPS_payoff_gap] at h
  convert h using 1
  ring

/-- **Tie-payoff RPS KL-derivative identity:**
Along any interior replicator trajectory `traj` of `tieRPS ε`,
`d/dτ D_KL(x* ‖ x(τ)) = ε * rpsDistSq (traj.x τ)`. -/
theorem tieRPS_klDiv_hasDerivAt {ε : ℝ} (traj : ReplicatorTrajectory (tieRPS ε)) (τ : ℝ) :
    HasDerivAt (fun s => klDiv rpsCenter (traj.x s))
      (ε * rpsDistSq (traj.x τ)) τ := by
  simpa [tieRPS] using cyclicRPS_klDiv_hasDerivAt (t := ε) (a := 1) (b := 1) traj τ

/-- **Regime 1 (Zero-sum RPS, `ε = 0`):** relative entropy `D_KL(x* ‖ x(τ))` is an exact constant
of motion along every interior replicator trajectory (closed orbits). -/
theorem zeroSumRPS_klDiv_conserved (traj : ReplicatorTrajectory zeroSumRPS) (τ : ℝ) :
    klDiv rpsCenter (traj.x τ) = klDiv rpsCenter (traj.x 0) := by
  have hzero : ∀ s : ℝ, HasDerivAt (fun r => klDiv rpsCenter (traj.x r)) 0 s := fun s => by
    have h := tieRPS_klDiv_hasDerivAt (ε := 0) traj s
    simpa [zeroSumRPS] using h
  exact is_const_of_deriv_eq_zero (fun s => (hzero s).differentiableAt)
    (fun s => (hzero s).deriv) τ 0

/-- **Regime 1 (Zero-sum RPS, `ε = 0`):** the product `x₀(τ) x₁(τ) x₂(τ)` is also conserved
along every interior replicator trajectory (equivalent to `D_KL(x* ‖ x(τ)) = -log(27 x₀ x₁ x₂) / 3`). -/
theorem zeroSumRPS_product_conserved (traj : ReplicatorTrajectory zeroSumRPS) (τ : ℝ) :
    (traj.x τ).prob 0 * (traj.x τ).prob 1 * (traj.x τ).prob 2 =
      (traj.x 0).prob 0 * (traj.x 0).prob 1 * (traj.x 0).prob 2 := by
  have hkl_prod : ∀ s : ℝ,
      klDiv rpsCenter (traj.x s) =
        Real.log (1 / 3 : ℝ) -
          (1 / 3 : ℝ) * Real.log ((traj.x s).prob 0 * (traj.x s).prob 1 * (traj.x s).prob 2) := by
    intro s
    have h0 : 0 < (traj.x s).prob 0 := traj.interior s 0
    have h1 : 0 < (traj.x s).prob 1 := traj.interior s 1
    have h2 : 0 < (traj.x s).prob 2 := traj.interior s 2
    unfold klDiv rpsCenter
    rw [Fin.sum_univ_three]
    dsimp only
    rw [Real.log_div (by norm_num) h0.ne', Real.log_div (by norm_num) h1.ne',
      Real.log_div (by norm_num) h2.ne', Real.log_mul (mul_pos h0 h1).ne' h2.ne',
      Real.log_mul h0.ne' h1.ne']
    ring
  have hcons := zeroSumRPS_klDiv_conserved traj τ
  rw [hkl_prod τ, hkl_prod 0] at hcons
  have hlog : Real.log ((traj.x τ).prob 0 * (traj.x τ).prob 1 * (traj.x τ).prob 2) =
      Real.log ((traj.x 0).prob 0 * (traj.x 0).prob 1 * (traj.x 0).prob 2) := by
    linarith
  have hpτ : 0 < (traj.x τ).prob 0 * (traj.x τ).prob 1 * (traj.x τ).prob 2 :=
    mul_pos (mul_pos (traj.interior τ 0) (traj.interior τ 1)) (traj.interior τ 2)
  have hp0 : 0 < (traj.x 0).prob 0 * (traj.x 0).prob 1 * (traj.x 0).prob 2 :=
    mul_pos (mul_pos (traj.interior 0 0) (traj.interior 0 1)) (traj.interior 0 2)
  exact Real.log_injOn_pos hpτ hp0 hlog

/-- **Regime 2 (Negative tie payoff `ε < 0`, or `2t < a - b`, convergent / ESS regime):**
`rpsCenter` is a global interior Evolutionarily Stable Strategy. -/
theorem cyclicRPS_convergent_isESS {t a b : ℝ} (h : 2 * t < a - b) :
    IsESS (cyclicRPS t a b) rpsCenter where
  nash := cyclicRPS_center_isSymmetricNash t a b
  stability x hne _ := by
    have hgap := cyclicRPS_payoff_gap t a b x
    have hdist : 0 < rpsDistSq x := (rpsDistSq_pos_iff x).mpr hne
    have hcoeff : 0 < -(t - (a - b) / 2) := by linarith
    have hpos : 0 < -(t - (a - b) / 2) * rpsDistSq x := mul_pos hcoeff hdist
    linarith

/-- Specialization to tie-payoff RPS: `ε < 0` makes `rpsCenter` a global interior ESS. -/
theorem tieRPS_neg_isESS {ε : ℝ} (hε : ε < 0) : IsESS (tieRPS ε) rpsCenter :=
  cyclicRPS_convergent_isESS (by linarith)

/-- **Regime 2 (Convergent RPS):** `D_KL(x* ‖ x(τ))` has strictly negative time derivative off
`rpsCenter` and satisfies `ContinuousLyapunovDescent`. -/
theorem tieRPS_neg_continuousLyapunov {ε : ℝ} (hε : ε < 0)
    (traj : ReplicatorTrajectory (tieRPS ε)) :
    ContinuousLyapunovDescent
      (fun τ => klDiv rpsCenter (traj.x τ))
      (fun τ => ε * rpsDistSq (traj.x τ)) where
  nonneg τ := klDiv_nonneg fun i h0 => absurd h0 (traj.interior τ i).ne'
  hasDeriv τ := tieRPS_klDiv_hasDerivAt traj τ
  deriv_nonpos τ := mul_nonpos_of_nonpos_of_nonneg hε.le (rpsDistSq_nonneg _)
  strict_neg_of_pos τ hpos := by
    have hne : traj.x τ ≠ rpsCenter := by
      intro hEq
      have h0 : klDiv rpsCenter (traj.x τ) = 0 :=
        (klDiv_eq_zero_iff fun i h0 => absurd h0 (traj.interior τ i).ne').mpr hEq.symm
      linarith
    exact mul_neg_of_neg_of_pos hε ((rpsDistSq_pos_iff _).mpr hne)

/-- **Regime 3 (Positive tie payoff `ε > 0`, or `2t > a - b`, unstable / cycling-out regime):**
`rpsCenter` fails evolutionary stability, and `D_KL(x* ‖ x(τ))` strictly increases at every
non-equilibrium interior point (spiraling out toward the heteroclinic boundary). -/
theorem cyclicRPS_divergent_not_isESS {t a b : ℝ} (h : a - b < 2 * t) :
    ¬ IsESS (cyclicRPS t a b) rpsCenter := by
  intro hess
  let x : MixedStrategy (Fin 3) := MixedStrategy.pure 0
  have hne : x ≠ rpsCenter := by
    intro hEq
    have h0 := congrArg (fun p : MixedStrategy (Fin 3) => p.prob 0) hEq
    simp [x, MixedStrategy.pure, ProbDist.pointMass, rpsCenter] at h0
  have hstrict := interior_ess_strict_global rpsCenter_isInterior hess hne
  have hgap := cyclicRPS_payoff_gap t a b x
  have hdist : 0 < rpsDistSq x := (rpsDistSq_pos_iff x).mpr hne
  have hcoeff : 0 < t - (a - b) / 2 := by linarith
  have hneg : -(t - (a - b) / 2) * rpsDistSq x < 0 := by nlinarith
  linarith

/-- In the divergent cyclic RPS regime (`a - b < 2t`, in particular `tieRPS ε` with `ε > 0`),
`D_KL(x* ‖ x(τ))` is monotone increasing and has strictly positive derivative wherever
`traj.x τ ≠ rpsCenter`. -/
theorem cyclicRPS_divergent_klDiv_increases {t a b : ℝ} (h : a - b < 2 * t)
    (traj : ReplicatorTrajectory (cyclicRPS t a b)) :
    Monotone (fun τ => klDiv rpsCenter (traj.x τ)) ∧
    ∀ τ : ℝ, traj.x τ ≠ rpsCenter → 0 < (t - (a - b) / 2) * rpsDistSq (traj.x τ) := by
  have hcoeff : 0 < t - (a - b) / 2 := by linarith
  refine ⟨monotone_of_hasDerivAt_nonneg (fun τ => cyclicRPS_klDiv_hasDerivAt traj τ)
    (fun τ => mul_nonneg hcoeff.le (rpsDistSq_nonneg _)), fun τ hne => ?_⟩
  exact mul_pos hcoeff ((rpsDistSq_pos_iff _).mpr hne)

/-- Specialization to tie-payoff RPS: `ε > 0` drives `D_KL(x* ‖ x(τ))` strictly upward off `x*`. -/
theorem tieRPS_pos_klDiv_increases {ε : ℝ} (hε : 0 < ε)
    (traj : ReplicatorTrajectory (tieRPS ε)) :
    Monotone (fun τ => klDiv rpsCenter (traj.x τ)) ∧
    ∀ τ : ℝ, traj.x τ ≠ rpsCenter → 0 < ε * rpsDistSq (traj.x τ) := by
  simpa [tieRPS] using cyclicRPS_divergent_klDiv_increases (t := ε) (a := 1) (b := 1)
    (by linarith) traj

/-! ### Section 3: Empirical contact hypotheses (L1 / L2, provenance-tagged)

Measured ecological and microbial systems enter ONLY as explicit hypothesis
structures with full provenance (see `docs/GAMES.md`), never as theorems asserting empirical truth. -/

/-- **Empirical contact structure (L1/L2 candidate): Side-blotched lizards (*Uta stansburiana*)**.
Provenance: B. Sinervo & C. M. Lively, *The rock–paper–scissors game and the evolution of
alternative male strategies*, Nature **380** (1996), 240–243, DOI `10.1038/380240a0`.

Three heritable male throat-color morphs exhibit non-transitive mating dominance:
* `0`: blue (mate-guarding cooperator) — beats yellow (`2`), loses to orange (`1`);
* `1`: orange (ultra-dominant usurper) — beats blue (`0`), loses to yellow (`2`);
* `2`: yellow (sneaker) — beats orange (`1`), loses to blue (`0`).

Sinervo & Lively (1996) observed a 6-year field cycle (1990–1995) with morph frequency oscillations
consistent with cyclic frequency-dependent selection. Here the payoff parameters `(t, a, b)` enter
explicitly as a hypothesis structure; Lean derives the exact dynamical regime classification from
those parameters. -/
structure SideBlotchedLizardContact where
  /-- Same-morph interaction payoff offset `t`. -/
  tiePayoff : ℝ
  /-- Pairwise dominance gain `a > 0` of winning morph (`O > B > Y > O`). -/
  winAdvantage : ℝ
  /-- Pairwise dominance loss `b > 0` of losing morph. -/
  lossCost : ℝ
  /-- Strict cyclic non-transitivity: winning beats tying and tying beats losing relative to the
  cyclic ordering (`0 < winAdvantage`, `0 < lossCost`). -/
  hwin : 0 < winAdvantage
  hloss : 0 < lossCost

/-- Under any cyclic payoff parameterization of the *Uta stansburiana* dominance cycle, `rpsCenter`
is an interior symmetric Nash equilibrium, and the well-mixed replicator stability is classified
exhaustively by the sign of `2 * tiePayoff - (winAdvantage - lossCost)`. -/
theorem lizard_contact_regime_classification (L : SideBlotchedLizardContact) :
    (cyclicRPS L.tiePayoff L.winAdvantage L.lossCost).IsSymmetricNash rpsCenter ∧
    (2 * L.tiePayoff < L.winAdvantage - L.lossCost →
      IsESS (cyclicRPS L.tiePayoff L.winAdvantage L.lossCost) rpsCenter) ∧
    (L.winAdvantage - L.lossCost < 2 * L.tiePayoff →
      ¬ IsESS (cyclicRPS L.tiePayoff L.winAdvantage L.lossCost) rpsCenter) :=
  ⟨cyclicRPS_center_isSymmetricNash _ _ _,
   fun h => cyclicRPS_convergent_isESS h,
   fun h => cyclicRPS_divergent_not_isESS h⟩

/-- **Empirical contact structure (L1/L2 candidate): Colicinogenic *Escherichia coli***.
Provenance: B. Kerr, M. A. Riley, M. W. Feldman & B. J. M. Bohannan, *Local dispersal promotes
biodiversity in a real-life game of rock–paper–scissors*, Nature **418** (2002), 171–174,
DOI `10.1038/nature00823`.

Three isogenic *E. coli* strains exhibit cyclic dominance:
* `0`: sensitive (`S`) — outgrows resistant (`2`), killed by colicin-producer (`1`);
* `1`: colicin-producer (`C`) — kills sensitive (`0`), outgrown by resistant (`2`);
* `2`: resistant (`R`) — outgrows colicin-producer (`1`), outgrown by sensitive (`0`).

In Kerr et al.'s well-mixed liquid flask treatment (global interaction, matching the homogeneous
replicator ODE assumption), coexistence rapidly collapses (strains hit the boundary and go
extinct); on static agar plates (local spatial dispersal), all three strains coexist in persistent
spatial cycles. The hypothesis field `wellMixed_divergent` encodes the destabilizing payoff sign
`a - b < 2 * t` (metabolic cost / colicin-killing asymmetry under global mixing) under which the
homogeneous replicator ODE drives `D_KL(x* ‖ x(τ))` outward toward the boundary. -/
structure ColicinEColiContact where
  tiePayoff : ℝ
  winAdvantage : ℝ
  lossCost : ℝ
  hwin : 0 < winAdvantage
  hloss : 0 < lossCost
  /-- Hypothesis: under global mixing (flask treatment), net cyclic payoff lies in the
  outward-spiraling regime `winAdvantage - lossCost < 2 * tiePayoff`. -/
  wellMixed_divergent : winAdvantage - lossCost < 2 * tiePayoff

/-- In the homogeneous (well-mixed flask) replicator model of `ColicinEColiContact`, the interior
coexistence point fails ESS and every non-equilibrium interior trajectory strictly increases its
KL divergence from `rpsCenter` (spiraling toward boundary extinction, matching Kerr et al. 2002's
well-mixed flask collapse — and showing why spatial locality on static plates is required to break
the mass-action assumption). -/
theorem colicin_wellMixed_cycles_out (E : ColicinEColiContact)
    (traj : ReplicatorTrajectory (cyclicRPS E.tiePayoff E.winAdvantage E.lossCost)) :
    ¬ IsESS (cyclicRPS E.tiePayoff E.winAdvantage E.lossCost) rpsCenter ∧
    Monotone (fun τ => klDiv rpsCenter (traj.x τ)) ∧
    ∀ τ : ℝ, traj.x τ ≠ rpsCenter →
      0 < (E.tiePayoff - (E.winAdvantage - E.lossCost) / 2) * rpsDistSq (traj.x τ) :=
  ⟨cyclicRPS_divergent_not_isESS E.wellMixed_divergent,
   (cyclicRPS_divergent_klDiv_increases E.wellMixed_divergent traj).1,
   (cyclicRPS_divergent_klDiv_increases E.wellMixed_divergent traj).2⟩

end

end Games.RockPaperScissors

#print axioms Games.RockPaperScissors.rpsCenter_isInterior
#print axioms Games.RockPaperScissors.rpsDistSq_nonneg
#print axioms Games.RockPaperScissors.rpsDistSq_eq_sum_sq_sub
#print axioms Games.RockPaperScissors.rpsDistSq_eq_zero_iff
#print axioms Games.RockPaperScissors.rpsDistSq_pos_iff
#print axioms Games.RockPaperScissors.cyclicRPS_rowPayoff_center
#print axioms Games.RockPaperScissors.cyclicRPS_center_isSymmetricNash
#print axioms Games.RockPaperScissors.cyclicRPS_payoff_gap
#print axioms Games.RockPaperScissors.cyclicRPS_klDiv_hasDerivAt
#print axioms Games.RockPaperScissors.tieRPS_klDiv_hasDerivAt
#print axioms Games.RockPaperScissors.zeroSumRPS_klDiv_conserved
#print axioms Games.RockPaperScissors.zeroSumRPS_product_conserved
#print axioms Games.RockPaperScissors.cyclicRPS_convergent_isESS
#print axioms Games.RockPaperScissors.tieRPS_neg_isESS
#print axioms Games.RockPaperScissors.tieRPS_neg_continuousLyapunov
#print axioms Games.RockPaperScissors.cyclicRPS_divergent_not_isESS
#print axioms Games.RockPaperScissors.cyclicRPS_divergent_klDiv_increases
#print axioms Games.RockPaperScissors.tieRPS_pos_klDiv_increases
#print axioms Games.RockPaperScissors.lizard_contact_regime_classification
#print axioms Games.RockPaperScissors.colicin_wellMixed_cycles_out
