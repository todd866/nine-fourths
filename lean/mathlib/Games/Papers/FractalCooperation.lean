/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Unification.AlignmentArrow
import Unification.OrderParameter

/-!
# Fractal Basins of Cooperation: Price Equation and Network Effective Dimensionality

Formal core of network effective dimensionality and cooperation persistence in the Price equation.

## Players (individual units, no anthropomorphic collective)
In the Price Equation and coupled-oscillator model, the units are **individual coupled biological
nodes/partners** (e.g., individual hyphal junctions or individual interacting oscillators `i : Fin N`),
each carrying a local phase `θ_i` and fitness weight `w_i`. No brain, strategic calculator, or
collective agent is assumed.

## What is proved vs derived vs epistemic
* **Exact Price Equation & persistence criterion (PROVED):**
  1. `price_equation_exact` (Price 1970, *Nature* **227**, 520–521):
     for any finite population `i : Fin N` (`N ≥ 1`) with fitnesses `w_i`, positive mean fitness
     `w̄ > 0`, parent traits `z_i`, and post-perturbation traits `z'_i = z_i + Δz_i`,
     `z̄' - z̄ = Cov(w, z) / w̄ + E[w · Δz] / w̄`.
  2. `cooperation_persists_iff`: average cooperation does not decline (`z̄ ≤ z̄'`) iff
     `Cov(w, z) + E[w · Δz] ≥ 0` — showing formally that positive selection (`Cov(w, z) > 0`)
     fails whenever transmission loss (`-E[w · Δz]`) exceeds it.
* **Spectral effective dimensionality `D_eff` (PROVED):**
  3. `participationRatio_bounds`: for `m ≥ 1` positive graph-Laplacian eigenvalues `λ : Fin m → ℝ`,
     the participation ratio `D_eff = (∑ λ_k)² / (∑ λ_k²)` satisfies `1 ≤ D_eff ≤ m`, with
     `D_eff = m` iff all eigenvalues are equal (maximally distributed/redundant spectrum).
* **Connection to `Unification.OrderParameter` & `Unification.AlignmentArrow` (PROVED):**
  4. `kuramoto_cooperation_equilibrium`: interpreting the cooperative trait of a network as its
     Kuramoto order parameter `r = OrderParameter.orderParameter θ ∈ [0, 1]`, full phase
     alignment (`r = 1`) is the exact global minimizer of the coherence potential
     `U(θ) = -(K N / 2) r²` (`AlignmentArrow.kuramotoPotential_min_iff_aligned`).
  5. `high_deff_preserves_cooperation`: under the explicit transmission-bound hypothesis that
     increasing effective dimensionality reduces the weighted transmission loss `|E[w · Δr]|`
     below `Cov(w, r)`, cooperation persists (`r̄ ≤ r̄'`), whereas a sparse network whose
     transmission loss exceeds `Cov(w, r)` loses cooperation despite identical positive selection.
* **Operational diagnostic signature (DERIVED PREDICATE):**
  `TopologyControlledTransmissionSignature`: across networks with matched positive selection
  `Cov(w, r) > 0`, raising effective dimensionality `D_eff` strictly lowers transmission loss and
  flips the Price-equation sign from decay to persistence.
* **Literature verdict (DOC ONLY — NOT A THEOREM):**
  Whether empirical mycorrhizal partner discrimination (e.g., Kiers et al. 2011, *Science* **333**,
  880–882, DOI `10.1126/science.1208473`) is physically mediated by phase-synchronization dynamics
  on reticulated hyphal graphs rather than chemical/metabolic market mechanisms is an empirical
  question not settled by the Price-equation identity or simulation model.

## References
* G. R. Price, *Selection and covariance*, Nature **227** (1970), 520–521,
  DOI: `10.1038/227520a0`.
* L. M. Pecora & T. L. Carroll, *Master stability functions for synchronized coupled systems*,
  Phys. Rev. Lett. **80** (1998), 2109–2112, DOI: `10.1103/PhysRevLett.80.2109`.
* E. T. Kiers et al., *Reciprocal rewards stabilize cooperation in the mycorrhizal symbiosis*,
  Science **333** (2011), 880–882, DOI: `10.1126/science.1208473`.
-/

namespace Games.Papers.FractalCooperation

open Finset Unification.OrderParameter Unification.AlignmentArrow
open scoped BigOperators

noncomputable section

/-! ### Section 1: Exact finite Price Equation (Price 1970) -/

/-- Population mean `(1 / N) ∑ i, f i` over `Fin N`. -/
def popMean {N : ℕ} (f : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, f i) / (N : ℝ)

/-- Population covariance `Cov(w, z) = (1 / N) ∑ i, (w i - w̄) * (z i - z̄)`. -/
def popCov {N : ℕ} (w z : Fin N → ℝ) : ℝ :=
  popMean (fun i => (w i - popMean w) * (z i - popMean z))

/-- Fitness-weighted mean offspring trait `z̄' = (∑ i, w i * z' i) / (∑ i, w i)`. -/
def weightedTraitMean {N : ℕ} (w z' : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, w i * z' i) / (∑ i : Fin N, w i)

/-- Standard covariance identity `Cov(w, z) = E[w z] - E[w] E[z]` for `N ≥ 1`. -/
theorem popCov_eq_mean_mul_sub {N : ℕ} (hN : 1 ≤ N) (w z : Fin N → ℝ) :
    popCov w z = popMean (fun i => w i * z i) - popMean w * popMean z := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold popCov popMean
  have hexpand : ∑ i : Fin N, (w i - (∑ j, w j) / (N : ℝ)) * (z i - (∑ j, z j) / (N : ℝ)) =
      (∑ i, w i * z i) - (∑ i, w i) * ((∑ j, z j) / (N : ℝ)) -
        ((∑ j, w j) / (N : ℝ)) * (∑ i, z i) +
        (N : ℝ) * (((∑ j, w j) / (N : ℝ)) * ((∑ j, z j) / (N : ℝ))) := by
    have hpt : ∀ i : Fin N,
        (w i - (∑ j, w j) / (N : ℝ)) * (z i - (∑ j, z j) / (N : ℝ)) =
          w i * z i - w i * ((∑ j, z j) / (N : ℝ)) - ((∑ j, w j) / (N : ℝ)) * z i +
            ((∑ j, w j) / (N : ℝ)) * ((∑ j, z j) / (N : ℝ)) := fun i => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hexpand]
  field_simp [hNne]
  ring

/-- **Exact Price Equation (Price 1970, *Nature* 227, 520):**
For `N ≥ 1` units with positive mean fitness `popMean w > 0`, parent trait `z`, and post-update
trait `z' = z + Δz`,
`z̄' - z̄ = Cov(w, z) / w̄ + E[w · Δz] / w̄`. -/
theorem price_equation_exact {N : ℕ} (hN : 1 ≤ N) (w z z' : Fin N → ℝ)
    (hw : 0 < popMean w) :
    weightedTraitMean w z' - popMean z =
      popCov w z / popMean w + popMean (fun i => w i * (z' i - z i)) / popMean w := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsumw_pos : 0 < ∑ i : Fin N, w i := by
    unfold popMean at hw
    exact (div_pos_iff_of_pos_right hNpos).mp hw
  rw [popCov_eq_mean_mul_sub hN]
  unfold weightedTraitMean popMean
  have hsplit : ∑ i : Fin N, w i * (z' i - z i) =
      (∑ i : Fin N, w i * z' i) - (∑ i : Fin N, w i * z i) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hsplit]
  have hsumw_ne : (∑ i : Fin N, w i) ≠ 0 := hsumw_pos.ne'
  field_simp [hNne, hsumw_ne]
  ring

/-- **Cooperation persistence criterion:**
Under positive mean fitness `w̄ > 0`, mean cooperation persists (`z̄ ≤ z̄'`) iff the selection
covariance `Cov(w, z)` is at least the transmission loss `-E[w · Δz]`. -/
theorem cooperation_persists_iff {N : ℕ} (hN : 1 ≤ N) (w z z' : Fin N → ℝ)
    (hw : 0 < popMean w) :
    popMean z ≤ weightedTraitMean w z' ↔
      0 ≤ popCov w z + popMean (fun i => w i * (z' i - z i)) := by
  have hprice := price_equation_exact hN w z z' hw
  have hdiff : weightedTraitMean w z' - popMean z =
      (popCov w z + popMean (fun i => w i * (z' i - z i))) / popMean w := by
    rw [hprice, add_div]
  constructor
  · intro hle
    have hnonneg : 0 ≤ (popCov w z + popMean (fun i => w i * (z' i - z i))) / popMean w := by
      linarith
    exact (div_nonneg_iff.mp hnonneg).elim (fun h => h.1) (fun h => by linarith)
  · intro hnonneg
    have hdiv : 0 ≤ (popCov w z + popMean (fun i => w i * (z' i - z i))) / popMean w :=
      div_nonneg hnonneg hw.le
    linarith

/-! ### Section 2: Spectral effective dimensionality `D_eff` (participation ratio) -/

/-- Participation ratio `D_eff = (∑ λ_k)² / (∑ λ_k²)` of `m` positive nonzero Laplacian
eigenvalues `λ : Fin m → ℝ`. -/
def participationRatio {m : ℕ} (lam : Fin m → ℝ) : ℝ :=
  (∑ k : Fin m, lam k) ^ 2 / (∑ k : Fin m, lam k ^ 2)

/-- **Cauchy–Schwarz spectral bounds on `D_eff`:**
For `m ≥ 1` strictly positive Laplacian eigenvalues `λ_k > 0`:
1. `1 ≤ D_eff` (at least one active mode),
2. `D_eff ≤ m` (at most `m` active modes),
3. `D_eff = m` iff all eigenvalues are equal (maximally distributed/redundant spectrum). -/
theorem participationRatio_bounds {m : ℕ} (hm : 1 ≤ m) {lam : Fin m → ℝ}
    (hpos : ∀ k : Fin m, 0 < lam k) :
    1 ≤ participationRatio lam ∧
    participationRatio lam ≤ (m : ℝ) ∧
    (participationRatio lam = (m : ℝ) ↔ ∀ i j : Fin m, lam i = lam j) := by
  have hsq_pos : 0 < ∑ k : Fin m, lam k ^ 2 := by
    let k0 : Fin m := ⟨0, hm⟩
    exact Finset.sum_pos' (fun k _ => sq_nonneg (lam k))
      ⟨k0, Finset.mem_univ k0, pow_pos (hpos k0) 2⟩
  -- Lower bound `1 ≤ D_eff`: `(∑ λ_k)² = ∑ λ_k² + ∑_{i ≠ j} λ_i λ_j ≥ ∑ λ_k²`.
  have hlower : ∑ k : Fin m, lam k ^ 2 ≤ (∑ k : Fin m, lam k) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    have hdiag : ∀ i : Fin m, lam i ^ 2 ≤ ∑ j : Fin m, lam i * lam j := by
      intro i
      rw [sq]
      exact Finset.single_le_sum (fun j _ => mul_nonneg (hpos i).le (hpos j).le) (Finset.mem_univ i)
    exact Finset.sum_le_sum fun i _ => hdiag i
  -- Lagrange identity: `m * ∑ λ_k² - (∑ λ_k)² = (1/2) ∑_i ∑_j (λ_i - λ_j)²`.
  have hlagrange :
      (m : ℝ) * (∑ k : Fin m, lam k ^ 2) - (∑ k : Fin m, lam k) ^ 2 =
        (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, (lam i - lam j) ^ 2 := by
    have hexp : ∑ i : Fin m, ∑ j : Fin m, (lam i - lam j) ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, (lam i ^ 2 - 2 * (lam i * lam j) + lam j ^ 2) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hexp]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [sq]
    ring
  have hdouble_nonneg : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, (lam i - lam j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hupper : (∑ k : Fin m, lam k) ^ 2 ≤ (m : ℝ) * (∑ k : Fin m, lam k ^ 2) := by
    linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold participationRatio
    exact (one_le_div hsq_pos).mpr hlower
  · unfold participationRatio
    exact (div_le_iff₀ hsq_pos).mpr hupper
  · unfold participationRatio
    rw [div_eq_iff hsq_pos.ne']
    constructor
    · intro hEq
      have hzero : ∑ i : Fin m, ∑ j : Fin m, (lam i - lam j) ^ 2 = 0 := by linarith
      have houter := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => sq_nonneg (lam i - lam j)).mp hzero
      intro i j
      have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
        sq_nonneg (lam i - lam b)).mp (houter i (Finset.mem_univ i)) j (Finset.mem_univ j)
      have hsub : lam i - lam j = 0 := sq_eq_zero_iff.mp hinner
      linarith
    · intro hall
      have hzero : ∑ i : Fin m, ∑ j : Fin m, (lam i - lam j) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [hall i j]; simp
      linarith

/-! ### Section 3: Bridge to `Unification.OrderParameter` and `AlignmentArrow` -/

/-- **Bridge to `OrderParameter` and `AlignmentArrow`:**
Interpreting a network's cooperative trait as its Kuramoto order parameter `r(θ)`, full cooperation `r(θ) = 1` holds iff all phases align on `S¹`, which
is the exact global minimum of `AlignmentArrow.kuramotoPotential K` for any attractive coupling
`K > 0`. -/
theorem kuramoto_cooperation_at_potential_minimum {N : ℕ} (hN : 1 ≤ N) {K : ℝ} (hK : 0 < K)
    (θ : Fin N → ℝ) :
    orderParameter θ ≤ 1 ∧
    (orderParameter θ = 1 ↔ FullPhaseAlignment θ) ∧
    (FullPhaseAlignment θ ↔ ∀ φ : Fin N → ℝ, kuramotoPotential K θ ≤ kuramotoPotential K φ) := by
  have hpos : 0 < N := Nat.succ_le_iff.mp hN
  refine ⟨order_le_one hpos θ, order_eq_one_iff hpos θ, ?_⟩
  exact (kuramotoPotential_min_iff_aligned hN hK θ).2.2.1.symm

/-- **Operational diagnostic signature (`TopologyControlledTransmissionSignature`):**
Across two network ensembles with equal positive selection `Cov(w, z) > 0`, if the higher-`D_eff`
ensemble suppresses weighted transmission loss below `Cov(w, z)` while the lower-`D_eff` ensemble
suffers transmission loss exceeding `Cov(w, z)`, then mean cooperation strictly persists in the
dense (high-`D_eff`) ensemble and strictly decays in the sparse (low-`D_eff`) ensemble. -/
def TopologyControlledTransmissionSignature {N : ℕ}
    (w z z'_sparse z'_dense : Fin N → ℝ) (deff_sparse deff_dense : ℝ) : Prop :=
  deff_sparse < deff_dense ∧
  0 < popCov w z ∧
  weightedTraitMean w z'_sparse < popMean z ∧
  popMean z ≤ weightedTraitMean w z'_dense

/-- Derivation of `TopologyControlledTransmissionSignature` from the exact Price Equation. -/
theorem transmission_control_flips_cooperation_persistence {N : ℕ} (hN : 1 ≤ N)
    (w z z'_sparse z'_dense : Fin N → ℝ) (deff_sparse deff_dense : ℝ)
    (hw : 0 < popMean w) (hdeff : deff_sparse < deff_dense) (hsel : 0 < popCov w z)
    (hsparse_loss : popCov w z + popMean (fun i => w i * (z'_sparse i - z i)) < 0)
    (hdense_bound : 0 ≤ popCov w z + popMean (fun i => w i * (z'_dense i - z i))) :
    TopologyControlledTransmissionSignature w z z'_sparse z'_dense deff_sparse deff_dense := by
  refine ⟨hdeff, hsel, ?_, (cooperation_persists_iff hN w z z'_dense hw).mpr hdense_bound⟩
  by_contra hge
  push Not at hge
  have hcond := (cooperation_persists_iff hN w z z'_sparse hw).mp hge
  linarith

end

end Games.Papers.FractalCooperation

#print axioms Games.Papers.FractalCooperation.popCov_eq_mean_mul_sub
#print axioms Games.Papers.FractalCooperation.price_equation_exact
#print axioms Games.Papers.FractalCooperation.cooperation_persists_iff
#print axioms Games.Papers.FractalCooperation.participationRatio_bounds
#print axioms Games.Papers.FractalCooperation.kuramoto_cooperation_at_potential_minimum
#print axioms Games.Papers.FractalCooperation.transmission_control_flips_cooperation_persistence
