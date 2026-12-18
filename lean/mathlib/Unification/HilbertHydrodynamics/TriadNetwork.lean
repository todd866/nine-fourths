import Unification.HilbertHydrodynamics

/-!
Closed Fourier triads supply a balanced finite network. The edge current
is the actual interference term. Absolute current weights give a bound
on filtered energy transfer by the network disagreement above the gap.
The chiral couplings are independent parameters.
-/

noncomputable section
namespace HilbertSpine.Exchange

open Unification.Triads Unification.OnsagerFlux

/-- Nonnegative edge weights with equal incoming and outgoing totals at each node. -/
structure BalancedNetwork (nNodes nEdges : ℕ) where
  src : Fin nEdges → Fin nNodes
  dst : Fin nEdges → Fin nNodes
  w : Fin nEdges → ℝ
  deg : Fin nNodes → ℝ
  w_nonneg : ∀ e, 0 ≤ w e
  out_balance : ∀ i, (∑ e ∈ Finset.univ.filter (fun e => src e = i), w e) = deg i
  in_balance : ∀ i, (∑ e ∈ Finset.univ.filter (fun e => dst e = i), w e) = deg i


def networkLinkEnergy {nV nE : ℕ} (G : BalancedNetwork nV nE) (u v : ℝ) (φ : Fin nV → ℝ) : ℝ :=
  ∑ e : Fin nE, G.w e * (u * φ (G.src e) - v * φ (G.dst e)) ^ 2


def networkNodeNorm {nV nE : ℕ} (G : BalancedNetwork nV nE) (φ : Fin nV → ℝ) : ℝ :=
  ∑ i : Fin nV, G.deg i * φ i ^ 2


def networkDisagreement {nV nE : ℕ} (G : BalancedNetwork nV nE) (φ : Fin nV → ℝ) : ℝ :=
  ∑ e : Fin nE, G.w e * (φ (G.src e) - φ (G.dst e)) ^ 2


/-- The degree term and the variation across edges separate exactly. -/
theorem balanced_network_energy_identity {nV nE : ℕ} (G : BalancedNetwork nV nE)
    (u v : ℝ) (φ : Fin nV → ℝ) :
    networkLinkEnergy G u v φ =
      (u - v) ^ 2 * networkNodeNorm G φ + u * v * networkDisagreement G φ := by
  have hsrc : ∑ e : Fin nE, G.w e * φ (G.src e) ^ 2 = networkNodeNorm G φ := by
    unfold networkNodeNorm
    have hfib := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := G.src) (f := fun e => G.w e * φ (G.src e) ^ 2) (fun _ _ => Finset.mem_univ _)).symm
    rw [hfib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hconst : ∑ e ∈ Finset.univ.filter (fun e => G.src e = i), G.w e * φ (G.src e) ^ 2 =
        (∑ e ∈ Finset.univ.filter (fun e => G.src e = i), G.w e) * φ i ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [(Finset.mem_filter.mp he).2]
    rw [hconst, G.out_balance i]
  have hdst : ∑ e : Fin nE, G.w e * φ (G.dst e) ^ 2 = networkNodeNorm G φ := by
    unfold networkNodeNorm
    have hfib := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := G.dst) (f := fun e => G.w e * φ (G.dst e) ^ 2) (fun _ _ => Finset.mem_univ _)).symm
    rw [hfib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hconst : ∑ e ∈ Finset.univ.filter (fun e => G.dst e = i), G.w e * φ (G.dst e) ^ 2 =
        (∑ e ∈ Finset.univ.filter (fun e => G.dst e = i), G.w e) * φ i ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [(Finset.mem_filter.mp he).2]
    rw [hconst, G.in_balance i]
  have hdecomp : networkLinkEnergy G u v φ =
      u ^ 2 * (∑ e : Fin nE, G.w e * φ (G.src e) ^ 2) +
      v ^ 2 * (∑ e : Fin nE, G.w e * φ (G.dst e) ^ 2) -
      u * v * ((∑ e : Fin nE, G.w e * φ (G.src e) ^ 2) +
               (∑ e : Fin nE, G.w e * φ (G.dst e) ^ 2) -
               networkDisagreement G φ) := by
    unfold networkLinkEnergy networkDisagreement
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => by ring
  rw [hdecomp, hsrc, hdst]
  ring


/-- For nonnegative coupling product a constant profile attains the bound. -/
theorem balanced_network_gap_attained {nV nE : ℕ} (G : BalancedNetwork nV nE)
    {u v : ℝ} (huv : 0 ≤ u * v) :
    (∀ φ : Fin nV → ℝ, (u - v) ^ 2 * networkNodeNorm G φ ≤ networkLinkEnergy G u v φ) ∧
    (∀ c : ℝ, networkLinkEnergy G u v (fun _ => c) =
      (u - v) ^ 2 * networkNodeNorm G (fun _ => c)) := by
  refine ⟨fun φ => ?_, fun c => ?_⟩
  · rw [balanced_network_energy_identity]
    have hdis : 0 ≤ networkDisagreement G φ :=
      Finset.sum_nonneg fun e _ => mul_nonneg (G.w_nonneg e) (sq_nonneg _)
    linarith [mul_nonneg huv hdis]
  · rw [balanced_network_energy_identity]
    have hzero : networkDisagreement G (fun _ => c) = 0 := by
      unfold networkDisagreement
      simp
    rw [hzero, mul_zero, add_zero]

variable (T : Truncation)

abbrev Edge := ↥(closedTriads T)
abbrev Nodes := Fin (Fintype.card ↥T.K)
abbrev Links := Fin (Fintype.card (Edge T))

def flip (e : Edge T) : Edge T :=
  ⟨(e.val.1, e.val.2.2, e.val.2.1), by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change e.val.1.val + e.val.2.2.val + e.val.2.1.val = 0
    rw [add_right_comm]
    exact (Finset.mem_filter.mp e.property).2⟩

def reversal : Edge T ≃ Edge T :=
  ⟨flip T, flip T, fun _ => rfl, fun _ => rfl⟩

def current (u : ModeField T) (e : Edge T) : ℝ :=
  (Complex.I * interference T u e.val 1 0).re

theorem antisymmetric {u : ModeField T} (hi : IsIncomp T u) (e : Edge T) :
    current T u (flip T e) = -current T u e := by
  have h := (Finset.mem_filter.mp e.property).2
  have hr : e.val.2.2.val = -(e.val.1.val + e.val.2.1.val) :=
    eq_neg_of_add_eq_zero_right h
  have hdot : kDot e.val.2.2.val (u e.val.1) = -kDot e.val.2.1.val (u e.val.1) := by
    rw [hr, kDot_neg, kDot_add_left, hi e.val.1, zero_add]
  unfold current
  rw [cross_term, cross_term]
  dsimp only [flip]
  rw [hdot, cDot_comm (u e.val.2.2) (u e.val.2.1), neg_mul, mul_neg, Complex.neg_re]

def source (i : Links T) : Nodes T :=
  Fintype.equivFin ↥T.K ((Fintype.equivFin (Edge T)).symm i).val.2.1

def target (i : Links T) : Nodes T :=
  Fintype.equivFin ↥T.K ((Fintype.equivFin (Edge T)).symm i).val.2.2

def flow (u : ModeField T) (i : Links T) : ℝ :=
  current T u ((Fintype.equivFin (Edge T)).symm i)

def reverseLinks : Links T ≃ Links T :=
  ((Fintype.equivFin (Edge T)).symm.trans (reversal T)).trans (Fintype.equivFin (Edge T))

theorem reversed_link {u : ModeField T} (hi : IsIncomp T u) (i : Links T) :
    target T (reverseLinks T i) = source T i ∧
    flow T u (reverseLinks T i) = -flow T u i := by
  simp only [source, target, flow, reverseLinks, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact ⟨rfl, antisymmetric T hi _⟩

/-- Each incidence balance follows from the sign-reversing involution.
Nodes of zero degree are allowed. -/
def graph (u : ModeField T) (hi : IsIncomp T u) :
    BalancedNetwork (Fintype.card ↥T.K) (Fintype.card (Edge T)) where
  src := source T
  dst := target T
  w i := |flow T u i|
  deg k := ∑ i ∈ Finset.univ.filter (fun i => source T i = k), |flow T u i|
  w_nonneg _ := abs_nonneg _
  out_balance _ := rfl
  in_balance k := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp (reverseLinks T)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(reversed_link T hi i).1, (reversed_link T hi i).2, abs_neg]

def profile (K : ℝ) (k : Nodes T) : ℝ :=
  lowPassWeight K ((Fintype.equivFin ↥T.K).symm k).val

def difference (K : ℝ) (i : Links T) : ℝ :=
  profile T K (target T i) - profile T K (source T i)

theorem current_sum {u : ModeField T} (hi : IsIncomp T u) (hr : IsReal T u) (K : ℝ) :
    (∑ i : Links T, difference T K i * flow T u i) = 2 * energyFlux3 T K u := by
  rw [← triad_flux T K hi hr, ← Equiv.sum_comp (Fintype.equivFin (Edge T))]
  unfold fluxFromTriads
  rw [← Finset.sum_coe_sort (closedTriads T), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [difference, profile, source, target, flow, current, Equiv.symm_apply_apply]
  ring

def totalWeight (u : ModeField T) : ℝ := ∑ i : Links T, |flow T u i|

/-- The nonnegative network costs the signed Fourier transfer. This also
holds when the graph has no edges. No division by the total weight occurs. -/
theorem flux_disagreement {u : ModeField T} (hi : IsIncomp T u) (hr : IsReal T u) (K : ℝ) :
    (2 * energyFlux3 T K u) ^ 2 ≤
      totalWeight T u * networkDisagreement (graph T u hi) (profile T K) := by
  rw [← current_sum T hi hr]
  unfold totalWeight networkDisagreement
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i _; exact abs_nonneg _
  · intro i _; exact mul_nonneg (abs_nonneg _) (sq_nonneg _)
  intro i _
  change (difference T K i * flow T u i) ^ 2 ≤
    |flow T u i| * (|flow T u i| * (profile T K (source T i) - profile T K (target T i)) ^ 2)
  rw [← mul_assoc, ← sq, sq_abs, mul_pow, sub_sq_comm (profile T K (source T i))]
  exact le_of_eq (mul_comm _ _)

/-- At positive coupling and nonzero flux the low-pass profile cannot attain
the balanced network's constant-profile floor. -/
theorem strict_excess {u : ModeField T} (hi : IsIncomp T u) (hr : IsReal T u)
    {K a b : ℝ} (hab : 0 < a * b) (hflux : energyFlux3 T K u ≠ 0) :
    (a - b) ^ 2 * networkNodeNorm (graph T u hi) (profile T K) <
      networkLinkEnergy (graph T u hi) a b (profile T K) := by
  have hw : 0 ≤ totalWeight T u := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hp : 0 < totalWeight T u * networkDisagreement (graph T u hi) (profile T K) :=
    lt_of_lt_of_le (sq_pos_of_ne_zero (mul_ne_zero (by norm_num) hflux))
      (flux_disagreement T hi hr K)
  rw [balanced_network_energy_identity]
  exact lt_add_of_pos_right _ (mul_pos hab (pos_of_mul_pos_right hp hw))

private theorem two_radii (k : witnessTrunc.K) :
    waveNormSq k.val = 1 ∨ waveNormSq k.val = 2 := by
  have hk : k.val ∈ witnessK := k.property
  simp only [witnessK, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with h | h | h | h | h | h <;> rw [h] <;>
    norm_num [waveNormSq, k1p, k1m, k2p, k2m, k3p, k3m, Fin.sum_univ_three]

private theorem witness_filter (k : witnessTrunc.K) :
    lowPassWeight 1 k.val = Real.sqrt 2 + (1 - Real.sqrt 2) * (waveNormSq k.val : ℝ) := by
  change max 0 (min 1 (2 - Real.sqrt (waveNormSq k.val : ℝ) / 1)) = _
  rcases two_radii k with h | h
  · rw [h]
    norm_num
  · have hlo : 1 < Real.sqrt 2 := Real.one_lt_sqrt_two
    have hhi : Real.sqrt 2 < 2 := by linarith [Real.sqrt_two_lt_three_halves]
    rw [h]
    simp only [Int.cast_ofNat, div_one]
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    ring

/-- On the six-mode subspace the filter is affine in the Laplacian.
Energy cancellation removes the constant portion exactly. -/
theorem witness_flux {u : ModeField witnessTrunc} (hi : IsIncomp witnessTrunc u)
    (hr : IsReal witnessTrunc u) :
    energyFlux3 witnessTrunc 1 u =
      (Real.sqrt 2 - 1) * Unification.RecordAnomaly.enstrophyProduction witnessTrunc u := by
  have h : energyFlux3 witnessTrunc 1 u =
      Real.sqrt 2 * (triForm witnessTrunc u u u).re +
      (1 - Real.sqrt 2) * (triForm witnessTrunc u u
        (Unification.RecordAnomaly.negLaplacianMode witnessTrunc u)).re := by
    unfold energyFlux3 triForm Unification.RecordAnomaly.negLaplacianMode
    rw [Complex.re_sum, Complex.re_sum, Complex.re_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hc : (waveNormSq k.val : ℂ) = ((waveNormSq k.val : ℝ) : ℂ) := by simp
    rw [hc, vecConj_smul, vecConj_smul, cDot_smul_left, cDot_smul_left,
      Complex.conj_ofReal, Complex.conj_ofReal, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, witness_filter]
    ring
  rw [h, energy_conservation witnessTrunc hi hi hr, Complex.zero_re]
  unfold Unification.RecordAnomaly.enstrophyProduction
  ring

/-- A concrete strict gap with nonzero transfer for every positive pair
of link couplings. The absolute edge weights discard the direction. -/
theorem witness_excess {a b : ℝ} (hab : 0 < a * b) :
    ∃ (u : ModeField witnessTrunc) (hi : IsIncomp witnessTrunc u),
      IsReal witnessTrunc u ∧ energyFlux3 witnessTrunc 1 u = 2 * (Real.sqrt 2 - 1) ∧
      energyFlux3 witnessTrunc 1 (-u) = -2 * (Real.sqrt 2 - 1) ∧
      (∀ i, |flow witnessTrunc (-u) i| = |flow witnessTrunc u i|) ∧
      (a - b) ^ 2 * networkNodeNorm (graph witnessTrunc u hi) (profile witnessTrunc 1) <
        networkLinkEnergy (graph witnessTrunc u hi) a b (profile witnessTrunc 1) := by
  obtain ⟨u, hi, hr, hp, hn, _⟩ :=
    PhaseObstruction.witness_sign_obstruction witnessTrunc (Finset.Subset.refl _)
  let v : SolenoidalRealSpace witnessTrunc := ⟨u, hi, hr⟩
  have hm : IsIncomp witnessTrunc (-u) ∧ IsReal witnessTrunc (-u) := (-v).property
  have hf : energyFlux3 witnessTrunc 1 u = 2 * (Real.sqrt 2 - 1) := by
    rw [witness_flux hi hr, hp, mul_comm]
  refine ⟨u, hi, hr, hf, ?_, ?_, strict_excess witnessTrunc hi hr hab ?_⟩
  · rw [witness_flux hm.1 hm.2, hn, mul_comm]
  · intro i
    unfold flow current
    rw [cross_term, cross_term]
    have hk (k : WaveVec) (v : Vec3C) : kDot k (-v) = -kDot k v := by
      simp only [kDot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    have hd (v w : Vec3C) : cDot (-v) (-w) = cDot v w := by
      simp only [cDot, Pi.neg_apply, neg_mul_neg]
    simp only [Pi.neg_apply, hk, hd, neg_mul, mul_neg, Complex.neg_re, abs_neg]
  · have h : 1 < Real.sqrt 2 := Real.one_lt_sqrt_two
    rw [hf]
    exact (mul_pos (by norm_num) (sub_pos.mpr h)).ne'

end HilbertSpine.Exchange

#print axioms HilbertSpine.Exchange.antisymmetric
#print axioms HilbertSpine.Exchange.reversed_link
#print axioms HilbertSpine.Exchange.current_sum
#print axioms HilbertSpine.Exchange.flux_disagreement
#print axioms HilbertSpine.Exchange.strict_excess
#print axioms HilbertSpine.Exchange.witness_flux
#print axioms HilbertSpine.Exchange.witness_excess
#print axioms HilbertSpine.Exchange.balanced_network_energy_identity
#print axioms HilbertSpine.Exchange.balanced_network_gap_attained
