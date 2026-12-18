import Unification.WriteRate
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Unification.WriteFluctuation
import Unification.Hinge

/-!
# Quantitative Feedback Thermodynamics (Sagawa–Ueda) and the Steering Bound for H2

This module formalizes finite-state classical feedback thermodynamics following:
- **Sagawa & Ueda (2008)**, *Phys. Rev. Lett.* **100**, 080403
  (`10.1103/PhysRevLett.100.080403`), "Second law of thermodynamics with discrete quantum
  feedback control" (finite classical specialization);
- **Sagawa & Ueda (2010)**, *Phys. Rev. Lett.* **104**, 090602
  (`10.1103/PhysRevLett.104.090602`), "Generalized Jarzynski equality under nonequilibrium
  feedback control".

## Main results
1. **Finite KL divergence and mutual information (`mutualInfo`)**:
   Using Mathlib's `InformationTheory.klFun` (`klFun x = x log x + 1 - x`), we prove
   nonnegativity (`klDiv_nonneg`, `mutualInfo_nonneg`), characterization of zero mutual
   information by statistical independence (`mutualInfo_eq_zero_iff`, `mutualInfo_prod`),
   the Shannon entropy chain rule (`shannonEntropy_chain_rule`), and upper bounds by the
   marginal entropies and code bit length (`mutualInfo_le_shannonEntropy_fst`,
   `mutualInfo_le_shannonEntropy_snd`, `mutualInfo_le_codeBits`).
2. **Sagawa–Ueda feedback work bound (`feedback_work_bound`) and open-loop reduction
   (`openLoop_work_bound`)**:
   From the per-outcome Second Law (`Landauer.ThermodynamicProcess.second_law`) and First
   Law on a finite state space `X` coupled to `bath : ThermalBath`, the mean extractable
   work under measurement-conditioned driving satisfies
   `W_ext ≤ -ΔF + k_B T · I(X; M)`, is tight for ideal isothermal feedback
   (`idealFeedbackProcess_meanWorkExt`), and reduces to `W_ext ≤ -ΔF` when `I(X; M) = 0`
   (`openLoop_work_bound`, `openLoop_prod_work_bound`).
3. **Generalized Jarzynski equality under feedback (`feedback_jarzynski`)**:
   Reusing `Unification.WriteFluctuation.Protocol` on finite trajectories, we prove the
   generalized Jarzynski identity with efficacy `γ ∈ [0, 1]`
   (`feedback_jarzynski_efficacy`), the exact equality
   `⟨exp(-(W - ΔF)/k_B T - I)⟩ = 1` for full-support measurement channels
   (`feedback_jarzynski`), its unconditional Jensen second-law corollary
   (`feedback_trajectory_work_bound`), and the outcome-independent protocol bound
   (`openLoop_protocol_work_bound`).
4. **Bridge to `H2Coherent` (`steering_advantage_le_info`) and capacity-premise analysis**:
   - Every open-loop replay has `I(code; whole) = 0` and therefore no extractable-work
     advantage beyond `-ΔF` and no avoided Landauer erasure heat below the unsteered
     capacity-deficit floor.
   - Closed-loop steering advantage over the open-loop ceiling (in extractable work via
     `steering_advantage_le_info`, and in avoided erasure heat at overflow via
     `steering_avoided_heat_le_info`) is bounded above by `k_B T · I(code; whole)` and
     hence by `codeBits · k_B T ln 2`.
   - **Weakening the strict-steering capacity premises (`H2InfoSteered`)**:
     For *lossless* (`Q = 0`) absorption at overflow, Sagawa–Ueda forces the capacity
     bound `|K|^openStep ≤ |B| · 2^codeBits` (`lossless_steering_requires_info_capacity`),
     explaining why `Hinge.H2Coherent` needs its combinatorial premises for zero-heat
     injectivity. For *thermodynamic* strict advantage over every open-loop replay, BOTH
     `steer_absorbs_open_overflow` and `closed_absorbs_open_overflow` can be dropped:
     `H2InfoSteered` derives `0 < I(code; history)` directly from `code_retains_entropy`,
     strictly beats every open-loop replay (`H2InfoSteered.closedLoop_strictly_beats_openLoop`),
     and is strictly more general (`smallCode_no_lossless_steering_yet_infoSteered` on
     `B = Fin 3`, `K = Fin 3`, `codeBits = 1`).
-/

namespace Unification.FeedbackBound

open Finset Landauer WriteFluctuation
open scoped BigOperators

noncomputable section

/-! ### Section 1: Finite KL divergence, marginals, and mutual information -/

section MutualInformation

variable {Ω X M : Type*} [Fintype Ω] [Fintype X] [Fintype M]

/-- Kullback–Leibler divergence `D_KL(p ‖ q) = ∑ ω, p(ω) log(p(ω) / q(ω))` on a finite
    state space `Ω` (natural-log nats). -/
def klDiv (p q : ProbDist Ω) : ℝ :=
  ∑ ω : Ω, p.prob ω * Real.log (p.prob ω / q.prob ω)

/-- Representation of `klDiv p q` as an `f`-divergence of Mathlib's
    `InformationTheory.klFun` (`x ↦ x log x + 1 - x`) whenever `p ≪ q`. -/
theorem klDiv_eq_sum_klFun {p q : ProbDist Ω}
    (habs : ∀ ω : Ω, q.prob ω = 0 → p.prob ω = 0) :
    klDiv p q = ∑ ω : Ω, q.prob ω * InformationTheory.klFun (p.prob ω / q.prob ω) := by
  have hpoint : ∀ ω : Ω,
      q.prob ω * InformationTheory.klFun (p.prob ω / q.prob ω) =
        p.prob ω * Real.log (p.prob ω / q.prob ω) + q.prob ω - p.prob ω := by
    intro ω
    by_cases hq : q.prob ω = 0
    · rw [hq, habs ω hq]
      simp
    · unfold InformationTheory.klFun
      field_simp [hq]
  simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    q.sum_eq_one, p.sum_eq_one]
  unfold klDiv
  ring

/-- Nonnegativity of Kullback–Leibler divergence when `p ≪ q`, proved via
    `InformationTheory.klFun_nonneg`. -/
theorem klDiv_nonneg {p q : ProbDist Ω}
    (habs : ∀ ω : Ω, q.prob ω = 0 → p.prob ω = 0) :
    0 ≤ klDiv p q := by
  rw [klDiv_eq_sum_klFun habs]
  exact Finset.sum_nonneg fun ω _ =>
    mul_nonneg (q.nonneg ω)
      (InformationTheory.klFun_nonneg (div_nonneg (p.nonneg ω) (q.nonneg ω)))

/-- When `p ≪ q`, `D_KL(p ‖ q) = 0` if and only if `p = q`, proved via
    `InformationTheory.klFun_eq_zero_iff`. -/
theorem klDiv_eq_zero_iff {p q : ProbDist Ω}
    (habs : ∀ ω : Ω, q.prob ω = 0 → p.prob ω = 0) :
    klDiv p q = 0 ↔ p = q := by
  constructor
  · rw [klDiv_eq_sum_klFun habs]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun ω _ =>
      mul_nonneg (q.nonneg ω)
        (InformationTheory.klFun_nonneg (div_nonneg (p.nonneg ω) (q.nonneg ω)))]
    intro hzero
    ext ω
    rcases mul_eq_zero.mp (hzero ω (Finset.mem_univ ω)) with hq0 | hkl0
    · rw [hq0, habs ω hq0]
    · by_cases hq0 : q.prob ω = 0
      · rw [hq0, habs ω hq0]
      · have h1 :=
          (InformationTheory.klFun_eq_zero_iff (div_nonneg (p.nonneg ω) (q.nonneg ω))).mp hkl0
        exact (div_eq_one_iff_eq hq0).mp h1
  · rintro rfl
    unfold klDiv
    refine Finset.sum_eq_zero fun ω _ => ?_
    by_cases h0 : p.prob ω = 0
    · simp [h0]
    · simp [div_self h0]

/-- First marginal `p_X(x) = ∑ m, p(x, m)` of a joint distribution on `X × M`. -/
def fstMarginal (p : ProbDist (X × M)) : ProbDist X where
  prob x := ∑ m : M, p.prob (x, m)
  nonneg x := Finset.sum_nonneg fun m _ => p.nonneg (x, m)
  sum_eq_one := by
    rw [← Fintype.sum_prod_type]
    exact p.sum_eq_one

/-- Second marginal `p_M(m) = ∑ x, p(x, m)` of a joint distribution on `X × M`. -/
def sndMarginal (p : ProbDist (X × M)) : ProbDist M where
  prob m := ∑ x : X, p.prob (x, m)
  nonneg m := Finset.sum_nonneg fun x _ => p.nonneg (x, m)
  sum_eq_one := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type]
    exact p.sum_eq_one

@[simp]
theorem fstMarginal_prod (pX : ProbDist X) (pM : ProbDist M) :
    fstMarginal (pX.prod pM) = pX := by
  ext x
  simp [fstMarginal, ProbDist.prod, ← Finset.mul_sum, pM.sum_eq_one]

@[simp]
theorem sndMarginal_prod (pX : ProbDist X) (pM : ProbDist M) :
    sndMarginal (pX.prod pM) = pM := by
  ext m
  simp [sndMarginal, ProbDist.prod, ← Finset.sum_mul, pX.sum_eq_one]

theorem prob_le_fstMarginal (p : ProbDist (X × M)) (x : X) (m : M) :
    p.prob (x, m) ≤ (fstMarginal p).prob x :=
  Finset.single_le_sum (fun m' _ => p.nonneg (x, m')) (Finset.mem_univ m)

theorem prob_le_sndMarginal (p : ProbDist (X × M)) (x : X) (m : M) :
    p.prob (x, m) ≤ (sndMarginal p).prob m :=
  Finset.single_le_sum (fun x' _ => p.nonneg (x', m)) (Finset.mem_univ x)

theorem prob_eq_zero_of_fstMarginal_eq_zero (p : ProbDist (X × M)) (x : X) (m : M)
    (hx : (fstMarginal p).prob x = 0) : p.prob (x, m) = 0 :=
  le_antisymm ((prob_le_fstMarginal p x m).trans_eq hx) (p.nonneg (x, m))

theorem prob_eq_zero_of_sndMarginal_eq_zero (p : ProbDist (X × M)) (x : X) (m : M)
    (hm : (sndMarginal p).prob m = 0) : p.prob (x, m) = 0 :=
  le_antisymm ((prob_le_sndMarginal p x m).trans_eq hm) (p.nonneg (x, m))

private theorem absCont_prod_marginals (p : ProbDist (X × M)) :
    ∀ z : X × M, ((fstMarginal p).prod (sndMarginal p)).prob z = 0 → p.prob z = 0 := by
  intro ⟨x, m⟩ h0
  rcases mul_eq_zero.mp h0 with hx | hm
  · exact prob_eq_zero_of_fstMarginal_eq_zero p x m hx
  · exact prob_eq_zero_of_sndMarginal_eq_zero p x m hm

/-- Post-measurement conditional distribution `p(x | m)` on `X` given outcome `m : M`
    (defaulting to `fstMarginal p` when `p_M(m) = 0`, where `p(x, m) = 0` for all `x`). -/
def condDist (p : ProbDist (X × M)) (m : M) : ProbDist X where
  prob x :=
    if (sndMarginal p).prob m = 0 then (fstMarginal p).prob x
    else p.prob (x, m) / (sndMarginal p).prob m
  nonneg x := by
    split_ifs
    · exact (fstMarginal p).nonneg x
    · exact div_nonneg (p.nonneg (x, m)) ((sndMarginal p).nonneg m)
  sum_eq_one := by
    split_ifs with hm
    · exact (fstMarginal p).sum_eq_one
    · rw [← Finset.sum_div]
      exact div_self hm

/-- Exact Bayes factorization `p(x, m) = p_M(m) p(x | m)` for all `(x, m)` without
    support side conditions. -/
theorem sndMarginal_mul_condDist (p : ProbDist (X × M)) (x : X) (m : M) :
    (sndMarginal p).prob m * (condDist p m).prob x = p.prob (x, m) := by
  unfold condDist
  dsimp only
  split_ifs with hm
  · rw [hm, zero_mul, prob_eq_zero_of_sndMarginal_eq_zero p x m hm]
  · exact mul_div_cancel₀ _ hm

/-- Shannon entropy chain rule:
    `S(X, M) = S(M) + ∑ m, p_M(m) S(X | M = m)`. -/
theorem shannonEntropy_chain_rule (p : ProbDist (X × M)) :
    shannonEntropy p =
      shannonEntropy (sndMarginal p) +
        ∑ m : M, (sndMarginal p).prob m * shannonEntropy (condDist p m) := by
  unfold shannonEntropy
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hrow : ∀ m : M,
      (∑ x : X, Real.negMulLog (p.prob (x, m))) =
        Real.negMulLog ((sndMarginal p).prob m) +
          (sndMarginal p).prob m * ∑ x : X, Real.negMulLog ((condDist p m).prob x) := by
    intro m
    simp_rw [← sndMarginal_mul_condDist p _ m, Real.negMulLog_mul, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, (condDist p m).sum_eq_one, one_mul]
  simp_rw [hrow, Finset.sum_add_distrib]

/-- Mutual information `I(X; M) = S(X) + S(M) - S(X, M)` (in nats) of a finite joint
    distribution `p` on `X × M`. -/
def mutualInfo (p : ProbDist (X × M)) : ℝ :=
  shannonEntropy (fstMarginal p) + shannonEntropy (sndMarginal p) - shannonEntropy p

/-- Pointwise (stochastic) mutual information
    `i(x; m) = log(p(x, m) / (p_X(x) p_M(m)))` entering Sagawa & Ueda (2010). -/
def pointwiseInfo (p : ProbDist (X × M)) (x : X) (m : M) : ℝ :=
  Real.log (p.prob (x, m) / ((fstMarginal p).prob x * (sndMarginal p).prob m))

/-- Conditional-entropy reduction `I(X; M) = S(X) - ∑ m, p_M(m) S(X | M = m)`. -/
theorem mutualInfo_eq_sub_condEntropy (p : ProbDist (X × M)) :
    mutualInfo p =
      shannonEntropy (fstMarginal p) -
        ∑ m : M, (sndMarginal p).prob m * shannonEntropy (condDist p m) := by
  unfold mutualInfo
  rw [shannonEntropy_chain_rule]
  ring

/-- Mutual information equals the KL divergence `D_KL(p ‖ p_X × p_M)`. -/
theorem mutualInfo_eq_klDiv (p : ProbDist (X × M)) :
    mutualInfo p = klDiv p ((fstMarginal p).prod (sndMarginal p)) := by
  unfold klDiv ProbDist.prod
  dsimp only
  have hterm : ∀ z : X × M,
      p.prob z * Real.log (p.prob z / ((fstMarginal p).prob z.1 * (sndMarginal p).prob z.2)) =
        -Real.negMulLog (p.prob z) -
          p.prob z * Real.log ((fstMarginal p).prob z.1) -
          p.prob z * Real.log ((sndMarginal p).prob z.2) := by
    intro ⟨x, m⟩
    by_cases hp : p.prob (x, m) = 0
    · simp [hp]
    · have hx : (fstMarginal p).prob x ≠ 0 :=
        fun h0 => hp (prob_eq_zero_of_fstMarginal_eq_zero p x m h0)
      have hm : (sndMarginal p).prob m ≠ 0 :=
        fun h0 => hp (prob_eq_zero_of_sndMarginal_eq_zero p x m h0)
      rw [Real.log_div hp (mul_ne_zero hx hm), Real.log_mul hx hm, Real.negMulLog_def]
      ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hfst :
      (∑ z : X × M, p.prob z * Real.log ((fstMarginal p).prob z.1)) =
        -shannonEntropy (fstMarginal p) := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.sum_mul]
    rw [shannonEntropy_eq_neg_sum, neg_neg]
    rfl
  have hsnd :
      (∑ z : X × M, p.prob z * Real.log ((sndMarginal p).prob z.2)) =
        -shannonEntropy (sndMarginal p) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    rw [shannonEntropy_eq_neg_sum, neg_neg]
    rfl
  rw [hfst, hsnd]
  unfold mutualInfo shannonEntropy
  ring

/-- Mutual information is the joint expectation of `pointwiseInfo`. -/
theorem mutualInfo_eq_expect_pointwise (p : ProbDist (X × M)) :
    mutualInfo p = ∑ z : X × M, p.prob z * pointwiseInfo p z.1 z.2 :=
  mutualInfo_eq_klDiv p

/-- **Nonnegativity of mutual information (`0 ≤ I(X; M)`).** -/
theorem mutualInfo_nonneg (p : ProbDist (X × M)) : 0 ≤ mutualInfo p := by
  rw [mutualInfo_eq_klDiv]
  exact klDiv_nonneg (absCont_prod_marginals p)

/-- `I(X; M) = 0` if and only if `p = p_X × p_M` (statistical independence). -/
theorem mutualInfo_eq_zero_iff (p : ProbDist (X × M)) :
    mutualInfo p = 0 ↔ p = (fstMarginal p).prod (sndMarginal p) := by
  rw [mutualInfo_eq_klDiv]
  exact klDiv_eq_zero_iff (absCont_prod_marginals p)

/-- Independent product distributions have zero mutual information. -/
@[simp]
theorem mutualInfo_prod (pX : ProbDist X) (pM : ProbDist M) :
    mutualInfo (pX.prod pM) = 0 := by
  unfold mutualInfo
  rw [fstMarginal_prod, sndMarginal_prod, shannonEntropy_prod]
  ring

@[simp]
theorem fstMarginal_swap (p : ProbDist (X × M)) :
    fstMarginal (p.mapEquiv (Equiv.prodComm X M)) = sndMarginal p := by
  ext m
  rfl

@[simp]
theorem sndMarginal_swap (p : ProbDist (X × M)) :
    sndMarginal (p.mapEquiv (Equiv.prodComm X M)) = fstMarginal p := by
  ext x
  rfl

/-- Symmetry of mutual information: `I(M; X) = I(X; M)`. -/
theorem mutualInfo_symm (p : ProbDist (X × M)) :
    mutualInfo (p.mapEquiv (Equiv.prodComm X M)) = mutualInfo p := by
  unfold mutualInfo
  rw [fstMarginal_swap, sndMarginal_swap, shannonEntropy_mapEquiv]
  ring

/-- Marginal entropy `S(M)` never exceeds joint entropy `S(X, M)`. -/
theorem shannonEntropy_sndMarginal_le (p : ProbDist (X × M)) :
    shannonEntropy (sndMarginal p) ≤ shannonEntropy p := by
  rw [shannonEntropy_chain_rule]
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun m _ =>
      mul_nonneg ((sndMarginal p).nonneg m) (shannonEntropy_nonneg (condDist p m)))

/-- Marginal entropy `S(X)` never exceeds joint entropy `S(X, M)`. -/
theorem shannonEntropy_fstMarginal_le (p : ProbDist (X × M)) :
    shannonEntropy (fstMarginal p) ≤ shannonEntropy p := by
  have h := shannonEntropy_sndMarginal_le (p.mapEquiv (Equiv.prodComm X M))
  rwa [sndMarginal_swap, shannonEntropy_mapEquiv] at h

/-- Mutual information is bounded above by the first marginal entropy `S(X)`. -/
theorem mutualInfo_le_shannonEntropy_fst (p : ProbDist (X × M)) :
    mutualInfo p ≤ shannonEntropy (fstMarginal p) := by
  unfold mutualInfo
  linarith [shannonEntropy_sndMarginal_le p]

/-- Mutual information is bounded above by the second marginal entropy `S(M)`. -/
theorem mutualInfo_le_shannonEntropy_snd (p : ProbDist (X × M)) :
    mutualInfo p ≤ shannonEntropy (sndMarginal p) := by
  unfold mutualInfo
  linarith [shannonEntropy_fstMarginal_le p]

/-- Mutual information with a `bits`-bit binary register is at most `bits * log 2`. -/
theorem mutualInfo_le_codeBits {bits : ℕ} (p : ProbDist (X × (Fin bits → Bool))) :
    mutualInfo p ≤ (bits : ℝ) * Real.log 2 := by
  have hle := (mutualInfo_le_shannonEntropy_snd p).trans
    (shannonEntropy_le_log_card (sndMarginal p))
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow,
    Nat.cast_ofNat, Real.log_pow] at hle
  exact hle

end MutualInformation

/-! ### Section 2: Per-outcome Second Law and Sagawa–Ueda work bound (PRL 100, 080403) -/

section FeedbackWorkBound

variable {X M : Type*} [Fintype X] [Nonempty X] [Fintype M]

/-- Strictly positive Gibbs probability of every microstate on a finite state space. -/
theorem gibbs_prob_pos (bath : ThermalBath) (E : X → ℝ) (x : X) :
    0 < (gibbs bath E).prob x :=
  div_pos (Real.exp_pos _) (partition_pos bath E)

/-- Mean internal energy `⟨E⟩_p = ∑ x, p(x) E(x)` of distribution `p` in landscape `E`. -/
def meanEnergy (p : ProbDist X) (E : X → ℝ) : ℝ :=
  WriteRate.meanEnergy p E

theorem meanEnergy_eq_writeRate (p : ProbDist X) (E : X → ℝ) :
    meanEnergy p E = WriteRate.meanEnergy p E := rfl

#print axioms meanEnergy_eq_writeRate

/-- Nonequilibrium free energy `F(p, E) = ⟨E⟩_p - k_B T S(p)`. -/
def noneqFreeEnergy (bath : ThermalBath) (E : X → ℝ) (p : ProbDist X) : ℝ :=
  meanEnergy p E - bath.kT * shannonEntropy p

/-- Exact KL decomposition of nonequilibrium free energy:
    `F(p, E) = F_eq(E) + k_B T D_KL(p ‖ gibbs(E))`. -/
theorem noneqFreeEnergy_eq_freeEnergy_add_klDiv (bath : ThermalBath) (E : X → ℝ)
    (p : ProbDist X) :
    noneqFreeEnergy bath E p = freeEnergy bath E + bath.kT * klDiv p (gibbs bath E) := by
  have hlog_gibbs : ∀ x : X,
      Real.log ((gibbs bath E).prob x) = -E x / bath.kT - Real.log (partition bath E) := by
    intro x
    change Real.log (Real.exp (-E x / bath.kT) / partition bath E) = _
    rw [Real.log_div (Real.exp_pos _).ne' (partition_pos bath E).ne', Real.log_exp]
  have hpoint : ∀ x : X,
      bath.kT * (p.prob x * Real.log (p.prob x / (gibbs bath E).prob x)) =
        p.prob x * E x - bath.kT * Real.negMulLog (p.prob x) -
          p.prob x * freeEnergy bath E := by
    intro x
    by_cases hp : p.prob x = 0
    · simp [hp]
    · have hg : (gibbs bath E).prob x ≠ 0 := (gibbs_prob_pos bath E x).ne'
      rw [Real.log_div hp hg, hlog_gibbs x, Real.negMulLog_def]
      unfold freeEnergy
      field_simp [bath.kT_pos.ne']
      ring
  unfold klDiv
  rw [Finset.mul_sum]
  simp_rw [hpoint, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    p.sum_eq_one, one_mul]
  unfold noneqFreeEnergy meanEnergy WriteRate.meanEnergy shannonEntropy
  ring

/-- Equilibrium free energy minimizes `noneqFreeEnergy`: `F_eq(E) ≤ F(p, E)`. -/
theorem freeEnergy_le_noneqFreeEnergy (bath : ThermalBath) (E : X → ℝ) (p : ProbDist X) :
    freeEnergy bath E ≤ noneqFreeEnergy bath E p := by
  rw [noneqFreeEnergy_eq_freeEnergy_add_klDiv]
  exact le_add_of_nonneg_right
    (mul_nonneg bath.kT_pos.le
      (klDiv_nonneg fun x hx => absurd hx (gibbs_prob_pos bath E x).ne'))

/-- At thermal equilibrium, `noneqFreeEnergy` equals `freeEnergy`. -/
@[simp]
theorem noneqFreeEnergy_gibbs (bath : ThermalBath) (E : X → ℝ) :
    noneqFreeEnergy bath E (gibbs bath E) = freeEnergy bath E := by
  rw [noneqFreeEnergy_eq_freeEnergy_add_klDiv]
  have h0 : klDiv (gibbs bath E) (gibbs bath E) = 0 :=
    (klDiv_eq_zero_iff fun x hx => absurd hx (gibbs_prob_pos bath E x).ne').mpr rfl
  rw [h0, mul_zero, add_zero]

/-- Classical finite-state feedback process (Sagawa & Ueda 2008, PRL 100, 080403):
    a system on `X` starts at thermal equilibrium in landscape `E₀`, is measured with
    outcome `m : M` via joint distribution `joint` (`p_X = gibbs bath E₀`), and is driven
    to final landscape `E₁` by an outcome-dependent `ThermodynamicProcess` obeying the
    First Law (`first_law`) and Clausius Second Law (`(drive m).second_law`). -/
structure FeedbackProcess (bath : ThermalBath) where
  /-- Initial Hamiltonian `E₀` before measurement. -/
  E₀ : X → ℝ
  /-- Final Hamiltonian `E₁` after the feedback control protocol. -/
  E₁ : X → ℝ
  /-- Joint distribution `p(x, m)` of the pre-drive state and measurement outcome. -/
  joint : ProbDist (X × M)
  /-- Initial state marginal is in thermal equilibrium at `E₀`. -/
  initial_gibbs : fstMarginal joint = gibbs bath E₀
  /-- Outcome-conditioned thermodynamic transition in contact with `bath`. -/
  drive : M → ThermodynamicProcess (Ω := X) bath
  /-- Outcome `m`'s drive acts on the post-measurement conditional state `p(x | m)`. -/
  drive_initial : ∀ m : M, (drive m).initial = condDist joint m
  /-- Work extracted by the controller under outcome `m`. -/
  workExt : M → ℝ
  /-- First Law (energy conservation) for each outcome `m`:
      extracted work plus heat delivered to the bath equals the drop in system energy. -/
  first_law : ∀ m : M,
    workExt m + (drive m).heat =
      meanEnergy (drive m).initial E₀ - meanEnergy (drive m).final E₁

namespace FeedbackProcess

variable {bath : ThermalBath} (F : FeedbackProcess (X := X) (M := M) bath)

/-- Equilibrium free-energy difference `ΔF = F(E₁) - F(E₀)`. -/
def deltaF : ℝ := freeEnergy bath F.E₁ - freeEnergy bath F.E₀

/-- Expected work `W_ext = ∑ m, p_M(m) W_ext(m)` extracted across outcomes. -/
def meanWorkExt : ℝ :=
  ∑ m : M, (sndMarginal F.joint).prob m * F.workExt m

/-- Expected heat `Q = ∑ m, p_M(m) Q(m)` delivered to the bath across outcomes. -/
def meanHeat : ℝ :=
  ∑ m : M, (sndMarginal F.joint).prob m * (F.drive m).heat

/-- Per-outcome Kelvin/free-energy bound: for each `m`, extractable work is at most the
    drop in nonequilibrium free energy. -/
theorem workExt_le_noneqFreeEnergy_drop (m : M) :
    F.workExt m ≤
      noneqFreeEnergy bath F.E₀ (condDist F.joint m) -
        noneqFreeEnergy bath F.E₁ (F.drive m).final := by
  have h2 := heat_ge_of_second_law (F.drive m)
  have h1 := F.first_law m
  rw [F.drive_initial m] at h1 h2
  unfold noneqFreeEnergy
  linarith

end FeedbackProcess

/-- **Sagawa–Ueda Feedback Second Law (`feedback_work_bound`)**
    (Sagawa & Ueda, *Phys. Rev. Lett.* **100**, 080403 (2008),
    `10.1103/PhysRevLett.100.080403`):
    for a finite system at initial equilibrium measured with joint law `F.joint` and driven
    by an outcome-dependent protocol, the extractable work satisfies
    `W_ext ≤ -ΔF + k_B T · I(X; M)`. -/
theorem feedback_work_bound {bath : ThermalBath}
    (F : FeedbackProcess (X := X) (M := M) bath) :
    F.meanWorkExt ≤ -F.deltaF + bath.kT * mutualInfo F.joint := by
  have hper : ∀ m : M,
      (sndMarginal F.joint).prob m * F.workExt m ≤
        (sndMarginal F.joint).prob m *
          (noneqFreeEnergy bath F.E₀ (condDist F.joint m) - freeEnergy bath F.E₁) := by
    intro m
    refine mul_le_mul_of_nonneg_left ?_ ((sndMarginal F.joint).nonneg m)
    exact (F.workExt_le_noneqFreeEnergy_drop m).trans
      (sub_le_sub_left (freeEnergy_le_noneqFreeEnergy bath F.E₁ (F.drive m).final) _)
  have hsum := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => hper m
  have hU₀ :
      (∑ m : M, (sndMarginal F.joint).prob m * meanEnergy (condDist F.joint m) F.E₀) =
        meanEnergy (fstMarginal F.joint) F.E₀ := by
    unfold meanEnergy WriteRate.meanEnergy
    simp_rw [Finset.mul_sum, ← mul_assoc, sndMarginal_mul_condDist]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    rfl
  have hF₁ :
      (∑ m : M, (sndMarginal F.joint).prob m * freeEnergy bath F.E₁) =
        freeEnergy bath F.E₁ := by
    rw [← Finset.sum_mul, (sndMarginal F.joint).sum_eq_one, one_mul]
  have hrhs :
      (∑ m : M, (sndMarginal F.joint).prob m *
          (noneqFreeEnergy bath F.E₀ (condDist F.joint m) - freeEnergy bath F.E₁)) =
        noneqFreeEnergy bath F.E₀ (fstMarginal F.joint) - freeEnergy bath F.E₁ +
          bath.kT * mutualInfo F.joint := by
    unfold noneqFreeEnergy
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, mul_right_comm _ bath.kT]
    rw [← Finset.sum_mul, hU₀, hF₁, mutualInfo_eq_sub_condEntropy]
    ring
  rw [hrhs, F.initial_gibbs, noneqFreeEnergy_gibbs] at hsum
  unfold FeedbackProcess.meanWorkExt FeedbackProcess.deltaF at *
  linarith

/-- **Open-loop work bound (`openLoop_work_bound`, `I(X; M) = 0` case)**:
    when the measurement/control register carries zero mutual information about `X`,
    extractable work obeys the standard Second Law `W_ext ≤ -ΔF`. -/
theorem openLoop_work_bound {bath : ThermalBath}
    (F : FeedbackProcess (X := X) (M := M) bath)
    (hOpen : mutualInfo F.joint = 0) :
    F.meanWorkExt ≤ -F.deltaF := by
  have h := feedback_work_bound F
  rw [hOpen, mul_zero, add_zero] at h
  exact h

/-- Product-distribution form of `openLoop_work_bound`: any protocol driven by an outcome
    register `pM` statistically independent of `X` satisfies `W_ext ≤ -ΔF`. -/
theorem openLoop_prod_work_bound {bath : ThermalBath}
    (F : FeedbackProcess (X := X) (M := M) bath)
    (pM : ProbDist M) (hIndep : F.joint = (gibbs bath F.E₀).prod pM) :
    F.meanWorkExt ≤ -F.deltaF :=
  openLoop_work_bound F (by rw [hIndep, mutualInfo_prod])

omit [Nonempty X] in
/-- Joint `(X × M)` distribution produced by measuring `x ~ pX` through channel `meas`. -/
def channelJoint (pX : ProbDist X) (meas : X → ProbDist M) : ProbDist (X × M) where
  prob xm := pX.prob xm.1 * (meas xm.1).prob xm.2
  nonneg xm := mul_nonneg (pX.nonneg xm.1) ((meas xm.1).nonneg xm.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ProbDist.sum_eq_one, mul_one]
    exact pX.sum_eq_one

omit [Nonempty X] in
@[simp]
theorem fstMarginal_channelJoint (pX : ProbDist X) (meas : X → ProbDist M) :
    fstMarginal (channelJoint pX meas) = pX := by
  ext x
  simp [fstMarginal, channelJoint, ← Finset.mul_sum, (meas x).sum_eq_one]

/-- Ideal isothermal feedback process saturating `feedback_work_bound` for any measurement
    channel `meas : X → ProbDist M` and endpoint Hamiltonians `E₀, E₁`. -/
def idealFeedbackProcess (bath : ThermalBath) (E₀ E₁ : X → ℝ)
    (meas : X → ProbDist M) : FeedbackProcess (X := X) (M := M) bath :=
  let joint := channelJoint (gibbs bath E₀) meas
  { E₀ := E₀
    E₁ := E₁
    joint := joint
    initial_gibbs := fstMarginal_channelJoint (gibbs bath E₀) meas
    drive := fun m =>
      let init := condDist joint m
      let fin := gibbs bath E₁
      { initial := init
        final := fin
        heat := bath.kT * (shannonEntropy init - shannonEntropy fin)
        second_law := by
          have hT := bath.hT.ne'
          unfold ThermalBath.entropyChange ThermalBath.kT gibbsEntropy
          have hcancel (r : ℝ) : bath.k * bath.T * r / bath.T = bath.k * r := by
            apply (div_eq_iff hT).2
            ring
          rw [hcancel]
          linarith }
    drive_initial := fun _ => rfl
    workExt := fun m =>
      let init := condDist joint m
      let fin := gibbs bath E₁
      meanEnergy init E₀ - meanEnergy fin E₁ -
        bath.kT * (shannonEntropy init - shannonEntropy fin)
    first_law := fun _ => by dsimp only; ring }

/-- Tightness of `feedback_work_bound`: `idealFeedbackProcess` achieves
    `W_ext = -ΔF + k_B T · I(X; M)` with equality. -/
theorem idealFeedbackProcess_meanWorkExt (bath : ThermalBath) (E₀ E₁ : X → ℝ)
    (meas : X → ProbDist M) :
    let F := idealFeedbackProcess bath E₀ E₁ meas
    F.meanWorkExt = -F.deltaF + bath.kT * mutualInfo F.joint := by
  intro F
  have hU₀ :
      (∑ m : M, (sndMarginal F.joint).prob m * meanEnergy (condDist F.joint m) E₀) =
        meanEnergy (fstMarginal F.joint) E₀ := by
    unfold meanEnergy WriteRate.meanEnergy
    simp_rw [Finset.mul_sum, ← mul_assoc, sndMarginal_mul_condDist]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    rfl
  have hconst : ∀ c : ℝ, (∑ m : M, (sndMarginal F.joint).prob m * c) = c := fun c => by
    rw [← Finset.sum_mul, (sndMarginal F.joint).sum_eq_one, one_mul]
  have hcalc :
      F.meanWorkExt =
        noneqFreeEnergy bath E₀ (fstMarginal F.joint) -
          noneqFreeEnergy bath E₁ (gibbs bath E₁) + bath.kT * mutualInfo F.joint := by
    change (∑ m : M, (sndMarginal F.joint).prob m *
      (meanEnergy (condDist F.joint m) E₀ - meanEnergy (gibbs bath E₁) E₁ -
        bath.kT * (shannonEntropy (condDist F.joint m) - shannonEntropy (gibbs bath E₁)))) = _
    have hpt : ∀ m : M,
        (sndMarginal F.joint).prob m *
          (meanEnergy (condDist F.joint m) E₀ - meanEnergy (gibbs bath E₁) E₁ -
            bath.kT * (shannonEntropy (condDist F.joint m) - shannonEntropy (gibbs bath E₁))) =
        (sndMarginal F.joint).prob m * meanEnergy (condDist F.joint m) E₀ -
          (sndMarginal F.joint).prob m * meanEnergy (gibbs bath E₁) E₁ -
          bath.kT * ((sndMarginal F.joint).prob m * shannonEntropy (condDist F.joint m)) +
          (sndMarginal F.joint).prob m * (bath.kT * shannonEntropy (gibbs bath E₁)) :=
      fun _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hU₀, hconst, hconst, mutualInfo_eq_sub_condEntropy]
    unfold noneqFreeEnergy
    ring
  rw [hcalc, F.initial_gibbs]
  change noneqFreeEnergy bath E₀ (gibbs bath E₀) - noneqFreeEnergy bath E₁ (gibbs bath E₁) +
    bath.kT * mutualInfo F.joint = -(freeEnergy bath E₁ - freeEnergy bath E₀) +
    bath.kT * mutualInfo F.joint
  rw [noneqFreeEnergy_gibbs, noneqFreeEnergy_gibbs]
  ring

end FeedbackWorkBound

/-! ### Section 3: Generalized Jarzynski equality on finite trajectories (PRL 104, 090602) -/

section FeedbackJarzynski

variable {Ω M : Type*} [Fintype Ω] [Nonempty Ω] [Fintype M] {n : ℕ}

omit [Nonempty Ω] in
private theorem weighted_path_sum (w : Ω → ℝ) (K : Fin n → Ω → ProbDist Ω) :
    (∑ x : Trajectory Ω n, w (x 0) * ∏ i, (K i (x i.castSucc)).prob (x i.succ)) =
      ∑ x₀ : Ω, w x₀ := by
  classical
  have hw : ∀ a : Ω,
      w a = ∑ x₀ : Ω, w x₀ * (ProbDist.pointMass x₀).prob a := by
    intro a
    simp [ProbDist.pointMass]
  calc
    (∑ x : Trajectory Ω n, w (x 0) * ∏ i, (K i (x i.castSucc)).prob (x i.succ))
      = ∑ x : Trajectory Ω n,
          (∑ x₀ : Ω, w x₀ * (ProbDist.pointMass x₀).prob (x 0)) *
            ∏ i, (K i (x i.castSucc)).prob (x i.succ) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← hw (x 0)]
    _ = ∑ x₀ : Ω, w x₀ * ∑ x : Trajectory Ω n,
          (pathDist (ProbDist.pointMass x₀) K).prob x := by
          simp_rw [Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₀ _ => ?_
          rw [← Finset.mul_sum]
          rfl
    _ = ∑ x₀ : Ω, w x₀ := by
          simp_rw [(pathDist _ K).sum_eq_one, mul_one]

private theorem tilted_path_deltaF {bath : ThermalBath} (P : Protocol Ω bath n)
    (x : Trajectory Ω n) :
    P.forward.prob x * Real.exp (-(P.work x - P.deltaF) / bath.kT) =
      P.reverse.prob (reverseTrajectory x) := by
  have h := P.tilted_path x
  rw [P.partition_telescope, ← P.exp_neg_deltaF] at h
  have hsub :
      -(P.work x - P.deltaF) / bath.kT = -P.work x / bath.kT - (-P.deltaF / bath.kT) := by ring
  rw [hsub, Real.exp_sub, ← mul_div_assoc, h]
  exact mul_div_cancel_right₀ _ (Real.exp_pos _).ne'

/-- Trajectory-level feedback control protocol (Sagawa & Ueda 2010, PRL 104, 090602),
    reusing `Unification.WriteFluctuation.Protocol`:
    1. initial state `x 0` is drawn from `gibbs bath E₀`;
    2. measurement channel `meas : Ω → ProbDist M` yields outcome `m` with law `meas (x 0)`;
    3. protocol `protocol m : Protocol Ω bath n` (starting from `(protocol m).energy 0 = E₀`)
       evolves `x 0 → x 1 → ⋯ → x n` under detailed-balance switches. -/
structure FeedbackProtocol (Ω M : Type*) [Fintype Ω] [Nonempty Ω] [Fintype M]
    (bath : ThermalBath) (n : ℕ) where
  /-- Pre-measurement Hamiltonian `E₀`. -/
  E₀ : Ω → ℝ
  /-- Conditional measurement law `q(m | x₀)`. -/
  meas : Ω → ProbDist M
  /-- Outcome-conditioned `n`-step `WriteFluctuation.Protocol`. -/
  protocol : M → Protocol Ω bath n
  /-- Every outcome-conditioned protocol begins at the pre-measurement Hamiltonian `E₀`. -/
  energy_zero : ∀ m : M, (protocol m).energy 0 = E₀

namespace FeedbackProtocol

variable {bath : ThermalBath} (P : FeedbackProtocol Ω M bath n)

/-- Initial state–measurement joint distribution `p(x₀, m) = p_eq(x₀) q(m | x₀)`. -/
def jointDist : ProbDist (Ω × M) :=
  channelJoint (gibbs bath P.E₀) P.meas

/-- Marginal distribution `p_M(m)` of measurement outcomes. -/
def outcomeDist : ProbDist M :=
  sndMarginal P.jointDist

/-- Forward joint law on `(Trajectory Ω n) × M` induced by measurement and feedback. -/
def forward : ProbDist (Trajectory Ω n × M) where
  prob xm := (P.meas (xm.1 0)).prob xm.2 * (P.protocol xm.2).forward.prob xm.1
  nonneg xm := mul_nonneg ((P.meas (xm.1 0)).nonneg xm.2) ((P.protocol xm.2).forward.nonneg xm.1)
  sum_eq_one := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hrow : ∀ m : M,
        (∑ x : Trajectory Ω n, (P.meas (x 0)).prob m * (P.protocol m).forward.prob x) =
          P.outcomeDist.prob m := by
      intro m
      unfold Protocol.forward pathDist
      dsimp only
      simp_rw [P.energy_zero m, ← mul_assoc, mul_comm ((P.meas _).prob m)]
      exact weighted_path_sum
        (fun x₀ => (gibbs bath P.E₀).prob x₀ * (P.meas x₀).prob m) (P.protocol m).kernel
    simp_rw [hrow]
    exact P.outcomeDist.sum_eq_one

/-- Expectation of a trajectory–outcome observable under `P.forward`. -/
def expect (f : Trajectory Ω n × M → ℝ) : ℝ :=
  ∑ xm : Trajectory Ω n × M, P.forward.prob xm * f xm

/-- Work done on the system along `(x, m)`. -/
def work (xm : Trajectory Ω n × M) : ℝ :=
  (P.protocol xm.2).work xm.1

/-- Work extracted from the system along `(x, m)` (`W_ext = -W`). -/
def workExt (xm : Trajectory Ω n × M) : ℝ :=
  -P.work xm

/-- Equilibrium free-energy difference `ΔF_m` of protocol `m`. -/
def deltaF (m : M) : ℝ :=
  (P.protocol m).deltaF

/-- Stochastic mutual information `I(x₀ : m)` evaluated at `(x 0, m)`. -/
def info (xm : Trajectory Ω n × M) : ℝ :=
  pointwiseInfo P.jointDist (xm.1 0) xm.2

/-- Sagawa–Ueda efficacy parameter `γ ∈ [0, 1]` (PRL 104, 090602, Eq. 4), measuring the
    reverse-trajectory weight on the support of the forward measurement channel. -/
def efficacy : ℝ :=
  ∑ m : M, P.outcomeDist.prob m *
    ∑ x : Trajectory Ω n,
      if 0 < (P.meas (x 0)).prob m then (P.protocol m).reverse.prob (reverseTrajectory x) else 0

private theorem expect_init_obs (g : Ω × M → ℝ) :
    P.expect (fun xm => g (xm.1 0, xm.2)) = ∑ z : Ω × M, P.jointDist.prob z * g z := by
  unfold expect forward Protocol.forward pathDist
  dsimp only
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hrow : ∀ m : M,
      (∑ x : Trajectory Ω n,
        (P.meas (x 0)).prob m *
          ((gibbs bath ((P.protocol m).energy 0)).prob (x 0) *
            ∏ i, ((P.protocol m).kernel i (x i.castSucc)).prob (x i.succ)) *
          g (x 0, m)) =
        ∑ x₀ : Ω, P.jointDist.prob (x₀, m) * g (x₀, m) := by
    intro m
    simp_rw [P.energy_zero m]
    have hrew : ∀ x : Trajectory Ω n,
        (P.meas (x 0)).prob m *
          ((gibbs bath P.E₀).prob (x 0) *
            ∏ i, ((P.protocol m).kernel i (x i.castSucc)).prob (x i.succ)) *
          g (x 0, m) =
        (P.jointDist.prob (x 0, m) * g (x 0, m)) *
          ∏ i, ((P.protocol m).kernel i (x i.castSucc)).prob (x i.succ) := by
      intro x
      change _ = ((gibbs bath P.E₀).prob (x 0) * (P.meas (x 0)).prob m * g (x 0, m)) * _
      ring
    simp_rw [hrew]
    exact weighted_path_sum (fun x₀ => P.jointDist.prob (x₀, m) * g (x₀, m)) (P.protocol m).kernel
  simp_rw [hrow]
  rw [Finset.sum_comm]
  exact (Fintype.sum_prod_type (fun z : Ω × M => P.jointDist.prob z * g z)).symm

theorem expect_info_eq_mutualInfo :
    P.expect P.info = mutualInfo P.jointDist := by
  rw [mutualInfo_eq_expect_pointwise]
  exact P.expect_init_obs (fun z => pointwiseInfo P.jointDist z.1 z.2)

theorem expect_deltaF_eq :
    P.expect (fun xm => P.deltaF xm.2) = ∑ m : M, P.outcomeDist.prob m * P.deltaF m := by
  rw [P.expect_init_obs (fun z => P.deltaF z.2), Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  dsimp only
  rw [← Finset.sum_mul]
  rfl

private theorem tilted_feedback_term (x : Trajectory Ω n) (m : M) :
    P.forward.prob (x, m) *
        Real.exp (-(P.work (x, m) - P.deltaF m) / bath.kT - P.info (x, m)) =
      if 0 < (P.meas (x 0)).prob m then
        P.outcomeDist.prob m * (P.protocol m).reverse.prob (reverseTrajectory x)
      else 0 := by
  split_ifs with hq
  · have hg : 0 < (gibbs bath P.E₀).prob (x 0) := gibbs_prob_pos bath P.E₀ (x 0)
    have hjoint_pos : 0 < P.jointDist.prob (x 0, m) := mul_pos hg hq
    have hm_pos : 0 < P.outcomeDist.prob m :=
      hjoint_pos.trans_le (prob_le_sndMarginal P.jointDist (x 0) m)
    have hinfo :
        P.info (x, m) = Real.log ((P.meas (x 0)).prob m / P.outcomeDist.prob m) := by
      unfold info pointwiseInfo jointDist outcomeDist
      rw [fstMarginal_channelJoint]
      change Real.log (((gibbs bath P.E₀).prob (x 0) * (P.meas (x 0)).prob m) /
        ((gibbs bath P.E₀).prob (x 0) * (sndMarginal P.jointDist).prob m)) = _
      rw [mul_div_mul_left _ _ hg.ne']
    have hexpI :
        Real.exp (-P.info (x, m)) = P.outcomeDist.prob m / (P.meas (x 0)).prob m := by
      rw [hinfo, ← Real.log_inv, inv_div, Real.exp_log (div_pos hm_pos hq)]
    have hsplit :
        -(P.work (x, m) - P.deltaF m) / bath.kT - P.info (x, m) =
          -(P.work (x, m) - P.deltaF m) / bath.kT + (-P.info (x, m)) :=
      sub_eq_add_neg _ _
    rw [hsplit, Real.exp_add, hexpI]
    unfold forward work deltaF
    dsimp only
    calc
      (P.meas (x 0)).prob m * (P.protocol m).forward.prob x *
          (Real.exp (-((P.protocol m).work x - (P.protocol m).deltaF) / bath.kT) *
            (P.outcomeDist.prob m / (P.meas (x 0)).prob m))
        = ((P.meas (x 0)).prob m * (P.outcomeDist.prob m / (P.meas (x 0)).prob m)) *
            ((P.protocol m).forward.prob x *
              Real.exp (-((P.protocol m).work x - (P.protocol m).deltaF) / bath.kT)) := by ring
      _ = P.outcomeDist.prob m * (P.protocol m).reverse.prob (reverseTrajectory x) := by
          rw [mul_div_cancel₀ _ hq.ne', tilted_path_deltaF (P.protocol m) x]
  · have hq0 : (P.meas (x 0)).prob m = 0 :=
      le_antisymm (not_lt.mp hq) ((P.meas (x 0)).nonneg m)
    unfold forward
    dsimp only
    rw [hq0, zero_mul, zero_mul]

end FeedbackProtocol

/-- **Generalized Jarzynski equality with efficacy (`feedback_jarzynski_efficacy`)**
    (Sagawa & Ueda, *Phys. Rev. Lett.* **104**, 090602 (2010), Eq. 4,
    `10.1103/PhysRevLett.104.090602`):
    for any finite-state measurement channel (including error-free projective channels),
    `⟨exp(-(W - ΔF)/k_B T - I)⟩ = γ` with `0 ≤ γ ≤ 1`. -/
theorem feedback_jarzynski_efficacy {bath : ThermalBath}
    (P : FeedbackProtocol Ω M bath n) :
    P.expect (fun xm =>
      Real.exp (-(P.work xm - P.deltaF xm.2) / bath.kT - P.info xm)) = P.efficacy ∧
      0 ≤ P.efficacy ∧ P.efficacy ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold FeedbackProtocol.expect FeedbackProtocol.efficacy
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp_rw [fun x => P.tilted_feedback_term x m]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  · unfold FeedbackProtocol.efficacy
    refine Finset.sum_nonneg fun m _ => mul_nonneg (P.outcomeDist.nonneg m) ?_
    refine Finset.sum_nonneg fun x _ => ?_
    split_ifs
    · exact (P.protocol m).reverse.nonneg _
    · exact le_rfl
  · unfold FeedbackProtocol.efficacy
    have hrev_sum : ∀ m : M,
        (∑ x : Trajectory Ω n, (P.protocol m).reverse.prob (reverseTrajectory x)) = 1 := by
      intro m
      exact (Fintype.sum_equiv (reverseTrajectory (Ω := Ω) (n := n))
        (fun x => (P.protocol m).reverse.prob (reverseTrajectory x))
        (P.protocol m).reverse.prob (fun _ => rfl)).trans (P.protocol m).reverse.sum_eq_one
    calc
      (∑ m : M, P.outcomeDist.prob m *
          ∑ x : Trajectory Ω n,
            if 0 < (P.meas (x 0)).prob m then
              (P.protocol m).reverse.prob (reverseTrajectory x)
            else 0)
        ≤ ∑ m : M, P.outcomeDist.prob m *
            ∑ x : Trajectory Ω n, (P.protocol m).reverse.prob (reverseTrajectory x) := by
          refine Finset.sum_le_sum fun m _ =>
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (P.outcomeDist.nonneg m)
          split_ifs
          · exact le_rfl
          · exact (P.protocol m).reverse.nonneg _
      _ = 1 := by
          simp_rw [hrev_sum, mul_one]
          exact P.outcomeDist.sum_eq_one

/-- **Sagawa–Ueda Generalized Jarzynski Equality (`feedback_jarzynski`)**
    (Sagawa & Ueda, *Phys. Rev. Lett.* **104**, 090602 (2010), Eq. 5,
    `10.1103/PhysRevLett.104.090602`):
    when every measurement outcome has positive conditional probability (`0 < q(m | x)`),
    `⟨exp(-(W - ΔF)/k_B T - I)⟩ = 1`. -/
theorem feedback_jarzynski {bath : ThermalBath}
    (P : FeedbackProtocol Ω M bath n)
    (hmeas : ∀ x : Ω, ∀ m : M, 0 < (P.meas x).prob m) :
    P.expect (fun xm =>
      Real.exp (-(P.work xm - P.deltaF xm.2) / bath.kT - P.info xm)) = 1 := by
  rw [(feedback_jarzynski_efficacy P).1]
  unfold FeedbackProtocol.efficacy
  simp only [hmeas, ↓reduceIte]
  have hrev_sum : ∀ m : M,
      (∑ x : Trajectory Ω n, (P.protocol m).reverse.prob (reverseTrajectory x)) = 1 := by
    intro m
    exact (Fintype.sum_equiv (reverseTrajectory (Ω := Ω) (n := n))
      (fun x => (P.protocol m).reverse.prob (reverseTrajectory x))
      (P.protocol m).reverse.prob (fun _ => rfl)).trans (P.protocol m).reverse.sum_eq_one
  simp_rw [hrev_sum, mul_one]
  exact P.outcomeDist.sum_eq_one

/-- Trajectory-level Sagawa–Ueda Second Law derived via Jensen's inequality from
    `feedback_jarzynski_efficacy` (holding unconditionally, including for projective
    measurements with `γ < 1`). -/
theorem feedback_trajectory_work_bound [Nonempty M] {bath : ThermalBath}
    (P : FeedbackProtocol Ω M bath n) :
    P.expect P.workExt ≤
      -(∑ m : M, P.outcomeDist.prob m * P.deltaF m) + bath.kT * mutualInfo P.jointDist := by
  have hj := ConvexOn.map_sum_le convexOn_exp (t := Finset.univ) (w := P.forward.prob)
    (p := fun xm : Trajectory Ω n × M =>
      -(P.work xm - P.deltaF xm.2) / bath.kT - P.info xm)
    (fun xm _ => P.forward.nonneg xm) P.forward.sum_eq_one (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hj
  obtain ⟨heq, _, hle1⟩ := feedback_jarzynski_efficacy P
  have hexp_le :
      Real.exp (∑ xm : Trajectory Ω n × M,
        P.forward.prob xm * (-(P.work xm - P.deltaF xm.2) / bath.kT - P.info xm)) ≤
        Real.exp 0 := by
    rw [Real.exp_zero]
    exact hj.trans (heq.trans_le hle1)
  have hlin := Real.exp_le_exp.mp hexp_le
  have hmean :
      (∑ xm : Trajectory Ω n × M,
        P.forward.prob xm * (-(P.work xm - P.deltaF xm.2) / bath.kT - P.info xm)) =
        (P.expect P.workExt + P.expect (fun xm => P.deltaF xm.2)) / bath.kT -
          P.expect P.info := by
    unfold FeedbackProtocol.expect FeedbackProtocol.workExt
    have hpt : ∀ xm : Trajectory Ω n × M,
        P.forward.prob xm * (-(P.work xm - P.deltaF xm.2) / bath.kT - P.info xm) =
          (P.forward.prob xm * -P.work xm + P.forward.prob xm * P.deltaF xm.2) / bath.kT -
            P.forward.prob xm * P.info xm := fun xm => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [hmean, P.expect_info_eq_mutualInfo, P.expect_deltaF_eq] at hlin
  have hmul := mul_le_mul_of_nonneg_left
    (show (P.expect P.workExt + ∑ m : M, P.outcomeDist.prob m * P.deltaF m) / bath.kT ≤
        mutualInfo P.jointDist by linarith)
    bath.kT_pos.le
  rw [mul_div_cancel₀ _ bath.kT_pos.ne'] at hmul
  linarith

/-- **Open-loop trajectory bound (`openLoop_protocol_work_bound`)**:
    if the driving protocol `P₀` does not depend on the measurement outcome `m`, then even
    if a measurement was performed (`I(X; M) > 0`), the extractable work reduces to
    `W_ext ≤ -ΔF(P₀)`. -/
theorem openLoop_protocol_work_bound {bath : ThermalBath}
    (P : FeedbackProtocol Ω M bath n) (P₀ : Protocol Ω bath n)
    (hOpen : ∀ m : M, P.protocol m = P₀) :
    P.expect P.workExt ≤ -P₀.deltaF := by
  have hexp : P.expect P.workExt = -P₀.expect P₀.work := by
    unfold FeedbackProtocol.expect FeedbackProtocol.workExt FeedbackProtocol.work
      FeedbackProtocol.forward Protocol.expect
    dsimp only
    rw [Fintype.sum_prod_type]
    simp_rw [hOpen]
    have hrow : ∀ x : Trajectory Ω n,
        (∑ m : M, (P.meas (x 0)).prob m * P₀.forward.prob x * -P₀.work x) =
          -(P₀.forward.prob x * P₀.work x) := by
      intro x
      have hpt : ∀ m : M,
          (P.meas (x 0)).prob m * P₀.forward.prob x * -P₀.work x =
            (P.meas (x 0)).prob m * -(P₀.forward.prob x * P₀.work x) := fun _ => by ring
      simp_rw [hpt, ← Finset.sum_mul, (P.meas (x 0)).sum_eq_one, one_mul]
    simp_rw [hrow, Finset.sum_neg_distrib]
  rw [hexp]
  exact neg_le_neg P₀.second_law_average

end FeedbackJarzynski

/-! ### Section 4: Bridge to `H2Coherent` (`steering_advantage_le_info`) and capacity weakening -/

section H2Bridge

/-- Joint `(W × Code)` distribution induced by a deterministic code readout `read : W → Code`
    on a source state distribution `pW : ProbDist W`. -/
def codeReadoutJoint {W Code : Type*} [Fintype W] [Fintype Code] [DecidableEq Code]
    (pW : ProbDist W) (read : W → Code) : ProbDist (W × Code) :=
  channelJoint pW (fun w => ProbDist.pointMass (read w))

/-- For a deterministic readout `read : W → Code`, the mutual information `I(W; Code)` equals
    the Shannon entropy of the code marginal `S(Code)`. -/
theorem mutualInfo_codeReadoutJoint {W Code : Type*} [Fintype W] [Fintype Code]
    [DecidableEq Code] (pW : ProbDist W) (read : W → Code) :
    mutualInfo (codeReadoutJoint pW read) =
      shannonEntropy (sndMarginal (codeReadoutJoint pW read)) := by
  have hjoint_ent : shannonEntropy (codeReadoutJoint pW read) = shannonEntropy pW := by
    unfold shannonEntropy codeReadoutJoint channelJoint ProbDist.pointMass
    dsimp only
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hite : ∀ c : Code,
        Real.negMulLog (pW.prob w * if c = read w then 1 else 0) =
          if c = read w then Real.negMulLog (pW.prob w) else 0 := by
      intro c
      split_ifs <;> simp
    simp_rw [hite]
    simp
  unfold mutualInfo
  rw [codeReadoutJoint, fstMarginal_channelJoint, ← codeReadoutJoint, hjoint_ent]
  ring

/-- On uniformly drawn histories `H`, the code marginal of `codeReadoutJoint` is exactly
    `Coherence.outputDistribution encode`, so `I(H; Code) = S(outputDistribution encode)`. -/
theorem sndMarginal_codeReadoutJoint_uniform {H Code : Type*}
    [Fintype H] [Nonempty H] [Fintype Code] [DecidableEq Code] (encode : H → Code) :
    sndMarginal (codeReadoutJoint ProbDist.uniform encode) =
      Coherence.outputDistribution encode := by
  ext c
  unfold sndMarginal codeReadoutJoint channelJoint ProbDist.uniform ProbDist.pointMass
    Coherence.outputDistribution
  dsimp only
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hc : encode h = c
  · simp [hc]
  · simp [hc, Ne.symm hc]

/-- Reversible cyclic open-loop replay witness (`E₁ = E₀`, `ΔF = 0`): leaves the equilibrium
    state untouched for every replay code distribution `replayDist`, achieving `W_ext = 0`. -/
def noopReplayProcess {W Code : Type*} [Fintype W] [Nonempty W] [Fintype Code]
    (bath : ThermalBath) (E₀ : W → ℝ) (replayDist : ProbDist Code) :
    FeedbackProcess (X := W) (M := Code) bath :=
  let joint := (gibbs bath E₀).prod replayDist
  { E₀ := E₀
    E₁ := E₀
    joint := joint
    initial_gibbs := fstMarginal_prod (gibbs bath E₀) replayDist
    drive := fun c =>
      { initial := condDist joint c
        final := condDist joint c
        heat := 0
        second_law := by simp [ThermalBath.entropyChange] }
    drive_initial := fun _ => rfl
    workExt := fun _ => 0
    first_law := fun _ => by simp }

@[simp]
theorem noopReplayProcess_meanWorkExt {W Code : Type*} [Fintype W] [Nonempty W] [Fintype Code]
    (bath : ThermalBath) (E₀ : W → ℝ) (replayDist : ProbDist Code) :
    (noopReplayProcess bath E₀ replayDist).meanWorkExt = 0 := by
  simp [FeedbackProcess.meanWorkExt, noopReplayProcess]

/-- **Quantitative H2 Steering Bound (`steering_advantage_le_info`)**:
    for any `Hinge.H2Coherent` system `hc`, any finite whole state space `W`, any closed-loop
    `FeedbackProcess` reading `W` into the `hc.codeBits`-bit code layer, and any open-loop
    replay `FeedbackProcess` on the same Hamiltonian endpoints whose code schedule
    `replayDist` is independent of `W`:
    1. every open-loop replay has `I(whole; code) = 0` and `W_replay ≤ -ΔF` (no advantage
       beyond `-ΔF`),
    2. the closed-loop work advantage beyond the open-loop ceiling `-ΔF` satisfies
       `W_closed - (-ΔF) ≤ k_B T · I(code; whole)` (and `W_closed - W_replay* ≤ k_B T · I`
       against any reversible open-loop replay achieving `W_replay* = -ΔF`),
    3. `k_B T · I(code; whole) ≤ codeBits · k_B T ln 2`. -/
theorem steering_advantage_le_info
    {Cell State Shadow B K W : Type*}
    [PseudoMetricSpace State] [AddCommGroup State] [Module ℝ State]
    [AddCommGroup Shadow] [Module ℝ Shadow] [Module.Finite ℝ Shadow]
    [Fintype B] [Nonempty B] [DecidableEq B]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype W] [Nonempty W]
    {system : Hinge.IntelligentSystem Cell State Shadow}
    (hc : Hinge.H2Coherent system B K)
    (closed replay : FeedbackProcess (X := W) (M := Fin hc.codeBits → Bool) hc.bath)
    (hE₀ : replay.E₀ = closed.E₀) (hE₁ : replay.E₁ = closed.E₁)
    (replayDist : ProbDist (Fin hc.codeBits → Bool))
    (hReplay : replay.joint = (gibbs hc.bath replay.E₀).prod replayDist) :
    let codeWholeJoint := closed.joint.mapEquiv (Equiv.prodComm W (Fin hc.codeBits → Bool))
    mutualInfo replay.joint = 0 ∧
      replay.meanWorkExt ≤ -closed.deltaF ∧
      closed.meanWorkExt - (-closed.deltaF) ≤ hc.bath.kT * mutualInfo codeWholeJoint ∧
      hc.bath.kT * mutualInfo codeWholeJoint ≤
        (hc.codeBits : ℝ) * (hc.bath.kT * Real.log 2) := by
  dsimp only
  have hI0 : mutualInfo replay.joint = 0 := by
    rw [hReplay, mutualInfo_prod]
  have hdF : replay.deltaF = closed.deltaF := by
    simp [FeedbackProcess.deltaF, hE₀, hE₁]
  have hrep : replay.meanWorkExt ≤ -closed.deltaF := by
    rw [← hdF]
    exact openLoop_work_bound replay hI0
  have hclosed := feedback_work_bound closed
  rw [← mutualInfo_symm closed.joint] at hclosed
  have hbits := mul_le_mul_of_nonneg_left (mutualInfo_le_codeBits closed.joint) hc.bath.kT_pos.le
  rw [← mutualInfo_symm closed.joint] at hbits
  refine ⟨hI0, hrep, by linarith, by linarith⟩

/-- Code-steered thermal compression cycle mapping uniformly drawn histories `H` into a
    coherent interior `B` (resetting `H` to `blankH`) conditioned on a code register `Code`.
    Generalizes `Coherence.EncodingProcess` to closed-loop code-conditioned compression. -/
structure SteeredCompressionCycle (B : Type*) [Fintype B] [DecidableEq B]
    {H Code : Type*} [Fintype H] [Nonempty H] [DecidableEq H] [Fintype Code]
    (bath : ThermalBath) where
  /-- Joint `(Code × H)` law of the code register and incoming uniform history. -/
  joint : ProbDist (Code × H)
  /-- Incoming perturbation histories are uniformly distributed. -/
  history_uniform : sndMarginal joint = ProbDist.uniform
  /-- Reference blank history state after compression. -/
  blankH : H
  /-- Initial blank interior state before compression. -/
  blankB : B
  /-- Per-codeword thermal compression process on `H × B`. -/
  compress : Code → ThermodynamicProcess (Ω := H × B) bath
  /-- Codeword `w` compresses the conditional history law `p(h | w)` paired with `blankB`. -/
  compress_initial : ∀ w : Code,
    (compress w).initial =
      (condDist (joint.mapEquiv (Equiv.prodComm Code H)) w).prod (ProbDist.pointMass blankB)
  /-- Final distribution left on the interior `B` after codeword `w`'s compression. -/
  outDist : Code → ProbDist B
  /-- After compression, `H` is reset to `blankH` and `B` holds `outDist w`. -/
  compress_final : ∀ w : Code,
    (compress w).final = (ProbDist.pointMass blankH).prod (outDist w)

namespace SteeredCompressionCycle

variable {B H Code : Type*} [Fintype B] [DecidableEq B]
variable [Fintype H] [Nonempty H] [DecidableEq H] [Fintype Code]
variable {bath : ThermalBath} (C : SteeredCompressionCycle B (H := H) (Code := Code) bath)

/-- Expected Landauer heat `⟨Q⟩ = ∑ w, p_Code(w) Q(w)` dissipated per compression cycle. -/
def meanHeat : ℝ :=
  ∑ w : Code, (fstMarginal C.joint).prob w * (C.compress w).heat

/-- Minimum unsteered (open-loop) Landauer erasure floor `k_B T (ln |H| - ln |B|)`. -/
def openLoopMinHeat (B H : Type*) [Fintype B] [Fintype H] (bath : ThermalBath) : ℝ :=
  bath.kT * (Real.log (Fintype.card H : ℝ) - Real.log (Fintype.card B : ℝ))

/-- Lower bound on expected heat of any code-steered compression cycle:
    `k_B T (ln |H| - ln |B|) - k_B T · I(Code; H) ≤ ⟨Q⟩`. -/
theorem meanHeat_ge :
    openLoopMinHeat B H bath - bath.kT * mutualInfo C.joint ≤ C.meanHeat := by
  let swapped := C.joint.mapEquiv (Equiv.prodComm Code H)
  have hB_nonempty : Nonempty B := ⟨C.blankB⟩
  have hper : ∀ w : Code,
      (sndMarginal swapped).prob w *
          (bath.kT * (shannonEntropy (condDist swapped w) - Real.log (Fintype.card B : ℝ))) ≤
        (fstMarginal C.joint).prob w * (C.compress w).heat := by
    intro w
    have h2 := heat_ge_of_second_law (C.compress w)
    rw [C.compress_initial w, C.compress_final w,
      shannonEntropy_prod, shannonEntropy_pointMass C.blankB, add_zero,
      shannonEntropy_prod, shannonEntropy_pointMass C.blankH, zero_add] at h2
    have hcard := shannonEntropy_le_log_card (C.outDist w)
    have hlo : bath.kT * (shannonEntropy (condDist swapped w) - Real.log (Fintype.card B : ℝ)) ≤
        (C.compress w).heat :=
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hcard _) bath.kT_pos.le).trans h2
    rw [sndMarginal_swap]
    exact mul_le_mul_of_nonneg_left hlo ((fstMarginal C.joint).nonneg w)
  have hsum := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hper w
  have hlhs :
      (∑ w : Code, (sndMarginal swapped).prob w *
          (bath.kT * (shannonEntropy (condDist swapped w) - Real.log (Fintype.card B : ℝ)))) =
        openLoopMinHeat B H bath - bath.kT * mutualInfo C.joint := by
    have hpt : ∀ w : Code,
        (sndMarginal swapped).prob w *
          (bath.kT * (shannonEntropy (condDist swapped w) - Real.log (Fintype.card B : ℝ))) =
        bath.kT * ((sndMarginal swapped).prob w * shannonEntropy (condDist swapped w)) -
          (sndMarginal swapped).prob w * (bath.kT * Real.log (Fintype.card B : ℝ)) :=
      fun _ => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      (sndMarginal swapped).sum_eq_one, one_mul]
    have hcond := mutualInfo_eq_sub_condEntropy swapped
    have hfst : fstMarginal swapped = ProbDist.uniform := by
      rw [fstMarginal_swap]
      exact C.history_uniform
    rw [hfst, shannonEntropy_uniform, mutualInfo_symm] at hcond
    unfold openLoopMinHeat
    rw [hcond]
    ring
  rw [hlhs] at hsum
  exact hsum

end SteeredCompressionCycle

/-- **Avoided Landauer Heat Bound for `H2Coherent` (`steering_avoided_heat_le_info`)**:
    for any `Hinge.H2Coherent` system `hc` and horizon `T`, comparing a closed-loop
    `SteeredCompressionCycle` on `History K T → B` against any open-loop replay
    `SteeredCompressionCycle` (`replay.joint = replayDist.prod ProbDist.uniform`):
    1. every open-loop replay has `I(code; history) = 0` and pays at least the unsteered
       capacity-deficit heat `Q_open,min = k_B T (ln |K|^T - ln |B|)`,
    2. the heat avoided by closed-loop steering below `Q_open,min` is at most
       `k_B T · I(code; history)` (and at most `codeBits · k_B T ln 2`). -/
theorem steering_avoided_heat_le_info
    {Cell State Shadow B K : Type*}
    [PseudoMetricSpace State] [AddCommGroup State] [Module ℝ State]
    [AddCommGroup Shadow] [Module ℝ Shadow] [Module.Finite ℝ Shadow]
    [Fintype B] [Nonempty B] [DecidableEq B]
    [Fintype K] [Nonempty K] [DecidableEq K]
    {system : Hinge.IntelligentSystem Cell State Shadow}
    (hc : Hinge.H2Coherent system B K) (T : ℕ)
    (closed replay : SteeredCompressionCycle B
      (H := Coherence.History K T) (Code := Fin hc.codeBits → Bool) hc.bath)
    (replayDist : ProbDist (Fin hc.codeBits → Bool))
    (hReplay : replay.joint = replayDist.prod ProbDist.uniform) :
    let Qmin := SteeredCompressionCycle.openLoopMinHeat B (Coherence.History K T) hc.bath
    mutualInfo replay.joint = 0 ∧
      Qmin ≤ replay.meanHeat ∧
      Qmin - closed.meanHeat ≤ hc.bath.kT * mutualInfo closed.joint ∧
      hc.bath.kT * mutualInfo closed.joint ≤
        (hc.codeBits : ℝ) * (hc.bath.kT * Real.log 2) := by
  dsimp only
  have hI0 : mutualInfo replay.joint = 0 := by
    rw [hReplay, mutualInfo_prod]
  have hrep := replay.meanHeat_ge
  rw [hI0, mul_zero, sub_zero] at hrep
  have hclosed := closed.meanHeat_ge
  have hbits_swap :=
    mutualInfo_le_codeBits (closed.joint.mapEquiv (Equiv.prodComm _ (Coherence.History K T)))
  rw [mutualInfo_symm] at hbits_swap
  have hbits := mul_le_mul_of_nonneg_left hbits_swap hc.bath.kT_pos.le
  refine ⟨hI0, hrep, by linarith, by linarith⟩

/-- **Why lossless zero-heat steering requires capacity (`lossless_steering_requires_info_capacity`)**:
    if a code-steered cycle on `H2Coherent` achieves nonpositive erasure heat (`⟨Q⟩ ≤ 0`, in
    particular `⟨Q⟩ = 0` for lossless absorption) at `openStep = ⌊log_k |B|⌋ + 1`, then
    Sagawa–Ueda forces `ln(|K|^openStep / |B|) ≤ I(code; history) ≤ codeBits · ln 2`, and
    therefore `|K|^openStep ≤ |B| * 2^codeBits`. -/
theorem lossless_steering_requires_info_capacity
    {Cell State Shadow B K : Type*}
    [PseudoMetricSpace State] [AddCommGroup State] [Module ℝ State]
    [AddCommGroup Shadow] [Module ℝ Shadow] [Module.Finite ℝ Shadow]
    [Fintype B] [Nonempty B] [DecidableEq B]
    [Fintype K] [Nonempty K] [DecidableEq K]
    {system : Hinge.IntelligentSystem Cell State Shadow}
    (hc : Hinge.H2Coherent system B K)
    (closed : SteeredCompressionCycle B
      (H := Coherence.History K (CodeOrigin.overflowStep (Fintype.card K) (Fintype.card B)))
      (Code := Fin hc.codeBits → Bool) hc.bath)
    (hZeroHeat : closed.meanHeat ≤ 0) :
    let openStep := CodeOrigin.overflowStep (Fintype.card K) (Fintype.card B)
    Real.log ((Fintype.card K : ℝ) ^ openStep / (Fintype.card B : ℝ)) ≤
        mutualInfo closed.joint ∧
      Fintype.card K ^ openStep ≤ Fintype.card B * 2 ^ hc.codeBits := by
  dsimp only
  let openStep := CodeOrigin.overflowStep (Fintype.card K) (Fintype.card B)
  have hge := closed.meanHeat_ge
  unfold SteeredCompressionCycle.openLoopMinHeat at hge
  rw [Fintype.card_fun, Fintype.card_fin] at hge
  have hBpos : (0 : ℝ) < (Fintype.card B : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hKpos : (0 : ℝ) < ((Fintype.card K : ℝ) ^ openStep) :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  have hkT_ineq :
      hc.bath.kT * Real.log ((Fintype.card K : ℝ) ^ openStep / (Fintype.card B : ℝ)) ≤
        hc.bath.kT * mutualInfo closed.joint := by
    rw [Real.log_div hKpos.ne' hBpos.ne']
    have hge' :
        hc.bath.kT * (Real.log ((Fintype.card K : ℝ) ^ openStep) - Real.log (Fintype.card B : ℝ)) -
          hc.bath.kT * mutualInfo closed.joint ≤ closed.meanHeat := by
      simpa only [Nat.cast_pow] using hge
    linarith
  have hlog_le :
      Real.log ((Fintype.card K : ℝ) ^ openStep / (Fintype.card B : ℝ)) ≤
        mutualInfo closed.joint :=
    le_of_mul_le_mul_left hkT_ineq hc.bath.kT_pos
  have hbits_swap :=
    mutualInfo_le_codeBits (closed.joint.mapEquiv (Equiv.prodComm _ _))
  rw [mutualInfo_symm] at hbits_swap
  have hlog_cap :
      Real.log ((Fintype.card K : ℝ) ^ openStep / (Fintype.card B : ℝ)) ≤
        Real.log ((2 : ℝ) ^ hc.codeBits) := by
    rw [Real.log_pow]
    exact hlog_le.trans hbits_swap
  have hdiv_le :
      (Fintype.card K : ℝ) ^ openStep / (Fintype.card B : ℝ) ≤ (2 : ℝ) ^ hc.codeBits :=
    (Real.log_le_log_iff (div_pos hKpos hBpos) (by positivity)).mp hlog_cap
  have hreal_cap :
      (Fintype.card K : ℝ) ^ openStep ≤ (Fintype.card B : ℝ) * (2 : ℝ) ^ hc.codeBits := by
    have hmul := mul_le_mul_of_nonneg_right hdiv_le hBpos.le
    rw [div_mul_cancel₀ _ hBpos.ne', mul_comm] at hmul
    exact hmul
  exact ⟨hlog_le, by exact_mod_cast hreal_cap⟩

/-- **Weakened Coherent Intelligence Hypothesis (`H2InfoSteered`)**:
    retains `Hinge.H2 system`, sustained expensive coherence, and overflow compression from
    `Hinge.H2Coherent`, while **dropping both strict-steering capacity premises**
    (`steer_absorbs_open_overflow` and `closed_absorbs_open_overflow`, together with their
    combinatorial fields). Positive code entropy at overflow (`code_retains_entropy`)
    already supplies `0 < I(code; history)`, which suffices for strict Sagawa–Ueda
    thermodynamic steering advantage over every open-loop replay. -/
structure H2InfoSteered {Cell State Shadow : Type*}
    [PseudoMetricSpace State] [AddCommGroup State] [Module ℝ State]
    [AddCommGroup Shadow] [Module ℝ Shadow] [Module.Finite ℝ Shadow]
    (system : Hinge.IntelligentSystem Cell State Shadow)
    (B K : Type*) [Fintype B] [Nonempty B] [DecidableEq B]
    [Fintype K] [Nonempty K] [DecidableEq K] extends Hinge.H2 system where
  interiorDim : ℕ
  interiorDim_pos : 0 < interiorDim
  interior_capacity_ge : 2 ^ interiorDim ≤ Fintype.card B
  flowModel : Coherence.FlowModel
  sustainingFlow : ℝ
  sustainingFlow_pos : 0 < sustainingFlow
  flow_sustains_interior : flowModel.flowNeeded interiorDim ≤ sustainingFlow
  sustainingCost : ℕ → ℝ
  sustainingCost_pos : ∀ d, 0 < d → 0 < sustainingCost d
  sustainingCost_strictMono : StrictMono sustainingCost
  cost_le_sustainingFlow : sustainingCost interiorDim ≤ sustainingFlow
  bath : ThermalBath
  shadowRep : Shadow
  codeBits : ℕ
  nontrivial_perturbations : 1 < Fintype.card K
  encode : (T : ℕ) → Coherence.History K T → (Fin codeBits → Bool)
  overflowRun : Coherence.EncodingProcess bath
    (encode (CodeOrigin.overflowStep (Fintype.card K) (Fintype.card B)))
  code_shorter_at_overflow :
    (codeBits : ℝ) <
      (CodeOrigin.overflowStep (Fintype.card K) (Fintype.card B) : ℝ) *
        Real.logb 2 (Fintype.card K : ℝ)
  code_retains_entropy :
    0 < shannonEntropy (Coherence.outputDistribution
      (encode (CodeOrigin.overflowStep (Fintype.card K) (Fintype.card B))))

/-- Forgetful adapter showing `Hinge.H2Coherent` implies `H2InfoSteered`. -/
def toH2InfoSteered
    {Cell State Shadow B K : Type*}
    [PseudoMetricSpace State] [AddCommGroup State] [Module ℝ State]
    [AddCommGroup Shadow] [Module ℝ Shadow] [Module.Finite ℝ Shadow]
    [Fintype B] [Nonempty B] [DecidableEq B]
    [Fintype K] [Nonempty K] [DecidableEq K]
    {system : Hinge.IntelligentSystem Cell State Shadow}
    (hc : Hinge.H2Coherent system B K) : H2InfoSteered system B K where
  toH2 := hc.toH2
  interiorDim := hc.interiorDim
  interiorDim_pos := hc.interiorDim_pos
  interior_capacity_ge := hc.interior_capacity_ge
  flowModel := hc.flowModel
  sustainingFlow := hc.sustainingFlow
  sustainingFlow_pos := hc.sustainingFlow_pos
  flow_sustains_interior := hc.flow_sustains_interior
  sustainingCost := hc.sustainingCost
  sustainingCost_pos := hc.sustainingCost_pos
  sustainingCost_strictMono := hc.sustainingCost_strictMono
  cost_le_sustainingFlow := hc.cost_le_sustainingFlow
  bath := hc.bath
  shadowRep := hc.shadowRep
  codeBits := hc.codeBits
  nontrivial_perturbations := hc.nontrivial_perturbations
  encode := hc.encode
  overflowRun := hc.overflowRun
  code_shorter_at_overflow := hc.code_shorter_at_overflow
  code_retains_entropy := hc.code_retains_entropy

namespace H2InfoSteered

variable {Cell State Shadow B K : Type*}
variable [PseudoMetricSpace State] [AddCommGroup State] [Module ℝ State]
variable [AddCommGroup Shadow] [Module ℝ Shadow] [Module.Finite ℝ Shadow]
variable [Fintype B] [Nonempty B] [DecidableEq B]
variable [Fintype K] [Nonempty K] [DecidableEq K]
variable {system : Hinge.IntelligentSystem Cell State Shadow}

/-- Joint `(History K openStep × Code)` distribution induced by `hs.encode openStep` on
    uniform histories. -/
def overflowJoint (hs : H2InfoSteered system B K) :
    ProbDist (Coherence.History K (CodeOrigin.overflowStep (Fintype.card K) (Fintype.card B)) ×
      (Fin hs.codeBits → Bool)) :=
  codeReadoutJoint ProbDist.uniform
    (hs.encode (CodeOrigin.overflowStep (Fintype.card K) (Fintype.card B)))

/-- Positive code entropy at overflow gives `0 < I(history; code)` without either
    strict-steering capacity premise. -/
theorem overflowJoint_mutualInfo_pos (hs : H2InfoSteered system B K) :
    0 < mutualInfo hs.overflowJoint := by
  unfold overflowJoint
  rw [mutualInfo_codeReadoutJoint, sndMarginal_codeReadoutJoint_uniform]
  exact hs.code_retains_entropy

/-- **Strict thermodynamic steering without capacity premises
    (`H2InfoSteered.closedLoop_strictly_beats_openLoop`)**:
    dropping both `steer_absorbs_open_overflow` and `closed_absorbs_open_overflow`, there is
    an explicit closed-loop `FeedbackProcess` driven by `hs.encode openStep` on flat
    endpoint Hamiltonians (`E₀ = E₁ = 0`, `ΔF = 0`) that extracts work
    `k_B T · I(code; history) > 0`, strictly exceeding **every** open-loop replay
    `FeedbackProcess` (`mutualInfo replay.joint = 0`, hence `W_replay ≤ 0`). -/
theorem closedLoop_strictly_beats_openLoop (hs : H2InfoSteered system B K) :
    let openStep := CodeOrigin.overflowStep (Fintype.card K) (Fintype.card B)
    ∃ closed : FeedbackProcess
        (X := Coherence.History K openStep) (M := Fin hs.codeBits → Bool) hs.bath,
      closed.E₀ = 0 ∧ closed.E₁ = 0 ∧
      closed.joint = hs.overflowJoint ∧
      closed.meanWorkExt = hs.bath.kT * mutualInfo hs.overflowJoint ∧
      0 < closed.meanWorkExt ∧
      ∀ replay : FeedbackProcess
          (X := Coherence.History K openStep) (M := Fin hs.codeBits → Bool) hs.bath,
        replay.E₀ = 0 → replay.E₁ = 0 → mutualInfo replay.joint = 0 →
          replay.meanWorkExt ≤ 0 ∧ replay.meanWorkExt < closed.meanWorkExt := by
  dsimp only
  set openStep := CodeOrigin.overflowStep (Fintype.card K) (Fintype.card B)
  let meas : Coherence.History K openStep → ProbDist (Fin hs.codeBits → Bool) :=
    fun h => ProbDist.pointMass (hs.encode openStep h)
  let base := idealFeedbackProcess hs.bath (0 : Coherence.History K openStep → ℝ) 0 meas
  have hgibbs0 : gibbs hs.bath (0 : Coherence.History K openStep → ℝ) = ProbDist.uniform := by
    ext h
    unfold gibbs partition boltzmann ProbDist.uniform
    dsimp only
    simp [Finset.sum_const, nsmul_eq_mul, div_eq_inv_mul]
  have hjoint : base.joint = hs.overflowJoint := by
    change channelJoint (gibbs hs.bath 0) meas = codeReadoutJoint ProbDist.uniform _
    rw [hgibbs0]
    rfl
  have hdF0 : base.deltaF = 0 := by
    simp [FeedbackProcess.deltaF, base, idealFeedbackProcess]
  have hwork : base.meanWorkExt = hs.bath.kT * mutualInfo hs.overflowJoint := by
    have h := idealFeedbackProcess_meanWorkExt hs.bath
      (0 : Coherence.History K openStep → ℝ) 0 meas
    change base.meanWorkExt = -base.deltaF + hs.bath.kT * mutualInfo base.joint at h
    rw [hdF0, neg_zero, zero_add, hjoint] at h
    exact h
  have hpos : 0 < base.meanWorkExt := by
    rw [hwork]
    exact mul_pos hs.bath.kT_pos hs.overflowJoint_mutualInfo_pos
  refine ⟨base, rfl, rfl, hjoint, hwork, hpos, fun replay hE₀ hE₁ hOpen => ?_⟩
  have hrdF : replay.deltaF = 0 := by
    simp [FeedbackProcess.deltaF, hE₀, hE₁]
  have hrle : replay.meanWorkExt ≤ 0 := by
    have h := openLoop_work_bound replay hOpen
    rwa [hrdF, neg_zero] at h
  exact ⟨hrle, hrle.trans_lt hpos⟩

end H2InfoSteered

/-- One-bit encoder on `History (Fin 3) T` recording whether the latest perturbation is `0`. -/
def ternaryBitEncode : (T : ℕ) → Coherence.History (Fin 3) T → (Fin 1 → Bool)
  | 0, _ => fun _ => false
  | _ + 1, h => fun _ => decide ((h 0).val = 0)

private theorem ternary_overflowStep :
    CodeOrigin.overflowStep (Fintype.card (Fin 3)) (Fintype.card (Fin 3)) = 2 := by
  decide

/-- **Strictness of the capacity weakening (`smallCode_no_lossless_steering_yet_infoSteered`)**:
    on `B = Fin 3`, `K = Fin 3`, with a `1`-bit code (`codeBits = 1`), `openStep = 2`:
    1. **Neither** strict-steering capacity premise of `Hinge.H2Coherent` can hold:
       every nontrivial `steer` has `k_steered ^ 2 ≥ 2 ^ 2 = 4 > 3 = |B|` (refuting
       `steer_absorbs_open_overflow`), and every `feedback` loop maps `3 ^ 2 = 9` histories
       into `|B| * 2 ^ 1 = 6` states at `shadowRep` (refuting `closed_absorbs_open_overflow`).
    2. **Yet** `H2InfoSteered` is inhabited at `codeBits = 1` for every `Re > 0`, so its
       closed-loop Sagawa–Ueda cycle strictly beats every open-loop replay. -/
theorem smallCode_no_lossless_steering_yet_infoSteered (Re : ℝ) (hRe : 0 < Re) :
    let openStep := CodeOrigin.overflowStep (Fintype.card (Fin 3)) (Fintype.card (Fin 3))
    (∀ steer : (Fin 1 → Bool) → Fin 3 → Fin 3,
      (∀ w, 1 < (CodeOrigin.steeredPerturbations steer w).card) →
        ¬ ∃ w, (CodeOrigin.steeredPerturbations steer w).card ^ openStep ≤ Fintype.card (Fin 3)) ∧
    (∀ (feedback : CodeOrigin.FeedbackLoop ℝ (Fin 3) (Fin 3) (Fin 1 → Bool))
        (shadowRep : ℝ),
      (∀ w u s, (feedback.wholeStep w u s).1 = shadowRep) →
        ¬ ∃ s₀ w₀, s₀.1 = shadowRep ∧
          Function.Injective (feedback.closedRun s₀ w₀ openStep)) ∧
    ∃ hs : H2InfoSteered (Hinge.witnessIntelligence Re hRe) (Fin 3) (Fin 3),
      hs.codeBits = 1 ∧ 0 < mutualInfo hs.overflowJoint := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [ternary_overflowStep]
    rintro steer hnt ⟨w, hle⟩
    have h2 : 2 ≤ (CodeOrigin.steeredPerturbations steer w).card := hnt w
    have h4 : 4 ≤ (CodeOrigin.steeredPerturbations steer w).card ^ 2 :=
      Nat.pow_le_pow_left h2 2
    have h3 : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
    omega
  · rw [ternary_overflowStep]
    rintro feedback shadowRep hcoh ⟨s₀, w₀, hs₀, hinj⟩
    let proj : Coherence.History (Fin 3) 2 → Fin 3 × (Fin 1 → Bool) :=
      fun h => ((feedback.closedRun s₀ w₀ 2 h).1.2, (feedback.closedRun s₀ w₀ 2 h).2)
    have hproj_inj : Function.Injective proj := by
      intro h₁ h₂ heq
      apply hinj
      rcases Prod.mk.inj heq with ⟨hfst, hsnd⟩
      exact Prod.ext (Prod.ext
        ((feedback.closedRun_shadow hs₀ hcoh w₀ 2 h₁).trans
          (feedback.closedRun_shadow hs₀ hcoh w₀ 2 h₂).symm)
        hfst) hsnd
    have hcard := Fintype.card_le_of_injective proj hproj_inj
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at hcard
    omega
  · have hretains :
        0 < shannonEntropy (Coherence.outputDistribution (ternaryBitEncode 2)) := by
      let p := Coherence.outputDistribution (ternaryBitEncode 2)
      let hT : Coherence.History (Fin 3) 2 := fun _ => 0
      let hF : Coherence.History (Fin 3) 2 := fun _ => 1
      have hvalT : ternaryBitEncode 2 hT = (fun _ => true) := rfl
      have hvalF : ternaryBitEncode 2 hF = (fun _ => false) := rfl
      have hpT_pos : 0 < p.prob (fun _ => true) := by
        refine lt_of_lt_of_le (show (0 : ℝ) < (Fintype.card (Coherence.History (Fin 3) 2) : ℝ)⁻¹
          by positivity) ?_
        have hmem := Finset.single_le_sum
          (f := fun h : Coherence.History (Fin 3) 2 =>
            if ternaryBitEncode 2 h = (fun _ => true) then
              (Fintype.card (Coherence.History (Fin 3) 2) : ℝ)⁻¹
            else 0)
          (fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ hT)
        simpa [p, Coherence.outputDistribution, hvalT] using hmem
      have hpF_pos : 0 < p.prob (fun _ => false) := by
        refine lt_of_lt_of_le (show (0 : ℝ) < (Fintype.card (Coherence.History (Fin 3) 2) : ℝ)⁻¹
          by positivity) ?_
        have hmem := Finset.single_le_sum
          (f := fun h : Coherence.History (Fin 3) 2 =>
            if ternaryBitEncode 2 h = (fun _ => false) then
              (Fintype.card (Coherence.History (Fin 3) 2) : ℝ)⁻¹
            else 0)
          (fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ hF)
        simpa [p, Coherence.outputDistribution, hvalF] using hmem
      have hne : (fun _ : Fin 1 => true) ≠ (fun _ : Fin 1 => false) := by
        intro heq
        have := congrFun heq 0
        simp at this
      have hsum_le : p.prob (fun _ => true) + p.prob (fun _ => false) ≤ 1 := by
        rw [← p.sum_eq_one, ← Finset.sum_pair hne]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun w _ _ => p.nonneg w)
      have hpT_lt : p.prob (fun _ => true) < 1 := by linarith
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum
        (f := fun w => Real.negMulLog (p.prob w))
        (fun w _ => Real.negMulLog_nonneg (p.nonneg w) (p.prob_le_one w))
        (Finset.mem_univ (fun _ => true)))
      rw [Real.negMulLog, neg_mul]
      exact neg_pos.mpr (Real.mul_log_neg hpT_pos hpT_lt)
    let hs : H2InfoSteered (Hinge.witnessIntelligence Re hRe) (Fin 3) (Fin 3) :=
      { toH2 := Hinge.witnessIntelligence_h2 Re hRe
        interiorDim := 1
        interiorDim_pos := zero_lt_one
        interior_capacity_ge := by decide
        flowModel := ⟨fun m => (m : ℝ), fun _ _ h => Nat.cast_le.mpr h⟩
        sustainingFlow := 1
        sustainingFlow_pos := zero_lt_one
        flow_sustains_interior := by norm_num
        sustainingCost := fun m => (m : ℝ)
        sustainingCost_pos := fun _ hm => Nat.cast_pos.mpr hm
        sustainingCost_strictMono := fun _ _ h => Nat.cast_lt.mpr h
        cost_le_sustainingFlow := by norm_num
        bath := ⟨1, 1, one_pos, one_pos⟩
        shadowRep := 0
        codeBits := 1
        nontrivial_perturbations := by decide
        encode := ternaryBitEncode
        overflowRun :=
          CodeOrigin.idealEncodingProcess ⟨1, 1, one_pos, one_pos⟩
            (fun _ => 0) (fun _ => false) (ternaryBitEncode _)
        code_shorter_at_overflow := by
          rw [ternary_overflowStep]
          have hcard : (Fintype.card (Fin 3) : ℝ) = 3 := by norm_num
          rw [hcard]
          have hlog3 : 1 < Real.logb 2 3 :=
            (Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)).mpr (by norm_num)
          norm_num
          linarith
        code_retains_entropy := by
          rw [ternary_overflowStep]
          exact hretains }
    exact ⟨hs, rfl, hs.overflowJoint_mutualInfo_pos⟩

end H2Bridge

end

end Unification.FeedbackBound

-- Foundation audit for every theorem proved in Unification.FeedbackBound
#print axioms Unification.FeedbackBound.klDiv_eq_sum_klFun
#print axioms Unification.FeedbackBound.klDiv_nonneg
#print axioms Unification.FeedbackBound.klDiv_eq_zero_iff
#print axioms Unification.FeedbackBound.fstMarginal_prod
#print axioms Unification.FeedbackBound.sndMarginal_prod
#print axioms Unification.FeedbackBound.prob_le_fstMarginal
#print axioms Unification.FeedbackBound.prob_le_sndMarginal
#print axioms Unification.FeedbackBound.prob_eq_zero_of_fstMarginal_eq_zero
#print axioms Unification.FeedbackBound.prob_eq_zero_of_sndMarginal_eq_zero
#print axioms Unification.FeedbackBound.sndMarginal_mul_condDist
#print axioms Unification.FeedbackBound.shannonEntropy_chain_rule
#print axioms Unification.FeedbackBound.mutualInfo_eq_sub_condEntropy
#print axioms Unification.FeedbackBound.mutualInfo_eq_klDiv
#print axioms Unification.FeedbackBound.mutualInfo_eq_expect_pointwise
#print axioms Unification.FeedbackBound.mutualInfo_nonneg
#print axioms Unification.FeedbackBound.mutualInfo_eq_zero_iff
#print axioms Unification.FeedbackBound.mutualInfo_prod
#print axioms Unification.FeedbackBound.fstMarginal_swap
#print axioms Unification.FeedbackBound.sndMarginal_swap
#print axioms Unification.FeedbackBound.mutualInfo_symm
#print axioms Unification.FeedbackBound.shannonEntropy_sndMarginal_le
#print axioms Unification.FeedbackBound.shannonEntropy_fstMarginal_le
#print axioms Unification.FeedbackBound.mutualInfo_le_shannonEntropy_fst
#print axioms Unification.FeedbackBound.mutualInfo_le_shannonEntropy_snd
#print axioms Unification.FeedbackBound.mutualInfo_le_codeBits
#print axioms Unification.FeedbackBound.gibbs_prob_pos
#print axioms Unification.FeedbackBound.noneqFreeEnergy_eq_freeEnergy_add_klDiv
#print axioms Unification.FeedbackBound.freeEnergy_le_noneqFreeEnergy
#print axioms Unification.FeedbackBound.noneqFreeEnergy_gibbs
#print axioms Unification.FeedbackBound.FeedbackProcess.workExt_le_noneqFreeEnergy_drop
#print axioms Unification.FeedbackBound.feedback_work_bound
#print axioms Unification.FeedbackBound.openLoop_work_bound
#print axioms Unification.FeedbackBound.openLoop_prod_work_bound
#print axioms Unification.FeedbackBound.fstMarginal_channelJoint
#print axioms Unification.FeedbackBound.idealFeedbackProcess_meanWorkExt
#print axioms Unification.FeedbackBound.FeedbackProtocol.expect_info_eq_mutualInfo
#print axioms Unification.FeedbackBound.FeedbackProtocol.expect_deltaF_eq
#print axioms Unification.FeedbackBound.feedback_jarzynski_efficacy
#print axioms Unification.FeedbackBound.feedback_jarzynski
#print axioms Unification.FeedbackBound.feedback_trajectory_work_bound
#print axioms Unification.FeedbackBound.openLoop_protocol_work_bound
#print axioms Unification.FeedbackBound.mutualInfo_codeReadoutJoint
#print axioms Unification.FeedbackBound.sndMarginal_codeReadoutJoint_uniform
#print axioms Unification.FeedbackBound.noopReplayProcess_meanWorkExt
#print axioms Unification.FeedbackBound.steering_advantage_le_info
#print axioms Unification.FeedbackBound.SteeredCompressionCycle.meanHeat_ge
#print axioms Unification.FeedbackBound.steering_avoided_heat_le_info
#print axioms Unification.FeedbackBound.lossless_steering_requires_info_capacity
#print axioms Unification.FeedbackBound.H2InfoSteered.overflowJoint_mutualInfo_pos
#print axioms Unification.FeedbackBound.H2InfoSteered.closedLoop_strictly_beats_openLoop
#print axioms Unification.FeedbackBound.smallCode_no_lossless_steering_yet_infoSteered
