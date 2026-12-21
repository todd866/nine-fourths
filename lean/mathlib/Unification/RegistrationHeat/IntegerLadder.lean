import Unification.RegistrationHeat.InfiniteLadder
import Unification.RegistrationHeat.HotSide
import Unification.RegistrationHeat.BoostedDeficit
import Unification.CondensationAxis

/-!
# The integers at the first fold: entropy linear in the charge

Section AR of `docs/REGISTRATION_HEAT.md`. Rung: section AM's ladder states (diagonal, untruncated)
on the levels `n ∈ ℕ+` with energy `log n` (in the oscillators' own unit). By section Y
(`Primes.gasEnergy_factorization`) these are the configurations of the whole prime system, all
primes, unbounded occupations: `Σ_p n_p log p = log n`. Its Gibbs weight is `n^{−β}/ζ(β)`.

**§1. The object.** `logN n = log n`; `partition logN β = gasPartition β` (`partition_logN`, which
is `ζ(β)` on the cold side, `CondensationAxis.partition_eq_zeta`); a ladder state of the integers
at `β` exists exactly when `β > 1` (`partitionSummable_iff`). `intGibbs β`, its mean energy
`meanLog β` and entropy `S_β = β meanLog β + log ζ(β)` (`intGibbs_entropy`). As `β → 1⁺`:
`meanLog β → ∞` (`meanLog_tendsto_atTop`) and `S_β ≥ meanLog β → ∞` (`entropy_tendsto_atTop`).
`meanLog` is continuous on the cold side (`continuousOn_meanLog`).

**§2. Entropy linear in the charge.** Reference `ρ₀ = intGibbs β₀`, `β₀ > 1`. For a state `σ`,
`Q = β₀ (⟨H⟩_σ − ⟨H⟩₀)` (`charge`), `D = relEnt σ ρ₀ = Q − ΔS`. THEOREMS: the Gibbs move to
`β ∈ (1, β₀]` has `D = (β₀ − β) ⟨H⟩_β − log ζ(β) + log ζ(β₀)` (`gibbs_remainder_eq`) and
`D ≤ (1 − 1/β₀) Q + c(β₀)` (`gibbs_remainder_le`); every `Q ≥ 0` is reached by such a move
(`reach`), so `hagedorn_upper`; for every state and every `β' ∈ (1, β₀]`,
`D ≥ (1 − β'/β₀) Q − log ζ(β')` (`remainder_ge`); hence `D/Q → 1 − 1/β₀` along any family with
`Q → ∞` that meets the upper bound (`ratio_tendsto`), no family does better (`ratio_liminf`), and a
remainder `D ≤ rQ + c` at unbounded charge is possible exactly when `1 − 1/β₀ ≤ r`
(`fraction_iff`). The entropy's slope in the energy is exactly `1` (`entropy_slope_tendsto`).

**§3. Every frame; the coupling.** `every_frame_int`: one integer ladder carries every rest frame
with `D_u ≤ (1 − 1/β₀) Q_u + c(β₀)`. `LadderLinkBall.einstein_rescaled`: in each frame
`|(G + λg)(u,u) − 8πG(1 − c') q_u| ≤ (τ + (a/E)|D_u − c' Q_u|)/coef` for every `c'`.
`coupling_tendsto`: along frames with `q → ∞`, the ratio `(G + λg)(u,u)/(8πG q_u)` tends to
`1/β₀` for the entropy-linear family, and exceeds `1/β₀` by at most any `ε` eventually for every
integer-ladder family (`coupling_limsup`).

**§4. The ball (AL).** `not_summable_hot`: no ladder state of the integers at `β ≤ 1`;
`ball_no_state`: none at a ball no larger than the first-fold ball; `inv_ballBeta`: `1/β(ℓ) = ℓ₁/ℓ`;
`ball_coupling`: above `ℓ₁` the fraction is `1 − ℓ₁/ℓ` and the coupling factor `ℓ₁/ℓ` falls with
the ball.

**§5. The links.** `LadderLinkBall.stress_vacuum_of_linear_entropy`: with a finite link sector,
matter whose remainder is at most a fraction `c' < 1` of its signal forces `T ∝ g` from the balance
and `BallModularEnergy` alone. `window_rescaled`: section AN's ten-frame window with the relative
remainder; `abs_remainder_sub_le`: the integers' allowance `Δ`.

**§6. The integers in the ball.** `ballRef_p`: the ball's reference is the integers' Gibbs state at
`β₀ = 2πb/ħ`; `int_ball_stress_vacuum`: integer Gibbs states in every frame force `T ∝ g`.
-/

namespace Unification.RegistrationCore.IntegerLadder

open Filter Topology Matrix
open Unification.Primes Unification.CondensationAxis
open Unification.RegistrationCore.InfiniteLadder
open Unification.RegistrationCore.InfiniteLadder.LadderState

set_option linter.unusedSectionVars false

noncomputable section

/-! ## §1. The integers as a ladder -/

/-- The energy of level `n`: `log n`, in the oscillators' own unit. -/
def logN (n : ℕ+) : ℝ := Real.log (n : ℝ)

theorem logN_nonneg (n : ℕ+) : 0 ≤ logN n :=
  Real.log_nonneg (by exact_mod_cast n.one_le)

theorem exp_logN (β : ℝ) (n : ℕ+) : Real.exp (-(β * logN n)) = boltzmannWeight β n := by
  rw [boltzmannWeight, gasEnergy_factorization, logN, neg_mul]

theorem weight_pos (β : ℝ) (n : ℕ+) : 0 < boltzmannWeight β n := by
  rw [← exp_logN]; exact Real.exp_pos _

theorem weight_le_one {β : ℝ} (hβ : 0 ≤ β) (n : ℕ+) : boltzmannWeight β n ≤ 1 := by
  rw [← exp_logN, Real.exp_le_one_iff, neg_nonpos]
  exact mul_nonneg hβ (logN_nonneg n)

theorem weight_anti {β β' : ℝ} (h : β' ≤ β) (n : ℕ+) :
    boltzmannWeight β n ≤ boltzmannWeight β' n := by
  rw [← exp_logN, ← exp_logN, Real.exp_le_exp, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right h (logN_nonneg n)

/-- **THEOREM**. The partition function of the integer ladder is the prime gas's, `ζ(β)` on the
cold side. -/
theorem partition_logN (β : ℝ) : partition logN β = gasPartition β := by
  unfold partition gasPartition
  exact tsum_congr fun n => exp_logN β n

/-- **THEOREM** (the first fold as existence). The integers carry a ladder state at `β`, i.e. the
series `Σ n^{−β}` converges, exactly when `β > 1`. -/
theorem partitionSummable_iff (β : ℝ) : PartitionSummable logN β ↔ 1 < β := by
  unfold PartitionSummable
  simp only [exp_logN]
  exact partition_summable_iff β

/-- **THEOREM** (no ladder state on the hot side). For `β ≤ 1`, `Σ n^{−β}` diverges. -/
theorem not_summable_hot {β : ℝ} (hβ : β ≤ 1) : ¬ PartitionSummable logN β := by
  rw [partitionSummable_iff]; linarith

theorem summable_weight {β : ℝ} (hβ : 1 < β) : Summable (boltzmannWeight β) :=
  (partition_summable_iff β).2 hβ

theorem summable_weight_log {β : ℝ} (hβ : 1 < β) :
    Summable fun n => boltzmannWeight β n * logN n := by
  set ε := (β - 1) / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  have hs := summable_weight (β := β - ε) (by simp only [ε]; linarith)
  refine (hs.div_const ε).of_nonneg_of_le (fun n => mul_nonneg (weight_pos β n).le
    (logN_nonneg n)) fun n => ?_
  have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
  have hl : logN n ≤ (n : ℝ) ^ ε / ε := Real.log_le_rpow_div hn.le hε
  rw [boltzmannWeight_eq_rpow, boltzmannWeight_eq_rpow]
  calc (n : ℝ) ^ (-β) * logN n ≤ (n : ℝ) ^ (-β) * ((n : ℝ) ^ ε / ε) :=
        mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg hn.le _)
    _ = (n : ℝ) ^ (-(β - ε)) / ε := by
        rw [mul_div_assoc', ← Real.rpow_add hn]; ring_nf

theorem one_lt_zeta {β : ℝ} (hβ : 1 < β) : 1 < gasPartition β := gasPartition_gt_one hβ

theorem zeta_pos {β : ℝ} (hβ : 1 < β) : 0 < gasPartition β := by
  linarith [one_lt_zeta hβ]

theorem log_zeta_nonneg {β : ℝ} (hβ : 1 < β) : 0 ≤ Real.log (gasPartition β) :=
  Real.log_nonneg (one_lt_zeta hβ).le

/-- The Gibbs state of the integers at `β > 1`: weight `n^{−β}/ζ(β)`. -/
def intGibbs (β : ℝ) (hβ : 1 < β) : LadderState ℕ+ :=
  gibbs logN β ((partitionSummable_iff β).2 hβ)

theorem intGibbs_p {β : ℝ} (hβ : 1 < β) (n : ℕ+) :
    (intGibbs β hβ).p n = boltzmannWeight β n / gasPartition β := by
  change Real.exp (-(β * logN n)) / partition logN β = _
  rw [exp_logN, partition_logN]

/-- The mean energy `Σ log n · n^{−β} / ζ(β)`, as a function of `β` (`= −ζ'/ζ` on the cold side,
COMPARISON). -/
def meanLog (β : ℝ) : ℝ := (∑' n, boltzmannWeight β n * logN n) / gasPartition β

theorem hasSum_intGibbs_energy {β : ℝ} (hβ : 1 < β) :
    HasSum (fun n => (intGibbs β hβ).p n * logN n) (meanLog β) := by
  have := (summable_weight_log hβ).hasSum.div_const (gasPartition β)
  refine this.congr_fun fun n => ?_
  rw [intGibbs_p]; ring

theorem intGibbs_finiteEnergy {β : ℝ} (hβ : 1 < β) : (intGibbs β hβ).FiniteEnergy logN :=
  (hasSum_intGibbs_energy hβ).summable

theorem intGibbs_energy {β : ℝ} (hβ : 1 < β) : (intGibbs β hβ).energy logN = meanLog β :=
  (hasSum_intGibbs_energy hβ).tsum_eq

theorem meanLog_nonneg {β : ℝ} (hβ : 1 < β) : 0 ≤ meanLog β := by
  rw [← intGibbs_energy hβ]
  exact tsum_nonneg fun n => mul_nonneg ((intGibbs β hβ).nonneg n) (logN_nonneg n)

theorem intGibbs_finiteEntropy {β : ℝ} (hβ : 1 < β) : (intGibbs β hβ).FiniteEntropy :=
  gibbs_finiteEntropy _ (intGibbs_finiteEnergy hβ)

/-- **THEOREM**. The entropy of the integers at `β > 1`: `S_β = β ⟨H⟩_β + log ζ(β)`. -/
theorem intGibbs_entropy {β : ℝ} (hβ : 1 < β) :
    (intGibbs β hβ).entropy = β * meanLog β + Real.log (gasPartition β) := by
  have := gibbs_entropy ((partitionSummable_iff β).2 hβ) (intGibbs_finiteEnergy hβ)
  rw [← partition_logN, ← intGibbs_energy hβ]
  exact this

/-- **THEOREM**. On the cold side the entropy is at least the mean energy. -/
theorem meanLog_le_entropy {β : ℝ} (hβ : 1 < β) : meanLog β ≤ (intGibbs β hβ).entropy := by
  rw [intGibbs_entropy hβ]
  have := meanLog_nonneg hβ
  have := log_zeta_nonneg hβ
  nlinarith

/-- The levels `1, …, M` carry weight at most `M/ζ(β)`; the rest have energy at least `log(M+1)`.
So `⟨H⟩_β ≥ log(M + 1) (1 − M/ζ(β))`. -/
theorem meanLog_ge {β : ℝ} (hβ : 1 < β) (M : ℕ+) :
    Real.log ((M : ℝ) + 1) * (1 - (M : ℝ) / gasPartition β) ≤ meanLog β := by
  set σ := intGibbs β hβ
  set c := Real.log ((M : ℝ) + 1)
  set s : Finset ℕ+ := Finset.Icc 1 M
  have hM0 : (0 : ℝ) ≤ M := by positivity
  have hc : 0 ≤ c := Real.log_nonneg (by linarith)
  let f : ℕ+ → ℝ := fun n => if n ∈ s then σ.p n else 0
  have hf : HasSum f (∑ n ∈ s, σ.p n) := by
    have h1 : HasSum f (∑ n ∈ s, f n) := hasSum_sum_of_ne_finset_zero fun n hn => by simp [f, hn]
    have h2 : ∑ n ∈ s, f n = ∑ n ∈ s, σ.p n := Finset.sum_congr rfl fun n hn => by simp [f, hn]
    rwa [h2] at h1
  have hsum : ∑ n ∈ s, σ.p n ≤ (M : ℝ) / gasPartition β := by
    have hZ := zeta_pos hβ
    calc ∑ n ∈ s, σ.p n ≤ ∑ _n ∈ s, 1 / gasPartition β := Finset.sum_le_sum fun n _ => by
          rw [intGibbs_p]; exact div_le_div_of_nonneg_right (weight_le_one (by linarith) n) hZ.le
      _ = (M : ℝ) / gasPartition β := by
          have hk : (M : ℕ) + 1 - ((1 : ℕ+) : ℕ) = (M : ℕ) := by simp
          rw [Finset.sum_const, PNat.card_Icc, nsmul_eq_mul, hk]; ring
  have hle := hasSum_le (f := fun n => c * σ.p n - c * f n) (g := fun n => σ.p n * logN n)
    (fun n => by
      by_cases hn : n ∈ s
      · simp only [f, hn, ite_true, sub_self]
        exact mul_nonneg (σ.nonneg n) (logN_nonneg n)
      · simp only [f, hn, ite_false, mul_zero, sub_zero]
        have hMn : M < n := by
          by_contra h; push_neg at h; exact hn (Finset.mem_Icc.2 ⟨n.one_le, h⟩)
        have : (M : ℝ) + 1 ≤ (n : ℝ) := by
          have : (M : ℕ) + 1 ≤ (n : ℕ) := hMn
          exact_mod_cast this
        have hl : c ≤ logN n := Real.log_le_log (by positivity) this
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hl (σ.nonneg n))
    ((σ.hasSum.mul_left c).sub (hf.mul_left c)) (hasSum_intGibbs_energy hβ)
  rw [mul_one] at hle
  have : c * (∑ n ∈ s, σ.p n) ≤ c * ((M : ℝ) / gasPartition β) :=
    mul_le_mul_of_nonneg_left hsum hc
  linarith

/-- **THEOREM** (the mean energy diverges at the first fold). `⟨H⟩_β → ∞` as `β → 1⁺`. -/
theorem meanLog_tendsto_atTop : Tendsto meanLog (𝓝[>] 1) atTop := by
  refine tendsto_atTop.2 fun K => ?_
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp (2 * |K|))
  set M : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
  have hM : ((M : ℕ+) : ℝ) = (m : ℝ) + 1 := by simp [M]
  have hZ := (tendsto_atTop.1 partition_tendsto_atTop) (2 * (M : ℝ))
  filter_upwards [hZ, self_mem_nhdsWithin] with β hβZ hβ1
  have hβ : 1 < β := hβ1
  have h1 := meanLog_ge hβ M
  have hZp := zeta_pos hβ
  have hfrac : (M : ℝ) / gasPartition β ≤ 1 / 2 := by
    rw [div_le_iff₀ hZp]; linarith
  have hlog : 2 * |K| ≤ Real.log ((M : ℝ) + 1) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    rw [hM]; linarith
  have hc : 0 ≤ Real.log ((M : ℝ) + 1) := by linarith [abs_nonneg K]
  have : Real.log ((M : ℝ) + 1) * (1 / 2) ≤ Real.log ((M : ℝ) + 1) * (1 - (M : ℝ) / gasPartition β) :=
    mul_le_mul_of_nonneg_left (by linarith) hc
  linarith [le_abs_self K]

/-- **THEOREM** (the entropy diverges at the first fold). `S_β → ∞` as `β → 1⁺`. -/
theorem entropy_tendsto_atTop :
    Tendsto (fun β => if h : 1 < β then (intGibbs β h).entropy else 0) (𝓝[>] 1) atTop := by
  refine tendsto_atTop_mono' _ ?_ meanLog_tendsto_atTop
  filter_upwards [self_mem_nhdsWithin] with β hβ
  have hβ : 1 < β := hβ
  simp only [hβ, ↓reduceDIte]; exact meanLog_le_entropy hβ

/-- Continuity of a weighted sum `Σ n^{−β} g(n)` on `[a, ∞)` for `a > 1`, `g ≥ 0`. -/
theorem continuousOn_weighted {a : ℝ} (g : ℕ+ → ℝ) (hg : ∀ n, 0 ≤ g n)
    (hs : Summable fun n => boltzmannWeight a n * g n) :
    ContinuousOn (fun β => ∑' n, boltzmannWeight β n * g n) (Set.Ici a) := by
  refine continuousOn_tsum (u := fun n => boltzmannWeight a n * g n) (fun n => ?_) hs ?_
  · simp only [← exp_logN]
    exact ((Real.continuous_exp.comp ((continuous_id.mul continuous_const).neg)).mul
      continuous_const).continuousOn
  · intro n β hβ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (weight_pos β n).le (hg n))]
    exact mul_le_mul_of_nonneg_right (weight_anti hβ n) (hg n)

/-- **THEOREM**. `⟨H⟩_β` is continuous on `[a, ∞)` for every `a > 1`. -/
theorem continuousOn_meanLog {a : ℝ} (ha : 1 < a) : ContinuousOn meanLog (Set.Ici a) := by
  have h1 := continuousOn_weighted logN logN_nonneg (summable_weight_log ha)
  have h2 := continuousOn_weighted (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
    (by simpa using summable_weight ha)
  simp only [mul_one] at h2
  refine h1.div h2 fun β hβ => ?_
  have hβ : 1 < β := lt_of_lt_of_le ha hβ
  exact (zeta_pos hβ).ne'

/-! ## §2. Entropy linear in the charge -/

section Remainder

variable {β₀ : ℝ} (h₀ : 1 < β₀)
include h₀

/-- The modular energy a state moves from the reference at `β₀`: `Q = β₀ (⟨H⟩_σ − ⟨H⟩₀)`. -/
def charge (β₀ : ℝ) (σ : LadderState ℕ+) : ℝ := β₀ * (σ.energy logN - meanLog β₀)

/-- The constant of the upper bound: `c(β₀) = (β₀ − 1) ⟨H⟩₀ + log ζ(β₀)`. -/
def refConst (β₀ : ℝ) : ℝ := (β₀ - 1) * meanLog β₀ + Real.log (gasPartition β₀)

theorem refConst_nonneg : 0 ≤ refConst β₀ := by
  unfold refConst
  have := meanLog_nonneg h₀; have := log_zeta_nonneg h₀
  have : 0 ≤ (β₀ - 1) * meanLog β₀ := mul_nonneg (by linarith) (meanLog_nonneg h₀)
  linarith

/-- **THEOREM** (the remainder is `Q − ΔS`). For every state of finite entropy and energy,
`D(σ ‖ ρ₀) = Q − (S(σ) − S₀)`. -/
theorem remainder_eq (σ : LadderState ℕ+) (hS : σ.FiniteEntropy) (hE : σ.FiniteEnergy logN) :
    relEnt σ (intGibbs β₀ h₀) = charge β₀ σ - (σ.entropy - (intGibbs β₀ h₀).entropy) := by
  have := first_law ((partitionSummable_iff β₀).2 h₀) (intGibbs_finiteEnergy h₀) σ hS hE
  change σ.entropy - (intGibbs β₀ h₀).entropy =
    β₀ * (σ.energy logN - (intGibbs β₀ h₀).energy logN) - relEnt σ (intGibbs β₀ h₀) at this
  rw [intGibbs_energy] at this
  unfold charge; linarith

theorem remainder_nonneg (σ : LadderState ℕ+) (hS : σ.FiniteEntropy) (hE : σ.FiniteEnergy logN) :
    0 ≤ relEnt σ (intGibbs β₀ h₀) :=
  relEnt_nonneg _ _ (gibbs_faithful _) (summable_relTerm_gibbs _ σ hS hE)

/-- `D(σ ‖ ρ₀) = −S(σ) + β₀ ⟨H⟩_σ + log ζ(β₀)`. -/
theorem relEnt_int (σ : LadderState ℕ+) (hS : σ.FiniteEntropy) (hE : σ.FiniteEnergy logN) :
    relEnt σ (intGibbs β₀ h₀) =
      -σ.entropy + β₀ * σ.energy logN + Real.log (gasPartition β₀) := by
  rw [← partition_logN]; exact relEnt_gibbs _ σ hS hE

/-- **THEOREM** (step 2: the Gibbs move). From `ρ₀ = ρ_{β₀}` to `ρ_β`, `β > 1`:
`D = (β₀ − β) ⟨H⟩_β − log ζ(β) + log ζ(β₀)`. -/
theorem gibbs_remainder_eq {β : ℝ} (hβ : 1 < β) :
    relEnt (intGibbs β hβ) (intGibbs β₀ h₀) =
      (β₀ - β) * meanLog β - Real.log (gasPartition β) + Real.log (gasPartition β₀) := by
  rw [relEnt_int h₀ _ (intGibbs_finiteEntropy hβ) (intGibbs_finiteEnergy hβ), intGibbs_entropy hβ,
    intGibbs_energy hβ]
  ring

theorem gibbs_charge {β : ℝ} (hβ : 1 < β) :
    charge β₀ (intGibbs β hβ) = β₀ * (meanLog β - meanLog β₀) := by
  rw [charge, intGibbs_energy]

/-- **THEOREM** (step 2(a): the remainder is at most the fraction `1 − 1/β₀` of the signal). For
every Gibbs move to `β > 1`: `D ≤ (1 − 1/β₀) Q + c(β₀)`, `c(β₀) = (β₀ − 1)⟨H⟩₀ + log ζ(β₀)`. -/
theorem gibbs_remainder_le {β : ℝ} (hβ : 1 < β) :
    relEnt (intGibbs β hβ) (intGibbs β₀ h₀) ≤
      (1 - 1 / β₀) * charge β₀ (intGibbs β hβ) + refConst β₀ := by
  rw [gibbs_remainder_eq h₀ hβ, gibbs_charge h₀, refConst]
  have hm := meanLog_nonneg hβ
  have hl := log_zeta_nonneg hβ
  have e : (1 - 1 / β₀) * (β₀ * (meanLog β - meanLog β₀)) =
      (β₀ - 1) * (meanLog β - meanLog β₀) := by field_simp
  rw [e]
  nlinarith

/-- **THEOREM** (every charge is reached by a Gibbs move). For every `Q ≥ 0` there is
`β ∈ (1, β₀]` with `Q(ρ_β) = Q`. Uses `meanLog_tendsto_atTop` and continuity. -/
theorem reach {Q : ℝ} (hQ : 0 ≤ Q) :
    ∃ β, ∃ hβ : 1 < β, β ≤ β₀ ∧ charge β₀ (intGibbs β hβ) = Q := by
  have hev : ∀ᶠ β in 𝓝[>] 1, meanLog β₀ + Q / β₀ ≤ meanLog β ∧ β ∈ Set.Ioo 1 β₀ :=
    (tendsto_atTop.1 meanLog_tendsto_atTop _).and (Ioo_mem_nhdsGT h₀)
  obtain ⟨β₁, hm1, hb1, hb2⟩ := hev.exists
  have hβ₀ : 0 < β₀ := by linarith
  set f : ℝ → ℝ := fun β => β₀ * (meanLog β - meanLog β₀)
  have hcont : ContinuousOn f (Set.Icc β₁ β₀) :=
    (continuousOn_const.mul ((continuousOn_meanLog hb1).sub continuousOn_const)).mono
      Set.Icc_subset_Ici_self
  have hfa : Q ≤ f β₁ := by
    simp only [f]
    have : Q / β₀ ≤ meanLog β₁ - meanLog β₀ := by linarith
    rw [div_le_iff₀ hβ₀] at this; linarith
  have hfb : f β₀ = 0 := by simp [f]
  obtain ⟨β, ⟨hβa, hβb⟩, hfβ⟩ :=
    intermediate_value_Icc' hb2.le hcont ⟨by rw [hfb]; exact hQ, hfa⟩
  have hβ : 1 < β := lt_of_lt_of_le hb1 hβa
  exact ⟨β, hβ, hβb, by rw [gibbs_charge h₀]; exact hfβ⟩

/-- **THEOREM** (step 2(a), `hagedorn_upper`). For every reference `β₀ > 1` and every `Q ≥ 0` there
is a state of finite entropy and energy moving exactly `Q` with
`0 ≤ D ≤ (1 − 1/β₀) Q + c(β₀)`. -/
theorem hagedorn_upper {Q : ℝ} (hQ : 0 ≤ Q) :
    ∃ σ : LadderState ℕ+, σ.FiniteEntropy ∧ σ.FiniteEnergy logN ∧ charge β₀ σ = Q ∧
      0 ≤ relEnt σ (intGibbs β₀ h₀) ∧
      relEnt σ (intGibbs β₀ h₀) ≤ (1 - 1 / β₀) * Q + refConst β₀ := by
  obtain ⟨β, hβ, -, hQβ⟩ := reach h₀ hQ
  refine ⟨intGibbs β hβ, intGibbs_finiteEntropy hβ, intGibbs_finiteEnergy hβ, hQβ,
    remainder_nonneg h₀ _ (intGibbs_finiteEntropy hβ) (intGibbs_finiteEnergy hβ), ?_⟩
  rw [← hQβ]; exact gibbs_remainder_le h₀ hβ

/-- **THEOREM** (step 2(b): the fraction cannot be beaten). For every state of finite entropy and
energy and every `1 < β' ≤ β₀`: `D ≥ (1 − β'/β₀) Q − log ζ(β')`. (AH's `entropy_le_hotter` on the
integer ladder.) -/
theorem remainder_ge (σ : LadderState ℕ+) (hS : σ.FiniteEntropy) (hE : σ.FiniteEnergy logN)
    {β' : ℝ} (h1 : 1 < β') (h2 : β' ≤ β₀) :
    (1 - β' / β₀) * charge β₀ σ - Real.log (gasPartition β') ≤ relEnt σ (intGibbs β₀ h₀) := by
  have hv := entropy_le_gibbs ((partitionSummable_iff β').2 h1) σ hS hE
  rw [partition_logN] at hv
  rw [relEnt_int h₀ σ hS hE, charge]
  have hm := meanLog_nonneg h₀
  have hl := log_zeta_nonneg h₀
  have hβ₀ : 0 < β₀ := by linarith
  have e : (1 - β' / β₀) * (β₀ * (σ.energy logN - meanLog β₀)) =
      (β₀ - β') * σ.energy logN - (β₀ - β') * meanLog β₀ := by field_simp
  rw [e]
  have : 0 ≤ (β₀ - β') * meanLog β₀ := mul_nonneg (by linarith) hm
  linarith

/-- The `ΔS` form of `remainder_ge`: `ΔS ≤ (β'/β₀) Q + log ζ(β')`: each nat of modular energy
buys at most `β'/β₀` nats of entropy, `β'` as close to `1` as wished. -/
theorem entropy_gain_le (σ : LadderState ℕ+) (hS : σ.FiniteEntropy) (hE : σ.FiniteEnergy logN)
    {β' : ℝ} (h1 : 1 < β') (h2 : β' ≤ β₀) :
    σ.entropy - (intGibbs β₀ h₀).entropy ≤
      β' / β₀ * charge β₀ σ + Real.log (gasPartition β') := by
  have h := remainder_ge h₀ σ hS hE h1 h2
  rw [remainder_eq h₀ σ hS hE] at h
  linarith

end Remainder

/-! ### The ratio `D/Q` -/

section Ratio

/-- A real lemma: if `Q → ∞` and for every `a < c` there is an allowance `L` with
`D ≥ a' Q − L` for some `a' > a`, then eventually `D/Q > a`. Packaged for the integer ladder
below. -/
theorem eventually_ratio_gt {α : Type*} {l : Filter α} {D Q : α → ℝ}
    (hQ : Tendsto Q l atTop) {a a' L : ℝ} (ha : a < a') (hD : ∀ x, a' * Q x - L ≤ D x) :
    ∀ᶠ x in l, a < D x / Q x := by
  have hpos := hQ.eventually_gt_atTop (max 0 (L / (a' - a)))
  filter_upwards [hpos] with x hx
  have hQ0 : 0 < Q x := lt_of_le_of_lt (le_max_left _ _) hx
  have hQL : L / (a' - a) < Q x := lt_of_le_of_lt (le_max_right _ _) hx
  rw [lt_div_iff₀ hQ0]
  rw [div_lt_iff₀ (by linarith)] at hQL
  linarith [hD x]

theorem eventually_ratio_lt {α : Type*} {l : Filter α} {D Q : α → ℝ}
    (hQ : Tendsto Q l atTop) {b c C : ℝ} (hb : c < b) (hD : ∀ x, D x ≤ c * Q x + C) :
    ∀ᶠ x in l, D x / Q x < b := by
  have hpos := hQ.eventually_gt_atTop (max 0 (C / (b - c)))
  filter_upwards [hpos] with x hx
  have hQ0 : 0 < Q x := lt_of_le_of_lt (le_max_left _ _) hx
  have hQC : C / (b - c) < Q x := lt_of_le_of_lt (le_max_right _ _) hx
  rw [div_lt_iff₀ hQ0]
  rw [div_lt_iff₀ (by linarith)] at hQC
  linarith [hD x]

variable {β₀ : ℝ} (h₀ : 1 < β₀)
include h₀

/-- For every `a < 1 − 1/β₀` there is `β' ∈ (1, β₀]` with `a < 1 − β'/β₀`. -/
theorem exists_beta' {a : ℝ} (ha : a < 1 - 1 / β₀) : ∃ β', 1 < β' ∧ β' ≤ β₀ ∧ a < 1 - β' / β₀ := by
  have hβ₀ : 0 < β₀ := by linarith
  set β' := min β₀ (1 + β₀ * (1 - 1 / β₀ - a) / 2)
  have hgap : 0 < β₀ * (1 - 1 / β₀ - a) := mul_pos hβ₀ (by linarith)
  refine ⟨β', lt_min h₀ (by linarith), min_le_left _ _, ?_⟩
  have hle : β' ≤ 1 + β₀ * (1 - 1 / β₀ - a) / 2 := min_le_right _ _
  have : β' / β₀ ≤ (1 + β₀ * (1 - 1 / β₀ - a) / 2) / β₀ := div_le_div_of_nonneg_right hle hβ₀.le
  have e : (1 + β₀ * (1 - 1 / β₀ - a) / 2) / β₀ = 1 / β₀ + (1 - 1 / β₀ - a) / 2 := by
    field_simp
  linarith

/-- **THEOREM** (no family beats the fraction). Along any family of states of finite entropy and
energy whose charge grows without bound, eventually `D/Q > a` for every `a < 1 − 1/β₀`. -/
theorem ratio_liminf {α : Type*} {l : Filter α} (σ : α → LadderState ℕ+)
    (hS : ∀ x, (σ x).FiniteEntropy) (hE : ∀ x, (σ x).FiniteEnergy logN)
    (hQ : Tendsto (fun x => charge β₀ (σ x)) l atTop) {a : ℝ} (ha : a < 1 - 1 / β₀) :
    ∀ᶠ x in l, a < relEnt (σ x) (intGibbs β₀ h₀) / charge β₀ (σ x) := by
  obtain ⟨β', h1, h2, h3⟩ := exists_beta' h₀ ha
  exact eventually_ratio_gt hQ h3 fun x => remainder_ge h₀ (σ x) (hS x) (hE x) h1 h2

/-- **THEOREM** (step 2: `D/Q → 1 − 1/β₀`). Along any family of states of finite entropy and
energy with `Q → ∞` and `D ≤ (1 − 1/β₀) Q + C` (the Gibbs moves satisfy this with
`C = c(β₀)`, `gibbs_remainder_le`), `D/Q → 1 − 1/β₀`. -/
theorem ratio_tendsto {α : Type*} {l : Filter α} (σ : α → LadderState ℕ+)
    (hS : ∀ x, (σ x).FiniteEntropy) (hE : ∀ x, (σ x).FiniteEnergy logN)
    (hQ : Tendsto (fun x => charge β₀ (σ x)) l atTop) {C : ℝ}
    (hup : ∀ x, relEnt (σ x) (intGibbs β₀ h₀) ≤ (1 - 1 / β₀) * charge β₀ (σ x) + C) :
    Tendsto (fun x => relEnt (σ x) (intGibbs β₀ h₀) / charge β₀ (σ x)) l (𝓝 (1 - 1 / β₀)) :=
  tendsto_order.2 ⟨fun _ ha => ratio_liminf h₀ σ hS hE hQ ha,
    fun _ hb => eventually_ratio_lt hQ hb hup⟩

/-- **THEOREM** (the Gibbs family approaching the fold). As `β → 1⁺`, the Gibbs move's charge
diverges and `D/Q → 1 − 1/β₀`. -/
theorem gibbs_ratio_tendsto :
    Tendsto (fun β => β₀ * (meanLog β - meanLog β₀)) (𝓝[>] 1) atTop ∧
    Tendsto (fun β => ((β₀ - β) * meanLog β - Real.log (gasPartition β) +
        Real.log (gasPartition β₀)) / (β₀ * (meanLog β - meanLog β₀))) (𝓝[>] 1)
      (𝓝 (1 - 1 / β₀)) := by
  have hβ₀ : 0 < β₀ := by linarith
  have hQ : Tendsto (fun β => β₀ * (meanLog β - meanLog β₀)) (𝓝[>] 1) atTop :=
    (tendsto_atTop_add_const_right _ _ meanLog_tendsto_atTop).const_mul_atTop hβ₀
  refine ⟨hQ, ?_⟩
  -- work on the subtype `(1, ∞)` through a family of states
  let σ : ℝ → LadderState ℕ+ := fun β => if h : 1 < β then intGibbs β h else intGibbs β₀ h₀
  have hσ : ∀ β (h : 1 < β), σ β = intGibbs β h := fun β h => by simp [σ, h]
  have hS : ∀ β, (σ β).FiniteEntropy := fun β => by
    by_cases h : 1 < β
    · rw [hσ β h]; exact intGibbs_finiteEntropy h
    · simp only [σ, h, ↓reduceDIte]; exact intGibbs_finiteEntropy h₀
  have hE : ∀ β, (σ β).FiniteEnergy logN := fun β => by
    by_cases h : 1 < β
    · rw [hσ β h]; exact intGibbs_finiteEnergy h
    · simp only [σ, h, ↓reduceDIte]; exact intGibbs_finiteEnergy h₀
  have hQσ : Tendsto (fun β => charge β₀ (σ β)) (𝓝[>] 1) atTop := by
    refine hQ.congr' (eventually_nhdsWithin_of_forall fun β hβ => ?_)
    show _ = charge β₀ (σ β)
    rw [hσ β hβ, gibbs_charge h₀]
  have hup : ∀ β, relEnt (σ β) (intGibbs β₀ h₀) ≤
      (1 - 1 / β₀) * charge β₀ (σ β) + refConst β₀ := fun β => by
    by_cases h : 1 < β
    · rw [hσ β h]; exact gibbs_remainder_le h₀ h
    · simp only [σ, h, ↓reduceDIte]; exact gibbs_remainder_le h₀ h₀
  refine (ratio_tendsto h₀ σ hS hE hQσ hup).congr' (eventually_nhdsWithin_of_forall fun β hβ => ?_)
  rw [hσ β hβ, gibbs_remainder_eq h₀ hβ, gibbs_charge h₀]

/-- **THEOREM** (the entropy is linear in the energy with slope exactly `1`). Along the Gibbs
moves, `ΔS/ΔH → 1` as `β → 1⁺` (`ΔH = Q/β₀` in the oscillators' units). -/
theorem entropy_slope_tendsto :
    Tendsto (fun β => (β * meanLog β + Real.log (gasPartition β) -
        (β₀ * meanLog β₀ + Real.log (gasPartition β₀))) / (meanLog β - meanLog β₀))
      (𝓝[>] 1) (𝓝 1) := by
  have hβ₀ : 0 < β₀ := by linarith
  obtain ⟨hQ, hR⟩ := gibbs_ratio_tendsto h₀
  have hlim : Tendsto (fun β => β₀ * (1 - ((β₀ - β) * meanLog β - Real.log (gasPartition β) +
      Real.log (gasPartition β₀)) / (β₀ * (meanLog β - meanLog β₀)))) (𝓝[>] 1)
      (𝓝 (β₀ * (1 - (1 - 1 / β₀)))) := (tendsto_const_nhds.sub hR).const_mul β₀
  have e : β₀ * (1 - (1 - 1 / β₀)) = 1 := by rw [sub_sub_cancel, mul_one_div_cancel hβ₀.ne']
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [hQ.eventually_gt_atTop 0] with β hβ
  have hd : meanLog β - meanLog β₀ ≠ 0 := by
    intro h; rw [h, mul_zero] at hβ; exact lt_irrefl _ hβ
  field_simp
  ring

/-- **THEOREM** (step 2: which references allow a uniform relative remainder). There is a constant
`c` such that every charge `Q ≥ 0` is moved by a state with `D ≤ r Q + c` **if and only if**
`1 − 1/β₀ ≤ r`. -/
theorem fraction_iff (r : ℝ) :
    (∃ c, ∀ Q, 0 ≤ Q → ∃ σ : LadderState ℕ+, σ.FiniteEntropy ∧ σ.FiniteEnergy logN ∧
      charge β₀ σ = Q ∧ relEnt σ (intGibbs β₀ h₀) ≤ r * Q + c) ↔ 1 - 1 / β₀ ≤ r := by
  constructor
  · rintro ⟨c, hc⟩
    by_contra hr; push_neg at hr
    obtain ⟨β', h1, h2, h3⟩ := exists_beta' h₀ hr
    set g := 1 - β' / β₀ - r
    have hg : 0 < g := by simp only [g]; linarith
    set Q := (c + Real.log (gasPartition β') + 1) / g
    have hlc := log_zeta_nonneg h1
    obtain ⟨σ, hS, hE, hQ, hD⟩ := hc (max Q 0) (le_max_right _ _)
    have hlow := remainder_ge h₀ σ hS hE h1 h2
    rw [hQ] at hlow
    have : g * max Q 0 ≤ c + Real.log (gasPartition β') := by simp only [g]; nlinarith
    have hQle : Q ≤ max Q 0 := le_max_left _ _
    have : g * Q ≤ c + Real.log (gasPartition β') := by nlinarith
    simp only [Q] at this
    rw [mul_div_cancel₀ _ hg.ne'] at this
    linarith
  · intro hr
    refine ⟨refConst β₀, fun Q hQ => ?_⟩
    obtain ⟨σ, hS, hE, hQσ, -, hD⟩ := hagedorn_upper h₀ hQ
    exact ⟨σ, hS, hE, hQσ, hD.trans (by nlinarith)⟩

/-- **THEOREM** (the reference must sit at the fold for the remainder to vanish). For `r < 1`:
a uniform relative remainder `r` is possible exactly when `β₀ ≤ 1/(1 − r)`. So a relative
remainder going to zero needs the reference going to the fold, `β₀ → 1`; at any fixed `β₀ > 1`
the least `r` is `1 − 1/β₀ > 0` (`fraction_iff`). -/
theorem reference_at_fold {r : ℝ} (hr1 : r < 1) :
    ((∃ c, ∀ Q, 0 ≤ Q → ∃ σ : LadderState ℕ+, σ.FiniteEntropy ∧ σ.FiniteEnergy logN ∧
      charge β₀ σ = Q ∧ relEnt σ (intGibbs β₀ h₀) ≤ r * Q + c) ↔ β₀ ≤ 1 / (1 - r)) := by
  rw [fraction_iff h₀]
  have hβ₀ : 0 < β₀ := by linarith
  have hr : 0 < 1 - r := by linarith
  rw [le_div_iff₀ hr]
  constructor
  · intro h
    have : 1 - r ≤ 1 / β₀ := by linarith
    rw [le_div_iff₀ hβ₀] at this; linarith
  · intro h
    have : 1 - r ≤ 1 / β₀ := by rw [le_div_iff₀ hβ₀]; linarith
    linarith

end Ratio

/-! ## §3. Every rest frame; the coupling -/

section Generic

/-- A real lemma (step 3, per frame). If the link count obeys the deficit `|A + coef·curv| ≤ τ`,
the whole-link equation makes `A = −κ (Q − D)`, and `κ Q = coef · α · q` (`α = 8πG`), then for
every `c'`: `|curv − (1 − c') α q| ≤ (τ + κ |D − c' Q|)/coef`. -/
theorem rescaled_bound {A curv q D Q coef κ α τ c' : ℝ} (hc : 0 < coef)
    (hdef : |A + coef * curv| ≤ τ) (hA : A = -κ * (Q - D)) (hconv : κ * Q = coef * α * q)
    (hκ : 0 ≤ κ) :
    |curv - (1 - c') * α * q| ≤ (τ + κ * |D - c' * Q|) / coef := by
  rw [le_div_iff₀ hc]
  have e : (curv - (1 - c') * α * q) * coef = (A + coef * curv) + κ * (c' * Q - D) := by
    rw [hA]
    linear_combination (1 - c') * hconv
  have ea : |curv - (1 - c') * α * q| * coef = |(curv - (1 - c') * α * q) * coef| := by
    rw [abs_mul, abs_of_pos hc]
  rw [ea, e]
  calc |A + coef * curv + κ * (c' * Q - D)| ≤ |A + coef * curv| + |κ * (c' * Q - D)| :=
        abs_add_le _ _
    _ ≤ τ + κ * |D - c' * Q| := by
        rw [abs_mul, abs_of_nonneg hκ, abs_sub_comm]; linarith

/-- A real lemma: the per-frame bound with a remainder proportional to the signal. Along a filter
on which `q → ∞` and `D/Q → c'`, `curv/(α q) → 1 − c'`. -/
theorem coupling_tendsto_of_ratio {ι : Type*} {l : Filter ι} {A curv q D Q : ι → ℝ}
    {coef κ α τ c' : ℝ} (hc : 0 < coef) (hκ : 0 < κ) (hα : 0 < α)
    (hdef : ∀ x, |A x + coef * curv x| ≤ τ) (hA : ∀ x, A x = -κ * (Q x - D x))
    (hconv : ∀ x, κ * Q x = coef * α * q x) (hq : Tendsto q l atTop)
    (hDQ : Tendsto (fun x => D x / Q x) l (𝓝 c')) :
    Tendsto (fun x => curv x / (α * q x)) l (𝓝 (1 - c')) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ᶠ x in l, ‖curv x / (α * q x) - (1 - c')‖ ≤
      τ / (coef * α) * (q x)⁻¹ + |D x / Q x - c'| := by
    filter_upwards [hq.eventually_gt_atTop 0] with x hx
    have hQ : 0 < Q x := by
      have := hconv x
      have : 0 < κ * Q x := by rw [this]; positivity
      exact pos_of_mul_pos_right this hκ.le
    have hb := rescaled_bound (c' := c') hc (hdef x) (hA x) (hconv x) hκ.le
    have hr : D x - c' * Q x = (D x / Q x - c') * Q x := by field_simp
    rw [hr, abs_mul, abs_of_pos hQ] at hb
    have e1 : curv x / (α * q x) - (1 - c') = (curv x - (1 - c') * α * q x) / (α * q x) := by
      field_simp
    rw [Real.norm_eq_abs, e1, abs_div, abs_of_pos (mul_pos hα hx), div_le_iff₀ (mul_pos hα hx)]
    refine hb.trans (le_of_eq ?_)
    have hk : κ * (|D x / Q x - c'| * Q x) = |D x / Q x - c'| * (coef * α * q x) := by
      rw [← hconv x]; ring
    rw [hk]; field_simp
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound ?_
  have h1 : Tendsto (fun x => τ / (coef * α) * (q x)⁻¹) l (𝓝 0) := by
    simpa using (hq.inv_tendsto_atTop).const_mul (τ / (coef * α))
  have h2 : Tendsto (fun x => |D x / Q x - c'|) l (𝓝 0) := by
    have := ((hDQ.sub_const c').abs)
    simpa using this
  simpa using h1.add h2

end Generic

section Frames

open Unification.EntanglementEquilibrium
open Unification.Jacobson (minkowskiMatrix minkowskiForm)

variable {β₀ : ℝ} (h₀ : 1 < β₀)
include h₀

/-- **THEOREM** (step 3: every rest frame, from one integer ladder). For any symmetric `T`, `X`,
and `κ > 0` (the modular energy per unit of `T(u,u) + X`; in the ball `κ = 2π coef/ħ`) with
`T(u,u) + X ≥ 0` in every rest frame: one family of states of the integers, one per rest frame,
each of finite entropy and energy, moves modular energy exactly `Q_u = κ (T(u,u) + X)` with
`0 ≤ D_u ≤ (1 − 1/β₀) Q_u + c(β₀)`: a relative remainder uniform in the boost. -/
theorem every_frame_int {d : ℕ} (T : Matrix (Fin d) (Fin d) ℝ) (X κ : ℝ) (hκ : 0 < κ)
    (hT : ∀ u : Fin d → ℝ, IsRestFrame u → 0 ≤ u ⬝ᵥ (T *ᵥ u) + X) :
    ∃ σ : (Fin d → ℝ) → LadderState ℕ+, ∀ u, IsRestFrame u →
      (σ u).FiniteEntropy ∧ (σ u).FiniteEnergy logN ∧
      charge β₀ (σ u) = κ * (u ⬝ᵥ (T *ᵥ u) + X) ∧ 0 ≤ relEnt (σ u) (intGibbs β₀ h₀) ∧
      relEnt (σ u) (intGibbs β₀ h₀) ≤ (1 - 1 / β₀) * (κ * (u ⬝ᵥ (T *ᵥ u) + X)) + refConst β₀ := by
  have hQ : ∀ u : Fin d → ℝ, 0 ≤ κ * max (u ⬝ᵥ (T *ᵥ u) + X) 0 := fun u => by positivity
  refine ⟨fun u => Classical.choose (hagedorn_upper h₀ (hQ u)), fun u hu => ?_⟩
  obtain ⟨hS, hE, hc, hD0, hD⟩ := Classical.choose_spec (hagedorn_upper h₀ (hQ u))
  have hm : κ * max (u ⬝ᵥ (T *ᵥ u) + X) 0 = κ * (u ⬝ᵥ (T *ᵥ u) + X) := by
    rw [max_eq_left (hT u hu)]
  exact ⟨hS, hE, hc.trans hm, hD0, hD.trans (le_of_eq (by rw [hm]))⟩

/-- **THEOREM** (step 3: the effective coupling, exactly). Integer-ladder matter with reference
`β₀`: along any family of frames (each with its link count `A`, curvature `curv`, matter signal
`q`) on which the deficit and the whole-link equation hold, `q → ∞`, and the matter's states are
entropy-linear (`D ≤ (1 − 1/β₀) Q + C`, e.g. the Gibbs moves), the ratio
`(G + λg)(u,u) / (8πG q_u) → 1/β₀`: Einstein's equation with `G_eff = G/β₀`. -/
theorem coupling_tendsto {ι : Type*} {l : Filter ι} (σ : ι → LadderState ℕ+)
    (hS : ∀ x, (σ x).FiniteEntropy) (hE : ∀ x, (σ x).FiniteEnergy logN) {A curv q : ι → ℝ}
    {coef κ α τ C : ℝ} (hc : 0 < coef) (hκ : 0 < κ) (hα : 0 < α)
    (hdef : ∀ x, |A x + coef * curv x| ≤ τ)
    (hA : ∀ x, A x = -κ * (charge β₀ (σ x) - relEnt (σ x) (intGibbs β₀ h₀)))
    (hconv : ∀ x, κ * charge β₀ (σ x) = coef * α * q x) (hq : Tendsto q l atTop)
    (hup : ∀ x, relEnt (σ x) (intGibbs β₀ h₀) ≤ (1 - 1 / β₀) * charge β₀ (σ x) + C) :
    Tendsto (fun x => curv x / (α * q x)) l (𝓝 (1 / β₀)) := by
  have hQ : Tendsto (fun x => charge β₀ (σ x)) l atTop := by
    have : (fun x => charge β₀ (σ x)) = fun x => coef * α / κ * q x := by
      funext x
      rw [div_mul_eq_mul_div, eq_div_iff hκ.ne', mul_comm, hconv x]
    rw [this]; exact hq.const_mul_atTop (by positivity)
  have h := coupling_tendsto_of_ratio hc hκ hα hdef hA hconv hq (ratio_tendsto h₀ σ hS hE hQ hup)
  simpa using h

/-- **THEOREM** (step 3: no integer-ladder matter couples more strongly than `G/β₀`). Along any
family as in `coupling_tendsto`, with no upper bound on the remainder: for every `ε > 0`,
eventually `(G + λg)(u,u) / (8πG q_u) < 1/β₀ + ε`. -/
theorem coupling_limsup {ι : Type*} {l : Filter ι} (σ : ι → LadderState ℕ+)
    (hS : ∀ x, (σ x).FiniteEntropy) (hE : ∀ x, (σ x).FiniteEnergy logN) {A curv q : ι → ℝ}
    {coef κ α τ : ℝ} (hc : 0 < coef) (hκ : 0 < κ) (hα : 0 < α)
    (hdef : ∀ x, |A x + coef * curv x| ≤ τ)
    (hA : ∀ x, A x = -κ * (charge β₀ (σ x) - relEnt (σ x) (intGibbs β₀ h₀)))
    (hconv : ∀ x, κ * charge β₀ (σ x) = coef * α * q x) (hq : Tendsto q l atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in l, curv x / (α * q x) < 1 / β₀ + ε := by
  have hQ : Tendsto (fun x => charge β₀ (σ x)) l atTop := by
    have : (fun x => charge β₀ (σ x)) = fun x => coef * α / κ * q x := by
      funext x
      rw [div_mul_eq_mul_div, eq_div_iff hκ.ne', mul_comm, hconv x]
    rw [this]; exact hq.const_mul_atTop (by positivity)
  have hr := ratio_liminf h₀ σ hS hE hQ (a := 1 - 1 / β₀ - ε / 2) (by linarith)
  have hτ : Tendsto (fun x => τ / (coef * α) * (q x)⁻¹) l (𝓝 0) := by
    simpa using (hq.inv_tendsto_atTop).const_mul (τ / (coef * α))
  filter_upwards [hr, hq.eventually_gt_atTop 0, hτ.eventually (gt_mem_nhds (half_pos hε))]
    with x hx hqx hτx
  set D := relEnt (σ x) (intGibbs β₀ h₀)
  set Q := charge β₀ (σ x)
  have hQx : 0 < Q := by
    have : 0 < κ * Q := by rw [hconv x]; positivity
    exact pos_of_mul_pos_right this hκ.le
  -- `coef · curv ≤ τ + κ (Q − D)`
  have h1 : coef * curv x ≤ τ + κ * (Q - D) := by
    have := (abs_le.1 (hdef x)).2; rw [hA x] at this; linarith
  have h2 : curv x / (α * q x) ≤ τ / (coef * α) * (q x)⁻¹ + (1 - D / Q) := by
    rw [div_le_iff₀ (mul_pos hα hqx)]
    have e : (τ / (coef * α) * (q x)⁻¹ + (1 - D / Q)) * (α * q x) =
        (τ + κ * (Q - D)) / coef := by
      have hcv : κ * Q = coef * α * q x := hconv x
      have e2 : κ * (Q - D) = (1 - D / Q) * (coef * α * q x) := by
        rw [← hcv]; field_simp
      rw [e2]; field_simp
    rw [e, le_div_iff₀ hc]; linarith
  have : D / Q > 1 - 1 / β₀ - ε / 2 := hx
  linarith

end Frames

/-- **THEOREM** (the rescaling vanishes at the fold). The remainder's fraction `1 − 1/β₀ → 0` and
the effective coupling's factor `1/β₀ → 1` as the reference approaches the first fold. At the fold
itself there is no reference state (`not_summable_hot`). -/
theorem rescaling_at_fold :
    Tendsto (fun b : ℝ => 1 - 1 / b) (𝓝[>] 1) (𝓝 0) ∧ Tendsto (fun b : ℝ => 1 / b) (𝓝[>] 1) (𝓝 1) ∧
      ¬ PartitionSummable logN 1 := by
  have h : Tendsto (fun b : ℝ => 1 / b) (𝓝[>] 1) (𝓝 1) := by
    have hc : ContinuousAt (fun b : ℝ => 1 / b) 1 := continuousAt_const.div continuousAt_id one_ne_zero
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    simpa using this
  refine ⟨?_, h, not_summable_hot le_rfl⟩
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h


/-! ## §4. The ball of section AL -/

section Ball

open Unification.RegistrationCore.HotSide

/-- **THEOREM** (step 4: no reference state at or below the first-fold ball). A ball no larger
than `ℓ₁ = (d + 1)ħ/(2π ε₀)` reads its matter at `β(ℓ) ≤ 1` (AL's `hot_iff_small`), where the
integers carry no ladder state: `Σ n^{−β(ℓ)}` diverges. -/
theorem ball_no_state {d : ℕ} (hd : 2 ≤ d) {ℓ ε₀ ħ : ℝ} (hℓ : 0 < ℓ) (hε : 0 < ε₀) (hħ : 0 < ħ)
    (hsmall : ℓ ≤ foldRadius d ε₀ ħ) : ¬ PartitionSummable logN (ballBeta d ℓ ε₀ ħ) :=
  not_summable_hot ((hot_iff_small hd hℓ hε hħ).1.2 hsmall)

/-- **THEOREM** (step 4: the reference in the ball). `1/β(ℓ) = ℓ₁/ℓ`. -/
theorem inv_ballBeta {d : ℕ} (hd : 2 ≤ d) {ℓ ε₀ ħ : ℝ} (hℓ : 0 < ℓ) (hε : 0 < ε₀) (hħ : 0 < ħ) :
    1 / ballBeta d ℓ ε₀ ħ = foldRadius d ε₀ ħ / ℓ := by
  rw [ballBeta_eq hd hℓ, foldRadius]
  have : (0 : ℝ) < d + 1 := by positivity
  field_simp

/-- **THEOREM** (step 4: the fraction and the coupling as functions of the ball). For a ball larger
than the first-fold ball, `β(ℓ) > 1`, the remainder's fraction is `1 − 1/β(ℓ) = 1 − ℓ₁/ℓ` and the
effective coupling's factor `1/β(ℓ) = ℓ₁/ℓ` falls strictly as the ball grows. -/
theorem ball_coupling {d : ℕ} (hd : 2 ≤ d) {ℓ ε₀ ħ : ℝ} (hℓ : 0 < ℓ) (hε : 0 < ε₀) (hħ : 0 < ħ)
    (hbig : foldRadius d ε₀ ħ < ℓ) :
    1 < ballBeta d ℓ ε₀ ħ ∧ 1 - 1 / ballBeta d ℓ ε₀ ħ = 1 - foldRadius d ε₀ ħ / ℓ ∧
      ∀ ℓ', ℓ < ℓ' → 1 / ballBeta d ℓ' ε₀ ħ < 1 / ballBeta d ℓ ε₀ ħ := by
  have hR : 0 < foldRadius d ε₀ ħ := by unfold foldRadius; positivity
  refine ⟨?_, by rw [inv_ballBeta hd hℓ hε hħ], fun ℓ' hl => ?_⟩
  · by_contra h; push_neg at h
    have := (hot_iff_small hd hℓ hε hħ).1.1 h; linarith
  · rw [inv_ballBeta hd hℓ hε hħ, inv_ballBeta hd (hℓ.trans hl) hε hħ]
    exact div_lt_div_of_pos_left hR hℓ hl

end Ball

/-! ## §5. The links -/

section Links

open Unification.EntanglementEquilibrium
open Unification.Jacobson (minkowskiMatrix minkowskiForm)
open CutEquilibrium (z0)

namespace LadderLinkBall

variable {d : ℕ} {A ι : Type*} [Fintype A] [Nonempty A] [Nonempty ι]
  (B : InfiniteLadder.LadderLinkBall d A ι)

/-- **THEOREM** (the link count from the whole-link equation). Under `SectorIsArea` in frame `u`:
`δA_u = −(a/E)(Q_u − D_u)`, `Q_u = (2π/ħ) Δ⟨B⟩`. -/
theorem deltaA_eq {u : Fin d → ℝ} (hA : B.deltaS_links u = B.E * B.linkGain u) :
    B.deltaA u = -(B.a / B.E) * (2 * Real.pi / B.ħ * B.deltaK u - B.remainder u) := by
  have h := B.balance u
  rw [hA, B.matter_first_law] at h
  have hE := B.E_pos.ne'
  have hg : (B.linkGain u : ℝ) = -(2 * Real.pi / B.ħ * B.deltaK u - B.remainder u) / B.E := by
    rw [eq_div_iff hE]; linarith
  simp only [InfiniteLadder.LadderLinkBall.deltaA]
  rw [hg]; ring

/-- **THEOREM** (step 3: Einstein's time–time equation with a rescaled coupling, per frame). Under
`SectorIsArea`, the deficit (`τ`) and `BallModularEnergy`, in the frame `u`, for every `c'`:
`|(G + λg)(u,u) − (1 − c') 8πG (T(u,u) + X)| ≤ (τ + (a/E)|D_u − c' Q_u|)/coef`. A remainder
proportional to the signal, `D_u = c' Q_u`, rescales `G` by `1 − c'` with only the rounding
left. -/
theorem einstein_rescaled (c' : ℝ) {u : Fin d → ℝ} {τ : ℝ}
    (hA : B.deltaS_links u = B.E * B.linkGain u)
    (hD : |B.deltaA u + areaDeficitCoefficient d B.ℓ * B.curvQuad u| ≤ τ)
    (hK : B.deltaK u = areaDeficitCoefficient d B.ℓ * (u ⬝ᵥ (B.stress *ᵥ u) + B.X))
    (hd : 2 ≤ d) :
    |B.curvQuad u - (1 - c') * (8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η) * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)| ≤
      (τ + B.a / B.E * |B.remainder u - c' * (2 * Real.pi / B.ħ * B.deltaK u)|) /
        areaDeficitCoefficient d B.ℓ := by
  have hc := areaDeficitCoefficient_pos hd B.ℓ_pos
  refine rescaled_bound hc hD (deltaA_eq B hA) ?_ (div_pos B.a_pos B.E_pos).le
  rw [B.eightPiG, hK]
  have := B.E_pos.ne'; have := B.ħ_pos.ne'
  field_simp

/-- **THEOREM** (step 5: with entropy linear in the charge, the finite link sector forces `T ∝ g`).
If in every rest frame the matter's remainder is at most a fraction `c' < 1` of its signal plus a
constant, `D_u ≤ c' Q_u + C`, then `BallModularEnergy` and the balance (no `SectorIsArea`, no
deficit) force the stress to be a multiple of the metric: the matter takes at least
`(1 − c') Q_u − C` nats, the finite link sector gives at most `log |A|`. -/
theorem stress_vacuum_of_linear_entropy (hd : 2 ≤ d) (hK : B.BallModularEnergy) {c' C : ℝ}
    (hc' : c' < 1)
    (hup : ∀ u, IsRestFrame u → B.remainder u ≤ c' * (2 * Real.pi / B.ħ * B.deltaK u) + C) :
    B.stress = (-B.stress (z0 hd) (z0 hd)) • minkowskiMatrix d := by
  have hc := areaDeficitCoefficient_pos hd B.ℓ_pos
  have hκ : 0 < 2 * Real.pi / B.ħ * areaDeficitCoefficient d B.ℓ := by
    have := B.ħ_pos; positivity
  set κ := 2 * Real.pi / B.ħ * areaDeficitCoefficient d B.ℓ
  set L := Real.log (Fintype.card A)
  refine CutEquilibrium.symm_eq_smul_of_restFrame_bounded hd _ B.stress_symm
    ((L + C) / ((1 - c') * κ) + |B.X|) fun u hu => ?_
  have hbal := B.balance u
  have hL : B.deltaS_links u ≥ -L := by
    unfold InfiniteLadder.LadderLinkBall.deltaS_links; linarith [(B.σL u).entropy_nonneg]
  have hfl := B.matter_first_law u
  have hsg := B.signs u
  have hKu := hK u hu
  have hQ : 2 * Real.pi / B.ħ * B.deltaK u = κ * (u ⬝ᵥ (B.stress *ᵥ u) + B.X) := by
    rw [hKu]; ring
  have hD := hup u hu
  -- `(1 − c') Q ≤ L + C`, and `Q ≥ 0`
  have h1 : (1 - c') * (κ * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)) ≤ L + C := by
    rw [← hQ]; nlinarith
  have h0 : 0 ≤ κ * (u ⬝ᵥ (B.stress *ᵥ u) + B.X) := by rw [← hQ]; linarith [hsg.1, hsg.2.1]
  have hq0 : 0 ≤ u ⬝ᵥ (B.stress *ᵥ u) + B.X := by
    by_contra h; push_neg at h; nlinarith
  have hq1 : u ⬝ᵥ (B.stress *ᵥ u) + B.X ≤ (L + C) / ((1 - c') * κ) := by
    rw [le_div_iff₀ (mul_pos (by linarith) hκ)]; nlinarith
  rw [abs_le]; constructor <;> linarith [abs_nonneg B.X, le_abs_self B.X, neg_abs_le B.X]

/-- The window's form, `G + (λ + (1 − c')αX) g − (1 − c') α T`. -/
def rescaledForm (c' : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  B.einstein + (B.referenceCurvature + (1 - c') * (8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η) * B.X) •
    minkowskiMatrix d - ((1 - c') * (8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η)) • B.stress

theorem rescaledForm_quad (c' : ℝ) {u : Fin d → ℝ} (hu : IsRestFrame u) :
    u ⬝ᵥ (rescaledForm B c' *ᵥ u) = B.curvQuad u -
      (1 - c') * (8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η) * (u ⬝ᵥ (B.stress *ᵥ u) + B.X) := by
  have h1 : minkowskiForm u u = -1 := hu.1
  rw [minkowskiForm] at h1
  rw [rescaledForm, InfiniteLadder.LadderLinkBall.curvQuad, Matrix.sub_mulVec, Matrix.add_mulVec,
    Matrix.add_mulVec, dotProduct_sub, dotProduct_add, dotProduct_add, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul, dotProduct_smul, h1,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

end LadderLinkBall

/-- **THEOREM** (step 5: the window with the relative remainder). A whole-link ball in `d = 4` with
ladder matter: if in each of section AN's ten probe frames (`u⁰ ≤ 3`) `SectorIsArea`, the deficit
to within `τ` and `BallModularEnergy` hold, and the remainder is within `Δ` of the fraction `c'` of
the signal, then every entry of `G_ab + (λ + (1 − c')αX) g_ab − (1 − c') α T_ab` is at most
`8 (τ + (a/E) Δ)/coef` in size: Einstein's equation, the whole tensor with matter, with coupling
`(1 − c') G`. Only the probes are used, so neither wall (finite charge, finite links) applies. -/
theorem window_rescaled {A ι : Type*} [Fintype A] [Nonempty A] [Nonempty ι]
    (B : InfiniteLadder.LadderLinkBall 4 A ι) (c' : ℝ) {τ Δ : ℝ}
    (hA : ∀ u ∈ BoostedDeficit.probes, B.deltaS_links u = B.E * B.linkGain u)
    (hD : ∀ u ∈ BoostedDeficit.probes,
      |B.deltaA u + areaDeficitCoefficient 4 B.ℓ * B.curvQuad u| ≤ τ)
    (hK : ∀ u ∈ BoostedDeficit.probes,
      B.deltaK u = areaDeficitCoefficient 4 B.ℓ * (u ⬝ᵥ (B.stress *ᵥ u) + B.X))
    (hR : ∀ u ∈ BoostedDeficit.probes,
      |B.remainder u - c' * (2 * Real.pi / B.ħ * B.deltaK u)| ≤ Δ) :
    ∀ a b, |LadderLinkBall.rescaledForm B c' a b| ≤
      8 * ((τ + B.a / B.E * Δ) / areaDeficitCoefficient 4 B.ℓ) := by
  have hc := areaDeficitCoefficient_pos (by norm_num : 2 ≤ 4) B.ℓ_pos
  apply BoostedDeficit.entries_of_probes
  · rw [LadderLinkBall.rescaledForm, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_add,
      Matrix.transpose_smul, Matrix.transpose_smul, B.einstein_symm.eq, B.stress_symm.eq,
      (Unification.Jacobson.minkowskiMatrix_isSymm 4).eq]
  intro u hu
  have hr := BoostedDeficit.probes_rest u hu
  rw [LadderLinkBall.rescaledForm_quad B c' hr]
  refine (LadderLinkBall.einstein_rescaled B c' (hA u hu) (hD u hu) (hK u hu) (by norm_num)).trans ?_
  apply div_le_div_of_nonneg_right _ hc.le
  have := mul_le_mul_of_nonneg_left (hR u hu) (div_pos B.a_pos B.E_pos).le
  linarith

/-- **THEOREM** (the integer ladder's `Δ`). For a Gibbs move to `β > 1` from `β₀` and every
`β' ∈ (1, β₀]`: `|D − (1 − 1/β₀) Q| ≤ max (c(β₀)) ((β' − 1)/β₀ · Q + log ζ(β'))`. -/
theorem abs_remainder_sub_le {β₀ β β' : ℝ} (h₀ : 1 < β₀) (hβ : 1 < β) (h1 : 1 < β') (h2 : β' ≤ β₀) :
    |relEnt (intGibbs β hβ) (intGibbs β₀ h₀) - (1 - 1 / β₀) * charge β₀ (intGibbs β hβ)| ≤
      max (refConst β₀) ((β' - 1) / β₀ * charge β₀ (intGibbs β hβ) +
        Real.log (gasPartition β')) := by
  have hup := gibbs_remainder_le h₀ hβ
  have hlo := remainder_ge h₀ _ (intGibbs_finiteEntropy hβ) (intGibbs_finiteEnergy hβ) h1 h2
  have hβ₀ : 0 < β₀ := by linarith
  have e : (β' - 1) / β₀ * charge β₀ (intGibbs β hβ) =
      (1 - 1 / β₀) * charge β₀ (intGibbs β hβ) - (1 - β' / β₀) * charge β₀ (intGibbs β hβ) := by
    field_simp; ring
  rw [abs_sub_le_iff]
  constructor
  · exact (by linarith : _ ≤ refConst β₀).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    rw [e]; linarith

end Links

/-! ## §6. The integer ladder in the whole-link ball -/

section IntBall

open Unification.EntanglementEquilibrium
open Unification.Jacobson (minkowskiMatrix)
open CutEquilibrium (z0)

variable {d : ℕ} {A : Type*} [Fintype A] [Nonempty A]

/-- **THEOREM**. A ball whose matter is the integer ladder with boost charge `b log n`: its
reference (the Gibbs state at `2π/ħ`) is the integers' Gibbs state at `β₀ = 2πb/ħ`. -/
theorem ballRef_p (B : InfiniteLadder.LadderLinkBall d A ℕ+) {b : ℝ}
    (hb : B.boost = fun n => b * logN n) (h₀ : 1 < 2 * Real.pi / B.ħ * b) (n : ℕ+) :
    B.ρ.p n = (intGibbs (2 * Real.pi / B.ħ * b) h₀).p n := by
  have e : ∀ m, 2 * Real.pi / B.ħ * B.boost m = 2 * Real.pi / B.ħ * b * logN m := by
    intro m; rw [hb]; ring
  change Real.exp _ / partition _ _ = Real.exp _ / partition _ _
  simp only [partition, e]

theorem relEnt_congr {ι : Type*} {σ σ' ρ ρ' : LadderState ι} (hσ : σ.p = σ'.p) (hρ : ρ.p = ρ'.p) :
    relEnt σ ρ = relEnt σ' ρ' := by
  unfold relEnt relTerm; rw [hσ, hρ]

theorem energy_congr {ι : Type*} {σ σ' : LadderState ι} (hσ : σ.p = σ'.p) (H : ι → ℝ) :
    σ.energy H = σ'.energy H := by
  unfold LadderState.energy; rw [hσ]

theorem energy_smul {ι : Type*} (σ : LadderState ι) (H : ι → ℝ) (b : ℝ) :
    σ.energy (fun n => b * H n) = b * σ.energy H := by
  unfold LadderState.energy
  rw [← tsum_mul_left]; exact tsum_congr fun n => by ring

/-- **THEOREM** (step 5: the integer ladder in AM's ball). Let the matter of a whole-link ball be
the integers with boost charge `b log n`, reference `β₀ = 2πb/ħ > 1`, and let the matter's state in
every rest frame be one of the integers' Gibbs states (the entropy-linear family). Then
`BallModularEnergy` and the balance force `T ∝ g`: the finite link sector cannot supply the
entropy the integers take. (AM's `curvature_vacuum_finite_links`, which forces `G + λg ∝ g` under
`SectorIsArea` and the deficit, holds unchanged.) -/
theorem int_ball_stress_vacuum (hd : 2 ≤ d) (B : InfiniteLadder.LadderLinkBall d A ℕ+) {b : ℝ}
    (hb : B.boost = fun n => b * logN n) (h₀ : 1 < 2 * Real.pi / B.ħ * b)
    (hK : B.BallModularEnergy)
    (hG : ∀ u, IsRestFrame u → ∃ β, ∃ hβ : 1 < β, (B.σ u).p = (intGibbs β hβ).p) :
    B.stress = (-B.stress (z0 hd) (z0 hd)) • minkowskiMatrix d := by
  set β₀ := 2 * Real.pi / B.ħ * b
  have hβ₀ : 0 < β₀ := by linarith
  refine LadderLinkBall.stress_vacuum_of_linear_entropy B hd hK (c' := 1 - 1 / β₀)
    (C := refConst β₀) (by have : 0 < 1 / β₀ := by positivity
                           linarith) fun u hu => ?_
  obtain ⟨β, hβ, hp⟩ := hG u hu
  have hρ : B.ρ.p = (intGibbs β₀ h₀).p := funext (ballRef_p B hb h₀)
  have hR : B.remainder u = relEnt (intGibbs β hβ) (intGibbs β₀ h₀) := relEnt_congr hp hρ
  have hQ : 2 * Real.pi / B.ħ * B.deltaK u = charge β₀ (intGibbs β hβ) := by
    simp only [InfiniteLadder.LadderLinkBall.deltaK, hb, energy_smul, energy_congr hp,
      energy_congr hρ, intGibbs_energy, charge, β₀]
    ring
  rw [hR, hQ]
  exact gibbs_remainder_le h₀ hβ

end IntBall

end

end Unification.RegistrationCore.IntegerLadder

#print axioms Unification.RegistrationCore.IntegerLadder.logN_nonneg
#print axioms Unification.RegistrationCore.IntegerLadder.exp_logN
#print axioms Unification.RegistrationCore.IntegerLadder.weight_pos
#print axioms Unification.RegistrationCore.IntegerLadder.weight_le_one
#print axioms Unification.RegistrationCore.IntegerLadder.weight_anti
#print axioms Unification.RegistrationCore.IntegerLadder.partition_logN
#print axioms Unification.RegistrationCore.IntegerLadder.partitionSummable_iff
#print axioms Unification.RegistrationCore.IntegerLadder.not_summable_hot
#print axioms Unification.RegistrationCore.IntegerLadder.summable_weight
#print axioms Unification.RegistrationCore.IntegerLadder.summable_weight_log
#print axioms Unification.RegistrationCore.IntegerLadder.one_lt_zeta
#print axioms Unification.RegistrationCore.IntegerLadder.zeta_pos
#print axioms Unification.RegistrationCore.IntegerLadder.log_zeta_nonneg
#print axioms Unification.RegistrationCore.IntegerLadder.intGibbs_p
#print axioms Unification.RegistrationCore.IntegerLadder.hasSum_intGibbs_energy
#print axioms Unification.RegistrationCore.IntegerLadder.intGibbs_finiteEnergy
#print axioms Unification.RegistrationCore.IntegerLadder.intGibbs_energy
#print axioms Unification.RegistrationCore.IntegerLadder.meanLog_nonneg
#print axioms Unification.RegistrationCore.IntegerLadder.intGibbs_finiteEntropy
#print axioms Unification.RegistrationCore.IntegerLadder.intGibbs_entropy
#print axioms Unification.RegistrationCore.IntegerLadder.meanLog_le_entropy
#print axioms Unification.RegistrationCore.IntegerLadder.meanLog_ge
#print axioms Unification.RegistrationCore.IntegerLadder.meanLog_tendsto_atTop
#print axioms Unification.RegistrationCore.IntegerLadder.entropy_tendsto_atTop
#print axioms Unification.RegistrationCore.IntegerLadder.continuousOn_weighted
#print axioms Unification.RegistrationCore.IntegerLadder.continuousOn_meanLog
#print axioms Unification.RegistrationCore.IntegerLadder.refConst_nonneg
#print axioms Unification.RegistrationCore.IntegerLadder.remainder_eq
#print axioms Unification.RegistrationCore.IntegerLadder.remainder_nonneg
#print axioms Unification.RegistrationCore.IntegerLadder.relEnt_int
#print axioms Unification.RegistrationCore.IntegerLadder.gibbs_remainder_eq
#print axioms Unification.RegistrationCore.IntegerLadder.gibbs_charge
#print axioms Unification.RegistrationCore.IntegerLadder.gibbs_remainder_le
#print axioms Unification.RegistrationCore.IntegerLadder.reach
#print axioms Unification.RegistrationCore.IntegerLadder.hagedorn_upper
#print axioms Unification.RegistrationCore.IntegerLadder.remainder_ge
#print axioms Unification.RegistrationCore.IntegerLadder.entropy_gain_le
#print axioms Unification.RegistrationCore.IntegerLadder.eventually_ratio_gt
#print axioms Unification.RegistrationCore.IntegerLadder.eventually_ratio_lt
#print axioms Unification.RegistrationCore.IntegerLadder.exists_beta'
#print axioms Unification.RegistrationCore.IntegerLadder.ratio_liminf
#print axioms Unification.RegistrationCore.IntegerLadder.ratio_tendsto
#print axioms Unification.RegistrationCore.IntegerLadder.gibbs_ratio_tendsto
#print axioms Unification.RegistrationCore.IntegerLadder.entropy_slope_tendsto
#print axioms Unification.RegistrationCore.IntegerLadder.fraction_iff
#print axioms Unification.RegistrationCore.IntegerLadder.reference_at_fold
#print axioms Unification.RegistrationCore.IntegerLadder.rescaled_bound
#print axioms Unification.RegistrationCore.IntegerLadder.coupling_tendsto_of_ratio
#print axioms Unification.RegistrationCore.IntegerLadder.every_frame_int
#print axioms Unification.RegistrationCore.IntegerLadder.coupling_tendsto
#print axioms Unification.RegistrationCore.IntegerLadder.coupling_limsup
#print axioms Unification.RegistrationCore.IntegerLadder.rescaling_at_fold
#print axioms Unification.RegistrationCore.IntegerLadder.ball_no_state
#print axioms Unification.RegistrationCore.IntegerLadder.inv_ballBeta
#print axioms Unification.RegistrationCore.IntegerLadder.ball_coupling
#print axioms Unification.RegistrationCore.IntegerLadder.LadderLinkBall.deltaA_eq
#print axioms Unification.RegistrationCore.IntegerLadder.LadderLinkBall.einstein_rescaled
#print axioms Unification.RegistrationCore.IntegerLadder.LadderLinkBall.stress_vacuum_of_linear_entropy
#print axioms Unification.RegistrationCore.IntegerLadder.LadderLinkBall.rescaledForm_quad
#print axioms Unification.RegistrationCore.IntegerLadder.window_rescaled
#print axioms Unification.RegistrationCore.IntegerLadder.abs_remainder_sub_le
#print axioms Unification.RegistrationCore.IntegerLadder.ballRef_p
#print axioms Unification.RegistrationCore.IntegerLadder.relEnt_congr
#print axioms Unification.RegistrationCore.IntegerLadder.energy_congr
#print axioms Unification.RegistrationCore.IntegerLadder.energy_smul
#print axioms Unification.RegistrationCore.IntegerLadder.int_ball_stress_vacuum
