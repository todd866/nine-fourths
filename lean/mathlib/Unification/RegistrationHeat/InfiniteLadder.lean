import Unification.RegistrationHeat.UnboundedModes
import Unification.RegistrationHeat.RindlerModes

/-!
# The untruncated ladder: one object for every rest frame

Section AM of `docs/REGISTRATION_HEAT.md`. Rung: states DIAGONAL in the ladder basis, on a countable
set of levels with no truncation (`ℕ` for one mode; `Modes m` for `m` modes; any type in §1). For
these, entropy, relative entropy, Gibbs weights, the first law and `ModularIsBoost` in diagonal form
are statements about series (`HasSum`, `tsum`). Non-diagonal states, the operator algebra and its
type are not built here.

**§1. The object.** `LadderState ι`: weights `p ≥ 0` with `HasSum p 1`; `entropy`, `energy`,
`relEnt` as series, with `FiniteEntropy`, `FiniteEnergy` the convergence conditions. THEOREMS:
`relEnt_nonneg` (Gibbs' inequality for series), `relEnt_eq_zero_iff`; the Gibbs state `gibbs H β`
whenever `Z(β)` converges; `neg_log_gibbs` (`−log p_β = βH + log Z` on every level);
`relEnt_gibbs` (`D(σ ‖ ρ_β) = −S(σ) + β⟨H⟩_σ + log Z`); `entropy_le_gibbs` (variational principle);
`first_law` (`ΔS = β Δ⟨H⟩ − D`, exact, every state of finite entropy and energy).

**§2. One mode on its whole ladder.** `geom q`: weights `(1 − q) qⁿ`; mean `n̄ = q/(1 − q)`
(`geom_energy`), entropy `(n̄ + 1) log(n̄ + 1) − n̄ log n̄` (`geom_entropy`), variance `n̄(n̄ + 1)`
(`geom_variance`). `gibbs_linear_p`: the Gibbs state of `c n` is `geom (e^{−βc})`.
`wedgeState`: the Gibbs state of the boost charge `(ħω/κ) n` at `β = 2π/ħ`; `wedgeState_p`,
`wedgeState_continued`: its weights are section AJ's continued weights, untruncated;
`wedge_modular`: `ModularIsBoost` in diagonal form on the whole ladder. Truncations:
`tendsto_truncZ`, `tendsto_truncWeight`, `tendsto_truncMean`, `tendsto_truncEntropy`; and for the
library's one-mode family (`RindlerModes.WedgeModes Unit`), `cut_weight_tendsto`,
`cut_entropy_tendsto`, `cut_boost_tendsto`: the truncated `cutState N` converges to the ladder.

**§3. The charge is unbounded, in one object.** `target Q` (a hotter geometric state) moves modular
energy exactly `Q`, for every `Q ≥ 0`, with `0 ≤ D ≤ Q` and `D` in closed form (`target_spec`).
`entropy_le_log`: one mode's entropy is at most `log(2 + ⟨n⟩) + 1`. So for every state
`D ≥ Q − log(2 + ⟨n⟩) − 1` (`remainder_ge`), and along `target Q`, `D/Q → 1`
(`remainder_ratio_tendsto`); for small `Q`, `D ≤ Q²/C`, `C = x² n̄(n̄ + 1)`
(`target_remainder_le`).

**§4. Every rest frame.** `every_frame`: one untruncated mode carries `coef (T(u,u) + X)` in every
rest frame. `ladder_carries_dust`: dust (`dust_not_vacuum`) is carried by the ladder and by no
finite sector (`CutStationarity.finite_charge_forces_vacuum`).

**§5. Independent ladders.** `LadderState.prod`; entropy, energy and relative entropy add
(`entropy_prod`, `hasSum_energy_prod`, `hasSum_relTerm_prod`); `m` modes (`Modes`, `pow`,
`geomPow`); `entropy_le_log_modes`: `S ≤ m log(2 + ⟨N⟩/m) + m`; `relEnt_pow`: `D` adds;
`many_modes`: `m` modes sharing `Q` have `D ≤ Q²/(m C)`.

**§6–§9. The whole-link ball with ladder matter.** `symm_eq_smul_of_restFrame_linear`: a symmetric
form growing at most linearly in `u⁰` along rest frames is a multiple of `g`. `LadderLinkBall`:
AH's ball with the matter an untruncated ladder and the change a bijection of the joint levels;
`balance`, `matter_first_law`, `whole_link_equation`, `einstein_remainder` (as in AH).
`curvature_vacuum_of_log`, `one_mode_curvature_vacuum`, `modes_curvature_vacuum`: if the matter's
entropy is logarithmic in its charge (any finite number of modes), `G + λg ∝ g`.
`curvature_vacuum_finite_links` (for `LadderLinkBall` and for AH's `WholeLinkBall`): a finite link
sector caps the links lost at `S(ρ_L)/E`, so `G + λg ∝ g` whatever the matter; with an exact
Einstein equation `T ∝ g` (`stress_vacuum_finite_links`). The finite-rung wall of AD is removed on
the matter side and stands on the link side.
-/

namespace Unification.RegistrationCore.InfiniteLadder

open Filter Topology

set_option linter.unusedSectionVars false

noncomputable section

/-! ## §1. The object: weights on a countable ladder -/

/-- A state of a ladder that is diagonal in the ladder basis: nonnegative weights on the levels `ι`
summing to one. No truncation: `ι` may be infinite (`ℕ` for one mode). -/
structure LadderState (ι : Type*) where
  p : ι → ℝ
  nonneg : ∀ i, 0 ≤ p i
  hasSum : HasSum p 1

namespace LadderState

variable {ι : Type*}

theorem summable (σ : LadderState ι) : Summable σ.p := σ.hasSum.summable

theorem tsum_eq (σ : LadderState ι) : ∑' i, σ.p i = 1 := σ.hasSum.tsum_eq

theorem le_one (σ : LadderState ι) (i : ι) : σ.p i ≤ 1 := by
  have := σ.summable.le_tsum i (fun j _ => σ.nonneg j)
  rwa [σ.tsum_eq] at this

/-- Every level carries weight. -/
def Faithful (σ : LadderState ι) : Prop := ∀ i, 0 < σ.p i

/-- The entropy `−Σ p log p` (a `tsum`; meaningful under `FiniteEntropy`). -/
def entropy (σ : LadderState ι) : ℝ := ∑' i, Real.negMulLog (σ.p i)

/-- The entropy series converges. -/
def FiniteEntropy (σ : LadderState ι) : Prop := Summable fun i => Real.negMulLog (σ.p i)

/-- The mean of `H : ι → ℝ` (a `tsum`; meaningful under `FiniteEnergy`). -/
def energy (σ : LadderState ι) (H : ι → ℝ) : ℝ := ∑' i, σ.p i * H i

/-- The mean of `H` converges. -/
def FiniteEnergy (σ : LadderState ι) (H : ι → ℝ) : Prop := Summable fun i => σ.p i * H i

/-- The terms of the relative entropy, `p log p − p log r`. -/
def relTerm (σ ρ : LadderState ι) (i : ι) : ℝ :=
  σ.p i * Real.log (σ.p i) - σ.p i * Real.log (ρ.p i)

/-- The relative entropy `D(σ ‖ ρ) = Σ σ (log σ − log ρ)`. -/
def relEnt (σ ρ : LadderState ι) : ℝ := ∑' i, relTerm σ ρ i

theorem entropy_nonneg (σ : LadderState ι) : 0 ≤ σ.entropy :=
  tsum_nonneg fun i => Real.negMulLog_nonneg (σ.nonneg i) (σ.le_one i)

/-- Each term of the relative entropy is at least `σ − ρ` (from `log x ≤ x − 1`). -/
theorem relTerm_ge (σ ρ : LadderState ι) (hρ : ρ.Faithful) (i : ι) :
    σ.p i - ρ.p i ≤ relTerm σ ρ i := by
  unfold relTerm
  rcases (σ.nonneg i).eq_or_lt with h | h
  · rw [← h]; simp; exact (hρ i).le
  · have hr := hρ i
    have hl := Real.log_le_sub_one_of_pos (div_pos hr h)
    rw [Real.log_div hr.ne' h.ne'] at hl
    have := mul_le_mul_of_nonneg_left hl h.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ h.ne', mul_one] at this
    linarith

/-- **THEOREM** (Gibbs' inequality for series). For a faithful reference and a summable relative
entropy, `D(σ ‖ ρ) ≥ 0`. -/
theorem relEnt_nonneg (σ ρ : LadderState ι) (hρ : ρ.Faithful) (hs : Summable (relTerm σ ρ)) :
    0 ≤ relEnt σ ρ := by
  have h := hasSum_le (relTerm_ge σ ρ hρ) (σ.hasSum.sub ρ.hasSum) hs.hasSum
  rw [sub_self] at h
  exact h

/-- **THEOREM** (equality in Gibbs' inequality). `D(σ ‖ ρ) = 0` exactly when `σ = ρ`. -/
theorem relEnt_eq_zero_iff (σ ρ : LadderState ι) (hρ : ρ.Faithful) (hs : Summable (relTerm σ ρ)) :
    relEnt σ ρ = 0 ↔ σ.p = ρ.p := by
  constructor
  · intro h0
    set g := fun i => relTerm σ ρ i - (σ.p i - ρ.p i)
    have hg : HasSum g 0 := by
      have := hs.hasSum.sub (σ.hasSum.sub ρ.hasSum)
      rw [relEnt] at h0
      simpa [h0] using this
    have hgnn : ∀ i, 0 ≤ g i := fun i => sub_nonneg.mpr (relTerm_ge σ ρ hρ i)
    have hz := (hasSum_zero_iff_of_nonneg hgnn).mp hg
    funext i
    have hi : relTerm σ ρ i = σ.p i - ρ.p i := by
      have := congrFun hz i; simp only [g, Pi.zero_apply] at this; linarith
    unfold relTerm at hi
    rcases (σ.nonneg i).eq_or_lt with h | h
    · rw [← h] at hi; simp at hi; linarith [hρ i]
    · by_contra hne
      have hr := hρ i
      have hx : ρ.p i / σ.p i ≠ 1 := by
        intro he; rw [div_eq_one_iff_eq h.ne'] at he; exact hne he.symm
      have hl := Real.log_lt_sub_one_of_pos (div_pos hr h) hx
      rw [Real.log_div hr.ne' h.ne'] at hl
      have := mul_lt_mul_of_pos_left hl h
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ h.ne', mul_one] at this
      linarith
  · intro h
    unfold relEnt relTerm
    simp [h]

end LadderState

/-! ## §1b. Gibbs weights on the ladder -/

section Gibbs

variable {ι : Type*}

open LadderState

/-- The partition function `Z(β) = Σ e^{−βH}`. -/
def partition (H : ι → ℝ) (β : ℝ) : ℝ := ∑' i, Real.exp (-(β * H i))

/-- `Z(β)` converges. -/
def PartitionSummable (H : ι → ℝ) (β : ℝ) : Prop := Summable fun i => Real.exp (-(β * H i))

theorem partition_pos [Nonempty ι] {H : ι → ℝ} {β : ℝ} (hZ : PartitionSummable H β) :
    0 < partition H β := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact hZ.tsum_pos (fun _ => (Real.exp_pos _).le) i (Real.exp_pos _)

/-- The Gibbs state `e^{−βH}/Z` on the whole ladder. -/
def gibbs [Nonempty ι] (H : ι → ℝ) (β : ℝ) (hZ : PartitionSummable H β) : LadderState ι where
  p i := Real.exp (-(β * H i)) / partition H β
  nonneg i := div_nonneg (Real.exp_pos _).le (partition_pos hZ).le
  hasSum := by
    have := hZ.hasSum.div_const (partition H β)
    change HasSum _ (partition H β / partition H β) at this
    rwa [div_self (partition_pos hZ).ne'] at this

variable [Nonempty ι] {H : ι → ℝ} {β : ℝ} (hZ : PartitionSummable H β)

theorem gibbs_faithful : (gibbs H β hZ).Faithful :=
  fun _ => div_pos (Real.exp_pos _) (partition_pos hZ)

/-- **THEOREM** (`ModularIsBoost` in diagonal form). The Gibbs weights satisfy
`−log p_β(i) = β H(i) + log Z(β)` on every level of the whole ladder. -/
theorem neg_log_gibbs (i : ι) : -Real.log ((gibbs H β hZ).p i) = β * H i + Real.log (partition H β) := by
  change -Real.log (Real.exp (-(β * H i)) / partition H β) = _
  rw [Real.log_div (Real.exp_pos _).ne' (partition_pos hZ).ne', Real.log_exp]; ring

/-- **THEOREM** (the relative entropy to a Gibbs state). For every state of finite entropy and
finite energy, the relative-entropy series converges and
`D(σ ‖ ρ_β) = −S(σ) + β ⟨H⟩_σ + log Z(β)`. -/
theorem hasSum_relTerm_gibbs (σ : LadderState ι) (hS : σ.FiniteEntropy) (hE : σ.FiniteEnergy H) :
    HasSum (relTerm σ (gibbs H β hZ))
      (-σ.entropy + β * σ.energy H + Real.log (partition H β)) := by
  have h1 := hS.hasSum.neg
  have h2 := hE.hasSum.mul_left β
  have h3 := σ.hasSum.mul_right (Real.log (partition H β))
  have := (h1.add h2).add h3
  rw [one_mul] at this
  refine this.congr_fun fun i => ?_
  have hl : Real.log ((gibbs H β hZ).p i) = -(β * H i + Real.log (partition H β)) := by
    rw [← neg_log_gibbs hZ i, neg_neg]
  simp only [relTerm, hl, Real.negMulLog]
  ring

theorem relEnt_gibbs (σ : LadderState ι) (hS : σ.FiniteEntropy) (hE : σ.FiniteEnergy H) :
    relEnt σ (gibbs H β hZ) = -σ.entropy + β * σ.energy H + Real.log (partition H β) :=
  (hasSum_relTerm_gibbs hZ σ hS hE).tsum_eq

theorem summable_relTerm_gibbs (σ : LadderState ι) (hS : σ.FiniteEntropy) (hE : σ.FiniteEnergy H) :
    Summable (relTerm σ (gibbs H β hZ)) :=
  (hasSum_relTerm_gibbs hZ σ hS hE).summable

include hZ in
/-- **THEOREM** (Gibbs variational principle on the ladder). Every state of finite entropy and
energy has `S(σ) ≤ β ⟨H⟩_σ + log Z(β)`, for every `β` at which `Z` converges. -/
theorem entropy_le_gibbs (σ : LadderState ι) (hS : σ.FiniteEntropy) (hE : σ.FiniteEnergy H) :
    σ.entropy ≤ β * σ.energy H + Real.log (partition H β) := by
  have := relEnt_nonneg σ _ (gibbs_faithful hZ) (summable_relTerm_gibbs hZ σ hS hE)
  rw [relEnt_gibbs hZ σ hS hE] at this
  linarith

/-- The Gibbs state's entropy series converges when its energy does. -/
theorem gibbs_finiteEntropy (hE : (gibbs H β hZ).FiniteEnergy H) :
    (gibbs H β hZ).FiniteEntropy := by
  have h := (hE.mul_left β).add ((gibbs H β hZ).summable.mul_right (Real.log (partition H β)))
  refine h.congr fun i => ?_
  have hl : Real.log ((gibbs H β hZ).p i) = -(β * H i + Real.log (partition H β)) := by
    rw [← neg_log_gibbs hZ i, neg_neg]
  simp only [Real.negMulLog, hl]
  ring

/-- **THEOREM**. The Gibbs state's entropy: `S(ρ_β) = β ⟨H⟩_β + log Z(β)`. -/
theorem gibbs_entropy (hE : (gibbs H β hZ).FiniteEnergy H) :
    (gibbs H β hZ).entropy = β * (gibbs H β hZ).energy H + Real.log (partition H β) := by
  have h := relEnt_gibbs hZ (gibbs H β hZ) (gibbs_finiteEntropy hZ hE) hE
  have h0 : relEnt (gibbs H β hZ) (gibbs H β hZ) = 0 := by
    unfold relEnt relTerm; simp
  linarith

/-- **THEOREM** (the first law on the whole ladder, exact). For every state of finite entropy and
energy, `ΔS = β Δ⟨H⟩ − D(σ ‖ ρ_β)`, the reference being the Gibbs state. -/
theorem first_law (hE0 : (gibbs H β hZ).FiniteEnergy H) (σ : LadderState ι)
    (hS : σ.FiniteEntropy) (hE : σ.FiniteEnergy H) :
    σ.entropy - (gibbs H β hZ).entropy =
      β * (σ.energy H - (gibbs H β hZ).energy H) - relEnt σ (gibbs H β hZ) := by
  rw [relEnt_gibbs hZ σ hS hE, gibbs_entropy hZ hE0]; ring

end Gibbs

/-! ## §2. One mode on its whole ladder -/

section OneMode

open Unification.Unruh LadderState

/-- The level count of one mode, `n ↦ n`. -/
def quanta (n : ℕ) : ℝ := n

/-- One mode's geometric state on the whole ladder: weights `(1 − q) qⁿ` (section AJ's
`continued_weights`), no truncation. -/
def geom (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) : LadderState ℕ where
  p := schmidtCoeffSq q
  nonneg n := mul_nonneg (by linarith) (pow_nonneg hq0 n)
  hasSum := hasSum_schmidt q hq0 hq1

variable {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)

/-- **THEOREM** (the mean occupation). `Σ (1 − q) qⁿ n = q/(1 − q)`. -/
theorem hasSum_geom_quanta :
    HasSum (fun n => (geom q hq0 hq1).p n * quanta n) (meanOccupation q) := by
  have hn : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hn).mul_left (1 - q)
  have hne : 1 - q ≠ 0 := by linarith
  have hv : (1 - q) * (q / (1 - q) ^ 2) = meanOccupation q := by
    unfold meanOccupation; field_simp
  rw [hv] at h
  refine h.congr_fun fun n => ?_
  simp only [geom, schmidtCoeffSq, quanta]; ring

theorem geom_finiteEnergy : (geom q hq0 hq1).FiniteEnergy quanta :=
  (hasSum_geom_quanta hq0 hq1).summable

theorem geom_energy : (geom q hq0 hq1).energy quanta = meanOccupation q :=
  (hasSum_geom_quanta hq0 hq1).tsum_eq

/-- **THEOREM** (the entropy, in closed form). For `0 < q < 1` the entropy series converges and
`S = (n̄ + 1) log(n̄ + 1) − n̄ log n̄`, `n̄ = q/(1 − q)` (Bose entropy). -/
theorem hasSum_geom_entropy (hq : 0 < q) :
    HasSum (fun n => Real.negMulLog ((geom q hq0 hq1).p n)) (boseEntropy (meanOccupation q)) := by
  have h := (hasSum_schmidt_log q hq hq1).neg
  rw [boseEntropy_eq_logForm q hq hq1]
  convert h using 1
  · funext n; simp [geom, Real.negMulLog]
  · ring

theorem geom_finiteEntropy (hq : 0 < q) : (geom q hq0 hq1).FiniteEntropy :=
  (hasSum_geom_entropy hq0 hq1 hq).summable

theorem geom_entropy (hq : 0 < q) :
    (geom q hq0 hq1).entropy = boseEntropy (meanOccupation q) :=
  (hasSum_geom_entropy hq0 hq1 hq).tsum_eq

theorem geom_faithful (hq : 0 < q) : (geom q hq0 hq1).Faithful :=
  fun n => schmidt_pos q hq hq1 n

/-- **THEOREM** (the second moment). `Σ (1 − q) qⁿ n² = n̄ (2n̄ + 1)`, so the variance of the level
count is `n̄ (n̄ + 1)`. -/
theorem hasSum_geom_sq :
    HasSum (fun n => (geom q hq0 hq1).p n * quanta n ^ 2)
      (meanOccupation q * (2 * meanOccupation q + 1)) := by
  have hn : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
  have hne : 1 - q ≠ 0 := by linarith
  have h2 := hasSum_choose_mul_geometric_of_norm_lt_one 2 hn
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hn
  have h0 := hasSum_geometric_of_lt_one hq0 hq1
  have h := ((h2.mul_left (2 * (1 - q))).sub (h1.mul_left (3 * (1 - q)))).sub
    (h0.mul_left (2 * (1 - q)))
  have hv : 2 * (1 - q) * (1 / (1 - q) ^ (2 + 1)) - 3 * (1 - q) * (q / (1 - q) ^ 2) -
      2 * (1 - q) * (1 - q)⁻¹ = meanOccupation q * (2 * meanOccupation q + 1) := by
    unfold meanOccupation; field_simp; ring
  rw [hv] at h
  refine h.congr_fun fun n => ?_
  simp only [geom, schmidtCoeffSq, quanta]
  have hc : ((n + 2).choose 2 : ℝ) = ((n : ℝ) + 2) * ((n : ℝ) + 1) / 2 := by
    rw [Nat.cast_choose_two]; push_cast; ring
  rw [hc]; ring

/-- **THEOREM** (the variance). `⟨n²⟩ − ⟨n⟩² = n̄ (n̄ + 1)`. -/
theorem geom_variance :
    (∑' n, (geom q hq0 hq1).p n * quanta n ^ 2) - (geom q hq0 hq1).energy quanta ^ 2 =
      meanOccupation q * (meanOccupation q + 1) := by
  rw [(hasSum_geom_sq hq0 hq1).tsum_eq, geom_energy]; ring

end OneMode

/-! ## §2b. The Gibbs state of a linear charge is the geometric state -/

section Linear

open Unification.Unruh LadderState

/-- **THEOREM**. `Z(β)` of the charge `c n` converges for `βc > 0`, and equals `1/(1 − e^{−βc})`. -/
theorem hasSum_partition_linear {c β : ℝ} (h : 0 < β * c) :
    HasSum (fun n : ℕ => Real.exp (-(β * (c * n)))) (1 - Real.exp (-(β * c)))⁻¹ := by
  have hq0 : 0 ≤ Real.exp (-(β * c)) := (Real.exp_pos _).le
  have hq1 : Real.exp (-(β * c)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine (hasSum_geometric_of_lt_one hq0 hq1).congr_fun fun n => ?_
  rw [← Real.exp_nat_mul]; congr 1; ring

theorem partitionSummable_linear {c β : ℝ} (h : 0 < β * c) :
    PartitionSummable (fun n : ℕ => c * n) β :=
  (hasSum_partition_linear h).summable

theorem partition_linear {c β : ℝ} (h : 0 < β * c) :
    partition (fun n : ℕ => c * n) β = (1 - Real.exp (-(β * c)))⁻¹ :=
  (hasSum_partition_linear h).tsum_eq

/-- **THEOREM**. The Gibbs state of the charge `c n` at `β` is the geometric state with
`q = e^{−βc}`, level by level, on the whole ladder. -/
theorem gibbs_linear_p {c β : ℝ} (h : 0 < β * c) (n : ℕ) :
    (gibbs (fun n : ℕ => c * n) β (partitionSummable_linear h)).p n =
      schmidtCoeffSq (Real.exp (-(β * c))) n := by
  change Real.exp (-(β * (c * n))) / partition (fun n : ℕ => c * n) β = _
  rw [partition_linear h, schmidtCoeffSq, div_inv_eq_mul, ← Real.exp_nat_mul]
  rw [show (n : ℝ) * -(β * c) = -(β * (c * n)) by ring]; ring

/-- The wedge mode's boost charge on its whole ladder: `B(n) = (ħω/κ) n`. -/
def wedgeBoost (ħ ω κ : ℝ) (n : ℕ) : ℝ := ħ * ω / κ * n

variable {ħ ω κ : ℝ}

theorem wedge_pos (hħ : 0 < ħ) (hω : 0 < ω) (hκ : 0 < κ) : 0 < 2 * Real.pi / ħ * (ħ * ω / κ) := by
  have := Real.pi_pos
  have : 0 < ħ * ω / κ := by positivity
  positivity

theorem wedge_partitionSummable (hħ : 0 < ħ) (hω : 0 < ω) (hκ : 0 < κ) : PartitionSummable (wedgeBoost ħ ω κ) (2 * Real.pi / ħ) :=
  partitionSummable_linear (wedge_pos hħ hω hκ)

/-- The untruncated cut state of one wedge mode: the Gibbs state of the boost charge at
`β = 2π/ħ` on the whole ladder. -/
def wedgeState (hħ : 0 < ħ) (hω : 0 < ω) (hκ : 0 < κ) : LadderState ℕ :=
  gibbs (wedgeBoost ħ ω κ) (2 * Real.pi / ħ) (wedge_partitionSummable hħ hω hκ)

theorem wedge_exponent (hħ : 0 < ħ) : 2 * Real.pi / ħ * (ħ * ω / κ) = 2 * Real.pi * ω / κ := by
  field_simp [hħ.ne']

/-- **THEOREM** (the untruncated weights are AJ's continued weights). Level by level on the whole
ladder, the Gibbs state of the boost charge at `β = 2π/ħ` has weight `(1 − q) qⁿ`,
`q = e^{−2πω/κ}`, which is `ψ(n, n)²` for every normalised continued pair at `t = |(−1)^{iω/κ}|`. -/
theorem wedgeState_p (hħ : 0 < ħ) (hω : 0 < ω) (hκ : 0 < κ) (n : ℕ) :
    (wedgeState hħ hω hκ).p n = schmidtCoeffSq (rindlerBase ω κ) n := by
  have h := gibbs_linear_p (wedge_pos hħ hω hκ) n
  rw [wedge_exponent hħ, show -(2 * Real.pi * ω / κ) = -2 * Real.pi * ω / κ by ring] at h
  exact h

theorem wedgeState_continued (hħ : 0 < ħ) (hω : 0 < ω) (hκ : 0 < κ) {ψ : RindlerModes.Pair}
    (hψ : RindlerModes.Continued (bogoliubovRatio (ω / κ)) ψ)
    (hnorm : HasSum (fun n => ψ n n ^ 2) 1) (n : ℕ) :
    (wedgeState hħ hω hκ).p n = ψ n n ^ 2 := by
  rw [wedgeState_p, RindlerModes.continued_rindler hω hκ hψ hnorm]

/-- **THEOREM** (`ModularIsBoost` on the whole ladder, diagonal form). On every level,
`−log p(n) = (2π/ħ) B(n) + log Z`, `B(n) = (ħω/κ) n`, `Z = 1/(1 − e^{−2πω/κ})`; one coefficient
`2π/ħ` for every level and every frequency. -/
theorem wedge_modular (hħ : 0 < ħ) (hω : 0 < ω) (hκ : 0 < κ) (n : ℕ) :
    -Real.log ((wedgeState hħ hω hκ).p n) =
      2 * Real.pi / ħ * wedgeBoost ħ ω κ n + Real.log (1 - rindlerBase ω κ)⁻¹ := by
  rw [wedgeState, neg_log_gibbs, show wedgeBoost ħ ω κ = fun n : ℕ => ħ * ω / κ * n from rfl,
    partition_linear (wedge_pos hħ hω hκ), wedge_exponent hħ, rindlerBase,
    show -(2 * Real.pi * ω / κ) = -2 * Real.pi * ω / κ by ring]

end Linear

/-! ## §2c. The truncations converge to the whole ladder -/

section Truncation

open Unification.Unruh LadderState

/-- The truncated sum `Z_N = Σ_{n ≤ N} qⁿ` (the renormalisation of section AJ's truncation). -/
def truncZ (q : ℝ) (N : ℕ) : ℝ := ∑ n ∈ Finset.range (N + 1), q ^ n

/-- The truncated mean level, `Σ_{n ≤ N} n qⁿ / Z_N`. -/
def truncMean (q : ℝ) (N : ℕ) : ℝ := (∑ n ∈ Finset.range (N + 1), (n : ℝ) * q ^ n) / truncZ q N

/-- The truncated entropy, `Σ_{n ≤ N} η(qⁿ / Z_N)`, `η = negMulLog`. -/
def truncEntropy (q : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), Real.negMulLog (q ^ n / truncZ q N)

variable {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)

include hq0 in
theorem truncZ_pos (N : ℕ) : 0 < truncZ q N :=
  Finset.sum_pos' (fun n _ => pow_nonneg hq0 n) ⟨0, by simp, by simp⟩

include hq0 hq1 in
/-- **THEOREM**. `Z_N → 1/(1 − q)`. -/
theorem tendsto_truncZ : Tendsto (truncZ q) atTop (𝓝 (1 - q)⁻¹) :=
  ((hasSum_geometric_of_lt_one hq0 hq1).tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)

include hq0 hq1 in
/-- **THEOREM** (the weights converge). For every level `n`, the truncated weight
`qⁿ / Z_{N+n}` (level `n` is kept once `N + n ≥ n`) tends to `(1 − q) qⁿ`. -/
theorem tendsto_truncWeight (n : ℕ) :
    Tendsto (fun N => q ^ n / truncZ q (N + n)) atTop (𝓝 (schmidtCoeffSq q n)) := by
  have hne : (1 - q)⁻¹ ≠ 0 := inv_ne_zero (by linarith)
  have h := (tendsto_const_nhds (x := q ^ n)).div
    ((tendsto_truncZ hq0 hq1).comp (tendsto_add_atTop_nat n)) hne
  rw [div_inv_eq_mul, mul_comm] at h
  exact h

include hq0 hq1 in
/-- **THEOREM** (the mean converges). `⟨n⟩_N → n̄ = q/(1 − q)`. -/
theorem tendsto_truncMean : Tendsto (truncMean q) atTop (𝓝 (meanOccupation q)) := by
  have hn : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
  have hne : 1 - q ≠ 0 := by linarith
  have h1 := ((hasSum_coe_mul_geometric_of_norm_lt_one hn).tendsto_sum_nat).comp
    (tendsto_add_atTop_nat 1)
  have h := h1.div (tendsto_truncZ hq0 hq1) (inv_ne_zero hne)
  have hv : q / (1 - q) ^ 2 / (1 - q)⁻¹ = meanOccupation q := by
    unfold meanOccupation; field_simp
  rw [hv] at h
  exact h

theorem truncEntropy_eq (hq : 0 < q) (N : ℕ) :
    truncEntropy q N = -Real.log q * truncMean q N + Real.log (truncZ q N) := by
  have hZ := truncZ_pos hq.le N
  have hsum : ∑ n ∈ Finset.range (N + 1), q ^ n / truncZ q N = 1 := by
    rw [← Finset.sum_div]; exact div_self hZ.ne'
  unfold truncEntropy truncMean
  have hterm : ∀ n ∈ Finset.range (N + 1), Real.negMulLog (q ^ n / truncZ q N) =
      -Real.log q * ((n : ℝ) * q ^ n / truncZ q N) + Real.log (truncZ q N) * (q ^ n / truncZ q N) := by
    intro n _
    rw [Real.negMulLog, Real.log_div (pow_pos hq n).ne' hZ.ne', Real.log_pow]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum,
    mul_one, Finset.sum_div]

include hq1 in
/-- **THEOREM** (the entropy converges). `S_N → (n̄ + 1) log(n̄ + 1) − n̄ log n̄`. -/
theorem tendsto_truncEntropy (hq : 0 < q) :
    Tendsto (truncEntropy q) atTop (𝓝 (boseEntropy (meanOccupation q))) := by
  have hne : (1 - q)⁻¹ ≠ 0 := inv_ne_zero (by linarith)
  have h := ((tendsto_const_nhds (x := -Real.log q)).mul (tendsto_truncMean hq.le hq1)).add
    ((tendsto_truncZ hq.le hq1).log hne)
  rw [boseEntropy_eq_logForm q hq hq1]
  rw [Real.log_inv] at h
  have e : truncEntropy q = fun N => -Real.log q * truncMean q N + Real.log (truncZ q N) :=
    funext (truncEntropy_eq hq)
  rw [e]
  convert h using 2
  ring

end Truncation

/-! ## §2d. The library's truncated cut of one wedge mode converges to the untruncated one -/

section LibraryCut

open Unification.Unruh LadderState RindlerModes MeasurementAsErasure
open Unification.RegistrationCore.ModularFlow Unification.RegistrationCore.EntropyFirstLaw

variable (W : WedgeModes Unit)

theorem sum_levels_unit {N : ℕ} (f : ℕ → ℝ) :
    ∑ c : Levels Unit N, f ((c () : ℕ)) = ∑ n ∈ Finset.range (N + 1), f n := by
  rw [← (Equiv.funUnique Unit (Fin (N + 1))).symm.sum_comp]
  simp only [Equiv.funUnique_symm_apply]
  exact Fin.sum_univ_eq_sum_range (fun n => f n) (N + 1)

theorem pairWeight_unit {N : ℕ} (c : Levels Unit N) :
    W.pairWeight c = (1 - W.base ()) * W.base () ^ ((c () : ℕ)) := by
  simp [WedgeModes.pairWeight, schmidtCoeffSq]

/-- **THEOREM**. For one mode, the library's truncated weight (`WedgeModes.truncWeight`) is
`q^{c} / Z_N`. -/
theorem truncWeight_unit {N : ℕ} (c : Levels Unit N) :
    W.truncWeight c = W.base () ^ ((c () : ℕ)) / truncZ (W.base ()) N := by
  have hne : 1 - W.base () ≠ 0 := by linarith [(W.base_mem ()).2]
  rw [WedgeModes.truncWeight, pairWeight_unit]
  simp_rw [pairWeight_unit]
  rw [sum_levels_unit (fun n => (1 - W.base ()) * W.base () ^ n), ← Finset.mul_sum, truncZ,
    mul_div_mul_left _ _ hne]

/-- The untruncated cut state of the one-mode family. -/
def unitState : LadderState ℕ := wedgeState W.ħ_pos (W.ω_pos ()) W.κ_pos

theorem unitState_p (n : ℕ) : (unitState W).p n = schmidtCoeffSq (W.base ()) n := by
  rw [unitState, wedgeState_p, WedgeModes.base_eq_rindler]

/-- **THEOREM** (the library's truncated weights converge, level by level). -/
theorem cut_weight_tendsto (n : ℕ) :
    Tendsto (fun N => W.truncWeight (N := N + n) (fun _ => ⟨n, by omega⟩)) atTop
      (𝓝 ((unitState W).p n)) := by
  simp_rw [truncWeight_unit, unitState_p]
  exact tendsto_truncWeight (W.base_mem ()).1.le (W.base_mem ()).2 n

/-- **THEOREM** (the library's truncated entropy converges to the untruncated entropy). The von
Neumann entropy of `WedgeModes.cutState N` tends to the series entropy of the whole ladder. -/
theorem cut_entropy_tendsto :
    Tendsto (fun N => vonNeumannEntropy (W.cutState N)) atTop (𝓝 (unitState W).entropy) := by
  have hb := W.base_mem ()
  have e : ∀ N, vonNeumannEntropy (W.cutState N) = truncEntropy (W.base ()) N := by
    intro N
    rw [CutStationarity.Witness.entropy_diag (W.cutState N) W.truncWeight rfl]
    simp_rw [truncWeight_unit]
    exact sum_levels_unit (fun n => Real.negMulLog (W.base () ^ n / truncZ (W.base ()) N))
  simp_rw [e]
  have h := tendsto_truncEntropy hb.2 hb.1
  have hS : (unitState W).entropy = boseEntropy (meanOccupation (W.base ())) := by
    have : (unitState W) = geom (W.base ()) hb.1.le hb.2 := by
      cases h' : unitState W with
      | mk p nonneg hasSum =>
        have hp : p = schmidtCoeffSq (W.base ()) := by
          funext n; have := unitState_p W n; rw [h'] at this; exact this
        subst hp; rfl
    rw [this, geom_entropy _ _ hb.1]
  rw [hS]; exact h

/-- **THEOREM** (the library's truncated boost charge converges). `⟨B⟩` of `WedgeModes.cutState N`
tends to `(ħω/κ) n̄`, the mean boost charge of the whole ladder. -/
theorem cut_boost_tendsto :
    Tendsto (fun N => boostCharge (W.modular N) (W.cutState N)) atTop
      (𝓝 (W.ħ * W.ω () / W.κ * meanOccupation (W.base ()))) := by
  have hb := W.base_mem ()
  have e : ∀ N, boostCharge (W.modular N) (W.cutState N) =
      W.ħ * W.ω () / W.κ * truncMean (W.base ()) N := by
    intro N
    rw [W.boostCharge_eq]
    have hd : ∀ c : Levels Unit N, ((W.cutState N).mat c c).re * W.boostEig c =
        W.ħ * W.ω () / W.κ * ((((c () : ℕ) : ℝ)) * W.base () ^ ((c () : ℕ)) / truncZ (W.base ()) N) := by
      intro c
      have : ((W.cutState N).mat c c).re = W.truncWeight c := by
        simp [WedgeModes.cutState, WedgeModes.truncMat]
      rw [this, truncWeight_unit]
      simp [WedgeModes.boostEig]; ring
    rw [Finset.sum_congr rfl fun c _ => hd c, ← Finset.mul_sum]
    rw [sum_levels_unit (fun n => (n : ℝ) * W.base () ^ n / truncZ (W.base ()) N), truncMean,
      Finset.sum_div]
  simp_rw [e]
  exact (tendsto_truncMean hb.1.le hb.2).const_mul _

end LibraryCut

/-! ## §3. One mode: relative entropy to its geometric state, and every charge -/

section OneModeCharge

open Unification.Unruh LadderState

theorem energy_quanta_nonneg (σ : LadderState ℕ) : 0 ≤ σ.energy quanta :=
  tsum_nonneg fun n => mul_nonneg (σ.nonneg n) (Nat.cast_nonneg n)

variable {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
include hq hq1

/-- **THEOREM** (the relative entropy to the geometric state). For every state of finite entropy
and finite mean level, `D(σ ‖ geom q) = −S(σ) − log(1 − q) − log q · ⟨n⟩_σ`. -/
theorem hasSum_relTerm_geom (σ : LadderState ℕ) (hS : σ.FiniteEntropy)
    (hE : σ.FiniteEnergy quanta) :
    HasSum (relTerm σ (geom q hq.le hq1))
      (-σ.entropy - Real.log (1 - q) - Real.log q * σ.energy quanta) := by
  have h := ((hS.hasSum.neg).sub (σ.hasSum.mul_right (Real.log (1 - q)))).sub
    (hE.hasSum.mul_left (Real.log q))
  rw [one_mul] at h
  refine h.congr_fun fun n => ?_
  simp only [relTerm, geom, schmidt_log q hq hq1 n, Real.negMulLog, quanta]
  ring

theorem relEnt_geom (σ : LadderState ℕ) (hS : σ.FiniteEntropy) (hE : σ.FiniteEnergy quanta) :
    relEnt σ (geom q hq.le hq1) = -σ.entropy - Real.log (1 - q) - Real.log q * σ.energy quanta :=
  (hasSum_relTerm_geom hq hq1 σ hS hE).tsum_eq

theorem relEnt_geom_nonneg (σ : LadderState ℕ) (hS : σ.FiniteEntropy)
    (hE : σ.FiniteEnergy quanta) : 0 ≤ relEnt σ (geom q hq.le hq1) :=
  relEnt_nonneg σ _ (geom_faithful hq.le hq1 hq) (hasSum_relTerm_geom hq hq1 σ hS hE).summable

/-- **THEOREM** (the variational bound at any base). `S(σ) ≤ −log(1 − q) − log q · ⟨n⟩_σ`. -/
theorem entropy_le_geom (σ : LadderState ℕ) (hS : σ.FiniteEntropy) (hE : σ.FiniteEnergy quanta) :
    σ.entropy ≤ -Real.log (1 - q) - Real.log q * σ.energy quanta := by
  have := relEnt_geom_nonneg hq hq1 σ hS hE
  rw [relEnt_geom hq hq1 σ hS hE] at this; linarith

/-- **THEOREM** (the first law for one mode, exact, on the whole ladder). With `x = −log q` the
modular energy per quantum and `n̄ = q/(1 − q)`: `S(σ) − S(geom q) = x (⟨n⟩_σ − n̄) − D(σ ‖ geom q)`. -/
theorem geom_first_law (σ : LadderState ℕ) (hS : σ.FiniteEntropy) (hE : σ.FiniteEnergy quanta) :
    σ.entropy - (geom q hq.le hq1).entropy =
      -Real.log q * (σ.energy quanta - meanOccupation q) - relEnt σ (geom q hq.le hq1) := by
  rw [relEnt_geom hq hq1 σ hS hE, geom_entropy hq.le hq1 hq, boseEntropy_eq_logForm q hq hq1]
  ring

omit hq hq1 in
/-- **THEOREM** (one mode's entropy is at most logarithmic in its mean level). Every state of finite
entropy and finite mean level `t` has `S(σ) ≤ log(2 + t) + 1`. -/
theorem entropy_le_log (σ : LadderState ℕ) (hS : σ.FiniteEntropy) (hE : σ.FiniteEnergy quanta) :
    σ.entropy ≤ Real.log (2 + σ.energy quanta) + 1 := by
  set t := σ.energy quanta
  have ht : 0 ≤ t := energy_quanta_nonneg σ
  set q' := (t + 1) / (t + 2)
  have hq' : 0 < q' := by positivity
  have hq'1 : q' < 1 := by rw [div_lt_one (by linarith)]; linarith
  have h := entropy_le_geom hq' hq'1 σ hS hE
  have h1 : -Real.log (1 - q') = Real.log (2 + t) := by
    have : 1 - q' = (t + 2)⁻¹ := by
      rw [show q' = (t + 1) / (t + 2) from rfl]; field_simp; ring
    rw [this, Real.log_inv, neg_neg, add_comm]
  have h2 : -Real.log q' ≤ 1 / (t + 1) := by
    have : -Real.log q' = Real.log ((t + 2) / (t + 1)) := by
      rw [← Real.log_inv, show q' = (t + 1) / (t + 2) from rfl, inv_div]
    rw [this]
    have := Real.log_le_sub_one_of_pos (show 0 < (t + 2) / (t + 1) by positivity)
    have e : (t + 2) / (t + 1) - 1 = 1 / (t + 1) := by field_simp; ring
    linarith
  have h3 : -Real.log q' * t ≤ 1 := by
    calc -Real.log q' * t ≤ 1 / (t + 1) * t := mul_le_mul_of_nonneg_right h2 ht
      _ ≤ 1 := by rw [div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]; linarith
  linarith

/-- **THEOREM** (the remainder is almost all of the charge, every state). For every state of one
mode with finite entropy and mean level `t`, with `Q = x (t − n̄)` the modular energy moved
(`x = −log q`): `D(σ ‖ geom q) ≥ Q − log(2 + t) − 1`. -/
theorem remainder_ge (σ : LadderState ℕ) (hS : σ.FiniteEntropy) (hE : σ.FiniteEnergy quanta) :
    -Real.log q * (σ.energy quanta - meanOccupation q) - Real.log (2 + σ.energy quanta) - 1 ≤
      relEnt σ (geom q hq.le hq1) := by
  have h := geom_first_law hq hq1 σ hS hE
  have h1 := entropy_le_log σ hS hE
  have h2 := (geom q hq.le hq1).entropy_nonneg
  linarith

/-- The base whose mean level is `t`: `q_t = t/(1 + t)`. -/
def baseOf (t : ℝ) : ℝ := t / (1 + t)

omit hq hq1 in
theorem baseOf_mem {t : ℝ} (ht : 0 < t) : 0 < baseOf t ∧ baseOf t < 1 :=
  ⟨by unfold baseOf; positivity, by unfold baseOf; rw [div_lt_one (by linarith)]; linarith⟩

omit hq hq1 in
theorem meanOccupation_baseOf {t : ℝ} (ht : 0 ≤ t) : meanOccupation (baseOf t) = t := by
  unfold meanOccupation baseOf
  have : (1 : ℝ) + t ≠ 0 := by linarith
  field_simp; ring

/-- The geometric state with mean level `t > 0` (a hotter Gibbs state of the same mode). -/
def geomMean (t : ℝ) (ht : 0 < t) : LadderState ℕ :=
  geom (baseOf t) (baseOf_mem ht).1.le (baseOf_mem ht).2

omit hq hq1 in
theorem geomMean_energy {t : ℝ} (ht : 0 < t) : (geomMean t ht).energy quanta = t := by
  rw [geomMean, geom_energy, meanOccupation_baseOf ht.le]

omit hq hq1 in
theorem geomMean_entropy {t : ℝ} (ht : 0 < t) : (geomMean t ht).entropy = boseEntropy t := by
  rw [geomMean, geom_entropy _ _ (baseOf_mem ht).1, meanOccupation_baseOf ht.le]

/-- **THEOREM** (heating raises the entropy). For `t ≥ n̄`, `S(geomMean t) ≥ S(geom q)`. -/
theorem entropy_hotter {t : ℝ} (ht : 0 < t) (hle : meanOccupation q ≤ t) :
    (geom q hq.le hq1).entropy ≤ (geomMean t ht).entropy := by
  obtain ⟨hb0, hb1⟩ := baseOf_mem ht
  have h := entropy_le_geom hb0 hb1 (geom q hq.le hq1) (geom_finiteEntropy hq.le hq1 hq)
    (geom_finiteEnergy hq.le hq1)
  rw [geom_energy] at h
  have hx : 0 ≤ -Real.log (baseOf t) := by
    have := Real.log_neg hb0 hb1; linarith
  rw [geomMean_entropy, ← meanOccupation_baseOf ht.le, boseEntropy_eq_logForm _ hb0 hb1,
    meanOccupation_baseOf ht.le]
  nlinarith

/-- The state that moves modular energy `Q` into one mode: the geometric state with mean level
`n̄ + Q/x`, `x = −log q`. -/
def target (Q : ℝ) (hQ : 0 ≤ Q) : LadderState ℕ :=
  geomMean (meanOccupation q + Q / -Real.log q) (by
    have := meanOccupation_pos q hq hq1
    have : 0 < -Real.log q := by have := Real.log_neg hq hq1; linarith
    positivity)

theorem negLog_pos : 0 < -Real.log q := by have := Real.log_neg hq hq1; linarith

/-- **THEOREM** (step 3: the charge is unbounded, in one object). For every `Q ≥ 0` the state
`target Q` of the one untruncated mode has finite entropy and finite mean level, moves modular
energy exactly `Q = x (⟨n⟩ − n̄)`, and has `0 ≤ D ≤ Q`; exactly
`D = Q − (S_bose(n̄ + Q/x) − S_bose(n̄))`. -/
theorem target_spec (Q : ℝ) (hQ : 0 ≤ Q) :
    (target hq hq1 Q hQ).FiniteEntropy ∧ (target hq hq1 Q hQ).FiniteEnergy quanta ∧
      -Real.log q * ((target hq hq1 Q hQ).energy quanta - meanOccupation q) = Q ∧
      relEnt (target hq hq1 Q hQ) (geom q hq.le hq1) =
        Q - (boseEntropy (meanOccupation q + Q / -Real.log q) - boseEntropy (meanOccupation q)) ∧
      0 ≤ relEnt (target hq hq1 Q hQ) (geom q hq.le hq1) ∧
      relEnt (target hq hq1 Q hQ) (geom q hq.le hq1) ≤ Q := by
  have hx := negLog_pos hq hq1
  set t := meanOccupation q + Q / -Real.log q
  have ht : 0 < t := by have := meanOccupation_pos q hq hq1; positivity
  have hS : (target hq hq1 Q hQ).FiniteEntropy :=
    geom_finiteEntropy (baseOf_mem ht).1.le (baseOf_mem ht).2 (baseOf_mem ht).1
  have hE : (target hq hq1 Q hQ).FiniteEnergy quanta :=
    geom_finiteEnergy (baseOf_mem ht).1.le (baseOf_mem ht).2
  have hen : (target hq hq1 Q hQ).energy quanta = t := geomMean_energy ht
  have hQ' : -Real.log q * ((target hq hq1 Q hQ).energy quanta - meanOccupation q) = Q := by
    have hl : Real.log q ≠ 0 := by intro h; rw [h] at hx; simp at hx
    rw [hen, show t = meanOccupation q + Q / -Real.log q from rfl]; field_simp; ring
  have hfl := geom_first_law hq hq1 _ hS hE
  rw [hQ'] at hfl
  have hent : (target hq hq1 Q hQ).entropy = boseEntropy t := geomMean_entropy ht
  have hD : relEnt (target hq hq1 Q hQ) (geom q hq.le hq1) =
      Q - (boseEntropy t - boseEntropy (meanOccupation q)) := by
    rw [geom_entropy hq.le hq1 hq, hent] at hfl; linarith
  have hhot := entropy_hotter hq hq1 ht (by
    have : 0 ≤ Q / -Real.log q := div_nonneg hQ hx.le
    show meanOccupation q ≤ meanOccupation q + Q / -Real.log q
    linarith)
  refine ⟨hS, hE, hQ', hD, relEnt_geom_nonneg hq hq1 _ hS hE, ?_⟩
  have : (geom q hq.le hq1).entropy ≤ (target hq hq1 Q hQ).entropy := hhot
  linarith

/-- **THEOREM** (the remainder of the hotter states, from below). For `target Q`,
`D ≥ Q − log(2 + n̄ + Q/x) − 1`. -/
theorem target_remainder_ge (Q : ℝ) (hQ : 0 ≤ Q) :
    Q - Real.log (2 + (meanOccupation q + Q / -Real.log q)) - 1 ≤
      relEnt (target hq hq1 Q hQ) (geom q hq.le hq1) := by
  obtain ⟨hS, hE, hQ', -⟩ := target_spec hq hq1 Q hQ
  have h := remainder_ge hq hq1 _ hS hE
  rw [hQ'] at h
  have hen : (target hq hq1 Q hQ).energy quanta = meanOccupation q + Q / -Real.log q :=
    geomMean_energy _
  rw [hen] at h
  exact h

/-- **THEOREM**. `(log(2 + n̄ + Q/x) + 1)/Q → 0` as `Q → ∞`. -/
theorem log_ratio_tendsto :
    Tendsto (fun Q => (Real.log (2 + (meanOccupation q + Q / -Real.log q)) + 1) / Q) atTop (𝓝 0) := by
  have hx := negLog_pos hq hq1
  set a := 2 + meanOccupation q
  have ha : 0 < a := by have := meanOccupation_pos q hq hq1; positivity
  -- `y(Q) = a + Q/x → ∞`
  have hy : Tendsto (fun Q : ℝ => a + Q / -Real.log q) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_div_const hx)
  have h1 : (fun Q : ℝ => Real.log (a + Q / -Real.log q)) =o[atTop] (fun Q => a + Q / -Real.log q) :=
    Real.isLittleO_log_id_atTop.comp_tendsto hy
  have h2 : (fun Q : ℝ => a + Q / -Real.log q) =O[atTop] (fun Q : ℝ => Q) := by
    refine Asymptotics.IsBigO.of_bound (a + 1 / -Real.log q) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with Q hQ
    have hQ0 : 0 ≤ Q := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg hQ0]
    have : Q / -Real.log q = 1 / -Real.log q * Q := by ring
    rw [this]; nlinarith [div_pos one_pos hx]
  have h3 : (fun _ : ℝ => (1 : ℝ)) =o[atTop] (fun Q : ℝ => Q) :=
    Asymptotics.isLittleO_const_id_atTop 1
  have h := (h1.trans_isBigO h2).add h3
  refine (h.tendsto_div_nhds_zero).congr fun Q => ?_
  simp only [a]; ring_nf

/-- **THEOREM** (step 4 for one mode: the remainder becomes all of the charge). Along the hotter
states that move modular energy `Q`, `D/Q → 1` as `Q → ∞`: the entanglement taken,
`ΔS = Q − D`, grows only logarithmically. -/
theorem remainder_ratio_tendsto :
    Tendsto (fun Q => if hQ : 0 ≤ Q then relEnt (target hq hq1 Q hQ) (geom q hq.le hq1) / Q else 0)
      atTop (𝓝 1) := by
  have hl := log_ratio_tendsto hq hq1
  have hlow : Tendsto (fun Q => 1 - (Real.log (2 + (meanOccupation q + Q / -Real.log q)) + 1) / Q)
      atTop (𝓝 1) := by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with Q hQ
    rw [dite_eq_left hQ.le, sub_div' hQ.ne', le_div_iff₀ hQ, div_mul_cancel₀ _ hQ.ne']
    have := target_remainder_ge hq hq1 Q hQ.le
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with Q hQ
    rw [dite_eq_left hQ.le, div_le_one hQ]
    exact (target_spec hq hq1 Q hQ.le).2.2.2.2.2

end OneModeCharge

/-! ## §4. Every rest frame from one object -/

section Frames

open Matrix Unification.Unruh LadderState
open Unification.EntanglementEquilibrium
open Unification.Jacobson (minkowskiMatrix basisVec)

/-- Dust at rest: `T_ab = ρ δ_a0 δ_b0`. -/
def dust (d : ℕ) (ρ : ℝ) : Matrix (Fin d) (Fin d) ℝ := diagonal fun i => if i.val = 0 then ρ else 0

theorem dust_symm (d : ℕ) (ρ : ℝ) : (dust d ρ).IsSymm := by
  rw [dust]; exact (isDiag_diagonal _).isSymm

theorem dust_quad {d : ℕ} (hd : 0 < d) (ρ : ℝ) (u : Fin d → ℝ) :
    u ⬝ᵥ (dust d ρ *ᵥ u) = ρ * u ⟨0, hd⟩ ^ 2 := by
  simp only [dust, dotProduct, mulVec_diagonal]
  rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
  · simp; ring
  · intro b _ hb
    have : b.val ≠ 0 := fun h => hb (Fin.ext h)
    simp [this]
  · simp

/-- **THEOREM**. Dust with `ρ ≠ 0` is not a multiple of the metric. -/
theorem dust_not_vacuum {d : ℕ} (hd : 2 ≤ d) {ρ : ℝ} (hρ : ρ ≠ 0) :
    ¬ ∃ c : ℝ, dust d ρ = c • minkowskiMatrix d := by
  rintro ⟨c, hc⟩
  have h0 := congrFun (congrFun hc ⟨0, by omega⟩) ⟨0, by omega⟩
  have h1 := congrFun (congrFun hc ⟨1, by omega⟩) ⟨1, by omega⟩
  simp [dust, Unification.Jacobson.minkowskiMatrix] at h0 h1
  rw [← h1] at h0; simp at h0; exact hρ h0

/-- **THEOREM** (step 3: every rest frame from one object). Let one untruncated mode carry boost
charge `b > 0` per quantum, with reference the geometric state at base `q`, `0 < q < 1`. For any
symmetric `T`, `X` and `coef > 0` with `T_ab u^a u^b + X ≥ 0` in every rest frame, there is a family
of states of the same mode, one per rest frame, each of finite entropy and finite energy, whose
boost charge moves by exactly `coef (T_ab u^a u^b + X)`. -/
theorem every_frame {d : ℕ} (T : Matrix (Fin d) (Fin d) ℝ) (X coef b : ℝ) (hb : 0 < b)
    (hc : 0 < coef) {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hT : ∀ u : Fin d → ℝ, IsRestFrame u → 0 ≤ u ⬝ᵥ (T *ᵥ u) + X) :
    ∃ σ : (Fin d → ℝ) → LadderState ℕ, ∀ u, IsRestFrame u →
      (σ u).FiniteEntropy ∧ (σ u).FiniteEnergy quanta ∧
      b * ((σ u).energy quanta - meanOccupation q) = coef * (u ⬝ᵥ (T *ᵥ u) + X) ∧
      0 ≤ relEnt (σ u) (geom q hq.le hq1) := by
  have hx := negLog_pos hq hq1
  refine ⟨fun u => target hq hq1 (-Real.log q * (coef * (max (u ⬝ᵥ (T *ᵥ u) + X) 0) / b))
    (by positivity), fun u hu => ?_⟩
  obtain ⟨hS, hE, hQ, -, hD0, -⟩ := target_spec hq hq1
    (-Real.log q * (coef * (max (u ⬝ᵥ (T *ᵥ u) + X) 0) / b)) (by positivity)
  refine ⟨hS, hE, ?_, hD0⟩
  have h1 := mul_left_cancel₀ hx.ne' hQ
  show b * ((target hq hq1 _ _).energy quanta - meanOccupation q) = _
  rw [h1, max_eq_left (hT u hu)]
  field_simp

/-- **THEOREM** (the finite obstruction has no analogue on the ladder). Dust `ρ > 0` (not a multiple
of the metric, `dust_not_vacuum`) has `T_ab u^a u^b ≥ 0` in every rest frame, and one untruncated
mode carries `coef T_ab u^a u^b` in every rest frame (`every_frame`); while for every finite matter
sector and every charge `K`, no family of states carries it
(`CutStationarity.finite_charge_forces_vacuum`). -/
theorem ladder_carries_dust {d : ℕ} (hd : 2 ≤ d) {ρ : ℝ} (hρ : 0 < ρ) (coef b : ℝ) (hb : 0 < b)
    (hc : 0 < coef) {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    (¬ ∃ c : ℝ, dust d ρ = c • minkowskiMatrix d) ∧
    (∃ σ : (Fin d → ℝ) → LadderState ℕ, ∀ u, IsRestFrame u →
      (σ u).FiniteEntropy ∧ (σ u).FiniteEnergy quanta ∧
      b * ((σ u).energy quanta - meanOccupation q) = coef * (u ⬝ᵥ (dust d ρ *ᵥ u) + 0)) ∧
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ₀ : MeasurementAsErasure.DensityMatrix ι)
      (K : Matrix ι ι ℂ), ¬ ∃ σ : (Fin d → ℝ) → MeasurementAsErasure.DensityMatrix ι,
        ∀ u, IsRestFrame u → ((σ u).mat * K).trace.re - (ρ₀.mat * K).trace.re =
          coef * (u ⬝ᵥ (dust d ρ *ᵥ u) + 0)) := by
  refine ⟨dust_not_vacuum hd hρ.ne', ?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := every_frame (dust d ρ) 0 coef b hb hc hq hq1 fun u _ => by
      rw [dust_quad (by omega), add_zero]; positivity
    exact ⟨σ, fun u hu => ⟨(hσ u hu).1, (hσ u hu).2.1, (hσ u hu).2.2.1⟩⟩
  · intro ι _ _ ρ₀ K ⟨σ, hσ⟩
    exact dust_not_vacuum hd hρ.ne' (CutStationarity.finite_charge_forces_vacuum hd (dust d ρ)
      (dust_symm d ρ) 0 coef hc ρ₀ K σ hσ)

end Frames

/-! ## §5. Independent ladders: products, and `m` modes -/

section Product

open LadderState

variable {α β : Type*}

/-- **THEOREM**. Two convergent real series multiply over the product of their index sets. -/
theorem hasSum_mul_prod {f : α → ℝ} {g : β → ℝ} {a b : ℝ} (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun x : α × β => f x.1 * g x.2) (a * b) := by
  have hfn : Summable fun x => ‖f x‖ := by
    simpa only [Real.norm_eq_abs] using hf.summable.abs
  have hgn : Summable fun x => ‖g x‖ := by
    simpa only [Real.norm_eq_abs] using hg.summable.abs
  rw [← hf.tsum_eq, ← hg.tsum_eq, tsum_mul_tsum_of_summable_norm hfn hgn]
  exact (summable_mul_of_summable_norm hfn hgn).hasSum

/-- Two independent ladders: the product weights on the joint levels. -/
def LadderState.prod (σ : LadderState α) (τ : LadderState β) : LadderState (α × β) where
  p x := σ.p x.1 * τ.p x.2
  nonneg x := mul_nonneg (σ.nonneg _) (τ.nonneg _)
  hasSum := by simpa using hasSum_mul_prod σ.hasSum τ.hasSum

variable (σ ρ : LadderState α) (τ π : LadderState β)

/-- **THEOREM** (entropy adds). -/
theorem hasSum_entropy_prod (hσ : σ.FiniteEntropy) (hτ : τ.FiniteEntropy) :
    HasSum (fun x => Real.negMulLog ((σ.prod τ).p x)) (σ.entropy + τ.entropy) := by
  have h := (hasSum_mul_prod hσ.hasSum τ.hasSum).add (hasSum_mul_prod σ.hasSum hτ.hasSum)
  rw [mul_one, one_mul] at h
  refine h.congr_fun fun x => ?_
  simp only [LadderState.prod, Real.negMulLog_mul]; ring

theorem prod_finiteEntropy (hσ : σ.FiniteEntropy) (hτ : τ.FiniteEntropy) :
    (σ.prod τ).FiniteEntropy := (hasSum_entropy_prod σ τ hσ hτ).summable

theorem entropy_prod (hσ : σ.FiniteEntropy) (hτ : τ.FiniteEntropy) :
    (σ.prod τ).entropy = σ.entropy + τ.entropy := (hasSum_entropy_prod σ τ hσ hτ).tsum_eq

/-- **THEOREM** (energy adds). For `H(a, b) = H₁ a + H₂ b`. -/
theorem hasSum_energy_prod (H₁ : α → ℝ) (H₂ : β → ℝ) (h₁ : σ.FiniteEnergy H₁)
    (h₂ : τ.FiniteEnergy H₂) :
    HasSum (fun x => (σ.prod τ).p x * (H₁ x.1 + H₂ x.2)) (σ.energy H₁ + τ.energy H₂) := by
  have h := (hasSum_mul_prod h₁.hasSum τ.hasSum).add (hasSum_mul_prod σ.hasSum h₂.hasSum)
  rw [mul_one, one_mul] at h
  refine h.congr_fun fun x => ?_
  simp only [LadderState.prod]; ring

theorem relTerm_prod (hρ : ρ.Faithful) (hπ : π.Faithful) (x : α × β) :
    relTerm (σ.prod τ) (ρ.prod π) x =
      relTerm σ ρ x.1 * τ.p x.2 + σ.p x.1 * relTerm τ π x.2 := by
  simp only [relTerm, LadderState.prod]
  rcases (σ.nonneg x.1).eq_or_lt with h1 | h1
  · rw [← h1]; simp
  rcases (τ.nonneg x.2).eq_or_lt with h2 | h2
  · rw [← h2]; simp
  rw [Real.log_mul h1.ne' h2.ne', Real.log_mul (hρ x.1).ne' (hπ x.2).ne']
  ring

/-- **THEOREM** (relative entropy adds over independent ladders). -/
theorem hasSum_relTerm_prod (hρ : ρ.Faithful) (hπ : π.Faithful) (h₁ : Summable (relTerm σ ρ))
    (h₂ : Summable (relTerm τ π)) :
    HasSum (relTerm (σ.prod τ) (ρ.prod π)) (relEnt σ ρ + relEnt τ π) := by
  have h := (hasSum_mul_prod h₁.hasSum τ.hasSum).add (hasSum_mul_prod σ.hasSum h₂.hasSum)
  rw [mul_one, one_mul] at h
  exact h.congr_fun fun x => relTerm_prod σ ρ τ π hρ hπ x

theorem prod_faithful (hρ : ρ.Faithful) (hπ : π.Faithful) : (ρ.prod π).Faithful :=
  fun x => mul_pos (hρ x.1) (hπ x.2)

end Product

section ManyModes

open Unification.Unruh LadderState

/-- The levels of `m` modes: `Modes 0 = Unit`, `Modes (m + 1) = Modes m × ℕ`. -/
def Modes : ℕ → Type
  | 0 => Unit
  | m + 1 => Modes m × ℕ

instance modesNonempty : ∀ m, Nonempty (Modes m)
  | 0 => ⟨()⟩
  | m + 1 => by
    have := modesNonempty m
    exact ⟨(Classical.arbitrary (Modes m), 0)⟩

instance : Fintype (Modes 0) := inferInstanceAs (Fintype Unit)

/-- The total level count of `m` modes. -/
def totalN : (m : ℕ) → Modes m → ℕ
  | 0, _ => 0
  | m + 1, x => totalN m x.1 + x.2

/-- The one state of no modes. -/
def noModes : LadderState Unit where
  p _ := 1
  nonneg _ := zero_le_one
  hasSum := by simp

/-- A state of each mode, independent: `σ^{⊗m}`. -/
def LadderState.pow (σ : LadderState ℕ) : (m : ℕ) → LadderState (Modes m)
  | 0 => noModes
  | m + 1 => (LadderState.pow σ m).prod σ

/-- `m` independent modes, each in the geometric state at base `q`. -/
def geomPow (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) : LadderState (Modes m) :=
  LadderState.pow (geom q hq0 hq1) m

end ManyModes

section ManyModesFacts

open Unification.Unruh LadderState

/-- The total level count as a real number. -/
def totalQ (m : ℕ) (c : Modes m) : ℝ := totalN m c

variable {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
include hq hq1

/-- **THEOREM**. `m` geometric modes: weight `(1 − q)^m q^{N(c)}`, `N` the total level count. -/
theorem geomPow_p : ∀ (m : ℕ) (c : Modes m),
    (geomPow q hq.le hq1 m).p c = (1 - q) ^ m * q ^ totalN m c
  | 0, _ => by simp [geomPow, LadderState.pow, noModes, totalN]
  | m + 1, c => by
    change (geomPow q hq.le hq1 m).p c.1 * schmidtCoeffSq q c.2 = _
    rw [geomPow_p m c.1, schmidtCoeffSq, totalN, pow_add, pow_succ]; ring

theorem geomPow_log (m : ℕ) (c : Modes m) :
    Real.log ((geomPow q hq.le hq1 m).p c) = m * Real.log (1 - q) + totalQ m c * Real.log q := by
  rw [geomPow_p hq hq1, Real.log_mul (pow_pos (by linarith) m).ne' (pow_pos hq _).ne',
    Real.log_pow, Real.log_pow, totalQ]

theorem geomPow_faithful (m : ℕ) : (geomPow q hq.le hq1 m).Faithful := fun c => by
  rw [geomPow_p hq hq1]; exact mul_pos (pow_pos (by linarith) m) (pow_pos hq _)

/-- **THEOREM** (the relative entropy to `m` geometric modes). -/
theorem hasSum_relTerm_geomPow (m : ℕ) (σ : LadderState (Modes m)) (hS : σ.FiniteEntropy)
    (hE : σ.FiniteEnergy (totalQ m)) :
    HasSum (relTerm σ (geomPow q hq.le hq1 m))
      (-σ.entropy - m * Real.log (1 - q) - Real.log q * σ.energy (totalQ m)) := by
  have h := ((hS.hasSum.neg).sub (σ.hasSum.mul_right (m * Real.log (1 - q)))).sub
    (hE.hasSum.mul_left (Real.log q))
  rw [one_mul] at h
  refine h.congr_fun fun c => ?_
  simp only [relTerm, geomPow_log hq hq1, Real.negMulLog]
  ring

/-- **THEOREM** (the variational bound for `m` modes). -/
theorem entropy_le_geomPow (m : ℕ) (σ : LadderState (Modes m)) (hS : σ.FiniteEntropy)
    (hE : σ.FiniteEnergy (totalQ m)) :
    σ.entropy ≤ -(m * Real.log (1 - q)) - Real.log q * σ.energy (totalQ m) := by
  have h := relEnt_nonneg σ _ (geomPow_faithful hq hq1 m)
    (hasSum_relTerm_geomPow hq hq1 m σ hS hE).summable
  rw [relEnt, (hasSum_relTerm_geomPow hq hq1 m σ hS hE).tsum_eq] at h
  linarith

omit hq hq1 in
theorem energy_totalQ_nonneg (m : ℕ) (σ : LadderState (Modes m)) : 0 ≤ σ.energy (totalQ m) :=
  tsum_nonneg fun c => mul_nonneg (σ.nonneg c) (Nat.cast_nonneg _)

omit hq hq1 in
/-- **THEOREM** (`m` modes hold at most `m (log(2 + t/m) + 1)`). Every state of `m ≥ 1` untruncated
modes with finite entropy and total mean level `t` has `S(σ) ≤ m log(2 + t/m) + m`: for a fixed
number of modes the entropy is logarithmic in the energy. -/
theorem entropy_le_log_modes (m : ℕ) (hm : 1 ≤ m) (σ : LadderState (Modes m))
    (hS : σ.FiniteEntropy) (hE : σ.FiniteEnergy (totalQ m)) :
    σ.entropy ≤ m * Real.log (2 + σ.energy (totalQ m) / m) + m := by
  set t := σ.energy (totalQ m)
  have ht : 0 ≤ t := energy_totalQ_nonneg m σ
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set s := t / m
  have hs : 0 ≤ s := div_nonneg ht hm0.le
  set q' := (s + 1) / (s + 2)
  have hq' : 0 < q' := by positivity
  have hq'1 : q' < 1 := by rw [div_lt_one (by linarith)]; linarith
  have h := entropy_le_geomPow hq' hq'1 m σ hS hE
  have h1 : -(m * Real.log (1 - q')) = m * Real.log (2 + s) := by
    have : 1 - q' = (s + 2)⁻¹ := by
      rw [show q' = (s + 1) / (s + 2) from rfl]; field_simp; ring
    rw [this, Real.log_inv, add_comm s 2]; ring
  have h2 : -Real.log q' ≤ 1 / (s + 1) := by
    have : -Real.log q' = Real.log ((s + 2) / (s + 1)) := by
      rw [← Real.log_inv, show q' = (s + 1) / (s + 2) from rfl, inv_div]
    rw [this]
    have := Real.log_le_sub_one_of_pos (show 0 < (s + 2) / (s + 1) by positivity)
    have e : (s + 2) / (s + 1) - 1 = 1 / (s + 1) := by field_simp; ring
    linarith
  have h3 : -Real.log q' * t ≤ m := by
    have ht' : t = m * s := by rw [show s = t / m from rfl]; field_simp
    calc -Real.log q' * t ≤ 1 / (s + 1) * t := mul_le_mul_of_nonneg_right h2 ht
      _ = m * (s / (s + 1)) := by rw [ht']; field_simp
      _ ≤ m * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ hm0.le
          rw [div_le_one (by linarith)]; linarith
      _ = m := mul_one _
  linarith

/-! Independent copies: `σ^{⊗m}` against `ρ^{⊗m}`. -/

omit hq hq1 in
theorem pow_finite (σ : LadderState ℕ) (hS : σ.FiniteEntropy) (hE : σ.FiniteEnergy quanta) :
    ∀ m, (σ.pow m).FiniteEntropy ∧ (σ.pow m).FiniteEnergy (totalQ m) ∧
      (σ.pow m).entropy = m * σ.entropy ∧ (σ.pow m).energy (totalQ m) = m * σ.energy quanta
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact Summable.of_finite
    · exact Summable.of_finite
    · simp [LadderState.entropy, LadderState.pow, noModes]
    · simp [LadderState.energy, LadderState.pow, noModes, totalQ, totalN]
  | m + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := pow_finite σ hS hE m
    have hEp := hasSum_energy_prod (σ.pow m) σ (totalQ m) quanta h2 hE
    have hEp' : HasSum (fun x => (σ.pow (m + 1)).p x * totalQ (m + 1) x)
        ((σ.pow m).energy (totalQ m) + σ.energy quanta) := by
      refine hEp.congr_fun fun x => ?_
      simp [LadderState.pow, totalQ, totalN, quanta]
    refine ⟨prod_finiteEntropy _ _ h1 hS, hEp'.summable, ?_, ?_⟩
    · change ((σ.pow m).prod σ).entropy = _
      rw [entropy_prod _ _ h1 hS, h3]; push_cast; ring
    · rw [LadderState.energy, hEp'.tsum_eq, h4]; push_cast; ring

omit hq hq1 in
theorem pow_faithful (ρ : LadderState ℕ) (hρ : ρ.Faithful) : ∀ m, (ρ.pow m).Faithful
  | 0 => fun _ => by simp [LadderState.pow, noModes]
  | m + 1 => prod_faithful _ _ (pow_faithful ρ hρ m) hρ

omit hq hq1 in
/-- **THEOREM** (the remainder adds over independent modes). -/
theorem relEnt_pow (σ ρ : LadderState ℕ) (hρ : ρ.Faithful) (hs : Summable (relTerm σ ρ)) :
    ∀ m, Summable (relTerm (σ.pow m) (ρ.pow m)) ∧ relEnt (σ.pow m) (ρ.pow m) = m * relEnt σ ρ
  | 0 => ⟨Summable.of_finite, by simp [relEnt, relTerm, LadderState.pow, noModes]⟩
  | m + 1 => by
    obtain ⟨h1, h2⟩ := relEnt_pow σ ρ hρ hs m
    have h := hasSum_relTerm_prod (σ.pow m) (ρ.pow m) σ ρ (pow_faithful ρ hρ m) hρ h1 hs
    refine ⟨h.summable, ?_⟩
    change relEnt ((σ.pow m).prod σ) ((ρ.pow m).prod ρ) = _
    rw [relEnt, h.tsum_eq, h2]; push_cast; ring

/-- **THEOREM** (the remainder of the hotter state, from above: the heat-capacity regime). With
`x = −log q` and `C = x² n̄ (n̄ + 1)` (the heat capacity in nats), `D(target Q ‖ geom q) ≤ Q²/C`. -/
theorem target_remainder_le (Q : ℝ) (hQ : 0 ≤ Q) :
    relEnt (target hq hq1 Q hQ) (geom q hq.le hq1) ≤
      Q ^ 2 / ((-Real.log q) ^ 2 * (meanOccupation q * (meanOccupation q + 1))) := by
  have hx := negLog_pos hq hq1
  set n := meanOccupation q
  have hn : 0 < n := meanOccupation_pos q hq hq1
  set h := Q / -Real.log q
  have hh : 0 ≤ h := div_nonneg hQ hx.le
  set t := n + h
  have ht : 0 < t := by positivity
  obtain ⟨hb0, hb1⟩ := baseOf_mem ht
  obtain ⟨hS, hE, hQ', hD, -⟩ := target_spec hq hq1 Q hQ
  -- `ΔS ≥ x_t h`, `x_t = −log q_t`
  have hv := entropy_le_geom hb0 hb1 (geom q hq.le hq1) (geom_finiteEntropy hq.le hq1 hq)
    (geom_finiteEnergy hq.le hq1)
  rw [geom_energy, geom_entropy hq.le hq1 hq] at hv
  have hbt : boseEntropy t = -Real.log (1 - baseOf t) - t * Real.log (baseOf t) := by
    have := boseEntropy_eq_logForm (baseOf t) hb0 hb1
    rwa [meanOccupation_baseOf ht.le] at this
  have hDS : relEnt (target hq hq1 Q hQ) (geom q hq.le hq1) ≤
      (-Real.log q + Real.log (baseOf t)) * h := by
    rw [hD, hbt]
    have hl : Real.log q ≠ 0 := by intro e; rw [e] at hx; simp at hx
    have hQe : Q = -Real.log q * h := by
      rw [show h = Q / -Real.log q from rfl]; field_simp
    rw [show t = n + h from rfl] at hv ⊢
    nlinarith
  -- `x − x_t = log(q_t/q) ≤ h/(n(n + 1))`
  have hqn : q = n / (1 + n) := by
    rw [show n = meanOccupation q from rfl, meanOccupation]
    have : 1 - q ≠ 0 := by linarith
    field_simp; ring
  have hgap : -Real.log q + Real.log (baseOf t) ≤ h / (n * (n + 1)) := by
    have hpos : 0 < baseOf t / q := div_pos hb0 hq
    have hl := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_div hb0.ne' hq.ne'] at hl
    have e : baseOf t / q - 1 = h / (n * (1 + t)) := by
      rw [hqn, baseOf, show t = n + h from rfl]; field_simp; ring
    rw [e] at hl
    have : h / (n * (1 + t)) ≤ h / (n * (n + 1)) := by
      apply div_le_div_of_nonneg_left hh (by positivity)
      rw [show t = n + h from rfl]; nlinarith
    linarith
  calc relEnt (target hq hq1 Q hQ) (geom q hq.le hq1)
      ≤ (-Real.log q + Real.log (baseOf t)) * h := hDS
    _ ≤ h / (n * (n + 1)) * h := mul_le_mul_of_nonneg_right hgap hh
    _ = Q ^ 2 / ((-Real.log q) ^ 2 * (n * (n + 1))) := by
        rw [show h = Q / -Real.log q from rfl]; field_simp

/-- **THEOREM** (many modes share the charge: the remainder per mode). Moving modular energy `Q`
into `m ≥ 1` independent modes, each taking `Q/m` (`(target (Q/m))^{⊗m}`): the move is exact,
`x (⟨N⟩ − m n̄) = Q`, and `D_total = m D_1(Q/m) ≤ Q²/(m C)`: at fixed `Q` the remainder vanishes as
`m → ∞` (against `remainder_ge_modes`: at fixed `m` it is almost all of a large charge). -/
theorem many_modes (m : ℕ) (hm : 1 ≤ m) (Q : ℝ) (hQ : 0 ≤ Q) :
    let σ := (target hq hq1 (Q / m) (div_nonneg hQ (Nat.cast_nonneg m))).pow m;
    -Real.log q * (σ.energy (totalQ m) - m * meanOccupation q) = Q ∧
      relEnt σ ((geom q hq.le hq1).pow m) ≤
        Q ^ 2 / (m * ((-Real.log q) ^ 2 * (meanOccupation q * (meanOccupation q + 1)))) := by
  intro σ
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hQm : 0 ≤ Q / m := div_nonneg hQ hm0.le
  obtain ⟨hS, hE, hQ', -, -, -⟩ := target_spec hq hq1 (Q / m) hQm
  obtain ⟨-, -, -, hen⟩ := pow_finite _ hS hE m
  have hrel := relEnt_pow (target hq hq1 (Q / m) hQm) (geom q hq.le hq1)
    (geom_faithful hq.le hq1 hq) (hasSum_relTerm_geom hq hq1 _ hS hE).summable m
  have hle := target_remainder_le hq hq1 (Q / m) hQm
  refine ⟨?_, ?_⟩
  · change -Real.log q * (((target hq hq1 (Q / m) hQm).pow m).energy (totalQ m) - _) = Q
    rw [hen]
    have : -Real.log q * ((target hq hq1 (Q / m) hQm).energy quanta - meanOccupation q) = Q / m := hQ'
    have e : -Real.log q * (m * (target hq hq1 (Q / m) hQm).energy quanta - m * meanOccupation q) =
        m * (-Real.log q * ((target hq hq1 (Q / m) hQm).energy quanta - meanOccupation q)) := by ring
    rw [e, this]; field_simp
  · change relEnt ((target hq hq1 (Q / m) hQm).pow m) _ ≤ _
    rw [hrel.2]
    have hC : 0 < (-Real.log q) ^ 2 * (meanOccupation q * (meanOccupation q + 1)) := by
      have := negLog_pos hq hq1; have := meanOccupation_pos q hq hq1; positivity
    calc (m : ℝ) * relEnt (target hq hq1 (Q / m) hQm) (geom q hq.le hq1)
        ≤ m * ((Q / m) ^ 2 / ((-Real.log q) ^ 2 * (meanOccupation q * (meanOccupation q + 1)))) :=
          mul_le_mul_of_nonneg_left hle hm0.le
      _ = _ := by field_simp

/-- **THEOREM** (`m` modes: the remainder is almost all of a large charge). Every state of `m ≥ 1`
untruncated modes with finite entropy and total mean level `t`, moving modular energy
`Q = x (t − m n̄)` against `m` geometric modes, has `D ≥ Q − m log(2 + t/m) − m`. -/
theorem remainder_ge_modes (m : ℕ) (hm : 1 ≤ m) (σ : LadderState (Modes m))
    (hS : σ.FiniteEntropy) (hE : σ.FiniteEnergy (totalQ m)) :
    -Real.log q * (σ.energy (totalQ m) - m * meanOccupation q) -
        (m * Real.log (2 + σ.energy (totalQ m) / m) + m) ≤
      relEnt σ (geomPow q hq.le hq1 m) := by
  rw [relEnt, (hasSum_relTerm_geomPow hq hq1 m σ hS hE).tsum_eq]
  have h1 := entropy_le_log_modes m hm σ hS hE
  have hb : 0 ≤ -Real.log (1 - q) - meanOccupation q * Real.log q := by
    rw [← boseEntropy_eq_logForm q hq hq1, ← geom_entropy hq.le hq1 hq]
    exact (geom q hq.le hq1).entropy_nonneg
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith [mul_nonneg hm0 hb]

end ManyModesFacts

/-! ## §6. Forms that grow at most linearly along rest frames -/

section Growth

open Matrix
open Unification.EntanglementEquilibrium
open Unification.Jacobson (minkowskiMatrix basisVec minkowskiMatrix_isSymm)
open CutEquilibrium (boostA boostB boostProbe tiltProbe z0 boostProbe_rest tiltProbe_rest
  boostProbe_quad tiltProbe_quad boostA_pos)

/-- **THEOREM**. If `|k² Q + R + T/k²| ≤ A + B k` for all `k ≥ 1`, then `Q = 0`. -/
theorem quad_coef_zero_lin (Q R T A B : ℝ)
    (h : ∀ k : ℝ, 1 ≤ k → |k ^ 2 * Q + R + T / k ^ 2| ≤ A + B * k) : Q = 0 := by
  by_contra hQ
  have hQp : 0 < |Q| := abs_pos.mpr hQ
  set C := |A| + B + |R| + |T|
  set k : ℝ := max 1 ((C + 1) / |Q|) with hk
  have hk1 : 1 ≤ k := le_max_left _ _
  have hkQ : C + 1 ≤ k * |Q| := by
    have := le_max_right 1 ((C + 1) / |Q|)
    rw [← hk, div_le_iff₀ hQp] at this
    exact this
  have hk2pos : 0 < k ^ 2 := by positivity
  have hT : |T / k ^ 2| ≤ |T| := by
    rw [abs_div, abs_of_pos hk2pos]
    exact div_le_self (abs_nonneg _) (by nlinarith)
  have hb := h k hk1
  have htri : |k ^ 2 * Q| ≤ |k ^ 2 * Q + R + T / k ^ 2| + |R| + |T / k ^ 2| := by
    have e : k ^ 2 * Q = (k ^ 2 * Q + R + T / k ^ 2) - R - T / k ^ 2 := by ring
    calc |k ^ 2 * Q| = |(k ^ 2 * Q + R + T / k ^ 2) - R - T / k ^ 2| := by rw [← e]
      _ ≤ |(k ^ 2 * Q + R + T / k ^ 2) - R| + |T / k ^ 2| := abs_sub _ _
      _ ≤ |k ^ 2 * Q + R + T / k ^ 2| + |R| + |T / k ^ 2| := by
          linarith [abs_sub (k ^ 2 * Q + R + T / k ^ 2) R]
  have habs : |k ^ 2 * Q| = k * (k * |Q|) := by rw [abs_mul, abs_of_pos hk2pos]; ring
  have hkk : k * (C + 1) ≤ k * (k * |Q|) := mul_le_mul_of_nonneg_left hkQ (by linarith)
  have hA : A ≤ |A| * k := (le_abs_self A).trans (le_mul_of_one_le_right (abs_nonneg _) hk1)
  have hR : |R| ≤ |R| * k := le_mul_of_one_le_right (abs_nonneg _) hk1
  have hT' : |T| ≤ |T| * k := le_mul_of_one_le_right (abs_nonneg _) hk1
  nlinarith

theorem boostA_le {k : ℝ} (hk : 1 ≤ k) : boostA k ≤ k := by
  unfold boostA
  rw [div_le_iff₀ (by positivity)]; nlinarith

theorem boostProbe_time {d : ℕ} (hd : 2 ≤ d) (i : Fin d) (hi : i.val ≠ 0) (s k : ℝ) :
    boostProbe hd i s k (z0 hd) = boostA k := by
  have hiz : i ≠ z0 hd := fun h => hi (congrArg Fin.val h)
  simp [boostProbe, basisVec, hiz.symm]

theorem tiltProbe_time {d : ℕ} (hd : 2 ≤ d) (i j : Fin d) (hi : i.val ≠ 0) (hj : j.val ≠ 0)
    (k : ℝ) : tiltProbe hd i j k (z0 hd) = boostA k := by
  have hiz : i ≠ z0 hd := fun h => hi (congrArg Fin.val h)
  have hjz : j ≠ z0 hd := fun h => hj (congrArg Fin.val h)
  simp [tiltProbe, basisVec, hiz.symm, hjz.symm]

/-- **THEOREM** (a symmetric form growing at most linearly in `u⁰` along rest frames is a multiple of
the metric). If `|u^a M_ab u^b| ≤ A + B u⁰` in every rest frame (`B ≥ 0`), then `M = −M₀₀ g`. A
form that is not a multiple of the metric grows as `(u⁰)²` along some boost. -/
theorem symm_eq_smul_of_restFrame_linear {d : ℕ} (hd : 2 ≤ d) (M : Matrix (Fin d) (Fin d) ℝ)
    (hM : M.IsSymm) (A B : ℝ) (hB : 0 ≤ B)
    (h : ∀ u, IsRestFrame u → |u ⬝ᵥ (M *ᵥ u)| ≤ A + B * u (z0 hd)) :
    M = (-M (z0 hd) (z0 hd)) • minkowskiMatrix d := by
  set c := M (z0 hd) (z0 hd)
  set P := M + c • minkowskiMatrix d with hP
  have hPs : P.IsSymm := by
    rw [hP, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, hM.eq,
      (minkowskiMatrix_isSymm d).eq]
  have hgzz : minkowskiMatrix d (z0 hd) (z0 hd) = -1 := by
    simp [Unification.Jacobson.minkowskiMatrix]
  have hPzz : P (z0 hd) (z0 hd) = 0 := by simp [hP, hgzz, c]
  have hPq : ∀ u, IsRestFrame u → u ⬝ᵥ (P *ᵥ u) = u ⬝ᵥ (M *ᵥ u) - c := by
    intro u hu
    rw [hP, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hG : u ⬝ᵥ (minkowskiMatrix d *ᵥ u) = -1 := hu.1
    rw [hG]; ring
  -- along both probes, `|uᵀ P u| ≤ (A + |c|) + B k` for `k ≥ 1`
  have hbound : ∀ u, IsRestFrame u → ∀ k : ℝ, 1 ≤ k → u (z0 hd) = boostA k →
      |u ⬝ᵥ (P *ᵥ u)| ≤ (A + |c|) + B * k := by
    intro u hu k hk ht
    rw [hPq u hu]
    have h1 := h u hu
    rw [ht] at h1
    have h2 : B * boostA k ≤ B * k := mul_le_mul_of_nonneg_left (boostA_le hk) hB
    calc |u ⬝ᵥ (M *ᵥ u) - c| ≤ |u ⬝ᵥ (M *ᵥ u)| + |c| := abs_sub _ _
      _ ≤ A + |c| + B * k := by linarith
  have hdiag : ∀ i : Fin d, i.val ≠ 0 → P i i = 0 ∧ P (z0 hd) i = 0 := by
    intro i hi
    have hcoef : ∀ s : ℝ, s ^ 2 = 1 →
        P (z0 hd) (z0 hd) / 4 + s * P (z0 hd) i / 2 + s ^ 2 * P i i / 4 = 0 := by
      intro s hs
      refine quad_coef_zero_lin _ (P (z0 hd) (z0 hd) / 2 - s ^ 2 * P i i / 2)
        (P (z0 hd) (z0 hd) / 4 - s * P (z0 hd) i / 2 + s ^ 2 * P i i / 4) (A + |c|) B ?_
      intro k hk
      have hk0 : (0 : ℝ) < k := by linarith
      rw [← boostProbe_quad hd hPs i s k hk0.ne']
      exact hbound _ (boostProbe_rest hd i hi hs hk0) k hk (boostProbe_time hd i hi s k)
    have h1 := hcoef 1 (by norm_num)
    have h2 := hcoef (-1) (by norm_num)
    rw [hPzz] at h1 h2
    constructor <;> nlinarith
  have hoff : ∀ i j : Fin d, i.val ≠ 0 → j.val ≠ 0 → i ≠ j → P i j = 0 := by
    intro i j hi hj hij
    obtain ⟨hii, hzi⟩ := hdiag i hi
    obtain ⟨hjj, hzj⟩ := hdiag j hj
    have h := quad_coef_zero_lin (6 / 25 * P i j) (-(12 / 25) * P i j) (6 / 25 * P i j) (A + |c|) B
      (fun k hk => by
        have hk0 : (0 : ℝ) < k := by linarith
        rw [← tiltProbe_quad hd hPs i j k hk0.ne' hPzz hzi hzj hii hjj]
        exact hbound _ (tiltProbe_rest hd i j hi hj hij hk0) k hk (tiltProbe_time hd i j hi hj k))
    linarith
  have hP0 : P = 0 := by
    ext i j
    simp only [Matrix.zero_apply]
    by_cases hi : i.val = 0
    · have hiz : i = z0 hd := Fin.ext hi
      subst hiz
      by_cases hj : j.val = 0
      · have hjz : j = z0 hd := Fin.ext hj
        subst hjz
        exact hPzz
      · exact (hdiag j hj).2
    · by_cases hj : j.val = 0
      · have hjz : j = z0 hd := Fin.ext hj
        subst hjz
        rw [show P i (z0 hd) = P (z0 hd) i from congrFun (congrFun hPs.eq (z0 hd)) i]
        exact (hdiag i hi).2
      · by_cases hij : i = j
        · subst hij; exact (hdiag i hi).1
        · exact hoff i j hi hj hij
  have := eq_neg_of_add_eq_zero_left (hP ▸ hP0 : M + c • minkowskiMatrix d = 0)
  rw [this, neg_smul]

/-- **THEOREM**. In a rest frame `u⁰ ≥ 1`. -/
theorem restFrame_time_ge_one {d : ℕ} (hd : 2 ≤ d) {u : Fin d → ℝ} (hu : IsRestFrame u) :
    1 ≤ u (z0 hd) := by
  set z : Fin d := z0 hd
  have ht : 0 < u z := by
    have := hu.2; rwa [timeCoord, dite_eq_left (by omega : 0 < d)] at this
  have hform := hu.1
  unfold IsUnitTimelike Unification.Jacobson.minkowskiForm Unification.Jacobson.minkowskiMatrix
    at hform
  simp only [dotProduct, mulVec_diagonal] at hform
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)] at hform
  have hz : (z.val = 0) := rfl
  simp only [hz, ite_true] at hform
  have hrest : ∀ j ∈ Finset.univ.erase z,
      u j * ((if j.val = 0 then (-1 : ℝ) else 1) * u j) = u j ^ 2 := by
    intro j hj
    have : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
    simp [this]; ring
  rw [Finset.sum_congr rfl hrest] at hform
  have hs : 0 ≤ ∑ j ∈ Finset.univ.erase z, u j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

end Growth

/-! ## §7. The whole-link ball with an untruncated ladder as its matter -/

section LadderBall

open Matrix LadderState
open Unification.EntanglementEquilibrium
open Unification.Jacobson (minkowskiMatrix basisVec minkowskiMatrix_isSymm)
open CutEquilibrium (z0)

/-- The uniform state on a finite set of levels (the held ends of maximally entangled cut links,
read in the ladder basis). -/
def uniform (A : Type*) [Fintype A] [Nonempty A] : LadderState A where
  p _ := (Fintype.card A : ℝ)⁻¹
  nonneg _ := by positivity
  hasSum := by
    have := hasSum_fintype (fun _ : A => (Fintype.card A : ℝ)⁻¹)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)] at this
    exact this

theorem uniform_entropy (A : Type*) [Fintype A] [Nonempty A] :
    (uniform A).entropy = Real.log (Fintype.card A) := by
  have hn : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  rw [LadderState.entropy, tsum_fintype]
  simp only [uniform, Real.negMulLog, Real.log_inv, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp

/-- **THEOREM**. A state of a finite set of levels has entropy at most `log |A|`. -/
theorem entropy_le_log_card {A : Type*} [Fintype A] [Nonempty A] (σ : LadderState A) :
    σ.entropy ≤ Real.log (Fintype.card A) := by
  have hn : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have h := relEnt_nonneg σ (uniform A) (fun _ => by simp only [uniform]; positivity)
    (hasSum_fintype (relTerm σ (uniform A))).summable
  have e : relEnt σ (uniform A) = -σ.entropy + Real.log (Fintype.card A) := by
    rw [relEnt, LadderState.entropy, tsum_fintype, tsum_fintype, ← Finset.sum_neg_distrib]
    have hs : ∑ a, σ.p a = 1 := by rw [← σ.tsum_eq, tsum_fintype]
    have : ∀ a, relTerm σ (uniform A) a =
        -Real.negMulLog (σ.p a) + Real.log (Fintype.card A) * σ.p a := by
      intro a; simp only [relTerm, uniform, Real.negMulLog, Real.log_inv]; ring
    rw [Finset.sum_congr rfl fun a _ => this a, Finset.sum_add_distrib, ← Finset.mul_sum, hs,
      mul_one]
  linarith

/-- A ball whose matter is an untruncated ladder (section AH's `WholeLinkBall`, with the matter's
`DensityMatrix` replaced by a ladder state diagonal in the ladder basis).

* Geometry at the centre, links (`E`, `a`, link gain) as in `UnboundedModes.WholeLinkBall`.
* Link sector: the held ends of the cut links, finite (`A`), starting uniform.
* Matter: a ladder `ι` with boost charge `boost`; its reference is the Gibbs state of the boost
  charge at `β = 2π/ħ` on the whole ladder (`ModularIsBoost` in diagonal form, `neg_log_gibbs`),
  of finite energy.
* In each rest frame a reversible change that keeps the ladder basis, a bijection `perm u` of the
  joint levels, takes the product `uniform ⊗ ρ` to a product `σL u ⊗ σ u`; the new matter state has
  finite entropy and energy. -/
structure LadderLinkBall (d : ℕ) (A ι : Type*) [Fintype A] [Nonempty A] [Nonempty ι] where
  einstein : Matrix (Fin d) (Fin d) ℝ
  stress : Matrix (Fin d) (Fin d) ℝ
  einstein_symm : einstein.IsSymm
  stress_symm : stress.IsSymm
  ħ : ℝ
  ħ_pos : 0 < ħ
  ℓ : ℝ
  ℓ_pos : 0 < ℓ
  referenceCurvature : ℝ
  X : ℝ
  E : ℝ
  E_pos : 0 < E
  a : ℝ
  a_pos : 0 < a
  linkGain : (Fin d → ℝ) → ℤ
  boost : ι → ℝ
  hZ : PartitionSummable boost (2 * Real.pi / ħ)
  ref_energy : (gibbs boost (2 * Real.pi / ħ) hZ).FiniteEnergy boost
  σL : (Fin d → ℝ) → LadderState A
  σ : (Fin d → ℝ) → LadderState ι
  σ_entropy : ∀ u, (σ u).FiniteEntropy
  σ_energy : ∀ u, (σ u).FiniteEnergy boost
  perm : (Fin d → ℝ) → (A × ι) ≃ (A × ι)
  product : ∀ u x, (σL u).p x.1 * (σ u).p x.2 =
    ((uniform A).prod (gibbs boost (2 * Real.pi / ħ) hZ)).p ((perm u).symm x)

namespace LadderLinkBall

variable {d : ℕ} {A ι : Type*} [Fintype A] [Nonempty A] [Nonempty ι] (B : LadderLinkBall d A ι)

/-- The matter's reference state. -/
def ρ : LadderState ι := gibbs B.boost (2 * Real.pi / B.ħ) B.hZ

def deltaS_links (u : Fin d → ℝ) : ℝ := (B.σL u).entropy - Real.log (Fintype.card A)

def deltaS_matter (u : Fin d → ℝ) : ℝ := (B.σ u).entropy - B.ρ.entropy

/-- The boost charge moved into the matter. -/
def deltaK (u : Fin d → ℝ) : ℝ := (B.σ u).energy B.boost - B.ρ.energy B.boost

/-- The remainder `D(σ_u ‖ ρ)`. -/
def remainder (u : Fin d → ℝ) : ℝ := relEnt (B.σ u) B.ρ

def deltaA (u : Fin d → ℝ) : ℝ := B.a * B.linkGain u

def η : ℝ := B.E / B.a

abbrev curvQuad (u : Fin d → ℝ) : ℝ :=
  u ⬝ᵥ ((B.einstein + B.referenceCurvature • minkowskiMatrix d) *ᵥ u)

/-- **NAMED HYPOTHESIS** (`SectorIsArea`, as in AH). -/
def SectorIsArea : Prop := ∀ u, IsRestFrame u → B.deltaS_links u = B.E * B.linkGain u

/-- **NAMED HYPOTHESIS** (`LinkDeficit τ`, as in Z and AH). -/
def LinkDeficit (τ : ℝ) : Prop :=
  ∀ u, IsRestFrame u → |B.deltaA u + areaDeficitCoefficient d B.ℓ * B.curvQuad u| ≤ τ

/-- **NAMED HYPOTHESIS** (`BallModularEnergy`, finite form, as in AH). -/
def BallModularEnergy : Prop :=
  ∀ u, IsRestFrame u → B.deltaK u = areaDeficitCoefficient d B.ℓ * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)

theorem ρ_finiteEntropy : B.ρ.FiniteEntropy := gibbs_finiteEntropy B.hZ B.ref_energy

/-- **THEOREM** (the balance, exact, on the untruncated ladder). A bijection of the joint levels from
`uniform ⊗ ρ` to `σL ⊗ σ`: `ΔS_links + ΔS_matter = 0`. -/
theorem balance (u : Fin d → ℝ) : B.deltaS_links u + B.deltaS_matter u = 0 := by
  have h1 := hasSum_entropy_prod (B.σL u) (B.σ u) Summable.of_finite (B.σ_entropy u)
  have h2 := hasSum_entropy_prod (uniform A) B.ρ Summable.of_finite B.ρ_finiteEntropy
  have h3 := (Equiv.hasSum_iff (B.perm u).symm).mpr h2
  have e : (fun x => Real.negMulLog (((B.σL u).prod (B.σ u)).p x)) =
      (fun x => Real.negMulLog (((uniform A).prod B.ρ).p x)) ∘ (B.perm u).symm := by
    funext x; simp only [Function.comp, LadderState.prod]; rw [B.product u x]; rfl
  rw [e] at h1
  have := h1.unique h3
  rw [uniform_entropy] at this
  unfold deltaS_links deltaS_matter; linarith

/-- **THEOREM** (the exact first law of the matter on the whole ladder). -/
theorem matter_first_law (u : Fin d → ℝ) :
    B.deltaS_matter u = 2 * Real.pi / B.ħ * B.deltaK u - B.remainder u :=
  first_law B.hZ B.ref_energy (B.σ u) (B.σ_entropy u) (B.σ_energy u)

theorem remainder_nonneg (u : Fin d → ℝ) : 0 ≤ B.remainder u :=
  relEnt_nonneg _ _ (gibbs_faithful B.hZ)
    (summable_relTerm_gibbs B.hZ _ (B.σ_entropy u) (B.σ_energy u))

/-- **THEOREM** (the signs). `ΔS_links ≤ 0 ≤ ΔS_matter ≤ (2π/ħ) Δ⟨B⟩`. -/
theorem signs (u : Fin d → ℝ) :
    0 ≤ B.deltaS_matter u ∧ B.deltaS_matter u ≤ 2 * Real.pi / B.ħ * B.deltaK u ∧
      B.deltaS_links u ≤ 0 := by
  have h1 : B.deltaS_links u ≤ 0 := by
    unfold deltaS_links; linarith [entropy_le_log_card (B.σL u)]
  have h2 := B.balance u
  have h3 := B.matter_first_law u
  have h4 := B.remainder_nonneg u
  exact ⟨by linarith, by linarith, h1⟩

/-- **THEOREM** (the whole-link equation on the ladder). Under `SectorIsArea`, in every rest frame,
`E · k = (2π/ħ) Δ⟨B⟩ − D(σ_u ‖ ρ)`, `k = −linkGain`. -/
theorem whole_link_equation (hA : B.SectorIsArea) {u : Fin d → ℝ} (hu : IsRestFrame u) :
    B.E * (-(B.linkGain u : ℝ)) = 2 * Real.pi / B.ħ * B.deltaK u - B.remainder u := by
  have h := B.balance u
  rw [hA u hu, B.matter_first_law] at h
  linarith

theorem links_lost_eq (hA : B.SectorIsArea) {u : Fin d → ℝ} (hu : IsRestFrame u) :
    B.E * (-(B.linkGain u : ℝ)) = B.deltaS_matter u := by
  have h := B.balance u
  rw [hA u hu] at h
  linarith

theorem eightPiG : 8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η =
    2 * Real.pi * B.a / (B.ħ * B.E) := by
  simp only [Unification.Jacobson.newtonG, η]
  field_simp [B.a_pos.ne', B.E_pos.ne', B.ħ_pos.ne']
  ring

/-- **THEOREM** (Einstein's time–time equation with its remainder, the matter untruncated). Under
`SectorIsArea`, `LinkDeficit τ`, `BallModularEnergy`, in every rest frame
`|(G + λg)(u,u) − 8πG (T(u,u) + X)| ≤ (τ + (a/E) D(σ_u ‖ ρ))/coef`. -/
theorem einstein_remainder (hd : 2 ≤ d) (hA : B.SectorIsArea) {τ : ℝ} (hD : B.LinkDeficit τ)
    (hK : B.BallModularEnergy) {u : Fin d → ℝ} (hu : IsRestFrame u) :
    |B.curvQuad u - 8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η *
        (u ⬝ᵥ (B.stress *ᵥ u) + B.X)| ≤
      (τ + B.a / B.E * B.remainder u) / areaDeficitCoefficient d B.ℓ := by
  have hw := B.whole_link_equation hA hu
  rw [hK u hu] at hw
  have hdef := hD u hu
  set coef := areaDeficitCoefficient d B.ℓ
  have hc : 0 < coef := areaDeficitCoefficient_pos hd B.ℓ_pos
  have hR : 0 ≤ B.remainder u := B.remainder_nonneg u
  rw [B.eightPiG]
  set q := u ⬝ᵥ (B.stress *ᵥ u) + B.X
  set g : ℝ := (B.linkGain u : ℝ)
  have hE := B.E_pos
  have hħ := B.ħ_pos
  have hag : B.a * g = -(2 * Real.pi * B.a / (B.ħ * B.E)) * coef * q + B.a / B.E * B.remainder u := by
    have : g = -(2 * Real.pi / B.ħ * (coef * q) - B.remainder u) / B.E := by
      rw [eq_div_iff hE.ne']; linear_combination -hw
    rw [this]; field_simp; ring
  have hkey : coef * (B.curvQuad u - 2 * Real.pi * B.a / (B.ħ * B.E) * q) =
      (B.deltaA u + coef * B.curvQuad u) - B.a / B.E * B.remainder u := by
    simp only [deltaA]; rw [hag]; ring
  have hnn : 0 ≤ B.a / B.E * B.remainder u := mul_nonneg (div_pos B.a_pos hE).le hR
  have hmain : |coef * (B.curvQuad u - 2 * Real.pi * B.a / (B.ħ * B.E) * q)| ≤
      τ + B.a / B.E * B.remainder u := by
    rw [hkey]
    calc |B.deltaA u + coef * B.curvQuad u - B.a / B.E * B.remainder u|
        ≤ |B.deltaA u + coef * B.curvQuad u| + |B.a / B.E * B.remainder u| := abs_sub _ _
      _ ≤ τ + B.a / B.E * B.remainder u := by rw [abs_of_nonneg hnn]; linarith
  rw [abs_mul, abs_of_pos hc] at hmain
  rw [le_div_iff₀ hc, mul_comm]
  exact hmain

theorem curvQuad_symm : (B.einstein + B.referenceCurvature • minkowskiMatrix d).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, B.einstein_symm.eq,
    (minkowskiMatrix_isSymm d).eq]

/-- **THEOREM** (the curvature side when the matter's entropy is logarithmic in its charge). Under
`SectorIsArea`, `LinkDeficit τ` and `BallModularEnergy`, suppose the matter's entropy change grows at
most logarithmically in the charge it takes: `ΔS_matter ≤ C₀ + C₁ log(a₀ + b₀ Δ⟨B⟩)` in every rest
frame (`C₁, b₀ ≥ 0`, `a₀ ≥ 1`). Then `G_ab + λ g_ab` is a multiple of `g_ab`: the geometry is that of
vacuum with a cosmological term, whatever the stress `T` is. -/
theorem curvature_vacuum_of_log (hd : 2 ≤ d) (hA : B.SectorIsArea) {τ : ℝ}
    (hD : B.LinkDeficit τ) (hK : B.BallModularEnergy) {C₀ C₁ a₀ b₀ : ℝ} (hC₁ : 0 ≤ C₁)
    (ha₀ : 1 ≤ a₀) (hb₀ : 0 ≤ b₀)
    (hlog : ∀ u, IsRestFrame u → B.deltaS_matter u ≤ C₀ + C₁ * Real.log (a₀ + b₀ * B.deltaK u)) :
    B.einstein + B.referenceCurvature • minkowskiMatrix d =
      (-(B.einstein + B.referenceCurvature • minkowskiMatrix d) (z0 hd) (z0 hd)) •
        minkowskiMatrix d := by
  set coef := areaDeficitCoefficient d B.ℓ
  have hc : 0 < coef := areaDeficitCoefficient_pos hd B.ℓ_pos
  set S := ∑ i, ∑ j, |B.stress i j|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  set K₀ := a₀ + b₀ * (coef * (S + |B.X|))
  have hK₀ : 1 ≤ K₀ := by
    have : 0 ≤ b₀ * (coef * (S + |B.X|)) := by positivity
    linarith
  have hE := B.E_pos
  refine symm_eq_smul_of_restFrame_linear hd _ B.curvQuad_symm
    ((τ + B.a / B.E * (|C₀| + C₁ * Real.log K₀)) / coef) (B.a / B.E * (2 * C₁) / coef)
    (by have := B.a_pos; positivity) fun u hu => ?_
  have hu0 := restFrame_time_ge_one hd hu
  have hsg := B.signs u
  have hdk : 0 ≤ B.deltaK u := by
    have hp : 0 < 2 * Real.pi / B.ħ := div_pos (by positivity) B.ħ_pos
    exact (mul_nonneg_iff_of_pos_left hp).mp (hsg.1.trans hsg.2.1)
  -- the charge asked in this frame
  have hdkle : B.deltaK u ≤ coef * (S + |B.X|) * u (z0 hd) ^ 2 := by
    rw [hK u hu]
    have hq := UnboundedModes.restFrame_quad_le (by omega) B.stress hu (le_refl (u (z0 hd)))
    have hX : |B.X| ≤ |B.X| * u (z0 hd) ^ 2 := le_mul_of_one_le_right (abs_nonneg _) (by nlinarith)
    have : u ⬝ᵥ (B.stress *ᵥ u) + B.X ≤ (S + |B.X|) * u (z0 hd) ^ 2 := by
      have h1 := (abs_le.mp hq).2
      have h2 := le_abs_self B.X
      change u ⬝ᵥ (B.stress *ᵥ u) ≤ u (z0 hd) ^ 2 * S at h1
      nlinarith
    calc coef * (u ⬝ᵥ (B.stress *ᵥ u) + B.X) ≤ coef * ((S + |B.X|) * u (z0 hd) ^ 2) :=
          mul_le_mul_of_nonneg_left this hc.le
      _ = _ := by ring
  have harg : a₀ + b₀ * B.deltaK u ≤ K₀ * u (z0 hd) ^ 2 := by
    have h1 : b₀ * B.deltaK u ≤ b₀ * (coef * (S + |B.X|)) * u (z0 hd) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hdkle hb₀; linarith
    have h2 : a₀ ≤ a₀ * u (z0 hd) ^ 2 := le_mul_of_one_le_right (by linarith) (by nlinarith)
    simp only [K₀]; nlinarith
  have hpos : 0 < a₀ + b₀ * B.deltaK u := by nlinarith
  have hlogle : Real.log (a₀ + b₀ * B.deltaK u) ≤ Real.log K₀ + 2 * u (z0 hd) := by
    have h1 := Real.log_le_log hpos harg
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow] at h1
    have h2 := Real.log_le_sub_one_of_pos (show 0 < u (z0 hd) by linarith)
    push_cast at h1
    linarith
  -- the links lost
  have hlinks := B.links_lost_eq hA hu
  have hdS : B.deltaS_matter u ≤ |C₀| + C₁ * Real.log K₀ + 2 * C₁ * u (z0 hd) := by
    have := hlog u hu
    have := mul_le_mul_of_nonneg_left hlogle hC₁
    have := le_abs_self C₀
    nlinarith
  have hdef := hD u hu
  have hag : B.deltaA u = -(B.a / B.E) * B.deltaS_matter u := by
    simp only [deltaA]
    have : (B.linkGain u : ℝ) = -B.deltaS_matter u / B.E := by
      rw [eq_div_iff hE.ne']; linarith
    rw [this]; field_simp
  rw [hag] at hdef
  have hdS0 := hsg.1
  have hae : 0 < B.a / B.E := div_pos B.a_pos hE
  have hcq : |coef * B.curvQuad u| ≤ τ + B.a / B.E * B.deltaS_matter u := by
    have e : coef * B.curvQuad u = (-(B.a / B.E) * B.deltaS_matter u + coef * B.curvQuad u) +
        B.a / B.E * B.deltaS_matter u := by ring
    rw [e]
    calc _ ≤ |-(B.a / B.E) * B.deltaS_matter u + coef * B.curvQuad u| +
          |B.a / B.E * B.deltaS_matter u| := abs_add_le _ _
      _ ≤ τ + B.a / B.E * B.deltaS_matter u := by
          rw [abs_of_nonneg (mul_nonneg hae.le hdS0)]; linarith
  rw [abs_mul, abs_of_pos hc] at hcq
  have h3 := mul_le_mul_of_nonneg_left hdS hae.le
  have hfin : |B.curvQuad u| ≤
      (τ + B.a / B.E * (|C₀| + C₁ * Real.log K₀ + 2 * C₁ * u (z0 hd))) / coef := by
    rw [le_div_iff₀ hc]; linarith
  calc |B.curvQuad u| ≤ _ := hfin
    _ = _ := by ring

/-- **THEOREM** (no exact Einstein equation for non-vacuum matter with logarithmic entropy). Under
the hypotheses of `curvature_vacuum_of_log`, if Einstein's equation `G_ab + Λ g_ab = 8πG T_ab` holds
exactly for some `Λ`, then `T_ab` is a multiple of `g_ab`. -/
theorem stress_vacuum_of_log (hd : 2 ≤ d) (hA : B.SectorIsArea) {τ : ℝ}
    (hD : B.LinkDeficit τ) (hK : B.BallModularEnergy) {C₀ C₁ a₀ b₀ : ℝ} (hC₁ : 0 ≤ C₁)
    (ha₀ : 1 ≤ a₀) (hb₀ : 0 ≤ b₀)
    (hlog : ∀ u, IsRestFrame u → B.deltaS_matter u ≤ C₀ + C₁ * Real.log (a₀ + b₀ * B.deltaK u))
    {Λ : ℝ} (hEin : B.einstein + Λ • minkowskiMatrix d =
      (8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η) • B.stress) :
    ∃ c : ℝ, B.stress = c • minkowskiMatrix d := by
  have hv := B.curvature_vacuum_of_log hd hA hD hK hC₁ ha₀ hb₀ hlog
  have hα : 0 < 8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η := by
    rw [B.eightPiG]; have := B.a_pos; have := B.E_pos; have := B.ħ_pos; positivity
  set α := 8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η
  set c := -(B.einstein + B.referenceCurvature • minkowskiMatrix d) (z0 hd) (z0 hd)
  refine ⟨(c - B.referenceCurvature + Λ) / α, ?_⟩
  have hG : B.einstein = (c - B.referenceCurvature) • minkowskiMatrix d := by
    rw [sub_smul, ← hv]; abel
  rw [hG, ← add_smul] at hEin
  rw [div_eq_inv_mul, mul_smul, hEin, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]

end LadderLinkBall

end LadderBall

/-! ## §8. Finitely many untruncated modes: the curvature does not follow the charge -/

section FiniteModes

open Matrix LadderState
open Unification.EntanglementEquilibrium
open Unification.Jacobson (minkowskiMatrix)
open CutEquilibrium (z0)

theorem energy_scale {ι : Type*} (σ : LadderState ι) (H : ι → ℝ) {c : ℝ} (hc : 0 < c)
    (h : σ.FiniteEnergy fun i => c * H i) :
    σ.FiniteEnergy H ∧ σ.energy (fun i => c * H i) = c * σ.energy H := by
  have hs : σ.FiniteEnergy H := by
    refine (h.mul_left c⁻¹).congr fun i => ?_
    field_simp
  refine ⟨hs, ?_⟩
  rw [LadderState.energy, LadderState.energy, ← tsum_mul_left]
  congr 1; funext i; ring

variable {d : ℕ} {A : Type*} [Fintype A] [Nonempty A]

/-- **THEOREM** (one untruncated mode: the geometry does not follow the matter). A whole-link ball
whose matter is one untruncated mode with boost charge `c n` (`c > 0`): under `SectorIsArea`,
`LinkDeficit τ` and `BallModularEnergy`, `G_ab + λ g_ab` is a multiple of `g_ab`. The mode carries
the charge of every rest frame (`every_frame`), but the entanglement it takes from the links,
`E k = ΔS ≤ log(2 + ⟨n⟩) + 1`, grows only logarithmically, so the link deficit, and with it the
curvature, cannot follow `T(u,u)`, which grows as `(u⁰)²`. -/
theorem one_mode_curvature_vacuum (hd : 2 ≤ d) (B : LadderLinkBall d A ℕ) {c : ℝ} (hc : 0 < c)
    (hboost : B.boost = fun n => c * quanta n) (hA : B.SectorIsArea) {τ : ℝ}
    (hD : B.LinkDeficit τ) (hK : B.BallModularEnergy) :
    B.einstein + B.referenceCurvature • minkowskiMatrix d =
      (-(B.einstein + B.referenceCurvature • minkowskiMatrix d) (z0 hd) (z0 hd)) •
        minkowskiMatrix d := by
  set Kρ := B.ρ.energy B.boost
  have hKρ : 0 ≤ Kρ := tsum_nonneg fun n => by
    rw [hboost]; exact mul_nonneg (B.ρ.nonneg n) (by simp [quanta]; positivity)
  have ha : 1 ≤ 2 + Kρ / c := by
    have : 0 ≤ Kρ / c := by positivity
    linarith
  refine B.curvature_vacuum_of_log hd hA hD hK (C₀ := 1) (C₁ := 1) (a₀ := 2 + Kρ / c)
    (b₀ := 1 / c) zero_le_one ha (by positivity) fun u hu => ?_
  have hE := B.σ_energy u
  rw [hboost] at hE
  obtain ⟨hEq, hscale⟩ := energy_scale (B.σ u) quanta hc hE
  have hS := entropy_le_log (B.σ u) (B.σ_entropy u) hEq
  have hρS := B.ρ.entropy_nonneg
  have hσb : (B.σ u).energy B.boost = c * (B.σ u).energy quanta := by rw [hboost]; exact hscale
  have ht : (B.σ u).energy quanta = (B.deltaK u + Kρ) / c := by
    unfold LadderLinkBall.deltaK
    rw [hσb]; field_simp; ring
  rw [ht] at hS
  have e : 2 + (B.deltaK u + Kρ) / c = 2 + Kρ / c + 1 / c * B.deltaK u := by ring
  rw [e] at hS
  unfold LadderLinkBall.deltaS_matter
  linarith

/-- **THEOREM** (any finite number of untruncated modes: the same). A whole-link ball whose matter
is `m ≥ 1` untruncated modes with boost charge `c N` (`N` the total level count): under
`SectorIsArea`, `LinkDeficit τ` and `BallModularEnergy`, `G_ab + λ g_ab` is a multiple of `g_ab`
(`entropy_le_log_modes`: `S ≤ m log(2 + ⟨N⟩/m) + m`). -/
theorem modes_curvature_vacuum (hd : 2 ≤ d) (m : ℕ) (hm : 1 ≤ m) (B : LadderLinkBall d A (Modes m))
    {c : ℝ} (hc : 0 < c) (hboost : B.boost = fun x => c * totalQ m x) (hA : B.SectorIsArea)
    {τ : ℝ} (hD : B.LinkDeficit τ) (hK : B.BallModularEnergy) :
    B.einstein + B.referenceCurvature • minkowskiMatrix d =
      (-(B.einstein + B.referenceCurvature • minkowskiMatrix d) (z0 hd) (z0 hd)) •
        minkowskiMatrix d := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set Kρ := B.ρ.energy B.boost
  have hKρ : 0 ≤ Kρ := tsum_nonneg fun x => by
    rw [hboost]; exact mul_nonneg (B.ρ.nonneg x) (by simp [totalQ]; positivity)
  have ha : 1 ≤ 2 + Kρ / (c * m) := by
    have : 0 ≤ Kρ / (c * m) := by positivity
    linarith
  refine B.curvature_vacuum_of_log hd hA hD hK (C₀ := m) (C₁ := m) (a₀ := 2 + Kρ / (c * m))
    (b₀ := 1 / (c * m)) hm0.le ha (by positivity) fun u hu => ?_
  have hE := B.σ_energy u
  rw [hboost] at hE
  obtain ⟨hEq, hscale⟩ := energy_scale (B.σ u) (totalQ m) hc hE
  have hS := entropy_le_log_modes m hm (B.σ u) (B.σ_entropy u) hEq
  have hρS := B.ρ.entropy_nonneg
  have hσb : (B.σ u).energy B.boost = c * (B.σ u).energy (totalQ m) := by
    rw [hboost]; exact hscale
  have ht : (B.σ u).energy (totalQ m) = (B.deltaK u + Kρ) / c := by
    unfold LadderLinkBall.deltaK
    rw [hσb]; field_simp; ring
  rw [ht] at hS
  have e : 2 + (B.deltaK u + Kρ) / c / m = 2 + Kρ / (c * m) + 1 / (c * m) * B.deltaK u := by
    field_simp; ring
  rw [e] at hS
  unfold LadderLinkBall.deltaS_matter
  linarith

end FiniteModes

/-! ## §9. The link side: a finite link sector caps the links lost -/

section FiniteLinks

open Matrix LadderState
open Unification.EntanglementEquilibrium
open Unification.Jacobson (minkowskiMatrix)
open CutEquilibrium (z0)

variable {d : ℕ}

/-- **THEOREM** (the bound behind the link-side wall). If `|a g_u + coef M(u,u)| ≤ τ` and
`|a g_u| ≤ L` in every rest frame, then `M` is a multiple of the metric. -/
theorem symm_vacuum_of_capped_links (hd : 2 ≤ d) (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsSymm)
    {coef τ L : ℝ} (hc : 0 < coef) (g : (Fin d → ℝ) → ℝ)
    (hdef : ∀ u, IsRestFrame u → |g u + coef * (u ⬝ᵥ (M *ᵥ u))| ≤ τ)
    (hcap : ∀ u, IsRestFrame u → |g u| ≤ L) :
    M = (-M (z0 hd) (z0 hd)) • minkowskiMatrix d := by
  refine CutEquilibrium.symm_eq_smul_of_restFrame_bounded hd M hM ((τ + L) / coef) fun u hu => ?_
  rw [le_div_iff₀ hc]
  have h1 := hdef u hu
  have h2 := hcap u hu
  have : |coef * (u ⬝ᵥ (M *ᵥ u))| ≤ τ + L := by
    have e : coef * (u ⬝ᵥ (M *ᵥ u)) = (g u + coef * (u ⬝ᵥ (M *ᵥ u))) - g u := by ring
    rw [e]; linarith [abs_sub (g u + coef * (u ⬝ᵥ (M *ᵥ u))) (g u)]
  rw [abs_mul, abs_of_pos hc] at this
  linarith

namespace LadderLinkBall

variable {A ι : Type*} [Fintype A] [Nonempty A] [Nonempty ι] (B : LadderLinkBall d A ι)

/-- **THEOREM** (the finite link sector caps the links lost). Under `SectorIsArea`, in every rest
frame `0 ≤ E k_u = ΔS_matter ≤ log |A|`, whatever the matter. -/
theorem links_lost_le (hA : B.SectorIsArea) {u : Fin d → ℝ} (hu : IsRestFrame u) :
    0 ≤ B.E * (-(B.linkGain u : ℝ)) ∧ B.E * (-(B.linkGain u : ℝ)) ≤ Real.log (Fintype.card A) := by
  rw [B.links_lost_eq hA hu]
  have h := B.balance u
  have h1 := (B.σL u).entropy_nonneg
  refine ⟨(B.signs u).1, ?_⟩
  unfold deltaS_links at h; linarith

/-- **THEOREM** (the link-side wall). A whole-link ball with a finite link sector: under
`SectorIsArea` and `LinkDeficit τ`, `G_ab + λ g_ab` is a multiple of `g_ab`, whatever the matter,
untruncated or not. -/
theorem curvature_vacuum_finite_links (hd : 2 ≤ d) (hA : B.SectorIsArea) {τ : ℝ}
    (hD : B.LinkDeficit τ) :
    B.einstein + B.referenceCurvature • minkowskiMatrix d =
      (-(B.einstein + B.referenceCurvature • minkowskiMatrix d) (z0 hd) (z0 hd)) •
        minkowskiMatrix d := by
  have hE := B.E_pos
  refine symm_vacuum_of_capped_links hd _ B.curvQuad_symm
    (areaDeficitCoefficient_pos hd B.ℓ_pos) B.deltaA hD (L := B.a / B.E * Real.log (Fintype.card A))
    fun u hu => ?_
  obtain ⟨h0, h1⟩ := B.links_lost_le hA hu
  have e : B.deltaA u = -(B.a / B.E) * (B.E * (-(B.linkGain u : ℝ))) := by
    simp only [deltaA]; field_simp
  rw [e, abs_mul, abs_neg, abs_of_pos (div_pos B.a_pos hE), abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_left h1 (div_pos B.a_pos hE).le

/-- **THEOREM**. With the link-side wall, an exact Einstein equation `G + Λ g = 8πG T` forces
`T ∝ g`, whatever the matter. -/
theorem stress_vacuum_finite_links (hd : 2 ≤ d) (hA : B.SectorIsArea) {τ : ℝ}
    (hD : B.LinkDeficit τ) {Λ : ℝ} (hEin : B.einstein + Λ • minkowskiMatrix d =
      (8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η) • B.stress) :
    ∃ c : ℝ, B.stress = c • minkowskiMatrix d := by
  have hv := B.curvature_vacuum_finite_links hd hA hD
  have hα : 0 < 8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η := by
    rw [B.eightPiG]; have := B.a_pos; have := B.E_pos; have := B.ħ_pos; positivity
  set α := 8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η
  set c := -(B.einstein + B.referenceCurvature • minkowskiMatrix d) (z0 hd) (z0 hd)
  refine ⟨(c - B.referenceCurvature + Λ) / α, ?_⟩
  have hG : B.einstein = (c - B.referenceCurvature) • minkowskiMatrix d := by
    rw [sub_smul, ← hv]; abel
  rw [hG, ← add_smul] at hEin
  rw [div_eq_inv_mul, mul_smul, hEin, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]

end LadderLinkBall

namespace WholeLinkBall

open MeasurementAsErasure UnboundedModes

variable {A ι : Type*} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype ι] [DecidableEq ι]
  (B : UnboundedModes.WholeLinkBall d A ι)

/-- **THEOREM** (the link-side wall for section AH's ball). In `UnboundedModes.WholeLinkBall` the
link sector is finite and its entropy can only fall from `S(ρ_L)`: under `SectorIsArea` and
`LinkDeficit τ`, `G_ab + λ g_ab` is a multiple of `g_ab` (and with an exact Einstein equation
`T ∝ g`, `stress_vacuum_finite_links`). -/
theorem curvature_vacuum_finite_links (hd : 2 ≤ d) (hA : B.SectorIsArea) {τ : ℝ}
    (hD : B.LinkDeficit τ) :
    B.einstein + B.referenceCurvature • minkowskiMatrix d =
      (-(B.einstein + B.referenceCurvature • minkowskiMatrix d) (z0 hd) (z0 hd)) •
        minkowskiMatrix d := by
  have hE := B.E_pos
  set S0 := vonNeumannEntropy B.ρL
  refine symm_vacuum_of_capped_links hd _ B.curvQuad_symm
    (areaDeficitCoefficient_pos hd B.ℓ_pos) B.deltaA hD (L := B.a / B.E * S0) fun u hu => ?_
  have hl := hA u hu
  have hs := (B.signs u).2.2
  have hn := Unification.EntanglementSharedStructure.vonNeumannEntropy_nonneg (B.σL u)
  have h0 : 0 ≤ B.E * (-(B.linkGain u : ℝ)) := by
    unfold WholeLinkBall.deltaS_links at hl hs; linarith
  have h1 : B.E * (-(B.linkGain u : ℝ)) ≤ S0 := by
    unfold WholeLinkBall.deltaS_links at hl; linarith
  have e : B.deltaA u = -(B.a / B.E) * (B.E * (-(B.linkGain u : ℝ))) := by
    simp only [WholeLinkBall.deltaA]; field_simp
  rw [e, abs_mul, abs_neg, abs_of_pos (div_pos B.a_pos hE), abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_left h1 (div_pos B.a_pos hE).le

/-- **THEOREM**. For AH's ball, with the link-side wall, an exact Einstein equation
`G + Λ g = 8πG T` (the conclusion of `einstein_of_uniform_remainder`) forces `T ∝ g`. -/
theorem stress_vacuum_finite_links (hd : 2 ≤ d) (hA : B.SectorIsArea) {τ : ℝ}
    (hD : B.LinkDeficit τ) {Λ : ℝ} (hEin : B.einstein + Λ • minkowskiMatrix d =
      (8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η) • B.stress) :
    ∃ c : ℝ, B.stress = c • minkowskiMatrix d := by
  have hv := curvature_vacuum_finite_links B hd hA hD
  have hα : 0 < 8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η := by
    rw [B.eightPiG]; have := B.a_pos; have := B.E_pos; have := B.ħ_pos; positivity
  set α := 8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η
  set c := -(B.einstein + B.referenceCurvature • minkowskiMatrix d) (z0 hd) (z0 hd)
  refine ⟨(c - B.referenceCurvature + Λ) / α, ?_⟩
  have hG : B.einstein = (c - B.referenceCurvature) • minkowskiMatrix d := by
    rw [sub_smul, ← hv]; abel
  rw [hG, ← add_smul] at hEin
  rw [div_eq_inv_mul, mul_smul, hEin, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]

end WholeLinkBall

end FiniteLinks

end

end Unification.RegistrationCore.InfiniteLadder

#print axioms Unification.RegistrationCore.InfiniteLadder.LadderState.summable
#print axioms Unification.RegistrationCore.InfiniteLadder.LadderState.tsum_eq
#print axioms Unification.RegistrationCore.InfiniteLadder.LadderState.le_one
#print axioms Unification.RegistrationCore.InfiniteLadder.LadderState.entropy_nonneg
#print axioms Unification.RegistrationCore.InfiniteLadder.LadderState.relTerm_ge
#print axioms Unification.RegistrationCore.InfiniteLadder.LadderState.relEnt_nonneg
#print axioms Unification.RegistrationCore.InfiniteLadder.LadderState.relEnt_eq_zero_iff
#print axioms Unification.RegistrationCore.InfiniteLadder.partition_pos
#print axioms Unification.RegistrationCore.InfiniteLadder.gibbs_faithful
#print axioms Unification.RegistrationCore.InfiniteLadder.neg_log_gibbs
#print axioms Unification.RegistrationCore.InfiniteLadder.hasSum_relTerm_gibbs
#print axioms Unification.RegistrationCore.InfiniteLadder.relEnt_gibbs
#print axioms Unification.RegistrationCore.InfiniteLadder.summable_relTerm_gibbs
#print axioms Unification.RegistrationCore.InfiniteLadder.entropy_le_gibbs
#print axioms Unification.RegistrationCore.InfiniteLadder.gibbs_finiteEntropy
#print axioms Unification.RegistrationCore.InfiniteLadder.gibbs_entropy
#print axioms Unification.RegistrationCore.InfiniteLadder.first_law
#print axioms Unification.RegistrationCore.InfiniteLadder.hasSum_geom_quanta
#print axioms Unification.RegistrationCore.InfiniteLadder.geom_finiteEnergy
#print axioms Unification.RegistrationCore.InfiniteLadder.geom_energy
#print axioms Unification.RegistrationCore.InfiniteLadder.hasSum_geom_entropy
#print axioms Unification.RegistrationCore.InfiniteLadder.geom_finiteEntropy
#print axioms Unification.RegistrationCore.InfiniteLadder.geom_entropy
#print axioms Unification.RegistrationCore.InfiniteLadder.geom_faithful
#print axioms Unification.RegistrationCore.InfiniteLadder.hasSum_geom_sq
#print axioms Unification.RegistrationCore.InfiniteLadder.geom_variance
#print axioms Unification.RegistrationCore.InfiniteLadder.hasSum_partition_linear
#print axioms Unification.RegistrationCore.InfiniteLadder.partitionSummable_linear
#print axioms Unification.RegistrationCore.InfiniteLadder.partition_linear
#print axioms Unification.RegistrationCore.InfiniteLadder.gibbs_linear_p
#print axioms Unification.RegistrationCore.InfiniteLadder.wedge_pos
#print axioms Unification.RegistrationCore.InfiniteLadder.wedge_partitionSummable
#print axioms Unification.RegistrationCore.InfiniteLadder.wedge_exponent
#print axioms Unification.RegistrationCore.InfiniteLadder.wedgeState_p
#print axioms Unification.RegistrationCore.InfiniteLadder.wedgeState_continued
#print axioms Unification.RegistrationCore.InfiniteLadder.wedge_modular
#print axioms Unification.RegistrationCore.InfiniteLadder.truncZ_pos
#print axioms Unification.RegistrationCore.InfiniteLadder.tendsto_truncZ
#print axioms Unification.RegistrationCore.InfiniteLadder.tendsto_truncWeight
#print axioms Unification.RegistrationCore.InfiniteLadder.tendsto_truncMean
#print axioms Unification.RegistrationCore.InfiniteLadder.truncEntropy_eq
#print axioms Unification.RegistrationCore.InfiniteLadder.tendsto_truncEntropy
#print axioms Unification.RegistrationCore.InfiniteLadder.sum_levels_unit
#print axioms Unification.RegistrationCore.InfiniteLadder.pairWeight_unit
#print axioms Unification.RegistrationCore.InfiniteLadder.truncWeight_unit
#print axioms Unification.RegistrationCore.InfiniteLadder.unitState_p
#print axioms Unification.RegistrationCore.InfiniteLadder.cut_weight_tendsto
#print axioms Unification.RegistrationCore.InfiniteLadder.cut_entropy_tendsto
#print axioms Unification.RegistrationCore.InfiniteLadder.cut_boost_tendsto
#print axioms Unification.RegistrationCore.InfiniteLadder.energy_quanta_nonneg
#print axioms Unification.RegistrationCore.InfiniteLadder.hasSum_relTerm_geom
#print axioms Unification.RegistrationCore.InfiniteLadder.relEnt_geom
#print axioms Unification.RegistrationCore.InfiniteLadder.relEnt_geom_nonneg
#print axioms Unification.RegistrationCore.InfiniteLadder.entropy_le_geom
#print axioms Unification.RegistrationCore.InfiniteLadder.geom_first_law
#print axioms Unification.RegistrationCore.InfiniteLadder.entropy_le_log
#print axioms Unification.RegistrationCore.InfiniteLadder.remainder_ge
#print axioms Unification.RegistrationCore.InfiniteLadder.baseOf_mem
#print axioms Unification.RegistrationCore.InfiniteLadder.meanOccupation_baseOf
#print axioms Unification.RegistrationCore.InfiniteLadder.geomMean_energy
#print axioms Unification.RegistrationCore.InfiniteLadder.geomMean_entropy
#print axioms Unification.RegistrationCore.InfiniteLadder.entropy_hotter
#print axioms Unification.RegistrationCore.InfiniteLadder.negLog_pos
#print axioms Unification.RegistrationCore.InfiniteLadder.target_spec
#print axioms Unification.RegistrationCore.InfiniteLadder.target_remainder_ge
#print axioms Unification.RegistrationCore.InfiniteLadder.log_ratio_tendsto
#print axioms Unification.RegistrationCore.InfiniteLadder.remainder_ratio_tendsto
#print axioms Unification.RegistrationCore.InfiniteLadder.dust_symm
#print axioms Unification.RegistrationCore.InfiniteLadder.dust_quad
#print axioms Unification.RegistrationCore.InfiniteLadder.dust_not_vacuum
#print axioms Unification.RegistrationCore.InfiniteLadder.every_frame
#print axioms Unification.RegistrationCore.InfiniteLadder.ladder_carries_dust
#print axioms Unification.RegistrationCore.InfiniteLadder.hasSum_mul_prod
#print axioms Unification.RegistrationCore.InfiniteLadder.hasSum_entropy_prod
#print axioms Unification.RegistrationCore.InfiniteLadder.prod_finiteEntropy
#print axioms Unification.RegistrationCore.InfiniteLadder.entropy_prod
#print axioms Unification.RegistrationCore.InfiniteLadder.hasSum_energy_prod
#print axioms Unification.RegistrationCore.InfiniteLadder.relTerm_prod
#print axioms Unification.RegistrationCore.InfiniteLadder.hasSum_relTerm_prod
#print axioms Unification.RegistrationCore.InfiniteLadder.prod_faithful
#print axioms Unification.RegistrationCore.InfiniteLadder.geomPow_p
#print axioms Unification.RegistrationCore.InfiniteLadder.geomPow_log
#print axioms Unification.RegistrationCore.InfiniteLadder.geomPow_faithful
#print axioms Unification.RegistrationCore.InfiniteLadder.hasSum_relTerm_geomPow
#print axioms Unification.RegistrationCore.InfiniteLadder.entropy_le_geomPow
#print axioms Unification.RegistrationCore.InfiniteLadder.energy_totalQ_nonneg
#print axioms Unification.RegistrationCore.InfiniteLadder.entropy_le_log_modes
#print axioms Unification.RegistrationCore.InfiniteLadder.pow_finite
#print axioms Unification.RegistrationCore.InfiniteLadder.pow_faithful
#print axioms Unification.RegistrationCore.InfiniteLadder.relEnt_pow
#print axioms Unification.RegistrationCore.InfiniteLadder.target_remainder_le
#print axioms Unification.RegistrationCore.InfiniteLadder.many_modes
#print axioms Unification.RegistrationCore.InfiniteLadder.quad_coef_zero_lin
#print axioms Unification.RegistrationCore.InfiniteLadder.boostA_le
#print axioms Unification.RegistrationCore.InfiniteLadder.boostProbe_time
#print axioms Unification.RegistrationCore.InfiniteLadder.tiltProbe_time
#print axioms Unification.RegistrationCore.InfiniteLadder.symm_eq_smul_of_restFrame_linear
#print axioms Unification.RegistrationCore.InfiniteLadder.restFrame_time_ge_one
#print axioms Unification.RegistrationCore.InfiniteLadder.uniform_entropy
#print axioms Unification.RegistrationCore.InfiniteLadder.entropy_le_log_card
#print axioms Unification.RegistrationCore.InfiniteLadder.LadderLinkBall.ρ_finiteEntropy
#print axioms Unification.RegistrationCore.InfiniteLadder.LadderLinkBall.balance
#print axioms Unification.RegistrationCore.InfiniteLadder.LadderLinkBall.matter_first_law
#print axioms Unification.RegistrationCore.InfiniteLadder.LadderLinkBall.remainder_nonneg
#print axioms Unification.RegistrationCore.InfiniteLadder.LadderLinkBall.signs
#print axioms Unification.RegistrationCore.InfiniteLadder.LadderLinkBall.whole_link_equation
#print axioms Unification.RegistrationCore.InfiniteLadder.LadderLinkBall.links_lost_eq
#print axioms Unification.RegistrationCore.InfiniteLadder.LadderLinkBall.eightPiG
#print axioms Unification.RegistrationCore.InfiniteLadder.LadderLinkBall.einstein_remainder
#print axioms Unification.RegistrationCore.InfiniteLadder.LadderLinkBall.curvQuad_symm
#print axioms Unification.RegistrationCore.InfiniteLadder.LadderLinkBall.curvature_vacuum_of_log
#print axioms Unification.RegistrationCore.InfiniteLadder.LadderLinkBall.stress_vacuum_of_log
#print axioms Unification.RegistrationCore.InfiniteLadder.energy_scale
#print axioms Unification.RegistrationCore.InfiniteLadder.one_mode_curvature_vacuum
#print axioms Unification.RegistrationCore.InfiniteLadder.modes_curvature_vacuum
#print axioms Unification.RegistrationCore.InfiniteLadder.symm_vacuum_of_capped_links
#print axioms Unification.RegistrationCore.InfiniteLadder.LadderLinkBall.links_lost_le
#print axioms Unification.RegistrationCore.InfiniteLadder.LadderLinkBall.curvature_vacuum_finite_links
#print axioms Unification.RegistrationCore.InfiniteLadder.LadderLinkBall.stress_vacuum_finite_links
#print axioms Unification.RegistrationCore.InfiniteLadder.WholeLinkBall.curvature_vacuum_finite_links
#print axioms Unification.RegistrationCore.InfiniteLadder.WholeLinkBall.stress_vacuum_finite_links
#print axioms Unification.RegistrationCore.InfiniteLadder.remainder_ge_modes
