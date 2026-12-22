import Unification.Unruh
import Unification.RegistrationHeat.CutStationarity

/-!
# The untruncated ladder: one mode for every rest frame

A state here is a set of weights `p ≥ 0` that sum to one on a countable set of levels, with no
cut-off (`LadderState`): a state diagonal in the ladder basis. Entropy, energy and relative entropy
are series. One untruncated mode can take on any energy. Section AM of
`docs/archive/REGISTRATION_HEAT_LOG.md`.

* `relEnt_nonneg`: Gibbs' inequality for series. `geom_first_law`: `ΔS = x Δ⟨n⟩ − D`, exactly, for
  one mode's states of finite entropy and mean level.
* `geom_energy`, `geom_entropy`: the thermal state of one mode, in closed form.
* `entropy_le_log`: one mode's entropy is at most `log(2 + ⟨n⟩) + 1`.
* `target_spec`: some state moves modular energy exactly `Q`, for every `Q ≥ 0`, with `0 ≤ D ≤ Q`.
* `every_frame`: one untruncated mode takes the charge `coef (T(u,u) + X)` in every rest frame.
  `ladder_carries_dust`: dust included, which no finite sector can carry.
* `symm_vacuum_of_capped_links`: a symmetric form is a multiple of the metric if a bounded quantity
  follows it to within a fixed error.

**NOT SHOWN.** Anything about states that are not diagonal, or about the operator algebra of an
untruncated mode.
-/

namespace Unification.RegistrationCore.InfiniteLadder

open Filter Topology

set_option linter.unusedSectionVars false

noncomputable section

/-! ## The object: weights on a countable ladder -/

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

end LadderState

/-! ## One mode on its whole ladder -/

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

end OneMode

/-! ## One mode: relative entropy to its geometric state, and every charge -/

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

/-- **THEOREM** (the charge is unbounded, in one object). For every `Q ≥ 0` the state `target Q` of
the one untruncated mode has finite entropy and finite mean level, moves modular energy exactly
`Q = x (⟨n⟩ − n̄)`, and has `0 ≤ D ≤ Q`; exactly `D = Q − (S_bose(n̄ + Q/x) − S_bose(n̄))`. -/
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

end OneModeCharge

/-! ## Every rest frame from one object -/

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

/-- **THEOREM** (every rest frame from one object). Let one untruncated mode carry boost charge
`b > 0` per quantum, with reference the geometric state at base `q`, `0 < q < 1`. For any symmetric
`T`, `X` and `coef > 0` with `T_ab u^a u^b + X ≥ 0` in every rest frame, there is a family of states
of the same mode, one per rest frame, each of finite entropy and finite energy, whose boost charge
moves by exactly `coef (T_ab u^a u^b + X)`. -/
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

/-! ## A form that a bounded quantity follows -/

section FiniteLinks

open Matrix LadderState
open Unification.EntanglementEquilibrium
open Unification.Jacobson (minkowskiMatrix)
open CutEquilibrium (z0)

variable {d : ℕ}

/-- **THEOREM** (a bounded quantity cannot follow a form that is not a multiple of the metric). If
`|g_u + coef M(u,u)| ≤ τ` and `|g_u| ≤ L` in every rest frame, then `M` is a multiple of the metric.
-/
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

end FiniteLinks

end

end Unification.RegistrationCore.InfiniteLadder

#print axioms Unification.RegistrationCore.InfiniteLadder.LadderState.summable
#print axioms Unification.RegistrationCore.InfiniteLadder.LadderState.tsum_eq
#print axioms Unification.RegistrationCore.InfiniteLadder.LadderState.le_one
#print axioms Unification.RegistrationCore.InfiniteLadder.LadderState.entropy_nonneg
#print axioms Unification.RegistrationCore.InfiniteLadder.LadderState.relTerm_ge
#print axioms Unification.RegistrationCore.InfiniteLadder.LadderState.relEnt_nonneg
#print axioms Unification.RegistrationCore.InfiniteLadder.hasSum_geom_quanta
#print axioms Unification.RegistrationCore.InfiniteLadder.geom_finiteEnergy
#print axioms Unification.RegistrationCore.InfiniteLadder.geom_energy
#print axioms Unification.RegistrationCore.InfiniteLadder.hasSum_geom_entropy
#print axioms Unification.RegistrationCore.InfiniteLadder.geom_finiteEntropy
#print axioms Unification.RegistrationCore.InfiniteLadder.geom_entropy
#print axioms Unification.RegistrationCore.InfiniteLadder.geom_faithful
#print axioms Unification.RegistrationCore.InfiniteLadder.energy_quanta_nonneg
#print axioms Unification.RegistrationCore.InfiniteLadder.hasSum_relTerm_geom
#print axioms Unification.RegistrationCore.InfiniteLadder.relEnt_geom
#print axioms Unification.RegistrationCore.InfiniteLadder.relEnt_geom_nonneg
#print axioms Unification.RegistrationCore.InfiniteLadder.entropy_le_geom
#print axioms Unification.RegistrationCore.InfiniteLadder.geom_first_law
#print axioms Unification.RegistrationCore.InfiniteLadder.entropy_le_log
#print axioms Unification.RegistrationCore.InfiniteLadder.baseOf_mem
#print axioms Unification.RegistrationCore.InfiniteLadder.meanOccupation_baseOf
#print axioms Unification.RegistrationCore.InfiniteLadder.geomMean_energy
#print axioms Unification.RegistrationCore.InfiniteLadder.geomMean_entropy
#print axioms Unification.RegistrationCore.InfiniteLadder.entropy_hotter
#print axioms Unification.RegistrationCore.InfiniteLadder.negLog_pos
#print axioms Unification.RegistrationCore.InfiniteLadder.target_spec
#print axioms Unification.RegistrationCore.InfiniteLadder.dust_symm
#print axioms Unification.RegistrationCore.InfiniteLadder.dust_quad
#print axioms Unification.RegistrationCore.InfiniteLadder.dust_not_vacuum
#print axioms Unification.RegistrationCore.InfiniteLadder.every_frame
#print axioms Unification.RegistrationCore.InfiniteLadder.ladder_carries_dust
#print axioms Unification.RegistrationCore.InfiniteLadder.symm_vacuum_of_capped_links
