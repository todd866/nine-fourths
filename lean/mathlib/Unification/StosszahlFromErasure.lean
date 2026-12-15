import Unification.RecordRequiresErasure
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deriving the Stosszahlansatz Bridge from Forced Erasure at a Marginal Cut

Replaces the postulated `MovingSurfaceArrow.StosszahlansatzBridge` with a theorem derived from
first principles (reversible whole + finite marginal cut + `RecordRequiresErasure` / `RecordPrice`
/ Second Law).

## Main results

1. **Product-form (marginal) cut on a finite reversible two-component system (`A × B`, bijection
   `T : (A × B) ≃ (A × B)`):**
   - `productProject q := (fstMarginal q).prod (sndMarginal q)` is the product-form description
     keeping only the two marginals and discarding inter-component correlation.
   - `marginalCut A B n : TimeFromReversibleWhole.FiniteCut (Fin n → A × B) (MarginalHist A B n) (MarginalHist A B n)`
     realizes the marginal-only description literally as a `TimeFromReversibleWhole.FiniteCut` on
     the reversible `n`-sample ensemble whole `ensembleWhole T n`: its observation determines
     `productProject (empiricalDist x)`, it is a clean-record cut (`IsCleanRecord`), it merges
     distinct correlated ensembles sharing identical marginals (`marginalCut_merges_correlated_ensembles`),
     and under any globally reversible joint map its erased distinctions are exported into the
     unread whole (`marginalCut_erased_goes_to_whole` via `TimeFromReversibleWhole.erased_goes_to_whole`).
   - Exact finite entropy identity in bits (`Real.log 2`):
     `coarseEntropyIncreaseBits_eq_mutualInfoBits` proves
     `H_bits(productProject ((pA × pB).mapEquiv T)) - H_bits(pA × pB) = I_bits((pA × pB).mapEquiv T)`,
     with `0 ≤ coarseEntropyIncreaseBits T pA pB` (`coarseEntropyIncreaseBits_nonneg`) and
     `0 < coarseEntropyIncreaseBits T pA pB ↔ (pA × pB).mapEquiv T ≠ productProject ((pA × pB).mapEquiv T)`
     (`coarseEntropyIncreaseBits_pos_iff`). Iterating over `n` ticks telescopes to the exact sum
     of per-tick discarded mutual information bits (`stosszahlIterate_total_entropyIncreaseBits`).

2. **Exact instantiation on `MovingSurfaceArrow.kacStep` (Kac ring, Kac 1956):**
   - Without assuming molecular chaos, applying the marginal cut `productProject` to the exact
     reversible bijection `MovingSurfaceArrow.kacStep S : Equiv.Perm (ZMod N × Bool)` **derives**
     the coarse magnetization recurrence `MovingSurfaceArrow.kacCoarseDelta μ Δ₀ t`
     (`kac_stosszahlIterate_eq`) and proves that the per-tick coarse entropy increase of
     `MovingSurfaceArrow.binEntropy ((1 + Δ_t) / 2)` (in bits) equals **identically** the
     discarded site–spin mutual information `I_bits(Site; Spin)` at that tick
     (`kac_perTick_coarseEntropy_eq_discarded_mutualInfo`).
   - The molecular-chaos arrow is strictly positive iff `0 < S.card ∧ S.card < N ∧ Δ_t ≠ 0`,
     while the full reversible Kac ring returns identically at `t = 2 * N`
     (`kac_arrow_is_marginal_cut_discard`).

3. **Heat per tick `≥ k_B T ln 2 ×` discarded correlation bits (`RecordRequiresErasure` & `RecordPrice`):**
   - `freeEnergy_loss_of_productCut`: for any additive Hamiltonian `E(a, b) = E_A(a) + E_B(b)`,
     discarding correlation destroys `k_B T ln 2 · I_bits(q)` of nonequilibrium free energy.
   - `recover_correlation_heat_ge`: restoring `q` from `productProject q` dissipates at least
     `k_B T ln 2 · I_bits(q)`.
   - `excess_reset_heat_of_productCut`: resetting component `B` without access to `A` (after the
     marginal cut) pays at least `k_B T ln 2 · I_bits(q)` in excess heat over a correlation-keeping
     joint reset on `A × B`, and total reset heat `≥ k_B T ln 2 · I_bits(q)`.
   - `clean_marginal_overwrite_heat_ge`: because `I(q) ≤ H(sndMarginal q)` (and `≤ H(fstMarginal q)`),
     every `RecordRequiresErasure.CleanRecordRun` or `DirectCleanRecordRun` overwriting a marginal
     register automatically pays `≥ k_B T ln 2 · I_bits(q)` with zero extra entropy hypothesis.
   - `registrar_discarded_correlation_heat_ge`: every `RecordPrice.FiniteRegistrarRun` erasing at
     least `I_bits(q)` bits pays `≥ k_B T ln 2 · I_bits(q)` in both `resetHeat` and `totalHeat`.

4. **Discharging `StosszahlansatzBridge` and restating `stosszahlansatz_k41_heat_floor`:**
   - `derivedStosszahlansatzBridge` & `stosszahlansatzBridge_theorem` construct
     `MovingSurfaceArrow.StosszahlansatzBridge` as a **proved theorem** for every correlation-creating
     finite reversible two-component marginal cut (including the Kac ring, `kac_stosszahlansatzBridge_theorem`).
   - `stosszahlansatz_k41_heat_floor_discharged` restates `MovingSurfaceArrow.stosszahlansatz_k41_heat_floor`
     with the `StosszahlansatzBridge` hypothesis completely discharged.
   - **Single minimal remaining hypothesis:**
     `MomentumFluxViscousIdentification` — the continuum Chapman–Enskog identification that
     macroscopic Navier–Stokes viscous dissipation `ν |∇u|²` accounts for at least the microscopic
     cut's already-derived correlation-erasure heat rate `ε_cut` (`ε_cut ≤ ν * gradUSq`).
     All thermodynamic and information-theoretic steps (`R_corr → k_B T ln 2 · R_corr ≤ ε_cut`)
     are proved; deriving `ε_cut ≤ ν |∇u|²` directly from molecular collision kinetics /
     Chapman–Enskog is the sole residual target for continuum fluids.

5. **Countermodels — the arrow belongs to the cut:**
   - `productMap_zero_discard_and_zero_heat` (and `kac_empty_and_full_markers_zero_discard_zero_heat`):
     a product update `T = f × g` creates zero correlation, discards zero bits, increases coarse
     entropy by `0`, and admits zero-heat processes and zero-heat registrar runs.
   - `fullJointCut_zero_entropy_production` and `arrow_belongs_to_the_cut_kac_contrast`:
     a cut keeping the full joint distribution gives zero entropy production and admits a zero-heat
     reversible process even on the exact same correlation-creating Kac ring where the marginal cut
     produces a strictly positive entropy arrow and heat floor.
-/

namespace Unification.StosszahlFromErasure

open Finset Filter
open scoped BigOperators Topology

/-! ## Part 1: Finite Bits, Product-Form Cut, and Exact Mutual-Information Identity -/

section ProductCut

variable {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]

/-- Shannon entropy of a finite distribution in **bits** (`log 2`). -/
noncomputable abbrev entropyBits (p : Landauer.ProbDist Ω) : ℝ :=
  delta% Landauer.shannonEntropyBits p

/-- `entropyBits p` equals the entropy in bits defined in `Landauer`. -/
theorem entropyBits_eq_landauer (p : Landauer.ProbDist Ω) :
    entropyBits p = Landauer.shannonEntropyBits p := rfl

/-- Mutual information of a finite joint distribution on `A × B` in **bits** (`log 2`). -/
noncomputable def mutualInfoBits (p : Landauer.ProbDist (A × B)) : ℝ :=
  FeedbackBound.mutualInfo p / Real.log 2

/-- Explicit base-2 logarithm formula: `entropyBits p = - ∑ ω, p(ω) log₂ p(ω)`. -/
theorem entropyBits_eq_neg_sum_logb (p : Landauer.ProbDist Ω) :
    entropyBits p = - ∑ ω : Ω, p.prob ω * Real.logb 2 (p.prob ω) := by
  unfold entropyBits
  rw [Landauer.shannonEntropy_eq_neg_sum, neg_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  unfold Real.logb
  ring

/-- Nonnegativity of Shannon entropy in bits. -/
theorem entropyBits_nonneg (p : Landauer.ProbDist Ω) : 0 ≤ entropyBits p :=
  div_nonneg (Landauer.shannonEntropy_nonneg p) (Real.log_pos one_lt_two).le

/-- Bijection invariance of Shannon entropy in bits. -/
theorem entropyBits_mapEquiv {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (e : Ω₁ ≃ Ω₂) (p : Landauer.ProbDist Ω₁) :
    entropyBits (p.mapEquiv e) = entropyBits p := by
  unfold entropyBits
  rw [Landauer.shannonEntropy_mapEquiv]

/-- Product additivity of Shannon entropy in bits: `H_bits(pA × pB) = H_bits(pA) + H_bits(pB)`. -/
theorem entropyBits_prod (pA : Landauer.ProbDist A) (pB : Landauer.ProbDist B) :
    entropyBits (pA.prod pB) = entropyBits pA + entropyBits pB := by
  unfold entropyBits
  rw [Landauer.shannonEntropy_prod, add_div]

/-- Exact formula `I_bits(p) = H_bits(p_A) + H_bits(p_B) - H_bits(p)`. -/
theorem mutualInfoBits_eq_sub (p : Landauer.ProbDist (A × B)) :
    mutualInfoBits p =
      entropyBits (FeedbackBound.fstMarginal p) +
        entropyBits (FeedbackBound.sndMarginal p) - entropyBits p := by
  unfold mutualInfoBits entropyBits FeedbackBound.mutualInfo
  ring

/-- Converting `mutualInfoBits` back to nats recovers `FeedbackBound.mutualInfo`. -/
theorem mutualInfoBits_mul_log_two (p : Landauer.ProbDist (A × B)) :
    mutualInfoBits p * Real.log 2 = FeedbackBound.mutualInfo p := by
  unfold mutualInfoBits
  exact div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne'

/-- Nonnegativity of mutual information in bits (`0 ≤ I_bits(p)`). -/
theorem mutualInfoBits_nonneg (p : Landauer.ProbDist (A × B)) : 0 ≤ mutualInfoBits p :=
  div_nonneg (FeedbackBound.mutualInfo_nonneg p) (Real.log_pos one_lt_two).le

/-- Product-form (marginal-only) projection on `ProbDist (A × B)`: keeps only the marginals
`(p_A, p_B)` and discards all inter-component correlation (`p ↦ p_A × p_B`). -/
def productProject (p : Landauer.ProbDist (A × B)) : Landauer.ProbDist (A × B) :=
  (FeedbackBound.fstMarginal p).prod (FeedbackBound.sndMarginal p)

@[simp]
theorem productProject_prod (pA : Landauer.ProbDist A) (pB : Landauer.ProbDist B) :
    productProject (pA.prod pB) = pA.prod pB := by
  unfold productProject
  rw [FeedbackBound.fstMarginal_prod, FeedbackBound.sndMarginal_prod]

@[simp]
theorem productProject_idempotent (p : Landauer.ProbDist (A × B)) :
    productProject (productProject p) = productProject p :=
  productProject_prod _ _

/-- `I_bits(p) = 0` iff `p` is already a product distribution (`p = productProject p`). -/
theorem mutualInfoBits_eq_zero_iff (p : Landauer.ProbDist (A × B)) :
    mutualInfoBits p = 0 ↔ p = productProject p := by
  unfold mutualInfoBits productProject
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [div_eq_zero_iff, or_iff_left hlog]
  exact FeedbackBound.mutualInfo_eq_zero_iff p

/-- `I_bits(p) > 0` iff `p` carries genuine correlation between its marginals (`p ≠ productProject p`). -/
theorem mutualInfoBits_pos_iff (p : Landauer.ProbDist (A × B)) :
    0 < mutualInfoBits p ↔ p ≠ productProject p := by
  rw [lt_iff_le_and_ne, and_iff_right (mutualInfoBits_nonneg p), ne_comm]
  exact not_congr (mutualInfoBits_eq_zero_iff p)

/-- Projecting a joint distribution onto the product of its marginals raises Shannon entropy
(in bits) by **exactly** the discarded mutual information `I_bits(q)`. -/
theorem productProject_entropyBits_sub (q : Landauer.ProbDist (A × B)) :
    entropyBits (productProject q) - entropyBits q = mutualInfoBits q := by
  unfold productProject
  rw [entropyBits_prod, mutualInfoBits_eq_sub]

/-- Reversible whole on the two-component product state space `A × B` with bijection `T`. -/
def twoComponentWhole (T : (A × B) ≃ (A × B)) :
    TimeFromReversibleWhole.ReversibleWhole (A × B) where
  T := T

/-- One tick of the product-form (Stosszahlansatz) evolution: apply the reversible bijection `T`
and then discard inter-component correlation via `productProject`. -/
def stosszahlStep (T : (A × B) ≃ (A × B)) (p : Landauer.ProbDist (A × B)) :
    Landauer.ProbDist (A × B) :=
  productProject (p.mapEquiv T)

/-- Iterated product-form (Stosszahlansatz) evolution after `t` ticks starting from `p₀`. -/
def stosszahlIterate (T : (A × B) ≃ (A × B)) (p₀ : Landauer.ProbDist (A × B)) :
    ℕ → Landauer.ProbDist (A × B)
  | 0 => p₀
  | t + 1 => stosszahlStep T (stosszahlIterate T p₀ t)

@[simp]
theorem stosszahlIterate_zero (T : (A × B) ≃ (A × B)) (p₀ : Landauer.ProbDist (A × B)) :
    stosszahlIterate T p₀ 0 = p₀ := rfl

@[simp]
theorem stosszahlIterate_succ (T : (A × B) ≃ (A × B)) (p₀ : Landauer.ProbDist (A × B)) (t : ℕ) :
    stosszahlIterate T p₀ (t + 1) = stosszahlStep T (stosszahlIterate T p₀ t) := rfl

/-- Per-tick coarse entropy increase (in bits) of the product-form description starting from
`pA × pB` under reversible update `T : (A × B) ≃ (A × B)`. -/
noncomputable def coarseEntropyIncreaseBits (T : (A × B) ≃ (A × B))
    (pA : Landauer.ProbDist A) (pB : Landauer.ProbDist B) : ℝ :=
  entropyBits (stosszahlStep T (pA.prod pB)) - entropyBits (pA.prod pB)

/-- **Core Theorem (Part 1a — Exact Finite Identity in Bits):**
For any finite reversible two-component system `(A × B, T)` starting in product form `pA × pB`,
the coarse entropy increase per tick of the product description equals **identically** the
mutual information discarded at that tick (in bits with `log 2`). -/
theorem coarseEntropyIncreaseBits_eq_mutualInfoBits (T : (A × B) ≃ (A × B))
    (pA : Landauer.ProbDist A) (pB : Landauer.ProbDist B) :
    coarseEntropyIncreaseBits T pA pB = mutualInfoBits ((pA.prod pB).mapEquiv T) := by
  unfold coarseEntropyIncreaseBits stosszahlStep
  rw [← entropyBits_mapEquiv T (pA.prod pB)]
  exact productProject_entropyBits_sub ((pA.prod pB).mapEquiv T)

/-- **Core Theorem (Part 1b — Nonnegativity / Coarse Second Law):**
The per-tick coarse entropy increase of the product description is always nonnegative. -/
theorem coarseEntropyIncreaseBits_nonneg (T : (A × B) ≃ (A × B))
    (pA : Landauer.ProbDist A) (pB : Landauer.ProbDist B) :
    0 ≤ coarseEntropyIncreaseBits T pA pB := by
  rw [coarseEntropyIncreaseBits_eq_mutualInfoBits]
  exact mutualInfoBits_nonneg _

/-- **Core Theorem (Part 1c — Strict Arrow iff Correlation Created):**
The per-tick coarse entropy increase of the product description is strictly positive
**if and only if** the reversible update `T` creates correlation between the marginals
(`(pA × pB).mapEquiv T ≠ productProject ((pA × pB).mapEquiv T)`). -/
theorem coarseEntropyIncreaseBits_pos_iff (T : (A × B) ≃ (A × B))
    (pA : Landauer.ProbDist A) (pB : Landauer.ProbDist B) :
    0 < coarseEntropyIncreaseBits T pA pB ↔
      (pA.prod pB).mapEquiv T ≠ productProject ((pA.prod pB).mapEquiv T) := by
  rw [coarseEntropyIncreaseBits_eq_mutualInfoBits]
  exact mutualInfoBits_pos_iff _

/-- At every tick `t`, the iterated Stosszahlansatz state is a product distribution
(once initialized from a product state `pA × pB`). -/
theorem stosszahlIterate_is_product (T : (A × B) ≃ (A × B))
    (pA : Landauer.ProbDist A) (pB : Landauer.ProbDist B) (t : ℕ) :
    productProject (stosszahlIterate T (pA.prod pB) t) =
      stosszahlIterate T (pA.prod pB) t := by
  cases t with
  | zero => exact productProject_prod pA pB
  | succ t => exact productProject_idempotent _

/-- At every tick `t`, the iterated Stosszahlansatz coarse entropy increase equals the exact
mutual information discarded at tick `t`, is nonnegative, and is strictly positive iff tick `t`
creates correlation. -/
theorem stosszahlIterate_step_entropyIncreaseBits (T : (A × B) ≃ (A × B))
    (pA : Landauer.ProbDist A) (pB : Landauer.ProbDist B) (t : ℕ) :
    let p_t := stosszahlIterate T (pA.prod pB) t
    entropyBits (stosszahlIterate T (pA.prod pB) (t + 1)) - entropyBits p_t =
      mutualInfoBits (p_t.mapEquiv T) ∧
    0 ≤ entropyBits (stosszahlIterate T (pA.prod pB) (t + 1)) - entropyBits p_t ∧
    (0 < entropyBits (stosszahlIterate T (pA.prod pB) (t + 1)) - entropyBits p_t ↔
      p_t.mapEquiv T ≠ productProject (p_t.mapEquiv T)) := by
  dsimp only
  set p_t := stosszahlIterate T (pA.prod pB) t
  have heq :
      entropyBits (stosszahlStep T p_t) - entropyBits p_t = mutualInfoBits (p_t.mapEquiv T) := by
    unfold stosszahlStep
    rw [← entropyBits_mapEquiv T p_t]
    exact productProject_entropyBits_sub (p_t.mapEquiv T)
  refine ⟨heq, ?_, ?_⟩
  · rw [stosszahlIterate_succ, heq]; exact mutualInfoBits_nonneg _
  · rw [stosszahlIterate_succ, heq]; exact mutualInfoBits_pos_iff _

/-- Telescoping over `n` ticks: total coarse entropy increase of the product description equals
the exact sum of mutual information bits discarded across ticks `0, ..., n - 1`. -/
theorem stosszahlIterate_total_entropyIncreaseBits (T : (A × B) ≃ (A × B))
    (pA : Landauer.ProbDist A) (pB : Landauer.ProbDist B) (n : ℕ) :
    entropyBits (stosszahlIterate T (pA.prod pB) n) - entropyBits (pA.prod pB) =
      ∑ t : Fin n, mutualInfoBits ((stosszahlIterate T (pA.prod pB) t.val).mapEquiv T) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hstep := (stosszahlIterate_step_entropyIncreaseBits T pA pB n).1
    linarith

/-! ### FiniteCut Realization of the Marginal-Only Cut on an `n`-Sample Ensemble -/

section EnsembleFiniteCut

/-- Marginal histogram record for an `n`-sample ensemble on `A × B`: keeps ONLY the `A`-marginal
counts and `B`-marginal counts (discarding pairing/correlation between `A` and `B`). -/
abbrev MarginalHist (A B : Type*) (n : ℕ) := (A → Fin (n + 1)) × (B → Fin (n + 1))

/-- Full joint histogram record for an `n`-sample ensemble on `A × B` (keeps all correlations). -/
abbrev JointHist (A B : Type*) (n : ℕ) := (A × B) → Fin (n + 1)

/-- Reversible bijection lifting `T : (A × B) ≃ (A × B)` samplewise to the `n`-sample ensemble
`Fin n → A × B`. -/
def ensembleEquiv (T : (A × B) ≃ (A × B)) (n : ℕ) :
    (Fin n → A × B) ≃ (Fin n → A × B) :=
  Equiv.piCongrRight fun _ => T

/-- The `n`-sample ensemble as a `TimeFromReversibleWhole.ReversibleWhole`. -/
def ensembleWhole (T : (A × B) ≃ (A × B)) (n : ℕ) :
    TimeFromReversibleWhole.ReversibleWhole (Fin n → A × B) where
  T := ensembleEquiv T n

/-- Marginal count of `a : A` in ensemble `x : Fin n → A × B`. -/
def countA [DecidableEq A] {n : ℕ} (x : Fin n → A × B) (a : A) : Fin (n + 1) :=
  ⟨(Finset.univ.filter fun i : Fin n => (x i).1 = a).card,
    Nat.lt_succ_of_le (by simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _)⟩

/-- Marginal count of `b : B` in ensemble `x : Fin n → A × B`. -/
def countB [DecidableEq B] {n : ℕ} (x : Fin n → A × B) (b : B) : Fin (n + 1) :=
  ⟨(Finset.univ.filter fun i : Fin n => (x i).2 = b).card,
    Nat.lt_succ_of_le (by simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _)⟩

/-- Joint count of `(a, b) : A × B` in ensemble `x : Fin n → A × B`. -/
def countJoint [DecidableEq A] [DecidableEq B] {n : ℕ} (x : Fin n → A × B) (z : A × B) :
    Fin (n + 1) :=
  ⟨(Finset.univ.filter fun i : Fin n => x i = z).card,
    Nat.lt_succ_of_le (by simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _)⟩

/-- **Marginal-only cut as a `TimeFromReversibleWhole.FiniteCut`:**
observes only the marginal histograms `(countA x, countB x)` of an `n`-sample ensemble on `A × B`,
storing them cleanly in the finite memory `MarginalHist A B n` and discarding pairing correlations. -/
def marginalCut (A B : Type*) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (n : ℕ) :
    TimeFromReversibleWhole.FiniteCut (Fin n → A × B) (MarginalHist A B n) (MarginalHist A B n) where
  obs x := (countA x, countB x)
  u _ m := m

/-- **Full-joint cut as a `TimeFromReversibleWhole.FiniteCut`:**
observes the complete joint histogram `countJoint x` on `A × B`, discarding no correlation. -/
def jointCut (A B : Type*) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (n : ℕ) :
    TimeFromReversibleWhole.FiniteCut (Fin n → A × B) (JointHist A B n) (JointHist A B n) where
  obs x := countJoint x
  u _ m := m

/-- `marginalCut` is a clean-record cut (`RecordRequiresErasure.IsCleanRecord`). -/
theorem marginalCut_isCleanRecord [DecidableEq A] [DecidableEq B] (n : ℕ) :
    RecordRequiresErasure.IsCleanRecord (marginalCut A B n) id :=
  fun _ _ => rfl

/-- Empirical joint probability distribution on `A × B` of a nonempty `n`-sample ensemble. -/
noncomputable def empiricalDist [DecidableEq A] [DecidableEq B] {n : ℕ} [NeZero n]
    (x : Fin n → A × B) : Landauer.ProbDist (A × B) where
  prob z := ((countJoint x z).val : ℝ) / (n : ℝ)
  nonneg _ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  sum_eq_one := by
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    rw [← Finset.sum_div]
    have hsumNat : (∑ z : A × B, (countJoint x z).val) = n := by
      unfold countJoint
      simp only
      have hpart := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (A × B)))
        (f := x) (fun _ _ => Finset.mem_univ _)
      simpa using hpart.symm
    have hsumR : (∑ z : A × B, ((countJoint x z).val : ℝ)) = (n : ℝ) := by
      exact_mod_cast hsumNat
    rw [hsumR, div_self hn]

/-- Applying the reversible ensemble bijection `ensembleEquiv T n` pushes forward the empirical
joint distribution by `.mapEquiv T`. -/
theorem empiricalDist_ensembleEquiv [DecidableEq A] [DecidableEq B] {n : ℕ} [NeZero n]
    (T : (A × B) ≃ (A × B)) (x : Fin n → A × B) :
    empiricalDist (ensembleEquiv T n x) = (empiricalDist x).mapEquiv T := by
  ext z
  unfold empiricalDist Landauer.ProbDist.mapEquiv countJoint ensembleEquiv
  dsimp only
  congr 2
  refine congrArg Finset.card ?_
  ext i
  simp [← Equiv.eq_symm_apply]

/-- The first marginal of `empiricalDist x` equals `countA x / n`. -/
theorem fstMarginal_empiricalDist [DecidableEq A] [DecidableEq B] {n : ℕ} [NeZero n]
    (x : Fin n → A × B) (a : A) :
    (FeedbackBound.fstMarginal (empiricalDist x)).prob a = ((countA x a).val : ℝ) / (n : ℝ) := by
  unfold FeedbackBound.fstMarginal empiricalDist countJoint countA
  dsimp only
  rw [← Finset.sum_div]
  congr 1
  have hnat :
      (∑ b : B, (Finset.univ.filter fun i : Fin n => x i = (a, b)).card) =
        (Finset.univ.filter fun i : Fin n => (x i).1 = a).card := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun i : Fin n => (x i).1 = a)
      (t := (Finset.univ : Finset B))
      (f := fun i : Fin n => (x i).2)
      (fun _ _ => Finset.mem_univ _)
    rw [hpart]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    ext i
    simp [Prod.ext_iff]
  exact_mod_cast hnat

/-- The second marginal of `empiricalDist x` equals `countB x / n`. -/
theorem sndMarginal_empiricalDist [DecidableEq A] [DecidableEq B] {n : ℕ} [NeZero n]
    (x : Fin n → A × B) (b : B) :
    (FeedbackBound.sndMarginal (empiricalDist x)).prob b = ((countB x b).val : ℝ) / (n : ℝ) := by
  unfold FeedbackBound.sndMarginal empiricalDist countJoint countB
  dsimp only
  rw [← Finset.sum_div]
  congr 1
  have hnat :
      (∑ a : A, (Finset.univ.filter fun i : Fin n => x i = (a, b)).card) =
        (Finset.univ.filter fun i : Fin n => (x i).2 = b).card := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun i : Fin n => (x i).2 = b)
      (t := (Finset.univ : Finset A))
      (f := fun i : Fin n => (x i).1)
      (fun _ _ => Finset.mem_univ _)
    rw [hpart]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    ext i
    simp [Prod.ext_iff, and_comm]
  exact_mod_cast hnat

/-- The marginal cut `marginalCut A B n` determines the product-form distribution
`productProject (empiricalDist x)` uniquely. -/
theorem productProject_empiricalDist_determined_by_marginalCut [DecidableEq A] [DecidableEq B]
    {n : ℕ} [NeZero n] {x₁ x₂ : Fin n → A × B}
    (hobs : (marginalCut A B n).obs x₁ = (marginalCut A B n).obs x₂) :
    productProject (empiricalDist x₁) = productProject (empiricalDist x₂) := by
  have hA : countA x₁ = countA x₂ := congrArg Prod.fst hobs
  have hB : countB x₁ = countB x₂ := congrArg Prod.snd hobs
  ext ⟨a, b⟩
  unfold productProject Landauer.ProbDist.prod
  dsimp only
  rw [fstMarginal_empiricalDist, fstMarginal_empiricalDist,
    sndMarginal_empiricalDist, sndMarginal_empiricalDist, hA, hB]

/-- **Correlation Erasure at `marginalCut`:**
Whenever `2 ≤ |A|`, `2 ≤ |B|`, and `2 ≤ n`, `marginalCut A B n` merges distinct ensembles with
identical marginals `(countA, countB)` but strictly different joint distributions (and different
`jointCut` observations): the marginal cut literally discards inter-component correlation. -/
theorem marginalCut_merges_correlated_ensembles [DecidableEq A] [DecidableEq B]
    {n : ℕ} [NeZero n] (hA : 2 ≤ Fintype.card A) (hB : 2 ≤ Fintype.card B) (hn : 2 ≤ n) :
    ∃ x₁ x₂ : Fin n → A × B,
      (marginalCut A B n).obs x₁ = (marginalCut A B n).obs x₂ ∧
      (jointCut A B n).obs x₁ ≠ (jointCut A B n).obs x₂ ∧
      empiricalDist x₁ ≠ empiricalDist x₂ := by
  obtain ⟨a₁, a₂, ha⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card A by omega)
  obtain ⟨b₁, b₂, hb⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card B by omega)
  let x₁ : Fin n → A × B := fun i => if i.val = 0 then (a₁, b₁) else (a₂, b₂)
  let x₂ : Fin n → A × B := fun i =>
    if i.val = 0 then (a₁, b₂) else if i.val = 1 then (a₂, b₁) else (a₂, b₂)
  have hA_eq : countA x₁ = countA x₂ := by
    ext a
    unfold countA
    dsimp only
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, x₁, x₂]
    split_ifs <;> rfl
  have hB_eq : countB x₁ = countB x₂ := by
    ext b
    unfold countB
    dsimp only
    have hbij :
        (Finset.univ.filter fun i : Fin n => (x₁ i).2 = b).card =
          (Finset.univ.filter fun i : Fin n => (x₂ i).2 = b).card := by
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      let sw : Equiv.Perm (Fin n) := Equiv.swap i0 i1
      refine Finset.card_bij (fun i _ => sw i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        by_cases h0 : i = i0
        · subst h0
          simp only [sw, Equiv.swap_apply_left, x₁, x₂, i0, i1] at hi ⊢
          simpa using hi
        · by_cases h1 : i = i1
          · subst h1
            simp only [sw, Equiv.swap_apply_right, x₁, x₂, i0, i1] at hi ⊢
            simpa using hi
          · have hsw : sw i = i := Equiv.swap_apply_of_ne_of_ne h0 h1
            have hv0 : i.val ≠ 0 := fun hv => h0 (Fin.ext hv)
            have hv1 : i.val ≠ 1 := fun hv => h1 (Fin.ext hv)
            rw [hsw]
            simp only [x₁, x₂, hv0, hv1, ↓reduceIte] at hi ⊢
            exact hi
      · intro i _ j _ hij
        exact sw.injective hij
      · intro j hj
        refine ⟨sw j, ?_, sw.symm_apply_apply j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_cases h0 : j = i0
        · subst h0
          simp only [sw, Equiv.swap_apply_left, x₁, x₂, i0, i1] at hj ⊢
          simpa using hj
        · by_cases h1 : j = i1
          · subst h1
            simp only [sw, Equiv.swap_apply_right, x₁, x₂, i0, i1] at hj ⊢
            simpa using hj
          · have hsw : sw j = j := Equiv.swap_apply_of_ne_of_ne h0 h1
            have hv0 : j.val ≠ 0 := fun hv => h0 (Fin.ext hv)
            have hv1 : j.val ≠ 1 := fun hv => h1 (Fin.ext hv)
            rw [hsw]
            simp only [x₁, x₂, hv0, hv1, ↓reduceIte] at hj ⊢
            exact hj
    exact hbij
  have hobs : (marginalCut A B n).obs x₁ = (marginalCut A B n).obs x₂ :=
    Prod.ext hA_eq hB_eq
  have hcount1 : (countJoint x₁ (a₁, b₁)).val ≥ 1 := by
    unfold countJoint
    dsimp only
    have hmem : (⟨0, by omega⟩ : Fin n) ∈ Finset.univ.filter fun i : Fin n => x₁ i = (a₁, b₁) := by
      simp [x₁]
    exact Finset.card_pos.mpr ⟨_, hmem⟩
  have hcount2 : (countJoint x₂ (a₁, b₁)).val = 0 := by
    unfold countJoint
    dsimp only
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    simp only [x₂]
    split_ifs with h0 h1
    · intro h; exact hb (congrArg Prod.snd h).symm
    · intro h; exact ha (congrArg Prod.fst h).symm
    · intro h; exact ha (congrArg Prod.fst h).symm
  have hjoint_ne : (jointCut A B n).obs x₁ ≠ (jointCut A B n).obs x₂ := by
    intro h
    have hv := congrArg (fun f => (f (a₁, b₁)).val) h
    change (countJoint x₁ (a₁, b₁)).val = (countJoint x₂ (a₁, b₁)).val at hv
    omega
  have hemp_ne : empiricalDist x₁ ≠ empiricalDist x₂ := by
    intro h
    have hp := congrArg (fun d => d.prob (a₁, b₁)) h
    unfold empiricalDist at hp
    dsimp only at hp
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [div_left_inj₀ hn_pos.ne'] at hp
    have hnat : (countJoint x₁ (a₁, b₁)).val = (countJoint x₂ (a₁, b₁)).val := by
      exact_mod_cast hp
    omega
  exact ⟨x₁, x₂, hobs, hjoint_ne, hemp_ne⟩

/-- **Erased Correlations Go to the Unread Whole (`erased_goes_to_whole`):**
Under any globally reversible joint map `F` implementing the clean marginal-cut update at ensemble
state `x`, all prior marginal-record states inject into the unread whole `(Fin n → A × B)`. -/
theorem marginalCut_erased_goes_to_whole [DecidableEq A] [DecidableEq B] (n : ℕ)
    (hM : 2 ≤ Fintype.card (MarginalHist A B n))
    (F : ((Fin n → A × B) × MarginalHist A B n) ≃ ((Fin n → A × B) × MarginalHist A B n))
    (x : Fin n → A × B)
    (hFx : ∀ m : MarginalHist A B n, (F (x, m)).2 = (marginalCut A B n).obs x) :
    Function.Injective (fun m : MarginalHist A B n => (F (x, m)).1) :=
  (RecordRequiresErasure.clean_record_slice_merges_all
    (marginalCut A B n) id (marginalCut_isCleanRecord n) hM).2 F x hFx

end EnsembleFiniteCut

end ProductCut

/-! ## Part 2: Exact Instantiation on the Kac Ring (`MovingSurfaceArrow.kacStep`) -/

section KacRingInstantiation

/-- Marker fraction `μ = |S| / N` on a Kac ring of size `N` with marker set `S : Finset (ZMod N)`. -/
noncomputable def kacMarkerFraction {N : ℕ} (S : Finset (ZMod N)) : ℝ :=
  (S.card : ℝ) / (N : ℝ)

theorem kacMarkerFraction_nonneg {N : ℕ} (S : Finset (ZMod N)) :
    0 ≤ kacMarkerFraction S :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem kacMarkerFraction_le_one {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    kacMarkerFraction S ≤ 1 := by
  unfold kacMarkerFraction
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  rw [div_le_one hNpos]
  have hle : S.card ≤ N := by
    simpa [ZMod.card N] using Finset.card_le_univ S
  exact_mod_cast hle

/-- Binary spin distribution on `Bool` with magnetization bias `Δ ∈ [-1, 1]`:
`prob true = (1 + Δ) / 2` and `prob false = (1 - Δ) / 2`. -/
noncomputable def spinDist (Δ : ℝ) (hΔ : |Δ| ≤ 1) : Landauer.ProbDist Bool where
  prob b := if b then (1 + Δ) / 2 else (1 - Δ) / 2
  nonneg b := by
    have h := abs_le.mp hΔ
    cases b <;> dsimp <;> linarith
  sum_eq_one := by
    rw [Fintype.sum_bool]
    dsimp
    ring

/-- The Shannon entropy of `spinDist Δ hΔ` (in nats) equals `MovingSurfaceArrow.binEntropy ((1 + Δ) / 2)`. -/
theorem shannonEntropy_spinDist (Δ : ℝ) (hΔ : |Δ| ≤ 1) :
    Landauer.shannonEntropy (spinDist Δ hΔ) = MovingSurfaceArrow.binEntropy ((1 + Δ) / 2) := by
  unfold Landauer.shannonEntropy spinDist MovingSurfaceArrow.binEntropy
  rw [Fintype.sum_bool]
  have hsub : 1 - (1 + Δ) / 2 = (1 - Δ) / 2 := by ring
  simp only [Real.negMulLog_def, hsub, ↓reduceIte, Bool.false_eq_true]
  ring

/-- Propagating the bias bound `|Δ| ≤ 1` under the Kac contraction factor `1 - 2 μ`. -/
theorem abs_kacCoarseDelta_le_one {μ Δ₀ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hΔ₀ : |Δ₀| ≤ 1) (t : ℕ) :
    |MovingSurfaceArrow.kacCoarseDelta μ Δ₀ t| ≤ 1 := by
  unfold MovingSurfaceArrow.kacCoarseDelta
  rw [abs_mul, abs_pow]
  have hfac : |1 - 2 * μ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    |1 - 2 * μ| ^ t * |Δ₀| ≤ 1 ^ t * 1 :=
      mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hfac t) hΔ₀ (abs_nonneg _) (by positivity)
    _ = 1 := by simp

/-- After one exact reversible Kac step from `uniform × spinDist Δ`, the site marginal stays
uniform on `ZMod N`. -/
theorem kac_fstMarginal_after_step {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (Δ : ℝ) (hΔ : |Δ| ≤ 1) :
    FeedbackBound.fstMarginal
      ((Landauer.ProbDist.uniform.prod (spinDist Δ hΔ)).mapEquiv (MovingSurfaceArrow.kacStep S)) =
      Landauer.ProbDist.uniform := by
  ext j
  unfold FeedbackBound.fstMarginal Landauer.ProbDist.mapEquiv Landauer.ProbDist.prod
    Landauer.ProbDist.uniform MovingSurfaceArrow.kacStep
  simp only [Equiv.coe_fn_symm_mk]
  rw [Fintype.sum_bool, ← mul_add]
  have hsum :
      (spinDist Δ hΔ).prob (Bool.xor true (decide (j - 1 ∈ S))) +
        (spinDist Δ hΔ).prob (Bool.xor false (decide (j - 1 ∈ S))) = 1 := by
    cases h : decide (j - 1 ∈ S) <;> dsimp [spinDist] <;> ring
  rw [hsum, mul_one]

/-- After one exact reversible Kac step from `uniform × spinDist Δ`, the spin marginal equals
`spinDist ((1 - 2 μ) * Δ)` with `μ = S.card / N` — **deriving** the Stosszahlansatz
magnetization contraction directly from the marginal cut with no molecular-chaos assumption. -/
theorem kac_sndMarginal_after_step {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (Δ : ℝ) (hΔ : |Δ| ≤ 1)
    (hΔ' : |(1 - 2 * kacMarkerFraction S) * Δ| ≤ 1) :
    FeedbackBound.sndMarginal
      ((Landauer.ProbDist.uniform.prod (spinDist Δ hΔ)).mapEquiv (MovingSurfaceArrow.kacStep S)) =
      spinDist ((1 - 2 * kacMarkerFraction S) * Δ) hΔ' := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hcard_le : S.card ≤ N := by
    simpa [ZMod.card N] using Finset.card_le_univ S
  ext b
  unfold FeedbackBound.sndMarginal Landauer.ProbDist.mapEquiv Landauer.ProbDist.prod
    Landauer.ProbDist.uniform MovingSurfaceArrow.kacStep
  simp only [Equiv.coe_fn_symm_mk]
  rw [ZMod.card N, ← Finset.mul_sum]
  have hreindex :
      (∑ j : ZMod N, (spinDist Δ hΔ).prob (Bool.xor b (decide (j - 1 ∈ S)))) =
        ∑ i : ZMod N, (spinDist Δ hΔ).prob (Bool.xor b (decide (i ∈ S))) :=
    Fintype.sum_equiv (Equiv.subRight (1 : ZMod N)) _ _ (fun _ => rfl)
  rw [hreindex, ← Finset.sum_add_sum_compl S]
  have hS :
      (∑ i ∈ S, (spinDist Δ hΔ).prob (Bool.xor b (decide (i ∈ S)))) =
        (S.card : ℝ) * (spinDist Δ hΔ).prob (!b) := by
    have hpt : ∀ i ∈ S,
        (spinDist Δ hΔ).prob (Bool.xor b (decide (i ∈ S))) = (spinDist Δ hΔ).prob (!b) := by
      intro i hi
      simp [hi]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
  have hSc :
      (∑ i ∈ Sᶜ, (spinDist Δ hΔ).prob (Bool.xor b (decide (i ∈ S)))) =
        ((N : ℝ) - (S.card : ℝ)) * (spinDist Δ hΔ).prob b := by
    have hpt : ∀ i ∈ Sᶜ,
        (spinDist Δ hΔ).prob (Bool.xor b (decide (i ∈ S))) = (spinDist Δ hΔ).prob b := by
      intro i hi
      have hni : i ∉ S := Finset.mem_compl.mp hi
      simp [hni]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, Finset.card_compl, ZMod.card N,
      Nat.cast_sub hcard_le]
  rw [hS, hSc]
  unfold kacMarkerFraction spinDist
  cases b <;>
    simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] <;>
    field_simp [hN_ne] <;>
    ring

/-- **Derivation of `MovingSurfaceArrow.kacCoarseDelta` from the Marginal Cut:**
Iterating `stosszahlStep (kacStep S)` from `uniform × spinDist Δ₀` yields at every tick `t : ℕ`
the exact product distribution `uniform × spinDist (kacCoarseDelta μ Δ₀ t)`. -/
theorem kac_stosszahlIterate_eq {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (Δ₀ : ℝ) (hΔ₀ : |Δ₀| ≤ 1) (t : ℕ) :
    stosszahlIterate (MovingSurfaceArrow.kacStep S)
      (Landauer.ProbDist.uniform.prod (spinDist Δ₀ hΔ₀)) t =
      Landauer.ProbDist.uniform.prod
        (spinDist (MovingSurfaceArrow.kacCoarseDelta (kacMarkerFraction S) Δ₀ t)
          (abs_kacCoarseDelta_le_one (kacMarkerFraction_nonneg S)
            (kacMarkerFraction_le_one S) hΔ₀ t)) := by
  induction t with
  | zero =>
    ext ⟨j, b⟩
    simp [stosszahlIterate, MovingSurfaceArrow.kacCoarseDelta]
  | succ t ih =>
    rw [stosszahlIterate_succ, ih]
    unfold stosszahlStep productProject
    have hstep :
        MovingSurfaceArrow.kacCoarseDelta (kacMarkerFraction S) Δ₀ (t + 1) =
          (1 - 2 * kacMarkerFraction S) *
            MovingSurfaceArrow.kacCoarseDelta (kacMarkerFraction S) Δ₀ t :=
      MovingSurfaceArrow.kacCoarseDelta_step _ _ _
    have hΔ' :
        |(1 - 2 * kacMarkerFraction S) *
          MovingSurfaceArrow.kacCoarseDelta (kacMarkerFraction S) Δ₀ t| ≤ 1 := by
      rw [← hstep]
      exact abs_kacCoarseDelta_le_one (kacMarkerFraction_nonneg S)
        (kacMarkerFraction_le_one S) hΔ₀ (t + 1)
    rw [kac_fstMarginal_after_step, kac_sndMarginal_after_step S _ _ hΔ']
    congr 1
    ext b
    simp [spinDist, hstep]

/-- Exact characterization of correlation creation on one Kac ring tick:
`kacStep S` creates site–spin correlation from `uniform × spinDist Δ` **if and only if**
the marker set is nontrivial (`0 < S.card < N`) and the spin bias is nonzero (`Δ ≠ 0`). -/
theorem kac_step_creates_correlation_iff {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (Δ : ℝ) (hΔ : |Δ| ≤ 1) :
    (Landauer.ProbDist.uniform.prod (spinDist Δ hΔ)).mapEquiv (MovingSurfaceArrow.kacStep S) ≠
        productProject
          ((Landauer.ProbDist.uniform.prod (spinDist Δ hΔ)).mapEquiv
            (MovingSurfaceArrow.kacStep S)) ↔
      0 < S.card ∧ S.card < N ∧ Δ ≠ 0 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hcard_le : S.card ≤ N := by
    simpa [ZMod.card N] using Finset.card_le_univ S
  constructor
  · intro hne
    by_contra hnot
    apply hne
    set q := (Landauer.ProbDist.uniform.prod (spinDist Δ hΔ)).mapEquiv
      (MovingSurfaceArrow.kacStep S)
    have hcases : S.card = 0 ∨ S.card = N ∨ Δ = 0 := by
      by_cases h0 : 0 < S.card
      · by_cases hlt : S.card < N
        · right; right
          by_contra hΔ0
          exact hnot ⟨h0, hlt, hΔ0⟩
        · right; left; omega
      · left; omega
    have hΔ' : |(1 - 2 * kacMarkerFraction S) * Δ| ≤ 1 := by
      have h1 := abs_kacCoarseDelta_le_one (kacMarkerFraction_nonneg S)
        (kacMarkerFraction_le_one S) hΔ 1
      simpa [MovingSurfaceArrow.kacCoarseDelta] using h1
    have hproj :
        productProject q =
          Landauer.ProbDist.uniform.prod (spinDist ((1 - 2 * kacMarkerFraction S) * Δ) hΔ') := by
      unfold productProject
      rw [kac_fstMarginal_after_step, kac_sndMarginal_after_step S Δ hΔ hΔ']
    rw [hproj]
    rcases hcases with h0 | hfull | hΔ0
    · have hSempty : S = ∅ := Finset.card_eq_zero.mp h0
      have hμ0 : kacMarkerFraction S = 0 := by simp [kacMarkerFraction, h0]
      ext ⟨j, b⟩
      simp only [q, Landauer.ProbDist.mapEquiv, Landauer.ProbDist.prod,
        Landauer.ProbDist.uniform, MovingSurfaceArrow.kacStep, Equiv.coe_fn_symm_mk, spinDist]
      rw [hμ0, hSempty]
      simp
    · have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa [ZMod.card N] using hfull)
      have hμ1 : kacMarkerFraction S = 1 := by
        unfold kacMarkerFraction
        rw [hfull, div_self hN_ne]
      ext ⟨j, b⟩
      simp only [q, Landauer.ProbDist.mapEquiv, Landauer.ProbDist.prod,
        Landauer.ProbDist.uniform, MovingSurfaceArrow.kacStep, Equiv.coe_fn_symm_mk, spinDist]
      rw [hμ1, hSuniv]
      cases b <;>
        simp only [Finset.mem_univ, decide_true, Bool.xor_true, Bool.not_false, Bool.not_true,
          ↓reduceIte, Bool.false_eq_true] <;>
        ring
    · ext ⟨j, b⟩
      cases h : decide (j - 1 ∈ S) <;> cases b <;>
        simp [q, hΔ0, Landauer.ProbDist.mapEquiv, Landauer.ProbDist.prod,
          Landauer.ProbDist.uniform, MovingSurfaceArrow.kacStep, spinDist]
  · rintro ⟨hpos, hlt, hΔ0⟩ heq
    obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp hpos
    have hSnotUniv : S ≠ Finset.univ := by
      intro hU
      have hcard : S.card = N := by simpa [ZMod.card N] using congrArg Finset.card hU
      omega
    obtain ⟨i₂, hi₂⟩ : ∃ i₂ : ZMod N, i₂ ∉ S := by
      by_contra hall
      push Not at hall
      exact hSnotUniv (Finset.eq_univ_iff_forall.mpr hall)
    have h1 := congrArg (fun d => d.prob (i₁ + 1, true)) heq
    have h2 := congrArg (fun d => d.prob (i₂ + 1, true)) heq
    have hprod_eq :
        (productProject
          ((Landauer.ProbDist.uniform.prod (spinDist Δ hΔ)).mapEquiv
            (MovingSurfaceArrow.kacStep S))).prob (i₁ + 1, true) =
        (productProject
          ((Landauer.ProbDist.uniform.prod (spinDist Δ hΔ)).mapEquiv
            (MovingSurfaceArrow.kacStep S))).prob (i₂ + 1, true) := by
      unfold productProject
      rw [kac_fstMarginal_after_step]
      rfl
    have hqeq :
        ((Landauer.ProbDist.uniform.prod (spinDist Δ hΔ)).mapEquiv
          (MovingSurfaceArrow.kacStep S)).prob (i₁ + 1, true) =
        ((Landauer.ProbDist.uniform.prod (spinDist Δ hΔ)).mapEquiv
          (MovingSurfaceArrow.kacStep S)).prob (i₂ + 1, true) :=
      h1.trans (hprod_eq.trans h2.symm)
    simp only [Landauer.ProbDist.mapEquiv, Landauer.ProbDist.prod, Landauer.ProbDist.uniform,
      MovingSurfaceArrow.kacStep, Equiv.coe_fn_symm_mk, add_sub_cancel_right, hi₁, hi₂,
      decide_true, decide_false, Bool.xor_true, Bool.xor_false, Bool.not_true,
      spinDist, Bool.false_eq_true, ↓reduceIte, ZMod.card N] at hqeq
    have hinv_ne : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero hN_ne
    have hbias : (1 - Δ) / 2 = (1 + Δ) / 2 := mul_left_cancel₀ hinv_ne hqeq
    apply hΔ0
    linarith

/-- **Part 2 Main Theorem (`kac_perTick_coarseEntropy_eq_discarded_mutualInfo`):**
On `MovingSurfaceArrow.kacStep S`, at every tick `t : ℕ`, the per-tick coarse entropy increase
of `MovingSurfaceArrow.binEntropy ((1 + kacCoarseDelta μ Δ₀ t) / 2)` (in bits) is **identically**
the site–spin mutual information discarded by the marginal cut at tick `t`, is nonnegative, and
is strictly positive iff `0 < S.card ∧ S.card < N ∧ kacCoarseDelta μ Δ₀ t ≠ 0`. -/
theorem kac_perTick_coarseEntropy_eq_discarded_mutualInfo {N : ℕ} [NeZero N]
    (S : Finset (ZMod N)) (Δ₀ : ℝ) (hΔ₀ : |Δ₀| ≤ 1) (t : ℕ) :
    let μ := kacMarkerFraction S
    let Δ_t := MovingSurfaceArrow.kacCoarseDelta μ Δ₀ t
    let hΔ_t := abs_kacCoarseDelta_le_one (kacMarkerFraction_nonneg S)
      (kacMarkerFraction_le_one S) hΔ₀ t
    let q_t := (Landauer.ProbDist.uniform.prod (spinDist Δ_t hΔ_t)).mapEquiv
      (MovingSurfaceArrow.kacStep S)
    (MovingSurfaceArrow.binEntropy ((1 + MovingSurfaceArrow.kacCoarseDelta μ Δ₀ (t + 1)) / 2) -
      MovingSurfaceArrow.binEntropy ((1 + Δ_t) / 2)) / Real.log 2 = mutualInfoBits q_t ∧
    0 ≤ (MovingSurfaceArrow.binEntropy ((1 + MovingSurfaceArrow.kacCoarseDelta μ Δ₀ (t + 1)) / 2) -
      MovingSurfaceArrow.binEntropy ((1 + Δ_t) / 2)) / Real.log 2 ∧
    (0 < (MovingSurfaceArrow.binEntropy ((1 + MovingSurfaceArrow.kacCoarseDelta μ Δ₀ (t + 1)) / 2) -
      MovingSurfaceArrow.binEntropy ((1 + Δ_t) / 2)) / Real.log 2 ↔
      0 < S.card ∧ S.card < N ∧ Δ_t ≠ 0) := by
  dsimp only
  set μ := kacMarkerFraction S
  set Δ_t := MovingSurfaceArrow.kacCoarseDelta μ Δ₀ t
  set hΔ_t := abs_kacCoarseDelta_le_one (kacMarkerFraction_nonneg S)
    (kacMarkerFraction_le_one S) hΔ₀ t
  set hΔ_t1 := abs_kacCoarseDelta_le_one (kacMarkerFraction_nonneg S)
    (kacMarkerFraction_le_one S) hΔ₀ (t + 1)
  have hstep_eq := (stosszahlIterate_step_entropyIncreaseBits (MovingSurfaceArrow.kacStep S)
    Landauer.ProbDist.uniform (spinDist Δ₀ hΔ₀) t).1
  rw [kac_stosszahlIterate_eq S Δ₀ hΔ₀ (t + 1), kac_stosszahlIterate_eq S Δ₀ hΔ₀ t] at hstep_eq
  rw [entropyBits_prod, entropyBits_prod] at hstep_eq
  have hdiff :
      (MovingSurfaceArrow.binEntropy ((1 + MovingSurfaceArrow.kacCoarseDelta μ Δ₀ (t + 1)) / 2) -
        MovingSurfaceArrow.binEntropy ((1 + Δ_t) / 2)) / Real.log 2 =
      mutualInfoBits
        ((Landauer.ProbDist.uniform.prod (spinDist Δ_t hΔ_t)).mapEquiv
          (MovingSurfaceArrow.kacStep S)) := by
    have hbin :
        (MovingSurfaceArrow.binEntropy ((1 + MovingSurfaceArrow.kacCoarseDelta μ Δ₀ (t + 1)) / 2) -
          MovingSurfaceArrow.binEntropy ((1 + Δ_t) / 2)) / Real.log 2 =
        entropyBits (spinDist (MovingSurfaceArrow.kacCoarseDelta μ Δ₀ (t + 1)) hΔ_t1) -
          entropyBits (spinDist Δ_t hΔ_t) := by
      unfold entropyBits
      rw [shannonEntropy_spinDist, shannonEntropy_spinDist, sub_div]
    rw [hbin]
    linarith
  refine ⟨hdiff, ?_, ?_⟩
  · rw [hdiff]; exact mutualInfoBits_nonneg _
  · rw [hdiff, mutualInfoBits_pos_iff]
    exact kac_step_creates_correlation_iff S Δ_t hΔ_t

/-- **Kac Ring Synthesis:**
For `0 < S.card < N`, `2 * S.card ≠ N`, and `0 < |Δ₀| ≤ 1`:
1. Microscopically, `kacStep S` returns every state and every joint distribution identically after
   `2 * N` steps, conserving exact joint entropy at every tick;
2. Under the marginal cut, at **every** tick `t` (including `t = 2 * N`), the discarded site–spin
   correlation is strictly positive and equals the exact coarse entropy rise in bits. -/
theorem kac_arrow_is_marginal_cut_discard {N : ℕ} [NeZero N]
    (S : Finset (ZMod N)) {Δ₀ : ℝ} (hSpos : 0 < S.card) (hSlt : S.card < N)
    (hSnotHalf : 2 * S.card ≠ N) (hΔ0_pos : 0 < |Δ₀|) (hΔ0_le : |Δ₀| ≤ 1) :
    let μ := kacMarkerFraction S
    let p₀ := Landauer.ProbDist.uniform.prod (spinDist Δ₀ hΔ0_le)
    (∀ x : ZMod N × Bool, ((MovingSurfaceArrow.kacStep S) ^ (2 * N)) x = x) ∧
    p₀.mapEquiv ((MovingSurfaceArrow.kacStep S) ^ (2 * N)) = p₀ ∧
    (∀ t : ℕ, entropyBits (p₀.mapEquiv ((MovingSurfaceArrow.kacStep S) ^ t)) = entropyBits p₀) ∧
    (∀ t : ℕ,
      let Δ_t := MovingSurfaceArrow.kacCoarseDelta μ Δ₀ t
      let hΔ_t := abs_kacCoarseDelta_le_one (kacMarkerFraction_nonneg S)
        (kacMarkerFraction_le_one S) hΔ0_le t
      let q_t := (Landauer.ProbDist.uniform.prod (spinDist Δ_t hΔ_t)).mapEquiv
        (MovingSurfaceArrow.kacStep S)
      0 < mutualInfoBits q_t ∧
      (MovingSurfaceArrow.binEntropy ((1 + MovingSurfaceArrow.kacCoarseDelta μ Δ₀ (t + 1)) / 2) -
        MovingSurfaceArrow.binEntropy ((1 + Δ_t) / 2)) / Real.log 2 = mutualInfoBits q_t) := by
  dsimp only
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hfac_ne : 1 - 2 * kacMarkerFraction S ≠ 0 := by
    intro h0
    unfold kacMarkerFraction at h0
    have hmul : (N : ℝ) - 2 * (S.card : ℝ) = 0 := by
      have := congrArg (fun r => r * (N : ℝ)) h0
      field_simp [hN_ne] at this
      linarith
    have hnat : 2 * S.card = N := by
      have : (2 * S.card : ℝ) = (N : ℝ) := by linarith
      exact_mod_cast this
    exact hSnotHalf hnat
  have hΔ0_ne : Δ₀ ≠ 0 := abs_pos.mp hΔ0_pos
  refine ⟨MovingSurfaceArrow.kacStep_recurrent_two_N S, ?_, fun t => entropyBits_mapEquiv _ _, ?_⟩
  · ext x
    unfold Landauer.ProbDist.mapEquiv
    dsimp only
    have hinv : ((MovingSurfaceArrow.kacStep S) ^ (2 * N)).symm x = x := by
      apply ((MovingSurfaceArrow.kacStep S) ^ (2 * N)).injective
      rw [Equiv.apply_symm_apply, MovingSurfaceArrow.kacStep_recurrent_two_N S]
    rw [hinv]
  · intro t
    have h := kac_perTick_coarseEntropy_eq_discarded_mutualInfo S Δ₀ hΔ0_le t
    dsimp only at h
    have hΔt_ne : MovingSurfaceArrow.kacCoarseDelta (kacMarkerFraction S) Δ₀ t ≠ 0 :=
      mul_ne_zero (pow_ne_zero t hfac_ne) hΔ0_ne
    have hpos : 0 < mutualInfoBits
        ((Landauer.ProbDist.uniform.prod
          (spinDist (MovingSurfaceArrow.kacCoarseDelta (kacMarkerFraction S) Δ₀ t)
            (abs_kacCoarseDelta_le_one (kacMarkerFraction_nonneg S)
              (kacMarkerFraction_le_one S) hΔ0_le t))).mapEquiv
          (MovingSurfaceArrow.kacStep S)) := by
      rw [← h.1]
      exact h.2.2.mpr ⟨hSpos, hSlt, hΔt_ne⟩
    exact ⟨hpos, h.1⟩

end KacRingInstantiation

/-! ## Part 3: Thermodynamic Heat Floor per Tick via `RecordRequiresErasure` & `RecordPrice` -/

section HeatPerTick

variable {A B : Type*} [Fintype A] [Fintype B]

/-- **Nonequilibrium Free-Energy Dissipation of the Marginal Cut:**
For any additive Hamiltonian `E(a, b) = E_A(a) + E_B(b)`, projecting `q ↦ productProject q`
preserves mean energy and destroys **exactly** `k_B T ln 2 * mutualInfoBits q` of nonequilibrium
free energy. -/
theorem freeEnergy_loss_of_productCut (bath : Landauer.ThermalBath)
    (E_A : A → ℝ) (E_B : B → ℝ) (q : Landauer.ProbDist (A × B)) :
    let E : A × B → ℝ := fun x => E_A x.1 + E_B x.2
    FeedbackBound.noneqFreeEnergy bath E q -
      FeedbackBound.noneqFreeEnergy bath E (productProject q) =
      bath.kT * Real.log 2 * mutualInfoBits q := by
  dsimp only
  have hmean : ∀ p : Landauer.ProbDist (A × B),
      FeedbackBound.meanEnergy p (fun x => E_A x.1 + E_B x.2) =
        FeedbackBound.meanEnergy (FeedbackBound.fstMarginal p) E_A +
          FeedbackBound.meanEnergy (FeedbackBound.sndMarginal p) E_B := by
    intro p
    unfold FeedbackBound.meanEnergy WriteRate.meanEnergy FeedbackBound.fstMarginal FeedbackBound.sndMarginal
    dsimp only
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Fintype.sum_prod_type]
      simp_rw [← Finset.sum_mul]
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [← Finset.sum_mul]
  have hE_eq :
      FeedbackBound.meanEnergy q (fun x => E_A x.1 + E_B x.2) =
        FeedbackBound.meanEnergy (productProject q) (fun x => E_A x.1 + E_B x.2) := by
    rw [hmean q, hmean (productProject q)]
    unfold productProject
    rw [FeedbackBound.fstMarginal_prod, FeedbackBound.sndMarginal_prod]
  unfold FeedbackBound.noneqFreeEnergy
  rw [hE_eq]
  have hS :
      Landauer.shannonEntropy (productProject q) - Landauer.shannonEntropy q =
        Real.log 2 * mutualInfoBits q := by
    unfold productProject
    rw [Landauer.shannonEntropy_prod, mul_comm, mutualInfoBits_mul_log_two]
    rfl
  calc
    FeedbackBound.meanEnergy (productProject q) (fun x => E_A x.1 + E_B x.2) -
        bath.kT * Landauer.shannonEntropy q -
      (FeedbackBound.meanEnergy (productProject q) (fun x => E_A x.1 + E_B x.2) -
        bath.kT * Landauer.shannonEntropy (productProject q))
      = bath.kT * (Landauer.shannonEntropy (productProject q) - Landauer.shannonEntropy q) := by
        ring
    _ = bath.kT * (Real.log 2 * mutualInfoBits q) := by rw [hS]
    _ = bath.kT * Real.log 2 * mutualInfoBits q := by ring

/-- **Correlation-Recovery Landauer Bound:**
Any thermodynamic process on `A × B` restoring the correlated state `q` from its coarse product
projection `productProject q` dissipates at least `k_B T ln 2 * mutualInfoBits q` of heat. -/
theorem recover_correlation_heat_ge {bath : Landauer.ThermalBath}
    (q : Landauer.ProbDist (A × B))
    (proc : Landauer.ThermodynamicProcess (Ω := A × B) bath)
    (hInit : proc.initial = productProject q)
    (hFinal : proc.final = q) :
    bath.kT * Real.log 2 * mutualInfoBits q ≤ proc.heat := by
  have h2 := Landauer.heat_ge_of_second_law proc
  rw [hInit, hFinal] at h2
  have hS :
      Landauer.shannonEntropy (productProject q) - Landauer.shannonEntropy q =
        Real.log 2 * mutualInfoBits q := by
    unfold productProject
    rw [Landauer.shannonEntropy_prod, mul_comm, mutualInfoBits_mul_log_two]
    rfl
  rw [hS, ← mul_assoc] at h2
  exact h2

/-- **Exact Excess Reset Heat Caused by the Marginal Cut:**
With full joint access to `A × B`, resetting `B` to `pointMass b₀` while preserving `A` has
minimal Clausius heat `Q_joint_min = k_B T * (S(q) - S(fstMarginal q))` (achieved with equality
by an ideal joint reset). Without access to `A` (after the marginal cut discards correlation),
**every** reset `resetB` of `sndMarginal q` to `pointMass b₀` pays:
1. excess heat `resetB.heat - Q_joint_min ≥ k_B T ln 2 * mutualInfoBits q` (exact!), and
2. total heat `resetB.heat ≥ k_B T ln 2 * mutualInfoBits q`. -/
theorem excess_reset_heat_of_productCut [DecidableEq B] {bath : Landauer.ThermalBath}
    (q : Landauer.ProbDist (A × B)) (b₀ : B)
    (resetB : Landauer.ThermodynamicProcess (Ω := B) bath)
    (hInit : resetB.initial = FeedbackBound.sndMarginal q)
    (hFinal : resetB.final = Landauer.ProbDist.pointMass b₀) :
    let Q_joint_min := bath.kT * (Landauer.shannonEntropy q -
      Landauer.shannonEntropy (FeedbackBound.fstMarginal q))
    (∃ idealJoint : Landauer.ThermodynamicProcess (Ω := A × B) bath,
      idealJoint.initial = q ∧
      idealJoint.final = (FeedbackBound.fstMarginal q).prod (Landauer.ProbDist.pointMass b₀) ∧
      idealJoint.heat = Q_joint_min) ∧
    bath.kT * Real.log 2 * mutualInfoBits q ≤ resetB.heat - Q_joint_min ∧
    bath.kT * Real.log 2 * mutualInfoBits q ≤ resetB.heat := by
  dsimp only
  set Q_joint_min := bath.kT * (Landauer.shannonEntropy q -
    Landauer.shannonEntropy (FeedbackBound.fstMarginal q))
  have hQjoint_nonneg : 0 ≤ Q_joint_min :=
    mul_nonneg bath.kT_pos.le (sub_nonneg.mpr (FeedbackBound.shannonEntropy_fstMarginal_le q))
  have hIdeal : ∃ idealJoint : Landauer.ThermodynamicProcess (Ω := A × B) bath,
      idealJoint.initial = q ∧
      idealJoint.final = (FeedbackBound.fstMarginal q).prod (Landauer.ProbDist.pointMass b₀) ∧
      idealJoint.heat = Q_joint_min := by
    refine ⟨{
      initial := q
      final := (FeedbackBound.fstMarginal q).prod (Landauer.ProbDist.pointMass b₀)
      heat := Q_joint_min
      second_law := Landauer.second_law_of_heat_ge_entropy_drop _ _ (by
        rw [Landauer.shannonEntropy_prod, Landauer.shannonEntropy_pointMass, add_zero]) },
      rfl, rfl, rfl⟩
  have hReset := Landauer.erasure_to_pointMass_heat_ge resetB b₀ hFinal
  rw [hInit] at hReset
  have hexcess : bath.kT * Real.log 2 * mutualInfoBits q ≤ resetB.heat - Q_joint_min := by
    have heq :
        bath.kT * Real.log 2 * mutualInfoBits q =
          bath.kT * Landauer.shannonEntropy (FeedbackBound.sndMarginal q) - Q_joint_min := by
      have hMI : Real.log 2 * mutualInfoBits q = FeedbackBound.mutualInfo q := by
        rw [mul_comm, mutualInfoBits_mul_log_two]
      rw [mul_assoc, hMI]
      unfold FeedbackBound.mutualInfo Q_joint_min
      ring
    linarith
  exact ⟨hIdeal, hexcess, by linarith⟩

/-- Unconditional entropy dominance: discarded mutual information never exceeds the marginal
entropy of either component, discharging `CleanRecordRun.prior_entropy_ge` with zero extra
hypothesis. -/
theorem mutualInfoBits_mul_log_two_le_marginals (q : Landauer.ProbDist (A × B)) :
    mutualInfoBits q * Real.log 2 ≤ Landauer.shannonEntropy (FeedbackBound.fstMarginal q) ∧
    mutualInfoBits q * Real.log 2 ≤ Landauer.shannonEntropy (FeedbackBound.sndMarginal q) := by
  rw [mutualInfoBits_mul_log_two]
  exact ⟨FeedbackBound.mutualInfo_le_shannonEntropy_fst q,
    FeedbackBound.mutualInfo_le_shannonEntropy_snd q⟩

/-- **Heat Floor via `RecordRequiresErasure` (Clean Marginal Overwrite / Reset):**
Because `mutualInfoBits q * ln 2 ≤ H(sndMarginal q)` is a theorem, any single-tick
`RecordRequiresErasure.CleanRecordRun` or `DirectCleanRecordRun` on `B` (or any clean overwrite
process via `RecordRequiresErasure.write_free_only_onto_blank` taking `pSrc × sndMarginal q` to
`codeReadoutJoint pSrc read`) pays at least `k_B T ln 2 * mutualInfoBits q` per tick. -/
theorem clean_marginal_overwrite_heat_ge {Src : Type*} [Fintype Src] [DecidableEq B]
    {bath : Landauer.ThermalBath} (T : (A × B) ≃ (A × B))
    (pA : Landauer.ProbDist A) (pB : Landauer.ProbDist B) :
    let q := (pA.prod pB).mapEquiv T
    (∀ run : RecordRequiresErasure.CleanRecordRun Src B bath 1 (mutualInfoBits q),
      bath.kT * Real.log 2 * coarseEntropyIncreaseBits T pA pB ≤ run.totalHeat) ∧
    (∀ run : RecordRequiresErasure.DirectCleanRecordRun Src B bath 1 (mutualInfoBits q),
      bath.kT * Real.log 2 * coarseEntropyIncreaseBits T pA pB ≤ run.totalHeat) ∧
    (∀ (pSrc : Landauer.ProbDist Src) (read : Src → B)
      (w : Landauer.ThermodynamicProcess (Ω := Src × B) bath),
      w.initial = pSrc.prod (FeedbackBound.sndMarginal q) →
      w.final = FeedbackBound.codeReadoutJoint pSrc read →
      bath.kT * Real.log 2 * coarseEntropyIncreaseBits T pA pB ≤ w.heat) := by
  dsimp only
  set q := (pA.prod pB).mapEquiv T
  rw [coarseEntropyIncreaseBits_eq_mutualInfoBits T pA pB]
  refine ⟨fun run => ?_, fun run => ?_, fun pSrc read w hInit hFinal => ?_⟩
  · have h := run.totalHeat_ge.2.2
    simpa [Nat.cast_one, mul_one] using h
  · have h := run.totalHeat_ge
    simpa [Nat.cast_one, mul_one] using h
  · have hW := (RecordRequiresErasure.write_free_only_onto_blank bath pSrc
      (FeedbackBound.sndMarginal q) read).1 w hInit hFinal
    have hMI := (mutualInfoBits_mul_log_two_le_marginals q).2
    have hscale :
        bath.kT * (mutualInfoBits q * Real.log 2) ≤
          bath.kT * Landauer.shannonEntropy (FeedbackBound.sndMarginal q) :=
      mul_le_mul_of_nonneg_left hMI bath.kT_pos.le
    calc
      bath.kT * Real.log 2 * mutualInfoBits q
          = bath.kT * (mutualInfoBits q * Real.log 2) := by ring
      _ ≤ bath.kT * Landauer.shannonEntropy (FeedbackBound.sndMarginal q) := hscale
      _ ≤ w.heat := hW

/-- **Heat Floor via `RecordPrice.FiniteRegistrarRun`:**
Any `RecordPrice.FiniteRegistrarRun` erasing at least the discarded correlation bits
`mutualInfoBits ((pA × pB).mapEquiv T)` dissipates at least
`k_B T ln 2 * coarseEntropyIncreaseBits T pA pB` in both `resetHeat` and `totalHeat`. -/
theorem registrar_discarded_correlation_heat_ge {Cell : Type*} [DecidableEq Cell] [Fintype Cell]
    {bath : Landauer.ThermalBath} (T : (A × B) ≃ (A × B))
    (pA : Landauer.ProbDist A) (pB : Landauer.ProbDist B)
    (R : RecordPrice.FiniteRegistrarRun Cell bath)
    (hErase : mutualInfoBits ((pA.prod pB).mapEquiv T) ≤ R.erasedBits) :
    bath.kT * Real.log 2 * coarseEntropyIncreaseBits T pA pB ≤ R.resetHeat ∧
    bath.kT * Real.log 2 * coarseEntropyIncreaseBits T pA pB ≤ R.totalHeat := by
  rw [coarseEntropyIncreaseBits_eq_mutualInfoBits T pA pB]
  exact TimeFromReversibleWhole.landauer_of_merged_bits R hErase

/-- **Multi-Tick Cumulative Heat Floor:**
Over `n` ticks of the Stosszahlansatz evolution `stosszahlIterate T (pA × pB)`, if tick `t`
dissipates heat `Q_t ≥ k_B T ln 2 * I_bits(step_t)` (proved above for clean overwrites, excess
resets, correlation recovery, and `FiniteRegistrarRun`), then total heat over `n` ticks is at
least `k_B T ln 2 * (H_bits(p_n) - H_bits(p_0))`. -/
theorem multiTick_stosszahl_heat_floor {bath : Landauer.ThermalBath} (T : (A × B) ≃ (A × B))
    (pA : Landauer.ProbDist A) (pB : Landauer.ProbDist B) (n : ℕ)
    (Q : Fin n → ℝ)
    (hQ : ∀ t : Fin n,
      bath.kT * Real.log 2 *
        mutualInfoBits ((stosszahlIterate T (pA.prod pB) t.val).mapEquiv T) ≤ Q t) :
    bath.kT * Real.log 2 *
      (entropyBits (stosszahlIterate T (pA.prod pB) n) - entropyBits (pA.prod pB)) ≤
      ∑ t : Fin n, Q t := by
  rw [stosszahlIterate_total_entropyIncreaseBits T pA pB n, Finset.mul_sum]
  exact Finset.sum_le_sum fun t _ => hQ t

/-- **Kac Ring Per-Tick Heat Floor:**
Instantiates the heat floor on `MovingSurfaceArrow.kacStep S`: at every tick `t`, both a clean
marginal overwrite (via `RecordRequiresErasure`) and a `RecordPrice.FiniteRegistrarRun` erasing
the discarded site–spin correlation dissipate at least
`k_B T * (binEntropy ((1 + Δ_{t+1})/2) - binEntropy ((1 + Δ_t)/2))`. -/
theorem kac_perTick_heat_floor {N : ℕ} [NeZero N] {Cell Src : Type*}
    [DecidableEq Cell] [Fintype Cell] [Fintype Src]
    {bath : Landauer.ThermalBath} (S : Finset (ZMod N)) (Δ₀ : ℝ) (hΔ₀ : |Δ₀| ≤ 1) (t : ℕ) :
    let μ := kacMarkerFraction S
    let Δ_t := MovingSurfaceArrow.kacCoarseDelta μ Δ₀ t
    let hΔ_t := abs_kacCoarseDelta_le_one (kacMarkerFraction_nonneg S)
      (kacMarkerFraction_le_one S) hΔ₀ t
    let q_t := (Landauer.ProbDist.uniform.prod (spinDist Δ_t hΔ_t)).mapEquiv
      (MovingSurfaceArrow.kacStep S)
    let ΔH_nats :=
      MovingSurfaceArrow.binEntropy ((1 + MovingSurfaceArrow.kacCoarseDelta μ Δ₀ (t + 1)) / 2) -
        MovingSurfaceArrow.binEntropy ((1 + Δ_t) / 2)
    bath.kT * Real.log 2 * mutualInfoBits q_t = bath.kT * ΔH_nats ∧
    (∀ run : RecordRequiresErasure.CleanRecordRun Src Bool bath 1 (mutualInfoBits q_t),
      bath.kT * ΔH_nats ≤ run.totalHeat) ∧
    (∀ R : RecordPrice.FiniteRegistrarRun Cell bath,
      mutualInfoBits q_t ≤ R.erasedBits →
      bath.kT * ΔH_nats ≤ R.totalHeat) := by
  dsimp only
  set μ := kacMarkerFraction S
  set Δ_t := MovingSurfaceArrow.kacCoarseDelta μ Δ₀ t
  set hΔ_t := abs_kacCoarseDelta_le_one (kacMarkerFraction_nonneg S)
    (kacMarkerFraction_le_one S) hΔ₀ t
  set q_t := (Landauer.ProbDist.uniform.prod (spinDist Δ_t hΔ_t)).mapEquiv
    (MovingSurfaceArrow.kacStep S)
  set ΔH_nats :=
    MovingSurfaceArrow.binEntropy ((1 + MovingSurfaceArrow.kacCoarseDelta μ Δ₀ (t + 1)) / 2) -
      MovingSurfaceArrow.binEntropy ((1 + Δ_t) / 2)
  have hkac := (kac_perTick_coarseEntropy_eq_discarded_mutualInfo S Δ₀ hΔ₀ t).1
  have hlogNe : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hEq : bath.kT * Real.log 2 * mutualInfoBits q_t = bath.kT * ΔH_nats := by
    rw [← hkac]
    field_simp [hlogNe]
    rfl
  refine ⟨hEq, fun run => ?_, fun R hErase => ?_⟩
  · have h := (clean_marginal_overwrite_heat_ge (Src := Src) (bath := bath)
      (MovingSurfaceArrow.kacStep S) Landauer.ProbDist.uniform (spinDist Δ_t hΔ_t)).1 run
    rw [coarseEntropyIncreaseBits_eq_mutualInfoBits, hEq] at h
    exact h
  · have h := (registrar_discarded_correlation_heat_ge (bath := bath)
      (MovingSurfaceArrow.kacStep S) Landauer.ProbDist.uniform (spinDist Δ_t hΔ_t) R hErase).2
    rw [coarseEntropyIncreaseBits_eq_mutualInfoBits, hEq] at h
    exact h

end HeatPerTick

/-! ## Part 4: Discharging `StosszahlansatzBridge` & Restating `stosszahlansatz_k41_heat_floor` -/

section DischargeStosszahlansatzBridge

variable {A B : Type*} [Fintype A] [Fintype B]

/-- **Derived `StosszahlansatzBridge` (Theorem-Backed Construction):**
For any finite reversible two-component system `(A × B, T)` starting in product form `pA × pB`
whose tick of duration `δt > 0` creates correlation, the nonequilibrium free-energy dissipation
rate `(F(q) - F(productProject q)) / δt` satisfies every field of
`MovingSurfaceArrow.StosszahlansatzBridge` as a **proved theorem** (with `R_corr` derived as
`mutualInfoBits q / δt`, not assumed). -/
noncomputable def derivedStosszahlansatzBridge (bath : Landauer.ThermalBath)
    (T : (A × B) ≃ (A × B)) (pA : Landauer.ProbDist A) (pB : Landauer.ProbDist B)
    (hCorr : (pA.prod pB).mapEquiv T ≠ productProject ((pA.prod pB).mapEquiv T))
    {δt : ℝ} (hδt : 0 < δt) (E_A : A → ℝ) (E_B : B → ℝ) :
    MovingSurfaceArrow.StosszahlansatzBridge where
  kB := bath.k
  T := bath.T
  ε_visc :=
    (FeedbackBound.noneqFreeEnergy bath (fun x => E_A x.1 + E_B x.2) ((pA.prod pB).mapEquiv T) -
      FeedbackBound.noneqFreeEnergy bath (fun x => E_A x.1 + E_B x.2)
        (productProject ((pA.prod pB).mapEquiv T))) / δt
  R_corr := mutualInfoBits ((pA.prod pB).mapEquiv T) / δt
  hkB := bath.hk
  hT := bath.hT
  hR := div_pos ((mutualInfoBits_pos_iff _).mpr hCorr) hδt
  bridge_eq := by
    rw [freeEnergy_loss_of_productCut bath E_A E_B ((pA.prod pB).mapEquiv T)]
    unfold Landauer.ThermalBath.kT
    ring

/-- **`StosszahlansatzBridge` Discharged as a Theorem:**
For every correlation-creating finite reversible two-component marginal cut (`(A × B, T)`,
`pA × pB`, tick duration `δt > 0`, thermal bath `bath`, additive energy `E_A + E_B`):
1. `MovingSurfaceArrow.StosszahlansatzBridge` holds as a proved theorem with
   `R_corr = coarseEntropyIncreaseBits T pA pB / δt > 0` and
   `ε_visc = (F(q) - F(productProject q)) / δt = k_B T ln 2 * R_corr`;
2. Every physical per-tick heat `Q_tick` obeying the derived `RecordRequiresErasure` /
   `RecordPrice` Landauer floor (`k_B T ln 2 * mutualInfoBits q ≤ Q_tick`) satisfies
   `k_B T ln 2 * R_corr = bridge.ε_visc ≤ Q_tick / δt`. -/
theorem stosszahlansatzBridge_theorem (bath : Landauer.ThermalBath)
    (T : (A × B) ≃ (A × B)) (pA : Landauer.ProbDist A) (pB : Landauer.ProbDist B)
    (hCorr : (pA.prod pB).mapEquiv T ≠ productProject ((pA.prod pB).mapEquiv T))
    {δt : ℝ} (hδt : 0 < δt) (E_A : A → ℝ) (E_B : B → ℝ) :
    let bridge := derivedStosszahlansatzBridge bath T pA pB hCorr hδt E_A E_B
    bridge.kB = bath.k ∧
    bridge.T = bath.T ∧
    bridge.R_corr = coarseEntropyIncreaseBits T pA pB / δt ∧
    0 < bridge.R_corr ∧
    bridge.ε_visc = bath.k * bath.T * Real.log 2 * bridge.R_corr ∧
    (∀ Q_tick : ℝ,
      bath.kT * Real.log 2 * mutualInfoBits ((pA.prod pB).mapEquiv T) ≤ Q_tick →
      bridge.ε_visc ≤ Q_tick / δt) := by
  dsimp only
  set bridge := derivedStosszahlansatzBridge bath T pA pB hCorr hδt E_A E_B
  refine ⟨rfl, rfl, ?_, bridge.hR, bridge.bridge_eq, fun Q_tick hQ => ?_⟩
  · change mutualInfoBits ((pA.prod pB).mapEquiv T) / δt =
      coarseEntropyIncreaseBits T pA pB / δt
    rw [coarseEntropyIncreaseBits_eq_mutualInfoBits]
  · rw [bridge.bridge_eq]
    have hrew :
        bath.k * bath.T * Real.log 2 * (mutualInfoBits ((pA.prod pB).mapEquiv T) / δt) =
          (bath.kT * Real.log 2 * mutualInfoBits ((pA.prod pB).mapEquiv T)) / δt := by
      unfold Landauer.ThermalBath.kT
      ring
    change bath.k * bath.T * Real.log 2 * (mutualInfoBits ((pA.prod pB).mapEquiv T) / δt) ≤
      Q_tick / δt
    rw [hrew]
    exact div_le_div_of_nonneg_right hQ hδt.le

/-- **Kac Ring Specialization of `stosszahlansatzBridge_theorem`:**
For any nontrivial Kac ring (`0 < S.card < N`) with nonzero spin bias `Δ ≠ 0`,
`StosszahlansatzBridge` is a proved theorem (no molecular-chaos hypothesis required). -/
theorem kac_stosszahlansatzBridge_theorem {N : ℕ} [NeZero N] (bath : Landauer.ThermalBath)
    (S : Finset (ZMod N)) {Δ : ℝ} (hSpos : 0 < S.card) (hSlt : S.card < N)
    (hΔ_ne : Δ ≠ 0) (hΔ : |Δ| ≤ 1) {δt : ℝ} (hδt : 0 < δt) :
    ∃ bridge : MovingSurfaceArrow.StosszahlansatzBridge,
      bridge.kB = bath.k ∧
      bridge.T = bath.T ∧
      bridge.R_corr =
        coarseEntropyIncreaseBits (MovingSurfaceArrow.kacStep S)
          Landauer.ProbDist.uniform (spinDist Δ hΔ) / δt ∧
      0 < bridge.R_corr ∧
      bridge.ε_visc = bath.k * bath.T * Real.log 2 * bridge.R_corr := by
  have hCorr := (kac_step_creates_correlation_iff S Δ hΔ).mpr ⟨hSpos, hSlt, hΔ_ne⟩
  have h := stosszahlansatzBridge_theorem bath (MovingSurfaceArrow.kacStep S)
    Landauer.ProbDist.uniform (spinDist Δ hΔ) hCorr hδt (fun _ => 0) (fun _ => 0)
  exact ⟨derivedStosszahlansatzBridge bath (MovingSurfaceArrow.kacStep S)
    Landauer.ProbDist.uniform (spinDist Δ hΔ) hCorr hδt (fun _ => 0) (fun _ => 0),
    h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- **Discharged `stosszahlansatz_k41_heat_floor` (Zero `StosszahlansatzBridge` Hypothesis):**
Restates `MovingSurfaceArrow.stosszahlansatz_k41_heat_floor` with `bridge : StosszahlansatzBridge`
**discharged** for any correlation-creating reversible two-component marginal cut `(A × B, T)`,
product state `pA × pB`, tick duration `δt > 0`, and per-tick heat `Q_tick` obeying the derived
Landauer / `RecordRequiresErasure` / `RecordPrice` floor `k_B T ln 2 * I_bits(q) ≤ Q_tick`. -/
theorem stosszahlansatz_k41_heat_floor_discharged {Cell : Type*} {Re K γ ω τ δt Q_tick : ℝ}
    (hRe : 0 < Re) (hK : 0 < K) (hK2 : 2 ≤ Re ^ ((3 : ℝ) / 4))
    (hrate : γ = Re * K ^ (2 / 3 : ℝ)) (hbal : γ = K ^ 2)
    (bath : Landauer.ThermalBath)
    (T : (A × B) ≃ (A × B)) (pA : Landauer.ProbDist A) (pB : Landauer.ProbDist B)
    (hCorr : (pA.prod pB).mapEquiv T ≠ productProject ((pA.prod pB).mapEquiv T))
    (hδt : 0 < δt) (hτ : 0 < τ)
    (hQ : bath.kT * Real.log 2 * mutualInfoBits ((pA.prod pB).mapEquiv T) ≤ Q_tick)
    {d : ℕ}
    (hcut : Whole.RecordRestriction (Whole.resolvedVertex ⌊K⌋₊) (Whole.channelProduct (Fin d)))
    (hcorr : (d : ℝ) ≤ (mutualInfoBits ((pA.prod pB).mapEquiv T) / δt) * τ)
    (reg : Registration.Registrar Cell) (rec : Registration.Record Cell)
    (hkT_eq : reg.kT = bath.kT)
    (hP : (d : ℝ) ≤ (rec.card : ℝ))
    (Kfn : ℝ → ℝ) (γfn : ℝ → ℝ → ℝ)
    (hbal_ev : ∀ᶠ R in atTop, 0 < Kfn R ∧
      γfn R (Kfn R) = R * (Kfn R) ^ (2 / 3 : ℝ) ∧
      γfn R (Kfn R) = (Kfn R) ^ 2)
    (hexp : Tendsto (fun n : ℕ => Real.log (Whole.recordMatrixRank n) / Real.log n)
      atTop (𝓝 ω)) :
    K = Re ^ (3 / 4 : ℝ) ∧
    (Tendsto (fun R => Real.log (Whole.maximalRecordSide ⌊Kfn R⌋₊) / Real.log R) atTop (𝓝 1) ↔
      ω = 9 / 4) ∧
    ((1 : ℝ) / 64) * (bath.k * bath.T * Real.log 2) * Re ^ ((9 : ℝ) / 4) ≤
      reg.recordHeat rec ∧
    ((1 : ℝ) / 64) * (bath.k * bath.T * Real.log 2) * Re ^ ((9 : ℝ) / 4) ≤
      (Q_tick / δt) * τ := by
  let bridge := derivedStosszahlansatzBridge bath T pA pB hCorr hδt (fun _ => 0) (fun _ => 0)
  have hfloor := MovingSurfaceArrow.stosszahlansatz_k41_heat_floor
    hRe hK hK2 hrate hbal bridge hτ hcut hcorr reg rec hkT_eq hP Kfn γfn hbal_ev hexp
  have hrate_le : bridge.ε_visc ≤ Q_tick / δt :=
    (stosszahlansatzBridge_theorem bath T pA pB hCorr hδt (fun _ => 0) (fun _ => 0)).2.2.2.2.2
      Q_tick hQ
  have hQ_floor :
      ((1 : ℝ) / 64) * (bath.k * bath.T * Real.log 2) * Re ^ ((9 : ℝ) / 4) ≤
        (Q_tick / δt) * τ :=
    hfloor.2.2.2.trans (mul_le_mul_of_nonneg_right hrate_le hτ.le)
  exact ⟨hfloor.1, hfloor.2.1, hfloor.2.2.1, hQ_floor⟩

/-- **Single Minimal Remaining Hypothesis (Continuum Momentum-Flux Identification;
next target after H2):**
Having discharged `StosszahlansatzBridge` for finite reversible two-component marginal cuts
(`k_B T ln 2 * R_corr ≤ ε_cut` is now a theorem), the sole residual identification required to
bound continuum Navier–Stokes viscous dissipation `ν |∇u|²` is that macroscopic viscous stress
dissipation `ν * gradUSq` accounts for at least the microscopic cut's correlation-erasure heat
rate `ε_cut` (Chapman–Enskog identification: discarded momentum-flux correlation ↔ `ν |∇u|²`). -/
structure MomentumFluxViscousIdentification (ε_cut : ℝ) where
  /-- Kinematic viscosity `ν > 0`. -/
  ν : ℝ
  /-- Mean-square velocity gradient `|∇u|² ≥ 0`. -/
  gradUSq : ℝ
  /-- Positivity of viscosity (`ν > 0`). -/
  hν : 0 < ν
  /-- Nonnegativity of `|∇u|²`. -/
  hgrad : 0 ≤ gradUSq
  /-- Macroscopic viscous dissipation rate `ν |∇u|²` is at least the microscopic cut's
  derived correlation-erasure heat rate `ε_cut`. -/
  cutHeatRate_le_viscous : ε_cut ≤ ν * gradUSq

/-- **Continuum Viscous Floor with Discharged Bridge + Single Residual Identification:**
Combines `stosszahlansatz_k41_heat_floor_discharged` with the single minimal residual hypothesis
`MomentumFluxViscousIdentification (Q_tick / δt)` to floor continuum viscous dissipation
`(ν |∇u|²) * τ` at `(k_B T ln 2 / 64) · Re^(9/4)`. -/
theorem stosszahlansatz_k41_viscous_floor_of_identification
    {Cell : Type*} {Re K γ ω τ δt Q_tick : ℝ}
    (hRe : 0 < Re) (hK : 0 < K) (hK2 : 2 ≤ Re ^ ((3 : ℝ) / 4))
    (hrate : γ = Re * K ^ (2 / 3 : ℝ)) (hbal : γ = K ^ 2)
    (bath : Landauer.ThermalBath)
    (T : (A × B) ≃ (A × B)) (pA : Landauer.ProbDist A) (pB : Landauer.ProbDist B)
    (hCorr : (pA.prod pB).mapEquiv T ≠ productProject ((pA.prod pB).mapEquiv T))
    (hδt : 0 < δt) (hτ : 0 < τ)
    (hQ : bath.kT * Real.log 2 * mutualInfoBits ((pA.prod pB).mapEquiv T) ≤ Q_tick)
    (hVisc : MomentumFluxViscousIdentification (Q_tick / δt))
    {d : ℕ}
    (hcut : Whole.RecordRestriction (Whole.resolvedVertex ⌊K⌋₊) (Whole.channelProduct (Fin d)))
    (hcorr : (d : ℝ) ≤ (mutualInfoBits ((pA.prod pB).mapEquiv T) / δt) * τ)
    (reg : Registration.Registrar Cell) (rec : Registration.Record Cell)
    (hkT_eq : reg.kT = bath.kT)
    (hP : (d : ℝ) ≤ (rec.card : ℝ))
    (Kfn : ℝ → ℝ) (γfn : ℝ → ℝ → ℝ)
    (hbal_ev : ∀ᶠ R in atTop, 0 < Kfn R ∧
      γfn R (Kfn R) = R * (Kfn R) ^ (2 / 3 : ℝ) ∧
      γfn R (Kfn R) = (Kfn R) ^ 2)
    (hexp : Tendsto (fun n : ℕ => Real.log (Whole.recordMatrixRank n) / Real.log n)
      atTop (𝓝 ω)) :
    K = Re ^ (3 / 4 : ℝ) ∧
    (Tendsto (fun R => Real.log (Whole.maximalRecordSide ⌊Kfn R⌋₊) / Real.log R) atTop (𝓝 1) ↔
      ω = 9 / 4) ∧
    ((1 : ℝ) / 64) * (bath.k * bath.T * Real.log 2) * Re ^ ((9 : ℝ) / 4) ≤
      reg.recordHeat rec ∧
    ((1 : ℝ) / 64) * (bath.k * bath.T * Real.log 2) * Re ^ ((9 : ℝ) / 4) ≤
      (hVisc.ν * hVisc.gradUSq) * τ := by
  have h := stosszahlansatz_k41_heat_floor_discharged
    hRe hK hK2 hrate hbal bath T pA pB hCorr hδt hτ hQ hcut hcorr reg rec hkT_eq hP
    Kfn γfn hbal_ev hexp
  exact ⟨h.1, h.2.1, h.2.2.1,
    h.2.2.2.trans (mul_le_mul_of_nonneg_right hVisc.cutHeatRate_le_viscous hτ.le)⟩

end DischargeStosszahlansatzBridge

/-! ## Part 5: Countermodels — Zero Correlation & Full-Joint Cut Give Zero Arrow -/

section Countermodels

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Pushing forward a product distribution `pA × pB` along a product bijection `f × g` yields
the product distribution `(pA.mapEquiv f) × (pB.mapEquiv g)`. -/
theorem mapEquiv_prodCongr (f : A ≃ A) (g : B ≃ B)
    (pA : Landauer.ProbDist A) (pB : Landauer.ProbDist B) :
    (pA.prod pB).mapEquiv (Equiv.prodCongr f g) = (pA.mapEquiv f).prod (pB.mapEquiv g) := by
  ext ⟨a, b⟩
  rfl

/-- Iterating `stosszahlStep` for a product bijection `f × g` stays at `(pA.mapEquiv (f^t)) × (pB.mapEquiv (g^t))`. -/
theorem stosszahlIterate_prodCongr (f : Equiv.Perm A) (g : Equiv.Perm B)
    (pA : Landauer.ProbDist A) (pB : Landauer.ProbDist B) (t : ℕ) :
    stosszahlIterate (Equiv.prodCongr f g) (pA.prod pB) t =
      (pA.mapEquiv (f ^ t)).prod (pB.mapEquiv (g ^ t)) := by
  induction t with
  | zero =>
    ext ⟨a, b⟩
    simp [stosszahlIterate, Landauer.ProbDist.mapEquiv, Landauer.ProbDist.prod,
      Equiv.Perm.one_def]
  | succ t ih =>
    rw [stosszahlIterate_succ, ih]
    unfold stosszahlStep
    rw [mapEquiv_prodCongr, productProject_prod]
    ext ⟨a, b⟩
    simp only [Landauer.ProbDist.prod, Landauer.ProbDist.mapEquiv, pow_succ']
    rfl

/-- **Countermodel 1 (Product Update `T = f × g` → Zero Discard & Zero Heat):**
When the reversible update is a product map `T = f × g` (`Equiv.prodCongr f g`), it creates no
correlation between `A` and `B`:
1. `mutualInfoBits ((pA × pB).mapEquiv T) = 0` (zero discarded correlation);
2. `coarseEntropyIncreaseBits T pA pB = 0` (and constant coarse entropy across all ticks `t`);
3. Free-energy loss of `productProject` is `0` for every additive Hamiltonian `E_A + E_B`;
4. There exists a valid zero-heat `Landauer.ThermodynamicProcess` implementing the tick;
5. There exists a valid zero-heat `RecordPrice.FiniteRegistrarRun` erasing `0 = mutualInfoBits` bits. -/
theorem productMap_zero_discard_and_zero_heat {Cell : Type*} [DecidableEq Cell] [Fintype Cell]
    (bath : Landauer.ThermalBath) (f : A ≃ A) (g : B ≃ B)
    (pA : Landauer.ProbDist A) (pB : Landauer.ProbDist B)
    (E_A : A → ℝ) (E_B : B → ℝ) :
    let T := Equiv.prodCongr f g
    let q := (pA.prod pB).mapEquiv T
    q = productProject q ∧
    mutualInfoBits q = 0 ∧
    coarseEntropyIncreaseBits T pA pB = 0 ∧
    (∀ t : ℕ, entropyBits (stosszahlIterate T (pA.prod pB) t) = entropyBits (pA.prod pB)) ∧
    FeedbackBound.noneqFreeEnergy bath (fun x => E_A x.1 + E_B x.2) q -
      FeedbackBound.noneqFreeEnergy bath (fun x => E_A x.1 + E_B x.2) (productProject q) = 0 ∧
    (∃ proc : Landauer.ThermodynamicProcess (Ω := A × B) bath,
      proc.initial = pA.prod pB ∧ proc.final = productProject q ∧ proc.heat = 0) ∧
    (∃ R : RecordPrice.FiniteRegistrarRun Cell bath,
      R.erasedBits = mutualInfoBits q ∧ R.totalHeat = 0) := by
  dsimp only
  set T := Equiv.prodCongr f g
  set q := (pA.prod pB).mapEquiv T
  have hqProd : q = (pA.mapEquiv f).prod (pB.mapEquiv g) := mapEquiv_prodCongr f g pA pB
  have hqEq : q = productProject q := by
    rw [hqProd, productProject_prod]
  have hMI0 : mutualInfoBits q = 0 := (mutualInfoBits_eq_zero_iff q).mpr hqEq
  have hInc0 : coarseEntropyIncreaseBits T pA pB = 0 := by
    rw [coarseEntropyIncreaseBits_eq_mutualInfoBits, hMI0]
  have hAllT : ∀ t : ℕ,
      entropyBits (stosszahlIterate T (pA.prod pB) t) = entropyBits (pA.prod pB) := by
    intro t
    rw [stosszahlIterate_prodCongr, entropyBits_prod, entropyBits_mapEquiv, entropyBits_mapEquiv,
      entropyBits_prod]
  have hFE0 :
      FeedbackBound.noneqFreeEnergy bath (fun x => E_A x.1 + E_B x.2) q -
        FeedbackBound.noneqFreeEnergy bath (fun x => E_A x.1 + E_B x.2) (productProject q) = 0 := by
    rw [freeEnergy_loss_of_productCut, hMI0, mul_zero]
  have hZeroProc :
      ∃ proc : Landauer.ThermodynamicProcess (Ω := A × B) bath,
        proc.initial = pA.prod pB ∧ proc.final = productProject q ∧ proc.heat = 0 := by
    refine ⟨{
      initial := pA.prod pB
      final := productProject q
      heat := 0
      second_law := Landauer.second_law_of_heat_ge_entropy_drop _ _ (by
        rw [← hqEq]
        change bath.kT * (Landauer.shannonEntropy (pA.prod pB) -
          Landauer.shannonEntropy ((pA.prod pB).mapEquiv T)) ≤ 0
        rw [Landauer.shannonEntropy_mapEquiv, sub_self, mul_zero]) }, rfl, rfl, rfl⟩
  have hZeroReg :
      ∃ R : RecordPrice.FiniteRegistrarRun Cell bath,
        R.erasedBits = mutualInfoBits q ∧ R.totalHeat = 0 := by
    refine ⟨{
      ops := []
      start := ∅
      final := ∅
      valid := rfl
      writeDist := fun j => Fin.elim0 j
      writeBlank := fun j => Fin.elim0 j
      writeProc := fun j => Fin.elim0 j
      write_init := fun j => Fin.elim0 j
      write_final := fun j => Fin.elim0 j
      resetBlank := fun i => Fin.elim0 i
      resetProc := fun i => Fin.elim0 i
      reset_final := fun i => Fin.elim0 i }, ?_, ?_⟩
    · rw [hMI0]
      unfold RecordPrice.FiniteRegistrarRun.erasedBits RecordPrice.FiniteRegistrarRun.erasedEntropy
      have h0 :
          (∑ i : Fin (SteadyRegistrar.resets ([] : List (SteadyRegistrar.Op Cell))),
            (Landauer.shannonEntropy (Fin.elim0 i : Landauer.ThermodynamicProcess (Ω := Bool) bath).initial -
              Landauer.shannonEntropy (Fin.elim0 i : Landauer.ThermodynamicProcess (Ω := Bool) bath).final)) = 0 :=
        Finset.sum_eq_zero fun i _ => Fin.elim0 i
      change _ / Real.log 2 = 0
      rw [h0, zero_div]
    · unfold RecordPrice.FiniteRegistrarRun.totalHeat RecordPrice.FiniteRegistrarRun.writeHeat
        RecordPrice.FiniteRegistrarRun.resetHeat
      have hw :
          (∑ j : Fin (SteadyRegistrar.writes ([] : List (SteadyRegistrar.Op Cell))),
            (Fin.elim0 j : Landauer.ThermodynamicProcess (Ω := Bool × Bool) bath).heat) = 0 :=
        Finset.sum_eq_zero fun j _ => Fin.elim0 j
      have hr :
          (∑ i : Fin (SteadyRegistrar.resets ([] : List (SteadyRegistrar.Op Cell))),
            (Fin.elim0 i : Landauer.ThermodynamicProcess (Ω := Bool) bath).heat) = 0 :=
        Finset.sum_eq_zero fun i _ => Fin.elim0 i
      change _ + _ = 0
      rw [hw, hr, add_zero]
  exact ⟨hqEq, hMI0, hInc0, hAllT, hFE0, hZeroProc, hZeroReg⟩

/-- **Kac Ring Product-Map Countermodel (`S = ∅` and `S = Finset.univ`):**
With zero markers (`S = ∅`) or markers at every site (`S = Finset.univ`), `kacStep S` is a
product bijection `f × g`, producing zero discarded correlation, zero coarse entropy increase,
and zero required heat. -/
theorem kac_empty_and_full_markers_zero_discard_zero_heat {N : ℕ} [NeZero N]
    {Cell : Type*} [DecidableEq Cell] [Fintype Cell]
    (bath : Landauer.ThermalBath) (Δ : ℝ) (hΔ : |Δ| ≤ 1) :
    (coarseEntropyIncreaseBits (MovingSurfaceArrow.kacStep (N := N) ∅)
        Landauer.ProbDist.uniform (spinDist Δ hΔ) = 0 ∧
      ∃ proc : Landauer.ThermodynamicProcess (Ω := ZMod N × Bool) bath,
        proc.initial = Landauer.ProbDist.uniform.prod (spinDist Δ hΔ) ∧
        proc.final = productProject
          ((Landauer.ProbDist.uniform.prod (spinDist Δ hΔ)).mapEquiv
            (MovingSurfaceArrow.kacStep (N := N) ∅)) ∧
        proc.heat = 0) ∧
    (coarseEntropyIncreaseBits (MovingSurfaceArrow.kacStep (N := N) Finset.univ)
        Landauer.ProbDist.uniform (spinDist Δ hΔ) = 0 ∧
      ∃ proc : Landauer.ThermodynamicProcess (Ω := ZMod N × Bool) bath,
        proc.initial = Landauer.ProbDist.uniform.prod (spinDist Δ hΔ) ∧
        proc.final = productProject
          ((Landauer.ProbDist.uniform.prod (spinDist Δ hΔ)).mapEquiv
            (MovingSurfaceArrow.kacStep (N := N) Finset.univ)) ∧
        proc.heat = 0) := by
  let rot : ZMod N ≃ ZMod N := Equiv.addRight (1 : ZMod N)
  let flip : Bool ≃ Bool :=
    { toFun := Bool.not
      invFun := Bool.not
      left_inv := Bool.not_not
      right_inv := Bool.not_not }
  have hEmptyEq :
      MovingSurfaceArrow.kacStep (N := N) ∅ = Equiv.prodCongr rot (Equiv.refl Bool) := by
    ext ⟨i, b⟩ <;> simp [MovingSurfaceArrow.kacStep, rot]
  have hUnivEq :
      MovingSurfaceArrow.kacStep (N := N) Finset.univ = Equiv.prodCongr rot flip := by
    ext ⟨i, b⟩ <;> simp [MovingSurfaceArrow.kacStep, rot, flip]
  have hE := productMap_zero_discard_and_zero_heat (Cell := Cell) bath rot (Equiv.refl Bool)
    Landauer.ProbDist.uniform (spinDist Δ hΔ) (fun _ => 0) (fun _ => 0)
  have hU := productMap_zero_discard_and_zero_heat (Cell := Cell) bath rot flip
    Landauer.ProbDist.uniform (spinDist Δ hΔ) (fun _ => 0) (fun _ => 0)
  rw [← hEmptyEq] at hE
  rw [← hUnivEq] at hU
  exact ⟨⟨hE.2.2.1, hE.2.2.2.2.2.1⟩, ⟨hU.2.2.1, hU.2.2.2.2.2.1⟩⟩

/-- **Countermodel 2 (Full-Joint Cut Keeps All Correlations → Zero Entropy Production & Zero Heat):**
For **any** reversible bijection `T : (A × B) ≃ (A × B)` (even strongly correlation-creating!)
and **any** initial distribution `p : ProbDist (A × B)`, keeping the full joint distribution
(no discard) gives:
1. zero entropy change at every tick `t` (`H_bits(p.mapEquiv (T^(t+1))) - H_bits(p.mapEquiv (T^t)) = 0`);
2. constant fine entropy `H_bits(p.mapEquiv (T^t)) = H_bits(p)` for all `t`;
3. existence of a valid zero-heat `Landauer.ThermodynamicProcess` implementing every tick. -/
theorem fullJointCut_zero_entropy_production (bath : Landauer.ThermalBath)
    (T : (A × B) ≃ (A × B)) (p : Landauer.ProbDist (A × B)) :
    (∀ t : ℕ,
      entropyBits (p.mapEquiv (T ^ (t + 1))) - entropyBits (p.mapEquiv (T ^ t)) = 0) ∧
    (∀ t : ℕ, entropyBits (p.mapEquiv (T ^ t)) = entropyBits p) ∧
    (∀ t : ℕ, ∃ proc : Landauer.ThermodynamicProcess (Ω := A × B) bath,
      proc.initial = p.mapEquiv (T ^ t) ∧
      proc.final = p.mapEquiv (T ^ (t + 1)) ∧
      proc.heat = 0) := by
  refine ⟨fun t => by rw [entropyBits_mapEquiv, entropyBits_mapEquiv, sub_self],
    fun t => entropyBits_mapEquiv _ _, fun t => ?_⟩
  refine ⟨{
    initial := p.mapEquiv (T ^ t)
    final := p.mapEquiv (T ^ (t + 1))
    heat := 0
    second_law := Landauer.second_law_of_heat_ge_entropy_drop _ _ (by
      rw [Landauer.shannonEntropy_mapEquiv, Landauer.shannonEntropy_mapEquiv, sub_self,
        mul_zero]) }, rfl, rfl, rfl⟩

/-- **The Arrow Belongs to the Cut (Same Dynamics, Opposite Arrows):**
On the exact same reversible Kac ring (`kacStep S` with `0 < S.card < N`, `0 < |Δ₀| ≤ 1`) and
the exact same initial distribution `p₀ = uniform × spinDist Δ₀`:
- **Full-joint cut (no discard):** zero entropy production per tick, zero-heat reversible process
  exists, exact `2N`-period recurrence;
- **Marginal (product-form) cut:** strictly positive discarded correlation
  `0 < mutualInfoBits (p₀.mapEquiv (kacStep S))`, strictly positive coarse entropy rise, and
  strictly positive Landauer heat floor `0 < k_B T ln 2 * mutualInfoBits`. -/
theorem arrow_belongs_to_the_cut_kac_contrast {N : ℕ} [NeZero N]
    (bath : Landauer.ThermalBath) (S : Finset (ZMod N)) {Δ₀ : ℝ}
    (hSpos : 0 < S.card) (hSlt : S.card < N) (hΔ0_pos : 0 < |Δ₀|) (hΔ0_le : |Δ₀| ≤ 1) :
    let T := MovingSurfaceArrow.kacStep S
    let p₀ := Landauer.ProbDist.uniform.prod (spinDist Δ₀ hΔ0_le)
    -- Full-joint cut: zero arrow, zero heat, exact 2N recurrence
    (entropyBits (p₀.mapEquiv T) - entropyBits p₀ = 0 ∧
      (∃ proc : Landauer.ThermodynamicProcess (Ω := ZMod N × Bool) bath,
        proc.initial = p₀ ∧ proc.final = p₀.mapEquiv T ∧ proc.heat = 0) ∧
      p₀.mapEquiv (T ^ (2 * N)) = p₀) ∧
    -- Marginal cut on the SAME T and p₀: strict positive arrow & positive Landauer floor
    (0 < coarseEntropyIncreaseBits T Landauer.ProbDist.uniform (spinDist Δ₀ hΔ0_le) ∧
      0 < bath.kT * Real.log 2 * mutualInfoBits (p₀.mapEquiv T)) := by
  dsimp only
  set T := MovingSurfaceArrow.kacStep S
  set p₀ : Landauer.ProbDist (ZMod N × Bool) :=
    (Landauer.ProbDist.uniform (Ω := ZMod N)).prod (spinDist Δ₀ hΔ0_le)
  have hJoint := fullJointCut_zero_entropy_production (A := ZMod N) (B := Bool) bath T p₀
  have hJoint0 : entropyBits (p₀.mapEquiv T) - entropyBits p₀ = 0 := by
    rw [entropyBits_mapEquiv, sub_self]
  have hZeroProc :
      ∃ proc : Landauer.ThermodynamicProcess (Ω := ZMod N × Bool) bath,
        proc.initial = p₀ ∧ proc.final = p₀.mapEquiv T ∧ proc.heat = 0 := by
    obtain ⟨proc, hi, hf, hq⟩ := hJoint.2.2 0
    refine ⟨proc, ?_, ?_, hq⟩
    · rw [hi]; ext x; simp [Landauer.ProbDist.mapEquiv, Equiv.Perm.one_def]
    · simpa [pow_one] using hf
  have hRec : p₀.mapEquiv (T ^ (2 * N)) = p₀ := by
    ext x
    unfold Landauer.ProbDist.mapEquiv
    dsimp only
    have hinv : (T ^ (2 * N)).symm x = x := by
      apply (T ^ (2 * N)).injective
      rw [Equiv.apply_symm_apply, MovingSurfaceArrow.kacStep_recurrent_two_N S]
    rw [hinv]
  have hCorr := (kac_step_creates_correlation_iff S Δ₀ hΔ0_le).mpr
    ⟨hSpos, hSlt, abs_pos.mp hΔ0_pos⟩
  have hIncPos :
      0 < coarseEntropyIncreaseBits T Landauer.ProbDist.uniform (spinDist Δ₀ hΔ0_le) :=
    (coarseEntropyIncreaseBits_pos_iff T Landauer.ProbDist.uniform (spinDist Δ₀ hΔ0_le)).mpr hCorr
  have hMIPos : 0 < mutualInfoBits (p₀.mapEquiv T) :=
    (mutualInfoBits_pos_iff _).mpr hCorr
  have hHeatPos : 0 < bath.kT * Real.log 2 * mutualInfoBits (p₀.mapEquiv T) :=
    mul_pos (mul_pos bath.kT_pos (Real.log_pos one_lt_two)) hMIPos
  exact ⟨⟨hJoint0, hZeroProc, hRec⟩, ⟨hIncPos, hHeatPos⟩⟩

end Countermodels

end Unification.StosszahlFromErasure

-- Axiom audit for every theorem in Unification.StosszahlFromErasure
#print axioms Unification.StosszahlFromErasure.entropyBits_eq_landauer
#print axioms Unification.StosszahlFromErasure.entropyBits_eq_neg_sum_logb
#print axioms Unification.StosszahlFromErasure.entropyBits_nonneg
#print axioms Unification.StosszahlFromErasure.entropyBits_mapEquiv
#print axioms Unification.StosszahlFromErasure.entropyBits_prod
#print axioms Unification.StosszahlFromErasure.mutualInfoBits_eq_sub
#print axioms Unification.StosszahlFromErasure.mutualInfoBits_mul_log_two
#print axioms Unification.StosszahlFromErasure.mutualInfoBits_nonneg
#print axioms Unification.StosszahlFromErasure.productProject_prod
#print axioms Unification.StosszahlFromErasure.productProject_idempotent
#print axioms Unification.StosszahlFromErasure.mutualInfoBits_eq_zero_iff
#print axioms Unification.StosszahlFromErasure.mutualInfoBits_pos_iff
#print axioms Unification.StosszahlFromErasure.productProject_entropyBits_sub
#print axioms Unification.StosszahlFromErasure.stosszahlIterate_zero
#print axioms Unification.StosszahlFromErasure.stosszahlIterate_succ
#print axioms Unification.StosszahlFromErasure.coarseEntropyIncreaseBits_eq_mutualInfoBits
#print axioms Unification.StosszahlFromErasure.coarseEntropyIncreaseBits_nonneg
#print axioms Unification.StosszahlFromErasure.coarseEntropyIncreaseBits_pos_iff
#print axioms Unification.StosszahlFromErasure.stosszahlIterate_is_product
#print axioms Unification.StosszahlFromErasure.stosszahlIterate_step_entropyIncreaseBits
#print axioms Unification.StosszahlFromErasure.stosszahlIterate_total_entropyIncreaseBits
#print axioms Unification.StosszahlFromErasure.marginalCut_isCleanRecord
#print axioms Unification.StosszahlFromErasure.empiricalDist_ensembleEquiv
#print axioms Unification.StosszahlFromErasure.fstMarginal_empiricalDist
#print axioms Unification.StosszahlFromErasure.sndMarginal_empiricalDist
#print axioms Unification.StosszahlFromErasure.productProject_empiricalDist_determined_by_marginalCut
#print axioms Unification.StosszahlFromErasure.marginalCut_merges_correlated_ensembles
#print axioms Unification.StosszahlFromErasure.marginalCut_erased_goes_to_whole
#print axioms Unification.StosszahlFromErasure.kacMarkerFraction_nonneg
#print axioms Unification.StosszahlFromErasure.kacMarkerFraction_le_one
#print axioms Unification.StosszahlFromErasure.shannonEntropy_spinDist
#print axioms Unification.StosszahlFromErasure.abs_kacCoarseDelta_le_one
#print axioms Unification.StosszahlFromErasure.kac_fstMarginal_after_step
#print axioms Unification.StosszahlFromErasure.kac_sndMarginal_after_step
#print axioms Unification.StosszahlFromErasure.kac_stosszahlIterate_eq
#print axioms Unification.StosszahlFromErasure.kac_step_creates_correlation_iff
#print axioms Unification.StosszahlFromErasure.kac_perTick_coarseEntropy_eq_discarded_mutualInfo
#print axioms Unification.StosszahlFromErasure.kac_arrow_is_marginal_cut_discard
#print axioms Unification.StosszahlFromErasure.freeEnergy_loss_of_productCut
#print axioms Unification.StosszahlFromErasure.recover_correlation_heat_ge
#print axioms Unification.StosszahlFromErasure.excess_reset_heat_of_productCut
#print axioms Unification.StosszahlFromErasure.mutualInfoBits_mul_log_two_le_marginals
#print axioms Unification.StosszahlFromErasure.clean_marginal_overwrite_heat_ge
#print axioms Unification.StosszahlFromErasure.registrar_discarded_correlation_heat_ge
#print axioms Unification.StosszahlFromErasure.multiTick_stosszahl_heat_floor
#print axioms Unification.StosszahlFromErasure.kac_perTick_heat_floor
#print axioms Unification.StosszahlFromErasure.stosszahlansatzBridge_theorem
#print axioms Unification.StosszahlFromErasure.kac_stosszahlansatzBridge_theorem
#print axioms Unification.StosszahlFromErasure.stosszahlansatz_k41_heat_floor_discharged
#print axioms Unification.StosszahlFromErasure.stosszahlansatz_k41_viscous_floor_of_identification
#print axioms Unification.StosszahlFromErasure.mapEquiv_prodCongr
#print axioms Unification.StosszahlFromErasure.stosszahlIterate_prodCongr
#print axioms Unification.StosszahlFromErasure.productMap_zero_discard_and_zero_heat
#print axioms Unification.StosszahlFromErasure.kac_empty_and_full_markers_zero_discard_zero_heat
#print axioms Unification.StosszahlFromErasure.fullJointCut_zero_entropy_production
#print axioms Unification.StosszahlFromErasure.arrow_belongs_to_the_cut_kac_contrast
