import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Unification.OpenAI94.Ports

/-!
# Explicit Section 4 Proof Chain, Constants, and Lemma 4.1 Obstacle

This module formalizes Targets 2, 3, and 4 of the audit of Section 4 (`build/list.tex`) of
OpenAI's preprint *The matrix multiplication exponent is nine fourths* (24 Nov 2026):

1. **Target 2 — Named Companion Premises & Conditional Section 4 Proof Skeleton:**
   States every unproved companion result imported in Section 4 as an explicit named premise (`Prop`):
   - `Import_oaP_ProductTheorem` (`[oaP]` Theorem `prod:main`)
   - `Import_oaP_GraphEntropyBound` (`[oaP]` Corollary `cor:graph-entropy`, with positive rescaling
     closure of `M`, undirected support max degree `≤ d_max` for `α`, and conditional row-mass
     bound `μ.prob (u, v) ≤ (1 / q) * ∑ w, μ.prob (u, w)` plus pair-mass bound `1 / (r * q)`)
   - `Import_oaG_OracleDescentWithSubstitution` (`[oaG]` Proposition `prop:oracle-descent`)
   - `Import_oaP_ExactBatchLowerBound` (`[oaP]` Theorem `thm:batches`)
   together with the explicit local Section 4 bridges (`Section4_TwoListTagReduction`,
   `Section4_RoutingMinimaxBridge`).
   Proves:
   - Unconditionally: the core Markov + conditioning + Cauchy-Schwarz step of Lemma 4.1
     (`minimax_to_l1_lower_bound`) and trivalent size-vs-volume equivalence (`trivalent_size_volume_equiv`).
   - Conditionally on the named premises:
     - Lemma 4.1 (`lemma_4_1_tag_lower_bound`) in the no-ports branch.
     - The no-ports branch of Theorem 2.2 (`theorem_2_2_no_ports`) for every `0 < σ < 1/2`.
     - The with-ports branch of Theorem 2.2 (`theorem_2_2_with_ports`) via the exact `L`-step
       descent iteration (`geometric_recurrence_bound`, `geometric_recurrence_le`,
       `with_ports_descent_iter`), sharpening Section 4.3's exponent from
       `min(a/4, b*δ/4, 1/4)` to every `0 < σ < a` (eliminating `δ, ξ` from the upper cap
       by choosing `b` sufficiently large).
     - Theorem 2.2 (`theorem_2_2_from_section4_chain`) via the `ClassHasPorts` case split.

2. **Target 3 — Conditional Explicit Constants (abstract `(C, Mnet)`; `σ(F_2) = 1/3` NOT proved):**
   All declarations below quantify over an abstract `C : Set HadamardSpaceData` and
   `Mnet : Section4NetworkModel` (not instantiated to `F_2`):
   - `explicit_sigma_no_ports`: **CONDITIONAL** on `¬ ClassHasPorts C`,
     `Section4_TwoListTagReduction Mnet`, `Import_oaP_ProductTheorem C`,
     `Import_oaP_GraphEntropyBound`, and `Section4_RoutingMinimaxBridge C Mnet`; proves
     `Theorem_2_2_WithExponent Mnet (1 / 3)`.
   - `theorem_2_2_with_ports`: **CONDITIONAL** on `ClassHasPorts C`,
     `Section4_TwoListTagReduction Mnet`, `Import_oaG_OracleDescentWithSubstitution C Mnet a`,
     `Import_oaP_ExactBatchLowerBound C Mnet`, and `hVolGeExt`; proves
     `Theorem_2_2_WithExponent Mnet σ` for every `0 < σ < a`.
   - `explicit_sigma_from_oracle_exponent`: **CONDITIONAL** on all six named premises above
     plus `hVolGeExt`; proves `Theorem_2_2_WithExponent Mnet (min (a / 2) (1 / 3))`.

3. **Target 4 — Lemma 4.1 `Ω(r √(log q))` vs `Ω(r log q)` Barrier:**
   - `lemma_4_1_l2_to_l1_barrier`: formally proves that any argument using only the `L^1` price
     inequality `r E_μ[d] ≤ m E_α[d]`, the `L^2` normalization `E_α[d^2] ≤ 1`, and the `L^2`
     minimax floor `∀ ν ≤ 2μ, E_ν[d^2] ≥ c log q` cannot beat `r √(c log q)`.

All theorems depend solely on Lean's three standard foundations.
-/

namespace Unification.OpenAI94

open scoped BigOperators
open Filter

/-! ## Section 1: Abstract Network Volume Interface & Trivalent Size/Volume Equivalence -/

/-- Number of exterior bits of a single list-distinctness tensor `D_w`: `n_w = 2 * w * 2^w`. -/
def listBits (w : ℕ) : ℕ := 2 * w * 2 ^ w

theorem listBits_eq_tag_bits (h : ℕ) :
    listBits (h + 1) = 4 * 2 ^ h * (h + 1) := by
  unfold listBits
  rw [pow_succ]
  ring

/-- Trivalent size-vs-volume inequality (`obstruction.tex` lines 17–19):
In a trivalent network with `V` vertices, `W` internal wires, and `e` exterior bits,
handshaking gives `2 * W + e ≤ 3 * V`, hence `size ≤ volume ≤ 3 * size`
(in fact `2 * volume ≤ 5 * size`). -/
theorem trivalent_size_volume_equiv {V W e : ℕ} (hdeg : 2 * W + e ≤ 3 * V) :
    V + e ≤ V + W + e ∧ 2 * (V + W + e) ≤ 5 * (V + e) ∧ V + W + e ≤ 3 * (V + e) := by
  omega

/-- Abstract complexity interface over a field `k` recording minimum trivalent volumes
for the three tensor families appearing in Section 4 (`build/list.tex`):
- `volDistinct w t`: minimum trivalent volume of `D_w^{⊗t}`
- `volTag h t`: minimum trivalent volume of `Tag(h, h)^{⊗t}`
- `volUniversal l j`: minimum trivalent volume of `(U_l^*)^{⊗j}`
plus the size `tagTopSize h t` of a fixed trivalent topology realizing `Tag(h, h)^{⊗t}`. -/
structure Section4NetworkModel where
  volDistinct : ℕ → ℕ → ℕ
  volTag : ℕ → ℕ → ℕ
  volUniversal : ℕ → ℕ → ℕ
  /-- Minimum size of a fixed trivalent topology realizing all pinned-tag permutations of
  `Tag(h, h)^{⊗t}` (with `r = t * 2^h * h` payload bits and `q = 2^h` uniform destinations). -/
  tagTopSize : ℕ → ℕ → ℕ
  /-- Every network realizing `Tag(h, h)^{⊗t}` has underlying topology size at most its volume. -/
  tagTopSize_le_volTag : ∀ h t, tagTopSize h t ≤ volTag h t

/-- **Theorem 2.2 (`thm:many`, `obstruction.tex` lines 53–60)** stated for a `Section4NetworkModel`:
there exists `σ > 0` such that for all sufficiently large `w` and all `1 ≤ t ≤ 2^w`,
`vol_k(D_w^{⊗t}) > t * n_w * w^σ`. -/
def Theorem_2_2_Statement (M : Section4NetworkModel) : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ w : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → t ≤ 2 ^ w →
    (t : ℝ) * (listBits w : ℝ) * (w : ℝ) ^ σ < (M.volDistinct w t : ℝ)

/-- Parameterized version of Theorem 2.2 with an explicit exponent `σ > 0`. -/
def Theorem_2_2_WithExponent (M : Section4NetworkModel) (σ : ℝ) : Prop :=
  0 < σ ∧ ∀ᶠ w : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → t ≤ 2 ^ w →
    (t : ℝ) * (listBits w : ℝ) * (w : ℝ) ^ σ < (M.volDistinct w t : ℝ)

theorem theorem_2_2_of_withExponent {M : Section4NetworkModel} {σ : ℝ}
    (h : Theorem_2_2_WithExponent M σ) : Theorem_2_2_Statement M :=
  ⟨σ, h.1, h.2⟩

/-! ## Section 2: Section 4.1 Bridge (Two-List Reduction to Tagged Permutations) -/

/-- **Section 4.1 (`list.tex` lines 11–43)**:
Two uses of a realization of `D_{h+1}^{⊗t}` plus `O(t * 2^h * h)` copying/selection volume
realize `Tag(h, h)^{⊗t}`. -/
def Section4_TwoListTagReduction (M : Section4NetworkModel) : Prop :=
  ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ h t : ℕ, 1 ≤ h → 1 ≤ t →
    (M.volTag h t : ℝ) ≤ 2 * (M.volDistinct (h + 1) t : ℝ) + C₀ * (t : ℝ) * (2 ^ h : ℝ) * (h : ℝ)

/-! ## Section 3: Explicit Companion Imports for the No-Ports Branch (Section 4.2) -/

/-- A finite probability distribution `μ` on ordered pairs `ι × ι`. -/
structure FinitePairLaw (ι : Type*) [Fintype ι] where
  prob : ι × ι → ℝ
  prob_nonneg : ∀ p, 0 ≤ prob p
  prob_sum_one : ∑ p : ι × ι, prob p = 1

/-- Expectation of a pair function `f : ι × ι → ℝ` under a finite pair law `μ`. -/
noncomputable def FinitePairLaw.expect {ι : Type*} [Fintype ι]
    (μ : FinitePairLaw ι) (f : ι × ι → ℝ) : ℝ :=
  ∑ p : ι × ι, μ.prob p * f p

/-- **Core Analytic Lemma of Section 4.2 (`list.tex` lines 111–115)** — **PROVED IN LEAN**:
Suppose `D : ι × ι → ℝ≥0` is a squared-distance table satisfying:
1. `E_α[D] ≤ 1` (edge energy normalization), and
2. `∀ ν ≤ 2μ, E_ν[D] ≥ B` (the bilinear minimax lower bound, with `B > 0`).
Then:
- **Conditioning/Markov step**: `E_μ[√D] ≥ (1 / 2) * √B`.
- **Cauchy-Schwarz step**: `E_α[√D] ≤ 1`. -/
theorem minimax_to_l1_lower_bound {ι : Type*} [Fintype ι]
    (μ α : FinitePairLaw ι) (D : ι × ι → ℝ)
    (hD_nonneg : ∀ p, 0 ≤ D p)
    {B : ℝ} (_hB_pos : 0 < B)
    (hEdge : α.expect D ≤ 1)
    (hMinimax : ∀ ν : FinitePairLaw ι, (∀ p, ν.prob p ≤ 2 * μ.prob p) → B ≤ ν.expect D) :
    (1 / 2 : ℝ) * Real.sqrt B ≤ μ.expect (fun p => Real.sqrt (D p)) ∧
    α.expect (fun p => Real.sqrt (D p)) ≤ 1 := by
  classical
  constructor
  · -- Part 1: Conditioning on S = {p | D p < B} shows μ(S) < 1/2, hence μ(D ≥ B) > 1/2.
    let S : Finset (ι × ι) := Finset.univ.filter (fun p => D p < B)
    let pS : ℝ := ∑ p ∈ S, μ.prob p
    have hpS_lt : pS < 1 / 2 := by
      by_contra hge
      push Not at hge
      have hpS_pos : 0 < pS := by linarith
      -- Construct the conditional probability law ν on S: ν(p) = μ(p) / pS on S, 0 outside.
      let ν : FinitePairLaw ι :=
        { prob := fun p => if p ∈ S then μ.prob p / pS else 0
          prob_nonneg := fun p => by
            split_ifs
            · exact div_nonneg (μ.prob_nonneg p) hpS_pos.le
            · exact le_refl 0
          prob_sum_one := by
            rw [Finset.sum_ite_mem, Finset.univ_inter]
            simp_rw [div_eq_mul_inv]
            rw [← Finset.sum_mul]
            change pS * pS⁻¹ = 1
            exact mul_inv_cancel₀ hpS_pos.ne' }
      have hdom : ∀ p, ν.prob p ≤ 2 * μ.prob p := by
        intro p
        dsimp only [ν]
        split_ifs
        · rw [div_le_iff₀ hpS_pos]
          have hm := μ.prob_nonneg p
          nlinarith
        · linarith [μ.prob_nonneg p]
      have hgeB : B ≤ ν.expect D := hMinimax ν hdom
      -- Yet every p ∈ S has D p < B, and ∑_{p ∈ S} ν(p) = 1 > 0, so E_ν[D] < B!
      have hltB : ν.expect D < B := by
        unfold FinitePairLaw.expect
        have hsum_eq :
            ∑ p : ι × ι, ν.prob p * D p = ∑ p ∈ S, (μ.prob p / pS) * D p := by
          simp only [ν, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
        have hB_eq : B = ∑ p ∈ S, (μ.prob p / pS) * B := by
          rw [← Finset.sum_mul]
          have h1 : ∑ p ∈ S, μ.prob p / pS = 1 := by
            simp_rw [div_eq_mul_inv]
            rw [← Finset.sum_mul]
            exact mul_inv_cancel₀ hpS_pos.ne'
          rw [h1, one_mul]
        rw [hsum_eq, hB_eq]
        -- Since pS > 0, there exists p₀ ∈ S with μ.prob p₀ > 0.
        have hex : ∃ p₀ ∈ S, 0 < μ.prob p₀ := by
          by_contra hall
          push Not at hall
          have hzero : pS = 0 := by
            apply le_antisymm
            · calc pS = ∑ p ∈ S, μ.prob p := rfl
                _ ≤ ∑ _p ∈ S, (0 : ℝ) := Finset.sum_le_sum (fun p hp => hall p hp)
                _ = 0 := by simp
            · exact Finset.sum_nonneg (fun p _ => μ.prob_nonneg p)
          linarith
        rcases hex with ⟨p₀, hp₀S, hp₀pos⟩
        apply Finset.sum_lt_sum
        · intro p hp
          have hDp : D p < B := (Finset.mem_filter.mp hp).2
          exact mul_le_mul_of_nonneg_left hDp.le (div_nonneg (μ.prob_nonneg p) hpS_pos.le)
        · refine ⟨p₀, hp₀S, ?_⟩
          have hDp₀ : D p₀ < B := (Finset.mem_filter.mp hp₀S).2
          exact mul_lt_mul_of_pos_left hDp₀ (div_pos hp₀pos hpS_pos)
      linarith
    -- Therefore μ(Sᶜ) = 1 - pS > 1/2, and on Sᶜ we have √(D p) ≥ √B.
    have hcomp_sum : ∑ p ∈ Sᶜ, μ.prob p = 1 - pS := by
      have htot := Finset.sum_add_sum_compl S μ.prob
      rw [μ.prob_sum_one] at htot
      change pS + ∑ p ∈ Sᶜ, μ.prob p = 1 at htot
      linarith
    have hcomp_ge : (1 / 2 : ℝ) ≤ ∑ p ∈ Sᶜ, μ.prob p := by linarith
    unfold FinitePairLaw.expect
    calc (1 / 2 : ℝ) * Real.sqrt B
        ≤ (∑ p ∈ Sᶜ, μ.prob p) * Real.sqrt B :=
          mul_le_mul_of_nonneg_right hcomp_ge (Real.sqrt_nonneg B)
      _ = ∑ p ∈ Sᶜ, μ.prob p * Real.sqrt B := Finset.sum_mul ..
      _ ≤ ∑ p ∈ Sᶜ, μ.prob p * Real.sqrt (D p) := by
          apply Finset.sum_le_sum; intro p hp
          have hnot : ¬ (D p < B) := by
            intro hc
            exact (Finset.mem_compl.mp hp) (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hc⟩)
          push Not at hnot
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnot) (μ.prob_nonneg p)
      _ ≤ ∑ p : ι × ι, μ.prob p * Real.sqrt (D p) :=
          Finset.sum_le_univ_sum_of_nonneg (fun p =>
            mul_nonneg (μ.prob_nonneg p) (Real.sqrt_nonneg _))
  · -- Part 2: Cauchy-Schwarz (via √D ≤ (D + 1) / 2): E_α[√D] ≤ (E_α[D] + 1) / 2 ≤ 1!
    have hpt : ∀ p, Real.sqrt (D p) ≤ (D p + 1) / 2 := by
      intro p
      have h0 : 0 ≤ Real.sqrt (D p) := Real.sqrt_nonneg _
      have hsq : Real.sqrt (D p) ^ 2 = D p := Real.sq_sqrt (hD_nonneg p)
      nlinarith [sq_nonneg (Real.sqrt (D p) - 1)]
    unfold FinitePairLaw.expect at hEdge ⊢
    calc ∑ p : ι × ι, α.prob p * Real.sqrt (D p)
        ≤ ∑ p : ι × ι, α.prob p * ((D p + 1) / 2) :=
          Finset.sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left (hpt p) (α.prob_nonneg p))
      _ = (∑ p : ι × ι, α.prob p * D p + ∑ p : ι × ι, α.prob p) / 2 := by
          have hexp : ∀ p : ι × ι,
              α.prob p * ((D p + 1) / 2) = (α.prob p * D p) * (1 / 2) + α.prob p * (1 / 2) := by
            intro p; ring
          simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul]
          ring
      _ ≤ (1 + 1) / 2 := by rw [α.prob_sum_one]; linarith
      _ = 1 := by norm_num

/-- **Companion Import 1 — `[oaP]` Theorem `prod:main` (`product.tex` lines 18–24)**:
If a nonempty class `C` of Hadamard spaces (closed under isometry, positive rescaling, closed
convex subspaces, and pointed ultralimits) has NO ports, then it contains a nonempty subclass
`M ⊆ C` with the same closure properties and NO ports that is ALSO closed under finite `ℓ₂`
products (making its normalized squared-distance tables `K` convex and compact). -/
def Import_oaP_ProductTheorem (C : Set HadamardSpaceData) : Prop :=
  ¬ ClassHasPorts C →
    ∃ M : Set HadamardSpaceData, M ⊆ C ∧ M.Nonempty ∧ ¬ ClassHasPorts M ∧
      -- Closure under positive rescaling (`oaP/build/product.tex` lines 18–24):
      (∀ X ∈ M, ∀ s : ℝ, 0 < s →
        ∃ X' ∈ M, ∃ e : X.Carrier → X'.Carrier, ∀ a b, X'.dist (e a) (e b) = s * X.dist a b) ∧
      -- Closure under convex combinations of squared-distance tables (from finite ℓ₂ products
      -- and positive rescaling, `oaP/build/product.tex` lines 3–6 and `list.tex` lines 88–92):
      ∀ {ι : Type} [Fintype ι] (D₁ D₂ : ι × ι → ℝ) (lam : ℝ),
        0 ≤ lam → lam ≤ 1 →
        (∃ X₁ ∈ M, ∃ x₁ : ι → X₁.Carrier, ∀ p, D₁ p = X₁.dist (x₁ p.1) (x₁ p.2) ^ 2) →
        (∃ X₂ ∈ M, ∃ x₂ : ι → X₂.Carrier, ∀ p, D₂ p = X₂.dist (x₂ p.1) (x₂ p.2) ^ 2) →
        ∃ X ∈ M, ∃ x : ι → X.Carrier,
          ∀ p, lam * D₁ p + (1 - lam) * D₂ p = X.dist (x p.1) (x p.2) ^ 2

/-- **Companion Named Premise 2 — `[oaP]` Corollary `cor:graph-entropy` (`entropy.tex` lines 436–448)**:
In any Hadamard class `M` without ports that is closed under positive rescaling, if pair laws
`ν, α` on a finite set (with undirected support of `α` having max degree `≤ d_max`, `d_max ≥ 2`)
satisfy `E_ν[d^2] ≤ β E_α[d^2]` for all placements in `M`, then the conditional entropy satisfies
`H_ν(Y | X) ≤ C_ent * (1 + β) * log_2(d_max)`.
Here we state it directly in the uniform-destination form used in `list.tex` lines 98–107:
given `1 ≤ r`, `2 ≤ q`, `2 ≤ d_max`, an edge law `α` whose undirected support has max degree
`≤ d_max`, and a demand pair law `μ` obeying both the pair-mass bound `μ.prob p ≤ 1 / (r * q)`
and the conditional row-mass bound `μ.prob (u, v) ≤ (1 / q) * ∑ w, μ.prob (u, w)` (so
`H_ν(Y | X) ≥ log_2(q / 2)` for every `ν ≤ 2μ` by Gibbs' inequality), for every `ν ≤ 2μ` there
exists a placement in `M` with `E_α[d^2] ≤ 1` and
`E_ν[d^2] ≥ (log (q / 2)) / (C_ent * log d_max) - 1`. -/
def Import_oaP_GraphEntropyBound : Prop :=
  ∃ C_ent : ℝ, 0 < C_ent ∧
    ∀ (M : Set HadamardSpaceData), ¬ ClassHasPorts M →
      (∀ X ∈ M, ∀ s : ℝ, 0 < s →
        ∃ X' ∈ M, ∃ e : X.Carrier → X'.Carrier, ∀ a b, X'.dist (e a) (e b) = s * X.dist a b) →
      ∀ (r q d_max : ℕ), 1 ≤ r → 2 ≤ d_max → 2 ≤ q →
        ∀ (ι : Type) [Fintype ι] (μ α : FinitePairLaw ι),
        (∀ u : ι, ∃ S : Finset ι, S.card ≤ d_max ∧
          ∀ v : ι, α.prob (u, v) ≠ 0 ∨ α.prob (v, u) ≠ 0 → v ∈ S) →
        (∀ p : ι × ι, μ.prob p ≤ 1 / ((r : ℝ) * (q : ℝ))) →
        (∀ u v : ι, μ.prob (u, v) ≤ (1 / (q : ℝ)) * ∑ w : ι, μ.prob (u, w)) →
        (∀ ν : FinitePairLaw ι, (∀ p, ν.prob p ≤ 2 * μ.prob p) →
          ∃ X ∈ M, ∃ x : ι → X.Carrier,
            α.expect (fun p => X.dist (x p.1) (x p.2) ^ 2) ≤ 1 ∧
            Real.log ((q : ℝ) / 2) / (C_ent * Real.log (d_max : ℝ)) - 1 ≤
              ν.expect (fun p => X.dist (x p.1) (x p.2) ^ 2))

/-- **Section 4.2 Named Premise Bridge (`list.tex` lines 66–80 & 109–116)**:
Combines the graph augmentation (`d_max = 5`, `m ≤ C_top * S_top`), the uniform-destination
pair-mass bound `μ.prob p ≤ 1 / (r * q)` and conditional row-mass bound `μ(u, v) ≤ (1 / q) μ_X(u)`
(with `r = t * 2^h * h`, `q = 2^h`), spectral price monotonicity (`r * E_μ[d] ≤ m * E_α[d]`), and
bilinear minimax on the convex compact set `K` of `M`-realizable squared-distance tables and
`{ν ≤ 2μ}`. -/
def Section4_RoutingMinimaxBridge (C : Set HadamardSpaceData)
    (Mnet : Section4NetworkModel) : Prop :=
  ∃ C_top : ℝ, 0 < C_top ∧
    ∀ (M : Set HadamardSpaceData), M ⊆ C → M.Nonempty →
      -- Closure under convex combinations (supplied by `Import_oaP_ProductTheorem`):
      (∀ {ι : Type} [Fintype ι] (D₁ D₂ : ι × ι → ℝ) (lam : ℝ),
        0 ≤ lam → lam ≤ 1 →
        (∃ X₁ ∈ M, ∃ x₁ : ι → X₁.Carrier, ∀ p, D₁ p = X₁.dist (x₁ p.1) (x₁ p.2) ^ 2) →
        (∃ X₂ ∈ M, ∃ x₂ : ι → X₂.Carrier, ∀ p, D₂ p = X₂.dist (x₂ p.1) (x₂ p.2) ^ 2) →
        ∃ X ∈ M, ∃ x : ι → X.Carrier,
          ∀ p, lam * D₁ p + (1 - lam) * D₂ p = X.dist (x p.1) (x p.2) ^ 2) →
      ∀ (h t : ℕ), 1 ≤ h → 1 ≤ t →
        ∃ (ι : Type) (_ : Fintype ι) (μ α : FinitePairLaw ι),
          -- 0a. Augmented graph max degree ≤ 5 (`list.tex` lines 66–72).
          (∀ u : ι, ∃ S : Finset ι, S.card ≤ 5 ∧
            ∀ v : ι, α.prob (u, v) ≠ 0 ∨ α.prob (v, u) ≠ 0 → v ∈ S) ∧
          -- 0b. Uniform-destination demand pair mass bound: μ(p) ≤ 1 / (r * q)
          --     and conditional row-mass bound μ(u, v) ≤ (1 / q) * ∑_w μ(u, w)
          --     with r = t * 2^h * h and q = 2^h (`list.tex` lines 98–103).
          (∀ p : ι × ι, μ.prob p ≤ 1 / (((t * 2 ^ h * h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ))) ∧
          (∀ u v : ι, μ.prob (u, v) ≤ (1 / ((2 ^ h : ℕ) : ℝ)) * ∑ w : ι, μ.prob (u, w)) ∧
          -- 1. Spectral price monotonicity: r * E_μ[d] ≤ m * E_α[d] with r = t * 2^h * h and
          --    m ≤ C_top * tagTopSize h t (for any M-realizable D = d^2).
          (∀ (D : ι × ι → ℝ),
            (∀ p, 0 ≤ D p) →
            (∃ X ∈ M, ∃ x : ι → X.Carrier, ∀ p, D p = X.dist (x p.1) (x p.2) ^ 2) →
            ((t : ℝ) * (2 ^ h : ℝ) * (h : ℝ)) * μ.expect (fun p => Real.sqrt (D p)) ≤
              (C_top * (Mnet.tagTopSize h t : ℝ)) * α.expect (fun p => Real.sqrt (D p))) ∧
          -- 2. Bilinear minimax on compact convex K and {ν ≤ 2μ}:
          (∀ B : ℝ,
            (∀ ν : FinitePairLaw ι, (∀ p, ν.prob p ≤ 2 * μ.prob p) →
              ∃ X ∈ M, ∃ x : ι → X.Carrier,
                α.expect (fun p => X.dist (x p.1) (x p.2) ^ 2) ≤ 1 ∧
                B ≤ ν.expect (fun p => X.dist (x p.1) (x p.2) ^ 2)) →
            ∃ X ∈ M, ∃ x : ι → X.Carrier,
              α.expect (fun p => X.dist (x p.1) (x p.2) ^ 2) ≤ 1 ∧
              ∀ ν : FinitePairLaw ι, (∀ p, ν.prob p ≤ 2 * μ.prob p) →
                B ≤ ν.expect (fun p => X.dist (x p.1) (x p.2) ^ 2))

/-- **CONDITIONAL (on `¬ ClassHasPorts C`, `Import_oaP_ProductTheorem C`,
`Import_oaP_GraphEntropyBound`, `Section4_RoutingMinimaxBridge C Mnet`):
Lemma 4.1 applied to `Tag(h, h)^{⊗t}` in the No-Ports Branch (`list.tex` lines 119–124)**:
Derives an explicit constant `c > 0` and threshold `h₀` such that for all `h ≥ h₀` and all `t ≥ 1`:
`c * t * 2^h * h * √h ≤ tagTopSize h t`. -/
theorem lemma_4_1_tag_lower_bound
    (C : Set HadamardSpaceData) (Mnet : Section4NetworkModel)
    (hNoPorts : ¬ ClassHasPorts C)
    (hProd : Import_oaP_ProductTheorem C)
    (hEnt : Import_oaP_GraphEntropyBound)
    (hBridge : Section4_RoutingMinimaxBridge C Mnet) :
    ∃ c : ℝ, 0 < c ∧ ∃ h₀ : ℕ, ∀ h t : ℕ, h₀ ≤ h → 1 ≤ t →
      c * (t : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * Real.sqrt (h : ℝ) ≤ (Mnet.tagTopSize h t : ℝ) := by
  rcases hProd hNoPorts with ⟨M, hMsub, hMne, hMno, hMscale, hMconv⟩
  rcases hEnt with ⟨C_ent, hCent_pos, hEntApp⟩
  rcases hBridge with ⟨C_top, hCtop_pos, hBridgeApp⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  let K : ℝ := C_ent * Real.log 5
  have hK_pos : 0 < K := mul_pos hCent_pos hlog5_pos
  -- Choose threshold h₀ so that (h - 1) * log 2 / K - 1 ≥ (log 2 / (2 * K)) * h for all h ≥ h₀.
  obtain ⟨h₀, hh₀⟩ := exists_nat_gt (2 * (1 + K / Real.log 2) + 2)
  let c_ent : ℝ := Real.log 2 / (2 * K)
  have hc_ent_pos : 0 < c_ent := by positivity
  refine ⟨Real.sqrt c_ent / (2 * C_top), by positivity, max h₀ 2, fun h t hh ht => ?_⟩
  have hh1 : 1 ≤ h := by omega
  have hh2 : 2 ≤ h := le_trans (le_max_right _ _) hh
  have hh0 : h₀ ≤ h := le_trans (le_max_left _ _) hh
  rcases hBridgeApp M hMsub hMne hMconv h t hh1 ht with
    ⟨ι, _, μ, α, hDeg5, hMass, hCondMass, hPrice, hMinimax⟩
  let q : ℕ := 2 ^ h
  have hq2 : 2 ≤ q := by
    have : 2 ^ 1 ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hh1
    simpa [q] using this
  have hr1 : 1 ≤ t * 2 ^ h * h := by
    have h2pos : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by decide)
    exact Nat.mul_pos (Nat.mul_pos ht h2pos) hh1
  -- Show B = c_ent * h > 0 is bounded above by log(q/2) / K - 1.
  let B : ℝ := c_ent * (h : ℝ)
  have hB_pos : 0 < B := mul_pos hc_ent_pos (by exact_mod_cast (by omega : 0 < h))
  have hq_div : ((q : ℝ) / 2) = (2 : ℝ) ^ (h - 1) := by
    dsimp only [q]
    have hpow : (2 : ℝ) ^ h = (2 : ℝ) ^ (h - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hh1]
    push_cast
    rw [hpow, mul_div_cancel_right₀ _ (by norm_num)]
  have hlog_q : Real.log ((q : ℝ) / 2) = ((h : ℝ) - 1) * Real.log 2 := by
    rw [hq_div, Real.log_pow]
    have hcast : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
      rw [Nat.cast_sub hh1, Nat.cast_one]
    rw [hcast]
  have hB_le : B ≤ Real.log ((q : ℝ) / 2) / K - 1 := by
    rw [hlog_q]
    have hhR : 2 * (1 + K / Real.log 2) + 2 < (h : ℝ) := lt_of_lt_of_le hh₀ (by exact_mod_cast hh0)
    have h1 : (h : ℝ) * Real.log 2 / (2 * K) + 1 ≤ ((h : ℝ) - 1) * Real.log 2 / K := by
      rw [← sub_nonneg]
      have hsimp :
          ((h : ℝ) - 1) * Real.log 2 / K - ((h : ℝ) * Real.log 2 / (2 * K) + 1) =
          (((h : ℝ) - 2) * Real.log 2 - 2 * K) / (2 * K) := by
        field_simp [hK_pos.ne']; ring
      rw [hsimp]
      apply div_nonneg _ (by positivity)
      have hstep : 2 * (K / Real.log 2) < (h : ℝ) - 2 := by linarith
      have hmul := mul_lt_mul_of_pos_right hstep hlog2_pos
      have hcancel : 2 * (K / Real.log 2) * Real.log 2 = 2 * K := by
        field_simp [hlog2_pos.ne']
      linarith
    have hBeq : B = (h : ℝ) * Real.log 2 / (2 * K) := by
      dsimp only [B, c_ent]; ring
    linarith
  -- Apply GraphEntropyBound for every ν ≤ 2μ, then invoke bilinear minimax.
  have hall_nu : ∀ ν : FinitePairLaw ι, (∀ p, ν.prob p ≤ 2 * μ.prob p) →
      ∃ X ∈ M, ∃ x : ι → X.Carrier,
        α.expect (fun p => X.dist (x p.1) (x p.2) ^ 2) ≤ 1 ∧
        B ≤ ν.expect (fun p => X.dist (x p.1) (x p.2) ^ 2) := by
    intro ν hdom
    rcases hEntApp M hMno hMscale (t * 2 ^ h * h) q 5 hr1 (by decide) hq2 ι μ α
      hDeg5 hMass hCondMass ν hdom with ⟨X, hXM, x, hE, hLB⟩
    refine ⟨X, hXM, x, hE, hB_le.trans ?_⟩
    simpa [K] using hLB
  rcases hMinimax B hall_nu with ⟨X, hXM, x, hE, hMin⟩
  let D : ι × ι → ℝ := fun p => X.dist (x p.1) (x p.2) ^ 2
  have hD_nonneg : ∀ p, 0 ≤ D p := fun p => sq_nonneg _
  have ⟨hL1_mu, hL1_alpha⟩ := minimax_to_l1_lower_bound μ α D hD_nonneg hB_pos hE hMin
  have hP := hPrice D hD_nonneg ⟨X, hXM, x, fun _ => rfl⟩
  have hsqrtB : Real.sqrt B = Real.sqrt c_ent * Real.sqrt (h : ℝ) :=
    Real.sqrt_mul hc_ent_pos.le (h : ℝ)
  have htop_nonneg : 0 ≤ (Mnet.tagTopSize h t : ℝ) := by positivity
  have hr_nonneg : 0 ≤ (t : ℝ) * (2 ^ h : ℝ) * (h : ℝ) := by positivity
  have hbound :
      ((t : ℝ) * (2 ^ h : ℝ) * (h : ℝ)) * ((1 / 2 : ℝ) * Real.sqrt B) ≤
      C_top * (Mnet.tagTopSize h t : ℝ) := by
    calc ((t : ℝ) * (2 ^ h : ℝ) * (h : ℝ)) * ((1 / 2 : ℝ) * Real.sqrt B)
        ≤ ((t : ℝ) * (2 ^ h : ℝ) * (h : ℝ)) * μ.expect (fun p => Real.sqrt (D p)) :=
          mul_le_mul_of_nonneg_left hL1_mu hr_nonneg
      _ ≤ (C_top * (Mnet.tagTopSize h t : ℝ)) * α.expect (fun p => Real.sqrt (D p)) := hP
      _ ≤ (C_top * (Mnet.tagTopSize h t : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hL1_alpha (mul_nonneg hCtop_pos.le htop_nonneg)
      _ = C_top * (Mnet.tagTopSize h t : ℝ) := mul_one _
  rw [hsqrtB] at hbound
  have hdiv := div_le_div_of_nonneg_right hbound hCtop_pos.le
  rw [mul_div_cancel_left₀ _ hCtop_pos.ne'] at hdiv
  calc Real.sqrt c_ent / (2 * C_top) * (t : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * Real.sqrt (h : ℝ)
      = ((t : ℝ) * (2 ^ h : ℝ) * (h : ℝ)) * ((1 / 2 : ℝ) * (Real.sqrt c_ent * Real.sqrt (h : ℝ))) /
          C_top := by ring
    _ ≤ (Mnet.tagTopSize h t : ℝ) := hdiv

/-- **CONDITIONAL (on `¬ ClassHasPorts C`, `Section4_TwoListTagReduction Mnet`,
`Import_oaP_ProductTheorem C`, `Import_oaP_GraphEntropyBound`,
`Section4_RoutingMinimaxBridge C Mnet`): No-Ports Branch of Theorem 2.2 (`list.tex` lines 124–126)**:
For every fixed `0 < σ < 1/2`, proves `Theorem_2_2_WithExponent Mnet σ` (for an abstract
`Section4NetworkModel` and `C`, uniformly for all `t ≥ 1`). -/
theorem theorem_2_2_no_ports
    (C : Set HadamardSpaceData) (Mnet : Section4NetworkModel)
    (hNoPorts : ¬ ClassHasPorts C)
    (hTwoList : Section4_TwoListTagReduction Mnet)
    (hProd : Import_oaP_ProductTheorem C)
    (hEnt : Import_oaP_GraphEntropyBound)
    (hBridge : Section4_RoutingMinimaxBridge C Mnet)
    {σ : ℝ} (hσ_pos : 0 < σ) (hσ_lt : σ < 1 / 2) :
    Theorem_2_2_WithExponent Mnet σ := by
  refine ⟨hσ_pos, ?_⟩
  rcases hTwoList with ⟨C₀, hC₀_nonneg, hRed⟩
  rcases lemma_4_1_tag_lower_bound C Mnet hNoPorts hProd hEnt hBridge with
    ⟨c, hc_pos, h₀, hTagLB⟩
  -- For large w = h + 1: c * h * √h > C₀ * h + 8 * (h + 1) * (h + 1)^σ, since σ < 1/2.
  -- Since (h + 1)^σ / √h → 0 and (h + 1) / h ≤ 2:
  have hexp : 0 < (1 / 2 : ℝ) - σ := by linarith
  have hgrow : Tendsto (fun w : ℕ => (w : ℝ) ^ ((1 / 2 : ℝ) - σ)) atTop atTop :=
    (tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop
  have hsqrt_grow : Tendsto (fun w : ℕ => Real.sqrt (w : ℝ)) atTop atTop := by
    have : (fun w : ℕ => Real.sqrt (w : ℝ)) = (fun w : ℕ => (w : ℝ) ^ (1 / 2 : ℝ)) := by
      ext w; exact Real.sqrt_eq_rpow (w : ℝ)
    rw [this]
    exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  -- Need for large w = h + 1:
  --   1) h ≥ h₀ and h ≥ 2
  --   2) C₀ ≤ (c / 2) * √h
  --   3) 16 * (h + 1)^σ ≤ (c / 2) * √h  (since 8 * (h+1)/h ≤ 16)
  have hcond1 : ∀ᶠ w : ℕ in atTop, max h₀ 2 + 1 ≤ w := eventually_ge_atTop _
  have hcond2 : ∀ᶠ w : ℕ in atTop, C₀ / (c / 2) ≤ Real.sqrt ((w - 1 : ℕ) : ℝ) := by
    have hshift : Tendsto (fun w : ℕ => w - 1) atTop atTop :=
      tendsto_atTop_atTop.mpr (fun b => ⟨b + 1, fun a ha => by omega⟩)
    exact (hsqrt_grow.comp hshift).eventually_ge_atTop _
  have hcond3 : ∀ᶠ w : ℕ in atTop,
      (32 / c) * (2 : ℝ) ^ σ ≤ ((w - 1 : ℕ) : ℝ) ^ ((1 / 2 : ℝ) - σ) := by
    have hshift : Tendsto (fun w : ℕ => w - 1) atTop atTop :=
      tendsto_atTop_atTop.mpr (fun b => ⟨b + 1, fun a ha => by omega⟩)
    exact (hgrow.comp hshift).eventually_ge_atTop _
  filter_upwards [hcond1, hcond2, hcond3] with w hw1 hw2 hw3
  intro t ht1 _ht2
  let h : ℕ := w - 1
  have hw_eq : w = h + 1 := by omega
  have hh1 : 1 ≤ h := by omega
  have hh0 : h₀ ≤ h := by omega
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hTag_le : (Mnet.tagTopSize h t : ℝ) ≤ (Mnet.volTag h t : ℝ) := by
    exact_mod_cast Mnet.tagTopSize_le_volTag h t
  have hLB := (hTagLB h t hh0 ht1).trans hTag_le
  have hUB := hRed h t hh1 ht1
  rw [← hw_eq] at hUB
  -- From hLB and hUB: (c * √h - C₀) * t * 2^h * h ≤ 2 * volDistinct w t.
  have hC0_le : C₀ ≤ (c / 2) * Real.sqrt (h : ℝ) := by
    have h2 : C₀ / (c / 2) ≤ Real.sqrt (h : ℝ) := hw2
    have hpos : 0 < c / 2 := by positivity
    rwa [div_le_iff₀ hpos, mul_comm] at h2
  -- Show 16 * w^σ < (c / 2) * √h (or strictly: 16 * (h+1)^σ ≤ (c/2) * √h, wait we use 32/c!).
  have hw_le_2h : (w : ℝ) ≤ 2 * (h : ℝ) := by
    have : w ≤ 2 * h := by omega
    exact_mod_cast this
  have hw_rpow : (w : ℝ) ^ σ ≤ (2 : ℝ) ^ σ * (h : ℝ) ^ σ := by
    calc (w : ℝ) ^ σ ≤ (2 * (h : ℝ)) ^ σ := Real.rpow_le_rpow (by positivity) hw_le_2h hσ_pos.le
      _ = (2 : ℝ) ^ σ * (h : ℝ) ^ σ := Real.mul_rpow (by norm_num) hh_pos.le
  have h12_lt : 12 * (w : ℝ) ^ σ < (c / 2) * Real.sqrt (h : ℝ) := by
    have h3 : (32 / c) * (2 : ℝ) ^ σ ≤ (h : ℝ) ^ ((1 / 2 : ℝ) - σ) := hw3
    have hmul : (32 / c) * (2 : ℝ) ^ σ * (h : ℝ) ^ σ ≤ Real.sqrt (h : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hh_pos.le σ)
      rwa [← Real.rpow_add hh_pos, sub_add_cancel, ← Real.sqrt_eq_rpow] at hm
    have h16_le : 16 * (w : ℝ) ^ σ ≤ (c / 2) * Real.sqrt (h : ℝ) := by
      have h' := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ c / 2)
      have hlhs : (c / 2) * ((32 / c) * (2 : ℝ) ^ σ * (h : ℝ) ^ σ) =
          16 * ((2 : ℝ) ^ σ * (h : ℝ) ^ σ) := by field_simp [hc_pos.ne']; ring
      have hstep : 16 * (w : ℝ) ^ σ ≤ 16 * ((2 : ℝ) ^ σ * (h : ℝ) ^ σ) :=
        mul_le_mul_of_nonneg_left hw_rpow (by norm_num)
      linarith
    have hw_pow_pos : 0 < (w : ℝ) ^ σ :=
      Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < w)) σ
    linarith
  have h8w : 8 * (w : ℝ) ≤ 12 * (h : ℝ) := by
    have : 8 * w ≤ 12 * h := by omega
    exact_mod_cast this
  have h8w_lt : 8 * (w : ℝ) * (w : ℝ) ^ σ < (c / 2) * (h : ℝ) * Real.sqrt (h : ℝ) := by
    have hw_pow_pos : 0 < (w : ℝ) ^ σ :=
      Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < w)) σ
    calc 8 * (w : ℝ) * (w : ℝ) ^ σ
        ≤ 12 * (h : ℝ) * (w : ℝ) ^ σ := mul_le_mul_of_nonneg_right h8w hw_pow_pos.le
      _ = (h : ℝ) * (12 * (w : ℝ) ^ σ) := by ring
      _ < (h : ℝ) * ((c / 2) * Real.sqrt (h : ℝ)) := mul_lt_mul_of_pos_left h12_lt hh_pos
      _ = (c / 2) * (h : ℝ) * Real.sqrt (h : ℝ) := by ring
  have hbits : (listBits w : ℝ) = 4 * (2 ^ h : ℝ) * (w : ℝ) := by
    rw [hw_eq, listBits_eq_tag_bits h]
    push_cast; ring
  have ht2h_pos : 0 < (t : ℝ) * (2 ^ h : ℝ) := by
    have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    positivity
  -- Combine: 2 * t * listBits w * w^σ = t * 2^h * (8 * w * w^σ)
  --        < t * 2^h * ((c/2) * h * √h)
  --        ≤ t * 2^h * h * (c * √h - C₀) ≤ 2 * volDistinct w t.
  have hcomb :
      2 * ((t : ℝ) * (listBits w : ℝ) * (w : ℝ) ^ σ) < 2 * (Mnet.volDistinct w t : ℝ) := by
    calc 2 * ((t : ℝ) * (listBits w : ℝ) * (w : ℝ) ^ σ)
        = ((t : ℝ) * (2 ^ h : ℝ)) * (8 * (w : ℝ) * (w : ℝ) ^ σ) := by rw [hbits]; ring
      _ < ((t : ℝ) * (2 ^ h : ℝ)) * ((c / 2) * (h : ℝ) * Real.sqrt (h : ℝ)) :=
          mul_lt_mul_of_pos_left h8w_lt ht2h_pos
      _ ≤ ((t : ℝ) * (2 ^ h : ℝ)) * ((c * Real.sqrt (h : ℝ) - C₀) * (h : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ ht2h_pos.le
          nlinarith
      _ = c * (t : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * Real.sqrt (h : ℝ) -
            C₀ * (t : ℝ) * (2 ^ h : ℝ) * (h : ℝ) := by ring
      _ ≤ 2 * (Mnet.volDistinct w t : ℝ) := by linarith
  linarith

/-! ## Section 4: Explicit Companion Imports & Sharpened Iteration for the With-Ports Branch (Section 4.3) -/

/-- **Companion Import 3 — `[oaP]` Theorem `thm:batches` (`batch.tex` + `list.tex` lines 133–143)**:
In a finite field with ports, the signed counting tensor family `U_ℓ^*` admits:
1. A polynomial-size exact trivalent network for 1 copy: `vol(U_ℓ^*) ≤ C_poly * ℓ^{A₀}`, and
2. An exact batch lower bound: there exist `δ, ξ > 0` such that for all sufficiently large `ℓ`
   and every `1 ≤ j ≤ 2^{ℓ^ξ}`, `vol((U_ℓ^*)^{⊗j}) > j * ℓ^{1 + δ}`. -/
def Import_oaP_ExactBatchLowerBound (C : Set HadamardSpaceData)
    (Mnet : Section4NetworkModel) : Prop :=
  ClassHasPorts C →
    ∃ (δ ξ C_poly : ℝ) (A₀ : ℕ), 0 < δ ∧ 0 < ξ ∧ 1 ≤ C_poly ∧ 1 ≤ A₀ ∧
      (∀ ℓ : ℕ, 1 ≤ ℓ → (Mnet.volUniversal ℓ 1 : ℝ) ≤ C_poly * (ℓ : ℝ) ^ A₀) ∧
      (∀ ℓ j : ℕ, 1 ≤ j → Mnet.volUniversal ℓ j ≤ j * Mnet.volUniversal ℓ 1) ∧
      (∀ᶠ ℓ : ℕ in atTop, ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℝ) ^ ξ) →
        (j : ℝ) * (ℓ : ℝ) ^ (1 + δ) < (Mnet.volUniversal ℓ j : ℝ))

/-- **Companion Import 4 — `[oaG]` Proposition `prop:oracle-descent` (`exact.tex` lines 16–31)
combined with batch substitution of `t` copies of `Tag(h, h)` (`list.tex` lines 145–190)**:
In a finite field with ports, there exists an oracle-descent saving exponent `a ∈ (0, 1)` and
constants `C_d, C_desc, C_log > 0` such that for all sufficiently large `h` (with `N = 2^h`),
given any `1 ≤ ℓ`, `1 ≤ j`, `1 ≤ t ≤ 2 * N`, and `s = volUniversal ℓ j` in the descent range
`N ≤ s ≤ N^4`, if `Tag(h, h)^{⊗t}` has volume `≤ B_tag * t * N * h` (with `B_tag ≥ 1`), then
there exists `1 ≤ d` with `d ≤ 2^{C_d * (log h)^2}` such that `volUniversal ℓ (d * j)` satisfies
the substituted size-per-bit recurrence (`list.tex` lines 184–188):
`volUniversal ℓ (d * j) / (d * j * ℓ) ≤ C_desc * B_tag * (h^{-a} * (s / (j * ℓ)) + (log h)^{C_log} + (t * N * h) / (d * j * ℓ))`.
Note: recording the substitution step explicitly makes clear the `vol ≤ 3 * size` factor and the
`N ≤ s ≤ N^4` range invariant verified at every iteration below. -/
def Import_oaG_OracleDescentWithSubstitution (C : Set HadamardSpaceData)
    (Mnet : Section4NetworkModel) (a : ℝ) : Prop :=
  0 < a ∧ a < 1 ∧
  (ClassHasPorts C →
    ∃ (C_d C_desc : ℝ) (C_log : ℕ), 0 < C_d ∧ 1 ≤ C_desc ∧
      ∀ᶠ h : ℕ in atTop, ∀ (ℓ j t : ℕ) (B_tag : ℝ),
        1 ≤ ℓ → 1 ≤ j → 1 ≤ t → t ≤ 2 * 2 ^ h → 1 ≤ B_tag →
        (Mnet.volTag h t : ℝ) ≤ B_tag * (t : ℝ) * (2 ^ h : ℝ) * (h : ℝ) →
        (2 ^ h : ℝ) ≤ (Mnet.volUniversal ℓ j : ℝ) →
        (Mnet.volUniversal ℓ j : ℝ) ≤ ((2 ^ h : ℝ) ^ (4 : ℕ)) →
        ∃ d : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ (2 : ℝ) ^ (C_d * (Real.log (h : ℝ)) ^ 2) ∧
          (Mnet.volUniversal ℓ (d * j) : ℝ) / ((d * j : ℕ) * (ℓ : ℝ)) ≤
            C_desc * B_tag *
              ((h : ℝ) ^ (-a) * ((Mnet.volUniversal ℓ j : ℝ) / ((j : ℝ) * (ℓ : ℝ))) +
               (Real.log (h : ℝ)) ^ C_log +
               ((t : ℝ) * (2 ^ h : ℝ) * (h : ℝ)) / ((d * j : ℕ) * (ℓ : ℝ))))

/-- **Pure Algebraic Recurrence Lemma (`list.tex` lines 188 & 199)**:
If `x_{k+1} ≤ r * x_k + u` with `0 ≤ r ≤ 1 / 2` and `0 ≤ u`, then after `L` steps:
`x_L ≤ r^L * x_0 + 2 * u`. -/
theorem geometric_recurrence_bound {r u : ℝ} (hr0 : 0 ≤ r) (hrhalf : r ≤ 1 / 2) (hu : 0 ≤ u)
    (x : ℕ → ℝ) (hstep : ∀ k, x (k + 1) ≤ r * x k + u) :
    ∀ L : ℕ, x L ≤ r ^ L * x 0 + 2 * u * (1 - r ^ L) := by
  intro L
  induction L with
  | zero => simp
  | succ k ih =>
    calc x (k + 1) ≤ r * x k + u := hstep k
      _ ≤ r * (r ^ k * x 0 + 2 * u * (1 - r ^ k)) + u := by
          have := mul_le_mul_of_nonneg_left ih hr0; linarith
      _ = r ^ (k + 1) * x 0 + 2 * u * (1 - r ^ (k + 1)) - u * (1 - 2 * r) := by
          rw [pow_succ']; ring
      _ ≤ r ^ (k + 1) * x 0 + 2 * u * (1 - r ^ (k + 1)) := by
          have : 0 ≤ u * (1 - 2 * r) := mul_nonneg hu (by linarith)
          linarith

/-- Corollary: `x_L ≤ r^L * x_0 + 2 * u` (dropping `- r^L`). -/
theorem geometric_recurrence_le {r u : ℝ} (hr0 : 0 ≤ r) (hrhalf : r ≤ 1 / 2) (hu : 0 ≤ u)
    (x : ℕ → ℝ) (hstep : ∀ k, x (k + 1) ≤ r * x k + u) (L : ℕ) :
    x L ≤ r ^ L * x 0 + 2 * u := by
  have h1 := geometric_recurrence_bound hr0 hrhalf hu x hstep L
  have h2 : 0 ≤ 2 * u * r ^ L := by positivity
  linarith

/-- Helper lemma: verifies the upper descent range `volUniversal (h^b_nat) j ≤ (2^h)^4`. -/
private theorem descent_upper_range
    {h b_nat A₀ k L j : ℕ} {σ ε C_d C_poly vol : ℝ}
    (hh1 : 1 ≤ h) (hkL : k ≤ L) (hj1 : 1 ≤ j)
    (hCd_pos : 0 < C_d) (hCpoly_ge1 : 1 ≤ C_poly)
    (hr_2 : (h : ℝ) ^ (-ε) ≤ 1 / 2)
    (hjs2 : (L : ℝ) * (C_d * (Real.log (h : ℝ)) ^ 2) +
      Real.log (C_poly * (h : ℝ) ^ (b_nat + b_nat * A₀) +
        2 * (h : ℝ) ^ (b_nat : ℕ) * (h : ℝ) ^ (σ + ε / 2)) / Real.log 2 ≤ 2 * (h : ℝ))
    (hj_ub : (j : ℝ) ≤ (2 : ℝ) ^ (2 * (h : ℝ) + (k : ℝ) * (C_d * (Real.log (h : ℝ)) ^ 2)))
    (hx_ub : vol / ((j : ℝ) * ((h ^ b_nat : ℕ) : ℝ)) ≤
      ((h : ℝ) ^ (-ε)) ^ k * (C_poly * (h : ℝ) ^ (b_nat * A₀)) + 2 * (h : ℝ) ^ (σ + ε / 2)) :
    vol ≤ ((2 ^ h : ℝ) ^ (4 : ℕ)) := by
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hℓR_pos : (0 : ℝ) < ((h ^ b_nat : ℕ) : ℝ) := by
    have : 0 < h ^ b_nat := Nat.pos_of_ne_zero (by positivity)
    exact_mod_cast this
  have hjR_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hr_nn : 0 ≤ (h : ℝ) ^ (-ε) := Real.rpow_nonneg hhpos.le (-ε)
  have hx_le : vol / ((j : ℝ) * ((h ^ b_nat : ℕ) : ℝ)) ≤
      C_poly * (h : ℝ) ^ (b_nat * A₀) + 2 * (h : ℝ) ^ (σ + ε / 2) := by
    have hrk : ((h : ℝ) ^ (-ε)) ^ k ≤ 1 := pow_le_one₀ hr_nn (by linarith)
    have hx0_nn : 0 ≤ C_poly * (h : ℝ) ^ (b_nat * A₀) := by positivity
    nlinarith
  have hvol_le : vol ≤ (j : ℝ) * (((h ^ b_nat : ℕ) : ℝ) *
      (C_poly * (h : ℝ) ^ (b_nat * A₀) + 2 * (h : ℝ) ^ (σ + ε / 2))) := by
    have := (div_le_iff₀ (mul_pos hjR_pos hℓR_pos)).mp hx_le
    linarith
  have hj_ubL : (j : ℝ) ≤ (2 : ℝ) ^ (2 * (h : ℝ) + (L : ℝ) * (C_d * (Real.log (h : ℝ)) ^ 2)) := by
    refine hj_ub.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hkR : (k : ℝ) ≤ (L : ℝ) := by exact_mod_cast hkL
    have hnn : 0 ≤ C_d * (Real.log (h : ℝ)) ^ 2 := by positivity
    nlinarith
  have hexp_eq :
      ((h ^ b_nat : ℕ) : ℝ) * (C_poly * (h : ℝ) ^ (b_nat * A₀) + 2 * (h : ℝ) ^ (σ + ε / 2)) =
      C_poly * (h : ℝ) ^ (b_nat + b_nat * A₀) +
        2 * (h : ℝ) ^ (b_nat : ℕ) * (h : ℝ) ^ (σ + ε / 2) := by
    push_cast; rw [pow_add]; ring
  rw [hexp_eq] at hvol_le
  set M_poly : ℝ :=
    C_poly * (h : ℝ) ^ (b_nat + b_nat * A₀) + 2 * (h : ℝ) ^ (b_nat : ℕ) * (h : ℝ) ^ (σ + ε / 2)
  have hMpoly_pos : 0 < M_poly := by dsimp only [M_poly]; positivity
  have hMpoly_rpow : M_poly = (2 : ℝ) ^ (Real.log M_poly / Real.log 2) := by
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have : Real.log 2 * (Real.log M_poly / Real.log 2) = Real.log M_poly := by
      field_simp [hlog2.ne']
    rw [this, Real.exp_log hMpoly_pos]
  calc vol
      ≤ (2 : ℝ) ^ (2 * (h : ℝ) + (L : ℝ) * (C_d * (Real.log (h : ℝ)) ^ 2)) * M_poly :=
        hvol_le.trans (mul_le_mul_of_nonneg_right hj_ubL hMpoly_pos.le)
    _ = (2 : ℝ) ^ (2 * (h : ℝ) + (L : ℝ) * (C_d * (Real.log (h : ℝ)) ^ 2) +
          Real.log M_poly / Real.log 2) := by
        conv_lhs => rw [hMpoly_rpow]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    _ ≤ (2 : ℝ) ^ (4 * (h : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        linarith
    _ = ((2 ^ h : ℝ) ^ (4 : ℕ)) := by
        rw [← pow_mul, ← Real.rpow_natCast]
        congr 1; push_cast; ring

/-- Helper lemma: clean `L`-step oracle descent iteration for `theorem_2_2_with_ports`.
Extracted so Lean elaborates the induction without carrying outer filter hypotheses. -/
private theorem with_ports_descent_iter
    (Mnet : Section4NetworkModel)
    (hVolGeExt : ∀ ℓ j : ℕ, j * ℓ ≤ Mnet.volUniversal ℓ j)
    {h t b_nat A₀ L C_log : ℕ} {a σ ε B_const C_d C_desc C_poly : ℝ}
    (hh1 : 1 ≤ h) (_ht1 : 1 ≤ t) (ht2N : t ≤ 2 * 2 ^ h) (hb_ne : b_nat ≠ 0)
    (_hσ_pos : 0 < σ) (hε_eq : ε = (a - σ) / 2)
    (hBconst_ge1 : 1 ≤ B_const) (hCd_pos : 0 < C_d) (hCdesc_ge1 : 1 ≤ C_desc) (hCpoly_ge1 : 1 ≤ C_poly)
    (_hTag_bound : (Mnet.volTag h t : ℝ) ≤ (B_const * (h : ℝ) ^ σ) * (t : ℝ) * (2 ^ h : ℝ) * (h : ℝ))
    (hPoly : (Mnet.volUniversal (h ^ b_nat) 1 : ℝ) ≤ C_poly * ((h ^ b_nat : ℕ) : ℝ) ^ A₀)
    (hSubmul : Mnet.volUniversal (h ^ b_nat) ((2 ^ h) ^ 2) ≤ (2 ^ h) ^ 2 * Mnet.volUniversal (h ^ b_nat) 1)
    (hr_1 : C_desc * B_const * (h : ℝ) ^ (-(2 * ε)) ≤ (h : ℝ) ^ (-ε))
    (hr_2 : (h : ℝ) ^ (-ε) ≤ 1 / 2)
    (hu_h : C_desc * B_const * ((Real.log (h : ℝ)) ^ C_log + 2) ≤ (h : ℝ) ^ (ε / 2))
    (hjs2 : (L : ℝ) * (C_d * (Real.log (h : ℝ)) ^ 2) +
      Real.log (C_poly * (h : ℝ) ^ (b_nat + b_nat * A₀) +
        2 * (h : ℝ) ^ (b_nat : ℕ) * (h : ℝ) ^ (σ + ε / 2)) / Real.log 2 ≤ 2 * (h : ℝ))
    (hDesc_h : ∀ (j : ℕ), 1 ≤ j →
      (2 ^ h : ℝ) ≤ (Mnet.volUniversal (h ^ b_nat) j : ℝ) →
      (Mnet.volUniversal (h ^ b_nat) j : ℝ) ≤ ((2 ^ h : ℝ) ^ (4 : ℕ)) →
      ∃ d : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ (2 : ℝ) ^ (C_d * (Real.log (h : ℝ)) ^ 2) ∧
        (Mnet.volUniversal (h ^ b_nat) (d * j) : ℝ) / (((d * j : ℕ) : ℝ) * ((h ^ b_nat : ℕ) : ℝ)) ≤
          C_desc * (B_const * (h : ℝ) ^ σ) *
            ((h : ℝ) ^ (-a) * ((Mnet.volUniversal (h ^ b_nat) j : ℝ) / ((j : ℝ) * ((h ^ b_nat : ℕ) : ℝ))) +
             (Real.log (h : ℝ)) ^ C_log +
             ((t : ℝ) * (2 ^ h : ℝ) * (h : ℝ)) / (((d * j : ℕ) : ℝ) * ((h ^ b_nat : ℕ) : ℝ)))) :
    ∀ k : ℕ, k ≤ L →
      ∃ j : ℕ, (2 ^ h) ^ 2 ≤ j ∧
        (j : ℝ) ≤ (2 : ℝ) ^ (2 * (h : ℝ) + (k : ℝ) * (C_d * (Real.log (h : ℝ)) ^ 2)) ∧
        (Mnet.volUniversal (h ^ b_nat) j : ℝ) / ((j : ℝ) * ((h ^ b_nat : ℕ) : ℝ)) ≤
          ((h : ℝ) ^ (-ε)) ^ k * (C_poly * (h : ℝ) ^ (b_nat * A₀)) + 2 * (h : ℝ) ^ (σ + ε / 2) := by
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hℓ_pos : 1 ≤ h ^ b_nat := Nat.one_le_pow b_nat h hh1
  have hℓR_pos : (0 : ℝ) < ((h ^ b_nat : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < h ^ b_nat)
  have hr_nn : 0 ≤ (h : ℝ) ^ (-ε) := Real.rpow_nonneg hhpos.le (-ε)
  have hu_nn : 0 ≤ (h : ℝ) ^ (σ + ε / 2) := Real.rpow_nonneg hhpos.le _
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨(2 ^ h) ^ 2, le_rfl, ?_, ?_⟩
    · have hcast : (((2 ^ h) ^ 2 : ℕ) : ℝ) = (2 : ℝ) ^ ((2 * h : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]; push_cast; rw [← pow_mul, mul_comm]
      rw [hcast]
      simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_mul, Nat.cast_ofNat, le_refl]
    · have hjpos : (0 : ℝ) < (((2 ^ h) ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (by positivity)
      have h1 : (Mnet.volUniversal (h ^ b_nat) ((2 ^ h) ^ 2) : ℝ) ≤
          (((2 ^ h) ^ 2 : ℕ) : ℝ) * (Mnet.volUniversal (h ^ b_nat) 1 : ℝ) := by
        exact_mod_cast hSubmul
      have h3 : (Mnet.volUniversal (h ^ b_nat) ((2 ^ h) ^ 2) : ℝ) /
          ((((2 ^ h) ^ 2 : ℕ) : ℝ) * ((h ^ b_nat : ℕ) : ℝ)) ≤
          C_poly * ((h ^ b_nat : ℕ) : ℝ) ^ A₀ := by
        rw [div_le_iff₀ (mul_pos hjpos hℓR_pos)]
        have hℓ1 : (1 : ℝ) ≤ ((h ^ b_nat : ℕ) : ℝ) := by exact_mod_cast hℓ_pos
        have hnn : 0 ≤ (((2 ^ h) ^ 2 : ℕ) : ℝ) * (C_poly * ((h ^ b_nat : ℕ) : ℝ) ^ A₀) := by
          positivity
        calc (Mnet.volUniversal (h ^ b_nat) ((2 ^ h) ^ 2) : ℝ)
            ≤ (((2 ^ h) ^ 2 : ℕ) : ℝ) * (C_poly * ((h ^ b_nat : ℕ) : ℝ) ^ A₀) :=
              h1.trans (mul_le_mul_of_nonneg_left hPoly hjpos.le)
          _ ≤ (C_poly * ((h ^ b_nat : ℕ) : ℝ) ^ A₀) *
              ((((2 ^ h) ^ 2 : ℕ) : ℝ) * ((h ^ b_nat : ℕ) : ℝ)) := by nlinarith
      have hℓpow : ((h ^ b_nat : ℕ) : ℝ) ^ A₀ = (h : ℝ) ^ (b_nat * A₀) := by
        push_cast; rw [← pow_mul]
      rw [hℓpow] at h3
      simp only [pow_zero, one_mul]
      linarith
  | succ k ih =>
    intro hkL
    rcases ih (by omega) with ⟨j, hj_lb, hj_ub, hx_ub⟩
    have hj1 : 1 ≤ j := le_trans (Nat.one_le_pow 2 (2 ^ h) (by positivity)) hj_lb
    have hs_lb : (2 ^ h : ℝ) ≤ (Mnet.volUniversal (h ^ b_nat) j : ℝ) := by
      have hge : j * (h ^ b_nat) ≤ Mnet.volUniversal (h ^ b_nat) j := hVolGeExt (h ^ b_nat) j
      have h2h : 2 ^ h ≤ j * (h ^ b_nat) := by
        have h1 : 2 ^ h ≤ (2 ^ h) ^ 2 := by
          rw [sq]; exact Nat.le_mul_of_pos_left _ (by positivity)
        exact (h1.trans hj_lb).trans (Nat.le_mul_of_pos_right j hℓ_pos)
      exact_mod_cast h2h.trans hge
    have hs_ub : (Mnet.volUniversal (h ^ b_nat) j : ℝ) ≤ ((2 ^ h : ℝ) ^ (4 : ℕ)) :=
      descent_upper_range hh1 (by omega) hj1 hCd_pos hCpoly_ge1 hr_2 hjs2 hj_ub hx_ub
    rcases hDesc_h j hj1 hs_lb hs_ub with ⟨d, hd1, hd_ub, hstep⟩
    refine ⟨d * j, hj_lb.trans (Nat.le_mul_of_pos_left j hd1), ?_, ?_⟩
    · rw [Nat.cast_mul]
      calc (d : ℝ) * (j : ℝ)
          ≤ (2 : ℝ) ^ (C_d * (Real.log (h : ℝ)) ^ 2) *
            (2 : ℝ) ^ (2 * (h : ℝ) + (k : ℝ) * (C_d * (Real.log (h : ℝ)) ^ 2)) :=
            mul_le_mul hd_ub hj_ub (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (2 * (h : ℝ) + ((k + 1 : ℕ) : ℝ) * (C_d * (Real.log (h : ℝ)) ^ 2)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; push_cast; ring
    · have hfrac_le2 :
          ((t : ℝ) * (2 ^ h : ℝ) * (h : ℝ)) / (((d * j : ℕ) : ℝ) * ((h ^ b_nat : ℕ) : ℝ)) ≤ 2 := by
        have hden_pos : 0 < ((d * j : ℕ) : ℝ) * ((h ^ b_nat : ℕ) : ℝ) := by
          have : 0 < d * j := Nat.mul_pos hd1 hj1
          positivity
        rw [div_le_iff₀ hden_pos]
        have ht_le : (t : ℝ) ≤ 2 * (2 ^ h : ℝ) := by exact_mod_cast ht2N
        have hj_le2 : ((2 ^ h : ℝ) ^ 2) ≤ ((d * j : ℕ) : ℝ) := by
          have : (2 ^ h) ^ 2 ≤ d * j := hj_lb.trans (Nat.le_mul_of_pos_left j hd1)
          exact_mod_cast this
        have hh_le_l : (h : ℝ) ≤ ((h ^ b_nat : ℕ) : ℝ) := by
          have : h ≤ h ^ b_nat := Nat.le_self_pow hb_ne h
          exact_mod_cast this
        calc (t : ℝ) * (2 ^ h : ℝ) * (h : ℝ)
            ≤ (2 * (2 ^ h : ℝ)) * (2 ^ h : ℝ) * (h : ℝ) := by
              have : 0 ≤ (2 ^ h : ℝ) * (h : ℝ) := by positivity
              nlinarith
          _ = 2 * ((2 ^ h : ℝ) ^ 2 * (h : ℝ)) := by ring
          _ ≤ 2 * (((d * j : ℕ) : ℝ) * ((h ^ b_nat : ℕ) : ℝ)) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              exact mul_le_mul hj_le2 hh_le_l hhpos.le (by positivity)
      have hfirst_coeff :
          C_desc * (B_const * (h : ℝ) ^ σ) * (h : ℝ) ^ (-a) ≤ (h : ℝ) ^ (-ε) := by
        have hpow : (h : ℝ) ^ σ * (h : ℝ) ^ (-a) = (h : ℝ) ^ (-(2 * ε)) := by
          rw [← Real.rpow_add hhpos]; congr 1; linarith
        calc C_desc * (B_const * (h : ℝ) ^ σ) * (h : ℝ) ^ (-a)
            = C_desc * B_const * ((h : ℝ) ^ σ * (h : ℝ) ^ (-a)) := by ring
          _ = C_desc * B_const * (h : ℝ) ^ (-(2 * ε)) := by rw [hpow]
          _ ≤ (h : ℝ) ^ (-ε) := hr_1
      have hsecond_term :
          C_desc * (B_const * (h : ℝ) ^ σ) * ((Real.log (h : ℝ)) ^ C_log + 2) ≤
            (h : ℝ) ^ (σ + ε / 2) := by
        have hmul := mul_le_mul_of_nonneg_left hu_h (Real.rpow_nonneg hhpos.le σ)
        have hpow : (h : ℝ) ^ σ * (h : ℝ) ^ (ε / 2) = (h : ℝ) ^ (σ + ε / 2) := by
          rw [← Real.rpow_add hhpos]
        linarith
      have hxk_nn : 0 ≤ (Mnet.volUniversal (h ^ b_nat) j : ℝ) / ((j : ℝ) * ((h ^ b_nat : ℕ) : ℝ)) := by
        positivity
      set r : ℝ := (h : ℝ) ^ (-ε)
      set u : ℝ := (h : ℝ) ^ (σ + ε / 2)
      set x0 : ℝ := C_poly * (h : ℝ) ^ (b_nat * A₀)
      set xk : ℝ := (Mnet.volUniversal (h ^ b_nat) j : ℝ) / ((j : ℝ) * ((h ^ b_nat : ℕ) : ℝ))
      have hstep_clean :
          (Mnet.volUniversal (h ^ b_nat) (d * j) : ℝ) / (((d * j : ℕ) : ℝ) * ((h ^ b_nat : ℕ) : ℝ)) ≤
          r * xk + u := by
        have hCB_nn : 0 ≤ C_desc * (B_const * (h : ℝ) ^ σ) := by positivity
        have h1 :
            C_desc * (B_const * (h : ℝ) ^ σ) *
              ((h : ℝ) ^ (-a) * xk + (Real.log (h : ℝ)) ^ C_log +
               ((t : ℝ) * (2 ^ h : ℝ) * (h : ℝ)) / (((d * j : ℕ) : ℝ) * ((h ^ b_nat : ℕ) : ℝ))) ≤
            C_desc * (B_const * (h : ℝ) ^ σ) *
              ((h : ℝ) ^ (-a) * xk + ((Real.log (h : ℝ)) ^ C_log + 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) hCB_nn
        have h2 :
            C_desc * (B_const * (h : ℝ) ^ σ) *
              ((h : ℝ) ^ (-a) * xk + ((Real.log (h : ℝ)) ^ C_log + 2)) =
            (C_desc * (B_const * (h : ℝ) ^ σ) * (h : ℝ) ^ (-a)) * xk +
            C_desc * (B_const * (h : ℝ) ^ σ) * ((Real.log (h : ℝ)) ^ C_log + 2) := by ring
        have h3 := add_le_add (mul_le_mul_of_nonneg_right hfirst_coeff hxk_nn) hsecond_term
        exact hstep.trans (h1.trans (h2.le.trans h3))
      have hmul_ih : r * xk ≤ r * (r ^ k * x0 + 2 * u) := mul_le_mul_of_nonneg_left hx_ub hr_nn
      have hrew : r * (r ^ k * x0 + 2 * u) + u = r ^ (k + 1) * x0 + (2 * r + 1) * u := by
        rw [pow_succ']; ring
      have htail : (2 * r + 1) * u ≤ 2 * u :=
        mul_le_mul_of_nonneg_right (by linarith) hu_nn
      exact hstep_clean.trans (by linarith)

/-- **CONDITIONAL (on `ClassHasPorts C`, `Section4_TwoListTagReduction Mnet`,
`Import_oaG_OracleDescentWithSubstitution C Mnet a`, `Import_oaP_ExactBatchLowerBound C Mnet`,
and `hVolGeExt`): With-Ports Branch of Theorem 2.2 (`list.tex` lines 161–205)**:
Proves `Theorem_2_2_WithExponent Mnet σ` for every `0 < σ < a` (for an abstract
`Section4NetworkModel` and `C`).

This sharpens the preprint's choice `0 < σ < min(a/4, b*δ/4, 1/4)` by choosing
`b > max(2/ξ, 1 + σ, (σ + ε)/δ)` with `ε = (a - σ)/2`, removing `δ`, `ξ`, and `1/4` from the
upper limit on `σ`. -/
theorem theorem_2_2_with_ports
    (C : Set HadamardSpaceData) (Mnet : Section4NetworkModel)
    (hPorts : ClassHasPorts C)
    (hTwoList : Section4_TwoListTagReduction Mnet)
    {a : ℝ} (hDesc : Import_oaG_OracleDescentWithSubstitution C Mnet a)
    (hBatch : Import_oaP_ExactBatchLowerBound C Mnet)
    (hVolGeExt : ∀ ℓ j : ℕ, j * ℓ ≤ Mnet.volUniversal ℓ j)
    {σ : ℝ} (hσ_pos : 0 < σ) (hσ_lt : σ < a) :
    Theorem_2_2_WithExponent Mnet σ := by
  refine ⟨hσ_pos, ?_⟩
  rcases hTwoList with ⟨C₀, hC₀_nonneg, hRed⟩
  rcases hDesc with ⟨ha_pos, _ha_lt1, hDescRun⟩
  rcases hDescRun hPorts with ⟨C_d, C_desc, C_log, hCd_pos, hCdesc_ge1, hDescEv⟩
  rcases hBatch hPorts with ⟨δ, ξ, C_poly, A₀, hδ_pos, hξ_pos, hCpoly_ge1, hA₀_ge1,
    hPoly, hSubmul, hBatchEv⟩
  -- Choose ε = (a - σ) / 2 > 0, and a natural number b large enough that:
  --   b * ξ ≥ 2,  b ≥ 2,  b > 1 + σ,  and  b * δ > σ + ε.
  let ε : ℝ := (a - σ) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨b_nat, hb_gt⟩ := exists_nat_gt
    (max (max (2 / ξ) (1 + σ)) (max ((σ + ε) / δ) 2))
  have hb_ge2 : 2 ≤ b_nat := by
    have : (2 : ℝ) < (b_nat : ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hb_gt
    exact_mod_cast this.le
  have hbξ : 2 < (b_nat : ℝ) * ξ := by
    have h1 : 2 / ξ < (b_nat : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hb_gt
    rwa [div_lt_iff₀ hξ_pos] at h1
  have hb_sig : 1 + σ < (b_nat : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hb_gt
  have hbδ : σ + ε < (b_nat : ℝ) * δ := by
    have h1 : (σ + ε) / δ < (b_nat : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hb_gt
    rwa [div_lt_iff₀ hδ_pos] at h1
  -- Number of descent steps L: choose L so that L * ε > b_nat * A₀.
  obtain ⟨L, hL_gt⟩ := exists_nat_gt ((b_nat * A₀ : ℕ) / ε + 1)
  have hL_eps : ((b_nat * A₀ : ℕ) : ℝ) < (L : ℝ) * ε := by
    have : ((b_nat * A₀ : ℕ) : ℝ) / ε < (L : ℝ) := by linarith
    rwa [div_lt_iff₀ hε_pos] at this
  -- Gather all asymptotic conditions on h = w - 1 (all eventually true for large h!).
  let B_const : ℝ := 16 * 2 ^ σ + C₀
  have hBconst_ge1 : 1 ≤ B_const := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ σ := Real.one_le_rpow (by norm_num) hσ_pos.le
    dsimp only [B_const]; linarith
  -- Condition 1: h satisfies hDescEv and ℓ = h^b_nat satisfies hBatchEv.
  have hEv_ell : ∀ᶠ h : ℕ in atTop,
      ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ (2 : ℝ) ^ (((h ^ b_nat : ℕ) : ℝ) ^ ξ) →
        (j : ℝ) * ((h ^ b_nat : ℕ) : ℝ) ^ (1 + δ) < (Mnet.volUniversal (h ^ b_nat) j : ℝ) := by
    have hpow_atTop : Tendsto (fun h : ℕ => h ^ b_nat) atTop atTop :=
      tendsto_atTop_atTop.mpr (fun m => ⟨m, fun h hh =>
        hh.trans (Nat.le_self_pow (by omega : b_nat ≠ 0) h)⟩)
    exact hpow_atTop.eventually hBatchEv
  -- Condition 2: C_desc * B_const * h^(-2*ε) ≤ min(1/2, h^(-ε))
  have hEv_r : ∀ᶠ h : ℕ in atTop,
      C_desc * B_const * (h : ℝ) ^ (-(2 * ε)) ≤ (h : ℝ) ^ (-ε) ∧ (h : ℝ) ^ (-ε) ≤ 1 / 2 := by
    have h1 : Tendsto (fun h : ℕ => (h : ℝ) ^ ε) atTop atTop :=
      (tendsto_rpow_atTop hε_pos).comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 2, h1.eventually_ge_atTop (max (C_desc * B_const) 2)]
      with h hh hpow
    have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
    have hgeC : C_desc * B_const ≤ (h : ℝ) ^ ε := le_trans (le_max_left _ _) hpow
    have hge2 : 2 ≤ (h : ℝ) ^ ε := le_trans (le_max_right _ _) hpow
    constructor
    · have hmul := mul_le_mul_of_nonneg_right hgeC (Real.rpow_nonneg hhpos.le (-(2 * ε)))
      have hrhs : (h : ℝ) ^ ε * (h : ℝ) ^ (-(2 * ε)) = (h : ℝ) ^ (-ε) := by
        rw [← Real.rpow_add hhpos]; congr 1; ring
      linarith
    · rw [Real.rpow_neg hhpos.le]
      rw [inv_le_comm₀ (Real.rpow_pos_of_pos hhpos ε) (by norm_num : (0 : ℝ) < 1 / 2)]
      norm_num; exact hge2
  -- Condition 3: C_desc * B_const * ((log h)^C_log + 2) ≤ h^(ε/2)
  have hEv_u : ∀ᶠ h : ℕ in atTop,
      C_desc * B_const * ((Real.log (h : ℝ)) ^ C_log + 2) ≤ (h : ℝ) ^ (ε / 2) := by
    have hlo := isLittleO_log_rpow_rpow_atTop (C_log : ℝ) (show 0 < ε / 2 by positivity)
    have h1 : ∀ᶠ h : ℕ in atTop,
        (Real.log (h : ℝ)) ^ C_log ≤ (1 / (2 * C_desc * B_const)) * (h : ℝ) ^ (ε / 2) := by
      have hev := (hlo.bound (show (0 : ℝ) < 1 / (2 * C_desc * B_const) by positivity))
      filter_upwards [tendsto_natCast_atTop_atTop.eventually hev, eventually_ge_atTop 2] with h hh h2
      have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
      have hlog_nn : 0 ≤ Real.log (h : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ h))
      rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hlog_nn C_log),
        Real.norm_of_nonneg (Real.rpow_nonneg hhpos.le _)] at hh
      exact hh
    have h2 : ∀ᶠ h : ℕ in atTop, 4 * C_desc * B_const ≤ (h : ℝ) ^ (ε / 2) :=
      ((tendsto_rpow_atTop (show 0 < ε / 2 by positivity)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
    filter_upwards [h1, h2] with h ha hb
    have hpos : 0 < C_desc * B_const := by positivity
    have hmul := mul_le_mul_of_nonneg_left ha hpos.le
    have hcancel : C_desc * B_const * (1 / (2 * C_desc * B_const) * (h : ℝ) ^ (ε / 2)) =
        (1 / 2) * (h : ℝ) ^ (ε / 2) := by field_simp [hpos.ne']
    linarith
  -- Condition 4: final contradiction thresholds on h:
  --   (a) C_poly * h^(b_nat * A₀ - L * ε) ≤ 1
  --   (b) 1 + 2 * h^(σ + ε/2) ≤ h^(b_nat * δ)
  --   (c) replication budget: 2*h + L * C_d * (log h)^2 ≤ h^(b_nat * ξ) (so j_L ≤ 2^(ℓ^ξ))
  --   (d) descent upper range: 2^(2*h + L*C_d*(log h)^2) * h^b_nat * (C_poly * h^(b_nat * A₀) + 2 * h^(σ + ε/2)) ≤ (2^h)^4
  have hEv_final_a : ∀ᶠ h : ℕ in atTop,
      C_poly * (h : ℝ) ^ ((b_nat * A₀ : ℕ) : ℝ) * ((h : ℝ) ^ (-ε)) ^ L ≤ 1 := by
    have hgap : 0 < (L : ℝ) * ε - ((b_nat * A₀ : ℕ) : ℝ) := by linarith
    have htend := ((tendsto_rpow_atTop hgap).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C_poly
    filter_upwards [eventually_ge_atTop 2, htend] with h hh hge
    have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
    have hpow_eq : ((h : ℝ) ^ (-ε)) ^ L = (h : ℝ) ^ (-(L : ℝ) * ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hhpos.le]; congr 1; ring
    rw [hpow_eq, mul_assoc, ← Real.rpow_add hhpos]
    have hneg : ((b_nat * A₀ : ℕ) : ℝ) + -(L : ℝ) * ε = -((L : ℝ) * ε - ((b_nat * A₀ : ℕ) : ℝ)) := by ring
    rw [hneg, Real.rpow_neg hhpos.le]
    have hpos_r : 0 < (h : ℝ) ^ ((L : ℝ) * ε - ((b_nat * A₀ : ℕ) : ℝ)) := Real.rpow_pos_of_pos hhpos _
    rw [← div_eq_mul_inv, div_le_one hpos_r]
    exact hge
  have hEv_final_b : ∀ᶠ h : ℕ in atTop,
      1 + 2 * (h : ℝ) ^ (σ + ε / 2) ≤ (h : ℝ) ^ ((b_nat : ℝ) * δ) := by
    have hgap : 0 < (b_nat : ℝ) * δ - (σ + ε / 2) := by linarith
    have htend := ((tendsto_rpow_atTop hgap).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 3
    filter_upwards [eventually_ge_atTop 2, htend] with h hh hge
    change (3 : ℝ) ≤ (h : ℝ) ^ ((b_nat : ℝ) * δ - (σ + ε / 2)) at hge
    have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
    have hge1 : 1 ≤ (h : ℝ) ^ (σ + ε / 2) := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ h)) (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hge (Real.rpow_nonneg hhpos.le (σ + ε / 2))
    rw [← Real.rpow_add hhpos, sub_add_cancel] at hmul
    linarith
  have hEv_j_and_s : ∀ᶠ h : ℕ in atTop,
      (2 * (h : ℝ) + (L : ℝ) * (C_d * (Real.log (h : ℝ)) ^ 2) ≤ (h : ℝ) ^ ((b_nat : ℝ) * ξ)) ∧
      ((L : ℝ) * (C_d * (Real.log (h : ℝ)) ^ 2) +
        Real.log (C_poly * (h : ℝ) ^ (b_nat + b_nat * A₀) + 2 * (h : ℝ) ^ (b_nat : ℕ) * (h : ℝ) ^ (σ + ε / 2)) / Real.log 2 ≤
        2 * (h : ℝ)) := by
    have hlo2 := isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0 : ℝ) < 1 by norm_num)
    have h1 : ∀ᶠ h : ℕ in atTop,
        (L : ℝ) * (C_d * (Real.log (h : ℝ)) ^ 2) ≤ (h : ℝ) := by
      have hev := hlo2.bound (show (0 : ℝ) < 1 / ((L : ℝ) * C_d + 1) by positivity)
      filter_upwards [tendsto_natCast_atTop_atTop.eventually hev, eventually_ge_atTop 2] with h hh h2
      have hlog_nn : 0 ≤ Real.log (h : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ h))
      have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
      change ‖(Real.log (h : ℝ)) ^ (2 : ℝ)‖ ≤ 1 / ((L : ℝ) * C_d + 1) * ‖(h : ℝ) ^ (1 : ℝ)‖ at hh
      rw [Real.rpow_two, Real.rpow_one, Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_of_nonneg hhpos.le] at hh
      have hLC : 0 ≤ (L : ℝ) * C_d := by positivity
      have hle : (L : ℝ) * C_d / ((L : ℝ) * C_d + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      calc (L : ℝ) * (C_d * (Real.log (h : ℝ)) ^ 2)
          = ((L : ℝ) * C_d) * (Real.log (h : ℝ)) ^ 2 := by ring
        _ ≤ ((L : ℝ) * C_d) * (1 / ((L : ℝ) * C_d + 1) * (h : ℝ)) :=
            mul_le_mul_of_nonneg_left hh hLC
        _ = ((L : ℝ) * C_d / ((L : ℝ) * C_d + 1)) * (h : ℝ) := by ring
        _ ≤ 1 * (h : ℝ) := mul_le_mul_of_nonneg_right hle hhpos.le
        _ = (h : ℝ) := one_mul _
    have h2 : ∀ᶠ h : ℕ in atTop, 3 * (h : ℝ) ≤ (h : ℝ) ^ ((b_nat : ℝ) * ξ) := by
      have hgap : 0 < (b_nat : ℝ) * ξ - 1 := by linarith
      have htend := ((tendsto_rpow_atTop hgap).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 3
      filter_upwards [eventually_ge_atTop 2, htend] with h hh hge
      change (3 : ℝ) ≤ (h : ℝ) ^ ((b_nat : ℝ) * ξ - 1) at hge
      have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
      have hm := mul_le_mul_of_nonneg_right hge hhpos.le
      have hrhs : (h : ℝ) ^ ((b_nat : ℝ) * ξ - 1) * (h : ℝ) = (h : ℝ) ^ ((b_nat : ℝ) * ξ) := by
        nth_rw 2 [← Real.rpow_one (h : ℝ)]
        rw [← Real.rpow_add hhpos, sub_add_cancel]
      linarith
    have h3 : ∀ᶠ h : ℕ in atTop,
        C_poly * (h : ℝ) ^ (b_nat + b_nat * A₀) + 2 * (h : ℝ) ^ (b_nat : ℕ) * (h : ℝ) ^ (σ + ε / 2) ≤
        (2 : ℝ) ^ h := by
      -- Prove via log: log(C_poly + 2) + deg * log h ≤ h * log 2 for large h!
      let deg : ℕ := b_nat + b_nat * A₀ + 2
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlo1 := isLittleO_log_rpow_rpow_atTop (1 : ℝ) (show (0 : ℝ) < 1 by norm_num)
      have hev1 := hlo1.bound (show (0 : ℝ) < (Real.log 2) / (2 * ((deg : ℝ) + 1)) by positivity)
      have hev2 : ∀ᶠ h : ℕ in atTop,
          Real.log (C_poly + 2) ≤ ((Real.log 2) / 2) * (h : ℝ) :=
        (Tendsto.const_mul_atTop (by positivity : 0 < Real.log 2 / 2)
          tendsto_natCast_atTop_atTop).eventually_ge_atTop _
      filter_upwards [tendsto_natCast_atTop_atTop.eventually hev1, hev2, eventually_ge_atTop 2]
        with h hh1 hh2 h2
      have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
      have hhge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (by omega : 1 ≤ h)
      have hlog_nn : 0 ≤ Real.log (h : ℝ) := Real.log_nonneg hhge1
      change ‖(Real.log (h : ℝ)) ^ (1 : ℝ)‖ ≤
        Real.log 2 / (2 * ((deg : ℝ) + 1)) * ‖(h : ℝ) ^ (1 : ℝ)‖ at hh1
      rw [Real.rpow_one, Real.rpow_one, Real.norm_of_nonneg hlog_nn,
        Real.norm_of_nonneg hhpos.le] at hh1
      have hdeg_log : (deg : ℝ) * Real.log (h : ℝ) ≤ (Real.log 2 / 2) * (h : ℝ) := by
        have hratio : (deg : ℝ) / ((deg : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        calc (deg : ℝ) * Real.log (h : ℝ)
            ≤ (deg : ℝ) * (Real.log 2 / (2 * ((deg : ℝ) + 1)) * (h : ℝ)) :=
              mul_le_mul_of_nonneg_left hh1 (by positivity)
          _ = ((deg : ℝ) / ((deg : ℝ) + 1)) * ((Real.log 2 / 2) * (h : ℝ)) := by
              have hdeg1 : (deg : ℝ) + 1 ≠ 0 := by positivity
              field_simp [hdeg1]
          _ ≤ 1 * ((Real.log 2 / 2) * (h : ℝ)) := mul_le_mul_of_nonneg_right hratio (by positivity)
          _ = (Real.log 2 / 2) * (h : ℝ) := one_mul _
      have hsum_log : Real.log ((C_poly + 2) * (h : ℝ) ^ deg) ≤ Real.log ((2 : ℝ) ^ h) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        linarith
      have hbound : (C_poly + 2) * (h : ℝ) ^ deg ≤ (2 : ℝ) ^ h := by
        have := Real.exp_le_exp.mpr hsum_log
        rwa [Real.exp_log (by positivity), Real.exp_log (by positivity)] at this
      have hp1 : (h : ℝ) ^ (b_nat + b_nat * A₀) ≤ (h : ℝ) ^ deg :=
        pow_le_pow_right₀ hhge1 (by dsimp only [deg]; omega)
      have hp2 : (h : ℝ) ^ (b_nat : ℕ) * (h : ℝ) ^ (σ + ε / 2) ≤ (h : ℝ) ^ deg := by
        have hse : σ + ε / 2 ≤ (2 : ℝ) := by dsimp only [ε]; linarith
        calc (h : ℝ) ^ (b_nat : ℕ) * (h : ℝ) ^ (σ + ε / 2)
            ≤ (h : ℝ) ^ (b_nat : ℕ) * (h : ℝ) ^ (2 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hhge1 hse) (by positivity)
          _ = (h : ℝ) ^ (b_nat + 2) := by rw [Real.rpow_two, ← pow_add]
          _ ≤ (h : ℝ) ^ deg := pow_le_pow_right₀ hhge1 (by dsimp only [deg]; omega)
      nlinarith
    filter_upwards [h1, h2, h3, eventually_ge_atTop 2] with h ha hb hc h2
    constructor
    · linarith
    · have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hpos_arg :
          0 < C_poly * (h : ℝ) ^ (b_nat + b_nat * A₀) +
              2 * (h : ℝ) ^ (b_nat : ℕ) * (h : ℝ) ^ (σ + ε / 2) := by
        have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
        positivity
      have hlog_le :
          Real.log (C_poly * (h : ℝ) ^ (b_nat + b_nat * A₀) +
            2 * (h : ℝ) ^ (b_nat : ℕ) * (h : ℝ) ^ (σ + ε / 2)) / Real.log 2 ≤ (h : ℝ) := by
        rw [div_le_iff₀ hlog2_pos]
        calc Real.log _ ≤ Real.log ((2 : ℝ) ^ h) := Real.log_le_log hpos_arg hc
          _ = (h : ℝ) * Real.log 2 := by rw [Real.log_pow]
      linarith
  -- Combine all eventually-true conditions on h = w - 1 into a filter on w.
  have hshift : Tendsto (fun w : ℕ => w - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun m => ⟨m + 1, fun w hw => by omega⟩)
  filter_upwards [eventually_ge_atTop 3, hshift.eventually hDescEv, hshift.eventually hEv_ell,
    hshift.eventually hEv_r, hshift.eventually hEv_u, hshift.eventually hEv_final_a,
    hshift.eventually hEv_final_b, hshift.eventually hEv_j_and_s] with
    w hw3 hDesc_h hBatch_h hr_h hu_h hfa_h hfb_h hjs_h
  intro t ht1 ht2
  -- Proof by contradiction at this single large w = h + 1!
  by_contra hbad
  push Not at hbad
  let h : ℕ := w - 1
  have hw_eq : w = h + 1 := by omega
  have hh2 : 2 ≤ h := by omega
  have hh1 : 1 ≤ h := by omega
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hhge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
  have ht2N : t ≤ 2 * 2 ^ h := by
    rw [hw_eq, pow_succ'] at ht2; exact ht2
  -- Step 1: Bound volTag h t ≤ B_const * h^σ * t * 2^h * h.
  have hTag_bound :
      (Mnet.volTag h t : ℝ) ≤ (B_const * (h : ℝ) ^ σ) * (t : ℝ) * (2 ^ h : ℝ) * (h : ℝ) := by
    have hR := hRed h t hh1 ht1
    rw [← hw_eq] at hR
    have hbits : (listBits w : ℝ) = 4 * (2 ^ h : ℝ) * (w : ℝ) := by
      rw [hw_eq, listBits_eq_tag_bits h]; push_cast; ring
    have hw_le_2h : (w : ℝ) ≤ 2 * (h : ℝ) := by
      have : w ≤ 2 * h := by omega
      exact_mod_cast this
    have hw_rpow : (w : ℝ) ^ σ ≤ (2 : ℝ) ^ σ * (h : ℝ) ^ σ := by
      calc (w : ℝ) ^ σ ≤ (2 * (h : ℝ)) ^ σ := Real.rpow_le_rpow (by positivity) hw_le_2h hσ_pos.le
        _ = (2 : ℝ) ^ σ * (h : ℝ) ^ σ := Real.mul_rpow (by norm_num) hhpos.le
    have h1_le_hσ : 1 ≤ (h : ℝ) ^ σ := Real.one_le_rpow hhge1 hσ_pos.le
    calc (Mnet.volTag h t : ℝ)
        ≤ 2 * (Mnet.volDistinct w t : ℝ) + C₀ * (t : ℝ) * (2 ^ h : ℝ) * (h : ℝ) := hR
      _ ≤ 2 * ((t : ℝ) * (listBits w : ℝ) * (w : ℝ) ^ σ) +
            C₀ * (t : ℝ) * (2 ^ h : ℝ) * (h : ℝ) := by linarith
      _ = 8 * (t : ℝ) * (2 ^ h : ℝ) * (w : ℝ) * (w : ℝ) ^ σ +
            C₀ * (t : ℝ) * (2 ^ h : ℝ) * (h : ℝ) := by rw [hbits]; ring
      _ ≤ 8 * (t : ℝ) * (2 ^ h : ℝ) * (2 * (h : ℝ)) * ((2 : ℝ) ^ σ * (h : ℝ) ^ σ) +
            (C₀ * (h : ℝ) ^ σ) * (t : ℝ) * (2 ^ h : ℝ) * (h : ℝ) := by
          have h1 : 8 * (t : ℝ) * (2 ^ h : ℝ) * (w : ℝ) * (w : ℝ) ^ σ ≤
              8 * (t : ℝ) * (2 ^ h : ℝ) * (2 * (h : ℝ)) * ((2 : ℝ) ^ σ * (h : ℝ) ^ σ) := by
            have hww : (w : ℝ) * (w : ℝ) ^ σ ≤ (2 * (h : ℝ)) * ((2 : ℝ) ^ σ * (h : ℝ) ^ σ) :=
              mul_le_mul hw_le_2h hw_rpow (Real.rpow_nonneg (by positivity) σ) (by positivity)
            calc 8 * (t : ℝ) * (2 ^ h : ℝ) * (w : ℝ) * (w : ℝ) ^ σ
                = (8 * (t : ℝ) * (2 ^ h : ℝ)) * ((w : ℝ) * (w : ℝ) ^ σ) := by ring
              _ ≤ (8 * (t : ℝ) * (2 ^ h : ℝ)) * ((2 * (h : ℝ)) * ((2 : ℝ) ^ σ * (h : ℝ) ^ σ)) :=
                  mul_le_mul_of_nonneg_left hww (by positivity)
              _ = 8 * (t : ℝ) * (2 ^ h : ℝ) * (2 * (h : ℝ)) * ((2 : ℝ) ^ σ * (h : ℝ) ^ σ) := by ring
          have h2 : C₀ * (t : ℝ) * (2 ^ h : ℝ) * (h : ℝ) ≤
              (C₀ * (h : ℝ) ^ σ) * (t : ℝ) * (2 ^ h : ℝ) * (h : ℝ) := by
            have : C₀ ≤ C₀ * (h : ℝ) ^ σ := le_mul_of_one_le_right hC₀_nonneg h1_le_hσ
            have hnn : 0 ≤ (t : ℝ) * (2 ^ h : ℝ) * (h : ℝ) := by positivity
            nlinarith
          linarith
      _ = (B_const * (h : ℝ) ^ σ) * (t : ℝ) * (2 ^ h : ℝ) * (h : ℝ) := by
          dsimp only [B_const]; ring
  -- Step 2: Run L steps of oracle descent via `with_ports_descent_iter`.
  let ℓ : ℕ := h ^ b_nat
  have hℓ_pos : 1 ≤ ℓ := Nat.one_le_pow b_nat h hh1
  have hℓR_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hBtag_ge1 : 1 ≤ B_const * (h : ℝ) ^ σ :=
    hBconst_ge1.trans (le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hhge1 hσ_pos.le))
  have hiter := with_ports_descent_iter Mnet hVolGeExt hh1 ht1 ht2N (by omega)
    hσ_pos rfl hBconst_ge1 hCd_pos hCdesc_ge1 hCpoly_ge1 hTag_bound
    (hPoly ℓ hℓ_pos) (hSubmul ℓ ((2 ^ h) ^ 2) (Nat.one_le_pow 2 (2 ^ h) (by positivity)))
    hr_h.1 hr_h.2 hu_h hjs_h.2
    (fun j hj1 hs1 hs2 => hDesc_h ℓ j t (B_const * (h : ℝ) ^ σ) hℓ_pos hj1 ht1 ht2N hBtag_ge1
      hTag_bound hs1 hs2)
  -- Step 3: Evaluate at k = L and contradict `Import_oaP_ExactBatchLowerBound`!
  rcases hiter L le_rfl with ⟨jL, hjL_lb, hjL_ub, hxL_ub⟩
  have hjL1 : 1 ≤ jL := le_trans (Nat.one_le_pow 2 (2 ^ h) (by positivity)) hjL_lb
  have hjLR_pos : (0 : ℝ) < (jL : ℝ) := by exact_mod_cast (by omega : 0 < jL)
  have hjL_batch : (jL : ℝ) ≤ (2 : ℝ) ^ (((ℓ : ℕ) : ℝ) ^ ξ) := by
    refine hjL_ub.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hℓ_rpow : ((ℓ : ℕ) : ℝ) ^ ξ = (h : ℝ) ^ ((b_nat : ℝ) * ξ) := by
      dsimp only [ℓ]; push_cast
      rw [← Real.rpow_natCast, ← Real.rpow_mul hhpos.le]
    rw [hℓ_rpow]
    exact hjs_h.1
  have hBatchLB := hBatch_h jL hjL1 hjL_batch
  have hxL_le : (Mnet.volUniversal ℓ jL : ℝ) / ((jL : ℝ) * (ℓ : ℝ)) ≤ (ℓ : ℝ) ^ δ := by
    have hℓ_δ : (ℓ : ℝ) ^ δ = (h : ℝ) ^ ((b_nat : ℝ) * δ) := by
      dsimp only [ℓ]; push_cast
      rw [← Real.rpow_natCast, ← Real.rpow_mul hhpos.le]
    rw [hℓ_δ]
    have hterm1 : ((h : ℝ) ^ (-ε)) ^ L * (C_poly * (h : ℝ) ^ (b_nat * A₀)) ≤ 1 := by
      have heq : ((h : ℝ) ^ (-ε)) ^ L * (C_poly * (h : ℝ) ^ (b_nat * A₀)) =
          C_poly * (h : ℝ) ^ ((b_nat * A₀ : ℕ) : ℝ) * ((h : ℝ) ^ (-ε)) ^ L := by
        rw [Real.rpow_natCast]; ring
      rw [heq]; exact hfa_h
    calc (Mnet.volUniversal ℓ jL : ℝ) / ((jL : ℝ) * (ℓ : ℝ))
        ≤ ((h : ℝ) ^ (-ε)) ^ L * (C_poly * (h : ℝ) ^ (b_nat * A₀)) +
            2 * (h : ℝ) ^ (σ + ε / 2) := hxL_ub
      _ ≤ 1 + 2 * (h : ℝ) ^ (σ + ε / 2) := by linarith
      _ ≤ (h : ℝ) ^ ((b_nat : ℝ) * δ) := hfb_h
  have hvol_le : (Mnet.volUniversal ℓ jL : ℝ) ≤ (jL : ℝ) * (ℓ : ℝ) ^ (1 + δ) := by
    have h1 := (div_le_iff₀ (mul_pos hjLR_pos hℓR_pos)).mp hxL_le
    have hpow : (ℓ : ℝ) ^ (1 + δ) = (ℓ : ℝ) * (ℓ : ℝ) ^ δ := by
      rw [Real.rpow_add hℓR_pos, Real.rpow_one]
    rw [hpow]; linarith
  linarith

/-! ## Section 5: Complete Section 4 Case Split & Target 3 Explicit Constants -/

/-- **CONDITIONAL (on `Section4_TwoListTagReduction Mnet`, `Import_oaP_ProductTheorem C`,
`Import_oaP_GraphEntropyBound`, `Section4_RoutingMinimaxBridge C Mnet`,
`Import_oaG_OracleDescentWithSubstitution C Mnet a`, `Import_oaP_ExactBatchLowerBound C Mnet`,
and `hVolGeExt`) — Complete Section 4 Case Split**:
Proves `Theorem_2_2_Statement Mnet` for an abstract `(C, Mnet)` via the excluded-middle case
split on `ClassHasPorts C`. -/
theorem theorem_2_2_from_section4_chain
    (C : Set HadamardSpaceData) (Mnet : Section4NetworkModel)
    (hTwoList : Section4_TwoListTagReduction Mnet)
    (hProd : Import_oaP_ProductTheorem C)
    (hEnt : Import_oaP_GraphEntropyBound)
    (hBridge : Section4_RoutingMinimaxBridge C Mnet)
    {a : ℝ} (hDesc : Import_oaG_OracleDescentWithSubstitution C Mnet a)
    (hBatch : Import_oaP_ExactBatchLowerBound C Mnet)
    (hVolGeExt : ∀ ℓ j : ℕ, j * ℓ ≤ Mnet.volUniversal ℓ j) :
    Theorem_2_2_Statement Mnet := by
  by_cases hP : ClassHasPorts C
  · exact theorem_2_2_of_withExponent
      (theorem_2_2_with_ports C Mnet hP hTwoList hDesc hBatch hVolGeExt
        (half_pos hDesc.1) (half_lt_self hDesc.1))
  · exact theorem_2_2_of_withExponent
      (theorem_2_2_no_ports C Mnet hP hTwoList hProd hEnt hBridge
        (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1 / 2))

/-- **CONDITIONAL (on `¬ ClassHasPorts C`, `Section4_TwoListTagReduction Mnet`,
`Import_oaP_ProductTheorem C`, `Import_oaP_GraphEntropyBound`,
`Section4_RoutingMinimaxBridge C Mnet`) — Explicit Constant `1/3` in the No-Ports Branch**:
For any abstract `(C, Mnet)` satisfying those premises, proves
`Theorem_2_2_WithExponent Mnet (1 / 3)`. (Does not instantiate `C` or `Mnet` to `F_2`;
`σ(F_2) = 1/3` is NOT proved.) -/
theorem explicit_sigma_no_ports
    (C : Set HadamardSpaceData) (Mnet : Section4NetworkModel)
    (hNoPorts : ¬ ClassHasPorts C)
    (hTwoList : Section4_TwoListTagReduction Mnet)
    (hProd : Import_oaP_ProductTheorem C)
    (hEnt : Import_oaP_GraphEntropyBound)
    (hBridge : Section4_RoutingMinimaxBridge C Mnet) :
    Theorem_2_2_WithExponent Mnet (1 / 3) :=
  theorem_2_2_no_ports C Mnet hNoPorts hTwoList hProd hEnt hBridge
    (by norm_num) (by norm_num)

/-- **CONDITIONAL (on `Section4_TwoListTagReduction Mnet`, `Import_oaP_ProductTheorem C`,
`Import_oaP_GraphEntropyBound`, `Section4_RoutingMinimaxBridge C Mnet`,
`Import_oaG_OracleDescentWithSubstitution C Mnet a`, `Import_oaP_ExactBatchLowerBound C Mnet`,
and `hVolGeExt`) — Explicit Constant `min (a / 2) (1 / 3)` Across Both Branches**:
For any abstract `(C, Mnet)` satisfying all six named premises plus `hVolGeExt`, proves
`Theorem_2_2_WithExponent Mnet (min (a / 2) (1 / 3))`. (Does not instantiate `(C, Mnet)` to
`F_2`, and `a` itself is not given a concrete numerical lower bound here.) -/
theorem explicit_sigma_from_oracle_exponent
    (C : Set HadamardSpaceData) (Mnet : Section4NetworkModel)
    (hTwoList : Section4_TwoListTagReduction Mnet)
    (hProd : Import_oaP_ProductTheorem C)
    (hEnt : Import_oaP_GraphEntropyBound)
    (hBridge : Section4_RoutingMinimaxBridge C Mnet)
    {a : ℝ} (hDesc : Import_oaG_OracleDescentWithSubstitution C Mnet a)
    (hBatch : Import_oaP_ExactBatchLowerBound C Mnet)
    (hVolGeExt : ∀ ℓ j : ℕ, j * ℓ ≤ Mnet.volUniversal ℓ j) :
    Theorem_2_2_WithExponent Mnet (min (a / 2) (1 / 3)) := by
  have hσ_pos : 0 < min (a / 2) (1 / 3) := lt_min (half_pos hDesc.1) (by norm_num)
  by_cases hP : ClassHasPorts C
  · have hσ_lt_a : min (a / 2) (1 / 3) < a :=
      lt_of_le_of_lt (min_le_left _ _) (half_lt_self hDesc.1)
    exact theorem_2_2_with_ports C Mnet hP hTwoList hDesc hBatch hVolGeExt hσ_pos hσ_lt_a
  · have hσ_lt_half : min (a / 2) (1 / 3) < 1 / 2 :=
      lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    exact theorem_2_2_no_ports C Mnet hP hTwoList hProd hEnt hBridge hσ_pos hσ_lt_half

/-! ## Section 6: Target 4 — Formal Barrier for the Lemma 4.1 `Ω(r √(log q))` Gap -/

/-- **TARGET 4 (Exact `L^2 → L^1` Square-Root Barrier for Lemma 4.1)**:
Consider the abstract inequality system used in the proof of Lemma 4.1 (`list.tex` lines 74,
88, 110–116) for any disjoint edge and demand supports:
1. Edge `L^2` normalization: `E_α[D] ≤ 1`.
2. Minimax `L^2` demand floor: `∀ ν ≤ 2μ, E_ν[D] ≥ B` (where `B = c * log q`).
3. Price `L^1` inequality: `r * E_μ[√D] ≤ m * E_α[√D]`.

Then the constant-scale profile (`D = B` on demand pairs, `D = 1` on edges) satisfies (1) and (2)
with **exact equality**, and forces ONLY `m ≥ r * √B = r * √(c * log q)`!
Hence no refinement of the Markov/minimax/Cauchy-Schwarz step inside Section 4.2's `L^2`-entropy
to `L^1`-price bridge can improve `Ω(r √(log q))` toward `Ω(r log q)`. -/
theorem lemma_4_1_l2_to_l1_barrier {ι : Type*} [Fintype ι]
    (μ α : FinitePairLaw ι) (hdisj : ∀ p, μ.prob p = 0 ∨ α.prob p = 0)
    {r : ℕ} {B : ℝ} (hB_nonneg : 0 ≤ B) :
    let D : ι × ι → ℝ := fun p => if μ.prob p = 0 then 1 else B
    (∀ p, 0 ≤ D p) ∧
    α.expect D = 1 ∧
    (∀ ν : FinitePairLaw ι, (∀ p, ν.prob p ≤ 2 * μ.prob p) → ν.expect D = B) ∧
    (r : ℝ) * μ.expect (fun p => Real.sqrt (D p)) / α.expect (fun p => Real.sqrt (D p)) =
      (r : ℝ) * Real.sqrt B := by
  intro D
  have hD_nn : ∀ p, 0 ≤ D p := fun p => by dsimp only [D]; split_ifs <;> linarith
  have hαD : α.expect D = 1 := by
    unfold FinitePairLaw.expect
    calc ∑ p : ι × ι, α.prob p * D p
        = ∑ p : ι × ι, α.prob p := by
          refine Finset.sum_congr rfl (fun p _ => ?_)
          rcases hdisj p with hμ0 | hα0
          · dsimp only [D]; simp [hμ0]
          · simp [hα0]
      _ = 1 := α.prob_sum_one
  have hαsqrt : α.expect (fun p => Real.sqrt (D p)) = 1 := by
    unfold FinitePairLaw.expect
    calc ∑ p : ι × ι, α.prob p * Real.sqrt (D p)
        = ∑ p : ι × ι, α.prob p := by
          refine Finset.sum_congr rfl (fun p _ => ?_)
          rcases hdisj p with hμ0 | hα0
          · dsimp only [D]; simp [hμ0]
          · simp [hα0]
      _ = 1 := α.prob_sum_one
  have hμsqrt : μ.expect (fun p => Real.sqrt (D p)) = Real.sqrt B := by
    unfold FinitePairLaw.expect
    calc ∑ p : ι × ι, μ.prob p * Real.sqrt (D p)
        = ∑ p : ι × ι, μ.prob p * Real.sqrt B := by
          refine Finset.sum_congr rfl (fun p _ => ?_)
          dsimp only [D]
          by_cases hμ0 : μ.prob p = 0
          · simp [hμ0]
          · simp [hμ0]
      _ = (∑ p : ι × ι, μ.prob p) * Real.sqrt B := (Finset.sum_mul ..).symm
      _ = Real.sqrt B := by rw [μ.prob_sum_one, one_mul]
  refine ⟨hD_nn, hαD, fun ν hdom => ?_, ?_⟩
  · unfold FinitePairLaw.expect
    calc ∑ p : ι × ι, ν.prob p * D p
        = ∑ p : ι × ι, ν.prob p * B := by
          refine Finset.sum_congr rfl (fun p _ => ?_)
          dsimp only [D]
          by_cases hμ0 : μ.prob p = 0
          · have hν0 : ν.prob p = 0 := le_antisymm (by linarith [hdom p]) (ν.prob_nonneg p)
            simp [hν0]
          · simp [hμ0]
      _ = (∑ p : ι × ι, ν.prob p) * B := (Finset.sum_mul ..).symm
      _ = B := by rw [ν.prob_sum_one, one_mul]
  · rw [hμsqrt, hαsqrt, div_one]

/-- Strictly widening gap between `√(log q)` and `log q`: for every `q > e`, `√(log q) < log q`
(and the ratio `√(log q) / log q = 1 / √(log q)` tends to `0`). -/
theorem sqrt_log_lt_log {q : ℝ} (hq : Real.exp 1 < q) :
    Real.sqrt (Real.log q) < Real.log q := by
  have h1 : 1 < Real.log q := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hq
  have hsq : Real.sqrt (Real.log q) ^ 2 = Real.log q := Real.sq_sqrt (by linarith)
  nlinarith [Real.sqrt_nonneg (Real.log q)]

end Unification.OpenAI94
