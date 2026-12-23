import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Unification.OmegaBridge
import Unification.OmegaUpper
import Unification.OpenAI94.ElementDistinctness

/-!
# Matrix multiplication candidates

These open propositions include a conditional gate-count abstraction for the square case
and an ordinary-rank version of the rectangular bound (`triRank`).

The following formulations correspond to entries in the census `docs/OPENAI_94_CENSUS.md`, which is in
this repository at the tag `before-slimming-2026-12-23`.

- **D2** proposes a fixed-topology routing lower bound `Ω(r √(log q))` for `q ≥ 2` under
  the no-ports assumption. For `r ≥ 2` the `r` cyclic shifts give a `UniformDestDist r r`.
- **D3** proposes `separatedOmega F = 9/4` over every field and the lower bound over
  finite fields.
- **D4** proposes separated rank at least `n^(9/4)` and asymptotic rank equal to `n^(9/4)`
  for `n ≥ 2`. The gate count is at least `⌈n^(9/4) / 2⌉` conditional on
  `separatedRank F n ≤ 2 * nonscalarGates` over `F`.
- **D5** concerns the tight-tensor prediction for matrix multiplication. The module proves
  tightness using the integer weights `(i - B j, B j - B^2 k, B^2 k - i)` with `B = n + 1`
  and deduces a refutation of the prediction from D4.
- **D6** proposes the ordinary tensor rank floor `max {ab, bc, ca, (abc)^(3/4)}` and
  dual exponent bounds `1/2 ≤ α_F ≤ 2/3`. The geometric border rank and asymptotic rank
  versions in the census remain outside this formulation.
- **D7** states a tripod bound and propagation of exact contact from one finite positive
  triple for classes selected by supplied predicates. The numerical reduction proves that
  `sharedRate = 1`, `tripodFloor ≤ 1` and `wireLoad 1 1 1 = 9/4` force all arms to equal
  `3/8` and all wire lengths to equal `3/4`. Interpreting the data as a maximizing spectral
  point requires an external connection to tensor valuation.
-/

namespace Unification.OpenAI94

open scoped BigOperators
open Unification.OmegaBridge
open Unification.OmegaUpper
open Vendor.PaperLib.PiTensorProduct

/-! ## Section 1: Candidate D2 — Lemma 4.1 (Uniform Destinations, Conditional on No Ports) -/

/-- A fixed trivalent graph topology with `r` input exterior bits and `r` output exterior bits
(`2 * r` exterior bits in total), leaving the vertex tables free to vary with the permutation. -/
structure FixedTrivalentTopology (r : ℕ) where
  Vert : Type
  [finVert : Fintype Vert]
  [decVert : DecidableEq Vert]
  Wire : Type
  [finWire : Fintype Wire]
  [decWire : DecidableEq Wire]
  arity : Vert → Fin 4
  wiring : (Σ v : Vert, Fin (arity v).val) ≃ (Fin r ⊕ Fin r) ⊕ (Wire × Bool)

attribute [instance] FixedTrivalentTopology.finVert FixedTrivalentTopology.decVert
  FixedTrivalentTopology.finWire FixedTrivalentTopology.decWire

namespace FixedTrivalentTopology

/-- Number of vertices plus exterior bits of the fixed topology. -/
def size {r : ℕ} (G : FixedTrivalentTopology r) : ℕ :=
  Fintype.card G.Vert + 2 * r

/-- Instantiate a fixed topology with concrete vertex tables over `k` to obtain a paired
trivalent network on `2 * r` exterior bits (first `r` inputs, next `r` outputs). -/
def instantiate {k : Type*} {r : ℕ} (G : FixedTrivalentTopology r)
    (tbl : (v : G.Vert) → (Fin (G.arity v).val → Bool) → k) :
    TrivalentNet k (r + r) where
  Vert := G.Vert
  Wire := G.Wire
  arity := G.arity
  wiring := G.wiring.trans (Equiv.sumCongr finSumFinEquiv (Equiv.refl _))
  table := tbl

/-- The `r`-wire permutation tensor over `k` joining input bit `i` to output bit `π i`. -/
def permWireTensor (k : Type*) [CommRing k] {r : ℕ} (π : Equiv.Perm (Fin r))
    (x : Fin (r + r) → Bool) : k :=
  if ∀ i : Fin r, x (Fin.castAdd r i) = x (Fin.natAdd r (π i)) then 1 else 0

/-- There exists a choice of vertex tables over `k` on topology `G` realizing the `r` independent
identity wires `i ↦ π i`. -/
def RealizesPerm (k : Type*) [CommRing k] {r : ℕ}
    (G : FixedTrivalentTopology r) (π : Equiv.Perm (Fin r)) : Prop :=
  ∃ tbl : (v : G.Vert) → (Fin (G.arity v).val → Bool) → k,
    (G.instantiate tbl).Represents (permWireTensor k π)

end FixedTrivalentTopology

/-- A finitely supported probability distribution on permutations of `Fin r` such that each
input `i : Fin r` has a uniform destination on a subset `dest i` of cardinality `q`.
Lemma 4.1 separately assumes `q ≥ 2`. -/
structure UniformDestDist (r q : ℕ) where
  /-- Real probability weight of each permutation. -/
  prob : Equiv.Perm (Fin r) → ℝ
  prob_nonneg : ∀ π, 0 ≤ prob π
  prob_sum_one : ∑ π : Equiv.Perm (Fin r), prob π = 1
  /-- Destination set of each input `i`, of cardinality `q`. -/
  dest : Fin r → Finset (Fin r)
  dest_card : ∀ i, (dest i).card = q
  /-- Uniformity of destination for each input `i`. -/
  uniform_dest : ∀ i j : Fin r,
    ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin r) => π i = j), prob π =
      if j ∈ dest i then (1 : ℝ) / (q : ℝ) else 0

/-- Cyclic shift by `s` on `Fin r` (for `r ≥ 1`). -/
def cyclicShift {r : ℕ} (hr : 0 < r) (s : Fin r) : Equiv.Perm (Fin r) where
  toFun i := ⟨(i.val + s.val) % r, Nat.mod_lt _ hr⟩
  invFun j := ⟨(j.val + (r - s.val)) % r, Nat.mod_lt _ hr⟩
  left_inv i := by
    apply Fin.ext
    dsimp only
    have hi := i.isLt
    have hs := s.isLt
    have h1 : ((i.val + s.val) % r + (r - s.val)) % r =
        ((i.val + s.val) + (r - s.val)) % r := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : i.val + s.val + (r - s.val) = i.val + r := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  right_inv j := by
    apply Fin.ext
    dsimp only
    have hj := j.isLt
    have hs := s.isLt
    have h1 : ((j.val + (r - s.val)) % r + s.val) % r =
        ((j.val + (r - s.val)) + s.val) % r := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : j.val + (r - s.val) + s.val = j.val + r := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

theorem cyclicShift_injective {r : ℕ} (hr : 0 < r) :
    Function.Injective (cyclicShift hr) := by
  intro s₁ s₂ hEq
  have h0 := congrArg (fun π : Equiv.Perm (Fin r) => (π ⟨0, hr⟩).val) hEq
  simp only [cyclicShift, Equiv.coe_fn_mk, zero_add, Nat.mod_eq_of_lt s₁.isLt,
    Nat.mod_eq_of_lt s₂.isLt] at h0
  exact Fin.ext h0

/-- For `r ≥ 2`, the uniform distribution over the cyclic shifts forms a `UniformDestDist r r`
with support size `r`, strictly below `r!` for `r ≥ 3`. -/
noncomputable def cyclicShiftDist {r : ℕ} (hr : 2 ≤ r) : UniformDestDist r r := by
  have hr0 : 0 < r := by omega
  let shifts : Finset (Equiv.Perm (Fin r)) := Finset.univ.image (cyclicShift hr0)
  have hcard_shifts : shifts.card = r := by
    rw [Finset.card_image_of_injective _ (cyclicShift_injective hr0), Finset.card_fin]
  refine
    { prob := fun π => if π ∈ shifts then (1 : ℝ) / (r : ℝ) else 0
      prob_nonneg := fun π => by
        split_ifs
        · positivity
        · exact le_refl 0
      prob_sum_one := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hcard_shifts, nsmul_eq_mul]
        have hrR : (r : ℝ) ≠ 0 := by positivity
        field_simp [hrR]
      dest := fun _ => Finset.univ
      dest_card := fun _ => Finset.card_fin r
      uniform_dest := fun i j => ?_ }
  simp only [Finset.mem_univ, ↓reduceIte]
  let s₀ : Fin r := ⟨(j.val + (r - i.val)) % r, Nat.mod_lt _ hr0⟩
  have hs₀_apply : cyclicShift hr0 s₀ i = j := by
    apply Fin.ext
    change (i.val + (j.val + (r - i.val)) % r) % r = j.val
    have hi := i.isLt
    have hj := j.isLt
    have h1 : (i.val + (j.val + (r - i.val)) % r) % r =
        (i.val + (j.val + (r - i.val))) % r := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : i.val + (j.val + (r - i.val)) = j.val + r := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  rw [Finset.sum_eq_single (cyclicShift hr0 s₀)]
  · have hmem : cyclicShift hr0 s₀ ∈ shifts := Finset.mem_image_of_mem _ (Finset.mem_univ s₀)
    simp [hmem]
  · intro π hπ hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    split_ifs with hmem
    · exfalso
      rcases Finset.mem_image.mp hmem with ⟨s, _, rfl⟩
      apply hne
      congr 1
      apply Fin.ext
      have hi := i.isLt
      have hs := s.isLt
      have hs₀ := s₀.isLt
      have hval : (i.val + s.val) % r = j.val := congrArg Fin.val hπ
      have hval0 : (i.val + s₀.val) % r = j.val := congrArg Fin.val hs₀_apply
      have hdiff : ((i.val + s.val) % r + (r - i.val)) % r =
          ((i.val + s₀.val) % r + (r - i.val)) % r := by rw [hval, hval0]
      have hsimp : ∀ a : ℕ, a < r → ((i.val + a) % r + (r - i.val)) % r = a := by
        intro a ha
        have ha1 : ((i.val + a) % r + (r - i.val)) % r = (i.val + a + (r - i.val)) % r := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [ha1]
        have ha2 : i.val + a + (r - i.val) = a + r := by omega
        rw [ha2, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
      rw [hsimp s.val hs, hsimp s₀.val hs₀] at hdiff
      exact hdiff
    · rfl
  · intro hnotmem
    exfalso
    apply hnotmem
    simp [hs₀_apply]

/-- **OPEN STATEMENT (CANDIDATE D2 — CONDITIONAL ON "NO PORTS")** — OpenAI (24 Nov 2026),
*The matrix multiplication exponent is nine fourths*, **Lemma 4.1 (`lem:uniform-demand`,
Section 4.2 p. 13)**.

Explicitly parameterized by `fieldHasNoPorts : Prop` (the preprint splits on whether `k` has
ports and does not prove that any concrete field lacks ports). Under `fieldHasNoPorts`, there is
a constant `c > 0` such that any fixed trivalent topology on `r` input and `r` output bits
realizing every permutation in the support of a `UniformDestDist r q` (`q ≥ 2`) has size at
least `c * r * √(log q)`.

Status in this repository: **open** (statement only; conditional on `fieldHasNoPorts`, unrefereed,
and depends on `[oaP]`'s product theorem and graph entropy bound). -/
def Lemma_4_1_UniformDestinations (k : Type*) [Field k] (fieldHasNoPorts : Prop) : Prop :=
  fieldHasNoPorts →
    ∃ c : ℝ, 0 < c ∧ ∀ (r q : ℕ), 2 ≤ q →
      ∀ (μ : UniformDestDist r q) (G : FixedTrivalentTopology r),
        (∀ π : Equiv.Perm (Fin r), 0 < μ.prob π → G.RealizesPerm k π) →
        c * (r : ℝ) * Real.sqrt (Real.log (q : ℝ)) ≤ (G.size : ℝ)

/-! ## Section 2: Candidates D3 & D4 — Theorem 1.1, Proposition 2.3, and Corollary 1.2 -/

/-- **OPEN STATEMENT (CANDIDATE D3 — HEADLINE)** — OpenAI (24 Nov 2026), **Theorem 1.1
(`thm:square`, Section 1 p. 1)**: over every field `F`, `ω_F = 9/4` (stated via our spine's
`Unification.OmegaUpper.separatedOmega`, which equals `matMulExp F` by
`matMulExp_eq_separatedOmega`).

Status in this repository: **open** (statement only; the upper half `≤ 9/4` in characteristic 0
is proved unconditionally in `Unification.OmegaUpper`, while the lower bound `≥ 9/4` remains an
external unrefereed claim). -/
def Theorem_1_1_SquareExponentNineFourths : Prop :=
  ∀ (F : Type) [Field F], separatedOmega F = (9 : ℝ) / 4

/-- **OPEN STATEMENT (CANDIDATE D3 — FINITE-FIELD CORE)** — OpenAI (24 Nov 2026),
**Proposition 2.3 (`prop:finitefield`, Section 2.2 p. 8)**: over every finite field `k`,
`ω_k ≥ 9/4`. -/
def Proposition_2_3_FiniteFieldLowerBound : Prop :=
  ∀ (k : Type) [Field k] [Fintype k], (9 : ℝ) / 4 ≤ separatedOmega k

theorem theorem_1_1_implies_prop_2_3
    (h : Theorem_1_1_SquareExponentNineFourths) :
    Proposition_2_3_FiniteFieldLowerBound := by
  intro k _ _
  rw [h k]

theorem theorem_1_1_implies_omega_gt_two
    (h : Theorem_1_1_SquareExponentNineFourths) (F : Type) [Field F] :
    (2 : ℝ) < separatedOmega F := by
  rw [h F]
  norm_num

/-- Asymptotic tensor rank `R̃_F(T_n) = inf_{j ≥ 1} (rank_F(T_{n^j}))^(1/j)` of the `n × n`
matrix multiplication tensor over `F`. -/
noncomputable def asymptoticMatMulRank (F : Type*) [Field F] (n : ℕ) : ℝ :=
  ⨅ j : {j : ℕ // 1 ≤ j}, (Whole.separatedRank F (n ^ j.val) : ℝ) ^ (1 / (j.val : ℝ))

/-- Conditional gate-count abstraction for square matrix multiplication. The record stores
a nonscalar gate count and assumes a rank bound over `F`. It has no circuit semantics and
does not derive the bound for circuits with division. -/
structure FormalMatMulCircuit (F : Type*) [Field F] (n : ℕ) where
  nonscalarGates : ℕ
  /-- Assumed upper bound on separated rank over the given field `F`. -/
  bilinearized_rank_le : Whole.separatedRank F n ≤ 2 * nonscalarGates

/-- **Open statement D4.** For every field `F` and `n ≥ 2`, the separated rank of `T_n` is
at least `n^(9/4)` and its asymptotic rank equals `n^(9/4)`. Every gate count satisfying
`separatedRank F n ≤ 2 * nonscalarGates` is then at least `⌈n^(9/4) / 2⌉`. -/
def Corollary_1_2_FiniteRankAndAsymptoticRank : Prop :=
  ∀ (F : Type) [Field F] (n : ℕ), 2 ≤ n →
    (n : ℝ) ^ ((9 : ℝ) / 4) ≤ (Whole.separatedRank F n : ℝ) ∧
    asymptoticMatMulRank F n = (n : ℝ) ^ ((9 : ℝ) / 4) ∧
    ∀ C : FormalMatMulCircuit F n,
      (n : ℝ) ^ ((9 : ℝ) / 4) / 2 ≤ (C.nonscalarGates : ℝ)

/-- Sanity lemma: Theorem 1.1 implies the finite-`n` exact rank floor `n^(9/4) ≤ separatedRank F n`
for every `n ≥ 1` (using `Unification.OmegaUpper.rpow_separatedOmega_le_separatedRank`). -/
theorem theorem_1_1_implies_finite_separatedRank_ge
    (h : Theorem_1_1_SquareExponentNineFourths) (F : Type) [Field F] {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ ((9 : ℝ) / 4) ≤ (Whole.separatedRank F n : ℝ) := by
  have hlo := rpow_separatedOmega_le_separatedRank F hn
  rwa [h F] at hlo

/-! ## Section 3: Candidate D5 — Section 2.4 Refutation of Strassen's Tight-Tensor Conjecture -/

/-- A 3-tensor `T : α → β → γ → F` has **tight support** (Strassen 1994, Def. / Conj. 5.3;
OpenAI preprint Section 2.4 p. 10) if each factor admits an injective integer weight function
whose three weights sum to `0` on every nonzero entry `(a, b, c)`. -/
def IsTightThreeTensor {F α β γ : Type*} [Zero F] (T : α → β → γ → F) : Prop :=
  ∃ (w₁ : α → ℤ) (w₂ : β → ℤ) (w₃ : γ → ℤ),
    Function.Injective w₁ ∧ Function.Injective w₂ ∧ Function.Injective w₃ ∧
    ∀ a b c, T a b c ≠ 0 → w₁ a + w₂ b + w₃ c = 0

/-- **PROVED SANITY LEMMA** (OpenAI preprint Section 2.4, p. 10): for every `n ≥ 1` and every
ring `F`, the square matrix multiplication tensor `T_n` is tight, witnessed by the explicit
weights `i - B*j`, `B*j - B^2*k`, `B^2*k - i` with `B = n + 1`. -/
theorem matMulTensor_isTight (F : Type*) [Semiring F] (n : ℕ) :
    IsTightThreeTensor (fun (a b c : Fin n × Fin n) => matMulTensor F n n n (a, b, c)) := by
  let B : ℤ := (n : ℤ) + 1
  refine ⟨fun a => (a.1.val : ℤ) - B * (a.2.val : ℤ),
          fun b => B * (b.1.val : ℤ) - B ^ 2 * (b.2.val : ℤ),
          fun c => B ^ 2 * (c.1.val : ℤ) - (c.2.val : ℤ),
          ?_, ?_, ?_, ?_⟩
  · intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq
    dsimp only at hEq
    have hi1 : (0 : ℤ) ≤ i₁.val ∧ (i₁.val : ℤ) < B := ⟨by positivity, by omega⟩
    have hi2 : (0 : ℤ) ≤ i₂.val ∧ (i₂.val : ℤ) < B := ⟨by positivity, by omega⟩
    have hdiff : (i₁.val : ℤ) - (i₂.val : ℤ) = B * ((j₁.val : ℤ) - (j₂.val : ℤ)) := by linarith
    have hj : (j₁.val : ℤ) = (j₂.val : ℤ) := by nlinarith
    have hi : (i₁.val : ℤ) = (i₂.val : ℤ) := by rw [hj] at hdiff; linarith
    exact Prod.ext (Fin.ext (by exact_mod_cast hi)) (Fin.ext (by exact_mod_cast hj))
  · intro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ hEq
    dsimp only at hEq
    have hB : (0 : ℤ) < B := by omega
    have hcancel : (j₁.val : ℤ) - B * (k₁.val : ℤ) = (j₂.val : ℤ) - B * (k₂.val : ℤ) := by
      nlinarith
    have hj1 : (0 : ℤ) ≤ j₁.val ∧ (j₁.val : ℤ) < B := ⟨by positivity, by omega⟩
    have hj2 : (0 : ℤ) ≤ j₂.val ∧ (j₂.val : ℤ) < B := ⟨by positivity, by omega⟩
    have hk : (k₁.val : ℤ) = (k₂.val : ℤ) := by nlinarith
    have hj : (j₁.val : ℤ) = (j₂.val : ℤ) := by rw [hk] at hcancel; linarith
    exact Prod.ext (Fin.ext (by exact_mod_cast hj)) (Fin.ext (by exact_mod_cast hk))
  · intro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ hEq
    dsimp only at hEq
    have hB1 : (1 : ℤ) ≤ B := by omega
    have hi1B : (i₁.val : ℤ) < B := by omega
    have hi2B : (i₂.val : ℤ) < B := by omega
    have hi1 : (0 : ℤ) ≤ i₁.val ∧ (i₁.val : ℤ) < B ^ 2 := ⟨by positivity, by nlinarith⟩
    have hi2 : (0 : ℤ) ≤ i₂.val ∧ (i₂.val : ℤ) < B ^ 2 := ⟨by positivity, by nlinarith⟩
    have hk : (k₁.val : ℤ) = (k₂.val : ℤ) := by nlinarith
    have hi : (i₁.val : ℤ) = (i₂.val : ℤ) := by rw [hk] at hEq; linarith
    exact Prod.ext (Fin.ext (by exact_mod_cast hk)) (Fin.ext (by exact_mod_cast hi))
  · intro ⟨i, j⟩ ⟨j', k⟩ ⟨k', i'⟩ hne
    simp only [matMulTensor_apply] at hne
    split_ifs at hne with hcond
    · rcases hcond with ⟨rfl, rfl, rfl⟩
      ring
    · exact absurd rfl hne

/-- The specialization of Strassen's 1994 tight-tensor conjecture (`[Strassen1994, Conj. 5.3]`)
to the tight matrix-multiplication tensors `T_n` (whose maximum one-factor flattening rank is
`n^2`, proved in `Whole/CutsVsWhole.lean`): it predicts `R̃_F(T_n) = n^2`. -/
def StrassenTightTensorPredictionOnMatMul : Prop :=
  ∀ (F : Type) [Field F] (n : ℕ), 2 ≤ n →
    IsTightThreeTensor (fun (a b c : Fin n × Fin n) => matMulTensor F n n n (a, b, c)) →
    asymptoticMatMulRank F n = ((n : ℝ) ^ 2)

/-- **OPEN STATEMENT (CANDIDATE D5)** — OpenAI (24 Nov 2026), Section 2.4 p. 10: refutation of
Strassen's 1994 tight-tensor conjecture. -/
def Section_2_4_StrassenTightTensorRefutation : Prop :=
  ¬ StrassenTightTensorPredictionOnMatMul

/-- **PROVED REDUCTION:** Corollary 1.2 (evaluated at `F = ℚ`, `n = 2`) formally refutes
Strassen's tight-tensor prediction because `2^(9/4) > 4 = 2^2`. -/
theorem corollary_1_2_refutes_strassen_tight_conjecture
    (h12 : Corollary_1_2_FiniteRankAndAsymptoticRank) :
    Section_2_4_StrassenTightTensorRefutation := by
  intro hStrassen
  have h1 := (h12 ℚ 2 (le_refl 2)).2.1
  have h2 := hStrassen ℚ 2 (le_refl 2) (matMulTensor_isTight ℚ 2)
  have hEq : (2 : ℝ) ^ ((9 : ℝ) / 4) = (2 : ℝ) ^ (2 : ℕ) := h1.symm.trans h2
  have hlt : (2 : ℝ) ^ (2 : ℝ) < (2 : ℝ) ^ ((9 : ℝ) / 4) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have h2cast : (2 : ℝ) ^ (2 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  linarith

/-! ## Section 4: Candidate D6 — Corollary 1.3 (Rectangular Bounds and Dual Exponent `α_F`) -/

/-- Admissible rectangular matrix multiplication exponent `ω(F; 1, β, 1) ≤ 2`: multiplying an
`n × ⌊n^β⌋` matrix by a `⌊n^β⌋ × n` matrix has bilinear rank `O_ε(n^(2 + ε))` for every `ε > 0`. -/
def IsQuadraticRectangularBeta (F : Type*) [Field F] (β : ℝ) : Prop :=
  0 ≤ β ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    (triRank F (matMulTensor F n (Nat.floor ((n : ℝ) ^ β)) n) : ℝ) ≤
      C * (n : ℝ) ^ (2 + ε)

/-- Dual matrix multiplication exponent `α_F = sup { β ≥ 0 | ω(F; 1, β, 1) = 2 }`. -/
noncomputable def dualExponent (F : Type*) [Field F] : ℝ :=
  sSup {β : ℝ | IsQuadraticRectangularBeta F β}

/-- **Open statement D6, ordinary-rank version.** For every field `F` and positive
`a, b, c`, the ordinary tensor rank `triRank` of `T_{a,b,c}` is at least
`max {ab, bc, ca, (abc)^(3/4)}`. The dual exponent satisfies `1/2 ≤ α_F ≤ 2/3`.
The rectangular bound here makes no claim about geometric border rank or asymptotic rank. -/
def Corollary_1_3_RectangularAndDualExponent : Prop :=
  (∀ (F : Type) [Field F] (a b c : ℕ), 1 ≤ a → 1 ≤ b → 1 ≤ c →
    max (max ((a * b : ℕ) : ℝ) ((b * c : ℕ) : ℝ))
      (max ((c * a : ℕ) : ℝ) (((a * b * c : ℕ) : ℝ) ^ ((3 : ℝ) / 4))) ≤
        (triRank F (matMulTensor F a b c) : ℝ)) ∧
  (∀ (F : Type) [Field F], (1 : ℝ) / 2 ≤ dualExponent F ∧ dualExponent F ≤ (2 : ℝ) / 3)

/-- Sanity lemma (algebraic core of `α_F ≤ 2/3` in Section 2.4 p. 10):
`(3/4) * (2 + β) ≤ 2 ↔ β ≤ 2/3`. -/
theorem three_fourths_rect_exp_le_two_iff (β : ℝ) :
    ((3 : ℝ) / 4) * (2 + β) ≤ 2 ↔ β ≤ (2 : ℝ) / 3 := by
  constructor <;> intro h <;> linarith

/-! ## Section 5: Candidate D7 — Proposition 8.1 (Tripod Principle) & Corollary 11.1 -/

/-- Four nonnegative real numbers representing three arm lengths and a shared rate.
Pairwise sums of arm lengths are called wire lengths. Any spectral interpretation is
external to this record, which encodes neither a field nor a tensor evaluation. -/
structure ThreeSiteSpectralData where
  a₁ : ℝ
  a₂ : ℝ
  a₃ : ℝ
  ha₁ : 0 ≤ a₁
  ha₂ : 0 ≤ a₂
  ha₃ : 0 ≤ a₃
  sharedRate : ℝ
  hShared : 0 ≤ sharedRate

/-- Effective tripod floor `D_*(a₁, a₂, a₃)` handling the zero-arm convention of Proposition 8.1
(`0` reciprocal correction when any `aᵢ = 0`, and `OmegaBridge.dStar` when all `aᵢ > 0`). -/
noncomputable def tripodFloor (a₁ a₂ a₃ : ℝ) : ℝ :=
  if a₁ = 0 ∨ a₂ = 0 ∨ a₃ = 0 then a₁ + a₂ + a₃
  else dStar a₁ a₂ a₃

theorem tripodFloor_eq_dStar {a₁ a₂ a₃ : ℝ} (h1 : 0 < a₁) (h2 : 0 < a₂) (h3 : 0 < a₃) :
    tripodFloor a₁ a₂ a₃ = dStar a₁ a₂ a₃ := by
  unfold tripodFloor
  rw [ite_eq_right]
  push Not
  exact ⟨h1.ne', h2.ne', h3.ne'⟩

/-- A rate function homogeneous under positive scaling of positive arm triples and
bounded below there by `dStar`. -/
structure HomogeneousTripodRates where
  rate : ℝ → ℝ → ℝ → ℝ
  homogeneous : ∀ {t a₁ a₂ a₃ : ℝ}, 0 < t → 0 < a₁ → 0 < a₂ → 0 < a₃ →
    rate (t * a₁) (t * a₂) (t * a₃) = t * rate a₁ a₂ a₃
  floor_le : ∀ {a₁ a₂ a₃ : ℝ}, 0 < a₁ → 0 < a₂ → 0 < a₃ →
    dStar a₁ a₂ a₃ ≤ rate a₁ a₂ a₃

/-- **Open tripod principle (D7).** The two predicates are unrestricted parameters.
A spectral interpretation requires an external choice of the classes they select.

1. Each selected datum satisfies `tripodFloor a₁ a₂ a₃ ≤ sharedRate`.
2. For each selected homogeneous rate, exact equality with `dStar` at one finite triple
   of strictly positive arm lengths implies equality at every positive triple. -/
def Proposition_8_1_TripodPrinciple
    (IsSpectralThreeSite : ThreeSiteSpectralData → Prop)
    (IsSpectralHomogeneousTripod : HomogeneousTripodRates → Prop) : Prop :=
  (∀ S : ThreeSiteSpectralData, IsSpectralThreeSite S →
    tripodFloor S.a₁ S.a₂ S.a₃ ≤ S.sharedRate) ∧
  (∀ T : HomogeneousTripodRates, IsSpectralHomogeneousTripod T →
    (∃ a₁ a₂ a₃ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧ T.rate a₁ a₂ a₃ = dStar a₁ a₂ a₃) →
    ∀ b₁ b₂ b₃ : ℝ, 0 < b₁ → 0 < b₂ → 0 < b₃ → T.rate b₁ b₂ b₃ = dStar b₁ b₂ b₃)

/-- **Open wire-length statement (D7).** The class selected by the supplied predicate
contains a datum with `sharedRate = 1` and `wireLoad 1 1 1 = 9/4`. Every such datum in
the class has all three pairwise arm sums equal to `3/4`. -/
def Corollary_11_1_ExtremalWireLengths
    (IsSpectralThreeSite : ThreeSiteSpectralData → Prop) : Prop :=
  (∃ S : ThreeSiteSpectralData, IsSpectralThreeSite S ∧ S.sharedRate = 1 ∧
    wireLoad 1 1 1 S.a₁ S.a₂ S.a₃ = (9 : ℝ) / 4) ∧
  (∀ S : ThreeSiteSpectralData, IsSpectralThreeSite S → S.sharedRate = 1 →
    wireLoad 1 1 1 S.a₁ S.a₂ S.a₃ = (9 : ℝ) / 4 →
    S.a₁ + S.a₂ = (3 : ℝ) / 4 ∧ S.a₂ + S.a₃ = (3 : ℝ) / 4 ∧ S.a₃ + S.a₁ = (3 : ℝ) / 4)

/-- With `sharedRate = 1`, `tripodFloor ≤ 1` and `wireLoad 1 1 1 = 9/4`, each arm has
length `3/8` and each wire has length `3/4`. Interpreting these lengths as prices at
a maximizing spectral point requires a tensor valuation and a maximization argument,
both external to this numerical implication. -/
theorem tripod_bound_pins_extremal_wire_lengths (S : ThreeSiteSpectralData)
    (hScale : S.sharedRate = 1)
    (hTripod : tripodFloor S.a₁ S.a₂ S.a₃ ≤ S.sharedRate)
    (hMax : wireLoad 1 1 1 S.a₁ S.a₂ S.a₃ = (9 : ℝ) / 4) :
    S.a₁ = 3 / 8 ∧ S.a₂ = 3 / 8 ∧ S.a₃ = 3 / 8 ∧
    S.a₁ + S.a₂ = 3 / 4 ∧ S.a₂ + S.a₃ = 3 / 4 ∧ S.a₃ + S.a₁ = 3 / 4 := by
  rw [hScale] at hTripod
  have hsum : S.a₁ + S.a₂ + S.a₃ = 9 / 8 := by
    unfold wireLoad at hMax
    linarith
  have hpos1 : 0 < S.a₁ := by
    by_contra h
    have h0 : S.a₁ = 0 := le_antisymm (not_lt.mp h) S.ha₁
    have hf : tripodFloor S.a₁ S.a₂ S.a₃ = S.a₁ + S.a₂ + S.a₃ := by
      unfold tripodFloor; simp [h0]
    linarith
  have hpos2 : 0 < S.a₂ := by
    by_contra h
    have h0 : S.a₂ = 0 := le_antisymm (not_lt.mp h) S.ha₂
    have hf : tripodFloor S.a₁ S.a₂ S.a₃ = S.a₁ + S.a₂ + S.a₃ := by
      unfold tripodFloor; simp [h0]
    linarith
  have hpos3 : 0 < S.a₃ := by
    by_contra h
    have h0 : S.a₃ = 0 := le_antisymm (not_lt.mp h) S.ha₃
    have hf : tripodFloor S.a₁ S.a₂ S.a₃ = S.a₁ + S.a₂ + S.a₃ := by
      unfold tripodFloor; simp [h0]
    linarith
  rw [tripodFloor_eq_dStar hpos1 hpos2 hpos3] at hTripod
  have h89 := dStar_ge_eight_ninths hpos1 hpos2 hpos3
  have hd1 : dStar S.a₁ S.a₂ S.a₃ = 1 := by linarith
  exact symmetric_contact_point hpos1 hpos2 hpos3 hd1 hMax

end Unification.OpenAI94
