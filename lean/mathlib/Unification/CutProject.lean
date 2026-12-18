import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Topology.Instances.Nat
import Mathlib.Tactic

/-!
# Cut-and-project model sets and Sturmian mechanical words

An aperiodic but perfectly ordered one-dimensional binary sequence — a mechanical (Sturmian)
word of irrational slope `α ∈ (0, 1)` — is the exact shadow of a two-dimensional periodic
lattice `ℤ²` intersected with a strip of unit vertical width. This one-dimensional
cut-and-project (model set) construction is the simplest case of what the Pisot substitution
conjecture asserts for all irreducible Pisot substitutions.

## Main results

* `mech`, `strip`: the mechanical word `mech α n = ⌊(n + 1) α⌋ - ⌊n α⌋` and the strip model
  set `strip α = {(a, b) ∈ ℤ² | 0 < b - a α ≤ 1}` of vertical window width `1`.
* `strip_section`: for every `n : ℤ`, there is a unique `b : ℤ` with `(n, b) ∈ strip α`,
  namely `b = ⌊n α⌋ + 1`.
* `mech_eq_strip_step`: `mech α n` equals the vertical step `b₁ - b₀` between the unique
  strip lattice points over `n` and `n + 1`.
* `mech_window`: for `α ∈ [0, 1]`, `mech α n = 1` if and only if
  `Int.fract (n * α) ∈ Set.Ico (1 - α) 1` (itinerary of the circle rotation by `α`).
* `mech_balanced`: for `α ∈ [0, 1]`, any two factors of equal length differ in their number
  of `1`s by at most `1`.
* `mech_freq_tendsto`: the block average `(blockSum α m N) / N` converges to `α`.
* `mech_not_periodic`: for irrational `α`, `mech α` is not eventually periodic.
* `fib_is_model_set`: the golden instance `α = 2 - φ = 1 / φ²` satisfies all of the above.
* `fibSub_fibPrefix`, `fibSub_iter_eq_fibPrefix`: the Fibonacci word `k ↦ mech (2 - φ) (k + 1)`
  is fixed by the Fibonacci substitution `0 ↦ 01`, `1 ↦ 0`, and iterating that substitution `k`
  times from `[0]` yields its prefix of length `Nat.fib (k + 2)`.

**Reading** (interpretive remark, not proved by Lean): a low-dimensional record that never
repeats can still be a complete, faithful projection of a simple higher-dimensional periodic
object, in contrast with low-dimensional records that lose information and cannot fix their
source.
-/

namespace Unification.CutProject

open scoped BigOperators
open scoped Topology
open scoped goldenRatio
open Filter

noncomputable section

/-! ### Definitions -/

/-- The mechanical (Sturmian) word of slope `α` at integer index `n`:
`⌊(n + 1) * α⌋ - ⌊n * α⌋`. -/
def mech (α : ℝ) (n : ℤ) : ℤ :=
  ⌊((n + 1 : ℤ) : ℝ) * α⌋ - ⌊(n : ℝ) * α⌋

/-- The two-dimensional lattice strip of slope `α` with half-open internal window `(0, 1]`
of width `1`: `(a, b) ∈ strip α ↔ 0 < b - a * α ≤ 1`. -/
def strip (α : ℝ) : Set (ℤ × ℤ) :=
  {p | (p.2 : ℝ) - (p.1 : ℝ) * α ∈ Set.Ioc (0 : ℝ) 1}

/-- Sum of `mech α` over the factor of length `L` starting at `m`. -/
def blockSum (α : ℝ) (m : ℤ) (L : ℕ) : ℤ :=
  ∑ k ∈ Finset.range L, mech α (m + (k : ℤ))

/-- Number of `1`s in the factor of `mech α` of length `L` starting at `m`. -/
def countOnes (α : ℝ) (m : ℤ) (L : ℕ) : ℕ :=
  ((Finset.range L).filter (fun k : ℕ => mech α (m + (k : ℤ)) = 1)).card

/-- The golden slope `2 - φ` (equal to `1 / φ²`), lying in `(0, 1)`. -/
def goldenSlope : ℝ := 2 - φ

/-- The standard zero-indexed Fibonacci word, obtained from `mech goldenSlope` on positive
indices `k + 1`: `0, 1, 0, 0, 1, 0, 1, 0, ...`. -/
def fibWord (k : ℕ) : ℤ :=
  mech goldenSlope ((k : ℤ) + 1)

/-- The Fibonacci substitution on single letters: `0 ↦ [0, 1]` and any non-zero letter
(in particular `1`) maps to `[0]`. -/
def fibSubChar (c : ℤ) : List ℤ :=
  if c = 0 then [0, 1] else [0]

/-- The Fibonacci substitution extended homomorphically to finite words. -/
def fibSub (w : List ℤ) : List ℤ :=
  w.flatMap fibSubChar

/-- The length-`n` prefix `[fibWord 0, ..., fibWord (n - 1)]` of the Fibonacci word. -/
def fibPrefix (n : ℕ) : List ℤ :=
  (List.range n).map fibWord

/-! ### Strip section and vertical step -/

/-- Exact characterization of the lattice points in `strip α`: `(n, b) ∈ strip α` if and only
if `b = ⌊n * α⌋ + 1`. -/
theorem mem_strip_iff (α : ℝ) (n b : ℤ) :
    (n, b) ∈ strip α ↔ b = ⌊(n : ℝ) * α⌋ + 1 := by
  simp only [strip, Set.mem_ofPred_eq, Set.mem_Ioc]
  constructor
  · rintro ⟨h0, h1⟩
    have hfl : ⌊(n : ℝ) * α⌋ = b - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    omega
  · rintro rfl
    push_cast
    have hle := Int.floor_le ((n : ℝ) * α)
    have hlt := Int.lt_floor_add_one ((n : ℝ) * α)
    constructor <;> linarith

/-- For every abscissa `n : ℤ`, there is a unique ordinate `b : ℤ` with `(n, b) ∈ strip α`
(namely `b = ⌊n * α⌋ + 1`). -/
theorem strip_section (α : ℝ) (n : ℤ) :
    ∃! b : ℤ, (n, b) ∈ strip α :=
  ⟨⌊(n : ℝ) * α⌋ + 1, (mem_strip_iff α n _).2 rfl, fun b hb => (mem_strip_iff α n b).1 hb⟩

/-- Projection onto the first coordinate is a bijection from `strip α` to `ℤ`. -/
theorem strip_proj_bijective (α : ℝ) :
    Function.Bijective (fun p : strip α => p.1.1) := by
  constructor
  · rintro ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ hab
    dsimp only at hab
    subst hab
    have hb : b₁ = b₂ := by
      rw [(mem_strip_iff α a₁ b₁).1 h₁, (mem_strip_iff α a₁ b₂).1 h₂]
    subst hb
    rfl
  · intro n
    exact ⟨⟨(n, ⌊(n : ℝ) * α⌋ + 1), (mem_strip_iff α n _).2 rfl⟩, rfl⟩

/-- `mech α n` equals the vertical step `b₁ - b₀` between the unique strip lattice points
over `n` and `n + 1`. -/
theorem mech_eq_strip_step {α : ℝ} {n b₀ b₁ : ℤ}
    (h₀ : (n, b₀) ∈ strip α) (h₁ : (n + 1, b₁) ∈ strip α) :
    mech α n = b₁ - b₀ := by
  rw [(mem_strip_iff α n b₀).1 h₀, (mem_strip_iff α (n + 1) b₁).1 h₁, mech]
  ring

/-! ### Binary values and rotation coding -/

/-- Exact formula expressing `mech α n` as `⌊Int.fract (n * α) + α⌋`. -/
theorem mech_eq_floor_fract_add (α : ℝ) (n : ℤ) :
    mech α n = ⌊Int.fract ((n : ℝ) * α) + α⌋ := by
  unfold mech
  have hsplit : ((n + 1 : ℤ) : ℝ) * α = (⌊(n : ℝ) * α⌋ : ℝ) + (Int.fract ((n : ℝ) * α) + α) := by
    push_cast
    have hf := Int.floor_add_fract ((n : ℝ) * α)
    linarith
  rw [hsplit, Int.floor_intCast_add]
  ring

/-- For `α ∈ [0, 1]`, every value of `mech α` is `0` or `1`. -/
theorem mech_mem_zero_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (n : ℤ) :
    mech α n = 0 ∨ mech α n = 1 := by
  rw [mech_eq_floor_fract_add]
  have hf0 : 0 ≤ Int.fract ((n : ℝ) * α) := Int.fract_nonneg _
  have hf1 : Int.fract ((n : ℝ) * α) < 1 := Int.fract_lt_one _
  have hge : (0 : ℤ) ≤ ⌊Int.fract ((n : ℝ) * α) + α⌋ :=
    Int.floor_nonneg.2 (by linarith)
  have hlt : ⌊Int.fract ((n : ℝ) * α) + α⌋ < 2 := by
    rw [Int.floor_lt]
    norm_num
    linarith
  omega

/-- Rotation coding: for `α ≤ 1` (in particular `α ∈ (0, 1)`), `mech α n = 1` if and only if
the fractional part `Int.fract (n * α)` lies in the window `[1 - α, 1)` of length `α`. -/
theorem mech_window {α : ℝ} (hα1 : α ≤ 1) (n : ℤ) :
    mech α n = 1 ↔ Int.fract ((n : ℝ) * α) ∈ Set.Ico (1 - α) 1 := by
  rw [mech_eq_floor_fract_add, Set.mem_Ico]
  have hf1 : Int.fract ((n : ℝ) * α) < 1 := Int.fract_lt_one _
  constructor
  · intro h
    refine ⟨?_, hf1⟩
    have hle : (1 : ℝ) ≤ Int.fract ((n : ℝ) * α) + α := by
      have := Int.floor_le (Int.fract ((n : ℝ) * α) + α)
      rw [h] at this
      simpa using this
    linarith
  · rintro ⟨hge, _⟩
    rw [Int.floor_eq_iff]
    norm_num
    constructor <;> linarith

/-- Complementary rotation window: for `α ∈ [0, 1]`, `mech α n = 0` if and only if
`Int.fract (n * α) ∈ [0, 1 - α)`. -/
theorem mech_zero_window {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (n : ℤ) :
    mech α n = 0 ↔ Int.fract ((n : ℝ) * α) ∈ Set.Ico 0 (1 - α) := by
  have h01 := mech_mem_zero_one hα0 hα1 n
  have h1 := mech_window hα1 n
  have hf0 : 0 ≤ Int.fract ((n : ℝ) * α) := Int.fract_nonneg _
  have hf1 : Int.fract ((n : ℝ) * α) < 1 := Int.fract_lt_one _
  constructor
  · intro h0
    have hne : mech α n ≠ 1 := by omega
    have hnot : ¬ (1 - α ≤ Int.fract ((n : ℝ) * α) ∧ Int.fract ((n : ℝ) * α) < 1) := by
      simpa [Set.mem_Ico] using h1.not.mp hne
    have hlt : Int.fract ((n : ℝ) * α) < 1 - α := by
      by_contra hge
      exact hnot ⟨not_lt.mp hge, hf1⟩
    exact ⟨hf0, hlt⟩
  · rintro ⟨_, hlt⟩
    rcases h01 with h0 | h1'
    · exact h0
    · exfalso
      have hge := (h1.mp h1').1
      linarith

/-- Sub-strip characterization: for `α ≤ 1` and `(n, b) ∈ strip α`, `mech α n = 1` if and
only if the internal coordinate `b - n * α` lies in `(0, α]`. -/
theorem mech_eq_one_iff_strip_window {α : ℝ} (hα1 : α ≤ 1) {n b : ℤ}
    (hb : (n, b) ∈ strip α) :
    mech α n = 1 ↔ (b : ℝ) - (n : ℝ) * α ∈ Set.Ioc 0 α := by
  rw [mech_window hα1 n, Set.mem_Ico, Set.mem_Ioc]
  have hb_eq : b = ⌊(n : ℝ) * α⌋ + 1 := (mem_strip_iff α n b).1 hb
  have hcoord : (b : ℝ) - (n : ℝ) * α = 1 - Int.fract ((n : ℝ) * α) := by
    rw [hb_eq]
    push_cast
    rw [Int.fract]
    ring
  rw [hcoord]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-! ### Block sums, balance, density, and aperiodicity -/

/-- Telescoping formula for the sum of `mech α` over a factor of length `L` starting at `m`. -/
theorem blockSum_eq_floor_sub (α : ℝ) (m : ℤ) (L : ℕ) :
    blockSum α m L = ⌊((m + (L : ℤ) : ℤ) : ℝ) * α⌋ - ⌊(m : ℝ) * α⌋ := by
  unfold blockSum
  have hterm : ∀ k : ℕ,
      mech α (m + (k : ℤ)) =
        ⌊((m + ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) * α⌋ - ⌊((m + (k : ℤ) : ℤ) : ℝ) * α⌋ := by
    intro k
    unfold mech
    congr 2
    push_cast
    ring
  simp_rw [hterm]
  rw [Finset.sum_range_sub (fun k : ℕ => ⌊((m + (k : ℤ) : ℤ) : ℝ) * α⌋) L]
  simp

/-- For `α ∈ [0, 1]`, the number of `1`s in a factor of length `L` equals its `blockSum`. -/
theorem countOnes_eq_blockSum {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (m : ℤ) (L : ℕ) :
    (countOnes α m L : ℤ) = blockSum α m L := by
  unfold countOnes blockSum
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases mech_mem_zero_one hα0 hα1 (m + (k : ℤ)) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Every factor sum of length `L` is either `⌊L * α⌋` or `⌊L * α⌋ + 1`. -/
theorem blockSum_bounds (α : ℝ) (m : ℤ) (L : ℕ) :
    ⌊(L : ℝ) * α⌋ ≤ blockSum α m L ∧ blockSum α m L ≤ ⌊(L : ℝ) * α⌋ + 1 := by
  rw [blockSum_eq_floor_sub]
  have hadd : ((m + (L : ℤ) : ℤ) : ℝ) * α = (m : ℝ) * α + (L : ℝ) * α := by
    push_cast
    ring
  rw [hadd]
  have hm1 : (⌊(m : ℝ) * α⌋ : ℝ) ≤ (m : ℝ) * α := Int.floor_le _
  have hm2 : (m : ℝ) * α < (⌊(m : ℝ) * α⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hmL1 : (⌊(m : ℝ) * α + (L : ℝ) * α⌋ : ℝ) ≤ (m : ℝ) * α + (L : ℝ) * α := Int.floor_le _
  have hmL2 : (m : ℝ) * α + (L : ℝ) * α < (⌊(m : ℝ) * α + (L : ℝ) * α⌋ : ℝ) + 1 :=
    Int.lt_floor_add_one _
  have hL1 : (⌊(L : ℝ) * α⌋ : ℝ) ≤ (L : ℝ) * α := Int.floor_le _
  have hL2 : (L : ℝ) * α < (⌊(L : ℝ) * α⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hlow : ((⌊(L : ℝ) * α⌋ - 1 : ℤ) : ℝ) <
      ((⌊(m : ℝ) * α + (L : ℝ) * α⌋ - ⌊(m : ℝ) * α⌋ : ℤ) : ℝ) := by
    push_cast
    linarith
  have hhigh : ((⌊(m : ℝ) * α + (L : ℝ) * α⌋ - ⌊(m : ℝ) * α⌋ : ℤ) : ℝ) <
      ((⌊(L : ℝ) * α⌋ + 2 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hlow' : ⌊(L : ℝ) * α⌋ - 1 < ⌊(m : ℝ) * α + (L : ℝ) * α⌋ - ⌊(m : ℝ) * α⌋ := by
    exact_mod_cast hlow
  have hhigh' : ⌊(m : ℝ) * α + (L : ℝ) * α⌋ - ⌊(m : ℝ) * α⌋ < ⌊(L : ℝ) * α⌋ + 2 := by
    exact_mod_cast hhigh
  omega

/-- Balance property: for `α ∈ [0, 1]`, any two factors of `mech α` of equal length `L`
differ in their number of `1`s by at most `1`. -/
theorem mech_balanced {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (m₁ m₂ : ℤ) (L : ℕ) :
    |(countOnes α m₁ L : ℤ) - (countOnes α m₂ L : ℤ)| ≤ 1 := by
  rw [countOnes_eq_blockSum hα0 hα1, countOnes_eq_blockSum hα0 hα1]
  have ⟨h1l, h1u⟩ := blockSum_bounds α m₁ L
  have ⟨h2l, h2u⟩ := blockSum_bounds α m₂ L
  rw [abs_le]
  omega

private theorem abs_blockSum_sub_lt_one (α : ℝ) (m : ℤ) (L : ℕ) :
    |(blockSum α m L : ℝ) - (L : ℝ) * α| < 1 := by
  rw [blockSum_eq_floor_sub]
  have hadd : ((m + (L : ℤ) : ℤ) : ℝ) * α = (m : ℝ) * α + (L : ℝ) * α := by
    push_cast
    ring
  rw [hadd]
  have hm1 : (⌊(m : ℝ) * α⌋ : ℝ) ≤ (m : ℝ) * α := Int.floor_le _
  have hm2 : (m : ℝ) * α < (⌊(m : ℝ) * α⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hmL1 : (⌊(m : ℝ) * α + (L : ℝ) * α⌋ : ℝ) ≤ (m : ℝ) * α + (L : ℝ) * α := Int.floor_le _
  have hmL2 : (m : ℝ) * α + (L : ℝ) * α < (⌊(m : ℝ) * α + (L : ℝ) * α⌋ : ℝ) + 1 :=
    Int.lt_floor_add_one _
  rw [abs_lt]
  push_cast
  constructor <;> linarith

/-- The factor average `(blockSum α m N) / N` converges to `α` as `N → ∞`. For `α ∈ [0, 1]`,
this is the asymptotic frequency of `1`s in `mech α`. -/
theorem mech_freq_tendsto (α : ℝ) (m : ℤ) :
    Tendsto (fun N : ℕ => (blockSum α m N : ℝ) / (N : ℝ)) atTop (nhds α) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := le_trans (le_max_right _ _) hN
    exact_mod_cast (by omega : 0 < N)
  have hNgt : 1 / ε < (N : ℝ) :=
    lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left _ _) hN)
  have hdiv : (blockSum α m N : ℝ) / (N : ℝ) - α =
      ((blockSum α m N : ℝ) - (N : ℝ) * α) / (N : ℝ) := by
    field_simp
  rw [Real.dist_eq, hdiv, abs_div, abs_of_pos hNpos]
  calc
    |(blockSum α m N : ℝ) - (N : ℝ) * α| / (N : ℝ)
        < 1 / (N : ℝ) := by
          exact div_lt_div_of_pos_right (abs_blockSum_sub_lt_one α m N) hNpos
    _ < ε := by
          rw [div_lt_iff₀ hNpos]
          have := (div_lt_iff₀ hε).1 hNgt
          linarith

private theorem blockSum_add (α : ℝ) (m : ℤ) (a b : ℕ) :
    blockSum α m (a + b) = blockSum α m a + blockSum α (m + (a : ℤ)) b := by
  rw [blockSum_eq_floor_sub, blockSum_eq_floor_sub, blockSum_eq_floor_sub]
  have hcast : ((m + ((a + b : ℕ) : ℤ) : ℤ) : ℝ) = ((m + (a : ℤ) + (b : ℤ) : ℤ) : ℝ) := by
    push_cast
    ring
  rw [hcast]
  ring

private theorem blockSum_periodic_mul {α : ℝ} {N₀ : ℤ} {p : ℕ}
    (hper : ∀ n : ℤ, N₀ ≤ n → mech α (n + (p : ℤ)) = mech α n) (q : ℕ) :
    blockSum α N₀ (q * p) = (q : ℤ) * blockSum α N₀ p := by
  have hshift : ∀ r : ℕ, ∀ n : ℤ, N₀ ≤ n → mech α (n + ((r * p : ℕ) : ℤ)) = mech α n := by
    intro r
    induction r with
    | zero =>
      intro n _
      simp
    | succ r ih =>
      intro n hn
      have heq : n + (((r + 1) * p : ℕ) : ℤ) = (n + ((r * p : ℕ) : ℤ)) + (p : ℤ) := by
        push_cast
        ring
      rw [heq, hper (n + ((r * p : ℕ) : ℤ)) (by omega), ih n hn]
  induction q with
  | zero =>
    simp [blockSum]
  | succ q ih =>
    rw [Nat.succ_mul, blockSum_add, ih]
    have hblock : blockSum α (N₀ + ((q * p : ℕ) : ℤ)) p = blockSum α N₀ p := by
      unfold blockSum
      refine Finset.sum_congr rfl fun k _ => ?_
      have heq : N₀ + ((q * p : ℕ) : ℤ) + (k : ℤ) = (N₀ + (k : ℤ)) + ((q * p : ℕ) : ℤ) := by
        ring
      rw [heq, hshift q (N₀ + (k : ℤ)) (by omega)]
    rw [hblock]
    push_cast
    ring

/-- For irrational `α`, the mechanical word `mech α` is not eventually periodic. -/
theorem mech_not_periodic {α : ℝ} (hα : Irrational α) :
    ¬ ∃ N₀ : ℤ, ∃ p : ℕ, 0 < p ∧ ∀ n : ℤ, N₀ ≤ n → mech α (n + (p : ℤ)) = mech α n := by
  rintro ⟨N₀, p, hp, hper⟩
  set c : ℤ := blockSum α N₀ p
  have hdiff : |(c : ℝ) - (p : ℝ) * α| = 0 := by
    by_contra hne
    have hpos : 0 < |(c : ℝ) - (p : ℝ) * α| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
    obtain ⟨q, hq⟩ := exists_nat_gt (1 / |(c : ℝ) - (p : ℝ) * α|)
    have hlt := abs_blockSum_sub_lt_one α N₀ (q * p)
    rw [blockSum_periodic_mul hper q] at hlt
    have hfactor :
        (((q : ℤ) * c : ℤ) : ℝ) - ((q * p : ℕ) : ℝ) * α =
          (q : ℝ) * ((c : ℝ) - (p : ℝ) * α) := by
      push_cast
      ring
    rw [hfactor, abs_mul, abs_of_nonneg (Nat.cast_nonneg q)] at hlt
    have hge : 1 < (q : ℝ) * |(c : ℝ) - (p : ℝ) * α| := by
      have := (div_lt_iff₀ hpos).1 hq
      linarith
    linarith
  have heq : (c : ℝ) = (p : ℝ) * α := sub_eq_zero.mp (abs_eq_zero.mp hdiff)
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  apply hα
  refine ⟨(c : ℚ) / (p : ℚ), ?_⟩
  push_cast
  field_simp [hpR]
  linarith

/-! ### Golden ratio instance and Fibonacci substitution -/

private theorem goldenRatio_gt_three_halves : (3 / 2 : ℝ) < φ := by
  have h2 : (2 : ℝ) < √5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  rw [Real.goldenRatio]
  linarith

private theorem goldenRatio_lt_five_thirds : φ < (5 / 3 : ℝ) := by
  have h5 : √5 < (7 / 3 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [Real.goldenRatio]
  linarith

/-- Algebraic identity `2 - φ = 1 / φ²`. -/
theorem goldenSlope_eq_inv_sq : goldenSlope = 1 / φ ^ 2 := by
  unfold goldenSlope
  have hφ0 : φ ≠ 0 := Real.goldenRatio_pos.ne'
  have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  rw [eq_div_iff (pow_ne_zero 2 hφ0)]
  nlinarith

/-- The golden slope `2 - φ` lies strictly between `0` and `1`. -/
theorem goldenSlope_mem_Ioo : 0 < goldenSlope ∧ goldenSlope < 1 := by
  unfold goldenSlope
  have h1 := goldenRatio_gt_three_halves
  have h2 := goldenRatio_lt_five_thirds
  constructor <;> linarith

/-- The golden slope `2 - φ` is irrational. -/
theorem goldenSlope_irrational : Irrational goldenSlope := by
  unfold goldenSlope
  intro ⟨q, hq⟩
  apply Real.goldenRatio_irrational
  refine ⟨2 - q, ?_⟩
  push_cast
  linarith

/-- Golden instance of the cut-and-project model set: for `α = 2 - φ = 1 / φ²`, `α` is
irrational in `(0, 1)`, `strip α` has a unique point over each `n : ℤ`, `mech α` is read off
as the vertical step of `strip α` and equivalently as the circle-rotation itinerary through
`[1 - α, 1)`, and `mech α` is balanced and not eventually periodic. -/
theorem fib_is_model_set :
    Irrational goldenSlope ∧
    (0 < goldenSlope ∧ goldenSlope < 1) ∧
    (∀ n : ℤ, ∃! b : ℤ, (n, b) ∈ strip goldenSlope) ∧
    (∀ n b₀ b₁ : ℤ, (n, b₀) ∈ strip goldenSlope → (n + 1, b₁) ∈ strip goldenSlope →
      mech goldenSlope n = b₁ - b₀) ∧
    (∀ n : ℤ, mech goldenSlope n = 1 ↔
      Int.fract ((n : ℝ) * goldenSlope) ∈ Set.Ico (1 - goldenSlope) 1) ∧
    (¬ ∃ N₀ : ℤ, ∃ p : ℕ, 0 < p ∧ ∀ n : ℤ, N₀ ≤ n →
      mech goldenSlope (n + (p : ℤ)) = mech goldenSlope n) ∧
    (∀ m₁ m₂ : ℤ, ∀ L : ℕ,
      |(countOnes goldenSlope m₁ L : ℤ) - (countOnes goldenSlope m₂ L : ℤ)| ≤ 1) := by
  have hIoo := goldenSlope_mem_Ioo
  have h0 : 0 ≤ goldenSlope := hIoo.1.le
  have h1 : goldenSlope ≤ 1 := hIoo.2.le
  exact ⟨goldenSlope_irrational, hIoo, strip_section goldenSlope,
    fun _ _ _ h₀ h₁ => mech_eq_strip_step h₀ h₁,
    fun n => mech_window h1 n,
    mech_not_periodic goldenSlope_irrational,
    fun m₁ m₂ L => mech_balanced h0 h1 m₁ m₂ L⟩

/-- Each letter of `fibWord` is the vertical step between consecutive lattice points of
`strip goldenSlope`. -/
theorem fibWord_eq_step (k : ℕ) {b₀ b₁ : ℤ}
    (h₀ : ((k : ℤ) + 1, b₀) ∈ strip goldenSlope)
    (h₁ : ((k : ℤ) + 2, b₁) ∈ strip goldenSlope) :
    fibWord k = b₁ - b₀ := by
  unfold fibWord
  have h₁' : (((k : ℤ) + 1) + 1, b₁) ∈ strip goldenSlope := by
    convert h₁ using 2
    ring
  exact mech_eq_strip_step h₀ h₁'

/-- Rotation coding for the zero-indexed Fibonacci word. -/
theorem fibWord_window (k : ℕ) :
    fibWord k = 1 ↔
      Int.fract (((k + 1 : ℕ) : ℝ) * goldenSlope) ∈ Set.Ico (1 - goldenSlope) 1 := by
  simpa [fibWord] using mech_window goldenSlope_mem_Ioo.2.le ((k : ℤ) + 1)

/-! ### Fibonacci substitution invariance -/

private theorem nat_mul_irrational_ne_int {x : ℝ} (hx : Irrational x) {k : ℕ} (hk : 0 < k)
    (m : ℤ) : (k : ℝ) * x ≠ (m : ℝ) := by
  intro heq
  apply hx
  refine ⟨(m : ℚ) / (k : ℚ), ?_⟩
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  push_cast
  field_simp [hkR]
  linarith

private theorem floor_int_sub_of_ne_int (M : ℤ) {x : ℝ} (hx : ∀ m : ℤ, x ≠ (m : ℝ)) :
    ⌊(M : ℝ) - x⌋ = M - 1 - ⌊x⌋ := by
  have hle : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hne : x ≠ (⌊x⌋ : ℝ) := hx ⌊x⌋
  have hlt1 : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne hle hne.symm
  have hlt2 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

private theorem floor_phi_succ_sub (n : ℕ) :
    ⌊((n + 2 : ℕ) : ℝ) * φ⌋ - ⌊((n + 1 : ℕ) : ℝ) * φ⌋ = 2 - fibWord n := by
  have hφ : φ = 2 - goldenSlope := by unfold goldenSlope; ring
  have h1 : ((n + 1 : ℕ) : ℝ) * φ =
      ((2 * (n + 1 : ℤ) : ℤ) : ℝ) - ((n + 1 : ℕ) : ℝ) * goldenSlope := by
    rw [hφ]
    push_cast
    ring
  have h2 : ((n + 2 : ℕ) : ℝ) * φ =
      ((2 * (n + 2 : ℤ) : ℤ) : ℝ) - ((n + 2 : ℕ) : ℝ) * goldenSlope := by
    rw [hφ]
    push_cast
    ring
  rw [h1, h2,
    floor_int_sub_of_ne_int (2 * (n + 1 : ℤ))
      (nat_mul_irrational_ne_int goldenSlope_irrational (Nat.succ_pos n)),
    floor_int_sub_of_ne_int (2 * (n + 2 : ℤ))
      (nat_mul_irrational_ne_int goldenSlope_irrational (Nat.succ_pos (n + 1)))]
  unfold fibWord mech
  have hc1 : (((n : ℤ) + 1 : ℤ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  have hc2 : ((((n : ℤ) + 1) + 1 : ℤ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
  rw [hc1, hc2]
  ring

private theorem goldenSlope_eq_one_sub_inv : goldenSlope = 1 - 1 / φ := by
  have hφ0 : φ ≠ 0 := Real.goldenRatio_pos.ne'
  have hinv : φ - 1 = 1 / φ := by
    rw [eq_div_iff hφ0]
    nlinarith [Real.goldenRatio_sq]
  unfold goldenSlope
  linarith

private theorem floor_mul_goldenSlope_at_floor_phi (n : ℕ) :
    ⌊(⌊((n + 1 : ℕ) : ℝ) * φ⌋ : ℝ) * goldenSlope⌋ =
      ⌊((n + 1 : ℕ) : ℝ) * φ⌋ - ((n : ℤ) + 1) ∧
    ⌊((⌊((n + 1 : ℕ) : ℝ) * φ⌋ + 1 : ℤ) : ℝ) * goldenSlope⌋ =
      ⌊((n + 1 : ℕ) : ℝ) * φ⌋ - ((n : ℤ) + 1) := by
  set N : ℤ := ⌊((n + 1 : ℕ) : ℝ) * φ⌋
  have hφpos : 0 < φ := Real.goldenRatio_pos
  have hne : ((n + 1 : ℕ) : ℝ) * φ ≠ (N : ℝ) :=
    nat_mul_irrational_ne_int Real.goldenRatio_irrational (Nat.succ_pos n) N
  have hN1 : (N : ℝ) < ((n + 1 : ℕ) : ℝ) * φ :=
    lt_of_le_of_ne (Int.floor_le _) hne.symm
  have hN2 : ((n + 1 : ℕ) : ℝ) * φ < (N : ℝ) + 1 := Int.lt_floor_add_one _
  have hd1 : (N : ℝ) / φ < ((n + 1 : ℕ) : ℝ) := (div_lt_iff₀ hφpos).2 (by linarith)
  have hd2 : ((n + 1 : ℕ) : ℝ) < ((N : ℝ) + 1) / φ := (lt_div_iff₀ hφpos).2 (by linarith)
  have hlow : ((N - ((n : ℤ) + 1) : ℤ) : ℝ) < (N : ℝ) * goldenSlope := by
    rw [goldenSlope_eq_one_sub_inv]
    have hmul : (N : ℝ) * (1 - 1 / φ) = (N : ℝ) - (N : ℝ) / φ := by ring
    rw [hmul]
    push_cast at hd1 ⊢
    linarith
  have hhigh : ((N + 1 : ℤ) : ℝ) * goldenSlope < ((N - ((n : ℤ) + 1) : ℤ) : ℝ) + 1 := by
    rw [goldenSlope_eq_one_sub_inv]
    have hmul : ((N + 1 : ℤ) : ℝ) * (1 - 1 / φ) = ((N : ℝ) + 1) - ((N : ℝ) + 1) / φ := by
      push_cast; ring
    rw [hmul]
    push_cast at hd2 ⊢
    linarith
  have hmid : (N : ℝ) * goldenSlope < ((N + 1 : ℤ) : ℝ) * goldenSlope := by
    have hgs : 0 < goldenSlope := goldenSlope_mem_Ioo.1
    push_cast
    nlinarith
  constructor
  · rw [Int.floor_eq_iff]
    exact ⟨hlow.le, hmid.trans hhigh⟩
  · rw [Int.floor_eq_iff]
    exact ⟨(hlow.trans hmid).le, hhigh⟩

private theorem mech_at_floor_phi (n : ℕ) :
    mech goldenSlope ⌊((n + 1 : ℕ) : ℝ) * φ⌋ = 0 := by
  unfold mech
  have ⟨h1, h2⟩ := floor_mul_goldenSlope_at_floor_phi n
  rw [h1, h2]
  ring

private theorem mech_at_floor_phi_succ_of_zero {n : ℕ} (h0 : fibWord n = 0) :
    mech goldenSlope (⌊((n + 1 : ℕ) : ℝ) * φ⌋ + 1) = 1 := by
  set N : ℤ := ⌊((n + 1 : ℕ) : ℝ) * φ⌋
  have hstep : ⌊((n + 2 : ℕ) : ℝ) * φ⌋ = N + 2 := by
    have hs := floor_phi_succ_sub n
    rw [h0] at hs
    omega
  have hφpos : 0 < φ := Real.goldenRatio_pos
  have hne : ((n + 2 : ℕ) : ℝ) * φ ≠ ((N + 2 : ℤ) : ℝ) :=
    nat_mul_irrational_ne_int Real.goldenRatio_irrational (Nat.succ_pos (n + 1)) (N + 2)
  have hN2 : ((N + 2 : ℤ) : ℝ) < ((n + 2 : ℕ) : ℝ) * φ := by
    have hle : (⌊((n + 2 : ℕ) : ℝ) * φ⌋ : ℝ) ≤ ((n + 2 : ℕ) : ℝ) * φ := Int.floor_le _
    rw [hstep] at hle
    exact lt_of_le_of_ne hle hne.symm
  have hd : ((N + 2 : ℤ) : ℝ) / φ < ((n + 2 : ℕ) : ℝ) := (div_lt_iff₀ hφpos).2 (by linarith)
  have hgt : ((N - ((n : ℤ) + 1) + 1 : ℤ) : ℝ) < ((N + 2 : ℤ) : ℝ) * goldenSlope := by
    rw [goldenSlope_eq_one_sub_inv]
    have hmul : ((N + 2 : ℤ) : ℝ) * (1 - 1 / φ) = ((N + 2 : ℤ) : ℝ) - ((N + 2 : ℤ) : ℝ) / φ := by
      ring
    rw [hmul]
    push_cast at hd ⊢
    linarith
  have hfl2 : N - ((n : ℤ) + 1) + 1 ≤ ⌊((N + 2 : ℤ) : ℝ) * goldenSlope⌋ :=
    Int.le_floor.2 hgt.le
  have hfl1 : ⌊((N + 1 : ℤ) : ℝ) * goldenSlope⌋ = N - ((n : ℤ) + 1) :=
    (floor_mul_goldenSlope_at_floor_phi n).2
  have hge1 : 1 ≤ mech goldenSlope (N + 1) := by
    unfold mech
    have heq : (N + 1) + 1 = N + 2 := by ring
    rw [heq, hfl1]
    omega
  rcases mech_mem_zero_one goldenSlope_mem_Ioo.1.le goldenSlope_mem_Ioo.2.le (N + 1) with hz | ho
  · omega
  · exact ho

private theorem one_le_floor_phi (n : ℕ) : 1 ≤ ⌊((n + 1 : ℕ) : ℝ) * φ⌋ := by
  rw [Int.le_floor]
  have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hφ : (1 : ℝ) ≤ φ := by linarith [goldenRatio_gt_three_halves]
  push_cast
  nlinarith

private theorem fibPrefix_succ (n : ℕ) :
    fibPrefix (n + 1) = fibPrefix n ++ [fibWord n] := by
  unfold fibPrefix
  rw [List.range_succ, List.map_append]
  rfl

/-- Applying the Fibonacci substitution `0 ↦ 01`, `1 ↦ 0` to the length-`n` prefix of
`fibWord` yields the exact prefix of `fibWord` of length `⌊(n + 1) φ⌋ - 1`. -/
theorem fibSub_fibPrefix (n : ℕ) :
    fibSub (fibPrefix n) = fibPrefix (⌊((n + 1 : ℕ) : ℝ) * φ⌋.toNat - 1) := by
  induction n with
  | zero =>
    have hfl : ⌊φ⌋ = 1 := by
      rw [Int.floor_eq_iff]
      have h1 := goldenRatio_gt_three_halves
      have h2 := goldenRatio_lt_five_thirds
      norm_num
      constructor <;> linarith
    simp [fibPrefix, fibSub, hfl]
  | succ n ih =>
    rw [fibPrefix_succ]
    simp only [fibSub, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    change fibSub (fibPrefix n) ++ fibSubChar (fibWord n) = _
    rw [ih]
    set N : ℤ := ⌊((n + 1 : ℕ) : ℝ) * φ⌋
    set N' : ℤ := ⌊((n + 2 : ℕ) : ℝ) * φ⌋
    have hN1 : 1 ≤ N := one_le_floor_phi n
    have hstep : N' - N = 2 - fibWord n := floor_phi_succ_sub n
    have hL_cast : ((N.toNat - 1 : ℕ) : ℤ) + 1 = N := by omega
    rcases mech_mem_zero_one goldenSlope_mem_Ioo.1.le goldenSlope_mem_Ioo.2.le ((n : ℤ) + 1) with
      h0 | h1
    · change fibWord n = 0 at h0
      have hN' : N'.toNat - 1 = (N.toNat - 1) + 2 := by omega
      rw [h0, hN', fibPrefix_succ, fibPrefix_succ, List.append_assoc]
      simp only [fibSubChar, ↓reduceIte]
      congr 1
      have hw0 : fibWord (N.toNat - 1) = 0 := by
        unfold fibWord
        rw [hL_cast]
        exact mech_at_floor_phi n
      have hw1 : fibWord (N.toNat - 1 + 1) = 1 := by
        unfold fibWord
        have hc : ((N.toNat - 1 + 1 : ℕ) : ℤ) + 1 = N + 1 := by omega
        rw [hc]
        exact mech_at_floor_phi_succ_of_zero h0
      simp [hw0, hw1]
    · change fibWord n = 1 at h1
      have hN' : N'.toNat - 1 = (N.toNat - 1) + 1 := by omega
      rw [h1, hN', fibPrefix_succ]
      simp only [fibSubChar, one_ne_zero, ↓reduceIte]
      congr 1
      have hw0 : fibWord (N.toNat - 1) = 0 := by
        unfold fibWord
        rw [hL_cast]
        exact mech_at_floor_phi n
      simp [hw0]

private theorem fib_phi_error_step (k : ℕ) :
    ((Nat.fib (k + 3) : ℝ) * φ - (Nat.fib (k + 4) : ℝ)) =
      -((Nat.fib (k + 2) : ℝ) * φ - (Nat.fib (k + 3) : ℝ)) / φ := by
  have hφ0 : φ ≠ 0 := Real.goldenRatio_pos.ne'
  have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  have hfib : (Nat.fib (k + 4) : ℝ) = (Nat.fib (k + 2) : ℝ) + (Nat.fib (k + 3) : ℝ) := by
    have := Nat.fib_add_two (n := k + 2)
    exact_mod_cast this
  rw [eq_div_iff hφ0, hfib]
  nlinarith

private theorem fib_phi_error_bound (k : ℕ) :
    |(Nat.fib (k + 3) : ℝ) * φ - (Nat.fib (k + 4) : ℝ)| ≤ 2 * φ - 3 := by
  induction k with
  | zero =>
    have hf3 : Nat.fib 3 = 2 := by decide
    have hf4 : Nat.fib 4 = 3 := by decide
    rw [hf3, hf4]
    have hpos : (0 : ℝ) < 2 * φ - 3 := by linarith [goldenRatio_gt_three_halves]
    push_cast
    rw [abs_of_pos hpos]
  | succ k ih =>
    rw [fib_phi_error_step (k + 1), abs_div, abs_neg, abs_of_pos Real.goldenRatio_pos]
    have hφ1 : (1 : ℝ) ≤ φ := by linarith [goldenRatio_gt_three_halves]
    have hnonneg : 0 ≤ |(Nat.fib (k + 3) : ℝ) * φ - (Nat.fib (k + 4) : ℝ)| := abs_nonneg _
    exact (div_le_self hnonneg hφ1).trans ih

private theorem floor_fib_succ_mul_phi (k : ℕ) :
    ⌊((Nat.fib (k + 2) + 1 : ℕ) : ℝ) * φ⌋ = (Nat.fib (k + 3) : ℤ) + 1 := by
  have hdecomp : ((Nat.fib (k + 2) + 1 : ℕ) : ℝ) * φ =
      ((Nat.fib (k + 3) + 1 : ℤ) : ℝ) +
        (φ - 1 + ((Nat.fib (k + 2) : ℝ) * φ - (Nat.fib (k + 3) : ℝ))) := by
    push_cast
    ring
  rw [hdecomp, Int.floor_eq_iff]
  have h1 := goldenRatio_gt_three_halves
  have h2 := goldenRatio_lt_five_thirds
  cases k with
  | zero =>
    have hf2 : Nat.fib 2 = 1 := by decide
    have hf3 : Nat.fib 3 = 2 := by decide
    rw [hf2, hf3]
    push_cast
    constructor <;> linarith
  | succ k =>
    have hb := abs_le.1 (fib_phi_error_bound k)
    push_cast
    constructor <;> linarith

/-- Iterating the Fibonacci substitution `0 ↦ 01`, `1 ↦ 0` exactly `k` times from `[0]`
produces the prefix of `fibWord` of length `Nat.fib (k + 2)`. -/
theorem fibSub_iter_eq_fibPrefix (k : ℕ) :
    fibSub^[k] [0] = fibPrefix (Nat.fib (k + 2)) := by
  induction k with
  | zero =>
    have hf2 : Nat.fib 2 = 1 := by decide
    have hw0 : fibWord 0 = 0 := by
      unfold fibWord mech goldenSlope
      have h1 := goldenRatio_gt_three_halves
      have h2 := goldenRatio_lt_five_thirds
      have hfl1 : ⌊((1 : ℤ) : ℝ) * (2 - φ)⌋ = 0 := by
        rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith
      have hfl2 : ⌊((2 : ℤ) : ℝ) * (2 - φ)⌋ = 0 := by
        rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith
      simpa using congrArg₂ (· - ·) hfl2 hfl1
    simp [hf2, fibPrefix, hw0]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, fibSub_fibPrefix, floor_fib_succ_mul_phi]
    congr 1

end

end Unification.CutProject

#print axioms Unification.CutProject.mem_strip_iff
#print axioms Unification.CutProject.strip_section
#print axioms Unification.CutProject.strip_proj_bijective
#print axioms Unification.CutProject.mech_eq_strip_step
#print axioms Unification.CutProject.mech_eq_floor_fract_add
#print axioms Unification.CutProject.mech_mem_zero_one
#print axioms Unification.CutProject.mech_window
#print axioms Unification.CutProject.mech_zero_window
#print axioms Unification.CutProject.mech_eq_one_iff_strip_window
#print axioms Unification.CutProject.blockSum_eq_floor_sub
#print axioms Unification.CutProject.countOnes_eq_blockSum
#print axioms Unification.CutProject.blockSum_bounds
#print axioms Unification.CutProject.mech_balanced
#print axioms Unification.CutProject.mech_freq_tendsto
#print axioms Unification.CutProject.mech_not_periodic
#print axioms Unification.CutProject.goldenSlope_eq_inv_sq
#print axioms Unification.CutProject.goldenSlope_mem_Ioo
#print axioms Unification.CutProject.goldenSlope_irrational
#print axioms Unification.CutProject.fib_is_model_set
#print axioms Unification.CutProject.fibWord_eq_step
#print axioms Unification.CutProject.fibWord_window
#print axioms Unification.CutProject.fibSub_fibPrefix
#print axioms Unification.CutProject.fibSub_iter_eq_fibPrefix
