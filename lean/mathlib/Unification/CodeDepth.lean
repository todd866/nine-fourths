import Mathlib.Data.Nat.Log
import Unification.Landauer
import Unification.SelectionGradient

/-!
# The cost and reach of nested codes

For `q, b ≥ 2`, a depth-`k` symbol spans `b^k` letters. Exactly `q` of the
`q^(b^k)` words are valid, and a positive population `n` supports depths
through `⌊log_b n⌋`. Restricting a uniform block to the uniform valid words
removes `(b^k - 1) log q` nats. The
second law bounds the heat of such a transition. Each subsequent choice costs
`log q` nats, or `log q / b^k` per letter. Charging the entropy drop once for
each entry gives break-even at `q` total uses for positive depth. At depth zero
the saving and formation cost both vanish.

**THESIS.** Read depth as the number of nested code levels a population of
coupled units can hold. Multiplying the population by `b` supports one more
level. Valid words become exponentially rarer in their span under unassisted
sampling. Once formed, the code becomes exponentially cheaper per letter as
depth increases. Neither this reading nor any identification of particular
systems with particular depths is proved here.
-/

noncomputable section
namespace Unification.CodeDepth

open Landauer SelectionGradient

/-- At each level, label the chosen distinct blocks of child symbols by `Fin q`. -/
abbrev Books (q b : ℕ) := ℕ → (Fin q ↪ (Fin b → Fin q))

/-- A letter position records one child index at each level, starting at the root. -/
abbrev Position (b k : ℕ) := Fin k → Fin b

/-- All letter assignments, including those that violate the codebooks. -/
abbrev Word (q b k : ℕ) := Position b k → Fin q

variable {q b k n : ℕ} (C : Books q b)

/-- Follow a path through the successive codebooks down to a single letter. -/
def expand : (k : ℕ) → Fin q → Word q b k
  | 0, a, _ => a
  | k + 1, a, p => expand k (C k a (p 0)) (Fin.tail p)

/-- The empty path gives one letter at depth zero. Each further index has `b` choices. -/
theorem span (b k : ℕ) : Fintype.card (Position b k) = b ^ k := by
  simp [Position]

/-- There is room for a symbol if its letters can occupy distinct population slots. -/
def Fits (b k n : ℕ) := Nonempty (Position b k ↪ Fin n)

/-- The span is the exact minimum population, including when the population is empty. -/
theorem fits_iff (b k n : ℕ) : Fits b k n ↔ b ^ k ≤ n := by
  rw [Fits, Function.Embedding.nonempty_iff_card_le, span, Fintype.card_fin]

/-- For positive populations the last fitting depth is the integer logarithm. -/
theorem depth_bounds (hb : 1 < b) (hn : 0 < n) (k : ℕ) :
    (Fits b k n ↔ k ≤ Nat.log b n) ∧
    (Nat.log b n = k ↔ b ^ k ≤ n ∧ n < b ^ (k + 1)) :=
  ⟨(fits_iff b k n).trans (Nat.le_log_iff_pow_le hb hn.ne').symm,
    Nat.log_eq_iff (.inr ⟨hb, hn.ne'⟩)⟩

/-- Multiplying a positive population by the branching factor buys exactly one level.
The minimum population for that level grows strictly by the same factor. -/
theorem population_step (hb : 1 < b) (hn : 0 < n) (k : ℕ) :
    Fintype.card (Position b (k + 1)) = b * Fintype.card (Position b k) ∧
    b ^ k < b ^ (k + 1) ∧ Nat.log b (b * n) = Nat.log b n + 1 := by
  rw [span, span, Nat.mul_comm b n]
  exact ⟨pow_succ' b k, Nat.pow_lt_pow_right hb k.lt_succ_self, Nat.log_mul_base hb hn.ne'⟩

/-- Distinct labels expand to distinct words, even when the book changes at every level. -/
theorem expand_injective (k : ℕ) : Function.Injective (expand C k) := by
  induction k with
  | zero =>
    intro a a' h
    exact congrFun h Fin.elim0
  | succ k ih =>
    intro a a' h
    apply (C k).injective
    funext i
    apply ih
    funext p
    simpa only [expand, Fin.cons_zero, Fin.tail_cons] using
      congrFun h (Fin.cons (α := fun _ => Fin b) i p)

/-- The valid words are exactly the expansions of the labels. -/
def valid (k : ℕ) : Finset (Word q b k) := Finset.univ.image (expand C k)

/-- Count valid and unrestricted words at the same depth. -/
theorem word_counts (k : ℕ) :
    (valid C k).card = q ∧ Fintype.card (Word q b k) = q ^ (b ^ k) := by
  simp [valid, Finset.card_image_of_injective _ (expand_injective C k), Word, Position]

/-- Under uniform independent sampling, every word has equal weight. -/
def share {α : Type} [Fintype α] (s : Finset α) : ℝ :=
  (s.card : ℝ) / Fintype.card α

/-- Among blocks of already valid child labels, one book accepts `q` out of `q^b`. -/
theorem step_rarity (hq : 1 < q) (k : ℕ) :
    (Finset.univ.map (C k)).card = q ∧ Fintype.card (Fin b → Fin q) = q ^ b ∧
    share (Finset.univ.map (C k)) = (q : ℝ) / q ^ b ∧
    (q : ℝ) / q ^ b = (q : ℝ) ^ (1 - (b : ℤ)) := by
  have h : (q : ℝ) ≠ 0 := by positivity
  simp [share, zpow_sub₀ h]

/-- From unrestricted letters, the exact fraction is `q^(1 - b^k)`. -/
theorem depth_rarity (hq : 1 < q) (k : ℕ) :
    share (valid C k) = (q : ℝ) / q ^ (b ^ k) ∧
    (q : ℝ) / q ^ (b ^ k) = (q : ℝ) ^ (1 - (↑(b ^ k) : ℤ)) := by
  have h : (q : ℝ) ≠ 0 := by positivity
  rw [share, (word_counts C k).1, (word_counts C k).2, Nat.cast_pow,
    zpow_sub₀ h, zpow_one, zpow_natCast]
  exact ⟨rfl, rfl⟩

/-- Uniform independent letters before selecting a symbol. -/
def source (hq : 1 < q) (b k : ℕ) : ProbDist (Word q b k) :=
  haveI : NeZero q := ⟨by omega⟩
  ProbDist.uniform

/-- Uniform choice among the expanded codewords on the same state space. -/
def formed (hq : 1 < q) (k : ℕ) : ProbDist (Word q b k) :=
  ProbDist.uniformOn (valid C k) (Finset.card_pos.mp (by rw [(word_counts C k).1]; omega))

/-- A choice in the formed code costs the same at every depth. -/
theorem use_cost (hq : 1 < q) (k : ℕ) :
    shannonEntropy (formed C hq k) = Real.log q := by
  rw [formed, shannonEntropy_uniformOn, (word_counts C k).1]

/-- Entropy removed per entry and, in the reuse calculation, the charge for forming it. -/
def formation (q b k : ℕ) : ℝ := ((b : ℝ) ^ k - 1) * Real.log q

/-- Restricting the uniform source to the valid words removes exactly this many nats. -/
theorem entropy_drop (hq : 1 < q) (k : ℕ) :
    shannonEntropy (source hq b k) - shannonEntropy (formed C hq k) = formation q b k := by
  have : NeZero q := ⟨by omega⟩
  unfold source
  rw [shannonEntropy_uniform, (word_counts C k).2, Nat.cast_pow, Real.log_pow,
    Nat.cast_pow, use_cost, formation, sub_mul, one_mul]

/-- For a positive bath and a process satisfying the second law, the specified
uniform initial and final distributions force a heat transfer of at least `kT`
times the entropy drop to the bath. -/
theorem formation_heat (hq : 1 < q) (k : ℕ) {bath : ThermalBath}
    (proc : ThermodynamicProcess (Ω := Word q b k) bath)
    (hi : proc.initial = source hq b k) (hf : proc.final = formed C hq k) :
    bath.kT * formation q b k ≤ proc.heat := by
  have h := heat_ge_of_second_law proc
  rwa [hi, hf, entropy_drop] at h

/-- Read a message as letters indexed by symbol number and position within the symbol. -/
def decode (k m : ℕ) (msg : Fin m → Fin q) (i : Fin m × Position b k) : Fin q :=
  expand C k (msg i.1) i.2

/-- Messages specify distinct blocks of `m * b^k` letters. The log count of
messages is `m * log q` nats, including zero for the empty message. -/
theorem message_size (k m : ℕ) :
    Function.Injective (decode C k m) ∧
    Fintype.card (Fin m × Position b k) = m * b ^ k ∧
    Real.log (Fintype.card (Fin m → Fin q)) = m * Real.log q := by
  refine ⟨?_, by rw [Fintype.card_prod, Fintype.card_fin, span], ?_⟩
  · intro x y h
    funext i
    apply expand_injective C k
    funext p
    exact congrFun h (i, p)
  · simp [Real.log_pow]

/-- For any nonempty message the log count per letter is `log q / b^k`. -/
theorem per_letter (q b k : ℕ) {m : ℕ} (hm : 0 < m) :
    Real.log (Fintype.card (Fin m → Fin q)) / Fintype.card (Fin m × Position b k) =
      Real.log q / (b : ℝ) ^ k := by
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod,
    Nat.cast_mul, Nat.cast_pow, Real.log_pow]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hm.ne')

/-- Description length per letter decreases strictly with depth. -/
theorem rate_strictAnti (hq : 1 < q) (hb : 1 < b) :
    StrictAnti (fun k : ℕ => Real.log q / (b : ℝ) ^ k) := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  intro i j hij
  exact div_lt_div_of_pos_left (Real.log_pos hq') (by positivity) (pow_lt_pow_right₀ hb' hij)

/-- Saving against spelling the letters, after charging for all `q` entries once. -/
def net (q b k u : ℕ) : ℝ :=
  rawCost ((b : ℝ) ^ k * Real.log q) u -
    codeCost (q * formation q b k) (Real.log q) u

/-- The net saving is signed. At depth zero it vanishes for every use count. -/
theorem net_saving (q b k u : ℕ) :
    net q b k u = ((u : ℝ) - q) * ((b : ℝ) ^ k - 1) * Real.log q ∧
    net q b 0 u = 0 := by
  unfold net rawCost codeCost formation
  constructor <;> ring

/-- At positive depth the costs match at exactly `q` total uses, and the saving
is nonnegative from then on. The labels need not be used equally often. -/
theorem break_even (hq : 1 < q) (hb : 1 < b) (hk : 0 < k) (u : ℕ) :
    (net q b k u = 0 ↔ u = q) ∧ (0 ≤ net q b k u ↔ q ≤ u) := by
  have hs : 0 < (b : ℝ) ^ k * Real.log q - Real.log q := by
    rw [← sub_one_mul]
    exact mul_pos (sub_pos.mpr (one_lt_pow₀ (by exact_mod_cast hb) hk.ne'))
      (Real.log_pos (by exact_mod_cast hq))
  have he : breakEven (q * formation q b k) ((b : ℝ) ^ k * Real.log q) (Real.log q) = q := by
    rw [breakEven, div_eq_iff hs.ne', formation, sub_one_mul]
  unfold net
  rw [sub_eq_zero, eq_comm, codeCost_eq_rawCost_iff hs, he, sub_nonneg, le_iff_lt_or_eq,
    codeCost_lt_rawCost_iff hs, codeCost_eq_rawCost_iff hs, he]
  simp [← le_iff_lt_or_eq, eq_comm]

/-- The span and population bounds, valid fractions, formation entropy and heat,
message size and rate, reuse threshold, and exact population step for nested codes. -/
theorem code_depth (hq : 1 < q) (hb : 1 < b) (hn : 0 < n) (k m u : ℕ) :
    (type_of% (span b k)) ∧ (type_of% (fits_iff b k n)) ∧
    (type_of% (depth_bounds hb hn k)) ∧
    (type_of% (word_counts C k)) ∧ (type_of% (step_rarity C hq k)) ∧
    (type_of% (depth_rarity C hq k)) ∧
    (type_of% (entropy_drop C hq k)) ∧
    (∀ {bath : ThermalBath} (proc : ThermodynamicProcess (Ω := Word q b k) bath),
      proc.initial = source hq b k → proc.final = formed C hq k →
      bath.kT * formation q b k ≤ proc.heat) ∧
    (type_of% (message_size C k m)) ∧ (type_of% (use_cost C hq k)) ∧
    (∀ hm : 0 < m, type_of% (per_letter q b k hm)) ∧
    (type_of% (rate_strictAnti hq hb)) ∧
    (type_of% (net_saving q b k u)) ∧
    (∀ hk : 0 < k, type_of% (break_even hq hb hk u)) ∧
    (type_of% (population_step hb hn k)) :=
  ⟨span b k, fits_iff b k n, depth_bounds hb hn k,
    word_counts C k, step_rarity C hq k, depth_rarity C hq k,
    entropy_drop C hq k, fun proc => formation_heat C hq k proc,
    message_size C k m, use_cost C hq k, fun hm => per_letter q b k hm,
    rate_strictAnti hq hb, net_saving q b k u, fun hk => break_even hq hb hk u,
    population_step hb hn k⟩

end Unification.CodeDepth
