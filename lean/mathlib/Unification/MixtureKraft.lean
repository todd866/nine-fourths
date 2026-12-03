import Mathlib.Analysis.Convex.Jensen
import Mathlib.InformationTheory.Coding.Kraft
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Unification.Clocks
import Unification.Landauer
import Unification.LoopsDetermine
import Unification.OrderFinding

/-!
# Mixture Erasure, Prefix-Free Kraft Coding, Infinite Shor Periods, and Loop-Trace Sharpness

This module closes four results connecting registration thermodynamics, variable-length coding,
periodic residue orbits, and loop-trace reconstruction:

1. **Concavity of Shannon entropy and unlabelled-mixture Landauer heat (`SCOUT` #6)**:
   Using strict concavity of `t ↦ -t log t` on `[0, ∞)` (mirroring `Hₛ_concave` in Physlib
   `QuantumInfo/ClassicalInfo/Entropy.lean`, commit `1b49d81f276190985bdbfa272af364e2db43965d`,
   Apache-2.0), Shannon entropy is concave on binary mixtures and finite convex combinations of
   distributions. Combined with `Landauer.erasure_to_pointMass_heat_ge`, erasing an unlabelled
   convex mixture `∑ i, w i • p i` to a point mass in a bath at `kT` dissipates heat at least
   `kT * ∑ i, w i * shannonEntropy (p i)`, with nonnegative Jensen/Holevo preparation gap.
2. **Kraft's inequality and prefix-free variable-length coding bound (`SCOUT` #16)**:
   For any finite binary encoder `code : X → List Bool` whose distinct codewords are prefix-free,
   `∑ x, 2 ^ (-(code x).length : ℤ) ≤ 1` (`kraft_inequality`), and Gibbs' divergence inequality
   gives `shannonEntropy p ≤ log 2 * ∑ x, p x * (code x).length`
   (`shannonEntropy_le_expected_codeLength`). Variable-length prefix-free encoding therefore
   brackets the intrinsic Landauer bound `kT * H(p)` below the cell-reset budget
   `E[length] * kT * log 2`.
3. **Explicit infinite Shor period family (`SCOUT` #12)**:
   By induction on the lifting congruence `5^(2^k) = 1 + 2^(k+2) * (2m + 1)`, the unit `5` in
   `(ZMod (2^n))ˣ` has multiplicative order `2^(n - 2)` for every `n : ℕ`
   (`orderOf_five_zmod_two_pow`), yielding `2^(n - 2)` orthonormal eigenphases in
   `OrderFinding` each observed with Born probability `1 / 2^(n - 2)`.
4. **Sharpness counterexamples for `LoopsDetermine` (`SCOUT` #2)**:
   - `nilpotent_wordTrace_eq_zero_not_conj`: the `2 × 2` nilpotent Jordan block `E₀₁` and `0`
     agree on every word trace (including the empty word `[]`) yet are not `GL₂(ℂ)`-conjugate,
     showing `SemisimpleWordAction` cannot be omitted.
   - `perm_wordTrace_eq_not_sameClockOrbit`: `diag(1, 2)` and `diag(2, 1)` have identical word
     traces and are conjugate by coordinate swap, yet lie in distinct `Clocks.shiftAction`
     diagonal gauge orbits.
-/

namespace Unification.MixtureKraft

open Matrix
open scoped BigOperators

/-! ### Section 1: Concavity of Shannon entropy and unlabelled-mixture Landauer heat -/

section EntropyConcavity

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

/-- Strict concavity of `t ↦ -t * Real.log t` on `[0, ∞)`. -/
theorem negMulLog_strictConcaveOn :
    StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => -t * Real.log t) :=
  Real.strictConcaveOn_negMulLog

/-- Concavity of `t ↦ -t * Real.log t` on `[0, ∞)`. -/
theorem negMulLog_concaveOn :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => -t * Real.log t) :=
  Real.concaveOn_negMulLog

/-- Pointwise binary concavity of `Real.negMulLog` on `[0, ∞)`. -/
theorem negMulLog_mix_ge {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * Real.negMulLog a + (1 - t) * Real.negMulLog b ≤
      Real.negMulLog (t * a + (1 - t) * b) := by
  have h := Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
    ht0 (sub_nonneg.mpr ht1) (by ring)
  simpa only [smul_eq_mul] using h

/-- Pointwise finite-sum Jensen concavity of `Real.negMulLog` on `[0, ∞)`. -/
theorem negMulLog_finset_sum_ge {α : Type*} (s : Finset α) {w x : α → ℝ}
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∑ i ∈ s, w i * Real.negMulLog (x i) ≤ Real.negMulLog (∑ i ∈ s, w i * x i) := by
  simpa only [smul_eq_mul] using
    Real.concaveOn_negMulLog.le_map_sum hw0 hw1 fun i hi => Set.mem_Ici.mpr (hx i hi)

/-- Binary convex mixture `t • p + (1 - t) • q` of two finite probability distributions. -/
def mixDist {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (p q : Landauer.ProbDist Ω) : Landauer.ProbDist Ω where
  prob ω := t * p.prob ω + (1 - t) * q.prob ω
  nonneg ω := add_nonneg (mul_nonneg ht0 (p.nonneg ω))
    (mul_nonneg (sub_nonneg.mpr ht1) (q.nonneg ω))
  sum_eq_one := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      p.sum_eq_one, q.sum_eq_one]
    ring

/-- Finite convex mixture `∑ i, w i • p i` of distributions `p : ι → ProbDist Ω` with
nonnegative weights summing to `1`. -/
def weightedMix (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i : ι, w i = 1)
    (p : ι → Landauer.ProbDist Ω) : Landauer.ProbDist Ω where
  prob ω := ∑ i : ι, w i * (p i).prob ω
  nonneg ω := Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) ((p i).nonneg ω)
  sum_eq_one := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, Landauer.ProbDist.sum_eq_one, mul_one]
    exact hw1

/-- Concavity of Shannon entropy on binary mixtures (adapted from `Hₛ_concave` in Physlib
`QuantumInfo/ClassicalInfo/Entropy.lean`, Apache-2.0):
`t * S(p) + (1 - t) * S(q) ≤ S(t • p + (1 - t) • q)`. -/
theorem shannonEntropy_mix_ge {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (p q : Landauer.ProbDist Ω) :
    t * Landauer.shannonEntropy p + (1 - t) * Landauer.shannonEntropy q ≤
      Landauer.shannonEntropy (mixDist ht0 ht1 p q) := by
  unfold Landauer.shannonEntropy mixDist
  dsimp only
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun ω _ => negMulLog_mix_ge (p.nonneg ω) (q.nonneg ω) ht0 ht1

/-- Concavity of Shannon entropy on finite convex combinations:
`∑ i, w i * S(p i) ≤ S(∑ i, w i • p i)`. -/
theorem shannonEntropy_weightedMix_ge (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i : ι, w i = 1) (p : ι → Landauer.ProbDist Ω) :
    ∑ i : ι, w i * Landauer.shannonEntropy (p i) ≤
      Landauer.shannonEntropy (weightedMix w hw0 hw1 p) := by
  unfold Landauer.shannonEntropy weightedMix
  dsimp only
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun ω _ =>
    negMulLog_finset_sum_ge Finset.univ (fun i _ => hw0 i) hw1 (fun i _ => (p i).nonneg ω)

/-- Nonnegativity of the classical Jensen / Holevo / mutual-information gap of an ensemble:
`0 ≤ S(∑ i, w i • p i) - ∑ i, w i * S(p i)`. -/
theorem shannonEntropy_mixture_gap_nonneg (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i : ι, w i = 1) (p : ι → Landauer.ProbDist Ω) :
    0 ≤ Landauer.shannonEntropy (weightedMix w hw0 hw1 p) -
      ∑ i : ι, w i * Landauer.shannonEntropy (p i) :=
  sub_nonneg.mpr (shannonEntropy_weightedMix_ge w hw0 hw1 p)

/-- **Unlabelled-mixture Landauer erasure bound (`SCOUT` #6).**
Erasing an unlabelled convex mixture `∑ i, w i • p i` to a deterministic point mass `ω₀`
in a thermal bath at scale `kT` dissipates heat at least the weighted mean of the component
entropies `kT * ∑ i, w i * S(p i)`, even when the component preparations are biased or
have overlapping supports. -/
theorem mixture_erasure_heat_ge [DecidableEq Ω] {bath : Landauer.ThermalBath}
    (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i : ι, w i = 1)
    (p : ι → Landauer.ProbDist Ω) (ω₀ : Ω)
    (proc : Landauer.ThermodynamicProcess (Ω := Ω) bath)
    (hinit : proc.initial = weightedMix w hw0 hw1 p)
    (hfinal : proc.final = Landauer.ProbDist.pointMass ω₀) :
    bath.kT * (∑ i : ι, w i * Landauer.shannonEntropy (p i)) ≤ proc.heat := by
  have herase := Landauer.erasure_to_pointMass_heat_ge proc ω₀ hfinal
  rw [hinit] at herase
  have hconc := mul_le_mul_of_nonneg_left
    (shannonEntropy_weightedMix_ge w hw0 hw1 p) bath.kT_pos.le
  exact hconc.trans herase

/-- Binary-mixture specialization of `mixture_erasure_heat_ge`. -/
theorem binary_mixture_erasure_heat_ge [DecidableEq Ω] {bath : Landauer.ThermalBath}
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (p q : Landauer.ProbDist Ω) (ω₀ : Ω)
    (proc : Landauer.ThermodynamicProcess (Ω := Ω) bath)
    (hinit : proc.initial = mixDist ht0 ht1 p q)
    (hfinal : proc.final = Landauer.ProbDist.pointMass ω₀) :
    bath.kT * (t * Landauer.shannonEntropy p + (1 - t) * Landauer.shannonEntropy q) ≤
      proc.heat := by
  have herase := Landauer.erasure_to_pointMass_heat_ge proc ω₀ hfinal
  rw [hinit] at herase
  have hconc := mul_le_mul_of_nonneg_left (shannonEntropy_mix_ge ht0 ht1 p q) bath.kT_pos.le
  exact hconc.trans herase

end EntropyConcavity

/-! ### Section 2: Kraft's inequality and prefix-free variable-length coding bound -/

section KraftCoding

variable {X : Type*} [Fintype X]

omit [Fintype X] in
/-- Any prefix-free encoder (`∀ x ≠ y, ¬ code x <+: code y`) is automatically injective. -/
theorem injective_of_prefixFree {α : Type*} {code : X → List α}
    (hpref : ∀ x y : X, x ≠ y → ¬ List.IsPrefix (code x) (code y)) :
    Function.Injective code := by
  intro x y hxy
  by_contra hne
  exact hpref x y hne (hxy ▸ List.prefix_refl _)

/-- **Kraft's inequality (`SCOUT` #16).**
For any finite prefix-free binary encoder `code : X → List Bool`,
`∑ x : X, 2 ^ (-(code x).length : ℤ) ≤ 1`. -/
theorem kraft_inequality (code : X → List Bool)
    (hpref : ∀ x y : X, x ≠ y → ¬ List.IsPrefix (code x) (code y)) :
    ∑ x : X, (2 : ℝ) ^ (-((code x).length : ℤ)) ≤ 1 := by
  classical
  have hinj : Function.Injective code := injective_of_prefixFree hpref
  let S : Finset (List Bool) := Finset.univ.image code
  have hS : InformationTheory.IsPrefixFree (S : Set (List Bool)) := by
    intro u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨y, _, rfl⟩
    by_contra hne
    have hxy : x ≠ y := fun h => hne (congrArg code h)
    exact hpref x y hxy huv
  have hkraft := hS.finsetSum_one_div_card_pow_length_le_one
  rw [Finset.sum_image (fun x _ y _ hxy => hinj hxy)] at hkraft
  have hterm : ∀ x : X,
      (2 : ℝ) ^ (-((code x).length : ℤ)) =
        (1 / (Fintype.card Bool : ℝ)) ^ (code x).length := by
    intro x
    rw [Fintype.card_bool, Nat.cast_ofNat, _root_.zpow_neg, zpow_natCast, one_div, inv_pow]
  simp_rw [hterm]
  exact hkraft

/-- **Gibbs' cross-entropy bound for positive sub-normalized weights.**
If `q : X → ℝ` satisfies `0 < q x` and `∑ x, q x ≤ 1`, then for every distribution `p`,
`S(p) ≤ - ∑ x, p(x) log q(x)` (equivalently `0 ≤ ∑ x, p(x) log(p(x) / q(x))`). -/
theorem shannonEntropy_le_neg_sum_mul_log (p : Landauer.ProbDist X)
    {q : X → ℝ} (hq_pos : ∀ x : X, 0 < q x) (hq_sum : ∑ x : X, q x ≤ 1) :
    Landauer.shannonEntropy p ≤ - ∑ x : X, p.prob x * Real.log (q x) := by
  have hpoint : ∀ x : X,
      Real.negMulLog (p.prob x) ≤ (q x - p.prob x) - p.prob x * Real.log (q x) := by
    intro x
    have hqne : q x ≠ 0 := (hq_pos x).ne'
    have hdiv_nn : 0 ≤ p.prob x / q x := div_nonneg (p.nonneg x) (hq_pos x).le
    have hsplit : Real.negMulLog (p.prob x) =
        q x * Real.negMulLog (p.prob x / q x) +
          (p.prob x / q x) * Real.negMulLog (q x) := by
      have hpq : (p.prob x / q x) * q x = p.prob x := div_mul_cancel₀ (p.prob x) hqne
      conv_lhs => rw [← hpq]
      exact Real.negMulLog_mul (p.prob x / q x) (q x)
    have h1 : q x * Real.negMulLog (p.prob x / q x) ≤ q x - p.prob x := by
      have hub := mul_le_mul_of_nonneg_left (Real.negMulLog_le_one_sub_self hdiv_nn) (hq_pos x).le
      have hsimp : q x * (1 - p.prob x / q x) = q x - p.prob x := by
        field_simp [hqne]
      linarith
    have h2 : (p.prob x / q x) * Real.negMulLog (q x) = - (p.prob x * Real.log (q x)) := by
      rw [Real.negMulLog]
      field_simp [hqne]
    linarith
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpoint x
  unfold Landauer.shannonEntropy
  calc
    ∑ x : X, Real.negMulLog (p.prob x)
      ≤ ∑ x : X, ((q x - p.prob x) - p.prob x * Real.log (q x)) := hsum
    _ = (∑ x : X, q x) - (∑ x : X, p.prob x) - ∑ x : X, p.prob x * Real.log (q x) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    _ ≤ 1 - 1 - ∑ x : X, p.prob x * Real.log (q x) := by
        rw [p.sum_eq_one]
        linarith
    _ = - ∑ x : X, p.prob x * Real.log (q x) := by ring

/-- **Gibbs' divergence inequality (`0 ≤ ∑ x, p(x) log(p(x) / q(x))`).** -/
theorem gibbs_divergence_nonneg (p : Landauer.ProbDist X)
    {q : X → ℝ} (hq_pos : ∀ x : X, 0 < q x) (hq_sum : ∑ x : X, q x ≤ 1) :
    0 ≤ ∑ x : X, p.prob x * Real.log (p.prob x / q x) := by
  have hcross := shannonEntropy_le_neg_sum_mul_log p hq_pos hq_sum
  rw [Landauer.shannonEntropy_eq_neg_sum] at hcross
  have hterm : ∀ x : X,
      p.prob x * Real.log (p.prob x / q x) =
        p.prob x * Real.log (p.prob x) - p.prob x * Real.log (q x) := by
    intro x
    by_cases hp0 : p.prob x = 0
    · simp [hp0]
    · rw [Real.log_div hp0 (hq_pos x).ne']
      ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  linarith

/-- Expected codeword length `L̄ = ∑ x, p(x) |code(x)|` of a binary encoder. -/
def expectedCodeLength (p : Landauer.ProbDist X) (code : X → List Bool) : ℝ :=
  ∑ x : X, p.prob x * ((code x).length : ℝ)

/-- **Shannon source-coding lower bound (`SCOUT` #16).**
For any distribution `p` and prefix-free binary code `code : X → List Bool`,
`shannonEntropy p ≤ Real.log 2 * ∑ x, p(x) * (code x).length`. -/
theorem shannonEntropy_le_expected_codeLength (p : Landauer.ProbDist X)
    (code : X → List Bool)
    (hpref : ∀ x y : X, x ≠ y → ¬ List.IsPrefix (code x) (code y)) :
    Landauer.shannonEntropy p ≤ Real.log 2 * ∑ x : X, p.prob x * ((code x).length : ℝ) := by
  let q : X → ℝ := fun x => (2 : ℝ) ^ (-((code x).length : ℤ))
  have hq_pos : ∀ x : X, 0 < q x := fun x => zpow_pos (by norm_num : (0 : ℝ) < 2) _
  have hq_sum : ∑ x : X, q x ≤ 1 := kraft_inequality code hpref
  have hbound := shannonEntropy_le_neg_sum_mul_log p hq_pos hq_sum
  have hlog : - ∑ x : X, p.prob x * Real.log (q x) =
      Real.log 2 * ∑ x : X, p.prob x * ((code x).length : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [q]
    rw [Real.log_zpow]
    push_cast
    ring
  rwa [hlog] at hbound

/-- **Thermodynamic bracket for variable-length prefix-free coding (`SCOUT` #16).**
Erasing a source `p` to a point mass `x₀` in a bath at `kT` requires at least `kT * S(p)`
of heat by Landauer's principle, while cell-by-cell resetting of its prefix-free codeword
bits at per-bit heat `qBit ≤ kT * log 2` (the reversible Landauer bit limit) dissipates
expected heat at most `expectedCodeLength p code * (kT * log 2)` — and the intrinsic bound
`kT * S(p)` never exceeds that variable-length bit-reset budget. -/
theorem prefixFree_erasure_heat_bracket [DecidableEq X] {bath : Landauer.ThermalBath}
    (p : Landauer.ProbDist X) (code : X → List Bool)
    (hpref : ∀ x y : X, x ≠ y → ¬ List.IsPrefix (code x) (code y))
    (x₀ : X) (proc : Landauer.ThermodynamicProcess (Ω := X) bath)
    (hinit : proc.initial = p) (hfinal : proc.final = Landauer.ProbDist.pointMass x₀)
    {qBit : ℝ} (hqBit : qBit ≤ bath.kT * Real.log 2) :
    bath.kT * Landauer.shannonEntropy p ≤ proc.heat ∧
      bath.kT * Landauer.shannonEntropy p ≤
        expectedCodeLength p code * (bath.kT * Real.log 2) ∧
      (∑ x : X, p.prob x * (((code x).length : ℝ) * qBit)) ≤
        expectedCodeLength p code * (bath.kT * Real.log 2) := by
  have herase := Landauer.erasure_to_pointMass_heat_ge proc x₀ hfinal
  rw [hinit] at herase
  have hcode := mul_le_mul_of_nonneg_left
    (shannonEntropy_le_expected_codeLength p code hpref) bath.kT_pos.le
  have hL_nonneg : 0 ≤ expectedCodeLength p code :=
    Finset.sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (Nat.cast_nonneg _)
  refine ⟨herase, ?_, ?_⟩
  · unfold expectedCodeLength
    linarith
  · have hfactor : (∑ x : X, p.prob x * (((code x).length : ℝ) * qBit)) =
        expectedCodeLength p code * qBit := by
      unfold expectedCodeLength
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hfactor]
    exact mul_le_mul_of_nonneg_left hqBit hL_nonneg

end KraftCoding

/-! ### Section 3: Explicit infinite Shor period family (`5 mod 2^n`) -/

section FiveModTwoPow

/-- Inductive 2-adic lifting identity: for every `k : ℕ`,
`5 ^ (2 ^ k) = 1 + 2 ^ (k + 2) * (2 * m + 1)` for some `m : ℕ`, so in particular
`5 ^ (2 ^ k) ≡ 1 + 2 ^ (k + 2) (mod 2 ^ (k + 3))`. -/
theorem five_pow_two_pow_lifting (k : ℕ) :
    ∃ m : ℕ, 5 ^ (2 ^ k) = 1 + 2 ^ (k + 2) * (2 * m + 1) := by
  induction k with
  | zero =>
      exact ⟨0, by norm_num⟩
  | succ k ih =>
      rcases ih with ⟨m, hm⟩
      refine ⟨m + 2 ^ k * (2 * m + 1) ^ 2, ?_⟩
      calc
        5 ^ (2 ^ (k + 1))
          = (5 ^ (2 ^ k)) ^ 2 := by rw [pow_succ, pow_mul]
        _ = (1 + 2 ^ (k + 2) * (2 * m + 1)) ^ 2 := by rw [hm]
        _ = 1 + 2 ^ (k + 1 + 2) * (2 * (m + 2 ^ k * (2 * m + 1) ^ 2) + 1) := by ring

/-- Modular congruence consequence of `five_pow_two_pow_lifting`:
`5 ^ (2 ^ k) ≡ 1 + 2 ^ (k + 2) [MOD 2 ^ (k + 3)]`. -/
theorem five_pow_two_pow_modEq (k : ℕ) :
    5 ^ (2 ^ k) ≡ 1 + 2 ^ (k + 2) [MOD 2 ^ (k + 3)] := by
  rcases five_pow_two_pow_lifting k with ⟨m, hm⟩
  rw [Nat.ModEq]
  have hsplit : 1 + 2 ^ (k + 2) * (2 * m + 1) = (1 + 2 ^ (k + 2)) + 2 ^ (k + 3) * m := by
    ring
  rw [hm, hsplit, Nat.add_mul_mod_self_left]

/-- The residue `5` viewed as a unit in `(ZMod (2 ^ n))ˣ` for every `n : ℕ`. -/
def fiveUnit (n : ℕ) : (ZMod (2 ^ n))ˣ :=
  ZMod.unitOfCoprime 5 ((by decide : Nat.Coprime 5 2).pow_right n)

@[simp]
theorem coe_fiveUnit (n : ℕ) : ((fiveUnit n : (ZMod (2 ^ n))ˣ) : ZMod (2 ^ n)) = 5 :=
  ZMod.coe_unitOfCoprime 5 _

/-- **Explicit infinite Shor period family (`SCOUT` #12, ring form).**
In `ZMod (2 ^ n)`, `orderOf (5 : ZMod (2 ^ n)) = 2 ^ (n - 2)` for all `n : ℕ`
(with natural subtraction, giving `1` for `n ≤ 2` and `2 ^ (n - 2)` for `n ≥ 2`). -/
theorem orderOf_five_zmod_two_pow_ring (n : ℕ) :
    orderOf (5 : ZMod (2 ^ n)) = 2 ^ (n - 2) := by
  match n with
  | 0 =>
      have h1 : (5 : ZMod (2 ^ 0)) = 1 := by decide
      simp [h1]
  | 1 =>
      have h1 : (5 : ZMod (2 ^ 1)) = 1 := by decide
      simp [h1]
  | k + 2 =>
      simpa using ZMod.orderOf_five k

/-- **Explicit infinite Shor period family (`SCOUT` #12, unit-group form).**
In `(ZMod (2 ^ n))ˣ`, the unit `5` has exact order `2 ^ (n - 2)` for every `n : ℕ`
(derived directly from the inductive 2-adic lifting `five_pow_two_pow_lifting`). -/
theorem orderOf_five_zmod_two_pow (n : ℕ) :
    orderOf (fiveUnit n) = 2 ^ (n - 2) := by
  rw [← orderOf_units, coe_fiveUnit]
  match n with
  | 0 =>
      have h1 : (5 : ZMod (2 ^ 0)) = 1 := by decide
      simp [h1]
  | 1 =>
      have h1 : (5 : ZMod (2 ^ 1)) = 1 := by decide
      simp [h1]
  | 2 =>
      have h1 : (5 : ZMod (2 ^ 2)) = 1 := by decide
      simp [h1]
  | k + 3 =>
      apply orderOf_eq_prime_pow
      · rcases five_pow_two_pow_lifting k with ⟨m, hm⟩
        intro h1
        have hcast : ((5 ^ (2 ^ k) : ℕ) : ZMod (2 ^ (k + 3))) = 1 := by
          simpa using h1
        rw [hm, Nat.cast_add, Nat.cast_one, add_eq_left] at hcast
        have hdvd : 2 ^ (k + 3) ∣ 2 ^ (k + 2) * (2 * m + 1) :=
          (ZMod.natCast_eq_zero_iff _ _).mp hcast
        have hpow : 2 ^ (k + 3) = 2 ^ (k + 2) * 2 := by ring
        rw [hpow] at hdvd
        have h2 : 2 ∣ 2 * m + 1 :=
          (Nat.mul_dvd_mul_iff_left (pos_iff_ne_zero.mpr (pow_ne_zero _ two_ne_zero))).mp hdvd
        omega
      · rcases five_pow_two_pow_lifting (k + 1) with ⟨m, hm⟩
        have hcast : ((5 ^ (2 ^ (k + 1)) : ℕ) : ZMod (2 ^ (k + 3))) =
            (5 : ZMod (2 ^ (k + 3))) ^ (2 ^ (k + 1)) := by
          push_cast
          rfl
        rw [← hcast, hm, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
          show k + 1 + 2 = k + 3 by omega, ZMod.natCast_self, zero_mul, add_zero]

/-- Any unit `u : (ZMod (2 ^ n))ˣ` coercing to `5` has `orderOf u = 2 ^ (n - 2)`. -/
theorem orderOf_unit_eq_five_zmod_two_pow {n : ℕ} (u : (ZMod (2 ^ n))ˣ)
    (hu : (u : ZMod (2 ^ n)) = 5) :
    orderOf u = 2 ^ (n - 2) := by
  have heq : u = fiveUnit n := Units.ext (hu.trans (coe_fiveUnit n).symm)
  rw [heq, orderOf_five_zmod_two_pow]

/-- **Order-finding specialization to `5 mod 2^n` (`SCOUT` #12).**
For every `n : ℕ`, the modular-multiplication operator for `5 mod 2^n` has `2 ^ (n - 2)`
orthonormal orbit eigenphases in `EuclideanSpace ℂ (ZMod (2 ^ n))`, and measuring the
initial ket `|1⟩` in each eigenphase projector yields exact Born probability
`1 / 2 ^ (n - 2)`. -/
theorem five_zmod_two_pow_orderFinding_born (n : ℕ) :
    have : NeZero (2 ^ n) := ⟨pow_ne_zero n two_ne_zero⟩
    Fintype.card (Fin (orderOf (fiveUnit n))) = 2 ^ (n - 2) ∧
      Orthonormal ℂ (OrderFinding.normalizedOrbitFourierVector (fiveUnit n)) ∧
      ∀ s : Fin (orderOf (fiveUnit n)),
        let ψ := EuclideanSpace.single (1 : ZMod (2 ^ n)) (1 : ℂ)
        let e := OrderFinding.normalizedOrbitFourierVector (fiveUnit n) s
        (Matrix.vecMulVec ψ.ofLp (star ψ.ofLp) * Matrix.vecMulVec e.ofLp (star e.ofLp)).trace =
          1 / ((2 : ℂ) ^ (n - 2)) := by
  have : NeZero (2 ^ n) := ⟨pow_ne_zero n two_ne_zero⟩
  refine ⟨by rw [Fintype.card_fin, orderOf_five_zmod_two_pow],
    OrderFinding.normalizedOrbitFourierVector_orthonormal (fiveUnit n), fun s => ?_⟩
  dsimp only
  rw [OrderFinding.orbitPhase_born_probability (fiveUnit n) s,
    orderOf_five_zmod_two_pow, Nat.cast_pow, Nat.cast_ofNat]

end FiveModTwoPow

/-! ### Section 4: Sharpness counterexamples for `LoopsDetermine` -/

section LoopsDetermineSharpness

/-- The `2 × 2` nilpotent Jordan block `E₀₁` with a single `1` in entry `(0, 1)`. -/
def nilpotentBlock : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.single 0 1 (1 : ℂ)

theorem nilpotentBlock_mul_self : nilpotentBlock * nilpotentBlock = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nilpotentBlock, Matrix.mul_apply, Fin.sum_univ_two]

theorem nilpotentBlock_ne_zero : nilpotentBlock ≠ 0 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [nilpotentBlock] at h01

private theorem nilpotentBlock_word_prod_trace (w : List Unit) :
    ((w.map fun _ => nilpotentBlock).prod).trace =
      ((w.map fun _ => (0 : Matrix (Fin 2) (Fin 2) ℂ)).prod).trace := by
  rcases w with _ | ⟨_, _ | ⟨_, ws⟩⟩
  · simp
  · simp [nilpotentBlock, Matrix.trace]
  · rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
      List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
      ← Matrix.mul_assoc, nilpotentBlock_mul_self, Matrix.zero_mul, Matrix.zero_mul]

/-- **Nonsemisimple sharpness counterexample for `LoopsDetermine` (`SCOUT` #2).**
On `Fin 2`, `N = Matrix.single 0 1 (1 : ℂ)` and `0` have identical `Quantum.wordTrace`
evaluations on every word `w : List Unit` (including `[]`, where both have trace `2`, and
all nonempty words, where both have trace `0`), yet no invertible `P ∈ GL₂(ℂ)` conjugates
`0` to `N`. Thus `SemisimpleWordAction` in `LoopsDetermine.loopRecords_determine_up_to_conjugacy`
cannot be dropped. -/
theorem nilpotent_wordTrace_eq_zero_not_conj :
    (∀ w : List Unit,
      MvPolynomial.eval
          (fun x : Quantum.Entry Unit (Fin 2) => nilpotentBlock x.2.1 x.2.2)
          (Quantum.wordTrace w) =
        MvPolynomial.eval
          (fun x : Quantum.Entry Unit (Fin 2) => (0 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2)
          (Quantum.wordTrace w)) ∧
    (¬ ∃ P : (Matrix (Fin 2) (Fin 2) ℂ)ˣ,
      nilpotentBlock =
        (P : Matrix (Fin 2) (Fin 2) ℂ) * 0 * (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hmatOf : ∀ C : Matrix (Fin 2) (Fin 2) ℂ, (Matrix.of fun i j => C i j) = C :=
    fun _ => rfl
  refine ⟨fun w => ?_, ?_⟩
  · simp only [Quantum.eval_wordTrace, hmatOf]
    exact nilpotentBlock_word_prod_trace w
  · rintro ⟨P, hP⟩
    rw [Matrix.mul_zero, Matrix.zero_mul] at hP
    exact nilpotentBlock_ne_zero hP

/-- Distinct `2 × 2` diagonal matrices `diag(1, 2)` and `diag(2, 1)`. -/
def diag12 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 2]

/-- Swapped `2 × 2` diagonal matrix `diag(2, 1)`. -/
def diag21 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, 1]

/-- Coordinate-swap permutation matrix in `GL₂(ℂ)`. -/
def swapUnit : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
  Units.mkOfMulEqOne
    ((Equiv.swap (0 : Fin 2) 1).permMatrix ℂ)
    ((Equiv.swap (0 : Fin 2) 1).permMatrix ℂ)
    (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, PEquiv.toMatrix])

/-- **Permutation-vs-diagonal-clock sharpness counterexample (`SCOUT` #2).**
`diag(1, 2)` and `diag(2, 1)` have identical `Quantum.wordTrace` evaluations for every word
and are conjugate in `GL₂(ℂ)` (via `swapUnit`), yet they do **not** lie in the same
`Clocks.shiftAction` diagonal clock orbit (`Clocks.SameOrbit`), because diagonal clock shifts
preserve each vertex's `1`-cycle (`diagEntry`) individually rather than permuting vertices. -/
theorem perm_wordTrace_eq_not_sameClockOrbit :
    (diag21 =
      (swapUnit : Matrix (Fin 2) (Fin 2) ℂ) * diag12 *
        (↑(swapUnit⁻¹) : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    (∀ w : List Unit,
      MvPolynomial.eval
          (fun x : Quantum.Entry Unit (Fin 2) => diag12 x.2.1 x.2.2)
          (Quantum.wordTrace w) =
        MvPolynomial.eval
          (fun x : Quantum.Entry Unit (Fin 2) => diag21 x.2.1 x.2.2)
          (Quantum.wordTrace w)) ∧
    ¬ Clocks.SameOrbit diag12 diag21 := by
  have hconj :
      diag21 =
        (swapUnit : Matrix (Fin 2) (Fin 2) ℂ) * diag12 *
          (↑(swapUnit⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hinv : (↑(swapUnit⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) = (swapUnit : Matrix (Fin 2) (Fin 2) ℂ) :=
      rfl
    rw [hinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diag12, diag21, swapUnit, Units.mkOfMulEqOne, Matrix.mul_apply, Fin.sum_univ_two,
        PEquiv.toMatrix]
  refine ⟨hconj, fun w => ?_, ?_⟩
  · have hmatOf : ∀ C : Matrix (Fin 2) (Fin 2) ℂ, (Matrix.of fun i j => C i j) = C :=
      fun _ => rfl
    simp only [Quantum.eval_wordTrace, hmatOf]
    have hprod :
        ∀ ws : List Unit,
          (ws.map fun _ => diag21).prod =
            (swapUnit : Matrix (Fin 2) (Fin 2) ℂ) * (ws.map fun _ => diag12).prod *
              (↑(swapUnit⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) := by
      intro ws
      induction ws with
      | nil => simp
      | cons _ ws ih =>
          rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ih, hconj]
          calc
            (swapUnit : Matrix (Fin 2) (Fin 2) ℂ) * diag12 * ↑(swapUnit⁻¹) *
                ((swapUnit : Matrix (Fin 2) (Fin 2) ℂ) * (ws.map fun _ => diag12).prod *
                  ↑(swapUnit⁻¹))
              = (swapUnit : Matrix (Fin 2) (Fin 2) ℂ) * diag12 *
                  ((↑(swapUnit⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) * swapUnit) *
                  (ws.map fun _ => diag12).prod * ↑(swapUnit⁻¹) := by
                    simp only [Matrix.mul_assoc]
            _ = (swapUnit : Matrix (Fin 2) (Fin 2) ℂ) *
                  (diag12 * (ws.map fun _ => diag12).prod) * ↑(swapUnit⁻¹) := by
                    simp [Matrix.mul_assoc]
    rw [hprod w, Matrix.trace_mul_cycle, Units.inv_mul, Matrix.one_mul]
  · rintro ⟨u, hu⟩
    have hd := Clocks.diagEntry_shiftAction u diag12 0
    rw [hu] at hd
    simp [Clocks.diagEntry, diag12, diag21] at hd

end LoopsDetermineSharpness

end Unification.MixtureKraft

#print axioms Unification.MixtureKraft.negMulLog_strictConcaveOn
#print axioms Unification.MixtureKraft.negMulLog_concaveOn
#print axioms Unification.MixtureKraft.negMulLog_mix_ge
#print axioms Unification.MixtureKraft.negMulLog_finset_sum_ge
#print axioms Unification.MixtureKraft.shannonEntropy_mix_ge
#print axioms Unification.MixtureKraft.shannonEntropy_weightedMix_ge
#print axioms Unification.MixtureKraft.shannonEntropy_mixture_gap_nonneg
#print axioms Unification.MixtureKraft.mixture_erasure_heat_ge
#print axioms Unification.MixtureKraft.binary_mixture_erasure_heat_ge
#print axioms Unification.MixtureKraft.injective_of_prefixFree
#print axioms Unification.MixtureKraft.kraft_inequality
#print axioms Unification.MixtureKraft.shannonEntropy_le_neg_sum_mul_log
#print axioms Unification.MixtureKraft.gibbs_divergence_nonneg
#print axioms Unification.MixtureKraft.shannonEntropy_le_expected_codeLength
#print axioms Unification.MixtureKraft.prefixFree_erasure_heat_bracket
#print axioms Unification.MixtureKraft.five_pow_two_pow_lifting
#print axioms Unification.MixtureKraft.five_pow_two_pow_modEq
#print axioms Unification.MixtureKraft.coe_fiveUnit
#print axioms Unification.MixtureKraft.orderOf_five_zmod_two_pow_ring
#print axioms Unification.MixtureKraft.orderOf_five_zmod_two_pow
#print axioms Unification.MixtureKraft.orderOf_unit_eq_five_zmod_two_pow
#print axioms Unification.MixtureKraft.five_zmod_two_pow_orderFinding_born
#print axioms Unification.MixtureKraft.nilpotentBlock_mul_self
#print axioms Unification.MixtureKraft.nilpotentBlock_ne_zero
#print axioms Unification.MixtureKraft.nilpotentBlock_word_prod_trace
#print axioms Unification.MixtureKraft.nilpotent_wordTrace_eq_zero_not_conj
#print axioms Unification.MixtureKraft.perm_wordTrace_eq_not_sameClockOrbit
