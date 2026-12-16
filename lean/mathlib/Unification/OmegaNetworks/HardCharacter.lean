-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardCone
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.NNReal.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.Congruence.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.Compact

/-! # The projective maps and frozen affine slices -/

noncomputable section

namespace Unification.OmegaNetworks.TensorSpectrum

open Set

variable {S : Type*} [CommMonoidWithZero S]

/-- The normalized multiplication map. -/
def projective (z : S) (f : S → ℝ) : S → ℝ :=
  fun x => f (z * x) / f z

/-- Freeze the eigenvalue as a real constant, retaining affine equations. -/
def eigenSlice (z : S) (c : ℝ) : Set (S → ℝ) :=
  {f | ∀ x, f (z * x) = c * f x}

/-- The original nonlinear multiplicativity equations for one multiplier. -/
def multiplicativeSet (z : S) : Set (S → ℝ) :=
  {f | ∀ x, f (z * x) = f z * f x}

theorem projective_one (z : S) (f : S → ℝ) (hz : f z ≠ 0) :
    projective z f 1 = 1 := by
  simp [projective, hz]

theorem projective_zero (z : S) (f : S → ℝ) (hzero : f 0 = 0) :
    projective z f 0 = 0 := by
  simp [projective, hzero]

theorem projective_fixed_iff (z : S) (f : S → ℝ) (hz : f z ≠ 0) :
    projective z f = f ↔ f ∈ multiplicativeSet z := by
  constructor
  · intro h x
    have hx := congrFun h x
    change f (z * x) / f z = f x at hx
    exact (div_eq_iff hz).mp hx |>.trans (mul_comm _ _)
  · intro h
    funext x
    change f (z * x) / f z = f x
    rw [h x, mul_div_cancel_left₀ _ hz]

theorem continuousOn_projective (z : S) (K : Set (S → ℝ))
    (hz : ∀ f ∈ K, f z ≠ 0) : ContinuousOn (projective z) K := by
  apply continuousOn_pi.2
  intro x
  exact (continuous_apply (z * x)).continuousOn.div
    (continuous_apply z).continuousOn hz

theorem eigenSlice_isClosed (z : S) (c : ℝ) : IsClosed (eigenSlice z c) := by
  have h : eigenSlice z c = ⋂ x : S, {f : S → ℝ | f (z * x) = c * f x} := by
    ext f
    simp only [eigenSlice, mem_ofPred_eq, mem_iInter]
  rw [h]
  exact isClosed_iInter fun x =>
    isClosed_eq (continuous_apply (z * x)) (continuous_const.mul (continuous_apply x))

theorem eigenSlice_convex (z : S) (c : ℝ) : Convex ℝ (eigenSlice z c) := by
  intro f hf g hg a b _ _ _ x
  change a * f (z * x) + b * g (z * x) = c * (a * f x + b * g x)
  rw [hf x, hg x]
  ring

theorem multiplicativeSet_isClosed (z : S) : IsClosed (multiplicativeSet z) := by
  have h : multiplicativeSet z =
      ⋂ x : S, {f : S → ℝ | f (z * x) = f z * f x} := by
    ext f
    simp only [multiplicativeSet, mem_ofPred_eq, mem_iInter]
  rw [h]
  exact isClosed_iInter fun x => isClosed_eq (continuous_apply (z * x))
    ((continuous_apply z).mul (continuous_apply x))

/-- All other projective maps preserve every frozen equation. No cancellation
or division by a possibly zero coordinate is needed for this algebraic fact. -/
theorem projective_mem_eigenSlice (z w : S) (c : ℝ) (f : S → ℝ)
    (hf : f ∈ eigenSlice z c) : projective w f ∈ eigenSlice z c := by
  intro x
  change f (w * (z * x)) / f w = c * (f (w * x) / f w)
  rw [show w * (z * x) = z * (w * x) by ac_rfl, hf (w * x)]
  ring

theorem eigenSlice_eigenvalue (z : S) (c : ℝ) (f : S → ℝ)
    (hf : f ∈ eigenSlice z c) (hunit : f 1 = 1) : f z = c := by
  simpa only [mul_one, hunit] using hf 1

theorem eigenSlice_mem_multiplicativeSet (z : S) (c : ℝ) (f : S → ℝ)
    (hf : f ∈ eigenSlice z c) (hunit : f 1 = 1) :
    f ∈ multiplicativeSet z := by
  intro x
  rw [hf x, eigenSlice_eigenvalue z c f hf hunit]

/-- Once a fixed point is obtained, freezing its eigenvalue preserves that
witness and yields a compact convex slice invariant under every projective map. -/
theorem freeze_fixedPoint (K : Set (S → ℝ)) (z : S) (f : S → ℝ)
    (hcompact : IsCompact K) (hconvex : Convex ℝ K) (hf : f ∈ K)
    (hfixed : projective z f = f) (hz : f z ≠ 0)
    (hinvariant : ∀ w, w ≠ 0 → MapsTo (projective w) K K) :
    let L := K ∩ eigenSlice z (f z)
    f ∈ L ∧ IsCompact L ∧ Convex ℝ L ∧
      (∀ w, w ≠ 0 → MapsTo (projective w) L L) := by
  dsimp only
  refine ⟨⟨hf, (projective_fixed_iff z f hz).mp hfixed⟩,
    hcompact.inter_right (eigenSlice_isClosed z (f z)),
    hconvex.inter (eigenSlice_convex z (f z)), ?_⟩
  intro w hw g hg
  exact ⟨hinvariant w hw hg.1, projective_mem_eigenSlice z w (f z) g hg.2⟩

/-- The compactness step. Finite common fixed points are an
explicit obligation; this lemma does not assume or assert their existence. -/
theorem multiplicative_of_finite_common_points
    (K : Set (S → ℝ)) (hcompact : IsCompact K)
    (hzero : ∀ f ∈ K, f 0 = 0)
    (hfinite : ∀ F : Finset {z : S // z ≠ 0},
      ∃ f ∈ K, ∀ z ∈ F, f ∈ multiplicativeSet z.val) :
    ∃ f ∈ K, ∀ z x, f (z * x) = f z * f x := by
  have hnonempty : (K ∩ ⋂ z : {z : S // z ≠ 0}, multiplicativeSet z.val).Nonempty := by
    apply hcompact.inter_iInter_nonempty
      (fun z : {z : S // z ≠ 0} => multiplicativeSet z.val)
      (fun z => multiplicativeSet_isClosed z.val)
    intro F
    obtain ⟨f, hf, hF⟩ := hfinite F
    refine ⟨f, hf, ?_⟩
    simp only [mem_iInter]
    exact hF
  obtain ⟨f, hf, hall⟩ := hnonempty
  refine ⟨f, hf, ?_⟩
  intro z x
  by_cases hz : z = 0
  · simp [hz, hzero f hf]
  · exact (mem_iInter.mp hall ⟨z, hz⟩) x

end Unification.OmegaNetworks.TensorSpectrum

/-! # Finite orbit weights for the projective fixed-point argument -/

noncomputable section

namespace Unification.OmegaNetworks.TensorSpectrum.MultiplicativeGrowth

open Set

/-- The normalization of a finite geometrically weighted orbit. -/
def weightedSum (a : ℕ → ℝ) (s : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), a k / s ^ k

theorem weightedSum_zero (a : ℕ → ℝ) (s : ℝ) :
    weightedSum a s 0 = a 0 := by
  simp [weightedSum]

theorem weightedSum_succ (a : ℕ → ℝ) (s : ℝ) (n : ℕ) :
    weightedSum a s (n + 1) = weightedSum a s n + a (n + 1) / s ^ (n + 1) := by
  simp only [weightedSum, Finset.sum_range_succ]

theorem weightedSum_mono (a : ℕ → ℝ) (s : ℝ)
    (ha : ∀ n, 0 ≤ a n) (hs : 0 < s) : Monotone (weightedSum a s) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [weightedSum_succ]
  exact le_add_of_nonneg_right (div_nonneg (ha _) (pow_nonneg hs.le _))

theorem weightedSum_term_le (a : ℕ → ℝ) (s : ℝ)
    (ha : ∀ n, 0 ≤ a n) (hs : 0 < s) (n : ℕ) :
    a n / s ^ n ≤ weightedSum a s n := by
  apply Finset.single_le_sum (fun k _ => div_nonneg (ha k) (pow_nonneg hs.le k))
  exact Finset.mem_range.mpr (Nat.lt_succ_self n)

theorem one_le_weightedSum (a : ℕ → ℝ) (s : ℝ)
    (ha : ∀ n, 1 ≤ a n) (hs : 0 < s) (n : ℕ) :
    1 ≤ weightedSum a s n := by
  have hm := weightedSum_mono a s (fun k => (ha k).trans' zero_le_one) hs
  calc
    1 ≤ a 0 := ha 0
    _ = weightedSum a s 0 := (weightedSum_zero a s).symm
    _ ≤ weightedSum a s n := hm (Nat.zero_le n)

/-- An elementary power bound is enough for the only unboundedness
argument below. -/
private theorem exists_pow_gt (q : ℝ) (hq : 1 < q) (C : ℝ) :
    ∃ n : ℕ, C < q ^ n := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hbern : ∀ n : ℕ, 1 + (n : ℝ) * (q - 1) ≤ q ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        have hextra : 0 ≤ (n : ℝ) * (q - 1) ^ 2 := mul_nonneg hn (sq_nonneg _)
        calc
          1 + ((n + 1 : ℕ) : ℝ) * (q - 1) ≤
              (1 + (n : ℝ) * (q - 1)) * q := by
            push_cast
            nlinarith
          _ ≤ q ^ n * q := mul_le_mul_of_nonneg_right ih hq0.le
          _ = q ^ (n + 1) := (pow_succ q n).symm
  obtain ⟨n, hn⟩ := exists_nat_gt ((C - 1) / (q - 1))
  have hden : 0 < q - 1 := by linarith
  have hlarge := (div_lt_iff₀ hden).mp hn
  exact ⟨n, (by linarith : C < 1 + (n : ℝ) * (q - 1)).trans_le (hbern n)⟩

/-- A positive multiple of a strictly faster geometric sequence cannot be
bounded above by any fixed multiple of a slower one. -/
private theorem not_geometric_domination (u v A B : ℝ)
    (hv : 0 < v) (hvu : v < u) (hA : 0 < A) :
    ¬ (∀ n : ℕ, A * u ^ n ≤ B * v ^ n) := by
  intro h
  have hratio : 1 < u / v := (lt_div_iff₀ hv).mpr (by simpa using hvu)
  obtain ⟨n, hn⟩ := exists_pow_gt (u / v) hratio (B / A)
  rw [div_pow] at hn
  have hcross := (div_lt_div_iff₀ hA (pow_pos hv n)).mp hn
  have hbad := h n
  nlinarith

/-- Rates that give a uniform geometric upper bound for the scalar orbit. -/
private def geometricRates (a : ℕ → ℝ) : Set ℝ :=
  {t | 0 < t ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, a n ≤ C * t ^ n}

private theorem geometricRates_upward (a : ℕ → ℝ) {t u : ℝ}
    (ht : t ∈ geometricRates a) (htu : t ≤ u) : u ∈ geometricRates a := by
  obtain ⟨ht0, C, hC, hbound⟩ := ht
  refine ⟨ht0.trans_le htu, C, hC, ?_⟩
  intro n
  exact (hbound n).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le htu n) hC.le)

private theorem geometricRates_one_le (a : ℕ → ℝ)
    (ha : ∀ n, 1 ≤ a n) {t : ℝ} (ht : t ∈ geometricRates a) : 1 ≤ t := by
  by_contra hnot
  have ht1 : t < 1 := lt_of_not_ge hnot
  obtain ⟨ht0, C, hC, hbound⟩ := ht
  apply not_geometric_domination 1 t 1 C ht0 ht1 zero_lt_one
  intro n
  simpa only [one_pow, one_mul] using (ha n).trans (hbound n)

private theorem above_inf_mem_geometricRates (a : ℕ → ℝ)
    (hne : (geometricRates a).Nonempty) {t : ℝ}
    (ht : sInf (geometricRates a) < t) : t ∈ geometricRates a := by
  by_contra hnot
  have hlow : t ≤ sInf (geometricRates a) := by
    apply le_csInf hne
    intro q hq
    by_contra hqt
    have hqt' : q < t := lt_of_not_ge hqt
    exact hnot (geometricRates_upward a hq hqt'.le)
  exact (not_le_of_gt ht) hlow

/-- Below the critical rate, the normalizing masses are unbounded. -/
private theorem weightedSum_unbounded (a : ℕ → ℝ)
    (ha : ∀ n, 1 ≤ a n) (hbelow : BddBelow (geometricRates a))
    {s : ℝ} (hs : 0 < s) (hsr : s < sInf (geometricRates a)) (L : ℝ) :
    ∃ n : ℕ, L < weightedSum a s n := by
  by_contra hnot
  have hbound : ∀ n : ℕ, weightedSum a s n ≤ L := by
    intro n
    exact le_of_not_gt (fun hn => hnot ⟨n, hn⟩)
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one
    ((one_le_weightedSum a s ha hs 0).trans (hbound 0))
  have hrate : s ∈ geometricRates a := by
    refine ⟨hs, L, hL, ?_⟩
    intro n
    apply (div_le_iff₀ (pow_pos hs n)).mp
    exact (weightedSum_term_le a s (fun k => (ha k).trans' zero_le_one) hs n).trans
      (hbound n)
  exact (not_le_of_gt hsr) (csInf_le hbelow hrate)

/-- Fix any rate below the critical rate whose relative distance is small.
There are arbitrarily large normalizing masses with a small terminal fraction.
The proof is a contradiction between two distinct geometric growth rates. -/
private theorem near_rate_weights (a : ℕ → ℝ)
    (ha : ∀ n, 1 ≤ a n) (hne : (geometricRates a).Nonempty)
    (hbelow : BddBelow (geometricRates a))
    {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (hsr : s < sInf (geometricRates a))
    (hgap : sInf (geometricRates a) < s * (1 + ε)) (L : ℝ) :
    ∃ n : ℕ, L < weightedSum a s n ∧
      a (n + 1) / s ^ (n + 1) < ε * weightedSum a s n := by
  by_contra hnot
  let r : ℝ := sInf (geometricRates a)
  let u : ℝ := s * (1 + ε)
  let t : ℝ := (r + u) / 2
  have hrt : r < t := by dsimp [r, t, u]; linarith
  have htu : t < u := by dsimp [r, t, u]; linarith
  obtain ⟨ht0, C, hC, hCbound⟩ := above_inf_mem_geometricRates a hne hrt
  obtain ⟨N, hN⟩ := weightedSum_unbounded a ha hbelow hs hsr L
  have hmono := weightedSum_mono a s (fun k => (ha k).trans' zero_le_one) hs
  have hmass : 0 < weightedSum a s N :=
    zero_lt_one.trans_le (one_le_weightedSum a s ha hs N)
  have hterminal : ∀ k : ℕ,
      ε * weightedSum a s (N + k) ≤ a (N + k + 1) / s ^ (N + k + 1) := by
    intro k
    have hlarge : L < weightedSum a s (N + k) :=
      hN.trans_le (hmono (Nat.le_add_right N k))
    exact le_of_not_gt (fun hsmall => hnot ⟨N + k, hlarge, hsmall⟩)
  have hstep : ∀ k : ℕ,
      (1 + ε) * weightedSum a s (N + k) ≤ weightedSum a s (N + (k + 1)) := by
    intro k
    rw [show N + (k + 1) = (N + k) + 1 by omega, weightedSum_succ]
    have hterm := hterminal k
    nlinarith
  have hgrowth : ∀ k : ℕ,
      weightedSum a s N * (1 + ε) ^ k ≤ weightedSum a s (N + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        calc
          weightedSum a s N * (1 + ε) ^ (k + 1) =
              (1 + ε) * (weightedSum a s N * (1 + ε) ^ k) := by
            rw [pow_succ]
            ring
          _ ≤ (1 + ε) * weightedSum a s (N + k) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
          _ ≤ weightedSum a s (N + (k + 1)) := hstep k
  let A : ℝ := ε * weightedSum a s N * s ^ (N + 1)
  have hA : 0 < A := by dsimp [A]; positivity
  apply not_geometric_domination u t A (C * t ^ (N + 1)) ht0 htu hA
  intro k
  calc
    A * u ^ k = (ε * (weightedSum a s N * (1 + ε) ^ k)) *
        s ^ (N + k + 1) := by
      dsimp [A, u]
      rw [mul_pow, show N + k + 1 = (N + 1) + k by omega, pow_add]
      ring
    _ ≤ (ε * weightedSum a s (N + k)) * s ^ (N + k + 1) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hgrowth k) hε.le) (pow_nonneg hs.le _)
    _ ≤ a (N + k + 1) := (le_div_iff₀ (pow_pos hs _)).mp (hterminal k)
    _ ≤ C * t ^ (N + k + 1) := hCbound _
    _ = (C * t ^ (N + 1)) * t ^ k := by
      rw [show N + k + 1 = (N + 1) + k by omega, pow_add]
      ring

/-- The scalar approximate-eigenvector selection.
The rate `r` is fixed before the error tolerance and required mass are chosen. -/
theorem exists_approximate_weights (a : ℕ → ℝ) (M : ℝ)
    (ha : ∀ n, 1 ≤ a n) (hM : 1 ≤ M) (haM : ∀ n, a n ≤ M ^ n) :
    ∃ r : ℝ, 1 ≤ r ∧ r ≤ M ∧
      ∀ ε : ℝ, 0 < ε → ∀ L : ℝ,
        ∃ s : ℝ, ∃ n : ℕ, 0 < s ∧ s < r ∧ r - s < ε ∧
          L < weightedSum a s n ∧
          a (n + 1) / s ^ (n + 1) < ε * weightedSum a s n := by
  have hMmem : M ∈ geometricRates a := by
    refine ⟨zero_lt_one.trans_le hM, 1, zero_lt_one, ?_⟩
    intro n
    simpa only [one_mul] using haM n
  have hne : (geometricRates a).Nonempty := ⟨M, hMmem⟩
  have hbelow : BddBelow (geometricRates a) :=
    ⟨1, fun _ ht => geometricRates_one_le a ha ht⟩
  let r : ℝ := sInf (geometricRates a)
  have hr1 : 1 ≤ r := le_csInf hne (fun _ ht => geometricRates_one_le a ha ht)
  have hrM : r ≤ M := csInf_le hbelow hMmem
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  refine ⟨r, hr1, hrM, ?_⟩
  intro ε hε L
  let e : ℝ := min (ε / (2 * r)) (ε / 2)
  have he0 : 0 < e := by dsimp [e]; positivity
  have heε : e < ε := (min_le_right _ _).trans_lt (by linarith)
  have hre : r * e ≤ ε / 2 := by
    have he := (le_div_iff₀ (show 0 < 2 * r by positivity)).mp
      (show e ≤ ε / (2 * r) from min_le_left _ _)
    nlinarith
  let s : ℝ := r / (1 + e)
  have hs : 0 < s := by dsimp [s]; positivity
  have hseq : s * (1 + e) = r := by
    dsimp [s]
    exact div_mul_cancel₀ r (by positivity)
  have hsr : s < r := by nlinarith
  have hclose : r - s < ε := by
    have hse := mul_le_mul_of_nonneg_right hsr.le he0.le
    nlinarith
  have hgap : r < s * (1 + ε) := by nlinarith
  obtain ⟨n, hlarge, hsmall⟩ := near_rate_weights a ha hne hbelow hs hε hsr hgap L
  exact ⟨s, n, hs, hsr, hclose, hlarge, hsmall⟩

end Unification.OmegaNetworks.TensorSpectrum.MultiplicativeGrowth

/-! # Positive weighted averages of a projective orbit -/

noncomputable section

namespace Unification.OmegaNetworks.TensorSpectrum

open scoped BigOperators
open Set

variable {S : Type*} [CommMonoidWithZero S]

/-- Iteration of the normalized multiplication map, starting at `f₀`. -/
def projectiveOrbit (z : S) (f₀ : S → ℝ) : ℕ → S → ℝ
  | 0 => f₀
  | n + 1 => projective z (projectiveOrbit z f₀ n)

/-- The unnormalized mass of the `n`th translated function. -/
def projectiveMass (z : S) (f₀ : S → ℝ) (n : ℕ) : ℝ := f₀ (z ^ n)

theorem projectiveOrbit_mem (K : Set (S → ℝ)) (z : S) (f₀ : S → ℝ)
    (hf₀ : f₀ ∈ K) (hinvariant : MapsTo (projective z) K K) (n : ℕ) :
    projectiveOrbit z f₀ n ∈ K := by
  induction n with
  | zero => exact hf₀
  | succ n ih => exact hinvariant ih

/-- Undoing all normalizations in the orbit gives the original translate. -/
theorem projectiveOrbit_normalized (z : S) (f₀ : S → ℝ)
    (hunit : f₀ 1 = 1)
    (hz : ∀ n, projectiveOrbit z f₀ n z ≠ 0) (n : ℕ) (x : S) :
    f₀ (z ^ n * x) = projectiveMass z f₀ n * projectiveOrbit z f₀ n x := by
  induction n generalizing x with
  | zero => simp [projectiveMass, projectiveOrbit, hunit]
  | succ n ih =>
    have hm : projectiveMass z f₀ (n + 1) =
        projectiveMass z f₀ n * projectiveOrbit z f₀ n z := by
      simpa only [projectiveMass, pow_succ] using ih z
    calc
      f₀ (z ^ (n + 1) * x) = f₀ (z ^ n * (z * x)) := by
        rw [pow_succ, mul_assoc]
      _ = projectiveMass z f₀ n * projectiveOrbit z f₀ n (z * x) := ih (z * x)
      _ = projectiveMass z f₀ (n + 1) *
          (projectiveOrbit z f₀ n (z * x) / projectiveOrbit z f₀ n z) := by
        rw [hm]
        field_simp [hz n]
      _ = projectiveMass z f₀ (n + 1) * projectiveOrbit z f₀ (n + 1) x := rfl

theorem projectiveMass_succ (z : S) (f₀ : S → ℝ) (hunit : f₀ 1 = 1)
    (hz : ∀ n, projectiveOrbit z f₀ n z ≠ 0) (n : ℕ) :
    projectiveMass z f₀ (n + 1) =
      projectiveMass z f₀ n * projectiveOrbit z f₀ n z := by
  simpa only [projectiveMass, pow_succ] using
    projectiveOrbit_normalized z f₀ hunit hz n z

theorem projectiveMass_one_le (K : Set (S → ℝ)) (z : S) (f₀ : S → ℝ)
    (hf₀ : f₀ ∈ K) (hunit : f₀ 1 = 1)
    (hlower : ∀ f ∈ K, 1 ≤ f z)
    (hinvariant : MapsTo (projective z) K K) (n : ℕ) :
    1 ≤ projectiveMass z f₀ n := by
  have ho : ∀ k, 1 ≤ projectiveOrbit z f₀ k z := fun k =>
    hlower _ (projectiveOrbit_mem K z f₀ hf₀ hinvariant k)
  have hz : ∀ k, projectiveOrbit z f₀ k z ≠ 0 := fun k =>
    ne_of_gt (lt_of_lt_of_le zero_lt_one (ho k))
  induction n with
  | zero => simp [projectiveMass, hunit]
  | succ n ih =>
    rw [projectiveMass_succ z f₀ hunit hz n]
    calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ projectiveMass z f₀ n * projectiveOrbit z f₀ n z :=
        mul_le_mul ih (ho n) zero_le_one (le_trans zero_le_one ih)

theorem projectiveMass_le_pow (K : Set (S → ℝ)) (z : S) (f₀ : S → ℝ)
    (hf₀ : f₀ ∈ K) (hunit : f₀ 1 = 1)
    (hlower : ∀ f ∈ K, 1 ≤ f z)
    (hinvariant : MapsTo (projective z) K K)
    (M : ℝ) (hupper : ∀ f ∈ K, f z ≤ M) (n : ℕ) :
    projectiveMass z f₀ n ≤ M ^ n := by
  have ho : ∀ k, 1 ≤ projectiveOrbit z f₀ k z := fun k =>
    hlower _ (projectiveOrbit_mem K z f₀ hf₀ hinvariant k)
  have hz : ∀ k, projectiveOrbit z f₀ k z ≠ 0 := fun k =>
    ne_of_gt (lt_of_lt_of_le zero_lt_one (ho k))
  have hM : 0 ≤ M := le_trans zero_le_one (le_trans (hlower f₀ hf₀) (hupper f₀ hf₀))
  induction n with
  | zero => simp [projectiveMass, hunit]
  | succ n ih =>
    rw [projectiveMass_succ z f₀ hunit hz n, pow_succ]
    exact mul_le_mul ih
      (hupper _ (projectiveOrbit_mem K z f₀ hf₀ hinvariant n))
      (le_trans zero_le_one (ho n)) (pow_nonneg hM n)

/-- A finite positive weighted mean, with its denominator kept explicit. -/
def positiveWeightedMean (w : ℕ → ℝ) (u : ℕ → S → ℝ) (n : ℕ) : S → ℝ :=
  fun x => (∑ k ∈ Finset.range (n + 1), w k * u k x) /
    (∑ k ∈ Finset.range (n + 1), w k)

theorem positive_weight_sum (w : ℕ → ℝ) (hw : ∀ k, 0 < w k) (n : ℕ) :
    0 < ∑ k ∈ Finset.range (n + 1), w k := by
  induction n with
  | zero => simpa using hw 0
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact add_pos ih (hw (n + 1))

omit [CommMonoidWithZero S] in
/-- Binary convexity suffices for membership of all finite weighted means. -/
theorem positiveWeightedMean_mem (K : Set (S → ℝ)) (hconvex : Convex ℝ K)
    (w : ℕ → ℝ) (u : ℕ → S → ℝ)
    (hw : ∀ k, 0 < w k) (hu : ∀ k, u k ∈ K) (n : ℕ) :
    positiveWeightedMean w u n ∈ K := by
  induction n with
  | zero =>
    have heq : positiveWeightedMean w u 0 = u 0 := by
      funext x
      simp [positiveWeightedMean, ne_of_gt (hw 0)]
    rw [heq]
    exact hu 0
  | succ n ih =>
    let W : ℝ := ∑ k ∈ Finset.range (n + 1), w k
    have hW : 0 < W := positive_weight_sum w hw n
    have hden : 0 < W + w (n + 1) := add_pos hW (hw (n + 1))
    have ha : 0 ≤ W / (W + w (n + 1)) := div_nonneg hW.le hden.le
    have hb : 0 ≤ w (n + 1) / (W + w (n + 1)) :=
      div_nonneg (hw (n + 1)).le hden.le
    have hab : W / (W + w (n + 1)) + w (n + 1) / (W + w (n + 1)) = 1 := by
      rw [← add_div, div_self hden.ne']
    have hmem := hconvex ih (hu (n + 1)) ha hb hab
    have heq : positiveWeightedMean w u (n + 1) =
        (W / (W + w (n + 1))) • positiveWeightedMean w u n +
          (w (n + 1) / (W + w (n + 1))) • u (n + 1) := by
      funext x
      simp only [positiveWeightedMean, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_range_succ (fun k => w k * u k x) (n + 1),
        Finset.sum_range_succ w (n + 1)]
      change ((∑ k ∈ Finset.range (n + 1), w k * u k x) + w (n + 1) * u (n + 1) x) /
          (W + w (n + 1)) =
        (W / (W + w (n + 1))) *
            ((∑ k ∈ Finset.range (n + 1), w k * u k x) / W) +
          (w (n + 1) / (W + w (n + 1))) * u (n + 1) x
      field_simp [hW.ne', hden.ne']
    rw [heq]
    exact hmem

/-- The finite unnormalized power-series sum of the translated coordinates. -/
def projectiveSum (z : S) (f₀ : S → ℝ) (s : ℝ) (n : ℕ) (x : S) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), f₀ (z ^ k * x) / s ^ k

/-- Its normalized mean; its mass denominator is exactly the scalar growth API. -/
def projectiveAverage (z : S) (f₀ : S → ℝ) (s : ℝ) (n : ℕ) : S → ℝ :=
  fun x => projectiveSum z f₀ s n x /
    MultiplicativeGrowth.weightedSum (projectiveMass z f₀) s n

theorem projective_weightedSum_pos (K : Set (S → ℝ)) (z : S) (f₀ : S → ℝ)
    (hf₀ : f₀ ∈ K) (hunit : f₀ 1 = 1)
    (hlower : ∀ f ∈ K, 1 ≤ f z)
    (hinvariant : MapsTo (projective z) K K) (s : ℝ) (hs : 0 < s) (n : ℕ) :
    0 < MultiplicativeGrowth.weightedSum (projectiveMass z f₀) s n := by
  apply positive_weight_sum
  intro k
  exact div_pos
    (lt_of_lt_of_le zero_lt_one (projectiveMass_one_le K z f₀ hf₀ hunit hlower hinvariant k))
    (pow_pos hs k)

theorem projectiveAverage_eq_weightedMean (z : S) (f₀ : S → ℝ)
    (hunit : f₀ 1 = 1) (hz : ∀ n, projectiveOrbit z f₀ n z ≠ 0)
    (s : ℝ) (n : ℕ) :
    projectiveAverage z f₀ s n =
      positiveWeightedMean (fun k => projectiveMass z f₀ k / s ^ k)
        (projectiveOrbit z f₀) n := by
  funext x
  simp only [projectiveAverage, projectiveSum, positiveWeightedMean,
    MultiplicativeGrowth.weightedSum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [projectiveOrbit_normalized z f₀ hunit hz k x]
  ring

theorem projectiveAverage_mem (K : Set (S → ℝ)) (hconvex : Convex ℝ K)
    (z : S) (f₀ : S → ℝ) (hf₀ : f₀ ∈ K) (hunit : f₀ 1 = 1)
    (hlower : ∀ f ∈ K, 1 ≤ f z)
    (hinvariant : MapsTo (projective z) K K) (s : ℝ) (hs : 0 < s) (n : ℕ) :
    projectiveAverage z f₀ s n ∈ K := by
  have hz : ∀ k, projectiveOrbit z f₀ k z ≠ 0 := fun k =>
    ne_of_gt (lt_of_lt_of_le zero_lt_one
      (hlower _ (projectiveOrbit_mem K z f₀ hf₀ hinvariant k)))
  rw [projectiveAverage_eq_weightedMean z f₀ hunit hz s n]
  apply positiveWeightedMean_mem K hconvex
  · intro k
    exact div_pos
      (lt_of_lt_of_le zero_lt_one
        (projectiveMass_one_le K z f₀ hf₀ hunit hlower hinvariant k))
      (pow_pos hs k)
  · exact projectiveOrbit_mem K z f₀ hf₀ hinvariant

theorem projectiveSum_succ (z : S) (f₀ : S → ℝ) (s : ℝ) (n : ℕ) (x : S) :
    projectiveSum z f₀ s (n + 1) x =
      projectiveSum z f₀ s n x + f₀ (z ^ (n + 1) * x) / s ^ (n + 1) := by
  exact Finset.sum_range_succ _ _

/-- The telescoping identity before dividing by the total weight. -/
theorem projectiveSum_residual (z : S) (f₀ : S → ℝ) (s : ℝ) (hs : 0 < s)
    (n : ℕ) (x : S) :
    projectiveSum z f₀ s n (z * x) - s * projectiveSum z f₀ s n x =
      s * (f₀ (z ^ (n + 1) * x) / s ^ (n + 1) - f₀ x) := by
  have hshift (k : ℕ) :
      f₀ (z ^ k * (z * x)) / s ^ k =
        s * (f₀ (z ^ (k + 1) * x) / s ^ (k + 1)) := by
    rw [show z ^ (k + 1) * x = z ^ k * (z * x) by rw [pow_succ, mul_assoc]]
    rw [pow_succ]
    field_simp [hs.ne']
  induction n with
  | zero =>
    simp only [projectiveSum, Finset.sum_range_one, pow_zero, one_mul, div_one,
      zero_add, pow_one]
    field_simp [hs.ne']
  | succ n ih =>
    rw [projectiveSum_succ, projectiveSum_succ]
    have h := hshift (n + 1)
    linarith

/-- The sole boundary terms of the normalized approximate-eigenvector equation. -/
theorem projectiveAverage_residual (z : S) (f₀ : S → ℝ)
    (hunit : f₀ 1 = 1) (hz : ∀ n, projectiveOrbit z f₀ n z ≠ 0)
    (s : ℝ) (hs : 0 < s) (n : ℕ) (x : S) :
    projectiveAverage z f₀ s n (z * x) - s * projectiveAverage z f₀ s n x =
      s * ((projectiveMass z f₀ (n + 1) / s ^ (n + 1) /
          MultiplicativeGrowth.weightedSum (projectiveMass z f₀) s n) *
          projectiveOrbit z f₀ (n + 1) x -
        f₀ x / MultiplicativeGrowth.weightedSum (projectiveMass z f₀) s n) := by
  unfold projectiveAverage
  calc
    projectiveSum z f₀ s n (z * x) /
          MultiplicativeGrowth.weightedSum (projectiveMass z f₀) s n -
        s * (projectiveSum z f₀ s n x /
          MultiplicativeGrowth.weightedSum (projectiveMass z f₀) s n) =
      (projectiveSum z f₀ s n (z * x) - s * projectiveSum z f₀ s n x) /
        MultiplicativeGrowth.weightedSum (projectiveMass z f₀) s n := by ring
    _ = _ := by
      rw [projectiveSum_residual z f₀ s hs n x,
        projectiveOrbit_normalized z f₀ hunit hz (n + 1) x]
      ring

end Unification.OmegaNetworks.TensorSpectrum

/-! # Compactness for approximate projective eigenstates -/

namespace Unification.OmegaNetworks.TensorSpectrum

open Set

variable {S : Type*} [CommMonoidWithZero S]

private theorem finite_positive_lower_bound (F : Finset {ε : ℝ // 0 < ε}) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ F, δ ≤ ε.val := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert ε F _ ih =>
    obtain ⟨δ, hδ, hF⟩ := ih
    refine ⟨min ε.val δ, lt_min ε.property hδ, ?_⟩
    intro η hη
    rcases Finset.mem_insert.mp hη with rfl | hη
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hF η hη)

/-- Coordinatewise residual bounds with a common error parameter are enough to
obtain an exact eigenstate in an arbitrary compact subset of the product space. -/
theorem eigenstate_of_approximate (K : Set (S → ℝ)) (z : S) (r : ℝ)
    (B : S → ℝ) (hB : ∀ x, 0 ≤ B x) (hcompact : IsCompact K)
    (happrox : ∀ ε : ℝ, 0 < ε →
      ∃ f ∈ K, ∀ x, |f (z * x) - r * f x| ≤ ε * B x) :
    ∃ f ∈ K, f ∈ eigenSlice z r := by
  let A : {ε : ℝ // 0 < ε} → Set (S → ℝ) :=
    fun ε => {f | ∀ x, |f (z * x) - r * f x| ≤ ε.val * B x}
  have hclosed : ∀ ε, IsClosed (A ε) := by
    intro ε
    have heq : A ε = ⋂ x : S,
        {f : S → ℝ | |f (z * x) - r * f x| ≤ ε.val * B x} := by
      ext f
      simp only [A, mem_ofPred_eq, mem_iInter]
    rw [heq]
    exact isClosed_iInter fun x => isClosed_le
      (((continuous_apply (z * x)).sub (continuous_const.mul (continuous_apply x))).abs)
      continuous_const
  have hfinite : ∀ F : Finset {ε : ℝ // 0 < ε},
      (K ∩ ⋂ ε ∈ F, A ε).Nonempty := by
    intro F
    obtain ⟨δ, hδ, hF⟩ := finite_positive_lower_bound F
    obtain ⟨f, hf, hres⟩ := happrox δ hδ
    refine ⟨f, hf, ?_⟩
    simp only [mem_iInter, A, mem_ofPred_eq]
    intro ε hε x
    exact (hres x).trans (mul_le_mul_of_nonneg_right (hF ε hε) (hB x))
  obtain ⟨f, hf, hall⟩ := hcompact.inter_iInter_nonempty A hclosed hfinite
  refine ⟨f, hf, ?_⟩
  intro x
  have hres : ∀ ε : ℝ, 0 < ε → |f (z * x) - r * f x| ≤ ε * B x := by
    intro ε hε
    exact (mem_iInter.mp hall ⟨ε, hε⟩) x
  have habs : |f (z * x) - r * f x| = 0 := by
    apply le_antisymm _ (abs_nonneg _)
    by_contra hnot
    have hp : 0 < |f (z * x) - r * f x| := lt_of_not_ge hnot
    have hden : 0 < B x + 1 := by linarith [hB x]
    let ε := |f (z * x) - r * f x| / (B x + 1)
    have hε : 0 < ε := div_pos hp hden
    have heq : ε * (B x + 1) = |f (z * x) - r * f x| :=
      div_mul_cancel₀ _ hden.ne'
    have hbound := hres ε hε
    nlinarith
  exact sub_eq_zero.mp (abs_eq_zero.mp habs)

end Unification.OmegaNetworks.TensorSpectrum

namespace Unification.OmegaNetworks.TensorSpectrum

/-- The error estimate for a normalized finite orbit average. The two boundary
weights and the change in the candidate eigenvalue are charged explicitly. -/
theorem projective_residual_error_bound
    (t u v w q d s r M B η : ℝ)
    (hu : 0 ≤ u ∧ u ≤ B) (hv : 0 ≤ v ∧ v ≤ B) (hw : 0 ≤ w ∧ w ≤ B)
    (hq : 0 ≤ q ∧ q ≤ η) (hd : 0 ≤ d ∧ d ≤ η)
    (hs : 0 ≤ s ∧ s ≤ M) (hr : 0 ≤ r - s ∧ r - s ≤ η)
    (hres : t - s * u = s * (q * v - d * w)) :
    |t - r * u| ≤ (2 * M + 1) * η * B := by
  have hB : 0 ≤ B := hu.1.trans hu.2
  have hη : 0 ≤ η := hq.1.trans hq.2
  have hqv : 0 ≤ q * v := mul_nonneg hq.1 hv.1
  have hdw : 0 ≤ d * w := mul_nonneg hd.1 hw.1
  have hqv_le : q * v ≤ η * B := mul_le_mul hq.2 hv.2 hv.1 hη
  have hdw_le : d * w ≤ η * B := mul_le_mul hd.2 hw.2 hw.1 hη
  have hsqv : s * (q * v) ≤ M * (η * B) :=
    mul_le_mul hs.2 hqv_le hqv (hs.1.trans hs.2)
  have hsdw : s * (d * w) ≤ M * (η * B) :=
    mul_le_mul hs.2 hdw_le hdw (hs.1.trans hs.2)
  have hru : (r - s) * u ≤ η * B := mul_le_mul hr.2 hu.2 hu.1 hη
  have hs_qv : 0 ≤ s * (q * v) := mul_nonneg hs.1 hqv
  have hs_dw : 0 ≤ s * (d * w) := mul_nonneg hs.1 hdw
  have hr_u : 0 ≤ (r - s) * u := mul_nonneg hr.1 hu.1
  have hmain : t - r * u = s * (q * v) - s * (d * w) - (r - s) * u := by
    nlinarith [hres]
  apply abs_le.mpr
  constructor <;> nlinarith

end Unification.OmegaNetworks.TensorSpectrum

/-! # A compact convex fixed-point theorem for normalized multiplication -/

namespace Unification.OmegaNetworks.TensorSpectrum

open Set

variable {S : Type*} [CommMonoidWithZero S]

/-- A nonempty compact convex set of normalized positive functions, preserved by
normalized multiplication, contains a fixed point of that map. -/
theorem projective_fixedPoint_of_compact_convex
    (K : Set (S → ℝ)) (z : S) (B : S → ℝ)
    (hK : K.Nonempty) (hcompact : IsCompact K) (hconvex : Convex ℝ K)
    (hunit : ∀ f ∈ K, f 1 = 1)
    (hbound : ∀ f ∈ K, ∀ x, 0 ≤ f x ∧ f x ≤ B x)
    (hlower : ∀ f ∈ K, 1 ≤ f z)
    (hinvariant : MapsTo (projective z) K K) :
    ∃ f ∈ K, projective z f = f := by
  obtain ⟨f₀, hf₀⟩ := hK
  have hunit₀ : f₀ 1 = 1 := hunit f₀ hf₀
  have hB : ∀ x, 0 ≤ B x := fun x => (hbound f₀ hf₀ x).1.trans (hbound f₀ hf₀ x).2
  have hM : 1 ≤ B z := (hlower f₀ hf₀).trans (hbound f₀ hf₀ z).2
  have ha : ∀ n, 1 ≤ projectiveMass z f₀ n :=
    projectiveMass_one_le K z f₀ hf₀ hunit₀ hlower hinvariant
  have haM : ∀ n, projectiveMass z f₀ n ≤ (B z) ^ n :=
    projectiveMass_le_pow K z f₀ hf₀ hunit₀ hlower hinvariant (B z)
      (fun f hf => (hbound f hf z).2)
  have ho : ∀ n, projectiveOrbit z f₀ n ∈ K :=
    projectiveOrbit_mem K z f₀ hf₀ hinvariant
  have hz : ∀ n, projectiveOrbit z f₀ n z ≠ 0 := fun n =>
    (zero_lt_one.trans_le (hlower _ (ho n))).ne'
  obtain ⟨r, hr1, hrM, hweights⟩ :=
    MultiplicativeGrowth.exists_approximate_weights (projectiveMass z f₀) (B z)
      ha hM haM
  have happrox : ∀ ε : ℝ, 0 < ε →
      ∃ f ∈ K, ∀ x, |f (z * x) - r * f x| ≤ ε * B x := by
    intro ε hε
    let η : ℝ := ε / (2 * B z + 1)
    have hden : 0 < 2 * B z + 1 := by linarith
    have hη : 0 < η := div_pos hε hden
    have hηeq : (2 * B z + 1) * η = ε := by
      dsimp [η]
      field_simp [hden.ne']
    obtain ⟨s, n, hs, hsr, hclose, hlarge, hterminal⟩ := hweights η hη (1 / η)
    let A : ℝ := MultiplicativeGrowth.weightedSum (projectiveMass z f₀) s n
    have hA : 0 < A :=
      projective_weightedSum_pos K z f₀ hf₀ hunit₀ hlower hinvariant s hs n
    let q : ℝ := projectiveMass z f₀ (n + 1) / s ^ (n + 1) / A
    let d : ℝ := 1 / A
    have hq0 : 0 ≤ q :=
      div_nonneg (div_nonneg (zero_le_one.trans (ha (n + 1))) (pow_nonneg hs.le _)) hA.le
    have hqη : q ≤ η := ((div_lt_iff₀ hA).mpr hterminal).le
    have hd0 : 0 ≤ d := div_nonneg zero_le_one hA.le
    have hdη : d ≤ η := by
      apply (div_le_iff₀ hA).mpr
      have h := (div_lt_iff₀ hη).mp hlarge
      nlinarith
    let f := projectiveAverage z f₀ s n
    have hf : f ∈ K := projectiveAverage_mem K hconvex z f₀ hf₀ hunit₀ hlower
      hinvariant s hs n
    refine ⟨f, hf, ?_⟩
    intro x
    have hres : f (z * x) - s * f x =
        s * (q * projectiveOrbit z f₀ (n + 1) x - d * f₀ x) := by
      calc
        f (z * x) - s * f x =
            s * (q * projectiveOrbit z f₀ (n + 1) x - f₀ x / A) :=
          projectiveAverage_residual z f₀ hunit₀ hz s hs n x
        _ = s * (q * projectiveOrbit z f₀ (n + 1) x - d * f₀ x) := by
          dsimp [d]
          ring
    have herr := projective_residual_error_bound
      (f (z * x)) (f x) (projectiveOrbit z f₀ (n + 1) x) (f₀ x)
      q d s r (B z) (B x) η (hbound f hf x)
      (hbound _ (ho (n + 1)) x) (hbound f₀ hf₀ x)
      ⟨hq0, hqη⟩ ⟨hd0, hdη⟩ ⟨hs.le, hsr.le.trans hrM⟩
      ⟨sub_nonneg.mpr hsr.le, hclose.le⟩ hres
    calc
      |f (z * x) - r * f x| ≤ (2 * B z + 1) * η * B x := herr
      _ = ε * B x := by rw [hηeq]
  obtain ⟨f, hf, heigen⟩ := eigenstate_of_approximate K z r B hB hcompact happrox
  refine ⟨f, hf, ?_⟩
  exact (projective_fixed_iff z f (zero_lt_one.trans_le (hlower f hf)).ne').mpr
    (eigenSlice_mem_multiplicativeSet z r f heigen (hunit f hf))

end Unification.OmegaNetworks.TensorSpectrum

/-! # Finite iteration through frozen affine slices -/

namespace Unification.OmegaNetworks.TensorSpectrum

open Set

variable {S : Type*} [CommMonoidWithZero S]

theorem finite_common_points_of_slice_fixedPoints
    (K : Set (S → ℝ)) (hK : K.Nonempty) (hcompact : IsCompact K)
    (hconvex : Convex ℝ K) (hunit : ∀ f ∈ K, f 1 = 1)
    (hpos : ∀ f ∈ K, ∀ z : S, z ≠ 0 → f z ≠ 0)
    (hinvariant : ∀ z : S, z ≠ 0 → MapsTo (projective z) K K)
    (hfixed : ∀ L : Set (S → ℝ), L ⊆ K → L.Nonempty → IsCompact L →
      Convex ℝ L → (∀ z : S, z ≠ 0 → MapsTo (projective z) L L) →
      ∀ z : S, z ≠ 0 → ∃ f ∈ L, projective z f = f) :
    ∀ F : Finset {z : S // z ≠ 0},
      ∃ f ∈ K, ∀ z ∈ F, f ∈ multiplicativeSet z.val := by
  classical
  have hslices : ∀ F : Finset {z : S // z ≠ 0},
      ∃ L : Set (S → ℝ), L ⊆ K ∧ L.Nonempty ∧ IsCompact L ∧ Convex ℝ L ∧
        (∀ z : S, z ≠ 0 → MapsTo (projective z) L L) ∧
        (∀ f ∈ L, ∀ z ∈ F, f ∈ multiplicativeSet z.val) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      exact ⟨K, subset_rfl, hK, hcompact, hconvex, hinvariant, by simp⟩
    | @insert z F _ ih =>
      obtain ⟨L, hLK, hL, hLc, hLv, hLi, hLF⟩ := ih
      obtain ⟨f, hf, hfx⟩ := hfixed L hLK hL hLc hLv hLi z.val z.property
      let L' := L ∩ eigenSlice z.val (f z.val)
      have hfrozen := freeze_fixedPoint L z.val f hLc hLv hf hfx
        (hpos f (hLK hf) z.val z.property) hLi
      change f ∈ L' ∧ IsCompact L' ∧ Convex ℝ L' ∧
        (∀ w, w ≠ 0 → MapsTo (projective w) L' L') at hfrozen
      refine ⟨L', fun g hg => hLK hg.1, ⟨f, hfrozen.1⟩,
        hfrozen.2.1, hfrozen.2.2.1, hfrozen.2.2.2, ?_⟩
      intro g hg w hw
      rcases Finset.mem_insert.mp hw with hw | hw
      · rw [hw]
        exact eigenSlice_mem_multiplicativeSet z.val (f z.val) g hg.2
          (hunit g (hLK hg.1))
      · exact hLF g hg.1 w hw
  intro F
  obtain ⟨L, hLK, ⟨f, hf⟩, _, _, _, hLF⟩ := hslices F
  exact ⟨f, hLK hf, hLF f hf⟩

end Unification.OmegaNetworks.TensorSpectrum

/-! # State preservation by normalized multiplication -/

namespace Unification.OmegaNetworks.TensorSpectrum

open Set

variable {S : Type*} [CommSemiring S] [PartialOrder S]

theorem state_one_le {T : S} {k : ℕ} {f : S → ℝ}
    (hf : f ∈ stateSet T k) (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    {z : S} (hz : z ≠ 0) : 1 ≤ f z := by
  simpa only [hf.2.1] using hf.2.2.2.1 (hunit z hz)

theorem state_pos {T : S} {k : ℕ} {f : S → ℝ}
    (hf : f ∈ stateSet T k) (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    {z : S} (hz : z ≠ 0) : 0 < f z :=
  lt_of_lt_of_le zero_lt_one (state_one_le hf hunit hz)

/-- Every projective map preserves all five defining state conditions, including
the detecting inequalities for every tensor. -/
theorem projective_mem_stateSet {T : S} {k : ℕ} {f : S → ℝ}
    (hf : f ∈ stateSet T k) (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    (hmul : ∀ z : S, Monotone (fun x : S => z * x))
    {z : S} (hz : z ≠ 0) : projective z f ∈ stateSet T k := by
  have hpos : 0 < f z := state_pos hf hunit hz
  refine ⟨projective_zero z f hf.1, projective_one z f hpos.ne', ?_, ?_, ?_⟩
  · intro x y
    change f (z * (x + y)) / f z = f (z * x) / f z + f (z * y) / f z
    rw [mul_add, hf.2.2.1, add_div]
  · intro x y hxy
    exact div_le_div_of_nonneg_right (hf.2.2.2.1 (hmul z hxy)) hpos.le
  · intro s
    change (k : ℝ) * (f (z * s) / f z) ≤ f (z * (T * s)) / f z
    rw [show z * (T * s) = T * (z * s) by ac_rfl, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hf.2.2.2.2 (z * s)) hpos.le

theorem projective_mapsTo_stateSet (T : S) (k : ℕ)
    (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    (hmul : ∀ z : S, Monotone (fun x : S => z * x))
    {z : S} (hz : z ≠ 0) :
    MapsTo (projective z) (stateSet T k) (stateSet T k) :=
  fun _ hf => projective_mem_stateSet hf hunit hmul hz

theorem projective_continuousOn_stateSet (T : S) (k : ℕ)
    (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    {z : S} (hz : z ≠ 0) : ContinuousOn (projective z) (stateSet T k) :=
  continuousOn_projective z (stateSet T k) fun _ hf => (state_pos hf hunit hz).ne'

/-- A simultaneous fixed point of the actual state maps is a monotone semiring
character, and the detection inequality at the unit yields its required value. -/
theorem character_of_common_fixedPoint (T : S) (k : ℕ)
    (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    (f : S → ℝ) (hf : f ∈ stateSet T k)
    (hfixed : ∀ z : S, z ≠ 0 → projective z f = f) :
    ∃ χ : S →+* ℝ, Monotone χ ∧ (k : ℝ) ≤ χ T ∧ ∀ x, χ x = f x := by
  have hmul : ∀ x y : S, f (x * y) = f x * f y := by
    intro x y
    by_cases hx : x = 0
    · simp [hx, hf.1]
    · exact (projective_fixed_iff x f (state_pos hf hunit hx).ne').mp (hfixed x hx) y
  let χ : S →+* ℝ :=
    { toFun := f
      map_zero' := hf.1
      map_one' := hf.2.1
      map_add' := hf.2.2.1
      map_mul' := hmul }
  refine ⟨χ, hf.2.2.2.1, ?_, fun _ => rfl⟩
  change (k : ℝ) ≤ f T
  simpa only [mul_one, hf.2.1] using hf.2.2.2.2 1

end Unification.OmegaNetworks.TensorSpectrum

/-! # Multiplicativity of a compact convex tensor-state space -/

namespace Unification.OmegaNetworks.TensorSpectrum

open Set
open scoped NNReal

section Monoid

variable {S : Type*} [CommMonoidWithZero S]

theorem multiplicative_point_of_compact_convex
    (K : Set (S → ℝ)) (B : S → ℝ)
    (hK : K.Nonempty) (hcompact : IsCompact K) (hconvex : Convex ℝ K)
    (hzero : ∀ f ∈ K, f 0 = 0) (hunit : ∀ f ∈ K, f 1 = 1)
    (hbound : ∀ f ∈ K, ∀ x, 0 ≤ f x ∧ f x ≤ B x)
    (hlower : ∀ f ∈ K, ∀ z : S, z ≠ 0 → 1 ≤ f z)
    (hinvariant : ∀ z : S, z ≠ 0 → MapsTo (projective z) K K) :
    ∃ f ∈ K, ∀ z x, f (z * x) = f z * f x := by
  apply multiplicative_of_finite_common_points K hcompact hzero
  apply finite_common_points_of_slice_fixedPoints K hK hcompact hconvex hunit
    (fun f hf z hz => (zero_lt_one.trans_le (hlower f hf z hz)).ne') hinvariant
  intro L hLK hL hLc hLv hLi z hz
  exact projective_fixedPoint_of_compact_convex L z B hL hLc hLv
    (fun f hf => hunit f (hLK hf))
    (fun f hf => hbound f (hLK hf))
    (fun f hf => hlower f (hLK hf) z hz) (hLi z hz)

end Monoid

section Semiring

variable {S : Type*} [CommSemiring S] [PartialOrder S]

/-- A nonempty additive detecting state space yields a
monotone real semiring character without assuming a character or fixed point. -/
theorem exists_character_of_nonempty_stateSet
    (T : S) (k : ℕ) (R : S → ℕ)
    (hzero : ∀ x : S, 0 ≤ x)
    (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    (hR : ∀ x : S, x ≤ (R x : S))
    (hmul : ∀ z : S, Monotone (fun x : S => z * x))
    (hnonempty : (stateSet T k).Nonempty) :
    ∃ χ : S →+* ℝ, Monotone χ ∧ (k : ℝ) ≤ χ T := by
  have hbound : ∀ f ∈ stateSet T k, ∀ x, 0 ≤ f x ∧ f x ≤ (R x : ℝ) :=
    fun f hf => stateSet_subset_coordinateBox T k R hzero hR hf
  obtain ⟨f, hf, hfmul⟩ := multiplicative_point_of_compact_convex (stateSet T k)
    (fun x => (R x : ℝ)) hnonempty (stateSet_isCompact T k R hzero hR)
    (stateSet_convex T k) (fun _ hf => hf.1) (fun _ hf => hf.2.1) hbound
    (fun f hf z hz => state_one_le hf hunit hz)
    (fun z hz => projective_mapsTo_stateSet T k hunit hmul hz)
  have hfixed : ∀ z : S, z ≠ 0 → projective z f = f := by
    intro z hz
    exact (projective_fixed_iff z f (state_pos hf hunit hz).ne').mpr (hfmul z)
  obtain ⟨χ, hmono, hdetect, _⟩ := character_of_common_fixedPoint T k hunit f hf hfixed
  exact ⟨χ, hmono, hdetect⟩

/-- The same character with its nonnegative codomain made explicit. -/
theorem exists_nnreal_character_of_nonempty_stateSet
    (T : S) (k : ℕ) (R : S → ℕ)
    (hzero : ∀ x : S, 0 ≤ x)
    (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    (hR : ∀ x : S, x ≤ (R x : S))
    (hmul : ∀ z : S, Monotone (fun x : S => z * x))
    (hnonempty : (stateSet T k).Nonempty) :
    ∃ χ : S →+* ℝ≥0, Monotone χ ∧ (k : ℝ≥0) ≤ χ T := by
  obtain ⟨χ, hmono, hk⟩ := exists_character_of_nonempty_stateSet T k R
    hzero hunit hR hmul hnonempty
  have hnonneg : ∀ x, 0 ≤ χ x := by
    intro x
    simpa only [map_zero] using hmono (hzero x)
  let ψ : S →+* ℝ≥0 :=
    { toFun := fun x => ⟨χ x, hnonneg x⟩
      map_zero' := by apply Subtype.ext; exact map_zero χ
      map_one' := by apply Subtype.ext; exact map_one χ
      map_add' := by intro x y; apply Subtype.ext; exact map_add χ x y
      map_mul' := by intro x y; apply Subtype.ext; exact map_mul χ x y }
  refine ⟨ψ, fun _ _ h => hmono h, ?_⟩
  change ((k : ℝ≥0) : ℝ) ≤ χ T
  simpa only [NNReal.coe_natCast] using hk

end Semiring

end Unification.OmegaNetworks.TensorSpectrum

section
/-! # Pointwise compactness of the spectrum -/

open scoped NNReal
open Set

namespace Unification.OmegaNetworks.Spectrum

/-- Semiring homomorphisms preserving the order, in the topology of pointwise convergence. -/
def points (T : Type*) [CommSemiring T] [PartialOrder T] : Set (T → ℝ≥0) :=
  {v | ∃ g : T →+* ℝ≥0, Monotone g ∧ ⇑g = v}

variable {S T : Type*} [CommSemiring T] [PartialOrder T]

private theorem closed_points : IsClosed (points T) := by
  have heq : points T =
      {v | v 0 = 0 ∧ v 1 = 1 ∧ (∀ x y, v (x + y) = v x + v y) ∧
        (∀ x y, v (x * y) = v x * v y) ∧ Monotone v} := by
    ext v
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨map_zero g, map_one g, map_add g, map_mul g, hg⟩
    · rintro ⟨hz, ho, ha, hm, hv⟩
      exact ⟨{toFun := v, map_zero' := hz, map_one' := ho, map_add' := ha, map_mul' := hm},
        hv, rfl⟩
  rw [heq]
  simp only [ofPred_and, ofPred_forall]
  refine (isClosed_eq (continuous_apply 0) continuous_const).inter <|
    (isClosed_eq (continuous_apply 1) continuous_const).inter <|
    IsClosed.inter ?_ (IsClosed.inter ?_ isClosed_monotone)
  · exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_apply _) ((continuous_apply x).add (continuous_apply y))
  · exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_apply _) ((continuous_apply x).mul (continuous_apply y))

theorem compact_points (hbound : ∀ a : T, ∃ n : ℕ, a ≤ (n : T)) :
    IsCompact (points T) := by
  choose R hR using hbound
  have box : IsCompact {v : T → ℝ≥0 | ∀ a, v a ∈ Icc 0 (R a : ℝ≥0)} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  refine box.of_isClosed_subset closed_points ?_
  rintro _ ⟨g, hg, rfl⟩ a
  exact ⟨zero_le, by simpa only [map_natCast] using hg (hR a)⟩

/-- If no spectral point realizes the observations, finitely many already
separate them from every point by a positive squared distance. -/
theorem separated (hbound : ∀ a : T, ∃ n : ℕ, a ≤ (n : T)) (i : S → T) (f : S → ℝ≥0)
    (h : ¬ ∃ g : T →+* ℝ≥0, Monotone g ∧ ∀ a, g (i a) = f a) :
    ∃ (U : Finset S) (ε : ℝ), 0 < ε ∧ ∀ g : T →+* ℝ≥0, Monotone g →
      ε ≤ ∑ a ∈ U, ((g (i a) : ℝ) - f a) ^ 2 := by
  classical
  by_cases hn : (points T).Nonempty
  swap
  · exact ⟨∅, 1, zero_lt_one, fun g hg => (hn ⟨g, g, hg, rfl⟩).elim⟩
  have hc := compact_points hbound
  let V (a : S) := {v : T → ℝ≥0 | v (i a) ≠ f a}
  have hopen (a : S) : IsOpen (V a) := isOpen_ne_fun (continuous_apply _) continuous_const
  have hcover : points T ⊆ ⋃ a, V a := by
    rintro _ ⟨g, hg, rfl⟩
    apply mem_iUnion.mpr
    exact not_forall.mp (fun heq => h ⟨g, hg, heq⟩)
  obtain ⟨U, hU⟩ := hc.elim_finite_subcover V hopen hcover
  let d (v : T → ℝ≥0) := ∑ a ∈ U, ((v (i a) : ℝ) - f a) ^ 2
  have hd : Continuous d := by unfold d; fun_prop
  obtain ⟨v, hv, hmin⟩ := hc.exists_isMinOn hn hd.continuousOn
  refine ⟨U, d v, ?_, fun g hg => hmin ⟨g, hg, rfl⟩⟩
  obtain ⟨a, ha, hne⟩ := mem_iUnion₂.mp (hU hv)
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨a, ha,
    sq_pos_of_ne_zero (sub_ne_zero.mpr (fun heq => hne (Subtype.ext heq)))⟩

end Unification.OmegaNetworks.Spectrum
end

section
/-! # Absorbing an additive catalyst without order cancellation -/

namespace Unification.OmegaNetworks.Spectrum

variable {S : Type*} [CommSemiring S] [PartialOrder S]

/-- Repeating the strict gain pays for an extra factor `D + 1`.
The resulting multiplicative catalyst dominates the unit and works
unchanged for every power. -/
theorem absorb
    (hadd : ∀ a b c : S, a ≤ b → a + c ≤ b + c)
    (hmul : ∀ a b c : S, a ≤ b → c * a ≤ c * b)
    (hzero : ∀ a : S, 0 ≤ a)
    (hbound : ∀ a : S, ∃ n : ℕ, a ≤ (n : S))
    {x y D s : S} (hy : 1 ≤ y) (h : D + 1 + x * s ≤ D + y * s) :
    ∃ C : ℕ, ∀ r : ℕ, x ^ r ≤ (C : S) * y ^ r := by
  have iterate (n : ℕ) : D + (n : S) + x * ((n : S) * s) ≤ D + y * ((n : S) * s) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      calc
        _ = (D + (n : S) + x * ((n : S) * s)) + (1 + x * s) := by ring
        _ ≤ (D + y * ((n : S) * s)) + (1 + x * s) := hadd _ _ _ ih
        _ = (D + 1 + x * s) + y * ((n : S) * s) := by ring
        _ ≤ (D + y * s) + y * ((n : S) * s) := hadd _ _ _ h
        _ = _ := by ring
  have le_sum (a b : S) : a ≤ b + a := by
    simpa only [zero_add] using hadd _ _ a (hzero b)
  obtain ⟨n, hn⟩ := hbound (x * (D + 1))
  let t := (n : S) * s + (D + 1)
  have ht : 1 ≤ t := (le_sum 1 D).trans (le_sum _ _)
  have hD : D ≤ y * (D + 1) := calc
    D ≤ 1 + D := le_sum D 1
    _ = (D + 1) * 1 := by ring
    _ ≤ (D + 1) * y := hmul _ _ _ hy
    _ = y * (D + 1) := mul_comm _ _
  have hcat : x * t ≤ y * t := calc
    x * t = x * (D + 1) + x * ((n : S) * s) := by unfold t; ring
    _ ≤ D + (n : S) + x * ((n : S) * s) := hadd _ _ _ (hn.trans (le_sum _ _))
    _ ≤ D + y * ((n : S) * s) := iterate n
    _ ≤ y * (D + 1) + y * ((n : S) * s) := hadd _ _ _ hD
    _ = y * t := by unfold t; ring
  obtain ⟨C, hC⟩ := hbound t
  refine ⟨C, fun r => ?_⟩
  calc
    x ^ r = x ^ r * 1 := (mul_one _).symm
    _ ≤ x ^ r * t := hmul _ _ _ ht
    _ ≤ y ^ r * t := TensorSpectrum.catalytic_power_iteration hmul hcat r
    _ ≤ y ^ r * (C : S) := hmul _ _ _ hC
    _ = (C : S) * y ^ r := mul_comm _ _

end Unification.OmegaNetworks.Spectrum
end

section
/-!
# Strict spectral comparison

Adjoin the reversed comparison `y ≤ x` to the order, then identify
mutually comparable elements. Any character of the resulting semiring
would contradict the assumed strict inequality. The additive-state
obstruction gives a strict gain in the quotient. Lifting that comparison
provides the catalyst needed for all powers, with one constant overhead.
-/

namespace Unification.OmegaNetworks.Spectrum

open scoped NNReal

variable {S : Type*} [CommSemiring S] [PartialOrder S]
variable (hadd : ∀ a b c : S, a ≤ b → a + c ≤ b + c)
variable (hmul : ∀ a b c : S, a ≤ b → c * a ≤ c * b)
variable {x y : S}

private def extended (x y a b : S) : Prop :=
  ∃ t : S, a + x * t ≤ b + y * t

private theorem extend {a b : S} (h : a ≤ b) : extended x y a b :=
  ⟨0, by simpa using h⟩

include hadd in
private theorem chain {a b c : S} (h : extended x y a b) (k : extended x y b c) :
    extended x y a c := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨t, ht⟩ := k
  refine ⟨s + t, ?_⟩
  calc
    a + x * (s + t) = (a + x * s) + x * t := by ring
    _ ≤ (b + y * s) + x * t := hadd _ _ _ hs
    _ = (b + x * t) + y * s := by ring
    _ ≤ (c + y * t) + y * s := hadd _ _ _ ht
    _ = c + y * (s + t) := by ring

include hadd in
private theorem extAdd {a b : S} (c : S) (h : extended x y a b) :
    extended x y (a + c) (b + c) := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s, by simpa only [add_right_comm _ c] using hadd _ _ c hs⟩

include hmul in
private theorem extMul {a b : S} (c : S) (h : extended x y a b) :
    extended x y (c * a) (c * b) := by
  obtain ⟨s, hs⟩ := h
  exact ⟨c * s, by simpa only [mul_add, mul_left_comm c] using hmul _ _ c hs⟩

private def con (x y : S) : RingCon S where
  r a b := extended x y a b ∧ extended x y b a
  iseqv := ⟨fun _ => ⟨extend le_rfl, extend le_rfl⟩, fun h => h.symm,
    fun h k => ⟨chain hadd h.1 k.1, chain hadd k.2 h.2⟩⟩
  add' := by
    have f {a b c d : S} (h : extended x y a b) (k : extended x y c d) :
        extended x y (a + c) (b + d) :=
      chain hadd (extAdd hadd c h) (by simpa only [add_comm _ b] using extAdd hadd b k)
    exact fun _ _ _ _ h k => ⟨f h.1 k.1, f h.2 k.2⟩
  mul' := by
    have f {a b c d : S} (h : extended x y a b) (k : extended x y c d) :
        extended x y (a * c) (b * d) :=
      chain hadd (extMul hmul a k) (by simpa only [mul_comm d] using extMul hmul d h)
    exact fun _ _ _ _ h k => ⟨f h.1 k.1, f h.2 k.2⟩

@[instance_reducible]
private def quotientOrder (x y : S) : PartialOrder (con hadd hmul x y).Quotient where
  le := Quotient.lift₂ (extended x y) fun _ _ _ _ h k => propext
    ⟨fun t => chain hadd h.2 (chain hadd t k.1),
     fun t => chain hadd h.1 (chain hadd t k.2)⟩
  le_refl a := Quotient.inductionOn a fun _ => extend le_rfl
  le_trans a b c := Quotient.inductionOn₃ a b c fun _ _ _ => chain hadd
  le_antisymm a b := Quotient.inductionOn₂ a b fun _ _ h k => Quotient.sound ⟨h, k⟩

include hadd hmul in
/-- A strict inequality at all spectral points allows a single overhead
independent of the power. -/
theorem strictComparison
    (hzero : ∀ a : S, 0 ≤ a) (hunit : ∀ a : S, a ≠ 0 → 1 ≤ a)
    (hbound : ∀ a : S, ∃ n : ℕ, a ≤ (n : S)) (hy : y ≠ 0)
    (h : ∀ f : S →+* ℝ≥0, Monotone f → f x < f y) :
    ∃ C : ℕ, ∀ r : ℕ, x ^ r ≤ (C : S) * y ^ r := by
  let q := con hadd hmul x y
  let : PartialOrder q.Quotient := quotientOrder hadd hmul x y
  have mono : Monotone q.mk' := fun _ _ h => extend h
  have rev : q.mk' y ≤ q.mk' x := ⟨1, by simp [add_comm]⟩
  have add' : ∀ a b c : q.Quotient, a ≤ b → a + c ≤ b + c :=
    fun a b c => Quotient.inductionOn₃ a b c fun _ _ c => extAdd hadd c
  have mul' : ∀ c : q.Quotient, Monotone (fun a => c * a) :=
    fun c a b => Quotient.inductionOn₃ a b c fun _ _ c => extMul hmul c
  have zero' : ∀ a : q.Quotient, 0 ≤ a :=
    fun a => Quotient.inductionOn a fun a => mono (hzero a)
  have unit' : ∀ a : q.Quotient, a ≠ 0 → 1 ≤ a := by
    rintro a ha
    obtain ⟨a, rfl⟩ := q.mk'_surjective a
    exact mono (hunit a (fun e => ha (by simp [e])))
  have bound' : ∀ a : q.Quotient, ∃ n : ℕ, a ≤ (n : q.Quotient) := by
    intro a
    obtain ⟨a, rfl⟩ := q.mk'_surjective a
    obtain ⟨n, hn⟩ := hbound a
    exact ⟨n, by simpa using mono hn⟩
  choose R hR using bound'
  have hempty : TensorSpectrum.stateSet (0 : q.Quotient) 0 = ∅ := by
    apply Set.not_nonempty_iff_eq_empty.mp
    intro hne
    obtain ⟨f, hf, _⟩ := TensorSpectrum.exists_nnreal_character_of_nonempty_stateSet
      0 0 R zero' unit' hR mul' hne
    exact (h (f.comp q.mk') (hf.comp mono)).not_ge (hf rev)
  obtain ⟨m, hm, D, _, hg⟩ := TensorSpectrum.catalyst_of_no_state
    0 0 R add' zero' hR hempty
  simp only [Nat.cast_zero, zero_mul, add_zero] at hg
  obtain ⟨d, rfl⟩ := q.mk'_surjective D
  have h1 : (1 : S) ≤ (m : S) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    simpa [Nat.cast_succ] using hadd _ _ 1 (hzero (n : S))
  have step : q.mk' (d + 1) ≤ q.mk' d := by
    refine le_trans ?_ hg
    simpa [add_comm] using mono (hadd _ _ d h1)
  obtain ⟨s, hs⟩ := step
  exact absorb hadd hmul hzero hbound (hunit y hy) hs

end Unification.OmegaNetworks.Spectrum
end

section
/-! # Uniform exponent savings on the spectrum -/

open scoped NNReal
open Set

namespace Unification.OmegaNetworks.Spectrum

private theorem amplify {x y z : ℝ≥0} (h : x < y) (hz : 0 < z) :
    ∃ m : ℕ, x ^ m * z < y ^ m := by
  have hy : 0 < y := zero_le.trans_lt h
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hz) ((div_lt_one hy).mpr h)
  rw [div_pow, div_lt_div_iff₀ (pow_pos hy m) hz, one_mul] at hm
  exact ⟨m, hm⟩

private theorem extend_gain {x y z : ℝ≥0} {m n : ℕ} (h : x < y)
    (hm : x ^ m * z < y ^ m) (hmn : m ≤ n) : x ^ n * z < y ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [pow_add, pow_add, mul_right_comm]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le h.le k) zero_le).trans_lt
    (mul_lt_mul_of_pos_right hm (pow_pos (zero_le.trans_lt h) k))

/-- The supplier may depend on the point. A finite subcover lets us pay
for any prescribed number of discarded copies with a common exponent. -/
theorem uniform_margin {S I : Type*} [CommSemiring S] [PartialOrder S]
    (hbound : ∀ a : S, ∃ n : ℕ, a ≤ (n : S)) (D : S) (W : I → S) (d : ℕ) (hd : 0 < d)
    (hW : ∀ i, (1 : S) ≤ W i)
    (hgap : ∀ g : S →+* ℝ≥0, Monotone g → ∃ i, g D < g (W i) ^ d) (L : ℕ) :
    ∃ n p : ℕ, 0 < n ∧ p + L < d * n ∧ ∀ g : S →+* ℝ≥0, Monotone g →
      ∃ i, g D ^ n < g (W i) ^ p := by
  classical
  let V (j : I × ℕ) := {v : S → ℝ≥0 | v D < v (W j.1) ^ d ∧
    v D ^ j.2 * v (W j.1) ^ (L + 1) < (v (W j.1) ^ d) ^ j.2}
  have hopen (j : I × ℕ) : IsOpen (V j) := by
    unfold V
    rw [ofPred_and]
    exact (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))
  have hcover : points S ⊆ ⋃ j, V j := by
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨i, hi⟩ := hgap g hg
    have hw : 1 ≤ g (W i) := by simpa only [map_one] using hg (hW i)
    obtain ⟨m, hm⟩ := amplify hi (pow_pos (zero_lt_one.trans_le hw) (L + 1))
    exact mem_iUnion.mpr ⟨(i, m), hi, hm⟩
  obtain ⟨U, hU⟩ := (compact_points hbound).elim_finite_subcover V hopen hcover
  let n := U.sup Prod.snd + L + 1
  have hn : L + 1 ≤ n := by unfold n; omega
  have hdn := hn.trans (Nat.le_mul_of_pos_left n hd)
  refine ⟨n, d * n - (L + 1), by omega, by omega, ?_⟩
  intro g hg
  obtain ⟨⟨i, m⟩, hj, hi, hm⟩ := mem_iUnion₂.mp (hU ⟨g, hg, rfl⟩)
  have hmn : m ≤ U.sup Prod.snd := Finset.le_sup (f := Prod.snd) hj
  have h := extend_gain hi hm (show m ≤ n by unfold n; omega)
  refine ⟨i, lt_of_mul_lt_mul_right (a := g (W i) ^ (L + 1)) ?_ zero_le⟩
  rw [pow_sub_mul_pow _ hdn, pow_mul]
  exact h

end Unification.OmegaNetworks.Spectrum
end

section
/-!
# Tensor powers with a finite menu of supply profiles

Round the multiplicity of each supply upwards after dividing by the
power. The product of all supplies dominates two, so a fixed extra
allocation per supply can pay for all selector words.
-/

open scoped NNReal
open Finset

namespace Unification.OmegaNetworks.Spectrum

variable {S I : Type*} [CommSemiring S] [PartialOrder S] [Fintype I]

private theorem profile_bound [AddLeftMono S] [MulLeftMono S]
    (hzero : ∀ a : S, 0 ≤ a) (W : I → S) (hW : ∀ i, (1 : S) ≤ W i)
    (hconn : (2 : S) ≤ ∏ i, W i) (p : ℕ) :
    ∃ H : Finset (I → ℕ), (∀ h ∈ H, ∑ i, h i ≤ p + Fintype.card I * (Fintype.card I + 1)) ∧
      ∀ z : ℕ, 0 < z → (∑ i, W i ^ p) ^ z ≤ ∑ h ∈ H, ∏ i, W i ^ (h i * z) := by
  classical
  let k := Fintype.card I
  let B := p + k * (k + 1)
  let H := (Fintype.piFinset (fun _ : I => range (B + 1))).filter
    (fun h => (∀ i, k ≤ h i) ∧ ∑ i, h i ≤ B)
  refine ⟨H, fun _ hh => (mem_filter.mp hh).2.2, fun z hz => ?_⟩
  let A := ∑ h ∈ H, ∏ i, W i ^ ((h i - k) * z)
  have term (f : Fin z → I) : (∏ j, W (f j) ^ p) ≤ A := by
    let count (i : I) := (univ.filter (fun j => f j = i)).card
    have hc : ∑ i, count i = z := by
      simpa only [card_univ, Fintype.card_fin] using
        (card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := f) (by simp)).symm
    let h (i : I) := p * count i / z + (k + 1)
    have hform (i : I) : h i = k + (p * count i / z + 1) :=
      Nat.add_left_comm _ _ _
    have hs : ∑ i, h i ≤ B := by
      have hh : ∑ i, p * count i / z ≤ p := by
        apply Nat.le_of_mul_le_mul_right _ hz
        rw [sum_mul]
        calc
          _ ≤ ∑ i, p * count i := sum_le_sum fun _ _ => Nat.div_mul_le_self _ _
          _ = _ := by rw [← mul_sum, hc]
      simpa only [h, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, ← mul_add]
        using Nat.add_le_add_right hh (k * (k + 1))
    have hh : h ∈ H := by
      have hk (i : I) : k ≤ h i := by rw [hform]; exact Nat.le_add_right _ _
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, hk, hs⟩
      intro i
      exact mem_range.mpr (Nat.lt_succ_of_le ((single_le_sum (fun _ _ => Nat.zero_le _)
        (mem_univ i)).trans hs))
    calc
      _ = ∏ i, W i ^ (p * count i) := by
        rw [← prod_fiberwise' univ f (fun i => W i ^ p)]
        simp only [prod_const, pow_mul, count]
      _ ≤ ∏ i, W i ^ ((h i - k) * z) := by
        apply prod_le_prod
        intro i _
        apply pow_le_pow_right' (hW i)
        rw [hform, Nat.add_sub_cancel_left, mul_comm _ z]
        exact (Nat.lt_mul_div_succ _ hz).le
      _ ≤ A := single_le_sum (f := fun h => ∏ i, W i ^ ((h i - k) * z))
        (fun _ _ => hzero _) hh
  have hk : (k : S) ≤ (∏ i, W i) ^ k := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (Nat.lt_two_pow_self (n := k)).le
    calc
      (k : S) ≤ (k : S) + (t : S) := by simpa using add_le_add_right (hzero (t : S)) (k : S)
      _ = (2 : S) ^ k := by rw [← Nat.cast_add, ← ht, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ _ := pow_le_pow_left' hconn k
  calc
    _ = ∑ f : Fin z → I, ∏ j, W (f j) ^ p := Fintype.sum_pow _ _
    _ ≤ ∑ _f : Fin z → I, A := sum_le_sum fun f _ => term f
    _ = (k : S) ^ z * A := by simp [k, nsmul_eq_mul]
    _ ≤ ((∏ i, W i) ^ k) ^ z * A := mul_le_mul_left (pow_le_pow_left' hk z) A
    _ = _ := by
      unfold A
      rw [← pow_mul, ← prod_pow, mul_sum]
      apply sum_congr rfl
      intro h hh
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      rw [← pow_add, ← Nat.add_mul, Nat.add_sub_of_le ((mem_filter.mp hh).2.1 i)]

/-- A strict spectral advantage yields exact comparisons with a common
budget and a finite list of profiles independent of the tensor power. -/
theorem powered_gadget [Nontrivial S] [Nonempty I]
    (hadd : ∀ a b c : S, a ≤ b → a + c ≤ b + c)
    (hmul : ∀ a b c : S, a ≤ b → c * a ≤ c * b)
    (hzero : ∀ a : S, 0 ≤ a) (hunit : ∀ a : S, a ≠ 0 → 1 ≤ a)
    (hbound : ∀ a : S, ∃ n : ℕ, a ≤ (n : S)) (D : S) (W : I → S) (d : ℕ) (hd : 0 < d)
    (hW : ∀ i, (1 : S) ≤ W i)
    (hgap : ∀ g : S →+* ℝ≥0, Monotone g → ∃ i, g D < g (W i) ^ d)
    (hconn : (2 : S) ≤ ∏ i, W i) :
    ∃ (b C : ℕ) (H : Finset (I → ℕ)), 0 < b ∧ (∀ h ∈ H, ∑ i, h i < d * b) ∧
      ∀ z : ℕ, 0 < z → D ^ (b * z) ≤ (C : S) * ∑ h ∈ H, ∏ i, W i ^ (h i * z) := by
  let : AddLeftMono S := ⟨fun c a b h => by simpa only [add_comm] using hadd a b c h⟩
  let : MulLeftMono S := ⟨fun c a b h => hmul a b c h⟩
  obtain ⟨b, p, hb, hp, hprice⟩ :=
    uniform_margin hbound D W d hd hW hgap (Fintype.card I * (Fintype.card I + 1))
  have hy : (∑ i, W i ^ p) ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty I›
    have h : (1 : S) ≤ W i ^ p := by simpa using pow_le_pow_left' (hW i) p
    exact ne_of_gt ((lt_of_le_of_ne (hzero 1) zero_ne_one).trans_le
      (h.trans (single_le_sum (f := fun i => W i ^ p) (fun _ _ => hzero _) (mem_univ i))))
  obtain ⟨C, hC⟩ := strictComparison hadd hmul (x := D ^ b) hzero hunit hbound hy (by
    intro g hg
    obtain ⟨i, hi⟩ := hprice g hg
    simp only [map_pow, map_sum]
    exact hi.trans_le (single_le_sum (f := fun i => g (W i) ^ p) (fun _ _ => zero_le) (mem_univ i)))
  obtain ⟨H, hs, he⟩ := profile_bound hzero W hW hconn p
  refine ⟨b, C, H, hb, fun h hh => (hs h hh).trans_lt hp, fun z hz => ?_⟩
  rw [pow_mul]
  exact (hC z).trans (hmul _ _ _ (he z hz))

end Unification.OmegaNetworks.Spectrum
end
