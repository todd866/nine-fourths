import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Unification.CodesFromCollisions

/-!
# Record Multiplicity Bounds

Multiplicity bound `⌊d / (d - k)⌋`, its three regimes (`< k`, `(k, 2k]`, `> 2k`), and
finite-to-one registration premises with their collision-class and injectivity consequences.

## Mathematical background and scope

This module studies the arithmetic and set-theoretic consequences of the generic record
multiplicity theorem for dynamical systems of mean dimension `k` (dimension per unit time)
observed through `d` real channels at each time step (see `"Mean dimension and finite-to-one maps"`
(2026), and the classical fibre theorem for maps of a compact space of dimension below
`d` into the `d`-cube).

For a system with mean dimension `k ≥ 0` observed through `d` channels (or sampled at rate `a`
along a suspension flow), the channel count separates **three regimes**:

1. **Below the rate (`a < k`):** no observable produces a finite-to-one sampled record.
2. **Between the rate and twice the rate (`k < d ≤ 2k`):** a generic observable's full record is
   finite-to-one with bounded collision classes of size at most `⌊d / (d - k)⌋` (which is at least
   `2` and grows without bound as `d → k⁺`).
3. **Above twice the rate (`d > 2k`):** `⌊d / (d - k)⌋ = 1`, so a generic record is one-to-one —
   a faithful record of the state.

The two structures below are hypotheses for abstract records. For continuous
orbit observations, `Spine.annotated_record_bound` derives `GenericRecordMultiplicity`
on a dense Gδ family under the marker property and `CountableClosedSumDim`.
The conclusion survives adding a finite string. The separate real-rate
`CriticalRegistrationRate` contract quantifies over all real sampling rates.

**Thesis.** The middle regime allows nontrivial collision classes. An upper
bound of two or more does not imply a collision or the formation of a code.

**Scope.** The rate `k` in the cited mathematics is zero for every system of finite dimension or
finite entropy, where one channel generically gives a faithful record. A positive rate describes a
system that supplies new directions per unit time without limit. The bound is an upper bound: this
module does not assert that classes of the maximal size occur, and says nothing at `d = k`.
`MeanDimensionBridge.dense_isGδ_genericRecordMultiplicity` derives `GenericRecordMultiplicity`
for orbit records under the marker property, strict channel excess, and `CountableClosedSumDim`.
The bridge gives the resulting corollaries for a residual set of observables.
`CriticalRegistrationRate` remains a premise. The bridge's sampling discussion explains the
difference between its pointwise conditions on real rates and the positive-rate infimum in
`MeanDimensionSampling.theoremC_sampling_characterization`.
-/

namespace Unification.RecordMultiplicity

open scoped BigOperators

/-! ## 1. The multiplicity bound -/

/-- Fibre multiplicity bound `⌊d / (d - k)⌋` for a dynamical system of mean dimension `k`
observed through `d` real channels at every time step. -/
noncomputable def multiplicityBound (d k : ℝ) : ℕ :=
  Nat.floor (d / (d - k))

private lemma one_le_channel_ratio {d k : ℝ} (hk : 0 ≤ k) (hkd : k < d) :
    1 ≤ d / (d - k) := by
  have hsub : 0 < d - k := sub_pos.mpr hkd
  rw [one_le_div hsub]
  linarith

private lemma channel_ratio_nonneg {d k : ℝ} (hk : 0 ≤ k) (hkd : k < d) :
    0 ≤ d / (d - k) :=
  le_trans zero_le_one (one_le_channel_ratio hk hkd)

/-! ## 2. Regimes, exact bounds, monotonicity, and threshold blowup -/

/-- For `0 ≤ k < d`, the multiplicity bound is at least `1`. -/
theorem one_le_multiplicityBound {d k : ℝ} (hk : 0 ≤ k) (hkd : k < d) :
    1 ≤ multiplicityBound d k := by
  unfold multiplicityBound
  have h : ((1 : ℕ) : ℝ) ≤ d / (d - k) := by
    simpa using one_le_channel_ratio hk hkd
  exact Nat.le_floor h

/-- For `0 ≤ k < d`, `multiplicityBound d k = N` if and only if
`N ≤ d / (d - k) < N + 1`. -/
theorem multiplicityBound_eq_iff {d k : ℝ} (hk : 0 ≤ k) (hkd : k < d) (N : ℕ) :
    multiplicityBound d k = N ↔
      (N : ℝ) ≤ d / (d - k) ∧ d / (d - k) < (N : ℝ) + 1 := by
  unfold multiplicityBound
  exact Nat.floor_eq_iff (channel_ratio_nonneg hk hkd)

/-- **Faithful regime (`2k < d`):** for `0 ≤ k < d`, the multiplicity bound equals `1` if and only
if `2 * k < d`. -/
theorem multiplicityBound_eq_one_iff {d k : ℝ} (hk : 0 ≤ k) (hkd : k < d) :
    multiplicityBound d k = 1 ↔ 2 * k < d := by
  rw [multiplicityBound_eq_iff hk hkd 1]
  have hsub : 0 < d - k := sub_pos.mpr hkd
  have hge : (1 : ℝ) ≤ d / (d - k) := one_le_channel_ratio hk hkd
  simp only [Nat.cast_one]
  constructor
  · intro ⟨_, hlt⟩
    have hlt2 : d / (d - k) < 2 := by linarith
    rw [div_lt_iff₀ hsub] at hlt2
    linarith
  · intro h2k
    refine ⟨hge, ?_⟩
    have hlt2 : d / (d - k) < 2 := by
      rw [div_lt_iff₀ hsub]
      linarith
    linarith

/-- **Middle regime (`k < d ≤ 2k`):** whenever `k < d ≤ 2 * k`, the multiplicity bound is at least
`2`. -/
theorem two_le_multiplicityBound {d k : ℝ} (hkd : k < d) (hd2k : d ≤ 2 * k) :
    2 ≤ multiplicityBound d k := by
  unfold multiplicityBound
  have hsub : 0 < d - k := sub_pos.mpr hkd
  have h2 : ((2 : ℕ) : ℝ) ≤ d / (d - k) := by
    norm_num
    rw [le_div_iff₀ hsub]
    linarith
  exact Nat.le_floor h2

/-- For `0 ≤ k < d`, the multiplicity bound is at least `2` if and only if `d ≤ 2 * k`. -/
theorem two_le_multiplicityBound_iff {d k : ℝ} (hk : 0 ≤ k) (hkd : k < d) :
    2 ≤ multiplicityBound d k ↔ d ≤ 2 * k := by
  constructor
  · intro h2
    by_contra hlt
    push Not at hlt
    have h1 : multiplicityBound d k = 1 :=
      (multiplicityBound_eq_one_iff hk hkd).mpr hlt
    omega
  · exact two_le_multiplicityBound hkd

/-- **Ratio characterization:** for `0 ≤ k < d` and `N ≥ 1`, `multiplicityBound d k = N` if and
only if `1 - 1 / N ≤ k / d < 1 - 1 / (N + 1)`. -/
theorem multiplicityBound_eq_iff_ratio {d k : ℝ} (hk : 0 ≤ k) (hkd : k < d)
    {N : ℕ} (hN : 1 ≤ N) :
    multiplicityBound d k = N ↔
      1 - 1 / (N : ℝ) ≤ k / d ∧ k / d < 1 - 1 / ((N : ℝ) + 1) := by
  rw [multiplicityBound_eq_iff hk hkd N]
  have hd : 0 < d := lt_of_le_of_lt hk hkd
  have hsub : 0 < d - k := sub_pos.mpr hkd
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hmulN : (1 - 1 / (N : ℝ)) * d * (N : ℝ) = ((N : ℝ) - 1) * d := by
    field_simp [hNpos.ne']
  have hmulN1 : (1 - 1 / ((N : ℝ) + 1)) * d * ((N : ℝ) + 1) = (N : ℝ) * d := by
    field_simp [hN1pos.ne']
    ring
  constructor
  · rintro ⟨hle, hlt⟩
    rw [le_div_iff₀ hsub] at hle
    rw [div_lt_iff₀ hsub] at hlt
    constructor
    · rw [le_div_iff₀ hd]
      have hscaled : (1 - 1 / (N : ℝ)) * d * (N : ℝ) ≤ k * (N : ℝ) := by
        rw [hmulN]
        linarith
      exact le_of_mul_le_mul_right hscaled hNpos
    · rw [div_lt_iff₀ hd]
      have hscaled : k * ((N : ℝ) + 1) < (1 - 1 / ((N : ℝ) + 1)) * d * ((N : ℝ) + 1) := by
        rw [hmulN1]
        linarith
      exact lt_of_mul_lt_mul_right hscaled hN1pos.le
  · rintro ⟨hle, hlt⟩
    rw [le_div_iff₀ hd] at hle
    rw [div_lt_iff₀ hd] at hlt
    constructor
    · rw [le_div_iff₀ hsub]
      have hscaled : (1 - 1 / (N : ℝ)) * d * (N : ℝ) ≤ k * (N : ℝ) :=
        mul_le_mul_of_nonneg_right hle hNpos.le
      rw [hmulN] at hscaled
      linarith
    · rw [div_lt_iff₀ hsub]
      have hscaled : k * ((N : ℝ) + 1) < (1 - 1 / ((N : ℝ) + 1)) * d * ((N : ℝ) + 1) :=
        mul_lt_mul_of_pos_right hlt hN1pos
      rw [hmulN1] at hscaled
      linarith

/-- **Channel monotonicity:** adding observation channels (`d ≤ d'`) never raises the multiplicity
bound (for `0 ≤ k < d`). -/
theorem multiplicityBound_anti_channels {d d' k : ℝ} (hk : 0 ≤ k) (hkd : k < d) (hdd' : d ≤ d') :
    multiplicityBound d' k ≤ multiplicityBound d k := by
  unfold multiplicityBound
  apply Nat.floor_mono
  have hsub : 0 < d - k := sub_pos.mpr hkd
  have hsub' : 0 < d' - k := sub_pos.mpr (lt_of_lt_of_le hkd hdd')
  rw [div_le_div_iff₀ hsub' hsub]
  nlinarith

/-- **Rate monotonicity:** raising the mean-dimension rate (`k ≤ k' < d`) never lowers the
multiplicity bound (for `0 ≤ d`, in particular whenever `0 ≤ k ≤ k' < d`). -/
theorem multiplicityBound_mono_rate {d k k' : ℝ} (hd : 0 ≤ d) (hkk' : k ≤ k') (hk'd : k' < d) :
    multiplicityBound d k ≤ multiplicityBound d k' := by
  unfold multiplicityBound
  apply Nat.floor_mono
  have hsub : 0 < d - k := sub_pos.mpr (lt_of_le_of_lt hkk' hk'd)
  have hsub' : 0 < d - k' := sub_pos.mpr hk'd
  rw [div_le_div_iff₀ hsub hsub']
  nlinarith

/-- **Exact value near the threshold:** for `k > 0` and `N ≥ 1`, setting
`d = k * (N + 1) / N` satisfies `k < d` and yields `multiplicityBound d k = N + 1` exactly. -/
theorem multiplicityBound_at_concrete {k : ℝ} (hk : 0 < k) {N : ℕ} (hN : 1 ≤ N) :
    k < k * ((N : ℝ) + 1) / (N : ℝ) ∧
      multiplicityBound (k * ((N : ℝ) + 1) / (N : ℝ)) k = N + 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : k * ((N : ℝ) + 1) / (N : ℝ) - k = k / (N : ℝ) := by
    field_simp [hNpos.ne']
    ring
  have hkd : k < k * ((N : ℝ) + 1) / (N : ℝ) := by
    have hpos : 0 < k / (N : ℝ) := div_pos hk hNpos
    linarith
  refine ⟨hkd, ?_⟩
  unfold multiplicityBound
  rw [hsub]
  have hratio : (k * ((N : ℝ) + 1) / (N : ℝ)) / (k / (N : ℝ)) = ((N + 1 : ℕ) : ℝ) := by
    push_cast
    field_simp [hk.ne', hNpos.ne']
  rw [hratio, Nat.floor_natCast]

/-- **Every positive integer value is attained:** for `k > 0` and every `M ≥ 1`, there exists
`d > k` with `multiplicityBound d k = M`. -/
theorem exists_multiplicityBound_eq {k : ℝ} (hk : 0 < k) {M : ℕ} (hM : 1 ≤ M) :
    ∃ d : ℝ, k < d ∧ multiplicityBound d k = M := by
  rcases eq_or_lt_of_le hM with rfl | hgt
  · refine ⟨3 * k, by linarith, ?_⟩
    exact (multiplicityBound_eq_one_iff hk.le (by linarith)).mpr (by linarith)
  · obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
    have hN : 1 ≤ N := by omega
    obtain ⟨hkd, heq⟩ := multiplicityBound_at_concrete hk hN
    exact ⟨k * ((N : ℝ) + 1) / (N : ℝ), hkd, heq⟩

/-- **Unboundedness near the threshold:** for `k > 0` and every `N : ℕ`, there exists `d > k`
with `N ≤ multiplicityBound d k`. -/
theorem multiplicityBound_unbounded {k : ℝ} (hk : 0 < k) (N : ℕ) :
    ∃ d : ℝ, k < d ∧ N ≤ multiplicityBound d k := by
  obtain ⟨d, hkd, heq⟩ := exists_multiplicityBound_eq hk (Nat.succ_le_succ (Nat.zero_le N))
  exact ⟨d, hkd, by omega⟩

/-! ## 3. Premise: generic record multiplicity and its consequences -/

/-- **Named premise (generic record multiplicity):** taken from the cited mean-dimension fibre
theorem, not proved here. For a state space `X`, a record map `rec : X → R`, and real parameters
`0 ≤ k < d`, every fibre `rec ⁻¹' {r}` is finite and contains at most `multiplicityBound d k`
states. -/
structure GenericRecordMultiplicity {X R : Type*} (rec : X → R) (d k : ℝ) : Prop where
  /-- Nonnegativity of the mean-dimension rate `k`. -/
  rate_nonneg : 0 ≤ k
  /-- Strict channel excess `k < d`. -/
  rate_lt_channels : k < d
  /-- Every fibre of the record map is finite. -/
  fibre_finite : ∀ r : R, (rec ⁻¹' {r}).Finite
  /-- Every fibre has cardinality at most `multiplicityBound d k = ⌊d / (d - k)⌋`. -/
  fibre_ncard_le : ∀ r : R, (rec ⁻¹' {r}).ncard ≤ multiplicityBound d k

namespace GenericRecordMultiplicity

/-- **Consistency witness:** any injective record map satisfies `GenericRecordMultiplicity` for
every `0 ≤ k < d`. -/
theorem of_injective {X R : Type*} {rec : X → R} {d k : ℝ}
    (hk : 0 ≤ k) (hkd : k < d) (hinj : Function.Injective rec) :
    GenericRecordMultiplicity rec d k where
  rate_nonneg := hk
  rate_lt_channels := hkd
  fibre_finite r := by
    have hsub : (rec ⁻¹' {r}).Subsingleton := fun x hx y hy =>
      hinj ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm)
    exact hsub.finite
  fibre_ncard_le r := by
    have hsub : (rec ⁻¹' {r}).Subsingleton := fun x hx y hy =>
      hinj ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm)
    have : Finite (rec ⁻¹' {r}) := hsub.finite.to_subtype
    exact (Set.ncard_le_one_iff_subsingleton.mpr hsub).trans (one_le_multiplicityBound hk hkd)

/-- **Consequence 3a (faithful regime):** if `2 * k < d`, then `rec` is injective. -/
theorem injective_of_two_mul_lt {X R : Type*} {rec : X → R} {d k : ℝ}
    (h : GenericRecordMultiplicity rec d k) (h2k : 2 * k < d) :
    Function.Injective rec := by
  intro x y hxy
  have h1 : multiplicityBound d k = 1 :=
    (multiplicityBound_eq_one_iff h.rate_nonneg h.rate_lt_channels).mpr h2k
  have hle : (rec ⁻¹' {rec x}).ncard ≤ 1 := by
    rw [← h1]
    exact h.fibre_ncard_le (rec x)
  have : Finite (rec ⁻¹' {rec x}) := (h.fibre_finite (rec x)).to_subtype
  have hsub : (rec ⁻¹' {rec x}).Subsingleton :=
    Set.ncard_le_one_iff_subsingleton.mp hle
  exact hsub (show rec x = rec x from rfl) (show rec y = rec x from hxy.symm)

/-- The equivalence class of a state `x` under `CodesFromCollisions.collisionKernel rec` is the
record fibre `rec ⁻¹' {rec x}`. -/
theorem collisionKernel_class_eq_fibre {X R : Type*} (rec : X → R) (x : X) :
    {y : X | (CodesFromCollisions.collisionKernel rec).r x y} = rec ⁻¹' {rec x} := by
  ext y
  change rec x = rec y ↔ rec y = rec x
  exact eq_comm

/-- **Consequence 3b (collision classes by representative):** every collision class of `rec` under
`CodesFromCollisions.collisionKernel rec` is finite and has at most `multiplicityBound d k`
elements. -/
theorem collisionClass_by_state_le {X R : Type*} {rec : X → R} {d k : ℝ}
    (h : GenericRecordMultiplicity rec d k) (x : X) :
    {y : X | (CodesFromCollisions.collisionKernel rec).r x y}.Finite ∧
      {y : X | (CodesFromCollisions.collisionKernel rec).r x y}.ncard ≤
        multiplicityBound d k := by
  rw [collisionKernel_class_eq_fibre]
  exact ⟨h.fibre_finite (rec x), h.fibre_ncard_le (rec x)⟩

/-- **Consequence 3b (collision classes in the quotient):** every equivalence class
`q : Quotient (CodesFromCollisions.collisionKernel rec)` is finite and has at most
`multiplicityBound d k` elements. -/
theorem collisionClass_quotient_le {X R : Type*} {rec : X → R} {d k : ℝ}
    (h : GenericRecordMultiplicity rec d k)
    (q : Quotient (CodesFromCollisions.collisionKernel rec)) :
    {x : X | Quotient.mk (CodesFromCollisions.collisionKernel rec) x = q}.Finite ∧
      {x : X | Quotient.mk (CodesFromCollisions.collisionKernel rec) x = q}.ncard ≤
        multiplicityBound d k := by
  refine Quotient.inductionOn q fun x => ?_
  have heq :
      {y : X | Quotient.mk (CodesFromCollisions.collisionKernel rec) y =
          Quotient.mk (CodesFromCollisions.collisionKernel rec) x} =
        rec ⁻¹' {rec x} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, Quotient.eq]
    rfl
  rw [heq]
  exact ⟨h.fibre_finite (rec x), h.fibre_ncard_le (rec x)⟩

/-- For finite `X` and decidable equality on `R`, every `Finset` collision class
`CodesFromCollisions.collisionClass rec r` has cardinality at most `multiplicityBound d k`. -/
theorem finset_collisionClass_card_le {X R : Type*} [Fintype X] [DecidableEq R]
    {rec : X → R} {d k : ℝ} (h : GenericRecordMultiplicity rec d k) (r : R) :
    (CodesFromCollisions.collisionClass rec r).card ≤ multiplicityBound d k := by
  have hcoe : (CodesFromCollisions.collisionClass rec r : Set X) = rec ⁻¹' {r} := by
    ext x
    simp [CodesFromCollisions.collisionClass]
  rw [← Set.ncard_coe_finset, hcoe]
  exact h.fibre_ncard_le r

/-- **Consequence 3c (finite state count via `codeImage`):** for finite `X` and decidable equality
on `R`, `Fintype.card X ≤ multiplicityBound d k * (CodesFromCollisions.codeImage rec).card`, where
`CodesFromCollisions.codeImage rec = Finset.univ.image rec` is the set of distinct realized
records. -/
theorem card_le_mul_card_codeImage {X R : Type*} [Fintype X] [DecidableEq R]
    {rec : X → R} {d k : ℝ} (h : GenericRecordMultiplicity rec d k) :
    Fintype.card X ≤ multiplicityBound d k * (CodesFromCollisions.codeImage rec).card := by
  have hpart : Fintype.card X =
      ∑ r ∈ CodesFromCollisions.codeImage rec,
        (CodesFromCollisions.collisionClass rec r).card := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset X)) (t := CodesFromCollisions.codeImage rec) (f := rec)
      (fun x _ => Finset.mem_image_of_mem rec (Finset.mem_univ x))
    simpa [CodesFromCollisions.collisionClass] using h1
  rw [hpart]
  calc
    ∑ r ∈ CodesFromCollisions.codeImage rec, (CodesFromCollisions.collisionClass rec r).card
        ≤ ∑ _r ∈ CodesFromCollisions.codeImage rec, multiplicityBound d k :=
      Finset.sum_le_sum fun r _ => h.finset_collisionClass_card_le r
    _ = (CodesFromCollisions.codeImage rec).card * multiplicityBound d k := by
      rw [Finset.sum_const, smul_eq_mul]
    _ = multiplicityBound d k * (CodesFromCollisions.codeImage rec).card := mul_comm _ _

/-- **Consequence 3c (finite state count via `Set.range`):** for any finite state space `X`,
`Fintype.card X ≤ multiplicityBound d k * (Set.range rec).ncard`. -/
theorem card_le_mul_range_ncard {X R : Type*} [Fintype X]
    {rec : X → R} {d k : ℝ} (h : GenericRecordMultiplicity rec d k) :
    Fintype.card X ≤ multiplicityBound d k * (Set.range rec).ncard := by
  classical
  have hrange : (CodesFromCollisions.codeImage rec : Set R) = Set.range rec := by
    ext r
    simp [CodesFromCollisions.codeImage]
  rw [← hrange, Set.ncard_coe_finset]
  exact h.card_le_mul_card_codeImage

end GenericRecordMultiplicity

/-! ## 4. Premise: critical registration rate and uniqueness -/

/-- A map `f : X → Y` is finite-to-one when every fibre `f ⁻¹' {y}` is finite. -/
def FiniteToOne {X Y : Type*} (f : X → Y) : Prop :=
  ∀ y : Y, (f ⁻¹' {y}).Finite

/-- **Named premise (critical registration rate):** taken from the cited mean-dimension sampling
theorem, not proved here. A real threshold `k` for a family of sampled record maps
`sampledRec a φ : X → Rec` (indexed by sampling rate `a : ℝ` and observable `φ : Obs`) such that
some observable yields a finite-to-one sampled record whenever `a > k`, and no observable does
whenever `a < k`. -/
structure CriticalRegistrationRate {X Obs Rec : Type*}
    (sampledRec : ℝ → Obs → X → Rec) (k : ℝ) : Prop where
  /-- Above the threshold (`a > k`), some observable yields a finite-to-one sampled record. -/
  above_exists_finiteToOne : ∀ a : ℝ, k < a → ∃ φ : Obs, FiniteToOne (sampledRec a φ)
  /-- Below the threshold (`a < k`), no observable yields a finite-to-one sampled record. -/
  below_no_finiteToOne : ∀ a : ℝ, a < k → ∀ φ : Obs, ¬ FiniteToOne (sampledRec a φ)

namespace CriticalRegistrationRate

/-- The critical registration rate is the greatest lower bound of the set of sampling rates at
which some observable produces a finite-to-one sampled record. -/
theorem isGLB {X Obs Rec : Type*} {sampledRec : ℝ → Obs → X → Rec} {k : ℝ}
    (h : CriticalRegistrationRate sampledRec k) :
    IsGLB {a : ℝ | ∃ φ : Obs, FiniteToOne (sampledRec a φ)} k := by
  constructor
  · intro a ha
    by_contra hlt
    push Not at hlt
    rcases ha with ⟨φ, hφ⟩
    exact h.below_no_finiteToOne a hlt φ hφ
  · intro m hm
    by_contra hlt
    push Not at hlt
    have hmid : (k + m) / 2 ∈ {a : ℝ | ∃ φ : Obs, FiniteToOne (sampledRec a φ)} :=
      h.above_exists_finiteToOne ((k + m) / 2) (by linarith)
    have hle : m ≤ (k + m) / 2 := hm hmid
    linarith

/-- **Uniqueness of the critical registration rate:** any two thresholds satisfying
`CriticalRegistrationRate` for the same sampled-record family coincide. -/
theorem unique {X Obs Rec : Type*} {sampledRec : ℝ → Obs → X → Rec} {k₁ k₂ : ℝ}
    (h₁ : CriticalRegistrationRate sampledRec k₁)
    (h₂ : CriticalRegistrationRate sampledRec k₂) :
    k₁ = k₂ :=
  h₁.isGLB.unique h₂.isGLB

/-- The critical registration rate equals the infimum of all sampling rates allowing a
finite-to-one sampled record. -/
theorem eq_sInf {X Obs Rec : Type*} {sampledRec : ℝ → Obs → X → Rec} {k : ℝ}
    (h : CriticalRegistrationRate sampledRec k) :
    k = sInf {a : ℝ | ∃ φ : Obs, FiniteToOne (sampledRec a φ)} :=
  (h.isGLB.csInf_eq ⟨k + 1, h.above_exists_finiteToOne (k + 1) (lt_add_one k)⟩).symm

end CriticalRegistrationRate

end Unification.RecordMultiplicity
