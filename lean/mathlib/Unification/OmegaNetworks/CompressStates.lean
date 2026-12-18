-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.CompressOrbit
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Compactness for approximate projective eigenstates

The finite-intersection property of the compact state set yields a common
fixed point. Applying it to states subject to linear inequalities gives a
monotone multiplicative character satisfying the same bounds.
-/

namespace Unification.OmegaNetworks.States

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

end Unification.OmegaNetworks.States

namespace Unification.OmegaNetworks.States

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

end Unification.OmegaNetworks.States

/-!
# A compact convex fixed-point theorem for normalized multiplication

Finite geometric averages supply approximate eigenstates. Compactness gives an exact eigenstate.
-/

namespace Unification.OmegaNetworks.States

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

end Unification.OmegaNetworks.States

/-!
# Finite iteration through frozen affine slices
-/

namespace Unification.OmegaNetworks.States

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

end Unification.OmegaNetworks.States

namespace Unification.OmegaNetworks.States

open Set

variable {S : Type*} [CommSemiring S] [PartialOrder S]

/-- Normalized additive monotone states with the additional detection inequality.
Multiplicativity is deliberately not included. -/
def stateSet (T : S) (k : ℕ) : Set (S → ℝ) :=
  {f | f 0 = 0 ∧ f 1 = 1 ∧ (∀ x y, f (x + y) = f x + f y) ∧
    Monotone f ∧ ∀ s, (k : ℝ) * f s ≤ f (T * s)}

/-- Individual conditions, each of which uses only finitely many coordinates. -/
inductive StateConstraint (S : Type*) [CommSemiring S] [PartialOrder S] where
  | zero
  | one
  | add (x y : S)
  | order (x y : S) (h : x ≤ y)
  | detect (s : S)

def StateConstraint.Holds (T : S) (k : ℕ) (f : S → ℝ) :
    StateConstraint S → Prop
  | .zero => f 0 = 0
  | .one => f 1 = 1
  | .add x y => f (x + y) = f x + f y
  | .order x y _ => f x ≤ f y
  | .detect s => (k : ℝ) * f s ≤ f (T * s)

theorem mem_stateSet_iff (T : S) (k : ℕ) (f : S → ℝ) :
    f ∈ stateSet T k ↔ ∀ c : StateConstraint S, c.Holds T k f := by
  constructor
  · rintro ⟨hzero, hone, hadd, hmono, hdetect⟩ c
    cases c with
    | zero => exact hzero
    | one => exact hone
    | add x y => exact hadd x y
    | order x y h => exact hmono h
    | detect s => exact hdetect s
  · intro h
    exact ⟨h .zero, h .one, fun x y => h (.add x y),
      fun _ _ hxy => h (.order _ _ hxy), fun s => h (.detect s)⟩

theorem StateConstraint.isClosed (T : S) (k : ℕ) (c : StateConstraint S) :
    IsClosed {f : S → ℝ | c.Holds T k f} := by
  cases c with
  | zero => exact isClosed_eq (continuous_apply 0) continuous_const
  | one => exact isClosed_eq (continuous_apply 1) continuous_const
  | add x y =>
    exact isClosed_eq (continuous_apply (x + y))
      ((continuous_apply x).add (continuous_apply y))
  | order x y _ => exact isClosed_le (continuous_apply x) (continuous_apply y)
  | detect s =>
    exact isClosed_le (continuous_const.mul (continuous_apply s))
      (continuous_apply (T * s))

theorem stateSet_isClosed (T : S) (k : ℕ) : IsClosed (stateSet T k) := by
  have heq : stateSet T k = ⋂ c : StateConstraint S, {f | c.Holds T k f} := by
    ext f
    simp only [mem_iInter, mem_ofPred_eq, mem_stateSet_iff]
  rw [heq]
  exact isClosed_iInter fun c => c.isClosed T k

theorem stateSet_convex (T : S) (k : ℕ) : Convex ℝ (stateSet T k) := by
  intro f hf g hg a b ha hb hab
  change a * f 0 + b * g 0 = 0 ∧ a * f 1 + b * g 1 = 1 ∧
    (∀ x y, a * f (x + y) + b * g (x + y) =
      (a * f x + b * g x) + (a * f y + b * g y)) ∧
    Monotone (fun x => a * f x + b * g x) ∧
    ∀ s, (k : ℝ) * (a * f s + b * g s) ≤
      a * f (T * s) + b * g (T * s)
  refine ⟨by rw [hf.1, hg.1]; ring, by simpa [hf.2.1, hg.2.1] using hab, ?_, ?_, ?_⟩
  · intro x y
    rw [hf.2.2.1, hg.2.2.1]
    ring
  · intro x y hxy
    exact add_le_add (mul_le_mul_of_nonneg_left (hf.2.2.2.1 hxy) ha)
      (mul_le_mul_of_nonneg_left (hg.2.2.2.1 hxy) hb)
  · intro s
    have h := add_le_add (mul_le_mul_of_nonneg_left (hf.2.2.2.2 s) ha)
      (mul_le_mul_of_nonneg_left (hg.2.2.2.2 s) hb)
    nlinarith

end Unification.OmegaNetworks.States

/-!
# Multiplicative states with linear inequalities

The inequalities hold after multiplication by every element. This
ensures invariance under normalized multiplication. In a valued
restriction semiring, nonzero elements can have price below one;
an additive multiple suffices for the fixed-point argument.
-/

namespace Unification.OmegaNetworks.Compression.Spectrum

open Unification.OmegaNetworks.States Set

variable {S I : Type*} [CommSemiring S] [PartialOrder S]

theorem constrained_character
    (hmul : ∀ a b c : S, a ≤ b → c * a ≤ c * b) (hzero : ∀ a : S, 0 ≤ a)
    (A B : I → S) (c : I → ℝ) (fixed : Set I)
    (lower : ∀ x ≠ 0, ∃ i ∈ fixed, A i = 1 ∧ B i = x)
    (upper : ∀ x, ∃ i ∈ fixed, A i = x ∧ B i = 1)
    (hs : ∀ J : Finset I, ∃ f : S →+ ℝ, f 1 = 1 ∧ Monotone f ∧
      ∀ i, i ∈ fixed ∨ i ∈ J → ∀ U, f (A i * U) ≤ c i * f (B i * U)) :
    ∃ g : S →+* ℝ, Monotone g ∧ ∀ i, g (A i) ≤ c i * g (B i) := by
  choose R hR eR h1 using upper
  let C (i : I) : Set (S → ℝ) := {f | ∀ U, f (A i * U) ≤ c i * f (B i * U)}
  let K := stateSet (0 : S) 0 ∩ ⋂ i, C i
  let V := stateSet (0 : S) 0 ∩ ⋂ i ∈ fixed, C i
  have incl : K ⊆ V := fun _ hf => ⟨hf.1, mem_iInter₂.mpr fun i _ => mem_iInter.mp hf.2 i⟩
  have closed (i : I) : IsClosed (C i) := by
    unfold C
    rw [ofPred_forall]
    exact isClosed_iInter fun U =>
      isClosed_le (continuous_apply _) (continuous_const.mul (continuous_apply _))
  have bound (f : S → ℝ) (hf : f ∈ V) (x : S) : 0 ≤ f x ∧ f x ≤ c (R x) := by
    refine ⟨by rw [← hf.1.1]; exact hf.1.2.2.2.1 (hzero x), ?_⟩
    simpa only [eR, h1, mul_one, hf.1.2.1] using mem_iInter₂.mp hf.2 (R x) (hR x) 1
  have hc : IsCompact V := by
    have hb : IsCompact {f : S → ℝ | ∀ x, f x ∈ Icc 0 (c (R x))} :=
      isCompact_pi_infinite fun _ => isCompact_Icc
    exact hb.of_isClosed_subset
      ((stateSet_isClosed 0 0).inter (isClosed_iInter fun i => isClosed_iInter fun _ => closed i))
      bound
  have compact : IsCompact K :=
    hc.of_isClosed_subset ((stateSet_isClosed 0 0).inter (isClosed_iInter closed)) incl
  have ne : K.Nonempty := by
    have hh : (V ∩ ⋂ i, C i).Nonempty := by
      apply hc.inter_iInter_nonempty C closed
      intro J
      obtain ⟨f, h1, hf, hj⟩ := hs J
      exact ⟨f, ⟨⟨f.map_zero, h1, f.map_add, hf, by simp⟩,
        mem_iInter₂.mpr fun i hi => hj i (.inl hi)⟩, mem_iInter₂.mpr fun i hi => hj i (.inr hi)⟩
    obtain ⟨f, hf, hC⟩ := hh
    exact ⟨f, hf.1, hC⟩
  have convex : Convex ℝ K := by
    apply (stateSet_convex (0 : S) 0).inter
    apply convex_iInter
    intro i f hf g hg a b ha hb _ U
    change a * f (A i * U) + b * g (A i * U) ≤ c i * (a * f (B i * U) + b * g (B i * U))
    calc
      _ ≤ a * (c i * f (B i * U)) + b * (c i * g (B i * U)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hf U) ha) (mul_le_mul_of_nonneg_left (hg U) hb)
      _ = _ := by ring
  have nat (f : S → ℝ) (hf : f ∈ K) (n : ℕ) (z : S) : f (n * z) = n * f z := by
    let F : S →+ ℝ := { toFun := f, map_zero' := hf.1.1, map_add' := hf.1.2.2.1 }
    change F _ = _ * F _
    rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  have lo (z : S) (hz : z ≠ 0) : ∃ n : ℕ, 0 < n ∧ ∀ f ∈ K, 1 ≤ f (n * z) := by
    obtain ⟨i, _, ha, hb⟩ := lower z hz
    obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (c i))
    refine ⟨n, Nat.cast_pos.mp ((le_max_left _ _).trans_lt hn), fun f hf => ?_⟩
    rw [nat f hf]
    have hl := mem_iInter.mp hf.2 i 1
    simp only [mul_one, ha, hb, hf.1.2.1] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hn.le) (bound f (incl hf) z).1)
  have pos (f : S → ℝ) (hf : f ∈ K) (z : S) (hz : z ≠ 0) : 0 < f z := by
    obtain ⟨n, _, hn⟩ := lo z hz
    have h := zero_lt_one.trans_le (hn f hf)
    rw [nat f hf] at h
    exact pos_of_mul_pos_right h (Nat.cast_nonneg _)
  have invariant (z : S) (hz : z ≠ 0) : MapsTo (projective z) K K := by
    intro f hf
    have hp := pos f hf z hz
    refine ⟨⟨projective_zero z f hf.1.1, projective_one z f hp.ne', ?_, ?_, ?_⟩, ?_⟩
    · intro x y
      unfold projective
      rw [mul_add, hf.1.2.2.1, add_div]
    · exact fun x y h => div_le_div_of_nonneg_right (hf.1.2.2.2.1 (hmul _ _ _ h)) hp.le
    · simp [projective, hf.1.1]
    · refine mem_iInter.mpr fun i U => ?_
      change f (z * (A i * U)) / f z ≤ c i * (f (z * (B i * U)) / f z)
      rw [mul_left_comm z, mul_left_comm z, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mem_iInter.mp hf.2 i (z * U)) hp.le
  have point : ∃ f ∈ K, ∀ z x, f (z * x) = f z * f x := by
    apply multiplicative_of_finite_common_points K compact fun _ hf => hf.1.1
    apply finite_common_points_of_slice_fixedPoints K ne compact convex (fun _ hf => hf.1.2.1)
      (fun f hf z hz => (pos f hf z hz).ne') invariant
    intro L hL hn hc hv hi z hz
    obtain ⟨n, hn', hl⟩ := lo z hz
    have eq (f : S → ℝ) (hf : f ∈ L) : projective ((n : S) * z) f = projective z f := by
      funext x
      unfold projective
      rw [mul_assoc, nat f (hL hf), nat f (hL hf)]
      exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hn'.ne')
    obtain ⟨f, hf, he⟩ := projective_fixedPoint_of_compact_convex L ((n : S) * z) (c ∘ R)
      hn hc hv (fun f hf => (hL hf).1.2.1) (fun f hf => bound f (incl (hL hf)))
      (fun f hf => hl f (hL hf)) (fun f hf => by rw [eq f hf]; exact hi z hz hf)
    exact ⟨f, hf, (eq f hf).symm.trans he⟩
  obtain ⟨f, hf, hfmul⟩ := point
  let g : S →+* ℝ :=
    { toFun := f, map_zero' := hf.1.1, map_one' := hf.1.2.1,
      map_add' := hf.1.2.2.1, map_mul' := hfmul }
  refine ⟨g, hf.1.2.2.2.1, fun i => ?_⟩
  change f (A i) ≤ c i * f (B i)
  simpa only [mul_one] using mem_iInter.mp hf.2 i 1

end Unification.OmegaNetworks.Compression.Spectrum
