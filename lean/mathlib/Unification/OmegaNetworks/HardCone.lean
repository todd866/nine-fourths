-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.Convex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Quot
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-! # Catalysts in the additive-state obstruction -/

namespace Unification.OmegaNetworks.TensorSpectrum

variable {S : Type*} [CommSemiring S] [PartialOrder S]

/-- The stable equality supplied by a cleared finite additive certificate. -/
def StableEquality (a b : S) : Prop := ∃ c : S, a + c = b + c

omit [PartialOrder S] in
theorem StableEquality.refl (a : S) : StableEquality a a := ⟨0, rfl⟩

omit [PartialOrder S] in
theorem StableEquality.symm {a b : S} (h : StableEquality a b) :
    StableEquality b a := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.symm⟩

omit [PartialOrder S] in
theorem StableEquality.trans {a b c : S}
    (hab : StableEquality a b) (hbc : StableEquality b c) :
    StableEquality a c := by
  obtain ⟨u, hu⟩ := hab
  obtain ⟨v, hv⟩ := hbc
  refine ⟨u + v, ?_⟩
  calc
    a + (u + v) = (a + u) + v := by ring
    _ = (b + u) + v := by rw [hu]
    _ = (b + v) + u := by ring
    _ = (c + v) + u := by rw [hv]
    _ = c + (u + v) := by ring

omit [PartialOrder S] in
theorem StableEquality.add {a b c d : S}
    (hab : StableEquality a b) (hcd : StableEquality c d) :
    StableEquality (a + c) (b + d) := by
  obtain ⟨u, hu⟩ := hab
  obtain ⟨v, hv⟩ := hcd
  refine ⟨u + v, ?_⟩
  calc
    a + c + (u + v) = (a + u) + (c + v) := by ring
    _ = (b + u) + (d + v) := by rw [hu, hv]
    _ = b + d + (u + v) := by ring

theorem stable_certificate_to_catalyst
    (hadd : ∀ a b c : S, a ≤ b → a + c ≤ b + c)
    {m k : ℕ} {T s x y : S} (hxy : x ≤ y)
    (hstable : StableEquality ((m : S) + y + T * s) (x + (k : S) * s)) :
    ∃ D : S, D + (m : S) + T * s ≤ D + (k : S) * s := by
  obtain ⟨c, hc⟩ := hstable
  refine ⟨y + c, ?_⟩
  calc
    y + c + (m : S) + T * s = ((m : S) + y + T * s) + c := by ring
    _ = (x + (k : S) * s) + c := hc
    _ = x + ((k : S) * s + c) := by ring
    _ ≤ y + ((k : S) * s + c) := hadd _ _ _ hxy
    _ = y + c + (k : S) * s := by ring

omit [PartialOrder S] in
theorem additiveMap_natCast (F : S →+ ℕ) (hF : F 1 = 1) (n : ℕ) :
    F (n : S) = n := by
  induction n with
  | zero => simp only [Nat.cast_zero, F.map_zero]
  | succ n ih => rw [Nat.cast_succ, F.map_add, ih, hF]

/-- Additive flattening rank, not ordinary tensor rank, rules out `s = 0`. -/
theorem catalyst_nonzero (F : S →+ ℕ) (hF : F 1 = 1) (hmono : Monotone F)
    {D T s : S} {m k : ℕ} (hm : 0 < m)
    (h : D + (m : S) + T * s ≤ D + (k : S) * s) : s ≠ 0 := by
  intro hs
  subst s
  have h' := hmono h
  simp only [mul_zero, add_zero, F.map_add, additiveMap_natCast F hF] at h'
  omega

/-- Additive iteration retains one fixed `D`, while both gains scale with `n`. -/
theorem catalyst_additive_iteration
    (hadd : ∀ a b c : S, a ≤ b → a + c ≤ b + c)
    {D T s : S} {m k : ℕ}
    (h : D + (m : S) + T * s ≤ D + (k : S) * s) (n : ℕ) :
    D + (n : S) * (m : S) + (n : S) * (T * s) ≤
      D + (n : S) * ((k : S) * s) := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, add_zero, le_refl]
  | succ n ih =>
    rw [Nat.cast_succ]
    calc
      D + ((n : S) + 1) * (m : S) + ((n : S) + 1) * (T * s) =
          (D + (m : S) + T * s) + ((n : S) * (m : S) + (n : S) * (T * s)) := by ring
      _ ≤ (D + (k : S) * s) + ((n : S) * (m : S) + (n : S) * (T * s)) :=
        hadd _ _ _ h
      _ = (D + (n : S) * (m : S) + (n : S) * (T * s)) + (k : S) * s := by ring
      _ ≤ (D + (n : S) * ((k : S) * s)) + (k : S) * s := hadd _ _ _ ih
      _ = D + ((n : S) + 1) * ((k : S) * s) := by ring

/-- Absorb the fixed catalyst using its rank bound and `1 ≤ s`. -/
theorem catalyst_absorbed_comparison
    (hadd : ∀ a b c : S, a ≤ b → a + c ≤ b + c)
    (hmul : ∀ a b c : S, a ≤ b → c * a ≤ c * b)
    (hzero : ∀ a : S, 0 ≤ a)
    {D T s : S} {m k r : ℕ} (hD : D ≤ (r : S)) (hs : 1 ≤ s)
    (h : D + (m : S) + T * s ≤ D + (k : S) * s) (n : ℕ) :
    (n : S) * T * s ≤ ((n * k + r : ℕ) : S) * s := by
  have hDs : D ≤ (r : S) * s :=
    hD.trans (by simpa only [mul_one] using hmul 1 s (r : S) hs)
  calc
    (n : S) * T * s = 0 + ((n : S) * (T * s)) := by ring
    _ ≤ (D + (n : S) * (m : S)) + ((n : S) * (T * s)) :=
      hadd _ _ _ (hzero _)
    _ ≤ D + (n : S) * ((k : S) * s) := catalyst_additive_iteration hadd h n
    _ ≤ (r : S) * s + (n : S) * ((k : S) * s) := hadd _ _ _ hDs
    _ = ((n * k + r : ℕ) : S) * s := by rw [Nat.cast_add, Nat.cast_mul]; ring

/-- Iteration of a catalytic multiplicative comparison does not cancel the tensor. -/
theorem catalytic_power_iteration
    (hmul : ∀ a b c : S, a ≤ b → c * a ≤ c * b)
    {a b s : S} (h : b * s ≤ a * s) (j : ℕ) :
    b ^ j * s ≤ a ^ j * s := by
  induction j with
  | zero => simp only [pow_zero, one_mul, le_refl]
  | succ j ih =>
    calc
      b ^ (j + 1) * s = b ^ j * (b * s) := by ring
      _ ≤ b ^ j * (a * s) := hmul _ _ _ h
      _ = a * (b ^ j * s) := by ring
      _ ≤ a * (a ^ j * s) := hmul _ _ _ ih
      _ = a ^ (j + 1) * s := by ring

end Unification.OmegaNetworks.TensorSpectrum

/-! # The compact additive-state space -/

namespace Unification.OmegaNetworks.TensorSpectrum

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

theorem state_natCast {T : S} {k : ℕ} {f : S → ℝ}
    (hf : f ∈ stateSet T k) (n : ℕ) : f (n : S) = (n : ℝ) := by
  induction n with
  | zero => simpa only [Nat.cast_zero] using hf.1
  | succ n ih =>
    rw [Nat.cast_succ, hf.2.2.1, ih, hf.2.1, Nat.cast_succ]

/-- The coordinate box uses ordinary rank only as a finite upper bound. -/
def coordinateBox (R : S → ℕ) : Set (S → ℝ) :=
  {f | ∀ s, f s ∈ Icc 0 (R s : ℝ)}

omit [CommSemiring S] [PartialOrder S] in
theorem coordinateBox_isCompact (R : S → ℕ) : IsCompact (coordinateBox R) :=
  isCompact_pi_infinite fun _ => isCompact_Icc

theorem stateSet_subset_coordinateBox (T : S) (k : ℕ) (R : S → ℕ)
    (hzero : ∀ s : S, 0 ≤ s) (hR : ∀ s : S, s ≤ (R s : S)) :
    stateSet T k ⊆ coordinateBox R := by
  intro f hf s
  constructor
  · simpa only [hf.1] using hf.2.2.2.1 (hzero s)
  · simpa only [state_natCast hf] using hf.2.2.2.1 (hR s)

theorem stateSet_isCompact (T : S) (k : ℕ) (R : S → ℕ)
    (hzero : ∀ s : S, 0 ≤ s) (hR : ∀ s : S, s ≤ (R s : S)) :
    IsCompact (stateSet T k) :=
  (coordinateBox_isCompact R).of_isClosed_subset (stateSet_isClosed T k)
    (stateSet_subset_coordinateBox T k R hzero hR)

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

/-- Compactness gives an actual finite subsystem when no state exists. -/
theorem finite_inconsistent_subsystem (T : S) (k : ℕ) (R : S → ℕ)
    (hnone : stateSet T k = ∅) :
    ∃ F : Finset (StateConstraint S),
      ¬ ∃ f ∈ coordinateBox R, ∀ c ∈ F, c.Holds T k f := by
  have hempty : (coordinateBox R ∩
      ⋂ c : StateConstraint S, {f | c.Holds T k f}) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro f ⟨_, hf⟩
    have hstate : f ∈ stateSet T k := (mem_stateSet_iff T k f).mpr
      (by simpa only [mem_iInter, mem_ofPred_eq] using hf)
    rw [hnone] at hstate
    exact hstate
  obtain ⟨F, hF⟩ := (coordinateBox_isCompact R).elim_finite_subfamily_closed
    (fun c : StateConstraint S => {f | c.Holds T k f})
    (fun c => c.isClosed T k) (Set.disjoint_iff_inter_eq_empty.mpr hempty)
  refine ⟨F, ?_⟩
  rintro ⟨f, hf, hconstraints⟩
  have hmem : f ∈ coordinateBox R ∩
      ⋂ c ∈ F, {f | c.Holds T k f} :=
    ⟨hf, by simpa only [mem_iInter, mem_ofPred_eq] using hconstraints⟩
  exact Set.disjoint_left.mp hF hmem.1 hmem.2

end Unification.OmegaNetworks.TensorSpectrum

namespace Unification.OmegaNetworks.TensorSpectrum

open Set

variable {S : Type*} [CommSemiring S] [PartialOrder S]

noncomputable def StateConstraint.coordinates (T : S) : StateConstraint S → Finset S := by
  classical
  exact fun c => match c with
    | .zero => {0}
    | .one => {1}
    | .add x y => {x + y, x, y}
    | .order x y _ => {x, y}
    | .detect s => {T * s, s}

theorem StateConstraint.holds_congr (T : S) (k : ℕ) (c : StateConstraint S)
    {f g : S → ℝ} (h : ∀ x ∈ c.coordinates T, f x = g x) :
    c.Holds T k f ↔ c.Holds T k g := by
  classical
  cases c with
  | zero => simp only [StateConstraint.Holds, h 0 (by simp [StateConstraint.coordinates])]
  | one => simp only [StateConstraint.Holds, h 1 (by simp [StateConstraint.coordinates])]
  | add x y =>
    simp only [StateConstraint.Holds, h (x + y) (by simp [StateConstraint.coordinates]),
      h x (by simp [StateConstraint.coordinates]), h y (by simp [StateConstraint.coordinates])]
  | order x y hxy =>
    simp only [StateConstraint.Holds, h x (by simp [StateConstraint.coordinates]),
      h y (by simp [StateConstraint.coordinates])]
  | detect s =>
    simp only [StateConstraint.Holds, h (T * s) (by simp [StateConstraint.coordinates]),
      h s (by simp [StateConstraint.coordinates])]

/-- A finite obstruction includes only these coordinate bounds; no infinite
system is passed silently to the finite rational cone theorem. -/
theorem finite_coordinate_obstruction (T : S) (k : ℕ) (R : S → ℕ)
    (hnone : stateSet T k = ∅) :
    ∃ (F : Finset (StateConstraint S)) (U : Finset S),
      0 ∈ U ∧ 1 ∈ U ∧
      (∀ c ∈ F, c.coordinates T ⊆ U) ∧
      ¬ ∃ f : S → ℝ, (∀ s ∈ U, f s ∈ Icc 0 (R s : ℝ)) ∧
        ∀ c ∈ F, c.Holds T k f := by
  classical
  obtain ⟨F, hF⟩ := finite_inconsistent_subsystem T k R hnone
  let U : Finset S := {0, 1} ∪ F.biUnion (fun c => c.coordinates T)
  have hsub : ∀ c ∈ F, c.coordinates T ⊆ U := by
    intro c hc x hx
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨c, hc, hx⟩))
  refine ⟨F, U, by simp [U], by simp [U], hsub, ?_⟩
  rintro ⟨f, hbox, hconstraints⟩
  let g : S → ℝ := fun s => if s ∈ U then f s else 0
  apply hF
  refine ⟨g, ?_, ?_⟩
  · intro s
    by_cases hs : s ∈ U
    · simpa only [g, ite_eq_left hs] using hbox s hs
    · simp only [g, ite_eq_right hs, mem_Icc, le_refl, true_and]
      positivity
  · intro c hc
    apply (c.holds_congr T k (f := f) (g := g) ?_).mp (hconstraints c hc)
    intro x hx
    simp only [g, ite_eq_left (hsub c hc hx)]

end Unification.OmegaNetworks.TensorSpectrum

/-! # Reconstruction of one rational variable -/

namespace Unification.OmegaNetworks.TensorSpectrum

/-- The one-variable reconstruction step of linear inequality elimination.
Zero coefficients require a nonnegative constant, and each positive/negative
pair requires a nonnegative elimination combination. These conditions suffice
for a rational solution to every original inequality. -/
theorem exists_nonneg_affine_of_pairwise {ι : Type*} [Fintype ι]
    (a b : ι → ℚ)
    (hzero : ∀ i, a i = 0 → 0 ≤ b i)
    (hpair : ∀ i j, 0 < a i → a j < 0 →
      0 ≤ (-a j) * b i + a i * b j) :
    ∃ x : ℚ, ∀ i, 0 ≤ a i * x + b i := by
  classical
  let P : Finset ι := Finset.univ.filter (fun i => 0 < a i)
  by_cases hP : P.Nonempty
  · obtain ⟨p, hpP, hmax⟩ := P.exists_max_image (fun i => -b i / a i) hP
    have hp : 0 < a p := (Finset.mem_filter.mp hpP).2
    have hpx : a p * (-b p / a p) = -b p :=
      mul_div_cancel₀ _ (ne_of_gt hp)
    refine ⟨-b p / a p, ?_⟩
    intro i
    rcases lt_trichotomy (a i) 0 with hi | hi | hi
    · have hprod : 0 ≤ a p * (a i * (-b p / a p) + b i) := by
        calc
          0 ≤ (-a i) * b p + a p * b i := hpair p i hp hi
          _ = a i * (a p * (-b p / a p)) + a p * b i := by
            rw [hpx]
            ring
          _ = a p * (a i * (-b p / a p) + b i) := by ring
      exact nonneg_of_mul_nonneg_right hprod hp
    · simpa [hi] using hzero i hi
    · have hiP : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have hbound : -b i ≤ a i * (-b p / a p) :=
        (div_le_iff₀' hi).mp (hmax i hiP)
      linarith only [hbound]
  · have hnonpos : ∀ i, a i ≤ 0 := by
      intro i
      apply le_of_not_gt
      intro hi
      exact hP ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let N : Finset ι := Finset.univ.filter (fun i => a i < 0)
    by_cases hN : N.Nonempty
    · obtain ⟨n, hnN, hmin⟩ := N.exists_min_image (fun i => -b i / a i) hN
      refine ⟨-b n / a n, ?_⟩
      intro i
      by_cases hi : a i < 0
      · have hiN : i ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        have hbound : -b i ≤ a i * (-b n / a n) :=
          (le_div_iff_of_neg' hi).mp (hmin i hiN)
        linarith only [hbound]
      · have hi0 : a i = 0 := le_antisymm (hnonpos i) (le_of_not_gt hi)
        simpa [hi0] using hzero i hi0
    · refine ⟨0, ?_⟩
      intro i
      have hnonneg : 0 ≤ a i := by
        apply le_of_not_gt
        intro hi
        exact hN ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      have hi0 : a i = 0 := le_antisymm (hnonpos i) hnonneg
      simpa using hzero i hi0

end Unification.OmegaNetworks.TensorSpectrum

/-! # Finite rational alternatives -/

open scoped BigOperators

namespace Unification.OmegaNetworks.TensorSpectrum.AdditiveCone

universe u

/-- A negative constant obtained as a nonnegative rational combination of rows. -/
structure RationalCertificate {ι : Type u} [Fintype ι] {n : ℕ}
    (a : ι → Fin n → ℚ) (b : ι → ℚ) where
  weight : ι → ℚ
  nonneg : ∀ i, 0 ≤ weight i
  cancel : ∀ k, ∑ i, weight i * a i k = 0
  negative : ∑ i, weight i * b i < 0

theorem weighted_sum_assoc {ι κ : Type*} [Fintype ι] [Fintype κ]
    (d : κ → ℚ) (w : κ → ι → ℚ) (v : ι → ℚ) :
    (∑ i, (∑ j, d j * w j i) * v i) =
      ∑ j, d j * (∑ i, w j i * v i) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

private abbrev EliminationIndex {ι : Type u} {n : ℕ}
    (a : ι → Fin (n + 1) → ℚ) :=
  {i : ι // a i 0 = 0} ⊕
    ({i : ι // 0 < a i 0} × {i : ι // a i 0 < 0})

private noncomputable def eliminationWeight {ι : Type u} {n : ℕ}
    (a : ι → Fin (n + 1) → ℚ) (j : EliminationIndex a) (i : ι) : ℚ := by
  classical
  exact match j with
  | Sum.inl z => if i = z.val then 1 else 0
  | Sum.inr p =>
      (if i = p.1.val then -a p.2.val 0 else 0) +
      (if i = p.2.val then a p.1.val 0 else 0)

private theorem eliminationWeight_nonneg {ι : Type u} {n : ℕ}
    (a : ι → Fin (n + 1) → ℚ) (j : EliminationIndex a) (i : ι) :
    0 ≤ eliminationWeight a j i := by
  classical
  cases j with
  | inl z => simp only [eliminationWeight]; split <;> norm_num
  | inr p =>
      simp only [eliminationWeight]
      apply add_nonneg
      · split
        · exact neg_nonneg.mpr p.2.property.le
        · exact le_rfl
      · split
        · exact p.1.property.le
        · exact le_rfl

private theorem eliminationWeight_zero {ι : Type u} [Fintype ι] {n : ℕ}
    (a : ι → Fin (n + 1) → ℚ) (z : {i : ι // a i 0 = 0})
    (v : ι → ℚ) :
    (∑ i, eliminationWeight a (Sum.inl z) i * v i) = v z.val := by
  classical
  simp [eliminationWeight]

private theorem eliminationWeight_pair {ι : Type u} [Fintype ι] {n : ℕ}
    (a : ι → Fin (n + 1) → ℚ)
    (p : {i : ι // 0 < a i 0} × {i : ι // a i 0 < 0}) (v : ι → ℚ) :
    (∑ i, eliminationWeight a (Sum.inr p) i * v i) =
      (-a p.2.val 0) * v p.1.val + a p.1.val 0 * v p.2.val := by
  classical
  simp [eliminationWeight, add_mul, Finset.sum_add_distrib, ite_mul]

private theorem eliminationWeight_head {ι : Type u} [Fintype ι] {n : ℕ}
    (a : ι → Fin (n + 1) → ℚ) (j : EliminationIndex a) :
    (∑ i, eliminationWeight a j i * a i 0) = 0 := by
  cases j with
  | inl z => rw [eliminationWeight_zero]; exact z.property
  | inr p => rw [eliminationWeight_pair]; ring

/-- A finite rational affine system has a solution or a rational obstruction.
    The alternatives are constructed by elimination of one coordinate at a time. -/
theorem rational_alternative (n : ℕ) :
    ∀ {ι : Type u} [Fintype ι] (a : ι → Fin n → ℚ) (b : ι → ℚ),
      (∃ x : Fin n → ℚ, ∀ i, 0 ≤ (∑ k, a i k * x k) + b i) ∨
        Nonempty (RationalCertificate a b) := by
  classical
  induction n with
  | zero =>
      intro ι _ a b
      by_cases h : ∀ i, 0 ≤ b i
      · left
        exact ⟨Fin.elim0, by simpa using h⟩
      · right
        obtain ⟨i, hi⟩ := not_forall.mp h
        have hi : b i < 0 := lt_of_not_ge hi
        refine ⟨{
          weight := fun j => if j = i then 1 else 0
          nonneg := ?_
          cancel := ?_
          negative := ?_
        }⟩
        · intro j; split <;> norm_num
        · intro k; exact Fin.elim0 k
        · simpa using hi
  | succ n ih =>
      intro ι _ a b
      let J := EliminationIndex a
      let : Fintype J := inferInstanceAs (Fintype (EliminationIndex a))
      let w : J → ι → ℚ := eliminationWeight a
      let a' : J → Fin n → ℚ := fun j k => ∑ i, w j i * a i k.succ
      let b' : J → ℚ := fun j => ∑ i, w j i * b i
      rcases ih a' b' with h | hc
      · obtain ⟨x, hx⟩ := h
        let residual : ι → ℚ := fun i => (∑ k, a i k.succ * x k) + b i
        have hres (j : J) : 0 ≤ ∑ i, w j i * residual i := by
          have heq : (∑ i, w j i * residual i) =
              (∑ k, a' j k * x k) + b' j := by
            simp only [residual, mul_add, Finset.sum_add_distrib, b', a']
            congr 1
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro k hk
            apply Finset.sum_congr rfl
            intro i hi
            ring
          rw [heq]
          exact hx j
        have hz : ∀ i, a i 0 = 0 → 0 ≤ residual i := by
          intro i hi
          have h := hres (Sum.inl ⟨i, hi⟩)
          simpa only [w, eliminationWeight_zero] using h
        have hp : ∀ i j, 0 < a i 0 → a j 0 < 0 →
            0 ≤ (-a j 0) * residual i + a i 0 * residual j := by
          intro i j hi hj
          have h := hres (Sum.inr (⟨i, hi⟩, ⟨j, hj⟩))
          simpa only [w, eliminationWeight_pair] using h
        obtain ⟨x₀, hx₀⟩ := TensorSpectrum.exists_nonneg_affine_of_pairwise
          (fun i => a i 0) residual hz hp
        left
        refine ⟨Fin.cases x₀ x, ?_⟩
        intro i
        simpa only [Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
          residual, add_assoc] using hx₀ i
      · let c := Classical.choice hc
        right
        refine ⟨{
          weight := fun i => ∑ j, c.weight j * w j i
          nonneg := ?_
          cancel := ?_
          negative := ?_
        }⟩
        · intro i
          exact Finset.sum_nonneg fun j hj =>
            mul_nonneg (c.nonneg j) (eliminationWeight_nonneg a j i)
        · intro k
          refine Fin.cases ?_ (fun k => ?_) k
          · rw [weighted_sum_assoc]
            have hhead (j : J) : (∑ i, w j i * a i 0) = 0 :=
              eliminationWeight_head a j
            simp_rw [hhead, mul_zero]
            simp
          · rw [weighted_sum_assoc]
            exact c.cancel k
        · rw [weighted_sum_assoc]
          exact c.negative

/-- Infeasibility produces an actual certificate, rather than an assumed
    separation functional or a real coefficient vector. -/
theorem rational_certificate_of_infeasible {ι : Type u} [Fintype ι] {n : ℕ}
    (a : ι → Fin n → ℚ) (b : ι → ℚ)
    (h : ¬ ∃ x : Fin n → ℚ, ∀ i, 0 ≤ (∑ k, a i k * x k) + b i) :
    Nonempty (RationalCertificate a b) := by
  rcases rational_alternative n a b with hs | hc
  · exact False.elim (h hs)
  · exact hc

end Unification.OmegaNetworks.TensorSpectrum.AdditiveCone

/-! # Clearing denominators in finite rational cones -/

namespace Unification.OmegaNetworks.TensorSpectrum.AdditiveCone

open scoped BigOperators

/-- A common positive denominator for a finite rational vector, with signs
preserved coordinatewise. The product construction includes the empty type. -/
theorem exists_pos_nat_mul_eq_int {ι : Type*} [Fintype ι] (c : ι → ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∃ z : ι → ℤ,
      (∀ i, (z i : ℚ) = (m : ℚ) * c i) ∧
      (∀ i, 0 ≤ c i → 0 ≤ z i) := by
  classical
  let m : ℕ := ∏ i, (c i).den
  let z : ι → ℤ := fun i =>
    (∏ j ∈ Finset.univ.erase i, (c j).den : ℕ) * (c i).num
  have hm : 0 < m := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (c i).den_pos.ne')
  refine ⟨m, hm, z, ?_, ?_⟩
  · intro i
    have hprod : m = (∏ j ∈ Finset.univ.erase i, (c j).den) * (c i).den :=
      (Finset.prod_erase_mul Finset.univ (fun j => (c j).den)
        (Finset.mem_univ i)).symm
    dsimp only [z]
    simp only [Int.cast_mul, Int.cast_natCast]
    rw [hprod, Nat.cast_mul, mul_assoc, Rat.den_mul_eq_num]
  · intro i hi
    exact Int.mul_nonneg (Int.natCast_nonneg _) (Rat.num_nonneg.mpr hi)

/-- A nonnegative rational coefficient vector has a positive integral scaling
which is a nonnegative integer coefficient vector. -/
theorem exists_nonneg_int_scaling {ι : Type*} [Fintype ι]
    (c : ι → ℚ) (hc : ∀ i, 0 ≤ c i) :
    ∃ m : ℕ, 0 < m ∧ ∃ z : ι → ℤ,
      (∀ i, 0 ≤ z i) ∧ (∀ i, (z i : ℚ) = (m : ℚ) * c i) := by
  obtain ⟨m, hm, z, hz, hnonneg⟩ := exists_pos_nat_mul_eq_int c
  exact ⟨m, hm, z, fun i => hnonneg i (hc i), hz⟩

/-- Scaling rational coefficients scales each finite integer linear form. -/
theorem cast_sum_mul_of_cleared {ι : Type*} [Fintype ι]
    {c : ι → ℚ} {z : ι → ℤ} {m : ℕ}
    (hz : ∀ i, (z i : ℚ) = (m : ℚ) * c i) (v : ι → ℤ) :
    ((∑ i, z i * v i : ℤ) : ℚ) = (m : ℚ) * ∑ i, c i * (v i : ℚ) := by
  rw [Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Int.cast_mul, hz i, mul_assoc]

/-- A rational linear identity becomes an integer linear identity once its
coefficients have been cleared. -/
theorem sum_mul_eq_nat_mul_of_cleared {ι : Type*} [Fintype ι]
    {c : ι → ℚ} {z : ι → ℤ} {m : ℕ}
    (hz : ∀ i, (z i : ℚ) = (m : ℚ) * c i) (v : ι → ℤ) (b : ℤ)
    (h : ∑ i, c i * (v i : ℚ) = (b : ℚ)) :
    ∑ i, z i * v i = (m : ℤ) * b := by
  apply Rat.intCast_injective
  rw [cast_sum_mul_of_cleared hz v, h, Int.cast_mul, Int.cast_natCast]

end Unification.OmegaNetworks.TensorSpectrum.AdditiveCone

/-! # Integer finite obstruction -/

open scoped BigOperators

namespace Unification.OmegaNetworks.TensorSpectrum.AdditiveCone

universe u

/-- Infeasibility certificate with integer weights for a real-infeasible integer system. -/
theorem integer_certificate_of_no_real_solution {ι : Type u} [Fintype ι] {n : ℕ}
    (a : ι → Fin n → ℤ) (b : ι → ℤ)
    (h : ¬ ∃ x : Fin n → ℝ,
      ∀ i, 0 ≤ (∑ k, (a i k : ℝ) * x k) + (b i : ℝ)) :
    ∃ c : ι → ℤ, (∀ i, 0 ≤ c i) ∧
      (∀ k, ∑ i, c i * a i k = 0) ∧ (∑ i, c i * b i) < 0 := by
  classical
  have hq : ¬ ∃ x : Fin n → ℚ,
      ∀ i, 0 ≤ (∑ k, (a i k : ℚ) * x k) + (b i : ℚ) := by
    rintro ⟨x, hx⟩
    apply h
    refine ⟨fun k => (x k : ℝ), ?_⟩
    intro i
    change (0 : ℝ) ≤ (∑ k, (a i k : ℝ) * (x k : ℝ)) + (b i : ℝ)
    exact_mod_cast hx i
  obtain ⟨c⟩ := rational_certificate_of_infeasible
    (fun i k => (a i k : ℚ)) (fun i => (b i : ℚ)) hq
  obtain ⟨m, hm, z, hz, hzpos⟩ := exists_pos_nat_mul_eq_int c.weight
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  refine ⟨z, (fun i => hzpos i (c.nonneg i)), ?_, ?_⟩
  · intro k
    have heq : (∑ i, (z i : ℚ) * (a i k : ℚ)) = 0 := by
      simp_rw [hz]
      rw [show (∑ i, (m : ℚ) * c.weight i * (a i k : ℚ)) =
        (m : ℚ) * (∑ i, c.weight i * (a i k : ℚ)) by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          ring]
      rw [c.cancel, mul_zero]
    exact_mod_cast heq
  · have hneg : (∑ i, (z i : ℚ) * (b i : ℚ)) < 0 := by
      simp_rw [hz]
      rw [show (∑ i, (m : ℚ) * c.weight i * (b i : ℚ)) =
        (m : ℚ) * (∑ i, c.weight i * (b i : ℚ)) by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          ring]
      exact mul_neg_of_pos_of_neg hm' c.negative
    exact_mod_cast hneg

private abbrev NormalizedRow (ι κ : Type u) := ι ⊕ (κ ⊕ (κ ⊕ Bool))

private def normalizedCoefficients {ι κ : Type u} {n : ℕ}
    (g : ι → Fin n → ℤ) (r : κ → Fin n → ℤ) (unit : Fin n → ℤ) :
    NormalizedRow ι κ → Fin n → ℤ
  | Sum.inl i => g i
  | Sum.inr (Sum.inl j) => r j
  | Sum.inr (Sum.inr (Sum.inl j)) => fun k => -r j k
  | Sum.inr (Sum.inr (Sum.inr true)) => unit
  | Sum.inr (Sum.inr (Sum.inr false)) => fun k => -unit k

private def normalizedConstants {ι κ : Type u} : NormalizedRow ι κ → ℤ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr (Sum.inl _)) => 0
  | Sum.inr (Sum.inr (Sum.inr true)) => -1
  | Sum.inr (Sum.inr (Sum.inr false)) => 1

/-- The finite integer cone certificate.

Failure of a normalized real functional that kills the additive relations and
is nonnegative on the inequality vectors yields a strictly positive integer
multiple of the negative unit, with nonnegative integer cone coefficients and
unrestricted integer relation coefficients.
-/
theorem integer_cone_certificate_of_no_state
    {ι κ : Type u} [Fintype ι] [Fintype κ] {n : ℕ}
    (g : ι → Fin n → ℤ) (r : κ → Fin n → ℤ) (unit : Fin n → ℤ)
    (h : ¬ ∃ L : Fin n → ℝ,
      (∑ k, (unit k : ℝ) * L k) = 1 ∧
      (∀ i, 0 ≤ ∑ k, (g i k : ℝ) * L k) ∧
      (∀ j, (∑ k, (r j k : ℝ) * L k) = 0)) :
    ∃ m : ℤ, 0 < m ∧ ∃ c : ι → ℤ, ∃ d : κ → ℤ,
      (∀ i, 0 ≤ c i) ∧
      ∀ k, -m * unit k = (∑ i, c i * g i k) + ∑ j, d j * r j k := by
  classical
  let a := normalizedCoefficients g r unit
  let b : NormalizedRow ι κ → ℤ := normalizedConstants
  have hsys : ¬ ∃ L : Fin n → ℝ,
      ∀ i, 0 ≤ (∑ k, (a i k : ℝ) * L k) + (b i : ℝ) := by
    rintro ⟨L, hL⟩
    apply h
    refine ⟨L, ?_, ?_, ?_⟩
    · have hp := hL (Sum.inr (Sum.inr (Sum.inr true)))
      have hn := hL (Sum.inr (Sum.inr (Sum.inr false)))
      simp only [a, b, normalizedCoefficients, normalizedConstants,
        Int.cast_neg, Int.cast_one, neg_mul, Finset.sum_neg_distrib] at hp hn
      linarith
    · intro i
      have hi := hL (Sum.inl i)
      simpa only [a, b, normalizedCoefficients, normalizedConstants,
        Int.cast_zero, add_zero] using hi
    · intro j
      have hp := hL (Sum.inr (Sum.inl j))
      have hn := hL (Sum.inr (Sum.inr (Sum.inl j)))
      simp only [a, b, normalizedCoefficients, normalizedConstants,
        Int.cast_neg, Int.cast_zero, neg_mul, Finset.sum_neg_distrib, add_zero] at hp hn
      linarith
  obtain ⟨w, hwpos, hwzero, hwneg⟩ :=
    integer_certificate_of_no_real_solution a b hsys
  let α := w (Sum.inr (Sum.inr (Sum.inr true)))
  let β := w (Sum.inr (Sum.inr (Sum.inr false)))
  let c : ι → ℤ := fun i => w (Sum.inl i)
  let d : κ → ℤ := fun j =>
    w (Sum.inr (Sum.inl j)) - w (Sum.inr (Sum.inr (Sum.inl j)))
  have hm : 0 < α - β := by
    have hneg : -α + β < 0 := by
      simpa [b, normalizedConstants, Fintype.sum_sum_type, α, β] using hwneg
    linarith
  refine ⟨α - β, hm, c, d, (fun i => hwpos (Sum.inl i)), ?_⟩
  intro k
  have heq := hwzero k
  have heq' : (∑ i, c i * g i k) + (∑ j, d j * r j k) +
      (α - β) * unit k = 0 := by
    simp only [a, normalizedCoefficients, Fintype.sum_sum_type,
      Fintype.sum_bool, mul_neg, Finset.sum_neg_distrib] at heq
    simp only [d, sub_mul, Finset.sum_sub_distrib]
    dsimp [c, α, β] at *
    linarith
  linarith

end Unification.OmegaNetworks.TensorSpectrum.AdditiveCone

/-! # The stable additive group of a commutative semiring -/

namespace Unification.OmegaNetworks.TensorSpectrum

variable {S : Type*} [CommSemiring S]

private def stablePairRel (p q : S × S) : Prop :=
  ∃ c : S, p.1 + q.2 + c = q.1 + p.2 + c

private theorem stablePairRel_refl (p : S × S) : stablePairRel p p :=
  ⟨0, rfl⟩

private theorem stablePairRel_symm {p q : S × S}
    (h : stablePairRel p q) : stablePairRel q p := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.symm⟩

private theorem stablePairRel_trans {p q r : S × S}
    (hpq : stablePairRel p q) (hqr : stablePairRel q r) :
    stablePairRel p r := by
  obtain ⟨c, hc⟩ := hpq
  obtain ⟨d, hd⟩ := hqr
  refine ⟨q.2 + c + d, ?_⟩
  calc
    p.1 + r.2 + (q.2 + c + d) = (p.1 + q.2 + c) + (r.2 + d) := by ring
    _ = (q.1 + p.2 + c) + (r.2 + d) := by rw [hc]
    _ = (q.1 + r.2 + d) + (p.2 + c) := by ring
    _ = (r.1 + q.2 + d) + (p.2 + c) := by rw [hd]
    _ = r.1 + p.2 + (q.2 + c + d) := by ring

private def stablePairSetoid (S : Type*) [CommSemiring S] : Setoid (S × S) where
  r := stablePairRel
  iseqv := ⟨stablePairRel_refl, stablePairRel_symm, stablePairRel_trans⟩

/-- The additive group obtained by identifying formal differences whose cross
sums agree after adjoining one common catalyst. -/
def StableGroup (S : Type*) [CommSemiring S] := Quotient (stablePairSetoid S)

namespace StableGroup

/-- The formal difference represented by `(a, b)`. -/
def mk (a b : S) : StableGroup S := Quotient.mk _ (a, b)

@[simp]
theorem mk_eq_mk_iff (a b c d : S) :
    mk a b = mk c d ↔ ∃ u : S, a + d + u = c + b + u :=
  Quotient.eq

private theorem stablePairRel_add {p p' q q' : S × S}
    (hp : stablePairRel p p') (hq : stablePairRel q q') :
    stablePairRel (p.1 + q.1, p.2 + q.2) (p'.1 + q'.1, p'.2 + q'.2) := by
  obtain ⟨c, hc⟩ := hp
  obtain ⟨d, hd⟩ := hq
  refine ⟨c + d, ?_⟩
  change (p.1 + q.1) + (p'.2 + q'.2) + (c + d) =
    (p'.1 + q'.1) + (p.2 + q.2) + (c + d)
  calc
    (p.1 + q.1) + (p'.2 + q'.2) + (c + d) =
        (p.1 + p'.2 + c) + (q.1 + q'.2 + d) := by ring
    _ = (p'.1 + p.2 + c) + (q'.1 + q.2 + d) := by rw [hc, hd]
    _ = (p'.1 + q'.1) + (p.2 + q.2) + (c + d) := by ring

private theorem stablePairRel_swap {p q : S × S}
    (h : stablePairRel p q) : stablePairRel (p.2, p.1) (q.2, q.1) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  change p.2 + q.1 + c = q.2 + p.1 + c
  simpa only [add_comm] using hc.symm

instance : Zero (StableGroup S) := ⟨mk 0 0⟩

instance : Add (StableGroup S) :=
  ⟨Quotient.map₂ (fun p q : S × S => (p.1 + q.1, p.2 + q.2))
    (fun _ _ hp _ _ hq => stablePairRel_add hp hq)⟩

instance : Neg (StableGroup S) :=
  ⟨Quotient.map (fun p : S × S => (p.2, p.1))
    (fun _ _ h => stablePairRel_swap h)⟩

@[simp]
theorem mk_zero_zero : mk (0 : S) 0 = 0 := rfl

@[simp]
theorem mk_add (a b c d : S) : mk a b + mk c d = mk (a + c) (b + d) := rfl

@[simp]
theorem mk_neg (a b : S) : -mk a b = mk b a := rfl

instance : AddCommGroup (StableGroup S) where
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  add_assoc x y z := by
    refine Quotient.inductionOn₃ x y z ?_
    intro p q r
    change mk ((p.1 + q.1) + r.1) ((p.2 + q.2) + r.2) =
      mk (p.1 + (q.1 + r.1)) (p.2 + (q.2 + r.2))
    simp only [add_assoc]
  zero_add x := by
    refine Quotient.inductionOn x ?_
    intro p
    change mk (0 + p.1) (0 + p.2) = mk p.1 p.2
    simp only [zero_add]
  add_zero x := by
    refine Quotient.inductionOn x ?_
    intro p
    change mk (p.1 + 0) (p.2 + 0) = mk p.1 p.2
    simp only [add_zero]
  add_comm x y := by
    refine Quotient.inductionOn₂ x y ?_
    intro p q
    change mk (p.1 + q.1) (p.2 + q.2) = mk (q.1 + p.1) (q.2 + p.2)
    simp only [add_comm]
  neg_add_cancel x := by
    refine Quotient.inductionOn x ?_
    intro p
    change mk (p.2 + p.1) (p.1 + p.2) = mk 0 0
    apply Quotient.sound
    exact ⟨0, by change (p.2 + p.1) + 0 + 0 = 0 + (p.1 + p.2) + 0; ring⟩
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Every stable group element is represented by one pair. -/
theorem exists_mk (x : StableGroup S) : ∃ a b : S, x = mk a b := by
  refine Quotient.inductionOn x ?_
  intro p
  exact ⟨p.1, p.2, rfl⟩

/-- The canonical additive map into the stable group. -/
def embed : S →+ StableGroup S where
  toFun a := mk a 0
  map_zero' := rfl
  map_add' a b := by
    change mk (a + b) 0 = mk (a + b) (0 + 0)
    rw [zero_add]

@[simp]
theorem embed_apply (a : S) : embed a = mk a 0 := rfl

/-- Equality of embedded semiring elements is exactly stable equality. -/
theorem embed_eq_embed_iff (a b : S) :
    embed a = embed b ↔ StableEquality a b := by
  change mk a 0 = mk b 0 ↔ ∃ c : S, a + c = b + c
  rw [mk_eq_mk_iff]
  simp only [add_zero]

/-- A pair is zero exactly when its two entries are stably equal. -/
theorem mk_eq_zero_iff (a b : S) : mk a b = 0 ↔ StableEquality a b := by
  change mk a b = mk 0 0 ↔ ∃ c : S, a + c = b + c
  rw [mk_eq_mk_iff]
  simp only [zero_add, add_zero]

/-- Formal pairs are differences of canonical embedded elements. -/
theorem mk_eq_sub_embed (a b : S) : mk a b = embed a - embed b := by
  rw [sub_eq_add_neg]
  change mk a b = mk (a + 0) (0 + b)
  simp only [add_zero, zero_add]

end StableGroup

end Unification.OmegaNetworks.TensorSpectrum

open scoped BigOperators

namespace Unification.OmegaNetworks.TensorSpectrum.AdditiveCone

universe u

section Evaluation

variable {G : Type*} [AddCommGroup G] {n : ℕ}

def evaluate (v : Fin n → G) (z : Fin n → ℤ) : G := ∑ k, z k • v k

theorem evaluate_add (v : Fin n → G) (a b : Fin n → ℤ) :
    evaluate v (fun k => a k + b k) = evaluate v a + evaluate v b := by
  simp [evaluate, add_zsmul, Finset.sum_add_distrib]

theorem evaluate_scalar (v : Fin n → G) (c : ℤ) (a : Fin n → ℤ) :
    evaluate v (fun k => c * a k) = c • evaluate v a := by
  simp [evaluate, mul_smul, Finset.smul_sum]

theorem evaluate_sum {ι : Type*} [Fintype ι]
    (v : Fin n → G) (a : ι → Fin n → ℤ) :
    evaluate v (fun k => ∑ i, a i k) = ∑ i, evaluate v (a i) := by
  simp only [evaluate, Finset.sum_smul]
  rw [Finset.sum_comm]

theorem evaluate_certificate {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : Fin n → G) (g : ι → Fin n → ℤ) (r : κ → Fin n → ℤ)
    (unit : Fin n → ℤ) (m : ℤ) (c : ι → ℤ) (d : κ → ℤ)
    (h : ∀ k, -m * unit k = (∑ i, c i * g i k) + ∑ j, d j * r j k) :
    (-m) • evaluate v unit =
      (∑ i, c i • evaluate v (g i)) + ∑ j, d j • evaluate v (r j) := by
  have h' := congrArg (evaluate v) (funext h)
  simpa only [evaluate_scalar, evaluate_add, evaluate_sum] using h'

end Evaluation

section Stable

open Unification.OmegaNetworks.TensorSpectrum

variable {S : Type*} [CommSemiring S] [PartialOrder S]

private theorem nsmul_le_nsmul_of_add
    (hadd : ∀ a b c : S, a ≤ b → a + c ≤ b + c)
    {a b : S} (h : a ≤ b) (n : ℕ) : n • a ≤ n • b := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [succ_nsmul]
      exact (hadd _ _ _ ih).trans (by
        simpa only [add_comm] using hadd _ _ (n • b) h)

private theorem sum_le_sum_of_add {ι : Type*}
    (hadd : ∀ a b c : S, a ≤ b → a + c ≤ b + c)
    (F : Finset ι) (a b : ι → S) (h : ∀ i ∈ F, a i ≤ b i) :
    ∑ i ∈ F, a i ≤ ∑ i ∈ F, b i := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F hi ih =>
      simp only [Finset.sum_insert hi]
      apply (hadd _ _ _ (h i (Finset.mem_insert_self _ _))).trans
      have hF := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      simpa only [add_comm] using hadd _ _ (b i) hF

omit [PartialOrder S] in
private theorem embed_natCast (m : ℕ) :
    StableGroup.embed (S := S) (m : S) = m • StableGroup.embed (S := S) 1 := by
  have h := (StableGroup.embed (S := S)).map_nsmul m 1
  simpa only [nsmul_eq_mul, mul_one] using h

omit [PartialOrder S] in
/-- Rearranging a group-completion equality gives precisely the stable equality
required by the catalytic argument. -/
theorem stable_of_group_balance (m k : ℕ) (T s x y : S)
    (h : (-((m : ℕ) : ℤ)) • StableGroup.embed (S := S) 1 =
      (StableGroup.embed y - StableGroup.embed x) +
        (StableGroup.embed (T * s) - StableGroup.embed ((k : S) * s))) :
    StableEquality ((m : S) + y + T * s) (x + (k : S) * s) := by
  apply (StableGroup.embed_eq_embed_iff _ _).mp
  rw [(StableGroup.embed (S := S)).map_add ((m : S) + y) (T * s),
    (StableGroup.embed (S := S)).map_add (m : S) y,
    (StableGroup.embed (S := S)).map_add x ((k : S) * s)]
  have hm : (-((m : ℕ) : ℤ)) • StableGroup.embed (S := S) 1 =
      -StableGroup.embed (S := S) (m : S) := by
    rw [neg_smul, natCast_zsmul, ← embed_natCast]
  rw [hm] at h
  have h' := congrArg (fun z => StableGroup.embed (S := S) (m : S) +
    StableGroup.embed x + StableGroup.embed ((k : S) * s) + z) h
  have heq : StableGroup.embed x + StableGroup.embed ((k : S) * s) =
      StableGroup.embed (S := S) (m : S) + StableGroup.embed y +
        StableGroup.embed (T * s) := by
    convert h' using 1 <;> abel
  exact heq.symm

/-- Evaluate and combine a finite integer cone certificate.  Each row consists
of a monotonicity difference and a detection difference; either summand may be
zero. The unrestricted additive-relation coefficients disappear only because
their images have been proved to be zero in the group completion. -/
theorem stable_certificate_of_integer_cone
    {ι κ : Type u} [Fintype ι] [Fintype κ] {n : ℕ}
    (hadd : ∀ a b c : S, a ≤ b → a + c ≤ b + c)
    (v : Fin n → S) (g : ι → Fin n → ℤ) (r : κ → Fin n → ℤ)
    (unit : Fin n → ℤ) (m k : ℕ) (T : S)
    (c : ι → ℤ) (d : κ → ℤ) (hc : ∀ i, 0 ≤ c i)
    (x y s : ι → S) (hxy : ∀ i, x i ≤ y i)
    (hunit : evaluate (fun j => StableGroup.embed (v j)) unit = StableGroup.embed 1)
    (hg : ∀ i, evaluate (fun j => StableGroup.embed (v j)) (g i) =
      (StableGroup.embed (y i) - StableGroup.embed (x i)) +
      (StableGroup.embed (T * s i) - StableGroup.embed ((k : S) * s i)))
    (hr : ∀ j, evaluate (fun j => StableGroup.embed (v j)) (r j) = 0)
    (hcertificate : ∀ j, -((m : ℕ) : ℤ) * unit j =
      (∑ i, c i * g i j) + ∑ q, d q * r q j) :
    ∃ X Y s' : S, X ≤ Y ∧
      StableEquality ((m : S) + Y + T * s') (X + (k : S) * s') := by
  classical
  let cN : ι → ℕ := fun i => (c i).toNat
  have hcN (i : ι) : (cN i : ℤ) = c i := Int.toNat_of_nonneg (hc i)
  let X : S := ∑ i, cN i • x i
  let Y : S := ∑ i, cN i • y i
  let s' : S := ∑ i, cN i • s i
  refine ⟨X, Y, s', ?_, ?_⟩
  · exact sum_le_sum_of_add hadd Finset.univ _ _
      (fun i hi => nsmul_le_nsmul_of_add hadd (hxy i) (cN i))
  · apply stable_of_group_balance m k T s' X Y
    have heq := evaluate_certificate (fun j => StableGroup.embed (v j))
      g r unit (m : ℤ) c d hcertificate
    simp only [hunit, hr, smul_zero, Finset.sum_const_zero, add_zero] at heq
    rw [heq]
    simp_rw [hg]
    have hscale (i : ι) (z : StableGroup S) : c i • z = cN i • z := by
      rw [← hcN i, natCast_zsmul]
    simp_rw [hscale, smul_add, smul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    have hsum (a : ι → S) : (∑ i, cN i • StableGroup.embed (a i)) =
        StableGroup.embed (∑ i, cN i • a i) := by
      simp only [map_sum, map_nsmul]
    rw [hsum y, hsum x, hsum (fun i => T * s i), hsum (fun i => (k : S) * s i)]
    have hmul (a : S) : (∑ i, cN i • (a * s i)) = a * s' := by
      dsimp [s']
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [nsmul_eq_mul]
      ring
    rw [hmul T, hmul (k : S)]

end Stable

end Unification.OmegaNetworks.TensorSpectrum.AdditiveCone

/-! # From absence of additive states to an actual catalyst -/

open scoped BigOperators

namespace Unification.OmegaNetworks.TensorSpectrum

open Unification.OmegaNetworks.TensorSpectrum.AdditiveCone

namespace FiniteStateEncoding

variable {S : Type*} [CommSemiring S] [PartialOrder S]

noncomputable def coordinateEquiv (U : Finset S) :=
  Fintype.equivFin {s : S // s ∈ U}

noncomputable def coordinate (U : Finset S)
    (j : Fin (Fintype.card {s : S // s ∈ U})) : S :=
  ((coordinateEquiv U).symm j).val

noncomputable def basis (U : Finset S) (s : S) :
    Fin (Fintype.card {s : S // s ∈ U}) → ℤ := by
  classical
  exact if hs : s ∈ U then Pi.single (coordinateEquiv U ⟨s, hs⟩) 1 else 0

def realEvaluate {n : ℕ} (L : Fin n → ℝ) (z : Fin n → ℤ) : ℝ :=
  ∑ j, (z j : ℝ) * L j

theorem realEvaluate_sub {n : ℕ} (L : Fin n → ℝ) (a b : Fin n → ℤ) :
    realEvaluate L (fun j => a j - b j) = realEvaluate L a - realEvaluate L b := by
  simp [realEvaluate, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

theorem realEvaluate_scalar {n : ℕ} (L : Fin n → ℝ) (c : ℤ) (a : Fin n → ℤ) :
    realEvaluate L (fun j => c * a j) = (c : ℝ) * realEvaluate L a := by
  simp [realEvaluate, Int.cast_mul, mul_assoc, Finset.mul_sum]

theorem evaluate_sub {G : Type*} [AddCommGroup G] {n : ℕ}
    (v : Fin n → G) (a b : Fin n → ℤ) :
    evaluate v (fun j => a j - b j) = evaluate v a - evaluate v b := by
  simp only [evaluate, sub_eq_add_neg, add_zsmul, neg_zsmul,
    Finset.sum_add_distrib, Finset.sum_neg_distrib]

omit [CommSemiring S] [PartialOrder S] in
theorem evaluate_basis_index {G : Type*} [AddCommGroup G]
    (U : Finset S) (v : Fin (Fintype.card {s : S // s ∈ U}) → G)
    (s : S) (hs : s ∈ U) :
    evaluate v (basis U s) = v (coordinateEquiv U ⟨s, hs⟩) := by
  classical
  rw [basis, dite_eq_left hs]
  unfold evaluate
  rw [Fintype.sum_eq_single (coordinateEquiv U ⟨s, hs⟩),
    Pi.single_eq_same, one_zsmul]
  intro j hj
  rw [Pi.single_eq_of_ne hj, zero_zsmul]

omit [PartialOrder S] in
theorem evaluate_basis (U : Finset S) (s : S) (hs : s ∈ U) :
    evaluate (fun j => StableGroup.embed (coordinate U j)) (basis U s) =
      StableGroup.embed s := by
  rw [evaluate_basis_index U _ s hs]
  simp [coordinate]

omit [PartialOrder S] in
theorem embed_nat_mul (n : ℕ) (s : S) :
    (n : ℤ) • StableGroup.embed s = StableGroup.embed ((n : S) * s) := by
  rw [natCast_zsmul]
  simpa only [nsmul_eq_mul] using ((StableGroup.embed (S := S)).map_nsmul n s).symm

abbrev InequalityIndex (U : Finset S) (F : Finset (StateConstraint S)) :=
  {s : S // s ∈ U} ⊕ ({s : S // s ∈ U} ⊕ {c : StateConstraint S // c ∈ F})

noncomputable def inequality (T : S) (k : ℕ) (R : S → ℕ)
    (U : Finset S) (F : Finset (StateConstraint S)) :
    InequalityIndex U F → Fin (Fintype.card {s : S // s ∈ U}) → ℤ
  | .inl s => basis U s.val
  | .inr (.inl s) => fun j => (R s.val : ℤ) * basis U 1 j - basis U s.val j
  | .inr (.inr c) => match c.val with
    | .order x y _ => fun j => basis U y j - basis U x j
    | .detect s => fun j => basis U (T * s) j - (k : ℤ) * basis U s j
    | _ => 0

noncomputable def relation (U : Finset S) (F : Finset (StateConstraint S)) :
    {c : StateConstraint S // c ∈ F} → Fin (Fintype.card {s : S // s ∈ U}) → ℤ
  | ⟨.zero, _⟩ => basis U 0
  | ⟨.add x y, _⟩ => fun j => basis U (x + y) j - basis U x j - basis U y j
  | _ => 0

def leftElement (U : Finset S) (F : Finset (StateConstraint S)) :
    InequalityIndex U F → S
  | .inl _ => 0
  | .inr (.inl s) => s.val
  | .inr (.inr c) => match c.val with
    | .order x _ _ => x
    | _ => 0

def rightElement (R : S → ℕ) (U : Finset S) (F : Finset (StateConstraint S)) :
    InequalityIndex U F → S
  | .inl s => s.val
  | .inr (.inl s) => (R s.val : S)
  | .inr (.inr c) => match c.val with
    | .order _ y _ => y
    | _ => 0

def detectionElement (U : Finset S) (F : Finset (StateConstraint S)) :
    InequalityIndex U F → S
  | .inr (.inr ⟨.detect s, _⟩) => s
  | _ => 0

theorem left_le_right (R : S → ℕ) (U : Finset S) (F : Finset (StateConstraint S))
    (hzero : ∀ s : S, 0 ≤ s) (hR : ∀ s : S, s ≤ (R s : S)) :
    ∀ i, leftElement U F i ≤ rightElement R U F i := by
  rintro (s | (s | ⟨c, hc⟩))
  · exact hzero s.val
  · exact hR s.val
  · cases c <;> simp only [leftElement, rightElement, le_refl]
    assumption

theorem inequality_evaluate (T : S) (k : ℕ) (R : S → ℕ)
    (U : Finset S) (F : Finset (StateConstraint S)) (h1 : 1 ∈ U)
    (hcoords : ∀ c ∈ F, c.coordinates T ⊆ U) :
    ∀ i, evaluate (fun j => StableGroup.embed (coordinate U j))
        (inequality T k R U F i) =
      (StableGroup.embed (rightElement R U F i) -
        StableGroup.embed (leftElement U F i)) +
      (StableGroup.embed (T * detectionElement U F i) -
        StableGroup.embed ((k : S) * detectionElement U F i)) := by
  rintro (s | (s | ⟨c, hc⟩))
  · simpa only [inequality, rightElement, leftElement, detectionElement,
      mul_zero, map_zero, sub_zero, sub_self, add_zero] using evaluate_basis U s.val s.property
  · simp only [inequality, rightElement, leftElement, detectionElement,
      evaluate_sub, evaluate_scalar, evaluate_basis U 1 h1,
      evaluate_basis U s.val s.property, embed_nat_mul, mul_one,
      mul_zero, map_zero, sub_self, add_zero]
  · cases c with
    | zero => simp [inequality, rightElement, leftElement, detectionElement, evaluate]
    | one => simp [inequality, rightElement, leftElement, detectionElement, evaluate]
    | add x y => simp [inequality, rightElement, leftElement, detectionElement, evaluate]
    | order x y hxy =>
      have hx : x ∈ U := hcoords (.order x y hxy) hc (by simp [StateConstraint.coordinates])
      have hy : y ∈ U := hcoords (.order x y hxy) hc (by simp [StateConstraint.coordinates])
      simp only [inequality, rightElement, leftElement, detectionElement,
        evaluate_sub, evaluate_basis U x hx, evaluate_basis U y hy,
        mul_zero, map_zero, sub_self, add_zero]
    | detect s =>
      have hs : s ∈ U := hcoords (.detect s) hc (by simp [StateConstraint.coordinates])
      have hTs : T * s ∈ U := hcoords (.detect s) hc (by simp [StateConstraint.coordinates])
      simp only [inequality, rightElement, leftElement, detectionElement,
        evaluate_sub, evaluate_scalar, evaluate_basis U s hs,
        evaluate_basis U (T * s) hTs, embed_nat_mul, map_zero, sub_self, zero_add]

theorem relation_evaluate (T : S) (U : Finset S) (F : Finset (StateConstraint S))
    (h0 : 0 ∈ U) (hcoords : ∀ c ∈ F, c.coordinates T ⊆ U) :
    ∀ c, evaluate (fun j => StableGroup.embed (coordinate U j)) (relation U F c) = 0 := by
  rintro ⟨c, hc⟩
  cases c with
  | zero => simpa only [relation, map_zero] using evaluate_basis U 0 h0
  | one => simp [relation, evaluate]
  | add x y =>
    have hx : x ∈ U := hcoords (.add x y) hc (by simp [StateConstraint.coordinates])
    have hy : y ∈ U := hcoords (.add x y) hc (by simp [StateConstraint.coordinates])
    have hxy : x + y ∈ U := hcoords (.add x y) hc (by simp [StateConstraint.coordinates])
    simp only [relation, evaluate_sub, evaluate_basis U x hx,
      evaluate_basis U y hy, evaluate_basis U (x + y) hxy]
    rw [(StableGroup.embed (S := S)).map_add x y]
    abel
  | order x y hxy => simp [relation, evaluate]
  | detect s => simp [relation, evaluate]

theorem no_normalized_functional (T : S) (k : ℕ) (R : S → ℕ)
    (U : Finset S) (F : Finset (StateConstraint S))
    (hinconsistent : ¬ ∃ f : S → ℝ,
      (∀ s ∈ U, f s ∈ Set.Icc 0 (R s : ℝ)) ∧ ∀ c ∈ F, c.Holds T k f) :
    ¬ ∃ L : Fin (Fintype.card {s : S // s ∈ U}) → ℝ,
      realEvaluate L (basis U 1) = 1 ∧
      (∀ i, 0 ≤ realEvaluate L (inequality T k R U F i)) ∧
      (∀ c, realEvaluate L (relation U F c) = 0) := by
  rintro ⟨L, hunit, hineq, hrel⟩
  let f : S → ℝ := fun s => realEvaluate L (basis U s)
  apply hinconsistent
  refine ⟨f, ?_, ?_⟩
  · intro s hs
    have hlo := hineq (.inl ⟨s, hs⟩)
    have hhi := hineq (.inr (.inl ⟨s, hs⟩))
    change 0 ≤ f s at hlo
    change 0 ≤ realEvaluate L (fun j => (R s : ℤ) * basis U 1 j - basis U s j) at hhi
    rw [realEvaluate_sub, realEvaluate_scalar, hunit] at hhi
    simp only [Int.cast_natCast, mul_one] at hhi
    exact ⟨hlo, by change f s ≤ (R s : ℝ); change 0 ≤ (R s : ℝ) - f s at hhi; linarith⟩
  · intro c hc
    cases c with
    | zero => exact hrel ⟨.zero, hc⟩
    | one => exact hunit
    | add x y =>
      have h := hrel ⟨.add x y, hc⟩
      change realEvaluate L (fun j => basis U (x + y) j - basis U x j - basis U y j) = 0 at h
      rw [realEvaluate_sub, realEvaluate_sub] at h
      change f (x + y) - f x - f y = 0 at h
      change f (x + y) = f x + f y
      linarith
    | order x y hxy =>
      have h := hineq (.inr (.inr ⟨.order x y hxy, hc⟩))
      change 0 ≤ realEvaluate L (fun j => basis U y j - basis U x j) at h
      rw [realEvaluate_sub] at h
      change 0 ≤ f y - f x at h
      change f x ≤ f y
      linarith
    | detect s =>
      have h := hineq (.inr (.inr ⟨.detect s, hc⟩))
      change 0 ≤ realEvaluate L (fun j => basis U (T * s) j - (k : ℤ) * basis U s j) at h
      rw [realEvaluate_sub, realEvaluate_scalar] at h
      simp only [Int.cast_natCast] at h
      change 0 ≤ f (T * s) - (k : ℝ) * f s at h
      change (k : ℝ) * f s ≤ f (T * s)
      linarith

end FiniteStateEncoding

variable {S : Type*} [CommSemiring S] [PartialOrder S]

/-- Failure of the normalized additive monotone state space produces a genuine
strict positive integer gain with one catalyst. All finite encoding and cone
steps are proved from the given semiring and order hypotheses. -/
theorem catalyst_of_no_state (T : S) (k : ℕ) (R : S → ℕ)
    (hadd : ∀ a b c : S, a ≤ b → a + c ≤ b + c)
    (hzero : ∀ s : S, 0 ≤ s) (hR : ∀ s : S, s ≤ (R s : S))
    (hnone : stateSet T k = ∅) :
    ∃ m : ℕ, 0 < m ∧ ∃ D s : S, D + (m : S) + T * s ≤ D + (k : S) * s := by
  classical
  obtain ⟨F, U, h0, h1, hcoords, hbad⟩ := finite_coordinate_obstruction T k R hnone
  let g := FiniteStateEncoding.inequality T k R U F
  let r := FiniteStateEncoding.relation U F
  let unit := FiniteStateEncoding.basis U (1 : S)
  obtain ⟨m, hm, c, d, hc, hcertificate⟩ :=
    integer_cone_certificate_of_no_state g r unit
      (FiniteStateEncoding.no_normalized_functional T k R U F hbad)
  have hmNat : 0 < m.toNat := by omega
  have hmCast : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (le_of_lt hm)
  obtain ⟨X, Y, s, hXY, hstable⟩ := stable_certificate_of_integer_cone hadd
    (FiniteStateEncoding.coordinate U) g r unit m.toNat k T c d hc
    (FiniteStateEncoding.leftElement U F) (FiniteStateEncoding.rightElement R U F)
    (FiniteStateEncoding.detectionElement U F)
    (FiniteStateEncoding.left_le_right R U F hzero hR)
    (FiniteStateEncoding.evaluate_basis U 1 h1)
    (FiniteStateEncoding.inequality_evaluate T k R U F h1 hcoords)
    (FiniteStateEncoding.relation_evaluate T U F h0 hcoords)
    (by simpa only [hmCast] using hcertificate)
  obtain ⟨D, hD⟩ := stable_certificate_to_catalyst hadd hXY hstable
  exact ⟨m.toNat, hmNat, D, s, hD⟩

end Unification.OmegaNetworks.TensorSpectrum
