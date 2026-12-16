-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceCatalyst
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.RingTheory.Congruence.Defs

namespace Unification.OmegaNetworks.States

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

end Unification.OmegaNetworks.States

namespace Unification.OmegaNetworks.States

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

/-- Turn a nonempty additive detecting state space into a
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

end Unification.OmegaNetworks.States

section
/-! # Pointwise compactness of the spectrum -/

open scoped NNReal
open Set

namespace Unification.OmegaNetworks.Compression.Spectrum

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

end Unification.OmegaNetworks.Compression.Spectrum
end

section
/-! # Absorbing an additive catalyst without order cancellation -/

namespace Unification.OmegaNetworks.Compression.Spectrum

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
    _ ≤ y ^ r * t := States.catalytic_power_iteration hmul hcat r
    _ ≤ y ^ r * (C : S) := hmul _ _ _ hC
    _ = (C : S) * y ^ r := mul_comm _ _

end Unification.OmegaNetworks.Compression.Spectrum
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

namespace Unification.OmegaNetworks.Compression.Spectrum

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
  have hempty : States.stateSet (0 : q.Quotient) 0 = ∅ := by
    apply Set.not_nonempty_iff_eq_empty.mp
    intro hne
    obtain ⟨f, hf, _⟩ := States.exists_nnreal_character_of_nonempty_stateSet
      0 0 R zero' unit' hR mul' hne
    exact (h (f.comp q.mk') (hf.comp mono)).not_ge (hf rev)
  obtain ⟨m, hm, D, _, hg⟩ := States.catalyst_of_no_state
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

end Unification.OmegaNetworks.Compression.Spectrum
end

/-!
# Simultaneous extension of spectral points

Strict comparison transfers inequalities from the spectrum of the target.
A point outside its image can be separated by one such inequality: round
its finitely many coordinates, then clear denominators in the squared
distance and move negative terms to the other side.
-/

namespace Unification.OmegaNetworks.Compression.Spectrum

open scoped NNReal

theorem le_of_powers_le {x y : ℝ≥0} {C : ℕ}
    (h : ∀ r : ℕ, x ^ r ≤ (C : ℝ≥0) * y ^ r) : x ≤ y := by
  by_cases hy : y = 0
  · simpa [hy] using h 1
  by_contra! hxy
  have hy' : 0 < y := pos_iff_ne_zero.mpr hy
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (C : ℝ≥0) ((one_lt_div hy').mpr hxy)
  rw [div_pow, lt_div_iff₀ (pow_pos hy' _)] at hr
  exact hr.not_ge (h r)

variable {S T : Type*} [CommSemiring S] [CommSemiring T] [PartialOrder T]

/-- A single ordered pair of semiring elements distinguishes a finite
strictly positive squared-distance gap. -/
private theorem separate_by_elements (f : S →+* ℝ≥0) (U : Finset S) {ε : ℝ} (he : 0 < ε) :
    ∃ x y : S, f y < f x ∧ ∀ g : S →+* ℝ≥0,
      ε ≤ ∑ a ∈ U, ((g a : ℝ) - f a) ^ 2 → g x < g y := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 ((4 * (U.card : ℝ) + 2) / ε))
  have hn1 := (le_max_left _ _).trans_lt hn
  have hn2 := (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt hn)
  have hn3 : 4 * (U.card : ℝ) + 2 < (n : ℝ) ^ 2 * ε :=
    hn2.trans_le (mul_le_mul_of_nonneg_right (by nlinarith) he.le)
  let p (a : S) := ⌊(n : ℝ) * (f a : ℝ)⌋₊
  let E (g : S →+* ℝ≥0) := ∑ a ∈ U, ((n : ℝ) * (g a : ℝ) - p a) ^ 2
  have small : E f ≤ U.card := by
    calc
      E f ≤ ∑ _ ∈ U, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro a _
        have hl : (p a : ℝ) ≤ (n : ℝ) * f a := Nat.floor_le (by positivity)
        have hr : (n : ℝ) * f a < (p a : ℝ) + 1 := Nat.lt_floor_add_one _
        nlinarith
      _ = U.card := by simp
  let x := (U.card : S) + 1 + ∑ a ∈ U, 2 * (p a : S) * (n : S) * a
  let y := ∑ a ∈ U, (((n : S) * a) ^ 2 + (p a : S) ^ 2)
  have price (g : S →+* ℝ≥0) : (g y : ℝ) - g x = E g - (U.card + 1) := by
    simp only [x, y, E, map_add, map_sum, map_one, map_mul, map_natCast, map_pow, map_ofNat,
      NNReal.coe_add, NNReal.coe_sum, NNReal.coe_one, NNReal.coe_mul, NNReal.coe_natCast,
      NNReal.coe_pow, NNReal.coe_ofNat]
    rw [sub_add_eq_sub_sub_swap, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by ring
  refine ⟨x, y, NNReal.coe_lt_coe.mp (by linarith [price f]), ?_⟩
  intro g hg
  have large : (n : ℝ) ^ 2 * ε ≤ 2 * E g + 2 * E f := by
    refine (mul_le_mul_of_nonneg_left hg (sq_nonneg _)).trans ?_
    simp only [E, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro a _
    nlinarith only [sq_nonneg ((n : ℝ) * ((g a : ℝ) + f a) - 2 * (p a : ℝ))]
  exact NNReal.coe_lt_coe.mp (by linarith [price g])

/-- It suffices that the given character respects comparisons made in the
target semiring. The extension agrees at every element simultaneously. -/
theorem extension
    (hadd : ∀ a b c : T, a ≤ b → a + c ≤ b + c)
    (hmul : ∀ a b c : T, a ≤ b → c * a ≤ c * b)
    (hzero : ∀ a : T, 0 ≤ a) (hunit : ∀ a : T, a ≠ 0 → 1 ≤ a)
    (hbound : ∀ a : T, ∃ n : ℕ, a ≤ (n : T))
    (i : S →+* T) (f : S →+* ℝ≥0) (h : ∀ a b, i a ≤ i b → f a ≤ f b) :
    ∃ g : T →+* ℝ≥0, Monotone g ∧ ∀ a, g (i a) = f a := by
  by_contra hn
  obtain ⟨U, ε, he, hgap⟩ := separated hbound i f hn
  obtain ⟨x, y, hf, hg⟩ := separate_by_elements f U he
  have hy : i (y + 1) ≠ 0 := by
    intro e
    have := h (y + 1) 0 (by simp [e])
    simp at this
  have hl (g : T →+* ℝ≥0) (hm : Monotone g) : g (i (x + 1)) < g (i (y + 1)) := by
    have := hg (g.comp i) (hgap g hm)
    simpa only [map_add, map_one, add_lt_add_iff_right, RingHom.comp_apply] using this
  obtain ⟨C, hC⟩ := strictComparison hadd hmul hzero hunit hbound hy hl
  have hxy : f (x + 1) ≤ f (y + 1) := by
    apply le_of_powers_le (C := C)
    intro r
    simpa only [map_pow, map_mul, map_natCast] using
      h ((x + 1) ^ r) ((C : S) * (y + 1) ^ r) (by simpa only [map_pow, map_mul, map_natCast] using hC r)
  exact hf.not_ge (by simpa using hxy)

end Unification.OmegaNetworks.Compression.Spectrum
