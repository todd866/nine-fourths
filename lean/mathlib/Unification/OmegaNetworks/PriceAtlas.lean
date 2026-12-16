-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceSubmean

/-!
# A nonconstant invariant family of prices on the open disk

A positive logarithmic wire price on one pair supplies an ordinary spectral point
on every nontrivial set of marks. This also handles placements whose
logarithmic prices all vanish, by using that point at scale zero.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Spectral.Tensor

/-- Restricting the marked sites gives either the zero function or
logarithmic prices from a monotone character at some nonnegative scale. -/
theorem ordinary_or_zero {K S T : Type} [Field K] [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype T] [DecidableEq T] (f : Tensor K T →+* ℝ) (hf : Monotone f) (x : S → T) :
    values 1 f ∘ place x = 0 ∨ ∃ D, values 1 f ∘ place x ∈ ordinary K S D := by
  let d : ℝ := 1
  let g : Tensor K S →* ℝ :=
    { toFun := fun A => f (place x A)
      map_one' := by rw [place_one, f.map_one]
      map_mul' := fun A B => by rw [place_mul, f.map_mul] }
  have hm : Monotone g := hf.comp (place_mono x)
  have hz : g 0 = 0 := by change f (place x 0) = _; rw [place_zero, f.map_zero]
  have ha (a b) : g (a + b) ≤ g a + g b :=
    (hf (place_add_le x a b)).trans_eq (f.map_add _ _)
  have hu (n : ℕ) : g (n : Tensor K S) ≤ (n : ℝ) := by
    induction n with
    | zero => simp [hz]
    | succ n ih =>
      rw [Nat.cast_succ, Nat.cast_succ]
      exact (ha _ _).trans (add_le_add ih g.map_one.le)
  obtain ⟨p, hp, _, hn⟩ := States.exists_power_of_monotone_multiplicative
    (fun n => g (n : Tensor K S))
    (fun _ _ _ _ => by rw [Nat.cast_mul, g.map_mul])
    (fun _ _ _ h => hm (natCast_le h))
    (fun n h => ⟨by simpa using hm (natCast_le h), hu n⟩)
  rcases hp.eq_or_lt with rfl | hp
  · have ez : values d f ∘ place x = 0 := by
      funext a
      change d * (Real.log (g a) / Real.log 2) = 0
      by_cases h : a = 0
      · simp [h, hz]
      obtain ⟨n, h'⟩ := exists_bound a
      have hl : 1 ≤ g a := by simpa using hm (one_le a h)
      have hh := hm (h'.trans (natCast_le (Nat.le_succ n)))
      rw [hn (n + 1) (by omega), Real.rpow_zero] at hh
      rw [le_antisymm hh hl, Real.log_one, zero_div, mul_zero]
    exact Or.inl ez
  · have hn' (n : ℕ) : g n = (n : ℝ) ^ p := by
      cases n with
      | zero => simp [hz, Real.zero_rpow hp.ne']
      | succ n => exact hn _ (by omega)
    obtain ⟨j, hj, ej⟩ := normalize_hom add_le_add_right zero_le g hm hz ha hp hn'
    refine Or.inr ⟨d * p, d * p, ⟨mul_nonneg zero_le_one hp.le, le_rfl⟩, j, hj, ?_⟩
    funext a
    change d * (Real.log (g a) / Real.log 2) = d * p * (Real.log (j a) / Real.log 2)
    by_cases h : a = 0
    · simp [h, hz]
    have hg : 0 < g a := zero_lt_one.trans_le (by simpa using hm (one_le a h))
    rw [ej, Real.log_rpow hg, mul_assoc, ← mul_div_assoc p, ← mul_assoc p,
      mul_inv_cancel₀ hp.ne', one_mul]
    simp only [d, one_mul]

end Unification.OmegaNetworks.Compression.Spectral.Tensor
end

/-!
# Compatible ordinary prices

A single choice of prices on all finite placements permits comparing
tests that use different subsets of sites. Repeated marks are allowed.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Prices

open Spectral

structure Atlas (K : Type) (X : Type*) [Field K] [PseudoMetricSpace X] where
  price {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] (v : S → X) : Tensor K S → ℝ
  valid {S : Type} [Fintype S] [DecidableEq S] [Nontrivial S] (v : S → X) :
    ∃ D, price v ∈ Tensor.ordinary K S D
  wire {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] (v : S → X) (i j : S) :
    price v (Tensor.wire K i j 2) = dist (v i) (v j)
  place {S T : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype T] [DecidableEq T] [Nonempty T] (v : T → X) (f : S → T) :
    price (v ∘ f) = price v ∘ Tensor.place f

namespace Atlas

variable {G K : Type} [Group G] [Field K] [PseudoMetricSpace G]

def Invariant (A : Atlas K G) : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (x : S → G) (g : G),
    A.price (fun i => g * x i) = A.price x

variable {K S U : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype U] [DecidableEq U] [Nonempty U] {X J : Type*} [PseudoMetricSpace X] [Fintype J]

def Submean (A : Atlas K X) (w : J → ℝ) (x : S → X) (y : J → S → X) : Prop :=
  ∀ B, A.price x B ≤ ∑ j, w j * A.price (y j) B

end Atlas
end Unification.OmegaNetworks.Compression.Prices
end

noncomputable section
namespace Unification.OmegaNetworks.Compression.Prices.Motion.K0
open Filter
variable {F E : Type} [Field F] [Field E] {X : Type*} [PseudoMetricSpace X]

def MovingAt (E : Type) [Field E] [MulAction (G E) X] (A : Atlas F X) (x : X) : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S]
    (a b : S → K0 E) (v : K0 E), 0 ≤ val E v →
    ∀ {n : ℕ} (c : Fin n → K0 E) (r : Option (Fin n) → ℚ),
      (∀ j, 0 ≤ val E (c j)) → (∀ i j, i ≠ j → val E (c i - c j) = 0) →
      (∀ j, 0 < r j) → (∀ i, 0 < val E (a i)) → (∀ i, 0 < val E (b i)) →
      (∀ i, 0 < val E (t (-r none) * b i)) →
      ∀ᶠ u : E in cocountable, A.Submean (weight r)
        (fun i => shift (a i + b i * v) • x)
        (fun j i => shift (a i + b i * armEnd c r (C u) j) • x)

end Unification.OmegaNetworks.Compression.Prices.Motion.K0

noncomputable section
namespace Unification.OmegaNetworks.Compression.Valued.Problem
open Spectral Prices Motion K0 Filter

variable {F E S I U V : Type} [Field F] [Field E] [Algebra F (K0 E)]
    [Fintype S] [Nonempty S] [DecidableEq S] [Fintype I] [Countable F] [Uncountable E]
    (H : Problem F E S I) [Fintype U] [DecidableEq U]

variable (cmp : Routing.SpectralComparison F)

include cmp in
/-- A nonzero displacement supplies an ordinary price for each finite
placement of at least two marks, including coincident placements. -/
theorem ordinary [Nontrivial U] (pos : ∃ g, 0 < H.gap g 1) (p : U → G E) :
    ∃ D, H.values p ∈ Tensor.ordinary F U D := by
  classical
  have dichotomy (v : U → G E) :
      H.values v = 0 ∨ ∃ D, H.values v ∈ Tensor.ordinary F U D :=
    Tensor.ordinary_or_zero _ (H.spectral_mono v) Sum.inr
  rcases dichotomy p with hp | h
  · obtain ⟨g, hg⟩ := pos
    obtain ⟨i, j, hij⟩ := exists_pair_ne U
    let v (u : U) := if u = i then g else 1
    rcases dichotomy v with hv | ⟨D, d, _, f, hf, _⟩
    · have h := H.value_wire cmp v i j
      simp [hv, v, hij.symm] at h
      exact (hg.ne h).elim
    · refine ⟨0, 0, ⟨le_rfl, le_rfl⟩, f, hf, ?_⟩
      ext A
      simp [hp, Tensor.values]
  · exact h

/-- Compatible prices on every finite set of shifts. -/
def atlas (cmp : Routing.SpectralComparison F) (pos : ∃ g, 0 < H.gap g 1) :
    @Atlas F (G E) _ (H.metric cmp) := by
  let _ := H.metric cmp
  refine ⟨fun p => H.values p, fun p => H.ordinary cmp pos p,
    fun p => H.value_wire cmp p, ?_⟩
  intro B C _ _ _ _ _ _ p x
  funext A
  simp only [values, Function.comp_apply, Tensor.values, spectral_pull H cmp, ← Tensor.place_comp]
  rfl

end Unification.OmegaNetworks.Compression.Valued.Problem
end

namespace Unification.OmegaNetworks.Compression.Prices
open Motion K0

/-- A lower bound for bounded nonconstant motions of the open disk,
together with spectral comparison, implies the contact bound. -/
theorem contactBound_of_motion
    (comparison : ∀ (F : Type) [Field F] [IsAlgClosed F] [Infinite F] [Countable F],
      Routing.SpectralComparison F)
    (bound : ∀ (F E : Type) [Field F] [IsAlgClosed F] [Infinite F] [Countable F]
      [Field E] [Uncountable E] [PseudoMetricSpace (G E)] (A : Atlas F (G E)),
      A.Invariant → MovingAt E A 1 → (∀ x y : G E, dist x y ≤ 1) →
      (∀ ε : ℝ, 0 < ε → ∃ N : ℚ, 0 < N ∧ ∀ g : G E, ↑N ≤ val E (idx g) → dist g 1 ≤ ε) →
      (∃ g : G E, 0 < dist g 1) → 9 / 4 ≤ Circuit.omega F) :
    ContactBound := by
  apply contactBound_of_positive_gap comparison
  intro F E S I _ _ _ _ _ _ _ _ _ _ _ H pos
  have cmp := comparison F
  let _ := H.metric cmp
  refine bound F E (H.atlas cmp pos) (fun _ _ _ _ p g => H.value_shift cmp p g)
    ?_ H.gap_bound (H.gap_small cmp) pos
  intro U _ _ _ a b v hv n c r hc hd hr ha hb ho
  simpa only [Atlas.Submean, smul_eq_mul, mul_one, Valued.Problem.atlas, Valued.Problem.aff] using
    H.value_star cmp a b v hv c r hc hd hr ha hb ho

end Unification.OmegaNetworks.Compression.Prices
