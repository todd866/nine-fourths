-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceSeparation
import Unification.OmegaNetworks.PriceContinuity

/-!
# Positive displacement of a valuation disk

Under squared-distance comparison, the price of a wire depends only
on the two shifts it joins. This gives a translation-invariant
pseudometric. The diameter is at most one and sufficiently small
shifts have arbitrarily small displacement. Failure of finite tests
forces a positive displacement.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Valued.Problem
open Spectral Prices Motion K0 Filter

variable {F E S I U V : Type} [Field F] [Field E] [Algebra F (K0 E)]
    [Fintype S] [Nonempty S] [DecidableEq S] [Fintype I] [Countable F] [Uncountable E]
    (H : Problem F E S I) [Fintype U] [DecidableEq U]

def spectral (p : U → G E) := H.price (idx ∘ p)

omit [Fintype I] [Countable F] [Uncountable E] in
theorem spectral_mono (p : U → G E) : Monotone (H.spectral p) :=
  (H.model _).point_mono H.inc

variable (cmp : Routing.SpectralComparison F)
include cmp

theorem spectral_pull [Fintype V] [DecidableEq V] (p : U → G E) (x : V → U)
    (B : Tensor F (S ⊕ V)) : H.spectral (p ∘ x) B = H.spectral p (Tensor.place (Sum.map id x) B) :=
  H.price_pull cmp (idx ∘ p) (fun i => (idx_pos (p i)).le) x B

theorem spectral_shift (p : U → G E) (g : G E) :
    H.spectral (fun i => g * p i) = H.spectral p := by
  unfold spectral
  rw [show idx ∘ (fun i => g * p i) = translate (idx ∘ p) (idx g) by
    funext i; exact (idx_mul _ _).trans (add_comm _ _)]
  exact H.price_shift cmp _ (fun i => (idx_pos (p i)).le) (idx_pos g).le

def gap (x y : G E) : ℝ :=
  Tensor.dist (H.spectral (fun i : Bool => if i then x else y)) (.inr true) (.inr false)

theorem gap_eq (p : U → G E) (i j : U) :
    H.gap (p i) (p j) = Tensor.dist (H.spectral p) (.inr i) (.inr j) := by
  let x (t : Bool) := if t then i else j
  unfold gap Tensor.dist
  rw [show (fun t : Bool => if t then p i else p j) = p ∘ x by funext t; cases t <;> rfl,
    spectral_pull H cmp, Tensor.place_wire]
  rfl

abbrev metric (cmp : Routing.SpectralComparison F) : PseudoMetricSpace (G E) where
  dist := H.gap
  dist_self x := (H.gap_eq cmp (fun _ : Unit => x) () ()).trans (Tensor.dist_self _ _)
  dist_comm x y := by
    let p := ![x, y]
    change H.gap (p 0) (p 1) = H.gap (p 1) (p 0)
    rw [gap_eq H cmp, gap_eq H cmp, Tensor.dist_comm]
  dist_triangle x y z := by
    let p := ![x, y, z]
    change H.gap (p 0) (p 2) ≤ H.gap (p 0) (p 1) + H.gap (p 1) (p 2)
    rw [gap_eq H cmp, gap_eq H cmp, gap_eq H cmp]
    exact Tensor.dist_triangle _ (H.spectral_mono p) _ _ _

omit cmp [Fintype I] [Countable F] [Uncountable E] in
theorem gap_bound (x y : G E) : H.gap x y ≤ 1 := Tensor.dist_le_one _ (H.spectral_mono _) _ _

theorem gap_shift (x y g : G E) : H.gap (g * x) (g * y) = H.gap x y := by
  let p := fun i : Bool => if i then x else y
  change H.gap (g * p true) (g * p false) = H.gap (p true) (p false)
  rw [H.gap_eq cmp (fun i => g * p i), H.gap_eq cmp p, H.spectral_shift cmp]

theorem positive_gap (h : H.Separated) : ∃ g : G E, 0 < H.gap g 1 := by
  obtain ⟨U, _, _, _, x, hx⟩ := h
  obtain ⟨y, hy, peak, joint⟩ := H.model_peak (idx ∘ x) (fun i => (idx_pos (x i)).le)
  obtain ⟨i, j, pos⟩ := hx y hy peak _ joint
  refine ⟨(x j)⁻¹ * x i, ?_⟩
  have eq := H.gap_shift cmp (x i) (x j) (x j)⁻¹
  rw [inv_mul_cancel, H.gap_eq cmp x] at eq
  exact pos.trans_eq eq.symm

theorem gap_small (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℚ, 0 < N ∧ ∀ g : G E, ↑N ≤ val E (idx g) → H.gap g 1 ≤ ε := by
  obtain ⟨N, hN, h⟩ := H.continuity cmp ε hε
  refine ⟨N, hN, fun g hg => ?_⟩
  let z := idx ∘ (fun i : Bool => if i then g else 1)
  have hz (i : Bool) : z i ∈ RingOf E := (idx_pos _).le
  obtain ⟨x, hx, hp, hj⟩ := H.model_peak z hz
  exact h (translate z x) (H.model z) (fun i => (RingOf E).add_mem (hz i) hx)
    (by simpa [translate, z] using hg) hp.1 hj

end Unification.OmegaNetworks.Compression.Valued.Problem
end

namespace Unification.OmegaNetworks.Compression.Prices

open Motion K0 Unification.OmegaNetworks.Compression.Valued

/-- Spectral comparison and a square lower bound for nonconstant
disk pseudometrics suffice for the finite-test contact bound. -/
theorem contactBound_of_positive_gap
    (comparison : ∀ (F : Type) [Field F] [IsAlgClosed F] [Infinite F] [Countable F],
      Routing.SpectralComparison F)
    (bound : ∀ (F E S I : Type) [Field F] [IsAlgClosed F] [Infinite F] [Countable F]
      [Field E] [Uncountable E] [Algebra F (K0 E)]
      [Fintype S] [Nonempty S] [DecidableEq S] [Fintype I]
      (H : Problem F E S I), (∃ g, 0 < H.gap g 1) → 9 / 4 ≤ Circuit.omega F) :
    ContactBound := by
  intro F _ _ _ _ fail
  obtain ⟨E, _, _, _, S, I, _, _, _, _, H, sep⟩ := separated_of_not_finiteTests fail
  exact bound F E S I H (H.positive_gap (comparison F) sep)

end Unification.OmegaNetworks.Compression.Prices
