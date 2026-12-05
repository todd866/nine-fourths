/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SpineBridge.MinkowskiInstance

/-!
# Light-cone compatibility and causal embeddings into Minkowski space

Any `RecordSystem` mapped order-preservingly into Physlib's `SpaceTime d` inherits
Minkowski light-cone causality, causal diamond containment, and proper-time
superadditivity along causal chains.

## i. Overview

Given a pre-geometric `RecordSystem E` and a map `φ : E → SpaceTime d` sending each
direct influence step into Physlib's future light cone (`causallyFollows`), we prove
that the entire emergent causal partial order `R.causal` respects Physlib's light cone
(`influence_respects_light_cone`), obeys the speed-of-light bound
`‖(φ b - φ a).spatialPart‖ ≤ (φ b - φ a).timeComponent`, maps causal intervals into
Physlib's `causalDiamond`, and satisfies proper-time superadditivity via Physlib's
reverse triangle inequality (`SpaceTime.properTime`).

When `φ` is a faithful causal embedding (`CausalEmbedding`, reflecting as well as
preserving causal order), `φ` is automatically injective, preserves strict causality,
maps spacelike-separated Minkowski events to causally incomparable records, and
identifies record intervals with restricted Minkowski causal diamonds.

### Open converse question (not proved here)

This module proves the **forward / compatibility** direction: if a `RecordSystem` admits
an order-preserving (or faithful) embedding into Physlib's Minkowski space, then the
emergent influence order obeys Minkowski light-cone geometry.

The **converse** — reconstructing Minkowski spacetime (and its dimension `3 + 1`) from an
abstract `RecordSystem` alone — is **not proved here** and remains an open target:

1. **Existence (manifoldlikeness):** Not every `RecordSystem` (locally finite poset)
   admits a faithful embedding into `SpaceTime d` for any `d`. Generic finite posets are
   Kleitman–Rothschild 3-layer orders with no Lorentzian embedding; selecting those that
   embed faithfully into `(1 + d)`-dimensional Minkowski space (and showing why `d = 3`)
   requires additional axioms beyond acyclicity and local finiteness (e.g., Poisson
   sprinkling / continuum-limit axioms or Myrheim–Meyer dimension estimators).
2. **Uniqueness (Zeeman–Malament theorem and the Hauptvermutung):** In the continuum,
   a bijection of Minkowski space (`d ≥ 2`) preserving causal order is a Poincaré
   transformation up to dilation (Zeeman 1964; Malament 1977 for general distinguishing
   spacetimes). In the discrete causal-set setting, showing that any two faithful
   embeddings of a `RecordSystem` at the same density agree up to an approximate isometry
   at scales above the grain (the Bombelli–Lee–Meyer–Sorkin *Hauptvermutung*) is still
   open in general and requires continuum-limit / Lorentzian geometry machinery not yet
   in Physlib.

## ii. Key results

- `influence_respects_light_cone` : every causal chain under an influence-preserving map
  lands inside Physlib's future light cone (`causallyFollows`).
- `influence_respects_light_cone_speed_bound` : spatial displacement never exceeds time
  displacement along any causal chain.
- `strict_influence_respects_light_cone` : injective influence-preserving maps advance
  time strictly along strict causal chains.
- `causalInterval_image_subset_causalDiamond` : record causal intervals map into Physlib
  causal diamonds.
- `properTime_superadditive_along_causal` : Physlib's `SpaceTime.properTime` is
  superadditive along record causal chains.
- `CausalEmbedding` : faithful order-embeddings of a `RecordSystem` into `SpaceTime d`,
  with `CausalEmbedding.injective`, `CausalEmbedding.spacelike_incomparable`, and
  `minkowski_canonical_embedding`.

## iii. Table of contents

- A. Order-preserving maps into Minkowski space
- B. Faithful causal embeddings and light-cone inheritance

## iv. References

- E. C. Zeeman, *Causality implies the Lorentz group*, J. Math. Phys. 5 (1964), 490–493.
- D. B. Malament, *The class of continuous timelike curves determines the topology of
  spacetime*, J. Math. Phys. 18 (1977), 1399–1404.
- L. Bombelli, J. Lee, D. Meyer, and R. D. Sorkin, *Space-time as a causal set*,
  Phys. Rev. Lett. 59 (1987), 521–524.
-/

@[expose] public section

namespace SpineBridge

open Lorentz Vector

/-!

## A. Order-preserving maps into Minkowski space

-/

/-- If direct influences of a `RecordSystem` respect Physlib's future light cone under
`φ : E → SpaceTime d`, then the entire emergent causal order `R.causal` respects
Physlib's future light cone. -/
lemma influence_respects_light_cone {E : Type*} {d : ℕ} (R : RecordSystem E)
    (φ : E → SpaceTime d)
    (h_pres : ∀ a b : E, R.influences a b → causallyFollows (φ a) (φ b))
    {a b : E} (hab : R.causal a b) :
    causallyFollows (φ a) (φ b) := by
  induction hab with
  | refl => exact causallyFollows_refl (φ a)
  | tail _ hbc ih => exact causallyFollows_trans ih (h_pres _ _ hbc)

/-- Under an influence-preserving map into Minkowski space, causal precedence enforces
nonnegative Minkowski interval, nonnegative time elapsed, and the speed-of-light bound
`‖(φ b - φ a).spatialPart‖ ≤ (φ b - φ a).timeComponent`. -/
lemma influence_respects_light_cone_speed_bound {E : Type*} {d : ℕ} (R : RecordSystem E)
    (φ : E → SpaceTime d)
    (h_pres : ∀ a b : E, R.influences a b → causallyFollows (φ a) (φ b))
    {a b : E} (hab : R.causal a b) :
    0 ≤ ⟪φ b - φ a, φ b - φ a⟫ₘ ∧
      0 ≤ (φ b - φ a).timeComponent ∧
      ‖(φ b - φ a).spatialPart‖ ≤ (φ b - φ a).timeComponent := by
  have hcf := influence_respects_light_cone R φ h_pres hab
  have h0 := causallyFollows_zero_sub hcf
  obtain ⟨hnorm, htime⟩ := causallyFollows_zero_iff.mp h0
  exact ⟨hnorm, htime, norm_spatialPart_le_timeComponent_of_causallyFollows h0⟩

/-- Under an injective influence-preserving map into `SpaceTime d`, strict causal
precedence maps into strict Minkowski causality and strictly positive time elapsed. -/
lemma strict_influence_respects_light_cone {E : Type*} {d : ℕ} (R : RecordSystem E)
    (φ : E → SpaceTime d)
    (h_inj : Function.Injective φ)
    (h_pres : ∀ a b : E, R.influences a b → causallyFollows (φ a) (φ b))
    {a b : E} (hab : R.strictCausal a b) :
    strictCausallyFollows (φ a) (φ b) ∧ 0 < (φ b - φ a).timeComponent := by
  obtain ⟨hle, hne⟩ := (R.strictCausal_iff_causal_and_ne a b).mp hab
  have hstrict : strictCausallyFollows (φ a) (φ b) :=
    ⟨influence_respects_light_cone R φ h_pres hle, fun heq => hne (h_inj heq)⟩
  exact ⟨hstrict, timeComponent_pos_of_strictCausallyFollows hstrict⟩

/-- Every causal interval of `R` maps into Physlib's `causalDiamond` under an
influence-preserving map into `SpaceTime d`. -/
lemma causalInterval_image_subset_causalDiamond {E : Type*} {d : ℕ} (R : RecordSystem E)
    (φ : E → SpaceTime d)
    (h_pres : ∀ a b : E, R.influences a b → causallyFollows (φ a) (φ b))
    (a b : E) :
    φ '' (R.causalInterval a b) ⊆ causalDiamond (φ a) (φ b) := by
  rintro _ ⟨c, ⟨hac, hcb⟩, rfl⟩
  exact ⟨influence_respects_light_cone R φ h_pres hac,
    influence_respects_light_cone R φ h_pres hcb⟩

/-- Physlib's `SpaceTime.properTime` is superadditive (reverse triangle inequality /
twin paradox bound) along causal chains of an embedded `RecordSystem`. -/
lemma properTime_superadditive_along_causal {E : Type*} {d : ℕ} (R : RecordSystem E)
    (φ : E → SpaceTime d)
    (h_pres : ∀ a b : E, R.influences a b → causallyFollows (φ a) (φ b))
    {a b c : E} (hab : R.causal a b) (hbc : R.causal b c) :
    SpaceTime.properTime (φ a) (φ b) + SpaceTime.properTime (φ b) (φ c) ≤
      SpaceTime.properTime (φ a) (φ c) := by
  have h1 := causallyFollows_zero_sub (influence_respects_light_cone R φ h_pres hab)
  have h2 := causallyFollows_zero_sub (influence_respects_light_cone R φ h_pres hbc)
  have htri := sqrt_add_sqrt_le_sqrt_add_of_causallyFollows h1 h2
  have hsum : (φ b - φ a) + (φ c - φ b) = φ c - φ a := by abel
  rw [hsum] at htri
  simpa [SpaceTime.properTime] using htri

/-!

## B. Faithful causal embeddings and light-cone inheritance

-/

/-- A faithful (order-preserving and order-reflecting) embedding of a `RecordSystem E`
into `(1 + d)`-dimensional Minkowski spacetime `SpaceTime d` with Physlib's causal order. -/
structure CausalEmbedding {E : Type*} {d : ℕ} (R : RecordSystem E) where
  /-- The underlying map sending record events to Minkowski spacetime points. -/
  toFun : E → SpaceTime d
  /-- The map preserves and reflects causal order. -/
  causal_iff : ∀ a b : E, R.causal a b ↔ causallyFollows (toFun a) (toFun b)

namespace CausalEmbedding

variable {E : Type*} {d : ℕ} {R : RecordSystem E}

/-- Any faithful causal embedding is automatically injective (via antisymmetry of the
emergent causal order and reflexivity of `causallyFollows`). -/
lemma injective (e : CausalEmbedding (d := d) R) : Function.Injective e.toFun := by
  intro a b hab
  have h1 : R.causal a b := (e.causal_iff a b).mpr (hab ▸ causallyFollows_refl (e.toFun a))
  have h2 : R.causal b a := (e.causal_iff b a).mpr (hab ▸ causallyFollows_refl (e.toFun a))
  exact R.causal_antisymm h1 h2

/-- A faithful causal embedding preserves and reflects strict causality. -/
lemma strictCausal_iff (e : CausalEmbedding (d := d) R) (a b : E) :
    R.strictCausal a b ↔ strictCausallyFollows (e.toFun a) (e.toFun b) := by
  rw [R.strictCausal_iff_causal_and_ne, strictCausallyFollows, e.causal_iff]
  exact and_congr_right fun _ => ⟨fun h heq => h (e.injective heq), fun h heq => h (heq ▸ rfl)⟩

/-- Events whose images in Minkowski space are spacelike-separated (`causallyUnrelated`)
are causally incomparable in the `RecordSystem`. -/
lemma spacelike_incomparable (e : CausalEmbedding (d := d) R) {a b : E}
    (h : causallyUnrelated (e.toFun a) (e.toFun b)) :
    ¬ R.causal a b ∧ ¬ R.causal b a := by
  rw [causallyUnrelated, spaceLike_iff_norm_sq_neg] at h
  have hneg : ⟪e.toFun b - e.toFun a, e.toFun b - e.toFun a⟫ₘ < 0 := by
    rw [← spaceLike_iff_norm_sq_neg,
      show e.toFun b - e.toFun a = -(e.toFun a - e.toFun b) by abel,
      neg_causalCharacter_eq_self, spaceLike_iff_norm_sq_neg]
    exact h
  constructor
  · intro hab
    have hcf := (e.causal_iff a b).mp hab
    have hnn := ((causallyFollows_iff_norm_sq_and_time _ _).mp hcf).1
    linarith
  · intro hba
    have hcf := (e.causal_iff b a).mp hba
    have hnn := ((causallyFollows_iff_norm_sq_and_time _ _).mp hcf).1
    linarith

/-- Under a faithful causal embedding, the image of a record causal interval is exactly
the intersection of the image of `E` with Physlib's `causalDiamond`. -/
lemma interval_eq_diamond (e : CausalEmbedding (d := d) R) (a b : E) :
    e.toFun '' (R.causalInterval a b) =
      Set.range e.toFun ∩ causalDiamond (e.toFun a) (e.toFun b) := by
  ext x
  simp only [Set.mem_image, RecordSystem.causalInterval, Set.mem_ofPred_eq,
    e.causal_iff, Set.mem_inter_iff, Set.mem_range, causalDiamond]
  constructor
  · rintro ⟨c, ⟨hac, hcb⟩, rfl⟩
    exact ⟨⟨c, rfl⟩, hac, hcb⟩
  · rintro ⟨⟨c, rfl⟩, hac, hcb⟩
    exact ⟨c, ⟨hac, hcb⟩, rfl⟩

end CausalEmbedding

/-- The canonical faithful causal embedding of `minkowskiLattice_is_instance d` into
Physlib's `SpaceTime d`. -/
def minkowski_canonical_embedding (d : ℕ) :
    CausalEmbedding (d := d) (minkowskiLattice_is_instance d) where
  toFun := latticeToSpaceTime
  causal_iff := minkowskiLattice_is_instance_causal_iff d

end SpineBridge
