/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SpineBridge.RecordSystem
public import SpineBridge.MinkowskiInstance
public import SpineBridge.Embedding
public import SpineBridge.VolumeGrowth

/-!
# Axiom audit for `SpineBridge`

Verifies via `#print axioms` that every theorem in `SpineBridge` relies only on the
standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry`,
no custom axioms, and no `Lean.ofReduceBool` / `native_decide`.
-/

-- RecordSystem (causal set & counting volume)
#print axioms SpineBridge.RecordSystem.causal_refl
#print axioms SpineBridge.RecordSystem.causal_trans
#print axioms SpineBridge.RecordSystem.causal_antisymm
#print axioms SpineBridge.RecordSystem.strictCausal_iff_causal_and_ne
#print axioms SpineBridge.RecordSystem.strictCausal_iff_causal_and_not_causal
#print axioms SpineBridge.RecordSystem.causalPartialOrder
#print axioms SpineBridge.RecordSystem.causalInterval_finite
#print axioms SpineBridge.RecordSystem.CausalEvent.instLocallyFiniteOrder
#print axioms SpineBridge.RecordSystem.volume_pos_iff
#print axioms SpineBridge.RecordSystem.volume_eq_zero_iff
#print axioms SpineBridge.RecordSystem.volume_self
#print axioms SpineBridge.RecordSystem.volume_ge_two_of_strictCausal
#print axioms SpineBridge.RecordSystem.volume_mono
#print axioms SpineBridge.RecordSystem.volume_superadditive

-- MinkowskiInstance (Physlib causal order as a RecordSystem)
#print axioms SpineBridge.causallyFollows_refl
#print axioms SpineBridge.causallyFollows_trans
#print axioms SpineBridge.causallyFollows_antisymm
#print axioms SpineBridge.strictCausallyFollows_irrefl
#print axioms SpineBridge.strictCausallyFollows_trans
#print axioms SpineBridge.minkowskiFinite_is_instance
#print axioms SpineBridge.minkowskiFinite_is_instance_causal_iff
#print axioms SpineBridge.minkowskiLattice_is_instance
#print axioms SpineBridge.minkowski_is_instance
#print axioms SpineBridge.minkowski_is_instance_causal_iff
#print axioms SpineBridge.minkowski_is_instance_interval_eq_diamond

-- Embedding (light-cone inheritance & proper-time superadditivity)
#print axioms SpineBridge.influence_respects_light_cone
#print axioms SpineBridge.influence_respects_light_cone_speed_bound
#print axioms SpineBridge.strict_influence_respects_light_cone
#print axioms SpineBridge.causalInterval_image_subset_causalDiamond
#print axioms SpineBridge.properTime_superadditive_along_causal
#print axioms SpineBridge.CausalEmbedding.injective
#print axioms SpineBridge.CausalEmbedding.strictCausal_iff
#print axioms SpineBridge.CausalEmbedding.spacelike_incomparable
#print axioms SpineBridge.CausalEmbedding.interval_eq_diamond
#print axioms SpineBridge.minkowski_canonical_embedding

-- VolumeGrowth (quartic 4-volume scaling in d = 3)
#print axioms SpineBridge.properTime_zero_timePoint
#print axioms SpineBridge.lattice_volume_upper_bound
#print axioms SpineBridge.lattice_volume_lower_bound
#print axioms SpineBridge.lattice_volume_quartic_bounds
#print axioms SpineBridge.lattice_volume_grows_as_four_volume
