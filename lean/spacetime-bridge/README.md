# spacetime-bridge: a causal order from records, and Minkowski spacetime as one model of it

A Lean library, `SpineBridge`, that builds against [Physlib](https://github.com/leanprover-community/physlib) at
commit `1b49d81` (Lean 4.36.0). Physlib's files are not changed; the bridge imports its relativity modules.

The question it starts on: can a spacetime-like order be *defined from records alone*, with no spacetime assumed,
and does the spacetime we observe fit it?

- `RecordSystem`: events with a relation "record a can affect record b", and two assumptions only: no record affects
  itself through any chain (collapse is one-way), and every interval between two events is finite (the grain). From
  these, the emergent order is a partial order with finite intervals (a causal set in the sense of Bombelli, Lee,
  Meyer and Sorkin), and `volume` counts the events in an interval.
- `causallyFollows_trans`, `causallyFollows_antisymm`: Physlib's Minkowski causal relation is transitive and
  antisymmetric (Physlib does not yet state transitivity).
- `minkowski_is_instance` (and `minkowskiFinite_is_instance`): the integer lattice in Minkowski spacetime, with
  Physlib's causal relation as "can affect", satisfies both assumptions, so observed spacetime's causal structure is
  one model of the emergent order.
- `CausalEmbedding` (`strictCausal_iff`, `spacelike_incomparable`, `interval_eq_diamond`): a record system placed
  order-faithfully in Minkowski spacetime has its intervals equal to causal diamonds.
- `lattice_volume_quartic_bounds`, `lattice_volume_grows_as_four_volume`: counting events in the diamond from the
  origin to proper time τ gives between τ⁴/1296 and (τ+1)⁴, so counting grows as a four-volume.

Not proved, and stated as open in `SpineBridge/Embedding.lean`: that every record system with these two properties
embeds in some spacetime, that the dimension must be 3+1, and that the causal order fixes the geometry (the
Zeeman–Malament direction). The exact constant π/24 in the volume growth is not proved; two-sided bounds are.
Every theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Build

```sh
git clone https://github.com/leanprover-community/physlib && cd physlib && git checkout 1b49d81
cp -R /path/to/nine-fourths/lean/spacetime-bridge/SpineBridge /path/to/nine-fourths/lean/spacetime-bridge/SpineBridge.lean .
printf '\n[[lean_lib]]\nname = "SpineBridge"\nglobs = ["SpineBridge.*"]\n' >> lakefile.toml
lake exe cache get
lake build SpineBridge
lake env lean SpineBridge/Audit.lean
```

Part of the spine for *Pulses of dimensional expansion and collapse* (submitted to *BioSystems*, 5 December 2026);
added after submission.
