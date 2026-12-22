# Heat, gravity and the record: where it stands

22 December 2026. The working log behind this page is frozen in [archive/REGISTRATION_HEAT_LOG.md](archive/REGISTRATION_HEAT_LOG.md);
"section X" in a Lean file means that log. The premises, by number, are in [ONTOLOGY.md](ONTOLOGY.md).

**Physics is not unified here, and gravity is not derived.** One theorem says which few statements about links and heat are
the field equation of gravity, and what else those statements give.

## The idea

1. The whole changes reversibly, and that costs nothing (premises 0, 1, 13).
2. A measurement identifies states that were distinct. Only that is paid for: at least `k_B T ln 2` for each bit.
3. Space is exchange that leaves no record (premise 18). Draw a small ball. Links of entanglement cross its surface.
4. A reversible exchange inside the ball can lock energy into matter (premise 22). The links then lose entanglement.
5. What leaves the links no longer crosses the surface. If area is what links count, geometry bends by the energy locked in.

## What needs no assumption

For one ball and any reversible exchange between its links and its matter (`Ball.books`):

> entanglement the links lose = heat the matter takes − waste, and the waste is never negative.

The waste is how far the matter ends from its own equilibrium, plus the correlation left between matter and links. It is at
most what the matter takes over its temperature less what the links give over theirs (`Ball.waste_le_unbalanced`). If the
exchange also conserves energy (premise 4), that is Carnot's bound (`Ball.waste_le`):

> waste ≤ heat × (1 − temperature of the matter / temperature of the links).

## The theorem

`field_equation_of_links`. Take the entanglement that links carry through each small surface element, over a chart of four
dimensions. At each point of a region take a sequence of small balls, cuts of the whole. This is all that is assumed:

| Assumed | In words | Premise |
| --- | --- | --- |
| `LinkField`: `some`, `two` | Links cross some element at every point. Two views with different clocks leave no trace in the count. | 18; 1, 6 and a reading of 18 |
| `LinkField`: `adds`, `cont`, `smooth` | The count adds over the pieces of an element, and it varies smoothly. | None. Adding is a theorem for independent links (`CutEntropy.cut_entropy`). |
| `Whole.Links` | What the links lost and what still crosses the ball's sphere add up to what a sphere of the same volume carries where there is no matter. | 18, extended from a horizon to any small sphere. No premise says that the volume is the same in every rest frame, or that one number `Λ` serves every point. |
| `Whole.Spent` | In the limit nothing is wasted: the heat the matter takes, less what leaves the links, is a vanishing share of the ball's weight. This is weaker than a balance of the two heats (`Spent.spent_and_links_not_balanced`). | 13, read in the limit |

Inside a ball each rest frame has one reversible exchange (0, 4, 13), and links and matter start uncorrelated and in faithful
states (no premise). What follows:

* **Geometry.** The count is the area of exactly one smooth Lorentzian metric, `η` for each unit of area.
* **Matter.** The heat reads one symmetric tensor field `T` and no other, and it is conserved. No energy tensor is assumed:
  `T` is the energy the matter takes, frame by frame, as its own flow counts it.
* **Gravity.** `G + Λ g = 8πG T` at every point of the region, with Newton's constant `1/(4ħη)`.

At a single point, in any dimension from two up, they give more (`Whole.consequences`):

* **Heat.** The entropy the matter gains lies between what the links lose and the heat. In the limit the three agree.
* **Measurement.** A reading of the matter that cannot tell where along the matter's own flow it is taken, and leaves alone
  what that flow leaves alone, is unique. It does not change the heat, so gravity is the same whether or not the matter has
  been read. In the limit it costs nothing.
* **No record kept.** In the limit the links share nothing with the matter afterwards.
* **Energy.** If the links are the hotter side, no rest frame sees negative energy.
* **No finite cut is enough.** With matter present, every single cut fails by any amount you like in some rest frame.

## What this does not show

* **Most of it is the older content with fewer objects.** The links' count is a Lorentzian metric in other words
  (`LinkField.metric_iff`). For that count `Links` is the older assumption that lost entanglement is lost area
  (`Whole.links_iff_area`). One `Λ` says the same as a conserved stress that the heat reads (`Whole.one_lambda_iff`). Only
  `Balanced` is weaker than what it replaced (`Whole.balanced_of_ratio`).
* **At one point it says nothing new.** Such a whole exists at a point exactly when the field equation holds there and no
  frame sees negative energy (`Whole.whole_iff`). The content is that the links of one chart serve every point.
* **Three things are open.** Why a sphere carries less by what its links lost, why one `Λ` serves every point, and why links
  and matter balance.
* **Four dimensions are put in.** The equal volume only sets the number in Newton's constant (`Slice.equal_radius`).
* **The cuts are not tied to one another.** Nothing says that they are cuts of one whole, beyond the shared limit.
* **The example is fitted.** `Whole.dust_universe` fills Einstein's static universe with dust made of prime oscillators. It
  shows that the assumptions can hold together at every point. It is no evidence that they do.
* **An arrow of time and an ordered history of measurements are not in this theorem.** Two attempts to add them failed.

## The horizon route and the quantum side

* An earlier route asks that the bits a horizon's light rays lose are the bits its area gains (`RegistrationBalance`). That is
  Einstein's equation on light rays under another name (`balance_iff_null_einstein`), a reading and not a derivation.
* The heat law holds for any finite history of quantum measurements, with every correlation counted (`QuantumClausius`,
  `QuantumStretch`, `KrausConvex`).
* The weights of a measurement are the squared amplitudes if a measurement here is not seen by an unread system elsewhere, and
  what never occurs has weight zero (`BornFromHeat.born_of_blind`). The second law alone does not give them.
* A pattern that continues through a horizon is thermal at the Unruh temperature, and the `2π` is two half turns
  (`RindlerModes`). The same holds for a small ball (`BallModular`).
* A distinction becomes durable when a part that holds it is lost for good, and its bit is paid for then (`FoldDecoherence`).

## Where to look

In [RegistrationHeat](../lean/mathlib/Unification/RegistrationHeat): `Ball.lean` (one ball and its books), `Whole.lean` (one
point), `LinkCone.lean` and `LinkMetric.lean` (the metric that the links define), `WholeField.lean` (the theorem),
`WholePrime.lean` (the examples). Every module is in [CATALOGUE.md](CATALOGUE.md).

**Keep it this way.** A new result goes into this theorem, replaces something in it, or removes one of its
assumptions. It does not get a section of its own.
