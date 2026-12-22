# Heat, gravity and the record: where it stands

22 December 2026. This page is the current state. The working log behind it (sections A to AY) is frozen in
[archive/REGISTRATION_HEAT_LOG.md](archive/REGISTRATION_HEAT_LOG.md). Lean files that cite "section X" mean that
log, and some theorem names in it have since been removed. The premises, by number, are in [ONTOLOGY.md](ONTOLOGY.md).

**Physics is not unified here.** One theorem joins gravity, heat, the rate of time and what a measurement can read, under
three stated assumptions.

## The idea

1. The whole changes reversibly, and that costs nothing (premises 0, 1, 13).
2. A measurement identifies states that were distinct. Only that is paid for: at least `k_B T ln 2` for each bit.
3. Space is exchange that leaves no record (premise 18). Draw a small ball. Links of entanglement cross its surface.
4. A reversible exchange inside the ball can lock energy into matter (premise 22). The links then lose entanglement.
5. If area is what that entanglement measures, the geometry has to bend by the energy locked in.

## What needs no assumption

For one ball and any reversible exchange between its links and its matter (`Ball.books`):

> entanglement the links lose = heat the matter takes − waste, and the waste is never negative.

The waste is how far the matter ends from its own equilibrium, plus the correlation left between matter and links. This is
Landauer's floor with both of its loss terms written out.

If the exchange also conserves energy (premise 4), the waste has a ceiling (`Ball.waste_le`):

> waste ≤ heat × (1 − temperature of the matter / temperature of the links).

This is Carnot's bound. Nothing is wasted when both sides have one temperature, and at exactly one temperature nothing moves.

## The theorem

`Whole.consequences` and `Whole.field_equation`. Take one metric over a region. At each point take a sequence of balls, cuts of
the whole, and require three things of the limit, in every rest frame:

| Assumption | In words | Premise | What is known about it |
| --- | --- | --- | --- |
| `Area` | The area a small sphere lacks is the entanglement its links lost. | 18 | In 3+1 dimensions the geometry is proved (`area_of_slices`). What stays assumed is that links count area (`LossIsArea`). |
| `Charge` | The energy locked in, as the ball's own flow measures it, is the stress–energy seen in that frame. | 22 | Proved from an energy density when the matter is conformal, as light is (`charge_of_conformal`). Assumed otherwise. |
| `OneTemperature` | Exchanges conserve energy, and links and matter come to one temperature. | 4, 19 | The temperature is common by theorem for patterns of one whole that continue across a horizon or a small ball (`RindlerModes`, `BallModular`). That the links are such patterns is a reading. |

Then, with the stress–energy conserved, `G + Λ g = 8πG T` holds at every point of the region with one number `Λ`, and the
cosmological value of each cut tends to it. Newton's constant is `1/(4ħη)`, where `η` is entanglement per area.

The same three assumptions also give:

* **Heat.** Landauer's floor holds in every cut and is met exactly in the limit.
* **Measurement.** A reading of the matter that cannot tell when it is taken, and leaves alone what is steady, is unique. It
  does not change the heat, so gravity is the same whether or not the matter has been read. In the limit it costs nothing.
* **The rate of time.** For a static metric, how fast a clock runs is fixed by the energy locked in all rest frames
  together (`static_order_face`).
* **Energy.** Matter has no negative energy in any rest frame, because heat goes from the hotter links to the matter.
* **One side.** Waste only ever pushes a cut's cosmological value up. This is a sign. It is not an arrow of time.
* **No finite cut is enough.** With matter present, every single cut fails by any amount you like in some rest frame.

## What this does not show

* **At one point the theorem says nothing new.** Such a whole exists at a point exactly when Einstein's equation holds there
  and no frame sees negative energy (`whole_iff`). The content is that one metric serves every point at once.
* **The metric is given.** Nothing here builds a metric from the cuts, or derives three dimensions of space.
* **The cuts are not tied to one another.** Nothing says that they are cuts of one whole, beyond the shared limit.
* **The example with matter is fitted.** `prime_whole` builds a whole carrying dust out of prime oscillators and nothing else, at
  any temperature. Its geometry is chosen to match. It shows that the assumptions can hold together, and it is no evidence
  that they do.
* **An arrow of time and an ordered history of measurements are not in this theorem.**

## The horizon route

An earlier route asks for one thing: the bits that a horizon's light rays lose are the bits its area gains
(`RegistrationBalance`). That is Einstein's equation on light rays under another name (`balance_iff_null_einstein`),
so it is a reading of the equation and not a derivation. It used to appear under five names. Now it has one. What
remains useful there: the area change is computed from a metric's own light rays (`Geometry/ConformalCongruence`), and
counterexamples show what does not follow (`balance_not_from_matter`, `growth_rule_not_balance`).

## The quantum side

* The heat law holds for any finite history of quantum measurements, with every correlation counted
  (`QuantumClausius`, `QuantumStretch`, `KrausConvex`).
* The weights of a measurement are the squared amplitudes if two things hold: a measurement here is not seen by an
  unread system elsewhere, and what never occurs has weight zero (`BornFromHeat.born_of_blind`). The second law alone does
  not give them.
* A pattern that continues through a horizon is thermal at the Unruh temperature, and the `2π` is two half turns
  (`RindlerModes`). The same holds for a small ball (`BallModular`).
* A distinction becomes durable when a part that holds it is lost for good, and its bit is paid for then
  (`FoldDecoherence`).

## Where to look

| | |
| --- | --- |
| The one ball, its books and Carnot's bound | [Ball.lean](../lean/mathlib/Unification/RegistrationHeat/Ball.lean) |
| The whole, given by its cuts | [Whole.lean](../lean/mathlib/Unification/RegistrationHeat/Whole.lean) |
| One metric, one `Λ` | [WholeField.lean](../lean/mathlib/Unification/RegistrationHeat/WholeField.lean) |
| One cut in one frame, with its errors | [WholeFrame.lean](../lean/mathlib/Unification/RegistrationHeat/WholeFrame.lean) |
| The example made of prime oscillators | [WholePrime.lean](../lean/mathlib/Unification/RegistrationHeat/WholePrime.lean) |
| Every module, with theorem counts | [CATALOGUE.md](CATALOGUE.md) |

**Keep it this way.** A new result goes into this theorem, replaces something in it, or removes one of its
assumptions. It does not get a section of its own.
