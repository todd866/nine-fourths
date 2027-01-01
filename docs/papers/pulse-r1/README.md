# R1 working draft (current state)

The revision in progress of *Pulses of dimensional expansion and collapse* (BioSystems, BIOSYS-D-26-02095,
under review). Released publicly by the author on 18 December 2026.

- Web page, readable on a phone: https://todd866.github.io/nine-fourths/papers/pulse-r1/ (`index.html` here)
- [December PDF](pulse-r1.pdf), new passages in blue

The 1 January 2027 web revision of [Section 6.2.4](https://todd866.github.io/nine-fourths/papers/pulse-r1/#r1-nine) includes the [resolved-side theorem](../../RESOLVED_SIDE.md), a three-probe shear construction and a bound on processing phase readings separately or in groups. The [five-page supplement](phase-rows.pdf) and [proof files with reproduction instructions](PHASE_ROWS.md) accompany the update. The December PDF predates it.

[How fast must the receiver read?](PHASE_ROWS.md#how-fast-must-the-receiver-read) At a fixed sampling rate, even a tunable wavelength supports a side of order $R^{4/9}$. Reaching order $R$ requires a rate of at least order $R^{3/4}$. At a linear target, allowing the split to vary gives a minimum coarse address count of order $N^{9/4}$ at fast sampling and $N^{8/3}$ at a fixed sampling rate. [Scalar bounds](CarrierRate.lean) · [Exact schedule checks](check_carrier_rate.py)

It is a draft. The panel at the top of the web page says which new statements are merged in this repository and
which are still being formalised. The version under review is in [../pulse-submitted](../pulse-submitted).

[How much work must different phase readings share?](PHASE_ROWS.md) For the square shear table, a fixed multiple of the nine-fourths cost requires a group of at least order $n^{9/16}$ readings. The derivation uses a rectangular product inside tensor powers of a partial trace. Lean checks the final width inequality given the rank bound.
