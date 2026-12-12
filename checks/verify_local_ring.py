#!/usr/bin/env python3
"""Independent simulation of the local ring proofs in Speculative.Regeneration.

Run with no arguments to test the examples and compare the tracked figure.
Pass --write-figure to regenerate the figure from the tick-by-tick simulation.
Only Python's standard library is required.
"""

import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path

N = 31
MASK = (1 << N) - 1
FIGURE = Path(__file__).resolve().parents[1] / "docs/local-ring.svg"


def word(sites):
    return sum(1 << i for i in sites)


def sites(x):
    return [i for i in range(N) if x >> i & 1]


def turn(x, d):
    d %= N
    return ((x >> d) | (x << (N - d))) & MASK


A = word({(i * i) % N for i in range(1, N)})
B = word((56 - i) % N for i in sites(A))
C = word([2, 6, 7, 9, 14, 15, 16, 17, 19, 21, 24, 25, 26, 27, 30])
REF = word([19, 27])
CASES = [(B, word([28])), (C, word([2, 17]))]


def run(a, b, wave, old, trace=None):
    """Two laps. Each bit position is one site. Only the two rotations
    communicate between sites. Carry and borrow operate within each site.
    Five tally bits suffice on the clean, synchronised slice checked here.
    """
    initial = a, b, old
    output, spare = old, 0
    tally = [0] * 5
    for t in range(2 * N):
        if trace is not None:
            trace.append([sum(((v >> i) & 1) << j for j, v in enumerate(tally))
                          for i in range(N)])
        if t == N:
            one, two, four, eight, sixteen = tally
            over_ten = sixteen | (eight & (four | (two & one)))
            output, spare = spare ^ (MASK ^ over_ten), output
        change = a ^ b
        if wave >> (t % N) & 1:
            change ^= MASK
        for j, value in enumerate(tally):
            tally[j] = value ^ change
            change &= value if t < N else ~value
        assert not change, "tally overflow or underflow"
        a, b = turn(a, 1), turn(b, -1)
    assert (a, b, spare) == initial and not any(tally)
    if trace is not None:
        trace.append([0] * N)
    return output


def history(a, b, i):
    """Direct formula for the ordered comparison signal at site i."""
    return word(t for t in range(N)
                if (a >> ((i+t) % N) ^ b >> ((i-t) % N)) & 1)


def histogram(a, b):
    pairs = [(a >> i & 1, b >> i & 1) for i in range(N)]
    return Counter(zip(pairs, pairs[1:] + pairs[:1]))


def error_masks(limit):
    for e in range(limit + 1):
        for flipped in combinations(range(2 * N), e):
            mask = word(flipped)
            yield e, mask & MASK, mask >> N


def check_dynamics():
    assert (A, B, C) == (303908790, 297241313, 1328267972)
    assert histogram(A, B) == histogram(A, C)
    counts = [0, 0]
    for b, target in CASES:
        for wave in [0, REF]:
            trace = []
            assert run(A, b, wave, MASK ^ target, trace) == target
            assert trace[N] == [(history(A, b, i) ^ wave).bit_count() for i in range(N)]
            for shift in range(N):
                assert run(turn(A, shift), turn(b, shift), wave, 0) == turn(target, shift)
        for e, da, db in error_masks(3):
            old = (da ^ db ^ target) & MASK
            if e <= 2:
                assert run(A ^ da, b ^ db, 0, old) == target
                counts[0] += 1
            assert run(A ^ da, b ^ db, REF, old) == target
            counts[1] += 1
    assert counts == [3908, 79548]
    print(f"All {counts[0]:,} count-only and {counts[1]:,} phase-sensitive cases passed.")


def check_limits():
    # Equal input to any function of the count, opposite intended labels.
    x, y = C ^ word([1, 2, 4]), C ^ word([2, 3, 7])
    assert history(A, x, 2).bit_count() == history(A, y, 0).bit_count() == 11
    assert sites(run(A, x, 0, 0)) == [17]
    assert sites(run(A, x, REF, 0)) == [2, 17]
    # Equal ordered histories with four flips in each possible world.
    u, v = C ^ word([2, 1, 30, 29]), C ^ word([21, 16, 7, 6])
    assert history(A, u, 2) == history(A, v, 1)
    print("Confirmed the three-flip count collision and four-flip history collision.")


def check_timing():
    traces = [(history(A, b, i), bool(target >> i & 1))
              for b, target in CASES for i in range(N)]

    def radius(ref):
        # At most one changed sample per corrupted symbol at any given site.
        # Flips in just the right lane can realise any chosen sample changes.
        return min(10 - d if active else d - 11 for h, active in traces
                   for d in [(h ^ ref).bit_count()])

    assert radius(0) == 2 and radius(REF) == 3
    # Reproduce the reference search. Keep the first mask attaining radius 3.
    candidates = (word(ts) for m in range(3) for ts in combinations(range(N), m))
    assert next(r for r in candidates if radius(r) >= 3) == REF
    offsets = Counter(radius(turn(REF, d)) for d in range(N))
    assert offsets == {0: 22, 1: 5, 2: 3, 3: 1}
    print("Clock offsets by guaranteed radius", sorted(offsets.items()))

DELAYS = ((0, 4, 5, 8, 11, 14), (0, 6, 9, 17, 18, 21))
MARKS = tuple(turn(word(ds), shift) for ds in DELAYS for shift in range(N))


def relative(x):
    """One recorded period, with an arbitrary local time origin."""
    count = x.bit_count()
    return count <= 10 or (count == 11 and any(x & m == m for m in MARKS))


def check_relative():
    traces = [(history(A, b, i), bool(target >> i & 1))
              for b, target in CASES for i in range(N)]
    # Reproduce the two positive masks. At weight 11 the only difficult
    # negatives started with 14 ones and lost three. Reject subsets that
    # occur at any rotation in those negatives.
    negatives = {turn(x, d) for x, active in traces if not active and x.bit_count() == 14
                 for d in range(N)}
    selected = []
    for x, active in traces:
        if not active or x.bit_count() != 8:
            continue
        for size in range(1, 9):
            candidates = []
            for ids in combinations(sites(x), size):
                m = word(ids)
                if not any(m & y == m for y in negatives):
                    rotations = [tuple(sites(turn(m, d))) for d in ids]
                    candidates.append(min(rotations, key=lambda a: (a[-1], a)))
            if candidates:
                # Keep the first input subset with the shortest span.
                selected.append(min(candidates, key=lambda a: a[-1]))
                break
    assert tuple(selected) == DELAYS
    # Each flipped symbol affects one sample per detector. Test every
    # possible corruption of the local comparison trace and every start.
    errors = [word(ix) for e in range(4) for ix in combinations(range(N), e)]
    checked = 0
    for x, active in traces:
        for mask in errors:
            y = x ^ mask
            for _ in range(N):
                assert relative(y) == active
                y = (y >> 1) | ((y & 1) << (N - 1))
                checked += 1
            assert y == x ^ mask
    assert checked == 9594624
    print(f"Relative timing passed {checked:,} site, error and start combinations.")


def figure():
    """Show a three-flip example, using scores at the actual simulation ticks."""
    ink, muted, line = "#152b3d", "#425d70", "#d4dee5"
    blue, gold = "#005ba7", "#ab4800"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1160" height="700" viewBox="0 0 1160 700" '
        'role="img" aria-labelledby="title desc">',
        '<title id="title">One input, two local response rules</title>',
        '<desc id="desc">After flips at 1, 2 and 4 on the right lane, site 2 scores 11 '
        'with counting and 9 with phase-sensitive comparison. Site 17 stays active. '
        'All tallies return to zero by tick 62.</desc>',
        '<rect width="1160" height="700" fill="#ffffff"/>',
        '<g font-family="Helvetica,Arial,sans-serif">',
    ]

    def label(x, y, what, size=17, colour=ink, weight=400, anchor="start"):
        svg.append(f'<text x="{x}" y="{y}" font-size="{size}" text-anchor="{anchor}" '
                   f'font-weight="{weight}" fill="{colour}">{what}</text>')

    def rule(x1, y1, x2, y2, colour=line, more=""):
        svg.append(f'<path d="M{x1} {y1}L{x2} {y2}" stroke="{colour}" {more}/>')

    label(40, 48, "How timing restores a second site", 32, weight=700)
    label(40, 82, "The same 31-site ring receives three flips in the right lane, at sites 1, 2 and 4.", 20, muted)
    for x, name, colour in [(40, "Site 2", blue), (170, "Site 17", gold), (320, "Other sites", "#a1b0bd")]:
        rule(x, 116, x+28, 116, colour, 'stroke-width="4"')
        label(x+38, 122, name)
    label(1116, 122, "A score of 10 or less at tick 31 activates a site.", 17, muted, anchor="end")
    rule(40, 144, 1120, 144)
    rule(580, 165, 580, 615)
    for offset, wave, title, sub in [
        (40, 0, "Count every mismatch", "Every tick uses the same comparison."),
        (608, REF, "Use the local clock", "Invert the comparison at phases 19 and 27."),
    ]:
        trace = []
        out = run(A, C ^ word([1, 2, 4]), wave, 0, trace)
        label(offset, 184, title, 23, weight=700)
        label(offset, 212, sub, 17, muted)

        def x(t):
            return offset + 36 + 7.5 * t

        def y(count):
            return 472 - 9 * count

        for v in (0, 5, 10, 15, 20, 25):
            rule(x(0), y(v), x(62), y(v))
            label(x(0)-10, y(v)+5, v, 14, muted, anchor="end")
        for i in [j for j in range(N) if j not in (2, 17)] + [17, 2]:
            colour, width = {2: (blue, 3.5), 17: (gold, 3.5)}.get(i, ("#c0ccd5", 1))
            path = " ".join(f"{x(t)},{y(row[i])}" for t, row in enumerate(trace))
            svg.append(f'<polyline points="{path}" stroke="{colour}" fill="none" '
                       f'stroke-width="{width}" stroke-linejoin="round"/>')
        rule(x(N), y(25), x(N), y(0), muted, 'stroke-dasharray="3 4"')
        rule(x(0), y(10), x(62), y(10), muted, 'stroke-dasharray="5 4"')
        for i, colour in [(2, blue), (17, gold)]:
            svg.append(f'<circle cx="{x(N)}" cy="{y(trace[N][i])}" r="6" '
                       f'fill="{colour}" stroke="white" stroke-width="2"/>')
        for t, caption in [(0, "0"), (31, "31 · Read"), (62, "62")]:
            label(x(t), 498, caption, 15, muted, anchor="middle")
        for j, (i, colour) in enumerate([(2, blue), (17, gold)]):
            state = "on" if out >> i & 1 else "off"
            label(offset+12+260*j, 539, f"Site {i} · score {trace[N][i]} · {state}", 19, colour, 700)
        for i in range(N):
            active = out >> i & 1
            colour = {2: blue, 17: gold}.get(i, muted) if active else "#e2e9ee"
            svg.append(f'<circle cx="{offset+16+i*16}" cy="570" r="{7 if active else 5}" fill="{colour}"/>')
            if i in (0, 2, 17, 30):
                label(offset+16+i*16, 597, i, 14, muted, anchor="middle")
    rule(40, 622, 1120, 622)
    label(40, 652, "Lines show local tallies over 62 ticks. Dots show the final output by site.", 18, weight=700)
    label(40, 679, "All tallies return to zero. The incoming lanes keep their three flips. This is a discrete model.", 17, muted)
    return "\n".join([*svg, "</g>", "</svg>", ""])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-figure", action="store_true")
    args = parser.parse_args()
    check_limits()
    check_timing()
    check_dynamics()
    check_relative()
    svg = figure()
    if args.write_figure:
        FIGURE.write_text(svg, encoding="utf-8")
    if FIGURE.read_text(encoding="utf-8") != svg:
        raise SystemExit("Refresh local-ring.svg with --write-figure")


if __name__ == "__main__":
    main()
