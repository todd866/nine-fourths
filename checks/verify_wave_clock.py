#!/usr/bin/env python3
"""Independent reversible clock checks and the source for docs/wave-clock.svg.

All clocks are residues modulo the number of sites. A signal packet contains
one (count, phase sum) pair per possible clockwise phase difference.
"""

import argparse
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random

FIGURE = Path(__file__).resolve().parents[1] / "docs/wave-clock.svg"


def slopes(x):
    n = len(x)
    return tuple((x[(i + 1) % n] - a) % n for i, a in enumerate(x))


def boot(x):
    n = len(x)
    ds = slopes(x)
    now = [[(1, a) if d == ds[i] else (0, 0) for d in range(n)] for i, a in enumerate(x)]
    prev = [[(-c % n, -v % n) for c, v in row] for row in now]
    return now, prev, tuple(x)


def move(layer, n, change):
    return [[(c, (v + change * c) % n) for c, v in row] for row in layer]


def propagate(now, prev):
    """Only the two adjacent rows and the site's old row contribute."""
    n = len(now)
    return [[((a + b - c) % n, (u + v - w) % n)
             for (a, u), (b, v), (c, w) in zip(now[i-1], now[(i+1) % n], prev[i])]
            for i in range(n)]


def advance(s):
    now, prev, free = s
    n = len(free)
    return (move(propagate(now, prev), n, 1), move(now, n, 1),
            tuple((a + 1) % n for a in free))


def undo(s):
    new, old, free = s
    n = len(free)
    now = move(old, n, -1)
    return now, propagate(now, move(new, n, -1)), tuple((a - 1) % n for a in free)


def display(s):
    now, _, free = s
    n = len(free)
    return tuple(next((v * pow(c, -1, n) % n for c, v in row if c), a)
                 for row, a in zip(now, free))


def expected(x):
    """Direct oracle at focus. This formula is not used by the local update."""
    n = len(x)
    d = slopes(x)
    if len(set(d)) == 1:
        return tuple((a + n // 2) % n for a in x)
    members = [x[i] for i, v in enumerate(d) if v == min(d)]
    q = (sum(members) * pow(len(members), -1, n) + n // 2) % n
    return (q,) * n


def focus(x):
    state = boot(x)
    n = len(x)
    for _ in range(n // 2):
        state = advance(state)
    assert all(r == state[0][0] for r in state[0])
    assert display(state) == expected(x)
    return state


def small_rings():
    for n in (3, 5):
        fibres = Counter()
        states = set()
        for x in product(range(n), repeat=n):
            s = boot(x)
            assert display(s) == x
            assert undo(advance(s)) == advance(undo(s)) == s
            top = focus(x)
            fibres[display(top)] += 1
            states.add((tuple(map(tuple, top[0])), tuple(map(tuple, top[1]))))
        size = n ** (n - 1) - (n - 1)
        assert len(states) == n**n
        assert Counter(fibres.values()) == {size: n, 1: n * (n - 1)}
        print(f"{n} sites, {n**n} initial states, {size} inputs per uniform reading.")


def short_arc():
    # Check the short-arc update and its 16-layer reversible implementation.
    n = 31
    def lead(x, y):
        return y if 2 * ((y - x) % n) < n else x

    def step(x):
        return tuple((1 + lead(a, lead(x[i-1], x[(i+1) % n]))) % n for i, a in enumerate(x))

    def combine(x, y, sign):
        return tuple((a + sign * b) % n for a, b in zip(x, y))

    rng = Random(17)
    for k in range(64):
        lag = [rng.randrange(16) for _ in range(n)] if k else [1] * n
        lag[k % n] = 0
        x = tuple((k - r) % n for r in lag)
        original = [x] + [(0,) * n] * 15
        tape = original
        for t in range(15):
            if not k:
                assert len(set(tape[0])) > 1
            tape = [combine(tape[-1], step(tape[0]), 1)] + tape[:-1]
        assert tape[0] == ((k + 15) % n,) * n
        for _ in range(15):
            tape = tape[1:] + [combine(tape[0], step(tape[1]), -1)]
        assert tape == original
    print("64 short-arc cases passed, including an input needing all 15 steps.")


def traces():
    n = 31
    rng = Random(731)
    wound = tuple(range(n))
    perturbed = (1,) + wound[1:]
    mixed = tuple(rng.randrange(n) for _ in range(n))
    for x in (mixed, wound, perturbed):
        s = boot(x)
        frames = [display(s)]
        for t in range(n*n):
            new = advance(s)
            if t in (0, 1, 14, 15, 480, 960):
                assert undo(new) == s
            s = new
            frames.append(display(s))
        assert s == boot(x) and frames[-1] == x
        assert frames[15] == expected(x)
        for k in range(n):
            t = 15 + n*k
            if k == 15:
                assert frames[t] == tuple((a + t) % n for a in x)
            else:
                assert (len(set(frames[t])) == 1) == (x != wound)
        assert (len(set(frames[15])) == 1) == (x != wound)
        if x == wound:
            assert all(len(set(v)) == n for v in frames)
        print(f"Distinct phase counts at ticks 0, 15, 961: "
              f"{[len(set(frames[t])) for t in (0, 15, 961)]}")
        yield frames


def check_other_inputs():
    rng = Random(3101)
    n = 31
    for d in range(n):
        x = tuple((7 + d*i) % n for i in range(n))
        assert len(set(display(focus(x)))) == (1 if d == 0 else n)
    for _ in range(64):
        x = tuple(rng.randrange(n) for _ in range(n))
        shift, phase = rng.randrange(n), rng.randrange(n)
        y = tuple((x[(i+shift) % n] + phase) % n for i in range(n))
        s, r = boot(x), boot(y)
        for t in range(16):
            z = display(s)
            assert display(r) == tuple((z[(i+shift) % n] + phase) % n for i in range(n))
            if t < 15:
                s, r = advance(s), advance(r)
        assert display(s) == expected(x)
    print("31 constant-slope controls and 64 rotation and phase comparisons passed.")

def figure(wound, changed):
    """Plot actual displayed phases and a phase concentration statistic."""
    dark, muted = "#142c3f", "#445c6c"
    accent, quiet, grid = "#006d69", "#ac4b1b", "#d1dce0"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1160" height="730" viewBox="0 0 1160 730" '
        'role="img" aria-labelledby="title desc">',
        '<title id="title">A single phase shift breaks a winding symmetry</title>',
        '<desc id="desc">On a ring of 31 sites, the original winding never agrees. '
        'With one changed clock the display aligns at tick 15, recovers the initial '
        'phase differences at tick 480 and returns to the initial state at tick 961.</desc>',
        '<rect width="1160" height="730" fill="white"/>',
        '<g font-family="Helvetica,Arial,sans-serif">',
    ]

    def label(x, y, text, size=17, colour=dark, weight=400, anchor="start"):
        svg.append(f'<text x="{x}" y="{y}" text-anchor="{anchor}" fill="{colour}" '
                   f'font-size="{size}" font-weight="{weight}">{text}</text>')

    def line(x, y, x2, y2, col=grid, width=1):
        svg.append(f'<path d="M{x} {y}L{x2} {y2}" stroke="{col}" stroke-width="{width}"/>')

    label(40, 47, "One clock breaks the symmetry", 32, weight=700)
    label(40, 81, "A ring of 31 clocks starts one phase apart. Advance site 0 by one phase and keep the same wave rule.", 19, muted)
    line(40, 107, 1120, 107)
    label(40, 141, "Displayed phase after subtracting the common rotation", 20, weight=700)
    label(1120, 141, "Each dot is one site.", 16, muted, anchor="end")
    for panel, (tick, caption) in enumerate([(0, "Initial phases"), (9, "Partial agreement"),
            (15, "All agree"), (480, "Differences return"), (961, "Full state restored")]):
        left = 67 + 217 * panel
        xmid = left + 85
        label(xmid, 182, f"Tick {tick}", 18, weight=700, anchor="middle")
        for j in [0, 15, 30]:
            y = 368 - j * 5.5
            line(left, y, left+165, y)
            if panel == 0:
                label(left-11, y+5, j, 14, muted, anchor="end")
        for i, phase in enumerate(changed[tick]):
            x = left + i * 5.5
            y = 368 - (phase - tick) % 31 * 5.5
            svg.append(f'<circle cx="{x}" cy="{y}" r="2.55" fill="{accent}"/>')
        label(left, 389, "0", 13, muted, anchor="middle")
        label(left+165, 389, "30", 13, muted, anchor="middle")
        label(xmid, 389, "Site", 13, muted, anchor="middle")
        label(xmid, 417, caption, 17, dark, 600, "middle")
    line(40, 440, 1120, 440)
    label(40, 474, "Largest group showing one phase", 20, weight=700)
    for left, col, name in [(633, accent, "One phase changed"), (914, quiet, "Perfect winding")]:
        line(left, 468, left+30, 468, col, 3)
        label(left+39, 474, name, 16, col)
    for v in (1, 16, 31):
        y = 634 - (v-1)*4
        line(72, y, 1090, y)
        label(59, y+5, v, 15, muted, anchor="end")
    for rows, col in [(wound, quiet), (changed, accent)]:
        sizes = [max(Counter(frame).values()) for frame in rows]
        pts = ' '.join(f"{72 + t*1018/961:.1f},{634 - (s-1)*4}" for t, s in enumerate(sizes))
        svg.append(f'<polyline points="{pts}" stroke="{col}" stroke-width="3" fill="none" '
                   'stroke-linejoin="round"/>')
    for t in [0, 240, 480, 720, 961]:
        label(72 + t*1018/961, 660, t, 15, muted, anchor="middle")
    label(580, 694, "Elapsed ticks", 17, muted, anchor="middle")
    return "\n".join([*svg, "</g>", "</svg>", ""])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-figure", action="store_true")
    args = parser.parse_args()
    small_rings()
    short_arc()
    check_other_inputs()
    _, wound, changed = traces()
    svg = figure(wound, changed)
    if args.write_figure:
        FIGURE.write_text(svg, encoding="utf-8")
    if FIGURE.read_text(encoding="utf-8") != svg:
        raise SystemExit("Refresh wave-clock.svg with --write-figure")


if __name__ == "__main__":
    main()
