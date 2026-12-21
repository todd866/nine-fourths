"""Compare adjacent frames using only shared track labels in the yeast records."""
from collections import Counter
from itertools import pairwise
from pathlib import Path
import sys

import numpy as np

from verify_fungal_harmonics import FILES, tracked_frames

EPS = 1e-12


def analyze(name, folder):
    records = [(tick, dict(zip(labels, np.exp(1j*angles), strict=True)))
               for tick, labels, angles in tracked_frames(name, folder)]
    counts = Counter()
    assert len(records) == 450
    for (t, a), (u, b) in pairwise(records):
        assert u == t+1
        common = a.keys() & b.keys()
        n = len(common)
        sa, sb = abs(sum(a.values())), abs(sum(b.values()))
        ra, rb = sa / len(a), sb / len(b)
        down = ra**2 - rb**2 > EPS
        counts['all'] += 1
        counts['down'] += int(down)
        counts['same_count'] += int(len(a) == len(b))
        counts['same_labels'] += int(a.keys() == b.keys())
        if not n:
            counts['empty'] += 1
            counts['empty_down'] += int(down)
            continue
        ca = abs(sum(a[i] for i in sorted(common)))
        cb = abs(sum(b[i] for i in sorted(common)))
        excess = sa - sb - (len(a)+len(b)-2*n)
        movement = sum(abs(a[i]-b[i]) for i in sorted(common))
        assert excess <= ca-cb+1e-9 and ca-cb <= movement+1e-9
        # Changes are in squared coherence, unlike the unnormalised norm bound.
        exit_term = (ca/n)**2-ra**2
        shared = (cb/n)**2-(ca/n)**2
        entry_term = rb**2-(cb/n)**2
        assert abs(exit_term+shared+entry_term-(rb**2-ra**2)) < EPS
        for delta in (0.001, 0.01, 0.05):
            counts[f'whole>{delta}'] += int(ra**2-rb**2 > delta)
            counts[f'shared>{delta}'] += int(-shared > delta)
            counts[f'both>{delta}'] += int(ra**2-rb**2 > delta and -shared > delta)
        for key, include in [('shared', True), ('large', n >= 20),
                             ('same', a.keys() == b.keys())]:
            if not include:
                continue
            counts[key] += 1
            counts[key+'_down'] += int(shared < -EPS)
            counts[key+'_both'] += int(down and shared < -EPS)
            counts[key+'_whole_down'] += int(down)
            counts[key+'_forced'] += int(excess > 1e-9)
    assert counts['all'] == counts['shared'] + counts['empty']
    assert counts['down'] == counts['shared_whole_down'] + counts['empty_down']
    print(name, dict(sorted(counts.items())))
    return counts


if __name__ == "__main__":
    folder = Path(sys.argv[1]) if len(sys.argv) > 1 else None
    totals = Counter()
    for name in FILES:
        totals.update(analyze(name, folder))
    print("Total", dict(sorted(totals.items())))
