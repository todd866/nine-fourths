"""Reanalyse published cell-cycle phase estimates from Perrino et al., Fig. 4.

Requires NumPy and SciPy. Supply an optional directory containing the three
original MAT files. Otherwise read the pinned public files into memory.
"""
from collections import defaultdict
from hashlib import sha256
from io import BytesIO
from itertools import combinations
from pathlib import Path
import sys
from urllib.request import urlopen

import numpy as np
from scipy.io import loadmat

SOURCE = ("https://raw.githubusercontent.com/dibbelab/Cycloop/"
          "ea26553465cac600f14cbc109b83c9a42da15e39/"
          "Computational_Analysis/Cycling/Output_data/")
FILES = {
    "FIG4_fghij_RefOsc_I.mat": "33fb86dd062c7eb9f09b4647d65bfec178db4fc15c333f91896146d0089d0e74",
    "FIG4_klmno_OpenLoopG.mat": "b00e0525335980136a1b65ab749aba212a34749665f5b1eea2cb3da5e9f1b641",
    "FIG4_pqrst_RefOscG.mat": "04c3f60df758c8ef4f924e4cd6a390c8e771b541983e0b6fda70cc61f8f716fa",
}


def tracked_frames(name, folder):
    if folder:
        data = (folder/name).read_bytes()
    else:
        with urlopen(SOURCE + name, timeout=60) as response:
            data = response.read(31_000_000)
    if sha256(data).hexdigest() != FILES[name]:
        raise ValueError(f"Unexpected input for {name}")
    mat = loadmat(BytesIO(data), variable_names=["PhaseMAT"], squeeze_me=True,
                  struct_as_record=False)
    assert len(mat["PhaseMAT"]) == 500
    for i, frame in enumerate(mat["PhaseMAT"], 1):
        angles = np.atleast_1d(frame.stimaf)
        if angles.size:
            assert angles.ndim == 1 and np.isfinite(angles).all()
            labels = np.atleast_1d(frame.trackedCELLS)
            assert labels.shape == angles.shape and np.isfinite(labels).all()
            assert len(set(labels)) == len(labels) and np.all(labels == labels.astype(int))
            yield i, labels.astype(int), angles


def frames(name, folder):
    for i, _, angles in tracked_frames(name, folder):
        yield i, angles


def summarize(angles):
    z = np.exp(1j*angles)
    r1, r2 = abs(z.mean()), abs((z*z).mean())
    variance = (1+r2*r2)/2 - r1**4
    # Matches the theorem's uniformly weighted ordered pairs including self.
    direct = np.cos(angles[:, None]-angles[None, :])
    assert abs(direct.mean()-r1**2) < 1e-12
    assert abs(direct.var()-variance) < 1e-12
    n = len(angles)
    if n > 1:
        distinct_mean = (n*r1**2-1)/(n-1)
        distinct_var = (n*(1+r2**2)/2-1)/(n-1) - distinct_mean**2
        off_diagonal = direct[~np.eye(n, dtype=bool)]
        assert abs(off_diagonal.var()-distinct_var) < 1e-12
    return r1, r2, variance


def analyze(name, folder):
    by_count = defaultdict(list)
    for i, angles in frames(name, folder):
        by_count[len(angles)].append((i, *summarize(angles)))
    assert sum(map(len, by_count.values())) == 450
    print(name)
    band = [r2 for n, group in by_count.items() if n >= 20
            for _, r1, r2, _ in group if 0.1 <= r1 < 0.2]
    if band:
        print(f"R1 in [0.1,0.2), n={len(band)}, R2 quantiles",
              np.quantile(band, [0.1, 0.5, 0.9], method="linear"))
    for tolerance in (0.01, 0.005):
        matches = [(abs(a[3]-b[3]), n, a, b)
                   for n, group in by_count.items() if n >= 20
                   for a, b in combinations(group, 2) if abs(a[1]-b[1]) <= tolerance]
        if not matches:
            print(tolerance, "no matches")
            continue
        gap, n, a, b = max(matches)
        print(f"tolerance={tolerance} pairs={len(matches)} "
              f"median={np.median([m[0] for m in matches]):.5f} max={gap:.5f} N={n}")
        for i, r, s, v in (a,b):
            off = (n*(1+s*s)/2-1)/(n-1) - ((n*r*r-1)/(n-1))**2
            print(f"frame={i} R1={r:.5f} R2={s:.5f} variance={v:.5f} distinct={off:.5f}")


if __name__ == "__main__":
    for filename in FILES:
        analyze(filename, Path(sys.argv[1]) if len(sys.argv) > 1 else None)
