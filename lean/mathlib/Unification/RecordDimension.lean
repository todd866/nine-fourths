import Unification.RecordDimension.Count
import Unification.RecordDimension.Chains
import Unification.RecordDimension.Packing
import Unification.RecordDimension.Fat
import Unification.RecordDimension.Blind

/-!
# Record dimension from locality, thrift, and uniform fatness

Links reversible exchange records on a lattice to chain-product order, cube packing, and
asymptotic lattice dimension `d` at the nine-fourths exponents.

## Hypotheses of `nine_fourths_fat_dim_eq_three` (plain words)

| Input | Status |
|-------|--------|
| **Local exchange** (`Local σ_n`): each step moves every site coordinate by at most one. | Open input (discrete locality on `ℤ^(d+1)`). |
| **Thrift** (`V_n T_n = \|Q_n\|`): unclosable crossing links are written once; total work matches volume. | Open input (minimal-record condition on the cut). |
| **Uniform fatness** (`UniformlyFat β`): eventually an inscribed `ℓ_∞`-ball and `\|Q_n\| ≤ β (2 r_n + 1)^(d+1)`. | Open input (asymptotic isotropy; weaker than a hypercube). |
| **Fastest crossing** (`EventualFast C`): eventually `T_n ≤ C r_n`. | Open input (time-optimality up to a constant). |
| **Bridge** (`NineFourthsBridge`): `(\|Q_n\|, V_n)` matches `(work n 3, cells n (9/4))` along the family. | Open input (identifying lattice counts with whole exponents). |

Under these inputs the theorem proves lattice dimension `d = 3`. The cube case is in
`Unification.RecordDimension.Packing`; thrifty bit-count equality is in `Count`; the
exchange-as-product-of-chains dictionary is in `Chains`; hyperoctahedral symmetry plus
lattice convexity yielding uniform fatness is in `Blind`.

## Hypotheses of `nine_fourths_hyperoctahedral_convex_dim_eq_three` (plain words)

| Input | Status |
|-------|--------|
| **Local exchange** (`Local σ_n`): each step moves every site coordinate by at most one. | Open input (discrete locality on `ℤ^(d+1)`). |
| **Thrift** (`V_n T_n = \|Q_n\|`): unclosable crossing links are written once; total work matches volume. | Open input (minimal-record condition on the cut). |
| **Hyperoctahedral symmetry** (`HyperoctahedralSymm` about `c_n`): invariance under coordinate permutations and sign flips (`B_{d+1}`). | Open input (direction blindness of the region family). |
| **Lattice convexity** (`LatticeConvex`): `Q_n = conv_ℚ(Q_n) ∩ ℤ^(d+1)`. | Open input (hole-free convexity; not implied by symmetry alone). |
| **Fastest crossing** (eventually `T_n ≤ C M_n` for the region's coordinate radius `M_n`). | Open input (time-optimality up to a constant). |
| **Bridge** (`NineFourthsBridge`): `(\|Q_n\|, V_n)` matches `(work n 3, cells n (9/4))` along the family. | Open input (identifying lattice counts with whole exponents). |

Under these inputs the theorem proves lattice dimension `d = 3` (with `UniformlyFat` derived
from hyperoctahedral symmetry and lattice convexity, not assumed separately).
-/