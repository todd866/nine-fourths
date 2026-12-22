import Unification.RecordDimension.Count
import Unification.RecordDimension.Chains
import Unification.RecordDimension.Packing
import Unification.RecordDimension.Fat

/-!
# Record dimension from locality, thrift, and uniform fatness

Links reversible exchange records on a lattice to chain-product order, cube packing, and
asymptotic spatial dimension at the nine-fourths exponents.

## Hypotheses of `nine_fourths_fat_dim_eq_three` (plain words)

| Input | Status |
|-------|--------|
| **Local exchange** (`Local σ_n`): each step moves every site coordinate by at most one. | Open input (discrete locality on `ℤ^(d+1)`). |
| **Thrift** (`V_n T_n = |Q_n|`): unclosable crossing links are written once; total work matches volume. | Open input (minimal-record condition on the cut). |
| **Uniform fatness** (`UniformlyFat β`): eventually an inscribed `ℓ_∞`-ball and `|Q_n| ≤ β (2 r_n + 1)^(d+1)`. | Open input (asymptotic isotropy; weaker than a hypercube). |
| **Fastest crossing** (`EventualFast C`): eventually `T_n ≤ C r_n`. | Open input (time-optimality up to a constant). |
| **Bridge** (`NineFourthsBridge`): `(|Q_n|, V_n)` matches `(work n 3, cells n (9/4))` along the family. | Open input (identifying lattice counts with whole exponents). |

Under these inputs the theorem proves spatial dimension `d = 3`. The cube case is in
`Unification.RecordDimension.Packing`; thrifty bit-count equality is in `Count`; the
exchange-as-product-of-chains dictionary is in `Chains`.
-/