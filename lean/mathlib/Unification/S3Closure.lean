import Unification.S3Closure.Characters
import Unification.S3Closure.Casework
import Unification.S3Closure.Skeleton
import Unification.S3Closure.Inner

/-!
# The S³ Closure No-Go

A whole whose **record domain is S³** (3D record) admits no finite compact-type closure in the
class below; a whole whose record domain is S² (2D record) admits Zeitlin's. "2D" and "3D" name
the record domain, never the system. Text proof: `turbulence-ninefourths/docs/S3_NOGO_PROOF.md`.

**Theorem (`Unification.S3Closure.s3_no_compact_closure`).** No sequence of finite-dimensional
compact-type Lie algebras `g_N` (positive ad-invariant inner product) admits surjective
`SO(4)`-equivariant maps from the divergence-free vector fields on S³ that are consistent on every
fixed Lie word and converge in `L²`.

## Machine-checked (no proof gaps; standard Lean foundations only)

- `Characters`: `SU(2)` and `Spin(4)` characters on weight multisets; Clebsch–Gordan; `Λ²`/`S²` of
  `V_a`; `Λ²(A ⊠ B) = Λ²A ⊠ S²B ⊕ S²A ⊠ Λ²B` for all weight multisets; the parity rule for every
  `(a, b)`; uniqueness of type decompositions.
- `Casework`: the unitary, orthogonal and symplectic casework of step (d) for every
  `sl₂ ⊕ sl₂`-module, the bound `248`, and the 2D-record contrast (Zeitlin's contents are admissible
  on S² and unbounded).
- `Skeleton`: compact type (`[g,g]ᗮ = z`), equivariance of the projection, Schur, the skeleton
  `no_closure_of_bounded`, the surjectivity bound, and the main theorem.
- `Inner`: step (b), algebraic half (compact type and trivial centre give a nondegenerate Killing
  form; Lie maps into derivations factor through `ad`).

## Rests on the named input or on the text

- **Named input `KillingCartanInput`** (one structure): the content of each `[g_N, g_N]` has the
  shape allowed by the Killing–Cartan list of compact simple Lie algebras (classical on a module
  `V`, or the dimension of an exceptional algebra: 14, 52, 78, 133 or 248). Source: Humphreys
  GTM 9 §11.4 (with §14, §18); Knapp, *Lie Groups
  Beyond an Introduction*, Thm 6.11.
- **Text only:** step (a), that the `SO(4)`-finite divergence-free fields on S³ form an
  `S3RecordModel` (Peter–Weyl, Clebsch–Gordan, Hodge; cross-checked with the curl spectrum of
  Ikeda–Taniguchi 1978 and Bär 2019); the analytic half of step (b) (continuous homomorphisms of Lie
  groups are smooth).
-/
