# What measurement is, as matrix math

Reading: Ian Todd, 4 Dec 2026, "Which tells you something about what measurement *is* in
terms of high and variably dimensional matrix math". Formalised in
`lean/mathlib/Unification/MeasurementCentre.lean` (Lean 4, pinned Mathlib,
`#print axioms` gives only `propext`, `Classical.choice`, `Quot.sound`).

Everything below is finite-dimensional except section 3. The geometric mode of section 3 is
not: for `0 < q < 1` every weight `(1 - q) qⁿ` is strictly positive over all `n : ℕ`
(`Unruh.schmidt_pos`), its entropy is a series, and its effective dimension is above `1`
(`effectiveDim_gt_one`). Only that effective dimension is compared with a finite record
space. The whole is high- or infinite-dimensional and is not claimed to be captured. Below,
"Lean" marks a proved statement and "reading" marks the physical identification the proof
is attached to.

## 1. A cut is a partial trace; the record is the centre

Reading, none of it proved: a cut is a partial trace. The record is the spectrum of the
reduced density matrix, and the size of the record is its rank, or effective dimension `e^S`.
Measuring forces block-diagonal form, so the record says only which block. No theorem derives
any of this. Every theorem takes the blocks as given, as a labelling `blk` of a finite set of
outcomes, and speaks about a spectrum already sorted into them.

Lean. For a finite spectrum `d` and a labelling `blk` of outcomes into blocks:
`S(d) = H(p) + Σ_k p_k S_k`, where `p_k` is the weight of block `k` and `S_k` the entropy of
the spectrum conditioned on landing in that block (`shannonEntropy_eq_blockProb_add_inner`).
Blocks of weight zero contribute nothing. The same split holds for the von Neumann entropy
of the diagonal density matrix carrying that spectrum (`Sᵥₙ_eq_blockProb_add_inner`). That
matrix is built from the spectrum, so the second theorem adds the matrix vocabulary and
nothing else: it does not show that a measurement produces a block-diagonal state.

The identity is the classical Shannon chain rule for a finite alphabet. Casini, Huerta and
Rosabal, "Remarks on entanglement entropy for gauge fields", arXiv:1312.1183 (2013), and
Donnelly and Wall, "Entanglement entropy of electromagnetic edge modes", arXiv:1412.1895
(2014; Phys. Rev. Lett. 114, 111603, 2015), treat entanglement entropy for gauge theories.
They do not state this classical identity, and no result of theirs is formalised here. Both
arXiv identifiers were resolved on 4 Dec 2026 and the titles and authors read back; their
abstracts were read the same day and do not describe a splitting of the entropy.

Neither term is the whole record. For the uniform spectrum on a two-level space with
`|κ|, |η| ≥ 2`, the centre carries `log |κ|`, the inside of the blocks carries `log |η|`,
both are positive, and both are strictly below the total (`two_level_split`).

Not formalised: the general block-diagonal Hermitian matrix. The Lean statement is at the
level of the spectrum, plus the diagonal (classical) density matrix.

## 2. The centre is what the Second Law charges from below

Lean. Erasing the block register to a blank delivers at least `k_B T ln 2 · H(p) / ln 2`
(`centre_erasure_heat_ge`). Erasing the full spectrum to a point delivers at least
`k_B T (H(p) + Σ_k p_k S_k)` (`whole_erasure_heat_ge`). Both are lower bounds; no theorem
says what either erasure costs.

The Second Law alone is compatible with a reset of the record whose heat is exactly
`k_B T H(p)`, and with one whose heat is `k_B T H(p) + ε` for any `ε ≥ 0`
(`centre_erasure_heat_sufficient`, `centre_erasure_heat_not_forced`). So `k_B T H(p)` is all
that the Second Law forces on a process that erases only the record. The witnesses set their
`heat` field to those values and check the Clausius inequality; no physical reset is
constructed, and this is no upper bound on the heat of a real one.

The difference between the two lower bounds is exactly `k_B T Σ_k p_k S_k`, strictly
positive in the two-level spectrum (`uncharged_inner`). It is a gap between bounds. The
within-block entropy enters the lower bound only when the inside of the blocks is erased too.

## 3. The record dimension varies with frequency

Lean. For the geometric Schmidt weights `(1 - q) qⁿ` of `Unification/Unruh.lean`, set
`effectiveDim q := e^{S(q)}`. On `(0, 1)` it is strictly increasing in `q`
(`effectiveDim_strictMonoOn`, from `S'(q) = -log q / (1 - q)²`), it tends to `1` as
`q → 0⁺` and to `+∞` as `q → 1⁻`. It is strictly above `1` at every `q ∈ (0, 1)`
(`effectiveDim_gt_one`). It sits within a factor `e` of `1 / (1 - q)`:
`1 / (1 - q) ≤ e^S ≤ e / (1 - q)`, and `1 / (1 - q)` is the Bose occupation plus one.

With `q = e^{-ħω/T}` at a fixed cut temperature `T` (`k_B = 1`): this is Unruh's base at the
Unruh temperature, `e^{-ħω/T_U} = e^{-2πω/κ}` (`modeBase_eq_rindlerBase`). The record
dimension is strictly decreasing in `ω` (`effectiveDim_modeBase_strictAntiOn`), tends to `1`
as `ω → ∞`, and is unbounded as `ω → 0⁺`. Large `ω` is high angular frequency and short
wavelength; small `ω` is low frequency and long wavelength. The occupation is
`n̄ = 1 / (e^{ħω/T} - 1)`.

At any `ω > 0` the effective dimension is strictly above `T / (ħω)`
(`effectiveDim_modeBase_bounds`), and
`T / (ħω) < n̄ + 1 ≤ e^S ≤ e (n̄ + 1)` with `n̄ + 1 = 1 / (1 - e^{-ħω/T})`
(`effectiveDim_exp_neg_bounds`). The occupation plus one is strictly larger than
`T / (ħω)`; they are not the same number.

"Dimension tends to `1`" is a statement about a limit. For every finite `ω` the mode has all
its weights positive and effective dimension above `1`. No state is shown to be pure.

Not formalised: the sharp statement `e^S ~ e · T / (ħω)`. What is proved is the two-sided
window above.

Reading. Gravity caps the log-rank per area at `A / (4 ħ G)`, and the event horizon
saturates it. Lean: a record space of at most `e^c` states carries no entropy above `c`
(`shannonEntropy_le_of_card_le_exp`). The cap is reached only when the space has exactly
`e^c` states: the uniform spectrum on a space `α` reaches `log |α|` (Landauer's
`shannonEntropy_uniform`), which equals `c` when `|α| = e^c` and is below `c` otherwise
(`maximallyMixedState_entropy_eq_exp` for `n = e^c`). The cap itself is an input here;
`GravityRecord.lean` is not merged and nothing depends on it.

## 4. Codes form from collisions

Lean. For a record map `f` from `N` whole-states onto an alphabet of `m` letters, the
blocks are the fibres of `f`. The number of collisions (ordered pairs of distinct states
with the same record) is `Σ_k n_k (n_k - 1)` for the fibre sizes `n_k`
(`collisionCount_eq`), hence at least `N² / m - N` (`collisionCount_ge`, Cauchy–Schwarz).
An alphabet strictly smaller than the whole forces a collision
(`collisionCount_pos_of_card_lt_card`). The record entropy is at most `log m` (Landauer's
`shannonEntropy_le_log_card`) with equality exactly for the uniform record
(`shannonEntropy_eq_log_card_iff_uniform`). For a uniform whole,
`log N = H(record) + Σ_k (n_k / N) log n_k` (`uniform_split`).

## Down to 0×0

Reading: Ian Todd, 4 Dec 2026, 17:49, "a black hole measures down to the unit matrix,
0x0". The physics inputs are Hawking evaporation (the horizon shrinks), no-hair (the
exterior depends on mass, charge and angular momentum only), and unitary invariance of the
record state. None is proved here; all three are named as inputs. No theorem connects them:
nothing here derives the unitary invariance from the coupling to every observable or from
no-hair.

Lean facts, complex `n × n` matrices:

- A matrix that commutes with every matrix is a scalar multiple of `1`
  (`eq_smul_one_of_commute_all`), and it is enough that it commutes with every Hermitian
  matrix (`eq_smul_one_of_commute_all_isHermitian`). The brief asked for Mathlib's
  `mem_range_scalar_of_commute`; that name was not found at the pin, so the proof is
  written out with matrix units.
- The only matrix fixed by every unitary conjugation is a scalar multiple of `1`
  (`eq_smul_one_of_unitary_invariant`). A density matrix fixed that way is therefore the
  maximally mixed state `(1/n) • 1` (`unitary_invariant_eq_maximallyMixed`). That is all the
  theorem says. Reading: the outside record of a cut is one number, `n`, no-hair in matrix
  form. The reading holds where the state is unitary-invariant, and nothing here shows a
  black hole's is. Commuting with everything (the first bullet) is a different hypothesis
  and does not give this one. With `n = e^{c}` states the entropy is `c`
  (`maximallyMixedState_entropy_eq_exp`); `c = A / (4 ħ G)` is the reading.
- The entropy of the maximally mixed state is `log n`, strictly smaller in the smaller
  dimension (`maximallyMixedState_entropy_strictMono`). Reading: a shrinking record space
  carries less entropy. At `n = 1` the state is the unit matrix, pure: idempotent, purity
  `1`, entropy `0` (`maximallyMixedState_one_pure`).
- The `0 × 0` endpoint (`Fin 0`): `1 = 0`, `det 1 = 1`, every trace is `0`, and no matrix
  of trace one exists (`one_eq_zero_fin_zero`, `det_one_fin_zero`, `trace_fin_zero`,
  `not_exists_densityMatrix_fin_zero`). The record space has ceased to exist. This is not a
  final state.
- Pólya: in the zero-dimensional record `Unification.Polya.returnProb 0` is the constant
  series `1` (`returnProb_zero_dim`). The theorem only unfolds the convention
  `if d = 0 then 1` in `Polya.returnProb`. It is no independent evidence about the empty
  matrix, and no claim rests on it.
