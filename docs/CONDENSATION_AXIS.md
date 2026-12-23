# The condensation axis of the prime system

`Unification/CondensationAxis.lean` states as theorems what the author's account of the folds says about the prime system ([ONTOLOGY.md](ONTOLOGY.md), "The folds", points 2 to 4): the first fold is the first axis of condensation, the primes are the second fold, and the product over primes holds only on the cold side.

Three statuses are kept apart on this page. A **theorem** is proved in Lean with no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. A **named hypothesis** enters a statement as an explicit premise and is not proved in this module; the only one here is Mathlib's `RiemannHypothesis`, which is proved in Lean elsewhere (Alpöge's proof in its grh-lean and community editions, and OpenAI family 384; see [EXTERNAL_RESULTS.md](EXTERNAL_RESULTS.md)), and lean/mathlib/Bridges/RH shows how to discharge such a premise from it. A **reading** is the programme's interpretation of a theorem; it is not proved and is not an objection. Results from the literature that are not formalised are marked **cited**.

## The system

The prime system has a level `log n` for every `n ≥ 1`. The level of `n` is the sum of the prime levels `log p`, each counted `v_p(n)` times (`Primes.gasEnergy_factorization`). The partition function is `Z(β) = Σ n^{-β}`. At a complex point `s = β + i t` the real coordinate `β` weights each level by `e^{-β log n}`, and the imaginary coordinate `t` turns its phase by `e^{-i t log n}`. The parameter `t` is a label along the reversible history of the prime oscillators (`TimeInfiniteD.primeFlow`), not a time.

## Theorems

### 1. The partition function

| Theorem | Statement |
| --- | --- |
| `partition_summable_iff` | `Σ_{n ≥ 1} e^{-β log n}` converges exactly when `β > 1` (every real `β`). |
| `partition_eq_zeta` | For `β > 1` it equals `ζ(β)`. |
| `partition_residue` | `(β − 1) Z(β) → 1` as `β → 1⁺`. |
| `partition_tendsto_atTop` | `Z(β) → ∞` as `β → 1⁺`: `β = 1` is a limiting temperature. |
| `zeta_weight_rotation` | For `β > 1`, `ζ(β + i t) = Σ_n e^{-β log n} · e^{-i t log n}`. |
| `phase_factorisation` | On the phase circle, `t log n = Σ_p v_p(n) · primeFlow t p`: the phase of level `n` is the integer combination of prime phases given by the factorisation of `n` (a combination tone, `CombinationTones`). |
| `rotation_factorisation` | The same for the complex factor: `e^{-i t log n} = Π_p (e^{-i t log p})^{v_p(n)}`. |

### 2. Factorisation holds exactly on the cold side

One prime oscillator has occupation numbers `k = 0, 1, 2, …` with weights `e^{-β k log p}`. Its partition function is a geometric series.

| Theorem | Statement |
| --- | --- |
| `mode_summable_iff` | One prime oscillator has a convergent partition function exactly when `β > 0`; it is then `(1 − p^{-β})⁻¹` (`Primes.modePartition_eq`). |
| `partial_products_unbounded` | For `0 < β ≤ 1` the partial products `Π_{p ∈ S} (1 − p^{-β})⁻¹` over finite sets of primes are unbounded (from `Σ 1/p = ∞`, `Nat.Primes.not_summable_one_div`). |
| `euler_multipliable_iff` | For `β > 0`, the product over all primes converges exactly when `β > 1`. |
| `cold_split` | For `β > 1` the product converges to `Z(β)`, and `Z(β) = ζ(β)`. |
| `splits_iff` | For every real `β`: every prime oscillator has a convergent partition function **and** their product over all primes converges, exactly when `β > 1`. |

`splits_iff` is the statement asked for: the whole splits into independent prime oscillators, each a geometric series over occupation numbers, if and only if `β > 1`. For `β ≤ 0` the single oscillators already fail; for `0 < β ≤ 1` each oscillator is fine and the product over primes fails.

### 3. The mirror of the measurement axis

| Theorem | Statement |
| --- | --- |
| `mirror_completed` | `Λ(1 − s) = Λ(s)` for the completed zeta function (Mathlib's `completedRiemannZeta_one_sub`). |
| `mirror_thermal` | The mirror acts on the thermal coordinate as `β ↦ 1 − β`. |
| `mirror_fixed_iff` | `1 − β = β` exactly when `β = 1/2`. |
| `zero_mirror` | A zero `ρ` with `0 < Re ρ < 1` has a mirror zero at `1 − ρ`. |
| `zero_reflect` | It also has a zero at `1 − ρ̄`, with the same resonance coordinate `Im` and thermal coordinate `1 − Re ρ`. |
| `zero_hot` | Every zero of `ζ` has `Re ρ < 1`. |
| `nontrivial_zero_strip` | Every zero other than `−2, −4, …` has `0 < Re ρ < 1`. |
| `nontrivial_zero_no_split` | At the thermal coordinate `Re ρ` of every nontrivial zero, the product over primes does not converge. |

`nontrivial_zero_strip` and `nontrivial_zero_no_split` need no hypothesis: every nontrivial zero lies on the hot side, at a value of `β` where the whole does not split into prime oscillators.

**Named hypothesis.** `rh_zero_on_mirror_line (hRH : RiemannHypothesis)`: if Mathlib's `RiemannHypothesis` holds, every nontrivial zero has `Re ρ = 1/2`, the fixed point of the thermal mirror, and the product over primes diverges there. The Riemann hypothesis is not proved or assumed anywhere else in this module; the theorem takes it as a premise, which the machine-checked proofs of RH discharge ([EXTERNAL_RESULTS.md](EXTERNAL_RESULTS.md)).

### 4. Equilibrium on the levels

`IsGibbs β P` says `P` is a normalised distribution on the levels with weights in the ratio `n^{-β}` (`P m · m^β = P n · n^β`).

| Theorem | Statement |
| --- | --- |
| `gibbs_exists_iff` | A normalised Gibbs distribution on the levels exists exactly when `β > 1`. |
| `gibbs_eq`, `gibbs_unique` | It is `P(n) = n^{-β}/ζ(β)`, and it is unique. |
| `gibbs_divisible` | Under it, the levels divisible by `d` carry total weight `d^{-β}`. |
| `gibbs_independent` | For coprime `d`, `e`, "both divide" has weight equal to the product of the weights of "`d` divides" and "`e` divides". For `d = p^a`, `e = q^b` with `p ≠ q` the joint tail of the two exponents factorises: the two prime oscillators are independent under the cold-side state. |
| `gibbs_dyadic`, `gibbsTail` | The weights of "`2^k` divides" are `(2^{-β})^k`. They form a `CriticalClockSectors.KMSTail β`: the cold-side Gibbs state satisfies the tail law that `CriticalClockSectors` takes as its input. |

**Cited** (Bost and Connes, *Hecke algebras, type III factors and phase transitions with spontaneous symmetry breaking in number theory*, Selecta Math. 1 (1995) 411–457). The `C*`-dynamical system whose partition function is `ζ(β)` has, for `0 < β ≤ 1`, exactly one KMS state, and it is not of Gibbs type. For `β > 1` the extremal KMS states are the Gibbs states `Tr(π_χ(·) e^{-βH})/ζ(β)` twisted by the symmetry group `Ẑ*`, which acts freely and transitively on them: many distinct states. Of this, the Lean file proves only the type-I part on the levels: a normalisable Gibbs state exists exactly for `β > 1` and is unique as a distribution on the levels. The uniqueness of the hot-side KMS state and the `Ẑ*` multiplicity on the cold side are not formalised; the library has no model of the Bost–Connes algebra itself.

## Readings

These interpret the theorems. They are the programme's statements and are not proved.

1. **The first fold is the first axis of condensation.** `β` is the measurement axis: it weights levels, and the mirror `β ↦ 1 − β` acts on it. `t` is the resonance axis: it turns phases along the reversible history of the prime oscillators, and by `phase_factorisation` the phase it gives each level is a combination tone of the prime phases.
2. **The primes are the second fold.** By `splits_iff`, separate prime oscillators exist as factors of the whole exactly where `β > 1`. By `nontrivial_zero_strip` and `nontrivial_zero_no_split`, the zeros lie where they do not exist. Zeros and primes describe one object from either side of `β = 1`.
3. **Durability.** The region where the product over primes converges (`β > 1`) is the region where Bost–Connes find the symmetry broken. This page proves the first half and cites the second; that the two regions coincide is the cited theorem.
4. **The hot-side resonances.** Under the named hypothesis, the resonances of the hot side sit on the one line the mirror fixes.

## The fold as the record's own temperature

[`RegistrationHeat/FoldThermo.lean`](https://github.com/todd866/nine-fourths/blob/before-slimming-2-2026-12-23/lean/mathlib/Unification/RegistrationHeat/FoldThermo.lean) ([log](https://github.com/todd866/nine-fourths/blob/before-slimming-2-2026-12-23/docs/archive/REGISTRATION_HEAT_LOG.md) §Y) proves readings 1 and 2 on a finite cut (primes of a finite set, occupations truncated). It left this library on 23 December 2026 and is in the [workshop](https://github.com/todd866/workshop). The cut's state at `β` is the Gibbs state of `H = Σ N_p log p`, with the truncated Euler product as partition function (`partition_cut`, `cpartition_cut`; each term `CondensationAxis.occupation` times a power of `PrimeOrbitStates.rotation`, `cweight_mode`). Its own modular flow is the oscillators' reversible flow at rate `β`, and its KMS period in the oscillators' parameter is exactly `β` (`recordFlow_gibbs`, `kms_period_iff`): the measurement axis is the imaginary period of the resonance axis, and `s = β + it` is one variable (`fold_mul_flow`). On a finite cut the state is a product over primes at every `β` (`prob_cut`); the second fold is a statement about the limit of cuts, and `groundWeight_bounded_iff` shows the cuts' weights stay bounded below exactly for `β > 1`, which `fold_is_temperature` joins to `splits_iff`. The same file proves that information (entropy deficit from the unfolded state `β = 0`) is `β` times the energy locked, less a relative entropy (`info_eq_locked`), and that without a fold there is no difference (`info_eq_zero_iff`).

## What is not claimed

- The Riemann hypothesis is not proved in this module, and no theorem here depends on it except `rh_zero_on_mirror_line`, which takes it as a premise. RH itself is proved in Lean on Mathlib's statement ([EXTERNAL_RESULTS.md](EXTERNAL_RESULTS.md)).
- No Lean statement is made about KMS states of the Bost–Connes algebra.
- `partial_products_unbounded` and `euler_multipliable_iff` are about the real thermal coordinate (absolute convergence). Convergence of the complex product on the line `Re s = 1` is not addressed.

## Next steps

- Formalise the finite Bost–Connes-type model: the Hecke algebra over a finite set of primes, its KMS states, and the count of extremal states on either side of `β = 1`.
- Link `gibbs_independent` to `Folds.finite_fold_recurs`. (The cold-side state as the product over a finite cut, and the limit over cuts of its ground weight, are in [`FoldThermo`](https://github.com/todd866/nine-fourths/blob/before-slimming-2-2026-12-23/lean/mathlib/Unification/RegistrationHeat/FoldThermo.lean), in the workshop: `prob_cut`, `groundWeight_bounded_iff`.)
- State `ζ(β) < 0` for `0 < β < 1` (the whole has a value on the hot side with no partition-function reading), if Mathlib gains it.
