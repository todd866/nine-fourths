# Referee note: Unruh and Pólya

| Module | Verdict |
| --- | --- |
| `Unification/Unruh.lean`, with `JACOBSON.md` §7 and the Unruh row of `BRIDGES.md` | **CORRECT-WITH-FIXES** |
| `Unification/Polya.lean`, with its row in `BRIDGES.md` | **CORRECT-WITH-FIXES** |

Read from this worktree. No second model: the task forbids external services. Every bibliographic item named below is **unverified**: this pass did not resolve a DOI or an arXiv id. No `sorry`, `admit`, or `native_decide` occurs in either Lean file. Both files end in `#print axioms` lines; those commands were not run, and there was no `lake` build.

## Unruh

`HorizonThermo.ofUnruh` fills `unruh_temp` with the quotient it just defined. `unruhTemperature ħ κ` is `ħ * κ / (2 * Real.pi)` (`Unruh.lean:345–346`). The builder sets `TU` to that value (`569`) and proves the field by `unfold unruhTemperature; rfl` (`571–573`). The field it matches is `HorizonGeometry.unruh_temp`, the equation `TU = ħ * κ / (2 * Real.pi)` (`Jacobson.lean:335`). The caller also hands in `clausius` already written with `unruhTemperature` (`Unruh.lean:552–553`). `jacobson_pointwise` substitutes `H.unruh_temp` (`Jacobson.lean:369`) and does not refer to the Gibbs theorems. The Gibbs record is the separate theorem `ofUnruh_temperature` (`Unruh.lean:578–596`). A search of the Lean sources finds `ofUnruh` only in `Unruh.lean`. `Geometry.Pencils.unruh_temp` (`Geometry.lean:665`) is still a field the coordinate chain asks the caller to supply; `flatPencils` closes it by `rw [mul_one]` (`Geometry.lean:879`).

`gibbs_iff_unruhTemperature` (`Unruh.lean:348–378`) does tie the Gibbs weights to the continuation factor `e^{-π ω/κ}`, through the squeeze rapidity. The temperature on the right-hand side is the algebra at the end of that chain. The left-hand side is `schmidtCoeffSq (tanh (squeezeRapidity ω κ) ^ 2)`. `squeezeRapidity` is `artanh (bogoliubovRatio (ω / κ))` (`209–210`). `bogoliubovRatio` is the modulus of `wedgeContinuation 1 y` (`113–114`). Line `352` rewrites that square to `rindlerBase` by `rindlerBase_eq_tanh_sq` (`227–229`). `rindlerBase` is introduced as `exp(-2 * π * ω / κ)` (`217–219`), and `rindlerBase_eq_continuation` (`221–225`) proves that this equals `bogoliubovRatio (ω / κ) ^ 2`. That modulus is `exp(-π * ω / κ)` by `bogoliubovRatio_frequency` (`122–126`) and `bogoliubovRatio_eq` (`116–119`), which is `wedgeContinuation_eq` (`98–105`), which is `neg_cpow_I` (`64–91`): `(-x)^{i y} = e^{-π y} x^{i y}` because `arg(-x) = π` (`arg_neg_real_of_pos`, `51–53`). `gibbs_iff_exponent` (`307–339`) then says those geometric weights equal `gibbsWeight` if and only if `β * ħ * ω = 2 * π * ω / κ`. Its statement does not mention `unruhTemperature`. The two directions at `354–378` turn that exponent into `1 / β = ħ * κ / (2 * π)` under `ω, κ, ħ > 0`. `temperature_unique` (`390–410`) specialises the same equivalence at `ω = κ` and puts the resulting `β` back into every positive frequency.

The arithmetic that produces the `2π` is the half-turn, then the square. `arg = π` gives modulus `e^{-π ω/κ}`. The geometric base is the square, `e^{-2 π ω/κ}`, so `β ħ ω = 2 π ω / κ` and `T = ħ κ / (2 π)`. For `(ω, κ, ħ) = (3, 3/2, 1)` the exponent route and the quotient both give `0.238732414637843` (absolute difference `2.8×10^{-17}`). For `(1/5, 4, 7/10)` both give `0.445633840657307` (difference `5.6×10^{-17}`). The docstring records that the lower edge `arg = -π` would give `e^{+π y}` (`62–63`). At `y = 1` that edge is `23.1407` and the upper edge is `0.0432139`.

That `2π` is the same denominator as the rest of the thermal modules. `couplingConstant = 2 * π / (ħ * η)` (`Jacobson.lean:277`) is what remains after `κ` cancels against `T = ħ κ / (2 π)`. `knTemp = ħ * κ / (2 * π * c * k_B)` (`KerrNewman.lean:133–134`). `gibbonsHawkingTemp = ħ * H / (2 * π * k_B)` (`Cosmology.lean:584–585`). `hawkingTemp = ħ * c^3 / (8 * π * G * M * k_B)` (`BlackHole.lean:795–796`) agrees with `ħ * κ / (2 * π * c * k_B)` at Schwarzschild surface gravity `κ = c^4 / (4 G M)`: with `G = c = ħ = k_B = M = 1`, both expressions equal `1/(8π) = 0.039788735772973836`. The period-1 Fourier convention sits in the convex-integration files (phase `e^{2π i ξ·x}` on a torus of length 1, against `e^{i k·x}` on a torus of length `2π`). `Unruh.lean` uses `Real.pi` from `Complex.arg`.

What the proofs actually take:

- `k_B = 1` is written into `gibbsWeight` as the exponent `-β * ħ * ω` (`302–303`), and the comments say so (`30`, `301`, `341`). `Chain.horizonBath` sets the bath constant `k := 1` (`Chain.lean:150`). `ThermalBath.kT` is `k * T` (`Landauer.lean:391`), so the horizon bath energy is `TU` itself.
- `κ > 0` is a hypothesis of the rapidity and of the Gibbs theorems (`128`, `212`, `348`) and a field of `ofUnruh` (`547`).
- `c = 1` is the unit already stated for `newtonG` (`Jacobson.lean:279–280`). `knTemp` still carries a factor `c`.

The sentence that the Minkowski vacuum is annihilated by the Unruh-combination operators (`Unruh.lean:33–38`, `JACOBSON.md:209`, `BRIDGES.md:26`) is the intended reading of the comment on `bogoliubovRatio` (`110–112`). The Gibbs theorems quantify over `squeezeRapidity` and `gibbsWeight`. Bisognano–Wichmann is named in that sentence; the file has no definition and no field for it. `bogoliubov_solved` (`246–287`) proves `cosh² r - sinh² r = 1` and `sinh r / cosh r = e^{-π ω/κ}` for `r = squeezeRapidity`. The positive branch `α = cosh r`, `β = sinh r` is the comment at `243–245`. The exponent `y = ω / κ` is the argument of `bogoliubovRatio_frequency` (`122–126`). The sheet is Mathlib's range `arg ∈ (-π, π]` (`47–50`). A Klein–Gordon norm of a mode is not in the file. Those readings are what the one sentence is carrying.

The entanglement block (`413–527`) is the geometric-series identity `S = (n̄ + 1) log(n̄ + 1) - n̄ log n̄` for `n̄ = q / (1 - q)`. `ofUnruh` reads `unruhTemperature`, the flux, the area and the Clausius equation. `η` remains an input of `HorizonThermo`.

### Fixes

1. `JACOBSON.md:9`, the status cell at `:24`, and `:207`; `BRIDGES.md:7` and the Unruh row at `:26`. State that `unruh_temp` inside `ofUnruh` is the quotient, closed by `rfl`, and that the Gibbs characterisation is `gibbs_iff_unruhTemperature` together with `ofUnruh_temperature`. `Geometry.Pencils.unruh_temp` is still caller-supplied. The move from (b) to (a), and the count 16 (a) / 11 (b) / 4 (c) on line 7, describe a discharge `jacobson_pointwise` does not consume.
2. `Unruh.lean:33–38` and `:110–112`; `JACOBSON.md:209`; `BRIDGES.md:26`. The proved chain starts at the complex power. The Bogoliubov reading (the modulus equals `|β/α|`, the reduced state is `squeezeAmplitude` on the positive branch, the mode is the pure power with exponent `ω/κ`) needs to be a field the Gibbs theorem assumes, or the physical temperature stays (b).
3. The same sentences should keep the conventions the file already states, separated from that field: `k_B = 1`, `κ > 0`, and the upper edge `arg = π`. Describe the `2π` as the square of that branch value, the denominator shared with `couplingConstant`, `hawkingTemp`, `knTemp` and `gibbonsHawkingTemp`.

## Pólya

`RenewalRecurrence` (`Polya.lean:1130–1134`) is the only structure in the file, and it is inhabited for every `d`. Take `expectedVisits` to be `∑' n, ENNReal.ofReal (returnProb d n)` and `returnsSurely` to be the proposition that this sum equals `⊤`, with both proofs `rfl`. The two equations then force `returnsSurely` to have the truth value of divergence of that series. The fields are an `ENNReal`, a `Prop`, and those two equations. `walkingMark_revisits_iff` (`1139–1142`) rewrites them through `tsum_ofReal_eq_top_iff` (`1115–1122`) into `not_summable_returnProb_iff` (`1092`). A downstream theorem quantified over `(R : RenewalRecurrence d)` holds for this inhabitant exactly when the series criterion holds.

`returnProbEven_two` (`328–340`) is honest. The statement is `returnProbEven 2 n = oneDimReturn n ^ 2` for every `n`, with no further hypothesis. `returnProbEven` for `d > 0` is `returnCount d n / (2d)^{2n}` (`231–232`). `returnTerm_eq` (`198–218`) shows the natural-number division in `returnCount` (`195–196`) is exact, and `returnProbEven_eq` (`240–257`) is that count. For `d = 2`, `sum_multinomial_sq_two` (`283–326`) bijects compositions `(i, n - i)` with `∑_{i=0}^{n} (n.choose i)^2` and closes by `sum_range_choose_sq` (`326`), the identity `∑_{i < n+1} (n.choose i)^2 = (2n).choose n`. That identity is the equal-upper-index case of Vandermonde, which is what the docstring says (`33–35`). Direct enumeration for `n = 0,…,7` matches `returnProbEven 1 n = C(2n, n) / 4^n` and `returnProbEven 2 n = (C(2n, n) / 4^n)^2`, residuals under `10^{-12}`. The diagonal change of coordinates `(x+y, x-y)` sends the four steps to the four sign pairs `(±1, ±1)` with equal weight, so the same square is the product of two independent one-dimensional return probabilities at time `2n`. The Lean proof is the binomial count. For `d = 3`, `n = 1`, the count is `6/36 = 1/6`, one reversing step out of six.

`summable_returnProbEven_of_ge_three` (`1030–1084`) assumes `3 ≤ d` and nothing else. `returnProbEven_le` (`975–1011`) bounds every composition by one of three majorants: an empty axis, at most `(d - 1)^n` (`multinomial_le_of_zero`, `670–688`); a positive axis at most `n/(2d)`, at most `unbalancedBase d ^ n` (`714–766`); a tuple with every coordinate at least `n/(2d)`, at most `balancedFactor d * d^n / n^{(d-1)/2}` (`806–913`). The balanced piece is Stirling's bound on `n!` and on each `k_i!`, then Jensen for `x log x` (`prod_pow_ge_mean`, `768–804`) on the equal weights `1/d`. Re-deriving the closed form gives `e (d/π)^{d/2} d^n / n^{(d-1)/2}`, which is `balancedFactor` (`369–370`): the `(2d)^{d/2} / (2π)^{d/2}` from the coordinate floor `n/(2d)` cancels to `(d/π)^{d/2}`, and `√n` in the numerator moves the power from `n^{d/2}` to `n^{(d-1)/2}`. Multiplied by `oneDimReturn n ~ (π n)^{-1/2}` (`137–162`) the general term is order `n^{-d/2}`. `summable_nat_rpow` applies once `-d/2 < -1`, which is `d > 2` (`1054–1062`). `oneDimReturn ≤ 1` (`69–72`), which is `centralBinom n ≤ 4^n`, turns the two geometric pieces into ratios strictly below 1 (`unbalancedBase_lt_self`, `419–522`). The comparison is a proved majorant.

Samples of that majorant, from enumerating the compositions: `returnProbEven_le` holds for `d ∈ {3, 4}` and `n = 1,…,7`. The bound sits between `12.4×` and `19.2×` the value at `d = 3`, and between `24.5×` and `61.1×` at `d = 4`. `unbalancedBase(d) < d` for every `d` from 3 through 11 (`unbalancedBase(3) = 2.837`). `oneDimReturn(n) * √(π n)` is `0.987583` at `n = 10`, `0.993770` at `n = 20`, and `0.997503` at `n = 50`. Partial sums of `returnProbEven d` through `N` terms: `d = 1`, `6.155` at `N = 30` and `8.722` at `N = 60`; `d = 2`, `2.146` and `2.368`; `d = 3`, `1.431` and `1.456`; `d = 4`, `1.233` and `1.236`. Odd times are the `else 0` branch of `returnProb` (`345–346`); the comment states the bipartite reason (`342–344`). `returnProbEven_two` and the `d ≥ 3` theorem quantify over the even count and over `3 ≤ d`.

The wording past the theorem is at `47–50` and again at `1136–1138`: `d` is the dimension of the record domain the mark walks on, and `walkingMark_revisits_iff` says the mark revisits its sites and therefore overwrites them, for infinitely many times, if and only if that dimension is at most 2. The statement is `R.returnsSurely ↔ d ≤ 2`. The series under the sum is the origin count `returnCount` (`193–196`). The structure's own comment (`1124–1129`) says "returns with probability 1". The theorem comment says "infinitely many times" and "overwrites". `BRIDGES.md:60` repeats the record-domain sentence. The parameter `d` in the theorems is the `Fin d` of the axis counts, including the explicit point branch `d = 0` (`231–232`, `346`, and the `d = 0` arm of `not_summable_returnProb_iff` at `1099–1102`).

### Fixes

1. `Polya.lean:40–45` and `:1130–1142`. Define a walk, an expectation of the number of visits, and an event of returning, as data that can be written down without mentioning `returnProb`. Let `expectedVisits_eq` and `returnsSurely_iff` be properties of those data. The inhabitant above shows the present fields do not constrain the series criterion.
2. `Polya.lean:47–50` and `:1136–1138`, and `BRIDGES.md:60`. State `d` as the dimension in `returnProb d`, the number of axes in the origin count. The overwrite clause, the plural "sites", and "infinitely many times" go beyond `R.returnsSurely ↔ d ≤ 2`.

## Checks

Grep of `Unruh.lean` and `Polya.lean` for `sorry`, `admit`, and `native_decide`: no matches.

Python enumeration, local, no network:

- Principal branch: `|(-x)^{i y} / x^{i y} - e^{-π y}|` is `8.0×10^{-19}` at `y = 0.3`, `1.2×10^{-18}` at `y = 1`, `5.4×10^{-20}` at `y = 2.5` (`x = 1.7`).
- Temperature algebra: the two sample triples above. Absolute differences `2.8×10^{-17}` and `5.6×10^{-17}`.
- Schwarzschild match of `ħ κ / (2π c k_B)` with `hawkingTemp`: difference `0` at unit constants.
- Pólya counts for `n = 0,…,7`: one-dimensional return equals `C(2n, n)/4^n`, two-dimensional return equals its square, residuals under `10^{-12}`. Three-dimensional `n = 1` equals `1/6`.
- Majorant inequalities and partial sums: the figures in the Pólya section. All comparison tests passed.

## Assumptions

The merged Lean is assumed to typecheck. The numeric checks test closed forms and sampled inequalities. They do not replay every `field` step in `multinomial_le_balanced` (`885–903`) or in `gibbs_iff_unruhTemperature` (`354–378`). `sum_range_choose_sq` is read as `∑_{i < n+1} (n.choose i)^2 = (2n).choose n`; the `n ≤ 7` enumeration checks the conclusion of `returnProbEven_two` either way.

`JACOBSON.md:13` says Lean `v4.34.1` checked the theorems, with no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. This pass did not run that check.

Unruh 1976, Bisognano–Wichmann 1975 and 1976, Jacobson 1995, Hawking 1975, Gibbons–Hawking 1977, Pólya 1921, and Feller, *An Introduction to Probability Theory and Its Applications*, Volume I, Chapter XIII, are **unverified** here.
