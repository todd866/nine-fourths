# games

Exact rational and verified floating-point Rust implementation of the merged
Lean 4 game-theory specifications in [Core], [Replicator], [RockPaperScissors],
and [GameChoice]. Players throughout are individuals. The crate bundles checked
rational arithmetic and JSON serialization with no third-party Rust dependencies.

## Modules

- `core` ([Core]): mixed strategies on the finite simplex, bilinear and
  pure-action payoffs, best-response support checks, 2×2 bimatrix Nash
  equilibria, and exact rational zero-sum minimax saddle points (via shifted
  primal-dual simplex with Bland's anti-cycling rule and exact saddle
  certificate verification).
- `replicator` ([Replicator]): continuous-time replicator vector field, exact
  rational discrete Maynard Smith replicator updates, Baum–Eagon fitness-KL
  verification for doubly symmetric positive games, exact interior ESS testing
  via Sylvester's criterion on the tangent subspace, RK4 continuous trajectory
  integration tracking `D_KL(x* ‖ x(t))` in `f64` nats, and finite exact
  potential games with deterministic improving steps and the `|image(-Φ)| - 1`
  pure-Nash entrance bound.
- `rps` ([RockPaperScissors]): parametrized cyclic Rock–Paper–Scissors
  `cyclicRPS t a b`, KL regime classification by the sign of `2t - (a - b)`
  (`convergent_ess`, `zero_sum_conserved`, `divergent_boundary`), exact payoff
  gap and KL-derivative identities, and RK4 trajectories tracking `D_KL`,
  squared distance from `(1/3, 1/3, 1/3)`, and the conserved product `x₀ x₁ x₂`.
- `game_choice` ([GameChoice]): individual exit-bounded extraction caps and
  sharp max-take allocations, exact enclosure gains (`lostOutsideValue`),
  seasonal switching with per-individual transition cost thresholds, and
  single-season institutional regime observation.

## CLI

From this directory, run `cargo run --offline -- <command>` or invoke the built
`games` executable. Every successful command emits one JSON object on stdout
with exact rationals encoded as `{"num": ..., "den": ...}`.

| Command | Result |
|---|---|
| `games nash bimatrix <u1> <u2>` | Canonical and complete 2×2 Nash equilibria with exact payoffs. |
| `games nash zerosum <matrix>` | Exact minimax value `v` and saddle-point strategies `(row, col)` for any finite `m × n` zero-sum game. |
| `games nash eval <u1> <u2> <p> <q>` | Expected payoffs, pure-action payoffs, and best-response / Nash flags. |
| `games replicator discrete <matrix> <x0> [steps]` | Exact rational discrete replicator orbit and Baum–Eagon checks (when doubly symmetric). |
| `games replicator ess <matrix> <x_star> <x0> [dt] [steps]` | Interior ESS test and RK4 trajectory with `kl_div` and exact `kl_deriv`. |
| `games replicator potential <u1> <u2> <phi> <row,col>` | Exact potential verification, `|image(-Φ)| - 1` step bound, and improving-step orbit to pure Nash. |
| `games rps <tie> [win] [loss] [x0] [dt] [steps]` | KL regime classification, center payoff, derivative coefficient, and RK4 trajectory. |
| `games exit cap <leader> <surplus> <outside> [payoffs]` | Exit cap `attainable_extraction`, sharp `max_take_allocation`, and optional IR/budget checks. |
| `games exit enclosure <leader> <surplus> <before> <after>` | Extraction before/after, exact `enclosure_gain`, strict-weakening flag, and complete-enclosure capture. |
| `games exit seasonal <de,dh,ae,ah[;...]> <cost>` | Annual payoffs for fixed rules vs. seasonal switching and exact switching-cost thresholds. |

## Verification

Run `scripts/check-all.sh` with the Lean project cache available and Python
with NumPy installed (`PYTHON_BIN` overrides the interpreter). The script:

1. Checks `cargo fmt --check` and `cargo clippy --all-targets -- -D warnings`.
2. Verifies zero `unwrap()` / `expect()` calls in `src/`.
3. Runs the separate Lean golden export `scripts/export_lean_goldens.lean`
   against the unmodified Lean specification modules and compares its output
   byte-for-byte with `tests/golden/lean_games_ref.json`.
4. Runs `cargo test --offline -p games`, checking every rational golden vector
   bit-for-bit and every Lean-proved KL divergence golden vector within
   `1e-12` (the Lean proofs establish rational error `≤ 1e-15`).
5. Runs `scripts/cross_check_python.py` against the built `games` binary; the
   measured errors are recorded in [CROSS_CHECK_REPORT.md](CROSS_CHECK_REPORT.md).

## Epistemic Status

**CONJECTURE.** Any physical, ecological, anthropological, or historical
identification of these models—including side-blotched lizard morph cycles,
colicinogenic *E. coli* communities, environmental circumscription, or
prehistoric seasonal political switching—lies beyond the proved conditional
mathematics implemented here and carries `CONJECTURE` / underdetermined status
as documented in [RockPaperScissors] and [GameChoice].

[Core]: ../../lean/mathlib/Games/Core.lean
[Replicator]: ../../lean/mathlib/Games/Replicator.lean
[RockPaperScissors]: ../../lean/mathlib/Games/RockPaperScissors.lean
[GameChoice]: ../../lean/mathlib/Unification/Engine/GameChoice.lean
