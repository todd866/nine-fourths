# Working together

## Before editing

1. Look for your file or theorem in the [open work claims](https://github.com/todd866/nine-fourths/issues?q=is%3Aissue%20is%3Aopen%20%22%5Bwork%5D%22%20in%3Atitle) and [open PRs](https://github.com/todd866/nine-fourths/pulls). Several sessions can share a GitHub account, so identify a worker by its branch or session name.
2. In the checkout you plan to work from, run `python3 tools/workboard.py`. Look under **Overlapping paths**. The board reads branches, staged and unstaged edits, and untracked files in linked worktrees. It uses your local `origin/main`. Run `git fetch origin main` first when you want the latest comparison base.
3. If someone already owns a path, agree on the split or handoff in their claim. Otherwise, open a [work claim](https://github.com/todd866/nine-fourths/issues/new?template=work.md) naming the outcome, branch and paths. An open draft PR with the same information also serves as a claim. Use repository-relative paths and share only material intended for this repository.
4. Start a worktree for the claimed task. For example, from the root after fetching:

   ```sh
   git worktree add -b proof/triad-bound .worktrees/triad-bound origin/main
   cd .worktrees/triad-bound
   ```

A work claim makes intent visible before the first commit. A path overlap means two worktrees changed the same file. Compare the changes before treating it as a merge conflict. Clean worktrees may still have planned work. Independent clones and other machines become visible to the team through their claims and PRs.

## Inspecting another local checkout

The workboard takes a read-only snapshot. To narrow a busy checkout, use a repository-relative prefix:

```sh
python3 tools/workboard.py --path lean/mathlib/Unification
python3 tools/workboard.py --repo ../second-checkout --base main --path lean/core
```

When two repositories share sources under different paths, compare the local worktrees in both at once. In this example, the peer keeps the core proofs under `formal/` and the current repo keeps them under `lean/core/`:

```sh
python3 tools/workboard.py --peer ../second-checkout --peer-base main \
  --map formal=lean/core --path lean/core
```

Repeat `--map` for additional paths. The board shows changes since each branch diverged from its selected base, alongside working changes. Local paths and branch names appear in the output. Keep that output local when inspecting unpublished work.

Add `--compare-tips` to the same command before porting work between repositories. It compares the committed files at `--base` and `--peer-base` under your path mappings, including work already merged in either repository. It prints both commit IDs and lists files present on only one side or with different contents or Git modes. An intentional difference can stay in place.

## Rehearse a stack against main

A passing child PR checks its parent as the base. Before landing a group, fetch the relevant branches and test them together in dependency order. For example, given a base PR on `proof/model` and a child on `proof/measurement`, run

```sh
git fetch origin main proof/model proof/measurement
python3 -B tools/merge_preview.py --keep origin/proof/model origin/proof/measurement
```

The preview pins the local commit IDs before starting. It merges them into a temporary clone based on `origin/main` (override with `--base`). It leaves the source checkout, index, branches and remote untouched. It uses the generators from the checkout running the command to rebuild the README statistics block and the generated catalogue. It stops on other conflict paths, ambiguous README markers, changes to the generators and failed Git checks. Inspect the regenerated text alongside the source changes.

Without `--keep` the temporary clone is removed. With `--keep`, the last line gives a disposable checkout for inspection and combined verification. The clone borrows Git objects from the source and has no push remote. Never publish the preview commits. Use the normal project checks on the combined tree, including the Lean build and audit when proofs changed. The printed tree ID identifies file content, independent of the synthetic commit IDs.

The integration owner should land the reviewed base first, update the child's base, and repeat the preview if any recorded tip or main changes. For a live merge whose only conflicts are the generated statistics and catalogue, inspect the conflict boundaries, run `python3 tools/stats.py --update` and `python3 tools/catalogue.py --update`, and review the resulting diff before staging it. Keep handwritten README prose from both branches. Keep new proof families and their `#print axioms` lines together in dedicated modules so the shared entry point usually needs one import.

## Integrating research changes

| Work | Coordinate with the other contributors on | Local verification from the repo root |
| --- | --- | --- |
| Core Lean | New module name and its dependencies | `ELAN_TOOLCHAIN="$(cat lean/mathlib/lean-toolchain)" bash lean/core/verify.sh` |
| Lean + Mathlib | Import roots `Whole.lean` and `Unification.lean`, central `Audit.lean` for Whole results, and per-module `#print axioms` for Unification results | `(cd lean/mathlib && lake exe cache get && ./verify.sh)` |
| Rust | Shared modules in `rust/src/` and any change to recorded results | `cargo test --release --locked --manifest-path rust/Cargo.toml` |
| Python | The script, its imported helpers and inputs | Run the affected `python3 checks/verify_*.py` script by its full name. |
| Workboard | Worktree visibility and overlap detection | `python3 -m unittest discover -s tests` |

A clean build and a clean axiom audit show that a proof is correct, not that it proves what its name, docstring or catalogue line says. Before a new or changed Lean module is merged, someone other than its author reads each public statement beside its prose and checks five things:

- the statement says what the name and docstring claim, with no missing hypothesis that makes the claim stronger than the proof;
- the prose does not call a special case, a bound or one direction the general result;
- quantifiers and edge cases (empty families, zero, equal periods) behave as the text implies;
- a biological or physical reading is labelled as a reading, not as what the theorem proves;
- the README and catalogue lines match the statement.

Fix the prose, or rename with a `@[deprecated] alias` for the old name. Prove a stronger statement only where it is cheap. Say in the pull request that the check was done.

A contributor working on a new Lean module can own its proof and local audit. If two branches need the same import root or verifier, name the contributor who will integrate those lines and run the combined audit. For mirrored sources, agree which checkout owns the edit and name the commit to import. Review the file-level diff on the receiving side before bringing it across.

GitHub's Verify workflow selects checks by comparing the checkout with a successful `main` push in its history. A later documentation change will retry a still-outstanding code check. For a pull request, the comparison includes the proposed changes and any unverified changes on its base. Manual runs, changes to the verification workflow or selector, and runs without a usable baseline exercise the full suite.

## Handoff

Before pausing, update the claim or draft PR with the last commit, exact checks run and any shared files still needed. If the next contributor needs your changes, push the branch and link it. When a handoff is accepted, change the owner. When the change lands or the work is released, close the claim. Age alone cannot establish whether a worktree is still in use.
