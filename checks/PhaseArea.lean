import CollectiveArea
import PhaseConvention

/-!
# Does the stable phase retain the direction information in a crossing?

From lean/mathlib after building the dependencies of the two checks:

```sh
lake env bash -eu -c '
  out=$(mktemp -d)
  trap "rm -f \"$out/CollectiveArea.olean\" \"$out/PhaseConvention.olean\"; rmdir \"$out\"" EXIT
  export LEAN_PATH="$out:$LEAN_PATH"
  for m in CollectiveArea PhaseConvention; do
    lean --root=../../checks -o "$out/$m.olean" "../../checks/$m.lean"
  done
  lean ../../checks/PhaseArea.lean
'
```

READING. Draw a crossing uniformly from the two probes together. Its
sector can influence which site is contacted first. The receiver has
no direct access to the probe. Start each trial with a fresh one-against-
three relative phase pattern. Record only the stable class after the
contact. The routing rule is an input. These probabilities describe
repeated trials, not sequential updates of an already locked pattern.

The class tests single flips. Under the continuous relative phase law
in PhaseConvention, the balanced output at pair strength 1 and quartet
strength 2 can lower its energy by moving two modes together. Halving
the pair strength preserves every fresh contact's phase output and
allows a strict local minimum modulo a common rotation. The transfers
change, so equality of the tables does not imply equality of energies.

Within a sector choose uniformly among a nonempty set of eligible sites.
Require eligibility to respect permutations of the modes and global
sign reversal. The unique minority site can be chosen alone, all three
majority sites can be chosen together, or all four sites can be eligible.
This exhausts the subsets since the three majority sites can be freely
permuted while preserving the seed. It does not exhaust nonuniform laws.
-/

namespace PhaseArea

private abbrev Table := Matrix (Fin 2) (Fin 2) ℚ
private abbrev Phase := Fin 4 → Bool
private abbrev Rule := Fin 2 → Fin 3

private def eligible (x : Phase) (choice : Fin 3) : Finset (Fin 4) :=
  let minority := Finset.univ.filter fun i =>
    (Finset.univ.filter fun j => x j = x i).card = 1
  match choice with
  | 0 => Finset.univ
  | 1 => minority
  | 2 => Finset.univ \ minority

-- Check each row on every seed once. A missing lock counts in neither
-- column, so the two entries summing to one also checks settlement.
private def row (x : Phase) (choice : Fin 3) : Fin 2 → ℚ :=
  let sites := eligible x choice
  fun c =>
    let hits := sites.filter fun i => PhaseConvention.firstLock x i = some c
    (hits.card : ℚ) / (sites.card : ℚ)

private def rows : Matrix (Fin 3) (Fin 2) ℚ :=
  !![1/4, 3/4; 1, 0; 0, 1]

private def correct (x : Phase) (choice : Fin 3) : Bool :=
  row x choice 0 == rows choice 0 && row x choice 1 == rows choice 1

#guard PhaseConvention.phaseSeeds.card == 8
#guard ∀ x ∈ PhaseConvention.phaseSeeds, ∀ choice : Fin 3, correct x choice = true

-- Row s of the response is the distribution of stable classes in sector s.
private def response (rule : Rule) : Table := Matrix.of fun s => rows (rule s)

private def determinant (a : Table) := a 0 0 * a 1 1 - a 0 1 * a 1 0

-- With positive probe totals, equal conditional shares in the two rows
-- are equivalent to determinant zero. Normalising all entries by the
-- grand total does not change this test.
section
variable (j r : Table)
#check (Matrix.det_mul j r : (j * r).det = j.det * r.det)
#check (Matrix.det_fin_two j : j.det = determinant j)
end

-- j counts probe/sector pairs. Multiplication by the response matrix
-- yields the expected probe/lock table in units of one crossing.
private def test (j : Table) (rule : Rule) : Bool :=
  let r := response rule
  let output := j * r
  let gap := r 0 0 - r 1 0
  decide ((∀ s, r s 0 + r s 1 = 1) ∧
    determinant output = determinant j * gap ∧
    (determinant output = 0 ↔ determinant j = 0 ∨ rule 0 = rule 1))

-- Verify the inputs once against the actual channel enumeration.
private def mixed : Table := !![10, 70; 24, 24]
private def scaled : Table := !![10, 20; 24, 48]
#guard CollectiveArea.probeCounts false == some mixed
#guard CollectiveArea.probeCounts true == some scaled
#guard Fintype.card Rule == 9
#guard ∀ rule : Rule, test mixed rule && test scaled rule

private def distinguishing (j : Table) :=
  Finset.univ.filter fun rule : Rule => determinant (j * response rule) ≠ 0

#guard (distinguishing mixed).card == 6 && (distinguishing scaled).card == 0

-- The same nonmetric crossing table with two receivers. Uniform access
-- to all four sites erases the contrast. Routing the first sector to
-- the minority and the second to the majority preserves it exactly.
#guard mixed * response ![0, 0] == !![20, 60; 12, 36]
#guard mixed * response ![1, 2] == !![10, 70; 24, 24]
#guard mixed * response ![2, 1] == !![70, 10; 24, 24]

end PhaseArea
