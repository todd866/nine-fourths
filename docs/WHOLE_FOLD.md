# Folds of one whole

There is one thing, the whole. Part of it is three-dimensional and part of it is higher-dimensional (premise 35 in [ONTOLOGY.md](ONTOLOGY.md)). These files say what a fold of it does. The cases in view are proteins, cells and minds. The whole may have infinitely many modes. They are in [`CellBio/Folding`](../lean/mathlib/Unification/CellBio/Folding).

| Question | What is proved | File |
| --- | --- | --- |
| What is a fold? | A collapse and the yes or no it creates, which together lose nothing. The yes or no is new exactly when the collapse merges something. | `FoldAxiom` |
| What does the three-dimensional part show? | If the fold is not in that part, the part looks the same however the whole is folded (`flat_same`). | `WholeFold` |
| How does a fold come to be there? | The whole turns. A yes-or-no fold is wholly in the part or wholly outside it (`all_or_nothing`). It is moved, not made. | `WholeFold` |
| What makes it last? | In an otherwise free whole it is in at most one of any two independent places (`one_place`). To hold it in more takes one further fold for each (`every_place`, `fewest`), and then a turn that misses a place leaves it there (`lasts`). | `LastingFold` |
| How does a pattern keep going? | It moves reversibly, and is put back into its cleared places each round, for ever (`anchored`). | `Anchor` |
| What does that cost? | At least `k_B T log` of the number of values, for each place, each time it is cleared. How the pattern moves is not charged (`anchor_heat`). | `LastingFold`, `Anchor` |
| How is a pattern lost? | Never to the whole, only to a part of it. A finite part loses it only if something comes in (`loss_needs_entry`); an infinite part can leak (`leaks`). Turning within the part never brings it back (`stays_lost`). | `Lost` |
| What do some folds leave for the others? | Each further yes-or-no fold is already decided or completely open (`decided_or_open`). Any order gives the same number of open steps (`same_steps`), and `m` of them reach one of `2^m` ways to come out (`outcomes`). A turn in between can open a fold again (`turn_reopens`). | `ManyFolds` |
| Which patterns of folds can be had? | Exactly those that respect every relation among the folds (`reachable_iff`). | `ManyFolds` |
| What picks the value of an open fold? | It can be settled by a fold that has not shown (`settled_unseen`), and then each settles the other (`picks_back`). If many independent folds settle it together, knowing all but one leaves it completely open (`needs_all`). | `Chosen` |
| What does holding it open do? | It lets more of the whole settle it. To be settled by `N` modes takes at least `n` steps with `N ≤ r^n`, if one step relates a mode to at most `r` (`dwell`). Made too soon, it can come out differently (`too_soon`). | `Dwell` |
| Why is the fold that is written the best one? | A fold is written when enough of the wanted ones line up. At the edge, the highest threshold at which it still writes, what is written is the best state the whole goes through (`edge_best`). Below the edge a worse one can be written (`below_edge`). | `Best` |
| Why is it reached in time? | Because a fold once made is kept while the rest goes on moving. If the wanted folds respect every relation, taking them in any order gets all of them and none is undone (`never_stuck`), in at most one step per open yes-or-no fold (`in_time`), not `2^m`. If they break a relation, an early fold can cost later ones (`stuck`). | `InTime` |

**Taken, not derived.** The heat law ([Landauer.lean](../lean/mathlib/Unification/Landauer.lean)), and that whatever is cleared had every value equally likely. In `Best`, that writing takes a threshold of alignment and that a chain is held at the edge (premises 20 and 27). In `InTime`, that a fold once made is kept, and that the whole makes the motion that is shown to exist.

**Not shown.** Which part of the whole a real protein, cell or brain is, how many places it has, how long a step lasts, and how a chain whose wanted folds conflict finds its best one. All of it is for exact folds and exact turns. None of it is a test against data.
