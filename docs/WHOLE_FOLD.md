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
| What does holding it open do? | It lets more of the whole settle it. To be settled by `N` modes takes at least `n` steps (relations deep, not time) with `N ≤ r^n`, if one step relates a mode to at most `r` (`dwell`). Made too soon, it can come out differently (`too_soon`). | `Dwell` |
| Why is the fold that is written the best one? | A fold is written when enough of the wanted ones line up. At the edge, the highest threshold at which it still writes, what is written is the best state the whole goes through (`edge_best`). Below the edge a worse one can be written (`below_edge`). | `Best` |
| How far away is it? | One motion of the whole, however many patterns there are. If the wanted folds respect every relation, one motion makes all of them together and leaves alone those already as wanted (`one_move`). It is upstream of time (premise 39): only what is written is counted. | `OneMove` |
| Could it be a search that is recorded? | No, it could not be paid for. Each pattern written costs heat, and folding has little to spare: with less left over than one pattern costs, at most one is written (`one_record`, `hundred`). | `Budget` |
| Could the time be counted inside without being written? | Not in a thermal whole: nothing in it goes up by one at each step (`no_clock`). Started with thermal weight `p`, it can keep count for at most `1 / p` steps (`count_le`), which on what folding has to spare is too few to count through the patterns (`cannot_count_search`). | `Rivals` |
| And if it is neither written nor counted? | Then nothing shows it. The motion does not say how many steps it took (`no_length`), and any number gives the same end (`any_length`). Order does show (`order_shows`): a before and after without a length, which is metatime. | `Rivals` |
| What if the wanted folds conflict? | Let `d` be how many of them even the best state gives up. One motion still reaches a best state, and it reopens at most `d` folds (`reopen`). Going fold by fold there can be a trap (`one_not_enough`), and a fold written too early can cost others (`too_early`). | `OneMove` |

**Taken, not derived.** The heat law ([Landauer.lean](../lean/mathlib/Unification/Landauer.lean)), and that whatever is cleared had every value equally likely. In `Best`, that writing takes a threshold of alignment and that a chain is held at the edge (premises 20 and 27). In `OneMove`, that the whole makes the motion that is shown to exist (premise 27).

**Not shown.** Which part of the whole a real protein, cell or brain is, how many places it has, and what a clock outside reads while a fold is open. All of it is for exact folds and exact turns. None of it is a test against data.
