import Unification.StatAudit.Basic
import Unification.StatAudit.Parity
import Unification.StatAudit.GroupMean
import Unification.StatAudit.Snapshot
import Unification.StatAudit.LinearFit
import Unification.StatAudit.StoppingRule
import Unification.StatAudit.RankOneSample
import Unification.StatAudit.Index

/-!
# Statistics audit

Machine-checked blind spots for common statistical summaries. Each submodule exhibits two
explicitly constructed systems that yield the exact same value of a statistic while
differing on a target property, proving that no function of the statistic can decide that
property across all systems.
-/
