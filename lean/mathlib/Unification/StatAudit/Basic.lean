/-!
# Shared blind-spot interface for the statistics audit

A statistic `stat : System → Value` has a blind spot for a property `P : System → Prop`
when two systems produce the exact same value of `stat` while one satisfies `P` and the
other does not. Whenever a blind spot exists, no predicate on `Value` can decide `P`
across all systems, and post-processing `stat` preserves the blind spot.
-/

namespace Unification.StatAudit

universe u v w

/-- Two systems that agree on a statistic `stat` while differing on a target property `P`. -/
structure BlindSpot {System : Type u} {Value : Type v}
    (stat : System → Value) (P : System → Prop) : Prop where
  /-- Existence of a pair `(a, b)` matching on `stat` and separated by `P`. -/
  exists_pair : ∃ a b : System, stat a = stat b ∧ P a ∧ ¬ P b

/-- Construct a `BlindSpot` directly from two explicit witness systems. -/
theorem BlindSpot.ofPair {System : Type u} {Value : Type v}
    {stat : System → Value} {P : System → Prop}
    (a b : System) (same_stat : stat a = stat b) (holds_a : P a) (not_holds_b : ¬ P b) :
    BlindSpot stat P :=
  ⟨⟨a, b, same_stat, holds_a, not_holds_b⟩⟩

/-- The two witness systems in a blind spot are necessarily distinct. -/
theorem BlindSpot.exists_ne {System : Type u} {Value : Type v}
    {stat : System → Value} {P : System → Prop} (h : BlindSpot stat P) :
    ∃ a b : System, a ≠ b ∧ stat a = stat b ∧ P a ∧ ¬ P b := by
  cases h.exists_pair with
  | intro a h1 =>
    cases h1 with
    | intro b h2 =>
      exact ⟨a, b, fun hab => h2.2.2 (hab ▸ h2.2.1), h2.1, h2.2.1, h2.2.2⟩

/-- If `stat` has a blind spot for `P`, then no predicate on the statistic value decides `P`
across all systems. -/
theorem BlindSpot.not_decidable_by_stat {System : Type u} {Value : Type v}
    {stat : System → Value} {P : System → Prop} (h : BlindSpot stat P) :
    ¬ ∃ g : Value → Prop, ∀ s, g (stat s) ↔ P s := by
  cases h.exists_pair with
  | intro a h1 =>
    cases h1 with
    | intro b h2 =>
      intro hdec
      cases hdec with
      | intro g hg =>
        have hga : g (stat a) := (hg a).mpr h2.2.1
        rw [h2.1] at hga
        exact h2.2.2 ((hg b).mp hga)

/-- Pointwise form of `BlindSpot.not_decidable_by_stat` for a fixed candidate predicate `g`. -/
theorem BlindSpot.no_classifier {System : Type u} {Value : Type v}
    {stat : System → Value} {P : System → Prop} (h : BlindSpot stat P) (g : Value → Prop) :
    ¬ ∀ s, g (stat s) ↔ P s :=
  fun hg => h.not_decidable_by_stat ⟨g, hg⟩

/-- Post-processing a statistic cannot remove a blind spot. -/
theorem BlindSpot.comp {System : Type u} {Value : Type v} {Value' : Type w}
    {stat : System → Value} {P : System → Prop} (h : BlindSpot stat P) (f : Value → Value') :
    BlindSpot (f ∘ stat) P := by
  cases h.exists_pair with
  | intro a h1 =>
    cases h1 with
    | intro b h2 =>
      exact ⟨⟨a, b, congrArg f h2.1, h2.2.1, h2.2.2⟩⟩

end Unification.StatAudit
