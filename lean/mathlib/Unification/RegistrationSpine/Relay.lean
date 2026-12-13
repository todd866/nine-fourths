import Unification.RegistrationSpine.Completions

/-!
# The exact cost of a missing overlap

Give a decoder the entire labelled input table, even for infinitely many
relays. Every deterministic computation of that table is allowed. A signed
phase channel need not obey the resulting bound.
-/
namespace Unification.RegistrationSpine.Relay
open PairKnowledge RelationOnly Real
variable {V I : Type*} (E : Family V I)

/-- All the raw replies available to the relays, including joint access. -/
noncomputable def table (S : Set I) (x : V → ℝ) : S → ℝ :=
  fun j => PairKnowledge.read E pair x j.val

/-- One fixed pair of worlds defeats all postprocessing simultaneously.
The exceptional label alone changes, by the entire detector range. -/
theorem blind_pair (i : I) :
    ∃ x y, PairKnowledge.read E pair x i = 1 ∧ PairKnowledge.read E pair y i = 1/2 ∧
      ∀ S : Set I, i ∉ S → table E S x = table E S y := by
  obtain ⟨x,y,hx,hy,rest⟩ := isolate_values E pair antipodes i
  refine ⟨x,y,?_,?_,?_⟩
  · rw [hx]; norm_num [pair,weight]
  · rw [hy]
    unfold pair weight
    rw [show -(π/2)-π/2 = -π by ring]
    norm_num
  · intro S absent
    funext j
    exact rest j.val (fun e => absent (e ▸ j.property))

/-- A relay may process the full table in any way. One of two inputs
forces absolute error at least one quarter. -/
theorem lower {S : Set I} {i : I} (absent : i ∉ S) (decode : (S → ℝ) → ℝ) :
    ∃ x, 1/4 ≤ |decode (table E S x) - PairKnowledge.read E pair x i| := by
  obtain ⟨x,y,hx,hy,rest⟩ := blind_pair E i
  by_contra! small
  have a := small x
  have b := small y
  rw [hx,rest S absent] at a
  rw [hy] at b
  linarith [(abs_lt.mp a).1,(abs_lt.mp b).2]

/-- Exact minimax threshold for a closed set of available input labels.
If the query itself is available the decoder simply reads it. -/
theorem accuracy_iff (S : Set I) (i : I) {δ : ℝ} (hd : 0 ≤ δ) :
    (∃ decode : (S → ℝ) → ℝ, ∀ x,
      |decode (table E S x) - PairKnowledge.read E pair x i| ≤ δ) ↔
    i ∈ S ∨ 1/4 ≤ δ := by
  constructor
  · rintro ⟨decode,h⟩
    by_cases hi : i ∈ S
    · exact Or.inl hi
    obtain ⟨x,hx⟩ := lower E hi decode
    exact Or.inr (hx.trans (h x))
  · rintro (hi|big)
    · exact ⟨fun t => t ⟨i,hi⟩,fun x => by simpa [table] using hd⟩
    · refine ⟨fun _ => 3/4,fun x => ?_⟩
      have hb := bounds (x (E.left i)) (x (E.right i))
      unfold PairKnowledge.read
      exact abs_le.mpr ⟨by linarith [hb.2],by linarith [hb.1]⟩

/-- After one late completion even pooling all completed records cannot
reduce worst-case error below 1/4 for any unrecorded comparison. The
ledger and labels are fixed independently of the phase assignment. -/
theorem pooled_cutoff {ω x : BeatClock.State} {ε : ℝ} {C : Set ℝ} {R : ℝ → Finset I}
    (h : BeatClock.Band ω x) (pos : 0 < ε) (book : Access.Ledger ω x ε C R)
    {a : ℝ} (ha : a ∈ C) (late : 3 - log ε ≤ a) {i : I} (missing : i ∉ R a)
    (decode : ((b : C) → (↥(R b.val) → ℝ)) → ℝ) :
    ∃ z, 1/4 ≤ |decode (fun b => table E (R b.val : Set I) z) -
      PairKnowledge.read E pair z i| := by
  have sub := Access.completed_cap h pos book ha late
  let pool : (↥(R a) → ℝ) → (b : C) → (↥(R b.val) → ℝ) :=
    fun t b j => t ⟨j.val,sub b.val b.property j.property⟩
  exact lower E (S := (R a : Set I)) (i := i) missing (fun t => decode (pool t))

/-- Positive control. Two signed differences through an intermediate
label compute the overlap exactly, with no direct endpoint reading. -/
theorem signed_bypass (i : I) (v : V) (x : V → ℝ) :
    weight (cos ((x (E.right i) - x v) + (x v - x (E.left i)))) =
      PairKnowledge.read E pair x i := by
  unfold PairKnowledge.read pair
  rw [sub_add_sub_cancel]

end Unification.RegistrationSpine.Relay
#print axioms Unification.RegistrationSpine.Relay.blind_pair
#print axioms Unification.RegistrationSpine.Relay.lower
#print axioms Unification.RegistrationSpine.Relay.accuracy_iff
#print axioms Unification.RegistrationSpine.Relay.pooled_cutoff
#print axioms Unification.RegistrationSpine.Relay.signed_bypass
