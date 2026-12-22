import DimensionalUnification.Hangs.PrimeMixtures

/-!
# One registration is one label; each slot has its own label (premises 0, 6, 20)

`t` labels the whole's reversible history, not a clock; only phases are used. No metric,
position, light cone or clock.

`PrimePairs.Aligned` puts a registration's holders at one label (so at most two,
`no_triple_aligns`); `PrimeMixtures.beats_witness` gives each slot its own label; and
`PrimeMixtures.own_labels_three` fits three holders when each pair meets at its own label.

**READING (assumed input): a registration is one label; a slot is its own label.** Premise 20:
waves "have to line up at some point if they are to create any kind of structure"; so one
registration is one event its holders share, one exact alignment at one label (one event by
premise 0, a tick is a collapse). Premise 6: "Comparing any pair gives an inside count (what a
system registers of itself) and an outside count (what the other registers of it)"; so the record
compares itself with each holder separately, one pair at a time, each comparison at its own label
(the holder's return to the fold's phase). This asymmetry is an input, not derived here.

* `same_label_same_pair`: one label `t ≠ 0` fixes the pair of holders in phase there.
* `pairwise_needs_distinct_events`: any three holders pairwise in phase, each pair at its own
  label (`own_labels_three`), use three distinct labels. That this
  is then three registrations, not one, follows from the READING, not from the theorem.
* `registration_events`: a `PrimeRegistration` has a shared label; at it no holder returns to the
  fold's phase; two holders' returns never share a label (`no_two_return`).
* `event_witness`: holders `2`, `3` (`beats_witness`): shared label `2π/log(3/2)`, returns
  `2π/log 2`, `2π/log 3`, all distinct.

**Two holders** (`PrimeRegistration.two_holders`, `Aligned.card_le_two`) still needs each holder to
be one prime mode, or a family of prime modes with disjoint supports, in exact phase: with shared
supports three holders fit (`PrimeMixtures.all_aligned_shared`).

**Still assumed.** A slot has two distinct ends (`PrimeMixtures.pair_of_beats`, `exchanged`); a
holder is one prime mode, or a family with disjoint supports; the READING above.
Trivial by definition: `IsEvent` and `Returns` are `signal_eq_iff` conditions; that the shared
label exists is `PrimeRegistration.aligned` unpacked.
-/

namespace DimensionalUnification.SharedEvent

open Complex Finset DimensionalUnification.PrimePairs DimensionalUnification.PrimeMixtures

variable {H : Type*} {M : H → Finset ℕ}

/-- **THEOREM**. Holders with disjoint prime supports in phase at one label `t ≠ 0`: one pair. -/
theorem same_label_same_pair (hpr : ∀ h, ∀ p ∈ M h, p.Prime)
    (hdis : Pairwise (fun a b => Disjoint (M a) (M b))) {a b c d : H} (hab : a ≠ b) (hcd : c ≠ d)
    {p q r s : ℕ} (hp : p ∈ M a) (hq : q ∈ M b) (hr : r ∈ M c) (hs : s ∈ M d) {t : ℝ} (ht : t ≠ 0)
    (h1 : signal p t = signal q t) (h2 : signal r t = signal s t) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have same : ∀ {u v : H} {x : ℕ}, x ∈ M u → x ∈ M v → u = v := fun hu hv =>
    by_contra fun h => disjoint_left.1 (hdis h) hu hv
  have hpq : p ≠ q := fun e => hab (same hp (e ▸ hq))
  have hrs : r ≠ s := fun e => hcd (same hr (e ▸ hs))
  have hP := one_pair_per_label (hpr _ _ hp) (hpr _ _ hq) (hpr _ _ hr) (hpr _ _ hs) hpq hrs ht h1 h2
  have hQ := one_pair_per_label (hpr _ _ hq) (hpr _ _ hp) (hpr _ _ hr) (hpr _ _ hs) hpq.symm hrs ht
    h1.symm h2
  rcases hP with rfl | rfl <;> rcases hQ with rfl | rfl
  · exact absurd (same hp hq) hab
  · exact Or.inl ⟨same hp hr, same hq hs⟩
  · exact Or.inr ⟨same hp hs, same hq hr⟩
  · exact absurd (same hp hq) hab

/-- Each pair of distinct holders `h, h'` is in phase at its own label `τ h h' ≠ 0`. -/
def PairwiseAt (M : H → Finset ℕ) (τ : H → H → ℝ) : Prop :=
  ∀ h h', h ≠ h' → τ h h' ≠ 0 ∧ ∃ p ∈ M h, ∃ q ∈ M h', signal p (τ h h') = signal q (τ h h')

/-- **THEOREM** (pairwise needs distinct labels). Three holders pairwise in phase, each pair at
its own label, use three distinct labels. (Three registrations then follows from the READING.) -/
theorem pairwise_needs_distinct_events (hpr : ∀ h, ∀ p ∈ M h, p.Prime)
    (hdis : Pairwise (fun a b => Disjoint (M a) (M b))) {τ : H → H → ℝ} (hτ : PairwiseAt M τ)
    {x y z : H} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({τ x y, τ x z, τ y z} : Finset ℝ).card = 3 := by
  have ne : ∀ {a b c d : H}, a ≠ b → c ≠ d → τ a b = τ c d → (a = c ∧ b = d) ∨ (a = d ∧ b = c) :=
    fun hab hcd e => by
      obtain ⟨ht, p, hp, q, hq, h1⟩ := hτ _ _ hab
      obtain ⟨-, r, hr, s, hs, h2⟩ := hτ _ _ hcd
      exact same_label_same_pair hpr hdis hab hcd hp hq hr hs ht h1 (e ▸ h2)
  refine card_eq_three.2 ⟨_, _, _, fun e => ?_, fun e => ?_, fun e => ?_, rfl⟩
  · rcases ne hxy hxz e with ⟨-, h⟩ | ⟨h, -⟩
    exacts [hyz h, hxz h]
  · rcases ne hxy hyz e with ⟨h, -⟩ | ⟨h, -⟩
    exacts [hxy h, hxz h]
  · rcases ne hxz hyz e with ⟨h, -⟩ | ⟨h, -⟩
    exacts [hxy h, hxz h]

/-- The record's comparison with prime mode `p`: a label `s ≠ 0` where `p` is back at the fold's
phase. -/
def Returns (p : ℕ) (s : ℝ) : Prop := s ≠ 0 ∧ signal p s = signal 1 s

/-- One registration: a label `t ≠ 0` at which all its holders share one phase. -/
def IsEvent {ι : Type*} [Fintype H] {n : ℕ} (P : PrimeRegistration H ι n) (t : ℝ) : Prop :=
  t ≠ 0 ∧ ∀ h h', signal (P.mode h) t = signal (P.mode h') t

/-- **THEOREM** (registration events). A registration has a shared label; at it no holder returns
to the fold's phase; two holders' returns never share a label. -/
theorem registration_events {ι : Type*} [Fintype H] {n : ℕ} (P : PrimeRegistration H ι n) :
    (∃ t, IsEvent P t) ∧ (∀ t, IsEvent P t → ∀ h h' s, h ≠ h' → Returns (P.mode h) s → s ≠ t) ∧
      ∀ h h' s s', h ≠ h' → Returns (P.mode h) s → Returns (P.mode h') s' → s ≠ s' := by
  have hpr : ∀ h, (P.mode h).Prime := fun h => P.aligned.1 _ (mem_image_of_mem _ (mem_univ h))
  refine ⟨?_, fun t ht h h' s hh hs e => ?_, fun h h' s s' hh hs hs' e => ?_⟩
  · obtain ⟨-, t, ht, hal⟩ := P.aligned
    exact ⟨t, ht, fun h h' => hal _ (mem_image_of_mem _ (mem_univ h)) _
      (mem_image_of_mem _ (mem_univ h'))⟩
  · subst e
    exact no_two_return (hpr h) (hpr h') (P.mode_inj.ne hh) ht.1 hs.2 ((ht.2 h' h).trans hs.2)
  · subst e; exact no_two_return (hpr h) (hpr h') (P.mode_inj.ne hh) hs.1 hs.2 hs'.2

/-- **THEOREM** (witness, `beats_witness`'s slots). Holders `2`, `3`: one shared label, two return
labels, all three distinct. -/
theorem event_witness :
    let t := 2 * Real.pi / (Real.log 3 - Real.log 2)
    let s₂ := 2 * Real.pi / Real.log 2
    let s₃ := 2 * Real.pi / Real.log 3
    (t ≠ 0 ∧ signal 2 t = signal 3 t) ∧ Returns 2 s₂ ∧ Returns 3 s₃ ∧
      ({t, s₂, s₃} : Finset ℝ).card = 3 := by
  intro t s₂ s₃
  have l23 := log_ne Nat.prime_two Nat.prime_three (by norm_num)
  push_cast at l23
  have ht : t ≠ 0 ∧ signal 2 t = signal 3 t :=
    ⟨div_ne_zero (by positivity) l23, signal_eq_iff.2 ⟨1, by push_cast; simp only [t]; field_simp⟩⟩
  have hr : ∀ {p : ℕ}, p.Prime → Returns p (2 * Real.pi / Real.log p) := fun hp =>
    ⟨div_ne_zero (by positivity) (log_pos' hp).ne',
      signal_eq_iff.2 ⟨-1, by field_simp [(log_pos' hp).ne']; simp⟩⟩
  have h2 : Returns 2 s₂ := by simpa using hr Nat.prime_two
  have h3 : Returns 3 s₃ := by simpa using hr Nat.prime_three
  have ret : ∀ {p q : ℕ} {s : ℝ}, p.Prime → q.Prime → p ≠ q → Returns p s →
      signal p s = signal q s → False := fun hp hq hpq hs e =>
    no_two_return hp hq hpq hs.1 hs.2 (e.symm.trans hs.2)
  refine ⟨ht, h2, h3, card_eq_three.2 ⟨_, _, _, fun e => ?_, fun e => ?_, fun e => ?_, rfl⟩⟩
  · exact ret Nat.prime_two Nat.prime_three (by norm_num) h2 (e ▸ ht.2)
  · exact ret Nat.prime_three Nat.prime_two (by norm_num) h3 (e ▸ ht.2.symm)
  · exact no_two_return Nat.prime_two Nat.prime_three (by norm_num) h2.1 h2.2 (e ▸ h3.2)

end DimensionalUnification.SharedEvent

#print axioms DimensionalUnification.SharedEvent.same_label_same_pair
#print axioms DimensionalUnification.SharedEvent.pairwise_needs_distinct_events
#print axioms DimensionalUnification.SharedEvent.registration_events
#print axioms DimensionalUnification.SharedEvent.event_witness
