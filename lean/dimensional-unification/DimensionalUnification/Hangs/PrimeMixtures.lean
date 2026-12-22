import DimensionalUnification.Hangs.PrimePairs

/-!
# A slot is a beat; holders that are mixtures (premises 0, 4, 5, 6, 25)

`t` labels the whole's reversible history, not a clock; only phases are used.

**`pair`, upper half.** A slot is an exchange: its legs share one exact phase at some `t ≠ 0`.
NAMED HYPOTHESIS `leg`: the record is not a mode, has no frequency, and keeps the fold's phase
(`signal 1 = 1`, where every mode stands at `t = 0`, premise 5); it reads a holder when the holder
comes back to it. Two primes never come back together (`no_two_return`) and three never align
(`no_triple_aligns`), so a slot has at most two legs (`pair_of_beats`). The lower half, "an
exchange has two distinct ends" (`exchanged`), is assumed. `beats_witness`: `ThreeSlots`' slots.

**Mixture holders** (`M h`, a finite set of prime modes). (i) all modes in one phase: two holders if
supports are disjoint (`all_aligned_le_two`), three if shared (`all_aligned_shared`). (ii) a mode of
each two holders in phase: at one label, disjoint: two (`one_label_le_two`, as at each `t ≠ 0` at
most one pair of primes is in phase, `one_pair_per_label`); each pair at its own label: three, even
single modes (`own_labels_three`). (iii) equal summed signals: three weighted mixtures (`sums_three`);
with disjoint supports not settled here.
-/

namespace DimensionalUnification.PrimeMixtures

open Complex Finset DimensionalUnification.PrimePairs

/-- Logs of positive rationals related by integers have valuations related the same way. -/
theorem val_rel {x y : ℚ} (hx : 0 < x) (hy : 0 < y) {a b : ℤ}
    (h : a * Real.log x = b * Real.log y) (ℓ : ℕ) [Fact ℓ.Prime] :
    a * padicValRat ℓ x = b * padicValRat ℓ y := by
  have hxy : x ^ a = y ^ b := Rat.cast_injective (α := ℝ) <| Real.log_injOn_pos
    (Set.mem_Ioi.2 (by rw [Rat.cast_zpow]; exact zpow_pos (Rat.cast_pos.2 hx) a))
    (Set.mem_Ioi.2 (by rw [Rat.cast_zpow]; exact zpow_pos (Rat.cast_pos.2 hy) b))
    (by rw [Rat.cast_zpow, Rat.cast_zpow, Real.log_zpow, Real.log_zpow]; exact h)
  simpa using congrArg (padicValRat ℓ) hxy

theorem val_prime {p ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hp : p.Prime) :
    padicValRat ℓ p = if p = ℓ then 1 else 0 := by
  split_ifs with h
  · subst h; exact padicValRat.self hℓ.out.one_lt
  · rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd fun hd =>
      h ((Nat.prime_dvd_prime_iff_eq hℓ.out hp).1 hd).symm]; simp

theorem log_pos' {p : ℕ} (hp : p.Prime) : 0 < Real.log p :=
  Real.log_pos (by exact_mod_cast hp.one_lt)

/-- **THEOREM**. Two distinct primes never both stand at the fold's phase at `t ≠ 0`. -/
theorem no_two_return {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {t : ℝ} (ht : t ≠ 0)
    (h1 : signal p t = signal 1 t) (h2 : signal q t = signal 1 t) : False := by
  obtain ⟨a, ha⟩ := signal_eq_iff.1 h1
  obtain ⟨b, hb⟩ := signal_eq_iff.1 h2
  simp only [Nat.cast_one, Real.log_one, zero_sub] at ha hb
  have := Fact.mk hq
  have hl : (b : ℝ) * Real.log ((p : ℚ) : ℝ) = a * Real.log ((q : ℚ) : ℝ) := by
    push_cast; refine mul_left_cancel₀ ht ?_; linear_combination (-(b : ℝ)) * ha + a * hb
  have hr := val_rel (by exact_mod_cast hp.pos) (by exact_mod_cast hq.pos) hl q
  simp [val_prime hp, val_prime hq, hpq] at hr; subst hr
  exact mul_ne_zero ht (log_pos' hp).ne' (by push_cast at ha; linarith)

/-- **NAMED HYPOTHESIS** (`leg`). Holder `h` is prime mode `mode h`; the record (`none`) keeps
the fold's phase, `signal 1 = 1`: it has no frequency. -/
noncomputable def leg {H : Type*} (mode : H → ℕ) (o : Option H) : ℝ → ℂ :=
  signal ((o.map mode).getD 1)

@[simp] theorem leg_none {H : Type*} (mode : H → ℕ) : leg mode none = signal 1 := rfl
@[simp] theorem leg_some {H : Type*} (mode : H → ℕ) (h : H) : leg mode (some h) = signal (mode h) :=
  rfl

/-- **THEOREM** (`pair`, from beats). A slot whose legs are distinct and share one exact phase at
some `t ≠ 0` has exactly two legs. -/
theorem pair_of_beats {H : Type*} [DecidableEq H] {mode : H → ℕ} (hmode : ∀ h, (mode h).Prime)
    (hinj : Function.Injective mode) {S : Finset (Option H)} (exchanged : ∃ a ∈ S, ∃ b ∈ S, a ≠ b)
    (beat : ∃ t : ℝ, t ≠ 0 ∧ ∀ a ∈ S, ∀ b ∈ S, leg mode a t = leg mode b t) : S.card = 2 := by
  refine le_antisymm ?_ (one_lt_card.2 exchanged)
  by_contra hc
  obtain ⟨t, ht, hb⟩ := beat
  -- three legs; at most one is the record, so two are holders, or three
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := (two_lt_card (s := S)).1 (by omega)
  have key : ∀ {u v : H} {w : Option H}, some u ∈ S → some v ∈ S → w ∈ S → u ≠ v →
      w ≠ some u → w ≠ some v → False := by
    intro u v w hu hv hw huv hwu hwv
    cases w with
    | none =>
      exact no_two_return (hmode u) (hmode v) (hinj.ne huv) ht
        (by simpa using hb _ hu _ hw) (by simpa using hb _ hv _ hw)
    | some w =>
      exact no_triple_aligns (hmode u) (hmode v) (hmode w) (hinj.ne huv)
        (hinj.ne fun h => hwu (by rw [h])) (hinj.ne fun h => hwv (by rw [h])) ht
        ⟨by simpa using hb _ hu _ hv, by simpa using hb _ hu _ hw⟩
  rcases x with _ | x
  · obtain ⟨u, rfl⟩ := Option.ne_none_iff_exists'.1 hxy.symm
    obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.1 hxz.symm
    exact key hy hz hx (by simpa using hyz) (by simp) (by simp)
  · rcases y with _ | y
    · obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.1 hyz.symm
      exact key hx hz hy (by simpa using hxz) (by simp) (by simp)
    · exact key hx hy hz (by simpa using hxy) hxz.symm hyz.symm

theorem returns {p : ℕ} (hp : p.Prime) : ∃ t : ℝ, t ≠ 0 ∧ signal p t = signal 1 t :=
  ⟨2 * Real.pi / Real.log p, div_ne_zero (by positivity) (log_pos' hp).ne',
    signal_eq_iff.2 ⟨-1, by field_simp [(log_pos' hp).ne']; simp⟩⟩

/-- **THEOREM** (witness). The slots of `ThreeSlots.witness` are beats, holders `2` and `3`. -/
theorem beats_witness : ∀ S ∈ ({{some false, some true}, {some false, none}, {some true, none}} :
    Finset (Finset (Option Bool))), ∃ t : ℝ, t ≠ 0 ∧ ∀ a ∈ S, ∀ b ∈ S,
      leg (fun b : Bool => if b then 3 else 2) a t = leg (fun b : Bool => if b then 3 else 2) b t := by
  simp only [mem_insert, mem_singleton]
  rintro S (rfl | rfl | rfl)
  · obtain ⟨t, ht, h⟩ := pair_aligns Nat.prime_two Nat.prime_three (by norm_num)
    exact ⟨t, ht, by simp [h]⟩
  · obtain ⟨t, ht, h⟩ := returns Nat.prime_two; exact ⟨t, ht, by simp [h]⟩
  · obtain ⟨t, ht, h⟩ := returns Nat.prime_three; exact ⟨t, ht, by simp [h]⟩

variable {H : Type*} [Fintype H]

/-- **THEOREM** (reading (i), disjoint). All modes of all holders in one phase: two holders. -/
theorem all_aligned_le_two {M : H → Finset ℕ} (hne : ∀ h, (M h).Nonempty)
    (hdis : Pairwise (fun a b => Disjoint (M a) (M b))) (hal : Aligned (univ.biUnion M)) : Fintype.card H ≤ 2 :=
  calc Fintype.card H = ∑ _h : H, 1 := by simp
    _ ≤ ∑ h, (M h).card := sum_le_sum fun h _ => (hne h).card_pos
    _ = (univ.biUnion M).card := (card_biUnion fun a _ b _ hab => hdis hab).symm
    _ ≤ 2 := hal.card_le_two

/-- **COUNTEREXAMPLE** (reading (i), shared modes). Three holders `{2}`, `{3}`, `{2,3}`. -/
theorem all_aligned_shared : ∃ M : Fin 3 → Finset ℕ, Function.Injective M ∧
    (∀ h, (M h).Nonempty) ∧ Aligned (univ.biUnion M) := by
  refine ⟨![{2}, {3}, {2, 3}], by decide, by decide, ?_⟩
  rw [show univ.biUnion ![({2} : Finset ℕ), {3}, {2, 3}] = {2, 3} by decide]
  exact (aligned_pair Nat.prime_two Nat.prime_three (by norm_num)).1

/-- **THEOREM**. At one label `t ≠ 0`, two pairs of distinct primes in phase are the same pair. -/
theorem one_pair_per_label {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hpq : p ≠ q) (hrs : r ≠ s) {t : ℝ} (ht : t ≠ 0) (h1 : signal p t = signal q t)
    (h2 : signal r t = signal s t) : p = r ∨ p = s := by
  by_contra hc; push Not at hc
  obtain ⟨a, ha⟩ := signal_eq_iff.1 h1
  obtain ⟨b, hb⟩ := signal_eq_iff.1 h2
  have := Fact.mk hp
  have pos : ∀ {x : ℕ}, x.Prime → (0 : ℚ) < x := fun hx => by exact_mod_cast hx.pos
  have hv := val_rel (div_pos (pos hq) (pos hp)) (div_pos (pos hs) (pos hr)) (a := b) (b := a)
    (mul_left_cancel₀ ht (by
      push_cast; rw [Real.log_div (by exact_mod_cast hq.ne_zero) (by exact_mod_cast hp.ne_zero),
        Real.log_div (by exact_mod_cast hs.ne_zero) (by exact_mod_cast hr.ne_zero)]
      linear_combination (b : ℝ) * ha - a * hb)) p
  rw [padicValRat.div (pos hq).ne' (pos hp).ne', padicValRat.div (pos hs).ne' (pos hr).ne',
    val_prime hq, val_prime hp, val_prime hs, val_prime hr] at hv
  have hb0 : b = 0 := by simpa [hpq.symm, hc.1.symm, hc.2.symm] using hv
  subst hb0; simp at hb
  exact hb.elim ht fun h => log_ne hr hs hrs (by linarith)

/-- **THEOREM** (reading (ii), one label, disjoint). Two holders. -/
theorem one_label_le_two {M : H → Finset ℕ} (hpr : ∀ h, ∀ p ∈ M h, p.Prime)
    (hdis : Pairwise (fun a b => Disjoint (M a) (M b))) {t : ℝ} (ht : t ≠ 0)
    (hal : ∀ h h', h ≠ h' → ∃ p ∈ M h, ∃ q ∈ M h', signal p t = signal q t) :
    Fintype.card H ≤ 2 := by
  by_contra hc
  obtain ⟨x, y, z, hxy, hxz, hyz⟩ := (Fintype.two_lt_card_iff (α := H)).1 (by omega)
  obtain ⟨p, hp, q, hq, h1⟩ := hal x y hxy
  obtain ⟨r, hr, s, hs, h2⟩ := hal z x hxz.symm
  have hrs : r ≠ s := fun e => disjoint_left.1 (hdis hxz.symm) hr (e ▸ hs)
  rcases one_pair_per_label (hpr _ _ hq) (hpr _ _ hp) (hpr _ _ hr) (hpr _ _ hs)
    (fun e => disjoint_left.1 (hdis hxy) hp (e ▸ hq)) hrs ht h1.symm h2
    with rfl | rfl
  exacts [disjoint_left.1 (hdis hyz) hq hr, disjoint_left.1 (hdis hxy) hs hq]

/-- **COUNTEREXAMPLE** (reading (ii), each pair at its own label). Single modes `2`, `3`, `5`. -/
theorem own_labels_three : ∃ M : Fin 3 → Finset ℕ, (∀ h, ∀ p ∈ M h, p.Prime) ∧
    Pairwise (fun a b => Disjoint (M a) (M b)) ∧
    ∀ h h', h ≠ h' → ∃ p ∈ M h, ∃ q ∈ M h', ∃ t : ℝ, t ≠ 0 ∧ signal p t = signal q t := by
  refine ⟨fun h => {![2, 3, 5] h}, fun h p hp => by fin_cases h <;> simp_all <;> norm_num,
    fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all, fun h h' hh => ⟨_, mem_singleton_self _,
    _, mem_singleton_self _, pair_aligns ?_ ?_ ?_⟩⟩ <;> fin_cases h <;> fin_cases h' <;>
    simp_all <;> norm_num

/-- A weighted mixture of prime modes: its summed signal. -/
noncomputable def mix (M : Finset ℕ) (w : ℕ → ℝ) (t : ℝ) : ℂ := ∑ p ∈ M, (w p : ℂ) * signal p t

/-- **COUNTEREXAMPLE** (reading (iii)). Holders `{2}`, `{3}` and `½·2 + ½·3` (weights positive,
summing to one) have equal summed signals at one `t ≠ 0`: three holders. -/
theorem sums_three : ∃ t : ℝ, t ≠ 0 ∧ mix {2} (fun _ => 1) t = mix {3} (fun _ => 1) t ∧
    mix {3} (fun _ => 1) t = mix {2, 3} (fun _ => 1 / 2) t := by
  obtain ⟨t, ht, h⟩ := pair_aligns Nat.prime_two Nat.prime_three (by norm_num)
  refine ⟨t, ht, by simp [mix, h], ?_⟩
  rw [mix, mix, sum_pair (by norm_num), sum_singleton, h]; push_cast; ring

end DimensionalUnification.PrimeMixtures

#print axioms DimensionalUnification.PrimeMixtures.no_two_return
#print axioms DimensionalUnification.PrimeMixtures.pair_of_beats
#print axioms DimensionalUnification.PrimeMixtures.beats_witness
#print axioms DimensionalUnification.PrimeMixtures.all_aligned_le_two
#print axioms DimensionalUnification.PrimeMixtures.all_aligned_shared
#print axioms DimensionalUnification.PrimeMixtures.one_pair_per_label
#print axioms DimensionalUnification.PrimeMixtures.one_label_le_two
#print axioms DimensionalUnification.PrimeMixtures.own_labels_three
#print axioms DimensionalUnification.PrimeMixtures.sums_three
