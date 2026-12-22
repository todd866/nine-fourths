import DimensionalUnification.Hangs.ThreeSlots

/-!
# The registration's shape, from a record that keeps the whole's pace (premise 30)

`ThreeSlots.Registration` assumes two holders. Here the holders, the job's slots `m` and the
record's directions `d` are all free. From the whole only its pace is taken, `V = n^(9/4)` (premise
17), as `V⁴ = n⁹`. The record has `d` directions and `t` counts of steps (premise 30: one time
dimension recording change); cells `V = T^d` times steps `T^t` cover the job's `n^m` histories.

* `merging`: `9 < 4m`, a registration merges `T^t` histories, `(T^t)⁴ = n^(4m − 9)`, and
  `d (4m − 9) = 9t`. `least_merging`: the merging, the record's irreversible part, is least
  (`n³`) exactly at `m = 3`, and then `d = 3t`. `one_count`: at `t = 1` whole numbers alone force
  `m = d = 3`; no minimising is needed (at `t = 7`, `m = 4, d = 9` also fits, merging more).
* `shape`: `S6b`'s synchronised record is the case `t = 1`, so `m = d = 3` (Route B's `d = m` is a
  conclusion), and `ThreeSlots`'s legs-to-slots bridge (`Legs`, any number of holders) then has
  exactly two holders (`holders_eq_two`). `witness`: the hypotheses hold together.

**Assumed**: the pace `9/4`, `S6b`'s synchronisation and `SeparationsShared`, one record leg, the
bridge. **Circular**: `9/4` is the exponent of a three-index job, so `m = 3` is no news about it;
what is derived is that a record keeping that pace with one count has one shape: three directions,
two holders. No metric, position, cone or clock.
-/
namespace DimensionalUnification.EfficientRecord

open Finset DimensionalUnification.S6b

/-- **THEOREM** (the record's arithmetic). Pace `(T^d)⁴ = n⁹`, cover `T^d · T^t = n^m`, `t ≥ 1`. -/
theorem merging {n T d t m : ℕ} (hn : 1 < n) (ht : 0 < t) (hw : (T ^ d) ^ 4 = n ^ 9)
    (hc : T ^ d * T ^ t = n ^ m) :
    9 < 4 * m ∧ (T ^ t) ^ 4 = n ^ (4 * m - 9) ∧ d * (4 * m - 9) = 9 * t := by
  have hn9 := Nat.one_lt_pow (n := 9) (by norm_num) hn
  have hT : 1 < T := by
    by_contra h
    have := pow_le_one₀ (n := 4) (Nat.zero_le _) (pow_le_one₀ (n := d) (Nat.zero_le T) (by omega))
    omega
  have := Nat.one_lt_pow (n := 4) (by norm_num) (Nat.one_lt_pow ht.ne' hT)
  have key : (T ^ t) ^ 4 * n ^ 9 = n ^ (4 * m) := by
    rw [← hw, ← mul_pow, mul_comm, hc, ← pow_mul, mul_comm]
  have h4 : 9 < 4 * m := by
    by_contra h
    have : n ^ (4 * m) ≤ n ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have hpow : (T ^ t) ^ 4 = n ^ (4 * m - 9) := by
    refine Nat.eq_of_mul_eq_mul_right (by positivity : 0 < n ^ 9) ?_
    rw [key, ← pow_add, Nat.sub_add_cancel h4.le]
  refine ⟨h4, hpow, Nat.pow_right_injective hn ?_⟩
  calc n ^ (d * (4 * m - 9)) = ((T ^ t) ^ 4) ^ d := by rw [hpow, ← pow_mul, mul_comm]
    _ = ((T ^ d) ^ 4) ^ t := by simp only [← pow_mul]; ring_nf
    _ = n ^ (9 * t) := by rw [hw, ← pow_mul]

/-- **THEOREM** (most efficient). Merging per registration is least exactly at `m = 3`; then `d = 3t`. -/
theorem least_merging {n T d t m : ℕ} (hn : 1 < n) (ht : 0 < t) (hw : (T ^ d) ^ 4 = n ^ 9)
    (hc : T ^ d * T ^ t = n ^ m) :
    n ^ 3 ≤ (T ^ t) ^ 4 ∧ ((T ^ t) ^ 4 = n ^ 3 ↔ m = 3) ∧ (m = 3 → d = 3 * t) := by
  obtain ⟨h4, hpow, hd⟩ := merging hn ht hw hc
  rw [hpow]
  refine ⟨Nat.pow_le_pow_right (by omega) (by omega),
    ⟨fun h => by have := Nat.pow_right_injective hn h; omega, fun h => by subst h; rfl⟩,
    fun h => by subst h; omega⟩

/-- **THEOREM** (one count). With one time count, `m = 3` and `d = 3`. -/
theorem one_count {n T d m : ℕ} (hn : 1 < n) (hw : (T ^ d) ^ 4 = n ^ 9)
    (hc : T ^ d * T = n ^ m) : m = 3 ∧ d = 3 := by
  obtain ⟨h4, -, hd⟩ := merging hn one_pos hw (by simpa using hc)
  have hd1 : 0 < d := Nat.pos_of_ne_zero fun h => by simp [h] at hd
  have : m ≤ 4 := by have : 4 * m - 9 ≤ 9 := (by nlinarith); omega
  interval_cases m <;> omega

/-- **NAMED HYPOTHESIS** (the legs-to-slots bridge of `ThreeSlots`, any number of holders). Legs
`Option H` (`none` the record); `summed` is `Registration.summed_slot`'s conclusion. -/
structure Legs (H ι : Type*) where
  reads : ι → Finset (Option H)
  pair : ∀ i, (reads i).card = 2
  bundled : Function.Injective reads
  each_holder : ∀ h, ∃ i, some h ∈ reads i ∧ none ∈ reads i
  summed : ∃ i, none ∉ reads i

/-- **THEOREM** (two holders). With three slots, there are two holders. -/
theorem holders_eq_two {H ι : Type*} [Fintype H] [DecidableEq H] [Fintype ι] (J : Legs H ι)
    (h3 : Fintype.card ι = 3) : Fintype.card H = 2 := by
  classical
  have hup := card_le_card_of_injOn J.reads (s := univ)
    (t := (univ : Finset (Option H)).powersetCard 2)
    (fun i _ => by simp [mem_powersetCard, J.pair i]) J.bundled.injOn
  simp only [card_univ, card_powersetCard, Fintype.card_option, h3] at hup
  obtain ⟨k, hk⟩ := J.summed
  let f : Option H → ι := fun o => o.elim k fun h => (J.each_holder h).choose
  have hf : Function.Injective f := by
    rintro (_ | a) (_ | b) hab <;> simp only [f, Option.elim] at hab
    · rfl
    · exact absurd (hab ▸ (J.each_holder b).choose_spec.2) hk
    · exact absurd (hab.symm ▸ (J.each_holder a).choose_spec.2) hk
    · by_contra hne
      have hb := (J.each_holder b).choose_spec
      have ha : some a ∈ J.reads (J.each_holder b).choose := hab ▸ (J.each_holder a).choose_spec.1
      have hsub : ({none, some a, some b} : Finset (Option H)) ⊆ J.reads (J.each_holder b).choose := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> [exact hb.2; exact ha; exact hb.1]
      have := card_le_card hsub
      rw [J.pair, card_insert_of_notMem (by simp), card_pair (by simpa using hne)] at this
      omega
  have hlow := Fintype.card_le_of_injective f hf
  rw [Fintype.card_option, h3] at hlow
  have : Fintype.card H ≤ 2 := by omega
  interval_cases h : Fintype.card H <;> simp_all [Nat.choose]

/-- **THEOREM** (the shape). `S6b`'s synchronised record of `ι`-slot histories in `d` directions at
pace `log_n V = 9/4`, with legs as in `Legs`: two holders, three slots, three directions. -/
theorem shape {H ι : Type*} [Fintype H] [DecidableEq H] [Fintype ι] [DecidableEq ι] (J : Legs H ι)
    {n d : ℕ} [NeZero n] (hn : 1 < n) (hd : 0 < d) {L : Fin d → ℕ} [∀ X, NeZero (L X)]
    (φ : (ι → ZMod n) → Phase L) {ζ : Fin d → ℂ} (hζ : ∀ X, IsPrimitiveRoot (ζ X) (L X))
    (hsync : ∀ c ∈ univ.image φ, ∀ X,
      Separates (ζ X) (L X) (univ.filter (φ · = c)).card ∧
        NoWinding (ζ X) (univ.filter (φ · = c)).card)
    {r : Phase L} (hr : r ∈ univ.image φ)
    (hsh : SeparationsShared (univ.image φ : Set (Phase L)) (univ.filter (φ · = r)).card)
    (hw : Real.logb n (univ.image φ).card = 9 / 4) :
    Fintype.card H = 2 ∧ Fintype.card ι = 3 ∧ d = 3 := by
  obtain ⟨hV, hW⟩ := isotropy_cover hd φ hζ hsync hr hsh
  rw [Fintype.card_fun, ZMod.card] at hW
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hV0 : (0 : ℝ) < (univ.image φ).card := Nat.cast_pos.2 (card_pos.2 ⟨r, hr⟩)
  have h94 : ((univ.image φ).card ^ 4 : ℝ) = (n : ℝ) ^ 9 := by
    rw [← Real.rpow_logb (by linarith) hn1.ne' hV0, hw, ← Real.rpow_natCast, ← Real.rpow_mul
      (by linarith)]; norm_num
  obtain ⟨h3, hd3⟩ := one_count hn (by rw [← hV]; exact_mod_cast h94) (by rw [← pow_succ, ← hW])
  exact ⟨holders_eq_two J h3, h3, hd3⟩

/-- **THEOREM** (witness). Every hypothesis of `shape` holds at `n = s⁴`, `s ≥ 2`: the legs of
`ThreeSlots.witness` and the readout of `S6b.witness` (each slot modulo `s³`). -/
theorem witness {s : ℕ} [NeZero s] (hs : 2 ≤ s) : ∃ (_ : Legs Bool (Fin 3))
    (φ : (Fin 3 → ZMod (s ^ 4)) → Phase (fun _ : Fin 3 => s ^ 3)), (∀ c ∈ univ.image φ, ∀ _X : Fin 3,
      Separates (Complex.exp (2 * Real.pi * Complex.I / (s ^ 3 : ℕ))) (s ^ 3)
          (univ.filter (φ · = c)).card ∧
        NoWinding (Complex.exp (2 * Real.pi * Complex.I / (s ^ 3 : ℕ)))
          (univ.filter (φ · = c)).card) ∧
    (∃ r ∈ univ.image φ, SeparationsShared (univ.image φ : Set (Phase (fun _ : Fin 3 => s ^ 3)))
      (univ.filter (φ · = r)).card) ∧
    Real.logb (s ^ 4 : ℕ) (univ.image φ).card = 9 / 4 := by
  obtain ⟨J, φ, -, hφ, hsync, r, hr, hsh⟩ := ThreeSlots.witness hs
  have hn : 1 < s ^ 4 := Nat.one_lt_pow (by norm_num) (by omega)
  have hw := (ThreeSlots.nine_fourths_of_registration J hn φ hφ
    (fun _ => Complex.isPrimitiveRoot_exp _ (by positivity)) hsync hr hsh).2.1
  exact ⟨⟨![{some false, some true}, {some false, none}, {some true, none}], by decide, by decide,
    by decide, ⟨0, by decide⟩⟩, φ, hsync, ⟨r, hr, hsh⟩, hw⟩

end DimensionalUnification.EfficientRecord

#print axioms DimensionalUnification.EfficientRecord.merging
#print axioms DimensionalUnification.EfficientRecord.least_merging
#print axioms DimensionalUnification.EfficientRecord.one_count
#print axioms DimensionalUnification.EfficientRecord.holders_eq_two
#print axioms DimensionalUnification.EfficientRecord.shape
#print axioms DimensionalUnification.EfficientRecord.witness
