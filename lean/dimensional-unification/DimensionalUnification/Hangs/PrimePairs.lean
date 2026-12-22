import DimensionalUnification.Hangs.ThreeSlots

/-!
# Two holders, from the prime substrate (premises 0, 4, 6)

`ThreeSlots.Registration` assumes two holders; `EfficientRecord.shape` derives them, but from the
pace `9/4`, the exponent of a three-index job. Here they come from the primes. Prime mode `p` is
the unit signal `e^{-i t log p}` (premise 4); `t` labels the whole's reversible history, not a
clock. A registration is exact (premise 0) and its holders share time only as far as they register
each other (premise 6), so its holders share one exact phase at some `t ≠ 0`.

* `pair_aligns`: two distinct primes share an exact phase, at `t = 2π/(log q − log p)`.
* `no_triple_aligns`: three never do. Equal phases give `t(log q − log p) = 2πa`,
  `t(log r − log p) = 2πb`, `a ≠ 0`, so `q^b p^(a−b) = r^a` in `ℚ`; the `r`-adic valuation
  gives `a = 0`. Three modes only approach alignment (Kronecker), never reach it.
* `Aligned.card_le_two`, `aligned_pair`: a shared-phase set of prime modes has at most two members,
  and two is attained. The record is the third leg: no third prime shares that phase.
* `nine_fourths_of_primes`: `ThreeSlots`'s registration with `two_holders` replaced by prime modes
  in exact phase. Two holders is a conclusion (at most two from the primes, at least two from the
  merging record's summed slot), then three slots and `w = 9/4`. Neither `3` nor `9/4` is an input.

**NAMED HYPOTHESIS** `PrimeRegistration.mode`, `aligned`: each holder is one prime mode, distinct
holders distinct primes, and the holders share one exact phase at some `t ≠ 0`. That a registering
system is a single prime mode (not a combination of modes) is the identification, and is assumed.
The legs-to-slots bridge, the resolutions, `S6b`'s synchronisation and `SeparationsShared` stay as
in `ThreeSlots`. No metric, position, light cone or clock.
-/

namespace DimensionalUnification.PrimePairs

open Complex Finset DimensionalUnification.S6b DimensionalUnification.ThreeSlots

/-- Prime mode `p` at label `t` of the whole's reversible history. -/
noncomputable def signal (p : ℕ) (t : ℝ) : ℂ := exp (-((t * Real.log p : ℝ) : ℂ) * I)

theorem signal_eq_iff {p q : ℕ} {t : ℝ} :
    signal p t = signal q t ↔ ∃ k : ℤ, t * (Real.log q - Real.log p) = 2 * Real.pi * k := by
  rw [signal, signal, exp_eq_exp_iff_exists_int, mul_sub]
  generalize t * Real.log p = x; generalize t * Real.log q = y
  refine exists_congr fun k => ⟨fun h => ?_, fun h => ?_⟩
  · have := congrArg im h; simp at this; linarith
  · apply Complex.ext <;> simp; linarith

theorem log_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Real.log q - Real.log p ≠ 0 := fun h => hpq <| by
  exact Nat.cast_injective (R := ℝ) (Real.log_injOn_pos (Set.mem_Ioi.2 (Nat.cast_pos.2 hp.pos))
    (Set.mem_Ioi.2 (Nat.cast_pos.2 hq.pos)) (by linarith))

/-- **THEOREM** (pairs align). Two distinct primes share an exact phase at some `t ≠ 0`. -/
theorem pair_aligns {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ∃ t : ℝ, t ≠ 0 ∧ signal p t = signal q t := by
  have h := log_ne hp hq hpq
  refine ⟨2 * Real.pi / (Real.log q - Real.log p), div_ne_zero (by positivity) h,
    signal_eq_iff.2 ⟨1, by field_simp; simp⟩⟩

/-- Unique factorisation: `b log q + (a − b) log p = a log r` for distinct primes forces `a = 0`. -/
theorem no_relation {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (hqr : q ≠ r) {a b : ℤ} (h : b * Real.log q + (a - b) * Real.log p = a * Real.log r) : a = 0 := by
  have := Fact.mk hr
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hpos : ∀ {x : ℕ}, x.Prime → (0 : ℝ) < x := fun hx => by exact_mod_cast hx.pos
  have hQ : (q : ℚ) ^ b * (p : ℚ) ^ (a - b) = (r : ℚ) ^ a := by
    refine Rat.cast_injective (α := ℝ) (Real.log_injOn_pos ?_ ?_ ?_)
    · simp only [Rat.cast_mul, Rat.cast_zpow, Rat.cast_natCast]
      exact Set.mem_Ioi.2 (mul_pos (zpow_pos (hpos hq) _) (zpow_pos (hpos hp) _))
    · simp only [Rat.cast_zpow, Rat.cast_natCast]; exact Set.mem_Ioi.2 (zpow_pos (hpos hr) _)
    · simp only [Rat.cast_mul, Rat.cast_zpow, Rat.cast_natCast]
      rw [Real.log_mul (zpow_pos (hpos hq) _).ne' (zpow_pos (hpos hp) _).ne', Real.log_zpow,
        Real.log_zpow, Real.log_zpow, Int.cast_sub, h]
  have hv := congrArg (padicValRat r) hQ
  have hz : ∀ {x : ℕ}, x.Prime → x ≠ r → padicValRat r x = 0 := fun hx hxr => by
    rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd fun hd =>
      hxr ((Nat.prime_dvd_prime_iff_eq hr hx).1 hd).symm]; simp
  rw [padicValRat.mul (zpow_ne_zero _ hq0) (zpow_ne_zero _ hp0), padicValRat.zpow,
    padicValRat.zpow, padicValRat.zpow, hz hq hqr, hz hp hpr, padicValRat.self hr.one_lt] at hv
  simpa using hv.symm

/-- **THEOREM** (triples never align). No three distinct primes share an exact phase at `t ≠ 0`. -/
theorem no_triple_aligns {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) {t : ℝ} (ht : t ≠ 0) :
    ¬ (signal p t = signal q t ∧ signal p t = signal r t) := by
  rintro ⟨h1, h2⟩
  obtain ⟨a, ha⟩ := signal_eq_iff.1 h1
  obtain ⟨b, hb⟩ := signal_eq_iff.1 h2
  have ha0 : a ≠ 0 := by
    rintro rfl; simp at ha; exact log_ne hp hq hpq (ha.resolve_left ht)
  refine ha0 (no_relation hp hq hr hpr hqr (b := b) (mul_left_cancel₀ ht ?_))
  linear_combination (b : ℝ) * ha - (a : ℝ) * hb

/-- A shared-phase registration among a set of prime modes: one exact phase at some `t ≠ 0`. -/
def Aligned (P : Finset ℕ) : Prop :=
  (∀ p ∈ P, p.Prime) ∧ ∃ t : ℝ, t ≠ 0 ∧ ∀ p ∈ P, ∀ q ∈ P, signal p t = signal q t

/-- **THEOREM** (at most two holders). -/
theorem Aligned.card_le_two {P : Finset ℕ} (h : Aligned P) : P.card ≤ 2 := by
  by_contra hc
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := (two_lt_card (s := P)).1 (by omega)
  obtain ⟨hpr', t, ht, hal⟩ := h
  exact no_triple_aligns (hpr' p hp) (hpr' q hq) (hpr' r hr) hpq hpr hqr ht
    ⟨hal p hp q hq, hal p hp r hr⟩

/-- **THEOREM** (two is attained). -/
theorem aligned_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Aligned {p, q} ∧ ({p, q} : Finset ℕ).card = 2 := by
  obtain ⟨t, ht, h⟩ := pair_aligns hp hq hpq
  refine ⟨⟨by simp [hp, hq], t, ht, by simp [h]⟩, card_pair hpq⟩

/-- `ThreeSlots.Registration` with `two_holders` replaced by the NAMED HYPOTHESIS that the holders
are distinct prime modes in exact phase. -/
structure PrimeRegistration (H ι : Type*) [Fintype H] (n : ℕ) where
  reads : ι → Finset (Option H)
  res : ι → ℕ
  res_dvd : ∀ i, res i ∣ n
  pair : ∀ i, (reads i).card = 2
  bundled : Function.Injective reads
  carried : ∀ i, none ∈ reads i ↔ res i = n
  each_holder : ∀ h, ∃ i, some h ∈ reads i ∧ none ∈ reads i
  merges : ∃ x y : ι → ZMod n, x ≠ y ∧
    ∀ i, ZMod.castHom (res_dvd i) (ZMod (res i)) (x i) = ZMod.castHom (res_dvd i) _ (y i)
  /-- Each holder is one prime mode; distinct holders, distinct primes. -/
  mode : H → ℕ
  mode_inj : Function.Injective mode
  /-- The holders share one exact phase (premises 0 and 6). -/
  aligned : Aligned (univ.image mode)

variable {H ι : Type*} [Fintype H] [DecidableEq H] {n : ℕ}

/-- **THEOREM** (two holders). At most two from the primes; at least two because the merging
record leaves a slot passed between two holders (`ThreeSlots.Registration.summed_slot`). -/
theorem PrimeRegistration.two_holders (P : PrimeRegistration H ι n) : Fintype.card H = 2 := by
  refine le_antisymm ?_ ?_
  · simpa [card_image_of_injective _ P.mode_inj] using P.aligned.card_le_two
  · -- the summed-slot argument of `ThreeSlots`, which does not use two holders
    obtain ⟨k, hk⟩ : ∃ k, none ∉ P.reads k := by
      obtain ⟨x, y, hxy, h⟩ := P.merges
      by_contra hall; simp only [not_exists, not_not] at hall
      refine hxy (funext fun i => ?_)
      have hi := h i; revert hi
      generalize P.res_dvd i = hd
      generalize hr : P.res i = r at hd ⊢
      have hrn := (P.carried i).1 (hall i); rw [hr] at hrn; subst hrn
      simp [Subsingleton.elim (ZMod.castHom hd (ZMod n)) (RingHom.id _)]
    have := card_le_card (show P.reads k ⊆ univ.image some from fun o ho => by
      cases o <;> simp_all)
    rw [P.pair, card_image_of_injective _ (Option.some_injective H), card_univ] at this
    exact this

/-- The `ThreeSlots` registration, its `two_holders` now a theorem. -/
def PrimeRegistration.toRegistration (P : PrimeRegistration H ι n) : Registration H ι n :=
  { P with two_holders := P.two_holders }

/-- **THEOREM** (two holders, three slots, `9/4`, from the primes). No hypothesis names `3`,
`9/4` or the number of holders. One `2` is left: `pair`, a slot is passed between two legs. -/
theorem nine_fourths_of_primes {m : ℕ} [NeZero n] (P : PrimeRegistration H (Fin m) n) (hn : 1 < n)
    {L : Fin m → ℕ} [∀ X, NeZero (L X)] (φ : (Fin m → ZMod n) → Phase L)
    (hφ : ∀ x y, φ x = φ y ↔ P.toRegistration.record x = P.toRegistration.record y)
    {ζ : Fin m → ℂ} (hζ : ∀ X, IsPrimitiveRoot (ζ X) (L X))
    (hsync : ∀ c ∈ univ.image φ, ∀ X,
      Separates (ζ X) (L X) (univ.filter (φ · = c)).card ∧
        NoWinding (ζ X) (univ.filter (φ · = c)).card)
    {r : Phase L} (hr : r ∈ univ.image φ)
    (hsh : SeparationsShared (univ.image φ : Set (Phase L)) (univ.filter (φ · = r)).card) :
    Fintype.card H = 2 ∧ m = 3 ∧ Real.logb n (univ.image φ).card = 9 / 4 :=
  have h := nine_fourths_of_registration P.toRegistration hn φ hφ hζ hsync hr hsh
  ⟨P.two_holders, h.1, h.2.1⟩

/-- **THEOREM** (witness). Holders the modes `2` and `3`, the legs, resolutions and readout of
`ThreeSlots.witness`: every hypothesis of `nine_fourths_of_primes` holds at `n = s⁴`. -/
theorem witness {s : ℕ} [NeZero s] (hs : 2 ≤ s) :
    ∃ (P : PrimeRegistration Bool (Fin 3) (s ^ 4))
      (φ : (Fin 3 → ZMod (s ^ 4)) → Phase (fun _ : Fin 3 => s ^ 3)),
      univ.image P.mode = {2, 3} ∧
      (∀ x y, φ x = φ y ↔ P.toRegistration.record x = P.toRegistration.record y) ∧
      (∀ c ∈ univ.image φ, ∀ _X : Fin 3,
        Separates (Complex.exp (2 * Real.pi * Complex.I / (s ^ 3 : ℕ))) (s ^ 3)
            (univ.filter (φ · = c)).card ∧
          NoWinding (Complex.exp (2 * Real.pi * Complex.I / (s ^ 3 : ℕ)))
            (univ.filter (φ · = c)).card) ∧
      ∃ r ∈ univ.image φ, SeparationsShared (univ.image φ : Set (Phase (fun _ : Fin 3 => s ^ 3)))
        (univ.filter (φ · = r)).card := by
  obtain ⟨J, φ, -, hφ, hsync, hsh⟩ := ThreeSlots.witness hs
  have him : univ.image (fun b : Bool => if b then 3 else 2) = {2, 3} := by decide
  exact ⟨{ J with
      mode := fun b => if b then 3 else 2
      mode_inj := by decide
      aligned := him ▸ (aligned_pair Nat.prime_two Nat.prime_three (by norm_num)).1 },
    φ, him, hφ, hsync, hsh⟩

end DimensionalUnification.PrimePairs

#print axioms DimensionalUnification.PrimePairs.pair_aligns
#print axioms DimensionalUnification.PrimePairs.no_triple_aligns
#print axioms DimensionalUnification.PrimePairs.Aligned.card_le_two
#print axioms DimensionalUnification.PrimePairs.aligned_pair
#print axioms DimensionalUnification.PrimePairs.PrimeRegistration.two_holders
#print axioms DimensionalUnification.PrimePairs.nine_fourths_of_primes
#print axioms DimensionalUnification.PrimePairs.witness
