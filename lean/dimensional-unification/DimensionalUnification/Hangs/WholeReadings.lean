import DimensionalUnification.Hangs.OneRule

/-!
# Area and registration are two readings of one whole

"The joins between things are high-dimensional." (Ian Todd, 22 December 2026.) The core's `area_counts` ties one record, what a
crossing registers, straight to another, the area gained. Here nothing is assumed between the two. Both are read off the whole
that produces them, and each is compared with the whole only.

**The whole.** `W` is what a reversible whole can do, of any size. Independent doings add. The whole's own measure of a doing is
its energy, `E ≥ 0`, and energy adds. A **reading** adds over independent doings, and never falls when the energy grows.

* `one_reading`: a whole has one reading, up to a factor. Every reading is a multiple of the energy.
* `prime_whole`: for the infinite system of prime modes (premise 4) a state is a whole number, the product of the primes that are
  excited, and its energy is `log n`. So a reading of it is `c log n`.
* `OneWhole.area_counts`: if area and registration are both readings of one whole, then area counts what is registered, with one
  constant at every horizon. `OneWhole.einstein_iff_nothing_wasted`: so Einstein's equation holds exactly when nothing is wasted.

**Assumed**: that both are readings of one whole (`OneWhole`), and that some crossing registers something and adds area.
`of_registers`: wherever area counts registrations there is such a whole, so this is as strong as `area_counts` and no weaker.
What changes is where the statement lives. It no longer says that one record equals another. It says that neither falls when the
whole's energy grows, and the equality follows.

**Not shown.** Why area is a reading of the whole. Nor does `OneWhole` say how big the whole is: the one that `of_registers`
finds is only a line of numbers. That the horizons of this world are read off the prime modes is not claimed. `prime_whole` says
what a reading of those modes must be.
-/

namespace DimensionalUnification.WholeReadings

open DimensionalUnification.S6 DimensionalUnification.Chain DimensionalUnification.OneRule
open Matrix

noncomputable section

/-- **One whole, one reading.** What adds over independent doings and never falls as the energy grows is a multiple of the
energy. -/
theorem one_reading {W : Type*} [AddCommMonoid W] (E r : W →+ ℝ) (hE : ∀ w, 0 ≤ E w)
    (hr : ∀ v w, E v ≤ E w → r v ≤ r w) : ∃ c : ℝ, 0 ≤ c ∧ ∀ w, r w = c * E w := by
  have r0 : ∀ w, 0 ≤ r w := fun w => by simpa using hr 0 w (by simpa using hE w)
  by_cases h : ∃ u, 0 < E u
  · obtain ⟨u, hu⟩ := h
    refine ⟨r u / E u, div_nonneg (r0 u) hu.le, fun w => ?_⟩
    -- `n` copies of `w` lie between `k` and `k + 1` copies of `u`
    have key : ∀ n : ℕ, (n : ℝ) * |r w - r u / E u * E w| ≤ r u := fun n => by
      set k := ⌊n * E w / E u⌋₊
      have hq : 0 ≤ n * E w / E u := div_nonneg (mul_nonneg n.cast_nonneg (hE w)) hu.le
      have h1 : (k : ℝ) * E u ≤ n * E w := (le_div_iff₀ hu).1 (Nat.floor_le hq)
      have h2 : n * E w ≤ (k + 1 : ℝ) * E u := ((div_lt_iff₀ hu).1 (Nat.lt_floor_add_one _)).le
      have l1 := hr (k • u) (n • w) (by simpa using h1)
      have l2 := hr (n • w) ((k + 1) • u) (by simpa using h2)
      simp only [map_nsmul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at l1 l2
      have m1 := mul_le_mul_of_nonneg_left h1 (div_nonneg (r0 u) hu.le)
      have m2 := mul_le_mul_of_nonneg_left h2 (div_nonneg (r0 u) hu.le)
      have e : ∀ x : ℝ, r u / E u * (x * E u) = x * r u := fun x => by field_simp
      rw [e] at m1 m2
      rw [← abs_of_nonneg (n.cast_nonneg : (0 : ℝ) ≤ n), ← abs_mul, abs_le]
      constructor <;> nlinarith
    by_contra hne
    have hp : 0 < |r w - r u / E u * E w| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨n, hn⟩ := exists_nat_gt (r u / |r w - r u / E u * E w|)
    exact absurd (key n) (not_le.2 ((div_lt_iff₀ hp).1 hn))
  · push Not at h
    refine ⟨0, le_rfl, fun w => ?_⟩
    rw [zero_mul]
    exact le_antisymm (by simpa using hr w 0 (by simpa using h w)) (r0 w)

/-- **The prime whole has one reading.** A state of all the prime modes is a whole number `n`, with energy `log n`; independent
excitations multiply. A reading that never falls as the energy grows is `c log n`. -/
theorem prime_whole (r : ℕ+ → ℝ) (hmul : ∀ m n, r (m * n) = r m + r n) (hmono : Monotone r) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ n, r n = c * Real.log n := by
  have h1 : r 1 = 0 := by simpa using hmul 1 1
  let E : Additive ℕ+ →+ ℝ :=
    { toFun := fun n => Real.log (n.toMul : ℕ)
      map_zero' := by simp
      map_add' := fun m n => by
        rw [toMul_add, PNat.mul_coe, Nat.cast_mul, Real.log_mul (by simp) (by simp)] }
  let R : Additive ℕ+ →+ ℝ :=
    { toFun := fun n => r n.toMul, map_zero' := h1, map_add' := fun m n => hmul _ _ }
  obtain ⟨c, hc, h⟩ := one_reading E R (fun n => Real.log_natCast_nonneg _) fun m n hmn =>
    hmono (PNat.coe_le_coe _ _ |>.1 (Nat.cast_le.1 ((Real.log_le_log_iff (by simp) (by simp)).1 hmn)))
  exact ⟨c, hc, fun n => h (Additive.ofMul n)⟩

variable {M : Type*} {d : ℕ}

/-- **NAMED ASSUMPTION.** One whole stands behind every horizon. The area a crossing adds and the entropy it registers are both
readings of what the whole does there. Nothing is said between the two. -/
structure OneWhole (F : SpacetimeHorizonField M d) where
  crossing : ∀ x k, IsNull k → Crossing (horizonBath (F.horizon x))
  /-- The heat through the horizon is the heat of clearing the record. -/
  heat_eq : ∀ x k hk, (F.horizon x).deltaQ k = (crossing x k hk).clear.heat
  /-- What the whole can do. -/
  W : Type
  [add : AddCommMonoid W]
  E : W →+ ℝ
  E_nonneg : ∀ w, 0 ≤ E w
  /-- What the whole does at a crossing. -/
  does : ∀ _x k, IsNull k → W
  area : W →+ ℝ
  area_mono : ∀ v w, E v ≤ E w → area v ≤ area w
  area_eq : ∀ x k hk, area (does x k hk) = (F.horizon x).deltaA k
  registers : W →+ ℝ
  registers_mono : ∀ v w, E v ≤ E w → registers v ≤ registers w
  registers_eq : ∀ x k hk, registers (does x k hk) = (crossing x k hk).registered

namespace OneWhole

variable {F : SpacetimeHorizonField M d}

/-- **Area counts what is registered**, because both are readings of one whole. -/
theorem area_counts (O : OneWhole F)
    (hsome : ∃ x k hk, 0 < (O.crossing x k hk).registered ∧ 0 < (F.horizon x).deltaA k) :
    ∃ η : ℝ, 0 < η ∧ ∀ x k hk, η * (F.horizon x).deltaA k = (O.crossing x k hk).registered := by
  let _ := O.add
  obtain ⟨a, ha, hA⟩ := one_reading O.E O.area O.E_nonneg O.area_mono
  obtain ⟨b, hb, hB⟩ := one_reading O.E O.registers O.E_nonneg O.registers_mono
  obtain ⟨x, k, hk, h1, h2⟩ := hsome
  rw [← O.registers_eq, hB] at h1
  rw [← O.area_eq x k hk, hA] at h2
  have hE := O.E_nonneg (O.does x k hk)
  have ha' : 0 < a := pos_of_mul_pos_left h2 hE
  have hb' : 0 < b := pos_of_mul_pos_left h1 hE
  refine ⟨b / a, div_pos hb' ha', fun y l hl => ?_⟩
  rw [← O.registers_eq, ← O.area_eq y l hl, hA, hB]
  field_simp

/-- **The chain, with the whole in the middle.** If one whole is read as area and as registration, then nothing is wasted at any
crossing exactly when Einstein's equation holds, with `G` fixed by the two readings. -/
theorem einstein_iff_nothing_wasted (hd : 3 ≤ d) (O : OneWhole F)
    (hsome : ∃ x k hk, 0 < (O.crossing x k hk).registered ∧ 0 < (F.horizon x).deltaA k) :
    ∃ η : ℝ, 0 < η ∧ ((∀ x k hk, (O.crossing x k hk).waste = 0) ↔
      ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d + Λ • minkowskiMatrix d =
          (8 * Real.pi * newtonG F.ħ η) • F.T x) := by
  obtain ⟨η, hη, h⟩ := O.area_counts hsome
  let S : Registers (withEta F η hη) := { crossing := O.crossing, heat_eq := O.heat_eq, area_counts := h }
  exact ⟨η, hη, S.einstein_iff_nothing_wasted hd⟩

/-- **As strong as `area_counts`, and no weaker.** Wherever area counts what crossings register, there is such a whole. -/
theorem of_registers (R : Registers F) (h0 : ∀ x k hk, 0 ≤ (R.crossing x k hk).registered) :
    ∃ O : OneWhole F, O.crossing = R.crossing := by
  let area : ({w : ℝ // 0 ≤ w}) →+ ℝ := { toFun := (↑), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hη := F.η_pos
  have hA : ∀ x k (hk : IsNull k), 0 ≤ (F.horizon x).deltaA k := fun x k hk =>
    nonneg_of_mul_nonneg_right (R.area_counts x k hk ▸ h0 x k hk) hη
  exact ⟨{ crossing := R.crossing
           heat_eq := R.heat_eq
           W := {w : ℝ // 0 ≤ w}
           E := area
           E_nonneg := fun w => w.2
           does := fun x k hk => ⟨_, hA x k hk⟩
           area := area
           area_mono := fun _ _ h => h
           area_eq := fun _ _ _ => rfl
           registers := (AddMonoidHom.mulLeft F.η).comp area
           registers_mono := fun _ _ h => mul_le_mul_of_nonneg_left h hη.le
           registers_eq := fun x k hk => R.area_counts x k hk }, rfl⟩

end OneWhole

end

end DimensionalUnification.WholeReadings

#print axioms DimensionalUnification.WholeReadings.one_reading
#print axioms DimensionalUnification.WholeReadings.prime_whole
#print axioms DimensionalUnification.WholeReadings.OneWhole.einstein_iff_nothing_wasted
#print axioms DimensionalUnification.WholeReadings.OneWhole.of_registers
