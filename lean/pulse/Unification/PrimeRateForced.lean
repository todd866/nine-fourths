import Unification.PrimePulse

/-!
# The prime clock rates are forced

A record that adds under multiplication and respects the order of winding counts
is determined by its value at two. The positive scales give the same exact code
as the prime pulse, and the zero scale gives a constant record.
-/

namespace Unification.PrimeRateForced

open PrimePulse

/-- A monotone, completely additive record on the positive integers is a
nonnegative multiple of the logarithm. -/
theorem record_forced_log {E : ℕ → ℝ}
    (hadd : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → E (m * n) = E m + E n)
    (hmono : MonotoneOn E (Set.Ici 1)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ, 1 ≤ n → E n = c * Real.log n := by
  have hone : E 1 = 0 := by
    have h := hadd 1 1 le_rfl le_rfl
    rw [one_mul] at h
    linarith
  have hpow {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : E (n ^ k) = (k : ℝ) * E n := by
    induction k with
    | zero => simp [hone]
    | succ k ih =>
      rw [pow_succ, hadd _ _ (one_le_pow₀ hn) hn, ih, Nat.cast_succ, add_mul, one_mul]
  have htwo : 0 ≤ E 2 := by
    rw [← hone]
    exact hmono (Set.mem_Ici.mpr le_rfl) (by decide) (by decide)
  have hlogtwo : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨E 2 / Real.log 2, div_nonneg htwo hlogtwo.le, ?_⟩
  intro n hn
  let x := Real.log (n : ℝ) / Real.log 2
  have hx : 0 ≤ x := div_nonneg (Real.log_natCast_nonneg n) hlogtwo.le
  have hxlog : x * Real.log 2 = Real.log (n : ℝ) := div_mul_cancel₀ _ hlogtwo.ne'
  have hcompare {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (i j : ℕ)
      (h : (i : ℝ) * Real.log a ≤ (j : ℝ) * Real.log b) :
      (i : ℝ) * E a ≤ (j : ℝ) * E b := by
    have ha' : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
    have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
    rw [← Real.log_pow, ← Real.log_pow] at h
    have hle := (Real.log_le_log_iff (pow_pos ha' i) (pow_pos hb' j)).mp h
    rw [← Nat.cast_pow, ← Nat.cast_pow] at hle
    rw [← hpow ha i, ← hpow hb j]
    exact hmono (one_le_pow₀ ha) (one_le_pow₀ hb) (Nat.cast_le.mp hle)
  -- The powers 2^b and 2^(b+1) bracket n^k, where b is the floor of k*x.
  have hbound (k : ℕ) : (k : ℝ) * |E n - x * E 2| ≤ E 2 := by
    let b := ⌊(k : ℝ) * x⌋₊
    have hlo : (b : ℝ) ≤ (k : ℝ) * x := Nat.floor_le (mul_nonneg (by positivity) hx)
    have hhi : (k : ℝ) * x < (b : ℝ) + 1 := Nat.lt_floor_add_one _
    have hle₁ := mul_le_mul_of_nonneg_right hlo hlogtwo.le
    have hle₂ := mul_le_mul_of_nonneg_right hhi.le hlogtwo.le
    rw [mul_assoc, hxlog] at hle₁
    rw [mul_assoc, hxlog, ← Nat.cast_succ] at hle₂
    have hE₁ := hcompare (show 1 ≤ 2 by decide) hn b k hle₁
    have hE₂ := hcompare hn (show 1 ≤ 2 by decide) k (b + 1) hle₂
    rw [Nat.cast_succ, add_mul, one_mul] at hE₂
    have hx₁ := mul_le_mul_of_nonneg_right hlo htwo
    have hx₂ := mul_le_mul_of_nonneg_right hhi.le htwo
    rw [mul_assoc] at hx₁
    rw [mul_assoc, add_mul, one_mul] at hx₂
    have habs : |(k : ℝ) * (E n - x * E 2)| ≤ E 2 := by
      rw [mul_sub, abs_le]
      constructor <;> linarith
    simpa only [abs_mul, abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k)] using habs
  have heq : E n = x * E 2 := by
    by_contra h
    have hpos : 0 < |E n - x * E 2| := abs_pos.mpr (sub_ne_zero.mpr h)
    obtain ⟨k, hk⟩ := exists_nat_gt (E 2 / |E n - x * E 2|)
    exact (not_lt_of_ge (hbound k)) ((div_lt_iff₀ hpos).mp hk)
  calc
    E n = x * E 2 := heq
    _ = E 2 / Real.log 2 * Real.log n := by dsimp [x]; ring

/-- Calibrating at one prime determines the record at every prime. -/
theorem one_calibration_fixes_all {E : ℕ → ℝ}
    (hadd : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → E (m * n) = E m + E n)
    (hmono : MonotoneOn E (Set.Ici 1)) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    E q = E p * Real.log q / Real.log p := by
  obtain ⟨c, _, hc⟩ := record_forced_log hadd hmono
  rw [hc p hp.pos, hc q hq.pos]
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  field_simp [(Real.log_pos hp').ne']

/-- The completely additive, monotone records are exactly the nonnegative
scalings of the prime pulse. The pulse itself corresponds to scale one. -/
theorem primePulse_record_is_forced (E : ℕ → ℝ) :
    ((∀ m n : ℕ, 1 ≤ m → 1 ≤ n → E (m * n) = E m + E n) ∧
      MonotoneOn E (Set.Ici 1)) ↔
    ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ+, E n = c * primePulse.record n := by
  constructor
  · rintro ⟨hadd, hmono⟩
    obtain ⟨c, hc, h⟩ := record_forced_log hadd hmono
    exact ⟨c, hc, fun n => by rw [primePulse_record_eq_log]; exact h n n.pos⟩
  · rintro ⟨c, hc, h⟩
    have hlog (n : ℕ) (hn : 1 ≤ n) : E n = c * Real.log n := by
      let p : ℕ+ := ⟨n, hn⟩
      change E p = c * Real.log (p : ℝ)
      exact (h p).trans (congrArg (c * ·) (primePulse_record_eq_log p))
    refine ⟨?_, ?_⟩
    · intro m n hm hn
      rw [hlog (m * n) (Nat.mul_pos hm hn), hlog m hm, hlog n hn, Nat.cast_mul,
        Real.log_mul (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm))
          (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)), mul_add]
    · intro m hm n hn hmn
      rw [hlog m hm, hlog n hn]
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hmn)) hc

/-- A positive scale preserves the prime pulse's exact code, which identifies
each positive winding count uniquely. -/
theorem primePulse_record_code_of_pos_scale {E : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ n : ℕ+, E n = c * primePulse.record n) (m n : ℕ+) :
    E m = E n ↔ primePulse.code m n := by
  rw [h m, h n, mul_right_inj' hc.ne', primePulse.code_iff]

/-- The number of prime factors counted with multiplicity is completely additive
on the positive integers. Its equal values at two and three rule out every
logarithmic scale. -/
theorem monotone_needed :
    ∃ E : ℕ → ℝ, (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → E (m * n) = E m + E n) ∧
      ¬ ∃ c : ℝ, ∀ n : ℕ, 1 ≤ n → E n = c * Real.log n := by
  refine ⟨fun n => n.primeFactorsList.length, ?_, ?_⟩
  · intro m n hm hn
    have hlen := (Nat.perm_primeFactorsList_mul (Nat.ne_of_gt hm) (Nat.ne_of_gt hn)).length_eq
    rw [List.length_append] at hlen
    change ((m * n).primeFactorsList.length : ℝ) =
      (m.primeFactorsList.length : ℝ) + (n.primeFactorsList.length : ℝ)
    exact_mod_cast hlen
  · rintro ⟨c, hc⟩
    have hprime {p : ℕ} (hp : p.Prime) : (p.primeFactorsList.length : ℝ) = 1 := by
      simp [Nat.primeFactorsList_prime hp]
    have htwo := (hprime Nat.prime_two).symm.trans (hc 2 (by decide))
    have hthree := (hprime Nat.prime_three).symm.trans (hc 3 (by decide))
    have hc₀ : c ≠ 0 := by
      rintro rfl
      simp at htwo
    have heq := (mul_right_inj' hc₀).mp (htwo.symm.trans hthree)
    exact (Real.log_lt_log (by norm_num) (show (2 : ℝ) < 3 by norm_num)).ne heq

/-- Erdős's version: monotonicity and additivity on coprime pairs of positive
integers already force a nonnegative logarithmic scale. -/
theorem record_forced_log_of_coprime {E : ℕ → ℝ}
    (hadd : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → m.Coprime n → E (m * n) = E m + E n)
    (hmono : MonotoneOn E (Set.Ici 1)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ, 1 ≤ n → E n = c * Real.log n := by
  apply record_forced_log _ hmono
  intro a b ha hb
  let T := a * b
  let D := 2 * T
  let d := |E T - (E a + E b)|
  have hT : 1 ≤ T := Nat.mul_pos ha hb
  have hD : 2 ≤ D := by dsimp [D]; omega
  have haT : a ∣ T := dvd_mul_right _ _
  have hbT : b ∣ T := dvd_mul_left _ _
  have hb_le : b ≤ T := Nat.le_mul_of_pos_left _ ha
  have mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : E m ≤ E n :=
    hmono (Set.mem_Ici.mpr hm) (Set.mem_Ici.mpr (hm.trans hmn)) hmn
  have add_succ {n y : ℕ} (hn : 1 ≤ n) (hdiv : n ∣ y) :
      E (n * (y + 1)) = E n + E (y + 1) :=
    hadd n (y + 1) hn (Nat.succ_pos _) ((Nat.coprime_add_iff_right hdiv).mpr (by simp))
  -- Both offsets are one modulo T. Their records bracket the contribution
  -- of either a single factor T or the two factors a and b.
  have step (k : ℕ) (hk : 1 ≤ k) : E (D * k) + d ≤ E (D * (k + 1)) := by
    let x := D * k
    have hx : 1 ≤ x := Nat.mul_pos (by omega) hk
    have hdvd : T ∣ x := ⟨2 * k, by dsimp [x, D]; ring⟩
    have hdvd' : T ∣ x + T := dvd_add hdvd dvd_rfl
    have hmid : a ∣ b * x + T :=
      dvd_add (dvd_mul_of_dvd_right (haT.trans hdvd) b) haT
    have hlo : b * (x + 1) ≤ b * x + T + 1 := by rw [Nat.mul_add, Nat.mul_one]; omega
    have hhi : b * x + T + 1 ≤ b * (x + T + 1) := by
      calc
        b * x + T + 1 = b * x + (T + 1) := by ring
        _ ≤ b * x + b * (T + 1) :=
          Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hb) _
        _ = _ := by ring
    have h₁ := mono (Nat.mul_pos hb (Nat.succ_pos x)) hlo
    have h₂ := mono (show 1 ≤ b * x + T + 1 by omega) hhi
    have hlo' : T * (x + 1) ≤ a * (b * x + T + 1) := by
      simpa only [T, Nat.mul_assoc] using Nat.mul_le_mul_left a hlo
    have hhi' : a * (b * x + T + 1) ≤ T * (x + T + 1) := by
      simpa only [T, Nat.mul_assoc] using Nat.mul_le_mul_left a hhi
    have h₃ := mono (Nat.mul_pos hT (Nat.succ_pos x)) hlo'
    have h₄ := mono (Nat.mul_pos ha (Nat.succ_pos (b * x + T))) hhi'
    rw [add_succ hb (hbT.trans hdvd)] at h₁
    rw [add_succ hb (hbT.trans hdvd')] at h₂
    rw [add_succ hT hdvd, add_succ ha hmid] at h₃
    rw [add_succ ha hmid, add_succ hT hdvd'] at h₄
    have hstart := mono hx (show x ≤ x + 1 by omega)
    have hend := mono (Nat.succ_pos (x + T)) (show x + T + 1 ≤ D * (k + 1) by
      rw [Nat.mul_succ]
      change x + T + 1 ≤ x + D
      dsimp [D]
      omega)
    have hgap : d ≤ E (D * (k + 1)) - E x :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have steps (k : ℕ) (hk : 1 ≤ k) (j : ℕ) :
      E (D * k) + (j : ℝ) * d ≤ E (D * (k + j)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := step (k + j) (by omega)
      rw [Nat.cast_succ, add_mul, one_mul, ← Nat.add_assoc]
      linarith
  -- Any positive defect would grow by d at every step. An interval from
  -- the odd integer n = D*(j+1)+1 to 2*n contains j such steps but costs E 2.
  by_contra hne
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨j, hj⟩ := exists_nat_gt (E 2 / d)
  let n := D * (j + 1) + 1
  have hn : 1 ≤ n := Nat.succ_pos _
  have hstart : n ≤ D * (j + 2) := by
    change D * (j + 1) + 1 ≤ D * (j + 2)
    rw [Nat.mul_succ D (j + 1)]
    omega
  have hend : D * (j + 2 + j) ≤ 2 * n := by dsimp [n]; nlinarith
  have he := add_succ (show 1 ≤ 2 by decide) (show 2 ∣ D * (j + 1) from
    dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  change E (2 * n) = E 2 + E n at he
  have hsum := steps (j + 2) (by omega) j
  have hleft := mono hn hstart
  have hright := mono (Nat.mul_pos (by omega : 0 < D) (by omega)) hend
  have hlarge := (div_lt_iff₀ hd).mp hj
  linarith

end Unification.PrimeRateForced
