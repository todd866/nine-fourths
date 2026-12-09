import Unification.ZetaHorizon.NewtonMobius
import Mathlib.Tactic

/-!
# Certified finite-box elimination for `q ∈ {2, 3, 5}`

Proves the reflected boolean checker `checkSliceA` sound with respect to
`PassesTraceBound` and `OnCriticalCircle`, then verifies each `a`-slice of the
half-box `a ≥ 0` (and `c ≥ 0` when `a = 0`) by kernel reduction (`decide`),
yielding `TraceForcesCriticalCircle` for `(q, h) ∈ {(2, 20), (3, 28), (5, 56)}`.
-/

namespace Unification.ZetaHorizon

/-- Tail-recursive loop checking whether some degree `j₀ ≤ j < j₀ + rem` violates
`S_j^2 ≤ 36 * q^j`, given the six preceding power sums `(s5, s4, s3, s2, s1, s0)`
ending at `j₀ - 1` and `qpow = q^(j₀ - 1)`. -/
def checkTraceLoop (q : ℕ) (a b c : ℤ) :
    ℕ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool
  | 0, _, _, _, _, _, _, _ => false
  | rem + 1, s5, s4, s3, s2, s1, s0, qpow =>
    let qz : ℤ := q
    let s6 := -(a * s5 + b * s4 + c * s3 + qz * b * s2 + qz * qz * a * s1 + qz * qz * qz * s0)
    let qpow' := qpow * qz
    if decide (36 * qpow' < s6 * s6) then true
    else checkTraceLoop q a b c rem s6 s5 s4 s3 s2 s1 qpow'

theorem checkTraceLoop_sound (q : ℕ) (a b c : ℤ) :
    ∀ (rem j : ℕ), 6 ≤ j →
      checkTraceLoop q a b c rem
        (powerSum q a b c (j - 1)) (powerSum q a b c (j - 2)) (powerSum q a b c (j - 3))
        (powerSum q a b c (j - 4)) (powerSum q a b c (j - 5)) (powerSum q a b c (j - 6))
        ((q : ℤ) ^ (j - 1)) = true →
      ∃ k : ℕ, j ≤ k ∧ k < j + rem ∧ 36 * (q : ℤ) ^ k < (powerSum q a b c k) ^ 2 := by
  intro rem
  induction rem with
  | zero =>
    intro j _ h
    simp [checkTraceLoop] at h
  | succ rem ih =>
    intro j hj h
    unfold checkTraceLoop at h
    have hs6 :
        -(a * powerSum q a b c (j - 1) + b * powerSum q a b c (j - 2) +
          c * powerSum q a b c (j - 3) + (q : ℤ) * b * powerSum q a b c (j - 4) +
          (q : ℤ) * (q : ℤ) * a * powerSum q a b c (j - 5) +
          (q : ℤ) * (q : ℤ) * (q : ℤ) * powerSum q a b c (j - 6)) =
        powerSum q a b c j := by
      obtain ⟨n, rfl⟩ : ∃ n, j = n + 6 := ⟨j - 6, by omega⟩
      simp only [Nat.add_sub_cancel, show n + 6 - 1 = n + 5 by omega,
        show n + 6 - 2 = n + 4 by omega, show n + 6 - 3 = n + 3 by omega,
        show n + 6 - 4 = n + 2 by omega, show n + 6 - 5 = n + 1 by omega, powerSum]
      ring
    have hqpow : (q : ℤ) ^ (j - 1) * (q : ℤ) = (q : ℤ) ^ j := by
      rw [← pow_succ]
      congr 1
      omega
    dsimp only at h
    rw [hs6, hqpow] at h
    by_cases hfail : 36 * (q : ℤ) ^ j < powerSum q a b c j * powerSum q a b c j
    · refine ⟨j, le_rfl, by omega, ?_⟩
      simpa [sq] using hfail
    · simp only [decide_eq_false hfail, Bool.false_eq_true, ↓reduceIte] at h
      have hrec :
          checkTraceLoop q a b c rem
            (powerSum q a b c ((j + 1) - 1)) (powerSum q a b c ((j + 1) - 2))
            (powerSum q a b c ((j + 1) - 3)) (powerSum q a b c ((j + 1) - 4))
            (powerSum q a b c ((j + 1) - 5)) (powerSum q a b c ((j + 1) - 6))
            ((q : ℤ) ^ ((j + 1) - 1)) = true := by
        simpa only [show j + 1 - 1 = j by omega, show j + 1 - 2 = j - 1 by omega,
          show j + 1 - 3 = j - 2 by omega, show j + 1 - 4 = j - 3 by omega,
          show j + 1 - 5 = j - 4 by omega, show j + 1 - 6 = j - 5 by omega] using h
      obtain ⟨k, hk1, hk2, hkf⟩ := ih (j + 1) (by omega) hrec
      exact ⟨k, by omega, by omega, hkf⟩

/-- Fast per-triple certificate check: returns `true` only if either
(i) some degree `4 ≤ j ≤ h` violates `S_j^2 ≤ 36 q^j`, or
(ii) `onCircleTest q a b c = true`.
Checking `S_4, S_5, S_6` first prunes over 85% of the box before calling `onCircleTest`. -/
def checkTriple (q h : ℕ) (a b c : ℤ) : Bool :=
  let qz : ℤ := q
  let q2 := qz * qz
  let q3 := q2 * qz
  let q4 := q2 * q2
  let s1 := -a
  let s2 := a * a - 2 * b
  let s3 := -a * s2 - b * s1 - 3 * c
  let s4 := -a * s3 - b * s2 - c * s1 - 4 * qz * b
  if decide (36 * q4 < s4 * s4) then true
  else
    let q5 := q4 * qz
    let s5 := -a * s4 - b * s3 - c * s2 - qz * b * s1 - 5 * q2 * a
    if decide (36 * q5 < s5 * s5) then true
    else
      let q6 := q5 * qz
      let s6 := -(a * s5 + b * s4 + c * s3 + qz * b * s2 + q2 * a * s1 + q3 * 6)
      if decide (36 * q6 < s6 * s6) then true
      else if onCircleTest q a b c then true
      else checkTraceLoop q a b c (h - 6) s6 s5 s4 s3 s2 s1 q6

theorem checkTriple_sound {q h : ℕ} (hq : 0 < q) (hh : 6 ≤ h) (a b c : ℤ)
    (hchk : checkTriple q h a b c = true) (hpass : PassesTraceBound q a b c h) :
    OnCriticalCircle q a b c := by
  unfold checkTriple at hchk
  dsimp only at hchk
  set qz : ℤ := (q : ℤ)
  set q2 : ℤ := qz * qz
  set q3 : ℤ := q2 * qz
  set q4 : ℤ := q2 * q2
  set s1 : ℤ := -a
  set s2 : ℤ := a * a - 2 * b
  set s3 : ℤ := -a * s2 - b * s1 - 3 * c
  set s4 : ℤ := -a * s3 - b * s2 - c * s1 - 4 * qz * b
  have hs1 : s1 = powerSum q a b c 1 := rfl
  have hs2 : s2 = powerSum q a b c 2 := by rw [powerSum_two]; simp only [s2]; ring
  have hs3 : s3 = powerSum q a b c 3 := by rw [powerSum_three]; simp only [s3, s2, s1]; ring
  have hs4 : s4 = powerSum q a b c 4 := by
    rw [powerSum_four]; simp only [s4, s3, s2, s1, qz]; ring
  have hq4 : q4 = (q : ℤ) ^ 4 := by simp only [q4, q2, qz]; ring
  have h4le : (powerSum q a b c 4) ^ 2 ≤ 36 * (q : ℤ) ^ 4 := hpass 4 (by omega) (by omega)
  have hf4 : ¬ (36 * q4 < s4 * s4) := by rw [hs4, hq4, ← sq]; omega
  rw [ite_eq_right (by simp [hf4])] at hchk
  set q5 : ℤ := q4 * qz
  set s5 : ℤ := -a * s4 - b * s3 - c * s2 - qz * b * s1 - 5 * q2 * a
  have hs5 : s5 = powerSum q a b c 5 := by
    change -a * s4 - b * s3 - c * s2 - qz * b * s1 - 5 * q2 * a = _
    rw [hs4, hs3, hs2, hs1]; simp only [powerSum, q2, qz]; ring
  have hq5 : q5 = (q : ℤ) ^ 5 := by simp only [q5, q4, q2, qz]; ring
  have h5le : (powerSum q a b c 5) ^ 2 ≤ 36 * (q : ℤ) ^ 5 := hpass 5 (by omega) (by omega)
  have hf5 : ¬ (36 * q5 < s5 * s5) := by rw [hs5, hq5, ← sq]; omega
  rw [ite_eq_right (by simp [hf5])] at hchk
  set q6 : ℤ := q5 * qz
  set s6 : ℤ := -(a * s5 + b * s4 + c * s3 + qz * b * s2 + q2 * a * s1 + q3 * 6)
  have hs6 : s6 = powerSum q a b c 6 := by
    change -(a * s5 + b * s4 + c * s3 + qz * b * s2 + q2 * a * s1 + q3 * 6) =
      powerSum q a b c (0 + 6)
    rw [hs5, hs4, hs3, hs2, hs1]; simp only [powerSum, q3, q2, qz]; ring
  have hq6 : q6 = (q : ℤ) ^ 6 := by simp only [q6, q5, q4, q2, qz]; ring
  have h6le : (powerSum q a b c 6) ^ 2 ≤ 36 * (q : ℤ) ^ 6 := hpass 6 (by omega) (by omega)
  have hf6 : ¬ (36 * q6 < s6 * s6) := by rw [hs6, hq6, ← sq]; omega
  rw [ite_eq_right (by simp [hf6])] at hchk
  by_cases hc : onCircleTest q a b c = true
  · exact (onCriticalCircle_iff_onCircleTest hq a b c).mpr hc
  · rw [ite_eq_right hc] at hchk
    rw [hs6, hs5, hs4, hs3, hs2, hs1, hq6] at hchk
    obtain ⟨k, hk1, hk2, hkf⟩ :=
      checkTraceLoop_sound q a b c (h - 6) 7 (by omega) hchk
    have hkle : (powerSum q a b c k) ^ 2 ≤ 36 * (q : ℤ) ^ k :=
      hpass k (by omega) (by omega)
    omega

/-- Tail-recursive checker over `[lo, lo + len)` on `ℤ`. -/
def checkRange (lo : ℤ) : ℕ → (ℤ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => if f lo then checkRange (lo + 1) n f else false

theorem checkRange_sound :
    ∀ (len : ℕ) (lo : ℤ) (f : ℤ → Bool),
      checkRange lo len f = true →
      ∀ x : ℤ, lo ≤ x → x < lo + (len : ℤ) → f x = true := by
  intro len
  induction len with
  | zero =>
    intro lo f _ x hx1 hx2
    omega
  | succ n ih =>
    intro lo f h x hx1 hx2
    unfold checkRange at h
    split at h
    · rename_i hlo
      by_cases hxeq : x = lo
      · rwa [hxeq]
      · exact ih (lo + 1) f h x (by omega) (by omega)
    · simp at h

theorem checkRange_append :
    ∀ (n₁ n₂ : ℕ) (lo : ℤ) (f : ℤ → Bool),
      checkRange lo (n₁ + n₂) f = (checkRange lo n₁ f && checkRange (lo + (n₁ : ℤ)) n₂ f) := by
  intro n₁
  induction n₁ with
  | zero =>
    intro n₂ lo f
    simp [checkRange]
  | succ k ih =>
    intro n₂ lo f
    rw [Nat.succ_add]
    change (if f lo then checkRange (lo + 1) (k + n₂) f else false) =
      ((if f lo then checkRange (lo + 1) k f else false) &&
       checkRange (lo + ((k + 1 : ℕ) : ℤ)) n₂ f)
    cases h : f lo
    · simp
    · simp only [↓reduceIte]
      rw [show lo + ((k + 1 : ℕ) : ℤ) = lo + 1 + (k : ℤ) by push_cast; ring]
      exact ih n₂ (lo + 1) f

/-- Check a sub-slice `[bOff, bOff + bCnt)` of `b` values for a fixed `a ≥ 0`. -/
def checkSliceAB (q h : ℕ) (lim3 a : ℤ) (bOff : ℤ) (bCnt : ℕ) : Bool :=
  let qz : ℤ := q
  let bLo : ℤ := (a * a - 6 * qz) / 2 + bOff
  checkRange bLo bCnt fun b ↦
    let base : ℤ := 3 * a * b - a * a * a
    if decide (a = 0) then
      let cLen : ℕ := (lim3 / 3 + 2).toNat
      checkRange 0 cLen fun c ↦ checkTriple q h a b c
    else
      let cLo : ℤ := (base - lim3) / 3
      let cLen : ℕ := (2 * lim3 / 3 + 3).toNat
      checkRange cLo cLen fun c ↦ checkTriple q h a b c

/-- Check an entire `a`-slice of the trace-bound box (`a ≥ 0`; for `a = 0`, checks `c ≥ 0`). -/
def checkSliceA (q h : ℕ) (lim3 : ℤ) (a : ℤ) : Bool :=
  checkSliceAB q h lim3 a 0 (6 * q + 2)

private theorem checkSliceA_of_two {q h : ℕ} {lim3 a : ℤ} {n₁ n₂ : ℕ}
    (hsum : n₁ + n₂ = 6 * q + 2)
    (h1 : checkSliceAB q h lim3 a 0 n₁ = true)
    (h2 : checkSliceAB q h lim3 a (n₁ : ℤ) n₂ = true) :
    checkSliceA q h lim3 a = true := by
  unfold checkSliceA checkSliceAB at *
  rw [← hsum, checkRange_append]
  simpa [add_zero] using And.intro h1 h2

private theorem checkSliceA_of_four {q h : ℕ} {lim3 a : ℤ} {n : ℕ}
    (hsum : n + n + n + n = 6 * q + 2)
    (h1 : checkSliceAB q h lim3 a 0 n = true)
    (h2 : checkSliceAB q h lim3 a (n : ℤ) n = true)
    (h3 : checkSliceAB q h lim3 a (2 * (n : ℤ)) n = true)
    (h4 : checkSliceAB q h lim3 a (3 * (n : ℤ)) n = true) :
    checkSliceA q h lim3 a = true := by
  unfold checkSliceA checkSliceAB at *
  dsimp only at h1 h2 h3 h4 ⊢
  rw [← hsum, checkRange_append, checkRange_append, checkRange_append]
  have e2 : (a * a - 6 * (q : ℤ)) / 2 + 0 + (n : ℤ) = (a * a - 6 * (q : ℤ)) / 2 + (n : ℤ) := by ring
  have e3 : (a * a - 6 * (q : ℤ)) / 2 + 0 + ((n + n : ℕ) : ℤ) =
      (a * a - 6 * (q : ℤ)) / 2 + 2 * (n : ℤ) := by push_cast; ring
  have e4 : (a * a - 6 * (q : ℤ)) / 2 + 0 + ((n + n + n : ℕ) : ℤ) =
      (a * a - 6 * (q : ℤ)) / 2 + 3 * (n : ℤ) := by push_cast; ring
  rw [e2, e3, e4, h1, h2, h3, h4]
  rfl

theorem checkSliceA_sound {q h : ℕ} {lim3 a : ℤ}
    (hq : 0 < q) (hh : 6 ≤ h) (hlim0 : 0 ≤ lim3) (hlim : 36 * (q : ℤ) ^ 3 < (lim3 + 1) ^ 2)
    (hchk : checkSliceA q h lim3 a = true) :
    ∀ b c : ℤ, (a = 0 → 0 ≤ c) → PassesTraceBound q a b c h → OnCriticalCircle q a b c := by
  intro b c ha0 hpass
  obtain ⟨_, hb_sq, hc_sq⟩ := passesTraceBound_box (by omega : 3 ≤ h) hpass
  -- Bound `b` into `[bLo, bLo + 6*q + 2)`.
  have hb_abs : -(6 * (q : ℤ)) ≤ a ^ 2 - 2 * b ∧ a ^ 2 - 2 * b ≤ 6 * (q : ℤ) := by
    constructor <;> nlinarith
  have hbLo : (a * a - 6 * (q : ℤ)) / 2 ≤ b := by
    have h1 : a * a - 6 * (q : ℤ) ≤ 2 * b := by nlinarith
    omega
  have hbHi : b < (a * a - 6 * (q : ℤ)) / 2 + ((6 * q + 2 : ℕ) : ℤ) := by
    have h1 : 2 * b ≤ a * a + 6 * (q : ℤ) := by nlinarith
    omega
  unfold checkSliceA checkSliceAB at hchk
  simp only [add_zero] at hchk
  have hrow := checkRange_sound (6 * q + 2) ((a * a - 6 * (q : ℤ)) / 2) _ hchk b hbLo hbHi
  -- Bound `|base - 3c| ≤ lim3`.
  have hc_abs : -lim3 ≤ 3 * a * b - a * a * a - 3 * c ∧
      3 * a * b - a * a * a - 3 * c ≤ lim3 := by
    have h1 : (3 * a * b - a * a * a - 3 * c) ^ 2 ≤ 36 * (q : ℤ) ^ 3 := by
      have heq : 3 * a * b - a * a * a - 3 * c = -a ^ 3 + 3 * a * b - 3 * c := by ring
      rwa [heq]
    have h2 : (3 * a * b - a * a * a - 3 * c) ^ 2 < (lim3 + 1) ^ 2 := lt_of_le_of_lt h1 hlim
    constructor <;> nlinarith
  by_cases ha : a = 0
  · rw [ite_eq_left (by simp [ha])] at hrow
    have hc0 : 0 ≤ c := ha0 ha
    have hcHi : c < 0 + (((lim3 / 3 + 2).toNat : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg (by omega)]
      have : -3 * c ≥ -lim3 := by
        have := hc_abs.1
        rw [ha] at this
        linarith
      omega
    have hct := checkRange_sound _ 0 _ hrow c hc0 hcHi
    exact checkTriple_sound hq hh a b c hct hpass
  · rw [ite_eq_right (by simp [ha])] at hrow
    set base : ℤ := 3 * a * b - a * a * a
    have hcLo : (base - lim3) / 3 ≤ c := by omega
    have hcHi : c < (base - lim3) / 3 + (((2 * lim3 / 3 + 3).toNat : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    have hct := checkRange_sound _ ((base - lim3) / 3) _ hrow c hcLo hcHi
    exact checkTriple_sound hq hh a b c hct hpass

/-! ### Certified slices for `q = 2`, `h = 20` (`|a| ≤ 8`, `lim3 = 16`) -/

private theorem q2_slice_0 : checkSliceA 2 20 16 0 = true := by decide
private theorem q2_slice_1 : checkSliceA 2 20 16 1 = true := by decide
private theorem q2_slice_2 : checkSliceA 2 20 16 2 = true := by decide
private theorem q2_slice_3 : checkSliceA 2 20 16 3 = true := by decide
private theorem q2_slice_4 : checkSliceA 2 20 16 4 = true := by decide
private theorem q2_slice_5 : checkSliceA 2 20 16 5 = true := by decide
private theorem q2_slice_6 : checkSliceA 2 20 16 6 = true := by decide
private theorem q2_slice_7 : checkSliceA 2 20 16 7 = true := by decide
private theorem q2_slice_8 : checkSliceA 2 20 16 8 = true := by decide

/-- Every integer reciprocal sextic at `q = 2` passing `S_j^2 ≤ 36 * 2^j` for `1 ≤ j ≤ 20`
has all six complex roots on `|α| = √2`. -/
theorem traceForces_q2 : TraceForcesCriticalCircle 2 20 := by
  have half : ∀ a b c : ℤ, 0 ≤ a → (a = 0 → 0 ≤ c) →
      PassesTraceBound 2 a b c 20 → OnCriticalCircle 2 a b c := by
    intro a b c ha0 hc0 hpass
    have ha_sq : a ^ 2 ≤ 72 := (passesTraceBound_box (by omega) hpass).1
    have ha_le : a ≤ 8 := by nlinarith
    have hcase : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 := by
      omega
    rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checkSliceA_sound (by omega) (by omega) (by omega) (by norm_num) q2_slice_0 b c hc0 hpass
    · exact checkSliceA_sound (by omega) (by omega) (by omega) (by norm_num) q2_slice_1 b c hc0 hpass
    · exact checkSliceA_sound (by omega) (by omega) (by omega) (by norm_num) q2_slice_2 b c hc0 hpass
    · exact checkSliceA_sound (by omega) (by omega) (by omega) (by norm_num) q2_slice_3 b c hc0 hpass
    · exact checkSliceA_sound (by omega) (by omega) (by omega) (by norm_num) q2_slice_4 b c hc0 hpass
    · exact checkSliceA_sound (by omega) (by omega) (by omega) (by norm_num) q2_slice_5 b c hc0 hpass
    · exact checkSliceA_sound (by omega) (by omega) (by omega) (by norm_num) q2_slice_6 b c hc0 hpass
    · exact checkSliceA_sound (by omega) (by omega) (by omega) (by norm_num) q2_slice_7 b c hc0 hpass
    · exact checkSliceA_sound (by omega) (by omega) (by omega) (by norm_num) q2_slice_8 b c hc0 hpass
  intro a b c hpass
  by_cases ha : 0 < a
  · exact half a b c (by omega) (by omega) hpass
  · by_cases ha0 : a = 0
    · by_cases hc : 0 ≤ c
      · exact half a b c (by omega) (fun _ ↦ hc) hpass
      · have hneg := (passesTraceBound_neg_symm 2 a b c 20).mpr hpass
        exact (onCriticalCircle_neg_symm 2 a b c).mp
          (half (-a) b (-c) (by omega) (fun _ ↦ by omega) hneg)
    · have hneg := (passesTraceBound_neg_symm 2 a b c 20).mpr hpass
      exact (onCriticalCircle_neg_symm 2 a b c).mp
        (half (-a) b (-c) (by omega) (by omega) hneg)

/-! ### Certified slices for `q = 3`, `h = 28` (`|a| ≤ 10`, `lim3 = 31`, `bLen = 20 = 10 + 10`) -/

private theorem q3_slice_0 : checkSliceA 3 28 31 0 = true :=
  checkSliceA_of_two (n₁ := 10) (n₂ := 10) rfl (by decide) (by decide)
private theorem q3_slice_1 : checkSliceA 3 28 31 1 = true :=
  checkSliceA_of_two (n₁ := 10) (n₂ := 10) rfl (by decide) (by decide)
private theorem q3_slice_2 : checkSliceA 3 28 31 2 = true :=
  checkSliceA_of_two (n₁ := 10) (n₂ := 10) rfl (by decide) (by decide)
private theorem q3_slice_3 : checkSliceA 3 28 31 3 = true :=
  checkSliceA_of_two (n₁ := 10) (n₂ := 10) rfl (by decide) (by decide)
private theorem q3_slice_4 : checkSliceA 3 28 31 4 = true :=
  checkSliceA_of_two (n₁ := 10) (n₂ := 10) rfl (by decide) (by decide)
private theorem q3_slice_5 : checkSliceA 3 28 31 5 = true :=
  checkSliceA_of_two (n₁ := 10) (n₂ := 10) rfl (by decide) (by decide)
private theorem q3_slice_6 : checkSliceA 3 28 31 6 = true :=
  checkSliceA_of_two (n₁ := 10) (n₂ := 10) rfl (by decide) (by decide)
private theorem q3_slice_7 : checkSliceA 3 28 31 7 = true :=
  checkSliceA_of_two (n₁ := 10) (n₂ := 10) rfl (by decide) (by decide)
private theorem q3_slice_8 : checkSliceA 3 28 31 8 = true :=
  checkSliceA_of_two (n₁ := 10) (n₂ := 10) rfl (by decide) (by decide)
private theorem q3_slice_9 : checkSliceA 3 28 31 9 = true :=
  checkSliceA_of_two (n₁ := 10) (n₂ := 10) rfl (by decide) (by decide)
private theorem q3_slice_10 : checkSliceA 3 28 31 10 = true :=
  checkSliceA_of_two (n₁ := 10) (n₂ := 10) rfl (by decide) (by decide)

/-- Every integer reciprocal sextic at `q = 3` passing `S_j^2 ≤ 36 * 3^j` for `1 ≤ j ≤ 28`
has all six complex roots on `|α| = √3`. -/
theorem traceForces_q3 : TraceForcesCriticalCircle 3 28 := by
  have half : ∀ a b c : ℤ, 0 ≤ a → (a = 0 → 0 ≤ c) →
      PassesTraceBound 3 a b c 28 → OnCriticalCircle 3 a b c := by
    intro a b c ha0 hc0 hpass
    have ha_sq : a ^ 2 ≤ 108 := (passesTraceBound_box (by omega) hpass).1
    have ha_le : a ≤ 10 := by nlinarith
    have hcase : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨
        a = 8 ∨ a = 9 ∨ a = 10 := by omega
    rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checkSliceA_sound (by omega) (by omega) (by omega) (by norm_num) q3_slice_0 b c hc0 hpass
    · exact checkSliceA_sound (by omega) (by omega) (by omega) (by norm_num) q3_slice_1 b c hc0 hpass
    · exact checkSliceA_sound (by omega) (by omega) (by omega) (by norm_num) q3_slice_2 b c hc0 hpass
    · exact checkSliceA_sound (by omega) (by omega) (by omega) (by norm_num) q3_slice_3 b c hc0 hpass
    · exact checkSliceA_sound (by omega) (by omega) (by omega) (by norm_num) q3_slice_4 b c hc0 hpass
    · exact checkSliceA_sound (by omega) (by omega) (by omega) (by norm_num) q3_slice_5 b c hc0 hpass
    · exact checkSliceA_sound (by omega) (by omega) (by omega) (by norm_num) q3_slice_6 b c hc0 hpass
    · exact checkSliceA_sound (by omega) (by omega) (by omega) (by norm_num) q3_slice_7 b c hc0 hpass
    · exact checkSliceA_sound (by omega) (by omega) (by omega) (by norm_num) q3_slice_8 b c hc0 hpass
    · exact checkSliceA_sound (by omega) (by omega) (by omega) (by norm_num) q3_slice_9 b c hc0 hpass
    · exact checkSliceA_sound (by omega) (by omega) (by omega) (by norm_num) q3_slice_10 b c hc0 hpass
  intro a b c hpass
  by_cases ha : 0 < a
  · exact half a b c (by omega) (by omega) hpass
  · by_cases ha0 : a = 0
    · by_cases hc : 0 ≤ c
      · exact half a b c (by omega) (fun _ ↦ hc) hpass
      · have hneg := (passesTraceBound_neg_symm 3 a b c 28).mpr hpass
        exact (onCriticalCircle_neg_symm 3 a b c).mp
          (half (-a) b (-c) (by omega) (fun _ ↦ by omega) hneg)
    · have hneg := (passesTraceBound_neg_symm 3 a b c 28).mpr hpass
      exact (onCriticalCircle_neg_symm 3 a b c).mp
        (half (-a) b (-c) (by omega) (by omega) hneg)

/-! ### Certified slices for `q = 5`, `h = 56` (`|a| ≤ 13`, `lim3 = 67`, `bLen = 32 = 8+8+8+8`) -/

private theorem q5_slice_0 : checkSliceA 5 56 67 0 = true :=
  checkSliceA_of_four (n := 8) rfl (by decide) (by decide) (by decide) (by decide)
private theorem q5_slice_1 : checkSliceA 5 56 67 1 = true :=
  checkSliceA_of_four (n := 8) rfl (by decide) (by decide) (by decide) (by decide)
private theorem q5_slice_2 : checkSliceA 5 56 67 2 = true :=
  checkSliceA_of_four (n := 8) rfl (by decide) (by decide) (by decide) (by decide)
private theorem q5_slice_3 : checkSliceA 5 56 67 3 = true :=
  checkSliceA_of_four (n := 8) rfl (by decide) (by decide) (by decide) (by decide)
private theorem q5_slice_4 : checkSliceA 5 56 67 4 = true :=
  checkSliceA_of_four (n := 8) rfl (by decide) (by decide) (by decide) (by decide)
private theorem q5_slice_5 : checkSliceA 5 56 67 5 = true :=
  checkSliceA_of_four (n := 8) rfl (by decide) (by decide) (by decide) (by decide)
private theorem q5_slice_6 : checkSliceA 5 56 67 6 = true :=
  checkSliceA_of_four (n := 8) rfl (by decide) (by decide) (by decide) (by decide)
private theorem q5_slice_7 : checkSliceA 5 56 67 7 = true :=
  checkSliceA_of_four (n := 8) rfl (by decide) (by decide) (by decide) (by decide)
private theorem q5_slice_8 : checkSliceA 5 56 67 8 = true :=
  checkSliceA_of_four (n := 8) rfl (by decide) (by decide) (by decide) (by decide)
private theorem q5_slice_9 : checkSliceA 5 56 67 9 = true :=
  checkSliceA_of_four (n := 8) rfl (by decide) (by decide) (by decide) (by decide)
private theorem q5_slice_10 : checkSliceA 5 56 67 10 = true :=
  checkSliceA_of_four (n := 8) rfl (by decide) (by decide) (by decide) (by decide)
private theorem q5_slice_11 : checkSliceA 5 56 67 11 = true :=
  checkSliceA_of_four (n := 8) rfl (by decide) (by decide) (by decide) (by decide)
private theorem q5_slice_12 : checkSliceA 5 56 67 12 = true :=
  checkSliceA_of_four (n := 8) rfl (by decide) (by decide) (by decide) (by decide)
private theorem q5_slice_13 : checkSliceA 5 56 67 13 = true :=
  checkSliceA_of_four (n := 8) rfl (by decide) (by decide) (by decide) (by decide)

/-- Every integer reciprocal sextic at `q = 5` passing `S_j^2 ≤ 36 * 5^j` for `1 ≤ j ≤ 56`
has all six complex roots on `|α| = √5`. -/
theorem traceForces_q5 : TraceForcesCriticalCircle 5 56 := by
  have half : ∀ a b c : ℤ, 0 ≤ a → (a = 0 → 0 ≤ c) →
      PassesTraceBound 5 a b c 56 → OnCriticalCircle 5 a b c := by
    intro a b c ha0 hc0 hpass
    have ha_sq : a ^ 2 ≤ 180 := (passesTraceBound_box (by omega) hpass).1
    have ha_le : a ≤ 13 := by nlinarith
    have hcase : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨
        a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 := by omega
    rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl
    · exact checkSliceA_sound (by omega) (by omega) (by omega) (by norm_num) q5_slice_0 b c hc0 hpass
    · exact checkSliceA_sound (by omega) (by omega) (by omega) (by norm_num) q5_slice_1 b c hc0 hpass
    · exact checkSliceA_sound (by omega) (by omega) (by omega) (by norm_num) q5_slice_2 b c hc0 hpass
    · exact checkSliceA_sound (by omega) (by omega) (by omega) (by norm_num) q5_slice_3 b c hc0 hpass
    · exact checkSliceA_sound (by omega) (by omega) (by omega) (by norm_num) q5_slice_4 b c hc0 hpass
    · exact checkSliceA_sound (by omega) (by omega) (by omega) (by norm_num) q5_slice_5 b c hc0 hpass
    · exact checkSliceA_sound (by omega) (by omega) (by omega) (by norm_num) q5_slice_6 b c hc0 hpass
    · exact checkSliceA_sound (by omega) (by omega) (by omega) (by norm_num) q5_slice_7 b c hc0 hpass
    · exact checkSliceA_sound (by omega) (by omega) (by omega) (by norm_num) q5_slice_8 b c hc0 hpass
    · exact checkSliceA_sound (by omega) (by omega) (by omega) (by norm_num) q5_slice_9 b c hc0 hpass
    · exact checkSliceA_sound (by omega) (by omega) (by omega) (by norm_num) q5_slice_10 b c hc0 hpass
    · exact checkSliceA_sound (by omega) (by omega) (by omega) (by norm_num) q5_slice_11 b c hc0 hpass
    · exact checkSliceA_sound (by omega) (by omega) (by omega) (by norm_num) q5_slice_12 b c hc0 hpass
    · exact checkSliceA_sound (by omega) (by omega) (by omega) (by norm_num) q5_slice_13 b c hc0 hpass
  intro a b c hpass
  by_cases ha : 0 < a
  · exact half a b c (by omega) (by omega) hpass
  · by_cases ha0 : a = 0
    · by_cases hc : 0 ≤ c
      · exact half a b c (by omega) (fun _ ↦ hc) hpass
      · have hneg := (passesTraceBound_neg_symm 5 a b c 56).mpr hpass
        exact (onCriticalCircle_neg_symm 5 a b c).mp
          (half (-a) b (-c) (by omega) (fun _ ↦ by omega) hneg)
    · have hneg := (passesTraceBound_neg_symm 5 a b c 56).mpr hpass
      exact (onCriticalCircle_neg_symm 5 a b c).mp
        (half (-a) b (-c) (by omega) (by omega) hneg)

end Unification.ZetaHorizon

#print axioms Unification.ZetaHorizon.checkTraceLoop_sound
#print axioms Unification.ZetaHorizon.checkTriple_sound
#print axioms Unification.ZetaHorizon.checkRange_sound
#print axioms Unification.ZetaHorizon.checkSliceA_sound
#print axioms Unification.ZetaHorizon.traceForces_q2
#print axioms Unification.ZetaHorizon.traceForces_q3
#print axioms Unification.ZetaHorizon.traceForces_q5
