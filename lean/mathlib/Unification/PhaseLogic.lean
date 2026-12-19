import Unification.CubeFourier
import Mathlib.Basic.Real.Sign

/-!
# Phase logic: the sixteen two-input rules, by phase arithmetic or by locking

A bit is read as the phase of an oscillator: `false` is phase `π` and `true` is phase `0`, the
`±1` scale of `CubeFourier.sgn`. Read this way, the 16 rules with two inputs split into two
halves of eight. Eight are affine: a constant plus a sum mod 2 of some inputs. Each is a single
signed character, so two oscillators compute it by adding phases and, if its sign is negative,
turning the result by a half turn. The other eight are the majority rules with one input held
fixed. Each needs a threshold.

`docs/ONTOLOGY.md` premise 4 takes prime-rooted oscillators as the default model of the whole;
this module reads bits on it.

**THEOREM**. There are 16 two-input rules (`card_binOps`). A rule is affine exactly when its truth
table has even weight (`isAffine_iff_even_weight`). Eight rules are affine and eight are not
(`card_isAffine`, `card_not_isAffine`).

**THEOREM**. A rule is affine exactly when it is a signed character `s · x^i · y^j` with `s = ±1`
and `i, j ∈ {0, 1}` (`isAffine_iff_signedCharacter`, `isAffine_iff_signed_pow`). In phases, the
output of such a rule is the sum of `i` copies of the first phase and `j` copies of the second,
plus a half turn when `s = -1` (`cos_isAffine`).

**THEOREM**. In the Walsh expansion of `CubeFourier` on two coordinates, an affine rule has one
coefficient of absolute value 1 and three of zero. A non-affine rule has all four coefficients of
absolute value `1/2` (`isAffine_iff_fc`, `not_isAffine_iff_fc`). Every rule is one of these two
kinds (`fc_dichotomy`).

**THEOREM**. A rule is non-affine exactly when it is the majority of a fixed bit, the first input
or its opposite, and the second input or its opposite (`not_isAffine_iff_maj`). Each of the eight
is therefore a threshold of its two phases with integer weights `±1` (`not_isAffine_isThreshold`).
AND is the sign of `sgn a + sgn b - 1` and OR is the sign of `sgn a + sgn b + 1` (`and_threshold`,
`or_threshold`). XOR is not a threshold with any real weights, even when the boundary may pass
through its false inputs, and neither is its opposite (`xor_not_isThreshold`,
`xnor_not_isThreshold`). A rule is both affine and a threshold exactly when it reads at most one
of its inputs (`isAffine_isThreshold_iff`).

**THEOREM**. An affine rule applied to affine rules is affine (`isAffine_comp`), so no circuit of
phase rules reaches the other eight. NAND is one of the threshold rules and generates all sixteen
(`nand_generates`).

**THESIS** (a reading, not a theorem). The statements above are about finite tables. The reading
of them in this programme is that the affine half is computed by phase arithmetic alone. Adding
phases is the group law of the circle: linear, reversible, a rotation. The other eight cannot be
reached that way, however deep the circuit. Each needs a threshold, which sets two phases against
one fixed phase and keeps the majority side: a relative, local comparison. In `TwoOscillatorLock`
a relative phase stands still only inside the locking tongue `|Δω| ≤ 2 |K|`. So the reading is
that a reversible phase flow carries eight of the sixteen rules and a lock carries the rest, and
that NAND, one locking rule, carries the whole of two-input logic. Read this way, the boundary of
premise 5, between the reversible part and the part that chooses, is already visible in two bits,
where it is 8 against 8.

**What is not shown.** No theorem here models an oscillator or a lock. That phase oscillators
realise the sixteen rules, and that a coupling below the locking threshold blurs a pyramid of XOR
rules, belongs to the companion demo under `checks/phase_logic/`. Nothing here depends on it.

**Relation to `OscillatorLogic`.** `Unification.OscillatorLogic` models the substrate: bits as
relative phases on the circle, NOT and XOR as phase shifts and additions, threshold gates as
registrations, and majority with NOT as universal. This module is the finite census beside it.
Over all sixteen two-input rules it says exactly which are phase arithmetic (the eight affine
rules, `isAffine_iff_even_weight`, `isAffine_iff_signedCharacter`) and which need a threshold
(the other eight, `not_isAffine_threshold`). It gives the Walsh spectrum that separates them
(`fc_dichotomy`), and it proves that no threshold computes XOR or XNOR (`xor_not_isThreshold`).
The two modules share no definitions. Their encodings agree up to the convention `false ↦ 0`,
`true ↦ π` against this module's `sgn`.

## REPORT

All finite statements are decided in the integers, so none depends on comparing real numbers.
`enc` is `CubeFourier.sgn` as an integer: `true ↦ 1`, `false ↦ -1`. The spectral statements are
about `CubeFourier.fc` of the rule's phase on the cube `Fin 2 → Bool`, whose four characters are
the four choices of `i, j ∈ {0, 1}` (`chi_mask`). `wsum` is the unnormalised coefficient: `fc` is
`wsum / 4` (`fc_phase`). `wsum_dichotomy` says that a rule either has one coefficient of size 4
and three of zero, or has all four of size 2; from it, a rule is affine exactly when one
coefficient has size 4 and not affine exactly when all four have size 2. XOR and its opposite are
ruled out by linear arithmetic on four real numbers (`xor_not_isStrictThreshold`,
`xnor_not_isStrictThreshold`). The real thresholds of the other rules are integer thresholds read
as real ones (`isThreshold_of_int`). The weights for the non-affine eight are `enc` of the fixed
bit and `enc` of the opposite of each of the two selector bits, so an input the rule opposes
enters with weight `-1`. Imports: `CubeFourier` and Mathlib's `Real.sign`. `TwoOscillatorLock`
is cited, not imported.
-/

namespace Unification.PhaseLogic

open CubeFourier
open scoped BigOperators
open Fintype (decidableExistsFintype decidableForallFintype)

/-! ## Bits as phases -/

/-- **DEFINITION**. A bit as a phase on the `±1` scale: `true ↦ 1`, `false ↦ -1`. This is
`CubeFourier.sgn` as an integer. -/
def enc : Bool → ℤ := fun b => if b then 1 else -1

/-- `CubeFourier.sgn` is `enc` read as a real number. -/
theorem sgn_eq_enc (b : Bool) : sgn b = enc b := by cases b <;> rfl

/-- A phase is `1` or `-1`. -/
theorem enc_eq_one_or_neg_one (b : Bool) : enc b = 1 ∨ enc b = -1 := by
  cases b <;> simp [enc]

/-- `xor` adds the two phases and takes a half turn. -/
theorem enc_xor (a b : Bool) : enc (Bool.xor a b) = -enc a * enc b := by decide +revert

/-- Negation is a half turn: the `±1` value changes sign. -/
theorem enc_not (b : Bool) : enc (!b) = -enc b := by decide +revert

/-- Negation is a half turn on `CubeFourier.sgn` too. -/
theorem sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> rfl

/-- **DEFINITION**. The phase of a bit as an angle: `0` for `true`, `π` for `false`. -/
noncomputable def angle (b : Bool) : ℝ := if b then 0 else Real.pi

/-- The `±1` value is the cosine of the phase. -/
theorem cos_angle (b : Bool) : Real.cos (angle b) = enc b := by cases b <;> simp [angle, enc]

/-- The sine vanishes at both phases. -/
theorem sin_angle (b : Bool) : Real.sin (angle b) = 0 := by cases b <;> simp [angle]

/-! ## Affine rules -/

/-- **DEFINITION**. `f` is affine when it is a constant plus a sum mod 2 of copies of its inputs. -/
def IsAffine (f : Bool → Bool → Bool) : Prop :=
  ∃ c0 c1 c2 : Bool, ∀ a b, f a b = Bool.xor (Bool.xor c0 (c1 && a)) (c2 && b)

instance : DecidablePred IsAffine := fun _ => Fintype.decidableExistsFintype

/-- **DEFINITION**. The truth-table weight of a rule: the number of inputs it maps to `true`. -/
def weight (f : Bool → Bool → Bool) : ℕ := ∑ a : Bool, ∑ b : Bool, if f a b then 1 else 0

/-- There are 16 two-input Boolean rules. -/
theorem card_binOps : Fintype.card (Bool → Bool → Bool) = 16 := by decide

/-- A rule is affine exactly when its truth table has even weight. -/
theorem isAffine_iff_even_weight (f : Bool → Bool → Bool) : IsAffine f ↔ weight f % 2 = 0 := by
  decide +revert

/-- Eight of the 16 rules are affine. -/
theorem card_isAffine : Fintype.card {f : Bool → Bool → Bool // IsAffine f} = 8 := by
  rw [Fintype.card_subtype]
  decide

/-- Eight of the 16 rules are not affine. -/
theorem card_not_isAffine : Fintype.card {f : Bool → Bool → Bool // ¬ IsAffine f} = 8 := by
  rw [Fintype.card_subtype]
  decide

/-! ## Signed characters -/

/-- **DEFINITION**. `f` is a signed character when its `±1` value is `s · x^i · y^j` with
`s = ±1` and `i, j ∈ {0, 1}`. -/
def IsSignedCharacter (f : Bool → Bool → Bool) : Prop :=
  ∃ (σ : Bool) (i j : Fin 2), ∀ a b,
    enc (f a b) = enc σ * enc a ^ (i : ℕ) * enc b ^ (j : ℕ)

instance : DecidablePred IsSignedCharacter := fun _ => Fintype.decidableExistsFintype

/-- A rule is affine exactly when it is a signed character. -/
theorem isAffine_iff_signedCharacter (f : Bool → Bool → Bool) :
    IsAffine f ↔ IsSignedCharacter f := by decide +revert

/-- The same with the sign as an integer: a rule is affine exactly when it is `s · x^i · y^j`
with `s = ±1` and `i, j ∈ {0, 1}`. -/
theorem isAffine_iff_signed_pow (f : Bool → Bool → Bool) :
    IsAffine f ↔ ∃ (s : ℤ) (i j : Fin 2), (s = 1 ∨ s = -1) ∧ ∀ a b,
      enc (f a b) = s * enc a ^ (i : ℕ) * enc b ^ (j : ℕ) := by
  rw [isAffine_iff_signedCharacter]
  constructor
  · rintro ⟨σ, i, j, h⟩
    exact ⟨enc σ, i, j, enc_eq_one_or_neg_one σ, h⟩
  · rintro ⟨s, i, j, (rfl | rfl), h⟩
    · exact ⟨true, i, j, by simpa [enc] using h⟩
    · exact ⟨false, i, j, by simpa [enc] using h⟩

/-- `i` copies of a phase, with `i ∈ {0, 1}`: its cosine is the `i`-th power of the `±1` value. -/
theorem cos_mul_angle (i : Fin 2) (a : Bool) :
    Real.cos ((i : ℕ) * angle a) = (enc a : ℝ) ^ (i : ℕ) := by
  fin_cases i <;> simp [cos_angle]

/-- The sine vanishes at `i` copies of a phase, with `i ∈ {0, 1}`. -/
theorem sin_mul_angle (i : Fin 2) (a : Bool) : Real.sin ((i : ℕ) * angle a) = 0 := by
  fin_cases i <;> simp [sin_angle]

/-- The cosine of a sum of angles with vanishing sines is the product of the cosines. -/
theorem cos_add_three (p q r : ℝ) (hp : Real.sin p = 0) (hq : Real.sin q = 0)
    (hr : Real.sin r = 0) : Real.cos (p + q + r) = Real.cos p * Real.cos q * Real.cos r := by
  rw [Real.cos_add, Real.cos_add, hp, hq, hr]
  ring

/-- The cosine of a phase with an optional half turn: no half turn for the sign `1`, a half
turn for the sign `-1`. -/
theorem cos_half_turn {s : ℤ} (hs : s = 1 ∨ s = -1) :
    Real.cos (if s = 1 then 0 else Real.pi) = s := by
  rcases hs with rfl | rfl <;> simp

theorem sin_half_turn (s : ℤ) : Real.sin (if s = 1 then 0 else Real.pi) = 0 := by
  split <;> simp

/-- **THEOREM**. An affine rule is computed by phase addition plus an optional half turn: its
output phase is the sum of `i` copies of the first phase and `j` copies of the second, plus a
half turn when the sign is negative. -/
theorem cos_isAffine {f : Bool → Bool → Bool} (h : IsAffine f) :
    ∃ (s : ℤ) (i j : Fin 2), (s = 1 ∨ s = -1) ∧ ∀ a b, Real.cos (angle (f a b)) =
      Real.cos ((if s = 1 then 0 else Real.pi) + (i : ℕ) * angle a + (j : ℕ) * angle b) := by
  obtain ⟨s, i, j, hs, hf⟩ := (isAffine_iff_signed_pow f).mp h
  refine ⟨s, i, j, hs, fun a b => ?_⟩
  rw [cos_angle, hf a b, cos_add_three _ _ _ (sin_half_turn s) (sin_mul_angle i a)
    (sin_mul_angle j b), cos_half_turn hs, cos_mul_angle, cos_mul_angle]
  push_cast
  ring

/-! ## The spectrum on two coordinates -/

/-- **DEFINITION**. The rule read in phases on the two-coordinate cube. -/
noncomputable def phase (f : Bool → Bool → Bool) : (Fin 2 → Bool) → ℝ :=
  fun x => sgn (f (x 0) (x 1))

/-- **DEFINITION**. The coordinates used by the character `x^i · y^j`. -/
def mask (i j : Fin 2) : Finset (Fin 2) := (if i = 1 then {0} else ∅) ∪ (if j = 1 then {1} else ∅)

/-- The four `CubeFourier` characters of the two-coordinate cube are the four choices of
`i, j ∈ {0, 1}`. -/
theorem chi_mask (i j : Fin 2) (x : Fin 2 → Bool) :
    chi (mask i j) x = sgn (x 0) ^ (i : ℕ) * sgn (x 1) ^ (j : ℕ) := by
  fin_cases i <;> fin_cases j <;> simp [chi, mask, Finset.prod_insert]

/-- Every subset of the two coordinates is the mask of one character. -/
theorem exists_mask (S : Finset (Fin 2)) : ∃ i j : Fin 2, mask i j = S := by decide +revert

/-- **DEFINITION**. The two-coordinate cube as a pair of bits. -/
def cubeEquiv : (Fin 2 → Bool) ≃ Bool × Bool where
  toFun x := (x 0, x 1)
  invFun p k := if k = 0 then p.1 else p.2
  left_inv x := by
    funext k
    fin_cases k <;> rfl
  right_inv p := by
    rcases p with ⟨a, b⟩
    rfl

/-- A sum over the two-coordinate cube is a double sum over the two bits. -/
theorem sum_fin_two_bool {β : Type*} [AddCommMonoid β] (h : (Fin 2 → Bool) → β) :
    ∑ x : Fin 2 → Bool, h x = ∑ a : Bool, ∑ b : Bool, h (fun k => if k = 0 then a else b) := by
  rw [← Fintype.sum_prod_type (fun p : Bool × Bool => h (fun k => if k = 0 then p.1 else p.2))]
  exact Fintype.sum_equiv cubeEquiv h _ (fun x =>
    congrArg h (funext fun k => by fin_cases k <;> rfl))

/-- **DEFINITION**. The unnormalised Walsh coefficient of a rule on the character `x^i · y^j`. -/
def wsum (f : Bool → Bool → Bool) (i j : Fin 2) : ℤ :=
  ∑ a : Bool, ∑ b : Bool, enc (f a b) * enc a ^ (i : ℕ) * enc b ^ (j : ℕ)

/-- `CubeFourier.fc` of the rule's phase is `wsum / 4`. -/
theorem fc_phase (f : Bool → Bool → Bool) (i j : Fin 2) :
    fc (phase f) (mask i j) = (wsum f i j : ℝ) / 4 := by
  rw [fc, E, sum_fin_two_bool]
  simp only [phase, chi_mask, sgn_eq_enc, wsum, Fintype.card_fin]
  norm_num [Int.cast_sum, Int.cast_mul, Int.cast_pow]
  ring

/-- Fourier coefficients: scaling a function scales its coefficients. -/
theorem fc_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ) (g : (ι → Bool) → ℝ)
    (S : Finset ι) : fc (c • g) S = c * fc g S := by
  simp only [fc, Pi.smul_apply, smul_eq_mul]
  rw [funext fun x : ι → Bool => mul_assoc (c) (g x) (chi S x), E_smul]

/-- A signed character is, on the cube, a sign times a `CubeFourier` character. -/
theorem phase_isSignedCharacter {f : Bool → Bool → Bool} (h : IsSignedCharacter f) :
    ∃ (σ : Bool) (i j : Fin 2), phase f = (enc σ : ℝ) • chi (mask i j) := by
  obtain ⟨σ, i, j, h⟩ := h
  refine ⟨σ, i, j, funext fun x => ?_⟩
  simp only [phase, Pi.smul_apply, smul_eq_mul, chi_mask, sgn_eq_enc, h (x 0) (x 1)]
  push_cast
  ring

/-- **THEOREM**. A rule either has one coefficient of size 4 and three of zero, or has all four
coefficients of size 2. -/
theorem wsum_dichotomy (f : Bool → Bool → Bool) :
    (∃ i j : Fin 2, (wsum f i j = 4 ∨ wsum f i j = -4) ∧
      ∀ i' j' : Fin 2, (i', j') ≠ (i, j) → wsum f i' j' = 0) ∨
      (∀ i j : Fin 2, wsum f i j = 2 ∨ wsum f i j = -2) := by decide +revert

/-- The coefficient on a character has size 4 exactly when the rule is that character, signed. -/
theorem wsum_abs_four_iff (f : Bool → Bool → Bool) (i j : Fin 2) :
    (wsum f i j = 4 ∨ wsum f i j = -4) ↔
      ∃ σ : Bool, ∀ a b, enc (f a b) = enc σ * enc a ^ (i : ℕ) * enc b ^ (j : ℕ) := by
  decide +revert

/-- A rule is affine exactly when one of its coefficients has size 4. -/
theorem isAffine_iff_abs_wsum (f : Bool → Bool → Bool) :
    IsAffine f ↔ ∃ i j : Fin 2, |wsum f i j| = 4 := by
  rw [isAffine_iff_signedCharacter]
  constructor
  · rintro ⟨σ, i, j, h⟩
    exact ⟨i, j, (abs_eq (by decide : (0 : ℤ) ≤ 4)).mpr ((wsum_abs_four_iff f i j).mpr ⟨σ, h⟩)⟩
  · rintro ⟨i, j, h⟩
    obtain ⟨σ, hσ⟩ := (wsum_abs_four_iff f i j).mp ((abs_eq (by decide : (0 : ℤ) ≤ 4)).mp h)
    exact ⟨σ, i, j, hσ⟩

/-- A rule is not affine exactly when all four of its coefficients have size 2. -/
theorem not_isAffine_iff_abs_wsum (f : Bool → Bool → Bool) :
    ¬ IsAffine f ↔ ∀ i j : Fin 2, |wsum f i j| = 2 := by
  constructor
  · intro h i j
    have hno : ∀ i' j' : Fin 2, ¬ (wsum f i' j' = 4 ∨ wsum f i' j' = -4) := by
      intro i' j' h4
      obtain ⟨σ, hσ⟩ := (wsum_abs_four_iff f i' j').mp h4
      exact h ((isAffine_iff_signedCharacter f).mpr ⟨σ, i', j', hσ⟩)
    rcases wsum_dichotomy f with ⟨i', j', h', -⟩ | hflat
    · exact absurd h' (hno i' j')
    · rcases hflat i j with h | h <;> rw [h] <;> decide
  · intro h haf
    obtain ⟨i, j, h4⟩ := (isAffine_iff_abs_wsum f).mp haf
    rw [h i j] at h4
    norm_num at h4

/-- A coefficient of a rule has size 0, 2 or 4, and no other size. -/
theorem abs_wsum_mem (f : Bool → Bool → Bool) (i j : Fin 2) :
    wsum f i j ∈ ({-4, -2, 0, 2, 4} : Set ℤ) := by
  rcases wsum_dichotomy f with ⟨i', j', h4, hzero⟩ | hflat
  · by_cases hij : (i, j) = (i', j')
    · obtain ⟨rfl, rfl⟩ := hij
      rcases h4 with h | h <;> simp [h]
    · simp [hzero i j hij]
  · rcases hflat i j with h | h <;> simp [h]

/-- The size of a `CubeFourier` coefficient is the size of `wsum` over 4. -/
theorem abs_fc_phase (f : Bool → Bool → Bool) (i j : Fin 2) :
    |fc (phase f) (mask i j)| = |wsum f i j| / 4 := by
  rw [fc_phase, abs_div, abs_of_pos (a := (4 : ℝ)) (by norm_num), ← Int.cast_abs]

/-- **THEOREM**. A rule is affine exactly when it has one coefficient of absolute value 1 and all
the others zero. -/
theorem isAffine_iff_fc (f : Bool → Bool → Bool) :
    IsAffine f ↔ ∃ S : Finset (Fin 2), |fc (phase f) S| = 1 ∧ ∀ U ≠ S, fc (phase f) U = 0 := by
  constructor
  · intro h
    obtain ⟨σ, i, j, hp⟩ := phase_isSignedCharacter ((isAffine_iff_signedCharacter f).mp h)
    refine ⟨mask i j, ?_, ?_⟩
    · rw [hp, fc_smul, fc_chi]
      simp only [reduceIte, mul_one, ← Int.cast_abs]
      rcases enc_eq_one_or_neg_one σ with h | h <;> simp [h]
    · intro U hU
      rw [hp, fc_smul, fc_chi, ite_eq_right (Ne.symm hU)]
      ring
  · rintro ⟨S, hS, -⟩
    obtain ⟨i, j, rfl⟩ := exists_mask S
    rw [abs_fc_phase] at hS
    refine (isAffine_iff_abs_wsum f).mpr ⟨i, j, ?_⟩
    rw [div_eq_one_iff_eq (by norm_num)] at hS
    exact_mod_cast hS

/-- **THEOREM**. A rule is not affine exactly when all four of its coefficients have absolute
value `1/2`. -/
theorem not_isAffine_iff_fc (f : Bool → Bool → Bool) :
    ¬ IsAffine f ↔ ∀ S : Finset (Fin 2), |fc (phase f) S| = 1 / 2 := by
  constructor
  · intro h S
    obtain ⟨i, j, rfl⟩ := exists_mask S
    rw [abs_fc_phase, (not_isAffine_iff_abs_wsum f).mp h i j]
    norm_num
  · intro h haf
    obtain ⟨S, hS, -⟩ := (isAffine_iff_fc f).mp haf
    rw [h S] at hS
    norm_num at hS

/-- **THEOREM**. Every rule is one of two spectral kinds: one coefficient of absolute value 1
with the rest zero, or four coefficients of absolute value `1/2`. -/
theorem fc_dichotomy (f : Bool → Bool → Bool) :
    (∃ S : Finset (Fin 2), |fc (phase f) S| = 1 ∧ ∀ U ≠ S, fc (phase f) U = 0) ∨
      (∀ S : Finset (Fin 2), |fc (phase f) S| = 1 / 2) := by
  by_cases haf : IsAffine f
  · exact Or.inl ((isAffine_iff_fc f).mp haf)
  · exact Or.inr ((not_isAffine_iff_fc f).mp haf)

/-! ## Thresholds -/

/-- **DEFINITION**. `f` is a threshold of its two phases when a real linear form in `1`, `sgn a`
and `sgn b` never vanishes and has the sign of `f`. -/
def IsThreshold (f : Bool → Bool → Bool) : Prop :=
  ∃ w0 w1 w2 : ℝ, (∀ a b, w0 + w1 * sgn a + w2 * sgn b ≠ 0) ∧
    ∀ a b, sgn (f a b) = Real.sign (w0 + w1 * sgn a + w2 * sgn b)

/-- **DEFINITION**. `f` is a strict threshold gate when a real linear form in the phases is
positive on every input it maps to `true` and at most zero on every other input. -/
def IsStrictThreshold (f : Bool → Bool → Bool) : Prop :=
  ∃ w0 w1 w2 : ℝ, (∀ a b, f a b = true → 0 < w0 + w1 * sgn a + w2 * sgn b) ∧
    (∀ a b, f a b = false → w0 + w1 * sgn a + w2 * sgn b ≤ 0)

/-- Majority of three bits. -/
def maj (x y z : Bool) : Bool := (x && y) || (y && z) || (z && x)

/-- **THEOREM**. A rule is non-affine exactly when it is a majority with a fixed bit. -/
theorem not_isAffine_iff_maj (f : Bool → Bool → Bool) :
    ¬ IsAffine f ↔ ∃ c0 c1 c2 : Bool, f = fun a b => maj c0 (Bool.xor c1 a) (Bool.xor c2 b) := by
  decide +revert

/-- The majority with the fixed bit `false` is AND. -/
theorem maj_false (a b : Bool) : maj false a b = (a && b) := by decide +revert

/-- The majority with the fixed bit `true` is OR. -/
theorem maj_true (a b : Bool) : maj true a b = (a || b) := by decide +revert

/-- The sign of a sum of three `±1` values is the majority. -/
theorem int_sign_maj (x y z : Bool) : Int.sign (enc x + enc y + enc z) = enc (maj x y z) := by
  cases x <;> cases y <;> cases z <;> decide

/-- A sum of three `±1` values never vanishes. -/
theorem three_ne_zero (x y z : Bool) : enc x + enc y + enc z ≠ 0 := by
  intro h
  have hs := int_sign_maj x y z
  rw [h, Int.sign_zero] at hs
  have hm := enc_eq_one_or_neg_one (maj x y z)
  rw [← hs] at hm
  norm_num at hm

/-- A majority rule is the sign of a linear form in the phases. -/
theorem maj_threshold (c0 c1 c2 a b : Bool) :
    enc (maj c0 (Bool.xor c1 a) (Bool.xor c2 b)) =
      Int.sign (enc c0 + enc (!c1) * enc a + enc (!c2) * enc b) := by
  rw [← int_sign_maj, enc_xor, enc_xor, enc_not, enc_not]

/-- The linear form of a majority rule never vanishes. -/
theorem maj_sum_ne_zero (c0 c1 c2 a b : Bool) :
    enc c0 + enc (!c1) * enc a + enc (!c2) * enc b ≠ 0 := by
  rw [enc_not, enc_not, ← enc_xor, ← enc_xor]
  exact three_ne_zero _ _ _

/-- An integer linear form in the phases, read as a real one. -/
theorem cast_int_linear (w0 w1 w2 : ℤ) (a b : Bool) :
    ((w0 + w1 * enc a + w2 * enc b : ℤ) : ℝ) = w0 + w1 * sgn a + w2 * sgn b := by
  simp only [sgn_eq_enc]
  push_cast
  ring

/-- An integer threshold is a threshold. -/
theorem isThreshold_of_int {f : Bool → Bool → Bool} (w0 w1 w2 : ℤ)
    (hne : ∀ a b, w0 + w1 * enc a + w2 * enc b ≠ 0)
    (hs : ∀ a b, enc (f a b) = Int.sign (w0 + w1 * enc a + w2 * enc b)) : IsThreshold f := by
  refine ⟨w0, w1, w2, fun a b => ?_, fun a b => ?_⟩
  · rw [← cast_int_linear]
    exact_mod_cast hne a b
  · rw [sgn_eq_enc, ← cast_int_linear, Real.sign_intCast]
    exact_mod_cast hs a b

/-- **THEOREM**. Every non-affine rule is a threshold with integer weights of absolute value at
most 1. -/
theorem not_isAffine_isThreshold (f : Bool → Bool → Bool) (h : ¬ IsAffine f) :
    ∃ w0 w1 w2 : ℤ, |w0| ≤ 1 ∧ |w1| ≤ 1 ∧ |w2| ≤ 1 ∧
      (∀ a b, w0 + w1 * enc a + w2 * enc b ≠ 0) ∧
      ∀ a b, enc (f a b) = Int.sign (w0 + w1 * enc a + w2 * enc b) := by
  obtain ⟨c0, c1, c2, rfl⟩ := (not_isAffine_iff_maj f).mp h
  have hle : ∀ c : Bool, |enc c| ≤ 1 := by decide
  exact ⟨enc c0, enc (!c1), enc (!c2), hle _, hle _, hle _, maj_sum_ne_zero c0 c1 c2,
    fun a b => maj_threshold c0 c1 c2 a b⟩

/-- **THEOREM**. Every non-affine rule is a threshold. -/
theorem not_isAffine_threshold (f : Bool → Bool → Bool) (h : ¬ IsAffine f) : IsThreshold f := by
  obtain ⟨w0, w1, w2, -, -, -, hne, hs⟩ := not_isAffine_isThreshold f h
  exact isThreshold_of_int w0 w1 w2 hne hs

/-- A real number with sign `1` is positive. -/
theorem positive_of_sign_eq_one {r : ℝ} (h : Real.sign r = 1) : 0 < r := by
  rcases lt_trichotomy r 0 with hlt | hz | hpos
  · exact absurd (Real.sign_of_neg hlt) (by linarith)
  · rw [hz] at h
    simp [Real.sign_zero] at h
  · exact hpos

/-- A real number with sign `-1` is negative. -/
theorem negative_of_sign_eq_neg_one {r : ℝ} (h : Real.sign r = -1) : r < 0 := by
  rcases lt_trichotomy r 0 with hlt | hz | hpos
  · exact hlt
  · rw [hz] at h
    simp [Real.sign_zero] at h
  · exact absurd (Real.sign_of_pos hpos) (by linarith)

/-- **THEOREM**. XOR is not a strict threshold gate: no real linear form in the two phases is
positive on exactly the inputs where XOR is `true`, even if it may vanish on the others. -/
theorem xor_not_isStrictThreshold : ¬ IsStrictThreshold (fun a b => Bool.xor a b) := by
  rintro ⟨w0, w1, w2, hpos, hneg⟩
  have h1 := hneg true true (by decide)
  have h2 := hpos true false (by decide)
  have h3 := hpos false true (by decide)
  have h4 := hneg false false (by decide)
  simp only [sgn] at h1 h2 h3 h4
  linarith

/-- **THEOREM**. The opposite of XOR is not a strict threshold gate either. -/
theorem xnor_not_isStrictThreshold : ¬ IsStrictThreshold (fun a b => Bool.xor (!a) b) := by
  intro h
  obtain ⟨w0, w1, w2, hpos, hneg⟩ := h
  refine xor_not_isStrictThreshold ⟨w0, -w1, w2, fun a b hf => ?_, fun a b hf => ?_⟩
  · have := hpos (!a) b (by simpa using hf)
    simp only [sgn_not] at this
    linarith
  · have := hneg (!a) b (by simpa using hf)
    simp only [sgn_not] at this
    linarith

/-- A threshold is a strict threshold gate. -/
theorem IsThreshold.isStrictThreshold {f : Bool → Bool → Bool} (h : IsThreshold f) :
    IsStrictThreshold f := by
  obtain ⟨w0, w1, w2, -, hs⟩ := h
  refine ⟨w0, w1, w2, fun a b hf => ?_, fun a b hf => ?_⟩
  · exact positive_of_sign_eq_one (by rw [← hs a b, hf]; simp [sgn])
  · exact (negative_of_sign_eq_neg_one (by rw [← hs a b, hf]; simp [sgn])).le

/-- **THEOREM**. XOR is not a threshold with any real weights. -/
theorem xor_not_isThreshold : ¬ IsThreshold (fun a b => Bool.xor a b) := fun h =>
  xor_not_isStrictThreshold h.isStrictThreshold

/-- **THEOREM**. The opposite of XOR is not a threshold with any real weights. -/
theorem xnor_not_isThreshold : ¬ IsThreshold (fun a b => Bool.xor (!a) b) := fun h =>
  xnor_not_isStrictThreshold h.isStrictThreshold

/-- AND is the sign of `sgn a + sgn b - 1`. -/
theorem and_threshold (a b : Bool) :
    sgn (a && b) = Real.sign (-1 + 1 * sgn a + 1 * sgn b) := by
  cases a <;> cases b <;> norm_num [sgn, Real.sign]

/-- AND is a threshold. -/
theorem and_isThreshold : IsThreshold (fun a b => a && b) :=
  ⟨-1, 1, 1, fun a b => by
    cases a <;> cases b <;> norm_num [sgn], and_threshold⟩

/-- OR is the sign of `sgn a + sgn b + 1`. -/
theorem or_threshold (a b : Bool) :
    sgn (a || b) = Real.sign (1 + 1 * sgn a + 1 * sgn b) := by
  cases a <;> cases b <;> norm_num [sgn, Real.sign]

/-- OR is a threshold. -/
theorem or_isThreshold : IsThreshold (fun a b => a || b) :=
  ⟨1, 1, 1, fun a b => by
    cases a <;> cases b <;> norm_num [sgn], or_threshold⟩

/-- **THEOREM**. A rule that reads only one of its inputs is a threshold. -/
theorem one_input_isThreshold (g : Bool → Bool) :
    IsThreshold (fun a _ => g a) ∧ IsThreshold (fun _ b => g b) := by
  have hg : ∀ g : Bool → Bool, g = id ∨ g = (fun _ => true) ∨ g = (fun _ => false) ∨
      g = (fun x => !x) := by decide
  rcases hg g with rfl | rfl | rfl | rfl
  · exact ⟨isThreshold_of_int (0 : ℤ) 1 0 (by decide +revert) (by decide +revert),
      isThreshold_of_int (0 : ℤ) 0 1 (by decide +revert) (by decide +revert)⟩
  · exact ⟨isThreshold_of_int (1 : ℤ) 0 0 (by decide +revert) (by decide +revert),
      isThreshold_of_int (1 : ℤ) 0 0 (by decide +revert) (by decide +revert)⟩
  · exact ⟨isThreshold_of_int (-1 : ℤ) 0 0 (by decide +revert) (by decide +revert),
      isThreshold_of_int (-1 : ℤ) 0 0 (by decide +revert) (by decide +revert)⟩
  · exact ⟨isThreshold_of_int (0 : ℤ) (-1) 0 (by decide +revert) (by decide +revert),
      isThreshold_of_int (0 : ℤ) 0 (-1) (by decide +revert) (by decide +revert)⟩

/-- Every affine rule reads at most one input, or is XOR or its opposite. -/
theorem isAffine_one_input_or_parity (f : Bool → Bool → Bool) (hf : IsAffine f) :
    (∃ g : Bool → Bool, f = (fun a _ => g a) ∨ f = (fun _ b => g b)) ∨
      f = (fun a b => Bool.xor a b) ∨ f = (fun a b => Bool.xor (!a) b) := by decide +revert

/-- **THEOREM**. A rule is both affine and a threshold exactly when it reads at most one input. -/
theorem isAffine_isThreshold_iff (f : Bool → Bool → Bool) :
    IsAffine f → (IsThreshold f ↔
      ∃ g : Bool → Bool, f = (fun a _ => g a) ∨ f = (fun _ b => g b)) := by
  intro hf
  constructor
  · intro ht
    rcases isAffine_one_input_or_parity f hf with h | h | h
    · exact h
    · exact absurd (h ▸ ht) xor_not_isThreshold
    · exact absurd (h ▸ ht) xnor_not_isThreshold
  · rintro ⟨g, rfl | rfl⟩
    · exact (one_input_isThreshold g).1
    · exact (one_input_isThreshold g).2

/-! ## Composition -/

/-- **THEOREM**. An affine rule applied to affine rules is affine. -/
theorem isAffine_comp (f g h : Bool → Bool → Bool) (hf : IsAffine f) (hg : IsAffine g)
    (hh : IsAffine h) : IsAffine (fun a b => f (g a b) (h a b)) := by decide +revert

/-- **DEFINITION**. NAND: not both. -/
def nand (a b : Bool) : Bool := !(a && b)

/-- NAND is a majority rule. -/
theorem nand_eq_maj (a b : Bool) : nand a b = maj true (!a) (!b) := by decide +revert

/-- NAND is not affine. -/
theorem nand_not_isAffine : ¬ IsAffine nand :=
  (not_isAffine_iff_maj nand).mpr
    ⟨true, true, true, funext fun a => funext fun b => by simp [nand_eq_maj]⟩

/-- NAND is a threshold. -/
theorem nand_isThreshold : IsThreshold nand :=
  not_isAffine_threshold nand nand_not_isAffine

/-- The sixteen rules written with NAND alone. -/
def nandCircuits : List (Bool → Bool → Bool) :=
  [ -- false
    (fun _a _b => nand (nand (nand _a _a) _a) (nand (nand _a _a) _a)),
    -- true
    (fun a _b => nand (nand a a) a),
    -- the first input
    (fun a _b => nand (nand a a) (nand a a)),
    -- not the first input
    (fun a _b => nand a a),
    -- the second input
    (fun _a b => nand (nand b b) (nand b b)),
    -- not the second input
    (fun _a b => nand b b),
    -- and
    (fun a b => nand (nand a b) (nand a b)),
    -- or
    (fun a b => nand (nand a a) (nand b b)),
    -- nand
    (fun a b => nand a b),
    -- nor
    (fun a b => nand (nand (nand a a) (nand b b)) (nand (nand a a) (nand b b))),
    -- xor
    (fun a b => nand (nand a (nand a b)) (nand b (nand a b))),
    -- the opposite of xor
    (fun a b => nand (nand (nand a (nand a b)) (nand b (nand a b)))
      (nand (nand a (nand a b)) (nand b (nand a b)))),
    -- the first input and not the second
    (fun a b => nand (nand a (nand b b)) (nand a (nand b b))),
    -- not the first input and the second
    (fun a b => nand (nand (nand a a) b) (nand (nand a a) b)),
    -- the first input implies the second
    (fun a b => nand a (nand b b)),
    -- the second input implies the first
    (fun a b => nand (nand a a) b)]

/-- The NAND circuits in order: the two constants, the two inputs and their opposites, AND, OR,
NAND, NOR, XOR and its opposite, `a ∧ ¬b`, `¬a ∧ b`, `a → b` and `b → a`. -/
theorem nandCircuits_eq : nandCircuits =
    [(fun _ _ => false), (fun _ _ => true), (fun a _ => a), (fun a _ => !a), (fun _ b => b),
      (fun _ b => !b), (fun a b => a && b), (fun a b => a || b), (fun a b => nand a b),
      (fun a b => !(a || b)), (fun a b => Bool.xor a b), (fun a b => Bool.xor (!a) b),
      (fun a b => a && !b), (fun a b => !a && b), (fun a b => !a || b), (fun a b => a || !b)] := by
  decide

/-- **THEOREM**. Every two-input rule is one of the NAND circuits, so NAND alone generates all
sixteen. -/
theorem nand_generates (f : Bool → Bool → Bool) : f ∈ nandCircuits := by decide +revert

end Unification.PhaseLogic

#print axioms Unification.PhaseLogic.card_binOps
#print axioms Unification.PhaseLogic.isAffine_iff_even_weight
#print axioms Unification.PhaseLogic.card_isAffine
#print axioms Unification.PhaseLogic.card_not_isAffine
#print axioms Unification.PhaseLogic.isAffine_iff_signedCharacter
#print axioms Unification.PhaseLogic.isAffine_iff_signed_pow
#print axioms Unification.PhaseLogic.cos_isAffine
#print axioms Unification.PhaseLogic.isAffine_iff_fc
#print axioms Unification.PhaseLogic.not_isAffine_iff_fc
#print axioms Unification.PhaseLogic.fc_dichotomy
#print axioms Unification.PhaseLogic.not_isAffine_iff_maj
#print axioms Unification.PhaseLogic.not_isAffine_isThreshold
#print axioms Unification.PhaseLogic.not_isAffine_threshold
#print axioms Unification.PhaseLogic.xor_not_isThreshold
#print axioms Unification.PhaseLogic.xnor_not_isThreshold
#print axioms Unification.PhaseLogic.isAffine_isThreshold_iff
#print axioms Unification.PhaseLogic.isAffine_comp
#print axioms Unification.PhaseLogic.nand_generates
#print axioms Unification.PhaseLogic.nandCircuits_eq
