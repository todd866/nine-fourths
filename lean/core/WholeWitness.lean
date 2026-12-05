import NoFaithfulGrain

/-!
# A consistency witness for `NoFaithfulGrain.Whole`

`NoFaithfulGrain` proves what follows from the premises in `Whole` and `Stepper`. This module
constructs instances that satisfy those premises and proves a bound on matrix sides in any `Whole`.

## What the witness shows

* `whole S` is a concrete `Whole` and `stepper S` a concrete `Stepper (whole S)`, for every
  cutoff `S`. `W` and `s` are the instances with `S = 4`. Every premise is discharged and none is
  vacuous:
  * the whole has `i + 1` degrees of freedom at resolution `i`, growing without bound;
  * one exact step is the `(3S) × (3S)` commutator law, which contains `S × S` matrix
    multiplication (`WholeAndCuts.commLaw_contains_matMul`);
  * the cost model is the "declared cost, raised to the floor" one. A method is a declared
    number `d` of multiplications that pays the floor for every product its law contains, up to
    the cutoff `S`. For a law that contains the `S × S` product its cost is `max d (leastCost S)`
    (`cutoffCM_method_max`, `cutoffCM_cost_ge`);
  * the floor is the least whole number of multiplications that pays `s ^ (9/4)`: the smallest
    `C` with `s ^ 9 ≤ C ^ 4` (`leastCost`). For `S = 4` it is `23` (`leastCost_four`);
  * the whole's step costs exactly that: `mults i = max ((i + 1) ^ 2) (leastCost S)`, and it
    produces `info i = (i + 1) ^ 2` bits, super-linear in `n` and never above its cost;
  * the stepper is as efficient as its premises allow: two stages per step, each exactly one
    multiplication per degree of freedom, and exactly one bit per multiplication. It is still
    linear, so the integrator deficit bites. From resolution `max i₀ (max 2 k)` on, all three
    conclusions of `no_faithful_grain` hold for `W` and `s` (`witness_capstone`).

The witness establishes joint satisfiability in a model over the natural numbers. Its matrix
product has side `S` at every resolution. In any `Whole`, a positive side at one resolution
imposes a uniform bound on all sides.

## Why the side cannot grow without bound

`WholeAndCuts.Contains` lets the encoders be any functions, linear or not. With that freedom a
product of side `s ≥ 1` contains a product of every side `m`: put `2 ^ (code a)` and
`3 ^ (code b)` in the top-left entries, where `code` is an injection of matrices into the natural
numbers, and recover the product from that entry (`matMul_contains_all`).

Now take any `Whole` and one resolution `i₀` with `side i₀ ≥ 1`. Its own step is a method, of
some cost `C`. Restrict it to the `side j × side j` product at any other resolution `j`:
restriction never raises a cost, and `mult_floor` says the result costs at least
`side j ^ (9/4)`. So `side j ^ 9 ≤ C ^ 4` for every `j` (`whole_side_bounded`): the sides are
bounded by a number fixed at resolution `i₀`. The theorem `unbounded_side_forces_zero` uses this
bound to rule out a positive side under an unboundedness hypothesis.

The bound uses `step_contains`, `ownStep`, `mult_floor`, and `cm.cost_restrict_le` together
with the unrestricted encoders in `Contains`.

Everything here is core Lean 4 (`Init` only), with the standard axioms only. `decodeProduct`
reads the corner entry back and uses choice to do it. `leastCost` and the cost model `cutoffCM`
use none. `whole` uses choice only through `WholeAndCuts.commLaw_contains_matMul`, the existing
commutator containment it cites for `step_contains`.
-/

namespace WholeWitness

open WholeAndCuts NoFaithfulGrain

/-! ## 1. The least whole-number cost that pays the floor -/

/-- Search upward from `c` over `c, …, c + fuel - 1` for the first whose fourth power covers
`s ^ 9`; if there is none, stop at `c + fuel`. -/
private def seekCost (s : Nat) : Nat → Nat → Nat
  | 0, c => c
  | fuel + 1, c => if s ^ 9 ≤ c ^ 4 then c else seekCost s fuel (c + 1)

/-- If some `C` in the search range pays, the search stops at a paying cost that is at most `C`. -/
private theorem seekCost_min (s : Nat) : ∀ fuel c C, c ≤ C → C < c + fuel → s ^ 9 ≤ C ^ 4 →
    s ^ 9 ≤ (seekCost s fuel c) ^ 4 ∧ seekCost s fuel c ≤ C
  | 0, c, C, _, hC, _ => by omega
  | fuel + 1, c, C, hc, hC, hpay => by
      rw [seekCost]
      split
      · next hp => exact ⟨hp, hc⟩
      · next h =>
        have hne : c ≠ C := by
          intro e
          subst e
          exact h hpay
        exact seekCost_min s fuel (c + 1) C (by omega) (by omega) hpay

/-- `s ^ 3` pays the floor. -/
private theorem cube_pays (s : Nat) : s ^ 9 ≤ (s ^ 3) ^ 4 := by
  have e : (s ^ 3) ^ 4 = s ^ 9 * s ^ 3 := by
    rw [← Nat.pow_mul, show (3 * 4 : Nat) = 9 + 3 from rfl, Nat.pow_add]
  rw [e]
  cases s with
  | zero => decide
  | succ s => exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (show 0 < s.succ by omega))

/-- The least number of multiplications that pays the floor `s ^ (9/4)` for a product of side
`s`: the smallest `C` with `s ^ 9 ≤ C ^ 4`. The search covers `0, …, s ^ 3`, which is enough
because `s ^ 3` pays. -/
def leastCost (s : Nat) : Nat := seekCost s (s ^ 3 + 1) 0

/-- The least cost pays the floor. -/
theorem leastCost_pays (s : Nat) : s ^ 9 ≤ (leastCost s) ^ 4 :=
  (seekCost_min s (s ^ 3 + 1) 0 (s ^ 3) (by omega) (by omega) (cube_pays s)).1

/-- Any cost that pays the floor is at least the least one. -/
theorem leastCost_min (s C : Nat) (h : s ^ 9 ≤ C ^ 4) : leastCost s ≤ C := by
  by_cases hC : C ≤ s ^ 3
  · exact (seekCost_min s (s ^ 3 + 1) 0 C (by omega) (by omega) h).2
  · exact Nat.le_trans
      (seekCost_min s (s ^ 3 + 1) 0 (s ^ 3) (by omega) (by omega) (cube_pays s)).2 (by omega)

/-- Nothing below the least cost pays the floor. -/
theorem leastCost_below (s C : Nat) (h : C < leastCost s) : ¬ (s ^ 9 ≤ C ^ 4) := fun hp =>
  Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (leastCost_min s C hp) h)

/-- The floor is monotone in the side. -/
theorem leastCost_mono {m s : Nat} (h : m ≤ s) : leastCost m ≤ leastCost s :=
  leastCost_min m _ (Nat.le_trans (Nat.pow_le_pow_left h 9) (leastCost_pays s))

/-- The floor for side `4`: `4 ^ 9 = 262144`, `22 ^ 4 = 234256` and `23 ^ 4 = 279841`. -/
theorem leastCost_four : leastCost 4 = 23 := by
  refine Nat.le_antisymm (leastCost_min _ _ (by decide)) ?_
  by_cases h : 23 ≤ leastCost 4
  · exact h
  · have hL : leastCost 4 ≤ 22 := by omega
    exact absurd (Nat.le_trans (leastCost_pays 4) (Nat.pow_le_pow_left hL 4)) (by decide)

/-- The exponents of `9 / 4`, as in `NoFaithfulGrain.omega_exponents`. -/
private theorem nine_fourths_exponents :
    (9 / 4 : Rat).num.natAbs = 9 ∧ (9 / 4 : Rat).den = 4 := by
  rw [Rat.div_def, Rat.inv_def, Rat.mul_def]
  decide

/-! ## 2. The cost model: declared cost, raised to the floor -/

/-- A declared cost `d` fits a law up to the cutoff `S` when it pays the floor for every product
of side at most `S` that the law contains. -/
def Fits (S : Nat) (law : BilinearLaw) (d : Nat) : Prop :=
  ∀ m (_ : Contains law (matMulLaw m)), m ≤ S → leastCost m ≤ d

/-- The cost model cut off at `S`. A method is a declared number of multiplications together
with the proof that it pays the floor for every contained product up to side `S`; its cost is
that number. Restriction keeps the declared cost, which still fits the smaller law. -/
def cutoffCM (S : Nat) : WholeAndCuts.ExactCostModel where
  Method law := { d : Nat // Fits S law d }
  cost q := q.val
  restrict r q := ⟨q.val, fun m hm hmS => q.2 m (containsComp r hm) hmS⟩
  cost_restrict_le _ _ := Nat.le_refl _

/-- Every product contains itself: the identity restriction. -/
def matMulLaw_refl (m : Nat) : Contains (matMulLaw m) (matMulLaw m) :=
  ⟨id, id, id, fun _ _ => rfl⟩

/-- Every method of a product of side `m ≤ S` pays its floor. -/
theorem cutoffCM_floor (S m : Nat) (hm : m ≤ S) (q : (cutoffCM S).Method (matMulLaw m)) :
    m ^ 9 ≤ (cutoffCM S).cost q ^ 4 :=
  Nat.le_trans (leastCost_pays m)
    (Nat.pow_le_pow_left (q.2 m (matMulLaw_refl m) hm) 4)

/-- Every method of a law that contains a product of side `m ≤ S` costs at least that floor. -/
theorem cutoffCM_cost_ge (S m : Nat) (hm : m ≤ S) {law : BilinearLaw}
    (r : Contains law (matMulLaw m)) (q : (cutoffCM S).Method law) :
    leastCost m ≤ (cutoffCM S).cost q :=
  q.2 m r hm

/-- The cost is the declared cost raised to the floor. For any law and any declared `d` there is
a method of cost `max d (leastCost S)`; for a law that contains the `S × S` product,
`cutoffCM_cost_ge` says no method costs less than `leastCost S`. -/
theorem cutoffCM_method_max (S d : Nat) (law : BilinearLaw) :
    ∃ q : (cutoffCM S).Method law, (cutoffCM S).cost q = max d (leastCost S) :=
  ⟨⟨max d (leastCost S),
      fun _ _ hmS => Nat.le_trans (leastCost_mono hmS) (Nat.le_max_right _ _)⟩, rfl⟩

/-! ## 3. The witness -/

/-- The witness whole with its side cut off at `S`: `i + 1` degrees of freedom at resolution `i`,
one exact step the `(3S) × (3S)` commutator, costing the floor of the `S × S` product it
contains (or the whole's information, when that is larger), and producing `(i + 1) ^ 2` bits. -/
def whole (S : Nat) : NoFaithfulGrain.Whole where
  n i := i + 1
  n_mono i j h := by omega
  n_unbounded b := ⟨b, by omega⟩
  side _ := S
  cm := cutoffCM S
  law _ := commLaw (3 * S)
  step_contains _ := commLaw_contains_matMul S
  ownStep i :=
    ⟨max ((i + 1) ^ 2) (leastCost S),
      fun m hm hmS => Nat.le_trans (leastCost_mono hmS) (Nat.le_max_right _ _)⟩
  omega := 9 / 4
  omega_eq_nine_fourths := rfl
  mult_floor i q := by
    rw [nine_fourths_exponents.1, nine_fourths_exponents.2]
    exact cutoffCM_floor S S (Nat.le_refl S) q
  mults i := max ((i + 1) ^ 2) (leastCost S)
  mults_eq_cost _ := rfl
  info i := (i + 1) ^ 2
  info_le_mults _ := Nat.le_max_left _ _
  info_superlinear c :=
    ⟨c, fun i hi => by
      show c * (i + 1) < (i + 1) ^ 2
      rw [Nat.pow_two]
      exact Nat.mul_lt_mul_of_pos_right (show c < i + 1 by omega) (show 0 < i + 1 by omega)⟩

/-- The stepper for `whole S`: two degree-doubling stages per step, each exactly one
multiplication per degree of freedom, and exactly one bit per multiplication. -/
def stepper (S : Nat) : NoFaithfulGrain.Stepper (whole S) where
  logDegree := 2
  stageMults i := i + 1
  info i := 2 * (i + 1)
  stage_linear _ := Nat.le_refl _
  info_le_mults _ := Nat.le_refl _

/-- The concrete witness whole: side cut off at `4`, so the floor is `23` multiplications. -/
def W : NoFaithfulGrain.Whole := whole 4

/-- The concrete stepper for `W`. -/
def s : NoFaithfulGrain.Stepper W := stepper 4

/-- The values of the witness whole. -/
theorem W_values (i : Nat) :
    W.n i = i + 1 ∧ W.side i = 4 ∧ W.mults i = max ((i + 1) ^ 2) 23 ∧ W.info i = (i + 1) ^ 2 := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  show W.mults i = max ((i + 1) ^ 2) (leastCost 4)
  rw [leastCost_four]
  rfl

/-- The values of the stepper. -/
theorem s_values (i : Nat) : s.logDegree = 2 ∧ s.stageMults i = W.n i ∧ s.info i = 2 * (i + 1) :=
  ⟨rfl, rfl, rfl⟩

/-- What `no_faithful_grain` concludes at a resolution, for the witness. -/
abbrev GrainWrong (k i : Nat) : Prop :=
  k < W.n i ∧
    (∀ h : k ≤ W.n i, ¬ ∃ g : Vec k → Vec (W.n i), ∀ x, g (cutRecord h x) = x) ∧
    s.info i < W.info i ∧
    (∀ p : W.cm.Method (W.law i), (W.side i) ^ 9 ≤ (W.cm.cost p) ^ 4)

/-- The capstone on the witness with its threshold made explicit. From resolution
`max i₀ (max 2 k)` on, the `k`-channel record does not determine the state, the stepper carries
less than the whole (`2 (i + 1)` bits against `(i + 1) ^ 2`), and exact emulation still pays
the floor. -/
theorem witness_capstone (k i₀ i : Nat) (hi : max i₀ (max 2 k) ≤ i) : GrainWrong k i := by
  refine ⟨by show k < i + 1; omega,
    fun h => measurement_ceiling _ k h (by show k < i + 1; omega), ?_, fun p => cost_floor W i p⟩
  show 2 * (i + 1) < (i + 1) ^ 2
  rw [Nat.pow_two]
  exact Nat.mul_lt_mul_of_pos_right (show 2 < i + 1 by omega) (show 0 < i + 1 by omega)

/-- `no_faithful_grain` applied to the witness. -/
theorem witness_no_faithful_grain (k i₀ : Nat) :
    ∃ N, i₀ ≤ N ∧ ∀ i, N ≤ i → GrainWrong k i :=
  no_faithful_grain W k s i₀

/-! ## 4. Why the side cannot grow without bound: the encodings -/

/-- An integer written as a natural number without loss: `2a` for `a ≥ 0`, `2a + 1` for `-(a + 1)`. -/
def toCode : Int → Nat
  | .ofNat a => 2 * a
  | .negSucc a => 2 * a + 1

theorem toCode_injective : Function.Injective toCode := by
  intro z w h
  cases z with
  | ofNat a =>
    cases w with
    | ofNat b => simp only [toCode] at h; exact congrArg Int.ofNat (by omega)
    | negSucc b => simp only [toCode] at h; omega
  | negSucc a =>
    cases w with
    | ofNat b => simp only [toCode] at h; omega
    | negSucc b => simp only [toCode] at h; exact congrArg Int.negSucc (by omega)

/-- If `2 ^ x * u = 2 ^ x' * v` with `u`, `v` odd, then `x = x'` and `u = v`: the number of
factors `2` of a natural number is determined by the number. -/
theorem pow_two_odd_inj : ∀ x x' u v : Nat, u % 2 = 1 → v % 2 = 1 →
    2 ^ x * u = 2 ^ x' * v → x = x' ∧ u = v
  | 0, 0, u, v, _, _, h => ⟨rfl, by simpa using h⟩
  | 0, x' + 1, u, v, hu, _, h => by
      exfalso
      rw [Nat.pow_succ'] at h
      obtain ⟨w, hw⟩ : ∃ w, 2 ^ x' * v = w := ⟨_, rfl⟩
      rw [Nat.mul_assoc, hw] at h
      omega
  | x + 1, 0, u, v, _, hv, h => by
      exfalso
      rw [Nat.pow_succ'] at h
      obtain ⟨w, hw⟩ : ∃ w, 2 ^ x * u = w := ⟨_, rfl⟩
      rw [Nat.mul_assoc, hw] at h
      omega
  | x + 1, x' + 1, u, v, hu, hv, h => by
      rw [Nat.pow_succ', Nat.pow_succ'] at h
      obtain ⟨p, hp⟩ : ∃ p, 2 ^ x * u = p := ⟨_, rfl⟩
      obtain ⟨q, hq⟩ : ∃ q, 2 ^ x' * v = q := ⟨_, rfl⟩
      rw [Nat.mul_assoc, Nat.mul_assoc, hp, hq] at h
      obtain ⟨e1, e2⟩ := pow_two_odd_inj x x' u v hu hv (by omega)
      exact ⟨by rw [e1], e2⟩

/-- A pairing of two natural numbers into one. -/
def pair (x y : Nat) : Nat := 2 ^ x * (2 * y + 1)

theorem pair_inj (x x' y y' : Nat) (h : pair x y = pair x' y') : x = x' ∧ y = y' := by
  obtain ⟨e1, e2⟩ := pow_two_odd_inj x x' (2 * y + 1) (2 * y' + 1) (by omega) (by omega) h
  exact ⟨e1, by omega⟩

/-- A vector of `k` natural numbers written as one natural number. -/
def encVec : (k : Nat) → (Fin k → Nat) → Nat
  | 0, _ => 1
  | k + 1, f => pair (f (Fin.last k)) (encVec k (fun i => f i.castSucc))

theorem encVec_injective (k : Nat) : Function.Injective (encVec k) := by
  induction k with
  | zero =>
    intro f g _
    funext i
    exact i.elim0
  | succ k ih =>
    intro f g h
    rw [encVec] at h
    obtain ⟨h1, h2⟩ := pair_inj _ _ _ _ h
    funext i
    refine Fin.lastCases (motive := fun i => f i = g i) (by simpa using h1) (fun a => ?_) i
    simpa using congrFun (ih h2) a

/-- A matrix written as one natural number. -/
def code (m : Nat) (a : IntMat m) : Nat :=
  encVec m (fun i => encVec m (fun j => toCode (a i j)))

theorem code_injective (m : Nat) : Function.Injective (code m) := by
  intro a b h
  funext i
  funext j
  exact toCode_injective (congrFun (encVec_injective m (congrFun (encVec_injective m h) i)) j)

/-- Powers of `3` are odd. -/
private theorem odd_pow_three : ∀ y : Nat, 3 ^ y % 2 = 1
  | 0 => by decide
  | y + 1 => by
      rw [Nat.pow_succ]
      have h := odd_pow_three y
      omega

/-- Smaller exponents give smaller powers of `3`. -/
private theorem three_pow_lt {y z : Nat} (h : y < z) : 3 ^ y < 3 ^ z :=
  Nat.pow_lt_pow_right (by decide) h

open Classical in
/-- The matrix with a given code, if there is one; the zero matrix otherwise. Choice picks the
matrix, and `code_injective` says there is only one. -/
noncomputable def uncode (m : Nat) (x : Nat) : IntMat m :=
  if h : ∃ a : IntMat m, code m a = x then Classical.choose h else fun _ _ => 0

/-- `uncode` undoes `code`. -/
private theorem uncode_code (m : Nat) (a : IntMat m) : uncode m (code m a) = a := by
  rw [uncode, dite_eq_left ⟨a, rfl⟩]
  exact code_injective m
    (Classical.choose_spec (⟨a, rfl⟩ : ∃ a' : IntMat m, code m a' = code m a))

/-- Distinct exponents give distinct powers of `3`. -/
private theorem three_pow_inj {y z : Nat} (h : 3 ^ y = 3 ^ z) : y = z := by
  rcases Nat.lt_or_ge y z with hl | hl
  · have hl' : 3 ^ y < 3 ^ z := three_pow_lt hl
    rw [h] at hl'
    exact absurd hl' (Nat.lt_irrefl _)
  · rcases Nat.lt_or_ge z y with hl2 | hl2
    · have hl3 : 3 ^ z < 3 ^ y := three_pow_lt hl2
      rw [← h] at hl3
      exact absurd hl3 (Nat.lt_irrefl _)
    · exact Nat.le_antisymm hl2 hl

/-- A corner entry determines its pair of codes. -/
private theorem corner_pair_unique {x y X Y : Nat}
    (h : ((2 ^ x * 3 ^ y : Nat) : Int) = ((2 ^ X * 3 ^ Y : Nat) : Int)) : X = x ∧ Y = y := by
  obtain ⟨e1, e2⟩ :=
    pow_two_odd_inj x X (3 ^ y) (3 ^ Y) (odd_pow_three y) (odd_pow_three Y) (Int.natCast_inj.mp h)
  exact ⟨e1.symm, (three_pow_inj e2).symm⟩

open Classical in
/-- Read a corner entry `k` back as a product of matrices. The entry written by
`matMul_contains_all` is `((2 ^ code a * 3 ^ code b : Nat) : Int)`; its two power factors are the
codes of `a` and `b`, which `corner_pair_unique` says are determined. -/
noncomputable def decodeProduct (m : Nat) (k : Int) : IntMat m :=
  if h : ∃ x y : Nat, k = ((2 ^ x * 3 ^ y : Nat) : Int) then
    IntMat.mul (uncode m (Classical.choose h)) (uncode m (Classical.choose_spec h).choose)
  else fun _ _ => 0

/-- Reading back the corner entry returns the product. -/
theorem decodeProduct_code (m : Nat) (a b : IntMat m) :
    decodeProduct m ((2 ^ code m a * 3 ^ code m b : Nat) : Int) = IntMat.mul a b := by
  have h : ∃ x y : Nat, ((2 ^ code m a * 3 ^ code m b : Nat) : Int) =
      ((2 ^ x * 3 ^ y : Nat) : Int) := ⟨code m a, code m b, rfl⟩
  rw [decodeProduct, dite_eq_left h]
  obtain ⟨e1, e2⟩ := corner_pair_unique (Classical.choose_spec h).choose_spec
  have u1 : uncode m (Classical.choose h) = a := by
    rw [e1]
    exact uncode_code m a
  have u2 : uncode m (Classical.choose_spec h).choose = b := by
    rw [e2]
    exact uncode_code m b
  exact (congrArg (fun X => IntMat.mul X (uncode m (Classical.choose_spec h).choose)) u1).trans
    (congrArg (IntMat.mul a) u2)

/-! ## 5. Why the side cannot grow without bound: the containment -/

/-- A sum of zeros is zero. -/
private theorem finSumZ_zero : ∀ n : Nat, ∀ g : Fin n → Int, (∀ j, g j = 0) → finSumZ n g = 0
  | 0, _, _ => rfl
  | n + 1, g, hg => by rw [finSumZ, hg 0, finSumZ_zero n _ (fun j => hg j.succ)]; rfl

/-- A sum with every term zero but the first is the first term. -/
private theorem finSumZ_corner {s : Nat} (f : Fin s → Int) (h : ∀ j : Fin s, j.val ≠ 0 → f j = 0)
    (hs : 0 < s) : finSumZ s f = f ⟨0, hs⟩ := by
  obtain ⟨s₀, rfl⟩ : ∃ s₀, s = s₀ + 1 := ⟨s - 1, by omega⟩
  show f 0 + finSumZ s₀ (fun j => f j.succ) = f 0
  rw [finSumZ_zero s₀ _ (fun j => h j.succ (Nat.succ_ne_zero j.val))]
  rw [Int.add_zero]

/-- `c` in the corner entry `z, z` and `0` in every other entry. -/
def cornerEncode (c : Int) {s : Nat} (z i j : Fin s) : Int := if i = z ∧ j = z then c else 0

/-- The corner entry of the product of two corner-encoded matrices. -/
private theorem corner_mul (s m : Nat) (hs : 1 ≤ s) (a b : IntMat m) :
    IntMat.mul (cornerEncode ((2 ^ code m a : Nat) : Int) ⟨0, hs⟩)
      (cornerEncode ((3 ^ code m b : Nat) : Int) ⟨0, hs⟩) ⟨0, hs⟩ ⟨0, hs⟩ =
      ((2 ^ code m a * 3 ^ code m b : Nat) : Int) := by
  unfold IntMat.mul
  rw [finSumZ_corner (fun j => cornerEncode ((2 ^ code m a : Nat) : Int) ⟨0, hs⟩ ⟨0, hs⟩ j *
    cornerEncode ((3 ^ code m b : Nat) : Int) ⟨0, hs⟩ j ⟨0, hs⟩) ?_ (by omega)]
  · show cornerEncode _ _ _ _ * cornerEncode _ _ _ _ = _
    rw [cornerEncode, cornerEncode, ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩, Int.natCast_mul]
  · intro j hj
    have hjz : j ≠ (⟨0, hs⟩ : Fin s) := by
      intro e
      rw [e] at hj
      exact hj rfl
    rw [cornerEncode, cornerEncode, ite_eq_right (fun h => hjz h.2), Int.zero_mul]

/-- A product of side `s ≥ 1` contains a product of every side `m`, with encoders that are not
linear: the codes `2 ^ (code a)` and `3 ^ (code b)` go into the top-left entries, and the
top-left entry of the result is `2 ^ (code a) * 3 ^ (code b)`, which determines the pair. -/
noncomputable def matMul_contains_all {s : Nat} (hs : 1 ≤ s) (m : Nat) :
    Contains (matMulLaw s) (matMulLaw m) :=
  ⟨fun a => cornerEncode ((2 ^ code m a : Nat) : Int) ⟨0, hs⟩,
   fun b => cornerEncode ((3 ^ code m b : Nat) : Int) ⟨0, hs⟩,
   fun c => decodeProduct m (c ⟨0, hs⟩ ⟨0, hs⟩),
   fun a b => by
     show decodeProduct m (IntMat.mul _ _ ⟨0, hs⟩ ⟨0, hs⟩) = IntMat.mul a b
     rw [corner_mul s m hs (fun i j => a i j) (fun i j => b i j)]
     exact decodeProduct_code m (fun i j => a i j) (fun i j => b i j)⟩

/-! ## 6. Why the side cannot grow without bound: the consequences -/

/-- In any cost model with the floor at every side, a method for a law that contains a
non-empty product pays the floor of every side: restrict it to that product. -/
theorem cost_bounds_every_side {cm : WholeAndCuts.ExactCostModel}
    (hfloor : ∀ t (q : cm.Method (matMulLaw t)), t ^ 9 ≤ cm.cost q ^ 4)
    {law : BilinearLaw} {s : Nat} (r : Contains law (matMulLaw s)) (hs : 1 ≤ s)
    (method : cm.Method law) (m : Nat) : m ^ 9 ≤ cm.cost method ^ 4 :=
  Nat.le_trans (hfloor m (cm.restrict (containsComp r (matMul_contains_all hs m)) method))
    (Nat.pow_le_pow_left (cm.cost_restrict_le _ method) 4)

/-- No whole-number cost pays the floor of its own successor. -/
theorem succ_pow_not_le_floor (C : Nat) : ¬ (C + 1) ^ 9 ≤ C ^ 4 := by
  intro h
  by_cases hC : C = 0
  · subst hC
    simp at h
  · have h1 : C ^ 4 ≤ C ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : C + 1 ≤ C := (Nat.pow_le_pow_iff_left (n := 9) (by omega)).mp (Nat.le_trans h h1)
    omega

/-- A cost model with the floor at every side has no method at all for a law that contains a
non-empty product. -/
theorem floor_everywhere_blocks_methods {cm : WholeAndCuts.ExactCostModel}
    (hfloor : ∀ t (q : cm.Method (matMulLaw t)), t ^ 9 ≤ cm.cost q ^ 4)
    {law : BilinearLaw} {s : Nat} (r : Contains law (matMulLaw s)) (hs : 1 ≤ s) :
    ∀ _ : cm.Method law, False := by
  intro p
  exact succ_pow_not_le_floor (cm.cost p) (cost_bounds_every_side hfloor r hs p (cm.cost p + 1))

/-- In any `Whole`, once one exact step contains a non-empty product, the sides at all
resolutions are bounded by the cost of that step: `side j ^ 9 ≤ C ^ 4` for every `j`. -/
theorem whole_side_bounded (W : NoFaithfulGrain.Whole) (i₀ : Nat) (h₁ : 1 ≤ W.side i₀) (j : Nat) :
    (W.side j) ^ 9 ≤ (W.cm.cost (W.ownStep i₀)) ^ 4 := by
  obtain ⟨r⟩ := W.step_contains i₀
  have h := W.mult_floor j
    (W.cm.restrict (containsComp r (matMul_contains_all h₁ (W.side j))) (W.ownStep i₀))
  rw [(NoFaithfulGrain.omega_exponents W).1, (NoFaithfulGrain.omega_exponents W).2] at h
  exact Nat.le_trans h (Nat.pow_le_pow_left (W.cm.cost_restrict_le _ _) 4)

/-- A `Whole` whose sides grow without bound contains no non-empty product at any resolution:
`side i = 0` for every `i`, and the cost floor is `0 ≤ C ^ 4`, which says nothing. -/
theorem unbounded_side_forces_zero (W : NoFaithfulGrain.Whole)
    (hu : ∀ B, ∃ j, B < W.side j) : ∀ i, W.side i = 0 := by
  intro i
  by_cases h : 1 ≤ W.side i
  · obtain ⟨j, hj⟩ := hu (W.cm.cost (W.ownStep i))
    have hj1 : W.cm.cost (W.ownStep i) + 1 ≤ W.side j := hj
    exact absurd (Nat.le_trans (Nat.pow_le_pow_left hj1 9) (whole_side_bounded W i h j))
      (succ_pow_not_le_floor (W.cm.cost (W.ownStep i)))
  · have h0 : W.side i = 0 := by omega
    exact h0

end WholeWitness

#print axioms WholeWitness.leastCost_pays
#print axioms WholeWitness.leastCost_min
#print axioms WholeWitness.leastCost_below
#print axioms WholeWitness.leastCost_mono
#print axioms WholeWitness.leastCost_four
#print axioms WholeWitness.cutoffCM_floor
#print axioms WholeWitness.cutoffCM_cost_ge
#print axioms WholeWitness.cutoffCM_method_max
#print axioms WholeWitness.W_values
#print axioms WholeWitness.s_values
#print axioms WholeWitness.witness_capstone
#print axioms WholeWitness.witness_no_faithful_grain
#print axioms WholeWitness.toCode_injective
#print axioms WholeWitness.pow_two_odd_inj
#print axioms WholeWitness.pair_inj
#print axioms WholeWitness.encVec_injective
#print axioms WholeWitness.code_injective
#print axioms WholeWitness.decodeProduct_code
#print axioms WholeWitness.cost_bounds_every_side
#print axioms WholeWitness.succ_pow_not_le_floor
#print axioms WholeWitness.floor_everywhere_blocks_methods
#print axioms WholeWitness.whole_side_bounded
#print axioms WholeWitness.unbounded_side_forces_zero
