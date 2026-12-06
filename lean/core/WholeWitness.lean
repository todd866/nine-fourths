import NoFaithfulGrain

/-!
# A consistency witness for `NoFaithfulGrain.Whole` (and why `LinearContains` is required)

`NoFaithfulGrain` proves what follows from the premises in `Whole` and `Stepper`. This file
constructs an explicit, cutoff-free witness `W : NoFaithfulGrain.Whole` and `s : Stepper W`
whose matrix product side `(i + 1) ^ 4`, degrees of freedom `(i + 1) ^ 8`, information rate
`(i + 1) ^ 9`, and `9/4` cost floor ALL grow without bound. It also proves why the original
unrestricted `WholeAndCuts.Contains` forced a fixed cutoff and had to be replaced by
`LinearContains`.

## What the witness shows

* `W` is a concrete `NoFaithfulGrain.Whole` and `s` a concrete `NoFaithfulGrain.Stepper W` with
  no cutoff `S`:
  * degrees of freedom `n i = (i + 1) ^ 8`, growing monotonically without bound;
  * matrix product side `side i = (i + 1) ^ 4`, growing monotonically without bound;
  * one exact step is the `(3 * side i) × (3 * side i)` commutator law `coordCommLaw`, which
    linearly contains `side i × side i` matrix multiplication (`coordCommLaw_linearContains_matMul`);
  * the cost model `linearFloorCM` has **no cutoff**: a method for `law` is a declared cost `d`
    that pays `leastCost m` for EVERY `coordMatMulLaw m` linearly contained in `law` (for all `m`);
  * by `WholeAndCuts.linearContains_matMul_le_dim`, `coordCommLaw (3 * s)` cannot linearly
    contain any `m × m` matrix product with `m > 3 * s`, so `linearFloorCM_comm_method` realizes
    `coordCommLaw (3 * s)` at exact cost `leastCost (3 * s)`;
  * the whole produces `info i = (i + 1) ^ 9 = leastCost ((i + 1) ^ 4) ≤ leastCost (3 * (i + 1) ^ 4)`,
    super-linear in `n i = (i + 1) ^ 8` and strictly tied to the `9/4` floor;
  * the stepper has two stages of cost `(i + 1) ^ 8` each (`info i = 2 * (i + 1) ^ 8`). From
    resolution `max i₀ (max 2 k)` on, all three conclusions of `no_faithful_grain` hold
    (`witness_capstone`), and the exact cost floor exceeds every bound `B` (`witness_cost_unbounded`).

## Why unrestricted `WholeAndCuts.Contains` forces a cutoff (Sections 4–6)

`WholeAndCuts.Contains` lets the encoders be arbitrary functions, linear or not. With that
freedom a product of side `s ≥ 1` contains a product of every side `m`: put `2 ^ (code a)` and
`3 ^ (code b)` in the top-left entries and read the corner entry back (`matMul_contains_all`).
Hence any `WholeAndCuts.ExactCostModel` paying the `9/4` floor at every side has NO method at all
for any law containing a nonempty matrix product (`floor_everywhere_blocks_methods`). Upgrading
`NoFaithfulGrain` to `LinearContains` closes this nonlinear packing loophole via
`linearContains_matMul_le_dim`.

Everything here is core Lean 4 (`Init` only), with standard axioms `[propext, Classical.choice, Quot.sound]`.
`leastCost`, `linearFloorCM`, `W`, and `s` use `Classical.choice` only via `WholeAndCuts`'s
linear algebra / commutator witness (`linearContains_matMul_le_dim`, `coordCommLaw_linearContains_matMul`).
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

/-- Exact floor for fourth powers: `(t ^ 4) ^ (9/4) = t ^ 9`. -/
theorem leastCost_pow_four (t : Nat) : leastCost (t ^ 4) = t ^ 9 := by
  have heq : (t ^ 4) ^ 9 = (t ^ 9) ^ 4 := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm 4 9]
  refine Nat.le_antisymm (leastCost_min (t ^ 4) (t ^ 9) (by rw [heq]; exact Nat.le_refl _)) ?_
  have hpays : (t ^ 9) ^ 4 ≤ (leastCost (t ^ 4)) ^ 4 := by
    rw [← heq]
    exact leastCost_pays (t ^ 4)
  exact (Nat.pow_le_pow_iff_left (n := 4) (by decide)).mp hpays

/-- The exponents of `9 / 4`, as in `NoFaithfulGrain.omega_exponents`. -/
private theorem nine_fourths_exponents :
    (9 / 4 : Rat).num.natAbs = 9 ∧ (9 / 4 : Rat).den = 4 := by
  rw [Rat.div_def, Rat.inv_def, Rat.mul_def]
  decide

/-! ## 2. The cutoff-free cost model under linear containment -/

/-- A declared cost `d` fits a coordinate bilinear law when it pays the `9/4` floor for EVERY
    matrix product that `law` linearly contains (with no cutoff). -/
def LinearFits (law : CoordBilinearLaw) (d : Nat) : Prop :=
  ∀ m (_ : LinearContains law (coordMatMulLaw m)), leastCost m ≤ d

/-- The cutoff-free exact cost model on coordinate bilinear laws under `LinearContains`. A method
    for `law` is a declared multiplication count `d` together with a proof that `d` covers the
    `9/4` floor of every matrix product linearly contained in `law`. Restriction keeps `d` via
    `linearContainsComp`. -/
def linearFloorCM : WholeAndCuts.LinearExactCostModel where
  Method law := { d : Nat // LinearFits law d }
  cost q := q.val
  restrict r q := ⟨q.val, fun m hm => q.2 m (linearContainsComp r hm)⟩
  cost_restrict_le _ _ := Nat.le_refl _

/-- Every method of a matrix product of any side `m` pays its `9/4` floor (with no cutoff). -/
theorem linearFloorCM_floor (m : Nat) (q : linearFloorCM.Method (coordMatMulLaw m)) :
    m ^ 9 ≤ linearFloorCM.cost q ^ 4 :=
  Nat.le_trans (leastCost_pays m)
    (Nat.pow_le_pow_left (q.2 m (linearContainsRefl (coordMatMulLaw m))) 4)

/-- Every method of a law that linearly contains `m × m` multiplication costs at least `leastCost m`. -/
theorem linearFloorCM_cost_ge (m : Nat) {law : CoordBilinearLaw}
    (r : LinearContains law (coordMatMulLaw m)) (q : linearFloorCM.Method law) :
    leastCost m ≤ linearFloorCM.cost q :=
  q.2 m r

/-- If `m * m ≤ n * n` then `m ≤ n`. -/
private theorem le_of_sq_le_sq {m n : Nat} (h : m * m ≤ n * n) : m ≤ n := by
  by_cases hle : m ≤ n
  · exact hle
  · exfalso
    have hlt : n < m := by omega
    have hsq : n * n < m * m := by
      cases n with
      | zero => exact Nat.mul_pos (by omega) (by omega)
      | succ n' =>
        have h1 : (n' + 1) * (n' + 1) < m * (n' + 1) := Nat.mul_lt_mul_of_pos_right hlt (by omega)
        have h2 : m * (n' + 1) < m * m := Nat.mul_lt_mul_of_pos_left hlt (by omega)
        exact Nat.lt_trans h1 h2
    omega

/-- The `(3s) × (3s)` commutator law admits a method in `linearFloorCM` of cost `leastCost (3 * s)`,
    because `linearContains_matMul_le_dim` caps every linearly contained product at side `m ≤ 3 * s`. -/
def linearFloorCM_comm_method (s : Nat) : linearFloorCM.Method (coordCommLaw (3 * s)) :=
  ⟨leastCost (3 * s), fun m hm => by
    have hdim : m * m ≤ (3 * s) * (3 * s) := linearContains_matMul_le_dim hm
    exact leastCost_mono (le_of_sq_le_sq hdim)⟩

private theorem linearFloorCM_comm_cost (s : Nat) :
    linearFloorCM.cost (linearFloorCM_comm_method s) = leastCost (3 * s) := rfl

/-! ## 3. The unbounded `9/4` witness -/

/-- An unbounded `NoFaithfulGrain.Whole` with no cutoff:
    * `n i = (i + 1) ^ 8` degrees of freedom;
    * `side i = (i + 1) ^ 4` contained matrix product side;
    * `law i = coordCommLaw (3 * (i + 1) ^ 4)`;
    * `mults i = leastCost (3 * (i + 1) ^ 4)`;
    * `info i = (i + 1) ^ 9 = side i ^ (9/4) = n i ^ (9/8)`, super-linear in `n i` and never
      above `mults i`. -/
def W : NoFaithfulGrain.Whole where
  n i := (i + 1) ^ 8
  n_mono i j hij := Nat.pow_le_pow_left (by omega) 8
  n_unbounded b := ⟨b, by
    have h1 : b < b + 1 := by omega
    have hpos : 0 < b + 1 := by omega
    have h2 : b + 1 ≤ (b + 1) ^ 8 := Nat.le_self_pow (by decide) (b + 1)
    exact Nat.lt_of_lt_of_le h1 h2⟩
  side i := (i + 1) ^ 4
  side_mono i j hij := Nat.pow_le_pow_left (by omega) 4
  side_unbounded b := ⟨b, by
    have h1 : b < b + 1 := by omega
    have h2 : b + 1 ≤ (b + 1) ^ 4 := Nat.le_self_pow (by decide) (b + 1)
    exact Nat.lt_of_lt_of_le h1 h2⟩
  cm := linearFloorCM
  law i := coordCommLaw (3 * (i + 1) ^ 4)
  step_contains i := coordCommLaw_linearContains_matMul ((i + 1) ^ 4)
  ownStep i := linearFloorCM_comm_method ((i + 1) ^ 4)
  omega := 9 / 4
  omega_eq_nine_fourths := rfl
  mult_floor i q := by
    rw [nine_fourths_exponents.1, nine_fourths_exponents.2]
    exact linearFloorCM_floor ((i + 1) ^ 4) q
  mults i := leastCost (3 * (i + 1) ^ 4)
  mults_eq_cost i := (linearFloorCM_comm_cost ((i + 1) ^ 4)).symm
  info i := (i + 1) ^ 9
  info_le_mults i := by
    rw [← leastCost_pow_four (i + 1)]
    exact leastCost_mono (by
      have hp : 0 < (i + 1) ^ 4 := Nat.pow_pos (by omega)
      omega)
  info_superlinear c := by
    refine ⟨c, fun i hi => ?_⟩
    have hlt : c < i + 1 := by omega
    have hpos : 0 < (i + 1) ^ 8 := Nat.pow_pos (by omega)
    have hmul : c * (i + 1) ^ 8 < (i + 1) * (i + 1) ^ 8 :=
      Nat.mul_lt_mul_of_pos_right hlt hpos
    have hpow : (i + 1) * (i + 1) ^ 8 = (i + 1) ^ 9 := by
      rw [← Nat.pow_succ']
    rw [hpow] at hmul
    exact hmul

/-- The concrete fixed-degree stepper for `W`: two degree-doubling stages per step, each
    one multiplication per degree of freedom `(i + 1) ^ 8`, and one bit per multiplication. -/
def s : NoFaithfulGrain.Stepper W where
  logDegree := 2
  stageMults i := (i + 1) ^ 8
  info i := 2 * (i + 1) ^ 8
  stage_linear _ := Nat.le_refl _
  info_le_mults _ := Nat.le_refl _

/-- The values of the witness whole. -/
theorem W_values (i : Nat) :
    W.n i = (i + 1) ^ 8 ∧ W.side i = (i + 1) ^ 4 ∧
      W.mults i = leastCost (3 * (i + 1) ^ 4) ∧ W.info i = (i + 1) ^ 9 := by
  dsimp only [W]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The values of the stepper. -/
theorem s_values (i : Nat) : s.logDegree = 2 ∧ s.stageMults i = W.n i ∧ s.info i = 2 * (i + 1) ^ 8 :=
  ⟨rfl, rfl, rfl⟩

/-- What `no_faithful_grain` concludes at a resolution, for the witness. -/
abbrev GrainWrong (k i : Nat) : Prop :=
  k < W.n i ∧
    (∀ h : k ≤ W.n i, ¬ ∃ g : Vec k → Vec (W.n i), ∀ x, g (cutRecord h x) = x) ∧
    s.info i < W.info i ∧
    (∀ p : W.cm.Method (W.law i), (W.side i) ^ 9 ≤ (W.cm.cost p) ^ 4)

/-- The capstone on the unbounded witness with its threshold made explicit. From resolution
    `max i₀ (max 2 k)` on, the `k`-channel record does not determine the state, the stepper carries
    less than the whole (`2 (i + 1) ^ 8` bits against `(i + 1) ^ 9`), and exact emulation pays the
    growing `9/4` floor. -/
theorem witness_capstone (k i₀ i : Nat) (hi : max i₀ (max 2 k) ≤ i) : GrainWrong k i := by
  have hk_lt_base : k < i + 1 := by omega
  have hbase_le_n : i + 1 ≤ (i + 1) ^ 8 := Nat.le_self_pow (by decide) (i + 1)
  have hk_lt_n : k < W.n i := Nat.lt_of_lt_of_le hk_lt_base hbase_le_n
  refine ⟨hk_lt_n, fun h => measurement_ceiling _ k h hk_lt_n, ?_, fun p => cost_floor W i p⟩
  have h2 : 2 < i + 1 := by omega
  have hpos : 0 < (i + 1) ^ 8 := Nat.pow_pos (by omega)
  have hmul : 2 * (i + 1) ^ 8 < (i + 1) * (i + 1) ^ 8 := Nat.mul_lt_mul_of_pos_right h2 hpos
  have hpow : (i + 1) * (i + 1) ^ 8 = (i + 1) ^ 9 := by
    rw [← Nat.pow_succ']
  rw [hpow] at hmul
  exact hmul

/-- `no_faithful_grain` applied to the unbounded witness. -/
theorem witness_no_faithful_grain (k i₀ : Nat) :
    ∃ N, i₀ ≤ N ∧ ∀ i, N ≤ i → GrainWrong k i :=
  no_faithful_grain W k s i₀

/-- `cost_floor_unbounded` applied to the witness: exact emulation cost exceeds every bound `B`. -/
theorem witness_cost_unbounded (B : Nat) :
    ∃ N, ∀ i, N ≤ i → ∀ p : W.cm.Method (W.law i), B < W.cm.cost p :=
  cost_floor_unbounded W B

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

/-- Negative control summary for unrestricted `Contains`: if an `ExactCostModel` satisfies the
    `9/4` floor at every side, and a family of laws `law : Nat → BilinearLaw` contains a nonempty
    matrix product of side `side i ≥ 1`, then NO law `law i` has any method in `cm` at all.
    This is why `NoFaithfulGrain` requires `LinearContains`. -/
theorem nonlinear_contains_blocks_unbounded_floor (cm : WholeAndCuts.ExactCostModel)
    (hfloor : ∀ t (q : cm.Method (matMulLaw t)), t ^ 9 ≤ cm.cost q ^ 4)
    {law : Nat → BilinearLaw} {side : Nat → Nat}
    (hcontains : ∀ i, ContainsMatMul (law i) (side i))
    (i : Nat) (h1 : 1 ≤ side i) :
    ∀ _ : cm.Method (law i), False := by
  obtain ⟨r⟩ := hcontains i
  exact floor_everywhere_blocks_methods hfloor r h1

end WholeWitness

#print axioms WholeWitness.leastCost_pays
#print axioms WholeWitness.leastCost_min
#print axioms WholeWitness.leastCost_below
#print axioms WholeWitness.leastCost_mono
#print axioms WholeWitness.leastCost_four
#print axioms WholeWitness.leastCost_pow_four
#print axioms WholeWitness.linearFloorCM_floor
#print axioms WholeWitness.linearFloorCM_cost_ge
#print axioms WholeWitness.W_values
#print axioms WholeWitness.s_values
#print axioms WholeWitness.witness_capstone
#print axioms WholeWitness.witness_no_faithful_grain
#print axioms WholeWitness.witness_cost_unbounded
#print axioms WholeWitness.toCode_injective
#print axioms WholeWitness.pow_two_odd_inj
#print axioms WholeWitness.pair_inj
#print axioms WholeWitness.encVec_injective
#print axioms WholeWitness.code_injective
#print axioms WholeWitness.decodeProduct_code
#print axioms WholeWitness.cost_bounds_every_side
#print axioms WholeWitness.succ_pow_not_le_floor
#print axioms WholeWitness.floor_everywhere_blocks_methods
#print axioms WholeWitness.nonlinear_contains_blocks_unbounded_floor
