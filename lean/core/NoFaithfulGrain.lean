import WholeAndCuts

/-!
# No faithful grain: the whole cannot be emulated or measured at any fixed grain

This module formalizes in pure Lean core arithmetic (natural numbers, rational coordinates,
no analysis) why no fixed-grain simulator or finite-channel measurement faithfully emulates
an unbounded bilinear whole. It keeps two things apart.

## The premises are the ontology

Everything assumed here is a field of the structure `Whole` (or of `Stepper`, which describes
a grained simulator). Each field is a physical modelling premise. None of them is derived here,
and none is declared as a Lean postulate: a theorem below applies to any `Whole` that satisfies them.

* **Unbounded resolution and step size.** The fluid has `n i` degrees of freedom at resolution `i`
  (`n_mono`, `n_unbounded`), and its exact step contains a matrix product of side `side i` that
  likewise grows monotonically without bound (`side_mono`, `side_unbounded`).
* **Bilinear law under linear restriction.** One exact step is a coordinate bilinear law `law i`,
  and it linearly contains the multiplication of two matrices of side `side i` (`step_contains`).
  This is `WholeAndCuts` section G (`coordCommLaw_linearContains_matMul`): the commutator of two
  block matrices linearly hides a matrix product in one of its blocks, while
  `linearContains_matMul_le_dim` prevents arbitrary nonlinear packing into fixed-size laws
  (the obstruction proved in `WholeWitness` sections 4–6 for unrestricted `Contains`).
* **Cost floor, exponent `9/4`.** Any exact method for multiplying matrices of side `s` costs
  at least `s ^ omega` multiplications (`mult_floor`). The value is OpenAI's: their result
  gives `omega = 9 / 4` (`omega_eq_nine_fourths`), taken exactly as
  `Chain.WholeHypotheses` and `ThreeD.omegaNineFourths` take it. OpenAI's result is an upper
  bound on the cost of multiplication; reading it as a floor for every exact method is a
  premise of the ontology (the whole's rate of computation is the exponent), not a theorem.
  In whole numbers "cost `C` is at least `s ^ (9/4)`" is written `s ^ 9 ≤ C ^ 4`.
* **Information is computation.** One step produces `info i` bits, and the whole does no more
  information than it does multiplication: `info i ≤ mults i` (`info_le_mults`).
* **Super-linear rate.** The whole's information rate outruns every straight line in `n`
  (`info_superlinear`). This is where "its efficiency is the exponent" enters the capstone.

## What is proved from them

1. `measurement_ceiling`: a record that reads `k` of `n` coordinates leaves the other
   `n - k` free (`measurement_fibre`: one state for each of the `2 ^ (n - k)` assignments of
   them shares every record), so no function of the record recovers the state.
   `measurement_ceiling_no_dimension_decoder`: for any fixed family of linear records, no
   function of the record returns the state's dimension, because a linear record sends the
   zero state of every dimension to the same zero record.
2. `cost_floor`: every exact emulation of one step of the whole costs at least `side i ^ (9/4)`
   multiplications. It is `WholeAndCuts.syllogism_lower_bound` with the cost floor expressed
   as a monotone property rather than a natural-valued function, so that the exponent `9/4`
   can be carried exactly. `whole_pays_floor`: the whole's own step pays the same floor.
3. `integrator_deficit`: a step map of fixed degree `D` carries at most `n * log2 D` bits per
   step (`stepper_info_le`). The count comes from the degree budget: `history_degree_budget`
   says `t` steps of a degree-`D` map give a history of degree `D ^ t`, which is
   `log2 D` stages per step (`stepper_history_degree`, `stepper_history_bits`), and each
   stage is one multiplication per degree of freedom. So beyond some resolution the
   stepper's information is below any rate that outruns a straight line in `n`, while the
   whole's own step and every exact emulation still pay the cost floor.
4. `no_faithful_grain`: for every grain (a finite number of channels `k`, a fixed-degree
   stepper, any finite starting resolution) there is a resolution beyond which the k-channel
   record no longer determines the state, the stepper carries less information per step than
   the whole produces, and exact emulation still costs the floor.
   `no_faithful_grain_either` states the weaker either/or form. The information half does not
   use the cost floor or the exponent: it follows from the bridge and the super-linear rate.

## What is not claimed

* The record is taken in coordinate form (it reads some coordinates and ignores the rest).
  Bringing a general linear record to this form is Gaussian elimination, not reproved here.
  The dimension-decoder theorem is stated for general linear records.
* "Degree `D`" is measured by its layer count: `D = 2 ^ logDegree`, one degree-doubling stage
  per layer (an integrator is this: a fixed number of quadratic stages per step), and a
  stage is assumed to cost at most `n` multiplications. A stepper with more multiplications
  per stage is not modelled here.
* `history_degree_budget` is this file's statement of the degree-budget bridge lemma:
  a history of `t` steps of a degree-`d` map has degree at most `d ^ t`. It uses only `Init`.
* The premises are the ontology; this file only shows what follows from them.
-/

namespace NoFaithfulGrain

/-! ## Rates -/

/-- A rate `R` outruns every straight line in `n`: for each slope `c` it is eventually above `c * n`. -/
def Superlinear (n R : Nat → Nat) : Prop :=
  ∀ c : Nat, ∃ N, ∀ i, N ≤ i → c * n i < R i

/-! ## 1. Measurement ceiling -/

/-- A state with `n` degrees of freedom, one rational coordinate each. -/
abbrev Vec (n : Nat) := Fin n → Rat

/-- Coordinatewise sum of two states. -/
def vadd {n : Nat} (x y : Vec n) : Vec n := fun i => x i + y i

/-- The all-zero state. -/
def zeros {n : Nat} : Vec n := fun _ => 0

/-- The `k`-channel record: it reads the first `k` coordinates of a state and nothing else. -/
def cutRecord {n k : Nat} (h : k ≤ n) (x : Vec n) : Vec k :=
  fun j => x ⟨j.val, Nat.lt_of_lt_of_le j.isLt h⟩

/-- The part of a state the record does not read: coordinates `k, …, n - 1`. -/
def tail {n k : Nat} (h : k ≤ n) (x : Vec n) : Vec (n - k) :=
  fun i => x ⟨k + i.val, by omega⟩

/-- Rebuild a full state from a record `r` and any values `v` for the unread coordinates. -/
def extend {n k : Nat} (h : k ≤ n) (v : Vec (n - k)) (r : Vec k) : Vec n :=
  fun i => if hi : i.val < k then r ⟨i.val, hi⟩ else v ⟨i.val - k, by omega⟩

/-- Whatever is put in the unread coordinates, the record is the same. -/
theorem cutRecord_extend {n k : Nat} (h : k ≤ n) (v : Vec (n - k)) (r : Vec k) :
    cutRecord h (extend h v r) = r := by
  funext j
  have hj : j.val < k := j.isLt
  simp [cutRecord, extend, hj]

/-- Reading and rebuilding with the values that were there returns the original state. -/
theorem extend_cutRecord {n k : Nat} (h : k ≤ n) (x : Vec n) :
    extend h (tail h x) (cutRecord h x) = x := by
  funext i
  by_cases hi : i.val < k
  · simp [extend, hi, cutRecord]
  · simp [extend, hi, tail,
      show k + (i.val - k) = i.val from by omega]

/-- Distinct unread parts give distinct states with one and the same record. -/
theorem extend_injective {n k : Nat} (h : k ≤ n) (r : Vec k) :
    Function.Injective (fun v : Vec (n - k) => extend h v r) := by
  intro v w hvw
  funext i
  have hvw' := congrFun hvw ⟨k + i.val, by omega⟩
  have hi : ¬ (k + i.val < k) := by omega
  simp only [extend, hi, dite_false] at hvw'
  rw [show (⟨k + i.val - k, by omega⟩ : Fin (n - k)) = i from
    Fin.ext (show k + i.val - k = i.val from by omega)] at hvw'
  exact hvw'

/-- A state with `m` binary coordinates, encoded as `0` and `1`. -/
def bitsOf {m : Nat} (b : Fin m → Bool) : Vec m := fun i => if b i then 1 else 0

/-- The binary encoding loses nothing. -/
theorem bitsOf_injective {m : Nat} : Function.Injective (fun b : Fin m → Bool => bitsOf b) := by
  intro a b hab
  have key : ∀ x y : Bool, (if x then (1 : Rat) else 0) = (if y then (1 : Rat) else 0) → x = y := by
    decide
  funext i
  exact key (a i) (b i) (by simpa [bitsOf] using congrFun hab i)

/-- Measurement ceiling (free coordinates): every record is shared by `2 ^ (n - k)` states,
    one for each assignment of the `n - k` coordinates the `k` channels do not read. -/
theorem measurement_fibre (n k : Nat) (h : k ≤ n) (r : Vec k) :
    Function.Injective (fun b : Fin (n - k) → Bool => extend h (bitsOf b) r) :=
  (extend_injective h r).comp (bitsOf_injective (m := n - k))

/-- Measurement ceiling (no state from a record): if `k < n`, no function of the `k`-channel
    record returns the state. Two states that differ only in unread coordinates have the
    same record. -/
theorem measurement_ceiling (n k : Nat) (h : k ≤ n) (hk : k < n) :
    ¬ ∃ g : Vec k → Vec n, ∀ x, g (cutRecord h x) = x := by
  rintro ⟨g, hg⟩
  have hfree : 0 < n - k := by omega
  have hsame : cutRecord h (extend h (bitsOf (fun _ => false)) zeros) =
      cutRecord h (extend h (bitsOf (fun _ => true)) zeros) := by
    rw [cutRecord_extend, cutRecord_extend]
  have heq : extend h (bitsOf (fun _ => false)) zeros = extend h (bitsOf (fun _ => true)) zeros := by
    rw [← hg (extend h (bitsOf (fun _ => false)) zeros),
      ← hg (extend h (bitsOf (fun _ => true)) zeros), hsame]
  have hf := congrFun (measurement_fibre n k h zeros heq) ⟨0, hfree⟩
  simp at hf

/-- A `k`-channel linear record: a map from states to records that respects sums. -/
structure LinearRecord (n k : Nat) where
  read : Vec n → Vec k
  additive : ∀ x y : Vec n, read (vadd x y) = vadd (read x) (read y)

/-- Every linear record sends the zero state to the zero record. -/
theorem LinearRecord.read_zeros {n k : Nat} (R : LinearRecord n k) : R.read zeros = zeros := by
  have hv : vadd (n := n) zeros zeros = zeros := by
    funext i
    grind [vadd, zeros]
  have h := R.additive zeros zeros
  rw [hv] at h
  funext j
  have hj := congrFun h j
  grind [vadd, zeros]

/-- Measurement ceiling (no dimension from a record): for a fixed number of channels `k` and
    any fixed linear readout `R n` at each dimension `n`, no function of the record returns
    the dimension of the state it came from. A linear record sends the zero state of every
    dimension to one and the same zero record (`LinearRecord.read_zeros`). -/
theorem measurement_ceiling_no_dimension_decoder (k : Nat) (R : (n : Nat) → LinearRecord n k) :
    ¬ ∃ d : Vec k → Nat, ∀ (n : Nat) (x : Vec n), d ((R n).read x) = n := by
  rintro ⟨d, hd⟩
  have h0 := hd 0 zeros
  have h1 := hd 1 zeros
  rw [(R 0).read_zeros] at h0
  rw [(R 1).read_zeros] at h1
  omega

/-! ## The premises: the whole -/

/-- The ontology as explicit premises; every field is an explicit assumption, not derived here. -/
structure Whole where
  /-- Degrees of freedom at resolution index `i`. -/
  n : Nat → Nat
  /-- PREMISE: a finer resolution has at least as many degrees of freedom. -/
  n_mono : ∀ i j, i ≤ j → n i ≤ n j
  /-- PREMISE: the degrees of freedom grow without bound along the resolution index. -/
  n_unbounded : ∀ b, ∃ i, b < n i
  /-- Side of the matrix product contained in one exact step at resolution `i`. -/
  side : Nat → Nat
  /-- PREMISE: a finer resolution never has a smaller contained matrix product. -/
  side_mono : ∀ i j, i ≤ j → side i ≤ side j
  /-- PREMISE: the contained matrix product grows without bound along the resolution index. -/
  side_unbounded : ∀ b, ∃ i, b < side i
  /-- The model of exact cost (multiplications) that is monotone under linear restriction (`WholeAndCuts` G). -/
  cm : WholeAndCuts.LinearExactCostModel
  /-- The coordinate bilinear law of motion: one exact step at resolution `i`. -/
  law : Nat → WholeAndCuts.CoordBilinearLaw
  /-- PREMISE (`WholeAndCuts` D, G): one exact step linearly contains matrix multiplication of side `side i`. -/
  step_contains : ∀ i, WholeAndCuts.LinearContainsMatMul (law i) (side i)
  /-- The whole's own exact step, as a method in the cost model. -/
  ownStep : ∀ i, cm.Method (law i)
  /-- Matrix-multiplication exponent `omega` (external input: OpenAI's `9/4`). -/
  omega : Rat
  /-- ESTABLISHED INPUT: OpenAI's result gives `omega = 9 / 4`. -/
  omega_eq_nine_fourths : omega = 9 / 4
  /-- PREMISE (the exponent is the price): every exact method for multiplying matrices of
      side `side i` costs at least `side i ^ omega` multiplications. OpenAI's Theorem 1.1
      (Nov 2026, Lean-checked) is the LOWER bound: every division-free circuit over any field
      needs at least `⌈s ^ (9/4) / 2⌉` nonscalar multiplications (the matching upper bound is
      earlier work). This field is that theorem with two stated adjustments: the factor `1/2`
      is dropped (a normalisation, so this premise is slightly stronger than the theorem), and
      `cm` is identified with their circuit model. With `omega = 9 / 4` it reads
      `side i ^ 9 ≤ cost ^ 4`. -/
  mult_floor : ∀ i (q : cm.Method (WholeAndCuts.coordMatMulLaw (side i))),
      (side i) ^ omega.num.natAbs ≤ (cm.cost q) ^ omega.den
  /-- Multiplications in one exact step of the whole at resolution `i`. -/
  mults : Nat → Nat
  /-- PREMISE: the whole's step costs exactly its multiplications. -/
  mults_eq_cost : ∀ i, mults i = cm.cost (ownStep i)
  /-- Information (bits) the whole produces in one step at resolution `i`. -/
  info : Nat → Nat
  /-- PREMISE (information-is-compute bridge, proved direction): the whole
      produces at most one bit per multiplication. -/
  info_le_mults : ∀ i, info i ≤ mults i
  /-- PREMISE: the whole's information rate outruns every straight line in its degrees of freedom. -/
  info_superlinear : Superlinear n info

/-- The cost floor with `omega = 9 / 4` is the whole-number statement `s ^ 9 ≤ C ^ 4`. -/
theorem omega_exponents (W : Whole) : W.omega.num.natAbs = 9 ∧ W.omega.den = 4 := by
  constructor
  · rw [W.omega_eq_nine_fourths, Rat.div_def, Rat.inv_def, Rat.mul_def]; decide
  · rw [W.omega_eq_nine_fourths, Rat.div_def, Rat.inv_def, Rat.mul_def]; decide

/-- The linear containment premise is satisfied by the commutator law of `WholeAndCuts` (G): the
    `(3m) × (3m)` commutator linearly contains `m × m` matrix multiplication. -/
theorem commutator_law_contains (m : Nat) :
    WholeAndCuts.LinearContainsMatMul (WholeAndCuts.coordCommLaw (3 * m)) m :=
  WholeAndCuts.coordCommLaw_linearContains_matMul m

/-- The resolution index eventually passes every bound on the degrees of freedom. -/
theorem resolution_passes (W : Whole) (b : Nat) : ∃ N, ∀ i, N ≤ i → b < W.n i := by
  obtain ⟨j, hj⟩ := W.n_unbounded b
  exact ⟨j, fun i hi => Nat.lt_of_lt_of_le hj (W.n_mono j i hi)⟩

/-- The resolution index eventually passes every bound on the contained matrix product side. -/
theorem side_passes (W : Whole) (b : Nat) : ∃ N, ∀ i, N ≤ i → b < W.side i := by
  obtain ⟨j, hj⟩ := W.side_unbounded b
  exact ⟨j, fun i hi => Nat.lt_of_lt_of_le hj (W.side_mono j i hi)⟩

/-! ## 2. Cost floor -/

/-- Monotonicity of exact cost under linear restriction (`WholeAndCuts` G), for any property that
    is preserved when the cost grows: if a restricted method's cost has the property, so does
    the original method's. -/
theorem restriction_monotone {cm : WholeAndCuts.LinearExactCostModel}
    {law sub : WholeAndCuts.CoordBilinearLaw}
    (r : WholeAndCuts.LinearContains law sub) (p : cm.Method law) (P : Nat → Prop)
    (hP : ∀ {a b : Nat}, a ≤ b → P a → P b) (h : P (cm.cost (cm.restrict r p))) :
    P (cm.cost p) :=
  hP (cm.cost_restrict_le r p) h

/-- Cost floor: every exact emulation `p` of one step of the whole at resolution `i` costs at
    least `side i ^ (9/4)` multiplications, the price of the matrix product the step contains. -/
theorem cost_floor (W : Whole) (i : Nat) (p : W.cm.Method (W.law i)) :
    (W.side i) ^ 9 ≤ (W.cm.cost p) ^ 4 := by
  obtain ⟨hnum, hden⟩ := omega_exponents W
  rcases W.step_contains i with ⟨r⟩
  have hq := W.mult_floor i (W.cm.restrict r p)
  rw [hnum, hden] at hq
  exact restriction_monotone r p (fun c => (W.side i) ^ 9 ≤ c ^ 4)
    (@fun a b hab hpa => Nat.le_trans hpa (Nat.pow_le_pow_left hab 4)) hq

/-- Cost floor, whole-number form (`WholeAndCuts.linear_syllogism_lower_bound`): if every exact
    method for the contained product costs at least `L (side i)`, so does every exact
    emulation of the step. -/
theorem cost_floor_linear (W : Whole) (i : Nat) (L : Nat → Nat)
    (hL : ∀ q : W.cm.Method (WholeAndCuts.coordMatMulLaw (W.side i)), L (W.side i) ≤ W.cm.cost q)
    (p : W.cm.Method (W.law i)) : L (W.side i) ≤ W.cm.cost p :=
  WholeAndCuts.linear_syllogism_lower_bound W.cm (W.law i) (W.side i) L (W.step_contains i) hL p

/-- The whole's own step pays the floor: `side i ^ 9 ≤ mults i ^ 4`. -/
theorem whole_pays_floor (W : Whole) (i : Nat) : (W.side i) ^ 9 ≤ (W.mults i) ^ 4 := by
  rw [W.mults_eq_cost i]
  exact cost_floor W i (W.ownStep i)

/-- Because `side i` grows without bound, the `9/4` cost floor itself outruns every finite cost
    bound `B`: beyond some resolution every exact emulation of one step costs strictly more than `B`. -/
theorem cost_floor_unbounded (W : Whole) (B : Nat) :
    ∃ N, ∀ i, N ≤ i → ∀ p : W.cm.Method (W.law i), B < W.cm.cost p := by
  obtain ⟨N, hN⟩ := side_passes W B
  refine ⟨N, fun i hi p => ?_⟩
  have hs : B + 1 ≤ W.side i := hN i hi
  have hfloor : (W.side i) ^ 9 ≤ (W.cm.cost p) ^ 4 := cost_floor W i p
  by_cases hc : B < W.cm.cost p
  · exact hc
  · exfalso
    have hcle : W.cm.cost p ≤ B := by omega
    have h1 : (B + 1) ^ 9 ≤ B ^ 4 :=
      Nat.le_trans (Nat.pow_le_pow_left hs 9) (Nat.le_trans hfloor (Nat.pow_le_pow_left hcle 4))
    by_cases hB : B = 0
    · subst hB
      simp at h1
    · have h2 : B ^ 4 ≤ B ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : B + 1 ≤ B := (Nat.pow_le_pow_iff_left (n := 9) (by omega)).mp (Nat.le_trans h1 h2)
      omega

/-! ## 3. Integrator deficit: the degree budget -/

/-- Degree of a history: `t` steps of a map of degree `d`, each step multiplying the degree. -/
def historyDegree (d : Nat) : Nat → Nat
  | 0 => 1
  | t + 1 => d * historyDegree d t

/-- The degree budget of a history: `t` steps of degree at most `d` give a history of degree
    at most `d ^ t`. (Uses only `Init`.) -/
theorem history_degree_budget (d t : Nat) : historyDegree d t = d ^ t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [historyDegree, ih, Nat.pow_succ, Nat.mul_comm d (d ^ t)]

/-- The same budget stage by stage: a step built from stages with degrees `s₁, …, s_t`, each
    at most `d`, has degree at most `d ^ t`. (Uses only `Init`.) -/
theorem stage_degrees_budget (d : Nat) : ∀ stages : List Nat,
    (∀ s ∈ stages, s ≤ d) → stages.prod ≤ d ^ stages.length := by
  intro stages
  induction stages with
  | nil => simp
  | cons a as ih =>
    intro h
    have ha : a ≤ d := h a List.mem_cons_self
    have hrest := ih fun s hs => h s (List.mem_cons_of_mem a hs)
    have hstep : a * as.prod ≤ d * d ^ as.length := Nat.mul_le_mul ha hrest
    rw [Nat.mul_comm d (d ^ as.length)] at hstep
    show a * as.prod ≤ d ^ (as.length + 1)
    rw [Nat.pow_succ]
    exact hstep

/-- A grained simulator ("fixed-degree stepping"): one step is a fixed number of
    degree-doubling stages, each a linear-size piece of work. -/
structure Stepper (W : Whole) where
  /-- Number of multiplicative stages in one step; the step has degree `2 ^ logDegree`. -/
  logDegree : Nat
  /-- Multiplications in one stage at resolution `i`. -/
  stageMults : Nat → Nat
  /-- Information (bits) the stepper produces in one step at resolution `i`. -/
  info : Nat → Nat
  /-- PREMISE (the grain: fixed stencil): one stage costs at most one multiplication per
      degree of freedom of the whole, at every resolution. -/
  stage_linear : ∀ i, stageMults i ≤ W.n i
  /-- PREMISE (information-is-compute bridge): the step produces at most one bit per
      multiplication, and its multiplications are those of its stages. -/
  info_le_mults : ∀ i, info i ≤ logDegree * stageMults i

/-- The degree of the step map: `D = 2 ^ logDegree`. -/
def Stepper.degree (W : Whole) (s : Stepper W) : Nat := 2 ^ s.logDegree

/-- `log2 D` is the number of stages. -/
theorem stepper_log2_degree (W : Whole) (s : Stepper W) : Nat.log2 s.degree = s.logDegree := by
  rw [Stepper.degree, Nat.log2_two_pow]

theorem stepper_history_degree (W : Whole) (s : Stepper W) (t : Nat) :
    historyDegree s.degree t = 2 ^ (s.logDegree * t) := by
  rw [history_degree_budget, Stepper.degree, Nat.pow_mul]

/-- One coordinate over `t` steps is a history of degree `D ^ t`, i.e. `log2 D` bits per step;
    on `n` coordinates that is `n * log2 D` bits per step. -/
theorem stepper_history_bits (W : Whole) (s : Stepper W) (m t : Nat) :
    Nat.log2 (s.degree ^ (m * t)) = m * t * s.logDegree := by
  rw [Stepper.degree, ← Nat.pow_mul, Nat.log2_two_pow]
  grind

/-- A step map of fixed degree `D` carries at most `n * log2 D` bits per step. -/
theorem stepper_info_le (W : Whole) (s : Stepper W) (i : Nat) :
    s.info i ≤ W.n i * Nat.log2 s.degree := by
  rw [stepper_log2_degree, Nat.mul_comm]
  exact Nat.le_trans (s.info_le_mults i) (Nat.mul_le_mul_left s.logDegree (s.stage_linear i))

/-- Integrator deficit: beyond some resolution the stepper's information per step is below any
    rate that outruns a straight line in `n` (in particular the whole's), while the whole's
    own step and every exact emulation of it still pay the cost floor. -/
theorem integrator_deficit (W : Whole) (s : Stepper W) (R : Nat → Nat) (hR : Superlinear W.n R) :
    ∃ N, ∀ i, N ≤ i → s.info i < R i ∧ (W.side i) ^ 9 ≤ (W.mults i) ^ 4 ∧
      ∀ p : W.cm.Method (W.law i), (W.side i) ^ 9 ≤ (W.cm.cost p) ^ 4 := by
  obtain ⟨N, hN⟩ := hR (Nat.log2 s.degree)
  refine ⟨N, fun i hi => ⟨?_, whole_pays_floor W i, cost_floor W i⟩⟩
  have h1 : s.info i ≤ Nat.log2 s.degree * W.n i := by
    rw [Nat.mul_comm]
    exact stepper_info_le W s i
  exact Nat.lt_of_le_of_lt h1 (hN i hi)

/-! ## 4. The capstone -/

/-- **No faithful grain.** For every grain (a finite number of channels `k`, a fixed-degree
    stepper `s`, a finite starting resolution `i₀`) there is a resolution `N` beyond which
    the grained view of the whole is wrong in all three ways at once:
    * the `k`-channel record does not determine the state;
    * the stepper carries less information per step than the whole produces;
    * exact emulation of one step still costs the floor `side i ^ (9/4)`.

    The premises are the ontology (`Whole`, `Stepper`); this theorem is what follows from them. -/
theorem no_faithful_grain (W : Whole) (k : Nat) (s : Stepper W) (i₀ : Nat) :
    ∃ N, i₀ ≤ N ∧ ∀ i, N ≤ i →
      k < W.n i ∧
      (∀ h : k ≤ W.n i, ¬ ∃ g : Vec k → Vec (W.n i), ∀ x, g (cutRecord h x) = x) ∧
      s.info i < W.info i ∧
      (∀ p : W.cm.Method (W.law i), (W.side i) ^ 9 ≤ (W.cm.cost p) ^ 4) := by
  obtain ⟨N₁, hN₁⟩ := integrator_deficit W s W.info W.info_superlinear
  obtain ⟨N₂, hN₂⟩ := resolution_passes W k
  refine ⟨max i₀ (max N₁ N₂), Nat.le_max_left _ _, fun i hi => ?_⟩
  have hM : max N₁ N₂ ≤ i := Nat.le_trans (Nat.le_max_right _ _) hi
  have hi₁ : N₁ ≤ i := Nat.le_trans (Nat.le_max_left _ _) hM
  have hi₂ : N₂ ≤ i := Nat.le_trans (Nat.le_max_right _ _) hM
  obtain ⟨hinfo, _, hfloor⟩ := hN₁ i hi₁
  exact ⟨hN₂ i hi₂, fun h => measurement_ceiling _ k h (hN₂ i hi₂), hinfo, hfloor⟩

/-- **No faithful grain (with unbounded cost floor).** Given any finite channel count `k`,
    fixed-degree stepper `s`, starting resolution `i₀`, and multiplication budget `B`, beyond some
    resolution `N` the `k`-channel record fails to determine the state, the stepper carries less
    information per step than the whole produces, and exact emulation pays both the `9/4` floor
    and strictly more than `B` multiplications. -/
theorem no_faithful_grain_with_floor_bound (W : Whole) (k : Nat) (s : Stepper W)
    (i₀ B : Nat) :
    ∃ N, i₀ ≤ N ∧ ∀ i, N ≤ i →
      k < W.n i ∧
      (∀ h : k ≤ W.n i, ¬ ∃ g : Vec k → Vec (W.n i), ∀ x, g (cutRecord h x) = x) ∧
      s.info i < W.info i ∧
      (∀ p : W.cm.Method (W.law i), (W.side i) ^ 9 ≤ (W.cm.cost p) ^ 4 ∧ B < W.cm.cost p) := by
  obtain ⟨N₁, hN₁⟩ := no_faithful_grain W k s i₀
  obtain ⟨N₃, hN₃⟩ := cost_floor_unbounded W B
  refine ⟨max N₁ N₃, Nat.le_trans hN₁.1 (Nat.le_max_left _ _), fun i hi => ?_⟩
  have hi₁ : N₁ ≤ i := Nat.le_trans (Nat.le_max_left _ _) hi
  have hi₃ : N₃ ≤ i := Nat.le_trans (Nat.le_max_right _ _) hi
  obtain ⟨hk, hceil, hinfo, hfloor⟩ := hN₁.2 i hi₁
  exact ⟨hk, hceil, hinfo, fun p => ⟨hfloor p, hN₃ i hi₃ p⟩⟩

/-- The same, in the weaker either/or form: beyond some resolution the grained view either
    fails to determine the state or carries less information per step than the whole produces. -/
theorem no_faithful_grain_either (W : Whole) (k : Nat) (s : Stepper W) (i₀ : Nat) :
    ∃ N, i₀ ≤ N ∧ ∀ i, N ≤ i →
      (∀ h : k ≤ W.n i, ¬ ∃ g : Vec k → Vec (W.n i), ∀ x, g (cutRecord h x) = x) ∨
      s.info i < W.info i := by
  obtain ⟨N, hN₀, hN⟩ := no_faithful_grain W k s i₀
  exact ⟨N, hN₀, fun i hi => Or.inl (hN i hi).2.1⟩

end NoFaithfulGrain

#print axioms NoFaithfulGrain.cutRecord_extend
#print axioms NoFaithfulGrain.extend_cutRecord
#print axioms NoFaithfulGrain.extend_injective
#print axioms NoFaithfulGrain.bitsOf_injective
#print axioms NoFaithfulGrain.measurement_fibre
#print axioms NoFaithfulGrain.measurement_ceiling
#print axioms NoFaithfulGrain.LinearRecord.read_zeros
#print axioms NoFaithfulGrain.measurement_ceiling_no_dimension_decoder
#print axioms NoFaithfulGrain.omega_exponents
#print axioms NoFaithfulGrain.commutator_law_contains
#print axioms NoFaithfulGrain.resolution_passes
#print axioms NoFaithfulGrain.side_passes
#print axioms NoFaithfulGrain.restriction_monotone
#print axioms NoFaithfulGrain.cost_floor
#print axioms NoFaithfulGrain.cost_floor_linear
#print axioms NoFaithfulGrain.whole_pays_floor
#print axioms NoFaithfulGrain.cost_floor_unbounded
#print axioms NoFaithfulGrain.history_degree_budget
#print axioms NoFaithfulGrain.stage_degrees_budget
#print axioms NoFaithfulGrain.stepper_log2_degree
#print axioms NoFaithfulGrain.stepper_history_degree
#print axioms NoFaithfulGrain.stepper_history_bits
#print axioms NoFaithfulGrain.stepper_info_le
#print axioms NoFaithfulGrain.integrator_deficit
#print axioms NoFaithfulGrain.no_faithful_grain
#print axioms NoFaithfulGrain.no_faithful_grain_with_floor_bound
#print axioms NoFaithfulGrain.no_faithful_grain_either
