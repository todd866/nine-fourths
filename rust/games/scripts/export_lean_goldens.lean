import Games.Core
import Games.Replicator
import Games.RockPaperScissors
import Unification.Engine.GameChoice

/-!
Separate golden-vector export script for `rust/games`.
Do NOT edit the specification modules in `lean/mathlib/`.

Run from `lean/mathlib`:
  `lake env lean ../../rust/games/scripts/export_lean_goldens.lean`

All rational bridge theorems and logarithm error bounds are proved without `sorry`,
linking the computable `ℚ` exports directly to the `ℝ`-valued definitions in
`Games.Core`, `Games.Replicator`, `Games.RockPaperScissors`, and
`Unification.Engine.GameChoice`.
-/

open Finset Games.Core Games.Replicator Games.RockPaperScissors
open Unification.Engine.GameChoice Unification.FeedbackBound Unification.Landauer
open scoped BigOperators

private def jArray (rows : List String) : String :=
  "[" ++ String.intercalate "," rows ++ "]"

private def jRowArray (rows : List String) : String :=
  "[\n" ++ String.intercalate ",\n" rows ++ "\n]"

private def jObj (fields : List (String × String)) : String :=
  "{" ++ String.intercalate "," (fields.map fun (k, v) => "\"" ++ k ++ "\":" ++ v) ++ "}"

private def jRat (q : ℚ) : String :=
  jObj [("num", toString q.num), ("den", toString q.den)]

private def jBool (b : Bool) : String :=
  if b then "true" else "false"

private def jStr (s : String) : String :=
  "\"" ++ s ++ "\""

private def jFinArray {n : ℕ} (f : Fin n → String) : String :=
  jArray ((List.finRange n).map f)

private def jMat {m n : ℕ} (M : Fin m → Fin n → ℚ) : String :=
  jFinArray fun i => jFinArray fun j => jRat (M i j)

/-! ### Section 1: `Games.Core` computable rational mirror and cast theorems -/

private def rowPayoffQ {m n : ℕ} (M : Fin m → Fin n → ℚ) (i : Fin m) (q : Fin n → ℚ) : ℚ :=
  ∑ j : Fin n, M i j * q j

private def colPayoffQ {m n : ℕ} (M : Fin m → Fin n → ℚ) (p : Fin m → ℚ) (j : Fin n) : ℚ :=
  ∑ i : Fin m, p i * M i j

private def bilinearPayoffQ {m n : ℕ} (M : Fin m → Fin n → ℚ) (p : Fin m → ℚ) (q : Fin n → ℚ) : ℚ :=
  ∑ i : Fin m, ∑ j : Fin n, p i * M i j * q j

private def toMixed {n : ℕ} (p : Fin n → ℚ) (hnn : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    MixedStrategy (Fin n) where
  prob i := (p i : ℝ)
  nonneg i := by exact_mod_cast hnn i
  sum_eq_one := by exact_mod_cast hsum

private theorem rowPayoffQ_cast {m n : ℕ} (M : Fin m → Fin n → ℚ) (i : Fin m)
    (q : Fin n → ℚ) (hqnn : ∀ j, 0 ≤ q j) (hqsum : ∑ j, q j = 1) :
    (rowPayoffQ M i q : ℝ) =
      rowPayoff (fun a b => (M a b : ℝ)) i (toMixed q hqnn hqsum) := by
  unfold rowPayoffQ rowPayoff toMixed
  push_cast
  rfl

private theorem colPayoffQ_cast {m n : ℕ} (M : Fin m → Fin n → ℚ)
    (p : Fin m → ℚ) (hpnn : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1) (j : Fin n) :
    (colPayoffQ M p j : ℝ) =
      colPayoff (fun a b => (M a b : ℝ)) (toMixed p hpnn hpsum) j := by
  unfold colPayoffQ colPayoff toMixed
  push_cast
  rfl

private theorem bilinearPayoffQ_cast {m n : ℕ} (M : Fin m → Fin n → ℚ)
    (p : Fin m → ℚ) (hpnn : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1)
    (q : Fin n → ℚ) (hqnn : ∀ j, 0 ≤ q j) (hqsum : ∑ j, q j = 1) :
    (bilinearPayoffQ M p q : ℝ) =
      bilinearPayoff (fun a b => (M a b : ℝ)) (toMixed p hpnn hpsum) (toMixed q hqnn hqsum) := by
  unfold bilinearPayoffQ bilinearPayoff toMixed
  push_cast
  rfl

private def isPureNashQ {m n : ℕ} (u1 u2 : Fin m → Fin n → ℚ) (i : Fin m) (j : Fin n) : Bool :=
  (List.finRange m).all (fun i' => decide (u1 i' j ≤ u1 i j)) &&
  (List.finRange n).all (fun j' => decide (u2 i j' ≤ u2 i j))

private def isRowBRQ {m n : ℕ} (u1 : Fin m → Fin n → ℚ) (p : Fin m → ℚ) (q : Fin n → ℚ) : Bool :=
  let v := bilinearPayoffQ u1 p q
  (List.finRange m).all fun i => decide (rowPayoffQ u1 i q ≤ v)

private def isColBRQ {m n : ℕ} (u2 : Fin m → Fin n → ℚ) (p : Fin m → ℚ) (q : Fin n → ℚ) : Bool :=
  let v := bilinearPayoffQ u2 p q
  (List.finRange n).all fun j => decide (colPayoffQ u2 p j ≤ v)

private def canonical2x2NashQ (u1 u2 : Fin 2 → Fin 2 → ℚ) :
    (Fin 2 → ℚ) × (Fin 2 → ℚ) × Bool :=
  if isPureNashQ u1 u2 0 0 then (![1, 0], ![1, 0], true)
  else if isPureNashQ u1 u2 0 1 then (![1, 0], ![0, 1], true)
  else if isPureNashQ u1 u2 1 0 then (![0, 1], ![1, 0], true)
  else if isPureNashQ u1 u2 1 1 then (![0, 1], ![0, 1], true)
  else
    let a0 := u1 0 0 - u1 1 0
    let a1 := u1 1 1 - u1 0 1
    let b0 := u2 0 0 - u2 0 1
    let b1 := u2 1 1 - u2 1 0
    let q0 := a1 / (a0 + a1)
    let p0 := b1 / (b0 + b1)
    (![p0, 1 - p0], ![q0, 1 - q0], false)

private def all2x2NashQ (u1 u2 : Fin 2 → Fin 2 → ℚ) :
    List ((Fin 2 → ℚ) × (Fin 2 → ℚ) × Bool) :=
  let pures : List ((Fin 2 → ℚ) × (Fin 2 → ℚ) × Bool) :=
    ([(0, 0), (0, 1), (1, 0), (1, 1)] : List (Fin 2 × Fin 2)).filterMap fun (i, j) =>
      if isPureNashQ u1 u2 i j then
        let p : Fin 2 → ℚ := if i = 0 then ![1, 0] else ![0, 1]
        let q : Fin 2 → ℚ := if j = 0 then ![1, 0] else ![0, 1]
        some (p, q, true)
      else none
  let a0 := u1 0 0 - u1 1 0
  let a1 := u1 1 1 - u1 0 1
  let b0 := u2 0 0 - u2 0 1
  let b1 := u2 1 1 - u2 1 0
  let da := a0 + a1
  let db := b0 + b1
  let mixed : List ((Fin 2 → ℚ) × (Fin 2 → ℚ) × Bool) :=
    if da ≠ 0 ∧ db ≠ 0 then
      let q0 := a1 / da
      let p0 := b1 / db
      if 0 < p0 ∧ p0 < 1 ∧ 0 < q0 ∧ q0 < 1 then
        let p := ![p0, 1 - p0]
        let q := ![q0, 1 - q0]
        if isRowBRQ u1 p q && isColBRQ u2 p q then [(p, q, false)] else []
      else []
    else []
  pures ++ mixed

private def nashEntryJson (u1 u2 : Fin 2 → Fin 2 → ℚ)
    (entry : (Fin 2 → ℚ) × (Fin 2 → ℚ) × Bool) : String :=
  let (p, q, isPure) := entry
  jObj [
    ("row", jFinArray fun i => jRat (p i)),
    ("col", jFinArray fun j => jRat (q j)),
    ("row_payoff", jRat (bilinearPayoffQ u1 p q)),
    ("col_payoff", jRat (bilinearPayoffQ u2 p q)),
    ("is_pure", jBool isPure)
  ]

private structure BimatrixCase where
  name : String
  u1 : Fin 2 → Fin 2 → ℚ
  u2 : Fin 2 → Fin 2 → ℚ

private def bimatrixCases : List BimatrixCase := [
  { name := "prisoners_dilemma"
    u1 := ![![3, 0], ![5, 1]]
    u2 := ![![3, 5], ![0, 1]] },
  { name := "matching_pennies"
    u1 := ![![1, -1], ![-1, 1]]
    u2 := ![![-1, 1], ![1, -1]] },
  { name := "asymmetric_cycle"
    u1 := ![![3, 0], ![1, 4]]
    u2 := ![![0, 2], ![3, 1]] },
  { name := "battle_of_sexes"
    u1 := ![![3, 0], ![0, 2]]
    u2 := ![![2, 0], ![0, 3]] },
  { name := "hawk_dove"
    u1 := ![![0, 4], ![1, 2]]
    u2 := ![![0, 1], ![4, 2]] },
  { name := "stag_hunt"
    u1 := ![![4, 0], ![3, 2]]
    u2 := ![![4, 3], ![0, 2]] }
]

private def bimatrixCaseJson (c : BimatrixCase) : String :=
  jObj [
    ("name", jStr c.name),
    ("u1", jMat c.u1),
    ("u2", jMat c.u2),
    ("canonical", nashEntryJson c.u1 c.u2 (canonical2x2NashQ c.u1 c.u2)),
    ("equilibria", jArray ((all2x2NashQ c.u1 c.u2).map (nashEntryJson c.u1 c.u2)))
  ]

/-- Bridge theorem certifying a rational zero-sum saddle point directly against `ZeroSumGame`. -/
private theorem zeroSum_saddle_certificate {m n : ℕ} (M : Fin m → Fin n → ℚ)
    (p : Fin m → ℚ) (hpnn : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1)
    (q : Fin n → ℚ) (hqnn : ∀ j, 0 ≤ q j) (hqsum : ∑ j, q j = 1)
    (v : ℚ)
    (hrow : ∀ i, rowPayoffQ M i q ≤ v)
    (hcol : ∀ j, v ≤ colPayoffQ M p j) :
    let G : ZeroSumGame (Fin m) (Fin n) := ⟨fun i j => (M i j : ℝ)⟩
    let pM := toMixed p hpnn hpsum
    let qM := toMixed q hqnn hqsum
    (∀ p' : MixedStrategy (Fin m), bilinearPayoff G.payoff p' qM ≤ (v : ℝ)) ∧
    (∀ q' : MixedStrategy (Fin n), (v : ℝ) ≤ bilinearPayoff G.payoff pM q') := by
  intro G pM qM
  constructor
  · intro p'
    rw [bilinearPayoff_eq_sum_rowPayoff]
    calc ∑ i : Fin m, p'.prob i * rowPayoff G.payoff i qM
        ≤ ∑ i : Fin m, p'.prob i * (v : ℝ) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (p'.nonneg i)
          rw [← rowPayoffQ_cast M i q hqnn hqsum]
          exact_mod_cast hrow i
      _ = (v : ℝ) := by rw [← Finset.sum_mul, p'.sum_eq_one, one_mul]
  · intro q'
    rw [bilinearPayoff_eq_sum_colPayoff]
    calc (v : ℝ) = ∑ j : Fin n, (v : ℝ) * q'.prob j := by
          rw [← Finset.mul_sum, q'.sum_eq_one, mul_one]
      _ ≤ ∑ j : Fin n, colPayoff G.payoff pM j * q'.prob j := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (q'.nonneg j)
          rw [← colPayoffQ_cast M p hpnn hpsum j]
          exact_mod_cast hcol j

private structure ZeroSumCase (m n : ℕ) where
  name : String
  M : Fin m → Fin n → ℚ
  p : Fin m → ℚ
  q : Fin n → ℚ
  v : ℚ
  hpnn : ∀ i, 0 ≤ p i
  hpsum : ∑ i, p i = 1
  hqnn : ∀ j, 0 ≤ q j
  hqsum : ∑ j, q j = 1
  hrow : ∀ i, rowPayoffQ M i q ≤ v
  hcol : ∀ j, v ≤ colPayoffQ M p j

private def zeroSumCaseJson {m n : ℕ} (c : ZeroSumCase m n) : String :=
  jObj [
    ("name", jStr c.name),
    ("matrix", jMat c.M),
    ("row", jFinArray fun i => jRat (c.p i)),
    ("col", jFinArray fun j => jRat (c.q j)),
    ("value", jRat c.v)
  ]

private def zsMatchingPennies : ZeroSumCase 2 2 where
  name := "matching_pennies"
  M := ![![1, -1], ![-1, 1]]
  p := ![1 / 2, 1 / 2]
  q := ![1 / 2, 1 / 2]
  v := 0
  hpnn i := by fin_cases i <;> norm_num
  hpsum := by rw [Fin.sum_univ_two]; norm_num
  hqnn j := by fin_cases j <;> norm_num
  hqsum := by rw [Fin.sum_univ_two]; norm_num
  hrow i := by fin_cases i <;> simp [rowPayoffQ, Fin.sum_univ_two]
  hcol j := by fin_cases j <;> simp [colPayoffQ, Fin.sum_univ_two]

private def zsAsymmetric2x2 : ZeroSumCase 2 2 where
  name := "asymmetric_2x2"
  M := ![![3, 0], ![1, 4]]
  p := ![1 / 2, 1 / 2]
  q := ![2 / 3, 1 / 3]
  v := 2
  hpnn i := by fin_cases i <;> norm_num
  hpsum := by rw [Fin.sum_univ_two]; norm_num
  hqnn j := by fin_cases j <;> norm_num
  hqsum := by rw [Fin.sum_univ_two]; norm_num
  hrow i := by fin_cases i <;> simp [rowPayoffQ, Fin.sum_univ_two] <;> norm_num
  hcol j := by fin_cases j <;> simp [colPayoffQ, Fin.sum_univ_two] <;> norm_num

private def zsPureSaddle : ZeroSumCase 2 2 where
  name := "pure_saddle"
  M := ![![4, 3], ![1, 2]]
  p := ![1, 0]
  q := ![0, 1]
  v := 3
  hpnn i := by fin_cases i <;> norm_num
  hpsum := by rw [Fin.sum_univ_two]; norm_num
  hqnn j := by fin_cases j <;> norm_num
  hqsum := by rw [Fin.sum_univ_two]; norm_num
  hrow i := by fin_cases i <;> norm_num [rowPayoffQ, Fin.sum_univ_two]
  hcol j := by fin_cases j <;> norm_num [colPayoffQ, Fin.sum_univ_two]

private def zsRps3x3 : ZeroSumCase 3 3 where
  name := "zero_sum_rps"
  M := ![![0, -1, 1], ![1, 0, -1], ![-1, 1, 0]]
  p := ![1 / 3, 1 / 3, 1 / 3]
  q := ![1 / 3, 1 / 3, 1 / 3]
  v := 0
  hpnn i := by fin_cases i <;> norm_num
  hpsum := by rw [Fin.sum_univ_three]; norm_num
  hqnn j := by fin_cases j <;> norm_num
  hqsum := by rw [Fin.sum_univ_three]; norm_num
  hrow i := by fin_cases i <;> simp [rowPayoffQ, Fin.sum_univ_three]
  hcol j := by fin_cases j <;> simp [colPayoffQ, Fin.sum_univ_three]

private def zsRect2x3 : ZeroSumCase 2 3 where
  name := "rect_2x3_dominated_col"
  M := ![![4, 0, 3], ![1, 5, 3]]
  p := ![1 / 2, 1 / 2]
  q := ![5 / 8, 3 / 8, 0]
  v := 5 / 2
  hpnn i := by fin_cases i <;> norm_num
  hpsum := by rw [Fin.sum_univ_two]; norm_num
  hqnn j := by fin_cases j <;> norm_num
  hqsum := by rw [Fin.sum_univ_three]; norm_num
  hrow i := by fin_cases i <;> simp [rowPayoffQ, Fin.sum_univ_three] <;> norm_num
  hcol j := by fin_cases j <;> simp [colPayoffQ, Fin.sum_univ_two] <;> norm_num

private def zsWeighted3x3 : ZeroSumCase 3 3 where
  name := "weighted_cyclic_3x3"
  M := ![![0, -2, 1], ![2, 0, -1], ![-1, 1, 0]]
  p := ![1 / 4, 1 / 4, 1 / 2]
  q := ![1 / 4, 1 / 4, 1 / 2]
  v := 0
  hpnn i := by fin_cases i <;> norm_num
  hpsum := by rw [Fin.sum_univ_three]; norm_num
  hqnn j := by fin_cases j <;> norm_num
  hqsum := by rw [Fin.sum_univ_three]; norm_num
  hrow i := by fin_cases i <;> norm_num [rowPayoffQ, Fin.sum_univ_three]
  hcol j := by fin_cases j <;> norm_num [colPayoffQ, Fin.sum_univ_three]

-- Instantiate zeroSum_saddle_certificate on every zero-sum case so Lean checks them all.
private theorem zs_all_certified :
    (∀ p', bilinearPayoff (fun i j => (zsMatchingPennies.M i j : ℝ)) p'
      (toMixed zsMatchingPennies.q zsMatchingPennies.hqnn zsMatchingPennies.hqsum) ≤ 0) ∧
    (∀ q', (5 / 2 : ℝ) ≤ bilinearPayoff (fun i j => (zsRect2x3.M i j : ℝ))
      (toMixed zsRect2x3.p zsRect2x3.hpnn zsRect2x3.hpsum) q') := by
  refine ⟨?_, ?_⟩
  · simpa [zsMatchingPennies] using
      (zeroSum_saddle_certificate zsMatchingPennies.M zsMatchingPennies.p
        zsMatchingPennies.hpnn zsMatchingPennies.hpsum zsMatchingPennies.q
        zsMatchingPennies.hqnn zsMatchingPennies.hqsum zsMatchingPennies.v
        zsMatchingPennies.hrow zsMatchingPennies.hcol).1
  · simpa [zsRect2x3] using
      (zeroSum_saddle_certificate zsRect2x3.M zsRect2x3.p
        zsRect2x3.hpnn zsRect2x3.hpsum zsRect2x3.q
        zsRect2x3.hqnn zsRect2x3.hqsum zsRect2x3.v
        zsRect2x3.hrow zsRect2x3.hcol).2

private def evalCasesJson : String :=
  let u1 : Fin 2 → Fin 2 → ℚ := ![![3, 1], ![2, 5]]
  let u2 : Fin 2 → Fin 2 → ℚ := ![![2, 4], ![3, 1]]
  let p : Fin 2 → ℚ := ![1 / 3, 2 / 3]
  let q : Fin 2 → ℚ := ![3 / 4, 1 / 4]
  jArray [
    jObj [
      ("u1", jMat u1),
      ("u2", jMat u2),
      ("p", jFinArray fun i => jRat (p i)),
      ("q", jFinArray fun j => jRat (q j)),
      ("row_expected_payoff", jRat (bilinearPayoffQ u1 p q)),
      ("col_expected_payoff", jRat (bilinearPayoffQ u2 p q)),
      ("row_pure_payoffs", jFinArray fun i => jRat (rowPayoffQ u1 i q)),
      ("col_pure_payoffs", jFinArray fun j => jRat (colPayoffQ u2 p j)),
      ("is_row_best_response", jBool (isRowBRQ u1 p q)),
      ("is_col_best_response", jBool (isColBRQ u2 p q)),
      ("is_nash", jBool (isRowBRQ u1 p q && isColBRQ u2 p q))
    ]
  ]

/-! ### Section 2: `Games.Replicator` discrete step, Lean-proved KL bounds, and potential games -/

private def discreteStepQ {n : ℕ} (M : Fin n → Fin n → ℚ) (x : Fin n → ℚ) (i : Fin n) : ℚ :=
  x i * rowPayoffQ M i x / bilinearPayoffQ M x x

private theorem discreteStepQ_cast {n : ℕ} (M : Fin n → Fin n → ℚ)
    (hpos : ∀ i j, 0 < M i j) (x : Fin n → ℚ) (hxnn : ∀ i, 0 ≤ x i) (hxsum : ∑ i, x i = 1)
    (i : Fin n) :
    (discreteStepQ M x i : ℝ) =
      (discreteReplicatorStep ⟨fun a b => (M a b : ℝ)⟩
        (fun a b => by change (0 : ℝ) < (M a b : ℝ); exact_mod_cast hpos a b)
        (toMixed x hxnn hxsum)).prob i := by
  unfold discreteStepQ discreteReplicatorStep SymmetricGame.expectedPayoff
  push_cast
  rw [rowPayoffQ_cast M i x hxnn hxsum, bilinearPayoffQ_cast M x hxnn hxsum x hxnn hxsum]
  rfl

private def replicatorRHSQ {n : ℕ} (M : Fin n → Fin n → ℚ) (x : Fin n → ℚ) (i : Fin n) : ℚ :=
  x i * (rowPayoffQ M i x - bilinearPayoffQ M x x)

private theorem replicatorRHSQ_cast {n : ℕ} (M : Fin n → Fin n → ℚ)
    (x : Fin n → ℚ) (hxnn : ∀ i, 0 ≤ x i) (hxsum : ∑ i, x i = 1) (i : Fin n) :
    (replicatorRHSQ M x i : ℝ) =
      replicatorRHS ⟨fun a b => (M a b : ℝ)⟩ (toMixed x hxnn hxsum) i := by
  unfold replicatorRHSQ replicatorRHS SymmetricGame.expectedPayoff
  push_cast
  rw [rowPayoffQ_cast M i x hxnn hxsum, bilinearPayoffQ_cast M x hxnn hxsum x hxnn hxsum]
  rfl

private def discreteOrbitQ {n : ℕ} (M : Fin n → Fin n → ℚ) (x0 : Fin n → ℚ) :
    ℕ → List (Fin n → ℚ)
  | 0 => [x0]
  | k + 1 =>
    let rest := discreteOrbitQ M x0 k
    match rest.getLast? with
    | some last => rest ++ [discreteStepQ M last]
    | none => [x0]

private def discreteCaseJson {n : ℕ} (name : String) (M : Fin n → Fin n → ℚ)
    (x0 : Fin n → ℚ) (steps : ℕ) : String :=
  let orb := discreteOrbitQ M x0 steps
  jObj [
    ("name", jStr name),
    ("matrix", jMat M),
    ("x0", jFinArray fun i => jRat (x0 i)),
    ("steps", toString steps),
    ("orbit", jArray (orb.map fun x =>
      jObj [
        ("state", jFinArray fun i => jRat (x i)),
        ("mean_payoff", jRat (bilinearPayoffQ M x x)),
        ("rhs", jFinArray fun i => jRat (replicatorRHSQ M x i))
      ]))
  ]

-- Lean-proved rational approximations to `Real.log` for exact KL golden vectors (error ≤ 1e-15).
private def logFourThirdsQ : ℚ := 2876820724517809 / 10^16
private def logNineEighthsQ : ℚ := 1177830356563835 / 10^16
private def logSixteenFifteenthsQ : ℚ := 6453852113757117 / 10^17

private theorem logFourThirds_error :
    |(logFourThirdsQ : ℝ) - Real.log (4 / 3)| ≤ 1 / 10^15 := by
  have hlo := Real.sum_range_le_log_div (x := 1 / 7) (by norm_num) (by norm_num) 10
  have hhi := Real.log_div_le_sum_range_add (x := 1 / 7) (by norm_num) (by norm_num) 10
  norm_num [Finset.sum_range_succ] at hlo hhi
  rw [abs_le]
  norm_num [logFourThirdsQ]
  constructor <;> linarith

private theorem logNineEighths_error :
    |(logNineEighthsQ : ℝ) - Real.log (9 / 8)| ≤ 1 / 10^15 := by
  have hlo := Real.sum_range_le_log_div (x := 1 / 17) (by norm_num) (by norm_num) 7
  have hhi := Real.log_div_le_sum_range_add (x := 1 / 17) (by norm_num) (by norm_num) 7
  norm_num [Finset.sum_range_succ] at hlo hhi
  rw [abs_le]
  norm_num [logNineEighthsQ]
  constructor <;> linarith

private theorem logSixteenFifteenths_error :
    |(logSixteenFifteenthsQ : ℝ) - Real.log (16 / 15)| ≤ 1 / 10^15 := by
  have hlo := Real.sum_range_le_log_div (x := 1 / 31) (by norm_num) (by norm_num) 6
  have hhi := Real.log_div_le_sum_range_add (x := 1 / 31) (by norm_num) (by norm_num) 6
  norm_num [Finset.sum_range_succ] at hlo hhi
  rw [abs_le]
  norm_num [logSixteenFifteenthsQ]
  constructor <;> linarith

-- Exact KL identities tied directly to `Unification.FeedbackBound.klDiv`.
private theorem kl_rps_half_third_sixth_error :
    let x : MixedStrategy (Fin 3) :=
      toMixed ![1 / 2, 1 / 3, 1 / 6]
        (fun i => by fin_cases i <;> norm_num) (by rw [Fin.sum_univ_three]; norm_num)
    |(↑(logFourThirdsQ / 3 : ℚ) : ℝ) - klDiv rpsCenter x| ≤ 1 / 10^15 := by
  intro x
  have hkl : klDiv rpsCenter x = Real.log (4 / 3) / 3 := by
    unfold klDiv rpsCenter x toMixed
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have h1 : ((1 : ℝ) / 3) / (1 / 2) = 2 / 3 := by norm_num
    have h2 : ((1 : ℝ) / 3) / (1 / 3) = 1 := by norm_num
    have h3 : ((1 : ℝ) / 3) / (1 / 6) = 2 := by norm_num
    have h4 : (2 / 3 : ℝ) * 2 = 4 / 3 := by norm_num
    push_cast
    rw [h1, h2, h3, Real.log_one, mul_zero, add_zero, ← mul_add,
      ← Real.log_mul (by norm_num) (by norm_num), h4]
    ring
  rw [hkl, Rat.cast_div, Rat.cast_ofNat, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have h := logFourThirds_error
  linarith

private theorem kl_rps_four_ninths_error :
    let x : MixedStrategy (Fin 3) :=
      toMixed ![4 / 9, 1 / 3, 2 / 9]
        (fun i => by fin_cases i <;> norm_num) (by rw [Fin.sum_univ_three]; norm_num)
    |(↑(logNineEighthsQ / 3 : ℚ) : ℝ) - klDiv rpsCenter x| ≤ 1 / 10^15 := by
  intro x
  have hkl : klDiv rpsCenter x = Real.log (9 / 8) / 3 := by
    unfold klDiv rpsCenter x toMixed
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have h1 : ((1 : ℝ) / 3) / (4 / 9) = 3 / 4 := by norm_num
    have h2 : ((1 : ℝ) / 3) / (1 / 3) = 1 := by norm_num
    have h3 : ((1 : ℝ) / 3) / (2 / 9) = 3 / 2 := by norm_num
    have h4 : (3 / 4 : ℝ) * (3 / 2) = 9 / 8 := by norm_num
    push_cast
    rw [h1, h2, h3, Real.log_one, mul_zero, add_zero, ← mul_add,
      ← Real.log_mul (by norm_num) (by norm_num), h4]
    ring
  rw [hkl, Rat.cast_div, Rat.cast_ofNat, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have h := logNineEighths_error
  linarith

private theorem kl_rps_five_twelfths_error :
    let x : MixedStrategy (Fin 3) :=
      toMixed ![5 / 12, 1 / 3, 1 / 4]
        (fun i => by fin_cases i <;> norm_num) (by rw [Fin.sum_univ_three]; norm_num)
    |(↑(logSixteenFifteenthsQ / 3 : ℚ) : ℝ) - klDiv rpsCenter x| ≤ 1 / 10^15 := by
  intro x
  have hkl : klDiv rpsCenter x = Real.log (16 / 15) / 3 := by
    unfold klDiv rpsCenter x toMixed
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have h1 : ((1 : ℝ) / 3) / (5 / 12) = 4 / 5 := by norm_num
    have h2 : ((1 : ℝ) / 3) / (1 / 3) = 1 := by norm_num
    have h3 : ((1 : ℝ) / 3) / (1 / 4) = 4 / 3 := by norm_num
    have h4 : (4 / 5 : ℝ) * (4 / 3) = 16 / 15 := by norm_num
    push_cast
    rw [h1, h2, h3, Real.log_one, mul_zero, add_zero, ← mul_add,
      ← Real.log_mul (by norm_num) (by norm_num), h4]
    ring
  rw [hkl, Rat.cast_div, Rat.cast_ofNat, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have h := logSixteenFifteenths_error
  linarith

private theorem kl_half_vs_third_error :
    let p : MixedStrategy (Fin 2) :=
      toMixed ![1 / 2, 1 / 2]
        (fun i => by fin_cases i <;> norm_num) (by rw [Fin.sum_univ_two]; norm_num)
    let q : MixedStrategy (Fin 2) :=
      toMixed ![1 / 3, 2 / 3]
        (fun i => by fin_cases i <;> norm_num) (by rw [Fin.sum_univ_two]; norm_num)
    |(↑(logNineEighthsQ / 2 : ℚ) : ℝ) - klDiv p q| ≤ 1 / 10^15 := by
  intro p q
  have hkl : klDiv p q = Real.log (9 / 8) / 2 := by
    unfold klDiv p q toMixed
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : ((1 : ℝ) / 2) / (1 / 3) = 3 / 2 := by norm_num
    have h2 : ((1 : ℝ) / 2) / (2 / 3) = 3 / 4 := by norm_num
    have h3 : (3 / 2 : ℝ) * (3 / 4) = 9 / 8 := by norm_num
    push_cast
    rw [h1, h2, ← mul_add, ← Real.log_mul (by norm_num) (by norm_num), h3]
    ring
  rw [hkl, Rat.cast_div, Rat.cast_ofNat, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h := logNineEighths_error
  linarith

private def klGoldenJson : String :=
  jRowArray [
    jObj [
      ("name", jStr "rps_center_to_half_third_sixth"),
      ("p", jFinArray (n := 3) fun _ => jRat (1 / 3)),
      ("q", jFinArray (n := 3) fun i => jRat ((![1 / 2, 1 / 3, 1 / 6] : Fin 3 → ℚ) i)),
      ("kl_div", jRat (logFourThirdsQ / 3))
    ],
    jObj [
      ("name", jStr "rps_center_to_four_ninths"),
      ("p", jFinArray (n := 3) fun _ => jRat (1 / 3)),
      ("q", jFinArray (n := 3) fun i => jRat ((![4 / 9, 1 / 3, 2 / 9] : Fin 3 → ℚ) i)),
      ("kl_div", jRat (logNineEighthsQ / 3))
    ],
    jObj [
      ("name", jStr "rps_center_to_five_twelfths"),
      ("p", jFinArray (n := 3) fun _ => jRat (1 / 3)),
      ("q", jFinArray (n := 3) fun i => jRat ((![5 / 12, 1 / 3, 1 / 4] : Fin 3 → ℚ) i)),
      ("kl_div", jRat (logSixteenFifteenthsQ / 3))
    ],
    jObj [
      ("name", jStr "uniform2_to_third_two_thirds"),
      ("p", jFinArray (n := 2) fun _ => jRat (1 / 2)),
      ("q", jFinArray (n := 2) fun i => jRat ((![1 / 3, 2 / 3] : Fin 2 → ℚ) i)),
      ("kl_div", jRat (logNineEighthsQ / 2))
    ]
  ]

-- Exact potential games with deterministic improving-step orbits and Lean-checked potential identity.
private def bestRowDev {m n : ℕ} (u1 : Fin m → Fin n → ℚ) (i : Fin m) (j : Fin n) : Option (Fin m) :=
  let cur := u1 i j
  (List.finRange m).foldl (fun acc alt =>
    let v := u1 alt j
    if v > cur then
      match acc with
      | none => some (alt, v)
      | some (_, bestV) => if v > bestV then some (alt, v) else acc
    else acc) none |>.map Prod.fst

private def bestColDev {m n : ℕ} (u2 : Fin m → Fin n → ℚ) (i : Fin m) (j : Fin n) : Option (Fin n) :=
  let cur := u2 i j
  (List.finRange n).foldl (fun acc alt =>
    let v := u2 i alt
    if v > cur then
      match acc with
      | none => some (alt, v)
      | some (_, bestV) => if v > bestV then some (alt, v) else acc
    else acc) none |>.map Prod.fst

private def potentialStepQ {m n : ℕ} (u1 u2 : Fin m → Fin n → ℚ) (s : Fin m × Fin n) :
    Fin m × Fin n :=
  match bestRowDev u1 s.1 s.2 with
  | some i' => (i', s.2)
  | none =>
    match bestColDev u2 s.1 s.2 with
    | some j' => (s.1, j')
    | none => s

private def potentialBoundQ {m n : ℕ} (phi : Fin m → Fin n → ℚ) : ℕ :=
  let vals := (List.finRange m).flatMap fun i => (List.finRange n).map fun j => phi i j
  vals.eraseDups.length - 1

private def potentialOrbitQ {m n : ℕ} (u1 u2 : Fin m → Fin n → ℚ) (start : Fin m × Fin n) :
    ℕ → List (Fin m × Fin n)
  | 0 => [start]
  | k + 1 =>
    if isPureNashQ u1 u2 start.1 start.2 then [start]
    else start :: potentialOrbitQ u1 u2 (potentialStepQ u1 u2 start) k

private def potentialCaseJson {m n : ℕ} (name : String)
    (u1 u2 phi : Fin m → Fin n → ℚ) (starts : List (Fin m × Fin n)) : String :=
  let bnd := potentialBoundQ phi
  jObj [
    ("name", jStr name),
    ("u1", jMat u1),
    ("u2", jMat u2),
    ("phi", jMat phi),
    ("step_bound", toString bnd),
    ("orbits", jArray (starts.map fun st =>
      let orb := potentialOrbitQ u1 u2 st bnd
      jObj [
        ("start", jArray [toString st.1.val, toString st.2.val]),
        ("steps", jArray (orb.map fun (i, j) =>
          jObj [
            ("profile", jArray [toString i.val, toString j.val]),
            ("potential", jRat (phi i j)),
            ("is_pure_nash", jBool (isPureNashQ u1 u2 i j))
          ]))
      ]))
  ]

-- Verify Stag Hunt exact potential identity directly in Lean.
private def stagU1 : Fin 2 → Fin 2 → ℚ := ![![4, 0], ![3, 2]]
private def stagU2 : Fin 2 → Fin 2 → ℚ := ![![4, 3], ![0, 2]]
private def stagPhi : Fin 2 → Fin 2 → ℚ := ![![4, 3], ![3, 5]]

private theorem stag_is_exact_potential :
    (∀ i i' j, stagU1 i' j - stagU1 i j = stagPhi i' j - stagPhi i j) ∧
    (∀ i j j', stagU2 i j' - stagU2 i j = stagPhi i j' - stagPhi i j) := by
  constructor
  · intro i i' j; fin_cases i <;> fin_cases i' <;> fin_cases j <;> norm_num [stagU1, stagPhi]
  · intro i j j'; fin_cases i <;> fin_cases j <;> fin_cases j' <;> norm_num [stagU2, stagPhi]

-- Verify 3x3 asymmetric exact potential game (`u1 = phi + colShift`, `u2 = phi + rowShift`).
private def gridPhi : Fin 3 → Fin 3 → ℚ := ![![1, 2, 0], ![3, 4, 5], ![2, 6, 3]]
private def gridU1 : Fin 3 → Fin 3 → ℚ := fun i j => gridPhi i j + (![0, 1, -1] : Fin 3 → ℚ) j
private def gridU2 : Fin 3 → Fin 3 → ℚ := fun i j => gridPhi i j + (![2, 0, 1] : Fin 3 → ℚ) i

private theorem grid_is_exact_potential :
    (∀ i i' j, gridU1 i' j - gridU1 i j = gridPhi i' j - gridPhi i j) ∧
    (∀ i j j', gridU2 i j' - gridU2 i j = gridPhi i j' - gridPhi i j) := by
  constructor
  · intro i i' j; simp [gridU1]
  · intro i j j'; simp [gridU2]

/-! ### Section 3: `Games.RockPaperScissors` regime and exact KL-derivative identities -/

private def rpsDistSqQ (x : Fin 3 → ℚ) : ℚ :=
  ∑ i : Fin 3, (x i - 1 / 3) ^ 2

private theorem rpsDistSqQ_cast (x : Fin 3 → ℚ) (hxnn : ∀ i, 0 ≤ x i) (hxsum : ∑ i, x i = 1) :
    (rpsDistSqQ x : ℝ) = rpsDistSq (toMixed x hxnn hxsum) := by
  unfold rpsDistSqQ rpsDistSq toMixed
  push_cast
  rfl

private def rpsCenterPayoffQ (t a b : ℚ) : ℚ := (t + a - b) / 3
private def rpsKlDerivCoeffQ (t a b : ℚ) : ℚ := t - (a - b) / 2

private def rpsRegimeStr (t a b : ℚ) : String :=
  if 2 * t < a - b then "convergent_ess"
  else if 2 * t = a - b then "zero_sum_conserved"
  else "divergent_boundary"

private theorem rpsPayoffGapQ_cast (t a b : ℚ) (x : Fin 3 → ℚ)
    (hxnn : ∀ i, 0 ≤ x i) (hxsum : ∑ i, x i = 1) :
    (↑(-(rpsKlDerivCoeffQ t a b) * rpsDistSqQ x : ℚ) : ℝ) =
      (cyclicRPS t a b).expectedPayoff rpsCenter (toMixed x hxnn hxsum) -
        (cyclicRPS t a b).expectedPayoff (toMixed x hxnn hxsum) (toMixed x hxnn hxsum) := by
  rw [cyclicRPS_payoff_gap, ← rpsDistSqQ_cast x hxnn hxsum]
  unfold rpsKlDerivCoeffQ
  push_cast
  ring

private def rpsStates : List (Fin 3 → ℚ) := [
  ![1 / 3, 1 / 3, 1 / 3],
  ![1 / 2, 1 / 3, 1 / 6],
  ![4 / 9, 1 / 3, 2 / 9],
  ![5 / 12, 1 / 3, 1 / 4],
  ![1, 0, 0]
]

private def rpsParams : List (ℚ × ℚ × ℚ) := [
  (-1 / 2, 1, 1),
  (-1 / 5, 1, 1),
  (0, 3, 1),
  (1 / 4, 2, 1),
  (0, 1, 1),
  (1 / 2, 2, 1),
  (-1 / 2, 1, 2),
  (1 / 5, 1, 1),
  (1 / 2, 1, 1),
  (1, 2, 1),
  (0, 1, 3)
]

private def rpsCaseJson (param : ℚ × ℚ × ℚ) : String :=
  let (t, a, b) := param
  let coeff := rpsKlDerivCoeffQ t a b
  jObj [
    ("t", jRat t),
    ("a", jRat a),
    ("b", jRat b),
    ("regime", jStr (rpsRegimeStr t a b)),
    ("center_is_ess", jBool (decide (2 * t < a - b))),
    ("center_payoff", jRat (rpsCenterPayoffQ t a b)),
    ("kl_deriv_coeff", jRat coeff),
    ("evaluations", jArray (rpsStates.map fun x =>
      let dsq := rpsDistSqQ x
      jObj [
        ("state", jFinArray fun i => jRat (x i)),
        ("dist_sq", jRat dsq),
        ("payoff_gap", jRat (-coeff * dsq)),
        ("kl_deriv", jRat (coeff * dsq))
      ]))
  ]

/-! ### Section 4: `Unification.Engine.GameChoice` exit cap, enclosure, and seasonal switching -/

private def attainableExtractionQ {n : ℕ} (leader : Fin n) (S : ℚ) (outside : Fin n → ℚ) : ℚ :=
  S - ∑ i ∈ Finset.univ.erase leader, outside i

private theorem attainableExtractionQ_cast {n : ℕ} (leader : Fin n) (S : ℚ) (outside : Fin n → ℚ) :
    (attainableExtractionQ leader S outside : ℝ) =
      attainableExtraction leader (S : ℝ) (fun i => (outside i : ℝ)) := by
  unfold attainableExtractionQ attainableExtraction
  push_cast
  rfl

private def maxTakeAllocQ {n : ℕ} (leader : Fin n) (S : ℚ) (outside : Fin n → ℚ) (i : Fin n) : ℚ :=
  if i = leader then attainableExtractionQ leader S outside else outside i

private theorem maxTakeAllocQ_cast {n : ℕ} (leader : Fin n) (S : ℚ) (outside : Fin n → ℚ)
    (i : Fin n) :
    (maxTakeAllocQ leader S outside i : ℝ) =
      maxTakeAllocation leader (S : ℝ) (fun j => (outside j : ℝ)) i := by
  unfold maxTakeAllocQ maxTakeAllocation
  split_ifs
  · exact attainableExtractionQ_cast leader S outside
  · rfl

private def lostOutsideQ {n : ℕ} (leader : Fin n) (outside outside' : Fin n → ℚ) : ℚ :=
  ∑ i ∈ Finset.univ.erase leader, (outside i - outside' i)

private theorem lostOutsideQ_cast {n : ℕ} (leader : Fin n) (outside outside' : Fin n → ℚ) :
    (lostOutsideQ leader outside outside' : ℝ) =
      lostOutsideValue leader (fun i => (outside i : ℝ)) (fun i => (outside' i : ℝ)) := by
  unfold lostOutsideQ lostOutsideValue
  push_cast
  rfl

private def exitCapCaseJson {n : ℕ} (name : String) (leader : Fin n) (S : ℚ)
    (outside payoffs : Fin n → ℚ) : String :=
  let cap := attainableExtractionQ leader S outside
  let ir := (List.finRange n).all fun i => if i = leader then true else decide (outside i ≤ payoffs i)
  let total := ∑ i : Fin n, payoffs i
  jObj [
    ("name", jStr name),
    ("leader", toString leader.val),
    ("surplus", jRat S),
    ("outside", jFinArray fun i => jRat (outside i)),
    ("payoffs", jFinArray fun i => jRat (payoffs i)),
    ("attainable_extraction", jRat cap),
    ("max_take_allocation", jFinArray fun i => jRat (maxTakeAllocQ leader S outside i)),
    ("is_stay_equilibrium", jBool ir),
    ("within_budget", jBool (decide (total ≤ S))),
    ("leader_within_cap", jBool (decide (payoffs leader ≤ cap)))
  ]

private def enclosureCaseJson {n : ℕ} (name : String) (leader : Fin n) (S : ℚ)
    (before after : Fin n → ℚ) : String :=
  let extBefore := attainableExtractionQ leader S before
  let extAfter := attainableExtractionQ leader S after
  let gain := lostOutsideQ leader before after
  let allLe := (List.finRange n).all fun i => if i = leader then true else decide (after i ≤ before i)
  let anyLt := (List.finRange n).any fun i => if i = leader then false else decide (after i < before i)
  let fullGain := ∑ i ∈ Finset.univ.erase leader, before i
  jObj [
    ("name", jStr name),
    ("leader", toString leader.val),
    ("surplus", jRat S),
    ("outside_before", jFinArray fun i => jRat (before i)),
    ("outside_after", jFinArray fun i => jRat (after i)),
    ("extraction_before", jRat extBefore),
    ("extraction_after", jRat extAfter),
    ("enclosure_gain", jRat gain),
    ("strictly_raised_by_weakening", jBool (allLe && anyLt)),
    ("complete_enclosure_extraction", jRat S),
    ("complete_enclosure_gain", jRat fullGain)
  ]

private def seasonalCaseJson (name : String) (de dh ae ah cost : ℚ) : String :=
  let alwaysEgal := de + ae
  let alwaysHier := dh + ah
  let switchVal := de + ah - cost
  let aggGain := ah - ae
  let dispGain := de - dh
  jObj [
    ("name", jStr name),
    ("disp_egal", jRat de),
    ("disp_hier", jRat dh),
    ("agg_egal", jRat ae),
    ("agg_hier", jRat ah),
    ("switch_cost", jRat cost),
    ("always_egalitarian", jRat alwaysEgal),
    ("always_hierarchical", jRat alwaysHier),
    ("seasonal_switch", jRat switchVal),
    ("agg_hierarchy_gain", jRat aggGain),
    ("disp_egalitarian_gain", jRat dispGain),
    ("switch_beats_egalitarian", jBool (decide (cost < aggGain))),
    ("switch_beats_hierarchical", jBool (decide (cost < dispGain))),
    ("switch_dominates_both", jBool (decide (cost < aggGain) && decide (cost < dispGain)))
  ]

private theorem seasonalHunt_annualPayoff_cast (cost : ℚ) :
    (↑(4 + 5 - cost : ℚ) : ℝ) =
      (seasonalHuntFamily 1).annualPayoff (cost : ℝ) 0 SeasonalGameFamily.seasonalSwitch := by
  have hne : RuleSet.egalitarian ≠ RuleSet.hierarchical := by decide
  simp [SeasonalGameFamily.annualPayoff, SeasonalGameFamily.seasonalSwitch,
    seasonalHuntFamily, hne]

private def gameChoiceJson : String :=
  jObj [
    ("exit_caps", jRowArray [
      exitCapCaseJson "uniform_4_feasible" (0 : Fin 4) 20 ![3, 3, 3, 3] ![11, 3, 3, 3],
      exitCapCaseJson "heterogeneous_4_slack" (1 : Fin 4) (35 / 2)
        ![2, 5 / 2, 7 / 2, 4] ![5 / 2, 15 / 2, 7 / 2, 4],
      exitCapCaseJson "ir_violated" (0 : Fin 3) 10 ![2, 4, 3] ![5, 3, 2]
    ]),
    ("enclosures", jRowArray [
      enclosureCaseJson "partial_enclosure" (0 : Fin 4) 20
        ![3, 3, 4, 2] ![3, 2, 5 / 2, 2],
      enclosureCaseJson "mixed_shift_not_monotone" (1 : Fin 4) 18
        ![4, 1, 3, 2] ![5, 1, 1, 2],
      enclosureCaseJson "complete_enclosure" (2 : Fin 3) (25 / 2)
        ![3 / 2, 7 / 2, 5] ![0, 0, 0]
    ]),
    ("seasonal", jRowArray [
      seasonalCaseJson "hunt_cost_0" 4 2 2 5 0,
      seasonalCaseJson "hunt_cost_3_halves" 4 2 2 5 (3 / 2),
      seasonalCaseJson "hunt_cost_2_boundary" 4 2 2 5 2,
      seasonalCaseJson "hunt_cost_5_halves" 4 2 2 5 (5 / 2),
      seasonalCaseJson "hunt_cost_3_boundary" 4 2 2 5 3,
      seasonalCaseJson "hunt_cost_4_counterexample" 4 2 2 5 4,
      seasonalCaseJson "asymmetric_rational" (11 / 2) (3 / 2) (5 / 4) (19 / 4) (7 / 4)
    ])
  ]

#eval IO.println (jObj [
  ("schema", jStr "games_lean_golden_v1"),
  ("core", jObj [
    ("bimatrix_2x2", jRowArray (bimatrixCases.map bimatrixCaseJson)),
    ("zero_sum", jRowArray [
      zeroSumCaseJson zsMatchingPennies,
      zeroSumCaseJson zsAsymmetric2x2,
      zeroSumCaseJson zsPureSaddle,
      zeroSumCaseJson zsRps3x3,
      zeroSumCaseJson zsRect2x3,
      zeroSumCaseJson zsWeighted3x3
    ]),
    ("evaluations", evalCasesJson)
  ]),
  ("replicator", jObj [
    ("discrete", jRowArray [
      discreteCaseJson "partnership_2x2"
        (![![3, 1], ![1, 2]] : Fin 2 → Fin 2 → ℚ) (![1 / 4, 3 / 4] : Fin 2 → ℚ) 3,
      discreteCaseJson "shifted_rps_3x3"
        (![![1, 1, 3], ![3, 1, 1], ![1, 3, 1]] : Fin 3 → Fin 3 → ℚ)
        (![1 / 2, 1 / 3, 1 / 6] : Fin 3 → ℚ) 2
    ]),
    ("kl_exact", klGoldenJson),
    ("potential", jRowArray [
      potentialCaseJson "stag_hunt_2x2" stagU1 stagU2 stagPhi
        [(0, 0), (0, 1), (1, 0), (1, 1)],
      potentialCaseJson "asymmetric_grid_3x3" gridU1 gridU2 gridPhi
        [(0, 0), (0, 2), (2, 0), (2, 1)]
    ])
  ]),
  ("rps", jRowArray (rpsParams.map rpsCaseJson)),
  ("game_choice", gameChoiceJson)
])
