import Unification.ZetaHorizon.Certificate
import Mathlib.Tactic

/-!
# Certified exact finite-record horizons `H(2) = 20`, `H(3) = 28`, `H(5) = 56`

Certifies the Mobius table on `1..56` via the divisor-sum identity
`∑_{d ∣ n} μ(d) = 0` (`n ≥ 2`), verifies checked power-sum certificates for the
extremal off-circle witnesses:
- `(-3, 4, -5)` at `q = 2` (passing through `j = 19`),
- `(0, -1, 7)` and `(0, -1, -7)` at `q = 3` (passing through `j = 27`), and
- `(8, 31, 81)` at `q = 5` (passing through `j = 55`, with `S_56 = 223664444951526911598`),
and combines them with the finite-box upper bounds from `Certificate.lean` to prove
`IsExactHorizon 2 20`, `IsExactHorizon 3 28`, and `IsExactHorizon 5 56`.
-/

namespace Unification.ZetaHorizon

open BigOperators

/-- Explicit Mobius values `μ(n)` for `0 ≤ n ≤ 56`. -/
def muTable (n : ℕ) : ℤ :=
  match n with
  | 1 => 1 | 2 => -1 | 3 => -1 | 5 => -1 | 6 => 1 | 7 => -1
  | 10 => 1 | 11 => -1 | 13 => -1 | 14 => 1 | 15 => 1 | 17 => -1
  | 19 => -1 | 21 => 1 | 22 => 1 | 23 => -1 | 26 => 1 | 29 => -1
  | 30 => -1 | 31 => -1 | 33 => 1 | 34 => 1 | 35 => 1 | 37 => -1
  | 38 => 1 | 39 => 1 | 41 => -1 | 42 => -1 | 43 => -1 | 46 => 1
  | 47 => -1 | 51 => 1 | 53 => -1 | 55 => 1
  | _ => 0

private theorem muTable_divisor_sum :
    ∀ n ∈ Finset.Icc 2 56, ∑ d ∈ Nat.divisors n, muTable d = 0 := by
  decide

/-- The lookup table `muTable` coincides with `ArithmeticFunction.moebius` on `1..56`. -/
theorem moebius_eq_muTable :
    ∀ n : ℕ, 1 ≤ n → n ≤ 56 → ArithmeticFunction.moebius n = muTable n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h1 h56
    by_cases hn1 : n = 1
    · subst hn1
      simp [muTable]
    · have h2 : 2 ≤ n := by omega
      have hsum_mu : ∑ d ∈ Nat.divisors n, ArithmeticFunction.moebius d = 0 := by
        have hconv := congrArg (fun f : ArithmeticFunction ℤ ↦ f n)
          ArithmeticFunction.moebius_mul_coe_zeta
        rw [ArithmeticFunction.coe_mul_zeta_apply] at hconv
        have hone : (1 : ArithmeticFunction ℤ) n = 0 := by
          simp [hn1]
        rw [hone] at hconv
        exact hconv
      have hsum_tab : ∑ d ∈ Nat.divisors n, muTable d = 0 :=
        muTable_divisor_sum n (Finset.mem_Icc.mpr ⟨h2, h56⟩)
      have hmem : n ∈ Nat.divisors n := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
      have hsplit_mu := Finset.add_sum_erase (Nat.divisors n)
        (fun d ↦ ArithmeticFunction.moebius d) hmem
      have hsplit_tab := Finset.add_sum_erase (Nat.divisors n) muTable hmem
      have herase : ∑ d ∈ (Nat.divisors n).erase n, ArithmeticFunction.moebius d =
          ∑ d ∈ (Nat.divisors n).erase n, muTable d := by
        apply Finset.sum_congr rfl
        intro d hd
        have hd_ne : d ≠ n := (Finset.mem_erase.mp hd).1
        have hd_mem := (Finset.mem_erase.mp hd).2
        have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd_mem).1
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
        have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hd_dvd
        exact ih d (by omega) hd_pos (by omega)
      linarith

/-- Total list lookup returning `0` out of bounds. -/
def listGetZ : List ℤ → ℕ → ℤ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listGetZ xs n

/-- Check the degree-6 Newton recurrence across every consecutive 7-window of a certificate list. -/
def checkRecurrence (q : ℕ) (a b c : ℤ) : List ℤ → Bool
  | s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: rest =>
    let qz : ℤ := q
    let expected := -(a * s5 + b * s4 + c * s3 + qz * b * s2 + qz * qz * a * s1 + qz * qz * qz * s0)
    if decide (s6 = expected) then
      checkRecurrence q a b c (s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: rest)
    else false
  | _ => true

private theorem checkRecurrence_step (q : ℕ) (a b c : ℤ) :
    ∀ (l : List ℤ) (n : ℕ), n + 6 < l.length → checkRecurrence q a b c l = true →
      listGetZ l (n + 6) =
        -(a * listGetZ l (n + 5) + b * listGetZ l (n + 4) + c * listGetZ l (n + 3) +
          (q : ℤ) * b * listGetZ l (n + 2) + (q : ℤ) ^ 2 * a * listGetZ l (n + 1) +
          (q : ℤ) ^ 3 * listGetZ l n) := by
  intro l
  induction l with
  | nil => intro n hn; simp at hn
  | cons s0 tl ih =>
    intro n hn hchk
    cases n with
    | zero =>
      match tl, hn, hchk with
      | s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: rest, _, hchk =>
        unfold checkRecurrence at hchk
        dsimp only at hchk
        split at hchk
        · rename_i heq
          have heq' := of_decide_eq_true heq
          simp only [listGetZ]
          rw [heq']; ring
        · simp at hchk
      | [], hn, _ | [_], hn, _ | [_, _], hn, _ | [_, _, _], hn, _ | [_, _, _, _], hn, _ |
        [_, _, _, _, _], hn, _ =>
        simp only [List.length_cons, List.length_nil] at hn; omega
    | succ m =>
      match tl, hn, hchk with
      | s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: rest, hn, hchk =>
        unfold checkRecurrence at hchk
        dsimp only at hchk
        split at hchk
        · have hn' : m + 6 < (s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: rest).length := by
            simp only [List.length_cons] at hn ⊢; omega
          simpa only [listGetZ] using ih m hn' hchk
        · simp at hchk
      | [], hn, _ | [_], hn, _ | [_, _], hn, _ | [_, _, _], hn, _ | [_, _, _, _], hn, _ |
        [_, _, _, _, _], hn, _ =>
        simp only [List.length_cons, List.length_nil] at hn; omega

/-- Check that `cert` starts with the exact initial values `[S_0, ..., S_5]` and satisfies
the Newton recurrence at every subsequent index. -/
def checkPowerSumCert (q : ℕ) (a b c : ℤ) (cert : List ℤ) : Bool :=
  match cert with
  | s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: rest =>
    let qz : ℤ := q
    let e1 := -a
    let e2 := -a * e1 - 2 * b
    let e3 := -a * e2 - b * e1 - 3 * c
    let e4 := -a * e3 - b * e2 - c * e1 - 4 * qz * b
    let e5 := -a * e4 - b * e3 - c * e2 - qz * b * e1 - 5 * qz * qz * a
    decide (s0 = 6) && decide (s1 = e1) && decide (s2 = e2) &&
      decide (s3 = e3) && decide (s4 = e4) && decide (s5 = e5) &&
      checkRecurrence q a b c (s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: rest)
  | _ => false

theorem checkPowerSumCert_sound (q : ℕ) (a b c : ℤ) (cert : List ℤ)
    (hchk : checkPowerSumCert q a b c cert = true) :
    ∀ j : ℕ, j < cert.length → listGetZ cert j = powerSum q a b c j := by
  match cert, hchk with
  | s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: rest, hchk =>
    unfold checkPowerSumCert at hchk
    dsimp only at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, hrec⟩
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj
      match j with
      | 0 => simp [listGetZ, powerSum, h0]
      | 1 => simp [listGetZ, powerSum, h1]
      | 2 => simp only [listGetZ, powerSum, h2]
      | 3 => simp only [listGetZ, powerSum, h3]
      | 4 => simp only [listGetZ, powerSum, h4]
      | 5 => simp only [listGetZ, powerSum, h5]; ring
      | n + 6 =>
        have hstep := checkRecurrence_step q a b c (s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: rest) n hj hrec
        rw [hstep, ih (n + 5) (by omega) (by omega), ih (n + 4) (by omega) (by omega),
            ih (n + 3) (by omega) (by omega), ih (n + 2) (by omega) (by omega),
            ih (n + 1) (by omega) (by omega), ih n (by omega) (by omega)]
        rfl
  | [], hchk | [_], hchk | [_, _], hchk | [_, _, _], hchk | [_, _, _, _], hchk |
    [_, _, _, _, _], hchk =>
    simp [checkPowerSumCert] at hchk

/-- Fast integer power `q^m` via plain recursion (avoids `HPow` overhead in kernel reduction). -/
def intPow (b : ℤ) : ℕ → ℤ
  | 0 => 1
  | n + 1 => b * intPow b n

private theorem intPow_eq (b : ℤ) : ∀ n : ℕ, intPow b n = b ^ n
  | 0 => by simp [intPow]
  | n + 1 => by simp [intPow, intPow_eq b n, pow_succ']

/-- Fast computable closed-point numerator using a checked power-sum certificate and `muTable`. -/
def closedPointNumFast (q : ℕ) (cert : List ℤ) (j : ℕ) : ℤ :=
  let rec go (m : ℕ) (acc : ℤ) : ℤ :=
    match m with
    | 0 => acc
    | m' + 1 =>
      let mval := m' + 1
      let acc' :=
        if j % mval == 0 then
          let μ := muTable (j / mval)
          if μ == 0 then acc
          else acc + μ * (intPow (q : ℤ) mval + 1 - listGetZ cert mval)
        else acc
      go m' acc'
  go j 0

private theorem closedPointNumFast_go_eq (q : ℕ) (a b c : ℤ) (cert : List ℤ)
    (hcert : ∀ m, m < cert.length → listGetZ cert m = powerSum q a b c m)
    (j : ℕ) (hj1 : 1 ≤ j) (hjlen : j < cert.length) (hj56 : j ≤ 56) :
    ∀ k : ℕ, k ≤ j → ∀ acc : ℤ,
      closedPointNumFast.go q cert j k acc =
        acc + ∑ m ∈ (Finset.Icc 1 k).filter (fun m ↦ m ∣ j),
          ArithmeticFunction.moebius (j / m) * ((q : ℤ) ^ m + 1 - powerSum q a b c m) := by
  intro k
  induction k with
  | zero =>
    intro _ acc
    simp [closedPointNumFast.go]
  | succ k ih =>
    intro hk acc
    unfold closedPointNumFast.go
    dsimp only
    rw [ih (by omega)]
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.filter_insert]
    by_cases hdvd : k + 1 ∣ j
    · have hmod : (j % (k + 1) == 0) = true := by
        simpa using Nat.dvd_iff_mod_eq_zero.mp hdvd
      rw [ite_eq_left hmod, ite_eq_left hdvd, Finset.sum_insert (by simp [hnotmem])]
      have hdiv_pos : 1 ≤ j / (k + 1) := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega)
      have hdiv_le : j / (k + 1) ≤ 56 := le_trans (Nat.div_le_self j (k + 1)) hj56
      have hmu : ArithmeticFunction.moebius (j / (k + 1)) = muTable (j / (k + 1)) :=
        moebius_eq_muTable (j / (k + 1)) hdiv_pos hdiv_le
      have hS : listGetZ cert (k + 1) = powerSum q a b c (k + 1) :=
        hcert (k + 1) (by omega)
      rw [hmu, hS, intPow_eq]
      by_cases hμ0 : muTable (j / (k + 1)) = 0
      · simp [hμ0]
      · simp [hμ0]; ring
    · have hmod : ¬ (j % (k + 1) == 0) = true := by
        intro h
        exact hdvd (Nat.dvd_iff_mod_eq_zero.mpr (by simpa using h))
      rw [ite_eq_right hmod, ite_eq_right hdvd]

theorem closedPointNumFast_eq (q : ℕ) (a b c : ℤ) (cert : List ℤ)
    (hcert : ∀ m, m < cert.length → listGetZ cert m = powerSum q a b c m)
    (j : ℕ) (hj1 : 1 ≤ j) (hjlen : j < cert.length) (hj56 : j ≤ 56) :
    closedPointNumFast q cert j = closedPointNum q a b c j := by
  unfold closedPointNumFast closedPointNum
  rw [closedPointNumFast_go_eq q a b c cert hcert j hj1 hjlen hj56 j le_rfl 0, zero_add]
  congr 1

/-- Computable verifier checking `S_j^2 ≤ 36 * q^j` and `B_j ∈ ℤ_{≥ 0}` for `1 ≤ j ≤ h`
against a certified list `cert` of exact power sums. -/
def checkRecordLoop (q : ℕ) (cert : List ℤ) : ℕ → Bool
  | 0 => true
  | j' + 1 =>
    let jval := j' + 1
    let s := listGetZ cert jval
    let num := closedPointNumFast q cert jval
    if decide (s * s ≤ 36 * intPow (q : ℤ) jval) &&
       decide (0 ≤ num) &&
       decide (num % (jval : ℤ) = 0) then
      checkRecordLoop q cert j'
    else false

def checkRecordCert (q : ℕ) (a b c : ℤ) (cert : List ℤ) (h : ℕ) : Bool :=
  decide (h < cert.length) && checkPowerSumCert q a b c cert && checkRecordLoop q cert h

private theorem checkRecordLoop_sound (q : ℕ) (a b c : ℤ) (cert : List ℤ)
    (hcert : ∀ m, m < cert.length → listGetZ cert m = powerSum q a b c m)
    (h : ℕ) (hlen : h < cert.length) (hh : h ≤ 56) :
    ∀ k : ℕ, k ≤ h → checkRecordLoop q cert k = true → PassesRecord q a b c k := by
  intro k
  induction k with
  | zero =>
    intro _ _
    exact ⟨fun j hj1 hj0 ↦ by omega, fun j hj1 hj0 ↦ by omega⟩
  | succ k ih =>
    intro hkh hloop
    unfold checkRecordLoop at hloop
    dsimp only at hloop
    split at hloop
    · rename_i hcond
      have hprev := ih (by omega) hloop
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨hs_bd, hnum_nn⟩, hnum_mod⟩
      rw [hcert (k + 1) (by omega), intPow_eq] at hs_bd
      rw [closedPointNumFast_eq q a b c cert hcert (k + 1) (by omega) (by omega) (by omega)]
        at hnum_nn hnum_mod
      have hdvd : ((k + 1 : ℕ) : ℤ) ∣ closedPointNum q a b c (k + 1) :=
        Int.dvd_iff_emod_eq_zero.mpr hnum_mod
      constructor
      · intro j hj1 hjk
        by_cases hjeq : j = k + 1
        · subst hjeq; simpa [sq] using hs_bd
        · exact hprev.1 j hj1 (by omega)
      · intro j hj1 hjk
        by_cases hjeq : j = k + 1
        · subst hjeq; exact ⟨hnum_nn, hdvd⟩
        · exact hprev.2 j hj1 (by omega)
    · simp at hloop

theorem checkRecordCert_sound {q h : ℕ} {a b c : ℤ} {cert : List ℤ} (hh : h ≤ 56)
    (hchk : checkRecordCert q a b c cert h = true) : PassesRecord q a b c h := by
  unfold checkRecordCert at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hlen, hps⟩, hloop⟩
  have hcert := checkPowerSumCert_sound q a b c cert hps
  exact checkRecordLoop_sound q a b c cert hcert h hlen hh h le_rfl hloop

/-! ### Exact power-sum witness certificates for `q = 2, 3, 5` -/

/-- Exact power sums `S_0, ..., S_19` for `q = 2`, `(a, b, c) = (-3, 4, -5)`. -/
def cert_q2 : List ℤ :=
  [6, 3, 1, 6, -3, 8, 46, 31, 37, 69, -34, 47, 330, 276, 547, 851, -59, 530, 2377, 2264]

/-- Exact power sums `S_0, ..., S_27` for `q = 3`, `(a, b, c) = (0, -1, 7)`. -/
def cert_q3 : List ℤ :=
  [6, 0, 2, -21, 14, -35, 5, -196, 238, 231, 1247, -1078, 209, -3822, 5070, -14756,
   -1218, -32606, 111641, 34846, 199339, -446047, 323226, -856520, 1029265, -5398085,
   2612430, -3129231]

/-- Exact power sums `S_0, ..., S_27` for `q = 3`, `(a, b, c) = (0, -1, -7)`. -/
def cert_q3_symm : List ℤ :=
  [6, 0, 2, 21, 14, 35, 5, 196, 238, -231, 1247, 1078, 209, 3822, 5070, 14756,
   -1218, 32606, 111641, -34846, 199339, 446047, 323226, 856520, 1029265, 5398085,
   2612430, 3129231]

/-- Exact power sums `S_0, ..., S_56` for `q = 5`, `(a, b, c) = (8, 31, 81)`. -/
def cert_q5 : List ℤ :=
  [6, -8, 2, -11, 54, -13, -139, -554, 3374, -5969, 5427, -16376, 51465, -24006,
   -146046, -57106, 1548510, -3313138, 4132085, -14717332, 47666099, -48817745,
   -66412542, 52608122, 630871601, -1425211513, 1682645226, -9149736971, 36472871510,
   -56277940220, 6066542046, 1612842572, 323869270718, -560118637727, 66526549346,
   -3830502033749, 22670679664713, -46165595385926, 38032811771994, -59016754976229,
   276359341189059, -361668972686332, -389232347858619, -747775610011090,
   11557146090741206, -29584387738439434, 37093288312156346, -76798809246431750,
   267685464527859873, -397654150306901440, -173538050986470373, 216266678719639211,
   5091386134131010950, -15679622435651085578, 23054953249157280773,
   -59880563568573803321, 223664444951526911598]

/-! ### Extremal off-circle witnesses for `q = 2, 3, 5` -/

theorem witness_q2_passes : PassesRecord 2 (-3) 4 (-5) 19 :=
  checkRecordCert_sound (cert := cert_q2) (by omega) (by decide)

theorem witness_q2_off_circle : ¬ OnCriticalCircle 2 (-3) 4 (-5) := by
  rw [onCriticalCircle_iff_onCircleTest (by omega)]
  decide

theorem witness_q3_passes : PassesRecord 3 0 (-1) 7 27 :=
  checkRecordCert_sound (cert := cert_q3) (by omega) (by decide)

theorem witness_q3_off_circle : ¬ OnCriticalCircle 3 0 (-1) 7 := by
  rw [onCriticalCircle_iff_onCircleTest (by omega)]
  decide

theorem witness_q3_symm_passes : PassesRecord 3 0 (-1) (-7) 27 :=
  checkRecordCert_sound (cert := cert_q3_symm) (by omega) (by decide)

theorem witness_q3_symm_off_circle : ¬ OnCriticalCircle 3 0 (-1) (-7) := by
  rw [onCriticalCircle_iff_onCircleTest (by omega)]
  decide

theorem witness_q5_passes : PassesRecord 5 8 31 81 55 :=
  checkRecordCert_sound (cert := cert_q5) (by omega) (by decide)

theorem witness_q5_off_circle : ¬ OnCriticalCircle 5 8 31 81 := by
  rw [onCriticalCircle_iff_onCircleTest (by omega)]
  decide

/-- Golden vector: at `q = 5`, `(8, 31, 81)` first violates `S_j^2 ≤ 36 * 5^j` at `j = 56`
with `S_56 = 223664444951526911598`. -/
theorem witness_q5_s56 : powerSum 5 8 31 81 56 = 223664444951526911598 := by
  have hcert : checkPowerSumCert 5 8 31 81 cert_q5 = true := by decide
  rw [← checkPowerSumCert_sound 5 8 31 81 cert_q5 hcert 56 (by decide)]
  decide

/-! ### Main certified exact horizon theorems -/

/-- Certified exact finite-record horizon `H(2) = 20`. -/
theorem horizon_q2 : IsExactHorizon 2 20 := by
  refine ⟨traceForces_implies_forces traceForces_q2, fun h' hh' ↦ ?_⟩
  exact not_forces_of_witness witness_q2_passes witness_q2_off_circle h' (by omega)

/-- Certified exact finite-record horizon `H(3) = 28`. -/
theorem horizon_q3 : IsExactHorizon 3 28 := by
  refine ⟨traceForces_implies_forces traceForces_q3, fun h' hh' ↦ ?_⟩
  exact not_forces_of_witness witness_q3_passes witness_q3_off_circle h' (by omega)

/-- Certified exact finite-record horizon `H(5) = 56`. -/
theorem horizon_q5 : IsExactHorizon 5 56 := by
  refine ⟨traceForces_implies_forces traceForces_q5, fun h' hh' ↦ ?_⟩
  exact not_forces_of_witness witness_q5_passes witness_q5_off_circle h' (by omega)

/-- Pure trace-bound horizon equals `H(q)` at `q = 2` (`H_trace(2) = 20`). -/
theorem traceHorizon_q2 :
    TraceForcesCriticalCircle 2 20 ∧ ∀ h' < 20, ¬ TraceForcesCriticalCircle 2 h' := by
  refine ⟨traceForces_q2, fun h' hh' ht ↦ ?_⟩
  exact not_forces_of_witness witness_q2_passes witness_q2_off_circle h' (by omega)
    (traceForces_implies_forces ht)

/-- Pure trace-bound horizon equals `H(q)` at `q = 3` (`H_trace(3) = 28`). -/
theorem traceHorizon_q3 :
    TraceForcesCriticalCircle 3 28 ∧ ∀ h' < 28, ¬ TraceForcesCriticalCircle 3 h' := by
  refine ⟨traceForces_q3, fun h' hh' ht ↦ ?_⟩
  exact not_forces_of_witness witness_q3_passes witness_q3_off_circle h' (by omega)
    (traceForces_implies_forces ht)

/-- Pure trace-bound horizon equals `H(q)` at `q = 5` (`H_trace(5) = 56`). -/
theorem traceHorizon_q5 :
    TraceForcesCriticalCircle 5 56 ∧ ∀ h' < 56, ¬ TraceForcesCriticalCircle 5 h' := by
  refine ⟨traceForces_q5, fun h' hh' ht ↦ ?_⟩
  exact not_forces_of_witness witness_q5_passes witness_q5_off_circle h' (by omega)
    (traceForces_implies_forces ht)

end Unification.ZetaHorizon

#print axioms Unification.ZetaHorizon.moebius_eq_muTable
#print axioms Unification.ZetaHorizon.checkPowerSumCert_sound
#print axioms Unification.ZetaHorizon.closedPointNumFast_eq
#print axioms Unification.ZetaHorizon.checkRecordCert_sound
#print axioms Unification.ZetaHorizon.witness_q2_passes
#print axioms Unification.ZetaHorizon.witness_q2_off_circle
#print axioms Unification.ZetaHorizon.witness_q3_passes
#print axioms Unification.ZetaHorizon.witness_q3_off_circle
#print axioms Unification.ZetaHorizon.witness_q3_symm_passes
#print axioms Unification.ZetaHorizon.witness_q3_symm_off_circle
#print axioms Unification.ZetaHorizon.witness_q5_passes
#print axioms Unification.ZetaHorizon.witness_q5_off_circle
#print axioms Unification.ZetaHorizon.witness_q5_s56
#print axioms Unification.ZetaHorizon.horizon_q2
#print axioms Unification.ZetaHorizon.horizon_q3
#print axioms Unification.ZetaHorizon.horizon_q5
#print axioms Unification.ZetaHorizon.traceHorizon_q2
#print axioms Unification.ZetaHorizon.traceHorizon_q3
#print axioms Unification.ZetaHorizon.traceHorizon_q5
