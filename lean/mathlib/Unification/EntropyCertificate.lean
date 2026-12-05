import Mathlib

/-!
# The integer certificate for the conditional converse

A step of a dynamics is recorded as a table of natural-number masses `n a z`: `a` is a finite past
word, `z` the next joint label, `n a z` the mass of the pair. Write `n_a = ∑_z n a z` for the row
mass and `B = ∑_a n_a > 0` for the total mass. For natural numbers `u` (the divisor) and `r` (the
number of products per step) the **certificate** is the integer inequality

`2 ^ (r * B) * ∏ a z, (n a z) ^ (u * n a z) ≤ ∏ a, (n_a) ^ (u * n_a)`.

`certificate_iff_cond_entropy` proves that it holds if and only if `r / u ≤ H₂(L | a)`, the
conditional Shannon entropy in bits of the empirical joint distribution `p(a, z) = n a z / B`
(`L` is the next label, `a` the past word). This is the integer certificate for the conditional
converse: a record carries information per step at least the number of products per step divided
by `u` exactly when this integer inequality holds.

The proof takes base-two logarithms of both sides. The logarithm of the left side is
`r * B + u * ∑ a z, n a z log₂ (n a z)`, that of the right side `u * ∑ a, n_a log₂ n_a`
(`log2_certificateLeft`, `log2_certificateRight`), and the conditional entropy is the difference
of the two sums divided by `B` (`condEntropy_eq`). So the logarithmed certificate says
`r * B ≤ u * B * H₂(L | a)`, which is `r / u ≤ H₂(L | a)`.

## What is proved, and what is not

* The equivalence is exact on one finite table: no limit, no approximation, no constant.
  `u > 0` and `B > 0` are the only hypotheses. `r = 0` is allowed (both sides then hold).
  Zero masses are harmless: `0 ^ 0 = 1` on the integer side and `0 * log 0 = 0` on the entropy
  side, Shannon's convention.
* The certificate is an inequality between natural numbers, so it is decidable on a concrete
  table (`instDecidableCertificate`, `certificate_decide_eq_true`) and needs no real arithmetic
  to check.
* Passing the certificate on one empirical table says nothing about any other table, about the
  stationary cylinder probabilities of a flow, or about any limit. Transporting the inequality
  from tables to the entropy rate of a process is not done here.

## References

C. E. Shannon, *A Mathematical Theory of Communication*
(entropy of a finite distribution, the convention `0 log 0 = 0`, conditioning).
T. M. Cover and J. A. Thomas, *Elements of Information Theory* (chain rule for entropy,
`H(X, Y) = H(X) + H(Y | X)`).

-/

namespace Unification.EntropyCertificate

variable {α β : Type*} [Fintype α] [Fintype β]

/-! ### The table -/

/-- The row mass `n_a = ∑_z n a z`. -/
def rowMass (n : α → β → ℕ) (a : α) : ℕ := ∑ z, n a z

/-- The total mass `B = ∑_a n_a`. -/
def totalMass (n : α → β → ℕ) : ℕ := ∑ a, rowMass n a

lemma totalMass_eq (n : α → β → ℕ) : totalMass n = ∑ a, ∑ z, n a z := rfl

omit [Fintype α] in
/-- A row of mass zero has zero mass in every entry. -/
lemma rowMass_eq_zero {n : α → β → ℕ} {a : α} (h : rowMass n a = 0) (z : β) : n a z = 0 :=
  (Finset.sum_eq_zero_iff (s := Finset.univ) (f := n a)).mp h z (Finset.mem_univ z)

/-- The left side of the certificate: `2 ^ (r * B) * ∏ a z, (n a z) ^ (u * n a z)`. -/
def certificateLeft (n : α → β → ℕ) (u r : ℕ) : ℕ :=
  2 ^ (r * totalMass n) * ∏ a, ∏ z, (n a z) ^ (u * n a z)

/-- The right side of the certificate: `∏ a, (n_a) ^ (u * n_a)`. -/
def certificateRight (n : α → β → ℕ) (u : ℕ) : ℕ :=
  ∏ a, (rowMass n a) ^ (u * rowMass n a)

/-- The integer certificate for the conditional converse. `u` is the divisor and `r` the number
of products per step; see `certificate_iff_cond_entropy`. -/
def Certificate (n : α → β → ℕ) (u r : ℕ) : Prop :=
  certificateLeft n u r ≤ certificateRight n u

/-! ### Base-two logarithms -/

/-- The base-two logarithm, `log x / log 2`. Like `Real.log` it is `0` at `0`. -/
noncomputable def log2 (x : ℝ) : ℝ := Real.log x / Real.log 2

lemma log_two_pos : 0 < Real.log 2 := by
  have h := Real.log_lt_log (show (0 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 2 by norm_num)
  simp only [Real.log_one] at h
  linarith

lemma log_two_ne_zero : Real.log 2 ≠ 0 := log_two_pos.ne'

lemma log2_zero : log2 0 = 0 := by
  unfold log2
  simp

lemma log2_one : log2 1 = 0 := by
  unfold log2
  simp

lemma log2_two : log2 2 = 1 := div_self log_two_ne_zero

lemma log2_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : log2 (x * y) = log2 x + log2 y := by
  unfold log2
  rw [Real.log_mul hx hy, add_div]

lemma log2_pow (x : ℝ) (n : ℕ) : log2 (x ^ n) = n * log2 x := by
  unfold log2
  rw [Real.log_pow, mul_div_assoc]

lemma log2_prod {ι : Type*} {s : Finset ι} {f : ι → ℝ} (h : ∀ i ∈ s, f i ≠ 0) :
    log2 (∏ i ∈ s, f i) = ∑ i ∈ s, log2 (f i) := by
  unfold log2
  rw [Real.log_prod h, Finset.sum_div]

/-- Dividing by `log 2 > 0` keeps the order. -/
lemma log2_le_log2_iff {x y : ℝ} : log2 x ≤ log2 y ↔ Real.log x ≤ Real.log y := by
  unfold log2
  rw [le_div_iff₀ log_two_pos, div_mul_cancel₀ _ log_two_ne_zero]

/-! ### The conditional entropy -/

/-- `H₂(L | a)` in bits, written out as a real sum:
`∑_a p(a) * ∑_z (-q log₂ q)` with `p(a) = n_a / B` and `q = n a z / n_a`; the factor
`/ Real.log 2` turns natural logarithms into bits.
Mathlib's `Real.negMulLog x` is `-x * log x`, which is `0` at `x = 0`: this is the convention
`0 * log 0 = 0`. A row with `n_a = 0` carries no mass and each of its entries is `0`
(`rowMass_eq_zero`); there `n a z / n_a` is `0 / 0 = 0` in Lean, so the row contributes `0`. -/
noncomputable def condEntropy (n : α → β → ℕ) : ℝ :=
  ∑ a, ((((rowMass n a : ℕ) : ℝ) / ((totalMass n : ℕ) : ℝ)) *
    ∑ z, (Real.negMulLog (((n a z : ℕ) : ℝ) / ((rowMass n a : ℕ) : ℝ)) / Real.log 2))

lemma pow_mass_pos (u m : ℕ) : 0 < ((m : ℕ) : ℝ) ^ (u * m) := by
  rcases eq_or_ne m 0 with hm | hm
  · subst hm
    simp
  · exact pow_pos (by exact_mod_cast Nat.pos_of_ne_zero hm) _

lemma pow_mass_ne_zero (u m : ℕ) : ((m : ℕ) : ℝ) ^ (u * m) ≠ 0 := (pow_mass_pos u m).ne'

/-- One term of the entropy sum, in mass form: `n_a / B * (-q log₂ q)` is
`n a z * (log₂ n_a - log₂ n a z) / B`. -/
lemma condEntropy_term (n : α → β → ℕ) (a : α) (z : β) :
    (((rowMass n a : ℕ) : ℝ) / ((totalMass n : ℕ) : ℝ)) *
        ((Real.negMulLog (((n a z : ℕ) : ℝ) / ((rowMass n a : ℕ) : ℝ))) / Real.log 2) =
      (((n a z : ℕ) : ℝ) *
        ((Real.log ((rowMass n a : ℕ) : ℝ) - Real.log ((n a z : ℕ) : ℝ)) / Real.log 2)) /
        ((totalMass n : ℕ) : ℝ) := by
  rcases eq_or_ne ((totalMass n : ℕ) : ℝ) 0 with hB | hB
  · simp [hB]
  by_cases ha : rowMass n a = 0
  · have hz : n a z = 0 := rowMass_eq_zero ha z
    simp [ha, hz, Real.negMulLog_def]
  by_cases hz : n a z = 0
  · simp [hz, Real.negMulLog_def]
  have hna : ((rowMass n a : ℕ) : ℝ) ≠ 0 := by exact_mod_cast ha
  have hnz : ((n a z : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hz
  simp only [Real.negMulLog_def]
  rw [Real.log_div hnz hna]
  field_simp
  ring

/-- Pulling a common divisor out of a double sum. -/
lemma sum_sum_div (f : α → β → ℝ) (c : ℝ) :
    (∑ a, ∑ z, f a z) / c = ∑ a, ∑ z, f a z / c := by
  simp only [Finset.sum_div]

/-- **The conditional entropy in mass form.** `H₂(L | a)` is the row term minus the table term:
`H₂(L | a) = (∑_a n_a log₂ n_a - ∑_a z n a z log₂ (n a z)) / B`. -/
lemma condEntropy_eq (n : α → β → ℕ) :
    condEntropy n =
      ((∑ a, ((rowMass n a : ℕ) : ℝ) * log2 ((rowMass n a : ℕ) : ℝ) -
        ∑ a, ∑ z, ((n a z : ℕ) : ℝ) * log2 ((n a z : ℕ) : ℝ)) / ((totalMass n : ℕ) : ℝ)) := by
  have h2 (a : α) : ∑ z, (((n a z : ℕ) : ℝ) *
          ((Real.log ((rowMass n a : ℕ) : ℝ) - Real.log ((n a z : ℕ) : ℝ)) / Real.log 2)) =
      ((rowMass n a : ℕ) : ℝ) * (Real.log ((rowMass n a : ℕ) : ℝ) / Real.log 2) -
        ∑ z, ((n a z : ℕ) : ℝ) * (Real.log ((n a z : ℕ) : ℝ) / Real.log 2) := by
    simp only [sub_div, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, rowMass,
      Nat.cast_sum]
  have hsum : (∑ a, ∑ z, (((n a z : ℕ) : ℝ) *
          ((Real.log ((rowMass n a : ℕ) : ℝ) - Real.log ((n a z : ℕ) : ℝ)) / Real.log 2))) =
      (∑ a, ((rowMass n a : ℕ) : ℝ) * (Real.log ((rowMass n a : ℕ) : ℝ) / Real.log 2)) -
        ∑ a, ∑ z, ((n a z : ℕ) : ℝ) * (Real.log ((n a z : ℕ) : ℝ) / Real.log 2) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => h2 a
  rw [condEntropy]
  simp only [Finset.mul_sum, condEntropy_term n, log2]
  rw [← sum_sum_div, hsum]

/-! ### Taking base-two logarithms of the certificate -/

lemma certificateLeft_pos (n : α → β → ℕ) (u r : ℕ) : 0 < ((certificateLeft n u r : ℕ) : ℝ) := by
  have h2 : (0 : ℝ) < ((2 : ℕ) : ℝ) ^ (r * totalMass n) := by positivity
  have hp : (0 : ℝ) < ∏ a, ∏ z, ((n a z : ℕ) : ℝ) ^ (u * n a z) :=
    Finset.prod_pos fun a _ => Finset.prod_pos fun z _ => pow_mass_pos u (n a z)
  rw [certificateLeft, Nat.cast_mul]
  exact_mod_cast mul_pos h2 hp

lemma certificateRight_pos (n : α → β → ℕ) (u : ℕ) : 0 < ((certificateRight n u : ℕ) : ℝ) := by
  rw [certificateRight]
  exact_mod_cast Finset.prod_pos fun a _ => pow_mass_pos u (rowMass n a)

/-- The base-two logarithm of the left side is `r * B + u * ∑ a z, n a z log₂ (n a z)`. -/
lemma log2_certificateLeft (n : α → β → ℕ) (u r : ℕ) :
    log2 ((certificateLeft n u r : ℕ) : ℝ) =
      (r : ℝ) * ((totalMass n : ℕ) : ℝ) +
        (u : ℝ) * ∑ a, ∑ z, ((n a z : ℕ) : ℝ) * log2 ((n a z : ℕ) : ℝ) := by
  have hp (a : α) : (∏ z, ((n a z : ℕ) : ℝ) ^ (u * n a z)) ≠ 0 :=
    (Finset.prod_pos fun z _ => pow_mass_pos u (n a z)).ne'
  have hP : (∏ a, ∏ z, ((n a z : ℕ) : ℝ) ^ (u * n a z)) ≠ 0 :=
    (Finset.prod_pos fun a _ => Finset.prod_pos fun z _ => pow_mass_pos u (n a z)).ne'
  have h2 : (2 : ℝ) ^ (r * totalMass n) ≠ 0 := by positivity
  calc log2 ((certificateLeft n u r : ℕ) : ℝ)
      = log2 ((2 : ℝ) ^ (r * totalMass n) *
          ∏ a, ∏ z, ((n a z : ℕ) : ℝ) ^ (u * n a z)) := by
        simp only [certificateLeft, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, Nat.cast_ofNat]
    _ = ((r * totalMass n : ℕ) : ℝ) +
          ∑ a, ∑ z, ((u * n a z : ℕ) : ℝ) * log2 ((n a z : ℕ) : ℝ) := by
        rw [log2_mul h2 hP, log2_pow, log2_two, mul_one, log2_prod fun a _ => hp a]
        refine congrArg (fun x : ℝ => _ + x) (Finset.sum_congr rfl fun a _ => ?_)
        rw [log2_prod fun z _ => pow_mass_ne_zero u (n a z)]
        simp only [log2_pow]
    _ = (r : ℝ) * ((totalMass n : ℕ) : ℝ) +
          (u : ℝ) * ∑ a, ∑ z, ((n a z : ℕ) : ℝ) * log2 ((n a z : ℕ) : ℝ) := by
        simp only [Nat.cast_mul, mul_assoc, ← Finset.mul_sum]

/-- The base-two logarithm of the right side is `u * ∑ a, n_a log₂ n_a`. -/
lemma log2_certificateRight (n : α → β → ℕ) (u : ℕ) :
    log2 ((certificateRight n u : ℕ) : ℝ) =
      (u : ℝ) * ∑ a, ((rowMass n a : ℕ) : ℝ) * log2 ((rowMass n a : ℕ) : ℝ) := by
  rw [certificateRight]
  simp only [Nat.cast_prod, Nat.cast_pow]
  rw [log2_prod fun a _ => (pow_mass_pos u (rowMass n a)).ne']
  simp only [log2_pow, Nat.cast_mul, mul_assoc, ← Finset.mul_sum]

/-- **The logarithmic core of the certificate.** Comparing the two logarithms is comparing `r / u`
with the conditional entropy. -/
lemma log2_certificate_iff (n : α → β → ℕ) (u r : ℕ) (hu : 0 < u) (hB : 0 < totalMass n) :
    log2 ((certificateLeft n u r : ℕ) : ℝ) ≤ log2 ((certificateRight n u : ℕ) : ℝ) ↔
      (r : ℝ) / (u : ℝ) ≤ condEntropy n := by
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hBR : (0 : ℝ) < ((totalMass n : ℕ) : ℝ) := by exact_mod_cast hB
  rw [log2_certificateLeft, log2_certificateRight, condEntropy_eq]
  constructor
  · intro h
    rw [div_le_div_iff₀ huR hBR]
    linarith
  · intro h
    rw [div_le_div_iff₀ huR hBR] at h
    linarith

/-- **The integer certificate for the conditional converse.** For a finite table of natural-number
masses `n a z` with total mass `B > 0` and a positive integer `u`,

`2 ^ (r * B) * ∏ a z, (n a z) ^ (u * n a z) ≤ ∏ a, (n_a) ^ (u * n_a)`

holds if and only if `r / u ≤ H₂(L | a)`, the conditional Shannon entropy in bits of the
empirical joint distribution `p(a, z) = n a z / B`.

The record carries information per step at least the number of products per step divided by `u`
exactly when this integer inequality holds. The proof takes base-two logarithms of both sides.

The equivalence applies to a single finite table and allows zero masses
(`0 ^ 0 = 1` and `0 * log 0 = 0`). For `r = 0` both sides hold. -/
theorem certificate_iff_cond_entropy (n : α → β → ℕ) (u r : ℕ) (hu : 0 < u)
    (hB : 0 < totalMass n) :
    (2 ^ (r * totalMass n) * ∏ a, ∏ z, (n a z) ^ (u * n a z) ≤
        ∏ a, (rowMass n a) ^ (u * rowMass n a)) ↔ (r : ℝ) / (u : ℝ) ≤ condEntropy n := by
  have key : Certificate n u r ↔
      log2 ((certificateLeft n u r : ℕ) : ℝ) ≤ log2 ((certificateRight n u : ℕ) : ℝ) := by
    unfold Certificate
    rw [log2_le_log2_iff]
    constructor
    · intro h
      exact Real.log_le_log (certificateLeft_pos n u r) (by exact_mod_cast h)
    · intro h
      by_contra hle
      have hlt : ((certificateRight n u : ℕ) : ℝ) < ((certificateLeft n u r : ℕ) : ℝ) := by
        exact_mod_cast not_le.mp hle
      linarith [Real.log_lt_log (certificateRight_pos n u) hlt]
  exact key.trans (log2_certificate_iff n u r hu hB)

/-! ### Decidability -/

/-- Corollary: the certificate is an inequality between natural numbers, so it is decidable on
every concrete table, without real arithmetic. -/
instance instDecidableCertificate (n : α → β → ℕ) (u r : ℕ) : Decidable (Certificate n u r) := by
  unfold Certificate
  exact Nat.decLe _ _

/-- Corollary: on a concrete table, `decide` settles the certificate. -/
theorem certificate_decide_eq_true (n : α → β → ℕ) (u r : ℕ) :
    decide (Certificate n u r) = true ↔ Certificate n u r := decide_eq_true_iff

/-! ### A 2 × 2 table -/

/-- Past words `0, 1`; next labels `0, 1`. The rows have masses `(1, 1)` and `(2, 0)`. -/
def table2 : Fin 2 → Fin 2 → ℕ := ![![1, 1], ![2, 0]]

/-- The table has total mass `4`. -/
lemma totalMass_table2 : totalMass table2 = 4 := by decide

lemma rowMass_table2_0 : rowMass table2 0 = 2 := by decide

lemma rowMass_table2_1 : rowMass table2 1 = 2 := by decide

lemma table2_00 : table2 0 0 = 1 := rfl

lemma table2_01 : table2 0 1 = 1 := rfl

lemma table2_10 : table2 1 0 = 2 := rfl

lemma table2_11 : table2 1 1 = 0 := rfl

/-- Row `0` splits evenly and row `1` is deterministic, so `H₂(L | a) = 1/2` bit:
`(2 + 2 - (0 + 0 + 2 + 0)) / 4 = 1/2`. -/
lemma condEntropy_table2 : condEntropy table2 = 1 / 2 := by
  have rm0 : ((rowMass table2 0 : ℕ) : ℝ) = 2 := by simp [rowMass_table2_0]
  have rm1 : ((rowMass table2 1 : ℕ) : ℝ) = 2 := by simp [rowMass_table2_1]
  have c00 : ((table2 0 0 : ℕ) : ℝ) = 1 := by simp [table2_00]
  have c01 : ((table2 0 1 : ℕ) : ℝ) = 1 := by simp [table2_01]
  have c10 : ((table2 1 0 : ℕ) : ℝ) = 2 := by simp [table2_10]
  have c11 : ((table2 1 1 : ℕ) : ℝ) = 0 := by simp [table2_11]
  have l00 : log2 ((table2 0 0 : ℕ) : ℝ) = 0 := by rw [c00]; exact log2_one
  have l01 : log2 ((table2 0 1 : ℕ) : ℝ) = 0 := by rw [c01]; exact log2_one
  have l10 : log2 ((table2 1 0 : ℕ) : ℝ) = 1 := by rw [c10]; exact log2_two
  have l11 : log2 ((table2 1 1 : ℕ) : ℝ) = 0 := by rw [c11]; exact log2_zero
  have lm0 : log2 ((rowMass table2 0 : ℕ) : ℝ) = 1 := by rw [rm0]; exact log2_two
  have lm1 : log2 ((rowMass table2 1 : ℕ) : ℝ) = 1 := by rw [rm1]; exact log2_two
  rw [condEntropy_eq, totalMass_table2]
  simp only [Fin.sum_univ_two]
  rw [lm0, lm1, l00, l01, l10, l11, rm0, rm1, c00, c01, c10, c11]
  norm_num

/-- With `u = 2` and `r = 1` the ratio `r / u = 1/2` equals the entropy, so the certificate holds
with equality: `2 ^ 4 * (1 * 1 * 2 ^ 4 * 0 ^ 0) = 256 = 2 ^ 4 * 2 ^ 4`. -/
lemma certificate_table2 : Certificate table2 2 1 := by decide

/-- With `u = 2` and `r = 2` the ratio `r / u = 1` exceeds the entropy, so the certificate fails:
`2 ^ 8 * 16 = 4096 > 256`. -/
lemma not_certificate_table2 : ¬ Certificate table2 2 2 := by decide

#eval (certificateLeft table2 2 1, certificateRight table2 2, certificateLeft table2 2 2)

end Unification.EntropyCertificate

#print axioms Unification.EntropyCertificate.certificate_iff_cond_entropy
#print axioms Unification.EntropyCertificate.log2_certificate_iff
#print axioms Unification.EntropyCertificate.log2_certificateLeft
#print axioms Unification.EntropyCertificate.log2_certificateRight
#print axioms Unification.EntropyCertificate.condEntropy_eq
#print axioms Unification.EntropyCertificate.instDecidableCertificate
#print axioms Unification.EntropyCertificate.certificate_decide_eq_true
#print axioms Unification.EntropyCertificate.condEntropy_table2
#print axioms Unification.EntropyCertificate.certificate_table2
#print axioms Unification.EntropyCertificate.not_certificate_table2
#print axioms Unification.EntropyCertificate.totalMass_table2
